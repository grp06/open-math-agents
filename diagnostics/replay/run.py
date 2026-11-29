"""Paced comparison of trusted lint and the original group writer in a disposable local Git mirror."""
import argparse
import concurrent.futures
import gzip
import hashlib
import heapq
import json
import os
from pathlib import Path
import re
import shutil
import statistics
import subprocess
import sys
import tempfile
import threading
import time
from collections import Counter

TERMINAL = frozenset({"merged","not_shorter","duplicate","lint_rejected","check_rejected","invalid_diff"})

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from compare_lint_catalog import compact_catalog

REAL_GIT = "/usr/bin/git"
UPSTREAM = "https://github.com/lefttosolve2/open-math-agents.git"
HEX = re.compile("[a-f0-9]{40}")
SAFE_PATH = re.compile(r"(proofs|statements|reductions)/[A-Za-z0-9_.'-]+\.lean")


def command(args, *, cwd=None, env=None, data=None):
    p = subprocess.run(args, input=data, cwd=cwd, env=env, capture_output=True)
    if p.returncode:
        raise RuntimeError(f"{args[:5]} exited {p.returncode}: {p.stderr[-600:].decode(errors='replace')}")
    return p.stdout


def git(repo, *args, data=None, env=None):
    return command([REAL_GIT, "-C", repo, *args], data=data, env=env)


def missing(repo, heads):
    out = git(repo, "cat-file", "--batch-check=%(objectname) %(objecttype)",
              data="".join(h+"\n" for h in heads).encode()).decode()
    return [r.split()[0] for r in out.splitlines() if r.endswith(" missing")]


def hydrate(source, fixture, scratch):
    # Separate object database, with an explicit read-only source for absent PR
    # commits. No upstream remote is installed in the writable mirror.
    mirror = scratch / "mirror.git"
    command([REAL_GIT, "init", "-q", "--bare", mirror])
    objects = git(source, "rev-parse", "--path-format=absolute", "--git-path", "objects").decode().strip()
    full = git(source, "rev-parse", "--is-shallow-repository").strip() == b"false"
    if full:
        (mirror / "objects/info/alternates").write_text(objects + "\n")
    heads = sorted({e["head"] for e in fixture["events"]})
    pinned = set(heads + [fixture["base"]])
    if not all(HEX.fullmatch(h) for h in pinned):
        raise ValueError("invalid object ID in input")
    # Fetch immutable objects before the timer. The historical base and the
    # input heads become shallow roots, so a push needs no earlier ancestry.
    absent = missing(mirror, sorted(pinned))
    print("Fetching", len(absent), "pinned commits", flush=True)
    for i in range(0, len(absent), 80):
        refs = [f"{h}:refs/replay/pins/{h}" for h in absent[i:i+80]]
        depth = [] if full else ["--depth=1"]
        git(mirror, "fetch", "--quiet", "--no-tags", "--no-auto-maintenance", *depth, UPSTREAM, *refs)
        print(f"Fetched {min(i+80,len(absent))}/{len(absent)} submitted commits",flush=True)
    if not full:
        (mirror / "shallow").write_text("".join(h + "\n" for h in sorted(pinned)))
    git(mirror, "update-ref", "refs/heads/main", fixture["base"])
    git(mirror, "symbolic-ref", "HEAD", "refs/heads/main")
    git(mirror, "config", "receive.shallowUpdate", "true")
    git(mirror, "config", "gc.auto", "0")
    return mirror


def checkout(mirror, target, base, paths):
    command([REAL_GIT, "init", "-q", target])
    repo = target / ".git"
    (repo / "objects/info/alternates").write_text(str(mirror / "objects") + "\n")
    if (mirror / "shallow").exists():
        shutil.copyfile(mirror / "shallow", repo / "shallow")
    git(target, "remote", "add", "origin", mirror.as_uri())
    git(target, "config", "gc.auto", "0")
    git(target, "checkout", "-q", base, "--", *paths)


def prepare(fixture, scratch, mirror, variant, slots):
    trusted = scratch / "trusted"
    checkout(mirror, trusted, fixture["base"], ["tools", "data"])
    catalogue = trusted / "data"
    if variant=="compact":
        catalogue=scratch/"compact"; catalogue.mkdir()
        compact_catalog(trusted/"data", catalogue)
    aggregate=fixture["groups"]
    delays=scratch/"writer-delays.tsv"
    with delays.open("w") as f:
        for low, high in [(1,1),(2,4),(5,9),(10,19),(20,1000)]:
            g=[r for r in aggregate if low<=r[0]<=high]
            f.write(f"{statistics.median(r[1] for r in g)}\t{statistics.median(r[3] for r in g)}\n")
    bin_dir=scratch/"bin";bin_dir.mkdir()
    (bin_dir/"git").symlink_to(HERE/"git-delay")
    (bin_dir/"flock").symlink_to(HERE/"flock-trace")
    # No external comment, remote merge or credit API is available to the writer.
    (bin_dir/"gh").symlink_to("/usr/bin/false")
    env={k:v for k,v in os.environ.items() if k in ("HOME","LANG","LC_ALL","TMPDIR")}
    env.update(PATH=str(bin_dir)+":/usr/bin:/bin",GIT_ALLOW_PROTOCOL="file",
               GIT_CONFIG_NOSYSTEM="1", GIT_CONFIG_GLOBAL=os.devnull,GIT_TERMINAL_PROMPT="0",
               REPLAY_DELAYS=str(delays),REPO="offline/replay")
    refs={}
    targets={}
    for e in fixture["events"]:
        if e["pr"] not in refs or e["checked"] < refs[e["pr"]][0]:
            refs[e["pr"]]=(e["checked"],e["head"])
        if "path" not in e:continue
        if not SAFE_PATH.fullmatch(e["path"]) or not HEX.fullmatch(e["blob"]):
            raise ValueError("invalid submission input")
        key=(e["head"],e["path"]);targets[key]=e["blob"]
    queries=list(targets)
    resolved=git(mirror,"cat-file","--batch-check=%(objectname) %(objecttype)",
                 data="".join(f"{h}:{p}\n" for h,p in queries).encode()).decode().splitlines()
    if len(queries)!=len(resolved) or any(line!=targets[k]+" blob" for k,line in zip(queries,resolved)):
        raise ValueError("file blob does not match its pinned submission")
    git(mirror,"update-ref","--stdin",data="".join(f"update refs/pull/{n}/head {h}\n" for n,(_,h) in refs.items()).encode())
    for i in range(slots):
        work=scratch/str(i);work.mkdir();base=work/"base"
        checkout(mirror, base, fixture["base"], ["tools", "data", "statements", "reductions"])
    return trusted, catalogue/"catalog.json",env,refs


class Replay:
    def __init__(self,fixture,root,mirror,variant,workers,speed):
        self.fixture=fixture;self.root=root;self.mirror=mirror;self.speed=speed
        self.trusted,self.catalogue,self.env,self.refs=prepare(fixture,root,mirror,variant,workers)
        self.lock=threading.Lock()
        self.ref_prs=Counter(e["pr"] for e in fixture["events"])

    def process(self,e,slot):
        start=time.monotonic()
        row={"pr":e["pr"],"head":e["head"],"ready":e["ready"],"checked":e["checked"]}
        pre=e.get("observed_pre_seconds",5 if e["kind"]=="green" else 3)/self.speed
        work=self.root/str(slot);base=work/"base"
        if e["kind"] in ("previously_recorded", "previously_disposed"):
            return dict(row, outcome=e["kind"])
        if e.get("closed_at") is not None and (start-self.started)*self.speed >= e["closed_at"]:
            return dict(row, outcome="closed")
        if self.ref_prs[e["pr"]] > 1 and self.refs[e["pr"]][1] != e["head"]:
            return dict(row,outcome="stale")
        if e["kind"]!="green":
            time.sleep(pre)
            return dict(row,outcome=e["kind"],reason=e.get("reason_hash",""))
        with self.lock:
            if self.ref_prs[e["pr"]]>1 and self.refs[e["pr"]][1]!=e["head"]:
                return dict(row,outcome="stale")
        tip=git(self.mirror,"rev-parse","refs/heads/main",env=self.env).decode().strip()
        git(base,"checkout","-q",tip,"--","statements","reductions","data",env=self.env)
        row["lint_tip"] = tip
        path=base/e["path"];path.parent.mkdir(exist_ok=True)
        path.write_bytes(git(self.mirror,"cat-file","blob",e["blob"],env=self.env))
        if e["mode"] == "replace":
            old = subprocess.run([REAL_GIT, "-C", self.mirror, "show", f"{tip}:{e['path']}"],
                                 env=self.env, capture_output=True)
            if old.returncode:
                path.unlink()
                return dict(row, outcome="replacement_base_missing")
            (work / "old.lean").write_bytes(old.stdout)
            length = command([sys.executable, "-I", self.trusted / "tools/prooflen.py",
                              work / "old.lean", path], env=self.env).decode().split()
            if length[0] != "shorter":
                path.unlink()
                time.sleep(max(0, pre - (time.monotonic() - start)))
                return dict(row, outcome="not_shorter")

        time.sleep(max(0,pre-(time.monotonic()-start)))
        ticket=os.environ.get("OMA_ORDER_TICKET")
        if ticket:
            tmp=Path(ticket+".path.tmp")
            tmp.write_text(e["path"]+"\n")
            tmp.replace(ticket+".path")
        t=time.monotonic()
        command_line = [sys.executable, "-I", str(self.trusted/"tools/lint.py"), e["path"], str(self.catalogue)]
        if "REPLAY_LINT_IDS" in self.env:
            command_line.extend(["--id-cache", self.env["REPLAY_LINT_IDS"]])
        p=subprocess.run(command_line,
                         cwd=base,env=self.env,capture_output=True)
        path.unlink()  # next checkout restores tracked inputs from its chosen main tip
        try:
            decision=json.loads(p.stdout)
            if type(decision["ok"]) is not bool or p.returncode!=int(not decision["ok"]):raise ValueError()
        except (KeyError,ValueError) as error:
            raise RuntimeError(f"invalid lint output for {e['pr']}: {p.stderr[-200:]}") from error
        row["lint_seconds"]=time.monotonic()-t
        row["lint_digest"]=hashlib.sha256(json.dumps(decision,sort_keys=True).encode()).hexdigest()
        if not decision["ok"]:return dict(row,outcome="lint_rejected")
        if ticket:
            began=time.monotonic()
            command([sys.executable,"-I",HERE.parents[1]/"tools/merger_turn.py",os.environ["OMA_ORDER_MODE"],ticket,e["path"]])
            row["order_wait"]=time.monotonic()-began
        # Execute the actual per-path locks, duplicate/length checks, checked
        # tree construction, serialized group push and retry logic.
        env=dict(self.env,PR=str(e["pr"]),HEAD_SHA=e["head"],FPATH=e["path"],MODE=e["mode"],TITLE=e["path"])
        trace = work / "locks.tsv"
        trace.write_text("")
        env["REPLAY_LOCK_TRACE"] = str(trace)
        t=time.monotonic()
        p=subprocess.run(["bash",str(self.trusted/"tools/git_merge.sh")],cwd=work,env=env,capture_output=True,timeout=900)
        row["writer_seconds"]=time.monotonic()-t
        acquired = None
        for line in trace.read_text().splitlines():
            before, after, op, fd, rc = line.split("\t")
            if rc != "0":
                continue
            if op == "-w":
                field = "main_lock_wait" if fd == "8" else "path_lock_wait"
                row[field] = row.get(field, 0) + float(after) - float(before)
                if fd == "8":
                    acquired = float(after)
            elif op == "-u" and fd == "8" and acquired is not None:
                row["main_lock_held"] = row.get("main_lock_held", 0) + float(before) - acquired
                acquired = None
        log=p.stderr.decode(errors="replace")
        if "group push refused" in log:
            raise RuntimeError(f"unexpected local push refusal for {e['pr']}: {log[-500:]}")

        group=re.search(r"group commit: (\d+) merges.*?fetch=([\d.]+)s build=([\d.]+)s push=([\d.]+)s",log)
        if group: row["writer_group"]=[int(group[1]),*map(float,group.groups()[1:])]
        prepared=re.search(r"prepared=(\d+)",log)
        if prepared: row["prepared"]=int(prepared[1])
        if p.returncode==0:
            # The external acknowledgement is modeled, including time occupying a slot.
            time.sleep(0.5/self.speed)
            return dict(row,outcome="merged",path=e["path"],blob=e["blob"],commit=p.stdout.decode().strip())
        if p.returncode==2 and ("already on main" in log or "not shorter" in log):
            return dict(row,outcome="duplicate" if "already on main" in log else "not_shorter")
        if "head moved" in log:return dict(row,outcome="stale")
        raise RuntimeError(f"writer failed for {e['pr']}: {log[-500:]}")

    def execute(self,workers,output):
        events = self.fixture["events"]
        arrivals = []
        for index, e in enumerate(events):
            checks = e.get("checks", [e])
            for order, check in enumerate(checks):
                arrivals.append((check["ready"], index, order, check))
        arrivals.sort(key=lambda a:a[:3])
        ready = []
        waiting = {}
        dispatched_heads = set()
        active = {}
        pos = 0
        slots = list(range(workers))
        results = []
        started = self.started = time.monotonic()
        report_at = 0
        with output.open("w",buffering=1) as log, concurrent.futures.ThreadPoolExecutor(max_workers=workers) as pool:
            while pos < len(arrivals) or ready or active:
                now = (time.monotonic() - started) * self.speed
                while pos < len(arrivals) and arrivals[pos][0] <= now:
                    stamp, index, order, check = arrivals[pos]
                    pos += 1
                    e = events[index]
                    if order == 0 and self.ref_prs[e["pr"]] > 1:
                        with self.lock:
                            if e["checked"] > self.refs[e["pr"]][0]:
                                git(self.mirror,"update-ref",f"refs/pull/{e['pr']}/head",e["head"],env=self.env)
                                self.refs[e["pr"]] = (e["checked"],e["head"])
                    priority = check.get("priority",int(check["kind"]=="green"))
                    if index in dispatched_heads or (index in waiting and waiting[index][0] <= priority):
                        continue
                    item = dict(e, kind=e.get("override",check["kind"]), reason_hash=check.get("reason_hash",""))
                    waiting[index] = (priority, order, item)
                    heapq.heappush(ready,(priority,e["pr"],index,order))
                while slots and ready:
                    _, _, index, order = heapq.heappop(ready)
                    if index not in waiting or waiting[index][1] != order:
                        continue
                    _, _, item = waiting.pop(index)
                    slot = slots.pop()
                    dispatched_heads.add(index)
                    future = pool.submit(self.process,item,slot)
                    active[future] = (slot,now)
                if now>=report_at:
                    print(f"t={now:.0f}s completed={len(results)} waiting={len(waiting)} active={len(active)}",flush=True)
                    report_at=now+60
                timeout=min(1, max(0,(arrivals[pos][0]-now)/self.speed)) if pos<len(arrivals) else 1
                if not active:
                    time.sleep(timeout);continue
                completed,_=concurrent.futures.wait(active,timeout=timeout,return_when=concurrent.futures.FIRST_COMPLETED)
                for f in completed:
                    slot,dispatch=active.pop(f);slots.append(slot)
                    r=f.result();r.update(dispatched=round(dispatch,3),finished=round((time.monotonic()-started)*self.speed,3))
                    results.append(r);log.write(json.dumps(r,separators=(",",":"))+"\n")
        chain = git(self.mirror, "log", "--first-parent", "--format=%H %P",
                    f"{self.fixture['base']}..refs/heads/main").decode().splitlines()
        merges = {r["commit"]:r["head"] for r in results if r["outcome"]=="merged"}
        if len(merges) != len(chain):
            raise ValueError("unexpected commits on the private mirror")
        last = self.fixture["base"]
        by_commit = {r["commit"]:r for r in results if r["outcome"]=="merged"}
        for index, line in enumerate(reversed(chain)):
            commit, parent, submitted = line.split()
            if parent != last or merges.get(commit) != submitted:
                raise ValueError("unexpected parent in replay merge chain")
            by_commit[commit]["merge_order"] = index
            last = commit
        self.final_tree = git(self.mirror, "rev-parse", "refs/heads/main^{tree}").decode().strip()
        with output.open("w") as f:
            for r in results:
                f.write(json.dumps(r, separators=(",",":"))+"\n")
        return results


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("fixture",type=Path);p.add_argument("variant",choices=["reference","compact"])
    p.add_argument("output",type=Path);p.add_argument("--slots",type=int,default=32)
    p.add_argument("--smoke",action="store_true")
    args=p.parse_args();fixture=json.loads(gzip.decompress(args.fixture.read_bytes()))
    if args.smoke:
        fixture["events"]=[e.copy() for e in fixture["events"] if e["kind"]=="green" and 37023<=e["pr"]<=37060][:12]
        for e in fixture["events"]:e["ready"]=0
    if Path("/tmp/oma-merge-spool").exists():
        raise RuntimeError("the replay needs a fresh isolated Linux runner")
    args.output.mkdir(exist_ok=True,parents=True)
    with tempfile.TemporaryDirectory(prefix="queue-replay-") as temp:
        scratch=Path(temp);source=HERE.parents[1]
        mirror=hydrate(source,fixture,scratch)
        start=time.monotonic();replay=Replay(fixture,scratch,mirror,args.variant,args.slots,10 if args.smoke else 1)
        print("Prepared isolated runner in",round(time.monotonic()-start,1),"s",flush=True)
        r=replay.execute(args.slots,args.output/"decisions.jsonl")
        if len(r) != len(fixture["events"]):
            raise ValueError("missing replay results")
        summary=dict(final_tree=replay.final_tree,variant=args.variant,slots=args.slots,inputs=len(r),
                     runner_image=os.getenv("ImageOS"),image_version=os.getenv("ImageVersion"),cpus=len(os.sched_getaffinity(0)),
                     lint_source=git(mirror,"rev-parse",fixture["base"]+":tools/lint.py").decode().strip(),
                     writer_source=git(mirror,"rev-parse",fixture["base"]+":tools/git_merge.sh").decode().strip(),
                     runtime=max(x["finished"] for x in r),decided_in_hour=sum(x["finished"]<=3600 and x["outcome"] in TERMINAL for x in r),
                     outcome_counts=dict(Counter(x["outcome"] for x in r)),fixture_sha256=hashlib.sha256(args.fixture.read_bytes()).hexdigest())
        if args.smoke and (summary["outcome_counts"].get("merged",0) < 1 or not any(x.get("writer_group") for x in r)):
            raise ValueError("smoke run did not exercise a successful local group push")
        print(json.dumps(summary),flush=True)
        (args.output/"summary.json").write_text(json.dumps(summary,indent=2)+"\n")


if __name__=="__main__":main()
