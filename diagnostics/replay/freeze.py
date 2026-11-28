"""Freeze the Nov 28 merger hour from the saved checkpoints and workflow exports."""
import argparse
import collections
from datetime import datetime, timezone
import hashlib
import json
from pathlib import Path
import re
import gzip
import subprocess


START_STATE = "fedd3c714fee97f9c10e3fd4ba39321dd6c9e08e"
BASE = "b2f7e538de509ae53749c2e555c3bbce2a3986a9"
PATH = re.compile(r"(?:proofs|statements|reductions)/[A-Za-z0-9_.'-]+\.lean")
ATTEMPT = re.compile(r"(\S+) #(\d+) run (.+)\.(\d+): (\d+)s (.*?)Tphases=(.*?)exit (\d+) *(.*)")
GROUP = re.compile(r"group commit: (\d+) merges .*?fetch=([\d.]+)s build=([\d.]+)s push=([\d.]+)s")


def epoch(value):
    return datetime.fromisoformat(value.replace("Z", "+00:00")).timestamp()


def git(*args, stdin=None):
    return subprocess.check_output(["git", *args], input=stdin, text=True)


def rows(text):
    return [line.split("\t") for line in text.splitlines() if line]


def recover_file(store, head, main_parents, merge):
    local = ["--git-dir=" + str(store)]
    if merge:
        # A historical two-parent, one-path merge identifies the exact file
        # when the PR has disappeared. Check it against the pinned blob below.
        diff = git("diff","--name-status","--no-renames",merge+"^1",merge)
    else:
        # Reading commit headers also works for shallow input packs when the
        # parent object is available from the complete historical checkout.
        queue = collections.deque([head])
        visited = set()
        while queue:
            anchor = queue.popleft()
            if anchor in main_parents:
                break
            if anchor in visited:
                continue
            visited.add(anchor)
            proc = subprocess.run(["git",*local,"cat-file","-p",anchor],capture_output=True,text=True)
            if proc.returncode:
                continue
            queue.extend(re.findall(r"^parent ([0-9a-f]{40})$",proc.stdout,re.M))
        else:
            return None
        diff = git(*local,"diff","--no-renames","--name-status",anchor,head)
    lines = diff.splitlines()
    if len(lines) != 1:
        return None
    status, path = lines[0].split("\t",1)
    if PATH.fullmatch(path) and (status=="A" or status=="M" and path.startswith("proofs/")):
        if merge and git("rev-parse",merge+":"+path) != git(*local,"rev-parse",head+":"+path):
            raise ValueError("landed blob differs from checked head")
        return path, "new" if status=="A" else "replace"


def prepare(args):
    start = int(git("show", START_STATE + ":saved"))
    end = start + 3600
    history = sorted(rows(args.history.read_text()))
    checkpoints = [(epoch(d), sha) for d, sha, _ in history if start-400 < epoch(d) < end+400]
    lookup = {r[0]: r for r in rows(args.runs.read_text())}
    initial = set()
    seen = set()
    first_seen = {}
    for published, sha in checkpoints:
        saved = int(git("show", sha + ":saved"))
        for row in rows(git("show", sha + ":queue.tsv")):
            lookup[row[0]] = row
            if sha == START_STATE:
                initial.add(row[0])
            if start <= saved <= end:
                seen.add(row[0])
                first_seen.setdefault(row[0], saved)
    active = {k for k, r in lookup.items() if r[5] in ("success","failure") and start <= epoch(r[4]) < end}
    done = set(git("show", START_STATE + ":done.list").splitlines())
    batch = json.loads(args.batch.read_text())
    observed = {}
    reported_pr = {}
    groups = []
    window = []
    for line in args.log.read_text().splitlines():
        match = ATTEMPT.match(line.lstrip("\ufeff"))
        if not match or not start <= epoch(match[1]) < end:
            continue
        stamp, number, run, attempt, elapsed, group, phases, rc, tag = match.groups()
        if run not in lookup and run.startswith("b"):
            v = batch[run]
            if int(number) != v["pr"] or not v["head"].startswith(run.split("-")[1]):
                raise ValueError("batch artifact identity mismatch")
            lookup[run] = [run, v["head"], attempt, "", datetime.fromtimestamp(v["time"], timezone.utc).isoformat(),
                           "success" if v["verdict"]=="accepted" else "failure", "batch #" + number]
        if run not in lookup:
            raise ValueError(f"missing saved check for run {run}")
        times = dict((k,int(v)) for k,v in re.findall(r"([a-z]+)=(\d+)",phases))
        reported_pr[run] = int(number)
        observed[run] = [int(elapsed), times, tag, int(rc), epoch(stamp)-start]
        window.append([int(number),lookup[run][1],tag,int(rc)])
        m = GROUP.search(group)
        if m:
            groups.append([int(m[1]), *map(float,m.groups()[1:])])
    verified_prs = json.loads(args.prs.read_text()) if args.prs else {}
    grouped = collections.defaultdict(list)
    for key in sorted(initial | seen | active | observed.keys()):
        r = lookup[key]
        if r[5] not in ("success","failure") or epoch(r[4]) >= end:
            continue
        n = re.fullmatch(r"(?:check-proof|batch) #(\d+)",r[6])
        number = int(n[1]) if n else reported_pr.get(key, verified_prs.get(r[1]))
        if number is None and (args.errors / key).is_file():
            number = json.loads((args.errors / key).read_text())["pr"]
        if number is None:
            raise ValueError("unidentified queue row "+str(r[:2]))
        grouped[number,r[1]].append(r)
    metadata = json.loads(args.metadata.read_text())
    output = []
    unknown = []
    provenance = collections.Counter()
    historical = {}
    # Independent merge evidence comes from the historical first-parent chain.
    for line in git("log", "--first-parent", "--format=%ct%x09%P%x09%s",
                    BASE+".."+args.end_main).splitlines():
        stamp, parents, subject = line.split("\t", 2)
        pr = re.search(r"\(#(\d+)\)$", subject)
        if pr and len(parents.split()) == 2:
            historical[int(pr[1]), parents.split()[1]] = int(stamp) - start

    main_parents = set(git("log","--first-parent","--format=%H",args.end_main).splitlines())
    merged_commits = {}
    for line in git("log","--first-parent","--format=%H %P",BASE+".."+args.end_main).splitlines():
        ids = line.split()
        if len(ids) == 3:
            merged_commits[ids[2]] = ids[0]
    files = collections.defaultdict(list)
    for (number, head), records in sorted(grouped.items()):
        info = metadata.get(str(number))
        checked = min(epoch(r[4]) for r in records)
        def available(r):
            if r[0] in initial:
                return 0
            if epoch(r[4]) >= start:
                return epoch(r[4]) - start
            observed_at = observed[r[0]][4]-observed[r[0]][0] if r[0] in observed else 3600
            return max(0, min(first_seen.get(r[0],end)-start, observed_at))

        releases = []
        for r in records:
            is_batch = r[0].startswith("b")
            priority = int(is_batch or r[5]=="success")
            kind = "green" if r[5]=="success" else "check_failed"
            reason = ""
            error = args.errors / r[0]
            if kind=="check_failed" and error.is_file():
                verified = json.loads(error.read_text())
                if verified["pr"] == number:
                    kind = "check_" + verified["verdict"]
                    reason = verified["reason_hash"]
            if is_batch and r[0] in batch:
                v = batch[r[0]]
                if (v["pr"],v["head"]) != (number,head):
                    raise ValueError("batch head mismatch")
                kind = "green" if v["verdict"]=="accepted" else "check_"+v["verdict"]
                reason = v["reason_hash"]
            obs = observed.get(r[0])
            if kind=="check_failed" and obs and obs[2]=="REJECTED":
                kind="check_rejected"
            releases.append(dict(ready=round(available(r),3), priority=priority, kind=kind, reason_hash=reason))
        releases.sort(key=lambda r:(r["ready"],r["priority"],r["kind"]))
        first = releases[0]
        event = dict(pr=number, head=head, checked=round(checked-start,3), **first)
        event["seed"] = any(r[0] in initial for r in records)
        # Additional check completions can raise a queued head's priority.
        # A later green result cannot lend its verdict to an earlier red check.
        event["checks"] = releases
        completions = [observed[r[0]] for r in records if r[0] in observed]
        timed = next((c for c in completions if "lintprep" in c[1]), None)
        terminal = []
        for elapsed, phases, tag, rc, finished in completions:
            if rc != 0:
                continue
            if tag in ("merged by git","already on main","REJECTED"):
                terminal.append([round(finished,3),tag])
        if terminal:
            event["logged_terminals"] = sorted(terminal)
        if (number,head) in historical:
            event["historical_merge"] = historical[number,head]
        if completions:
            c = timed or completions[0]
            event["observed_pre_seconds"] = c[1].get("lintprep",c[0])

        if f"pr.{number}.{head}" in done:
            event["override"] = "previously_recorded"
        elif info and info["closedAt"] and epoch(info["closedAt"]) < start:
            event["override"] = "previously_disposed"
        elif info and not info["mergedAt"] and info["closedAt"]:
            event["closed_at"] = round(epoch(info["closedAt"])-start,3)
        if not event.get("override") and completions and not timed:
            if any(c[2]=="skip: stale" for c in completions):
                event["override"] = "stale"
            elif all(set(c[1]) <= {"pr","end"} for c in completions):
                event["override"] = "previously_disposed"
        if not event.get("override") and any(r["kind"]=="green" for r in releases):
            if info and info["headRefOid"] == head:
                if info["baseRefName"] != "main":
                    event["override"] = "other_base"
                elif info["changedFiles"] == 1 and len(info["files"]["nodes"]) == 1:
                    f = info["files"]["nodes"][0]
                    path, action = f["path"], f["changeType"]
                    if PATH.fullmatch(path) and (action=="ADDED" or action=="MODIFIED" and path.startswith("proofs/")):
                        event["path"] = path
                        event["mode"] = "new" if action=="ADDED" else "replace"
                        files[head,path].append(event)
                        provenance["verified_pr_diff"] += 1
                    else:
                        event["override"] = "invalid_diff"
                else:
                    event["override"] = "invalid_diff"
            else:
                merge = merged_commits.get(head) if (number,head) in historical else None
                recovered = recover_file(args.objects,head,main_parents,merge)
                if recovered:
                    path, mode = recovered
                    event.update(path=path,mode=mode)
                    files[head,path].append(event)
                    provenance["verified_merge" if merge else "historical_fork_point"] += 1
            if not event.get("path") and not event.get("override"):
                event["override"] = "input_unresolved"
                unknown.append([number,head])
        if event.get("override"):
            event["kind"] = event["override"]
        output.append(event)
    keys = list(files)
    blobs = git("--git-dir="+str(args.objects),"cat-file","--batch-check=%(objectname) %(objecttype) %(objectmode)",
                stdin="".join(f"{h}:{p}\n" for h,p in keys)).splitlines()
    for k, line in zip(keys,blobs,strict=True):
        items = line.split()
        if len(items)!=3 or items[1] != "blob" or items[2] not in {"100644","100755"}:
            raise ValueError(f"unverified submission {k}: {line}")
        for event in files[k]:
            event["blob"] = items[0]
    result=dict(version=2,base=BASE,checkpoint=START_STATE,start=start,seconds=3600,slots=32,
                end_main=args.end_main,case_count=len(output),seed_rows=len(initial),paths=dict(provenance),
                distinct_logged_heads=len({(n,h) for n,h,_,_ in window}),
                logged_attempts=len(window),historical_git_merges=sum(t=="merged by git" for _,_,t,_ in window),
                groups=groups,events=output,unresolved=unknown,
                prior_marker_count=len(done),source_log_sha256=hashlib.sha256(args.log.read_bytes()).hexdigest())
    return result


if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    for field in ("history","log","runs","objects","errors","output"):
        parser.add_argument("--"+field, type=Path, required=True)
    parser.add_argument("--prs",type=Path, help="PR numbers verified against the GitHub commit pulls endpoint")
    parser.add_argument("--batch",type=Path,required=True,help="verified batch records from the producing workflow")
    parser.add_argument("--metadata",type=Path,required=True,help="PR head, base, closure and changed files from GitHub")
    parser.add_argument("--end-main",required=True,help="last main commit at the end of the hour")
    args=parser.parse_args()
    result=prepare(args)
    data = (json.dumps(result,separators=(",",":"))+"\n").encode()
    args.output.write_bytes(gzip.compress(data,mtime=0) if args.output.suffix==".gz" else data)
    print({k:result[k] for k in ["case_count","logged_attempts","distinct_logged_heads","historical_git_merges"]},
          "unresolved",len(result["unresolved"]), "kinds",collections.Counter(x["kind"] for x in result["events"]))
