"""Run pinned submissions through the production sandbox with bounded parallelism."""
from collections import deque
from concurrent.futures import FIRST_COMPLETED, ThreadPoolExecutor, wait
from pathlib import Path
import json
import os
import subprocess as sp
import time

root = Path.cwd()
ws = Path(os.environ["WS"])
bc = Path(os.environ["BC"])
bc.mkdir(parents=True, exist_ok=True)
base = "f886cdbbef1686b14e98ec7d76639e8f3dc86d2a"
assert os.environ["GITHUB_REPOSITORY"] == "grp06/open-math-agents"
fixtures = json.loads((root / "fixture/diagnostics/lane-fixtures.json").read_text())
funcs = bc / "functions.sh"
script = (ws / "tools/batch_check.sh").read_text()
funcs.write_text(script[:script.index('case "$CMD" in')])

def git(*args, env=None):
    return sp.check_output(["git", "-C", ws, *args], env=env, text=True).strip()

assert git("rev-parse", "HEAD") == base
git("fetch", "-q", "--no-tags", "--depth=1", "--filter=blob:none", "origin",
    *[f["head"] for f in fixtures])
git("config", "user.name", "fixture")
git("config", "user.email", "fixture@localhost")
for f in fixtures:
    h, path, blob = f["head"], f["path"], f["blob"]
    assert git("rev-parse", f"{h}:{path}") == blob
    idx = {**os.environ, "GIT_INDEX_FILE": str(bc / f"index-{f['pr']}")}
    git("read-tree", base, env=idx)
    git("update-index", "--add", "--cacheinfo", f"100644,{blob},{path}", env=idx)
    f["merge"] = git("commit-tree", git("write-tree", env=idx), "-p", base, "-p", h, "-m", "Local timing fixture")

def shell(cmd, env):
    return sp.run(["bash", "-c", 'source "$FUNCTIONS"; ' + cmd], env={**os.environ, "FUNCTIONS":str(funcs), **env}, check=True)

def run_case(f, slot):
    work = bc / f"w-{f['pr']}"
    env = {"W": str(work), "PR": str(f["pr"]), "M":f["merge"], "CHECK_MEM":"2G" if slot == 3 else "6G"}
    start = time.monotonic()
    shell('if prepare "$W" "$PR" "$M"; then cat "$W/verdict.json"; exit 2; fi; sandbox "$W"', env)
    result = json.loads((work / "verdict.json").read_text())
    return dict(pr=f["pr"], slot=slot, cap=env["CHECK_MEM"], seconds=round(time.monotonic()-start,2),
                verdict=result["verdict"], reason=result.get("reason"), kind=result.get("kind"),
                theorem=result.get("theorem"), polarity=result.get("polarity"))

total_kib = int(next(line for line in Path("/proc/meminfo").read_text().splitlines() if line.startswith("MemTotal:")).split()[1])
with open(root/"lane-results.json","w") as output:
    json.dump({"memory_kib":total_kib,"phases":[]},output)
sp.run(["sudo","-n","systemd-run","--quiet","--scope","-p","MemoryMax=2G","-p","MemorySwapMax=0",
        "--uid="+str(os.getuid()),"--gid="+str(os.getgid()),"--","true"],check=True)
phases = []
first = int(os.environ["FIRST"])
for count in (first, 5-first):
    if count == 3 and total_kib < 15*1024**2:
        phases.append(dict(lanes=3, skipped="less than 15 GiB of RAM"))
        (root/"lane-results.json").write_text(json.dumps(dict(memory_kib=total_kib,phases=phases),indent=2)+"\n")
        continue
    started = time.monotonic()
    pending = deque(fixtures)
    runs = []
    with ThreadPoolExecutor(count) as pool:
        active = {}
        for slot in range(1,count+1):
            active[pool.submit(run_case,pending.popleft(),slot)] = slot
        while active:
            completed,_ = wait(active,return_when=FIRST_COMPLETED)
            for task in completed:
                slot = active.pop(task)
                runs.append(task.result())
                if pending: active[pool.submit(run_case,pending.popleft(),slot)] = slot
    assert (bc/"cap.ok").exists() and not (bc/"cap.no").exists()
    for row in runs:
        if row["verdict"] != "accepted":
            # Each historical fixture was accepted alone. Repeat an unsuccessful
            # concurrent check at the full production per-lane allowance.
            row["solo"]=run_case(next(f for f in fixtures if f["pr"]==row["pr"]),1)
    phases.append(dict(lanes=count,elapsed=round(time.monotonic()-started,2),runs=runs))
    (root/"lane-results.json").write_text(json.dumps(dict(memory_kib=total_kib,phases=phases),indent=2)+"\n")
    print(count,phases[-1]["elapsed"],[(r["pr"],r["verdict"]) for r in runs],flush=True)
    assert all(r.get("solo",r)["verdict"]=="accepted" for r in runs)
