"""Measure recovery of existing private review checkouts as trusted main advances."""
import concurrent.futures
import json
import os
from pathlib import Path
import shutil
import subprocess
import time

root = Path(os.environ["GITHUB_WORKSPACE"])
base = root / "base"
remote = "https://github.com/lefttosolve2/open-math-agents.git"
start = "9febf06232"
new = "c50be007f0"
def git(*args):
    return subprocess.check_output(["git", "-C", base, *args]).decode().strip()
# Resolve the pinned fixtures in the harness repository before switching base.
pins = json.loads((base / "diagnostics/refresh-pins.json").read_text())
copy_script = root / "copy.sh"
shutil.copyfile(base / "tools/merger_workers.sh", copy_script)
git("fetch", "-q", "--depth=1", remote, *pins)
def checkout(commit):
    git("reset", "-q", "--hard", commit)
    (base / ".github/merger-sparse-slots").write_text("use 2 4102444800\n")
def sync(slot):
    t = time.monotonic()
    subprocess.run(["bash", "-ec", 'source "$ROOT/copy.sh"; copy_review_checkout "$1"', "bench", str(slot)], env=dict(os.environ, ROOT=str(root)), check=True)
    return round(time.monotonic() - t, 3)
checkout(pins[0])
for slot in range(1,5):
    sync(slot)
    folder = root / f"base_{slot}"
    (folder / "proofs").mkdir(exist_ok=True)
    (folder / "proofs/checkout-bench-old.lean").write_text("stale\n")
    subprocess.run(["git", "-C", folder, "fetch", "-q", "--depth=1", remote, pins[1]], check=True)
checkout(pins[1])
begin = time.monotonic()
workers = int(os.environ["COPY_WORKERS"])
with concurrent.futures.ThreadPoolExecutor(max_workers=workers) as pool:
    futures = {pool.submit(sync, i): i for i in range(1,5)}
    timings = []
    for f in concurrent.futures.as_completed(futures):
        timings.append(dict(slot=futures[f], elapsed=f.result(), ready=round(time.monotonic()-begin,3)))
for slot in range(1,5):
    folder = root / f"base_{slot}"
    assert subprocess.check_output(["git","-C",folder,"write-tree"]).decode().strip()==git("rev-parse","HEAD^{tree}")
    assert not (folder/"proofs/checkout-bench-old.lean").exists()
    assert not subprocess.check_output(["git","-C",folder,"status","--porcelain","--untracked-files=no"])
(root/"refresh-times.json").write_text(json.dumps(dict(workers=workers, timings=timings))+"\n")
