"""Measure recovery of existing private review checkouts as trusted main advances."""
import json
import os
from pathlib import Path
import shutil
import subprocess
import time

root = Path(os.environ["GITHUB_WORKSPACE"])
base = root / "base"
remote = "https://github.com/lefttosolve2/open-math-agents.git"
def git(*args):
    return subprocess.check_output(["git", "-C", base, *args]).decode().strip()
# Resolve the pinned fixtures in the harness repository before switching base.
pins = json.loads((base / "diagnostics/refresh-pins.json").read_text())
control = root / "control"
control.mkdir()
copy_script = control / "workers.sh"
shutil.copyfile(base / "diagnostics/warm-pair.sh", control / "warm.sh")
loop = (base / "tools/merger_loop.sh").read_text()
sync_code = loop[loop.index("sync_slot() {"):].split("\n}", 1)[0] + "\n}\n"
(control / "sync.sh").write_text(sync_code)
shutil.copyfile(base / "tools/merger_workers.sh", copy_script)
git("fetch", "-q", "--depth=1", remote, *pins)
def checkout(commit):
    git("reset", "-q", "--hard", commit)
    (base / ".github/merger-sparse-slots").write_text("use 32 4102444800\n")
def sync(slot):
    t = time.monotonic()
    subprocess.run(["bash", "-ec", 'source "$ROOT/control/workers.sh"; copy_review_checkout "$1"', "bench", str(slot)], env=dict(os.environ, ROOT=str(root)), check=True)
    return round(time.monotonic() - t, 3)
def record_controls():
    # Match a production main checkout, where the control files are committed.
    git("add", ".github/merger-sparse-slots", ".github/merger-warm-checkouts")
    git("-c", "user.name=fixture", "-c", "user.email=fixture@localhost", "commit",
        "--allow-empty", "--quiet", "-m", "Pin the checkout replay controls")

checkout(pins[0])
(base / ".github/merger-warm-checkouts").write_text("off 4102444800\n")
record_controls()
for slot in range(1,9):
    sync(slot)
    folder = root / f"base_{slot}"
    (folder / "proofs").mkdir(exist_ok=True)
    (folder / "proofs/checkout-bench-old.lean").write_text("stale\n")
    subprocess.run(["git", "-C", folder, "fetch", "-q", "--depth=1", remote, pins[1]], check=True)
checkout(pins[1])
workers = int(os.environ["COPY_WORKERS"])
mode={1:"off",2:"pair",4:"four"}[workers]
(base/".github/merger-warm-checkouts").write_text(f"{mode} 4102444800\n")
record_controls()
begin = time.monotonic()
subprocess.run(["bash", control/"warm.sh"], check=True)
elapsed = round(time.monotonic()-begin,3)
timings = [[int(v) for v in line.split()] for line in (root/"timing.txt").read_text().splitlines()]
for slot in range(1,9):
    folder = root / f"base_{slot}"
    assert subprocess.check_output(["git","-C",folder,"write-tree"]).decode().strip()==git("rev-parse","HEAD^{tree}")
    assert not (folder/"proofs/checkout-bench-old.lean").exists()
    dirty = subprocess.check_output(["git", "-C", folder, "status", "--porcelain", "--untracked-files=all"])
    assert not dirty, (slot, dirty[:1000])
(root/"refresh-times.json").write_text(json.dumps(dict(workers=workers, elapsed=elapsed, ready_ms=timings))+"\n")
