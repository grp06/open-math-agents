"""Compare two ways of advancing existing, private review checkouts."""
from pathlib import Path
from time import monotonic
import json
import os
import subprocess

root = Path(os.environ["GITHUB_WORKSPACE"])
base = root / "base"
remote = "https://github.com/lefttosolve2/open-math-agents.git"
pins = ["7fd1ed63e1c6d3df566033ccd04f6d58b5d42f1b",
        "5a3256eb74598260b5c65b56411d29abb136d065",
        "a7e8a2531b4791955299851338e944ef7e4ee5ff"]
def git(directory, *args):
    return subprocess.check_output(["git", "-C", directory, *args]).strip()
def ordinary(slot):
    subprocess.run(["bash", "-ec", 'source "$ROOT/base/tools/merger_workers.sh"; copy_review_checkout "$1"', "bench", str(slot)], env={**os.environ,"ROOT":str(root)}, check=True)
def local_fetch(directory, pin):
    git(directory, "fetch", "-q", "--depth=1", "--no-tags", "--update-shallow", base.as_uri(), pin)
    assert git(directory, "rev-parse", "FETCH_HEAD").decode() == pin
    git(directory, "reset", "--hard", "-q", pin)
    git(directory, "clean", "-ffdqx")
    git(directory, "sparse-checkout", "reapply")

# Both groups start with the same immutable base. The test operates on local
# private copies and a read-only upstream. No ref is pushed.
git(base, "fetch", "-q", "--no-tags", "--depth=1", remote, *pins)
def with_stable_policy(pin):
    git(base, "reset", "-q", "--hard", pin)
    (base / ".github/merger-sparse-slots").write_text("use 32 4102444800\n")
    git(base, "add", ".github/merger-sparse-slots")
    git(base, "-c", "user.name=fixture", "-c", "user.email=fixture@localhost", "commit",
        "-qm", "Keep the comparison independent of the wall clock")
    return git(base, "rev-parse", "HEAD").decode()
with_stable_policy(pins[0])
for slot in (1, 2):
    ordinary(slot)
rows=[]
for index, production_pin in enumerate(pins[1:]):
    pin = with_stable_policy(production_pin)
    outcomes = {}
    for slot in ((1,2) if index == 0 else (2,1)):
        directory = root / f"base_{slot}"
        (directory / "tools/lint.py").write_text("stale local copy\n")
        for extra in ("proofs/refresh-leftover.lean", "reductions/refresh-leftover.lean", "statements/refresh-leftover.lean"):
            (directory / extra).parent.mkdir(exist_ok=True)
            (directory / extra).write_text("untracked\n")
        name = "source fetch" if slot == 2 else "ordinary"
        start = monotonic()
        if slot == 2: local_fetch(directory, pin)
        else: ordinary(slot)
        elapsed = monotonic() - start
        assert git(directory,"rev-parse","HEAD").decode() == pin
        assert git(directory,"write-tree") == git(base,"rev-parse","HEAD^{tree}")
        assert not git(directory,"status","--porcelain","--untracked-files=all")
        assert not (directory/"proofs").exists() or not list((directory/"proofs").iterdir())
        assert (directory/"tools/lint.py").read_bytes() == (base/"tools/lint.py").read_bytes()
        for path in ("tools","data","reductions","statements"):
            assert git(directory,"diff","--exit-code",pin,"--",path) == b""
        assert git(directory,"remote","get-url","origin") == git(base,"remote","get-url","origin")
        outcomes[name]=round(elapsed,3)
    rows.append(dict(source=production_pin, fixture=pin, seconds=outcomes))
    print(rows[-1],flush=True)
(root/"measurements.json").write_text(json.dumps(rows,indent=2)+"\n")
