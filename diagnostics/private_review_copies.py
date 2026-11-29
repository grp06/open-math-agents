"""Compare the production slot copy and a private Linux overlay on a frozen copy."""
from concurrent.futures import ThreadPoolExecutor
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import time

root = Path("fixture").resolve()
base = root / "base"
out = Path("checkout-comparison.json")
result = {"runner": os.environ.get("ImageVersion"), "trials": []}


def run(*args, env=None, cwd=None):
    return subprocess.check_output(args, env=env, cwd=cwd, text=True, timeout=180).strip()


def git(repo, *args):
    return run("git", "-C", repo, *args)


def size(path):
    return int(run("du", "-sm", path).split()[0])


def copy(slot):
    run("bash", "-eu", "-c", 'source "$ROOT/base/tools/merger_workers.sh"; copy_review_checkout "$1"',
        "_", str(slot), env={**os.environ, "ROOT": str(root)})


def confirm(dest, source, ordinal):
    assert git(dest, "rev-parse", "HEAD") == result["head"]
    assert git(dest, "write-tree") == result["tree"]
    assert git(dest, "status", "--porcelain", "--untracked-files=no") == ""
    assert git(dest, "sparse-checkout", "list") == source
    assert git(dest, "remote", "get-url", "origin") == git(base, "remote", "get-url", "origin")
    # The workers can write tracked and untracked files, refs, index, config
    # and objects concurrently. Each sees its own value even at the same path.
    value = f"private checkout {ordinal}"
    (dest / "tools/lint.py").write_text(value)
    (dest / "temporary.lean").write_text(value)
    git(dest, "config", "oma.private-slot", str(ordinal))
    git(dest, "add", "--", "tools/lint.py")
    tree = git(dest, "write-tree")
    commit = git(dest, "-c", "user.name=review", "-c", "user.email=review@example.com",
                 "commit-tree", tree, "-p", "HEAD", "-m", value)
    git(dest, "update-ref", "refs/oma/confirmation", commit)
    assert git(dest, "show", "refs/oma/confirmation:tools/lint.py") == value
    return commit


result.update(head=git(base, "rev-parse", "HEAD"), tree=git(base, "rev-parse", "HEAD^{tree}"),
              filesystem=run("findmnt", "-T", base, "-n", "-o", "FSTYPE"), base_mb=size(base))
out.write_text(json.dumps(result))
free = shutil.disk_usage(root).free // (1024 * 1024)
count = min(8, (free - 4096) // max(result["base_mb"], 1))
assert count >= 2, (free, count)
original = hashlib.sha256((base / "tools/lint.py").read_bytes()).digest()
for turn, kind in enumerate(("ordinary", "overlay", "overlay", "ordinary")):
    stage = root / f"trial-{turn}"
    stage.mkdir()
    ready = []
    mounted = set()
    dirs = [root / f"base_{i}" for i in range(1, count + 1)]
    # All arms start with empty slot directories. The current roll-out selects
    # two active copies only for warm dirs. Measuring two baselines concurrently
    # gives the ordinary cold arm the same or more preparation parallelism.
    t = time.monotonic()
    try:
        if kind == "overlay":
            copy(1)
            frozen = stage / "lower"
            dirs[0].rename(frozen)
            lower_finished = time.monotonic() - t

        def prepare(i):
            dest = dirs[i]
            if kind == "ordinary":
                copy(i + 1)
            else:
                upper, work = stage / f"upper-{i}", stage / f"work-{i}"
                for p in (dest, upper, work):
                    p.mkdir()
                opts = f"lowerdir={frozen},upperdir={upper},workdir={work}"
                run("sudo", "-n", "mount", "-t", "overlay", "overlay", "-o", opts, dest)
                mounted.add(dest)
            return round(time.monotonic() - t, 3)

        with ThreadPoolExecutor(max_workers=2) as pool:
            ready = list(pool.map(prepare, range(count)))
        elapsed = time.monotonic() - t
        source = git(dirs[0], "sparse-checkout", "list")
        used = (int(run("sudo", "-n", "du", "-sm", stage).split()[0]) if kind == "overlay"
                else sum(size(dest) for dest in dirs))
        with ThreadPoolExecutor(max_workers=4) as pool:
            commits = list(pool.map(lambda i: confirm(dirs[i], source, i + 1), range(count)))
        assert len(set(commits)) == count
        for i, dest in enumerate(dirs):
            assert git(dest, "rev-parse", "refs/oma/confirmation") == commits[i]
            assert git(dest, "config", "oma.private-slot") == str(i + 1)
            assert (dest / "temporary.lean").read_text() == (dest / "tools/lint.py").read_text() == f"private checkout {i + 1}"
        (dirs[0] / "tools/verdict_one.sh").unlink()
        assert all((d / "tools/verdict_one.sh").is_file() for d in dirs[1:])
        if kind == "overlay":
            assert (frozen / "tools/verdict_one.sh").is_file()
            assert hashlib.sha256((frozen / "tools/lint.py").read_bytes()).digest() == original
            assert not (frozen / "temporary.lean").exists()
        assert hashlib.sha256((base / "tools/lint.py").read_bytes()).digest() == original
        assert not (base / "temporary.lean").exists()
        trial = dict(kind=kind, slots=count, ready_sec=ready, all_ready_sec=round(elapsed, 3), disk_mb=used,
                     isolated_trees=len(set(commits)), lower_sec=round(lower_finished, 3) if kind=="overlay" else None)
        result["trials"].append(trial)
        out.write_text(json.dumps(result, indent=2))
        print(trial, flush=True)
    finally:
        for dest in mounted:
            run("sudo", "-n", "umount", dest)
        for dest in dirs:
            if dest.exists():
                shutil.rmtree(dest)
        for workdir in stage.glob("work-*"):
            # OverlayFS creates root-only internal work directories on Linux.
            run("sudo", "-n", "chmod", "-R", "u+rwx", workdir)
            run("sudo", "-n", "chown", "-hR", f"{os.getuid()}:{os.getgid()}", workdir)
        shutil.rmtree(stage)
