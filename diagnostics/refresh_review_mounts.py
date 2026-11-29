"""Exercise private checkout replacement on a disposable GitHub-hosted runner."""
from concurrent.futures import ThreadPoolExecutor
from contextlib import contextmanager
import fcntl
import json
import os
from pathlib import Path
import shutil
import subprocess
import time

root = Path("fixture").resolve()
source = root / "base"
pool = root / "private-copies"
pool.mkdir(mode=0o700)
phase = []
counts = {"snapshots": 0, "ordinary": 0}


def call(*args, **kwargs):
    return subprocess.check_output(args, text=True, timeout=90, **kwargs).strip()


def git(path, *args):
    return call("git", "-C", path, *args)


@contextmanager
def lock(name):
    with (pool / name).open("a+b") as file:
        fcntl.flock(file, fcntl.LOCK_EX)
        yield


def destination(slot):
    assert type(slot) is int and 1 <= slot <= 8
    return root / f"base_{slot}"


def ordinary(dest):
    # Match the sparse checkout and complete objects of the production fixture.
    assert not os.path.ismount(dest)
    dest.mkdir(exist_ok=True)
    call("rsync", "-a", "--delete", "--delete-excluded", "--exclude=/proofs/", str(source) + "/", str(dest) + "/")
    git(dest, "sparse-checkout", "set", "--no-cone", "/*", "!/proofs/")


def unmount(slot):
    dest = destination(slot)
    state = pool / f"slot-{slot}"
    if os.path.ismount(dest):
        assert state.is_dir() and call("findmnt", "--mountpoint", dest, "-n", "-o", "FSTYPE") == "overlay"
        flags = call("findmnt", "--mountpoint", dest, "-n", "-o", "FS-OPTIONS").split(",")
        assert "upperdir=" + str(state / "upper") in flags
        call("sudo", "-n", "umount", "--", dest)
    assert not os.path.ismount(dest)
    if state.is_dir():
        work = state / "work"
        if work.exists():
            call("sudo", "-n", "chmod", "-R", "u+rwx", work)
            call("sudo", "-n", "chown", "-hR", f"{os.getuid()}:{os.getgid()}", work)
        shutil.rmtree(state)


def clean():
    # Serialized with preparation and mounts. A slot under preparation pins
    # its lower before the mount, so interruption always errs toward retaining it.
    live = {p.read_text() for p in pool.glob("slot-*/generation")}
    for lower in pool.glob("lower-*"):
        if lower.name not in live:
            shutil.rmtree(lower)


def refresh(slot, enabled=True, interrupt=None, deny_mount=False):
    dest = destination(slot)
    with lock(f"lease-{slot}"), lock("generation.lock"):
        unmount(slot)
        if enabled:
            head = git(source, "rev-parse", "HEAD")
            lower = pool / ("lower-" + head)
            if not lower.exists():
                scratch = pool / "preparing"
                if scratch.is_dir():
                    shutil.rmtree(scratch)
                ordinary(scratch)
                if interrupt == "copy":
                    return False
                scratch.rename(lower)
                counts["snapshots"] += 1
            state = pool / f"slot-{slot}"
            state.mkdir()
            (state / "generation").write_text(lower.name)
            for name in ("upper", "work"):
                (state / name).mkdir()
            dest.mkdir(exist_ok=True)
            options = f"lowerdir={lower},upperdir={state}/upper,workdir={state}/work"
            if interrupt == "before-mount":
                return False
            if not deny_mount:
                call("sudo", "-n", "mount", "-t", "overlay", "overlay", "-o", options, dest)
                if interrupt == "after-mount":
                    return False
                assert git(dest, "rev-parse", "HEAD") == head
                clean()
                return True
            unmount(slot)
        ordinary(dest)
        counts["ordinary"] += 1
        clean()
        return True


report = Path("checkout-lifecycle.json")
before = git(source, "rev-parse", "HEAD")
try:
    assert not refresh(1, interrupt="copy")
    assert not os.path.ismount(destination(1))
    start = time.monotonic()
    with ThreadPoolExecutor(max_workers=4) as workers:
        assert all(workers.map(refresh, [1, 2, 3, 4]))
    phase.append({"initial_slots": 4, "seconds": time.monotonic() - start})
    assert counts["snapshots"] == 1
    keep = destination(1)
    (keep / "tools/lint.py").write_text("slot-one-only")
    git(keep, "add", "--", "tools/lint.py")
    original_index = git(keep, "write-tree")
    git(keep, "update-ref", "refs/oma/pinned", before)
    untouched = (source / "tools/lint.py").read_bytes()
    assert (destination(2) / "tools/lint.py").read_bytes() == untouched
    # Simulate an ordinary, trusted main refresh in this runner-local fixture.
    changed = source / "tools/lifecycle-fixture"
    changed.write_text("second generation")
    git(source, "add", "--", "tools/lifecycle-fixture")
    git(source, "-c", "user.name=checkout fixture", "-c", "user.email=checkout@example.test",
        "commit", "-qm", "Second private checkout generation")
    after = git(source, "rev-parse", "HEAD")
    for slot, interrupt in ((2, "copy"), (3, "before-mount"), (4, "after-mount")):
        assert not refresh(slot, interrupt=interrupt)
        assert refresh(slot)
        dest = destination(slot)
        assert git(dest, "rev-parse", "HEAD") == after and (dest / "tools/lifecycle-fixture").read_text() == "second generation"
        assert git(dest, "rev-parse", "--absolute-git-dir") == str(dest / ".git")
        assert git(keep, "write-tree") == original_index and git(keep, "rev-parse", "refs/oma/pinned") == before
        assert not (keep / "tools/lifecycle-fixture").exists()
    assert len(list(pool.glob("lower-*"))) == 2
    assert refresh(1, enabled=False)
    assert not os.path.ismount(keep)
    assert git(keep, "rev-parse", "HEAD") == after and (keep / "tools/lint.py").read_bytes() == untouched
    assert git(keep, "for-each-ref", "refs/oma/pinned") == ""
    assert len(list(pool.glob("lower-*"))) == 1
    assert refresh(2, deny_mount=True) and not os.path.ismount(destination(2))
    assert git(destination(2), "write-tree") == git(source, "rev-parse", "HEAD^{tree}")
    assert counts == {"snapshots": 2, "ordinary": 2}
    phase.append({"changed_generations": 2, "interrupted_at": ["copy", "before-mount", "after-mount"],
                  "older_active_slot_isolated": True, "expired_and_unsupported_returned_to_ordinary": True})
finally:
    for slot in range(1, 5):
        unmount(slot)
    clean()
    assert not list(pool.glob("lower-*"))
    assert all(not os.path.ismount(destination(i)) for i in range(1, 5))
report.write_text(json.dumps({"before": before, "after": after, "counts": counts, "phases": phase,
                              "remaining_mounts": 0}, indent=2))
