"""Inspect the leases of earlier reviews and preserve in-flight rows in checkpoints."""
import fcntl
import os
import sys
import tempfile
import time
from pathlib import Path


def blocker(lease, path):
    try:
        other = Path(str(lease) + ".path").read_text().strip()
    except FileNotFoundError:
        other = ""
    if other and other != path:
        return None
    try:
        with lease.open("rb") as handle:
            try:
                fcntl.flock(handle, fcntl.LOCK_EX | fcntl.LOCK_NB)
            except BlockingIOError:
                return "same" if other else "unknown"
    except FileNotFoundError:
        pass
    return None


def wait_for_turn(mode, ticket, path):
    # A subsequently admitted worker can only have a higher sequence number.
    earlier = [p for p in ticket.parent.glob("*.lock") if p.name < ticket.name]
    encountered = set()
    while earlier:
        blocked = [(p, blocker(p, path)) for p in earlier]
        earlier = [p for p, reason in blocked if reason]
        encountered.update(reason for _, reason in blocked if reason)
        if mode == "observe" or not earlier:
            break
        time.sleep(0.1)
    print("same" if "same" in encountered else "unknown" if encountered else "clear")


def saved_rows(directory):
    rows = {}
    for item in sorted(directory.glob("[!.]*")):
        try:
            row = item.read_bytes().rstrip(b"\n")
        except FileNotFoundError:
            continue
        fields = row.split(b"\t")
        if len(fields) < 7 or item.name.encode() != fields[0] + b"." + fields[2]:
            raise ValueError("invalid saved review row")
        rows[item.name.encode()] = row
    return rows


def checkpoint(directory, destination):
    # A worker's run marker is provisional until its attempt returns. Preserve
    # the original row across a crash, along with any terminal PR + head marker.
    rows = saved_rows(directory)
    if not rows:
        return
    queue = destination / "queue.tsv"
    queued = queue.read_bytes().splitlines()
    queued_rows = set(queued)
    missing = [r for r in rows.values() if r not in queued_rows]
    if missing:
        queue.write_bytes(b"\n".join(missing + queued) + b"\n")
    done = destination / "done.list"
    done.write_bytes(b"".join(line for line in done.read_bytes().splitlines(keepends=True)
                             if line.rstrip(b"\n") not in rows))


def recover(root, now, active):
    # A row outlives a killed worker. Feed it back through the ordinary spool.
    # Keep the row until an attempt finishes; a crash at any point can replay it.
    directory = root / "review-rows"
    eligible = []
    for key, row in saved_rows(directory).items():
        name = key.decode("ascii")
        if name in active:
            continue
        item = directory / name
        # The run title is a scheduling hint. Only the worker that resolves the
        # trusted PR number acknowledges the row, including on an already-done head.
        try:
            modified = item.stat().st_mtime
        except FileNotFoundError:
            continue
        if now - modified >= 120:
            eligible.append((modified, name, row))

    # Repeated failures at the beginning of the directory can fill every sweep. Rotate the bounded
    # retry allowance by last attempt; normal dispatch still sorts the spool.
    attempts = 0
    for _, name, row in sorted(eligible):
        try:
            os.utime(directory / name, None)
        except FileNotFoundError:
            continue
        with tempfile.NamedTemporaryFile(dir=root / "spool", prefix=".retry-", delete=False) as staged:
            staged.write(row + b"\n")
        (root / "done" / name).unlink(missing_ok=True)
        os.replace(staged.name, root / "spool" / ("c." + Path(staged.name).name[1:]))
        attempts += 1
        if attempts == 8:
            break


if __name__ == "__main__":
    if sys.argv[1] == "checkpoint":
        checkpoint(Path(sys.argv[2]), Path(sys.argv[3]))
    elif sys.argv[1] == "recover":
        recover(Path(sys.argv[2]), int(sys.argv[3]), set(sys.argv[4:]))
    elif sys.argv[1] in ("observe", "use", "settle"):
        wait_for_turn(sys.argv[1], Path(sys.argv[2]), sys.argv[3])
    else:
        raise SystemExit("unknown operation")
