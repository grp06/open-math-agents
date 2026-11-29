"""Wait only for earlier dispatched reviews whose path is unknown or the same."""
import fcntl
import sys
import time
from pathlib import Path


def earlier_worker_blocks(lease, path):
    try:
        hint = Path(str(lease) + ".path").read_text().strip()
    except FileNotFoundError:
        hint = ""
    if hint and hint != path:
        return False
    try:
        with lease.open("rb") as handle:
            try:
                fcntl.flock(handle, fcntl.LOCK_EX | fcntl.LOCK_NB)
            except BlockingIOError:
                return True
    except FileNotFoundError:
        pass
    return False


if __name__ == "__main__":
    ticket, path = Path(sys.argv[1]), sys.argv[2]
    # Admission creates and locks the ticket before the next dispatch. A new
    # ticket can never become an earlier predecessor while this worker waits.
    earlier = [p for p in ticket.parent.glob("*.lock") if p.name < ticket.name]
    while earlier:
        earlier = [p for p in earlier if earlier_worker_blocks(p, path)]
        if earlier:
            time.sleep(0.1)
