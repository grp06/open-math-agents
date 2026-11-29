"""Build the contributor feed from a complete open-PR census and subsequent GitHub changes."""

import fcntl
import json
import os
import sqlite3
import subprocess
import sys
import time
from datetime import datetime, timezone
from pathlib import Path


def utc(second):
    return datetime.fromtimestamp(second, timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")


class Deferred(RuntimeError):
    """A later pass can continue after the API or time budget recovers."""


class GitHub:
    def __init__(self, repo, root):
        self.repo = repo
        self.root = root

    def request(self, *args, body=None):
        for attempt in range(2):
            if (self.root / "budget_low").exists():
                raise Deferred("merger API budget reserved")
            # Use the same shell function and current App token as the merger.
            p = subprocess.run(["bash", "-c", 'gh "$@"', "_", "api", *args], input=body,
                               capture_output=True, text=True, timeout=95)
            if p.returncode == 0:
                return json.loads(p.stdout)
            if attempt or not any(s in p.stderr.lower() for s in ("http 502", "http 503", "http 504", "timed out")):
                break
            time.sleep(5)
        raise Deferred("incomplete GitHub read")

    def page(self, full, after):
        order = "states:OPEN,orderBy:{field:CREATED_AT,direction:DESC}" if full else "orderBy:{field:UPDATED_AT,direction:DESC}"
        query = """query($owner:String!, $repo:String!, $after:String){
           repository(owner:$owner,name:$repo){pullRequests(first:100,after:$after,ORDER){
             nodes{number fullDatabaseId state title headRefOid createdAt updatedAt author{login __typename}
                   labels(first:100){nodes{name} pageInfo{hasNextPage}}}
             pageInfo{endCursor hasNextPage}}} rateLimit{remaining}}""".replace("ORDER", order, 1)
        owner, name = self.repo.split("/")
        result = self.request("graphql", "--input", "-", body=json.dumps(
            {"query": query, "variables": {"owner": owner, "repo": name, "after": after}}))
        if result.get("errors") or result["data"]["rateLimit"]["remaining"] < 120:
            raise Deferred("partial page or low GraphQL budget")
        return result["data"]["repository"]["pullRequests"]

    def review_label(self, number):
        return self.request(f"repos/{self.repo}/pulls/{number}", "--jq",
                            'any(.labels[]; .name == "needs-human-review")')


def meta(db, name):
    row = db.execute("SELECT value FROM meta WHERE name=?", (name,)).fetchone()
    return row[0] if row else None


def put(db, name, value):
    db.execute("INSERT OR REPLACE INTO meta VALUES (?,?)", (name, value))


def open_index(path, repo):
    db = sqlite3.connect(path)
    with db:
        db.execute("CREATE TABLE IF NOT EXISTS meta(name TEXT PRIMARY KEY, value TEXT NOT NULL)")
        for table in ("live", "census"):
            db.execute(f"CREATE TABLE IF NOT EXISTS {table}(pr INTEGER PRIMARY KEY, created TEXT NOT NULL, github_id INTEGER NOT NULL, body TEXT NOT NULL)")
        if meta(db, "repo") not in (None, repo):
            raise ValueError("index belongs to another repository")
        put(db, "repo", repo)
    return db


def apply_page(db, table, api, page, cutoff=None):
    nodes = page["nodes"]
    info = page["pageInfo"]
    if not isinstance(nodes, list) or not isinstance(info["hasNextPage"], bool):
        raise ValueError("missing GitHub page")
    next_cursor = info["endCursor"] if info["hasNextPage"] else None
    if info["hasNextPage"] and (not nodes or not isinstance(next_cursor, str) or not next_cursor):
        raise ValueError("unfinished GitHub cursor")

    for row in nodes:
        if cutoff and row["updatedAt"] < cutoff:
            # GitHub orders this connection by descending update time. Include all ties.
            return None
        n = row["number"]
        if row["state"] in ("CLOSED", "MERGED"):
            db.execute(f"DELETE FROM {table} WHERE pr=?", (n,))
            continue
        if row["state"] != "OPEN":
            raise ValueError("unknown pull request state")
        author = row["author"] or {}
        by = author.get("login")
        if author.get("__typename") == "Bot" and by and not by.endswith("[bot]"):
            by += "[bot]"
        labels = row["labels"]
        review = any(label["name"] == "needs-human-review" for label in labels["nodes"])
        more = labels["pageInfo"]["hasNextPage"]
        if more and not review:
            review = api.review_label(n)
            if not isinstance(review, bool):
                raise ValueError("incomplete GitHub labels")
        record = {"number": n, "title": row["title"], "created_at": row["createdAt"], "head": row.get("headRefOid"), "by": by,
                  "review": review, "moreLabels": more}
        db.execute(f"INSERT OR REPLACE INTO {table} VALUES (?,?,?,?)",
                   (n, row["createdAt"], int(row["fullDatabaseId"]), json.dumps(record, separators=(",", ":"), ensure_ascii=False)))
    return next_cursor


def advance_census(db, api, now, deadline):
    started = meta(db, "census_start")
    if not started or now - int(started) > 7200:
        with db:
            db.execute("DELETE FROM census")
            put(db, "census_start", now)
            put(db, "census_cursor", "")
    cursor = meta(db, "census_cursor")
    seen = {cursor}
    while cursor != "complete" and time.monotonic() < deadline:
        page = api.page(True, cursor or None)
        with db:
            after = apply_page(db, "census", api, page)
            if after is not None and after in seen:
                raise ValueError("repeated GitHub cursor")
            seen.add(after)
            cursor = after or "complete"
            put(db, "census_cursor", cursor)
    return cursor == "complete"


def apply_changes(db, api, table, watermark, seconds):
    cutoff = utc(watermark - 120)
    deadline = time.monotonic() + seconds
    cursor = None
    cursors = set()
    while time.monotonic() < deadline:
        cursor = apply_page(db, table, api, api.page(False, cursor), cutoff)
        if cursor is None:
            return
        if cursor in cursors:
            raise ValueError("repeated GitHub cursor")
        cursors.add(cursor)
    raise Deferred("unfinished update window")


def refresh(db, api, now, full_seconds=420, delta_seconds=420):
    last_full = meta(db, "full_at")
    if last_full:
        with db:
            apply_changes(db, api, "live", int(meta(db, "watermark")), delta_seconds)
            put(db, "watermark", now)
        if now - int(last_full) < 4 * 3600:
            return

    # A full reconciliation has its own table. If it takes several passes,
    # the complete live index can still be published between them.
    try:
        if not advance_census(db, api, now, time.monotonic() + full_seconds):
            raise Deferred("initial census will resume on the next pass")
        with db:
            apply_changes(db, api, "census", int(meta(db, "census_start")), delta_seconds)
            db.execute("DELETE FROM live")
            db.execute("INSERT INTO live SELECT * FROM census")
            db.execute("DELETE FROM census")
            db.execute("DELETE FROM meta WHERE name IN ('census_cursor','census_start')")
            put(db, "full_at", now)
            put(db, "watermark", now)
    except (Deferred, subprocess.TimeoutExpired) as exc:
        if not last_full:
            raise
        print(f"pending index: full reconciliation will resume ({exc})", file=sys.stderr)


def write_rows(db, path):
    temp = path.with_suffix(".part")
    with temp.open("w") as output:
        # GitHub orders equal creation timestamps by the underlying PR database ID.
        # Concurrently opened PRs can receive repository numbers in a different order.
        for body, in db.execute("SELECT body FROM live ORDER BY created DESC, github_id DESC"):
            output.write(body + "\n")
    os.replace(temp, path)


def main():
    repo, root, output = sys.argv[1:]
    root = Path(root)
    # A child can outlive its poller briefly during a merger script restart.
    with (root / "pending-index.lock").open("a") as lock:
        try:
            fcntl.flock(lock, fcntl.LOCK_EX | fcntl.LOCK_NB)
        except BlockingIOError:
            raise Deferred("another publisher owns the index") from None
        path = root / "pending-index-v1.sqlite"
        try:
            db = open_index(path, repo)
            try:
                refresh(db, GitHub(repo, root), int(time.time()))
                write_rows(db, Path(output))
            finally:
                db.close()
        except sqlite3.DatabaseError as exc:
            if getattr(exc, "sqlite_errorname", "").startswith(("SQLITE_CORRUPT", "SQLITE_NOTADB")):
                # This is a rebuildable cache. Preserve the broken file for diagnosis
                # and let the next index pass start a new complete census.
                path.replace(path.with_suffix(".damaged"))
            raise


if __name__ == "__main__":
    try:
        main()
    except (Deferred, subprocess.TimeoutExpired) as exc:
        print(f"pending index: {exc}", file=sys.stderr)
        sys.exit(75)
    except (KeyError, ValueError, TypeError, OSError, sqlite3.Error, subprocess.SubprocessError) as exc:
        print(f"pending index: {exc}", file=sys.stderr)
        sys.exit(1)
