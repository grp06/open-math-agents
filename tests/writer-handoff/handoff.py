"""Isolated writer handoff experiment. The live merger does not call this module."""
from contextlib import closing, contextmanager
from dataclasses import astuple, dataclass
import os
from pathlib import Path
import re
import sqlite3
import tempfile


@dataclass(frozen=True)
class Review:
    sequence: int
    pr: int
    head: str
    path: str
    mode: str
    run_row: str


class Handoff:
    def __init__(self, path, pending_limit):
        self.path = path
        self.pending_limit = pending_limit
        with closing(sqlite3.connect(path)) as db:
            db.executescript('''
                CREATE TABLE IF NOT EXISTS ready (
                    sequence INTEGER PRIMARY KEY,
                    pr INTEGER NOT NULL,
                    head TEXT NOT NULL,
                    path TEXT NOT NULL,
                    mode TEXT NOT NULL,
                    run_row TEXT NOT NULL,
                    disposition TEXT,
                    UNIQUE (pr, head)
                );
                CREATE TABLE IF NOT EXISTS push (
                    singleton INTEGER PRIMARY KEY CHECK (singleton = 1),
                    base TEXT NOT NULL, tip TEXT NOT NULL, planned_at INTEGER NOT NULL,
                    attempted INTEGER NOT NULL DEFAULT 0 CHECK (attempted IN (0, 1))
                );
                CREATE TABLE IF NOT EXISTS pushed_member (
                    sequence INTEGER PRIMARY KEY, sha TEXT NOT NULL
                );
                CREATE TABLE IF NOT EXISTS credit (
                    pr INTEGER PRIMARY KEY, sha TEXT NOT NULL
                );
                CREATE TABLE IF NOT EXISTS last_push (
                    singleton INTEGER PRIMARY KEY CHECK (singleton = 1), at INTEGER NOT NULL
                );
            ''')

    @contextmanager
    def write(self):
        with closing(sqlite3.connect(self.path)) as db:
            with db:
                db.execute('BEGIN IMMEDIATE')
                yield db

    def offer(self, review):
        if (review.sequence < 1 or review.pr < 1 or not re.fullmatch(r'[0-9a-f]{40}', review.head)
                or not re.fullmatch(r'(proofs|statements|reductions)/[A-Za-z0-9_.\'-]+\.lean', review.path)
                or review.mode not in ('new', 'replace') or not review.run_row):
            raise ValueError('malformed trusted review')
        with self.write() as db:
            if db.execute('SELECT 1 FROM ready WHERE pr = ? AND head = ?', (review.pr, review.head)).fetchone():
                return False  # Retain the ordinary review row and its independent proof.
            count, = db.execute('SELECT COUNT(*) FROM ready WHERE disposition IS NULL').fetchone()
            if count >= self.pending_limit:
                return False
            db.execute('INSERT INTO ready VALUES (?, ?, ?, ?, ?, ?, NULL)', astuple(review))
        return True

    def pending(self):
        with closing(sqlite3.connect(self.path)) as db:
            return [Review(*row) for row in db.execute('''
                SELECT sequence, pr, head, path, mode, run_row FROM ready
                WHERE disposition IS NULL ORDER BY sequence
            ''')]

    def checkpoint(self, destination):
        """Atomically produce a consistent, portable database for state_save."""
        destination = Path(destination)
        if destination.resolve() == Path(self.path).resolve():
            raise ValueError('checkpoint must differ from the live journal')
        with tempfile.NamedTemporaryFile(dir=destination.parent, prefix='.writer-', delete=False) as staged:
            temporary = Path(staged.name)
        try:
            with closing(sqlite3.connect(self.path)) as source, closing(sqlite3.connect(temporary)) as copy:
                source.backup(copy, pages=32)
                if copy.execute('PRAGMA quick_check').fetchone() != ('ok',):
                    raise ValueError('invalid writer checkpoint')
            with temporary.open('rb') as stream:
                os.fsync(stream.fileno())
            os.replace(temporary, destination)
            parent = os.open(destination.parent, os.O_RDONLY)
            try:
                os.fsync(parent)
            finally:
                os.close(parent)
        finally:
            temporary.unlink(missing_ok=True)

    def select(self, limit, ready_to_write, live_matches):
        if limit < 1:
            raise ValueError('invalid push group limit')
        # Check only a path's earliest record. The predicate also checks older
        # review leases, including leases that have not resolved their path.
        selected = []
        seen_paths = set()
        for review in self.pending():
            if review.path in seen_paths:
                continue
            seen_paths.add(review.path)
            if ready_to_write(review) and live_matches(review):
                selected.append(review)
                if len(selected) == limit:
                    break
        return selected

    def stage(self, base, tip, members, now):
        # This exact chain and the linked credit records survive a lost push reply.
        if (not members or base == tip or tip != members[-1][1]
                or len({sha for _, sha in members}) != len(members)
                or not all(re.fullmatch(r'[0-9a-f]{40}', sha) for sha in (base, tip, *(sha for _, sha in members)))):
            raise ValueError('invalid push plan')
        with self.write() as db:
            for sequence, _ in members:
                if db.execute('SELECT 1 FROM ready WHERE sequence = ? AND disposition IS NULL',
                              (sequence,)).fetchone() is None:
                    raise ValueError('push member is not pending')
            db.execute('INSERT INTO push (singleton, base, tip, planned_at) VALUES (1, ?, ?, ?)',
                       (base, tip, now))
            db.executemany('INSERT INTO pushed_member VALUES (?, ?)', members)

    def mark_attempted(self, tip, now):
        # Persist this before sending the request. After a crash a staged plan
        # can be discarded only if no process could have submitted it.
        with self.write() as db:
            changed = db.execute('UPDATE push SET attempted = 1, planned_at = ? WHERE tip = ? AND attempted = 0',
                                 (now, tip)).rowcount
            return changed == 1

    def abandon_unattempted(self, tip):
        with self.write() as db:
            removed = db.execute('DELETE FROM push WHERE tip = ? AND attempted = 0', (tip,)).rowcount
            if removed:
                db.execute('DELETE FROM pushed_member')
            return removed == 1

    def recover(self, current_main, first_parent_contains, now):
        """Settle a confirmed chain, or release it after a proven competing push."""
        with self.write() as db:
            plan = db.execute('SELECT base, tip, attempted, planned_at FROM push').fetchone()
            if plan is None:
                return 'none'
            base, tip, attempted, started_at = plan
            if not attempted:
                return 'unattempted'
            if current_main is None:
                return 'unknown'
            if current_main == base:
                return 'unchanged'
            installed = current_main == tip or first_parent_contains(tip, current_main)
            if installed is not True:
                # Only complete first-parent evidence can distinguish a competing
                # update from a published chain outside a shallow history. Once
                # main is on a competing descendant, the old non-forced push
                # can no longer advance it, even if its first reply was lost.
                if installed is not False or first_parent_contains(base, current_main) is not True:
                    return 'unknown'
                db.execute('INSERT OR REPLACE INTO last_push VALUES (1, ?)', (max(started_at, now),))
                db.execute('DELETE FROM pushed_member')
                db.execute('DELETE FROM push')
                return 'superseded'
            db.execute('''INSERT INTO credit
                          SELECT ready.pr, pushed_member.sha FROM ready
                          JOIN pushed_member USING (sequence)''')
            db.execute("UPDATE ready SET disposition = 'merged' WHERE sequence IN (SELECT sequence FROM pushed_member)")
            db.execute('INSERT OR REPLACE INTO last_push VALUES (1, ?)', (max(started_at, now),))
            db.execute('DELETE FROM pushed_member')
            db.execute('DELETE FROM push')
            return 'merged'

    def can_push(self, now, gap):
        with closing(sqlite3.connect(self.path)) as db:
            last = db.execute('SELECT at FROM last_push').fetchone()
            return last is None or now >= last[0] + gap

    def credits(self):
        with closing(sqlite3.connect(self.path)) as db:
            return db.execute('SELECT pr, sha FROM credit ORDER BY pr').fetchall()

    def acknowledge_credit(self, pr, sha):
        with self.write() as db:
            db.execute('DELETE FROM credit WHERE pr = ? AND sha = ?', (pr, sha))

