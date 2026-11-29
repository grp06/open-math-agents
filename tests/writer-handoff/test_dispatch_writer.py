"""Run the production picker, durable row journal, lease and commit builder in one fixture."""
import base64
from contextlib import chdir
from pathlib import Path
import os
import sqlite3
import subprocess
import sys
import time
import unittest

from handoff import Handoff, Review
import test_handoff

TOOLS = Path(__file__).with_name('production') / 'tools'
SHELL = os.environ['LTS_FIXTURE_BASH']


def load_turn():
    import runpy
    return runpy.run_path(str(TOOLS / 'merger_turn.py'))


class DispatchWriterTest(unittest.TestCase):
    setUp = test_handoff.WriterHandoffTest.setUp
    git = test_handoff.WriterHandoffTest.git
    write_proof = test_handoff.WriterHandoffTest.write_proof

    def test_dispatch_transfer_validate_publish_and_recover(self):
        base, remote = (self.root / name for name in ('base', 'remote'))
        self.git(self.root, 'init', '-q', '-b', 'main', base)
        self.git(self.root, 'init', '-q', '--bare', '-b', 'main', remote)
        self.git(base, 'config', 'user.name', 'Local replay')
        self.git(base, 'config', 'user.email', 'fixture@example.test')
        self.git(base, 'commit', '-qm', 'Initial', '--allow-empty')
        main = self.git(base, 'rev-parse', 'HEAD')
        self.git(base, 'remote', 'add', 'origin', remote)
        self.git(base, 'push', '-q', 'origin', 'main')
        submissions = [
            (20, 'proofs/same.lean'), (21, 'proofs/same.lean'),
            (22, 'proofs/moved.lean'), (23, 'proofs/closed.lean'),
            (24, 'proofs/unrelated.lean'), (25, 'proofs/overflow.lean'),
        ]
        rows = {}
        reviews = {}
        for sequence, (pr, path) in enumerate(submissions, start=1):
            self.git(base, 'switch', '-q', '--detach', main)
            head = self.write_proof(base, path, f'checked revision {pr}\n')
            self.git(base, 'push', '-q', 'origin', f'{head}:refs/pull/{pr}/head')
            row = f'{100 + pr}\t{head}\t1\turl\t2026-11-29\tsuccess\tcheck-proof #{pr}'
            reviews[pr] = Review(sequence, pr, head, path, 'new', row)
            rows[str(100 + pr)] = row
        self.git(base, 'switch', '-q', 'main')
        (self.root / 'queue.tsv').write_text('\n'.join(rows.values()) + '\n')
        dispatcher = '''
            set -euo pipefail
            export ROOT=$PWD
            source "$1/merger_pick.sh"
            source "$1/merger_order.sh"
            ORDER_DIR=; ORDER_ROWS="$ROOT/review-rows"; ORDER_SEQ=0
            SLOTS=6; COALESCE_REVIEWS=1; QI=0; declare -A SLOT_HEADS=()
            mapfile -t QL < queue.tsv
            while pick_merger_row; do
                row=${QL[QI]}; QI=$((QI + 1)); key=${row%%$'\\t'*}
                reserve_merger_turn "$row" "$key.1"
                # Simulate the review worker leaving the inherited file descriptor
                # with a separate writer process before releasing its own descriptor.
                "$2" "$3" hold "$OMA_ORDER_TICKET" 0>&"$ORDER_FD" >/dev/null 2>&1 &
                printf '%s\\t%s\\t%s\\n' "$key" "$OMA_ORDER_TICKET" "$!"
                exec {ORDER_FD}>&-
            done
        '''
        result = subprocess.check_output([SHELL, '-c', dispatcher, 'dispatch', TOOLS, sys.executable, __file__],
                                         cwd=self.root, text=True, timeout=15)
        leases = {}
        for line in result.splitlines():
            key, ticket, _ = line.split('\t')
            leases[int(key) - 100] = Path(ticket)
            self.assertEqual((self.root / 'review-rows' / f'{key}.1').read_text().rstrip(), rows[key])
        self.assertEqual(list(leases), list(reviews))
        self.addCleanup(lambda: [(Path(str(lease) + '.release')).touch() for lease in leases.values()])
        blocker = load_turn()['blocker']
        first, second = reviews[20], reviews[21]
        self.assertEqual(blocker(leases[first.pr], second.path), 'unknown')
        for review in reviews.values():
            Path(str(leases[review.pr]) + '.path').write_text(review.path + '\n')
        self.assertEqual(blocker(leases[20], second.path), 'same')
        self.assertIsNone(blocker(leases[20], reviews[24].path))

        for pr in (20, 21, 22, 23):
            self.assertTrue(self.queue.offer(reviews[pr]))
        self.assertFalse(self.queue.offer(reviews[24]))
        self.assertEqual((self.root / 'review-rows' / '124.1').read_text().rstrip(), reviews[24].run_row)
        with self.assertRaises(sqlite3.OperationalError):
            Handoff(self.root / 'unavailable' / 'writer.sqlite', 4).offer(reviews[25])
        self.assertEqual((self.root / 'review-rows' / '125.1').read_text().rstrip(), reviews[25].run_row)

        # Preserve the original receipt and row while the writer is unavailable.
        snapshot = self.root / 'snapshot'; snapshot.mkdir()
        (snapshot / 'queue.tsv').touch()
        (snapshot / 'done.list').write_text('120.1\n121.1\n')
        load_turn()['checkpoint'](self.root / 'review-rows', snapshot)
        self.assertEqual(set((snapshot / 'queue.tsv').read_text().splitlines()), set(rows.values()))
        self.assertEqual((snapshot / 'done.list').read_text(), '')

        open_heads = set(reviews)

        def live_matches(review):
            advertised = self.git(base, 'ls-remote', '--refs', 'origin', f'refs/pull/{review.pr}/head')
            return review.pr in open_heads and advertised == f'{review.head}\trefs/pull/{review.pr}/head'

        def filing_turn(review):
            own = leases[review.pr]
            return all(blocker(ticket, review.path) is None for ticket in leases.values() if ticket.name < own.name)

        def build(current, candidates):
            spool = self.root / 'requests'; spool.mkdir(exist_ok=True)
            for review in candidates:
                title = base64.b64encode(f'Merge #{review.pr}'.encode()).decode()
                (spool / str(review.sequence)).write_text(
                    f'{review.pr}\t{review.head}\t{review.path}\t{review.mode}\t1\t{title}\t-\n')
            with chdir(self.root):
                result = subprocess.check_output(['python3', '-I', TOOLS / 'group_commits.py', current, spool,
                                                   *(str(review.sequence) for review in candidates)], text=True)
            members = [(int(sequence), commit) for sequence, status, commit in
                       (line.split('\t') for line in result.splitlines()) if status == 'OK']
            self.assertEqual([seq for seq, _ in members], [item.sequence for item in candidates])
            return members

        candidates = self.queue.select(4, filing_turn, live_matches)
        self.assertEqual([review.pr for review in candidates], [20, 22, 23])
        chain = build(main, candidates)
        old_tip = chain[-1][1]
        self.queue.stage(main, old_tip, chain, 100)
        # Model a revised PR whose old Git object is still cached and a closed
        # PR whose exact head is still advertised. Neither can be published.
        self.git(remote, 'update-ref', 'refs/pull/22/head', reviews[24].head)
        open_heads.remove(23)
        self.assertFalse(all(live_matches(review) for review in candidates))
        self.assertTrue(self.queue.abandon_unattempted(old_tip))
        self.git(base, 'commit', '-qm', 'Another maintainer moves main', '--allow-empty')
        self.git(base, 'push', '-q', 'origin', 'main')
        current = self.git(remote, 'rev-parse', 'main')
        self.assertNotEqual(current, main)
        self.assertEqual(self.queue.select(4, filing_turn, live_matches), [first])
        chain = build(current, [first]); tip = chain[-1][1]
        self.queue.stage(current, tip, chain, 102)
        self.assertTrue(live_matches(first))
        fresh = self.root / 'fresh.sqlite'
        confirmed = self.root / 'receiver-updated'
        with subprocess.Popen([sys.executable, __file__, 'publish', str(self.journal), str(fresh),
                               str(base), tip, str(confirmed)]) as child:
            try:
                for _ in range(100):
                    if confirmed.exists() or child.poll() is not None:
                        break
                    time.sleep(.03)
                self.assertTrue(confirmed.exists())
                self.assertIsNone(child.poll())
                self.assertEqual(self.queue.credits(), [])
            finally:
                child.kill()
        writer = Handoff(fresh, 4)
        self.assertEqual(writer.recover(self.git(remote, 'rev-parse', 'main'), lambda *_: False, 104), 'merged')
        self.assertEqual(writer.credits(), [(20, tip)])
        self.assertEqual(self.git(remote, 'diff', '--name-only', current, tip), first.path)
        self.assertEqual(self.git(remote, 'rev-parse', f'{tip}^2'), first.head)
        self.assertFalse(writer.can_push(193, 90))
        writer.acknowledge_credit(20, tip)
        self.assertEqual(Handoff(fresh, 4).credits(), [])
        self.assertEqual(writer.pending(), [second, reviews[22], reviews[23]])
        self.assertEqual(writer.select(4, filing_turn, live_matches), [])
        Path(str(leases[20]) + '.release').touch()
        for attempt in range(100):
            if blocker(leases[20], second.path) is None:
                break
            time.sleep(.02)
        self.assertEqual(writer.select(4, filing_turn, live_matches), [second])


if __name__ == '__main__':
    if len(sys.argv) == 3 and sys.argv[1] == 'hold':
        until = time.monotonic() + 20
        while time.monotonic() < until and not Path(sys.argv[2] + '.release').exists():
            time.sleep(.02)
    elif len(sys.argv) == 7 and sys.argv[1] == 'publish':
        journal, checkpoint, repo, published, ack = sys.argv[2:]
        writer = Handoff(journal, 4)
        if not writer.mark_attempted(published, 103):
            raise RuntimeError('push already attempted')
        writer.checkpoint(checkpoint)
        subprocess.run(['git', '-C', repo, 'push', '-q', 'origin', f'{published}:refs/heads/main'], check=True)
        Path(ack).touch()
        time.sleep(20)
    else:
        unittest.main(verbosity=2)
