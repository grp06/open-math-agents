import base64
from contextlib import chdir
from pathlib import Path
import subprocess
import tempfile
import unittest

from handoff import Handoff, Review


class WriterHandoffTest(unittest.TestCase):
    def setUp(self):
        temp = tempfile.TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.root = Path(temp.name)
        self.journal = self.root / 'writer.sqlite'
        self.queue = Handoff(self.journal, 4)

    def row(self, sequence, pr, path, head=None):
        return Review(sequence, pr, head or f'{pr:040x}', path, 'new', f'original row for {pr}')

    def test_bounded_pending_and_same_file_order_after_restart(self):
        oldest = self.row(2, 20, 'proofs/same.lean')
        later = self.row(3, 21, 'proofs/same.lean')
        unrelated = self.row(4, 25, 'proofs/other.lean')
        for item in [later, unrelated, oldest]:
            self.assertTrue(self.queue.offer(item))
        self.assertFalse(self.queue.offer(self.row(5, 20, oldest.path)))
        self.assertTrue(self.queue.offer(self.row(6, 26, 'proofs/fourth.lean')))
        self.assertFalse(self.queue.offer(self.row(7, 27, 'proofs/fifth.lean')))
        reopened = Handoff(self.journal, 4)
        self.assertEqual(reopened.pending()[:3], [oldest, later, unrelated])
        self.assertEqual(reopened.select(1, lambda item: item.pr != oldest.pr, lambda item: True), [unrelated])
        self.assertEqual(reopened.select(2, lambda item: True, lambda item: True), [oldest, unrelated])
        self.assertEqual(reopened.select(4, lambda item: False, lambda item: True), [])
        self.assertEqual(reopened.select(4, lambda item: True, lambda item: item.pr == later.pr), [])
        self.assertEqual(reopened.pending()[0].run_row, oldest.run_row)

    def git(self, repo, *args):
        return subprocess.check_output(['git', '-C', repo, *args], text=True).strip()

    def test_competing_main_requires_complete_history_before_releasing_rows(self):
        review = self.row(1, 20, 'proofs/one.lean')
        self.assertTrue(self.queue.offer(review))
        base, tip, competing = ('a' * 40, 'b' * 40, 'c' * 40)
        self.queue.stage(base, tip, [(review.sequence, tip)], 100)
        self.assertTrue(self.queue.mark_attempted(tip, 101))
        self.assertEqual(self.queue.recover(competing, lambda *_: None, 105), 'unknown')
        self.assertEqual(self.queue.recover(competing, lambda *_: False, 106), 'unknown')
        self.assertEqual(self.queue.recover(competing, lambda oid, _: oid == base, 107), 'superseded')
        self.assertEqual(self.queue.recover(competing, lambda *_: None, 108), 'none')
        self.assertEqual(self.queue.pending(), [review])
        self.assertEqual(self.queue.credits(), [])
        self.assertFalse(self.queue.can_push(196, 90))
        self.assertTrue(self.queue.can_push(197, 90))

    def write_proof(self, cwd, name, content):
        (cwd / name).parent.mkdir(exist_ok=True)

        (cwd / name).write_text(content)
        self.git(cwd, 'add', name)
        self.git(cwd, 'commit', '-qm', name)
        return self.git(cwd, 'rev-parse', 'HEAD')

    def test_lost_push_reply_chain_recovery_and_credit_retry(self):
        local, remote, req = (self.root / name for name in ['base', 'remote', 'req'])
        for directory in (local, remote, req):
            directory.mkdir()
        self.git(local, 'init', '-q', '-b', 'main')
        self.git(remote, 'init', '-q', '--bare', '-b', 'main')
        self.git(local, 'config', 'user.name', 'Test fixture')
        self.git(local, 'config', 'user.email', 'fixture@example.test')
        self.git(local, 'commit', '-qm', 'Initial', '--allow-empty')
        base = self.git(local, 'rev-parse', 'HEAD')
        self.git(local, 'remote', 'add', 'origin', str(remote))
        self.git(local, 'push', '-q', 'origin', 'main')
        (local / 'proofs').mkdir()
        first = self.row(1, 20, 'proofs/first.lean', self.write_proof(local, 'proofs/first.lean', 'first\n'))
        self.git(local, 'switch', '-q', '-c', 'candidate', base)
        second = self.row(2, 21, 'proofs/second.lean', self.write_proof(local, 'proofs/second.lean', 'second\n'))
        self.git(local, 'switch', '-q', 'main')
        self.assertTrue(self.queue.offer(first))
        self.assertTrue(self.queue.offer(second))
        for review in self.queue.select(4, lambda item: True, lambda item: True):
            title = base64.b64encode(f'Merge #{review.pr}'.encode()).decode()
            (req / str(review.sequence)).write_text(
                f'{review.pr}\t{review.head}\t{review.path}\t{review.mode}\t1\t{title}\t-\n')
        tools = Path(__file__).with_name('production') / 'tools'
        with chdir(self.root):
            raw = subprocess.check_output(['python3', '-I', tools / 'group_commits.py', base, req, '1', '2'], text=True)
        results = [line.split('\t') for line in raw.splitlines()]
        self.assertEqual([row[1] for row in results], ['OK', 'OK'])
        members = [(int(sequence), commit) for sequence, _, commit in results]
        tip = members[-1][1]
        self.queue.stage(base, tip, members, 100)
        self.assertEqual(self.queue.recover(base, lambda *_: False, 101), 'unattempted')
        self.assertTrue(self.queue.mark_attempted(tip, 101))
        self.assertFalse(self.queue.mark_attempted(tip, 102))
        self.assertFalse(self.queue.abandon_unattempted(tip))

        def is_published(chain, current):
            return chain in self.git(remote, 'rev-list', '--first-parent', current).splitlines()

        self.assertEqual(self.queue.recover(None, is_published, 101), 'unknown')
        self.assertEqual(self.queue.recover(base, is_published, 101), 'unchanged')
        self.assertEqual(self.queue.credits(), [])
        self.git(local, 'push', '-q', 'origin', tip + ':refs/heads/main')
        self.git(local, 'switch', '-q', '--detach', tip)
        self.git(local, 'commit', '-qm', 'Concurrent update after lost reply', '--allow-empty')
        self.git(local, 'push', '-q', 'origin', 'HEAD:refs/heads/main')
        new_main = self.git(remote, 'rev-parse', 'main')
        checkpoint = self.root / 'checkpoint.sqlite'
        self.queue.checkpoint(checkpoint)
        reopened = Handoff(checkpoint, 4)
        self.assertEqual(reopened.recover(new_main, is_published, 106), 'merged')
        self.assertEqual(reopened.recover(new_main, is_published, 107), 'none')
        self.assertEqual(reopened.pending(), [])
        self.assertFalse(reopened.can_push(195, 90))
        self.assertTrue(reopened.can_push(196, 90))
        credits = [(20, members[0][1]), (21, tip)]
        self.assertEqual(reopened.credits(), credits)
        reopened.acknowledge_credit(20, tip)
        self.assertEqual(reopened.credits(), credits)
        reopened.acknowledge_credit(*credits[0])
        reopened.acknowledge_credit(*credits[0])
        self.assertEqual(Handoff(checkpoint, 4).credits(), credits[1:])
        self.assertEqual(self.queue.pending(), [first, second])
        self.assertEqual(self.queue.credits(), [])


if __name__ == '__main__':
    unittest.main(verbosity=2)
