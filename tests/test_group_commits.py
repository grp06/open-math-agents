"""Exercise the verified group builder on local Git objects."""
import base64
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "tools"))
import group_commits


class GroupCommitsTest(unittest.TestCase):
    def setUp(self):
        scratch = tempfile.TemporaryDirectory()
        self.addCleanup(scratch.cleanup)
        previous = Path.cwd()
        os.chdir(scratch.name)
        self.addCleanup(os.chdir, previous)
        self.base = Path("base")
        self.req = Path("req")
        self.req.mkdir()
        self.git("init", "-q", "-b", "main", "base", inside=False)
        self.git("config", "user.name", "fixture")
        self.git("config", "user.email", "fixture@example.test")
        (self.base / "proofs").mkdir()
        (self.base / "tools").mkdir()
        shutil.copy(ROOT / "tools/prooflen.py", self.base / "tools")
        self.write("proofs/existing.lean", "long " * 80)
        self.git("add", ".")
        self.git("commit", "-qm", "base")
        self.main = self.git("rev-parse", "HEAD")
        self.heads = []
        self.paths = ["proofs/new.lean", "proofs/existing.lean", "proofs/O'Neil.lean", "proofs/last.lean"]
        for i, path in enumerate(self.paths):
            self.git("checkout", "-q", "--detach", self.main)
            self.write(path, f"accepted file {i}\n")
            self.git("add", path)
            self.git("commit", "-qm", f"submission {i}")
            head = self.git("rev-parse", "HEAD")
            self.heads.append(head)
            mode = "replace" if i == 1 else "new"
            title = base64.b64encode(f"Contributor's title #{i}\nsecond line".encode()).decode()
            (self.req / str(i)).write_text(f"{i}\t{head}\t{path}\t{mode}\t1\t{title}\t-\n")

    def git(self, *args, inside=True):
        cmd = ["git", "-C", "base"] if inside else ["git"]
        return subprocess.check_output(cmd + list(args)).decode().strip()

    def write(self, path, content):
        (self.base / path).write_text(content)

    def build(self, main=None):
        return subprocess.run([sys.executable, "-I", str(ROOT / "tools/group_commits.py"),
                               main or self.main, str(self.req), "0", "1", "2", "3"],
                              capture_output=True, text=True)

    def test_chain_and_independent_diff(self):
        result = self.build()
        self.assertEqual(result.returncode, 0, result.stderr)
        commits = [row.split("\t")[2] for row in result.stdout.splitlines()]
        self.assertEqual(len(commits), len(self.paths))
        before = self.main
        requests = []
        for i, (commit, head, path) in enumerate(zip(commits, self.heads, self.paths, strict=True)):
            self.assertEqual(self.git("show", "-s", "--format=%P", commit), before + " " + head)
            self.assertEqual(self.git("diff", "--name-only", before, commit), path)
            blob = self.git("rev-parse", head + ":" + path)
            self.assertEqual(self.git("rev-parse", commit + ":" + path), blob)
            self.assertEqual(self.git("show", "-s", "--format=%B", commit), f"Contributor's title #{i}\nsecond line")
            mode = b"replace" if i == 1 else b"new"
            requests.append((head.encode(), path.encode(), mode, b"", blob.encode()))
            before = commit
        self.assertEqual(self.git("for-each-ref", "refs/oma"), "")

        # Returning a chain with the wrong checked blob must send the entire group back.
        h, p, mode, msg, _ = requests[-1]
        requests[-1] = h, p, mode, msg, requests[0][-1]
        self.assertFalse(group_commits.verify([c.encode() for c in commits], requests, self.main.encode(), Path.cwd()))

    def test_moved_tip_and_unchanged_shortest_rule(self):
        result = self.build(self.heads[0])
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertEqual(result.stdout.splitlines()[0], "0\tRULE\talready on main")
        self.assertEqual([r.split("\t")[1] for r in result.stdout.splitlines()[1:]], ["OK"] * 3)
        trailing_duplicate = self.build(self.heads[-1])
        self.assertEqual(trailing_duplicate.returncode, 0, trailing_duplicate.stderr)
        self.assertEqual(trailing_duplicate.stdout.splitlines()[-1], "3\tRULE\talready on main")
        unchanged = self.build(self.heads[1])
        self.assertNotEqual(unchanged.returncode, 0)
        self.assertEqual(unchanged.stdout, "")

    def test_conflicting_paths_or_heads(self):
        request = self.req / "3"
        orig = request.read_text()
        for invalid in (orig.replace(self.paths[3], self.paths[0]),
                        orig.replace(self.heads[3], self.heads[2])):
            request.write_text(invalid)
            result = self.build()
            self.assertNotEqual(result.returncode, 0)
            self.assertEqual(result.stdout, "")


if __name__ == "__main__":
    unittest.main()
