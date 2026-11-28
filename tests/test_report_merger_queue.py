"""Local CLI regressions for the read-only checkpoint report."""
import json
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory
import unittest


REPORT = Path(__file__).resolve().parents[1] / "diagnostics" / "report_merger_queue.py"
HEAD = "a" * 40
NEW_HEAD = "b" * 40
BEFORE = "2026-11-28T22:00:00Z"


class QueueReportTest(unittest.TestCase):
    def setUp(self):
        tmp = TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.snapshot = Path(tmp.name)
        (self.snapshot / "saved").write_text("1795907914\n")
        (self.snapshot / "queue.tsv").write_text("")
        (self.snapshot / "done.list").write_text("")

    def report(self, *args):
        return subprocess.run(
            [sys.executable, "-I", str(REPORT), str(self.snapshot), *args],
            text=True, capture_output=True,
        )

    def test_compare_by_pr_and_exact_head(self):
        common = f"1\t{HEAD}\t1\turl\t{BEFORE}\t"
        (self.snapshot / "queue.tsv").write_text(
            common + "success\tcheck-proof #2\t\n"
            + common + "failure\tbatch #2\tbatch\n"
            + common + "success\told workflow title\n"
        )
        (self.snapshot / "done.list").write_text(f"pr.2.{HEAD}\npr.3.{HEAD}\n1.1\n")
        census = self.snapshot / "open.json"
        census.write_text(json.dumps([
            {"number": 2, "headRefOid": HEAD, "createdAt": BEFORE},
            {"number": 3, "headRefOid": NEW_HEAD, "createdAt": BEFORE},
            {"number": 4, "headRefOid": HEAD, "createdAt": "2026-11-29T00:00:00Z"},
        ]))
        run = self.report("--open-prs", str(census))
        self.assertEqual(run.returncode, 0, run.stderr)
        report = json.loads(run.stdout)
        self.assertEqual(report["queue_rows"], 3)
        self.assertEqual(report["distinct_queued_pr_heads"], 1)
        self.assertEqual(report["heads_with_conflicting_conclusions"], 1)
        self.assertEqual(report["rows_without_recognized_pr_title"], 1)
        self.assertEqual(report["census_comparison"]["counts"], {
            "queued_and_marked_done": 1, "no_matching_record": 1, "opened_after_checkpoint": 1,
        })
        self.assertEqual(report["census_comparison"]["heads_without_queue_or_done_record"],
                         [{"number": 3, "head": NEW_HEAD}])

    def test_empty_queue(self):
        run = self.report()
        self.assertEqual(run.returncode, 0, run.stderr)
        report = json.loads(run.stdout)
        self.assertEqual(report["queue_rows"], 0)
        self.assertIsNone(report["oldest_queued_result_utc"])

    def test_partial_checkpoint_fails_visibly(self):
        (self.snapshot / "queue.tsv").write_text("broken\n")
        run = self.report()
        self.assertNotEqual(run.returncode, 0)
        self.assertEqual(run.stdout, "")
        self.assertIn("queue.tsv row 1", run.stderr)


if __name__ == "__main__":
    unittest.main()
