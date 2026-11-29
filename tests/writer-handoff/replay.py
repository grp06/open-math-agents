"""Exercise the actual grouped writer and credit command across hosted jobs."""
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
import json
import os
from pathlib import Path
import shlex
import shutil
import signal
import subprocess
import sys
from threading import Thread
import time

from handoff import Handoff, Review

TOOLS = Path(__file__).resolve().parent
ROOT = Path(os.environ["REPLAY_ROOT"]).resolve()
STATE = ROOT / "handover"


def git(repo, *args, **kwargs):
    return subprocess.check_output([os.environ["REPLAY_GIT"], "-C", repo, *args], text=True, **kwargs).strip()


def sender():
    ROOT.mkdir()
    STATE.mkdir()
    repo, remote = ROOT / "source", STATE / "remote.git"
    subprocess.run([os.environ["REPLAY_GIT"], "init", "-q", "-b", "main", str(repo)], check=True)
    subprocess.run([os.environ["REPLAY_GIT"], "init", "-q", "--bare", "-b", "main", str(remote)], check=True)
    git(repo, "config", "user.name", "Review fixture")
    git(repo, "config", "user.email", "fixture@example.test")
    git(repo, "commit", "-qm", "Initial", "--allow-empty")
    git(repo, "remote", "add", "origin", remote)
    git(repo, "push", "-q", "origin", "main")
    main = git(repo, "rev-parse", "HEAD")
    journal = Handoff(ROOT / "writer.sqlite", 4)
    records = []
    for number in (20, 21):
        git(repo, "switch", "-q", "--detach", main)
        relative = f"proofs/proof{number}.lean"
        proof = repo / relative
        proof.parent.mkdir(exist_ok=True)
        proof.write_text(f"-- pinned submission {number}\n")
        git(repo, "add", relative)
        git(repo, "commit", "-qm", f"PR {number}")
        head = git(repo, "rev-parse", "HEAD")
        git(repo, "push", "-q", "origin", f"{head}:refs/pull/{number}/head")
        assert journal.offer(Review(number, number, head, relative, "new", f"trusted row {number}"))
        records.append(dict(pr=number, head=head, path=relative, contents=proof.read_text()))
    git(repo, "switch", "-q", "main")
    (STATE / "fixture.json").write_text(json.dumps(dict(base=main, records=records)))
    bin_dir = ROOT / "bin"
    bin_dir.mkdir()
    wrapper = bin_dir / "git"
    wrapper.write_text(f'#!/bin/sh\nexec {shlex.quote(sys.executable)} {shlex.quote(str(Path(__file__).resolve()))} git "$@"\n')
    wrapper.chmod(0o755)
    jobs = []
    processes = []
    try:
        for rec in records:
            work = ROOT / f"work_{rec['pr']}"
            work.mkdir()
            git(repo, "clone", "-q", "--no-local", remote, work / "base")
            (work / "base/tools").mkdir()
            (work / "base/.github").mkdir()
            (work / "base/.github/merger-push-gap").write_text("90\n")
            for name in ("git_merge.sh", "group_commits.py", "prooflen.py"):
                shutil.copy(TOOLS / name, work / "base/tools")
            env = {**os.environ, "PATH": f"{bin_dir}:{os.environ['PATH']}",
                   "REPO": "fixture/review", "PR": str(rec["pr"]), "HEAD_SHA": rec["head"],
                   "FPATH": rec["path"], "MODE": "new", "TITLE": "Checked proof",
                   "OMA_PUSH_GAP": "90"}
            jobs.append((work, env))
        Path("/tmp/oma-last-group-push").write_text(f"{int(time.time()) - 82}\n")
        for work, env in jobs:
            processes.append(subprocess.Popen(["bash", "base/tools/git_merge.sh"], cwd=work, env=env,
                                              stdout=subprocess.PIPE, start_new_session=True))
        deadline = time.monotonic() + 35
        while time.monotonic() < deadline and not (ROOT / "push-accepted").exists():
            if any(process.poll() is not None for process in processes):
                raise RuntimeError("grouped writer exited before the publication was intercepted")
            time.sleep(.1)
        assert (ROOT / "push-accepted").exists(), "grouped writer did not publish"
        assert all(process.poll() is None for process in processes)
        assert journal.credits() == []
    finally:
        for process in processes:
            if process.poll() is None:
                os.killpg(process.pid, signal.SIGKILL)
            process.communicate(timeout=5)


def intercept_git(args):
    # Only the production writer's push to the isolated bare fixture is
    # intercepted. Give both authentic workers time to enter the real spool.
    tip = args[-1].split(":")[0] if args else ""
    if "push" not in args or "origin" not in args or args[-1] != f"{tip}:refs/heads/main":
        os.execv(os.environ["REPLAY_GIT"], [os.environ["REPLAY_GIT"], *args])
    remote = STATE / "remote.git"
    base = Path("base")
    assert git(base, "remote", "get-url", "origin") == str(remote)
    rows = [row.split("\t") for row in Path("gm_results").read_text().splitlines()]
    members = [(int(request.split(".")[1]), commit) for request, result, commit in rows if result == "OK"]
    assert {seq for seq, _ in members} == {20, 21}
    assert members[-1][1] == tip
    journal = Handoff(ROOT / "writer.sqlite", 4)
    main = git(remote, "rev-parse", "main")
    journal.stage(main, tip, members, 100)
    assert journal.mark_attempted(tip, 101)
    journal.checkpoint(STATE / "writer.sqlite")
    subprocess.run([os.environ["REPLAY_GIT"], *args], check=True)
    (ROOT / "push-accepted").touch()
    time.sleep(45)
    raise RuntimeError("the test should interrupt the writer before its reply")


def receiver():
    remote = STATE / "remote.git"
    fixture = json.loads((STATE / "fixture.json").read_text())
    store = Handoff(STATE / "writer.sqlite", 4)
    chain = git(remote, "rev-list", "--first-parent", "main").splitlines()
    assert len(chain) == 3 and chain[-1] == fixture["base"]
    assert store.recover(chain[0], lambda oid, _: oid in chain, 102) == "merged"
    assert store.recover(chain[0], lambda oid, _: oid in chain, 103) == "none"
    assert store.pending() == []
    assert not store.can_push(191, 90) and store.can_push(192, 90)
    published = dict(store.credits())
    assert published.keys() == {20, 21}
    requests = []

    class Site(BaseHTTPRequestHandler):
        def do_POST(self):
            assert self.path == "/api/verdict"
            requests.append(json.loads(self.rfile.read(int(self.headers["Content-Length"]))))
            self.send_response(200 if len(requests) > 1 else 503)
            self.end_headers()
            self.wfile.write(b'{"ok":true}' if len(requests) > 1 else b'{"error":"busy"}')

    site = ThreadingHTTPServer(("127.0.0.1", 0), Site)
    runner = Thread(target=site.serve_forever, daemon=True)
    runner.start()
    env = {**os.environ, "OMA_SITE": f"http://127.0.0.1:{site.server_port}", "REPO": "fixture/review",
           "CREDIT_RETRY_FILE": str(ROOT / "credit_retry.txt")}
    for key in ("ACTIONS_ID_TOKEN_REQUEST_URL", "ACTIONS_ID_TOKEN_REQUEST_TOKEN", "LEDGER_FILE"):
        env.pop(key, None)
    try:
        for item in fixture["records"]:
            pr, path = item["pr"], item["path"]
            merge = published[pr]
            assert git(remote, "rev-parse", f"{merge}^2") == item["head"]
            assert git(remote, "diff", "--name-status", f"{merge}^1", merge) == f"A\t{path}"
            assert git(remote, "show", f"{merge}:{path}") + "\n" == item["contents"]
            (ROOT / "pr.json").write_text(json.dumps(dict(number=pr, base={"ref": "main"},
                user={"login": "fixture"}, body="", html_url=f"https://example.test/pull/{pr}")))
            (ROOT / "files.json").write_text(json.dumps([dict(filename=path, status="added")]))
            env.update(MERGE_SHA=merge, CREDIT_PR=str(ROOT / "pr.json"), CREDIT_FILES=str(ROOT / "files.json"))
            if pr == 20:
                assert subprocess.run(["bash", TOOLS / "credit.sh", str(pr)], cwd=ROOT, env=env).returncode != 0
                assert Handoff(STATE / "writer.sqlite", 4).credits() == list(published.items())
                assert (ROOT / "credit_retry.txt").read_text() == "20\n"
            subprocess.run(["bash", TOOLS / "credit.sh", str(pr)], cwd=ROOT, env=env, check=True)
            assert requests[-1]["mergeSha"] == merge and requests[-1]["pr"] == pr
            assert requests[-1]["files"] == [dict(filename=path, status="added")]
            store.acknowledge_credit(pr, merge)
    finally:
        site.shutdown()
        runner.join()
        site.server_close()
    assert requests[0] == requests[1]
    assert Handoff(STATE / "writer.sqlite", 4).credits() == []
    print("Recovered both exact-head merges and their credits on a fresh runner")


if __name__ == "__main__":
    if sys.argv[1] == "git":
        intercept_git(sys.argv[2:])
    else:
        {"sender": sender, "receiver": receiver}[sys.argv[1]]()
