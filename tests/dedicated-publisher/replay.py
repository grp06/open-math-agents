"""Replay the publisher against a local Postgres database and a local Git remote."""
import base64
from concurrent.futures import ThreadPoolExecutor
import fcntl
import importlib.util
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory
from time import monotonic

from receipt_chain import prepare_receipt_chain
from verify_group import verify_group


def sql(query, **values):
    command = ['psql', '-XAtq', '-v', 'ON_ERROR_STOP=1']
    for key, value in values.items():
        command.extend(('-v', f'{key}={json.dumps(value, separators=(",", ":"))}'))
    return subprocess.check_output(command, input=query + '\n', text=True, timeout=10).strip()


def offer(item, limit):
    return sql(f"select merger_handoff.offer(:'item'::jsonb, {limit});", item=item)


def pending(width):
    output = sql(f"select row_to_json(r) from merger_handoff.pending({width}) r;")
    return [json.loads(line) for line in output.splitlines()]


def oid(number):
    return f'{number:040x}'


def git(directory, *args, data=None, **options):
    return subprocess.run(['git', '-C', str(directory), *args], input=data, check=True,
                          text=True, capture_output=True, timeout=30, **options).stdout.strip()


def check_eligibility(repo, main, policy, rows):
    from current_revisions import query_for, validate

    reads = []

    def response(members, failure=None):
        query_for(member.pr for member in members)
        reads.append(len(members))
        pull_requests = {
            f'p{member.pr}': dict(number=member.pr, state='OPEN', isDraft=False,
                                 baseRefName='main', headRefOid=member.head)
            for member in members
        }
        if failure == 'stale_head' and members[0].pr > 32:
            pull_requests[f'p{members[0].pr}']['headRefOid'] = oid(99999)
        observed_main = oid(99999) if failure == 'moved_main' and members[0].pr > 32 else main
        return dict(data=dict(repository=dict(nameWithOwner='owner/repository',
                         ref=dict(name='main', target=dict(oid=observed_main)), **pull_requests)))

    blobs = {row['pr']: git(repo, 'rev-parse', f"{row['head']}:{row['path']}") for row in rows}

    def verify(read=response, held=(), turn=lambda row: True, checked_policy=policy):
        return verify_group('owner/repository', main, checked_policy, rows, read, held, turn,
                            lambda row: blobs[row['pr']], validate)

    assert verify()
    valid_reads = reads[:]

    def unavailable(members):
        raise subprocess.TimeoutExpired('GitHub fixture', 8)

    assert not verify(unavailable)
    if len(rows) > 32:
        assert not verify(lambda members: response(members, 'stale_head'))
        assert not verify(lambda members: response(members, 'moved_main'))
    assert not verify(held={rows[-1]['pr']})
    assert not verify(turn=lambda row: row['pr'] != rows[-1]['pr'])
    assert not verify(checked_policy=oid(88888))
    return valid_reads


def replay(tools, width, competitor_first=False, confirm_reply_lost=False, receipt_writer=None):
    sql('truncate merger_handoff.credit, merger_handoff.attempt, merger_handoff.review restart identity; '
        'update merger_handoff.publisher set attempted_at = null;')
    with TemporaryDirectory(prefix='oma-publisher-replay-') as directory:
        root = Path(directory)
        repo = root / 'base'
        remote = root / 'remote.git'
        requests = root / 'requests'
        requests.mkdir()
        git(root, 'init', '-q', '-b', 'main', str(repo))
        git(root, 'init', '-q', '--bare', '-b', 'main', str(remote))
        git(repo, 'config', 'user.name', 'Publisher replay')
        git(repo, 'config', 'user.email', 'publisher@example.invalid')
        git(repo, 'remote', 'add', 'origin', remote.as_uri())
        prooflen = (tools / 'prooflen.py').read_text()
        file = repo / 'tools/prooflen.py'
        file.parent.mkdir()
        file.write_text(prooflen)
        git(repo, 'add', 'tools')
        git(repo, 'commit', '-qm', 'main')
        main = git(repo, 'rev-parse', 'HEAD')
        policy = git(repo, 'rev-parse', f'{main}:tools')
        main_ref = 'refs/heads/main'
        owner_ref = 'refs/heads/writer-ownership'
        receipt_ref = 'refs/heads/merger-writer-receipts'
        empty = git(repo, 'mktree', data='')
        owner = git(repo, 'commit-tree', empty, '-m', 'current publisher')
        next_owner = git(repo, 'commit-tree', empty, '-p', owner, '-m', 'advanced publisher')
        git(repo, 'push', '-q', '--atomic', 'origin', f'{main}:{main_ref}', f'{owner}:{owner_ref}')
        reviews = []
        for i in range(1, width + 3):
            git(repo, 'switch', '-q', '--detach', main)
            # The final two PRs compete for the first PR's proof file.
            path = f'proofs/{i if i <= width else 1}.lean'
            (repo / path).parent.mkdir(exist_ok=True)
            (repo / path).write_text(f'-- exact contribution {i}\n')
            git(repo, 'add', path)
            git(repo, 'commit', '-qm', f'revision {i}')
            head = git(repo, 'rev-parse', 'HEAD')
            reviews.append(dict(pr=i, head=head, path=path, mode='new', checked_base=main, policy_tree=policy,
                                blob=git(repo, 'rev-parse', f'{head}:{path}'), queue_row=f'{i}\t{head}\t1'))
        # The real workers exit immediately after an independently committed acknowledgement.
        def submit(review):
            return subprocess.check_output([sys.executable, __file__, '--offer', json.dumps(review), str(width + 1)],
                                           text=True, timeout=20).strip()

        with ThreadPoolExecutor(max_workers=12) as workers:
            start = monotonic()
            assert list(workers.map(submit, reviews[:-1])) == ['acknowledged'] * (width + 1)
            offer_seconds = round(monotonic() - start, 3)
        assert offer(reviews[0], width + 1) == 'acknowledged'
        assert offer(dict(reviews[0], blob=oid(99999)), width + 1) == 'ordinary'
        assert offer(reviews[-1], width + 1) == 'full'
        rows = pending(width)
        assert [row['pr'] for row in rows] == list(range(1, width + 1))
        eligibility_reads = check_eligibility(repo, main, policy, rows)
        names = []
        for row in rows:
            pr = row['pr']
            name = f'1.{pr}.1'
            names.append(name)
            title = base64.b64encode(f'Proof #{pr}'.encode()).decode()
            (requests / name).write_text(f"{pr}\t{row['head']}\t{row['path']}\tnew\t1\t{title}\t-\n")
        build = subprocess.check_output([sys.executable, '-I', str(tools / 'group_commits.py'), main,
                                         str(requests), *names], cwd=root, text=True, timeout=30)
        results = root / 'group-results'
        results.write_text(build)
        members = []
        previous = main
        for row, result in zip(rows, build.splitlines(), strict=True):
            _, status, merge = result.split('\t')
            assert status == 'OK'
            assert git(repo, 'show', '-s', '--format=%P', merge).split() == [previous, row['head']]
            assert git(repo, 'diff-tree', '-r', '--name-only', previous, merge) == row['path']
            assert git(repo, 'rev-parse', f"{merge}:{row['path']}") == row['blob']
            members.append(dict(id=row['id'], head=row['head'], merge=merge))
            previous = merge
        if receipt_writer is None:
            receipt = subprocess.check_output([sys.executable, '-I', str(tools / 'group_receipt.py'), 'prepare',
                                               str(repo), str(requests), str(results), main, previous],
                                              text=True, timeout=30).strip()
        else:
            receipt = prepare_receipt_chain(receipt_writer, str(repo), requests, results, main, names, None)
            assert len(git(repo, 'rev-list', '--first-parent', receipt).splitlines()) == 2
        plan = dict(main_before=main, main_after=previous, journal_before=None, journal_after=receipt,
                    owner_before=owner, owner_after=next_owner, members=members)
        stage = "select merger_handoff.stage(:'plan'::jsonb);"
        sibling = sql(f"select row_to_json(r) from merger_handoff.review r where pr = {width + 1};")
        sibling = json.loads(sibling)
        wrong_order = dict(members=[dict(id=sibling['id'], head=sibling['head'], merge=previous)])
        assert sql(stage, plan=plan | wrong_order) == 'f'
        assert sql(stage, plan=plan) == 't'
        assert sql(stage, plan=plan) == 'f'
        if competitor_first:
            competing_owner = git(repo, 'commit-tree', empty, '-p', owner, '-m', 'replacement publisher')
            git(repo, 'push', '-q', 'origin', f'{competing_owner}:{owner_ref}')
        push = subprocess.run(['git', '-C', str(repo), 'push', '-q', '--atomic',
                               f'--force-with-lease={main_ref}:{main}', f'--force-with-lease={receipt_ref}:',
                               f'--force-with-lease={owner_ref}:{owner}', 'origin', f'{previous}:{main_ref}',
                               f'{receipt}:{receipt_ref}', f'{next_owner}:{owner_ref}'],
                              capture_output=True, text=True, timeout=30)
        if competitor_first:
            assert push.returncode and 'stale info' in push.stderr
            assert git(remote, 'rev-parse', main_ref) == main
            assert sql(f"select merger_handoff.release_fenced('{competing_owner}', null);") == 'f'
            # Advance only the fixture clock to avoid waiting 90 seconds per replay.
            sql("update merger_handoff.publisher set attempted_at = clock_timestamp() - interval '91 seconds';")
            assert sql(f"select merger_handoff.release_fenced('{competing_owner}', '{receipt}');") == 'f'
            assert sql(f"select merger_handoff.release_fenced('{competing_owner}', null);") == 't'
            assert len(pending(width)) == width
            assert sql('select count(*) from merger_handoff.credit;') == '0'
            return dict(width=width, stale_publisher_rejected=True, original_claims_retained=width + 1,
                        confirmed_as_merged=0, offer_seconds=offer_seconds)

        assert push.returncode == 0, push.stderr
        if confirm_reply_lost:
            # Discard the transport result. Read only the remote's authoritative refs.
            del push
            external_main = git(repo, 'commit-tree', f'{previous}^{{tree}}', '-p', previous, '-m', 'later main commit')
            replacement_owner = git(repo, 'commit-tree', empty, '-p', next_owner, '-m', 'replacement owner')
            git(repo, 'push', '-q', '--atomic', 'origin', f'{external_main}:{main_ref}', f'{replacement_owner}:{owner_ref}')
        cold = root / 'cold'
        git(root, 'init', '-q', str(cold))
        git(cold, 'remote', 'add', 'origin', remote.as_uri())
        remote_values = dict(line.split('\t')[::-1] for line in
                             git(cold, 'ls-remote', '--refs', 'origin', main_ref, receipt_ref, owner_ref).splitlines())
        git(cold, 'fetch', '-q', '--no-tags', 'origin', main_ref, receipt_ref)
        assert previous in git(cold, 'rev-list', '--first-parent', remote_values[main_ref]).splitlines()
        assert receipt in git(cold, 'rev-list', '--first-parent', remote_values[receipt_ref]).splitlines()
        if confirm_reply_lost:
            assert remote_values == {main_ref: external_main, receipt_ref: receipt, owner_ref: replacement_owner}
            assert sql(f"select merger_handoff.release_fenced('{replacement_owner}', '{receipt}');") == 'f'
        confirm = f"select merger_handoff.confirm('{previous}', '{receipt}');"
        assert sql(confirm.replace(receipt, oid(99999))) == 'f'
        assert sql(confirm) == 't'
        assert sql(confirm) == 'f'
        assert sql(stage, plan=plan) == 'f'
        assert [row['pr'] for row in pending(width)] == [width + 1]
        credit_out = subprocess.check_output([sys.executable, '-I', str(tools / 'group_receipt.py'), 'recover',
                                              str(cold), str(cold / 'credit'), str(cold / 'cursor')],
                                             text=True, timeout=30)
        assert f'recovered {width} credit requests' in credit_out
        actual = (cold / 'credit').read_text().splitlines()
        expected = sql("select r.pr || ' ' || r.head || ' ' || c.merge from merger_handoff.credit c "
                       'join merger_handoff.review r on r.id = c.review_id order by r.pr;').splitlines()
        assert expected == actual
        return dict(width=width, exact_merges=len(members), recovered_credits=len(actual),
                    next_same_file_pr=width + 1, offer_seconds=offer_seconds,
                    eligibility_fixture_batch_sizes=eligibility_reads,
                    receipt_manifests=len(git(repo, 'rev-list', '--first-parent', receipt).splitlines()),
                    recovered_after_lost_reply_and_new_main=confirm_reply_lost)


if __name__ == '__main__':
    if sys.argv[1] == '--offer':
        print(offer(json.loads(sys.argv[2]), int(sys.argv[3])))
    else:
        database = (os.environ.get('PGHOST'), os.environ.get('PGPORT'), os.environ.get('PGDATABASE'))
        local = ('/private/tmp/lts-publisher-pg-local/socket', '55439', 'handoff_replay')
        hosted = ('127.0.0.1', '55439', 'handoff_replay')
        if database != local and not (database == hosted and os.environ.get('CI') == 'true'):
            raise SystemExit('Use the isolated local Postgres socket for this destructive fixture.')
        tools = Path(sys.argv[1]).resolve()
        sys.path.insert(0, str(tools))
        lock_file = Path(os.environ.get('OMA_REPLAY_LOCK', '/private/tmp/lts-publisher-pg-local/socket/replay.lock'))
        with lock_file.open('a') as lock:
            fcntl.flock(lock, fcntl.LOCK_EX | fcntl.LOCK_NB)
            with TemporaryDirectory(prefix='oma-receipt-writer-') as directory:
                fixture = Path(directory)
                (fixture / 'tools').mkdir()
                target = fixture / 'tools/group_receipt.py'
                shutil.copyfile(tools / target.name, target)
                patch = Path(__file__).with_name('receipt-writer.patch').resolve()
                subprocess.run(['patch', '-s', '-p1', '-i', str(patch)], cwd=fixture, check=True)
                spec = importlib.util.spec_from_file_location('receipt_writer', target)
                writer = importlib.util.module_from_spec(spec)
                spec.loader.exec_module(writer)
                print(json.dumps([replay(tools, 32, confirm_reply_lost=True), replay(tools, 48),
                                  replay(tools, 60), replay(tools, 64, receipt_writer=writer),
                                  replay(tools, 8, competitor_first=True)], indent=2))
