"""Fetch the same historical groups, verify their trees and push to isolated local recipients."""
import base64
import json
import os
from pathlib import Path
import shutil
import subprocess
import tempfile
import time

source = Path.cwd()
fixture = json.loads((source / 'diagnostics/writer-groups.json').read_text())
groups = fixture['groups']
upstream = 'https://github.com/lefttosolve2/open-math-agents.git'


def git(repo, *args, env=None):
    return subprocess.check_output(['git', '-C', repo, *args], env=env).decode().strip()


def copy_repo(src, dst):
    def copy(path, target):
        if Path(path).is_relative_to(src / 'objects') or Path(path).is_relative_to(src / '.git/objects'):
            os.link(path, target)
            return target
        return shutil.copy2(path, target)
    shutil.copytree(src, dst, copy_function=copy)


with tempfile.TemporaryDirectory() as scratch:
    root = Path(scratch)
    seed = root / 'seed'; seed.mkdir()
    git(seed, 'init', '-q'); git(seed, 'config', 'gc.auto', '0')
    git(seed, 'config', 'maintenance.auto', 'false')
    git(seed, 'remote', 'add', 'origin', upstream)
    git(seed, 'remote', 'set-url', '--push', 'origin', '/dev/null')
    git(seed, 'fetch', '-q', '--depth=1', '--no-tags', 'origin', fixture['seed'])
    git(seed, 'update-ref', 'refs/heads/base', fixture['seed'])
    (seed / 'tools').mkdir(); shutil.copy2(source/'tools/prooflen.py', seed/'tools')
    recipient = root / 'recipient'; recipient.mkdir()
    git(recipient, 'init', '--bare', '-q')
    refs = {g['before'] for g in groups} | {m['head'] for g in groups for m in g['members']}
    git(recipient, 'fetch', '-q', '--depth=1', '--no-tags', upstream,
        *[f'+{sha}:refs/heads/source-{i}' for i,sha in enumerate(sorted(refs))])
    results = []
    for mode in ('ordinary', 'filtered'):
        copy_repo(recipient, root / f'receiver-{mode}')
    for i, group in enumerate(groups):
        rows = group['members']
        modes = ['ordinary','filtered'] if i % 2 == 0 else ['filtered','ordinary']
        timings = {}
        for mode in modes:
            work = root / f'{i}-{mode}'; work.mkdir()
            writer = work / 'base'; copy_repo(seed, writer)
            store = root / f'receiver-{mode}'
            git(store, 'update-ref', 'refs/heads/review', group['before'])
            # Each leader has checked its own head before taking the main lock.
            git(writer, 'fetch', '-q', '--no-tags', '--depth=1', 'origin', rows[0]['head'])
            extra = []
            blobs = []
            if mode == 'filtered':
                git(writer, 'config', 'remote.origin.promisor', 'true')
                git(writer, 'config', 'remote.origin.partialclonefilter', 'blob:none')
                extra = ['--filter=blob:none']
                blobs = [r['blob'] for r in rows]
            req = work/'requests';req.mkdir()
            names = []
            for j, r in enumerate(rows):
                names.append(str(j))
                title = base64.b64encode(f"review (#{r['pr']})".encode()).decode()
                (req/str(j)).write_text('\t'.join([str(r['pr']),r['head'],r['path'],r['mode'],'1',title,'-'])+'\n')
            start = time.monotonic()
            git(writer, 'fetch', '-q', '--no-tags', '--depth=1', *extra, 'origin',
                '+'+group['before']+':refs/oma/main', *[r['head'] for r in rows[1:]], *blobs)
            fetched = time.monotonic()
            trace = work/'trace.jsonl'; env=dict(os.environ, GIT_TRACE2_EVENT=str(trace))
            out = subprocess.check_output(['python3','-I',source/'tools/group_commits.py',group['before'],req,*names], cwd=work,env=env,text=True)
            built = time.monotonic()
            prior = group['before']; commits=[]
            for r,line in zip(rows,out.splitlines(),strict=True):
                _, result, oid = line.split('\t'); assert result=='OK'
                assert git(writer,'show','-s','--format=%T %P',oid).split()==[r['tree'],prior,r['head']]
                prior=oid;commits.append(oid)
            prepush = time.monotonic()
            git(writer,'-c','push.negotiate=true','push','-q',store.as_uri(),prior+':refs/heads/review',env=env)
            pushed = time.monotonic()
            assert git(store,'rev-parse','refs/heads/review')==prior
            for r,oid in zip(rows,commits,strict=True):
                assert git(store,'rev-parse',oid+'^{tree}')==r['tree']
                assert git(store,'rev-parse',oid+':'+r['path'])==r['blob']
                assert git(store,'cat-file','-t',r['blob'])=='blob'
            commands = [json.loads(l) for l in trace.read_text().splitlines()]
            fetches = [e for e in commands if e.get('event')=='start' and 'fetch' in e.get('argv',[])]
            timings[mode] = dict(fetch=round(fetched-start,3),build=round(built-fetched,3),local_push=round(pushed-prepush,3),
                                 subsequent_fetch_processes=len(fetches))
            shutil.rmtree(work)
        results.append(dict(group=group['after'],count=len(rows),timing=timings))
        print(results[-1],flush=True)
    Path('group-transfer.json').write_text(json.dumps(results,indent=2)+'\n')
