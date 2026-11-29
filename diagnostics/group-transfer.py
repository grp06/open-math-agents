"""Fetch the same historical groups, verify their trees and push to isolated local recipients."""
import base64
import json
import os
from pathlib import Path
import re
import shutil
import struct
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
    # receive-pack hides the PR refs, but upload-pack can negotiate their objects.
    # Only main is advertised as a writable branch to this comparison.
    for j, sha in enumerate(sorted(refs)):
        git(recipient, 'update-ref', f'refs/replay/pins/{j}', sha)
        git(recipient, 'update-ref', '-d', f'refs/heads/source-{j}')
    for group in groups:
        for row in group['members']:
            git(recipient, 'update-ref', f"refs/pull/{row['pr']}/head", row['head'])
    git(recipient, 'config', '--add', 'receive.hideRefs', 'refs/replay/')
    git(recipient, 'config', '--add', 'receive.hideRefs', 'refs/pull/')
    capture = root / 'receive'
    capture.write_text('#!/usr/bin/env bash\nset -o pipefail\nunset GIT_ALTERNATE_OBJECT_DIRECTORIES\ntee "$WRITER_WIRE" | git receive-pack "$@"\n')
    capture.chmod(0o755)
    results = []
    for mode in ('ordinary', 'retry', 'borrowed'):
        copy_repo(recipient, root / f'receiver-{mode}')
    script = (source / 'tools/git_merge.sh').read_text().split('try_group_build() {', 1)[1]
    script = 'try_group_build() {' + script.split('\nfor ROUND in ', 1)[0]
    script += """
G="git -C base"; MAXCHAIN=60; RACE="non-fast-forward"; MYREPO=$(git -C base rev-parse --absolute-git-dir)
ID=(-c user.name=fixture -c user.email=fixture@example.test)
lead
"""
    # Pin only the main ref read to the historical start of this group. The
    # checkout's push URL is a local repository and the workflow has read access.
    shim = root / 'bin'; shim.mkdir()
    (shim/'git').write_text("""#!/usr/bin/env bash
args=()
for arg in "$@"; do
  if [[ $arg == '+refs/heads/main:refs/oma/main' ]]; then arg="+$FIXTURE_MAIN:refs/oma/main"; fi
  args+=("$arg")
done
exec /usr/bin/git "${args[@]}"
""")
    (shim/'git').chmod(0o755)
    for i, group in enumerate(groups):
        rows = group['members']; timings = {}
        slots = root / f'cohort-{i}'; slots.mkdir()
        for j, row in enumerate(rows,1):
            slot = slots / f'base_{j}'; copy_repo(seed, slot)
            git(slot,'fetch','-q','--no-tags','--depth=1','origin',row['head'])
            assert git(slot,'rev-parse',row['head']+':'+row['path']) == row['blob']
            assert git(slot,'cat-file','-t',row['blob']) == 'blob'
        for mode in (('ordinary','retry','borrowed') if i%2==0 else ('borrowed','retry','ordinary')):
            host=root/f'{i}-{mode}'; host.mkdir()
            policy=host/'base/.github'; policy.mkdir(parents=True)
            (policy/'merger-group-build').write_text('use 56 4102444800\n')
            if mode!='ordinary': (policy/'merger-filtered-groups').write_text('use 1 4102444800\n')
            work=host/'work_1';work.mkdir(); writer=host/'base_1'
            copy_repo(slots/'base_1',writer); (work/'base').symlink_to(writer)
            shutil.copy2(source/'tools/group_commits.py',writer/'tools')
            store=root/f'receiver-{mode}'
            git(store,'update-ref','refs/heads/main',group['before'])
            git(writer,'remote','set-url','--push','origin',store.as_uri())
            git(writer,'config','remote.origin.receivepack',str(capture))
            spool=host/'spool';(spool/'req').mkdir(parents=True);(spool/'res').mkdir()
            prior_config=(writer/'.git/config').read_bytes()
            for j,row in enumerate(rows,1):
                src=host/f'base_{j}'
                if j!=1:src.symlink_to(slots/f'base_{j}',target_is_directory=True)
                title=base64.b64encode(f"review (#{row['pr']})".encode()).decode()
                fields=[str(row['pr']),row['head'],row['path'],row['mode'],str(os.getpid()),title,str(src/'.git')]
                (spool/'req'/f'{j:04}').write_text('\t'.join(fields)+'\n')
            env=dict(os.environ,PATH=str(shim)+os.pathsep+os.environ['PATH'],GITHUB_WORKSPACE=str(host),
                     Q=str(spool),MEASURE_RECOVERY='1' if mode!='ordinary' else '0',
                     MEASURE_BORROWED='1' if mode=='borrowed' else '0',FIXTURE_MAIN=group['before'],WRITER_WIRE=str(host/'wire'))
            start=time.monotonic()
            run=subprocess.run(['bash','-u','-c',script],cwd=work,env=env,text=True,capture_output=True,timeout=75)
            elapsed=time.monotonic()-start
            assert run.returncode==0,run.stderr
            timing=re.search(r'group commit: (\d+) merges .* fetch=([.\d]+)s build=([.\d]+)s push=([.\d]+)s builder=(\w+)',run.stderr)
            if not timing:
                assert mode=='filtered' and 'unpack failed' in run.stderr and 'from promisor remote' in run.stderr,run.stderr
                assert git(store,'rev-parse','main')==group['before']
                assert all((spool/'res'/f'{j:04}').read_text().split()==['ALONE','-'] for j in range(1,len(rows)+1))
                timings[mode]=dict(incomplete_pack=True,individual_retries=len(rows),elapsed=round(elapsed,3))
                shutil.rmtree(host)
                continue
            retried='incomplete pack refused, retrying the group' in run.stderr
            assert timing[5]==('group' if mode=='ordinary' or retried else 'filtered'),run.stderr
            assert int(timing[1])==len(rows)
            parent=group['before']
            for j,row in enumerate(rows,1):
                receipt=(spool/'res'/f'{j:04}').read_text().split()
                assert receipt[0]=='OK'
                oid=receipt[1]
                assert git(store,'show','-s','--format=%T %P',oid).split()==[row['tree'],parent,row['head']]
                assert git(store,'rev-parse',oid+':'+row['path'])==row['blob']
                parent=oid
            assert git(store,'rev-parse','main')==parent
            assert (writer/'.git/config').read_bytes()==prior_config
            timings[mode]=dict(fetch=float(timing[2]),build=float(timing[3]),local_push=float(timing[4]),elapsed=round(elapsed,3))
            wire=(host/'wire').read_bytes()
            pack=wire.index(b'PACK')
            version,objects=struct.unpack('>II',wire[pack+4:pack+12])
            assert version in (2,3) and objects>=len(rows), (version,objects)
            timings[mode].update(group_retried=retried,wire_bytes=len(wire),pack_bytes=len(wire)-pack,pack_objects=objects)
            if (work/'gm-filtered.git').is_dir():
                timings[mode]['scratch_kib'] = int(subprocess.check_output(['du','-sk',work/'gm-filtered.git']).split()[0])
            shutil.rmtree(host)
        results.append(dict(group=group['after'],count=len(rows),timing=timings))
        print(results[-1],flush=True)
        shutil.rmtree(slots)
    Path('group-transfer.json').write_text(json.dumps(results,indent=2)+'\n')
