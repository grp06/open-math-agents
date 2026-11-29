"""Compare ordinary tar extraction with two independent tar streams on a hosted runner."""
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import json
import os
import shutil
import subprocess
import tempfile
import time

root = Path('/mnt/oma')
paths = ['elan', 'fc/.lake']
first = os.environ['FIRST']
assert first in ('ordinary', 'split')
assert os.environ['GITHUB_REPOSITORY'] == 'grp06/open-math-agents'
reports = {}
with tempfile.TemporaryDirectory(dir=os.environ['RUNNER_TEMP']) as scratch:
    work = Path(scratch)
    groups = {'ordinary': [paths], 'split': [[path] for path in paths]}
    archives = {}
    for mode, groups_of_paths in groups.items():
        archives[mode] = []
        for i, members in enumerate(groups_of_paths):
            archive = work / f'{mode}-{i}.tar.zst'
            subprocess.run(['tar', '-I', 'zstd -T0 -3', '-cf', archive, '-C', root, *members], check=True)
            archives[mode].append(archive)

    def unpack(archive):
        subprocess.run(['tar', '-I', 'unzstd', '-xf', archive, '-C', root], check=True)

    for mode in (first, 'split' if first == 'ordinary' else 'ordinary'):
        for name in paths:
            shutil.rmtree(root / name)
        subprocess.run(['git', '-C', root/'fc', 'reset', '-q', '--hard', 'HEAD'], check=True)
        subprocess.run(['git', '-C', root/'fc', 'clean', '-fdxq'], check=True)
        # This job has a fresh dedicated VM. Remove page-cache advantages from the first trial.
        subprocess.run(['sync'], check=True)
        subprocess.run(['sudo', 'sh', '-c', 'echo 3 > /proc/sys/vm/drop_caches'], check=True)
        start = time.monotonic()
        with ThreadPoolExecutor(max_workers=len(archives[mode])) as workers:
            list(workers.map(unpack, archives[mode]))
        extraction = time.monotonic() - start
        subprocess.run(['python3', '-I', 'diagnostics/lean-cache-cases.py'], env=dict(os.environ, METHOD=mode), check=True)
        evidence = json.loads(Path('measurement.json').read_text())
        reports[mode] = dict(seconds=round(extraction, 2), bytes=sum(a.stat().st_size for a in archives[mode]),
                             cases=evidence['cases'], files=evidence['files'])
        print(mode, reports[mode]['seconds'], 'extraction seconds', flush=True)
    assert reports['ordinary']['files'] == reports['split']['files']
    for label in reports['ordinary']['cases']:
        assert reports['ordinary']['cases'][label]['result'] == reports['split']['cases'][label]['result']
    Path('extraction.json').write_text(json.dumps(reports, indent=2) + '\n')
