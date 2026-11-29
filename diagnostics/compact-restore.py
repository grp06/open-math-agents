"""Compare actual extraction and compiler outcomes on two clean dependency trees."""
from pathlib import Path
import json
import os
import shutil
import subprocess
import tempfile
import time

root = Path('/mnt/oma')
first = os.environ['FIRST']
assert first in ('complete', 'compact') and os.environ['GITHUB_REPOSITORY'] == 'grp06/open-math-agents'
trees = ('elan', 'fc/.lake')
report = {}
with tempfile.TemporaryDirectory(dir=os.environ['RUNNER_TEMP']) as directory:
    archives = {}
    for mode in ('complete', 'compact'):
        archive = Path(directory) / (mode + '.tar.zst')
        filters = (['--exclude=*.ilean', '--exclude=*/.lake/build/ir/*.c']
                   if mode == 'compact' else [])
        subprocess.run(['tar', *filters, '-I', 'zstd -T0 -3', '-cf', archive, '-C', root, *trees], check=True)
        archives[mode] = archive
    for mode in (first, 'complete' if first == 'compact' else 'compact'):
        for name in trees:
            shutil.rmtree(root / name)
        subprocess.run(['git', '-C', root/'fc', 'reset', '-q', '--hard', 'HEAD'], check=True)
        subprocess.run(['git', '-C', root/'fc', 'clean', '-fdxq'], check=True)
        subprocess.run(['sync'], check=True)
        subprocess.run(['sudo', 'sh', '-c', 'echo 3 > /proc/sys/vm/drop_caches'], check=True)
        start = time.monotonic()
        subprocess.run(['tar', '-I', 'unzstd', '-xf', archives[mode], '-C', root], check=True)
        extraction = time.monotonic() - start
        start = time.monotonic()
        prebuilt = subprocess.run(['lake', 'build', '--no-build', 'FormalConjecturesUtil', 'FormalConjecturesForMathlib'],
                                  cwd=root/'fc', capture_output=True, text=True, timeout=120)
        preflight = time.monotonic() - start
        cases = subprocess.run(['python3', '-I', 'diagnostics/lean-cache-cases.py'],
                               env=dict(os.environ, METHOD=mode), timeout=360)
        row = dict(bytes=archives[mode].stat().st_size, extract_seconds=round(extraction, 2),
                   prebuilt=prebuilt.returncode, preflight_seconds=round(preflight, 2),
                   preflight_log=prebuilt.stderr[-350:], checker_status=cases.returncode)
        if cases.returncode == 0:
            evidence = json.loads(Path('measurement.json').read_text())
            row.update(cases=evidence['cases'], files=evidence['files'])
        report[mode] = row
        print(mode, {k:v for k,v in row.items() if k not in ('files', 'cases')}, flush=True)
    Path('compact-restore.json').write_text(json.dumps(report, indent=2) + '\n')
    a, b = report['complete'], report['compact']
    assert a['prebuilt'] == b['prebuilt'] == a['checker_status'] == b['checker_status'] == 0
    assert a['files'] == b['files']
    assert {k:r['result'] for k,r in a['cases'].items()} == {k:r['result'] for k,r in b['cases'].items()}
