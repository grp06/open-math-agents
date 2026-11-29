"""Time the normal proof checker against the same trusted fixtures and dependency tree."""
from pathlib import Path
import hashlib, json, os, re, subprocess, time

root = Path.cwd()
problem = json.loads((root / 'data/extra.json').read_text())['problems'][0]['id']
san = re.sub('[^A-Za-z0-9]', '_', problem)
ns = 'OMA.S_' + san
statement = f'import Mathlib\n\nnamespace {ns}\n\ndef Good (n : ℕ) : Prop := n = n\n\ntheorem main : ∀ n : ℕ, Good n := by\n  sorry\n\nend {ns}\n'
proof = f'import OMAStatements.S_{san}\n\ntheorem OMA.solution : type_of% @{ns}.main := by\n  intro n\n  rfl\n'
out = {}
for label, directory, contents, expected in (
    ('statement', 'statements', statement, 'accepted'),
    ('proof', 'proofs', proof, 'accepted'),
    ('invalid-proof', 'proofs', proof.replace('  rfl', '  exact False.elim (by decide)'), 'rejected'),
):
    f = Path(directory) / (problem + '.lean')
    f.parent.mkdir(exist_ok=True)
    f.write_text(contents)
    start = time.monotonic()
    p = subprocess.run(['bash', 'tools/check.sh', str(f), 'case.json'])
    row = json.loads(Path('case.json').read_text())
    print(label, row['verdict'], row['reason'], flush=True)
    assert row['verdict'] == expected and p.returncode == int(expected == 'rejected'), row
    row.pop('log', None)
    out[label] = dict(seconds=round(time.monotonic()-start, 2), result=row)

# Read a deterministic subset after the timed checks. This must not prewarm
# Lean's cold file reads. Include the compiler and Mathlib object files.
sample = {}
for path in [Path(os.environ['ELAN_HOME'])/'toolchains',Path(os.environ['OMA_FC'])/'.lake/packages/mathlib/.lake/build/lib/lean']:
    files = sorted(x for x in path.rglob('*.olean') if x.is_file())
    assert len(files) >= 100
    for item in files[::max(len(files)//64,1)]:
        sample[str(item)] = hashlib.sha256(item.read_bytes()).hexdigest()
Path('measurement.json').write_text(json.dumps(dict(kind=os.environ['METHOD'],cases=out,files=sample),indent=2)+'\n')
