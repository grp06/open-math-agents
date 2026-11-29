"""Journal wide Git updates using the existing version-one receipt format."""
from pathlib import Path
from tempfile import TemporaryDirectory


def prepare_receipt_chain(journal, repo, spool, results, main, members, previous):
    if not 1 <= len(members) <= 64:
        raise ValueError('invalid publisher group')
    rows = results.read_text().splitlines()
    if len(rows) != len(members) or any(line.split('\t', 2)[1:2] != ['OK'] for line in rows):
        raise ValueError('incomplete publisher results')
    if [line.split('\t', 1)[0] for line in rows] != members:
        raise ValueError('publisher result order changed')
    with TemporaryDirectory(prefix='oma-receipt-chain-') as directory:
        segment = Path(directory) / 'group-results'
        for start in range(0, len(rows), 32):
            chunk = rows[start:start + 32]
            tip = chunk[-1].split('\t')[2]
            segment.write_text('\n'.join(chunk) + '\n')
            verified = journal.read_group(repo, spool, segment, main, tip)
            previous = journal.write_receipt(repo, main, tip, verified, previous)
            main = tip
    return previous
