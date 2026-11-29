"""Rank ordinary terminal rows before the dispatcher's existing queue sorts."""
import os
import re
import sys

number = re.compile(rb'([0-9]+)$')
identity = re.compile(rb'[A-Za-z0-9][A-Za-z0-9._-]*')
sha = re.compile(rb'[a-f0-9]{40}')
attempt = re.compile(rb'[1-9][0-9]*')
with open('all.tsv','rb') as records:
    for raw in records:
        cols = raw.removesuffix(b'\n').split(b'\t')
        if len(cols) == 7:
            cols.append(b'')
        if len(cols) != 8 or not all(cols[:7]):
            sys.exit(2)
        rid, head, att, url, updated, conclusion, title, mode = cols
        if (not identity.fullmatch(rid) or not sha.fullmatch(head) or not attempt.fullmatch(att)
                or conclusion == b'action_required'):
            sys.exit(2)
        if conclusion == b'skipped' or os.path.exists(b'done/'+rid+b'.'+att):
            continue
        p = b'1' if conclusion == b'success' or mode else b'0'
        n = number.search(title)
        sys.stdout.buffer.write(b'\t'.join([p,n[1] if n else b'999999',*cols])+b'\n')
