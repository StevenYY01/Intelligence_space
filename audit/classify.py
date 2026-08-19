# -*- coding: utf-8 -*-
"""First pass: mechanical evidence for each equation.

Nothing here decides an equation is correct. It records what evidence exists,
so that the reading afterwards can be spent where there is none.
"""
import json, re, zipfile, os, subprocess

rows = json.load(open('equations.json'))

# --- evidence 1: does a Lean declaration sit near the equation in the paper?
DOC = '/mnt/user-data/outputs/repo/paper/intelligence_space_v4_71.docx'
xml = zipfile.ZipFile(DOC).read('word/document.xml').decode('utf-8')
cited = set(re.findall(r'IST\.[A-Za-z_][A-Za-z0-9_.]*[A-Za-z0-9_]', xml))

# --- evidence 2: is the equation's content reproduced by a verification script?
VER = '/mnt/user-data/outputs/repo/verification'
scripts = ''
if os.path.isdir(VER):
    for f in os.listdir(VER):
        if f.endswith('.py'):
            scripts += open(os.path.join(VER, f), encoding='utf-8', errors='replace').read()

NUMERIC_MARKERS = [
    ('4/27', 'critical drive'), ('0.148148', 'critical drive'),
    ('4/9', 'ceiling'), ('0.444444', 'ceiling'),
    ('qdist', 'quasi-metric'), ('0.811655', 'Appendix E'),
    ('window', 'alignment window'), ('dimension_count', 'dimension growth'),
    ('saturating', 'growth regimes'), ('agiNorm', 'orbit norm'),
]

def kind(r):
    """A coarse guess at what the equation is, from the prose around it."""
    b = (r['before'] + ' ' + r['after']).lower()
    if re.search(r'\bwe define\b|\bis defined\b|\bdefine\b|\bdenote', b): return 'definition'
    if re.search(r'\baxiom\b', r['section'].lower()): return 'axiom'
    if re.search(r'\bproof\b|\bsubstituting\b|\btaking logarithms\b|\bhence\b|\bit follows\b', b):
        return 'derivation step'
    if re.search(r'theorem|proposition|corollary|lemma', b): return 'result statement'
    return 'other'

for r in rows:
    r['kind'] = kind(r)
    r['numeric'] = [tag for pat, tag in NUMERIC_MARKERS if pat in scripts and pat in (r['math'] + r['after'])]

json.dump(rows, open('equations.json', 'w'), indent=1, ensure_ascii=False)

from collections import Counter
print('by kind:')
for k, v in Counter(r['kind'] for r in rows).most_common():
    print('  %-18s %d' % (k, v))
print()
print('equations whose surrounding prose names no result and no definition:')
for r in rows:
    if r['kind'] == 'other':
        print('  (%s) %-28s %s' % (r['label'], r['section'][:28], r['math'][:70]))
