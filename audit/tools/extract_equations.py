#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
extract_equations.py
Extract every numbered display equation from a .docx, with the prose around it.

Layer 5 of the audit runbook. The output is the inventory to be classified:
definition, machine-checked, numerically verified, or unchecked.

Usage:
    python3 extract_equations.py paper.docx [--out equations.json]

The equation label is whatever appears in parentheses at the end of a paragraph
that also contains mathematics: (12), (B.9), (A.3a). Adjust LABEL if the paper
numbers differently.
"""
import argparse
import json
import re
import sys
import zipfile
import xml.etree.ElementTree as ET

W = '{http://schemas.openxmlformats.org/wordprocessingml/2006/main}'
M = '{http://schemas.openxmlformats.org/officeDocument/2006/math}'
LABEL = re.compile(r'\((\d+|[A-Z]\.\d+[a-z]?)\)\s*$')


def render(e):
    """Flatten OMML into readable notation. Not a faithful renderer; enough to
    tell one equation from another and to spot a misplaced exponent."""
    t = e.tag.replace(M, '')
    if t == 't':
        return e.text or ''
    if t == 'sSup':
        b, s = e.find(M + 'e'), e.find(M + 'sup')
        return '(%s)^{%s}' % (render(b) if b is not None else '?',
                              render(s) if s is not None else '?')
    if t == 'sSub':
        b, s = e.find(M + 'e'), e.find(M + 'sub')
        return '%s_{%s}' % (render(b) if b is not None else '?',
                            render(s) if s is not None else '?')
    if t == 'sSubSup':
        b = e.find(M + 'e'); sb = e.find(M + 'sub'); sp = e.find(M + 'sup')
        return '%s_{%s}^{%s}' % (render(b) if b is not None else '?',
                                 render(sb) if sb is not None else '?',
                                 render(sp) if sp is not None else '?')
    if t == 'd':
        b = e.find(M + 'e')
        return '(%s)' % (render(b) if b is not None else '?')
    if t == 'f':
        n, d = e.find(M + 'num'), e.find(M + 'den')
        return '[%s / %s]' % (render(n) if n is not None else '?',
                              render(d) if d is not None else '?')
    if t == 'rad':
        d = e.find(M + 'e')
        return 'sqrt(%s)' % (render(d) if d is not None else '?')
    if t == 'nary':
        b = e.find(M + 'e'); sb = e.find(M + 'sub'); sp = e.find(M + 'sup')
        ch = e.find(M + 'naryPr/' + M + 'chr')
        return '%s_{%s}^{%s}(%s)' % (ch.get(M + 'val') if ch is not None else 'S',
                                     render(sb) if sb is not None else '',
                                     render(sp) if sp is not None else '',
                                     render(b) if b is not None else '')
    return ''.join(render(c) for c in e)


def text_of(p):
    return re.sub(r'\s+', ' ', ''.join(n.text or '' for n in p.iter(W + 't'))).strip()


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('docx')
    ap.add_argument('--out', default='equations.json')
    ap.add_argument('--context', type=int, default=3,
                    help='paragraphs of prose to keep either side')
    args = ap.parse_args()

    root = ET.fromstring(zipfile.ZipFile(args.docx).read('word/document.xml'))
    paras = list(root.iter(W + 'p'))

    def heading(i):
        for k in range(i, -1, -1):
            st = paras[k].find(W + 'pPr/' + W + 'pStyle')
            if st is not None and st.get(W + 'val', '').startswith('Heading'):
                return text_of(paras[k])
        return '?'

    rows = []
    for i, p in enumerate(paras):
        m = LABEL.search(text_of(p))
        if not m or not list(p.iter(M + 'oMath')):
            continue
        c = args.context
        rows.append({
            'para': i,
            'label': m.group(1),
            'section': heading(i),
            'math': ' '.join(re.sub(r'\s+', ' ', render(o)) for o in p.iter(M + 'oMath')),
            'before': ' '.join(filter(None, (text_of(paras[k])
                                             for k in range(max(0, i - c), i))))[-400:],
            'after': ' '.join(filter(None, (text_of(paras[k])
                                            for k in range(i + 1, min(len(paras), i + 1 + c)))))[:400],
        })

    json.dump(rows, open(args.out, 'w'), indent=1, ensure_ascii=False)
    print('%d numbered equations -> %s' % (len(rows), args.out))
    if not rows:
        print('none found; check that LABEL matches how this paper numbers equations',
              file=sys.stderr)
        return 1

    from collections import Counter
    print('\nby section:')
    for sec, n in Counter(r['section'][:50] for r in rows).most_common():
        print('  %-52s %d' % (sec, n))
    return 0


if __name__ == '__main__':
    sys.exit(main())
