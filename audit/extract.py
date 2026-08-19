# -*- coding: utf-8 -*-
"""Extract every numbered display equation with its context and the evidence
already attached to it, so that each can be classified."""
import zipfile, re, json
import xml.etree.ElementTree as ET

DOC = '/mnt/user-data/outputs/repo/paper/intelligence_space_v4_71.docx'
W = '{http://schemas.openxmlformats.org/wordprocessingml/2006/main}'
M = '{http://schemas.openxmlformats.org/officeDocument/2006/math}'

root = ET.fromstring(zipfile.ZipFile(DOC).read('word/document.xml'))
paras = list(root.iter(W + 'p'))


def render(e):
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
        op = ch.get(M + 'val') if ch is not None else 'S'
        return '%s_{%s}^{%s}(%s)' % (op,
                                     render(sb) if sb is not None else '',
                                     render(sp) if sp is not None else '',
                                     render(b) if b is not None else '')
    return ''.join(render(c) for c in e)


def text_of(p):
    return re.sub(r'\s+', ' ', ''.join(n.text or '' for n in p.iter(W + 't'))).strip()


def math_of(p):
    return ' '.join(re.sub(r'\s+', ' ', render(o)) for o in p.iter(M + 'oMath'))


def nearest_heading(i):
    for k in range(i, -1, -1):
        st = paras[k].find(W + 'pPr/' + W + 'pStyle')
        if st is not None and st.get(W + 'val', '').startswith('Heading'):
            return text_of(paras[k])
    return '?'


rows = []
for i, p in enumerate(paras):
    t = text_of(p)
    m = re.search(r'\((\d+|[A-H]\.\d+[a-z]?)\)\s*$', t)
    if not m or not list(p.iter(M + 'oMath')):
        continue
    # a window of prose either side, for classification
    before = ' '.join(text_of(paras[k]) for k in range(max(0, i - 3), i) if text_of(paras[k]))
    after = ' '.join(text_of(paras[k]) for k in range(i + 1, min(len(paras), i + 4)) if text_of(paras[k]))
    rows.append({
        'para': i,
        'label': m.group(1),
        'section': nearest_heading(i),
        'math': math_of(p),
        'before': before[-320:],
        'after': after[:320],
    })

json.dump(rows, open('equations.json', 'w'), indent=1, ensure_ascii=False)
print('extracted %d numbered equations' % len(rows))
from collections import Counter
c = Counter(r['section'].split('.')[0] for r in rows)
for k, v in sorted(c.items(), key=lambda kv: -kv[1]):
    print('  %-42s %d' % (k[:42], v))
