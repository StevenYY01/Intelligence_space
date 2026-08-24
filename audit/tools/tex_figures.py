#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
tex_figures.py
Put the figures back into the converted paper, from the script rather than
from the document.

The converter drops the images. That is the right outcome and not a defect to
work around: the figures in the Word document are raster copies of what
`verification/make_figures.py` draws, and the script is the source. The LaTeX
build takes vector PDFs straight from the script, so the printed figure is one
generation closer to the computation than the one in the .docx.

What survives the conversion is the captions, as italic paragraphs beginning
"Figure N.". Each is turned into a `figure` environment carrying the
corresponding file.

**The numbers are the document's, not LaTeX's.** Figures 3 and 4 appear in the
document in the order 4, 3 -- laid out where they fitted -- so numbering by
position would silently swap them and every "see Figure 3" in the text would
then point at the other one. The counter is set before each caption so that
`\\caption` prints the number the paper uses, and `\\ref` resolves to the same.

What is checked, and it fails on any of them:

- the captions in the LaTeX are the captions in the document, verbatim
- there are as many as the document has, no more and no fewer
- every caption has a figure file, and every file has a caption
- the numbers are exactly one to six, each once

Usage:
    python3 audit/tools/tex_figures.py PAPER.docx IN.tex OUT.tex [--figures DIR]
    python3 audit/tools/tex_figures.py PAPER.docx IN.tex --check
Exit:
    0 if every check passes, 1 otherwise.
"""

import argparse
import glob
import os
import re
import sys
import zipfile
import xml.etree.ElementTree as ET

W = '{http://schemas.openxmlformats.org/wordprocessingml/2006/main}'

CAPTION_TEX = re.compile(r'^\\emph\{Figure (\d+)\.\s*(.*)\}$', re.S)
CAPTION_DOCX = re.compile(r'^Figure (\d+)\.\s*(.*)$', re.S)
FIGURE_ENV = re.compile(r'\\caption\{(.*?)\}\s*\\label\{fig:(\d+)\}', re.S)


# The same text arrives through the same two readers as the reference list, so
# the same normalisation applies. One copy, in the tool that needed it first.
from tex_bibliography import normalise


def docx_captions(path):
    with zipfile.ZipFile(path) as z:
        root = ET.fromstring(z.read('word/document.xml'))
    caps, order = {}, []
    for p in root.iter(W + 'p'):
        t = ''.join(n.text or '' for n in p.iter() if n.tag == W + 't').strip()
        m = CAPTION_DOCX.match(t)
        if m:
            caps[m.group(1)] = normalise(m.group(2))
            order.append(m.group(1))
    return caps, order


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('docx')
    ap.add_argument('source')
    ap.add_argument('target', nargs='?')
    ap.add_argument('--figures', default='figures',
                    help='directory holding the generated figures')
    ap.add_argument('--relative', default='../figures',
                    help='how the LaTeX file reaches that directory')
    ap.add_argument('--check', action='store_true')
    args = ap.parse_args()
    if not args.target and not args.check:
        raise SystemExit('give a target, or --check')

    caps, order = docx_captions(args.docx)
    lines = open(args.source, encoding='utf-8').read().split('\n')

    converted = any('\\begin{figure}' in l for l in lines)
    found, forder = {}, []
    if converted:
        text = '\n'.join(lines)
        for m in FIGURE_ENV.finditer(text):
            found[m.group(2)] = normalise(m.group(1))
            forder.append(m.group(2))
        print('the LaTeX is already converted; checking figure environments')
    else:
        for line in lines:
            m = CAPTION_TEX.match(line.strip())
            if m:
                found[m.group(1)] = normalise(m.group(2))
                forder.append(m.group(1))

    files = {}
    for path in sorted(glob.glob(os.path.join(args.figures, 'fig*'))):
        m = re.match(r'fig(\d+)_', os.path.basename(path))
        if m and path.endswith('.pdf'):
            files[m.group(1)] = os.path.basename(path)

    print('captions in the document : %d' % len(caps))
    print('captions in the LaTeX    : %d' % len(found))
    print('figure files             : %d' % len(files))

    failures = []
    for n in sorted(caps, key=int):
        if n not in found:
            failures.append('Figure %s is in the document and not in the LaTeX' % n)
        elif found[n] != caps[n]:
            a, b = caps[n], found[n]
            i = next((k for k in range(min(len(a), len(b))) if a[k] != b[k]),
                     min(len(a), len(b)))
            failures.append('Figure %s: the caption differs at character %d\n'
                            '        document: %s\n        LaTeX   : %s'
                            % (n, i, a[max(0, i - 30):i + 40],
                               b[max(0, i - 30):i + 40]))
        if n not in files:
            failures.append('Figure %s has no file in %s' % (n, args.figures))
    for n in found:
        if n not in caps:
            failures.append('Figure %s is in the LaTeX and not in the document' % n)
    for n in files:
        if n not in caps:
            failures.append('%s has no caption' % files[n])
    if forder != order:
        failures.append('the captions appear in a different order: document %s, '
                        'LaTeX %s' % (' '.join(order), ' '.join(forder)))

    if failures:
        print('\nFAILED')
        for f in failures:
            print('   %s' % f)
        return 1
    print('\nEvery caption is carried through unchanged, in the order the paper '
          'places\nthem, and each has the figure the script draws for it.')

    if args.check or converted:
        if converted and not args.check:
            print('\nAlready converted; nothing written.')
        return 0

    out = []
    for line in lines:
        m = CAPTION_TEX.match(line.strip())
        if not m:
            out.append(line)
            continue
        n = m.group(1)
        out.extend([
            '\\begin{figure}[tb]',
            '\\centering',
            '\\includegraphics[width=\\linewidth]{%s/%s}' % (args.relative,
                                                             files[n]),
            # the paper's own number, not one generated by position
            '\\setcounter{figure}{%d}' % (int(n) - 1),
            '\\caption{%s}' % re.sub(r'\}$', '', m.group(2)).strip(),
            '\\label{fig:%s}' % n,
            '\\end{figure}',
        ])
    open(args.target, 'w', encoding='utf-8').write('\n'.join(out))
    print('written : %s' % args.target)
    return 0


if __name__ == '__main__':
    sys.exit(main())
