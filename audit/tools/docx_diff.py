#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
docx_diff.py
Compare two .docx revisions paragraph by paragraph.

Word's own compare requires Word, produces a third document, and records the
result nowhere a check can read. This reads both documents, flattens each
paragraph to text, and prints a unified diff, so that "what changed between two
revisions" is a question with a reproducible answer.

What it sees and what it does not:

- **Sees** inserted, deleted and reworded paragraphs, including the text of
  display equations, because OMML text nodes are flattened alongside ordinary
  runs.
- **Does not see** formatting, styles, numbering, or a change that moves a
  paragraph without altering its text; a move is reported as one deletion and
  one insertion. It also does not see images. The part inventory printed at the
  end covers the second of those: a figure added or replaced changes the media
  list even when no paragraph changes.

A paragraph is flattened with a marker where mathematics occurred, so that a
change *inside* an equation is visible as a changed line rather than as an
unchanged one.

Usage:
    python3 audit/tools/docx_diff.py OLD.docx NEW.docx [--context N] [--stat]
Exit:
    0 if the documents have identical paragraph text, 1 otherwise.
"""

import argparse
import difflib
import os
import re
import sys
import zipfile

W = '{http://schemas.openxmlformats.org/wordprocessingml/2006/main}'
M = '{http://schemas.openxmlformats.org/officeDocument/2006/math}'

import xml.etree.ElementTree as ET


def paragraphs(path):
    """One line of text per paragraph, in document order.

    Text inside an OMML element is wrapped in the markers used below so that a
    reader can tell prose from mathematics, and so that a change inside an
    equation cannot be mistaken for a change beside one."""
    if not os.path.exists(path):
        raise SystemExit('no such file: %s' % path)
    with zipfile.ZipFile(path) as z:
        xml = z.read('word/document.xml')
    root = ET.fromstring(xml)
    out = []
    for p in root.iter(W + 'p'):
        parts = []
        for node in p.iter():
            tag = node.tag
            if tag == W + 't':
                parts.append(node.text or '')
            elif tag == M + 't':
                parts.append('‹%s›' % (node.text or ''))
            elif tag == W + 'tab':
                parts.append('\t')
            elif tag == W + 'br':
                parts.append(' ')
        line = ''.join(parts)
        line = re.sub(r'›\s*‹', '', line)     # join adjacent math runs
        line = re.sub(r'[ \t]+', ' ', line).strip()
        if line:
            out.append(line)
    return out


def parts_of(path):
    """The package inventory, with sizes. A figure changed without any text
    changing shows here and nowhere else."""
    with zipfile.ZipFile(path) as z:
        return {i.filename: i.file_size for i in z.infolist()}


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('old')
    ap.add_argument('new')
    ap.add_argument('--context', type=int, default=1)
    ap.add_argument('--stat', action='store_true',
                    help='counts only, no diff body')
    args = ap.parse_args()

    a, b = paragraphs(args.old), paragraphs(args.new)
    sm = difflib.SequenceMatcher(a=a, b=b, autojunk=False)
    added = removed = 0
    for tag, i1, i2, j1, j2 in sm.get_opcodes():
        if tag in ('replace', 'delete'):
            removed += i2 - i1
        if tag in ('replace', 'insert'):
            added += j2 - j1

    print('old : %-60s %5d paragraphs' % (os.path.basename(args.old), len(a)))
    print('new : %-60s %5d paragraphs' % (os.path.basename(args.new), len(b)))
    print('paragraphs removed or reworded : %d' % removed)
    print('paragraphs added or reworded   : %d' % added)
    print('similarity                     : %.4f' % sm.ratio())
    print()

    if not args.stat:
        for line in difflib.unified_diff(a, b, fromfile=args.old,
                                         tofile=args.new, lineterm='',
                                         n=args.context):
            print(line)
        print()

    pa, pb = parts_of(args.old), parts_of(args.new)
    only_a = sorted(set(pa) - set(pb))
    only_b = sorted(set(pb) - set(pa))
    resized = sorted(k for k in set(pa) & set(pb) if pa[k] != pb[k])
    print('package parts only in old : %s' % (', '.join(only_a) or 'none'))
    print('package parts only in new : %s' % (', '.join(only_b) or 'none'))
    print('package parts resized     : %d' % len(resized))
    media = [k for k in resized if k.startswith('word/media/')]
    if media:
        print('  of which images         : %s' % ', '.join(media))

    return 0 if a == b else 1


if __name__ == '__main__':
    sys.exit(main())
