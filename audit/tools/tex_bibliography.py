#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
tex_bibliography.py
Turn the converted reference list into a bibliography, and check that nothing
was lost on the way.

The converter reads the reference list as forty-three ordinary paragraphs
beginning `[1]`, `[2]`, and the citations in the text as literal brackets. That
is what the Word document says. LaTeX needs a bibliography and `\\cite`, so that
the numbers are produced rather than typed and a missing entry is an error
rather than a silent gap.

**The entries are carried verbatim, not parsed into fields.** Splitting an
entry into author, title, journal, volume, pages and year is a transcription,
and a transcription of forty-three entries is forty-three chances to move a
comma into a title or drop a translator. A `\\bibitem` holding the entry as
written cannot do that, and it can be checked by string comparison against the
document, which is what this does. Structured BibTeX is what a publisher wants
for production; it is not what a submission is judged on, and it can be done
once by the publisher's own staff from a paper that has been accepted.

**The numbers do not change.** Entries are emitted in the document's order and
`\\bibitem` numbers them from one, so `[17]` in the printed paper stays `[17]`.
Every cross reference in the text, and the citation check that reads the paper,
continue to mean what they meant.

What is verified, and it fails on any of them:

- every entry in the document appears in the bibliography with the same text
- every entry in the bibliography appears in the document
- the multiset of citation numbers in the text is unchanged by the conversion
- no citation points at an entry that does not exist

Usage:
    python3 audit/tools/tex_bibliography.py PAPER.docx IN.tex OUT.tex
    python3 audit/tools/tex_bibliography.py PAPER.docx IN.tex --check
    python3 audit/tools/tex_bibliography.py --check          (the paper of record)
Exit:
    0 if every check passes, 1 otherwise.
"""

import argparse
import re
import sys
import zipfile
from collections import Counter
import xml.etree.ElementTree as ET

W = '{http://schemas.openxmlformats.org/wordprocessingml/2006/main}'

ENTRY_DOCX = re.compile(r'^\[(\d{1,3})\]\s+(.*)$', re.S)
ENTRY_TEX = re.compile(r'^\{\[\}(\d{1,3})\{\]\}\s+(.*)$', re.S)
BIBITEM = re.compile(r'^\\bibitem\{ref:(\d{1,3})\}\s+(.*)$', re.S)
CITE_CMD = re.compile(r'\\cite\{([^}]*)\}')

# A bracket holding only reference numbers. Anything else -- an interval, an
# index, a bracket inside mathematics -- is not a citation and is left alone.
CITE_TEX = re.compile(r'\{\[\}([\d,\s\u2013-]{1,40})\{\]\}')
CITE_DOCX = re.compile(r'\[([\d,\s\u2013-]{1,40})\]')


def normalise(s):
    """One spelling for text that came through two different readers.

    The converter writes en and em dashes as hyphen runs, curly quotes as
    commands, and a non-breaking space as a tilde. None of that is a difference
    in the reference; all of it would defeat a string comparison."""
    # A control word swallows the space that ends it: the converter writes
    # `\\textquotesingle s` for an apostrophe followed by a letter, and LaTeX
    # sets that as `'s`. Removing the command without the space leaves `' s`,
    # which is not what either the document or the printed page says.
    s = re.sub(r"\\textquotesingle\s*", "'", s)
    s = re.sub(r'\\textquotedbl\s*', '"', s)
    s = s.replace('\\&', '&').replace('\\%', '%').replace('\\_', '_')
    s = s.replace('\\#', '#').replace('\\$', '$').replace('\\{', '{')
    s = s.replace('\\}', '}').replace('\\textasciitilde', '~')
    s = s.replace('{[}', '[').replace('{]}', ']')
    s = re.sub(r'\\href\{[^}]*\}\{([^}]*)\}', r'\1', s)
    s = re.sub(r'\\url\{([^}]*)\}', r'\1', s)
    s = re.sub(r'\\emph\{([^}]*)\}', r'\1', s)
    s = s.replace('~', ' ')
    # an empty group is how the converter ends a command before a letter,
    # as in `\\textquotesingle{}s`; it is not a space and not a character
    s = s.replace('{}', '')
    s = s.replace('---', '\u2014').replace('--', '\u2013')
    s = s.replace('\u2019', "'").replace('\u2018', "'")
    s = s.replace('\u201c', '"').replace('\u201d', '"')
    s = re.sub(r'\s+', ' ', s)
    return s.strip()


def docx_references(path):
    """The reference list of the paper, by number, in order."""
    with zipfile.ZipFile(path) as z:
        root = ET.fromstring(z.read('word/document.xml'))
    paras = [''.join(t.text or '' for t in p.iter() if t.tag == W + 't')
             for p in root.iter(W + 'p')]
    heads = [i for i, t in enumerate(paras) if t.strip() == 'References']
    if len(heads) != 1:
        raise SystemExit('expected one References heading, found %d' % len(heads))
    body, entries, order = paras[:heads[0]], {}, []
    for t in paras[heads[0]:]:
        m = ENTRY_DOCX.match(t.strip())
        if m:
            entries[m.group(1)] = normalise(m.group(2))
            order.append(m.group(1))
    return body, entries, order


def bracket_numbers(inner):
    """The entry numbers a citation bracket names, with a range expanded.

    `[16\u201320]` names five entries. Until v4.8 every number in a bracket was
    read by itself, so the range was read as 16 and 20 and converted to a
    citation of those two; the printed LaTeX then said `[16, 20]`, and both
    sides of the comparison agreed because both made the same mistake."""
    nums = []
    for part in inner.replace('ref:', '').split(','):
        part = part.strip()
        if not part:
            continue
        m = re.fullmatch(r'(\d{1,3})\s*(?:\u2013|--|-)\s*(\d{1,3})', part)
        if m:
            a, b = int(m.group(1)), int(m.group(2))
            if b <= a:
                raise SystemExit('citation range %r runs backwards' % part)
            nums.extend(str(k) for k in range(a, b + 1))
        elif re.fullmatch(r'\d{1,3}', part):
            nums.append(part)
        else:
            raise SystemExit('citation bracket part %r is not a number or a range'
                             % part)
    return nums


def cited(texts, pattern):
    """Every reference number appearing in a citation, in either form."""
    c = Counter()
    for t in texts:
        for m in pattern.finditer(t):
            for n in bracket_numbers(m.group(1)):
                c[n] += 1
    return c


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('docx', nargs='?')
    ap.add_argument('source', nargs='?')
    ap.add_argument('target', nargs='?')
    ap.add_argument('--check', action='store_true',
                    help='verify only; write nothing')
    args = ap.parse_args()
    if not args.docx and args.check:
        from tex_equations import paper_of_record_files
        args.docx, args.source = paper_of_record_files()
    if not args.source:
        raise SystemExit('give the paper and the LaTeX, or --check alone for the paper of record')
    if not args.target and not args.check:
        raise SystemExit('give a target, or --check')

    body, entries, order = docx_references(args.docx)
    lines = open(args.source, encoding='utf-8').read().split('\n')

    # Two readings of each entry are kept. `found` is normalised and is what
    # the comparison uses; `raw` is the LaTeX as the converter wrote it and is
    # what gets emitted. A first version emitted the normalised text, which had
    # unescaped every ampersand, per cent and underscore in the reference list
    # and left LaTeX to read them as its own syntax. The compile caught it.
    # The output of a previous run is checked in its own form. `body.tex` is
    # committed, so the file a reader has in front of them is the converted
    # one; a checker that only understands the input would fail on it and
    # teach the reader to ignore the failure.
    converted = any(l.startswith('\\begin{thebibliography}') for l in lines)
    if converted:
        entry_pat, cite_pat = BIBITEM, CITE_CMD
        print('the LaTeX is already converted; checking bibitems and cites')
    else:
        entry_pat, cite_pat = ENTRY_TEX, CITE_TEX

    kept, found, raw, forder = [], {}, {}, []
    for line in lines:
        m = entry_pat.match(line.strip())
        if m:
            found[m.group(1)] = normalise(m.group(2))
            raw[m.group(1)] = m.group(2).strip()
            forder.append(m.group(1))
        else:
            kept.append(line)

    print('entries in the document : %d' % len(entries))
    print('entries in the LaTeX    : %d' % len(found))

    failures = []
    for n in order:
        if n not in found:
            failures.append('[%s] is in the document and not in the LaTeX' % n)
        elif found[n] != entries[n]:
            a, b = entries[n], found[n]
            i = next((k for k in range(min(len(a), len(b))) if a[k] != b[k]),
                     min(len(a), len(b)))
            failures.append('[%s] differs at character %d\n        document: '
                            '%s\n        LaTeX   : %s'
                            % (n, i, a[max(0, i - 30):i + 40],
                               b[max(0, i - 30):i + 40]))
    for n in found:
        if n not in entries:
            failures.append('[%s] is in the LaTeX and not in the document' % n)
    if order != forder:
        failures.append('the entries are in a different order')

    before = cited(body, CITE_DOCX)
    after = cited(kept, cite_pat)
    if before != after:
        for n in sorted(set(before) | set(after), key=int):
            if before[n] != after[n]:
                failures.append('[%s] is cited %d time(s) in the document and '
                                '%d in the LaTeX' % (n, before[n], after[n]))
    missing = sorted(set(after) - set(entries), key=int)
    for n in missing:
        failures.append('[%s] is cited and has no entry' % n)

    print('citation instances      : %d in the document, %d in the LaTeX'
          % (sum(before.values()), sum(after.values())))
    print('distinct cited          : %d' % len(after))

    if failures:
        print('\nFAILED')
        for f in failures:
            print('   %s' % f)
        return 1
    print('\nEvery entry is carried through unchanged, in the same order, and '
          'every\ncitation still points where it did.')

    if args.check:
        return 0
    if converted:
        print('\nAlready converted; nothing written. Run with --check.')
        return 0

    out = []
    for line in kept:
        out.append(CITE_TEX.sub(
            lambda m: '\\cite{%s}' % ','.join(
                'ref:%s' % n for n in bracket_numbers(m.group(1))),
            line))
    out.append('')
    out.append('\\begin{thebibliography}{%d}' % len(order))
    for n in order:
        out.append('\\bibitem{ref:%s} %s' % (n, raw[n]))
    out.append('\\end{thebibliography}')
    open(args.target, 'w', encoding='utf-8').write('\n'.join(out))
    print('written : %s' % args.target)
    return 0


if __name__ == '__main__':
    sys.exit(main())
