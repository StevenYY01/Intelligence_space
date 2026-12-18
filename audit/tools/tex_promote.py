#!/usr/bin/env python3
# -*- coding: utf-8 -*-
r"""
tex_promote.py
Turn the converter's output into the LaTeX the paper means: numbered display
equations, and mathematics pdfLaTeX can typeset.

In the Word document a displayed equation is an ordinary paragraph holding an
OMML object, a tab, and a parenthesised number. Nothing marks it as display
mathematics, so `pandoc` reads it as an inline formula in a paragraph of its
own and the number as text beside it. That is a faithful reading of what the
document says; it is not what the paper means.

This promotes each such paragraph to an `equation` environment carrying the
paper's own number as its label, so that a reference in the text can be
resolved and the numbering can be checked rather than retyped.

Two things it refuses to do quietly.

**It will not promote a different number of equations than expected.** The
count is passed in and asserted. The document has eighty-seven numbered display
equations (eighty-eight until v4.75 removed (F.5)); an extractor that finds a different number has either lost one or
picked up a row of the Appendix A notation table, whose cross references end in
a parenthesised number of the same shape. Both happened while this was written.

**It will not renumber.** The paper's numbers are kept verbatim as labels,
including the appendix forms `B.9` and `E.1`. A LaTeX counter would produce a
sequence of its own, and every cross reference in the text, every entry in the
equation audit and every figure caption would then be talking about a different
equation. Whether the printed numbers should eventually come from LaTeX is a
separate decision, and it is not one to make silently in a conversion.

**Characters the converter passes through.** `pandoc` emits some mathematics as
the Unicode character rather than as a command, and pdfLaTeX cannot set those:
the proof-end marker, the double angle brackets of the comparability
functional, a circumflexed H for the Hamiltonian, the tick and cross of the
model-comparison tables. Each is replaced by the command for the same symbol,
wrapped in `\ensuremath` where it occurs in prose as well as in mathematics --
the proof-end marker does. A character above U+2000 or in the Greek block with no entry in the table
is reported and left alone rather than dropped, because a symbol silently
removed from an equation is the failure this whole apparatus exists to catch.

Usage:
    python3 audit/tools/tex_promote.py IN.tex OUT.tex --expect 87
Exit:
    0 if exactly the expected number were promoted and every character was
    either mapped or known to be safe, 1 otherwise.
"""

import argparse
import re
import sys

# Characters pdfLaTeX cannot set, against the command for the same symbol.
SUBSTITUTIONS = {
    '\u25ab': r'\ensuremath{\square}',    '\u25a1': r'\ensuremath{\square}',
    '\u25a0': r'\ensuremath{\blacksquare}',
    '\u2717': r'\ding{55}',               '\u2713': r'\ding{51}',
    '\u2032': r'\ensuremath{\prime}',
    '\u27ea': r'\ensuremath{\llangle}',   '\u27eb': r'\ensuremath{\rrangle}',
    '\u1d45': r'\ensuremath{^{\alpha}}',  '\u2080': r'\ensuremath{_{0}}',
    '\u2212': '-',                        '\u229b': r'\ensuremath{\circledast}',
    '\u2264': r'\ensuremath{\leq}',       '\u221e': r'\ensuremath{\infty}',
    '\u2113': r'\ensuremath{\ell}',       '\u2112': r'\ensuremath{\mathcal{L}}',
    '\u2110': r'\ensuremath{\mathcal{I}}', '\u211d': r'\ensuremath{\mathbb{R}}',
    '\u2115': r'\ensuremath{\mathbb{N}}',  '\u21d4': r'\ensuremath{\Leftrightarrow}',
    '\u03d5': r'\ensuremath{\phi}',       '\u03c6': r'\ensuremath{\varphi}',
    '\u03bb': r'\ensuremath{\lambda}',    '\u03b8': r'\ensuremath{\theta}',
    '\u03b1': r'\ensuremath{\alpha}',     '\u0124': r'\hat{H}',
    '\u2265': r'\ensuremath{\geq}',       '\u2284': r'\ensuremath{\not\subset}',
    '\u03b2': r'\ensuremath{\beta}',      '\u039b': r'\ensuremath{\Lambda}',
}

# Characters above U+2000 that pdfLaTeX sets without help, so their presence is
# not a finding. Anything else above U+2000 is reported.
SAFE_ABOVE_U2000 = set('\u2016\u2192\u27e8\u27e9\u2018\u2019\u201c\u201d\u2013\u2014\u2026')


# A paragraph that is one inline formula followed by a parenthesised number,
# and nothing else. Anything more on the line is prose and is left alone.
DISPLAY = re.compile(
    r'^\\\((?P<math>.+)\\\)\s*\((?P<label>\d{1,3}|[A-Z]\.\d{1,2}[a-z]?)\)\s*$')


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('source')
    ap.add_argument('target')
    ap.add_argument('--expect', type=int, required=True,
                    help='how many numbered display equations the document has')
    args = ap.parse_args()

    text = open(args.source, encoding='utf-8').read()
    replaced = {c: text.count(c) for c in SUBSTITUTIONS if c in text}
    for c, tex in SUBSTITUTIONS.items():
        text = text.replace(c, tex)
    # The Greek block is below U+2000 and pdfLaTeX cannot set it either; until
    # v4.8 only characters above U+2000 were reported, and a beta and a capital
    # lambda in v4.76's prose reached the compiler unreported.
    stray = sorted({c for c in text
                    if (ord(c) > 0x2000 or 0x0370 <= ord(c) <= 0x03FF)
                    and c not in SAFE_ABOVE_U2000})

    out, promoted, seen = [], [], {}
    for n, line in enumerate(text.split('\n'), 1):
        m = DISPLAY.match(line.strip())
        if not m:
            out.append(line)
            continue
        label = m.group('label')
        if label in seen:
            raise SystemExit(
                'label (%s) appears twice, at lines %d and %d. The paper '
                'numbers each equation once; two paragraphs claiming the same '
                'number is a defect in the document or in the pattern above, '
                'and either way it must not be resolved by choosing one.'
                % (label, seen[label], n))
        seen[label] = n
        out.append('\\begin{equation}\\label{eq:%s}\\tag{%s}' % (label, label))
        out.append(m.group('math'))
        out.append('\\end{equation}')
        promoted.append(label)

    print('characters replaced : %d occurrence(s) of %d symbol(s)'
          % (sum(replaced.values()), len(replaced)))
    if stray:
        print('UNMAPPED  : %s' % ' '.join(
            '%s U+%04X' % (c, ord(c)) for c in stray))
        print('            Each was left in place. Add it to SUBSTITUTIONS or '
              'confirm that\n            pdfLaTeX sets it, and add it to '
              'SAFE_ABOVE_U2000.')
    print('promoted : %d' % len(promoted))
    print('expected : %d' % args.expect)
    if stray:
        return 1
    if len(promoted) != args.expect:
        missing = args.expect - len(promoted)
        print('\nThe count does not match. %s'
              % ('%d equation(s) were not recognised as display mathematics; '
                 'look for a paragraph carrying prose beside the formula.'
                 % missing if missing > 0 else
                 '%d paragraph(s) were promoted that are not display '
                 'mathematics; the notation table of Appendix A is the usual '
                 'source.' % -missing))
        return 1

    open(args.target, 'w', encoding='utf-8').write('\n'.join(out))
    print('written  : %s' % args.target)
    print('\nNumbers are carried through as \\tag, not generated. A reference '
          'in the text\nresolves through \\eqref{eq:LABEL}.')
    return 0


if __name__ == '__main__':
    sys.exit(main())
