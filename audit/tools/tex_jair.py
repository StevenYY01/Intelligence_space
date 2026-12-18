#!/usr/bin/env python3
# -*- coding: utf-8 -*-
r"""
tex_jair.py
Derive the JAIR body from the checked LaTeX conversion of the paper, and check
that the derivation changed only what the journal's template requires.

The conversion in latex/IST_body_v*.tex is checked against the paper of record
equation by equation, entry by entry and caption by caption. JAIR does not
accept it as it stands. The journal's Author Kit requires its own class, an
author-year bibliography through BibLaTeX with the acmauthoryear style ("Do not
use the acmnumeric style"), acknowledgements in an `acks` environment, the
references before the appendices, and no keywords or classification codes in
the document. Each of those is a delta from the checked conversion, and each
is applied here as code that states how many times it must apply, in the
manner of make_submission.py for the Word copies.

**What changes, and what checks it.**

- The title block, the keywords, the MSC and ACM classifications, the
  abstract heading and the manual contents listing are removed; the template
  sets the title and abstract from the wrapper, and the abstract is written to
  a file of its own that the wrapper reads, so it is the paper's abstract and
  not a copy of it.
- Section numbers are produced by LaTeX instead of being typed. The numbers
  the paper prints are stripped from the headings, and the counters LaTeX will
  use are simulated heading by heading; a heading whose simulated number is not
  the number the paper gives it is a failure. `--aux` repeats the comparison
  against the labels of a compiled document, so the simulation is itself
  checked.
- Numeric citations become author-year ones. Where the text names the authors
  beside the bracket -- "Legg and Hutter [8]" -- the names and the citation
  become one `\citet`, which prints the same names from the bibliography. The
  names removed must be exactly the surnames of the entry, as
  tools/checkrefs.py reads them from the paper, so the printed text says what
  the paper says. Everywhere else the citation stays parenthetical.
- The numbered bibliography is replaced by latex/IST_references.bib. Every
  entry there is compared token by token with the entry of the same number in
  the paper; the comparison ignores only the words a reference style supplies
  ("in", "eds.", "vol.", "DOI", "ISBN", "and", "trans.", "ser.", "Article",
  "et al."), ordinal suffixes, and the spelling of a date.
- The sequence of cited entries, in order of appearance, must be the same in
  the JAIR body as in the checked conversion.
- Lean names in tables may break after a dot or an underscore, which the
  journal's narrower measure needs; no printed character changes.

**What it does not check.** The wording of prose is not compared with the
paper; the conversion is pandoc's, and the deltas here are the only edits
made to it. The bibliography check is a multiset comparison, so it cannot see
two tokens exchanged between fields of one entry.

Usage:
    python3 audit/tools/tex_jair.py --check        (the files of the paper of record)
    python3 audit/tools/tex_jair.py PAPER.docx BODY.tex BIB.bib OUT_BODY.tex OUT_ABSTRACT.tex
    python3 audit/tools/tex_jair.py PAPER.docx BODY.tex BIB.bib OUT_BODY.tex OUT_ABSTRACT.tex --check
    python3 audit/tools/tex_jair.py PAPER.docx BODY.tex BIB.bib OUT_BODY.tex OUT_ABSTRACT.tex --aux FILE.aux
Exit:
    0 if every delta applied as stated and every check passed, 1 otherwise.
"""

import argparse
import os
import re
import sys
from collections import Counter

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(os.path.dirname(os.path.dirname(HERE)), 'tools'))
from checkrefs import (NAMED_WORKS, attributed_names, entry_surnames, paragraphs,  # noqa: E402
                       split_at_references)

HEADING = re.compile(
    r'\\hypertarget\{(?P<id>[^}]*)\}\{%\n\\(?P<cmd>section|subsection|subsubsection)'
    r'\{(?P<title>.*)\}\\label\{(?P=id)\}\}')
CITE = re.compile(r'\\cite\{(ref:\d{1,3}(?:,ref:\d{1,3})*)\}')

# Words a reference style supplies, which one side may carry and the other not.
FORMAT_WORDS = {'in', 'eds', 'ed', 'vol', 'doi', 'isbn', 'and', 'trans', 'ser', 'article',
                'others', 'et', 'al'}
MONTHS = ['january', 'february', 'march', 'april', 'may', 'june', 'july', 'august',
          'september', 'october', 'november', 'december']

# The headings the paper sets at its second level that are not chapters.
BACK_MATTER = {'Abstract', 'Contents', 'Acknowledgements', 'Code and Data Availability',
               'References'}


# ------------------------------------------------------------------ bibliography

def parse_bib(path):
    """Entries of a BibLaTeX file as key -> (type, {field: value}). Values are
    brace-delimited; a value that is not is an error rather than a guess."""
    text = open(path, encoding='utf-8').read()
    text = '\n'.join(l for l in text.split('\n') if not l.lstrip().startswith('%'))
    entries, i = {}, 0
    while True:
        m = re.compile(r'@(\w+)\{([^,\s]+),').search(text, i)
        if not m:
            break
        etype, key, j = m.group(1).lower(), m.group(2), m.end()
        fields = {}
        while True:
            fm = re.compile(r'\s*(\w+)\s*=\s*\{').match(text, j)
            if not fm:
                end = re.compile(r'\s*\}').match(text, j)
                if not end:
                    raise SystemExit('%s: cannot read the field at offset %d' % (key, j))
                j = end.end()
                break
            depth, k = 1, fm.end()
            while depth:
                if k >= len(text):
                    raise SystemExit('%s: unbalanced braces' % key)
                depth += {'{': 1, '}': -1}.get(text[k], 0)
                k += 1
            fields[fm.group(1).lower()] = text[fm.end():k - 1]
            j = k
            comma = re.compile(r'\s*,').match(text, j)
            if comma:
                j = comma.end()
        if key in entries:
            raise SystemExit('duplicate key %s' % key)
        entries[key] = (etype, fields)
        i = j
    return entries


def tokens(s):
    """Content tokens of a reference, in either form."""
    s = s.replace('{', '').replace('}', '')
    out = []
    for t in re.findall(r'[^\W_]+', s.lower()):
        t = re.sub(r'^(\d+)(st|nd|rd|th)$', r'\1', t)
        if t not in FORMAT_WORDS:
            out.append(t)
    return out


def bib_tokens(fields):
    out = []
    for name, value in fields.items():
        if name == 'date':
            m = re.fullmatch(r'(\d{4})-(\d{2})-(\d{2})', value)
            if not m:
                raise SystemExit('date %r is not YYYY-MM-DD' % value)
            value = '%d %s %s' % (int(m.group(3)), MONTHS[int(m.group(2)) - 1], m.group(1))
        out.extend(tokens(value))
    return Counter(out)


def number_of(key):
    m = re.match(r'r(\d{2})[a-z]', key)
    if not m:
        raise SystemExit('key %s does not begin with r and an entry number' % key)
    return str(int(m.group(1)))


def check_bibliography(paper, bib):
    """Every entry of the paper against the entry of the same number here."""
    _, refs = split_at_references(paragraphs(paper))
    paper_entries = {}
    for t in refs:
        m = re.match(r'\[(\d{1,2})\]\s+(.*)$', t)
        if m:
            paper_entries[m.group(1)] = t
    keys = {number_of(k): k for k in bib}
    failures = []
    if sorted(keys, key=int) != sorted(paper_entries, key=int):
        failures.append('entry numbers differ: paper %s, bibliography %s'
                        % (sorted(paper_entries, key=int), sorted(keys, key=int)))
    for n, text in paper_entries.items():
        if n not in keys:
            continue
        a = Counter(tokens(re.sub(r'^\[\d{1,2}\]\s+', '', text)))
        b = bib_tokens(bib[keys[n]][1])
        if a != b:
            failures.append('[%s] %s: only in the paper %s; only in the bibliography %s'
                            % (n, keys[n], sorted((a - b).elements()),
                               sorted((b - a).elements())))
    return keys, paper_entries, failures


# ------------------------------------------------------------------ body

def split_blocks(text):
    """The body as a preamble and a list of (heading match, content) blocks."""
    heads = list(HEADING.finditer(text))
    plain = len(re.findall(r'^\\(?:sub)*section\{', text, re.M))
    if len(heads) != plain:
        raise SystemExit('%d headings in the body, %d read with their anchors; a heading '
                         'the pattern cannot read would be carried through unnumbered'
                         % (plain, len(heads)))
    pre = text[:heads[0].start()] if heads else text
    blocks = []
    for k, h in enumerate(heads):
        end = heads[k + 1].start() if k + 1 < len(heads) else len(text)
        blocks.append((h, text[h.end():end]))
    return pre, blocks


def paragraphs_of(content):
    return [p for p in re.split(r'\n\s*\n', content.strip()) if p.strip()]


class Counters:
    """The section counters LaTeX will use, simulated."""

    def __init__(self):
        self.n = [0, 0, 0]
        self.appendix = False

    def label(self, depth):
        first = chr(ord('A') + self.n[0] - 1) if self.appendix else str(self.n[0])
        return '.'.join([first] + [str(x) for x in self.n[1:depth]])

    def step(self, depth):
        self.n[depth - 1] += 1
        for d in range(depth, 3):
            self.n[d] = 0
        return self.label(depth)


def heading_number(title):
    """(depth, number, appendix?, rest) of a numbered heading, or None."""
    m = re.match(r'^Appendix ([A-H])\.\s+(.*)$', title)
    if m:
        return 1, m.group(1), True, m.group(2)
    m = re.match(r'^([A-H](?:\.\d+){1,2})\.\s+(.*)$', title)
    if m:
        return m.group(1).count('.') + 1, m.group(1), True, m.group(2)
    m = re.match(r'^(\d+(?:\.\d+){0,2})\.\s+(.*)$', title)
    if m:
        return m.group(1).count('.') + 1, m.group(1), False, m.group(2)
    return None


COMMANDS = {1: 'section', 2: 'subsection', 3: 'subsubsection'}


def convert_headings(blocks, failures):
    """Headings with LaTeX's numbers in place of typed ones, the appendix
    switch placed before the first appendix, and the back matter separated."""
    counters = Counters()
    main, appendix, back = [], [], {}
    expected = {}
    depth_now = 0
    for h, content in blocks:
        title, cmd, hid = h.group('title'), h.group('cmd'), h.group('id')
        if title in BACK_MATTER:
            if cmd != 'subsection':
                failures.append('back-matter heading %r at the wrong level' % title)
            back[title] = content
            continue
        num = heading_number(title)
        if num is None:
            if cmd != 'subsubsection':
                failures.append('unnumbered heading %r is not at the third level of the '
                                'converter, where statement headings stand' % title)
            depth = min(depth_now + 1, 3)
            new = '\\hypertarget{%s}{%%\n\\%s*{%s}\\label{%s}}' % (
                hid, COMMANDS[depth], title, hid)
        else:
            depth, number, is_app, rest = num
            if is_app and not counters.appendix:
                counters.appendix = True
                counters.n = [0, 0, 0]
                appendix.append('\\appendix\n')
            if number.split('.')[-1] == '0' and depth > 1:
                appendix_or_main = appendix if counters.appendix else main
                appendix_or_main.append('\\setcounter{%s}{-1}\n' % COMMANDS[depth])
                counters.n[depth - 1] = -1
            produced = counters.step(depth)
            if produced != number:
                failures.append('heading %r: LaTeX would number it %s' % (title, produced))
            expected[hid] = number
            depth_now = depth
            new = '\\hypertarget{%s}{%%\n\\%s{%s}\\label{%s}}' % (
                hid, COMMANDS[depth], rest, hid)
        (appendix if counters.appendix else main).append(new + content)
    return main, appendix, back, expected


def convert_citations(text, entries, keys, failures):
    """Numeric citations to author-year ones; names beside a single citation
    folded into \\citet when they are the entry's surnames."""
    out, pos, folded, kept = [], 0, 0, 0
    for m in CITE.finditer(text):
        nums = [k.split(':')[1] for k in m.group(1).split(',')]
        new_keys = ','.join(keys[n] for n in nums)
        before = text[pos:m.start()]
        replacement = '\\cite{%s}' % new_keys
        if len(nums) == 1:
            n = nums[0]
            # A table cell sets the names in bold; the command is markup, not a word.
            window = re.sub(r'\\(?:textbf|emph|textit)\{', ' ',
                            re.sub(r'~', '\u00a0', before[-200:]))
            claim = attributed_names(window)
            surnames, corporate = entries[n]
            if claim and (' '.join(claim[1]), n) not in NAMED_WORKS and claim[0] != 'possessive':
                kind, names = claim
                if kind == 'etal':
                    literal = names[0] + ' et al.'
                    ok = names[0] == surnames[0] and (len(surnames) >= 3 or corporate)
                elif kind == 'list':
                    literal = (names[0] + ' and ' + names[1] if len(names) == 2
                               else ', '.join(names[:-1]) + ', and ' + names[-1])
                    ok = names == surnames
                else:
                    literal = names[0]
                    ok = names == surnames
                if not ok:
                    failures.append('[%s]: the text names %s, the entry %s'
                                    % (n, names, surnames))
                tail = re.search(re.escape(literal) + r'(?:~|\s)*$', before)
                if not tail:
                    failures.append('[%s]: the names %r are not where the citation '
                                    'expects them' % (n, literal))
                else:
                    before = before[:tail.start()]
                    replacement = '\\citet{%s}' % new_keys
                    folded += 1
                    # "(Oseledets [26])" is already a parenthetical citation;
                    # \citet inside the parentheses would print two pairs.
                    if before.endswith('(') and text[m.end():m.end() + 1] == ')':
                        before = before[:-1]
                        replacement = '\\cite{%s}' % new_keys
                        out.append(before)
                        out.append(replacement)
                        pos = m.end() + 1
                        continue
            else:
                kept += 1
        else:
            kept += 1
        before = re.sub(r'~$', ' ', before)
        out.append(before)
        out.append(replacement)
        pos = m.end()
    out.append(text[pos:])
    return ''.join(out), folded, kept


IDENTIFIER = re.compile(r'IST(?:\.[A-Za-z0-9\']+|\\_[A-Za-z0-9\']*)+')


def breakable_identifiers(text):
    """Lean names in a table may break after a dot or an underscore. In the
    journal's narrower measure the longest names of Table H.1 ran up to 34pt
    into the next column; the characters printed are unchanged."""
    count = 0

    def table(m):
        nonlocal count

        def name(n):
            nonlocal count
            count += 1
            return re.sub(r'(\.|\\_)', r'\1\\allowbreak{}', n.group(0))
        return IDENTIFIER.sub(name, m.group(0))
    out = re.sub(r'\\begin\{longtable\}.*?\\end\{longtable\}', table, text, flags=re.S)
    return out, count


def cited_sequence(text):
    seq = []
    for m in re.finditer(r'\\cite[tp]?\{([^}]*)\}', text):
        for k in m.group(1).split(','):
            seq.append(k.split(':')[1] if k.startswith('ref:') else number_of(k))
    return seq


def build(paper, body_path, bib_path):
    failures = []
    bib = parse_bib(bib_path)
    keys, paper_entries, bib_failures = check_bibliography(paper, bib)
    failures.extend(bib_failures)
    entries = {n: entry_surnames(t) for n, t in paper_entries.items()}

    text = open(body_path, encoding='utf-8').read()
    source_sequence = cited_sequence(text)
    pre, blocks = split_blocks(text)

    # The title block: title heading, subtitle, author, affiliation, keywords,
    # classifications. Every one is named, and each must be found once.
    title_head, title_content = blocks[0]
    if title_head.group('cmd') != 'section':
        failures.append('the first heading is not the title')
    title_paras = paragraphs_of(title_content)
    named = [r'^\\textbf\{Phase Structure', r'^\\textbf\{Yong Yang\}$', r'^\\emph\{Department',
             r'^\\textbf\{Keywords:\}', r'^\\textbf\{MSC 2020:\}', r'^\\textbf\{ACM CCS:\}']
    if len(title_paras) != len(named) or not all(
            re.match(p, t) for p, t in zip(named, title_paras)):
        failures.append('the title block is not the six paragraphs expected')
    blocks = blocks[1:]

    main, appendix, back, expected = convert_headings(blocks, failures)
    for name in BACK_MATTER:
        if name not in back:
            failures.append('back-matter heading %r not found' % name)
    abstract = paragraphs_of(back.get('Abstract', ''))
    if len(abstract) != 1:
        failures.append('the abstract is %d paragraphs, 1 expected' % len(abstract))
    contents = paragraphs_of(back.get('Contents', ''))
    if len(contents) != 2:
        failures.append('the contents listing is %d paragraphs, 2 expected' % len(contents))
    refs = back.get('References', '')
    if refs.count('\\begin{thebibliography}') != 1:
        failures.append('the numbered bibliography was not found once')

    parts = ['%% Generated by audit/tools/tex_jair.py from %s. Do not edit.\n'
             % os.path.basename(body_path)]
    parts.extend(main)
    parts.append('\\hypertarget{code-and-data-availability}{%\n'
                 '\\section*{Code and Data Availability}\\label{code-and-data-availability}}'
                 + back.get('Code and Data Availability', ''))
    parts.append('\n\\begin{acks}\n%s\n\\end{acks}\n\n\\printbibliography\n\n'
                 % '\n\n'.join(paragraphs_of(back.get('Acknowledgements', ''))))
    parts.extend(appendix)
    jair = ''.join(parts)

    jair, folded, kept = convert_citations(jair, entries, keys, failures)
    jair, breakable = breakable_identifiers(jair)
    if not breakable:
        failures.append('no Lean name was found in a table; Table H.1 has moved or changed form')
    if cited_sequence(jair) != source_sequence:
        failures.append('the cited entries, in order, differ from the checked conversion')
    if re.search(r'\\cite\{ref:|\\bibitem|thebibliography', jair):
        failures.append('a numeric citation or bibliography survived')
    abstract_tex = ('% Generated by audit/tools/tex_jair.py from ' + os.path.basename(body_path)
                    + '. Do not edit.\n' + (abstract[0] if abstract else '') + '\n')
    stats = {'headings numbered by LaTeX': len(expected),
             'entries compared': len(paper_entries),
             'citations folded into \\citet': folded,
             'citations kept parenthetical': kept,
             'Lean names made breakable': breakable,
             'cited entries in order': len(source_sequence)}
    return jair, abstract_tex, expected, stats, failures


def check_aux(aux, expected, failures):
    """The numbers a compiled document gives the headings, against the paper's."""
    text = open(aux, encoding='utf-8', errors='replace').read()
    got = dict(re.findall(r'\\newlabel\{([^}]*)\}\{\{([^}]*)\}', text))
    for hid, number in expected.items():
        if got.get(hid) != number:
            failures.append('heading %s: compiled as %r, the paper gives %s'
                            % (hid, got.get(hid), number))


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('docx', nargs='?')
    ap.add_argument('body', nargs='?')
    ap.add_argument('bib', nargs='?')
    ap.add_argument('out_body', nargs='?')
    ap.add_argument('out_abstract', nargs='?')
    ap.add_argument('--check', action='store_true',
                    help='rebuild in memory and require the files on disk to match')
    ap.add_argument('--aux', help='a compiled .aux whose heading numbers to check')
    args = ap.parse_args()
    given = [args.docx, args.body, args.bib, args.out_body, args.out_abstract]
    if any(given) and not all(given):
        raise SystemExit('give all five paths, or none for the files of the paper of record')
    if not any(given):
        # The files of the paper of record, named by its version, so that a
        # check run on every commit cannot be left pointing at an old body.
        from paper import paper_path, paper_version
        repo = os.path.dirname(os.path.dirname(HERE))
        v = paper_version().replace('.', '_')
        args.docx = paper_path()
        args.body = os.path.join(repo, 'latex', 'IST_body_%s.tex' % v)
        args.bib = os.path.join(repo, 'latex', 'IST_references.bib')
        args.out_body = os.path.join(repo, 'latex', 'IST_jair_body_%s.tex' % v)
        args.out_abstract = os.path.join(repo, 'latex', 'IST_jair_abstract_%s.tex' % v)
        for path in (args.body, args.bib):
            if not os.path.exists(path):
                raise SystemExit('%s does not exist; the conversion has not been run for %s'
                                 % (path, paper_version()))

    jair, abstract, expected, stats, failures = build(args.docx, args.body, args.bib)
    for k, v in stats.items():
        print('%-32s: %d' % (k, v))
    if args.aux:
        check_aux(args.aux, expected, failures)
        print('%-32s: %s' % ('compiled heading numbers', args.aux))
    if args.check:
        for path, content in ((args.out_body, jair), (args.out_abstract, abstract)):
            if not os.path.exists(path) or open(path, encoding='utf-8').read() != content:
                failures.append('%s is not what the conversion produces; regenerate it' % path)
    if failures:
        print('\nFAILED')
        for f in failures:
            print('   ' + f)
        return 1
    if not args.check:
        open(args.out_body, 'w', encoding='utf-8').write(jair)
        open(args.out_abstract, 'w', encoding='utf-8').write(abstract)
        print('written : %s, %s' % (args.out_body, args.out_abstract))
    print('\nThe JAIR body differs from the checked conversion only by the deltas '
          'stated,\nevery reference entry agrees with the paper, and every heading '
          'number is the paper\'s.')
    return 0


if __name__ == '__main__':
    sys.exit(main())
