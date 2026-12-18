#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
tex_equations.py
Compare the equations of a .docx against those of a .tex converted from it.

A conversion out of Word's native mathematics is the one operation in this
project that can reintroduce the failure it was built after. Equation (B.9) was
wrong because a correct intermediate step was transcribed into a displayed
equation with a fraction inverted, and it survived five checks. Converting a
paper's equations is that transcription performed 88 times, and the fact that a
machine performs it makes it repeatable, not correct.

This is the check. For each numbered display equation it reads the OMML from the
.docx and the mathematics from the .tex, reduces both to a sequence of content
atoms and a census of structural constructs, and requires them to agree.

**What it catches.** Content dropped, added, reordered or altered; a fraction
inverted, because the numerator and the denominator of every fraction are
compared as parts. Until v4.8 an inversion was caught only as a change of order,
and a change of order that keeps every atom was filed with the harmless
reorderings to be read by eye; a negative control written for v4.8 found that. Structure is
carried in the sequence rather than counted separately: a fraction contributes
the atom `frac` before its numerator, a subscript an underscore, a delimiter
its own brackets, so a construct that disappears takes its atom with it. An
earlier version also compared a census of constructs and reported a difference
on almost every equation, because the converter writes a plain parenthesis
where the document holds a delimiter object; the census said nothing the
sequence did not, and it is gone.

**What it does not catch.** A re-nesting that preserves both the order of the
atoms and the number of each construct -- regrouping a product under an
unchanged fraction, for instance. Catching that needs a parser on both sides
and a semantics to compare in, which would be a second implementation of the
converter and would drift from the first. The residue is small and it is
stated here rather than left for a reader to discover.

**Unmapped symbols are a failure, not a pass.** A character in the OMML with no
LaTeX counterpart in the table below cannot be compared, and an equation
containing one is reported as unverified rather than as matching.

Usage:
    python3 audit/tools/tex_equations.py                 (the paper of record)
    python3 audit/tools/tex_equations.py PAPER.docx PAPER.tex [--verbose]
Exit:
    0 if every numbered equation agrees, 1 otherwise.
"""

import argparse
import re
import sys
import unicodedata
import zipfile
import xml.etree.ElementTree as ET

W = '{http://schemas.openxmlformats.org/wordprocessingml/2006/main}'
M = '{http://schemas.openxmlformats.org/officeDocument/2006/math}'

# A label is a parenthesised number or appendix-letter number at the end of a
# paragraph. The notation table of Appendix A ends its rows with cross
# references of the same shape, which is why the paragraph must also carry
# mathematics and sit outside that table; see `notation_table` below.
LABEL = re.compile(r'\((\d{1,3}|[A-Z]\.\d{1,2}[a-z]?)\)\s*$')

# OMML constructs, and the marker each contributes to the census.
CONSTRUCTS = {
    M + 'f': 'FRAC', M + 'sSup': 'SUP', M + 'sSub': 'SUB',
    M + 'sSubSup': 'SUBSUP', M + 'rad': 'RAD', M + 'nary': 'NARY',
    M + 'd': 'DELIM', M + 'func': 'FUNC', M + 'm': 'MATRIX',
    M + 'limLow': 'LIMLOW', M + 'limUpp': 'LIMUPP', M + 'bar': 'BAR',
    M + 'acc': 'ACC', M + 'groupChr': 'GROUP', M + 'eqArr': 'EQARR',
}

# The LaTeX side of the same census. `\left(`-style delimiters are counted as
# DELIM only when they open a group, which is what the OMML `m:d` marks.
TEX_CONSTRUCTS = [
    (re.compile(r'\\frac\b'), 'FRAC'),
    (re.compile(r'\\sqrt\b'), 'RAD'),
    (re.compile(r'\\left\s*[\(\[\{\|.]|\\left\\'), 'DELIM'),
    (re.compile(r'\\sum\b|\\int\b|\\prod\b|\\bigcup\b|\\bigcap\b'), 'NARY'),
    (re.compile(r'\\overline\b|\\bar\b'), 'BAR'),
    (re.compile(r'\\begin\{matrix\}|\\begin\{pmatrix\}|\\begin\{bmatrix\}'), 'MATRIX'),
]

# Unicode mathematics as it appears in OMML, against the command pandoc emits.
# Built from the symbols this paper actually uses; anything absent is reported.
SYMBOLS = {
    'α': 'alpha', 'β': 'beta', 'γ': 'gamma', 'δ': 'delta', 'ε': 'varepsilon',
    'ϵ': 'epsilon', 'ζ': 'zeta', 'η': 'eta', 'θ': 'theta', 'ι': 'iota',
    'κ': 'kappa', 'λ': 'lambda', 'μ': 'mu', 'ν': 'nu', 'ξ': 'xi',
    'π': 'pi', 'ρ': 'rho', 'σ': 'sigma', 'τ': 'tau', 'υ': 'upsilon',
    'φ': 'varphi', 'ϕ': 'phi', 'χ': 'chi', 'ψ': 'psi', 'ω': 'omega',
    'Γ': 'Gamma', 'Δ': 'Delta', 'Θ': 'Theta', 'Λ': 'Lambda', 'Ξ': 'Xi',
    'Π': 'Pi', 'Σ': 'Sigma', 'Φ': 'Phi', 'Ψ': 'Psi', 'Ω': 'Omega',
    '≤': 'leq', '≥': 'geq', '≠': 'neq', '≈': 'approx', '≡': 'equiv',
    '∼': 'sim', '≪': 'll', '≫': 'gg', '→': 'rightarrow', '↦': 'mapsto',
    '⟶': 'longrightarrow', '⇒': 'Rightarrow', '⇔': 'Leftrightarrow',
    '←': 'leftarrow', '↪': 'hookrightarrow', '∈': 'in', '∉': 'notin',
    '⊂': 'subset', '⊆': 'subseteq', '⊃': 'supset', '⊇': 'supseteq',
    '∪': 'cup', '∩': 'cap', '∅': 'emptyset', '∀': 'forall', '∃': 'exists',
    '∞': 'infty', '∂': 'partial', '∇': 'nabla', '∑': 'sum', '∏': 'prod',
    '∫': 'int', '√': 'sqrt', '±': 'pm', '∓': 'mp', '×': 'times',
    '⋅': 'cdot', '·': 'cdot', '÷': 'div', '∘': 'circ', '⊛': 'circledast',
    '⊕': 'oplus', '⊗': 'otimes', '∥': 'parallel', '‖': 'parallel',
    '⌈': 'lceil', '⌉': 'rceil', '⌊': 'lfloor', '⌋': 'rfloor',
    '…': 'ldots', '⋯': 'cdots', '⋮': 'vdots', '⋱': 'ddots',
    '∧': 'wedge', '∨': 'vee', '¬': 'neg', '⊤': 'top', '⊥': 'bot',
    'ℝ': 'mathbb{R}', 'ℕ': 'mathbb{N}', 'ℤ': 'mathbb{Z}', 'ℚ': 'mathbb{Q}',
    'ℂ': 'mathbb{C}', '−': '-', '–': '-', '—': '-', '′': 'prime',
    '□': 'square', '▫': 'square', '∎': 'square', '∆': 'Delta',
    '⋃': 'bigcup', '⋂': 'bigcap', '⟨': 'langle', '⟩': 'rangle',
    '⟪': 'llangle', '⟫': 'rrangle', '∣': 'mid', '≻': 'succ', '≺': 'prec',
    '⪰': 'succeq', '⪯': 'preceq', '⟺': 'Longleftrightarrow',
    '⟹': 'Longrightarrow', '≜': 'triangleq', '≔': 'coloneqq', '∖': 'setminus',
}

# Equations whose two sides differ in notation rather than in content, read
# once by eye and recorded here with the reason. The pattern is the curated
# list of deliberate abstractions in `depgraph.py`: an exception that is on
# record is a decision, and an exception that is merely tolerated is a check
# nobody reads. A label here is reported separately and does not fail the run;
# removing an entry is how it goes back under comparison.
INSPECTED = {
    '25': 'the document puts the union\'s limits on the operator and the '
          'converter writes them as \\underset over \\bigcup^\\infty, which sets '
          'identically and differs only in how the two limits are attached. '
          'Read: I_infty = union over n >= 0 of I_n.',
    '42': 'the document writes each arrow with a word above it, and the '
          'converter writes the same thing as \\overset with its arguments in '
          'the opposite order. Read: O improves C enables M directs O.',
    '54': 'the document writes the binomial coefficient as a no-bar fraction '
          'inside delimiters, which is how Word represents it; the converter '
          'writes \\binom, which is the same object and better LaTeX. Read: '
          'd_{n+1} = d_n + binom(d_n, 2) = d_n(d_n+1)/2.',
}

# Spacing and font commands carry no content and are removed before comparison.
TEX_NOISE = re.compile(
    r'\\(?:left|right|big|Big|bigg|Bigg|displaystyle|textstyle|scriptstyle|'
    r'limits|nolimits|mathrm|mathit|mathbf|mathsf|text|textit|textbf|'
    r'operatorname|ensuremath|,|;|:|!|quad|qquad|thinspace|medspace|negthinspace)\b')


OPERATOR_WORDS = ('arcsin', 'arccos', 'arctan', 'sinh', 'cosh', 'tanh',
                  'lim', 'log', 'ln', 'exp', 'sin', 'cos', 'tan', 'max',
                  'min', 'sup', 'inf', 'det', 'arg', 'dim', 'gcd', 'mod')


def split_operators(atoms):
    """An operator name written as one command and the same name typed as
    italic letters are the same content. The document does both -- `ln` is an
    operator in some equations and three letters in others -- and the converter
    reproduces whichever it finds. Splitting both sides into letters makes the
    comparison about what is written rather than how it was typed."""
    out = []
    for a in atoms:
        if a in OPERATOR_WORDS:
            out.extend(list(a))
        else:
            out.append(a)
    return out


def atoms_from_tex(src):
    """Content atoms of a LaTeX formula, in order.

    Commands become their own name, so `\\alpha` and the character alpha reduce
    to the same atom; braces, spacing and font selection carry no content and
    are dropped."""
    s = src
    # `\left.` and `\right.` are null delimiters; removing only the command
    # leaves a full stop that is not in the document.
    # a promoted equation carries its number as a tag and its own label;
    # neither is content
    s = re.sub(r'\\(?:label|tag)\s*\{[^{}]*\}', ' ', s)
    s = re.sub(r'\\left\s*\.|\\right\s*\.', ' ', s)
    # brackets and braces the converter writes as commands
    for cmd, ch in (('lbrack', '['), ('rbrack', ']'), ('lbrace', '{'),
                    ('rbrace', '}'), ('vert', '|'), ('Vert', '|')):
        s = re.sub(r'\\%s\b' % cmd, ch, s)
    s = s.replace('\\{', ' \\lbraceliteral ')
    s = s.replace('\\}', ' \\rbraceliteral ')
    s = re.sub(r'\\begin\{[a-z*]+\}|\\end\{[a-z*]+\}', ' ', s)
    s = TEX_NOISE.sub(' ', s)
    s = re.sub(r'\\\\|\\ |\\&|~', ' ', s)
    out = []
    for m in re.finditer(r'\\([A-Za-z]+)|([A-Za-z])|(\d+(?:\.\d+)?)|([^\s{}\\])', s):
        cmd, letter, number, other = m.groups()
        if cmd:
            out.append(cmd)
        elif letter:
            out.append(letter)
        elif number:
            out.append(number)
        elif other and other not in '$':
            out.append(other)
    mapped = []
    for a in out:
        if len(a) == 1 and a in SYMBOLS:
            a = SYMBOLS[a]
        mapped.append('|' if a == 'parallel' else a)
    return split_operators(mapped)


def atoms_from_omml(node, unmapped):
    """Content atoms of an OMML formula, in order, in the LaTeX alphabet.

    OMML keeps structure in the tree where LaTeX keeps it in characters: a
    subscript is a child element, not an underscore, and the parentheses of a
    delimiter live in attributes rather than in any text node. A comparison
    that read only the text nodes would therefore disagree with the conversion
    on every equation while nothing was wrong, which is what a first version of
    this file did. The tree is walked instead, and each construct emits the
    characters the conversion emits for it."""

    OPS = ()

    def text_atoms(s):
        out = []
        # an operator name is one token on the LaTeX side, not a product of
        # letters; take the longest first so `arcsin` is not read as `sin`
        i = 0
        while i < len(s):
            for op in OPS:
                if s.startswith(op, i):
                    out.append(op)
                    i += len(op)
                    break
            else:
                ch = s[i]
                i += 1
                if ch.isspace():
                    continue
                if ch in SYMBOLS:
                    v = SYMBOLS[ch]
                    out.append('|' if v == 'parallel' else v)
                elif ch == '{':
                    out.append('lbraceliteral')
                elif ch == '}':
                    out.append('rbraceliteral')
                elif ch.isalnum() or ch in '+-*/=<>()[]|,.!:;\'^_':
                    out.append(ch)
                else:
                    unmapped.add(ch)
                    out.append('?' + ch)
        return out

    def _unused_text_atoms(s):
        out = []
        for ch in s:
            if ch.isspace():
                continue
            if ch in SYMBOLS:
                v = SYMBOLS[ch]
                out.append(v if not v.isalpha() or v == '-' else v)
            elif ch.isalnum() or ch in '+-*/=<>()[]{}|,.!:;\'^_':
                out.append(ch)
            else:
                unmapped.add(ch)
                out.append('?' + ch)
        return out

    def child(e, tag):
        return e.find(M + tag)

    def walk(e):
        out = []
        tag = e.tag
        if tag == M + 't':
            a = text_atoms(e.text or '')
            joined, i = [], 0
            while i < len(a):
                if a[i].isdigit():
                    j = i
                    while j < len(a) and a[j].isdigit():
                        j += 1
                    joined.append(''.join(a[i:j]))
                    i = j
                else:
                    joined.append(a[i])
                    i += 1
            return joined
        if tag == M + 'f':
            out.append('frac')
            for t in ('num', 'den'):
                c = child(e, t)
                if c is not None:
                    out.extend(walk_children(c))
            return out
        if tag in (M + 'sSup', M + 'sSub', M + 'sSubSup'):
            base = child(e, 'e')
            if base is not None:
                out.extend(walk_children(base))
            for t, mark in (('sub', '_'), ('sup', '^')):
                c = child(e, t)
                if c is not None:
                    out.append(mark)
                    out.extend(walk_children(c))
            return out
        if tag == M + 'rad':
            out.append('sqrt')
            for t in ('deg', 'e'):
                c = child(e, t)
                if c is not None:
                    out.extend(walk_children(c))
            return out
        if tag == M + 'nary':
            pr = child(e, 'naryPr')
            chr_el = pr.find(M + 'chr') if pr is not None else None
            ch = chr_el.get(M + 'val') if chr_el is not None else '∑'
            out.extend(text_atoms(ch))
            for t, mark in (('sub', '_'), ('sup', '^')):
                c = child(e, t)
                if c is not None and list(c.iter(M + 't')):
                    out.append(mark)
                    out.extend(walk_children(c))
            c = child(e, 'e')
            if c is not None:
                out.extend(walk_children(c))
            return out
        if tag == M + 'd':
            pr = child(e, 'dPr')
            beg, end, sep = '(', ')', '|'
            if pr is not None:
                for name, default in (('begChr', beg), ('endChr', end),
                                      ('sepChr', sep)):
                    el = pr.find(M + name)
                    if el is not None:
                        v = el.get(M + 'val')
                        if name == 'begChr':
                            beg = v if v is not None else ''
                        elif name == 'endChr':
                            end = v if v is not None else ''
                        else:
                            sep = v if v is not None else ''
            out.extend(text_atoms(beg))
            kids = [k for k in e if k.tag == M + 'e']
            for i, k in enumerate(kids):
                if i:
                    out.extend(text_atoms(sep))
                out.extend(walk_children(k))
            out.extend(text_atoms(end))
            return out
        if tag == M + 'func':
            for t in ('fName', 'e'):
                c = child(e, t)
                if c is not None:
                    out.extend(walk_children(c))
            return out
        if tag in (M + 'limLow', M + 'limUpp'):
            base = child(e, 'e')
            lim = child(e, 'lim')
            if base is not None:
                out.extend(walk_children(base))
            if lim is not None:
                out.append('_' if tag == M + 'limLow' else '^')
                out.extend(walk_children(lim))
            return out
        if tag == M + 'bar':
            out.append('overline')
            c = child(e, 'e')
            return out + (walk_children(c) if c is not None else [])
        if tag in (M + 'acc', M + 'groupChr', M + 'box',
                   M + 'borderBox', M + 'phant'):
            c = child(e, 'e')
            return walk_children(c) if c is not None else []
        if tag == M + 'm':
            for row in e.findall(M + 'mr'):
                for cell in row.findall(M + 'e'):
                    out.extend(walk_children(cell))
            return out
        return walk_children(e)

    def walk_children(e):
        out = []
        for k in e:
            if k.tag in (M + 'rPr', M + 'ctrlPr', M + 'fPr', M + 'sSupPr',
                         M + 'sSubPr', M + 'sSubSupPr', M + 'radPr',
                         M + 'naryPr', M + 'dPr', M + 'funcPr', M + 'mPr',
                         M + 'barPr', M + 'accPr', M + 'limLowPr',
                         M + 'limUppPr', M + 'groupChrPr', M + 'argPr'):
                continue
            out.extend(walk(k))
        return out

    return split_operators(walk_children(node))


def fractions_omml(node, unmapped):
    """Each bar fraction of an OMML formula, in document order, as the sorted
    atoms of its numerator and of its denominator."""
    out = []
    for f in node.iter(M + 'f'):
        pr = f.find(M + 'fPr')
        kind = pr.find(M + 'type') if pr is not None else None
        if kind is not None and kind.get(M + 'val') == 'noBar':
            continue
        parts = []
        for t in ('num', 'den'):
            c = f.find(M + t)
            parts.append(sorted(atoms_from_omml(c, unmapped)) if c is not None else [])
        out.append(tuple(parts))
    return out


def fractions_tex(src):
    """Each fraction of a LaTeX formula, in order, as the sorted atoms of its
    numerator and of its denominator."""
    def group(s, j):
        depth, k = 0, j
        while k < len(s):
            depth += {'{': 1, '}': -1}.get(s[k], 0)
            k += 1
            if depth == 0:
                return s[j + 1:k - 1], k
        raise SystemExit('unbalanced braces in a fraction')
    out = []
    for m in re.finditer(r'\\[dt]?frac\s*(?=\{)', src):
        num, j = group(src, m.end())
        while src[j].isspace():
            j += 1
        den, _ = group(src, j)
        out.append((sorted(atoms_from_tex(num)), sorted(atoms_from_tex(den))))
    return out


def census_omml(node):
    c = {}
    for e in node.iter():
        name = CONSTRUCTS.get(e.tag)
        if not name:
            continue
        if name == 'SUBSUP':
            c['SUB'] = c.get('SUB', 0) + 1
            c['SUP'] = c.get('SUP', 0) + 1
            continue
        if name == 'NARY':
            for t, mark in (('sub', 'SUB'), ('sup', 'SUP')):
                k = e.find(M + t)
                if k is not None and list(k.iter(M + 't')):
                    c[mark] = c.get(mark, 0) + 1
        c[name] = c.get(name, 0) + 1
    return c


def census_tex(src):
    s = re.sub(r'\\left\s*\.|\\right\s*\.', ' ', src)
    c = {}
    for pat, name in TEX_CONSTRUCTS:
        n = len(pat.findall(s))
        if n:
            c[name] = c.get(name, 0) + n
    for ch, name in (('_', 'SUB'), ('^', 'SUP')):
        n = s.count(ch)
        if n:
            c[name] = c.get(name, 0) + n
    return c


def docx_equations(path):
    """Numbered display equations of the paper, by label.

    A row of the Appendix A notation table ends in a cross reference of the same
    shape as a label. Such a row is not a display equation, and counting it as
    one is how the equation census came to say ninety-two when it is
    eighty-eight. Rows inside a table are excluded here."""
    with zipfile.ZipFile(path) as z:
        root = ET.fromstring(z.read('word/document.xml'))
    in_table = set()
    for tbl in root.iter(W + 'tbl'):
        for p in tbl.iter(W + 'p'):
            in_table.add(id(p))
    found = {}
    order = []
    for p in root.iter(W + 'p'):
        if id(p) in in_table:
            continue
        text = ''.join(t.text or '' for t in p.iter()
                       if t.tag in (W + 't', M + 't'))
        m = LABEL.search(text.strip())
        if not m:
            continue
        maths = list(p.iter(M + 'oMath'))
        if not maths:
            continue
        found.setdefault(m.group(1), []).append(maths)
        order.append(m.group(1))
    return found, order


def tex_equations(path):
    """Numbered display equations of the conversion, by label.

    Recognises both the promoted form, an `equation` environment carrying a
    label, and the form pandoc emits before promotion: an inline formula alone
    on its line followed by the parenthesised number."""
    src = open(path, encoding='utf-8').read()
    found = {}
    for m in re.finditer(r'\\begin\{equation\}\s*\\label\{eq:([^}]+)\}(.*?)'
                         r'\\end\{equation\}', src, re.S):
        found.setdefault(m.group(1), []).append(m.group(2))
    for line in src.split('\n'):
        m = re.match(r'^\\\((.*)\\\)\s*\((\d{1,3}|[A-Z]\.\d{1,2}[a-z]?)\)\s*$',
                     line.strip())
        if m:
            found.setdefault(m.group(2), []).append(m.group(1))
    return found


def paper_of_record_files():
    """The paper of record and its committed conversion, named by version, so
    that a check run on every commit cannot be left pointing at an old body."""
    import os
    repo = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
    sys.path.insert(0, os.path.join(repo, 'tools'))
    from paper import paper_path, paper_version
    body = os.path.join(repo, 'latex', 'IST_body_%s.tex' % paper_version().replace('.', '_'))
    if not os.path.exists(body):
        raise SystemExit('%s does not exist; the conversion has not been run for %s'
                         % (body, paper_version()))
    return paper_path(), body


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('docx', nargs='?')
    ap.add_argument('tex', nargs='?')
    ap.add_argument('--verbose', action='store_true')
    args = ap.parse_args()
    if bool(args.docx) != bool(args.tex):
        raise SystemExit('give both paths, or neither for the paper of record')
    if not args.docx:
        args.docx, args.tex = paper_of_record_files()

    d, order = docx_equations(args.docx)
    t = tex_equations(args.tex)

    print('numbered display equations in the document : %d labels, %d instances'
          % (len(d), sum(len(v) for v in d.values())))
    print('numbered display equations in the LaTeX    : %d labels, %d instances'
          % (len(t), sum(len(v) for v in t.values())))
    print()

    failures = []
    reordered = []
    inspected = []
    unverified = []
    matched = 0

    for label in sorted(d, key=lambda k: (len(k), k)):
        if label not in t:
            failures.append((label, 'absent from the LaTeX'))
            continue
        if len(d[label]) != len(t[label]):
            failures.append((label, 'appears %d time(s) in the document and '
                                    '%d in the LaTeX'
                             % (len(d[label]), len(t[label]))))
            continue
        for k, (dm, tm) in enumerate(zip(d[label], t[label])):
            unmapped = set()
            a = []
            for om in dm:
                a.extend(atoms_from_omml(om, unmapped))
            b = atoms_from_tex(tm)
            if unmapped:
                unverified.append((label, ''.join(sorted(unmapped))))
                continue
            # A fraction inverted keeps every atom and only moves them, so the
            # order-insensitive comparison below would file it with harmless
            # reorderings. Equation (B.9) was exactly that error. Until v4.8 it
            # was; the numerator and denominator of every fraction are now
            # compared as parts.
            fa = []
            for om in dm:
                fa.extend(fractions_omml(om, unmapped))
            fb = fractions_tex(tm)
            if label not in INSPECTED and fa != fb:
                k = next(i for i in range(max(len(fa), len(fb)))
                         if fa[i:i + 1] != fb[i:i + 1])
                if len(fa) != len(fb):
                    why = ('the document has %d fraction(s), the LaTeX %d'
                           % (len(fa), len(fb)))
                elif fa[k] == fb[k][::-1]:
                    why = 'fraction %d is inverted' % (k + 1)
                else:
                    why = 'fraction %d has different parts' % (k + 1)
                failures.append((label, why))
                continue
            if a != b:
                if label in INSPECTED:
                    inspected.append((label, INSPECTED[label]))
                elif sorted(a) == sorted(b):
                    reordered.append((label, len(a)))
                else:
                    first = next((i for i in range(max(len(a), len(b)))
                                  if a[i:i + 1] != b[i:i + 1]), 0)
                    failures.append((label,
                                     'atoms differ at position %d: document '
                                     '%r, LaTeX %r'
                                     % (first, a[first:first + 4],
                                        b[first:first + 4])))
            else:
                matched += 1
                if args.verbose:
                    print('  ok  (%s)  %d atoms' % (label, len(a)))

    for label in sorted(set(t) - set(d), key=lambda k: (len(k), k)):
        failures.append((label, 'present in the LaTeX and not in the document'))

    print('agreed      : %d' % matched)
    print('same content, different order : %d' % len(reordered))
    print('inspected by eye, on record   : %d' % len(inspected))
    print('unverified  : %d' % len(unverified))
    print('disagreed   : %d' % len(failures))

    if unverified:
        print('\nUNVERIFIED -- a symbol in the document has no entry in the '
              'table, so these\nequations were not compared. Add the symbol '
              'and run again; do not read a\nmissing comparison as a match.')
        for label, chars in unverified:
            print('   (%-5s) %s' % (label, ' '.join(
                '%s U+%04X %s' % (c, ord(c), unicodedata.name(c, '?'))
                for c in chars)))

    if inspected:
        print('\nNOTATION DIFFERS, CONTENT READ BY EYE AND RECORDED')
        for label, why in inspected:
            print('   (%-5s) %s' % (label, why))

    if reordered:
        print('\nSAME CONTENT, DIFFERENT ORDER -- the converter writes some '
              'constructs in a\ndifferent order than the document stores them '
              '(a bar or a limit above a symbol,\nfor instance). Nothing is '
              'added or lost. Read these once by eye; they are not\ncounted '
              'as agreeing.')
        for label, n in reordered:
            print('   (%-5s) %d atoms' % (label, n))

    if failures:
        print('\nDISAGREED')
        for label, why in failures:
            print('   (%-5s) %s' % (label, why))

    return 1 if (failures or unverified or reordered) else 0


if __name__ == '__main__':
    sys.exit(main())
