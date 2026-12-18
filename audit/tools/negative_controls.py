#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
negative_controls.py
Break each property on purpose and confirm the check that guards it fails.

A check that has only ever passed has been shown to run, not to work. This
suite shows the second thing, one property at a time: make the smallest edit
that falsifies what a check asserts, run that check, require a non-zero exit,
restore the file, verify the restoration by hash.

Three rules, each learned from getting this wrong:

**The mutation must falsify the property, not perturb a parameter.** A first
version changed the drive used in the arithmetic checks from one hundredth to
one fiftieth. Every identity still held, because identities hold at every
parameter, and the control reported the check as broken when it was the control
that was.

**The mutation must edit existing code, not append new code.** A first version
appended a theorem carrying an incomplete proof, and appended it after the
file's `end` — so it carried no namespace prefix and a check filtering on the
prefix could not see it. Editing an existing declaration cannot land outside
the code it is meant to break. That miss was itself a finding, and the check
now filters by the module a declaration came from.

**A check with no control is unverified, not passing.** The report says so and
the exit status reflects it.

Usage:
    python3 audit/tools/negative_controls.py [--repo PATH] [--only NAME]
                                             [--list] [--coverage]
"""

import argparse
import hashlib
import io
import os
import re
import subprocess
import sys
import time
import zipfile

CONTROLS = []

# Every check in the repository. A check no control exercises is listed as
# unverified in the report.
CHECKS = {
    'sorry': 'the environment check for incomplete proofs, under lake test',
    'unsafe': 'the environment check for unsafe declarations, under lake test',
    'axioms': 'AxiomReport.lean, the pinned axiom footprints',
    'signatures': 'SignatureReport.lean, the pinned signatures',
    'names': 'checkdecls.py, that every name in the paper resolves',
    'reader': 'checkdecls.py, the floor that fails when the paper cannot be read',
    'grounding': 'depgraph.py, that every cited result reaches the axioms',
    'arithmetic': 'audit_arithmetic.py, the recomputed equations',
    'window': 'window.py, the tables of Section 10.3',
    'gauge': 'verify_cmo_gauge.py, the gauge properties',
    'lint': 'lake lint, the standard linter suite',
    'paperversion': 'paper.py, that filename, running head and tag agree',
    'buildfloor': 'check_build.py, the floor on the compilation-unit count',
    'imports': 'check_build.py, that the root module imports every module',
    'tracking': 'check_build.py, that every local import is one Lake rebuilds',
    'references': 'checkrefs.py, bibliography and cross-references',
    'attribution': 'checkrefs.py, that the authors a citation names are the '
                   'authors of its entry',
    'figures': 'make_figures.py, the constants the figures rest on',
    'axiomset': 'the environment check that the declared axioms are exactly '
                'the allowed list, under lake test',
    'numbering': 'checkrefs.py, that no number names two statements or two '
                 'displayed equations',
    'figurecounts': 'depgraph.py, that Figure 6 prints the counts the audit '
                    'computes',
    'coverage': 'equation_coverage.py, one row per displayed equation, its '
                'evidence, and every equation the Lean sources cite listed',
    'leanrefs': 'checkrefs.py, the references the Lean sources make to the '
                'paper',
    'pins': 'checkdecls.py, that every Table H.1 result has its footprint '
            'and its signature pinned',
    'docagree': 'checkdecls.py, that a docstring names the statement Table '
                'H.1 lists it against',
    'closure': 'the environment check that every axiom reachable from the '
               'development is standard or allowed, under lake test',
    'replay': 'replay_kernel.py, every module replayed through the kernel',
    'scan': 'scan_source.py, every escape hatch recorded in audit/ESCAPES.md',
    'freeze': 'StatementFreeze.lean, each theorem proves its frozen statement, '
              'under lake test',
    'vocabulary': 'StatementFreeze.lean, frozen statements use only the '
                  'modules that state the axioms',
    'freezeprint': 'StatementFreeze.lean, the printed frozen statements are pinned',
    'junk': 'check_rigour.py, every partial operation in a principal statement '
            'guarded',
    'necessity': 'check_rigour.py, every hypothesis of a principal result has a '
                 'status the proof term agrees with',
    'definitions': 'check_rigour.py, every definition in a principal statement '
                   'characterised',
    'faithful': 'check_rigour.py, a necessity counterexample refutes the principal '
                'result with that hypothesis removed and every other one kept',
    'attempts': 'check_reasoning.py, every refuted attempt names a negation',
    'dead': 'check_reasoning.py, every declaration serves a cited result, a '
            'refutation or a recorded attempt',
    'proofs': 'proof_coverage.py, every proof of the paper has a stepwise record '
              'about its current text',
    'texequations': 'tex_equations.py, every numbered equation of the LaTeX '
                    'conversion agrees with the paper atom for atom',
    'texbibliography': 'tex_bibliography.py, every reference of the LaTeX '
                       'conversion is the paper\'s, and every citation points where it did',
    'jairbib': 'tex_jair.py, every BibLaTeX entry agrees token by token with the '
               'paper\'s entry of the same number',
    'jairheadings': 'tex_jair.py, every heading number LaTeX produces in the JAIR '
                    'body is the number the paper prints',
    'jaircites': 'tex_jair.py, the names folded into an author-year citation are '
                 'the surnames of its entry',
    'jairfresh': 'tex_jair.py, the committed JAIR body and abstract are what the '
                 'conversion produces',
}

# The principal results whose statements the rigour check reads: the numbered
# theorems and propositions of the paper that Table H.1 lists.
PRINCIPAL = ('IST.Driven.exists_fixed_point_Icc IST.Driven.no_fixed_point_of_drive_large '
             'IST.thm1_undriven_phase_transition IST.Driven.sustained_lt_maximiser '
             'IST.Explosion.orbitNorm_tendsto_atTop IST.Explosion.exceeds_any_multiple '
             'IST.Explosion.ratio_tendsto_atTop IST.Explosion.outruns_every_geometric '
             'IST.thm3_finite_alignment_window IST.thm4_dimensional_impossibility '
             'IST.prop_6_1 IST.Divergence.prop_B0 IST.prop_B0b IST.prop_D1')
RIGOUR = ('python3 tools/check_rigour.py --project formal --root IST '
          '--table audit/RIGOUR.md --project-root IST --principal ' + PRINCIPAL)
REASONING = ('python3 tools/check_reasoning.py --project formal --root IST '
             '--attempts audit/ATTEMPTS.md --project-root IST --name-prefix IST '
             '--cites formal/README.md audit/EQUATION_AUDIT.md audit/RIGOUR.md '
             'audit/ATTEMPTS.md formal/AxiomReport.lean formal/SignatureReport.lean '
             'formal/ISTTest/StatementFreeze.lean --floor 300')
REPLAY_ALL = 'python3 tools/replay_kernel.py --project formal --root IST --floor 40'
SCAN = ('python3 tools/scan_source.py --project formal --table audit/ESCAPES.md '
        '--floor 40')
# The module the soundness controls append to: a leaf that only the root
# module imports, so a rebuild after the edit is one file and the root.
HOST = os.path.join('formal', 'IST', 'IndependenceII4.lean')
# The kernel-replay control replays the module it edits, not all forty-eight:
# the property is the same, and the full replay takes eight minutes.
REPLAY_HOST = ('python3 tools/replay_kernel.py --project formal '
               '--root IST.IndependenceII4 --floor 1')

# Checks that read compiled artifacts and do not build: a control that edits
# Lean must build before the check runs, or the check reads the old tree.
READS_COMPILED = {'signatures', 'axioms', 'lint', 'replay', 'dead'}


def control(name, check, target, description, expect):
    """`expect` is a pattern the failure output must contain.

    A non-zero exit is not enough. Two controls in this suite once reported a
    catch because a compiled module was missing after the mutation, and one
    because the check it targets already fails on an unmodified tree. In both
    cases the check would have reported the same thing whatever the pinning
    did. The pattern names what the failure must say."""
    def wrap(fn):
        CONTROLS.append({'name': name, 'check': check, 'target': target,
                         'description': description, 'expect': expect,
                         'edit': fn})
        return fn
    return wrap


def baseline_ok(target, cwd):
    """Does the check pass before anything is broken?

    A control against a check that already fails proves nothing: it would
    report a catch either way."""
    code, _ = run(target, cwd)
    return code == 0


def sha(path):
    return hashlib.sha256(open(path, 'rb').read()).hexdigest()


def read(path):
    return open(path, encoding='utf-8').read()


def sub_once(text, pattern, replacement, flags=re.M):
    """Replace one match, or return None so the control reports itself as
    inapplicable rather than quietly doing nothing."""
    m = re.search(pattern, text, flags)
    if not m:
        return None
    return text[:m.start()] + m.expand(replacement) + text[m.end():]


def lean_files_by_cost(repo):
    """The development's files, cheapest to rebuild first.

    Editing a module that everything imports forces a rebuild of everything
    downstream, and that chain is serial: no amount of parallelism helps. A
    leaf module rebuilds itself and the root, which is seconds rather than
    minutes. Cost is approximated by how many other files import the module,
    which is what actually determines the size of the rebuild."""
    root = os.path.join(repo, 'formal', 'IST')
    files = []
    for dirpath, _, names in os.walk(root):
        for n in sorted(names):
            if n.endswith('.lean'):
                files.append(os.path.join(dirpath, n))

    def module_of(path):
        rel = os.path.relpath(path, os.path.dirname(root))
        return rel[:-5].replace(os.sep, '.')

    corpus = '\n'.join(read(f) for f in files)
    def importers(path):
        return len(re.findall(r'^import %s\s*$' % re.escape(module_of(path)),
                              corpus, re.M))

    return sorted(files, key=importers)


def find_in_lean(repo, pattern, flags=re.M):
    """Find a match, preferring files that are cheap to rebuild.

    Returns (path, text, match) or (None, None, None)."""
    for p in lean_files_by_cost(repo):
        t = read(p)
        m = re.search(pattern, t, flags)
        if m:
            return p, t, m
    return None, None, None


# ==========================================================================
# The development
# ==========================================================================

@control('sorry-in-place', 'sorry', 'lake test',
         'replace an existing proof, the whole tactic block, with sorry',
         expect=r'''declarations containing sorry: ''')
def c_sorry(repo):
    """Until v4.75 this edit wrote `:= by sorry` on the header line and left
    the tactic block below it. Lean ends the block at `sorry` and reports the
    next tactic as an unexpected command, so the module did not compile, and the
    pattern then also accepted the compiler's own warning `declaration uses
    sorry`. The control counted a parse error as a catch: the environment check
    it was meant to test never ran. Found when the same check, on another
    development, read no proof at all and a control there was caught for the
    wrong reason. The whole block is now replaced, so the module compiles, and
    only the environment check's message counts."""
    p, old, m = find_in_lean(repo, r'^(theorem \w+[^\n]*):=\s*by\n')
    if not p:
        return None, None, None
    end = re.search(r'^\S', old[m.end():], re.M)
    stop = m.end() + end.start() if end else len(old)
    return p, old, old[:m.start()] + m.group(1) + ':= by\n  sorry\n\n' + old[stop:]


@control('axiom-footprint', 'axioms', 'lake env lean AxiomReport.lean',
         'alter a pinned footprint and confirm the guarded report objects',
         expect=r'''Docstring on .#guard_msgs. does not match''')
def c_axiom(repo):
    p = os.path.join(repo, 'formal', 'AxiomReport.lean')
    if not os.path.exists(p):
        return None, None, None
    old = read(p)
    # A footprint wrapped over several lines puts the axiom on its own line;
    # one that fits on a single line ends its list with it.
    new = sub_once(old, r'^( *)Quot\.sound(,?)\s*$', r'\1Quot.sound_nc\2')
    if not new:
        new = sub_once(old, r'(depends on axioms: \[[^\]\n]*)Quot\.sound\]',
                       r'\1Quot.sound_nc]')
    return (p, old, new) if new else (None, None, None)


@control('signature-change', 'signatures', 'lake env lean SignatureReport.lean',
         'add a binder to a pinned statement and confirm the report objects',
         expect=r'''Docstring on .#guard_msgs. does not match''')
def c_signature(repo):
    rp = os.path.join(repo, 'formal', 'SignatureReport.lean')
    if not os.path.exists(rp):
        return None, None, None
    names = re.findall(r'#check @(IST\.[A-Za-z0-9_.]+)', read(rp))
    for full in names:
        short = full.split('.')[-1]
        p, old, m = find_in_lean(repo, r'^theorem %s\b' % re.escape(short))
        if p:
            new = old[:m.end()] + ' (_nc : True)' + old[m.end():]
            return p, old, new
    return None, None, None


@control('unsafe-declaration', 'unsafe', 'lake test',
         'mark unsafe a definition nothing else uses and confirm the '
         'environment check reports it',
         expect=r'''unsafe declarations''')
def c_unsafe(repo):
    """Lean rejects a safe declaration that uses an unsafe one. The first
    version marked the first definition found, which other declarations use,
    so the build failed before the environment check ran; its pattern also
    accepted "invalid", and counted that compile error as a catch. A run of the
    same control from a stricter template reported it caught for the wrong
    reason. The definition must be one nothing else mentions."""
    files = lean_files_by_cost(repo)
    corpus = '\n'.join(read(f) for f in files)
    for p in files:
        old = read(p)
        for m in re.finditer(r'^(noncomputable )?def (\w+)', old, re.M):
            if len(re.findall(r'\b%s\b' % re.escape(m.group(2)), corpus)) == 1:
                # `unsafe` follows `noncomputable` in Lean's modifier order
                at = m.start() + len(m.group(1) or '')
                return p, old, old[:at] + 'unsafe ' + old[at:]
    return None, None, None


@control('unused-hypothesis', 'lint', 'lake lint',
         'give a theorem a hypothesis nothing uses and confirm the linter '
         'reports it',
         expect=r'''hUnusedNC''')
def c_lint(repo):
    """The theorem must be one nothing else applies, and one not already
    exempted.

    A first version took the first theorem in the cheapest file. That was
    `axioms_consistent`, which is applied twelve lines further down its own
    file; the added binder made the application ill-typed, the file failed to
    compile, and `lake lint` reported a missing object file. The control called
    that a catch for the wrong reason, which was itself wrong: nothing had been
    checked at all. A declaration already carrying `nolint unusedArguments`
    would fail the other way, reporting nothing while compiling cleanly."""
    corpus = ''
    for dirpath, dirnames, filenames in os.walk(os.path.join(repo, 'formal')):
        dirnames[:] = [d for d in dirnames if d != '.lake']
        for fn in sorted(filenames):
            if fn.endswith('.lean'):
                corpus += read(os.path.join(dirpath, fn)) + '\n'

    for p in lean_files_by_cost(repo):
        old = read(p)
        lines = old[:].split('\n')
        for m in re.finditer(r'^theorem (\w+)( \{[^\n]*\})? :', old, re.M):
            name = m.group(1)
            # applied or pinned anywhere else, so a new binder breaks the build
            if len(re.findall(r'\b%s\b' % re.escape(name), corpus)) != 1:
                continue
            # already exempted, so the linter would stay silent and the control
            # would report a miss that says nothing about the linter
            i = old[:m.start()].count('\n')
            j = i - 1
            while j >= 0 and not lines[j].strip():
                j -= 1
            if j >= 0 and 'nolint' in lines[j]:
                continue
            return p, old, old[:m.end() - 1] + ' (hUnusedNC : 0 < 1) :' + old[m.end():]
    return None, None, None


# ==========================================================================
# The correspondence
# ==========================================================================

@control('renamed-declaration', 'names', 'python3 tools/checkdecls.py',
         'rename a declaration the paper cites and confirm it is reported as '
         'cited but absent',
         expect=r'''CITED BUT NOT FOUND''')
def c_rename(repo):
    """Since v4.75 the check reads the compiled environment, so the renamed
    declaration must compile and nothing may use it: the runner rebuilds
    before the check, and a rename that broke a downstream proof would make
    the control inapplicable rather than show anything. The result chosen is
    cited by the paper and used by no other declaration."""
    p = os.path.join(repo, 'formal', 'IST', 'DimensionalImpossibility.lean')
    if not os.path.exists(p):
        return None, None, None
    old = read(p)
    new = sub_once(old, r'^theorem dimension_ratio_tendsto_zero\b',
                   'theorem dimension_ratio_tendsto_zero_nc')
    return (p, old, new) if new else (None, None, None)


@control('unreadable-paper', 'reader', 'python3 tools/checkdecls.py',
         'make the paper unreadable and confirm the check fails rather than '
         'reporting success on an empty string',
         expect=r'''floor|could not read|too few|not a (zip|document)|BadZipFile''')
def c_reader(repo):
    """The historical failure this floor exists for: a path that no longer
    resolved, a handler that returned an empty string, and a check reporting
    every cited declaration as present while reading nothing."""
    d = os.path.join(repo, 'paper')
    if not os.path.isdir(d):
        return None, None, None
    cands = [f for f in sorted(os.listdir(d)) if f.endswith('.docx')]
    if not cands:
        return None, None, None
    p = os.path.join(d, cands[0])
    return p, open(p, 'rb').read(), b'not a document'


@control('paper-version-drift', 'paperversion', 'python3 tools/paper.py',
         'put a stale version in the running head and confirm the check '
         'reports the document disagreeing with its own filename',
         expect=r'''HEADER DISAGREES''')
def c_paperversion(repo):
    """The running head is the version a reader of a printed copy sees.

    This is not hypothetical: the arXiv export of v4.72 carried `v4.71` in its
    head, and the repository's own paper file was named `v4_71` for thirteen
    commits after its contents stopped being v4.71. Both went unnoticed because
    nothing compared the version to itself."""
    import glob as _glob
    found = sorted(_glob.glob(os.path.join(repo, 'paper',
                                           'intelligence_space_v4_*.docx')))
    if len(found) != 1:
        return None, None, None
    p = found[0]
    old = open(p, 'rb').read()
    with zipfile.ZipFile(io.BytesIO(old)) as z:
        names = z.namelist()
        heads = [n for n in names if re.fullmatch(r'word/header\d*\.xml', n)]
        if not heads:
            return None, None, None
        data = {n: z.read(n) for n in names}
    changed = False
    for n in heads:
        text = data[n].decode('utf-8')
        new_text = re.sub(r'v(\d+)\.(\d+)', 'v0.0', text, count=1)
        if new_text != text:
            data[n] = new_text.encode('utf-8')
            changed = True
    if not changed:
        return None, None, None
    buf = io.BytesIO()
    with zipfile.ZipFile(buf, 'w', zipfile.ZIP_DEFLATED) as z:
        for n in names:
            z.writestr(n, data[n])
    return p, old, buf.getvalue()


@control('broken-bridge', 'grounding',
         'python3 tools/depgraph.py /tmp/nc_edges.txt',
         'take the bridge out of the audit configuration and confirm the '
         'results reaching the axioms only through it are reported unconnected',
         expect=r'''REACH THE AXIOMS NEITHER DIRECTLY NOR''')
def c_bridge(repo):
    """The configuration is the set of scalar objects a bridge equation may
    identify with a quantity in the cone; emptying it removes every bridge.

    Two earlier versions of this control were wrong in ways worth recording.
    The first commented out a line naming one bridge declaration; the audit
    stopped naming declarations and started deriving them, the line went, and
    the control silently became inapplicable rather than failing --- it
    reported the grounding check as unverified for one run and would have gone
    on doing so. The second commented out the four entries of the set, which
    leaves `SCALAR_OBJECTS = {}`, a dict, and the audit then died of a
    TypeError: a non-zero exit that says nothing about grounding. Removing one
    entry is not enough either, and that is a fact about the development rather
    than about the control: the four objects ground the same fourteen results
    between them, so dropping `drivenOrbit` alone changes no count."""
    p = os.path.join(repo, 'tools', 'depgraph.py')
    if not os.path.exists(p):
        return None, None, None
    old = read(p)
    m = re.search(r'^SCALAR_OBJECTS = \{\n.*?^\}\n', old, re.M | re.S)
    if not m:
        return None, None, None
    return p, old, old[:m.start()] + 'SCALAR_OBJECTS = set()\n' + old[m.end():]


@control('lost-abstraction', 'grounding',
         'python3 tools/depgraph.py /tmp/nc_edges.txt',
         'drop an entry from the curated list of deliberate abstractions and '
         'confirm the audit reports it ungrounded',
         expect=r'''REACH THE AXIOMS NEITHER DIRECTLY NOR''')
def c_abstract(repo):
    p = os.path.join(repo, 'tools', 'depgraph.py')
    if not os.path.exists(p):
        return None, None, None
    old = read(p)
    # A dict entry spans the key line and the value beneath it. Commenting out
    # only the key leaves a dangling value and a SyntaxError, which the check
    # then reports instead of reporting an ungrounded result.
    m = re.search(r'^( *)"(IST\.[A-Za-z0-9_.]+)":\s*\n(\1 +.*\n)+', old, re.M)
    if not m:
        return None, None, None
    body = ''.join('#' + l + '\n' for l in m.group(0).rstrip('\n').split('\n'))
    return p, old, old[:m.start()] + body + old[m.end():]


@control('lost-imports', 'buildfloor', 'python3 tools/check_build.py',
         'strip the root module of its imports and confirm the build floor '
         'reports a build that compiles almost nothing',
         expect=r'''expected at least \d+''')
def c_buildfloor(repo):
    """The historical failure: a root module that lost its imports built
    successfully while compiling almost nothing, and reached main."""
    p = os.path.join(repo, 'formal', 'IST.lean')
    if not os.path.exists(p):
        return None, None, None
    old = read(p)
    new, n = re.subn(r'^import IST\.', '-- import IST.', old, flags=re.M)
    return (p, old, new) if n else (None, None, None)


@control('unimported-module', 'imports', 'python3 tools/check_build.py',
         'drop one import from the root module and confirm the import count '
         'reports a module the build no longer covers',
         expect=r'''imports \d+ of \d+ modules''')
def c_imports(repo):
    """One lost import leaves the job count far above the floor, so the floor
    cannot see it; only the count of imports against files can."""
    p = os.path.join(repo, 'formal', 'IST.lean')
    if not os.path.exists(p):
        return None, None, None
    old = read(p)
    lines = re.findall(r'^import IST\.[^\n]*\n', old, re.M)
    if not lines:
        return None, None, None
    last = lines[-1]
    i = old.rindex(last)
    return p, old, old[:i] + '-- ' + last + old[i + len(last):]


@control('untracked-root-import', 'tracking', 'python3 tools/check_build.py',
         'give the main library a glob that selects the submodules of IST but '
         'not IST itself, and confirm the import of IST by the test library is '
         'reported as untracked',
         expect=r'''ISTTest/[A-Za-z]+\.lean imports IST\s''')
def c_tracking(repo):
    """Found on another development, where `lake test` passed with a sorry in
    the source: the test library imported a root module its glob excluded."""
    p = os.path.join(repo, 'formal', 'lakefile.toml')
    if not os.path.exists(p):
        return None, None, None
    old = read(p)
    new = sub_once(old, r'^\[\[lean_lib\]\]\nname = "IST"\n',
                   '[[lean_lib]]\nname = "IST"\nglobs = ["IST.+"]\n')
    return (p, old, new) if new else (None, None, None)


@control('undeclared-axiom', 'axiomset', 'lake test',
         'rename a declared axiom so that the set of declared axioms no longer '
         'matches the allowed list, and confirm the environment check objects',
         expect=r'''declared axioms differ''')
def c_axiomset(repo):
    """Renaming leaves an axiom the list does not allow and removes one it
    names, which is what adding an axiom anywhere looks like to the check.
    The axiom chosen is one no declaration uses, so the tree still compiles.
    Until v4.75 the control renamed `matrix_invisibility`, which v4.76 removed."""
    p = os.path.join(repo, 'formal', 'IST', 'ConcreteModels', 'MatrixModel.lean')
    if not os.path.exists(p):
        return None, None, None
    old = read(p)
    new = sub_once(old, r'^axiom norm_trajectory\b', 'axiom norm_trajectory_nc')
    return (p, old, new) if new else (None, None, None)


def paper_with_document(repo, edit):
    """The single paper, with `edit` applied to the text of
    word/document.xml, as the triple a control returns. When there is not
    exactly one paper, or the edit changes nothing, the control cannot be
    applied and says so rather than passing."""
    import glob as _glob
    found = sorted(_glob.glob(os.path.join(repo, 'paper',
                                           'intelligence_space_v4_*.docx')))
    if len(found) != 1:
        return None, None, None
    p = found[0]
    old = open(p, 'rb').read()
    with zipfile.ZipFile(io.BytesIO(old)) as z:
        names = z.namelist()
        data = {n: z.read(n) for n in names}
    text = data['word/document.xml'].decode('utf-8')
    new_text = edit(text)
    if new_text == text:
        return None, None, None
    data['word/document.xml'] = new_text.encode('utf-8')
    buf = io.BytesIO()
    with zipfile.ZipFile(buf, 'w', zipfile.ZIP_DEFLATED) as z:
        for n in names:
            z.writestr(n, data[n])
    return p, old, buf.getvalue()


@control('dangling-citation', 'references', 'python3 tools/checkrefs.py',
         'renumber one citation in the paper past the end of the reference '
         'list and confirm the check reports it',
         expect=r'''CITED BUT NOT LISTED''')
def c_references(repo):
    return paper_with_document(
        repo, lambda text: re.sub(r'\[(\d{1,2})\]', '[99]', text, count=1))


@control('bare-author-year', 'references', 'python3 tools/checkrefs.py',
         'put back the parenthesised author and year that v4.76 carried beside '
         'citation [38] and confirm the check reports it',
         expect=r'''BARE AUTHOR-YEAR CITATIONS \(1\): \(Gisin 1990\)''')
def c_bare_author_year(repo):
    return paper_with_document(
        repo, lambda text: text.replace('supraluminal signalling [38]',
                                        'supraluminal signalling [38] (Gisin 1990)', 1))


@control('citation-wrong-author', 'attribution', 'python3 tools/checkrefs.py',
         'name the second author of [34] wrongly beside the citation and '
         'confirm the check reports the names against the entry',
         expect=r'''Romaguera, Schmidt \[34\]: the authors of \[34\] are Romaguera, Schellekens''')
def c_citation_wrong_author(repo):
    return paper_with_document(
        repo, lambda text: text.replace('Romaguera and Schellekens [34]',
                                        'Romaguera and Schmidt [34]', 1))


@control('et-al-without-entry', 'attribution', 'python3 tools/checkrefs.py',
         'describe the work of [25] under the name of its fourth author and '
         'without its bracket, the form in which v4.76 described an unlisted '
         'source, and confirm the check reports that no entry has that first '
         'author',
         expect=r'''Owen et al\. \(no bracket\): no entry with three or more authors has Owen''')
def c_et_al_without_entry(repo):
    return paper_with_document(
        repo, lambda text: text.replace('themselves. Ho et al. [25] estimate',
                                        'themselves. Owen et al. estimate', 1))


def latex_file_edit(repo, name, edit):
    """A file of latex/ named with the version of the paper of record, with
    `edit` applied, as the triple a control returns; no control when the file
    is missing or the edit changes nothing."""
    import glob as _glob
    found = sorted(_glob.glob(os.path.join(repo, 'paper', 'intelligence_space_v4_*.docx')))
    if len(found) != 1:
        return None, None, None
    v = re.search(r'intelligence_space_(v4_\w+)\.docx$', found[0]).group(1)
    p = os.path.join(repo, 'latex', name.replace('{v}', v))
    if not os.path.exists(p):
        return None, None, None
    old = read(p)
    new = edit(old)
    return (p, old, new) if new and new != old else (None, None, None)


def invert_first_fraction(text, label):
    """The equation `label` with the numerator and denominator of its first
    fraction exchanged, the error Equation (B.9) once carried."""
    m = re.search(r'\\begin\{equation\}\\label\{eq:%s\}.*?\\end\{equation\}' % re.escape(label),
                  text, re.S)
    if not m:
        return None
    eq = m.group(0)
    i = eq.find('\\frac{')
    if i < 0:
        return None

    def group(s, j):
        depth, k = 0, j
        while True:
            depth += {'{': 1, '}': -1}.get(s[k], 0)
            k += 1
            if depth == 0:
                return s[j + 1:k - 1], k
    num, j = group(eq, i + 5)
    den, k = group(eq, j)
    new_eq = eq[:i] + '\\frac{%s}{%s}' % (den, num) + eq[k:]
    return text[:m.start()] + new_eq + text[m.end():]


@control('tex-equation-inverted', 'texequations', 'python3 audit/tools/tex_equations.py',
         'exchange the numerator and denominator of the fraction in Equation (4) '
         'of the LaTeX conversion and confirm the comparison with the paper '
         'reports the equation',
         expect=r"""\(4\s*\)\s*fraction 1 is inverted""")
def c_tex_equation(repo):
    return latex_file_edit(repo, 'IST_body_{v}.tex', lambda t: invert_first_fraction(t, '4'))


@control('tex-bibitem-altered', 'texbibliography',
         'python3 audit/tools/tex_bibliography.py --check',
         'change the last page of entry [22] in the LaTeX conversion and confirm '
         'the comparison with the paper reports the entry',
         expect=r"""\[22\] differs at character""")
def c_tex_bibitem(repo):
    return latex_file_edit(repo, 'IST_body_{v}.tex',
                           lambda t: t.replace('53(3), 675--684, 1931', '53(3), 675--685, 1931', 1))


@control('jair-bib-entry-altered', 'jairbib', 'python3 audit/tools/tex_jair.py --check',
         'change the last page of entry [22] in the BibLaTeX file and confirm the '
         'token comparison with the paper reports it',
         expect=r"""\[22\] r22wilson1931: only in the paper \['684'\]; only in the bibliography \['685'\]""")
def c_jair_bib(repo):
    p = os.path.join(repo, 'latex', 'IST_references.bib')
    if not os.path.exists(p):
        return None, None, None
    old = read(p)
    new = old.replace('pages        = {675--684},', 'pages        = {675--685},', 1)
    return (p, old, new) if new != old else (None, None, None)


@control('jair-heading-renumbered', 'jairheadings', 'python3 audit/tools/tex_jair.py --check',
         'give Section 1.3 the number 1.5 in the LaTeX conversion and confirm the '
         'simulated counters report that LaTeX would number it 1.3',
         expect=r"""heading '1\.5\. How to read this paper': LaTeX would number it 1\.3""")
def c_jair_heading(repo):
    return latex_file_edit(repo, 'IST_body_{v}.tex',
                           lambda t: t.replace('{1.3. How to read this paper}',
                                               '{1.5. How to read this paper}', 1))


@control('jair-citet-wrong-names', 'jaircites', 'python3 audit/tools/tex_jair.py --check',
         'misspell the second author named beside citation [8] in the LaTeX '
         'conversion and confirm the author-year conversion refuses to fold it',
         expect=r"""\[8\]: the text names \['Legg', 'Hunter'\], the entry \['Legg', 'Hutter'\]""")
def c_jair_citet(repo):
    return latex_file_edit(repo, 'IST_body_{v}.tex',
                           lambda t: t.replace('Legg and Hutter \\cite{ref:8}',
                                               'Legg and Hunter \\cite{ref:8}', 1))


@control('jair-body-stale', 'jairfresh', 'python3 audit/tools/tex_jair.py --check',
         'edit one word of the committed JAIR body and confirm the check reports '
         'that it is not what the conversion produces',
         expect=r"""IST_jair_body_v4_\w+\.tex is not what the conversion produces""")
def c_jair_stale(repo):
    return latex_file_edit(repo, 'IST_jair_body_{v}.tex',
                           lambda t: t.replace('has a growing but still sparse literature',
                                               'has a growing but sparse literature', 1))


@control('duplicate-statement-number', 'numbering', 'python3 tools/checkrefs.py',
         'give the Gauge Trilemma the number of the proposition after it and '
         'confirm the check reports the number as naming two statements',
         expect=r'''STATEMENT NUMBERED TWICE \(1\): Proposition 8\.4''')
def c_statement_numbers(repo):
    return paper_with_document(
        repo, lambda text: re.sub(r'(<w:t[^>]*>)Proposition 8\.3 \(Gauge Trilemma\)',
                                  r'\1Proposition 8.4 (Gauge Trilemma)', text, count=1))


@control('duplicate-equation-number', 'numbering', 'python3 tools/checkrefs.py',
         'give the first displayed equation the number of the second and '
         'confirm the check reports the number as used twice',
         expect=r'''EQUATION NUMBERED TWICE \(1\): 2\b''')
def c_equation_numbers(repo):
    return paper_with_document(
        repo, lambda text: text.replace('<w:t>(1)</w:t>', '<w:t>(2)</w:t>', 1))


@control('figure-count-drift', 'figurecounts',
         'python3 tools/depgraph.py /tmp/nc_edges.txt',
         'add one to the direct count Figure 6 prints and confirm the audit '
         'reports the disagreement',
         expect=r'''FIGURE 6 COUNTS DISAGREE WITH THE AUDIT''')
def c_figure_counts(repo):
    p = os.path.join(repo, 'verification', 'make_figures.py')
    if not os.path.exists(p):
        return None, None, None
    old = read(p)
    m = re.search(r'FIGURE_6_COUNTS = \{"direct": (\d+),', old)
    if not m:
        return None, None, None
    new = old.replace(m.group(0), 'FIGURE_6_COUNTS = {"direct": %d,' % (int(m.group(1)) + 1), 1)
    return p, old, new


@control('missing-bridge-equation', 'grounding',
         'python3 tools/depgraph.py /tmp/nc_edges.txt',
         'rename a listed bridge equation in the audit configuration and confirm '
         'the audit names it as missing',
         expect=r'''BRIDGE EQUATION MISSING''')
def c_bridge_equation(repo):
    """A bridge equation that no longer resolves would otherwise ground nothing
    silently; the floor in the audit names it."""
    p = os.path.join(repo, 'tools', 'depgraph.py')
    if not os.path.exists(p):
        return None, None, None
    old = read(p)
    new = sub_once(old, r'"IST\.coneDrivenOrbit_norm_eq_drivenOrbit":',
                   '"IST.coneDrivenOrbit_norm_eq_drivenOrbit_nc":')
    return (p, old, new) if new else (None, None, None)


@control('wrong-model-constant', 'figures',
         'python3 verification/make_figures.py --outdir /tmp/nc_figures',
         'change the self-action exponent of the figures and confirm the '
         'constants they rest on no longer match the paper',
         expect=r'''no longer gives the constants''')
def c_figures(repo):
    p = os.path.join(repo, 'verification', 'make_figures.py')
    if not os.path.exists(p):
        return None, None, None
    old = read(p)
    new = sub_once(old, r'^ALPHA = 0\.5\b', 'ALPHA = 0.6')
    return (p, old, new) if new else (None, None, None)


# ==========================================================================
# The equation record, the Lean references, the pins
# ==========================================================================

def audit_record(repo, edit):
    """EQUATION_AUDIT.md with `edit` applied, as the triple a control
    returns, or no control when the edit changes nothing."""
    p = os.path.join(repo, 'audit', 'EQUATION_AUDIT.md')
    if not os.path.exists(p):
        return None, None, None
    old = read(p)
    new = edit(old)
    return (p, old, new) if new and new != old else (None, None, None)


def lean_file_edit(repo, rel, pattern, replacement):
    p = os.path.join(repo, 'formal', rel)
    if not os.path.exists(p):
        return None, None, None
    old = read(p)
    new = sub_once(old, pattern, replacement)
    return (p, old, new) if new else (None, None, None)


@control('coverage-missing-row', 'coverage',
         'python3 audit/tools/equation_coverage.py',
         'delete the row of a displayed equation from the record and confirm '
         'the equation is reported as having none',
         expect=r'''\(D\.2\) NO ROW''')
def c_coverage_row(repo):
    return audit_record(repo, lambda t: sub_once(t, r'^\| \(D\.2\) \|.*\n', ''))


@control('coverage-unresolved-declaration', 'coverage',
         'python3 audit/tools/equation_coverage.py',
         'put a declaration of the record in the wrong namespace and confirm it '
         'is reported as not resolving',
         expect=r'''DECLARATION DOES NOT RESOLVE: IST\.Divergence\.dimension_ratio_tendsto_zero''')
def c_coverage_resolve(repo):
    return audit_record(repo, lambda t: sub_once(
        t, r'`IST\.dimension_ratio_tendsto_zero`', '`IST.Divergence.dimension_ratio_tendsto_zero`'))


@control('coverage-numerical-label', 'coverage',
         'python3 audit/tools/equation_coverage.py',
         'name an arithmetic check that does not exist as the evidence of a '
         'numerical row and confirm it is reported',
         expect=r'''NUMERICAL CHECK '\(63\)' IS NOT REPORTED AS PASSED''')
def c_coverage_numerical(repo):
    return audit_record(repo, lambda t: sub_once(
        t, r'(\| \(62\) \|.*?audit_arithmetic\.py )`\(62\)`', r'\1`(63)`'))


@control('coverage-empty-display', 'coverage',
         'python3 audit/tools/equation_coverage.py',
         'replace the mathematics of a numbered display by an end-of-proof '
         'mark, as (F.1) was until v4.75, and confirm it is reported',
         expect=r'''\(E\.2\) NUMBERS NO EQUATION''')
def c_coverage_empty(repo):
    def edit(text):
        for para in re.findall(r'<w:p\b.*?</w:p>', text, re.S):
            if '<w:t>(E.2)</w:t>' in para and '<m:oMath' in para:
                emptied = re.sub(r'<m:oMath\b.*?</m:oMath>',
                                 '<m:oMath><m:r><m:t>\u25ab</m:t></m:r></m:oMath>',
                                 para, count=1, flags=re.S)
                return text.replace(para, emptied, 1)
        return text
    return paper_with_document(repo, edit)


@control('coverage-stale-docstring', 'coverage',
         'python3 audit/tools/equation_coverage.py',
         'give the docstring of Theorem 4 the equation number it carried in '
         'v4.7 and confirm the record reports the citation as unlisted',
         expect=r'''thm4_dimensional_impossibility CITES \(33\) IN ITS DOCSTRING''')
def c_coverage_docstring(repo):
    return lean_file_edit(repo, os.path.join('IST', 'DimensionalImpossibility.lean'),
                          r'(\*\*Paper reference\*\*: Section 8\.4, Theorem 4; )Eq \(38\)\.',
                          r'\1Eq (33).')


@control('lean-ref-missing-section', 'leanrefs', 'python3 tools/checkrefs.py',
         'cite in a Lean header the section the cascade had in v4.7 and '
         'confirm the reference is reported',
         expect=r'''Stage1\.lean:\d+\s+Section 5\.1 does not exist''')
def c_leanref_section(repo):
    return lean_file_edit(repo, os.path.join('IST', 'Cascade', 'Stage1.lean'),
                          r'Section 4\.3 \(Amplification Cascade\)',
                          'Section 5.1 (Amplification Cascade)')


@control('lean-ref-wrong-section', 'leanrefs', 'python3 tools/checkrefs.py',
         'place Theorem 3 in a section that exists but is not its own, and '
         'confirm the reference is reported',
         expect=r'''Theorem 3 is in Section 8\.3, cited as in Section 7\.1''')
def c_leanref_place(repo):
    return lean_file_edit(repo, 'IST/AlignmentWindow.lean',
                          r'\*\*Paper reference\*\*: Section 8\.3, Theorem 3\.',
                          '**Paper reference**: Section 7.1, Theorem 3.')


@control('names-wrong-namespace', 'names', 'python3 tools/checkdecls.py',
         'drop the namespace of a name the paper cites, which the suffix match '
         'of v4.74 accepted, and confirm it is reported as not found',
         expect=r'''CITED BUT NOT FOUND.*IST\.prop_B0\b''')
def c_names_namespace(repo):
    return paper_with_document(
        repo, lambda text: text.replace('IST.Divergence.prop_B0<', 'IST.prop_B0<', 1))


@control('signature-pin-missing', 'pins', 'python3 tools/checkdecls.py',
         'remove the signature pin of a result Table H.1 cites and confirm it '
         'is reported',
         expect=r'''WITHOUT A PINNED SIGNATURE.*IST\.dimension_ratio_tendsto_zero''')
def c_pins(repo):
    p = os.path.join(repo, 'formal', 'SignatureReport.lean')
    if not os.path.exists(p):
        return None, None, None
    old = read(p)
    new = sub_once(old, r'/--\ninfo: @IST\.dimension_ratio_tendsto_zero .*?-/\n#guard_msgs in\n'
                        r'#check @IST\.dimension_ratio_tendsto_zero\n', '', re.S)
    return (p, old, new) if new else (None, None, None)


@control('docstring-other-statement', 'docagree', 'python3 tools/checkdecls.py',
         'document Theorem 4 as Theorem 3, as the development did until v4.75, '
         'and confirm the disagreement with Table H.1 is reported',
         expect=r'''DOCSTRING AND TABLE H\.1 NAME DIFFERENT STATEMENTS.*thm4_dimensional_impossibility''')
def c_docagree(repo):
    p = os.path.join(repo, 'formal', 'IST', 'DimensionalImpossibility.lean')
    if not os.path.exists(p):
        return None, None, None
    old = read(p)
    new = sub_once(old, r'/-- \*\*Theorem 4\*\*: Dimensional impossibility',
                   '/-- **Theorem 3**: Dimensional impossibility')
    new = new and sub_once(new, r'Section 8\.4, Theorem 4; Eq \(38\)',
                           'Section 8.4, Theorem 3; Eq (38)')
    return (p, old, new) if new else (None, None, None)


@control('regime-in-instance-argument', 'signatures',
         'lake env lean SignatureReport.lean',
         'make Theorem 3 assume the unbounded regime through an instance '
         'argument, which the axiom footprint cannot see, and confirm the '
         'signature pin objects',
         expect=r'''Docstring on .#guard_msgs. does not match.*thm3_finite_alignment_window''')
def c_regime(repo):
    return lean_file_edit(repo, 'IST/AlignmentWindow.lean',
                          r'^theorem thm3_finite_alignment_window \{I : Type\*\} \[SelfActingCone I\]',
                          'theorem thm3_finite_alignment_window {I : Type*} [SelfActingCone I] [UnboundedRegime I]')


# ==========================================================================
# The numbers
# ==========================================================================

@control('wrong-closed-form', 'arithmetic',
         'python3 verification/audit_arithmetic.py',
         'falsify a closed form and confirm the recomputation objects',
         expect=r'''FAIL\s+\(30\)|check\(s\) failed''')
def c_arith(repo):
    """The property is that a closed form agrees with an iteration. Changing an
    exponent falsifies it. A first version changed the drive instead, which
    every identity survives at every value."""
    p = os.path.join(repo, 'verification', 'audit_arithmetic.py')
    if not os.path.exists(p):
        return None, None, None
    old = read(p)
    for pat, rep in [(r'\*\* \(-1 / al\)', '** (-2 / al)'),
                     (r'\(1 \+ alpha\) \*\* 8', '(1 + alpha) ** 9'),
                     (r'd0 \+ 1\) // 2', 'd0 + 2) // 2')]:
        new = sub_once(old, pat, rep)
        if new:
            return p, old, new
    return None, None, None


@control('slack-tolerance', 'arithmetic',
         'python3 verification/audit_arithmetic.py',
         'tighten a tolerance past what the method delivers, to show the '
         'tolerance is load-bearing rather than decorative',
         expect=r'''FAIL\s+\(30\)|check\(s\) failed''')
def c_tol(repo):
    p = os.path.join(repo, 'verification', 'audit_arithmetic.py')
    if not os.path.exists(p):
        return None, None, None
    old = read(p)
    new = sub_once(old, r'worst < 2e-5', 'worst < 1e-18')
    return (p, old, new) if new else (None, None, None)


@control('wrong-threshold', 'window', 'python3 verification/window.py',
         'change the comprehensibility threshold and confirm the tables no '
         'longer reproduce',
         expect=r'''row\(s\) no longer reproduce Section 10\.3''')
def c_window(repo):
    # The pattern once also accepted `Section 10.3` alone, which a passing run
    # prints ("All 5 rows reproduce Section 10.3."), so any failure counted.
    p = os.path.join(repo, 'verification', 'window.py')
    if not os.path.exists(p):
        return None, None, None
    old = read(p)
    new = sub_once(old, r'(THETA|theta)(\s*=\s*)0\.3\b', r'\1\g<2>0.35')
    return (p, old, new) if new else (None, None, None)


@control('gauge-homogeneity', 'gauge',
         'python3 verification/verify_cmo_gauge.py',
         'break positive homogeneity of the gauge and confirm the check '
         'reports it',
         expect=r'''check\(s\) FAILED''')
def c_gauge(repo):
    p = os.path.join(repo, 'verification', 'verify_cmo_gauge.py')
    if not os.path.exists(p):
        return None, None, None
    old = read(p)
    new = sub_once(old,
                   r'return np\.exp\(np\.sum\(g \* np\.log\(v\), axis=-1\)\)',
                   'return np.exp(np.sum(g * np.log(v), axis=-1)) + 0.01')
    return (p, old, new) if new else (None, None, None)


# ==========================================================================
# Soundness: what the kernel was asked to trust
# ==========================================================================

def append_to_host(repo, text):
    """Append declarations at the end of the host module, after its namespace.

    The first rule of this suite is to edit existing code, because an appended
    declaration once landed outside a namespace and escaped a check that
    filtered by prefix. These controls append on purpose: their property is
    about a declaration nothing cites, and the place outside the namespace is
    the hard case for a check, which now filters by the module of origin."""
    p = os.path.join(repo, HOST)
    if not os.path.exists(p):
        return None, None, None
    old = read(p)
    return p, old, old.rstrip('\n') + '\n\n' + text


@control('native-decide', 'closure', 'lake test',
         'prove a fact by native_decide, which adds an axiom trusting the '
         'compiler, and confirm the closure check reports it with its chain',
         expect=r'''axioms reachable from the checked code that are not allowed: .*nc_native''')
def c_native(repo):
    """On this toolchain the axiom is internal, `nc_native._native.native_decide.ax_1_1`;
    a check that skips internal names passes it. The declared-axiom check
    fails too, since the axiom is declared in this module; the pattern names
    the closure check's message."""
    return append_to_host(repo, 'theorem nc_native : (2 : ℕ) + 2 = 4 := by native_decide\n')


@control('trust-compiler', 'closure', 'lake test',
         'make a theorem rest on the core axiom Lean.trustCompiler and confirm '
         'the closure check reports it with its chain',
         expect=r'''not allowed: \[Lean\.trustCompiler\].*nc_trust → Lean\.trustCompiler''')
def c_trust(repo):
    """No footprint pin sees this axiom, since nothing cites the theorem, and
    the declared-axiom check does not, since the axiom is Lean's own."""
    return append_to_host(repo, 'theorem nc_trust : True := Lean.trustCompiler\n')


@control('kernel-bypass', 'replay', REPLAY_HOST,
         'add a proof of False that skips the kernel, which every environment '
         'check and pin accepts, and confirm the kernel replay rejects it',
         expect=r'''KERNEL REPLAY FAILED: IST\.IndependenceII4''')
def c_bypass(repo):
    return append_to_host(repo, (
        'set_option debug.skipKernelTC true in\n'
        'run_cmd Lean.Elab.Command.liftCoreM (Lean.addDecl (Lean.Declaration.thmDecl '
        '{ name := `nc_bogus, levelParams := [], type := Lean.mkConst ``False, '
        'value := Lean.mkConst ``True.intro }))\n'))


@control('escape-hatch', 'scan', SCAN,
         'put set_option debug.skipKernelTC, spelled as people write it, before '
         'an existing theorem and confirm the source scan reports it',
         expect=r'''UNRECORDED ESCAPE HATCH: IST/IndependenceII4\.lean uses .skipKernelTC.''')
def c_scan(repo):
    p = os.path.join(repo, HOST)
    if not os.path.exists(p):
        return None, None, None
    old = read(p)
    new = sub_once(old, r'^(theorem spectral_attainment_not_automatic )',
                   'set_option debug.skipKernelTC true in\n\\1')
    return (p, old, new) if new else (None, None, None)


# ==========================================================================
# The statement freeze
# ==========================================================================

def statements_edit(repo, pattern, replacement):
    p = os.path.join(repo, 'formal', 'IST', 'Statements.lean')
    if not os.path.exists(p):
        return None, None, None
    old = read(p)
    new = sub_once(old, pattern, replacement)
    return (p, old, new) if new else (None, None, None)


@control('frozen-statement-changed', 'freeze', 'lake test',
         'add a disjunct to the frozen statement of Theorem 4 without touching '
         'the theorem, and confirm the theorem is reported as not proving it',
         expect=r'''THEOREM IST\.thm4_dimensional_impossibility DOES NOT PROVE ITS FROZEN STATEMENT IST\.Statements\.Theorem4''')
def c_freeze(repo):
    return statements_edit(repo, r'(HasDimensionGeneration\.activeDimCount iH > M)$',
                           r'\1 ∨ (1 : ℕ) = 2')


@control('frozen-vocabulary', 'vocabulary', 'lake test',
         'make a frozen statement use a definition from outside the modules that '
         'state the axioms, and confirm it is reported',
         expect=r'''FROZEN STATEMENT IST\.Statements\.RegimesExclusive USES IST\.Driven\.psi FROM IST\.Sustainment, OUTSIDE ITS VOCABULARY''')
def c_vocabulary(repo):
    p, old, new = statements_edit(repo, r'^import IST\.DimensionGeneration$',
                                  'import IST.DimensionGeneration\nimport IST.Sustainment')
    if p is None:
        return None, None, None
    new2 = sub_once(new, r'\[SaturatingRegime I\], False$',
                    '[SaturatingRegime I], False ∧ IST.Driven.psi = IST.Driven.psi')
    return (p, old, new2) if new2 else (None, None, None)


@control('frozen-text-changed', 'freezeprint', 'lake test',
         'rename a bound variable of a frozen statement, which leaves the proof '
         'valid, and confirm the printed-statement pin objects',
         expect=r'''StatementFreeze\.lean:\d+:\d+:.*Docstring on .#guard_msgs. does not match''')
def c_freezeprint(repo):
    return statements_edit(repo,
                           r'\(i : I\), isSupercritical i →\n    Tendsto \(orbitNorm i\) atTop atTop',
                           '(j : I), isSupercritical j →\n    Tendsto (orbitNorm j) atTop atTop')


# ==========================================================================
# Mathematical rigour: junk values, necessity, definitions
# ==========================================================================

def audit_edit(repo, name, pattern, replacement):
    p = os.path.join(repo, 'audit', name)
    if not os.path.exists(p):
        return None, None, None
    old = read(p)
    new = sub_once(old, pattern, replacement)
    return (p, old, new) if new else (None, None, None)


@control('junk-unguarded', 'junk', RIGOUR,
         'delete the guard of the division in IST.Explosion.ratio_tendsto_atTop and '
         'confirm the partial operation is reported',
         expect=r'''PARTIAL OPERATION WITH NO GUARD: IST\.Explosion\.ratio_tendsto_atTop uses HDiv\.hDiv on Real''')
def c_junk(repo):
    return audit_edit(repo, 'RIGOUR.md',
                      r'^\| `IST\.Explosion\.ratio_tendsto_atTop` \| `HDiv\.hDiv` .*\n', '')


@control('necessity-unused', 'necessity', RIGOUR,
         'record as necessary a hypothesis the proof of Proposition D.1 does not '
         'use, and confirm the proof term contradicts the record',
         expect=r'''HYPOTHESIS h_sup OF IST\.prop_D1 IS UNUSED IN ITS PROOF''')
def c_necessity_unused(repo):
    return audit_edit(repo, 'RIGOUR.md',
                      r'^(\| `IST\.prop_D1` \| `h_sup` \| )unnecessary( \|)',
                      r'\1necessary\2')


@control('necessity-positive-counterexample', 'necessity', RIGOUR,
         'cite a positive theorem as the counterexample to dropping the regime '
         'hypothesis of Proposition B.0, and confirm it is reported',
         expect=r'''COUNTEREXAMPLE IS NOT A NEGATION: IST\.Divergence\.prop_B0, \[IST\.UnboundedRegime I\]''')
def c_necessity_positive(repo):
    return audit_edit(repo, 'RIGOUR.md',
                      r'^(\| `IST\.Divergence\.prop_B0` \| `\[IST\.UnboundedRegime I\]` \| necessary \| )[^|]*(\|)',
                      r'\1`IST.prop_B0b` \2')


@control('counterexample-at-one-model', 'faithful', RIGOUR,
         'cite the refutation of Theorem 3 at one model in place of the refutation over '
         'every cone, and confirm it is reported',
         expect=r'''COUNTEREXAMPLE DOES NOT REFUTE IST\.thm3_finite_alignment_window WITH h_comp_bdd REMOVED''')
def c_faithful_model(repo):
    return audit_edit(repo, 'RIGOUR.md',
                      r'`IST\.Necessity\.thm3_needs_bounded_comparability`, through ', '')


@control('counterexample-other-hypothesis', 'faithful', RIGOUR,
         'cite the counterexample for the threshold of Theorem 3 as the counterexample '
         'for its bounded comparability, and confirm it is reported',
         expect=r'''COUNTEREXAMPLE DOES NOT REFUTE IST\.thm3_finite_alignment_window WITH h_comp_bdd REMOVED: '''
                r'''IST\.Necessity\.thm3_needs_positive_threshold \(it refutes the result with hθ removed\)''')
def c_faithful_other(repo):
    return audit_edit(repo, 'RIGOUR.md',
                      r'^(\| `IST\.thm3_finite_alignment_window` \| `h_comp_bdd` \| necessary \| )[^|]*(\|)',
                      r'\1`IST.Necessity.thm3_needs_positive_threshold` \2')


@control('definition-uncharacterised', 'definitions', RIGOUR,
         'delete the row of the definition Proposition D.1 is stated with, and '
         'confirm it is reported',
         expect=r'''DEFINITION IN A PRINCIPAL STATEMENT WITH NO ROW: IST\.unconstrainedDoF''')
def c_definitions(repo):
    return audit_edit(repo, 'RIGOUR.md', r'^\| `IST\.unconstrainedDoF` \| `IST\.prop_D1` .*\n', '')


# ==========================================================================
# The reasoning record
# ==========================================================================

@control('refuted-without-negation', 'attempts', REASONING,
         'cite the corrected constant instead of the counterexample as the '
         'refutation of K = 1 + η, and confirm it is reported',
         expect=r'''ATTEMPT I3 IS RECORDED AS REFUTED BUT NAMES NO THEOREM WHOSE STATEMENT IS A NEGATION''')
def c_attempts(repo):
    return audit_edit(repo, 'ATTEMPTS.md',
                      r'^(\| I3 \|[^|]*\|[^|]*\| refuted \| )`IST\.qdist_triangle_fails_one_plus_eta`',
                      r'\1`IST.qdist_quasi_triangle`')


@control('dead-declaration', 'dead', REASONING,
         'leave a lemma that no cited result or recorded attempt uses, and '
         'confirm it is reported as dead',
         expect=r'''DEAD DECLARATION: nc_dead''')
def c_dead(repo):
    return append_to_host(repo, 'theorem nc_dead : (1 : ℕ) = 1 := rfl\n')


# ==========================================================================

def run(cmd, cwd, timeout=1800):
    try:
        r = subprocess.run(cmd, cwd=cwd, shell=True, capture_output=True,
                           text=True, timeout=timeout)
        return r.returncode, r.stdout + r.stderr
    except subprocess.TimeoutExpired:
        return 124, 'timed out'


def write(path, data):
    if isinstance(data, bytes):
        open(path, 'wb').write(data)
    else:
        open(path, 'w', encoding='utf-8').write(data)



# ==========================================================================
# The proof-reading record
# ==========================================================================

@control('proof-record-missing', 'proofs',
         'python3 audit/tools/proof_coverage.py',
         'delete the record of the proof of Theorem 2 and confirm the proof is '
         'reported as having none',
         expect=r'''PROOF WITHOUT A RECORD: Theorem 2, proof 1''')
def c_proof_record(repo):
    p = os.path.join(repo, 'audit', 'PROOF_READING.md')
    if not os.path.exists(p):
        return None, None, None
    old = read(p)
    new = sub_once(old, r'<!-- proof label="Theorem 2" ordinal="1" digest="[0-9a-f]{16}" -->',
                   '<!-- removed by a negative control -->')
    return (p, old, new) if new else (None, None, None)


@control('proof-changed-unread', 'proofs',
         'python3 audit/tools/proof_coverage.py',
         'change one word of the proof of Theorem 1 in the paper without reading it '
         'again and confirm the digest no longer matches the record',
         expect=r'''PROOF CHANGED SINCE IT WAS READ: Theorem 1, proof 1''')
def c_proof_changed(repo):
    return paper_with_document(
        repo, lambda text: text.replace('lies below the drive near both endpoints',
                                        'lies below the drive near each endpoint', 1))


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--repo', default=os.path.dirname(os.path.dirname(
        os.path.dirname(os.path.abspath(__file__)))))
    ap.add_argument('--only',
                    help='run only the named controls, comma-separated; the summary '
                         'then covers the checks those controls exercise')
    ap.add_argument('--list', action='store_true')
    ap.add_argument('--coverage', action='store_true')
    ap.add_argument('--fast', action='store_true',
                    help='skip the controls that rebuild Lean')
    args = ap.parse_args()

    if args.list:
        for c in CONTROLS:
            print('  %-22s [%-10s] %s' % (c['name'], c['check'], c['description']))
        return 0

    if args.coverage:
        covered = {c['check'] for c in CONTROLS}
        print('checks with a control:')
        for k in sorted(covered):
            print('   %-12s %s' % (k, CHECKS.get(k, '')))
        rest = sorted(set(CHECKS) - covered)
        print('\nchecks with none: %s' % (', '.join(rest) if rest else 'none'))
        return 0

    repo = args.repo
    print('repository: %s\n' % repo)
    results = []

    # Cheap controls first: a failure in a Python check surfaces in seconds
    # rather than after an hour of Lean rebuilds.
    ordered = sorted(CONTROLS, key=lambda c: c['target'].startswith('lake'))
    if args.fast:
        # The kernel-replay control builds and replays Lean, as long as a
        # rebuilding control; it is left to the full run with them.
        ordered = [c for c in ordered
                   if not c['target'].startswith('lake') and c['check'] != 'replay']

    # The grounding audit reads edges the compiler emits, and it must read
    # them from the unmodified tree of this run: generate them once, before
    # anything is touched. A file left by an earlier run is not evidence about
    # this tree. One run started without the Lean toolchain on the path left
    # an empty file, and the next run, which reused any file that existed,
    # reported the grounding check as already failing and its three controls
    # as void.
    # A run of named controls is scoped to them, as a fast run is to its own
    # set: the summary then speaks for the checks those controls exercise and
    # lists the others as outside the run, not as unverified.
    selected = set(args.only.split(',')) if args.only else None
    if selected is not None:
        unknown = sorted(selected - {c['name'] for c in CONTROLS})
        if unknown:
            raise SystemExit('no such control: %s' % ', '.join(unknown))
        ordered = [c for c in ordered if c['name'] in selected]
    if any(c['check'] == 'grounding' for c in ordered):
        code, out = run('lake env lean DepGraph.lean > /tmp/nc_edges.txt',
                        os.path.join(repo, 'formal'))
        if code != 0 or os.path.getsize('/tmp/nc_edges.txt') == 0:
            raise SystemExit('could not generate the dependency edges '
                             '(exit %d):\n%s' % (code, out))

    # Why a control was not applied, by name: the summary gives the reason,
    # because a mutation that no longer lands and a check that already fails
    # call for different repairs.
    refused = {}
    for c in ordered:
        print('=== %-22s [%s]' % (c['name'], c['check']))
        print('    %s' % c['description'])

        try:
            path, old, new = c['edit'](repo)
        except Exception as e:                      # a broken control is a finding
            print('    CONTROL ERROR: %s\n' % e)
            refused[c['name']] = 'the control raised an error'
            results.append((c['name'], c['check'], None))
            continue

        if path is None or new is None:
            print('    NO CONTROL: the mutation could not be applied here, so')
            print('    this check is unverified rather than passing.\n')
            refused[c['name']] = 'the mutation did not land'
            results.append((c['name'], c['check'], None))
            continue

        before = sha(path)
        inapplicable = False
        cwd = os.path.join(repo, 'formal') if c['target'].startswith('lake') else repo


        # Does the check pass before anything is broken? A control against a
        # check that already fails proves nothing, and the way a tree comes to
        # be already broken is mundane: this suite was interrupted mid-control
        # once, the interrupt skipped the restore, and the next run took the
        # mutated file as its starting point, mutated it a second time,
        # watched the check fail, and called that a catch. The summary said
        # thirteen of thirteen. Two of the run's own invariants -- restore by
        # hash, and this baseline -- would each have caught it alone; the hash
        # check cannot fire in a process that is killed, so it falls to this
        # one, and it was written and left uncalled.
        t0 = time.time()
        if not baseline_ok(c['target'], cwd):
            print('    NO CONTROL: the check already fails on an unmodified')
            print('    tree, so a failure after the mutation would say nothing.')
            print('    Check for a mutation left behind by an interrupted run.')
            print('    (%.0f s)\n' % (time.time() - t0))
            refused[c['name']] = 'the check fails on the unmodified tree'
            results.append((c['name'], c['check'], None))
            continue

        try:
            write(path, new)
            # The checks that read the compiled environment see a source edit
            # only after a build. The name check became one of them in v4.75,
            # and its control then passed silently against the stale build:
            # the first full run after the change reported it not caught.
            if c['check'] in READS_COMPILED or \
                    (c['check'] in ('docagree', 'coverage', 'names') and path.endswith('.lean')):
                # None of these three targets builds. `lake env lean X.lean`
                # elaborates one file against whatever is already compiled,
                # and `lake lint` lints the compiled environment without
                # rebuilding it. Without this the mutation is written to disk,
                # the check reads the previous version, and the control reports
                # the check as having missed something it was never shown.
                bcode, _ = run('lake build', os.path.join(repo, 'formal'))
                if bcode != 0:
                    # The mutation did not compile. Whatever the check says
                    # next is about the missing artifact, not about the
                    # property, so this control exercised nothing.
                    inapplicable = True
            t0 = time.time()
            if inapplicable:
                code, out, elapsed = 0, '', 0.0
            else:
                code, out = run(c['target'], cwd)
                elapsed = time.time() - t0
            nonzero = code != 0
            matched = bool(re.search(c['expect'], out, re.I | re.S))
            caught = nonzero and matched
        finally:
            write(path, old)
            assert sha(path) == before, 'FAILED TO RESTORE %s' % path
            if c['target'].startswith('lake') or path.endswith('.lean') or \
                    os.path.basename(path).startswith('lakefile'):
                # Restoring the source is not restoring the state: a mutation
                # that fails to compile leaves the module's compiled artifact
                # missing, and the next check then fails because the artifact
                # is absent rather than because anything is wrong. That
                # happened twice in this suite before the rebuild was added.
                # A lakefile mutation changes what the build produced.
                run('lake build', os.path.join(repo, 'formal'))

        if inapplicable:
            print('    NO CONTROL: the mutated tree does not compile, so the')
            print('    check was never reached. This says nothing about the')
            print('    check; it says the mutation lands somewhere it cannot.')
            print('    restored, hash unchanged\n')
            refused[c['name']] = 'the mutated tree does not compile'
            results.append((c['name'], c['check'], None))
            continue

        results.append((c['name'], c['check'],
                        'ok' if caught else ('wrong' if nonzero else 'missed')))
        if caught:
            line = next((l for l in out.split('\n')
                         if re.search(c['expect'], l, re.I)), '')
            print('    caught, and for the right reason: %s' % line.strip()[:70])
        elif nonzero:
            line = next((l for l in out.split('\n')
                         if re.search(r'error|fail|✖', l, re.I)), '')
            print('    *** CAUGHT FOR THE WRONG REASON ***')
            print('    The check failed, but not with %r.' % c['expect'])
            print('    It said: %s' % line.strip()[:66])
            print('    Either the check already fails on an unmodified tree, or')
            print('    the mutation broke something other than the property.')
        else:
            print('    *** NOT CAUGHT ***  the check passed while the property')
            print('    it guards was false. Either it does not test what it')
            print('    claims, or this mutation did not falsify the property.')
        print('    restored, hash unchanged   (%.0f s)\n' % elapsed)

    print('=' * 70)
    ran = [r for r in results if r[2] is not None]
    missed = [r for r in ran if r[2] == 'missed']
    wrong = [r for r in ran if r[2] == 'wrong']
    print('controls applied  : %d' % len(ran))
    print('caught            : %d' % sum(1 for r in ran if r[2] == 'ok'))
    print('wrong reason      : %d' % len(wrong))
    print('not caught        : %d' % len(missed))
    print('could not apply   : %d' % sum(1 for r in results if r[2] is None))

    exercised = {r[1] for r in ran if r[2] == 'ok'}
    # Under --fast the Lean controls are skipped by request, so the checks only
    # they exercise are out of scope for this run rather than unverified. The
    # run says which checks it left out, so a fast run is never mistaken for a
    # full one.
    partial = args.fast or selected is not None
    in_scope = {c['check'] for c in ordered} if partial else set(CHECKS)
    if partial:
        skipped = sorted(set(CHECKS) - in_scope)
        if skipped:
            print('checks outside this run (%d of %d), left to the full run: %s'
                  % (len(skipped), len(CHECKS), ', '.join(skipped)))
    unverified = sorted(in_scope - exercised)
    if unverified:
        print()
        print('CHECKS NOT SHOWN TO WORK (%d of %d):' % (len(unverified), len(in_scope)))
        for k in unverified:
            print('   %-12s %s' % (k, CHECKS[k]))
    if wrong:
        print()
        print('CONTROLS THAT CAUGHT SOMETHING ELSE:')
        for n, k, _ in wrong:
            print('   %-22s [%s]' % (n, k))
        print('These verify nothing. Check whether the target already fails on')
        print('an unmodified tree.')
    if missed:
        print()
        print('CHECKS THAT PASSED WHILE THE PROPERTY WAS FALSE:')
        for n, k, _ in missed:
            print('   %-22s [%s]' % (n, k))

    stale = [r for r in results if r[2] is None]
    if stale:
        print()
        print('CONTROLS THAT COULD NOT BE APPLIED:')
        for n, k, _ in stale:
            print('   %-22s [%s]  %s' % (n, k, refused.get(n, '')))
        print('A control whose check already fails on the unmodified tree is')
        print('refused because a failure after the mutation would say nothing;')
        print('a version check that reads the release tag fails that way when')
        print('a new version is in the working tree and HEAD carries the old')
        print('tag, so commit before the release run and tag after it.')
        print('A control whose mutation no longer lands is not a control that')
        print('passed. It is a control that has stopped watching, and it stops')
        print('quietly: the code it edits gets rewritten, the edit finds')
        print('nothing, and the run still ends in a row of catches. This is')
        print('why the exit status counts it. One of these went unnoticed for')
        print('a full revision because another control happened to cover the')
        print('same check, so the summary above reported nothing missing.')

    return 1 if (missed or wrong or unverified or stale) else 0


if __name__ == '__main__':
    sys.exit(main())
