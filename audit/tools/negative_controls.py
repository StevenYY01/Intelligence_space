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
}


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
         'replace an existing proof with an incomplete one',
         expect=r'''declarations containing sorry|declaration uses .sorry''')
def c_sorry(repo):
    p, old, m = find_in_lean(repo, r'^(theorem \w+[^\n]*):=\s*by\n')
    if not p:
        return None, None, None
    return p, old, old[:m.start()] + m.group(1) + ':= by sorry\n' + old[m.end():]


@control('axiom-footprint', 'axioms', 'lake env lean AxiomReport.lean',
         'alter a pinned footprint and confirm the guarded report objects',
         expect=r'''Docstring on .#guard_msgs. does not match''')
def c_axiom(repo):
    p = os.path.join(repo, 'formal', 'AxiomReport.lean')
    if not os.path.exists(p):
        return None, None, None
    old = read(p)
    new = sub_once(old, r'^( *)Quot\.sound(,?)\s*$', r'\1Quot.sound_nc\2')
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
         'mark a declaration unsafe and confirm the environment check reports it',
         expect=r'''unsafe declarations|invalid|unsafe''')
def c_unsafe(repo):
    p, old, m = find_in_lean(repo, r'^def (\w+)')
    if not p:
        return None, None, None
    return p, old, old[:m.start()] + 'unsafe ' + old[m.start():]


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
    for target in ('orbitNorm_eq_drivenOrbit', 'prop_6_1', 'thm1_driven_phase'):
        p, old, m = find_in_lean(repo, r'\b%s\b' % re.escape(target))
        if p:
            return p, old, old.replace(target, target + '_nc')
    return None, None, None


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
         expect=r'''not connected|ungrounded|NOT CONNECTED''')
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
         expect=r'''not connected|ungrounded|NOT CONNECTED''')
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
         expect=r'''no longer reproduce|Section 10\.3''')
def c_window(repo):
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


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--repo', default=os.path.dirname(os.path.dirname(
        os.path.dirname(os.path.abspath(__file__)))))
    ap.add_argument('--only')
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
        ordered = [c for c in ordered if not c['target'].startswith('lake')]

    for c in ordered:
        if args.only and c['name'] != args.only:
            continue
        print('=== %-22s [%s]' % (c['name'], c['check']))
        print('    %s' % c['description'])

        try:
            path, old, new = c['edit'](repo)
        except Exception as e:                      # a broken control is a finding
            print('    CONTROL ERROR: %s\n' % e)
            results.append((c['name'], c['check'], None))
            continue

        if path is None or new is None:
            print('    NO CONTROL: the mutation could not be applied here, so')
            print('    this check is unverified rather than passing.\n')
            results.append((c['name'], c['check'], None))
            continue

        before = sha(path)
        inapplicable = False
        cwd = os.path.join(repo, 'formal') if c['target'].startswith('lake') else repo

        # The grounding audit reads edges the compiler emits, and it must read
        # them from an unmodified tree; generate them before anything is
        # touched rather than after.
        if c['check'] == 'grounding' and not os.path.exists('/tmp/nc_edges.txt'):
            run('lake env lean DepGraph.lean > /tmp/nc_edges.txt',
                os.path.join(repo, 'formal'))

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
            results.append((c['name'], c['check'], None))
            continue

        try:
            write(path, new)
            if c['check'] in ('signatures', 'axioms', 'lint'):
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
            if c['target'].startswith('lake') or path.endswith('.lean'):
                # Restoring the source is not restoring the state: a mutation
                # that fails to compile leaves the module's compiled artifact
                # missing, and the next check then fails because the artifact
                # is absent rather than because anything is wrong. That
                # happened twice in this suite before the rebuild was added.
                run('lake build', os.path.join(repo, 'formal'))

        if inapplicable:
            print('    NO CONTROL: the mutated tree does not compile, so the')
            print('    check was never reached. This says nothing about the')
            print('    check; it says the mutation lands somewhere it cannot.')
            print('    restored, hash unchanged\n')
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
    unverified = sorted(set(CHECKS) - exercised)
    if unverified:
        print()
        print('CHECKS NOT SHOWN TO WORK (%d of %d):' % (len(unverified), len(CHECKS)))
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
            print('   %-22s [%s]' % (n, k))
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
