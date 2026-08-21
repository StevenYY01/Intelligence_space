#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
docstrings.py
Report the declarations the standard linter says are undocumented, and where.

Written after two things were learned by getting them wrong.

**`lake lint` does not build.** It lints the environment that is already
compiled. Editing a source file and running `lake lint` reports on the previous
version of that file, and reports it as clean. The suite here always builds
first, and says so, because a lint run that silently examined stale artifacts
is indistinguishable in its output from one that examined the change.

**The linter's report has two shapes.** For a declaration with a source
position it prints `file:line:col: error: Name ...`. For one without --- an
automatically generated projection, or a declaration the frontend could not
place --- it prints the Mathlib `#check @Name /- ... -/` form and gives no
position. The first is read directly; only the second needs searching for, and
the search is reported as a search so that a wrong guess is visible.

The tool does not write the docstrings. A generated string restating the
declaration's own name satisfies the linter and documents nothing; the text has
to come from the mathematics.

Usage:
    python3 tools/docstrings.py                 # build, lint, report
    python3 tools/docstrings.py --log FILE      # read a saved linter run
    python3 tools/docstrings.py --all           # every linter, not only the
                                                # documentation ones
Exit:
    0 if no selected linter reported anything, 1 otherwise.
"""

import argparse
import os
import re
import subprocess
import sys

# The documentation linters of the standard suite. `--all` widens this.
DOC_LINTERS = ('docBlame', 'docBlameThm')

# `/- The `name` linter reports:` opens a section; everything until the next
# such line belongs to it.
HEADER = re.compile(r'^/- The `(\w+)` linter reports:', re.M)

# A positioned report. The name is fully qualified and the note follows it.
PLACED = re.compile(
    r'^(?P<path>\S+\.lean):(?P<line>\d+):(?P<col>\d+): error: '
    r'(?P<name>[^\s]+) (?P<note>.*)$', re.M)

# An unpositioned report, in the form Mathlib prints.
UNPLACED = re.compile(
    r'^#check @(?P<name>[^\s]+)\s*/-\s*(?P<note>.*?)\s*-/\s*$', re.M)


def locate(repo, name):
    """Where is this declaration written?

    Only for names the linter reported without a position. A structure field
    arrives as `Namespace.Structure.field`; the source contains the structure
    and the field on separate lines and never the joined name, so the field is
    matched under the structure that was declared above it."""
    root = os.path.join(repo, 'formal', 'IST')
    parts = name.split('.')
    hits = []
    for dirpath, _, filenames in os.walk(root):
        for fn in sorted(filenames):
            if not fn.endswith('.lean'):
                continue
            path = os.path.join(dirpath, fn)
            lines = open(path, encoding='utf-8').read().split('\n')
            for i, line in enumerate(lines):
                if re.match(r'^\s*(noncomputable |private |protected |partial )*'
                            r'(def|abbrev|structure|class|inductive|instance)\s+'
                            + re.escape(parts[-1]) + r'\b', line):
                    hits.append((path, i + 1, line.strip()))
                elif len(parts) >= 2 and re.match(
                        r'^\s+' + re.escape(parts[-1]) + r'\s*:', line):
                    for j in range(i - 1, max(-1, i - 60), -1):
                        if re.match(r'^\s*(noncomputable |private )*'
                                    r'(structure|class)\s+'
                                    + re.escape(parts[-2]) + r'\b', lines[j]):
                            hits.append((path, i + 1, line.strip()))
                            break
                        if re.match(r'^\S', lines[j]) and lines[j].strip():
                            break
    return hits


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--repo', default=os.path.dirname(
        os.path.dirname(os.path.abspath(__file__))))
    ap.add_argument('--log', help='read a saved `lake lint` run instead of '
                                  'building and running one')
    ap.add_argument('--all', action='store_true',
                    help='report every linter, not only the documentation ones')
    args = ap.parse_args()

    formal = os.path.join(args.repo, 'formal')
    if args.log:
        out = open(args.log, encoding='utf-8').read()
        print('read %s' % args.log)
        print('NOTE: a saved run reflects the tree as it was when the run was')
        print('      made. `lake lint` does not build; only a run made after a')
        print('      build describes the sources on disk now.\n')
        code = None
    else:
        b = subprocess.run('lake build', cwd=formal, shell=True,
                           capture_output=True, text=True)
        if b.returncode != 0:
            print('lake build exited %d; the tree does not compile, so there'
                  % b.returncode)
            print('is nothing to lint. Build output follows.\n')
            print(b.stdout + b.stderr)
            return 1
        r = subprocess.run('lake lint', cwd=formal, shell=True,
                           capture_output=True, text=True)
        out = r.stdout + r.stderr
        code = r.returncode
        print('lake build exited 0; lake lint exited %d\n' % code)

    bounds = [(m.start(), m.group(1)) for m in HEADER.finditer(out)]
    reported = []
    for k, (start, linter) in enumerate(bounds):
        end = bounds[k + 1][0] if k + 1 < len(bounds) else len(out)
        body = out[start:end]
        for m in PLACED.finditer(body):
            reported.append((linter, m.group('name'), m.group('note'),
                             (m.group('path'), int(m.group('line')))))
        for m in UNPLACED.finditer(body):
            reported.append((linter, m.group('name'), m.group('note'), None))

    selected = [r for r in reported
                if args.all or r[0] in DOC_LINTERS]

    print('linters reporting        : %s' % (
        ', '.join(sorted({r[0] for r in reported})) or 'none'))
    print('declarations reported    : %d' % len(reported))
    print('selected for this report : %d%s\n' % (
        len(selected), '' if args.all else ' (%s)' % ', '.join(DOC_LINTERS)))

    unlocated = 0
    for linter, name, note, place in selected:
        print('%-12s %s' % (linter, name))
        print('%-12s   %s' % ('', note))
        if place:
            path, line = place
            rel = os.path.relpath(path, args.repo) if os.path.isabs(path) else path
            print('%-12s   %s:%d' % ('', rel, line))
        else:
            hits = locate(args.repo, name)
            if not hits:
                unlocated += 1
                print('%-12s   no position given and none found in formal/IST.'
                      % '')
            for path, line, text in hits:
                print('%-12s   found by search: %s:%d  %s'
                      % ('', os.path.relpath(path, args.repo), line, text))
        print()

    if unlocated:
        print('%d reported declaration(s) could not be located.' % unlocated)
    if selected:
        print('%d declaration(s) still to document.' % len(selected))
        return 1
    if reported and not args.all:
        print('No documentation linter reported anything. Other linters did; '
              'run with --all to see them.')
        return 1
    print('No linter reported a missing docstring.')
    return 0


if __name__ == '__main__':
    sys.exit(main())
