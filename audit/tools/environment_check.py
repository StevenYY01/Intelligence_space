#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
environment_check.py
Every module the repository imports is installed, and is declared.

Written after `verification/requirements.txt` was found to list numpy and
scipy while `make_figures.py` had been importing matplotlib since it was
written. Anyone following the README's install step reached an ImportError at
the first figure, and nothing said so, because a dependency list is prose
until something compares it to the code.

Three questions, each of which has a wrong answer somewhere in the history of
this repository:

**Is every import satisfied?** An import that fails is a script that cannot
run, and a script that cannot run is a check that is not checking.

**Is every import declared?** An import satisfied only because the author
happens to have the package is a reproduction step that works on one machine.

**Is anything declared that nothing imports?** Less serious, and worth knowing:
a dependency carried for a reason nobody remembers is one more thing to break.

The version of each is printed, because a build that cannot be reproduced from
the versions that produced it is not a record of anything. Missing versions are
not treated as a failure; the environment file pins what has to be pinned, and
`antlr-python-runtime` is pinned for a reason the file states.

Usage:
    python3 audit/tools/environment_check.py [--repo PATH]
Exit:
    0 if every import is satisfied and declared, 1 otherwise.
"""

import argparse
import ast
import importlib
import importlib.metadata as md
import os
import re
import sys

# Import name against distribution name, where they differ.
DISTRIBUTION = {
    'yaml': 'pyyaml',
    'graphviz': 'graphviz',
    'PIL': 'pillow',
    'sklearn': 'scikit-learn',
    'dateutil': 'python-dateutil',
    'antlr4': 'antlr4-python3-runtime',
}

# Modules that ship with CPython, and are therefore neither installed nor
# declared. Generated rather than listed, so a new standard-library module
# does not have to be remembered.
STDLIB = set(sys.stdlib_module_names)


def imports_under(root):
    """Every top-level module the repository's own Python imports.

    Read from the syntax tree rather than by matching text, so that a module
    named in a docstring or a comment is not counted as a dependency."""
    found = {}
    for dirpath, dirnames, filenames in os.walk(root):
        dirnames[:] = [d for d in dirnames
                       if d not in ('.git', '__pycache__', '.lake', '.venv')]
        for fn in sorted(filenames):
            if not fn.endswith('.py'):
                continue
            path = os.path.join(dirpath, fn)
            try:
                tree = ast.parse(open(path, encoding='utf-8').read(), path)
            except SyntaxError as e:
                raise SystemExit('%s does not parse: %s'
                                 % (os.path.relpath(path, root), e))
            for node in ast.walk(tree):
                if isinstance(node, ast.Import):
                    names = [a.name for a in node.names]
                elif isinstance(node, ast.ImportFrom):
                    # a relative import is the repository's own code
                    names = [node.module] if node.level == 0 and node.module else []
                else:
                    continue
                for name in names:
                    found.setdefault(name.split('.')[0], set()).add(
                        os.path.relpath(path, root))
    return found


def declared(root):
    """What the environment file and the requirements file promise."""
    out = {}
    env = os.path.join(root, 'environment.yml')
    if os.path.exists(env):
        # Only the dependencies block. A first version read every `- item` in
        # the file and reported `conda-forge`, the channel, as a package.
        # And it required the line to end at the version specifier, so every
        # entry carrying a trailing comment -- most of them -- was read as
        # undeclared. Both were found by running it.
        in_deps = False
        for line in open(env, encoding='utf-8'):
            if re.match(r'^\s*dependencies\s*:', line):
                in_deps = True
                continue
            if re.match(r'^[A-Za-z]', line):
                in_deps = False
            if not in_deps:
                continue
            line = re.sub(r'#.*$', '', line)
            m = re.match(r'\s*-\s+([A-Za-z0-9_.\-]+)\s*([=<>!].*)?$', line)
            if m and not line.lstrip().startswith('- python'):
                out.setdefault(m.group(1).lower(), []).append('environment.yml')
    req = os.path.join(root, 'verification', 'requirements.txt')
    if os.path.exists(req):
        for line in open(req, encoding='utf-8'):
            line = re.sub(r'#.*$', '', line)
            m = re.match(r'\s*([A-Za-z0-9_.\-]+)', line)
            if m and not line.strip().startswith('#'):
                out.setdefault(m.group(1).lower(), []).append(
                    'verification/requirements.txt')
    return out


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--repo', default=os.path.dirname(os.path.dirname(
        os.path.dirname(os.path.abspath(__file__)))))
    args = ap.parse_args()

    used = imports_under(args.repo)
    promised = declared(args.repo)

    # The repository's own modules are neither installed nor declared.
    own = {os.path.splitext(f)[0]
           for d in ('tools', 'audit/tools', 'verification')
           for f in os.listdir(os.path.join(args.repo, *d.split('/')))
           if f.endswith('.py')}

    third_party = {n: f for n, f in used.items()
                   if n not in STDLIB and n not in own}

    print('python  : %s' % sys.version.split()[0])
    print('imports : %d third-party module(s) across the repository\n'
          % len(third_party))

    missing, undeclared, rows = [], [], []
    for name in sorted(third_party):
        dist = DISTRIBUTION.get(name, name)
        try:
            importlib.import_module(name)
            ok = True
        except Exception:
            ok = False
            missing.append((name, sorted(third_party[name])))
        try:
            version = md.version(dist)
        except md.PackageNotFoundError:
            version = '-'
        where = promised.get(dist.lower()) or promised.get(name.lower())
        if not where:
            undeclared.append((name, sorted(third_party[name])))
        rows.append((name, version, 'ok' if ok else 'MISSING',
                     ', '.join(sorted(set(where))) if where else 'NOT DECLARED'))

    print('%-14s %-12s %-8s %s' % ('module', 'version', 'import', 'declared in'))
    for r in rows:
        print('%-14s %-12s %-8s %s' % r)

    unused = sorted(d for d in promised
                    if d not in {DISTRIBUTION.get(n, n).lower()
                                 for n in third_party}
                    and d not in ('python', 'graphviz', 'pandoc',
                                  'gmpy2', 'antlr-python-runtime'))
    if unused:
        print('\nDeclared and not imported by anything here: %s'
              % ', '.join(unused))
        print('That is not a failure. Tools installed to work with, and '
              'packages a\nlater step will need, belong in the environment '
              'before the import does.')

    if missing:
        print('\nNOT INSTALLED')
        for name, files in missing:
            print('   %-14s imported by %s' % (name, ', '.join(files)))
    if undeclared:
        print('\nIMPORTED AND NOT DECLARED -- this works on the machine that '
              'happens to\nhave the package and nowhere else.')
        for name, files in undeclared:
            print('   %-14s imported by %s' % (name, ', '.join(files)))

    print()
    if missing or undeclared:
        return 1
    print('Every third-party import is installed and declared.')
    return 0


if __name__ == '__main__':
    sys.exit(main())
