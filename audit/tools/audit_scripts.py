#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
audit_scripts.py
Which scripts in a directory can fail, and which only print?

A script named `verify_*` that returns zero whatever it finds is not a check.
It occupies the place where a guarantee would be, and anything downstream that
keys on its exit status is keying on a constant.

This reports, per script: whether it has any mechanism for failing, how long it
takes, and what it actually does when run. A script that cannot fail is listed
as a finding, not as passing.

Usage:
    python3 audit/tools/audit_scripts.py [--dir verification] [--timeout 120]
"""
import argparse
import ast
import os
import subprocess
import sys
import time


def failure_mechanisms(path):
    """Ways this script could signal failure, found in its syntax tree."""
    try:
        tree = ast.parse(open(path, encoding='utf-8').read())
    except SyntaxError as e:
        return ['UNPARSEABLE: %s' % e]
    found = set()
    for node in ast.walk(tree):
        if isinstance(node, ast.Assert):
            found.add('assert')
        elif isinstance(node, ast.Raise):
            found.add('raise')
        elif isinstance(node, ast.Call):
            f = node.func
            name = getattr(f, 'attr', None) or getattr(f, 'id', None)
            if name == 'exit':
                mod = getattr(getattr(f, 'value', None), 'id', None)
                arg = node.args[0] if node.args else None
                lit = getattr(arg, 'value', None)
                if lit not in (0, None):
                    found.add('sys.exit(nonzero)' if mod == 'sys' else 'exit(nonzero)')
        elif isinstance(node, ast.Return):
            v = getattr(node.value, 'value', None)
            if isinstance(v, int) and v != 0:
                found.add('return nonzero')
    return sorted(found)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--dir', default='verification')
    ap.add_argument('--timeout', type=int, default=120)
    ap.add_argument('--run', action='store_true',
                    help='also run each script and time it')
    args = ap.parse_args()

    files = sorted(f for f in os.listdir(args.dir) if f.endswith('.py'))
    print('%-34s %-28s %s' % ('script', 'can it fail?', 'seconds' if args.run else ''))
    print('-' * 76)

    cannot, slow = [], []
    for f in files:
        p = os.path.join(args.dir, f)
        mech = failure_mechanisms(p)
        label = ', '.join(mech) if mech else 'NO — it can only print'
        if not mech:
            cannot.append(f)
        secs = ''
        if args.run:
            t0 = time.time()
            try:
                subprocess.run([sys.executable, p], capture_output=True,
                               timeout=args.timeout)
                secs = '%.0f' % (time.time() - t0)
            except subprocess.TimeoutExpired:
                secs = '>%d' % args.timeout
                slow.append(f)
        print('%-34s %-28s %s' % (f, label, secs))

    print()
    if cannot:
        print('SCRIPTS THAT CANNOT FAIL (%d of %d):' % (len(cannot), len(files)))
        for f in cannot:
            print('   ', f)
        print()
        print('Each is either a report, and should say so in its name and its')
        print('docstring, or a check that has never been able to catch anything.')
    else:
        print('Every script has some way to fail.')

    if slow:
        print()
        print('SCRIPTS TOO SLOW TO BE RUN ROUTINELY (%d):' % len(slow))
        for f in slow:
            print('   ', f)
        print('A check nobody runs before committing is not part of the loop.')

    return 1 if cannot else 0


if __name__ == '__main__':
    sys.exit(main())
