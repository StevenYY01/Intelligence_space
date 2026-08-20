#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
axiom_usage.py
Which axiom fields is anything using?

Layer 0 of the paper protocol, in the form that works when a formal development
exists. Two sources are combined because neither alone is right:

  the dependency edges, which miss a reference consumed by a tactic, one
  absorbed by definitional equality, and one appearing only where an instance
  is constructed;

  a search of the source, which cannot distinguish a use from a mention.

A field absent from both is worth reading. A field present in the source only
where the concrete models satisfy it is not dead: an axiom system should
contain conditions that constrain its models. But it can be removed without
breaking a proof, and that is worth knowing.

Usage:
    lake env lean DepGraph.lean > /tmp/edges.txt
    python3 axiom_usage.py /tmp/edges.txt formal/IST/Cone.lean formal/IST/Axiom*.lean
"""
import argparse
import glob
import os
import re
import sys

FIELD = re.compile(r'^\s{2}([a-z_][A-Za-z0-9_\']*)\s*:', re.M)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('edges')
    ap.add_argument('declaring', nargs='+',
                    help='files that declare the axiom structures')
    ap.add_argument('--source-root', default='formal',
                    help='tree to search for uses')
    ap.add_argument('--instances', type=int, default=2,
                    help='how many concrete models must supply each field')
    args = ap.parse_args()

    names = set()
    for pattern in args.declaring:
        for f in glob.glob(pattern):
            names.update(FIELD.findall(open(f, encoding='utf-8',
                                            errors='replace').read()))
    if not names:
        print('no fields found in %s' % args.declaring, file=sys.stderr)
        return 1

    edges = open(args.edges, encoding='utf-8').read()
    source = ' '.join(
        open(f, encoding='utf-8', errors='replace').read()
        for f in glob.glob(os.path.join(args.source_root, '**', '*.lean'),
                           recursive=True))

    # a field's own declaration, plus one line per instance, is not a use
    baseline = 1 + args.instances

    print('%-30s %-10s %-10s %s' % ('field', 'in edges', 'in source', 'verdict'))
    dead, model_only = [], []
    for n in sorted(names):
        in_edges = bool(re.search(r'\t\S*\.' + re.escape(n) + r'$', edges, re.M))
        uses = len(re.findall(r'(?<![\w.])' + re.escape(n) + r'\b', source))
        beyond = uses - baseline
        if not in_edges and beyond <= 0:
            verdict, _ = 'NOTHING USES IT', dead.append(n)
        elif not in_edges:
            verdict, _ = 'models only', model_only.append(n)
        else:
            verdict = 'used'
        print('  %-28s %-10s %-10d %s'
              % (n, 'yes' if in_edges else 'no', uses, verdict))

    print()
    if dead:
        print('FIELDS NOTHING USES (%d):' % len(dead))
        for n in dead:
            print('   ', n)
        print('Read each: dead, or the residue of an earlier argument.')
    else:
        print('Every field is used by a proof or supplied by a model.')

    if model_only:
        print()
        print('Supplied by the models but invoked by no proof (%d):' % len(model_only))
        for n in model_only:
            print('   ', n)
        print('Not a defect: an axiom system should constrain its models.')
        print('But removing one of these breaks no proof and weakens the system.')

    return 1 if dead else 0


if __name__ == '__main__':
    sys.exit(main())
