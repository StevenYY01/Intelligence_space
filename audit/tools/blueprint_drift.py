#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
blueprint_drift.py
Compare a blueprint's hand-written `\\uses` annotations against the dependency
edges read from elaborated proof terms.

Layer 4b of the audit runbook. The annotations record what an author believes
the dependencies to be; the edges record what they are. Where they differ, the
blueprint's dependency graph is wrong, and a reader auditing that graph is
auditing something weaker than the proofs.

Usage:
    lake env lean DepGraphGeneric.lean > /tmp/edges.txt
    python3 blueprint_drift.py blueprint/src/content.tex /tmp/edges.txt

Expects blueprint nodes of the usual shape:

    \\begin{theorem}\\label{thm:foo}
      ...
    \\end{theorem}
    \\begin{proof}\\uses{thm:bar, lem:baz}\\leanok
      ...
    \\end{proof}
    \\lean{Namespace.foo}

Exit status is 1 when an annotation understates a real dependency, since that
is the direction that makes a development look more modular than it is.
"""
import argparse
import re
import sys
from collections import defaultdict

LABEL = re.compile(r'\\label\{([^}]+)\}')
LEAN = re.compile(r'\\lean\{([^}]+)\}')
USES = re.compile(r'\\uses\{([^}]+)\}')
LEANOK = re.compile(r'\\leanok')
ENVIRON = re.compile(
    r'\\begin\{(theorem|lemma|proposition|corollary|definition)\}(.*?)'
    r'\\end\{\1\}', re.S)


def read_blueprint(path):
    """Return {label: {'lean': [names], 'uses': [labels], 'leanok': bool}}.

    A blueprint keeps the statement and its proof in separate environments, and
    `\\uses` usually sits in the proof, so the text between one node's label and
    the next is scanned rather than the statement environment alone."""
    src = open(path, encoding='utf-8', errors='replace').read()
    positions = [(m.start(), m.group(1)) for m in LABEL.finditer(src)]
    if not positions:
        return {}
    nodes = {}
    for i, (pos, label) in enumerate(positions):
        end = positions[i + 1][0] if i + 1 < len(positions) else len(src)
        chunk = src[pos:end]
        nodes[label] = {
            'lean': [n.strip() for m in LEAN.finditer(chunk)
                     for n in m.group(1).split(',')],
            'uses': [u.strip() for m in USES.finditer(chunk)
                     for u in m.group(1).split(',')],
            'leanok': bool(LEANOK.search(chunk)),
        }
    return nodes


def read_edges(path):
    """Return the forward edges and the full set of declarations.

    Lines beginning with "#" name declarations with no dependency inside the
    project. They exist so that isolated nodes are not lost, and treating them
    as absent would report every leaf of the development as missing."""
    fwd = defaultdict(set)
    known = set()
    for line in open(path, encoding='utf-8'):
        line = line.rstrip('\n')
        if not line:
            continue
        if line.startswith('# '):
            known.add(line[2:].strip())
            continue
        if '\t' not in line:
            continue
        a, b = (p.strip() for p in line.split('\t', 1))
        fwd[a].add(b)
        known.update((a, b))
    return fwd, known


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('blueprint', help='the blueprint .tex file')
    ap.add_argument('edges', help='output of DepGraphGeneric.lean')
    ap.add_argument('--quiet-stale', action='store_true',
                    help='do not list annotations with no corresponding edge')
    args = ap.parse_args()

    nodes = read_blueprint(args.blueprint)
    fwd, known = read_edges(args.edges)
    if not nodes:
        print('no \\label found in %s; is this a blueprint source file?'
              % args.blueprint, file=sys.stderr)
        return 1

    # label -> the declarations it formalises, and the reverse
    decl_of = {lab: set(n['lean']) for lab, n in nodes.items() if n['lean']}
    label_of = {}
    for lab, decls in decl_of.items():
        for d in decls:
            label_of[d] = lab

    print('blueprint nodes            : %d' % len(nodes))
    print('nodes carrying a \\lean{}   : %d' % len(decl_of))
    print('nodes marked \\leanok       : %d'
          % sum(1 for n in nodes.values() if n['leanok']))
    print('declarations in the graph  : %d' % len(known))
    print()

    unresolved = sorted(d for decls in decl_of.values() for d in decls
                        if d not in known)
    if unresolved:
        print('NAMED BUT ABSENT FROM THE GRAPH (%d):' % len(unresolved))
        for d in unresolved:
            print('   %s   (node %s)' % (d, label_of.get(d, '?')))
        print('These are named by the blueprint and the environment does not')
        print('produce them: renamed, removed, or misspelt.')
        print()

    understated = []   # a real edge the annotation does not record
    stale = []         # an annotation with no real edge

    for lab, node in nodes.items():
        if not node['lean']:
            continue
        # the labels this node's proofs actually reach, one step out
        real_labels = set()
        for d in node['lean']:
            for target in fwd.get(d, ()):
                t = label_of.get(target)
                if t and t != lab:
                    real_labels.add(t)
        declared = set(node['uses'])
        for missing in sorted(real_labels - declared):
            understated.append((lab, missing))
        for extra in sorted(declared - real_labels):
            stale.append((lab, extra))

    if understated:
        print('DEPENDENCIES IN THE PROOF THAT \\uses DOES NOT RECORD (%d):'
              % len(understated))
        for lab, missing in understated:
            print('   %-34s uses %s' % (lab, missing))
        print('The blueprint graph understates what these results rest on.')
        print()

    if stale and not args.quiet_stale:
        print('ANNOTATIONS WITH NO CORRESPONDING EDGE (%d):' % len(stale))
        for lab, extra in stale:
            print('   %-34s declares %s' % (lab, extra))
        print('Either stale, left from an earlier proof, or a dependency that')
        print('is real but informal, in which case the blueprint records')
        print('something the Lean does not.')
        print()

    if not (unresolved or understated or stale):
        print('The annotations agree with the edges read from the proof terms.')

    # Understatement is the failure: it is the direction that makes the
    # development look more modular than it is.
    return 1 if (understated or unresolved) else 0


if __name__ == '__main__':
    sys.exit(main())
