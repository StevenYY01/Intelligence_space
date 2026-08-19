#!/usr/bin/env python3
"""
Check that every result the paper cites is connected to the axiom system, and
say how.

Edges come from `DepGraph.lean`, which reads them out of elaborated proof
terms, so they are what the proofs use rather than what an annotation claims.

A result counts as connected in one of two ways.

  Directly: its own dependency closure reaches the axiom system. Results
  stated for a self-acting cone are connected this way.

  Through a bridge: some declaration reaches both the axiom system and this
  result. The scalar dynamics of Section 7 are proved about a real recursion
  and are connected this way, by Equation (11), which states that the orbit
  norm of a state in the cone satisfies that recursion. Without such a bridge
  a scalar result is a true statement about the reals with no bearing on the
  framework, however its declaration is named -- which is the defect this
  check exists to find.

Anything connected neither way must appear in EXPECTED_ABSTRACT with a reason.

Usage:
    python3 tools/depgraph.py /tmp/ist_edges.txt
    python3 tools/depgraph.py /tmp/ist_edges.txt --dot > /tmp/ist.dot
    python3 tools/depgraph.py /tmp/ist_edges.txt --why DECL
"""
import os
import re
import sys
import zipfile
from collections import defaultdict, deque

REPO = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
PAPER = os.path.join(REPO, "paper", "intelligence_space_v4_71.docx")

# Scalar objects that a bridge equation identifies with a quantity in the
# cone. A result mentioning one of these is about the framework exactly to the
# extent that some bridge connects it.
SCALAR_OBJECTS = {
    "IST.Driven.drivenOrbit", "IST.Driven.drivenMap", "IST.Driven.psi",
    "IST.Driven.SubcriticalOn",
}

AXIOM_ROOTS = {
    "IST.AxiomGroupI", "IST.AxiomGroupII", "IST.AxiomGroupIII",
    "IST.AxiomGroupIV", "IST.SelfActingCone", "IST.PointedCone",
    "IST.QuasiMetricSpace", "IST.HasDimensionGeneration",
}

# Results deliberately stated outside the framework, with the reason. An entry
# here is a decision on record; an unexplained absence is a finding.
EXPECTED_ABSTRACT = {
    "IST.Gauge.gauge_eq_zero_of_bounded_on_scaling_closed":
        "abstract positively homogeneous gauge; applied to the CMO face in 8.5",
    "IST.Gauge.no_bound_of_pos_on_scaling_closed": "as above",
    "IST.Detect.eventually_representable":
        "abstract monotone family of representable classes; applied in 8.7",
    "IST.Detect.exists_stage_representable": "as above",
    "IST.Detect.containment_needs_monotonicity": "as above",
    "IST.Detect.eventually_exceeds_thresholds":
        "a diverging real sequence; applied in 8.7",
    "IST.Detect.safety_window_closes": "as above",
    "IST.Independence.regime_a_inhabited":
        "witness for Axiom III.3a; a witness lies outside what it witnesses",
    "IST.Independence.regime_b_inhabited": "as above, for Axiom III.3b",
    "IST.Independence.regimes_exclusive":
        "a fact about real limits, showing the regimes are disjoint",
    "IST.Independence.spectral_attainment_fails":
        "counter-model for Axiom II.4; lying outside the system is the point",
    "IST.Independence.stretch_identity_on_first_axis": "as above",
    "IST.NonTrivial.subcritical_witness":
        "explicit state in the power-law model of Section 9.1",
    "IST.NonTrivial.supercritical_witness": "as above",
    "IST.NonTrivial.phase_structure_nontrivial": "as above",
    "IST.qdist_pos_def":
        "a property of the concrete formula of Appendix E. Verifying that a model "
        "satisfies an axiom cannot presuppose the axiom, so this necessarily lies "
        "outside the system; being unreachable here is correct, not a gap",
    "IST.qdist_quasi_triangle": "as above",
    "IST.qdist_asymmetric": "as above",
    "IST.unitary_incompatible_with_superlinear":
        "about linear unitary dynamics on a Hilbert space, Appendix G; it is "
        "about what the framework is not",
    "IST.Driven.psi": "the sustainment function, defined on the reals",
    "IST.Driven.drivenMap": "the scalar recursion, defined on the reals",
    "IST.Driven.drivenOrbit": "the scalar orbit, defined on the reals",
    "IST.Driven.logSeparation": "a scalar quantity on the reals",
    "IST.Driven.powerLaw_ceiling_mem_Ioo":
        "a closed-form fact about the power-law model of Section 9.1, namely that its sustainment ceiling lies in (1/e, 1); it is about a concrete real expression, not about a general cone",
    "IST.Driven.rho_mem_Ioo_zero_one":
        "the conjunction of two fields of SubcriticalOn, which is a structure on a "
        "real function and carries no cone. This declaration is Lemma B.0.1 itself; "
        "reading it as a statement about the spectral radius along an orbit depends "
        "on the reduction of Equation (11), which this declaration does not invoke",
    "IST.Driven.tendsto_of_monotone_bounded":
        "monotone convergence on the reals; Lemma 7.1(ii) applies it to the orbit norm",
    "IST.Driven.at_most_two_fixed_points":
        "a fact about unimodal real functions, used for Theorem 1(a')",
    "IST.Driven.unique_left":
        "as above",
    "IST.Driven.le_peak":
        "as above",
    "IST.Driven.log_increment_tendsto_lambda_max":
        "about a general recursion x(n+1) = rho(x n) * x n and its logarithm. It "
        "does not mention the driven orbit, so the bridge of Equation (11) does not "
        "reach it; Proposition B.0b identifies that recursion with the orbit norm in "
        "prose, and that identification is not formalised",
    "IST.Driven.separation_increment_tendsto_zero":
        "as for the logarithmic increment above: the per-step form of Proposition "
        "B.1b, stated for two general recursions rather than for orbits in a cone",
    "IST.Driven.logSeparation_increment_tendsto_zero":
        "as above",
    "IST.Divergence.comparability_lt_of_gt_windowBound":
        "the decay rate in the free parameters of the power-law model. Theorem 3 "
        "does not pass through this: the existence of a finite window is proved "
        "directly from supercriticality and Axiom Group IV. What this supplies is "
        "the rate, instantiated in prose for the window lengths of Section 10.3",
    "IST.Divergence.alignment_window_finite":
        "as above: a bound on the window length in the model's parameters, not the "
        "existence result, which is Theorem 3 and is directly grounded",
}


def load_edges(path):
    fwd, nodes = defaultdict(set), set()
    for line in open(path, encoding="utf-8"):
        line = line.rstrip("\n")
        if not line:
            continue
        if line.startswith("# "):
            nodes.add(line[2:].strip())
            continue
        if "\t" not in line:
            continue
        a, b = (p.strip() for p in line.split("\t", 1))
        fwd[a].add(b)
        nodes.update((a, b))
    return fwd, nodes


def closure(fwd, start):
    seen, q = {start}, deque([start])
    while q:
        for nxt in fwd.get(q.popleft(), ()):
            if nxt not in seen:
                seen.add(nxt)
                q.append(nxt)
    return seen


def shortest(fwd, start, targets):
    if start in targets:
        return [start]
    seen, q = {start}, deque([(start, [start])])
    while q:
        cur, path = q.popleft()
        for nxt in sorted(fwd.get(cur, ())):
            if nxt in targets:
                return path + [nxt]
            if nxt not in seen:
                seen.add(nxt)
                q.append((nxt, path + [nxt]))
    return None


def cited_in_paper():
    if not os.path.exists(PAPER):
        return set()
    xml = zipfile.ZipFile(PAPER).read("word/document.xml").decode("utf-8")
    text = " ".join(re.findall(r"<w:t[^>]*>(.*?)</w:t>", xml, re.S))
    return set(re.findall(r"\bIST\.[A-Za-z_][A-Za-z0-9_.]*[A-Za-z0-9_]", text))


def find_bridges(fwd, nodes):
    """A bridge is a declaration whose closure reaches the axiom system and
    which also mentions a scalar object. It grounds every result mentioning
    that same object, because the bridge is an equation identifying the two:
    a theorem about the scalar orbit transfers to the orbit norm by rewriting
    along it.

    Reachability is the wrong test here. A theorem about an object and an
    equation about that object both point at the object and neither points at
    the other, so no path runs between them however tightly the mathematics
    connects them."""
    bridges = {}
    for n in nodes:
        cl = closure(fwd, n)
        if not (cl & AXIOM_ROOTS):
            continue
        shared = cl & SCALAR_OBJECTS
        if not shared:
            continue
        grounded = {m for m in nodes
                    if m != n and (closure(fwd, m) & shared)}
        if grounded:
            bridges[n] = grounded
    return bridges


def emit_dot(fwd, nodes, cited):
    print("digraph IST {")
    print('  rankdir=BT; node [shape=box, fontname="Helvetica", fontsize=9];')
    for n in sorted(nodes):
        if n in AXIOM_ROOTS:
            s = 'style=filled, fillcolor="#b0b0b0", penwidth=2'
        elif n in cited:
            s = 'style="filled,rounded", fillcolor="#c8e6c9"'
        else:
            s = 'style=filled, fillcolor="#f5f5f5", fontcolor="#666666"'
        print('  "%s" [%s];' % (n, s))
    for a in sorted(fwd):
        for b in sorted(fwd[a]):
            print('  "%s" -> "%s";' % (a, b))
    print("}")


def main():
    if len(sys.argv) < 2:
        raise SystemExit(__doc__)
    fwd, nodes = load_edges(sys.argv[1])
    cited = cited_in_paper()

    if "--dot" in sys.argv:
        emit_dot(fwd, nodes, cited)
        return 0

    if "--why" in sys.argv:
        target = sys.argv[sys.argv.index("--why") + 1]
        path = shortest(fwd, target, AXIOM_ROOTS)
        if path:
            print("direct:")
            for s in path:
                print("   ", s)
            return 0
        tcl = closure(fwd, target)
        for b, grounded in sorted(find_bridges(fwd, nodes).items()):
            if target not in grounded:
                continue
            shared = closure(fwd, b) & tcl & SCALAR_OBJECTS
            print("through the bridge %s" % b)
            print("  the bridge reaches the axioms by:")
            for step in shortest(fwd, b, AXIOM_ROOTS):
                print("     ", step)
            print("  and shares with the result the scalar object(s):")
            for obj in sorted(shared):
                print("     ", obj)
            print("  The bridge is an equation identifying that object with a")
            print("  quantity in the cone, so the result transfers by rewriting.")
            print("  There is no path from bridge to result in the graph, and")
            print("  none is expected: both mention the object, neither uses")
            print("  the other.")
            return 0
        print("%s is not connected to the axiom system." % target)
        return 1

    print("nodes %d   edges %d   cited by the paper %d"
          % (len(nodes), sum(len(v) for v in fwd.values()), len(cited)))
    present = sorted(n for n in cited if n in nodes)
    absent = sorted(n for n in cited if n not in nodes)

    bridges = find_bridges(fwd, nodes)
    grounded_by_bridge = set()
    for g in bridges.values():
        grounded_by_bridge |= g

    direct, viabridge, loose = [], [], []
    for n in present:
        if shortest(fwd, n, AXIOM_ROOTS):
            direct.append(n)
        elif n in grounded_by_bridge:
            viabridge.append(n)
        else:
            loose.append(n)

    print("\nconnected directly        : %d" % len(direct))
    print("connected through a bridge : %d" % len(viabridge))
    print("not connected              : %d" % len(loose))

    unexplained = [n for n in loose if n not in EXPECTED_ABSTRACT]
    if loose:
        print("\nNot connected to the axiom system:")
        for n in loose:
            print("   %-56s %s" % (n, EXPECTED_ABSTRACT.get(n, "*** UNEXPLAINED ***")))

    if absent:
        print("\nCited but absent from the graph (%d):" % len(absent))
        for n in absent:
            print("   ", n)

    if unexplained:
        print("\n%d CITED RESULT(S) REACH THE AXIOMS NEITHER DIRECTLY NOR"
              % len(unexplained))
        print("THROUGH A BRIDGE, and are not recorded as deliberately abstract.")
        print("Each is either a general fact wearing a framework name, or a")
        print("result whose connection to the axioms is not formalised.")
        return 1

    print("\nEvery cited result is connected to the axiom system or recorded as")
    print("deliberately abstract. Use --why DECL to trace a particular chain.")
    return 0


if __name__ == "__main__":
    sys.exit(main())
