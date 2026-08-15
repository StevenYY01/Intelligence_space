# Numerical verification

Every numerical quantity reported in the paper is computed here. Nothing is
asserted that a script does not produce.

These are computations, not proofs. Results proved in Lean are listed in
`../formal/README.md`; the two sets overlap only partially, and where a claim
appears in both, the Lean version is the stronger statement.

## Setup

```
pip install -r requirements.txt
```

Only NumPy and SciPy are needed. Every script is self-contained, prints a
`PASS` or `FAIL` line per assertion, and ends with a summary. A non-zero number
of failures means the claim as stated in the paper does not reproduce.

## Start here

```
python chain_audit.py
```

This walks the whole derivation chain in dependency order and is the single
most informative script. It instantiates three models satisfying the axioms,
checks each link, and — for every regularity hypothesis used beyond the axiom
system — exhibits a model satisfying the earlier axioms and violating the
conclusion, establishing that the hypothesis is not redundant. Runs in about
three minutes.

## Script index

| Script | Checks | Paper location | Time |
|---|---|---|---|
| `chain_audit.py` | The full chain, layers L0–L7, including independence witnesses for continuity of ρ, unimodality of ψ, and finiteness of the level set | §§3, 7, 8, 10, 11.3; Appendix B | ~3 min |
| `dry_run_v46.py` | Fixed-point structure of the driven recursion; supercritical robustness under drive | Theorem 1, Prop B.0′ | ~4 min |
| `dry_run_part2.py` | Gradient alignment on the sphere; expected gain of undirected modification under selection; the sharp quasi-triangle constant | Prop 8.2, Appendix E, Appendix F.1 | ~6 min |
| `refine.py` | The maximising triple for the quasi-triangle ratio and a valid counterexample to K = 1 + η | Appendix E | <1 min |
| `verify_block_e.py` | First pass at Theorem 1: closed forms, fixed-point counts, stability, basins | Theorem 1, Eqs (28)–(29) and the power-law instantiation | ~5 min |
| `verify_block_e2.py` | Corrected pass: Table 1b, saddle-node scaling at the fold, and the multimodal counterexample | Theorem 1 and the fold-rate remark of Section 7.1 | ~4 min |
| `verify_theorem2.py` | Monotone dynamics; the sustainment ceiling; the explicit failure of the weaker bound "below argmax ψ" | Lemma 7.1, Theorem 2, Cor 7.2 | ~4 min |
| `verify_branch.py` | Growth regimes: orbit rates, separation between two self-improving systems, alignment windows in both regimes | Axiom III.3, Props B.0b and B.1b, Theorem 3 | ~3 min |
| `verify_cmo_gauge.py` | The multiplicative CMO gauge: homogeneity, degeneracy on the boundary, compensation law | Prop 8.3 | ~5 min |
| `p4b.py` | The explicit divergence of the quasi-triangle ratio under a degenerate gauge. This is the half of Prop 8.3 that is not formalised; the homogeneity half is proved in Lean | Prop 8.3 | <1 min |
| `tables_1_4.py` | Separation-time and alignment-window tables, undriven and driven | §10.3, Tables 3a and 3b | ~8 min |
| `tables_1_4b.py` | Alignment window under the derived observer convention | §10.3 | ~6 min |

## Quantities the scripts establish

**Closed forms confirmed against direct search.** The critical drive
ε_c = α(1+α)^{−(1+α)/α} and the maximiser of the sustainment function
(1+α)^{−1/α}, at α ∈ {0.1, 0.25, 0.5, 1.0, 2.0}.

**The sustainment ceiling.** (1+α)^{−1/α} lies strictly in (1/e, 1) and is
strictly increasing in α, checked over four thousand values.

**The sharp quasi-triangle constant.** K\* = 1.229307, independent of η, over a
grid spanning 10⁻⁶ to 10³. The constant K = 1 + η therefore fails exactly when
η < 0.229307. The counterexample machine-checked in Lean, with norms 3, 2, 1 at
η = 0.1, requires K ≥ 1.184211 and is reproduced here.

**Gradient alignment.** The expected cosine between a random direction and a
fixed one is zero to Monte Carlo precision at every dimension, and its expected
absolute value matches (2/πd)^{1/2}, not 1/d. At d = 10⁵ these differ by a
factor of 250. With selection, the expected gain per proposal is strictly
positive at every dimension tested and scales as d^{−1/2}.

**The §10.3 tables.** The published separation times and alignment windows are
reproduced exactly by an independent route before any parameter is varied.

**Counterexamples.** A strictly increasing ρ producing a multimodal sustainment
function with four fixed points and two coexisting stable levels; a ρ making
the level set a continuum; a discontinuous ρ breaking the intermediate value
step; and a configuration where a stable level exceeds the global maximiser of
ψ, showing the bound in Theorem 2 must be the rightmost local maximiser rather
than the global one.

## Reproducibility

The scripts use fixed seeds where randomness is involved. Reported values were
produced with NumPy 2.x on x86-64 Linux; Monte Carlo quantities are stated to
the precision at which they are stable, and the pass conditions are tolerant of
platform differences in the last digit.
