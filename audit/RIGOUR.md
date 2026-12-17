# Rigour record: junk values, necessity of hypotheses, definitions in statements

Three questions a referee asks of a formal statement that the kernel does not:
whether a partial operation in it is at a junk value, whether each hypothesis is
needed, and what each definition it uses means. `tools/check_rigour.py` asks the
compiled environment for every partial operation and every hypothesis of the
fourteen principal results named in `audit/tools/negative_controls.py`, whether
the proof uses each hypothesis, and which definitions of the development each
statement uses, and requires the tables below to agree. Added in v4.75.

## Junk values

Lean sets `x / 0 = 0`, `Real.log 0 = 0` and `n - m = 0` on the naturals when
`m > n`. Each partial operation in a principal statement, or in a definition it
uses, with what keeps the junk value out of reach.

<!-- junk:begin -->
| declaration | operation | carrier | guard |
|---|---|---|---|
| `IST.Explosion.ratio_tendsto_atTop` | `HDiv.hDiv` | `Real` | hypothesis `hj`: the denominator is the norm of the fixed state, positive by hypothesis |
| `IST.prop_B0b` | `Real.log` | - | hypothesis `h_sup`: a supercritical orbit has norms above the critical threshold (`IST.Cascade.orbit_stays_supercritical`), so each logarithm is of a positive number |
| `IST.thm4_dimensional_impossibility` | `HSub.hSub` | `Nat` | harmless: the statement asserts that the difference of dimension counts exceeds every bound; truncation at zero can only make that harder, so no junk value makes it true |
<!-- junk:end -->

## Necessity of hypotheses

The status of each hypothesis of each principal result. The environment reports
whether the proof uses it, and a row must agree: a hypothesis the proof does not
use is unnecessary. A necessary hypothesis names a counterexample, a theorem of
the development whose statement is a negation. An open row says why no
counterexample is formalised.

<!-- necessity:begin -->
| declaration | hypothesis | status | evidence |
|---|---|---|---|
| `IST.Driven.exists_fixed_point_Icc` | `h` | open | a hypothesis of the intermediate-value argument; no counterexample is formalised |
| `IST.Driven.exists_fixed_point_Icc` | `hac` | open | as above |
| `IST.Driven.exists_fixed_point_Icc` | `hlo` | open | as above |
| `IST.Driven.exists_fixed_point_Icc` | `hhi` | open | as above |
| `IST.Driven.no_fixed_point_of_drive_large` | `_h` | unnecessary | unused in the proof; kept to state the subcritical setting of Theorem 1(b) |
| `IST.Driven.no_fixed_point_of_drive_large` | `hbig` | open | the drive exceeding the sustainment function is the content of Theorem 1(b); no counterexample is formalised |
| `IST.thm1_undriven_phase_transition` | `[IST.UnboundedRegime I]` | necessary | `IST.Necessity.thm1_needs_unbounded_regime`, through `IST.ConcreteModels.sat_not_superExponential`: in the saturating model the supercritical branch, super-exponential growth, fails |
| `IST.thm1_undriven_phase_transition` | `_h_ne` | unnecessary | unused in the proof; kept because Theorem 1(c) is stated for states off the critical threshold |
| `IST.Driven.sustained_lt_maximiser` | `h` | open | a hypothesis of Theorem 2(i); no counterexample is formalised |
| `IST.Driven.sustained_lt_maximiser` | `hs` | open | as above |
| `IST.Explosion.orbitNorm_tendsto_atTop` | `h` | necessary | `IST.Necessity.orbitNorm_tendsto_needs_supercritical`: in the scalar model the orbit of the subcritical state one half tends to zero |
| `IST.Explosion.exceeds_any_multiple` | `h` | necessary | `IST.Necessity.exceeds_any_multiple_needs_supercritical`: in the scalar model the orbit of one half falls below the norm of one half |
| `IST.Explosion.exceeds_any_multiple` | `_hj` | unnecessary | unused in the proof; kept so that the signature matches Theorem 6(b) |
| `IST.Explosion.ratio_tendsto_atTop` | `h` | necessary | `IST.Necessity.ratio_tendsto_needs_supercritical`: in the scalar model the ratio for one half tends to zero |
| `IST.Explosion.ratio_tendsto_atTop` | `hj` | open | it guards the division (junk table); at a zero norm the ratio would be the junk value zero, but no counterexample is formalised |
| `IST.Explosion.outruns_every_geometric` | `[IST.UnboundedRegime I]` | necessary | `IST.Necessity.outruns_every_geometric_needs_unbounded_regime`, through `IST.ConcreteModels.sat_not_superExponential`: in the saturating model the orbit outruns no geometric sequence with base above the saturation rate |
| `IST.Explosion.outruns_every_geometric` | `h` | necessary | `IST.Necessity.outruns_every_geometric_needs_supercritical`: the scalar model is in the unbounded regime, and the orbit of one half stays below one |
| `IST.thm3_finite_alignment_window` | `h_sup` | open | Theorem 3 is about a supercritical system; no counterexample is formalised |
| `IST.thm3_finite_alignment_window` | `hiH_pos` | open | no counterexample is formalised |
| `IST.thm3_finite_alignment_window` | `hθ` | necessary | `IST.Necessity.thm3_needs_positive_threshold`: in the generative model, where the other hypotheses hold, comparability is non-negative, so nothing falls below a threshold of zero |
| `IST.thm3_finite_alignment_window` | `h_comp_bdd` | necessary | `IST.Necessity.thm3_needs_bounded_comparability`, through `IST.NonVacuity.thm3_conclusion_fails_scalar`: in the scalar model, where the hypothesis fails (`IST.NonVacuity.thm3_hypothesis_fails_scalar`), the window never closes at the initial comparability |
| `IST.thm4_dimensional_impossibility` | `h_sup` | unnecessary | unused in the proof: the dimension-generation axiom says nothing about criticality; kept because it states the case the paper is about (Section 8.4) |
| `IST.thm4_dimensional_impossibility` | `h_dim` | necessary | `IST.Necessity.thm4_needs_two_dimensions`: in the generative model a supercritical state with one active dimension keeps one along its orbit |
| `IST.prop_6_1` | `hi_pos` | open | no counterexample is formalised |
| `IST.prop_6_1` | `hj_pos` | open | as above |
| `IST.prop_6_1` | `hj_div` | open | as above |
| `IST.prop_6_1` | `h_comp_bdd` | necessary | `IST.Necessity.prop_6_1_needs_bounded_reverse`: in the scalar model the hypothesis fails along the orbit of the supercritical state two, and the comparability of the state one to that orbit does not tend to zero |
| `IST.Divergence.prop_B0` | `[IST.UnboundedRegime I]` | necessary | `IST.Necessity.superExponential_needs_unbounded_regime`, through `IST.prop_B0_fails_saturating`: in the saturating model the supercritical orbit of two does not grow super-exponentially (`IST.ConcreteModels.sat_not_superExponential`) |
| `IST.Divergence.prop_B0` | `h_sup` | necessary | `IST.Necessity.superExponential_needs_supercritical`: in the scalar model, in the unbounded regime, the orbit of one half does not grow super-exponentially |
| `IST.prop_B0b` | `h_sup` | necessary | `IST.Necessity.logIncrement_needs_supercritical`: in the saturating model at saturation value one the increments for one half tend to minus one |
| `IST.prop_D1` | `h_sup` | unnecessary | unused in the proof, as for Theorem 4 |
| `IST.prop_D1` | `h_dim` | necessary | `IST.Necessity.prop_D1_needs_two_dimensions`: for the same state the unconstrained degrees of freedom against itself are zero at every step |
<!-- necessity:end -->

## Definitions in statements

Each definition of the development a principal statement uses, other than the
fields of the axiom classes, which the classes themselves state.

<!-- definitions:begin -->
| definition | characterised by | anchored to |
|---|---|---|
| `IST.orbit` | `IST.Cascade.orbit_stays_supercritical`, `IST.orbitNorm_step` | Mathlib's iterate `f^[n]` of the self-application, by definition (`IST.selfIterate`) |
| `IST.orbitNorm` | `IST.orbitNorm_step` | none: the norm of the orbit, Equation (6); `orbitNorm_step` gives its recursion |
| `IST.isSupercritical` | `IST.supercritical_rho_gt_one` | none: the paper's Definition of the supercritical regime, norm above the critical threshold |
| `IST.isSubcritical` | `IST.thm1_undriven_phase_transition` | none: norm below the critical threshold |
| `IST.SuperExponentialGrowth` | `IST.Divergence.prop_B0`, `IST.prop_B0_fails_saturating` | none: Mathlib has no named notion; eventually above `c ^ n` for every `c > 1` |
| `IST.Driven.drivenMap` | `IST.Driven.no_fixed_point_of_drive_large` | none: the driven recursion of Equation (11) on the reals |
| `IST.Driven.psi` | `IST.Driven.no_fixed_point_of_drive_large` | none: the sustainment function of Section 7.1 |
| `IST.Driven.IsStablySustained` | `IST.Driven.sustained_lt_maximiser` | none: a stable sustained level, Section 7.2 |
| `IST.unconstrainedDoF` | `IST.prop_D1` | none: the count of unconstrained degrees of freedom, Proposition D.1 |
<!-- definitions:end -->
