# Formal verification

A Lean 4 development of the axiom system and principal results of the paper.

```
lake exe cache get     # download the Mathlib build cache
lake build             # a few minutes after the cache is in place
```

Toolchain: `leanprover/lean4:v4.29.0-rc8`. Mathlib is pinned in
`lake-manifest.json` at revision `3871d9aa5a510dda9dcf837fbb6ba30d6927d504`.
Building without the cache requires compiling Mathlib and takes hours.

## What "verified" means here, precisely

Three qualifications matter, and omitting any of them would overstate what has
been established.

**Relative to the axiom typeclasses, not from nothing.** The axiom groups of
the paper are Lean typeclasses. A theorem reported below as depending only on
Lean's standard axioms is checked *given* those typeclass instances. The
assumptions have not disappeared; they have moved into the instance parameters,
where `#print axioms` cannot see them. In particular, unbounded growth of the
spectral radius is a field of `AxiomGroupIII`, so a result whose statement
mentions super-exponential growth is not thereby free of that assumption.

**The development contains no incomplete proofs.** There is no `sorry` and no
`admit` anywhere. Where an assumption could not be discharged it is declared as
an explicit `axiom`, which is visible to `#print axioms` and listed below.

**Two divergences from the paper are deliberate.** They are recorded in full at
the end of this file.

## Axiom dependencies

Produced by the compiler, not asserted. Reproduce with:

```
lake env lean AxiomReport.lean
```

`propext`, `Classical.choice` and `Quot.sound` are Lean's three standard
axioms; a result depending only on these is kernel-checked.

### Abstract layer — standard axioms only

| Result | Lean name |
|---|---|
| Theorem 1, undriven case | `IST.thm1_undriven_phase_transition` |
| — subcritical branch | `IST.thm1_undriven_subcritical` |
| — supercritical branch | `IST.thm1_undriven_supercritical` |
| Theorem 3, finite alignment window | `IST.thm3_finite_alignment_window` |
| Theorem 4, dimensional impossibility | `IST.thm4_dimensional_impossibility` |
| Theorem 5, structure field, not a derivation | `IST.CMO.cmo_developmental_thresholds_field` |
| Theorem 5, derived degenerate case | `IST.CMO.cmo_zero_compression_zero_model` |
| Proposition B.0, super-exponential divergence | `IST.Divergence.prop_B0` |
| Proposition D.1, unconstrained degrees of freedom | `IST.prop_D1` |
| Proposition 6.1, structural invisibility | `IST.prop_6_1` |
| Propositions 8.1, 8.2, 8.5, Corollary 8.1 | `IST.CMO.prop_8_1`, `prop_8_2`, `prop_8_5`, `cor_8_1` |
| Quasi-metric: positive definiteness, quasi-triangle with K = 2, asymmetry | `IST.qdist_pos_def`, `IST.qdist_quasi_triangle`, `IST.qdist_asymmetric` |
| Unitary evolution excludes superlinear amplification | `IST.unitary_incompatible_with_superlinear` |
| Proposition 9.1, consistency (scalar model) | `IST.Consistency.axioms_consistent` |
| Proposition 9.1, consistency (isotropic model) | `IST.Consistency.axioms_consistent_isotropic` |
| Proposition 9.2, subcritical witness | `IST.NonTrivial.subcritical_witness` |
| Proposition 9.2, supercritical witness | `IST.NonTrivial.supercritical_witness` |
| Proposition 9.2, realised phase structure | `IST.NonTrivial.phase_structure_nontrivial` |
| Proposition 9.3, regime III.3a inhabited | `IST.Independence.regime_a_inhabited` |
| Proposition 9.3, regime III.3b inhabited | `IST.Independence.regime_b_inhabited` |
| Proposition 9.3, the regimes are exclusive | `IST.Independence.regimes_exclusive` |
| Proposition 9.4, spectral attainment is not automatic | `IST.Independence.spectral_attainment_fails` |
| Proposition 9.4, the failure is not one of monotonicity | `IST.Independence.stretch_identity_on_first_axis` |
| Scalar model instance | `IST.ConcreteModels.scalarSAC` |
| Isotropic multi-dimensional model instance | `IST.ConcreteModels.isoMultiDimSAC` |

### v4.6 driven dynamics — standard axioms only

| Result | Lean name |
|---|---|
| Definition 3.2, driven orbit | `IST.Driven.drivenOrbit` |
| Driven map strictly increasing | `IST.Driven.drivenMap_lt_of_lt` |
| Lemma 7.1(i), increasing and decreasing cases | `IST.Driven.drivenOrbit_strictMono`, `drivenOrbit_strictAnti` |
| Lemma 7.1(iii), no two-cycle | `IST.Driven.no_two_cycle` |
| Lemma 7.1(ii), bounded monotone orbits converge | `IST.Driven.tendsto_of_monotone_bounded` |
| Lemma 7.1(ii), the limit is fixed when the map is continuous | `IST.Driven.limit_is_fixed` |
| Lemma 7.1(ii), assembled | `IST.Driven.bounded_orbit_tendsto_fixed_point` |
| Eq (28), sustainment function | `IST.Driven.psi` |
| Fixed point iff ψ equals the drive | `IST.Driven.drivenMap_fixed_iff` |
| ψ positive inside, vanishing at the critical capability | `IST.Driven.psi_pos`, `psi_at_crit` |
| Theorem 1(a), existence of a fixed point | `IST.Driven.exists_fixed_point_Icc` |
| Theorem 1(b), escape above the critical drive | `IST.Driven.no_fixed_point_of_drive_large` |
| Theorem 1(c), undriven contraction | `IST.Driven.undriven_strict_decrease` |
| Drive pushes toward a stable level | `IST.Driven.drive_up_of_psi_lt`, `drive_down_of_psi_gt`, `drive_toward_of_stable` |
| Theorem 2, a stable level is exceeded to its right | `IST.Driven.exists_gt_right` |
| Theorem 2(i), bounded sustainment | `IST.Driven.sustained_lt_maximiser` |
| Corollary 7.2, ceiling in (1/e, 1) | `IST.Driven.powerLaw_ceiling_mem_Ioo` |
| Equation (11), one step of the scalar reduction | `IST.orbitNorm_succ_eq_drivenMap` |
| Equation (11), the orbit norm is the scalar orbit | `IST.orbitNorm_eq_drivenOrbit` |
| Axiom III.2, isotropy in the form the reduction needs | `IST.IsotropicVia` |
| Corollary 7.3, a uniform gap advances the state | `IST.Driven.step_advance_of_gap` |
| Corollary 7.3, the orbit crosses in finitely many steps | `IST.Driven.crosses_in_finitely_many_steps` |
| Lemma B.0.1, subcritical spectral radius positivity | `IST.Driven.rho_mem_Ioo_zero_one` |
| Definition 8.1, the CMO decomposition | `IST.CMO.CMODecomposition` |
| Corollary 7.3, a uniform gap advances the state | `IST.Driven.step_advance_of_gap` |
| Corollary 7.3, the orbit crosses in finitely many steps | `IST.Driven.crosses_in_finitely_many_steps` |
| Lemma B.0.1, subcritical spectral radius positivity | `IST.Driven.rho_mem_Ioo_zero_one` |
| Proposition 8.4, environment-dependent self-optimisation | `IST.CMO.prop_8_4` |
| Equation (B.9), comparability falls below the threshold past the bound | `IST.Divergence.comparability_lt_of_gt_windowBound` |
| Proposition B.2, the alignment window is finite | `IST.Divergence.alignment_window_finite` |
| Proposition E.1, quasi-triangle inequality with K = 2 | `IST.qdist_quasi_triangle` |
| Theorem 6(a), the orbit diverges | `IST.Explosion.orbitNorm_tendsto_atTop` |
| Theorem 6(b), any fixed multiple is exceeded | `IST.Explosion.exceeds_any_multiple` |
| Theorem 6(c), the ratio to a fixed reference diverges | `IST.Explosion.ratio_tendsto_atTop` |
| Theorem 6(d), outruns every geometric sequence | `IST.Explosion.outruns_every_geometric` |
| Proposition 8.5, containment step | `IST.Detect.eventually_representable` |
| Proposition 8.5, explicit stage form | `IST.Detect.exists_stage_representable` |
| Proposition 8.5, monotonicity is load-bearing | `IST.Detect.containment_needs_monotonicity` |
| Corollary 8.1, threshold crossing | `IST.Detect.eventually_exceeds_thresholds` |
| Corollary 8.1, the window closes at a finite stage | `IST.Detect.safety_window_closes` |
| Proposition B.1b, per-step form only | `IST.Driven.separation_increment_tendsto_zero` |
| Proposition B.1b, restated on the separation | `IST.Driven.logSeparation_increment_tendsto_zero` |
| Proposition 8.3, homogeneity step | `IST.Gauge.gauge_eq_zero_of_bounded_on_scaling_closed` |
| Proposition 8.3, contrapositive form | `IST.Gauge.no_bound_of_pos_on_scaling_closed` |
| Logarithmic increment equals the growth rate | `IST.Driven.log_increment_eq` |
| Proposition B.0b, exponential growth under saturation | `IST.Driven.log_increment_tendsto_lambda_max` |
| — quantitative form | `IST.Driven.eventually_log_increment_lt` |
| Theorem 1(a′), uniqueness on the rising side | `IST.Driven.unique_left` |
| Theorem 1(a′), uniqueness on the falling side | `IST.Driven.unique_right` |
| Theorem 1(a′), at most two fixed points | `IST.Driven.at_most_two_fixed_points` |
| Eq (29), the peak is the critical drive | `IST.Driven.le_peak` |

### Instantiated layer — additional declared axioms

The general multi-dimensional model does not discharge every field of its
instance. `IST.ConcreteModels.multiDimSAC` additionally depends on:

```
multiDim_comp_compat          multiDim_qdist_eq_zero_iff
multiDim_growthRate_strictMono multiDim_spectral_attainment
multiDim_opNorm_strictMono     multiDim_supercritical
```

and `IST.ConcreteModels.instHasDimensionGenerationMultiDimState` additionally
on `multiDim_dim_strict_increase` and `multiDim_dim_growth_unbounded`.

This matters for reading the table above. Theorem 4 is kernel-checked at the
abstract layer, but instantiating it in the general multi-dimensional model
pulls in the two dimension-generation axioms. The isotropic model instance
`isoMultiDimSAC` is free of all of them, and is the appropriate witness for
consistency of the axiom system.

`MatrixModel.lean` declares three further axioms — `norm_trajectory`,
`uhlmannFidelity` and `matrix_invisibility` — covering spectral-theory facts
not developed here. No result in the table above depends on them.

## Statements that do not correspond to the paper

Three declarations carried names suggesting a correspondence that the
statements do not support. They have been renamed, and they are not listed in
the tables above.

`cmo_no_model_no_opt`, formerly `prop_8_2`, stated that a vanishing
self-modelling norm forces a vanishing self-optimisation norm. Its proof was the
projection of the `no_model_no_opt` field of `CMODecomposition`, so it recorded
an assumption rather than deriving a conclusion — and that assumption is the
vanishing condition the paper's Proposition 8.2 and Appendix F show to be false.
Under selection, undirected self-modification has strictly positive expected
gain at every dimension. **Both the field and the declaration have been
removed**, as with `kappa_zero_M`, and the build is unaffected.

`cmo_zero_model_subcritical`, formerly `prop_8_5`, stated that a vanishing
self-modelling norm forces a subcritical spectral radius. It rested on the
`kappa_zero_M` field of `CMODecomposition`, which encoded exactly the condition
that `IST.Gauge.gauge_eq_zero_of_bounded_on_scaling_closed` shows to be
incompatible with Axioms III.2 and I.1: one declaration assumed the condition
while another proved it cannot hold alongside isotropy. **Both the field and
the declaration have been removed.** Nothing else in the development referred
to either, and the build is unchanged at 2662 jobs — which is what one would
expect of a field encoding an assumption the axioms exclude.

`max_lt_of_both_lt`, formerly `cor_8_1`, proves that the maximum of two reals
below a third is itself below it. It is a fact about the order on the reals and
has no content specific to this framework.

`cmo_developmental_thresholds_field`, formerly `thm5_developmental_sequence`, is
a projection of a structure field: its proof is the field itself. The
positive-threshold statement is not derivable from Proposition 8.1, which bounds
the self-modelling norm by a multiple of the compression norm and therefore
forces nothing about a gap near zero — compression one thousandth with
self-modelling five ten-thousandths satisfies the bound and violates every
positive threshold. What is derivable is the degenerate case,
`cmo_zero_compression_zero_model`, and it is now proved. It requires
non-negativity of the self-modelling coordinate as an explicit hypothesis,
because `CMODecomposition` has no non-negativity fields — a gap the
formalisation surfaced and the paper now records in Section 11.3.

A declaration free of `sorry` is a complete proof of what it states, given the
hypotheses it names. It is not evidence that those hypotheses hold, nor that the
statement is the one the paper intends. These four are the cases where the two
came apart.

## Validating the axiom system

A formalisation of a new axiom system should answer three questions that the
system cannot answer about itself, and `IST.Consistency`, `IST.NonTriviality`
and `IST.Independence` answer two of them.

**Consistency** is witnessed by typechecked instances. The isotropic
multi-dimensional instance discharges every field without a declared axiom, so
`axioms_consistent_isotropic` establishes satisfiability outright rather than
relative to further assumptions; its axiom report is the standard three. The
general multi-dimensional instance carries six declared axioms and is not used
as a consistency witness.

**Non-triviality** is witnessed by explicit states in the power-law model at
exponent one half, where the critical drive is 2/27 and the ceiling is 4/9. The
supercritical witness is the one that matters most: Theorem 6 is conditional on
supercriticality, and a conditional theorem whose hypothesis no model satisfies
asserts nothing.

**Independence** is established for two axioms, by the model-theoretic route: a
proof assistant cannot state that an axiom is unprovable from the others, but it
can exhibit models. For Axiom III.3 both branches are inhabited and shown
exclusive. For Axiom II.4 the result is weaker in form: `IndependenceII4`
exhibits a self-map of the plane whose amplification supremum is not attained at
a given state, showing that attainment is a genuine assumption rather than a
consequence, but it does not exhibit an instance of the bundled `SelfActingCone`
satisfying every axiom but II.4. The bundled form would require separating II.4
from the rest of the typeclass, which has not been done. Independence of the
remaining axioms is open; establishing it would mean constructing, for each, a
model satisfying the rest in which that axiom fails.

## What the formalisation corrected in the paper

Two hypotheses were implicit in the paper and are stated explicitly in v4.6
because the formal development requires them. Theorem 3 and Proposition 6.1
both need the reverse comparability to be bounded along the orbit; without it
the comparability functional need not decay even as the norm ratio diverges,
since Axiom IV.2 constrains the ratio of the two directions rather than either
alone. Theorem 4 needs the initial count of active dimensions to be at least
two, because the combinatorial recurrence is stationary at a single dimension.

## What the detectability results do and do not establish

`IST.Detect` formalises two steps of Section 8.7 and no more. The containment
step says that if the representable class is non-decreasing in the active
dimension count and that count diverges, an evaluator representable at some
finite level is eventually representable by the system. The threshold crossing
says that a diverging compression norm eventually exceeds the larger of two
given thresholds.

Neither establishes deception. The first is a statement about capability, not
behaviour: it does not say that any system uses the representation. The second
takes the deception threshold as a given number and says nothing about its
existence or location, which the paper records as an open problem. The
information-theoretic indistinguishability argument of Appendix F is not
formalised.

`containment_needs_monotonicity` restates the containment step with the
monotonicity hypothesis written out as an explicit inclusion rather than
supplied by `Monotone`. It proves nothing new; it exists so that the
load-bearing assumption is visible in the source.

## Where the formalisation stops short, and why

`IST.Separation` proves that the increment of the logarithmic separation tends
to zero under saturation. It does not prove Proposition B.1b(i), that the
separation converges to a finite limit. The gap is not an oversight: vanishing
increments do not imply convergence, and the paper's proof closes that gap with
an integral comparison establishing summability of the derivative along the
orbit. Formalising it means carrying an infinite product and its convergence
criterion into Lean. Splitting the statement makes visible which half is
elementary and which half carries the argument, which is more useful than
either omitting the result or overstating it.

## How results connect to the axiom system

`DepGraph.lean` reads the dependency edges out of the elaborated proof terms
and `tools/depgraph.py` asks, for every declaration the paper cites, whether it
reaches Axiom Groups I to IV. Three answers are acceptable and a fourth is a
failure.

**Directly.** The statement quantifies over a self-acting cone and the proof
uses the axiom fields.

**Through Equation (11).** The driven dynamics are proved about a real
recursion. `IST.orbitNorm_eq_drivenOrbit` states that under isotropy the orbit
norm satisfies that recursion, so results about it transfer by rewriting. The
audit exists because this reduction was missing: before it, no result in
`IST.Driven` reached the axiom system at all, and the connection rested on the
paper's correspondence appendix asserting it. Formalising the reduction also
showed that isotropy is not among the encoded fields of `AxiomGroupIII`, so it
is carried as the explicit hypothesis `IST.IsotropicVia`.

**Deliberately abstract.** Independence witnesses must lie outside the system
they witness; the gauge and containment results are stated for arbitrary
structures and applied; the concrete quasi-metric is verified before it
instantiates Axiom I.2. Each is listed in `EXPECTED_ABSTRACT` with its reason.

**Anything else fails the audit.** Two entries are connected only through a
parameter substitution that is not formalised — the comparability decay of
Appendix B.2, from which the paper obtains Theorem 3 by identifying free
parameters with quantities in the cone. That identification is prose, so the
declaration is the real-valued skeleton of Theorem 3 rather than Theorem 3.

## Notation

The paper's correspondence appendix lists results, the numbered definitions and
axioms they rest on, and the instances witnessing consistency. It does not list
notation. The symbols the paper introduces in passing are named here instead.

| Symbol in the paper | Lean declaration |
|---|---|
| the sustainment function, Eq (28) | `IST.Driven.psi` |
| the driven map, Eq (11) | `IST.Driven.drivenMap` |
| the driven orbit, Definition 3.2 | `IST.Driven.drivenOrbit` |
| the logarithmic separation, Appendix B.1b | `IST.Driven.logSeparation` |
| the orbit and its norm, Eq (6) | `IST.orbit`, `IST.orbitNorm` |
| the spectral radius along an orbit | `IST.rho_n` |

The dimension-generation instance for the anisotropic multi-dimensional model,
`IST.ConcreteModels.instHasDimensionGenerationMultiDimState`, is generated by
the elaborator rather than written, and is not listed in the appendix either.
It is one of the two declarations in the development depending on axioms beyond
Lean's three, and its footprint is pinned in `AxiomReport.lean` and disclosed in
the paper.

## Coverage of the paper's numbered results

The paper states thirty-three numbered results whose content is mathematical
rather than definitional bookkeeping. Thirty have an entry in the table above.
The three that do not are listed here, each with the reason:

**Proposition 8.2, efficiency form.** An expectation over the unit sphere in
high dimension. Mathlib lacks the sphere-concentration results this needs, and
the statement would be dominated by integrability side conditions. Covered
numerically from dimension ten to one hundred thousand.

**Proposition C.1, existence of the direct limit.** A colimit in the category
of quasi-metric spaces with non-expansive maps. Mathlib has no colimit
construction for quasi-metric spaces; formalising this means building that
categorical infrastructure first.

**Proposition B.1, double-exponential separation.** A Lean declaration named
`prop_B1` exists but proves an identity for real exponents — that the norm
ratio at step n equals its predecessor raised to one plus the self-action
exponent. That is the algebraic core of the claim but not a statement derived
from the axiom system, so it is deliberately not listed as the formalisation of
Proposition B.1.

## Deliberate divergences from the paper

**Lemma 7.1 is split.** Parts (i) to (iii) are proved from positivity and
strict monotonicity of the spectral radius alone, with no differentiability:
the driven map is a product of two positive strictly increasing functions plus
a constant. The paper's proof uses the derivative throughout; only part (iv)
needs it. The Lean statement is therefore strictly stronger.

**Stability in Theorem 2 is a two-sided order condition.** `IsStablySustained`
requires the sustainment function to lie below the drive on a left neighbourhood
and above it on a right neighbourhood. When ψ is differentiable both clauses
follow from ψ′ > 0, so this is equivalent to the paper's formulation under the
paper's hypotheses, but it does not assume differentiability.

The right-hand clause is load-bearing and this is worth recording, because
formalisation is what exposed it. The paper's proof of Theorem 2(i) argued that
ψ′(x̄) > 0 implies x̄ is not a local maximiser; the step actually used is that
ψ exceeds ψ(x̄) immediately to the *right*. An attempt to formalise stability
using only the left-hand clause fails, and no amount of tactic work rescues it.
Section 7.1 of the paper has been amended to state the step explicitly.

**Unimodality is an order condition.** `UnimodalOn` states that the
sustainment function rises strictly to the left of a peak and falls strictly to
its right, rather than positing a derivative. Uniqueness of the fixed point on
each side is then injectivity of a strictly monotone function. This follows the
same pattern as stability in Theorem 2 and, like it, assumes less than the
paper's formulation.

**Only half of Proposition 8.3 is formalised.** The homogeneity argument is
proved: a non-negative, positively homogeneous gauge bounded above on a set
closed under positive scaling vanishes identically there. Applied to the face
where the self-modelling norm is zero, this is the step from (G1) and (G2) to
the degeneracy of the gauge. The second clause, that a degenerate gauge leaves
the quasi-triangle constant unbounded, is a constructive limit statement
established numerically in `../verification/p4b.py`, where the ratio diverges
to 410 and beyond as the parameter falls; formalising it would require carrying
the sequence and its limit into Lean, at a cost out of proportion to what it
would add.

**Sharpness of the quasi-triangle constant is not formalised.**
`IST.qdist_quasi_triangle` proves the inequality with K = 2, which is true but
not sharp. The sharp constant K\* ≈ 1.229307 is a numerical result, established
in `../verification/`, and is stated as such in Appendix E of the paper.

## Content removed relative to the previous version

Two modules were deleted when the paper's Appendix G was revised.

`SEAHierarchy.lean` formalised the material of the former Section G.7. It
declared four axioms, among them `sea_covers_arithmetic`, which asserted an
isomorphism between the self-expanding automaton hierarchy and the arithmetic
hierarchy that was never proved. The section and its conclusions have been
withdrawn from the paper.

The `wigner_theorem` axiom and the corollary depending on it were removed from
`HilbertIncompatibility.lean`. Wigner's theorem characterises maps preserving
transition probabilities and does not bear on the existence of nonlinear maps
on a Hilbert space; the paper's Appendix G has been restated against linear
unitary dynamics rather than against Hilbert space as such.

The `concentration_of_measure` axiom has been removed from
`CMO/Definition.lean`. It encoded the claim that undirected self-modification
has non-positive expected benefit in high dimensions, which is false and has
been corrected in the paper. No result depended on it, and the development
builds without it.

## Not yet formalised

The finite bound of Proposition B.1b(i), of which only the per-step form is
formalised; and Proposition 8.2 in its corrected efficiency form. Lemma 7.1(ii)
is now proved, in two parts: convergence of a bounded monotone orbit needs
nothing beyond the order-theoretic content of parts (i) and (iii), while the
limit being a fixed point requires continuity of the driven map there. The
split is deliberate — it puts the boundary between the order-theoretic and the
analytic content of the lemma into the signatures rather than into prose. The last of these involves
expectations over the sphere, and the numerical verification already covers it
to a hundred thousand dimensions; formalising it would cost far more than it
would establish. The second clause of Proposition 8.3 is likewise left to the
numerical verification, for the reason given above.

## A note for anyone extending this development

Verify new modules with `lake build`, not with `lake env lean` on the file
alone. The package sets `autoImplicit = false` in `lakefile.toml`, and
`lake env lean` does not apply package options: a module whose signatures
mention an unbound variable compiles cleanly under `lake env lean` and fails
under `lake build`. The failure mode without the option is worse than an
error — the variable is silently auto-bound and the theorem is stated about
something other than what was intended. New modules here carry
`set_option relaxedAutoImplicit false` so that an unbound identifier is
reported as such rather than absorbed.

## Axiom footprint as a regression test

`AxiomReport.lean` no longer prints; it asserts. Each entry is a
`#guard_msgs`-guarded `#print axioms`, so a declaration that acquires a new
axiom dependency fails the build rather than changing a log nobody reads. This
is how `kappa_zero_M` survived as long as it did, and the guard is there to
prevent a recurrence.

Two entries matter more than the rest: `multiDimSAC` and
`instHasDimensionGenerationMultiDimState` are the only declarations in the
development depending on axioms beyond Lean's three, and their footprints are
pinned in full.

Note that `AxiomReport.lean` is not imported by `IST.lean` and so is not built
by `lake build`. Continuous integration runs both `lake build` and
`lake env lean AxiomReport.lean`; neither alone is sufficient.
