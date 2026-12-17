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
| Equation (D.2), the dimension ratio tends to zero | `IST.dimension_ratio_tendsto_zero` |
| Proposition 6.1, structural invisibility | `IST.prop_6_1` |
| Proposition 8.1 | `IST.CMO.prop_8_1` |
| Quasi-metric: positive definiteness, quasi-triangle with K = 2, asymmetry | `IST.qdist_pos_def`, `IST.qdist_quasi_triangle`, `IST.qdist_asymmetric` |
| Unitary evolution excludes superlinear amplification | `IST.unitary_incompatible_with_superlinear` |
| Proposition 9.4, consistency (scalar model) | `IST.Consistency.axioms_consistent` |
| Proposition 9.4, consistency (fixed-dimension isotropic model) | `IST.Consistency.axioms_consistent_isotropic` |
| Proposition 9.5, subcritical witness | `IST.NonTrivial.subcritical_witness` |
| Proposition 9.5, supercritical witness | `IST.NonTrivial.supercritical_witness` |
| Proposition 9.5, realised phase structure | `IST.NonTrivial.phase_structure_nontrivial` |
| Proposition 9.6, regime III.3a inhabited | `IST.Independence.regime_a_inhabited` |
| Proposition 9.6, regime III.3b inhabited | `IST.Independence.regime_b_inhabited` |
| Proposition 9.6, the regimes are exclusive | `IST.Independence.regimes_exclusive` |
| Proposition 9.6, regime III.3a inhabited by a self-acting cone | `IST.ConcreteModels.scalar_unboundedRegime` |
| Proposition 9.6, regime III.3b inhabited by a self-acting cone | `IST.ConcreteModels.satRegime` |
| Proposition 9.6, the regimes are exclusive for every cone | `IST.regimes_exclusive_cone` |
| Proposition 9.7, spectral attainment is not automatic | `IST.Independence.spectral_attainment_fails` |
| Proposition 9.7, the failure is not one of monotonicity | `IST.Independence.stretch_identity_on_first_axis` |
| Scalar model instance | `IST.ConcreteModels.scalarSAC` |
| Isotropic multi-dimensional model instance | `IST.ConcreteModels.isoMultiDimSAC` |
| Generative multi-dimensional instance, with dimension generation | `IST.ConcreteModels.genSAC`, `IST.ConcreteModels.genDimGen` |

### v4.6 driven dynamics — standard axioms only

| Result | Lean name |
|---|---|
| Definition 3.2, driven orbit | `IST.Driven.drivenOrbit` |
| Driven map strictly increasing | `IST.Driven.drivenMap_lt_of_lt` |
| Lemma 7.1(i), increasing and decreasing cases | `IST.Driven.drivenOrbit_strictMono`, `drivenOrbit_strictAnti` |
| Lemma 7.1(iii), no two-cycle | `IST.Driven.no_two_cycle` |
| Lemma 7.1(iii), every periodic point is fixed, every period (v4.76) | `IST.Driven.periodic_point_is_fixed` |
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
| Axiom III.3a, the unbounded regime, a class of its own | `IST.UnboundedRegime` |
| Axiom III.3b, the saturating regime, a class of its own | `IST.SaturatingRegime` |
| Corollary 7.3, a uniform gap advances the state | `IST.Driven.step_advance_of_gap` |
| Corollary 7.3, the orbit crosses in finitely many steps | `IST.Driven.crosses_in_finitely_many_steps` |
| Lemma B.0.1, subcritical spectral radius positivity | `IST.Driven.rho_mem_Ioo_zero_one` |
| Definition 8.1, the CMO decomposition | `IST.CMO.CMODecomposition` |
| Proposition 8.4, environment-dependent self-optimisation | `IST.CMO.prop_8_4` |
| Equation (B.9), comparability falls below the threshold past the bound | `IST.Divergence.comparability_lt_of_gt_windowBound` |
| Proposition B.2, the alignment window is finite | `IST.Divergence.alignment_window_finite` |
| Proposition E.1, quasi-triangle inequality with K = 2 | `IST.qdist_quasi_triangle` |
| Proposition E.1(b), the symmetric term with constant two, from the four inequalities a normed ambient space gives (v4.76) | `IST.symm_part_quasi_triangle_metric`, `IST.symm_part_quasi_triangle_cleared` |
| Proposition E.1(b) in every normed ambient space (v4.76) | `IST.qdistNormed_quasi_triangle`, `IST.qdistNormed` |
| Axiom I.3 as restated in v4.76, in the scalar model | `IST.concreteQDist_forward_complete_on_band` |
| Axiom I.3 as stated until v4.75 fails in the scalar model | `IST.concreteQDist_bounded_forward_cauchy_no_positive_limit` |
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
| Proposition B.0b, for every cone in the saturating regime | `IST.prop_B0b` |
| Proposition B.0 fails under Axiom III.3b | `IST.prop_B0_fails_saturating` |
| Theorem 6(a) in the saturating regime | `IST.ConcreteModels.sat_orbitNorm_tendsto_atTop` |
| — quantitative form | `IST.Driven.eventually_log_increment_lt` |
| Theorem 1(a′), uniqueness on the rising side | `IST.Driven.unique_left` |
| Theorem 1(a′), uniqueness on the falling side | `IST.Driven.unique_right` |
| Theorem 1(a′), at most two fixed points | `IST.Driven.at_most_two_fixed_points` |
| Eq (29), the peak is the critical drive | `IST.Driven.le_peak` |

### The drive on the cone — standard axioms only

| Result | Lean name |
|---|---|
| Definition 3.1 and Axiom II.5, in norm form | `IST.DrivenCone` |
| Definition 3.2, the driven orbit in the cone | `IST.coneDrivenOrbit` |
| Equation (11), one step, at any non-negative drive | `IST.coneDrivenOrbit_norm_succ` |
| Equation (11) at a constant drive: the orbit norm is the scalar driven orbit | `IST.coneDrivenOrbit_norm_eq_drivenOrbit` |
| Zero drive recovers the undriven orbit | `IST.coneDrivenOrbit_zero_eq_orbit` |
| Axiom II.2 as an equation, i ⊛ i = T_i(i) | field `selfApp_eq` of `IST.AxiomGroupII` |
| Scalar model with a drive | `IST.ConcreteModels.scalarDriven` |
| Generative model with a drive | `IST.ConcreteModels.genDriven` |

### Non-vacuity — standard axioms only

A kernel-checked theorem guarantees that its conclusion follows from its
hypotheses, not that the hypotheses can hold together. `NonVacuity.lean`
exhibits, in models that declare no axiom, states satisfying each hypothesis
set of the principal results, and applies the theorems there.

| Result | Lean name |
|---|---|
| Isotropy hypothesis of the bridge, in all three axiom-free models | `IST.NonVacuity.isotropicVia_scalar`, `isotropicVia_iso`, `isotropicVia_gen` |
| Theorem 3, hypotheses jointly satisfiable | `IST.NonVacuity.thm3_hypotheses_satisfiable` |
| Theorem 3, applied in the generative model | `IST.NonVacuity.thm3_nonvacuous` |
| Proposition 6.1, applied in the generative model | `IST.NonVacuity.prop_6_1_nonvacuous` |
| Theorem 3, the fixed-dimension isotropic model cannot witness it | `IST.NonVacuity.thm3_hypothesis_fails_isotropic` |
| Theorem 3, the scalar model cannot witness it | `IST.NonVacuity.thm3_hypothesis_fails_scalar` |
| Section 10.3, the window does not close in the scalar model | `IST.NonVacuity.scalar_forward_comparability_unbounded` |
| Theorem 4, hypotheses jointly satisfiable | `IST.NonVacuity.thm4_hypotheses_satisfiable` |
| Theorem 4, applied in the generative model | `IST.NonVacuity.thm4_nonvacuous` |
| Proposition D.1, applied in the generative model | `IST.NonVacuity.prop_D1_nonvacuous` |
| Theorem 1(a) at positive drive, realised in the cone | `IST.NonVacuity.cone_sustained_level` |

### Necessity of hypotheses — standard axioms only

`Necessity.lean` states, for fourteen hypotheses of the principal results, that
the result with that hypothesis removed, every other hypothesis kept and every
cone quantified, is false, and proves it in a model that declares no axiom.
`audit/RIGOUR.md` cites each as the counterexample for a hypothesis it records
as necessary, and `tools/check_rigour.py` checks, up to definitional unfolding,
that each states the result it cites without exactly that hypothesis.

| Hypothesis | Lean name |
|---|---|
| Theorem 6(a), supercriticality | `IST.Necessity.orbitNorm_tendsto_needs_supercritical` |
| Theorem 6(b), supercriticality | `IST.Necessity.exceeds_any_multiple_needs_supercritical` |
| Theorem 6(c), supercriticality | `IST.Necessity.ratio_tendsto_needs_supercritical` |
| Theorem 6(d), supercriticality | `IST.Necessity.outruns_every_geometric_needs_supercritical` |
| Proposition B.0, supercriticality | `IST.Necessity.superExponential_needs_supercritical` |
| Proposition B.0b, supercriticality | `IST.Necessity.logIncrement_needs_supercritical` |
| Theorem 3, a positive threshold | `IST.Necessity.thm3_needs_positive_threshold` |
| Proposition 6.1, bounded reverse comparability | `IST.Necessity.prop_6_1_needs_bounded_reverse` |
| Theorem 4, two active dimensions | `IST.Necessity.thm4_needs_two_dimensions` |
| Proposition D.1, two active dimensions | `IST.Necessity.prop_D1_needs_two_dimensions` |
| Theorem 1, the unbounded regime | `IST.Necessity.thm1_needs_unbounded_regime` |
| Theorem 6(d), the unbounded regime | `IST.Necessity.outruns_every_geometric_needs_unbounded_regime` |
| Proposition B.0, the unbounded regime | `IST.Necessity.superExponential_needs_unbounded_regime` |
| Theorem 3, bounded comparability | `IST.Necessity.thm3_needs_bounded_comparability` |

### The isotropic sector of Section 9.3 — standard axioms only

`MultiDimModel.lean` formalises the isotropic sector of the model of Section 9.3
exactly as the paper defines it: states with the value `a` on `d` active
dimensions, the l2 norm, and self-application by Equations (53) and (54). Axiom
II.4 forces its spectral radius to be the amplification ratio, which is strictly
increasing in the norm within one dimension count and is not a function of the
norm across dimension counts. The sector violates Axiom III.2 for every
self-action exponent in (0, 1), so it is not a model of the axiom system; the
fixed-dimension isotropic instance `isoMultiDimSAC` is a different construction.

| Result | Lean name |
|---|---|
| Proposition 9.3, the isotropic sector violates Axiom III.2 | `IST.ConcreteModels.section93_violates_axiom_III2` |
| Proposition 9.3, the spectral radius of the isotropic sector | `IST.ConcreteModels.sector93Amp_eq` |
| Proposition 9.3, increasing in the norm within one dimension count | `IST.ConcreteModels.sector93Amp_strictMono_fixed_dim` |
| Proposition 9.3, dimension generation with strict inclusion | `IST.ConcreteModels.sector93_dim_strict_increase` |
| Equation (54), the dimension counts of Section 9.3 | `IST.ConcreteModels.section93_dimension_counts` |
| Equation (55), the growth rate of an isotropic state | `IST.ConcreteModels.isotropic_growth_rate` |
| Section 9.3, the critical value at three dimensions | `IST.ConcreteModels.section93_critical_value` |

### Declared axioms

The development declares one axiom beyond Lean's three, in
`MatrixModel.lean`, and no cited result depends on it. The set of declared
axioms is checked against an allowed list under `lake test`, so an axiom added
anywhere, used or not, fails the build.

An earlier version declared seven further axioms for the general
multi-dimensional model and built a `SelfActingCone` instance and a
`HasDimensionGeneration` instance from them. The axioms were quantified over
every state while holding only on the isotropic sub-cone, and two contradicted
the model's own definitions: componentwise self-application preserves the
support, so it cannot raise the dimension count, and the quasi-distance
depends only on norms, so it cannot separate distinct states of equal norm.
The axioms, the two instances and the three theorems derived from the
dimension axiom have been removed, and the two contradictions are now proved:
`IST.ConcreteModels.multiDim_dim_strict_increase_false` and
`IST.ConcreteModels.multiDim_qdist_eq_zero_iff_false`. Dimension generation
is witnessed by the generative model, which declares nothing.

`MatrixModel.lean` declares one further axiom, `norm_trajectory`, a
spectral-mapping fact not developed here. No result in the table above depends
on it. Until v4.75 it declared two more. `uhlmannFidelity`, standing for the
fidelity of Equation (65), was an uninterpreted constant; it is now defined by
the formula. `matrix_invisibility` asserted Equation (66) as printed until
v4.75, that the fidelity of a fixed bounded state with the iterates of a
supercritical one tends to zero. The stepwise reading of v4.76 found that false
for the fidelity of Equation (65): the limit is sqrt(<v, B v> / tr B) > 0
(`verification/verify_proof_reading.py`). Over an uninterpreted constant the
axiom constrained nothing; over the defined fidelity it would be false, so it
was removed.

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

**Consistency** is witnessed by typechecked instances. The fixed-dimension
isotropic instance discharges every field without a declared axiom, so
`axioms_consistent_isotropic` establishes satisfiability outright rather than
relative to further assumptions; its axiom report is the standard three. The
generative instance `genSAC` is a third witness, and the only one that also
satisfies dimension generation; its axiom report is the standard three too.
The isotropic sector of the paper's Section 9.3 is not a witness: it violates
Axiom III.2 across dimension counts (`section93_violates_axiom_III2`).

**Non-triviality** is witnessed by explicit states in the power-law model at
exponent one half, where the critical drive is 4/27 and the ceiling is 4/9. The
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

## The growth-rate regime

Axiom III.3 is a dichotomy: the instantaneous growth rate either diverges
(III.3a) or increases to a finite limit (III.3b), and the paper labels each
result with the regime it needs. Until v4.75 the unbounded branch was a field of
`AxiomGroupIII`, so every result stated for a `SelfActingCone` assumed it,
including Theorems 1 to 4 and parts (a) to (c) of Theorem 6, which Section
11.1.1 of the paper states in both regimes. Part (a) of Theorem 6 was also
proved through Proposition B.0, which needs the unbounded regime.

The unbounded branch is now the class `IST.UnboundedRegime`. A result stated for
a `SelfActingCone` alone holds in both regimes; the results that need the
unbounded one (`IST.Divergence.prop_B0`, Stage 3 of the cascade,
`IST.Explosion.outruns_every_geometric` and `IST.thm1_undriven_supercritical`)
carry `[UnboundedRegime I]`, and `SignatureReport.lean` pins it in their
statements. Theorem 6(a) is proved from the geometric lower bound of
`IST.Cascade.orbitNorm_tendsto_atTop`, which does not use the regime. The
scalar, generative and fixed-dimension isotropic models are in the unbounded
regime and supply the class separately.

The saturating branch is the class `IST.SaturatingRegime`, which carries the
saturation value `lambdaMax`, and `IST.regimes_exclusive_cone` shows no cone
satisfies both. `IST/ConcreteModels/SaturatingModel.lean` builds a cone in that
regime: the scalar model's cone, quasi-metric and comparability with the
self-action `exp(lam (x - 1)/(x + 1))`. In it Theorem 6(a) holds
(`sat_orbitNorm_tendsto_atTop`), Proposition B.0b holds with rate `lam`
(`IST.prop_B0b`, `sat_prop_B0b`), and the conclusion of Proposition B.0 fails
(`IST.prop_B0_fails_saturating`, `sat_not_superExponential`), so B.0's regime
hypothesis cannot be dropped. Until this model existed, Proposition 9.6 showed
the saturating regime inhabited for a growth rate on the reals, not for a cone,
and the results proved in both regimes were applied in the unbounded one only.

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

That reduction was proved at drive zero only, while most of the results it was
said to ground are stated at a positive drive. `IST.DrivenCone` now encodes
Definition 3.1 and Axiom II.5 in norm form, and
`IST.coneDrivenOrbit_norm_eq_drivenOrbit` proves Equation (11) at every
non-negative drive. `tools/depgraph.py` accepts only the bridges listed in
`BRIDGE_EQUATIONS`, which are the general-drive ones: a shared-object test
cannot see what drive a result uses, and an earlier version derived bridges
from shared objects alone, which let any declaration mentioning `drivenMap`
serve as one. The bridges' generality is pinned in `SignatureReport.lean`, and
`IST.NonVacuity.cone_sustained_level` applies the bridge at a positive drive, so
restricting it to drive zero would also break the build.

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

The dimension-generation instance of the generative model is named
`IST.ConcreteModels.genDimGen` rather than left to the elaborator, so that it
can be cited and its footprint pinned.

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

Every pinned declaration now depends on Lean's three axioms only. The two
declarations that depended on the withdrawn multi-dimensional axioms have been
removed; what replaced them is pinned with the rest.

Note that `AxiomReport.lean` is not imported by `IST.lean` and so is not built
by `lake build`. Continuous integration runs `lake build`, `lake test`,
`lake lint` and `lake env lean AxiomReport.lean`; none alone is sufficient.
