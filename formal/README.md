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
| Theorem 5, threshold form only | `IST.CMO.thm5_developmental_sequence` |
| Proposition B.0, super-exponential divergence | `IST.Divergence.prop_B0` |
| Proposition D.1, unconstrained degrees of freedom | `IST.prop_D1` |
| Proposition 6.1, structural invisibility | `IST.prop_6_1` |
| Propositions 8.1, 8.2, 8.5, Corollary 8.1 | `IST.CMO.prop_8_1`, `prop_8_2`, `prop_8_5`, `cor_8_1` |
| Quasi-metric: positive definiteness, quasi-triangle with K = 2, asymmetry | `IST.qdist_pos_def`, `IST.qdist_quasi_triangle`, `IST.qdist_asymmetric` |
| Unitary evolution excludes superlinear amplification | `IST.unitary_incompatible_with_superlinear` |
| Scalar model instance | `IST.ConcreteModels.scalarSAC` |
| Isotropic multi-dimensional model instance | `IST.ConcreteModels.isoMultiDimSAC` |

### v4.6 driven dynamics — standard axioms only

| Result | Lean name |
|---|---|
| Definition 3.2, driven orbit | `IST.Driven.drivenOrbit` |
| Driven map strictly increasing | `IST.Driven.drivenMap_lt_of_lt` |
| Lemma 7.1(i), increasing and decreasing cases | `IST.Driven.drivenOrbit_strictMono`, `drivenOrbit_strictAnti` |
| Lemma 7.1(iii), no two-cycle | `IST.Driven.no_two_cycle` |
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

`cmo_no_model_no_opt`, formerly `prop_8_2`, states that a vanishing
self-modelling norm forces a vanishing self-optimisation norm. Its proof is the
projection of the `no_model_no_opt` field of `CMODecomposition`, so it records
an assumption rather than deriving a conclusion — and that assumption is the
vanishing condition the paper's Proposition 8.2 and Appendix F show to be
false. Under selection, undirected self-modification has strictly positive
expected gain at every dimension.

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

`thm5_developmental_sequence` is likewise a projection of a structure field. It
formalises the threshold form of the developmental sequence, not the efficiency
form in which Theorem 5(iii') is stated in the paper.

A declaration free of `sorry` is a complete proof of what it states, given the
hypotheses it names. It is not evidence that those hypotheses hold, nor that the
statement is the one the paper intends. These four are the cases where the two
came apart.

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

Lemma 7.1(ii); the finite bound of Proposition B.1b(i), of which only the
per-step form is formalised; and Proposition 8.2 in its corrected efficiency
form. The last of these involves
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
