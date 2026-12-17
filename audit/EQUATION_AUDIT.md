# Equation-level audit

*A record of what has been checked in this paper, by what means, and what has
not. Started after Equation (B.9) was found to be misstated; the audit exists
because that error survived every check then in place.*

Paper: started on `paper/intelligence_space_v4_71.docx`, current through v4.75
Development: started at tag `v4.71`
Audit scripts: `audit/`

The passes below are a record and keep the equation numbers of the version in
which each was made. The coverage table that follows is current, and is the part
a script checks.

---

## Why this document exists

Equation (B.9) was wrong. The intermediate step of its own proof was right, and
the transcription into the displayed equation inverted a fraction and moved a
term across it, leaving a formula that returns no value at the paper's own
parameters and carries no dependence on the quantity the tables of Section 10.3
vary. A Lean declaration was listed against it; that declaration established
only that a certain real expression is exceeded by some natural number.

Five checks were in place when this happened. The build had no incomplete
proofs; the axiom footprints were pinned and clean; every Lean name in the
paper resolved; the dependency audit reported the declaration as deliberately
abstract with a stated reason; the signatures were pinned. All five passed.

The error was found by computing a figure.

The lesson is that checks at the level of *numbered results* do not reach the
level of *displayed equations*. A result can be formalised while an equation
stated in its vicinity is wrong, and the correspondence appendix will not
notice, because it maps results to declarations rather than equations to
anything.

This audit therefore works at the level of equations.

---

---

## Method

Every numbered display equation is extracted from the document with the prose
around it. Each is then placed in one of four classes.

**Definition or axiom.** The equation introduces notation or states an
assumption. There is nothing to verify; what matters is that it is used
consistently, which is a separate question.

**Machine-checked.** A Lean declaration states this equation's content, and the
correspondence has been read rather than inferred from the name. Reading it is
the point: (B.9) had a declaration whose name matched and whose content did
not.

**Numerically verified.** A script in `verification/` reproduces the equation's
content, or the equation is arithmetic that has been checked directly.

**Neither.** The equation appears in prose, is derived by hand, and has not
been checked by any mechanism. This is the surface where errors of the (B.9)
kind can survive.

---

---

## Coverage, one row per displayed equation

Until v4.75 this document asserted its coverage as counts: ninety-two numbered
equations, fifty checked, none unchecked. Only thirty-nine labels appeared in
it; the rest were covered by sentences about groups, and ninety-two was itself
wrong, because the extractor took four rows of the notation table for displayed
equations. A count that is asserted rather than itemised cannot be checked.

The table below has one row per displayed equation of the current paper, in
the paper's order, with the section it sits in, its class, the declarations
that encode or establish it, and the evidence. The classes are those of the
Method section, with the class "neither" now empty and the remaining two
distinguished: **axiom** (an axiom, or a field the development assumes, which is
encoded but not derived), **definition**, **machine-checked**, **numerical**
(recomputed by `verification/audit_arithmetic.py`, whose check labels the row
names), and **read** (checked by reading, in the pass the row names).

`audit/tools/equation_coverage.py` checks the table against the paper, against
its own classes and against the compiled development: one row per displayed
equation and no row for anything else; no display that numbers only an
end-of-proof mark; every declaration named resolves; every numerical check
named is printed as passed; every read row names a pass of this document; and
every equation the Lean sources cite is listed against the code that cites it,
which is what exposed the Lean documentation still using the numbering of v4.7.

<!-- coverage:begin -->
| equation | section | class | declarations | evidence |
|---|---|---|---|---|
| (1) | 2 | axiom | `IST.QuasiMetricSpace.qdist_triangle`, `IST.QuasiMetricSpace`, `IST.AxiomGroupI` | Axiom I.1, the quasi-triangle inequality, a field of the quasi-metric class |
| (2) | 2 | axiom | `IST.QuasiMetricSpace.qdist`, `IST.QuasiMetricSpace`, `IST.AxiomGroupI` | Axiom I.2, the quasi-metric as a field |
| (3) | 2 | axiom | `IST.QuasiMetricSpace.isAsymmetric`, `IST.QuasiMetricSpace`, `IST.AxiomGroupI` | Axiom I.2(c); `isAsymmetric` names the property, which the axiom asserts only in general |
| (4) | 2 | definition | `IST.concreteQDist`, `IST.qdistNormed`, `IST.symm_part_quasi_triangle_cleared`, `IST.symm_part_quasi_triangle_metric`, `IST.qdistNormed_quasi_triangle`, `IST.AxiomGroupI`, `IST.ConcreteModels.scalarSAC` | the concrete quasi-metric; Appendix E verifies it, and the scalar model uses it |
| (5) | 3 | axiom | `IST.AxiomGroupII.T`, `IST.AxiomGroupII` | Axiom II.1 |
| (6) | 3 | definition | `IST.orbit`, `IST.AxiomGroupII` | the self-improvement orbit |
| (7) | 3 | axiom | `IST.AxiomGroupII.opNorm_strictMono`, `IST.AxiomGroupII` | Axiom II.3 |
| (8) | 3 | axiom | `IST.AxiomGroupII.spectral_attainment`, `IST.AxiomGroupII`, `IST.Cascade.selfApp_norm_gt` | Axiom II.4; `selfApp_norm_gt` is its first consequence |
| (9) | 3 | axiom | `IST.DrivenCone.norm_drive` | Axiom II.5, in norm form |
| (10) | 3 | definition | `IST.coneDrivenOrbit` | Definition 3.2 |
| (11) | 3 | machine-checked | `IST.orbitNorm_eq_drivenOrbit`, `IST.orbitNorm_succ_eq_drivenMap`, `IST.coneDrivenOrbit_norm_succ`, `IST.coneDrivenOrbit_norm_eq_drivenOrbit`, `IST.Driven.drivenMap`, `IST.NonVacuity.cone_sustained_level` | the scalar reduction, at zero and at any non-negative drive; the bridge equation of the grounding audit |
| (12) | 4.1 | axiom | `IST.AxiomGroupIII.supercritical`, `IST.Cascade.rho_n_gt_one`, `IST.Cascade.selfApp_norm_gt` | Axiom III.1 |
| (13) | 4.2 | definition | `IST.growthRate` | the instantaneous growth rate |
| (14) | 4.2 | axiom | `IST.UnboundedRegime`, `IST.Cascade.growthRate_n_tendsto_atTop` | Axiom III.3a, a class of its own since v4.75 so that results not needing it hold in both regimes |
| (15) | 4.2 | definition | — | not encoded: a remark contrasting the classical exponent, which is infinite here; no result uses it |
| (16) | 4.3 | read | — | Fourth pass, Stage 0 of the cascade: the ratio is bounded, not preserved; corrected |
| (17) | 5 | axiom | `IST.AxiomGroupIV.comp` | Axiom IV.1, the functional |
| (18) | 5 | axiom | `IST.AxiomGroupIV.comp_nonneg` | Axiom IV.1(a) |
| (19) | 5 | axiom | `IST.AxiomGroupIV.comp_pos_diag` | Axiom IV.1(b) |
| (20) | 5 | axiom | `IST.AxiomGroupIV.comp_asymmetry` | Axiom IV.2 |
| (21) | 5 | axiom | `IST.AxiomGroupIV.comp_compat` | Axiom IV.3 |
| (22) | 6.1 | axiom | `IST.HasDimensionGeneration`, `IST.HasDimensionGeneration.dim_nondecreasing`, `IST.HasDimensionGeneration.dim_strict_increase`, `IST.ConcreteModels.genDimGen`, `IST.ConcreteModels.sector93_dim_strict_increase` | dimension generation, a class outside Axiom Groups I to IV; satisfied by the generative model and by the isotropic sector of Section 9.3 |
| (23) | 6.1 | axiom | `IST.HasDimensionGeneration`, `IST.HasDimensionGeneration.dim_growth_unbounded`, `IST.ConcreteModels.genDimGen` | the growth bound, in the form the proofs use: the count exceeds every bound |
| (24) | 6.2 | definition | `IST.hierarchyLevel` | the cumulative hierarchy |
| (25) | 6.2 | definition | `IST.hierarchyLimit` | the direct limit |
| (26) | 6.3 | machine-checked | `IST.invisibility_inequality` | Proposition 6.1, the inequality |
| (27) | 6.3 | machine-checked | `IST.prop_6_1` | Proposition 6.1, as a limit, under the bounded-reverse hypothesis |
| (28) | 7.1 | definition | `IST.Driven.psi`, `IST.NonTrivial.psi_at_one_sixteenth` | the sustainment function |
| (29) | 7.1 | definition | `IST.Driven.le_peak` | the critical drive; `le_peak` shows it is the peak in the unimodal case |
| (30) | 7.1 | numerical | `IST.Driven.powerLaw_ceiling_mem_Ioo` | audit_arithmetic.py `(30)`, `(30) a->0`; the declaration places the ceiling in (1/e, 1) without computing it |
| (31) | 7.1 | numerical | — | audit_arithmetic.py `(B.8), (31)` |
| (32) | 7.1 | definition | `IST.Divergence.agiNorm` | the relative excess; the entry norm `i_c (1 + eps0)` is `agiNorm` at step zero |
| (33) | 7.2 | read | — | Fourth pass, the predicted distribution: contradicted Theorems 1 and 2; restated to follow from them |
| (34) | 8.1 | definition | `IST.CMO.CMODecomposition` | the self-optimization operator, a component of the decomposition |
| (35) | 8.3 | machine-checked | `IST.thm3_finite_alignment_window`, `IST.alignment_window_finite`, `IST.NonVacuity.scalar_forward_comparability_unbounded` | Theorem 3: the window is finite under its hypotheses, and in the scalar model it never closes because the hypothesis fails |
| (36) | 8.3 | definition | `IST.comparability_phi_decay` | the norm ratio, the argument of the gauge function in `comparability_phi_decay` |
| (37) | 8.3 | machine-checked | `IST.comparability_phi_decay` | the limit itself |
| (38) | 8.4 | machine-checked | `IST.thm4_dimensional_impossibility`, `IST.prop_D1` | Theorem 4 states unboundedness; `prop_D1` states the limit |
| (39) | 8.5 | read | — | Sixth pass, the uniqueness claim of Section 8.5: the condition is necessary, not shown sufficient |
| (40) | 8.6 | definition | `IST.CMO.CMODecomposition` | Definition 8.1 |
| (41) | 8.6 | axiom | `IST.CMO.CMODecomposition.spectralRadius_eq` | a field of the decomposition; assumed, not derived |
| (42) | 8.6 | read | — | Third pass, the remaining structural equations: the improvement loop, read against its use |
| (43) | 8.7 | definition | `IST.CMO.deceptionThreshold` | Definition 8.2 |
| (44) | 8.7 | read | — | Third pass, the remaining structural equations: the observational gauge, read against its use |
| (45) | 8.7 | definition | `IST.CMO.max_lt_of_both_lt` | the safety window; the declaration proves the ordering of its thresholds, max(c_D, c_M) < i_c |
| (46) | 8.7 | read | `IST.CMO.max_lt_of_both_lt` | Eighth pass, Equation (46): since v4.76 an ordering in time under a stated assumption, no longer a comparison of durations; the declaration proves only the ordering of thresholds |
| (47) | 9.1 | definition | `IST.ConcreteModels.scalarSAC` | Definition 9.1, the self-action of the scalar model |
| (48) | 9.1 | definition | `IST.ConcreteModels.scalarSAC` | the comparability functional of the scalar model |
| (49) | 9.2 | numerical | `IST.ConcreteModels.scalarSAC` | audit_arithmetic.py `(49), (50)` |
| (50) | 9.2 | machine-checked | `IST.ConcreteModels.scalarSAC` | the `comp_asymmetry` field of the instance proves the identity; also recomputed as (49), (50) and (50) b->0 |
| (51) | 9.3 | definition | `IST.ConcreteModels.MultiDimState` | the state space of the componentwise model |
| (52) | 9.3 | definition | `IST.ConcreteModels.multiDimT` | the componentwise model has no instance; two axioms an earlier version declared for it are refuted in the module |
| (53) | 9.3 | definition | `IST.ConcreteModels.sector93SelfApp` | the self-application of the isotropic sector |
| (54) | 9.3 | machine-checked | `IST.ConcreteModels.dimRecurrence`, `IST.ConcreteModels.two_mul_dimRecurrence_one`, `IST.ConcreteModels.section93_dimension_counts`, `IST.ConcreteModels.genT`, `IST.ConcreteModels.sector93SelfApp` | the recurrence and its closed form; the counts 3, 6, 21, 231, 26796 by evaluation |
| (55) | 9.3 | machine-checked | `IST.ConcreteModels.isotropic_growth_rate` | the growth rate of an isotropic state |
| (56) | 9.4 | definition | `IST.ConcreteModels.PosDef` | the matrix state space |
| (57) | 9.4 | definition | `IST.ConcreteModels.maxEigenvalue` | the gauge function of the matrix model |
| (58) | 9.4 | definition | `IST.ConcreteModels.matrixPower` | the matrix power, by continuous functional calculus |
| (59) | 9.4 | definition | `IST.ConcreteModels.congruenceAction` | the congruence action |
| (60) | 9.4 | machine-checked | `IST.ConcreteModels.selfApp_eq` | self-application of the matrix model |
| (61) | 9.4 | machine-checked | `IST.ConcreteModels.iterate_eq` | the iterates of the matrix model |
| (62) | 9.4 | numerical | `IST.ConcreteModels.norm_trajectory` | audit_arithmetic.py `(62)`; in the development a declared axiom of the matrix model, which no cited result uses |
| (63) | 9.4 | definition | `IST.ConcreteModels.congruenceOpNorm`, `IST.ConcreteModels.opNorm_eq` | the operator norm is defined as mu_max(A)^alpha, so `opNorm_eq` holds by `rfl` and the supremum is not computed |
| (64) | 9.4 | machine-checked | `IST.ConcreteModels.critical_surface` | the critical surface, given the operator norm of (63) |
| (65) | 9.4 | definition | `IST.ConcreteModels.uhlmannFidelity` | defined by the formula through the functional-calculus square root; an uninterpreted constant until v4.75 |
| (66) | 9.4 | read | `IST.ConcreteModels.uhlmannFidelity` | Eighth pass, the matrix model: the limit is sqrt(<v, Bv>/tr B), not zero, recomputed in verify_proof_reading.py; the declared axiom asserting the former form was removed |
| (B.1) | B.0 | machine-checked | `IST.Divergence.spectral_chain`, `IST.Cascade.rho_n_strictly_increasing` | the spectral chain |
| (B.2) | B.0 | definition | `IST.Divergence.orbitNorm_product` | the growth rate along the orbit; `orbitNorm_product` is the product form it enters |
| (B.3) | B.0 | machine-checked | `IST.Divergence.telescoping_bound` | the telescoping bound; also recomputed as (B.3) |
| (B.4) | B.1 | definition | `IST.Divergence.prop_B1` | a hypothesis of Proposition B.1 |
| (B.5) | B.1 | definition | `IST.Divergence.prop_B1` | the power-law hypothesis of Proposition B.1 |
| (B.6) | B.1 | machine-checked | `IST.Divergence.prop_B1` | Proposition B.1; also recomputed as (B.6)/(B.7) |
| (B.7) | B.1 | machine-checked | `IST.Divergence.ratio_induction_step` | the induction step |
| (B.8) | B.1 | machine-checked | `IST.Divergence.separation_time` | the separation time; also recomputed as (B.8), (31) |
| (B.9) | B.2 | machine-checked | `IST.Divergence.comparability_lt_of_gt_windowBound`, `IST.Divergence.windowBound` | past the bound the comparability is below the threshold; the hypotheses include beta > 0 and an entry norm above one |
| (B.10) | B.2 | definition | `IST.Divergence.comparability`, `IST.Divergence.agiNorm` | the right-hand side is the definition `comparability`; the inequality from Proposition 6.1 is not stated in Lean |
| (B.11) | B.2 | machine-checked | `IST.Divergence.comparability_lt_of_gt_windowBound` | in inequality form: the proof runs the equation solved in (B.11) in the direction that yields the conclusion |
| (C.1) | C | definition | `IST.hierarchyLevel` | the directed system of hierarchy levels |
| (C.2) | C | machine-checked | `IST.selfApp_in_next_level` | self-action maps a level into the next |
| (D.1) | D | definition | `IST.unconstrainedDoF`, `IST.prop_D1` | the unconstrained degrees of freedom; `prop_D1` proves they diverge |
| (D.2) | D | machine-checked | `IST.dimension_ratio_tendsto_zero` | the ratio tends to zero, from Proposition D.1; added in v4.75 |
| (E.1) | E | definition | `IST.concreteQDist` | the concrete quasi-metric of Eq (4) |
| (E.2) | E | machine-checked | `IST.symm_part_quasi_triangle_metric`, `IST.symm_part_quasi_triangle_cleared`, `IST.qdistNormed_quasi_triangle`, `IST.qdistNormed`, `IST.qdist_quasi_triangle` | the symmetric term with constant two in every normed ambient space, and the whole quasi-metric with K = 2; until v4.75 the display carried the quasi-norm constant and was derived in the wrong direction |
| (F.1) | F.1 | axiom | `IST.CMO.CMODecomposition.normM_le_normC_pi`, `IST.CMO.CMODecomposition.pi_self_norm`, `IST.CMO.prop_8_1` | a field of the decomposition; `prop_8_1` projects it and derives nothing |
| (F.2) | F.1 | read | — | Fifth pass, Proposition 8.2: the second-order term reaches two fifths and is not controlled; corrected |
| (F.3) | F.2 | definition | `IST.CMO.prop_8_4` | the parameter-tier norm of Proposition 8.4 |
| (F.4) | F.2 | definition | `IST.CMO.prop_8_4` | the permission threshold of Proposition 8.4 |
<!-- coverage:end -->

Building the table found three things the counts had hidden. Display (F.1)
numbered only an end-of-proof mark, while the bound its proof establishes stood
inline in the sentence above it; the bound is now the display. Equation (63)
holds in the development by definition: the operator norm of the matrix model
is defined to be the value the paper computes, so the declaration listed
against it checks nothing about the supremum. And (65) and (66) concern an
uninterpreted constant declared as an axiom, so the decay of (66) is assumed of
a quantity the development never defines. The last two are recorded as they
are; the matrix model is used by no cited result.

---

---

## First pass: the arithmetic

### Arithmetic verified directly

Each of these was recomputed from the definitions in the paper, independently
of any earlier script.

| Equation | Content | Result |
|---|---|---|
| (30) | ceiling equals `i_c (1+α)^(−1/α)` | agrees with the numerical maximum of the sustainment function over nine parameter pairs |
| (31) | separation time `∼ C ln(ln M / ln(1+ε))` | same expression as (B.8) |
| (49) | comparability functional `⟨⟨i,j⟩⟩ = i^((1+β)/2) j^((1−β)/2)` | consistent with (50) |
| (50) | `⟨⟨i,j⟩⟩ = ⟨⟨j,i⟩⟩ (i/j)^β`, so `φ(r) = r^β` | ratio equals `(i/j)^β` exactly, on four parameter pairs |
| (54) | `d_{n+1} = d_n + C(d_n,2) = d_n(d_n+1)/2` | the two forms agree exactly for four starting dimensions over five steps |
| (60) | `A^{α/2} A A^{α/2} = A^{1+α}` | holds on six random symmetric positive definite matrices |
| (61) | `A^{⊛n} = A^{(1+α)^n}` | iterated self-action agrees with the closed form |
| (62) | spectral radius is `μ_max(A)^{(1+α)^n}` | agrees to nine significant figures |
| (B.3) | telescoping sum of `(n−N)` copies of `ln c` | exact |
| (B.6), (B.7) | `R_{n+1} = R_n^{1+α}`, so `R_n = (1+ε)^{(1+α)^n}` | iterated agrees with closed form to twelve places |
| (B.8) | separation time `τ = ln(ln M / ln(1+ε)) / ln(1+α)` | substituting τ returns the target ratio exactly |

### A consequence for a figure

Equation (50) settles a question the figures raised. Axiom IV.2 makes `φ`
strictly increasing, and (50) identifies it as `r^β` with `β > 0`. An earlier
draft of Figure 1(b) plotted `r^{−1}`, which is decreasing, and therefore
showed the asymmetry running the wrong way: it suggested that the more capable
agent comprehends the less capable one *worse*. The figure was corrected before
publication; the equation is what settled which direction is right.

### Corrected in this pass

| Equation | What was wrong |
|---|---|
| (B.9) | fraction inverted and a term moved across it; no value at the paper's own parameters; no dependence on the initial excess, which the tables of Section 10.3 vary. Replaced by the form derived from the paper's own intermediate step, which reproduces those tables. |

---

---

## Second pass: the limit and convergence statements

Eight equations were read against the Lean declarations attached to them. Three
findings, two of them substantive.

### The reverse comparability, Section 6.3

The paragraph after Equation (27) said the reverse comparability *remains
bounded away from zero*. The hypothesis paragraph directly above it says the
argument requires that quantity to be *bounded above*. They concern the same
quantity and point in opposite directions.

The proof needs the upper bound: comparability in the two directions differs by
the factor `φ`, and driving that factor to zero forces the product to zero only
if the other factor does not grow without limit. The Lean statement of
Proposition 6.1 carries the upper bound, `∃ M > 0, ∀ n, comp (j n) i ≤ M`, and
so does the hypothesis paragraph, which was added when the same gap was found
in Theorem 3. The sentence after Equation (27) was left over from before that
addition and has been replaced.

### Quantifiers in Theorems 3 and 4

| | paper | Lean |
|---|---|---|
| Eq (37) | `φ(‖i_H‖/‖i_AGI^⊛n‖) → 0` | `∀ θ > 0, ∃ N, comp iH (orbit N) < θ` |
| Eq (38) | `K(i_AGI^⊛n) − K(i_H) → ∞` | `∀ M, ∃ N, count (orbit N) − count iH > M` |

The Lean statements say every threshold is eventually crossed. The displayed
equations say the sequences converge. The two agree when the sequences are
monotone, and they are, but the monotonicity comes from Proposition B.0 and
from the construction of the dimension count rather than from the checked
statements. A note recording this now appears in Section 8.3.

This is the same shape as the (B.9) failure and a milder instance of it: the
formal statement is weaker than the displayed equation, and the correspondence
appendix, which maps results to declarations, does not show the difference.

### Super-exponential growth

`SuperExponentialGrowth seq` unfolds to `∀ c > 1, ∃ N, ∀ n > N, seq n > c ^ n`,
which is growth faster than any geometric sequence. That is what Proposition
B.0 claims and what the surrounding text says; the doubly exponential rate
appears only in the power-law model of Proposition B.1, and the paper keeps the
two apart. No discrepancy.

### Resolved in v4.75

Equation (D.2) writes the dimension ratio tending to zero. The Lean counterpart
established that the difference diverges, and the equivalence with the observer's
count fixed was neither formalised nor stated. `IST.dimension_ratio_tendsto_zero`
now derives the ratio from Proposition D.1 itself, and (D.2) is machine-checked.

---

---

## Third pass: the structural definitions

Eight equations that introduce structures rather than assert facts. What
matters for these is not arithmetic but whether the definition supports the use
made of it. Two findings, one of them a step that does not follow.

### The safety window comparison, Equations (45) and (46)

Equation (45) defines the safety window as the interval from the present to the
first time the capability exceeds the larger of the deception and self-modelling
thresholds. Equation (46) asserted that this window is shorter than the
alignment window, on the ground that both thresholds lie below the critical
capability.

That does not follow. The alignment window of Theorem 3 is measured from the
crossing of criticality; the safety window ends before the crossing. The two
intervals are consecutive and disjoint, and an ordering in time is not an
ordering in duration. A system could take a thousand steps to reach the
deception threshold and lose comprehension five steps after crossing, and every
premise would hold while the conclusion failed.

What does follow, and is the point being made, is that the safety window has
already closed when the alignment window opens. The text now says that, and
records that the relative durations depend on quantities the paper does not
relate: time to the deception threshold depends on the drive, survival of
comprehension after crossing depends on the excess at crossing.

The same sentence appeared twice, in Section 8.7 and in Appendix F, and both
have been corrected.

### The CMO composition, Equation (40)

The decomposition is written as a composition of three operators, and the
domains given for them did not compose: compression was said to map
environmental data to internal representations and self-modelling to map the
system's state to a representation of itself, so the output of the first was
not the input of the second.

Nothing caught this because the composition is not formalised. The Lean
structure carries three norms rather than three operators, and Proposition 8.1,
which bounds the self-modelling norm by the compression norm times a
projection, is a statement about norms. The wording has been adjusted so that
each component receives what the previous one produces, which is what
Proposition 8.1 already assumes.

### The remaining structural equations

Equations (34), (42), (43) and (44) define the self-optimization operator, the
improvement loop, the deception threshold and the observational gauge. Each was
read against its use and no discrepancy was found. The deception threshold is
defined qualitatively, which the paper already flags in the remark on Corollary
8.1 as the weakest link in that chain.

---

---

## Fourth pass: the remainder

Fourteen equations. Two findings, one of them a claim that contradicts a
theorem two pages earlier in the same paper.

### The predicted distribution, Equation (33)

Section 7.2 said the subcritical regime has a unique absorbing boundary at norm
zero, so subcritical mass concentrates near the origin. Theorem 1, established
in the preceding section, has driven subcritical orbits converging to the
sustained level the drive supports, and Theorem 2 bounds that level by the
ceiling, four ninths of the critical capability in the power-law model. Only
undriven orbits go to the origin.

The prediction has been restated to follow from those two results: subcritical
mass concentrates on the interval from zero to the ceiling, and the interval
from the ceiling to the critical capability is empty in the steady state. That
emptiness is a sharper prediction than the original and is the observable
content of Theorem 2, which is what the section was reaching for.

### Stage 0 of the cascade, Equation (16)

The baseline case, a fixed external operator, was said to preserve the ratio of
norms between any two states. It does not. The operator that doubles one
coordinate and fixes another takes two unit states from ratio one to ratio
sixteen in four steps.

What the argument needs is weaker and true: the ratio stays bounded rather than
diverging, so no state pulls away from another without limit. That is the
contrast with the self-acting case, where the ratio diverges doubly
exponentially. The sentence appeared twice in the setup of Stage 0 and both
have been corrected.

### The rest

Equations (10), (32), (55), (B.4), (B.5), (C.1), (D.1), (F.1), (F.4) and (F.5)
were read against their surroundings. They are definitions, model verifications
carried out explicitly in Section 9, or statements of the propositions proved
immediately below them. No discrepancy was found.

---

---

## Fifth pass: the prose proofs

Forty-one proofs, two thousand seven hundred words. Six of them account for
more than half of that, and those six were read first, step by step, each
inference written out as a claim with its premises named so that a missing
premise would show.

Two findings.

### Theorem 1, the exclusion of a bounded orbit above criticality

The proof said a bounded increasing orbit would converge to a fixed point at
which the spectral radius equals one, which is the critical capability, and
that a sequence increasing from above cannot converge there.

The spectral radius equals one at a fixed point of the *undriven* map. Under a
drive, a fixed point satisfies `rho(L) = 1 - eps/L`, strictly below one. At
drive five hundredths in the power-law model the fixed point sits at 0.0676
with spectral radius 0.26.

The conclusion holds: a spectral radius below one places the level below the
critical capability, since the radius is increasing and reaches one there. The
reason given held only for the undriven case, and the proof now gives the one
that covers both.

### Proposition 8.2, the role of the step-size restriction

The proof said the restriction on the step size ensures the second-order term
does not dominate over the accepted set. The first-order term falls off as the
inverse square root of the dimension; the second-order term does not depend on
the dimension. At a fixed step size the second-order share therefore rises with
dimension.

At the three dimensions the proposition tabulates it is four thousandths, four
hundredths and two fifths. The last is not a small correction, and it is
precisely what separates the tabulated value at one hundred thousand dimensions
from the first-order prediction: 2.058 millionths against 2.523.

The tabulated numbers are right. Simulation reproduces the first two to within
two parts in a thousand, and the exact expectation of the absolute cosine
accounts for all three. What was wrong was the sentence describing why the step
size is restricted.

### The remaining proofs

Theorem 2, Proposition 8.3 and Proposition B.1b were read in full; the shorter
proofs were read against the statements they establish. No further discrepancy
was found. Theorem 2's proof already carries the correction made when the
formal development exposed the missing right-neighbourhood step, and says so.

---

---

## Sixth pass: the interpretive claims

Sections 7.3, 10 and 11 read the framework against the world. None of that is
derivable, and the audit could only ask whether each passage marks its own
status. Section 7.3 marks its status at the head, in a paragraph that says
plainly that what follows is not among the results. Section 10's predictions
are individually labelled by how testable they are. Section 11.3 groups its
items by what would take to discharge them.

Two claims elsewhere were not marked, and both were stronger than the results
they rested on.

### The uniqueness claim, Section 8.5

The text said the framework implies that maintaining the observer within the
system's level is *the only* structurally stable safety strategy.

That contradicts the standing note added after Theorem 4, which says a
constraint mechanism expanding with the system is outside the theorem's scope
and that constructing one is a research programme the theorem does not
foreclose. Theorem 4 rules out fixed-dimensional constraints imposed after the
fact; it does not enumerate the alternatives. The claim now says that one
strategy is structurally stable and that the framework does not establish it is
the only one.

The contradiction was created by the note, in the sense that the note is what
made it visible. Before it, the two passages were separated by twenty pages and
nothing connected them.

### The safety window comparison, a third time

Section 8.7 said the actual safety window is shorter than the alignment window
of Theorem 3. This is the error corrected at Equations (45) and (46) appearing
in a third place: the windows are measured from different origins, so their
order in time is not an order in duration. Corrected in the same terms.

That the same mistaken inference occurred three times in one paper is worth
recording. It is the kind of claim that reads as obvious and is not, and
correcting it in one place does not find the others.

--- Sections 7.3, 10 and 11 read the framework
against the world: what the growth regimes would mean, what would count as
measuring the parameter, what the results imply for how alignment work should
be sequenced. None of that is derivable and none of it has been audited here.
What can be done is to check that each such passage marks its own status, which
Section 7.3 does explicitly and the others do less consistently.

---

---

## Seventh pass: the verification scripts themselves

Sixteen scripts sit in `verification/`. They were written across several
revisions and none had been re-run as a set. Running them was the seventh
channel, and it produced the tenth finding.

Fifteen ran. One, `verify_cmo_gauge.py`, crashed on a division by zero and had
been crashing on every run since it was written. It sat in the directory
looking like a guarantee and providing none.

The crash hid two further problems.

**Its assertion pointed the wrong way.** Section P4 searched for the
quasi-triangle constant of the CMO realisation and asserted that the constant is
finite and below three. Proposition 8.3, the gauge trilemma, says that under
isotropy and CMO criticality the distance of Equation (4) does *not* satisfy the
quasi-triangle inequality with a finite constant on that cone. The script was
checking for the negation of what the paper proves, and the large values it
found were evidence for the proposition rather than against it.

Rewritten as the test the proposition calls for, whether the supremum grows with
the region searched, it now reports:

| log-range | supremum found |
|---|---|
| 3 | 3.43 |
| 6 | 64.2 |
| 12 | 2.58 × 10^4 |
| 24 | 4.20 × 10^9 |
| 48 | 1.11 × 10^20 |

No finite constant. This is the first numerical evidence for Proposition 8.3,
and it exists only because the crash was investigated rather than the script
archived.

**Its table put two realisations side by side.** The last column carried the
constant 1.2293, which is the sharp constant of the scalar realisation verified
in Appendix E. That realisation and the CMO one are different objects, and
printing them in one table invited the reading that they are comparable.

A third, smaller problem: a check in Section P2 asserted that the gauge tends to
zero as any coordinate does, *regardless of the others*. The gauge is a
geometric mean, so a coordinate growing without bound offsets one shrinking to
zero — which is exactly the compensation law that Section P3 of the same script
verifies and reports as passing. The two sections contradicted each other. The
assertion now says "with the others bounded", which is what holds.

---

## Eighth pass: every proof, step by step

The fifth pass read six proofs step by step and the rest against the statements
they establish, and found no further discrepancy in Theorem 2, Proposition 8.3
or Proposition B.1b. This pass read all thirty-nine proofs of v4.76 step by
step, each inference written as a claim with its premises named; the record is
`audit/PROOF_READING.md`, one block per proof with a digest of the proof's
text, and `audit/tools/proof_coverage.py` fails when a proof has no block or
has changed since it was read. Four numbered statements have no proof
paragraph and have blocks saying why. The numbers below are recomputed in
`verification/verify_proof_reading.py`, which CI runs with the other
verification scripts.

Reading against the statement is what the fifth pass did for most proofs, and
it is the reading that missed what follows: a step that cites the right
proposition but uses a hypothesis the statement does not carry, or concludes
the statement's words from a weaker inequality, reads as correct against the
statement. Every finding below is of that kind or is a false statement.

### Statements that were false as written

**Theorem 1(a).** A finite level set need not have an even number of points.
In the staircase model of the Remark after Theorem 2, at the drive 0.123574
equal to the value of the sustainment function at the non-global local
maximiser 0.839873, the level set is {0.176582, 0.414994, 0.839873}, the last a
tangency at which the sign of ψ − ε does not change. The theorem now requires a
change of sign at each point, and its proof reads stability from that sign
rather than from a derivative the theorem does not assume exists.

**Theorem 2.** The hypothesis that every fixed point is hyperbolic cannot hold at
the drive ψ(c) that part (ii) uses whenever ψ is differentiable at the ceiling,
since ψ′(c) = 0 there. Part (ii) argued that a local maximiser has ψ increasing
immediately to its left, which fails for oscillating ψ, and that a
non-hyperbolic point is not asymptotically stable, which does not follow. The
theorem now assumes a strict local maximum and finite level sets near its value,
proves (ii) by a sign argument and non-attainment from (i), and states (iii) for
drives above the critical drive.

**Axiom I.3.** In its bounded form it failed in every model of Section 9 and
contradicted Theorem 1(c), since an undriven subcritical orbit is bounded,
forward Cauchy and convergent to the boundary of the cone. It is restated for
norms in a compact band. The scalar model satisfies the restated form, and the
bounded form fails there, both machine-checked; the matrix and
multi-dimensional models fail even the restated form. No result uses the axiom.

**The matrix model, Section 9.4.** The normalised fidelity is symmetric, so
Axiom IV.2 fails. Axiom IV.3 fails: two pairs with gauges (2, 3) and fidelity
0.8592238022 give 0.8030752038 and 0.7898591944 after self-application at
α = 1/2. Equation (66) is false: the fidelity of a fixed state B with the
iterates of a supercritical A tends to sqrt(<v, Bv>/tr B), 0.821083 in the
example. The supremum of the operator norm is attained at B = A, not at the
rank-one projector, which is outside the cone. The base case and the right-hand
side of the induction for (61) were wrong. A norm-weighted fidelity repairs IV.2
and the decay, not IV.3. The Lean axiom that asserted (66) was removed and the
fidelity is now defined.

**Equation (E.2) and Proposition E.1(b).** The proof bounded the symmetric term
from bounds that point the wrong way, and with the quasi-norm constant one the
displayed inequality is false. The constant two now holds, and is
machine-checked, in every normed ambient space. The sharp constant 1.229307 is
that of Euclidean ambient spaces; over all normed spaces it is 1.254196631,
the value of a linear-fractional programme over the metrics on four points.

**Proposition G.1.** Its three properties hold together in ℓ² with linear
evolution operators. It is restated for unitary evolution, the part that is
machine-checked.

**Proposition B.1b.** Both directions need a regularity hypothesis on the growth
rate as a function of the logarithm of the norm: without it, a continuous,
strictly increasing, saturating rate exceeds the bound of (i), and a
continuous, strictly increasing, unbounded rate keeps the separation bounded.
Under a monotone derivative both directions hold, with a bound that adds the
first step's derivative; the paper's equivalence of (H1) with Axiom III.3a is
qualified wherever it is cited.

### Equation (46)

Equation (46) compared the durations of two windows the paper does not relate,
and the prose beside it said the two thresholds lie below the critical
capability, which no axiom gives: the thresholds bound the compression norm,
the critical capability the gauge. Since v4.76 the ordering is an assumption
stated beside Equation (46), which orders the two windows in time.

### Gaps closed in proofs whose statements held

Proposition 6.1 now indexes the higher state by the number of levels.
Lemma 7.1(ii) allows a limit outside the half-line, (iii) covers every period
(machine-checked), and (iv) is an equivalence by sign. Corollary 7.1 proves its
endpoints. Theorem 3 states θ > 0 and its sketch the hypothesis it uses.
Proposition 8.3 holds at asymmetry parameter one and its first inference is
"at most". Proposition 8.4 has A* ⊄ A. Proposition 8.5 states the finite
representability it uses and no longer claims indistinguishability below every
tolerance. Theorem 5(ii) is a weak ordering and (iii) needs continuity in time.
Proposition 9.2 checks Axioms II.4 and II.5, names III.3a where it verifies it,
and writes its lower bounds as non-strict. Proposition 9.4 counts its instances
and states what the encoding omits. Lemma B.0.1 derives positivity from the cone.
Proposition B.0 lists Axioms II.4 and III.2, proves divergence, and closes its
last step with c² in place of c. Proposition B.0′ states Axiom III.3a.
Proposition B.0b proves unboundedness. Proposition B.2 bounds the reverse
comparability. Proposition C.1 claims closure under self-application only.
Proposition D.1 requires two initial dimensions and does not claim a rate. The
remark after Theorem 4 no longer contradicts Appendix D on the rate. The powers
of the self-action count steps throughout; the notation table, Axiom II.2,
(21), (22), (B.5), Sections 9.1 to 9.3 and the proof of Proposition B.0 had
counted copies.

---

## Position

The counts below are those `equation_coverage.py` prints for v4.75; they are
not maintained by hand. The figure of ninety-two that stood here until v4.74
double-counted four rows of the notation table.

| | count |
|---|---|
| displayed equations | 87 |
| axiom | 19 |
| definition | 35 |
| machine-checked | 22 |
| numerical | 4 |
| read | 7 |
| prose proofs read | 41 |
| interpretive sections read | 7 |
| verification scripts re-run | 16 |

Ten findings across seven passes:

| | where | what |
|---|---|---|
| 1 | (B.9) | fraction inverted; no value at the paper's own parameters |
| 2 | Section 6.3 | two sentences giving opposite conditions on the same quantity |
| 3 | (37), (38) | the machine-checked statements are weaker than the displayed limits |
| 4 | (46) | duration compared on the strength of an ordering in time |
| 5 | (40) | the stated domains of the three components do not compose |
| 6 | (33) | contradicts Theorem 1 and Theorem 2 of the same paper |
| 7 | (16) | ratio said to be preserved when it is only bounded |
| 8 | Theorem 1 proof | the undriven fixed-point condition used for the driven case |
| 9 | Prop 8.2 proof | second-order term said to be controlled when it reaches two fifths |
| 10 | `verify_cmo_gauge.py` | crashed on every run; asserted the negation of Proposition 8.3; two sections of it contradicted each other |

None of the ten was found by reading the paper through. Each came from
computing something, from placing a displayed equation beside the statement
that was supposed to formalise it, or from writing an inference out with its
premises named.

---

## What this audit does not establish

That the paper is now correct. It establishes that every numbered equation and
every proof has been examined once, by someone looking for specific kinds of
error, and that nine were found.

The remaining uncertainty is of a different kind. Whether the axioms describe
anything is a question for measurement, not for checking, and Section 10 says
what would settle it. Whether the framework is the right one is a question of
judgement. Neither is reachable from here.

What can be said is narrower and worth saying plainly: at the start of this
audit the paper had passed a build with no incomplete proofs, a clean axiom
report, a name-resolution check, a dependency audit and a set of pinned
signatures, and it still contained nine errors of the kinds listed above. Every
one of those checks was doing its job. None of them was looking at equations.
