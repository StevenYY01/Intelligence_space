/-
  IST/IntelligenceExplosion.lean
  Theorem 6 (Conditional Intelligence Explosion), paper v4.75.

  The content is conditional and the condition is not removable. Proposition
  B.1b(iii) establishes that unbounded amplification of an initial advantage is
  *equivalent* to Axiom III.3a, so a theorem asserting explosion unconditionally
  would be asserting its own hypothesis. What is proved here: given a
  supercritical state, the capability of the orbit outgrows any fixed reference
  without bound, in both growth-rate regimes (parts (a) to (c)); and under Axiom
  III.3a it does so faster than any geometric sequence (part (d)), which is the
  only part whose signature carries `[UnboundedRegime I]`.
-/
import IST.Divergence.PropB0
import Mathlib.Order.Filter.AtTopBot.Basic

set_option relaxedAutoImplicit false

namespace IST.Explosion

open Filter Topology

variable {I : Type*} [SelfActingCone I]

/-- **Theorem 6(a).** A supercritical orbit diverges to infinity. This is the
qualitative core of the explosion claim, and it holds in both growth-rate
regimes: the orbit norm is bounded below by a geometric sequence whose ratio is
the spectral radius at the starting state (Stage 1 of the cascade), which uses
Axioms II.3, II.4, III.1 and the monotonicity of Axiom III.2 but not Axiom
III.3a. Section 11.1.1 of the paper claims parts (a) to (c) under Axiom III.3b
as well; an earlier proof of this part went through Proposition B.0 and so
established it only under Axiom III.3a. -/
theorem orbitNorm_tendsto_atTop (i : I) (h : isSupercritical i) :
    Tendsto (orbitNorm i) atTop atTop :=
  IST.Cascade.orbitNorm_tendsto_atTop i h

/-- **Theorem 6(b).** The capability of a supercritical orbit exceeds any fixed
multiple of any fixed reference state, after finitely many steps. The positivity
hypothesis on `j` is not needed here; it is kept so that the signature matches
`ratio_tendsto_atTop`, where it is required. -/
-- Carried in the signature, not used: positivity of the second state is not used. Exempted one declaration
-- at a time so that a future unused hypothesis is still reported.
@[nolint unusedArguments]
theorem exceeds_any_multiple (i j : I) (h : isSupercritical i)
    (_hj : PointedCone.norm j > 0) :
    ∀ M : ℝ, ∃ N : ℕ, ∀ n > N, orbitNorm i n > M * PointedCone.norm j := by
  intro M
  have hdiv := orbitNorm_tendsto_atTop i h
  have := (hdiv.eventually_gt_atTop (M * PointedCone.norm j))
  obtain ⟨N, hN⟩ := eventually_atTop.mp this
  exact ⟨N, fun n hn => hN n (le_of_lt hn)⟩

/-- **Theorem 6(c).** The ratio to a fixed reference diverges. This is the form
in which the separation claim is used in Section 8: no fixed observer retains a
bounded ratio to a supercritical orbit. -/
theorem ratio_tendsto_atTop (i j : I) (h : isSupercritical i)
    (hj : PointedCone.norm j > 0) :
    Tendsto (fun n => orbitNorm i n / PointedCone.norm j) atTop atTop :=
  (orbitNorm_tendsto_atTop i h).atTop_div_const hj

/-- **Theorem 6(d).** Growth outruns every geometric sequence: for each base
above one there is a stage beyond which the orbit exceeds that base raised to
the step number. This is the precise sense of "faster than exponential" used
throughout, unpacked from the definition. -/
theorem outruns_every_geometric [UnboundedRegime I] (i : I) (h : isSupercritical i) :
    ∀ c > (1 : ℝ), ∃ N : ℕ, ∀ n > N, orbitNorm i n > c ^ n :=
  IST.Divergence.prop_B0 i h

end IST.Explosion
