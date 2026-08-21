/-
  IST/IntelligenceExplosion.lean
  Theorem 6 (Conditional Intelligence Explosion), paper v4.7.

  The content is conditional and the condition is not removable. Proposition
  B.1b(iii) establishes that unbounded amplification of an initial advantage is
  *equivalent* to Axiom III.3a, so a theorem asserting explosion unconditionally
  would be asserting its own hypothesis. What is proved here is the implication:
  given a supercritical state under Axiom III.3a, the capability of the orbit
  outgrows any fixed reference without bound, and does so faster than any
  geometric sequence.
-/
import IST.Divergence.PropB0
import Mathlib.Order.Filter.AtTopBot.Basic

set_option relaxedAutoImplicit false

namespace IST.Explosion

open Filter Topology

variable {I : Type*} [SelfActingCone I]

/-- **Theorem 6(a).** A supercritical orbit diverges to infinity. This is the
qualitative core of the explosion claim, and it follows from Proposition B.0
without any further hypothesis. -/
theorem orbitNorm_tendsto_atTop (i : I) (h : isSupercritical i) :
    Tendsto (orbitNorm i) atTop atTop := by
  have hB0 := IST.Divergence.prop_B0 i h
  obtain ⟨N, hN⟩ := hB0 2 (by norm_num)
  have hgeo : Tendsto (fun n : ℕ => (2 : ℝ) ^ n) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  refine tendsto_atTop_mono' atTop ?_ hgeo
  filter_upwards [eventually_gt_atTop N] with n hn
  exact le_of_lt (hN n hn)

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
theorem outruns_every_geometric (i : I) (h : isSupercritical i) :
    ∀ c > (1 : ℝ), ∃ N : ℕ, ∀ n > N, orbitNorm i n > c ^ n :=
  IST.Divergence.prop_B0 i h

end IST.Explosion
