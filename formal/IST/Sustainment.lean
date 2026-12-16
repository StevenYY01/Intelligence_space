/-
  IST/Sustainment.lean
  The sustainment function of Theorem 1, paper v4.75, Eq (28), together with
  the power-law ceiling of Corollary 7.2. The critical drive, the supremum of
  the sustainment function, is characterised as its peak in `Unimodal.lean`.
-/
import IST.MonotoneDynamics
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Exp

namespace IST.Driven

/-- Sustainment function, Eq (28): `psi x = x * (1 - rho x)`. -/
noncomputable def psi (rho : ℝ → ℝ) (x : ℝ) : ℝ := x * (1 - rho x)

/-- A point is fixed for the driven map exactly when the sustainment function
equals the drive there. This is the characterisation used throughout the proof
of Theorem 1. -/
theorem drivenMap_fixed_iff (rho : ℝ → ℝ) (eps x : ℝ) :
    drivenMap rho eps x = x ↔ psi rho x = eps := by
  unfold drivenMap psi
  constructor
  · intro h; ring_nf; ring_nf at h; linarith
  · intro h; ring_nf; ring_nf at h; linarith

/-- At the critical capability the sustainment function vanishes. -/
theorem psi_eq_zero_of_rho_eq_one (rho : ℝ → ℝ) {x : ℝ} (h : rho x = 1) :
    psi rho x = 0 := by
  unfold psi; rw [h]; ring

/-- The sustainment function is continuous wherever `rho` is. -/
theorem continuous_psi {rho : ℝ → ℝ} (h : Continuous rho) :
    Continuous (psi rho) := by
  unfold psi
  exact continuous_id.mul (continuous_const.sub h)

/-- `log (1 + a) < a` for positive `a`. -/
theorem log_one_add_lt {α : ℝ} (hα : 0 < α) : Real.log (1 + α) < α := by
  have h1 : (0 : ℝ) < 1 + α := by linarith
  have h2 : (1 : ℝ) + α < Real.exp α := by
    have := Real.add_one_lt_exp (ne_of_gt hα)
    linarith
  have h3 := Real.log_lt_log h1 h2
  rwa [Real.log_exp] at h3

/-- **Corollary 7.2, upper bound.** The power-law sustainment ceiling is
strictly below the critical capability. -/
theorem powerLaw_ceiling_lt_one {α : ℝ} (hα : 0 < α) :
    (1 + α) ^ (-(1 / α)) < 1 := by
  have h1 : (1 : ℝ) < 1 + α := by linarith
  have h2 : -(1 / α) < 0 := by
    have hp : 0 < 1 / α := by positivity
    linarith
  exact Real.rpow_lt_one_of_one_lt_of_neg h1 h2

/-- **Corollary 7.2, lower bound.** The ceiling exceeds the reciprocal of
Euler's number. -/
theorem powerLaw_ceiling_gt_exp_neg_one {α : ℝ} (hα : 0 < α) :
    Real.exp (-1) < (1 + α) ^ (-(1 / α)) := by
  have h1 : (0 : ℝ) < 1 + α := by linarith
  rw [Real.rpow_def_of_pos h1]
  apply Real.exp_lt_exp.mpr
  have hlog := log_one_add_lt hα
  have hdiv : Real.log (1 + α) / α < 1 := (div_lt_one hα).mpr hlog
  have hrw : Real.log (1 + α) * -(1 / α) = -(Real.log (1 + α) / α) := by ring
  rw [hrw]
  linarith

/-- **Corollary 7.2.** The ceiling lies strictly between `exp (-1)` and `1`. -/
theorem powerLaw_ceiling_mem_Ioo {α : ℝ} (hα : 0 < α) :
    (1 + α) ^ (-(1 / α)) ∈ Set.Ioo (Real.exp (-1)) 1 :=
  ⟨powerLaw_ceiling_gt_exp_neg_one hα, powerLaw_ceiling_lt_one hα⟩

end IST.Driven
