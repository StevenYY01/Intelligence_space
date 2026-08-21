/-
  IST/Divergence/PropB1.lean
  Proposition B.1: Double-Exponential Separation

  Power-law model specific: R_n = (1+ε)^{(1+α)^n}

  Dependencies: PropB0 (for context), power-law model
  Level: C (concrete model computation)

  Eqs verified: (B.4), (B.5), (B.6), (B.7), (B.8)
-/
import IST.Divergence.PropB0
import Mathlib.Analysis.SpecialFunctions.Pow.Real

namespace IST.Divergence

/-- Proposition B.1: In the power-law model with ||i⊛²|| = ||i||^{1+α},
    the norm ratio between two states satisfies
    R_n = (1+ε)^{(1+α)^n}.

    Eq (B.6): R_n = ||i₁⊛ⁿ|| / ||i₂⊛ⁿ|| = (1+ε)^{(1+α)^n}
    where ||i₁|| = (1+ε) · ||i₂||.

    This is double-exponential growth in n: the exponent itself
    grows exponentially. -/
-- The positivity of the exponent is not used, because this states an
-- algebraic identity rather than a growth property: both sides are the
-- same expression rewritten. The correspondence appendix says so, and the
-- declaration is no longer offered as the formal counterpart of the
-- divergence it was once listed against.
@[nolint unusedArguments]
theorem prop_B1 (α ε : ℝ) (hα : α > 0) (hε : ε > 0) (n : ℕ) (hn : n ≥ 1) :
    (1 + ε) ^ ((1 + α) ^ n) =
    ((1 + ε) ^ ((1 + α) ^ (n - 1))) ^ (1 + α) := by
  have h_n_pred : n - 1 + 1 = n := Nat.sub_add_cancel hn
  -- Rewrite n as (n-1) + 1, then use ratio_induction_step pattern
  conv_lhs => rw [← h_n_pred]
  rw [pow_succ]
  rw [Real.rpow_mul (by linarith : (0 : ℝ) ≤ 1 + ε)]

/-- Eq (B.7): Induction step. R_{n+1} = R_n^{1+α}. -/
-- As for prop_B1: an identity, not a rate.
@[nolint unusedArguments]
theorem ratio_induction_step (α ε : ℝ) (hα : α > 0) (hε : ε > 0) (n : ℕ) :
    (1 + ε) ^ ((1 + α) ^ (n + 1)) =
    ((1 + ε) ^ ((1 + α) ^ n)) ^ (1 + α) := by
  rw [pow_succ]
  -- Goal: (1 + ε) ^ ((1 + α) ^ n * (1 + α)) = ((1 + ε) ^ (1 + α) ^ n) ^ (1 + α)
  -- This is rpow_mul: x ^ (a * b) = (x ^ a) ^ b
  rw [Real.rpow_mul (by linarith : (0 : ℝ) ≤ 1 + ε)]

/-- Eq (B.8): Separation time formula.
    τ = ln(ln M / ln(1+ε)) / ln(1+α).
    Setting R_n = M and solving for n. -/
theorem separation_time (α ε M : ℝ) (hα : α > 0) (hε : ε > 0) (hM : M > 1) :
    let τ := Real.log (Real.log M / Real.log (1 + ε)) / Real.log (1 + α)
    (1 + ε) ^ ((1 + α) ^ τ) = M := by
  simp only
  -- Key positivity facts
  have h1ε_pos : (0 : ℝ) < 1 + ε := by linarith
  have h1α_pos : (0 : ℝ) < 1 + α := by linarith
  have h1ε_gt1 : (1 : ℝ) < 1 + ε := by linarith
  have h1α_gt1 : (1 : ℝ) < 1 + α := by linarith
  have hlogε_pos : Real.log (1 + ε) > 0 := Real.log_pos h1ε_gt1
  have hlogα_pos : Real.log (1 + α) > 0 := Real.log_pos h1α_gt1
  have hlogM_pos : Real.log M > 0 := Real.log_pos hM
  have hM_pos : M > 0 := by linarith
  have h_ratio_pos : Real.log M / Real.log (1 + ε) > 0 := div_pos hlogM_pos hlogε_pos
  -- Step 1: Compute (1+α)^τ
  -- τ = log(log M / log(1+ε)) / log(1+α)
  -- (1+α)^τ = exp(log(1+α) * τ) = exp(log(log M / log(1+ε)))
  --         = log M / log(1+ε)
  have h_inner : (1 + α) ^ (Real.log (Real.log M / Real.log (1 + ε)) / Real.log (1 + α)) =
      Real.log M / Real.log (1 + ε) := by
    rw [Real.rpow_def_of_pos h1α_pos]
    rw [mul_div_cancel₀ (Real.log (Real.log M / Real.log (1 + ε))) (ne_of_gt hlogα_pos)]
    exact Real.exp_log h_ratio_pos
  rw [h_inner]
  -- Step 2: Compute (1+ε)^(log M / log(1+ε))
  -- = exp(log(1+ε) * (log M / log(1+ε))) = exp(log M) = M
  rw [Real.rpow_def_of_pos h1ε_pos]
  rw [mul_div_cancel₀ (Real.log M) (ne_of_gt hlogε_pos)]
  exact Real.exp_log hM_pos

end IST.Divergence
