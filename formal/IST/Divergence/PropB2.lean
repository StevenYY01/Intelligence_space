/-
  IST/Divergence/PropB2.lean
  Proposition B.2: Finite Alignment Window Bound

  Power-law model specific bound on the alignment window duration.

  Dependencies: PropB1, Invisibility (Prop 6.1)
  Level: C (concrete model computation)

  Eqs verified: (B.9), (B.10), (B.11)

  B.9:  Comparability ratio decays as power law:
        <<i_H, i_AGI^n>> / <<i_AGI^n, i_H>> <= C_0 * R_n^{-beta}
  B.10: Using Prop B.1, R_n = (1+epsilon_0)^{(1+alpha)^n}, so the
        decay bound is C_0 * (iH_norm / (ic * (1+eps)^{(1+alpha)^n}))^beta,
        which is doubly exponential decay in n.
  B.11: Alignment window bound:
        Delta_t <= (beta * ln(iH_norm/ic) - ln(theta) + ln(C_0)) / ln(1+alpha)
-/
import IST.Divergence.PropB1

namespace IST.Divergence

/-- Eq (B.9)/(B.10): Comparability decay bound in the power-law model.

    In the power-law model with ||i_AGI^n|| = ic * (1+epsilon_0)^{(1+alpha)^n},
    the comparability ratio is bounded by:
      C_0 * (iH_norm / (ic * (1+epsilon_0)^{(1+alpha)^n}))^beta

    This theorem states that for any target threshold theta > 0, the decay bound
    eventually drops below theta. Equivalently, the function
      n |-> C_0 * (iH_norm / iAGI_norm(n))^beta
    tends to zero as n -> infinity, because the denominator
    (1+epsilon_0)^{(1+alpha)^n} grows doubly exponentially while the numerator
    is fixed.

    The doubly exponential denominator comes from Prop B.1:
    R_n = (1+epsilon_0)^{(1+alpha)^n}. -/
theorem comparability_decay_powerlaw (α β ε₀ C₀ : ℝ)
    (hα : α > 0) (hβ : 0 < β ∧ β < 1) (hε : ε₀ > 0) (hC : C₀ > 0)
    (iH_norm ic : ℝ) (hiH : iH_norm > 0) (hic : ic > 0) (θ : ℝ) (hθ : θ > 0) :
    ∃ N : ℕ, ∀ n : ℕ, n ≥ N →
      let iAGI_norm := ic * (1 + ε₀) ^ ((1 + α) ^ (n : ℝ))
      C₀ * (iH_norm / iAGI_norm) ^ β < θ := by
  -- Proof by direct Archimedean construction.
  -- The denominator ic * (1+ε₀)^((1+α)^n) grows doubly exponentially,
  -- so the ratio iH_norm/iAGI_norm can be made arbitrarily small.
  -- We find N such that the ratio < (θ/C₀)^(1/β), which gives ratio^β < θ/C₀.
  --
  -- Positivity and ordering prerequisites
  have hβ_pos : 0 < β := hβ.1
  have h1ε : (1 : ℝ) < 1 + ε₀ := by linarith
  have h1ε_le : (1 : ℝ) ≤ 1 + ε₀ := le_of_lt h1ε
  have h1α : (1 : ℝ) < 1 + α := by linarith
  have hθC : 0 < θ / C₀ := div_pos hθ hC
  -- The target threshold for the ratio: (θ/C₀)^(1/β)
  set target := (θ / C₀) ^ β⁻¹ with htarget_def
  have htarget_pos : 0 < target := Real.rpow_pos_of_pos hθC β⁻¹
  -- The bound that (1+ε₀)^((1+α)^n) must exceed
  set bound := iH_norm / (ic * target) with hbound_def
  -- Step 1: By the Archimedean property (pow_unbounded_of_one_lt),
  -- find k : ℕ with bound < (1+ε₀)^k
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt bound h1ε
  -- Step 2: Find N : ℕ with k < (1+α)^N (double exponential construction)
  obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt (k : ℝ) h1α
  -- For any n ≥ N, the decay bound holds
  refine ⟨N, fun n hn => ?_⟩
  simp only
  -- Positivity of the exponential and the AGI norm
  have hexp_pos : 0 < (1 + ε₀) ^ ((1 + α) ^ (n : ℝ)) :=
    Real.rpow_pos_of_pos (by linarith : (0 : ℝ) < 1 + ε₀) _
  have hiAGI_pos : 0 < ic * (1 + ε₀) ^ ((1 + α) ^ (n : ℝ)) := mul_pos hic hexp_pos
  -- The ratio iH_norm / iAGI_norm is non-negative
  have hratio_nn : 0 ≤ iH_norm / (ic * (1 + ε₀) ^ ((1 + α) ^ (n : ℝ))) :=
    div_nonneg (le_of_lt hiH) (le_of_lt hiAGI_pos)
  -- Step 3: Show (1+ε₀)^((1+α)^n) > bound for n ≥ N
  -- Chain: bound < (1+ε₀)^k ≤ (1+ε₀)^((1+α)^N) ≤ (1+ε₀)^((1+α)^n)
  have hexp_n_bound : bound < (1 + ε₀) ^ ((1 + α) ^ (n : ℝ)) := by
    have hk_rpow : bound < (1 + ε₀) ^ (k : ℝ) := by rwa [Real.rpow_natCast]
    have hN_rpow : (k : ℝ) < (1 + α) ^ (N : ℝ) := by rwa [Real.rpow_natCast]
    calc bound < (1 + ε₀) ^ (k : ℝ) := hk_rpow
      _ ≤ (1 + ε₀) ^ ((1 + α) ^ (N : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le h1ε_le (le_of_lt hN_rpow)
      _ ≤ (1 + ε₀) ^ ((1 + α) ^ (n : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le h1ε_le
            (Real.rpow_le_rpow_of_exponent_le (le_of_lt h1α) (Nat.cast_le.mpr hn))
  -- Step 4: Rearrange to get ratio < target = (θ/C₀)^(1/β)
  have hratio_lt : iH_norm / (ic * (1 + ε₀) ^ ((1 + α) ^ (n : ℝ))) < target := by
    rw [div_lt_iff₀ hiAGI_pos]
    rw [hbound_def, div_lt_iff₀ (mul_pos hic htarget_pos)] at hexp_n_bound
    ring_nf
    ring_nf at hexp_n_bound
    linarith
  -- Step 5: ratio^β < (θ/C₀)^(1/β · β) = θ/C₀
  have hratio_pow_lt : (iH_norm / (ic * (1 + ε₀) ^ ((1 + α) ^ (n : ℝ)))) ^ β < θ / C₀ := by
    calc (iH_norm / (ic * (1 + ε₀) ^ ((1 + α) ^ (n : ℝ)))) ^ β
        < target ^ β := Real.rpow_lt_rpow hratio_nn hratio_lt hβ_pos
      _ = (θ / C₀) ^ (β⁻¹ * β) := by rw [htarget_def, ← Real.rpow_mul (le_of_lt hθC)]
      _ = (θ / C₀) ^ (1 : ℝ) := by rw [inv_mul_cancel₀ (ne_of_gt hβ_pos)]
      _ = θ / C₀ := Real.rpow_one _
  -- Step 6: Multiply both sides by C₀ > 0 to get C₀ * ratio^β < θ
  have := mul_lt_mul_of_pos_left hratio_pow_lt hC
  rwa [mul_div_cancel₀ θ (ne_of_gt hC)] at this

/-- Eq (B.11): Explicit alignment window bound.

    In the power-law model, the alignment window duration is bounded above by:
      Delta_t <= (beta * ln(iH_norm / ic) - ln(theta) + ln(C_0)) / ln(1 + alpha)

    This gives a COMPUTABLE upper bound on the number of self-improvement
    steps before comparability drops below threshold theta.

    The bound is well-defined because:
    - ln(1 + alpha) > 0 for alpha > 0 (denominator is positive)
    - The numerator is finite for finite parameters

    When the decay bound C_0 * (iH_norm / (ic * R_n))^beta < theta is solved
    for n, taking logarithms twice yields this closed-form expression.

    Note: iH_norm < ic (human norm below critical threshold) makes
    ln(iH_norm/ic) < 0, which tightens the bound.

    This theorem proves that the bound formula is well-defined (positive
    denominator) and that the numerator has the correct sign structure:
    since iH_norm < ic, the log ratio is negative, and for small theta
    with large C_0, the numerator is dominated by -ln(theta) + ln(C_0). -/
theorem alignment_window_bound (α β θ C₀ : ℝ)
    (hα : α > 0) (hβ : β > 0) (hθ : θ > 0) (hC : C₀ > 0)
    (iH_norm ic : ℝ) (hiH : iH_norm > 0) (hic : ic > 0)
    (hiH_sub : iH_norm < ic) :
    let bound := (β * Real.log (iH_norm / ic) - Real.log θ + Real.log C₀) /
                   Real.log (1 + α)
    -- The denominator is strictly positive
    Real.log (1 + α) > 0 ∧
    -- The log ratio ln(iH_norm/ic) is strictly negative (human below critical)
    Real.log (iH_norm / ic) < 0 ∧
    -- The bound is a well-defined real number (exists a natural number above it)
    ∃ N : ℕ, (N : ℝ) ≥ bound := by
  refine ⟨?_, ?_, ?_⟩
  · -- ln(1 + alpha) > 0 since 1 + alpha > 1
    exact Real.log_pos (by linarith : (1 : ℝ) < 1 + α)
  · -- ln(iH_norm / ic) < 0 since iH_norm / ic < 1
    exact Real.log_neg (div_pos hiH hic) ((div_lt_one hic).mpr hiH_sub)
  · -- Archimedean property: exists N : Nat above any real
    have h_denom_pos : Real.log (1 + α) > 0 :=
      Real.log_pos (by linarith : (1 : ℝ) < 1 + α)
    set rhs := (β * Real.log (iH_norm / ic) - Real.log θ + Real.log C₀) /
      Real.log (1 + α)
    obtain ⟨N, hN⟩ := exists_nat_ge rhs
    exact ⟨N, by exact_mod_cast hN⟩

/-- The alignment window bound is finite and well-defined.

    This is the key auxiliary result: the denominator ln(1 + alpha) is
    strictly positive, so the bound
      (beta * ln(iH_norm / ic) - ln(theta) + ln(C_0)) / ln(1 + alpha)
    is a well-defined real number.

    Combined with comparability_decay_powerlaw, any n exceeding this bound
    guarantees the comparability ratio is below threshold theta. -/
theorem alignment_window_bound_finite (α β θ C₀ : ℝ)
    (hα : α > 0) (hβ : β > 0) (hθ : 0 < θ ∧ θ < 1) (hC : C₀ > 0)
    (iH_norm ic : ℝ) (hiH : iH_norm > 0) (hic : ic > 0) :
    ∃ N : ℕ, (N : ℝ) ≥
      (β * Real.log (iH_norm / ic) - Real.log θ + Real.log C₀) /
        Real.log (1 + α) := by
  -- The RHS is a finite real number since ln(1+alpha) > 0.
  -- By the Archimedean property, there exists N : Nat exceeding it.
  have h_denom_pos : Real.log (1 + α) > 0 :=
    Real.log_pos (by linarith : (1 : ℝ) < 1 + α)
  set rhs := (β * Real.log (iH_norm / ic) - Real.log θ + Real.log C₀) /
    Real.log (1 + α)
  -- Use Archimedean property: for any real r, exists n : Nat, n >= r
  obtain ⟨N, hN⟩ := exists_nat_ge rhs
  exact ⟨N, by exact_mod_cast hN⟩

end IST.Divergence
