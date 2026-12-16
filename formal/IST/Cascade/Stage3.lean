/-
  # IST/Cascade/Stage3.lean
  ## Amplification Cascade Stage 3: Spectral Radii Diverge

  **Paper reference**: Section 4.3 (Amplification Cascade), Appendix B.
  **Equations verified**: Eq (14) application (unbounded growth rate,
  Axiom III.3a).
  **Summary**: Proves that both the growth rate `lambda_n = ln(rho_n)` and
  the spectral radii `rho_n` diverge to infinity along any supercritical orbit.
  Also provides the corollary that `rho_n` eventually exceeds any constant `c > 1`.

  ### Dependencies
  - `IST.Cascade.Stage1`: `orbitNorm_tendsto_atTop` (orbit norm diverges)
  - `IST.Cascade.Stage2`: `rho_n_gt_one` (all spectral radii exceed 1)
  - Axiom III.2: `growthRate_strictMono`
  - Axiom III.3a: `UnboundedRegime.growthRate_unbounded`, carried by every
    result here as the instance argument `[UnboundedRegime I]`

  ### Level
  B -- fully machine-verified from abstract axioms, no sorry.
-/
import IST.Cascade.Stage2

namespace IST.Cascade

/-- The instantaneous growth rate diverges along a supercritical orbit.

    **Paper reference**: Eq (14), `lambda(i) -> infinity as ||i|| -> infinity`.
    **Proof strategy**: (1) `||i^n|| -> infinity` (Stage 1, `orbitNorm_tendsto_atTop`).
    (2) By `growthRate_unbounded` (Axiom III.3a), for any `M` there exists `j`
    with `log(rho(j)) > M`. (3) Since orbit norms eventually exceed `||j||`,
    `growthRate_strictMono` gives `log(rho(i^n)) > log(rho(j)) > M`.
    **Key Mathlib4 API**: `Filter.tendsto_atTop_atTop`,
    `UnboundedRegime.growthRate_unbounded`. -/
theorem growthRate_n_tendsto_atTop {I : Type*} [SelfActingCone I] [UnboundedRegime I] (i : I)
    (h_sup : isSupercritical i) :
    Filter.Tendsto (growthRate_n i) Filter.atTop Filter.atTop := by
  rw [Filter.tendsto_atTop_atTop]
  intro M
  -- Step 1: By growthRate_unbounded (Axiom III.3a), there exists j with log(rho(j)) > M.
  obtain ⟨j, hj⟩ := UnboundedRegime.growthRate_unbounded (I := I) M
  -- Step 2: Since orbitNorm i -> infinity, there exists N with orbitNorm i N > ||j||.
  have h_orbitNorm := orbitNorm_tendsto_atTop i h_sup
  rw [Filter.tendsto_atTop_atTop] at h_orbitNorm
  obtain ⟨N, hN⟩ := h_orbitNorm (PointedCone.norm j + 1)
  -- Step 3: For all n >= N, orbitNorm i n > ||j||, so growthRate(orbit i n) > growthRate(j) > M.
  refine ⟨N, fun n hn => ?_⟩
  have h_norm_large : orbitNorm i n ≥ PointedCone.norm j + 1 := hN n hn
  have h_norm_gt : PointedCone.norm (orbit i n) > PointedCone.norm j := by
    unfold orbitNorm at h_norm_large; linarith
  -- By growthRate_strictMono: ||orbit i n|| > ||j|| implies log(rho(orbit i n)) > log(rho(j))
  have h_growth_gt := AxiomGroupIII.growthRate_strictMono (orbit i n) j h_norm_gt
  -- growthRate_n i n = log(rho(orbit i n)) > log(rho(j)) > M
  unfold growthRate_n growthRate
  linarith

/-- The spectral radii diverge to infinity along a supercritical orbit.

    **Paper reference**: Section 4.3, completing the amplification cascade.
    **Proof strategy**: Since `lambda_n = log(rho_n) -> infinity`
    (from `growthRate_n_tendsto_atTop`), choose `N` such that
    `log(rho_N) >= log(max(M, 1))`. Then `rho_N >= max(M, 1) >= M`
    by monotonicity of `log` on positives.
    **Key Mathlib4 API**: `Real.log_le_log_iff`, `le_max_left`. -/
theorem rho_n_tendsto_atTop {I : Type*} [SelfActingCone I] [UnboundedRegime I] (i : I)
    (h_sup : isSupercritical i) :
    Filter.Tendsto (rho_n i) Filter.atTop Filter.atTop := by
  rw [Filter.tendsto_atTop_atTop]
  intro M
  -- growthRate_n i -> infinity
  have h_growth := growthRate_n_tendsto_atTop i h_sup
  rw [Filter.tendsto_atTop_atTop] at h_growth
  -- Choose N such that growthRate_n i N >= log(max M 1), i.e., log(rho_N) >= log(max M 1).
  -- Then rho_N >= max M 1 >= M.
  obtain ⟨N, hN⟩ := h_growth (Real.log (max M 1))
  refine ⟨N, fun n hn => ?_⟩
  have h_gr : growthRate_n i n ≥ Real.log (max M 1) := hN n hn
  -- rho_n i n = spectralRadius(orbit i n) > 0 (since supercritical implies > 1)
  have h_rho_pos : rho_n i n > 0 :=
    lt_trans (by norm_num : (0 : ℝ) < 1) (rho_n_gt_one i h_sup n)
  -- growthRate_n i n = log(rho_n i n) >= log(max M 1)
  -- Since log is monotone on positives: rho_n i n >= max M 1 >= M
  have h_max_pos : max M 1 > 0 := lt_of_lt_of_le one_pos (le_max_right M 1)
  -- log(rho_n) >= log(max M 1) and both positive => rho_n >= max M 1 >= M
  -- Use: exp is monotone and exp(log(x)) = x for x > 0
  -- growthRate_n i n = log(rho_n i n) definitionally
  -- h_gr gives log(rho_n i n) >= log(max M 1)
  -- Since log is order-preserving on positives: rho_n i n >= max M 1 >= M
  have h_ge_max : rho_n i n ≥ max M 1 := by
    have : Real.log (rho_n i n) ≥ Real.log (max M 1) := by
      change growthRate_n i n ≥ _; exact h_gr
    exact (Real.log_le_log_iff h_max_pos h_rho_pos).mp this
  linarith [le_max_left M (1 : ℝ)]

/-- For any constant `c > 1`, spectral radii eventually exceed `c`.

    **Paper reference**: Key lemma for Proposition B.0 (Appendix B).
    **Proof strategy**: Direct consequence of `rho_n_tendsto_atTop`.
    Strict inequality follows from strict monotonicity of `rho_n`
    (Stage 2): for `n > N`, `rho_n > rho_{n-1} >= c`.
    **Key Mathlib4 API**: `Filter.tendsto_atTop_atTop`. -/
-- Carried in the signature, not used: the constant is carried for uniformity with the rest of the cascade. Exempted one declaration
-- at a time so that a future unused hypothesis is still reported.
@[nolint unusedArguments]
theorem rho_n_eventually_exceeds {I : Type*} [SelfActingCone I] [UnboundedRegime I] (i : I)
    (h_sup : isSupercritical i) (c : ℝ) (_hc : c > 1) :
    ∃ N : ℕ, ∀ n : ℕ, n > N → rho_n i n > c := by
  -- Filter.Tendsto at atTop atTop means: for any M, eventually >= M.
  -- Specialize to M = c + 1 (to get strict inequality easily), or use rho_n increasing.
  have h := rho_n_tendsto_atTop i h_sup
  rw [Filter.tendsto_atTop_atTop] at h
  obtain ⟨N, hN⟩ := h c
  -- For n > N: rho_n i n >= rho_n i N >= c, and rho_n is strictly increasing,
  -- so rho_n i n > rho_n i (n-1) >= ... >= rho_n i N >= c.
  -- But we need strict >. Since rho_n is strictly increasing (Stage 2),
  -- for n > N we have rho_n i n > rho_n i N >= c.
  refine ⟨N, fun n hn => ?_⟩
  have h_ge : rho_n i n ≥ c := hN n (le_of_lt hn)
  -- For strict inequality: rho_n i n >= rho_n i N >= c, and rho_n i n > rho_n i (n-1)
  -- Actually rho_n is strictly increasing, so n > N implies rho_n(n) > rho_n(N) >= c.
  have h_n_pos : n ≥ 1 := Nat.one_le_iff_ne_zero.mpr (by omega)
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  have h_m_ge_N : m ≥ N := by omega
  calc rho_n i (m + 1)
      > rho_n i m := rho_n_strictly_increasing i h_sup m
    _ ≥ c := hN m h_m_ge_N

end IST.Cascade

-- Verification: no sorry in this file
#check @IST.Cascade.growthRate_n_tendsto_atTop   -- Type confirmed
#check @IST.Cascade.rho_n_tendsto_atTop          -- Type confirmed
#check @IST.Cascade.rho_n_eventually_exceeds     -- Type confirmed
