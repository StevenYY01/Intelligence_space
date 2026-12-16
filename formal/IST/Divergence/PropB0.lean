/-
  # IST/Divergence/PropB0.lean
  ## Proposition B.0: Super-Exponential Divergence from General Axioms

  **Paper reference**: Appendix B, Proposition B.0.
  **Equations verified**: Eqs (B.1), (B.2), (B.3).
  **Summary**: For any supercritical initial state `i_0` (with `||i_0|| > i_c`)
  and any constant `c > 1`, there exists `N` such that `||i^n|| > c^n` for all
  `n > N`. This is the central divergence result of IST, proved from abstract
  axioms (II.3, II.4, III.1, III.2) WITHOUT any model-specific assumptions.

  ### Dependencies
  - `IST.Cascade.Stage3`: spectral radii diverge (`rho_n_tendsto_atTop`,
    `rho_n_eventually_exceeds`)
  - Axiom II.4: spectral attainment equality (for `orbitNorm_step`)
  - Axiom III.1: supercritical threshold (for positivity of orbit norms)

  ### Proof strategy
  1. Cascade Stage 3: `rho_n -> infinity`, so for any `c > 1`, choose `N`
     with `rho_n > c^2` for all `n > N`.
  2. Axiom II.4 (equality): `||i^{n+1}|| = rho_n * ||i^n||`.
  3. The ratio `||i^n|| / c^n` is eventually increasing by factor `> c`
     at each step (since `rho_n > c^2` and the previous ratio is divided by `c`).
  4. Since the ratio is positive and growing, it eventually exceeds 1.
  5. Therefore `||i^n|| > c^n` for all sufficiently large `n`.

  ### Level
  B -- fully machine-verified from abstract axioms, no sorry.
-/
import IST.Cascade.Stage3

namespace IST.Divergence

/-- Telescoping product formula for orbit norm.

    **Paper reference**: Eq (B.2), `||i^n|| = ||i|| * prod_{k=0}^{n-1} rho_k`.
    **Proof strategy**: Induction on `n`. The step case uses `orbitNorm_step`
    (which encodes Axiom II.4 equality) and `Finset.prod_range_succ`.
    **Key Mathlib4 API**: `Finset.prod_range_succ`, `ring`. -/
theorem orbitNorm_product {I : Type*} [SelfActingCone I] (i : I) (n : ℕ) :
    orbitNorm i n = orbitNorm i 0 *
      (Finset.range n).prod (fun k => rho_n i k) := by
  induction n with
  | zero => simp [orbitNorm]
  | succ n ih =>
    rw [orbitNorm_step, ih, Finset.prod_range_succ]
    ring

/-- Eq (B.1): The spectral chain inequality.

    **Paper reference**: Eq (B.1),
    `rho(T_{i^n}) > rho(T_{i^{n-1}}) > ... > rho(T_{i_0}) > 1`.
    **Proof strategy**: The first conjunct (`rho_n > 1`) comes from
    `rho_n_gt_one` (Stage 2). The second (strict monotonicity) comes
    from `rho_n_strictly_increasing` (Stage 2).
    **Key Mathlib4 API**: `And.intro`. -/
theorem spectral_chain {I : Type*} [SelfActingCone I] (i : I)
    (h_sup : isSupercritical i) (n : ℕ) :
    rho_n i n > 1 ∧ (∀ k < n, rho_n i (k + 1) > rho_n i k) := by
  constructor
  · exact Cascade.rho_n_gt_one i h_sup n
  · intro k _
    exact Cascade.rho_n_strictly_increasing i h_sup k

/-- Eq (B.3): Logarithmic telescoping lower bound.

    **Paper reference**: Eq (B.3),
    `ln||i^n|| >= ln||i^N|| + (n - N) * ln(c)` for `n > N`.
    **Proof strategy**: Strong induction on `n`. At each step,
    `log(||i^{n+1}||) = log(rho_n) + log(||i^n||)` (from `orbitNorm_step`
    and `Real.log_mul`). Since `rho_n > c`, we have
    `log(rho_n) >= log(c)`, contributing one unit of `log(c)` per step.
    **Key Mathlib4 API**: `Real.log_mul`, `Real.log_le_log_iff`. -/
theorem telescoping_bound {I : Type*} [SelfActingCone I] (i : I)
    (h_sup : isSupercritical i) (c : ℝ) (hc : c > 1)
    (N : ℕ) (hN : ∀ n ≥ N, rho_n i n > c) (n : ℕ) (hn : n > N) :
    Real.log (orbitNorm i n) ≥
      Real.log (orbitNorm i N) + (n - N : ℤ) * Real.log c := by
  -- Proof by strong induction on n.
  -- Key facts: orbitNorm(k+1) = rho_k * orbitNorm(k), and rho_k > c for k >= N.
  have h_c_pos : c > 0 := lt_trans (by norm_num : (0 : ℝ) < 1) hc
  have h_logc_pos : Real.log c > 0 := Real.log_pos hc
  -- All orbit norms are positive (orbit stays supercritical, above critThreshold > 0)
  have h_orbitNorm_pos : ∀ k, orbitNorm i k > 0 := fun k =>
    lt_trans (AxiomGroupIII.critThreshold_pos (I := I))
      (Cascade.orbit_stays_supercritical i h_sup k)
  induction n with
  | zero => omega
  | succ m ih =>
    by_cases hm : m > N
    · -- Inductive case: m > N, so IH applies to m
      have h_ih := ih hm
      -- rho_m > c since m >= N (actually m > N >= N)
      have h_rho_gt_c : rho_n i m > c := hN m (by omega)
      have h_rho_pos : rho_n i m > 0 := lt_trans h_c_pos h_rho_gt_c
      have h_norm_m_pos : orbitNorm i m > 0 := h_orbitNorm_pos m
      -- log(orbitNorm(m+1)) = log(rho_m * orbitNorm(m)) = log(rho_m) + log(orbitNorm(m))
      have h_step : Real.log (orbitNorm i (m + 1)) =
          Real.log (rho_n i m) + Real.log (orbitNorm i m) := by
        rw [orbitNorm_step]
        exact Real.log_mul (ne_of_gt h_rho_pos) (ne_of_gt h_norm_m_pos)
      -- log(rho_m) >= log(c)
      have h_log_rho : Real.log (rho_n i m) ≥ Real.log c :=
        (Real.log_le_log_iff h_c_pos h_rho_pos).mpr (le_of_lt h_rho_gt_c)
      -- Cast arithmetic: ((m+1 : ℕ) - (N : ℕ) : ℤ) * log c
      --   = ((m : ℕ) - (N : ℕ) : ℤ) * log c + log c
      have h_cast_eq : ((↑(m + 1) - ↑N : ℤ) : ℝ) * Real.log c =
          ((↑m - ↑N : ℤ) : ℝ) * Real.log c + Real.log c := by
        have : (↑(m + 1) - ↑N : ℤ) = (↑m - ↑N : ℤ) + 1 := by omega
        rw [this]; push_cast; ring
      rw [h_step, h_cast_eq]
      linarith
    · -- Base case: m + 1 > N but not m > N, so m = N
      have hm_eq : m = N := by omega
      -- rho_m > c since m = N >= N
      have h_rho_gt_c : rho_n i m > c := hN m (by omega)
      have h_rho_pos : rho_n i m > 0 := lt_trans h_c_pos h_rho_gt_c
      have h_norm_m_pos : orbitNorm i m > 0 := h_orbitNorm_pos m
      have h_step : Real.log (orbitNorm i (m + 1)) =
          Real.log (rho_n i m) + Real.log (orbitNorm i m) := by
        rw [orbitNorm_step]
        exact Real.log_mul (ne_of_gt h_rho_pos) (ne_of_gt h_norm_m_pos)
      have h_log_rho : Real.log (rho_n i m) ≥ Real.log c :=
        (Real.log_le_log_iff h_c_pos h_rho_pos).mpr (le_of_lt h_rho_gt_c)
      -- Since m = N: orbitNorm i m = orbitNorm i N
      have h_norm_eq : orbitNorm i m = orbitNorm i N := by rw [hm_eq]
      -- (m+1 - N : Z) * log c = 1 * log c = log c
      have h_cast_eq : ((↑(m + 1) - ↑N : ℤ) : ℝ) = 1 := by
        have : (↑(m + 1) - ↑N : ℤ) = 1 := by omega
        exact_mod_cast this
      rw [h_step, h_norm_eq, h_cast_eq, one_mul]
      linarith

/-- Auxiliary growth lemma: orbit norm admits a geometric lower bound.

    **Paper reference**: Intermediate step in the proof of Proposition B.0.
    **Proof strategy**: Induction on `n`. For `n >= N+2`, each step multiplies
    by `rho_n > c`, so `||i^n|| >= ||i^{N+2}|| * c^{n-(N+2)}`. The inductive
    step uses `orbitNorm_step` and `mul_le_mul_of_nonneg_right`.
    **Key Mathlib4 API**: `pow_succ`, `nlinarith`. -/
private theorem orbitNorm_ratio_growth {I : Type*} [SelfActingCone I] (i : I)
    (_h_sup : isSupercritical i) (c : ℝ) (hc : c > 1)
    (N : ℕ) (hN : ∀ n > N, rho_n i n > c) (n : ℕ) (hn : n ≥ N + 2) :
    orbitNorm i n ≥ orbitNorm i (N + 2) * c ^ (n - (N + 2)) := by
  induction n with
  | zero => omega
  | succ m ih =>
    by_cases hm_eq : m + 1 = N + 2
    · -- Base: m + 1 = N + 2, so n - (N+2) = 0
      rw [hm_eq]
      simp [pow_zero, mul_one]
    · -- Inductive step: m + 1 > N + 2, so m ≥ N + 2
      have hm_ge : m ≥ N + 2 := by omega
      have hm_gt_N : m > N := by omega
      have h_rho : rho_n i m > c := hN m hm_gt_N
      have h_c_pos : c > 0 := lt_trans (by norm_num : (0 : ℝ) < 1) hc
      -- orbitNorm (m+1) = rho_m * orbitNorm m ≥ c * orbitNorm m
      --   ≥ c * (orbitNorm (N+2) * c^{m-(N+2)})  [IH]
      --   = orbitNorm (N+2) * c^{m+1-(N+2)}
      have h_ih := ih hm_ge
      have h_norm_nonneg : orbitNorm i (N + 2) ≥ 0 := PointedCone.norm_nonneg _
      have h_pow_nonneg : c ^ (m - (N + 2)) ≥ 0 := pow_nonneg (le_of_lt h_c_pos) _
      rw [orbitNorm_step]
      have h_step_val : m + 1 - (N + 2) = (m - (N + 2)) + 1 := by omega
      rw [h_step_val, pow_succ]
      -- Goal: rho_n i m * orbitNorm i m ≥ orbitNorm i (N + 2) * (c ^ (m - (N + 2)) * c)
      -- From: rho_n i m > c and orbitNorm i m ≥ orbitNorm i (N+2) * c^{m-(N+2)}
      have h_orbitNorm_nonneg : (0 : ℝ) ≤ orbitNorm i m := PointedCone.norm_nonneg _
      calc rho_n i m * orbitNorm i m
          ≥ c * orbitNorm i m :=
            mul_le_mul_of_nonneg_right (le_of_lt h_rho) h_orbitNorm_nonneg
        _ ≥ c * (orbitNorm i (N + 2) * c ^ (m - (N + 2))) := by
            nlinarith [h_ih, h_c_pos]
        _ = orbitNorm i (N + 2) * (c ^ (m - (N + 2)) * c) := by ring

/-- **PROPOSITION B.0**: Super-exponential divergence of supercritical orbits.

    **Paper reference**: Appendix B, Proposition B.0 -- the central
    divergence theorem of IST.
    **Statement**: For any supercritical `i_0` and any `c > 1`, there exists
    `N` such that `||i^n|| > c^n` for all `n > N`.
    **Proof strategy**: (1) Choose `N` such that `rho_k > c^2` for `k > N`
    (via `rho_n_eventually_exceeds` from Stage 3). (2) Use the growth lemma
    with `c^2` to get `||i^n|| >= A * (c^2)^{n-M}` where `A = ||i^M|| > 0`.
    (3) Split the exponent: `(c^2)^{n-M} = c^{n-2M} * c^n`. (4) Show
    `A * c^{n-2M} > 1` for `n` large enough (using `tendsto_pow_atTop`).
    (5) Conclude `||i^n|| >= A * c^{n-2M} * c^n > 1 * c^n = c^n`.
    **Key Mathlib4 API**: `tendsto_pow_atTop_atTop_of_one_lt`,
    `pow_le_pow_right`, `mul_div_cancel`. -/
theorem prop_B0 {I : Type*} [SelfActingCone I] [UnboundedRegime I] (i : I)
    (h_sup : isSupercritical i) :
    SuperExponentialGrowth (orbitNorm i) := by
  -- SuperExponentialGrowth = ∀ c > 1, ∃ N, ∀ n > N, orbitNorm i n > c^n
  intro c hc
  have h_c_pos : c > 0 := lt_trans (by norm_num : (0 : ℝ) < 1) hc
  have h_c2_gt_one : c ^ 2 > 1 := by nlinarith
  -- Step 1: Choose N such that ρ_k > c² for all k > N.
  -- Using c² gives quadratic-rate growth in the ratio orbitNorm/c^n.
  obtain ⟨N, hN_c2⟩ := Cascade.rho_n_eventually_exceeds i h_sup (c ^ 2) h_c2_gt_one
  -- Also need rho_k > c for the growth lemma:
  have hN_c : ∀ n > N, rho_n i n > c := fun n hn => by
    have := hN_c2 n hn; nlinarith
  -- Step 2: Set M = N + 2. The growth lemma gives:
  --   orbitNorm i n ≥ orbitNorm i M * c^{n-M} for n ≥ M.
  -- But we actually get stronger: rho_k > c² means each step multiplies by > c²,
  -- so orbitNorm i n ≥ orbitNorm i M * (c²)^{n-M} for n ≥ M.
  -- This means orbitNorm i n ≥ A * c^{2(n-M)} where A = orbitNorm i M > 0.
  -- Need: A * c^{2(n-M)} > c^n, i.e., A > c^{n-2(n-M)} = c^{2M-n}.
  -- For n > 2M: c^{2M-n} < 1. If A ≥ 1 we're immediately done.
  -- Otherwise: since c^{2M-n} → 0, pick n large enough.
  set M := N + 2 with hM_def
  have h_A_pos : orbitNorm i M > 0 :=
    lt_trans (AxiomGroupIII.critThreshold_pos (I := I))
      (Cascade.orbit_stays_supercritical i h_sup M)
  -- Step 3: Use c^K → ∞ to find K with c^K > 1/A, i.e., A * c^K > 1.
  -- Then for n ≥ M + K with n > 2M: orbitNorm i n ≥ A * c^{2(n-M)} > c^n.
  have h_pow_tendsto := tendsto_pow_atTop_atTop_of_one_lt hc
  rw [Filter.tendsto_atTop_atTop] at h_pow_tendsto
  obtain ⟨K, hK⟩ := h_pow_tendsto (1 / orbitNorm i M)
  -- hK : ∀ k ≥ K, c^k ≥ 1/A, i.e., A * c^k ≥ 1.
  -- Step 4: For n > max(2*M, M+K), use growth with c²:
  --   orbitNorm i n ≥ A * (c²)^{n-M} = A * c^{2(n-M)}.
  -- We show orbitNorm i n > c^n by:
  --   A * c^{2(n-M)} ≥ (A * c^{n-2M}) * c^n   [splitting the exponent]
  --   and A * c^{n-2M} ≥ 1 for n-2M ≥ K.
  -- For the growth lemma with c²:
  have h_growth_c2 : ∀ n ≥ M, orbitNorm i n ≥ orbitNorm i M * (c ^ 2) ^ (n - M) := by
    intro n hn
    -- Use orbitNorm_ratio_growth with c² instead of c
    -- We need hN_c2 : ∀ n > N, rho_n i n > c²
    exact orbitNorm_ratio_growth i h_sup (c ^ 2) h_c2_gt_one N hN_c2 n (by omega)
  -- Use n - 2M ≥ K + 1 so c^{n-2M} > c^K ≥ 1/A, giving strict A * c^{n-2M} > 1.
  refine ⟨max (2 * M + K + 1) M, fun n hn => ?_⟩
  have hn_ge_M : n ≥ M := by omega
  have hn_minus : n - 2 * M ≥ K + 1 := by omega
  -- orbitNorm i n ≥ A * (c²)^{n-M}
  have h1 := h_growth_c2 n hn_ge_M
  -- (c²)^{n-M} = c^{2*(n-M)}
  have h_pow_sq : (c ^ 2) ^ (n - M) = c ^ (2 * (n - M)) := by
    rw [← pow_mul]
  -- c^{2*(n-M)} = c^{n-2M} * c^n   [since 2(n-M) = (n-2M) + n for n ≥ 2M]
  have h_exp_split : 2 * (n - M) = (n - 2 * M) + n := by omega
  have h_pow_split : c ^ (2 * (n - M)) = c ^ (n - 2 * M) * c ^ n := by
    rw [h_exp_split, pow_add]
  -- c^{n-2M} > 1/A (strictly, since n-2M ≥ K+1 and c^{K+1} > c^K ≥ 1/A)
  have h_cK_ge : c ^ K ≥ 1 / orbitNorm i M := by
    have := hK K (le_refl K); linarith
  have h_cK1_gt : c ^ (n - 2 * M) > 1 / orbitNorm i M := by
    have h_pow_mono : c ^ (K + 1) > c ^ K := by
      have : c ^ (K + 1) = c ^ K * c := by ring
      nlinarith [pow_pos h_c_pos K]
    have h_pow_le : c ^ (K + 1) ≤ c ^ (n - 2 * M) := by
      exact pow_le_pow_right₀ (le_of_lt hc) hn_minus
    linarith
  -- A * c^{n-2M} > 1 (strictly)
  have h_A_cK : orbitNorm i M * c ^ (n - 2 * M) > 1 := by
    have : 1 / orbitNorm i M < c ^ (n - 2 * M) := h_cK1_gt
    have : orbitNorm i M * (1 / orbitNorm i M) = 1 := mul_div_cancel₀ 1 (ne_of_gt h_A_pos)
    nlinarith [pow_pos h_c_pos (n - 2 * M)]
  have h_cn_pos : c ^ n > 0 := pow_pos h_c_pos n
  -- Final calculation:
  calc orbitNorm i n
      ≥ orbitNorm i M * (c ^ 2) ^ (n - M) := h1
    _ = orbitNorm i M * c ^ (2 * (n - M)) := by rw [h_pow_sq]
    _ = orbitNorm i M * (c ^ (n - 2 * M) * c ^ n) := by rw [h_pow_split]
    _ = (orbitNorm i M * c ^ (n - 2 * M)) * c ^ n := by ring
    _ > 1 * c ^ n := by nlinarith
    _ = c ^ n := by ring

end IST.Divergence

-- Verification: no sorry in this file
#check @IST.Divergence.orbitNorm_product    -- Type confirmed
#check @IST.Divergence.spectral_chain       -- Type confirmed
#check @IST.Divergence.telescoping_bound    -- Type confirmed
#check @IST.Divergence.prop_B0             -- Type confirmed
