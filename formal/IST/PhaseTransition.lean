/-
  # IST/PhaseTransition.lean
  ## Theorem 1 at zero drive: the undriven phase transition

  **Paper reference**: Section 7.1, Theorem 1(c), and the divergence of
  Theorem 1(a) at zero drive, whose super-exponential rate is Proposition B.0
  under Axiom III.3a.
  **Summary**: Proves that the critical threshold `i_c` induces a sharp phase
  transition: subcritical orbits (`||i_0|| < i_c`) converge to zero,
  while supercritical orbits (`||i_0|| > i_c`) diverge super-exponentially.

  ### Dependencies
  - `IST.Divergence.PropB0`: super-exponential divergence (supercritical case)
  - Axiom II.4: spectral attainment equality (for both directions)
  - Axiom III.1: `rho < 1` for subcritical, `rho > 1` for supercritical
  - Axiom III.2: `growthRate_strictMono` (for `subcritical_rho_pos`)

  ### Key technical contributions
  - `subcritical_rho_pos`: proves `rho(T_i) > 0` for subcritical states with
    `||i|| > 0`, using a cone scaling argument and proof by contradiction.
  - `orbitNorm_le_geometric`: geometric upper bound `||i^n|| <= ||i|| * rho_0^n`.
  - `thm1_undriven_subcritical`: convergence to 0 via squeeze theorem.
  - `thm1_undriven_supercritical`: direct corollary of Proposition B.0, and so
    carries `[UnboundedRegime I]`.

  ### Level
  B -- fully machine-verified from abstract axioms, no sorry.
-/
import IST.Divergence.PropB0

namespace IST

/-- Subcriticality is preserved along the orbit.

    **Paper reference**: Prerequisite for Theorem 1(a).
    **Proof strategy**: Induction on `n`. At each step, `rho_n < 1`
    (by `subcritical_rho_lt_one`), so `||i^{n+1}|| = rho_n * ||i^n|| <= ||i^n|| < i_c`.
    **Key Mathlib4 API**: `mul_le_of_le_one_left`. -/
theorem orbit_stays_subcritical {I : Type*} [SelfActingCone I] (i₀ : I) (h : isSubcritical i₀)
    (n : ℕ) : isSubcritical (orbit i₀ n) := by
  induction n with
  | zero => exact h
  | succ n ih =>
    unfold isSubcritical at ih ⊢
    rw [show PointedCone.norm (orbit i₀ (n + 1)) =
      rho_n i₀ n * PointedCone.norm (orbit i₀ n) from orbitNorm_step i₀ n]
    calc rho_n i₀ n * PointedCone.norm (orbit i₀ n)
        ≤ PointedCone.norm (orbit i₀ n) :=
          mul_le_of_le_one_left (PointedCone.norm_nonneg _)
            (le_of_lt (subcritical_rho_lt_one (orbit i₀ n) ih))
      _ < AxiomGroupIII.critThreshold (I := I) := ih

/-- Orbit norm is non-increasing for subcritical orbits.

    **Proof strategy**: `||i^{n+1}|| = rho_n * ||i^n|| <= ||i^n||` since
    `rho_n < 1` by `subcritical_rho_lt_one`.
    **Key Mathlib4 API**: `mul_le_of_le_one_left`. -/
theorem orbitNorm_nonincreasing {I : Type*} [SelfActingCone I] (i₀ : I)
    (h : isSubcritical i₀) (n : ℕ) :
    orbitNorm i₀ (n + 1) ≤ orbitNorm i₀ n := by
  rw [orbitNorm_step i₀ n]
  exact mul_le_of_le_one_left (PointedCone.norm_nonneg _)
    (le_of_lt (subcritical_rho_lt_one (orbit i₀ n) (orbit_stays_subcritical i₀ h n)))

/-- Orbit norm is bounded above by the initial norm.

    **Proof strategy**: Induction on `n`; the step applies
    `orbitNorm_nonincreasing` and transitivity.
    **Key Mathlib4 API**: `le_trans`. -/
private theorem orbitNorm_le_initial {I : Type*} [SelfActingCone I] (i₀ : I)
    (h : isSubcritical i₀) (n : ℕ) : orbitNorm i₀ n ≤ orbitNorm i₀ 0 := by
  induction n with
  | zero => exact le_refl _
  | succ n ih => exact le_trans (orbitNorm_nonincreasing i₀ h n) ih

/-- For `n >= 1` with positive initial norm, orbit norm is strictly below initial.

    **Proof strategy**: The first step gives strict decrease since `rho_0 < 1`
    and `||i_0|| > 0`. For `n > 1`, chain `||i^n|| <= ||i^1|| < ||i^0||`.
    **Key Mathlib4 API**: `mul_lt_of_lt_one_left`. -/
private theorem orbitNorm_lt_initial {I : Type*} [SelfActingCone I] (i₀ : I)
    (h : isSubcritical i₀) (h_pos : PointedCone.norm i₀ > 0) (n : ℕ) (hn : n ≥ 1) :
    orbitNorm i₀ n < orbitNorm i₀ 0 := by
  have h1 : orbitNorm i₀ 1 < orbitNorm i₀ 0 := by
    rw [orbitNorm_step i₀ 0]
    exact mul_lt_of_lt_one_left h_pos (subcritical_rho_lt_one i₀ h)
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  calc orbitNorm i₀ (k + 1)
      ≤ orbitNorm i₀ 1 := by
        induction k with
        | zero => exact le_refl _
        | succ j ih =>
          exact le_trans (orbitNorm_nonincreasing i₀ h (j + 1)) (ih (by omega))
    _ < orbitNorm i₀ 0 := h1

/-- Subcritical states with positive norm have strictly positive spectral radius.

    **Paper reference**: Technical lemma needed for Theorem 1(a) geometric bound.
    **Proof strategy**: Proof by contradiction. Suppose `rho(i) = 0`. Construct
    a scaled state `k = smul(s, i)` with `s > 1` but `s * ||i|| < i_c` (so `k`
    is still subcritical). Then `growthRate_strictMono` gives
    `log(rho(k)) > log(rho(i)) = log(0) = 0`, implying `rho(k) > 1`. But `k`
    is subcritical, so `rho(k) < 1` -- contradiction.
    **Key Mathlib4 API**: `PointedCone.smul`, `PointedCone.norm_smul`,
    `Real.log_zero`, `div_pos`. -/
private theorem subcritical_rho_pos {I : Type*} [SelfActingCone I] (i : I)
    (h_sub : isSubcritical i) (h_pos : PointedCone.norm i > 0) :
    AxiomGroupII.spectralRadius i > 0 := by
  by_contra h_not_pos
  push_neg at h_not_pos
  -- h_not_pos : spectralRadius i ≤ 0. Combined with nonneg, rho = 0.
  have h_rho_zero : AxiomGroupII.spectralRadius i = 0 :=
    le_antisymm h_not_pos (AxiomGroupII.spectralRadius_nonneg i)
  -- Construct k = smul(s, i) with s > 1 and s * ||i|| < critThreshold.
  -- Use s = (||i|| + critThreshold) / (2 * ||i||).
  set s := (PointedCone.norm i + AxiomGroupIII.critThreshold (I := I)) / (2 * PointedCone.norm i)
    with hs_def
  have h_two_norm_pos : 2 * PointedCone.norm i > 0 := by linarith
  have h_s_pos : s > 0 := by
    apply div_pos
    · linarith [AxiomGroupIII.critThreshold_pos (I := I)]
    · exact h_two_norm_pos
  -- s > 1: equivalent to ||i|| + crit > 2 * ||i||, i.e., crit > ||i||.
  have h_s_gt_one : s > 1 := by
    rw [gt_iff_lt, hs_def, lt_div_iff₀ h_two_norm_pos]
    unfold isSubcritical at h_sub
    linarith
  -- s * ||i|| < critThreshold:
  -- s * ||i|| = (||i|| + crit) / 2 < crit iff ||i|| + crit < 2*crit iff ||i|| < crit.
  have h_s_norm : s * PointedCone.norm i < AxiomGroupIII.critThreshold (I := I) := by
    have h_norm_ne : (PointedCone.norm i : ℝ) ≠ 0 := ne_of_gt h_pos
    unfold isSubcritical at h_sub
    rw [hs_def]; field_simp; linarith
  set k := PointedCone.smul s i with hk_def
  have h_norm_k : PointedCone.norm k = s * PointedCone.norm i :=
    PointedCone.norm_smul s i h_s_pos
  -- k is subcritical:
  have h_k_sub : isSubcritical k := by
    unfold isSubcritical; rw [h_norm_k]; exact h_s_norm
  -- ||k|| > ||i||:
  have h_norm_k_gt : PointedCone.norm k > PointedCone.norm i := by
    rw [h_norm_k]
    have : s * PointedCone.norm i > 1 * PointedCone.norm i := by
      exact mul_lt_mul_of_pos_right h_s_gt_one h_pos
    linarith
  -- growthRate_strictMono(k, i): log(rho(k)) > log(rho(i))
  have h_log := AxiomGroupIII.growthRate_strictMono k i h_norm_k_gt
  -- rho(i) = 0, so log(rho(i)) = Real.log 0 = 0
  rw [h_rho_zero, Real.log_zero] at h_log
  -- h_log : log(rho(k)) > 0, so rho(k) > 1
  have h_rho_k_gt_one : AxiomGroupII.spectralRadius k > 1 := by
    by_contra h_le
    push_neg at h_le
    -- rho(k) ≤ 1. If rho(k) ≤ 0: log ≤ 0, contradicting h_log.
    -- If 0 < rho(k) ≤ 1: log ≤ 0, contradicting h_log.
    rcases eq_or_lt_of_le (AxiomGroupII.spectralRadius_nonneg k) with h0 | h0_pos
    · rw [← h0, Real.log_zero] at h_log; linarith
    · have := Real.log_le_log h0_pos h_le
      rw [Real.log_one] at this; linarith
  -- But k is subcritical, so rho(k) < 1. Contradiction.
  have h_rho_k_lt_one := subcritical_rho_lt_one k h_k_sub
  linarith

/-- Spectral radius along a subcritical orbit is bounded by the initial value.

    **Proof strategy**: For `n >= 1`, `||i_0|| > ||i^n||` (by `orbitNorm_lt_initial`).
    Then `growthRate_strictMono` gives `log(rho_0) > log(rho_n)`. Proof by
    contradiction: if `rho_0 < rho_n`, the log inequality is reversed.
    **Key Mathlib4 API**: `Real.log_lt_log`, `subcritical_rho_pos`. -/
private theorem rho_n_le_rho_zero {I : Type*} [SelfActingCone I] (i₀ : I)
    (h : isSubcritical i₀) (h_pos : PointedCone.norm i₀ > 0) (n : ℕ) :
    rho_n i₀ n ≤ AxiomGroupII.spectralRadius i₀ := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact le_refl _
  · -- n >= 1: ||orbit n|| < ||i_0||
    have h_lt : orbitNorm i₀ n < orbitNorm i₀ 0 := orbitNorm_lt_initial i₀ h h_pos n hn
    unfold rho_n
    have h_norm_strict : PointedCone.norm i₀ > PointedCone.norm (orbit i₀ n) := by
      unfold orbitNorm at h_lt; simpa [orbit, selfIterate] using h_lt
    have h_log := AxiomGroupIII.growthRate_strictMono i₀ (orbit i₀ n) h_norm_strict
    -- h_log : log(rho(i_0)) > log(rho(orbit n)). Show rho(orbit n) ≤ rho(i_0).
    -- By contradiction: if rho(i_0) < rho(orbit n), derive log contradiction.
    by_contra h_not_le
    push_neg at h_not_le
    -- h_not_le : spectralRadius i₀ < spectralRadius (orbit i₀ n)
    have h0_pos : AxiomGroupII.spectralRadius i₀ > 0 := subcritical_rho_pos i₀ h h_pos
    exact absurd (Real.log_lt_log h0_pos h_not_le) (not_lt.mpr (le_of_lt h_log))

/-- Orbit norm is bounded above by a geometric sequence.

    **Paper reference**: Key bound for Theorem 1(a) squeeze argument.
    **Proof strategy**: Case split on `||i_0|| = 0` (trivial) vs `||i_0|| > 0`.
    In the positive case, induction on `n`: each step uses
    `rho_n <= rho_0` (from `rho_n_le_rho_zero`) to bound
    `||i^{n+1}|| = rho_n * ||i^n|| <= rho_0 * (||i_0|| * rho_0^n)`.
    **Key Mathlib4 API**: `mul_le_mul_of_nonneg_left`,
    `mul_le_mul_of_nonneg_right`, `pow_nonneg`. -/
private theorem orbitNorm_le_geometric {I : Type*} [SelfActingCone I] (i₀ : I)
    (h : isSubcritical i₀) (n : ℕ) :
    orbitNorm i₀ n ≤ orbitNorm i₀ 0 * (AxiomGroupII.spectralRadius i₀) ^ n := by
  rcases eq_or_lt_of_le (PointedCone.norm_nonneg i₀) with h0 | h_pos
  · -- norm(i_0) = 0: orbitNorm n <= orbitNorm 0 = 0 = 0 * anything
    have : orbitNorm i₀ 0 = 0 := by simp [orbitNorm, orbit, selfIterate]; linarith
    rw [this, zero_mul]
    linarith [orbitNorm_le_initial i₀ h n, PointedCone.norm_nonneg (orbit i₀ n),
              show orbitNorm i₀ 0 = 0 from this]
  · induction n with
    | zero => simp
    | succ n ih =>
      rw [orbitNorm_step i₀ n, pow_succ]
      have h_rho_bound := rho_n_le_rho_zero i₀ h h_pos n
      have h_rho_nn : (0 : ℝ) ≤ rho_n i₀ n := AxiomGroupII.spectralRadius_nonneg _
      have h_pow_nn : (0 : ℝ) ≤ AxiomGroupII.spectralRadius i₀ ^ n :=
        pow_nonneg (AxiomGroupII.spectralRadius_nonneg _) n
      calc rho_n i₀ n * orbitNorm i₀ n
          ≤ rho_n i₀ n * (orbitNorm i₀ 0 * AxiomGroupII.spectralRadius i₀ ^ n) :=
            mul_le_mul_of_nonneg_left ih h_rho_nn
        _ ≤ AxiomGroupII.spectralRadius i₀ *
            (orbitNorm i₀ 0 * AxiomGroupII.spectralRadius i₀ ^ n) :=
            mul_le_mul_of_nonneg_right h_rho_bound
              (mul_nonneg (PointedCone.norm_nonneg _) h_pow_nn)
        _ = orbitNorm i₀ 0 *
            (AxiomGroupII.spectralRadius i₀ ^ n * AxiomGroupII.spectralRadius i₀) := by
            ring

/-- Orbit norm stays strictly positive for subcritical states with positive initial norm.

    **Proof strategy**: Induction on `n`. At each step,
    `||i^{n+1}|| = rho_n * ||i^n||`, and both factors are positive:
    `rho_n > 0` by `subcritical_rho_pos`, `||i^n|| > 0` by induction.
    **Key Mathlib4 API**: `mul_pos`. -/
private theorem orbitNorm_pos_of_pos {I : Type*} [SelfActingCone I] (i₀ : I)
    (h : isSubcritical i₀) (h_pos : PointedCone.norm i₀ > 0) (n : ℕ) :
    orbitNorm i₀ n > 0 := by
  induction n with
  | zero => exact h_pos
  | succ n ih =>
    rw [orbitNorm_step i₀ n]
    exact mul_pos
      (subcritical_rho_pos (orbit i₀ n) (orbit_stays_subcritical i₀ h n) ih)
      ih

/-- Orbit norm is strictly decreasing for subcritical states with positive initial norm.

    **Proof strategy**: `||i^{n+1}|| = rho_n * ||i^n||`. Since `rho_n < 1`
    (subcritical) and `||i^n|| > 0` (from `orbitNorm_pos_of_pos`), the
    product is strictly less than `||i^n||`.
    **Key Mathlib4 API**: `mul_lt_of_lt_one_left`. -/
theorem orbitNorm_strictly_decreasing {I : Type*} [SelfActingCone I] (i₀ : I)
    (h : isSubcritical i₀) (h_pos : PointedCone.norm i₀ > 0) (n : ℕ) :
    orbitNorm i₀ (n + 1) < orbitNorm i₀ n := by
  rw [orbitNorm_step i₀ n]
  have h_rho_lt : rho_n i₀ n < 1 :=
    subcritical_rho_lt_one (orbit i₀ n) (orbit_stays_subcritical i₀ h n)
  exact mul_lt_of_lt_one_left (orbitNorm_pos_of_pos i₀ h h_pos n) h_rho_lt

/-- **Theorem 1(a)**: Subcritical convergence -- orbit norm tends to 0.

    **Paper reference**: Section 7.1, Theorem 1(c).
    **Proof strategy**: Squeeze theorem with lower bound `0 <= ||i^n||`
    and upper bound `||i^n|| <= ||i_0|| * rho_0^n`. Since `0 < rho_0 < 1`,
    the geometric sequence `rho_0^n -> 0`, and so does `||i^n||`.
    **Key Mathlib4 API**: `squeeze_zero`,
    `tendsto_pow_atTop_nhds_zero_of_lt_one`,
    `Filter.Tendsto.const_mul`. -/
theorem thm1_undriven_subcritical {I : Type*} [SelfActingCone I] (i₀ : I) (h : isSubcritical i₀) :
    Filter.Tendsto (orbitNorm i₀) Filter.atTop (nhds 0) := by
  apply squeeze_zero
  · intro n; exact PointedCone.norm_nonneg (orbit i₀ n)
  · intro n; exact orbitNorm_le_geometric i₀ h n
  · have h_pow := tendsto_pow_atTop_nhds_zero_of_lt_one
      (AxiomGroupII.spectralRadius_nonneg i₀) (subcritical_rho_lt_one i₀ h)
    have h_mul := h_pow.const_mul (orbitNorm i₀ 0)
    simp only [mul_zero] at h_mul; exact h_mul

/-- **Theorem 1(b)**: Supercritical divergence -- super-exponential growth.

    **Paper reference**: Section 7.1, Theorem 1(a) at zero drive, at the rate of
    Proposition B.0 under Axiom III.3a.
    **Proof strategy**: Direct application of Proposition B.0.
    **Key Mathlib4 API**: `Divergence.prop_B0`. -/
theorem thm1_undriven_supercritical {I : Type*} [SelfActingCone I] [UnboundedRegime I] (i₀ : I)
    (h : isSupercritical i₀) :
    SuperExponentialGrowth (orbitNorm i₀) :=
  Divergence.prop_B0 i₀ h

/-- **Theorem 1 at zero drive, both branches**: the phase transition dichotomy.

    **Paper reference**: Section 7.1, Theorem 1(a) and (c) at zero drive.
    **Statement**: For `||i_0|| != i_c`, either (a) `||i_0|| < i_c` implies
    `||i^n|| -> 0`, or (b) `||i_0|| > i_c` implies super-exponential growth.
    No intermediate behavior exists -- this is a sharp phase transition.
    **Key Mathlib4 API**: `And.intro`. -/
-- Carried in the signature, not used: the two branches are proved separately; neither needs the disequality. Exempted one declaration
-- at a time so that a future unused hypothesis is still reported.
@[nolint unusedArguments]
theorem thm1_undriven_phase_transition {I : Type*} [SelfActingCone I] [UnboundedRegime I] (i₀ : I)
    (_h_ne : PointedCone.norm i₀ ≠ (AxiomGroupIII.critThreshold (I := I))) :
    (isSubcritical i₀ → Filter.Tendsto (orbitNorm i₀) Filter.atTop (nhds 0)) ∧
    (isSupercritical i₀ → SuperExponentialGrowth (orbitNorm i₀)) :=
  ⟨thm1_undriven_subcritical i₀, thm1_undriven_supercritical i₀⟩

end IST

-- Verification: no sorry in this file
#check @IST.orbit_stays_subcritical          -- Type confirmed
#check @IST.orbitNorm_strictly_decreasing     -- Type confirmed
#check @IST.thm1_undriven_subcritical                 -- Type confirmed
#check @IST.thm1_undriven_supercritical               -- Type confirmed
#check @IST.thm1_undriven_phase_transition            -- Type confirmed
