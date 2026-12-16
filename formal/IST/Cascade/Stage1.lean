/-
  # IST/Cascade/Stage1.lean
  ## Amplification Cascade Stage 1: Orbit Norm Strictly Increasing

  **Paper reference**: Section 4.3 (Amplification Cascade), Appendix B.
  **Equations verified**: Eq (8) application; the setup for Proposition B.0.
  **Summary**: Proves that the orbit norm of any supercritical state is
  strictly increasing and diverges to infinity.

  ### Dependencies
  - `IST.SelfActingCone` (bundled axiom system)
  - Axiom II.4: spectral attainment equality `||T_i(i)|| = rho(T_i) * ||i||`
  - Axiom III.1: supercritical states have `rho > 1`
  - Axiom III.2: growth rate is strictly monotone in norm

  ### Proof chain (avoiding circularity)
  1. `selfApp_norm_gt`: single-step norm increase (no induction)
  2. `selfApp_preserves_supercritical`: supercriticality is preserved
  3. `orbit_stays_supercritical`: inductive closure
  4. `orbit_strictly_increasing`: `||i^{n+1}|| > ||i^n||` for all n
  5. `orbitNorm_tendsto_atTop`: divergence via geometric lower bound

  ### Level
  B -- fully machine-verified from abstract axioms, no sorry.
-/
import IST.SelfActingCone

namespace IST.Cascade

/-- Single-step norm amplification for supercritical states.

    **Paper reference**: Consequence of Eq (8) and Eq (12).
    **Proof strategy**: From Axiom III.1, `rho(T_x) > 1`. From Axiom II.4
    (equality), `||selfApp(x)|| = rho(T_x) * ||x||`. Since `||x|| > i_c > 0`,
    we have `rho * ||x|| > 1 * ||x|| = ||x||`.
    **Key Mathlib4 API**: `nlinarith` for the final arithmetic step. -/
theorem selfApp_norm_gt {I : Type*} [SelfActingCone I] (x : I) (h : isSupercritical x) :
    PointedCone.norm (AxiomGroupII.selfApp x) > PointedCone.norm x := by
  have h_rho : AxiomGroupII.spectralRadius x > 1 := supercritical_rho_gt_one x h
  have h_pos : PointedCone.norm x > 0 :=
    lt_trans (AxiomGroupIII.critThreshold_pos (I := I)) h
  rw [AxiomGroupII.spectral_attainment x]
  -- Goal: ρ(T_x) * ||x|| > ||x||
  -- Since ρ > 1 and ||x|| > 0: ρ * ||x|| > 1 * ||x|| = ||x||
  nlinarith

/-- Supercriticality is preserved by self-application.

    **Paper reference**: Implicit in the cascade construction of Section 4.3.
    **Proof strategy**: Chain `||selfApp(x)|| > ||x|| > i_c` using
    `selfApp_norm_gt` and the supercriticality hypothesis.
    **Key Mathlib4 API**: `lt_trans`. -/
theorem selfApp_preserves_supercritical {I : Type*} [SelfActingCone I] (x : I)
    (h : isSupercritical x) :
    isSupercritical (AxiomGroupII.selfApp x) := by
  unfold isSupercritical at h ⊢
  exact lt_trans h (selfApp_norm_gt x h)

/-- The entire orbit of a supercritical state remains supercritical.

    **Paper reference**: Prerequisite for Proposition B.0.
    **Proof strategy**: Induction on `n`. Base case is the hypothesis;
    inductive step applies `selfApp_preserves_supercritical`.
    **Key Mathlib4 API**: `Nat.rec` (structural induction). -/
theorem orbit_stays_supercritical {I : Type*} [SelfActingCone I] (i : I)
    (h_sup : isSupercritical i) : ∀ n : ℕ, isSupercritical (orbit i n) := by
  intro n
  induction n with
  | zero => exact h_sup
  | succ n ih =>
    show isSupercritical (selfIterate AxiomGroupII.selfApp (n + 1) i)
    simp [selfIterate]
    exact selfApp_preserves_supercritical _ ih

/-- Stage 1 main result: orbit norm is strictly increasing.

    **Paper reference**: Section 4.3, first stage of the amplification cascade.
    **Proof strategy**: Unfold `orbitNorm` and `orbit`, apply `selfApp_norm_gt`
    to the n-th iterate (which is supercritical by `orbit_stays_supercritical`).
    **Key Mathlib4 API**: `selfIterate`, `simp`. -/
theorem orbit_strictly_increasing {I : Type*} [SelfActingCone I] (i : I)
    (h_sup : isSupercritical i) (n : ℕ) :
    orbitNorm i (n + 1) > orbitNorm i n := by
  unfold orbitNorm orbit
  simp [selfIterate]
  exact selfApp_norm_gt _ (orbit_stays_supercritical i h_sup n)

/-- Orbit norm is weakly monotone increasing, derived from strict increase.

    **Proof strategy**: Induction on `Nat.le` relation; each step uses
    `orbit_strictly_increasing` to upgrade `le` via `le_of_lt` and transitivity.
    **Key Mathlib4 API**: `Monotone`, `Nat.le.step`. -/
private theorem orbitNorm_monotone {I : Type*} [SelfActingCone I] (i : I)
    (h_sup : isSupercritical i) : Monotone (orbitNorm i) := by
  intro m n hmn
  induction hmn with
  | refl => exact le_refl _
  | step h ih => exact le_of_lt (lt_of_le_of_lt ih (orbit_strictly_increasing i h_sup _))

/-- Each spectral radius along the orbit is at least the initial one.

    **Proof strategy**: For `n >= 1`, `orbitNorm i n > orbitNorm i 0` by strict
    monotonicity. Then `growthRate_strictMono` (Axiom III.2) gives
    `log(rho_n) > log(rho_0)`, and `log_lt_log_iff` converts to `rho_n >= rho_0`.
    **Key Mathlib4 API**: `Real.log_lt_log_iff`, `Nat.exists_eq_succ_of_ne_zero`. -/
private theorem rho_n_ge_rho_0_stage1 {I : Type*} [SelfActingCone I] (i : I)
    (h_sup : isSupercritical i) (n : ℕ) :
    rho_n i n ≥ rho_n i 0 := by
  by_cases hn : n = 0
  · subst hn; exact le_refl _
  · -- For n >= 1, orbit norm at n > orbit norm at 0
    have h_norm_gt : orbitNorm i n > orbitNorm i 0 := by
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
      exact lt_of_le_of_lt
        (orbitNorm_monotone i h_sup (Nat.zero_le k))
        (orbit_strictly_increasing i h_sup k)
    unfold orbitNorm at h_norm_gt
    unfold rho_n
    have h_pos_0 : AxiomGroupII.spectralRadius (orbit i 0) > 0 :=
      lt_trans (by norm_num : (0 : ℝ) < 1)
        (supercritical_rho_gt_one _ (orbit_stays_supercritical i h_sup 0))
    have h_pos_n : AxiomGroupII.spectralRadius (orbit i n) > 0 :=
      lt_trans (by norm_num : (0 : ℝ) < 1)
        (supercritical_rho_gt_one _ (orbit_stays_supercritical i h_sup n))
    exact le_of_lt ((Real.log_lt_log_iff h_pos_0 h_pos_n).mp
      (AxiomGroupIII.growthRate_strictMono (orbit i n) (orbit i 0) h_norm_gt))

/-- Geometric lower bound on orbit norm: `||i^n|| >= ||i|| * rho_0^n`.

    **Proof strategy**: Induction on `n`. At each step, `||i^{n+1}|| = rho_n * ||i^n||`
    by `orbitNorm_step`. Since `rho_n >= rho_0` (from `rho_n_ge_rho_0_stage1`),
    the product telescopes to `||i|| * rho_0^n`.
    **Key Mathlib4 API**: `pow_nonneg`, `mul_le_mul_of_nonneg_left`. -/
private theorem orbitNorm_geom_lower {I : Type*} [SelfActingCone I] (i : I)
    (h_sup : isSupercritical i) (n : ℕ) :
    orbitNorm i n ≥ orbitNorm i 0 * (rho_n i 0) ^ n := by
  induction n with
  | zero => simp [pow_zero, mul_one]
  | succ n ih =>
    rw [orbitNorm_step i n, pow_succ]
    have h_rho_ge : rho_n i n ≥ rho_n i 0 := rho_n_ge_rho_0_stage1 i h_sup n
    have h_rho0_pos : rho_n i 0 > 0 :=
      lt_trans (by norm_num : (0 : ℝ) < 1)
        (supercritical_rho_gt_one _ (orbit_stays_supercritical i h_sup 0))
    have h_norm_nonneg : orbitNorm i n ≥ 0 := PointedCone.norm_nonneg _
    have h_norm0_nonneg : orbitNorm i 0 ≥ 0 := PointedCone.norm_nonneg _
    have h_rho0n_nonneg : rho_n i 0 ^ n ≥ 0 := pow_nonneg (le_of_lt h_rho0_pos) n
    calc rho_n i n * orbitNorm i n
        ≥ rho_n i 0 * orbitNorm i n := by
          have := mul_le_mul_of_nonneg_right h_rho_ge h_norm_nonneg
          linarith
      _ ≥ rho_n i 0 * (orbitNorm i 0 * rho_n i 0 ^ n) := by
          have := mul_le_mul_of_nonneg_left ih (le_of_lt h_rho0_pos)
          linarith
      _ = orbitNorm i 0 * (rho_n i 0 ^ n * rho_n i 0) := by ring

/-- The orbit norm diverges to infinity (Stage 1 culmination).

    **Paper reference**: Section 4.3; prerequisite for Proposition B.0
    (Appendix B).
    **Proof strategy**: The orbit norm is monotone and admits the geometric
    lower bound `||i^n|| >= ||i|| * rho_0^n`. Since `rho_0 > 1`, the
    geometric sequence diverges, carrying the orbit norm to infinity.
    Uses `Filter.tendsto_atTop_atTop_of_monotone` with the explicit
    lower bound witness.
    **Key Mathlib4 API**: `Filter.tendsto_atTop_atTop_of_monotone`,
    `tendsto_pow_atTop_atTop_of_one_lt`. -/
theorem orbitNorm_tendsto_atTop {I : Type*} [SelfActingCone I] (i : I)
    (h_sup : isSupercritical i) :
    Filter.Tendsto (orbitNorm i) Filter.atTop Filter.atTop := by
  apply Filter.tendsto_atTop_atTop_of_monotone (orbitNorm_monotone i h_sup)
  intro b
  -- rho_0 > 1
  have h_rho0_gt_one : rho_n i 0 > 1 :=
    supercritical_rho_gt_one _ (orbit_stays_supercritical i h_sup 0)
  -- orbitNorm i 0 > 0
  have h_norm0_pos : orbitNorm i 0 > 0 :=
    lt_trans (AxiomGroupIII.critThreshold_pos (I := I)) h_sup
  -- rho_0^n -> infinity since rho_0 > 1
  have h_pow_tendsto : Filter.Tendsto (fun n : ℕ => (rho_n i 0) ^ n)
      Filter.atTop Filter.atTop :=
    tendsto_pow_atTop_atTop_of_one_lt h_rho0_gt_one
  -- orbitNorm i 0 * rho_0^n -> infinity (positive constant * divergent)
  rw [Filter.tendsto_atTop_atTop] at h_pow_tendsto
  obtain ⟨N, hN⟩ := h_pow_tendsto (b / orbitNorm i 0)
  refine ⟨N, ?_⟩
  -- orbitNorm i N >= orbitNorm i 0 * rho_0^N >= orbitNorm i 0 * (b / orbitNorm i 0) = b
  calc b = orbitNorm i 0 * (b / orbitNorm i 0) := by field_simp
    _ ≤ orbitNorm i 0 * (rho_n i 0) ^ N := by nlinarith [hN N (le_refl N)]
    _ ≤ orbitNorm i N := orbitNorm_geom_lower i h_sup N

end IST.Cascade

-- Verification: no sorry in this file
#check @IST.Cascade.selfApp_norm_gt              -- Type confirmed
#check @IST.Cascade.selfApp_preserves_supercritical -- Type confirmed
#check @IST.Cascade.orbit_stays_supercritical     -- Type confirmed
#check @IST.Cascade.orbit_strictly_increasing     -- Type confirmed
#check @IST.Cascade.orbitNorm_tendsto_atTop       -- Type confirmed
