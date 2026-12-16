/-
  # IST/Cascade/Stage2.lean
  ## Amplification Cascade Stage 2: Spectral Radii Strictly Increasing

  **Paper reference**: Section 4.3 (Amplification Cascade), Appendix B.
  **Equations verified**: Eq (B.1) (spectral chain inequality).
  **Summary**: Proves that the spectral radii `rho_n = rho(T_{i^n})` form a
  strictly increasing sequence along any supercritical orbit, and that the
  product of spectral radii admits a geometric lower bound.

  ### Dependencies
  - `IST.Cascade.Stage1`: orbit norm strictly increasing, `orbitNorm_tendsto_atTop`
  - Axiom III.2: `growthRate_strictMono` (log(rho) strictly monotone in norm)

  ### Level
  B -- fully machine-verified from abstract axioms, no sorry.
-/
import IST.Cascade.Stage1

namespace IST.Cascade

/-- All spectral radii along a supercritical orbit exceed 1.

    **Paper reference**: Consequence of Eq (12), Axiom III.1.
    **Proof strategy**: The orbit stays supercritical (Stage 1), and
    supercritical states have `rho > 1` by Axiom III.1.
    **Key Mathlib4 API**: Direct composition of `supercritical_rho_gt_one`
    and `orbit_stays_supercritical`. -/
theorem rho_n_gt_one {I : Type*} [SelfActingCone I] (i : I)
    (h_sup : isSupercritical i) (n : ℕ) :
    rho_n i n > 1 :=
  supercritical_rho_gt_one _ (orbit_stays_supercritical i h_sup n)

/-- Stage 2 main result: spectral radii are strictly increasing.

    **Paper reference**: Eq (B.1), the spectral chain inequality.
    **Proof strategy**: (1) Orbit norms are strictly increasing (Stage 1).
    (2) Axiom III.2 (`growthRate_strictMono`) gives `log(rho_{n+1}) > log(rho_n)`.
    (3) Since both spectral radii are positive (> 1 > 0), `log_lt_log_iff`
    converts the logarithmic inequality to `rho_n < rho_{n+1}`.
    **Key Mathlib4 API**: `Real.log_lt_log_iff`,
    `AxiomGroupIII.growthRate_strictMono`. -/
theorem rho_n_strictly_increasing {I : Type*} [SelfActingCone I] (i : I)
    (h_sup : isSupercritical i) (n : ℕ) :
    rho_n i (n + 1) > rho_n i n := by
  -- Step 1: orbit norms are strictly increasing (Stage 1)
  have h_norm : orbitNorm i (n + 1) > orbitNorm i n :=
    orbit_strictly_increasing i h_sup n
  -- Step 2: growth rate is strictly monotone in norm (Axiom III.2)
  -- orbitNorm = PointedCone.norm ∘ orbit, so unfold to get the right form
  unfold orbitNorm at h_norm
  have h_log : Real.log (AxiomGroupII.spectralRadius (orbit i (n + 1))) >
               Real.log (AxiomGroupII.spectralRadius (orbit i n)) :=
    AxiomGroupIII.growthRate_strictMono (orbit i (n + 1)) (orbit i n) h_norm
  -- Step 3: both spectral radii are > 1, hence > 0
  have h_pos_n : rho_n i n > 0 :=
    lt_trans (by norm_num : (0 : ℝ) < 1) (rho_n_gt_one i h_sup n)
  have h_pos_succ : rho_n i (n + 1) > 0 :=
    lt_trans (by norm_num : (0 : ℝ) < 1) (rho_n_gt_one i h_sup (n + 1))
  -- Step 4: log strictly monotone on positives: log a < log b ↔ a < b
  -- h_log : log(rho(n+1)) > log(rho(n)), i.e., log(rho(n)) < log(rho(n+1))
  -- Real.log_lt_log_iff : 0 < a → 0 < b → (log a < log b ↔ a < b)
  show rho_n i n < rho_n i (n + 1)
  unfold rho_n
  exact (Real.log_lt_log_iff h_pos_n h_pos_succ).mp h_log

/-- Spectral radii are bounded below by the initial value `rho_0`.

    **Proof strategy**: Induction on `n`; the inductive step combines
    the induction hypothesis with `rho_n_strictly_increasing`.
    **Key Mathlib4 API**: `linarith`. -/
theorem rho_n_ge_rho_0 {I : Type*} [SelfActingCone I] (i : I)
    (h_sup : isSupercritical i) (n : ℕ) :
    rho_n i n ≥ rho_n i 0 := by
  induction n with
  | zero => exact le_refl _
  | succ n ih =>
    have h_inc := rho_n_strictly_increasing i h_sup n
    linarith

/-- The partial product of spectral radii admits geometric lower bound.

    **Paper reference**: Used in the telescoping product formula of Appendix B.
    **Proof strategy**: Induction on `n`. Each factor `rho_k >= rho_0` by
    `rho_n_ge_rho_0`, so the product of n factors >= `rho_0^n`.
    **Key Mathlib4 API**: `Finset.prod_range_succ`, `mul_le_mul`,
    `Finset.prod_nonneg`. -/
theorem rho_product_lower {I : Type*} [SelfActingCone I] (i : I)
    (h_sup : isSupercritical i) (n : ℕ) :
    (Finset.range n).prod (fun k => rho_n i k) ≥ (rho_n i 0) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_range_succ, pow_succ]
    -- Goal: prod(range n) * rho_n(n) ≥ rho_0^n * rho_0
    have h_ge : rho_n i n ≥ rho_n i 0 := rho_n_ge_rho_0 i h_sup n
    have h_rho0_pos : rho_n i 0 > 0 := lt_trans (by norm_num : (0 : ℝ) < 1) (rho_n_gt_one i h_sup 0)
    have h_prod_nonneg : 0 ≤ (Finset.range n).prod (fun k => rho_n i k) :=
      Finset.prod_nonneg (fun k _ => le_of_lt (lt_trans (by norm_num : (0 : ℝ) < 1) (rho_n_gt_one i h_sup k)))
    -- prod(range n) ≥ rho_0^n and rho_n(n) ≥ rho_0, both factors nonneg
    exact mul_le_mul ih h_ge (le_of_lt h_rho0_pos) h_prod_nonneg

end IST.Cascade

-- Verification: no sorry in this file
#check @IST.Cascade.rho_n_gt_one                -- Type confirmed
#check @IST.Cascade.rho_n_strictly_increasing    -- Type confirmed
#check @IST.Cascade.rho_n_ge_rho_0              -- Type confirmed
#check @IST.Cascade.rho_product_lower           -- Type confirmed
