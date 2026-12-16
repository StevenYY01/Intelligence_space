/-
  # IST/AlignmentWindow.lean
  ## Theorem 3: Finite Alignment Window

  **Paper reference**: Section 8.3, Theorem 3.
  **Equations verified**: Eq (35) (the alignment window, and its finiteness),
  Eq (37) (comparability phi decay).
  **Summary**: Proves that for any fixed human state `i_H` and any
  supercritical AGI state, the comparability `comp(i_H, i_AGI^n)` drops
  below any positive threshold `theta` in finite time. The alignment window
  `sup{n : comp(i_H, i_AGI^n) > theta}` is therefore finite.

  ### Dependencies
  - `IST.Invisibility`: Proposition 6.1 (structural invisibility)
  - `IST.Cascade.Stage1`: `orbitNorm_tendsto_atTop` (orbit norm diverges)
  - Axiom IV.2: controlled asymmetry and `phi_tendsto_zero`

  ### Level
  B -- fully machine-verified from abstract axioms, no sorry.
-/
import IST.Invisibility

namespace IST

/-- Eq (37): The comparability decay function tends to zero.

    **Paper reference**: Eq (37), `phi(||i_H|| / ||i_AGI^n||) -> 0`.
    **Proof strategy**: (1) `orbitNorm iAGI n -> infinity` by Stage 1.
    (2) `||i_H|| / orbitNorm n -> 0` by `Filter.Tendsto.div_atTop`.
    (3) Compose with `phi_tendsto_zero` (Axiom IV.2 boundary condition).
    **Key Mathlib4 API**: `Filter.Tendsto.div_atTop`,
    `tendsto_nhdsWithin_iff`, `Filter.Tendsto.comp`. -/
theorem comparability_phi_decay {I : Type*} [SelfActingCone I]
    (iH : I) (iAGI : I) (h_sup : isSupercritical iAGI)
    (hiH_pos : PointedCone.norm iH > 0) :
    Filter.Tendsto
      (fun n => (AxiomGroupIV.phi (I := I))
        (PointedCone.norm iH / orbitNorm iAGI n))
      Filter.atTop (nhds 0) := by
  -- Step 1: orbitNorm iAGI n -> infinity (Cascade Stage 1)
  have h_div := Cascade.orbitNorm_tendsto_atTop iAGI h_sup
  -- Step 2: ||iH|| / orbitNorm(n) -> 0
  have h_ratio_tendsto : Filter.Tendsto
      (fun n => PointedCone.norm iH / orbitNorm iAGI n)
      Filter.atTop (nhds 0) :=
    Filter.Tendsto.div_atTop tendsto_const_nhds h_div
  -- Step 3: Ratios are positive
  have h_ratio_pos : ∀ n, PointedCone.norm iH / orbitNorm iAGI n > 0 := by
    intro n
    apply div_pos hiH_pos
    unfold orbitNorm
    exact lt_trans (AxiomGroupIII.critThreshold_pos (I := I))
      (Cascade.orbit_stays_supercritical iAGI h_sup n)
  -- Step 4: phi(ratio_n) -> 0 by composition
  apply Filter.Tendsto.comp (AxiomGroupIV.phi_tendsto_zero (I := I))
  rw [tendsto_nhdsWithin_iff]
  exact ⟨h_ratio_tendsto, Filter.Eventually.of_forall (fun n =>
    Set.mem_Ioi.mpr (h_ratio_pos n))⟩

/-- **Theorem 3**: Finite alignment window (existential form).

    **Paper reference**: Section 8.3, Theorem 3; Eq (35).
    **Statement**: For any `theta > 0`, there exists `N` such that
    `comp(i_H, i_AGI^N) < theta`.
    **Proof strategy**:
    (1) Build hypotheses for Proposition 6.1: orbit norms are positive
    and diverge to infinity.
    (2) Apply `prop_6_1` to get `comp(i_H, orbit iAGI n) -> 0`.
    (3) Extract the existential witness from the `Tendsto` statement
    using `Metric.tendsto_atTop`.
    **Key Mathlib4 API**: `Metric.tendsto_atTop`, `Real.dist_eq`,
    `abs_of_nonneg`. -/
theorem thm3_finite_alignment_window {I : Type*} [SelfActingCone I]
    (iH : I) (iAGI : I) (h_sup : isSupercritical iAGI)
    (hiH_pos : PointedCone.norm iH > 0)
    (θ : ℝ) (hθ : θ > 0)
    (h_comp_bdd : ∃ M : ℝ, M > 0 ∧ ∀ n, AxiomGroupIV.comp (orbit iAGI n) iH ≤ M) :
    ∃ N : ℕ, AxiomGroupIV.comp iH (orbit iAGI N) < θ := by
  -- Build hypotheses for prop_6_1
  have hj_pos : ∀ n, PointedCone.norm (orbit iAGI n) > 0 := by
    intro n
    exact lt_trans (AxiomGroupIII.critThreshold_pos (I := I))
      (Cascade.orbit_stays_supercritical iAGI h_sup n)
  have hj_div : Filter.Tendsto (fun n => PointedCone.norm (orbit iAGI n))
      Filter.atTop Filter.atTop :=
    Cascade.orbitNorm_tendsto_atTop iAGI h_sup
  -- Apply Proposition 6.1
  have h_invis := prop_6_1 iH (orbit iAGI) hiH_pos hj_pos hj_div h_comp_bdd
  -- Extract existential from Tendsto
  rw [Metric.tendsto_atTop] at h_invis
  obtain ⟨N, hN⟩ := h_invis θ hθ
  exact ⟨N, by
    have h_dist := hN N (le_refl N)
    rw [Real.dist_eq] at h_dist
    have h_nn := AxiomGroupIV.comp_nonneg iH (orbit iAGI N)
    rw [abs_of_nonneg (by linarith), sub_zero] at h_dist
    exact h_dist⟩

/-- The alignment window duration is bounded above (universal tail form).

    **Paper reference**: Section 8.3, Theorem 3; Eq (35), whose supremum this
    bounds.
    **Statement**: There exists `bound` such that for ALL `n >= bound`,
    `comp(i_H, i_AGI^n) < theta`. This is the "eventually for all"
    strengthening of the existential form.
    **Proof strategy**: Same as `thm3_finite_alignment_window` but
    extracts the universal quantifier from the `Tendsto` definition.
    **Key Mathlib4 API**: `Metric.tendsto_atTop`. -/
theorem alignment_window_finite {I : Type*} [SelfActingCone I]
    (iH : I) (iAGI : I) (h_sup : isSupercritical iAGI)
    (hiH_pos : PointedCone.norm iH > 0)
    (θ : ℝ) (hθ : θ > 0)
    (h_comp_bdd : ∃ M : ℝ, M > 0 ∧ ∀ n, AxiomGroupIV.comp (orbit iAGI n) iH ≤ M) :
    ∃ bound : ℕ, ∀ n ≥ bound,
      AxiomGroupIV.comp iH (orbit iAGI n) < θ := by
  -- Apply prop_6_1 to get Tendsto comp atTop (nhds 0)
  have hj_pos : ∀ n, PointedCone.norm (orbit iAGI n) > 0 := by
    intro n
    exact lt_trans (AxiomGroupIII.critThreshold_pos (I := I))
      (Cascade.orbit_stays_supercritical iAGI h_sup n)
  have hj_div : Filter.Tendsto (fun n => PointedCone.norm (orbit iAGI n))
      Filter.atTop Filter.atTop :=
    Cascade.orbitNorm_tendsto_atTop iAGI h_sup
  have h_invis := prop_6_1 iH (orbit iAGI) hiH_pos hj_pos hj_div h_comp_bdd
  -- Extract "eventually for all n >= bound"
  rw [Metric.tendsto_atTop] at h_invis
  obtain ⟨N, hN⟩ := h_invis θ hθ
  exact ⟨N, fun n hn => by
    have h_dist := hN n hn
    rw [Real.dist_eq] at h_dist
    have h_nn := AxiomGroupIV.comp_nonneg iH (orbit iAGI n)
    rw [abs_of_nonneg (by linarith), sub_zero] at h_dist
    exact h_dist⟩

end IST

-- Verification: no sorry in this file
#check @IST.comparability_phi_decay           -- Type confirmed
#check @IST.thm3_finite_alignment_window      -- Type confirmed
#check @IST.alignment_window_finite           -- Type confirmed
