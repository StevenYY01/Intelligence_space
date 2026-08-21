/-
  # IST/Invisibility.lean
  ## Proposition 6.1: Structural Invisibility Across Levels

  **Paper reference**: Section 6.1, Proposition 6.1.
  **Equations verified**: Eq (23) (invisibility inequality), Eq (24)
  (comparability decay to zero).
  **Summary**: Proves that when `||j|| / ||i|| -> infinity`, the
  comparability `comp(i, j) -> 0`. This formalizes the structural
  invisibility phenomenon: a lower-level state becomes structurally
  invisible to a sufficiently advanced higher-level state.

  ### Dependencies
  - `IST.Divergence.PropB0`: super-exponential divergence (used indirectly
    via orbit norm divergence)
  - Axiom IV.2: controlled asymmetry `comp(i,j) = comp(j,i) * phi(||i||/||j||)`
  - Axiom IV.2 boundary condition: `phi(r) -> 0` as `r -> 0+`

  ### Level
  B -- fully machine-verified from abstract axioms, no sorry.
-/
import IST.Divergence.PropB0

namespace IST

/-- Eq (23): The invisibility factorization.

    **Paper reference**: Eq (23), `comp(i,j) = comp(j,i) * phi(||i||/||j||)`.
    **Proof strategy**: Direct instantiation of Axiom IV.2
    (`comp_asymmetry`) with `i1 = i`, `i2 = j`.
    **Key Mathlib4 API**: `AxiomGroupIV.comp_asymmetry`. -/
theorem invisibility_inequality {I : Type*} [SelfActingCone I] (i j : I)
    (hj : PointedCone.norm j > 0) :
    AxiomGroupIV.comp i j =
    AxiomGroupIV.comp j i *
      (AxiomGroupIV.phi (I := I)) (PointedCone.norm i / PointedCone.norm j) :=
  AxiomGroupIV.comp_asymmetry i j hj

/-- The asymmetry function `phi` is non-negative on positive reals.

    **Paper reference**: Consequence of Axiom IV.2 properties.
    **Proof strategy**: Proof by contradiction. If `phi(r) < 0` for some `r > 0`,
    then `phi_tendsto_zero` provides `s` near 0 with `|phi(s)| < -phi(r)`,
    implying `phi(s) > phi(r)`. But `StrictMono` with `s < r` gives
    `phi(s) < phi(r)` -- contradiction.
    **Key Mathlib4 API**: `Metric.tendsto_nhdsWithin_nhds`, `abs_lt`,
    `AxiomGroupIV.phi_strictMono`. -/
theorem phi_nonneg_of_pos {I : Type*} [SelfActingCone I] (r : ℝ) (hr : r > 0) :
    (AxiomGroupIV.phi (I := I)) r ≥ 0 := by
  by_contra h_neg
  push_neg at h_neg
  -- phi(r) < 0 with r > 0
  have h_eps : -(AxiomGroupIV.phi (I := I)) r > 0 := by linarith
  -- phi_tendsto_zero: phi -> 0 as x -> 0+.
  -- Extract a delta from the epsilon-delta form.
  have h_ptz := AxiomGroupIV.phi_tendsto_zero (I := I)
  rw [Metric.tendsto_nhdsWithin_nhds] at h_ptz
  obtain ⟨δ, hδ_pos, hδ⟩ := h_ptz (-(AxiomGroupIV.phi (I := I)) r) h_eps
  -- Choose s = min(r, delta) / 2 > 0, so s < r and s < delta.
  set s := min r δ / 2
  have hs_pos : s > 0 := by positivity
  have hs_lt_r : s < r := by
    simp only [s]; linarith [min_le_left r δ]
  have hs_lt_δ : s < δ := by
    simp only [s]; linarith [min_le_right r δ]
  -- From phi_tendsto_zero with s in Ioi 0 and dist s 0 < delta:
  have hs_mem : s ∈ Set.Ioi (0 : ℝ) := Set.mem_Ioi.mpr hs_pos
  have hs_dist : dist s 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hs_pos]; exact hs_lt_δ
  have h_phi_s := hδ hs_mem hs_dist
  -- |phi(s) - 0| < -phi(r), so |phi(s)| < -phi(r)
  rw [Real.dist_eq, sub_zero] at h_phi_s
  -- |phi(s)| < -phi(r) implies phi(s) > phi(r) (since -(-phi(r)) = phi(r))
  have h_phi_s_gt : (AxiomGroupIV.phi (I := I)) s >
      (AxiomGroupIV.phi (I := I)) r := by
    linarith [(abs_lt.mp h_phi_s).1]
  -- But StrictMono: s < r implies phi(s) < phi(r).
  have h_phi_s_lt := AxiomGroupIV.phi_strictMono (I := I) hs_lt_r
  linarith

/-- **Proposition 6.1**: Structural invisibility across intelligence levels.

    **Paper reference**: Section 6.1, Proposition 6.1; Eq (24).
    **Statement**: If `||j_k|| -> infinity` and `comp(j_k, i)` is bounded,
    then `comp(i, j_k) -> 0` as `k -> infinity`.
    **Proof strategy**:
    (1) By Axiom IV.2: `comp(i, j_k) = comp(j_k, i) * phi(||i||/||j_k||)`.
    (2) `||j_k|| -> infinity` implies `||i||/||j_k|| -> 0+`.
    (3) `phi(r) -> 0` as `r -> 0+` (Axiom IV.2 boundary condition).
    (4) `comp(j_k, i)` is bounded above by hypothesis.
    (5) Squeeze theorem: `0 <= comp(i, j_k) <= M * phi(||i||/||j_k||) -> 0`.
    **Key Mathlib4 API**: `Filter.Tendsto.div_atTop`,
    `tendsto_nhdsWithin_iff`, `squeeze_zero`,
    `Filter.Tendsto.const_mul`. -/
theorem prop_6_1 {I : Type*} [SelfActingCone I] (i : I) (j_seq : ℕ → I)
    (hi_pos : PointedCone.norm i > 0)
    (hj_pos : ∀ n, PointedCone.norm (j_seq n) > 0)
    (hj_div : Filter.Tendsto (fun n => PointedCone.norm (j_seq n))
      Filter.atTop Filter.atTop)
    (h_comp_bdd : ∃ M : ℝ, M > 0 ∧ ∀ n, AxiomGroupIV.comp (j_seq n) i ≤ M) :
    Filter.Tendsto (fun n => AxiomGroupIV.comp i (j_seq n))
      Filter.atTop (nhds 0) := by
  -- Step 1: ||i|| / ||j_n|| -> 0
  have h_ratio_tendsto : Filter.Tendsto
      (fun n => PointedCone.norm i / PointedCone.norm (j_seq n))
      Filter.atTop (nhds 0) :=
    Filter.Tendsto.div_atTop tendsto_const_nhds hj_div
  -- Step 2: Ratios are positive
  have h_ratio_pos : ∀ n, PointedCone.norm i / PointedCone.norm (j_seq n) > 0 :=
    fun n => div_pos hi_pos (hj_pos n)
  -- Step 3: phi(ratio_n) -> 0
  have h_phi_tendsto : Filter.Tendsto
      (fun n => (AxiomGroupIV.phi (I := I))
        (PointedCone.norm i / PointedCone.norm (j_seq n)))
      Filter.atTop (nhds 0) := by
    apply Filter.Tendsto.comp (AxiomGroupIV.phi_tendsto_zero (I := I))
    rw [tendsto_nhdsWithin_iff]
    exact ⟨h_ratio_tendsto, Filter.Eventually.of_forall (fun n =>
      Set.mem_Ioi.mpr (h_ratio_pos n))⟩
  -- Step 4: Axiom IV.2 factorization
  have h_eq : ∀ n, AxiomGroupIV.comp i (j_seq n) =
      AxiomGroupIV.comp (j_seq n) i *
      (AxiomGroupIV.phi (I := I)) (PointedCone.norm i / PointedCone.norm (j_seq n)) :=
    fun n => AxiomGroupIV.comp_asymmetry i (j_seq n) (hj_pos n)
  -- Step 5: Boundedness of comp(j_n, i) from hypothesis
  obtain ⟨M, hM_pos, hM_bound⟩ := h_comp_bdd
  -- Step 6: g(n) = M * phi(ratio_n) -> 0
  have h_g_tendsto : Filter.Tendsto
      (fun n => M * (AxiomGroupIV.phi (I := I))
        (PointedCone.norm i / PointedCone.norm (j_seq n)))
      Filter.atTop (nhds 0) := by
    have h1 : Filter.Tendsto (fun n => M * (AxiomGroupIV.phi (I := I))
        (PointedCone.norm i / PointedCone.norm (j_seq n)))
        Filter.atTop (nhds (M * 0)) :=
      Filter.Tendsto.const_mul M h_phi_tendsto
    simp only [mul_zero] at h1
    exact h1
  -- Step 7: Bound comp(i, j_n) <= M * phi(ratio_n)
  have h_bound_fn : ∀ n, AxiomGroupIV.comp i (j_seq n) ≤
      M * (AxiomGroupIV.phi (I := I))
        (PointedCone.norm i / PointedCone.norm (j_seq n)) := by
    intro n
    rw [h_eq n]
    exact mul_le_mul_of_nonneg_right (hM_bound n)
      (phi_nonneg_of_pos (PointedCone.norm i / PointedCone.norm (j_seq n))
        (h_ratio_pos n))
  -- Step 8: Squeeze theorem: 0 <= comp(i, j_n) <= g(n) -> 0
  exact squeeze_zero (fun n => AxiomGroupIV.comp_nonneg i (j_seq n))
    h_bound_fn h_g_tendsto

/-- Reverse comparability: the higher-level state retains positive comparability.

    **Paper reference**: Remark following Proposition 6.1.
    **Proof strategy**: By Axiom IV.2 with reversed arguments,
    `comp(j,i) = comp(i,j) * phi(||j||/||i||)`. Since `||j|| > ||i||`,
    the ratio exceeds 1, and `phi(r) > phi(1) = 1 > 0` by strict monotonicity.
    Thus `comp(j,i) > 0` as a product of two positive terms.
    **Key Mathlib4 API**: `AxiomGroupIV.phi_strictMono`,
    `AxiomGroupIV.phi_one`, `one_lt_div`. -/
-- Carried in the signature, not used: positivity of the second state is not used. Exempted one declaration
-- at a time so that a future unused hypothesis is still reported.
@[nolint unusedArguments]
theorem reverse_comparability_bounded {I : Type*} [SelfActingCone I] (i j : I)
    (hi : PointedCone.norm i > 0) (_hj : PointedCone.norm j > 0)
    (h_above : PointedCone.norm j > PointedCone.norm i)
    (h_comp_pos : AxiomGroupIV.comp i j > 0) :
    AxiomGroupIV.comp j i > 0 := by
  -- By Axiom IV.2: comp(j, i) = comp(i, j) * phi(||j|| / ||i||)
  rw [AxiomGroupIV.comp_asymmetry j i hi]
  apply mul_pos
  · exact h_comp_pos
  · -- phi(||j|| / ||i||) > 0 since ||j||/||i|| > 1 and phi(1) = 1
    have h_ratio_gt_one : 1 < PointedCone.norm j / PointedCone.norm i := by
      rwa [one_lt_div hi]
    calc (AxiomGroupIV.phi (I := I)) (PointedCone.norm j / PointedCone.norm i)
        > (AxiomGroupIV.phi (I := I)) 1 :=
          AxiomGroupIV.phi_strictMono (I := I) h_ratio_gt_one
      _ = 1 := AxiomGroupIV.phi_one (I := I)
      _ > 0 := by norm_num

end IST

-- Verification: no sorry in this file
#check @IST.invisibility_inequality         -- Type confirmed
#check @IST.phi_nonneg_of_pos               -- Type confirmed
#check @IST.prop_6_1                         -- Type confirmed
#check @IST.reverse_comparability_bounded    -- Type confirmed
