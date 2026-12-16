/-
  # IST/DimensionalImpossibility.lean
  ## Theorem 4: Dimensional Impossibility of Post-Hoc Alignment

  **Paper reference**: Section 8.4, Theorem 4; Appendix D, Proposition D.1.
  **Equations verified**: Eq (38) (dimensional gap divergence),
  Eq (D.1) (unconstrained DoF definition), Eq (D.2) (ratio -> 0).
  **Summary**: Proves that the number of unconstrained degrees of freedom
  `F_n = |K(i_AGI^n)| - |K(i_H)|` diverges to infinity. This implies
  that post-hoc alignment becomes dimensionally impossible: the constraint
  surface has measure zero in the AGI's configuration space.

  ### Dependencies
  - `IST.DimensionGeneration`: `HasDimensionGeneration` typeclass (Eqs 19-20)
  - `IST.Divergence.PropB0`: super-exponential divergence (context only)
  - Axiom II.2: self-application orbit definition

  ### Conditional
  This result is CONDITIONAL on `HasDimensionGeneration` (Design Decision D6),
  which is an optional extension beyond Axiom Groups I-IV.

  ### Level
  B -- fully machine-verified from abstract axioms (given `HasDimensionGeneration`),
  no sorry.
-/
import IST.DimensionGeneration
import IST.Divergence.PropB0

namespace IST

/-- Eq (D.1): The number of unconstrained degrees of freedom.

    **Paper reference**: Eq (D.1), `F_n = |K(i_AGI^n)| - |K(i_H)|`.
    **Definition**: The difference between the active dimension count of the
    n-th AGI orbit iterate and the fixed human dimension count. -/
noncomputable def unconstrainedDoF {I : Type*} [SelfActingCone I] [HasDimensionGeneration I]
    (iAGI iH : I) (n : ℕ) : ℤ :=
  (HasDimensionGeneration.activeDimCount (orbit iAGI n) : ℤ) -
  (HasDimensionGeneration.activeDimCount iH : ℤ)

/-- Auxiliary: active dimension count is non-decreasing along the orbit.

    **Proof strategy**: Unfold the orbit definition and apply
    `HasDimensionGeneration.dim_nondecreasing` to the n-th iterate.
    **Key Mathlib4 API**: `selfIterate_succ`. -/
private theorem dim_orbit_nondecreasing {I : Type*} [SelfActingCone I] [HasDimensionGeneration I]
    (i : I) (n : ℕ) :
    HasDimensionGeneration.activeDimCount (orbit i n) ≤
    HasDimensionGeneration.activeDimCount (orbit i (n + 1)) := by
  show HasDimensionGeneration.activeDimCount (orbit i n) ≤
    HasDimensionGeneration.activeDimCount (selfIterate AxiomGroupII.selfApp (n + 1) i)
  simp only [selfIterate_succ]
  exact HasDimensionGeneration.dim_nondecreasing (orbit i n)

/-- **Proposition D.1**: Unconstrained degrees of freedom diverge.

    **Paper reference**: Appendix D, Proposition D.1; Eq (D.1).
    **Statement**: `F_n = |K(i_AGI^n)| - |K(i_H)| -> infinity` as `n -> infinity`.
    **Proof strategy**: (1) Show `unconstrainedDoF` is monotone (since
    `dim(orbit n)` is non-decreasing and `dim(i_H)` is constant).
    (2) Show unboundedness: for any `b`, `dim_growth_unbounded` provides
    `n` with `dim(orbit n) > b + dim(i_H)`, hence `F_n > b`.
    (3) Apply `Monotone.tendsto_atTop_atTop`.
    **Key Mathlib4 API**: `monotone_nat_of_le_succ`,
    `Monotone.tendsto_atTop_atTop`. -/
-- The supercriticality hypothesis is not used. The dimension-generation
-- axiom requires only two initial active dimensions and says nothing about
-- criticality, so the conclusion holds more widely than the statement
-- claims. The hypothesis is kept because it states the case the paper is
-- about. Recorded in Section 8.4 under "Which of the two the proof uses".
@[nolint unusedArguments]
theorem prop_D1 {I : Type*} [SelfActingCone I] [HasDimensionGeneration I]
    (iAGI : I) (iH : I) (h_sup : isSupercritical iAGI)
    (h_dim : HasDimensionGeneration.activeDimCount iAGI ≥ 2) :
    Filter.Tendsto (unconstrainedDoF iAGI iH) Filter.atTop Filter.atTop := by
  -- Strategy: show unconstrainedDoF is monotone and unbounded, then apply
  -- Monotone.tendsto_atTop_atTop.
  -- Step 1: Monotonicity. dim(orbit n) is non-decreasing, iH is constant.
  have h_mono : Monotone (unconstrainedDoF iAGI iH) := by
    apply monotone_nat_of_le_succ
    intro n
    unfold unconstrainedDoF
    have := dim_orbit_nondecreasing iAGI n
    omega
  -- Step 2: Unboundedness. For any b : ℤ, ∃ n with b ≤ unconstrainedDoF n.
  apply h_mono.tendsto_atTop_atTop
  intro b
  -- We need dim(orbit n) - dim(iH) ≥ b, i.e., dim(orbit n) ≥ b + dim(iH).
  -- Use dim_growth_unbounded with a sufficiently large M.
  obtain ⟨n, hn⟩ := HasDimensionGeneration.dim_growth_unbounded
    (Int.toNat (b + ↑(HasDimensionGeneration.activeDimCount iH))) iAGI h_dim
  exact ⟨n, by unfold unconstrainedDoF; omega⟩

/-- **Equation (D.2)**: the fraction of the system's active dimensions that the
    observer's coordinates can constrain tends to zero.

    **Paper reference**: Appendix D, Eq (D.2), `|K(i_H)| / |K(i_AGI^n)| -> 0`.
    **Statement**: With the observer's dimension count fixed, the ratio of it to
    the dimension count of the n-th orbit iterate tends to zero in `ℝ`. A zero
    observer count is not excluded; the ratio is then identically zero.
    **Proof strategy**: Proposition D.1 gives `F_n -> infinity` in `ℤ`. Adding the
    fixed count `|K(i_H)|` gives `|K(i_AGI^n)| -> infinity`, which the cast to `ℝ`
    preserves; a fixed numerator over a denominator tending to infinity tends to
    zero. The divergence is taken from Proposition D.1 rather than re-derived, so
    the ratio and the difference rest on the same proof.
    **Key Mathlib4 API**: `Filter.tendsto_atTop_add_const_right`,
    `tendsto_intCast_atTop_atTop`, `Filter.Tendsto.div_atTop`. -/
theorem dimension_ratio_tendsto_zero {I : Type*} [SelfActingCone I] [HasDimensionGeneration I]
    (iAGI : I) (iH : I) (h_sup : isSupercritical iAGI)
    (h_dim : HasDimensionGeneration.activeDimCount iAGI ≥ 2) :
    Filter.Tendsto
      (fun n : ℕ => (HasDimensionGeneration.activeDimCount iH : ℝ) /
        (HasDimensionGeneration.activeDimCount (orbit iAGI n) : ℝ))
      Filter.atTop (nhds 0) := by
  have hF := prop_D1 iAGI iH h_sup h_dim
  have hZ : Filter.Tendsto
      (fun n : ℕ => (HasDimensionGeneration.activeDimCount (orbit iAGI n) : ℤ))
      Filter.atTop Filter.atTop := by
    refine (Filter.tendsto_atTop_add_const_right Filter.atTop
      (HasDimensionGeneration.activeDimCount iH : ℤ) hF).congr ?_
    intro n
    unfold unconstrainedDoF
    ring
  have hR : Filter.Tendsto
      (fun n : ℕ => (HasDimensionGeneration.activeDimCount (orbit iAGI n) : ℝ))
      Filter.atTop Filter.atTop := by
    refine ((tendsto_intCast_atTop_atTop (R := ℝ)).comp hZ).congr ?_
    intro n
    simp
  exact tendsto_const_nhds.div_atTop hR

/-- **Theorem 4**: Dimensional impossibility of post-hoc alignment.

    **Paper reference**: Section 8.4, Theorem 4; Eq (38).
    **Statement**: For any `M`, there exists `N` such that the dimensional gap
    `|K(i_AGI^N)| - |K(i_H)| > M`. In plain terms: any finite constraint
    set `C` definable in `K(i_H)` coordinates constrains a vanishing
    fraction of the AGI's active dimensions.
    **Proof strategy**: Direct application of `dim_growth_unbounded` to
    obtain `N` with `dim(orbit N) > M + dim(i_H)`.
    **Key Mathlib4 API**: `HasDimensionGeneration.dim_growth_unbounded`,
    `omega`. -/
-- As for prop_D1: supercriticality is not used, and the extra reach comes
-- from the axiom rather than from the argument. Section 8.4 records this.
@[nolint unusedArguments]
theorem thm4_dimensional_impossibility {I : Type*} [SelfActingCone I] [HasDimensionGeneration I]
    (iAGI : I) (iH : I) (h_sup : isSupercritical iAGI)
    (h_dim : HasDimensionGeneration.activeDimCount iAGI ≥ 2) :
    ∀ M : ℕ, ∃ N : ℕ,
      HasDimensionGeneration.activeDimCount (orbit iAGI N) -
      HasDimensionGeneration.activeDimCount iH > M := by
  intro M
  -- From dim_growth_unbounded, choose n such that dim(orbit iAGI n) > M + dim(iH).
  obtain ⟨N, hN⟩ := HasDimensionGeneration.dim_growth_unbounded
    (M + HasDimensionGeneration.activeDimCount iH) iAGI h_dim
  exact ⟨N, by omega⟩

end IST

-- Verification: no sorry in this file
#check @IST.unconstrainedDoF                    -- Type confirmed
#check @IST.prop_D1                              -- Type confirmed
#check @IST.thm4_dimensional_impossibility       -- Type confirmed
