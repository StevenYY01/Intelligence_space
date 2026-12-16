/-
  IST/BoundedSustainment.lean
  Theorem 2 (Bounded Sustainment), paper v4.75, Section 7.1.

  Stability is formulated as a two-sided order property rather than through a
  derivative: the sustainment function lies below the drive immediately to the
  left of a stably sustained level and above it immediately to the right. In
  the differentiable case both clauses follow from psi' > 0, which is Lemma
  7.1(iv); stating them directly avoids assuming psi differentiable, per
  Section 1.4.5.

  The right-hand clause is what excludes the sustained level from being a local
  maximiser, and hence is load-bearing for Theorem 2(i).
-/
import IST.DrivenPhaseStructure
import Mathlib.Topology.Order.Compact

namespace IST.Driven

variable {rho : ℝ → ℝ} {ic : ℝ}

/-- A fixed point of the driven map, strictly inside the subcritical interval. -/
def IsSustained (rho : ℝ → ℝ) (ic eps x : ℝ) : Prop :=
  0 < x ∧ x < ic ∧ drivenMap rho eps x = x

/-- **Stability, two-sided order form.** -/
def IsStablySustained (rho : ℝ → ℝ) (ic eps x : ℝ) : Prop :=
  IsSustained rho ic eps x ∧
  (∃ δ > 0, ∀ z, x - δ < z → z < x → psi rho z < eps) ∧
  (∃ δ > 0, ∀ z, x < z → z < x + δ → eps < psi rho z)

theorem psi_eq_of_sustained {eps x : ℝ} (hs : IsSustained rho ic eps x) :
    psi rho x = eps :=
  (drivenMap_fixed_iff rho eps x).mp hs.2.2

/-- The driven map pushes points immediately to the left of a stably sustained
level upward, and points immediately to the right downward. This is the
dynamical content of the definition. -/
theorem drive_toward_of_stable {eps x : ℝ} (hs : IsStablySustained rho ic eps x) :
    (∃ δ > 0, ∀ z, x - δ < z → z < x → z < drivenMap rho eps z) ∧
    (∃ δ > 0, ∀ z, x < z → z < x + δ → drivenMap rho eps z < z) := by
  obtain ⟨_, ⟨δ₁, hδ₁, hL⟩, ⟨δ₂, hδ₂, hR⟩⟩ := hs
  refine ⟨⟨δ₁, hδ₁, fun z h1 h2 => drive_up_of_psi_lt (hL z h1 h2)⟩,
          ⟨δ₂, hδ₂, fun z h1 h2 => drive_down_of_psi_gt (hR z h1 h2)⟩⟩

/-- A stably sustained level is exceeded by the sustainment function somewhere
strictly to its right, inside the subcritical interval. -/
theorem exists_gt_right {eps x : ℝ} (hs : IsStablySustained rho ic eps x) :
    ∃ z, x < z ∧ z < ic ∧ psi rho x < psi rho z := by
  obtain ⟨hfix, _, δ, hδ, hR⟩ := hs
  have hxc : x < ic := hfix.2.1
  set d := min δ (ic - x) with hd
  have hdpos : 0 < d := lt_min hδ (by linarith)
  refine ⟨x + d / 2, by linarith, ?_, ?_⟩
  · have : d ≤ ic - x := min_le_right _ _
    linarith
  · have h1 : x < x + d / 2 := by linarith
    have h2 : x + d / 2 < x + δ := by
      have : d ≤ δ := min_le_left _ _
      linarith
    rw [psi_eq_of_sustained hfix]
    exact hR _ h1 h2

/-- **Theorem 2, key step.** Over the compact interval from a stably sustained
level to the critical capability, the sustainment function attains a maximum,
and that maximum is strictly to the right of the level. -/
theorem exists_maximiser_right (h : SubcriticalOn rho ic)
    {eps x : ℝ} (hs : IsStablySustained rho ic eps x) :
    ∃ y ∈ Set.Icc x ic, x < y ∧ ∀ z ∈ Set.Icc x ic, psi rho z ≤ psi rho y := by
  have hfix := hs.1
  have hxc : x < ic := hfix.2.1
  have hne : (Set.Icc x ic).Nonempty := ⟨x, le_refl x, le_of_lt hxc⟩
  have hcont : ContinuousOn (psi rho) (Set.Icc x ic) :=
    (continuous_psi h.cont).continuousOn
  obtain ⟨y, hy, hmax⟩ := isCompact_Icc.exists_isMaxOn hne hcont
  refine ⟨y, hy, ?_, fun z hz => hmax hz⟩
  rcases eq_or_lt_of_le hy.1 with hyx | hyx
  · exfalso
    obtain ⟨z, hz1, hz2, hz3⟩ := exists_gt_right hs
    have hmem : z ∈ Set.Icc x ic := ⟨le_of_lt hz1, le_of_lt hz2⟩
    have hle : psi rho z ≤ psi rho y := hmax hmem
    rw [← hyx] at hle
    linarith
  · exact hyx

/-- **Theorem 2(i).** Every stably sustained level lies strictly below a
maximiser of the sustainment function situated to its right. No drive sustains
capability at or above that maximiser. -/
theorem sustained_lt_maximiser (h : SubcriticalOn rho ic)
    {eps x : ℝ} (hs : IsStablySustained rho ic eps x) :
    ∃ y, x < y ∧ y ≤ ic ∧ ∀ z ∈ Set.Icc x ic, psi rho z ≤ psi rho y := by
  obtain ⟨y, hy, hlt, hmax⟩ := exists_maximiser_right h hs
  exact ⟨y, hlt, hy.2, hmax⟩

end IST.Driven
