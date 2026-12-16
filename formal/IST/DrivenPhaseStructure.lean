/-
  IST/DrivenPhaseStructure.lean
  Theorem 1 (Driven Phase Structure) and Corollary 7.1, paper v4.75, Section 7.1.

  Fixed points of the driven map are the level set of the sustainment function
  at the drive (drivenMap_fixed_iff). Existence below the critical drive is the
  intermediate value theorem; above it the map exceeds the identity throughout
  the subcritical interval, so no fixed point survives.
-/
import IST.Sustainment
import Mathlib.Topology.Order.IntermediateValue

namespace IST.Driven

variable {rho : ℝ → ℝ} {ic : ℝ}

/-- Axiom III.1 in the scalar gauge, with the regularity hypotheses of
Section 1.4.5 made explicit. -/
structure SubcriticalOn (rho : ℝ → ℝ) (ic : ℝ) : Prop where
  pos     : ∀ x, 0 < x → 0 < rho x
  mono    : ∀ x y, 0 < x → x < y → rho x < rho y
  below   : ∀ x, 0 < x → x < ic → rho x < 1
  at_crit : rho ic = 1
  cont    : Continuous rho

/-- The sustainment function is strictly positive strictly inside the
subcritical interval. -/
theorem psi_pos (h : SubcriticalOn rho ic) {x : ℝ} (hx : 0 < x) (hxc : x < ic) :
    0 < psi rho x := by
  have h1 : rho x < 1 := h.below x hx hxc
  have h2 : 0 < 1 - rho x := by linarith
  exact mul_pos hx h2

/-- The sustainment function vanishes at the critical capability. -/
theorem psi_at_crit (h : SubcriticalOn rho ic) : psi rho ic = 0 :=
  psi_eq_zero_of_rho_eq_one rho h.at_crit

/-- **Theorem 1(a), existence.** A drive not exceeding the sustainment function
at some subcritical point is attained as a fixed point between that point and
the critical capability. -/
theorem exists_fixed_point_Icc (h : SubcriticalOn rho ic) {a eps : ℝ}
    -- `h` is used through `psi_at_crit` and `continuous_psi`
    (hac : a < ic) (hlo : eps ≤ psi rho a) (hhi : 0 ≤ eps) :
    ∃ x ∈ Set.Icc a ic, drivenMap rho eps x = x := by
  have hcont : ContinuousOn (psi rho) (Set.Icc a ic) :=
    (continuous_psi h.cont).continuousOn
  have hmem : eps ∈ Set.Icc (psi rho ic) (psi rho a) := by
    rw [psi_at_crit h]; exact ⟨hhi, hlo⟩
  obtain ⟨x, hx, hxv⟩ := intermediate_value_Icc' (le_of_lt hac) hcont hmem
  exact ⟨x, hx, (drivenMap_fixed_iff rho eps x).mpr hxv⟩

/-- **Theorem 1(b).** If the drive exceeds the sustainment function throughout
the subcritical interval, the driven map strictly exceeds the identity there,
so no fixed point exists and every orbit escapes.

The subcritical structure is carried in the signature for uniformity with the
rest of this section and is not used: the conclusion follows from the
inequality alone. -/
-- Carried in the signature, not used: the conclusion follows from the inequality alone; see the doc comment. Exempted one declaration
-- at a time so that a future unused hypothesis is still reported.
@[nolint unusedArguments]
theorem no_fixed_point_of_drive_large (_h : SubcriticalOn rho ic)
    {eps : ℝ} (hbig : ∀ x, 0 < x → x < ic → psi rho x < eps) :
    ∀ x, 0 < x → x < ic → x < drivenMap rho eps x := by
  intro x hx hxc
  have hb := hbig x hx hxc
  unfold psi at hb
  unfold drivenMap
  nlinarith [hb]

/-- Below a fixed point the driven map moves the state upward. -/
theorem drive_up_of_psi_lt {eps x : ℝ} (hlt : psi rho x < eps) :
    x < drivenMap rho eps x := by
  unfold psi at hlt
  unfold drivenMap
  nlinarith [hlt]

/-- Above a fixed point the driven map moves the state downward. -/
theorem drive_down_of_psi_gt {eps x : ℝ} (hgt : eps < psi rho x) :
    drivenMap rho eps x < x := by
  unfold psi at hgt
  unfold drivenMap
  nlinarith [hgt]

/-- **Theorem 1(c).** Undriven, the subcritical interval is strictly
contracting toward the boundary of the cone. -/
theorem undriven_strict_decrease (h : SubcriticalOn rho ic)
    {x : ℝ} (hx : 0 < x) (hxc : x < ic) :
    drivenMap rho 0 x < x :=
  drive_down_of_psi_gt (psi_pos h hx hxc)

/-- **Lemma B.0.1 (Subcritical Spectral Radius Positivity).** On the open
subcritical interval the spectral radius lies strictly between zero and one.
Both bounds are fields of `SubcriticalOn`; the lemma names their conjunction,
which is the form used in the convergence argument, where it excludes the
degenerate case of a vanishing spectral radius. -/
theorem rho_mem_Ioo_zero_one (h : SubcriticalOn rho ic) {x : ℝ}
    (hx : 0 < x) (hxc : x < ic) : rho x ∈ Set.Ioo (0 : ℝ) 1 :=
  ⟨h.pos x hx, h.below x hx hxc⟩

end IST.Driven
