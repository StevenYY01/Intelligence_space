/-
  IST/Unimodal.lean
  Theorem 1(a'), paper v4.75, Section 7.1.

  Under unimodality of the sustainment function there are exactly two fixed
  points below the critical drive. Unimodality is stated as an order property:
  psi is strictly increasing to the left of a peak and strictly decreasing to
  its right. Uniqueness on each side is then injectivity of a strictly
  monotone function, and existence is the intermediate value theorem, already
  available from DrivenPhaseStructure.
-/
import IST.DrivenPhaseStructure

set_option relaxedAutoImplicit false

namespace IST.Driven

variable {rho : ℝ → ℝ} {ic m : ℝ}

/-- **Unimodality, order form.** The sustainment function rises strictly on
`(0, m)` and falls strictly on `(m, ic)`. -/
structure UnimodalOn (rho : ℝ → ℝ) (ic m : ℝ) : Prop where
  peak_mem : 0 < m ∧ m < ic
  rising   : ∀ y z, 0 < y → y < z → z ≤ m → psi rho y < psi rho z
  falling  : ∀ y z, m ≤ y → y < z → z < ic → psi rho z < psi rho y

/-- At most one fixed point on the rising side. -/
theorem unique_left (h : UnimodalOn rho ic m) {eps y z : ℝ}
    (hy : 0 < y) (hym : y ≤ m) (hz : 0 < z) (hzm : z ≤ m)
    (hpy : psi rho y = eps) (hpz : psi rho z = eps) : y = z := by
  rcases lt_trichotomy y z with hlt | heq | hgt
  · exact absurd (h.rising y z hy hlt hzm) (by rw [hpy, hpz]; exact lt_irrefl eps)
  · exact heq
  · exact absurd (h.rising z y hz hgt hym) (by rw [hpy, hpz]; exact lt_irrefl eps)

/-- At most one fixed point on the falling side. -/
theorem unique_right (h : UnimodalOn rho ic m) {eps y z : ℝ}
    (hy : m ≤ y) (hyc : y < ic) (hz : m ≤ z) (hzc : z < ic)
    (hpy : psi rho y = eps) (hpz : psi rho z = eps) : y = z := by
  rcases lt_trichotomy y z with hlt | heq | hgt
  · exact absurd (h.falling y z hy hlt hzc) (by rw [hpy, hpz]; exact lt_irrefl eps)
  · exact heq
  · exact absurd (h.falling z y hz hgt hyc) (by rw [hpy, hpz]; exact lt_irrefl eps)

/-- **Theorem 1(a'), uniqueness.** Under unimodality any two fixed points lying
on the same side of the peak coincide; hence there are at most two in the
subcritical interval, one on each side. -/
theorem at_most_two_fixed_points (h : UnimodalOn rho ic m) {eps : ℝ}
    {y z : ℝ} (hy : 0 < y) (hyc : y < ic) (hz : 0 < z) (hzc : z < ic)
    (hpy : psi rho y = eps) (hpz : psi rho z = eps) (hne : y ≠ z) :
    (y < m ∧ m < z) ∨ (z < m ∧ m < y) := by
  by_cases hym : y ≤ m
  · by_cases hzm : z ≤ m
    · exact absurd (unique_left h hy hym hz hzm hpy hpz) hne
    · have hmz : m < z := not_le.mp hzm
      rcases eq_or_lt_of_le hym with he | hlt
      · exact absurd
          (unique_right h (le_of_eq he.symm) hyc (le_of_lt hmz) hzc hpy hpz) hne
      · exact Or.inl ⟨hlt, hmz⟩
  · have hmy : m < y := not_le.mp hym
    by_cases hzm : z ≤ m
    · rcases eq_or_lt_of_le hzm with he | hlt
      · exact absurd
          (unique_right h (le_of_lt hmy) hyc (le_of_eq he.symm) hzc hpy hpz) hne
      · exact Or.inr ⟨hlt, hmy⟩
    · have hmz : m < z := not_le.mp hzm
      exact absurd
        (unique_right h (le_of_lt hmy) hyc (le_of_lt hmz) hzc hpy hpz) hne

/-- The peak dominates: the sustainment function nowhere exceeds its value at
the peak. This is the critical drive of Eq (29) in the unimodal case. -/
theorem le_peak (h : UnimodalOn rho ic m) {y : ℝ} (hy : 0 < y) (hyc : y < ic) :
    psi rho y ≤ psi rho m := by
  rcases lt_trichotomy y m with hlt | heq | hgt
  · exact le_of_lt (h.rising y m hy hlt (le_refl m))
  · exact le_of_eq (by rw [heq])
  · exact le_of_lt (h.falling m y (le_refl m) hgt hyc)

end IST.Driven
