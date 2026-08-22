/-
  IST/InvestmentCrossing.lean
  Corollary 7.3 (Investment-Driven Crossing), paper v4.74, Section 7.1.

  A drive strictly above the critical drive leaves the sustainment function
  below it everywhere on the subcritical interval, so the driven map exceeds
  the identity by a uniform amount and the orbit leaves the interval in
  finitely many steps. Nothing in the argument touches the self-modelling or
  self-optimisation coordinates: the crossing is bought, not earned.
-/
import IST.DrivenPhaseStructure

set_option relaxedAutoImplicit false

namespace IST.Driven

variable {rho : ℝ → ℝ} {ic : ℝ}

/-- With the drive exceeding the sustainment function by at least `gap`
everywhere on the subcritical interval, each step advances the state by at
least `gap`. The subcritical structure and the positivity of `gap` are carried
in the signature for uniformity with the corollary below; neither is used here,
since the inequality alone gives the advance. -/
-- Carried in the signature, not used: the subcritical structure is carried for uniformity; see the doc comment. Exempted one declaration
-- at a time so that a future unused hypothesis is still reported.
@[nolint unusedArguments]
theorem step_advance_of_gap (_h : SubcriticalOn rho ic)
    {eps gap : ℝ} (_hgap : 0 < gap)
    (hbig : ∀ x, 0 < x → x < ic → psi rho x + gap ≤ eps) :
    ∀ x, 0 < x → x < ic → x + gap ≤ drivenMap rho eps x := by
  intro x hx hxc
  have hb := hbig x hx hxc
  unfold psi at hb
  unfold drivenMap
  nlinarith [hb]

/-- **Corollary 7.3.** Under such a drive the orbit leaves the subcritical
interval after finitely many steps: the state reaches or exceeds the critical
capability at some stage. -/
theorem crosses_in_finitely_many_steps (h : SubcriticalOn rho ic)
    {eps gap x₀ : ℝ} (hgap : 0 < gap) (hx₀ : 0 < x₀)
    (hbig : ∀ x, 0 < x → x < ic → psi rho x + gap ≤ eps)
    (hpos : RhoPos rho) (heps : 0 ≤ eps) :
    ∃ n : ℕ, ic ≤ drivenOrbit rho eps x₀ n := by
  by_contra hcon
  push_neg at hcon
  have hstep : ∀ n, drivenOrbit rho eps x₀ n + gap ≤ drivenOrbit rho eps x₀ (n + 1) := by
    intro n
    have hp : 0 < drivenOrbit rho eps x₀ n := drivenOrbit_pos rho eps hpos heps hx₀ n
    simpa using step_advance_of_gap h hgap hbig _ hp (hcon n)
  have hlin : ∀ n : ℕ, x₀ + n * gap ≤ drivenOrbit rho eps x₀ n := by
    intro n
    induction n with
    | zero => simp
    | succ k ih =>
        have hs := hstep k
        push_cast
        push_cast at ih
        linarith
  obtain ⟨N, hN⟩ := exists_nat_gt ((ic - x₀) / gap)
  have hbig' : ic ≤ x₀ + (N : ℝ) * gap := by
    have hlt : (ic - x₀) / gap < (N : ℝ) := hN
    have hmul := mul_lt_mul_of_pos_right hlt hgap
    rw [div_mul_cancel₀ _ (ne_of_gt hgap)] at hmul
    linarith
  exact absurd (le_trans hbig' (hlin N)) (not_le.mpr (hcon N))

end IST.Driven
