/-
  IST/MonotoneDynamics.lean
  Lemma 7.1 (Monotone Dynamics), paper v4.75, Section 7.1.

  The driven map g(x) = rho x * x + eps is strictly increasing on the positive
  reals whenever rho is positive and strictly increasing there. Parts (i) and
  (iii) of Lemma 7.1 follow from monotonicity alone; no differentiability of
  rho is required.
-/
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Order.Monotone.Basic

namespace IST.Driven

/-- The driven map of Eq (11). -/
noncomputable def drivenMap (rho : ℝ → ℝ) (eps x : ℝ) : ℝ := rho x * x + eps

/-- The driven orbit of Definition 3.2, in the scalar gauge. -/
noncomputable def drivenOrbit (rho : ℝ → ℝ) (eps x₀ : ℝ) : ℕ → ℝ
  | 0     => x₀
  | n + 1 => drivenMap rho eps (drivenOrbit rho eps x₀ n)

@[simp] theorem drivenOrbit_zero (rho : ℝ → ℝ) (eps x₀ : ℝ) :
    drivenOrbit rho eps x₀ 0 = x₀ := rfl

@[simp] theorem drivenOrbit_succ (rho : ℝ → ℝ) (eps x₀ : ℝ) (n : ℕ) :
    drivenOrbit rho eps x₀ (n + 1) =
      drivenMap rho eps (drivenOrbit rho eps x₀ n) := rfl

variable (rho : ℝ → ℝ) (eps : ℝ)

/-- Positivity of the spectral radius on the positive reals. -/
def RhoPos : Prop := ∀ x : ℝ, 0 < x → 0 < rho x

/-- Strict monotonicity of the spectral radius on the positive reals. -/
def RhoMono : Prop := ∀ x y : ℝ, 0 < x → x < y → rho x < rho y

/-- **Lemma 7.1, core step.** The driven map is strictly increasing on the
positive reals, using only positivity and strict monotonicity of `rho`. -/
theorem drivenMap_lt_of_lt (hpos : RhoPos rho) (hmono : RhoMono rho)
    {x y : ℝ} (hx : 0 < x) (hxy : x < y) :
    drivenMap rho eps x < drivenMap rho eps y := by
  have hy : 0 < y := lt_trans hx hxy
  have h1 : rho x * x < rho y * x := by
    exact mul_lt_mul_of_pos_right (hmono x y hx hxy) hx
  have h2 : rho y * x < rho y * y := by
    exact mul_lt_mul_of_pos_left hxy (hpos y hy)
  unfold drivenMap
  linarith

/-- The driven map preserves positivity when the drive is non-negative. -/
theorem drivenMap_pos (hpos : RhoPos rho) (heps : 0 ≤ eps) {x : ℝ} (hx : 0 < x) :
    0 < drivenMap rho eps x := by
  have h1 : 0 < rho x := hpos x hx
  have h2 : 0 < rho x * x := mul_pos h1 hx
  unfold drivenMap
  linarith

/-- The orbit stays positive. -/
theorem drivenOrbit_pos (hpos : RhoPos rho) (heps : 0 ≤ eps) {x₀ : ℝ}
    (hx₀ : 0 < x₀) : ∀ n, 0 < drivenOrbit rho eps x₀ n := by
  intro n
  induction n with
  | zero => simpa using hx₀
  | succ n ih => simpa using drivenMap_pos rho eps hpos heps ih

/-- **Lemma 7.1 (i), increasing case.** -/
theorem drivenOrbit_strictMono (hpos : RhoPos rho) (hmono : RhoMono rho)
    (heps : 0 ≤ eps) {x₀ : ℝ} (hx₀ : 0 < x₀)
    (hstep : x₀ < drivenOrbit rho eps x₀ 1) :
    ∀ n, drivenOrbit rho eps x₀ n < drivenOrbit rho eps x₀ (n + 1) := by
  intro n
  induction n with
  | zero => simpa using hstep
  | succ n ih =>
      have hp : 0 < drivenOrbit rho eps x₀ n :=
        drivenOrbit_pos rho eps hpos heps hx₀ n
      simpa using drivenMap_lt_of_lt rho eps hpos hmono hp ih

/-- **Lemma 7.1 (i), decreasing case.** -/
theorem drivenOrbit_strictAnti (hpos : RhoPos rho) (hmono : RhoMono rho)
    (heps : 0 ≤ eps) {x₀ : ℝ} (hx₀ : 0 < x₀)
    (hstep : drivenOrbit rho eps x₀ 1 < x₀) :
    ∀ n, drivenOrbit rho eps x₀ (n + 1) < drivenOrbit rho eps x₀ n := by
  intro n
  induction n with
  | zero => simpa using hstep
  | succ n ih =>
      have hq : 0 < drivenOrbit rho eps x₀ (n + 1) :=
        drivenOrbit_pos rho eps hpos heps hx₀ (n + 1)
      simpa using drivenMap_lt_of_lt rho eps hpos hmono hq ih

/-- **Lemma 7.1 (iii).** No two-cycle: a strictly increasing map cannot swap a
pair of distinct points, so the driven orbit never oscillates. -/
theorem no_two_cycle (hpos : RhoPos rho) (hmono : RhoMono rho)
    {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (hne : x ≠ y) :
    ¬ (drivenMap rho eps x = y ∧ drivenMap rho eps y = x) := by
  rintro ⟨h1, h2⟩
  rcases lt_trichotomy x y with h | h | h
  · have hlt := drivenMap_lt_of_lt rho eps hpos hmono hx h
    rw [h1, h2] at hlt
    linarith
  · exact hne h
  · have hlt := drivenMap_lt_of_lt rho eps hpos hmono hy h
    rw [h1, h2] at hlt
    linarith

/-- The driven map is strictly monotone on the positive reals. -/
theorem drivenMap_strictMonoOn (hpos : RhoPos rho) (hmono : RhoMono rho) :
    StrictMonoOn (drivenMap rho eps) (Set.Ioi 0) := by
  intro x hx y _ hxy
  exact drivenMap_lt_of_lt rho eps hpos hmono hx hxy

/-- **Lemma 7.1 (iii), every period.** A positive point that returns to itself
after `p ≥ 1` steps of the driven orbit is a fixed point. The orbit from it is
strictly increasing, strictly decreasing, or constant by Lemma 7.1 (i); the
first two cases contradict the return. `no_two_cycle` is the case `p = 2`; the
paper's proof argued only that case. -/
theorem periodic_point_is_fixed (hpos : RhoPos rho) (hmono : RhoMono rho)
    (heps : 0 ≤ eps) {x₀ : ℝ} (hx₀ : 0 < x₀) {p : ℕ} (hp : 1 ≤ p)
    (hper : drivenOrbit rho eps x₀ p = x₀) :
    drivenMap rho eps x₀ = x₀ := by
  have h1 : drivenOrbit rho eps x₀ 1 = drivenMap rho eps x₀ := by simp
  rcases lt_trichotomy x₀ (drivenOrbit rho eps x₀ 1) with h | h | h
  · have hsm : StrictMono (drivenOrbit rho eps x₀) :=
      strictMono_nat_of_lt_succ (drivenOrbit_strictMono rho eps hpos hmono heps hx₀ h)
    have := hsm (show 0 < p by omega)
    rw [drivenOrbit_zero, hper] at this
    exact absurd this (lt_irrefl _)
  · rw [← h1, ← h]
  · have hsa : StrictAnti (drivenOrbit rho eps x₀) :=
      strictAnti_nat_of_succ_lt (drivenOrbit_strictAnti rho eps hpos hmono heps hx₀ h)
    have := hsa (show 0 < p by omega)
    rw [drivenOrbit_zero, hper] at this
    exact absurd this (lt_irrefl _)

end IST.Driven
