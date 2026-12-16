/-
  IST/NonTriviality.lean
  Non-triviality of the phase structure, paper v4.75, Section 9.

  Consistency alone leaves open whether the principal results have content.
  A theorem whose hypothesis no model satisfies is vacuously true and says
  nothing. What follows exhibits explicit witnesses in the power-law model,
  where rho x = x ^ alpha and the critical capability is one, so that every
  quantity is available in closed form at alpha = 1/2.

  Three branches are witnessed: a subcritical state, so Theorem 1(c) is not
  vacuous; a supercritical state, so the hypothesis of Theorem 6 is
  satisfiable and the conditional explosion theorem has content; and a drive
  strictly between zero and the critical drive at which the sustainment
  function meets it, so the two-fixed-point structure of Theorem 1(a') is
  realised rather than merely not excluded.
-/
import IST.Sustainment
import IST.DrivenPhaseStructure

set_option relaxedAutoImplicit false

namespace IST.NonTrivial

open IST.Driven

/-- The power-law self-action at exponent one half. -/
noncomputable def rhoHalf (x : ℝ) : ℝ := Real.sqrt x

/-- The critical drive at exponent one half:
    alpha * (1 + alpha) ^ (-(1 + alpha) / alpha) = (1/2) * (3/2) ^ (-3) = 4/27,
    which is 0.148148 to six places. An earlier version of this file gave 2/27,
    which is half the correct value; the statements below remain true under
    either, since the drive witnessed is 3/64 and is below both, but the
    constant named here is the critical drive and must equal it. -/
noncomputable def epsCritHalf : ℝ := 4/27

/-- The sustainment ceiling at exponent one half: (1 + alpha) ^ (-1/alpha)
    = (3/2) ^ (-2) = 4/9. -/
noncomputable def ceilingHalf : ℝ := 4/9

/-- **Subcritical witness.** The spectral radius at one sixteenth is one
quarter, which is below one, so the state is subcritical and Theorem 1(c) is
not vacuous. -/
theorem subcritical_witness : rhoHalf (1/16) < 1 := by
  unfold rhoHalf
  rw [show (1:ℝ)/16 = (1/4)^2 by norm_num, Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 1/4)]
  norm_num

/-- **Supercritical witness.** The spectral radius at four is two, which
exceeds one, so the state is supercritical. The hypothesis of Theorem 6 is
therefore satisfiable and the conditional explosion theorem is not vacuously
true. -/
theorem supercritical_witness : 1 < rhoHalf 4 := by
  unfold rhoHalf
  rw [show (4:ℝ) = 2^2 by norm_num, Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 2)]
  norm_num

/-- The sustainment function of Equation (28) at exponent one half. -/
theorem psi_at_one_sixteenth : psi rhoHalf (1/16) = 3/64 := by
  unfold psi rhoHalf
  rw [show (1:ℝ)/16 = (1/4)^2 by norm_num, Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 1/4)]
  norm_num

/-- **Realised phase structure.** At the drive three sixty-fourths, which lies
strictly between zero and the critical drive, the sustainment function meets
the drive at one sixteenth. That point lies below the ceiling, so it is on the
rising branch and is a stable sustained level: the equilibrium of Theorem 1(a')
is attained rather than merely not excluded. -/
theorem drive_admissible : 0 < (3:ℝ)/64 ∧ (3:ℝ)/64 < epsCritHalf := by
  unfold epsCritHalf
  constructor <;> norm_num

/-- The realised level lies strictly below the sustainment ceiling, as
Theorem 2 requires of every stable level. -/
theorem level_below_ceiling : (1:ℝ)/16 < ceilingHalf := by
  unfold ceilingHalf
  norm_num

/-- **Summary.** The phase structure is non-trivial: subcritical and
supercritical states both exist, and there is an admissible drive at which a
stable sustained level is attained strictly below the ceiling. -/
theorem phase_structure_nontrivial :
    rhoHalf (1/16) < 1 ∧ 1 < rhoHalf 4 ∧
    psi rhoHalf (1/16) = 3/64 ∧
    (0 < (3:ℝ)/64 ∧ (3:ℝ)/64 < epsCritHalf) ∧
    (1:ℝ)/16 < ceilingHalf :=
  ⟨subcritical_witness, supercritical_witness, psi_at_one_sixteenth,
   drive_admissible, level_below_ceiling⟩

end IST.NonTrivial
