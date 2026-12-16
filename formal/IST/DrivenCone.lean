/-
  IST/DrivenCone.lean
  Definition 3.1, Axiom II.5 and Definition 3.2: the exogenous drive on the cone.

  The paper's driven orbit adds an exogenous input e_n to the self-action
  output, i_{n+1} = T_{i_n}(i_n) + e_n (Equation 10), and Axiom II.5 requires
  the input to be aligned, so that its norm adds in full (Equation 9). The cone
  of Axiom Group I carries no addition, so the sum itself cannot be formed here.
  What the dynamical results use is its norm, and that is what this file
  encodes: a driven step `drive eps i`, whose norm is the norm of the
  self-action output plus `eps` whenever `eps >= 0`, and which reduces to
  self-application when `eps = 0`.

  With that structure, Equation (11) holds at every non-negative drive,
  constant or varying from step to step (`coneDrivenOrbit_norm_succ`), and at a
  constant drive the norm of the driven orbit in the cone is the scalar driven
  orbit of `IST.Driven` (`coneDrivenOrbit_norm_eq_drivenOrbit`). Every result
  proved about the scalar driven orbit therefore applies to the cone at the same
  drive. The earlier bridge, `orbitNorm_eq_drivenOrbit`, established this at
  drive zero only.
-/
import IST.ScalarReduction

set_option relaxedAutoImplicit false

namespace IST

/-- A self-acting cone with an exogenous drive. Definition 3.1 and Axiom II.5 in
norm form, and Definition 3.2 by `coneDrivenOrbit`. -/
class DrivenCone (I : Type*) extends SelfActingCone I where
  /-- One driven step: the self-action output of a state together with an
  exogenous input of magnitude `eps`. -/
  drive : ℝ → I → I
  /-- Axiom II.5, Equation (9): a non-negative input contributes its full
  norm. -/
  norm_drive : ∀ (eps : ℝ) (i : I), 0 ≤ eps →
    PointedCone.norm (drive eps i) = PointedCone.norm (AxiomGroupII.selfApp i) + eps
  /-- With no input the driven step is self-application. -/
  drive_zero : ∀ i : I, drive 0 i = AxiomGroupII.selfApp i

variable {I : Type*} [DrivenCone I]

/-- **Definition 3.2, Equation (10).** The driven orbit with drive `eps n` at
step `n`. -/
noncomputable def coneDrivenOrbit (eps : ℕ → ℝ) (i : I) : ℕ → I
  | 0 => i
  | n + 1 => DrivenCone.drive (eps n) (coneDrivenOrbit eps i n)

/-- **Equation (11), one step, at any non-negative drive.** Under isotropy the
norm of the driven orbit advances by the scalar driven map with the drive of
that step. -/
theorem coneDrivenOrbit_norm_succ {rhoHat : ℝ → ℝ}
    (hiso : IsotropicVia rhoHat I) (eps : ℕ → ℝ) (heps : ∀ n, 0 ≤ eps n)
    (i : I) (n : ℕ) :
    PointedCone.norm (coneDrivenOrbit eps i (n + 1)) =
      rhoHat (PointedCone.norm (coneDrivenOrbit eps i n)) *
        PointedCone.norm (coneDrivenOrbit eps i n) + eps n := by
  show PointedCone.norm (DrivenCone.drive (eps n) (coneDrivenOrbit eps i n)) = _
  rw [DrivenCone.norm_drive _ _ (heps n), AxiomGroupII.spectral_attainment,
    hiso (coneDrivenOrbit eps i n)]

/-- **Equation (11) at a constant drive.** The norm of the driven orbit in the
cone is the scalar driven orbit of `IST.Driven`, started at the norm of the
initial state. Results proved about `Driven.drivenOrbit` at drive `eps` apply to
the cone at drive `eps` by rewriting along this identity. -/
theorem coneDrivenOrbit_norm_eq_drivenOrbit {rhoHat : ℝ → ℝ}
    (hiso : IsotropicVia rhoHat I) {eps : ℝ} (heps : 0 ≤ eps) (i : I) :
    ∀ n, PointedCone.norm (coneDrivenOrbit (fun _ => eps) i n) =
      Driven.drivenOrbit rhoHat eps (PointedCone.norm i) n := by
  intro n
  induction n with
  | zero => rfl
  | succ k ih =>
      rw [coneDrivenOrbit_norm_succ hiso (fun _ => eps) (fun _ => heps) i k, ih]
      rfl

/-- With no input the driven orbit is the orbit of Axiom II.2, so every result
stated for the undriven case is the special case of vanishing drive. -/
theorem coneDrivenOrbit_zero_eq_orbit (i : I) :
    ∀ n, coneDrivenOrbit (fun _ => 0) i n = orbit i n := by
  intro n
  induction n with
  | zero => rfl
  | succ k ih =>
      show DrivenCone.drive 0 (coneDrivenOrbit (fun _ => 0) i k) = orbit i (k + 1)
      rw [DrivenCone.drive_zero, ih]
      show AxiomGroupII.selfApp (selfIterate AxiomGroupII.selfApp k i) =
        selfIterate AxiomGroupII.selfApp (k + 1) i
      rw [selfIterate_succ]

end IST
