/-
  IST/ScalarReduction.lean
  Equation (11): the scalar reduction, and the bridge it provides.

  Almost every dynamical result of the paper is a statement about the scalar
  recursion x_{n+1} = rho(x_n) * x_n + eps. The results in `IST.Driven` are
  proved at that level and are therefore, as stated, theorems about the reals.
  What connects them to the axiom system is Equation (11): under isotropy the
  orbit norm of a state in a self-acting cone satisfies exactly that recursion.

  Until this file existed the connection was asserted in the paper's
  correspondence appendix and nowhere proved. A dependency audit of the
  development found that no result in `IST.Driven` reached the axiom system,
  which is the formal counterpart of that gap.

  Isotropy is an explicit hypothesis here rather than something derived. Axiom
  III.2 of the paper asserts it, but `AxiomGroupIII` as formalised carries only
  monotonicity of the growth rate; that the spectral radius factors through the
  norm appears in a comment. Stating it as a hypothesis keeps the dependence
  visible in every signature that needs it.
-/
import IST.SelfActingCone
import IST.MonotoneDynamics

set_option relaxedAutoImplicit false

namespace IST

variable {I : Type*} [SelfActingCone I]

/-- **Axiom III.2, isotropy, in the form the scalar reduction needs.** The
spectral radius factors through the norm. -/
def IsotropicVia (rhoHat : ℝ → ℝ) (I : Type*) [SelfActingCone I] : Prop :=
  ∀ i : I, AxiomGroupII.spectralRadius i = rhoHat (PointedCone.norm i)

/-- **Equation (11), one step.** Under isotropy the orbit norm advances by the
driven map with vanishing drive. -/
theorem orbitNorm_succ_eq_drivenMap {rhoHat : ℝ → ℝ}
    (hiso : IsotropicVia rhoHat I) (i : I) (n : ℕ) :
    orbitNorm i (n + 1) = Driven.drivenMap rhoHat 0 (orbitNorm i n) := by
  have hstep := orbitNorm_step i n
  have hr : rho_n i n = rhoHat (orbitNorm i n) := by
    unfold rho_n orbitNorm
    exact hiso (orbit i n)
  rw [hstep, hr]
  unfold Driven.drivenMap
  ring

/-- **Equation (11).** The orbit norm of a state in a self-acting cone is the
undriven orbit of the scalar recursion started at that state's norm. Every
result proved about `Driven.drivenOrbit` therefore applies to it. -/
theorem orbitNorm_eq_drivenOrbit {rhoHat : ℝ → ℝ}
    (hiso : IsotropicVia rhoHat I) (i : I) :
    ∀ n, orbitNorm i n = Driven.drivenOrbit rhoHat 0 (orbitNorm i 0) n := by
  intro n
  induction n with
  | zero => rfl
  | succ k ih =>
      rw [orbitNorm_succ_eq_drivenMap hiso i k, ih]
      rfl

/-- The scalar spectral radius inherited from the cone is positive wherever the
cone's spectral radius is, which is what the results of `IST.Driven` assume. -/
theorem rhoHat_pos_of_spectralRadius_pos {rhoHat : ℝ → ℝ}
    (hiso : IsotropicVia rhoHat I)
    (hpos : ∀ i : I, 0 < AxiomGroupII.spectralRadius i) (i : I) :
    0 < rhoHat (PointedCone.norm i) := by
  rw [← hiso i]
  exact hpos i

end IST
