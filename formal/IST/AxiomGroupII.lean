/-
  IST/AxiomGroupII.lean
  Axiom Group II: Self-Action Structure

  Axiom II.1: Self-action operator ⊛ : I → End(I)
  Axiom II.2: Self-improvement orbit O(i)
  Axiom II.3: Monotonicity of operator norm
  Axiom II.4: Spectral attainment (EQUALITY, not just inequality)

  Design Decision D3: Axiom II.4 is stated as an equality
  ||T_i(i)|| = ρ(T_i) * ||i||. This is ESSENTIAL for
  Theorem 1(a) (subcritical convergence).
-/
import IST.AxiomGroupI
import IST.Basic

namespace IST

/-- Axiom Group II: The self-action structure on the intelligence space.

    The self-action operator T maps each state i to an endomorphism T_i.
    Self-application i ⊛ i = T_i(i) is well-defined.
    The operator norm ||T_i||_op is strictly increasing in ||i||.
    The spectral radius is attained as an EQUALITY on i itself.

    Eq (5): ⊛ : I → End(I)
    Eq (6): O(i) = {i, i⊛i, (i⊛i)⊛(i⊛i), ...}
    Eq (7): ||i₁|| > ||i₂|| ⟹ ||T_{i₁}||_op > ||T_{i₂}||_op
    Eq (8): ||T_i(i)|| = ρ(T_i) · ||i||
-/
class AxiomGroupII (I : Type*) [AxiomGroupI I] where
  /-- The self-action operator: each state generates an endomorphism.
      Axiom II.1, Eq (5). -/
  T : I → I → I

  /-- Self-application: i ⊛ i = T_i(i). Axiom II.2. -/
  selfApp : I → I := fun i => T i i

  /-- Axiom II.2 as an equation. The default above makes it hold by
      definition; an instance that supplies its own self-application must
      prove that it agrees with the self-action operator applied to the state
      itself. Without this field the two could be chosen independently. -/
  selfApp_eq : ∀ i : I, selfApp i = T i i := by intros; rfl

  /-- The operator norm of T_i.
      Defined as sup_{j≠0} ||T_i(j)|| / ||j||. -/
  opNorm : I → ℝ

  /-- The spectral radius of T_i. -/
  spectralRadius : I → ℝ

  /-- Operator norm is non-negative. -/
  opNorm_nonneg : ∀ i : I, opNorm i ≥ 0

  /-- Spectral radius is non-negative. -/
  spectralRadius_nonneg : ∀ i : I, spectralRadius i ≥ 0

  /-- Spectral radius is at most operator norm (general fact). -/
  spectralRadius_le_opNorm : ∀ i : I, spectralRadius i ≤ opNorm i

  /-- Monotonicity: ||i₁|| > ||i₂|| implies ||T_{i₁}||_op > ||T_{i₂}||_op.
      Axiom II.3, Eq (7). -/
  opNorm_strictMono : ∀ i₁ i₂ : I,
    PointedCone.norm i₁ > PointedCone.norm i₂ →
    opNorm i₁ > opNorm i₂

  /-- Spectral attainment (EQUALITY). Axiom II.4, Eq (8).
      ||T_i(i)|| = ρ(T_i) · ||i||.
      This is the critical axiom: equality (not just ≥) ensures
      both supercritical expansion AND subcritical contraction. -/
  spectral_attainment : ∀ i : I,
    PointedCone.norm (selfApp i) = spectralRadius i * PointedCone.norm i

/-- The self-improvement orbit of a state i.
    orbit(i, 0) = i, orbit(i, n+1) = selfApp(orbit(i, n)).
    Eq (6). -/
noncomputable def orbit {I : Type*} [AxiomGroupI I] [AxiomGroupII I] (i : I) (n : ℕ) : I :=
  selfIterate (AxiomGroupII.selfApp) n i

/-- The norm of the n-th iterate. -/
noncomputable def orbitNorm {I : Type*} [AxiomGroupI I] [AxiomGroupII I] (i : I) (n : ℕ) : ℝ :=
  PointedCone.norm (orbit i n)

/-- The spectral radius at step n of the orbit. -/
noncomputable def rho_n {I : Type*} [AxiomGroupI I] [AxiomGroupII I] (i : I) (n : ℕ) : ℝ :=
  AxiomGroupII.spectralRadius (orbit i n)

end IST
