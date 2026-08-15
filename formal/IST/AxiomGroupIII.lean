/-
  IST/AxiomGroupIII.lean
  Axiom Group III: Superlinear Amplification

  Axiom III.1: Spectral Growth Condition - critical threshold i_c
  Axiom III.2: Unbounded Growth Rate - λ(i) → ∞

  Eq (9):  ρ(T_i) > 1 for ||i|| > i_c
  Eq (10): λ(i) = ln(ρ(T_i))
  Eq (11): λ(i) → ∞ as ||i|| → ∞
-/
import IST.AxiomGroupII
import Mathlib.Analysis.SpecialFunctions.Log.Basic

namespace IST

/-- Axiom Group III: Superlinear amplification structure.

    There exists a critical threshold i_c > 0 partitioning the space:
    - Supercritical (||i|| > i_c): ρ(T_i) > 1, expansive
    - Subcritical (||i|| < i_c): ρ(T_i) < 1, contractive

    The instantaneous growth rate λ(i) = ln(ρ(T_i)) is strictly
    increasing and unbounded.
-/
class AxiomGroupIII (I : Type*) [AxiomGroupI I] [AxiomGroupII I] where
  /-- The critical threshold. i_c > 0. -/
  critThreshold : ℝ

  /-- The critical threshold is positive. -/
  critThreshold_pos : critThreshold > 0

  /-- Supercritical: ρ(T_i) > 1 when ||i|| > i_c. Axiom III.1, Eq (9). -/
  supercritical : ∀ i : I,
    PointedCone.norm i > critThreshold →
    AxiomGroupII.spectralRadius i > 1

  /-- Subcritical: ρ(T_i) < 1 when ||i|| < i_c. Axiom III.1 (converse). -/
  subcritical : ∀ i : I,
    PointedCone.norm i < critThreshold →
    AxiomGroupII.spectralRadius i < 1

  /-- The instantaneous growth rate λ is strictly increasing as a
      function of ||i||. Axiom III.2 (monotonicity part).
      Combined with isotropy: ρ(T_i) depends only on ||i||. -/
  growthRate_strictMono : ∀ i₁ i₂ : I,
    PointedCone.norm i₁ > PointedCone.norm i₂ →
    Real.log (AxiomGroupII.spectralRadius i₁) >
    Real.log (AxiomGroupII.spectralRadius i₂)

  /-- The growth rate is unbounded. Axiom III.2, Eq (11).
      λ(i) = ln(ρ(T_i)) → ∞ as ||i|| → ∞. -/
  growthRate_unbounded : ∀ M : ℝ, ∃ i : I,
    Real.log (AxiomGroupII.spectralRadius i) > M

/-- The instantaneous growth rate. Eq (10): λ(i) = ln(ρ(T_i)). -/
noncomputable def growthRate {I : Type*} [AxiomGroupI I] [AxiomGroupII I] (i : I) : ℝ :=
  Real.log (AxiomGroupII.spectralRadius i)

/-- The growth rate at step n of an orbit. -/
noncomputable def growthRate_n {I : Type*} [AxiomGroupI I] [AxiomGroupII I] (i : I) (n : ℕ) : ℝ :=
  growthRate (orbit i n)

end IST
