/-
  IST/AxiomGroupIII.lean
  Axiom Group III: Superlinear Amplification

  Axiom III.1: Spectral Growth Condition - critical threshold i_c
  Axiom III.2: Isotropy - λ depends on ||i|| alone and increases with it
  Axiom III.3: Growth-Rate Regime - a dichotomy, so neither branch is a field
  of the class. Axiom III.3a is the separate class `UnboundedRegime`
  (`IST/SelfActingCone.lean`); results that need it say so in their signature.

  Eq (12): ρ(T_i) > 1 for ||i|| > i_c
  Eq (13): λ(i) = ln(ρ(T_i))
-/
import IST.AxiomGroupII
import Mathlib.Analysis.SpecialFunctions.Log.Basic

namespace IST

/-- Axiom Group III: Superlinear amplification structure.

    There exists a critical threshold i_c > 0 partitioning the space:
    - Supercritical (||i|| > i_c): ρ(T_i) > 1, expansive
    - Subcritical (||i|| < i_c): ρ(T_i) < 1, contractive

    The instantaneous growth rate λ(i) = ln(ρ(T_i)) is strictly
    increasing. Whether it is also unbounded is Axiom III.3, a dichotomy the
    paper carries as two regimes; the unbounded branch is the class
    `UnboundedRegime`, so that a result proved here without it holds in both.
-/
class AxiomGroupIII (I : Type*) [AxiomGroupI I] [AxiomGroupII I] where
  /-- The critical threshold. i_c > 0. -/
  critThreshold : ℝ

  /-- The critical threshold is positive. -/
  critThreshold_pos : critThreshold > 0

  /-- Supercritical: ρ(T_i) > 1 when ||i|| > i_c. Axiom III.1, Eq (12). -/
  supercritical : ∀ i : I,
    PointedCone.norm i > critThreshold →
    AxiomGroupII.spectralRadius i > 1

  /-- Subcritical: ρ(T_i) < 1 when ||i|| < i_c. Axiom III.1 (converse). -/
  subcritical : ∀ i : I,
    PointedCone.norm i < critThreshold →
    AxiomGroupII.spectralRadius i < 1

  /-- The instantaneous growth rate λ is strictly increasing as a
      function of ||i||. Axiom III.2, with the requirement of Section 4.2
      that λ be strictly increasing. Isotropy makes ρ(T_i) depend only on
      ||i||; it is not a separate field because this one already compares
      states by their norms alone. -/
  growthRate_strictMono : ∀ i₁ i₂ : I,
    PointedCone.norm i₁ > PointedCone.norm i₂ →
    Real.log (AxiomGroupII.spectralRadius i₁) >
    Real.log (AxiomGroupII.spectralRadius i₂)

/-- The instantaneous growth rate. Eq (13): λ(i) = ln(ρ(T_i)). -/
noncomputable def growthRate {I : Type*} [AxiomGroupI I] [AxiomGroupII I] (i : I) : ℝ :=
  Real.log (AxiomGroupII.spectralRadius i)

/-- The growth rate at step n of an orbit. -/
noncomputable def growthRate_n {I : Type*} [AxiomGroupI I] [AxiomGroupII I] (i : I) (n : ℕ) : ℝ :=
  growthRate (orbit i n)

end IST
