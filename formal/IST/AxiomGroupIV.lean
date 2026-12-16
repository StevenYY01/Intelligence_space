/-
  IST/AxiomGroupIV.lean
  Axiom Group IV: Asymmetric Comparability Structure

  Axiom IV.1: Positive semi-definiteness
  Axiom IV.2: Controlled asymmetry with φ
  Axiom IV.3: Compatibility with self-action

  Eq (17): ⟨⟨·,·⟩⟩ : I × I → ℝ≥0
  Eq (18): ⟨⟨i,j⟩⟩ ≥ 0
  Eq (19): ⟨⟨i,i⟩⟩ > 0
  Eq (20): ⟨⟨i₁,i₂⟩⟩ = ⟨⟨i₂,i₁⟩⟩ · φ(||i₁||/||i₂||)
  Eq (21): ⟨⟨i⊛²,j⊛²⟩⟩ = f(⟨⟨i,j⟩⟩, ||i||, ||j||)
-/
import IST.AxiomGroupII

namespace IST

/-- Axiom Group IV: The asymmetric comparability structure.

    The comparability functional ⟨⟨·,·⟩⟩ is a non-symmetric analogue
    of an inner product. It measures the degree to which one state
    can "compare with" another. The asymmetry is controlled by a
    function φ that encodes the directional bias.
-/
class AxiomGroupIV (I : Type*) [AxiomGroupI I] [AxiomGroupII I] where
  /-- The comparability functional. Eq (17). -/
  comp : I → I → ℝ

  /-- The asymmetry function φ. -/
  phi : ℝ → ℝ

  /-- The compatibility function f. -/
  compatFn : ℝ → ℝ → ℝ → ℝ

  /-- Axiom IV.1(a): Non-negativity. Eq (18). -/
  comp_nonneg : ∀ i j : I, comp i j ≥ 0

  /-- Axiom IV.1(b): Strict positivity on diagonal. Eq (19).
      Requires nonzero norm (Design Decision G5). -/
  comp_pos_diag : ∀ i : I, PointedCone.norm i > 0 → comp i i > 0

  /-- Axiom IV.2: Controlled asymmetry. Eq (20).
      ⟨⟨i₁,i₂⟩⟩ = ⟨⟨i₂,i₁⟩⟩ · φ(||i₁||/||i₂||)
      Defined for states with nonzero norm. -/
  comp_asymmetry : ∀ i₁ i₂ : I,
    PointedCone.norm i₂ > 0 →
    comp i₁ i₂ = comp i₂ i₁ * phi (PointedCone.norm i₁ / PointedCone.norm i₂)

  /-- φ is strictly monotone increasing. -/
  phi_strictMono : StrictMono phi

  /-- φ(1) = 1: symmetric point. -/
  phi_one : phi 1 = 1

  /-- φ(r) → 0 as r → 0: the boundary condition encoding
      structural inaccessibility. -/
  phi_tendsto_zero : Filter.Tendsto phi (nhdsWithin 0 (Set.Ioi 0)) (nhds 0)

  /-- Axiom IV.3: Compatibility with self-action. Eq (21).
      ⟨⟨i⊛²,j⊛²⟩⟩ = f(⟨⟨i,j⟩⟩, ||i||, ||j||). -/
  comp_compat : ∀ i j : I,
    comp (AxiomGroupII.selfApp i) (AxiomGroupII.selfApp j) =
    compatFn (comp i j) (PointedCone.norm i) (PointedCone.norm j)

end IST
