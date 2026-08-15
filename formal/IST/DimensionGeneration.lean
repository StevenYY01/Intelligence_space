/-
  IST/DimensionGeneration.lean
  Dimension Generation: Eqs (19)-(20)

  This is an OPTIONAL extension beyond Axiom Groups I-IV.
  It is required by Theorem 3 (dimensional impossibility) but
  not by Theorems 1 or 2.

  Eq (19): K(i⊛²) ⊇ K(i) (dimension inclusion)
  Eq (20): |K(i⊛ⁿ)| ≥ g(d,n) (dimension growth bound)

  Design Decision D6: Encoded as a separate typeclass
  `HasDimensionGeneration` so that Theorem 3 can explicitly
  state its dependency on this property.
-/
import IST.AxiomGroupII

namespace IST

/-- Dimension generation: the self-action operator can increase
    the number of active dimensions. Eqs (19)-(20).

    Not part of Axiom Groups I-IV. Required by Theorem 3.
    Satisfied by the multi-dimensional model (Section 9.3)
    but not exhibited by the scalar model (Section 9.1). -/
class HasDimensionGeneration (I : Type*) [AxiomGroupI I] [AxiomGroupII I] where
  /-- The set of active dimensions of a state.
      Concretely: K(f) = supp(f) in the multi-dim model. -/
  activeDimCount : I → ℕ

  /-- Eq (19): Dimension inclusion. The self-application does not
      decrease the number of active dimensions. -/
  dim_nondecreasing : ∀ i : I,
    activeDimCount (AxiomGroupII.selfApp i) ≥ activeDimCount i

  /-- Eq (19): Strict inclusion holds generically
      (for states with more than one active dimension). -/
  dim_strict_increase : ∀ i : I,
    activeDimCount i ≥ 2 →
    activeDimCount (AxiomGroupII.selfApp i) > activeDimCount i

  /-- Eq (20): Dimension growth bound.
      The dimension count after n iterations grows at least as fast
      as a function g(d₀, n) where d₀ is the initial dimension count.
      In the multi-dim model: g(d,n) satisfies d_{n+1} = d_n(d_n+1)/2. -/
  dim_growth_unbounded : ∀ M : ℕ, ∀ i : I,
    activeDimCount i ≥ 2 →
    ∃ n : ℕ, activeDimCount (orbit i n) > M

end IST
