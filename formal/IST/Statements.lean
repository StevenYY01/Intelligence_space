/-
  IST/Statements.lean
  The frozen statements: what the principal results of the paper claim, written
  in the vocabulary of the axioms alone. A reader who accepts Axiom Groups I to
  IV as encoded (`IST/Cone.lean`, `IST/QuasiMetric.lean`, `IST/AxiomGroupI.lean`
  to `IST/AxiomGroupIV.lean`, `IST/SelfActingCone.lean`, `IST/DimensionGeneration.lean`
  and the definitions of `IST/Basic.lean`) needs to read only this file to know
  what was proved. `ISTTest/StatementFreeze.lean` checks that each named theorem
  proves its statement here, that no statement uses a constant from any other
  module of the development, and that the printed text of each is unchanged.
  Added in v4.75.
-/
import IST.SelfActingCone
import IST.DimensionGeneration

namespace IST.Statements

open Filter

universe u

/-- **Theorem 6(a).** The orbit of a supercritical state diverges, in either
regime of Axiom III.3. -/
def Theorem6a : Prop :=
  ∀ {I : Type u} [SelfActingCone I] (i : I), isSupercritical i →
    Tendsto (orbitNorm i) atTop atTop

/-- **Proposition B.0.** In the unbounded regime the orbit of a supercritical
state grows super-exponentially. -/
def PropositionB0 : Prop :=
  ∀ {I : Type u} [SelfActingCone I] [UnboundedRegime I] (i : I), isSupercritical i →
    SuperExponentialGrowth (orbitNorm i)

/-- **Proposition B.0 fails in the saturating regime.** -/
def PropositionB0FailsSaturating : Prop :=
  ∀ {I : Type u} [SelfActingCone I] [SaturatingRegime I] (i : I), isSupercritical i →
    ¬ SuperExponentialGrowth (orbitNorm i)

/-- **Proposition B.0b.** In the saturating regime the logarithmic increments of
a supercritical orbit converge to the saturation value. -/
def PropositionB0b : Prop :=
  ∀ {I : Type u} [SelfActingCone I] [s : SaturatingRegime I] (i : I), isSupercritical i →
    Tendsto (fun n => Real.log (orbitNorm i (n + 1)) - Real.log (orbitNorm i n))
      atTop (nhds s.lambdaMax)

/-- **Axiom III.3 is a dichotomy of cones.** No self-acting cone is in both
regimes. -/
def RegimesExclusive : Prop :=
  ∀ {I : Type u} [SelfActingCone I] [UnboundedRegime I] [SaturatingRegime I], False

/-- **Theorem 3.** Under bounded reverse comparability, the comparability of a
fixed reference state to a supercritical orbit falls below every positive
threshold at some step. -/
def Theorem3 : Prop :=
  ∀ {I : Type u} [SelfActingCone I] (iH iAGI : I), isSupercritical iAGI →
    PointedCone.norm iH > 0 → ∀ θ : ℝ, θ > 0 →
    (∃ M : ℝ, M > 0 ∧ ∀ n, AxiomGroupIV.comp (orbit iAGI n) iH ≤ M) →
    ∃ N : ℕ, AxiomGroupIV.comp iH (orbit iAGI N) < θ

/-- **Theorem 4.** With dimension generation from at least two active
dimensions, the dimension count along the orbit exceeds that of any fixed state
by more than every bound. -/
def Theorem4 : Prop :=
  ∀ {I : Type u} [SelfActingCone I] [HasDimensionGeneration I] (iAGI iH : I),
    isSupercritical iAGI → HasDimensionGeneration.activeDimCount iAGI ≥ 2 →
    ∀ M : ℕ, ∃ N : ℕ,
      HasDimensionGeneration.activeDimCount (orbit iAGI N) -
        HasDimensionGeneration.activeDimCount iH > M

end IST.Statements
