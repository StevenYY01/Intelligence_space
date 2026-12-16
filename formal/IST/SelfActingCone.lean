/-
  IST/SelfActingCone.lean
  The Self-Acting Cone: bundled structure combining Axiom Groups I-IV.

  This is the principal mathematical structure of IST.
  A type `I` equipped with a `SelfActingCone` instance satisfies
  all 14 axioms (Eqs 1-3, 5-11, 14-18).

  Concrete models (scalar, multi-dim, matrix) are registered as
  instances of this class. Successful compilation constitutes a
  machine-verified consistency proof.
-/
import IST.AxiomGroupI
import IST.AxiomGroupII
import IST.AxiomGroupIII
import IST.AxiomGroupIV

namespace IST

/-- The Self-Acting Cone: a pointed cone with quasi-metric, self-action,
    superlinear amplification, and asymmetric comparability.

    This bundles all four axiom groups into a single typeclass.
    Any type `I` with a `SelfActingCone` instance satisfies all 14 axioms.

    The 14 axioms are:
    - I.1: Cone structure (PointedCone)
    - I.2: Quasi-metric (QuasiMetricSpace)
    - II.1: Self-action operator
    - II.2: Self-improvement (self-application well-defined)
    - II.3: Monotonicity (operator norm strictly increasing in state norm)
    - II.4: Spectral attainment (EQUALITY: ||T_i(i)|| = ρ(T_i)·||i||)
    - III.1: Spectral growth condition (critical threshold)
    - III.2: Unbounded growth rate (λ → ∞)
    - IV.1: Comparability non-negativity and positivity
    - IV.2: Controlled asymmetry (φ function)
    - IV.3: Compatibility with self-action
-/
class SelfActingCone (I : Type*) extends
    AxiomGroupI I,
    AxiomGroupII I,
    AxiomGroupIII I,
    AxiomGroupIV I

/-- **Axiom III.3a, the unbounded regime.** The instantaneous growth rate
    exceeds every bound, Eq (14).

    Axiom III.3 is a dichotomy: exactly one of the unbounded regime (III.3a) and
    the saturating regime (III.3b) holds, and the paper labels each result with
    the regime it needs. The unbounded branch is therefore not a field of
    `AxiomGroupIII`. Were it one, every result stated for a `SelfActingCone`
    would assume it, and a result the paper proves in both regimes, such as
    Theorem 3 or parts (a) to (c) of Theorem 6, would be machine-checked only in
    one. A result that needs the unbounded regime carries this class in its
    signature, where the signature report pins it. -/
class UnboundedRegime (I : Type*) [SelfActingCone I] : Prop where
  /-- The growth rate is unbounded: λ(i) = ln(ρ(T_i)) exceeds every `M`. -/
  growthRate_unbounded : ∀ M : ℝ, ∃ i : I,
    Real.log (AxiomGroupII.spectralRadius i) > M

/-- **Axiom III.3b, the saturating regime.** The instantaneous growth rate
    increases to a finite limit `lambdaMax`, Section 4.2: it stays below the
    limit at every state, and comes within every margin of it once the norm is
    large enough. That it increases is Axiom III.2 (`growthRate_strictMono`).

    The limit is data, so this is a class with a field rather than a
    proposition. Like `UnboundedRegime` it is not a field of `AxiomGroupIII`: a
    result stated for every self-acting cone holds in both regimes, and a result
    that needs this one carries the class in its pinned signature. The two
    regimes exclude each other (`regimes_exclusive_cone`). -/
class SaturatingRegime (I : Type*) [SelfActingCone I] where
  /-- The saturation value of the growth rate. -/
  lambdaMax : ℝ
  /-- The growth rate stays below its limit. -/
  growthRate_lt : ∀ i : I, Real.log (AxiomGroupII.spectralRadius i) < lambdaMax
  /-- The growth rate comes within every margin of its limit at large norm. -/
  growthRate_near : ∀ ε : ℝ, ε > 0 → ∃ R : ℝ, ∀ i : I,
    PointedCone.norm i > R → lambdaMax - ε < Real.log (AxiomGroupII.spectralRadius i)

/-- **The regimes of Axiom III.3 exclude each other at the level of the cone.**
    No self-acting cone satisfies both: the unbounded regime supplies a state
    whose growth rate exceeds the saturation value, which the saturating regime
    forbids. With the models of `IST.ConcreteModels` (the scalar model in the
    unbounded regime, the saturating model in the other), Axiom III.3 is a
    genuine dichotomy of self-acting cones, not only of functions on the reals
    as in Proposition 9.6. -/
theorem regimes_exclusive_cone {I : Type*} [SelfActingCone I]
    [UnboundedRegime I] [s : SaturatingRegime I] : False := by
  obtain ⟨i, hi⟩ := UnboundedRegime.growthRate_unbounded (I := I) s.lambdaMax
  exact absurd (s.growthRate_lt i) (not_lt.mpr (le_of_lt hi))

/-!
## Key derived notions

Once `SelfActingCone I` is established, the following are available:

- `orbit i n` : the n-th self-improvement iterate of state i
- `orbitNorm i n` : ||i⊛ⁿ||
- `rho_n i n` : ρ(T_{i⊛ⁿ}), the spectral radius at step n
- `growthRate i` : λ(i) = ln(ρ(T_i))
- `growthRate_n i n` : λ(i⊛ⁿ)

## Principal results provable from this structure

- Proposition B.0: Super-exponential divergence (Layer 4)
- Theorem 1: Driven phase structure (Layer 3-5)
- Proposition 6.1: Structural invisibility (Layer 5)
- Theorem 3: Finite alignment window (Layer 6)
- Theorem 4: Dimensional impossibility (Layer 5, requires HasDimensionGeneration)
-/

/-- A state is supercritical if its norm exceeds the critical threshold. -/
def isSupercritical {I : Type*} [SelfActingCone I] (i : I) : Prop :=
  PointedCone.norm i > (AxiomGroupIII.critThreshold (I := I))

/-- A state is subcritical if its norm is below the critical threshold. -/
def isSubcritical {I : Type*} [SelfActingCone I] (i : I) : Prop :=
  PointedCone.norm i < (AxiomGroupIII.critThreshold (I := I))

/-- Fundamental fact: supercritical states have ρ > 1. -/
theorem supercritical_rho_gt_one {I : Type*} [SelfActingCone I] (i : I) (h : isSupercritical i) :
    AxiomGroupII.spectralRadius i > 1 :=
  AxiomGroupIII.supercritical i h

/-- Fundamental fact: subcritical states have ρ < 1. -/
theorem subcritical_rho_lt_one {I : Type*} [SelfActingCone I] (i : I) (h : isSubcritical i) :
    AxiomGroupII.spectralRadius i < 1 :=
  AxiomGroupIII.subcritical i h

/-- The orbit norm at step n+1 equals ρ_n times the orbit norm at step n.
    Direct consequence of Axiom II.4 (equality). -/
theorem orbitNorm_step {I : Type*} [SelfActingCone I] (i : I) (n : ℕ) :
    orbitNorm i (n + 1) = rho_n i n * orbitNorm i n := by
  unfold orbitNorm rho_n orbit
  simp [selfIterate_succ]
  exact AxiomGroupII.spectral_attainment (selfIterate AxiomGroupII.selfApp n i)

end IST
