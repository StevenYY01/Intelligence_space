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
- Theorem 1: Phase transition (Layer 3-5)
- Proposition 6.1: Structural invisibility (Layer 5)
- Theorem 2: Finite alignment window (Layer 6)
- Theorem 3: Dimensional impossibility (Layer 5, requires HasDimensionGeneration)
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
