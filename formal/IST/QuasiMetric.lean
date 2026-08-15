/-
  IST/QuasiMetric.lean
  Quasi-metric space: a distance function without the symmetry axiom.

  References:
  - Wilson (1931), "On quasi-metric spaces"
  - Kelly (1963), "Bitopological spaces"
  - Cobzas, Miculescu, Nicolae (2013), "Functional Analysis in Asymmetric Normed Spaces"

  Key difference from Mathlib's `MetricSpace`: no symmetry requirement.
  The quasi-triangle inequality uses a constant K >= 1.
-/
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Order.Filter.Basic

namespace IST

/-- A quasi-metric space: a set equipped with a distance function that
    satisfies positive definiteness and a quasi-triangle inequality,
    but NOT necessarily symmetry.

    Eq (1): d(i,k) <= K * [d(i,j) + d(j,k)]
    Eq (2): d_I : I x I -> R_>=0
    Eq (3): d(i|j) != d(j|i) in general -/
class QuasiMetricSpace (X : Type*) where
  /-- The quasi-distance function. Eq (2). -/
  qdist : X → X → ℝ
  /-- Non-negativity: d(x,y) >= 0. -/
  qdist_nonneg : ∀ x y, qdist x y ≥ 0
  /-- Identity of indiscernibles (forward): d(x,x) = 0. -/
  qdist_self : ∀ x, qdist x x = 0
  /-- Identity of indiscernibles (reverse): d(x,y) = 0 implies x = y. -/
  qdist_eq_zero_iff : ∀ x y, qdist x y = 0 → x = y
  /-- Quasi-triangle inequality constant. K >= 1. -/
  K : ℝ
  /-- K >= 1. -/
  K_ge_one : K ≥ 1
  /-- Quasi-triangle inequality. Eq (1). -/
  qdist_triangle : ∀ x y z, qdist x z ≤ K * (qdist x y + qdist y z)
  -- Note: NO symmetry axiom. qdist x y ≠ qdist y x in general.

/-- A quasi-metric space is asymmetric if there exist points with
    d(x,y) ≠ d(y,x). Eq (3). -/
def QuasiMetricSpace.isAsymmetric {X : Type*} [QuasiMetricSpace X] : Prop :=
  ∃ x y : X, QuasiMetricSpace.qdist x y ≠ QuasiMetricSpace.qdist y x

/-- Forward Cauchy sequence in a quasi-metric space.
    A sequence (x_n) is forward Cauchy if for every ε > 0 there exists N
    such that d(x_n | x_m) < ε for all m > n > N.
    Axiom I.3. -/
def ForwardCauchy {X : Type*} [QuasiMetricSpace X] (seq : ℕ → X) : Prop :=
  ∀ ε > 0, ∃ N : ℕ, ∀ n m : ℕ, n > N → m > n →
    QuasiMetricSpace.qdist (seq n) (seq m) < ε

/-- Forward completeness: every forward Cauchy sequence converges.
    Axiom I.3. -/
class ForwardComplete (X : Type*) [QuasiMetricSpace X] where
  /-- Every forward Cauchy sequence has a limit. -/
  forward_complete : ∀ seq : ℕ → X, ForwardCauchy seq →
    ∃ lim : X, ∀ ε > 0, ∃ N : ℕ, ∀ n > N,
      QuasiMetricSpace.qdist (seq n) lim < ε

end IST
