/-
  IST/AxiomGroupI.lean
  Axiom Group I: Topological-Metric Structure

  Axiom I.1: Cone structure (PointedCone)
  Axiom I.2: Quasi-metric (QuasiMetricSpace)

  Axiom I.3 (Forward Completeness) is omitted from the Lean formalization
  because no result depends on it. As stated until v4.75 (every bounded
  forward Cauchy sequence converges) it fails in every concrete model:
  1/(n+2) is bounded and forward Cauchy in the scalar model and converges in
  the quasi-metric to no positive real
  (`concreteQDist_bounded_forward_cauchy_no_positive_limit`). Paper v4.76
  restates it for sequences whose norms lie in a compact band of the positive
  half-line; the scalar model satisfies the restated form
  (`concreteQDist_forward_complete_on_band`), while the matrix and
  multi-dimensional models do not, by sequences whose ambient limits leave the
  state space. The ForwardComplete class remains in QuasiMetric.lean for
  reference.

  These are combined from Cone.lean and QuasiMetric.lean.
  This file bundles them and adds the compatibility condition
  that the quasi-metric is compatible with the cone norm.
-/
import IST.Cone
import IST.QuasiMetric

namespace IST

/-- Axiom Group I: The intelligence space has a pointed cone structure
    with a compatible quasi-metric.

    Eq (1): d(i,k) <= K[d(i,j) + d(j,k)]
    Eq (2): d_I : I x I -> R_>=0
    Eq (3): d_I(i|j) != d_I(j|i) in general
    Eq (4): concrete realization (verified in ConcreteModels)

    Note: Axiom I.3 (Forward Completeness) is omitted from this bundled
    class because no result depends on it; see the module header for its
    status in the concrete models, and QuasiMetric.lean for the standalone
    ForwardComplete class. -/
class AxiomGroupI (I : Type*) extends
    PointedCone I,
    QuasiMetricSpace I where
  /-- The quasi-metric is compatible with the norm:
      d(i,j) = 0 implies ||i|| = ||j|| (and more strongly i = j). -/
  metric_norm_compat : ∀ i j : I, qdist i j = 0 → norm i = norm j

end IST
