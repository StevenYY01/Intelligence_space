/-
  IST/AxiomGroupI.lean
  Axiom Group I: Topological-Metric Structure

  Axiom I.1: Cone structure (PointedCone)
  Axiom I.2: Quasi-metric (QuasiMetricSpace)

  Axiom I.3 (Forward Completeness) is omitted from the Lean formalization
  because the concrete models demonstrate it is not satisfiable for the
  chosen state spaces. Counterexample: x_n = 1/(n+1) in PosReal is forward
  Cauchy but has no limit in PosReal. No Level B theorem depends on this
  axiom. The ForwardComplete class remains in QuasiMetric.lean for reference.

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
    class because it is not satisfiable for the concrete models (PosReal,
    MultiDimState) and no Level B theorem depends on it. See QuasiMetric.lean
    for the standalone ForwardComplete class. -/
class AxiomGroupI (I : Type*) extends
    PointedCone I,
    QuasiMetricSpace I where
  /-- The quasi-metric is compatible with the norm:
      d(i,j) = 0 implies ||i|| = ||j|| (and more strongly i = j). -/
  metric_norm_compat : ∀ i j : I, qdist i j = 0 → norm i = norm j

end IST
