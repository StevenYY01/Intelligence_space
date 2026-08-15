/-
  IST/Cone.lean
  Pointed cone with quasi-norm (gauge function).

  Axiom I.1: I is a pointed cone over the positive reals.
  - Scalar multiplication: for every i in I and s > 0, s * i is in I.
  - No addition: i_1 + i_2 is NOT required to belong to I.
  - Quasi-norm: ||.|| satisfies positive definiteness and positive homogeneity.

  The cone is embedded in an ambient space V (not formalized here;
  subtraction i - j is taken in V in concrete realizations).
-/
import IST.QuasiMetric

namespace IST

/-- A pointed cone with a gauge function (quasi-norm).
    This captures Axiom I.1: the topological structure of the intelligence space.

    The cone supports scalar multiplication by positive reals but NOT addition.
    The gauge function is positively definite and positively homogeneous. -/
class PointedCone (I : Type*) where
  /-- The gauge function (quasi-norm). -/
  norm : I → ℝ
  /-- Scalar multiplication by a positive real. -/
  smul : ℝ → I → I
  /-- The norm is non-negative. -/
  norm_nonneg : ∀ i, norm i ≥ 0
  -- Note: The cone has no additive identity (zero element), so positive definiteness
  -- (||i|| = 0 iff i = 0) cannot be stated. All elements of the cone are assumed to
  -- have positive norm via the hypotheses of individual theorems where needed.
  -- The paper's PointedCone structure uses the ambient space's norm restricted to
  -- the cone interior, where positivity holds by construction.
  /-- Positive homogeneity: ||s * i|| = s * ||i|| for s > 0. -/
  norm_smul : ∀ (s : ℝ) (i : I), s > 0 → norm (smul s i) = s * norm i

/-- The norm of a state in the cone. Notation for `PointedCone.norm`. -/
noncomputable abbrev coneNorm {I : Type*} [PointedCone I] : I → ℝ := PointedCone.norm

end IST
