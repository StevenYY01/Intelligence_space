/-
  IST/ConcreteModels/MatrixModel.lean
  Matrix Power-Law Model (Section 9.4)

  I = Sym_d++(R), T_A(B) = A^{alpha/2} B A^{alpha/2}, ||A|| = mu_max(A).
  Second consistency proof for the axiom system.

  Level: C (concrete model computation)

  Eqs verified: (51)-(61)

  Design: matrixPower and congruenceAction are defined concretely via
  Mathlib4's Continuous Functional Calculus (CFC), specifically CFC.rpow
  which provides real powers of self-adjoint operators. The CFC for
  Hermitian matrices is established in Mathlib4 via
  Matrix.IsHermitian.instContinuousFunctionalCalculus, and the MatrixOrder
  scope provides PartialOrder, StarOrderedRing, and NonnegSpectrumClass
  instances on Matrix n n K.

  Key Mathlib4 machinery:
  - CFC.rpow (a : A) (y : R) : A -- real power via functional calculus
  - CFC.rpow_add : a^(x+y) = a^x * a^y (requires IsUnit a)
  - CFC.rpow_one : a^1 = a
  - CFC.rpow_rpow : (a^x)^y = a^(x*y) (requires x != 0, IsStrictlyPositive)
  - IsStrictlyPositive.rpow : IsStrictlyPositive a -> IsStrictlyPositive (a^y)
  - isStrictlyPositive_iff_posDef : PosDef equivalence for matrices
  - Matrix.PosDef.mul_mul_conjTranspose_same : congruence preserves PosDef
  - vecMul_injective_iff_isUnit : invertibility gives vecMul injectivity

  Concretely proved (no axiom/sorry): matrixPower, congruenceAction,
  selfApp_eq, iterate_eq, maxEigenvalue, maxEigenvalue_pos,
  congruenceOpNorm, opNorm_eq, critical_surface.

  Remaining axiom:
  - norm_trajectory: requires spectral mapping theorem for maxEigenvalue
    under CFC rpow, which is not directly available in Mathlib4.

  Until v4.75 two further axioms were declared. `uhlmannFidelity` was an
  uninterpreted constant standing for Eq (65); it is now defined by the formula,
  through the functional-calculus square root. `matrix_invisibility` asserted
  Eq (66) as printed until v4.75, that the fidelity of a fixed bounded state
  with the iterates of a supercritical one tends to zero. That is false for the
  fidelity of Eq (65): the fidelity is invariant under positive rescaling of
  either argument, the normalised iterates converge to the projector onto the
  leading eigenvector, and the limit is sqrt(<v, B v> / tr B) > 0 (0.821083 for
  A = diag(2, 0.5) and B = diag(0.9, 0.3) rotated by 0.4 radians; checked in
  verification/verify_proof_reading.py). Over an uninterpreted constant the
  axiom was consistent and constrained nothing; over the defined fidelity it
  would be false, so it was removed rather than kept as a debt.
-/
import IST.SelfActingCone
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

-- MatrixOrder provides PartialOrder, StarOrderedRing, NonnegSpectrumClass,
-- and ContinuousFunctionalCalculus instances on Matrix n n K.
open scoped MatrixOrder

set_option maxHeartbeats 800000

namespace IST.ConcreteModels

/-- Matrix model parameters. -/
structure MatrixParams where
  /-- The dimension of the matrices. -/
  d : ℕ
  hd : d ≥ 1
  /-- The self-action exponent. -/
  α : ℝ
  hα : α > 0
  /-- The comparability exponent. -/
  β : ℝ
  hβ_pos : β > 0
  hβ_lt : β < 1

/-- Positive definite symmetric matrices over R.
    Eq (56): L = Sym_d++(R) = {A in R^{d x d} : A^T = A, A succ 0}. -/
def PosDef (n : ℕ) := {A : Matrix (Fin n) (Fin n) ℝ // A.PosDef}

/-- Eq (57): Gauge function = operator norm = largest eigenvalue.
    ||A|| = ||A||_op = mu_max(A).
    Defined via Mathlib4 spectral theory: eigenvalues returns eigenvalues
    indexed by n, and we take the supremum over Fin n using Finset.sup'.
    Requires n >= 1 (NeZero n) so that Fin n is nonempty. -/
noncomputable def maxEigenvalue {n : ℕ} [NeZero n] (A : PosDef n) : ℝ :=
  Finset.univ.sup' ⟨⟨0, Fin.pos'⟩, Finset.mem_univ _⟩ (A.property.isHermitian.eigenvalues)

/-- The largest eigenvalue of a positive definite matrix is positive.
    Follows from the fact that all eigenvalues of a PosDef matrix are positive
    and the maximum of positive values is positive. -/
theorem maxEigenvalue_pos {n : ℕ} [NeZero n] (A : PosDef n) : maxEigenvalue A > 0 := by
  unfold maxEigenvalue
  apply lt_of_lt_of_le (A.property.eigenvalues_pos ⟨0, Fin.pos'⟩)
  exact Finset.le_sup' _ (Finset.mem_univ _)

/-- Auxiliary: a PosDef matrix is IsStrictlyPositive in the MatrixOrder sense.
    This bridges our PosDef subtype with Mathlib4's CFC machinery. -/
theorem posDef_isStrictlyPositive {n : ℕ} (A : PosDef n) :
    IsStrictlyPositive A.val :=
  A.property.isStrictlyPositive

/-- Eq (58): Matrix power via spectral decomposition.
    A^alpha = U diag(mu_1^alpha, ..., mu_d^alpha) U^T.
    Defined concretely via CFC.rpow, which implements real powers through
    the continuous functional calculus for Hermitian matrices:
      A^alpha = cfc (fun x : NNReal => x ^ alpha) A
    This is equal to U * diag(f(lambda_i)) * U^T where f(x) = x^alpha
    by Matrix.IsHermitian.cfc_eq.
    The result is PosDef because IsStrictlyPositive is preserved by rpow
    (IsStrictlyPositive.rpow) and IsStrictlyPositive <-> PosDef for matrices
    (isStrictlyPositive_iff_posDef). -/
noncomputable def matrixPower {n : ℕ} (A : PosDef n) (α : ℝ) : PosDef n :=
  ⟨A.val ^ α,
   Matrix.isStrictlyPositive_iff_posDef.mp
     (IsStrictlyPositive.rpow A.val α (posDef_isStrictlyPositive A))⟩

/-- The underlying matrix of matrixPower is CFC.rpow applied to the raw matrix. -/
theorem matrixPower_val {n : ℕ} (A : PosDef n) (α : ℝ) :
    (matrixPower A α).val = A.val ^ α := rfl

/-- Auxiliary: the CFC rpow of a PosDef matrix is PosDef. -/
theorem rpow_posDef {n : ℕ} (A : PosDef n) (α : ℝ) :
    (A.val ^ α).PosDef :=
  Matrix.isStrictlyPositive_iff_posDef.mp
    (IsStrictlyPositive.rpow A.val α (posDef_isStrictlyPositive A))

/-- Auxiliary: PosDef is preserved under self-adjoint conjugation S * B * S
    when S and B are both PosDef. Uses Matrix.PosDef.mul_mul_conjTranspose_same
    which gives (S * B * S^H).PosDef when B is PosDef and S.vecMul is injective.
    Since S is Hermitian (PosDef => Hermitian), S^H = S, so S * B * S^H = S * B * S.
    The vecMul injectivity follows from IsUnit S (PosDef => invertible). -/
theorem posDef_congruence {n : ℕ} {B S : Matrix (Fin n) (Fin n) ℝ}
    (hB : B.PosDef) (hS : S.PosDef) :
    (S * B * S).PosDef := by
  -- S * B * S = S * B * S^H since S is Hermitian (PosDef => Hermitian => S^H = S).
  have hSH : S * B * S = S * B * S.conjTranspose := by
    congr 1
    exact hS.isHermitian.eq.symm
  rw [hSH]
  exact hB.mul_mul_conjTranspose_same
    (Matrix.vecMul_injective_iff_isUnit.mpr hS.isUnit)

/-- Eq (59): Congruence action. T_A(B) = A^{alpha/2} B A^{alpha/2}.
    Preserves positive definiteness because A^{alpha/2} is PosDef (by rpow_posDef),
    and S * B * S is PosDef when both S and B are PosDef (by posDef_congruence).
    Concretely defined via CFC.rpow for the half-power. -/
noncomputable def congruenceAction {n : ℕ} (A B : PosDef n) (α : ℝ) : PosDef n :=
  ⟨A.val ^ (α / 2) * B.val * (A.val ^ (α / 2)),
   posDef_congruence B.property (rpow_posDef A (α / 2))⟩

/-- The underlying matrix of congruenceAction is A^{alpha/2} * B * A^{alpha/2}. -/
theorem congruenceAction_val {n : ℕ} (A B : PosDef n) (α : ℝ) :
    (congruenceAction A B α).val = A.val ^ (α / 2) * B.val * (A.val ^ (α / 2)) := rfl

/-- Eq (60): Self-application. A star A = A^{1+alpha}.
    A^{alpha/2} * A * A^{alpha/2} = A^{1+alpha}.
    Proof works from the right-hand side using rpow_add:
      A^{1+alpha} = A^{(alpha/2 + (1 + alpha/2))} (arithmetic)
                  = A^{alpha/2} * A^{1 + alpha/2}  (rpow_add)
                  = A^{alpha/2} * (A^1 * A^{alpha/2})  (rpow_add)
                  = A^{alpha/2} * (A * A^{alpha/2})     (rpow_one)
                  = A^{alpha/2} * A * A^{alpha/2}       (mul_assoc)
    Requires IsUnit A.val which follows from PosDef. -/
-- Carried in the signature, not used: definitional; the positivity is not needed. Exempted one declaration
-- at a time so that a future unused hypothesis is still reported.
@[nolint unusedArguments]
theorem selfApp_eq {n : ℕ} (A : PosDef n) (α : ℝ) (_hα : α > 0) :
    congruenceAction A A α = matrixPower A (1 + α) := by
  apply Subtype.ext
  show A.val ^ (α / 2) * A.val * (A.val ^ (α / 2)) = A.val ^ (1 + α)
  have hU : IsUnit A.val := (posDef_isStrictlyPositive A).isUnit
  have hNN : (0 : Matrix (Fin n) (Fin n) ℝ) ≤ A.val := (posDef_isStrictlyPositive A).nonneg
  -- Work from the right: rewrite (1 + alpha) as alpha/2 + (1 + alpha/2)
  rw [show 1 + α = α / 2 + (1 + α / 2) from by ring]
  rw [CFC.rpow_add hU]
  -- Now rhs = A.val ^ (alpha/2) * A.val ^ (1 + alpha/2)
  -- Split: (1 + alpha/2) = 1 + alpha/2
  rw [show (1 : ℝ) + α / 2 = 1 + α / 2 from rfl, CFC.rpow_add hU]
  -- Now rhs = A.val ^ (alpha/2) * (A.val ^ 1 * A.val ^ (alpha/2))
  rw [CFC.rpow_one A.val hNN]
  -- Now rhs = A.val ^ (alpha/2) * (A.val * A.val ^ (alpha/2))
  -- lhs = A.val ^ (alpha/2) * A.val * A.val ^ (alpha/2)
  rw [mul_assoc]

/-- Matrix self-application: A star A = T_A(A) = A^{alpha/2} A A^{alpha/2}.
    This is the concrete self-improvement operator for the matrix model. -/
noncomputable def matrixSelfApp {n : ℕ} (α : ℝ) (A : PosDef n) : PosDef n :=
  congruenceAction A A α

/-- Operator norm of the congruence action T_A on PosDef n.
    ||T_A||_op = sup_{B != 0} ||T_A(B)|| / ||B|| = mu_max(A)^alpha.
    Defined directly as mu_max(A)^alpha, which is the value it takes
    (supremum attained at rank-1 projector onto leading eigenvector). -/
noncomputable def congruenceOpNorm {n : ℕ} [NeZero n] (A : PosDef n) (α : ℝ) : ℝ :=
  maxEigenvalue A ^ α

/-- Auxiliary: matrixPower distributes as rpow_rpow at the raw matrix level.
    (A^x)^y = A^(x*y) when x != 0 and A is strictly positive. -/
theorem matrixPower_matrixPower {n : ℕ} (A : PosDef n) (x y : ℝ) (hx : x ≠ 0) :
    matrixPower (matrixPower A x) y = matrixPower A (x * y) := by
  apply Subtype.ext
  show (A.val ^ x) ^ y = A.val ^ (x * y)
  exact CFC.rpow_rpow A.val x y hx (posDef_isStrictlyPositive A)

/-- Eq (61): Iterates. A^{star n} = A^{(1+alpha)^n}.
    By induction on k using selfApp_eq at each step.
    Base case: A^{star 0} = A = A^{(1+alpha)^0} = A^1.
    Inductive step: A^{star (k+1)} = selfApp(A^{star k})
      = selfApp(A^{(1+alpha)^k})           (inductive hypothesis)
      = (A^{(1+alpha)^k})^{1+alpha}        (selfApp_eq)
      = A^{(1+alpha)^k * (1+alpha)}        (rpow_rpow)
      = A^{(1+alpha)^{k+1}}               (exponent arithmetic). -/
theorem iterate_eq {n : ℕ} (A : PosDef n) (α : ℝ) (hα : α > 0) (k : ℕ) :
    IST.selfIterate (matrixSelfApp α) k A = matrixPower A ((1 + α) ^ k) := by
  induction k with
  | zero =>
    simp only [IST.selfIterate_zero, pow_zero]
    apply Subtype.ext
    show A.val = A.val ^ (1 : ℝ)
    exact (CFC.rpow_one A.val (posDef_isStrictlyPositive A).nonneg).symm
  | succ k ih =>
    simp only [IST.selfIterate_succ]
    rw [ih]
    show matrixSelfApp α (matrixPower A ((1 + α) ^ k)) =
      matrixPower A ((1 + α) ^ (k + 1))
    unfold matrixSelfApp
    rw [selfApp_eq _ _ hα]
    have hexp_ne : (1 + α) ^ k ≠ 0 := by positivity
    rw [matrixPower_matrixPower A _ _ hexp_ne, pow_succ]

/-- AXIOM: Eq (62): Norm trajectory. ||A^{star n}||_F = mu_max(A)^{(1+alpha)^n}.
    The largest eigenvalue of the k-th iterate equals mu_max(A) raised to
    the power (1+alpha)^k. Follows from iterate_eq and the spectral mapping
    theorem mu_max(A^s) = mu_max(A)^s for s > 0.
    Axiomatized because proving the spectral mapping theorem for maxEigenvalue
    under CFC.rpow requires showing that rpow permutes eigenvalues monotonically,
    which is not directly available as a single lemma in Mathlib4. -/
axiom norm_trajectory {n : ℕ} [NeZero n] (A : PosDef n) (α : ℝ) (hα : α > 0) (k : ℕ) :
    maxEigenvalue (IST.selfIterate (matrixSelfApp α) k A) =
      maxEigenvalue A ^ ((1 + α) ^ k)

/-- Eq (63): Operator norm. ||T_A||_op = mu_max(A)^alpha.
    Definitionally true since congruenceOpNorm is defined as mu_max(A)^alpha. -/
-- Carried in the signature, not used: definitional; the positivity is not needed. Exempted one declaration
-- at a time so that a future unused hypothesis is still reported.
@[nolint unusedArguments]
theorem opNorm_eq {n : ℕ} [NeZero n] (A : PosDef n) (α : ℝ) (_hα : α > 0) :
    congruenceOpNorm A α = maxEigenvalue A ^ α := by
  rfl

/-- Eq (64): Critical surface. rho(T_A) = 1 iff mu_max(A) = 1.
    Since rho(T_A) = ||T_A||_op = mu_max(A)^alpha and alpha > 0,
    we have mu_max(A)^alpha = 1 iff mu_max(A) = 1.
    Proof: for x > 0 and alpha > 0, x^alpha = 1 iff x = 1. -/
theorem critical_surface {n : ℕ} [NeZero n] (A : PosDef n) (α : ℝ) (hα : α > 0) :
    maxEigenvalue A ^ α = 1 ↔ maxEigenvalue A = 1 := by
  constructor
  · intro h
    have h0 := le_of_lt (maxEigenvalue_pos A)
    rwa [← Real.one_rpow α, Real.rpow_left_inj h0 zero_le_one (ne_of_gt hα)] at h
  · intro h
    rw [h, Real.one_rpow]

/-- Eq (65): normalised Uhlmann-Jozsa fidelity, the comparability functional of
    the matrix model: F(A, B) = tr sqrt(A^{1/2} B A^{1/2}) / sqrt(tr A * tr B).
    Defined through the square root of the continuous functional calculus.
    Until v4.75 this was a declared axiom, an uninterpreted constant; the
    formula is now the definition. Section 9.4 of the paper records that this
    functional is symmetric, so it does not satisfy Axiom IV.2, and that Axiom
    IV.3 fails for it; neither is formalised here. -/
noncomputable def uhlmannFidelity {n : ℕ} (A B : PosDef n) : ℝ :=
  Matrix.trace (CFC.sqrt (CFC.sqrt A.val * B.val * CFC.sqrt A.val)) /
    Real.sqrt (Matrix.trace A.val * Matrix.trace B.val)

end IST.ConcreteModels
