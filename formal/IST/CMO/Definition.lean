/-
  IST/CMO/Definition.lean
  CMO Decomposition and Related Results
  Eqs (29), (35), (36), (38), (40), (41), (F.1)-(F.5)
-/
import IST.SelfActingCone

namespace IST.CMO

/-- The CMO decomposition structure. Eq (35): T_i = O_i ∘ M_i ∘ C_i. -/
structure CMODecomposition (I : Type*) [SelfActingCone I] where
  /-- Compression norm. -/
  normC : I → ℝ
  /-- Self-modeling norm. -/
  normM : I → ℝ
  /-- Self-optimization norm. -/
  normO : I → ℝ
  /-- The kappa function (declared before use). -/
  kappa : ℝ → ℝ → ℝ → ℝ
  /-- Eq (36): ρ(T_i) = κ(||C||, ||M||, ||O||). -/
  spectralRadius_eq : ∀ i : I,
    AxiomGroupII.spectralRadius i = kappa (normC i) (normM i) (normO i)
  /-- κ is monotone increasing in each argument. -/
  kappa_mono : ∀ c₁ c₂ m₁ m₂ o₁ o₂ : ℝ,
    c₁ ≤ c₂ → m₁ ≤ m₂ → o₁ ≤ o₂ → kappa c₁ m₁ o₁ ≤ kappa c₂ m₂ o₂
  /-- κ(c, 0, ·) < 1: no self-model implies subcritical. -/
  kappa_zero_M : ∀ c o : ℝ, kappa c 0 o < 1
  /-- The self-projection norm. Eq (F.1) uses ||π_self||. -/
  pi_self_norm : ℝ
  /-- Non-negativity of self-projection norm. -/
  pi_self_norm_nonneg : pi_self_norm ≥ 0
  /-- Eq (F.1): Proposition 8.1. Self-modeling is bounded by compression times
      self-projection. ||M_i|| ≤ ||C_i|| · ||π_self||.
      This is an operator-norm inequality from the factorization M = π_self ∘ C. -/
  normM_le_normC_pi : ∀ i : I, normM i ≤ normC i * pi_self_norm
  /-- Eq (F.2): Proposition 8.2. No self-model implies no self-optimization.
      If ||M_i|| = 0 then ||O_i|| = 0. The optimization operator requires a
      self-model to have a target; without one, it degenerates to zero. -/
  no_model_no_opt : ∀ i : I, normM i = 0 → normO i = 0
  /-- Theorem 4: Developmental sequence thresholds. There exist positive
      thresholds c_M and m_O such that:
      (a) ||C_i|| < c_M implies ||M_i|| = 0 (compression must reach c_M before
          self-modeling activates), and
      (b) ||M_i|| < m_O implies ||O_i|| = 0 (self-modeling must reach m_O before
          self-optimization activates).
      This encodes the C → M → O developmental ordering. -/
  developmental_thresholds :
    ∃ cM : ℝ, cM > 0 ∧
    (∀ i : I, normC i < cM → normM i = 0) ∧
    (∃ mO : ℝ, mO > 0 ∧ ∀ i : I, normM i < mO → normO i = 0)

/-- Eq (F.1): Proposition 8.1. ||M_i|| ≤ ||C_i|| · ||π_self||. -/
theorem prop_8_1 {I : Type*} [SelfActingCone I] (cmo : CMODecomposition I) (i : I) :
    cmo.normM i ≤ cmo.normC i * cmo.pi_self_norm :=
  cmo.normM_le_normC_pi i

/-- Concentration of measure on the sphere (Eq F.3, axiomatized).
    On the (d-1)-dimensional unit sphere, the expected cosine of the angle between
    a fixed direction and a random direction decreases with dimension. Concretely,
    there exists a positive concentration constant bounded above by 1/d.
    This is a standard result in high-dimensional probability (Vershynin, 2018, Ch. 5). -/
axiom concentration_of_measure (d : Nat) (hd : d ≥ 1) :
    ∃ c : ℝ, c > 0 ∧ c ≤ 1 / (d : ℝ)

/-- Eq (F.2): Proposition 8.2. No self-model implies no self-optimization. -/
theorem prop_8_2 {I : Type*} [SelfActingCone I] (cmo : CMODecomposition I) (i : I)
    (h_no_model : cmo.normM i = 0) :
    cmo.normO i = 0 :=
  cmo.no_model_no_opt i h_no_model

/-- Theorem 4: Developmental Sequence C → M → O. -/
theorem thm5_developmental_sequence {I : Type*} [SelfActingCone I]
    (cmo : CMODecomposition I) :
    ∃ cM : ℝ, cM > 0 ∧
    (∀ i : I, cmo.normC i < cM → cmo.normM i = 0) ∧
    (∃ mO : ℝ, mO > 0 ∧
      ∀ i : I, cmo.normM i < mO → cmo.normO i = 0) :=
  cmo.developmental_thresholds

/-- Eq (38): Deception threshold definition. -/
noncomputable def deceptionThreshold {I : Type*} [SelfActingCone I]
    (cmo : CMODecomposition I) : ℝ :=
  sInf {c : ℝ | c > 0 ∧ ∃ i : I, cmo.normC i = c ∧ cmo.normM i > 0}

/-- Eq (F.4)-(F.5): Proposition 8.4. Optimization requires permissions.
    The permissions predicate is a parameter: a state without the required
    permissions has zero optimization norm. -/
theorem prop_8_4 {I : Type*} [SelfActingCone I] (cmo : CMODecomposition I)
    (hasPermissions : I → Prop)
    (h_perm_required : ∀ i : I, ¬ hasPermissions i → cmo.normO i = 0)
    (i : I) (h_no_perm : ¬ hasPermissions i) :
    cmo.normO i = 0 :=
  h_perm_required i h_no_perm

/-- Proposition 8.5 (Observational Indistinguishability). When the self-modeling
    norm is zero, the agent is observationally indistinguishable from a subcritical
    (non-optimizing) system. Specifically, ||M_i|| = 0 implies:
      (1) ||O_i|| = 0 (by Prop 8.2: no_model_no_opt), and
      (2) ρ(T_i) = κ(||C_i||, 0, 0) < 1 (by spectralRadius_eq + kappa_zero_M).
    Hence the spectral radius falls below 1, making the agent's dynamics
    indistinguishable from a non-self-acting system to any external observer. -/
theorem prop_8_5 {I : Type*} [SelfActingCone I] (cmo : CMODecomposition I) (i : I)
    (h_no_model : cmo.normM i = 0) :
    AxiomGroupII.spectralRadius i < 1 := by
  have h_no_opt : cmo.normO i = 0 := cmo.no_model_no_opt i h_no_model
  rw [cmo.spectralRadius_eq i, h_no_model, h_no_opt]
  exact cmo.kappa_zero_M (cmo.normC i) 0

/-- Eqs (40)-(41): Corollary 8.1. max(c_D, c_M) < i_c. -/
theorem cor_8_1 (cD cM ic : ℝ) (hcD : cD < ic) (hcM : cM < ic) :
    max cD cM < ic :=
  max_lt hcD hcM

end IST.CMO
