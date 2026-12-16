/-
  IST/CMO/Definition.lean
  CMO Decomposition and Related Results
  Eqs (34), (40), (41), (43), (45), (46), (F.1)-(F.4)
-/
import IST.SelfActingCone

namespace IST.CMO

/-- The CMO decomposition structure. Eq (40): T_i = O_i ∘ M_i ∘ C_i. -/
structure CMODecomposition (I : Type*) [SelfActingCone I] where
  /-- Compression norm. -/
  normC : I → ℝ
  /-- Self-modeling norm. -/
  normM : I → ℝ
  /-- Self-optimization norm. -/
  normO : I → ℝ
  /-- The kappa function (declared before use). -/
  kappa : ℝ → ℝ → ℝ → ℝ
  /-- Eq (41): ρ(T_i) = κ(||C||, ||M||, ||O||). -/
  spectralRadius_eq : ∀ i : I,
    AxiomGroupII.spectralRadius i = kappa (normC i) (normM i) (normO i)
  /-- κ is monotone increasing in each argument. -/
  kappa_mono : ∀ c₁ c₂ m₁ m₂ o₁ o₂ : ℝ,
    c₁ ≤ c₂ → m₁ ≤ m₂ → o₁ ≤ o₂ → kappa c₁ m₁ o₁ ≤ kappa c₂ m₂ o₂
    /-- The self-projection norm. Eq (F.1) uses ||π_self||. -/
  pi_self_norm : ℝ
  /-- Non-negativity of self-projection norm. -/
  pi_self_norm_nonneg : pi_self_norm ≥ 0
  /-- Eq (F.1): Proposition 8.1. Self-modeling is bounded by compression times
      self-projection. ||M_i|| ≤ ||C_i|| · ||π_self||.
      This is an operator-norm inequality from the factorization M = π_self ∘ C. -/
  normM_le_normC_pi : ∀ i : I, normM i ≤ normC i * pi_self_norm
    /-- Theorem 5: Developmental sequence thresholds. There exist positive
      thresholds c_M and m_O such that:
      (a) ||C_i|| < c_M implies ||M_i|| = 0 (compression must reach c_M before
          self-modeling activates), and
      (b) ||M_i|| < m_O implies ||O_i|| = 0 (self-modeling must reach m_O before
          directed self-optimization activates; by Proposition 8.2 undirected
          self-modification has positive expected gain without a self-model, so
          ||O_i|| here is the directed part).
      This encodes the C → M → O developmental ordering. It is an assumption of
      the decomposition, not a consequence of Axiom Groups I to IV. -/
  developmental_thresholds :
    ∃ cM : ℝ, cM > 0 ∧
    (∀ i : I, normC i < cM → normM i = 0) ∧
    (∃ mO : ℝ, mO > 0 ∧ ∀ i : I, normM i < mO → normO i = 0)

/-- Eq (F.1): Proposition 8.1. ||M_i|| ≤ ||C_i|| · ||π_self||. -/
theorem prop_8_1 {I : Type*} [SelfActingCone I] (cmo : CMODecomposition I) (i : I) :
    cmo.normM i ≤ cmo.normC i * cmo.pi_self_norm :=
  cmo.normM_le_normC_pi i


/-- Theorem 5: Developmental Sequence C → M → O. A projection of the threshold
field, not a derivation. -/
theorem cmo_developmental_thresholds_field {I : Type*} [SelfActingCone I]
    (cmo : CMODecomposition I) :
    ∃ cM : ℝ, cM > 0 ∧
    (∀ i : I, cmo.normC i < cM → cmo.normM i = 0) ∧
    (∃ mO : ℝ, mO > 0 ∧
      ∀ i : I, cmo.normM i < mO → cmo.normO i = 0) :=
  cmo.developmental_thresholds

/-- **A genuine consequence of Proposition 8.1.** Where compression vanishes,
self-modelling vanishes with it. This is the degenerate case of the
developmental ordering, and unlike the threshold statement above it is derived
rather than assumed: it follows from the bound of Proposition 8.1 together with
non-negativity of the self-projection norm, with no appeal to the threshold
field.

The positive-threshold statement does not follow. Proposition 8.1 bounds the
self-modelling norm by a multiple of the compression norm, which forces nothing
about a gap near zero: a state with compression one thousandth and
self-modelling five ten-thousandths satisfies the bound and violates every
positive threshold. The thresholds are therefore a structural assumption of the
CMO decomposition, not a consequence of the axioms. -/
theorem cmo_zero_compression_zero_model {I : Type*} [SelfActingCone I]
    (cmo : CMODecomposition I) (i : I) (hC : cmo.normC i = 0)
    (hM : 0 ≤ cmo.normM i) : cmo.normM i = 0 := by
  have hb := cmo.normM_le_normC_pi i
  rw [hC, zero_mul] at hb
  exact le_antisymm hb hM

/-- Eq (43): Deception threshold definition. -/
noncomputable def deceptionThreshold {I : Type*} [SelfActingCone I]
    (cmo : CMODecomposition I) : ℝ :=
  sInf {c : ℝ | c > 0 ∧ ∃ i : I, cmo.normC i = c ∧ cmo.normM i > 0}

/-- Eqs (F.3)-(F.4): Proposition 8.4. Optimization requires permissions.
    The permissions predicate is a parameter: a state without the required
    permissions has zero optimization norm. -/
theorem prop_8_4 {I : Type*} [SelfActingCone I] (cmo : CMODecomposition I)
    (hasPermissions : I → Prop)
    (h_perm_required : ∀ i : I, ¬ hasPermissions i → cmo.normO i = 0)
    (i : I) (h_no_perm : ¬ hasPermissions i) :
    cmo.normO i = 0 :=
  h_perm_required i h_no_perm

/-- Eqs (45)-(46): Corollary 8.1. max(c_D, c_M) < i_c. -/
theorem max_lt_of_both_lt (cD cM ic : ℝ) (hcD : cD < ic) (hcM : cM < ic) :
    max cD cM < ic :=
  max_lt hcD hcM

end IST.CMO
