/-
  IST/HilbertIncompatibility.lean
  Proposition G.1 (Incompatibility with Linear Unitary Dynamics), Appendix G.3:
  a unitary map cannot produce superlinear amplification of the norm.

  Level: B (P2 core theorem fully proved)
-/
import Mathlib.Analysis.InnerProductSpace.Basic

namespace IST

/-- Property P2: Superlinear amplification. -/
def HasSuperlinearAmplification (seq : Nat → ℝ) : Prop :=
  ∀ c : ℝ, c > 1 → ∃ N : Nat, ∀ n : Nat, n > N → seq n > c ^ n

/-- Unitarity: a continuous linear map U preserves the norm. -/
def IsUnitary {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (U : H →L[ℝ] H) : Prop :=
  ∀ v : H, ‖U v‖ = ‖v‖

/-- THEOREM G.1 (P2 core): Iterating a norm-preserving map preserves the norm.
    FULLY PROVED — no sorry.

    Key technique: `induction n generalizing v` so the IH is universal in v.
    Definition: f^[n+1] x = f^[n] (f x) (right composition in Lean 4). -/
theorem norm_iterate_of_isometry {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (U : H →L[ℝ] H) (hU : IsUnitary U) (n : Nat) (v : H) :
    ‖(⇑U)^[n] v‖ = ‖v‖ := by
  induction n generalizing v with
  | zero => simp
  | succ n ih =>
    /- Goal: ‖(⇑U)^[n+1] v‖ = ‖v‖
       By Lean 4 definition: (⇑U)^[n+1] v = (⇑U)^[n] ((⇑U) v)
       ih (U v) : ‖(⇑U)^[n] (U v)‖ = ‖U v‖
       hU v : ‖U v‖ = ‖v‖
       Chain: ‖(⇑U)^[n+1] v‖ = ‖(⇑U)^[n] (U v)‖ = ‖U v‖ = ‖v‖ -/
    exact (ih (U v)).trans (hU v)

/-- Synonym for readability. -/
theorem no_unitary_norm_growth {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (U : H →L[ℝ] H) (hU : IsUnitary U) (n : Nat) (v : H) :
    ‖(⇑U)^[n] v‖ = ‖v‖ :=
  norm_iterate_of_isometry U hU n v

/-- A constant sequence is not super-exponential.
    Helper for the incompatibility theorem. -/
theorem const_not_superexp (a : ℝ) : ¬ HasSuperlinearAmplification (fun _ => a) := by
  intro h
  obtain ⟨N, hN⟩ := h 2 (by norm_num : (2 : ℝ) > 1)
  -- hN : ∀ n > N, a > 2^n
  -- But 2^n → ∞, so this is impossible: pick n large enough that 2^n > a.
  -- Auxiliary: m ≤ 2^m for all natural numbers m (proved in ℕ, then cast).
  have nat_le_two_pow : ∀ k : ℕ, k ≤ 2 ^ k := by
    intro k; induction k with
    | zero => simp
    | succ n ih => calc
        n + 1 ≤ 2 ^ n + 1 := Nat.add_le_add_right ih 1
        _ ≤ 2 ^ n + 2 ^ n := Nat.add_le_add_left Nat.one_le_two_pow _
        _ = 2 ^ (n + 1) := by ring
  -- Archimedean: get m with a < m.
  obtain ⟨m, hm⟩ := exists_nat_gt a
  -- Pick n = max (N + 1) m, so n > N and n ≥ m.
  have key := hN (max (N + 1) m) (by omega)
  -- key : a > 2 ^ max (N + 1) m
  -- Chain: 2 ^ max(N+1, m) ≥ 2^m ≥ m > a, contradicting key.
  have h_m_le : (m : ℝ) ≤ (2 : ℝ) ^ max (N + 1) m := by
    calc (m : ℝ) ≤ (2 : ℝ) ^ m := by exact_mod_cast nat_le_two_pow m
      _ ≤ (2 : ℝ) ^ max (N + 1) m := by
          apply pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2)
          exact le_max_right _ _
  linarith

/-- Corollary: Unitary evolution is incompatible with superlinear amplification.
    The iterate sequence is constant (= ‖ψ₀‖), and no constant sequence
    is super-exponential. -/
-- Carried in the signature, not used: the contradiction does not use the norm being positive. Exempted one declaration
-- at a time so that a future unused hypothesis is still reported.
@[nolint unusedArguments]
theorem unitary_incompatible_with_superlinear {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (U : H →L[ℝ] H) (hU : IsUnitary U) (ψ₀ : H) (_hψ : ‖ψ₀‖ > 0) :
    ¬ HasSuperlinearAmplification (fun n => ‖(⇑U)^[n] ψ₀‖) := by
  -- The sequence is constantly ‖ψ₀‖.
  have h_eq : (fun n => ‖(⇑U)^[n] ψ₀‖) = (fun _ => ‖ψ₀‖) := by
    ext n; exact no_unitary_norm_growth U hU n ψ₀
  rw [h_eq]
  exact const_not_superexp ‖ψ₀‖
