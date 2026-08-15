/-
  IST/Basic.lean
  Intelligence Space Theory - Basic definitions and conventions
-/
import Mathlib.Topology.Basic
import Mathlib.Topology.Order
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Order.Filter.Basic

namespace IST

/-- The orbit of a state under iterated self-application.
    Uses Lean's built-in Function.iterate (notation f^[n]). -/
abbrev selfIterate {α : Type*} (selfApp : α → α) (n : ℕ) (i : α) : α :=
  selfApp^[n] i

@[simp]
theorem selfIterate_zero {α : Type*} (f : α → α) (x : α) : selfIterate f 0 x = x := rfl

@[simp]
theorem selfIterate_succ {α : Type*} (f : α → α) (n : ℕ) (x : α) :
    selfIterate f (n + 1) x = f (selfIterate f n x) :=
  Function.iterate_succ_apply' f n x

/-- Super-exponential growth: for every c > 1, eventually seq(n) > c^n. -/
def SuperExponentialGrowth (seq : ℕ → ℝ) : Prop :=
  ∀ c : ℝ, c > 1 → ∃ N : ℕ, ∀ n : ℕ, n > N → seq n > c ^ n

/-- A sequence is strictly increasing. -/
def StrictlyIncreasingSeq (seq : ℕ → ℝ) : Prop :=
  ∀ n : ℕ, seq (n + 1) > seq n

end IST
