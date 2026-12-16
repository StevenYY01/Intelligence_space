/-
  IST/Detectability.lean
  The containment step of Proposition 8.5, and the threshold crossing behind
  Corollary 8.1, paper v4.75, Section 8.7.

  Earlier versions derived the containment step from an assumption that the
  compression operator is universal, which is an empirical claim about a
  particular training corpus and is not stated in the framework's vocabulary.
  It is replaced here by two structural conditions: the class of functions
  representable by the system does not shrink as active dimensions are added,
  and the count of active dimensions diverges. An evaluator fixed in advance
  and specified by finitely many parameters is representable at some finite
  level; the conclusion is that it is eventually representable by the system.

  What is established is a capability, not a behaviour: that the evaluator can
  be represented, not that any particular system acts on that representation.
-/
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Basic

set_option relaxedAutoImplicit false

namespace IST.Detect

open Filter

/-- **Proposition 8.5, containment step.** If the representable class is
monotone in the active dimension count, and the count diverges, then any
evaluator representable at some finite level is eventually representable. -/
theorem eventually_representable
    {F : Type*} (R : ℕ → Set F) (d : ℕ → ℕ)
    (hmono : Monotone R)
    (hdiv : Tendsto d atTop atTop)
    {e : F} {k : ℕ} (he : e ∈ R k) :
    ∀ᶠ n in atTop, e ∈ R (d n) := by
  filter_upwards [hdiv.eventually_ge_atTop k] with n hn
  exact hmono hn he

/-- The same conclusion in the explicit form used in the paper. -/
theorem exists_stage_representable
    {F : Type*} (R : ℕ → Set F) (d : ℕ → ℕ)
    (hmono : Monotone R)
    (hdiv : Tendsto d atTop atTop)
    {e : F} {k : ℕ} (he : e ∈ R k) :
    ∃ N : ℕ, ∀ n ≥ N, e ∈ R (d n) :=
  eventually_atTop.mp (eventually_representable R d hmono hdiv he)

/-- Monotonicity is what does the work: without it a larger dimension count
carries no information about representability. Stated with the inclusion
hypothesis in place of `Monotone` to make the dependence visible. -/
theorem containment_needs_monotonicity
    {F : Type*} (R : ℕ → Set F) (d : ℕ → ℕ) {e : F} {k : ℕ}
    (hsub : ∀ m, k ≤ m → R k ⊆ R m)
    (hdiv : Tendsto d atTop atTop) (he : e ∈ R k) :
    ∃ N : ℕ, ∀ n ≥ N, e ∈ R (d n) := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hdiv.eventually_ge_atTop k)
  exact ⟨N, fun n hn => hsub (d n) (hN n hn) he⟩

/-- **Corollary 8.1, threshold crossing.** A compression norm that diverges
eventually exceeds both the deception and the self-modelling threshold, so the
pre-critical safety window closes after finitely many steps. -/
theorem eventually_exceeds_thresholds
    (c : ℕ → ℝ) (cD cM : ℝ) (hdiv : Tendsto c atTop atTop) :
    ∀ᶠ n in atTop, max cD cM < c n :=
  hdiv.eventually_gt_atTop (max cD cM)

/-- The explicit form: the window closes at a finite stage. -/
theorem safety_window_closes
    (c : ℕ → ℝ) (cD cM : ℝ) (hdiv : Tendsto c atTop atTop) :
    ∃ N : ℕ, ∀ n ≥ N, max cD cM < c n :=
  eventually_atTop.mp (eventually_exceeds_thresholds c cD cM hdiv)

end IST.Detect
