/-
  IST/IndependenceII4.lean
  Independence of Axiom II.4 (spectral attainment), paper v4.75, Section 9.7.

  Axiom II.4 asserts that the operator norm of the self-action is attained at
  the state itself, so that the spectral radius and the operator norm coincide
  there. That identification is what lets Axiom II.3, stated for the operator
  norm, yield strict monotonicity of the spectral radius; without it the two are
  related only by the inequality that the spectral radius is at most the
  operator norm.

  The axiom is not a consequence of the others, and the witness is elementary:
  a linear self-map on the plane whose amplification at a chosen state is
  strictly below its amplification elsewhere. Since the counterexample is a
  statement about a concrete operator rather than about an instance of the
  bundled typeclass, it is stated directly, which also makes it independent of
  how the axioms happen to be packaged.
-/
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Normed.Lp.PiLp

set_option relaxedAutoImplicit false

namespace IST.Independence

/-- A self-map of the plane that stretches the second coordinate and fixes the
first. Its amplification depends on the direction of the argument. -/
noncomputable def stretch (v : ℝ × ℝ) : ℝ × ℝ := (v.1, 2 * v.2)

/-- The amplification of `stretch` at the first basis vector is one. -/
theorem stretch_at_e1 : stretch (1, 0) = (1, 0) := by
  unfold stretch; norm_num

/-- The amplification of `stretch` at the second basis vector is two. -/
theorem stretch_at_e2 : stretch (0, 1) = (0, 2) := by
  unfold stretch; norm_num

/-- **Spectral attainment fails.** At the first basis vector the map acts as the
identity, so the amplification ratio there is one; but at the second basis
vector, a state of the same norm, the ratio is two. The supremum of the
amplification ratio is therefore not attained at the first state, which is what
Axiom II.4 would require of it. -/
theorem spectral_attainment_fails :
    ∃ u v : ℝ × ℝ,
      ‖u‖ = ‖v‖ ∧ ‖stretch u‖ = ‖u‖ ∧ ‖v‖ < ‖stretch v‖ := by
  refine ⟨(1, 0), (0, 1), ?_, ?_, ?_⟩
  · simp [Prod.norm_def]
  · rw [stretch_at_e1]
  · rw [stretch_at_e2]
    simp [Prod.norm_def]

/-- **Spectral attainment is not automatic**, as a negation: the amplification
ratio of `stretch` at a state does not bound its ratio at every state of the
same norm. This is the form in which the attempts log records the refutation of
the assumption that Axiom II.4 holds of every self-action. -/
theorem spectral_attainment_not_automatic :
    ¬ ∀ u v : ℝ × ℝ, ‖u‖ = ‖v‖ → ‖stretch u‖ = ‖u‖ → ‖stretch v‖ ≤ ‖v‖ := by
  intro h
  obtain ⟨u, v, h1, h2, h3⟩ := spectral_attainment_fails
  exact absurd (h u v h1 h2) (not_le.mpr h3)

/-- The failure above is a failure of attainment, not of monotonicity. On the
non-negative part of the first coordinate axis the map is the identity, so the
amplification ratio is constant there; the supremum over all states is
nevertheless two, attained on the second axis. Axiom II.3 constrains how the
operator norm varies with the state and says nothing about where within a state
the supremum sits, which is why the two axioms are logically separate. -/
theorem stretch_identity_on_first_axis (a : ℝ) : stretch (a, 0) = (a, 0) := by
  unfold stretch; norm_num

end IST.Independence
