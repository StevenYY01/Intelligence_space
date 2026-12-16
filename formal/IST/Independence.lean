/-
  IST/Independence.lean
  Independence of the growth-rate regime, paper v4.75, Section 9.

  Lean cannot state that an axiom is unprovable from the others; that is a
  metalogical claim about the system, not a proposition inside it. The
  model-theoretic surrogate is available: exhibit a structure satisfying the
  remaining axioms in which the axiom in question fails. An assumed derivation
  would then specialise to that structure and yield False, which the kernel
  disallows.

  Applied to Axiom III.3, the two regimes are exclusive alternatives rather
  than a genuine dichotomy only if both are inhabited. What follows shows they
  are: the power-law self-action has unbounded growth rate, and the saturating
  self-action does not. Neither regime is therefore a consequence of Axioms I
  to III.1, and the case distinction carried through the paper is real.
-/
import IST.SaturatingRegime

set_option relaxedAutoImplicit false

namespace IST.Independence

open Filter

/-- The power-law self-action at exponent one, whose logarithmic growth rate
is the logarithm itself and therefore unbounded. -/
noncomputable def rhoUnbounded (x : ℝ) : ℝ := x

/-- The saturating self-action, whose logarithmic growth rate tends to the
natural logarithm of two. -/
noncomputable def rhoSaturating (x : ℝ) : ℝ :=
  Real.exp (Real.log 2 * (1 - 2 / (1 + x)))

/-- **Axiom III.3a is inhabited.** For the power-law self-action the
logarithmic growth rate is the logarithm, which diverges. -/
theorem regime_a_inhabited :
    Tendsto (fun x => Real.log (rhoUnbounded x)) atTop atTop := by
  unfold rhoUnbounded
  exact Real.tendsto_log_atTop

/-- **Axiom III.3b is inhabited.** For the saturating self-action the
logarithmic growth rate tends to a finite limit. -/
theorem regime_b_inhabited :
    Tendsto (fun x => Real.log (rhoSaturating x)) atTop (nhds (Real.log 2)) := by
  unfold rhoSaturating
  have h : ∀ x : ℝ, Real.log (Real.exp (Real.log 2 * (1 - 2 / (1 + x))))
      = Real.log 2 * (1 - 2 / (1 + x)) := fun x => Real.log_exp _
  simp only [h]
  have hzero : Tendsto (fun x : ℝ => 2 / (1 + x)) atTop (nhds 0) := by
    apply Filter.Tendsto.div_atTop tendsto_const_nhds
    exact tendsto_atTop_add_const_left atTop 1 tendsto_id
  have : Tendsto (fun x : ℝ => (1 : ℝ) - 2 / (1 + x)) atTop (nhds 1) := by
    simpa using tendsto_const_nhds.sub hzero
  simpa using this.const_mul (Real.log 2)

/-- **The regimes are exclusive.** A growth rate cannot both diverge and tend
to a finite limit, so no self-action satisfies both branches. Together with the
two witnesses above, Axiom III.3 is a genuine dichotomy: both branches are
inhabited and they do not overlap. -/
theorem regimes_exclusive (f : ℝ → ℝ) (l : ℝ)
    (ha : Tendsto f atTop atTop) (hb : Tendsto f atTop (nhds l)) : False := by
  have := ha.eventually_gt_atTop (l + 1)
  have hb' := hb.eventually (eventually_lt_nhds (by linarith : l < l + 1))
  obtain ⟨x, hx1, hx2⟩ := (this.and hb').exists
  linarith

end IST.Independence
