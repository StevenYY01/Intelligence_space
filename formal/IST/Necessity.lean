/-
  IST/Necessity.lean
  Counterexamples for hypotheses of the principal results, paper v4.75.

  Each theorem below states that a principal result with one hypothesis removed
  is false, and proves it in a model of the axioms that declares no axiom. They
  are the evidence `audit/RIGOUR.md` cites for a hypothesis it records as
  necessary: the check requires the cited theorem's statement to be a negation.

  Supercriticality. Theorem 6(a) to 6(d) and Propositions B.0 and B.0b assume
  that the state is supercritical. Without it each fails: below the critical
  threshold the orbit contracts to zero (Theorem 1(a)), in the scalar model and
  in the saturating model alike, and in the saturating model the logarithmic
  increments of a contracting orbit tend to minus the saturation value, not to
  the saturation value.

  The threshold of Theorem 3. Comparability is non-negative (Axiom Group IV),
  so at a threshold of zero nothing falls below it; in the generative model,
  where the other hypotheses of Theorem 3 hold, the conclusion fails there.

  Bounded reverse comparability, for Proposition 6.1. In the scalar model it
  fails along a supercritical orbit, and the conclusion fails with it.

  Two active dimensions, for Theorem 4 and Proposition D.1. With one active
  dimension the dimension recurrence is stationary, so a supercritical
  state of the generative model keeps one dimension along its orbit.

  The unbounded regime, for Theorem 1, Theorem 6(d) and Proposition B.0. In the
  saturating model, which is not in that regime, the supercritical orbit of two
  does not grow super-exponentially.

  Bounded comparability, for Theorem 3. In the scalar model it fails along a
  supercritical orbit, and the window never closes at the initial comparability.

  Each counterexample refutes the result with its hypothesis removed and every
  other hypothesis kept, quantified over every cone: `tools/check_rigour.py`
  checks this up to definitional unfolding. A refutation at one model would
  leave open whether that model meets the other hypotheses.
-/
import IST.ConcreteModels.SaturatingModel
import IST.NonVacuity
import IST.PhaseTransition

set_option relaxedAutoImplicit false

namespace IST.Necessity

open Filter
open IST.ConcreteModels

/-- One half: a state below the critical threshold, which is one in both the
scalar and the saturating model. -/
noncomputable def half : PosReal := ⟨1 / 2, by norm_num⟩

/-- A sequence that tends to zero does not tend to infinity. -/
private lemma not_atTop_of_tendsto_zero {f : ℕ → ℝ} (h0 : Tendsto f atTop (nhds 0)) :
    ¬ Tendsto f atTop atTop := by
  intro h
  obtain ⟨n, h1, h2⟩ :=
    ((h.eventually_gt_atTop 1).and (h0.eventually (gt_mem_nhds one_pos))).exists
  exact lt_irrefl (1 : ℝ) (lt_trans h1 h2)

/-- In the scalar model the orbit of one half tends to zero: Theorem 1(a) at a
subcritical state. -/
theorem scalar_half_tendsto_zero (p : ScalarParams) :
    Tendsto (@orbitNorm PosReal (scalarSAC p).toAxiomGroupI (scalarSAC p).toAxiomGroupII half)
      atTop (nhds 0) :=
  @thm1_undriven_subcritical PosReal (scalarSAC p) half (by show (1 / 2 : ℝ) < 1; norm_num)

/-- **Theorem 6(a) needs supercriticality.** Without the hypothesis the orbit
need not diverge: in the scalar model the orbit of one half tends to zero. -/
theorem orbitNorm_tendsto_needs_supercritical :
    ¬ ∀ (I : Type) [SelfActingCone I] (i : I), Tendsto (orbitNorm i) atTop atTop := by
  intro h
  exact not_atTop_of_tendsto_zero (scalar_half_tendsto_zero IST.Consistency.refParams)
    (@h PosReal (scalarSAC IST.Consistency.refParams) half)

/-- **Theorem 6(b) needs supercriticality.** In the scalar model the orbit of
one half falls below the norm of one half, so it does not exceed every
multiple of it. -/
theorem exceeds_any_multiple_needs_supercritical :
    ¬ ∀ (I : Type) [SelfActingCone I] (i j : I), PointedCone.norm j > 0 →
      ∀ M : ℝ, ∃ N : ℕ, ∀ n > N, orbitNorm i n > M * PointedCone.norm j := by
  intro h
  have hpos : (0 : ℝ) < 1 * @PointedCone.norm PosReal
      (scalarSAC IST.Consistency.refParams).toAxiomGroupI.toPointedCone half := by
    show (0 : ℝ) < 1 * (1 / 2)
    norm_num
  obtain ⟨N, hN⟩ := @h PosReal (scalarSAC IST.Consistency.refParams) half half
    (by show (1 / 2 : ℝ) > 0; norm_num) 1
  obtain ⟨n, hlt, hn⟩ := (((scalar_half_tendsto_zero IST.Consistency.refParams).eventually
    (gt_mem_nhds hpos)).and (eventually_gt_atTop N)).exists
  exact lt_asymm hlt (hN n hn)

/-- **Theorem 6(c) needs supercriticality.** In the scalar model the ratio of
the orbit of one half to the norm of one half tends to zero. -/
theorem ratio_tendsto_needs_supercritical :
    ¬ ∀ (I : Type) [SelfActingCone I] (i j : I), PointedCone.norm j > 0 →
      Tendsto (fun n => orbitNorm i n / PointedCone.norm j) atTop atTop := by
  intro h
  have hj : @PointedCone.norm PosReal
      (scalarSAC IST.Consistency.refParams).toAxiomGroupI.toPointedCone half > 0 := by
    show (1 / 2 : ℝ) > 0
    norm_num
  have h0 := (scalar_half_tendsto_zero IST.Consistency.refParams).div_const
    (@PointedCone.norm PosReal
      (scalarSAC IST.Consistency.refParams).toAxiomGroupI.toPointedCone half)
  rw [zero_div] at h0
  exact not_atTop_of_tendsto_zero h0 (@h PosReal (scalarSAC IST.Consistency.refParams) half half hj)

/-- **Theorem 6(d) needs supercriticality.** The scalar model is in the
unbounded regime, and the orbit of one half stays below one, so it outruns no
geometric sequence. -/
theorem outruns_every_geometric_needs_supercritical :
    ¬ ∀ (I : Type) [SelfActingCone I] [UnboundedRegime I] (i : I),
      ∀ c > (1 : ℝ), ∃ N : ℕ, ∀ n > N, orbitNorm i n > c ^ n := by
  intro h
  obtain ⟨N, hN⟩ := @h PosReal (scalarSAC IST.Consistency.refParams)
    (scalar_unboundedRegime IST.Consistency.refParams) half 2 (by norm_num)
  obtain ⟨n, hlt, hn⟩ := (((scalar_half_tendsto_zero IST.Consistency.refParams).eventually
    (gt_mem_nhds one_pos)).and (eventually_gt_atTop N)).exists
  have h1 : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ (by norm_num)
  exact lt_irrefl (1 : ℝ) (lt_of_le_of_lt h1 (lt_trans (hN n hn) hlt))

/-- **Proposition B.0 needs supercriticality.** In the scalar model, which is in
the unbounded regime, the orbit of one half does not grow super-exponentially. -/
theorem superExponential_needs_supercritical :
    ¬ ∀ (I : Type) [SelfActingCone I] [UnboundedRegime I] (i : I),
      SuperExponentialGrowth (orbitNorm i) := by
  intro h
  obtain ⟨N, hN⟩ := @h PosReal (scalarSAC IST.Consistency.refParams)
    (scalar_unboundedRegime IST.Consistency.refParams) half 2 (by norm_num)
  obtain ⟨n, hlt, hn⟩ := (((scalar_half_tendsto_zero IST.Consistency.refParams).eventually
    (gt_mem_nhds one_pos)).and (eventually_gt_atTop N)).exists
  have h1 : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ (by norm_num)
  exact lt_irrefl (1 : ℝ) (lt_of_le_of_lt h1 (lt_trans (hN n hn) hlt))

/-- The saturating model at saturation value one. -/
noncomputable def satOne : SaturatingParams :=
  ⟨1, one_pos, 1, one_pos, 1 / 2, by norm_num, by norm_num⟩

/-- **Proposition B.0b needs supercriticality.** In the saturating model at
saturation value one, the orbit of one half tends to zero, and its logarithmic
increments, which are `(x - 1)/(x + 1)` at the norm `x`, tend to minus one, not
to the saturation value one. -/
theorem logIncrement_needs_supercritical :
    ¬ ∀ (I : Type) [SelfActingCone I] [s : SaturatingRegime I] (i : I),
      Tendsto (fun n => Real.log (orbitNorm i (n + 1)) - Real.log (orbitNorm i n))
        atTop (nhds s.lambdaMax) := by
  intro h
  have hlim := @h PosReal (satSAC satOne) (satRegime satOne) half
  have hzero : Tendsto
      (@orbitNorm PosReal (satSAC satOne).toAxiomGroupI (satSAC satOne).toAxiomGroupII half)
      atTop (nhds 0) :=
    @thm1_undriven_subcritical PosReal (satSAC satOne) half (by show (1 / 2 : ℝ) < 1; norm_num)
  have hstep : ∀ n,
      Real.log (@orbitNorm PosReal (satSAC satOne).toAxiomGroupI (satSAC satOne).toAxiomGroupII
          half (n + 1)) -
        Real.log (@orbitNorm PosReal (satSAC satOne).toAxiomGroupI
          (satSAC satOne).toAxiomGroupII half n) =
      1 * ((@orbitNorm PosReal (satSAC satOne).toAxiomGroupI (satSAC satOne).toAxiomGroupII
          half n - 1) /
        (@orbitNorm PosReal (satSAC satOne).toAxiomGroupI (satSAC satOne).toAxiomGroupII
          half n + 1)) := by
    intro n
    have hx : 0 < @orbitNorm PosReal (satSAC satOne).toAxiomGroupI
        (satSAC satOne).toAxiomGroupII half n :=
      (@orbit PosReal (satSAC satOne).toAxiomGroupI (satSAC satOne).toAxiomGroupII half n).2
    have hr : @rho_n PosReal (satSAC satOne).toAxiomGroupI (satSAC satOne).toAxiomGroupII
        half n = satRho 1 (@orbitNorm PosReal (satSAC satOne).toAxiomGroupI
          (satSAC satOne).toAxiomGroupII half n) := rfl
    rw [@orbitNorm_step PosReal (satSAC satOne) half n, hr,
      Real.log_mul (satRho_pos _ _).ne' hx.ne', log_satRho]
    ring
  have hinc : Tendsto (fun n =>
      Real.log (@orbitNorm PosReal (satSAC satOne).toAxiomGroupI (satSAC satOne).toAxiomGroupII
          half (n + 1)) -
        Real.log (@orbitNorm PosReal (satSAC satOne).toAxiomGroupI
          (satSAC satOne).toAxiomGroupII half n))
      atTop (nhds (1 * ((0 - 1) / (0 + 1)))) := by
    simp_rw [hstep]
    exact ((hzero.sub_const 1).div (hzero.add_const 1) (by norm_num)).const_mul 1
  have hval : (satRegime satOne).lambdaMax = 1 := rfl
  have hsame := tendsto_nhds_unique hinc hlim
  rw [hval] at hsame
  norm_num at hsame

/-- **The threshold of Theorem 3 must be positive.** In the generative model the
other hypotheses of Theorem 3 hold, and comparability is non-negative, so at a
threshold of zero no step brings it below. -/
theorem thm3_needs_positive_threshold :
    ¬ ∀ (I : Type) [SelfActingCone I] (iH iAGI : I), isSupercritical iAGI →
      PointedCone.norm iH > 0 → ∀ θ : ℝ,
      (∃ M : ℝ, M > 0 ∧ ∀ n, AxiomGroupIV.comp (orbit iAGI n) iH ≤ M) →
      ∃ N : ℕ, AxiomGroupIV.comp iH (orbit iAGI N) < θ := by
  intro h
  obtain ⟨iH, iAGI, hs, hH, hb⟩ := IST.NonVacuity.thm3_hypotheses_satisfiable
  obtain ⟨N, hN⟩ := h GenState iH iAGI hs hH 0 hb
  exact absurd hN (not_lt.mpr (AxiomGroupIV.comp_nonneg _ _))

/-- **Proposition 6.1 needs bounded reverse comparability.** In the scalar model
the hypothesis fails along the orbit of the supercritical state two, and so does
the conclusion: the comparability of the state one to that orbit never falls
below its initial value (`IST.NonVacuity.thm3_conclusion_fails_scalar`). -/
theorem prop_6_1_needs_bounded_reverse :
    ¬ ∀ (I : Type) [SelfActingCone I] (i : I) (j_seq : ℕ → I),
      PointedCone.norm i > 0 → (∀ n, PointedCone.norm (j_seq n) > 0) →
      Tendsto (fun n => PointedCone.norm (j_seq n)) atTop atTop →
      Tendsto (fun n => AxiomGroupIV.comp i (j_seq n)) atTop (nhds 0) := by
  intro h
  have hsup : @isSupercritical PosReal (scalarSAC IST.Consistency.refParams)
      (⟨2, two_pos⟩ : PosReal) := by
    show (1 : ℝ) < 2
    norm_num
  have hlim := @h PosReal (scalarSAC IST.Consistency.refParams) (⟨1, one_pos⟩ : PosReal)
    (@orbit PosReal (scalarSAC IST.Consistency.refParams).toAxiomGroupI
      (scalarSAC IST.Consistency.refParams).toAxiomGroupII ⟨2, two_pos⟩)
    (by show (1 : ℝ) > 0; norm_num)
    (fun n => (@orbit PosReal (scalarSAC IST.Consistency.refParams).toAxiomGroupI
      (scalarSAC IST.Consistency.refParams).toAxiomGroupII ⟨2, two_pos⟩ n).2)
    (@Cascade.orbitNorm_tendsto_atTop PosReal (scalarSAC IST.Consistency.refParams)
      ⟨2, two_pos⟩ hsup)
  apply IST.NonVacuity.thm3_conclusion_fails_scalar IST.Consistency.refParams
    ⟨1, one_pos⟩ ⟨2, two_pos⟩ hsup
  intro θ hθ
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hlim.eventually (gt_mem_nhds hθ))
  exact ⟨N, hN N le_rfl⟩

/-- A supercritical state of the generative model with one active dimension:
value two, norm two. -/
noncomputable def oneDimTwo : GenState := ⟨2, 1, two_pos, le_refl 1⟩

private lemma oneDimTwo_supercritical : isSupercritical oneDimTwo := by
  show genNorm oneDimTwo > 1
  norm_num [genNorm, oneDimTwo]

/-- With one active dimension the dimension recurrence is stationary, so
every state of the orbit has one active dimension. -/
private lemma oneDim_orbit_dim (n : ℕ) : (orbit oneDimTwo n).dim = 1 := by
  induction n with
  | zero => rfl
  | succ k ih =>
      have hstep : orbit oneDimTwo (k + 1) = genT (orbit oneDimTwo k) (orbit oneDimTwo k) := by
        show selfIterate AxiomGroupII.selfApp (k + 1) oneDimTwo = _
        rw [selfIterate_succ]
        rfl
      rw [hstep]
      show dimRecurrence (orbit oneDimTwo k).dim 1 = 1
      rw [ih]
      rfl

/-- **Theorem 4 needs two active dimensions.** In the generative model a
supercritical state with one active dimension keeps one along its orbit, so its
dimensional gap to itself never exceeds one. -/
theorem thm4_needs_two_dimensions :
    ¬ ∀ (I : Type) [SelfActingCone I] [HasDimensionGeneration I] (iAGI iH : I),
      isSupercritical iAGI → ∀ M : ℕ, ∃ N : ℕ,
        HasDimensionGeneration.activeDimCount (orbit iAGI N) -
          HasDimensionGeneration.activeDimCount iH > M := by
  intro h
  obtain ⟨N, hN⟩ := h GenState oneDimTwo oneDimTwo oneDimTwo_supercritical 1
  have hd : HasDimensionGeneration.activeDimCount (orbit oneDimTwo N) = 1 :=
    oneDim_orbit_dim N
  have h1 : HasDimensionGeneration.activeDimCount oneDimTwo = 1 := rfl
  rw [hd, h1] at hN
  omega

/-- **Proposition D.1 needs two active dimensions.** For the same state the
count of unconstrained degrees of freedom against itself is zero at every step. -/
theorem prop_D1_needs_two_dimensions :
    ¬ ∀ (I : Type) [SelfActingCone I] [HasDimensionGeneration I] (iAGI iH : I),
      isSupercritical iAGI → Tendsto (unconstrainedDoF iAGI iH) atTop atTop := by
  intro h
  have hlim := h GenState oneDimTwo oneDimTwo oneDimTwo_supercritical
  have hzero : unconstrainedDoF oneDimTwo oneDimTwo = fun _ => (0 : ℤ) := by
    funext n
    show ((orbit oneDimTwo n).dim : ℤ) - (oneDimTwo.dim : ℤ) = 0
    rw [oneDim_orbit_dim n]
    simp [oneDimTwo]
  rw [hzero] at hlim
  obtain ⟨n, hn⟩ := (hlim.eventually_gt_atTop 0).exists
  exact lt_irrefl 0 hn

/-- **Theorem 1 needs the unbounded regime.** In the saturating model the state
two is supercritical, so off the critical threshold, and its orbit does not grow
super-exponentially. -/
theorem thm1_needs_unbounded_regime :
    ¬ ∀ (I : Type) [SelfActingCone I] (i₀ : I),
      PointedCone.norm i₀ ≠ (AxiomGroupIII.critThreshold (I := I)) →
      (isSubcritical i₀ → Tendsto (orbitNorm i₀) atTop (nhds 0)) ∧
      (isSupercritical i₀ → SuperExponentialGrowth (orbitNorm i₀)) := by
  intro h
  have hsup := satTwo_supercritical satOne
  exact sat_not_superExponential satOne
    ((@h PosReal (satSAC satOne) satTwo (ne_of_gt hsup)).2 hsup)

/-- **Theorem 6(d) needs the unbounded regime.** In the saturating model the
supercritical orbit of two outruns no geometric sequence with every base above
one. -/
theorem outruns_every_geometric_needs_unbounded_regime :
    ¬ ∀ (I : Type) [SelfActingCone I] (i : I), isSupercritical i →
      ∀ c > (1 : ℝ), ∃ N : ℕ, ∀ n > N, orbitNorm i n > c ^ n := by
  intro h
  exact sat_not_superExponential satOne
    (@h PosReal (satSAC satOne) satTwo (satTwo_supercritical satOne))

/-- **Proposition B.0 needs the unbounded regime.** In the saturating model the
supercritical orbit of two does not grow super-exponentially. -/
theorem superExponential_needs_unbounded_regime :
    ¬ ∀ (I : Type) [SelfActingCone I] (i : I), isSupercritical i →
      SuperExponentialGrowth (orbitNorm i) := by
  intro h
  exact sat_not_superExponential satOne
    (@h PosReal (satSAC satOne) satTwo (satTwo_supercritical satOne))

/-- **Theorem 3 needs bounded comparability.** In the scalar model the state two
is supercritical, the observer two has positive norm, and the comparability of
the observer to the orbit never falls below its initial value. -/
theorem thm3_needs_bounded_comparability :
    ¬ ∀ (I : Type) [SelfActingCone I] (iH iAGI : I), isSupercritical iAGI →
      PointedCone.norm iH > 0 → ∀ θ : ℝ, θ > 0 →
        ∃ N : ℕ, AxiomGroupIV.comp iH (orbit iAGI N) < θ := by
  intro h
  have hsup : @isSupercritical PosReal (scalarSAC IST.Consistency.refParams) satTwo := by
    show (1 : ℝ) < 2
    norm_num
  exact IST.NonVacuity.thm3_conclusion_fails_scalar IST.Consistency.refParams satTwo satTwo hsup
    (@h PosReal (scalarSAC IST.Consistency.refParams) satTwo satTwo hsup
      (by show (2 : ℝ) > 0; norm_num))

end IST.Necessity
