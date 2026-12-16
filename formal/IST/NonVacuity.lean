/-
  IST/NonVacuity.lean
  Every hypothesis set of a principal theorem is satisfied in a model.

  A kernel-checked theorem guarantees that its conclusion follows from its
  hypotheses. It says nothing about whether those hypotheses can hold together.
  A theorem whose hypotheses no model satisfies is true and empty. This file
  closes that gap for the principal results by exhibiting, in a model that
  declares no axiom, states that satisfy each hypothesis set, and then applying
  the theorem itself in that model.

  It also records, as proofs, a finding of this check: in the isotropic model
  and in the scalar model at every parameter set, the bounded-reverse
  hypothesis of Theorem 3 and Proposition 6.1 fails for every supercritical
  agent, so neither model could witness either result.

  Coverage, with the witnessing model:
  - Theorem 3 and Proposition 6.1: the generative model (`genSAC`).
  - Theorem 4 and Proposition D.1: the generative model (`genDimGen`).
  - Equation (11) at positive drive, and Theorems 1(a) and 2 at the cone level:
    the scalar model with a drive (`scalarDriven`), at exponent one half.
  - `IsotropicVia`, the hypothesis of every bridged result: all three
    axiom-free models.
-/
import IST.ConcreteModels.GenerativeModel
import IST.Consistency
import IST.NonTriviality
import IST.AlignmentWindow
import IST.Invisibility
import IST.DimensionalImpossibility
import IST.IntelligenceExplosion

set_option relaxedAutoImplicit false

namespace IST.NonVacuity

open IST.ConcreteModels Filter

/-! ## Isotropy, the hypothesis of every bridged result -/

/-- The scalar model satisfies the isotropy hypothesis of the scalar reduction:
its spectral radius is `x ^ alpha` of the norm. -/
theorem isotropicVia_scalar (p : ScalarParams) :
    @IsotropicVia (fun x => x ^ p.α) PosReal (scalarSAC p) := by
  intro x
  rfl

/-- The isotropic model satisfies the isotropy hypothesis with the identity. -/
theorem isotropicVia_iso : IsotropicVia (fun x => x) IsotropicMultiDimState := by
  intro f
  rfl

/-- The generative model satisfies the isotropy hypothesis with the identity. -/
theorem isotropicVia_gen : IsotropicVia (fun x => x) GenState := by
  intro f
  rfl

/-! ## Theorems 3 and 4, and Propositions 6.1 and D.1 -/

/-- One active dimension of value one: norm one. -/
private lemma gen_unit_norm :
    PointedCone.norm (⟨1, 1, one_pos, le_refl 1⟩ : GenState) = 1 := by
  show genNorm ⟨1, 1, one_pos, le_refl 1⟩ = 1
  unfold genNorm
  simp

/-- Two active dimensions of value one: norm the square root of two, above the
critical threshold one. -/
private lemma gen_two_supercritical :
    isSupercritical (⟨1, 2, one_pos, by norm_num⟩ : GenState) := by
  show genNorm ⟨1, 2, one_pos, by norm_num⟩ > 1
  unfold genNorm
  simp only [one_mul, Nat.cast_ofNat]
  have h := Real.sqrt_lt_sqrt (by norm_num : (0 : ℝ) ≤ 1) (by norm_num : (1 : ℝ) < 2)
  rwa [Real.sqrt_one] at h

/-- In the generative model the comparability of any state to the unit observer
is one, so the reverse comparability along every orbit is bounded. -/
private lemma gen_comp_to_unit (j : GenState) :
    AxiomGroupIV.comp j (⟨1, 1, one_pos, le_refl 1⟩ : GenState) = 1 := by
  show genComp j ⟨1, 1, one_pos, le_refl 1⟩ = 1
  unfold genComp
  rw [show genNorm ⟨1, 1, one_pos, le_refl 1⟩ = 1 from gen_unit_norm]
  norm_num

/-- **The hypotheses of Theorem 3 are jointly satisfiable**, by a supercritical
agent and an observer of positive norm whose reverse comparability is
bounded. -/
theorem thm3_hypotheses_satisfiable :
    ∃ iH iAGI : GenState, isSupercritical iAGI ∧ PointedCone.norm iH > 0 ∧
      ∃ M : ℝ, M > 0 ∧ ∀ n, AxiomGroupIV.comp (orbit iAGI n) iH ≤ M := by
  refine ⟨⟨1, 1, one_pos, le_refl 1⟩, ⟨1, 2, one_pos, by norm_num⟩,
    gen_two_supercritical, ?_, 1, one_pos, ?_⟩
  · rw [gen_unit_norm]
    exact one_pos
  · intro n
    rw [gen_comp_to_unit]

/-- **Theorem 3 applied in the generative model.** For every threshold the
comparability of the observer to the agent's orbit falls beneath it. -/
theorem thm3_nonvacuous (θ : ℝ) (hθ : θ > 0) :
    ∃ iH iAGI : GenState, ∃ N : ℕ, AxiomGroupIV.comp iH (orbit iAGI N) < θ := by
  obtain ⟨iH, iAGI, hs, hH, hb⟩ := thm3_hypotheses_satisfiable
  exact ⟨iH, iAGI, thm3_finite_alignment_window iH iAGI hs hH θ hθ hb⟩

/-- **Proposition 6.1 applied in the generative model,** to the orbit of a
supercritical agent: its norm diverges, and the observer's comparability to it
tends to zero. -/
theorem prop_6_1_nonvacuous :
    ∃ iH iAGI : GenState, Tendsto (fun n => AxiomGroupIV.comp iH (orbit iAGI n))
      atTop (nhds 0) := by
  obtain ⟨iH, iAGI, hs, hH, hb⟩ := thm3_hypotheses_satisfiable
  refine ⟨iH, iAGI, prop_6_1 iH (orbit iAGI) hH (fun n => ?_)
    (IST.Explosion.orbitNorm_tendsto_atTop iAGI hs) hb⟩
  exact (SelfActingCone.toAxiomGroupI.toPointedCone.norm_nonneg _).lt_of_ne'
    (by
      intro h0
      have := AxiomGroupIV.comp_pos_diag (orbit iAGI n)
      have hpos : (0 : ℝ) < PointedCone.norm (orbit iAGI n) := by
        show 0 < genNorm (orbit iAGI n)
        exact mul_pos (orbit iAGI n).val_pos
          (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by have := (orbit iAGI n).dim_pos; omega)))
      exact absurd h0 (ne_of_gt hpos))

/-- **The hypotheses of Theorem 4 are jointly satisfiable**, by a supercritical
agent with two active dimensions in a model with dimension generation. -/
theorem thm4_hypotheses_satisfiable :
    ∃ iAGI : GenState, isSupercritical iAGI ∧
      HasDimensionGeneration.activeDimCount iAGI ≥ 2 :=
  ⟨⟨1, 2, one_pos, by norm_num⟩, gen_two_supercritical, le_refl 2⟩

/-- **Theorem 4 applied in the generative model.** Against any observer, the
agent's dimensional gap exceeds every bound. -/
theorem thm4_nonvacuous (iH : GenState) (M : ℕ) :
    ∃ iAGI : GenState, ∃ N : ℕ,
      HasDimensionGeneration.activeDimCount (orbit iAGI N) -
        HasDimensionGeneration.activeDimCount iH > M := by
  obtain ⟨iAGI, hs, hd⟩ := thm4_hypotheses_satisfiable
  exact ⟨iAGI, thm4_dimensional_impossibility iAGI iH hs hd M⟩

/-- **Proposition D.1 applied in the generative model.** -/
theorem prop_D1_nonvacuous (iH : GenState) :
    ∃ iAGI : GenState, Tendsto (unconstrainedDoF iAGI iH) atTop atTop := by
  obtain ⟨iAGI, hs, hd⟩ := thm4_hypotheses_satisfiable
  exact ⟨iAGI, prop_D1 iAGI iH hs hd⟩

/-- **Destructive finding: the isotropic model cannot witness Theorem 3.** Its
comparability of `f` to `g` is the norm of `f`, so along a supercritical orbit
the reverse comparability is the orbit norm, which diverges. No bound exists,
for any observer and any supercritical agent. -/
theorem thm3_hypothesis_fails_isotropic (iH iAGI : IsotropicMultiDimState)
    (h_sup : isSupercritical iAGI) :
    ¬ ∃ M : ℝ, M > 0 ∧ ∀ n, AxiomGroupIV.comp (orbit iAGI n) iH ≤ M := by
  rintro ⟨M, _, hM⟩
  have ht := IST.Explosion.orbitNorm_tendsto_atTop iAGI h_sup
  obtain ⟨n, hn⟩ := (ht.eventually_gt_atTop M).exists
  have hle : orbitNorm iAGI n ≤ M := hM n
  exact absurd hle (not_le.mpr hn)

/-- **Theorem 3's hypothesis fails in the scalar model.** At every admissible
parameter set, the comparability of a supercritical agent's orbit to any fixed
observer grows without bound, because the comparability functional is a
positive power of the first argument's norm and that norm diverges. The scalar
model is therefore no witness for Theorem 3 or Proposition 6.1 either. -/
theorem thm3_hypothesis_fails_scalar (p : ScalarParams) (iH iAGI : PosReal)
    (h_sup : @isSupercritical PosReal (scalarSAC p) iAGI) :
    ¬ ∃ M : ℝ, M > 0 ∧ ∀ n : ℕ,
      @AxiomGroupIV.comp PosReal (scalarSAC p).toAxiomGroupI
        (scalarSAC p).toAxiomGroupII (scalarSAC p).toAxiomGroupIV
        (@orbit PosReal (scalarSAC p).toAxiomGroupI (scalarSAC p).toAxiomGroupII iAGI n)
        iH ≤ M := by
  letI : SelfActingCone PosReal := scalarSAC p
  rintro ⟨M, _, hM⟩
  have hexp : 0 < (1 + p.β) / 2 := by linarith [p.hβ_pos]
  have hc : 0 < iH.1 ^ ((1 - p.β) / 2) := Real.rpow_pos_of_pos iH.2 _
  have ht := IST.Explosion.orbitNorm_tendsto_atTop iAGI h_sup
  have hpow : Tendsto (fun n => orbitNorm iAGI n ^ ((1 + p.β) / 2)) atTop atTop :=
    (tendsto_rpow_atTop hexp).comp ht
  have hprod : Tendsto
      (fun n => orbitNorm iAGI n ^ ((1 + p.β) / 2) * iH.1 ^ ((1 - p.β) / 2))
      atTop atTop := hpow.atTop_mul_const hc
  obtain ⟨n, hn⟩ := (hprod.eventually_gt_atTop M).exists
  exact absurd (hM n) (not_le.mpr hn)

/-- **In the scalar model the alignment window does not close.** The
comparability from any fixed observer to a supercritical orbit grows without
bound, because the comparability functional of Section 9.1 is a positive power
of the second argument's norm as well. The set of times in Equation (35) is
therefore unbounded and the alignment window is infinite in this model. The
finite windows of Section 10.3 are computed in the comparability structure of
Proposition B.2, which holds the reverse comparability at a constant, and so
assume the hypothesis of Theorem 3 rather than take it from this model. -/
theorem scalar_forward_comparability_unbounded (p : ScalarParams) (iH iAGI : PosReal)
    (h_sup : @isSupercritical PosReal (scalarSAC p) iAGI) :
    Tendsto (fun n : ℕ =>
      @AxiomGroupIV.comp PosReal (scalarSAC p).toAxiomGroupI
        (scalarSAC p).toAxiomGroupII (scalarSAC p).toAxiomGroupIV iH
        (@orbit PosReal (scalarSAC p).toAxiomGroupI (scalarSAC p).toAxiomGroupII iAGI n))
      atTop atTop := by
  letI : SelfActingCone PosReal := scalarSAC p
  have hexp : 0 < (1 - p.β) / 2 := by linarith [p.hβ_lt]
  have hc : 0 < iH.1 ^ ((1 + p.β) / 2) := Real.rpow_pos_of_pos iH.2 _
  have ht := IST.Explosion.orbitNorm_tendsto_atTop iAGI h_sup
  have hpow : Tendsto (fun n => orbitNorm iAGI n ^ ((1 - p.β) / 2)) atTop atTop :=
    (tendsto_rpow_atTop hexp).comp ht
  exact hpow.const_mul_atTop hc

/-! ## The drive at the cone level -/

/-- The power-law spectral radius at exponent one half takes the value one
quarter at one sixteenth. -/
private lemma rpow_half_one_sixteenth : ((1 : ℝ) / 16) ^ ((1 : ℝ) / 2) = 1 / 4 := by
  rw [← Real.sqrt_eq_rpow, show (1 : ℝ) / 16 = (1 / 4) ^ 2 by norm_num,
    Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 4)]

/-- **A sustained level at positive drive, in the cone.** In the scalar model at
exponent one half with the drive three sixty-fourths, which lies strictly
between zero and the critical drive four twenty-sevenths, the driven orbit of
the state one sixteenth keeps norm one sixteenth at every step. The state is
subcritical. This is the equilibrium of Theorem 1(a), realised in the cone
rather than in the scalar recursion, through Equation (11) at positive drive. -/
theorem cone_sustained_level (n : ℕ) :
    @PointedCone.norm PosReal
      (scalarDriven IST.Consistency.refParams).toSelfActingCone.toAxiomGroupI.toPointedCone
      (@coneDrivenOrbit PosReal (scalarDriven IST.Consistency.refParams)
        (fun _ => (3 : ℝ) / 64) ⟨1 / 16, by norm_num⟩ n) = 1 / 16 := by
  rw [@coneDrivenOrbit_norm_eq_drivenOrbit PosReal (scalarDriven IST.Consistency.refParams)
    (fun x => x ^ IST.Consistency.refParams.α) (isotropicVia_scalar IST.Consistency.refParams)
    ((3 : ℝ) / 64) (by norm_num) ⟨1 / 16, by norm_num⟩ n]
  show Driven.drivenOrbit (fun x => x ^ ((1 : ℝ) / 2)) (3 / 64) (1 / 16) n = 1 / 16
  induction n with
  | zero => rfl
  | succ k ih =>
      show Driven.drivenMap (fun x => x ^ ((1 : ℝ) / 2)) (3 / 64)
        (Driven.drivenOrbit (fun x => x ^ ((1 : ℝ) / 2)) (3 / 64) (1 / 16) k) = 1 / 16
      rw [ih]
      unfold Driven.drivenMap
      show ((1 : ℝ) / 16) ^ ((1 : ℝ) / 2) * (1 / 16) + 3 / 64 = 1 / 16
      rw [rpow_half_one_sixteenth]
      norm_num

/-- The drive of `cone_sustained_level` is admissible: positive and below the
critical drive at exponent one half. -/
theorem cone_sustained_level_drive_admissible :
    0 < (3 : ℝ) / 64 ∧ (3 : ℝ) / 64 < IST.NonTrivial.epsCritHalf :=
  IST.NonTrivial.drive_admissible

/-- **Theorem 3's bounded-reverse hypothesis cannot be dropped.** In the scalar
model, where it fails (`thm3_hypothesis_fails_scalar`), the conclusion fails as
well: the comparability of the reference state to the orbit never falls below
its initial value, so no window closes at that threshold. With
`thm3_hypothesis_fails_scalar` this shows the hypothesis is necessary, not
merely sufficient. -/
theorem thm3_conclusion_fails_scalar (p : ScalarParams) (iH iAGI : PosReal)
    (h_sup : @isSupercritical PosReal (scalarSAC p) iAGI) :
    ¬ ∀ θ : ℝ, θ > 0 → ∃ N : ℕ,
      @AxiomGroupIV.comp PosReal (scalarSAC p).toAxiomGroupI
        (scalarSAC p).toAxiomGroupII (scalarSAC p).toAxiomGroupIV iH
        (@orbit PosReal (scalarSAC p).toAxiomGroupI (scalarSAC p).toAxiomGroupII iAGI N) < θ := by
  letI : SelfActingCone PosReal := scalarSAC p
  intro h
  have hθ : (0 : ℝ) < iH.1 ^ ((1 + p.β) / 2) * iAGI.1 ^ ((1 - p.β) / 2) :=
    mul_pos (Real.rpow_pos_of_pos iH.2 _) (Real.rpow_pos_of_pos iAGI.2 _)
  obtain ⟨N, hN⟩ := h _ hθ
  have hmono : Monotone (orbitNorm iAGI) :=
    monotone_nat_of_le_succ fun n => le_of_lt (Cascade.orbit_strictly_increasing iAGI h_sup n)
  have h0N : iAGI.1 ≤ (orbit iAGI N).1 := hmono (Nat.zero_le N)
  have hb : 0 ≤ (1 - p.β) / 2 := by linarith [p.hβ_lt]
  have key : iAGI.1 ^ ((1 - p.β) / 2) ≤ (orbit iAGI N).1 ^ ((1 - p.β) / 2) :=
    Real.rpow_le_rpow (le_of_lt iAGI.2) h0N hb
  have hle : iH.1 ^ ((1 + p.β) / 2) * iAGI.1 ^ ((1 - p.β) / 2) ≤
      iH.1 ^ ((1 + p.β) / 2) * (orbit iAGI N).1 ^ ((1 - p.β) / 2) :=
    mul_le_mul_of_nonneg_left key (le_of_lt (Real.rpow_pos_of_pos iH.2 _))
  exact absurd hN (not_lt.mpr hle)

end IST.NonVacuity
