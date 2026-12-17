/-
  SignatureReport.lean
  Pin the elaborated signature of the results the paper leans on.

  The axiom report says what a proof term assumes beyond the logic. It says
  nothing about what a statement assumes, because instance-implicit arguments
  do not appear in a proof term's axiom list. A theorem of the form
  `[SelfActingCone I] -> conclusion` is axiom-clean however strong that bundled
  hypothesis is, and the axioms of this paper are exactly those bundled
  hypotheses. A reader who takes the axiom column of Appendix H as a statement
  of what a result assumes is reading it for something it does not report.

  This file closes that gap. Each entry is a guarded `#check`, so a hypothesis
  quietly added to a statement, an instance binder changed, or a conclusion
  weakened, fails the build the way an axiom drift already does. A silent
  strengthening of exactly this kind produced the structure-field projections
  found earlier in this development.

  Run with `lake env lean SignatureReport.lean`. After an intended change,
  delete the guard comment, rerun, and paste the reported signature back.
-/
import IST

/-- info: IST.Driven.drivenMap : (ℝ → ℝ) → ℝ → ℝ → ℝ -/
#guard_msgs in
#check @IST.Driven.drivenMap

/-- info: IST.Driven.drivenOrbit : (ℝ → ℝ) → ℝ → ℝ → ℕ → ℝ -/
#guard_msgs in
#check @IST.Driven.drivenOrbit

/-- info: IST.Driven.psi : (ℝ → ℝ) → ℝ → ℝ -/
#guard_msgs in
#check @IST.Driven.psi

/-- info: IST.IsotropicVia : (ℝ → ℝ) → (I : Type u_1) → [IST.SelfActingCone I] → Prop -/
#guard_msgs in
#check @IST.IsotropicVia

/--
info: @IST.orbitNorm_eq_drivenOrbit : ∀ {I : Type u_1} [inst : IST.SelfActingCone I] {rhoHat : ℝ → ℝ},
  IST.IsotropicVia rhoHat I →
    ∀ (i : I) (n : ℕ), IST.orbitNorm i n = IST.Driven.drivenOrbit rhoHat 0 (IST.orbitNorm i 0) n
-/
#guard_msgs in
#check @IST.orbitNorm_eq_drivenOrbit

/--
info: @IST.orbitNorm_succ_eq_drivenMap : ∀ {I : Type u_1} [inst : IST.SelfActingCone I] {rhoHat : ℝ → ℝ},
  IST.IsotropicVia rhoHat I →
    ∀ (i : I) (n : ℕ), IST.orbitNorm i (n + 1) = IST.Driven.drivenMap rhoHat 0 (IST.orbitNorm i n)
-/
#guard_msgs in
#check @IST.orbitNorm_succ_eq_drivenMap

/-- info: IST.Consistency.axioms_consistent : Nonempty (IST.SelfActingCone IST.ConcreteModels.PosReal) -/
#guard_msgs in
#check @IST.Consistency.axioms_consistent

/--
info: @IST.Driven.sustained_lt_maximiser : ∀ {rho : ℝ → ℝ} {ic : ℝ},
  IST.Driven.SubcriticalOn rho ic →
    ∀ {eps x : ℝ},
      IST.Driven.IsStablySustained rho ic eps x →
        ∃ y, x < y ∧ y ≤ ic ∧ ∀ z ∈ Set.Icc x ic, IST.Driven.psi rho z ≤ IST.Driven.psi rho y
-/
#guard_msgs in
#check @IST.Driven.sustained_lt_maximiser

/--
info: @IST.Driven.crosses_in_finitely_many_steps : ∀ {rho : ℝ → ℝ} {ic : ℝ},
  IST.Driven.SubcriticalOn rho ic →
    ∀ {eps gap x₀ : ℝ},
      0 < gap →
        0 < x₀ →
          (∀ (x : ℝ), 0 < x → x < ic → IST.Driven.psi rho x + gap ≤ eps) →
            IST.Driven.RhoPos rho → 0 ≤ eps → ∃ n, ic ≤ IST.Driven.drivenOrbit rho eps x₀ n
-/
#guard_msgs in
#check @IST.Driven.crosses_in_finitely_many_steps

/--
info: @IST.thm3_finite_alignment_window : ∀ {I : Type u_1} [inst : IST.SelfActingCone I] (iH iAGI : I),
  IST.isSupercritical iAGI →
    IST.PointedCone.norm iH > 0 →
      ∀ θ > 0,
        (∃ M > 0, ∀ (n : ℕ), IST.AxiomGroupIV.comp (IST.orbit iAGI n) iH ≤ M) →
          ∃ N, IST.AxiomGroupIV.comp iH (IST.orbit iAGI N) < θ
-/
#guard_msgs in
#check @IST.thm3_finite_alignment_window

/--
info: @IST.thm4_dimensional_impossibility : ∀ {I : Type u_1} [inst : IST.SelfActingCone I]
  [inst_1 : IST.HasDimensionGeneration I] (iAGI iH : I),
  IST.isSupercritical iAGI →
    IST.HasDimensionGeneration.activeDimCount iAGI ≥ 2 →
      ∀ (M : ℕ),
        ∃ N,
          IST.HasDimensionGeneration.activeDimCount (IST.orbit iAGI N) - IST.HasDimensionGeneration.activeDimCount iH >
            M
-/
#guard_msgs in
#check @IST.thm4_dimensional_impossibility

/--
info: @IST.dimension_ratio_tendsto_zero : ∀ {I : Type u_1} [inst : IST.SelfActingCone I]
  [inst_1 : IST.HasDimensionGeneration I] (iAGI iH : I),
  IST.isSupercritical iAGI →
    IST.HasDimensionGeneration.activeDimCount iAGI ≥ 2 →
      Filter.Tendsto
        (fun n =>
          ↑(IST.HasDimensionGeneration.activeDimCount iH) /
            ↑(IST.HasDimensionGeneration.activeDimCount (IST.orbit iAGI n)))
        Filter.atTop (nhds 0)
-/
#guard_msgs in
#check @IST.dimension_ratio_tendsto_zero

/--
info: @IST.Explosion.orbitNorm_tendsto_atTop : ∀ {I : Type u_1} [inst : IST.SelfActingCone I] (i : I),
  IST.isSupercritical i → Filter.Tendsto (IST.orbitNorm i) Filter.atTop Filter.atTop
-/
#guard_msgs in
#check @IST.Explosion.orbitNorm_tendsto_atTop

/--
info: @IST.Detect.eventually_representable : ∀ {F : Type u_1} (R : ℕ → Set F) (d : ℕ → ℕ),
  Monotone R →
    Filter.Tendsto d Filter.atTop Filter.atTop → ∀ {e : F} {k : ℕ}, e ∈ R k → ∀ᶠ (n : ℕ) in Filter.atTop, e ∈ R (d n)
-/
#guard_msgs in
#check @IST.Detect.eventually_representable

/--
info: @IST.CMO.prop_8_1 : ∀ {I : Type u_1} [inst : IST.SelfActingCone I] (cmo : IST.CMO.CMODecomposition I) (i : I),
  cmo.normM i ≤ cmo.normC i * cmo.pi_self_norm
-/
#guard_msgs in
#check @IST.CMO.prop_8_1

/- Pinned after the drive was formalised on the cone and the multi-dimensional
   axioms were withdrawn. The bridge at positive drive is pinned so that a
   specialisation back to drive zero fails the build; the refutations and the
   non-vacuity witnesses are pinned so that a weakened statement fails it too. -/

/--
info: @IST.coneDrivenOrbit_norm_succ : ∀ {I : Type u_1} [inst : IST.DrivenCone I] {rhoHat : ℝ → ℝ},
  IST.IsotropicVia rhoHat I →
    ∀ (eps : ℕ → ℝ),
      (∀ (n : ℕ), 0 ≤ eps n) →
        ∀ (i : I) (n : ℕ),
          IST.PointedCone.norm (IST.coneDrivenOrbit eps i (n + 1)) =
            rhoHat (IST.PointedCone.norm (IST.coneDrivenOrbit eps i n)) *
                IST.PointedCone.norm (IST.coneDrivenOrbit eps i n) +
              eps n
-/
#guard_msgs in
#check @IST.coneDrivenOrbit_norm_succ

/--
info: @IST.coneDrivenOrbit_norm_eq_drivenOrbit : ∀ {I : Type u_1} [inst : IST.DrivenCone I] {rhoHat : ℝ → ℝ},
  IST.IsotropicVia rhoHat I →
    ∀ {eps : ℝ},
      0 ≤ eps →
        ∀ (i : I) (n : ℕ),
          IST.PointedCone.norm (IST.coneDrivenOrbit (fun x => eps) i n) =
            IST.Driven.drivenOrbit rhoHat eps (IST.PointedCone.norm i) n
-/
#guard_msgs in
#check @IST.coneDrivenOrbit_norm_eq_drivenOrbit

/--
info: IST.ConcreteModels.multiDim_dim_strict_increase_false : ¬∀ (f : IST.ConcreteModels.MultiDimState),
    f.support.card ≥ 2 → (IST.ConcreteModels.multiDimSelfApp f).support.card > f.support.card
-/
#guard_msgs in
#check @IST.ConcreteModels.multiDim_dim_strict_increase_false

/--
info: IST.ConcreteModels.multiDim_qdist_eq_zero_iff_false : ¬∀ (f g : IST.ConcreteModels.MultiDimState),
    IST.ConcreteModels.multiDimQDist f g = 0 → f = g
-/
#guard_msgs in
#check @IST.ConcreteModels.multiDim_qdist_eq_zero_iff_false

/--
info: IST.NonVacuity.thm3_hypotheses_satisfiable : ∃ iH iAGI,
  IST.isSupercritical iAGI ∧
    IST.PointedCone.norm iH > 0 ∧ ∃ M > 0, ∀ (n : ℕ), IST.AxiomGroupIV.comp (IST.orbit iAGI n) iH ≤ M
-/
#guard_msgs in
#check @IST.NonVacuity.thm3_hypotheses_satisfiable

/--
info: IST.NonVacuity.thm3_hypothesis_fails_isotropic : ∀ (iH iAGI : IST.ConcreteModels.IsotropicMultiDimState),
  IST.isSupercritical iAGI → ¬∃ M > 0, ∀ (n : ℕ), IST.AxiomGroupIV.comp (IST.orbit iAGI n) iH ≤ M
-/
#guard_msgs in
#check @IST.NonVacuity.thm3_hypothesis_fails_isotropic

/--
info: IST.NonVacuity.thm3_hypothesis_fails_scalar : ∀ (p : IST.ConcreteModels.ScalarParams)
  (iH iAGI : IST.ConcreteModels.PosReal),
  IST.isSupercritical iAGI → ¬∃ M > 0, ∀ (n : ℕ), IST.AxiomGroupIV.comp (IST.orbit iAGI n) iH ≤ M
-/
#guard_msgs in
#check @IST.NonVacuity.thm3_hypothesis_fails_scalar

/--
info: IST.NonVacuity.thm4_hypotheses_satisfiable : ∃ iAGI,
  IST.isSupercritical iAGI ∧ IST.HasDimensionGeneration.activeDimCount iAGI ≥ 2
-/
#guard_msgs in
#check @IST.NonVacuity.thm4_hypotheses_satisfiable

/--
info: IST.NonVacuity.cone_sustained_level : ∀ (n : ℕ),
  IST.PointedCone.norm (IST.coneDrivenOrbit (fun x => 3 / 64) ⟨1 / 16, ⋯⟩ n) = 1 / 16
-/
#guard_msgs in
#check @IST.NonVacuity.cone_sustained_level

/--
info: IST.ConcreteModels.section93_violates_axiom_III2 : ∀ (α : ℝ),
  0 < α →
    α < 1 →
      ∀ (ρ : IST.ConcreteModels.Sector93State → ℝ),
        (∀ (s : IST.ConcreteModels.Sector93State),
            IST.ConcreteModels.sector93Norm (IST.ConcreteModels.sector93SelfApp α s) =
              ρ s * IST.ConcreteModels.sector93Norm s) →
          ¬∀ (s₁ s₂ : IST.ConcreteModels.Sector93State),
              IST.ConcreteModels.sector93Norm s₁ > IST.ConcreteModels.sector93Norm s₂ →
                Real.log (ρ s₁) > Real.log (ρ s₂)
-/
#guard_msgs in
#check @IST.ConcreteModels.section93_violates_axiom_III2

/--
info: IST.ConcreteModels.sector93Amp_eq : ∀ (α : ℝ) (s : IST.ConcreteModels.Sector93State),
  IST.ConcreteModels.sector93Amp α s = s.a ^ α * √((↑s.d + 1) / 2)
-/
#guard_msgs in
#check @IST.ConcreteModels.sector93Amp_eq

/--
info: IST.NonVacuity.scalar_forward_comparability_unbounded : ∀ (p : IST.ConcreteModels.ScalarParams)
  (iH iAGI : IST.ConcreteModels.PosReal),
  IST.isSupercritical iAGI →
    Filter.Tendsto (fun n => IST.AxiomGroupIV.comp iH (IST.orbit iAGI n)) Filter.atTop Filter.atTop
-/
#guard_msgs in
#check @IST.NonVacuity.scalar_forward_comparability_unbounded

/-! ## Pinned in v4.75: Table H.1 results whose statements were not pinned

`tools/checkdecls.py` now requires every declaration Table H.1 cites to have both
pins; these were found missing when that check was added. -/

/-- info: IST.CMO.CMODecomposition : (I : Type u_1) → [IST.SelfActingCone I] → Type u_1 -/
#guard_msgs in
#check @IST.CMO.CMODecomposition

/--
info: @IST.CMO.cmo_developmental_thresholds_field : ∀ {I : Type u_1} [inst : IST.SelfActingCone I]
  (cmo : IST.CMO.CMODecomposition I),
  ∃ cM > 0, (∀ (i : I), cmo.normC i < cM → cmo.normM i = 0) ∧ ∃ mO > 0, ∀ (i : I), cmo.normM i < mO → cmo.normO i = 0
-/
#guard_msgs in
#check @IST.CMO.cmo_developmental_thresholds_field

/--
info: @IST.CMO.cmo_zero_compression_zero_model : ∀ {I : Type u_1} [inst : IST.SelfActingCone I]
  (cmo : IST.CMO.CMODecomposition I) (i : I), cmo.normC i = 0 → 0 ≤ cmo.normM i → cmo.normM i = 0
-/
#guard_msgs in
#check @IST.CMO.cmo_zero_compression_zero_model

/--
info: @IST.CMO.prop_8_4 : ∀ {I : Type u_1} [inst : IST.SelfActingCone I] (cmo : IST.CMO.CMODecomposition I)
  (hasPermissions : I → Prop),
  (∀ (i : I), ¬hasPermissions i → cmo.normO i = 0) → ∀ (i : I), ¬hasPermissions i → cmo.normO i = 0
-/
#guard_msgs in
#check @IST.CMO.prop_8_4

/-- info: IST.ConcreteModels.isoMultiDimSAC : IST.SelfActingCone IST.ConcreteModels.IsotropicMultiDimState -/
#guard_msgs in
#check @IST.ConcreteModels.isoMultiDimSAC

/--
info: IST.ConcreteModels.isotropic_growth_rate : ∀ (α : ℝ) (s : IST.ConcreteModels.Sector93State),
  Real.log (IST.ConcreteModels.sector93Amp α s) = α * Real.log s.a + 1 / 2 * Real.log ((↑s.d + 1) / 2)
-/
#guard_msgs in
#check @IST.ConcreteModels.isotropic_growth_rate

/-- info: IST.ConcreteModels.scalarSAC : IST.ConcreteModels.ScalarParams → IST.SelfActingCone IST.ConcreteModels.PosReal -/
#guard_msgs in
#check @IST.ConcreteModels.scalarSAC

/--
info: IST.ConcreteModels.section93_critical_value : IST.ConcreteModels.sector93Amp (1 / 2)
    { a := 1 / 2, d := 3, a_pos := ⋯, d_ge_two := ⋯ } =
  1
-/
#guard_msgs in
#check @IST.ConcreteModels.section93_critical_value

/--
info: IST.ConcreteModels.section93_dimension_counts : IST.ConcreteModels.dimRecurrence 3 1 = 6 ∧
  IST.ConcreteModels.dimRecurrence 3 2 = 21 ∧
    IST.ConcreteModels.dimRecurrence 3 3 = 231 ∧ IST.ConcreteModels.dimRecurrence 3 4 = 26796
-/
#guard_msgs in
#check @IST.ConcreteModels.section93_dimension_counts

/--
info: IST.ConcreteModels.sector93Amp_strictMono_fixed_dim : ∀ (α : ℝ),
  0 < α →
    ∀ (s₁ s₂ : IST.ConcreteModels.Sector93State),
      s₁.d = s₂.d →
        IST.ConcreteModels.sector93Norm s₁ > IST.ConcreteModels.sector93Norm s₂ →
          IST.ConcreteModels.sector93Amp α s₁ > IST.ConcreteModels.sector93Amp α s₂
-/
#guard_msgs in
#check @IST.ConcreteModels.sector93Amp_strictMono_fixed_dim

/--
info: IST.ConcreteModels.sector93_dim_strict_increase : ∀ (α : ℝ) (s : IST.ConcreteModels.Sector93State),
  s.d < (IST.ConcreteModels.sector93SelfApp α s).d
-/
#guard_msgs in
#check @IST.ConcreteModels.sector93_dim_strict_increase

/-- info: IST.Consistency.axioms_consistent_isotropic : Nonempty (IST.SelfActingCone IST.ConcreteModels.IsotropicMultiDimState) -/
#guard_msgs in
#check @IST.Consistency.axioms_consistent_isotropic

/--
info: @IST.Detect.containment_needs_monotonicity : ∀ {F : Type u_1} (R : ℕ → Set F) (d : ℕ → ℕ) {e : F} {k : ℕ},
  (∀ (m : ℕ), k ≤ m → R k ⊆ R m) → Filter.Tendsto d Filter.atTop Filter.atTop → e ∈ R k → ∃ N, ∀ n ≥ N, e ∈ R (d n)
-/
#guard_msgs in
#check @IST.Detect.containment_needs_monotonicity

/--
info: IST.Detect.eventually_exceeds_thresholds : ∀ (c : ℕ → ℝ) (cD cM : ℝ),
  Filter.Tendsto c Filter.atTop Filter.atTop → ∀ᶠ (n : ℕ) in Filter.atTop, max cD cM < c n
-/
#guard_msgs in
#check @IST.Detect.eventually_exceeds_thresholds

/--
info: @IST.Detect.exists_stage_representable : ∀ {F : Type u_1} (R : ℕ → Set F) (d : ℕ → ℕ),
  Monotone R → Filter.Tendsto d Filter.atTop Filter.atTop → ∀ {e : F} {k : ℕ}, e ∈ R k → ∃ N, ∀ n ≥ N, e ∈ R (d n)
-/
#guard_msgs in
#check @IST.Detect.exists_stage_representable

/--
info: IST.Detect.safety_window_closes : ∀ (c : ℕ → ℝ) (cD cM : ℝ),
  Filter.Tendsto c Filter.atTop Filter.atTop → ∃ N, ∀ n ≥ N, max cD cM < c n
-/
#guard_msgs in
#check @IST.Detect.safety_window_closes

/--
info: IST.Divergence.alignment_window_finite : ∀ (C₀ iH beta θ ic eps0 alpha : ℝ),
  0 < C₀ →
    0 < iH →
      0 < beta →
        0 < θ →
          0 < alpha →
            1 < ic * (1 + eps0) →
              0 < beta * Real.log iH - Real.log θ + Real.log C₀ →
                ∃ N, ∀ (n : ℕ), N ≤ n → IST.Divergence.comparability C₀ iH beta ic eps0 alpha n < θ
-/
#guard_msgs in
#check @IST.Divergence.alignment_window_finite

/--
info: IST.Divergence.comparability_lt_of_gt_windowBound : ∀ (C₀ iH beta θ ic eps0 alpha : ℝ),
  0 < C₀ →
    0 < iH →
      0 < beta →
        0 < θ →
          0 < alpha →
            1 < ic * (1 + eps0) →
              0 < beta * Real.log iH - Real.log θ + Real.log C₀ →
                ∀ (n : ℕ),
                  IST.Divergence.windowBound C₀ iH beta θ ic eps0 alpha < ↑n →
                    IST.Divergence.comparability C₀ iH beta ic eps0 alpha n < θ
-/
#guard_msgs in
#check @IST.Divergence.comparability_lt_of_gt_windowBound

/--
info: @IST.Divergence.prop_B0 : ∀ {I : Type u_1} [inst : IST.SelfActingCone I] [IST.UnboundedRegime I] (i : I),
  IST.isSupercritical i → IST.SuperExponentialGrowth (IST.orbitNorm i)
-/
#guard_msgs in
#check @IST.Divergence.prop_B0

/--
info: @IST.Driven.at_most_two_fixed_points : ∀ {rho : ℝ → ℝ} {ic m : ℝ},
  IST.Driven.UnimodalOn rho ic m →
    ∀ {eps y z : ℝ},
      0 < y →
        y < ic →
          0 < z →
            z < ic → IST.Driven.psi rho y = eps → IST.Driven.psi rho z = eps → y ≠ z → y < m ∧ m < z ∨ z < m ∧ m < y
-/
#guard_msgs in
#check @IST.Driven.at_most_two_fixed_points

/--
info: IST.Driven.bounded_orbit_tendsto_fixed_point : ∀ (rho : ℝ → ℝ) (eps : ℝ) (x : ℕ → ℝ) (B : ℝ),
  (∀ (n : ℕ), x (n + 1) = IST.Driven.drivenMap rho eps (x n)) →
    Monotone x →
      (∀ (n : ℕ), x n ≤ B) →
        Continuous (IST.Driven.drivenMap rho eps) →
          ∃ L, Filter.Tendsto x Filter.atTop (nhds L) ∧ IST.Driven.drivenMap rho eps L = L
-/
#guard_msgs in
#check @IST.Driven.bounded_orbit_tendsto_fixed_point

/--
info: IST.Driven.drivenMap_fixed_iff : ∀ (rho : ℝ → ℝ) (eps x : ℝ),
  IST.Driven.drivenMap rho eps x = x ↔ IST.Driven.psi rho x = eps
-/
#guard_msgs in
#check @IST.Driven.drivenMap_fixed_iff

/--
info: IST.Driven.drivenMap_lt_of_lt : ∀ (rho : ℝ → ℝ) (eps : ℝ),
  IST.Driven.RhoPos rho →
    IST.Driven.RhoMono rho →
      ∀ {x y : ℝ}, 0 < x → x < y → IST.Driven.drivenMap rho eps x < IST.Driven.drivenMap rho eps y
-/
#guard_msgs in
#check @IST.Driven.drivenMap_lt_of_lt

/--
info: @IST.Driven.exists_fixed_point_Icc : ∀ {rho : ℝ → ℝ} {ic : ℝ},
  IST.Driven.SubcriticalOn rho ic →
    ∀ {a eps : ℝ},
      a < ic → eps ≤ IST.Driven.psi rho a → 0 ≤ eps → ∃ x ∈ Set.Icc a ic, IST.Driven.drivenMap rho eps x = x
-/
#guard_msgs in
#check @IST.Driven.exists_fixed_point_Icc

/--
info: @IST.Driven.exists_gt_right : ∀ {rho : ℝ → ℝ} {ic eps x : ℝ},
  IST.Driven.IsStablySustained rho ic eps x → ∃ z, x < z ∧ z < ic ∧ IST.Driven.psi rho x < IST.Driven.psi rho z
-/
#guard_msgs in
#check @IST.Driven.exists_gt_right

/--
info: @IST.Driven.le_peak : ∀ {rho : ℝ → ℝ} {ic m : ℝ},
  IST.Driven.UnimodalOn rho ic m → ∀ {y : ℝ}, 0 < y → y < ic → IST.Driven.psi rho y ≤ IST.Driven.psi rho m
-/
#guard_msgs in
#check @IST.Driven.le_peak

/--
info: IST.Driven.limit_is_fixed : ∀ (rho : ℝ → ℝ) (eps : ℝ) (x : ℕ → ℝ) (L : ℝ),
  (∀ (n : ℕ), x (n + 1) = IST.Driven.drivenMap rho eps (x n)) →
    ContinuousAt (IST.Driven.drivenMap rho eps) L →
      Filter.Tendsto x Filter.atTop (nhds L) → IST.Driven.drivenMap rho eps L = L
-/
#guard_msgs in
#check @IST.Driven.limit_is_fixed

/--
info: IST.Driven.logSeparation_increment_tendsto_zero : ∀ (rho : ℝ → ℝ) (x y : ℕ → ℝ) (lmax : ℝ),
  (∀ (n : ℕ), x (n + 1) = rho (x n) * x n) →
    (∀ (n : ℕ), y (n + 1) = rho (y n) * y n) →
      (∀ (n : ℕ), 0 < x n) →
        (∀ (n : ℕ), 0 < y n) →
          (∀ (n : ℕ), 0 < rho (x n)) →
            (∀ (n : ℕ), 0 < rho (y n)) →
              Filter.Tendsto (fun z => Real.log (rho z)) Filter.atTop (nhds lmax) →
                Filter.Tendsto x Filter.atTop Filter.atTop →
                  Filter.Tendsto y Filter.atTop Filter.atTop →
                    Filter.Tendsto (fun n => IST.Driven.logSeparation x y (n + 1) - IST.Driven.logSeparation x y n)
                      Filter.atTop (nhds 0)
-/
#guard_msgs in
#check @IST.Driven.logSeparation_increment_tendsto_zero

/--
info: IST.Driven.log_increment_tendsto_lambda_max : ∀ (rho : ℝ → ℝ) (x : ℕ → ℝ) (lmax : ℝ),
  (∀ (n : ℕ), x (n + 1) = rho (x n) * x n) →
    (∀ (n : ℕ), 0 < x n) →
      (∀ (n : ℕ), 0 < rho (x n)) →
        Filter.Tendsto (fun y => Real.log (rho y)) Filter.atTop (nhds lmax) →
          Filter.Tendsto x Filter.atTop Filter.atTop →
            Filter.Tendsto (fun n => Real.log (x (n + 1)) - Real.log (x n)) Filter.atTop (nhds lmax)
-/
#guard_msgs in
#check @IST.Driven.log_increment_tendsto_lambda_max

/--
info: @IST.Driven.no_fixed_point_of_drive_large : ∀ {rho : ℝ → ℝ} {ic : ℝ},
  IST.Driven.SubcriticalOn rho ic →
    ∀ {eps : ℝ},
      (∀ (x : ℝ), 0 < x → x < ic → IST.Driven.psi rho x < eps) →
        ∀ (x : ℝ), 0 < x → x < ic → x < IST.Driven.drivenMap rho eps x
-/
#guard_msgs in
#check @IST.Driven.no_fixed_point_of_drive_large

/--
info: IST.Driven.no_two_cycle : ∀ (rho : ℝ → ℝ) (eps : ℝ),
  IST.Driven.RhoPos rho →
    IST.Driven.RhoMono rho →
      ∀ {x y : ℝ}, 0 < x → 0 < y → x ≠ y → ¬(IST.Driven.drivenMap rho eps x = y ∧ IST.Driven.drivenMap rho eps y = x)
-/
#guard_msgs in
#check @IST.Driven.no_two_cycle

/-- info: @IST.Driven.powerLaw_ceiling_mem_Ioo : ∀ {α : ℝ}, 0 < α → (1 + α) ^ (-(1 / α)) ∈ Set.Ioo (Real.exp (-1)) 1 -/
#guard_msgs in
#check @IST.Driven.powerLaw_ceiling_mem_Ioo

/--
info: @IST.Driven.rho_mem_Ioo_zero_one : ∀ {rho : ℝ → ℝ} {ic : ℝ},
  IST.Driven.SubcriticalOn rho ic → ∀ {x : ℝ}, 0 < x → x < ic → rho x ∈ Set.Ioo 0 1
-/
#guard_msgs in
#check @IST.Driven.rho_mem_Ioo_zero_one

/--
info: IST.Driven.separation_increment_tendsto_zero : ∀ (rho : ℝ → ℝ) (x y : ℕ → ℝ) (lmax : ℝ),
  (∀ (n : ℕ), x (n + 1) = rho (x n) * x n) →
    (∀ (n : ℕ), y (n + 1) = rho (y n) * y n) →
      (∀ (n : ℕ), 0 < x n) →
        (∀ (n : ℕ), 0 < y n) →
          (∀ (n : ℕ), 0 < rho (x n)) →
            (∀ (n : ℕ), 0 < rho (y n)) →
              Filter.Tendsto (fun z => Real.log (rho z)) Filter.atTop (nhds lmax) →
                Filter.Tendsto x Filter.atTop Filter.atTop →
                  Filter.Tendsto y Filter.atTop Filter.atTop →
                    Filter.Tendsto
                      (fun n => Real.log (x (n + 1)) - Real.log (y (n + 1)) - (Real.log (x n) - Real.log (y n)))
                      Filter.atTop (nhds 0)
-/
#guard_msgs in
#check @IST.Driven.separation_increment_tendsto_zero

/--
info: @IST.Driven.step_advance_of_gap : ∀ {rho : ℝ → ℝ} {ic : ℝ},
  IST.Driven.SubcriticalOn rho ic →
    ∀ {eps gap : ℝ},
      0 < gap →
        (∀ (x : ℝ), 0 < x → x < ic → IST.Driven.psi rho x + gap ≤ eps) →
          ∀ (x : ℝ), 0 < x → x < ic → x + gap ≤ IST.Driven.drivenMap rho eps x
-/
#guard_msgs in
#check @IST.Driven.step_advance_of_gap

/--
info: @IST.Driven.undriven_strict_decrease : ∀ {rho : ℝ → ℝ} {ic : ℝ},
  IST.Driven.SubcriticalOn rho ic → ∀ {x : ℝ}, 0 < x → x < ic → IST.Driven.drivenMap rho 0 x < x
-/
#guard_msgs in
#check @IST.Driven.undriven_strict_decrease

/--
info: @IST.Explosion.exceeds_any_multiple : ∀ {I : Type u_1} [inst : IST.SelfActingCone I] (i j : I),
  IST.isSupercritical i →
    IST.PointedCone.norm j > 0 → ∀ (M : ℝ), ∃ N, ∀ n > N, IST.orbitNorm i n > M * IST.PointedCone.norm j
-/
#guard_msgs in
#check @IST.Explosion.exceeds_any_multiple

/--
info: @IST.Explosion.outruns_every_geometric : ∀ {I : Type u_1} [inst : IST.SelfActingCone I] [IST.UnboundedRegime I] (i : I),
  IST.isSupercritical i → ∀ c > 1, ∃ N, ∀ n > N, IST.orbitNorm i n > c ^ n
-/
#guard_msgs in
#check @IST.Explosion.outruns_every_geometric

/--
info: @IST.Explosion.ratio_tendsto_atTop : ∀ {I : Type u_1} [inst : IST.SelfActingCone I] (i j : I),
  IST.isSupercritical i →
    IST.PointedCone.norm j > 0 →
      Filter.Tendsto (fun n => IST.orbitNorm i n / IST.PointedCone.norm j) Filter.atTop Filter.atTop
-/
#guard_msgs in
#check @IST.Explosion.ratio_tendsto_atTop

/--
info: @IST.Gauge.gauge_eq_zero_of_bounded_on_scaling_closed : ∀ {G : Type u_1} (gauge : G → ℝ) (act : ℝ → G → G) (ic : ℝ)
  (S : Set G),
  (∀ (a : ℝ), 0 < a → ∀ (g : G), gauge (act a g) = a * gauge g) →
    (∀ (a : ℝ), 0 < a → ∀ g ∈ S, act a g ∈ S) →
      (∀ g ∈ S, gauge g < ic) → (∀ (g : G), 0 ≤ gauge g) → ∀ g ∈ S, gauge g = 0
-/
#guard_msgs in
#check @IST.Gauge.gauge_eq_zero_of_bounded_on_scaling_closed

/--
info: @IST.Gauge.no_bound_of_pos_on_scaling_closed : ∀ {G : Type u_1} (gauge : G → ℝ) (act : ℝ → G → G) (S : Set G),
  (∀ (a : ℝ), 0 < a → ∀ (g : G), gauge (act a g) = a * gauge g) →
    (∀ (a : ℝ), 0 < a → ∀ g ∈ S, act a g ∈ S) → ∀ {g : G}, g ∈ S → 0 < gauge g → ∀ (ic : ℝ), ∃ h ∈ S, ic < gauge h
-/
#guard_msgs in
#check @IST.Gauge.no_bound_of_pos_on_scaling_closed

/--
info: IST.Independence.regime_a_inhabited : Filter.Tendsto (fun x => Real.log (IST.Independence.rhoUnbounded x)) Filter.atTop
  Filter.atTop
-/
#guard_msgs in
#check @IST.Independence.regime_a_inhabited

/--
info: IST.Independence.regime_b_inhabited : Filter.Tendsto (fun x => Real.log (IST.Independence.rhoSaturating x)) Filter.atTop
  (nhds (Real.log 2))
-/
#guard_msgs in
#check @IST.Independence.regime_b_inhabited

/--
info: IST.Independence.regimes_exclusive : ∀ (f : ℝ → ℝ) (l : ℝ),
  Filter.Tendsto f Filter.atTop Filter.atTop → Filter.Tendsto f Filter.atTop (nhds l) → False
-/
#guard_msgs in
#check @IST.Independence.regimes_exclusive

/--
info: IST.Independence.spectral_attainment_fails : ∃ u v,
  ‖u‖ = ‖v‖ ∧ ‖IST.Independence.stretch u‖ = ‖u‖ ∧ ‖v‖ < ‖IST.Independence.stretch v‖
-/
#guard_msgs in
#check @IST.Independence.spectral_attainment_fails

/-- info: IST.Independence.stretch_identity_on_first_axis : ∀ (a : ℝ), IST.Independence.stretch (a, 0) = (a, 0) -/
#guard_msgs in
#check @IST.Independence.stretch_identity_on_first_axis

/--
info: IST.NonTrivial.phase_structure_nontrivial : IST.NonTrivial.rhoHalf (1 / 16) < 1 ∧
  1 < IST.NonTrivial.rhoHalf 4 ∧
    IST.Driven.psi IST.NonTrivial.rhoHalf (1 / 16) = 3 / 64 ∧
      (0 < 3 / 64 ∧ 3 / 64 < IST.NonTrivial.epsCritHalf) ∧ 1 / 16 < IST.NonTrivial.ceilingHalf
-/
#guard_msgs in
#check @IST.NonTrivial.phase_structure_nontrivial

/-- info: IST.NonTrivial.subcritical_witness : IST.NonTrivial.rhoHalf (1 / 16) < 1 -/
#guard_msgs in
#check @IST.NonTrivial.subcritical_witness

/-- info: IST.NonTrivial.supercritical_witness : 1 < IST.NonTrivial.rhoHalf 4 -/
#guard_msgs in
#check @IST.NonTrivial.supercritical_witness

/--
info: @IST.coneDrivenOrbit_zero_eq_orbit : ∀ {I : Type u_1} [inst : IST.DrivenCone I] (i : I) (n : ℕ),
  IST.coneDrivenOrbit (fun x => 0) i n = IST.orbit i n
-/
#guard_msgs in
#check @IST.coneDrivenOrbit_zero_eq_orbit

/--
info: @IST.prop_6_1 : ∀ {I : Type u_1} [inst : IST.SelfActingCone I] (i : I) (j_seq : ℕ → I),
  IST.PointedCone.norm i > 0 →
    (∀ (n : ℕ), IST.PointedCone.norm (j_seq n) > 0) →
      Filter.Tendsto (fun n => IST.PointedCone.norm (j_seq n)) Filter.atTop Filter.atTop →
        (∃ M > 0, ∀ (n : ℕ), IST.AxiomGroupIV.comp (j_seq n) i ≤ M) →
          Filter.Tendsto (fun n => IST.AxiomGroupIV.comp i (j_seq n)) Filter.atTop (nhds 0)
-/
#guard_msgs in
#check @IST.prop_6_1

/--
info: @IST.prop_D1 : ∀ {I : Type u_1} [inst : IST.SelfActingCone I] [inst_1 : IST.HasDimensionGeneration I] (iAGI iH : I),
  IST.isSupercritical iAGI →
    IST.HasDimensionGeneration.activeDimCount iAGI ≥ 2 →
      Filter.Tendsto (IST.unconstrainedDoF iAGI iH) Filter.atTop Filter.atTop
-/
#guard_msgs in
#check @IST.prop_D1

/--
info: IST.qdist_quasi_triangle : ∀ η > 0,
  ∀ (i j k : ℝ),
    i > 0 → j > 0 → k > 0 → IST.concreteQDist η i k ≤ 2 * (IST.concreteQDist η i j + IST.concreteQDist η j k)
-/
#guard_msgs in
#check @IST.qdist_quasi_triangle

/--
info: @IST.thm1_undriven_phase_transition : ∀ {I : Type u_1} [inst : IST.SelfActingCone I] [IST.UnboundedRegime I] (i₀ : I),
  IST.PointedCone.norm i₀ ≠ IST.AxiomGroupIII.critThreshold I →
    (IST.isSubcritical i₀ → Filter.Tendsto (IST.orbitNorm i₀) Filter.atTop (nhds 0)) ∧
      (IST.isSupercritical i₀ → IST.SuperExponentialGrowth (IST.orbitNorm i₀))
-/
#guard_msgs in
#check @IST.thm1_undriven_phase_transition

/--
info: @IST.unitary_incompatible_with_superlinear : ∀ {H : Type u_1} [inst : NormedAddCommGroup H]
  [inst_1 : InnerProductSpace ℝ H] (U : H →L[ℝ] H),
  IST.IsUnitary U → ∀ (ψ₀ : H), ‖ψ₀‖ > 0 → ¬IST.HasSuperlinearAmplification fun n => ‖(⇑U)^[n] ψ₀‖
-/
#guard_msgs in
#check @IST.unitary_incompatible_with_superlinear

/-- info: IST.UnboundedRegime : (I : Type u_1) → [IST.SelfActingCone I] → Prop -/
#guard_msgs in
#check @IST.UnboundedRegime

-- Axiom III.3b at the level of the cone (v4.75): the class, the exclusion of
-- the regimes, Proposition B.0b and the failure of B.0 for every cone in the
-- regime, and the saturating model that inhabits it.
/-- info: IST.SaturatingRegime : (I : Type u_1) → [IST.SelfActingCone I] → Type -/
#guard_msgs in
#check @IST.SaturatingRegime

/--
info: @IST.regimes_exclusive_cone : ∀ {I : Type u_1} [inst : IST.SelfActingCone I] [IST.UnboundedRegime I]
  [s : IST.SaturatingRegime I], False
-/
#guard_msgs in
#check @IST.regimes_exclusive_cone

/--
info: @IST.prop_B0b : ∀ {I : Type u_1} [inst : IST.SelfActingCone I] [s : IST.SaturatingRegime I] (i : I),
  IST.isSupercritical i →
    Filter.Tendsto (fun n => Real.log (IST.orbitNorm i (n + 1)) - Real.log (IST.orbitNorm i n)) Filter.atTop
      (nhds (IST.SaturatingRegime.lambdaMax I))
-/
#guard_msgs in
#check @IST.prop_B0b

/--
info: @IST.prop_B0_fails_saturating : ∀ {I : Type u_1} [inst : IST.SelfActingCone I] [IST.SaturatingRegime I] (i : I),
  IST.isSupercritical i → ¬IST.SuperExponentialGrowth (IST.orbitNorm i)
-/
#guard_msgs in
#check @IST.prop_B0_fails_saturating

/--
info: @IST.orbitNorm_eventually_lt_geometric : ∀ {I : Type u_1} [inst : IST.SelfActingCone I] [s : IST.SaturatingRegime I]
  (i : I), IST.isSupercritical i → ∃ c > 1, ∀ᶠ (n : ℕ) in Filter.atTop, IST.orbitNorm i n < c ^ n
-/
#guard_msgs in
#check @IST.orbitNorm_eventually_lt_geometric

/--
info: IST.ConcreteModels.satRegime : (p : IST.ConcreteModels.SaturatingParams) →
  IST.SaturatingRegime IST.ConcreteModels.PosReal
-/
#guard_msgs in
#check @IST.ConcreteModels.satRegime

/-- info: IST.ConcreteModels.satSAC : IST.ConcreteModels.SaturatingParams → IST.SelfActingCone IST.ConcreteModels.PosReal -/
#guard_msgs in
#check @IST.ConcreteModels.satSAC

/--
info: IST.ConcreteModels.sat_not_unboundedRegime : ∀ (p : IST.ConcreteModels.SaturatingParams),
  ¬IST.UnboundedRegime IST.ConcreteModels.PosReal
-/
#guard_msgs in
#check @IST.ConcreteModels.sat_not_unboundedRegime

/--
info: IST.ConcreteModels.sat_orbitNorm_tendsto_atTop : ∀ (p : IST.ConcreteModels.SaturatingParams),
  Filter.Tendsto (IST.orbitNorm IST.ConcreteModels.satTwo) Filter.atTop Filter.atTop
-/
#guard_msgs in
#check @IST.ConcreteModels.sat_orbitNorm_tendsto_atTop

/--
info: IST.ConcreteModels.sat_prop_B0b : ∀ (p : IST.ConcreteModels.SaturatingParams),
  Filter.Tendsto
    (fun n =>
      Real.log (IST.orbitNorm IST.ConcreteModels.satTwo (n + 1)) - Real.log (IST.orbitNorm IST.ConcreteModels.satTwo n))
    Filter.atTop (nhds p.lam)
-/
#guard_msgs in
#check @IST.ConcreteModels.sat_prop_B0b

/--
info: IST.ConcreteModels.sat_not_superExponential : ∀ (p : IST.ConcreteModels.SaturatingParams),
  ¬IST.SuperExponentialGrowth (IST.orbitNorm IST.ConcreteModels.satTwo)
-/
#guard_msgs in
#check @IST.ConcreteModels.sat_not_superExponential

/--
info: IST.ConcreteModels.scalar_unboundedRegime : ∀ (p : IST.ConcreteModels.ScalarParams),
  IST.UnboundedRegime IST.ConcreteModels.PosReal
-/
#guard_msgs in
#check @IST.ConcreteModels.scalar_unboundedRegime

-- Refutations recorded in audit/ATTEMPTS.md, pinned in v4.75.
/--
info: IST.qdist_triangle_fails_one_plus_eta : ¬∀ (i j k : ℝ),
    0 < i →
      0 < j →
        0 < k →
          IST.concreteQDist (1 / 10) i k ≤
            (1 + 1 / 10) * (IST.concreteQDist (1 / 10) i j + IST.concreteQDist (1 / 10) j k)
-/
#guard_msgs in
#check @IST.qdist_triangle_fails_one_plus_eta

/--
info: IST.NonVacuity.thm3_conclusion_fails_scalar : ∀ (p : IST.ConcreteModels.ScalarParams)
  (iH iAGI : IST.ConcreteModels.PosReal),
  IST.isSupercritical iAGI → ¬∀ θ > 0, ∃ N, IST.AxiomGroupIV.comp iH (IST.orbit iAGI N) < θ
-/
#guard_msgs in
#check @IST.NonVacuity.thm3_conclusion_fails_scalar

/--
info: IST.Independence.spectral_attainment_not_automatic : ¬∀ (u v : ℝ × ℝ),
    ‖u‖ = ‖v‖ → ‖IST.Independence.stretch u‖ = ‖u‖ → ‖IST.Independence.stretch v‖ ≤ ‖v‖
-/
#guard_msgs in
#check @IST.Independence.spectral_attainment_not_automatic

-- Counterexamples for hypotheses recorded as necessary in audit/RIGOUR.md, v4.75.
/--
info: IST.Necessity.orbitNorm_tendsto_needs_supercritical : ¬∀ (I : Type) [inst : IST.SelfActingCone I] (i : I),
    Filter.Tendsto (IST.orbitNorm i) Filter.atTop Filter.atTop
-/
#guard_msgs in
#check @IST.Necessity.orbitNorm_tendsto_needs_supercritical

/--
info: IST.Necessity.exceeds_any_multiple_needs_supercritical : ¬∀ (I : Type) [inst : IST.SelfActingCone I] (i j : I),
    IST.PointedCone.norm j > 0 → ∀ (M : ℝ), ∃ N, ∀ n > N, IST.orbitNorm i n > M * IST.PointedCone.norm j
-/
#guard_msgs in
#check @IST.Necessity.exceeds_any_multiple_needs_supercritical

/--
info: IST.Necessity.ratio_tendsto_needs_supercritical : ¬∀ (I : Type) [inst : IST.SelfActingCone I] (i j : I),
    IST.PointedCone.norm j > 0 →
      Filter.Tendsto (fun n => IST.orbitNorm i n / IST.PointedCone.norm j) Filter.atTop Filter.atTop
-/
#guard_msgs in
#check @IST.Necessity.ratio_tendsto_needs_supercritical

/--
info: IST.Necessity.outruns_every_geometric_needs_supercritical : ¬∀ (I : Type) [inst : IST.SelfActingCone I]
    [IST.UnboundedRegime I] (i : I), ∀ c > 1, ∃ N, ∀ n > N, IST.orbitNorm i n > c ^ n
-/
#guard_msgs in
#check @IST.Necessity.outruns_every_geometric_needs_supercritical

/--
info: IST.Necessity.superExponential_needs_supercritical : ¬∀ (I : Type) [inst : IST.SelfActingCone I] [IST.UnboundedRegime I]
    (i : I), IST.SuperExponentialGrowth (IST.orbitNorm i)
-/
#guard_msgs in
#check @IST.Necessity.superExponential_needs_supercritical

/--
info: IST.Necessity.logIncrement_needs_supercritical : ¬∀ (I : Type) [inst : IST.SelfActingCone I]
    [s : IST.SaturatingRegime I] (i : I),
    Filter.Tendsto (fun n => Real.log (IST.orbitNorm i (n + 1)) - Real.log (IST.orbitNorm i n)) Filter.atTop
      (nhds (IST.SaturatingRegime.lambdaMax I))
-/
#guard_msgs in
#check @IST.Necessity.logIncrement_needs_supercritical

/--
info: IST.Necessity.thm3_needs_positive_threshold : ¬∀ (I : Type) [inst : IST.SelfActingCone I] (iH iAGI : I),
    IST.isSupercritical iAGI →
      IST.PointedCone.norm iH > 0 →
        ∀ (θ : ℝ),
          (∃ M > 0, ∀ (n : ℕ), IST.AxiomGroupIV.comp (IST.orbit iAGI n) iH ≤ M) →
            ∃ N, IST.AxiomGroupIV.comp iH (IST.orbit iAGI N) < θ
-/
#guard_msgs in
#check @IST.Necessity.thm3_needs_positive_threshold

/--
info: IST.Necessity.prop_6_1_needs_bounded_reverse : ¬∀ (I : Type) [inst : IST.SelfActingCone I] (i : I) (j_seq : ℕ → I),
    IST.PointedCone.norm i > 0 →
      (∀ (n : ℕ), IST.PointedCone.norm (j_seq n) > 0) →
        Filter.Tendsto (fun n => IST.PointedCone.norm (j_seq n)) Filter.atTop Filter.atTop →
          Filter.Tendsto (fun n => IST.AxiomGroupIV.comp i (j_seq n)) Filter.atTop (nhds 0)
-/
#guard_msgs in
#check @IST.Necessity.prop_6_1_needs_bounded_reverse

/--
info: IST.Necessity.thm4_needs_two_dimensions : ¬∀ (I : Type) [inst : IST.SelfActingCone I]
    [inst_1 : IST.HasDimensionGeneration I] (iAGI iH : I),
    IST.isSupercritical iAGI →
      ∀ (M : ℕ),
        ∃ N,
          IST.HasDimensionGeneration.activeDimCount (IST.orbit iAGI N) - IST.HasDimensionGeneration.activeDimCount iH >
            M
-/
#guard_msgs in
#check @IST.Necessity.thm4_needs_two_dimensions

/--
info: IST.Necessity.prop_D1_needs_two_dimensions : ¬∀ (I : Type) [inst : IST.SelfActingCone I]
    [inst_1 : IST.HasDimensionGeneration I] (iAGI iH : I),
    IST.isSupercritical iAGI → Filter.Tendsto (IST.unconstrainedDoF iAGI iH) Filter.atTop Filter.atTop
-/
#guard_msgs in
#check @IST.Necessity.prop_D1_needs_two_dimensions

/--
info: IST.Necessity.thm1_needs_unbounded_regime : ¬∀ (I : Type) [inst : IST.SelfActingCone I] (i₀ : I),
    IST.PointedCone.norm i₀ ≠ IST.AxiomGroupIII.critThreshold I →
      (IST.isSubcritical i₀ → Filter.Tendsto (IST.orbitNorm i₀) Filter.atTop (nhds 0)) ∧
        (IST.isSupercritical i₀ → IST.SuperExponentialGrowth (IST.orbitNorm i₀))
-/
#guard_msgs in
#check @IST.Necessity.thm1_needs_unbounded_regime

/--
info: IST.Necessity.outruns_every_geometric_needs_unbounded_regime : ¬∀ (I : Type) [inst : IST.SelfActingCone I] (i : I),
    IST.isSupercritical i → ∀ c > 1, ∃ N, ∀ n > N, IST.orbitNorm i n > c ^ n
-/
#guard_msgs in
#check @IST.Necessity.outruns_every_geometric_needs_unbounded_regime

/--
info: IST.Necessity.superExponential_needs_unbounded_regime : ¬∀ (I : Type) [inst : IST.SelfActingCone I] (i : I),
    IST.isSupercritical i → IST.SuperExponentialGrowth (IST.orbitNorm i)
-/
#guard_msgs in
#check @IST.Necessity.superExponential_needs_unbounded_regime

/--
info: IST.Necessity.thm3_needs_bounded_comparability : ¬∀ (I : Type) [inst : IST.SelfActingCone I] (iH iAGI : I),
    IST.isSupercritical iAGI →
      IST.PointedCone.norm iH > 0 → ∀ θ > 0, ∃ N, IST.AxiomGroupIV.comp iH (IST.orbit iAGI N) < θ
-/
#guard_msgs in
#check @IST.Necessity.thm3_needs_bounded_comparability


-- v4.76: Lemma 7.1(iii) for every period, Proposition E.1(b) in every normed
-- ambient space, and Axiom I.3 in the scalar model, restated and as stated before.

/--
info: IST.Driven.periodic_point_is_fixed : ∀ (rho : ℝ → ℝ) (eps : ℝ),
  IST.Driven.RhoPos rho →
    IST.Driven.RhoMono rho →
      0 ≤ eps →
        ∀ {x₀ : ℝ},
          0 < x₀ → ∀ {p : ℕ}, 1 ≤ p → IST.Driven.drivenOrbit rho eps x₀ p = x₀ → IST.Driven.drivenMap rho eps x₀ = x₀
-/
#guard_msgs in
#check @IST.Driven.periodic_point_is_fixed

/--
info: @IST.symm_part_quasi_triangle_cleared : ∀ {a b c X Y Z : ℝ},
  0 < a →
    0 < b →
      0 < c →
        a - b ≤ X →
          b - a ≤ X →
            b - c ≤ Y →
              c - b ≤ Y →
                Z ≤ X + Y →
                  Z ≤ a + c → a * Z * (a + b) * (b + c) ≤ 2 * a * X * (a + c) * (b + c) + 2 * b * Y * (a + b) * (a + c)
-/
#guard_msgs in
#check @IST.symm_part_quasi_triangle_cleared

/--
info: @IST.symm_part_quasi_triangle_metric : ∀ {a b c X Y Z : ℝ},
  0 < a →
    0 < b →
      0 < c →
        |a - b| ≤ X → |b - c| ≤ Y → Z ≤ X + Y → Z ≤ a + c → a * Z / (a + c) ≤ 2 * (a * X / (a + b) + b * Y / (b + c))
-/
#guard_msgs in
#check @IST.symm_part_quasi_triangle_metric

/--
info: @IST.qdistNormed_quasi_triangle : ∀ {E : Type u_1} [inst : NormedAddCommGroup E] {η : ℝ},
  0 ≤ η →
    ∀ {i j k : E}, i ≠ 0 → j ≠ 0 → k ≠ 0 → IST.qdistNormed η i k ≤ 2 * (IST.qdistNormed η i j + IST.qdistNormed η j k)
-/
#guard_msgs in
#check @IST.qdistNormed_quasi_triangle

/--
info: @IST.concreteQDist_forward_complete_on_band : ∀ {η : ℝ},
  0 ≤ η →
    ∀ {m M : ℝ},
      0 < m →
        ∀ (x : ℕ → ℝ),
          (∀ (n : ℕ), m ≤ x n ∧ x n ≤ M) →
            (∀ ε > 0, ∃ N, ∀ (n k : ℕ), n > N → k > n → IST.concreteQDist η (x n) (x k) < ε) →
              ∃ L, m ≤ L ∧ L ≤ M ∧ ∀ ε > 0, ∃ N, ∀ n > N, IST.concreteQDist η (x n) L < ε
-/
#guard_msgs in
#check @IST.concreteQDist_forward_complete_on_band

/--
info: @IST.concreteQDist_bounded_forward_cauchy_no_positive_limit : ∀ {η : ℝ},
  0 < η →
    (∀ (n : ℕ), 0 < 1 / (↑n + 2) ∧ 1 / (↑n + 2) ≤ 1) ∧
      (∀ ε > 0, ∃ N, ∀ (n k : ℕ), n > N → k > n → IST.concreteQDist η (1 / (↑n + 2)) (1 / (↑k + 2)) < ε) ∧
        ¬∃ L > 0, ∀ ε > 0, ∃ N, ∀ n > N, IST.concreteQDist η (1 / (↑n + 2)) L < ε
-/
#guard_msgs in
#check @IST.concreteQDist_bounded_forward_cauchy_no_positive_limit
