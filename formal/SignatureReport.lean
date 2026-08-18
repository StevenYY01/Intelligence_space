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
