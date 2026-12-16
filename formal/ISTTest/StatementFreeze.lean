/-
  ISTTest/StatementFreeze.lean
  The frozen statements of `IST/Statements.lean`, checked: each named theorem
  proves its statement up to unfolding, no statement uses a constant of the
  development outside the modules that state the axioms, and the printed text
  of each statement is pinned. Added in v4.75.
-/
import IST

open Lean Meta Elab Command

namespace ISTTest.Freeze

/-- The development. -/
def projectRoots : List Name := [`IST]

/-- The modules a frozen statement may use: those that state the axioms and the
basic definitions, and the statements file itself. -/
def vocabularyRoots : List Name :=
  [`IST.Basic, `IST.Cone, `IST.QuasiMetric, `IST.AxiomGroupI, `IST.AxiomGroupII,
   `IST.AxiomGroupIII, `IST.AxiomGroupIV, `IST.SelfActingCone, `IST.DimensionGeneration,
   `IST.Statements]

/-- Pairs (frozen statement, theorem that proves it). -/
def frozen : List (Name × Name) :=
  [(`IST.Statements.Theorem6a, `IST.Explosion.orbitNorm_tendsto_atTop),
   (`IST.Statements.PropositionB0, `IST.Divergence.prop_B0),
   (`IST.Statements.PropositionB0FailsSaturating, `IST.prop_B0_fails_saturating),
   (`IST.Statements.PropositionB0b, `IST.prop_B0b),
   (`IST.Statements.RegimesExclusive, `IST.regimes_exclusive_cone),
   (`IST.Statements.Theorem3, `IST.thm3_finite_alignment_window),
   (`IST.Statements.Theorem4, `IST.thm4_dimensional_impossibility)]

/-- The least number of pairs; a list emptied by mistake cannot pass. -/
def frozenFloor : Nat := 7

#eval show CommandElabM Unit from do
  let env ← getEnv
  unless frozen.length ≥ frozenFloor do
    throwError "the freeze checks {frozen.length} statements; expected at least {frozenFloor}"
  for (s, t) in frozen do
    let some sc := env.find? s | throwError "FROZEN STATEMENT NOT FOUND: {s}"
    let some tc := env.find? t | throwError "THEOREM NOT FOUND: {t}"
    let some stmt := sc.value? (allowOpaque := true)
      | throwError "FROZEN STATEMENT {s} HAS NO VALUE"
    for c in stmt.getUsedConstants do
      if let some idx := env.getModuleIdxFor? c then
        let m := env.header.moduleNames[idx.toNat]!
        if projectRoots.any (·.isPrefixOf m) && !(vocabularyRoots.any (·.isPrefixOf m)) then
          throwError "FROZEN STATEMENT {s} USES {c} FROM {m}, OUTSIDE ITS VOCABULARY"
    unless sc.levelParams.length == tc.levelParams.length do
      throwError "THEOREM {t} AND FROZEN STATEMENT {s} HAVE DIFFERENT UNIVERSE PARAMETERS"
    let ty := tc.type.instantiateLevelParams tc.levelParams (sc.levelParams.map Level.param)
    let ok ← liftTermElabM <| isDefEq ty stmt
    unless ok do
      throwError "THEOREM {t} DOES NOT PROVE ITS FROZEN STATEMENT {s}"

end ISTTest.Freeze

-- The printed statements, with binder types shown, read against the paper and
-- pinned. Changing a statement, even renaming a bound variable, fails here.

/--
info: def IST.Statements.Theorem6a.{u} : Prop :=
∀ {I : Type u} [inst : IST.SelfActingCone I] (i : I),
  IST.isSupercritical i → Filter.Tendsto (IST.orbitNorm i) Filter.atTop Filter.atTop
-/
#guard_msgs in
set_option pp.funBinderTypes true in
#print IST.Statements.Theorem6a

/--
info: def IST.Statements.PropositionB0.{u} : Prop :=
∀ {I : Type u} [inst : IST.SelfActingCone I] [IST.UnboundedRegime I] (i : I),
  IST.isSupercritical i → IST.SuperExponentialGrowth (IST.orbitNorm i)
-/
#guard_msgs in
set_option pp.funBinderTypes true in
#print IST.Statements.PropositionB0

/--
info: def IST.Statements.PropositionB0FailsSaturating.{u} : Prop :=
∀ {I : Type u} [inst : IST.SelfActingCone I] [IST.SaturatingRegime I] (i : I),
  IST.isSupercritical i → ¬IST.SuperExponentialGrowth (IST.orbitNorm i)
-/
#guard_msgs in
set_option pp.funBinderTypes true in
#print IST.Statements.PropositionB0FailsSaturating

/--
info: def IST.Statements.PropositionB0b.{u} : Prop :=
∀ {I : Type u} [inst : IST.SelfActingCone I] [s : IST.SaturatingRegime I] (i : I),
  IST.isSupercritical i →
    Filter.Tendsto (fun (n : ℕ) ↦ Real.log (IST.orbitNorm i (n + 1)) - Real.log (IST.orbitNorm i n)) Filter.atTop
      (nhds (IST.SaturatingRegime.lambdaMax I))
-/
#guard_msgs in
set_option pp.funBinderTypes true in
#print IST.Statements.PropositionB0b

/--
info: def IST.Statements.RegimesExclusive.{u} : Prop :=
∀ {I : Type u} [inst : IST.SelfActingCone I] [IST.UnboundedRegime I] [IST.SaturatingRegime I], False
-/
#guard_msgs in
set_option pp.funBinderTypes true in
#print IST.Statements.RegimesExclusive

/--
info: def IST.Statements.Theorem3.{u} : Prop :=
∀ {I : Type u} [inst : IST.SelfActingCone I] (iH iAGI : I),
  IST.isSupercritical iAGI →
    IST.PointedCone.norm iH > 0 →
      ∀ θ > 0,
        (∃ M > 0, ∀ (n : ℕ), IST.AxiomGroupIV.comp (IST.orbit iAGI n) iH ≤ M) →
          ∃ (N : ℕ), IST.AxiomGroupIV.comp iH (IST.orbit iAGI N) < θ
-/
#guard_msgs in
set_option pp.funBinderTypes true in
#print IST.Statements.Theorem3

/--
info: def IST.Statements.Theorem4.{u} : Prop :=
∀ {I : Type u} [inst : IST.SelfActingCone I] [inst_1 : IST.HasDimensionGeneration I] (iAGI iH : I),
  IST.isSupercritical iAGI →
    IST.HasDimensionGeneration.activeDimCount iAGI ≥ 2 →
      ∀ (M : ℕ),
        ∃ (N : ℕ),
          IST.HasDimensionGeneration.activeDimCount (IST.orbit iAGI N) - IST.HasDimensionGeneration.activeDimCount iH >
            M
-/
#guard_msgs in
set_option pp.funBinderTypes true in
#print IST.Statements.Theorem4
