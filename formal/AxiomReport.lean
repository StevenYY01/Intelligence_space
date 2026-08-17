/-
  AxiomReport.lean
  Pins the axiom footprint of every result cited in the paper.

  These are assertions, not printouts: `#guard_msgs` compares the compiler's
  output against the expected text, so a declaration that acquires a new axiom
  dependency fails the build rather than changing a log nobody reads. Run with
  `lake build` or `lake env lean AxiomReport.lean`.

  `propext`, `Classical.choice` and `Quot.sound` are the three axioms of Lean's
  core. A declaration depending only on those is checked by the kernel relative
  to the typeclass hypotheses in its statement; those hypotheses do not appear
  here, and an entry below is therefore not a claim that the result is free of
  assumptions.
-/
import IST

/-- info: 'IST.thm1_undriven_phase_transition' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms IST.thm1_undriven_phase_transition

/-- info: 'IST.thm1_undriven_subcritical' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms IST.thm1_undriven_subcritical

/-- info: 'IST.thm1_undriven_supercritical' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms IST.thm1_undriven_supercritical

/-- info: 'IST.thm3_finite_alignment_window' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms IST.thm3_finite_alignment_window

/-- info: 'IST.thm4_dimensional_impossibility' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms IST.thm4_dimensional_impossibility

/-- info: 'IST.prop_D1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms IST.prop_D1

/-- info: 'IST.Divergence.prop_B0' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms IST.Divergence.prop_B0

/-- info: 'IST.prop_6_1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms IST.prop_6_1

/-- info: 'IST.qdist_pos_def' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms IST.qdist_pos_def

/-- info: 'IST.qdist_quasi_triangle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms IST.qdist_quasi_triangle

/-- info: 'IST.qdist_asymmetric' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms IST.qdist_asymmetric

/-- info: 'IST.CMO.prop_8_1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms IST.CMO.prop_8_1

/-- info: 'IST.CMO.max_lt_of_both_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms IST.CMO.max_lt_of_both_lt

/-- info: 'IST.CMO.cmo_developmental_thresholds_field' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms IST.CMO.cmo_developmental_thresholds_field

/-- info: 'IST.unitary_incompatible_with_superlinear' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms IST.unitary_incompatible_with_superlinear

/-- info: 'IST.Driven.drivenMap_lt_of_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms IST.Driven.drivenMap_lt_of_lt

/-- info: 'IST.Driven.drivenOrbit_strictMono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms IST.Driven.drivenOrbit_strictMono

/-- info: 'IST.Driven.drivenOrbit_strictAnti' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms IST.Driven.drivenOrbit_strictAnti

/-- info: 'IST.Driven.no_two_cycle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms IST.Driven.no_two_cycle

/-- info: 'IST.Driven.drivenMap_fixed_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms IST.Driven.drivenMap_fixed_iff

/-- info: 'IST.Driven.psi_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms IST.Driven.psi_pos

/-- info: 'IST.Driven.psi_at_crit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms IST.Driven.psi_at_crit

/-- info: 'IST.Driven.exists_fixed_point_Icc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms IST.Driven.exists_fixed_point_Icc

/-- info: 'IST.Driven.no_fixed_point_of_drive_large' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms IST.Driven.no_fixed_point_of_drive_large

/-- info: 'IST.Driven.undriven_strict_decrease' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms IST.Driven.undriven_strict_decrease

/-- info: 'IST.Driven.drive_up_of_psi_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms IST.Driven.drive_up_of_psi_lt

/-- info: 'IST.Driven.drive_down_of_psi_gt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms IST.Driven.drive_down_of_psi_gt

/-- info: 'IST.Driven.drive_toward_of_stable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms IST.Driven.drive_toward_of_stable

/-- info: 'IST.Driven.exists_gt_right' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms IST.Driven.exists_gt_right

/-- info: 'IST.Driven.sustained_lt_maximiser' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms IST.Driven.sustained_lt_maximiser

/-- info: 'IST.Driven.powerLaw_ceiling_mem_Ioo' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms IST.Driven.powerLaw_ceiling_mem_Ioo

/-- info: 'IST.ConcreteModels.scalarSAC' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms IST.ConcreteModels.scalarSAC

/-- info: 'IST.ConcreteModels.isoMultiDimSAC' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms IST.ConcreteModels.isoMultiDimSAC

/-- info: 'IST.Driven.log_increment_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms IST.Driven.log_increment_eq

/-- info: 'IST.Driven.log_increment_tendsto_lambda_max' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms IST.Driven.log_increment_tendsto_lambda_max

/-- info: 'IST.Driven.eventually_log_increment_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms IST.Driven.eventually_log_increment_lt

/-- info: 'IST.Driven.unique_left' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms IST.Driven.unique_left

/-- info: 'IST.Driven.unique_right' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms IST.Driven.unique_right

/-- info: 'IST.Driven.at_most_two_fixed_points' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms IST.Driven.at_most_two_fixed_points

/-- info: 'IST.Driven.le_peak' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms IST.Driven.le_peak

/-- info: 'IST.Explosion.orbitNorm_tendsto_atTop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms IST.Explosion.orbitNorm_tendsto_atTop

/-- info: 'IST.Explosion.exceeds_any_multiple' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms IST.Explosion.exceeds_any_multiple

/-- info: 'IST.Explosion.ratio_tendsto_atTop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms IST.Explosion.ratio_tendsto_atTop

/-- info: 'IST.Explosion.outruns_every_geometric' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms IST.Explosion.outruns_every_geometric

/-- info: 'IST.Detect.eventually_representable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms IST.Detect.eventually_representable

/-- info: 'IST.Detect.exists_stage_representable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms IST.Detect.exists_stage_representable

/-- info: 'IST.Detect.containment_needs_monotonicity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms IST.Detect.containment_needs_monotonicity

/-- info: 'IST.Detect.eventually_exceeds_thresholds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms IST.Detect.eventually_exceeds_thresholds

/-- info: 'IST.Detect.safety_window_closes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms IST.Detect.safety_window_closes

/-- info: 'IST.Driven.separation_increment_tendsto_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms IST.Driven.separation_increment_tendsto_zero

/-- info: 'IST.Driven.logSeparation_increment_tendsto_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms IST.Driven.logSeparation_increment_tendsto_zero

/-- info: 'IST.Consistency.axioms_consistent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms IST.Consistency.axioms_consistent

/-- info: 'IST.Consistency.axioms_consistent_isotropic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms IST.Consistency.axioms_consistent_isotropic

/-- info: 'IST.NonTrivial.subcritical_witness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms IST.NonTrivial.subcritical_witness

/-- info: 'IST.NonTrivial.supercritical_witness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms IST.NonTrivial.supercritical_witness

/-- info: 'IST.NonTrivial.psi_at_one_sixteenth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms IST.NonTrivial.psi_at_one_sixteenth

/-- info: 'IST.NonTrivial.phase_structure_nontrivial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms IST.NonTrivial.phase_structure_nontrivial

/-- info: 'IST.Independence.regime_a_inhabited' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms IST.Independence.regime_a_inhabited

/-- info: 'IST.Independence.regime_b_inhabited' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms IST.Independence.regime_b_inhabited

/-- info: 'IST.Independence.regimes_exclusive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms IST.Independence.regimes_exclusive

/- The two declarations below are the only ones in the development that depend
   on axioms beyond Lean's three. They are the anisotropic multi-dimensional
   model instance and its dimension-generation instance; the isotropic instance
   used as the consistency witness in Proposition 9.1 is free of them. -/

/--
info: 'IST.ConcreteModels.multiDimSAC' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 IST.ConcreteModels.multiDim_comp_compat,
 IST.ConcreteModels.multiDim_growthRate_strictMono,
 IST.ConcreteModels.multiDim_opNorm_strictMono,
 IST.ConcreteModels.multiDim_qdist_eq_zero_iff,
 IST.ConcreteModels.multiDim_spectral_attainment,
 IST.ConcreteModels.multiDim_supercritical]
-/
#guard_msgs in
#print axioms IST.ConcreteModels.multiDimSAC

/--
info: 'IST.ConcreteModels.instHasDimensionGenerationMultiDimState' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 IST.ConcreteModels.multiDim_comp_compat,
 IST.ConcreteModels.multiDim_dim_growth_unbounded,
 IST.ConcreteModels.multiDim_dim_strict_increase,
 IST.ConcreteModels.multiDim_growthRate_strictMono,
 IST.ConcreteModels.multiDim_opNorm_strictMono,
 IST.ConcreteModels.multiDim_qdist_eq_zero_iff,
 IST.ConcreteModels.multiDim_spectral_attainment,
 IST.ConcreteModels.multiDim_supercritical]
-/
#guard_msgs in
#print axioms IST.ConcreteModels.instHasDimensionGenerationMultiDimState

/-- info: 'IST.Independence.spectral_attainment_fails' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms IST.Independence.spectral_attainment_fails

/-- info: 'IST.Independence.stretch_identity_on_first_axis' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms IST.Independence.stretch_identity_on_first_axis

/-- info: 'IST.Driven.tendsto_of_monotone_bounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms IST.Driven.tendsto_of_monotone_bounded

/-- info: 'IST.Driven.limit_is_fixed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms IST.Driven.limit_is_fixed

/-- info: 'IST.Driven.bounded_orbit_tendsto_fixed_point' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms IST.Driven.bounded_orbit_tendsto_fixed_point
