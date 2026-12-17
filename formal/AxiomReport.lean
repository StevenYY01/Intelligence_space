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

/-- info: 'IST.dimension_ratio_tendsto_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms IST.dimension_ratio_tendsto_zero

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

/- No declaration in the development outside `MatrixModel.lean` depends on an
   axiom beyond Lean's three, and no cited result uses the matrix model. The
   general multi-dimensional instance and its dimension-generation instance
   depended on seven declared axioms; those axioms were false for general states
   and were removed with the instances (the refutations are pinned below). The
   generative model replaces them as the witness for dimension generation, and
   the non-vacuity results apply the principal theorems in a model. -/

/-- info: 'IST.ConcreteModels.genSAC' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms IST.ConcreteModels.genSAC

/-- info: 'IST.ConcreteModels.genDimGen' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms IST.ConcreteModels.genDimGen

/-- info: 'IST.ConcreteModels.genDriven' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms IST.ConcreteModels.genDriven

/-- info: 'IST.ConcreteModels.scalarDriven' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms IST.ConcreteModels.scalarDriven

/-- info: 'IST.ConcreteModels.multiDim_dim_strict_increase_false' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms IST.ConcreteModels.multiDim_dim_strict_increase_false

/-- info: 'IST.ConcreteModels.multiDim_qdist_eq_zero_iff_false' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms IST.ConcreteModels.multiDim_qdist_eq_zero_iff_false

/-- info: 'IST.coneDrivenOrbit_norm_succ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms IST.coneDrivenOrbit_norm_succ

/-- info: 'IST.coneDrivenOrbit_norm_eq_drivenOrbit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms IST.coneDrivenOrbit_norm_eq_drivenOrbit

/-- info: 'IST.coneDrivenOrbit_zero_eq_orbit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms IST.coneDrivenOrbit_zero_eq_orbit

/-- info: 'IST.NonVacuity.isotropicVia_scalar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms IST.NonVacuity.isotropicVia_scalar

/-- info: 'IST.NonVacuity.isotropicVia_iso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms IST.NonVacuity.isotropicVia_iso

/-- info: 'IST.NonVacuity.isotropicVia_gen' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms IST.NonVacuity.isotropicVia_gen

/-- info: 'IST.NonVacuity.thm3_hypotheses_satisfiable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms IST.NonVacuity.thm3_hypotheses_satisfiable

/-- info: 'IST.NonVacuity.thm3_nonvacuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms IST.NonVacuity.thm3_nonvacuous

/-- info: 'IST.NonVacuity.prop_6_1_nonvacuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms IST.NonVacuity.prop_6_1_nonvacuous

/-- info: 'IST.NonVacuity.thm3_hypothesis_fails_isotropic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms IST.NonVacuity.thm3_hypothesis_fails_isotropic

/-- info: 'IST.NonVacuity.thm3_hypothesis_fails_scalar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms IST.NonVacuity.thm3_hypothesis_fails_scalar

/-- info: 'IST.NonVacuity.thm4_hypotheses_satisfiable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms IST.NonVacuity.thm4_hypotheses_satisfiable

/-- info: 'IST.NonVacuity.thm4_nonvacuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms IST.NonVacuity.thm4_nonvacuous

/-- info: 'IST.NonVacuity.prop_D1_nonvacuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms IST.NonVacuity.prop_D1_nonvacuous

/-- info: 'IST.NonVacuity.cone_sustained_level' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms IST.NonVacuity.cone_sustained_level

/-- info: 'IST.NonVacuity.cone_sustained_level_drive_admissible' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms IST.NonVacuity.cone_sustained_level_drive_admissible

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

-- The isotropic sector of Section 9.3, formalised exactly, and the scalar-model window.

/-- info: 'IST.ConcreteModels.section93_dimension_counts' does not depend on any axioms -/
#guard_msgs in
#print axioms IST.ConcreteModels.section93_dimension_counts

/-- info: 'IST.ConcreteModels.dimRecurrence_one_ge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms IST.ConcreteModels.dimRecurrence_one_ge

/-- info: 'IST.ConcreteModels.dimRecurrence_one_gt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms IST.ConcreteModels.dimRecurrence_one_gt

/-- info: 'IST.ConcreteModels.two_mul_dimRecurrence_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms IST.ConcreteModels.two_mul_dimRecurrence_one

/-- info: 'IST.ConcreteModels.sector93_dim_strict_increase' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms IST.ConcreteModels.sector93_dim_strict_increase

/-- info: 'IST.ConcreteModels.sector93Amp_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms IST.ConcreteModels.sector93Amp_eq

/-- info: 'IST.ConcreteModels.sector93_spectralRadius_forced' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms IST.ConcreteModels.sector93_spectralRadius_forced

/-- info: 'IST.ConcreteModels.isotropic_growth_rate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms IST.ConcreteModels.isotropic_growth_rate

/-- info: 'IST.ConcreteModels.section93_critical_value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms IST.ConcreteModels.section93_critical_value

/-- info: 'IST.ConcreteModels.sector93Amp_strictMono_fixed_dim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms IST.ConcreteModels.sector93Amp_strictMono_fixed_dim

/-- info: 'IST.ConcreteModels.section93_violates_axiom_III2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms IST.ConcreteModels.section93_violates_axiom_III2

/-- info: 'IST.NonVacuity.scalar_forward_comparability_unbounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms IST.NonVacuity.scalar_forward_comparability_unbounded

/-! ## Pinned in v4.75: Table H.1 results whose axiom footprints were not pinned

`tools/checkdecls.py` now requires every declaration Table H.1 cites to have both
pins; these were found missing when that check was added. -/

/-- info: 'IST.CMO.CMODecomposition' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms IST.CMO.CMODecomposition

/-- info: 'IST.CMO.cmo_zero_compression_zero_model' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms IST.CMO.cmo_zero_compression_zero_model

/-- info: 'IST.CMO.prop_8_4' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms IST.CMO.prop_8_4

/-- info: 'IST.Divergence.alignment_window_finite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms IST.Divergence.alignment_window_finite

/-- info: 'IST.Divergence.comparability_lt_of_gt_windowBound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms IST.Divergence.comparability_lt_of_gt_windowBound

/-- info: 'IST.Driven.crosses_in_finitely_many_steps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms IST.Driven.crosses_in_finitely_many_steps

/-- info: 'IST.Driven.rho_mem_Ioo_zero_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms IST.Driven.rho_mem_Ioo_zero_one

/-- info: 'IST.Driven.step_advance_of_gap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms IST.Driven.step_advance_of_gap

/-- info: 'IST.Gauge.gauge_eq_zero_of_bounded_on_scaling_closed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms IST.Gauge.gauge_eq_zero_of_bounded_on_scaling_closed

/-- info: 'IST.Gauge.no_bound_of_pos_on_scaling_closed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms IST.Gauge.no_bound_of_pos_on_scaling_closed

/-- info: 'IST.IsotropicVia' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms IST.IsotropicVia

/-- info: 'IST.orbitNorm_eq_drivenOrbit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms IST.orbitNorm_eq_drivenOrbit

/-- info: 'IST.orbitNorm_succ_eq_drivenMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms IST.orbitNorm_succ_eq_drivenMap

/-- info: 'IST.UnboundedRegime' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms IST.UnboundedRegime

-- Axiom III.3b at the level of the cone (v4.75): the class, the exclusion of
-- the regimes, Proposition B.0b and the failure of B.0 for every cone in the
-- regime, and the saturating model that inhabits it.
/-- info: 'IST.SaturatingRegime' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms IST.SaturatingRegime

/-- info: 'IST.regimes_exclusive_cone' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms IST.regimes_exclusive_cone

/-- info: 'IST.prop_B0b' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms IST.prop_B0b

/-- info: 'IST.prop_B0_fails_saturating' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms IST.prop_B0_fails_saturating

/-- info: 'IST.orbitNorm_eventually_lt_geometric' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms IST.orbitNorm_eventually_lt_geometric

/-- info: 'IST.ConcreteModels.satRegime' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms IST.ConcreteModels.satRegime

/-- info: 'IST.ConcreteModels.satSAC' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms IST.ConcreteModels.satSAC

/-- info: 'IST.ConcreteModels.sat_not_unboundedRegime' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms IST.ConcreteModels.sat_not_unboundedRegime

/-- info: 'IST.ConcreteModels.sat_orbitNorm_tendsto_atTop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms IST.ConcreteModels.sat_orbitNorm_tendsto_atTop

/-- info: 'IST.ConcreteModels.sat_prop_B0b' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms IST.ConcreteModels.sat_prop_B0b

/-- info: 'IST.ConcreteModels.sat_not_superExponential' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms IST.ConcreteModels.sat_not_superExponential

/-- info: 'IST.ConcreteModels.scalar_unboundedRegime' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms IST.ConcreteModels.scalar_unboundedRegime

-- Refutations recorded in audit/ATTEMPTS.md, pinned in v4.75.
/-- info: 'IST.qdist_triangle_fails_one_plus_eta' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms IST.qdist_triangle_fails_one_plus_eta

/-- info: 'IST.NonVacuity.thm3_conclusion_fails_scalar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms IST.NonVacuity.thm3_conclusion_fails_scalar

/-- info: 'IST.Independence.spectral_attainment_not_automatic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms IST.Independence.spectral_attainment_not_automatic

-- Counterexamples for hypotheses recorded as necessary in audit/RIGOUR.md, v4.75.
/-- info: 'IST.Necessity.orbitNorm_tendsto_needs_supercritical' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms IST.Necessity.orbitNorm_tendsto_needs_supercritical

/-- info: 'IST.Necessity.exceeds_any_multiple_needs_supercritical' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms IST.Necessity.exceeds_any_multiple_needs_supercritical

/-- info: 'IST.Necessity.ratio_tendsto_needs_supercritical' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms IST.Necessity.ratio_tendsto_needs_supercritical

/-- info: 'IST.Necessity.outruns_every_geometric_needs_supercritical' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms IST.Necessity.outruns_every_geometric_needs_supercritical

/-- info: 'IST.Necessity.superExponential_needs_supercritical' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms IST.Necessity.superExponential_needs_supercritical

/-- info: 'IST.Necessity.logIncrement_needs_supercritical' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms IST.Necessity.logIncrement_needs_supercritical

/-- info: 'IST.Necessity.thm3_needs_positive_threshold' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms IST.Necessity.thm3_needs_positive_threshold

/-- info: 'IST.Necessity.prop_6_1_needs_bounded_reverse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms IST.Necessity.prop_6_1_needs_bounded_reverse

/-- info: 'IST.Necessity.thm4_needs_two_dimensions' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms IST.Necessity.thm4_needs_two_dimensions

/-- info: 'IST.Necessity.prop_D1_needs_two_dimensions' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms IST.Necessity.prop_D1_needs_two_dimensions

/-- info: 'IST.Necessity.thm1_needs_unbounded_regime' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms IST.Necessity.thm1_needs_unbounded_regime

/--
info: 'IST.Necessity.outruns_every_geometric_needs_unbounded_regime' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms IST.Necessity.outruns_every_geometric_needs_unbounded_regime

/-- info: 'IST.Necessity.superExponential_needs_unbounded_regime' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms IST.Necessity.superExponential_needs_unbounded_regime

/-- info: 'IST.Necessity.thm3_needs_bounded_comparability' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms IST.Necessity.thm3_needs_bounded_comparability


-- v4.76: Lemma 7.1(iii) for every period, Proposition E.1(b) in every normed
-- ambient space, and Axiom I.3 in the scalar model, restated and as stated before.

/-- info: 'IST.Driven.periodic_point_is_fixed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms IST.Driven.periodic_point_is_fixed

/-- info: 'IST.symm_part_quasi_triangle_cleared' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms IST.symm_part_quasi_triangle_cleared

/-- info: 'IST.symm_part_quasi_triangle_metric' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms IST.symm_part_quasi_triangle_metric

/-- info: 'IST.qdistNormed_quasi_triangle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms IST.qdistNormed_quasi_triangle

/-- info: 'IST.concreteQDist_forward_complete_on_band' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms IST.concreteQDist_forward_complete_on_band

/-- info: 'IST.concreteQDist_bounded_forward_cauchy_no_positive_limit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms IST.concreteQDist_bounded_forward_cauchy_no_positive_limit
