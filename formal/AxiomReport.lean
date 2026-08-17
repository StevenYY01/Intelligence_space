/-
  AxiomReport.lean
  Prints the axiom dependencies of every result cited in the paper.
  Run with:  lake env lean AxiomReport.lean
-/
import IST

-- Abstract layer
#print axioms IST.thm1_undriven_phase_transition
#print axioms IST.thm1_undriven_subcritical
#print axioms IST.thm1_undriven_supercritical
#print axioms IST.thm3_finite_alignment_window
#print axioms IST.thm4_dimensional_impossibility
#print axioms IST.prop_D1
#print axioms IST.Divergence.prop_B0
#print axioms IST.prop_6_1
#print axioms IST.qdist_pos_def
#print axioms IST.qdist_quasi_triangle
#print axioms IST.qdist_asymmetric
#print axioms IST.CMO.prop_8_1
#print axioms IST.CMO.cmo_no_model_no_opt
#print axioms IST.CMO.max_lt_of_both_lt
#print axioms IST.CMO.thm5_developmental_sequence
#print axioms IST.unitary_incompatible_with_superlinear

-- v4.6 driven dynamics
#print axioms IST.Driven.drivenMap_lt_of_lt
#print axioms IST.Driven.drivenOrbit_strictMono
#print axioms IST.Driven.drivenOrbit_strictAnti
#print axioms IST.Driven.no_two_cycle
#print axioms IST.Driven.drivenMap_fixed_iff
#print axioms IST.Driven.psi_pos
#print axioms IST.Driven.psi_at_crit
#print axioms IST.Driven.exists_fixed_point_Icc
#print axioms IST.Driven.no_fixed_point_of_drive_large
#print axioms IST.Driven.undriven_strict_decrease
#print axioms IST.Driven.drive_up_of_psi_lt
#print axioms IST.Driven.drive_down_of_psi_gt
#print axioms IST.Driven.drive_toward_of_stable
#print axioms IST.Driven.exists_gt_right
#print axioms IST.Driven.sustained_lt_maximiser
#print axioms IST.Driven.powerLaw_ceiling_mem_Ioo

-- Model instances
#print axioms IST.ConcreteModels.scalarSAC
#print axioms IST.ConcreteModels.isoMultiDimSAC
#print axioms IST.ConcreteModels.multiDimSAC
#print axioms IST.ConcreteModels.instHasDimensionGenerationMultiDimState
#print axioms IST.Driven.log_increment_eq
#print axioms IST.Driven.log_increment_tendsto_lambda_max
#print axioms IST.Driven.eventually_log_increment_lt
#print axioms IST.Driven.unique_left
#print axioms IST.Driven.unique_right
#print axioms IST.Driven.at_most_two_fixed_points
#print axioms IST.Driven.le_peak
#print axioms IST.Explosion.orbitNorm_tendsto_atTop
#print axioms IST.Explosion.exceeds_any_multiple
#print axioms IST.Explosion.ratio_tendsto_atTop
#print axioms IST.Explosion.outruns_every_geometric
#print axioms IST.Detect.eventually_representable
#print axioms IST.Detect.exists_stage_representable
#print axioms IST.Detect.containment_needs_monotonicity
#print axioms IST.Detect.eventually_exceeds_thresholds
#print axioms IST.Detect.safety_window_closes
#print axioms IST.Detect.eventually_representable
#print axioms IST.Detect.exists_stage_representable
#print axioms IST.Detect.containment_needs_monotonicity
#print axioms IST.Detect.eventually_exceeds_thresholds
#print axioms IST.Detect.safety_window_closes
#print axioms IST.Driven.separation_increment_tendsto_zero
#print axioms IST.Driven.logSeparation_increment_tendsto_zero
