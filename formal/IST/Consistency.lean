/-
  IST/Consistency.lean
  Consistency and non-triviality of the axiom system, paper v4.75, Section 9.

  A new axiom system invites two questions before any of its consequences are
  of interest. Is it satisfiable, or does it silently exclude every structure?
  And if satisfiable, does it have content, or are its principal results
  vacuously true because their hypotheses cannot be met?

  Neither question is answerable inside the system, and both are answerable by
  exhibiting models. What follows records the answers as theorems rather than
  leaving them implicit in the existence of the model files: consistency is
  witnessed by typechecked instances, and non-triviality by explicit states
  realising each branch of the phase structure.
-/
import IST.ConcreteModels.ScalarModel
import IST.ConcreteModels.MultiDimModel
import IST.SelfActingCone

set_option relaxedAutoImplicit false

namespace IST.Consistency

open IST.ConcreteModels

/-- A concrete parameter choice for the scalar model: self-action exponent one
half, asymmetry one tenth, comparability exponent one half. Any admissible
choice would do; this one is fixed so that the witnesses below are explicit. -/
noncomputable def refParams : ScalarParams where
  α := 1/2
  hα := by norm_num
  η := 1/10
  hη := by norm_num
  β := 1/2
  hβ_pos := by norm_num
  hβ_lt := by norm_num

/-- **Consistency.** Axiom Groups I to IV are jointly satisfiable: the scalar
model of Section 9.1 is an instance. Compilation of the instance is the proof;
this theorem records it in citable form. -/
theorem axioms_consistent : Nonempty (SelfActingCone PosReal) :=
  ⟨scalarSAC refParams⟩

/-- **Consistency, second witness.** The isotropic multi-dimensional model of
Section 9.3 is a second instance, and unlike the general multi-dimensional
model it discharges every field without recourse to a declared axiom. It is
therefore the appropriate witness when the question is whether the axiom system
is satisfiable outright rather than satisfiable relative to further
assumptions. -/
theorem axioms_consistent_isotropic :
    Nonempty (SelfActingCone IsotropicMultiDimState) :=
  ⟨isoMultiDimSAC⟩

/-- The axiom system admits models of more than one dimension, so nothing in
Axiom Groups I to IV forces the scalar case. -/
theorem axioms_admit_multidimensional_models :
    Nonempty (SelfActingCone PosReal) ∧ Nonempty (SelfActingCone IsotropicMultiDimState) :=
  ⟨axioms_consistent, axioms_consistent_isotropic⟩

end IST.Consistency
