/-
  IST/GaugeTrilemma.lean
  Proposition 8.3 (Gauge Trilemma), paper v4.75, Section 8.6.

  The load-bearing half of the trilemma is an argument about positive
  homogeneity, formalised here. If the gauge is positively homogeneous and
  every state on some scaling-closed set is bounded by the critical
  capability, then the gauge vanishes identically on that set.

  Applied to the CMO cone with the face where the self-modelling norm is zero:
  isotropy (G1) makes the spectral radius a function of the gauge alone, so the
  CMO criticality condition (G2) says every state on that face has gauge below
  the critical capability; the face is closed under positive scaling, hence the
  gauge is zero there. A gauge vanishing on a face is not equivalent to the
  ambient norm, which is the first clause of (G3).

  The second clause of (G3) -- that the quasi-triangle constant is then
  unbounded -- is established numerically in ../verification/p4b.py and is not
  formalised.
-/
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

set_option relaxedAutoImplicit false

namespace IST.Gauge

variable {G : Type*}

/-- **Proposition 8.3, homogeneity step.** A non-negative, positively
homogeneous gauge that is bounded above on a set closed under positive scaling
vanishes identically on that set. -/
theorem gauge_eq_zero_of_bounded_on_scaling_closed
    (gauge : G → ℝ) (act : ℝ → G → G) (ic : ℝ) (S : Set G)
    (hom : ∀ a : ℝ, 0 < a → ∀ g, gauge (act a g) = a * gauge g)
    (closed : ∀ a : ℝ, 0 < a → ∀ g, g ∈ S → act a g ∈ S)
    (bdd : ∀ g, g ∈ S → gauge g < ic)
    (nonneg : ∀ g, 0 ≤ gauge g) :
    ∀ g, g ∈ S → gauge g = 0 := by
  intro g hg
  rcases eq_or_lt_of_le (nonneg g) with h | h
  · exact h.symm
  · exfalso
    have hic : 0 < ic := lt_of_le_of_lt (nonneg g) (bdd g hg)
    have hnum : (0 : ℝ) < ic + 1 := by linarith
    have hapos : 0 < (ic + 1) / gauge g := div_pos hnum h
    have hmem : act ((ic + 1) / gauge g) g ∈ S := closed _ hapos g hg
    have hval : gauge (act ((ic + 1) / gauge g) g) = ic + 1 := by
      rw [hom _ hapos g]
      field_simp
    have hlt := bdd _ hmem
    rw [hval] at hlt
    linarith

/-- **Proposition 8.3, contrapositive form.** If the gauge is positively
homogeneous and takes a strictly positive value somewhere on a scaling-closed
set, no finite bound holds on that set. This is the form used in the paper: the
CMO criticality condition cannot hold on a face where the gauge is not
identically zero. -/
theorem no_bound_of_pos_on_scaling_closed
    (gauge : G → ℝ) (act : ℝ → G → G) (S : Set G)
    (hom : ∀ a : ℝ, 0 < a → ∀ g, gauge (act a g) = a * gauge g)
    (closed : ∀ a : ℝ, 0 < a → ∀ g, g ∈ S → act a g ∈ S)
    {g : G} (hg : g ∈ S) (hpos : 0 < gauge g) :
    ∀ ic : ℝ, ∃ h, h ∈ S ∧ ic < gauge h := by
  intro ic
  have habs : (0 : ℝ) ≤ |ic| := abs_nonneg ic
  have hnum : (0 : ℝ) < |ic| + 1 := by linarith
  have hapos : 0 < (|ic| + 1) / gauge g := div_pos hnum hpos
  refine ⟨act ((|ic| + 1) / gauge g) g, closed _ hapos g hg, ?_⟩
  rw [hom _ hapos g]
  have hval : (|ic| + 1) / gauge g * gauge g = |ic| + 1 := by field_simp
  rw [hval]
  have : ic ≤ |ic| := le_abs_self ic
  linarith

end IST.Gauge
