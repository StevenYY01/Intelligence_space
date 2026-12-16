/-
  IST/MonotoneConvergence.lean
  Lemma 7.1(ii), paper v4.75, Section 7.1.

  Parts (i) and (iii) of Lemma 7.1 need only that the driven map is strictly
  increasing, and are proved in MonotoneDynamics without any continuity or
  differentiability assumption. Part (ii) is the one place where continuity
  enters: a monotone bounded orbit converges, and the limit is fixed only
  because the map is continuous there.

  The two hypotheses are separated deliberately, so that the boundary between
  the order-theoretic content of the lemma and its analytic content is visible
  in the statement rather than buried in a proof.
-/
import IST.MonotoneDynamics
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Topology.Order.MonotoneConvergence

set_option relaxedAutoImplicit false

namespace IST.Driven

open Filter Topology

/-- **Lemma 7.1(ii).** A bounded increasing orbit converges. -/
theorem tendsto_of_monotone_bounded (x : ℕ → ℝ) (B : ℝ)
    (hmono : Monotone x) (hbdd : ∀ n, x n ≤ B) :
    ∃ L : ℝ, Tendsto x atTop (nhds L) := by
  have hb : BddAbove (Set.range x) := ⟨B, by rintro _ ⟨n, rfl⟩; exact hbdd n⟩
  exact ⟨_, tendsto_atTop_ciSup hmono hb⟩

/-- The limit of a convergent orbit is a fixed point of the driven map,
provided the map is continuous at the limit. This is where continuity is
needed; the order-theoretic parts of Lemma 7.1 do not use it. -/
theorem limit_is_fixed (rho : ℝ → ℝ) (eps : ℝ) (x : ℕ → ℝ) (L : ℝ)
    (hrec : ∀ n, x (n + 1) = drivenMap rho eps (x n))
    (hcont : ContinuousAt (drivenMap rho eps) L)
    (hlim : Tendsto x atTop (nhds L)) :
    drivenMap rho eps L = L := by
  have h1 : Tendsto (fun n => drivenMap rho eps (x n)) atTop
      (nhds (drivenMap rho eps L)) := hcont.tendsto.comp hlim
  have h2 : Tendsto (fun n => x (n + 1)) atTop (nhds L) :=
    hlim.comp (tendsto_add_atTop_nat 1)
  have heq : (fun n => drivenMap rho eps (x n)) = fun n => x (n + 1) := by
    funext n; exact (hrec n).symm
  rw [heq] at h1
  exact tendsto_nhds_unique h1 h2

/-- **Lemma 7.1(ii), assembled.** A bounded increasing orbit converges to a
fixed point of the driven map. -/
theorem bounded_orbit_tendsto_fixed_point
    (rho : ℝ → ℝ) (eps : ℝ) (x : ℕ → ℝ) (B : ℝ)
    (hrec : ∀ n, x (n + 1) = drivenMap rho eps (x n))
    (hmono : Monotone x) (hbdd : ∀ n, x n ≤ B)
    (hcont : Continuous (drivenMap rho eps)) :
    ∃ L : ℝ, Tendsto x atTop (nhds L) ∧ drivenMap rho eps L = L := by
  obtain ⟨L, hL⟩ := tendsto_of_monotone_bounded x B hmono hbdd
  exact ⟨L, hL, limit_is_fixed rho eps x L hrec hcont.continuousAt hL⟩

end IST.Driven
