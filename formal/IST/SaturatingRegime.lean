/-
  IST/SaturatingRegime.lean
  Proposition B.0b (Growth Under Saturation), paper v4.75, Appendix B.

  Under Axiom III.3b the instantaneous growth rate tends to a finite limit.
  The logarithmic increment of an undriven orbit is exactly the logarithm of
  the spectral radius at the current state, so once the orbit diverges the
  increments converge to that limit: growth is exponential at rate lambda_max,
  not super-exponential. Proposition B.0 therefore fails in this regime.

  The first part states this for sequences on the reals. The second states it
  for every self-acting cone in the saturating regime (`IST.SaturatingRegime`,
  Axiom III.3b): Proposition B.0b itself, and the failure of the conclusion of
  Proposition B.0, which shows that B.0's regime hypothesis is necessary.
-/
import IST.MonotoneDynamics
import IST.Cascade.Stage2
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Order.Filter.Basic
import Mathlib.Topology.Order.Basic

set_option relaxedAutoImplicit false

namespace IST.Driven

open Filter Topology

/-- The logarithmic increment of an undriven orbit is the logarithm of the
spectral radius at the current state. -/
theorem log_increment_eq (rho : ℝ → ℝ) (x : ℕ → ℝ)
    (hrec : ∀ n, x (n + 1) = rho (x n) * x n)
    (hpos : ∀ n, 0 < x n) (hrho : ∀ n, 0 < rho (x n)) (n : ℕ) :
    Real.log (x (n + 1)) - Real.log (x n) = Real.log (rho (x n)) := by
  rw [hrec n, Real.log_mul (ne_of_gt (hrho n)) (ne_of_gt (hpos n))]
  ring

/-- **Proposition B.0b.** If the growth rate tends to a finite limit at
infinity and the orbit diverges, the logarithmic increments converge to that
limit: the orbit grows exponentially at rate `lmax`. -/
theorem log_increment_tendsto_lambda_max
    (rho : ℝ → ℝ) (x : ℕ → ℝ) (lmax : ℝ)
    (hrec : ∀ n, x (n + 1) = rho (x n) * x n)
    (hpos : ∀ n, 0 < x n) (hrho : ∀ n, 0 < rho (x n))
    (hsat : Tendsto (fun y => Real.log (rho y)) atTop (nhds lmax))
    (hdiv : Tendsto x atTop atTop) :
    Tendsto (fun n => Real.log (x (n + 1)) - Real.log (x n)) atTop (nhds lmax) := by
  have hcomp : Tendsto (fun n => Real.log (rho (x n))) atTop (nhds lmax) :=
    hsat.comp hdiv
  have heq : (fun n => Real.log (x (n + 1)) - Real.log (x n))
           = (fun n => Real.log (rho (x n))) := by
    funext n
    exact log_increment_eq rho x hrec hpos hrho n
  rw [heq]
  exact hcomp

/-- Quantitative form: beyond some step the logarithmic increment stays below
any margin above the limit, so the orbit is eventually dominated by a geometric
sequence. This is what fails under Axiom III.3a, where the increments diverge. -/
theorem eventually_log_increment_lt
    (rho : ℝ → ℝ) (x : ℕ → ℝ) (lmax : ℝ)
    (hrec : ∀ n, x (n + 1) = rho (x n) * x n)
    (hpos : ∀ n, 0 < x n) (hrho : ∀ n, 0 < rho (x n))
    (hsat : Tendsto (fun y => Real.log (rho y)) atTop (nhds lmax))
    (hdiv : Tendsto x atTop atTop)
    {eps : ℝ} (heps : 0 < eps) :
    ∀ᶠ n in atTop, Real.log (x (n + 1)) - Real.log (x n) < lmax + eps := by
  have h := log_increment_tendsto_lambda_max rho x lmax hrec hpos hrho hsat hdiv
  exact h.eventually_lt_const (by linarith)

end IST.Driven

namespace IST

open Filter

/-- **Proposition B.0b, for every self-acting cone in the saturating regime.**
The logarithmic increments of a supercritical orbit converge to the saturation
value `lambdaMax`: the orbit grows exponentially at that rate. -/
theorem prop_B0b {I : Type*} [SelfActingCone I] [s : SaturatingRegime I]
    (i : I) (h_sup : isSupercritical i) :
    Tendsto (fun n => Real.log (orbitNorm i (n + 1)) - Real.log (orbitNorm i n))
      atTop (nhds s.lambdaMax) := by
  have hpos : ∀ k, orbitNorm i k > 0 := fun k =>
    lt_trans (AxiomGroupIII.critThreshold_pos (I := I))
      (Cascade.orbit_stays_supercritical i h_sup k)
  have hrho : ∀ k, rho_n i k > 0 := fun k =>
    lt_trans one_pos (Cascade.rho_n_gt_one i h_sup k)
  have heq : (fun n => Real.log (orbitNorm i (n + 1)) - Real.log (orbitNorm i n))
      = fun n => Real.log (rho_n i n) := by
    funext n
    rw [orbitNorm_step, Real.log_mul (ne_of_gt (hrho n)) (ne_of_gt (hpos n))]
    ring
  rw [heq, Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨R, hR⟩ := s.growthRate_near ε hε
  obtain ⟨N, hN⟩ := eventually_atTop.1
    ((Cascade.orbitNorm_tendsto_atTop i h_sup).eventually_gt_atTop R)
  refine ⟨N, fun n hn => ?_⟩
  have hlow : s.lambdaMax - ε < Real.log (rho_n i n) := hR (orbit i n) (hN n hn)
  have hhigh : Real.log (rho_n i n) < s.lambdaMax := s.growthRate_lt (orbit i n)
  rw [Real.dist_eq, abs_sub_lt_iff]
  constructor <;> linarith

/-- In the saturating regime a supercritical orbit is dominated by a geometric
sequence: its norm stays below `c ^ n` eventually, for `c` twice the
exponential of the saturation value. -/
theorem orbitNorm_eventually_lt_geometric {I : Type*} [SelfActingCone I]
    [s : SaturatingRegime I] (i : I) (h_sup : isSupercritical i) :
    ∃ c : ℝ, c > 1 ∧ ∀ᶠ n in atTop, orbitNorm i n < c ^ n := by
  have hpos : ∀ k, orbitNorm i k > 0 := fun k =>
    lt_trans (AxiomGroupIII.critThreshold_pos (I := I))
      (Cascade.orbit_stays_supercritical i h_sup k)
  have hrho : ∀ k, rho_n i k > 0 := fun k =>
    lt_trans one_pos (Cascade.rho_n_gt_one i h_sup k)
  have hstep : ∀ n, orbitNorm i (n + 1) ≤ Real.exp s.lambdaMax * orbitNorm i n := by
    intro n
    rw [orbitNorm_step]
    have hlt : rho_n i n < Real.exp s.lambdaMax := by
      have hl : Real.log (rho_n i n) < s.lambdaMax := s.growthRate_lt (orbit i n)
      calc rho_n i n = Real.exp (Real.log (rho_n i n)) := (Real.exp_log (hrho n)).symm
        _ < Real.exp s.lambdaMax := Real.exp_lt_exp.mpr hl
    exact mul_le_mul_of_nonneg_right (le_of_lt hlt) (le_of_lt (hpos n))
  have hbound : ∀ n, orbitNorm i n ≤ orbitNorm i 0 * Real.exp s.lambdaMax ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      calc orbitNorm i (n + 1) ≤ Real.exp s.lambdaMax * orbitNorm i n := hstep n
        _ ≤ Real.exp s.lambdaMax * (orbitNorm i 0 * Real.exp s.lambdaMax ^ n) :=
          mul_le_mul_of_nonneg_left ih (le_of_lt (Real.exp_pos _))
        _ = orbitNorm i 0 * Real.exp s.lambdaMax ^ (n + 1) := by ring
  have hL : s.lambdaMax > 0 :=
    lt_trans (Real.log_pos (Cascade.rho_n_gt_one i h_sup 0)) (s.growthRate_lt (orbit i 0))
  have hexp : Real.exp s.lambdaMax > 1 := Real.one_lt_exp_iff.mpr hL
  refine ⟨2 * Real.exp s.lambdaMax, by linarith, ?_⟩
  have h2 : Tendsto (fun n : ℕ => (2 : ℝ) ^ n) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  filter_upwards [h2.eventually_gt_atTop (orbitNorm i 0)] with n hn
  calc orbitNorm i n ≤ orbitNorm i 0 * Real.exp s.lambdaMax ^ n := hbound n
    _ < 2 ^ n * Real.exp s.lambdaMax ^ n :=
      mul_lt_mul_of_pos_right hn (pow_pos (Real.exp_pos _) n)
    _ = (2 * Real.exp s.lambdaMax) ^ n := (mul_pow 2 _ n).symm

/-- **Proposition B.0 fails in the saturating regime.** No supercritical orbit
of a cone in the saturating regime grows super-exponentially. Proposition B.0
assumes the unbounded regime, and this shows the assumption is necessary: with
the saturating model of `IST.ConcreteModels.SaturatingModel` it is a
counterexample to Proposition B.0 with that hypothesis dropped. -/
theorem prop_B0_fails_saturating {I : Type*} [SelfActingCone I]
    [SaturatingRegime I] (i : I) (h_sup : isSupercritical i) :
    ¬ SuperExponentialGrowth (orbitNorm i) := by
  intro hS
  obtain ⟨c, hc, hev⟩ := orbitNorm_eventually_lt_geometric i h_sup
  obtain ⟨N, hN⟩ := hS c hc
  obtain ⟨M, hM⟩ := eventually_atTop.1 hev
  have h1 := hN (max N M + 1) (by omega)
  have h2 := hM (max N M + 1) (by omega)
  linarith

end IST

