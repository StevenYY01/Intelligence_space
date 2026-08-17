/-
  IST/SaturatingRegime.lean
  Proposition B.0b (Growth Under Saturation), paper v4.7, Appendix B.

  Under Axiom III.3b the instantaneous growth rate tends to a finite limit.
  The logarithmic increment of an undriven orbit is exactly the logarithm of
  the spectral radius at the current state, so once the orbit diverges the
  increments converge to that limit: growth is exponential at rate lambda_max,
  not super-exponential. Proposition B.0 therefore fails in this regime.
-/
import IST.MonotoneDynamics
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
