/-
  IST/Separation.lean
  Proposition B.1b, the part that follows without a summability argument.

  B.1b(i) asserts that under Axiom III.3b the logarithmic separation between
  two supercritical orbits converges to a finite limit. That statement needs an
  integral comparison: the separation obeys Delta_{n+1} = Delta_n (1 + Lambda'),
  and boundedness requires the sum of Lambda' along the orbit to converge, which
  the paper establishes by comparing that sum with the integral of
  Lambda'/Lambda. Formalising it would mean carrying an infinite product and its
  convergence criterion into Lean.

  What follows without that machinery is the per-step statement: the increment
  of the separation tends to zero. Each orbit's logarithmic increment tends to
  the same saturation value by Proposition B.0b, so their difference vanishes.
  This is strictly weaker than boundedness -- a sequence whose increments tend
  to zero may still diverge, as the harmonic series shows -- and it is labelled
  as such here and in the paper. It is recorded because it isolates exactly
  which step of B.1b(i) rests on the summability argument: not the vanishing of
  the increment, which is elementary, but the passage from that to a finite
  limit.
-/
import IST.SaturatingRegime

set_option relaxedAutoImplicit false

namespace IST.Driven

open Filter

/-- **Proposition B.1b, per-step form.** Under saturation the logarithmic
separation between two supercritical orbits has increments tending to zero. -/
theorem separation_increment_tendsto_zero
    (rho : ℝ → ℝ) (x y : ℕ → ℝ) (lmax : ℝ)
    (hrecx : ∀ n, x (n + 1) = rho (x n) * x n)
    (hrecy : ∀ n, y (n + 1) = rho (y n) * y n)
    (hposx : ∀ n, 0 < x n) (hposy : ∀ n, 0 < y n)
    (hrhox : ∀ n, 0 < rho (x n)) (hrhoy : ∀ n, 0 < rho (y n))
    (hsat : Tendsto (fun z => Real.log (rho z)) atTop (nhds lmax))
    (hdivx : Tendsto x atTop atTop) (hdivy : Tendsto y atTop atTop) :
    Tendsto
      (fun n => (Real.log (x (n + 1)) - Real.log (y (n + 1)))
              - (Real.log (x n) - Real.log (y n)))
      atTop (nhds 0) := by
  have hx := log_increment_tendsto_lambda_max rho x lmax hrecx hposx hrhox hsat hdivx
  have hy := log_increment_tendsto_lambda_max rho y lmax hrecy hposy hrhoy hsat hdivy
  have hdiff := hx.sub hy
  rw [sub_self] at hdiff
  refine hdiff.congr ?_
  intro n
  ring

/-- The separation itself, in logarithmic coordinates. -/
noncomputable def logSeparation (x y : ℕ → ℝ) (n : ℕ) : ℝ :=
  Real.log (x n) - Real.log (y n)

/-- Restatement in terms of `logSeparation`. Note what this does *not* say: the
separation need not converge. Only its increments do. -/
theorem logSeparation_increment_tendsto_zero
    (rho : ℝ → ℝ) (x y : ℕ → ℝ) (lmax : ℝ)
    (hrecx : ∀ n, x (n + 1) = rho (x n) * x n)
    (hrecy : ∀ n, y (n + 1) = rho (y n) * y n)
    (hposx : ∀ n, 0 < x n) (hposy : ∀ n, 0 < y n)
    (hrhox : ∀ n, 0 < rho (x n)) (hrhoy : ∀ n, 0 < rho (y n))
    (hsat : Tendsto (fun z => Real.log (rho z)) atTop (nhds lmax))
    (hdivx : Tendsto x atTop atTop) (hdivy : Tendsto y atTop atTop) :
    Tendsto (fun n => logSeparation x y (n + 1) - logSeparation x y n)
      atTop (nhds 0) := by
  unfold logSeparation
  exact separation_increment_tendsto_zero rho x y lmax hrecx hrecy
    hposx hposy hrhox hrhoy hsat hdivx hdivy

end IST.Driven
