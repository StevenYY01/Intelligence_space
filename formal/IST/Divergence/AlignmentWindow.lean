/-
  IST/Divergence/AlignmentWindow.lean
  Equation (B.9): the closed-form bound on the alignment window.

  What is proved here is the paper's claim rather than a weaker one. The
  earlier declaration `alignment_window_bound_finite` asserted the existence
  of a natural number no smaller than a certain real expression, which is the
  Archimedean property and holds whatever the expression is; it mentioned
  neither comparability nor the orbit. The theorem below says that past the
  bound the comparability really is beneath the threshold.

  Two hypotheses carry the content and both are conditions on the situation
  rather than on the model. The system must enter supercriticality above unit
  capability, so that `log (ic * (1 + eps0))` is positive; in the power-law
  model of Section 9.1 the critical capability is one and this holds for every
  positive excess. And the initial comparability must exceed the threshold, so
  that the numerator is positive; when it does not, comparability is already
  beneath the threshold at the moment of crossing and the window is zero rather
  than short, which is what Section 10.3 finds at low drive once the observer's
  level is derived rather than assumed.
-/
import IST.Divergence.PropB2

set_option relaxedAutoImplicit false

namespace IST.Divergence

open Real

/-- The orbit norm after `n` steps of undriven power-law self-action, starting
from the supercritical entry norm `ic * (1 + eps0)`. The whole entry norm is
the base: the recursion is `x (n+1) = x n ^ (1 + alpha)`, so `x n` is the entry
norm raised to `(1 + alpha) ^ n`. -/
noncomputable def agiNorm (ic eps0 alpha : ℝ) (n : ℕ) : ℝ :=
  (ic * (1 + eps0)) ^ ((1 + alpha) ^ (n : ℝ))

/-- Comparability from the observer to the system at step `n`, in the power-law
comparability structure `phi r = r ^ beta` of Proposition B.2. -/
noncomputable def comparability (C₀ iH beta ic eps0 alpha : ℝ) (n : ℕ) : ℝ :=
  C₀ * (iH / agiNorm ic eps0 alpha n) ^ beta

/-- The bound of Equation (B.9), as a real number. -/
noncomputable def windowBound (C₀ iH beta θ ic eps0 alpha : ℝ) : ℝ :=
  Real.log ((beta * Real.log iH - Real.log θ + Real.log C₀) /
            (beta * Real.log (ic * (1 + eps0)))) / Real.log (1 + alpha)

/-- **Equation (B.9).** Past the bound, comparability is beneath the threshold.

The proof is the chain of equivalences the paper's own intermediate step
records, run in the direction that produces the conclusion from the bound. -/
theorem comparability_lt_of_gt_windowBound
    (C₀ iH beta θ ic eps0 alpha : ℝ)
    (hC : 0 < C₀) (hiH : 0 < iH) (hbeta : 0 < beta) (hθ : 0 < θ)
    (halpha : 0 < alpha)
    (hentry : 1 < ic * (1 + eps0))
    (hnum : 0 < beta * Real.log iH - Real.log θ + Real.log C₀)
    (n : ℕ)
    (hn : windowBound C₀ iH beta θ ic eps0 alpha < (n : ℝ)) :
    comparability C₀ iH beta ic eps0 alpha n < θ := by
  have hlogX : 0 < Real.log (ic * (1 + eps0)) := Real.log_pos hentry
  have hbl : 0 < beta * Real.log (ic * (1 + eps0)) := mul_pos hbeta hlogX
  have hlogA : 0 < Real.log (1 + alpha) := Real.log_pos (by linarith)
  set A := beta * Real.log iH - Real.log θ + Real.log C₀ with hA
  set L := beta * Real.log (ic * (1 + eps0)) with hL
  set X := ic * (1 + eps0) with hX
  have hXpos : 0 < X := lt_trans zero_lt_one hentry
  -- from the bound to an inequality between (1+alpha)^n and A / L
  have hratio : 0 < A / L := div_pos hnum hbl
  have hstep : A / L < (1 + alpha) ^ (n : ℝ) := by
    have h1 : Real.log (A / L) < (n : ℝ) * Real.log (1 + alpha) := by
      have := (div_lt_iff₀ hlogA).mp hn
      simpa [windowBound, hA, hL] using this
    have h2 : Real.log (A / L) < Real.log ((1 + alpha) ^ (n : ℝ)) := by
      rwa [Real.log_rpow (by linarith : (0:ℝ) < 1 + alpha)]
    exact (Real.log_lt_log_iff hratio
      (Real.rpow_pos_of_pos (by linarith : (0:ℝ) < 1 + alpha) _)).mp h2
  -- hence beta * log (agiNorm) exceeds A
  have hlogOrbit : Real.log (agiNorm ic eps0 alpha n) =
      (1 + alpha) ^ (n : ℝ) * Real.log X := by
    unfold agiNorm
    rw [Real.log_rpow hXpos]
  have hbig : A < beta * Real.log (agiNorm ic eps0 alpha n) := by
    rw [hlogOrbit]
    have := (div_lt_iff₀ hbl).mp hstep
    nlinarith [hbl, hstep, hlogX, hbeta]
  -- unwind to the comparability statement
  have horbit_pos : 0 < agiNorm ic eps0 alpha n :=
    Real.rpow_pos_of_pos hXpos _
  have hquot_pos : 0 < iH / agiNorm ic eps0 alpha n := div_pos hiH horbit_pos
  have hlog_comp : Real.log (comparability C₀ iH beta ic eps0 alpha n) < Real.log θ := by
    unfold comparability
    rw [Real.log_mul (ne_of_gt hC) (ne_of_gt (Real.rpow_pos_of_pos hquot_pos beta)),
        Real.log_rpow hquot_pos, Real.log_div (ne_of_gt hiH) (ne_of_gt horbit_pos)]
    have : A < beta * Real.log (agiNorm ic eps0 alpha n) := hbig
    rw [hA] at this
    linarith
  have hcomp_pos : 0 < comparability C₀ iH beta ic eps0 alpha n :=
    mul_pos hC (Real.rpow_pos_of_pos hquot_pos beta)
  exact (Real.log_lt_log_iff hcomp_pos hθ).mp hlog_comp

/-- **Proposition B.2, the alignment window is finite.** Some step exists past
which comparability stays beneath the threshold, and every later step keeps it
there. Unlike the statement this replaces, the conclusion is about
comparability rather than about the existence of a large natural number. -/
theorem alignment_window_finite
    (C₀ iH beta θ ic eps0 alpha : ℝ)
    (hC : 0 < C₀) (hiH : 0 < iH) (hbeta : 0 < beta) (hθ : 0 < θ)
    (halpha : 0 < alpha)
    (hentry : 1 < ic * (1 + eps0))
    (hnum : 0 < beta * Real.log iH - Real.log θ + Real.log C₀) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      comparability C₀ iH beta ic eps0 alpha n < θ := by
  obtain ⟨N, hN⟩ := exists_nat_gt (windowBound C₀ iH beta θ ic eps0 alpha)
  refine ⟨N, fun n hn => ?_⟩
  exact comparability_lt_of_gt_windowBound C₀ iH beta θ ic eps0 alpha
    hC hiH hbeta hθ halpha hentry hnum n
    (lt_of_lt_of_le hN (Nat.cast_le.mpr hn))

end IST.Divergence
