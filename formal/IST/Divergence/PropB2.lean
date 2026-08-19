/-
  IST/Divergence/PropB2.lean
  Proposition B.2: Finite Alignment Window Bound

  Power-law model specific bound on the alignment window duration.

  Dependencies: PropB1, Invisibility (Prop 6.1)
  Level: C (concrete model computation)

  Eqs verified: (B.9), (B.10), (B.11)

  B.9:  Comparability ratio decays as power law:
        <<i_H, i_AGI^n>> / <<i_AGI^n, i_H>> <= C_0 * R_n^{-beta}
  B.10: Using Prop B.1, R_n = (1+epsilon_0)^{(1+alpha)^n}, so the
        decay bound is C_0 * (iH_norm / (ic * (1+eps)^{(1+alpha)^n}))^beta,
        which is doubly exponential decay in n.
  B.11: Alignment window bound:
        Delta_t <= (beta * ln(iH_norm/ic) - ln(theta) + ln(C_0)) / ln(1+alpha)
-/
import IST.Divergence.PropB1

namespace IST.Divergence

/-
  Two declarations that stood here have been removed and replaced by
  `IST/Divergence/AlignmentWindow.lean`.

  `comparability_decay_powerlaw` placed the critical capability outside the
  exponent, as `ic * (1 + eps0) ^ ((1 + alpha) ^ n)`. Equation (B.10) of the
  paper has the whole entry norm as the base, `(ic * (1 + eps0)) ^ ((1 +
  alpha) ^ n)`, which is what the recursion `x (n+1) = x n ^ (1 + alpha)`
  gives. The two agree when the critical capability is one, which is the case
  in the power-law model of Section 9.1 and is why the discrepancy went
  unnoticed.

  `alignment_window_bound_finite` concluded that some natural number is at
  least a certain real expression. That is the Archimedean property and holds
  whatever the expression is; the statement mentioned neither comparability
  nor the orbit, and five of its seven hypotheses were unused. It was listed
  in the paper's correspondence appendix as establishing that the alignment
  window is finite, which it did not.

  Both are superseded by `comparability_lt_of_gt_windowBound` and
  `alignment_window_finite`, which use the correct exponent and conclude about
  comparability.
-/

end IST.Divergence
