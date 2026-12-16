/-
  IST/Divergence/PropB2.lean
  Proposition B.2: Finite Alignment Window Bound

  No declarations remain here. The bound of Appendix B.2 and the finiteness of
  the alignment window are proved in `IST/Divergence/AlignmentWindow.lean`
  (`comparability_lt_of_gt_windowBound`, `alignment_window_finite`). This module
  is kept as the record of what stood here and why it was removed.

  Until v4.75 this header listed three equations as verified here and described
  them in an earlier numbering, one of them with the inverted fraction that
  Appendix B.2 once printed. A module whose header claims verification and
  which contains no declaration is now caught by
  `audit/tools/equation_coverage.py`, which requires every equation a module
  cites to be listed against a declaration of that module.
-/
import IST.Divergence.PropB1

namespace IST.Divergence

/-
  Two declarations that stood here have been removed and replaced by
  `IST/Divergence/AlignmentWindow.lean`.

  `comparability_decay_powerlaw` placed the critical capability outside the
  exponent, as `ic * (1 + eps0) ^ ((1 + alpha) ^ n)`. The comparability bound
  of Appendix B.2 has the whole entry norm as the base, `(ic * (1 + eps0)) ^ ((1 +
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
