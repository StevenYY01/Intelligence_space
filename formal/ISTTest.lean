/-
  ISTTest.lean
  The root of the test library. `lake test` builds everything under ISTTest/,
  so a file that fails to compile is a failing test.

  The reports are here rather than at the top level because they are checks,
  not part of the development: a reader importing IST should not pay for them.
-/
import ISTTest.Reports
import ISTTest.StatementFreeze
