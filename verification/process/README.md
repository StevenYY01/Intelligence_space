# Evidence from earlier revisions

These scripts were written during the revisions that produced v4.6 and are kept
because they are the record of what was tried and what was found. The derivation
audit that discovered the missing step in the proof of Theorem 2 was carried out
with them.

**They are not checks on the current paper and must not be treated as such.**
Each is pinned to definitions that have since changed, and running them now
reports failures that are artefacts of that change rather than findings.

They were moved here after a negative control revealed that all seven collected
failures, printed the word FAILED, and then exited zero. Eleven failures were
being reported and nobody knew, because no caller could see them. Every one was
examined; none concerned the current paper. They fall into four kinds:

**Expected values copied from an earlier model (five).** `verify_block_e.py`
asserts that the upper fixed point at a drive of five hundredths is 0.8909; the
current model gives 0.947214. `verify_block_e2.py`, whose docstring calls itself
a corrected verification of the same block, exists precisely because these were
wrong, and the superseded file was never removed.

**Limits asserted against finite approximations (three).** The fixed points
approach the ceiling at a square-root rate, so a scan that stops at a finite
drive leaves a residual of the order of five thousandths. `verify_block_e2.py`
even computes the constant of that rate, 1.3334, and reports failure anyway,
because the assertion asks for the limit rather than for the rate.

**A branch of the axiom system that was not taken (two).** `verify_branch.py`
weighs the consequences of branching Axiom III.2. The branch was settled, and
its assertions describe an alternative that no longer exists.

**An assertion applied to the wrong family (one).** `verify_block_e.py` asks
whether more than two fixed points occur, and runs the question on the power-law
family, where exactly two always do. The question belongs to the staircase
family.

The exit status of each has been corrected, so a caller can now see the
failures. They are left failing rather than silenced, because silencing them
would make these files look like passing checks on the current paper, which is
what went wrong the first time.
