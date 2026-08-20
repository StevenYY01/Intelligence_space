# verification/

Three kinds of file, in three places. The division exists because a script in
the wrong place is a claim in the wrong place.

## Here: checks

They assert, they exit non-zero when an assertion fails, and each has been
shown to fail by breaking the property it guards.

| file | what it checks | shown to fail by |
|---|---|---|
| `audit_arithmetic.py` | eleven equations recomputed from the definitions | falsifying a closed form; tightening a tolerance past the achievable |
| `window.py` | both conventions of the Section 10.3 tables, ten rows | changing an expected window by one |
| `make_figures.py` | the constants the figures rest on, and the figures themselves | changing the self-action exponent |
| `verify_cmo_gauge.py` | homogeneity, definiteness, the compensation law, and the growth of the quasi-triangle ratio | it was already failing; the exit status was the thing that had to be fixed |

Each runs in under two minutes. That is a requirement rather than a
coincidence: a check that takes longer will not run before a commit, and one
that does not run before a commit is a check in name only. `verify_cmo_gauge.py`
took seventeen minutes until its search was shortened from fifteen hundred
restarts to a hundred and twenty, which left every figure it reports agreeing to
five significant figures. Set `IST_THOROUGH=1` for the original counts.

Run them all:

    for f in verification/*.py; do python3 "$f" >/dev/null || echo "FAILED: $f"; done

## `reports/`: material, not guarantees

These print. They do not assert, they cannot fail, and their exit status
carries no information. Each says so in the first line of its own docstring.

Regenerating a table for a reader to compare against the paper is a useful
thing to do. Mistaking it for a check is not, which is why they are separated.

## `process/`: evidence from earlier revisions

Scripts pinned to definitions that have since changed. They are the record of
what was tried during the revisions that produced v4.6, and the derivation audit
that found the missing step in the proof of Theorem 2 was carried out with them.

They are not checks on the current paper. Their README explains, one kind at a
time, what each of their eleven current failures is and why none of them
concerns the current paper.

## How this directory came to be arranged this way

Six scripts collected failures, printed "N check(s) FAILED", and exited zero.
Seventeen failures were being reported and no caller could see any of them. The
scripts were all named `verify_something`.

None of the seventeen turned out to concern the current paper. That is a relief
and not an exoneration: had one been real, nothing here would have surfaced it.

The arrangement above is the response. A file's location and its name now say
what it is, and every check in this directory has been broken on purpose to
confirm it notices.
