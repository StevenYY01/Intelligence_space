# Notes on this directory

`README.md` is the runbook, `CHECKLIST.md` the tick list, `EQUATION_AUDIT.md`
the record of what was checked in this paper.

`tools/` and `lean/` hold the parts that transfer to another project.
`tools/extract_equations.py` supersedes an earlier `extract.py` that was
hardcoded to this paper.

Four files were removed rather than kept:

**`extract.py`** was superseded by `tools/extract_equations.py`, which takes the
document as an argument.

**`classify.py`** applied mechanical rules to guess what each equation was. Its
guesses were replaced during the audit by judgements recorded in
`EQUATION_AUDIT.md`, and running it now would produce a classification that
contradicts that record.

**`equations.json`** was the extractor's output. It carried no version marker,
so a stale copy would have looked current. Regenerate it:

    python3 audit/tools/extract_equations.py paper/<paper>.docx --out /tmp/eq.json

**`dump_lean_stmts.sh`** named seven declarations, two of which were removed
during the audit and replaced. It would now fail on unknown constants. The
runbook says what it did; write it fresh against the current names when the
comparison is needed again.

`v46_derivation_audit.md` is kept: it records the derivation audit of an earlier
version, which is where the missing step in Theorem 2 was found.
