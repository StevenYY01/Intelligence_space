# Checklist: verifying a mathematical paper

Tick in order. A layer that seems redundant with one already run is the one to
run, not the one to skip: in the case this came from, twelve kinds of check
were applied and every kind found something no other kind found.

## Layer 0 — the axioms
- [ ] a model exhibited, so the system is known consistent rather than untroubled
- [ ] every model constructed, none supplied by declaring that it satisfies the axioms
- [ ] the paper's own models formalised as defined, with the quantities the axioms force, and checked across the whole state space
- [ ] witnesses exhibited for each regime the paper discusses, not only a degenerate model
- [ ] a counter-model for each axiom, so independence is shown rather than assumed
- [ ] every axiom used by something, checked in the source as well as in any
      dependency graph: the graph alone gives false positives
- [ ] every headline result checked against the axioms it uses, in case it restates one
- [ ] each principal result's hypotheses exhibited together, in a case where the conclusion says something
- [ ] those hypotheses checked in each model the paper applies the result to
- [ ] the map of which axioms carry which results, written down
- [ ] combinations never assumed together tried, in case they exclude each other
- [ ] what the axioms do not establish, stated

## Layer 0b — what the document says about itself
- [ ] no check takes a comment as evidence
- [ ] every checkable claim a comment makes, checked against the artifact
- [ ] cross-references in comments checked against current numbering
- [ ] each number names one statement and one displayed equation; restatements carry the same title
- [ ] doc comments read against the declarations they precede

## Layer 1 — the equations
- [ ] every numbered equation extracted with its context
- [ ] everything recomputable recomputed, as a script that exits non-zero
- [ ] every hand-derived equation read against what it is derived from
- [ ] every equation read against its neighbours, not only against itself

## Layer 2 — the proofs
- [ ] every proof read with inferences written out and premises named
- [ ] longest proofs first
- [ ] each conclusion checked against the reason given, not only against truth

## Layer 3 — the numbers
- [ ] every numerical claim recomputed from the definitions, not by rerunning the original
- [ ] asymptotic claims checked at the parameters actually tabulated
- [ ] agreement to more places than the method supports treated as a warning

## Layer 4 — the references
- [ ] every entry checked element by element against the primary record
- [ ] every claim about a source checked against the source
- [ ] the names written beside each citation compared with the entry's authors, by a check
- [ ] every "X et al." without a bracket traced to an entry
- [ ] withdrawals and corrections checked

## Layer 5 — the scripts, and whether they can fail
- [ ] every script re-run as a set
- [ ] any that fails investigated before it is archived
- [ ] for each: can it exit non-zero at all, determined from its syntax tree
- [ ] every script named `verify_*` shown to be able to fail
- [ ] every script that only prints says so in its first docstring line
- [ ] checks, reports and process evidence in separate directories
- [ ] a negative control for each check: break the property, require failure
- [ ] each mutation falsifies the property rather than perturbing a parameter
- [ ] each mutation edits existing code rather than appending new code
- [ ] restoration verified by hash, never by eye
- [ ] a check with no control counted as unverified, not as passing
- [ ] each check timed, and any that will not run before a commit shortened
- [ ] shortening judged by whether the conclusion changes, not by the clock alone
- [ ] the thorough setting kept reachable behind a flag

## Layer 6 — the interpretive passages
- [ ] every passage that is not derivable marked as what it is
- [ ] passes that found nothing recorded as passes that found nothing

## The record
- [ ] what was checked, by what means, and what was found, written down
- [ ] what the audit does not establish, written down
