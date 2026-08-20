# Audit checklist

Tick these, in order. A layer that seems redundant with one already run is the
one to run, not the one to skip: in the case this came from, twelve kinds of
check were applied and every kind found something no other kind found.

## Layer 1 — the artifact
- [ ] project builds with no incomplete proofs
- [ ] compilation-unit count recorded, floor asserted in CI
- [ ] root module imports every source file, checked by counting

## Layer 2 — the correspondence
- [ ] every declaration name in the paper resolves
- [ ] every name in the documentation resolves
- [ ] the two compared in both directions, asymmetry encoded
- [ ] **floor on the number of names seen**, so a check that stops looking fails
- [ ] no exception handler swallows a failure to read the paper

## Layer 3 — the declarations
- [ ] axiom footprints pinned with guarded assertions
- [ ] signatures pinned in full, including instance binders
- [ ] unused-hypothesis linting enabled
- [ ] proof terms read for every declaration named after a numbered result

## Layer 4 — grounding
- [ ] dependency edges read from elaborated terms, not annotations
- [ ] each cited declaration classified: direct, bridged, or deliberately abstract
- [ ] bridges tested by shared object, **not by reachability**
- [ ] the curated abstract list reviewed entry by entry, not only written

## Layer 5 — the equations
- [ ] every numbered equation extracted with its context
- [ ] everything recomputable recomputed, as a script that exits non-zero
- [ ] every equation claiming a formal counterpart placed beside its elaborated statement
- [ ] quantifiers, hypotheses and conclusions compared, not names
- [ ] the rest read against their own surroundings

## Layer 5b — the verification scripts
- [ ] every script in the verification directory re-run as a set
- [ ] any that fails investigated before it is archived
- [ ] no two sections of one script assert incompatible things
- [ ] each script's assertion checked against what the paper claims, not against what seems plausible

## Layer 6 — the prose
- [ ] every proof read with inferences written out and premises named
- [ ] longest proofs first
- [ ] each conclusion checked against the reason given, not only against truth

## The record
- [ ] what was checked, by what means, and what was found, written down
- [ ] what the audit does not establish, written down
- [ ] passes that found nothing recorded as passes that found nothing
