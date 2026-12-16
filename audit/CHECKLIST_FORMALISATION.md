# Checklist: auditing a formalisation against its paper

An extension. Run the layers of `CHECKLIST_PAPER.md` as well; most of what goes
wrong is in the paper and is invisible to everything below.

## Layer F1 — the artifact
- [ ] project builds
- [ ] no incomplete proofs, asked of the environment not the source
- [ ] no `native_decide`, `partial def`, `@[implemented_by]`, or unsafe declarations
- [ ] `lake lint` configured and run, and every finding followed or explained
- [ ] `lake test` configured, with the pinned reports as tests
- [ ] compilation-unit count recorded, floor asserted in CI
- [ ] root module imports every source file, checked by counting

## Layer F2 — the correspondence
- [ ] every declaration name in the paper resolves
- [ ] every name in the documentation resolves
- [ ] the two compared in both directions, asymmetry encoded
- [ ] floor on the number of names seen, so a check that stops looking fails
- [ ] no exception handler swallows a failure to read the paper

## Layer F3 — the declarations
- [ ] axiom footprints pinned with guarded assertions
- [ ] signatures pinned in full, including instance binders
- [ ] unused-hypothesis linting enabled
- [ ] each unused hypothesis traced: is an axiom stated more widely than needed?
- [ ] proof terms read for every declaration named after a numbered result

## Layer F4 — grounding
- [ ] dependency edges read from elaborated terms, not annotations
- [ ] each cited declaration classified: direct, bridged, or deliberately abstract
- [ ] bridges tested by shared object, not by reachability
- [ ] the curated abstract list reviewed entry by entry, not only written
- [ ] bridge equations named in the audit, and a missing one treated as a failure

## Layer F5 — the blueprint, if there is one
- [ ] every `\lean{}` target resolves
- [ ] every `\leanok` matches a declaration actually free of incomplete proofs
- [ ] coverage both ways: every numbered result has a node, every node has a result
- [ ] `\uses` annotations compared against the edges read from proof terms
- [ ] an annotation that understates a real dependency treated as a failure
- [ ] the informal statement read against the formal one
- [ ] Layer F4 still run: `\uses` records belief, the extracted graph records fact

## Layer F6 — whether results apply and assumptions are true
- [ ] each principal result's hypotheses exhibited together, as a pinned theorem
- [ ] the hypotheses checked in each model the paper applies the result to
- [ ] declared axioms held to an allowlist that fails the build
- [ ] every axiom asserting that a concrete object satisfies a structure proved, or the model withdrawn
- [ ] every predicate a result is conditional on instantiated by some model
- [ ] the paper's axioms compared one by one with the fields of the encoding
- [ ] each formal result checked to be as general as the paper's use of it

## Negative controls
- [ ] a control for each of: sorry, unsafe, axioms, signatures, names, reader, grounding, lint, build floor, imports, axiom allowlist
- [ ] each mutation edits an existing declaration, never appends one
- [ ] mutations target leaf modules, so a rebuild is seconds not minutes
- [ ] restoration verified by hash
- [ ] controls timed; the cheap ones run first so failures surface early
- [ ] a control that fails to catch investigated as a possible fault in the control

## Where the paper checklist still applies
- [ ] Layer 0: the formalisation makes consistency and independence checkable as code, not optional
- [ ] Layer 5: a formal development does not exempt the numerical scripts from being re-run
