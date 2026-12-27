# Roadmap after v4.74

## What v4.75 changed

A check that a result *applies*, not only that it is proved. Recorded as Layer
F6 of `FORMALISATION.md` and as a Layer 0 question in `VERIFYING_A_PAPER.md`.

- The multi-dimensional model's seven declared axioms are gone. Two are refuted
  by theorems; the model is replaced by a generative one in which every axiom is
  proved. Three declared axioms remain in the development, all in the matrix
  model and used by no cited result, and the environment check holds them to an
  allowlist.
- Axiom II.2 is a field of the encoding, with a default proof.
- The drive is part of the encoding (`IST/DrivenCone.lean`). The scalar
  reduction is proved at every non-negative drive, not only at zero, and the
  dependency audit accepts only the named bridge equations as bridges.
- `IST/NonVacuity.lean` instantiates isotropy in three models, exhibits the
  hypotheses of Theorem 3, Theorem 4 and Propositions 6.1 and D.1 together, and
  proves that Theorem 3's hypothesis fails in the isotropic and scalar models.
- Proposition 9.5 (numbered 9.2 until v4.75) stated the critical drive as two
  twenty-sevenths; it is four.
- The isotropic sector of the model of Section 9.3, formalised exactly as the
  paper defines it, violates Axiom III.2 across dimension counts for every
  exponent in (0, 1). Proposition 9.3 is corrected; the fixed-dimension
  instance that had stood as its witness is identified as a different model.
- In the scalar model the alignment window does not close; Section 10.3 now
  says its finite windows assume Theorem 3's hypothesis.
- Two proposition numbers each named two results, and Appendix F restated a
  superseded Proposition 8.2 that the proof of Theorem 5 relied on. A
  numbering check in `tools/checkrefs.py` found all three.
- The Word readers matched tab and table elements as text, and joined runs
  across the whole document; both are fixed, and four cited names that had been
  split across runs are now read.
- Figure 6 is rendered in Times New Roman, the paper's typeface.
- The control for unsafe declarations marked a definition that others use, so
  the build failed before the check ran, and its pattern accepted "invalid" and
  counted the compile error as a catch. It now marks a definition nothing else
  mentions and requires the check's own message. Two grounding controls had a
  pattern that every run prints; they now require the unexplained-result
  message.
- Figure 6's counts are read from the audit, and a disagreement fails.
- CI runs `lake test`, `lake lint`, the numerical scripts and the fast negative
  controls, and the build floor and import count are one script.

The second part of v4.75 did the three items planned below, and they found more.

- **The equation record is a table**, one row per displayed equation (87), each
  with its class and evidence, and `audit/tools/equation_coverage.py` checks it
  against the paper, its own classes and the compiled development.
- **(D.2) is machine-checked**: `IST.dimension_ratio_tendsto_zero`, derived from
  Proposition D.1 itself.
- **The proof of (B.9) states its conditions**: β > 0, an entry norm above one,
  and a numerator that is positive or else an empty window.
- **Display (F.1) numbered only the end-of-proof mark**; the bound it should
  show stood inline above it. Found by the record's rule that a displayed
  number must hold an equation.
- **The Lean documentation used the numbering of v4.7.** One equation number
  named Axiom III.1 in one module and Axiom II.5 in another; Theorems 3 and 4
  were documented as Theorems 2 and 3; a header claimed three equations
  verified in a module with no declarations; sections cited for the cascade and
  for Theorem 1 no longer existed. `tools/checkrefs.py` now checks every
  section, statement, axiom and equation reference in the Lean sources against
  the paper, with title and section; the equation record requires every
  equation a docstring cites to be listed against that declaration;
  `tools/checkdecls.py` requires a Table H.1 docstring not to name a different
  statement. The structures that exist are read from the paper, replacing the
  constants `MAX_SECTION`, `MAX_THEOREM`, `MAX_EQUATION` and the appendix set.
- **Axiom III.3a was a field of the axiom class**, so every result was
  machine-checked in the unbounded regime only, including Theorems 1 to 4 and
  Theorem 6(a) to (c), which Section 11.1.1 states in both; Theorem 6(a) was
  also proved through Proposition B.0. III.3a is now the class
  `UnboundedRegime`; Theorem 6(a) is proved from the cascade's geometric bound;
  the results that need the regime carry it in their pinned signatures.
- **`tools/checkdecls.py` resolved names by suffix**, so a wrong namespace in
  the paper passed. Names now resolve in the compiled environment, exactly.
- **Thirteen footprints and fifty-five signatures of Table H.1 results were not
  pinned**, which is how the regime assumption, carried by an instance
  argument, stayed invisible. Both pins are now required for every result the
  table cites.
- **A control went stale when its check improved.** Once the name check read the
  compiled environment, the control that renamed a declaration and ran the
  check without a build passed silently; the full run reported it not caught.
  The runner now builds before every check that reads the environment.
- The tool tables of `INDEX.md` list every tool; Appendix D's display (D.2)
  follows the sentence that introduces it.

A trial of the method on a second development (Tao's explanation of the
invariant subspace counterexample, December 2026) found three faults in the
checks themselves, and each was looked for here.

- **The `sorry` control had never tested the `sorry` check.** It wrote
  `:= by sorry` on the header line and left the tactic block below; Lean
  rejected the next line, so the module never compiled, and the pattern also
  accepted the compiler's warning `declaration uses sorry`. The parse error
  counted as a catch. The control now replaces the whole block and requires the
  check's own message; it catches.
- **The `sorry` check would go blind on a toolchain upgrade.** In Lean
  v4.34.1, unlike v4.29.0-rc8, `ConstantInfo.value?` returns nothing for a theorem unless
  `allowOpaque := true` is passed. `ISTTest/Reports.lean` and `DepGraph.lean`
  now pass it; on v4.29 nothing changes.
- **`lake test` checks only what Lake tracks.** A library glob that excludes the
  root module leaves the test library's import of it untracked, and the tests
  then read a stale build. Not the case here; `tools/check_build.py` now checks
  it on every push, with a control.
- The window control's pattern also accepted `Section 10.3`, which a passing run
  prints; it now requires the failure line.

Thirty-five negative controls over twenty-four checks: all thirty-five caught,
for the right reason, in one run on 16 December 2026. The window control's
pattern was tightened after that run and the control rerun alone; it catches.

The item left open by this part is closed. No self-acting cone in the
development satisfied Axiom III.3b, so the results proved for both regimes were
applied in the unbounded one only, and the paper's claim after Proposition 9.6
that the saturating results are not vacuous rested on a self-action on the reals.
`IST.SaturatingRegime` is now the class for III.3b, `IST.regimes_exclusive_cone`
excludes both at once, and `IST/ConcreteModels/SaturatingModel.lean` builds a cone
in the regime. In it Theorem 6(a) and Proposition B.0b hold and the conclusion of
Proposition B.0 fails (`IST.prop_B0_fails_saturating`), which shows B.0's regime
hypothesis is necessary. Proposition 9.6 is restated for cones; Table H.1 gained
seven rows; Figure 6 counts forty-two results that reach the axioms directly.

The third part of v4.75 adds what the trial on Tao's paper showed the checks
lacked, and a referee's reading of the principal statements:

- **Soundness.** Three probes passed every check the trial's folder had at
  first: a lemma proved by `native_decide` (on this toolchain too the axiom it
  adds has an internal name), a lemma resting on `Lean.trustCompiler`, and a
  proof of `False` added by a metaprogram with the kernel check off.
  `ISTTest/Reports.lean` now reads every constant, internal ones included, and
  requires every axiom reachable from the development to be standard or allowed,
  with a chain to any other; `tools/replay_kernel.py` replays all 50 modules
  through the kernel; `tools/scan_source.py` holds the sources to
  `audit/ESCAPES.md`.
- **The statement freeze.** Seven principal statements are written again in
  `IST/Statements.lean` in the vocabulary of the axiom modules;
  `ISTTest/StatementFreeze.lean` requires each theorem to prove its statement
  and pins the printed text.
- **The rigour record.** `audit/RIGOUR.md`, checked by `tools/check_rigour.py`:
  three guarded partial operations; of 32 hypotheses of 14 principal results,
  14 necessary, 5 unnecessary and 13 open; 9 characterised definitions.
  `IST/Necessity.lean` proves fourteen of the counterexamples: each states a
  result without one hypothesis, every other kept and every cone quantified,
  and refutes it in a model; the check compares each with the result it cites.
- **The reasoning record.** `audit/ATTEMPTS.md`, checked by
  `tools/check_reasoning.py`: 13 attempts and 11 declarations kept on purpose;
  every one of the 529 declarations is reached from a cited name.

Fifty negative controls over thirty-six checks.

---

Supersedes `V4_74_PLAN.md`, whose five phases are folded in below. Phase 1 of
that plan shipped as v4.74; the rest is re-cut against versions rather than
phases, because a phase is not a thing anyone can check and a tag is.

---

## What v4.74 settled

One paper of record, `paper/intelligence_space_v4_74.docx`, being the union of
the two texts that had diverged: the repository copy, which carried the
equation-level audit, the correction to Equation (B.9), two corrections inside
proofs, the corrected axiom disclosure and the note on Theorem 4; and the arXiv
copy, which carried a contributions section, a claim table, a reading guide,
three paragraphs placing Theorem 4, a merged reference list and a repaired
section numbering. Diff against the arXiv base: four paragraphs added, none
removed or reworded. The inventory of numbered equations is unchanged.

The version is stated in one place and checked in three. `tools/paper.py` finds
the single paper in `paper/` and asserts that the filename, the running head and
the tag on a tagged commit agree; `checkdecls`, `checkrefs`, `depgraph` and
`make_figures` ask it rather than naming a file. `paper-version-drift` is one
of the fourteen negative controls and confirms the check fires.

Submission copies are generated, not maintained. `make_submission.py` derives
each venue copy by a named delta that states how many paragraphs it expects to
remove and fails when the paper no longer has that shape. `docx_diff.py`
re-derives a delta when one is in doubt.

Fourteen of fourteen negative controls catch, for the right reason, on the
v4.74 tree.

---

## A consequence of the new rule, which needs a decision

`paper.py` asserts that a tagged commit's tag equals the paper's version. That
is what was asked for, and it has a cost: **a tag can no longer be placed on
work that does not change the paper.** Tag v4.73 was exactly that — the
negative controls, the docstrings and the limiting-case checks, with the paper
untouched — and under the new rule it could not be created without renaming the
paper to a version whose content is identical to its predecessor's.

Two ways out, and the roadmap below assumes the first:

**Tag only when the paper moves.** Development-only work lands in commits and
is described in the next tag's message. This keeps a version number meaning one
thing. It is why v4.75 below bundles the equation record with the two open
mathematical items rather than shipping them separately: the record alone
changes no paper.

**Bump the paper on every tag.** Simpler to operate, at the cost of paper
versions that differ only in their running head. If you prefer this, the rule to
relax is not `paper.py` but the habit — and `VERSIONS.md` already has a column
for recording that a tag's blob is its predecessor's.

---

## v4.75 — the record made checkable, and the two open items

*Done; recorded above under "What v4.75 changed". The plan is kept as written.*

Two to three days. The paper changes, so the version moves.

**The equation record asserts a count it does not itemise, and the count is
wrong.** `EQUATION_AUDIT.md` reports ninety-two numbered equations, forty-two
definitions, fifty checked, zero unchecked. Only thirty-nine labels appear
anywhere in the document; the other fifty-three are covered by group sentences.
And ninety-two is not the number: the extractor double-counts `(6)`, `(13)`,
`(54)` and `(B.6)`, whose second occurrence each time is a row of the Appendix A
notation table ending in a parenthesised cross-reference that the label pattern
mistakes for an equation number. **The true count is eighty-eight.** The
position table, and the forty-two and fifty that sum to ninety-two, inherit the
error.

So: fix the extractor to reject a label inside the notation table; restructure
the record as a table with one row per equation carrying its class and, where
the class is machine-checked, the declaration whose elaborated statement was
placed beside it; and write `audit/tools/equation_coverage.py`, which fails on a
label in the paper with no row, a row with no label in the paper, a duplicate,
or a machine-checked row naming a declaration that does not resolve. Add its
negative control.

**(B.9) needs β > 0 in the text.** The proof closes "Since α > 0 and all
quantities are finite, Δt_align is finite." The denominator is
`β ln(i_c(1+ε₀))`, so the bound is finite only if β > 0 as well.
`audit_arithmetic.py` has checked both limits numerically since v4.73; the
sentence is what is missing. Since β ∈ (0,1) is fixed by the model of
Section 9.1 this states what the bound rests on rather than correcting it.

**(D.2) needs its lemma.** The record leaves it open: the paper writes the
dimension ratio tending to zero, the Lean counterpart establishes that the
difference diverges, and with the observer's dimension count fixed the two are
equivalent, but the equivalence is neither formalised nor stated. The lemma is
short — for fixed positive `K_H` and `K_n → ∞`, `K_H / K_n → 0`. Pin its
signature, add it to the axiom report, move (D.2) to machine-checked in the new
table.

**Housekeeping that belongs with it.** The tool tables in `audit/INDEX.md` and
in the runbook list neither `paper.py`, `docstrings.py`, `docx_diff.py`,
`make_submission.py` nor `equation_coverage.py`. And `checkrefs.py` still
carries `MAX_SECTION`, `MAX_THEOREM`, `MAX_EQUATION` and the appendix set as
hardcoded per-paper constants — the same shape as the paper path that v4.74 just
removed, and wrong the moment a section or an equation is added.

*Exit: `equation_coverage.py` exits 0 with eighty-eight rows; the full battery
and every negative control pass; (D.2) resolves as machine-checked.*

---

## v4.76 — the remaining proofs

Three to five days, and the bulk of what is left.

Layer 6 was half done. Nine proofs were read with each inference written out and
its premises named: the six longest, plus Theorem 2, Proposition 8.3 and
Proposition B.1b. The other thirty-odd were read against the statements they
establish, which is a weaker thing, and the (B.9) β gap found this week sits in
one of them.

First build the inventory properly. A flattened-text pass finds thirty-nine
`Proof.` openings but merges several, giving two proofs of six and seven
thousand words that are certainly run-ons; read the paragraph structure of
`word/document.xml` instead and record for each proof the result it establishes,
its length, whether it was read stepwise at v4.71, and its status now.

Then read the remainder, longest first, each inference as a claim with its
premises named.

**One targeted sweep first**, because the shape is now known: a conclusion of
finiteness, positivity or convergence resting on a strict inequality in a
parameter, where the closing sentence names some of the parameters and not all.
Every proof whose statement carries more than one strict-inequality hypothesis
is a candidate; there are not many and the sweep is an afternoon.

*Exit: every `Proof.` has a row marked read-stepwise, a check that fails when
one does not, and the findings written into `EQUATION_AUDIT.md` as a further
pass with the corrections applied.*

**Done.** Thirty-nine proofs and four statements without a proof paragraph,
recorded in `audit/PROOF_READING.md` with one hundred and thirty-seven
inferences, each block carrying a digest of the proof's text;
`audit/tools/proof_coverage.py` fails on a proof without a record, a record
without a proof, or a proof changed since it was read, and two negative
controls show it does. The findings are the eighth pass of `EQUATION_AUDIT.md`
and are applied in the paper of record.

The targeted sweep for strict-inequality hypotheses found the shape it was
looking for twice (the last step of Proposition B.0 and the base of its sum),
but the larger findings were elsewhere, and of two kinds the plan did not
anticipate: statements that were false as written (Theorem 1(a) at a tangency,
the hyperbolicity hypothesis of Theorem 2, Axiom I.3, the matrix model of
Section 9.4, Proposition G.1, the derivation of Proposition E.1(b), and the two
directions of Proposition B.1b without regularity), and a convention for the
powers of the self-action that named the first step in some places and the
second in others. Three of the corrections are machine-checked: Lemma 7.1(iii)
for every period, Proposition E.1(b) in every normed ambient space, and Axiom
I.3 in the scalar model in both forms. One declared axiom of the matrix model
asserted Equation (66) in a form that is false for the fidelity it was about;
it was removed, and the fidelity is now defined.

---

## v4.8 — submission

Half a day of work, plus the decisions that are not technical.

Regenerate both venue copies from the paper of record, export the PDFs from
Word, refresh the JAIR artifact zip from the tag. The arXiv replacement waits on
the v1 identifier; `V2_NOTES.md` carries the hold and the comments-field text.

Three items in `JAIR/NOTES.md` are unaffected by any of the above and are still
open: whether the repository is opened on acceptance or mirrored anonymously
during review, whether the paper moves to the JAIR template, and the abstract
length against JAIR guidance — it measures 387 words in the single-paragraph
form the paper of record now carries, against the roughly 310 the note assumed.

**Done, apart from what needs a person.** Two of the three decisions were
settled by the journal's Author Kit rather than by preference. The kit's
README requires its LaTeX template "for both submission and publication", so
the paper moves to the template: `latex/` now carries the kit's class files
unmodified, a wrapper, and `audit/tools/tex_jair.py`, which derives the JAIR
body from the checked conversion and checks every delta it applies (see
`latex/IST_LATEX_CONVERSION.md`). The kit's review mode names the authors and
offers no anonymous option, so the submission is not anonymised and the
repository can stay public. The kit sets no abstract limit; it shows a
structured abstract and asks for little mathematical notation in it. The
abstract is the paper's, verbatim, now 429 words with no notation.

Preparing the submission was itself an audit, of layer 4. The JAIR template
needs an author-year bibliography, and converting forty-three numbered entries
to author-year citations means reading every name the text writes beside a
bracket. A check for those names, added to `tools/checkrefs.py`, found a
monograph credited to three authors that has one and a compound surname
shortened in three citations; an "et al." with no bracket led to a source the
paper described without listing, and reading that source found Section 10.2
claiming a threshold the source does not establish and identifying it with the
critical drive, which Theorem 1 does not permit. Every specific claim about a
source was then read against the source. The paper of record is v4.8; the
corrections are in its Appendix H.5 and the record is `audit/CITATION_AUDIT.md`.

The conversion found three defects in its own tools, each fixed with a
negative control; see `latex/IST_LATEX_CONVERSION.md`. Sixty-one controls over
forty-four checks; the forty-eight that need no rebuild pass.

Committed as `75650ea` and tagged `v4.8` after the full suite caught sixty-one
of sixty-one controls on the committed tree; the artifact zip is built from the
tag. Before the commit, `tools/paper.py` reported the working tree's v4.8 paper
against HEAD's `v4.76` tag, the same false disagreement v4.76 met against
`v4.75`; the check now compares a tag only with the paper the tag describes,
and still fails a stale tag on a clean tree.

What needs a person: the e-mail address and ORCID in the front matter; the
three submission questions, drafted in `latex/JAIR_SUBMISSION_ANSWERS.md`; the
PDF upload. The arXiv copy can be regenerated with
`make_submission.py --venue arxiv`, and its replacement still waits on the v1
identifier.

---

## v4.81 — the standard applied to OpenAI's claims, applied to IST

The audit of OpenAI's fifteen Lean claims (repository `Lean_Audit`, December
2026) holds each claim to five checks: comparator in a sandbox, a build, nanoda
on an export, Lean's kernel replay module by module, and lean4lean module by
module, each run twice with the outcomes compared. IST's own artifact meets
fewer of them. The gaps, in the order they should close:

1. **One kernel implementation.** Every IST declaration has been checked by
   Lean's C++ kernel only, once while elaborating and once in replay, which is
   the same code. Check the v4.8 artifact, unchanged, with lean4lean (`--exact`
   and the realized-constant patch) module by module, and with nanoda on a
   `lean4export` export of everything the principal results use. Each checker
   first passes the self-test of the audit kit (22 expectations, among them the
   planted `False`, the false 80-digit product and the duplicate constants).
   Revisions of lean4export and lean4lean for v4.29.0-rc8 must be found and
   pinned; if none builds, item 4 comes first.
2. **A pass without a report.** `tools/replay_kernel.py` counts a module as
   replayed when `leanchecker` exits 0, prints nothing to show it, and treats a
   module name as a prefix, which is why root and parent modules with
   declarations of their own are special cases. Replace it with the audit
   kit's version: `leanchecker-exact`, one module per argument, a pass only
   with `replayed M`, a failure only with a kernel error, anything else NOT
   REPLAYED (exit 3), with the three stand-in controls.
3. **What a referee must read.** The statement freeze guards seven statements
   against change; it does not shrink what a referee reads to trust them. A
   challenge file holding only the definitions and the principal statements as
   the paper states them, checked by comparator (the development proves
   exactly these, with only the permitted axioms, through nanoda as well),
   gives the referee that file to read instead of the development. Report its
   length in the paper.
4. **A release-candidate toolchain.** The artifact is pinned to
   v4.29.0-rc8. Move to a stable release (v4.34.1, the audit's) after
   submission, unless item 1 needs it sooner; `value?` and the private-part
   semantics changed between the two (failure gallery rows 42 and the
   realized-constant row).
5. **One machine.** Rebuild from the tag on a second machine and require the
   export's sha256 to match; the audit's exports matched across Theia and
   cestus and across every run and its verification.
6. **The paper says what was run.** Appendix H states the kernels, the
   challenge file's length and the export's sha256 once items 1, 3 and 5 have
   run, and not before.

7. **A file no target compiles.** The audit's project check of tag v4.8 (27
   Dec 2026) built IST and ISTTest with v4.29.0-rc8 and replayed 53 modules
   with Lean's checker and with lean4lean, every one accepted, and nanoda
   accepted the export of the 149 pinned theorems (sha256 068fca0f...). It
   stopped on the 54th: `ISTTest.lean`, the root of the test library, has no
   `.olean`, because `globs = ["ISTTest.+"]` matches the submodules only, so
   neither `lake build` nor `lake test` nor CI has ever compiled it. The file
   only imports the two test modules, so nothing the paper cites is affected,
   but the claim "every module compiles" was false for it. Fixed in
   `formal/lakefile.toml` (`globs = ["ISTTest.*"]`); the project check now
   names any source file without an `.olean` before it replays.

Items 1, 2 and 5 do not change the artifact and can be done before the upload;
item 3 adds a file and a check; item 4 changes the toolchain and is a release
of its own; item 7 changes one line of the lakefile.

---

## Carried, not scheduled

- The stale submission copies (`v4_71_arxiv.docx`, `v4_72_arxiv.docx`, the
  `arxiv/` subfolder, the v4.71 PDF) and the Word lock file
  `~$telligence_space_v4_71_arxiv.docx`. Housekeeping, needs a person.
- The AFM companion paper on the audit methodology, outlined in
  `JAIR/NOTES.md`. No overlap in results; neither depends on the other. The
  OpenAI audit is its second case study: fifteen claims, one extract of 50,858
  files, five checks per claim run twice, a second kernel's disagreement traced
  to its import of private parts, and the infrastructure failures that must
  never read as verdicts (the skill's `running-at-scale.md`).

---

## What none of this establishes

That the paper is correct. v4.75 establishes that every numbered equation is
individually classified rather than counted; v4.76 that every proof has been
read with its premises named rather than against its conclusion. Whether the
axioms describe anything is a question for measurement, and Section 10 says what
would settle it.
