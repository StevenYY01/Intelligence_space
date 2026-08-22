# Roadmap after v4.74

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
`make_figures` ask it rather than naming a file. `paper-version-drift` is the
fifteenth negative control and confirms the check fires.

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

---

## Carried, not scheduled

- The stale submission copies (`v4_71_arxiv.docx`, `v4_72_arxiv.docx`, the
  `arxiv/` subfolder, the v4.71 PDF) and the Word lock file
  `~$telligence_space_v4_71_arxiv.docx`. Housekeeping, needs a person.
- The AFM companion paper on the audit methodology, outlined in
  `JAIR/NOTES.md`. No overlap in results; neither depends on the other.

---

## What none of this establishes

That the paper is correct. v4.75 establishes that every numbered equation is
individually classified rather than counted; v4.76 that every proof has been
read with its premises named rather than against its conclusion. Whether the
axioms describe anything is a question for measurement, and Section 10 says what
would settle it.
