# Auditing a paper against its formalisation

A runbook. Six layers, run in order. Each is cheap relative to the one below
and catches a different kind of thing.

This was built while auditing one paper and is written so that it can be run on
another. The machinery is generic; three things must be supplied per paper and
are marked **[per paper]**.

---

## Before starting

Know what the failure looks like, because the protocol exists to catch it.

In the case this came from, a displayed equation was misstated: a fraction
inverted, a term moved across it. The printed formula returned no value at the
paper's own parameters and carried no dependence on the quantity its own tables
varied.

When it was found, the project had passed a build with no incomplete proofs, a
clean axiom report, a name-resolution check, a dependency audit, and a set of
pinned signatures. All five passed and were right to pass. The declaration
attached to the equation existed, was proved, was axiom-clean, and its
abstractness was honestly recorded. It established the Archimedean property.

Two things had to hold at once: **the checks operated on numbered results while
the error was in an equation**, and **the declaration's name described more than
its content**.

Everything below follows from those two.

---

## Layer 1 — Does the artifact build, and is it the whole artifact?

```bash
cd formal && lake build
```

Then three things that a passing build does not tell you:

**A floor on the compilation-unit count.** A root module that loses its imports
builds successfully while compiling almost nothing. Record the count, assert a
floor in CI, and treat a drop as a failure rather than as noise.

**Import completeness.** Count the source files; count the imports in the root
module; compare.

**No incomplete proofs.** `grep -rn "sorry" --include='*.lean'`, and be aware
that this catches only the literal token.

*Cost: one build. Frequency: every commit.*

---

## Layer 2 — Do the names in the paper point at anything?

```bash
python3 tools/checkdecls.py
```

The check reads declaration names out of the paper itself, not out of a
transcription. For a `.docx` that means unzipping and reading the text nodes of
`word/document.xml`; the paper is what a reader receives, and a transcription
is one more artifact that can drift.

Three asymmetries to encode:

- a name in the documentation but not the paper is **expected**: auxiliary lemmas
- a name in the paper but not the documentation is a **failure**
- a name in either that resolves to nothing is a **failure**

**A floor on the number of names seen.** This is not optional and it is the
lesson of an actual failure: when the paper's filename changed and the reader's
path did not, an exception handler returned an empty string, and the check
reported that all cited declarations exist while looking at nothing. Assert
that the number of names found exceeds a floor, and remove the exception
handler.

**[per paper]** the floor, and the list of names expected to be documentation-only.

*Cost: seconds. Frequency: every commit.*

---

## Layer 3 — Does each declaration derive what its name says?

Three mechanical parts and one that is not.

**Axiom footprints, pinned.**

```lean
/-- info: 'Namespace.thm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Namespace.thm
```

A guarded assertion rather than a log line: a declaration that acquires a new
dependency fails the build.

**Signatures, pinned.**

```lean
/-- info: Namespace.thm {X : Type u} [inst : AxiomSystem X] (h : P) : Q -/
#guard_msgs in
#check @Namespace.thm
```

This closes the gap the axiom report leaves open. `#print axioms` reports
axioms occurring in a proof term; instance-implicit arguments do not occur in
proof terms; and when a paper's axioms are encoded as a typeclass, the instance
*is* the axiom system. A theorem `[AxiomSystem X] → C` is axiom-clean however
strong the bundled hypothesis is.

**Unused-hypothesis linting.** A declaration with seven hypotheses of which
five are never used is the shape the case-study failure had. Mathlib's linters
flag it.

**What is not mechanical.** A declaration whose proof is a projection of a
structure field compiles, contains no incomplete proof, and restates an
assumption. Four such were found by reading proof terms. If a name matches a
numbered result, read the proof term.

*Cost: one build for the guards; hours for the reading. Frequency: guards every
commit, reading once per major revision.*

---

## Layer 4 — Does each result reach the axioms at all?

Read dependency edges out of elaborated proof terms, not out of annotations. A
blueprint records what an author believes the dependencies to be; this records
what they are.

```bash
cd formal && lake env lean DepGraph.lean > /tmp/edges.txt
python3 tools/depgraph.py /tmp/edges.txt
```

Classify each cited declaration:

- **directly grounded** — its closure reaches the axiom typeclasses
- **grounded through a bridge** — some declaration reaches both the axioms and a defined object that this declaration also mentions
- **deliberately abstract** — in a curated list, with a reason

Anything else fails.

**Reachability is the wrong test for the bridge case.** This is the technical
point most likely to transfer. A theorem *about* an object and an equation
*about* that object both point at the object and neither points at the other.
No path runs between them however tightly the mathematics connects them,
because the connection is rewriting along an equation and rewriting leaves no
edge in the dependency graph. A first implementation that used reachability
reported fifteen correctly grounded results as unconnected.

**The curated list is the labour and is not automatable.** In the case study it
reached twenty-eight entries. Review of it found one judgement wrong, four
whose stated reason pointed at the wrong antecedent through a chain of "as
above", and three entries that should not have been in the correspondence table
at all. Budget for reviewing the list, not just for writing it.

**[per paper]** the axiom roots, the scalar objects that bridges identify, and
the curated list.

*Cost: one build plus curation. Frequency: every commit for the check, once per
revision for the list.*

---

## Layer 5 — The equations

Layers 1 to 4 operate on numbered *results*. Errors live in *equations*. This
layer is where the case study found the most: eight findings from ninety-two
equations, after the other layers had run.

```bash
cd audit && python3 extract.py        # every numbered equation, with context
```

Classify each:

| class | what to do |
|---|---|
| definition or axiom | nothing to verify; check consistent use |
| machine-checked | **read the correspondence**, do not infer it from the name |
| numerically verified | recompute it |
| neither | this is the surface; read it |

The emphasis on *read rather than infer* is the whole point. The case study's
worst error had a declaration whose name matched.

Practically:

**Recompute everything recomputable.** Closed forms against iteration, identities
against random instances, tabulated numbers against simulation. Write it as a
script that exits non-zero, not as a session.

**Put every equation that claims a formal counterpart beside that counterpart's
elaborated statement.** Compare three things: quantifiers, hypotheses,
conclusion. In the case study two displayed limits turned out to be stronger
than the checked statements, which established that every threshold is
eventually crossed rather than that the sequences converge.

**Read the rest against their own surroundings.** Findings here included two
sentences giving opposite conditions on the same quantity, a duration comparison
resting on an ordering in time, three component domains that do not compose, and
a distribution claim contradicting a theorem two pages earlier.

**[per paper]** the arithmetic checks.

*Cost: days. Frequency: once, before submission.*

---

## Layer 5b — The verification scripts themselves

Re-run every script in the verification directory as a set. They are written
across revisions and are rarely run together.

In the case study, fifteen of sixteen ran and one had been crashing on every
run since it was written. It sat in the directory looking like a guarantee and
providing none. Investigating the crash rather than archiving the script
produced the tenth finding of the audit: the script was asserting the negation
of what the paper proves, and its large values were evidence *for* the
proposition it appeared to contradict.

Two rules follow.

**A script that does not run is worse than no script.** It occupies the place
where a guarantee would be.

**Investigate a crash before archiving the script.** The crash may be hiding
what the script was built to find. Archiving it looks like tidying and is
sometimes concealment.

Check also that no two sections of the same script assert incompatible things:
in the case study one section asserted a property that another section of the
same file verified to be false, and both had been passing in the parts that ran.

*Cost: minutes to run, hours if something fails. Frequency: before submission,
and after any change to the paper's definitions.*

---

## Layer 6 — The prose inferences

Every proof, with each inference written out as a claim and its premises named,
so that a missing premise shows.

Both findings in the case study had the same shape: **the conclusion correct,
the stated reason covering only a special case.** A fixed-point condition that
holds without a drive used to rule out behaviour under a drive; a second-order
term said to be controlled by a step-size restriction when it reaches two
fifths of the first-order term at the paper's own largest tabulated dimension.

Start with the longest proofs. In the case study six of forty-one accounted for
more than half the words and contained both findings.

*Cost: days. Frequency: once, before submission.*

---

## What to expect

Twelve distinct kinds of check were applied to one paper over an extended
period. Every kind found something, and no kind found what another kind found.
The last kind opened was still productive.

**The number of channels applied predicts findings better than the depth within
any one of them.** If a layer here seems redundant with one already run, that
is the reason to run it rather than to skip it.

## What this does not do

It does not establish that a paper is correct. It establishes that specific
kinds of error were looked for and that some number were found. Whether the
axioms describe anything is a question for measurement, and no layer here
reaches it.

---

## Files

| file | layer | generic? |
|---|---|---|
| `tools/checkdecls.py` | 2 | yes, given the floor |
| `tools/checkrefs.py` | 2 | yes, for a `.docx` bibliography |
| `formal/AxiomReport.lean` | 3 | per paper |
| `formal/SignatureReport.lean` | 3 | per paper |
| `formal/DepGraph.lean` | 4 | generic, given the namespace |
| `tools/depgraph.py` | 4 | generic, given roots and the curated list |
| `audit/extract.py` | 5 | generic for `.docx` |
| `verification/audit_arithmetic.py` | 5 | per paper |
| `audit/EQUATION_AUDIT.md` | 5, 6 | the record, per paper |
