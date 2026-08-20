# Auditing a formalisation against its paper

An extension. The layers here apply when a formal development accompanies a
paper; they assume the layers of `VERIFYING_A_PAPER.md` have been or will be
run, and they do not repeat them.

The division is not cosmetic. Of the errors found in the case study this came
from, most were in the paper and would have been found without any
formalisation: wrong equations, inferences resting on special cases,
misattributed references, a constant wrong by a factor of two. Those belong to
the other document. What belongs here is the smaller set of failures that
concern the relation between a paper and a development, and they are failures
the other layers cannot see.

## The failure these layers are built around

A displayed equation was misstated: a fraction inverted, a term moved across
it. The printed formula returned no value at the paper's own parameters and
carried no dependence on the quantity its own tables varied.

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

## Layer F1 — Does the artifact build, and is it the whole artifact?

```bash
cd formal && lake build
```

Then three things that a passing build does not tell you:

**A floor on the compilation-unit count.** A root module that loses its imports
builds successfully while compiling almost nothing. Record the count, assert a
floor in CI, and treat a drop as a failure rather than as noise.

**Import completeness.** Count the source files; count the imports in the root
module; compare.

**No incomplete proofs, asked of the environment rather than the source.**
Searching the source for the word is worse than useless: it counts the comments
that say a file has none, so a file annotated more carefully scores worse. In
the case study that search returned twenty-five hits and the true number was
zero. Ask the compiler:

```lean
#eval show CommandElabM Unit from do
  let env ← getEnv
  let mut bad : Array Name := #[]
  for (n, ci) in env.constants.toList do
    if (`YourNamespace).isPrefixOf n && !n.isInternalDetail then
      if let some v := ci.value? then
        if v.hasSorry then bad := bad.push n
  unless bad.isEmpty do throwError "declarations containing sorry: {bad}"
```

**No escape hatches.** `native_decide` delegates to compiled code and bypasses
the kernel; `partial def` produces no equation lemmas, so nothing defined that
way can be reasoned about inductively; `@[implemented_by]` separates compiled
behaviour from kernel semantics. Check for `ci.isUnsafe` the same way, and
grep for the three attributes.

**The standard linter suite.** If the project depends on Batteries or Mathlib,
set `lintDriver = "batteries/runLinter"` in the lakefile and run `lake lint`.
This is the cheapest layer in the whole protocol and in the case study it was
the most productive per minute: run for the first time near the end of the
audit, it reported ten theorems with unused hypotheses within minutes, three of
them principal results, after six passes of manual auditing had found none of
them.

Set `testDriver` as well, so that the pinned reports run under `lake test`
rather than through hand-written CI invocations.

*Cost: one build. Frequency: every commit.*

---

---

## Layer F2 — Do the names in the paper point at anything?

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

---

## Layer F3 — Does each declaration derive what its name says?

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
five are never used is the shape the case-study failure had. The standard
linter flags it, and what it flags is worth following rather than silencing.

**An unused hypothesis is often a symptom of an axiom stated too widely.** In
the case study the linter reported that the paper's headline theorem did not
use its supercriticality hypothesis. The reason was not that the theorem is
stronger than claimed but that the axiom it appeals to had been written without
a criticality condition, which made the hypothesis decorative. Following that
thread showed that the axiom was supplied by one model, that the model supplied
it by declaring an axiom rather than proving anything, and that the axiom's own
doc comment contained the three-line induction that proves it. One command,
four findings, ending with a declared axiom becoming a theorem.

When the linter reports an unused hypothesis, ask first whether an axiom was
written more widely than the paper needs. Deleting the hypothesis is the last
resort, not the first.

**What is not mechanical.** A declaration whose proof is a projection of a
structure field compiles, contains no incomplete proof, and restates an
assumption. Four such were found by reading proof terms. If a name matches a
numbered result, read the proof term.

*Cost: one build for the guards; hours for the reading. Frequency: guards every
commit, reading once per major revision.*

---

---

## Layer F4 — Does each result reach the axioms at all?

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

**The edges do not record every use.** A reference consumed by a tactic, one
absorbed by definitional equality, and one appearing only where an instance is
constructed all leave no edge. Asking the graph which declarations are unused
therefore gives false positives, and in the case study it reported sixteen
axiom fields as dead when the true number was none. Where the question is
whether something is used rather than whether it is grounded, combine the graph
with a search of the source.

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

---

## Layer F5 — The blueprint, if there is one

A blueprint is the standard way a Lean project accompanying a paper records
what corresponds to what: each node carries an informal statement, a `\lean{}`
pointing at a declaration, a `\leanok` when the proof is complete, and
`\uses{}` listing what the proof depends on.

It is an artifact that makes claims, so it needs checking like any other. Five
checks, in order of cost.

**Every `\lean{}` target resolves.** The blueprint tooling has a command for
this. It is the same check as Layer F2 and catches the same failure: a
declaration renamed without updating the document.

**Every `\leanok` is honest.** A node marked complete whose declaration
contains an incomplete proof is the blueprint's version of a green build that
compiles nothing. Compare the set of nodes marked `\leanok` against the set of
declarations that are actually free of `sorry`.

**Coverage in both directions.** Every numbered result in the paper has a node;
every node corresponds to something in the paper. A result with no node is
uncovered; a node with no result is either an auxiliary lemma, which should be
marked as such, or a leftover.

**The `\uses` annotations against the real dependencies.** This is the check
worth building and the one the machinery of Layer F4 already supports. The
annotations are maintained by hand and drift; the dependency edges read from
elaborated proof terms do not. Comparing them gives three findings:

- an edge in the proof that is not in `\uses` — the blueprint understates what
  a result rests on, and its dependency graph is wrong in the direction that
  makes the development look more modular than it is
- a `\uses` with no corresponding edge — either a stale annotation from an
  earlier proof, or a dependency that is real but informal, in which case the
  blueprint is recording something the Lean does not
- a cycle in `\uses` that is not a cycle in the proof terms, or the reverse

The first is the common one and the one that matters: a reader auditing the
blueprint's graph is auditing something weaker than the proofs.

**The informal statement against the formal one.** Not mechanisable, and the
same reading that Layer 5 requires. The blueprint makes this reading easier by
putting the two side by side, which is its main value; it does not do the
reading.

*Cost: minutes for the first three, one build for the fourth, hours for the
fifth. Frequency: every commit for the first four.*

**If there is no blueprint.** The case study had none, which is why Layer F4
exists in the form it does: the grounding check answers a question a blueprint
graph does not ask, namely whether a result reaches the axioms at all. A
project with a blueprint should still run Layer F4, because a `\uses` graph
records belief and the extracted graph records fact, and because the bridge
case of Layer F4 is invisible to both.

---

---

## Negative controls on the formal checks

The layers above are checks, and the same question applies to them: shown to
run, or shown to work? The controls that apply here:

| control | what it breaks | what must fail |
|---|---|---|
| replace an existing proof with `sorry` | completeness | the environment check, under `lake test` |
| alter a pinned footprint | the axiom record | `AxiomReport.lean` |
| add a binder to a pinned statement | the signature record | `SignatureReport.lean` |
| mark a declaration `unsafe` | kernel hygiene | the environment check |
| give a theorem an unused hypothesis | linting | `lake lint` |
| rename a declaration the paper cites | correspondence | the name check |
| make the paper unreadable | the reader's floor | the name check |
| remove the bridge from the audit's configuration | grounding | the dependency audit |
| drop an entry from the curated abstractions | grounding | the dependency audit |

Two of these were written wrongly the first time and reported working checks as
broken. A control is code and needs the same scepticism as anything else: when
one reports a failure to catch, the first question is whether the mutation
actually falsified the property.

**Time the controls as well as the checks.** A control that rebuilds the whole
development is a control nobody runs, and the suite then shrinks to whatever is
cheap. In the case study the fast controls run in seconds and the Lean ones in
minutes once they target the right modules, which is the difference between a
suite that is run and one that is described.

**Prefer mutating leaf modules.** Editing a module that everything imports
forces a serial rebuild of the whole development, and no amount of parallelism
helps. A leaf rebuilds in seconds. Order the search for a mutation target by
how many modules import the candidate.

---

## Files

| file | layer | generic? |
|---|---|---|
| `tools/checkdecls.py` | F2 | yes, given the floor |
| `tools/checkrefs.py` | F2 | yes, for a `.docx` bibliography |
| `formal/AxiomReport.lean` | F3 | per paper |
| `formal/SignatureReport.lean` | F3 | per paper |
| `formal/DepGraph.lean` | F4 | generic, given the namespace |
| `tools/depgraph.py` | F4 | generic, given roots and the curated list |
| `tools/blueprint_drift.py` | F4 | generic, given a blueprint and an edge file |
| `audit/extract.py` | F5 | generic for `.docx` |
| `verification/audit_arithmetic.py` | F5 | per paper |
| `audit/EQUATION_AUDIT.md` | 5, 6 | the record, per paper |

---

## What these layers do not do

They do not check the paper. A development can correspond exactly to a paper
that is wrong, and every layer here would pass. The other document is not
optional and is not secondary: it is where most of what goes wrong is found.

Nor do they establish that a formal statement means what the informal one
means. That remains a reading, and the layers narrow where it must be done
rather than doing it.

## Where the layers of the other document still apply

All of them. In particular:

**Layer 0, the axioms.** A formal development makes consistency, independence
and non-triviality checkable by exhibiting models and counter-models as code
rather than as prose, and makes the load-bearing map mechanical: read the
dependency edges and ask which axioms appear in which closures. It does not
make the questions go away, and in the case study the formalisation is where
one axiom was found to be present in the paper and absent from the encoding.

**Layer 5, the scripts.** A formal development does not exempt the numerical
scripts from being re-run.
