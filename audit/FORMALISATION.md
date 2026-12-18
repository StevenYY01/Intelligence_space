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

**Import tracking.** `lake test` checks what Lake rebuilt, and Lake rebuilds
only imports it can build. A library glob `Foo.+` selects the submodules of
`Foo` and not `Foo` itself, so a test library that imports `Foo` compiles
against a stale artifact and is not rebuilt when a proof in `Foo` changes.
On the verification of Tao's explanation of the invariant subspace
counterexample this let `lake test` pass with a `sorry` in the source, and
five controls went uncaught until the glob was `Foo.*`. `tools/check_build.py`
now applies Lake's rule to every local import. The test that matters is still
dynamic: a control that edits a proof and runs `lake test` with no rebuild
before it.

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

**Resolve names in the compiled environment, exactly.** In the case study the
check searched the source and accepted a name whose last component existed
anywhere, so a wrong namespace in the paper passed. It now asks Lean, and the
name must match. A check that reads the compiled environment sees a source
edit only after a build: when the check changed, its negative control, which
renamed a declaration and ran the check without building, passed silently,
and the first full run of the controls reported it not caught.

**Pin every cited result twice.** The footprint shows declared axioms; it
cannot show an assumption carried by an argument of the statement, such as an
instance. Require both a footprint pin and a signature pin for every
declaration the paper cites, and fail on either missing. In the case study
thirteen footprints and fifty-five signatures were missing when this was first
required.

**Check the development's references to the paper.** Docstrings cite equation,
statement and section numbers; nothing kept them current. In the case study the
Lean documentation still used the numbering of a version eight revisions
earlier: one equation number named two different axioms in two modules, two
theorems were documented under their neighbours' numbers, a header claimed
three equations verified in a module that had no declarations left, and a
section number cited for the cascade no longer existed. A check of existence
alone would have passed most of them, because the old numbers still exist with
different content. Two checks catch them: every statement, section and
equation number the sources cite exists, under its own title and in its own
section; and every equation number a docstring cites is listed, in the
equation record, against the declaration that cites it.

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

**Name the bridge equations; do not accept any shared object.** The shared-object
test has the opposite weakness: any declaration that mentions the scalar object
and reaches the axioms qualifies as a bridge, including a numerical lemma about
one parameter value. In the case study, once the general bridge was in place, a
trace showed the audit crediting exactly such a lemma. The audit now carries a
list of the declarations that are bridge equations, considers no others, and
fails if any listed one is missing or no longer reaches the axioms.

**The curated list is the labour and is not automatable.** In the case study it
reached twenty-eight entries, and thirty-seven one version later. Review of it found one judgement wrong, four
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

## Layer F6 — Does each result apply, and is every assumption true?

A complete proof certifies an implication: if the hypotheses hold, the
conclusion does. Every layer above inspects that implication. None of them asks
whether the hypotheses can hold, whether they hold where the paper uses the
result, or whether the assumptions the development takes without proof are
true. A development with no incomplete proof can be empty in all three ways, and
in the case study it was, in some places, in each.

This layer is what separates a formal check from a stronger one than a careful
reader makes by hand. A reader checking a proof at human step size also checks,
without being asked, that the result is about something. A kernel does not.

**Exhibit the hypotheses, as a theorem.** For each principal result, state a
theorem whose conclusion is the conjunction of that result's hypotheses, at a
named model and state where the conclusion says something, and pin its
signature. Then, for each model the paper applies the result to, check the
hypotheses there too. In the case study a convergence theorem assumed a bound
along every orbit. The bound fails in the isotropic model and in the scalar
model at every parameter set, and both failures are now theorems. The scalar
model is the one the paper's numerical sections use.
A third model was built in which the hypotheses hold together on a
supercritical orbit, so the theorem is not empty; it does not apply where the
paper had applied it.

**A declared axiom is an assumption the kernel never checks.** Keep an
allowlist of declared axioms in the environment check, so that a new one fails
the build rather than appearing in a report. Treat any axiom asserting that a
concrete object satisfies a structure as a debt: prove it or withdraw the
model. In the case study a multi-dimensional model was supplied by seven
declared axioms. The footprint report recorded them faithfully and the paper
disclosed them; neither asked whether they were true. Two were false, and are
now refuted by proofs in the same development. The model witnessed nothing and
was replaced by one whose every axiom is proved.

An axiom about an uninterpreted constant is a worse debt, because it can be
neither used nor refuted. In the case study the fidelity of the matrix model was
declared as a constant and its decay along a supercritical orbit as an axiom.
Over the constant the axiom constrained nothing, so no check could object;
about the fidelity the paper defines it is false, which a stepwise reading of
the paper found and a three-line computation confirms. Define the object first,
then state the property, so that the property is about something.

**Formalise the paper's model as the paper defines it.** A convenient variant
proves the variant consistent. Where an axiom forces a quantity, as an equation
axiom forces a spectral radius once the norm and the operation are fixed,
prove that the forced value is what the paper computes, then check the other
axioms against it across the whole state space, and quantify any refutation
over every completion the axioms allow. In the case study the paper's
multi-dimensional model, verified one dimension count at a time, violated a
monotonicity axiom across counts, for every admissible exponent.

**Instantiate every predicate a result is conditional on.** A family of results
conditional on a predicate that no model satisfies has not been shown to apply
to anything. In the case study the isotropy predicate that five principal
results rest on had never been instantiated; it now has three instances.

**Encode every axiom the paper states.** Compare the paper's list of axioms with
the fields of the encoding, one by one. In the case study a second axiom was
found stated in the paper and absent from the encoding: an operation the paper
defines as a special case of another was a free field. It is now a field with a
default proof, so every existing model supplies it without change.

**Encode a dichotomy as a dichotomy.** Where the paper states an axiom as
alternatives and labels results by the branch they need, a branch that is a
field of the axiom class is assumed by every result, including those the paper
proves in both. In the case study the unbounded growth-rate regime was a field,
so Theorems 1 to 4 and three parts of the explosion theorem, which the paper
states in both regimes, were machine-checked in one, and one of those parts was
in fact proved through the branch. The branch is now a class of its own, the
part is reproved without it, and the results that need the branch say so in
their pinned signatures. Each branch then needs a model of the whole axiom
system: a class with no instance makes every result about it vacuously true.
In the case study the saturating branch had none; the evidence offered for it
was a function on the reals with the right growth rate, which satisfies the one
axiom it illustrates and says nothing of the others. `IST.ConcreteModels.satRegime`
is now a self-acting cone in that branch, the results proved for both regimes
are applied there, and Proposition B.0, which needs the unbounded branch, is
proved to fail there, so the branch hypothesis is recorded as necessary.

**State the formal result as generally as the paper does.** A formal result
proved at one parameter value supports the paper's claim only at that value. In
the case study the scalar reduction was proved only at zero drive while the
paper used it at every drive. The drive is now part of the encoding and the
reduction is proved at every non-negative drive, with the special case derived
from it.

**[per paper]** the witnesses, the allowlist, and the list of predicates that
results are conditional on.

*Cost: hours per principal result for the witnesses; minutes for the allowlist.
Frequency: witnesses whenever a hypothesis changes, the allowlist every commit.*

---

## Negative controls on the formal checks

The layers above are checks, and the same question applies to them: shown to
run, or shown to work? The controls that apply here:

| control | what it breaks | what must fail |
|---|---|---|
| replace an existing proof, the whole tactic block, with `sorry` | completeness | the environment check, under `lake test` |
| alter a pinned footprint | the axiom record | `AxiomReport.lean` |
| add a binder to a pinned statement | the signature record | `SignatureReport.lean` |
| mark a declaration `unsafe` | kernel hygiene | the environment check |
| give a theorem an unused hypothesis | linting | `lake lint` |
| rename a declaration the paper cites | correspondence | the name check |
| make the paper unreadable | the reader's floor | the name check |
| remove the bridge from the audit's configuration | grounding | the dependency audit |
| drop an entry from the curated abstractions | grounding | the dependency audit |
| rename a listed bridge equation | grounding | the dependency audit |
| strip the root module of its imports | the build floor | the job-count floor |
| drop one import from the root module | import completeness | the import count |
| rename a declared axiom | the axiom allowlist | the environment check, under `lake test` |
| add one to a count the dependency figure prints | figure counts | the dependency audit |
| give the main library a glob that excludes its root module | import tracking | the build check |
| prove a fact by `native_decide`; rest a theorem on `Lean.trustCompiler` | the axiom closure | the environment check, under `lake test`, with a chain to the axiom |
| add a proof of `False` through a metaprogram under `debug.skipKernelTC` | kernel checking | the kernel replay |
| put `set_option debug.skipKernelTC` before a theorem | the escape-hatch record | the source scan |
| change a frozen statement; use a definition outside the axiom modules in one; rename a bound variable | the statement freeze | `StatementFreeze.lean`, under `lake test` |
| delete a guard row; record an unused hypothesis as necessary; cite a positive theorem as a counterexample; cite a refutation at one model, or one for another hypothesis; delete a definition's row | the rigour record | the rigour check |
| cite a positive theorem as a refutation; leave a lemma nothing uses | the reasoning record | the reasoning check |
| delete the record of one proof; change one word of a proof without reading it again | the proof-reading record | the proof check |
| name a cited work's authors wrongly beside its bracket; describe a work by "X et al." with no entry whose first author is X; put back an author and year beside a numbered citation | citation attribution | the reference check |
| invert a fraction in the LaTeX conversion; change a page in a converted entry | the conversion | the equation and bibliography comparisons |
| change a page in a BibLaTeX entry; renumber a heading; misspell a name beside a citation; edit the committed JAIR body | the JAIR derivation | `tex_jair.py --check` |

Two of these were written wrongly the first time and reported working checks as
broken. A control is code and needs the same scepticism as anything else: when
one reports a failure to catch, the first question is whether the mutation
actually falsified the property.

A control that reports a catch needs the same question. The `sorry` control
wrote `:= by sorry` on the header line and kept the tactic block below it; Lean
ended the block at `sorry` and rejected the next line, so the module never
compiled, and the control's pattern also accepted the compiler's warning
`declaration uses sorry`. For several releases it counted a parse error as a
catch while the environment check never ran. It surfaced only because the same
check, on a second development and a newer toolchain, read no proof at all
(`ConstantInfo.value?` returns nothing for a theorem there unless
`allowOpaque := true`), and the control there, which required the check's own
message, was caught for the wrong reason. The control now replaces the whole
block and accepts only the check's message; the check passes
`allowOpaque := true`, so a toolchain upgrade cannot blind it.

**Time the controls as well as the checks.** A control that rebuilds the whole
development is a control nobody runs, and the suite then shrinks to whatever is
cheap. In the case study the fast controls run in seconds and the Lean ones in
minutes once they target the right modules, which is the difference between a
suite that is run and one that is described.

**Prefer mutating leaf modules.** Editing a module that everything imports
forces a serial rebuild of the whole development, and no amount of parallelism
helps. A leaf rebuilds in seconds. Order the search for a mutation target by
how many modules import the candidate.

**Check a pin with the command that made it.** The printed text of a frozen
statement was generated with `lake env lean`, which ignores the lakefile's
`leanOptions`, and checked under `lake test`, which applies them; the option
`pp.unicode.fun` turned `=>` into `↦`, and the pin failed. Every control that
runs `lake test` then found its check already failing on the unmodified tree
and reported itself unable to apply, so the baseline rule caught it before any
control could pass.

**Probe the soundness of the checks themselves.** On the second development,
three probes passed every check that existed: a lemma proved by `native_decide`
(the axiom it adds has an internal name, which the declared-axiom check
skipped), a lemma resting on `Lean.trustCompiler` (nothing cited it, so no pin
saw it), and `theorem bad : False` added by a metaprogram with the kernel
check switched off (every environment query sees a well-typed theorem). The
closure check and the kernel replay were written for these, and the probes are
now controls in both suites.

---

## Mathematical rigour and the reasoning record

A kernel certifies that each step follows. A referee asks four more things of a
theorem, and v4.75 makes each mechanical:

- **Junk values.** Lean makes partial operations total: a quotient by zero is
  zero, the logarithm of zero is zero, natural subtraction stops at zero. Every
  partial operation in a principal statement, or in a definition it uses, has
  a guard in `RIGOUR.md`: a hypothesis, a lemma, or a reason the junk value is
  harmless. Theorem 4's natural subtraction is of the third kind.
- **Necessity of hypotheses.** The proof term says whether each hypothesis is
  used. A hypothesis recorded as necessary names a theorem whose statement is
  the failure of the result with that hypothesis removed, every other
  hypothesis kept and every cone quantified; the check confirms this up to
  definitional unfolding. The supercriticality hypotheses of Theorem 6 and
  Propositions B.0 and B.0b, the unbounded regime of Theorems 1 and 6(d) and
  Proposition B.0, the positive threshold and bounded comparability of
  Theorem 3, the bounded reverse comparability of Proposition 6.1 and the two
  active dimensions of Theorem 4 and Proposition D.1 name theorems of
  `IST/Necessity.lean` of that form, each refuted in a model. Four rows first
  named a refutation at one model, which leaves open whether that model meets
  the other hypotheses; the check, once it compared statements, reported all
  four. Thirteen hypotheses remain open, each with its reason. The supercriticality
  hypotheses of Theorem 4 and Proposition D.1 are unused, as Section 8.4
  says, and are recorded as unnecessary.
- **Definitions in statements.** Every definition of the development that a
  principal statement uses names a theorem that characterises it.
- **The statement freeze.** The principal statements are written again in
  `IST/Statements.lean`, in the vocabulary of the axiom modules alone; each
  theorem must prove its statement up to unfolding, and the printed statements
  are pinned. A reader who accepts the axioms reads that file and nothing else
  to know what was proved.
- **The reasoning record.** `ATTEMPTS.md` records the thirteen routes that did
  not work and what each taught, each refutation as a theorem; the check finds
  any declaration that no cited result, refutation or attempt uses. When it was
  first run it found fifty-six such constants.

`tools/check_rigour.py` and `tools/check_reasoning.py` check the two records
against the compiled environment, and `tools/replay_kernel.py` and
`tools/scan_source.py` the kernel and the sources.

---

## Files

| file | layer | generic? |
|---|---|---|
| `tools/check_build.py` | F1 | generic, given the floor and a lakefile.toml |
| `formal/ISTTest/Reports.lean` | F1, F6 | generic, given the namespace and the allowlist |
| `tools/checkdecls.py` | F2 | yes, given the floor |
| `tools/checkrefs.py` | F2 | yes, for a `.docx` bibliography |
| `formal/AxiomReport.lean` | F3 | per paper |
| `formal/SignatureReport.lean` | F3 | per paper |
| `formal/DepGraph.lean` | F4 | generic, given the namespace |
| `tools/depgraph.py` | F4 | generic, given roots and the curated list |
| `tools/blueprint_drift.py` | F4 | generic, given a blueprint and an edge file |
| `audit/extract.py` | F5 | generic for `.docx` |
| `verification/audit_arithmetic.py` | F5 | per paper |
| `formal/IST/NonVacuity.lean` | F6 | per paper |
| `audit/EQUATION_AUDIT.md` | 5, 6 | the record, per paper |
| `tools/replay_kernel.py` | F1 | generic |
| `tools/scan_source.py`, `audit/ESCAPES.md` | F1 | the script generic, the record per paper |
| `formal/IST/Statements.lean`, `formal/ISTTest/StatementFreeze.lean` | F3 | per paper |
| `tools/check_rigour.py`, `audit/RIGOUR.md` | F3, F6 | the script generic, the record per paper |
| `tools/check_reasoning.py`, `audit/ATTEMPTS.md` | F6 | the script generic, the record per paper |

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
