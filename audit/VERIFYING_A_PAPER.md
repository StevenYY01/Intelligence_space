# Verifying a mathematical paper

A protocol. Seven layers, numbered 0 to 6 with a supplement to the first
(0b), and the first is the one most often skipped.

This is the general document. It assumes only a paper. Where a formal
development accompanies the paper, a second set of layers applies and is
described separately in `FORMALISATION.md`; those layers extend these rather
than replacing them.

The protocol comes from auditing one paper. Of the errors it found, most were
in the paper and had nothing to do with its formalisation, which is why this
document exists apart from the other one.

---

## Layer 0 — The axioms and what they are worth

An axiom system that proves everything, proves nothing. One consistent only
with degenerate models says nothing about the intended subject. One whose
headline result restates an assumption has not derived it. None of this is
visible from checking the proofs, and all of it precedes them.

Eight questions. The first four have standard answers; the last four are where
papers fail quietly.

### Is the system consistent?

Exhibit a model. Not an argument that no contradiction has been found — an
object satisfying every axiom.

In the case study the models were a scalar cone and a multi-dimensional one,
and constructing them was not a formality: the first attempt required a field
that another result in the same paper proves incompatible with the axioms, and
the system was inconsistent at that point until the field was removed.

**A system with no exhibited model should be treated as of unknown status,
however long it has been worked with.**

**A model must be constructed, not declared.** In a later version of the same
case study the multi-dimensional model was found to be supplied by seven
declared assertions that it satisfied the axioms. Two of them were false, and
are now refuted by proofs. The model had witnessed nothing for as long as it
existed, while every report listed its assertions correctly. It was replaced by
a model in which every axiom is proved.

**A model must be the paper's model.** The paper's own multi-dimensional model
was verified "for isotropic states", one dimension count at a time. Its
self-application changes the dimension count, so no single count is closed
under it, and once formalised exactly as written, with the spectral radius
that the equation axiom forces, it violated a monotonicity axiom across
counts. The formal "isotropic model" that had stood as its witness was a
different construction that kept the count fixed. Formalise the model as the
paper defines it, compute what the axioms force, and check every axiom across
the whole state space, not only on the slice the paper's verification used.

### Is it non-trivial?

A model is not enough; it must be a model in which the interesting cases occur.
An axiom system for phase transitions that admits only models without a phase
transition has been satisfied and not used.

Exhibit witnesses for each regime the paper discusses. In the case study these
were an explicitly subcritical state, an explicitly supercritical one, and the
realised phase structure between them.

### Is each axiom independent?

An axiom derivable from the others is not an axiom, and listing it inflates the
apparent strength of the system.

For each axiom, exhibit a counter-model: an object satisfying the others and
failing that one. In the case study two axioms were shown independent this way,
and one was found to be *not automatic* — spectral attainment, which a
counter-model showed the other axioms do not force.

### Is each axiom used?

The reverse of independence, and easier to check. An axiom no result depends on
is either dead or a sign that something was assumed and then proved another way.

In the case study one axiom was removed after it was found that nothing used
it. An unused axiom is usually the residue of an earlier version of the
argument.

**Where a formal development exists this is nearly mechanical, and the near is
important.** Reading the dependency edges and asking which axioms appear in no
closure gives false positives, because the edges do not record every use: a
reference consumed by a tactic, one absorbed by definitional equality, and one
that appears only where an instance is constructed all leave no edge. In the
case study that method reported sixteen axiom fields as unused. Searching the
source as well brought the number to zero.

The check that works is the union of two: a field is used if it appears as the
target of a dependency edge **or** if it appears in the source beyond its own
definition and the instances that must supply it. Only fields absent from both
are worth reading.

Seven fields in the case study were absent from the edges and present in the
source only where the two concrete models satisfy them. That is not a defect —
an axiom system should contain conditions that constrain its models and not
only conditions its theorems invoke — but it is worth knowing, because removing
such a field breaks no proof and weakens the system.

### Does a headline result restate an assumption?

**This is the axiom-level failure that most resembles a proof of a theorem.**

In the case study, the framework's motivating claim — that an arbitrarily small
advantage amplifies without bound — turned out to be *equivalent* to one of two
growth regimes the axioms permit, by a proposition in the paper's own
appendix. The claim is therefore not a prediction of the axiom system but a
restatement of a choice made inside it.

The result remains true and remains worth stating. What changes is what it
establishes: an implication rather than a consequence. The paper now says so
where the theorem is stated, and says which parameter would decide between the
regimes and that it has never been measured.

**Check every headline result against the axioms it uses.** If it is equivalent
to one, the paper should say so, in the same place the result appears, not in a
remark elsewhere.

### Can each theorem's hypotheses be met?

A theorem whose hypotheses nothing satisfies is true and says nothing. Checking
the proof cannot reveal this, since an implication from an unsatisfiable premise
is valid; a proof assistant accepts it as readily as a human referee. A theorem
can also be non-empty in general and empty in every model the paper applies it
to.

For each principal result, exhibit an object satisfying all of its hypotheses
at once, in a case where the conclusion says something. Then check the
hypotheses in each model the paper applies the result to.

In the case study a convergence theorem assumed a bound along every orbit. The
bound fails in both models the paper had used, the scalar one on which its
numerical sections rest among them: along a supercritical orbit the bounded
quantity grows without limit. A model was built in which the hypotheses hold,
so the theorem is not empty, but the paper's discussion had applied it where it
does not apply. Every proof involved was correct.

The consequence ran further than the theorem. The paper's tables of window
lengths had been computed in a comparability structure that holds the bounded
quantity constant, which is the hypothesis, assumed. In the scalar model's own
comparability the window never closes. The tables reproduced exactly, and said
nothing about the model the text attributed them to.

**Exhibit the witness. Where a formal development exists, state it as a theorem
whose conclusion is the hypothesis set, so that a change to the hypotheses
breaks it.**

### Which axioms carry which results?

Build the map. In the case study it turned out that one assumption — isotropy —
was load-bearing for five of the principal results, because all of them require
a scalar reduction to close, and that reduction requires it.

Two things follow from having the map. A reader can see what a doubt about one
axiom costs. And the author can see which assumptions deserve the most
defending, which is not always the ones that look strongest.

Where the map shows an assumption carrying most of the paper, say so. The case
study has a section headed "Load-bearing assumptions not derived from the
axioms" for exactly this.

### Are the axioms compatible in every combination the paper uses?

Not all incompatibility is inconsistency. A system can be consistent while
particular combinations of its axioms and its modelling choices exclude each
other.

The case study has a trilemma: at most two of isotropy, a criticality property
of a decomposition, and a compatible gauge can hold together. Finding it
required asking what happens when all three are assumed, which no proof in the
paper had reason to do.

**Look for such results deliberately.** They are the sharpest thing an
axiomatic paper can contain, and they are found by asking which combinations
have never been assumed together rather than by following the proofs.

### What the axioms do not establish

State it. That the axioms are consistent, non-trivial and independent says
nothing about whether they describe anything. In the case study the parameter
that would decide the framework's central question has never been measured, and
the paper says so in the section that would otherwise read as prediction.

*Cost: days, and it is the most valuable time in the protocol. Frequency: once,
early, and again whenever an axiom changes.*

---

## Layer 0b — What the document says about itself

Comments, docstrings and section notes are assertions that nothing maintains.
Change the code and the compiler objects; change the comment and nothing
happens. They drift, and they drift in the direction of describing an earlier
version.

Three instances from the case study, all found by asking the environment rather
than reading:

**A file-level comment claimed a property of the file.** Twenty-five source
files carried a line saying the file contains no incomplete proofs. The claim
was true. But a check that searched the source for the word counted those very
comments, so the more carefully a file was annotated the worse it scored, and
the search reported twenty-five problems where there were none.

**A doc comment described a theorem the declaration did not state.** It spoke
of doubly exponential growth of a norm ratio; the declaration was an algebraic
rewriting of an identity, mentioning neither norms nor growth. The
correspondence appendix had already been corrected on this point by hand; the
comment had not.

**A doc comment carried a stale cross-reference.** It named the result as
Theorem 3 of Section 7.2; in the paper it is Theorem 4 of Section 8.4.

The paper does the same to itself. In the case study two proposition numbers
each named two results, and an appendix restated a version of a proposition
the body had replaced, with a later proof relying on the old version. Check
mechanically that each number names one statement and one displayed equation,
and that every restatement carries the title of the statement it repeats.
Read text out of a Word file one paragraph at a time: a pattern for the text
element that also matches tab and table elements returns markup, and joining
the runs of a whole document with spaces splits names that Word broke across
runs.

The rule that follows is not that comments should be removed. It is that no
check may take a comment as evidence, and no reading may take a comment as a
statement of what the code does. Where a comment makes a checkable claim, check
it against the artifact; where it makes an uncheckable one, treat it as
commentary.

*Cost: hours. Frequency: once, and whenever a numbering changes.*

---

## Layer 1 — The equations

Every numbered display equation, classified and checked.

This layer exists because checking at the level of *results* does not reach the
level of *equations*, and an equation inside the proof of a correct theorem can
be wrong without anything noticing.

The classification:

| class | what to do |
|---|---|
| definition | nothing to verify; check consistent use |
| recomputable | recompute it, as a script that exits non-zero |
| derived by hand | read it against what it is derived from |

**Recompute everything recomputable.** Closed forms against iteration,
identities against random instances, tabulated numbers against simulation. A
script, not a session: a session's result cannot be rerun after the paper
changes.

In the case study this found an equation that returned no value at the paper's
own parameters. The intermediate step of its proof was correct; the
transcription into the displayed formula inverted a fraction and moved a term
across it. It was found by computing a figure that used it.

**Read every hand-derived equation against its neighbours.** The case study's
findings here were: two sentences giving opposite conditions on the same
quantity; a duration compared on the strength of an ordering in time; three
component domains that do not compose; a distribution claim contradicting a
theorem two pages earlier; a ratio said to be preserved when it is only
bounded.

None of those is subtle. All survived several readings of the paper, because
reading a paper through and checking an equation against its neighbours are
different activities.

*Cost: days for a paper with a hundred equations. Frequency: once, before
submission.*

---

## Layer 2 — The proofs

Every proof, with each inference written out as a claim and its premises named,
so that a missing premise shows.

Not read for plausibility. Written out.

Both findings in the case study had the same shape: **the conclusion correct,
the stated reason covering only a special case.** A fixed-point condition that
holds in the absence of a drive, used to rule out behaviour under a drive; a
second-order term said to be controlled by a restriction that does not control
it at the paper's own largest tabulated parameter.

A third, found earlier and by the same method, was a step omitted entirely: the
proof concluded from a derivative being positive that a point was not a
maximiser, which needs information about a neighbourhood the proof never
supplied.

Start with the longest proofs. In the case study six of forty-one accounted for
more than half the words and contained every finding.

*Cost: days. Frequency: once, before submission, and again after any change to
a definition.*

---

## Layer 3 — The numbers

Every numerical claim, recomputed independently. Independently means from the
definitions in the paper, not by rerunning the script that produced them.

The case study's findings: a constant wrong by a factor of two, and three
distances wrong in the fifth decimal place. Neither was visible in the prose;
both were found by recomputing.

Three rules.

**Recompute from the definitions, not from the earlier computation.** Rerunning
a script confirms the script is deterministic.

**Check the asymptotics as well as the values.** In the case study a tabulated
number differed from its first-order prediction by eighteen per cent, which was
correct — the second-order term is not negligible at that parameter — but the
prose said the step size kept the second-order term from dominating, and at
that parameter it reaches two fifths.

**A number that agrees to more places than the method supports is a warning.**
It usually means the same code produced both.

*Cost: hours. Frequency: whenever a number changes.*

---

## Layer 4 — The references

Every entry checked element by element against the primary record: authors,
title, venue, volume, issue, pages, year, identifier.

This is tedious and it is where the case study found the most errors of any
single layer: twenty-six of forty-six entries needed correction and five were
errors of attribution rather than of detail. Two cited an arXiv identifier
belonging to a different paper. One named an author who did not write the work
while omitting its first author. One attributed a single-authored monograph to
three people.

**Then check the claims, not only the entries.** A correct citation attached to
a wrong claim about the source is worse than a wrong citation, because it looks
checked. In the case study twelve sources were read for what the paper says
about them, and the corrections included: a simulation result described as a
proof, a deterministic framework described as stochastic, a withdrawn paper
cited without its status, an interval described as a range when it was a
confidence interval, and a result attributed to the wrong author among several.

**Then compare the text with the corrected entries, mechanically.** Correcting an
entry does not correct the sentences that name it. In the case study the entry
of the single-authored monograph was corrected at this layer, and the text went
on crediting it to three people, in two places, for several more versions;
three citations of another entry shortened its first author's compound surname.
Neither is visible from the reference list. A check that reads the names written
beside each bracket and compares them with the entry's authors found both in
seconds (`tools/checkrefs.py` in the case study). The same check found the
worse problem: a source described as "Bertrand et al." with no bracket and no
entry. A source with no entry is invisible to every check that starts from the
reference list, including a reading of each cited source, and this one was
described as establishing a threshold it does not establish.

**Check whether anything cited has been withdrawn or corrected.** One source in
the case study had been withdrawn by its own author after an error was found in
its central proof. It is still cited, with the status noted, because the text
discusses it as an example rather than relying on it.

*Cost: a day for fifty references. Frequency: once, and again if the paper
sits unpublished for a year.*

---

## Layer 5 — The scripts, and whether they can fail

Re-run every verification or analysis script as a set, and then ask of each the
question that matters: **can it fail?**

Running them is the easy half and it is where a first pass stops. In the case
study fifteen of sixteen ran, one had been crashing since it was written, and
that looked like the whole finding. It was not.

### The question that found the rest

A script that collects failures, prints the word FAILED, and returns success
has been running all along and checking nothing. Nothing downstream can act on
it: a caller keying on its exit status is keying on a constant.

Six scripts in the case study did exactly this. Between them they were
reporting **seventeen failures that no caller could see**, and had been since
they were written. Every one of them was named `verify_something`.

The failures turned out to concern superseded definitions rather than the
current paper — expected values copied from an earlier model, limits asserted
against finite approximations, a branch of the axiom system that was not taken.
That is a relief and not an exoneration. Had one of the seventeen been real,
nothing in the project would have surfaced it, and the noise of the other
sixteen would have buried it if anything had.

### Negative controls

The only way to know a check works is to break the property it guards and
require the check to fail. Software calls this mutation testing; the discipline
is the same whatever it is called.

Four rules, each learned by getting it wrong:

**The mutation must falsify the property, not perturb a parameter.** A first
attempt changed the drive in a set of arithmetic checks from one hundredth to
one fiftieth and concluded the checks were broken. Identities hold at every
parameter. What falsifies a closed form is changing its exponent.

**The mutation must edit existing code, not append new code.** A first attempt
appended a theorem with an incomplete proof, and appended it past the file's
`end`, so it carried no namespace prefix and the check — which filtered on the
prefix — could not see it. That miss was itself a finding about the filter, but
as a control it proved nothing.

**Restoration must be verified by hash, not by eye.** A hand-run `sed` in one
of these experiments left a threshold at a changed value, and four rounds were
then spent investigating a discrepancy that the experiment had created.

**A check with no control is unverified, not passing.** Report it as such and
let it affect the exit status, or the suite will quietly shrink to the checks
that were easy to break.

### Running time is a property of a check

A check that takes seventeen minutes will not run before a commit, will not run
in continuous integration, and will not run at the moment somebody doubts a
result. It sits in the directory, and the difference between that and not
existing is small.

This is the other face of the rule about scripts that crash. One occupies the
place where a guarantee would be; the other is a guarantee nobody collects.

**When shortening a check, the test is that the conclusion does not change.** In
the case study a search over a parameter region used fifteen hundred restarts
per optimisation and took seventeen minutes. Reduced to a hundred and twenty it
takes under two, and the five numbers it reports agree to five significant
figures — the supremum still grows through twenty orders of magnitude across
the regions searched, which was never a marginal signal.

Had the conclusion changed, the honest response would have been to restore the
original count and record the check as one that runs on demand rather than
routinely, not to pretend it is fast. Keep the thorough setting reachable
behind a flag either way.

### What the audit of a script directory should produce

Three kinds of file, in three places, each saying which it is:

**Checks.** They assert, they exit non-zero, and each has a control showing it
does.

**Reports.** They print. That is a legitimate thing to be — a table regenerated
for a reader to compare against the paper is useful — but the first line of the
docstring must say the script cannot fail, and the name must not claim
verification.

**Process evidence.** Scripts pinned to definitions that have since changed.
Keep them, because they are the record of what was tried; move them out of the
way, because in the main directory they look like guarantees. Their failures
should be left visible rather than silenced: silencing them makes them look
like passing checks on current work, which is the original mistake in a new
form.

*Cost: an hour to run, a day to audit properly. Frequency: before submission,
and after any change to a definition.*

## Layer 6 — The interpretive passages

Sections that read the framework against the world. Nothing in them is
derivable, so the question is not whether they are correct but whether each
marks its own status.

Check that every such passage says what it is: a conjecture, a reading, an
empirical claim, a consequence conditional on something unmeasured. The case
study's interpretive sections were better marked than expected and this pass
found nothing to correct, which is worth recording as a result.

**Record a pass that finds nothing as a pass that found nothing.** Manufacturing
a finding to justify the effort defeats the exercise, and a clean pass is
information.

*Cost: hours. Frequency: once.*

---

## What to expect

Twelve distinct kinds of check were applied to one paper. Every kind found
something, and no kind found what another kind found. The last kind opened was
still productive.

**The number of channels applied predicts findings better than the depth within
any one of them.** If a layer here seems redundant with one already run, that is
the reason to run it rather than to skip it.

## What this does not do

It does not establish that a paper is correct. It establishes that specific
kinds of error were looked for and that some number were found.

Layer 0 reaches further than the rest — an inconsistent or vacuous axiom system
is a defect the protocol can find — but it does not reach the question of
whether the axioms describe anything. That is a question for measurement, and
the honest response is to say what measurement would settle it.

## The record

Write down what was checked, by what means, and what was found. Write down what
the audit does not establish. Record the passes that found nothing.

A paper that has been through this and says so is making a checkable claim. One
that has been through it and says nothing has spent the effort and kept the
benefit to itself.
