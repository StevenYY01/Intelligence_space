# Equation-level audit

*A record of what has been checked in this paper, by what means, and what has
not. Started after Equation (B.9) was found to be misstated; the audit exists
because that error survived every check then in place.*

Paper: `paper/intelligence_space_v4_71.docx`
Development: tag `v4.71`
Audit scripts: `audit/`

---

## Why this document exists

Equation (B.9) was wrong. The intermediate step of its own proof was right, and
the transcription into the displayed equation inverted a fraction and moved a
term across it, leaving a formula that returns no value at the paper's own
parameters and carries no dependence on the quantity the tables of Section 10.3
vary. A Lean declaration was listed against it; that declaration established
only that a certain real expression is exceeded by some natural number.

Five checks were in place when this happened. The build had no incomplete
proofs; the axiom footprints were pinned and clean; every Lean name in the
paper resolved; the dependency audit reported the declaration as deliberately
abstract with a stated reason; the signatures were pinned. All five passed.

The error was found by computing a figure.

The lesson is that checks at the level of *numbered results* do not reach the
level of *displayed equations*. A result can be formalised while an equation
stated in its vicinity is wrong, and the correspondence appendix will not
notice, because it maps results to declarations rather than equations to
anything.

This audit therefore works at the level of equations.

---

---

## Method

Every numbered display equation is extracted from the document with the prose
around it. Each is then placed in one of four classes.

**Definition or axiom.** The equation introduces notation or states an
assumption. There is nothing to verify; what matters is that it is used
consistently, which is a separate question.

**Machine-checked.** A Lean declaration states this equation's content, and the
correspondence has been read rather than inferred from the name. Reading it is
the point: (B.9) had a declaration whose name matched and whose content did
not.

**Numerically verified.** A script in `verification/` reproduces the equation's
content, or the equation is arithmetic that has been checked directly.

**Neither.** The equation appears in prose, is derived by hand, and has not
been checked by any mechanism. This is the surface where errors of the (B.9)
kind can survive.

---

---

## First pass: the arithmetic

### Arithmetic verified directly

Each of these was recomputed from the definitions in the paper, independently
of any earlier script.

| Equation | Content | Result |
|---|---|---|
| (30) | ceiling equals `i_c (1+α)^(−1/α)` | agrees with the numerical maximum of the sustainment function over nine parameter pairs |
| (31) | separation time `∼ C ln(ln M / ln(1+ε))` | same expression as (B.8) |
| (49) | comparability functional `⟨⟨i,j⟩⟩ = i^((1+β)/2) j^((1−β)/2)` | consistent with (50) |
| (50) | `⟨⟨i,j⟩⟩ = ⟨⟨j,i⟩⟩ (i/j)^β`, so `φ(r) = r^β` | ratio equals `(i/j)^β` exactly, on four parameter pairs |
| (54) | `d_{n+1} = d_n + C(d_n,2) = d_n(d_n+1)/2` | the two forms agree exactly for four starting dimensions over five steps |
| (60) | `A^{α/2} A A^{α/2} = A^{1+α}` | holds on six random symmetric positive definite matrices |
| (61) | `A^{⊛n} = A^{(1+α)^n}` | iterated self-action agrees with the closed form |
| (62) | spectral radius is `μ_max(A)^{(1+α)^n}` | agrees to nine significant figures |
| (B.3) | telescoping sum of `(n−N)` copies of `ln c` | exact |
| (B.6), (B.7) | `R_{n+1} = R_n^{1+α}`, so `R_n = (1+ε)^{(1+α)^n}` | iterated agrees with closed form to twelve places |
| (B.8) | separation time `τ = ln(ln M / ln(1+ε)) / ln(1+α)` | substituting τ returns the target ratio exactly |

### A consequence for a figure

Equation (50) settles a question the figures raised. Axiom IV.2 makes `φ`
strictly increasing, and (50) identifies it as `r^β` with `β > 0`. An earlier
draft of Figure 1(b) plotted `r^{−1}`, which is decreasing, and therefore
showed the asymmetry running the wrong way: it suggested that the more capable
agent comprehends the less capable one *worse*. The figure was corrected before
publication; the equation is what settled which direction is right.

### Corrected in this pass

| Equation | What was wrong |
|---|---|
| (B.9) | fraction inverted and a term moved across it; no value at the paper's own parameters; no dependence on the initial excess, which the tables of Section 10.3 vary. Replaced by the form derived from the paper's own intermediate step, which reproduces those tables. |

---

---

## Second pass: the limit and convergence statements

Eight equations were read against the Lean declarations attached to them. Three
findings, two of them substantive.

### The reverse comparability, Section 6.3

The paragraph after Equation (27) said the reverse comparability *remains
bounded away from zero*. The hypothesis paragraph directly above it says the
argument requires that quantity to be *bounded above*. They concern the same
quantity and point in opposite directions.

The proof needs the upper bound: comparability in the two directions differs by
the factor `φ`, and driving that factor to zero forces the product to zero only
if the other factor does not grow without limit. The Lean statement of
Proposition 6.1 carries the upper bound, `∃ M > 0, ∀ n, comp (j n) i ≤ M`, and
so does the hypothesis paragraph, which was added when the same gap was found
in Theorem 3. The sentence after Equation (27) was left over from before that
addition and has been replaced.

### Quantifiers in Theorems 3 and 4

| | paper | Lean |
|---|---|---|
| Eq (37) | `φ(‖i_H‖/‖i_AGI^⊛n‖) → 0` | `∀ θ > 0, ∃ N, comp iH (orbit N) < θ` |
| Eq (38) | `K(i_AGI^⊛n) − K(i_H) → ∞` | `∀ M, ∃ N, count (orbit N) − count iH > M` |

The Lean statements say every threshold is eventually crossed. The displayed
equations say the sequences converge. The two agree when the sequences are
monotone, and they are, but the monotonicity comes from Proposition B.0 and
from the construction of the dimension count rather than from the checked
statements. A note recording this now appears in Section 8.3.

This is the same shape as the (B.9) failure and a milder instance of it: the
formal statement is weaker than the displayed equation, and the correspondence
appendix, which maps results to declarations, does not show the difference.

### Super-exponential growth

`SuperExponentialGrowth seq` unfolds to `∀ c > 1, ∃ N, ∀ n > N, seq n > c ^ n`,
which is growth faster than any geometric sequence. That is what Proposition
B.0 claims and what the surrounding text says; the doubly exponential rate
appears only in the power-law model of Proposition B.1, and the paper keeps the
two apart. No discrepancy.

### Not resolved

Equation (D.2) writes the dimension ratio tending to zero. The Lean counterpart
establishes that the difference diverges. With the observer's dimension count
fixed the two are equivalent, but the equivalence is neither formalised nor
stated. Left open.

---

---

## Third pass: the structural definitions

Eight equations that introduce structures rather than assert facts. What
matters for these is not arithmetic but whether the definition supports the use
made of it. Two findings, one of them a step that does not follow.

### The safety window comparison, Equations (45) and (46)

Equation (45) defines the safety window as the interval from the present to the
first time the capability exceeds the larger of the deception and self-modelling
thresholds. Equation (46) asserted that this window is shorter than the
alignment window, on the ground that both thresholds lie below the critical
capability.

That does not follow. The alignment window of Theorem 3 is measured from the
crossing of criticality; the safety window ends before the crossing. The two
intervals are consecutive and disjoint, and an ordering in time is not an
ordering in duration. A system could take a thousand steps to reach the
deception threshold and lose comprehension five steps after crossing, and every
premise would hold while the conclusion failed.

What does follow, and is the point being made, is that the safety window has
already closed when the alignment window opens. The text now says that, and
records that the relative durations depend on quantities the paper does not
relate: time to the deception threshold depends on the drive, survival of
comprehension after crossing depends on the excess at crossing.

The same sentence appeared twice, in Section 8.7 and in Appendix F, and both
have been corrected.

### The CMO composition, Equation (40)

The decomposition is written as a composition of three operators, and the
domains given for them did not compose: compression was said to map
environmental data to internal representations and self-modelling to map the
system's state to a representation of itself, so the output of the first was
not the input of the second.

Nothing caught this because the composition is not formalised. The Lean
structure carries three norms rather than three operators, and Proposition 8.1,
which bounds the self-modelling norm by the compression norm times a
projection, is a statement about norms. The wording has been adjusted so that
each component receives what the previous one produces, which is what
Proposition 8.1 already assumes.

### The remaining structural equations

Equations (34), (42), (43) and (44) define the self-optimization operator, the
improvement loop, the deception threshold and the observational gauge. Each was
read against its use and no discrepancy was found. The deception threshold is
defined qualitatively, which the paper already flags in the remark on Corollary
8.1 as the weakest link in that chain.

---

---

## Fourth pass: the remainder

Fourteen equations. Two findings, one of them a claim that contradicts a
theorem two pages earlier in the same paper.

### The predicted distribution, Equation (33)

Section 7.2 said the subcritical regime has a unique absorbing boundary at norm
zero, so subcritical mass concentrates near the origin. Theorem 1, established
in the preceding section, has driven subcritical orbits converging to the
sustained level the drive supports, and Theorem 2 bounds that level by the
ceiling, four ninths of the critical capability in the power-law model. Only
undriven orbits go to the origin.

The prediction has been restated to follow from those two results: subcritical
mass concentrates on the interval from zero to the ceiling, and the interval
from the ceiling to the critical capability is empty in the steady state. That
emptiness is a sharper prediction than the original and is the observable
content of Theorem 2, which is what the section was reaching for.

### Stage 0 of the cascade, Equation (16)

The baseline case, a fixed external operator, was said to preserve the ratio of
norms between any two states. It does not. The operator that doubles one
coordinate and fixes another takes two unit states from ratio one to ratio
sixteen in four steps.

What the argument needs is weaker and true: the ratio stays bounded rather than
diverging, so no state pulls away from another without limit. That is the
contrast with the self-acting case, where the ratio diverges doubly
exponentially. The sentence appeared twice in the setup of Stage 0 and both
have been corrected.

### The rest

Equations (10), (32), (55), (B.4), (B.5), (C.1), (D.1), (F.1), (F.4) and (F.5)
were read against their surroundings. They are definitions, model verifications
carried out explicitly in Section 9, or statements of the propositions proved
immediately below them. No discrepancy was found.

---

---

## Fifth pass: the prose proofs

Forty-one proofs, two thousand seven hundred words. Six of them account for
more than half of that, and those six were read first, step by step, each
inference written out as a claim with its premises named so that a missing
premise would show.

Two findings.

### Theorem 1, the exclusion of a bounded orbit above criticality

The proof said a bounded increasing orbit would converge to a fixed point at
which the spectral radius equals one, which is the critical capability, and
that a sequence increasing from above cannot converge there.

The spectral radius equals one at a fixed point of the *undriven* map. Under a
drive, a fixed point satisfies `rho(L) = 1 - eps/L`, strictly below one. At
drive five hundredths in the power-law model the fixed point sits at 0.0676
with spectral radius 0.26.

The conclusion holds: a spectral radius below one places the level below the
critical capability, since the radius is increasing and reaches one there. The
reason given held only for the undriven case, and the proof now gives the one
that covers both.

### Proposition 8.2, the role of the step-size restriction

The proof said the restriction on the step size ensures the second-order term
does not dominate over the accepted set. The first-order term falls off as the
inverse square root of the dimension; the second-order term does not depend on
the dimension. At a fixed step size the second-order share therefore rises with
dimension.

At the three dimensions the proposition tabulates it is four thousandths, four
hundredths and two fifths. The last is not a small correction, and it is
precisely what separates the tabulated value at one hundred thousand dimensions
from the first-order prediction: 2.058 millionths against 2.523.

The tabulated numbers are right. Simulation reproduces the first two to within
two parts in a thousand, and the exact expectation of the absolute cosine
accounts for all three. What was wrong was the sentence describing why the step
size is restricted.

### The remaining proofs

Theorem 2, Proposition 8.3 and Proposition B.1b were read in full; the shorter
proofs were read against the statements they establish. No further discrepancy
was found. Theorem 2's proof already carries the correction made when the
formal development exposed the missing right-neighbourhood step, and says so.

---

---

## Sixth pass: the interpretive claims

Sections 7.3, 10 and 11 read the framework against the world. None of that is
derivable, and the audit could only ask whether each passage marks its own
status. Section 7.3 marks its status at the head, in a paragraph that says
plainly that what follows is not among the results. Section 10's predictions
are individually labelled by how testable they are. Section 11.3 groups its
items by what would take to discharge them.

Two claims elsewhere were not marked, and both were stronger than the results
they rested on.

### The uniqueness claim, Section 8.5

The text said the framework implies that maintaining the observer within the
system's level is *the only* structurally stable safety strategy.

That contradicts the standing note added after Theorem 4, which says a
constraint mechanism expanding with the system is outside the theorem's scope
and that constructing one is a research programme the theorem does not
foreclose. Theorem 4 rules out fixed-dimensional constraints imposed after the
fact; it does not enumerate the alternatives. The claim now says that one
strategy is structurally stable and that the framework does not establish it is
the only one.

The contradiction was created by the note, in the sense that the note is what
made it visible. Before it, the two passages were separated by twenty pages and
nothing connected them.

### The safety window comparison, a third time

Section 8.7 said the actual safety window is shorter than the alignment window
of Theorem 3. This is the error corrected at Equations (45) and (46) appearing
in a third place: the windows are measured from different origins, so their
order in time is not an order in duration. Corrected in the same terms.

That the same mistaken inference occurred three times in one paper is worth
recording. It is the kind of claim that reads as obvious and is not, and
correcting it in one place does not find the others.

--- Sections 7.3, 10 and 11 read the framework
against the world: what the growth regimes would mean, what would count as
measuring the parameter, what the results imply for how alignment work should
be sequenced. None of that is derivable and none of it has been audited here.
What can be done is to check that each such passage marks its own status, which
Section 7.3 does explicitly and the others do less consistently.

---

---

## Seventh pass: the verification scripts themselves

Sixteen scripts sit in `verification/`. They were written across several
revisions and none had been re-run as a set. Running them was the seventh
channel, and it produced the tenth finding.

Fifteen ran. One, `verify_cmo_gauge.py`, crashed on a division by zero and had
been crashing on every run since it was written. It sat in the directory
looking like a guarantee and providing none.

The crash hid two further problems.

**Its assertion pointed the wrong way.** Section P4 searched for the
quasi-triangle constant of the CMO realisation and asserted that the constant is
finite and below three. Proposition 8.3, the gauge trilemma, says that under
isotropy and CMO criticality the distance of Equation (4) does *not* satisfy the
quasi-triangle inequality with a finite constant on that cone. The script was
checking for the negation of what the paper proves, and the large values it
found were evidence for the proposition rather than against it.

Rewritten as the test the proposition calls for, whether the supremum grows with
the region searched, it now reports:

| log-range | supremum found |
|---|---|
| 3 | 3.43 |
| 6 | 64.2 |
| 12 | 2.58 × 10^4 |
| 24 | 4.20 × 10^9 |
| 48 | 1.11 × 10^20 |

No finite constant. This is the first numerical evidence for Proposition 8.3,
and it exists only because the crash was investigated rather than the script
archived.

**Its table put two realisations side by side.** The last column carried the
constant 1.2293, which is the sharp constant of the scalar realisation verified
in Appendix E. That realisation and the CMO one are different objects, and
printing them in one table invited the reading that they are comparable.

A third, smaller problem: a check in Section P2 asserted that the gauge tends to
zero as any coordinate does, *regardless of the others*. The gauge is a
geometric mean, so a coordinate growing without bound offsets one shrinking to
zero — which is exactly the compensation law that Section P3 of the same script
verifies and reports as passing. The two sections contradicted each other. The
assertion now says "with the others bounded", which is what holds.

---

## Position

| | count |
|---|---|
| numbered display equations | 92 |
| definitions and axiom statements | 42 |
| checked | 50 |
| unchecked | 0 |
| prose proofs read | 41 |
| interpretive sections read | 7 |
| verification scripts re-run | 16 |

Ten findings across seven passes:

| | where | what |
|---|---|---|
| 1 | (B.9) | fraction inverted; no value at the paper's own parameters |
| 2 | Section 6.3 | two sentences giving opposite conditions on the same quantity |
| 3 | (37), (38) | the machine-checked statements are weaker than the displayed limits |
| 4 | (46) | duration compared on the strength of an ordering in time |
| 5 | (40) | the stated domains of the three components do not compose |
| 6 | (33) | contradicts Theorem 1 and Theorem 2 of the same paper |
| 7 | (16) | ratio said to be preserved when it is only bounded |
| 8 | Theorem 1 proof | the undriven fixed-point condition used for the driven case |
| 9 | Prop 8.2 proof | second-order term said to be controlled when it reaches two fifths |
| 10 | `verify_cmo_gauge.py` | crashed on every run; asserted the negation of Proposition 8.3; two sections of it contradicted each other |

None of the ten was found by reading the paper through. Each came from
computing something, from placing a displayed equation beside the statement
that was supposed to formalise it, or from writing an inference out with its
premises named.

---

## What this audit does not establish

That the paper is now correct. It establishes that every numbered equation and
every proof has been examined once, by someone looking for specific kinds of
error, and that nine were found.

The remaining uncertainty is of a different kind. Whether the axioms describe
anything is a question for measurement, not for checking, and Section 10 says
what would settle it. Whether the framework is the right one is a question of
judgement. Neither is reachable from here.

What can be said is narrower and worth saying plainly: at the start of this
audit the paper had passed a build with no incomplete proofs, a clean axiom
report, a name-resolution check, a dependency audit and a set of pinned
signatures, and it still contained nine errors of the kinds listed above. Every
one of those checks was doing its job. None of them was looking at equations.
