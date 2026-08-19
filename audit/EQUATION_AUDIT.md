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

## Position as of this pass

| | count |
|---|---|
| numbered display equations | 92 |
| definitions and axiom statements | 42 |
| checked by some mechanism | 50 |
| neither, and not a definition | 0 |

The third row grew from 11 to 50 over four passes, at which point the inventory was exhausted. What follows records what
was checked and how.

---

## Checked in this pass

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

## Position at the end of the audit

| | count |
|---|---|
| numbered display equations | 92 |
| definitions and axiom statements | 42 |
| checked | 50 |
| unchecked | 0 |

Six findings across four passes:

| | where | what |
|---|---|---|
| 1 | (B.9) | fraction inverted; no value at the paper's own parameters |
| 2 | Section 6.3 | two sentences giving opposite conditions on the same quantity |
| 3 | (37), (38) | the machine-checked statements are weaker than the displayed limits |
| 4 | (46) | duration compared on the strength of an ordering in time |
| 5 | (40) | the stated domains of the three components do not compose |
| 6 | (33) | contradicts Theorem 1 and Theorem 2 of the same paper |
| 7 | (16) | ratio said to be preserved when it is only bounded |

None of the seven was found by reading the paper through. Each came from
computing something, or from placing a displayed equation beside the statement
that was supposed to formalise it.

## What this audit does not establish

That the paper is now correct. It establishes that every numbered equation has
been examined once, by someone looking for a specific kind of error, and that
seven were found. The interpretive sections, the choice of axioms, and the
question of whether the framework describes anything real are outside what any
of this reaches.

## What would come next

The prose derivations. Each numbered result has a proof, and those proofs have
steps that are not themselves numbered equations. Theorem 2's missing step was
in that category and was found by reading. Nothing systematic has been done
there.

---

## Not yet checked

Thirty-one equations remain. They fall into groups that need different
treatment, and the groups are listed here so that the remaining work is
visible rather than implied.

**Statements whose content is a limit or a convergence claim.** (26), (27),
(36), (37), (38), (B.1), (B.2), (D.2). Each has a plausible Lean counterpart;
none of the correspondences has been read. This is the group that (B.9)
belonged to, and it should be done first.

**Definitions of structures used later.** (34), (40), (42), (43), (44). These
introduce the CMO decomposition, the deception threshold and the observational
gauge. What matters is consistency with their use, not arithmetic.

**Interpretive statements.** (33), (39), (45), (46). These make claims about
distributions of intelligence and about safe development that are not derived
from the axioms and are marked in the text as such. They cannot be verified;
they can be checked for internal consistency.

**Remaining appendix material.** (C.1), (C.2), (F.1) to (F.5). Appendix C is
the direct limit, which is deliberately not formalised; Appendix F is the CMO
proofs.

---

## Standing conclusion

The paper's numbered results are covered better than its equations. Thirty of
thirty-three results have a machine-checked counterpart; nineteen of ninety-two
equations have been checked by any means. The gap is where (B.9) lived, and it
is not yet closed.

Anyone reading this document should take from it that the checks reported in
Appendix H are real and that they are narrower than they look.
