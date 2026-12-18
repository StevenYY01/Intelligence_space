# JAIR submission: the three questions

JAIR asks three questions at submission in place of a cover letter. These are
drafts for v4.8; the word counts are of the answers as written here, and each
limit is the journal's. Bracketed items are facts only the author can supply.

## 1. Why the work is important to other AI researchers, and how they could use the results (at most 150 words; 148 here)

Recursive self-improvement is usually analysed in a state space that is assumed rather than examined. This paper asks what structure a space must have for self-improvement to be well defined, answers with an axiom system, and derives four results from it: a driven phase structure with a critical supply, a ceiling on what any supply can sustain, a finite alignment window, and a dimensional argument that post-hoc alignment constraints of fixed dimension become vacuous even where alignment is decidable. Researchers modelling capability growth can use the phase structure and its closed forms instead of growth curves that presuppose their regime; alignment researchers can use the dimensional argument alongside the computability results it is independent of. Thirty of the thirty-three numbered results are machine-checked in Lean 4, and the repository's checks, including negative controls that break each check on purpose, can be reused to verify other theoretical AI papers.

## 2. The 1 to 3 JAIR papers closest to this work, and how it differs (at most 150 words; 129 here)

Closest JAIR paper:

- M. Alfonseca, M. Cebrian, A. Fernández Anta, L. Coviello, A. Abeliuk, and
  I. Rahwan. Superintelligence Cannot be Contained: Lessons from Computability
  Theory. Journal of Artificial Intelligence Research 70, 65–76, 2021.

Alfonseca et al., "Superintelligence Cannot be Contained: Lessons from Computability Theory" (JAIR 70, 2021), is the closest. It reduces deciding whether an arbitrary program will harm humans to the halting problem, so total containment is incomputable. Our impossibility result for post-hoc alignment is geometric rather than computational: it holds even where alignment is decidable, because a constraint set of fixed finite dimension becomes asymptotically vacuous as the system generates dimensions, and neither result implies the other. Beyond that comparison the papers differ in kind: ours axiomatises the space in which self-improvement takes place, derives the dynamics (phase structure, sustainment ceiling, alignment window) from the axioms, and machine-checks thirty of its thirty-three numbered results in Lean 4. We know of no other JAIR paper on the structure of recursive self-improvement.

## 3. Prior publication or review

No part of this paper has been published in a journal or in conference
proceedings, and no part is under review elsewhere. [If the arXiv preprint has
been announced: A preprint of an earlier version is on arXiv as
arXiv:XXXX.XXXXX; JAIR permits this, and the preprint will carry the JAIR
metadata on acceptance.] The companion working paper cited as Yang (2026)
treats the coupling of intelligence and environment, shares no result with
this paper, and [is / is not] under review.
