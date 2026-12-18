# Citation audit, v4.8

Layer 4 of `CHECKLIST_PAPER.md`: every entry checked against the primary record,
every claim about a source checked against the source. Earlier versions did
this by hand and recorded nothing. This version records what was checked, how,
and what it found, and adds the checks that would have found the same things
mechanically.

## What runs on every commit

`tools/checkrefs.py` gained three checks in v4.8, each with negative controls in
`audit/tools/negative_controls.py`.

- **Names beside a citation.** Where the text names the authors next to the
  bracket ("Legg and Hutter [8]", "Jin et al. [15]", "Wilson [22]", "Smart's
  ... [11]"), the names must be the surnames of that entry as the entry spells
  them, and the form must fit it: one name for one author, both for two,
  "et al." for three or more. Controls: `citation-wrong-author`.
- **"X et al." with no bracket.** An unbracketed "et al." still names a first
  author, and that author must head an entry with three or more authors.
  Control: `et-al-without-entry`.
- **Author and year in parentheses.** "(Gisin 1990)" beside a numbered citation
  is a leftover of an earlier style. Control: `bare-author-year`.

The bracket reader also now expands a range: `[16–20]` names five entries. It
was read as 16 and 20, by `checkrefs.py` and by `audit/tools/tex_bibliography.py`
alike, so the LaTeX conversion printed `[16, 20]` and the comparison between the
two passed because both made the same mistake.

## What the checks found

Run on v4.76, the attribution check reports eight problems and the bare-year
check one; on v4.8 both pass.

| where | v4.76 said | the entry says | corrected to |
|---|---|---|---|
| Section 3 (remark after Axiom II.3) and Section 11.1 | Cobzas, Miculescu, and Nicolae [33] | Ş. Cobzaş, single author | Cobzaş [33] |
| Sections 1, 11.1 and 11.2, and the comparison table of Section 11.1 | Jafari et al. [14] (five times, three bracketed) | first author A. Anbar Jafari | Anbar Jafari et al. |
| Section 10.2 | Bertrand et al. (no bracket, no entry) | no entry | entry [45], cited |
| Appendix G.2.1 | [38] (Gisin 1990) | numbered style | [38] |

## What the source pass found

Each source on which the paper makes a specific claim was read again, in the
copy named. Corrections are in the paper of record and listed in its Appendix
H.5.

**Section 10.2, iterated retraining.** v4.76 said Bertrand et al. "establish a
stability condition ... and show that the loop is stable above a threshold
proportion and degenerates below it", and identified that threshold with the
critical drive. The paper (ICLR 2024, arXiv:2310.00429v5) proves local stability
under the sufficient condition λ(1 + Lε/α) < 1/2, where λ is the amount of
synthetic data relative to real data and ε the distance of the initial model
from the data distribution; it proves collapse only for purely synthetic
retraining, in a Gaussian model; and it states that the gap between the
necessary condition (finite λ) and its sufficient condition is open. It
establishes no threshold. The identification was wrong independently of the
source: Theorem 1 places the critical drive between sustainment and divergence,
and at every positive drive below it the driven orbit sustains a positive level
(part (a)), so read through Definition 3.2 the framework puts the onset of
collapse at zero drive. The v4.6 derivation audit had examined this
identification for circularity only ("a correspondence claim, not a
derivation"). Section 11.3 repeated it as "an empirical counterpart in the
clean-data threshold"; both are corrected, and the model-collapse literature of
(O9) and Section 10.2 now cites Shumailov et al. [44] and Bertrand et al. [45].

**Section 11.1, logistic saturation.** The paper read the logistic saturation of
Jin et al. [15] as "precisely the behavior predicted ... where orbits converge
to the boundary of the cone". Convergence to the boundary is the undriven
regime; saturation at a positive level is the sustained regime of Theorem 1.

**Section 11.1, colimits.** "The categorical machinery underpinning the colimit
construction (Appendix C) draws on the framework of abelian categories and
derived functors" — Appendix C uses neither; it is a directed colimit of
quasi-metric spaces and non-expansive maps.

**Section 11.1, Banach algebras.** Cited to Banach's 1932 monograph, which
predates the notion. Entry [2] is now Gelfand, *Normierte Ringe* (1941), where
it was introduced. The numbering is unchanged.

**Summaries that said more than the source.**
[14] claims necessary and sufficient conditions for blow-up in its abstract;
its theorems give a sufficient condition for blow-up and one for its absence.
The paper now says "conditions for finite-time blow-up and for its absence".
[15] found that around 2024 "marks the fastest point" of the current wave and
projects a decline of deep-learning-based technologies around 2035–2040; the
paper said the wave "peaked" and projected "saturation".
[12] surveys results on uncontainability, unverifiability and uninterruptibility;
the paper said it "establish[ed]" four failure modes, one of which
(unmonitorability) the survey does not discuss.
[28, 29] describe reasoning capability gained through reinforcement learning;
the paper cited them for growth "through scale alone".

## Entry by entry

"Read" means the claim was checked in v4.8 against the copy named. "Standard"
means the paper attributes a textbook result or a definition to a standard
treatment of it, and the attribution was not re-read in v4.8. Every entry's
bibliographic fields are compared token by token with
`latex/IST_references.bib` by `audit/tools/tex_jair.py`, which checks the
transcription, not the record.

| entry | what the paper says of it | status |
|---|---|---|
| [1] Alfonseca et al. 2021 | harming problem undecidable by reduction from halting; total containment incomputable | standard |
| [2] Gelfand 1941 | Banach algebras | read: mathnet record sm6046 (replaced Banach 1932) |
| [3] Martin-Löf 1984 | universe hierarchy of type theory | standard |
| [4] Hutter 2005 | sequential decisions under algorithmic probability | standard |
| [5] Melo et al. 2025 | Rice's theorem; avoidable for halting machines; enumerable aligned set; architecture | read: abstract, arXiv:2408.08995 and PMC12050267 |
| [6] Bostrom 2014, [7] Yudkowsky 2013, [36] Good 1965 | intelligence explosion introduced, elaborated, formalised qualitatively | standard |
| [8] Legg and Hutter 2007 | universal intelligence measure | standard |
| [9] Li and Vitányi 2019 | Kolmogorov complexity | standard |
| [10] Mac Lane 1998 | colimits | standard |
| [11] Smart 2012 | transcension into dense inner space, undetectable | standard |
| [12] Brcic and Yampolskiy 2023 | five mechanism categories; three failure modes | read: arXiv:2109.00484v2 (corrected) |
| [13] Grothendieck 1957 | abelian categories; not used by Appendix C | standard (corrected the claim about Appendix C) |
| [14] Anbar Jafari et al. 2025 | Osgood, Bihari–LaSalle, Landauer, bandwidth and memory, statistical tests | read: arXiv HTML v1 (corrected) |
| [15] Jin et al. 2025 | multi-logistic growth; fastest around 2024; decline 2035–2040 | read: arXiv:2502.19425 abstract (corrected) |
| [16] Wang 2018 | Markov assumption; logarithmic runtime by simulation | read: arXiv PDF |
| [17] Schmidhuber 2007 | Gödel machine; global optimality theorem | standard |
| [18] Yin et al. 2025 | Gödel Agent; gains on mathematical reasoning tasks | read: ACL Anthology record, arXiv:2410.04444 |
| [19] Ando 2025 | deterministic loop; withdrawn 2026 for an error in Theorem 2 | read: arXiv record, withdrawal of 4 March 2026 |
| [20] Yampolskiy 2015 | convergence theory; may fail if intelligence is unbounded | read: arXiv PDF |
| [21] Yang 2026 | companion paper | the author's own |
| [22] Wilson 1931, [23] Kelly 1963, [32] Künzi 2001, [34] Romaguera and Schellekens 1999 | asymmetric topology and its applications | standard |
| [24] Kaplan et al. 2020 | loss a power law in parameters; exponent about 0.076 | read: arXiv PDF, Equation (1.1), α_N ∼ 0.076 |
| [25] Ho et al. 2024 | halving every eight months, 95% interval five to fourteen | read: arXiv abstract |
| [26] Oseledets 1968 | Lyapunov exponents | standard |
| [27] Hoffmann et al. 2022 | compute-optimal allocation | standard |
| [28] OpenAI 2024, [29] DeepSeek-AI 2025 | reasoning through reinforcement learning | standard (corrected the claim of scale alone) |
| [30] Hubinger et al. 2019 | deceptive alignment | standard |
| [31] Chollet 2019 | skill-acquisition efficiency | standard |
| [33] Cobzaş 2013 | asymmetric normed spaces; single author | read: Springer record (corrected the attribution) |
| [35] Sotala and Yampolskiy 2015 | survey of responses to catastrophic risk | standard |
| [37] Weinberg 1989, [38] Gisin 1990 | nonlinear quantum mechanics; superluminal signalling | standard |
| [39] Gel'fand and Vilenkin 1964 | rigged Hilbert spaces | standard |
| [40] Pedersen 2018, [41] Takesaki 1979 | GNS construction | standard |
| [42] Berezin 1966 | Fock space | standard |
| [43] Wigner 1959 | Wigner's theorem | standard |
| [44] Shumailov et al. 2024 | recursive training loses the tails and degrades | read: Nature 631, 755–759 record (added) |
| [45] Bertrand et al. 2024 | sufficient condition for stability; collapse without real data; gap open | read: arXiv:2310.00429v5 (added) |

## What this does not establish

That the standard attributions are right in detail, or that the bibliographic
fields of every entry match the publisher's record; the token comparison checks
the BibLaTeX file against the paper, not the paper against the world. The
entries marked "read" were read in the copies named, and the claims checked are
the ones the paper makes, not everything the source says.
