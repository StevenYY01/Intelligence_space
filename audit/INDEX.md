# audit/

A protocol for checking a mathematical paper, and an extension for checking a
formal development against one. Both came from auditing a single paper; what
they found is recorded in `EQUATION_AUDIT.md`.

## Start here

| file | what it is |
|---|---|
| `VERIFYING_A_PAPER.md` | the protocol. Seven layers, assuming only a paper |
| `CHECKLIST_PAPER.md` | the same, as a tick list |
| `FORMALISATION.md` | the extension, when a Lean development accompanies the paper |
| `CHECKLIST_FORMALISATION.md` | the same, as a tick list |
| `EQUATION_AUDIT.md` | the record for this paper: what was checked, what was found |
| `RIGOUR.md` | junk values, necessity of hypotheses and definitions in the principal statements |
| `ATTEMPTS.md` | the routes that failed, each refutation a theorem, and the declarations kept on purpose |
| `ESCAPES.md` | every construct in the Lean sources that changes what is trusted or reported, with its reason |
| `PROOF_READING.md` | every proof read step by step, each inference with its premises and a verdict |
| `CITATION_AUDIT.md` | every citation against its entry, every claim about a source against the source |
| `NOTES.md` | what was removed from this directory and why |

## The division

Most of what goes wrong in a mathematical paper has nothing to do with whether
it has been formalised: wrong equations, inferences that hold only in a special
case, misattributed references, a constant wrong by a factor of two. Those are
the subject of `VERIFYING_A_PAPER.md`, and it is the document to read first.

`FORMALISATION.md` covers the smaller set of failures that concern the relation
between a paper and a development. They are real — one of them left an entire
layer of a paper's results with no formal connection to its own axiom system —
but they are not where most errors live, and a document that ran the two
together would suggest that this kind of checking requires a proof assistant.
It does not.

## Tools

| file | layer |
|---|---|
| `tools/axiom_usage.py` | paper 0, which axiom fields anything uses |
| `tools/extract_equations.py` | paper 1, generic for any `.docx` |
| `tools/audit_arithmetic_TEMPLATE.py` | paper 1 and 3, one check per equation |
| `tools/equation_coverage.py` | paper 1 and formalisation F3: the equation record, one row per displayed equation, checked against the paper, its own classes and the Lean sources |
| `tools/blueprint_drift.py` | formalisation F5, `\uses` against real edges |
| `tools/negative_controls.py` | every check below, broken on purpose |
| `tools/environment_check.py` | every import installed and declared |
| `tools/audit_scripts.py` | which scripts can fail and which only print |
| `tools/docx_diff.py` | two revisions of the paper, paragraph by paragraph |
| `tools/make_submission.py` | a venue copy derived from the paper of record |
| `tools/tex_promote.py`, `tex_equations.py`, `tex_figures.py`, `tex_bibliography.py` | the LaTeX conversion, and that it lost nothing |
| `tools/tex_jair.py` | the JAIR body derived from the conversion, every delta stated, the bibliography and the heading numbers checked against the paper |
| `tools/proof_coverage.py` | paper 6, one stepwise record per proof, about its current text |
| `lean/DepGraphGeneric.lean` | formalisation F4, edges from proof terms |

The tools in `../tools/` belong to this paper:

| file | what it checks |
|---|---|
| `../tools/paper.py` | one paper of record; its version agrees in filename, running head and tag |
| `../tools/check_build.py` | the build floor, that the root module imports every module, and that every local import is one Lake rebuilds |
| `../tools/checkdecls.py` | every cited name resolves exactly in the compiled environment; every Table H.1 result has its footprint and signature pinned; no docstring names a different statement from the one the table gives |
| `../tools/checkrefs.py` | the bibliography; cross-references; one number per statement and per equation; and the references the Lean sources make to the paper |
| `../tools/depgraph.py` | every cited result reaches the axioms, through a named bridge, or is abstract with a reason; Figure 6 prints the counts |
| `../tools/docstrings.py` | the declarations the linter reports undocumented, after a build |
| `../tools/replay_kernel.py` | every module replayed through the kernel with `leanchecker` |
| `../tools/scan_source.py` | the escape-hatch record `ESCAPES.md` against the sources |
| `../tools/check_rigour.py` | the rigour record `RIGOUR.md` against the compiled environment |
| `../tools/check_reasoning.py` | the attempts log `ATTEMPTS.md`, and that no declaration is dead |

The last four are copies of the scripts of the `lean-formal-verification` skill;
the two check scripts here import `lean_string` from `checkdecls.py`, which has
the same function.

The scripts in `../verification/` recompute the paper's numbers and draw its
figures.

## The observation the whole thing rests on

Twelve kinds of check were applied to one paper over an extended period. Every
kind found something, and no kind found what another kind found. The last kind
opened was still productive.

The number of channels applied predicts findings better than the depth within
any one of them.
