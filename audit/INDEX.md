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
| `tools/blueprint_drift.py` | formalisation F5, `\uses` against real edges |
| `lean/DepGraphGeneric.lean` | formalisation F4, edges from proof terms |

The tools in `../tools/` and `../verification/` belong to this paper and are
listed in the file table of each document.

## The observation the whole thing rests on

Twelve kinds of check were applied to one paper over an extended period. Every
kind found something, and no kind found what another kind found. The last kind
opened was still productive.

The number of channels applied predicts findings better than the depth within
any one of them.
