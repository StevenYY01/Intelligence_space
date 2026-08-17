# Intelligence Space

Supporting material for *On the Mathematical Structure of Intelligence Space:
A Self-Acting Quasi-Metric Cone Framework* (v4.7).

Yong Yang, Department of Computer Science and Engineering,
University of South Carolina.

The paper introduces a self-acting quasi-metric cone as a setting for the
dynamics of self-improving systems, and derives a driven phase structure, a
sustainment ceiling, a finite alignment window, and a cumulative hierarchy
connected by structural invisibility. This repository contains everything
needed to check those results.

## What is here

| Directory | Contents |
|---|---|
| `paper/` | The paper and a changelog from the previous version |
| `formal/` | Lean 4 development of the axiom system and principal results |
| `verification/` | Python scripts reproducing every numerical quantity in the paper |
| `audit/` | A derivation audit walking the chain from axioms to results |

## Claims and where they are checked

The paper makes three kinds of claim, and they are supported differently.
Conflating them would misrepresent what has been established.

**Machine-checked.** Results proved in Lean 4 and verified by the compiler,
relative to the axiom typeclasses. See `formal/README.md` for the complete list
and for the axioms each result depends on.

**Numerically verified.** Quantities computed by the scripts in
`verification/`, including closed forms confirmed against direct search, and
counterexamples establishing that stated hypotheses are not redundant. These
are computations, not proofs.

**Argued in the paper only.** Everything else, including the interpretation of
the exogenous drive, the correspondence with the clean-data threshold for
iterative retraining loops, and the two open problems recorded in Section 11.3.

## Reproducing

```
git clone https://github.com/StevenYY01/Intelligence_space
cd Intelligence_space

# numerical verification (a few minutes)
pip install -r verification/requirements.txt
python verification/chain_audit.py

# formal verification (mathlib cache download, then a few minutes)
cd formal && lake exe cache get && lake build
```

`verification/README.md` lists each script, what it checks, and roughly how
long it takes. `formal/README.md` gives the axiom dependency table.

## Licence

The paper and figures are licensed under CC BY 4.0; see
`LICENSE-CC-BY-4.0.md`. The Lean development, the Python scripts and the audit
are licensed under Apache 2.0; see `LICENSE`.

## Citation

See `CITATION.cff`.
