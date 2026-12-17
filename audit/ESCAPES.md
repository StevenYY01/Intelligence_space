# Escape hatches in the sources

Every construct in the Lean sources that changes what the kernel is asked to
trust, what the compiler runs, or what the linter reports, with the reason it is
there. `tools/scan_source.py` counts each construct in every file of `formal/`,
after removing comments and strings, and fails on a use with no row here, on a
count that changed, and on a row whose construct is gone. A record, not a
soundness check: the soundness checks are the environment checks under
`lake test` (no `sorry` in any constant of the development, internal ones
included; every axiom reachable from the development standard or one of the
three below) and the kernel replay (`tools/replay_kernel.py`). Added in v4.75.

The one declared axiom is in the matrix model and covers a spectral-theory fact
not developed here; no result cited in the paper depends on it
(`formal/README.md`, "Declared axioms"). The allowlist in `ISTTest/Reports.lean`
names it, and the transitive closure check fails if any other axiom becomes
reachable.

Each `nolint unusedArguments` sits on one declaration, with the reason in a
comment above it, so that any other unused hypothesis is still reported.

<!-- escape:begin -->
| file | token | count | reason |
|---|---|---|---|
| `DepGraph.lean` | `#eval` | 1 | emits the dependency edges of the elaborated terms for `tools/depgraph.py`; reads the environment, changes nothing |
| `ISTTest/Reports.lean` | `#eval` | 5 | the environment checks (incomplete proofs, unsafe declarations, declared axioms, transitive axiom closure, the floor); compile-time programs that read the environment and fail the test build |
| `ISTTest/StatementFreeze.lean` | `#eval` | 1 | the statement freeze; reads the environment |
| `IST/ConcreteModels/MatrixModel.lean` | `axiom` | 1 | `norm_trajectory`: a spectral-mapping fact not developed here; on the allowlist; no cited result depends on it. Until v4.75 two more: `uhlmannFidelity`, now a definition, and `matrix_invisibility`, which asserted Equation (66) in a form false for the defined fidelity and was removed in v4.76 |
| `IST/ConcreteModels/MatrixModel.lean` | `nolint` | 2 | two definitional identities carry a positivity hypothesis for the statement's sake that the proof does not need |
| `IST/ConcreteModels/MultiDimModel.lean` | `nolint` | 4 | comparability and compatibility functions whose signatures carry a state or a bound the formula does not use, so that they fit the axiom class's field types |
| `IST/ConcreteModels/GenerativeModel.lean` | `nolint` | 1 | the generative model's comparability ignores its first state; the field type requires the argument |
| `IST/Cascade/Stage3.lean` | `nolint` | 1 | a constant carried for uniformity with the rest of the cascade |
| `IST/DimensionalImpossibility.lean` | `nolint` | 2 | Proposition D.1 and its corollary hold without supercriticality; the hypothesis states the case the paper is about, and the paper records that the proof does not use it |
| `IST/Divergence/PropB1.lean` | `nolint` | 2 | Equations (B.6) and (B.7) are identities, not rates; the hypotheses are the paper's and the declarations are no longer offered as the divergence they were once listed against |
| `IST/DrivenPhaseStructure.lean` | `nolint` | 1 | the conclusion follows from the inequality alone; see the doc comment |
| `IST/Hierarchy.lean` | `nolint` | 1 | a level lemma of the hierarchy of Appendix C, kept as partial progress toward Proposition C.1, which is not formalised; `unusedArguments` and `synTaut` |
| `IST/HilbertIncompatibility.lean` | `nolint` | 1 | the contradiction does not use positivity of the norm |
| `IST/IntelligenceExplosion.lean` | `nolint` | 1 | positivity of the second state is carried for the statement and not used; it is used in `ratio_tendsto_atTop` |
| `IST/InvestmentCrossing.lean` | `nolint` | 1 | the subcritical structure is carried for uniformity; the inequality alone gives the advance |
| `IST/Invisibility.lean` | `nolint` | 1 | positivity of the second state is not used |
| `IST/PhaseTransition.lean` | `nolint` | 1 | the two branches are proved separately and neither needs the disequality |
<!-- escape:end -->
