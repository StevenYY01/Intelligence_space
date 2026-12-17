# Attempts, refutations, and what is kept

The route that worked is in the Lean sources and Appendix H. This is the record
of the routes that did not, and of what they taught, kept so that they are not
rediscovered. `tools/check_reasoning.py` checks it against the compiled
environment: a refuted attempt names a theorem whose statement is a negation, a
superseded one names what replaced it, and every declaration of the development
is reached, through the statements and proofs of others, from a name cited in
`formal/README.md`, `audit/EQUATION_AUDIT.md`, `audit/RIGOUR.md`, the pin
reports or this file. A declaration nothing reaches is reported as dead. Added in
v4.75, when the check found fifty-six such constants.

## Attempts

<!-- attempts:begin -->
| id | goal | approach | outcome | evidence | lesson |
|---|---|---|---|---|---|
| I1 | Axiom I.3, completeness of the state space | forward completeness, `IST.ForwardComplete` with `IST.ForwardCauchy`, as a field of Axiom Group I | abandoned | not satisfiable on the positive reals, where x_n = 1/(n+1) is forward Cauchy with no limit, and no result used it; removed from Axiom Group I, definitions kept | instantiate every axiom in a model before any result relies on it |
| I2 | a multi-dimensional model for Section 9.3 | the general model with seven declared axioms | refuted | `IST.ConcreteModels.multiDim_dim_strict_increase_false`, `IST.ConcreteModels.multiDim_qdist_eq_zero_iff_false`: two of the declared axioms contradict the model's own definitions | a model supplied by declaring that it satisfies the axioms witnesses nothing; replaced by the generative model `IST.ConcreteModels.genSAC`, in which every axiom is proved |
| I3 | the quasi-triangle inequality of Appendix E | constant K = 1 + η | refuted | `IST.qdist_triangle_fails_one_plus_eta`: at η = 1/10 the states of norm 3, 2, 1 need about 1.1842 | K = 2, proved as `IST.qdist_quasi_triangle`; a counterexample kept as a comment is not checked, so it is now a theorem |
| I4 | the hierarchy of Appendix C and the self-organisation hierarchy of Section G.7 | a hierarchy of levels with a direct limit, resting on declared axioms for spectral and concentration facts | abandoned | the declared axioms asserted unproved or false claims; Section G.7 and its axioms were withdrawn; the level lemmas that need no axiom are kept below | Proposition C.1, the direct limit, needs a colimit of quasi-metric spaces that Mathlib does not have; partial results are kept as such rather than cited as the proposition |
| I5 | Axiom III.3, the growth-rate regime | the unbounded branch as a field of Axiom Group III | superseded | `IST.UnboundedRegime` and `IST.SaturatingRegime`, classes of their own | a field of the axiom class is assumed by every result; a dichotomy needs a class per branch, and a model for each |
| I6 | Theorem 6(a), divergence of a supercritical orbit | through Proposition B.0, using the product bound on spectral radii | superseded | `IST.Cascade.orbitNorm_tendsto_atTop`, from the geometric lower bound of the cascade, which does not need the unbounded regime; the old route's lemmas `IST.Cascade.rho_product_lower` and `IST.Cascade.rho_n_ge_rho_0` are kept | a route through a stronger result imports its hypotheses |
| I7 | Equation (11), the scalar reduction | at zero drive only | superseded | `IST.coneDrivenOrbit_norm_succ`, at every non-negative drive | make a formal statement as general as the paper's use of it |
| I8 | the critical drive of Proposition 9.5 at exponent one half | the value two twenty-sevenths | superseded | `IST.NonTrivial.epsCritHalf` is four twenty-sevenths, which the closed form, the Lean lemma and the figure constants agree on | recompute every stated number from its definition |
| I9 | Proposition 9.3, the isotropic sector of the Section 9.3 model | the sector satisfies all four axiom groups | refuted | `IST.ConcreteModels.section93_violates_axiom_III2`: Axiom II.4 forces the spectral radius, which violates Axiom III.2 across dimension counts for every exponent in (0, 1) | formalise a model exactly as the paper defines it; a convenient variant can satisfy what the original does not |
| I10 | Theorem 3 in the paper's own models | apply it in the scalar and the fixed-dimension isotropic models | refuted | `IST.NonVacuity.thm3_hypothesis_fails_scalar`, `IST.NonVacuity.thm3_hypothesis_fails_isotropic`; and without the hypothesis the conclusion fails, `IST.NonVacuity.thm3_conclusion_fails_scalar` | check a theorem's hypotheses in every model the paper applies it to; only the generative model satisfies Theorem 3's |
| I11 | the saturating regime is not vacuous | a self-action on the reals whose growth rate saturates (Proposition 9.6 as first stated) | superseded | `IST.ConcreteModels.satRegime`, a self-acting cone in the regime | a function with the right growth rate does not show that all the axioms hold together with it |
| I12 | Proposition B.0 in both regimes | drop the unbounded-regime hypothesis | refuted | `IST.prop_B0_fails_saturating`, and in the saturating model `IST.ConcreteModels.sat_not_superExponential` | the regime hypothesis is necessary, which the rigour record now states |
| I13 | Axiom II.4, spectral attainment | assume it holds of every self-action | refuted | `IST.Independence.spectral_attainment_not_automatic`, from `IST.Independence.spectral_attainment_fails`: a plane map with amplification ratio one at one state and two at a state of equal norm | an axiom that every model satisfies automatically constrains nothing; this one constrains |
| I14 | Equation (66), the matrix model in Axiom Group IV | the fidelity of Equation (65) as an uninterpreted constant, with the decay of Equation (66) a declared axiom `matrix_invisibility` | abandoned | the decay is false for the fidelity of Equation (65), whose limit along a supercritical orbit is sqrt(<v, Bv>/tr B) > 0 (`verification/verify_proof_reading.py`); the axiom was removed in v4.76 and `IST.ConcreteModels.uhlmannFidelity` is now defined by the formula | an axiom about an uninterpreted constant can be neither used nor refuted, so it records a claim about the intended object without checking it; define the object first |
| I15 | Axiom I.3 in the scalar model | the bounded form, every bounded forward Cauchy sequence converges | superseded | `IST.concreteQDist_forward_complete_on_band`, the restated form for norms in a compact band; the bounded form fails, `IST.concreteQDist_bounded_forward_cauchy_no_positive_limit` | an axiom that no model satisfies, and that contradicts a theorem of the paper, was carried for many versions because no result used it |
| I16 | Proposition E.1(b), the symmetric term | bound each symmetric distance by the ambient distance and apply the ambient triangle inequality | superseded | `IST.symm_part_quasi_triangle_metric`, from the four inequalities a normed space gives, and `IST.qdistNormed_quasi_triangle` for every normed ambient space | bounds that hold for every term of a sum bound the sum's right-hand side, not its left; the scalar proof `IST.qdist_quasi_triangle` had hidden the gap |
| I17 | Lemma 7.1(iii), no cycles | a two-cycle reverses the order of a pair | superseded | `IST.Driven.periodic_point_is_fixed`, every period from Lemma 7.1(i); `IST.Driven.no_two_cycle` is the case of period two | prove the statement's quantifier, not its first instance |
<!-- attempts:end -->

## Kept on purpose

Declarations no cited statement uses, kept for the reason given. A row is a
decision, not an oversight; the author may delete any of them.

<!-- kept:begin -->
| declaration | why it is kept |
|---|---|
| `IST.ForwardComplete`, `IST.ForwardCauchy` | the definitions of the abandoned Axiom I.3 (attempt I1), kept so that its counterexample can be stated against them |
| `IST.ConcreteModels.MultiDimParams`, `IST.ConcreteModels.multiDimNorm`, `IST.ConcreteModels.multiDimSmul`, `IST.ConcreteModels.multiDimPhi`, `IST.ConcreteModels.multiDimComp`, `IST.ConcreteModels.multiDimCompatFn`, `IST.ConcreteModels.multiDimSpectralRadius`, `IST.ConcreteModels.multiDimOpNorm`, `IST.ConcreteModels.multiDimSelfApp_support` | the definitions of the general multi-dimensional model whose declared axioms were refuted (attempt I2), kept so that the refutations can be read against them |
| `IST.hierarchy_monotone`, `IST.hierarchy_monotone_gen`, `IST.hierarchy_directed`, `IST.hierarchy_isometric_inclusion`, `IST.hierarchy_limit_membership`, `IST.selfApp_iterate_in_level`, `IST.selfApp_extends_to_limit`, `IST.selfApp_iterate_extends_to_limit` | partial results toward Proposition C.1, which is not formalised (attempt I4) |
| `IST.Cascade.rho_product_lower`, `IST.Cascade.rho_n_ge_rho_0` | the product bound of the earlier route to Theorem 6(a) (attempt I6); true and kept, not on the current route |
| `IST.orbitNorm_strictly_decreasing` | a subcritical orbit decreases strictly, a step Section 7.1 states in prose; Theorem 1(c) is proved by another route |
| `IST.reverse_comparability_bounded` | a bound on reverse comparability from Section 6.3; Proposition 6.1 is proved without it |
| `IST.Driven.drivenMap_strictMonoOn`, `IST.rhoHat_pos_of_spectralRadius_pos` | facts about the driven map and the inherited spectral radius that the results on the driven recursion assume as hypotheses; kept as the proof that those hypotheses hold where the reduction applies |
| `IST.ConcreteModels.isoUnboundedRegime`, `IST.ConcreteModels.genUnboundedRegime` | the regime of the fixed-dimension isotropic and the generative models, Axiom III.3a; no cited result needs the instance, and the README states each model's regime |
| `IST.Consistency.axioms_admit_multidimensional_models` | the consistency witness of Section 9 in more than one dimension, stated in prose without a number |
| `IST.StrictlyIncreasingSeq`, `IST.coneNorm` | unused vocabulary of `IST/Basic.lean` and `IST/Cone.lean`; candidates for removal |
| `IST.ConcreteModels.MatrixParams`, `IST.ConcreteModels.congruenceAction_val`, `IST.ConcreteModels.matrixPower_val` | a parameter record and two unfolding lemmas of the matrix model of Section 9.4 that its proofs do not use; candidates for removal |
<!-- kept:end -->
