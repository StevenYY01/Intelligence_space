# Proof reading record, version 4.76

Every proof in the paper, read step by step. Each inference is written as a
claim with the premises it uses and a verdict, so that a missing premise shows
as an empty cell rather than as a gap the reader's own knowledge fills. This is
the stage `audit/ROADMAP.md` names for v4.76 ("the remaining proofs"); the fifth
pass of `audit/EQUATION_AUDIT.md` had read six proofs this way and the rest
against their statements.

## How the record is kept

Each proof has one block, opened by a marker that names the statement it proves,
its ordinal among the proofs of that statement (a result proved in Appendix F
and deferred to there from the main text has two), and the first sixteen
hexadecimal digits of the SHA-256 digest of the proof's text, math included and
linearised. `audit/tools/proof_coverage.py` segments the paper the same way and
fails when a proof has no block, a block names no proof, a digest differs from
the proof as it now stands, a block lacks its status line, or a block has no
inference with a recognised verdict. A proof therefore cannot be edited without
being read again. Numbered statements with no proof paragraph have blocks of
their own saying why.

Verdicts:

- **holds**: the claim follows from the premises named.
- **corrected**: the claim as printed in v4.75 did not follow, or was false; the
  cell says what was wrong, and the paper now carries the corrected step.
- **deferred**: the step is a pointer to a proof recorded elsewhere here.
- **assumption**: the step is a modelling assumption stated as such, not an
  inference.
- **definition**: the step holds by a definition.

Numerical claims named in a step are recomputed in
`verification/verify_proof_reading.py` (section numbers below refer to it) or in
the scripts the paper already cites. Lean names refer to `formal/`.

## Main text

### Proposition 6.1 (Structural Invisibility)

<!-- proof label="Proposition 6.1" ordinal="1" digest="f201d05a38d462b5" -->
Status: read-stepwise.

| # | claim | premises | verdict |
|---|---|---|---|
| 1 | ⟨⟨i, j_k⟩⟩ = ⟨⟨j_k, i⟩⟩ φ(a/b_k), so (26) holds (with equality) | Axiom IV.2 with i₁ = i, i₂ = j_k | holds |
| 2 | b_k/a → ∞ | the orbit grows at least geometrically: ρ along the increasing orbit is at least ρ(T at the start) > 1 by Axioms II.3, II.4, III.1 (Stage 2) | corrected: v4.75 took one fixed j in I_{n+k} \ I_n for every k, for which b need not grow with k; the statement now indexes j_k as the k-th orbit element, as the Lean `prop_6_1` does with its sequence |
| 3 | the growth is super-exponential under III.3a and exponential under III.3b | Propositions B.0, B.0b | corrected: v4.75 cited only B.0 and wrote a bound ‖j‖ ≥ ‖i′‖^{(1+α)^k} that holds in the power-law model, not under the abstract axioms |
| 4 | φ(a/b_k) → 0 | step 2; φ(r) → 0 as r → 0 (Axiom IV.2) | holds |
| 5 | ⟨⟨i, j_k⟩⟩ → 0 | steps 1 and 4; ⟨⟨j_k, i⟩⟩ bounded (the stated hypothesis) | corrected: v4.75 omitted the bounded reverse comparability from the proof, although the statement carried it |
| 6 | the remark that the comparability decays as (a/b)^β in the power-law model | the ratio of the two directions is (a/b)^β; the comparability (49) grows with b | corrected: only the ratio decays; the remark now says so |

### Lemma 7.1 (Monotone Dynamics)

<!-- proof label="Lemma 7.1" ordinal="1" digest="4c2451585572c40e" -->
Status: read-stepwise.

| # | claim | premises | verdict |
|---|---|---|---|
| 1 | the driven map x ↦ ρ(x)x + ε is strictly increasing on (0, ∞) | ρ > 0 and strictly increasing; the product of two positive increasing functions | holds (Lean `drivenMap_lt_of_lt`) |
| 2 | (i) every orbit is monotone | step 1; induction on the first comparison | holds (Lean `drivenOrbit_strictMono`, `drivenOrbit_strictAnti`) |
| 3 | (ii) a bounded orbit converges, to a fixed point when the limit is positive and the map continuous there | monotone convergence; continuity at the limit | corrected: v4.75 stated convergence on the half-line; a decreasing orbit may tend to 0, outside it (the undriven subcritical orbit of Theorem 1(c)) |
| 4 | (iii) every periodic point is fixed | (i): the orbit is monotone and takes the same value at steps 0 and p, so it is constant | corrected: v4.75 argued only period two; now Lean `periodic_point_is_fixed` for every period, `no_two_cycle` the case p = 2 |
| 5 | (iv) stable ⇔ ψ < ε to the left and ψ > ε to the right on a neighbourhood | F(x) − x = ε − ψ(x); step 1; (ii) with continuity of ρ; an attracting point has no other fixed point nearby, so the sign is constant on each side | corrected: v4.75 read stability from F′ alone, which decides nothing when ψ′ = 0 (a third-order tangency is stable with ψ′ = 0); the order condition is Lean `IsStablySustained` |
| 6 | ψ′ > 0 implies the condition, ψ′ < 0 its reverse | definition of the derivative | holds |

### Theorem 1 (Driven Phase Structure)

<!-- proof label="Theorem 1" ordinal="1" digest="02e2f59bdea44991" -->
Status: read-stepwise.

| # | claim | premises | verdict |
|---|---|---|---|
| 1 | x ∈ (0, i_c) is fixed iff ψ(x) = ε | definition of ψ, (28) | holds (Lean `drivenMap_fixed_iff`) |
| 2 | ψ → 0 at both ends of (0, i_c), ψ > 0 inside, sup attained inside | ρ continuous, ρ(i_c) = 1, 0 < ρ < 1 inside (Axiom III.1, Lemma B.0.1) | holds |
| 3 | ε < ε_c gives a fixed point; ε > ε_c gives none and the orbit leaves the interval in finitely many steps | intermediate value theorem; F(x) − x ≥ ε − ε_c > 0 uniformly | holds (Lean `exists_fixed_point_Icc`, `no_fixed_point_of_drive_large`) |
| 4 | above i_c an orbit is increasing and unbounded | F(x) > x there; a bounded increasing orbit converges to a fixed point, where ρ = 1 − ε/L < 1 forces L < i_c | holds (fifth pass of EQUATION_AUDIT corrected the reason for ε > 0) |
| 5 | stability of a fixed point is read from the sign of ψ − ε | F(x) − x = ε − ψ(x); Lemma 7.1(iv), which needs continuity, assumed | corrected: v4.75 used the derivative of the driven map, which the theorem does not assume exists |
| 6 | the level set has an even number of points, alternating, first stable, last unstable | ψ − ε < 0 near both ends; sign change at every point (now a hypothesis) | corrected: false without the sign condition; at a drive equal to ψ at a non-global local maximiser the level set of the staircase model has three points, the ceiling a tangency (section 3 of verify_proof_reading.py) |
| 7 | an orbit between two consecutive fixed points converges monotonically to the one the sign points to | step 5; the map is increasing and fixes both; Lemma 7.1(ii) | holds; the statement now says "converges to a fixed point, stable unless the orbit starts at an unstable one", since an orbit starting at an intermediate unstable point stays there |
| 8 | (a′) under unimodality exactly two fixed points | one upward and one downward crossing | holds |
| 9 | (c) undriven: the stable level is at zero | ψ > 0 inside, so F(x) < x on (0, i_c) | holds (Lean `undriven_strict_decrease`) |

### Corollary 7.1 (Threshold Depression)

<!-- proof label="Corollary 7.1" ordinal="1" digest="224abff07f9e6335" -->
Status: read-stepwise.

| # | claim | premises | verdict |
|---|---|---|---|
| 1 | ψ restricted to [m, i_c] is a continuous strictly decreasing bijection onto [0, ε_c] | unimodality (strict); ψ continuous, ψ(i_c) = 0, ψ(m) = ε_c | holds |
| 2 | the unstable fixed point is the inverse image of ε, strictly decreasing in ε | step 1 | holds |
| 3 | it equals i_c at ε = 0 and tends to m as ε → ε_c | continuity of the inverse of a continuous strictly monotone map on an interval | corrected: v4.75 argued only the decrease, not the endpoint values the statement asserts |

### Theorem 2 (Bounded Sustainment)

<!-- proof label="Theorem 2" ordinal="1" digest="3f8a27bfba1ebb55" -->
Status: read-stepwise.

| # | claim | premises | verdict |
|---|---|---|---|
| 1 | a stable fixed point x has ψ > ε on a right neighbourhood | Lemma 7.1(iv) | holds |
| 2 | ψ attains its max over [x, b] at a point strictly right of x, for some b with ψ < ε near i_c | ψ continuous, ψ → 0 < ε at i_c; step 1 | holds (Lean `exists_maximiser_right`) |
| 3 | that point is a local maximiser, hence at most the ceiling, so x lies strictly below the ceiling | it is interior to [x, b]; the ceiling is the rightmost local maximiser (assumed to exist) | holds (Lean `sustained_lt_maximiser`) |
| 4 | hypothesis "all fixed points hyperbolic" | none needed; at ε = ψ(c) the ceiling c is fixed with ψ′(c) = 0 when ψ is differentiable | corrected: v4.75 assumed it; it cannot hold at the drive (ii) uses, and fails in the Remark's own example; removed |
| 5 | (ii) for a near c with ψ(a) < ψ(c) and ψ(a) < ε < ψ(c) there is a stable fixed point in (a, c) | strict local maximum; finitely many zeros of ψ − ε in (a, c) (assumed); sign negative at a, positive at c, so some zero has sign − on its left and + on its right; Lemma 7.1(iv) | corrected: v4.75 claimed "a local maximiser has ψ increasing immediately to its left", false for oscillating ψ, and used the derivative |
| 6 | the supremum of stable levels is the ceiling and is not attained | step 5 with a → c; step 3 | corrected: v4.75 argued non-attainment from non-hyperbolicity ("non-hyperbolic hence not asymptotically stable"), a non sequitur; (i) gives it directly |
| 7 | (iii) a drive above ε_c leaves no subcritical fixed point and the orbit diverges | Theorem 1(b) | corrected: v4.75 said a system supplied "beyond the corresponding drive" enters the supercritical regime; for a non-global ceiling a drive between ψ(c) and ε_c still has stable levels on an earlier hump |

### Theorem 6 (Conditional Intelligence Explosion)

<!-- proof label="Theorem 6" ordinal="1" digest="12b40042e74a9ea2" -->
Status: read-stepwise.

| # | claim | premises | verdict |
|---|---|---|---|
| 1 | (d) the orbit outruns every geometric sequence | Proposition B.0 (Axiom III.3a, assumed by the theorem) | holds |
| 2 | (a) the orbit norm tends to infinity | step 1 with base two | holds; the Lean proof uses the geometric bound of Stage 2 and so holds in both regimes |
| 3 | (b), (c) for every fixed reference and bound the orbit eventually exceeds it, ratio diverges | step 2; order and division of limits | holds |

### Theorem 3 (Finite Alignment Window), main-text argument

<!-- proof label="Theorem 3" ordinal="1" digest="bfa8f5c7e72e7fd2" -->
Status: read-stepwise.

| # | claim | premises | verdict |
|---|---|---|---|
| 1 | ‖i_H‖/‖i_AGI^{⊛n}‖ → 0 | Stage 2 (geometric growth, either regime); super-exponential under III.3a; double-exponential in the power-law model | corrected: v4.75 said "decreases super-exponentially" without the regime and cited Stage 3 alone |
| 2 | φ of that ratio → 0 | Axiom IV.2 | holds |
| 3 | ⟨⟨i_H, i_AGI^{⊛n}⟩⟩ → 0 | Axiom IV.2 (product form); the reverse comparability bounded along the orbit (the stated hypothesis) | corrected: v4.75's sketch omitted the bounded reverse comparability |
| 4 | the window is the number of iterations before the comparability falls below θ, and is finite | step 3; θ > 0 | corrected: θ > 0 was not in the statement (Lean `thm3_needs_positive_threshold` shows it necessary) |

### Proposition 8.1, main text

<!-- proof label="Proposition 8.1" ordinal="1" digest="8551ce8469abd113" -->
Status: read-stepwise.

| # | claim | premises | verdict |
|---|---|---|---|
| 1 | see Appendix F.1 | the appendix proof, recorded below | deferred |

### Proposition 8.2, main text

<!-- proof label="Proposition 8.2" ordinal="1" digest="8551ce8469abd113" -->
Status: read-stepwise.

| # | claim | premises | verdict |
|---|---|---|---|
| 1 | see Appendix F.1 | the appendix proof, recorded below | deferred |

### Theorem 5, main text

<!-- proof label="Theorem 5" ordinal="1" digest="329b74a25e303210" -->
Status: read-stepwise.

| # | claim | premises | verdict |
|---|---|---|---|
| 1 | see Appendix F.4 | the appendix proof, recorded below | deferred |

### Proposition 8.3 (Gauge Trilemma)

<!-- proof label="Proposition 8.3" ordinal="1" digest="a3da49c6077daa32" -->
Status: read-stepwise.

| # | claim | premises | verdict |
|---|---|---|---|
| 1 | a state with vanishing self-modelling norm has gauge at most i_c | (G2): ρ < 1; Axiom III.1 gives ρ > 1 above i_c | corrected: v4.75 wrote "below" i_c; III.1 leaves ρ at the threshold open, so only "at most" follows |
| 2 | every positive multiple also has gauge at most i_c, so the gauge vanishes on the face | the face is closed under positive scaling; Axiom I.1 (homogeneity) | holds |
| 3 | (G1) + (G2) contradict positive definiteness of the gauge when the face meets the cone | step 2; Axiom I.1 | corrected: v4.75 drew the conclusion about the gauge without noting that it contradicts Axiom I.1 for states in the cone, and that (G2) is vacuous when the face is excluded; the trilemma is read on the closure |
| 4 | a gauge vanishing on the face is not equivalent to the ambient norm | definition of equivalence | holds |
| 5 | quasi-triangle ratios 1.00, 8.19, 49.16, 170.87, 410.53 for the geometric-mean gauge; at most one for the Euclidean gauge | Equation (4) on the stated triples | corrected: the ratios depend on η and hold at η = 1, which v4.75 did not state; the Euclidean values are between 0.9998 and one, not 0.9998 throughout (section 5 of verify_proof_reading.py) |

### Proposition 8.4, main text

<!-- proof label="Proposition 8.4" ordinal="1" digest="3063c51203a84783" -->
Status: read-stepwise.

| # | claim | premises | verdict |
|---|---|---|---|
| 1 | see Appendix F.2 | the appendix proof, recorded below | deferred |

### Proposition 8.5, main text

<!-- proof label="Proposition 8.5" ordinal="1" digest="745abd7313ee2c8c" -->
Status: read-stepwise.

| # | claim | premises | verdict |
|---|---|---|---|
| 1 | see Appendix F.3; the summary sentence that the evaluation protocol falls within the system's model | the appendix proof, recorded below | deferred |

### Corollary 8.1, main text

<!-- proof label="Corollary 8.1" ordinal="1" digest="7ae4d0ce549de830" -->
Status: read-stepwise.

| # | claim | premises | verdict |
|---|---|---|---|
| 1 | see Appendix F.5 | the appendix proof, recorded below | deferred |

## Section 9

### Proposition 9.2 (the power-law model satisfies Axiom Groups I to IV)

<!-- proof label="Proposition 9.2" ordinal="1" digest="631e52d0d93dcdf9" -->
Status: read-stepwise.

| # | claim | premises | verdict |
|---|---|---|---|
| 1 | Axiom I.1, I.2: cone, quasi-metric, K = 2 | Equation (4); Proposition E.1 | holds (Lean `scalarSAC`, `qdist_quasi_triangle`) |
| 2 | d_I(i ∣ j) ≥ \|i − j\| min(i, j)/(i + j) | definition (4) | corrected: v4.75 wrote ">", false at i = j |
| 3 | Axiom I.3 | a band [m, M] gives d ≥ m/(2M) \|i − j\|, so forward Cauchy implies Cauchy; the band is closed; d(x_n ∣ L) ≤ (1 + η)\|x_n − L\| | corrected: v4.75 claimed the bounded form, which fails (1/(n + 2) converges in d to no positive real); the restated form is Lean `concreteQDist_forward_complete_on_band`, the failure `concreteQDist_bounded_forward_cauchy_no_positive_limit`. The parenthetical "unbounded below in the quasi-metric sense" is not a notion the axiom contains |
| 4 | Axiom Group II: T_i(j) = i^α j, op norm i^α increasing | definition (47) | holds |
| 5 | Axioms II.4 and II.5 | ‖T_i(i)‖ = i^{1+α} = i^α · i; the norm on ℝ>0 is additive | corrected: not checked in v4.75 |
| 6 | Axiom III.1, III.3a: ρ = i^α crosses 1 at 1, λ = α ln i unbounded | definitions | corrected: v4.75 said "This verifies Axiom III.2" after the unboundedness, which is III.3a; III.2 holds because ρ is a function of the norm |
| 7 | Axiom Group IV: (49) positive, ratio (i/j)^β, f(c, a, b) = c^{1+α} | definitions; direct computation | holds |
| 8 | end mark | | corrected: "■▫" doubled |

### Self-application in the matrix model

<!-- proof label="Proposition (unnamed)" ordinal="1" digest="848588bdff50b73d" -->
Status: read-stepwise.

| # | claim | premises | verdict |
|---|---|---|---|
| 1 | A^{α/2} commutes with A, so A^{α/2} A A^{α/2} = A^{1+α} | functional calculus | holds (Lean `selfApp_eq`) |

### Iterates in the matrix model

<!-- proof label="Proposition (unnamed)" ordinal="2" digest="5e5fdc8066e6e152" -->
Status: read-stepwise.

| # | claim | premises | verdict |
|---|---|---|---|
| 1 | base case | step-count convention: A^{⊛0} = A; A^{⊛1} = A^{1+α} is (60) | corrected: v4.75 took n = 2 as the base case, which under (61) as printed names the second step |
| 2 | inductive step A^{⊛(n+1)} = A^{(1+α)^{n+1}} | commutation of powers | corrected: v4.75 wrote A^{(1+α)^n} on the right |

### The matrix model and the axioms

<!-- proof label="Proposition (unnamed)" ordinal="3" digest="655ef92839b6f816" -->
Status: read-stepwise.

| # | claim | premises | verdict |
|---|---|---|---|
| 1 | Axioms I.1, I.2 | μA ≻ 0; μ_max positive and homogeneous; Proposition E.1 in the normed ambient space Sym_d | holds; the quasi-triangle constant rests on the general E.1(b), now Lean `qdistNormed_quasi_triangle` |
| 2 | Axiom I.3 | completeness of the ambient space | corrected: false; diag(1, 1/n) has gauge one, is forward Cauchy, and its ambient limit is singular (section 1 of verify_proof_reading.py) |
| 3 | Axiom II.3: ‖T_A‖_op = μ_max(A)^α; the supremum is attained at B = A | congruence; ‖A^{α/2} A A^{α/2}‖ = μ_max^{1+α} | corrected: v4.75 said the supremum is attained at the rank-one projector, which is not in the cone; it is attained at B = A (that is Axiom II.4) and approached at the projector |
| 4 | Axiom Group III | ρ(T_A) = ‖A‖^α | holds |
| 5 | (c) the fidelity is asymmetric | | corrected: false; A^{1/2}BA^{1/2} and B^{1/2}AB^{1/2} are both similar to AB, so the traces of their square roots agree; Axiom IV.2 therefore fails |
| 6 | (d) Axiom IV.3 holds by multiplicativity of the fidelity | | corrected: false; two pairs with gauges (2, 3) and fidelity 0.8592238022 go to 0.8030752038 and 0.7898591944 after self-application at α = 1/2 |
| 7 | Equation (66): F(B, A_k) → 0 | | corrected: false; F is scale-invariant and A_k/μ_max → vvᵀ, so F → sqrt(⟨v, Bv⟩/tr B) > 0 (0.821083 in the example); the formula was cited as (60), which is the self-application; the Lean axiom `matrix_invisibility` asserting the false form was removed and `uhlmannFidelity` is now defined |
| 8 | the norm-weighted repair F(A, B)(‖A‖/‖B‖)^{β/2} | symmetry of F | holds for IV.1, IV.2 and the decay; still fails IV.3 at the same pairs (section 1 of verify_proof_reading.py) |

### Proposition 9.4 (Consistency)

<!-- proof label="Proposition 9.4" ordinal="1" digest="ed30274367de3bf4" -->
Status: read-stepwise.

| # | claim | premises | verdict |
|---|---|---|---|
| 1 | the three instances typecheck, so the encoded axioms are jointly satisfiable | Lean `scalarSAC`, the fixed-dimension isotropic instance, the generative instance | corrected: v4.75 said "Both instances" where three are named |
| 2 | Axiom I.3 | not encoded; the scalar model satisfies the restated form | corrected: v4.75 claimed all of Axiom Groups I to IV while the encoding omits I.3 |

### Proposition 9.5 (Non-Triviality of the Phase Structure)

<!-- proof label="Proposition 9.5" ordinal="1" digest="ab990bff6efd7338" -->
Status: read-stepwise.

| # | claim | premises | verdict |
|---|---|---|---|
| 1 | at α = 1/2: i_c = 1, ε_c = 4/27, ceiling 4/9, ρ(1/16) = 1/4, ρ(4) = 2, ψ(1/16) = 3/64 | the closed forms | holds (Lean, machine-checked; recomputed) |

### Proposition 9.6 (The Growth-Rate Regimes Are a Genuine Dichotomy)

<!-- proof label="Proposition 9.6" ordinal="1" digest="7dfe5179706d4b04" -->
Status: read-stepwise.

| # | claim | premises | verdict |
|---|---|---|---|
| 1 | the power law is in III.3a, the saturating self-action in III.3b | λ = ln x diverges; λ = Λ(x − 1)/(x + 1) increases to Λ | holds (Lean); corrected notation: v4.75 used λ for both the growth-rate function and the saturation value |
| 2 | no cone satisfies both | an unbounded λ exceeds any saturation value | holds |

### Proposition 9.7 (Spectral Attainment Is Not Automatic)

<!-- proof label="Proposition 9.7" ordinal="1" digest="dd59f8ad4c7900a1" -->
Status: read-stepwise.

| # | claim | premises | verdict |
|---|---|---|---|
| 1 | diag(1, 2) has ratio 1 at e₁ and 2 at e₂ | direct computation | holds (Lean) |

## Appendix B

### Lemma B.0.1 (Subcritical Spectral Radius Positivity)

<!-- proof label="Lemma B.0.1" ordinal="1" digest="454b0ce3c1de1d13" -->
Status: read-stepwise.

| # | claim | premises | verdict |
|---|---|---|---|
| 1 | ρ(T_i) < 1 | Axiom III.1 | holds |
| 2 | ρ(T_i) > 0 | Axiom II.4: ‖T_i(i)‖ = ρ‖i‖; T_i(i) is a state; states have positive gauge (Axiom I.1, the apex not a state) | corrected: v4.75 derived it from Axiom II.3, which gives only that T_i is non-trivial; in Lean positivity is a field of `SubcriticalOn` |
| 3 | where it is used | the proof of Theorem 1(c) | corrected: v4.75 cited "Theorem 1(a), step 6", a step that proof does not have |

### Proposition B.0

<!-- proof label="Proposition B.0" ordinal="1" digest="8a1ab15b365cc2fa" -->
Status: read-stepwise.

| # | claim | premises | verdict |
|---|---|---|---|
| 1 | ‖i₀^{⊛1}‖ > ‖i₀‖ and the orbit is strictly increasing | III.1; II.4; induction with II.3 | holds |
| 2 | ρ increases along the orbit (B.1) | II.3 with II.4 (ρ = op norm) | holds |
| 3 | ‖i₀^{⊛n}‖ → ∞ | each step multiplies by at least ρ(T_{i₀}) > 1 | corrected: v4.75 inferred divergence from strict increase alone |
| 4 | λ(i₀^{⊛n}) → ∞ | λ a strictly increasing function of the norm (II.3, II.4, III.2); III.3a | corrected: the statement listed II.3, III.1, III.3a; II.4 and III.2 are used |
| 5 | (B.3) ln‖i₀^{⊛n}‖ ≥ ln‖i₀^{⊛N}‖ + (n − N) ln c for n ≥ N | λ > ln c from N on; telescoping | corrected: v4.75 chose N with "n > N" but summed from k = N |
| 6 | ‖i₀^{⊛n}‖ > cⁿ for large n | step 5 with c² in place of c: ‖i₀^{⊛N}‖c^{2(n−N)} > cⁿ once cⁿ > c^{2N}/‖i₀^{⊛N}‖ | corrected: v4.75 stopped at ‖i₀^{⊛N}‖c^{n−N}, which does not exceed cⁿ when ‖i₀^{⊛N}‖ < c^N |

### Proposition B.0′ (Drive Does Not Alter the Supercritical Rate)

<!-- proof label="Proposition B.0′" ordinal="1" digest="b2aebda473a948ca" -->
Status: read-stepwise.

| # | claim | premises | verdict |
|---|---|---|---|
| 1 | the undriven orbit bounds the driven one below | drive ≥ 0; the driven map is increasing (Lemma 7.1) | holds |
| 2 | the driven orbit outruns every geometric sequence | step 1; Proposition B.0, which needs III.3a | corrected: the statement omitted Axiom III.3a; added |
| 3 | in the power-law model ln x_{n+1}/ln x_n → 1 + α | ln x_{n+1} = (1 + α) ln x_n + ln(1 + ε/x_n^{1+α}); the correction tends to zero as x_n → ∞ | holds |

### Proposition B.0b (Growth Under Saturation)

<!-- proof label="Proposition B.0b" ordinal="1" digest="c0cfcc87222fe1ee" -->
Status: read-stepwise.

| # | claim | premises | verdict |
|---|---|---|---|
| 1 | the orbit is increasing and unbounded | Lemma 7.1; each step multiplies by at least ρ at the start, > 1 by III.1 | corrected: v4.75 said "by Axiom III.1 unbounded", which does not follow from III.1 alone |
| 2 | successive log differences tend to the saturation value | the difference is λ at the current state; III.3b | holds |
| 3 | the log grows linearly, so the ratio of successive logs tends to one | step 2 | holds |

### Proposition B.1b (Bounded Separation Under Saturation)

<!-- proof label="Proposition B.1b" ordinal="1" digest="bafed7f6dac2a783" -->
Status: read-stepwise.

| # | claim | premises | verdict |
|---|---|---|---|
| 1 | s_{k+1} = s_k (1 + λ′(ξ_k)) with ξ_k between the two orbits | log coordinates; mean value theorem (λ differentiable) | holds under the hypothesis now stated |
| 2 | s increases and converges iff Σ λ′(ξ_k) converges | λ increasing; product of factors 1 + non-negative terms | holds |
| 3 | under III.3b, λ′ is non-increasing | λ′ monotone (hypothesis); λ increasing and bounded | holds |
| 4 | Σ_{k≥1} λ′(ξ_k) ≤ TV/λ₀ | ξ_k ≥ trailing orbit; λ′ at a point ≤ average slope over the previous step; step length λ ≥ λ₀ | holds |
| 5 | (i) s_∞ ≤ s₀ exp(λ′(ℓ₀) + TV/λ₀) | steps 2 and 4; ∏(1 + x) ≤ exp Σ x | corrected: v4.75 stated the bound without the first-step term and proved it by an "integral comparison" that needs regularity; without it the former bound fails (section 4 of verify_proof_reading.py); the numerical remark now gives 7.611237e-2 against the measured 5.784988e-3 |
| 6 | (ii) under III.3a the sum diverges | λ′ non-decreasing: eventually bounded below by a positive number; non-increasing: λ′(ξ_k) ≥ relative increase over the leading orbit's next step, summing to at least ln(λ_n/λ₀) → ∞ | corrected: v4.75's integral comparison needs regularity; without it a continuous, strictly increasing, unbounded rate nearly flat between the orbits keeps s bounded (section 4) |
| 7 | (iii) unbounded amplification ⇔ unbounded λ | (i), (ii) | corrected: holds only under the regularity hypothesis; the equivalence of (H1) with III.3a is qualified wherever the paper cites it |

### Proposition B.1 (Double-Exponential Separation)

<!-- proof label="Proposition B.1" ordinal="1" digest="6758581d737e4774" -->
Status: read-stepwise.

| # | claim | premises | verdict |
|---|---|---|---|
| 1 | R₀ = 1 + ε | (B.4) | holds |
| 2 | R_{n+1} = R_n^{1+α} | (B.5) applied to orbit elements, step-count convention ‖i^{⊛1}‖ = ‖i‖^{1+α} | holds; corrected notation: (B.5) wrote i^{⊛2} for one self-application |
| 3 | τ = ln(ln M/ln(1 + ε))/ln(1 + α) | solve (1 + ε)^{(1+α)^τ} = M | holds |

### Proposition B.2

<!-- proof label="Proposition B.2" ordinal="1" digest="45fc97d8ba3f53af" -->
Status: read-stepwise.

| # | claim | premises | verdict |
|---|---|---|---|
| 1 | ‖i_AGI^{⊛n}‖ = (i_c(1 + ε₀))^{(1+α)ⁿ} | Proposition B.1, power-law model | holds |
| 2 | (B.10) ⟨⟨i_H, i_AGI^{⊛n}⟩⟩ ≤ C₀ φ(‖i_H‖/‖i_AGI^{⊛n}‖) | Axiom IV.2; C₀ bounds the reverse comparability along the orbit (Theorem 3's hypothesis) | corrected: v4.75 cited Proposition 6.1 and described C₀ as depending on the initial comparability, which bounds nothing later; with the comparability (49) the hypothesis fails |
| 3 | solving (B.11) gives (B.9) | logarithms; α, β > 0; entry norm above one | holds (Lean `comparability_lt_of_gt_windowBound`) |
| 4 | at β = 0 no finite bound exists | | corrected: v4.75 said "the comparability keeps its initial value", not established; at β = 0, φ is constant, IV.2 fails and (B.10) gives only C₀ |

## Appendices C to G

### Proposition C.1 (direct limit)

<!-- proof label="Proposition C.1" ordinal="1" digest="4bf6b0b178f62225" -->
Status: read-stepwise.

| # | claim | premises | verdict |
|---|---|---|---|
| 1 | (i) the inclusions are isometric | all I_n carry the restriction of d_I | holds |
| 2 | (ii) d_∞ is well defined | (i) | holds |
| 3 | (iii) the self-action extends | i⊛i ∈ I_{n+1} for i ∈ I_n, by (24) | corrected: only self-application is shown; T_i(j) for j ≠ i is not shown to stay in I_∞; the statement now claims closure under self-application |
| 4 | universal property | the union; compatibility of the f_n | holds |

### Proposition D.1

<!-- proof label="Proposition D.1" ordinal="1" digest="e3497f39ab8df494" -->
Status: read-stepwise.

| # | claim | premises | verdict |
|---|---|---|---|
| 1 | \|K(i_AGI^{⊛n})\| diverges | strict inclusion at every step once the count is at least two (strict form of (22)) | corrected: v4.75 claimed "at least exponential" from (23), which gives that only in the maximal combinatorial case, and (22) said strict inclusion holds "generically"; the statement now requires an initial count of at least two |
| 2 | F(n) → ∞ and the constrained fraction → 0 | step 1; \|K(i_H)\| fixed | holds (Lean `prop_D1`, `dimension_ratio_tendsto_zero`) |

### Proposition E.1

<!-- proof label="Proposition E.1" ordinal="1" digest="05dd9b21fee56b2a" -->
Status: read-stepwise.

| # | claim | premises | verdict |
|---|---|---|---|
| 1 | (a) d = 0 iff i = j | both terms non-negative; η > 0; positive definiteness | holds (Lean `qdist_pos_def`) |
| 2 | (b) symmetric term: d_s(i∣k) ≤ K₀[d_s(i∣j) + d_s(j∣k)] from d_s ≤ ambient distance | | corrected: the bounds d_s ≤ ‖·‖ bound the right-hand side from above and cannot bound the left; with K₀ = 1 the inequality is false (norms 1, 0.464102, 0.103963 give 1.229307) |
| 3 | (b) symmetric term with constant two | \|a − b\| ≤ X, \|b − c\| ≤ Y, Z ≤ X + Y, Z ≤ a + c; three cases after clearing denominators | holds (Lean `symm_part_quasi_triangle_metric`, for every normed ambient space) |
| 4 | asymmetric term with constant one | max(0, a + b) ≤ max(0, a) + max(0, b) | holds |
| 5 | (b) with K = 2 | steps 3 and 4 | holds (Lean `qdistNormed_quasi_triangle`; `qdist_quasi_triangle` the scalar case) |
| 6 | the sharp constant is 1.229307 | | corrected: that is the Euclidean value; over all normed ambient spaces it is 1.254196631, from the four-point linear-fractional programme (section 2 of verify_proof_reading.py) |
| 7 | (c) asymmetry | the asymmetric term is positive one way and zero the other | holds |

### Proposition 8.1, Appendix F.1

<!-- proof label="Proposition 8.1" ordinal="2" digest="941acd96a704f2e4" -->
Status: read-stepwise.

| # | claim | premises | verdict |
|---|---|---|---|
| 1 | M_i = C_i ∘ π_self | the description of self-modelling as compression of self-generated data | definition |
| 2 | ‖M_i‖ ≤ ‖C_i‖‖π_self‖ | submultiplicativity of operator norms | holds (Lean) |

### Proposition 8.2, Appendix F.1

<!-- proof label="Proposition 8.2" ordinal="2" digest="f7b619d2520681ee" -->
Status: read-stepwise.

| # | claim | premises | verdict |
|---|---|---|---|
| 1 | (i) first-order expectation is zero | isotropy of the direction | holds |
| 2 | (ii) under selection the gain is half the gradient norm times E\|cos\|, of order d^{−1/2} | symmetry; the Beta law of the squared first coordinate | holds (fifth pass; recomputed) |
| 3 | the role of the step-size restriction | | holds as corrected in the fifth pass |
| 4 | (iii) a self-model increases the gain | the accuracy of the gradient estimate increases with ‖M‖ | assumption: the hypothesis of (iii), stated in the proposition |

### Proposition 8.4, Appendix F.2

<!-- proof label="Proposition 8.4" ordinal="2" digest="3713c3949441fa1c" -->
Status: read-stepwise.

| # | claim | premises | verdict |
|---|---|---|---|
| 1 | three permissions are necessary for parameter modification, forming A* | the description of the parameter tier | assumption |
| 2 | Φ = 0 when a required permission is missing | step 1 | corrected: v4.75 wrote "A ⊂ A*", which is neither necessary nor sufficient for a missing permission; the condition is A* ⊄ A |
| 3 | diagnosis needs ‖M‖ > 0, which needs ‖C‖ > c_M | Proposition 8.1 gives only ‖C‖ > 0; c_M is the threshold structure of Theorem 5, assumed | corrected: v4.75 attributed the threshold to Proposition 8.1, against Theorem 5's status note |

### Proposition 8.5, Appendix F.3

<!-- proof label="Proposition 8.5" ordinal="2" digest="374bbcf49dea708a" -->
Status: read-stepwise.

| # | claim | premises | verdict |
|---|---|---|---|
| 1 | the evaluator's decision function is eventually representable | representational monotonicity; divergence of the dimension count; representability of the evaluator at some finite count | corrected: v4.75 used "specified by finitely many parameters" where representability at a finite count is what the argument needs; it is now hypothesis (iii), as in the Lean statement |
| 2 | with ‖M‖ > 0 the system can modulate its output toward evaluator expectations | the self-model and the evaluator model | assumption |
| 3 | ‖P₀ − P̂₁‖_TV can be driven below any δ > 0 | | corrected: does not follow; the distance is bounded by the error with which the system represents P₀, which the argument does not quantify; the proposition now says so |

### Theorem 5, Appendix F.4

<!-- proof label="Theorem 5" ordinal="2" digest="dbdaf1192b9b80ab" -->
Status: read-stepwise.

| # | claim | premises | verdict |
|---|---|---|---|
| 1 | (i) ‖M_eff‖ = 0 below c_M | c_M defined as the least compression norm with positive mutual information | definition |
| 2 | (ii) t_C ≤ t_M | (i): {‖M‖ > 0} ⊂ {‖C‖ ≥ c_M}, so the infima are ordered | corrected: v4.75 stated t_C < t_M, which does not follow from the infimum definitions |
| 3 | (iii) t_M < t_O | ‖M‖ = 0 before t_M; continuity of ‖M(t)‖ keeps it below m_O after t_M | corrected: v4.75 concluded "t_M > t_C" here, which is claim (ii), and did not state the continuity it needs |
| 4 | (iv) | | assumption: heuristic, stated as such |

### Corollary 8.1, Appendix F.5

<!-- proof label="Corollary 8.1" ordinal="2" digest="67f486c534d74e3e" -->
Status: read-stepwise.

| # | claim | premises | verdict |
|---|---|---|---|
| 1 | behavioural detection is unreliable once ‖C‖ > max(c_D, c_M) | Proposition 8.5 | holds relative to Proposition 8.5 and its assumptions |
| 2 | the safety window closes before the system crosses criticality | | corrected: v4.75 asserted that both thresholds lie below the critical capability, which no axiom gives (they bound the compression norm, i_c bounds the gauge); it is now an assumption stated at Equation (46), which orders the two windows in time |

### Proposition G.1

<!-- proof label="Proposition G.1" ordinal="1" digest="bec67df8ecbb361c" -->
Status: read-stepwise.

| # | claim | premises | verdict |
|---|---|---|---|
| 1 | unitary evolution keeps the norm constant, contradicting (P2) | unitarity | holds (Lean `unitary_incompatible_with_superlinear`) |
| 2 | (P1) + (P2) + (P3) cannot hold together in any Hilbert space | | corrected: false; ψ_n = e^{2ⁿ}(e₀ + … + e_n), U_n(φ) = ⟨ψ_n, φ⟩ψ_{n+1}/‖ψ_n‖² in ℓ² satisfy all three with linear U_n (section 6 of verify_proof_reading.py); the proposition is restated for unitary evolution |
| 3 | the (P1) and (P3) paragraphs | | corrected: they are remarks on the standard formalism, not steps of a proof, and now say so |

## Statements without a proof paragraph

### Corollary 7.2 (Power-Law Ceiling)

<!-- statement label="Corollary 7.2" -->
Status: no proof paragraph.

The derivation is the paragraph after Equation (30): ψ is strictly concave in the
power-law model, so its maximiser (1 + α)^{−1/α} i_c is the only local
maximiser, hence the ceiling of Theorem 2; the monotonicity of the fraction in α
is shown there by the sign of the derivative of −ln(1 + α)/α. Read: holds.

### Corollary 7.3 (Investment-Driven Crossing)

<!-- statement label="Corollary 7.3" -->
Status: no proof paragraph.

Immediate from Theorem 1(b): a drive above ε_c leaves no subcritical fixed point,
and the orbit leaves the subcritical interval in finitely many steps. Read: holds.

### Theorem 4 (Dimensional Impossibility)

<!-- statement label="Theorem 4" -->
Status: no proof paragraph.

Proved in Appendix D (Proposition D.1, recorded above); the text after the
theorem points there. Read with D.1: the statement was garbled ("at least two
i_AGI after sufficiently many…") and is corrected; the remark on the
growth-rate regime contradicted Appendix D on whether the regime controls the
rate, and is corrected.

### Proposition 9.3 (The Isotropic Sector)

<!-- statement label="Proposition 9.3" -->
Status: no proof paragraph.

The statement is machine-checked (Lean `sector93_*` declarations, Section 9.3
rows of Table H.1) and carries its end mark in the statement paragraph. Read:
holds. Section 9.3's Axiom Group I paragraph, which claimed Axiom I.3, is
corrected separately: a sequence with growing support has a limit outside the
state space.
