# Derivation Audit — Intelligence Space v4.6

A single pass through the whole chain, from the axioms to the headline results.
Every inference is classified:

- **[A]** axiom, assumed
- **[D]** derived, with the proof checked
- **[H]** hypothesis added at the point of use, not an axiom and not derived
- **[G]** gap: the drafted argument does not establish the drafted claim
- **[X]** error: the drafted claim is false as stated

Each **[H]** is accompanied by an independence witness — a model satisfying
every earlier axiom and violating the conclusion — so that no hypothesis is
carried silently. Numerical support is from `chain_audit.py`, all checks
passing.

---

## 1. The load-bearing spine

Almost everything in the paper descends through a single narrow channel:

```
Axiom II.4  (spectral attainment)
Axiom II.5  (aligned drive)          →  x_{n+1} = ρ(x_n)·x_n + ε_n     [Eq 5c]
Axiom III.2 (isotropy)
```

Every dynamical result — Lemma 7.1, Theorems 1, 2 and 3, Corollaries 7.1–7.3,
and all of Appendix B — is a statement about this one scalar recursion. Nothing
in that layer uses the cone, the quasi-metric, the comparability functional, or
the dimension-generating structure. Those enter only at Layer 6 and beyond.

This is worth stating plainly because it determines where the framework is
fragile. If Eq (11) is right, the dynamical theory follows. If isotropy fails,
none of it survives in its present form, and Proposition 8.3 shows that the
natural repair is blocked.

---

## 2. Layer 0 — the axioms as actually used

| Axiom | Used by | Status |
|---|---|---|
| I.1 cone, gauge, quasi-triangle | metric structure; Prop 8.3 | [A] |
| I.2 quasi-metric | comparability | [A] |
| I.3 bounded forward completeness | technical; no theorem below depends on it | [A] |
| II.1–II.2 self-action, orbit | everything | [A] |
| II.3 monotonicity | strict increase of ρ | [A], see 3.1 |
| II.4 spectral attainment | Eq (11) | [A] |
| II.5 aligned drive | Eq (11) | [A], see 3.2 |
| III.1 sign of λ about i_c | Theorem 1 | [A] |
| III.2 isotropy | Eq (11) closes | [A] |
| III.3a / III.3b regime | asymptotic rates only | [A] |
| IV.1–IV.3 comparability | Theorem 3 | [A] |

Three models are used as witnesses throughout, all with i_c = 1, all verified
to satisfy II.3, III.1 and III.2:

- power law, ρ(x) = x^0.5 — satisfies III.3a
- saturating, ρ(x) = exp(λ_max(1 − 2/(1+x))) with λ_max = ln 2 — satisfies III.3b
- staircase, two logistic steps normalised so ρ(1) = 1 — satisfies III.3b, ψ multimodal

---

## 3. Layer 1 — the scalar reduction

### 3.1 Strict monotonicity of ρ **is** derivable, but only under a reading currently left in a remark

Theorem 1 assumes ρ strictly increasing. Axiom II.3 gives monotonicity of the
**operator norm** ‖T_i‖, while ρ(T_i) is the **spectral radius**, and in general
ρ(T) ≤ ‖T‖ with strict inequality possible. Monotone operator norm therefore
does not by itself force monotone ρ.

What closes the gap is the reading of Axiom II.4 given in its remark: the
operator norm is the supremum amplification ratio, and II.4 asserts that this
supremum is attained at the state itself, so ρ(T_i) = ‖T_i‖. Under that reading
II.3 gives strict monotonicity of ρ immediately.

**[D] conditional on making the remark part of the axiom.** Recommendation:
move the identification ρ(T_i) = ‖T_i‖ into the statement of Axiom II.4. As it
stands, a referee reading only the axiom statements will find Theorem 1's
hypothesis unjustified.

### 3.2 Aligned drive forces the input to be parallel — three consequences

Axiom II.5 asserts equality in the triangle inequality: ‖T_i i + e‖ = ‖T_i i‖ +
‖e‖. In a strictly convex ambient norm, equality holds only for parallel
vectors. Verified: over 20 000 random pairs in ℝ⁴ under the Euclidean norm, no
equality case was non-parallel.

Hence the driven orbit is

  i_{n+1} = (1 + ε_n/‖T_i i‖) · T_i i.

**(a) [D]** The cone-preservation requirement in Definition 3.1 is redundant:
i_{n+1} is a positive scalar multiple of T_i i, which lies in the cone by
Axiom II.1, and the cone is closed under positive scaling by Axiom I.1.

**(b) [D]** The aligned drive has a clean geometric reading that the draft does
not state: **a push of fixed magnitude along the direction the system is
already taking.** This is worth adding, because "additive exogenous supply"
otherwise sounds like an arbitrary vector.

**(c) [D]** It remains genuinely additive in norm, and therefore distinct from
the multiplicative drive rejected in modelling choice (M9). Verified: from
x₀ = 1.5 with α = 0.5, the additive drive ε = 0.1 gives 4.775478 at step 3
while a multiplicative drive δ = 0.10 gives 6.179072. The distinction is
between a constant absolute increment and a constant relative one, and only the
former produces a stable positive equilibrium.

### 3.3 **[X] Axiom II.5's remark cites the wrong inequality**

The remark reads: "For a general input the quasi-triangle inequality of
Axiom I.1 gives only ‖T_i i + e‖ ≤ ‖T_i i‖ + ε." This is wrong twice over. The
quasi-triangle inequality of Axiom I.1 is a statement about the quasi-metric
d(·|·) with constant K* ≈ 1.2293; what is being used here is **subadditivity of
the ambient norm on V**, a different object with constant 1. The cone itself
has no addition, so the inequality cannot be a statement about the gauge alone.

Correction: cite the norm of the ambient space V introduced in the Section 2
terminology remark, not Axiom I.1.

---

## 4. Layer 2 — Lemma 7.1

### 4.1 **[D]** but provable under a weaker hypothesis than the one used

The drafted proof uses g′(x) = ρ′(x)x + ρ(x) > 0, requiring ρ differentiable —
which is nowhere assumed.

Parts (i)–(iii) need only that g is strictly increasing, and

  ρ(x)·x is a product of two strictly positive, strictly increasing functions,

hence strictly increasing with no differentiability whatever. Verified on a ρ
with a kink at x = 0.6: ρ(x)·x is strictly increasing throughout, and every one
of 1 200 sampled orbits across four models is monotone.

Only part (iv) — stability iff ψ′ > 0 — needs differentiability, and only at
the fixed point.

**Recommendation:** split the lemma. State (i)–(iii) from monotonicity alone,
and attach differentiability at the fixed points as a hypothesis of (iv) only.
This is a strict strengthening and costs nothing.

### 4.2 **[D]** The no-oscillation conclusion is robust

Since ρ > 0 and increasing forces g′ > 0 wherever g is differentiable, the flip
instability g′ < −1 that produces period doubling in generic scalar maps cannot
occur. Equivalently ψ′ < 1 everywhere. This is a genuine structural result, not
an artefact of the models: it follows from positivity of the spectral radius.

---

## 5. Layer 3 — Theorem 1

### 5.1 The endpoint behaviour of ψ **[D]**

ψ(x) = x(1 − ρ(x)).

- x → 0⁺: ρ is positive and increasing, so ρ(0⁺) = inf ρ exists and is finite,
  and ψ → 0. No boundedness assumption is needed beyond monotonicity.
- x → i_c⁻: needs ρ(i_c⁻) = 1, which requires **continuity of ρ at i_c**.
  Axiom III.1 fixes only the sign on either side.

Hence ψ extends continuously to [0, i_c] vanishing at both ends and positive
inside, so ε_c = sup ψ is attained at an interior point and is strictly
positive. Verified: closed form α(1+α)^{−(1+α)/α} matches the numerical
supremum to 1e-9 at α = 0.5.

### 5.2 **[X] "super-exponentially" is wrong in Theorem 1(a) and (b)**

Both parts assert that orbits above the effective threshold "diverge
super-exponentially". Super-exponential divergence is Proposition B.0, which
requires **Axiom III.3a**. Under Axiom III.3b divergence is merely exponential.

Verified: under the saturating model from x₀ = 1.5, after 60 steps the ratio of
successive logarithms is 1.013225, converging to 1 as (n+1)/n, not to 1 + α.

**Correction:** in Theorem 1(a) and (b), replace "diverges super-exponentially"
with "diverges", and add "at the rate given by Proposition B.0 under Axiom
III.3a and Proposition B.0b under Axiom III.3b."

This matters beyond wording: as drafted, Theorem 1 silently imports a
regime assumption into a result advertised as regime-independent, which is
exactly the confusion Stage 1.2 was meant to remove.

### 5.3 The divergence itself is regime-independent **[D]**

A cleaner argument than the one drafted, which should replace it: above the
threshold the orbit is increasing by Lemma 7.1. If it were bounded it would
converge to a fixed point, at which ρ = 1, that is to i_c — impossible for a
sequence increasing from a point already above i_c. Hence it is unbounded. No
growth-rate regime is used.

### 5.4 Verified conclusions **[D]**

Fixed-point counts at ε = 0.25, 0.75, 0.999 × ε_c are 2, 2, 2; at 1.001 and
2.0 × ε_c they are 0, 0. Basins: from 1e-6 and from 0.999·x₊ the orbit
converges to x₋ = 0.111111; from 1.001·x₊ and from 5.0 it diverges. Undriven
subcritical orbit reaches 0 exactly.

---

## 6. Layer 4 — Corollaries 7.1, 7.2 and Theorem 2

All **[D]**, all verified.

- **7.1** x₊(ε) strictly decreasing over 300 drive values; x₊(0⁺) → 1.
- **Theorem 2(i)** with M\* the rightmost local maximiser: sup stable level
  0.819635 < M\* = 0.839872 on the staircase model.
- **The weaker bound is false**, as the draft's remark claims: at ε = 0.073019
  the staircase model has a stable level at 0.477504 exceeding argmax ψ =
  0.357081. The distinction between "rightmost local maximiser" and "global
  maximiser" is therefore not pedantic.
- **7.2** ceiling (1+α)^{−1/α} lies strictly in (1/e, 1) at α = 0.05, 0.1, 0.5,
  1.0, 2.0, 8.0 and is strictly increasing over 4 000 values of α in [0.01, 20].
  The monotonicity has a one-line proof worth adding: the derivative of
  −ln(1+α)/α has numerator ln(1+α) − α/(1+α), positive for all α > 0.

---

## 7. Layer 5 — Appendix B

### 7.1 Rates **[D]**

B.1 double-exponential: ln-ratio 1.5000000000 under the power law. B.0′: the
same to ten digits at ε = 0, 0.1, 1.0 and 10.0 — the drive does not perturb the
rate even when it is large relative to the initial state. B.0b: logarithmic
increment 0.6931471806 = ln 2 under saturation.

### 7.2 **[G] Proposition B.1b(ii)'s proof does not establish divergence**

The drafted proof bounds Σ_k Λ′(ξ_k) ≤ TV(Λ)/λ(x₂,₀) and then argues that under
Axiom III.3a, TV(Λ) = ∞ "and the sum diverges". **That does not follow.** An
upper bound of ∞ is vacuous, and the underlying reason it is not automatic is
that the orbit's step size Λ(u_n) also grows without bound under III.3a, so the
sum samples Λ′ ever more sparsely.

**Correct argument, covering both directions at once.** The u-orbit advances by
Λ(u_n) per step, so the sum is an integral comparison with density 1/Λ:

  Σ_k Λ′(ξ_k) ≍ ∫ Λ′(u)/Λ(u) du = ln Λ(u) − ln Λ(u₀).

This diverges if and only if Λ is unbounded. Under III.3a, ln Λ → ∞ and the
product Π(1 + Λ′) diverges, giving Δ_n → ∞. Under III.3b, ln Λ is bounded and
the product converges, giving Δ_∞ < ∞. The equivalence (iii) follows directly,
without needing the total-variation bound at all.

The power-law case is the sanity check: Λ(u) = αu, Λ′ ≡ α, and Σ α = ∞. The
measured separation factor is exactly 1 + α = 1.500000000 per step.

### 7.3 **[G] The stated bound is valid but a natural tightening is false**

The drafted bound Δ_∞ ≤ Δ₀·exp(TV(Λ)/λ(x₂,₀)) is correct: measured
Δ_∞ = 5.784988e-03 against a bound of 5.457087e-02, a factor of nine of slack.

The obvious tightening suggested by the integral argument, Δ₀·(λ_max/λ₀), is
**false**: it gives 4.997502e-03, below the measured 5.784988e-03. Keep the
drafted bound and label it as loose; do not replace it with the ratio form.

---

## 8. Layer 6 — Theorem 3

**[D] and genuinely regime-independent**, which is the single most important
structural fact in the revision.

The proof needs only that the observer's norm is fixed while the system's
diverges, plus continuity of the comparability functional at zero (Axiom IV).
Divergence holds in both regimes by 5.3.

Verified windows at ‖i_H‖ = 0.9, β = 0.5, x₀ = 1.5:

| θ | III.3a (power) | III.3b (saturating) |
|---|---|---|
| 0.3 | 5 | 7 |
| 10⁻⁶ | 11 | 44 |
| 10⁻¹² | 13 | 83 |

The ratio between regimes grows from 1.4 to 6.4 as θ falls, confirming the
doubly-versus-singly logarithmic dependence that Prediction 3′(c) proposes as
the discriminating test. **The safety conclusion does not rest on the
unearned axiom; only the claim that the window is short in absolute terms
does.**

---

## 9. Hypotheses beyond the axioms, with independence witnesses

Four hypotheses are used that are neither axioms nor consequences. Each is
independent, demonstrated by a model satisfying every earlier axiom.

| Hypothesis | Used in | Witness that it is independent |
|---|---|---|
| ρ continuous | Theorem 1 (IVT step; ψ(i_c⁻) = 0) | A ρ jumping at x = 0.5, positive, increasing, correct sign about i_c: ψ jumps by 0.2375, so the intermediate value step fails outright |
| ψ unimodal | Theorem 1(a′) | Staircase ρ: fixed-point counts of 2 **and 4** across 40 drive values |
| level set finite | Theorem 1(a) | A ρ making ψ constant to 8.3e-17 across [0.31, 0.59]: the fixed-point set is a continuum |
| fixed points hyperbolic | Theorem 1(a), Theorem 2 | Any tangency ε = ψ(local max) gives ψ′ = 0, hence g′ = 1 and a non-hyperbolic point |
| ρ differentiable | Lemma 7.1(iv) only | Kinked ρ at x = 0.6 satisfies (i)–(iii) with no derivative |

The first three are currently stated inside the theorems, which is acceptable,
but they are not flagged in Section 1.5's mapping from observations to
modelling choices. **Recommendation:** add a fourth column to that mapping, or
a short subsection, listing the regularity hypotheses separately from the
axioms. As it stands, Section 1.5 gives the impression that the axiom list is
the complete set of assumptions, and it is not.

---

## 10. What each headline result actually rests on

| Result | Axioms | Regularity | Regime |
|---|---|---|---|
| Lemma 7.1(i)–(iii) | II.3, II.4, II.5, III.2 | ρ > 0, increasing | none |
| Lemma 7.1(iv) | as above | + differentiable at fixed points | none |
| Theorem 1(a) | + III.1 | + continuity, finite level set, hyperbolicity | none |
| Theorem 1(a′) | as (a) | + unimodality of ψ | none |
| Theorem 1(b), (c) | as (a) | continuity | none |
| Corollary 7.1 | as (a′) | as (a′) | none |
| Theorem 2 | as (a) | as (a) | none |
| Corollary 7.2 | as (a′) | power-law form | none |
| Corollary 7.3 | as (a) | as (a) | none |
| Prop B.0, B.1 | as (a) | as (a) | **III.3a** |
| Prop B.0b, B.1b(i) | as (a) | as (a) | **III.3b** |
| Prop B.1b(iii) | as (a) | as (a) | none — it is the equivalence |
| Theorem 3 | + IV.1–IV.3 | continuity of φ at 0 | none |
| Theorem 4 | + §6.1 dimension generation | Appendix D rate argument | **III.3a**, not re-derived |
| Theorem 5 | + CMO decomposition | Prop 8.1, 8.2 | none |
| Prop 8.5, Cor 8.1 | + universality of compression | qualitative c_D | none |

Two rows deserve emphasis. **Theorem 4 is the only headline result still
carrying an un-re-derived regime dependence**, flagged in §11.1.1 but not
fixed. And **Corollary 8.1, the safety window, inherits the universality
assumption of Proposition 8.5** — which §11.3 records as not derivable from the
axioms. The safety chain is therefore no stronger than that assumption,
regardless of how tight the dynamics are.

---

## 11. Circularity check

Three potential loops were checked and none is present.

**H1 and Axiom III.3a.** Proposition B.1b(iii) makes them equivalent. If (H1)
were still presented as an observation justifying III.3a, the framework would
assume its conclusion. After the Stage 1.2 rewrite, (H1) is labelled a
hypothesis and III.3a a case, with the equivalence stated as a result. No
circularity, but the equivalence must remain visible or the loop reappears.

**ε_c and §10.2.** The identification of ε_c with the clean-data threshold is a
correspondence claim, not a derivation, and no result uses it. Safe.

**Theorem 2 and Corollary 7.3.** 7.3 concerns drives above ε_c and Theorem 2
concerns drives below it. Disjoint; no mutual dependence.

---

## 12. Actions required in v4.6

Ordered by severity.

1. **[X] Theorem 1(a) and (b):** delete "super-exponentially", cite B.0 / B.0b
   for the rate. This is the only outright false statement found.
2. **[X] Axiom II.5 remark:** cite subadditivity of the ambient norm, not the
   quasi-triangle inequality of Axiom I.1.
3. **[G] Proposition B.1b(ii):** replace the total-variation argument with the
   integral comparison Σ Λ′ ≍ ln Λ, which proves both directions.
4. **[G] Proposition B.1b(i):** keep the bound, label it loose; explicitly do
   not tighten it to Δ₀·λ_max/λ₀, which is false.
5. **Axiom II.4:** move the identification ρ(T_i) = ‖T_i‖ from the remark into
   the axiom, so that strict monotonicity of ρ is derivable rather than assumed.
6. **Lemma 7.1:** split into (i)–(iii) from monotonicity alone and (iv) with
   differentiability. Strict strengthening.
7. **Theorem 1:** replace the divergence argument with the increasing-and-
   unbounded argument of §5.3, which is shorter and regime-free.
8. **Definition 3.1 / Axiom II.5:** state that alignment forces the input
   parallel to the self-action output; note that cone preservation is then
   automatic, and give the geometric reading.
9. **Section 1.5:** add the regularity hypotheses of §9 as a separate list.
   They are currently invisible in the assumptions inventory.
10. **Corollary 7.2:** add the one-line monotonicity proof for the ceiling.

Items 1–4 are corrections. Items 5–10 are strengthenings that reduce the
number of unexplained assumptions a referee will encounter.

---

## 13. Verification record

`chain_audit.py`, all checks passing. Layers L0 through L7, covering: axiom
instantiation in three models; the parallelism consequence of aligned drive;
monotonicity without differentiability; fixed-point counts and basins across
five drives; threshold depression over 300 drive values; the sustainment
ceiling on a multimodal model including the explicit failure of the weaker
bound; the ceiling's range and monotonicity over 4 000 exponents; all four
asymptotic propositions; the falsity of the tightened separation bound;
alignment windows at three thresholds in both regimes; and independence
witnesses for continuity, unimodality and finiteness of the level set.
