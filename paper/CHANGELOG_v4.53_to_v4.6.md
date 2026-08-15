# Changelog, v4.53 to v4.6

## Corrections

Two statements in v4.53 were false and are corrected.

Theorem 1 asserted that orbits above the effective threshold diverge
super-exponentially. That rate holds only under the unbounded growth regime;
under saturation the divergence is exponential. The rate claim is now attached
to Propositions B.0 and B.0b rather than to Theorem 1. The same correction was
applied to the proof of Proposition 6.1.

The counterexample printed in Appendix E was a transcription error: the norms
and asymmetry parameter given do not refute K = 1 + η, and at the value quoted
the two competing constants coincide. The configuration actually verified in
Lean is recorded, and the sharp constant K\* ≈ 1.229307 is reported.

Two arguments did not establish what they claimed. The spherical-cap
calculation behind Proposition 8.2 conflated a vanishing first-order term with
a bound of order 1/d, misstated the alignment magnitude by a factor of the
square root of the dimension, and omitted selection; the proposition is
restated as an efficiency claim. The proof of Proposition B.1b derived
divergence from an infinite total variation, which does not follow; it now uses
an integral comparison that settles both regimes.

## Additions

An exogenous drive term, with the phase structure it induces: a critical drive,
threshold depression, a sustainment ceiling strictly interior to the
subcritical region, and a route to criticality through sustained external
investment alone. The growth-rate axiom is split into unbounded and saturating
regimes, and every result is labelled with the regime it requires. A gauge
trilemma showing that isotropy, the CMO criticality condition, and a compatible
gauge cannot all hold.

## Removals

Section G.7, together with Corollary G.2 and Proposition G.3, which rested on
an undefined object and an unproved isomorphism and concluded that
self-improving systems compute non-recursive functions. The misapplication of
Wigner's theorem. The condition κ(c, 0, ·) < 1 in Section 8.5 and the
single-axis compensation claim in Section 8.1, both incompatible with the
retained axioms. The description of the alignment window as three to fourteen
iterations, which was an artefact of an assumed observer level.

## Scope statements added

That the dynamical theory is a scalar theory and isotropy is load-bearing
rather than a technical convenience. That the self-action spectral radius has
never been measured, while the exogenous drive has. That four regularity
hypotheses are used beyond the axiom system, each with an independence witness.
