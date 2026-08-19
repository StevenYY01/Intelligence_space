-- Foundations
import IST.Basic
import IST.QuasiMetric
import IST.Cone

-- Axiom Groups I-IV
import IST.AxiomGroupI
import IST.AxiomGroupII
import IST.AxiomGroupIII
import IST.AxiomGroupIV
import IST.DimensionGeneration

-- Bundled structure
import IST.SelfActingCone

-- Amplification cascade (Layers 1-3)
import IST.Cascade.Stage1
import IST.Cascade.Stage2
import IST.Cascade.Stage3

-- Main divergence results (Layer 4)
import IST.Divergence.PropB0
import IST.Divergence.PropB1
import IST.Divergence.PropB2

-- Principal theorems (Layers 3-7)
import IST.PhaseTransition
import IST.Invisibility
import IST.AlignmentWindow
import IST.DimensionalImpossibility
import IST.Hierarchy

-- CMO framework (Layers 3-7)
import IST.CMO.Definition

-- Concrete models (Layer C)
import IST.ConcreteModels.ScalarModel
import IST.ConcreteModels.MultiDimModel
import IST.ConcreteModels.MatrixModel

-- Supporting results
import IST.QuasiMetricVerification

-- Appendix G
import IST.HilbertIncompatibility

-- v4.7 driven dynamics
import IST.MonotoneDynamics
import IST.Sustainment
import IST.DrivenPhaseStructure
import IST.BoundedSustainment
import IST.GaugeTrilemma
import IST.SaturatingRegime
import IST.Unimodal
import IST.IntelligenceExplosion
import IST.Detectability
import IST.Separation
import IST.Consistency
import IST.NonTriviality
import IST.Independence
import IST.IndependenceII4
import IST.MonotoneConvergence
import IST.InvestmentCrossing
import IST.ScalarReduction
import IST.Divergence.AlignmentWindow

/-!
  # IST.lean
  ## Root module for the Intelligence Space Theory Lean 4 formalization

  This project formalizes the mathematical content of:
  "On the Mathematical Structure of Intelligence Space:
   A Self-Acting Quasi-Metric Cone Framework" (v4.7)
  by Yong Yang, University of South Carolina.

  ### Project statistics, computed from source
  - **Source files**: 34
  - **Lines**: ~4915
  - **Theorems and lemmas**: 129 (including private ones)
  - **Declared axioms beyond Lean's three**: 12, all in the concrete
    model instances; see `README.md` for the list and for which results
    depend on them
  - **Incomplete proofs**: none
  - **Verification**: `lake env lean AxiomReport.lean` prints the axiom
    dependencies of every result cited in the paper. Results are checked
    relative to the axiom typeclasses, whose hypotheses do not appear in
    those reports.

  ### Correspondence with the paper, v4.7 numbering
  - `PhaseTransition.lean` -- Theorem 1(c), the undriven phase dichotomy
  - `DrivenPhaseStructure.lean` -- Theorem 1(a), (b), Corollary 7.1
  - `MonotoneDynamics.lean` -- Lemma 7.1(i), (iii); Definition 3.2
  - `Sustainment.lean` -- Eq (28), the sustainment function; Corollary 7.2
  - `BoundedSustainment.lean` -- Theorem 2, bounded sustainment
  - `Unimodal.lean` -- Theorem 1(a'), uniqueness on each side of the peak
  - `SaturatingRegime.lean` -- Proposition B.0b, growth under saturation
  - `GaugeTrilemma.lean` -- Proposition 8.3, the homogeneity step
  - `AlignmentWindow.lean` -- Theorem 3, finite alignment window
  - `DimensionalImpossibility.lean` -- Theorem 4, dimensional impossibility
  - `CMO/Definition.lean` -- Propositions 8.1, 8.2, 8.4, 8.5; Theorem 5;
    Corollary 8.1
  - `Invisibility.lean` -- Proposition 6.1, structural invisibility
  - `Divergence/PropB0-B2.lean` -- Propositions B.0, B.1, B.2
  - `Hierarchy.lean` -- the cumulative hierarchy and its direct limit
  - `QuasiMetricVerification.lean` -- Appendix E; the quasi-triangle
    inequality with K = 2, which is valid but not sharp. The sharp constant
    K* ~ 1.2293 is a numerical result and is not formalized.
  - `HilbertIncompatibility.lean` -- Appendix G, Proposition G.1,
    incompatibility with linear unitary dynamics

  ### Axioms of the paper, as typeclasses
  - I.1-I.2: cone structure, quasi-metric
  - I.3: bounded forward completeness, stated in the paper but not carried
    in `AxiomGroupI`; no result below uses it
  - II.1-II.4: self-action operator, orbit, monotonicity, spectral attainment
  - II.5: aligned drive, entering through `Driven.drivenOrbit`
  - III.1: critical threshold
  - III.2: isotropy
  - III.3a / III.3b: growth-rate regime. Axiom III.3a is a field of
    `AxiomGroupIII`; results whose statement mentions super-exponential growth
    inherit it from there rather than from an explicit hypothesis.
  - IV.1-IV.3: comparability, controlled asymmetry, compatibility

  ### Deliberate divergences from the paper
  Lemma 7.1(i)-(iii) is proved without differentiability; stability in
  Theorem 2 is a two-sided order condition; unimodality in Theorem 1(a') is an
  order condition. Each assumes less than the paper's formulation. The second
  clause of Proposition 8.3 and the sharpness of the quasi-triangle constant
  are left to the numerical verification. See `README.md`.

  ### Concrete models
  `ScalarModel` is fully proved. `MultiDimModel` carries explicit axioms for
  the anisotropic instance; the isotropic instance `isoMultiDimSAC` is free of
  them. `MatrixModel` axiomatizes spectral-theory facts not developed here and
  is used by no result in the correspondence above.
-/
















