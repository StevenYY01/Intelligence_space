/-
  IST/ConcreteModels/SaturatingModel.lean
  The saturating scalar model: a self-acting cone in the regime of Axiom III.3b,
  paper v4.75, Sections 4.2 and 9.

  Until v4.75 the saturating regime was inhabited only by a function on the
  reals (Proposition 9.6, `IST.Independence.regime_b_inhabited`), not by a
  self-acting cone, so the results the paper proves in both regimes were
  exercised in the unbounded one only. This model is a cone satisfying Axiom
  Groups I to IV together with Axiom III.3b. It shares the quasi-metric and the
  comparability of the scalar model (Definition 9.1) and replaces the power-law
  self-action by the saturating one, rho(x) = exp(lam (x - 1)/(x + 1)), whose
  logarithm increases to `lam`. At `lam = ln 2` it is the self-action of
  Proposition 9.6.

  In the model: Theorem 6(a) holds, Proposition B.0b holds with rate `lam`, the
  conclusion of Proposition B.0 fails, and the model is not in the unbounded
  regime.
-/
import IST.ConcreteModels.ScalarModel
import IST.SaturatingRegime

set_option relaxedAutoImplicit false

namespace IST.ConcreteModels

open Filter

/-- Parameters of the saturating model. -/
structure SaturatingParams where
  /-- The saturation value of the growth rate. -/
  lam : ℝ
  hlam : lam > 0
  /-- The drive supplied from outside, as in the scalar model. -/
  η : ℝ
  hη : η > 0
  /-- The comparability exponent, as in the scalar model. -/
  β : ℝ
  hβ_pos : β > 0
  hβ_lt : β < 1

/-- The scalar parameters whose quasi-metric and comparability the saturating
model shares. Their self-action exponent is never used: every field that
depends on it is replaced in `satSAC`. -/
def SaturatingParams.toScalar (p : SaturatingParams) : ScalarParams :=
  ⟨1, one_pos, p.η, p.hη, p.β, p.hβ_pos, p.hβ_lt⟩

/-- The saturating self-action, rho(x) = exp(lam (x - 1)/(x + 1)). -/
noncomputable def satRho (lam x : ℝ) : ℝ := Real.exp (lam * ((x - 1) / (x + 1)))

theorem satRho_pos (lam x : ℝ) : 0 < satRho lam x := Real.exp_pos _

theorem log_satRho (lam x : ℝ) :
    Real.log (satRho lam x) = lam * ((x - 1) / (x + 1)) :=
  Real.log_exp _

/-- The ratio (x - 1)/(x + 1) is strictly increasing on the positive reals. -/
theorem satFrac_strictMono {x y : ℝ} (hx : 0 < x) (h : x < y) :
    (x - 1) / (x + 1) < (y - 1) / (y + 1) := by
  rw [div_lt_div_iff₀ (by linarith) (by linarith)]
  nlinarith

theorem satRho_strictMono {lam x y : ℝ} (hlam : lam > 0) (hx : 0 < x)
    (h : x < y) : satRho lam x < satRho lam y :=
  Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_left (satFrac_strictMono hx h) hlam)

/-- The saturating model as a self-acting cone. The cone, the quasi-metric and
the comparability are those of the scalar model; the self-action, its spectral
radius and the compatibility function of Axiom IV.3 are replaced. -/
@[reducible]
noncomputable def satSAC (p : SaturatingParams) : SelfActingCone PosReal :=
  { scalarSAC p.toScalar with
    T := fun i j => ⟨satRho p.lam i.1 * j.1, mul_pos (satRho_pos _ _) j.2⟩
    selfApp := fun i => ⟨satRho p.lam i.1 * i.1, mul_pos (satRho_pos _ _) i.2⟩
    selfApp_eq := fun _ => rfl
    opNorm := fun i => satRho p.lam i.1
    spectralRadius := fun i => satRho p.lam i.1
    opNorm_nonneg := fun _ => le_of_lt (satRho_pos _ _)
    spectralRadius_nonneg := fun _ => le_of_lt (satRho_pos _ _)
    spectralRadius_le_opNorm := fun _ => le_rfl
    opNorm_strictMono := by
      intro ⟨i₁, hi₁⟩ ⟨i₂, hi₂⟩ h
      exact satRho_strictMono p.hlam hi₂ h
    spectral_attainment := by
      intro ⟨i, hi⟩
      rfl
    critThreshold := 1
    critThreshold_pos := one_pos
    supercritical := by
      intro ⟨i, hi⟩ h
      show 1 < satRho p.lam i
      have hf : 0 < (i - 1) / (i + 1) := div_pos (by linarith [show (1 : ℝ) < i from h])
        (by linarith)
      exact Real.one_lt_exp_iff.mpr (mul_pos p.hlam hf)
    subcritical := by
      intro ⟨i, hi⟩ h
      show satRho p.lam i < 1
      have hf : (i - 1) / (i + 1) < 0 :=
        div_neg_of_neg_of_pos (by linarith [show i < (1 : ℝ) from h]) (by linarith)
      exact Real.exp_lt_one_iff.mpr (mul_neg_of_pos_of_neg p.hlam hf)
    growthRate_strictMono := by
      intro ⟨i₁, hi₁⟩ ⟨i₂, hi₂⟩ h
      show Real.log (satRho p.lam i₂) < Real.log (satRho p.lam i₁)
      exact Real.log_lt_log (satRho_pos _ _) (satRho_strictMono p.hlam hi₂ h)
    compatFn := fun c a b =>
      c * satRho p.lam a ^ ((1 + p.β) / 2) * satRho p.lam b ^ ((1 - p.β) / 2)
    comp_compat := by
      intro ⟨i, hi⟩ ⟨j, hj⟩
      show (satRho p.lam i * i) ^ ((1 + p.β) / 2) * (satRho p.lam j * j) ^ ((1 - p.β) / 2) =
        i ^ ((1 + p.β) / 2) * j ^ ((1 - p.β) / 2) * satRho p.lam i ^ ((1 + p.β) / 2) *
          satRho p.lam j ^ ((1 - p.β) / 2)
      rw [Real.mul_rpow (le_of_lt (satRho_pos _ _)) (le_of_lt hi),
        Real.mul_rpow (le_of_lt (satRho_pos _ _)) (le_of_lt hj)]
      ring }

/-- **The saturating model satisfies Axiom III.3b**, with saturation value
`lam`. A definition rather than a theorem because the limit is data. -/
@[reducible]
noncomputable def satRegime (p : SaturatingParams) :
    @SaturatingRegime PosReal (satSAC p) :=
  @SaturatingRegime.mk PosReal (satSAC p) p.lam
    (by
      intro ⟨i, hi⟩
      show Real.log (satRho p.lam i) < p.lam
      rw [log_satRho]
      have hf : (i - 1) / (i + 1) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
      exact mul_lt_of_lt_one_right p.hlam hf)
    (by
      intro ε hε
      refine ⟨2 * p.lam / ε, ?_⟩
      intro ⟨i, hi⟩ h
      have hx : 2 * p.lam / ε < i := h
      show p.lam - ε < Real.log (satRho p.lam i)
      rw [log_satRho]
      have hx1 : 0 < i + 1 := by linarith
      have h1 : 2 * p.lam < i * ε := (div_lt_iff₀ hε).mp hx
      have key : p.lam * ((i - 1) / (i + 1)) = p.lam - 2 * p.lam / (i + 1) := by
        field_simp
        ring
      have h2 : 2 * p.lam / (i + 1) < ε := by
        rw [div_lt_iff₀ hx1]
        nlinarith
      rw [key]
      linarith)

/-- **The saturating model is not in the unbounded regime.** By the exclusion
of the regimes at the level of the cone. -/
theorem sat_not_unboundedRegime (p : SaturatingParams) :
    ¬ @UnboundedRegime PosReal (satSAC p) := by
  intro h
  exact @regimes_exclusive_cone PosReal (satSAC p) h (satRegime p)

/-- The state of norm two, supercritical in the saturating model. -/
def satTwo : PosReal := ⟨2, two_pos⟩

theorem satTwo_supercritical (p : SaturatingParams) :
    @isSupercritical PosReal (satSAC p) satTwo := by
  show (1 : ℝ) < 2
  norm_num

/-- **Theorem 6(a) in the saturating regime.** The orbit of a supercritical
state diverges. Theorem 6(a) is stated for every self-acting cone, and this
applies it in a cone where Axiom III.3a fails. -/
theorem sat_orbitNorm_tendsto_atTop (p : SaturatingParams) :
    Tendsto (@orbitNorm PosReal (satSAC p).toAxiomGroupI (satSAC p).toAxiomGroupII satTwo)
      atTop atTop :=
  @Cascade.orbitNorm_tendsto_atTop PosReal (satSAC p) satTwo (satTwo_supercritical p)

/-- **Proposition B.0b in the saturating model.** The logarithmic increments of
the orbit converge to `lam`: the growth is exponential at rate `lam`. -/
theorem sat_prop_B0b (p : SaturatingParams) :
    Tendsto (fun n =>
      Real.log (@orbitNorm PosReal (satSAC p).toAxiomGroupI (satSAC p).toAxiomGroupII
        satTwo (n + 1)) -
      Real.log (@orbitNorm PosReal (satSAC p).toAxiomGroupI (satSAC p).toAxiomGroupII
        satTwo n))
      atTop (nhds p.lam) :=
  @prop_B0b PosReal (satSAC p) (satRegime p) satTwo (satTwo_supercritical p)

/-- **Proposition B.0 without its regime hypothesis is false.** In the saturating
model the orbit of a supercritical state does not grow super-exponentially, so
the hypothesis `UnboundedRegime` in `IST.Divergence.prop_B0` cannot be dropped. -/
theorem sat_not_superExponential (p : SaturatingParams) :
    ¬ SuperExponentialGrowth
      (@orbitNorm PosReal (satSAC p).toAxiomGroupI (satSAC p).toAxiomGroupII satTwo) :=
  @prop_B0_fails_saturating PosReal (satSAC p) (satRegime p) satTwo (satTwo_supercritical p)

end IST.ConcreteModels
