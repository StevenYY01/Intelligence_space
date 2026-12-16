/-
  IST/ConcreteModels/ScalarModel.lean
  Scalar Power-Law Model (Definition 9.1) and Axiom Verification (Prop 9.2)

  Strategy: Build a single `SelfActingCone PosReal` definition with ALL
  fields directly, avoiding typeclass resolution issues with parametric instances.

  Level: C (concrete model computation)
  Eqs verified: (4), (47)-(50)
-/
import IST.QuasiMetricVerification
import IST.DrivenCone
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.NhdsWithin

namespace IST.ConcreteModels

/-- The positive reals as a subtype. -/
def PosReal := {x : ℝ // x > 0}

/-- Scalar model parameters. -/
structure ScalarParams where
  /-- The self-action exponent. -/
  α : ℝ
  hα : α > 0
  /-- The drive supplied from outside. -/
  η : ℝ
  hη : η > 0
  /-- The comparability exponent. -/
  β : ℝ
  hβ_pos : β > 0
  hβ_lt : β < 1

private lemma max_zero_eq_of_nonneg {x : ℝ} (hx : 0 ≤ x) : max 0 x = x :=
  le_antisymm (max_le hx (le_refl x)) (le_max_right 0 x)

private lemma max_zero_eq_zero_of_nonpos {x : ℝ} (hx : x ≤ 0) : max 0 x = 0 :=
  le_antisymm (max_le (le_refl 0) hx) (le_max_left 0 x)

/-- The full Self-Acting Cone instance for the scalar model.
    All fields from all ancestor classes are provided explicitly.
    This is the CONSISTENCY PROOF: compilation = axiom system is satisfiable. -/
@[reducible]
noncomputable def scalarSAC (p : ScalarParams) : SelfActingCone PosReal where
  -- === PointedCone fields ===
  norm := fun ⟨x, _⟩ => x
  smul := fun s ⟨x, hx⟩ => if hs : s > 0 then ⟨s * x, mul_pos hs hx⟩ else ⟨x, hx⟩
  norm_nonneg := fun ⟨x, hx⟩ => le_of_lt hx
  norm_smul := by
    intro s ⟨x, hx⟩ hs
    simp only
    rw [dif_pos hs]

  -- === QuasiMetricSpace fields ===
  qdist := fun ⟨i, _⟩ ⟨j, _⟩ => i * |i - j| / (i + j) + p.η * max 0 (j - i)
  qdist_nonneg := by
    intro ⟨i, hi⟩ ⟨j, hj⟩
    simp only
    apply add_nonneg
    · apply div_nonneg
      · exact mul_nonneg (le_of_lt hi) (abs_nonneg _)
      · linarith
    · apply mul_nonneg (le_of_lt p.hη)
      exact le_max_left 0 _
  qdist_self := by
    intro ⟨i, hi⟩
    simp only [sub_self, abs_zero, mul_zero, zero_div, max_zero_eq_zero_of_nonpos (le_refl (0 : ℝ)), add_zero]
  qdist_eq_zero_iff := by
    intro ⟨i, hi⟩ ⟨j, hj⟩ h
    simp only at h
    have h_sum_pos : i + j > 0 := by linarith
    have h_term1_nn : i * |i - j| / (i + j) ≥ 0 := by
      apply div_nonneg
      · exact mul_nonneg (le_of_lt hi) (abs_nonneg _)
      · linarith
    have h_term2_nn : p.η * max 0 (j - i) ≥ 0 := by
      apply mul_nonneg (le_of_lt p.hη)
      exact le_max_left 0 _
    have h1 : i * |i - j| / (i + j) = 0 := by linarith
    have h2 : i * |i - j| = 0 := by
      rw [div_eq_zero_iff] at h1
      rcases h1 with h1 | h1
      · exact h1
      · linarith
    have h3 : |i - j| = 0 := by
      rcases mul_eq_zero.mp h2 with h4 | h4
      · linarith
      · exact h4
    have h_eq : i = j := by linarith [abs_eq_zero.mp h3]
    exact Subtype.ext h_eq
  K := 2
  K_ge_one := by norm_num
  qdist_triangle := by
    -- Lift from the fully proved qdist_quasi_triangle in QuasiMetricVerification.lean.
    intro ⟨i, hi⟩ ⟨j, hj⟩ ⟨k, hk⟩; simp only
    exact qdist_quasi_triangle p.η p.hη i j k hi hj hk

  -- === AxiomGroupI fields ===
  -- Note: ForwardComplete (Axiom I.3) has been removed from AxiomGroupI because
  -- it is not satisfiable for PosReal (counterexample: x_n = 1/(n+1) is forward
  -- Cauchy but has no limit in PosReal) and no Level B theorem depends on it.
  metric_norm_compat := by
    intro ⟨i, hi⟩ ⟨j, hj⟩ h
    simp only at h ⊢
    have h_sum_pos : i + j > 0 := by linarith
    have h_term1_nn : i * |i - j| / (i + j) ≥ 0 := by
      apply div_nonneg
      · exact mul_nonneg (le_of_lt hi) (abs_nonneg _)
      · linarith
    have h_term2_nn : p.η * max 0 (j - i) ≥ 0 := by
      apply mul_nonneg (le_of_lt p.hη)
      exact le_max_left 0 _
    have h1 : i * |i - j| / (i + j) = 0 := by linarith
    have h2 : i * |i - j| = 0 := by
      rw [div_eq_zero_iff] at h1
      rcases h1 with h1 | h1
      · exact h1
      · linarith
    have h3 : |i - j| = 0 := by
      rcases mul_eq_zero.mp h2 with h4 | h4
      · linarith
      · exact h4
    linarith [abs_eq_zero.mp h3]

  -- === AxiomGroupII fields ===
  T := fun ⟨i, hi⟩ ⟨j, hj⟩ =>
    ⟨i ^ p.α * j, mul_pos (Real.rpow_pos_of_pos hi _) hj⟩
  selfApp := fun ⟨i, hi⟩ => ⟨i ^ (1 + p.α), Real.rpow_pos_of_pos hi _⟩
  opNorm := fun ⟨i, _⟩ => i ^ p.α
  spectralRadius := fun ⟨i, _⟩ => i ^ p.α
  opNorm_nonneg := by
    intro ⟨i, hi⟩
    exact le_of_lt (Real.rpow_pos_of_pos hi _)
  spectralRadius_nonneg := by
    intro ⟨i, hi⟩
    exact le_of_lt (Real.rpow_pos_of_pos hi _)
  spectralRadius_le_opNorm := by intro _; exact le_rfl
  opNorm_strictMono := by
    intro ⟨i₁, hi₁⟩ ⟨i₂, hi₂⟩ h
    simp only at h ⊢
    exact Real.rpow_lt_rpow (le_of_lt hi₂) h p.hα
  selfApp_eq := by
    -- Axiom II.2: i^(1+alpha) = i^alpha * i, the self-action applied to i itself.
    intro ⟨i, hi⟩
    apply Subtype.ext
    show i ^ (1 + p.α) = i ^ p.α * i
    rw [Real.rpow_add hi, Real.rpow_one, mul_comm]
  spectral_attainment := by
    -- Need: norm(selfApp ⟨i,hi⟩) = spectralRadius(⟨i,hi⟩) * norm(⟨i,hi⟩)
    -- i.e., i^(1+alpha) = i^alpha * i
    intro ⟨i, hi⟩
    simp only
    rw [Real.rpow_add (by linarith : (0 : ℝ) < i), Real.rpow_one, mul_comm]

  -- === AxiomGroupIII fields ===
  critThreshold := 1
  critThreshold_pos := one_pos
  supercritical := by
    -- Need: i > 1 => i^alpha > 1
    intro ⟨i, hi⟩ h
    simp only at h ⊢
    exact Real.one_lt_rpow h p.hα
  subcritical := by
    -- Need: 0 < i < 1 => i^alpha < 1
    intro ⟨i, hi⟩ h
    simp only at h ⊢
    exact Real.rpow_lt_one (le_of_lt hi) h p.hα
  growthRate_strictMono := by
    -- Need: i1 > i2 => log(i1^alpha) > log(i2^alpha)
    intro ⟨i₁, hi₁⟩ ⟨i₂, hi₂⟩ h
    simp only at h ⊢
    apply Real.log_lt_log (Real.rpow_pos_of_pos hi₂ _)
    exact Real.rpow_lt_rpow (le_of_lt hi₂) h p.hα
  -- === AxiomGroupIV fields ===
  comp := fun ⟨i, _⟩ ⟨j, _⟩ => i ^ ((1 + p.β) / 2) * j ^ ((1 - p.β) / 2)
  phi := fun r => if r ≥ 0 then r ^ p.β else -((-r) ^ p.β)
  compatFn := fun c _a _b => c ^ (1 + p.α)
  comp_nonneg := by
    intro ⟨i, hi⟩ ⟨j, hj⟩
    simp only
    exact le_of_lt (mul_pos (Real.rpow_pos_of_pos hi _) (Real.rpow_pos_of_pos hj _))
  comp_pos_diag := by
    -- Need: norm(i) > 0 => comp(i,i) > 0
    intro ⟨i, hi⟩ _
    simp only
    exact mul_pos (Real.rpow_pos_of_pos hi _) (Real.rpow_pos_of_pos hi _)
  comp_asymmetry := by
    -- Need: norm(j) > 0 => comp(i,j) = comp(j,i) * phi(norm(i)/norm(j))
    -- phi(r) = if r >= 0 then r^b else ... ; since norm(i)/norm(j) > 0, the if resolves to r^b.
    intro ⟨i, hi⟩ ⟨j, hj⟩ _
    simp only at *
    -- The phi application: phi(i/j) where i/j > 0
    have h_ratio_nonneg : i / j ≥ 0 := le_of_lt (div_pos hi hj)
    rw [if_pos h_ratio_nonneg]
    -- Now goal: i^((1+b)/2)*j^((1-b)/2) = j^((1+b)/2)*i^((1-b)/2) * (i/j)^b
    rw [Real.div_rpow (le_of_lt hi) (le_of_lt hj)]
    rw [div_eq_mul_inv (i ^ p.β) (j ^ p.β)]
    rw [show (j ^ p.β)⁻¹ = j ^ (-p.β) from by
      rw [Real.rpow_neg (le_of_lt hj)]]
    have hi' : (0 : ℝ) < i := hi
    have hj' : (0 : ℝ) < j := hj
    rw [show j ^ ((1 + p.β) / 2) * i ^ ((1 - p.β) / 2) * (i ^ p.β * j ^ (-p.β))
         = (i ^ ((1 - p.β) / 2) * i ^ p.β) * (j ^ ((1 + p.β) / 2) * j ^ (-p.β)) from by ring]
    rw [← Real.rpow_add hi', ← Real.rpow_add hj']
    congr 1 <;> ring_nf
  phi_strictMono := by
    -- phi(r) = if r >= 0 then r^beta else -((-r)^beta)
    -- This is strictly monotone on all of R.
    intro a b hab
    show (if a ≥ 0 then a ^ p.β else -((-a) ^ p.β)) < (if b ≥ 0 then b ^ p.β else -((-b) ^ p.β))
    by_cases ha : a ≥ 0
    · -- a >= 0, so b > a >= 0
      have hb : b ≥ 0 := le_of_lt (lt_of_le_of_lt ha hab)
      rw [if_pos ha, if_pos hb]
      exact Real.rpow_lt_rpow ha hab p.hβ_pos
    · push_neg at ha -- ha : a < 0
      by_cases hb : b ≥ 0
      · -- a < 0 <= b
        rw [if_neg (not_le.mpr ha), if_pos hb]
        -- Need: -((-a)^beta) < b^beta
        have h1 : ((-a) ^ p.β) > 0 := Real.rpow_pos_of_pos (neg_pos.mpr ha) _
        have h2 : b ^ p.β ≥ 0 := Real.rpow_nonneg hb _
        linarith
      · push_neg at hb -- hb : b < 0
        rw [if_neg (not_le.mpr ha), if_neg (not_le.mpr hb)]
        -- Need: -((-a)^beta) < -((-b)^beta)
        -- i.e., (-b)^beta < (-a)^beta
        -- Since a < b < 0, -a > -b > 0, so (-a)^beta > (-b)^beta by rpow_lt_rpow
        apply neg_lt_neg
        exact Real.rpow_lt_rpow (le_of_lt (neg_pos.mpr hb)) (neg_lt_neg_iff.mpr hab) p.hβ_pos
  phi_one := by
    -- phi(1) = if 1 >= 0 then 1^beta else ... = 1^beta = 1
    show (if (1 : ℝ) ≥ 0 then (1 : ℝ) ^ p.β else -((-1) ^ p.β)) = 1
    rw [if_pos (le_of_lt one_pos)]
    exact Real.one_rpow p.β
  phi_tendsto_zero := by
    -- Need: Tendsto phi (nhdsWithin 0 (Set.Ioi 0)) (nhds 0)
    -- For r in Ioi 0, phi(r) = r^beta (since r > 0 >= 0).
    -- The function (· ^ beta) : R -> R is continuous with 0^beta = 0 for beta > 0.
    have hβ_pos := p.hβ_pos
    have hβ_ne : p.β ≠ 0 := ne_of_gt hβ_pos
    -- ContinuousAt of (· ^ beta) at 0
    have hcont : ContinuousAt (fun x : ℝ => x ^ p.β) 0 :=
      (Real.continuous_rpow_const (le_of_lt hβ_pos)).continuousAt
    -- Value at 0: 0^beta = 0
    have h0 : (0 : ℝ) ^ p.β = 0 := Real.zero_rpow hβ_ne
    -- So Tendsto (· ^ beta) (nhds 0) (nhds 0)
    rw [ContinuousAt, h0] at hcont
    -- Restrict to nhdsWithin
    have h_rpow_tendsto : Filter.Tendsto (fun x : ℝ => x ^ p.β) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
      hcont.mono_left nhdsWithin_le_nhds
    -- phi agrees with (· ^ beta) on Ioi 0
    apply h_rpow_tendsto.congr'
    apply eventually_nhdsWithin_of_forall
    intro r (hr : r > 0)
    -- Goal: (· ^ p.β) r = phi r, i.e., r ^ p.β = if r ≥ 0 then r ^ p.β else ...
    simp only
    rw [if_pos (le_of_lt hr)]
  comp_compat := by
    -- comp(selfApp i, selfApp j) = compatFn(comp(i,j), norm(i), norm(j))
    -- LHS = (i^(1+a))^((1+b)/2) * (j^(1+a))^((1-b)/2)
    -- RHS = (i^((1+b)/2) * j^((1-b)/2))^(1+a)
    intro ⟨i, hi⟩ ⟨j, hj⟩
    simp only
    rw [← Real.rpow_mul (le_of_lt hi), ← Real.rpow_mul (le_of_lt hj)]
    rw [Real.mul_rpow (le_of_lt (Real.rpow_pos_of_pos hi _))
        (le_of_lt (Real.rpow_pos_of_pos hj _))]
    congr 1 <;> {rw [← Real.rpow_mul (by positivity)]; congr 1; ring}

/-- **The scalar model is in the unbounded regime, Axiom III.3a.** The growth
    rate `λ(i) = α ln i` exceeds every bound. A separate theorem rather than a
    field of `scalarSAC`, because Axiom III.3a is not part of the axiom class. -/
theorem scalar_unboundedRegime (p : ScalarParams) :
    @UnboundedRegime PosReal (scalarSAC p) := by
  -- The constructor is applied with its instance argument explicit: `scalarSAC`
  -- is a definition, not a registered instance, so it cannot be synthesized.
  refine @UnboundedRegime.mk PosReal (scalarSAC p)
    (fun M => ⟨⟨Real.exp (M / p.α + 1), Real.exp_pos _⟩, ?_⟩)
  show Real.log (Real.exp (M / p.α + 1) ^ p.α) > M
  rw [Real.log_rpow (Real.exp_pos _), Real.log_exp]
  have hα_ne : p.α ≠ 0 := ne_of_gt p.hα
  -- p.α * (M / p.α + 1) = M + p.α > M
  rw [mul_add, mul_div_cancel₀ M hα_ne, mul_one]
  linarith [p.hα]

/-- **The scalar model with an exogenous drive.** A non-negative input adds to
the self-action output, so Axiom II.5 holds with equality, and a zero input
leaves self-application unchanged. A negative argument is read as no input,
which keeps every state positive; Axiom II.5 says nothing about it. -/
@[reducible]
noncomputable def scalarDriven (p : ScalarParams) : DrivenCone PosReal :=
  { scalarSAC p with
    drive := fun eps x => ⟨x.1 ^ (1 + p.α) + max eps 0,
      add_pos_of_pos_of_nonneg (Real.rpow_pos_of_pos x.2 _) (le_max_right _ _)⟩
    norm_drive := by
      intro eps x heps
      show x.1 ^ (1 + p.α) + max eps 0 = x.1 ^ (1 + p.α) + eps
      rw [max_eq_left heps]
    drive_zero := by
      intro x
      apply Subtype.ext
      show x.1 ^ (1 + p.α) + max 0 0 = x.1 ^ (1 + p.α)
      simp }

end IST.ConcreteModels
