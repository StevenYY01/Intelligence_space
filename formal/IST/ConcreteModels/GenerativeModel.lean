/-
  IST/ConcreteModels/GenerativeModel.lean
  A dimension-generating model with no declared axiom (Section 9.3).

  States are isotropic: a common value v > 0 on d >= 1 active dimensions, with
  norm v * sqrt(d). The self-action T_f(g) has norm ||f|| * ||g|| and the
  dimensions of g after one step of Equation (54), d -> d + d(d-1)/2, so that
  self-application squares the norm and adds the cross-term dimensions. The
  comparability of f to g is 1 / ||g||: a state is less comparable to a larger
  one, and the comparability of an orbit to a fixed observer stays bounded.

  The model exists to make two hypothesis sets satisfiable by a model that
  declares nothing. First, it carries every field of SelfActingCone together
  with HasDimensionGeneration, so the hypotheses of Theorem 4 are jointly
  satisfiable. Second, its comparability meets the bounded-reverse hypothesis
  of Theorem 3 and Proposition 6.1, which the scalar and isotropic models do
  not: in both, the comparability of a supercritical orbit to a fixed observer
  grows without bound (see `IST.NonVacuity`).

  Level: C (concrete model computation). Axiom usage: none.
-/
import IST.ConcreteModels.MultiDimModel
import IST.DrivenCone

set_option relaxedAutoImplicit false

namespace IST.ConcreteModels

/-- A state of the generative model: the common value `val > 0` of its `dim ≥ 1`
active dimensions. -/
structure GenState where
  /-- The common value of every active component. -/
  val : ℝ
  /-- The number of active dimensions. -/
  dim : ℕ
  val_pos : val > 0
  dim_pos : dim ≥ 1

/-- The norm of a generative state, `val * sqrt dim`. -/
noncomputable def genNorm (f : GenState) : ℝ :=
  f.val * Real.sqrt (f.dim : ℝ)

private lemma gen_dim_cast_pos (f : GenState) : (0 : ℝ) < (f.dim : ℝ) :=
  Nat.cast_pos.mpr (by have := f.dim_pos; omega)

private lemma genNorm_pos (f : GenState) : 0 < genNorm f :=
  mul_pos f.val_pos (Real.sqrt_pos.mpr (gen_dim_cast_pos f))

private theorem gen_ext {f g : GenState} (hv : f.val = g.val) (hd : f.dim = g.dim) :
    f = g := by
  cases f; cases g; simp at hv hd; subst hv; subst hd; rfl

private lemma dimStep_cast_pos (f : GenState) :
    (0 : ℝ) < ((dimRecurrence f.dim 1 : ℕ) : ℝ) :=
  Nat.cast_pos.mpr (by have := dimRecurrence_one_ge f.dim; have := f.dim_pos; omega)

/-- The self-action operator. `T_f(g)` carries the dimensions of `g` after one
step of Equation (54), and its norm is `||f|| * ||g||` (`genNorm_genT`). -/
noncomputable def genT (f g : GenState) : GenState where
  val := genNorm f * genNorm g / Real.sqrt ((dimRecurrence g.dim 1 : ℕ) : ℝ)
  dim := dimRecurrence g.dim 1
  val_pos := div_pos (mul_pos (genNorm_pos f) (genNorm_pos g))
    (Real.sqrt_pos.mpr (dimStep_cast_pos g))
  dim_pos := le_trans g.dim_pos (dimRecurrence_one_ge g.dim)

/-- The norm of `T_f(g)` is the product of the norms. -/
theorem genNorm_genT (f g : GenState) : genNorm (genT f g) = genNorm f * genNorm g := by
  have hs : Real.sqrt ((dimRecurrence g.dim 1 : ℕ) : ℝ) ≠ 0 :=
    ne_of_gt (Real.sqrt_pos.mpr (dimStep_cast_pos g))
  show genNorm f * genNorm g / Real.sqrt ((dimRecurrence g.dim 1 : ℕ) : ℝ) *
      Real.sqrt ((dimRecurrence g.dim 1 : ℕ) : ℝ) = genNorm f * genNorm g
  exact div_mul_cancel₀ _ hs

/-- Scalar multiplication: positive scalars rescale the common value. -/
noncomputable def genSmul (s : ℝ) (f : GenState) : GenState :=
  if hs : s > 0 then
    { val := s * f.val, dim := f.dim, val_pos := mul_pos hs f.val_pos, dim_pos := f.dim_pos }
  else f

/-- The quasi-distance: the value terms carry the asymmetry, the dimension term
separates states of equal value. -/
noncomputable def genQDist (f g : GenState) : ℝ :=
  |f.val - g.val| + max 0 (g.val - f.val) + |(f.dim : ℝ) - (g.dim : ℝ)|

/-- The comparability of `f` to `g`, `1 / ||g||`. The first argument does not
enter, which is what keeps the comparability of an orbit to a fixed observer
bounded. -/
-- Carried in the signature, not used: the first state does not enter this
-- comparability. Exempted one declaration at a time so that a future unused
-- hypothesis is still reported.
@[nolint unusedArguments]
noncomputable def genComp (_f g : GenState) : ℝ := 1 / genNorm g

private lemma genQDist_eq_zero {f g : GenState} (h : genQDist f g = 0) : f = g := by
  unfold genQDist at h
  have h1 : |f.val - g.val| ≥ 0 := abs_nonneg _
  have h2 : max 0 (g.val - f.val) ≥ 0 := le_max_left 0 _
  have h3 : |(f.dim : ℝ) - (g.dim : ℝ)| ≥ 0 := abs_nonneg _
  have hv_abs : |f.val - g.val| = 0 := by linarith
  have hd_abs : |(f.dim : ℝ) - (g.dim : ℝ)| = 0 := by linarith
  have hv : f.val = g.val := by linarith [abs_eq_zero.mp hv_abs]
  have hd_real : (f.dim : ℝ) = (g.dim : ℝ) := by linarith [abs_eq_zero.mp hd_abs]
  exact gen_ext hv (Nat.cast_injective hd_real)

/-- The generative model satisfies Axiom Groups I to IV. Every field is proved;
the model declares no axiom. -/
noncomputable instance genSAC : SelfActingCone GenState where
  -- === PointedCone fields ===
  norm := genNorm
  smul := genSmul
  norm_nonneg := fun f => le_of_lt (genNorm_pos f)
  norm_smul := by
    intro s f hs
    simp only [genSmul, dif_pos hs, genNorm]
    ring
  -- === QuasiMetricSpace fields ===
  qdist := genQDist
  qdist_nonneg := by
    intro f g
    unfold genQDist
    have h1 : |f.val - g.val| ≥ 0 := abs_nonneg _
    have h2 : max 0 (g.val - f.val) ≥ 0 := le_max_left 0 _
    have h3 : |(f.dim : ℝ) - (g.dim : ℝ)| ≥ 0 := abs_nonneg _
    linarith
  qdist_self := by
    intro f
    unfold genQDist
    simp [sub_self, abs_zero, max_self]
  qdist_eq_zero_iff := fun _ _ h => genQDist_eq_zero h
  K := 2
  K_ge_one := by norm_num
  qdist_triangle := by
    intro f g h
    unfold genQDist
    have tri_v : |f.val - h.val| ≤ |f.val - g.val| + |g.val - h.val| :=
      abs_sub_le f.val g.val h.val
    have tri_max : max 0 (h.val - f.val) ≤ max 0 (g.val - f.val) + max 0 (h.val - g.val) := by
      rcases le_or_gt f.val g.val with hfg | hfg
      · rcases le_or_gt g.val h.val with hgh | hgh
        · simp only [max_eq_right (by linarith : 0 ≤ h.val - f.val),
                      max_eq_right (by linarith : 0 ≤ g.val - f.val),
                      max_eq_right (by linarith : 0 ≤ h.val - g.val)]
          linarith
        · calc max 0 (h.val - f.val) ≤ max 0 (g.val - f.val) :=
                max_le_max_left 0 (by linarith)
            _ ≤ max 0 (g.val - f.val) + max 0 (h.val - g.val) :=
                le_add_of_nonneg_right (le_max_left 0 _)
      · rcases le_or_gt g.val h.val with hgh | hgh
        · calc max 0 (h.val - f.val) ≤ max 0 (h.val - g.val) :=
                max_le_max_left 0 (by linarith)
            _ ≤ max 0 (g.val - f.val) + max 0 (h.val - g.val) :=
                le_add_of_nonneg_left (le_max_left 0 _)
        · simp only [max_eq_left (by linarith : h.val - f.val ≤ 0)]
          exact add_nonneg (le_max_left 0 _) (le_max_left 0 _)
    have tri_d : |(f.dim : ℝ) - (h.dim : ℝ)| ≤
        |(f.dim : ℝ) - (g.dim : ℝ)| + |(g.dim : ℝ) - (h.dim : ℝ)| :=
      abs_sub_le (f.dim : ℝ) (g.dim : ℝ) (h.dim : ℝ)
    have hfg_nn : |f.val - g.val| + max 0 (g.val - f.val) + |(f.dim : ℝ) - (g.dim : ℝ)| ≥ 0 :=
      add_nonneg (add_nonneg (abs_nonneg _) (le_max_left 0 _)) (abs_nonneg _)
    have hgh_nn : |g.val - h.val| + max 0 (h.val - g.val) + |(g.dim : ℝ) - (h.dim : ℝ)| ≥ 0 :=
      add_nonneg (add_nonneg (abs_nonneg _) (le_max_left 0 _)) (abs_nonneg _)
    nlinarith
  -- === AxiomGroupI field ===
  metric_norm_compat := by
    intro f g h
    have hfg : f = g := genQDist_eq_zero h
    rw [hfg]
  -- === AxiomGroupII fields ===
  T := genT
  opNorm := genNorm
  spectralRadius := genNorm
  opNorm_nonneg := fun f => le_of_lt (genNorm_pos f)
  spectralRadius_nonneg := fun f => le_of_lt (genNorm_pos f)
  spectralRadius_le_opNorm := fun _ => le_refl _
  opNorm_strictMono := fun _ _ h => h
  spectral_attainment := by
    intro f
    show genNorm (genT f f) = genNorm f * genNorm f
    exact genNorm_genT f f
  -- === AxiomGroupIII fields ===
  critThreshold := 1
  critThreshold_pos := one_pos
  supercritical := fun _ h => h
  subcritical := fun _ h => h
  growthRate_strictMono := by
    intro f g h
    exact Real.log_lt_log (genNorm_pos g) h
  -- === AxiomGroupIV fields ===
  comp := genComp
  phi := fun r => r
  compatFn := fun _ _ b => 1 / (b * b)
  comp_nonneg := fun _ g => le_of_lt (one_div_pos.mpr (genNorm_pos g))
  comp_pos_diag := fun f _ => one_div_pos.mpr (genNorm_pos f)
  comp_asymmetry := by
    intro f g hg
    show genComp f g = genComp g f * (genNorm f / genNorm g)
    unfold genComp
    have hf : genNorm f ≠ 0 := ne_of_gt (genNorm_pos f)
    have hg' : genNorm g ≠ 0 := ne_of_gt hg
    field_simp
  phi_strictMono := strictMono_id
  phi_one := rfl
  phi_tendsto_zero := tendsto_nhdsWithin_of_tendsto_nhds (continuous_id.tendsto 0)
  comp_compat := by
    intro f g
    show genComp (genT f f) (genT g g) = 1 / (genNorm g * genNorm g)
    unfold genComp
    rw [genNorm_genT]

/-- **The generative model is in the unbounded regime, Axiom III.3a.** Its
    growth rate is the logarithm of the norm, which exceeds every bound. A
    separate instance, because Axiom III.3a is not part of the axiom class. -/
instance genUnboundedRegime : UnboundedRegime GenState where
  growthRate_unbounded := by
    intro M
    refine ⟨{ val := Real.exp M + 1, dim := 1,
              val_pos := by linarith [Real.exp_pos M], dim_pos := le_refl 1 }, ?_⟩
    show Real.log (genNorm ⟨Real.exp M + 1, 1, _, _⟩) > M
    unfold genNorm
    simp only [Nat.cast_one, Real.sqrt_one, mul_one]
    calc Real.log (Real.exp M + 1) > Real.log (Real.exp M) := by
          apply Real.log_lt_log (Real.exp_pos M)
          linarith
      _ = M := Real.log_exp M

/-- Along any orbit that starts with two active dimensions, the count after `n`
steps is at least `n + 2`. -/
private lemma gen_orbit_dim (f : GenState) (hf : f.dim ≥ 2) :
    ∀ n : ℕ, (orbit f n).dim ≥ n + 2 := by
  intro n
  induction n with
  | zero => simpa [orbit] using hf
  | succ k ih =>
      have hstep : orbit f (k + 1) = genT (orbit f k) (orbit f k) := by
        show selfIterate AxiomGroupII.selfApp (k + 1) f = _
        rw [selfIterate_succ]
        rfl
      rw [hstep]
      have hgt := dimRecurrence_one_gt (orbit f k).dim (by omega)
      show dimRecurrence (orbit f k).dim 1 ≥ k + 1 + 2
      omega

/-- The generative model satisfies dimension generation, Equations (22) and
(23). Every field is proved; the model declares no axiom. -/
noncomputable instance genDimGen : HasDimensionGeneration GenState where
  activeDimCount := fun f => f.dim
  dim_nondecreasing := fun f => dimRecurrence_one_ge f.dim
  dim_strict_increase := fun f hf => dimRecurrence_one_gt f.dim hf
  dim_growth_unbounded := by
    intro M f hf
    exact ⟨M, by have := gen_orbit_dim f hf M; omega⟩

/-- The driven step of the generative model: the self-application output with
its value raised so that its norm grows by the input. The result is a positive
multiple of the self-application output, as the geometric reading of Axiom II.5
requires. A negative argument is read as no input. -/
noncomputable def genDrive (eps : ℝ) (f : GenState) : GenState where
  val := (genNorm f * genNorm f + max eps 0) / Real.sqrt ((dimRecurrence f.dim 1 : ℕ) : ℝ)
  dim := dimRecurrence f.dim 1
  val_pos := div_pos
    (add_pos_of_pos_of_nonneg (mul_pos (genNorm_pos f) (genNorm_pos f)) (le_max_right _ _))
    (Real.sqrt_pos.mpr (dimStep_cast_pos f))
  dim_pos := le_trans f.dim_pos (dimRecurrence_one_ge f.dim)

/-- **The generative model with an exogenous drive.** Axiom II.5 holds with
equality for every non-negative input, and a zero input is self-application. -/
noncomputable instance genDriven : DrivenCone GenState :=
  { genSAC with
    drive := genDrive
    norm_drive := by
      intro eps f heps
      have hs : Real.sqrt ((dimRecurrence f.dim 1 : ℕ) : ℝ) ≠ 0 :=
        ne_of_gt (Real.sqrt_pos.mpr (dimStep_cast_pos f))
      show (genNorm f * genNorm f + max eps 0) /
          Real.sqrt ((dimRecurrence f.dim 1 : ℕ) : ℝ) *
          Real.sqrt ((dimRecurrence f.dim 1 : ℕ) : ℝ) = genNorm (genT f f) + eps
      rw [div_mul_cancel₀ _ hs, genNorm_genT, max_eq_left heps]
    drive_zero := by
      intro f
      apply gen_ext
      · show (genNorm f * genNorm f + max 0 0) / Real.sqrt ((dimRecurrence f.dim 1 : ℕ) : ℝ) =
          genNorm f * genNorm f / Real.sqrt ((dimRecurrence f.dim 1 : ℕ) : ℝ)
        simp
      · rfl }

end IST.ConcreteModels
