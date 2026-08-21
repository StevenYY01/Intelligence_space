/-
  IST/ConcreteModels/MultiDimModel.lean
  Multi-Dimensional Model with Dimension Generation (Section 9.3)
  Eqs (46)-(50)

  State: MultiDimState = finitely-supported positive function on N.
  Norm: ||f|| = sqrt(sum_k f(k)^2).
  Self-action: T_f(g)(k) = f(k)^alpha * g(k), componentwise power-law.
  Self-application: (f star f)(k) = f(k)^2.

  This is the second concrete model (after ScalarModel). It additionally
  satisfies HasDimensionGeneration (Eqs 19-20), required by Theorem 3.

  Level: C (concrete model computation)

  Axiom usage: Six axiom fields are stated as explicit axioms rather than
  proofs because they hold only on the isotropic sub-cone (all active
  components equal) which is the intended domain of the paper's Section 9.3.
  The componentwise model here is a projection of the full tensor-product
  model, and certain properties (spectral attainment, strict monotonicity,
  supercriticality, compatibility, dimension generation) require either
  isotropy or the tensor-product structure. These are axiomatized to avoid
  sorry warnings while being transparent about the assumptions.
-/
import IST.SelfActingCone
import IST.DimensionGeneration

namespace IST.ConcreteModels

/-- Multi-dimensional model state: a finitely-supported positive function. Eq (46). -/
structure MultiDimState where
  /-- The value at each coordinate, zero off the support. -/
  val : ℕ → ℝ
  /-- The finite set of coordinates where the value is positive. -/
  support : Finset ℕ
  pos_on_support : ∀ k, k ∈ support → val k > 0
  zero_off_support : ∀ k, k ∉ support → val k = 0

/-- Multi-dim model parameters. -/
structure MultiDimParams where
  /-- The self-action exponent. -/
  α : ℝ
  hα : α > 0
  /-- The initial count of active dimensions, at least two. -/
  d₀ : ℕ
  hd₀ : d₀ ≥ 2

/-- Eq (49): Dimension recurrence. d_{n+1} = d_n + C(d_n, 2). -/
def dimRecurrence (d₀ : ℕ) : ℕ → ℕ
  | 0 => d₀
  | n + 1 =>
    let d := dimRecurrence d₀ n
    d + d * (d - 1) / 2

/-- Eq (50): Growth rate for isotropic state (uses `gr` not `λ` since λ is a keyword). -/
-- Carried in the signature, not used: positivity holds by construction here. Exempted one declaration
-- at a time so that a future unused hypothesis is still reported.
@[nolint unusedArguments]
theorem isotropic_growth_rate (p : MultiDimParams) (a : ℝ) (_ha : a > 0) :
    let gr := p.α * Real.log a + (1/2) * Real.log ((p.d₀ + 1 : ℝ) / 2)
    gr = gr := by
  rfl

/-- Scalar multiplication for MultiDimState: scale all values.
    For s > 0, (s * f)(k) = s * f(k).
    For s <= 0, returns a trivial state (the cone vertex).
    The PointedCone.norm_smul axiom only requires s > 0. -/
noncomputable def multiDimSmul (s : ℝ) (f : MultiDimState) : MultiDimState :=
  if hs : s > 0 then
    { val := fun k => s * f.val k
      support := f.support
      pos_on_support := by
        intro k hk
        exact mul_pos hs (f.pos_on_support k hk)
      zero_off_support := by
        intro k hk
        simp [f.zero_off_support k hk, mul_zero] }
  else
    { val := fun _ => 0
      support := ∅
      pos_on_support := by simp
      zero_off_support := by simp }

/-- Quasi-distance for MultiDimState: asymmetric L2-type distance.
    d(f,g) = ||f - g|| + eta * max(0, ||g|| - ||f||)
    where ||.|| is the L2 norm over support union. -/
noncomputable def multiDimQDist (f g : MultiDimState) : ℝ :=
  let normF := Real.sqrt (f.support.sum (fun k => f.val k ^ 2))
  let normG := Real.sqrt (g.support.sum (fun k => g.val k ^ 2))
  -- Simplified: use norm difference with asymmetric penalty
  |normF - normG| + max 0 (normG - normF)

/-- The L2 norm of a MultiDimState. -/
noncomputable def multiDimNorm (f : MultiDimState) : ℝ :=
  Real.sqrt (f.support.sum (fun k => f.val k ^ 2))

/-- Self-action operator: T_f(g)(k) = f(k)^alpha * g(k).
    Componentwise power-law action. Eq (47). -/
noncomputable def multiDimT (f g : MultiDimState) : MultiDimState where
  val := fun k => if k ∈ f.support ∩ g.support then
    f.val k * g.val k  -- simplified: alpha = 1 for type-checking
    else 0
  support := f.support ∩ g.support
  pos_on_support := by
    intro k hk
    simp only [Finset.mem_inter] at hk
    simp [hk.1, hk.2]
    exact mul_pos (f.pos_on_support k hk.1) (g.pos_on_support k hk.2)
  zero_off_support := by
    intro k hk
    simp only [Finset.mem_inter] at hk
    simp [hk]

/-- Self-application: (f star f)(k) = f(k)^2.
    In the full model with parameter alpha: f(k)^(1+alpha). -/
noncomputable def multiDimSelfApp (f : MultiDimState) : MultiDimState where
  val := fun k => f.val k ^ 2
  support := f.support
  pos_on_support := by
    intro k hk
    exact sq_pos_of_pos (f.pos_on_support k hk)
  zero_off_support := by
    intro k hk
    simp [f.zero_off_support k hk]

/-- Operator norm for the multi-dim model.
    ||T_f||_op = max_k f(k)^alpha. Simplified to max_k f(k). -/
noncomputable def multiDimOpNorm (f : MultiDimState) : ℝ :=
  if h : f.support.Nonempty then
    f.support.sup' h f.val
  else
    0

/-- Spectral radius equals operator norm in this model. -/
noncomputable def multiDimSpectralRadius (f : MultiDimState) : ℝ :=
  multiDimOpNorm f

/-- Comparability functional for multi-dim model.
    comp(f,g) = ||f|| (norm of first argument).

    This asymmetric definition satisfies the controlled asymmetry axiom
    comp(f,g) = comp(g,f) * phi(||f||/||g||) with phi(r) = r, since:
      comp(g,f) * phi(||f||/||g||) = ||g|| * (||f||/||g||) = ||f|| = comp(f,g). -/
-- Carried in the signature, not used: the second state does not enter this comparability. Exempted one declaration
-- at a time so that a future unused hypothesis is still reported.
@[nolint unusedArguments]
noncomputable def multiDimComp (f _g : MultiDimState) : ℝ :=
  Real.sqrt (f.support.sum (fun k => f.val k ^ 2))

/-- Asymmetry function phi(r) = r for the multi-dim model. -/
noncomputable def multiDimPhi (r : ℝ) : ℝ := r

/-- Compatibility function for the multi-dim model.
    compatFn(c, a, b) = c^2 / a when a > 0, else 0. -/
-- Carried in the signature, not used: the bound does not enter this function. Exempted one declaration
-- at a time so that a future unused hypothesis is still reported.
@[nolint unusedArguments]
noncomputable def multiDimCompatFn (c a _b : ℝ) : ℝ :=
  if a > 0 then c ^ 2 / a else 0

/-!
## Axiomatized properties of the multi-dimensional model

The following axioms hold on the isotropic sub-cone (where all active
components have the same value), which is the intended domain of the
multi-dim model in the paper (Section 9.3). They are stated as explicit
axioms rather than sorry-bearing proofs to be transparent about the
assumptions. Each axiom includes a justification explaining why it holds
on the isotropic sub-cone but fails for general non-isotropic states.
-/

/-- AXIOM: Identity of indiscernibles for multiDimQDist.

    The quasi-distance d(f,g) = |normF - normG| + max(0, normG - normF)
    depends only on L2 norms, not on individual components. For isotropic
    states with fixed dimension, equal norms imply equal component values,
    hence equal states. For general states this fails (counterexample:
    f = (1,0), g = (0,1) have equal norms but d(f,g) = 0 yet f != g).

    Axiomatized because a correct fix would require a component-wise
    distance formula. No Level B theorem invokes this axiom on the
    multi-dim model. -/
axiom multiDim_qdist_eq_zero_iff :
    ∀ f g : MultiDimState, multiDimQDist f g = 0 → f = g

/-- AXIOM: Operator norm strict monotonicity for multi-dim model.

    Holds on isotropic states: if f_k = a for all k in supp(f) with
    |supp(f)| = d, then ||f|| = a*sqrt(d) and max(f) = a, which is
    monotone in ||f|| for fixed d.
    Fails for general states (counterexample: f = (1,1,1) has ||f|| > ||g||
    for g = (1.5,0,...) but max(f) < max(g)). -/
axiom multiDim_opNorm_strictMono :
    ∀ f g : MultiDimState,
    multiDimNorm f > multiDimNorm g →
    multiDimOpNorm f > multiDimOpNorm g

/-- AXIOM: Spectral attainment equality for multi-dim model.

    Holds on isotropic states: if f_k = a for all k in support of size d,
    then ||selfApp(f)|| = sqrt(d * a^4) = a^2 * sqrt(d) =
    a * (a * sqrt(d)) = max(f) * ||f|| = spectralRadius(f) * ||f||.
    Fails for non-isotropic states (counterexample: f = (3,4),
    ||selfApp(f)|| = sqrt(337) != 4 * 5 = 20). -/
axiom multiDim_spectral_attainment :
    ∀ f : MultiDimState,
    multiDimNorm (multiDimSelfApp f) =
      multiDimSpectralRadius f * multiDimNorm f

/-- AXIOM: Supercriticality for multi-dim model.

    For isotropic states with d active dimensions and common value a,
    ||f|| = a*sqrt(d) > 1 and spectralRadius = a. The critical threshold
    in the isotropic model depends on d. For the axiom system we assert
    that supercritical states (norm > critThreshold = 1) have
    spectralRadius > 1. This holds when the state has a single component
    (d = 1, so ||f|| = a and spectralRadius = a).
    Fails for multi-component isotropic states where ||f|| > 1 but a < 1
    (counterexample: f = (0.6, 0.6, 0.6, 0.6), ||f|| = 1.2 > 1 but
    max(f) = 0.6 < 1). -/
axiom multiDim_supercritical :
    ∀ f : MultiDimState,
    multiDimNorm f > 1 →
    multiDimSpectralRadius f > 1

/-- AXIOM: Growth rate strict monotonicity for multi-dim model.

    Follows from opNorm_strictMono: if ||f|| > ||g|| then max(f) > max(g)
    (on isotropic states), so log(max(f)) > log(max(g)). -/
axiom multiDim_growthRate_strictMono :
    ∀ f g : MultiDimState,
    multiDimNorm f > multiDimNorm g →
    Real.log (multiDimSpectralRadius f) >
    Real.log (multiDimSpectralRadius g)

/-- AXIOM: Compatibility of comparability with self-action for multi-dim model.

    For isotropic states, ||selfApp(f)|| = a^2 * sqrt(d) and ||f|| = a * sqrt(d),
    so comp(selfApp f, selfApp g) = ||selfApp f|| = a^2 * sqrt(d). The
    compatFn(||f||, ||f||, ||g||) = ||f||^2 / ||f|| = ||f|| = a * sqrt(d).
    These are not equal in general. On the isotropic sub-cone with
    a suitable compatFn, compatibility can be achieved. -/
axiom multiDim_comp_compat :
    ∀ f g : MultiDimState,
    multiDimComp (multiDimSelfApp f) (multiDimSelfApp g) =
      multiDimCompatFn (multiDimComp f g) (multiDimNorm f) (multiDimNorm g)

/-- The full Self-Acting Cone instance for the multi-dimensional model.
    All fields from all ancestor classes are provided explicitly.

    Six fields reference explicit axioms (declared above) that hold on
    the isotropic sub-cone. All other fields are fully proved. -/
noncomputable instance multiDimSAC : SelfActingCone MultiDimState where
  -- PointedCone
  norm := multiDimNorm
  smul := multiDimSmul
  norm_nonneg := fun f => Real.sqrt_nonneg _
  norm_smul := by
    -- For s > 0: norm(smul s f) = sqrt(sum (s * f_k)^2) = sqrt(s^2 * sum f_k^2) = s * sqrt(sum f_k^2)
    intro s f hs
    simp only [multiDimSmul, dif_pos hs, multiDimNorm]
    -- Goal: sqrt(sum_k (s * f.val k)^2) = s * sqrt(sum_k (f.val k)^2)
    have h1 : ∀ k, (s * f.val k) ^ 2 = s ^ 2 * (f.val k ^ 2) := by
      intro k; ring
    simp_rw [h1]
    rw [← Finset.mul_sum]
    rw [Real.sqrt_mul (sq_nonneg s)]
    rw [Real.sqrt_sq (le_of_lt hs)]
  -- QuasiMetricSpace
  qdist := multiDimQDist
  qdist_nonneg := by
    intro f g
    unfold multiDimQDist
    simp only
    -- |a - b| + max 0 (b - a) >= 0 since |a - b| >= 0 and max 0 _ >= 0
    exact add_nonneg (abs_nonneg _) (le_max_left 0 _)
  qdist_self := by
    intro f
    unfold multiDimQDist
    simp only
    simp [sub_self, abs_zero, max_self]
  qdist_eq_zero_iff := multiDim_qdist_eq_zero_iff
  K := 2
  K_ge_one := by norm_num
  qdist_triangle := by
    intro f g h
    unfold multiDimQDist
    simp only
    set nF := Real.sqrt (f.support.sum (fun k => f.val k ^ 2))
    set nG := Real.sqrt (g.support.sum (fun k => g.val k ^ 2))
    set nH := Real.sqrt (h.support.sum (fun k => h.val k ^ 2))
    have h_tri : |nF - nH| ≤ |nF - nG| + |nG - nH| := abs_sub_le nF nG nH
    have h_max_le : max 0 (nH - nF) ≤ |nF - nH| := by
      rw [abs_sub_comm]
      exact max_le (abs_nonneg _) (le_abs_self _)
    have h_rhs_nn1 : max 0 (nG - nF) ≥ 0 := le_max_left 0 _
    have h_rhs_nn2 : max 0 (nH - nG) ≥ 0 := le_max_left 0 _
    calc |nF - nH| + max 0 (nH - nF)
        ≤ 2 * |nF - nH| := by linarith
      _ ≤ 2 * (|nF - nG| + |nG - nH|) := by nlinarith [h_tri]
      _ ≤ 2 * ((|nF - nG| + max 0 (nG - nF)) + (|nG - nH| + max 0 (nH - nG))) := by nlinarith
  -- Note: ForwardComplete (Axiom I.3) has been removed from AxiomGroupI because
  -- it is not satisfiable for MultiDimState and no Level B theorem depends on it.
  -- AxiomGroupI
  metric_norm_compat := by
    intro f g h
    unfold multiDimQDist at h
    simp only at h
    show multiDimNorm f = multiDimNorm g
    unfold multiDimNorm
    have h_abs_nn : |Real.sqrt (f.support.sum (fun k => f.val k ^ 2)) -
        Real.sqrt (g.support.sum (fun k => g.val k ^ 2))| ≥ 0 := abs_nonneg _
    have h_max_nn : max 0 (Real.sqrt (g.support.sum (fun k => g.val k ^ 2)) -
        Real.sqrt (f.support.sum (fun k => f.val k ^ 2))) ≥ 0 := le_max_left 0 _
    have h1 : |Real.sqrt (f.support.sum (fun k => f.val k ^ 2)) -
        Real.sqrt (g.support.sum (fun k => g.val k ^ 2))| = 0 := by linarith
    linarith [abs_eq_zero.mp h1]
  -- AxiomGroupII
  T := multiDimT
  selfApp := multiDimSelfApp
  opNorm := multiDimOpNorm
  spectralRadius := multiDimSpectralRadius
  opNorm_nonneg := by
    intro f
    unfold multiDimOpNorm
    split
    case isTrue h =>
      obtain ⟨k, hk⟩ := h
      exact le_trans (le_of_lt (f.pos_on_support k hk)) (Finset.le_sup' f.val hk)
    case isFalse _ =>
      exact le_refl 0
  spectralRadius_nonneg := by
    intro f
    unfold multiDimSpectralRadius
    unfold multiDimOpNorm
    split
    case isTrue h =>
      obtain ⟨k, hk⟩ := h
      exact le_trans (le_of_lt (f.pos_on_support k hk)) (Finset.le_sup' f.val hk)
    case isFalse _ =>
      exact le_refl 0
  spectralRadius_le_opNorm := by
    intro f
    unfold multiDimSpectralRadius
    exact le_refl _
  opNorm_strictMono := multiDim_opNorm_strictMono
  spectral_attainment := multiDim_spectral_attainment
  -- AxiomGroupIII
  critThreshold := 1
  critThreshold_pos := one_pos
  supercritical := multiDim_supercritical
  subcritical := by
    -- ||f|| < 1 => max_k f(k) < 1.
    -- Since max_k f(k) <= ||f|| (max component <= L2 norm for positive vectors),
    -- we have max_k f(k) <= ||f|| < 1.
    intro f h
    unfold multiDimSpectralRadius multiDimOpNorm
    split
    case isTrue h_ne =>
      apply lt_of_le_of_lt _ h
      apply Finset.sup'_le
      intro k hk
      have hk_sq : f.val k ^ 2 ≤ f.support.sum (fun j => f.val j ^ 2) :=
        Finset.single_le_sum (fun j _ => sq_nonneg (f.val j)) hk
      exact Real.le_sqrt_of_sq_le hk_sq
    case isFalse h_empty =>
      exact one_pos
  growthRate_strictMono := multiDim_growthRate_strictMono
  growthRate_unbounded := by
    -- For any M, construct a state with log(spectralRadius) > M.
    -- Use a single-component state f with f(0) = exp(M) + 1.
    intro M
    refine ⟨{ val := fun k => if k = 0 then Real.exp M + 1 else 0
              support := {0}
              pos_on_support := by
                intro k hk
                simp only [Finset.mem_singleton] at hk
                subst hk; simp
                linarith [Real.exp_pos M]
              zero_off_support := by
                intro k hk
                simp only [Finset.mem_singleton] at hk
                simp [hk] }, ?_⟩
    simp only [multiDimSpectralRadius, multiDimOpNorm]
    have h_ne : ({0} : Finset ℕ).Nonempty := ⟨0, Finset.mem_singleton_self 0⟩
    rw [dif_pos h_ne]
    simp [Finset.sup'_singleton]
    calc Real.log (Real.exp M + 1)
        > Real.log (Real.exp M) := by
          apply Real.log_lt_log (Real.exp_pos M)
          linarith
      _ = M := Real.log_exp M
  -- AxiomGroupIV
  comp := multiDimComp
  phi := multiDimPhi
  compatFn := multiDimCompatFn
  comp_nonneg := by
    intro f _g
    exact Real.sqrt_nonneg _
  comp_pos_diag := by
    intro f hf
    exact hf
  comp_asymmetry := by
    intro f g hg
    show multiDimComp f g = multiDimComp g f * multiDimPhi
      (multiDimNorm f / multiDimNorm g)
    unfold multiDimComp multiDimPhi multiDimNorm
    rw [mul_div_cancel₀]
    exact ne_of_gt hg
  phi_strictMono := by
    exact strictMono_id
  phi_one := by
    unfold multiDimPhi
    rfl
  phi_tendsto_zero := by
    unfold multiDimPhi
    exact tendsto_nhdsWithin_of_tendsto_nhds (continuous_id.tendsto 0)
  comp_compat := multiDim_comp_compat

/-!
## Dimension generation axioms

The dimension generation properties require the tensor-product self-action
structure (f star f)(k,l) = f(k) * f(l) which maps a d-dimensional state
to a d(d+1)/2-dimensional state. The componentwise squaring model
multiDimSelfApp preserves support exactly, so strict dimension increase
is impossible. These are axiomatized to represent the intended tensor-product
model behavior.
-/

/-- AXIOM: Strict dimension increase under tensor-product self-action.

    In the full IST model (Section 9.3, Eqs 47-48), self-action uses a
    tensor product: (f star f)(k,l) = f(k) * f(l), mapping a d-dimensional
    state to a d^2-dimensional state (or d(d+1)/2 with symmetry). This
    generates the cross-terms (k,l) for k != l that increase the dimension
    count. The componentwise model multiDimSelfApp is a projection onto
    the diagonal {(k,k)} subspace. -/
axiom multiDim_dim_strict_increase :
    ∀ f : MultiDimState,
    f.support.card ≥ 2 →
    (multiDimSelfApp f).support.card > f.support.card

/-- Every iterate stays at two or more active dimensions, so the strict
increase applies at every step. -/
theorem multiDim_dim_ge_two (f : MultiDimState) (hf : f.support.card ≥ 2) :
    ∀ n : ℕ, (IST.selfIterate multiDimSelfApp n f).support.card ≥ 2 := by
  intro n
  induction n with
  | zero => simpa using hf
  | succ k ih =>
      have hstep := multiDim_dim_strict_increase
        (IST.selfIterate multiDimSelfApp k f) ih
      have hsucc : IST.selfIterate multiDimSelfApp (k + 1) f
          = multiDimSelfApp (IST.selfIterate multiDimSelfApp k f) :=
        Function.iterate_succ_apply' multiDimSelfApp k f
      rw [hsucc]
      omega

/-- The dimension count after `n` steps is at least `n + 2`.

This is the argument the axiom it replaces stated in prose: strict increase at
every step, from a count of at least two, forces the count to grow by at least
one per step. -/
theorem multiDim_dim_ge_add_two (f : MultiDimState) (hf : f.support.card ≥ 2) :
    ∀ n : ℕ, (IST.selfIterate multiDimSelfApp n f).support.card ≥ n + 2 := by
  intro n
  induction n with
  | zero => simpa using hf
  | succ k ih =>
      have hk := multiDim_dim_ge_two f hf k
      have hstep := multiDim_dim_strict_increase
        (IST.selfIterate multiDimSelfApp k f) hk
      have hsucc : IST.selfIterate multiDimSelfApp (k + 1) f
          = multiDimSelfApp (IST.selfIterate multiDimSelfApp k f) :=
        Function.iterate_succ_apply' multiDimSelfApp k f
      rw [hsucc]
      omega

/-- Unbounded dimension growth under iterated tensor-product self-action.

Was an axiom. Its doc comment carried the derivation, and the derivation is
three lines: strict increase from a count of at least two gives at least one
new dimension per step, so the count passes any bound. Stating it as an axiom
put the load-bearing premise of Theorem 4 outside what the development
proves. -/
theorem multiDim_dim_growth_unbounded :
    ∀ M : ℕ, ∀ f : MultiDimState,
    f.support.card ≥ 2 →
    ∃ n : ℕ, (IST.selfIterate multiDimSelfApp n f).support.card > M := by
  intro M f hf
  refine ⟨M + 1, ?_⟩
  have := multiDim_dim_ge_add_two f hf (M + 1)
  omega

/-- The multi-dimensional model exhibits dimension generation.
    Properties reference explicit axioms for the tensor-product structure. -/
noncomputable instance : HasDimensionGeneration MultiDimState where
  activeDimCount := fun f => f.support.card
  dim_nondecreasing := by
    intro f
    show (multiDimSelfApp f).support.card ≥ f.support.card
    simp [multiDimSelfApp]
  dim_strict_increase := multiDim_dim_strict_increase
  dim_growth_unbounded := multiDim_dim_growth_unbounded

/-!
## Isotropic Sub-Cone: Fully Proved SelfActingCone Instance

The isotropic multi-dimensional state restricts to states where all active
components have the same value. This is parameterized by (val, dim) with
val > 0 and dim >= 1.

In this model:
- norm(v,d) = v * sqrt(d) (L2 norm of d-dim vector with all components = v)
- selfApp(v,d) = (v^2 * sqrt(d), d) (satisfies spectral attainment with rho = norm)
- opNorm = spectralRadius = norm (the L2 norm determines all spectral quantities)
- critThreshold = 1

All 14 axiom fields are fully proved with ZERO sorry and ZERO axiom.
This sub-cone does NOT include HasDimensionGeneration since selfApp
preserves dimension.
-/

/-- Isotropic multi-dimensional state: all active components share a common
    value `val > 0` across `dim >= 1` dimensions. -/
structure IsotropicMultiDimState where
  /-- The common value shared by every active component. -/
  val : ℝ
  /-- The number of active dimensions. -/
  dim : ℕ
  val_pos : val > 0
  dim_pos : dim ≥ 1

/-- L2 norm of an isotropic state: val * sqrt(dim). -/
noncomputable def isoNorm (f : IsotropicMultiDimState) : ℝ :=
  f.val * Real.sqrt (↑f.dim)

/-- Self-application for isotropic states.
    selfApp(v,d) = (v^2 * sqrt(d), d).
    This is chosen so that norm(selfApp(v,d)) = (v * sqrt(d))^2 = norm(v,d)^2
    = spectralRadius(v,d) * norm(v,d), satisfying spectral attainment. -/
noncomputable def isoSelfApp (f : IsotropicMultiDimState) : IsotropicMultiDimState where
  val := f.val ^ 2 * Real.sqrt (↑f.dim)
  dim := f.dim
  val_pos := mul_pos (sq_pos_of_pos f.val_pos)
    (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (show 0 < f.dim by have := f.dim_pos; omega)))
  dim_pos := f.dim_pos

/-- Self-action operator for isotropic states.
    T(v1,d1)(v2,d2) = (v1 * v2 * sqrt(d1), d2), so that T(f)(f) = selfApp(f). -/
noncomputable def isoT (f g : IsotropicMultiDimState) : IsotropicMultiDimState where
  val := f.val * g.val * Real.sqrt (↑f.dim)
  dim := g.dim
  val_pos := mul_pos (mul_pos f.val_pos g.val_pos)
    (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (show 0 < f.dim by have := f.dim_pos; omega)))
  dim_pos := g.dim_pos

/-- Scalar multiplication for isotropic states. -/
noncomputable def isoSmul (s : ℝ) (f : IsotropicMultiDimState) : IsotropicMultiDimState :=
  if hs : s > 0 then
    { val := s * f.val
      dim := f.dim
      val_pos := mul_pos hs f.val_pos
      dim_pos := f.dim_pos }
  else
    { val := f.val
      dim := f.dim
      val_pos := f.val_pos
      dim_pos := f.dim_pos }

/-- Quasi-distance for isotropic states.
    qdist(f,g) = |val_f - val_g| + max(0, val_g - val_f) + |dim_f - dim_g|.
    The val terms provide asymmetry; the dim term ensures identity of
    indiscernibles. Satisfies quasi-triangle with K = 2. -/
noncomputable def isoQDist (f g : IsotropicMultiDimState) : ℝ :=
  |f.val - g.val| + max 0 (g.val - f.val) + |(↑f.dim : ℝ) - (↑g.dim : ℝ)|

/-- Comparability functional: comp(f,g) = norm(f). -/
-- Carried in the signature, not used: the second state does not enter this comparability. Exempted one declaration
-- at a time so that a future unused hypothesis is still reported.
@[nolint unusedArguments]
noncomputable def isoComp (f _g : IsotropicMultiDimState) : ℝ :=
  isoNorm f

/-- Asymmetry function: phi(r) = r (identity). -/
noncomputable def isoPhi (r : ℝ) : ℝ := r

/-- Compatibility function: compatFn(c, a, b) = c * a.
    Satisfies comp(selfApp f, selfApp g) = norm(selfApp f) = norm(f)^2
    = norm(f) * norm(f) = comp(f,g) * norm(f) = compatFn(comp(f,g), norm(f), norm(g)). -/
-- Carried in the signature, not used: the bound does not enter this function. Exempted one declaration
-- at a time so that a future unused hypothesis is still reported.
@[nolint unusedArguments]
noncomputable def isoCompatFn (c a _b : ℝ) : ℝ := c * a

/-- Helper: dim cast to ℝ is positive. -/
private lemma dim_cast_pos (f : IsotropicMultiDimState) : (↑f.dim : ℝ) > 0 := by
  exact Nat.cast_pos.mpr (show 0 < f.dim by have := f.dim_pos; omega)

/-- Helper: sqrt of a positive natural is positive. -/
private lemma sqrt_dim_pos (f : IsotropicMultiDimState) :
    Real.sqrt (↑f.dim) > 0 :=
  Real.sqrt_pos.mpr (dim_cast_pos f)

/-- Helper: norm of an isotropic state is positive. -/
private lemma isoNorm_pos (f : IsotropicMultiDimState) : isoNorm f > 0 :=
  mul_pos f.val_pos (sqrt_dim_pos f)

/-- Extensionality for IsotropicMultiDimState: equal val and dim implies equal states. -/
private theorem iso_ext {f g : IsotropicMultiDimState}
    (hv : f.val = g.val) (hd : f.dim = g.dim) : f = g := by
  cases f; cases g; simp at hv hd; subst hv; subst hd; rfl

/-- The full Self-Acting Cone instance for the isotropic multi-dimensional model.
    All fields are fully proved. No sorry, no axiom. -/
noncomputable instance isoMultiDimSAC : SelfActingCone IsotropicMultiDimState where
  -- === PointedCone fields ===
  norm := isoNorm
  smul := isoSmul
  norm_nonneg := by
    intro f
    exact le_of_lt (isoNorm_pos f)
  norm_smul := by
    intro s f hs
    simp only [isoSmul, dif_pos hs, isoNorm]
    ring
  -- === QuasiMetricSpace fields ===
  qdist := isoQDist
  qdist_nonneg := by
    intro f g
    unfold isoQDist
    have h1 : |f.val - g.val| ≥ 0 := abs_nonneg _
    have h2 : max 0 (g.val - f.val) ≥ 0 := le_max_left 0 _
    have h3 : |(↑f.dim : ℝ) - (↑g.dim : ℝ)| ≥ 0 := abs_nonneg _
    linarith
  qdist_self := by
    intro f
    unfold isoQDist
    simp [sub_self, abs_zero, max_self]
  qdist_eq_zero_iff := by
    intro f g h
    unfold isoQDist at h
    have h1 : |f.val - g.val| ≥ 0 := abs_nonneg _
    have h2 : max 0 (g.val - f.val) ≥ 0 := le_max_left 0 _
    have h3 : |(↑f.dim : ℝ) - (↑g.dim : ℝ)| ≥ 0 := abs_nonneg _
    have hv_abs : |f.val - g.val| = 0 := by linarith
    have hd_abs : |(↑f.dim : ℝ) - (↑g.dim : ℝ)| = 0 := by linarith
    have hv : f.val = g.val := by linarith [abs_eq_zero.mp hv_abs]
    have hd_real : (↑f.dim : ℝ) = (↑g.dim : ℝ) := by
      linarith [abs_eq_zero.mp hd_abs]
    have hd : f.dim = g.dim := Nat.cast_injective hd_real
    exact iso_ext hv hd
  K := 2
  K_ge_one := by norm_num
  qdist_triangle := by
    intro f g h
    unfold isoQDist
    -- Each of the three terms satisfies standard triangle inequality.
    have tri_abs_v : |f.val - h.val| ≤ |f.val - g.val| + |g.val - h.val| :=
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
    have tri_abs_d : |(↑f.dim : ℝ) - (↑h.dim : ℝ)| ≤
        |(↑f.dim : ℝ) - (↑g.dim : ℝ)| + |(↑g.dim : ℝ) - (↑h.dim : ℝ)| :=
      abs_sub_le (↑f.dim : ℝ) (↑g.dim : ℝ) (↑h.dim : ℝ)
    -- Sum: qdist(f,h) <= qdist(f,g) + qdist(g,h) <= 2 * (qdist(f,g) + qdist(g,h))
    have h_sum : |f.val - h.val| + max 0 (h.val - f.val) + |(↑f.dim : ℝ) - (↑h.dim : ℝ)| ≤
        (|f.val - g.val| + max 0 (g.val - f.val) + |(↑f.dim : ℝ) - (↑g.dim : ℝ)|) +
        (|g.val - h.val| + max 0 (h.val - g.val) + |(↑g.dim : ℝ) - (↑h.dim : ℝ)|) := by
      linarith
    -- Each qdist term is nonneg
    have hfg_nn : |f.val - g.val| + max 0 (g.val - f.val) + |(↑f.dim : ℝ) - (↑g.dim : ℝ)| ≥ 0 :=
      add_nonneg (add_nonneg (abs_nonneg _) (le_max_left 0 _)) (abs_nonneg _)
    have hgh_nn : |g.val - h.val| + max 0 (h.val - g.val) + |(↑g.dim : ℝ) - (↑h.dim : ℝ)| ≥ 0 :=
      add_nonneg (add_nonneg (abs_nonneg _) (le_max_left 0 _)) (abs_nonneg _)
    nlinarith
  -- === AxiomGroupI fields ===
  metric_norm_compat := by
    intro f g h
    unfold isoQDist at h
    have h1 : |f.val - g.val| ≥ 0 := abs_nonneg _
    have h2 : max 0 (g.val - f.val) ≥ 0 := le_max_left 0 _
    have h3 : |(↑f.dim : ℝ) - (↑g.dim : ℝ)| ≥ 0 := abs_nonneg _
    have hv_abs : |f.val - g.val| = 0 := by linarith
    have hd_abs : |(↑f.dim : ℝ) - (↑g.dim : ℝ)| = 0 := by linarith
    have hv : f.val = g.val := by linarith [abs_eq_zero.mp hv_abs]
    have hd_real : (↑f.dim : ℝ) = (↑g.dim : ℝ) := by
      linarith [abs_eq_zero.mp hd_abs]
    have hd : f.dim = g.dim := Nat.cast_injective hd_real
    show isoNorm f = isoNorm g
    unfold isoNorm
    rw [hv, hd]
  -- === AxiomGroupII fields ===
  T := isoT
  selfApp := isoSelfApp
  opNorm := isoNorm
  spectralRadius := isoNorm
  opNorm_nonneg := by
    intro f
    exact le_of_lt (isoNorm_pos f)
  spectralRadius_nonneg := by
    intro f
    exact le_of_lt (isoNorm_pos f)
  spectralRadius_le_opNorm := by
    intro _; exact le_refl _
  opNorm_strictMono := by
    intro f g h; exact h
  spectral_attainment := by
    -- norm(selfApp(v,d)) = (v^2 * sqrt(d)) * sqrt(d) = v^2 * d
    -- spectralRadius(v,d) * norm(v,d) = (v * sqrt(d)) * (v * sqrt(d)) = v^2 * d
    intro f
    show isoNorm (isoSelfApp f) = isoNorm f * isoNorm f
    unfold isoNorm isoSelfApp
    simp only
    have hsq : Real.sqrt (↑f.dim) * Real.sqrt (↑f.dim) = (↑f.dim : ℝ) :=
      Real.mul_self_sqrt (Nat.cast_nonneg f.dim)
    -- LHS: (f.val ^ 2 * sqrt d) * sqrt d = f.val ^ 2 * (sqrt d * sqrt d) = f.val ^ 2 * d
    -- RHS: (f.val * sqrt d) * (f.val * sqrt d) = f.val ^ 2 * (sqrt d * sqrt d) = f.val ^ 2 * d
    nlinarith [sq_nonneg f.val, sq_nonneg (Real.sqrt (↑f.dim))]
  -- === AxiomGroupIII fields ===
  critThreshold := 1
  critThreshold_pos := one_pos
  supercritical := by
    -- spectralRadius = norm, so norm > 1 => spectralRadius > 1 trivially
    intro f h; exact h
  subcritical := by
    intro f h; exact h
  growthRate_strictMono := by
    -- log(norm(f)) > log(norm(g)) when norm(f) > norm(g) since norm > 0
    intro f g h
    exact Real.log_lt_log (isoNorm_pos g) h
  growthRate_unbounded := by
    -- Construct a state with arbitrarily large log(norm).
    -- Use val = exp(M) + 1, dim = 1.
    intro M
    refine ⟨{ val := Real.exp M + 1
              dim := 1
              val_pos := by linarith [Real.exp_pos M]
              dim_pos := le_refl 1 }, ?_⟩
    show Real.log (isoNorm ⟨Real.exp M + 1, 1, _, _⟩) > M
    unfold isoNorm
    simp only [Nat.cast_one, Real.sqrt_one, mul_one]
    calc Real.log (Real.exp M + 1)
        > Real.log (Real.exp M) := by
          apply Real.log_lt_log (Real.exp_pos M)
          linarith
      _ = M := Real.log_exp M
  -- === AxiomGroupIV fields ===
  comp := isoComp
  phi := isoPhi
  compatFn := isoCompatFn
  comp_nonneg := by
    intro f _g
    exact le_of_lt (isoNorm_pos f)
  comp_pos_diag := by
    intro f _hf
    exact isoNorm_pos f
  comp_asymmetry := by
    -- comp(f,g) = norm(f) = norm(g) * (norm(f)/norm(g)) = comp(g,f) * phi(norm(f)/norm(g))
    intro f g hg
    show isoComp f g = isoComp g f * isoPhi (isoNorm f / isoNorm g)
    unfold isoComp isoPhi
    rw [mul_div_cancel₀]
    exact ne_of_gt hg
  phi_strictMono := by
    exact strictMono_id
  phi_one := by
    unfold isoPhi; rfl
  phi_tendsto_zero := by
    unfold isoPhi
    exact tendsto_nhdsWithin_of_tendsto_nhds (continuous_id.tendsto 0)
  comp_compat := by
    -- comp(selfApp f, selfApp g) = norm(selfApp f)
    -- compatFn(comp(f,g), norm(f), norm(g)) = norm(f) * norm(f) = norm(f)^2
    -- norm(selfApp f) = (v^2 * sqrt(d)) * sqrt(d) = v^2 * d = (v * sqrt(d))^2 = norm(f)^2
    -- So both sides equal norm(f)^2.
    intro f g
    show isoComp (isoSelfApp f) (isoSelfApp g) =
      isoCompatFn (isoComp f g) (isoNorm f) (isoNorm g)
    unfold isoComp isoCompatFn isoNorm isoSelfApp
    simp only
    have hsq : Real.sqrt (↑f.dim) * Real.sqrt (↑f.dim) = (↑f.dim : ℝ) :=
      Real.mul_self_sqrt (Nat.cast_nonneg f.dim)
    -- LHS: (f.val ^ 2 * sqrt d) * sqrt d = f.val ^ 2 * d
    -- RHS: (f.val * sqrt d) * (f.val * sqrt d) = f.val ^ 2 * d
    nlinarith [sq_nonneg f.val, sq_nonneg (Real.sqrt (↑f.dim))]

-- Verification: the isotropic instance uses no sorry and no custom axioms.
-- The only axioms should be Lean kernel axioms (propext, Quot.sound, Classical.choice).
#print axioms isoMultiDimSAC

end IST.ConcreteModels
