/-
  IST/ConcreteModels/MultiDimModel.lean
  Multi-Dimensional Model with Dimension Generation (Section 9.3)
  Equations (51)-(55)

  State: MultiDimState = finitely-supported positive function on N.
  Norm: ||f|| = sqrt(sum_k f(k)^2).
  Self-action: T_f(g)(k) = f(k)^alpha * g(k), componentwise power-law.
  Self-application: (f star f)(k) = f(k)^2.

  The general componentwise model carries no SelfActingCone instance: the
  axioms an earlier version declared for it were false for general states,
  and two of them are refuted below. The isotropic sub-cone at the end of this
  file is a fully proved instance with a fixed dimension count; it is not the
  model of Section 9.3. The isotropic sector of Section 9.3 itself is
  formalised exactly below, and it violates Axiom III.2. Dimension generation
  in the form Theorem 4 requires is witnessed by the generative model in
  GenerativeModel.lean.

  Level: C (concrete model computation)

  Axiom usage: none. This file declares no axiom.
-/
import IST.SelfActingCone
import IST.DimensionGeneration
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt

namespace IST.ConcreteModels

/-- Multi-dimensional model state: a finitely-supported positive function. Equation (51). -/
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

/-- Equation (54): dimension recurrence. d_{n+1} = d_n + C(d_n, 2). -/
def dimRecurrence (d₀ : ℕ) : ℕ → ℕ
  | 0 => d₀
  | n + 1 =>
    let d := dimRecurrence d₀ n
    d + d * (d - 1) / 2

/-- One step of the dimension recurrence never lowers the count. -/
theorem dimRecurrence_one_ge (d : ℕ) : d ≤ dimRecurrence d 1 := by
  simp [dimRecurrence]

/-- From two active dimensions on, one step of the recurrence raises the count
strictly: at least one cross-dimension is added. -/
theorem dimRecurrence_one_gt (d : ℕ) (hd : 2 ≤ d) : d < dimRecurrence d 1 := by
  have hcross : 1 ≤ d * (d - 1) / 2 := by
    rw [Nat.le_div_iff_mul_le (by norm_num)]
    have h1 : 1 ≤ d - 1 := by omega
    calc 1 * 2 = 2 * 1 := by norm_num
      _ ≤ d * (d - 1) := Nat.mul_le_mul hd h1
  simp [dimRecurrence]
  omega

/-- Equation (54) in closed form: one step takes `d` active dimensions to
`d (d + 1) / 2`, stated without division. -/
theorem two_mul_dimRecurrence_one (d : ℕ) : 2 * dimRecurrence d 1 = d * (d + 1) := by
  have heven : 2 ∣ d * (d - 1) := (Nat.even_mul_pred_self d).two_dvd
  simp only [dimRecurrence]
  rw [Nat.mul_add, Nat.mul_div_cancel' heven]
  cases d with
  | zero => simp
  | succ k =>
    simp only [Nat.add_sub_cancel]
    ring

/-- The dimension counts Section 9.3 reports for three initial dimensions. -/
theorem section93_dimension_counts :
    dimRecurrence 3 1 = 6 ∧ dimRecurrence 3 2 = 21 ∧ dimRecurrence 3 3 = 231 ∧
      dimRecurrence 3 4 = 26796 := by
  decide

/-!
## The isotropic sector of Section 9.3, as the paper defines it

An isotropic state carries the same value `a` on each of its `d` active
dimensions. Self-application, Equation (53), sends every existing dimension to
`a ^ (1 + α)` and adds one cross-dimension per unordered pair of active
dimensions, each also carrying `a ^ (1 + α)`, so the sector is closed under
self-application and its dimension count follows Equation (54). The norm is the
l2 norm `a * sqrt d`.

Under Axiom II.4 the spectral radius is forced to equal the amplification ratio
`a ^ α * sqrt ((d + 1) / 2)`. Within one dimension count it is strictly
increasing in the norm, as Section 9.3 states. Across dimension counts it is not
a function of the norm, and `section93_violates_axiom_III2` proves that no
choice of the remaining structure makes the sector satisfy Axiom III.2. The
sector is therefore not a model of the axiom system, whatever its other fields;
dimension generation is witnessed by the generative model instead.

The sub-cone `IsotropicMultiDimState` further below is a different construction:
its self-application keeps the dimension count fixed.
-/

/-- An isotropic state of the model of Section 9.3: the value `a` on each of
`d` active dimensions, with at least the two initial dimensions the section
requires. -/
structure Sector93State where
  /-- The common value of every active component. -/
  a : ℝ
  /-- The number of active dimensions. -/
  d : ℕ
  a_pos : 0 < a
  d_ge_two : 2 ≤ d

/-- The l2 norm of an isotropic state, Section 9.3: `a * sqrt d`. -/
noncomputable def sector93Norm (s : Sector93State) : ℝ :=
  s.a * Real.sqrt (s.d : ℝ)

/-- Self-application on the isotropic sector, Equations (53) and (54). -/
noncomputable def sector93SelfApp (α : ℝ) (s : Sector93State) : Sector93State where
  a := s.a ^ (1 + α)
  d := dimRecurrence s.d 1
  a_pos := Real.rpow_pos_of_pos s.a_pos _
  d_ge_two := le_trans s.d_ge_two (dimRecurrence_one_ge s.d)

/-- The amplification ratio `‖f ⊛ f‖ / ‖f‖`. -/
noncomputable def sector93Amp (α : ℝ) (s : Sector93State) : ℝ :=
  sector93Norm (sector93SelfApp α s) / sector93Norm s

private lemma sector93_dim_pos (s : Sector93State) : (0 : ℝ) < (s.d : ℝ) := by
  have h : 0 < s.d := lt_of_lt_of_le (by norm_num) s.d_ge_two
  exact_mod_cast h

private lemma sector93Norm_pos (s : Sector93State) : 0 < sector93Norm s :=
  mul_pos s.a_pos (Real.sqrt_pos.mpr (sector93_dim_pos s))

/-- Self-application adds active dimensions: the inclusion of Equation (22) is
strict at every isotropic state. -/
theorem sector93_dim_strict_increase (α : ℝ) (s : Sector93State) :
    s.d < (sector93SelfApp α s).d :=
  dimRecurrence_one_gt s.d s.d_ge_two

/-- **The spectral radius of Section 9.3.** The amplification ratio of an
isotropic state is `a ^ α * sqrt ((d + 1) / 2)`. -/
theorem sector93Amp_eq (α : ℝ) (s : Sector93State) :
    sector93Amp α s = s.a ^ α * Real.sqrt (((s.d : ℝ) + 1) / 2) := by
  have hd := sector93_dim_pos s
  have h2 : (2 : ℝ) * ((dimRecurrence s.d 1 : ℕ) : ℝ) = (s.d : ℝ) * ((s.d : ℝ) + 1) := by
    exact_mod_cast two_mul_dimRecurrence_one s.d
  have hcast : ((dimRecurrence s.d 1 : ℕ) : ℝ) = (s.d : ℝ) * (((s.d : ℝ) + 1) / 2) := by
    rw [← mul_div_assoc, eq_div_iff (two_ne_zero)]
    linarith
  have hsd : 0 < Real.sqrt (s.d : ℝ) := Real.sqrt_pos.mpr hd
  have ha := s.a_pos
  unfold sector93Amp sector93Norm sector93SelfApp
  simp only
  rw [hcast, Real.sqrt_mul hd.le, Real.rpow_add ha, Real.rpow_one]
  field_simp

/-- Under Axiom II.4 the spectral radius of the sector is not free: any function
satisfying spectral attainment equals the amplification ratio. -/
theorem sector93_spectralRadius_forced (α : ℝ) (ρ : Sector93State → ℝ)
    (hII4 : ∀ s, sector93Norm (sector93SelfApp α s) = ρ s * sector93Norm s)
    (s : Sector93State) : ρ s = sector93Amp α s := by
  have hn := sector93Norm_pos s
  unfold sector93Amp
  rw [hII4 s]
  field_simp

/-- **Equation (55).** The growth rate of an isotropic state is
`α ln a + (1/2) ln ((d + 1) / 2)`. -/
theorem isotropic_growth_rate (α : ℝ) (s : Sector93State) :
    Real.log (sector93Amp α s) =
      α * Real.log s.a + (1 / 2) * Real.log (((s.d : ℝ) + 1) / 2) := by
  have hq : (0 : ℝ) < ((s.d : ℝ) + 1) / 2 := by
    have := sector93_dim_pos s
    positivity
  rw [sector93Amp_eq, Real.log_mul (ne_of_gt (Real.rpow_pos_of_pos s.a_pos α))
      (ne_of_gt (Real.sqrt_pos.mpr hq)), Real.log_rpow s.a_pos, Real.log_sqrt hq.le]
  ring

/-- The critical value Section 9.3 reports: with three initial dimensions and
self-action exponent one half, the amplification ratio is one at `a = 1/2`. -/
theorem section93_critical_value :
    sector93Amp (1 / 2) ⟨1 / 2, 3, by norm_num, by norm_num⟩ = 1 := by
  rw [sector93Amp_eq, ← Real.sqrt_eq_rpow, ← Real.sqrt_mul (by norm_num)]
  norm_num

/-- Within one dimension count the amplification ratio is strictly increasing
in the norm, which is the monotonicity Section 9.3 verifies. -/
theorem sector93Amp_strictMono_fixed_dim (α : ℝ) (hα : 0 < α) (s₁ s₂ : Sector93State)
    (hd : s₁.d = s₂.d) (h : sector93Norm s₁ > sector93Norm s₂) :
    sector93Amp α s₁ > sector93Amp α s₂ := by
  rw [sector93Amp_eq, sector93Amp_eq, hd]
  have hsd : 0 < Real.sqrt (s₂.d : ℝ) := Real.sqrt_pos.mpr (sector93_dim_pos s₂)
  have ha : s₂.a < s₁.a := by
    unfold sector93Norm at h
    rw [hd] at h
    exact lt_of_mul_lt_mul_right h hsd.le
  have hpow : s₂.a ^ α < s₁.a ^ α := Real.rpow_lt_rpow s₂.a_pos.le ha hα
  have hc : 0 < Real.sqrt (((s₂.d : ℝ) + 1) / 2) := by
    have := sector93_dim_pos s₂
    exact Real.sqrt_pos.mpr (by positivity)
  exact mul_lt_mul_of_pos_right hpow hc

/-- **The isotropic sector of Section 9.3 violates Axiom III.2.** For every
self-action exponent in `(0, 1)` and every spectral radius satisfying Axiom
II.4, there are two isotropic states of which the one with the larger norm has
the smaller growth rate. The witness pairs a state on two dimensions with a
state of smaller norm on `3 ^ (k + 1)` dimensions, `k` large: the amplification
ratio `a ^ α * sqrt ((d + 1) / 2)` grows with `d` faster than the norm
`a * sqrt d` constrains it. -/
theorem section93_violates_axiom_III2 (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1)
    (ρ : Sector93State → ℝ)
    (hII4 : ∀ s, sector93Norm (sector93SelfApp α s) = ρ s * sector93Norm s) :
    ¬ ∀ s₁ s₂ : Sector93State, sector93Norm s₁ > sector93Norm s₂ →
        Real.log (ρ s₁) > Real.log (ρ s₂) := by
  intro hIII2
  have h1α : 0 < 1 - α := by linarith
  obtain ⟨k, hk⟩ := exists_nat_ge (1 / (1 - α))
  have hexp : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) * (1 - α) := by
    have : 1 / (1 - α) * (1 - α) = 1 := by field_simp
    have hk' : 1 / (1 - α) ≤ ((k + 1 : ℕ) : ℝ) := by push_cast; linarith
    nlinarith
  set D : ℕ := 3 ^ (k + 1) with hD
  have hD3 : 3 ≤ D := by
    rw [hD]
    exact Nat.le_self_pow (Nat.succ_ne_zero k) 3
  have hDr : (D : ℝ) = (3 : ℝ) ^ (((k + 1 : ℕ) : ℝ)) := by
    rw [hD, Real.rpow_natCast]
    push_cast
    ring
  have hDpos : (0 : ℝ) < D := by
    have : (0 : ℕ) < D := lt_of_lt_of_le (by norm_num) hD3
    exact_mod_cast this
  -- D ^ (1 - α) ≥ 3, hence 3 * D ^ α ≤ D
  have hpow3 : (3 : ℝ) ≤ (D : ℝ) ^ (1 - α) := by
    rw [hDr, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3)]
    calc (3 : ℝ) = 3 ^ (1 : ℝ) := (Real.rpow_one 3).symm
      _ ≤ 3 ^ (((k + 1 : ℕ) : ℝ) * (1 - α)) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp
  have hsplit : (D : ℝ) = (D : ℝ) ^ α * (D : ℝ) ^ (1 - α) := by
    rw [← Real.rpow_add hDpos, show α + (1 - α) = 1 by ring, Real.rpow_one]
  have hDα : 0 < (D : ℝ) ^ α := Real.rpow_pos_of_pos hDpos α
  have hkey : 3 * (D : ℝ) ^ α ≤ D := by
    calc 3 * (D : ℝ) ^ α ≤ (D : ℝ) ^ (1 - α) * (D : ℝ) ^ α :=
          mul_le_mul_of_nonneg_right hpow3 hDα.le
      _ = D := by rw [mul_comm]; exact hsplit.symm
  -- the two states
  let s₂ : Sector93State := ⟨1, D, one_pos, le_trans (by norm_num) hD3⟩
  let s₁ : Sector93State := ⟨Real.sqrt D, 2, Real.sqrt_pos.mpr hDpos, le_refl 2⟩
  have hsqD : 0 < Real.sqrt (D : ℝ) := Real.sqrt_pos.mpr hDpos
  have hnorm : sector93Norm s₁ > sector93Norm s₂ := by
    show Real.sqrt (D : ℝ) * Real.sqrt ((2 : ℕ) : ℝ) > 1 * Real.sqrt (D : ℝ)
    have h2 : (1 : ℝ) < Real.sqrt ((2 : ℕ) : ℝ) := by
      rw [show ((2 : ℕ) : ℝ) = 2 by norm_num]
      rw [show (1 : ℝ) = Real.sqrt 1 by simp]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    nlinarith
  -- amplification ratios
  have hamp₂ : sector93Amp α s₂ = Real.sqrt (((D : ℝ) + 1) / 2) := by
    rw [sector93Amp_eq]
    show (1 : ℝ) ^ α * Real.sqrt (((D : ℝ) + 1) / 2) = _
    rw [Real.one_rpow, one_mul]
  have hsqrt_pow : Real.sqrt (D : ℝ) ^ α = Real.sqrt ((D : ℝ) ^ α) := by
    rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hDpos.le,
      ← Real.rpow_mul hDpos.le, mul_comm]
  have hamp₁ : sector93Amp α s₁ = Real.sqrt ((D : ℝ) ^ α * (3 / 2)) := by
    rw [sector93Amp_eq, Real.sqrt_mul hDα.le]
    show Real.sqrt (D : ℝ) ^ α * Real.sqrt ((((2 : ℕ) : ℝ) + 1) / 2) =
      Real.sqrt ((D : ℝ) ^ α) * Real.sqrt (3 / 2)
    rw [hsqrt_pow]
    norm_num
  have hlt : sector93Amp α s₁ < sector93Amp α s₂ := by
    rw [hamp₁, hamp₂]
    apply Real.sqrt_lt_sqrt (by positivity)
    linarith
  have hpos₁ : 0 < sector93Amp α s₁ := by
    rw [hamp₁]
    exact Real.sqrt_pos.mpr (by positivity)
  have hρ₁ := sector93_spectralRadius_forced α ρ hII4 s₁
  have hρ₂ := sector93_spectralRadius_forced α ρ hII4 s₂
  have hlog := hIII2 s₁ s₂ hnorm
  rw [hρ₁, hρ₂] at hlog
  exact absurd hlog (not_lt.mpr (Real.log_le_log hpos₁ hlt.le))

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
    Componentwise power-law action on existing dimensions, as Section 9.3
    states it in the text before Eq (52); the new cross-dimensions are not
    modelled here. -/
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
## Withdrawn axioms, and why

Earlier versions declared seven axioms here and built a `SelfActingCone`
instance and a `HasDimensionGeneration` instance on `MultiDimState` from them.
The axioms were quantified over every state, while the justification given for
each held only on the isotropic sub-cone, and two of them contradict the
definitions above outright. Every declaration depending on them was therefore
derived from a contradiction. They have been removed, together with the two
instances and the three theorems derived from the dimension axiom.

The two theorems below record, as proofs rather than comments, that the
withdrawn statements are false for this model. Dimension generation is now
witnessed by `IST.ConcreteModels.genSAC` in `GenerativeModel.lean`, which
declares no axiom.
-/

/-- Self-application preserves the support, by definition. -/
theorem multiDimSelfApp_support (f : MultiDimState) :
    (multiDimSelfApp f).support = f.support := rfl

/-- **Refutation of the withdrawn axiom `multiDim_dim_strict_increase`.**
Componentwise self-application cannot raise the number of active dimensions,
so no state with two active dimensions has the strict increase the axiom
asserted for every such state. -/
theorem multiDim_dim_strict_increase_false :
    ¬ ∀ f : MultiDimState, f.support.card ≥ 2 →
      (multiDimSelfApp f).support.card > f.support.card := by
  intro h
  let f : MultiDimState :=
    { val := fun k => if k ∈ ({0, 1} : Finset ℕ) then 1 else 0
      support := {0, 1}
      pos_on_support := by intro k hk; simp [hk]
      zero_off_support := by intro k hk; simp [hk] }
  have h2 : f.support.card ≥ 2 := by
    show ({0, 1} : Finset ℕ).card ≥ 2
    decide
  exact lt_irrefl _ (h f h2)

/-- **Refutation of the withdrawn axiom `multiDim_qdist_eq_zero_iff`.** The
quasi-distance depends on the two norms only, so distinct states of equal norm
are at distance zero: the unit states on coordinates zero and one. -/
theorem multiDim_qdist_eq_zero_iff_false :
    ¬ ∀ f g : MultiDimState, multiDimQDist f g = 0 → f = g := by
  intro h
  let e₀ : MultiDimState :=
    { val := fun k => if k = 0 then 1 else 0
      support := {0}
      pos_on_support := by intro k hk; simp at hk; simp [hk]
      zero_off_support := by intro k hk; simp at hk; simp [hk] }
  let e₁ : MultiDimState :=
    { val := fun k => if k = 1 then 1 else 0
      support := {1}
      pos_on_support := by intro k hk; simp at hk; simp [hk]
      zero_off_support := by intro k hk; simp at hk; simp [hk] }
  have hq : multiDimQDist e₀ e₁ = 0 := by
    simp [multiDimQDist, e₀, e₁]
  have hne : e₀ ≠ e₁ := by
    intro heq
    have hs : e₀.support = e₁.support := by rw [heq]
    simp [e₀, e₁] at hs
  exact hne (h e₀ e₁ hq)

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
  selfApp_eq := by
    -- Axiom II.2: (v^2 sqrt d, d) = (v * v * sqrt d, d), the self-action applied
    -- to the state itself.
    intro f
    apply iso_ext
    · show f.val ^ 2 * Real.sqrt (↑f.dim) = f.val * f.val * Real.sqrt (↑f.dim)
      ring
    · rfl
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

/-- **The fixed-dimension isotropic model is in the unbounded regime, Axiom III.3a.** Its
    growth rate is the logarithm of the norm, which exceeds every bound. A
    separate instance, because Axiom III.3a is not part of the axiom class. -/
instance isoUnboundedRegime : UnboundedRegime IsotropicMultiDimState where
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

-- Verification: the isotropic instance uses no sorry and no custom axioms.
-- The only axioms should be Lean kernel axioms (propext, Quot.sound, Classical.choice).
#print axioms isoMultiDimSAC

end IST.ConcreteModels
