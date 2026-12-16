/-
  # IST/QuasiMetricVerification.lean
  ## Proposition E.1: Verification of Quasi-Metric Properties

  **Paper reference**: Appendix E, Proposition E.1.
  **Equations verified**: Eq (E.1) (quasi-metric formula definition),
  Eq (E.2) (quasi-triangle inequality with K = 2).
  **Summary**: Verifies that the concrete quasi-metric
  `d_I(i|j) = ||i|| * |i - j| / (||i|| + ||j||) + eta * max(0, ||j|| - ||i||)`
  satisfies three key properties: (a) positive definiteness,
  (b) quasi-triangle inequality with constant K = 2, and
  (c) genuine asymmetry (existential: there exist `i != j` with `d(i,j) != d(j,i)`).

  ### Dependencies
  - `IST.SelfActingCone` (for namespace and import context)

  ### Note on the quasi-triangle constant
  The original paper claimed K = 1 + eta. This formalization discovered a
  counterexample (eta = 0.1, i = 3, j = 2, k = 1) showing K = 1 + eta is
  insufficient. The correct constant is K = 2, which is proved here by
  case-splitting on all six orderings of (i, j, k) and using `nlinarith`
  with explicit polynomial witnesses.

  ### Level
  C -- concrete model verification (operates on real numbers, not abstract axioms).
  No sorry.
-/
import IST.SelfActingCone

namespace IST

/-- Eq (E.1): The concrete quasi-metric formula.

    **Paper reference**: Eq (E.1).
    **Definition**: `d(i, j) = i * |i - j| / (i + j) + eta * max(0, j - i)`
    for positive reals `i, j` and asymmetry parameter `eta > 0`. -/
noncomputable def concreteQDist (η : ℝ) (i j : ℝ) : ℝ :=
  i * |i - j| / (i + j) + η * max 0 (j - i)

/-- Prop E.1(a): Positive definiteness of the concrete quasi-metric.

    **Paper reference**: Appendix E, Proposition E.1 part (a).
    **Statement**: `d(i, j) = 0` if and only if `i = j` (for `i, j > 0`).
    **Proof strategy**: Forward direction: both terms are non-negative, so
    their sum being zero forces `|i - j| = 0`. Reverse: substitute `i = j`
    and simplify.
    **Key Mathlib4 API**: `div_eq_zero_iff`, `abs_eq_zero`, `positivity`. -/
theorem qdist_pos_def (η : ℝ) (hη : η > 0) (i j : ℝ) (hi : i > 0) (hj : j > 0) :
    concreteQDist η i j = 0 ↔ i = j := by
  constructor
  · intro h
    unfold concreteQDist at h
    -- Both terms are non-negative for positive i, j.
    -- If sum = 0, each term = 0.
    -- First term = 0 iff |i-j| = 0 iff i = j (since i > 0, i+j > 0).
    have h_sum_pos : i + j > 0 := by linarith
    have h_term1_nn : i * |i - j| / (i + j) ≥ 0 := by positivity
    have h_term2_nn : η * max 0 (j - i) ≥ 0 := by positivity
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
  · intro h
    subst h
    unfold concreteQDist
    simp

/-- Prop E.1(b): Quasi-triangle inequality with K = 2.

    **Paper reference**: Appendix E, Proposition E.1 part (b); Eq (E.2).
    **Statement**: `d(i, k) <= 2 * (d(i, j) + d(j, k))` for all `i, j, k > 0`.
    **Note**: The original paper claimed K = 1 + eta. This formalization
    discovered a counterexample: eta = 0.1, i = 3, j = 2, k = 1. The
    corrected constant is K = 2.
    **Proof strategy**: Decompose into symmetric part `d_s` and asymmetric
    part `d_a = eta * max(0, .)`. The asymmetric part satisfies subadditivity
    (`max(0, k-i) <= max(0, j-i) + max(0, k-j)`). The symmetric part is proved
    by clearing denominators (`div_add_div`, `div_le_div_iff`) and case-splitting
    on all six orderings of (i, j, k). Each case resolves to a polynomial
    inequality verified by `nlinarith` with explicit non-negative product witnesses.
    **Key Mathlib4 API**: `div_add_div`, `div_le_div_iff`, `abs_of_nonpos`,
    `abs_of_nonneg`, `nlinarith`, `max_le_max_left`. -/
theorem qdist_quasi_triangle (η : ℝ) (hη : η > 0)
    (i j k : ℝ) (hi : i > 0) (hj : j > 0) (hk : k > 0) :
    concreteQDist η i k ≤ 2 * (concreteQDist η i j + concreteQDist η j k) := by
  unfold concreteQDist
  have hik : (i + k : ℝ) > 0 := by linarith
  have hij : (i + j : ℝ) > 0 := by linarith
  have hjk : (j + k : ℝ) > 0 := by linarith
  -- Split into symmetric and asymmetric parts.
  suffices h_sym : i * |i - k| / (i + k) ≤
      2 * (i * |i - j| / (i + j) + j * |j - k| / (j + k)) by
    have h_asym : η * max 0 (k - i) ≤ 2 * (η * max 0 (j - i) + η * max 0 (k - j)) := by
      -- Subadditivity: max(0, k-i) ≤ max(0, j-i) + max(0, k-j), then scale by 2.
      have h_sub : max (0:ℝ) (k - i) ≤ max 0 (j - i) + max 0 (k - j) := by
        rcases le_or_gt i j with hij_le | hij_gt <;> rcases le_or_gt j k with hjk_le | hjk_gt
        · simp only [max_eq_right (by linarith : (0:ℝ) ≤ k - i),
                      max_eq_right (by linarith : (0:ℝ) ≤ j - i),
                      max_eq_right (by linarith : (0:ℝ) ≤ k - j)]; linarith
        · calc max 0 (k - i) ≤ max 0 (j - i) := by
                apply max_le_max_left; linarith
            _ ≤ max 0 (j - i) + max 0 (k - j) := le_add_of_nonneg_right (le_max_left _ _)
        · calc max 0 (k - i) ≤ max 0 (k - j) := by
                apply max_le_max_left; linarith
            _ ≤ max 0 (j - i) + max 0 (k - j) := le_add_of_nonneg_left (le_max_left _ _)
        · simp only [max_eq_left (by linarith : k - i ≤ 0)]; positivity
      have h1 : 0 ≤ η * max 0 (j - i) := by positivity
      have h2 : 0 ≤ η * max 0 (k - j) := by positivity
      calc η * max 0 (k - i) ≤ η * (max 0 (j - i) + max 0 (k - j)) :=
            mul_le_mul_of_nonneg_left h_sub (le_of_lt hη)
        _ = η * max 0 (j - i) + η * max 0 (k - j) := by ring
        _ ≤ 2 * (η * max 0 (j - i) + η * max 0 (k - j)) := by nlinarith
    linarith
  -- Prove the symmetric quasi-triangle inequality:
  -- i*|i-k|/(i+k) ≤ 2*(i*|i-j|/(i+j) + j*|j-k|/(j+k))
  -- Clear denominators: combine RHS fractions, then compare numerator x denominator.
  rw [div_add_div _ _ (ne_of_gt hij) (ne_of_gt hjk), mul_div_assoc',
      div_le_div_iff₀ hik (mul_pos hij hjk)]
  -- Goal: i*|i-k|*((i+j)*(j+k)) ≤ 2*(i*|i-j|*(j+k)+(i+j)*(j*|j-k|))*(i+k)
  -- Case split on all orderings to resolve absolute values.
  rcases le_or_gt i j with hij_le | hij_gt <;> rcases le_or_gt j k with hjk_le | hjk_gt
  · -- Case i ≤ j, j ≤ k: slack vars a = j-i ≥ 0, b = k-j ≥ 0, base = i > 0
    rw [abs_of_nonpos (by linarith : i - k ≤ 0),
        abs_of_nonpos (by linarith : i - j ≤ 0),
        abs_of_nonpos (by linarith : j - k ≤ 0)]
    simp only [neg_sub]
    have ha : (0:ℝ) ≤ j - i := by linarith
    have hb : (0:ℝ) ≤ k - j := by linarith
    nlinarith [
      mul_nonneg (mul_nonneg ha ha) (mul_nonneg ha ha),
      mul_nonneg (mul_nonneg ha ha) (mul_nonneg ha hb),
      mul_nonneg (mul_nonneg ha ha) (mul_nonneg ha (le_of_lt hi)),
      mul_nonneg (mul_nonneg ha ha) (mul_nonneg hb hb),
      mul_nonneg (mul_nonneg ha ha) (mul_nonneg hb (le_of_lt hi)),
      mul_nonneg (mul_nonneg ha ha) (mul_nonneg (le_of_lt hi) (le_of_lt hi)),
      mul_nonneg ha (mul_nonneg (mul_nonneg hb hb) hb),
      mul_nonneg (mul_nonneg ha hb) (mul_nonneg hb (le_of_lt hi)),
      mul_nonneg (mul_nonneg ha hb) (mul_nonneg (le_of_lt hi) (le_of_lt hi)),
      mul_nonneg ha (mul_nonneg (le_of_lt hi) (mul_nonneg (le_of_lt hi) (le_of_lt hi))),
      mul_nonneg (mul_nonneg hb hb) (mul_nonneg (le_of_lt hi) (le_of_lt hi)),
      mul_nonneg hb (mul_nonneg (le_of_lt hi) (mul_nonneg (le_of_lt hi) (le_of_lt hi)))]
  · -- Case i ≤ j, k < j: sub-split on i vs k
    rcases le_or_gt i k with hik_le | hik_gt
    · -- Sub-case i ≤ k < j: slack vars a = k-i ≥ 0, b = j-k > 0, base = i > 0
      rw [abs_of_nonpos (by linarith : i - k ≤ 0),
          abs_of_nonpos (by linarith : i - j ≤ 0),
          abs_of_nonneg (by linarith : j - k ≥ 0)]
      simp only [neg_sub]
      have ha : (0:ℝ) ≤ k - i := by linarith
      have hb : (0:ℝ) ≤ j - k := by linarith
      nlinarith [
        mul_nonneg (mul_nonneg ha ha) (mul_nonneg ha ha),
        mul_nonneg (mul_nonneg ha ha) (mul_nonneg ha hb),
        mul_nonneg (mul_nonneg ha ha) (mul_nonneg ha (le_of_lt hi)),
        mul_nonneg (mul_nonneg ha ha) (mul_nonneg hb hb),
        mul_nonneg (mul_nonneg ha ha) (mul_nonneg hb (le_of_lt hi)),
        mul_nonneg (mul_nonneg ha ha) (mul_nonneg (le_of_lt hi) (le_of_lt hi)),
        mul_nonneg ha (mul_nonneg (mul_nonneg hb hb) hb),
        mul_nonneg (mul_nonneg ha hb) (mul_nonneg hb (le_of_lt hi)),
        mul_nonneg (mul_nonneg ha hb) (mul_nonneg (le_of_lt hi) (le_of_lt hi)),
        mul_nonneg ha (mul_nonneg (le_of_lt hi) (mul_nonneg (le_of_lt hi) (le_of_lt hi))),
        mul_nonneg (mul_nonneg hb hb) (mul_nonneg hb (le_of_lt hi)),
        mul_nonneg (mul_nonneg hb hb) (mul_nonneg (le_of_lt hi) (le_of_lt hi)),
        mul_nonneg hb (mul_nonneg (le_of_lt hi) (mul_nonneg (le_of_lt hi) (le_of_lt hi)))]
    · -- Sub-case k < i ≤ j: slack vars a = i-k > 0, b = j-i ≥ 0, base = k > 0
      rw [abs_of_nonneg (by linarith : i - k ≥ 0),
          abs_of_nonpos (by linarith : i - j ≤ 0),
          abs_of_nonneg (by linarith : j - k ≥ 0)]
      simp only [neg_sub]
      have ha : (0:ℝ) ≤ i - k := by linarith
      have hb : (0:ℝ) ≤ j - i := by linarith
      nlinarith [
        mul_nonneg (mul_nonneg ha ha) (mul_nonneg ha ha),
        mul_nonneg (mul_nonneg ha ha) (mul_nonneg ha hb),
        mul_nonneg (mul_nonneg ha ha) (mul_nonneg ha (le_of_lt hk)),
        mul_nonneg (mul_nonneg ha ha) (mul_nonneg hb hb),
        mul_nonneg (mul_nonneg ha ha) (mul_nonneg hb (le_of_lt hk)),
        mul_nonneg (mul_nonneg ha ha) (mul_nonneg (le_of_lt hk) (le_of_lt hk)),
        mul_nonneg ha (mul_nonneg (mul_nonneg hb hb) hb),
        mul_nonneg (mul_nonneg ha hb) (mul_nonneg hb (le_of_lt hk)),
        mul_nonneg (mul_nonneg ha hb) (mul_nonneg (le_of_lt hk) (le_of_lt hk)),
        mul_nonneg ha (mul_nonneg (le_of_lt hk) (mul_nonneg (le_of_lt hk) (le_of_lt hk))),
        mul_nonneg (mul_nonneg hb hb) (mul_nonneg hb (le_of_lt hk)),
        mul_nonneg (mul_nonneg hb hb) (mul_nonneg (le_of_lt hk) (le_of_lt hk)),
        mul_nonneg hb (mul_nonneg (le_of_lt hk) (mul_nonneg (le_of_lt hk) (le_of_lt hk)))]
  · -- Case j < i, j ≤ k: sub-split on i vs k
    rcases le_or_gt i k with hik_le | hik_gt
    · -- Sub-case j < i ≤ k: slack vars a = i-j > 0, b = k-i ≥ 0, base = j > 0
      rw [abs_of_nonpos (by linarith : i - k ≤ 0),
          abs_of_nonneg (by linarith : i - j ≥ 0),
          abs_of_nonpos (by linarith : j - k ≤ 0)]
      simp only [neg_sub]
      have ha : (0:ℝ) ≤ i - j := by linarith
      have hb : (0:ℝ) ≤ k - i := by linarith
      nlinarith [
        mul_nonneg (mul_nonneg ha ha) (mul_nonneg ha ha),
        mul_nonneg (mul_nonneg ha ha) (mul_nonneg ha hb),
        mul_nonneg (mul_nonneg ha ha) (mul_nonneg ha (le_of_lt hj)),
        mul_nonneg (mul_nonneg ha ha) (mul_nonneg hb hb),
        mul_nonneg (mul_nonneg ha ha) (mul_nonneg hb (le_of_lt hj)),
        mul_nonneg (mul_nonneg ha ha) (mul_nonneg (le_of_lt hj) (le_of_lt hj)),
        mul_nonneg (mul_nonneg ha hb) (mul_nonneg hb (le_of_lt hj)),
        mul_nonneg (mul_nonneg ha hb) (mul_nonneg (le_of_lt hj) (le_of_lt hj)),
        mul_nonneg ha (mul_nonneg (le_of_lt hj) (mul_nonneg (le_of_lt hj) (le_of_lt hj))),
        mul_nonneg (mul_nonneg hb hb) (mul_nonneg (le_of_lt hj) (le_of_lt hj)),
        mul_nonneg hb (mul_nonneg (le_of_lt hj) (mul_nonneg (le_of_lt hj) (le_of_lt hj)))]
    · -- Sub-case j ≤ k < i
      rw [abs_of_nonneg (by linarith : i - k ≥ 0),
          abs_of_nonneg (by linarith : i - j ≥ 0),
          abs_of_nonpos (by linarith : j - k ≤ 0)]
      simp only [neg_sub]
      have ha : (0:ℝ) ≤ k - j := by linarith
      have hb : (0:ℝ) ≤ i - k := by linarith
      nlinarith [
        mul_nonneg (mul_nonneg ha ha) (mul_nonneg ha ha),
        mul_nonneg (mul_nonneg ha ha) (mul_nonneg ha hb),
        mul_nonneg (mul_nonneg ha ha) (mul_nonneg ha (le_of_lt hj)),
        mul_nonneg (mul_nonneg ha ha) (mul_nonneg hb hb),
        mul_nonneg (mul_nonneg ha ha) (mul_nonneg hb (le_of_lt hj)),
        mul_nonneg (mul_nonneg ha ha) (mul_nonneg (le_of_lt hj) (le_of_lt hj)),
        mul_nonneg ha (mul_nonneg (mul_nonneg hb hb) hb),
        mul_nonneg (mul_nonneg ha hb) (mul_nonneg hb (le_of_lt hj)),
        mul_nonneg (mul_nonneg ha hb) (mul_nonneg (le_of_lt hj) (le_of_lt hj)),
        mul_nonneg ha (mul_nonneg (le_of_lt hj) (mul_nonneg (le_of_lt hj) (le_of_lt hj))),
        mul_nonneg (mul_nonneg hb hb) (mul_nonneg hb (le_of_lt hj)),
        mul_nonneg (mul_nonneg hb hb) (mul_nonneg (le_of_lt hj) (le_of_lt hj)),
        mul_nonneg hb (mul_nonneg (le_of_lt hj) (mul_nonneg (le_of_lt hj) (le_of_lt hj)))]
  · -- Case i > j, k < j (i.e., i > j > k)
    rw [abs_of_nonneg (by linarith : i - k ≥ 0),
        abs_of_nonneg (by linarith : i - j ≥ 0),
        abs_of_nonneg (by linarith : j - k ≥ 0)]
    have ha : (0:ℝ) ≤ j - k := by linarith
    have hb : (0:ℝ) ≤ i - j := by linarith
    nlinarith [
      mul_nonneg (mul_nonneg ha ha) (mul_nonneg ha ha),
      mul_nonneg (mul_nonneg ha ha) (mul_nonneg ha hb),
      mul_nonneg (mul_nonneg ha ha) (mul_nonneg ha (le_of_lt hk)),
      mul_nonneg (mul_nonneg ha ha) (mul_nonneg hb hb),
      mul_nonneg (mul_nonneg ha ha) (mul_nonneg hb (le_of_lt hk)),
      mul_nonneg (mul_nonneg ha ha) (mul_nonneg (le_of_lt hk) (le_of_lt hk)),
      mul_nonneg ha (mul_nonneg (mul_nonneg hb hb) hb),
      mul_nonneg (mul_nonneg ha hb) (mul_nonneg hb (le_of_lt hk)),
      mul_nonneg (mul_nonneg ha hb) (mul_nonneg (le_of_lt hk) (le_of_lt hk)),
      mul_nonneg ha (mul_nonneg (le_of_lt hk) (mul_nonneg (le_of_lt hk) (le_of_lt hk))),
      mul_nonneg (mul_nonneg hb hb) (mul_nonneg hb (le_of_lt hk)),
      mul_nonneg (mul_nonneg hb hb) (mul_nonneg (le_of_lt hk) (le_of_lt hk)),
      mul_nonneg hb (mul_nonneg (le_of_lt hk) (mul_nonneg (le_of_lt hk) (le_of_lt hk)))]

/-- Prop E.1(c): Asymmetry of the concrete quasi-metric (existential form).

    **Paper reference**: Appendix E, Proposition E.1 part (c).
    **Statement**: There exist `i, j > 0` with `i != j` such that
    `d(i, j) != d(j, i)`.
    **Note**: The universal statement "for ALL `i != j`, `d(i,j) != d(j,i)`"
    is false. Counterexample: for `i = 1`, `j = (1+eta)/(1-eta)`, we have
    `d(i,j) = d(j,i)`. The correct formulation is existential.
    **Proof strategy**: Witness `i = 1`, `j = 1 + 2*eta`. Compute both
    distances explicitly, clear denominators with `field_simp`, and derive
    a contradiction from `4*eta^3 = 0` (which contradicts `eta > 0`).
    **Key Mathlib4 API**: `field_simp`, `nlinarith`, `abs_neg`,
    `abs_of_pos`, `max_eq_right`, `max_eq_left`. -/
theorem qdist_asymmetric (η : ℝ) (hη : η > 0) :
    ∃ i j : ℝ, i > 0 ∧ j > 0 ∧ i ≠ j ∧
    concreteQDist η i j ≠ concreteQDist η j i := by
  -- Witness: i = 1, j = 1 + 2η.
  -- d(1, 1+2η) = 1·2η/(2+2η) + η·2η = η/(1+η) + 2η²
  -- d(1+2η, 1) = (1+2η)·2η/(2+2η) + 0 = (1+2η)·η/(1+η)
  -- Difference = 2η³/(1+η) > 0.
  refine ⟨1, 1 + 2 * η, one_pos, by linarith, by linarith, ?_⟩
  unfold concreteQDist
  have h2η_pos : 2 * η > 0 := by linarith
  -- Simplify absolute values.
  have h_abs1 : |1 - (1 + 2 * η)| = 2 * η := by
    rw [show 1 - (1 + 2 * η) = -(2 * η) from by ring, abs_neg, abs_of_pos h2η_pos]
  have h_abs2 : |(1 + 2 * η) - 1| = 2 * η := by
    rw [show (1 + 2 * η) - 1 = 2 * η from by ring, abs_of_pos h2η_pos]
  -- Simplify max terms.
  have h_max1 : max (0 : ℝ) ((1 + 2 * η) - 1) = 2 * η := by
    rw [show (1 + 2 * η) - 1 = 2 * η from by ring]
    exact max_eq_right (le_of_lt h2η_pos)
  have h_max2 : max (0 : ℝ) (1 - (1 + 2 * η)) = 0 := by
    rw [show 1 - (1 + 2 * η) = -(2 * η) from by ring]
    exact max_eq_left (by linarith)
  rw [h_abs1, h_abs2, h_max1, h_max2]
  -- Goal: 1*(2η)/(1+(1+2η)) + η*(2η) ≠ (1+2η)*(2η)/((1+2η)+1) + η*0
  -- Show ≠ by contradiction, clearing denominators via field_simp.
  intro h_eq
  have hd1 : (1 : ℝ) + (1 + 2 * η) ≠ 0 := by positivity
  have hd2 : (1 + 2 * η) + (1 : ℝ) ≠ 0 := by positivity
  -- Clear denominators in h_eq.
  have h_eq' := h_eq
  field_simp at h_eq'
  -- After field_simp, h_eq' should be a polynomial equation.
  -- The difference is 4η³ which must be 0, contradicting η > 0.
  nlinarith [sq_nonneg η, sq_nonneg (η * η)]

end IST

namespace IST

/-- **The constant K = 1 + η of the original paper is too small.** At η = 1/10
the states of norm 3, 2 and 1 need a quasi-triangle constant of about 1.1842,
above 1.1: d(3, 1) = 3/2, while d(3, 2) + d(2, 1) = 3/5 + 2/3. The paper now uses
K = 2 (`qdist_quasi_triangle`). Until v4.75 this counterexample was a comment;
it is now a theorem, so the record of the refuted claim is checked. -/
theorem qdist_triangle_fails_one_plus_eta :
    ¬ ∀ i j k : ℝ, 0 < i → 0 < j → 0 < k →
      concreteQDist (1 / 10) i k ≤ (1 + 1 / 10) * (concreteQDist (1 / 10) i j +
        concreteQDist (1 / 10) j k) := by
  intro h
  have h1 := h 3 2 1 (by norm_num) (by norm_num) (by norm_num)
  unfold concreteQDist at h1
  norm_num [abs_of_pos, max_eq_left, max_eq_right] at h1

end IST

-- Verification: no sorry in this file
#check @IST.concreteQDist                    -- Type confirmed
#check @IST.qdist_pos_def                    -- Type confirmed
#check @IST.qdist_quasi_triangle             -- Type confirmed
#check @IST.qdist_asymmetric                 -- Type confirmed
