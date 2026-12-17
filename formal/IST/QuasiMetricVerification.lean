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

/-- The cleared form of the quasi-triangle inequality with constant two for the
symmetric part of Equation (4), from the four triangle inequalities that bind. -/
theorem symm_part_quasi_triangle_cleared {a b c X Y Z : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hX1 : a - b ≤ X) (hX2 : b - a ≤ X) (hY1 : b - c ≤ Y) (hY2 : c - b ≤ Y)
    (hZXY : Z ≤ X + Y) (hZac : Z ≤ a + c) :
    a * Z * (a + b) * (b + c) ≤ 2 * a * X * (a + c) * (b + c) + 2 * b * Y * (a + b) * (a + c) := by
  have hX0 : 0 ≤ X := by linarith
  have hY0 : 0 ≤ Y := by linarith
  have hab : 0 < a + b := by linarith
  have hbc : 0 < b + c := by linarith
  have hac : 0 < a + c := by linarith
  have hP : 0 < a * (a + b) * (b + c) := by positivity
  have hZ1 : 0 ≤ (X + Y - Z) * (a * (a + b) * (b + c)) := mul_nonneg (by linarith) hP.le
  have hZ2 : 0 ≤ (a + c - Z) * (a * (a + b) * (b + c)) := mul_nonneg (by linarith) hP.le
  by_cases hB : a + 2 * c < b
  · -- the middle state has the largest norm by a margin
    have h1 : 0 ≤ X * (2 * a * (a + c) * (b + c)) := mul_nonneg hX0 (by positivity)
    have h2 : 0 ≤ (Y - (b - c)) * (2 * b * (a + b) * (a + c)) :=
      mul_nonneg (by linarith) (by positivity)
    have h3 : 0 ≤ (a + b) * (a + c) * (2 * b * (b - c) - a * (b + c)) := by
      apply mul_nonneg (by positivity)
      nlinarith [mul_pos hb hc, mul_pos ha hc, mul_pos ha hb]
    nlinarith [h1, h2, h3, hZ2]
  · push_neg at hB
    by_cases hA : a * c ≤ b * (a + 2 * c)
    · -- both coefficients of the triangle inequality are dominated
      have h1 : 0 ≤ X * (a * (b + c) * (a + 2 * c - b)) :=
        mul_nonneg hX0 (mul_nonneg (by positivity) (by linarith))
      have h2 : 0 ≤ Y * ((a + b) * (b * (a + 2 * c) - a * c)) :=
        mul_nonneg hY0 (mul_nonneg hab.le (by linarith))
      nlinarith [h1, h2, hZ1]
    · -- the middle state has the smallest norm by a margin
      push_neg at hA
      have hba : b < a := by
        by_contra h
        push_neg at h
        nlinarith [mul_pos ha hc, mul_pos hb hc]
      have hbc' : b < c := by
        by_contra h
        push_neg at h
        nlinarith [mul_pos ha hc, mul_pos ha hb]
      by_cases hS : a + c ≤ X + Y
      · have hK : 0 ≤ a * c - b ^ 2 := by nlinarith [mul_pos ha hc]
        have h1 : 0 ≤ (X + Y - (a + c)) * (2 * b * (a + b) * (a + c)) :=
          mul_nonneg (by linarith) (by positivity)
        have h2 : 0 ≤ (X - (a - b)) * (2 * (a * c - b ^ 2) * (a + c)) :=
          mul_nonneg (by linarith) (mul_nonneg (by linarith) hac.le)
        have h3 : 0 ≤ (a + c) * ((b + c) * (a ^ 2 - a * b + 2 * b ^ 2)) := by
          apply mul_nonneg hac.le
          apply mul_nonneg hbc.le
          nlinarith [sq_nonneg (a - b), sq_nonneg b]
        nlinarith [h1, h2, h3, hZ2]
      · push_neg at hS
        have hK : 0 ≤ a * c - a * b - 2 * b * c := by linarith
        have hL : 0 ≤ a * (b + c) * (a + 2 * c - b) + (a + b) * (a * c - a * b - 2 * b * c) :=
          add_nonneg (mul_nonneg (by positivity) (by linarith)) (mul_nonneg hab.le hK)
        have h1 : 0 ≤ (a + c - X - Y) * ((a + b) * (a * c - a * b - 2 * b * c)) :=
          mul_nonneg (by linarith) (mul_nonneg hab.le hK)
        have h2 : 0 ≤ (X - (a - b)) * (a * (b + c) * (a + 2 * c - b) +
            (a + b) * (a * c - a * b - 2 * b * c)) := mul_nonneg (by linarith) hL
        have h3 : 0 ≤ (b + c) * (a ^ 2 * (a - b) + 2 * a * b ^ 2 + a * c * (a - b) + 2 * b ^ 2 * c) := by
          apply mul_nonneg hbc.le
          have : 0 < a - b := by linarith
          positivity
        nlinarith [h1, h2, h3, hZ1]

/-- **Proposition E.1(b), divided form.** The symmetric part of Equation (4)
satisfies the quasi-triangle inequality with constant two whenever the six
quantities satisfy the triangle inequalities that bind. -/
theorem symm_part_quasi_triangle_metric {a b c X Y Z : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hX : |a - b| ≤ X) (hY : |b - c| ≤ Y) (hZXY : Z ≤ X + Y) (hZac : Z ≤ a + c) :
    a * Z / (a + c) ≤ 2 * (a * X / (a + b) + b * Y / (b + c)) := by
  have hX1 : a - b ≤ X := le_trans (le_abs_self _) hX
  have hX2 : b - a ≤ X := le_trans (by rw [abs_sub_comm]; exact le_abs_self (b - a)) hX
  have hY1 : b - c ≤ Y := le_trans (le_abs_self _) hY
  have hY2 : c - b ≤ Y := le_trans (by rw [abs_sub_comm]; exact le_abs_self (c - b)) hY
  have key := symm_part_quasi_triangle_cleared ha hb hc hX1 hX2 hY1 hY2 hZXY hZac
  have hab : 0 < a + b := by linarith
  have hbc : 0 < b + c := by linarith
  have hac : 0 < a + c := by linarith
  have e : 2 * (a * X / (a + b) + b * Y / (b + c)) - a * Z / (a + c) =
      (2 * a * X * (a + c) * (b + c) + 2 * b * Y * (a + b) * (a + c) -
        a * Z * (a + b) * (b + c)) / ((a + b) * (b + c) * (a + c)) := by
    field_simp
  have hq : 0 ≤ (2 * a * X * (a + c) * (b + c) + 2 * b * Y * (a + b) * (a + c) -
        a * Z * (a + b) * (b + c)) / ((a + b) * (b + c) * (a + c)) :=
    div_nonneg (by linarith) (by positivity)
  linarith

/-- The realisation of Equation (4) on a normed additive group, in which the
cone of Axiom I.1 sits: the gauge is the norm, and the subtraction is taken in
the ambient space. -/
noncomputable def qdistNormed {E : Type*} [NormedAddCommGroup E] (η : ℝ) (i j : E) : ℝ :=
  ‖i‖ * ‖i - j‖ / (‖i‖ + ‖j‖) + η * max 0 (‖j‖ - ‖i‖)

/-- **Proposition E.1(b) in every normed ambient space.** The realisation of
Equation (4) satisfies the quasi-triangle inequality with constant two for
every non-negative asymmetry parameter and any three non-zero states of any
normed ambient space, not only on the positive reals. The asymmetric term
satisfies the triangle inequality with constant one; the symmetric term is
`symm_part_quasi_triangle_metric`. -/
theorem qdistNormed_quasi_triangle {E : Type*} [NormedAddCommGroup E] {η : ℝ}
    (hη : 0 ≤ η) {i j k : E} (hi : i ≠ 0) (hj : j ≠ 0) (hk : k ≠ 0) :
    qdistNormed η i k ≤ 2 * (qdistNormed η i j + qdistNormed η j k) := by
  have ha : 0 < ‖i‖ := norm_pos_iff.mpr hi
  have hb : 0 < ‖j‖ := norm_pos_iff.mpr hj
  have hc : 0 < ‖k‖ := norm_pos_iff.mpr hk
  have hs := symm_part_quasi_triangle_metric ha hb hc (abs_norm_sub_norm_le i j)
    (abs_norm_sub_norm_le j k) (norm_sub_le_norm_sub_add_norm_sub i j k) (norm_sub_le i k)
  have hm : max 0 (‖k‖ - ‖i‖) ≤ max 0 (‖j‖ - ‖i‖) + max 0 (‖k‖ - ‖j‖) := by
    rcases le_total 0 (‖k‖ - ‖i‖) with h | h
    · rw [max_eq_right h]
      have h1 := le_max_right 0 (‖j‖ - ‖i‖)
      have h2 := le_max_right 0 (‖k‖ - ‖j‖)
      linarith
    · rw [max_eq_left h]
      exact add_nonneg (le_max_left _ _) (le_max_left _ _)
  have ha2 : 0 ≤ η * max 0 (‖j‖ - ‖i‖) := mul_nonneg hη (le_max_left _ _)
  have ha3 : 0 ≤ η * max 0 (‖k‖ - ‖j‖) := mul_nonneg hη (le_max_left _ _)
  have hma : η * max 0 (‖k‖ - ‖i‖) ≤ η * max 0 (‖j‖ - ‖i‖) + η * max 0 (‖k‖ - ‖j‖) := by
    rw [← mul_add]; exact mul_le_mul_of_nonneg_left hm hη
  unfold qdistNormed
  linarith

/-- **Axiom I.3 in the scalar model, as restated in v4.76.** A forward Cauchy
sequence of the scalar quasi-metric whose values lie in a band `[m, M]` with
`m > 0` converges, in that quasi-metric, to a point of the band. The band is
what the restated axiom requires: without the lower bound the sequence
`1 / (n + 1)` is forward Cauchy and has no limit among the positive reals. -/
theorem concreteQDist_forward_complete_on_band {η : ℝ} (hη : 0 ≤ η)
    {m M : ℝ} (hm : 0 < m) (x : ℕ → ℝ) (hx : ∀ n, m ≤ x n ∧ x n ≤ M)
    (hcauchy : ∀ ε > 0, ∃ N : ℕ, ∀ n k : ℕ, n > N → k > n →
      concreteQDist η (x n) (x k) < ε) :
    ∃ L, m ≤ L ∧ L ≤ M ∧ ∀ ε > 0, ∃ N : ℕ, ∀ n > N, concreteQDist η (x n) L < ε := by
  have hpos : ∀ n, 0 < x n := fun n => lt_of_lt_of_le hm (hx n).1
  have hMpos : 0 < M := lt_of_lt_of_le hm (le_trans (hx 0).1 (hx 0).2)
  -- the symmetric part controls the standard distance on the band
  have hlow : ∀ n k, m / (2 * M) * |x n - x k| ≤ concreteQDist η (x n) (x k) := by
    intro n k
    have h1 : 0 < x n + x k := add_pos (hpos n) (hpos k)
    have h2 : x n + x k ≤ 2 * M := by linarith [(hx n).2, (hx k).2]
    have h3 : m / (2 * M) ≤ x n / (x n + x k) := by
      rw [div_le_div_iff₀ (by positivity) h1]
      nlinarith [(hx n).1, abs_nonneg (x n - x k), hm]
    have h4 : 0 ≤ η * max 0 (x k - x n) := mul_nonneg hη (le_max_left _ _)
    have h5 : x n / (x n + x k) * |x n - x k| = x n * |x n - x k| / (x n + x k) := by ring
    unfold concreteQDist
    nlinarith [mul_le_mul_of_nonneg_right h3 (abs_nonneg (x n - x k))]
  have hc : CauchySeq x := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := hcauchy (m / (2 * M) * ε) (by positivity)
    refine ⟨N + 1, fun p hp q hq => ?_⟩
    rw [Real.dist_eq]
    have hk : 0 < m / (2 * M) := by positivity
    rcases lt_trichotomy p q with h | h | h
    · have := lt_of_le_of_lt (hlow p q) (hN p q (by omega) h)
      exact lt_of_mul_lt_mul_left this hk.le
    · subst h; simpa using hε
    · have := lt_of_le_of_lt (hlow q p) (hN q p (by omega) h)
      rw [abs_sub_comm]
      exact lt_of_mul_lt_mul_left this hk.le
  obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete hc
  have hLmem : L ∈ Set.Icc m M :=
    isClosed_Icc.mem_of_tendsto hL (Filter.Eventually.of_forall fun n => hx n)
  refine ⟨L, hLmem.1, hLmem.2, fun ε hε => ?_⟩
  have hδ : 0 < ε / (1 + η) := by positivity
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hL (ε / (1 + η)) hδ
  refine ⟨N, fun n hn => ?_⟩
  have hd := hN n (le_of_lt hn)
  rw [Real.dist_eq] at hd
  have hLpos : 0 < L := lt_of_lt_of_le hm hLmem.1
  have hfrac : x n * |x n - L| / (x n + L) ≤ |x n - L| := by
    rw [div_le_iff₀ (add_pos (hpos n) hLpos)]
    nlinarith [abs_nonneg (x n - L), hpos n, hLpos]
  have hmax : max 0 (L - x n) ≤ |x n - L| := by
    rw [abs_sub_comm]
    exact max_le (abs_nonneg _) (le_abs_self _)
  have hlt : (1 + η) * |x n - L| < ε := by
    have := mul_lt_mul_of_pos_left hd (by linarith : (0:ℝ) < 1 + η)
    rwa [mul_div_cancel₀ _ (by linarith : (1 + η) ≠ 0)] at this
  unfold concreteQDist
  nlinarith [mul_le_mul_of_nonneg_left hmax hη]

/-- Axiom I.3 as stated until v4.75 fails in the scalar model: the sequence
`1 / (n + 2)` lies in `(0, 1]`, is forward Cauchy for the scalar quasi-metric,
and converges in that quasi-metric to no positive real. The asymmetry parameter
must be positive: with `η = 0` the sequence converges in the quasi-metric to
every positive real, since the symmetric part tends to zero with the first
argument. -/
theorem concreteQDist_bounded_forward_cauchy_no_positive_limit {η : ℝ} (hη : 0 < η) :
    (∀ n : ℕ, 0 < 1 / ((n : ℝ) + 2) ∧ 1 / ((n : ℝ) + 2) ≤ 1) ∧
    (∀ ε > 0, ∃ N : ℕ, ∀ n k : ℕ, n > N → k > n →
      concreteQDist η (1 / ((n : ℝ) + 2)) (1 / ((k : ℝ) + 2)) < ε) ∧
    ¬ ∃ L > 0, ∀ ε > 0, ∃ N : ℕ, ∀ n > N,
      concreteQDist η (1 / ((n : ℝ) + 2)) L < ε := by
  refine ⟨fun n => ⟨by positivity, ?_⟩, ?_, ?_⟩
  · rw [div_le_one (by positivity)]
    linarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n)]
  · intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
    refine ⟨N, fun n k hn hk => ?_⟩
    have hnk : (n : ℝ) < k := by exact_mod_cast hk
    have hNn : (N : ℝ) < n := by exact_mod_cast hn
    have ha : 0 < 1 / ((n : ℝ) + 2) := by positivity
    have hb : 0 < 1 / ((k : ℝ) + 2) := by positivity
    have hba : 1 / ((k : ℝ) + 2) < 1 / ((n : ℝ) + 2) :=
      one_div_lt_one_div_of_lt (by positivity) (by linarith)
    have hfrac : 1 / ((n : ℝ) + 2) * |1 / ((n : ℝ) + 2) - 1 / ((k : ℝ) + 2)| /
        (1 / ((n : ℝ) + 2) + 1 / ((k : ℝ) + 2)) ≤ 1 / ((n : ℝ) + 2) := by
      rw [div_le_iff₀ (by linarith), abs_of_pos (by linarith)]
      nlinarith
    have hmax : max 0 (1 / ((k : ℝ) + 2) - 1 / ((n : ℝ) + 2)) = 0 := max_eq_left (by linarith)
    have haε : 1 / ((n : ℝ) + 2) < ε := (one_div_lt (by positivity) hε).mpr (by linarith)
    unfold concreteQDist
    rw [hmax, mul_zero, add_zero]
    linarith
  · rintro ⟨L, hL, h⟩
    obtain ⟨N, hN⟩ := h (η * L / 2) (by positivity)
    obtain ⟨M, hM⟩ := exists_nat_gt (2 / L)
    have hn := hN (max N M + 1) (by omega)
    have hMn : (M : ℝ) < ((max N M + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : M < max N M + 1)
    have hML : 2 < M * L := (div_lt_iff₀ hL).mp hM
    have hsmall : 1 / (((max N M + 1 : ℕ) : ℝ) + 2) < L / 2 := by
      rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    have hsym : 0 ≤ 1 / (((max N M + 1 : ℕ) : ℝ) + 2) *
        |1 / (((max N M + 1 : ℕ) : ℝ) + 2) - L| / (1 / (((max N M + 1 : ℕ) : ℝ) + 2) + L) := by
      positivity
    have hmax : L - 1 / (((max N M + 1 : ℕ) : ℝ) + 2) ≤
        max 0 (L - 1 / (((max N M + 1 : ℕ) : ℝ) + 2)) := le_max_right _ _
    unfold concreteQDist at hn
    nlinarith [mul_le_mul_of_nonneg_left hmax hη.le, mul_pos hη (sub_pos.mpr hsmall)]

end IST

-- Verification: no sorry in this file
#check @IST.concreteQDist                    -- Type confirmed
#check @IST.qdist_pos_def                    -- Type confirmed
#check @IST.qdist_quasi_triangle             -- Type confirmed
#check @IST.qdist_asymmetric                 -- Type confirmed
#check @IST.symm_part_quasi_triangle_cleared   -- Type confirmed
#check @IST.symm_part_quasi_triangle_metric    -- Type confirmed
#check @IST.qdistNormed_quasi_triangle         -- Type confirmed
#check @IST.concreteQDist_forward_complete_on_band  -- Type confirmed
#check @IST.concreteQDist_bounded_forward_cauchy_no_positive_limit  -- Type confirmed
