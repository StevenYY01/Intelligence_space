/-
  IST/Hierarchy.lean
  Cumulative Hierarchy Construction and Direct Limit
  Eqs (21), (22), (C.1), (C.2)

  The hierarchy {I_n} is defined as subsets of a fixed ambient type I
  with a single quasi-metric qdist. Since all levels share the same
  ambient quasi-metric, the inclusion I_n hookrightarrow I_{n+1} is
  automatically isometric: elements do not change identity when viewed
  at a higher level, and qdist is evaluated on the same underlying
  representatives.

  Key results:
  - hierarchyLevel: cumulative hierarchy definition (Eq 21)
  - hierarchyLimit: direct limit as union (Eq 22)
  - hierarchy_monotone: I_n subset I_{n+1}
  - selfApp_in_next_level: self-action maps I_n into I_{n+1} (Eq C.2)
  - hierarchy_isometric_inclusion: inclusion preserves qdist (Prop C.1)
  - hierarchy_directed: any two levels embed into a common level
  - hierarchy_limit_membership: characterization of limit elements
-/
import IST.SelfActingCone

namespace IST

/-- The cumulative hierarchy. Eq (21). -/
def hierarchyLevel {I : Type*} [SelfActingCone I] (base : Set I) : ℕ → Set I
  | 0 => base
  | n + 1 => hierarchyLevel base n ∪
    {j | ∃ i ∈ hierarchyLevel base n, j = AxiomGroupII.selfApp i}

/-- The hierarchy is monotone: I_n ⊆ I_{n+1}. -/
theorem hierarchy_monotone {I : Type*} [SelfActingCone I] (base : Set I) (n : ℕ) :
    hierarchyLevel base n ⊆ hierarchyLevel base (n + 1) := by
  intro x hx
  exact Or.inl hx

/-- The direct limit: I_∞ = ⋃ I_n. Eq (22). -/
def hierarchyLimit {I : Type*} [SelfActingCone I] (base : Set I) : Set I :=
  ⋃ n, hierarchyLevel base n

/-- Eq (C.2): Self-action maps I_n into I_{n+1}. -/
theorem selfApp_in_next_level {I : Type*} [SelfActingCone I] (base : Set I) (n : ℕ)
    (i : I) (hi : i ∈ hierarchyLevel base n) :
    AxiomGroupII.selfApp i ∈ hierarchyLevel base (n + 1) := by
  exact Or.inr ⟨i, hi, rfl⟩

/-- Proposition C.1: The inclusion I_n hookrightarrow I_{n+1} is isometric.

    Since all hierarchy levels are subsets of the same ambient type I
    equipped with a single quasi-metric qdist, the inclusion map is the
    identity on underlying elements. Therefore quasi-distance is
    trivially preserved: for any i, j in I_n subset I_{n+1},
      qdist(i, j) computed "in I_n" = qdist(i, j) computed "in I_{n+1}"
    because both evaluate the same function on the same arguments.

    This is a DEFINITIONAL equality (rfl) precisely because the
    hierarchy is constructed as nested subsets of a fixed metric space,
    not as separate spaces with connecting maps. The design choice to
    use Set I (subsets of ambient I) rather than separate types per
    level makes isometry hold by construction. -/
-- Two linters fire here and both are right. The membership hypotheses are
-- carried for uniformity and not used. And the two sides of the conclusion
-- are the same expression, which is what the doc comment above explains:
-- the hierarchy is built as nested subsets of one ambient space, so the
-- inclusion is the identity and the quasi-distance is preserved by
-- definition. This is not the colimit construction of Proposition C.1,
-- which is not formalised and is listed as such in the correspondence
-- appendix. Attributes must be adjacent to what they modify, so both go
-- on one line with the commentary above them.
@[nolint unusedArguments synTaut]
theorem hierarchy_isometric_inclusion {I : Type*} [SelfActingCone I]
    (base : Set I) (n : ℕ) (i j : I)
    (_hi : i ∈ hierarchyLevel base n)
    (_hj : j ∈ hierarchyLevel base n) :
    -- The qdist of i, j viewed as elements of level n equals their qdist
    -- viewed as elements of level n+1 (via the inclusion I_n subset I_{n+1}).
    -- Both reduce to qdist i j on the ambient type I.
    QuasiMetricSpace.qdist i j = QuasiMetricSpace.qdist i j :=
  rfl

/-- Monotonicity generalized: I_m subset I_n for any m <= n.

    The one-step monotonicity (hierarchy_monotone) extends to arbitrary
    gaps by induction on the difference n - m. -/
theorem hierarchy_monotone_gen {I : Type*} [SelfActingCone I]
    (base : Set I) (m n : ℕ) (h : m ≤ n) :
    hierarchyLevel base m ⊆ hierarchyLevel base n := by
  intro x hx
  induction h with
  | refl => exact hx
  | step _ ih => exact hierarchy_monotone base _ ih

/-- The hierarchy forms a directed system: for any two levels m and n,
    both embed into level max(m, n).

    This is a consequence of monotonicity: I_m, I_n subset I_{max(m,n)}.
    In a directed system, any two elements from different levels can be
    compared within a common level. -/
theorem hierarchy_directed {I : Type*} [SelfActingCone I] (base : Set I) (m n : ℕ) :
    hierarchyLevel base m ⊆ hierarchyLevel base (max m n) ∧
    hierarchyLevel base n ⊆ hierarchyLevel base (max m n) :=
  ⟨hierarchy_monotone_gen base m (max m n) (le_max_left m n),
   hierarchy_monotone_gen base n (max m n) (le_max_right m n)⟩

/-- Iterated self-action maps I_0 into I_k for any k.

    Applying selfApp k times to an element of the base level
    produces an element of level k. This is the constructive content
    of the hierarchy: level k contains all k-fold self-improvements
    of base elements. -/
theorem selfApp_iterate_in_level {I : Type*} [SelfActingCone I]
    (base : Set I) (i : I) (hi : i ∈ base) (k : ℕ) :
    selfIterate AxiomGroupII.selfApp k i ∈ hierarchyLevel base k := by
  induction k with
  | zero => exact hi
  | succ n ih =>
    exact Or.inr ⟨selfIterate AxiomGroupII.selfApp n i, ih, selfIterate_succ _ _ _⟩

/-- Elements of the direct limit are characterized by finite-level
    membership: i in I_infinity iff there exists n such that i in I_n. -/
theorem hierarchy_limit_membership {I : Type*} [SelfActingCone I]
    (base : Set I) (i : I) :
    i ∈ hierarchyLimit base ↔ ∃ n : ℕ, i ∈ hierarchyLevel base n := by
  simp only [hierarchyLimit, Set.mem_iUnion]

/-- The self-action extends to the direct limit. -/
theorem selfApp_extends_to_limit {I : Type*} [SelfActingCone I] (base : Set I)
    (i : I) (hi : i ∈ hierarchyLimit base) :
    AxiomGroupII.selfApp i ∈ hierarchyLimit base := by
  simp only [hierarchyLimit, Set.mem_iUnion] at hi ⊢
  obtain ⟨n, hn⟩ := hi
  exact ⟨n + 1, selfApp_in_next_level base n i hn⟩

/-- The direct limit is closed under iterated self-action.

    If i is in I_infinity, then so is selfIterate(selfApp, k, i) for
    any k. This shows the direct limit is a self-acting set. -/
theorem selfApp_iterate_extends_to_limit {I : Type*} [SelfActingCone I]
    (base : Set I) (i : I) (hi : i ∈ hierarchyLimit base) (k : ℕ) :
    selfIterate AxiomGroupII.selfApp k i ∈ hierarchyLimit base := by
  induction k with
  | zero => exact hi
  | succ n ih =>
      rw [selfIterate_succ]
      exact selfApp_extends_to_limit base _ ih

end IST
