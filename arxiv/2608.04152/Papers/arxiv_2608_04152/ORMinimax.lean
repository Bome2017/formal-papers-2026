module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daiki Suruga, "Zero-error expectation
   equals amortized query complexity", arXiv:2608.04152, https://arxiv.org/abs/2608.04152.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_04152.UpperBounds
import Mathlib.Analysis.Convex.Function
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Sion

/-!
# One-Sided OR Composition: Definitions, Minimax Identity, and Embedding Lower Bound
(`arXiv:2608.04152`, Section 7.1–7.2)

Formalization of the definitions, one-sided minimax identity (`lem:one-sided-minimax`), and exact
coordinate-embedding lower bound (`prop:or-embedding-lower-bound`) from Section 7
(`OR_composition.tex`) of Daiki Suruga, *Zero-error expectation equals amortized query complexity*
(`arXiv:2608.04152`).

## Main definitions

* `zeroInputs`, `oneInputs`, `orComp`: zero-inputs `X₀ = f⁻¹(0)`, one-inputs `X₁ = f⁻¹(1)`,
  and the `n`-fold OR composition `OR_n ∘ f`.
* `falsePosProb`, `falseNegProb`, `ValidOneSided`: one-sided error algorithms `A ∈ 𝔄_ε(f)`
  with zero false-positive probability on `X₀` and false-negative probability at most `ε` on `X₁`.
* `zeroInputComplexity` (`c_ε(f)`), `expOneSidedComplexity` (`R̄_{FP=0, FN≤ε}`),
  `worstOneSidedComplexity` (`R_{FP=0, FN≤ε}`).

## Main results

* `zeroInputComplexity_eq_sInf_dist` (Definition `def:zero-input-query-complexity`).
* `exists_oneSided_saddlePoint`, `zeroInputComplexity_eq_sup_inf` (Lemma `lem:one-sided-minimax`).
* `mul_zeroInputComplexity_le_expOneSided`, `mul_zeroInputComplexity_le_worstOneSided`
  (Proposition `prop:or-embedding-lower-bound`).
-/

public section

namespace Papers.arxiv_2608_04152

open Cslib Convexity Filter Topology Finset
open scoped BigOperators

/-! ### Definitions for one-sided OR composition (`OR_composition.tex:8-62`) -/

section ORDefs

variable {ι : Type*}

/-- The set of zero-inputs `X₀ = {x ∈ X | f x = false}` of a Boolean partial function `f` on `X`. -/
@[expose] def zeroInputs (f : (ι → Bool) → Bool) (X : Set (ι → Bool)) : Set (ι → Bool) :=
  {x ∈ X | f x = false}

/-- The set of one-inputs `X₁ = {x ∈ X | f x = true}` of a Boolean partial function `f` on `X`. -/
@[expose] def oneInputs (f : (ι → Bool) → Bool) (X : Set (ι → Bool)) : Set (ι → Bool) :=
  {x ∈ X | f x = true}

/-- The `n`-fold OR composition `(OR_n ∘ f)(x₁, ..., xₙ) = ⋁_{i=1}^n f(xᵢ)`. -/
@[expose] def orComp (f : (ι → Bool) → Bool) (n : ℕ) (y : Fin n × ι → Bool) : Bool :=
  decide (∃ i : Fin n, f (block y i) = true)

/-- Characterization of `orComp f n y = true`. -/
theorem orComp_eq_true_iff (f : (ι → Bool) → Bool) (n : ℕ) (y : Fin n × ι → Bool) :
    orComp f n y = true ↔ ∃ i : Fin n, f (block y i) = true := by
  simp [orComp]

/-- Characterization of `orComp f n y = false`. -/
theorem orComp_eq_false_iff (f : (ι → Bool) → Bool) (n : ℕ) (y : Fin n × ι → Bool) :
    orComp f n y = false ↔ ∀ i : Fin n, f (block y i) = false := by
  simp [orComp]

/-- False-positive probability `Pr[A(x) = true]`. -/
noncomputable def falsePosProb (A : RandomizedDecisionTree ι Bool) (x : ι → Bool) : ℝ :=
  A.weights.sum fun t w ↦ w * if t.eval x = true then 1 else 0

/-- False-negative probability `Pr[A(x) = false]`. -/
noncomputable def falseNegProb (A : RandomizedDecisionTree ι Bool) (x : ι → Bool) : ℝ :=
  A.weights.sum fun t w ↦ w * if t.eval x = false then 1 else 0

/-- Sum formula for `falsePosProb`. -/
theorem falsePosProb_eq_sum (A : RandomizedDecisionTree ι Bool) (x : ι → Bool) :
    falsePosProb A x = A.weights.sum fun t w ↦ w * if t.eval x = true then 1 else 0 := by
  unfold falsePosProb; rfl

/-- Sum formula for `falseNegProb`. -/
theorem falseNegProb_eq_sum (A : RandomizedDecisionTree ι Bool) (x : ι → Bool) :
    falseNegProb A x = A.weights.sum fun t w ↦ w * if t.eval x = false then 1 else 0 := by
  unfold falseNegProb; rfl

/-- Nonnegativity of `falsePosProb`. -/
theorem falsePosProb_nonneg (A : RandomizedDecisionTree ι Bool) (x : ι → Bool) :
    0 ≤ falsePosProb A x := by
  rw [falsePosProb_eq_sum]
  exact Finset.sum_nonneg fun t _ ↦
    mul_nonneg (A.weights_nonneg t) (by split_ifs <;> norm_num)

/-- Nonnegativity of `falseNegProb`. -/
theorem falseNegProb_nonneg (A : RandomizedDecisionTree ι Bool) (x : ι → Bool) :
    0 ≤ falseNegProb A x := by
  rw [falseNegProb_eq_sum]
  exact Finset.sum_nonneg fun t _ ↦
    mul_nonneg (A.weights_nonneg t) (by split_ifs <;> norm_num)

/-- `falsePosProb A x = 0` iff every tree in `A`'s support evaluates to `false` on `x`. -/
theorem falsePosProb_eq_zero_iff (A : RandomizedDecisionTree ι Bool) (x : ι → Bool) :
    falsePosProb A x = 0 ↔ ∀ t ∈ A.weights.support, t.eval x = false := by
  rw [falsePosProb_eq_sum, Finsupp.sum, Finset.sum_eq_zero_iff_of_nonneg fun t _ ↦
    mul_nonneg (A.weights_nonneg t) (by split_ifs <;> norm_num)]
  refine forall₂_congr fun t ht ↦ ?_
  have hw : A.weights t ≠ 0 := Finsupp.mem_support_iff.mp ht
  cases h : t.eval x <;> simp [hw]

/-- `falsePosProb` of a mixture `simplexMix`. -/
theorem falsePosProb_simplexMix (A B : RandomizedDecisionTree ι Bool) {lam : ℝ}
    (h0 : 0 ≤ lam) (h1 : lam ≤ 1) (x : ι → Bool) :
    falsePosProb (simplexMix A B h0 h1) x =
      lam * falsePosProb A x + (1 - lam) * falsePosProb B x := by
  rw [falsePosProb_eq_sum, sum_weights_simplexMix, falsePosProb_eq_sum, falsePosProb_eq_sum]

/-- `falseNegProb` of a mixture `simplexMix`. -/
theorem falseNegProb_simplexMix (A B : RandomizedDecisionTree ι Bool) {lam : ℝ}
    (h0 : 0 ≤ lam) (h1 : lam ≤ 1) (x : ι → Bool) :
    falseNegProb (simplexMix A B h0 h1) x =
      lam * falseNegProb A x + (1 - lam) * falseNegProb B x := by
  rw [falseNegProb_eq_sum, sum_weights_simplexMix, falseNegProb_eq_sum, falseNegProb_eq_sum]

/-- One-sided error admissibility `A ∈ 𝔄_ε(f)`: zero false-positive error on `X₀` and
false-negative error at most `ε` on `X₁`. -/
@[expose] def ValidOneSided (A : RandomizedDecisionTree ι Bool) (f : (ι → Bool) → Bool)
    (X : Set (ι → Bool)) (ε : ℝ) : Prop :=
  (∀ x ∈ zeroInputs f X, falsePosProb A x = 0) ∧
    (∀ x ∈ oneInputs f X, falseNegProb A x ≤ ε)

/-- **Definition (`def:zero-input-query-complexity`, `OR_composition.tex:31-48`):**
zero-input expected query complexity `c_ε(f) = inf_{A ∈ 𝔄_ε(f)} max_{x ∈ X₀} E_R[|A_R(x)|]`. -/
noncomputable def zeroInputComplexity (f : (ι → Bool) → Bool) (X : Set (ι → Bool)) (ε : ℝ) : ℝ :=
  sInf {c : ℝ | ∃ A : RandomizedDecisionTree ι Bool,
    ValidOneSided A f X ε ∧ ∀ x ∈ zeroInputs f X, A.expectedCost x ≤ c}

/-- Expected one-sided query complexity `R̄_{FP=0, FN≤ε}(f)` over all inputs in `X`. -/
noncomputable def expOneSidedComplexity (f : (ι → Bool) → Bool) (X : Set (ι → Bool))
    (ε : ℝ) : ℝ :=
  sInf {c : ℝ | ∃ A : RandomizedDecisionTree ι Bool,
    ValidOneSided A f X ε ∧ ∀ x ∈ X, A.expectedCost x ≤ c}

/-- Worst-case one-sided query complexity `R_{FP=0, FN≤ε}(f)` over all inputs in `X`. -/
noncomputable def worstOneSidedComplexity (f : (ι → Bool) → Bool) (X : Set (ι → Bool))
    (ε : ℝ) : ℕ :=
  sInf {d : ℕ | ∃ A : RandomizedDecisionTree ι Bool,
    ValidOneSided A f X ε ∧ ∀ t ∈ A.weights.support, ∀ x ∈ X, t.cost x ≤ d}

/-- Exact deterministic tree of depth at most `Fintype.card ι` computing `f` on every input. -/
theorem exists_det_exact_bool [Fintype ι] (f : (ι → Bool) → Bool) :
    ∃ t : DecisionTree ι Bool, (∀ x : ι → Bool, t.eval x = f x) ∧ t.depth ≤ Fintype.card ι := by
  have htot : TotalOn (fun x b ↦ b = f x) Set.univ := fun x _ ↦ ⟨f x, rfl⟩
  obtain ⟨t, ht, hd⟩ := exists_det_zero_error Set.univ_nonempty htot
  exact ⟨t, fun x ↦ ht x (Set.mem_univ x), hd⟩

/-- A deterministic tree computing `f` on `X` gives a valid one-sided algorithm for `ε ≥ 0`. -/
theorem validOneSided_single_exact {t : DecisionTree ι Bool} {f : (ι → Bool) → Bool}
    {X : Set (ι → Bool)} (ht : ∀ x ∈ X, t.eval x = f x) {ε : ℝ} (hε : 0 ≤ ε) :
    ValidOneSided (StdSimplex.single t) f X ε := by
  constructor
  · intro x hx
    rw [falsePosProb_eq_zero_iff]
    intro s hs
    rw [support_weights_single, Finset.mem_singleton] at hs
    subst hs
    rw [ht x hx.1, hx.2]
  · intro x hx
    rw [falseNegProb_eq_sum, StdSimplex.weights_single, Finsupp.sum_single_index (zero_mul _),
      ht x hx.1, hx.2]
    simpa using hε

/-- Pruning preserves `ValidOneSided`. -/
theorem validOneSided_map_prune [DecidableEq ι] {A : RandomizedDecisionTree ι Bool}
    {f : (ι → Bool) → Bool} {X : Set (ι → Bool)} {ε : ℝ} (hA : ValidOneSided A f X ε) :
    ValidOneSided (A.map prune) f X ε := by
  constructor
  · intro x hx
    rw [falsePosProb_eq_zero_iff]
    intro t ht
    obtain ⟨s, hs, rfl⟩ := StdSimplex.exists_of_mem_support_map ht
    rw [eval_prune]
    exact (falsePosProb_eq_zero_iff A x).mp (hA.1 x hx) s hs
  · intro x hx
    have heq : falseNegProb (A.map prune) x = falseNegProb A x := by
      rw [falseNegProb_eq_sum, sum_weights_map, falseNegProb_eq_sum]
      refine Finsupp.sum_congr fun t _ ↦ by rw [eval_prune]
    rw [heq]
    exact hA.2 x hx

/-- Expected cost does not increase under `A.map prune`. -/
theorem expectedCost_map_prune_le [DecidableEq ι] (A : RandomizedDecisionTree ι Bool)
    (x : ι → Bool) :
    RandomizedDecisionTree.expectedCost (A.map prune) x ≤ A.expectedCost x := by
  rw [RandomizedDecisionTree.expectedCost_eq_sum, sum_weights_map,
    RandomizedDecisionTree.expectedCost_eq_sum]
  exact Finset.sum_le_sum fun t _ ↦
    mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (cost_prune_le t x)) (A.weights_nonneg t)

/-- Nonemptiness of the feasible set for `zeroInputComplexity`. -/
theorem zeroInputComplexity_nonempty [Finite ι] {f : (ι → Bool) → Bool} {X : Set (ι → Bool)}
    {ε : ℝ} (hε : 0 ≤ ε) :
    {c : ℝ | ∃ A : RandomizedDecisionTree ι Bool,
      ValidOneSided A f X ε ∧ ∀ x ∈ zeroInputs f X, A.expectedCost x ≤ c}.Nonempty := by
  have := Fintype.ofFinite ι
  obtain ⟨t, ht, hd⟩ := exists_det_exact_bool f
  refine ⟨Fintype.card ι, StdSimplex.single t, validOneSided_single_exact (fun x _ ↦ ht x) hε,
    fun x _ ↦ ?_⟩
  rw [RandomizedDecisionTree.expectedCost_single]
  exact Nat.cast_le.mpr ((t.cost_le_depth x).trans hd)

/-- Lower bound `0` on the feasible set for `zeroInputComplexity`. -/
theorem zeroInputComplexity_bddBelow {f : (ι → Bool) → Bool} {X : Set (ι → Bool)}
    (hX0 : (zeroInputs f X).Nonempty) (ε : ℝ) :
    BddBelow {c : ℝ | ∃ A : RandomizedDecisionTree ι Bool,
      ValidOneSided A f X ε ∧ ∀ x ∈ zeroInputs f X, A.expectedCost x ≤ c} := by
  obtain ⟨x₀, hx₀⟩ := hX0
  exact ⟨0, fun _ ⟨A, _, hc⟩ ↦ RandomizedDecisionTree.expectedCost_nonneg.trans (hc x₀ hx₀)⟩

/-- Upper bound on `zeroInputComplexity` from a valid one-sided algorithm. -/
theorem zeroInputComplexity_le {f : (ι → Bool) → Bool} {X : Set (ι → Bool)}
    (hX0 : (zeroInputs f X).Nonempty) {ε c : ℝ} {A : RandomizedDecisionTree ι Bool}
    (hA : ValidOneSided A f X ε) (hc : ∀ x ∈ zeroInputs f X, A.expectedCost x ≤ c) :
    zeroInputComplexity f X ε ≤ c :=
  csInf_le (zeroInputComplexity_bddBelow hX0 ε) ⟨A, hA, hc⟩

/-- Nonnegativity of `zeroInputComplexity`. -/
theorem zeroInputComplexity_nonneg [Finite ι] {f : (ι → Bool) → Bool} {X : Set (ι → Bool)}
    (hX0 : (zeroInputs f X).Nonempty) {ε : ℝ} (hε : 0 ≤ ε) :
    0 ≤ zeroInputComplexity f X ε := by
  obtain ⟨x₀, hx₀⟩ := hX0
  exact le_csInf (zeroInputComplexity_nonempty hε) fun _ ⟨_, _, hc⟩ ↦
    RandomizedDecisionTree.expectedCost_nonneg.trans (hc x₀ hx₀)

/-- `zeroInputComplexity` is at most `Fintype.card ι`. -/
theorem zeroInputComplexity_le_card [Fintype ι] {f : (ι → Bool) → Bool} {X : Set (ι → Bool)}
    (hX0 : (zeroInputs f X).Nonempty) {ε : ℝ} (hε : 0 ≤ ε) :
    zeroInputComplexity f X ε ≤ Fintype.card ι := by
  obtain ⟨t, ht, hd⟩ := exists_det_exact_bool f
  refine zeroInputComplexity_le hX0 (validOneSided_single_exact (fun x _ ↦ ht x) hε) fun x _ ↦ ?_
  rw [RandomizedDecisionTree.expectedCost_single]
  exact Nat.cast_le.mpr ((t.cost_le_depth x).trans hd)

/-- Antitonicity of `zeroInputComplexity` in `ε`. -/
theorem zeroInputComplexity_anti [Finite ι] {f : (ι → Bool) → Bool} {X : Set (ι → Bool)}
    (hX0 : (zeroInputs f X).Nonempty) {ε₁ ε₂ : ℝ} (hε₁ : 0 ≤ ε₁) (hle : ε₁ ≤ ε₂) :
    zeroInputComplexity f X ε₂ ≤ zeroInputComplexity f X ε₁ := by
  refine le_csInf (zeroInputComplexity_nonempty hε₁) fun c ⟨A, hA, hc⟩ ↦ ?_
  exact zeroInputComplexity_le hX0 ⟨hA.1, fun x hx ↦ (hA.2 x hx).trans hle⟩ hc

/-- Nonemptiness of the feasible set for `expOneSidedComplexity`. -/
theorem expOneSidedComplexity_nonempty [Finite ι] {f : (ι → Bool) → Bool} {X : Set (ι → Bool)}
    {ε : ℝ} (hε : 0 ≤ ε) :
    {c : ℝ | ∃ A : RandomizedDecisionTree ι Bool,
      ValidOneSided A f X ε ∧ ∀ x ∈ X, A.expectedCost x ≤ c}.Nonempty := by
  have := Fintype.ofFinite ι
  obtain ⟨t, ht, hd⟩ := exists_det_exact_bool f
  refine ⟨Fintype.card ι, StdSimplex.single t, validOneSided_single_exact (fun x _ ↦ ht x) hε,
    fun x _ ↦ ?_⟩
  rw [RandomizedDecisionTree.expectedCost_single]
  exact Nat.cast_le.mpr ((t.cost_le_depth x).trans hd)

/-- Lower bound `0` on the feasible set for `expOneSidedComplexity`. -/
theorem expOneSidedComplexity_bddBelow {f : (ι → Bool) → Bool} {X : Set (ι → Bool)}
    (hX : X.Nonempty) (ε : ℝ) :
    BddBelow {c : ℝ | ∃ A : RandomizedDecisionTree ι Bool,
      ValidOneSided A f X ε ∧ ∀ x ∈ X, A.expectedCost x ≤ c} := by
  obtain ⟨x₀, hx₀⟩ := hX
  exact ⟨0, fun _ ⟨A, _, hc⟩ ↦ RandomizedDecisionTree.expectedCost_nonneg.trans (hc x₀ hx₀)⟩

/-- Upper bound on `expOneSidedComplexity` from a valid algorithm. -/
theorem expOneSidedComplexity_le {f : (ι → Bool) → Bool} {X : Set (ι → Bool)} (hX : X.Nonempty)
    {ε c : ℝ} {A : RandomizedDecisionTree ι Bool} (hA : ValidOneSided A f X ε)
    (hc : ∀ x ∈ X, A.expectedCost x ≤ c) :
    expOneSidedComplexity f X ε ≤ c :=
  csInf_le (expOneSidedComplexity_bddBelow hX ε) ⟨A, hA, hc⟩

/-- Nonnegativity of `expOneSidedComplexity`. -/
theorem expOneSidedComplexity_nonneg [Finite ι] {f : (ι → Bool) → Bool} {X : Set (ι → Bool)}
    (hX : X.Nonempty) {ε : ℝ} (hε : 0 ≤ ε) :
    0 ≤ expOneSidedComplexity f X ε := by
  obtain ⟨x₀, hx₀⟩ := hX
  exact le_csInf (expOneSidedComplexity_nonempty hε) fun _ ⟨_, _, hc⟩ ↦
    RandomizedDecisionTree.expectedCost_nonneg.trans (hc x₀ hx₀)

/-- `expOneSidedComplexity` is at most `Fintype.card ι`. -/
theorem expOneSidedComplexity_le_card [Fintype ι] {f : (ι → Bool) → Bool} {X : Set (ι → Bool)}
    (hX : X.Nonempty) {ε : ℝ} (hε : 0 ≤ ε) :
    expOneSidedComplexity f X ε ≤ Fintype.card ι := by
  obtain ⟨t, ht, hd⟩ := exists_det_exact_bool f
  refine expOneSidedComplexity_le hX (validOneSided_single_exact (fun x _ ↦ ht x) hε) fun x _ ↦ ?_
  rw [RandomizedDecisionTree.expectedCost_single]
  exact Nat.cast_le.mpr ((t.cost_le_depth x).trans hd)

/-- Upper bound on `worstOneSidedComplexity` from a valid algorithm. -/
theorem worstOneSidedComplexity_le {f : (ι → Bool) → Bool} {X : Set (ι → Bool)} {ε : ℝ}
    {A : RandomizedDecisionTree ι Bool} {d : ℕ} (hA : ValidOneSided A f X ε)
    (hd : ∀ t ∈ A.weights.support, ∀ x ∈ X, t.cost x ≤ d) :
    worstOneSidedComplexity f X ε ≤ d :=
  Nat.sInf_le ⟨A, hA, hd⟩

/-- `worstOneSidedComplexity` is at most `Fintype.card ι`. -/
theorem worstOneSidedComplexity_le_card [Fintype ι] {f : (ι → Bool) → Bool} {X : Set (ι → Bool)}
    {ε : ℝ} (hε : 0 ≤ ε) :
    worstOneSidedComplexity f X ε ≤ Fintype.card ι := by
  obtain ⟨t, ht, hd⟩ := exists_det_exact_bool f
  refine worstOneSidedComplexity_le (validOneSided_single_exact (fun x _ ↦ ht x) hε)
    fun s hs x _ ↦ ?_
  rw [support_weights_single, Finset.mem_singleton] at hs
  subst hs
  exact (s.cost_le_depth x).trans hd

/-- Expected one-sided complexity is at most worst-case one-sided complexity. -/
theorem expOneSidedComplexity_le_worstOneSidedComplexity [Finite ι] {f : (ι → Bool) → Bool}
    {X : Set (ι → Bool)} (hX : X.Nonempty) {ε : ℝ} (hε : 0 ≤ ε) :
    expOneSidedComplexity f X ε ≤ (worstOneSidedComplexity f X ε : ℝ) := by
  have := Fintype.ofFinite ι
  have hne : {d : ℕ | ∃ A : RandomizedDecisionTree ι Bool,
      ValidOneSided A f X ε ∧ ∀ t ∈ A.weights.support, ∀ x ∈ X, t.cost x ≤ d}.Nonempty := by
    obtain ⟨t, ht, hd⟩ := exists_det_exact_bool f
    refine ⟨Fintype.card ι, StdSimplex.single t,
      validOneSided_single_exact (fun x _ ↦ ht x) hε, fun s hs x _ ↦ ?_⟩
    rw [support_weights_single, Finset.mem_singleton] at hs
    subst hs
    exact (s.cost_le_depth x).trans hd
  obtain ⟨A, hA, hc⟩ := Nat.sInf_mem hne
  refine expOneSidedComplexity_le hX hA fun x hx ↦ ?_
  rw [RandomizedDecisionTree.expectedCost_eq_sum]
  calc (A.weights.sum fun t w ↦ w * (t.cost x : ℝ))
      ≤ A.weights.sum fun t w ↦ w * (worstOneSidedComplexity f X ε : ℝ) :=
        Finset.sum_le_sum fun t ht ↦
          mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (hc t ht x hx)) (A.weights_nonneg t)
    _ = (worstOneSidedComplexity f X ε : ℝ) := by
        rw [← Finsupp.sum_mul, A.total, one_mul]

/-- **Definition (`def:zero-input-query-complexity`, `OR_composition.tex:31-48`):**
the distributional maximum over `μ ∈ U₀` equals the pointwise maximum over `x ∈ X₀`. -/
theorem zeroInputComplexity_eq_sInf_dist {f : (ι → Bool) → Bool} {X : Set (ι → Bool)} (ε : ℝ) :
    zeroInputComplexity f X ε =
      sInf {c : ℝ | ∃ A : RandomizedDecisionTree ι Bool, ValidOneSided A f X ε ∧
        ∀ μ : StdSimplex ℝ (ι → Bool), SupportedOn μ (zeroInputs f X) →
          distExpectedCost A μ ≤ c} := by
  rw [zeroInputComplexity]
  congr 1
  ext c
  constructor
  · rintro ⟨A, hA, hc⟩
    refine ⟨A, hA, fun μ hμ ↦ ?_⟩
    rw [distExpectedCost_eq_sum]
    calc (μ.weights.sum fun x w ↦ w * A.expectedCost x)
        ≤ μ.weights.sum fun x w ↦ w * c :=
          Finset.sum_le_sum fun x hx ↦
            mul_le_mul_of_nonneg_left (hc x (hμ x hx)) (μ.weights_nonneg x)
      _ = c := by rw [← Finsupp.sum_mul, μ.total, one_mul]
  · rintro ⟨A, hA, hc⟩
    refine ⟨A, hA, fun x hx ↦ ?_⟩
    have hsupp : SupportedOn (StdSimplex.single x) (zeroInputs f X) := by
      intro y hy
      rw [support_weights_single, Finset.mem_singleton] at hy
      exact hy ▸ hx
    have h1 := hc (StdSimplex.single x) hsupp
    rwa [distExpectedCost_eq_sum, StdSimplex.weights_single,
      Finsupp.sum_single_index (zero_mul _), one_mul] at h1

end ORDefs

/-! ### Lemma `lem:one-sided-minimax`: One-sided minimax identity via Sion's theorem -/

section OneSidedMinimax

/-- **Saddle point for one-sided zero-input query complexity (supporting `lem:one-sided-minimax`):**
there exist an optimal pruned algorithm `A* ∈ 𝔄_ε(f)` of depth at most `Fintype.card ι` and a hard
distribution `μ*` supported on `X₀` attaining `c_ε(f)`. -/
theorem exists_oneSided_saddlePoint {ι : Type*} [Fintype ι] {f : (ι → Bool) → Bool}
    {X : Set (ι → Bool)} (hX0 : (zeroInputs f X).Nonempty) {ε : ℝ} (hε : 0 ≤ ε) :
    ∃ AStar : RandomizedDecisionTree ι Bool, ∃ μStar : StdSimplex ℝ (ι → Bool),
      ValidOneSided AStar f X ε ∧ SupportedOn μStar (zeroInputs f X) ∧
      (∀ t ∈ AStar.weights.support, t.depth ≤ Fintype.card ι) ∧
      (∀ x ∈ zeroInputs f X, AStar.expectedCost x ≤ zeroInputComplexity f X ε) ∧
      (∀ A : RandomizedDecisionTree ι Bool, ValidOneSided A f X ε →
        zeroInputComplexity f X ε ≤ distExpectedCost A μStar) := by
  classical
  let T_fp0 := {t : DecisionTree ι Bool // t.depth ≤ Fintype.card ι ∧
    ∀ x ∈ zeroInputs f X, t.eval x = false}
  have : Finite {t : DecisionTree ι Bool // t.depth ≤ Fintype.card ι} :=
    finite_decisionTree_depth_le (Fintype.card ι)
  have hT_fin : Finite T_fp0 :=
    Finite.of_injective
      (fun t : T_fp0 ↦ (⟨t.1, t.2.1⟩ : {t : DecisionTree ι Bool // t.depth ≤ Fintype.card ι}))
      (fun _ _ h ↦ Subtype.ext
        (congrArg (Subtype.val : {t : DecisionTree ι Bool // t.depth ≤ Fintype.card ι} →
          DecisionTree ι Bool) h))
  let _ : Fintype T_fp0 := Fintype.ofFinite T_fp0
  let X0 := {x : ι → Bool // x ∈ zeroInputs f X}
  let _ : Fintype X0 := Fintype.ofFinite X0
  obtain ⟨tExact, htExact_eval, htExact_depth⟩ := exists_det_exact_bool f
  let tExact' : T_fp0 := ⟨tExact, htExact_depth, fun x hx ↦ by rw [htExact_eval, hx.2]⟩
  obtain ⟨x₀, hx₀⟩ := hX0
  let x₀' : X0 := ⟨x₀, hx₀⟩
  -- Compact convex polytope `P` of admissible distributions on `T_fp0`.
  let P : Set (T_fp0 → ℝ) :=
    {p | (∀ t, 0 ≤ p t) ∧ (∑ t, p t = 1) ∧
      ∀ x ∈ oneInputs f X, (∑ t : T_fp0, p t * if t.1.eval x = false then (1 : ℝ) else 0) ≤ ε}
  -- Compact convex simplex `Q` of distributions on `X0`.
  let Q : Set (X0 → ℝ) := {q | (∀ x, 0 ≤ q x) ∧ (∑ x, q x = 1)}
  -- Bilinear payoff `Φ p q = E_{t ~ p, x ~ q}[t.cost x]`.
  let Φ : (T_fp0 → ℝ) → (X0 → ℝ) → ℝ :=
    fun p q ↦ ∑ t : T_fp0, ∑ x : X0, p t * q x * (t.1.cost x.1 : ℝ)
  have hP_ne : P.Nonempty := by
    refine ⟨fun t ↦ if t = tExact' then 1 else 0, fun t ↦ by dsimp only; split_ifs <;> norm_num,
      by simp, fun x hx ↦ ?_⟩
    have hsum : ∑ t : T_fp0, (if t = tExact' then (1 : ℝ) else 0) *
        (if t.1.eval x = false then (1 : ℝ) else 0) = 0 := by
      rw [Finset.sum_eq_single tExact' (fun t _ hne ↦ by simp [hne])
        (fun h ↦ absurd (mem_univ _) h)]
      simp [tExact', htExact_eval, hx.2]
    linarith
  have hQ_ne : Q.Nonempty :=
    ⟨fun x ↦ if x = x₀' then 1 else 0, fun x ↦ by dsimp only; split_ifs <;> norm_num, by simp⟩
  have hP_conv : Convex ℝ P := by
    intro p hp q hq a b ha hb hab
    refine ⟨fun t ↦ add_nonneg (mul_nonneg ha (hp.1 t)) (mul_nonneg hb (hq.1 t)), ?_, fun x hx ↦ ?_⟩
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
        hp.2.1, hq.2.1, mul_one, hab]
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, mul_assoc,
        Finset.sum_add_distrib, ← Finset.mul_sum]
      calc a * (∑ t : T_fp0, p t * if t.1.eval x = false then (1 : ℝ) else 0) +
              b * (∑ t : T_fp0, q t * if t.1.eval x = false then (1 : ℝ) else 0)
          ≤ a * ε + b * ε := add_le_add (mul_le_mul_of_nonneg_left (hp.2.2 x hx) ha)
              (mul_le_mul_of_nonneg_left (hq.2.2 x hx) hb)
        _ = ε := by rw [← add_mul, hab, one_mul]
  have hQ_conv : Convex ℝ Q := by
    intro p hp q hq a b ha hb hab
    refine ⟨fun x ↦ add_nonneg (mul_nonneg ha (hp.1 x)) (mul_nonneg hb (hq.1 x)), ?_⟩
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
      hp.2, hq.2, mul_one, hab]
  have hP_closed : IsClosed P := by
    have h1 : IsClosed {p : T_fp0 → ℝ | ∀ t, 0 ≤ p t} := by
      simpa only [Set.ofPred_forall] using
        isClosed_iInter fun t : T_fp0 ↦ isClosed_le continuous_const (continuous_apply t)
    have h2 : IsClosed {p : T_fp0 → ℝ | ∑ t, p t = 1} :=
      isClosed_eq (by fun_prop : Continuous fun p : T_fp0 → ℝ ↦ ∑ t, p t) continuous_const
    have h3 : IsClosed {p : T_fp0 → ℝ | ∀ x ∈ oneInputs f X,
        (∑ t : T_fp0, p t * if t.1.eval x = false then (1 : ℝ) else 0) ≤ ε} := by
      simpa only [Set.ofPred_forall] using isClosed_biInter fun x _ ↦
        isClosed_le (by fun_prop : Continuous fun p : T_fp0 → ℝ ↦
          ∑ t : T_fp0, p t * if t.1.eval x = false then (1 : ℝ) else 0) continuous_const
    exact h1.inter (h2.inter h3)
  have hP_sub : P ⊆ Set.univ.pi fun _ : T_fp0 ↦ Set.Icc (0 : ℝ) 1 := by
    intro p hp t _
    refine ⟨hp.1 t, ?_⟩
    calc p t ≤ ∑ s : T_fp0, p s := Finset.single_le_sum (fun s _ ↦ hp.1 s) (mem_univ t)
      _ = 1 := hp.2.1
  have hP_comp : IsCompact P :=
    (isCompact_univ_pi fun _ ↦ isCompact_Icc).of_isClosed_subset hP_closed hP_sub
  have hQ_closed : IsClosed Q := by
    have h1 : IsClosed {q : X0 → ℝ | ∀ x, 0 ≤ q x} := by
      simpa only [Set.ofPred_forall] using
        isClosed_iInter fun x : X0 ↦ isClosed_le continuous_const (continuous_apply x)
    have h2 : IsClosed {q : X0 → ℝ | ∑ x, q x = 1} :=
      isClosed_eq (by fun_prop : Continuous fun q : X0 → ℝ ↦ ∑ x, q x) continuous_const
    exact h1.inter h2
  have hQ_sub : Q ⊆ Set.univ.pi fun _ : X0 ↦ Set.Icc (0 : ℝ) 1 := by
    intro q hq x _
    refine ⟨hq.1 x, ?_⟩
    calc q x ≤ ∑ y : X0, q y := Finset.single_le_sum (fun y _ ↦ hq.1 y) (mem_univ x)
      _ = 1 := hq.2
  have hQ_comp : IsCompact Q :=
    (isCompact_univ_pi fun _ ↦ isCompact_Icc).of_isClosed_subset hQ_closed hQ_sub
  have hΦ_lsc : ∀ q ∈ Q, LowerSemicontinuousOn (fun p ↦ Φ p q) P := fun q _ ↦
    (by fun_prop : Continuous fun p ↦ Φ p q).lowerSemicontinuous.lowerSemicontinuousOn P
  have hΦ_qconv : ∀ q ∈ Q, QuasiconvexOn ℝ P (fun p ↦ Φ p q) := by
    intro q _
    have hconv : ConvexOn ℝ P (fun p ↦ Φ p q) := by
      refine ⟨hP_conv, fun p _ p' _ a b _ _ _ ↦ le_of_eq ?_⟩
      simp only [Φ, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, mul_assoc,
        Finset.sum_add_distrib, ← Finset.mul_sum]
    exact hconv.quasiconvexOn
  have hΦ_usc : ∀ p ∈ P, UpperSemicontinuousOn (fun q ↦ Φ p q) Q := fun p _ ↦
    (by fun_prop : Continuous fun q ↦ Φ p q).upperSemicontinuous.upperSemicontinuousOn Q
  have hΦ_qconc : ∀ p ∈ P, QuasiconcaveOn ℝ Q (fun q ↦ Φ p q) := by
    intro p _
    have hconc : ConcaveOn ℝ Q (fun q ↦ Φ p q) := by
      refine ⟨hQ_conv, fun q _ q' _ a b _ _ _ ↦ le_of_eq ?_⟩
      simp only [Φ, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add, add_mul,
        Finset.sum_add_distrib, Finset.mul_sum]
      congr 1 <;> refine Finset.sum_congr rfl fun t _ ↦ Finset.sum_congr rfl fun x _ ↦ by ring
    exact hconc.quasiconcaveOn
  obtain ⟨pStar, hpStar, qStar, hqStar, hsaddle⟩ :=
    Sion.exists_isSaddlePointOn hP_ne hP_conv hP_comp hΦ_lsc hΦ_qconv
      hQ_conv hQ_ne hQ_comp hΦ_usc hΦ_qconc
  -- Convert `pStar` to `AStar : RandomizedDecisionTree ι Bool` and `qStar` to `μStar`.
  let pS : StdSimplex ℝ T_fp0 := {
    weights := Finsupp.equivFunOnFinite.symm pStar
    nonneg := fun t ↦ hpStar.1 t
    total := by
      rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]
      exact hpStar.2.1
  }
  let AStar : RandomizedDecisionTree ι Bool := pS.map Subtype.val
  let qS : StdSimplex ℝ X0 := {
    weights := Finsupp.equivFunOnFinite.symm qStar
    nonneg := fun x ↦ hqStar.1 x
    total := by
      rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]
      exact hqStar.2
  }
  let μStar : StdSimplex ℝ (ι → Bool) := ofSubtypeSimplex qS
  have hAStar_valid : ValidOneSided AStar f X ε := by
    constructor
    · intro x hx
      rw [falsePosProb_eq_zero_iff]
      intro t ht
      obtain ⟨s, _, rfl⟩ := StdSimplex.exists_of_mem_support_map ht
      exact s.2.2 x hx
    · intro x hx
      rw [falseNegProb_eq_sum]
      dsimp only [AStar]
      rw [sum_weights_map, Finsupp.sum_fintype _ _ (fun _ ↦ zero_mul _)]
      exact hpStar.2.2 x hx
  have hAStar_depth : ∀ t ∈ AStar.weights.support, t.depth ≤ Fintype.card ι := by
    intro t ht
    obtain ⟨s, _, rfl⟩ := StdSimplex.exists_of_mem_support_map ht
    exact s.2.1
  have hAStar_cost_le : ∀ x ∈ zeroInputs f X, AStar.expectedCost x ≤ Φ pStar qStar := by
    intro x hx
    let qx : X0 → ℝ := fun y ↦ if y = ⟨x, hx⟩ then 1 else 0
    have hqx : qx ∈ Q :=
      ⟨fun y ↦ by dsimp only [qx]; split_ifs <;> norm_num, by simp [qx]⟩
    have heq : AStar.expectedCost x = Φ pStar qx := by
      rw [RandomizedDecisionTree.expectedCost_eq_sum]
      dsimp only [AStar]
      rw [sum_weights_map, Finsupp.sum_fintype _ _ (fun _ ↦ zero_mul _)]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      rw [Finset.sum_eq_single (⟨x, hx⟩ : X0) (fun y _ hne ↦ by simp [qx, hne])
        (fun h ↦ absurd (mem_univ _) h)]
      simp [qx, pS]
    rw [heq]
    exact hsaddle pStar hpStar qx hqx
  have hμStar_low : ∀ A : RandomizedDecisionTree ι Bool, ValidOneSided A f X ε →
      Φ pStar qStar ≤ distExpectedCost A μStar := by
    intro A hA
    let Ap : RandomizedDecisionTree ι Bool := A.map prune
    have hAp_val : ValidOneSided Ap f X ε := validOneSided_map_prune hA
    let pA : T_fp0 → ℝ := fun t ↦ Ap.weights t.1
    have hpA_supp : ∀ s ∈ Ap.weights.support,
        s.depth ≤ Fintype.card ι ∧ ∀ x ∈ zeroInputs f X, s.eval x = false := by
      intro s hs
      obtain ⟨u, _, rfl⟩ := StdSimplex.exists_of_mem_support_map hs
      exact ⟨depth_prune_le_card u, fun x hx ↦
        (falsePosProb_eq_zero_iff Ap x).mp (hAp_val.1 x hx) (prune u) hs⟩
    have hsum_T : ∀ g : DecisionTree ι Bool → ℝ,
        (Ap.weights.sum fun s w ↦ w * g s) = ∑ t : T_fp0, pA t * g t.1 := by
      intro g
      rw [Finsupp.sum]
      let emb : T_fp0 ↪ DecisionTree ι Bool := ⟨Subtype.val, Subtype.val_injective⟩
      have hsub : Ap.weights.support ⊆ Finset.univ.map emb := by
        intro s hs
        rw [Finset.mem_map]
        exact ⟨⟨s, hpA_supp s hs⟩, mem_univ _, rfl⟩
      rw [Finset.sum_subset hsub (fun s _ hns ↦ by
        rw [Finsupp.notMem_support_iff.mp hns, zero_mul])]
      rw [Finset.sum_map]
      rfl
    have hpA_mem : pA ∈ P := by
      refine ⟨fun t ↦ Ap.weights_nonneg t.1, ?_, fun x hx ↦ ?_⟩
      · have h1 := hsum_T (fun _ ↦ 1)
        simp only [mul_one] at h1
        rw [← h1]
        exact Ap.total
      · rw [← hsum_T (fun s ↦ if s.eval x = false then 1 else 0)]
        simpa [falseNegProb_eq_sum] using hAp_val.2 x hx
    have hΦ_eq : Φ pA qStar = distExpectedCost Ap μStar := by
      rw [distExpectedCost_eq_sum, sum_weights_ofSubtypeSimplex,
        Finsupp.sum_fintype _ _ (fun _ ↦ zero_mul _)]
      dsimp only [Φ]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [RandomizedDecisionTree.expectedCost_eq_sum, hsum_T (fun s ↦ (s.cost x.1 : ℝ)),
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ ↦ by
        change pA t * qStar x * (t.1.cost x.1 : ℝ) = qStar x * (pA t * (t.1.cost x.1 : ℝ))
        ring
    have hAp_le_A : distExpectedCost Ap μStar ≤ distExpectedCost A μStar := by
      rw [distExpectedCost_eq_sum, distExpectedCost_eq_sum]
      exact Finset.sum_le_sum fun x _ ↦
        mul_le_mul_of_nonneg_left (expectedCost_map_prune_le A x) (μStar.weights_nonneg x)
    calc Φ pStar qStar ≤ Φ pA qStar := hsaddle pA hpA_mem qStar hqStar
      _ = distExpectedCost Ap μStar := hΦ_eq
      _ ≤ distExpectedCost A μStar := hAp_le_A
  have hval_eq : zeroInputComplexity f X ε = Φ pStar qStar := by
    refine le_antisymm (zeroInputComplexity_le ⟨x₀, hx₀⟩ hAStar_valid hAStar_cost_le) ?_
    refine le_csInf (zeroInputComplexity_nonempty hε) fun c ⟨A, hA, hc⟩ ↦ ?_
    calc Φ pStar qStar ≤ distExpectedCost A μStar := hμStar_low A hA
      _ ≤ c := by
          rw [distExpectedCost_eq_sum]
          calc (μStar.weights.sum fun x w ↦ w * A.expectedCost x)
              ≤ μStar.weights.sum fun x w ↦ w * c :=
                Finset.sum_le_sum fun x hx ↦
                  mul_le_mul_of_nonneg_left (hc x (supportedOn_ofSubtypeSimplex qS x hx))
                    (μStar.weights_nonneg x)
            _ = c := by rw [← Finsupp.sum_mul, μStar.total, one_mul]
  rw [hval_eq]
  exact ⟨AStar, μStar, hAStar_valid, supportedOn_ofSubtypeSimplex qS, hAStar_depth,
    hAStar_cost_le, hμStar_low⟩

/-- **Lemma (`lem:one-sided-minimax`, `OR_composition.tex:96-106`):**
`c_ε(f) = sup_{μ ∈ U₀} inf_{A ∈ 𝔄_ε(f)} E_{x ~ μ, R}[|A_R(x)|]`. -/
theorem zeroInputComplexity_eq_sup_inf {ι : Type*} [Finite ι] {f : (ι → Bool) → Bool}
    {X : Set (ι → Bool)} (hX0 : (zeroInputs f X).Nonempty) {ε : ℝ} (hε : 0 ≤ ε) :
    zeroInputComplexity f X ε =
      ⨆ μ : {μ : StdSimplex ℝ (ι → Bool) // SupportedOn μ (zeroInputs f X)},
        sInf {c : ℝ | ∃ A : RandomizedDecisionTree ι Bool,
          ValidOneSided A f X ε ∧ distExpectedCost A μ.1 = c} := by
  have := Fintype.ofFinite ι
  obtain ⟨AStar, μStar, hAStar, hμStar, _, hAStar_cost, hμStar_low⟩ :=
    exists_oneSided_saddlePoint hX0 hε
  have : Nonempty {μ : StdSimplex ℝ (ι → Bool) // SupportedOn μ (zeroInputs f X)} :=
    ⟨⟨μStar, hμStar⟩⟩
  have hne_s (μ : {μ : StdSimplex ℝ (ι → Bool) // SupportedOn μ (zeroInputs f X)}) :
      {c : ℝ | ∃ A : RandomizedDecisionTree ι Bool,
        ValidOneSided A f X ε ∧ distExpectedCost A μ.1 = c}.Nonempty :=
    ⟨distExpectedCost AStar μ.1, AStar, hAStar, rfl⟩
  have hbdd_s (μ : {μ : StdSimplex ℝ (ι → Bool) // SupportedOn μ (zeroInputs f X)}) :
      BddBelow {c : ℝ | ∃ A : RandomizedDecisionTree ι Bool,
        ValidOneSided A f X ε ∧ distExpectedCost A μ.1 = c} :=
    ⟨0, fun _ ⟨A, _, hc⟩ ↦ hc ▸ distExpectedCost_nonneg A μ.1⟩
  have hterm_le (μ : {μ : StdSimplex ℝ (ι → Bool) // SupportedOn μ (zeroInputs f X)}) :
      sInf {c : ℝ | ∃ A : RandomizedDecisionTree ι Bool,
        ValidOneSided A f X ε ∧ distExpectedCost A μ.1 = c} ≤ zeroInputComplexity f X ε := by
    calc sInf {c : ℝ | ∃ A : RandomizedDecisionTree ι Bool,
            ValidOneSided A f X ε ∧ distExpectedCost A μ.1 = c}
        ≤ distExpectedCost AStar μ.1 := csInf_le (hbdd_s μ) ⟨AStar, hAStar, rfl⟩
      _ ≤ zeroInputComplexity f X ε := by
          rw [distExpectedCost_eq_sum]
          calc (μ.1.weights.sum fun x w ↦ w * AStar.expectedCost x)
              ≤ μ.1.weights.sum fun x w ↦ w * zeroInputComplexity f X ε :=
                Finset.sum_le_sum fun x hx ↦
                  mul_le_mul_of_nonneg_left (hAStar_cost x (μ.2 x hx)) (μ.1.weights_nonneg x)
            _ = zeroInputComplexity f X ε := by rw [← Finsupp.sum_mul, μ.1.total, one_mul]
  refine le_antisymm ?_ (ciSup_le hterm_le)
  have hbdd_sup : BddAbove (Set.range fun
      μ : {μ : StdSimplex ℝ (ι → Bool) // SupportedOn μ (zeroInputs f X)} ↦
      sInf {c : ℝ | ∃ A : RandomizedDecisionTree ι Bool,
        ValidOneSided A f X ε ∧ distExpectedCost A μ.1 = c}) :=
    ⟨zeroInputComplexity f X ε, by rintro _ ⟨μ, rfl⟩; exact hterm_le μ⟩
  calc zeroInputComplexity f X ε
      ≤ sInf {c : ℝ | ∃ A : RandomizedDecisionTree ι Bool,
          ValidOneSided A f X ε ∧ distExpectedCost A μStar = c} :=
        le_csInf (hne_s ⟨μStar, hμStar⟩) fun _ ⟨A, hA, hc⟩ ↦ hc ▸ hμStar_low A hA
    _ ≤ _ := le_ciSup hbdd_sup ⟨μStar, hμStar⟩

end OneSidedMinimax

/-! ### Proposition `prop:or-embedding-lower-bound`: Exact coordinate-embedding lower bound -/

section OREmbeddingLowerBound

variable {ι : Type*} [Finite ι]

/-- **Proposition (`prop:or-embedding-lower-bound`, expected part, `OR_composition.tex:145-152`):**
for every `n ≥ 1` and `ε ≥ 0`, `n * c_ε(f) ≤ R̄_{FP=0, FN≤ε}(OR_n ∘ f)`. -/
theorem mul_zeroInputComplexity_le_expOneSided {f : (ι → Bool) → Bool} {X : Set (ι → Bool)}
    (hX0 : (zeroInputs f X).Nonempty) {ε : ℝ} (hε : 0 ≤ ε) {n : ℕ} (hn : 0 < n) :
    (n : ℝ) * zeroInputComplexity f X ε ≤
      expOneSidedComplexity (orComp f n) (powDomain X n) ε := by
  classical
  have := Fintype.ofFinite ι
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  obtain ⟨_, μ, _, hμ, _, _, hμ_low⟩ := exists_oneSided_saddlePoint hX0 hε
  refine le_csInf (expOneSidedComplexity_nonempty hε) fun c ⟨B, hB, hcB⟩ ↦ ?_
  let uni : StdSimplex ℝ (Fin n) := uniformFinset Finset.univ Finset.univ_nonempty
  let A : RandomizedDecisionTree ι Bool :=
    (simplexProd uni (simplexProd (iidSimplex n μ) B)).map fun p ↦ embedCoord p.1 p.2.1 p.2.2
  have hA_val : ValidOneSided A f X ε := by
    constructor
    · intro x hx
      rw [falsePosProb_eq_zero_iff]
      intro t ht
      obtain ⟨⟨i, z, T⟩, hp, rfl⟩ := StdSimplex.exists_of_mem_support_map ht
      have hp' := mem_support_simplexProd_iff.mp hp
      have hp'' := mem_support_simplexProd_iff.mp hp'.2
      have hy0 : unblock (Function.update z i x) ∈ zeroInputs (orComp f n) (powDomain X n) := by
        refine ⟨fun j ↦ ?_, ?_⟩
        · rw [block_unblock]
          by_cases hji : j = i
          · subst hji; rw [Function.update_self]; exact hx.1
          · rw [Function.update_of_ne hji]
            exact (hμ (z j) ((mem_support_iidSimplex_iff.mp hp''.1) j)).1
        · rw [orComp, decide_eq_false_iff_not]
          push Not
          intro j
          rw [block_unblock]
          by_cases hji : j = i
          · subst hji; rw [Function.update_self, hx.2]; decide
          · rw [Function.update_of_ne hji, (hμ (z j) ((mem_support_iidSimplex_iff.mp hp''.1) j)).2]
            decide
      rw [eval_embedCoord]
      exact (falsePosProb_eq_zero_iff B _).mp (hB.1 _ hy0) T hp''.2
    · intro x hx
      rw [falseNegProb_eq_sum]
      dsimp only [A]
      rw [sum_weights_map, sum_weights_simplexProd]
      calc (uni.weights.sum fun i w ↦ w * ((simplexProd (iidSimplex n μ) B).weights.sum fun p v ↦
              v * if (embedCoord i p.1 p.2).eval x = false then (1 : ℝ) else 0))
          ≤ uni.weights.sum fun i w ↦ w * ε := by
            refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left ?_ (uni.weights_nonneg i)
            rw [sum_weights_simplexProd]
            calc ((iidSimplex n μ).weights.sum fun z u ↦
                    u * (B.weights.sum fun T v ↦
                      v * if (embedCoord i z T).eval x = false then (1 : ℝ) else 0))
                ≤ (iidSimplex n μ).weights.sum fun z u ↦ u * ε := by
                  refine Finset.sum_le_sum fun z hz ↦
                    mul_le_mul_of_nonneg_left ?_ ((iidSimplex n μ).weights_nonneg z)
                  have hy1 : unblock (Function.update z i x) ∈
                      oneInputs (orComp f n) (powDomain X n) := by
                    refine ⟨fun j ↦ ?_, ?_⟩
                    · rw [block_unblock]
                      by_cases hji : j = i
                      · subst hji; rw [Function.update_self]; exact hx.1
                      · rw [Function.update_of_ne hji]
                        exact (hμ (z j) ((mem_support_iidSimplex_iff.mp hz) j)).1
                    · rw [orComp, decide_eq_true_eq]
                      exact ⟨i, by rw [block_unblock, Function.update_self, hx.2]⟩
                  have heq : (B.weights.sum fun T v ↦
                      v * if (embedCoord i z T).eval x = false then (1 : ℝ) else 0) =
                      falseNegProb B (unblock (Function.update z i x)) := by
                    rw [falseNegProb_eq_sum]
                    exact Finsupp.sum_congr fun T _ ↦ by rw [eval_embedCoord]
                  rw [heq]
                  exact hB.2 _ hy1
              _ = ε := by rw [← Finsupp.sum_mul, (iidSimplex n μ).total, one_mul]
        _ = ε := by rw [← Finsupp.sum_mul, uni.total, one_mul]
  -- Compute `distExpectedCost A μ = (1 / n) * distExpectedCost B (prodDist n μ)`.
  have hcost_eq : distExpectedCost A μ = (n : ℝ)⁻¹ * distExpectedCost B (prodDist n μ) := by
    have huni : ∀ g : Fin n → ℝ,
        (uni.weights.sum fun i w ↦ w * g i) = (n : ℝ)⁻¹ * ∑ i : Fin n, g i := fun g ↦ by
      rw [sum_weights_uniformFinset, Finset.card_univ, Fintype.card_fin, div_eq_inv_mul]
    have hcoord (i : Fin n) :
        (μ.weights.sum fun x w ↦ w * ((simplexProd (iidSimplex n μ) B).weights.sum fun p v ↦
          v * ((embedCoord i p.1 p.2).cost x : ℝ))) =
        (prodDist n μ).weights.sum fun y w ↦
          w * (B.weights.sum fun T v ↦ v * (blockCost i T y : ℝ)) := by
      have hinner : ∀ x : ι → Bool,
          ((simplexProd (iidSimplex n μ) B).weights.sum fun p v ↦
            v * ((embedCoord i p.1 p.2).cost x : ℝ)) =
          (iidSimplex n μ).weights.sum fun z u ↦
            u * (B.weights.sum fun T v ↦
              v * (blockCost i T (unblock (Function.update z i x)) : ℝ)) := fun x ↦ by
        rw [sum_weights_simplexProd]
        refine Finsupp.sum_congr fun z _ ↦ congrArg ((iidSimplex n μ).weights z * ·) ?_
        exact Finsupp.sum_congr fun T _ ↦ by rw [cost_embedCoord]
      calc (μ.weights.sum fun x w ↦ w * ((simplexProd (iidSimplex n μ) B).weights.sum fun p v ↦
              v * ((embedCoord i p.1 p.2).cost x : ℝ)))
          = ∑ x ∈ μ.weights.support, μ.weights x *
              ∑ z ∈ (iidSimplex n μ).weights.support, (iidSimplex n μ).weights z *
                (B.weights.sum fun T v ↦
                  v * (blockCost i T (unblock (Function.update z i x)) : ℝ)) := by
            refine Finset.sum_congr rfl fun x _ ↦ ?_
            dsimp only
            rw [hinner x]; rfl
        _ = ∑ z ∈ (iidSimplex n μ).weights.support, (iidSimplex n μ).weights z *
              ∑ x ∈ μ.weights.support, μ.weights x *
                (B.weights.sum fun T v ↦
                  v * (blockCost i T (unblock (Function.update z i x)) : ℝ)) := by
            simp_rw [Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun z _ ↦ Finset.sum_congr rfl fun x _ ↦ by ring
        _ = (iidSimplex n μ).weights.sum fun y u ↦
              u * (B.weights.sum fun T v ↦ v * (blockCost i T (unblock y) : ℝ)) :=
            sum_weights_iidSimplex_update μ i
              (fun y ↦ B.weights.sum fun T v ↦ v * (blockCost i T (unblock y) : ℝ))
        _ = (prodDist n μ).weights.sum fun y w ↦
              w * (B.weights.sum fun T v ↦ v * (blockCost i T y : ℝ)) :=
            (sum_weights_prodDist n μ
              (fun y ↦ B.weights.sum fun T v ↦ v * (blockCost i T y : ℝ))).symm
    have hA_exp : ∀ x : ι → Bool, A.expectedCost x =
        (n : ℝ)⁻¹ * ∑ i : Fin n, ((simplexProd (iidSimplex n μ) B).weights.sum fun p v ↦
          v * ((embedCoord i p.1 p.2).cost x : ℝ)) := fun x ↦ by
      rw [RandomizedDecisionTree.expectedCost_eq_sum]
      dsimp only [A]
      rw [sum_weights_map, sum_weights_simplexProd, huni]
    calc distExpectedCost A μ
        = μ.weights.sum fun x w ↦ w * ((n : ℝ)⁻¹ * ∑ i : Fin n,
            ((simplexProd (iidSimplex n μ) B).weights.sum fun p v ↦
              v * ((embedCoord i p.1 p.2).cost x : ℝ))) := by
          rw [distExpectedCost_eq_sum]
          exact Finsupp.sum_congr fun x _ ↦ congrArg (μ.weights x * ·) (hA_exp x)
      _ = (n : ℝ)⁻¹ * ∑ i : Fin n,
            (μ.weights.sum fun x w ↦ w * ((simplexProd (iidSimplex n μ) B).weights.sum fun p v ↦
              v * ((embedCoord i p.1 p.2).cost x : ℝ))) := by
          simp only [Finsupp.sum]
          calc ∑ x ∈ μ.weights.support, μ.weights x * ((n : ℝ)⁻¹ * ∑ i : Fin n,
                  ((simplexProd (iidSimplex n μ) B).weights.sum fun p v ↦
                    v * ((embedCoord i p.1 p.2).cost x : ℝ)))
              = ∑ x ∈ μ.weights.support, ∑ i : Fin n,
                  (n : ℝ)⁻¹ * (μ.weights x * ((simplexProd (iidSimplex n μ) B).weights.sum fun p v ↦
                    v * ((embedCoord i p.1 p.2).cost x : ℝ))) := by
                refine Finset.sum_congr rfl fun x _ ↦ ?_
                rw [Finset.mul_sum, Finset.mul_sum]
                refine Finset.sum_congr rfl fun i _ ↦ by ring
            _ = ∑ i : Fin n, ∑ x ∈ μ.weights.support,
                  (n : ℝ)⁻¹ * (μ.weights x * ((simplexProd (iidSimplex n μ) B).weights.sum fun p v ↦
                    v * ((embedCoord i p.1 p.2).cost x : ℝ))) := Finset.sum_comm
            _ = (n : ℝ)⁻¹ * ∑ i : Fin n, ∑ x ∈ μ.weights.support,
                  μ.weights x * ((simplexProd (iidSimplex n μ) B).weights.sum fun p v ↦
                    v * ((embedCoord i p.1 p.2).cost x : ℝ)) := by
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun i _ ↦ (Finset.mul_sum ..).symm
      _ = (n : ℝ)⁻¹ * ∑ i : Fin n,
            ((prodDist n μ).weights.sum fun y w ↦
              w * (B.weights.sum fun T v ↦ v * (blockCost i T y : ℝ))) := by
          congr 1
          exact Finset.sum_congr rfl fun i _ ↦ hcoord i
      _ = (n : ℝ)⁻¹ * distExpectedCost B (prodDist n μ) := by
          congr 1
          rw [distExpectedCost_eq_sum]
          simp only [Finsupp.sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun y _ ↦ ?_
          rw [← Finset.mul_sum, RandomizedDecisionTree.expectedCost_eq_sum, Finsupp.sum]
          congr 1
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun T _ ↦ ?_
          rw [← Finset.mul_sum, ← Nat.cast_sum, sum_blockCost_eq_cost]
  have hB_le : distExpectedCost B (prodDist n μ) ≤ c := by
    rw [distExpectedCost_eq_sum]
    have hμX : SupportedOn μ X := fun x hx ↦ (hμ x hx).1
    calc ((prodDist n μ).weights.sum fun y w ↦ w * B.expectedCost y)
        ≤ (prodDist n μ).weights.sum fun y w ↦ w * c :=
          Finset.sum_le_sum fun y hy ↦
            mul_le_mul_of_nonneg_left (hcB y (hμX.prodDist n y hy))
              ((prodDist n μ).weights_nonneg y)
      _ = c := by rw [← Finsupp.sum_mul, (prodDist n μ).total, one_mul]
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have h1 := hμ_low A hA_val
  rw [hcost_eq] at h1
  have h2 : (n : ℝ) * zeroInputComplexity f X ε ≤ distExpectedCost B (prodDist n μ) := by
    have := mul_le_mul_of_nonneg_left h1 hn_pos.le
    rwa [← mul_assoc, mul_inv_cancel₀ hn_pos.ne', one_mul] at this
  exact h2.trans hB_le

/-- **Proposition (`prop:or-embedding-lower-bound`, worst-case part,
`OR_composition.tex:153-159`):**
for every `n ≥ 1` and `ε ≥ 0`, `n * c_ε(f) ≤ R_{FP=0, FN≤ε}(OR_n ∘ f)`. -/
theorem mul_zeroInputComplexity_le_worstOneSided {f : (ι → Bool) → Bool} {X : Set (ι → Bool)}
    (hX0 : (zeroInputs f X).Nonempty) {ε : ℝ} (hε : 0 ≤ ε) {n : ℕ} (hn : 0 < n) :
    (n : ℝ) * zeroInputComplexity f X ε ≤
      (worstOneSidedComplexity (orComp f n) (powDomain X n) ε : ℝ) := by
  have hX : X.Nonempty := ⟨hX0.choose, hX0.choose_spec.1⟩
  exact (mul_zeroInputComplexity_le_expOneSided hX0 hε hn).trans
    (expOneSidedComplexity_le_worstOneSidedComplexity (powDomain_nonempty hX n) hε)

end OREmbeddingLowerBound

end Papers.arxiv_2608_04152
