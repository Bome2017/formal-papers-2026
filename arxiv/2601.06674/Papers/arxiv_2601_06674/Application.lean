module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christophe Gallesco, Caio Teodore Genovese
   Huss Oliveira, Daniel Yasumasa Takahashi, "Reduction and classification of higher-order
   Markov chains", arXiv:2601.06674 (v2), https://arxiv.org/abs/2601.06674, DOI:
   https://doi.org/10.1016/j.spl.2026.110787. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2601_06674.Algorithm
public import Papers.arxiv_2601_06674.Classification

/-!
# Tenth-Order Binary Markov Chain Application

This module formalizes the 10th-order binary Markov chain application from C. Gallesco,
C. T. Genovese Huss Oliveira, and D. Y. Takahashi, *Reduction and classification of higher-order
Markov chains* (`arXiv:2601.06674v2`), demonstrating how a chain with reduced state space
cardinality $|A|^{10} = 1024$ and true memory length $10$ compresses to a skeleton
$\mathcal{S} = \{00, 10, 01, 011, 111\}$ of order $K = 3$ with an $8 \times 8$ skeleton matrix
$\mathbb{M}$ having a unique closed class of size $7$ and period $1$.

## Main declarations

* `Papers.arxiv_2601_06674.IsOrderTenExampleSpec`,
  `Papers.arxiv_2601_06674.isOrderTenExampleSpec_def`,
  `Papers.arxiv_2601_06674.nodeCondProb_of_isOrderTenExampleSpec`:
  specification of 10th-order binary Markov transition kernels on `Fin 2` where suffixes `[1, 0]`
  and `[1, 1, 1]` force transition to `0` (`p x 0 = 1`, `p x 1 = 0`) and all other contexts assign
  probabilities in `(0, 1)` to both `0` and `1`, together with the corresponding sample-path
  conditional transition probabilities $\hat{p}$ via `nodeCondProb`.
* `Papers.arxiv_2601_06674.orderTenExampleKernel`,
  `Papers.arxiv_2601_06674.isOrderMarkovKernel_orderTenExampleKernel`,
  `Papers.arxiv_2601_06674.isOrderTenExampleSpec_orderTenExampleKernel`,
  `Papers.arxiv_2601_06674.orderTenExampleKernel_depends_on_oldest_coord`: explicit 10th-order
  binary Markov kernel instantiating `IsOrderTenExampleSpec` with genuine dependence on the oldest
  memory coordinate `x 0`.
* `Papers.arxiv_2601_06674.maxContextOrder_of_isOrderTenExampleSpec`,
  `Papers.arxiv_2601_06674.skeleton_of_isOrderTenExampleSpec`,
  `Papers.arxiv_2601_06674.treeLeaves_skeletonDeterminationTree_of_isOrderTenExampleSpec`,
  `Papers.arxiv_2601_06674.skeletonOrder_of_isOrderTenExampleSpec`: exact context orders,
  5-branch skeleton $\mathcal{S}$, algorithmic leaf output, and skeleton order $K = 3$.
* `Papers.arxiv_2601_06674.skeletonMatrix_eq_one_iff_of_isOrderTenExampleSpec`,
  `Papers.arxiv_2601_06674.skeletonMatrix_table_of_isOrderTenExampleSpec`,
  `Papers.arxiv_2601_06674.reducedMatrix_row_support_card_le_two`,
  `Papers.arxiv_2601_06674.skeletonMatrix_col_101_eq_zero_of_isOrderTenExampleSpec`,
  `Papers.arxiv_2601_06674.skeletonMatrix_pow_three_col_zero_eq_one_of_isOrderTenExampleSpec`,
  `Papers.arxiv_2601_06674.skeletonMatrix_sum_pow_col_zero_eq_one_of_isOrderTenExampleSpec`:
  explicit characterization and row-by-row table of the $8 \times 8$ skeleton matrix $\mathbb{M}$,
  at-most-2 positive entries per row bound for `reducedMatrix`, its all-zero `101` column, and
  its all-ones `000` column at power $3$ and in $\sum_{n=1}^{8} \mathbb{M}^n$.
* `Papers.arxiv_2601_06674.orderTenSkeletonClosedClass`,
  `Papers.arxiv_2601_06674.boolClosedClasses_skeletonMatrix_of_isOrderTenExampleSpec`,
  `Papers.arxiv_2601_06674.boolClassPeriod_skeletonMatrix_of_isOrderTenExampleSpec`,
  `Papers.arxiv_2601_06674.boolClosedClasses_reducedMatrix_of_isOrderTenExampleSpec`,
  `Papers.arxiv_2601_06674.boolClassPeriod_reducedMatrix_of_isOrderTenExampleSpec`,
  `Papers.arxiv_2601_06674.boolTransientStates_nonempty_of_isOrderTenExampleSpec`,
  `Papers.arxiv_2601_06674.IsEssentiallyIrreducibleOrder.of_isOrderTenExampleSpec`,
  `Papers.arxiv_2601_06674.existsUnique_invariant_probabilityMeasure_of_isOrderTenExampleSpec`,
  `Papers.arxiv_2601_06674.not_isIrreducible_reducedMatrix_of_isOrderTenExampleSpec`: exact
  7-state closed class of $\mathbb{M}$, lifted recurrent class and period $1$ on $A^{10}$, nonempty
  transient state set, essential irreducibility, unique stationary distribution, and reducibility.
* `Papers.arxiv_2601_06674.orderTenExampleKernel_summary`: unconditional master theorem collecting
  all structural, algorithmic, cardinal, and classification conclusions on `orderTenExampleKernel`.

## Source correspondence

* `main.tex` (Section 4, lines 328–333, Figure ,
  lines 337–366):
  `Papers.arxiv_2601_06674.IsOrderTenExampleSpec`,
  `Papers.arxiv_2601_06674.nodeCondProb_of_isOrderTenExampleSpec`,
  `Papers.arxiv_2601_06674.orderTenExampleKernel`,
  `Papers.arxiv_2601_06674.isOrderTenExampleSpec_orderTenExampleKernel`,
  `Papers.arxiv_2601_06674.orderTenExampleKernel_depends_on_oldest_coord`.
* `main.tex` (Section 4, line 335, Figure ,
  lines 371–389):
  `Papers.arxiv_2601_06674.maxContextOrder_of_isOrderTenExampleSpec`,
  `Papers.arxiv_2601_06674.skeleton_of_isOrderTenExampleSpec`,
  `Papers.arxiv_2601_06674.treeLeaves_skeletonDeterminationTree_of_isOrderTenExampleSpec`,
  `Papers.arxiv_2601_06674.skeletonOrder_of_isOrderTenExampleSpec`.
* `main.tex` (Section 4, line 335, Figure ,
  lines 390–395, `esqueleto_1.pdf`):
  `Papers.arxiv_2601_06674.skeletonMatrix_eq_one_iff_of_isOrderTenExampleSpec`,
  `Papers.arxiv_2601_06674.skeletonMatrix_table_of_isOrderTenExampleSpec`,
  `Papers.arxiv_2601_06674.reducedMatrix_row_support_card_le_two`,
  `Papers.arxiv_2601_06674.skeletonMatrix_col_101_eq_zero_of_isOrderTenExampleSpec`,
  `Papers.arxiv_2601_06674.skeletonMatrix_pow_three_col_zero_eq_one_of_isOrderTenExampleSpec`,
  `Papers.arxiv_2601_06674.orderTenSkeletonClosedClass`,
  `Papers.arxiv_2601_06674.boolClosedClasses_skeletonMatrix_of_isOrderTenExampleSpec`,
  `Papers.arxiv_2601_06674.boolClosedClasses_reducedMatrix_of_isOrderTenExampleSpec`,
  `Papers.arxiv_2601_06674.IsEssentiallyIrreducibleOrder.of_isOrderTenExampleSpec`,
  `Papers.arxiv_2601_06674.existsUnique_invariant_probabilityMeasure_of_isOrderTenExampleSpec`,
  `Papers.arxiv_2601_06674.not_isIrreducible_reducedMatrix_of_isOrderTenExampleSpec`,
  `Papers.arxiv_2601_06674.orderTenExampleKernel_summary`.
-/

public section

namespace Papers.arxiv_2601_06674

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Matrix Papers.arxiv_2601_06674

/-! ### Tenth-Order Binary Chain Specification and Concrete Genuine Kernel -/

/-- Specification for the 10th-order binary Markov chain family on `Fin 2` in which trailing
contexts `[1, 0]` (`x 8 = 1 ∧ x 9 = 0`) and `[1, 1, 1]` (`x 7 = 1 ∧ x 8 = 1 ∧ x 9 = 1`)
deterministically force transition to `0` (`p x 0 = 1 ∧ p x 1 = 0`) and all other contexts assign
probabilities strictly between `0` and `1` to both `0` and `1`. -/
def IsOrderTenExampleSpec (p : (Fin 10 → Fin 2) → Fin 2 → ℝ) : Prop :=
  IsOrderMarkovKernel p ∧
    ∀ x : Fin 10 → Fin 2,
      if (x 8 = 1 ∧ x 9 = 0) ∨ (x 7 = 1 ∧ x 8 = 1 ∧ x 9 = 1) then
        p x 0 = 1 ∧ p x 1 = 0
      else
        0 < p x 0 ∧ p x 0 < 1 ∧ 0 < p x 1 ∧ p x 1 < 1

theorem isOrderTenExampleSpec_def (p : (Fin 10 → Fin 2) → Fin 2 → ℝ) :
    IsOrderTenExampleSpec p ↔
      IsOrderMarkovKernel p ∧
        ∀ x : Fin 10 → Fin 2,
          if (x 8 = 1 ∧ x 9 = 0) ∨ (x 7 = 1 ∧ x 8 = 1 ∧ x 9 = 1) then
            p x 0 = 1 ∧ p x 1 = 0
          else
            0 < p x 0 ∧ p x 0 < 1 ∧ 0 < p x 1 ∧ p x 1 < 1 :=
  Iff.rfl

/-- Every kernel satisfying `IsOrderTenExampleSpec` is a valid 10th-order Markov kernel. -/
theorem IsOrderTenExampleSpec.isOrderMarkovKernel {p : (Fin 10 → Fin 2) → Fin 2 → ℝ}
    (hp : IsOrderTenExampleSpec p) : IsOrderMarkovKernel p :=
  hp.1

/-- Under `IsOrderTenExampleSpec`, transitions toward `0` have strictly positive probability from
every context `x : Fin 10 → Fin 2`. -/
theorem IsOrderTenExampleSpec.pos_zero {p : (Fin 10 → Fin 2) → Fin 2 → ℝ}
    (hp : IsOrderTenExampleSpec p) (x : Fin 10 → Fin 2) : 0 < p x 0 := by
  have hx := hp.2 x
  split_ifs at hx with h
  · linarith [hx.1]
  · exact hx.1

/-- Under `IsOrderTenExampleSpec`, `p x 1 = 0` holds if and only if `x` ends in `[1, 0]` or
`[1, 1, 1]`. -/
theorem IsOrderTenExampleSpec.apply_one_eq_zero_iff {p : (Fin 10 → Fin 2) → Fin 2 → ℝ}
    (hp : IsOrderTenExampleSpec p) (x : Fin 10 → Fin 2) :
    p x 1 = 0 ↔ (x 8 = 1 ∧ x 9 = 0) ∨ (x 7 = 1 ∧ x 8 = 1 ∧ x 9 = 1) := by
  have hx := hp.2 x
  split_ifs at hx with h
  · exact ⟨fun _ ↦ h, fun _ ↦ hx.2⟩
  · exact ⟨fun h0 ↦ absurd h0 (ne_of_gt hx.2.2.1), fun h' ↦ absurd h' h⟩

/-- Under `IsOrderTenExampleSpec`, `0 < p x 1` holds if and only if `x` ends in neither `[1, 0]`
nor `[1, 1, 1]`. -/
theorem IsOrderTenExampleSpec.apply_one_pos_iff {p : (Fin 10 → Fin 2) → Fin 2 → ℝ}
    (hp : IsOrderTenExampleSpec p) (x : Fin 10 → Fin 2) :
    0 < p x 1 ↔ ¬ ((x 8 = 1 ∧ x 9 = 0) ∨ (x 7 = 1 ∧ x 8 = 1 ∧ x 9 = 1)) := by
  have hnn := hp.isOrderMarkovKernel.nonneg x 1
  rw [← hp.apply_one_eq_zero_iff x]
  exact ⟨fun hpos h0 ↦ absurd h0 (ne_of_gt hpos), fun hne ↦ lt_of_le_of_ne hnn (Ne.symm hne)⟩

/-- Under any full-support initial probability distribution `ν` on `Fin 10 → Fin 2`,
`nodeCondProb` equals `1` toward `0` (and `0` toward `1`) at `[1, 0]` and `[1, 1, 1]`, and
lies strictly in `(0, 1)` on every full-length branch `List.ofFn x` not ending in `[1, 0]`
or `[1, 1, 1]`. -/
theorem nodeCondProb_of_isOrderTenExampleSpec
    {p : (Fin 10 → Fin 2) → Fin 2 → ℝ} (hp : IsOrderTenExampleSpec p)
    (ν : Measure (Fin 10 → Fin 2)) [IsProbabilityMeasure ν]
    (hν : ∀ x : Fin 10 → Fin 2, ν {x} ≠ 0) :
    nodeCondProb (by decide : 1 ≤ 10) hp.isOrderMarkovKernel ν [1, 0] (by decide) 0 = 1 ∧
      nodeCondProb (by decide : 1 ≤ 10) hp.isOrderMarkovKernel ν [1, 0] (by decide) 1 = 0 ∧
      nodeCondProb (by decide : 1 ≤ 10) hp.isOrderMarkovKernel ν
        [1, 1, 1] (by decide) 0 = 1 ∧
      nodeCondProb (by decide : 1 ≤ 10) hp.isOrderMarkovKernel ν
        [1, 1, 1] (by decide) 1 = 0 ∧
      ∀ x : Fin 10 → Fin 2,
        ¬ ((x 8 = 1 ∧ x 9 = 0) ∨ (x 7 = 1 ∧ x 8 = 1 ∧ x 9 = 1)) →
        ∀ a : Fin 2,
          0 < nodeCondProb (by decide : 1 ≤ 10) hp.isOrderMarkovKernel ν
            (List.ofFn x) (by simp) a ∧
          nodeCondProb (by decide : 1 ≤ 10) hp.isOrderMarkovKernel ν
            (List.ofFn x) (by simp) a < 1 := by
  have h10_coords : ∀ z : Fin (10 - ([1, 0] : List (Fin 2)).length) → Fin 2,
      let y := joinListSuffix ([1, 0] : List (Fin 2)) (by decide) z
      y 8 = 1 ∧ y 9 = 0 := fun z ↦ by
    refine ⟨?_, ?_⟩ <;>
    · rw [joinListSuffix_def, joinSuffix_def]
      dsimp only
      rw [dite_eq_right_of_eq_false (eq_false (by decide))]
      rfl
  have h111_coords : ∀ z : Fin (10 - ([1, 1, 1] : List (Fin 2)).length) → Fin 2,
      let y := joinListSuffix ([1, 1, 1] : List (Fin 2)) (by decide) z
      y 7 = 1 ∧ y 8 = 1 ∧ y 9 = 1 := fun z ↦ by
    refine ⟨?_, ?_, ?_⟩ <;>
    · rw [joinListSuffix_def, joinSuffix_def]
      dsimp only
      rw [dite_eq_right_of_eq_false (eq_false (by decide))]
      rfl
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · refine nodeCondProb_eq_one_of_forall_eq_one (by decide : 1 ≤ 10)
      hp.isOrderMarkovKernel ν hν (by decide) 0 fun z ↦ ?_
    obtain ⟨h8, h9⟩ := h10_coords z
    have hspec := hp.2 (joinListSuffix [1, 0] (by decide) z)
    simp only [h8, h9, and_self, true_or, ↓reduceIte] at hspec
    exact hspec.1
  · refine nodeCondProb_eq_zero_of_forall_eq_zero (by decide : 1 ≤ 10)
      hp.isOrderMarkovKernel ν (by decide) 1 fun z ↦ ?_
    obtain ⟨h8, h9⟩ := h10_coords z
    exact (hp.apply_one_eq_zero_iff _).mpr (Or.inl ⟨h8, h9⟩)
  · refine nodeCondProb_eq_one_of_forall_eq_one (by decide : 1 ≤ 10)
      hp.isOrderMarkovKernel ν hν (by decide) 0 fun z ↦ ?_
    obtain ⟨h7, h8, h9⟩ := h111_coords z
    have hspec := hp.2 (joinListSuffix [1, 1, 1] (by decide) z)
    simp only [h7, h8, h9, and_self, or_true, ↓reduceIte] at hspec
    exact hspec.1
  · refine nodeCondProb_eq_zero_of_forall_eq_zero (by decide : 1 ≤ 10)
      hp.isOrderMarkovKernel ν (by decide) 1 fun z ↦ ?_
    obtain ⟨h7, h8, h9⟩ := h111_coords z
    exact (hp.apply_one_eq_zero_iff _).mpr (Or.inr ⟨h7, h8, h9⟩)
  · intro x hnot a
    rw [nodeCondProb_ofFn (by decide : 1 ≤ 10) hp.isOrderMarkovKernel ν x (by simp) a (hν x)]
    have hspec := hp.2 x
    simp only [hnot, ↓reduceIte] at hspec
    fin_cases a
    · exact ⟨ENNReal.ofReal_pos.mpr hspec.1, ENNReal.ofReal_lt_one.mpr hspec.2.1⟩
    · exact ⟨ENNReal.ofReal_pos.mpr hspec.2.2.1, ENNReal.ofReal_lt_one.mpr hspec.2.2.2⟩

/-- Concrete 10th-order binary Markov transition kernel satisfying `IsOrderTenExampleSpec`, using
transition probabilities `(1/3, 2/3)` when `x 0 = 0` and `(2/3, 1/3)` when `x 0 = 1` outside the
forced branches `[1, 0]` and `[1, 1, 1]`. -/
noncomputable def orderTenExampleKernel (x : Fin 10 → Fin 2) (a : Fin 2) : ℝ :=
  if (x 8 = 1 ∧ x 9 = 0) ∨ (x 7 = 1 ∧ x 8 = 1 ∧ x 9 = 1) then
    if a = 0 then 1 else 0
  else if a = 0 then
    if x 0 = 0 then 1 / 3 else 2 / 3
  else
    if x 0 = 0 then 2 / 3 else 1 / 3

theorem orderTenExampleKernel_def (x : Fin 10 → Fin 2) (a : Fin 2) :
    orderTenExampleKernel x a =
      if (x 8 = 1 ∧ x 9 = 0) ∨ (x 7 = 1 ∧ x 8 = 1 ∧ x 9 = 1) then
        if a = 0 then 1 else 0
      else if a = 0 then
        if x 0 = 0 then 1 / 3 else 2 / 3
      else
        if x 0 = 0 then 2 / 3 else 1 / 3 := by
  unfold orderTenExampleKernel; rfl

/-- `orderTenExampleKernel` is a valid 10th-order Markov kernel on `Fin 2`. -/
theorem isOrderMarkovKernel_orderTenExampleKernel : IsOrderMarkovKernel orderTenExampleKernel := by
  rw [isOrderMarkovKernel_def]
  refine ⟨fun x a ↦ ?_, fun x ↦ ?_⟩
  · rw [orderTenExampleKernel_def]
    split_ifs <;> norm_num
  · rw [Fin.sum_univ_two, orderTenExampleKernel_def, orderTenExampleKernel_def]
    by_cases h : (x 8 = 1 ∧ x 9 = 0) ∨ (x 7 = 1 ∧ x 8 = 1 ∧ x 9 = 1)
    · simp [h]
    · by_cases hx0 : x 0 = 0 <;> simp [h, hx0] <;> norm_num

/-- `orderTenExampleKernel` satisfies `IsOrderTenExampleSpec`. -/
theorem isOrderTenExampleSpec_orderTenExampleKernel :
    IsOrderTenExampleSpec orderTenExampleKernel := by
  refine ⟨isOrderMarkovKernel_orderTenExampleKernel, fun x ↦ ?_⟩
  split_ifs with h
  · simp [orderTenExampleKernel_def, h]
  · by_cases hx0 : x 0 = 0 <;> simp [orderTenExampleKernel_def, h, hx0] <;> norm_num

/-- `orderTenExampleKernel` genuinely depends on the oldest coordinate `x 0`: there exist two
length-`10` histories sharing the same length-`9` trailing suffix with distinct transition
probabilities. -/
theorem orderTenExampleKernel_depends_on_oldest_coord :
    ∃ x y : Fin 10 → Fin 2,
      suffixWord (by decide : 9 ≤ 10) x = suffixWord (by decide : 9 ≤ 10) y ∧
        orderTenExampleKernel x 0 ≠ orderTenExampleKernel y 0 := by
  let x : Fin 10 → Fin 2 := fun _ ↦ 0
  let y : Fin 10 → Fin 2 := fun i ↦ if i = 0 then 1 else 0
  refine ⟨x, y, funext fun j ↦ ?_, ?_⟩
  · rw [suffixWord_apply, suffixWord_apply]
    have hne : (⟨10 - 9 + j.1, by omega⟩ : Fin 10) ≠ 0 := by
      intro h
      have hv := congrArg Fin.val h
      dsimp at hv
      omega
    simp [x, y, hne]
  · norm_num [orderTenExampleKernel_def, x, y]

/-! ### Exact Skeleton, Algorithm Output, and Skeleton Order ($K = 3$) -/

section SkeletonStructure

private lemma joinSuffix_coord_lt {i : ℕ} (hi : i ≤ 10) (y : Fin (10 - i) → Fin 2)
    (u : Fin i → Fin 2) (k : Fin 10) (hk : k.1 < 10 - i) :
    joinSuffix hi y u k = y ⟨k.1, hk⟩ := by
  rw [joinSuffix_def]
  dsimp only
  rw [dite_eq_left_of_eq_true (eq_true hk)]

private lemma joinSuffix_coord_ge {i : ℕ} (hi : i ≤ 10) (y : Fin (10 - i) → Fin 2)
    (u : Fin i → Fin 2) (k : Fin 10) (hk : ¬ k.1 < 10 - i) :
    joinSuffix hi y u k = u ⟨k.1 - (10 - i), by omega⟩ := by
  rw [joinSuffix_def]
  dsimp only
  rw [dite_eq_right_of_eq_false (eq_false hk)]

private lemma not_isSuffixDetermined_one_len_one {p : (Fin 10 → Fin 2) → Fin 2 → ℝ}
    (hp : IsOrderTenExampleSpec p) (x : Fin 10 → Fin 2) :
    ¬ IsSuffixDetermined p x 1 1 := by
  rw [isSuffixDetermined_def]
  rintro ⟨hi, hzero | hpos⟩
  · have h := (hp.apply_one_eq_zero_iff _).mp (hzero (fun _ ↦ 0))
    have hz7 : joinSuffix hi (fun _ ↦ 0) (suffixWord hi x) 7 = 0 :=
      joinSuffix_coord_lt hi _ _ 7 (by decide)
    have hz8 : joinSuffix hi (fun _ ↦ 0) (suffixWord hi x) 8 = 0 :=
      joinSuffix_coord_lt hi _ _ 8 (by decide)
    rcases h with ⟨h1, -⟩ | ⟨h1, -, -⟩ <;> simp [hz7, hz8] at h1
  · have h := (hp.apply_one_pos_iff _).mp (hpos (fun _ ↦ 1))
    have hz7 : joinSuffix hi (fun _ ↦ 1) (suffixWord hi x) 7 = 1 :=
      joinSuffix_coord_lt hi _ _ 7 (by decide)
    have hz8 : joinSuffix hi (fun _ ↦ 1) (suffixWord hi x) 8 = 1 :=
      joinSuffix_coord_lt hi _ _ 8 (by decide)
    have hz9 : joinSuffix hi (fun _ ↦ 1) (suffixWord hi x) 9 = x 9 := by
      rw [joinSuffix_coord_ge hi _ _ 9 (by decide), suffixWord_apply]
      exact congrArg x (Fin.ext rfl)
    rcases Fin.exists_fin_two.mp ⟨x 9, rfl⟩ with hx9 | hx9
    · exact h (Or.inl ⟨hz8, hz9.trans hx9⟩)
    · exact h (Or.inr ⟨hz7, hz8, hz9.trans hx9⟩)

private lemma isSuffixDetermined_one_len_two_iff {p : (Fin 10 → Fin 2) → Fin 2 → ℝ}
    (hp : IsOrderTenExampleSpec p) (x : Fin 10 → Fin 2) :
    IsSuffixDetermined p x 1 2 ↔ ¬ (x 8 = 1 ∧ x 9 = 1) := by
  have hi : 2 ≤ 10 := by decide
  have hz8 : ∀ y : Fin (10 - 2) → Fin 2, joinSuffix hi y (suffixWord hi x) 8 = x 8 := fun y ↦ by
    rw [joinSuffix_coord_ge hi y _ 8 (by decide), suffixWord_apply]
    exact congrArg x (Fin.ext rfl)
  have hz9 : ∀ y : Fin (10 - 2) → Fin 2, joinSuffix hi y (suffixWord hi x) 9 = x 9 := fun y ↦ by
    rw [joinSuffix_coord_ge hi y _ 9 (by decide), suffixWord_apply]
    exact congrArg x (Fin.ext rfl)
  rw [isSuffixDetermined_def]
  constructor
  · rintro ⟨_, hzero | hpos⟩ ⟨hx8, hx9⟩
    · have h := (hp.apply_one_eq_zero_iff _).mp (hzero (fun _ ↦ 0))
      have hz7 : joinSuffix hi (fun _ ↦ 0) (suffixWord hi x) 7 = 0 :=
        joinSuffix_coord_lt hi _ _ 7 (by decide)
      rcases h with ⟨_, h9⟩ | ⟨h7, _, _⟩
      · rw [hz9, hx9] at h9; exact absurd h9 (by decide)
      · rw [hz7] at h7; exact absurd h7 (by decide)
    · have h := (hp.apply_one_pos_iff _).mp (hpos (fun _ ↦ 1))
      have hz7 : joinSuffix hi (fun _ ↦ 1) (suffixWord hi x) 7 = 1 :=
        joinSuffix_coord_lt hi _ _ 7 (by decide)
      exact h (Or.inr ⟨hz7, (hz8 _).trans hx8, (hz9 _).trans hx9⟩)
  · intro hnot11
    refine ⟨hi, ?_⟩
    by_cases h10 : x 8 = 1 ∧ x 9 = 0
    · exact Or.inl fun y ↦ (hp.apply_one_eq_zero_iff _).mpr
        (Or.inl ⟨(hz8 y).trans h10.1, (hz9 y).trans h10.2⟩)
    · refine Or.inr fun y ↦ (hp.apply_one_pos_iff _).mpr ?_
      rintro (⟨h8, h9⟩ | ⟨_, h8, h9⟩)
      · exact h10 ⟨(hz8 y).symm.trans h8, (hz9 y).symm.trans h9⟩
      · exact hnot11 ⟨(hz8 y).symm.trans h8, (hz9 y).symm.trans h9⟩

private lemma isSuffixDetermined_one_len_three {p : (Fin 10 → Fin 2) → Fin 2 → ℝ}
    (hp : IsOrderTenExampleSpec p) (x : Fin 10 → Fin 2) :
    IsSuffixDetermined p x 1 3 := by
  have hi : 3 ≤ 10 := by decide
  have hz7 : ∀ y : Fin (10 - 3) → Fin 2, joinSuffix hi y (suffixWord hi x) 7 = x 7 := fun y ↦ by
    rw [joinSuffix_coord_ge hi y _ 7 (by decide), suffixWord_apply]
    exact congrArg x (Fin.ext rfl)
  have hz8 : ∀ y : Fin (10 - 3) → Fin 2, joinSuffix hi y (suffixWord hi x) 8 = x 8 := fun y ↦ by
    rw [joinSuffix_coord_ge hi y _ 8 (by decide), suffixWord_apply]
    exact congrArg x (Fin.ext rfl)
  have hz9 : ∀ y : Fin (10 - 3) → Fin 2, joinSuffix hi y (suffixWord hi x) 9 = x 9 := fun y ↦ by
    rw [joinSuffix_coord_ge hi y _ 9 (by decide), suffixWord_apply]
    exact congrArg x (Fin.ext rfl)
  rw [isSuffixDetermined_def]
  refine ⟨hi, ?_⟩
  by_cases hforb : (x 8 = 1 ∧ x 9 = 0) ∨ (x 7 = 1 ∧ x 8 = 1 ∧ x 9 = 1)
  · refine Or.inl fun y ↦ (hp.apply_one_eq_zero_iff _).mpr ?_
    rcases hforb with ⟨h8, h9⟩ | ⟨h7, h8, h9⟩
    · exact Or.inl ⟨(hz8 y).trans h8, (hz9 y).trans h9⟩
    · exact Or.inr ⟨(hz7 y).trans h7, (hz8 y).trans h8, (hz9 y).trans h9⟩
  · refine Or.inr fun y ↦ (hp.apply_one_pos_iff _).mpr ?_
    rintro (⟨h8, h9⟩ | ⟨h7, h8, h9⟩)
    · exact hforb (Or.inl ⟨(hz8 y).symm.trans h8, (hz9 y).symm.trans h9⟩)
    · exact hforb (Or.inr ⟨(hz7 y).symm.trans h7, (hz8 y).symm.trans h8, (hz9 y).symm.trans h9⟩)

/-- For any kernel satisfying `IsOrderTenExampleSpec`, the maximal context order at `x` equals `2`
when `x` ends in `[1, 1]` and `1` otherwise. -/
theorem maxContextOrder_of_isOrderTenExampleSpec {p : (Fin 10 → Fin 2) → Fin 2 → ℝ}
    (hp : IsOrderTenExampleSpec p) (x : Fin 10 → Fin 2) :
    maxContextOrder p x = if x 8 = 1 ∧ x 9 = 1 then 2 else 1 := by
  have hm : 1 ≤ 10 := by decide
  have hnn := hp.isOrderMarkovKernel.nonneg x
  have h0 : contextOrder p x 0 = 0 :=
    (contextOrder_eq_zero_iff hm (hnn 0)).mpr
      ((isSuffixDetermined_def p x 0 1).mpr ⟨hm, Or.inr fun _ ↦ hp.pos_zero _⟩)
  have hmax : maxContextOrder p x = contextOrder p x 1 := by
    apply le_antisymm
    · rw [maxContextOrder_def]
      refine Finset.sup_le fun a _ ↦ ?_
      fin_cases a
      · simp [h0]
      · exact le_rfl
    · exact contextOrder_le_maxContextOrder p x 1
  rw [hmax]
  have hnot0 : ¬ contextOrder p x 1 ≤ 0 := by
    rw [contextOrder_le_iff hm (hnn 1) (by decide)]
    exact not_isSuffixDetermined_one_len_one hp x
  have hle2 : contextOrder p x 1 ≤ 2 :=
    (contextOrder_le_iff hm (hnn 1) (by decide)).mpr (isSuffixDetermined_one_len_three hp x)
  by_cases h11 : x 8 = 1 ∧ x 9 = 1
  · have hnot1 : ¬ contextOrder p x 1 ≤ 1 := by
      rw [contextOrder_le_iff hm (hnn 1) (by decide), isSuffixDetermined_one_len_two_iff hp x]
      exact not_not.mpr h11
    simp only [h11, and_self, ↓reduceIte]
    omega
  · have hle1 : contextOrder p x 1 ≤ 1 := by
      rw [contextOrder_le_iff hm (hnn 1) (by decide), isSuffixDetermined_one_len_two_iff hp x]
      exact h11
    simp only [h11, ↓reduceIte]
    omega

private lemma wordSuffixList_two_eq (x : Fin 10 → Fin 2) :
    wordSuffixList 2 x = [x 8, x 9] := by
  rw [wordSuffixList_eq_ofFn_suffixWord (by decide : 2 ≤ 10) x]
  simp [List.ofFn_succ]

private lemma wordSuffixList_three_eq (x : Fin 10 → Fin 2) :
    wordSuffixList 3 x = [x 7, x 8, x 9] := by
  rw [wordSuffixList_eq_ofFn_suffixWord (by decide : 3 ≤ 10) x]
  simp [List.ofFn_succ]

/-- Every kernel satisfying `IsOrderTenExampleSpec` has the 5-branch skeleton
`{[0, 0], [1, 0], [0, 1], [0, 1, 1], [1, 1, 1]}`. -/
theorem skeleton_of_isOrderTenExampleSpec {p : (Fin 10 → Fin 2) → Fin 2 → ℝ}
    (hp : IsOrderTenExampleSpec p) :
    skeleton p = ({[0, 0], [1, 0], [0, 1], [0, 1, 1], [1, 1, 1]} : Set (List (Fin 2))) := by
  ext w
  rw [mem_skeleton_iff (by decide : 1 ≤ 10)]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨x, rfl⟩
    rw [maxContextOrder_of_isOrderTenExampleSpec hp x]
    by_cases h11 : x 8 = 1 ∧ x 9 = 1
    · simp only [h11, and_self, ↓reduceIte]
      rw [show (1 : ℕ) + 2 = 3 from rfl, wordSuffixList_three_eq]
      rcases Fin.exists_fin_two.mp ⟨x 7, rfl⟩ with hx7 | hx7
      · exact Or.inr (Or.inr (Or.inr (Or.inl (by simp [hx7, h11]))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (by simp [hx7, h11]))))
    · simp only [h11, ↓reduceIte]
      rw [show (1 : ℕ) + 1 = 2 from rfl, wordSuffixList_two_eq]
      rcases Fin.exists_fin_two.mp ⟨x 8, rfl⟩ with hx8 | hx8 <;>
        rcases Fin.exists_fin_two.mp ⟨x 9, rfl⟩ with hx9 | hx9
      · exact Or.inl (by simp [hx8, hx9])
      · exact Or.inr (Or.inr (Or.inl (by simp [hx8, hx9])))
      · exact Or.inr (Or.inl (by simp [hx8, hx9]))
      · exact absurd ⟨hx8, hx9⟩ h11
  · let mkX (b₇ b₈ b₉ : Fin 2) : Fin 10 → Fin 2 :=
      fun i ↦ if i = 7 then b₇ else if i = 8 then b₈ else if i = 9 then b₉ else 0
    rintro (rfl | rfl | rfl | rfl | rfl)
    · refine ⟨mkX 0 0 0, ?_⟩
      rw [maxContextOrder_of_isOrderTenExampleSpec hp]
      simp [mkX, wordSuffixList_two_eq]
    · refine ⟨mkX 0 1 0, ?_⟩
      rw [maxContextOrder_of_isOrderTenExampleSpec hp]
      simp [mkX, wordSuffixList_two_eq]
    · refine ⟨mkX 0 0 1, ?_⟩
      rw [maxContextOrder_of_isOrderTenExampleSpec hp]
      simp [mkX, wordSuffixList_two_eq]
    · refine ⟨mkX 0 1 1, ?_⟩
      rw [maxContextOrder_of_isOrderTenExampleSpec hp]
      simp [mkX, wordSuffixList_three_eq]
    · refine ⟨mkX 1 1 1, ?_⟩
      rw [maxContextOrder_of_isOrderTenExampleSpec hp]
      simp [mkX, wordSuffixList_three_eq]

/-- Running `skeletonDeterminationTree` on any kernel satisfying `IsOrderTenExampleSpec` produces
leaves `{[0, 0], [1, 0], [0, 1], [0, 1, 1], [1, 1, 1]}`. -/
theorem treeLeaves_skeletonDeterminationTree_of_isOrderTenExampleSpec
    {p : (Fin 10 → Fin 2) → Fin 2 → ℝ} (hp : IsOrderTenExampleSpec p) :
    treeLeaves (Fin 2) (skeletonDeterminationTree p) =
      ({[0, 0], [1, 0], [0, 1], [0, 1, 1], [1, 1, 1]} : Finset (List (Fin 2))) := by
  apply Finset.coe_inj.mp
  rw [coe_treeLeaves_skeletonDeterminationTree_eq_skeleton (by decide : 1 ≤ 10)
      hp.isOrderMarkovKernel.nonneg,
    skeleton_of_isOrderTenExampleSpec hp]
  simp

/-- Every kernel satisfying `IsOrderTenExampleSpec` has skeleton order `3`. -/
theorem skeletonOrder_of_isOrderTenExampleSpec {p : (Fin 10 → Fin 2) → Fin 2 → ℝ}
    (hp : IsOrderTenExampleSpec p) :
    skeletonOrder p = 3 := by
  rw [← sup_length_treeLeaves_skeletonDeterminationTree (by decide : 1 ≤ 10)
      hp.isOrderMarkovKernel.nonneg,
    treeLeaves_skeletonDeterminationTree_of_isOrderTenExampleSpec hp]
  decide

end SkeletonStructure

/-! ### Explicit $8 \times 8$ Skeleton Matrix, Closed Class, and Chain Classification -/

section MatrixAndClassification

/-- Entrywise characterization of the $8 \times 8$ Boolean skeleton matrix `skeletonMatrix p` under
`IsOrderTenExampleSpec`: a one-step transition `u → shiftAppend u a` equals `1` if and only if it
does not append `1` to a context ending in `[1, 0]` or equal to `[1, 1, 1]`. -/
theorem skeletonMatrix_eq_one_iff_of_isOrderTenExampleSpec {p : (Fin 10 → Fin 2) → Fin 2 → ℝ}
    (hp : IsOrderTenExampleSpec p) (u v : Fin (skeletonOrder p) → Fin 2) :
    skeletonMatrix p u v = 1 ↔
      ∃ a : Fin 2, shiftAppend u a = v ∧
        ¬ (a = 1 ∧
          ((u ⟨1, by have := skeletonOrder_of_isOrderTenExampleSpec hp; omega⟩ = 1 ∧
              u ⟨2, by have := skeletonOrder_of_isOrderTenExampleSpec hp; omega⟩ = 0) ∨
            (u ⟨0, by have := skeletonOrder_of_isOrderTenExampleSpec hp; omega⟩ = 1 ∧
              u ⟨1, by have := skeletonOrder_of_isOrderTenExampleSpec hp; omega⟩ = 1 ∧
              u ⟨2, by have := skeletonOrder_of_isOrderTenExampleSpec hp; omega⟩ = 1))) := by
  have hK : skeletonOrder p = 3 := skeletonOrder_of_isOrderTenExampleSpec hp
  have hKle : skeletonOrder p ≤ 10 := skeletonOrder_le_order p
  rw [skeletonMatrix_eq_one_iff]
  refine exists_congr fun a ↦ and_congr_right fun _ ↦ ?_
  have hz_coords : ∀ y : Fin (10 - skeletonOrder p) → Fin 2,
      joinSuffix hKle y u 7 = u ⟨0, by omega⟩ ∧
        joinSuffix hKle y u 8 = u ⟨1, by omega⟩ ∧
        joinSuffix hKle y u 9 = u ⟨2, by omega⟩ := fun y ↦
    ⟨(joinSuffix_coord_ge hKle y u 7 (by omega)).trans (congrArg u (Fin.ext (by dsimp; omega))),
      (joinSuffix_coord_ge hKle y u 8 (by omega)).trans (congrArg u (Fin.ext (by dsimp; omega))),
      (joinSuffix_coord_ge hKle y u 9 (by omega)).trans (congrArg u (Fin.ext (by dsimp; omega)))⟩
  rcases Fin.exists_fin_two.mp ⟨a, rfl⟩ with rfl | rfl
  · simp [hp.pos_zero]
  · simp only [true_and]
    constructor
    · intro hall
      obtain ⟨hz7, hz8, hz9⟩ := hz_coords (fun _ ↦ 0)
      have hpos := (hp.apply_one_pos_iff _).mp (hall (fun _ ↦ 0))
      rwa [hz7, hz8, hz9] at hpos
    · intro hnot y
      obtain ⟨hz7, hz8, hz9⟩ := hz_coords y
      rw [hp.apply_one_pos_iff, hz7, hz8, hz9]
      exact hnot

/-- Row-by-row entry characterization of the $8 \times 8$ skeleton matrix `skeletonMatrix p`
matching Figure `\ref{matrix}` (`esqueleto_1.pdf`): for every
`u v : Fin (skeletonOrder p) → Fin 2`, `skeletonMatrix p u v = 1` iff `v` shifts `(u₁, u₂)` left
and appends either `0`, or `1` when `(u₁, u₂) ≠ (1, 0)` and `(u₀, u₁, u₂) ≠ (1, 1, 1)`. -/
theorem skeletonMatrix_table_of_isOrderTenExampleSpec
    {p : (Fin 10 → Fin 2) → Fin 2 → ℝ} (hp : IsOrderTenExampleSpec p)
    (u v : Fin (skeletonOrder p) → Fin 2) :
    let hK : skeletonOrder p = 3 := skeletonOrder_of_isOrderTenExampleSpec hp
    let i0 : Fin (skeletonOrder p) := ⟨0, by omega⟩
    let i1 : Fin (skeletonOrder p) := ⟨1, by omega⟩
    let i2 : Fin (skeletonOrder p) := ⟨2, by omega⟩
    skeletonMatrix p u v = 1 ↔
      (v i0 = u i1 ∧ v i1 = u i2) ∧
        (v i2 = 0 ∨ ¬ ((u i1 = 1 ∧ u i2 = 0) ∨ (u i0 = 1 ∧ u i1 = 1 ∧ u i2 = 1))) := by
  dsimp only
  have hK : skeletonOrder p = 3 := skeletonOrder_of_isOrderTenExampleSpec hp
  let i0 : Fin (skeletonOrder p) := ⟨0, by omega⟩
  let i1 : Fin (skeletonOrder p) := ⟨1, by omega⟩
  let i2 : Fin (skeletonOrder p) := ⟨2, by omega⟩
  have hi2 : i2 = ⟨skeletonOrder p - 1, by omega⟩ := Fin.ext (by dsimp [i2]; omega)
  rw [skeletonMatrix_eq_one_iff_of_isOrderTenExampleSpec hp u v]
  constructor
  · rintro ⟨a, hsh, hnot⟩
    have hv0 : v i0 = u i1 := by
      have h0 := congrFun hsh i0
      rw [shiftAppend_apply_lt u a i0 (by dsimp [i0]; omega)] at h0
      exact h0.symm
    have hv1 : v i1 = u i2 := by
      have h1 := congrFun hsh i1
      rw [shiftAppend_apply_lt u a i1 (by dsimp [i1]; omega)] at h1
      exact h1.symm
    have hva : v i2 = a := by
      have h2 := congrFun hsh ⟨skeletonOrder p - 1, by omega⟩
      rw [shiftAppend_apply_last (by omega) u a, ← hi2] at h2
      exact h2.symm
    refine ⟨⟨hv0, hv1⟩, ?_⟩
    rcases Fin.exists_fin_two.mp ⟨a, rfl⟩ with rfl | rfl
    · exact Or.inl hva
    · exact Or.inr fun hforb ↦ hnot ⟨rfl, hforb⟩
  · rintro ⟨⟨hv0, hv1⟩, hv2⟩
    refine ⟨v i2, funext fun j ↦ ?_, fun ⟨hv2_1, hforb⟩ ↦ ?_⟩
    · have hj : j.1 = 0 ∨ j.1 = 1 ∨ j.1 = 2 := by omega
      rcases hj with hj | hj | hj
      · have hj0 : j = i0 := Fin.ext hj
        rw [hj0, shiftAppend_apply_lt u (v i2) i0 (by dsimp [i0]; omega)]
        exact hv0.symm
      · have hj1 : j = i1 := Fin.ext hj
        rw [hj1, shiftAppend_apply_lt u (v i2) i1 (by dsimp [i1]; omega)]
        exact hv1.symm
      · have hj2 : j = ⟨skeletonOrder p - 1, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [hj2, shiftAppend_apply_last (by omega) u (v i2), ← hi2]
    · rcases hv2 with hv2_0 | hnot
      · rw [hv2_0] at hv2_1
        exact absurd hv2_1 (by decide)
      · exact hnot hforb

/-- In `skeletonMatrix p`, the column corresponding to `101` is identically `0`. -/
theorem skeletonMatrix_col_101_eq_zero_of_isOrderTenExampleSpec
    {p : (Fin 10 → Fin 2) → Fin 2 → ℝ} (hp : IsOrderTenExampleSpec p)
    (u v : Fin (skeletonOrder p) → Fin 2)
    (hv0 : v ⟨0, by have := skeletonOrder_of_isOrderTenExampleSpec hp; omega⟩ = 1)
    (hv1 : v ⟨1, by have := skeletonOrder_of_isOrderTenExampleSpec hp; omega⟩ = 0)
    (hv2 : v ⟨2, by have := skeletonOrder_of_isOrderTenExampleSpec hp; omega⟩ = 1) :
    skeletonMatrix p u v = 0 := by
  have hK : skeletonOrder p = 3 := skeletonOrder_of_isOrderTenExampleSpec hp
  by_contra hne
  have hone := BoolSemifield.ne_zero_iff_eq_one.mp hne
  obtain ⟨a, hsh, hnot⟩ := (skeletonMatrix_eq_one_iff_of_isOrderTenExampleSpec hp u v).mp hone
  have ha : a = 1 := by
    have h2 := congrFun hsh ⟨skeletonOrder p - 1, by omega⟩
    rw [shiftAppend_apply_last (by omega) u a] at h2
    exact h2.trans (by convert hv2; omega)
  have hu1 : u ⟨1, by omega⟩ = 1 := by
    have h0 := congrFun hsh ⟨0, by omega⟩
    rw [shiftAppend_apply_lt u a ⟨0, by omega⟩ (by dsimp; omega)] at h0
    exact h0.trans hv0
  have hu2 : u ⟨2, by omega⟩ = 0 := by
    have h1 := congrFun hsh ⟨1, by omega⟩
    rw [shiftAppend_apply_lt u a ⟨1, by omega⟩ (by dsimp; omega)] at h1
    exact h1.trans hv1
  exact hnot ⟨ha, Or.inl ⟨hu1, hu2⟩⟩

private lemma skeletonMatrix_shiftAppend_zero_eq_one {p : (Fin 10 → Fin 2) → Fin 2 → ℝ}
    (hp : IsOrderTenExampleSpec p) (w : Fin (skeletonOrder p) → Fin 2) :
    skeletonMatrix p w (shiftAppend w 0) = 1 :=
  (skeletonMatrix_eq_one_iff_of_isOrderTenExampleSpec hp w (shiftAppend w 0)).mpr
    ⟨0, rfl, by simp⟩

private lemma shiftAppend_three_eq {K : ℕ} (hK : K = 3) (u : Fin K → Fin 2)
    (b₀ b₁ b₂ : Fin 2) :
    shiftAppend (shiftAppend (shiftAppend u b₀) b₁) b₂ =
      fun j ↦ if j.1 = 0 then b₀ else if j.1 = 1 then b₁ else b₂ := by
  funext j
  have hj_cases : j.1 = 0 ∨ j.1 = 1 ∨ j.1 = 2 := by omega
  rcases hj_cases with hj | hj | hj
  · have hj0 : j = ⟨0, by omega⟩ := Fin.ext hj
    rw [hj0]
    dsimp only
    rw [shiftAppend_apply_lt _ _ ⟨0, by omega⟩ (by dsimp; omega),
      shiftAppend_apply_lt _ _ ⟨1, by omega⟩ (by dsimp; omega)]
    have hlast : (⟨2, by omega⟩ : Fin K) = ⟨K - 1, by omega⟩ := Fin.ext (by dsimp; omega)
    rw [hlast, shiftAppend_apply_last (by omega)]
    simp
  · have hj1 : j = ⟨1, by omega⟩ := Fin.ext hj
    rw [hj1]
    dsimp only
    rw [shiftAppend_apply_lt _ _ ⟨1, by omega⟩ (by dsimp; omega)]
    have hlast : (⟨2, by omega⟩ : Fin K) = ⟨K - 1, by omega⟩ := Fin.ext (by dsimp; omega)
    rw [hlast, shiftAppend_apply_last (by omega)]
    simp
  · have hj2 : j = ⟨K - 1, by omega⟩ := Fin.ext (by dsimp; omega)
    rw [hj2, shiftAppend_apply_last (by omega)]
    subst hK
    simp

/-- In `skeletonMatrix p ^ 3`, the column corresponding to `000` (`fun _ ↦ 0`) is all `1`s. -/
theorem skeletonMatrix_pow_three_col_zero_eq_one_of_isOrderTenExampleSpec
    {p : (Fin 10 → Fin 2) → Fin 2 → ℝ} (hp : IsOrderTenExampleSpec p)
    (u : Fin (skeletonOrder p) → Fin 2) :
    (skeletonMatrix p ^ 3) u (fun _ ↦ 0) = 1 := by
  have hK : skeletonOrder p = 3 := skeletonOrder_of_isOrderTenExampleSpec hp
  let w₁ := shiftAppend u 0
  let w₂ := shiftAppend w₁ 0
  let w₃ := shiftAppend w₂ 0
  have hw₃ : w₃ = (fun _ ↦ 0) := by
    dsimp only [w₃, w₂, w₁]
    rw [shiftAppend_three_eq hK u 0 0 0]
    funext j; split_ifs <;> rfl
  have h12 : (skeletonMatrix p ^ 2) u w₂ = 1 :=
    (bool_pow_add_apply_eq_one_iff (skeletonMatrix p) 1 1 u w₂).mpr
      ⟨w₁, by simpa only [pow_one] using skeletonMatrix_shiftAppend_zero_eq_one hp u,
        by simpa only [pow_one] using skeletonMatrix_shiftAppend_zero_eq_one hp w₁⟩
  rw [← hw₃, show (3 : ℕ) = 2 + 1 from rfl]
  exact (bool_pow_add_apply_eq_one_iff (skeletonMatrix p) 2 1 u w₃).mpr
    ⟨w₂, h12, by simpa only [pow_one] using skeletonMatrix_shiftAppend_zero_eq_one hp w₂⟩

/-- The `000` column of `∑ n ∈ Finset.Icc 1 (Fintype.card (Fin 2) ^ skeletonOrder p),
skeletonMatrix p ^ n` consists entirely of `1`s. -/
theorem skeletonMatrix_sum_pow_col_zero_eq_one_of_isOrderTenExampleSpec
    {p : (Fin 10 → Fin 2) → Fin 2 → ℝ} (hp : IsOrderTenExampleSpec p)
    (u : Fin (skeletonOrder p) → Fin 2) :
    (∑ n ∈ Finset.Icc 1 (Fintype.card (Fin 2) ^ skeletonOrder p), skeletonMatrix p ^ n)
      u (fun _ ↦ 0) = 1 := by
  have hK : skeletonOrder p = 3 := skeletonOrder_of_isOrderTenExampleSpec hp
  rw [Matrix.sum_apply, bool_sum_eq_one_iff]
  refine ⟨3, Finset.mem_Icc.mpr ⟨by decide, ?_⟩,
    skeletonMatrix_pow_three_col_zero_eq_one_of_isOrderTenExampleSpec hp u⟩
  rw [hK, Fintype.card_fin]
  decide

/-- The 7-element closed communicating class $A^3 \setminus \{101\}$ of `skeletonMatrix p` for any
kernel satisfying `IsOrderTenExampleSpec`. -/
def orderTenSkeletonClosedClass {p : (Fin 10 → Fin 2) → Fin 2 → ℝ}
    (hp : IsOrderTenExampleSpec p) : Set (Fin (skeletonOrder p) → Fin 2) :=
  {u | ¬ (u ⟨0, by have := skeletonOrder_of_isOrderTenExampleSpec hp; omega⟩ = 1 ∧
    u ⟨1, by have := skeletonOrder_of_isOrderTenExampleSpec hp; omega⟩ = 0 ∧
    u ⟨2, by have := skeletonOrder_of_isOrderTenExampleSpec hp; omega⟩ = 1)}

theorem orderTenSkeletonClosedClass_def {p : (Fin 10 → Fin 2) → Fin 2 → ℝ}
    (hp : IsOrderTenExampleSpec p) :
    orderTenSkeletonClosedClass hp =
      {u | ¬ (u ⟨0, by have := skeletonOrder_of_isOrderTenExampleSpec hp; omega⟩ = 1 ∧
        u ⟨1, by have := skeletonOrder_of_isOrderTenExampleSpec hp; omega⟩ = 0 ∧
        u ⟨2, by have := skeletonOrder_of_isOrderTenExampleSpec hp; omega⟩ = 1)} := by
  unfold orderTenSkeletonClosedClass; rfl

@[simp]
theorem mem_orderTenSkeletonClosedClass_iff {p : (Fin 10 → Fin 2) → Fin 2 → ℝ}
    (hp : IsOrderTenExampleSpec p) {u : Fin (skeletonOrder p) → Fin 2} :
    u ∈ orderTenSkeletonClosedClass hp ↔
      ¬ (u ⟨0, by have := skeletonOrder_of_isOrderTenExampleSpec hp; omega⟩ = 1 ∧
        u ⟨1, by have := skeletonOrder_of_isOrderTenExampleSpec hp; omega⟩ = 0 ∧
        u ⟨2, by have := skeletonOrder_of_isOrderTenExampleSpec hp; omega⟩ = 1) := by
  rw [orderTenSkeletonClosedClass_def]; rfl

private lemma skeletonMatrix_pow_three_zero_to_mem {p : (Fin 10 → Fin 2) → Fin 2 → ℝ}
    (hp : IsOrderTenExampleSpec p) {v : Fin (skeletonOrder p) → Fin 2}
    (hv : v ∈ orderTenSkeletonClosedClass hp) :
    (skeletonMatrix p ^ 3) (fun _ ↦ 0) v = 1 := by
  have hK : skeletonOrder p = 3 := skeletonOrder_of_isOrderTenExampleSpec hp
  let z₀ : Fin (skeletonOrder p) → Fin 2 := fun _ ↦ 0
  let v₀ := v ⟨0, by omega⟩
  let v₁ := v ⟨1, by omega⟩
  let v₂ := v ⟨2, by omega⟩
  let s₁ := shiftAppend z₀ v₀
  let s₂ := shiftAppend s₁ v₁
  let s₃ := shiftAppend s₂ v₂
  have hs₃ : s₃ = v := by
    dsimp only [s₃, s₂, s₁]
    rw [shiftAppend_three_eq hK z₀ v₀ v₁ v₂]
    funext j
    have hj_cases : j.1 = 0 ∨ j.1 = 1 ∨ j.1 = 2 := by omega
    rcases hj_cases with hj | hj | hj
    · have heq : j = ⟨0, by omega⟩ := Fin.ext hj
      rw [heq]; rfl
    · have heq : j = ⟨1, by omega⟩ := Fin.ext hj
      rw [heq]; rfl
    · have heq : j = ⟨2, by omega⟩ := Fin.ext hj
      rw [heq]; simp [v₂]
  have hstep1 : skeletonMatrix p z₀ s₁ = 1 :=
    (skeletonMatrix_eq_one_iff_of_isOrderTenExampleSpec hp z₀ s₁).mpr
      ⟨v₀, rfl, by simp [z₀]⟩
  have hs₁_0 : s₁ ⟨0, by omega⟩ = 0 := shiftAppend_apply_lt z₀ v₀ ⟨0, by omega⟩ (by dsimp; omega)
  have hs₁_1 : s₁ ⟨1, by omega⟩ = 0 := shiftAppend_apply_lt z₀ v₀ ⟨1, by omega⟩ (by dsimp; omega)
  have hstep2 : skeletonMatrix p s₁ s₂ = 1 :=
    (skeletonMatrix_eq_one_iff_of_isOrderTenExampleSpec hp s₁ s₂).mpr
      ⟨v₁, rfl, by simp [hs₁_0, hs₁_1]⟩
  have hs₂_0 : s₂ ⟨0, by omega⟩ = 0 := by
    dsimp only [s₂]
    rw [shiftAppend_apply_lt s₁ v₁ ⟨0, by omega⟩ (by dsimp; omega), hs₁_1]
  have hs₂_1 : s₂ ⟨1, by omega⟩ = v₀ := by
    dsimp only [s₂]
    rw [shiftAppend_apply_lt s₁ v₁ ⟨1, by omega⟩ (by dsimp; omega)]
    have hlast : (⟨2, by omega⟩ : Fin (skeletonOrder p)) = ⟨skeletonOrder p - 1, by omega⟩ :=
      Fin.ext (by dsimp; omega)
    dsimp only [s₁]
    rw [hlast, shiftAppend_apply_last (by omega)]
  have hs₂_2 : s₂ ⟨2, by omega⟩ = v₁ := by
    dsimp only [s₂]
    have hlast : (⟨2, by omega⟩ : Fin (skeletonOrder p)) = ⟨skeletonOrder p - 1, by omega⟩ :=
      Fin.ext (by dsimp; omega)
    rw [hlast, shiftAppend_apply_last (by omega)]
  have hstep3 : skeletonMatrix p s₂ s₃ = 1 := by
    refine (skeletonMatrix_eq_one_iff_of_isOrderTenExampleSpec hp s₂ s₃).mpr ⟨v₂, rfl, ?_⟩
    rw [hs₂_0, hs₂_1, hs₂_2]
    rintro ⟨hv₂_1, ⟨hv₀_1, hv₁_0⟩ | ⟨h01, -⟩⟩
    · exact (mem_orderTenSkeletonClosedClass_iff hp).mp hv ⟨hv₀_1, hv₁_0, hv₂_1⟩
    · exact absurd h01 (by decide)
  have h12 : (skeletonMatrix p ^ 2) z₀ s₂ = 1 :=
    (bool_pow_add_apply_eq_one_iff (skeletonMatrix p) 1 1 z₀ s₂).mpr
      ⟨s₁, by simpa only [pow_one] using hstep1, by simpa only [pow_one] using hstep2⟩
  rw [← hs₃, show (3 : ℕ) = 2 + 1 from rfl]
  exact (bool_pow_add_apply_eq_one_iff (skeletonMatrix p) 2 1 z₀ s₃).mpr
    ⟨s₂, h12, by simpa only [pow_one] using hstep3⟩

/-- `orderTenSkeletonClosedClass hp` is a closed communicating class of `skeletonMatrix p`. -/
theorem isBoolClosedClass_orderTenSkeletonClosedClass {p : (Fin 10 → Fin 2) → Fin 2 → ℝ}
    (hp : IsOrderTenExampleSpec p) :
    IsBoolClosedClass (skeletonMatrix p) (orderTenSkeletonClosedClass hp) := by
  let z₀ : Fin (skeletonOrder p) → Fin 2 := fun _ ↦ 0
  have hz₀ : z₀ ∈ orderTenSkeletonClosedClass hp := by simp [z₀]
  have hclosed : IsBoolClosedSet (skeletonMatrix p) (orderTenSkeletonClosedClass hp) := by
    rw [isBoolClosedSet_iff_one_step]
    intro u _ v hv
    rw [mem_orderTenSkeletonClosedClass_iff, not_not] at hv
    exact skeletonMatrix_col_101_eq_zero_of_isOrderTenExampleSpec hp u v hv.1 hv.2.1 hv.2.2
  rw [isBoolClosedClass_def]
  refine ⟨⟨z₀, ?_⟩, hclosed⟩
  ext v
  rw [mem_boolCommunicatingClass_iff, boolCommunicates_iff]
  refine ⟨fun hv ↦ ⟨(boolReaches_iff _ _ _).mpr ⟨3, skeletonMatrix_pow_three_zero_to_mem hp hv⟩,
    (boolReaches_iff _ _ _).mpr
      ⟨3, skeletonMatrix_pow_three_col_zero_eq_one_of_isOrderTenExampleSpec hp v⟩⟩,
    fun ⟨hzv, _⟩ ↦ ((isBoolClosedSet_iff_forall_reaches _ _).mp hclosed) z₀ hz₀ v hzv⟩

/-- `orderTenSkeletonClosedClass hp` is the unique closed communicating class of
`skeletonMatrix p`. -/
theorem boolClosedClasses_skeletonMatrix_of_isOrderTenExampleSpec
    {p : (Fin 10 → Fin 2) → Fin 2 → ℝ} (hp : IsOrderTenExampleSpec p) :
    boolClosedClasses (skeletonMatrix p) = {orderTenSkeletonClosedClass hp} := by
  have hC := isBoolClosedClass_orderTenSkeletonClosedClass hp
  ext C'
  rw [mem_boolClosedClasses_iff, Set.mem_singleton_iff]
  refine ⟨fun hC' ↦ ?_, fun hEq ↦ hEq ▸ hC⟩
  obtain ⟨u, hu⟩ := hC'.nonempty
  have hz₀_mem : (fun _ : Fin (skeletonOrder p) ↦ (0 : Fin 2)) ∈ C' :=
    hC'.mem_of_boolReaches hu ((boolReaches_iff _ _ _).mpr
      ⟨3, skeletonMatrix_pow_three_col_zero_eq_one_of_isOrderTenExampleSpec hp u⟩)
  exact (hC'.disjoint_or_eq hC).resolve_left
    (Set.not_disjoint_iff.mpr ⟨fun _ ↦ 0, hz₀_mem, by simp⟩)

/-- The closed communicating class `orderTenSkeletonClosedClass hp` of `skeletonMatrix p` has
period `1`. -/
theorem boolClassPeriod_skeletonMatrix_of_isOrderTenExampleSpec
    {p : (Fin 10 → Fin 2) → Fin 2 → ℝ} (hp : IsOrderTenExampleSpec p) :
    boolClassPeriod (skeletonMatrix p) (orderTenSkeletonClosedClass hp) = 1 := by
  let z₀ : Fin (skeletonOrder p) → Fin 2 := fun _ ↦ 0
  have hz₀ : z₀ ∈ orderTenSkeletonClosedClass hp := by simp [z₀]
  have hsh : shiftAppend z₀ 0 = z₀ := by
    have hK : skeletonOrder p = 3 := skeletonOrder_of_isOrderTenExampleSpec hp
    funext j
    by_cases hj : j.1 + 1 < skeletonOrder p
    · rw [shiftAppend_apply_lt z₀ 0 j hj]
    · have hj_last : j = ⟨skeletonOrder p - 1, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [hj_last, shiftAppend_apply_last (by omega)]
  have hret1 : 1 ∈ boolReturnLengths (skeletonMatrix p) z₀ := by
    rw [mem_boolReturnLengths_iff, pow_one]
    refine ⟨Nat.one_pos, ?_⟩
    nth_rw 2 [← hsh]
    exact skeletonMatrix_shiftAppend_zero_eq_one hp z₀
  rw [(isBoolClosedClass_orderTenSkeletonClosedClass hp).boolClassPeriod_eq_boolStatePeriod hz₀]
  exact Nat.dvd_one.mp (boolStatePeriod_dvd_of_mem_boolReturnLengths hret1)

/-- Lifting `orderTenSkeletonClosedClass hp` yields the unique closed communicating class of
`boolSupport (reducedMatrix p)` on `Fin 10 → Fin 2`. -/
theorem boolClosedClasses_reducedMatrix_of_isOrderTenExampleSpec
    {p : (Fin 10 → Fin 2) → Fin 2 → ℝ} (hp : IsOrderTenExampleSpec p) :
    boolClosedClasses (boolSupport (reducedMatrix p)) =
      {liftedSkeletonClass p (orderTenSkeletonClosedClass hp)} := by
  let C : Fin 1 → Set (Fin (skeletonOrder p) → Fin 2) := fun _ ↦ orderTenSkeletonClosedClass hp
  have hC_range : Set.range C = boolClosedClasses (skeletonMatrix p) := by
    rw [boolClosedClasses_skeletonMatrix_of_isOrderTenExampleSpec hp]
    ext S; simp [C]
  obtain ⟨-, -, -, hR_range, -⟩ :=
    recurrentClasses_of_skeletonClosedClasses (by decide : 1 ≤ 10) hp.isOrderMarkovKernel 1 C
      (fun i j _ ↦ Subsingleton.elim i j)
      (fun _ ↦ isBoolClosedClass_orderTenSkeletonClosedClass hp) hC_range
  rw [← hR_range]
  ext R; simp [C]

/-- The lifted recurrent class `liftedSkeletonClass p (orderTenSkeletonClosedClass hp)` on
`Fin 10 → Fin 2` has period `1`. -/
theorem boolClassPeriod_reducedMatrix_of_isOrderTenExampleSpec
    {p : (Fin 10 → Fin 2) → Fin 2 → ℝ} (hp : IsOrderTenExampleSpec p) :
    boolClassPeriod (boolSupport (reducedMatrix p))
        (liftedSkeletonClass p (orderTenSkeletonClosedClass hp)) = 1 := by
  let C : Fin 1 → Set (Fin (skeletonOrder p) → Fin 2) := fun _ ↦ orderTenSkeletonClosedClass hp
  have hC_range : Set.range C = boolClosedClasses (skeletonMatrix p) := by
    rw [boolClosedClasses_skeletonMatrix_of_isOrderTenExampleSpec hp]
    ext S; simp [C]
  obtain ⟨-, -, -, -, hper⟩ :=
    recurrentClasses_of_skeletonClosedClasses (by decide : 1 ≤ 10) hp.isOrderMarkovKernel 1 C
      (fun i j _ ↦ Subsingleton.elim i j)
      (fun _ ↦ isBoolClosedClass_orderTenSkeletonClosedClass hp) hC_range
  rw [← hper 0, boolClassPeriod_skeletonMatrix_of_isOrderTenExampleSpec hp]

/-- For every kernel satisfying `IsOrderTenExampleSpec`, the reduced transition matrix on
`Fin 10 → Fin 2` has nonempty transient state set (witnessed by the all-`1` word `fun _ ↦ 1`). -/
theorem boolTransientStates_nonempty_of_isOrderTenExampleSpec
    {p : (Fin 10 → Fin 2) → Fin 2 → ℝ} (hp : IsOrderTenExampleSpec p) :
    (boolTransientStates (boolSupport (reducedMatrix p))).Nonempty := by
  have hK : skeletonOrder p = 3 := skeletonOrder_of_isOrderTenExampleSpec hp
  have hKle : skeletonOrder p ≤ 10 := skeletonOrder_le_order p
  let x₁ : Fin 10 → Fin 2 := fun _ ↦ 1
  refine ⟨x₁, (mem_boolTransientStates_iff _ x₁).mpr fun R hR hxR ↦ ?_⟩
  have hR_eq : R = liftedSkeletonClass p (orderTenSkeletonClosedClass hp) := by
    have hmem : R ∈ boolClosedClasses (boolSupport (reducedMatrix p)) :=
      (mem_boolClosedClasses_iff _ _).mpr hR
    rwa [boolClosedClasses_reducedMatrix_of_isOrderTenExampleSpec hp,
      Set.mem_singleton_iff] at hmem
  rw [hR_eq, mem_liftedSkeletonClass_iff] at hxR
  have hstep := (mem_admissibleWords_iff.mp hxR.2) ⟨0, by omega⟩
  have hw0 : windowWord hKle x₁ ⟨0, by omega⟩ = fun _ ↦ 1 := by funext j; simp [x₁]
  have hw1 : windowWord hKle x₁ ⟨1, by omega⟩ = fun _ ↦ 1 := by funext j; simp [x₁]
  rw [hw0, hw1, skeletonMatrix_eq_one_iff_of_isOrderTenExampleSpec hp] at hstep
  obtain ⟨a, hsh, hnot⟩ := hstep
  have ha1 : a = 1 := by
    have hlast := congrFun hsh ⟨skeletonOrder p - 1, by omega⟩
    rwa [shiftAppend_apply_last (by omega)] at hlast
  exact hnot ⟨ha1, Or.inr ⟨rfl, rfl, rfl⟩⟩

/-- Every kernel satisfying `IsOrderTenExampleSpec` is essentially irreducible. -/
theorem IsEssentiallyIrreducibleOrder.of_isOrderTenExampleSpec
    {p : (Fin 10 → Fin 2) → Fin 2 → ℝ} (hp : IsOrderTenExampleSpec p) :
    IsEssentiallyIrreducibleOrder p := by
  refine isEssentiallyIrreducibleOrder_of_existsUnique_skeletonClosedClass (by decide : 1 ≤ 10)
    hp.isOrderMarkovKernel ⟨orderTenSkeletonClosedClass hp,
      isBoolClosedClass_orderTenSkeletonClosedClass hp, fun C' hC' ↦ ?_⟩
  have hmem : C' ∈ boolClosedClasses (skeletonMatrix p) := (mem_boolClosedClasses_iff _ _).mpr hC'
  rwa [boolClosedClasses_skeletonMatrix_of_isOrderTenExampleSpec hp,
    Set.mem_singleton_iff] at hmem

/-- Every kernel satisfying `IsOrderTenExampleSpec` admits a unique invariant probability measure
on `Fin 10 → Fin 2` under `reducedKernel p hp.isOrderMarkovKernel`. -/
theorem existsUnique_invariant_probabilityMeasure_of_isOrderTenExampleSpec
    {p : (Fin 10 → Fin 2) → Fin 2 → ℝ} (hp : IsOrderTenExampleSpec p) :
    ∃! π : Measure (Fin 10 → Fin 2),
      IsProbabilityMeasure π ∧ (reducedKernel p hp.isOrderMarkovKernel).Invariant π :=
  (IsEssentiallyIrreducibleOrder.of_isOrderTenExampleSpec
    hp).existsUnique_invariant_probabilityMeasure hp.isOrderMarkovKernel

/-- For every kernel satisfying `IsOrderTenExampleSpec`, the reduced transition matrix on
`Fin 10 → Fin 2` is not irreducible (`1 < skeletonOrder p < 10`). -/
theorem not_isIrreducible_reducedMatrix_of_isOrderTenExampleSpec
    {p : (Fin 10 → Fin 2) → Fin 2 → ℝ} (hp : IsOrderTenExampleSpec p) :
    ¬ (reducedMatrix p).IsIrreducible := by
  have hK : skeletonOrder p = 3 := skeletonOrder_of_isOrderTenExampleSpec hp
  exact not_isIrreducible_reducedMatrix_of_one_lt_of_lt (by decide : 1 ≤ 10) hp.isOrderMarkovKernel
    (by omega) (by omega)

/-- Every row of the reduced transition matrix `reducedMatrix p` of a binary `m`-th order
Markov kernel (`1 ≤ m`) has at most `2` strictly positive entries (`main.tex` line 335). -/
theorem reducedMatrix_row_support_card_le_two {m : ℕ} (hm : 1 ≤ m)
    (p : (Fin m → Fin 2) → Fin 2 → ℝ) (x : Fin m → Fin 2) :
    (Finset.univ.filter fun y : Fin m → Fin 2 ↦ 0 < reducedMatrix p x y).card ≤ 2 := by
  have hsub : (Finset.univ.filter fun y : Fin m → Fin 2 ↦ 0 < reducedMatrix p x y) ⊆
      Finset.univ.image (shiftAppend x) := by
    intro y hy
    rw [Finset.mem_filter] at hy
    rw [Finset.mem_image]
    by_contra! hne
    have hz : reducedMatrix p x y = 0 :=
      reducedMatrix_eq_zero_of_forall_ne p fun a ↦ hne a (Finset.mem_univ a)
    linarith [hy.2]
  refine (Finset.card_le_card hsub).trans_eq ?_
  rw [Finset.card_image_of_injective _ (shiftAppend_right_injective hm x), Finset.card_univ,
    Fintype.card_fin]

end MatrixAndClassification

/-! ### Unconditional Summary Theorem on `orderTenExampleKernel` -/

/-- Unconditional summary for `orderTenExampleKernel`: it is a 10th-order binary Markov kernel on a
1024-state reduced space whose skeleton and algorithmic output leaves both equal
`{[0, 0], [1, 0], [0, 1], [0, 1, 1], [1, 1, 1]}` of order `3` (an 8-state skeleton space), and it
is essentially irreducible with a unique stationary distribution, a unique lifted recurrent class
of period `1`, and a reducible reduced transition matrix. -/
theorem orderTenExampleKernel_summary :
    IsOrderMarkovKernel orderTenExampleKernel ∧
      skeleton orderTenExampleKernel =
        ({[0, 0], [1, 0], [0, 1], [0, 1, 1], [1, 1, 1]} : Set (List (Fin 2))) ∧
      treeLeaves (Fin 2) (skeletonDeterminationTree orderTenExampleKernel) =
        ({[0, 0], [1, 0], [0, 1], [0, 1, 1], [1, 1, 1]} : Finset (List (Fin 2))) ∧
      skeletonOrder orderTenExampleKernel = 3 ∧
      Fintype.card (Fin 10 → Fin 2) = 1024 ∧
      Fintype.card (Fin (skeletonOrder orderTenExampleKernel) → Fin 2) = 8 ∧
      IsEssentiallyIrreducibleOrder orderTenExampleKernel ∧
      (∃! π : Measure (Fin 10 → Fin 2),
        IsProbabilityMeasure π ∧
          (reducedKernel orderTenExampleKernel
            isOrderMarkovKernel_orderTenExampleKernel).Invariant π) ∧
      ¬ (reducedMatrix orderTenExampleKernel).IsIrreducible ∧
      boolClosedClasses (boolSupport (reducedMatrix orderTenExampleKernel)) =
        {liftedSkeletonClass orderTenExampleKernel
          (orderTenSkeletonClosedClass isOrderTenExampleSpec_orderTenExampleKernel)} ∧
      boolClassPeriod (boolSupport (reducedMatrix orderTenExampleKernel))
        (liftedSkeletonClass orderTenExampleKernel
          (orderTenSkeletonClosedClass isOrderTenExampleSpec_orderTenExampleKernel)) = 1 := by
  let hp := isOrderTenExampleSpec_orderTenExampleKernel
  refine ⟨isOrderMarkovKernel_orderTenExampleKernel,
    skeleton_of_isOrderTenExampleSpec hp,
    treeLeaves_skeletonDeterminationTree_of_isOrderTenExampleSpec hp,
    skeletonOrder_of_isOrderTenExampleSpec hp, ?_, ?_,
    IsEssentiallyIrreducibleOrder.of_isOrderTenExampleSpec hp,
    existsUnique_invariant_probabilityMeasure_of_isOrderTenExampleSpec hp,
    not_isIrreducible_reducedMatrix_of_isOrderTenExampleSpec hp,
    boolClosedClasses_reducedMatrix_of_isOrderTenExampleSpec hp,
    boolClassPeriod_reducedMatrix_of_isOrderTenExampleSpec hp⟩
  · rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]; norm_num
  · rw [card_skeletonStateSpace, skeletonOrder_of_isOrderTenExampleSpec hp, Fintype.card_fin]
    norm_num

end Papers.arxiv_2601_06674
