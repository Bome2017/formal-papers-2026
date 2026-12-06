module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aren Hasratyan, Miklós Ruszinkó, "New
   approaches to the Erdős Distinct Subset Sums Problem", arXiv:2610.32580 (v1),
   https://arxiv.org/abs/2610.32580v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Combinatorics.Enumerative.Catalan.Basic
public import PaperLib.Combinatorics.SetFamily.HarperIsoperimetry
public import Papers.arxiv_2610_32580.Defs

import PaperLib.Combinatorics.Enumerative.CentralBinomial
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Vertex-Isoperimetric Lower Bound on the Largest Element

This module formalizes Section 2 (*Main results*) of Aren Hasratyan and Miklós Ruszinkó,
*New approaches to the Erdős Distinct Subset Sums Problem* (`arXiv:2610.32580v1`,
`main-3.tex`, lines 102–316):

1. **Lower-half prefix subset family and cardinality (`2 ^ (n - 2)`)**:
   `lowerHalfSubsets` and `lowerHalfSums`, proving that for `2 ≤ n` exactly half of the
   `2 ^ (n - 1)` prefix subset sums lie strictly below `T / 2`, along with the `n = 1` boundary
   evaluation showing why `2 ≤ n` is needed.
2. **Harper vertex-isoperimetric step and symmetric midpoint-window bounds**:
   application of `Finset.choose_half_le_card_cubeVertexBoundary` to `lowerHalfSubsets a` on
   the `(n - 1)`-dimensional Boolean cube (together with the hypercube-graph bridge), proving the
   one-sided upper and lower midpoint-window lower bounds of size `(n - 1).choose ((n - 1) / 2)`
   and the two-sided symmetric window chain of size `2 * (n - 1).choose ((n - 1) / 2)`.
3. **Midpoint-interval counting upper bound**:
   proving via the pigeonhole gap inequality that the open interval `(T / 2 - a_n, T / 2 + a_n)`
   contains at most `a_n` prefix subset sums (`1 ≤ n`), yielding `2 * (n - 1).choose ((n - 1) / 2) ≤
   a_n` for all `2 ≤ n` (in both `Fin n → ℕ` and `Finset ℕ` formulations), with attainment witnesses
   at `n = 2` and `n = 3` and the `n = 1` boundary check on `![1]`.
4. **Central-binomial asymptotics, non-asymptotic Wallis bound, and odd-`n` Catalan improvement**:
   full-sequence asymptotic formula $\binom{m}{\lfloor m / 2 \rfloor} =
   (\sqrt{2 / \pi} - o(1)) 2^m / \sqrt{m}$ as $m \to \infty$, explicit non-asymptotic Wallis lower
   bounds on $a_n$, asymptotic $(\sqrt{2 / \pi} - o(1)) 2^n / \sqrt{n - 1}$ and
   $(\sqrt{2 / \pi} - o(1)) 2^n / \sqrt{n}$ consequences, and the exact Catalan difference identity
   $2 \binom{n-1}{\lfloor (n-1)/2 \rfloor} - \binom{n}{\lfloor n/2 \rfloor} = C_{(n-1)/2} > 0$ for
   odd $n$.

## Main declarations

- **Lower-half prefix subset family**:
  - `lowerHalfSubsets`, `lowerHalfSubsets_def`, `mem_lowerHalfSubsets`,
    `mem_lowerHalfSubsets_iff_lt_half`, `lowerHalfSums`, `lowerHalfSums_def`,
    `mem_lowerHalfSums`, `image_initSubsetSum_lowerHalfSubsets`.
  - `IsPosSumDistinctSeq.card_lowerHalfSubsets`, `IsPosSumDistinctSeq.card_lowerHalfSums`,
    `IsPosSumDistinctSeq.card_filter_sortedInitSubsetSum_lt_half`,
    `card_lowerHalfSubsets_singleton_one`.
- **Harper boundary and midpoint-window bounds**:
  - `IsPosSumDistinctSeq.choose_le_card_cubeVertexBoundary_lowerHalfSubsets`,
    `IsPosSumDistinctSeq.choose_le_ncard_extBoundarySet_hypercube_lowerHalfSubsets`.
  - `IsPosSumDistinctSeq.choose_le_card_upper_midpoint_window`,
    `IsPosSumDistinctSeq.choose_le_card_lower_midpoint_window`,
    `IsPosSumDistinctSeq.choose_le_card_half_sub_lt_second_last`.
  - `IsPosSumDistinctSeq.two_mul_choose_le_card_midpoint_window_second_last`,
    `IsPosSumDistinctSeq.card_midpoint_window_second_last_le_last`,
    `IsPosSumDistinctSeq.two_mul_choose_le_card_midpoint_window_last`,
    `IsPosSumDistinctSeq.card_midpoint_window_le_last`.
- **Main combinatorial lower bound and boundary checks**:
  - `IsPosSumDistinctSeq.two_mul_choose_le_last`,
    `IsPosSumDistinct.two_mul_choose_le_max'`,
    `IsPosSumDistinctSeq.ite_two_mul_choose_le_last`.
  - `two_mul_choose_eq_last_one_two`, `two_mul_choose_eq_last_two_three_four`,
    `singleton_one_lt_two_mul_choose`.
- **Asymptotic consequences and odd-`n` Catalan identity**:
  - `tendsto_choose_half_div_two_pow_div_sqrt`,
    `IsPosSumDistinctSeq.sqrt_two_div_pi_mul_two_pow_div_sqrt_succ_lt_last`,
    `IsPosSumDistinctSeq.sqrt_two_div_pi_mul_two_pow_div_sqrt_lt_last_of_odd`.
  - `two_pow_div_sqrt_le_two_pow_div_sqrt_pred`,
    `exists_tendsto_zero_last_ge_div_sqrt_pred`,
    `exists_tendsto_zero_last_ge_div_sqrt`.
  - `choose_add_catalan_eq_two_mul_choose`,
    `two_mul_choose_sub_choose_eq_catalan`,
    `choose_add_catalan_eq_two_mul_choose_pred_of_odd`,
    `two_mul_choose_pred_sub_choose_eq_catalan_of_odd`,
    `choose_lt_two_mul_choose_pred_of_odd`,
    `two_mul_choose_pred_eq_choose_of_even`.

## Source correspondence

- `main-3.tex` (`arXiv:2610.32580v1`):
  - Section 2, Theorem 1 (lines 117–123, 281–287):
    `IsPosSumDistinctSeq.two_mul_choose_le_last`,
    `IsPosSumDistinct.two_mul_choose_le_max'`.
  - Section 2, Lemma 2 (lines 167–191): `lowerHalfSubsets`, `lowerHalfSums`,
    `IsPosSumDistinctSeq.card_lowerHalfSubsets`, `IsPosSumDistinctSeq.card_lowerHalfSums`,
    `IsPosSumDistinctSeq.card_filter_sortedInitSubsetSum_lt_half`.
  - Section 2, Harper vertex-isoperimetric deduction and symmetric midpoint window (lines 195–235):
    `IsPosSumDistinctSeq.choose_le_card_cubeVertexBoundary_lowerHalfSubsets`,
    `IsPosSumDistinctSeq.choose_le_ncard_extBoundarySet_hypercube_lowerHalfSubsets`,
    `IsPosSumDistinctSeq.choose_le_card_upper_midpoint_window`,
    `IsPosSumDistinctSeq.choose_le_card_lower_midpoint_window`,
    `IsPosSumDistinctSeq.choose_le_card_half_sub_lt_second_last`,
    `IsPosSumDistinctSeq.two_mul_choose_le_card_midpoint_window_second_last`,
    `IsPosSumDistinctSeq.card_midpoint_window_second_last_le_last`,
    `IsPosSumDistinctSeq.two_mul_choose_le_card_midpoint_window_last`.
  - Section 2, Lemma 3 (lines 247–279):
    `IsPosSumDistinctSeq.card_midpoint_window_le_last`.
  - Section 2, Asymptotic consequence and odd-`n` Catalan comparison (lines 292–315):
    `tendsto_choose_half_div_two_pow_div_sqrt`,
    `two_pow_div_sqrt_le_two_pow_div_sqrt_pred`,
    `exists_tendsto_zero_last_ge_div_sqrt_pred`,
    `exists_tendsto_zero_last_ge_div_sqrt`,
    `two_mul_choose_pred_sub_choose_eq_catalan_of_odd`,
    `choose_lt_two_mul_choose_pred_of_odd`,
    `two_mul_choose_pred_eq_choose_of_even`.

## Formalization Notes

In `arXiv:2610.32580v1` (`main-3.tex`, lines 117–123 and 182), the standing condition $n \ge 2$
(implicit from the use of $a_{n-1}$, $|\mathcal{F}| = 2^{n-2}$, and $\sqrt{n - 1}$) is omitted in
the display of Theorem 1: at $n = 1$, $A = \{1\}$ satisfies distinct positive subset sums with
$a_1 = 1 < 2 = 2 \binom{0}{0}$ (`singleton_one_lt_two_mul_choose`,
`card_lowerHalfSubsets_singleton_one`). Making `2 ≤ n` explicit yields the exact theorem and
its `n = 2, 3` equality cases (`two_mul_choose_eq_last_one_two`,
`two_mul_choose_eq_last_two_three_four`).
-/

public section

open scoped Finset symmDiff

namespace Papers.arxiv_2610_32580

/-! ### 1. Lower-Half Prefix Subset Family and Cardinality -/

/-- Family $\mathcal{F} = \{I \subseteq [n - 1] : \sum_{j \in I} a_j < T / 2\}$ of prefix subsets
whose subset sum is strictly less than half of `initSum a`. -/
@[expose]
def lowerHalfSubsets {n : ℕ} (a : Fin n → ℕ) : Finset (Finset (Fin (n - 1))) :=
  Finset.univ.filter fun I ↦ 2 * initSubsetSum a I < initSum a

/-- Definitional equality for `lowerHalfSubsets`. -/
theorem lowerHalfSubsets_def {n : ℕ} (a : Fin n → ℕ) :
    lowerHalfSubsets a = Finset.univ.filter fun I ↦ 2 * initSubsetSum a I < initSum a := rfl

/-- Membership characterization for `lowerHalfSubsets`. -/
@[simp, grind =]
theorem mem_lowerHalfSubsets {n : ℕ} {a : Fin n → ℕ} {I : Finset (Fin (n - 1))} :
    I ∈ lowerHalfSubsets a ↔ 2 * initSubsetSum a I < initSum a := by
  simp only [lowerHalfSubsets_def, Finset.mem_filter, Finset.mem_univ, true_and]

/-- Real-valued characterization `initSubsetSum a I < initSum a / 2` for `lowerHalfSubsets`. -/
theorem mem_lowerHalfSubsets_iff_lt_half {n : ℕ} {a : Fin n → ℕ} {I : Finset (Fin (n - 1))} :
    I ∈ lowerHalfSubsets a ↔ (initSubsetSum a I : ℝ) < (initSum a : ℝ) / 2 := by
  rw [mem_lowerHalfSubsets, lt_div_iff₀ (by norm_num : (0 : ℝ) < 2)]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hmul : initSubsetSum a I * 2 < initSum a := by omega
    exact_mod_cast hmul
  · have hnat : initSubsetSum a I * 2 < initSum a := by exact_mod_cast h
    omega

/-- Finite set $\{t_i : t_i < T / 2\}$ of prefix subset sums strictly below `initSum a / 2`. -/
@[expose]
def lowerHalfSums {n : ℕ} (a : Fin n → ℕ) : Finset ℕ :=
  (initSubsetSumFinset a).filter fun t ↦ 2 * t < initSum a

/-- Definitional equality for `lowerHalfSums`. -/
theorem lowerHalfSums_def {n : ℕ} (a : Fin n → ℕ) :
    lowerHalfSums a = (initSubsetSumFinset a).filter fun t ↦ 2 * t < initSum a := rfl

/-- Membership characterization for `lowerHalfSums`. -/
@[simp, grind =]
theorem mem_lowerHalfSums {n : ℕ} {a : Fin n → ℕ} {t : ℕ} :
    t ∈ lowerHalfSums a ↔ t ∈ initSubsetSumFinset a ∧ 2 * t < initSum a := by
  simp only [lowerHalfSums_def, Finset.mem_filter]

/-- `lowerHalfSums a` is the image of `lowerHalfSubsets a` under `initSubsetSum a`. -/
@[simp]
theorem image_initSubsetSum_lowerHalfSubsets {n : ℕ} (a : Fin n → ℕ) :
    (lowerHalfSubsets a).image (initSubsetSum a) = lowerHalfSums a := by
  ext t
  simp only [Finset.mem_image, mem_lowerHalfSubsets, mem_lowerHalfSums, mem_initSubsetSumFinset_iff]
  refine ⟨fun ⟨I, hlt, hI⟩ ↦ ⟨⟨I, hI⟩, hI ▸ hlt⟩, fun ⟨⟨I, hI⟩, hlt⟩ ↦ ⟨I, hI.symm ▸ hlt, hI⟩⟩

/-- At `n = 1` on `![1]`, `lowerHalfSubsets ![1]` is empty (`# = 0`), illustrating why
`2 ≤ n` is required for the formula `2 ^ (n - 2)` in `ℕ`. -/
theorem card_lowerHalfSubsets_singleton_one : #(lowerHalfSubsets ![1]) = 0 := by
  decide

namespace IsPosSumDistinctSeq

/-- Image of the sorted lower-half index filter under `ha.sortedInitSubsetSum` equals
`lowerHalfSums a`. -/
theorem image_sortedInitSubsetSum_filter_lt_half {n : ℕ} {a : Fin n → ℕ}
    (ha : IsPosSumDistinctSeq a) :
    (Finset.univ.filter fun i : Fin (2 ^ (n - 1)) ↦
        2 * ha.sortedInitSubsetSum i < initSum a).image ha.sortedInitSubsetSum =
      lowerHalfSums a := by
  ext t
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, mem_lowerHalfSums,
    ← ha.image_univ_sortedInitSubsetSum]
  refine ⟨fun ⟨i, hlt, hi⟩ ↦ ⟨⟨i, hi⟩, hi ▸ hlt⟩, ?_⟩
  rintro ⟨⟨i, hi⟩, hlt⟩
  exact ⟨i, hi.symm ▸ hlt, hi⟩

/-- For `2 ≤ n`, `lowerHalfSubsets a` has cardinality `2 ^ (n - 2)`. -/
theorem card_lowerHalfSubsets {n : ℕ} (hn : 2 ≤ n) {a : Fin n → ℕ}
    (ha : IsPosSumDistinctSeq a) : #(lowerHalfSubsets a) = 2 ^ (n - 2) := by
  rw [lowerHalfSubsets_def, ← ha.card_filter_sortedInitSubsetSum (fun t ↦ 2 * t < initSum a)]
  have hfilter :
      (Finset.univ.filter fun i : Fin (2 ^ (n - 1)) ↦
          2 * ha.sortedInitSubsetSum i < initSum a) =
        Finset.univ.filter fun i : Fin (2 ^ (n - 1)) ↦ i.1 < 2 ^ (n - 2) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and,
      ha.two_mul_sortedInitSubsetSum_lt_initSum_iff hn]
  rw [hfilter]
  have hle : 2 ^ (n - 2) ≤ 2 ^ (n - 1) := Nat.pow_le_pow_right (by omega) (by omega)
  refine (Finset.card_bij (fun (i : Fin (2 ^ (n - 1))) _ ↦ i.1) ?_ ?_ ?_).trans
    (Finset.card_range (2 ^ (n - 2)))
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    exact Finset.mem_range.mpr hi
  · intro i₁ _ i₂ _ h
    exact Fin.ext h
  · intro k hk
    have hk_lt : k < 2 ^ (n - 2) := Finset.mem_range.mp hk
    refine ⟨⟨k, lt_of_lt_of_le hk_lt hle⟩, ?_, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hk_lt]

/-- For `2 ≤ n`, `lowerHalfSums a` has cardinality `2 ^ (n - 2)`. -/
theorem card_lowerHalfSums {n : ℕ} (hn : 2 ≤ n) {a : Fin n → ℕ}
    (ha : IsPosSumDistinctSeq a) : #(lowerHalfSums a) = 2 ^ (n - 2) := by
  rw [← image_initSubsetSum_lowerHalfSubsets,
    Finset.card_image_of_injective _ ha.injective_initSubsetSum, ha.card_lowerHalfSubsets hn]

/-- For `2 ≤ n`, exactly `2 ^ (n - 2)` sorted prefix subset sums satisfy `t_i < T / 2` in `ℝ`. -/
theorem card_filter_sortedInitSubsetSum_lt_half {n : ℕ} (hn : 2 ≤ n) {a : Fin n → ℕ}
    (ha : IsPosSumDistinctSeq a) :
    #(Finset.univ.filter fun i : Fin (2 ^ (n - 1)) ↦
        (ha.sortedInitSubsetSum i : ℝ) < (initSum a : ℝ) / 2) = 2 ^ (n - 2) := by
  have heq :
      (Finset.univ.filter fun i : Fin (2 ^ (n - 1)) ↦
          (ha.sortedInitSubsetSum i : ℝ) < (initSum a : ℝ) / 2) =
        Finset.univ.filter fun i : Fin (2 ^ (n - 1)) ↦
          2 * ha.sortedInitSubsetSum i < initSum a := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and,
      lt_div_iff₀ (by norm_num : (0 : ℝ) < 2)]
    exact ⟨fun h ↦ by
        have hnat : ha.sortedInitSubsetSum i * 2 < initSum a := by exact_mod_cast h
        omega,
      fun h ↦ by exact_mod_cast (by omega : ha.sortedInitSubsetSum i * 2 < initSum a)⟩
  rw [heq, ha.card_filter_sortedInitSubsetSum (fun t ↦ 2 * t < initSum a),
    ← lowerHalfSubsets_def, ha.card_lowerHalfSubsets hn]

/-! ### 2. Harper Vertex-Isoperimetric Step and Symmetric Midpoint Windows -/

/-- By Harper's half-cube vertex-isoperimetric theorem, for `2 ≤ n` the Boolean-cube external
vertex boundary of `lowerHalfSubsets a` has size at least `(n - 1).choose ((n - 1) / 2)`. -/
theorem choose_le_card_cubeVertexBoundary_lowerHalfSubsets {n : ℕ} (hn : 2 ≤ n)
    {a : Fin n → ℕ} (ha : IsPosSumDistinctSeq a) :
    (n - 1).choose ((n - 1) / 2) ≤ #(Finset.cubeVertexBoundary (lowerHalfSubsets a)) := by
  have hcard_fin : Fintype.card (Fin (n - 1)) = n - 1 := Fintype.card_fin (n - 1)
  have hpos : 1 ≤ Fintype.card (Fin (n - 1)) := by omega
  have hfam : #(lowerHalfSubsets a) = 2 ^ (Fintype.card (Fin (n - 1)) - 1) := by
    rw [ha.card_lowerHalfSubsets hn, hcard_fin]
    exact congr_arg (2 ^ ·) (by omega)
  simpa only [hcard_fin] using Finset.choose_half_le_card_cubeVertexBoundary hpos hfam

/-- Graph-theoretic vertex-boundary reformulation on `SimpleGraph.indexedHypercubeGraph`: for
`2 ≤ n`, the external vertex boundary of `boolIndicatorEquiv '' lowerHalfSubsets a` in the
`(n - 1)`-dimensional hypercube graph has cardinality at least `(n - 1).choose ((n - 1) / 2)`. -/
theorem choose_le_ncard_extBoundarySet_hypercube_lowerHalfSubsets {n : ℕ} (hn : 2 ≤ n)
    {a : Fin n → ℕ} (ha : IsPosSumDistinctSeq a) :
    (n - 1).choose ((n - 1) / 2) ≤
      ((SimpleGraph.indexedHypercubeGraph (Fin (n - 1))).extBoundarySet
        (Finset.boolIndicatorEquiv ''
          (lowerHalfSubsets a : Set (Finset (Fin (n - 1)))))).ncard := by
  rw [Finset.ncard_extBoundarySet_indexedHypercubeGraph_boolIndicatorEquiv]
  exact ha.choose_le_card_cubeVertexBoundary_lowerHalfSubsets hn

/-- Every subset `B` in the external vertex boundary of `lowerHalfSubsets a` (`2 ≤ n`) lies
strictly above `T / 2` and within `a ⟨n - 2, _⟩` of `T / 2`. -/
theorem mem_upper_window_of_mem_cubeVertexBoundary_lowerHalfSubsets {n : ℕ} (hn : 2 ≤ n)
    {a : Fin n → ℕ} (ha : IsPosSumDistinctSeq a) {B : Finset (Fin (n - 1))}
    (hB : B ∈ Finset.cubeVertexBoundary (lowerHalfSubsets a)) :
    (initSum a : ℝ) / 2 < (initSubsetSum a B : ℝ) ∧
      (initSubsetSum a B : ℝ) - (initSum a : ℝ) / 2 < (a ⟨n - 2, by omega⟩ : ℝ) := by
  rcases Finset.mem_cubeVertexBoundary.mp hB with ⟨⟨A, hA_mem, hsd⟩, hB_notMem⟩
  rw [mem_lowerHalfSubsets] at hA_mem hB_notMem
  have hB_ge : initSum a ≤ 2 * initSubsetSum a B := Nat.le_of_not_lt hB_notMem
  have hB_ne : 2 * initSubsetSum a B ≠ initSum a := ha.two_mul_initSubsetSum_ne_initSum hn B
  have hB_gt : initSum a < 2 * initSubsetSum a B := lt_of_le_of_ne hB_ge hB_ne.symm
  obtain ⟨j, hj_eq⟩ := Finset.card_symmDiff_eq_one_iff.mp hsd
  have hj_notMem : j ∉ A := by
    intro hjA
    rw [Finset.symmDiff_singleton_of_mem hjA] at hj_eq
    have hsub : B ⊆ A := hj_eq ▸ Finset.erase_subset j A
    have hle := initSubsetSum_mono a hsub
    omega
  rw [Finset.symmDiff_singleton_of_notMem hj_notMem] at hj_eq
  have hB_sum : initSubsetSum a B = a ⟨j.1, by omega⟩ + initSubsetSum a A := by
    rw [hj_eq, initSubsetSum_insert a hj_notMem]
  have hj_le : a ⟨j.1, by omega⟩ ≤ a ⟨n - 2, by omega⟩ := ha.entry_le_second_last hn j
  have hB_upper_nat : 2 * initSubsetSum a B < initSum a + 2 * a ⟨n - 2, by omega⟩ := by omega
  have hcast_gt : (initSum a : ℝ) < 2 * (initSubsetSum a B : ℝ) := by exact_mod_cast hB_gt
  have hcast_up :
      2 * (initSubsetSum a B : ℝ) < (initSum a : ℝ) + 2 * (a ⟨n - 2, by omega⟩ : ℝ) := by
    exact_mod_cast hB_upper_nat
  exact ⟨by linarith, by linarith⟩

/-- Upper-half midpoint-window bound: for `2 ≤ n`, at least `(n - 1).choose ((n - 1) / 2)` sorted
prefix subset sums satisfy `T / 2 < t_i` and `t_i - T / 2 < a ⟨n - 2, _⟩`. -/
theorem choose_le_card_upper_midpoint_window {n : ℕ} (hn : 2 ≤ n) {a : Fin n → ℕ}
    (ha : IsPosSumDistinctSeq a) :
    (n - 1).choose ((n - 1) / 2) ≤
      #(Finset.univ.filter fun i : Fin (2 ^ (n - 1)) ↦
          (initSum a : ℝ) / 2 < (ha.sortedInitSubsetSum i : ℝ) ∧
            (ha.sortedInitSubsetSum i : ℝ) - (initSum a : ℝ) / 2 <
              (a ⟨n - 2, by omega⟩ : ℝ)) := by
  rw [ha.card_filter_sortedInitSubsetSum (fun t ↦
    (initSum a : ℝ) / 2 < (t : ℝ) ∧ (t : ℝ) - (initSum a : ℝ) / 2 < (a ⟨n - 2, by omega⟩ : ℝ))]
  refine le_trans (ha.choose_le_card_cubeVertexBoundary_lowerHalfSubsets hn)
    (Finset.card_le_card fun B hB ↦ ?_)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact ha.mem_upper_window_of_mem_cubeVertexBoundary_lowerHalfSubsets hn hB

/-- Lower-half symmetric midpoint-window bound: for `2 ≤ n`, at least
`(n - 1).choose ((n - 1) / 2)` sorted prefix subset sums satisfy `t_i < T / 2` and
`T / 2 - t_i < a ⟨n - 2, _⟩`. -/
theorem choose_le_card_lower_midpoint_window {n : ℕ} (hn : 2 ≤ n) {a : Fin n → ℕ}
    (ha : IsPosSumDistinctSeq a) :
    (n - 1).choose ((n - 1) / 2) ≤
      #(Finset.univ.filter fun i : Fin (2 ^ (n - 1)) ↦
          (ha.sortedInitSubsetSum i : ℝ) < (initSum a : ℝ) / 2 ∧
            (initSum a : ℝ) / 2 - (ha.sortedInitSubsetSum i : ℝ) <
              (a ⟨n - 2, by omega⟩ : ℝ)) := by
  let U := Finset.univ.filter fun i : Fin (2 ^ (n - 1)) ↦
    (initSum a : ℝ) / 2 < (ha.sortedInitSubsetSum i : ℝ) ∧
      (ha.sortedInitSubsetSum i : ℝ) - (initSum a : ℝ) / 2 < (a ⟨n - 2, by omega⟩ : ℝ)
  let L := Finset.univ.filter fun i : Fin (2 ^ (n - 1)) ↦
    (ha.sortedInitSubsetSum i : ℝ) < (initSum a : ℝ) / 2 ∧
      (initSum a : ℝ) / 2 - (ha.sortedInitSubsetSum i : ℝ) < (a ⟨n - 2, by omega⟩ : ℝ)
  have hbij : #U = #L := by
    refine Finset.card_bij (fun i _ ↦ i.rev) ?_
      (fun _ _ _ _ h ↦ Fin.rev_injective h) ?_
    · intro i hi
      simp only [U, L, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      have hsym :
          (ha.sortedInitSubsetSum i : ℝ) + (ha.sortedInitSubsetSum i.rev : ℝ) =
            (initSum a : ℝ) := by
        exact_mod_cast ha.sortedInitSubsetSum_add_rev i
      exact ⟨by linarith, by linarith⟩
    · intro j hj
      simp only [L, U, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      have hsym :
          (ha.sortedInitSubsetSum j : ℝ) + (ha.sortedInitSubsetSum j.rev : ℝ) =
            (initSum a : ℝ) := by
        exact_mod_cast ha.sortedInitSubsetSum_add_rev j
      exact ⟨j.rev, ⟨by linarith, by linarith⟩, Fin.rev_rev j⟩
  rw [← hbij]
  exact ha.choose_le_card_upper_midpoint_window hn

/-- Literal one-sided inequality `# {i | T / 2 - t_i < a ⟨n - 2, _⟩} ≥ (n - 1).choose ((n - 1) / 2)`
for `2 ≤ n`. -/
theorem choose_le_card_half_sub_lt_second_last {n : ℕ} (hn : 2 ≤ n) {a : Fin n → ℕ}
    (ha : IsPosSumDistinctSeq a) :
    (n - 1).choose ((n - 1) / 2) ≤
      #(Finset.univ.filter fun i : Fin (2 ^ (n - 1)) ↦
          (initSum a : ℝ) / 2 - (ha.sortedInitSubsetSum i : ℝ) <
            (a ⟨n - 2, by omega⟩ : ℝ)) := by
  refine le_trans (ha.choose_le_card_lower_midpoint_window hn)
    (Finset.card_le_card fun i hi ↦ ?_)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
  exact hi.2

/-- Two-sided midpoint-window lower bound around `T / 2` of radius `a ⟨n - 2, _⟩`:
`2 * (n - 1).choose ((n - 1) / 2) ≤ # {i | |t_i - T / 2| < a ⟨n - 2, _⟩}`. -/
theorem two_mul_choose_le_card_midpoint_window_second_last {n : ℕ} (hn : 2 ≤ n)
    {a : Fin n → ℕ} (ha : IsPosSumDistinctSeq a) :
    2 * (n - 1).choose ((n - 1) / 2) ≤
      #(Finset.univ.filter fun i : Fin (2 ^ (n - 1)) ↦
          |(ha.sortedInitSubsetSum i : ℝ) - (initSum a : ℝ) / 2| <
            (a ⟨n - 2, by omega⟩ : ℝ)) := by
  let U := Finset.univ.filter fun i : Fin (2 ^ (n - 1)) ↦
    (initSum a : ℝ) / 2 < (ha.sortedInitSubsetSum i : ℝ) ∧
      (ha.sortedInitSubsetSum i : ℝ) - (initSum a : ℝ) / 2 < (a ⟨n - 2, by omega⟩ : ℝ)
  let L := Finset.univ.filter fun i : Fin (2 ^ (n - 1)) ↦
    (ha.sortedInitSubsetSum i : ℝ) < (initSum a : ℝ) / 2 ∧
      (initSum a : ℝ) / 2 - (ha.sortedInitSubsetSum i : ℝ) < (a ⟨n - 2, by omega⟩ : ℝ)
  let W := Finset.univ.filter fun i : Fin (2 ^ (n - 1)) ↦
    |(ha.sortedInitSubsetSum i : ℝ) - (initSum a : ℝ) / 2| < (a ⟨n - 2, by omega⟩ : ℝ)
  have hdisj : Disjoint U L := by
    rw [Finset.disjoint_filter]
    intro i _ hU hL
    linarith [hU.1, hL.1]
  have hsub : U ∪ L ⊆ W := by
    intro i hi
    simp only [U, L, W, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      abs_lt] at hi ⊢
    rcases hi with hU | hL <;> constructor <;> linarith
  have hU_ge : (n - 1).choose ((n - 1) / 2) ≤ #U := ha.choose_le_card_upper_midpoint_window hn
  have hL_ge : (n - 1).choose ((n - 1) / 2) ≤ #L := ha.choose_le_card_lower_midpoint_window hn
  have hunion_le : #(U ∪ L) ≤ #W := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hdisj] at hunion_le
  change 2 * (n - 1).choose ((n - 1) / 2) ≤ #W
  omega

/-- Monotonicity of the two-sided midpoint window from radius `a ⟨n - 2, _⟩` to `a ⟨n - 1, _⟩`. -/
theorem card_midpoint_window_second_last_le_last {n : ℕ} (hn : 2 ≤ n) {a : Fin n → ℕ}
    (ha : IsPosSumDistinctSeq a) :
    #(Finset.univ.filter fun i : Fin (2 ^ (n - 1)) ↦
        |(ha.sortedInitSubsetSum i : ℝ) - (initSum a : ℝ) / 2| <
          (a ⟨n - 2, by omega⟩ : ℝ)) ≤
      #(Finset.univ.filter fun i : Fin (2 ^ (n - 1)) ↦
        |(ha.sortedInitSubsetSum i : ℝ) - (initSum a : ℝ) / 2| <
          (a ⟨n - 1, by omega⟩ : ℝ)) := by
  refine Finset.card_le_card fun i hi ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
  have hlt : (a ⟨n - 2, by omega⟩ : ℝ) < (a ⟨n - 1, by omega⟩ : ℝ) :=
    Nat.cast_lt.mpr (ha.second_last_lt_last hn)
  linarith

/-- Two-sided midpoint-window lower bound around `T / 2` of radius `a ⟨n - 1, _⟩`:
`2 * (n - 1).choose ((n - 1) / 2) ≤ # {i | |t_i - T / 2| < a ⟨n - 1, _⟩}`. -/
theorem two_mul_choose_le_card_midpoint_window_last {n : ℕ} (hn : 2 ≤ n) {a : Fin n → ℕ}
    (ha : IsPosSumDistinctSeq a) :
    2 * (n - 1).choose ((n - 1) / 2) ≤
      #(Finset.univ.filter fun i : Fin (2 ^ (n - 1)) ↦
          |(ha.sortedInitSubsetSum i : ℝ) - (initSum a : ℝ) / 2| <
            (a ⟨n - 1, by omega⟩ : ℝ)) :=
  le_trans (ha.two_mul_choose_le_card_midpoint_window_second_last hn)
    (ha.card_midpoint_window_second_last_le_last hn)

/-! ### 3. Midpoint-Interval Upper Bound and Main Combinatorial Theorem -/

/-- For all `1 ≤ n`, the open interval `(T / 2 - a_n, T / 2 + a_n)` contains at most `a_n` sorted
prefix subset sums. -/
theorem card_midpoint_window_le_last {n : ℕ} (hn : 1 ≤ n) {a : Fin n → ℕ}
    (ha : IsPosSumDistinctSeq a) :
    #(Finset.univ.filter fun i : Fin (2 ^ (n - 1)) ↦
        |(ha.sortedInitSubsetSum i : ℝ) - (initSum a : ℝ) / 2| <
          (a ⟨n - 1, by omega⟩ : ℝ)) ≤
      a ⟨n - 1, by omega⟩ := by
  let L : ℕ := a ⟨n - 1, by omega⟩
  let W := Finset.univ.filter fun i : Fin (2 ^ (n - 1)) ↦
    |(ha.sortedInitSubsetSum i : ℝ) - (initSum a : ℝ) / 2| < (L : ℝ)
  change #W ≤ L
  by_cases hW : W.Nonempty
  · let iMin := W.min' hW
    let iMax := W.max' hW
    have hsub : W ⊆ Finset.univ.filter fun j : Fin (2 ^ (n - 1)) ↦
        iMin.1 ≤ j.1 ∧ j.1 ≤ iMax.1 := by
      intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨Finset.min'_le W j hj, Finset.le_max' W j hj⟩
    have hcard_le : #W ≤ iMax.1 - iMin.1 + 1 := by
      refine le_trans (Finset.card_le_card hsub) ?_
      have hbij :
          #(Finset.univ.filter fun j : Fin (2 ^ (n - 1)) ↦ iMin.1 ≤ j.1 ∧ j.1 ≤ iMax.1) =
            #(Finset.Icc iMin.1 iMax.1) := by
        refine Finset.card_bij (fun j _ ↦ j.1) ?_ (fun _ _ _ _ h ↦ Fin.ext h) ?_
        · intro j hj
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
          exact Finset.mem_Icc.mpr hj
        · intro k hk
          rcases Finset.mem_Icc.mp hk with ⟨hk₁, hk₂⟩
          exact ⟨⟨k, lt_of_le_of_lt hk₂ iMax.2⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk₁, hk₂⟩, rfl⟩
      rw [hbij, Nat.card_Icc]
      have hle_minmax : iMin.1 ≤ iMax.1 := Finset.min'_le W iMax (Finset.max'_mem W hW)
      omega
    by_contra hgt
    have hle_minmax : iMin.1 ≤ iMax.1 := Finset.min'_le W iMax (Finset.max'_mem W hW)
    have hspan : iMin.1 + L ≤ iMax.1 := by omega
    have hi_lt : iMin.1 + L < 2 ^ (n - 1) := lt_of_le_of_lt hspan iMax.2
    have hgap := ha.sortedInitSubsetSum_add_two_mul_last_le hn hi_lt
    have hmono :
        ha.sortedInitSubsetSum ⟨iMin.1 + L, hi_lt⟩ ≤ ha.sortedInitSubsetSum iMax :=
      ha.sortedInitSubsetSum_mono (Fin.mk_le_mk.mpr hspan)
    have hmin_mem : iMin ∈ W := Finset.min'_mem W hW
    have hmax_mem : iMax ∈ W := Finset.max'_mem W hW
    simp only [W, Finset.mem_filter, Finset.mem_univ, true_and, abs_lt] at hmin_mem hmax_mem
    have hgap_real :
        (ha.sortedInitSubsetSum iMin : ℝ) + 2 * (L : ℝ) ≤
          (ha.sortedInitSubsetSum iMax : ℝ) := by
      exact_mod_cast le_trans hgap hmono
    linarith [hmin_mem.1, hmax_mem.2, hgap_real]
  · rw [Finset.not_nonempty_iff_eq_empty.mp hW, Finset.card_empty]
    exact Nat.zero_le _

/-- For every `2 ≤ n` and every `a : Fin n → ℕ` with positive distinct subset sums,
`2 * (n - 1).choose ((n - 1) / 2) ≤ a ⟨n - 1, _⟩`. -/
theorem two_mul_choose_le_last {n : ℕ} (hn : 2 ≤ n) {a : Fin n → ℕ}
    (ha : IsPosSumDistinctSeq a) :
    2 * (n - 1).choose ((n - 1) / 2) ≤ a ⟨n - 1, by omega⟩ :=
  le_trans (ha.two_mul_choose_le_card_midpoint_window_last hn)
    (ha.card_midpoint_window_le_last (by omega))

/-- Uniform lower bound valid for all `1 ≤ n`, matching `1` at `n = 1` and
`2 * (n - 1).choose ((n - 1) / 2)` for `2 ≤ n`. -/
theorem ite_two_mul_choose_le_last {n : ℕ} (hn : 1 ≤ n) {a : Fin n → ℕ}
    (ha : IsPosSumDistinctSeq a) :
    (if n = 1 then 1 else 2 * (n - 1).choose ((n - 1) / 2)) ≤ a ⟨n - 1, by omega⟩ := by
  split_ifs with hn1
  · exact ha.pos ⟨n - 1, by omega⟩
  · exact ha.two_mul_choose_le_last (by omega)

end IsPosSumDistinctSeq

/-- Equality attainment at `n = 2`: on `![1, 2]`, `2 * (2 - 1).choose ((2 - 1) / 2) = 2`. -/
theorem two_mul_choose_eq_last_one_two :
    2 * (2 - 1).choose ((2 - 1) / 2) = (![1, 2] : Fin 2 → ℕ) ⟨2 - 1, by omega⟩ := by
  decide

/-- Equality attainment at `n = 3`: on `![2, 3, 4]`, `2 * (3 - 1).choose ((3 - 1) / 2) = 4`. -/
theorem two_mul_choose_eq_last_two_three_four :
    2 * (3 - 1).choose ((3 - 1) / 2) = (![2, 3, 4] : Fin 3 → ℕ) ⟨3 - 1, by omega⟩ := by
  decide

/-- Boundary witness at `n = 1`: `![1]` satisfies `IsPosSumDistinctSeq`, while its largest
entry `1` is strictly less than `2 * (1 - 1).choose ((1 - 1) / 2) = 2`. -/
theorem singleton_one_lt_two_mul_choose :
    (![1] : Fin 1 → ℕ) ⟨1 - 1, by omega⟩ < 2 * (1 - 1).choose ((1 - 1) / 2) := by
  decide

section FinsetFormulation

open Finset

/-- For any finite set `A : Finset ℕ` of positive integers with distinct subset sums and
`2 ≤ #A`, its maximum element satisfies `2 * (#A - 1).choose ((#A - 1) / 2) ≤ A.max'`. -/
theorem IsPosSumDistinct.two_mul_choose_le_max' {A : Finset ℕ} (hA : IsPosSumDistinct A)
    (hcard : 2 ≤ #A) (hne : A.Nonempty := card_pos.mp (by omega)) :
    2 * (#A - 1).choose ((#A - 1) / 2) ≤ A.max' hne := by
  rw [← orderEmbOfFin_sub_one_eq_max' rfl (by omega) hne]
  exact (hA.isPosSumDistinctSeq_orderEmbOfFin rfl).two_mul_choose_le_last hcard

end FinsetFormulation

/-! ### 4. Central-Binomial Asymptotics, Wallis Bound, and Odd-`n` Catalan Identity -/

/-- Absorption identity `2 * (2 * k + 1).choose k = (2 * (k + 1)).choose (k + 1)` relating odd and
even central binomial coefficients. -/
theorem two_mul_odd_choose_eq_even_succ_choose (k : ℕ) :
    2 * (2 * k + 1).choose k = (2 * (k + 1)).choose (k + 1) := by
  apply Nat.eq_of_mul_eq_mul_right (Nat.succ_pos k)
  calc
    2 * (2 * k + 1).choose k * (k + 1)
      = (2 * k + 1).choose k * (2 * k + 1 + 1) := by ring
    _ = (2 * k + 1 + 1).choose k * (2 * k + 1 + 1 - k) := Nat.choose_mul_succ_eq (2 * k + 1) k
    _ = (2 * (k + 1)).choose k * (k + 2) := by
        have hsub : 2 * k + 1 + 1 - k = k + 2 := by omega
        have htop : 2 * k + 1 + 1 = 2 * (k + 1) := by omega
        rw [hsub, htop]
    _ = (2 * (k + 1)).choose (k + 1) * (k + 1) := by
        have hstep := Nat.choose_succ_right_eq (2 * (k + 1)) k
        have hsub : 2 * (k + 1) - k = k + 2 := by omega
        rw [hsub] at hstep
        exact hstep.symm

/-- Even-`n` central binomial identity `2 * (n - 1).choose ((n - 1) / 2) = n.choose (n / 2)` for
`2 ≤ n`. -/
theorem two_mul_choose_pred_eq_choose_of_even {n : ℕ} (hn : 2 ≤ n) (heven : Even n) :
    2 * (n - 1).choose ((n - 1) / 2) = n.choose (n / 2) := by
  rcases heven with ⟨k, rfl⟩
  obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  have h1 : d + 1 + (d + 1) - 1 = 2 * d + 1 := by omega
  have h2 : (2 * d + 1) / 2 = d := by omega
  have h3 : d + 1 + (d + 1) = 2 * (d + 1) := by omega
  have h4 : 2 * (d + 1) / 2 = d + 1 := by omega
  rw [h1, h2, h3, h4]
  exact two_mul_odd_choose_eq_even_succ_choose d

/-- Exact additive Catalan identity `(2 * k + 1).choose k + catalan k = 2 * (2 * k).choose k`. -/
theorem choose_add_catalan_eq_two_mul_choose (k : ℕ) :
    (2 * k + 1).choose k + catalan k = 2 * (2 * k).choose k := by
  apply Nat.eq_of_mul_eq_mul_left (Nat.succ_pos k)
  have hcat := succ_mul_catalan_eq_centralBinom k
  rw [Nat.centralBinom_eq_two_mul_choose] at hcat
  have habs : (k + 1) * (2 * k + 1).choose k = (2 * k + 1) * (2 * k).choose k := by
    have h := Nat.choose_mul_succ_eq (2 * k) k
    have hsub : 2 * k + 1 - k = k + 1 := by omega
    rw [hsub] at h
    linarith
  calc
    (k + 1) * ((2 * k + 1).choose k + catalan k)
      = (k + 1) * (2 * k + 1).choose k + (k + 1) * catalan k := Nat.mul_add _ _ _
    _ = (2 * k + 1) * (2 * k).choose k + (2 * k).choose k := by rw [habs, hcat]
    _ = (k + 1) * (2 * (2 * k).choose k) := by ring

/-- Exact subtractive Catalan identity `2 * (2 * k).choose k - (2 * k + 1).choose k = catalan k`. -/
theorem two_mul_choose_sub_choose_eq_catalan (k : ℕ) :
    2 * (2 * k).choose k - (2 * k + 1).choose k = catalan k := by
  have h := choose_add_catalan_eq_two_mul_choose k
  omega

/-- Additive Catalan identity for odd `n`:
`n.choose (n / 2) + catalan ((n - 1) / 2) = 2 * (n - 1).choose ((n - 1) / 2)`. -/
theorem choose_add_catalan_eq_two_mul_choose_pred_of_odd {n : ℕ} (hodd : Odd n) :
    n.choose (n / 2) + catalan ((n - 1) / 2) = 2 * (n - 1).choose ((n - 1) / 2) := by
  rcases hodd with ⟨k, rfl⟩
  have h1 : (2 * k + 1) / 2 = k := by omega
  have h2 : 2 * k + 1 - 1 = 2 * k := by omega
  have h3 : 2 * k / 2 = k := by omega
  rw [h1, h2, h3]
  exact choose_add_catalan_eq_two_mul_choose k

/-- Subtractive Catalan identity for odd `n`:
`2 * (n - 1).choose ((n - 1) / 2) - n.choose (n / 2) = catalan ((n - 1) / 2)`. -/
theorem two_mul_choose_pred_sub_choose_eq_catalan_of_odd {n : ℕ} (hodd : Odd n) :
    2 * (n - 1).choose ((n - 1) / 2) - n.choose (n / 2) = catalan ((n - 1) / 2) := by
  have h := choose_add_catalan_eq_two_mul_choose_pred_of_odd hodd
  omega

/-- Every Catalan number `catalan k` is strictly positive. -/
theorem catalan_pos (k : ℕ) : 0 < catalan k := by
  have h := succ_mul_catalan_eq_centralBinom k
  have hpos := Nat.centralBinom_pos k
  exact Nat.pos_of_ne_zero fun hk0 ↦ by simp [hk0] at h; omega

/-- For odd `n`, the Hasratyan–Ruszinkó bound `2 * (n - 1).choose ((n - 1) / 2)` is strictly
larger than the Dubroff–Fox–Xu bound `n.choose (n / 2)`. -/
theorem choose_lt_two_mul_choose_pred_of_odd {n : ℕ} (hodd : Odd n) :
    n.choose (n / 2) < 2 * (n - 1).choose ((n - 1) / 2) := by
  have h := choose_add_catalan_eq_two_mul_choose_pred_of_odd hodd
  have hpos := catalan_pos ((n - 1) / 2)
  omega

namespace IsPosSumDistinctSeq

/-- Explicit non-asymptotic Wallis–Hasratyan–Ruszinkó lower bound valid for every `2 ≤ n`:
`√(2 / π) * (2 ^ n / √(n + 1)) < a ⟨n - 1, _⟩`. -/
theorem sqrt_two_div_pi_mul_two_pow_div_sqrt_succ_lt_last {n : ℕ} (hn : 2 ≤ n)
    {a : Fin n → ℕ} (ha : IsPosSumDistinctSeq a) :
    Real.sqrt (2 / Real.pi) * ((2 : ℝ) ^ n / Real.sqrt ((n : ℝ) + 1)) <
      (a ⟨n - 1, by omega⟩ : ℝ) := by
  have hcomb : (2 * (n - 1).choose ((n - 1) / 2) : ℝ) ≤ (a ⟨n - 1, by omega⟩ : ℝ) := by
    exact_mod_cast ha.two_mul_choose_le_last hn
  refine lt_of_lt_of_le ?_ hcomb
  have hpi_pos : (0 : ℝ) < Real.pi := Real.pi_pos
  rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
  · have hk1 : 1 ≤ k := by omega
    have heven : 2 * (2 * k - 1).choose ((2 * k - 1) / 2) = (2 * k).choose k := by
      have h := two_mul_choose_pred_eq_choose_of_even hn ⟨k, by ring⟩
      simpa only [Nat.mul_div_cancel_left k zero_lt_two] using h
    have hwallis := Nat.four_pow_div_sqrt_pi_mul_lt_two_mul_choose k
    have h4 : (4 : ℝ) ^ k = (2 : ℝ) ^ (2 * k) := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul]
    have hlhs_eq :
        Real.sqrt (2 / Real.pi) * ((2 : ℝ) ^ (2 * k) / Real.sqrt (((2 * k : ℕ) : ℝ) + 1)) =
          (4 : ℝ) ^ k / Real.sqrt (Real.pi * ((k : ℝ) + 1 / 2)) := by
      have hden1_pos : (0 : ℝ) < ((2 * k : ℕ) : ℝ) + 1 := by positivity
      have hden2_pos : (0 : ℝ) < Real.pi * ((k : ℝ) + 1 / 2) := by positivity
      have hsq :
          (Real.sqrt (2 / Real.pi) *
              ((2 : ℝ) ^ (2 * k) / Real.sqrt (((2 * k : ℕ) : ℝ) + 1))) ^ 2 =
            ((4 : ℝ) ^ k / Real.sqrt (Real.pi * ((k : ℝ) + 1 / 2))) ^ 2 := by
        rw [mul_pow, div_pow, div_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt hden1_pos.le,
          Real.sq_sqrt hden2_pos.le, h4]
        push_cast
        field_simp [hpi_pos.ne', hden1_pos.ne', hden2_pos.ne']
      exact (sq_eq_sq₀ (by positivity) (by positivity)).mp hsq
    rw [hlhs_eq]
    have heven_real :
        (2 * (2 * k - 1).choose ((2 * k - 1) / 2) : ℝ) = ((2 * k).choose k : ℝ) := by
      exact_mod_cast heven
    linarith [hwallis, heven_real]
  · have hwallis := Nat.four_pow_div_sqrt_pi_mul_lt_two_mul_choose k
    have h2 :
        2 * ((4 : ℝ) ^ k / Real.sqrt (Real.pi * ((k : ℝ) + 1 / 2))) <
          (2 * (2 * k).choose k : ℝ) := by
      linarith
    have h4 : 2 * (4 : ℝ) ^ k = (2 : ℝ) ^ (2 * k + 1) := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul, pow_succ]
      ring
    have hstrict_sqrt :
        Real.sqrt (2 / Real.pi) *
            ((2 : ℝ) ^ (2 * k + 1) / Real.sqrt (((2 * k + 1 : ℕ) : ℝ) + 1)) <
          2 * ((4 : ℝ) ^ k / Real.sqrt (Real.pi * ((k : ℝ) + 1 / 2))) := by
      have heq_mid :
          2 * ((4 : ℝ) ^ k / Real.sqrt (Real.pi * ((k : ℝ) + 1 / 2))) =
            Real.sqrt (2 / Real.pi) *
              ((2 : ℝ) ^ (2 * k + 1) / Real.sqrt (((2 * k + 1 : ℕ) : ℝ))) := by
        have hden1_pos : (0 : ℝ) < ((2 * k + 1 : ℕ) : ℝ) := by positivity
        have hden2_pos : (0 : ℝ) < Real.pi * ((k : ℝ) + 1 / 2) := by positivity
        have hsq :
            (2 * ((4 : ℝ) ^ k / Real.sqrt (Real.pi * ((k : ℝ) + 1 / 2)))) ^ 2 =
              (Real.sqrt (2 / Real.pi) *
                ((2 : ℝ) ^ (2 * k + 1) / Real.sqrt (((2 * k + 1 : ℕ) : ℝ)))) ^ 2 := by
          rw [mul_pow, mul_pow, div_pow, div_pow, Real.sq_sqrt hden2_pos.le,
            Real.sq_sqrt (by positivity), Real.sq_sqrt hden1_pos.le, ← h4]
          push_cast
          field_simp [hpi_pos.ne', hden1_pos.ne', hden2_pos.ne']
        exact (sq_eq_sq₀ (by positivity) (by positivity)).mp hsq
      rw [heq_mid]
      refine mul_lt_mul_of_pos_left ?_ (by positivity)
      refine div_lt_div_of_pos_left (by positivity) (by positivity) ?_
      exact Real.sqrt_lt_sqrt (by positivity) (by linarith)
    have hidx : 2 * k + 1 - 1 = 2 * k := by omega
    have hdiv : 2 * k / 2 = k := by omega
    rw [hidx, hdiv]
    exact lt_trans hstrict_sqrt h2

/-- Sharpened explicit non-asymptotic Wallis lower bound for odd `n` (`3 ≤ n`):
`√(2 / π) * (2 ^ n / √n) < a ⟨n - 1, _⟩`. -/
theorem sqrt_two_div_pi_mul_two_pow_div_sqrt_lt_last_of_odd {n : ℕ} (hn : 3 ≤ n) (hodd : Odd n)
    {a : Fin n → ℕ} (ha : IsPosSumDistinctSeq a) :
    Real.sqrt (2 / Real.pi) * ((2 : ℝ) ^ n / Real.sqrt (n : ℝ)) <
      (a ⟨n - 1, by omega⟩ : ℝ) := by
  have hcomb : (2 * (n - 1).choose ((n - 1) / 2) : ℝ) ≤ (a ⟨n - 1, by omega⟩ : ℝ) := by
    exact_mod_cast ha.two_mul_choose_le_last (by omega)
  refine lt_of_lt_of_le ?_ hcomb
  rcases hodd with ⟨k, rfl⟩
  have hpi_pos : (0 : ℝ) < Real.pi := Real.pi_pos
  have hwallis := Nat.four_pow_div_sqrt_pi_mul_lt_two_mul_choose k
  have h4 : 2 * (4 : ℝ) ^ k = (2 : ℝ) ^ (2 * k + 1) := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul, pow_succ]; ring
  have hlhs_eq :
      Real.sqrt (2 / Real.pi) * ((2 : ℝ) ^ (2 * k + 1) / Real.sqrt ((2 * k + 1 : ℕ) : ℝ)) =
        2 * ((4 : ℝ) ^ k / Real.sqrt (Real.pi * ((k : ℝ) + 1 / 2))) := by
    have hden1_pos : (0 : ℝ) < ((2 * k + 1 : ℕ) : ℝ) := by positivity
    have hden2_pos : (0 : ℝ) < Real.pi * ((k : ℝ) + 1 / 2) := by positivity
    have hsq :
        (Real.sqrt (2 / Real.pi) *
            ((2 : ℝ) ^ (2 * k + 1) / Real.sqrt ((2 * k + 1 : ℕ) : ℝ))) ^ 2 =
          (2 * ((4 : ℝ) ^ k / Real.sqrt (Real.pi * ((k : ℝ) + 1 / 2)))) ^ 2 := by
      rw [mul_pow, mul_pow, div_pow, div_pow, Real.sq_sqrt (by positivity),
        Real.sq_sqrt hden1_pos.le, Real.sq_sqrt hden2_pos.le, ← h4]
      push_cast
      field_simp [hpi_pos.ne', hden1_pos.ne', hden2_pos.ne']
    exact (sq_eq_sq₀ (by positivity) (by positivity)).mp hsq
  have hidx : 2 * k + 1 - 1 = 2 * k := by omega
  have hdiv : 2 * k / 2 = k := by omega
  rw [hidx, hdiv, hlhs_eq]
  linarith

end IsPosSumDistinctSeq

private lemma tendsto_sqrt_ratio_shift (a b : ℝ) :
    Filter.Tendsto (fun m : ℕ ↦ Real.sqrt (((m : ℝ) + a) / ((m : ℝ) + b)))
      Filter.atTop (nhds 1) := by
  have hlin : ∀ c : ℝ,
      Filter.Tendsto (fun m : ℕ ↦ (1 : ℝ) + c / (m : ℝ)) Filter.atTop (nhds 1) := fun c ↦ by
    simpa only [add_zero] using
      tendsto_const_nhds.add
        (tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop (R := ℝ)))
  have hrat :
      Filter.Tendsto (fun m : ℕ ↦ ((m : ℝ) + a) / ((m : ℝ) + b)) Filter.atTop (nhds 1) := by
    have hdiv :
        Filter.Tendsto (fun m : ℕ ↦ ((1 : ℝ) + a / (m : ℝ)) / ((1 : ℝ) + b / (m : ℝ)))
          Filter.atTop (nhds (1 / 1)) :=
      (hlin a).div (hlin b) one_ne_zero
    rw [div_one] at hdiv
    refine hdiv.congr' ?_
    let M₀ : ℕ := Nat.ceil (|b| + 1) + 1
    filter_upwards [Filter.eventually_ge_atTop M₀] with m hm
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
    have hmb_pos : (0 : ℝ) < (m : ℝ) + b := by
      have hceil : |b| + 1 ≤ ((Nat.ceil (|b| + 1) : ℕ) : ℝ) := Nat.le_ceil _
      have hm_cast : (M₀ : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hm
      dsimp only [M₀] at hm_cast
      push_cast at hm_cast
      linarith [neg_abs_le b]
    field_simp [hm_pos.ne', hmb_pos.ne']
  have hcomp := (Real.continuous_sqrt.tendsto 1).comp hrat
  rw [Real.sqrt_one] at hcomp
  exact hcomp

/-- Full-sequence central-binomial-coefficient asymptotic formula:
$\binom{m}{\lfloor m / 2 \rfloor} / (2^m / \sqrt{m}) \to \sqrt{2 / \pi}$ as $m \to \infty$. -/
theorem tendsto_choose_half_div_two_pow_div_sqrt :
    Filter.Tendsto
      (fun m : ℕ ↦ (m.choose (m / 2) : ℝ) / ((2 : ℝ) ^ m / Real.sqrt (m : ℝ)))
      Filter.atTop (nhds (Real.sqrt (2 / Real.pi))) := by
  let f : ℕ → ℝ := fun m ↦ (m.choose (m / 2) : ℝ) / ((2 : ℝ) ^ m / Real.sqrt (m : ℝ))
  let low : ℕ → ℝ := fun m ↦ Real.sqrt (2 / Real.pi) * Real.sqrt ((m : ℝ) / ((m : ℝ) + 2))
  let high : ℕ → ℝ := fun m ↦ Real.sqrt (2 / Real.pi) * Real.sqrt ((m : ℝ) / ((m : ℝ) - 1))
  have hlow_lim : Filter.Tendsto low Filter.atTop (nhds (Real.sqrt (2 / Real.pi))) := by
    simpa only [mul_one, add_zero] using
      tendsto_const_nhds.mul (tendsto_sqrt_ratio_shift 0 2)
  have hhigh_lim : Filter.Tendsto high Filter.atTop (nhds (Real.sqrt (2 / Real.pi))) := by
    have hshift := tendsto_sqrt_ratio_shift 0 (-1)
    have heq : (fun m : ℕ ↦ Real.sqrt (((m : ℝ) + 0) / ((m : ℝ) + -1))) =
        fun m : ℕ ↦ Real.sqrt ((m : ℝ) / ((m : ℝ) - 1)) := by
      ext m; ring_nf
    rw [heq] at hshift
    simpa only [mul_one] using tendsto_const_nhds.mul hshift
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow_lim hhigh_lim ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop 2] with m hm
    have hpi_pos : (0 : ℝ) < Real.pi := Real.pi_pos
    rcases Nat.even_or_odd' m with ⟨k, rfl | rfl⟩
    · have hk1 : 1 ≤ k := by omega
      have hdiv : 2 * k / 2 = k := by omega
      have hw := (Nat.four_pow_div_sqrt_pi_mul_lt_two_mul_choose k).le
      have h4 : (4 : ℝ) ^ k = (2 : ℝ) ^ (2 * k) := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul]
      have hident :
          ((4 : ℝ) ^ k / Real.sqrt (Real.pi * ((k : ℝ) + 1 / 2))) /
              ((2 : ℝ) ^ (2 * k) / Real.sqrt ((2 * k : ℕ) : ℝ)) =
            Real.sqrt (2 / Real.pi) *
              Real.sqrt (((2 * k : ℕ) : ℝ) / (((2 * k : ℕ) : ℝ) + 1)) := by
        have hd1 : (0 : ℝ) < Real.pi * ((k : ℝ) + 1 / 2) := by positivity
        have hd2 : (0 : ℝ) < ((2 * k : ℕ) : ℝ) := by positivity
        have hd3 : (0 : ℝ) < ((2 * k : ℕ) : ℝ) + 1 := by positivity
        apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
        rw [div_pow, div_pow, div_pow, mul_pow, Real.sq_sqrt hd1.le, Real.sq_sqrt hd2.le,
          Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity), h4]
        push_cast
        field_simp [hpi_pos.ne', hd1.ne', hd2.ne', hd3.ne']
      have hstep1 :
          Real.sqrt (2 / Real.pi) *
              Real.sqrt (((2 * k : ℕ) : ℝ) / (((2 * k : ℕ) : ℝ) + 2)) ≤
            Real.sqrt (2 / Real.pi) *
              Real.sqrt (((2 * k : ℕ) : ℝ) / (((2 * k : ℕ) + 1 : ℝ))) := by
        refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (by positivity)
        exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
      have hstep2 :
          Real.sqrt (2 / Real.pi) *
              Real.sqrt (((2 * k : ℕ) : ℝ) / (((2 * k : ℕ) : ℝ) + 1)) ≤
            f (2 * k) := by
        dsimp only [f]
        rw [hdiv, ← hident]
        exact div_le_div_of_nonneg_right hw (by positivity)
      exact le_trans hstep1 hstep2
    · have hk1 : 1 ≤ k := by omega
      have hdiv : (2 * k + 1) / 2 = k := by omega
      have habs : ((2 * k + 1).choose k : ℝ) = ((2 * (k + 1)).choose (k + 1) : ℝ) / 2 := by
        have h := two_mul_odd_choose_eq_even_succ_choose k
        have hr : (2 : ℝ) * ((2 * k + 1).choose k : ℝ) = ((2 * (k + 1)).choose (k + 1) : ℝ) := by
          exact_mod_cast h
        linarith
      have hw := (Nat.four_pow_div_sqrt_pi_mul_lt_two_mul_choose (k + 1)).le
      have h4 : (4 : ℝ) ^ (k + 1) / 2 = (2 : ℝ) ^ (2 * k + 1) := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul]
        have hexp : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
        rw [hexp, pow_succ]
        ring
      have hident :
          (((4 : ℝ) ^ (k + 1) / Real.sqrt (Real.pi * (((k + 1 : ℕ) : ℝ) + 1 / 2))) / 2) /
              ((2 : ℝ) ^ (2 * k + 1) / Real.sqrt ((2 * k + 1 : ℕ) : ℝ)) =
            Real.sqrt (2 / Real.pi) *
              Real.sqrt (((2 * k + 1 : ℕ) : ℝ) / (((2 * k + 1 : ℕ) : ℝ) + 2)) := by
        have hd1 : (0 : ℝ) < Real.pi * (((k + 1 : ℕ) : ℝ) + 1 / 2) := by positivity
        have hd2 : (0 : ℝ) < ((2 * k + 1 : ℕ) : ℝ) := by positivity
        have hd3 : (0 : ℝ) < ((2 * k + 1 : ℕ) : ℝ) + 2 := by positivity
        apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
        rw [div_pow, div_pow, div_pow, div_pow, mul_pow, Real.sq_sqrt hd1.le, Real.sq_sqrt hd2.le,
          Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
        have h4_sq : ((4 : ℝ) ^ (k + 1)) ^ 2 = (2 ^ 2 : ℝ) * ((2 : ℝ) ^ (2 * k + 1)) ^ 2 := by
          rw [← h4]; ring
        rw [h4_sq]
        push_cast
        field_simp [hpi_pos.ne', hd1.ne', hd2.ne', hd3.ne']
        ring
      dsimp only [low, f]
      rw [hdiv, habs, ← hident]
      exact div_le_div_of_nonneg_right (div_le_div_of_nonneg_right hw (by positivity))
        (by positivity)
  · filter_upwards [Filter.eventually_ge_atTop 2] with m hm
    have hpi_pos : (0 : ℝ) < Real.pi := Real.pi_pos
    rcases Nat.even_or_odd' m with ⟨k, rfl | rfl⟩
    · have hk1 : 1 ≤ k := by omega
      have hdiv : 2 * k / 2 = k := by omega
      have hw := Nat.two_mul_choose_le_four_pow_div_sqrt_pi_mul hk1
      have h4 : (4 : ℝ) ^ k = (2 : ℝ) ^ (2 * k) := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul]
      have hident :
          ((4 : ℝ) ^ k / Real.sqrt (Real.pi * (k : ℝ))) /
              ((2 : ℝ) ^ (2 * k) / Real.sqrt ((2 * k : ℕ) : ℝ)) =
            Real.sqrt (2 / Real.pi) := by
        have hd1 : (0 : ℝ) < Real.pi * (k : ℝ) := by
          have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
          positivity
        have hd2 : (0 : ℝ) < ((2 * k : ℕ) : ℝ) := by
          have hk_pos : (0 : ℝ) < ((2 * k : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
          positivity
        apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
        rw [div_pow, div_pow, div_pow, Real.sq_sqrt hd1.le, Real.sq_sqrt hd2.le,
          Real.sq_sqrt (by positivity), h4]
        push_cast
        field_simp [hpi_pos.ne', hd1.ne', hd2.ne']
      have hstep1 : f (2 * k) ≤ Real.sqrt (2 / Real.pi) := by
        dsimp only [f]
        rw [hdiv, ← hident]
        exact div_le_div_of_nonneg_right hw (by positivity)
      have hstep2 : Real.sqrt (2 / Real.pi) ≤ high (2 * k) := by
        dsimp only [high]
        refine le_mul_of_one_le_right (by positivity) ?_
        have hden_pos : (0 : ℝ) < ((2 * k : ℕ) : ℝ) - 1 := by
          have h2 : (2 : ℝ) ≤ ((2 * k : ℕ) : ℝ) := Nat.cast_le.mpr hm
          linarith
        have h1_le : (1 : ℝ) ≤ ((2 * k : ℕ) : ℝ) / (((2 * k : ℕ) : ℝ) - 1) := by
          rw [one_le_div hden_pos]
          linarith
        simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt h1_le
      exact le_trans hstep1 hstep2
    · have hk1 : 1 ≤ k := by omega
      have hdiv : (2 * k + 1) / 2 = k := by omega
      have habs : ((2 * k + 1).choose k : ℝ) = ((2 * (k + 1)).choose (k + 1) : ℝ) / 2 := by
        have h := two_mul_odd_choose_eq_even_succ_choose k
        have hr : (2 : ℝ) * ((2 * k + 1).choose k : ℝ) = ((2 * (k + 1)).choose (k + 1) : ℝ) := by
          exact_mod_cast h
        linarith
      have hw := Nat.two_mul_choose_le_four_pow_div_sqrt_pi_mul (by omega : 1 ≤ k + 1)
      have h4 : (4 : ℝ) ^ (k + 1) / 2 = (2 : ℝ) ^ (2 * k + 1) := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul]
        have hexp : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
        rw [hexp, pow_succ]
        ring
      have hident :
          (((4 : ℝ) ^ (k + 1) / Real.sqrt (Real.pi * ((k + 1 : ℕ) : ℝ))) / 2) /
              ((2 : ℝ) ^ (2 * k + 1) / Real.sqrt ((2 * k + 1 : ℕ) : ℝ)) =
            Real.sqrt (2 / Real.pi) *
              Real.sqrt (((2 * k + 1 : ℕ) : ℝ) / (((2 * k + 1 : ℕ) : ℝ) + 1)) := by
        have hd1 : (0 : ℝ) < Real.pi * ((k + 1 : ℕ) : ℝ) := by positivity
        have hd2 : (0 : ℝ) < ((2 * k + 1 : ℕ) : ℝ) := by positivity
        have hd3 : (0 : ℝ) < ((2 * k + 1 : ℕ) : ℝ) + 1 := by positivity
        apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
        rw [div_pow, div_pow, div_pow, div_pow, mul_pow, Real.sq_sqrt hd1.le, Real.sq_sqrt hd2.le,
          Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
        have h4_sq : ((4 : ℝ) ^ (k + 1)) ^ 2 = (2 ^ 2 : ℝ) * ((2 : ℝ) ^ (2 * k + 1)) ^ 2 := by
          rw [← h4]; ring
        rw [h4_sq]
        push_cast
        field_simp [hpi_pos.ne', hd1.ne', hd2.ne', hd3.ne']
        ring
      have hstep1 :
          f (2 * k + 1) ≤
            Real.sqrt (2 / Real.pi) *
              Real.sqrt (((2 * k + 1 : ℕ) : ℝ) / (((2 * k + 1 : ℕ) : ℝ) + 1)) := by
        dsimp only [f]
        rw [hdiv, habs, ← hident]
        exact div_le_div_of_nonneg_right (div_le_div_of_nonneg_right hw (by positivity))
          (by positivity)
      have hstep2 :
          Real.sqrt (2 / Real.pi) *
              Real.sqrt (((2 * k + 1 : ℕ) : ℝ) / (((2 * k + 1 : ℕ) : ℝ) + 1)) ≤
            high (2 * k + 1) := by
        dsimp only [high]
        refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (by positivity)
        have hden_pos : (0 : ℝ) < ((2 * k + 1 : ℕ) : ℝ) - 1 := by
          have h2 : (2 : ℝ) ≤ ((2 * k + 1 : ℕ) : ℝ) := Nat.cast_le.mpr hm
          linarith
        exact div_le_div_of_nonneg_left (by positivity) hden_pos (by linarith)
      exact le_trans hstep1 hstep2

/-- Elementary inequality `2 ^ n / √n ≤ 2 ^ n / √(n - 1)` for `2 ≤ n`. -/
theorem two_pow_div_sqrt_le_two_pow_div_sqrt_pred {n : ℕ} (hn : 2 ≤ n) :
    (2 : ℝ) ^ n / Real.sqrt (n : ℝ) ≤ (2 : ℝ) ^ n / Real.sqrt ((n - 1 : ℕ) : ℝ) := by
  have hm_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  refine div_le_div_of_nonneg_left (by positivity) (Real.sqrt_pos.mpr hm_pos)
    (Real.sqrt_le_sqrt ?_)
  exact Nat.cast_le.mpr (Nat.sub_le n 1)

/-- Asymptotic consequence of the vertex-isoperimetric bound with denominator `√(n - 1)`: there
exists `ε₁ : ℕ → ℝ` tending to `0` such that every sum-distinct sequence `a : Fin n → ℕ` (`2 ≤ n`)
satisfies `(√(2 / π) - ε₁ n) * (2 ^ n / √(n - 1)) ≤ a ⟨n - 1, _⟩`. -/
theorem exists_tendsto_zero_last_ge_div_sqrt_pred :
    ∃ ε₁ : ℕ → ℝ, Filter.Tendsto ε₁ Filter.atTop (nhds 0) ∧
      ∀ ⦃n : ℕ⦄ (hn : 2 ≤ n) ⦃a : Fin n → ℕ⦄, IsPosSumDistinctSeq a →
        (Real.sqrt (2 / Real.pi) - ε₁ n) * ((2 : ℝ) ^ n / Real.sqrt ((n - 1 : ℕ) : ℝ)) ≤
          (a ⟨n - 1, by omega⟩ : ℝ) := by
  let ratio : ℕ → ℝ := fun m ↦ (m.choose (m / 2) : ℝ) / ((2 : ℝ) ^ m / Real.sqrt (m : ℝ))
  refine ⟨fun n ↦ Real.sqrt (2 / Real.pi) - ratio (n - 1), ?_, fun n hn a ha ↦ ?_⟩
  · have hshift : Filter.Tendsto (fun n : ℕ ↦ ratio (n - 1))
        Filter.atTop (nhds (Real.sqrt (2 / Real.pi))) :=
      tendsto_choose_half_div_two_pow_div_sqrt.comp (Filter.tendsto_sub_atTop_nat 1)
    have hsub := (tendsto_const_nhds (x := Real.sqrt (2 / Real.pi))).sub hshift
    rwa [sub_self] at hsub
  · have hm_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hsqrt_ne : Real.sqrt ((n - 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hpow_ne : (2 : ℝ) ^ (n - 1) ≠ 0 := by positivity
    have hpow : (2 : ℝ) ^ n = 2 * (2 : ℝ) ^ (n - 1) := by
      have hexp : n = (n - 1) + 1 := by omega
      conv_lhs => rw [hexp, pow_succ]
      ring
    have hlhs :
        (Real.sqrt (2 / Real.pi) - (Real.sqrt (2 / Real.pi) - ratio (n - 1))) *
            ((2 : ℝ) ^ n / Real.sqrt ((n - 1 : ℕ) : ℝ)) =
          (2 * (n - 1).choose ((n - 1) / 2) : ℝ) := by
      dsimp only [ratio]
      rw [sub_sub_cancel, hpow]
      field_simp [hsqrt_ne, hpow_ne]
    rw [hlhs]
    exact_mod_cast ha.two_mul_choose_le_last hn

/-- Asymptotic consequence of the vertex-isoperimetric bound with denominator `√n`: there exists
`ε₂ : ℕ → ℝ` tending to `0` such that every sum-distinct sequence `a : Fin n → ℕ` (`2 ≤ n`)
satisfies `(√(2 / π) - ε₂ n) * (2 ^ n / √n) ≤ a ⟨n - 1, _⟩`. -/
theorem exists_tendsto_zero_last_ge_div_sqrt :
    ∃ ε₂ : ℕ → ℝ, Filter.Tendsto ε₂ Filter.atTop (nhds 0) ∧
      ∀ ⦃n : ℕ⦄ (hn : 2 ≤ n) ⦃a : Fin n → ℕ⦄, IsPosSumDistinctSeq a →
        (Real.sqrt (2 / Real.pi) - ε₂ n) * ((2 : ℝ) ^ n / Real.sqrt (n : ℝ)) ≤
          (a ⟨n - 1, by omega⟩ : ℝ) := by
  obtain ⟨ε₁, hε₁, hbound⟩ := exists_tendsto_zero_last_ge_div_sqrt_pred
  refine ⟨fun n ↦ |ε₁ n|, ?_, fun n hn a ha ↦ ?_⟩
  · simpa only [abs_zero] using hε₁.abs
  · by_cases hpos : 0 ≤ Real.sqrt (2 / Real.pi) - |ε₁ n|
    · have h1 : Real.sqrt (2 / Real.pi) - |ε₁ n| ≤ Real.sqrt (2 / Real.pi) - ε₁ n :=
        sub_le_sub_left (le_abs_self _) _
      have h2 := two_pow_div_sqrt_le_two_pow_div_sqrt_pred hn
      have hmul :
          (Real.sqrt (2 / Real.pi) - |ε₁ n|) * ((2 : ℝ) ^ n / Real.sqrt (n : ℝ)) ≤
            (Real.sqrt (2 / Real.pi) - ε₁ n) *
              ((2 : ℝ) ^ n / Real.sqrt ((n - 1 : ℕ) : ℝ)) :=
        mul_le_mul h1 h2 (by positivity) (by linarith)
      exact le_trans hmul (hbound hn ha)
    · push Not at hpos
      have hneg :
          (Real.sqrt (2 / Real.pi) - |ε₁ n|) * ((2 : ℝ) ^ n / Real.sqrt (n : ℝ)) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg hpos.le (by positivity)
      exact le_trans hneg (by positivity)

end Papers.arxiv_2610_32580
