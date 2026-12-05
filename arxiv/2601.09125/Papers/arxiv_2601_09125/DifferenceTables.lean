module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ryota Inagaki, Tanya Khovanova,
   and Austin Luo, "Chip-firing on the Lattice of Nonnegative Integer Points",
   arXiv:2601.09125, https://arxiv.org/abs/2601.09125. Original paper copyright (c) 2026
   the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4
   for Formal Papers; no endorsement by the original authors is implied.
   See README.md. -/

public import Papers.arxiv_2601_09125.BottomTriangle

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Discussion and Difference Tables

This module formalizes Section 8 (, L624-730) and Section 9
(, L738-943) of `arXiv:2601.09125v2`:

1. **Difference table $F'_n(x, y)$ and initial rows** (`diffTable`, `diffOfRow`, `Example 8`,
   `Example 9`): defines $F'_n(x, y) = F_n(x - 1, y) - F_n(x, y - 1)$, verifies $F'_n(1, 0) = 2^n$
   and $F'_n(0, 1) = -2^n$, and computes the top five rows of $F_n$ (`Figure 7`,
   ) and $F'_n$ (`Figure 8`, ) together with their row
   maximums for $n > 3$.
2. **Antisymmetry and nonincreasing row maximums** (`Proposition 9.1`, `diffRowMax`,
   `exists_eq_diffRowMax`, `Proposition 9.2`): proves $F'_n(x, y) = -F'_n(y, x)$
   (`proposition_9_1_diff_table_sym`), proves $F'_n(x, y) \le \max\{F'_n(x - 1, y),
   F'_n(x, y - 1)\}$ for $x + y \ge 2$, verifies that `diffRowMax n i` is attained in row `i`
   (`exists_eq_diffRowMax`), and deduces that the row maximum of $F'_n$ is weakly decreasing
   (`proposition_9_2_nonincreasing_max`).
3. **Three-row comparison for $n = 11$, non-strict plateaus, and left-half unimodality**
   (`Example 10`, `Remark`, `Lemma 9.3`, `Theorem 9.4`): verifies the three highlighted rows of
   $F_{11}$ and their first-difference profiles in $F'_{11}$, exhibits equal consecutive
   positive differences in the left
   half of $F'_9$ (`remark_9_not_strictly_unimodal`), proves preservation of three-term weak
   monotonicity (`lemma_9_3_second_deriv_monotonicity`), and proves by induction on the row index
   that in the left half of every row of $F'_n$, entries first weakly increase and then weakly
   decrease (`theorem_9_4_left_half_unimodal`).

## Main declarations

- `Papers.arxiv_2601_09125.diffTable`, `Papers.arxiv_2601_09125.diffOfRow`
- `Papers.arxiv_2601_09125.diffTableRowList_succ_eq_diffOfRow`,
  `Papers.arxiv_2601_09125.diffTableRowList_succ_of_leftmost`,
  `Papers.arxiv_2601_09125.exists_diffTable_active_eq_diffOfRow`
- `Papers.arxiv_2601_09125.example_8_diff_table_origin_neighbors`
- `Papers.arxiv_2601_09125.example_9_beginning_of_table`
- `Papers.arxiv_2601_09125.proposition_9_1_diff_table_sym`
- `Papers.arxiv_2601_09125.diffRowMax`, `Papers.arxiv_2601_09125.exists_eq_diffRowMax`,
  `Papers.arxiv_2601_09125.proposition_9_2_nonincreasing_max`
- `Papers.arxiv_2601_09125.example_10_three_rows_diffs`
- `Papers.arxiv_2601_09125.remark_9_not_strictly_unimodal`
- `Papers.arxiv_2601_09125.lemma_9_3_second_deriv_monotonicity`
- `Papers.arxiv_2601_09125.theorem_9_4_left_half_unimodal`

## Source correspondence

- `5_Unlabeled_Chip_Firing_on_Grid.tex`:
  - `Example 8` (L742-747): `example_8_diff_table_origin_neighbors`.
  - `Example 9` (, , ,
    L750-778 & L780-781): `example_9_beginning_of_table`.
  - `Proposition 9.1` (, L793-795): `proposition_9_1_diff_table_sym`.
  - `Proposition 9.2` (, L799-801):
    `proposition_9_2_nonincreasing_max`.
  - `Example 10` (, , L626-725 & L816-904):
    `example_10_three_rows_diffs`.
  - `Remark` (, , L785-790 & L906-914):
    `remark_9_not_strictly_unimodal`.
  - `Lemma 9.3` (, L918-920):
    `lemma_9_3_second_deriv_monotonicity`.
  - `Theorem 9.4` (L932-934): `theorem_9_4_left_half_unimodal`.
-/

@[expose] public section

namespace Papers.arxiv_2601_09125

section DiffTableBasics

/-- The difference table $F'_n(x, y) = F_n(x - 1, y) - F_n(x, y - 1)$ (`Section 9`, L740-741). -/
noncomputable def diffTable (n : ℕ) (x y : ℤ) : ℤ :=
  (intermedConfig n (x - 1) y : ℤ) - (intermedConfig n x (y - 1) : ℤ)

theorem diffTable_def (n : ℕ) (x y : ℤ) :
    diffTable n x y = (intermedConfig n (x - 1) y : ℤ) - (intermedConfig n x (y - 1) : ℤ) :=
  rfl

/-- Computable first-difference profile `[a₀, a₁ - a₀, ..., aₖ - aₖ₋₁, -aₖ]` associated with a
nonzero row `L = [a₀, ..., aₖ]` of $F_n$. -/
def diffOfRow (L : List ℕ) : List ℤ :=
  List.zipWith (fun a b : ℕ ↦ (a : ℤ) - (b : ℤ)) (L ++ [0]) (0 :: L)

/-- Concrete verification of `Example 8` (L742-747): $F'_n(1, 0) = 2^n$ and $F'_n(0, 1) = -2^n$. -/
theorem example_8_diff_table_origin_neighbors (n : ℕ) :
    diffTable n 1 0 = (2 ^ n : ℤ) ∧ diffTable n 0 1 = -(2 ^ n : ℤ) := by
  unfold diffTable
  have h1 : intermedConfig n 1 (0 - 1) = 0 := intermedConfig_of_neg_right n 1 (by omega)
  have h2 : intermedConfig n (0 - 1) 1 = 0 := intermedConfig_of_neg_left n (by omega) 1
  rw [h1, h2]
  norm_num

/-- Noncomputable list `[F'(i, 0), F'(i - 1, 1), ..., F'(0, i)]` of entries in row `i` of $F'_n$.
-/
noncomputable def diffTableRowList (n i : ℕ) : List ℤ :=
  (List.range (i + 1)).map (fun y : ℕ ↦ diffTable n ((i : ℤ) - y) y)

/-- Maximum element in row `i` of the difference table $F'_n$ (`Section 9`, L748 & L799-801). -/
noncomputable def diffRowMax (n i : ℕ) : ℤ :=
  (diffTableRowList n i).foldr max 0

/-- Concrete verification of `Example 9` (, ,
, L750-778 & L780-781): for $n > 3$, rows `0..4` of $F_n$ and rows `1..5` of
$F'_n$ match Figures 7 and 8, with row maximums
`[2^n, 2^(n-1), 2^(n-2), 2^(n-2), 3 * 2^(n-4)]`. -/
theorem example_9_beginning_of_table {n : ℕ} (hn : 3 < n) :
    ((List.range 1).map (fun y : ℕ ↦ intermedConfig n (0 - y) y) = [2 ^ n] ∧
      (List.range 2).map (fun y : ℕ ↦ intermedConfig n (1 - y) y) =
        [2 ^ (n - 1), 2 ^ (n - 1)] ∧
      (List.range 3).map (fun y : ℕ ↦ intermedConfig n (2 - y) y) =
        [2 ^ (n - 2), 2 ^ (n - 1), 2 ^ (n - 2)] ∧
      (List.range 4).map (fun y : ℕ ↦ intermedConfig n (3 - y) y) =
        [2 ^ (n - 3), 3 * 2 ^ (n - 3), 3 * 2 ^ (n - 3), 2 ^ (n - 3)] ∧
      (List.range 5).map (fun y : ℕ ↦ intermedConfig n (4 - y) y) =
        [2 ^ (n - 4), 4 * 2 ^ (n - 4), 6 * 2 ^ (n - 4), 4 * 2 ^ (n - 4), 2 ^ (n - 4)]) ∧
    (diffTableRowList n 1 = [(2 ^ n : ℤ), -(2 ^ n : ℤ)] ∧
      diffTableRowList n 2 = [(2 ^ (n - 1) : ℤ), 0, -(2 ^ (n - 1) : ℤ)] ∧
      diffTableRowList n 3 =
        [(2 ^ (n - 2) : ℤ), (2 ^ (n - 2) : ℤ), -(2 ^ (n - 2) : ℤ), -(2 ^ (n - 2) : ℤ)] ∧
      diffTableRowList n 4 =
        [(2 ^ (n - 3) : ℤ), 2 * (2 ^ (n - 3) : ℤ), 0, -2 * (2 ^ (n - 3) : ℤ),
          -(2 ^ (n - 3) : ℤ)] ∧
      diffTableRowList n 5 =
        [(2 ^ (n - 4) : ℤ), 3 * (2 ^ (n - 4) : ℤ), 2 * (2 ^ (n - 4) : ℤ),
          -2 * (2 ^ (n - 4) : ℤ), -3 * (2 ^ (n - 4) : ℤ), -(2 ^ (n - 4) : ℤ)]) ∧
    ([1, 2, 3, 4, 5] : List ℕ).map (diffRowMax n) =
      [(2 ^ n : ℤ), (2 ^ (n - 1) : ℤ), (2 ^ (n - 2) : ℤ), (2 ^ (n - 2) : ℤ),
        3 * (2 ^ (n - 4) : ℤ)] := by
  have hpow2 : 2 * 2 ^ (n - 2) = 2 ^ (n - 1) := by
    have hsub : n - 1 = (n - 2) + 1 := by omega
    rw [hsub, pow_succ']
  have hf00 : intermedConfig n (0 : ℕ) (0 : ℕ) = 2 ^ n := by simp
  have hf10 : intermedConfig n (1 : ℕ) (0 : ℕ) = 2 ^ (n - 1) := by
    rw [intermedConfig_pascal_xy (by omega)]
    simp
  have hf01 : intermedConfig n (0 : ℕ) (1 : ℕ) = 2 ^ (n - 1) := by
    rw [intermedConfig_pascal_xy (by omega)]
    simp
  have hf20 : intermedConfig n (2 : ℕ) (0 : ℕ) = 2 ^ (n - 2) := by
    rw [intermedConfig_pascal_xy (by omega)]
    simp
  have hf11 : intermedConfig n (1 : ℕ) (1 : ℕ) = 2 ^ (n - 1) := by
    rw [intermedConfig_pascal_xy (by omega)]
    have hc : (1 + 1).choose 1 = 2 := by decide
    rw [hc, Nat.mul_comm, hpow2]
  have hf02 : intermedConfig n (0 : ℕ) (2 : ℕ) = 2 ^ (n - 2) := by
    rw [intermedConfig_pascal_xy (by omega)]
    simp
  have hf30 : intermedConfig n (3 : ℕ) (0 : ℕ) = 2 ^ (n - 3) := by
    rw [intermedConfig_pascal_xy (by omega)]
    simp
  have hf21 : intermedConfig n (2 : ℕ) (1 : ℕ) = 3 * 2 ^ (n - 3) := by
    rw [intermedConfig_pascal_xy (by omega)]
    have hc : (2 + 1).choose 2 = 3 := by decide
    rw [hc, Nat.mul_comm]
  have hf12 : intermedConfig n (1 : ℕ) (2 : ℕ) = 3 * 2 ^ (n - 3) := by
    rw [intermedConfig_pascal_xy (by omega)]
    have hc : (1 + 2).choose 1 = 3 := by decide
    rw [hc, Nat.mul_comm]
  have hf03 : intermedConfig n (0 : ℕ) (3 : ℕ) = 2 ^ (n - 3) := by
    rw [intermedConfig_pascal_xy (by omega)]
    simp
  have hf40 : intermedConfig n (4 : ℕ) (0 : ℕ) = 2 ^ (n - 4) := by
    rw [intermedConfig_pascal_xy (by omega)]
    simp
  have hf31 : intermedConfig n (3 : ℕ) (1 : ℕ) = 4 * 2 ^ (n - 4) := by
    rw [intermedConfig_pascal_xy (by omega)]
    have hc : (3 + 1).choose 3 = 4 := by decide
    rw [hc, Nat.mul_comm]
  have hf22 : intermedConfig n (2 : ℕ) (2 : ℕ) = 6 * 2 ^ (n - 4) := by
    rw [intermedConfig_pascal_xy (by omega)]
    have hc : (2 + 2).choose 2 = 6 := by decide
    rw [hc, Nat.mul_comm]
  have hf13 : intermedConfig n (1 : ℕ) (3 : ℕ) = 4 * 2 ^ (n - 4) := by
    rw [intermedConfig_pascal_xy (by omega)]
    have hc : (1 + 3).choose 1 = 4 := by decide
    rw [hc, Nat.mul_comm]
  have hf04 : intermedConfig n (0 : ℕ) (4 : ℕ) = 2 ^ (n - 4) := by
    rw [intermedConfig_pascal_xy (by omega)]
    simp
  push_cast at hf00 hf10 hf01 hf20 hf11 hf02 hf30 hf21 hf12 hf03 hf40 hf31 hf22 hf13 hf04
  have hneg_r : ∀ x : ℤ, intermedConfig n x (-1) = 0 :=
    fun x ↦ intermedConfig_of_neg_right n x (by omega)
  have hneg_l : ∀ y : ℤ, intermedConfig n (-1) y = 0 :=
    fun y ↦ intermedConfig_of_neg_left n (by omega) y
  have hd1 : diffTableRowList n 1 = [(2 ^ n : ℤ), -(2 ^ n : ℤ)] := by
    change [diffTable n 1 0, diffTable n 0 1] = _
    rw [(example_8_diff_table_origin_neighbors n).1, (example_8_diff_table_origin_neighbors n).2]
  have hd2 : diffTableRowList n 2 = [(2 ^ (n - 1) : ℤ), 0, -(2 ^ (n - 1) : ℤ)] := by
    change [diffTable n 2 0, diffTable n 1 1, diffTable n 0 2] = _
    unfold diffTable
    norm_num [hneg_r, hneg_l, hf10, hf01]
  have hd3 : diffTableRowList n 3 =
      [(2 ^ (n - 2) : ℤ), (2 ^ (n - 2) : ℤ), -(2 ^ (n - 2) : ℤ), -(2 ^ (n - 2) : ℤ)] := by
    change [diffTable n 3 0, diffTable n 2 1, diffTable n 1 2, diffTable n 0 3] = _
    unfold diffTable
    have hpow2z : (2 ^ (n - 1) : ℤ) = 2 * (2 ^ (n - 2) : ℤ) := by
      exact_mod_cast hpow2.symm
    norm_num [hneg_r, hneg_l, hf20, hf11, hf02, hpow2z]
    ring_nf
    simp
  have hd4 : diffTableRowList n 4 =
      [(2 ^ (n - 3) : ℤ), 2 * (2 ^ (n - 3) : ℤ), 0, -2 * (2 ^ (n - 3) : ℤ),
        -(2 ^ (n - 3) : ℤ)] := by
    change [diffTable n 4 0, diffTable n 3 1, diffTable n 2 2, diffTable n 1 3,
      diffTable n 0 4] = _
    unfold diffTable
    norm_num [hneg_r, hneg_l, hf30, hf21, hf12, hf03]
    ring_nf
    simp
  have hd5 : diffTableRowList n 5 =
      [(2 ^ (n - 4) : ℤ), 3 * (2 ^ (n - 4) : ℤ), 2 * (2 ^ (n - 4) : ℤ),
        -2 * (2 ^ (n - 4) : ℤ), -3 * (2 ^ (n - 4) : ℤ), -(2 ^ (n - 4) : ℤ)] := by
    change [diffTable n 5 0, diffTable n 4 1, diffTable n 3 2, diffTable n 2 3,
      diffTable n 1 4, diffTable n 0 5] = _
    unfold diffTable
    norm_num [hneg_r, hneg_l, hf40, hf31, hf22, hf13, hf04]
    ring_nf
    simp
  have htable1 :
      (List.range 1).map (fun y : ℕ ↦ intermedConfig n (0 - y) y) = [2 ^ n] ∧
        (List.range 2).map (fun y : ℕ ↦ intermedConfig n (1 - y) y) =
          [2 ^ (n - 1), 2 ^ (n - 1)] ∧
        (List.range 3).map (fun y : ℕ ↦ intermedConfig n (2 - y) y) =
          [2 ^ (n - 2), 2 ^ (n - 1), 2 ^ (n - 2)] ∧
        (List.range 4).map (fun y : ℕ ↦ intermedConfig n (3 - y) y) =
          [2 ^ (n - 3), 3 * 2 ^ (n - 3), 3 * 2 ^ (n - 3), 2 ^ (n - 3)] ∧
        (List.range 5).map (fun y : ℕ ↦ intermedConfig n (4 - y) y) =
          [2 ^ (n - 4), 4 * 2 ^ (n - 4), 6 * 2 ^ (n - 4), 4 * 2 ^ (n - 4), 2 ^ (n - 4)] := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · change [intermedConfig n 0 0] = _
      rw [hf00]
    · change [intermedConfig n 1 0, intermedConfig n 0 1] = _
      rw [hf10, hf01]
    · change [intermedConfig n 2 0, intermedConfig n 1 1, intermedConfig n 0 2] = _
      rw [hf20, hf11, hf02]
    · change [intermedConfig n 3 0, intermedConfig n 2 1, intermedConfig n 1 2,
        intermedConfig n 0 3] = _
      rw [hf30, hf21, hf12, hf03]
    · change [intermedConfig n 4 0, intermedConfig n 3 1, intermedConfig n 2 2,
        intermedConfig n 1 3, intermedConfig n 0 4] = _
      rw [hf40, hf31, hf22, hf13, hf04]
  refine ⟨htable1, ⟨hd1, hd2, hd3, hd4, hd5⟩, ?_⟩
  have hp0 : (0 : ℤ) < (2 ^ n : ℤ) := by positivity
  have hp1 : (0 : ℤ) < (2 ^ (n - 1) : ℤ) := by positivity
  have hp2 : (0 : ℤ) < (2 ^ (n - 2) : ℤ) := by positivity
  have hp3 : (0 : ℤ) < (2 ^ (n - 3) : ℤ) := by positivity
  have hp4 : (0 : ℤ) < (2 ^ (n - 4) : ℤ) := by positivity
  have hm1 : diffRowMax n 1 = (2 ^ n : ℤ) := by
    unfold diffRowMax
    rw [hd1]
    simp only [List.foldr_cons, List.foldr_nil]
    omega
  have hm2 : diffRowMax n 2 = (2 ^ (n - 1) : ℤ) := by
    unfold diffRowMax
    rw [hd2]
    simp only [List.foldr_cons, List.foldr_nil]
    omega
  have hm3 : diffRowMax n 3 = (2 ^ (n - 2) : ℤ) := by
    unfold diffRowMax
    rw [hd3]
    simp only [List.foldr_cons, List.foldr_nil]
    omega
  have hm4 : diffRowMax n 4 = 2 * (2 ^ (n - 3) : ℤ) := by
    unfold diffRowMax
    rw [hd4]
    simp only [List.foldr_cons, List.foldr_nil]
    omega
  have hm4' : diffRowMax n 4 = (2 ^ (n - 2) : ℤ) := by
    rw [hm4]
    have hpow3 : 2 * 2 ^ (n - 3) = 2 ^ (n - 2) := by
      have hsub : n - 2 = (n - 3) + 1 := by omega
      rw [hsub, pow_succ']
    exact_mod_cast hpow3
  have hm5 : diffRowMax n 5 = 3 * (2 ^ (n - 4) : ℤ) := by
    unfold diffRowMax
    rw [hd5]
    simp only [List.foldr_cons, List.foldr_nil]
    omega
  simp [hm1, hm2, hm3, hm4', hm5]

end DiffTableBasics

section SymmetryAndRowMax

/-- Antisymmetry of the difference table (`Proposition 9.1`, , L793-795):
$F'_n(x, y) = -F'_n(y, x)$ for all $x, y \in \mathbb{Z}$, and for every row $i \ge 1$ and index
$j \le i$, the $j$-th leftmost entry `diffTable n (i - j) j` is the negation of the $j$-th rightmost
entry `diffTable n j (i - j)`. -/
theorem proposition_9_1_diff_table_sym (n : ℕ) :
    (∀ x y : ℤ, diffTable n x y = -diffTable n y x) ∧
      ∀ i j : ℕ, 1 ≤ i → j ≤ i → diffTable n ((i : ℤ) - j) j = -diffTable n j ((i : ℤ) - j) := by
  have hsym : ∀ x y : ℤ, diffTable n x y = -diffTable n y x := by
    intro x y
    unfold diffTable
    rw [proposition_4_3_symmetry n (x - 1) y, proposition_4_3_symmetry n x (y - 1)]
    ring
  exact ⟨hsym, fun i j _ _ ↦ hsym ((i : ℤ) - j) j⟩

theorem diffTable_diag_zero (n : ℕ) (x : ℤ) :
    diffTable n x x = 0 := by
  have h := (proposition_9_1_diff_table_sym n).1 x x
  omega

/-- Pointwise recurrence upper bound (`Section 9`, L804-810): for every $x, y \in \mathbb{Z}$ with
$x + y \ge 2$, $F'_n(x, y) \le \max\{F'_n(x - 1, y), F'_n(x, y - 1)\}$. -/
theorem diffTable_le_max_parents (n : ℕ) {x y : ℤ} (hxy : 2 ≤ x + y) :
    diffTable n x y ≤ max (diffTable n (x - 1) y) (diffTable n x (y - 1)) := by
  unfold diffTable
  have hx2 : x - 1 - 1 = x - 2 := by omega
  have hy2 : y - 1 - 1 = y - 2 := by omega
  rw [hx2, hy2]
  have hr1 := intermedConfig_recurrence n (x := x - 1) (y := y) (by omega)
  have hr2 := intermedConfig_recurrence n (x := x) (y := y - 1) (by omega)
  rw [hx2] at hr1
  rw [hy2] at hr2
  rw [hr1, hr2]
  set a := intermedConfig n x (y - 2)
  set b := intermedConfig n (x - 1) (y - 1)
  set c := intermedConfig n (x - 2) y
  omega

private lemma le_foldr_max_of_mem {z : ℤ} {zs : List ℤ} (hz : z ∈ zs) :
    z ≤ zs.foldr max 0 := by
  induction zs with
  | nil =>
    simp at hz
  | cons w ws ih =>
    rw [List.mem_cons] at hz
    simp only [List.foldr_cons]
    rcases hz with rfl | hmem
    · exact le_max_left z _
    · exact le_trans (ih hmem) (le_max_right w _)

private lemma foldr_max_le_of_forall {B : ℤ} (hB0 : 0 ≤ B) {zs : List ℤ}
    (hall : ∀ z ∈ zs, z ≤ B) :
    zs.foldr max 0 ≤ B := by
  induction zs with
  | nil =>
    exact hB0
  | cons w ws ih =>
    simp only [List.foldr_cons]
    exact max_le (hall w (by simp)) (ih fun z hz ↦ hall z (by simp [hz]))

private lemma nonneg_foldr_max (zs : List ℤ) : 0 ≤ zs.foldr max 0 := by
  induction zs with
  | nil =>
    simp
  | cons w ws ih =>
    simp only [List.foldr_cons]
    exact le_trans ih (le_max_right w _)

theorem diffTable_le_diffRowMax (n i : ℕ) (y : ℤ) :
    diffTable n ((i : ℤ) - y) y ≤ diffRowMax n i := by
  by_cases hy0 : 0 ≤ y
  · by_cases hyi : y ≤ i
    · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hy0
      have hk_lt : k < i + 1 := by omega
      unfold diffRowMax diffTableRowList
      apply le_foldr_max_of_mem
      rw [List.mem_map]
      exact ⟨k, List.mem_range.mpr hk_lt, rfl⟩
    · have hx_neg : (i : ℤ) - y - 1 < 0 := by omega
      have hx_neg2 : (i : ℤ) - y < 0 := by omega
      unfold diffTable diffRowMax
      rw [intermedConfig_of_neg_left n hx_neg, intermedConfig_of_neg_left n hx_neg2]
      simp [nonneg_foldr_max]
  · have hy_neg : y < 0 := by omega
    have hy_neg2 : y - 1 < 0 := by omega
    unfold diffTable diffRowMax
    rw [intermedConfig_of_neg_right n _ hy_neg, intermedConfig_of_neg_right n _ hy_neg2]
    simp [nonneg_foldr_max]

private lemma foldr_max_zero_eq_zero_or_mem :
    ∀ zs : List ℤ, zs.foldr max 0 = 0 ∨ zs.foldr max 0 ∈ zs
  | [] => Or.inl rfl
  | w :: ws => by
    simp only [List.foldr_cons]
    rcases le_total w (ws.foldr max 0) with hle | hle
    · rw [max_eq_right hle]
      rcases foldr_max_zero_eq_zero_or_mem ws with h0 | hmem
      · exact Or.inl h0
      · exact Or.inr (List.mem_cons_of_mem w hmem)
    · rw [max_eq_left hle]
      exact Or.inr List.mem_cons_self

/-- `diffRowMax n i` is attained as an entry of row `i` of $F'_n$ (`Section 9`, L748 &
L799-801). -/
theorem exists_eq_diffRowMax (n i : ℕ) :
    ∃ y : ℤ, diffTable n ((i : ℤ) - y) y = diffRowMax n i := by
  unfold diffRowMax
  rcases foldr_max_zero_eq_zero_or_mem (diffTableRowList n i) with h0 | hmem
  · refine ⟨-1, ?_⟩
    rw [h0]
    unfold diffTable
    rw [intermedConfig_of_neg_right n _ (by omega : (-1 : ℤ) < 0),
      intermedConfig_of_neg_right n _ (by omega : (-1 : ℤ) - 1 < 0)]
    simp
  · unfold diffTableRowList at hmem
    rw [List.mem_map] at hmem
    rcases hmem with ⟨k, _, hk⟩
    exact ⟨k, hk⟩

/-- Nonincreasing row maximums in the difference table (`Proposition 9.2`,
, L799-801): for every $n \ge 0$ and every $i \ge 1$, the maximum
element of row $i + 1$ of $F'_n$ is no greater than that of row $i$ of $F'_n$. -/
theorem proposition_9_2_nonincreasing_max (n : ℕ) {i : ℕ} (hi : 1 ≤ i) :
    diffRowMax n (i + 1) ≤ diffRowMax n i := by
  unfold diffRowMax
  refine foldr_max_le_of_forall (nonneg_foldr_max _) fun z hz ↦ ?_
  unfold diffTableRowList at hz
  rw [List.mem_map] at hz
  rcases hz with ⟨y, _, rfl⟩
  have hbound := diffTable_le_max_parents n
    (x := ((i + 1 : ℕ) : ℤ) - y) (y := y) (by omega)
  have hx1 : (((i + 1 : ℕ) : ℤ) - y - 1) = (i : ℤ) - y := by omega
  have hx2 : (((i + 1 : ℕ) : ℤ) - y) = (i : ℤ) - ((y : ℤ) - 1) := by omega
  have hp1 : diffTable n (((i + 1 : ℕ) : ℤ) - y - 1) y ≤ diffRowMax n i := by
    rw [hx1]
    exact diffTable_le_diffRowMax n i y
  have hp2 : diffTable n (((i + 1 : ℕ) : ℤ) - y) ((y : ℤ) - 1) ≤ diffRowMax n i := by
    rw [hx2]
    exact diffTable_le_diffRowMax n i ((y : ℤ) - 1)
  unfold diffRowMax at hp1 hp2
  exact le_trans hbound (max_le hp1 hp2)

end SymmetryAndRowMax

section DiffOfRowBridge

private lemma map_eq_replicate_zero {α : Type*} (l : List α) (f : α → ℕ)
    (hf : ∀ x ∈ l, f x = 0) : l.map f = List.replicate l.length 0 := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp [hf x List.mem_cons_self, ih (fun y hy ↦ hf y (List.mem_cons_of_mem x hy)),
      List.replicate_succ]

private lemma cons_zero_replicate_int {α : Type*} (k : ℕ) (a : α) :
    a :: List.replicate k a = List.replicate k a ++ [a] := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [List.replicate_succ, List.cons_append]
    exact congrArg (a :: ·) ih

private lemma zipWith_sub_append_eq_len {xs₁ xs₂ ys₁ ys₂ : List ℕ}
    (hlen : xs₁.length = ys₁.length) :
    List.zipWith (fun a b : ℕ ↦ (a : ℤ) - (b : ℤ)) (xs₁ ++ xs₂) (ys₁ ++ ys₂) =
      List.zipWith (fun a b : ℕ ↦ (a : ℤ) - (b : ℤ)) xs₁ ys₁ ++
        List.zipWith (fun a b : ℕ ↦ (a : ℤ) - (b : ℤ)) xs₂ ys₂ := by
  induction xs₁ generalizing ys₁ with
  | nil =>
    cases ys₁ with
    | nil => rfl
    | cons _ _ => simp at hlen
  | cons x xs₁ ih =>
    cases ys₁ with
    | nil => simp at hlen
    | cons y ys₁ =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      simp [ih hlen]

private lemma zipWith_sub_replicate_zero (k : ℕ) :
    List.zipWith (fun a b : ℕ ↦ (a : ℤ) - (b : ℤ)) (List.replicate k 0) (List.replicate k 0) =
      List.replicate k 0 := by
  induction k with
  | zero => rfl
  | succ k _ =>
    simp [List.replicate_succ]

private lemma diffOfRow_pad_zero (y₀ : ℕ) (L : List ℕ) :
    diffOfRow (List.replicate y₀ 0 ++ L ++ List.replicate y₀ 0) =
      List.replicate y₀ 0 ++ diffOfRow L ++ List.replicate y₀ 0 := by
  unfold diffOfRow
  have hlhs1 : (List.replicate y₀ 0 ++ L ++ List.replicate y₀ 0) ++ [0] =
      List.replicate y₀ 0 ++ ((L ++ [0]) ++ List.replicate y₀ 0) := by
    simp only [List.append_assoc, List.singleton_append, cons_zero_replicate_int]
  have hlhs2 : 0 :: (List.replicate y₀ 0 ++ L ++ List.replicate y₀ 0) =
      List.replicate y₀ 0 ++ ((0 :: L) ++ List.replicate y₀ 0) := by
    rw [List.append_assoc, ← List.cons_append, cons_zero_replicate_int]
    simp only [List.append_assoc, List.cons_append, List.nil_append]
  rw [hlhs1, hlhs2]
  have hz1 := zipWith_sub_append_eq_len (xs₁ := List.replicate y₀ 0)
    (ys₁ := List.replicate y₀ 0) (xs₂ := (L ++ [0]) ++ List.replicate y₀ 0)
    (ys₂ := (0 :: L) ++ List.replicate y₀ 0) rfl
  have hz2 := zipWith_sub_append_eq_len (xs₁ := L ++ [0]) (ys₁ := 0 :: L)
    (xs₂ := List.replicate y₀ 0) (ys₂ := List.replicate y₀ 0) (by simp)
  rw [hz1, hz2, zipWith_sub_replicate_zero, List.append_assoc]

/-- Row `i + 1` of the difference table $F'_n$ equals `diffOfRow` applied to row `i` of $F_n$. -/
theorem diffTableRowList_succ_eq_diffOfRow (n i : ℕ) :
    diffTableRowList n (i + 1) = diffOfRow (intermedRowList n i) := by
  unfold diffTableRowList diffOfRow
  have hlen_ir : (intermedRowList n i).length = i + 1 := intermedRowList_length n i
  refine List.ext_getElem ?_ fun y hy₁ hy₂ ↦ ?_
  · simp [hlen_ir]
  · simp only [List.length_map, List.length_range] at hy₁
    simp only [List.getElem_map, List.getElem_range, List.getElem_zipWith, diffTable_def]
    have hfirst : intermedConfig n (((i + 1 : ℕ) : ℤ) - y - 1) y =
        (intermedRowList n i ++ [0])[y]'(by simp [hlen_ir]; omega) := by
      have hx : (((i + 1 : ℕ) : ℤ) - y - 1) = (i : ℤ) - y := by omega
      rw [hx]
      by_cases hylt : y < i + 1
      · have hget : (intermedRowList n i ++ [0])[y]'(by simp [hlen_ir]; omega) =
            (intermedRowList n i)[y]'(by omega) :=
          List.getElem_append_left (by omega)
        rw [hget, intermedConfig_eq_intermedRowList, List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem (by omega)]
        rfl
      · have hyeq : y = i + 1 := by omega
        subst hyeq
        have hget : (intermedRowList n i ++ [0])[i + 1]'(by simp [hlen_ir]) = 0 := by
          rw [List.getElem_append_right (by omega)]
          simp [hlen_ir]
        rw [hget]
        exact intermedConfig_of_neg_left n (by omega) _
    have hsecond : intermedConfig n (((i + 1 : ℕ) : ℤ) - y) ((y : ℤ) - 1) =
        (0 :: intermedRowList n i)[y]'(by simp [hlen_ir]; omega) := by
      cases y with
      | zero =>
        simp only [List.getElem_cons_zero]
        exact intermedConfig_of_neg_right n _ (by omega)
      | succ y' =>
        simp only [List.getElem_cons_succ]
        have hx : (((i + 1 : ℕ) : ℤ) - ((y' + 1 : ℕ) : ℤ)) = (i : ℤ) - y' := by omega
        have hy' : (((y' + 1 : ℕ) : ℤ) - 1) = (y' : ℤ) := by omega
        rw [hx, hy', intermedConfig_eq_intermedRowList, List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem (by omega)]
        rfl
    rw [hfirst, hsecond]

/-- Given a symmetric active support `[y₀, i - y₀]` for row `i` of $F_n$, row `i + 1` of $F'_n$
is `diffOfRow (nonzeroRowEntries n i)` padded by `y₀` zeros on each side, and the active slice
of `diffTable n` on row `i + 1` agrees entrywise with `diffOfRow (nonzeroRowEntries n i)`. -/
theorem diffTableRowList_succ_of_leftmost {n i y₀ : ℕ} (hy₀ : 2 * y₀ ≤ i)
    (hiff : ∀ y ≤ i, 0 < intermedConfig n ((i : ℤ) - y) y ↔ y₀ ≤ y ∧ y ≤ i - y₀)
    (hlist : nonzeroRowEntries n i =
      (List.range (i - 2 * y₀ + 1)).map
        (fun k ↦ intermedConfig n ((i : ℤ) - (y₀ + k : ℕ)) (y₀ + k : ℕ))) :
    diffTableRowList n (i + 1) =
      List.replicate y₀ 0 ++ diffOfRow (nonzeroRowEntries n i) ++ List.replicate y₀ 0 ∧
    (List.range (i - 2 * y₀ + 2)).map
        (fun k : ℕ ↦ diffTable n (((i + 1 : ℕ) : ℤ) - (y₀ + k : ℕ)) (y₀ + k : ℕ)) =
      diffOfRow (nonzeroRowEntries n i) := by
  have hdecomp : intermedRowList n i =
      List.replicate y₀ 0 ++ nonzeroRowEntries n i ++ List.replicate y₀ 0 := by
    rw [intermedRowList_eq_map_range, hlist]
    have hsplit : i + 1 = y₀ + (i - 2 * y₀ + 1) + y₀ := by omega
    rw [hsplit, List.range_add, List.range_add]
    simp only [List.map_append, List.map_map]
    have hleft : List.map (fun y : ℕ ↦ intermedConfig n ((i : ℤ) - y) y) (List.range y₀) =
        List.replicate y₀ 0 := by
      have hm := map_eq_replicate_zero (List.range y₀)
        (fun y : ℕ ↦ intermedConfig n ((i : ℤ) - y) y) fun y hy ↦ by
          rw [List.mem_range] at hy
          by_contra hne
          have hp : 0 < intermedConfig n ((i : ℤ) - y) y := Nat.pos_of_ne_zero hne
          have hmem := (hiff y (by omega)).mp hp
          omega
      simpa using hm
    have hright : List.map
        ((fun y : ℕ ↦ intermedConfig n ((i : ℤ) - y) y) ∘
          fun x ↦ y₀ + (i - 2 * y₀ + 1) + x) (List.range y₀) =
        List.replicate y₀ 0 := by
      have hm := map_eq_replicate_zero (List.range y₀)
        ((fun y : ℕ ↦ intermedConfig n ((i : ℤ) - y) y) ∘
          fun x ↦ y₀ + (i - 2 * y₀ + 1) + x) fun x hx ↦ by
          rw [List.mem_range] at hx
          dsimp [Function.comp]
          by_contra hne
          have hp : 0 < intermedConfig n ((i : ℤ) - (y₀ + (i - 2 * y₀ + 1) + x : ℕ))
              (y₀ + (i - 2 * y₀ + 1) + x : ℕ) := Nat.pos_of_ne_zero hne
          have hmem := (hiff (y₀ + (i - 2 * y₀ + 1) + x) (by omega)).mp hp
          omega
      simpa using hm
    rw [hleft, hright]
    rfl
  have hfull : diffTableRowList n (i + 1) =
      List.replicate y₀ 0 ++ diffOfRow (nonzeroRowEntries n i) ++ List.replicate y₀ 0 := by
    rw [diffTableRowList_succ_eq_diffOfRow, hdecomp, diffOfRow_pad_zero]
  refine ⟨hfull, ?_⟩
  have hlen_d : (diffOfRow (nonzeroRowEntries n i)).length = i - 2 * y₀ + 2 := by
    unfold diffOfRow
    simp [hlist]
  refine List.ext_getElem (by simp [hlen_d]) fun k hk₁ hk₂ ↦ ?_
  simp only [List.length_map, List.length_range] at hk₁
  simp only [List.getElem_map, List.getElem_range]
  have hyk : y₀ + k < (diffTableRowList n (i + 1)).length := by
    unfold diffTableRowList
    simp
    omega
  have hlhs : (diffTableRowList n (i + 1))[y₀ + k]'hyk =
      diffTable n (((i + 1 : ℕ) : ℤ) - (y₀ + k : ℕ)) (y₀ + k : ℕ) := by
    unfold diffTableRowList
    simp
  rw [← hlhs]
  have hrhs : (diffTableRowList n (i + 1))[y₀ + k]'hyk =
      (diffOfRow (nonzeroRowEntries n i))[k]'hk₂ := by
    have hidx : y₀ + k < (List.replicate y₀ 0 ++ diffOfRow (nonzeroRowEntries n i) ++
        List.replicate y₀ 0).length := by
      rw [← hfull]
      exact hyk
    have heq : (diffTableRowList n (i + 1))[y₀ + k]'hyk =
        (List.replicate y₀ 0 ++ diffOfRow (nonzeroRowEntries n i) ++
          List.replicate y₀ 0)[y₀ + k]'hidx := by
      simp [hfull]
    rw [heq, List.getElem_append_left (by simp [hlen_d]; omega),
      List.getElem_append_right (by simp)]
    simp
  exact hrhs

/-- For any positive-length row `i` of $F_n$, there is a unique symmetric leftmost column `y₀`
with `rowLength n i = i - 2 * y₀ + 1` such that row `i + 1` of $F'_n$ is `diffOfRow` of row `i`'s
nonzero entries padded by `y₀` zeros on each side, and its active slice agrees with `diffOfRow`. -/
theorem exists_diffTable_active_eq_diffOfRow {n i : ℕ} (hlen : 0 < rowLength n i) :
    ∃ y₀ : ℕ, 2 * y₀ ≤ i ∧ rowLength n i = i - 2 * y₀ + 1 ∧
      diffTableRowList n (i + 1) =
        List.replicate y₀ 0 ++ diffOfRow (nonzeroRowEntries n i) ++ List.replicate y₀ 0 ∧
      (List.range (rowLength n i + 1)).map
          (fun k : ℕ ↦ diffTable n (((i + 1 : ℕ) : ℤ) - (y₀ + k : ℕ)) (y₀ + k : ℕ)) =
        diffOfRow (nonzeroRowEntries n i) := by
  have hlt : i < firstZeroRow n := (rowLength_pos_iff_lt_firstZeroRow n i).mp hlen
  have hsum : 0 < chipsEnteringRow n i := chipsEnteringRow_pos_of_lt_firstZeroRow hlt
  rw [chipsEnteringRow_def] at hsum
  obtain ⟨ya, hya_mem, hya_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero (ne_of_gt hsum)
  rw [Finset.mem_range] at hya_mem
  have hya_le : ya ≤ i := by omega
  have hya_pos : 0 < intermedConfig n ((i : ℤ) - ya) ya := Nat.pos_of_ne_zero hya_ne
  obtain ⟨y₀, hy₀, hiff, hlist, hlen_eq⟩ := exists_leftmost_col_of_row_pos ⟨ya, hya_le, hya_pos⟩
  obtain ⟨hfull, hactive⟩ := diffTableRowList_succ_of_leftmost hy₀ hiff hlist
  refine ⟨y₀, hy₀, hlen_eq, hfull, ?_⟩
  have hlen1 : rowLength n i + 1 = i - 2 * y₀ + 2 := by omega
  rw [hlen1]
  exact hactive

end DiffOfRowBridge

section ExamplesAndUnimodality

/-- Concrete verification of `Example 10` (, ,
L626-725 & L816-904): for $n = 11$, rows `11` (end of top triangle), `48` (first row of maximum
length `19 = maxRowLength 11`), and `208` (`R(18)`, start of bottom triangle
`firstZeroRow 11 - bottomTriangleRows 11 = 208`) of $F_{11}$ and their corresponding rows/slices
in $F'_{11}$ (`diffTableRowList` and `diffTable`, matching `diffOfRow`) match Figures 6 and 10. -/
theorem example_10_three_rows_diffs :
    let r11 := [1, 11, 55, 165, 330, 462, 462, 330, 165, 55, 11, 1]
    let r48 := [1, 6, 18, 38, 66, 102, 143, 181, 208, 218, 208, 181, 143, 102, 66, 38, 18, 6, 1]
    let r208 := [1, 3, 5, 7, 9, 11, 13, 15, 17, 18, 17, 15, 13, 11, 9, 7, 5, 3, 1]
    let d11 : List ℤ := [1, 10, 44, 110, 165, 132, 0, -132, -165, -110, -44, -10, -1]
    let d48 : List ℤ :=
      [1, 5, 12, 20, 28, 36, 41, 38, 27, 10, -10, -27, -38, -41, -36, -28, -20, -12, -5, -1]
    let d208 : List ℤ :=
      [1, 2, 2, 2, 2, 2, 2, 2, 2, 1, -1, -2, -2, -2, -2, -2, -2, -2, -2, -1]
    nonzeroRowEntries 11 11 = r11 ∧
      nonzeroRowEntries 11 48 = r48 ∧
      (∀ k < 48, rowLength 11 k < 19) ∧
      rowLength 11 48 = 19 ∧
      maxRowLength 11 = 19 ∧
      nonzeroRowEntries 11 208 = r208 ∧
      IsMinimalRowInConfig 11 208 18 ∧
      firstZeroRow 11 - bottomTriangleRows 11 = 208 ∧
      diffOfRow r11 = d11 ∧
      diffOfRow r48 = d48 ∧
      diffOfRow r208 = d208 ∧
      diffTableRowList 11 12 = d11 ∧
      (List.range 20).map (fun k : ℕ ↦ diffTable 11 (34 - k) (15 + k)) = d48 ∧
      diffTableRowList 11 49 = List.replicate 15 0 ++ d48 ++ List.replicate 15 0 ∧
      (List.range 20).map (fun k : ℕ ↦ diffTable 11 (114 - k) (95 + k)) = d208 ∧
      diffTableRowList 11 209 = List.replicate 95 0 ++ d208 ++ List.replicate 95 0 := by
  intro r11 r48 r208 d11 d48 d208
  have h11 : nonzeroRowEntries 11 11 = r11 :=
    (nonzeroRowEntries_eq_stepN 11 11).trans (by decide)
  have h25 : nonzeroRowEntries 11 25 =
      [1, 7, 24, 60, 118, 192, 264, 309, 309, 264, 192, 118, 60, 24, 7, 1] :=
    (nonzeroRowEntries_eq_stepN 11 25).trans (by decide)
  have h48 : nonzeroRowEntries 11 48 = r48 := by
    have h := (nonzeroRowStepN_eq 11 25 23).symm
    rw [h25] at h
    exact h.trans (by decide)
  have h50 : nonzeroRowEntries 11 50 =
      [1, 7, 20, 40, 68, 103, 141, 177, 203, 212, 203, 177, 141, 103, 68, 40, 20, 7, 1] := by
    have h := (nonzeroRowStepN_eq 11 25 25).symm
    rw [h25] at h
    exact h.trans (by decide)
  have h75 : nonzeroRowEntries 11 75 =
      [3, 13, 31, 54, 78, 103, 128, 147, 157, 157, 147, 128, 103, 78, 54, 31, 13, 3] := by
    have h := (nonzeroRowStepN_eq 11 50 25).symm
    rw [h50] at h
    exact h.trans (by decide)
  have h100 : nonzeroRowEntries 11 100 =
      [1, 7, 21, 39, 57, 75, 93, 110, 122, 126, 122, 110, 93, 75, 57, 39, 21, 7, 1] := by
    have h := (nonzeroRowStepN_eq 11 75 25).symm
    rw [h75] at h
    exact h.trans (by decide)
  have h125 : nonzeroRowEntries 11 125 =
      [3, 12, 24, 37, 51, 65, 79, 92, 100, 100, 92, 79, 65, 51, 37, 24, 12, 3] := by
    have h := (nonzeroRowStepN_eq 11 100 25).symm
    rw [h100] at h
    exact h.trans (by decide)
  have h150 : nonzeroRowEntries 11 150 =
      [1, 6, 14, 23, 33, 43, 53, 63, 72, 76, 72, 63, 53, 43, 33, 23, 14, 6, 1] := by
    have h := (nonzeroRowStepN_eq 11 125 25).symm
    rw [h125] at h
    exact h.trans (by decide)
  have h175 : nonzeroRowEntries 11 175 =
      [3, 9, 15, 21, 27, 33, 39, 45, 50, 50, 45, 39, 33, 27, 21, 15, 9, 3] := by
    have h := (nonzeroRowStepN_eq 11 150 25).symm
    rw [h150] at h
    exact h.trans (by decide)
  have h200 : nonzeroRowEntries 11 200 =
      [1, 4, 8, 12, 16, 19, 21, 23, 25, 26, 25, 23, 21, 19, 16, 12, 8, 4, 1] := by
    have h := (nonzeroRowStepN_eq 11 175 25).symm
    rw [h175] at h
    exact h.trans (by decide)
  have h208 : nonzeroRowEntries 11 208 = r208 := by
    have h := (nonzeroRowStepN_eq 11 200 8).symm
    rw [h200] at h
    exact h.trans (by decide)
  have h225 : nonzeroRowEntries 11 225 = [1, 1] := by
    have h := (nonzeroRowStepN_eq 11 208 17).symm
    rw [h208] at h
    exact h.trans (by decide)
  have h226 : nonzeroRowEntries 11 226 = [] := by
    have h := (nonzeroRowStepN_eq 11 225 1).symm
    rw [h225] at h
    exact h.trans (by decide)
  have hfzr : firstZeroRow 11 = 226 := by
    have hle := firstZeroRow_le_of_nonzeroRowEntries_nil h226
    have hlt : 225 < firstZeroRow 11 := by
      apply (rowLength_pos_iff_lt_firstZeroRow 11 225).mp
      rw [rowLength_def, h225]
      decide
    omega
  have hchunk : ∀ s k L, nonzeroRowEntries 11 s = L →
      (List.range k).map (fun j ↦ rowLength 11 (s + j)) = nonzeroRowLengthsFrom k L := by
    intro s k L hL
    have h := (nonzeroRowLengthsFrom_eq 11 s k).symm
    rw [hL] at h
    exact h
  have hc0 : (List.range 25).map (rowLength 11) = nonzeroRowLengthsFrom 25 [2 ^ 11] := by
    simpa using hchunk 0 25 [2 ^ 11] (nonzeroRowEntries_zero 11)
  have hc1 := hchunk 25 25 _ h25
  have hc2 := hchunk 50 25 _ h50
  have hc3 := hchunk 75 25 _ h75
  have hc4 := hchunk 100 25 _ h100
  have hc5 := hchunk 125 25 _ h125
  have hc6 := hchunk 150 25 _ h150
  have hc7 := hchunk 175 25 _ h175
  have hc8 := hchunk 200 26 _ h200
  have hls226 : (List.range 226).map (rowLength 11) =
      nonzeroRowLengthsFrom 25 [2 ^ 11] ++
      nonzeroRowLengthsFrom 25
        [1, 7, 24, 60, 118, 192, 264, 309, 309, 264, 192, 118, 60, 24, 7, 1] ++
      nonzeroRowLengthsFrom 25
        [1, 7, 20, 40, 68, 103, 141, 177, 203, 212, 203, 177, 141, 103, 68, 40, 20, 7, 1] ++
      nonzeroRowLengthsFrom 25
        [3, 13, 31, 54, 78, 103, 128, 147, 157, 157, 147, 128, 103, 78, 54, 31, 13, 3] ++
      nonzeroRowLengthsFrom 25
        [1, 7, 21, 39, 57, 75, 93, 110, 122, 126, 122, 110, 93, 75, 57, 39, 21, 7, 1] ++
      nonzeroRowLengthsFrom 25
        [3, 12, 24, 37, 51, 65, 79, 92, 100, 100, 92, 79, 65, 51, 37, 24, 12, 3] ++
      nonzeroRowLengthsFrom 25
        [1, 6, 14, 23, 33, 43, 53, 63, 72, 76, 72, 63, 53, 43, 33, 23, 14, 6, 1] ++
      nonzeroRowLengthsFrom 25
        [3, 9, 15, 21, 27, 33, 39, 45, 50, 50, 45, 39, 33, 27, 21, 15, 9, 3] ++
      nonzeroRowLengthsFrom 26
        [1, 4, 8, 12, 16, 19, 21, 23, 25, 26, 25, 23, 21, 19, 16, 12, 8, 4, 1] := by
    have hsplit : (226 : ℕ) = 25 + 25 + 25 + 25 + 25 + 25 + 25 + 25 + 26 := by decide
    rw [hsplit]
    simp only [List.range_add, List.map_append, List.map_map, Function.comp_def]
    rw [hc0, hc1, hc2, hc3, hc4, hc5, hc6, hc7, hc8]
  have hfold_app : ∀ a b : List ℕ,
      (a ++ b).foldr max 0 = max (a.foldr max 0) (b.foldr max 0) := by
    intro a b
    induction a with
    | nil => simp
    | cons x xs ih => simp [ih, max_assoc]
  have hmax11 : maxRowLength 11 = 19 := by
    rw [maxRowLength_eq_foldr_of_le (k := 226) (by omega), hls226]
    simp only [hfold_app]
    decide
  have hbt11 : bottomTriangleRows 11 = 18 := by
    rw [bottomTriangleRows_eq_of_fzr hfzr _ hls226]
    decide
  have hbt_start : firstZeroRow 11 - bottomTriangleRows 11 = 208 := by omega
  have hfirst19 : ∀ k < 48, rowLength 11 k < 19 := by
    have hls2 : (List.range 23).map (fun j ↦ rowLength 11 (25 + j)) =
        nonzeroRowLengthsFrom 23
          [1, 7, 24, 60, 118, 192, 264, 309, 309, 264, 192, 118, 60, 24, 7, 1] :=
      hchunk 25 23 _ h25
    have hb1 : ∀ x ∈ nonzeroRowLengthsFrom 25 [2 ^ 11], x < 19 := by decide
    have hb2 : ∀ x ∈ nonzeroRowLengthsFrom 23
        [1, 7, 24, 60, 118, 192, 264, 309, 309, 264, 192, 118, 60, 24, 7, 1], x < 19 := by
      decide
    intro k hk
    by_cases hk25 : k < 25
    · have hmem : rowLength 11 k ∈ (List.range 25).map (rowLength 11) :=
        List.mem_map_of_mem (List.mem_range.mpr hk25)
      rw [hc0] at hmem
      exact hb1 _ hmem
    · have hmem : rowLength 11 (25 + (k - 25)) ∈
          (List.range 23).map (fun j ↦ rowLength 11 (25 + j)) :=
        List.mem_map_of_mem (List.mem_range.mpr (by omega))
      rw [hls2] at hmem
      have hk_eq : 25 + (k - 25) = k := by omega
      rw [hk_eq] at hmem
      exact hb2 _ hmem
  have hlen11 : rowLength 11 11 = 12 := by
    rw [rowLength_def, h11]
    decide
  have hlen48 : rowLength 11 48 = 19 := by
    rw [rowLength_def, h48]
    decide
  have hlen208 : rowLength 11 208 = 19 := by
    rw [rowLength_def, h208]
    decide
  have hmin208 : IsMinimalRowInConfig 11 208 18 := by
    rw [isMinimalRowInConfig_def, h208]
    decide
  have hd11 : diffOfRow r11 = d11 := by decide
  have hd48 : diffOfRow r48 = d48 := by decide
  have hd208 : diffOfRow r208 = d208 := by decide
  obtain ⟨y11, hy11_le, hy11_len, hfull11, _⟩ :=
    exists_diffTable_active_eq_diffOfRow (n := 11) (i := 11) (by omega)
  have hy11_eq : y11 = 0 := by omega
  subst hy11_eq
  rw [h11, hd11] at hfull11
  simp only [List.replicate_zero, List.nil_append, List.append_nil] at hfull11
  obtain ⟨y48, hy48_le, hy48_len, hfull48, hact48⟩ :=
    exists_diffTable_active_eq_diffOfRow (n := 11) (i := 48) (by omega)
  have hy48_eq : y48 = 15 := by omega
  subst hy48_eq
  rw [h48, hd48] at hfull48 hact48
  rw [hlen48] at hact48
  have hact48' : (List.range 20).map (fun k : ℕ ↦ diffTable 11 (34 - k) (15 + k)) = d48 := by
    rw [← hact48]
    refine List.map_congr_left fun k _ ↦ ?_
    have hx : (34 : ℤ) - (k : ℤ) = ((48 + 1 : ℕ) : ℤ) - ((15 + k : ℕ) : ℤ) := by omega
    have hy : (15 : ℤ) + (k : ℤ) = ((15 + k : ℕ) : ℤ) := by omega
    rw [hx, hy]
  obtain ⟨y208, hy208_le, hy208_len, hfull208, hact208⟩ :=
    exists_diffTable_active_eq_diffOfRow (n := 11) (i := 208) (by omega)
  have hy208_eq : y208 = 95 := by omega
  subst hy208_eq
  rw [h208, hd208] at hfull208 hact208
  rw [hlen208] at hact208
  have hact208' : (List.range 20).map (fun k : ℕ ↦ diffTable 11 (114 - k) (95 + k)) = d208 := by
    rw [← hact208]
    refine List.map_congr_left fun k _ ↦ ?_
    have hx : (114 : ℤ) - (k : ℤ) = ((208 + 1 : ℕ) : ℤ) - ((95 + k : ℕ) : ℤ) := by omega
    have hy : (95 : ℤ) + (k : ℤ) = ((95 + k : ℕ) : ℤ) := by omega
    rw [hx, hy]
  exact ⟨h11, h48, hfirst19, hlen48, hmax11, h208, hmin208, hbt_start,
    hd11, hd48, hd208, hfull11, hact48', hfull48, hact208', hfull208⟩

/-- Formalization of the `Remark` (, , L785-790 &
L906-914): in the left half of $F'_9$, consecutive positive entries can be equal (for instance on
row `81` of $F'_9$, where `diffTable 9 46 35 = diffTable 9 45 36 = 2`), so entries do not strictly
increase and strictly decrease. -/
theorem remark_9_not_strictly_unimodal :
    35 < 36 ∧ 2 * 36 ≤ 81 ∧
      diffTable 9 (81 - 35) 35 = 2 ∧
      diffTable 9 (81 - 36) 36 = 2 ∧
      diffTable 9 (81 - 35) 35 = diffTable 9 (81 - 36) 36 := by
  have hm9 : maxRowLength 9 = 13 := by
    have h := example_7_max_row_length_ap.1
    simp only [List.map_cons, List.map_nil, List.cons.injEq] at h
    exact h.2.2.2.2.2.2.2.2.2.1
  have hb9 : bottomTriangleRows 9 = 12 := by
    have hc := bottomTriangleConjecture_verified_small 9 (by decide) le_rfl
    omega
  have hf9 : firstZeroRow 9 = 92 := example_6_row_lengths_nine.1
  have hmin80 : IsMinimalRowInConfig 9 80 12 := by
    have hbt := (bottomTriangle_consists_of_minimalRows (n := 9) (by decide)).2.2 12
      (by decide) (by omega)
    rw [hf9] at hbt
    exact hbt
  rw [isMinimalRowInConfig_def] at hmin80
  have hpos_len : 0 < rowLength 9 80 := by
    rw [rowLength_def, hmin80]
    decide
  have hlt80 : 80 < firstZeroRow 9 := (rowLength_pos_iff_lt_firstZeroRow 9 80).mp hpos_len
  have hsum80 : 0 < chipsEnteringRow 9 80 := chipsEnteringRow_pos_of_lt_firstZeroRow hlt80
  rw [chipsEnteringRow_def] at hsum80
  obtain ⟨ya, hya_mem, hya_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero (ne_of_gt hsum80)
  rw [Finset.mem_range] at hya_mem
  have hya_le : ya ≤ 80 := by omega
  have hya_pos : 0 < intermedConfig 9 ((80 : ℤ) - ya) ya := Nat.pos_of_ne_zero hya_ne
  obtain ⟨y₀, _, _, hlist80, hlen80⟩ :=
    exists_leftmost_col_of_row_pos ⟨ya, hya_le, hya_pos⟩
  have hy₀_val : y₀ = 34 := by
    rw [rowLength_def, hmin80, minimalRow_length] at hlen80
    omega
  subst hy₀_val
  have hget : ∀ k (hk : k < 13),
      intermedConfig 9 ((80 : ℤ) - ((34 + k : ℕ) : ℤ)) ((34 + k : ℕ) : ℤ) =
        (minimalRow 12)[k]'(by simp [hk]) := by
    intro k hk
    have h1 : (nonzeroRowEntries 9 80)[k]'(by simpa [hmin80] using hk) =
        (minimalRow 12)[k]'(by simp [hk]) := by
      simp only [hmin80]
    rw [← h1]
    simp only [hlist80, List.getElem_map, List.getElem_range]
    norm_num
  have hv0 := hget 0 (by decide)
  have hv1 := hget 1 (by decide)
  have hv2 := hget 2 (by decide)
  have hm0 : (minimalRow 12)[0]'(by decide) = 1 := by decide
  have hm1 : (minimalRow 12)[1]'(by decide) = 3 := by decide
  have hm2 : (minimalRow 12)[2]'(by decide) = 5 := by decide
  rw [hm0] at hv0
  rw [hm1] at hv1
  rw [hm2] at hv2
  norm_num at hv0 hv1 hv2
  have hd35 : diffTable 9 (81 - 35) 35 = 2 := by
    unfold diffTable
    norm_num [hv1, hv0]
  have hd36 : diffTable 9 (81 - 36) 36 = 2 := by
    unfold diffTable
    norm_num [hv2, hv1]
  exact ⟨by decide, by decide, hd35, hd36, by rw [hd35, hd36]⟩

/-- Preservation of weak monotonicity across rows in $F'_n$ (`Lemma 9.3`,
, L918-920): for any $x_0, y_0 \in \mathbb{Z}$ with
$x_0 + y_0 \ge 0$,
1. if $F'_n(x_0, y_0 + 1) \le F'_n(x_0 - 1, y_0 + 2) \le F'_n(x_0 - 2, y_0 + 3)$, then
   $F'_n(x_0, y_0 + 2) \le F'_n(x_0 - 1, y_0 + 3)$;
2. if $F'_n(x_0, y_0 + 1) \ge F'_n(x_0 - 1, y_0 + 2) \ge F'_n(x_0 - 2, y_0 + 3)$, then
   $F'_n(x_0, y_0 + 2) \ge F'_n(x_0 - 1, y_0 + 3)$. -/
theorem lemma_9_3_second_deriv_monotonicity (n : ℕ) {x₀ y₀ : ℤ} (hsum : 0 ≤ x₀ + y₀) :
    (diffTable n x₀ (y₀ + 1) ≤ diffTable n (x₀ - 1) (y₀ + 2) →
      diffTable n (x₀ - 1) (y₀ + 2) ≤ diffTable n (x₀ - 2) (y₀ + 3) →
      diffTable n x₀ (y₀ + 2) ≤ diffTable n (x₀ - 1) (y₀ + 3)) ∧
    (diffTable n (x₀ - 1) (y₀ + 2) ≤ diffTable n x₀ (y₀ + 1) →
      diffTable n (x₀ - 2) (y₀ + 3) ≤ diffTable n (x₀ - 1) (y₀ + 2) →
      diffTable n (x₀ - 1) (y₀ + 3) ≤ diffTable n x₀ (y₀ + 2)) := by
  unfold diffTable
  have hx1 : x₀ - 1 - 1 = x₀ - 2 := by omega
  have hx2 : x₀ - 2 - 1 = x₀ - 3 := by omega
  have hy1 : y₀ + 2 - 1 = y₀ + 1 := by omega
  have hy2 : y₀ + 1 - 1 = y₀ := by omega
  have hy3 : y₀ + 3 - 1 = y₀ + 2 := by omega
  rw [hx1, hx2, hy1, hy2, hy3]
  have hr1 := intermedConfig_recurrence n (x := x₀ - 1) (y := y₀ + 2) (by omega)
  have hr2 := intermedConfig_recurrence n (x := x₀) (y := y₀ + 1) (by omega)
  have hr3 := intermedConfig_recurrence n (x := x₀ - 2) (y := y₀ + 3) (by omega)
  rw [hx1, hy1] at hr1
  rw [hy2] at hr2
  rw [hx2, hy3] at hr3
  rw [hr1, hr2, hr3]
  set f0 := intermedConfig n x₀ y₀
  set f1 := intermedConfig n (x₀ - 1) (y₀ + 1)
  set f2 := intermedConfig n (x₀ - 2) (y₀ + 2)
  set f3 := intermedConfig n (x₀ - 3) (y₀ + 3)
  refine ⟨fun h12 h23 ↦ by omega, fun h12 h23 ↦ by omega⟩

private lemma int_mono_of_step {f : ℤ → ℤ} {B : ℤ}
    (hstep : ∀ y : ℤ, y + 1 ≤ B → f y ≤ f (y + 1)) :
    ∀ y₁ y₂ : ℤ, y₁ ≤ y₂ → y₂ ≤ B → f y₁ ≤ f y₂ := by
  intro y₁ y₂ hle hB
  obtain ⟨d, hd⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ y₂ - y₁)
  have hy₂_eq : y₂ = y₁ + d := by omega
  subst hy₂_eq
  clear hd
  induction d with
  | zero =>
    simp
  | succ d ih =>
    have hprev := ih (by omega) (by omega)
    have hnext := hstep (y₁ + d) (by omega)
    have hcast : y₁ + ((d + 1 : ℕ) : ℤ) = y₁ + d + 1 := by omega
    rw [hcast]
    exact le_trans hprev hnext

private lemma int_anti_of_step {f : ℤ → ℤ} {A : ℤ} {i : ℕ}
    (hstep : ∀ y : ℤ, A ≤ y → 2 * (y + 1) ≤ (i : ℤ) → f (y + 1) ≤ f y) :
    ∀ y₁ y₂ : ℤ, A ≤ y₁ → y₁ ≤ y₂ → 2 * y₂ ≤ (i : ℤ) → f y₂ ≤ f y₁ := by
  intro y₁ y₂ hA hle hB
  obtain ⟨d, hd⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ y₂ - y₁)
  have hy₂_eq : y₂ = y₁ + d := by omega
  subst hy₂_eq
  clear hd
  induction d with
  | zero =>
    simp
  | succ d ih =>
    have hprev := ih (by omega) (by omega)
    have hcast : y₁ + ((d + 1 : ℕ) : ℤ) = y₁ + d + 1 := by omega
    have hnext := hstep (y₁ + d) (by omega) (by omega)
    rw [hcast]
    exact le_trans hnext hprev

private lemma diffTable_congr (n : ℕ) {x₁ x₂ y₁ y₂ : ℤ} (hx : x₁ = x₂) (hy : y₁ = y₂) :
    diffTable n x₁ y₁ = diffTable n x₂ y₂ := by
  rw [hx, hy]

/-- Left-half unimodality of the difference table (`Theorem 9.4`, L932-934): in the left half
($2 y \le i$) of every row `i` of $F'_n$, the entries `diffTable n (i - y) y` first weakly increase
and then weakly decrease (there exists a peak column $0 \le p$ with $2 p \le i$ up to which entries
weakly increase and from which up to $\lfloor i / 2 \rfloor$ entries weakly decrease). -/
theorem theorem_9_4_left_half_unimodal (n i : ℕ) :
    ∃ p : ℤ, 0 ≤ p ∧ 2 * p ≤ (i : ℤ) ∧
      (∀ y₁ y₂ : ℤ, y₁ ≤ y₂ → y₂ ≤ p →
        diffTable n ((i : ℤ) - y₁) y₁ ≤ diffTable n ((i : ℤ) - y₂) y₂) ∧
      ∀ y₁ y₂ : ℤ, p ≤ y₁ → y₁ ≤ y₂ → 2 * y₂ ≤ (i : ℤ) →
        diffTable n ((i : ℤ) - y₂) y₂ ≤ diffTable n ((i : ℤ) - y₁) y₁ := by
  induction i with
  | zero =>
    refine ⟨0, le_rfl, by simp, fun y₁ y₂ hle hy₂ ↦ ?_, fun y₁ y₂ hp hle hy₂ ↦ ?_⟩
    · have hz : ∀ y : ℤ, y ≤ 0 → diffTable n (((0 : ℕ) : ℤ) - y) y = 0 := by
        intro y hy
        unfold diffTable
        rw [intermedConfig_of_neg_right n _ (by omega : y - 1 < 0)]
        by_cases hy0 : y = 0
        · subst hy0
          rw [intermedConfig_of_neg_left n (by omega : ((0 : ℕ) : ℤ) - 0 - 1 < 0)]
          simp
        · rw [intermedConfig_of_neg_right n _ (by omega : y < 0)]
          simp
      rw [hz y₁ (by omega), hz y₂ hy₂]
    · have heq : y₁ = y₂ := by omega
      rw [heq]
  | succ i ih =>
    by_cases hi0 : i = 0
    · subst hi0
      refine ⟨0, le_rfl, by omega, fun y₁ y₂ hle hy₂ ↦ ?_, fun y₁ y₂ hp hle hy₂ ↦ ?_⟩
      · have hneg : ∀ y : ℤ, y < 0 → diffTable n (((1 : ℕ) : ℤ) - y) y = 0 := by
          intro y hy
          unfold diffTable
          rw [intermedConfig_of_neg_right n _ hy,
            intermedConfig_of_neg_right n _ (by omega : y - 1 < 0)]
          simp
        have hzero : diffTable n (((1 : ℕ) : ℤ) - 0) 0 = (2 ^ n : ℤ) := by
          simpa using (example_8_diff_table_origin_neighbors n).1
        by_cases hy₂0 : y₂ = 0
        · subst hy₂0
          by_cases hy₁0 : y₁ = 0
          · subst hy₁0
            exact le_rfl
          · rw [hneg y₁ (by omega), hzero]
            positivity
        · rw [hneg y₁ (by omega), hneg y₂ (by omega)]
      · have heq : y₁ = y₂ := by omega
        rw [heq]
    · have hi1 : 1 ≤ i := by omega
      rcases ih with ⟨p, hp0, hp_mid, hinc_i, hdec_i⟩
      let d : ℤ → ℤ := fun y ↦ diffTable n ((i : ℤ) - y) y
      let e : ℤ → ℤ := fun y ↦ diffTable n (((i + 1 : ℕ) : ℤ) - y) y
      have halign : ∀ y : ℤ,
          diffTable n ((i : ℤ) - y + 1) (y - 2 + 1) = d (y - 1) ∧
          diffTable n ((i : ℤ) - y + 1 - 1) (y - 2 + 2) = d y ∧
          diffTable n ((i : ℤ) - y + 1 - 2) (y - 2 + 3) = d (y + 1) ∧
          diffTable n ((i : ℤ) - y + 1) (y - 2 + 2) = e y ∧
          diffTable n ((i : ℤ) - y + 1 - 1) (y - 2 + 3) = e (y + 1) := by
        intro y
        dsimp [d, e]
        refine ⟨diffTable_congr n (by omega) (by omega),
          diffTable_congr n (by omega) (by omega),
          diffTable_congr n (by omega) (by omega),
          diffTable_congr n (by omega) (by omega),
          diffTable_congr n (by omega) (by omega)⟩
      have hstep_inc_up_to_p : ∀ y : ℤ, y + 1 ≤ p → e y ≤ e (y + 1) := by
        intro y hyp
        have hlem := (lemma_9_3_second_deriv_monotonicity n
          (x₀ := (i : ℤ) - y + 1) (y₀ := y - 2) (by omega)).1
        rcases halign y with ⟨hd1, hd2, hd3, he1, he2⟩
        rw [hd1, hd2, hd3, he1, he2] at hlem
        exact hlem (hinc_i (y - 1) y (by omega) (by omega))
          (hinc_i y (y + 1) (by omega) hyp)
      have hstep_dec_from_p1 :
          ∀ y : ℤ, p + 1 ≤ y → 2 * (y + 1) ≤ ((i + 1 : ℕ) : ℤ) → e (y + 1) ≤ e y := by
        intro y hyp hy_mid
        by_cases hy_strict : 2 * (y + 1) ≤ (i : ℤ)
        · have hlem := (lemma_9_3_second_deriv_monotonicity n
            (x₀ := (i : ℤ) - y + 1) (y₀ := y - 2) (by omega)).2
          rcases halign y with ⟨hd1, hd2, hd3, he1, he2⟩
          rw [hd1, hd2, hd3, he1, he2] at hlem
          exact hlem (hdec_i (y - 1) y (by omega) (by omega) (by omega))
            (hdec_i y (y + 1) (by omega) (by omega) hy_strict)
        · have hi_eq : (i : ℤ) = 2 * y + 1 := by omega
          have he_end : e (y + 1) = 0 := by
            dsimp [e]
            rw [diffTable_congr n (x₂ := y + 1) (y₂ := y + 1) (by omega) rfl]
            exact diffTable_diag_zero n (y + 1)
          have he_nonneg : 0 ≤ e y := by
            dsimp [e]
            rw [diffTable_congr n (x₂ := y + 2) (y₂ := y) (by omega) rfl]
            unfold diffTable
            have hx1 : y + 2 - 1 = y + 1 := by omega
            rw [hx1]
            by_cases hp_pos : 0 < intermedConfig n (y + 2) (y - 1)
            · have h61 := (theorem_6_1_increase_until_middle n (y + 1) y).1 (by omega)
              have hx2 : (y + 1) + 1 = y + 2 := by omega
              rw [hx2] at h61
              have h61' := h61 hp_pos
              omega
            · omega
          rw [he_end]
          exact he_nonneg
      by_cases hp1_mid : 2 * (p + 1) ≤ ((i + 1 : ℕ) : ℤ)
      · by_cases hcmp : e p ≤ e (p + 1)
        · refine ⟨p + 1, by omega, hp1_mid, ?_, ?_⟩
          · refine int_mono_of_step (f := e) (B := p + 1) fun y hy ↦ ?_
            by_cases hyp : y + 1 ≤ p
            · exact hstep_inc_up_to_p y hyp
            · have hyeq : y = p := by omega
              subst hyeq
              exact hcmp
          · exact int_anti_of_step (f := e) (A := p + 1) (i := i + 1) hstep_dec_from_p1
        · refine ⟨p, hp0, by omega, ?_, ?_⟩
          · exact int_mono_of_step (f := e) (B := p) hstep_inc_up_to_p
          · refine int_anti_of_step (f := e) (A := p) (i := i + 1) fun y hyp hy_mid ↦ ?_
            by_cases hyp1 : p + 1 ≤ y
            · exact hstep_dec_from_p1 y hyp1 hy_mid
            · have hyeq : y = p := by omega
              subst hyeq
              omega
      · refine ⟨p, hp0, by omega, ?_, ?_⟩
        · exact int_mono_of_step (f := e) (B := p) hstep_inc_up_to_p
        · intro y₁ y₂ hyp₁ hle hy₂_mid
          have heq : y₁ = y₂ := by omega
          rw [heq]

end ExamplesAndUnimodality

end Papers.arxiv_2601_09125
