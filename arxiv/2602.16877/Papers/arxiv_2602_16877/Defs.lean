module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emmett Lennen, "Dimension bounds for
   relative character varieties on the projective line with three punctures $G=GL(r), O(r),
   Sp(r)$", arXiv:2602.16877, https://arxiv.org/abs/2602.16877. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.Enumerative.Partition.Basic
public import Mathlib.Data.Int.Basic
public import Mathlib.GroupTheory.Perm.Basic
public import TauCeti.Combinatorics.Enumerative.Partition.Basic
public import TauCeti.Combinatorics.Enumerative.Partition.Dominance
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# General Linear Configurations, Alternating Sums, and Near-Quotients

This module defines the $GL(r)$-configuration data associated to MC-minimal relative character
varieties on the projective line minus three points, together with alternating sums of
decreasingly sorted multisets and centered near-quotient parameters $r = n q + c$ with
$-q/2 < c \le q/2$.

## Main declarations

* `Papers.arxiv_2602_16877.sumSqParts` and `Papers.arxiv_2602_16877.columnBoxDim`:
  sum of squares of parts and column box dimension $r q - \sum_j (\lambda^j)^2$.
* `Papers.arxiv_2602_16877.GLConfig`: $GL(r)$-configuration data with three column widths
  summing to $r$ and three partitions of $r$ bounded by the column widths.
* `Papers.arxiv_2602_16877.listAltSum`, `Papers.arxiv_2602_16877.multisetAltSum`,
  `Papers.arxiv_2602_16877.multisetMaxPart`, and `Papers.arxiv_2602_16877.multisetSecondPart`:
  order-statistic and alternating-sum API for partition parts.
* `Papers.arxiv_2602_16877.nearQuot` and `Papers.arxiv_2602_16877.nearRem`: unique
  decomposition $r = n q + c$ with $-q < 2 c \le q$.

## Source correspondence

* `sec/2_minchar.tex` (`def_glrconfigurationdata`, `eq_dim_charvar`)
* `sec/3_glbound.tex` (column box dimension and near-quotient parameters $r = n_i q_i + c_i$)
* Formalized against `arXiv:2602.16877` (2026-02-18).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2602_16877

/-! ### Sum of squares and column box dimension -/

/-- Sum of squares of the parts of a partition, valued in `ℕ`. -/
def sumSqParts {r : ℕ} (p : Nat.Partition r) : ℕ :=
  (p.parts.map (· ^ 2)).sum

/-- Definitional expansion of `sumSqParts`. -/
theorem sumSqParts_def {r : ℕ} (p : Nat.Partition r) :
    sumSqParts p = (p.parts.map (· ^ 2)).sum := (rfl)

/-- Sum of squares of the parts computed from the decreasingly sorted list of parts. -/
theorem sumSqParts_eq_sum_sort {r : ℕ} (p : Nat.Partition r) :
    sumSqParts p = ((p.parts.sort (· ≥ ·)).map (· ^ 2)).sum := by
  rw [sumSqParts_def, ← Multiset.sum_coe, ← Multiset.map_coe, Multiset.sort_eq]

/-- Helper: multiplying each element of a multiset on the right by `q` multiplies the sum by `q`. -/
private theorem multiset_sum_map_mul_right (s : Multiset ℕ) (q : ℕ) :
    (s.map (· * q)).sum = s.sum * q := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons, ih, Nat.add_mul]

/-- When all parts of `p` are at most `q`, the sum of squares of its parts is at most `r * q`. -/
theorem sumSqParts_le_mul {r q : ℕ} (p : Nat.Partition r) (hp : ∀ x ∈ p.parts, x ≤ q) :
    sumSqParts p ≤ r * q := by
  have h1 : (p.parts.map (· ^ 2)).sum ≤ (p.parts.map (· * q)).sum :=
    Multiset.sum_map_le_sum_map _ _ fun x hx => by
      simpa only [sq] using Nat.mul_le_mul_left x (hp x hx)
  rw [sumSqParts_def]
  exact h1.trans_eq (by rw [multiset_sum_map_mul_right, p.parts_sum])

/-- The column box dimension $r q - \sum_j (\lambda^j)^2$ of a partition `p` of `r` in a column
of width `q`, valued in `ℕ`. When every part is at most `q`, no truncation occurs; see
`columnBoxDim_eq_sum_mul_sub` and `cast_columnBoxDim`. -/
def columnBoxDim (r q : ℕ) (p : Nat.Partition r) : ℕ :=
  r * q - sumSqParts p

/-- Definitional expansion of `columnBoxDim`. -/
theorem columnBoxDim_def (r q : ℕ) (p : Nat.Partition r) :
    columnBoxDim r q p = r * q - sumSqParts p := (rfl)

/-- When all parts of `p` are at most `q`, `columnBoxDim r q p` equals $\sum_x x (q - x)$. -/
theorem columnBoxDim_eq_sum_mul_sub {r q : ℕ} (p : Nat.Partition r)
    (hp : ∀ x ∈ p.parts, x ≤ q) :
    columnBoxDim r q p = (p.parts.map fun x => x * (q - x)).sum := by
  have hadd : (p.parts.map fun x => x * (q - x)).sum + sumSqParts p = r * q := by
    rw [sumSqParts_def, ← Multiset.sum_map_add]
    have hcongr : p.parts.map (fun x => x * (q - x) + x ^ 2) = p.parts.map (· * q) := by
      refine Multiset.map_congr rfl fun x hx => ?_
      have hxq := hp x hx
      rw [sq, ← Nat.mul_add, Nat.sub_add_cancel hxq]
    rw [hcongr, multiset_sum_map_mul_right, p.parts_sum]
  rw [columnBoxDim_def]
  omega

/-- Cast of `columnBoxDim` to `ℤ` when all parts are at most `q`. -/
theorem cast_columnBoxDim {r q : ℕ} (p : Nat.Partition r) (hp : ∀ x ∈ p.parts, x ≤ q) :
    (columnBoxDim r q p : ℤ) = (r : ℤ) * (q : ℤ) - (sumSqParts p : ℤ) := by
  rw [columnBoxDim_def, Nat.cast_sub (sumSqParts_le_mul p hp), Nat.cast_mul]

/-- The sum of squares of parts of a partition has the same parity as `r`. -/
theorem sumSqParts_mod_two {r : ℕ} (p : Nat.Partition r) : sumSqParts p % 2 = r % 2 := by
  have h : ∀ s : Multiset ℕ, (s.map (· ^ 2)).sum % 2 = s.sum % 2 := by
    intro s
    induction s using Multiset.induction_on with
    | empty => simp
    | cons a s ih =>
      simp only [Multiset.map_cons, Multiset.sum_cons]
      have ha : a ^ 2 % 2 = a % 2 := by
        rw [sq, Nat.mul_mod]
        rcases Nat.mod_two_eq_zero_or_one a with h | h <;> simp [h]
      omega
  rw [sumSqParts_def, h, p.parts_sum]

/-- Column box dimension plus `sumSqParts` equals `r * q` when parts are bounded by `q`. -/
theorem columnBoxDim_add_sumSqParts {r q : ℕ} (p : Nat.Partition r)
    (hp : ∀ x ∈ p.parts, x ≤ q) :
    columnBoxDim r q p + sumSqParts p = r * q := by
  rw [columnBoxDim_def, Nat.sub_add_cancel (sumSqParts_le_mul p hp)]

/-! ### `GL(r)` configuration data -/

/-- $GL(r)$-configuration data for rank $r$ local systems on
$\mathbb{P}^1 \setminus \{t_1, t_2, t_3\}$: three positive column widths summing to $r$
together with three partitions of $r$ whose parts are bounded by the respective widths. -/
@[ext]
structure GLConfig (r : ℕ) where
  /-- The three column widths $q_1, q_2, q_3$. -/
  q : Fin 3 → ℕ
  /-- Each column width is positive. -/
  q_pos : ∀ i, 0 < q i
  /-- The three column widths sum to $r$. -/
  q_sum : q 0 + q 1 + q 2 = r
  /-- The three column partitions of $r$. -/
  col : Fin 3 → Nat.Partition r
  /-- Every part in column $i$ is at most $q_i$. -/
  part_le : ∀ i, ∀ x ∈ (col i).parts, x ≤ q i

namespace GLConfig

/-- The $i$-th column dimension $\Delta_i = r q_i - \sum_j (\lambda_i^j)^2$. -/
def colDim {r : ℕ} (c : GLConfig r) (i : Fin 3) : ℕ :=
  columnBoxDim r (c.q i) (c.col i)

/-- Definitional expansion of `GLConfig.colDim`. -/
theorem colDim_def {r : ℕ} (c : GLConfig r) (i : Fin 3) :
    c.colDim i = columnBoxDim r (c.q i) (c.col i) := (rfl)

/-- The total box dimension $\Delta = \Delta_1 + \Delta_2 + \Delta_3$. -/
def boxDim {r : ℕ} (c : GLConfig r) : ℕ :=
  c.colDim 0 + c.colDim 1 + c.colDim 2

/-- Definitional expansion of `GLConfig.boxDim`. -/
theorem boxDim_def {r : ℕ} (c : GLConfig r) :
    c.boxDim = c.colDim 0 + c.colDim 1 + c.colDim 2 := (rfl)

/-- The total box dimension equals $r^2 - \sum_{i=1}^3 \sum_j (\lambda_i^j)^2$. -/
theorem boxDim_eq_sq_sub {r : ℕ} (c : GLConfig r) :
    c.boxDim = r ^ 2 - (sumSqParts (c.col 0) + sumSqParts (c.col 1) + sumSqParts (c.col 2)) := by
  have h0 := columnBoxDim_add_sumSqParts (c.col 0) (c.part_le 0)
  have h1 := columnBoxDim_add_sumSqParts (c.col 1) (c.part_le 1)
  have h2 := columnBoxDim_add_sumSqParts (c.col 2) (c.part_le 2)
  have hq : r * c.q 0 + r * c.q 1 + r * c.q 2 = r ^ 2 := by
    have := c.q_sum
    nlinarith
  rw [boxDim_def, colDim_def, colDim_def, colDim_def]
  omega

/-- The total box dimension of any $GL(r)$-configuration is always even. -/
theorem even_boxDim {r : ℕ} (c : GLConfig r) : Even c.boxDim := by
  have h0 := sumSqParts_mod_two (c.col 0)
  have h1 := sumSqParts_mod_two (c.col 1)
  have h2 := sumSqParts_mod_two (c.col 2)
  have hs0 := columnBoxDim_add_sumSqParts (c.col 0) (c.part_le 0)
  have hs1 := columnBoxDim_add_sumSqParts (c.col 1) (c.part_le 1)
  have hs2 := columnBoxDim_add_sumSqParts (c.col 2) (c.part_le 2)
  have hq : r * c.q 0 + r * c.q 1 + r * c.q 2 = r ^ 2 := by
    have := c.q_sum
    nlinarith
  have hr2 : r ^ 2 % 2 = r % 2 := by
    rw [sq, Nat.mul_mod]
    rcases Nat.mod_two_eq_zero_or_one r with h | h <;> simp [h]
  rw [Nat.even_iff, boxDim_def, colDim_def, colDim_def, colDim_def]
  omega

/-- A $GL(r)$-configuration is ordered when $q_1 \ge q_2 \ge q_3$. -/
def IsOrdered {r : ℕ} (c : GLConfig r) : Prop :=
  c.q 1 ≤ c.q 0 ∧ c.q 2 ≤ c.q 1

/-- Unfolding lemma for `GLConfig.IsOrdered`. -/
@[simp]
theorem isOrdered_iff {r : ℕ} (c : GLConfig r) :
    c.IsOrdered ↔ c.q 1 ≤ c.q 0 ∧ c.q 2 ≤ c.q 1 := Iff.rfl

/-- Permuting the three columns of a $GL(r)$-configuration by `σ : Equiv.Perm (Fin 3)`. -/
def permute {r : ℕ} (c : GLConfig r) (σ : Equiv.Perm (Fin 3)) : GLConfig r where
  q i := c.q (σ i)
  q_pos i := c.q_pos (σ i)
  q_sum := by
    have hsum : ∑ i : Fin 3, c.q (σ i) = ∑ i : Fin 3, c.q i := Equiv.sum_comp σ c.q
    rw [Fin.sum_univ_three, Fin.sum_univ_three] at hsum
    exact hsum.trans c.q_sum
  col i := c.col (σ i)
  part_le i := c.part_le (σ i)

@[simp]
theorem permute_q {r : ℕ} (c : GLConfig r) (σ : Equiv.Perm (Fin 3)) (i : Fin 3) :
    (c.permute σ).q i = c.q (σ i) := (rfl)

@[simp]
theorem permute_col {r : ℕ} (c : GLConfig r) (σ : Equiv.Perm (Fin 3)) (i : Fin 3) :
    (c.permute σ).col i = c.col (σ i) := (rfl)

@[simp]
theorem permute_colDim {r : ℕ} (c : GLConfig r) (σ : Equiv.Perm (Fin 3)) (i : Fin 3) :
    (c.permute σ).colDim i = c.colDim (σ i) := (rfl)

@[simp]
theorem permute_boxDim {r : ℕ} (c : GLConfig r) (σ : Equiv.Perm (Fin 3)) :
    (c.permute σ).boxDim = c.boxDim := by
  have hsum : ∑ i : Fin 3, c.colDim (σ i) = ∑ i : Fin 3, c.colDim i :=
    Equiv.sum_comp σ c.colDim
  rw [Fin.sum_univ_three, Fin.sum_univ_three] at hsum
  simpa only [boxDim_def, permute_colDim] using hsum

/-- Helper: every function `Fin 3 → ℕ` can be permuted into non-increasing order. -/
theorem exists_perm_antitone_fin3 (f : Fin 3 → ℕ) :
    ∃ σ : Equiv.Perm (Fin 3), f (σ 1) ≤ f (σ 0) ∧ f (σ 2) ≤ f (σ 1) := by
  by_cases h1 : f 1 ≤ f 0
  · by_cases h2 : f 2 ≤ f 1
    · exact ⟨1, h1, h2⟩
    · by_cases h3 : f 2 ≤ f 0
      · exact ⟨Equiv.swap 1 2, by simp [Equiv.swap_apply_def]; omega⟩
      · exact ⟨Equiv.swap 0 2 * Equiv.swap 1 2, by simp [Equiv.swap_apply_def]; omega⟩
  · by_cases h2 : f 2 ≤ f 0
    · exact ⟨Equiv.swap 0 1, by simp [Equiv.swap_apply_def]; omega⟩
    · by_cases h3 : f 2 ≤ f 1
      · exact ⟨Equiv.swap 0 1 * Equiv.swap 1 2, by simp [Equiv.swap_apply_def]; omega⟩
      · exact ⟨Equiv.swap 0 2, by simp [Equiv.swap_apply_def]; omega⟩

/-- Every $GL(r)$-configuration admits a permutation of its three columns making it ordered. -/
theorem exists_perm_isOrdered {r : ℕ} (c : GLConfig r) :
    ∃ σ : Equiv.Perm (Fin 3), (c.permute σ).IsOrdered := by
  obtain ⟨σ, h1, h2⟩ := exists_perm_antitone_fin3 c.q
  exact ⟨σ, h1, h2⟩

end GLConfig

/-! ### Alternating sums of lists and multisets -/

/-- Alternating sum $\sum_{j=0}^{s} (-1)^j a_j$ of a list of natural numbers, valued in `ℤ`. -/
def listAltSum : List ℕ → ℤ
  | [] => 0
  | a :: l => (a : ℤ) - listAltSum l

@[simp]
theorem listAltSum_nil : listAltSum [] = 0 := (rfl)

@[simp]
theorem listAltSum_cons (a : ℕ) (l : List ℕ) :
    listAltSum (a :: l) = (a : ℤ) - listAltSum l := (rfl)

/-- Two-step expansion of `listAltSum`. -/
theorem listAltSum_cons_cons (a b : ℕ) (l : List ℕ) :
    listAltSum (a :: b :: l) = (a : ℤ) - (b : ℤ) + listAltSum l := by
  simp only [listAltSum_cons]
  ring

/-- Appending two lists changes the alternating sum with a sign depending on the first length. -/
theorem listAltSum_append (l₁ l₂ : List ℕ) :
    listAltSum (l₁ ++ l₂) = listAltSum l₁ + (-1 : ℤ) ^ l₁.length * listAltSum l₂ := by
  induction l₁ with
  | nil => simp
  | cons a l₁ ih =>
    simp only [List.cons_append, listAltSum_cons, List.length_cons, pow_succ, ih]
    ring

/-- The alternating sum of a list equals $\sum_{j < \mathrm{length}} (-1)^j l_j$. -/
theorem listAltSum_eq_sum_fin (l : List ℕ) :
    listAltSum l = ∑ j : Fin l.length, (-1 : ℤ) ^ (j : ℕ) * (l[j] : ℤ) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [listAltSum_cons, ih]
    symm
    change ∑ j : Fin (l.length + 1), (-1 : ℤ) ^ (j : ℕ) * ((a :: l)[(j : ℕ)] : ℤ) =
      (a : ℤ) - ∑ j : Fin l.length, (-1 : ℤ) ^ (j : ℕ) * (l[(j : ℕ)] : ℤ)
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, pow_zero, one_mul, List.getElem_cons_zero, Fin.val_succ, pow_succ,
      List.getElem_cons_succ, mul_neg, mul_one, neg_mul, Finset.sum_neg_distrib]
    ring

/-- Appending a trailing zero does not change `listAltSum`. -/
@[simp]
theorem listAltSum_append_zero (l : List ℕ) : listAltSum (l ++ [0]) = listAltSum l := by
  rw [listAltSum_append]
  simp

/-- For a non-increasing list, `0 ≤ listAltSum l` and `listAltSum l ≤ l.headD 0`. -/
theorem listAltSum_nonneg_and_le_headD {l : List ℕ} (hl : l.Pairwise (· ≥ ·)) :
    0 ≤ listAltSum l ∧ listAltSum l ≤ (l.headD 0 : ℤ) := by
  match l with
  | [] => simp
  | [a] => simp
  | a :: b :: t =>
    have hab : b ≤ a := List.rel_of_pairwise_cons hl (by simp)
    have hbt : (b :: t).Pairwise (· ≥ ·) := (List.pairwise_cons.mp hl).2
    have hrest := listAltSum_nonneg_and_le_headD hbt
    simp only [List.headD_cons] at hrest ⊢
    rw [listAltSum_cons]
    omega

/-- Parity of `listAltSum l` matches the parity of `l.sum`. -/
theorem listAltSum_emod_two (l : List ℕ) : listAltSum l % 2 = (l.sum : ℤ) % 2 := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [listAltSum_cons, List.sum_cons, Nat.cast_add]
    omega

/-- Alternating sum of a multiset of natural numbers sorted in decreasing order. -/
def multisetAltSum (s : Multiset ℕ) : ℤ :=
  listAltSum (s.sort (· ≥ ·))

/-- Definitional expansion of `multisetAltSum`. -/
theorem multisetAltSum_def (s : Multiset ℕ) :
    multisetAltSum s = listAltSum (s.sort (· ≥ ·)) := (rfl)

@[simp]
theorem multisetAltSum_zero : multisetAltSum 0 = 0 := by
  simp [multisetAltSum_def]

@[simp]
theorem multisetAltSum_singleton (a : ℕ) : multisetAltSum {a} = (a : ℤ) := by
  simp [multisetAltSum_def]

/-- Largest element of a multiset of natural numbers, or `0` if empty. -/
def multisetMaxPart (s : Multiset ℕ) : ℕ :=
  (s.sort (· ≥ ·)).headD 0

/-- Definitional expansion of `multisetMaxPart`. -/
theorem multisetMaxPart_def (s : Multiset ℕ) :
    multisetMaxPart s = (s.sort (· ≥ ·)).headD 0 := (rfl)

@[simp]
theorem multisetMaxPart_zero : multisetMaxPart 0 = 0 := by
  simp [multisetMaxPart_def]

/-- Every element of a multiset is at most its `multisetMaxPart`. -/
theorem le_multisetMaxPart {s : Multiset ℕ} {x : ℕ} (hx : x ∈ s) :
    x ≤ multisetMaxPart s := by
  have hx' : x ∈ s.sort (· ≥ ·) := (Multiset.mem_sort _).mpr hx
  have hpw : (s.sort (· ≥ ·)).Pairwise (· ≥ ·) := Multiset.pairwise_sort s (· ≥ ·)
  rw [multisetMaxPart_def]
  cases h : s.sort (· ≥ ·) with
  | nil => simp [h] at hx'
  | cons a t =>
    rw [h] at hx' hpw
    simp only [List.headD_cons]
    rcases List.mem_cons.mp hx' with rfl | ht
    · exact le_rfl
    · exact List.rel_of_pairwise_cons hpw ht

/-- If `s` is nonempty, `multisetMaxPart s ∈ s`. -/
theorem multisetMaxPart_mem {s : Multiset ℕ} (hs : s ≠ 0) : multisetMaxPart s ∈ s := by
  rw [multisetMaxPart_def]
  cases h : s.sort (· ≥ ·) with
  | nil =>
    have heq : (s.sort (· ≥ ·) : Multiset ℕ) = s := Multiset.sort_eq s (· ≥ ·)
    rw [h] at heq
    exact (hs heq.symm).elim
  | cons a t =>
    simp only [List.headD_cons]
    exact (Multiset.mem_sort (· ≥ ·)).mp (by rw [h]; simp)

/-- `multisetMaxPart s ≤ q` iff every element of `s` is at most `q`. -/
theorem multisetMaxPart_le_iff {s : Multiset ℕ} {q : ℕ} :
    multisetMaxPart s ≤ q ↔ ∀ x ∈ s, x ≤ q := by
  constructor
  · intro h x hx
    exact (le_multisetMaxPart hx).trans h
  · intro h
    by_cases hs : s = 0
    · simp [hs]
    · exact h _ (multisetMaxPart_mem hs)

/-- Second-largest element of a multiset of natural numbers, or `0` if fewer than two elements. -/
def multisetSecondPart (s : Multiset ℕ) : ℕ :=
  (s.sort (· ≥ ·)).getD 1 0

/-- Definitional expansion of `multisetSecondPart`. -/
theorem multisetSecondPart_def (s : Multiset ℕ) :
    multisetSecondPart s = (s.sort (· ≥ ·)).getD 1 0 := (rfl)

/-- `multisetSecondPart s ≤ multisetMaxPart s`. -/
theorem multisetSecondPart_le_maxPart (s : Multiset ℕ) :
    multisetSecondPart s ≤ multisetMaxPart s := by
  have hpw := Multiset.pairwise_sort s (· ≥ ·)
  rw [multisetSecondPart_def, multisetMaxPart_def]
  cases h : s.sort (· ≥ ·) with
  | nil => simp
  | cons a t =>
    cases t with
    | nil => simp
    | cons b u =>
      rw [h] at hpw
      simpa using List.rel_of_pairwise_cons hpw (by simp)

/-- `0 ≤ multisetAltSum s ≤ multisetMaxPart s`. -/
theorem multisetAltSum_bounds (s : Multiset ℕ) :
    0 ≤ multisetAltSum s ∧ multisetAltSum s ≤ (multisetMaxPart s : ℤ) :=
  listAltSum_nonneg_and_le_headD (Multiset.pairwise_sort s (· ≥ ·))

/-- Parity of `multisetAltSum s` matches the parity of `s.sum`. -/
theorem multisetAltSum_emod_two (s : Multiset ℕ) :
    multisetAltSum s % 2 = (s.sum : ℤ) % 2 := by
  rw [multisetAltSum_def, listAltSum_emod_two, ← Multiset.sum_coe, Multiset.sort_eq]

/-! ### Near-quotient decomposition $r = n q + c$ with $-q/2 < c \le q/2$ -/

/-- The nearest integer quotient $n$ in $r = n q + c$ with $-q/2 < c \le q/2$. -/
def nearQuot (r q : ℕ) : ℕ :=
  if 2 * (r % q) ≤ q then r / q else r / q + 1

/-- The centered remainder $c \in (-q/2, q/2]$ in $r = n q + c$. -/
def nearRem (r q : ℕ) : ℤ :=
  if 2 * (r % q) ≤ q then (r % q : ℤ) else (r % q : ℤ) - (q : ℤ)

/-- Definitional expansion of `nearQuot`. -/
theorem nearQuot_def (r q : ℕ) :
    nearQuot r q = if 2 * (r % q) ≤ q then r / q else r / q + 1 := (rfl)

/-- Definitional expansion of `nearRem`. -/
theorem nearRem_def (r q : ℕ) :
    nearRem r q = if 2 * (r % q) ≤ q then ((r % q : ℕ) : ℤ) else ((r % q : ℕ) : ℤ) - (q : ℤ) :=
  (rfl)

/-- Fundamental identity $r = n q + c$ for `nearQuot` and `nearRem`. -/
theorem nearQuot_mul_add_nearRem (r q : ℕ) :
    (nearQuot r q : ℤ) * (q : ℤ) + nearRem r q = (r : ℤ) := by
  rw [nearQuot_def, nearRem_def]
  have hdiv : ((r / q : ℕ) : ℤ) * (q : ℤ) + ((r % q : ℕ) : ℤ) = (r : ℤ) := by
    have h : (r / q) * q + r % q = r := by
      rw [mul_comm]
      exact Nat.div_add_mod r q
    exact_mod_cast h
  split_ifs
  · exact hdiv
  · rw [Nat.cast_add, Nat.cast_one]
    linarith

/-- Centered bounds $-q < 2 c \le q$ for `nearRem r q` when $q > 0$. -/
theorem nearRem_bounds {r q : ℕ} (hq : 0 < q) :
    -(q : ℤ) < 2 * nearRem r q ∧ 2 * nearRem r q ≤ (q : ℤ) := by
  rw [nearRem_def]
  have hlt : r % q < q := Nat.mod_lt r hq
  split_ifs with h <;> omega

/-- Absolute-value bound $2 |c| \le q$ for `nearRem r q` when $q > 0$. -/
theorem two_mul_abs_nearRem_le {r q : ℕ} (hq : 0 < q) :
    2 * |nearRem r q| ≤ (q : ℤ) := by
  have hb := nearRem_bounds (r := r) hq
  rcases le_or_gt 0 (nearRem r q) with h | h
  · rw [abs_of_nonneg h]; omega
  · rw [abs_of_neg h]; omega

/-- Uniqueness of the centered decomposition $r = n q + c$ with $-q < 2 c \le q$. -/
theorem eq_nearQuot_nearRem {r q n : ℕ} {c : ℤ} (hq : 0 < q)
    (heq : (n : ℤ) * (q : ℤ) + c = (r : ℤ)) (hlo : -(q : ℤ) < 2 * c) (hhi : 2 * c ≤ (q : ℤ)) :
    n = nearQuot r q ∧ c = nearRem r q := by
  have h1 := nearQuot_mul_add_nearRem r q
  have h2 := nearRem_bounds (r := r) hq
  have hdiff : ((n : ℤ) - (nearQuot r q : ℤ)) * (q : ℤ) = nearRem r q - c := by linarith
  have hq0 : (0 : ℤ) < q := by omega
  have hlt_q : nearRem r q - c < q ∧ -(q : ℤ) < nearRem r q - c := by omega
  have hn : (n : ℤ) = (nearQuot r q : ℤ) := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : ((n : ℤ) - (nearQuot r q : ℤ)) * (q : ℤ) ≤ -(q : ℤ) := by nlinarith
      linarith
    · have : (q : ℤ) ≤ ((n : ℤ) - (nearQuot r q : ℤ)) * (q : ℤ) := by nlinarith
      linarith
  have hc : c = nearRem r q := by
    rw [hn, sub_self, zero_mul] at hdiff
    linarith
  exact ⟨by exact_mod_cast hn, hc⟩

/-- Relation between `nearRem` and the usual remainder `r % q`:
`|c| * (q - |c|) = (r % q) * (q - r % q)` for positive `q`. -/
theorem abs_nearRem_mul_sub {r q : ℕ} (hq : 0 < q) :
    |nearRem r q| * ((q : ℤ) - |nearRem r q|) =
      ((r % q : ℕ) : ℤ) * ((q : ℤ) - ((r % q : ℕ) : ℤ)) := by
  rw [nearRem_def]
  split_ifs with h
  · rw [abs_of_nonneg (Int.natCast_nonneg _)]
  · have hlt : r % q < q := Nat.mod_lt r hq
    have hneg : ((r % q : ℕ) : ℤ) - (q : ℤ) < 0 := by omega
    rw [abs_of_neg hneg]
    ring

end Papers.arxiv_2602_16877
