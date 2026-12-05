module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michal Mogielnicki, Ken Ono, Niels Voss,
   Jujian Zhang, "A bijective proof of a partition theorem of Berkovich and Uncu",
   arXiv:2608.05142, https://arxiv.org/abs/2608.05142. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2608_05142/README.md.
-/

public import Mathlib.Combinatorics.Enumerative.Partition.Basic
public import TauCeti.Combinatorics.Enumerative.Partition.Basic

/-!
# Partition Statistics and Intermediate Classes for the Berkovich–Uncu Bijection

This module defines the partition statistics $e_1(\lambda)$, $e_3(\lambda)$, $r_1(\lambda)$,
and $r_3(\lambda)$, the intermediate partition classes $\mathcal{A}_1(n)$ and $\mathcal{A}_2(n)$
(the $N = 2$ families of Chen–Gao–Ji–Li), the statistic fibers $\mathcal{D}_{i,j}(n)$ and
$\mathcal{D}'_{i,j}(n)$, and verifies the membership and non-membership examples from Section 2.1.

## Main declarations

- `Papers.arxiv_2608_05142.sortedParts`, `Papers.arxiv_2608_05142.ofPosList`: weakly
  decreasing list representation of `Nat.Partition n`.
- `Papers.arxiv_2608_05142.e1`, `Papers.arxiv_2608_05142.e3`,
  `Papers.arxiv_2608_05142.resCount`, `Papers.arxiv_2608_05142.r1`,
  `Papers.arxiv_2608_05142.r3`: odd-position and residue-modulo-4 partition statistics.
- `Papers.arxiv_2608_05142.a1Gap`, `Papers.arxiv_2608_05142.IsA1List`,
  `Papers.arxiv_2608_05142.IsA1`, `Papers.arxiv_2608_05142.A1`,
  `Papers.arxiv_2608_05142.IsA2List`, `Papers.arxiv_2608_05142.IsA2`,
  `Papers.arxiv_2608_05142.A2`: intermediate partition classes and decidable finsets.
- `Papers.arxiv_2608_05142.strictFiberE`, `Papers.arxiv_2608_05142.strictFiberR`:
  the statistic fibers $\mathcal{D}_{i,j}(n)$ and $\mathcal{D}'_{i,j}(n)$ on strict partitions.
- `Papers.arxiv_2608_05142.classes_examples`: verification of the seven example partitions.

## Source correspondence

Source file: `main-5.tex` (`arXiv:2608.05142`):

- Section 1: `sortedParts`, `e1`, `e3`, `resCount`, `r1`, `r3`.
- Section 2.1: `IsA1`, `A1`, `IsA2`, `A2`, `classes_examples`.
- Section 2.6: `strictFiberE`, `strictFiberR`.

## Formalization Notes

None.
-/

public section

open scoped Finset

namespace Papers.arxiv_2608_05142

/-! ### Weakly Decreasing List Representation -/

/-- Weakly decreasing list of parts of `p : Nat.Partition n`. -/
def sortedParts {n : ℕ} (p : n.Partition) : List ℕ :=
  p.parts.sort (· ≥ ·)

/-- Unfolding equation for `sortedParts`. -/
theorem sortedParts_def {n : ℕ} (p : n.Partition) :
    sortedParts p = p.parts.sort (· ≥ ·) := by rfl

/-- The list `sortedParts p` is sorted in weakly decreasing order. -/
theorem sortedParts_sortedGE {n : ℕ} (p : n.Partition) : (sortedParts p).SortedGE :=
  (Multiset.pairwise_sort p.parts (· ≥ ·)).sortedGE

/-- Every entry of `sortedParts p` is positive. -/
theorem pos_of_mem_sortedParts {n : ℕ} {p : n.Partition} {x : ℕ}
    (hx : x ∈ sortedParts p) : 0 < x :=
  p.parts_pos ((Multiset.mem_sort (· ≥ ·)).mp hx)

/-- Membership in `sortedParts p` coincides with membership in `p.parts`. -/
@[simp]
theorem mem_sortedParts {n : ℕ} {p : n.Partition} {x : ℕ} :
    x ∈ sortedParts p ↔ x ∈ p.parts := by
  rw [sortedParts_def]
  exact Multiset.mem_sort (· ≥ ·)

/-- Coercing `sortedParts p` to a multiset recovers `p.parts`. -/
@[simp]
theorem coe_sortedParts {n : ℕ} (p : n.Partition) :
    (sortedParts p : Multiset ℕ) = p.parts :=
  Multiset.sort_eq p.parts (· ≥ ·)

/-- Multiplicity in `sortedParts p` coincides with multiplicity in `p.parts`. -/
@[simp]
theorem count_sortedParts {n : ℕ} (p : n.Partition) (x : ℕ) :
    (sortedParts p).count x = p.parts.count x := by
  rw [← Multiset.coe_count, coe_sortedParts]

/-- Length of `sortedParts p` equals `p.parts.card`. -/
@[simp]
theorem length_sortedParts {n : ℕ} (p : n.Partition) :
    (sortedParts p).length = p.parts.card := by
  rw [sortedParts_def, Multiset.length_sort]

/-- Sum of `sortedParts p` equals `n`. -/
@[simp]
theorem sum_sortedParts {n : ℕ} (p : n.Partition) : (sortedParts p).sum = n :=
  Nat.Partition.sum_sort_parts p

/-- `sortedParts` is injective on `Nat.Partition n`. -/
theorem sortedParts_injective {n : ℕ} :
    Function.Injective (sortedParts (n := n)) :=
  Nat.Partition.sort_parts_injective

/-- Two partitions of `n` are equal iff their `sortedParts` lists are equal. -/
theorem sortedParts_eq_iff {n : ℕ} {p q : n.Partition} :
    sortedParts p = sortedParts q ↔ p = q :=
  sortedParts_injective.eq_iff

/-- Construct a partition of `n` from a list of positive integers summing to `n`. -/
def ofPosList (n : ℕ) (l : List ℕ) (hpos : ∀ x ∈ l, 0 < x) (hsum : l.sum = n) :
    n.Partition where
  parts := (l : Multiset ℕ)
  parts_pos hi := hpos _ (Multiset.mem_coe.mp hi)
  parts_sum := by simpa using hsum

/-- Parts of `ofPosList n l hpos hsum`. -/
@[simp]
theorem ofPosList_parts (n : ℕ) (l : List ℕ) (hpos : ∀ x ∈ l, 0 < x) (hsum : l.sum = n) :
    (ofPosList n l hpos hsum).parts = (l : Multiset ℕ) := by rfl

/-- When `l` is weakly decreasing and positive, `sortedParts (ofPosList n l hpos hsum) = l`. -/
@[simp]
theorem sortedParts_ofPosList {n : ℕ} {l : List ℕ} (hl : l.SortedGE)
    (hpos : ∀ x ∈ l, 0 < x) (hsum : l.sum = n) :
    sortedParts (ofPosList n l hpos hsum) = l := by
  rw [sortedParts_def, ofPosList_parts, Multiset.coe_sort]
  exact List.mergeSort_eq_self (· ≥ ·) hl.pairwise

/-- `ofPosList n l hpos hsum` lies in `distincts n` iff `l.Nodup`. -/
theorem mem_distincts_ofPosList {n : ℕ} {l : List ℕ}
    (hpos : ∀ x ∈ l, 0 < x) (hsum : l.sum = n) :
    ofPosList n l hpos hsum ∈ Nat.Partition.distincts n ↔ l.Nodup := by
  simp [Nat.Partition.distincts]

/-- `ofPosList n l hpos hsum` lies in `odds n` iff every element of `l` is odd. -/
theorem mem_odds_ofPosList {n : ℕ} {l : List ℕ}
    (hpos : ∀ x ∈ l, 0 < x) (hsum : l.sum = n) :
    ofPosList n l hpos hsum ∈ Nat.Partition.odds n ↔ ∀ x ∈ l, Odd x := by
  simp [Nat.Partition.odds, Nat.Partition.restricted, Nat.not_even_iff_odd]

/-- Every element of `sortedParts p` at a valid index is positive. -/
theorem getElem_sortedParts_pos {n : ℕ} (p : n.Partition) {i : ℕ}
    (hi : i < (sortedParts p).length) : 0 < (sortedParts p)[i] :=
  pos_of_mem_sortedParts (List.getElem_mem hi)

/-- Elements of `sortedParts p` are weakly decreasing. -/
theorem sortedParts_antitone {n : ℕ} (p : n.Partition) {i j : ℕ}
    (hij : i ≤ j) (hj : j < (sortedParts p).length) :
    (sortedParts p)[j] ≤ (sortedParts p)[i] := by
  rcases eq_or_lt_of_le hij with rfl | hlt
  · exact le_rfl
  · exact List.pairwise_iff_getElem.mp (sortedParts_sortedGE p).pairwise i j
      (hlt.trans hj) hj hlt

/-- A partition `p` is strict iff `sortedParts p` has no duplicates. -/
theorem mem_distincts_iff_nodup_sortedParts {n : ℕ} {p : n.Partition} :
    p ∈ Nat.Partition.distincts n ↔ (sortedParts p).Nodup := by
  simp only [Nat.Partition.distincts, Finset.mem_filter, Finset.mem_univ, true_and]
  rw [← coe_sortedParts p, Multiset.coe_nodup]

/-- A partition `p` is strict iff `sortedParts p` is strictly decreasing. -/
theorem mem_distincts_iff_sortedGT {n : ℕ} {p : n.Partition} :
    p ∈ Nat.Partition.distincts n ↔ (sortedParts p).Pairwise (· > ·) := by
  rw [mem_distincts_iff_nodup_sortedParts]
  have hge := (sortedParts_sortedGE p).pairwise
  constructor
  · intro hnodup
    exact List.pairwise_iff_getElem.mpr fun i j hi hj hij ↦
      Nat.lt_of_le_of_ne (List.pairwise_iff_getElem.mp hge i j hi hj hij)
        (fun heq ↦ by have := (hnodup.getElem_inj_iff (i := j) (j := i)).mp heq; omega)
  · intro hgt
    exact List.pairwise_iff_getElem.mpr fun i j hi hj hij ↦
      Nat.ne_of_gt (List.pairwise_iff_getElem.mp hgt i j hi hj hij)

/-! ### Partition Statistics `e1`, `e3`, `r1`, `r3` -/

private theorem list_filter_length_eq_card_range (l : List ℕ) (P : ℕ → Bool) :
    (l.filter P).length = #{i ∈ Finset.range l.length | P l[i]!} := by
  rw [Finset.card_filter]
  induction l with
  | nil => simp
  | cons x xs ih =>
    rw [List.filter_cons, List.length_cons, Finset.sum_range_succ']
    simp only [List.getElem!_cons_zero, List.getElem!_cons_succ]
    cases hP : P x <;> simp [ih, Nat.add_comm]

/-- Number of odd parts occurring at odd 1-based positions of a list `l` (i.e. even 0-based
indices `i` with `l[i]! % 2 = 1`). -/
def e1List (l : List ℕ) : ℕ :=
  #{i ∈ Finset.range l.length | l[i]! % 2 = 1 ∧ (i + 1) % 2 = 1}

/-- Unfolding equation for `e1List`. -/
theorem e1List_def (l : List ℕ) :
    e1List l = #{i ∈ Finset.range l.length | l[i]! % 2 = 1 ∧ (i + 1) % 2 = 1} := by rfl

/-- Number of odd parts occurring at even 1-based positions of a list `l` (i.e. odd 0-based
indices `i` with `l[i]! % 2 = 1`). -/
def e3List (l : List ℕ) : ℕ :=
  #{i ∈ Finset.range l.length | l[i]! % 2 = 1 ∧ (i + 1) % 2 = 0}

/-- Unfolding equation for `e3List`. -/
theorem e3List_def (l : List ℕ) :
    e3List l = #{i ∈ Finset.range l.length | l[i]! % 2 = 1 ∧ (i + 1) % 2 = 0} := by rfl

/-- Number of odd-indexed odd parts $e_1(p)$ of `p : Nat.Partition n`. -/
def e1 {n : ℕ} (p : n.Partition) : ℕ :=
  e1List (sortedParts p)

/-- Unfolding equation for `e1`. -/
theorem e1_def {n : ℕ} (p : n.Partition) : e1 p = e1List (sortedParts p) := by rfl

/-- Number of even-indexed odd parts $e_3(p)$ of `p : Nat.Partition n`. -/
def e3 {n : ℕ} (p : n.Partition) : ℕ :=
  e3List (sortedParts p)

/-- Unfolding equation for `e3`. -/
theorem e3_def {n : ℕ} (p : n.Partition) : e3 p = e3List (sortedParts p) := by rfl

/-- 1-based index characterization of `e1 p`. -/
theorem e1_eq_card_Icc {n : ℕ} (p : n.Partition) :
    e1 p =
      #{r ∈ Finset.Icc 1 p.parts.card |
        (sortedParts p)[r - 1]! % 2 = 1 ∧ r % 2 = 1} := by
  rw [e1_def, e1List_def, ← length_sortedParts p]
  refine Finset.card_bij (fun i _ ↦ i + 1) ?_ ?_ ?_
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_range] at hi
    simp only [Finset.mem_filter, Finset.mem_Icc, Nat.add_sub_cancel]
    exact ⟨⟨by omega, hi.1⟩, hi.2⟩
  · intro i₁ _ i₂ _ h
    omega
  · intro r hr
    simp only [Finset.mem_filter, Finset.mem_Icc] at hr
    refine ⟨r - 1, ?_, by omega⟩
    simp only [Finset.mem_filter, Finset.mem_range]
    exact ⟨by omega, by simpa [Nat.sub_add_cancel hr.1.1] using hr.2⟩

/-- 1-based index characterization of `e3 p`. -/
theorem e3_eq_card_Icc {n : ℕ} (p : n.Partition) :
    e3 p =
      #{r ∈ Finset.Icc 1 p.parts.card |
        (sortedParts p)[r - 1]! % 2 = 1 ∧ r % 2 = 0} := by
  rw [e3_def, e3List_def, ← length_sortedParts p]
  refine Finset.card_bij (fun i _ ↦ i + 1) ?_ ?_ ?_
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_range] at hi
    simp only [Finset.mem_filter, Finset.mem_Icc, Nat.add_sub_cancel]
    exact ⟨⟨by omega, hi.1⟩, hi.2⟩
  · intro i₁ _ i₂ _ h
    omega
  · intro r hr
    simp only [Finset.mem_filter, Finset.mem_Icc] at hr
    refine ⟨r - 1, ?_, by omega⟩
    simp only [Finset.mem_filter, Finset.mem_range]
    exact ⟨by omega, by simpa [Nat.sub_add_cancel hr.1.1] using hr.2⟩

/-- Number of parts of `p : Nat.Partition n` congruent to `a` modulo `4`. -/
def resCount (a : ℕ) {n : ℕ} (p : n.Partition) : ℕ :=
  (p.parts.filter (· % 4 = a)).card

/-- Unfolding equation for `resCount`. -/
theorem resCount_def (a : ℕ) {n : ℕ} (p : n.Partition) :
    resCount a p = (p.parts.filter (· % 4 = a)).card := by rfl

/-- Number of parts congruent to `1` modulo `4`. -/
def r1 {n : ℕ} (p : n.Partition) : ℕ :=
  resCount 1 p

/-- Unfolding equation for `r1`. -/
theorem r1_def {n : ℕ} (p : n.Partition) : r1 p = resCount 1 p := by rfl

/-- Number of parts congruent to `3` modulo `4`. -/
def r3 {n : ℕ} (p : n.Partition) : ℕ :=
  resCount 3 p

/-- Unfolding equation for `r3`. -/
theorem r3_def {n : ℕ} (p : n.Partition) : r3 p = resCount 3 p := by rfl

/-- List-level `resCount` via `Finset.range (sortedParts p).length`. -/
theorem resCount_eq_card_range (a : ℕ) {n : ℕ} (p : n.Partition) :
    resCount a p =
      #{i ∈ Finset.range (sortedParts p).length | (sortedParts p)[i]! % 4 = a} := by
  rw [resCount_def, ← coe_sortedParts p, Multiset.filter_coe, Multiset.coe_card]
  simpa only [decide_eq_true_eq] using
    list_filter_length_eq_card_range (sortedParts p) (fun x ↦ decide (x % 4 = a))

/-- `r1 p + r3 p` equals the total number of odd parts of `p`. -/
theorem r1_add_r3_eq_card_odd {n : ℕ} (p : n.Partition) :
    r1 p + r3 p = (p.parts.filter (· % 2 = 1)).card := by
  rw [r1_def, r3_def, resCount_def, resCount_def]
  have hpart : p.parts.filter (· % 2 = 1) =
      p.parts.filter (· % 4 = 1) + p.parts.filter (· % 4 = 3) := by
    ext x
    simp only [Multiset.count_filter, Multiset.count_add]
    by_cases h1 : x % 4 = 1 <;> by_cases h3 : x % 4 = 3 <;>
      simp [h1, h3, show x % 2 = 1 ↔ x % 4 = 1 ∨ x % 4 = 3 by omega]
  rw [hpart, Multiset.card_add]

/-- `e1 p + e3 p` equals the total number of odd parts of `p`. -/
theorem e1_add_e3_eq_card_odd {n : ℕ} (p : n.Partition) :
    e1 p + e3 p = (p.parts.filter (· % 2 = 1)).card := by
  rw [e1_def, e3_def, e1List_def, e3List_def]
  let s1 := (Finset.range (sortedParts p).length).filter fun i ↦
    (sortedParts p)[i]! % 2 = 1 ∧ (i + 1) % 2 = 1
  let s3 := (Finset.range (sortedParts p).length).filter fun i ↦
    (sortedParts p)[i]! % 2 = 1 ∧ (i + 1) % 2 = 0
  have hdisj : Disjoint s1 s3 := by
    rw [Finset.disjoint_left]
    intro i hi1 hi2
    simp only [s1, s3, Finset.mem_filter] at hi1 hi2
    omega
  change s1.card + s3.card = (p.parts.filter (· % 2 = 1)).card
  rw [← Finset.card_union_of_disjoint hdisj]
  have hunion : s1 ∪ s3 =
      (Finset.range (sortedParts p).length).filter fun i ↦
        (sortedParts p)[i]! % 2 = 1 := by
    ext i
    simp only [s1, s3, Finset.mem_union, Finset.mem_filter, Finset.mem_range]
    omega
  rw [hunion, ← coe_sortedParts p, Multiset.filter_coe, Multiset.coe_card]
  simpa only [decide_eq_true_eq] using
    (list_filter_length_eq_card_range (sortedParts p) (fun x ↦ decide (x % 2 = 1))).symm

/-! ### Intermediate Classes `A₁(n)` and `A₂(n)` -/

/-- The `A₁` consecutive-gap condition for `(a, b)`: `a - b ≤ 4`, with strict inequality
`a - b < 4` whenever `a` or `b` is even. -/
def a1Gap (a b : ℕ) : Prop :=
  a - b ≤ 4 ∧ (Even a ∨ Even b → a - b < 4)

/-- Unfolding equation for `a1Gap`. -/
theorem a1Gap_def (a b : ℕ) :
    a1Gap a b ↔ a - b ≤ 4 ∧ (Even a ∨ Even b → a - b < 4) := by rfl

instance instDecidableA1Gap (a b : ℕ) : Decidable (a1Gap a b) := by
  rw [a1Gap_def]
  infer_instance

/-- List-level characterization of the class `A₁`: weakly decreasing positive parts with no
repeated odd parts, consecutive gaps satisfying `a1Gap`, and smallest part `< 4` if nonempty. -/
def IsA1List (l : List ℕ) : Prop :=
  l.SortedGE ∧ (∀ x ∈ l, 0 < x) ∧
    (∀ x ∈ l, Odd x → l.count x ≤ 1) ∧
    (∀ i, ∀ _hi : i + 1 < l.length, a1Gap l[i] l[i + 1]) ∧
    (∀ hne : l ≠ [], l.getLast hne < 4)

/-- Unfolding equation for `IsA1List`. -/
theorem isA1List_iff (l : List ℕ) :
    IsA1List l ↔
      l.SortedGE ∧ (∀ x ∈ l, 0 < x) ∧
        (∀ x ∈ l, Odd x → l.count x ≤ 1) ∧
        (∀ i, ∀ _hi : i + 1 < l.length, a1Gap l[i] l[i + 1]) ∧
        (∀ hne : l ≠ [], l.getLast hne < 4) := by rfl

private theorem list_getElem!_eq {l : List ℕ} {i : ℕ} (hi : i < l.length) :
    l[i]! = l[i] := by
  rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]

instance instDecidableIsA1List (l : List ℕ) : Decidable (IsA1List l) :=
  decidable_of_iff
    (l.SortedGE ∧ (∀ x ∈ l, 0 < x) ∧
      (∀ x ∈ l, Odd x → l.count x ≤ 1) ∧
      (∀ i : Fin (l.length - 1), a1Gap l[i.1]! l[i.1 + 1]!) ∧
      (∀ hne : l ≠ [], l.getLast hne < 4))
    (by
      rw [isA1List_iff]
      refine and_congr_right fun _ ↦ and_congr_right fun _ ↦
        and_congr_right fun _ ↦ and_congr ?_ Iff.rfl
      constructor
      · intro h i hi
        have hfin := h ⟨i, by omega⟩
        rwa [list_getElem!_eq (by omega), list_getElem!_eq hi] at hfin
      · intro h ⟨i, hi⟩
        have h' := h i (by omega)
        rwa [← list_getElem!_eq (by omega), ← list_getElem!_eq (by omega)] at h')

/-- Decidable `Fin`-indexed characterization of `IsA1List` with `a1Gap` expanded,
useful for `decide` across modules. -/
theorem isA1List_iff_fin (l : List ℕ) :
    IsA1List l ↔
      l.SortedGE ∧ (∀ x ∈ l, 0 < x) ∧
        (∀ x ∈ l, Odd x → l.count x ≤ 1) ∧
        (∀ i : Fin (l.length - 1),
          l[i.1]! - l[i.1 + 1]! ≤ 4 ∧
            (Even l[i.1]! ∨ Even l[i.1 + 1]! → l[i.1]! - l[i.1 + 1]! < 4)) ∧
        (∀ hne : l ≠ [], l.getLast hne < 4) := by
  rw [isA1List_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦
    and_congr_right fun _ ↦ and_congr ?_ Iff.rfl
  constructor
  · intro h ⟨i, hi⟩
    have h' := (a1Gap_def l[i] l[i + 1]).mp (h i (by omega))
    rwa [← list_getElem!_eq (by omega), ← list_getElem!_eq (by omega)] at h'
  · intro h i hi
    have hfin := h ⟨i, by omega⟩
    rw [list_getElem!_eq (by omega), list_getElem!_eq hi] at hfin
    exact (a1Gap_def l[i] l[i + 1]).mpr hfin

/-- Partition predicate defining membership in `A₁(n)`. -/
def IsA1 {n : ℕ} (p : n.Partition) : Prop :=
  IsA1List (sortedParts p)

/-- Definitional characterization of `IsA1`. -/
theorem isA1_def {n : ℕ} (p : n.Partition) :
    IsA1 p ↔ IsA1List (sortedParts p) := by rfl

/-- `IsA1` on `ofPosList` of a sorted positive list reduces directly to `IsA1List`. -/
theorem isA1_ofPosList {n : ℕ} {l : List ℕ} (hl : l.SortedGE)
    (hpos : ∀ x ∈ l, 0 < x) (hsum : l.sum = n) :
    IsA1 (ofPosList n l hpos hsum) ↔ IsA1List l := by
  rw [isA1_def, sortedParts_ofPosList hl hpos hsum]

/-- Characterization of `IsA1` in terms of conditions `(A1.1)`–`(A1.4)`. -/
theorem isA1_iff {n : ℕ} (p : n.Partition) :
    IsA1 p ↔
      (∀ m ∈ p.parts, Odd m → p.parts.count m ≤ 1) ∧
      (∀ i (_hi : i + 1 < (sortedParts p).length),
        (sortedParts p)[i] - (sortedParts p)[i + 1] ≤ 4) ∧
      (∀ i (_hi : i + 1 < (sortedParts p).length),
        Even (sortedParts p)[i] ∨ Even (sortedParts p)[i + 1] →
          (sortedParts p)[i] - (sortedParts p)[i + 1] < 4) ∧
      (∀ hne : sortedParts p ≠ [], (sortedParts p).getLast hne < 4) := by
  simp only [IsA1, isA1List_iff, a1Gap_def]
  refine ⟨fun ⟨_, _, h1, h23, h4⟩ ↦ ⟨?_, fun i hi ↦ (h23 i hi).1, fun i hi ↦ (h23 i hi).2, h4⟩,
    fun ⟨h1, h2, h3, h4⟩ ↦ ⟨sortedParts_sortedGE p, fun _ hx ↦ pos_of_mem_sortedParts hx, ?_,
      fun i hi ↦ ⟨h2 i hi, h3 i hi⟩, h4⟩⟩
  · intro m hm hodd
    rw [← count_sortedParts p m]
    exact h1 m (mem_sortedParts.mpr hm) hodd
  · intro x hx hodd
    rw [count_sortedParts p x]
    exact h1 x (mem_sortedParts.mp hx) hodd

instance instDecidableIsA1 {n : ℕ} (p : n.Partition) : Decidable (IsA1 p) :=
  decidable_of_iff (IsA1List (sortedParts p)) (isA1_def p).symm

/-- The finset `A₁(n)` of partitions of `n` satisfying `(A1.1)`–`(A1.4)`. -/
def A1 (n : ℕ) : Finset n.Partition :=
  Finset.univ.filter IsA1

/-- Unfolding equation for `A1`. -/
theorem A1_def (n : ℕ) : A1 n = Finset.univ.filter IsA1 := by rfl

/-- Membership characterization for `A1 n`. -/
@[simp]
theorem mem_A1 {n : ℕ} {p : n.Partition} : p ∈ A1 n ↔ IsA1 p := by
  simp [A1_def]

/-- List-level characterization of the class `A₂`: weakly decreasing positive parts with no part
divisible by `4` and no repeated odd parts. -/
def IsA2List (l : List ℕ) : Prop :=
  l.SortedGE ∧ (∀ x ∈ l, 0 < x) ∧ (∀ x ∈ l, ¬ 4 ∣ x) ∧ (∀ x ∈ l, Odd x → l.count x ≤ 1)

/-- Unfolding equation for `IsA2List`. -/
theorem isA2List_iff (l : List ℕ) :
    IsA2List l ↔
      l.SortedGE ∧ (∀ x ∈ l, 0 < x) ∧ (∀ x ∈ l, ¬ 4 ∣ x) ∧ (∀ x ∈ l, Odd x → l.count x ≤ 1) := by
  rfl

/-- Partition predicate defining membership in `A₂(n)`. -/
def IsA2 {n : ℕ} (p : n.Partition) : Prop :=
  (∀ m ∈ p.parts, ¬ 4 ∣ m) ∧ (∀ m ∈ p.parts, Odd m → p.parts.count m ≤ 1)

/-- Characterization of `IsA2` in terms of conditions `(A2.1)`–`(A2.2)`. -/
theorem isA2_iff {n : ℕ} (p : n.Partition) :
    IsA2 p ↔ (∀ m ∈ p.parts, ¬ 4 ∣ m) ∧ (∀ m ∈ p.parts, Odd m → p.parts.count m ≤ 1) := by rfl

/-- Equivalence between `IsA2 p` and `IsA2List (sortedParts p)`. -/
theorem isA2_iff_isA2List {n : ℕ} (p : n.Partition) :
    IsA2 p ↔ IsA2List (sortedParts p) := by
  rw [isA2_iff, isA2List_iff]
  refine ⟨fun ⟨h4, hodd⟩ ↦ ⟨sortedParts_sortedGE p, fun _ hx ↦ pos_of_mem_sortedParts hx,
    fun x hx ↦ h4 x (mem_sortedParts.mp hx),
    fun x hx ho ↦ by rw [count_sortedParts]; exact hodd x (mem_sortedParts.mp hx) ho⟩,
    fun ⟨_, _, h4, hodd⟩ ↦ ⟨fun m hm ↦ h4 m (mem_sortedParts.mpr hm),
      fun m hm ho ↦ by rw [← count_sortedParts]; exact hodd m (mem_sortedParts.mpr hm) ho⟩⟩

instance instDecidableIsA2 {n : ℕ} (p : n.Partition) : Decidable (IsA2 p) := by
  rw [isA2_iff]
  infer_instance

/-- The finset `A₂(n)` of partitions of `n` satisfying `(A2.1)`–`(A2.2)`. -/
def A2 (n : ℕ) : Finset n.Partition :=
  Finset.univ.filter IsA2

/-- Unfolding equation for `A2`. -/
theorem A2_def (n : ℕ) : A2 n = Finset.univ.filter IsA2 := by rfl

/-- Membership characterization for `A2 n`. -/
@[simp]
theorem mem_A2 {n : ℕ} {p : n.Partition} : p ∈ A2 n ↔ IsA2 p := by
  simp [A2_def]

/-- Every part of a partition `β ∈ A₂(n)` is congruent to `1`, `2`, or `3` modulo `4`. -/
theorem mod_four_of_mem_A2 {n : ℕ} {β : n.Partition} (hβ : β ∈ A2 n) {m : ℕ}
    (hm : m ∈ β.parts) : m % 4 = 1 ∨ m % 4 = 2 ∨ m % 4 = 3 := by
  have hdvd : ¬ 4 ∣ m := ((isA2_iff β).mp (mem_A2.mp hβ)).1 m hm
  omega

/-- `r1 p` counts only odd parts congruent to `1` modulo `4`. -/
theorem r1_eq_card_filter_odd {n : ℕ} (p : n.Partition) :
    r1 p = (p.parts.filter (fun m ↦ Odd m ∧ m % 4 = 1)).card := by
  rw [r1_def, resCount_def]
  congr 1
  ext x
  simp only [Multiset.count_filter]
  split_ifs with h1 h2 h2
  · rfl
  · exact absurd ⟨x / 2, by omega⟩ (fun ho ↦ h2 ⟨ho, h1⟩)
  · exact absurd h2.2 h1
  · rfl

/-- `r3 p` counts only odd parts congruent to `3` modulo `4`. -/
theorem r3_eq_card_filter_odd {n : ℕ} (p : n.Partition) :
    r3 p = (p.parts.filter (fun m ↦ Odd m ∧ m % 4 = 3)).card := by
  rw [r3_def, resCount_def]
  congr 1
  ext x
  simp only [Multiset.count_filter]
  split_ifs with h1 h2 h2
  · rfl
  · exact absurd (Nat.odd_iff.mpr (by omega)) (fun ho ↦ h2 ⟨ho, h1⟩)
  · exact absurd h2.2 h1
  · rfl

/-- `IsA2` on `ofPosList` of a sorted positive list reduces directly to `IsA2List`. -/
theorem isA2_ofPosList {n : ℕ} {l : List ℕ} (hl : l.SortedGE)
    (hpos : ∀ x ∈ l, 0 < x) (hsum : l.sum = n) :
    IsA2 (ofPosList n l hpos hsum) ↔ IsA2List l := by
  rw [isA2_iff_isA2List, sortedParts_ofPosList hl hpos hsum]

/-! ### Statistic Fibers on Strict Partitions -/

/-- Fiber $\mathcal{D}_{i,j}(n) = \{\lambda \in \mathcal{D}(n) : e_1(\lambda) = i,
e_3(\lambda) = j\}$. -/
def strictFiberE (n i j : ℕ) : Finset n.Partition :=
  (Nat.Partition.distincts n).filter (fun p ↦ e1 p = i ∧ e3 p = j)

/-- Unfolding equation for `strictFiberE`. -/
theorem strictFiberE_def (n i j : ℕ) :
    strictFiberE n i j = (Nat.Partition.distincts n).filter (fun p ↦ e1 p = i ∧ e3 p = j) := by
  rfl

/-- Membership characterization for `strictFiberE`. -/
@[simp]
theorem mem_strictFiberE {n i j : ℕ} {p : n.Partition} :
    p ∈ strictFiberE n i j ↔ p ∈ Nat.Partition.distincts n ∧ e1 p = i ∧ e3 p = j := by
  simp [strictFiberE_def]

/-- Fiber $\mathcal{D}'_{i,j}(n) = \{\sigma \in \mathcal{D}(n) : r_1(\sigma) = i,
r_3(\sigma) = j\}$. -/
def strictFiberR (n i j : ℕ) : Finset n.Partition :=
  (Nat.Partition.distincts n).filter (fun p ↦ r1 p = i ∧ r3 p = j)

/-- Unfolding equation for `strictFiberR`. -/
theorem strictFiberR_def (n i j : ℕ) :
    strictFiberR n i j = (Nat.Partition.distincts n).filter (fun p ↦ r1 p = i ∧ r3 p = j) := by
  rfl

/-- Membership characterization for `strictFiberR`. -/
@[simp]
theorem mem_strictFiberR {n i j : ℕ} {p : n.Partition} :
    p ∈ strictFiberR n i j ↔ p ∈ Nat.Partition.distincts n ∧ r1 p = i ∧ r3 p = j := by
  simp [strictFiberR_def]

/-! ### Verification of Section 2.1 Examples -/

/-- Verification of the seven membership and non-membership examples in Section 2.1. -/
theorem classes_examples :
    (ofPosList 16 [6, 3, 2, 2, 2, 1] (by decide) rfl ∈ A1 16 ∧
      ofPosList 16 [6, 3, 2, 2, 2, 1] (by decide) rfl ∈ A2 16) ∧
    ofPosList 7 [3, 3, 1] (by decide) rfl ∉ A1 7 ∧
    ofPosList 9 [7, 2] (by decide) rfl ∉ A1 9 ∧
    ofPosList 9 [6, 2, 1] (by decide) rfl ∉ A1 9 ∧
    ofPosList 9 [5, 4] (by decide) rfl ∉ A1 9 ∧
    ofPosList 11 [8, 3] (by decide) rfl ∉ A2 11 ∧
    ofPosList 8 [3, 3, 2] (by decide) rfl ∉ A2 8 := by
  refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [mem_A1, isA1_ofPosList (n := 16) (l := [6, 3, 2, 2, 2, 1]) (by decide) (by decide) rfl]
    decide
  · rw [mem_A2, isA2_iff]
    decide
  · rw [mem_A1, isA1_ofPosList (n := 7) (l := [3, 3, 1]) (by decide) (by decide) rfl,
      isA1List_iff]
    rintro ⟨-, -, h1, -, -⟩
    have hcnt := h1 3 (by decide) (by decide)
    revert hcnt; decide
  · rw [mem_A1, isA1_ofPosList (n := 9) (l := [7, 2]) (by decide) (by decide) rfl,
      isA1List_iff]
    rintro ⟨-, -, -, h2, -⟩
    have hgap := (h2 0 (by decide)).1
    revert hgap; decide
  · rw [mem_A1, isA1_ofPosList (n := 9) (l := [6, 2, 1]) (by decide) (by decide) rfl,
      isA1List_iff]
    rintro ⟨-, -, -, h3, -⟩
    have hgap := (h3 0 (by decide)).2 (Or.inl ⟨3, rfl⟩)
    revert hgap; decide
  · rw [mem_A1, isA1_ofPosList (n := 9) (l := [5, 4]) (by decide) (by decide) rfl,
      isA1List_iff]
    rintro ⟨-, -, -, -, h4⟩
    have hlast := h4 (by decide)
    revert hlast; decide
  · rw [mem_A2, isA2_iff]
    rintro ⟨h1, -⟩
    have hdvd := h1 8 (by decide)
    exact hdvd ⟨2, rfl⟩
  · rw [mem_A2, isA2_iff]
    rintro ⟨-, h2⟩
    have hcnt := h2 3 (by decide) (by decide)
    revert hcnt; decide

end Papers.arxiv_2608_05142
