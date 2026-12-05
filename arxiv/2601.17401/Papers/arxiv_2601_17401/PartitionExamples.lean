module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dušan Dragutinović, "An identity relating
   $n$-nacci numbers, partitions, and products of binomial coefficients", arXiv:2601.17401,
   https://arxiv.org/abs/2601.17401. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_17401.PartitionOrders
import TauCeti.Combinatorics.Enumerative.Partition.Small

/-!
# Partition Orders: Small-$g$ Coincidence, Examples, Summary, and Errata Witnesses

This module completes Section 4 and the Section 1 summary proposition of Dušan Dragutinović,
*An identity relating $n$-nacci numbers, partitions, and products of binomial coefficients*
(`arXiv:2601.17401`), re-exporting `PartitionOrders`.

## Main declarations

* `Papers.arxiv_2601_17401.partOfList`, `Papers.arxiv_2601_17401.partOfList_parts`, and
  `Papers.arxiv_2601_17401.sortedParts_partOfList`: constructing `g.Partition` from positive
  lists and its public parts/sorted-parts API.
* `Papers.arxiv_2601_17401.finalTypeLe_iff_partialPartitionLe_of_le_five`: coincidence of `≤_{ft}`
  and `≤_{pp}` for `g ≤ 5`.
* `Papers.arxiv_2601_17401.p3` through `Papers.arxiv_2601_17401.p111111` (and `p533`, `p4421`):
  explicit partitions for `g = 3, 4, 5, 6, 11` with public `*_parts` and `sortedParts_*` APIs.
* `Papers.arxiv_2601_17401.fig_genus345_edges`, `Papers.arxiv_2601_17401.remark_do_genus4`,
  `Papers.arxiv_2601_17401.exmp_genus6_p33_p222`, and
  `Papers.arxiv_2601_17401.fig_genus6_edges`: explicit verification of the Hasse diagrams,
  genus-4 dominance remarks, and the minimal separation `33 ≤_{ft} 222` vs `33 ≰_{pp} 222` at
  `g = 6`.
* `Papers.arxiv_2601_17401.summary_partition_orders`: full comparison chain
  `δ ≤_{pp} δ' → δ ≤_{ft} δ' → δ ≤_{do} δ'` and non-reversal witnesses.
* `Papers.arxiv_2601_17401.exists_finalTypeLe_not_reverse_rightDominanceLe`,
  `Papers.arxiv_2601_17401.p42_finalTypeLe_p321`,
  `Papers.arxiv_2601_17401.exists_extension_shift_ne`, and
  `Papers.arxiv_2601_17401.exists_bounds_last_succ_not_part_le`: compiled source-errata
  witnesses.

## Source correspondence

* Examples `exmp:345` and `exmp:Example6`, Figures `fig:partitions_genus345` and
  `fig:partitions_genus6`, Remark `rem:do`, `g ≤ 5` coincidence (`main.tex:605`), and
  Proposition `prop:last` / Section 1 `prop*`.

## Formalization Notes

* In `prop:ft_do`, the prose writes `δ' ≤_{do} δ` before the explicit inequality defining
  `δ ≤_{do} δ'`; `exists_finalTypeLe_not_reverse_rightDominanceLe` refutes the reversed direction
  at `g = 3`.
* In `fig:partitions_genus6`, the arrow `42 → 321` is omitted even though `42 ≤_{pp} 321` and
  `42 ≤_{ft} 321` hold (`p42_finalTypeLe_p321`); all arrows drawn in `fig:partitions_genus6` are
  verified in `fig_genus6_edges`.
* The proof of `lemma:extension_delta` asserts `ν'(f + i) = f + ν(i)` for `1 ≤ i ≤ g`, which
  fails below `δₘ` when `f ≥ 2` (`exists_extension_shift_ne`).
* The proof of `cor:lastdeltaisone` asserts that equation `(4.4)` (`\eqref{eqn:one_dir_ineq}`)
  and `δₙ = δ'ₙ + 1` force `δᵢ ≤ δ'ᵢ` for `1 ≤ i < n`, which fails without invoking `≤_{ft}`
  (`exists_bounds_last_succ_not_part_le`).
-/

public section

open scoped Finset List

namespace Papers.arxiv_2601_17401

/-! ### Partition constructor and `g ≤ 5` coincidence -/

section SmallExamples

/-- Construct a partition of `g` from a list `l` of positive natural numbers summing to `g`. -/
def partOfList (g : ℕ) (l : List ℕ) (hpos : ∀ x ∈ l, 0 < x) (hsum : l.sum = g) :
    g.Partition where
  parts := (l : Multiset ℕ)
  parts_pos hx := hpos _ (Multiset.mem_coe.mp hx)
  parts_sum := by simpa using hsum

@[simp]
theorem partOfList_parts {g : ℕ} (l : List ℕ) (hpos : ∀ x ∈ l, 0 < x) (hsum : l.sum = g) :
    (partOfList g l hpos hsum).parts = (l : Multiset ℕ) := by
  rfl

/-- When `l` is pairwise non-increasing, `sortedParts (partOfList g l hpos hsum) = l`. -/
theorem sortedParts_partOfList {g : ℕ} (l : List ℕ) (hpos : ∀ x ∈ l, 0 < x)
    (hsum : l.sum = g) (hpw : l.Pairwise (· ≥ ·)) :
    sortedParts (partOfList g l hpos hsum) = l := by
  rw [sortedParts_def, partOfList_parts, Multiset.coe_sort]
  exact List.mergeSort_eq_self (r := (· ≥ ·)) hpw

private theorem partialPartitionLe_one_part {g : ℕ} (hg : 1 ≤ g) {δ δ' : g.Partition}
    (hlen : (sortedParts δ).length = 1) : PartialPartitionLe δ δ' := by
  rw [partialPartitionLe_def]
  have hδ1 : δ.parts = {g} := by
    rcases hcons : sortedParts δ with _ | ⟨x, xs⟩
    · simp [hcons] at hlen
    · simp only [hcons, List.length_cons, Nat.succ_inj, List.length_eq_zero_iff] at hlen
      subst hlen
      have hsum := sortedParts_sum δ; rw [hcons] at hsum; simp only [List.sum_singleton] at hsum
      subst hsum; rw [← coe_sortedParts δ, hcons]; rfl
  refine ⟨({δ'.parts} : Multiset (Multiset ℕ)), fun m hm ↦ ?_, by simp, ?_⟩
  · rw [Multiset.mem_singleton.mp hm]; intro h0
    have := δ'.parts_sum; rw [h0, Multiset.sum_zero] at this; omega
  · simp only [hδ1, Multiset.map_singleton, δ'.parts_sum]

private theorem partialPartitionLe_all_ones {g : ℕ} {δ δ' : g.Partition}
    (hones : ∀ x ∈ sortedParts δ', x = 1) : PartialPartitionLe δ δ' := by
  rw [partialPartitionLe_def]
  have hδ' : δ'.parts = Multiset.replicate g 1 := by
    have heq : sortedParts δ' = List.replicate (sortedParts δ').length 1 :=
      List.eq_replicate_iff.mpr ⟨rfl, hones⟩
    have hlen : (sortedParts δ').length = g := by
      have hsum := sortedParts_sum δ'; rw [heq, List.sum_replicate, smul_eq_mul, mul_one] at hsum
      exact hsum
    rw [← coe_sortedParts δ', heq, hlen]
    exact Multiset.coe_replicate g 1
  have hjoin : ∀ s : Multiset ℕ,
      (s.map (Multiset.replicate · 1)).join = Multiset.replicate s.sum 1 := fun s ↦ by
    induction s using Multiset.induction with
    | empty => simp
    | cons b t iht =>
      simp only [Multiset.map_cons, Multiset.join_cons, Multiset.sum_cons, Multiset.replicate_add]
      rw [iht]
  refine ⟨δ.parts.map (Multiset.replicate · 1), fun m hm ↦ ?_, ?_, by simp⟩
  · rcases Multiset.mem_map.mp hm with ⟨x, hx, rfl⟩
    have hxpos := δ.parts_pos hx
    intro h0; have hc := congrArg Multiset.card h0; simp at hc; omega
  · rw [hδ', hjoin, δ.parts_sum]

private theorem partialPartitionLe_of_mergeTwo {g : ℕ} {δ δ' : g.Partition}
    {r : Multiset ℕ} {a b : ℕ} (hδ : δ.parts = (a + b) ::ₘ r)
    (hδ' : δ'.parts = a ::ₘ b ::ₘ r) : PartialPartitionLe δ δ' := by
  rw [partialPartitionLe_def]
  have hjr : ∀ s : Multiset ℕ, (s.map (fun x ↦ ({x} : Multiset ℕ))).join = s := fun s ↦ by
    induction s using Multiset.induction with
    | empty => simp
    | cons x xs ih => simpa using ih
  refine ⟨({a, b} : Multiset ℕ) ::ₘ r.map ({·}), fun m hm ↦ ?_, ?_, by simp [hδ]⟩
  · rcases Multiset.mem_cons.mp hm with rfl | hm'
    · exact Multiset.cons_ne_zero
    · rcases Multiset.mem_map.mp hm' with ⟨x, _, rfl⟩; exact Multiset.singleton_ne_zero x
  · rw [Multiset.join_cons, hjr, hδ']; simp [Multiset.insert_eq_cons, Multiset.cons_add]

private theorem list_length_le_sum_of_pos :
    ∀ {t : List ℕ}, (∀ x ∈ t, 0 < x) → t.length ≤ t.sum
  | [], _ => by simp
  | b :: s, hpos => by
    have hb := hpos b (by simp)
    have ih := list_length_le_sum_of_pos (fun z hz ↦ hpos z (List.mem_cons_of_mem b hz))
    simp only [List.sum_cons, List.length_cons]; omega

private theorem list_sum_eq_of_length_all_pos :
    ∀ {l : List ℕ}, l.Pairwise (· ≥ ·) → (∀ x ∈ l, 0 < x) → l.sum = l.length →
      ∀ x ∈ l, x = 1
  | [], _, _, _, _, hx => by simp at hx
  | a :: t, hpw, hpos, hsum, x, hx => by
    have ha1 : 1 ≤ a := hpos a (by simp)
    have ht1 : t.length ≤ t.sum :=
      list_length_le_sum_of_pos (fun z hz ↦ hpos z (List.mem_cons_of_mem a hz))
    simp only [List.sum_cons, List.length_cons] at hsum
    have ha_eq : a = 1 := by omega
    rcases List.mem_cons.mp hx with rfl | hxt
    · exact ha_eq
    · exact ((List.pairwise_cons.mp hpw).1 x hxt).le.trans ha_eq.le |>.antisymm
        (hpos x (List.mem_cons_of_mem a hxt))

private theorem sortedParts_5_len2 {δ : Nat.Partition 5} (h : (sortedParts δ).length = 2) :
    sortedParts δ = [4, 1] ∨ sortedParts δ = [3, 2] := by
  rcases Nat.Partition.sort_parts_five δ with h5 | h5 | h5 | h5 | h5 | h5 | h5 <;>
    rw [← sortedParts_def] at h5 <;> rw [h5] at h <;> simp at h ⊢ <;> simp [h5]

private theorem sortedParts_5_len3 {δ : Nat.Partition 5} (h : (sortedParts δ).length = 3) :
    sortedParts δ = [3, 1, 1] ∨ sortedParts δ = [2, 2, 1] := by
  rcases Nat.Partition.sort_parts_five δ with h5 | h5 | h5 | h5 | h5 | h5 | h5 <;>
    rw [← sortedParts_def] at h5 <;> rw [h5] at h <;> simp at h ⊢ <;> simp [h5]

private theorem sortedParts_5_len4 {δ : Nat.Partition 5} (h : (sortedParts δ).length = 4) :
    sortedParts δ = [2, 1, 1, 1] := by
  rcases Nat.Partition.sort_parts_five δ with h5 | h5 | h5 | h5 | h5 | h5 | h5 <;>
    rw [← sortedParts_def] at h5 <;> rw [h5] at h <;> simp at h; exact h5

/-- For `g ≤ 5`, the partial orders `FinalTypeLe` and `PartialPartitionLe` coincide. -/
theorem finalTypeLe_iff_partialPartitionLe_of_le_five {g : ℕ} (hg : g ≤ 5)
    (δ δ' : g.Partition) : FinalTypeLe δ δ' ↔ PartialPartitionLe δ δ' := by
  refine ⟨fun hft ↦ ?_, finalTypeLe_of_partialPartitionLe⟩
  rcases Nat.eq_zero_or_pos g with rfl | hg1
  · have : δ = δ' := Nat.Partition.ext (by
      have h1 := Multiset.card_eq_zero.mp (Nat.le_zero.mp δ.card_parts_le)
      have h2 := Multiset.card_eq_zero.mp (Nat.le_zero.mp δ'.card_parts_le)
      rw [h1, h2])
    subst this; exact partialPartitionLe_refl _
  · have ⟨hcard, _⟩ := card_parts_le_and_rightDominanceLe_of_finalTypeLe hft
    set n := (sortedParts δ).length; set m := (sortedParts δ').length
    have hnm : n ≤ m := by simpa [n, m, sortedParts_length] using hcard
    have hn1 : 1 ≤ n := sortedParts_length_pos hg1 δ
    have hm_le : m ≤ g := by simpa [m, sortedParts_length] using δ'.card_parts_le
    rcases eq_or_lt_of_le hnm with heq_len | hlt_len
    · have : δ = δ' := by
        by_contra hne
        exact (not_finalTypeLe_of_card_parts_eq hne
          (by simpa [n, m, sortedParts_length] using heq_len)).1 hft
      subst this; exact partialPartitionLe_refl _
    · rcases eq_or_lt_of_le hn1 with hn_one | hn2
      · exact partialPartitionLe_one_part hg1 hn_one.symm
      · rcases eq_or_lt_of_le hm_le with hmg | hm_lt
        · have hsum' := sortedParts_sum δ'
          exact partialPartitionLe_all_ones (list_sum_eq_of_length_all_pos (sortedParts_pairwise δ')
            (fun _ hx ↦ sortedParts_pos δ' hx) (hsum'.trans hmg.symm))
        · have hcases : (g = 4 ∧ n = 2 ∧ m = 3) ∨
              (g = 5 ∧ (n = 2 ∧ m = 3 ∨ n = 2 ∧ m = 4 ∨ n = 3 ∧ m = 4)) := by omega
          rcases hcases with ⟨rfl, hn2, hm3⟩ | ⟨rfl, ⟨hn2, hm3⟩ | ⟨hn2, hm4⟩ | ⟨hn3, hm4⟩⟩
          · have hL' : sortedParts δ' = [2, 1, 1] := by
              rcases Nat.Partition.sort_parts_four δ' with h4 | h4 | h4 | h4 | h4 <;>
                rw [← sortedParts_def] at h4 <;> simp only [m] at hm3 <;>
                rw [h4] at hm3 <;> simp at hm3; exact h4
            have hL : sortedParts δ = [3, 1] ∨ sortedParts δ = [2, 2] := by
              rcases Nat.Partition.sort_parts_four δ with h4 | h4 | h4 | h4 | h4 <;>
                rw [← sortedParts_def] at h4 <;> simp only [n] at hn2 <;>
                rw [h4] at hn2 <;> simp at hn2 ⊢ <;> simp [h4]
            rcases hL with hL | hL
            · exact partialPartitionLe_of_mergeTwo (a := 2) (b := 1) (r := {1})
                (by rw [← coe_sortedParts δ, hL]; decide)
                (by rw [← coe_sortedParts δ', hL']; decide)
            · exact partialPartitionLe_of_mergeTwo (a := 1) (b := 1) (r := {2})
                (by rw [← coe_sortedParts δ, hL]; decide)
                (by rw [← coe_sortedParts δ', hL']; decide)
          · rcases sortedParts_5_len2 hn2 with hL | hL <;>
              rcases sortedParts_5_len3 hm3 with hL' | hL'
            · exact partialPartitionLe_of_mergeTwo (a := 3) (b := 1) (r := {1})
                (by rw [← coe_sortedParts δ, hL]; decide)
                (by rw [← coe_sortedParts δ', hL']; decide)
            · exact partialPartitionLe_of_mergeTwo (a := 2) (b := 2) (r := {1})
                (by rw [← coe_sortedParts δ, hL]; decide)
                (by rw [← coe_sortedParts δ', hL']; decide)
            · exact partialPartitionLe_of_mergeTwo (a := 1) (b := 1) (r := {3})
                (by rw [← coe_sortedParts δ, hL]; decide)
                (by rw [← coe_sortedParts δ', hL']; decide)
            · exact partialPartitionLe_of_mergeTwo (a := 2) (b := 1) (r := {2})
                (by rw [← coe_sortedParts δ, hL]; decide)
                (by rw [← coe_sortedParts δ', hL']; decide)
          · have hL' := sortedParts_5_len4 hm4
            rw [partialPartitionLe_def]
            rcases sortedParts_5_len2 hn2 with hL | hL
            · refine ⟨{{2, 1, 1}, {1}}, fun m hm ↦ ?_, ?_, ?_⟩
              · rcases Multiset.mem_cons.mp hm with rfl | hm' <;> simp_all [Multiset.cons_ne_zero]
              · rw [← coe_sortedParts δ', hL']; decide
              · rw [← coe_sortedParts δ, hL]; decide
            · refine ⟨{{1, 1, 1}, {2}}, fun m hm ↦ ?_, ?_, ?_⟩
              · rcases Multiset.mem_cons.mp hm with rfl | hm' <;> simp_all [Multiset.cons_ne_zero]
              · rw [← coe_sortedParts δ', hL']; decide
              · rw [← coe_sortedParts δ, hL]; decide
          · have hL' := sortedParts_5_len4 hm4
            rcases sortedParts_5_len3 hn3 with hL | hL
            · exact partialPartitionLe_of_mergeTwo (a := 2) (b := 1) (r := {1, 1})
                (by rw [← coe_sortedParts δ, hL]; decide)
                (by rw [← coe_sortedParts δ', hL']; decide)
            · exact partialPartitionLe_of_mergeTwo (a := 1) (b := 1) (r := {2, 1})
                (by rw [← coe_sortedParts δ, hL]; decide)
                (by rw [← coe_sortedParts δ', hL']; decide)

end SmallExamples

/-! ### Explicit small partitions and public API -/

section NamedPartitions

/-- Partition `3` of `3`. -/
def p3 : Nat.Partition 3 := partOfList 3 [3] (by simp) rfl
@[simp] theorem p3_parts : p3.parts = {3} := by rfl
@[simp] theorem sortedParts_p3 : sortedParts p3 = [3] := sortedParts_partOfList _ _ _ (by decide)

/-- Partition `2 + 1` of `3`. -/
def p21 : Nat.Partition 3 := partOfList 3 [2, 1] (by simp) rfl
@[simp] theorem p21_parts : p21.parts = {2, 1} := by rfl
@[simp] theorem sortedParts_p21 : sortedParts p21 = [2, 1] :=
  sortedParts_partOfList _ _ _ (by decide)

/-- Partition `1 + 1 + 1` of `3`. -/
def p111 : Nat.Partition 3 := partOfList 3 [1, 1, 1] (by simp) rfl
@[simp] theorem p111_parts : p111.parts = {1, 1, 1} := by rfl
@[simp] theorem sortedParts_p111 : sortedParts p111 = [1, 1, 1] :=
  sortedParts_partOfList _ _ _ (by decide)

/-- Partition `4` of `4`. -/
def p4 : Nat.Partition 4 := partOfList 4 [4] (by simp) rfl
@[simp] theorem p4_parts : p4.parts = {4} := by rfl
@[simp] theorem sortedParts_p4 : sortedParts p4 = [4] := sortedParts_partOfList _ _ _ (by decide)

/-- Partition `3 + 1` of `4`. -/
def p31 : Nat.Partition 4 := partOfList 4 [3, 1] (by simp) rfl
@[simp] theorem p31_parts : p31.parts = {3, 1} := by rfl
@[simp] theorem sortedParts_p31 : sortedParts p31 = [3, 1] :=
  sortedParts_partOfList _ _ _ (by decide)

/-- Partition `2 + 2` of `4`. -/
def p22 : Nat.Partition 4 := partOfList 4 [2, 2] (by simp) rfl
@[simp] theorem p22_parts : p22.parts = {2, 2} := by rfl
@[simp] theorem sortedParts_p22 : sortedParts p22 = [2, 2] :=
  sortedParts_partOfList _ _ _ (by decide)

/-- Partition `2 + 1 + 1` of `4`. -/
def p211 : Nat.Partition 4 := partOfList 4 [2, 1, 1] (by simp) rfl
@[simp] theorem p211_parts : p211.parts = {2, 1, 1} := by rfl
@[simp] theorem sortedParts_p211 : sortedParts p211 = [2, 1, 1] :=
  sortedParts_partOfList _ _ _ (by decide)

/-- Partition `1 + 1 + 1 + 1` of `4`. -/
def p1111 : Nat.Partition 4 := partOfList 4 [1, 1, 1, 1] (by simp) rfl
@[simp] theorem p1111_parts : p1111.parts = {1, 1, 1, 1} := by rfl
@[simp] theorem sortedParts_p1111 : sortedParts p1111 = [1, 1, 1, 1] :=
  sortedParts_partOfList _ _ _ (by decide)

/-- Partition `5` of `5`. -/
def p5 : Nat.Partition 5 := partOfList 5 [5] (by simp) rfl
@[simp] theorem p5_parts : p5.parts = {5} := by rfl
@[simp] theorem sortedParts_p5 : sortedParts p5 = [5] := sortedParts_partOfList _ _ _ (by decide)

/-- Partition `4 + 1` of `5`. -/
def p41 : Nat.Partition 5 := partOfList 5 [4, 1] (by simp) rfl
@[simp] theorem p41_parts : p41.parts = {4, 1} := by rfl
@[simp] theorem sortedParts_p41 : sortedParts p41 = [4, 1] :=
  sortedParts_partOfList _ _ _ (by decide)

/-- Partition `3 + 2` of `5`. -/
def p32 : Nat.Partition 5 := partOfList 5 [3, 2] (by simp) rfl
@[simp] theorem p32_parts : p32.parts = {3, 2} := by rfl
@[simp] theorem sortedParts_p32 : sortedParts p32 = [3, 2] :=
  sortedParts_partOfList _ _ _ (by decide)

/-- Partition `3 + 1 + 1` of `5`. -/
def p311 : Nat.Partition 5 := partOfList 5 [3, 1, 1] (by simp) rfl
@[simp] theorem p311_parts : p311.parts = {3, 1, 1} := by rfl
@[simp] theorem sortedParts_p311 : sortedParts p311 = [3, 1, 1] :=
  sortedParts_partOfList _ _ _ (by decide)

/-- Partition `2 + 2 + 1` of `5`. -/
def p221 : Nat.Partition 5 := partOfList 5 [2, 2, 1] (by simp) rfl
@[simp] theorem p221_parts : p221.parts = {2, 2, 1} := by rfl
@[simp] theorem sortedParts_p221 : sortedParts p221 = [2, 2, 1] :=
  sortedParts_partOfList _ _ _ (by decide)

/-- Partition `2 + 1 + 1 + 1` of `5`. -/
def p2111 : Nat.Partition 5 := partOfList 5 [2, 1, 1, 1] (by simp) rfl
@[simp] theorem p2111_parts : p2111.parts = {2, 1, 1, 1} := by rfl
@[simp] theorem sortedParts_p2111 : sortedParts p2111 = [2, 1, 1, 1] :=
  sortedParts_partOfList _ _ _ (by decide)

/-- Partition `1 + 1 + 1 + 1 + 1` of `5`. -/
def p11111 : Nat.Partition 5 := partOfList 5 [1, 1, 1, 1, 1] (by simp) rfl
@[simp] theorem p11111_parts : p11111.parts = {1, 1, 1, 1, 1} := by rfl
@[simp] theorem sortedParts_p11111 : sortedParts p11111 = [1, 1, 1, 1, 1] :=
  sortedParts_partOfList _ _ _ (by decide)

/-- Partition `6` of `6`. -/
def p6 : Nat.Partition 6 := partOfList 6 [6] (by simp) rfl
@[simp] theorem p6_parts : p6.parts = {6} := by rfl
@[simp] theorem sortedParts_p6 : sortedParts p6 = [6] := sortedParts_partOfList _ _ _ (by decide)

/-- Partition `5 + 1` of `6`. -/
def p51 : Nat.Partition 6 := partOfList 6 [5, 1] (by simp) rfl
@[simp] theorem p51_parts : p51.parts = {5, 1} := by rfl
@[simp] theorem sortedParts_p51 : sortedParts p51 = [5, 1] :=
  sortedParts_partOfList _ _ _ (by decide)

/-- Partition `4 + 2` of `6`. -/
def p42 : Nat.Partition 6 := partOfList 6 [4, 2] (by simp) rfl
@[simp] theorem p42_parts : p42.parts = {4, 2} := by rfl
@[simp] theorem sortedParts_p42 : sortedParts p42 = [4, 2] :=
  sortedParts_partOfList _ _ _ (by decide)

/-- Partition `3 + 3` of `6`. -/
def p33 : Nat.Partition 6 := partOfList 6 [3, 3] (by simp) rfl
@[simp] theorem p33_parts : p33.parts = {3, 3} := by rfl
@[simp] theorem sortedParts_p33 : sortedParts p33 = [3, 3] :=
  sortedParts_partOfList _ _ _ (by decide)

/-- Partition `4 + 1 + 1` of `6`. -/
def p411 : Nat.Partition 6 := partOfList 6 [4, 1, 1] (by simp) rfl
@[simp] theorem p411_parts : p411.parts = {4, 1, 1} := by rfl
@[simp] theorem sortedParts_p411 : sortedParts p411 = [4, 1, 1] :=
  sortedParts_partOfList _ _ _ (by decide)

/-- Partition `3 + 2 + 1` of `6`. -/
def p321 : Nat.Partition 6 := partOfList 6 [3, 2, 1] (by simp) rfl
@[simp] theorem p321_parts : p321.parts = {3, 2, 1} := by rfl
@[simp] theorem sortedParts_p321 : sortedParts p321 = [3, 2, 1] :=
  sortedParts_partOfList _ _ _ (by decide)

/-- Partition `2 + 2 + 2` of `6`. -/
def p222 : Nat.Partition 6 := partOfList 6 [2, 2, 2] (by simp) rfl
@[simp] theorem p222_parts : p222.parts = {2, 2, 2} := by rfl
@[simp] theorem sortedParts_p222 : sortedParts p222 = [2, 2, 2] :=
  sortedParts_partOfList _ _ _ (by decide)

/-- Partition `3 + 1 + 1 + 1` of `6`. -/
def p3111 : Nat.Partition 6 := partOfList 6 [3, 1, 1, 1] (by simp) rfl
@[simp] theorem p3111_parts : p3111.parts = {3, 1, 1, 1} := by rfl
@[simp] theorem sortedParts_p3111 : sortedParts p3111 = [3, 1, 1, 1] :=
  sortedParts_partOfList _ _ _ (by decide)

/-- Partition `2 + 2 + 1 + 1` of `6`. -/
def p2211 : Nat.Partition 6 := partOfList 6 [2, 2, 1, 1] (by simp) rfl
@[simp] theorem p2211_parts : p2211.parts = {2, 2, 1, 1} := by rfl
@[simp] theorem sortedParts_p2211 : sortedParts p2211 = [2, 2, 1, 1] :=
  sortedParts_partOfList _ _ _ (by decide)

/-- Partition `2 + 1 + 1 + 1 + 1` of `6`. -/
def p21111 : Nat.Partition 6 := partOfList 6 [2, 1, 1, 1, 1] (by simp) rfl
@[simp] theorem p21111_parts : p21111.parts = {2, 1, 1, 1, 1} := by rfl
@[simp] theorem sortedParts_p21111 : sortedParts p21111 = [2, 1, 1, 1, 1] :=
  sortedParts_partOfList _ _ _ (by decide)

/-- Partition `1 + 1 + 1 + 1 + 1 + 1` of `6`. -/
def p111111 : Nat.Partition 6 := partOfList 6 [1, 1, 1, 1, 1, 1] (by simp) rfl
@[simp] theorem p111111_parts : p111111.parts = {1, 1, 1, 1, 1, 1} := by rfl
@[simp] theorem sortedParts_p111111 : sortedParts p111111 = [1, 1, 1, 1, 1, 1] :=
  sortedParts_partOfList _ _ _ (by decide)

/-- Partition `5 + 3 + 3` of `11`. -/
def p533 : Nat.Partition 11 := partOfList 11 [5, 3, 3] (by simp) rfl
@[simp] theorem p533_parts : p533.parts = {5, 3, 3} := by rfl
@[simp] theorem sortedParts_p533 : sortedParts p533 = [5, 3, 3] :=
  sortedParts_partOfList _ _ _ (by decide)

/-- Partition `4 + 4 + 2 + 1` of `11`. -/
def p4421 : Nat.Partition 11 := partOfList 11 [4, 4, 2, 1] (by simp) rfl
@[simp] theorem p4421_parts : p4421.parts = {4, 4, 2, 1} := by rfl
@[simp] theorem sortedParts_p4421 : sortedParts p4421 = [4, 4, 2, 1] :=
  sortedParts_partOfList _ _ _ (by decide)

end NamedPartitions

/-! ### Hasse diagrams, genus-4 remarks, genus-6 separation, and summary -/

section DiagramsAndErrata

/-- All covering arrows of the partial-partition Hasse diagrams for `g = 3, 4, 5` are valid under
`≤_{pp}` and `≤_{ft}`. -/
theorem fig_genus345_edges :
    (PartialPartitionLe p3 p21 ∧ FinalTypeLe p3 p21 ∧
     PartialPartitionLe p21 p111 ∧ FinalTypeLe p21 p111) ∧
    (PartialPartitionLe p4 p31 ∧ PartialPartitionLe p4 p22 ∧
     PartialPartitionLe p31 p211 ∧ PartialPartitionLe p22 p211 ∧
     PartialPartitionLe p211 p1111) ∧
    (PartialPartitionLe p5 p41 ∧ PartialPartitionLe p5 p32 ∧
     PartialPartitionLe p41 p311 ∧ PartialPartitionLe p41 p221 ∧
     PartialPartitionLe p32 p311 ∧ PartialPartitionLe p32 p221 ∧
     PartialPartitionLe p311 p2111 ∧ PartialPartitionLe p221 p2111 ∧
     PartialPartitionLe p2111 p11111) := by
  refine ⟨⟨?_, finalTypeLe_of_partialPartitionLe ?_, ?_, finalTypeLe_of_partialPartitionLe ?_⟩,
    ⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · exact partialPartitionLe_of_mergeTwo (a := 2) (b := 1) (r := 0) (by decide) (by decide)
  · exact partialPartitionLe_of_mergeTwo (a := 2) (b := 1) (r := 0) (by decide) (by decide)
  · exact partialPartitionLe_of_mergeTwo (a := 1) (b := 1) (r := {1}) (by decide) (by decide)
  · exact partialPartitionLe_of_mergeTwo (a := 1) (b := 1) (r := {1}) (by decide) (by decide)
  · exact partialPartitionLe_of_mergeTwo (a := 3) (b := 1) (r := 0) (by decide) (by decide)
  · exact partialPartitionLe_of_mergeTwo (a := 2) (b := 2) (r := 0) (by decide) (by decide)
  · exact partialPartitionLe_of_mergeTwo (a := 2) (b := 1) (r := {1}) (by decide) (by decide)
  · exact partialPartitionLe_of_mergeTwo (a := 1) (b := 1) (r := {2}) (by decide) (by decide)
  · exact partialPartitionLe_of_mergeTwo (a := 1) (b := 1) (r := {1, 1}) (by decide) (by decide)
  · exact partialPartitionLe_of_mergeTwo (a := 4) (b := 1) (r := 0) (by decide) (by decide)
  · exact partialPartitionLe_of_mergeTwo (a := 3) (b := 2) (r := 0) (by decide) (by decide)
  · exact partialPartitionLe_of_mergeTwo (a := 3) (b := 1) (r := {1}) (by decide) (by decide)
  · exact partialPartitionLe_of_mergeTwo (a := 2) (b := 2) (r := {1}) (by decide) (by decide)
  · exact partialPartitionLe_of_mergeTwo (a := 1) (b := 1) (r := {3}) (by decide) (by decide)
  · exact partialPartitionLe_of_mergeTwo (a := 2) (b := 1) (r := {2}) (by decide) (by decide)
  · exact partialPartitionLe_of_mergeTwo (a := 2) (b := 1) (r := {1, 1}) (by decide) (by decide)
  · exact partialPartitionLe_of_mergeTwo (a := 1) (b := 1) (r := {2, 1}) (by decide) (by decide)
  · exact partialPartitionLe_of_mergeTwo (a := 1) (b := 1) (r := {1, 1, 1})
      (by decide) (by decide)

private theorem p33_finalTypeLe_p222 : FinalTypeLe p33 p222 := by
  rw [finalTypeLe_iff_maxFinalType_le, FinalType.le_iff_forall_le_g]
  have h33_3 : maxFinalType p33 3 = 0 := by
    have h := maxFinalType_drop_sum p33 (j := 1) (by simp)
    simpa using h
  have h33_add : ∀ t ≤ 3, maxFinalType p33 (3 + t) = t := fun t ht ↦ by
    have ht' : t ≤ (sortedParts p33)[1 - 1]'(by simp) := by
      simp only [sortedParts_p33]; simpa using ht
    have h := maxFinalType_drop_sum_add p33 (j := 1) (t := t) le_rfl (by simp) ht'
    simpa [Nat.min_eq_left ht] using h
  have h222_2 : maxFinalType p222 2 = 0 := by
    have h := maxFinalType_drop_sum p222 (j := 2) (by simp)
    simpa using h
  have h222_2add : ∀ t ≤ 2, maxFinalType p222 (2 + t) = t := fun t ht ↦ by
    have ht' : t ≤ (sortedParts p222)[2 - 1]'(by simp) := by
      simp only [sortedParts_p222]; simpa using ht
    have h := maxFinalType_drop_sum_add p222 (j := 2) (t := t) (by omega) (by simp) ht'
    simpa [Nat.min_eq_left ht] using h
  have h222_4add : ∀ t ≤ 2, maxFinalType p222 (4 + t) = 2 + t := fun t ht ↦ by
    have ht' : t ≤ (sortedParts p222)[1 - 1]'(by simp) := by
      simp only [sortedParts_p222]; simpa using ht
    have h := maxFinalType_drop_sum_add p222 (j := 1) (t := t) le_rfl (by simp) ht'
    simpa [Nat.min_eq_left ht] using h
  have hle4 : maxFinalType p33 4 ≤ maxFinalType p222 4 := by
    have h1 : maxFinalType p33 4 = 1 := h33_add 1 (by omega)
    have h2 : maxFinalType p222 4 = 2 := h222_2add 2 le_rfl
    omega
  have hle5 : maxFinalType p33 5 ≤ maxFinalType p222 5 := by
    have h1 : maxFinalType p33 5 = 2 := h33_add 2 (by omega)
    have h2 : maxFinalType p222 5 = 3 := h222_4add 1 (by omega)
    omega
  have hle6 : maxFinalType p33 6 ≤ maxFinalType p222 6 := by
    have h1 : maxFinalType p33 6 = 3 := h33_add 3 le_rfl
    have h2 : maxFinalType p222 6 = 4 := h222_4add 2 le_rfl
    omega
  intro i hi
  rcases i with _ | _ | _ | _ | _ | _ | _ | i
  · simp
  · exact ((maxFinalType p33).mono (by omega : 1 ≤ 3)).trans (by rw [h33_3]; exact Nat.zero_le _)
  · exact ((maxFinalType p33).mono (by omega : 2 ≤ 3)).trans (by rw [h33_3]; exact Nat.zero_le _)
  · rw [h33_3]; exact Nat.zero_le _
  · exact hle4
  · exact hle5
  · exact hle6
  · omega

/-- At `g = 4`, `22 ≤_{do} 31` and `22 ≤_{do'} 31` hold while `22` and `31` are incomparable under
`≤_{ft}` and `≤_{pp}`; moreover `4 ≤_{do} 31`, `31 ≤_{do'} 4`, and `4 ≰_{do'} 31`. -/
theorem remark_do_genus4 :
    RightDominanceLe p22 p31 ∧ LeftDominanceLe p22 p31 ∧
    ¬ FinalTypeLe p22 p31 ∧ ¬ FinalTypeLe p31 p22 ∧
    ¬ PartialPartitionLe p22 p31 ∧ ¬ PartialPartitionLe p31 p22 ∧
    RightDominanceLe p4 p31 ∧ LeftDominanceLe p31 p4 ∧ ¬ LeftDominanceLe p4 p31 := by
  have hne : p22 ≠ p31 := by
    intro h; have h' := congrArg sortedParts h; simp at h'
  have hcard : p22.parts.card = p31.parts.card := by
    rw [← sortedParts_length, ← sortedParts_length]; simp
  refine ⟨?_, ?_, (not_finalTypeLe_of_card_parts_eq hne hcard).1,
    (not_finalTypeLe_of_card_parts_eq hne hcard).2, ?_, ?_, ?_, ?_, ?_⟩
  · rw [rightDominanceLe_iff_forall_fin, sortedParts_p22, sortedParts_p31]; decide
  · rw [leftDominanceLe_iff_forall_fin, sortedParts_p22, sortedParts_p31]; decide
  · exact mt finalTypeLe_of_partialPartitionLe (not_finalTypeLe_of_card_parts_eq hne hcard).1
  · exact mt finalTypeLe_of_partialPartitionLe (not_finalTypeLe_of_card_parts_eq hne hcard).2
  · rw [rightDominanceLe_iff_forall_fin, sortedParts_p4, sortedParts_p31]; decide
  · rw [leftDominanceLe_iff_forall_fin, sortedParts_p31, sortedParts_p4]; decide
  · rw [leftDominanceLe_iff_forall_fin, sortedParts_p4, sortedParts_p31]; decide

/-- Minimal separation at `g = 6`: `33 ≤_{ft} 222` holds (each admits a unique realizing final
type), whereas `33 ≰_{pp} 222`. -/
theorem exmp_genus6_p33_p222 :
    FinalTypeLe p33 p222 ∧ ¬ PartialPartitionLe p33 p222 ∧
    (∀ ν : FinalType 6, HasPartitionWith 6 0 p33 ν → ν = maxFinalType p33) ∧
    (∀ ν : FinalType 6, HasPartitionWith 6 0 p222 ν → ν = maxFinalType p222) := by
  classical
  refine ⟨p33_finalTypeLe_p222, ?_, fun ν hν ↦ ?_, fun ν hν ↦ ?_⟩
  · rw [partialPartitionLe_iff_exists_fiber]; rintro ⟨f, hf⟩
    have h0 := hf ⟨0, by simp⟩
    have h1 : (sortedParts p33)[0]'(by simp) = 3 := by simp
    have h2 : ∀ j : Fin (sortedParts p222).length, (sortedParts p222)[j.val] = 2 := fun j ↦ by
      rcases j with ⟨j, hj⟩
      simp only [sortedParts_p222, List.length_cons, List.length_nil] at hj
      rcases j with _ | _ | _ | _ <;> simp; omega
    rw [h1] at h0
    have hsum : ∑ j ∈ Finset.univ.filter (f · = ⟨0, by simp⟩), (sortedParts p222)[j.val] =
        (Finset.univ.filter (f · = ⟨0, by simp⟩)).card * 2 := by
      calc ∑ j ∈ _, (sortedParts p222)[j.val] = ∑ _ ∈ _, 2 :=
            Finset.sum_congr rfl fun j _ ↦ h2 j
        _ = _ := by simp [Finset.sum_const, smul_eq_mul]
    rw [hsum] at h0; omega
  · have hcard : #{ν : FinalType 6 | HasPartitionWith 6 0 p33 ν} = 1 := by
      rw [card_hasPartitionWith (g := 6) (f := 0) (Nat.zero_le 6) p33, sortedParts_p33,
        prodAdjChoose_cons_cons, prodAdjChoose_singleton]; simp
    obtain ⟨ν₀, hν₀⟩ := Finset.card_eq_one.mp hcard
    have h1 : ν ∈ Finset.univ.filter (HasPartitionWith 6 0 p33) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hν⟩
    have h2 : maxFinalType p33 ∈ Finset.univ.filter (HasPartitionWith 6 0 p33) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hasPartitionWith_maxFinalType p33⟩
    rw [hν₀, Finset.mem_singleton] at h1 h2; exact h1.trans h2.symm
  · have hcard : #{ν : FinalType 6 | HasPartitionWith 6 0 p222 ν} = 1 := by
      rw [card_hasPartitionWith (g := 6) (f := 0) (Nat.zero_le 6) p222, sortedParts_p222,
        prodAdjChoose_cons_cons, prodAdjChoose_cons_cons, prodAdjChoose_singleton]; simp
    obtain ⟨ν₀, hν₀⟩ := Finset.card_eq_one.mp hcard
    have h1 : ν ∈ Finset.univ.filter (HasPartitionWith 6 0 p222) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hν⟩
    have h2 : maxFinalType p222 ∈ Finset.univ.filter (HasPartitionWith 6 0 p222) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hasPartitionWith_maxFinalType p222⟩
    rw [hν₀, Finset.mem_singleton] at h1 h2; exact h1.trans h2.symm

/-- Covering relations for `g = 6`: all 16 solid arrows and the additional relation `42 → 321`
satisfy `≤_{pp}` (hence `≤_{ft}`), `33 → 222` satisfies `FinalTypeLe` only, and `51 ≰_{ft} 222`.
-/
theorem fig_genus6_edges :
    (PartialPartitionLe p6 p51 ∧ PartialPartitionLe p6 p42 ∧ PartialPartitionLe p6 p33 ∧
     PartialPartitionLe p51 p411 ∧ PartialPartitionLe p51 p321 ∧
     PartialPartitionLe p42 p411 ∧ PartialPartitionLe p42 p222 ∧
     PartialPartitionLe p42 p321 ∧ PartialPartitionLe p33 p321 ∧
     PartialPartitionLe p411 p3111 ∧ PartialPartitionLe p411 p2211 ∧
     PartialPartitionLe p321 p3111 ∧ PartialPartitionLe p321 p2211 ∧
     PartialPartitionLe p222 p2211 ∧ PartialPartitionLe p3111 p21111 ∧
     PartialPartitionLe p2211 p21111 ∧ PartialPartitionLe p21111 p111111) ∧
    (FinalTypeLe p33 p222 ∧ ¬ PartialPartitionLe p33 p222 ∧ ¬ FinalTypeLe p51 p222) := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
    ⟨p33_finalTypeLe_p222, exmp_genus6_p33_p222.2.1, fun hft ↦ ?_⟩⟩
  · exact partialPartitionLe_of_mergeTwo (a := 5) (b := 1) (r := 0) (by decide) (by decide)
  · exact partialPartitionLe_of_mergeTwo (a := 4) (b := 2) (r := 0) (by decide) (by decide)
  · exact partialPartitionLe_of_mergeTwo (a := 3) (b := 3) (r := 0) (by decide) (by decide)
  · exact partialPartitionLe_of_mergeTwo (a := 4) (b := 1) (r := {1}) (by decide) (by decide)
  · exact partialPartitionLe_of_mergeTwo (a := 3) (b := 2) (r := {1}) (by decide) (by decide)
  · exact partialPartitionLe_of_mergeTwo (a := 1) (b := 1) (r := {4}) (by decide) (by decide)
  · exact partialPartitionLe_of_mergeTwo (a := 2) (b := 2) (r := {2}) (by decide) (by decide)
  · exact partialPartitionLe_of_mergeTwo (a := 3) (b := 1) (r := {2}) (by decide) (by decide)
  · exact partialPartitionLe_of_mergeTwo (a := 2) (b := 1) (r := {3}) (by decide) (by decide)
  · exact partialPartitionLe_of_mergeTwo (a := 3) (b := 1) (r := {1, 1}) (by decide) (by decide)
  · exact partialPartitionLe_of_mergeTwo (a := 2) (b := 2) (r := {1, 1}) (by decide) (by decide)
  · exact partialPartitionLe_of_mergeTwo (a := 1) (b := 1) (r := {3, 1}) (by decide) (by decide)
  · exact partialPartitionLe_of_mergeTwo (a := 2) (b := 1) (r := {2, 1}) (by decide) (by decide)
  · exact partialPartitionLe_of_mergeTwo (a := 1) (b := 1) (r := {2, 2}) (by decide) (by decide)
  · exact partialPartitionLe_of_mergeTwo (a := 2) (b := 1) (r := {1, 1, 1}) (by decide) (by decide)
  · exact partialPartitionLe_of_mergeTwo (a := 1) (b := 1) (r := {2, 1, 1}) (by decide) (by decide)
  · exact partialPartitionLe_of_mergeTwo (a := 1) (b := 1) (r := {1, 1, 1, 1})
      (by decide) (by decide)
  · rw [finalTypeLe_iff_maxFinalType_le] at hft
    have h2 : maxFinalType p51 2 ≤ maxFinalType p222 2 := hft 2
    have h51_2 : maxFinalType p51 2 = 1 := by
      have h1 : 1 ≤ (sortedParts p51)[1 - 1]'(by simp) := by
        simp only [sortedParts_p51]; decide
      have h := maxFinalType_drop_sum_add p51 (j := 1) (t := 1) le_rfl (by simp) h1
      simpa using h
    have h222_2 : maxFinalType p222 2 = 0 := by
      have h := maxFinalType_drop_sum p222 (j := 2) (by simp)
      simpa using h
    rw [h51_2, h222_2] at h2; omega

/-- Summary of the three partition orders: `δ ≤_{pp} δ' → δ ≤_{ft} δ' → δ ≤_{do} δ'`, and
neither implication reverses in general. -/
theorem summary_partition_orders :
    (∀ {g : ℕ} (δ δ' : g.Partition), PartialPartitionLe δ δ' → FinalTypeLe δ δ') ∧
    (∀ {g : ℕ} (δ δ' : g.Partition), FinalTypeLe δ δ' → RightDominanceLe δ δ') ∧
    (∃ (g : ℕ) (δ δ' : g.Partition), FinalTypeLe δ δ' ∧ ¬ PartialPartitionLe δ δ') ∧
    (∃ (g : ℕ) (δ δ' : g.Partition), RightDominanceLe δ δ' ∧ ¬ FinalTypeLe δ δ') :=
  ⟨fun _ _ ↦ finalTypeLe_of_partialPartitionLe,
   fun _ _ h ↦ (card_parts_le_and_rightDominanceLe_of_finalTypeLe h).2,
   ⟨6, p33, p222, exmp_genus6_p33_p222.1, exmp_genus6_p33_p222.2.1⟩,
   ⟨4, p22, p31, remark_do_genus4.1, remark_do_genus4.2.2.1⟩⟩

/-- Witness showing that `δ ≤_{ft} δ'` does not imply `δ' ≤_{do} δ`: at `g = 3`, `δ = 3` and
`δ' = 21` satisfy `δ ≤_{ft} δ'` and `δ ≤_{do} δ'`, whereas `δ' ≤_{do} δ` fails. -/
theorem exists_finalTypeLe_not_reverse_rightDominanceLe :
    FinalTypeLe p3 p21 ∧ RightDominanceLe p3 p21 ∧ ¬ RightDominanceLe p21 p3 := by
  refine ⟨fig_genus345_edges.1.2.1, ?_, ?_⟩
  · rw [rightDominanceLe_iff_forall_fin, sortedParts_p3, sortedParts_p21]; decide
  · rw [rightDominanceLe_iff_forall_fin, sortedParts_p21, sortedParts_p3]; decide

/-- At `g = 6`, `42 ≤_{pp} 321` and `42 ≤_{ft} 321` hold, witnessing the arrow `42 → 321`
omitted in the `g = 6` Hasse diagram. -/
theorem p42_finalTypeLe_p321 : PartialPartitionLe p42 p321 ∧ FinalTypeLe p42 p321 :=
  ⟨fig_genus6_edges.1.2.2.2.2.2.2.2.1,
    finalTypeLe_of_partialPartitionLe fig_genus6_edges.1.2.2.2.2.2.2.2.1⟩

/-- Witness at `g = 2`, `δ = 2`, `h = 2`, `f = 2` showing that pairs `(ν, ν')` realizing `2` and
`222` exist and satisfy `ν'(f + i) ≠ f + ν(i)` at `i = 1` for every such pair. -/
theorem exists_extension_shift_ne :
    (∃ (ν : FinalType 2) (ν' : FinalType 6),
      HasPartitionWith 2 0 (partOfList 2 [2] (by simp) rfl) ν ∧
      HasPartitionWith 6 0
        (extendPartition (partOfList 2 [2] (by simp) rfl) 2 2 (by omega) (by omega)) ν' ∧
      ν' (2 + 1) ≠ 2 + ν 1) ∧
    ∀ (ν : FinalType 2) (ν' : FinalType 6),
      HasPartitionWith 2 0 (partOfList 2 [2] (by simp) rfl) ν →
      HasPartitionWith 6 0
        (extendPartition (partOfList 2 [2] (by simp) rfl) 2 2 (by omega) (by omega)) ν' →
      ν' (2 + 1) ≠ 2 + ν 1 := by
  have hall : ∀ (ν : FinalType 2) (ν' : FinalType 6),
      HasPartitionWith 2 0 (partOfList 2 [2] (by simp) rfl) ν →
      HasPartitionWith 6 0
        (extendPartition (partOfList 2 [2] (by simp) rfl) 2 2 (by omega) (by omega)) ν' →
      ν' (2 + 1) ≠ 2 + ν 1 := by
    intro ν ν' _ hν' heq
    set δ : Nat.Partition 2 := partOfList 2 [2] (by simp) rfl
    set δext : Nat.Partition 6 := extendPartition δ 2 2 (by omega) (by omega)
    have hs0 : sortedParts δ = [2] := sortedParts_partOfList _ _ _ (by decide)
    have hsort : sortedParts δext = [2, 2, 2] := by
      rw [sortedParts_extendPartition δ (by omega) (by omega) le_rfl
        (fun x hx ↦ by rw [hs0] at hx; simp at hx; omega)
        (fun x hx ↦ by rw [hs0] at hx; simp at hx; omega), hs0]
      rfl
    have h2 := ((hasPartitionWith_iff (Nat.zero_le 6) δext ν').mp hν').2
    have hchk : ν' 2 = 0 := by
      have h2j := h2 ⟨2, by simp [hsort]⟩
      simpa [hsort] using h2j
    have hadd := ν'.apply_add_le 2 1
    have h3 : ν' 3 = 2 + ν 1 := heq
    omega
  refine ⟨⟨maxFinalType _, maxFinalType _, hasPartitionWith_maxFinalType _,
    hasPartitionWith_maxFinalType _, hall _ _ (hasPartitionWith_maxFinalType _)
      (hasPartitionWith_maxFinalType _)⟩, hall⟩

/-- Witness at `g = 11` (`δ = [5, 3, 3]`, `δ' = [4, 4, 2, 1]`) satisfying all suffix-sum
inequalities of the adjacent-length proposition together with `δ₃ = δ'₃ + 1` and `δ'₄ = 1`, yet
violating `δ₁ ≤ δ'₁` (and `δ ≤_{ft} δ'`). -/
theorem exists_bounds_last_succ_not_part_le :
    (∀ j < 3, ((sortedParts p4421).drop (j + 1)).sum ≤ ((sortedParts p533).drop j).sum ∧
      ((sortedParts p533).drop j).sum ≤ ((sortedParts p4421).drop j).sum) ∧
    (sortedParts p533)[2]'(by simp) = (sortedParts p4421)[2]'(by simp) + 1 ∧
    (sortedParts p4421)[3]'(by simp) = 1 ∧
    (sortedParts p4421)[0]'(by simp) < (sortedParts p533)[0]'(by simp) ∧
    ¬ FinalTypeLe p533 p4421 := by
  refine ⟨fun j hj ↦ ?_, by simp, by simp, by simp, ?_⟩
  · rcases j with _ | _ | _ | _ <;> simp
  · intro hft
    have hpp := (finalTypeLe_iff_partialPartitionLe_of_last_eq_one (g := 11) (by omega)
      (by simp) (by simp) (by simp)
      (by rw [List.getLast_eq_getElem]; simp)).mp hft
    rw [partialPartitionLe_iff_exists_fiber] at hpp
    rcases hpp with ⟨f, hf⟩
    have hfour_le : ∀ (k : Fin (sortedParts p4421).length),
        (sortedParts p4421)[k.val] = 4 → (f k).val = 0 := by
      intro k hk
      have hsum := hf (f k)
      have hsingle : (sortedParts p4421)[k.val] ≤
          ∑ j ∈ Finset.univ.filter (f · = f k), (sortedParts p4421)[j.val] :=
        Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
          (Finset.mem_filter.mpr ⟨Finset.mem_univ k, rfl⟩)
      have hle : 4 ≤ (sortedParts p533)[(f k).val] := by omega
      rcases hv : (f k).val with _ | n
      · rfl
      · have hlen : n + 1 < (sortedParts p533).length := hv ▸ (f k).isLt
        have hle' : 4 ≤ (sortedParts p533)[n + 1]'hlen := by simp only [← hv, hle]
        simp only [sortedParts_p533, List.length_cons, List.length_nil] at hle' hlen
        rcases n with _ | _ | _ <;> first | (simp at hle'; done) | omega
    let j₀ : Fin (sortedParts p4421).length := ⟨0, by simp⟩
    let j₁ : Fin (sortedParts p4421).length := ⟨1, by simp⟩
    have hf0 : f j₀ = ⟨0, by simp⟩ := Fin.ext (hfour_le j₀ (by simp [j₀]))
    have hf1 : f j₁ = ⟨0, by simp⟩ := Fin.ext (hfour_le j₁ (by simp [j₁]))
    have h0 := hf ⟨0, by simp⟩
    have hpair : ({j₀, j₁} : Finset (Fin (sortedParts p4421).length)) ⊆
        Finset.univ.filter (f · = ⟨0, by simp⟩) := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf0⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf1⟩
    have hne : j₀ ≠ j₁ := by simp [j₀, j₁, Fin.ext_iff]
    have hsum_ge := Finset.sum_le_sum_of_subset
      (f := fun j : Fin (sortedParts p4421).length ↦ (sortedParts p4421)[j.val]) hpair
    rw [Finset.sum_pair hne, ← h0] at hsum_ge
    simp [j₀, j₁] at hsum_ge

end DiagramsAndErrata

end Papers.arxiv_2601_17401
