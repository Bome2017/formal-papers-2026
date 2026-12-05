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

public import PaperLib.NumberTheory.Diophantine.KBonacci.Basic
public import Mathlib.Order.Interval.Finset.Nat
public import Papers.arxiv_2601_17401.FinalTypes

/-!
# Final Type Counts, $n$-nacci Numbers, and Partition Identities

This module formalizes Sections 1 and 3 of Dušan Dragutinović, *An identity relating $n$-nacci
numbers, partitions, and products of binomial coefficients* (`arXiv:2601.17401`).

For `n ≥ 1` and `g ≥ 1`, `finalTypeCount n g` counts final types `ν : FinalType g` satisfying
`ν^[n] g = 0`, extended to `g : ℤ` via `finalTypeCountZ`. Padding the decreasingly sorted parts
of partitions of `g` having at most `n` parts with trailing zeros expresses `finalTypeCount n g`
as a sum of products of adjacent binomial coefficients over `nonincSumTuples n g`. Grouping these
tuples by their number of positive parts `s` and telescoping via Pascal's identity yields the
`n`-step recurrence for `finalTypeCountZ n g` and identifies `finalTypeCount n g` with the shifted
`n`-nacci number `Nat.kBonacci n (g + n - 1)`.

## Main declarations

* `Papers.arxiv_2601_17401.finalTypeCount` and `Papers.arxiv_2601_17401.finalTypeCountZ`:
  the count `#{ν : FinalType g | ν^[n] g = 0}` and its integer-indexed extension.
* `Papers.arxiv_2601_17401.nonincSumTuples` and `Papers.arxiv_2601_17401.tupleAdjChoose`:
  non-increasing `n`-tuples summing to `g` and their adjacent binomial product.
* `Papers.arxiv_2601_17401.finalTypeCount_eq_sum_nonincSumTuples`: expresses `finalTypeCount n g`
  as `∑ δ ∈ nonincSumTuples n g, tupleAdjChoose δ`.
* `Papers.arxiv_2601_17401.exactPartSum` and
  `Papers.arxiv_2601_17401.exactPartSum_recurrence`: sum over positive non-increasing `s`-tuples
  summing to `g` and its Pascal-telescoping recurrence.
* `Papers.arxiv_2601_17401.kBonacci_two_add_one`: Lucas's diagonal binomial-coefficient formula
  for `n = 2` (`Nat.kBonacci 2 (g + 1)`), derived via `Nat.kBonacci_two_eq_fib`.
* `Papers.arxiv_2601_17401.finalTypeCountZ_recurrence`,
  `Papers.arxiv_2601_17401.finalTypeCount_eq_kBonacci`, and
  `Papers.arxiv_2601_17401.kBonacci_add_sub_one_eq_sum_nonincSumTuples`: the recurrence for
  `finalTypeCountZ`, its identification with `Nat.kBonacci n (g + n - 1)`, and the main theorem.
* `Papers.arxiv_2601_17401.kBonacci_two_mul_sub_one` and
  `Papers.arxiv_2601_17401.sum_partition_prodAdjChoose_via_kBonacci`: specialization `n = g`
  recovering `2 ^ (g - 1)`.

## Source correspondence

* Section `sec:intro` (`eqn:fibo_iden`, `thm*`, `cor*`: `kBonacci_two_add_one`,
  `kBonacci_add_sub_one_eq_sum_nonincSumTuples`, `kBonacci_two_mul_sub_one`,
  `sum_partition_prodAdjChoose_via_kBonacci`).
* Section `sec:sec3` (`eqn:F_n(g)_definition`, `eqn:F_n(g)_definitioF_modified`:
  `finalTypeCount`, `finalTypeCountZ`, `finalTypeCount_one`, `finalTypeCount_self`).
* Lemma `lem:F_n(g)_defining_identity` and equation `eqn:F_n(g)_defining_identity`
  (`nonincSumTuples`, `tupleAdjChoose`, `finalTypeCount_eq_sum_nonincSumTuples`,
  `sum_nonincSumTuples_zero`).
* Subsection `subsection::nbonacci` reuses upstream `Nat.kBonacci` from
  `PaperLib.NumberTheory.KBonacci.Basic` (`Nat.kBonacci_eq_zero_of_lt`, `Nat.kBonacci_sub_one`,
  `Nat.kBonacci_eq_sum`, `Nat.kBonacci_one_left`, `Nat.kBonacci_two_eq_fib`, `Nat.tribonacci_def`).
* Equations `eqn:F_n(g)` and `eqn:M_s(g)` (`exactPartSum`, `finalTypeCountZ_eq_sum_exactPartSum`,
  `exactPartSum_recurrence`).
* Main theorem of Section 3 (`finalTypeCountZ_recurrence`, `finalTypeCount_eq_kBonacci`).

## Formalization Notes

None.
-/

public section

open PaperLib
open scoped Finset List

namespace Papers.arxiv_2601_17401

/-! ### Counts `F_n(g)` of final types vanishing after `n` iterates -/

/-- Number of final types `ν : FinalType g` satisfying `ν^[n] g = 0`. -/
def finalTypeCount (n g : ℕ) : ℕ :=
  #{ν : FinalType g | ν^[n] g = 0}

theorem finalTypeCount_def (n g : ℕ) :
    finalTypeCount n g = #{ν : FinalType g | ν^[n] g = 0} := by
  rfl

@[simp]
theorem finalTypeCount_zero_right (n : ℕ) : finalTypeCount n 0 = 1 := by
  have hsub :
      ({ν : FinalType 0 | ν^[n] 0 = 0} : Finset (FinalType 0)) = Finset.univ := by
    ext ν
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact Nat.eq_zero_of_le_zero (ν.iterate_le_self n 0)
  rw [finalTypeCount_def, hsub, Finset.card_univ, FinalType.card_finalType, pow_zero]

/-- Extension of `finalTypeCount n g` to `g : ℤ`, equal to `0` for `g < 0` and `1` for `g = 0`. -/
def finalTypeCountZ (n : ℕ) (g : ℤ) : ℕ :=
  if g < 0 then 0 else if g = 0 then 1 else finalTypeCount n g.toNat

theorem finalTypeCountZ_def (n : ℕ) (g : ℤ) :
    finalTypeCountZ n g =
      if g < 0 then 0 else if g = 0 then 1 else finalTypeCount n g.toNat := by
  rfl

@[simp]
theorem finalTypeCountZ_of_neg (n : ℕ) {g : ℤ} (hg : g < 0) : finalTypeCountZ n g = 0 := by
  simp [finalTypeCountZ_def, hg]

@[simp]
theorem finalTypeCountZ_zero (n : ℕ) : finalTypeCountZ n 0 = 1 := by
  simp [finalTypeCountZ_def]

@[simp]
theorem finalTypeCountZ_natCast (n g : ℕ) :
    finalTypeCountZ n (g : ℤ) = finalTypeCount n g := by
  rcases Nat.eq_zero_or_pos g with rfl | hg
  · simp
  · have hnonneg : ¬((g : ℤ) < 0) := Int.not_lt.mpr (Int.natCast_nonneg g)
    simp [finalTypeCountZ_def, hnonneg, hg.ne']

/-- For `1 ≤ g`, the zero sequence is the unique `ν : FinalType g` with `ν^[1] g = 0`, so
`finalTypeCount 1 g = 1`. -/
theorem finalTypeCount_one {g : ℕ} (hg : 1 ≤ g) : finalTypeCount 1 g = 1 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hg
  let ν₀ : FinalType (m + 1) :=
    ⟨EkedahlOort.superspecialSeq (m + 1), EkedahlOort.isElementarySeq_superspecialSeq (m + 1)⟩
  have hsub :
      ({ν : FinalType (m + 1) | ν^[1] (m + 1) = 0} : Finset (FinalType (m + 1))) = {ν₀} := by
    ext ν
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
      Function.iterate_one]
    constructor
    · intro hν
      apply FinalType.ext_le
      intro i hi
      have hνi : ν i = 0 := Nat.eq_zero_of_le_zero ((ν.mono hi).trans hν.le)
      have h0 : ν₀ i = 0 := by
        rw [FinalType.coe_apply]
        exact EkedahlOort.superspecialSeq_apply (m + 1) _
      rw [hνi, h0]
    · rintro rfl
      rw [FinalType.coe_apply]
      exact EkedahlOort.superspecialSeq_apply (m + 1) _
  rw [finalTypeCount_def, hsub, Finset.card_singleton]

/-- For `1 ≤ g`, `finalTypeCount g g = 2 ^ (g - 1)`. -/
theorem finalTypeCount_self {g : ℕ} (hg : 1 ≤ g) : finalTypeCount g g = 2 ^ (g - 1) := by
  have hsub :
      ({ν : FinalType g | ν^[g] g = 0} : Finset (FinalType g)) =
        ({ν : FinalType g | ν.fixedIndex = 0} : Finset (FinalType g)) := by
    ext ν
    simp [FinalType.fixedIndex_def]
  rw [finalTypeCount_def, hsub]
  exact FinalType.card_finalType_fixedIndex_eq_zero hg

/-! ### Non-increasing `n`-tuples summing to `g` and `tupleAdjChoose` -/

/-- Finite set of non-increasing tuples `δ : Fin n → ℕ` summing to `g`. -/
def nonincSumTuples (n g : ℕ) : Finset (Fin n → ℕ) :=
  (Fintype.piFinset fun _ : Fin n ↦ Finset.range (g + 1)).filter
    fun δ ↦ Antitone δ ∧ ∑ i : Fin n, δ i = g

/-- Explicit coordinatewise characterization of `nonincSumTuples n g`. -/
theorem mem_nonincSumTuples_iff {n g : ℕ} {δ : Fin n → ℕ} :
    δ ∈ nonincSumTuples n g ↔
      (∀ i j : Fin n, i ≤ j → δ j ≤ δ i) ∧ (∀ i : Fin n, δ i ≤ g) ∧ ∑ i : Fin n, δ i = g := by
  rw [nonincSumTuples, Finset.mem_filter, Fintype.mem_piFinset]
  simp only [Finset.mem_range, Nat.lt_succ_iff, Antitone]
  constructor
  · rintro ⟨hle, hant, hsum⟩
    exact ⟨fun i j hij ↦ hant hij, hle, hsum⟩
  · rintro ⟨hant, hle, hsum⟩
    exact ⟨hle, fun _ _ hij ↦ hant _ _ hij, hsum⟩

/-- Characterization of `nonincSumTuples n g` via `Antitone δ` and `∑ i, δ i = g`. -/
theorem mem_nonincSumTuples_iff_antitone {n g : ℕ} {δ : Fin n → ℕ} :
    δ ∈ nonincSumTuples n g ↔ Antitone δ ∧ ∑ i : Fin n, δ i = g := by
  rw [mem_nonincSumTuples_iff]
  refine ⟨fun ⟨hant, _, hsum⟩ ↦ ⟨hant, hsum⟩, fun ⟨hant, hsum⟩ ↦ ⟨hant, fun i ↦ ?_, hsum⟩⟩
  calc
    δ i ≤ ∑ j : Fin n, δ j := Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
    _ = g := hsum

/-- Product `∏ i : Fin (n - 1), (δ i).choose (δ (i + 1))` of adjacent binomial coefficients. -/
def tupleAdjChoose {n : ℕ} (δ : Fin n → ℕ) : ℕ :=
  ∏ i : Fin (n - 1), (δ ⟨i.val, by omega⟩).choose (δ ⟨i.val + 1, by omega⟩)

theorem tupleAdjChoose_def {n : ℕ} (δ : Fin n → ℕ) :
    tupleAdjChoose δ =
      ∏ i : Fin (n - 1), (δ ⟨i.val, by omega⟩).choose (δ ⟨i.val + 1, by omega⟩) := by
  rfl

/-- `tupleAdjChoose δ` agrees with `prodAdjChoose (List.ofFn δ)`. -/
theorem tupleAdjChoose_eq_prodAdjChoose {n : ℕ} (δ : Fin n → ℕ) :
    tupleAdjChoose δ = prodAdjChoose (List.ofFn δ) := by
  rw [tupleAdjChoose_def, prodAdjChoose_def, List.length_ofFn]
  refine Finset.prod_bij (fun i _ ↦ i.val) (fun i _ ↦ Finset.mem_range.mpr i.isLt)
    (fun _ _ _ _ h ↦ Fin.ext h) (fun b hb ↦ ⟨⟨b, Finset.mem_range.mp hb⟩, Finset.mem_univ _, rfl⟩)
    fun i _ ↦ ?_
  have hi1 : i.val < (List.ofFn δ).length := by simp; omega
  have hi2 : i.val + 1 < (List.ofFn δ).length := by simp; omega
  rw [List.getD_eq_getElem _ _ hi1, List.getD_eq_getElem _ _ hi2]
  simp

private def padListToTuple (n : ℕ) (l : List ℕ) : Fin n → ℕ :=
  fun i ↦ l.getD i.val 0

private theorem sum_range_getD (l : List ℕ) :
    ∑ i ∈ Finset.range l.length, l.getD i 0 = l.sum := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.length_cons, List.sum_cons, Finset.sum_range_succ']
    rw [List.getD_cons_zero]
    have hrest : ∑ x ∈ Finset.range t.length, (a :: t).getD (x + 1) 0 =
        ∑ x ∈ Finset.range t.length, t.getD x 0 :=
      Finset.sum_congr rfl fun x _ ↦ rfl
    rw [hrest, ih, add_comm]

private theorem sum_padListToTuple {n : ℕ} {l : List ℕ} (hl : l.length ≤ n) :
    ∑ i : Fin n, padListToTuple n l i = l.sum := by
  dsimp only [padListToTuple]
  rw [Fin.sum_univ_eq_sum_range (fun k ↦ l.getD k 0) n]
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hl
  rw [hk, Finset.sum_range_add]
  have hz : ∑ i ∈ Finset.range k, l.getD (l.length + i) 0 = 0 :=
    Finset.sum_eq_zero fun i _ ↦ List.getD_eq_default l 0 (by omega)
  rw [hz, add_zero, sum_range_getD]

private theorem tupleAdjChoose_padListToTuple {n : ℕ} {l : List ℕ} (hl : l.length ≤ n) :
    tupleAdjChoose (padListToTuple n l) = prodAdjChoose l := by
  rw [tupleAdjChoose_def, prodAdjChoose_def]
  rcases Nat.eq_zero_or_pos l.length with hlen0 | hlenpos
  · have hl_nil : l = [] := List.eq_nil_of_length_eq_zero hlen0
    subst hl_nil
    simp only [List.length_nil, Nat.zero_sub, Finset.range_zero, Finset.prod_empty]
    refine Finset.prod_eq_one fun i _ ↦ ?_
    simp [padListToTuple]
  · have hsub : l.length - 1 ≤ n - 1 := Nat.sub_le_sub_right hl 1
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hsub
    have hL : (∏ i : Fin (n - 1),
        (padListToTuple n l ⟨i.val, by omega⟩).choose
          (padListToTuple n l ⟨i.val + 1, by omega⟩)) =
        ∏ i ∈ Finset.range (n - 1),
          (l.getD i 0).choose (l.getD (i + 1) 0) :=
      Fin.prod_univ_eq_prod_range (fun i ↦ (l.getD i 0).choose (l.getD (i + 1) 0)) (n - 1)
    rw [hL, hk, Finset.prod_range_add]
    have htail :
        ∏ i ∈ Finset.range k,
          (l.getD (l.length - 1 + i) 0).choose (l.getD (l.length - 1 + i + 1) 0) = 1 := by
      refine Finset.prod_eq_one fun i _ ↦ ?_
      have hge : l.length ≤ l.length - 1 + i + 1 := by omega
      rw [List.getD_eq_default l 0 hge, Nat.choose_zero_right]
    rw [htail, mul_one]

private theorem list_eq_filter_ne_zero_append_replicate {l : List ℕ} (hl : l.Pairwise (· ≥ ·)) :
    l = l.filter (· ≠ 0) ++ List.replicate (l.count 0) 0 := by
  induction l with
  | nil => simp
  | cons a t ih =>
    rw [List.pairwise_cons] at hl
    rcases hl with ⟨ha_ge, ht⟩
    rcases Nat.eq_zero_or_pos a with rfl | ha_pos
    · have ht_all_zero : ∀ x ∈ t, x = 0 := fun x hx ↦ Nat.eq_zero_of_le_zero (ha_ge x hx)
      have ht_rep : t = List.replicate t.length 0 := List.eq_replicate_iff.mpr ⟨rfl, ht_all_zero⟩
      have hf_nil : (0 :: t).filter (· ≠ 0) = [] := by
        rw [List.filter_eq_nil_iff]
        intro x hx
        simp only [List.mem_cons] at hx
        rcases hx with rfl | hxt
        · simp
        · simp [ht_all_zero x hxt]
      have hcnt : (0 :: t).count 0 = t.length + 1 := by
        rw [List.count_cons_self]
        conv_lhs => rw [ht_rep]
        simp
      rw [hf_nil, List.nil_append, hcnt, List.replicate_succ]
      exact congrArg (0 :: ·) ht_rep
    · have ha_ne : a ≠ 0 := ha_pos.ne'
      have hcnt : (a :: t).count 0 = t.count 0 := by
        simp [ha_ne]
      rw [List.filter_cons_of_pos (by simp [ha_ne]), hcnt, List.cons_append]
      exact congrArg (a :: ·) (ih ht)

private theorem getD_append_replicate_zero (l : List ℕ) (k i : ℕ) :
    (l ++ List.replicate k 0).getD i 0 = l.getD i 0 := by
  rcases lt_or_ge i l.length with hil | hli
  · rw [List.getD_eq_getElem _ _ (Nat.lt_of_lt_of_le hil (by simp)),
      List.getD_eq_getElem _ _ hil, List.getElem_append_left hil]
  · rw [List.getD_eq_default l 0 hli]
    rcases lt_or_ge i (l.length + k) with hilt | hge
    · rw [List.getD_eq_getElem _ _ (by simp [hilt]), List.getElem_append_right hli,
        List.getElem_replicate]
    · rw [List.getD_eq_default _ 0 (by simp [hge])]

private theorem list_pairwise_ofFn_antitone {n : ℕ} {δ : Fin n → ℕ} (hδ : Antitone δ) :
    (List.ofFn δ).Pairwise (· ≥ ·) := by
  rw [List.pairwise_iff_getElem]
  intro i j hi hj hij
  simp only [List.length_ofFn] at hi hj
  simp only [List.getElem_ofFn]
  exact hδ (Fin.mk_le_mk.mpr hij.le)

private theorem sortedParts_ofSums_ofFn {n g : ℕ} {δ : Fin n → ℕ} (hδ : Antitone δ)
    (hsum : ∑ i : Fin n, δ i = g) :
    sortedParts (Nat.Partition.ofSums g (List.ofFn δ)
      (by rw [Multiset.sum_coe, List.sum_ofFn, hsum])) =
      (List.ofFn δ).filter (· ≠ 0) := by
  rw [sortedParts_def, Nat.Partition.ofSums_parts]
  have hfilt : (Multiset.filter (· ≠ 0) (List.ofFn δ : Multiset ℕ)) =
      (((List.ofFn δ).filter (· ≠ 0) : List ℕ) : Multiset ℕ) := by
    simp
  rw [hfilt, Multiset.coe_sort]
  have hp : ((List.ofFn δ).filter (· ≠ 0)).Pairwise (· ≥ ·) :=
    (list_pairwise_ofFn_antitone hδ).sublist List.filter_sublist
  exact List.mergeSort_eq_self (r := (· ≥ ·)) hp

private theorem antitone_padListToTuple {n : ℕ} {l : List ℕ} (hl : l.Pairwise (· ≥ ·)) :
    Antitone (padListToTuple n l) := by
  intro i j hij
  rcases lt_or_ge j.val l.length with hj | hj
  · have hi : i.val < l.length := Nat.lt_of_le_of_lt hij hj
    simp only [padListToTuple, List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hj]
    rcases eq_or_lt_of_le hij with heq | hlt
    · simp [heq]
    · exact List.Pairwise.rel_getElem_of_lt hi hj hl hlt
  · simp only [padListToTuple, List.getD_eq_default l 0 hj]
    exact Nat.zero_le _

private def partitionLeEquivNoninc (n g : ℕ) :
    {p : g.Partition // p.parts.card ≤ n} ≃ nonincSumTuples n g where
  toFun p :=
    ⟨padListToTuple n (sortedParts p.1),
      (mem_nonincSumTuples_iff_antitone).mpr
        ⟨antitone_padListToTuple (sortedParts_pairwise p.1), by
          rw [sum_padListToTuple (by simpa [sortedParts_length] using p.2), sortedParts_sum]⟩⟩
  invFun δ :=
    let hδ := mem_nonincSumTuples_iff_antitone.mp δ.2
    ⟨Nat.Partition.ofSums g (List.ofFn δ.1) (by rw [Multiset.sum_coe, List.sum_ofFn, hδ.2]),
      by
        simp only [Nat.Partition.ofSums_parts]
        have hle : ((List.ofFn δ.1).filter (· ≠ 0)).length ≤ (List.ofFn δ.1).length :=
          List.filter_sublist.length_le
        simpa [List.length_ofFn] using hle⟩
  left_inv p := by
    ext1
    apply Nat.Partition.ext
    have hlen : n = (sortedParts p.1).length + (n - (sortedParts p.1).length) := by
      rw [sortedParts_length]
      exact (Nat.add_sub_of_le p.2).symm
    have hsort : List.ofFn (padListToTuple n (sortedParts p.1)) =
        sortedParts p.1 ++ List.replicate (n - (sortedParts p.1).length) 0 := by
      refine List.ext_getElem
          (by rw [List.length_ofFn, List.length_append, List.length_replicate]; exact hlen)
          fun i hi₁ hi₂ ↦ ?_
      simp only [List.length_ofFn] at hi₁
      simp only [List.getElem_ofFn, padListToTuple]
      rw [← getD_append_replicate_zero (sortedParts p.1) (n - (sortedParts p.1).length) i,
        List.getD_eq_getElem _ _ hi₂]
    have hfilt : (List.ofFn (padListToTuple n (sortedParts p.1))).filter (· ≠ 0) =
        sortedParts p.1 := by
      rw [hsort, List.filter_append]
      have hleft : (sortedParts p.1).filter (· ≠ 0) = sortedParts p.1 := by
        rw [List.filter_eq_self]
        intro x hx
        exact bne_iff_ne.mpr (sortedParts_pos p.1 hx).ne'
      have hright : (List.replicate (n - (sortedParts p.1).length) 0).filter (· ≠ 0) = [] := by
        rw [List.filter_eq_nil_iff]
        intro x hx
        rw [List.mem_replicate] at hx
        simp [hx.2]
      rw [hleft, hright, List.append_nil]
    rw [Nat.Partition.ofSums_parts]
    have hcoe : (Multiset.filter (· ≠ 0)
        (List.ofFn (padListToTuple n (sortedParts p.1)) : Multiset ℕ)) =
        (((List.ofFn (padListToTuple n (sortedParts p.1))).filter (· ≠ 0) : List ℕ) :
          Multiset ℕ) := by
      simp
    dsimp only
    rw [hcoe, hfilt, coe_sortedParts]
  right_inv δ := by
    ext1
    funext i
    have hδ := mem_nonincSumTuples_iff_antitone.mp δ.2
    dsimp only
    rw [padListToTuple, sortedParts_ofSums_ofFn hδ.1 hδ.2]
    have hrep := list_eq_filter_ne_zero_append_replicate (list_pairwise_ofFn_antitone hδ.1)
    have hget := congrArg (fun l : List ℕ ↦ l.getD i.val 0) hrep
    rw [getD_append_replicate_zero] at hget
    rw [← hget, List.getD_eq_getElem _ _ (by simp)]
    simp

private theorem finalTypeCount_eq_sum_nonincSumTuples_all (n g : ℕ) :
    finalTypeCount n g = ∑ δ ∈ nonincSumTuples n g, tupleAdjChoose δ := by
  have hset : ({ν : FinalType g | ν^[n] g = 0} : Finset (FinalType g)) =
      Finset.univ.biUnion fun p : {p : g.Partition // p.parts.card ≤ n} ↦
        ({ν : FinalType g | HasPartitionWith g 0 p.1 ν} : Finset (FinalType g)) := by
    ext ν
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
      hasPartitionWith_def, Nat.sub_zero]
    constructor
    · intro hn
      have hfix0 : ν.fixedIndex = 0 := Nat.eq_zero_of_le_zero (hn ▸ ν.fixedIndex_le_iterate n)
      have hcard : (deltaOfFinalType ν).parts.card ≤ n :=
        (length_deltaOfFinalType_le_iff ν n).mpr (hn.trans hfix0.symm)
      refine ⟨⟨Nat.Partition.ofSums g (deltaOfFinalType ν).parts ?_, ?_⟩, hfix0, ?_⟩
      · rw [(deltaOfFinalType ν).parts_sum, hfix0, Nat.sub_zero]
      · simpa only [Nat.Partition.ofSums_parts,
          Multiset.filter_eq_self.mpr fun x hx ↦ ((deltaOfFinalType ν).parts_pos hx).ne']
      · simp only [Nat.Partition.ofSums_parts]
        exact (Multiset.filter_eq_self.mpr fun x hx ↦
          ((deltaOfFinalType ν).parts_pos hx).ne').symm
    · rintro ⟨⟨p, hp⟩, hfix0, hparts⟩
      have hcard : (deltaOfFinalType ν).parts.card ≤ n := by rwa [hparts]
      exact ((length_deltaOfFinalType_le_iff ν n).mp hcard).trans hfix0
  have hdisj : ∀ p₁ ∈ (Finset.univ : Finset {p : g.Partition // p.parts.card ≤ n}),
      ∀ p₂ ∈ (Finset.univ : Finset {p : g.Partition // p.parts.card ≤ n}),
        p₁ ≠ p₂ →
          Disjoint ({ν : FinalType g | HasPartitionWith g 0 p₁.1 ν} : Finset (FinalType g))
            ({ν : FinalType g | HasPartitionWith g 0 p₂.1 ν} : Finset (FinalType g)) := by
    intro p₁ _ p₂ _ hne
    refine Finset.disjoint_left.mpr fun ν h₁ h₂ ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hasPartitionWith_def] at h₁ h₂
    exact hne (Subtype.ext (Nat.Partition.ext (h₁.2.symm.trans h₂.2)))
  rw [finalTypeCount_def, hset, Finset.card_biUnion hdisj]
  have hcard : ∀ p : {p : g.Partition // p.parts.card ≤ n},
      #{ν : FinalType g | HasPartitionWith g 0 p.1 ν} = prodAdjChoose (sortedParts p.1) :=
    fun p ↦ card_hasPartitionWith (Nat.zero_le g) p.1
  simp_rw [hcard]
  rw [← Finset.sum_coe_sort (nonincSumTuples n g) tupleAdjChoose]
  refine Fintype.sum_equiv (partitionLeEquivNoninc n g) _ _ fun p ↦ ?_
  change prodAdjChoose (sortedParts p.1) = tupleAdjChoose (padListToTuple n (sortedParts p.1))
  exact (tupleAdjChoose_padListToTuple (by simpa [sortedParts_length] using p.2)).symm

/-- For `1 ≤ g` and `1 ≤ n`, `finalTypeCount n g` equals the sum of `tupleAdjChoose δ` over
non-increasing `n`-tuples `δ` summing to `g`. -/
theorem finalTypeCount_eq_sum_nonincSumTuples {g n : ℕ} (hg : 1 ≤ g) (hn : 1 ≤ n) :
    finalTypeCount n g = ∑ δ ∈ nonincSumTuples n g, tupleAdjChoose δ := by
  obtain ⟨g', rfl⟩ := Nat.exists_eq_add_of_le' hg
  obtain ⟨n', rfl⟩ := Nat.exists_eq_add_of_le' hn
  exact finalTypeCount_eq_sum_nonincSumTuples_all (n' + 1) (g' + 1)

/-- At `g = 0`, `∑ δ ∈ nonincSumTuples n 0, tupleAdjChoose δ = 1`. -/
theorem sum_nonincSumTuples_zero {n : ℕ} (hn : 1 ≤ n) :
    ∑ δ ∈ nonincSumTuples n 0, tupleAdjChoose δ = 1 := by
  obtain ⟨n', rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [← finalTypeCount_eq_sum_nonincSumTuples_all (n' + 1) 0, finalTypeCount_zero_right]

/-! ### Positive non-increasing `s`-tuples `G_s(g)` and Pascal telescoping -/

/-- Finite set of strictly positive non-increasing tuples `δ : Fin s → ℕ` summing to `g`. -/
def posNonincSumTuples (s g : ℕ) : Finset (Fin s → ℕ) :=
  (Fintype.piFinset fun _ : Fin s ↦ Finset.range (g + 1)).filter
    fun δ ↦ Antitone δ ∧ (∀ i : Fin s, 1 ≤ δ i) ∧ ∑ i : Fin s, δ i = g

/-- Characterization of `posNonincSumTuples s g`. -/
theorem mem_posNonincSumTuples_iff {s g : ℕ} {δ : Fin s → ℕ} :
    δ ∈ posNonincSumTuples s g ↔
      Antitone δ ∧ (∀ i : Fin s, 1 ≤ δ i) ∧ ∑ i : Fin s, δ i = g := by
  rw [posNonincSumTuples, Finset.mem_filter, Fintype.mem_piFinset]
  simp only [Finset.mem_range, Nat.lt_succ_iff]
  constructor
  · rintro ⟨_, hant, hpos, hsum⟩
    exact ⟨hant, hpos, hsum⟩
  · rintro ⟨hant, hpos, hsum⟩
    refine ⟨fun i ↦ ?_, hant, hpos, hsum⟩
    calc
      δ i ≤ ∑ j : Fin s, δ j := Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
      _ = g := hsum

/-- The exact-length sum `G_s(g)` over positive non-increasing `s`-tuples summing to `g`.
Following the convention in the recurrence proof, `G_s(g) = 0` for `g < 0`, `G_1(0) = 1`, and
`G_s(0) = 0` for `s ≠ 1`. -/
def exactPartSum (s : ℕ) (g : ℤ) : ℕ :=
  if g < 0 then 0
  else if g = 0 then if s = 1 then 1 else 0
  else ∑ δ ∈ posNonincSumTuples s g.toNat, tupleAdjChoose δ

theorem exactPartSum_def (s : ℕ) (g : ℤ) :
    exactPartSum s g =
      if g < 0 then 0
      else if g = 0 then if s = 1 then 1 else 0
      else ∑ δ ∈ posNonincSumTuples s g.toNat, tupleAdjChoose δ := by
  rfl

@[simp]
theorem exactPartSum_of_neg (s : ℕ) {g : ℤ} (hg : g < 0) : exactPartSum s g = 0 := by
  simp [exactPartSum_def, hg]

@[simp]
theorem exactPartSum_zero_one : exactPartSum 1 0 = 1 := by
  simp [exactPartSum_def]

@[simp]
theorem exactPartSum_zero_of_ne {s : ℕ} (hs : s ≠ 1) : exactPartSum s 0 = 0 := by
  simp [exactPartSum_def, hs]

/-- Evaluation of `exactPartSum s` at positive integer inputs `1 ≤ g`. -/
theorem exactPartSum_pos {s g : ℕ} (hg : 1 ≤ g) :
    exactPartSum s (g : ℤ) = ∑ δ ∈ posNonincSumTuples s g, tupleAdjChoose δ := by
  have hnonneg : ¬((g : ℤ) < 0) := Int.not_lt.mpr (Int.natCast_nonneg g)
  have hne : g ≠ 0 := by omega
  simp [exactPartSum_def, hnonneg, hne]

private theorem exactPartSum_one_of_pos {g : ℕ} (hg : 1 ≤ g) : exactPartSum 1 (g : ℤ) = 1 := by
  rw [exactPartSum_pos hg]
  have hsub : posNonincSumTuples 1 g = {fun _ : Fin 1 ↦ g} := by
    ext δ
    rw [mem_posNonincSumTuples_iff, Finset.mem_singleton]
    constructor
    · rintro ⟨_, _, hsum⟩
      ext i
      rw [Fin.eq_zero i]
      simpa using hsum
    · rintro rfl
      exact ⟨fun _ _ _ ↦ le_rfl, fun _ ↦ hg, by simp⟩
  rw [hsub, Finset.sum_singleton, tupleAdjChoose_def]
  simp

private def extendPosTuple (n s : ℕ) (γ : Fin s → ℕ) : Fin n → ℕ :=
  fun i ↦ if h : i.val < s then γ ⟨i.val, h⟩ else 0

private theorem antitone_extendPosTuple {n s : ℕ} {γ : Fin s → ℕ} (hγ : Antitone γ) :
    Antitone (extendPosTuple n s γ) := by
  intro i j hij
  dsimp only [extendPosTuple]
  rcases lt_or_ge j.val s with hj | hj
  · have hi : i.val < s := Nat.lt_of_le_of_lt (Fin.le_def.mp hij) hj
    simp only [hi, hj, ↓reduceDIte]
    exact hγ (Fin.mk_le_mk.mpr (Fin.le_def.mp hij))
  · have hnj : ¬(j.val < s) := Nat.not_lt.mpr hj
    simp only [hnj, ↓reduceDIte]
    exact Nat.zero_le _

private theorem sum_extendPosTuple {n s : ℕ} (hs : s ≤ n) (γ : Fin s → ℕ) :
    ∑ i : Fin n, extendPosTuple n s γ i = ∑ j : Fin s, γ j := by
  dsimp only [extendPosTuple]
  rw [Fin.sum_univ_eq_sum_range (fun k ↦ if h : k < s then γ ⟨k, h⟩ else 0) n]
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hs
  rw [hk, Finset.sum_range_add]
  have hzero :
      ∑ i ∈ Finset.range k, (if h : s + i < s then γ ⟨s + i, h⟩ else 0) = 0 := by
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    split_ifs with h
    · omega
    · rfl
  have hleft :
      ∑ i ∈ Finset.range s, (if h : i < s then γ ⟨i, h⟩ else 0) = ∑ j : Fin s, γ j := by
    refine Finset.sum_bij (fun i hi ↦ (⟨i, Finset.mem_range.mp hi⟩ : Fin s))
      (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ congrArg Fin.val h)
      (fun j _ ↦ ⟨j.val, Finset.mem_range.mpr j.isLt, Fin.ext rfl⟩) fun i hi ↦ ?_
    split_ifs with h
    · rfl
    · exact absurd (Finset.mem_range.mp hi) h
  rw [hzero, add_zero, hleft]

private theorem tupleAdjChoose_extendPosTuple {n s : ℕ} (hs : s ≤ n) (γ : Fin s → ℕ) :
    tupleAdjChoose (extendPosTuple n s γ) = tupleAdjChoose γ := by
  rw [tupleAdjChoose_def, tupleAdjChoose_def]
  rcases Nat.eq_zero_or_pos s with rfl | hs_pos
  · refine (Finset.prod_eq_one fun i _ ↦ ?_).trans
      (Finset.prod_eq_one fun i _ ↦ (Nat.not_lt_zero i.val (by omega)).elim).symm
    have hge : ¬(i.val + 1 < 0) := Nat.not_lt.mpr (Nat.zero_le _)
    simp [extendPosTuple, hge]
  · have hsub : s - 1 ≤ n - 1 := Nat.sub_le_sub_right hs 1
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hsub
    have hL :
        (∏ i : Fin (n - 1),
          (extendPosTuple n s γ ⟨i.val, by omega⟩).choose
            (extendPosTuple n s γ ⟨i.val + 1, by omega⟩)) =
          ∏ i ∈ Finset.range (n - 1),
            (if h : i < s then γ ⟨i, h⟩ else 0).choose
              (if h : i + 1 < s then γ ⟨i + 1, h⟩ else 0) :=
      Fin.prod_univ_eq_prod_range
        (fun i ↦ (if h : i < s then γ ⟨i, h⟩ else 0).choose
          (if h : i + 1 < s then γ ⟨i + 1, h⟩ else 0)) (n - 1)
    have hR :
        (∏ i : Fin (s - 1),
          (γ ⟨i.val, by omega⟩).choose (γ ⟨i.val + 1, by omega⟩)) =
          ∏ i ∈ Finset.range (s - 1),
            (if h : i < s then γ ⟨i, h⟩ else 0).choose
              (if h : i + 1 < s then γ ⟨i + 1, h⟩ else 0) := by
      refine Finset.prod_bij (fun i _ ↦ i.val) (fun i _ ↦ Finset.mem_range.mpr i.isLt)
        (fun _ _ _ _ h ↦ Fin.ext h)
        (fun i hi ↦ ⟨⟨i, Finset.mem_range.mp hi⟩, Finset.mem_univ _, rfl⟩) fun i _ ↦ ?_
      have hi0 : i.val < s := by omega
      have hi1 : i.val + 1 < s := by omega
      simp [hi0, hi1]
    rw [hL, hR, hk, Finset.prod_range_add]
    have htail :
        ∏ i ∈ Finset.range k,
          (if h : s - 1 + i < s then γ ⟨s - 1 + i, h⟩ else 0).choose
            (if h : s - 1 + i + 1 < s then γ ⟨s - 1 + i + 1, h⟩ else 0) = 1 := by
      refine Finset.prod_eq_one fun i _ ↦ ?_
      have hge : ¬(s - 1 + i + 1 < s) := by omega
      simp [hge]
    rw [htail, mul_one]

private theorem card_filter_val_lt (n m : ℕ) (hm : m ≤ n) :
    #{j : Fin n | j.val < m} = m := by
  conv_rhs => rw [← Fintype.card_fin m]
  refine Finset.card_bij (fun j hj ↦ (⟨j.val, (Finset.mem_filter.mp hj).2⟩ : Fin m))
    (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
    (fun k _ ↦ ⟨⟨k.val, Nat.lt_of_lt_of_le k.isLt hm⟩, by simp, Fin.ext rfl⟩)

private theorem pos_iff_val_lt_card {n : ℕ} {δ : Fin n → ℕ} (hδ : Antitone δ) (i : Fin n) :
    0 < δ i ↔ i.val < #{j : Fin n | 0 < δ j} := by
  set s := #{j : Fin n | 0 < δ j}
  constructor
  · intro hi_pos
    have hsub : ({j : Fin n | j.val < i.val + 1} : Finset (Fin n)) ⊆
        ({j : Fin n | 0 < δ j} : Finset (Fin n)) := by
      intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      exact Nat.lt_of_lt_of_le hi_pos (hδ (Fin.mk_le_mk.mpr (Nat.lt_succ_iff.mp hj)))
    have hle := Finset.card_le_card hsub
    rw [card_filter_val_lt n (i.val + 1) i.isLt] at hle
    exact hle
  · intro his
    by_contra h0
    have hzi : δ i = 0 := Nat.eq_zero_of_not_pos h0
    have hsub : ({j : Fin n | 0 < δ j} : Finset (Fin n)) ⊆
        ({j : Fin n | j.val < i.val} : Finset (Fin n)) := by
      intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      by_contra hge
      have hij : i ≤ j := Fin.mk_le_mk.mpr (Nat.le_of_not_lt hge)
      have hle : δ j ≤ δ i := hδ hij
      omega
    have hle := Finset.card_le_card hsub
    rw [card_filter_val_lt n i.val i.isLt.le] at hle
    omega

private theorem sum_nonincSumTuples_eq_sum_posNonincSumTuples {n g : ℕ} (hg : 1 ≤ g) :
    ∑ δ ∈ nonincSumTuples n g, tupleAdjChoose δ =
      ∑ s ∈ Finset.Icc 1 n, ∑ γ ∈ posNonincSumTuples s g, tupleAdjChoose γ := by
  have hsig :
      ∑ s ∈ Finset.Icc 1 n, ∑ γ ∈ posNonincSumTuples s g, tupleAdjChoose γ =
        ∑ p ∈ (Finset.Icc 1 n).sigma (fun s ↦ posNonincSumTuples s g), tupleAdjChoose p.2 :=
    Finset.sum_sigma' (Finset.Icc 1 n) (fun s ↦ posNonincSumTuples s g)
      (fun _ γ ↦ tupleAdjChoose γ)
  rw [hsig]
  refine (Finset.sum_bij (fun p _ ↦ extendPosTuple n p.1 p.2) ?_ ?_ ?_ ?_).symm
  · rintro ⟨s, γ⟩ hp
    rw [Finset.mem_sigma, Finset.mem_Icc, mem_posNonincSumTuples_iff] at hp
    rw [mem_nonincSumTuples_iff_antitone]
    exact ⟨antitone_extendPosTuple hp.2.1, by rw [sum_extendPosTuple hp.1.2, hp.2.2.2]⟩
  · rintro ⟨s₁, γ₁⟩ hp₁ ⟨s₂, γ₂⟩ hp₂ heq
    rw [Finset.mem_sigma, Finset.mem_Icc, mem_posNonincSumTuples_iff] at hp₁ hp₂
    have hcnt : ∀ (s : ℕ) (hs : s ≤ n) (γ : Fin s → ℕ),
        (∀ j : Fin s, 1 ≤ γ j) → #{i : Fin n | 0 < extendPosTuple n s γ i} = s := by
      intro s hs γ hpos
      have hfilt :
          Finset.univ.filter (fun i : Fin n ↦ 0 < extendPosTuple n s γ i) =
            Finset.univ.filter (fun i : Fin n ↦ i.val < s) := by
        ext i
        rw [Finset.mem_filter, Finset.mem_filter]
        simp only [Finset.mem_univ, true_and, extendPosTuple]
        split_ifs with hi
        · exact iff_of_true (hpos ⟨i.val, hi⟩) hi
        · exact iff_of_false (Nat.not_lt_zero _) hi
      change (Finset.univ.filter (fun i : Fin n ↦ 0 < extendPosTuple n s γ i)).card = s
      rw [hfilt]
      exact card_filter_val_lt n s hs
    have hs_eq : s₁ = s₂ := by
      calc
        s₁ = #{i : Fin n | 0 < extendPosTuple n s₁ γ₁ i} :=
          (hcnt s₁ hp₁.1.2 γ₁ hp₁.2.2.1).symm
        _ = #{i : Fin n | 0 < extendPosTuple n s₂ γ₂ i} := by rw [heq]
        _ = s₂ := hcnt s₂ hp₂.1.2 γ₂ hp₂.2.2.1
    subst hs_eq
    have hγ_eq : γ₁ = γ₂ := by
      ext ⟨j, hj⟩
      have hval := congrFun heq ⟨j, Nat.lt_of_lt_of_le hj hp₁.1.2⟩
      simpa [extendPosTuple, hj] using hval
    subst hγ_eq
    rfl
  · intro δ hδ
    rw [mem_nonincSumTuples_iff_antitone] at hδ
    set s := #{i : Fin n | 0 < δ i}
    have hs_le : s ≤ n := by
      simpa using Finset.card_filter_le (Finset.univ : Finset (Fin n)) (fun i ↦ 0 < δ i)
    have hs_pos : 1 ≤ s := by
      by_contra hs0
      have hsz : s = 0 := by omega
      have hemp : ({i : Fin n | 0 < δ i} : Finset (Fin n)) = ∅ :=
        Finset.card_eq_zero.mp hsz
      have hzero : ∀ i : Fin n, δ i = 0 := by
        intro i
        by_contra hne
        have hmem : i ∈ ({j : Fin n | 0 < δ j} : Finset (Fin n)) := by
          simp [Nat.pos_of_ne_zero hne]
        rw [hemp] at hmem
        exact Finset.notMem_empty i hmem
      have hsum0 : ∑ i : Fin n, δ i = 0 := Finset.sum_eq_zero fun i _ ↦ hzero i
      omega
    let γ : Fin s → ℕ := fun j ↦ δ ⟨j.val, Nat.lt_of_lt_of_le j.isLt hs_le⟩
    refine ⟨⟨s, γ⟩, ?_, ?_⟩
    · rw [Finset.mem_sigma, Finset.mem_Icc, mem_posNonincSumTuples_iff]
      refine ⟨⟨hs_pos, hs_le⟩, fun a b hab ↦ hδ.1 (Fin.mk_le_mk.mpr (Fin.le_def.mp hab)),
        fun j ↦ ?_, ?_⟩
      · exact (pos_iff_val_lt_card hδ.1 ⟨j.val, Nat.lt_of_lt_of_le j.isLt hs_le⟩).mpr j.isLt
      · have hext : extendPosTuple n s γ = δ := by
          ext i
          dsimp only [extendPosTuple, γ]
          split_ifs with hi
          · rfl
          · by_contra hne
            have hlt := (pos_iff_val_lt_card hδ.1 i).mp (Nat.pos_of_ne_zero (Ne.symm hne))
            exact hi hlt
        rw [← sum_extendPosTuple hs_le γ, hext, hδ.2]
    · ext i
      dsimp only [extendPosTuple, γ]
      split_ifs with hi
      · rfl
      · by_contra hne
        have hlt := (pos_iff_val_lt_card hδ.1 i).mp (Nat.pos_of_ne_zero (Ne.symm hne))
        exact hi hlt
  · rintro ⟨s, γ⟩ hp
    rw [Finset.mem_sigma, Finset.mem_Icc] at hp
    exact (tupleAdjChoose_extendPosTuple hp.1.2 γ).symm

/-- Decomposition `F_n(g) = ∑ s ∈ Icc 1 n, G_s(g)` for all `1 ≤ n` and `g : ℤ`. -/
theorem finalTypeCountZ_eq_sum_exactPartSum {n : ℕ} (hn : 1 ≤ n) (g : ℤ) :
    finalTypeCountZ n g = ∑ s ∈ Finset.Icc 1 n, exactPartSum s g := by
  rcases lt_trichotomy g 0 with hneg | rfl | hpos
  · simp [hneg]
  · have hmem : (1 : ℕ) ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr ⟨le_rfl, hn⟩
    rw [finalTypeCountZ_zero, Finset.sum_eq_single_of_mem 1 hmem]
    · exact exactPartSum_zero_one.symm
    · intro s _ hs
      exact exactPartSum_zero_of_ne hs
  · lift g to ℕ using hpos.le
    have hg_pos : 1 ≤ g := by omega
    rw [finalTypeCountZ_natCast, finalTypeCount_eq_sum_nonincSumTuples hg_pos hn,
      sum_nonincSumTuples_eq_sum_posNonincSumTuples hg_pos]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    exact (exactPartSum_pos hg_pos).symm

private theorem antitone_of_succ_le {s : ℕ} {γ : Fin s → ℕ}
    (h : ∀ i : Fin (s - 1), γ ⟨i.val + 1, by omega⟩ ≤ γ ⟨i.val, by omega⟩) : Antitone γ := by
  intro a b hab
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (Fin.le_def.mp hab)
  induction d generalizing b with
  | zero =>
    have heq : a = b := Fin.ext (by omega)
    subst heq
    exact le_rfl
  | succ d ih =>
    have hb_pos : 1 ≤ b.val := by omega
    have hb_lt : b.val - 1 < s := by omega
    have hb1 : a.val ≤ b.val - 1 := by omega
    have hprev := ih (b := (⟨b.val - 1, hb_lt⟩ : Fin s)) (Fin.mk_le_mk.mpr hb1) (by
      change b.val - 1 = a.val + d
      omega)
    have hstep := h ⟨b.val - 1, by omega⟩
    have hbe : (⟨(⟨b.val - 1, by omega⟩ : Fin (s - 1)).val + 1, by omega⟩ : Fin s) = b :=
      Fin.ext (by change b.val - 1 + 1 = b.val; omega)
    have hbp : (⟨(⟨b.val - 1, by omega⟩ : Fin (s - 1)).val, by omega⟩ : Fin s) =
        ⟨b.val - 1, hb_lt⟩ :=
      Fin.ext rfl
    rw [hbe, hbp] at hstep
    exact hstep.trans hprev

private def shiftDomain (s g k : ℕ) : Finset (Fin s → ℕ) :=
  (Fintype.piFinset fun _ : Fin s ↦ Finset.range (g + 1)).filter fun γ ↦
    (∀ i : Fin s, k ≤ i.val → 1 ≤ γ i) ∧
    (∀ i : Fin (s - 1),
      γ ⟨i.val + 1, by omega⟩ ≤ γ ⟨i.val, by omega⟩ + if i.val + 1 = k then 1 else 0) ∧
    ∑ i : Fin s, γ i = g - k

private theorem mem_shiftDomain_iff {s g k : ℕ} {γ : Fin s → ℕ} :
    γ ∈ shiftDomain s g k ↔
      (∀ i : Fin s, k ≤ i.val → 1 ≤ γ i) ∧
      (∀ i : Fin (s - 1),
        γ ⟨i.val + 1, by omega⟩ ≤ γ ⟨i.val, by omega⟩ + if i.val + 1 = k then 1 else 0) ∧
      ∑ i : Fin s, γ i = g - k := by
  rw [shiftDomain, Finset.mem_filter, Fintype.mem_piFinset]
  simp only [Finset.mem_range, Nat.lt_succ_iff]
  constructor
  · rintro ⟨_, hpos, hstep, hsum⟩
    exact ⟨hpos, hstep, hsum⟩
  · rintro ⟨hpos, hstep, hsum⟩
    refine ⟨fun i ↦ ?_, hpos, hstep, hsum⟩
    calc
      γ i ≤ ∑ j : Fin s, γ j := Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
      _ = g - k := hsum
      _ ≤ g := Nat.sub_le g k

private def shiftProd (s k : ℕ) (γ : Fin s → ℕ) : ℕ :=
  ∏ i : Fin (s - 1),
    (γ ⟨i.val, by omega⟩ + if i.val + 1 = k then 1 else 0).choose (γ ⟨i.val + 1, by omega⟩)

private def shiftSum (s g k : ℕ) : ℕ :=
  ∑ γ ∈ shiftDomain s g k, shiftProd s k γ

private theorem shiftSum_zero {s g : ℕ} (hg : 1 ≤ g) :
    shiftSum s g 0 = exactPartSum s (g : ℤ) := by
  rw [exactPartSum_pos hg, shiftSum]
  have hdom : shiftDomain s g 0 = posNonincSumTuples s g := by
    ext γ
    rw [mem_shiftDomain_iff, mem_posNonincSumTuples_iff]
    constructor
    · rintro ⟨hpos, hstep, hsum⟩
      refine ⟨antitone_of_succ_le fun i ↦ ?_, fun i ↦ hpos i (Nat.zero_le _), by simpa using hsum⟩
      simpa using hstep i
    · rintro ⟨hant, hpos, hsum⟩
      refine ⟨fun i _ ↦ hpos i, fun i ↦ ?_, by simpa using hsum⟩
      simpa using hant (Fin.mk_le_mk.mpr (Nat.le_succ i.val))
  rw [hdom]
  refine Finset.sum_congr rfl fun γ _ ↦ ?_
  simp [shiftProd, tupleAdjChoose_def]

private theorem shiftSum_self {s g : ℕ} (hs : 1 ≤ s) (hsg : s ≤ g) :
    shiftSum s g s = ∑ i ∈ Finset.Icc 1 s, exactPartSum i ((g : ℤ) - s) := by
  have hdom : shiftDomain s g s = nonincSumTuples s (g - s) := by
    ext γ
    rw [mem_shiftDomain_iff, mem_nonincSumTuples_iff_antitone]
    constructor
    · rintro ⟨_, hstep, hsum⟩
      refine ⟨antitone_of_succ_le fun i ↦ ?_, hsum⟩
      have hne : i.val + 1 ≠ s := by omega
      simpa [hne] using hstep i
    · rintro ⟨hant, hsum⟩
      refine ⟨fun i hi ↦ absurd i.isLt (Nat.not_lt.mpr hi), fun i ↦ ?_, hsum⟩
      have hne : i.val + 1 ≠ s := by omega
      simpa [hne] using hant (Fin.mk_le_mk.mpr (Nat.le_succ i.val))
  have hprod : ∀ γ, shiftProd s s γ = tupleAdjChoose γ := by
    intro γ
    rw [shiftProd, tupleAdjChoose_def]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    have hne : i.val + 1 ≠ s := by omega
    simp [hne]
  simp_rw [shiftSum, hdom, hprod]
  rw [← finalTypeCount_eq_sum_nonincSumTuples_all s (g - s), ← finalTypeCountZ_natCast s (g - s)]
  have hcast : ((g - s : ℕ) : ℤ) = (g : ℤ) - s := by omega
  rw [hcast, finalTypeCountZ_eq_sum_exactPartSum hs ((g : ℤ) - s)]

private def decAt {s : ℕ} (k : ℕ) (γ : Fin s → ℕ) : Fin s → ℕ :=
  fun i ↦ if i.val = k then γ i - 1 else γ i

private def incAt {s : ℕ} (k : ℕ) (γ : Fin s → ℕ) : Fin s → ℕ :=
  fun i ↦ if i.val = k then γ i + 1 else γ i

private theorem sum_decAt {s : ℕ} {k : ℕ} (hk : k < s) {γ : Fin s → ℕ} (hpos : 1 ≤ γ ⟨k, hk⟩) :
    ∑ i : Fin s, decAt k γ i = (∑ i : Fin s, γ i) - 1 := by
  rw [← Finset.add_sum_erase Finset.univ (decAt k γ) (Finset.mem_univ (⟨k, hk⟩ : Fin s)),
    ← Finset.add_sum_erase Finset.univ γ (Finset.mem_univ (⟨k, hk⟩ : Fin s))]
  have herase :
      ∑ i ∈ Finset.univ.erase (⟨k, hk⟩ : Fin s), decAt k γ i =
        ∑ i ∈ Finset.univ.erase (⟨k, hk⟩ : Fin s), γ i := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hne : i.val ≠ k := fun h ↦ (Finset.mem_erase.mp hi).1 (Fin.ext h)
    simp [decAt, hne]
  have hval : decAt k γ ⟨k, hk⟩ = γ ⟨k, hk⟩ - 1 := by simp [decAt]
  rw [herase, hval]
  omega

private theorem sum_incAt {s : ℕ} {k : ℕ} (hk : k < s) (γ : Fin s → ℕ) :
    ∑ i : Fin s, incAt k γ i = (∑ i : Fin s, γ i) + 1 := by
  rw [← Finset.add_sum_erase Finset.univ (incAt k γ) (Finset.mem_univ (⟨k, hk⟩ : Fin s)),
    ← Finset.add_sum_erase Finset.univ γ (Finset.mem_univ (⟨k, hk⟩ : Fin s))]
  have herase :
      ∑ i ∈ Finset.univ.erase (⟨k, hk⟩ : Fin s), incAt k γ i =
        ∑ i ∈ Finset.univ.erase (⟨k, hk⟩ : Fin s), γ i := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hne : i.val ≠ k := fun h ↦ (Finset.mem_erase.mp hi).1 (Fin.ext h)
    simp [incAt, hne]
  have hval : incAt k γ ⟨k, hk⟩ = γ ⟨k, hk⟩ + 1 := by simp [incAt]
  rw [herase, hval]
  omega

private theorem decAt_mem_shiftDomain {s g k : ℕ} (hk : k < s) {γ : Fin s → ℕ}
    (hγ : γ ∈ shiftDomain s g k) : decAt k γ ∈ shiftDomain s g (k + 1) := by
  rw [mem_shiftDomain_iff] at hγ ⊢
  rcases hγ with ⟨hpos, hstep, hsum⟩
  refine ⟨fun i hi ↦ ?_, fun i ↦ ?_, ?_⟩
  · have hne : i.val ≠ k := by omega
    simpa [decAt, hne] using hpos i (by omega)
  · have hst := hstep i
    simp only [decAt]
    rcases Nat.lt_trichotomy (i.val + 1) k with hlt | heq | hgt
    · have h1 : i.val ≠ k := by omega
      have h2 : i.val + 1 ≠ k := by omega
      have h3 : i.val + 1 ≠ k + 1 := by omega
      simp only [h1, h2, h3, ↓reduceIte, Nat.add_zero] at hst ⊢
      exact hst
    · have h1 : i.val ≠ k := by omega
      simp only [heq, ↓reduceIte] at hst
      simp only [heq, h1, ↓reduceIte]
      omega
    · have h2 : i.val + 1 ≠ k := by omega
      simp only [h2, ↓reduceIte, Nat.add_zero] at hst
      by_cases hik : i.val = k
      · have h3 : i.val + 1 = k + 1 := by omega
        have hkpos : 1 ≤ γ ⟨k, hk⟩ := hpos ⟨k, hk⟩ le_rfl
        have heq0 : (⟨i.val, by omega⟩ : Fin s) = ⟨k, hk⟩ := Fin.ext hik
        have heq1 : (⟨i.val + 1, by omega⟩ : Fin s) = ⟨k + 1, by omega⟩ := Fin.ext (by omega)
        have hst' : γ ⟨k + 1, by omega⟩ ≤ γ ⟨k, hk⟩ := by
          simpa [heq0, heq1] using hst
        simp only [hik, ↓reduceIte]
        have hne' : k + 1 ≠ k := by omega
        simp only [hne', ↓reduceIte]
        omega
      · have h3 : i.val + 1 ≠ k + 1 := by omega
        simp only [hik, h3, h2, ↓reduceIte, Nat.add_zero]
        exact hst
  · rw [sum_decAt hk (hpos ⟨k, hk⟩ le_rfl), hsum]
    omega

private theorem incAt_mem_shiftDomain {s g k : ℕ} (hk : k < s) (hkg : k + 1 ≤ g) {γ' : Fin s → ℕ}
    (hγ' : γ' ∈ shiftDomain s g (k + 1)) : incAt k γ' ∈ shiftDomain s g k := by
  rw [mem_shiftDomain_iff] at hγ' ⊢
  rcases hγ' with ⟨hpos, hstep, hsum⟩
  refine ⟨fun i hi ↦ ?_, fun i ↦ ?_, ?_⟩
  · dsimp only [incAt]
    split_ifs with hik
    · omega
    · exact hpos i (by omega)
  · have hst := hstep i
    simp only [incAt]
    rcases Nat.lt_trichotomy (i.val + 1) k with hlt | heq | hgt
    · have h1 : i.val ≠ k := by omega
      have h2 : i.val + 1 ≠ k := by omega
      have h3 : i.val + 1 ≠ k + 1 := by omega
      simp only [h1, h2, h3, ↓reduceIte, Nat.add_zero] at hst ⊢
      exact hst
    · have h1 : i.val ≠ k := by omega
      have heq1 : (⟨i.val + 1, by omega⟩ : Fin s) = ⟨k, hk⟩ := Fin.ext heq
      have hst' : γ' ⟨k, hk⟩ ≤ γ' ⟨i.val, by omega⟩ := by
        simpa [heq1, h1] using hst
      simp only [heq, h1, ↓reduceIte]
      omega
    · have h2 : i.val + 1 ≠ k := by omega
      by_cases hik : i.val = k
      · have h3 : i.val + 1 = k + 1 := by omega
        have heq0 : (⟨i.val, by omega⟩ : Fin s) = ⟨k, hk⟩ := Fin.ext hik
        have heq1 : (⟨i.val + 1, by omega⟩ : Fin s) = ⟨k + 1, by omega⟩ := Fin.ext (by omega)
        have hst' : γ' ⟨k + 1, by omega⟩ ≤ γ' ⟨k, hk⟩ + 1 := by
          simpa [heq0, heq1, h3] using hst
        simp only [hik, ↓reduceIte]
        have hne' : k + 1 ≠ k := by omega
        simp only [hne', ↓reduceIte]
        omega
      · have h3 : i.val + 1 ≠ k + 1 := by omega
        simp only [h3, ↓reduceIte, Nat.add_zero] at hst
        simp only [hik, h2, ↓reduceIte, Nat.add_zero]
        exact hst
  · rw [sum_incAt hk γ', hsum]
    omega

private theorem shiftSum_zero_eq_one {s g : ℕ} (hs : 2 ≤ s) (hsg : s ≤ g) :
    shiftSum s g 0 = shiftSum s g 1 := by
  have h0s : 0 < s := by omega
  refine Finset.sum_bij (fun γ _ ↦ decAt 0 γ) ?_ ?_ ?_ ?_
  · intro γ hγ
    exact decAt_mem_shiftDomain h0s hγ
  · intro γ₁ hγ₁ γ₂ hγ₂ heq
    rw [mem_shiftDomain_iff] at hγ₁ hγ₂
    ext i
    have hi := congrFun heq i
    dsimp only [decAt] at hi
    split_ifs at hi with h0
    · have h1 : 1 ≤ γ₁ i := hγ₁.1 i (Nat.zero_le _)
      have h2 : 1 ≤ γ₂ i := hγ₂.1 i (Nat.zero_le _)
      omega
    · exact hi
  · intro γ' hγ'
    refine ⟨incAt 0 γ', incAt_mem_shiftDomain h0s (by omega) hγ', ?_⟩
    ext i
    dsimp only [decAt, incAt]
    split_ifs <;> omega
  · intro γ hγ
    rw [mem_shiftDomain_iff] at hγ
    rw [shiftProd, shiftProd]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rcases Nat.eq_zero_or_pos i.val with hi0 | hipos
    · have h0pos : 1 ≤ γ ⟨0, h0s⟩ := hγ.1 ⟨0, h0s⟩ (Nat.zero_le _)
      simp [decAt, hi0, Nat.sub_add_cancel h0pos]
    · have h1 : i.val ≠ 0 := hipos.ne'
      simp [decAt, h1]

private theorem shiftSum_step {s g k : ℕ} (hs : 2 ≤ s) (hsg : s ≤ g) (hk1 : 1 ≤ k)
    (hks : k < s) :
    shiftSum s g k = exactPartSum s ((g : ℤ) - k) + shiftSum s g (k + 1) := by
  let j₀ : Fin (s - 1) := ⟨k - 1, by omega⟩
  have hj0_val : j₀.val = k - 1 := rfl
  have hk_lt_g : 1 ≤ g - k := by omega
  have hcast : (g : ℤ) - k = ((g - k : ℕ) : ℤ) := by omega
  let splitLeft : (Fin s → ℕ) → ℕ := fun γ ↦
    (γ ⟨k - 1, by omega⟩).choose (γ ⟨k, hks⟩) *
      ∏ i ∈ Finset.univ.erase j₀,
        (γ ⟨i.val, by omega⟩).choose (γ ⟨i.val + 1, by omega⟩)
  let splitRight : (Fin s → ℕ) → ℕ := fun γ ↦
    (γ ⟨k - 1, by omega⟩).choose (γ ⟨k, hks⟩ - 1) *
      ∏ i ∈ Finset.univ.erase j₀,
        (γ ⟨i.val, by omega⟩).choose (γ ⟨i.val + 1, by omega⟩)
  have hsplit : ∀ γ ∈ shiftDomain s g k,
      shiftProd s k γ = splitLeft γ + splitRight γ := by
    intro γ hγ
    rw [mem_shiftDomain_iff] at hγ
    have hk_pos : 1 ≤ γ ⟨k, hks⟩ := hγ.1 ⟨k, hks⟩ le_rfl
    obtain ⟨b, hb⟩ := Nat.exists_eq_add_of_le' hk_pos
    rw [shiftProd, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j₀)]
    have hj0_eq : (⟨j₀.val, by omega⟩ : Fin s) = ⟨k - 1, by omega⟩ :=
      Fin.ext hj0_val
    have hj1_eq : (⟨j₀.val + 1, by omega⟩ : Fin s) = ⟨k, hks⟩ :=
      Fin.ext (by change j₀.val + 1 = k; rw [hj0_val]; omega)
    have hif_j0 : j₀.val + 1 = k := by rw [hj0_val]; omega
    have herase :
        (∏ i ∈ Finset.univ.erase j₀,
          (γ ⟨i.val, by omega⟩ + if i.val + 1 = k then 1 else 0).choose
            (γ ⟨i.val + 1, by omega⟩)) =
          ∏ i ∈ Finset.univ.erase j₀,
            (γ ⟨i.val, by omega⟩).choose (γ ⟨i.val + 1, by omega⟩) := by
      refine Finset.prod_congr rfl fun i hi ↦ ?_
      have hne_val : i.val + 1 ≠ k := fun h ↦
        (Finset.mem_erase.mp hi).1 (Fin.ext (by change i.val = k - 1; omega))
      simp [hne_val]
    rw [congrArg γ hj0_eq, congrArg γ hj1_eq, herase]
    simp only [hif_j0, ↓reduceIte]
    have hpascal :
        (γ ⟨k - 1, by omega⟩ + 1).choose (γ ⟨k, hks⟩) =
          (γ ⟨k - 1, by omega⟩).choose (γ ⟨k, hks⟩) +
            (γ ⟨k - 1, by omega⟩).choose (γ ⟨k, hks⟩ - 1) := by
      rw [hb, Nat.choose_succ_succ, add_comm]
      simp
    rw [hpascal, add_mul]
  have hsum_split :
      shiftSum s g k =
        (∑ γ ∈ shiftDomain s g k, splitLeft γ) + ∑ γ ∈ shiftDomain s g k, splitRight γ := by
    rw [shiftSum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl hsplit
  have hleft_eq : ∑ γ ∈ shiftDomain s g k, splitLeft γ = exactPartSum s ((g : ℤ) - k) := by
    have hsplitLeft_eq : ∀ γ, splitLeft γ = tupleAdjChoose γ := by
      intro γ
      dsimp only [splitLeft]
      rw [tupleAdjChoose_def, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j₀)]
      have hj0_eq : (⟨j₀.val, by omega⟩ : Fin s) = ⟨k - 1, by omega⟩ :=
        Fin.ext hj0_val
      have hj1_eq : (⟨j₀.val + 1, by omega⟩ : Fin s) = ⟨k, hks⟩ :=
        Fin.ext (by change j₀.val + 1 = k; rw [hj0_val]; omega)
      rw [congrArg γ hj0_eq, congrArg γ hj1_eq]
    simp_rw [hsplitLeft_eq]
    rw [hcast, exactPartSum_pos hk_lt_g]
    refine (Finset.sum_subset ?_ ?_).symm
    · intro γ hγ
      rw [mem_posNonincSumTuples_iff] at hγ
      rw [mem_shiftDomain_iff]
      refine ⟨fun i _ ↦ hγ.2.1 i, fun i ↦ ?_, hγ.2.2⟩
      have hant : Antitone γ := hγ.1
      have hle := hant (a := (⟨i.val, by omega⟩ : Fin s))
        (b := (⟨i.val + 1, by omega⟩ : Fin s)) (Fin.mk_le_mk.mpr (Nat.le_succ i.val))
      omega
    · intro γ hγ hnot
      rw [mem_shiftDomain_iff] at hγ
      by_contra hnz
      apply hnot
      rw [mem_posNonincSumTuples_iff]
      have hstep_all : ∀ i : Fin (s - 1),
          γ ⟨i.val + 1, by omega⟩ ≤ γ ⟨i.val, by omega⟩ := by
        intro i
        by_cases hik : i.val + 1 = k
        · have hle := hγ.2.1 i
          simp only [hik, ↓reduceIte] at hle
          by_contra hgt
          have heq : γ ⟨i.val, by omega⟩ < γ ⟨i.val + 1, by omega⟩ := by omega
          apply hnz
          rw [tupleAdjChoose_def]
          exact Finset.prod_eq_zero (Finset.mem_univ i) (Nat.choose_eq_zero_of_lt heq)
        · simpa [hik] using hγ.2.1 i
      have hant : Antitone γ := antitone_of_succ_le hstep_all
      refine ⟨hant, fun i ↦ ?_, hγ.2.2⟩
      rcases le_or_gt k i.val with hik | hik
      · exact hγ.1 i hik
      · exact (hγ.1 ⟨k, hks⟩ le_rfl).trans (hant (Fin.mk_le_mk.mpr hik.le))
  have hright_eq : ∑ γ ∈ shiftDomain s g k, splitRight γ = shiftSum s g (k + 1) := by
    refine Finset.sum_bij (fun γ _ ↦ decAt k γ) ?_ ?_ ?_ ?_
    · intro γ hγ
      exact decAt_mem_shiftDomain hks hγ
    · intro γ₁ hγ₁ γ₂ hγ₂ heq
      rw [mem_shiftDomain_iff] at hγ₁ hγ₂
      ext i
      have hi := congrFun heq i
      dsimp only [decAt] at hi
      split_ifs at hi with hik
      · have h1 : 1 ≤ γ₁ i := hγ₁.1 i (by omega)
        have h2 : 1 ≤ γ₂ i := hγ₂.1 i (by omega)
        omega
      · exact hi
    · intro γ' hγ'
      refine ⟨incAt k γ', incAt_mem_shiftDomain hks (by omega) hγ', ?_⟩
      ext i
      dsimp only [decAt, incAt]
      split_ifs <;> omega
    · intro γ hγ
      rw [mem_shiftDomain_iff] at hγ
      dsimp only [splitRight]
      rw [shiftProd, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j₀)]
      have hj0_eq : (⟨j₀.val, by omega⟩ : Fin s) = ⟨k - 1, by omega⟩ :=
        Fin.ext hj0_val
      have hj1_eq : (⟨j₀.val + 1, by omega⟩ : Fin s) = ⟨k, hks⟩ :=
        Fin.ext (by change j₀.val + 1 = k; rw [hj0_val]; omega)
      have hne_k : j₀.val ≠ k := by rw [hj0_val]; omega
      have hfactor :
          (decAt k γ ⟨j₀.val, by omega⟩ + if j₀.val + 1 = k + 1 then 1 else 0).choose
              (decAt k γ ⟨j₀.val + 1, by omega⟩) =
            (γ ⟨k - 1, by omega⟩).choose (γ ⟨k, hks⟩ - 1) := by
        rw [congrArg (decAt k γ) hj0_eq, congrArg (decAt k γ) hj1_eq]
        simp [decAt, hne_k, show k - 1 ≠ k by omega]
      have herase :
          (∏ i ∈ Finset.univ.erase j₀,
            (decAt k γ ⟨i.val, by omega⟩ + if i.val + 1 = k + 1 then 1 else 0).choose
              (decAt k γ ⟨i.val + 1, by omega⟩)) =
            ∏ i ∈ Finset.univ.erase j₀,
              (γ ⟨i.val, by omega⟩).choose (γ ⟨i.val + 1, by omega⟩) := by
        refine Finset.prod_congr rfl fun i hi ↦ ?_
        have hne1 : i.val + 1 ≠ k := fun h ↦
          (Finset.mem_erase.mp hi).1 (Fin.ext (by change i.val = k - 1; omega))
        by_cases hik : i.val = k
        · have hpos_k : 1 ≤ γ ⟨k, hks⟩ := hγ.1 ⟨k, hks⟩ le_rfl
          simp [decAt, hik, Nat.sub_add_cancel hpos_k]
        · simp [decAt, hik, hne1]
      rw [hfactor, herase]
  rw [hsum_split, hleft_eq, hright_eq]

/-- Recurrence for `exactPartSum`: for `1 ≤ g` and `1 ≤ s`,
`G_s(g) = ∑ i ∈ Icc 1 (s - 1), G_s(g - i) + ∑ i ∈ Icc 1 s, G_i(g - s)`. -/
theorem exactPartSum_recurrence {g s : ℕ} (hg : 1 ≤ g) (hs : 1 ≤ s) :
    exactPartSum s (g : ℤ) =
      ∑ i ∈ Finset.Icc 1 (s - 1), exactPartSum s ((g : ℤ) - i) +
        ∑ i ∈ Finset.Icc 1 s, exactPartSum i ((g : ℤ) - s) := by
  rcases eq_or_lt_of_le hs with rfl | hs2
  · simp only [Nat.sub_self, zero_lt_one, Finset.Icc_eq_empty_of_lt, Finset.sum_empty,
      Finset.Icc_self, Nat.cast_one, Finset.sum_singleton, zero_add, exactPartSum_one_of_pos hg]
    rcases eq_or_lt_of_le hg with rfl | hg2
    · simp
    · have hg1 : 1 ≤ g - 1 := by omega
      have hsub : (g : ℤ) - 1 = ((g - 1 : ℕ) : ℤ) := by omega
      rw [hsub, exactPartSum_one_of_pos hg1]
  · have hs_le : 2 ≤ s := hs2
    rcases lt_or_ge g s with hgs | hsg
    · have hemp : ∀ m, m < s → posNonincSumTuples s m = ∅ := by
        intro m hm
        ext δ
        simp only [Finset.notMem_empty, iff_false]
        intro hmem
        rw [mem_posNonincSumTuples_iff] at hmem
        have hsum_ge : s ≤ ∑ i : Fin s, δ i := by
          calc
            s = ∑ _ : Fin s, 1 := by simp
            _ ≤ ∑ i : Fin s, δ i := Finset.sum_le_sum fun i _ ↦ hmem.2.1 i
        omega
      have hL : exactPartSum s (g : ℤ) = 0 := by
        rw [exactPartSum_pos hg, hemp g hgs, Finset.sum_empty]
      have hR1 : ∑ i ∈ Finset.Icc 1 (s - 1), exactPartSum s ((g : ℤ) - i) = 0 := by
        refine Finset.sum_eq_zero fun i hi ↦ ?_
        have hi_mem := Finset.mem_Icc.mp hi
        rcases lt_trichotomy ((g : ℤ) - i) 0 with hn | hz | hp
        · exact exactPartSum_of_neg s hn
        · rw [hz]
          exact exactPartSum_zero_of_ne (by omega)
        · have hsub : (g : ℤ) - i = ((g - i : ℕ) : ℤ) := by omega
          have hpos : 1 ≤ g - i := by omega
          rw [hsub, exactPartSum_pos hpos, hemp (g - i) (by omega), Finset.sum_empty]
      have hR2 : ∑ i ∈ Finset.Icc 1 s, exactPartSum i ((g : ℤ) - s) = 0 := by
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        exact exactPartSum_of_neg i (by omega)
      rw [hL, hR1, hR2, add_zero]
    · have htele : ∀ k, 1 ≤ k → k ≤ s →
          shiftSum s g 1 =
            (∑ i ∈ Finset.Icc 1 (k - 1), exactPartSum s ((g : ℤ) - i)) + shiftSum s g k := by
        intro k hk1 hks
        induction k with
        | zero => omega
        | succ k ih =>
          rcases eq_or_lt_of_le hk1 with hk0 | hkpos
          · have hk0' : k = 0 := by omega
            subst hk0'
            simp
          · have hk1' : 1 ≤ k := Nat.lt_succ_iff.mp hkpos
            have hks' : k < s := Nat.lt_of_succ_le hks
            rw [ih hk1' hks'.le, shiftSum_step hs_le hsg hk1' hks']
            have hIcc : Finset.Icc 1 k = insert k (Finset.Icc 1 (k - 1)) := by
              ext i
              simp only [Finset.mem_Icc, Finset.mem_insert]
              omega
            have hnot : k ∉ Finset.Icc 1 (k - 1) := by
              simp only [Finset.mem_Icc]
              omega
            rw [Nat.add_sub_cancel, hIcc, Finset.sum_insert hnot]
            ring
      have hfin := htele s (by omega) le_rfl
      rw [← shiftSum_zero_eq_one hs_le hsg, shiftSum_zero hg, shiftSum_self hs hsg] at hfin
      exact hfin

/-! ### `n`-step recurrence for `F_n(g)` and the `n`-nacci sequence -/

/-- For `1 ≤ g` and `1 ≤ n`, `finalTypeCountZ n g` satisfies the `n`-step recurrence
`F_n(g) = ∑ i ∈ Icc 1 n, F_n(g - i)`. -/
theorem finalTypeCountZ_recurrence {g n : ℕ} (hg : 1 ≤ g) (hn : 1 ≤ n) :
    finalTypeCountZ n (g : ℤ) =
      ∑ i ∈ Finset.Icc 1 n, finalTypeCountZ n ((g : ℤ) - i) := by
  rw [finalTypeCountZ_eq_sum_exactPartSum hn (g : ℤ)]
  have hrec : ∀ s ∈ Finset.Icc 1 n,
      exactPartSum s (g : ℤ) =
        ∑ i ∈ Finset.Icc 1 (s - 1), exactPartSum s ((g : ℤ) - i) +
          ∑ i ∈ Finset.Icc 1 s, exactPartSum i ((g : ℤ) - s) :=
    fun s hs ↦ exactPartSum_recurrence hg (Finset.mem_Icc.mp hs).1
  rw [Finset.sum_congr rfl hrec, Finset.sum_add_distrib]
  have hswap1 :
      (∑ s ∈ Finset.Icc 1 n, ∑ j ∈ Finset.Icc 1 (s - 1), exactPartSum s ((g : ℤ) - j)) =
        ∑ j ∈ Finset.Icc 1 n, ∑ s ∈ Finset.Icc (j + 1) n, exactPartSum s ((g : ℤ) - j) := by
    have hL :
        (∑ s ∈ Finset.Icc 1 n, ∑ j ∈ Finset.Icc 1 (s - 1), exactPartSum s ((g : ℤ) - j)) =
          ∑ p ∈ (Finset.Icc 1 n ×ˢ Finset.Icc 1 n).filter (fun p ↦ p.2 < p.1),
            exactPartSum p.1 ((g : ℤ) - p.2) := by
      rw [Finset.sum_filter, Finset.sum_product]
      refine Finset.sum_congr rfl fun s hs ↦ ?_
      have hsn := (Finset.mem_Icc.mp hs).2
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext j
      simp only [Finset.mem_Icc, Finset.mem_filter]
      omega
    have hR :
        (∑ j ∈ Finset.Icc 1 n, ∑ s ∈ Finset.Icc (j + 1) n, exactPartSum s ((g : ℤ) - j)) =
          ∑ p ∈ (Finset.Icc 1 n ×ˢ Finset.Icc 1 n).filter (fun p ↦ p.2 < p.1),
            exactPartSum p.1 ((g : ℤ) - p.2) := by
      rw [Finset.sum_filter, Finset.sum_product_right]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj1 := (Finset.mem_Icc.mp hj).1
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext s
      simp only [Finset.mem_Icc, Finset.mem_filter]
      omega
    exact hL.trans hR.symm
  rw [hswap1, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hj_mem := Finset.mem_Icc.mp hj
  have hsplit : Finset.Icc 1 n = Finset.Icc 1 j ∪ Finset.Icc (j + 1) n := by
    ext s
    simp only [Finset.mem_Icc, Finset.mem_union]
    omega
  have hdisj : Disjoint (Finset.Icc 1 j) (Finset.Icc (j + 1) n) := by
    refine Finset.disjoint_left.mpr fun s hs₁ hs₂ ↦ ?_
    simp only [Finset.mem_Icc] at hs₁ hs₂
    omega
  rw [finalTypeCountZ_eq_sum_exactPartSum hn ((g : ℤ) - j), hsplit, Finset.sum_union hdisj,
    add_comm]

/-- Classical diagonal-binomial identity for Fibonacci (`n = 2`), stated on `Nat.kBonacci`:
`Nat.kBonacci 2 (g + 1) = ∑ i ∈ Finset.range (g / 2 + 1), (g - i).choose i`. -/
theorem kBonacci_two_add_one (g : ℕ) :
    Nat.kBonacci 2 (g + 1) = ∑ i ∈ Finset.range (g / 2 + 1), (g - i).choose i := by
  rw [Nat.kBonacci_two_eq_fib, Nat.fib_succ_eq_sum_choose]
  have hant :
      ∑ p ∈ Finset.antidiagonal g, p.1.choose p.2 =
        ∑ i ∈ Finset.range (g + 1), (g - i).choose i := by
    refine (Finset.sum_bij (fun i _ ↦ (g - i, i)) ?_ ?_ ?_ ?_).symm
    · intro i hi
      rw [Finset.mem_antidiagonal]
      have := Finset.mem_range.mp hi
      omega
    · intro i _ j _ h
      exact congrArg Prod.snd h
    · intro p hp
      rw [Finset.mem_antidiagonal] at hp
      refine ⟨p.2, Finset.mem_range.mpr (by omega), ?_⟩
      ext
      · dsimp
        omega
      · rfl
    · intro i _
      rfl
  rw [hant]
  refine (Finset.sum_subset (Finset.range_mono (by omega)) ?_).symm
  intro i hi hnot
  rw [Finset.mem_range] at hi hnot
  exact Nat.choose_eq_zero_of_lt (by omega)

private theorem kBonacci_eq_finalTypeCountZ_sub {n : ℕ} (hn : 1 ≤ n) :
    ∀ m : ℕ, Nat.kBonacci n m = finalTypeCountZ n ((m : ℤ) + 1 - n) := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    rcases lt_trichotomy m (n - 1) with hlt | rfl | hgt
    · rw [Nat.kBonacci_eq_zero_of_lt hlt, finalTypeCountZ_of_neg n (by omega)]
    · rw [Nat.kBonacci_sub_one hn, show (((n - 1 : ℕ) : ℤ) + 1 - n) = 0 by omega,
        finalTypeCountZ_zero]
    · have hnm : n ≤ m := by omega
      set g := m + 1 - n
      have hg : 1 ≤ g := by omega
      have hrec := finalTypeCountZ_recurrence hg hn
      have hg_cast : (g : ℤ) = (m : ℤ) + 1 - n := by omega
      rw [Nat.kBonacci_eq_sum hn hnm, ← hg_cast, hrec]
      refine Finset.sum_bij (fun j _ ↦ m - j) ?_ ?_ ?_ ?_
      · intro j hj
        have hj' := Finset.mem_Ico.mp hj
        rw [Finset.mem_Icc]
        omega
      · intro j₁ hj₁ j₂ hj₂ h
        have hj₁' := Finset.mem_Ico.mp hj₁
        have hj₂' := Finset.mem_Ico.mp hj₂
        omega
      · intro i hi
        have hi' := Finset.mem_Icc.mp hi
        exact ⟨m - i, Finset.mem_Ico.mpr (by omega), by omega⟩
      · intro j hj
        have hj' := Finset.mem_Ico.mp hj
        rw [ih j hj'.2]
        have hsub : (g : ℤ) - ((m - j : ℕ) : ℤ) = (j : ℤ) + 1 - n := by omega
        rw [hsub]

/-- For `1 ≤ g` and `1 ≤ n`, `finalTypeCount n g = Nat.kBonacci n (g + n - 1)`. -/
theorem finalTypeCount_eq_kBonacci {g n : ℕ} (hg : 1 ≤ g) (hn : 1 ≤ n) :
    finalTypeCount n g = Nat.kBonacci n (g + n - 1) := by
  rw [kBonacci_eq_finalTypeCountZ_sub hn (g + n - 1)]
  have hcast : ((g + n - 1 : ℕ) : ℤ) + 1 - n = (g : ℤ) := by omega
  rw [hcast, finalTypeCountZ_natCast]

/-- Main theorem: for `1 ≤ g` and `1 ≤ n`,
`Nat.kBonacci n (g + n - 1) = ∑ δ ∈ nonincSumTuples n g, tupleAdjChoose δ`. -/
theorem kBonacci_add_sub_one_eq_sum_nonincSumTuples {g n : ℕ} (hg : 1 ≤ g) (hn : 1 ≤ n) :
    Nat.kBonacci n (g + n - 1) = ∑ δ ∈ nonincSumTuples n g, tupleAdjChoose δ := by
  rw [← finalTypeCount_eq_kBonacci hg hn, finalTypeCount_eq_sum_nonincSumTuples hg hn]

/-- Specialization `n = g`: `Nat.kBonacci g (g + g - 1) = 2 ^ (g - 1)` for `1 ≤ g`. -/
theorem kBonacci_two_mul_sub_one {g : ℕ} (hg : 1 ≤ g) :
    Nat.kBonacci g (g + g - 1) = 2 ^ (g - 1) := by
  rw [← finalTypeCount_eq_kBonacci hg hg, finalTypeCount_self hg]

/-- Alternative derivation of `∑ δ : g.Partition, prodAdjChoose (sortedParts δ) = 2 ^ (g - 1)`
via the `n = g` specialization of `kBonacci_add_sub_one_eq_sum_nonincSumTuples`. -/
theorem sum_partition_prodAdjChoose_via_kBonacci {g : ℕ} (hg : 1 ≤ g) :
    ∑ δ : g.Partition, prodAdjChoose (sortedParts δ) = 2 ^ (g - 1) := by
  have heq :
      ∑ δ ∈ nonincSumTuples g g, tupleAdjChoose δ =
        ∑ δ : g.Partition, prodAdjChoose (sortedParts δ) := by
    rw [← Finset.sum_coe_sort (nonincSumTuples g g) tupleAdjChoose]
    let hle : g.Partition ≃ {p : g.Partition // p.parts.card ≤ g} :=
      { toFun := fun p ↦ ⟨p, p.card_parts_le⟩
        invFun := fun p ↦ p.1
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    refine (Fintype.sum_equiv (hle.trans (partitionLeEquivNoninc g g)) _ _ fun p ↦ ?_).symm
    dsimp only [Equiv.trans_apply, hle, partitionLeEquivNoninc]
    exact (tupleAdjChoose_padListToTuple (by rw [sortedParts_length]; exact p.card_parts_le)).symm
  rw [← heq, ← kBonacci_add_sub_one_eq_sum_nonincSumTuples hg hg, kBonacci_two_mul_sub_one hg]

end Papers.arxiv_2601_17401
