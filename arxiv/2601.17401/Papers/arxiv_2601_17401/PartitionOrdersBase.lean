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

public import Papers.arxiv_2601_17401.FinalTypes
public import TauCeti.Combinatorics.Enumerative.Partition.Dominance

/-!
# Partition Orders: Core Definitions, Maximal Final Types, and Extension Invariance

This module lays the foundation for Section 4 of Dušan Dragutinović, *An identity relating
$n$-nacci numbers, partitions, and products of binomial coefficients* (`arXiv:2601.17401`), and is
re-exported by `Papers.arxiv_2601_17401.PartitionOrders`.

## Main declarations

* `Papers.arxiv_2601_17401.FinalTypeLe`, `Papers.arxiv_2601_17401.maxFinalType`, and
  `Papers.arxiv_2601_17401.finalTypeLe_iff_maxFinalType_le`: the final-type order `≤_{ft}` and
  its characterization via the pointwise-maximal realizing final type.
* `Papers.arxiv_2601_17401.PartialPartitionLe` and
  `Papers.arxiv_2601_17401.partialPartitionLe_iff_exists_fiber`: the grouping order `≤_{pp}` and
  its function-fiber characterization.
* `Papers.arxiv_2601_17401.RightDominanceLe` and `Papers.arxiv_2601_17401.LeftDominanceLe`:
  right and left dominance orders `≤_{do}` and `≤_{do'}`, together with
  `leftDominanceLe_iff_dominates` and `rightDominanceLe_iff_leftDominanceLe_of_length_eq`.
* `Papers.arxiv_2601_17401.extendPartition` and
  `Papers.arxiv_2601_17401.finalTypeLe_extend_iff`: invariance of `FinalTypeLe` under prepending
  a large part `h` and appending a small part `f`.

## Source correspondence

* Section 4, opening definitions of `≤_{ft}`, `≤_{pp}`, `≤_{do}`, and `≤_{do'}`.
* Lemma `lemma:extension_delta` (`finalTypeLe_extend_iff`).
-/

public section

open scoped Finset List

namespace Papers.arxiv_2601_17401

/-! ### Helper lemmas on `sortedParts` and `FinalType` decidability -/

section Helpers

/-- For `1 ≤ g`, `sortedParts δ` is nonempty. -/
theorem sortedParts_ne_nil {g : ℕ} (hg : 1 ≤ g) (δ : g.Partition) :
    sortedParts δ ≠ [] := fun hnil ↦ by have := sortedParts_eq_nil_iff.mp hnil; omega

/-- For `1 ≤ g`, `sortedParts δ` has positive length. -/
theorem sortedParts_length_pos {g : ℕ} (hg : 1 ≤ g) (δ : g.Partition) :
    0 < (sortedParts δ).length :=
  List.length_pos_of_ne_nil (sortedParts_ne_nil hg δ)

private theorem sort_ge_eq_self {l : List ℕ} (hl : l.Pairwise (· ≥ ·)) :
    (l : Multiset ℕ).sort (· ≥ ·) = l := by
  rw [Multiset.coe_sort]; exact List.mergeSort_eq_self (r := (· ≥ ·)) hl

private theorem sum_drop_sub_eq_sum_reverse_take (l : List ℕ) (s : ℕ) :
    (l.drop (l.length - s)).sum = (l.reverse.take s).sum := by
  have hsplit : l.reverse =
      (l.drop (l.length - s)).reverse ++ (l.take (l.length - s)).reverse := by
    rw [← List.reverse_append, List.take_append_drop]
  rcases le_or_gt l.length s with hls | hsl
  · rw [Nat.sub_eq_zero_of_le hls, List.drop_zero, List.take_of_length_le (by simpa using hls),
      List.sum_reverse]
  · have hlen : (l.drop (l.length - s)).reverse.length = s := by simp [List.length_drop]; omega
    rw [hsplit, List.take_append_of_le_length hlen.ge, List.take_of_length_le hlen.le,
      List.sum_reverse]

/-- Suffix sums of `sortedParts δ` equal `g` minus the corresponding prefix sum. -/
theorem drop_sum_eq_sub_take_sum {g : ℕ} (δ : g.Partition) (k : ℕ) :
    ((sortedParts δ).drop k).sum = g - ((sortedParts δ).take k).sum := by
  have h := List.sum_take_add_sum_drop (sortedParts δ) k; rw [sortedParts_sum δ] at h; omega

private theorem drop_sum_antitone (l : List ℕ) : Antitone (fun j ↦ (l.drop j).sum) :=
  antitone_nat_of_succ_le fun j ↦ by
    rcases lt_or_ge j l.length with hj | hj
    · rw [List.drop_eq_getElem_cons hj, List.sum_cons]; exact Nat.le_add_left _ _
    · rw [List.drop_of_length_le (by omega), List.drop_of_length_le hj]

/-- Suffix sums of `sortedParts δ` are non-increasing in the drop index. -/
theorem sortedParts_drop_sum_antitone {g : ℕ} (δ : g.Partition) :
    Antitone (fun j ↦ ((sortedParts δ).drop j).sum) :=
  drop_sum_antitone (sortedParts δ)

private theorem list_drop_sum_lt_sum_of_pos {l : List ℕ} (hpos : ∀ x ∈ l, 0 < x)
    {j : ℕ} (hj : 0 < j) (hjl : l ≠ []) : (l.drop j).sum < l.sum := by
  have h0 : (l.drop 1).sum < l.sum := by
    rw [← List.cons_head_tail hjl, List.drop_one, List.tail_cons, List.sum_cons]
    have := hpos _ (List.head_mem hjl); omega
  exact Nat.lt_of_le_of_lt (drop_sum_antitone l hj) h0

/-- Dropping at least one part from a partition of `g ≥ 1` strictly decreases the sum. -/
theorem sortedParts_drop_sum_lt {g : ℕ} (hg : 1 ≤ g) (δ : g.Partition) {j : ℕ} (hj : 0 < j) :
    ((sortedParts δ).drop j).sum < g := by
  simpa [sortedParts_sum δ] using
    list_drop_sum_lt_sum_of_pos (fun _ hx ↦ sortedParts_pos δ hx) hj (sortedParts_ne_nil hg δ)

private theorem list_pairwise_getElem_ge {l : List ℕ} (hl : l.Pairwise (· ≥ ·))
    {i j : ℕ} (hi : i < l.length) (hj : j < l.length) (hij : i ≤ j) : l[j] ≤ l[i] := by
  rcases eq_or_lt_of_le hij with rfl | hlt
  · exact le_rfl
  · exact List.Pairwise.rel_getElem_of_lt hi hj hl hlt

private theorem list_getLast_le_of_mem {l : List ℕ} (hl : l.Pairwise (· ≥ ·))
    (hne : l ≠ []) {x : ℕ} (hx : x ∈ l) : l.getLast hne ≤ x := by
  rcases List.mem_iff_getElem.mp hx with ⟨i, hi, rfl⟩
  rw [List.getLast_eq_getElem]
  exact list_pairwise_getElem_ge hl hi (Nat.pred_lt_of_lt (List.length_pos_of_ne_nil hne))
    (Nat.le_pred_of_lt hi)

private theorem list_le_head_of_mem {l : List ℕ} (hl : l.Pairwise (· ≥ ·))
    (hne : l ≠ []) {x : ℕ} (hx : x ∈ l) : x ≤ l.head hne := by
  rcases List.mem_iff_getElem.mp hx with ⟨i, hi, rfl⟩
  rw [List.head_eq_getElem]
  exact list_pairwise_getElem_ge hl (List.length_pos_of_ne_nil hne) hi (Nat.zero_le i)

private theorem drop_append_eq_of_le {α : Type*} {l₁ l₂ : List α} {j : ℕ}
    (hj : j ≤ l₁.length) : (l₁ ++ l₂).drop j = l₁.drop j ++ l₂ := by
  rw [List.drop_append, Nat.sub_eq_zero_of_le hj, List.drop_zero]

private theorem drop_append_eq_of_ge {α : Type*} {l₁ l₂ : List α} {j : ℕ}
    (hj : l₁.length ≤ j) : (l₁ ++ l₂).drop j = l₂.drop (j - l₁.length) := by
  rw [List.drop_append, List.drop_of_length_le hj, List.nil_append]

end Helpers

namespace FinalType

/-- Decidable pointwise order `≤` on `FinalType g`, checked on `Fin (g + 1)`. -/
instance instDecidableLE (g : ℕ) : DecidableRel (@LE.le (FinalType g) _) := fun ν₁ ν₂ ↦
  decidable_of_iff (∀ i : Fin (g + 1), ν₁ i ≤ ν₂ i) (by
    rw [FinalType.le_iff_forall_le_g]
    exact ⟨fun h i hi ↦ h ⟨i, Nat.lt_succ_of_le hi⟩, fun h ⟨i, hi⟩ ↦ h i (Nat.lt_succ_iff.mp hi)⟩)

end FinalType

/-! ### Final-type partial order and pointwise-maximal final type -/

section FinalTypeOrder

/-- The final-type partial order `δ ≤_{ft} δ'` on `g.Partition`: every final type `ν` of length
`g` with fixed index `0` and partition `δ` is pointwise dominated by some final type `ν'` with
fixed index `0` and partition `δ'`. -/
def FinalTypeLe {g : ℕ} (δ δ' : g.Partition) : Prop :=
  ∀ ν : FinalType g, HasPartitionWith g 0 δ ν →
    ∃ ν' : FinalType g, HasPartitionWith g 0 δ' ν' ∧ ν ≤ ν'

theorem finalTypeLe_def {g : ℕ} (δ δ' : g.Partition) :
    FinalTypeLe δ δ' ↔
      ∀ ν : FinalType g, HasPartitionWith g 0 δ ν →
        ∃ ν' : FinalType g, HasPartitionWith g 0 δ' ν' ∧ ν ≤ ν' :=
  Iff.rfl

/-- `FinalTypeLe` is decidable for every `g : ℕ`. -/
instance instDecidableRelFinalTypeLe {g : ℕ} : DecidableRel (@FinalTypeLe g) := fun δ δ' ↦
  decidable_of_iff' _ (finalTypeLe_def δ δ')

@[refl]
theorem finalTypeLe_refl {g : ℕ} (δ : g.Partition) : FinalTypeLe δ δ := fun ν hν ↦ ⟨ν, hν, le_rfl⟩

@[trans]
theorem finalTypeLe_trans {g : ℕ} {δ₁ δ₂ δ₃ : g.Partition}
    (h₁₂ : FinalTypeLe δ₁ δ₂) (h₂₃ : FinalTypeLe δ₂ δ₃) : FinalTypeLe δ₁ δ₃ := fun ν₁ hν₁ ↦ by
  obtain ⟨ν₂, hν₂, hle₁₂⟩ := h₁₂ ν₁ hν₁; obtain ⟨ν₃, hν₃, hle₂₃⟩ := h₂₃ ν₂ hν₂
  exact ⟨ν₃, hν₃, hle₁₂.trans hle₂₃⟩

private def maxFinalTypeListFun : List ℕ → ℕ → ℕ
  | [], _ => 0
  | a :: t, i =>
    if i ≤ t.sum then maxFinalTypeListFun t i
    else min ((t.drop 1).sum + min (i - t.sum) a) t.sum

private theorem maxFinalTypeListFun_zero (L : List ℕ) : maxFinalTypeListFun L 0 = 0 := by
  induction L with
  | nil => rfl
  | cons _ t ih => simp only [maxFinalTypeListFun, Nat.zero_le, ↓reduceIte]; exact ih

private theorem maxFinalTypeListFun_eq_of_ge :
    ∀ {L : List ℕ}, L.Pairwise (· ≥ ·) → ∀ {i : ℕ}, L.sum ≤ i →
      maxFinalTypeListFun L i = (L.drop 1).sum
  | [], _, _, _ => by simp [maxFinalTypeListFun]
  | a :: t, hL, i, hi => by
    rw [List.pairwise_cons] at hL; rcases hL with ⟨ha_ge, ht⟩
    simp only [List.sum_cons] at hi
    simp only [maxFinalTypeListFun, List.drop_succ_cons, List.drop_zero]
    split_ifs with hit
    · have ha0 : a = 0 := by omega
      have ht0 : t.sum = 0 := List.sum_eq_zero_iff.mpr fun x hx ↦ by have := ha_ge x hx; omega
      have hdrop0 : (t.drop 1).sum = 0 := by
        have := drop_sum_antitone t (Nat.zero_le 1); simp only [List.drop_zero] at this; omega
      rw [maxFinalTypeListFun_eq_of_ge ht (by omega)]; omega
    · rw [Nat.min_eq_right (by omega : a ≤ i - t.sum)]
      cases t with
      | nil => simp
      | cons b u =>
        have := ha_ge b (by simp)
        simp only [List.drop_succ_cons, List.drop_zero, List.sum_cons]
        exact Nat.min_eq_right (by omega)

private theorem maxFinalTypeListFun_mono_step :
    ∀ {L : List ℕ}, L.Pairwise (· ≥ ·) → ∀ i : ℕ,
      maxFinalTypeListFun L i ≤ maxFinalTypeListFun L (i + 1) ∧
        maxFinalTypeListFun L (i + 1) ≤ maxFinalTypeListFun L i + 1
  | [], _, _ => by simp [maxFinalTypeListFun]
  | a :: t, hL, i => by
    have ht := (List.pairwise_cons.mp hL).2; simp only [maxFinalTypeListFun]
    split_ifs with h1 h2 h2
    · exact maxFinalTypeListFun_mono_step ht i
    · have hit : i = t.sum := by omega
      subst hit; rw [maxFinalTypeListFun_eq_of_ge ht le_rfl]
      have : (t.drop 1).sum ≤ t.sum := by simpa using drop_sum_antitone t (Nat.zero_le 1)
      omega
    · omega
    · omega

private theorem maxFinalTypeListFun_drop_sum :
    ∀ {L : List ℕ}, L.Pairwise (· ≥ ·) → ∀ {j : ℕ}, j < L.length →
      maxFinalTypeListFun L (L.drop j).sum = (L.drop (j + 1)).sum
  | [], _, _, hj => by simp at hj
  | a :: t, hL, 0, _ => by simpa using maxFinalTypeListFun_eq_of_ge hL le_rfl
  | a :: t, hL, j + 1, hj => by
    have hle : (t.drop j).sum ≤ t.sum := by simpa using drop_sum_antitone t (Nat.zero_le j)
    simp only [List.drop_succ_cons, maxFinalTypeListFun, hle, ↓reduceIte]
    exact maxFinalTypeListFun_drop_sum (List.pairwise_cons.mp hL).2 (Nat.lt_of_succ_lt_succ hj)

private theorem maxFinalTypeListFun_drop_sum_add :
    ∀ {L : List ℕ}, L.Pairwise (· ≥ ·) → ∀ {j : ℕ}, 1 ≤ j → ∀ (hj : j < L.length),
      ∀ {t : ℕ}, t ≤ L[j - 1]'(by omega) →
        maxFinalTypeListFun L ((L.drop j).sum + t) = (L.drop (j + 1)).sum + min t (L[j]'hj)
  | [], _, _, _, hj, _, _ => by simp at hj
  | [_], _, _, hj1, hj2, _, _ => by simp at hj2; omega
  | a :: b :: u, hL, 1, _, _, t, ht => by
    have hba : b ≤ a := (List.pairwise_cons.mp hL).1 b (by simp)
    simp only [List.drop_succ_cons, List.drop_zero, Nat.sub_self, List.getElem_cons_zero,
      List.getElem_cons_succ] at ht ⊢
    rcases Nat.eq_zero_or_pos t with rfl | htpos
    · rw [Nat.add_zero]; simpa using maxFinalTypeListFun_drop_sum hL (j := 1) (by simp)
    · rw [maxFinalTypeListFun]; split_ifs with hle
      · omega
      · simp only [List.drop_succ_cons, List.drop_zero, List.sum_cons]
        rw [Nat.add_sub_cancel_left, Nat.min_eq_left ht]; omega
  | a :: b :: u, hL, j + 2, _, hj, t, ht => by
    have hj' : j + 1 < (b :: u).length := by simp at hj ⊢; omega
    have ht' : t ≤ (b :: u)[j]'(by omega) := by simpa using ht
    have hsum_le : ((b :: u).drop (j + 1)).sum + t ≤ (b :: u).sum := by
      have hprev : ((b :: u).drop j).sum ≤ (b :: u).sum := by
        simpa using drop_sum_antitone (b :: u) (Nat.zero_le j)
      rw [List.drop_eq_getElem_cons (by omega : j < (b :: u).length), List.sum_cons] at hprev; omega
    rw [List.drop_succ_cons (a := a), maxFinalTypeListFun]; split_ifs
    simpa using maxFinalTypeListFun_drop_sum_add (List.pairwise_cons.mp hL).2 (by omega) hj' ht'

private theorem le_maxFinalTypeListFun_of_checkpoints {g : ℕ} (ν : FinalType g) :
    ∀ {L : List ℕ}, L.Pairwise (· ≥ ·) → L.sum ≤ g →
      (∀ j < L.length, ν (L.drop j).sum ≤ (L.drop (j + 1)).sum) →
      ∀ i ≤ L.sum, ν i ≤ maxFinalTypeListFun L i
  | [], _, _, _, i, hi => by
    have hi0 : i = 0 := Nat.eq_zero_of_le_zero hi; subst hi0; simp [maxFinalTypeListFun]
  | a :: t, hL, hsum, hchk, i, hi => by
    rw [List.sum_cons] at hsum hi; rw [maxFinalTypeListFun]; split_ifs with hit
    · exact le_maxFinalTypeListFun_of_checkpoints ν (List.pairwise_cons.mp hL).2 (by omega)
        (fun k hk ↦ by simpa using hchk (k + 1) (Nat.succ_lt_succ hk)) i hit
    · have htop : ν i ≤ t.sum :=
        (ν.mono hi).trans (by simpa using hchk 0 (by simp))
      have hprev : ν t.sum ≤ (t.drop 1).sum := by
        cases t with | nil => simp | cons _ _ => simpa using hchk 1 (by simp)
      have hadd := ν.apply_add_le t.sum (i - t.sum)
      rw [Nat.add_sub_of_le (by omega : t.sum ≤ i)] at hadd
      rw [Nat.min_eq_left (by omega : i - t.sum ≤ a)]
      exact le_min (by omega) htop

/-- The pointwise-maximal final type of length `g` having fixed index `0` and partition `δ`. -/
def maxFinalType {g : ℕ} (δ : g.Partition) : FinalType g :=
  FinalType.ofFun (maxFinalTypeListFun (sortedParts δ)) (maxFinalTypeListFun_zero _)
    fun i _ ↦ maxFinalTypeListFun_mono_step (sortedParts_pairwise δ) i

private theorem maxFinalType_apply_eq {g : ℕ} (δ : g.Partition) {i : ℕ} (hi : i ≤ g) :
    maxFinalType δ i = maxFinalTypeListFun (sortedParts δ) i :=
  FinalType.ofFun_apply_of_le _ _ _ hi

/-- At each suffix-sum checkpoint, `maxFinalType δ` takes the next suffix-sum value. -/
theorem maxFinalType_drop_sum {g : ℕ} (δ : g.Partition) {j : ℕ}
    (hj : j < (sortedParts δ).length) :
    maxFinalType δ ((sortedParts δ).drop j).sum = ((sortedParts δ).drop (j + 1)).sum := by
  have hle : ((sortedParts δ).drop j).sum ≤ g := by
    simpa [sortedParts_sum δ] using drop_sum_antitone (sortedParts δ) (Nat.zero_le j)
  rw [maxFinalType_apply_eq δ hle]
  exact maxFinalTypeListFun_drop_sum (sortedParts_pairwise δ) hj

/-- Evaluating `maxFinalType δ` at `t` steps past checkpoint `j` (`1 ≤ j < length`,
`t ≤ (sortedParts δ)[j - 1]`). -/
theorem maxFinalType_drop_sum_add {g : ℕ} (δ : g.Partition) {j t : ℕ}
    (hj1 : 1 ≤ j) (hj2 : j < (sortedParts δ).length)
    (ht : t ≤ (sortedParts δ)[j - 1]'(by omega)) :
    maxFinalType δ (((sortedParts δ).drop j).sum + t) =
      ((sortedParts δ).drop (j + 1)).sum + min t ((sortedParts δ)[j]'hj2) := by
  have hprev : ((sortedParts δ).drop (j - 1)).sum ≤ g := by
    simpa [sortedParts_sum δ] using drop_sum_antitone (sortedParts δ) (Nat.zero_le (j - 1))
  have hstep : ((sortedParts δ).drop (j - 1)).sum =
      (sortedParts δ)[j - 1] + ((sortedParts δ).drop j).sum := by
    rw [List.drop_eq_getElem_cons (by omega : j - 1 < (sortedParts δ).length), List.sum_cons,
      Nat.sub_add_cancel hj1]
  rw [maxFinalType_apply_eq δ (by omega)]
  exact maxFinalTypeListFun_drop_sum_add (sortedParts_pairwise δ) hj1 hj2 ht

/-- At `g ≥ 1`, `maxFinalType δ g` equals `g - δ₁`, the sum of all parts after the largest. -/
theorem maxFinalType_at_g {g : ℕ} (hg : 1 ≤ g) (δ : g.Partition) :
    maxFinalType δ g = g - (sortedParts δ)[0]'(sortedParts_length_pos hg δ) := by
  have hlen := sortedParts_length_pos hg δ
  have hsp : (sortedParts δ).sum = (sortedParts δ)[0]'hlen + ((sortedParts δ).drop 1).sum := by
    simpa using congrArg List.sum (List.drop_eq_getElem_cons hlen)
  rw [sortedParts_sum δ] at hsp
  have hdrop := maxFinalType_drop_sum δ hlen
  rw [List.drop_zero, sortedParts_sum δ, show (0 : ℕ) + 1 = 1 from rfl] at hdrop
  rw [hdrop]; omega

/-- `maxFinalType δ` has fixed index `0` and associated partition `δ`. -/
theorem hasPartitionWith_maxFinalType {g : ℕ} (δ : g.Partition) :
    HasPartitionWith g 0 δ (maxFinalType δ) := by
  rw [hasPartitionWith_iff (Nat.zero_le g) δ]
  refine ⟨fun i hi ↦ by simp [Nat.eq_zero_of_le_zero hi], fun j ↦ ?_⟩
  simp [maxFinalType_drop_sum δ j.isLt]

/-- A final type `ν` is pointwise `≤ maxFinalType δ` iff it is bounded above by the next suffix
sum at every checkpoint of `δ`. -/
theorem le_maxFinalType_iff {g : ℕ} {ν : FinalType g} {δ : g.Partition} :
    ν ≤ maxFinalType δ ↔
      ∀ j : Fin (sortedParts δ).length,
        ν ((sortedParts δ).drop j.val).sum ≤ ((sortedParts δ).drop (j.val + 1)).sum := by
  constructor
  · intro hle j; exact (hle _).trans_eq (maxFinalType_drop_sum δ j.isLt)
  · intro hchk; rw [FinalType.le_iff_forall_le_g]; intro i hi; rw [maxFinalType_apply_eq δ hi]
    exact le_maxFinalTypeListFun_of_checkpoints ν (sortedParts_pairwise δ)
      (sortedParts_sum δ).le (fun j hj ↦ hchk ⟨j, hj⟩) i (by simpa [sortedParts_sum δ] using hi)

/-- Every final type realizing `(0, δ)` is pointwise bounded above by `maxFinalType δ`. -/
theorem le_maxFinalType_of_hasPartitionWith {g : ℕ} {ν : FinalType g} {δ : g.Partition}
    (h : HasPartitionWith g 0 δ ν) : ν ≤ maxFinalType δ := by
  rw [le_maxFinalType_iff]
  have hc := ((hasPartitionWith_iff (Nat.zero_le g) δ ν).mp h).2
  intro j; simpa using (hc j).le

/-- Characterization of `FinalTypeLe`: `δ ≤_{ft} δ'` iff `maxFinalType δ ≤ maxFinalType δ'`. -/
theorem finalTypeLe_iff_maxFinalType_le {g : ℕ} {δ δ' : g.Partition} :
    FinalTypeLe δ δ' ↔ maxFinalType δ ≤ maxFinalType δ' := by
  constructor
  · intro h; obtain ⟨ν', hν', hle⟩ := h (maxFinalType δ) (hasPartitionWith_maxFinalType δ)
    exact hle.trans (le_maxFinalType_of_hasPartitionWith hν')
  · intro hle ν hν
    exact ⟨maxFinalType δ', hasPartitionWith_maxFinalType δ',
      (le_maxFinalType_of_hasPartitionWith hν).trans hle⟩

theorem finalTypeLe_antisymm {g : ℕ} {δ δ' : g.Partition}
    (h₁ : FinalTypeLe δ δ') (h₂ : FinalTypeLe δ' δ) : δ = δ' := by
  rw [finalTypeLe_iff_maxFinalType_le] at h₁ h₂
  have heq : maxFinalType δ = maxFinalType δ' := le_antisymm h₁ h₂
  have h₁' := (hasPartitionWith_def g 0 δ (maxFinalType δ)).mp (hasPartitionWith_maxFinalType δ)
  have h₂' := (hasPartitionWith_def g 0 δ' (maxFinalType δ')).mp (hasPartitionWith_maxFinalType δ')
  rw [heq] at h₁'; exact Nat.Partition.ext (h₁'.2.symm.trans h₂'.2)

/-- `FinalTypeLe` is a partial order on `g.Partition`. -/
instance instIsPartialOrderFinalTypeLe {g : ℕ} : IsPartialOrder g.Partition FinalTypeLe where
  refl := finalTypeLe_refl; trans _ _ _ := finalTypeLe_trans; antisymm _ _ := finalTypeLe_antisymm

end FinalTypeOrder

/-! ### Partial-partition order `≤_{pp}` -/

section PartialPartitionOrder

/-- `PartialPartitionLe δ δ'` (`δ ≤_{pp} δ'`) holds when `δ` is obtained by grouping nonempty
collections of parts of `δ'`. -/
def PartialPartitionLe {g : ℕ} (δ δ' : g.Partition) : Prop :=
  ∃ G : Multiset (Multiset ℕ),
    (∀ m ∈ G, m ≠ 0) ∧ G.join = δ'.parts ∧ G.map Multiset.sum = δ.parts

theorem partialPartitionLe_def {g : ℕ} (δ δ' : g.Partition) :
    PartialPartitionLe δ δ' ↔
      ∃ G : Multiset (Multiset ℕ),
        (∀ m ∈ G, m ≠ 0) ∧ G.join = δ'.parts ∧ G.map Multiset.sum = δ.parts :=
  Iff.rfl

private theorem exists_list_of_multiset_map_eq :
    ∀ (l : List ℕ) (G : Multiset (Multiset ℕ)),
      G.map Multiset.sum = (l : Multiset ℕ) →
        ∃ L : List (Multiset ℕ), (L : Multiset (Multiset ℕ)) = G ∧ L.map Multiset.sum = l
  | [], G, hG => ⟨[], by simp [Multiset.map_eq_zero.mp hG], rfl⟩
  | a :: l, G, hG => by
    rcases Multiset.mem_map.mp (by simp [hG] : a ∈ G.map Multiset.sum) with ⟨m, hmG, hmsum⟩
    have hG' : (G.erase m).map Multiset.sum = (l : Multiset ℕ) := by
      rw [Multiset.map_erase_of_mem _ _ hmG, hG, hmsum]
      change (a ::ₘ (l : Multiset ℕ)).erase a = (l : Multiset ℕ)
      exact Multiset.erase_cons_head a _
    obtain ⟨L, hLG, hLmap⟩ := exists_list_of_multiset_map_eq l (G.erase m) hG'
    refine ⟨m :: L, ?_, by simp [hmsum, hLmap]⟩
    change m ::ₘ (L : Multiset (Multiset ℕ)) = G; rw [hLG, Multiset.cons_erase hmG]

private theorem exists_equiv_of_perm {α : Type*} :
    ∀ {l₁ l₂ : List α}, l₁.Perm l₂ →
      ∃ e : Fin l₂.length ≃ Fin l₁.length, ∀ k : Fin l₂.length, l₂[k.val] = l₁[(e k).val]
  | _, _, .nil => ⟨Equiv.refl _, fun k ↦ Fin.elim0 k⟩
  | _, _, .cons x h => by
    obtain ⟨e, he⟩ := exists_equiv_of_perm h
    let f : Fin (x :: _).length ≃ Fin (x :: _).length :=
      { toFun := Fin.cases 0 (fun k ↦ (e k).succ), invFun := Fin.cases 0 (fun k ↦ (e.symm k).succ)
        left_inv := fun k ↦ Fin.cases (by simp) (fun k ↦ by simp) k
        right_inv := fun k ↦ Fin.cases (by simp) (fun k ↦ by simp) k }
    exact ⟨f, fun k ↦ Fin.cases (by simp [f]) (fun k ↦ by simpa [f] using he k) k⟩
  | _, _, .swap x y l => by
    let g : Fin (y :: x :: l).length → Fin (x :: y :: l).length := fun ⟨k, hk⟩ ↦
      ⟨if k = 0 then 1 else if k = 1 then 0 else k, by simp at hk ⊢; split_ifs <;> omega⟩
    let g' : Fin (x :: y :: l).length → Fin (y :: x :: l).length := fun ⟨k, hk⟩ ↦
      ⟨if k = 0 then 1 else if k = 1 then 0 else k, by simp at hk ⊢; split_ifs <;> omega⟩
    let f : Fin (y :: x :: l).length ≃ Fin (x :: y :: l).length :=
      { toFun := g, invFun := g'
        left_inv := fun ⟨k, hk⟩ ↦ by rcases k with _ | _ | k <;> rfl
        right_inv := fun ⟨k, hk⟩ ↦ by rcases k with _ | _ | k <;> rfl }
    exact ⟨f, fun ⟨k, hk⟩ ↦ by rcases k with _ | _ | k <;> rfl⟩
  | _, _, .trans h₁ h₂ => by
    obtain ⟨e₁, he₁⟩ := exists_equiv_of_perm h₁; obtain ⟨e₂, he₂⟩ := exists_equiv_of_perm h₂
    exact ⟨e₂.trans e₁, fun k ↦ (he₂ k).trans (he₁ (e₂ k))⟩

private theorem list_sum_eq_fin_sum (a : List ℕ) : a.sum = ∑ j : Fin a.length, a[j.val] := by
  induction a with
  | nil => simp
  | cons _ _ ih =>
    simp only [List.sum_cons, List.length_cons, Fin.sum_univ_succ, Fin.val_zero,
      List.getElem_cons_zero, Fin.val_succ, List.getElem_cons_succ, ih]

private theorem exists_fiber_of_flatten :
    ∀ (LL : List (List ℕ)),
      ∃ idx : Fin LL.flatten.length → Fin LL.length,
        ∀ i : Fin LL.length,
          LL[i.val].sum = ∑ k ∈ Finset.univ.filter (idx · = i), LL.flatten[k.val]
  | [] => ⟨fun k ↦ Fin.elim0 k, fun i ↦ Fin.elim0 i⟩
  | a :: LL => by
    obtain ⟨idx', hidx'⟩ := exists_fiber_of_flatten LL
    have hlen : (a :: LL).flatten.length = a.length + LL.flatten.length := by simp
    let idx : Fin (a :: LL).flatten.length → Fin (a :: LL).length := fun k ↦
      if hk : k.val < a.length then 0
      else (idx' ⟨k.val - a.length, by have := Nat.lt_of_lt_of_eq k.isLt hlen; omega⟩).succ
    refine ⟨idx, fun i ↦ Fin.cases ?_ (fun i' ↦ ?_) i⟩
    · have hbij : ∑ k ∈ Finset.univ.filter (idx · = 0), (a :: LL).flatten[k.val] =
          ∑ j : Fin a.length, a[j.val] := Finset.sum_bij
        (fun k hk ↦ ⟨k.val, by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, idx] at hk
          split_ifs at hk with h
          · exact h
          · exact absurd hk (Fin.succ_ne_zero _)⟩)
        (fun _ _ ↦ by simp) (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
        (fun j _ ↦ ⟨⟨j.val, by rw [hlen]; omega⟩, by simp [idx, j.isLt], by simp⟩)
        (fun k hk ↦ by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, idx] at hk
          split_ifs at hk with h
          · exact List.getElem_append_left h
          · exact absurd hk (Fin.succ_ne_zero _))
      rw [hbij, ← list_sum_eq_fin_sum a]; simp
    · have hbij : ∑ k ∈ Finset.univ.filter (idx · = i'.succ), (a :: LL).flatten[k.val] =
          ∑ j ∈ Finset.univ.filter (idx' · = i'), LL.flatten[j.val] := Finset.sum_bij
        (fun k hk ↦ ⟨k.val - a.length, by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, idx] at hk
          split_ifs at hk
          · exact absurd hk.symm (Fin.succ_ne_zero _)
          · have := Nat.lt_of_lt_of_eq k.isLt hlen; omega⟩)
        (fun k hk ↦ by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, idx] at hk ⊢
          split_ifs at hk
          · exact absurd hk.symm (Fin.succ_ne_zero _)
          · exact Fin.succ_injective _ hk)
        (fun k₁ hk₁ k₂ hk₂ heq ↦ by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, idx] at hk₁ hk₂
          split_ifs at hk₁
          · exact absurd hk₁.symm (Fin.succ_ne_zero _)
          · split_ifs at hk₂
            · exact absurd hk₂.symm (Fin.succ_ne_zero _)
            · have := Fin.mk.inj heq; exact Fin.ext (by omega))
        (fun j hj ↦ by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
          exact ⟨⟨a.length + j.val, by rw [hlen]; omega⟩,
            by simp [idx, Nat.not_lt.mpr (Nat.le_add_right a.length j.val), hj], by simp⟩)
        (fun k hk ↦ by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, idx] at hk
          split_ifs at hk with h
          · exact absurd hk.symm (Fin.succ_ne_zero _)
          · exact List.getElem_append_right (Nat.le_of_not_lt h))
      rw [hbij]; exact hidx' i'

private theorem sum_fin_singleton_eq_coe {α : Type*} (l : List α) :
    (∑ j : Fin l.length, ({l[j.val]} : Multiset α)) = (l : Multiset α) := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.length_cons, Fin.sum_univ_succ, Fin.val_zero, List.getElem_cons_zero,
      Fin.val_succ, List.getElem_cons_succ]
    simpa [Multiset.singleton_add] using congrArg (fun m : Multiset α ↦ ({a} : Multiset α) + m) ih

private theorem join_coe_ofFn {α : Type*} {n : ℕ} (g : Fin n → Multiset α) :
    (List.ofFn g : Multiset (Multiset α)).join = ∑ i : Fin n, g i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ, Fin.sum_univ_succ]
    change (g 0 ::ₘ (List.ofFn (fun i ↦ g i.succ) : Multiset (Multiset α))).join = _
    rw [Multiset.join_cons, ih]

/-- Equivalence between `PartialPartitionLe δ δ'` and the existence of a fiber map grouping the
parts of `sortedParts δ'` into the parts of `sortedParts δ`. -/
theorem partialPartitionLe_iff_exists_fiber {g : ℕ} {δ δ' : g.Partition} :
    PartialPartitionLe δ δ' ↔
      ∃ f : Fin (sortedParts δ').length → Fin (sortedParts δ).length,
        ∀ i : Fin (sortedParts δ).length,
          (sortedParts δ)[i.val] =
            ∑ j ∈ Finset.univ.filter (f · = i), (sortedParts δ')[j.val] := by
  constructor
  · rintro ⟨G, _, hj, hs⟩
    obtain ⟨LG, hLG, hLGmap⟩ := exists_list_of_multiset_map_eq (sortedParts δ) G (by simpa using hs)
    let LL : List (List ℕ) := LG.map (fun m ↦ m.sort (· ≥ ·))
    have hLL_len : LL.length = (sortedParts δ).length := by simp [LL, ← hLGmap]
    have hLL_map : LL.map ((↑) : List ℕ → Multiset ℕ) = LG := by
      simp only [LL, List.map_map]
      exact (List.map_congr_left fun m _ ↦ Multiset.sort_eq m (· ≥ ·)).trans (List.map_id LG)
    have hLL_coe : (LL.flatten : Multiset ℕ) = (sortedParts δ' : Multiset ℕ) := by
      rw [← Multiset.coe_join]; simpa [Multiset.map_coe, hLL_map, hLG, coe_sortedParts] using hj
    obtain ⟨e, he⟩ := exists_equiv_of_perm (Multiset.coe_eq_coe.mp hLL_coe)
    obtain ⟨idx, hidx⟩ := exists_fiber_of_flatten LL
    refine ⟨fun j ↦ (idx (e j)).cast hLL_len, fun i ↦ ?_⟩
    let i₀ : Fin LL.length := i.cast hLL_len.symm
    have hi_lg : i.val < LG.length := by simpa [← hLGmap] using i.isLt
    have hsum_i : (sortedParts δ)[i.val] = LL[i₀.val].sum := by
      have hget : (LG.map Multiset.sum)[i.val]'(by simpa using hi_lg) =
          (sortedParts δ)[i.val] := by simp [hLGmap]
      have hmsum : LL[i₀.val].sum = (LG[i.val]'hi_lg).sum := by
        simp only [LL, i₀, Fin.val_cast, List.getElem_map]
        exact congrArg Multiset.sum (Multiset.sort_eq _ (· ≥ ·))
      rw [hmsum]; simpa using hget.symm
    rw [hsum_i, hidx i₀]
    refine Finset.sum_equiv e.symm (fun k ↦ ?_) (fun k _ ↦ by simpa using (he (e.symm k)).symm)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun hk ↦ Fin.ext (by simpa [Fin.ext_iff, i₀] using hk),
      fun hk ↦ Fin.ext (by simpa [Fin.ext_iff, i₀] using hk)⟩
  · rintro ⟨f, hf⟩
    let grp : Fin (sortedParts δ).length → Multiset ℕ := fun i ↦
      ∑ j ∈ Finset.univ.filter (f · = i), ({(sortedParts δ')[j.val]} : Multiset ℕ)
    refine ⟨(List.ofFn grp : Multiset (Multiset ℕ)), ?_, ?_, ?_⟩
    · intro m hm; rw [Multiset.mem_coe, List.mem_ofFn] at hm; rcases hm with ⟨i, rfl⟩
      intro h0; have hsum0 : (grp i).sum = 0 := by simp [h0]
      have hgrpsum : (grp i).sum = (sortedParts δ)[i.val] := by
        simp only [grp, Multiset.sum_sum, Multiset.sum_singleton]; exact (hf i).symm
      have := sortedParts_pos δ (List.getElem_mem i.isLt); omega
    · rw [join_coe_ofFn]
      have hfib := Finset.sum_fiberwise (Finset.univ : Finset (Fin (sortedParts δ').length)) f
        (fun j ↦ ({(sortedParts δ')[j.val]} : Multiset ℕ))
      change (∑ i, ∑ j ∈ Finset.univ.filter (f · = i), ({(sortedParts δ')[j.val]} : Multiset ℕ)) =
        δ'.parts
      rw [hfib, sum_fin_singleton_eq_coe (sortedParts δ'), coe_sortedParts]
    · have hmap : (List.ofFn grp : Multiset (Multiset ℕ)).map Multiset.sum =
          ((List.ofFn (fun i : Fin (sortedParts δ).length ↦ (sortedParts δ)[i.val]) : List ℕ) :
            Multiset ℕ) := by
        simp only [Multiset.map_coe, List.map_ofFn]; congr 2; funext i
        simp only [Function.comp_apply, grp, Multiset.sum_sum, Multiset.sum_singleton]
        exact (hf i).symm
      rw [hmap, List.ofFn_getElem, coe_sortedParts]

/-- `PartialPartitionLe` is decidable for every `g : ℕ`. -/
instance instDecidableRelPartialPartitionLe {g : ℕ} :
    DecidableRel (@PartialPartitionLe g) := fun _ _ ↦
  decidable_of_iff' _ partialPartitionLe_iff_exists_fiber

@[refl]
theorem partialPartitionLe_refl {g : ℕ} (δ : g.Partition) : PartialPartitionLe δ δ := by
  refine ⟨δ.parts.map ({·}), ?_, ?_, by simp⟩
  · intro m hm; rcases Multiset.mem_map.mp hm with ⟨x, _, rfl⟩; exact Multiset.singleton_ne_zero x
  · induction δ.parts using Multiset.induction with | empty => simp | cons _ _ ih => simp [ih]

@[trans]
theorem partialPartitionLe_trans {g : ℕ} {δ₁ δ₂ δ₃ : g.Partition}
    (h₁₂ : PartialPartitionLe δ₁ δ₂) (h₂₃ : PartialPartitionLe δ₂ δ₃) :
    PartialPartitionLe δ₁ δ₃ := by
  rw [partialPartitionLe_iff_exists_fiber] at h₁₂ h₂₃ ⊢
  rcases h₁₂ with ⟨f₁, hf₁⟩; rcases h₂₃ with ⟨f₂, hf₂⟩
  refine ⟨f₁ ∘ f₂, fun i ↦ ?_⟩
  rw [hf₁ i, Finset.sum_congr rfl fun j _ ↦ hf₂ j]
  have hfib := Finset.sum_fiberwise_of_maps_to
    (s := Finset.univ.filter (fun k ↦ f₁ (f₂ k) = i)) (t := Finset.univ.filter (f₁ · = i))
    (g := f₂) (f := fun k ↦ (sortedParts δ₃)[k.val])
    (fun k hk ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hk).2⟩)
  trans ∑ j ∈ Finset.univ.filter (f₁ · = i),
      ∑ k ∈ (Finset.univ.filter fun k ↦ f₁ (f₂ k) = i) with f₂ k = j, (sortedParts δ₃)[k.val]
  · refine Finset.sum_congr rfl fun j hj ↦ Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    exact ⟨fun hk2 ↦ ⟨by rw [hk2, hj], hk2⟩, fun ⟨_, hk2⟩ ↦ hk2⟩
  · simpa [Function.comp_apply] using hfib

theorem partialPartitionLe_antisymm {g : ℕ} {δ₁ δ₂ : g.Partition}
    (h₁₂ : PartialPartitionLe δ₁ δ₂) (h₂₁ : PartialPartitionLe δ₂ δ₁) : δ₁ = δ₂ := by
  rw [partialPartitionLe_iff_exists_fiber] at h₁₂ h₂₁
  rcases h₁₂ with ⟨f₁, hf₁⟩; rcases h₂₁ with ⟨f₂, hf₂⟩
  have hsurj :
      ∀ {a b : g.Partition} (f : Fin (sortedParts b).length → Fin (sortedParts a).length),
      (∀ i, (sortedParts a)[i.val] = ∑ j ∈ Finset.univ.filter (f · = i), (sortedParts b)[j.val]) →
      Function.Surjective f := fun f hf i ↦ by
    by_contra hne
    have hfilt : Finset.univ.filter (f · = i) = ∅ := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      exact fun hj ↦ hne ⟨j, hj⟩
    have h0 := hf i; rw [hfilt, Finset.sum_empty] at h0
    have := sortedParts_pos _ (List.getElem_mem i.isLt); omega
  have hsurj₁ := hsurj f₁ hf₁; have hsurj₂ := hsurj f₂ hf₂
  have hlen : (sortedParts δ₁).length = (sortedParts δ₂).length := le_antisymm
    (by simpa using Fintype.card_le_of_surjective f₁ hsurj₁)
    (by simpa using Fintype.card_le_of_surjective f₂ hsurj₂)
  let e : Fin (sortedParts δ₂).length ≃ Fin (sortedParts δ₁).length :=
    Equiv.ofBijective f₁
      ((Fintype.bijective_iff_surjective_and_card f₁).mpr ⟨hsurj₁, by simp [hlen]⟩)
  have hsing : ∀ i : Fin (sortedParts δ₁).length,
      (sortedParts δ₁)[i.val] = (sortedParts δ₂)[(e.symm i).val] := fun i ↦ by
    rw [hf₁ i]
    have hfilt : Finset.univ.filter (f₁ · = i) = {e.symm i} := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨fun hj ↦ e.injective (by simpa [e] using hj.trans (e.apply_symm_apply i).symm),
        fun hj ↦ by subst hj; exact e.apply_symm_apply i⟩
    rw [hfilt, Finset.sum_singleton]
  have hcoe : (sortedParts δ₁ : Multiset ℕ) = (sortedParts δ₂ : Multiset ℕ) := by
    rw [← sum_fin_singleton_eq_coe (sortedParts δ₁), ← sum_fin_singleton_eq_coe (sortedParts δ₂)]
    simp_rw [hsing]; exact Fintype.sum_equiv e.symm _ _ fun _ ↦ rfl
  exact Nat.Partition.ext (by simpa [coe_sortedParts] using hcoe)

/-- `PartialPartitionLe` is a partial order on `g.Partition`. -/
instance instIsPartialOrderPartialPartitionLe {g : ℕ} :
    IsPartialOrder g.Partition PartialPartitionLe where
  refl := partialPartitionLe_refl; trans _ _ _ := partialPartitionLe_trans
  antisymm _ _ := partialPartitionLe_antisymm

end PartialPartitionOrder

/-! ### Right-dominance and left-dominance orders `≤_{do}` and `≤_{do'}` -/

section DominanceOrders

/-- The right-dominance order `δ ≤_{do} δ'` on `g.Partition`: for every `s`, the sum of the `s`
smallest parts of `δ'` is at most the sum of the `s` smallest parts of `δ`. -/
def RightDominanceLe {g : ℕ} (δ δ' : g.Partition) : Prop :=
  ∀ s : ℕ,
    ((sortedParts δ').drop ((sortedParts δ').length - s)).sum ≤
      ((sortedParts δ).drop ((sortedParts δ).length - s)).sum

theorem rightDominanceLe_def {g : ℕ} (δ δ' : g.Partition) :
    RightDominanceLe δ δ' ↔
      ∀ s : ℕ,
        ((sortedParts δ').drop ((sortedParts δ').length - s)).sum ≤
          ((sortedParts δ).drop ((sortedParts δ).length - s)).sum :=
  Iff.rfl

theorem rightDominanceLe_iff_reverse_take {g : ℕ} {δ δ' : g.Partition} :
    RightDominanceLe δ δ' ↔
      ∀ s : ℕ, ((sortedParts δ').reverse.take s).sum ≤ ((sortedParts δ).reverse.take s).sum := by
  simp only [rightDominanceLe_def, sum_drop_sub_eq_sum_reverse_take]

theorem rightDominanceLe_iff_padded_sum {g : ℕ} {δ δ' : g.Partition} :
    RightDominanceLe δ δ' ↔
      ∀ k : ℕ,
        (∑ i ∈ Finset.range (k + 1), (sortedParts δ').reverse.getD i 0) ≤
          (∑ i ∈ Finset.range (k + 1), (sortedParts δ).reverse.getD i 0) := by
  have htake_sum : ∀ (l : List ℕ) (n : ℕ),
      (l.take n).sum = ∑ i ∈ Finset.range n, l.getD i 0 := fun l n ↦ by
    induction n generalizing l with
    | zero => simp
    | succ n ih =>
      cases l with
      | nil => simp
      | cons a t =>
        rw [List.take_succ_cons, List.sum_cons, Finset.sum_range_succ', ih t]; simp [add_comm]
  rw [rightDominanceLe_iff_reverse_take]; simp only [htake_sum]
  refine ⟨fun h k ↦ h (k + 1), fun h s ↦ ?_⟩
  cases s with | zero => simp | succ k => exact h k

theorem rightDominanceLe_iff_forall_fin {g : ℕ} {δ δ' : g.Partition} :
    RightDominanceLe δ δ' ↔
      ∀ s : Fin (g + 1),
        ((sortedParts δ').drop ((sortedParts δ').length - s.val)).sum ≤
          ((sortedParts δ).drop ((sortedParts δ).length - s.val)).sum := by
  refine ⟨fun h s ↦ h s.val, fun h s ↦ ?_⟩
  rcases le_or_gt s g with hs | hs
  · exact h ⟨s, Nat.lt_succ_of_le hs⟩
  · have hlen (ξ : g.Partition) : (sortedParts ξ).length - s = 0 :=
      Nat.sub_eq_zero_of_le ((sortedParts_length ξ).trans_le (ξ.card_parts_le.trans hs.le))
    rw [hlen δ', hlen δ]; simp

/-- `RightDominanceLe` is decidable for every `g : ℕ`. -/
instance instDecidableRelRightDominanceLe {g : ℕ} : DecidableRel (@RightDominanceLe g) :=
  fun _ _ ↦ decidable_of_iff' _ rightDominanceLe_iff_forall_fin

@[refl]
theorem rightDominanceLe_refl {g : ℕ} (δ : g.Partition) : RightDominanceLe δ δ := fun _ ↦ le_rfl

@[trans]
theorem rightDominanceLe_trans {g : ℕ} {δ₁ δ₂ δ₃ : g.Partition}
    (h₁₂ : RightDominanceLe δ₁ δ₂) (h₂₃ : RightDominanceLe δ₂ δ₃) : RightDominanceLe δ₁ δ₃ :=
  fun s ↦ (h₂₃ s).trans (h₁₂ s)

theorem rightDominanceLe_antisymm {g : ℕ} {δ₁ δ₂ : g.Partition}
    (h₁₂ : RightDominanceLe δ₁ δ₂) (h₂₁ : RightDominanceLe δ₂ δ₁) : δ₁ = δ₂ := by
  rw [rightDominanceLe_iff_reverse_take] at h₁₂ h₂₁
  by_contra hne
  have hrev_ne : (sortedParts δ₁).reverse ≠ (sortedParts δ₂).reverse := fun h ↦
    hne (Nat.Partition.sort_parts_injective
      (by simpa [sortedParts_def] using List.reverse_injective h))
  exact (List.lex_lt_of_sum_take_le (fun _ hi ↦ sortedParts_pos δ₂ (List.mem_reverse.mp hi)) h₁₂
    hrev_ne).asymm (List.lex_lt_of_sum_take_le
    (fun _ hi ↦ sortedParts_pos δ₁ (List.mem_reverse.mp hi)) h₂₁ hrev_ne.symm)

/-- `RightDominanceLe` is a partial order on `g.Partition`. -/
instance instIsPartialOrderRightDominanceLe {g : ℕ} :
    IsPartialOrder g.Partition RightDominanceLe where
  refl := rightDominanceLe_refl; trans _ _ _ := rightDominanceLe_trans
  antisymm _ _ := rightDominanceLe_antisymm

/-- The left-dominance order `δ ≤_{do'} δ'` on `g.Partition`: for every `k`, the sum of the `k`
largest parts of `δ` is at most the sum of the `k` largest parts of `δ'`. -/
def LeftDominanceLe {g : ℕ} (δ δ' : g.Partition) : Prop :=
  ∀ k : ℕ, ((sortedParts δ).take k).sum ≤ ((sortedParts δ').take k).sum

theorem leftDominanceLe_def {g : ℕ} (δ δ' : g.Partition) :
    LeftDominanceLe δ δ' ↔
      ∀ k : ℕ, ((sortedParts δ).take k).sum ≤ ((sortedParts δ').take k).sum :=
  Iff.rfl

/-- `LeftDominanceLe δ δ'` coincides with `δ'.Dominates δ` from `TauCeti`. -/
theorem leftDominanceLe_iff_dominates {g : ℕ} {δ δ' : g.Partition} :
    LeftDominanceLe δ δ' ↔ δ'.Dominates δ := by
  simp [leftDominanceLe_def, Nat.Partition.dominates_iff, sortedParts_def]

theorem leftDominanceLe_iff_forall_fin {g : ℕ} {δ δ' : g.Partition} :
    LeftDominanceLe δ δ' ↔
      ∀ k : Fin (g + 1), ((sortedParts δ).take k.val).sum ≤ ((sortedParts δ').take k.val).sum := by
  simpa [leftDominanceLe_iff_dominates, sortedParts_def] using
    (Nat.Partition.dominates_iff_forall_fin (μ := δ') (ν := δ))

/-- `LeftDominanceLe` is decidable for every `g : ℕ`. -/
instance instDecidableRelLeftDominanceLe {g : ℕ} : DecidableRel (@LeftDominanceLe g) :=
  fun _ _ ↦ decidable_of_iff' _ leftDominanceLe_iff_forall_fin

@[refl]
theorem leftDominanceLe_refl {g : ℕ} (δ : g.Partition) : LeftDominanceLe δ δ :=
  leftDominanceLe_iff_dominates.mpr (Nat.Partition.dominates_refl δ)

@[trans]
theorem leftDominanceLe_trans {g : ℕ} {δ₁ δ₂ δ₃ : g.Partition}
    (h₁₂ : LeftDominanceLe δ₁ δ₂) (h₂₃ : LeftDominanceLe δ₂ δ₃) : LeftDominanceLe δ₁ δ₃ :=
  leftDominanceLe_iff_dominates.mpr
    (Nat.Partition.Dominates.trans (leftDominanceLe_iff_dominates.mp h₂₃)
      (leftDominanceLe_iff_dominates.mp h₁₂))

theorem leftDominanceLe_antisymm {g : ℕ} {δ₁ δ₂ : g.Partition}
    (h₁₂ : LeftDominanceLe δ₁ δ₂) (h₂₁ : LeftDominanceLe δ₂ δ₁) : δ₁ = δ₂ :=
  Nat.Partition.Dominates.antisymm (leftDominanceLe_iff_dominates.mp h₂₁)
    (leftDominanceLe_iff_dominates.mp h₁₂)

/-- `LeftDominanceLe` is a partial order on `g.Partition`. -/
instance instIsPartialOrderLeftDominanceLe {g : ℕ} :
    IsPartialOrder g.Partition LeftDominanceLe where
  refl := leftDominanceLe_refl; trans _ _ _ := leftDominanceLe_trans
  antisymm _ _ := leftDominanceLe_antisymm

/-- When two partitions of `g` have the same number of parts, right-dominance and left-dominance
coincide. -/
theorem rightDominanceLe_iff_leftDominanceLe_of_length_eq {g : ℕ} {δ δ' : g.Partition}
    (hlen : (sortedParts δ).length = (sortedParts δ').length) :
    RightDominanceLe δ δ' ↔ LeftDominanceLe δ δ' := by
  set n := (sortedParts δ).length
  have htake_drop : ∀ k ≤ n,
      (((sortedParts δ').drop k).sum ≤ ((sortedParts δ).drop k).sum ↔
        ((sortedParts δ).take k).sum ≤ ((sortedParts δ').take k).sum) := fun k _ ↦ by
    rw [drop_sum_eq_sub_take_sum δ' k, drop_sum_eq_sub_take_sum δ k]
    have h1 : ((sortedParts δ).take k).sum ≤ g := by
      simpa [sortedParts_sum δ] using (List.take_sublist k (sortedParts δ)).sum_le_sum
        (fun _ _ ↦ Nat.zero_le _)
    have h2 : ((sortedParts δ').take k).sum ≤ g := by
      simpa [sortedParts_sum δ'] using (List.take_sublist k (sortedParts δ')).sum_le_sum
        (fun _ _ ↦ Nat.zero_le _)
    omega
  constructor
  · intro h k; rcases le_or_gt k n with hkn | hnk
    · have hdrop := h (n - k)
      rw [show (sortedParts δ').length - (n - k) = k by omega, show n - (n - k) = k by omega]
        at hdrop
      exact (htake_drop k hkn).mp hdrop
    · rw [List.take_of_length_le hnk.le, List.take_of_length_le (hlen ▸ hnk.le),
        sortedParts_sum δ, sortedParts_sum δ']
  · intro h s; rcases le_or_gt s n with hsn | hns
    · rw [show (sortedParts δ').length - s = n - s by omega]
      exact (htake_drop (n - s) (Nat.sub_le n s)).mpr (h (n - s))
    · have h0 : n - s = 0 := Nat.sub_eq_zero_of_le hns.le
      rw [show (sortedParts δ').length - s = 0 by omega, h0, List.drop_zero, List.drop_zero,
        sortedParts_sum δ', sortedParts_sum δ]

end DominanceOrders

/-! ### Extensions, grouping parts, and `≤_{pp} ⇒ ≤_{ft}` -/

section GroupingAndExtension

/-- Partition of `h + g + f` obtained by adding parts `h > 0` and `f > 0` to `δ : g.Partition`. -/
def extendPartition {g : ℕ} (δ : g.Partition) (h f : ℕ) (hh : 0 < h) (hf : 0 < f) :
    (h + g + f).Partition where
  parts := h ::ₘ f ::ₘ δ.parts
  parts_pos hx := by
    rcases Multiset.mem_cons.mp hx with rfl | hx
    · exact hh
    · rcases Multiset.mem_cons.mp hx with rfl | hx
      · exact hf
      · exact δ.parts_pos hx
  parts_sum := by simp [δ.parts_sum]; omega

@[simp]
theorem extendPartition_parts {g : ℕ} (δ : g.Partition) (h f : ℕ) (hh : 0 < h) (hf : 0 < f) :
    (extendPartition δ h f hh hf).parts = h ::ₘ f ::ₘ δ.parts := by
  rfl

/-- Sorted parts of `extendPartition δ h f hh hf` when `h ≥ δ₁`, `f ≤ δₘ`, and `f ≤ h`. -/
theorem sortedParts_extendPartition {g : ℕ} (δ : g.Partition) {h f : ℕ} (hh : 0 < h) (hf : 0 < f)
    (hfh : f ≤ h) (hh_le : ∀ x ∈ sortedParts δ, x ≤ h) (hf_le : ∀ x ∈ sortedParts δ, f ≤ x) :
    sortedParts (extendPartition δ h f hh hf) = h :: sortedParts δ ++ [f] := by
  rw [sortedParts_def, extendPartition_parts, ← coe_sortedParts δ]
  have hp : h :: f :: sortedParts δ ~ h :: sortedParts δ ++ [f] :=
    List.Perm.cons h (List.perm_append_singleton f (sortedParts δ)).symm
  change ((h :: f :: sortedParts δ : List ℕ) : Multiset ℕ).sort (· ≥ ·) = _
  rw [Multiset.coe_eq_coe.mpr hp]
  refine sort_ge_eq_self (List.pairwise_cons.mpr ⟨fun y hy ↦ ?_,
    List.pairwise_append.mpr ⟨sortedParts_pairwise δ, List.pairwise_singleton _ _,
      fun a ha b hb ↦ by simpa [List.mem_singleton.mp hb] using hf_le a ha⟩⟩)
  rcases List.mem_append.mp hy with hy | hy
  · exact hh_le y hy
  · simpa [List.mem_singleton.mp hy] using hfh

private theorem maxFinalTypeListFun_eq_zero_of_le_getLast :
    ∀ {L : List ℕ} (hne : L ≠ []), L.Pairwise (· ≥ ·) →
      ∀ {i : ℕ}, i ≤ L.getLast hne → maxFinalTypeListFun L i = 0
  | [], hne, _, _, _ => absurd rfl hne
  | [x], _, _, _, _ => by simp [maxFinalTypeListFun]
  | _ :: b :: t, _, hL, i, hi => by
    have hle : i ≤ (b :: t).sum :=
      hi.trans (List.le_sum_of_mem (List.getLast_mem (List.cons_ne_nil b t)))
    simp only [maxFinalTypeListFun, hle, ↓reduceIte]
    exact maxFinalTypeListFun_eq_zero_of_le_getLast (List.cons_ne_nil b t)
      (List.pairwise_cons.mp hL).2 hi

private theorem maxFinalTypeListFun_append_singleton :
    ∀ {L : List ℕ} (hne : L ≠ []), L.Pairwise (· ≥ ·) → ∀ {f : ℕ}, f ≤ L.getLast hne →
      (∀ i ≤ f, maxFinalTypeListFun (L ++ [f]) i = 0) ∧
      (∀ i, f ≤ i → i ≤ L.getLast hne + f → maxFinalTypeListFun (L ++ [f]) i = min (i - f) f) ∧
      (∀ i, L.getLast hne + f ≤ i → i ≤ L.sum + f →
        maxFinalTypeListFun (L ++ [f]) i = f + maxFinalTypeListFun L (i - f))
  | [], hne, _, _, _ => absurd rfl hne
  | [x], _, _, f, hf => by
    simp only [List.singleton_append, List.getLast_singleton, List.sum_singleton] at hf ⊢
    refine ⟨fun i hi ↦ by simp [maxFinalTypeListFun, hi], fun i hi1 hi2 ↦ ?_, fun i hi1 hi2 ↦ ?_⟩
    · by_cases hif : i ≤ f
      · simp [maxFinalTypeListFun, hif]
      · simp only [maxFinalTypeListFun, List.sum_singleton, hif, ↓reduceIte, List.drop_one,
          List.tail_cons, List.sum_nil, Nat.zero_add]
        rw [Nat.min_eq_left (by omega : i - f ≤ x)]
    · obtain rfl : i = x + f := by omega
      simp only [maxFinalTypeListFun, List.sum_singleton, List.drop_one, List.tail_cons,
        List.sum_nil, Nat.zero_add, Nat.add_sub_cancel_right]
      split_ifs <;> simp at * <;> omega
  | a :: b :: t, _, hL, f, hf => by
    have ih := maxFinalTypeListFun_append_singleton (List.cons_ne_nil b t)
      (List.pairwise_cons.mp hL).2 hf
    have hlast_eq : (a :: b :: t).getLast (List.cons_ne_nil a (b :: t)) =
        (b :: t).getLast (List.cons_ne_nil b t) := rfl
    have hlast_le : (b :: t).getLast (List.cons_ne_nil b t) ≤ (b :: t).sum :=
      List.le_sum_of_mem (List.getLast_mem (List.cons_ne_nil b t))
    have hsum_app : (b :: t ++ [f]).sum = (b :: t).sum + f := by
      simp [List.sum_append, Nat.add_assoc]
    refine ⟨fun i hi ↦ ?_, fun i hi1 hi2 ↦ ?_, fun i hi1 hi2 ↦ ?_⟩
    · change maxFinalTypeListFun (a :: (b :: t ++ [f])) i = 0
      rw [maxFinalTypeListFun]; split_ifs with hle
      · exact ih.1 i hi
      · rw [hsum_app] at hle; omega
    · change maxFinalTypeListFun (a :: (b :: t ++ [f])) i = min (i - f) f
      rw [maxFinalTypeListFun]; split_ifs with hle
      · exact ih.2.1 i hi1 (hlast_eq ▸ hi2)
      · rw [hsum_app] at hle; rw [hlast_eq] at hi2; omega
    · rw [hlast_eq] at hi1
      change maxFinalTypeListFun (a :: (b :: t ++ [f])) i =
        f + maxFinalTypeListFun (a :: b :: t) (i - f)
      by_cases hiu : i ≤ (b :: t).sum + f
      · have hle1 : i ≤ (b :: t ++ [f]).sum := hsum_app ▸ hiu
        have hle2 : i - f ≤ (b :: t).sum := by omega
        rw [maxFinalTypeListFun, maxFinalTypeListFun]; split_ifs; exact ih.2.2 i hi1 hiu
      · have hle1 : ¬ i ≤ (b :: t ++ [f]).sum := hsum_app ▸ hiu
        have hle2 : ¬ i - f ≤ (b :: t).sum := by omega
        rw [maxFinalTypeListFun, maxFinalTypeListFun]; split_ifs
        have hsum_drop : ((b :: t ++ [f]).drop 1).sum = ((b :: t).drop 1).sum + f := by
          simp [List.sum_append]
        rw [hsum_drop, hsum_app, show i - ((b :: t).sum + f) = i - f - (b :: t).sum by omega]
        omega

private theorem maxFinalTypeListFun_cons_append_singleton {L : List ℕ} (hne : L ≠ [])
    (hL : L.Pairwise (· ≥ ·)) {h f : ℕ} (hf : f ≤ L.getLast hne) :
    (∀ i ≤ L.sum + f, maxFinalTypeListFun (h :: L ++ [f]) i = maxFinalTypeListFun (L ++ [f]) i) ∧
    (∀ i, L.sum + f ≤ i → i ≤ h + L.sum + f →
      maxFinalTypeListFun (h :: L ++ [f]) i =
        min (f + maxFinalTypeListFun L L.sum + (i - (L.sum + f))) (L.sum + f)) := by
  have hsum_app : (L ++ [f]).sum = L.sum + f := by simp [List.sum_append]
  have hpw_app : (L ++ [f]).Pairwise (· ≥ ·) := List.pairwise_append.mpr ⟨hL,
    List.pairwise_singleton _ _, fun a ha b hb ↦ by
      rw [List.mem_singleton.mp hb]; exact hf.trans (list_getLast_le_of_mem hL hne ha)⟩
  have hdrop1 : ((L ++ [f]).drop 1).sum = maxFinalTypeListFun L L.sum + f := by
    rw [maxFinalTypeListFun_eq_of_ge hL le_rfl]; rcases L with _ | ⟨_, _⟩
    · exact absurd rfl hne
    · simp [List.sum_append]
  refine ⟨fun i hi ↦ ?_, fun i hi1 hi2 ↦ ?_⟩
  · change maxFinalTypeListFun (h :: (L ++ [f])) i = maxFinalTypeListFun (L ++ [f]) i
    rw [maxFinalTypeListFun]; split_ifs
    · rfl
    · omega
  · change maxFinalTypeListFun (h :: (L ++ [f])) i = _
    by_cases hieq : i = L.sum + f
    · subst hieq
      have h1 : maxFinalTypeListFun L L.sum ≤ L.sum := by
        rw [maxFinalTypeListFun_eq_of_ge hL le_rfl]; simpa using drop_sum_antitone L (Nat.zero_le 1)
      have h2 : maxFinalTypeListFun (L ++ [f]) (L.sum + f) = maxFinalTypeListFun L L.sum + f := by
        rw [maxFinalTypeListFun_eq_of_ge hpw_app (by simp [hsum_app]), hdrop1]
      rw [maxFinalTypeListFun]; split_ifs
      · rw [h2]; omega
      · omega
    · have hgt : ¬ i ≤ L.sum + f := by omega
      rw [maxFinalTypeListFun]; simp only [hsum_app, hgt, ↓reduceIte, hdrop1]
      rw [Nat.min_eq_left (by omega : i - (L.sum + f) ≤ h)]; omega

/-- Extension invariance of `≤_{ft}`: prepending `h ≥ δ₁` and appending `1 ≤ f ≤ min(δₘ, δ'ₙ)`
preserves and reflects `FinalTypeLe`. -/
theorem finalTypeLe_extend_iff {g : ℕ} (hg : 1 ≤ g) {δ δ' : g.Partition} {h f : ℕ}
    (hf : 0 < f)
    (hh : (sortedParts δ).head (sortedParts_ne_nil hg δ) ≤ h)
    (hf1 : f ≤ (sortedParts δ).getLast (sortedParts_ne_nil hg δ))
    (hf2 : f ≤ (sortedParts δ').getLast (sortedParts_ne_nil hg δ')) :
    FinalTypeLe (extendPartition δ h f (Nat.lt_of_lt_of_le (sortedParts_pos δ (List.head_mem _)) hh)
      hf)
      (extendPartition δ' h f (Nat.lt_of_lt_of_le (sortedParts_pos δ (List.head_mem _)) hh) hf) ↔
      FinalTypeLe δ δ' := by
  set hhpos : 0 < h := Nat.lt_of_lt_of_le (sortedParts_pos δ (List.head_mem _)) hh
  set d₁ := (sortedParts δ).head (sortedParts_ne_nil hg δ)
  set d₁' := (sortedParts δ').head (sortedParts_ne_nil hg δ')
  have hne₁ := sortedParts_ne_nil hg δ; have hne₂ := sortedParts_ne_nil hg δ'
  have hfh : f ≤ h := (hf1.trans (list_getLast_le_of_mem (sortedParts_pairwise δ) hne₁
    (List.head_mem hne₁))).trans hh
  have hsort₁ := sortedParts_extendPartition δ hhpos hf hfh
    (fun x hx ↦ (list_le_head_of_mem (sortedParts_pairwise δ) hne₁ hx).trans hh)
    (fun x hx ↦ hf1.trans (list_getLast_le_of_mem (sortedParts_pairwise δ) hne₁ hx))
  rcases le_or_gt d₁' h with hd₁' | hd₁'
  · have hsort₂ := sortedParts_extendPartition δ' hhpos hf hfh
      (fun x hx ↦ (list_le_head_of_mem (sortedParts_pairwise δ') hne₂ hx).trans hd₁')
      (fun x hx ↦ hf2.trans (list_getLast_le_of_mem (sortedParts_pairwise δ') hne₂ hx))
    have h₁ := maxFinalTypeListFun_append_singleton hne₁ (sortedParts_pairwise δ) hf1
    have h₂ := maxFinalTypeListFun_append_singleton hne₂ (sortedParts_pairwise δ') hf2
    have hc₁ := maxFinalTypeListFun_cons_append_singleton hne₁ (sortedParts_pairwise δ) hf1 (h := h)
    have hc₂ :=
      maxFinalTypeListFun_cons_append_singleton hne₂ (sortedParts_pairwise δ') hf2 (h := h)
    have hsum₁ : (sortedParts δ).sum = g := sortedParts_sum δ
    have hsum₂ : (sortedParts δ').sum = g := sortedParts_sum δ'
    have hlast_le₁ : (sortedParts δ).getLast hne₁ ≤ g := by
      have := List.le_sum_of_mem (List.getLast_mem hne₁); omega
    have hlast_le₂ : (sortedParts δ').getLast hne₂ ≤ g := by
      have := List.le_sum_of_mem (List.getLast_mem hne₂); omega
    simp only [finalTypeLe_iff_maxFinalType_le, FinalType.le_iff_forall_le_g]
    constructor
    · intro hft i hi; rw [maxFinalType_apply_eq δ hi, maxFinalType_apply_eq δ' hi]
      rcases le_or_gt i ((sortedParts δ).getLast hne₁) with hil | hil
      · rw [maxFinalTypeListFun_eq_zero_of_le_getLast hne₁ (sortedParts_pairwise δ) hil]
        exact Nat.zero_le _
      · have hcmp := hft (i + f) (by omega)
        rw [maxFinalType_apply_eq _ (by omega), maxFinalType_apply_eq _ (by omega), hsort₁, hsort₂,
          hc₁.1 (i + f) (by omega), hc₂.1 (i + f) (by omega),
          h₁.2.2 (i + f) (by omega) (by omega), show i + f - f = i by omega] at hcmp
        rcases le_or_gt i ((sortedParts δ').getLast hne₂) with hil' | hil'
        · rw [h₂.2.1 (i + f) (by omega) (by omega), show i + f - f = i by omega,
            Nat.min_eq_right (by omega : f ≤ i)] at hcmp
          have hz : maxFinalTypeListFun (sortedParts δ) i = 0 := by omega
          rw [hz]; exact Nat.zero_le _
        · rw [h₂.2.2 (i + f) (by omega) (by omega), show i + f - f = i by omega] at hcmp; omega
    · intro hft i hi; rw [maxFinalType_apply_eq _ hi, maxFinalType_apply_eq _ hi, hsort₁, hsort₂]
      rcases le_or_gt i (g + f) with hig | hig
      · rw [hc₁.1 i (by omega), hc₂.1 i (by omega)]
        rcases le_or_gt i f with hif | hif
        · rw [h₁.1 i hif, h₂.1 i hif]
        · rcases le_or_gt i ((sortedParts δ).getLast hne₁ + f) with hil₁ | hil₁ <;>
            rcases le_or_gt i ((sortedParts δ').getLast hne₂ + f) with hil₂ | hil₂
          · rw [h₁.2.1 i hif.le hil₁, h₂.2.1 i hif.le hil₂]
          · rw [h₁.2.1 i hif.le hil₁, h₂.2.2 i hil₂.le (by omega)]
            exact (Nat.min_le_right _ _).trans (Nat.le_add_right _ _)
          · rw [h₁.2.2 i hil₁.le (by omega), h₂.2.1 i hif.le hil₂]
            have hcmp := hft (i - f) (by omega)
            rw [maxFinalType_apply_eq δ (by omega), maxFinalType_apply_eq δ' (by omega),
              maxFinalTypeListFun_eq_zero_of_le_getLast hne₂
                (sortedParts_pairwise δ') (by omega)] at hcmp
            rw [Nat.eq_zero_of_le_zero hcmp, Nat.add_zero, Nat.min_eq_right (by omega)]
          · rw [h₁.2.2 i hil₁.le (by omega), h₂.2.2 i hil₂.le (by omega)]
            have hcmp := hft (i - f) (by omega)
            rw [maxFinalType_apply_eq δ (by omega), maxFinalType_apply_eq δ' (by omega)] at hcmp
            omega
      · rw [hc₁.2 i (by omega) (by omega), hc₂.2 i (by omega) (by omega), hsum₁, hsum₂]
        have hcmp := hft g le_rfl
        rw [maxFinalType_apply_eq δ le_rfl, maxFinalType_apply_eq δ' le_rfl] at hcmp; omega
  · constructor <;> intro hft <;> rw [finalTypeLe_iff_maxFinalType_le] at hft <;> exfalso
    · have hcmp : maxFinalType (extendPartition δ h f hhpos hf) (h + g + f) ≤
          maxFinalType (extendPartition δ' h f hhpos hf) (h + g + f) := hft (h + g + f)
      have hmem' : d₁' ∈ δ'.parts := by
        rw [← coe_sortedParts δ']; exact Multiset.mem_coe.mpr (List.head_mem hne₂)
      have hhd_le := list_le_head_of_mem (sortedParts_pairwise _)
        (sortedParts_ne_nil (by omega) (extendPartition δ' h f hhpos hf)) (by
          rw [sortedParts_def, Multiset.mem_sort, extendPartition_parts]
          exact Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem hmem'))
      have hval₁ : maxFinalType (extendPartition δ h f hhpos hf) (h + g + f) = g + f := by
        rw [maxFinalType_at_g (by omega : 1 ≤ h + g + f)]
        have h0 : (sortedParts (extendPartition δ h f hhpos hf))[0]'(sortedParts_length_pos
            (by omega) _) = h := by simp [hsort₁]
        omega
      have hval₂ : maxFinalType (extendPartition δ' h f hhpos hf) (h + g + f) =
          h + g + f - (sortedParts (extendPartition δ' h f hhpos hf))[0]'(sortedParts_length_pos
            (by omega) _) := maxFinalType_at_g (by omega) _
      rw [List.head_eq_getElem] at hhd_le
      have hle_sum : (sortedParts (extendPartition δ' h f hhpos hf))[0]'(sortedParts_length_pos
          (by omega) _) ≤ h + g + f := by
        have hle0 := List.le_sum_of_mem (List.getElem_mem (sortedParts_length_pos
          (by omega : 1 ≤ h + g + f) (extendPartition δ' h f hhpos hf)))
        rw [sortedParts_sum] at hle0; exact hle0
      rw [hval₁, hval₂] at hcmp; omega
    · have hcmp : maxFinalType δ g ≤ maxFinalType δ' g := hft g
      have h1 := maxFinalType_at_g hg δ; have h2 := maxFinalType_at_g hg δ'
      have hd₁'_le : d₁' ≤ g := by
        rw [← sortedParts_sum δ']; exact List.le_sum_of_mem (List.head_mem hne₂)
      have h0 : (sortedParts δ)[0]'(sortedParts_length_pos hg δ) = d₁ :=
        (List.head_eq_getElem hne₁).symm
      have h0' : (sortedParts δ')[0]'(sortedParts_length_pos hg δ') = d₁' :=
        (List.head_eq_getElem hne₂).symm
      omega


end GroupingAndExtension

end Papers.arxiv_2601_17401
