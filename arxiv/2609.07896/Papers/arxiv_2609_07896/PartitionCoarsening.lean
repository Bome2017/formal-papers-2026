module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. Koshelev, "Modularity in planted
   partition model", arXiv:2609.07896, https://arxiv.org/abs/2609.07896, DOI:
   https://doi.org/10.1007/s10287-023-00466-y. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_07896.Modularity

import Mathlib.Algebra.BigOperators.Field

/-!
# Vertex Partition Coarsening and Coarsened Partition Completions

This module formalizes the greedy partition coarsening algorithm (Construction 1), its structural
properties, and coarsened partition completions from Section 3 of Mikhail Koshelev, *Modularity in
planted partition model* (`arXiv:2609.07896`):

1. **Partition Coarsening (`coarsenParts`)**: given an ordered list `L` of pairwise disjoint
   nonempty parts of a vertex set `V` of cardinality `n` and a granularity parameter `k`, the
   greedy accumulation algorithm produces coarse parts `coarsenParts n k L` (each of size at least
   `⌈n / k⌉`), large parts `coarsenBigParts n k L` (each of size strictly greater than `2n / k`,
   all belonging to `L`), and an unmerged remainder `coarsenRemainder n k L` of size strictly less
   than `n / k`.
2. **Coarsened Partition Completions (`coarsenAbsorbPartition`, `coarsenWithRemainderPartition`)**:
   absorbing the remainder `U` into a coarse part `V₀` (or adjoining `U` as a separate part when
   nonempty) yields genuine `Finpartition`s with controlled part counts, part sizes, and quadratic
   degree-tax sums.

## Main declarations

- `coarsenStep`, `coarsenLoop`, `coarsenParts`, `coarsenRemainder`, `coarsenBigParts`,
  `mem_coarsenBigParts_mem_of_mem`, `card_le_two_mul_div_of_notMem_coarsenBigParts`.
- `sum_le_sum_coarsenParts_add_remainder`, `sum_coarsenParts_add_remainder_le_sum`,
  `subsetWeight_superadd`, `interWeight_compl_subadd`.
- `exists_list_of_parts`, `coarsenParts_nonempty`, `coarsenAbsorbPartition`,
  `coarsenWithRemainderPartition`, `card_coarsenParts_le`, `card_parts_coarsenAbsorbPartition_le`,
  `card_mem_coarsenAbsorbPartition_bounds`, `sum_sq_coarsenAbsorbPartition_le`.

## Source correspondence

`main.tex` (Section 3, lines 279–310 and 402–436):
- Construction 1 (`\label{algorithm}`, `main.tex:279-306`): `coarsenStep`, `coarsenLoop`,
  `coarsenParts`, `coarsenRemainder`, `coarsenBigParts`.
- Remark (`main.tex:308-310`): `mem_coarsenBigParts_mem_of_mem`,
  `card_le_two_mul_div_of_notMem_coarsenBigParts`.
- Coarsened partition completions (`main.tex:402-406`, `main.tex:428-436`):
  `coarsenAbsorbPartition`, `coarsenWithRemainderPartition`, `sum_sq_coarsenAbsorbPartition_le`.
-/

public section

namespace Papers.arxiv_2609_07896

open Finset WeightedGraph
open scoped BigOperators

/-! ### 1. Greedy Partition Coarsening Algorithm -/

section Coarsening

variable {V : Type*} [DecidableEq V]

private lemma ite_of_not {α : Type*} {p : Prop} [Decidable p] (hp : ¬ p) (a b : α) :
    (if p then a else b) = b :=
  ite_eq_right_iff.mpr fun h ↦ absurd h hp

/-- Single greedy coarsening step: given current state `(acc, merged)` where `acc` is the list of
emitted coarse parts and `merged` is the union of small parts accumulated so far, process part `A`
against threshold `n / k` (`k * |S| > n` vs `k * |S| ≥ n`). -/
def coarsenStep (n k : ℕ) (state : List (Finset V) × Finset V) (A : Finset V) :
    List (Finset V) × Finset V :=
  if n < k * A.card then (A :: state.1, state.2)
  else
    let merged' := state.2 ∪ A
    if n ≤ k * merged'.card then (merged' :: state.1, ∅) else (state.1, merged')

/-- Definitional expansion of `coarsenStep`. -/
theorem coarsenStep_def (n k : ℕ) (state : List (Finset V) × Finset V) (A : Finset V) :
    coarsenStep n k state A =
      if n < k * A.card then (A :: state.1, state.2)
      else
        let merged' := state.2 ∪ A
        if n ≤ k * merged'.card then (merged' :: state.1, ∅) else (state.1, merged') := by rfl

/-- Loop state `(acc, merged)` after iterating `coarsenStep n k` over a list `L` of parts. -/
def coarsenLoop (n k : ℕ) (L : List (Finset V)) : List (Finset V) × Finset V :=
  L.foldl (coarsenStep n k) ([], ∅)

/-- Definitional expansion of `coarsenLoop`. -/
theorem coarsenLoop_def (n k : ℕ) (L : List (Finset V)) :
    coarsenLoop n k L = L.foldl (coarsenStep n k) ([], ∅) := by rfl

/-- Emitted coarse parts `𝒜'` of greedy partition coarsening. Because `coarsenStep` flushes
`merged'` whenever `k * |merged'| ≥ n`, the post-loop `merged` set always has `k * |merged| < n`
when `n > 0`, and the post-loop check `n < k * merged.card` preserves exact alignment with the
published pseudocode. -/
def coarsenParts (n k : ℕ) (L : List (Finset V)) : Finset (Finset V) :=
  let st := coarsenLoop n k L
  (if n < k * st.2.card then st.2 :: st.1 else st.1).toFinset

/-- Definitional expansion of `coarsenParts`. -/
theorem coarsenParts_def (n k : ℕ) (L : List (Finset V)) :
    coarsenParts n k L =
      (if n < k * (coarsenLoop n k L).2.card then (coarsenLoop n k L).2 :: (coarsenLoop n k L).1
      else (coarsenLoop n k L).1).toFinset := by rfl

/-- Unmerged leftover vertices `U` (`A_merged` when `|A_merged| ≤ n / k`) after greedy
coarsening. -/
def coarsenRemainder (n k : ℕ) (L : List (Finset V)) : Finset V :=
  let st := coarsenLoop n k L
  if n < k * st.2.card then ∅ else st.2

/-- Definitional expansion of `coarsenRemainder`. -/
theorem coarsenRemainder_def (n k : ℕ) (L : List (Finset V)) :
    coarsenRemainder n k L =
      if n < k * (coarsenLoop n k L).2.card then ∅ else (coarsenLoop n k L).2 := by rfl

/-- Large coarse parts `{A ∈ coarsenParts n k L | 2 * n < k * A.card}` of size strictly greater
than `2n / k`. -/
def coarsenBigParts (n k : ℕ) (L : List (Finset V)) : Finset (Finset V) :=
  (coarsenParts n k L).filter (fun A ↦ 2 * n < k * A.card)

/-- Definitional expansion of `coarsenBigParts`. -/
theorem coarsenBigParts_def (n k : ℕ) (L : List (Finset V)) :
    coarsenBigParts n k L = (coarsenParts n k L).filter (fun A ↦ 2 * n < k * A.card) := by rfl

@[simp, grind =]
theorem mem_coarsenBigParts_iff (n k : ℕ) (L : List (Finset V)) (A : Finset V) :
    A ∈ coarsenBigParts n k L ↔ A ∈ coarsenParts n k L ∧ 2 * n < k * A.card := by
  rw [coarsenBigParts_def, Finset.mem_filter]

/-- Loop invariant for `coarsenStep n k` on a pairwise-disjoint list of nonempty finsets. -/
private structure CoarsenStateInv (n k : ℕ) (orig : List (Finset V))
    (st : List (Finset V) × Finset V) : Prop where
  nodup_acc : st.1.Nodup
  acc_nonempty : ∀ B ∈ st.1, B.Nonempty
  acc_pairwise_disj : st.1.Pairwise Disjoint
  disj_acc_merged : ∀ B ∈ st.1, Disjoint B st.2
  union_eq : st.1.foldr (· ∪ ·) ∅ ∪ st.2 = orig.foldr (· ∪ ·) ∅
  merged_small : k * st.2.card < n
  acc_ge : ∀ B ∈ st.1, n ≤ k * B.card
  big_in_orig : ∀ B ∈ st.1, 2 * n < k * B.card → B ∈ orig
  orig_large_in_acc : ∀ A ∈ orig, n < k * A.card → A ∈ st.1
  sub_add_bound : ∀ (f : Finset V → ℝ),
    (∀ X Y, Disjoint X Y → f X + f Y ≤ f (X ∪ Y)) → f ∅ = 0 →
    (orig.map f).sum ≤ (st.1.map f).sum + f st.2
  super_add_bound : ∀ (g : Finset V → ℝ),
    (∀ X Y, Disjoint X Y → g (X ∪ Y) ≤ g X + g Y) → g ∅ = 0 →
    (st.1.map g).sum + g st.2 ≤ (orig.map g).sum

private lemma mem_foldr_union_iff {L : List (Finset V)} {x : V} :
    x ∈ L.foldr (· ∪ ·) ∅ ↔ ∃ B ∈ L, x ∈ B := by
  induction L with
  | nil => simp
  | cons B L ih => simp [ih]

private lemma disjoint_foldr_union_right {L : List (Finset V)} {A : Finset V}
    (h : ∀ B ∈ L, Disjoint A B) : Disjoint A (L.foldr (· ∪ ·) ∅) := by
  rw [Finset.disjoint_left]
  intro x hxA hxL
  obtain ⟨B, hBL, hxB⟩ := mem_foldr_union_iff.mp hxL
  exact Finset.disjoint_left.mp (h B hBL) hxA hxB

private lemma foldr_union_append_singleton (L : List (Finset V)) (A : Finset V) :
    (L ++ [A]).foldr (· ∪ ·) ∅ = L.foldr (· ∪ ·) ∅ ∪ A := by
  induction L with
  | nil => simp
  | cons B L ih => simp only [List.cons_append, List.foldr_cons, ih, Finset.union_assoc]

private lemma coarsenStateInv_nil {n k : ℕ} (hn : 0 < n) :
    CoarsenStateInv (V := V) n k [] ([], ∅) where
  nodup_acc := List.nodup_nil
  acc_nonempty := by simp
  acc_pairwise_disj := List.Pairwise.nil
  disj_acc_merged := by simp
  union_eq := by simp
  merged_small := by simp [hn]
  acc_ge := by simp
  big_in_orig := by simp
  orig_large_in_acc := by simp
  sub_add_bound := fun _ _ hf0 ↦ by simp [hf0]
  super_add_bound := fun _ _ hg0 ↦ by simp [hg0]

private lemma coarsenStateInv_step {n k : ℕ} {orig : List (Finset V)}
    {st : List (Finset V) × Finset V} (hinv : CoarsenStateInv n k orig st)
    {A : Finset V} (hAne : A.Nonempty) (hdisjA : ∀ B ∈ orig, Disjoint B A) :
    CoarsenStateInv n k (orig ++ [A]) (coarsenStep n k st A) := by
  have hdisj_union : Disjoint (orig.foldr (· ∪ ·) ∅) A :=
    (disjoint_foldr_union_right fun B hB ↦ (hdisjA B hB).symm).symm
  have hdisj_st : Disjoint (st.1.foldr (· ∪ ·) ∅ ∪ st.2) A := by
    rwa [hinv.union_eq]
  have hdisj_acc_A : ∀ B ∈ st.1, Disjoint B A := fun B hB ↦ by
    refine Finset.disjoint_left.mpr fun x hxB hxA ↦ Finset.disjoint_left.mp hdisj_st ?_ hxA
    exact Finset.mem_union_left _ (mem_foldr_union_iff.mpr ⟨B, hB, hxB⟩)
  have hdisj_merged_A : Disjoint st.2 A :=
    Finset.disjoint_left.mpr fun x hx2 hxA ↦
      Finset.disjoint_left.mp hdisj_st (Finset.mem_union_right _ hx2) hxA
  have hA_notMem_acc : A ∉ st.1 := fun hmem ↦ by
    obtain ⟨x, hx⟩ := hAne
    exact Finset.disjoint_left.mp (hdisj_acc_A A hmem) hx hx
  have hfoldr_append := foldr_union_append_singleton orig A
  rw [coarsenStep_def]
  by_cases hlarge : n < k * A.card
  · simp only [hlarge, ↓reduceIte]
    refine
      { nodup_acc := List.nodup_cons.mpr ⟨hA_notMem_acc, hinv.nodup_acc⟩
        acc_nonempty := fun B hB ↦ by
          rcases List.mem_cons.mp hB with rfl | hB
          · exact hAne
          · exact hinv.acc_nonempty B hB
        acc_pairwise_disj := List.pairwise_cons.mpr
          ⟨fun B hB ↦ (hdisj_acc_A B hB).symm, hinv.acc_pairwise_disj⟩
        disj_acc_merged := fun B hB ↦ by
          rcases List.mem_cons.mp hB with rfl | hB
          · exact hdisj_merged_A.symm
          · exact hinv.disj_acc_merged B hB
        union_eq := by
          simp only [List.foldr_cons]
          have hcomm : A ∪ st.1.foldr (· ∪ ·) ∅ ∪ st.2 =
              (st.1.foldr (· ∪ ·) ∅ ∪ st.2) ∪ A := by
            ext x; simp [Finset.mem_union]; tauto
          rw [hcomm, hinv.union_eq, hfoldr_append]
        merged_small := hinv.merged_small
        acc_ge := fun B hB ↦ by
          rcases List.mem_cons.mp hB with rfl | hB
          · exact hlarge.le
          · exact hinv.acc_ge B hB
        big_in_orig := fun B hB hbig ↦ by
          rcases List.mem_cons.mp hB with rfl | hB
          · exact List.mem_append_right _ (List.mem_singleton_self B)
          · exact List.mem_append_left _ (hinv.big_in_orig B hB hbig)
        orig_large_in_acc := fun B hB hBl ↦ by
          rcases List.mem_append.mp hB with hB | hB
          · exact List.mem_cons_of_mem A (hinv.orig_large_in_acc B hB hBl)
          · rw [List.mem_singleton.mp hB]; exact List.mem_cons_self
        sub_add_bound := fun f hf hf0 ↦ by
          have hprev := hinv.sub_add_bound f hf hf0
          simp only [List.map_append, List.sum_append, List.map_cons, List.map_nil,
            List.sum_cons, List.sum_nil, add_zero]
          linarith
        super_add_bound := fun g hg hg0 ↦ by
          have hprev := hinv.super_add_bound g hg hg0
          simp only [List.map_append, List.sum_append, List.map_cons, List.map_nil,
            List.sum_cons, List.sum_nil, add_zero]
          linarith }
  · simp only [hlarge, ↓reduceIte]
    have hA_le : k * A.card ≤ n := Nat.not_lt.mp hlarge
    let merged' := st.2 ∪ A
    have hcard_m' : merged'.card = st.2.card + A.card :=
      Finset.card_union_of_disjoint hdisj_merged_A
    have hm'_ne : merged'.Nonempty := hAne.mono Finset.subset_union_right
    have hm'_small2 : k * merged'.card < 2 * n := by
      rw [hcard_m', Nat.mul_add]
      have := hinv.merged_small
      omega
    have hdisj_acc_m' : ∀ B ∈ st.1, Disjoint B merged' := fun B hB ↦
      Finset.disjoint_union_right.mpr ⟨hinv.disj_acc_merged B hB, hdisj_acc_A B hB⟩
    have hm'_notMem_acc : merged' ∉ st.1 := fun hmem ↦ by
      obtain ⟨x, hx⟩ := hm'_ne
      exact Finset.disjoint_left.mp (hdisj_acc_m' merged' hmem) hx hx
    by_cases hflush : n ≤ k * merged'.card
    · simp only [merged', hflush, ↓reduceIte]
      refine
        { nodup_acc := List.nodup_cons.mpr ⟨hm'_notMem_acc, hinv.nodup_acc⟩
          acc_nonempty := fun B hB ↦ by
            rcases List.mem_cons.mp hB with rfl | hB
            · exact hm'_ne
            · exact hinv.acc_nonempty B hB
          acc_pairwise_disj := List.pairwise_cons.mpr
            ⟨fun B hB ↦ (hdisj_acc_m' B hB).symm, hinv.acc_pairwise_disj⟩
          disj_acc_merged := fun _ _ ↦ Finset.disjoint_empty_right _
          union_eq := by
            simp only [List.foldr_cons, Finset.union_empty]
            rw [Finset.union_comm (st.2 ∪ A), ← Finset.union_assoc, hinv.union_eq, hfoldr_append]
          merged_small := by
            have hm'_lt := hm'_small2
            simp only [Finset.card_empty, Nat.mul_zero]
            omega
          acc_ge := fun B hB ↦ by
            rcases List.mem_cons.mp hB with rfl | hB
            · exact hflush
            · exact hinv.acc_ge B hB
          big_in_orig := fun B hB hbig ↦ by
            rcases List.mem_cons.mp hB with rfl | hB
            · have hm'_lt : k * (st.2 ∪ A).card < 2 * n := hm'_small2
              omega
            · exact List.mem_append_left _ (hinv.big_in_orig B hB hbig)
          orig_large_in_acc := fun B hB hBl ↦ by
            rcases List.mem_append.mp hB with hB | hB
            · exact List.mem_cons_of_mem _ (hinv.orig_large_in_acc B hB hBl)
            · rw [List.mem_singleton.mp hB] at hBl; omega
          sub_add_bound := fun f hf hf0 ↦ by
            have hprev := hinv.sub_add_bound f hf hf0
            have hsub := hf st.2 A hdisj_merged_A
            simp only [List.map_append, List.sum_append, List.map_cons, List.map_nil,
              List.sum_cons, List.sum_nil, add_zero, hf0]
            linarith
          super_add_bound := fun g hg hg0 ↦ by
            have hprev := hinv.super_add_bound g hg hg0
            have hsup := hg st.2 A hdisj_merged_A
            simp only [List.map_append, List.sum_append, List.map_cons, List.map_nil,
              List.sum_cons, List.sum_nil, add_zero, hg0]
            linarith }
    · simp only [merged', hflush, ↓reduceIte]
      refine
        { nodup_acc := hinv.nodup_acc
          acc_nonempty := hinv.acc_nonempty
          acc_pairwise_disj := hinv.acc_pairwise_disj
          disj_acc_merged := hdisj_acc_m'
          union_eq := by
            rw [← Finset.union_assoc, hinv.union_eq, hfoldr_append]
          merged_small := Nat.not_le.mp hflush
          acc_ge := hinv.acc_ge
          big_in_orig := fun B hB hbig ↦
            List.mem_append_left _ (hinv.big_in_orig B hB hbig)
          orig_large_in_acc := fun B hB hBl ↦ by
            rcases List.mem_append.mp hB with hB | hB
            · exact hinv.orig_large_in_acc B hB hBl
            · rw [List.mem_singleton.mp hB] at hBl; omega
          sub_add_bound := fun f hf hf0 ↦ by
            have hprev := hinv.sub_add_bound f hf hf0
            have hsub := hf st.2 A hdisj_merged_A
            simp only [List.map_append, List.map_singleton, List.sum_append, List.sum_cons,
              List.sum_nil, add_zero]
            linarith
          super_add_bound := fun g hg hg0 ↦ by
            have hprev := hinv.super_add_bound g hg hg0
            have hsup := hg st.2 A hdisj_merged_A
            simp only [List.map_append, List.map_singleton, List.sum_append, List.sum_cons,
              List.sum_nil, add_zero]
            linarith }

private lemma coarsenStateInv_foldl {n k : ℕ} (hn : 0 < n) (L : List (Finset V))
    (hne : ∀ A ∈ L, A.Nonempty) (hdisj : L.Pairwise Disjoint) :
    CoarsenStateInv n k L (coarsenLoop n k L) := by
  rw [coarsenLoop_def]
  induction L using List.reverseRecOn with
  | nil => exact coarsenStateInv_nil hn
  | append_singleton init A ih =>
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
    have hne_init : ∀ B ∈ init, B.Nonempty :=
      fun B hB ↦ hne B (List.mem_append_left _ hB)
    have hne_A : A.Nonempty := hne A (List.mem_append_right _ (List.mem_singleton_self A))
    rw [List.pairwise_append] at hdisj
    exact coarsenStateInv_step (ih hne_init hdisj.1) hne_A
      (fun B hB ↦ hdisj.2.2 B hB A (List.mem_singleton_self A))

private lemma foldr_union_eq_biUnion_toFinset (L : List (Finset V)) :
    L.foldr (· ∪ ·) ∅ = L.toFinset.biUnion id := by
  ext x
  simp [mem_foldr_union_iff]

private lemma pairwiseDisjoint_toFinset_of_pairwise {L : List (Finset V)}
    (h : L.Pairwise Disjoint) : (L.toFinset : Set (Finset V)).PairwiseDisjoint id := by
  induction h with
  | nil => simp
  | @cons A L hhead _ ih =>
    intro X hX Y hY hne
    simp only [List.toFinset_cons, Finset.coe_insert, Set.mem_insert_iff,
      Finset.mem_coe, List.mem_toFinset] at hX hY
    rcases hX with rfl | hXL <;> rcases hY with rfl | hYL
    · exact (hne rfl).elim
    · exact hhead Y hYL
    · exact (hhead X hXL).symm
    · exact ih (Finset.mem_coe.mpr (List.mem_toFinset.mpr hXL))
        (Finset.mem_coe.mpr (List.mem_toFinset.mpr hYL)) hne

/-- When `n > 0` and `L` consists of nonempty pairwise disjoint finsets, the post-loop remainder
strictly satisfies `k * |coarsenRemainder n k L| < n`. -/
theorem card_coarsenRemainder_lt {n k : ℕ} (hn : 0 < n) {L : List (Finset V)}
    (hne : ∀ A ∈ L, A.Nonempty) (hdisj : L.Pairwise Disjoint) :
    k * (coarsenRemainder n k L).card < n := by
  have hinv := coarsenStateInv_foldl (k := k) hn L hne hdisj
  have hnot : ¬ (n < k * (coarsenLoop n k L).2.card) := Nat.not_lt.mpr hinv.merged_small.le
  rw [coarsenRemainder_def, ite_of_not hnot]
  exact hinv.merged_small

/-- Every coarse part `B ∈ coarsenParts n k L` is nonempty and has `n ≤ k * B.card`. -/
theorem card_mem_coarsenParts_ge {n k : ℕ} (hn : 0 < n) {L : List (Finset V)}
    (hne : ∀ A ∈ L, A.Nonempty) (hdisj : L.Pairwise Disjoint) {B : Finset V}
    (hB : B ∈ coarsenParts n k L) :
    B.Nonempty ∧ n ≤ k * B.card := by
  have hinv := coarsenStateInv_foldl (k := k) hn L hne hdisj
  have hnot : ¬ (n < k * (coarsenLoop n k L).2.card) := Nat.not_lt.mpr hinv.merged_small.le
  rw [coarsenParts_def, ite_of_not hnot, List.mem_toFinset] at hB
  exact ⟨hinv.acc_nonempty B hB, hinv.acc_ge B hB⟩

/-- Pairwise disjointness of `coarsenParts n k L` and disjointness from `coarsenRemainder n k L`,
together with exact conservation of the vertex union. -/
theorem biUnion_coarsenParts_union_remainder {n k : ℕ} (hn : 0 < n) {L : List (Finset V)}
    (hne : ∀ A ∈ L, A.Nonempty) (hdisj : L.Pairwise Disjoint) :
    ((coarsenParts n k L : Set (Finset V)).PairwiseDisjoint id) ∧
      (∀ B ∈ coarsenParts n k L, Disjoint B (coarsenRemainder n k L)) ∧
      ((coarsenParts n k L).biUnion id ∪ coarsenRemainder n k L = L.toFinset.biUnion id) := by
  have hinv := coarsenStateInv_foldl (k := k) hn L hne hdisj
  have hnot : ¬ (n < k * (coarsenLoop n k L).2.card) := Nat.not_lt.mpr hinv.merged_small.le
  have hparts : coarsenParts n k L = (coarsenLoop n k L).1.toFinset := by
    rw [coarsenParts_def, ite_of_not hnot]
  have hrem : coarsenRemainder n k L = (coarsenLoop n k L).2 := by
    rw [coarsenRemainder_def, ite_of_not hnot]
  rw [hparts, hrem]
  refine ⟨pairwiseDisjoint_toFinset_of_pairwise hinv.acc_pairwise_disj, ?_, ?_⟩
  · intro B hB
    rw [List.mem_toFinset] at hB
    exact hinv.disj_acc_merged B hB
  · rw [← foldr_union_eq_biUnion_toFinset, ← foldr_union_eq_biUnion_toFinset, hinv.union_eq]

/-- Every large coarse part in `coarsenBigParts n k L` belongs to the original list `L`. -/
theorem mem_coarsenBigParts_mem_of_mem {n k : ℕ} (hn : 0 < n) {L : List (Finset V)}
    (hne : ∀ A ∈ L, A.Nonempty) (hdisj : L.Pairwise Disjoint) {B : Finset V}
    (hB : B ∈ coarsenBigParts n k L) :
    B ∈ L.toFinset := by
  have hinv := coarsenStateInv_foldl (k := k) hn L hne hdisj
  have hnot : ¬ (n < k * (coarsenLoop n k L).2.card) := Nat.not_lt.mpr hinv.merged_small.le
  rw [mem_coarsenBigParts_iff, coarsenParts_def, ite_of_not hnot, List.mem_toFinset] at hB
  exact List.mem_toFinset.mpr (hinv.big_in_orig B hB.1 hB.2)

/-- Every part in `L` outside `coarsenBigParts n k L` has cardinality at most `2n / k`
(`k * |A| ≤ 2 * n`). -/
theorem card_le_two_mul_div_of_notMem_coarsenBigParts {n k : ℕ} (hn : 0 < n)
    {L : List (Finset V)} (hne : ∀ A ∈ L, A.Nonempty) (hdisj : L.Pairwise Disjoint)
    {A : Finset V} (hA : A ∈ L.toFinset) (hnot : A ∉ coarsenBigParts n k L) :
    k * A.card ≤ 2 * n := by
  have hinv := coarsenStateInv_foldl (k := k) hn L hne hdisj
  have hnot_rem : ¬ (n < k * (coarsenLoop n k L).2.card) := Nat.not_lt.mpr hinv.merged_small.le
  rw [List.mem_toFinset] at hA
  by_contra hgt
  have hbig : 2 * n < k * A.card := Nat.lt_of_not_ge hgt
  have hlarge : n < k * A.card := by omega
  have hin_acc : A ∈ (coarsenLoop n k L).1 := hinv.orig_large_in_acc A hA hlarge
  apply hnot
  rw [mem_coarsenBigParts_iff, coarsenParts_def, ite_of_not hnot_rem, List.mem_toFinset]
  exact ⟨hin_acc, hbig⟩

/-- Superadditive functional inequality across greedy partition coarsening: for any
`f : Finset V → ℝ` with `f ∅ = 0` and `f X + f Y ≤ f (X ∪ Y)` on disjoint sets,
`∑ A ∈ L.toFinset, f A ≤ (∑ B ∈ coarsenParts n k L, f B) + f (coarsenRemainder n k L)`. -/
theorem sum_le_sum_coarsenParts_add_remainder {n k : ℕ} (hn : 0 < n) {L : List (Finset V)}
    (hnodup : L.Nodup) (hne : ∀ A ∈ L, A.Nonempty) (hdisj : L.Pairwise Disjoint)
    (f : Finset V → ℝ) (hf : ∀ X Y, Disjoint X Y → f X + f Y ≤ f (X ∪ Y)) (hf0 : f ∅ = 0) :
    ∑ A ∈ L.toFinset, f A ≤
      (∑ B ∈ coarsenParts n k L, f B) + f (coarsenRemainder n k L) := by
  have hinv := coarsenStateInv_foldl (k := k) hn L hne hdisj
  have hnot : ¬ (n < k * (coarsenLoop n k L).2.card) := Nat.not_lt.mpr hinv.merged_small.le
  rw [coarsenParts_def, ite_of_not hnot, coarsenRemainder_def, ite_of_not hnot,
    List.sum_toFinset f hnodup, List.sum_toFinset f hinv.nodup_acc]
  exact hinv.sub_add_bound f hf hf0

/-- Subadditive functional inequality across greedy partition coarsening: for any
`g : Finset V → ℝ` with `g ∅ = 0` and `g (X ∪ Y) ≤ g X + g Y` on disjoint sets,
`(∑ B ∈ coarsenParts n k L, g B) + g (coarsenRemainder n k L) ≤ ∑ A ∈ L.toFinset, g A`. -/
theorem sum_coarsenParts_add_remainder_le_sum {n k : ℕ} (hn : 0 < n) {L : List (Finset V)}
    (hnodup : L.Nodup) (hne : ∀ A ∈ L, A.Nonempty) (hdisj : L.Pairwise Disjoint)
    (g : Finset V → ℝ) (hg : ∀ X Y, Disjoint X Y → g (X ∪ Y) ≤ g X + g Y) (hg0 : g ∅ = 0) :
    (∑ B ∈ coarsenParts n k L, g B) + g (coarsenRemainder n k L) ≤
      ∑ A ∈ L.toFinset, g A := by
  have hinv := coarsenStateInv_foldl (k := k) hn L hne hdisj
  have hnot : ¬ (n < k * (coarsenLoop n k L).2.card) := Nat.not_lt.mpr hinv.merged_small.le
  rw [coarsenParts_def, ite_of_not hnot, coarsenRemainder_def, ite_of_not hnot,
    List.sum_toFinset g hnodup, List.sum_toFinset g hinv.nodup_acc]
  exact hinv.super_add_bound g hg hg0

end Coarsening

/-! ### 2. Coarsened Partition Completions and Degree-Tax Quadratic Bounds -/

section HelpersNoFintype

variable {V : Type*} [DecidableEq V]

/-- Superadditivity of `subsetWeight` across disjoint vertex subsets under nonnegative weights. -/
theorem subsetWeight_superadd {w : V → V → ℝ} (hw_nn : ∀ u v, 0 ≤ w u v)
    (X Y : Finset V) (hXY : Disjoint X Y) :
    subsetWeight w X + subsetWeight w Y ≤ subsetWeight w (X ∪ Y) := by
  have h1 : interWeight w X X + interWeight w Y Y ≤ interWeight w (X ∪ Y) (X ∪ Y) := by
    rw [interWeight_union_left w hXY, interWeight_union_right w X hXY,
      interWeight_union_right w Y hXY]
    linarith [interWeight_nonneg hw_nn X Y, interWeight_nonneg hw_nn Y X]
  rw [subsetWeight_def, subsetWeight_def, subsetWeight_def]
  linarith

/-- Subadditivity of cut weight `interWeight w S Sᶜ` across disjoint vertex subsets under
nonnegative weights. -/
theorem interWeight_compl_subadd [Fintype V] {w : V → V → ℝ} (hw_nn : ∀ u v, 0 ≤ w u v)
    (X Y : Finset V) (hXY : Disjoint X Y) :
    interWeight w (X ∪ Y) (X ∪ Y)ᶜ ≤ interWeight w X Xᶜ + interWeight w Y Yᶜ := by
  rw [interWeight_union_left w hXY]
  have hXsub : (X ∪ Y)ᶜ ⊆ Xᶜ := Finset.compl_subset_compl.mpr Finset.subset_union_left
  have hYsub : (X ∪ Y)ᶜ ⊆ Yᶜ := Finset.compl_subset_compl.mpr Finset.subset_union_right
  exact add_le_add (interWeight_mono hw_nn Finset.Subset.rfl hXsub)
    (interWeight_mono hw_nn Finset.Subset.rfl hYsub)

/-- For any `V₀ ∈ coarsenParts n k L`, `V₀ ∪ coarsenRemainder n k L` does not belong to
`(coarsenParts n k L).erase V₀`. -/
theorem notMem_erase_coarsenParts_union_remainder {n k : ℕ} (hn : 0 < n) {L : List (Finset V)}
    (hne : ∀ A ∈ L, A.Nonempty) (hdisj : L.Pairwise Disjoint)
    {V₀ : Finset V} (hV₀ : V₀ ∈ coarsenParts n k L) :
    V₀ ∪ coarsenRemainder n k L ∉ (coarsenParts n k L).erase V₀ := by
  have hcov := biUnion_coarsenParts_union_remainder hn (k := k) hne hdisj
  intro hmem
  have hBC : V₀ ∪ coarsenRemainder n k L ∈ coarsenParts n k L := Finset.mem_of_mem_erase hmem
  have hne_V₀ : V₀ ∪ coarsenRemainder n k L ≠ V₀ := Finset.ne_of_mem_erase hmem
  have hdisj_BV : Disjoint (V₀ ∪ coarsenRemainder n k L) V₀ := hcov.1 hBC hV₀ hne_V₀
  obtain ⟨x, hx⟩ := (card_mem_coarsenParts_ge hn hne hdisj hV₀).1
  exact Finset.disjoint_left.mp hdisj_BV (Finset.mem_union_left _ hx) hx

end HelpersNoFintype

section Completions

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Every finite vertex partition `P` admits a duplicate-free list `L` of nonempty pairwise
disjoint finsets with `L.toFinset = P.parts`. -/
theorem exists_list_of_parts (P : Finpartition (Finset.univ : Finset V)) :
    ∃ L : List (Finset V), L.Nodup ∧ L.toFinset = P.parts ∧
      (∀ A ∈ L, A.Nonempty) ∧ L.Pairwise Disjoint := by
  obtain ⟨L, hnodup, hto⟩ := P.parts.exists_list_nodup_eq
  have hto' : L.toFinset = P.parts := by ext A; simp [← hto]
  have hne : ∀ A ∈ L, A.Nonempty := fun A hA ↦
    P.nonempty_of_mem_parts (hto' ▸ List.mem_toFinset.mpr hA)
  have hdisj : L.Pairwise Disjoint := by
    rw [List.pairwise_iff_forall_sublist]
    intro A B hsub
    have hnd_sub : [A, B].Nodup := hsub.nodup hnodup
    have hneAB : A ≠ B := by simpa using hnd_sub
    have hA : A ∈ P.parts := hto' ▸ List.mem_toFinset.mpr (hsub.subset (by simp))
    have hB : B ∈ P.parts := hto' ▸ List.mem_toFinset.mpr (hsub.subset (by simp))
    exact P.supIndep.pairwiseDisjoint hA hB hneAB
  exact ⟨L, hnodup, hto', hne, hdisj⟩

/-- When `|V| = n > 0` and `k ≥ 1`, `coarsenParts n k L` is nonempty for any list `L` enumerating
the parts of a partition `P` of `V`. -/
theorem coarsenParts_nonempty {n k : ℕ} (hn : 0 < n) (hk : 1 ≤ k)
    (hcard : Fintype.card V = n) {P : Finpartition (Finset.univ : Finset V)}
    {L : List (Finset V)} (hL_eq : L.toFinset = P.parts)
    (hne : ∀ A ∈ L, A.Nonempty) (hdisj : L.Pairwise Disjoint) :
    (coarsenParts n k L).Nonempty := by
  by_contra hemp
  rw [Finset.not_nonempty_iff_eq_empty] at hemp
  have hcov := (biUnion_coarsenParts_union_remainder hn (k := k) hne hdisj).2.2
  rw [hemp, Finset.biUnion_empty, Finset.empty_union, hL_eq, P.biUnion_parts] at hcov
  have hc : (coarsenRemainder n k L).card = n := by rw [hcov, Finset.card_univ, hcard]
  have hlt := card_coarsenRemainder_lt hn (k := k) hne hdisj
  rw [hc] at hlt
  have : n ≤ k * n := Nat.le_mul_of_pos_left n hk
  omega

/-- Given a nonempty coarse part `V₀ ∈ coarsenParts n k L`, absorbing `coarsenRemainder n k L` into
`V₀` produces a valid `Finpartition` of `V`. -/
def coarsenAbsorbPartition {n k : ℕ} (hn : 0 < n) {P : Finpartition (Finset.univ : Finset V)}
    {L : List (Finset V)} (hL_eq : L.toFinset = P.parts)
    (hne : ∀ A ∈ L, A.Nonempty) (hdisj : L.Pairwise Disjoint)
    {V₀ : Finset V} (hV₀ : V₀ ∈ coarsenParts n k L) :
    Finpartition (Finset.univ : Finset V) :=
  let C := coarsenParts n k L
  let U := coarsenRemainder n k L
  let parts'' : Finset (Finset V) := insert (V₀ ∪ U) (C.erase V₀)
  have hcov_all := biUnion_coarsenParts_union_remainder hn (k := k) hne hdisj
  have hV₀_ne : (V₀ ∪ U).Nonempty :=
    (card_mem_coarsenParts_ge hn hne hdisj hV₀).1.mono Finset.subset_union_left
  have hdisj_parts : (parts'' : Set (Finset V)).PairwiseDisjoint id := by
    intro X hX Y hY hXY
    simp only [parts'', Finset.mem_coe, Finset.mem_insert, Finset.mem_erase] at hX hY
    rcases hX with rfl | ⟨hXV₀, hXC⟩ <;> rcases hY with rfl | ⟨hYV₀, hYC⟩
    · exact (hXY rfl).elim
    · exact Finset.disjoint_union_left.mpr
        ⟨hcov_all.1 hV₀ hYC (Ne.symm hYV₀), (hcov_all.2.1 Y hYC).symm⟩
    · exact Finset.disjoint_union_right.mpr
        ⟨hcov_all.1 hXC hV₀ hXV₀, hcov_all.2.1 X hXC⟩
    · exact hcov_all.1 hXC hYC hXY
  { parts := parts''
    supIndep := Finset.supIndep_iff_pairwiseDisjoint.mpr hdisj_parts
    sup_parts := by
      rw [Finset.sup_eq_biUnion]
      simp only [parts'', Finset.biUnion_insert, id_eq]
      have hsplit : V₀ ∪ (C.erase V₀).biUnion id = C.biUnion id := by
        have := congrArg (fun s : Finset (Finset V) ↦ s.biUnion id) (Finset.insert_erase hV₀)
        rw [Finset.biUnion_insert, id_eq] at this
        exact this
      rw [Finset.union_right_comm V₀ U, hsplit, hcov_all.2.2, hL_eq, P.biUnion_parts]
    bot_notMem := by
      simp only [parts'', Finset.bot_eq_empty, Finset.mem_insert, Finset.mem_erase]
      rintro (hem | ⟨_, hBC⟩)
      · exact hV₀_ne.ne_empty hem.symm
      · exact (card_mem_coarsenParts_ge hn hne hdisj hBC).1.ne_empty rfl }

/-- Part-set formula `(coarsenAbsorbPartition ...).parts = insert (V₀ ∪ U) (C.erase V₀)`. -/
@[simp, grind =]
theorem parts_coarsenAbsorbPartition {n k : ℕ} (hn : 0 < n)
    {P : Finpartition (Finset.univ : Finset V)} {L : List (Finset V)}
    (hL_eq : L.toFinset = P.parts) (hne : ∀ A ∈ L, A.Nonempty) (hdisj : L.Pairwise Disjoint)
    {V₀ : Finset V} (hV₀ : V₀ ∈ coarsenParts n k L) :
    (coarsenAbsorbPartition hn hL_eq hne hdisj hV₀).parts =
      insert (V₀ ∪ coarsenRemainder n k L) ((coarsenParts n k L).erase V₀) := by
  rfl

/-- Partition completion adjoining `coarsenRemainder n k L` as its own part when nonempty (and
returning `coarsenParts n k L` when the remainder is empty). -/
def coarsenWithRemainderPartition {n k : ℕ} (hn : 0 < n)
    {P : Finpartition (Finset.univ : Finset V)} {L : List (Finset V)}
    (hL_eq : L.toFinset = P.parts) (hne : ∀ A ∈ L, A.Nonempty) (hdisj : L.Pairwise Disjoint) :
    Finpartition (Finset.univ : Finset V) :=
  let C := coarsenParts n k L
  let U := coarsenRemainder n k L
  have hcov := biUnion_coarsenParts_union_remainder hn (k := k) hne hdisj
  if hUne : U.Nonempty then
    have hdisj_ins : ((insert U C : Finset (Finset V)) : Set (Finset V)).PairwiseDisjoint id := by
      intro X hX Y hY hXY
      simp only [Finset.mem_coe, Finset.mem_insert] at hX hY
      rcases hX with rfl | hXC <;> rcases hY with rfl | hYC
      · exact (hXY rfl).elim
      · exact (hcov.2.1 Y hYC).symm
      · exact hcov.2.1 X hXC
      · exact hcov.1 hXC hYC hXY
    { parts := insert U C
      supIndep := Finset.supIndep_iff_pairwiseDisjoint.mpr hdisj_ins
      sup_parts := by
        rw [Finset.sup_eq_biUnion, Finset.biUnion_insert, id_eq, Finset.union_comm,
          hcov.2.2, hL_eq, P.biUnion_parts]
      bot_notMem := by
        simp only [Finset.bot_eq_empty, Finset.mem_insert]
        rintro (hem | hBC)
        · exact hUne.ne_empty hem.symm
        · exact (card_mem_coarsenParts_ge hn hne hdisj hBC).1.ne_empty rfl }
  else
    have hU0 : U = ∅ := Finset.not_nonempty_iff_eq_empty.mp hUne
    { parts := C
      supIndep := Finset.supIndep_iff_pairwiseDisjoint.mpr hcov.1
      sup_parts := by
        rw [Finset.sup_eq_biUnion]
        have hu := hcov.2.2
        change C.biUnion id ∪ U = _ at hu
        rw [hU0, Finset.union_empty, hL_eq, P.biUnion_parts] at hu
        exact hu
      bot_notMem := fun hBC ↦ (card_mem_coarsenParts_ge hn hne hdisj hBC).1.ne_empty rfl }

/-- Part-set formula for `coarsenWithRemainderPartition` when `coarsenRemainder n k L` is
nonempty. -/
theorem parts_coarsenWithRemainderPartition_of_nonempty {n k : ℕ} (hn : 0 < n)
    {P : Finpartition (Finset.univ : Finset V)} {L : List (Finset V)}
    (hL_eq : L.toFinset = P.parts) (hne : ∀ A ∈ L, A.Nonempty) (hdisj : L.Pairwise Disjoint)
    (hUne : (coarsenRemainder n k L).Nonempty) :
    (coarsenWithRemainderPartition hn (k := k) hL_eq hne hdisj).parts =
      insert (coarsenRemainder n k L) (coarsenParts n k L) := by
  dsimp only [coarsenWithRemainderPartition]; split_ifs; rfl

/-- Part-set formula for `coarsenWithRemainderPartition` when `coarsenRemainder n k L` is empty. -/
theorem parts_coarsenWithRemainderPartition_of_empty {n k : ℕ} (hn : 0 < n)
    {P : Finpartition (Finset.univ : Finset V)} {L : List (Finset V)}
    (hL_eq : L.toFinset = P.parts) (hne : ∀ A ∈ L, A.Nonempty) (hdisj : L.Pairwise Disjoint)
    (hUne : ¬ (coarsenRemainder n k L).Nonempty) :
    (coarsenWithRemainderPartition hn (k := k) hL_eq hne hdisj).parts =
      coarsenParts n k L := by
  dsimp only [coarsenWithRemainderPartition]; split_ifs; rfl

/-- Cardinality of `coarsenParts n k L` is at most `k` when `|V| = n > 0`. -/
theorem card_coarsenParts_le {n k : ℕ} (hn : 0 < n) (hcard : Fintype.card V = n)
    {L : List (Finset V)} (hne : ∀ A ∈ L, A.Nonempty) (hdisj : L.Pairwise Disjoint) :
    (coarsenParts n k L).card ≤ k := by
  have hcov := biUnion_coarsenParts_union_remainder hn (k := k) hne hdisj
  have hsum_le : ∑ B ∈ coarsenParts n k L, B.card ≤ n := by
    have hc : ((coarsenParts n k L).biUnion id).card = ∑ B ∈ coarsenParts n k L, B.card := by
      simpa using Finset.card_biUnion hcov.1
    rw [← hc, ← hcard]
    exact Finset.card_le_univ _
  have hmul : (coarsenParts n k L).card * n ≤ k * n := by
    calc
      (coarsenParts n k L).card * n
          = ∑ _B ∈ coarsenParts n k L, n := by simp
      _ ≤ ∑ B ∈ coarsenParts n k L, k * B.card :=
            Finset.sum_le_sum fun B hB ↦ (card_mem_coarsenParts_ge hn hne hdisj hB).2
      _ = k * ∑ B ∈ coarsenParts n k L, B.card := (Finset.mul_sum _ _ _).symm
      _ ≤ k * n := Nat.mul_le_mul_left k hsum_le
  exact Nat.le_of_mul_le_mul_right hmul hn

/-- Cardinality of `(coarsenAbsorbPartition ...).parts` is at most `k`. -/
theorem card_parts_coarsenAbsorbPartition_le {n k : ℕ} (hn : 0 < n) (hcard : Fintype.card V = n)
    {P : Finpartition (Finset.univ : Finset V)} {L : List (Finset V)}
    (hL_eq : L.toFinset = P.parts) (hne : ∀ A ∈ L, A.Nonempty) (hdisj : L.Pairwise Disjoint)
    {V₀ : Finset V} (hV₀ : V₀ ∈ coarsenParts n k L) :
    (coarsenAbsorbPartition hn hL_eq hne hdisj hV₀).parts.card ≤ k := by
  rw [parts_coarsenAbsorbPartition]
  refine (Finset.card_insert_le _ _).trans ?_
  rw [Finset.card_erase_of_mem hV₀,
    Nat.sub_add_cancel (Finset.card_pos.mpr ⟨V₀, hV₀⟩)]
  exact card_coarsenParts_le hn hcard hne hdisj

/-- Every part `B` of `coarsenAbsorbPartition` has `n ≤ k * B.card`; when `4 ≤ k` and every
original part of `P` has `k * A.card ≤ (k - 2) * n`, every part of `coarsenAbsorbPartition` also
has `k * B.card ≤ (k - 1) * n`. -/
theorem card_mem_coarsenAbsorbPartition_bounds {n k : ℕ} (hn : 0 < n) (hk : 4 ≤ k)
    {P : Finpartition (Finset.univ : Finset V)} {L : List (Finset V)}
    (hL_eq : L.toFinset = P.parts) (hne : ∀ A ∈ L, A.Nonempty) (hdisj : L.Pairwise Disjoint)
    (hP_upper : ∀ A ∈ P.parts, k * A.card ≤ (k - 2) * n)
    {V₀ : Finset V} (hV₀ : V₀ ∈ coarsenParts n k L) {B : Finset V}
    (hB : B ∈ (coarsenAbsorbPartition hn hL_eq hne hdisj hV₀).parts) :
    n ≤ k * B.card ∧ k * B.card ≤ (k - 1) * n := by
  have hcov := biUnion_coarsenParts_union_remainder hn (k := k) hne hdisj
  have hupper_C : ∀ X ∈ coarsenParts n k L, k * X.card ≤ (k - 2) * n := by
    intro X hX
    by_cases hbig : 2 * n < k * X.card
    · have hmemL : X ∈ L.toFinset :=
        mem_coarsenBigParts_mem_of_mem hn hne hdisj
          ((mem_coarsenBigParts_iff n k L X).mpr ⟨hX, hbig⟩)
      exact hP_upper X (hL_eq ▸ hmemL)
    · exact (Nat.not_lt.mp hbig).trans (Nat.mul_le_mul_right n (by omega))
  rw [parts_coarsenAbsorbPartition] at hB
  rcases Finset.mem_insert.mp hB with rfl | hBerase
  · have hdisj_VU : Disjoint V₀ (coarsenRemainder n k L) := hcov.2.1 V₀ hV₀
    rw [Finset.card_union_of_disjoint hdisj_VU, Nat.mul_add]
    have hV₀_ge := (card_mem_coarsenParts_ge hn hne hdisj hV₀).2
    have hV₀_le := hupper_C V₀ hV₀
    have hU_lt := card_coarsenRemainder_lt hn (k := k) hne hdisj
    have hk_id : (k - 2) * n + n = (k - 1) * n := by
      have : k - 1 = (k - 2) + 1 := by omega
      rw [this, Nat.add_mul, one_mul]
    exact ⟨by omega, by omega⟩
  · have hBC : B ∈ coarsenParts n k L := Finset.mem_of_mem_erase hBerase
    exact ⟨(card_mem_coarsenParts_ge hn hne hdisj hBC).2,
      (hupper_C B hBC).trans (Nat.mul_le_mul_right n (by omega))⟩

/-- Sum of squared part sizes over non-large coarse parts `coarsenParts \ coarsenBigParts` is at
most `2 * n^2 / k`. -/
theorem sum_sq_sdiff_big_parts_le {n k : ℕ} (hn : 0 < n) (hk : 1 ≤ k)
    (hcard : Fintype.card V = n) {L : List (Finset V)}
    (hne : ∀ A ∈ L, A.Nonempty) (hdisj : L.Pairwise Disjoint) :
    ∑ B ∈ coarsenParts n k L \ coarsenBigParts n k L, (B.card : ℝ) ^ 2 ≤
      2 * (n : ℝ) ^ 2 / (k : ℝ) := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hcov := biUnion_coarsenParts_union_remainder hn (k := k) hne hdisj
  have hsmall_le : ∑ B ∈ coarsenParts n k L \ coarsenBigParts n k L, (B.card : ℝ) ^ 2 ≤
      (2 * (n : ℝ) / (k : ℝ)) *
        ∑ B ∈ coarsenParts n k L \ coarsenBigParts n k L, (B.card : ℝ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun B hB ↦ ?_
    have hnotbig : ¬ (2 * n < k * B.card) := by
      have hm := Finset.mem_sdiff.mp hB
      exact fun hgt ↦ hm.2 ((mem_coarsenBigParts_iff n k L B).mpr ⟨hm.1, hgt⟩)
    have hle_nat : (k : ℝ) * B.card ≤ 2 * n := by exact_mod_cast Nat.not_lt.mp hnotbig
    have hBk : (B.card : ℝ) ≤ 2 * (n : ℝ) / (k : ℝ) := (le_div_iff₀' hk_pos).mpr hle_nat
    have hBc : (0 : ℝ) ≤ (B.card : ℝ) := Nat.cast_nonneg B.card
    nlinarith
  have hsum_card : ∑ B ∈ coarsenParts n k L \ coarsenBigParts n k L, (B.card : ℝ) ≤ n := by
    have h1 : ∑ B ∈ coarsenParts n k L \ coarsenBigParts n k L, B.card ≤
        ∑ B ∈ coarsenParts n k L, B.card := Finset.sum_le_sum_of_subset Finset.sdiff_subset
    have h2 : ∑ B ∈ coarsenParts n k L, B.card ≤ n := by
      have hc : ((coarsenParts n k L).biUnion id).card = ∑ B ∈ coarsenParts n k L, B.card := by
        simpa using Finset.card_biUnion hcov.1
      rw [← hc, ← hcard]
      exact Finset.card_le_univ _
    exact_mod_cast h1.trans h2
  calc
    ∑ B ∈ coarsenParts n k L \ coarsenBigParts n k L, (B.card : ℝ) ^ 2
        ≤ (2 * (n : ℝ) / (k : ℝ)) * (n : ℝ) :=
          hsmall_le.trans (mul_le_mul_of_nonneg_left hsum_card (by positivity))
    _ = 2 * (n : ℝ) ^ 2 / (k : ℝ) := by ring

/-- Absorbing `coarsenRemainder n k L` into `V₀ ∈ coarsenParts n k L` increases `|V₀|^2` by at
most `2 * n^2 / k + n^2 / k^2`. -/
theorem absorb_remainder_sq_sub_le {n k : ℕ} (hn : 0 < n) (hk : 1 ≤ k)
    (hcard : Fintype.card V = n) {L : List (Finset V)}
    (hne : ∀ A ∈ L, A.Nonempty) (hdisj : L.Pairwise Disjoint)
    {V₀ : Finset V} (hV₀ : V₀ ∈ coarsenParts n k L) :
    ((V₀ ∪ coarsenRemainder n k L).card : ℝ) ^ 2 - (V₀.card : ℝ) ^ 2 ≤
      2 * (n : ℝ) ^ 2 / (k : ℝ) + (n : ℝ) ^ 2 / (k : ℝ) ^ 2 := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hcov := biUnion_coarsenParts_union_remainder hn (k := k) hne hdisj
  have hcard_VU : ((V₀ ∪ coarsenRemainder n k L).card : ℝ) =
      (V₀.card : ℝ) + (coarsenRemainder n k L).card := by
    exact_mod_cast Finset.card_union_of_disjoint (hcov.2.1 V₀ hV₀)
  have hU_le : ((coarsenRemainder n k L).card : ℝ) ≤ (n : ℝ) / (k : ℝ) := by
    rw [le_div_iff₀' hk_pos]
    exact_mod_cast (card_coarsenRemainder_lt hn (k := k) hne hdisj).le
  have hV₀_le : (V₀.card : ℝ) ≤ n := by
    rw [← hcard]; exact_mod_cast Finset.card_le_univ V₀
  have hU_nn : 0 ≤ ((coarsenRemainder n k L).card : ℝ) := Nat.cast_nonneg _
  have hV₀_nn : (0 : ℝ) ≤ (V₀.card : ℝ) := Nat.cast_nonneg V₀.card
  rw [hcard_VU]
  have h1 : 2 * (V₀.card : ℝ) * ((coarsenRemainder n k L).card : ℝ) ≤
      2 * (n : ℝ) * ((n : ℝ) / (k : ℝ)) := by
    nlinarith
  have h2 : ((coarsenRemainder n k L).card : ℝ) ^ 2 ≤ ((n : ℝ) / (k : ℝ)) ^ 2 :=
    pow_le_pow_left₀ hU_nn hU_le 2
  have hid1 : 2 * (n : ℝ) * ((n : ℝ) / (k : ℝ)) = 2 * (n : ℝ) ^ 2 / (k : ℝ) := by ring
  have hid2 : ((n : ℝ) / (k : ℝ)) ^ 2 = (n : ℝ) ^ 2 / (k : ℝ) ^ 2 := by ring
  linarith [show ((V₀.card : ℝ) + ((coarsenRemainder n k L).card : ℝ)) ^ 2 - (V₀.card : ℝ) ^ 2 =
    2 * (V₀.card : ℝ) * ((coarsenRemainder n k L).card : ℝ) +
      ((coarsenRemainder n k L).card : ℝ) ^ 2 by ring]

/-- Sum of squared part sizes of `coarsenAbsorbPartition` exceeds the sum over
`coarsenBigParts n k L` by at most `4 * n^2 / k + n^2 / k^2`. -/
theorem sum_sq_coarsenAbsorbPartition_le {n k : ℕ} (hn : 0 < n) (hk : 1 ≤ k)
    (hcard : Fintype.card V = n) {P : Finpartition (Finset.univ : Finset V)}
    {L : List (Finset V)} (hL_eq : L.toFinset = P.parts)
    (hne : ∀ A ∈ L, A.Nonempty) (hdisj : L.Pairwise Disjoint)
    {V₀ : Finset V} (hV₀ : V₀ ∈ coarsenParts n k L) :
    ∑ B ∈ (coarsenAbsorbPartition hn hL_eq hne hdisj hV₀).parts, (B.card : ℝ) ^ 2 ≤
      (∑ B ∈ coarsenBigParts n k L, (B.card : ℝ) ^ 2) +
        4 * (n : ℝ) ^ 2 / (k : ℝ) + (n : ℝ) ^ 2 / (k : ℝ) ^ 2 := by
  let C := coarsenParts n k L
  let Bbig := coarsenBigParts n k L
  let U := coarsenRemainder n k L
  have hVU_notMem := notMem_erase_coarsenParts_union_remainder hn (k := k) hne hdisj hV₀
  have hC_split : ∑ B ∈ C, (B.card : ℝ) ^ 2 =
      (∑ B ∈ Bbig, (B.card : ℝ) ^ 2) + ∑ B ∈ C \ Bbig, (B.card : ℝ) ^ 2 := by
    have hsub : Bbig ⊆ C := by
      intro X hX
      exact ((mem_coarsenBigParts_iff n k L X).mp hX).1
    have hunion : Bbig ∪ C \ Bbig = C := Finset.union_sdiff_of_subset hsub
    rw [← Finset.sum_union Finset.disjoint_sdiff, hunion]
  have hP''_sum :
      ∑ B ∈ (coarsenAbsorbPartition hn hL_eq hne hdisj hV₀).parts, (B.card : ℝ) ^ 2 =
        (∑ B ∈ C, (B.card : ℝ) ^ 2) - (V₀.card : ℝ) ^ 2 + ((V₀ ∪ U).card : ℝ) ^ 2 := by
    rw [parts_coarsenAbsorbPartition, Finset.sum_insert hVU_notMem]
    have her := Finset.add_sum_erase C (fun B ↦ (B.card : ℝ) ^ 2) hV₀
    linarith
  have hsmall := sum_sq_sdiff_big_parts_le hn hk hcard hne hdisj
  have hVU_sq := absorb_remainder_sq_sub_le hn hk hcard hne hdisj hV₀
  have h24 : 2 * (n : ℝ) ^ 2 / (k : ℝ) + 2 * (n : ℝ) ^ 2 / (k : ℝ) =
      4 * (n : ℝ) ^ 2 / (k : ℝ) := by
    ring
  dsimp only [C, Bbig, U] at hC_split hP''_sum
  linarith

end Completions

end Papers.arxiv_2609_07896
