module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wenjing Chen, Yixin Chen, Victoria G.
   Crawford, "Bicriteria Algorithms for Submodular Cover with Partition and Fairness
   Constraints", arXiv:2601.11755, https://arxiv.org/abs/2601.11755. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_11755.PMFHelpers
import Mathlib.Data.List.Sort
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Randomized Block-Greedy Engine and Algorithm `nonmono-bi`

This module formalizes:
1. The shared randomized block-greedy framework (`randBlockPart`, `randBlockRound`,
   `randBlockGreedy`) used by both `nonmono-bi` (Algorithm 1, `main.tex:399-415`) and
   `Greedy-Subroutine-Nonmono` (Algorithm 5, `main.tex:1022-1033`).
2. **Lemma `lem:nonmono`** (`main.tex:1053-1076`) and the master expectation bound
   `randBlockGreedy_expect_ge`.
3. **Theorem `thm:nonmonobi`** (`main.tex:418-423, 667-720`): `nonmono-bi` achieves a
   `(1/e - ε, ⌈2/ε⌉)`-bicriteria approximation in expectation for non-monotone SMP in
   `O(nv/ε)` value queries.

## Main definitions

* `Papers.arxiv_2601_11755.randTopStep`, `Papers.arxiv_2601_11755.randBlockPart`,
  `Papers.arxiv_2601_11755.randBlockGreedy`: randomized block-greedy transition kernels.
* `Papers.arxiv_2601_11755.nonmonoBi`: Algorithm 1 (`nonmono-bi`, `main.tex:399-415`).

## Main results

* `Papers.arxiv_2601_11755.randBlockPart_gain_bound`: per-partition expected gain bound
  (`Lemma lem:nonmono`, `main.tex:1053-1076`).
* `Papers.arxiv_2601_11755.randBlockGreedy_expect_ge`: master expectation bound
  `(1 / exp 1) * (1 - 2 / (φ + 1)) * f O ≤ E[f(S)]`.
* `Papers.arxiv_2601_11755.nonmono_bi_guarantee`: **Theorem `thm:nonmonobi`**
  (`main.tex:418-423, 667-720`).
-/

public section

namespace Papers.arxiv_2601_11755

open Cslib.Algorithms.Lean.Submodular

/-! ## Randomized Block-Greedy Engine -/

section RandBlockGreedy

variable {α : Type*} [DecidableEq α]

/-- Top at most `m` elements of `part \ S` with strictly positive marginal gain `Δf(S, x)`,
sorted in descending order of marginal gain. Equivalent to Buchbinder et al.'s (2014) dummy
zero-gain element padding for non-monotone random greedy. -/
noncomputable def topPosCandidates (f : Finset α → ℝ) (part : Finset α) (m : ℕ)
    (S : Finset α) : List α :=
  let pos := ((part \ S).filter fun x => 0 < marginalGain f S x).toList
  (pos.mergeSort fun a b => decide (marginalGain f S b ≤ marginalGain f S a)).take m

private theorem topPosCandidates_nodup (f : Finset α → ℝ) (part : Finset α) (m : ℕ)
    (S : Finset α) : (topPosCandidates f part m S).Nodup := by
  dsimp only [topPosCandidates]
  have hperm := List.mergeSort_perm
    (((part \ S).filter fun x => 0 < marginalGain f S x).toList)
    (fun a b => decide (marginalGain f S b ≤ marginalGain f S a))
  exact (hperm.nodup_iff.mpr (Finset.nodup_toList _)).take

private theorem topPosCandidates_mem (f : Finset α → ℝ) (part : Finset α) (m : ℕ)
    (S : Finset α) {x : α} (hx : x ∈ topPosCandidates f part m S) :
    x ∈ part ∧ x ∉ S ∧ 0 < marginalGain f S x := by
  dsimp only [topPosCandidates] at hx
  have hx1 := List.mem_of_mem_take hx
  have hperm := List.mergeSort_perm
    (((part \ S).filter fun x => 0 < marginalGain f S x).toList)
    (fun a b => decide (marginalGain f S b ≤ marginalGain f S a))
  have hx2 : x ∈ (part \ S).filter fun x => 0 < marginalGain f S x := by
    rw [← Finset.mem_toList, ← hperm.mem_iff]; exact hx1
  rw [Finset.mem_filter, Finset.mem_sdiff] at hx2
  exact ⟨hx2.1.1, hx2.1.2, hx2.2⟩

private theorem topPosCandidates_length_le (f : Finset α → ℝ) (part : Finset α) (m : ℕ)
    (S : Finset α) : (topPosCandidates f part m S).length ≤ m := by
  dsimp only [topPosCandidates]
  exact List.length_take_le m _

/-- Maximality of `topPosCandidates`: for any `A ⊆ part` of size `≤ m`,
`∑ a ∈ A, max (Δf(S, a)) 0 ≤ ∑ x ∈ (topPosCandidates f part m S).toFinset, Δf(S, x)`. -/
private theorem sum_max_zero_le_sum_topPosCandidates (f : Finset α → ℝ) (part : Finset α)
    {m : ℕ} (S : Finset α) {A : Finset α} (hA : A ⊆ part) (hAcard : A.card ≤ m) :
    ∑ a ∈ A, max (marginalGain f S a) 0 ≤
      ∑ x ∈ (topPosCandidates f part m S).toFinset, marginalGain f S x := by
  classical
  let posSet : Finset α := (part \ S).filter fun x => 0 < marginalGain f S x
  let le_mg : α → α → Bool := fun a b => decide (marginalGain f S b ≤ marginalGain f S a)
  let sorted : List α := posSet.toList.mergeSort le_mg
  have hperm : sorted.Perm posSet.toList := List.mergeSort_perm _ _
  have hnodup_s : sorted.Nodup := hperm.nodup_iff.mpr (Finset.nodup_toList posSet)
  have hsorted : sorted.Pairwise (fun a b => le_mg a b = true) :=
    List.pairwise_mergeSort
      (by
        intro a b c hab hbc
        simp only [le_mg, decide_eq_true_eq] at hab hbc ⊢
        exact hbc.trans hab)
      (by
        intro a b
        simp only [le_mg, Bool.or_eq_true, decide_eq_true_eq]
        exact le_total (marginalGain f S b) (marginalGain f S a)) _
  have hmem_s : ∀ x, x ∈ sorted ↔ x ∈ posSet := fun x => by
    rw [hperm.mem_iff, Finset.mem_toList]
  let Apos : Finset α := A.filter fun a => a ∉ S ∧ 0 < marginalGain f S a
  have hApos_sub : Apos ⊆ posSet := by
    intro a ha
    rw [Finset.mem_filter] at ha
    exact Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hA ha.1, ha.2.1⟩, ha.2.2⟩
  have hsum_A : ∑ a ∈ A, max (marginalGain f S a) 0 = ∑ a ∈ Apos, marginalGain f S a := by
    have hsplit : ∑ a ∈ A, max (marginalGain f S a) 0 =
        ∑ a ∈ Apos, max (marginalGain f S a) 0 := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ A) fun a haA haNot => ?_
      rw [Finset.mem_filter, not_and, not_and_or, not_not] at haNot
      rcases haNot haA with haS | hle
      · rw [marginalGain_of_mem haS, max_self]
      · exact max_eq_right (not_lt.mp hle)
    rw [hsplit]
    refine Finset.sum_congr rfl fun a ha => ?_
    exact max_eq_left (Finset.mem_filter.mp ha).2.2.le
  rw [hsum_A]
  let T : Finset α := (sorted.take m).toFinset
  change ∑ a ∈ Apos, marginalGain f S a ≤ ∑ x ∈ T, marginalGain f S x
  by_cases hlen : sorted.length ≤ m
  · have hT_eq : T = posSet := by
      ext x
      simp [T, List.take_of_length_le hlen, hmem_s]
    rw [hT_eq]
    refine Finset.sum_le_sum_of_subset_of_nonneg hApos_sub fun x hx _ => ?_
    exact (Finset.mem_filter.mp hx).2.le
  · push Not at hlen
    have hT_card : T.card = m := by
      rw [List.toFinset_card_of_nodup hnodup_s.take, List.length_take, Nat.min_eq_left hlen.le]
    have hApos_card : Apos.card ≤ T.card := by
      rw [hT_card]
      exact (Finset.card_le_card (Finset.filter_subset _ A)).trans hAcard
    -- Split `Apos` and `T` into `Apos ∩ T` and their set differences
    have hdisj1 : Disjoint (Apos ∩ T) (Apos \ T) :=
      Finset.disjoint_left.mpr fun x hx1 hx2 =>
        (Finset.mem_sdiff.mp hx2).2 (Finset.mem_inter.mp hx1).2
    have hdisj2 : Disjoint (T ∩ Apos) (T \ Apos) :=
      Finset.disjoint_left.mpr fun x hx1 hx2 =>
        (Finset.mem_sdiff.mp hx2).2 (Finset.mem_inter.mp hx1).2
    have hA_eq : (Apos ∩ T) ∪ (Apos \ T) = Apos := by ext x; simp
    have hT_eq : (T ∩ Apos) ∪ (T \ Apos) = T := by ext x; simp
    have hA_split : ∑ a ∈ Apos, marginalGain f S a =
        (∑ a ∈ Apos ∩ T, marginalGain f S a) + ∑ a ∈ Apos \ T, marginalGain f S a := by
      rw [← Finset.sum_union hdisj1, hA_eq]
    have hT_split : ∑ x ∈ T, marginalGain f S x =
        (∑ x ∈ Apos ∩ T, marginalGain f S x) + ∑ x ∈ T \ Apos, marginalGain f S x := by
      rw [Finset.inter_comm, ← Finset.sum_union hdisj2, hT_eq]
    rw [hA_split, hT_split]
    refine add_le_add le_rfl ?_
    -- Every `x ∈ T` has `marginalGain f S x ≥ marginalGain f S a` for every `a ∈ Apos \ T`
    have hcard_diff : (Apos \ T).card ≤ (T \ Apos).card := by
      have h1 := Finset.card_sdiff_add_card_inter Apos T
      have h2 := Finset.card_sdiff_add_card_inter T Apos
      rw [Finset.inter_comm T Apos] at h2
      omega
    -- Pivot value `v_m = marginalGain f S sorted[m - 1]` (or handle `Apos \ T = ∅`)
    by_cases hne : (Apos \ T).Nonempty
    · have hmpos : 0 < m := by
        have hpos : 0 < (Apos \ T).card := hne.card_pos
        have hsub : (Apos \ T).card ≤ Apos.card := Finset.card_le_card Finset.sdiff_subset
        omega
      let pivot : ℝ := marginalGain f S sorted[m - 1]
      have hge_pivot : ∀ x ∈ T \ Apos, pivot ≤ marginalGain f S x := by
        intro x hx
        have hxT : x ∈ sorted.take m := List.mem_toFinset.mp (Finset.mem_sdiff.mp hx).1
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hxT
        rw [List.length_take, Nat.min_eq_left hlen.le] at hi
        rw [List.getElem_take]
        by_cases heq : i = m - 1
        · subst heq; exact le_rfl
        · have hlt : i < m - 1 := by omega
          have hp := List.pairwise_iff_getElem.mp hsorted i (m - 1) (hi.trans hlen) (by omega) hlt
          simp only [le_mg, decide_eq_true_eq] at hp
          exact hp
      have hle_pivot : ∀ a ∈ Apos \ T, marginalGain f S a ≤ pivot := by
        intro a ha
        have haS : a ∈ sorted := (hmem_s a).mpr (hApos_sub (Finset.mem_sdiff.mp ha).1)
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem haS
        have hge_m : m ≤ j := by
          by_contra hlt
          push Not at hlt
          have hmemT : sorted[j] ∈ T := by
            refine List.mem_toFinset.mpr ?_
            have : j < (sorted.take m).length := by
              rw [List.length_take, Nat.min_eq_left hlen.le]; exact hlt
            have heq : (sorted.take m)[j] = sorted[j] := List.getElem_take
            rw [← heq]
            exact List.getElem_mem this
          exact (Finset.mem_sdiff.mp ha).2 hmemT
        have hlt : m - 1 < j := by omega
        have hp := List.pairwise_iff_getElem.mp hsorted (m - 1) j (by omega) hj hlt
        simp only [le_mg, decide_eq_true_eq] at hp
        exact hp
      have hpivot_nonneg : 0 ≤ pivot := by
        have hmem_p : sorted[m - 1] ∈ posSet := (hmem_s _).mp (List.getElem_mem (by omega))
        exact (Finset.mem_filter.mp hmem_p).2.le
      calc ∑ a ∈ Apos \ T, marginalGain f S a
          ≤ ∑ _a ∈ Apos \ T, pivot := Finset.sum_le_sum hle_pivot
        _ = ((Apos \ T).card : ℝ) * pivot := by simp
        _ ≤ ((T \ Apos).card : ℝ) * pivot :=
            mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard_diff) hpivot_nonneg
        _ = ∑ _x ∈ T \ Apos, pivot := by simp
        _ ≤ ∑ x ∈ T \ Apos, marginalGain f S x := Finset.sum_le_sum hge_pivot
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty]
      refine Finset.sum_nonneg fun x hx => ?_
      have hx_pos := (topPosCandidates_mem f part m S (List.mem_toFinset.mp
        (Finset.mem_sdiff.mp hx).1)).2.2
      exact hx_pos.le

/-- One randomized top-`m` greedy step inside `part`: uniformly pick `idx : Fin m`; if
`idx < (topPosCandidates f part m S).length`, insert that element into `S`, else keep `S`. -/
noncomputable def randTopStep (f : Finset α → ℝ) (part : Finset α) (m : ℕ)
    (hm : 0 < m) (S : Finset α) : PMF (Finset α) :=
  have : NeZero m := ⟨Nat.ne_of_gt hm⟩
  let L := topPosCandidates f part m S
  (Cslib.Probability.PMF.uniformOfFintype (Fin m)).map fun idx =>
    if h : idx.val < L.length then insert L[idx.val] S else S

private theorem randTopStep_support_spec {f : Finset α → ℝ} {part : Finset α} {m : ℕ}
    (hm : 0 < m) {S S' : Finset α} (hS' : S' ∈ (randTopStep f part m hm S).support) :
    S ⊆ S' ∧ S' \ S ⊆ part ∧ (S' \ S).card ≤ 1 := by
  have : NeZero m := ⟨Nat.ne_of_gt hm⟩
  dsimp only [randTopStep] at hS'
  rw [PMF.mem_support_map_iff] at hS'
  obtain ⟨idx, -, rfl⟩ := hS'
  split_ifs with h
  · have hmem := topPosCandidates_mem f part m S (List.getElem_mem h)
    refine ⟨Finset.subset_insert _ S, ?_, ?_⟩
    · intro x hx
      rw [Finset.mem_sdiff, Finset.mem_insert] at hx
      rcases hx.1 with rfl | hxS
      · exact hmem.1
      · exact absurd hxS hx.2
    · have hsub : insert (topPosCandidates f part m S)[idx.val] S \ S ⊆
          {(topPosCandidates f part m S)[idx.val]} := by
        intro x hx
        rw [Finset.mem_sdiff, Finset.mem_insert] at hx
        exact Finset.mem_singleton.mpr (hx.1.resolve_right hx.2)
      exact (Finset.card_le_card hsub).trans (by simp)
  · simp

private theorem randTopStep_expect_gain {ι : Type*} [Fintype ι]
    {P : DisjointPartition α ι} {f : Finset α → ℝ} {j : ι} {m : ℕ}
    (hm : 0 < m) {S : Finset α} (hS : S ⊆ P.ground)
    {A : Finset α} (hA : A ⊆ P.part j) (hAcard : A.card ≤ m) :
    (1 / (m : ℝ)) * ∑ a ∈ A, max (marginalGain f S a) 0 ≤
      pmfExpect P (randTopStep f (P.part j) m hm S) (fun S' => f S' - f S) := by
  have : NeZero m := ⟨Nat.ne_of_gt hm⟩
  let L := topPosCandidates f (P.part j) m S
  have hmap_sub : ∀ idx : Fin m,
      (if h : idx.val < L.length then insert L[idx.val] S else S) ⊆ P.ground := by
    intro idx
    split_ifs with h
    · exact Finset.insert_subset
        (P.part_subset_ground j (topPosCandidates_mem f (P.part j) m S (List.getElem_mem h)).1) hS
    · exact hS
  dsimp only [randTopStep]
  rw [pmfExpect_map_fin _ hmap_sub]
  have hsum_eq :
      (∑ i : Fin m,
        (f (if h : i.val < L.length then insert L[i.val] S else S) - f S)) =
      ∑ x ∈ L.toFinset, marginalGain f S x := by
    have h1 :
        (∑ i : Fin m,
          (f (if h : i.val < L.length then insert L[i.val] S else S) - f S)) =
        ∑ i : Fin m, if h : i.val < L.length then marginalGain f S L[i.val] else 0 := by
      refine Finset.sum_congr rfl fun i _ => ?_
      split_ifs <;> simp [marginalGain]
    rw [h1]
    have hlen : L.length ≤ m := topPosCandidates_length_le f (P.part j) m S
    have hnodup : L.Nodup := topPosCandidates_nodup f (P.part j) m S
    rw [Fin.sum_univ_eq_sum_range (fun k =>
      if h : k < L.length then marginalGain f S L[k] else 0) m]
    have hsplit :
        (∑ k ∈ Finset.range m, if h : k < L.length then marginalGain f S L[k] else 0) =
        ∑ k ∈ Finset.range L.length, if h : k < L.length then marginalGain f S L[k] else 0 := by
      symm
      refine Finset.sum_subset (Finset.range_mono hlen) fun k _ hknot => ?_
      rw [Finset.mem_range] at hknot
      simp [hknot]
    rw [hsplit]
    by_cases hL0 : L.length = 0
    · have hLnil : L = [] := List.eq_nil_of_length_eq_zero hL0
      simp [hLnil]
    · refine Finset.sum_nbij' (fun k => if h : k < L.length then L[k] else L[0]'(by omega))
        (fun x => L.idxOf x) ?_ ?_ ?_ ?_ ?_
      · intro k hk
        have hklt := Finset.mem_range.mp hk
        simp only [hklt, ↓reduceDIte]
        exact List.mem_toFinset.mpr (List.getElem_mem hklt)
      · intro x hx
        exact Finset.mem_range.mpr (List.idxOf_lt_length_of_mem (List.mem_toFinset.mp hx))
      · intro k hk
        have hklt := Finset.mem_range.mp hk
        simp only [hklt, ↓reduceDIte]
        exact List.Nodup.idxOf_getElem hnodup k hklt
      · intro x hx
        have hxL := List.mem_toFinset.mp hx
        have hlt := List.idxOf_lt_length_of_mem hxL
        simp only [hlt, ↓reduceDIte]
        exact List.getElem_idxOf hlt
      · intro k hk
        have hklt := Finset.mem_range.mp hk
        simp [hklt]
  rw [hsum_eq]
  exact mul_le_mul_of_nonneg_left
    (sum_max_zero_le_sum_topPosCandidates f (P.part j) S hA hAcard) (by positivity)

private theorem randTopStep_prob_not_mem {ι : Type*} [Fintype ι]
    {P : DisjointPartition α ι} {f : Finset α → ℝ} {j : ι} {m : ℕ}
    (hm : 0 < m) {S : Finset α} (hS : S ⊆ P.ground) {e : α} (heS : e ∉ S) :
    (if e ∈ P.part j then 1 - 1 / (m : ℝ) else 1) ≤
      pmfProb P (randTopStep f (P.part j) m hm S) (fun S' => e ∉ S') := by
  have : NeZero m := ⟨Nat.ne_of_gt hm⟩
  let L := topPosCandidates f (P.part j) m S
  have hmap_sub : ∀ idx : Fin m,
      (if h : idx.val < L.length then insert L[idx.val] S else S) ⊆ P.ground := by
    intro idx
    split_ifs with h
    · exact Finset.insert_subset
        (P.part_subset_ground j (topPosCandidates_mem f (P.part j) m S (List.getElem_mem h)).1) hS
    · exact hS
  rw [pmfProb_eq]
  dsimp only [randTopStep]
  rw [pmfExpect_map_fin _ hmap_sub]
  have hnodup : L.Nodup := topPosCandidates_nodup f (P.part j) m S
  by_cases hep : e ∈ P.part j
  · simp only [hep, ↓reduceIte]
    -- At most one `idx : Fin m` inserts `e`
    have hcount_bad : (Finset.univ.filter fun idx : Fin m =>
        e ∈ (if h : idx.val < L.length then insert L[idx.val] S else S)).card ≤ 1 := by
      refine Finset.card_le_one.mpr fun i hi j' hj' => ?_
      rw [Finset.mem_filter] at hi hj'
      have hi_mem := hi.2
      have hj_mem := hj'.2
      split_ifs at hi_mem with hiL
      · split_ifs at hj_mem with hjL
        · have hei : e = L[i.val] := (Finset.mem_insert.mp hi_mem).resolve_right heS
          have hej : e = L[j'.val] := (Finset.mem_insert.mp hj_mem).resolve_right heS
          have hveq : i.val = j'.val :=
            Fin.mk.inj ((List.nodup_iff_injective_getElem.mp hnodup)
              (a₁ := ⟨i.val, hiL⟩) (a₂ := ⟨j'.val, hjL⟩) (hei.symm.trans hej))
          exact Fin.ext hveq
        · exact absurd hj_mem heS
      · exact absurd hi_mem heS
    have hsum_good :
        (∑ idx : Fin m,
          if e ∉ (if h : idx.val < L.length then insert L[idx.val] S else S)
          then (1 : ℝ) else 0) =
        ((m : ℝ) - ((Finset.univ.filter fun idx : Fin m =>
          e ∈ (if h : idx.val < L.length then insert L[idx.val] S else S)).card : ℝ)) := by
      have htot :
          (∑ idx : Fin m,
            if e ∉ (if h : idx.val < L.length then insert L[idx.val] S else S)
            then (1 : ℝ) else 0) +
          (∑ idx : Fin m,
            if e ∈ (if h : idx.val < L.length then insert L[idx.val] S else S)
            then (1 : ℝ) else 0) = (m : ℝ) := by
        rw [← Finset.sum_add_distrib]
        have h1 : ∀ idx : Fin m,
            (if e ∉ (if h : idx.val < L.length then insert L[idx.val] S else S)
              then (1 : ℝ) else 0) +
            (if e ∈ (if h : idx.val < L.length then insert L[idx.val] S else S)
              then (1 : ℝ) else 0) = 1 := fun idx => by split_ifs <;> simp_all
        rw [Finset.sum_congr rfl fun idx _ => h1 idx]
        simp
      have hbad_eq :
          (∑ idx : Fin m,
            if e ∈ (if h : idx.val < L.length then insert L[idx.val] S else S)
            then (1 : ℝ) else 0) =
          ((Finset.univ.filter fun idx : Fin m =>
            e ∈ (if h : idx.val < L.length then insert L[idx.val] S else S)).card : ℝ) := by
        rw [Finset.sum_boole]
      linarith
    rw [hsum_good]
    have hbad_real : ((Finset.univ.filter fun idx : Fin m =>
        e ∈ (if h : idx.val < L.length then insert L[idx.val] S else S)).card : ℝ) ≤ 1 := by
      exact_mod_cast hcount_bad
    have hmpos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
    calc 1 - 1 / (m : ℝ) = (1 / (m : ℝ)) * ((m : ℝ) - 1) := by field_simp
      _ ≤ (1 / (m : ℝ)) * ((m : ℝ) - _) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  · simp only [hep, ↓reduceIte]
    have hall : ∀ idx : Fin m,
        e ∉ (if h : idx.val < L.length then insert L[idx.val] S else S) := by
      intro idx
      split_ifs with h
      · intro hmem
        rcases Finset.mem_insert.mp hmem with rfl | hmemS
        · exact hep (topPosCandidates_mem f (P.part j) m S (List.getElem_mem h)).1
        · exact heS hmemS
      · exact heS
    have hsum : (∑ idx : Fin m,
        if e ∉ (if h : idx.val < L.length then insert L[idx.val] S else S)
        then (1 : ℝ) else 0) = (m : ℝ) := by
      simp [hall]
    rw [hsum]
    have hmpos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
    field_simp
    exact le_rfl

/-- Run `t` randomized top-`m` steps in partition `part`. -/
noncomputable def randTopSteps (f : Finset α → ℝ) (part : Finset α) (m : ℕ)
    (hm : 0 < m) : ℕ → Finset α → PMF (Finset α)
  | 0, S => PMF.pure S
  | t + 1, S => (randTopSteps f part m hm t S).bind (randTopStep f part m hm)

/-- Run one partition block of `r` steps with pool size `φ * r` (no-op if `r = 0`). -/
noncomputable def randBlockPart (f : Finset α → ℝ) (part : Finset α) (φ r : ℕ)
    (hφ : 0 < φ) (S : Finset α) : PMF (Finset α) :=
  if hr : 0 < r then
    randTopSteps f part (φ * r) (Nat.mul_pos hφ hr) r S
  else
    PMF.pure S

/-- Prefix of one outer round across partitions `0, 1, ..., j - 1` of a `Fin N` partition. -/
noncomputable def randBlockRoundPrefix {N : ℕ} (P : DisjointPartition α (Fin N))
    (f : Finset α → ℝ) (r : Fin N → ℕ) (φ : ℕ) (hφ : 0 < φ) :
    (k : ℕ) → k ≤ N → Finset α → PMF (Finset α)
  | 0, _, S => PMF.pure S
  | k + 1, hk, S =>
    (randBlockRoundPrefix P f r φ hφ k (Nat.le_of_succ_le hk) S).bind
      (randBlockPart f (P.part ⟨k, hk⟩) φ (r ⟨k, hk⟩) hφ)

/-- One complete outer round over all `N` partitions. -/
noncomputable def randBlockRound {N : ℕ} (P : DisjointPartition α (Fin N))
    (f : Finset α → ℝ) (r : Fin N → ℕ) (φ : ℕ) (hφ : 0 < φ) (S : Finset α) : PMF (Finset α) :=
  randBlockRoundPrefix P f r φ hφ N le_rfl S

/-- Prefix of `i` outer rounds starting from `∅`. -/
noncomputable def randBlockGreedyPrefix {N : ℕ} (P : DisjointPartition α (Fin N))
    (f : Finset α → ℝ) (r : Fin N → ℕ) (φ : ℕ) (hφ : 0 < φ) : ℕ → PMF (Finset α)
  | 0 => PMF.pure ∅
  | i + 1 => (randBlockGreedyPrefix P f r φ hφ i).bind (randBlockRound P f r φ hφ)

/-- Complete `φ`-round randomized block-greedy algorithm. -/
noncomputable def randBlockGreedy {N : ℕ} (P : DisjointPartition α (Fin N))
    (f : Finset α → ℝ) (r : Fin N → ℕ) (φ : ℕ) (hφ : 0 < φ) : PMF (Finset α) :=
  randBlockGreedyPrefix P f r φ hφ φ

/-! ### Support, subset, and cardinality invariants -/

private theorem randTopSteps_support_spec {f : Finset α → ℝ} {part : Finset α} {m : ℕ}
    (hm : 0 < m) : ∀ (t : ℕ) {S S' : Finset α},
    S' ∈ (randTopSteps f part m hm t S).support →
      S ⊆ S' ∧ S' \ S ⊆ part ∧ (S' \ S).card ≤ t := by
  intro t
  induction t with
  | zero =>
    intro S S' h
    simp only [randTopSteps, PMF.support_pure, Set.mem_singleton_iff] at h
    subst h
    simp
  | succ t ih =>
    intro S S' h
    simp only [randTopSteps, PMF.mem_support_bind_iff] at h
    obtain ⟨S₁, hS₁, hstep⟩ := h
    obtain ⟨hsub1, hpart1, hcard1⟩ := ih hS₁
    obtain ⟨hsub2, hpart2, hcard2⟩ := randTopStep_support_spec hm hstep
    refine ⟨hsub1.trans hsub2, ?_, ?_⟩
    · intro x hx
      by_cases hx1 : x ∈ S₁
      · exact hpart1 (Finset.mem_sdiff.mpr ⟨hx1, (Finset.mem_sdiff.mp hx).2⟩)
      · exact hpart2 (Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hx).1, hx1⟩)
    · have hsub_union : S' \ S ⊆ (S' \ S₁) ∪ (S₁ \ S) := by
        intro x hx
        by_cases hx1 : x ∈ S₁
        · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hx1, (Finset.mem_sdiff.mp hx).2⟩)
        · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hx).1, hx1⟩)
      calc (S' \ S).card ≤ ((S' \ S₁) ∪ (S₁ \ S)).card := Finset.card_le_card hsub_union
        _ ≤ (S' \ S₁).card + (S₁ \ S).card := Finset.card_union_le _ _
        _ ≤ 1 + t := Nat.add_le_add hcard2 hcard1
        _ = t + 1 := Nat.add_comm 1 t

theorem randBlockPart_support_spec {f : Finset α → ℝ} {part : Finset α} {φ r : ℕ}
    (hφ : 0 < φ) {S S' : Finset α} (hS' : S' ∈ (randBlockPart f part φ r hφ S).support) :
    S ⊆ S' ∧ S' \ S ⊆ part ∧ (S' \ S).card ≤ r := by
  dsimp only [randBlockPart] at hS'
  split_ifs at hS' with hr
  · exact randTopSteps_support_spec _ r hS'
  · simp only [PMF.support_pure, Set.mem_singleton_iff] at hS'
    subst hS'
    simp

theorem randBlockPart_supported {ι : Type*} [Fintype ι] {P : DisjointPartition α ι}
    {f : Finset α → ℝ} {j : ι} {φ r : ℕ} (hφ : 0 < φ)
    {S : Finset α} (hS : S ⊆ P.ground) :
    SupportedInGround P (randBlockPart f (P.part j) φ r hφ S) := by
  refine ⟨fun S' hS' x hx => ?_⟩
  by_cases hxS : x ∈ S
  · exact hS hxS
  · exact P.part_subset_ground j
      ((randBlockPart_support_spec hφ hS').2.1 (Finset.mem_sdiff.mpr ⟨hx, hxS⟩))

theorem randBlockRoundPrefix_support_spec {N : ℕ} {P : DisjointPartition α (Fin N)}
    {f : Finset α → ℝ} {r : Fin N → ℕ} {φ : ℕ} (hφ : 0 < φ) :
    ∀ (k : ℕ) (hk : k ≤ N) {S S' : Finset α},
      S' ∈ (randBlockRoundPrefix P f r φ hφ k hk S).support →
        S ⊆ S' ∧
        (∀ j : Fin N, ((S' \ S) ∩ P.part j).card ≤ if j.val < k then r j else 0) ∧
        (∀ x ∈ S' \ S, ∃ j : Fin N, j.val < k ∧ x ∈ P.part j) := by
  intro k
  induction k with
  | zero =>
    intro _ S S' h
    simp only [randBlockRoundPrefix, PMF.support_pure, Set.mem_singleton_iff] at h
    subst h
    simp
  | succ k ih =>
    intro hk S S' h
    simp only [randBlockRoundPrefix, PMF.mem_support_bind_iff] at h
    obtain ⟨S₁, hS₁, hpart⟩ := h
    obtain ⟨hsub1, hcap1, hloc1⟩ := ih (Nat.le_of_succ_le hk) hS₁
    obtain ⟨hsub2, hpart2, hcard2⟩ := randBlockPart_support_spec hφ hpart
    refine ⟨hsub1.trans hsub2, fun j => ?_, fun x hx => ?_⟩
    · have hsplit : (S' \ S) ∩ P.part j ⊆ ((S' \ S₁) ∩ P.part j) ∪ ((S₁ \ S) ∩ P.part j) := by
        intro x hx
        rw [Finset.mem_inter, Finset.mem_sdiff] at hx
        by_cases hx1 : x ∈ S₁
        · exact Finset.mem_union_right _
            (Finset.mem_inter.mpr ⟨Finset.mem_sdiff.mpr ⟨hx1, hx.1.2⟩, hx.2⟩)
        · exact Finset.mem_union_left _
            (Finset.mem_inter.mpr ⟨Finset.mem_sdiff.mpr ⟨hx.1.1, hx1⟩, hx.2⟩)
      by_cases hjk : j.val = k
      · have hj_eq : j = ⟨k, hk⟩ := Fin.ext hjk
        subst hj_eq
        have h10 : ((S₁ \ S) ∩ P.part ⟨k, hk⟩).card = 0 := by
          have hcap := hcap1 ⟨k, hk⟩
          simp only [lt_self_iff_false, ↓reduceIte, nonpos_iff_eq_zero] at hcap
          exact hcap
        have h2le : ((S' \ S₁) ∩ P.part ⟨k, hk⟩).card ≤ r ⟨k, hk⟩ :=
          (Finset.card_le_card Finset.inter_subset_left).trans hcard2
        have : ((S' \ S) ∩ P.part ⟨k, hk⟩).card ≤ r ⟨k, hk⟩ := by
          calc ((S' \ S) ∩ P.part ⟨k, hk⟩).card
              ≤ (((S' \ S₁) ∩ P.part ⟨k, hk⟩) ∪ ((S₁ \ S) ∩ P.part ⟨k, hk⟩)).card :=
                Finset.card_le_card hsplit
            _ ≤ ((S' \ S₁) ∩ P.part ⟨k, hk⟩).card + ((S₁ \ S) ∩ P.part ⟨k, hk⟩).card :=
                Finset.card_union_le _ _
            _ ≤ r ⟨k, hk⟩ + 0 := Nat.add_le_add h2le h10.le
            _ = r ⟨k, hk⟩ := Nat.add_zero _
        simpa using this
      · have hdisj : Disjoint (S' \ S₁) (P.part j) :=
          (P.pairwise_disjoint (show (⟨k, hk⟩ : Fin N) ≠ j from fun heq =>
            hjk (congrArg Fin.val heq).symm)).mono_left hpart2
        have h20 : (S' \ S₁) ∩ P.part j = ∅ := Finset.disjoint_iff_inter_eq_empty.mp hdisj
        have hsub' : (S' \ S) ∩ P.part j ⊆ (S₁ \ S) ∩ P.part j := by
          simpa [h20] using hsplit
        have hcap := (Finset.card_le_card hsub').trans (hcap1 j)
        by_cases hlt : j.val < k
        · have hlt' : j.val < k + 1 := Nat.lt_succ_of_lt hlt
          simpa [hlt, hlt'] using hcap
        · have hnot' : ¬ j.val < k + 1 := by omega
          simpa [hlt, hnot'] using hcap
    · by_cases hx1 : x ∈ S₁
      · obtain ⟨j, hjlt, hxj⟩ := hloc1 x (Finset.mem_sdiff.mpr ⟨hx1, (Finset.mem_sdiff.mp hx).2⟩)
        exact ⟨j, Nat.lt_succ_of_lt hjlt, hxj⟩
      · exact ⟨⟨k, hk⟩, Nat.lt_succ_self k,
          hpart2 (Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hx).1, hx1⟩)⟩

theorem randBlockRound_supported {N : ℕ} {P : DisjointPartition α (Fin N)}
    {f : Finset α → ℝ} {r : Fin N → ℕ} {φ : ℕ} (hφ : 0 < φ)
    {S : Finset α} (hS : S ⊆ P.ground) :
    SupportedInGround P (randBlockRound P f r φ hφ S) := by
  refine ⟨fun S' hS' x hx => ?_⟩
  by_cases hxS : x ∈ S
  · exact hS hxS
  · obtain ⟨j, _, hxj⟩ := (randBlockRoundPrefix_support_spec hφ N le_rfl hS').2.2 x
      (Finset.mem_sdiff.mpr ⟨hx, hxS⟩)
    exact P.part_subset_ground j hxj

theorem randBlockGreedyPrefix_supported {N : ℕ} {P : DisjointPartition α (Fin N)}
    {f : Finset α → ℝ} {r : Fin N → ℕ} {φ : ℕ} (hφ : 0 < φ) (i : ℕ) :
    SupportedInGround P (randBlockGreedyPrefix P f r φ hφ i) := by
  induction i with
  | zero =>
    refine ⟨fun S hS => ?_⟩
    simp only [randBlockGreedyPrefix, PMF.support_pure, Set.mem_singleton_iff] at hS
    subst hS
    exact Finset.empty_subset _
  | succ i ih =>
    exact supportedInGround_bind fun S hS => randBlockRound_supported hφ (ih.subset S hS)

theorem randBlockGreedyPrefix_cap {N : ℕ} {P : DisjointPartition α (Fin N)}
    {f : Finset α → ℝ} {r : Fin N → ℕ} {φ : ℕ} (hφ : 0 < φ) :
    ∀ (i : ℕ) {S : Finset α}, S ∈ (randBlockGreedyPrefix P f r φ hφ i).support →
      IsPartitionCapFeasible P (fun j => i * r j) S := by
  intro i
  induction i with
  | zero =>
    intro S hS
    simp only [randBlockGreedyPrefix, PMF.support_pure, Set.mem_singleton_iff] at hS
    subst hS
    exact ⟨Finset.empty_subset _, fun _ => by simp⟩
  | succ i ih =>
    intro S hS
    simp only [randBlockGreedyPrefix, PMF.mem_support_bind_iff] at hS
    obtain ⟨S₁, hS₁, hround⟩ := hS
    obtain ⟨hsub1, hcap1⟩ := ih hS₁
    obtain ⟨hS₁S, hcap_diff, _⟩ := randBlockRoundPrefix_support_spec hφ N le_rfl hround
    refine ⟨(randBlockRound_supported hφ hsub1).subset S hround, fun j => ?_⟩
    have hsplit : S ∩ P.part j ⊆ (S₁ ∩ P.part j) ∪ ((S \ S₁) ∩ P.part j) := by
      intro x hx
      rw [Finset.mem_inter] at hx
      by_cases hx1 : x ∈ S₁
      · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hx1, hx.2⟩)
      · exact Finset.mem_union_right _
          (Finset.mem_inter.mpr ⟨Finset.mem_sdiff.mpr ⟨hx.1, hx1⟩, hx.2⟩)
    have hdiff := hcap_diff j
    simp only [j.isLt, ↓reduceIte] at hdiff
    calc (S ∩ P.part j).card
        ≤ ((S₁ ∩ P.part j) ∪ ((S \ S₁) ∩ P.part j)).card := Finset.card_le_card hsplit
      _ ≤ (S₁ ∩ P.part j).card + ((S \ S₁) ∩ P.part j).card := Finset.card_union_le _ _
      _ ≤ i * r j + r j := Nat.add_le_add (hcap1 j) hdiff
      _ = (i + 1) * r j := by ring

theorem randBlockGreedy_cap {N : ℕ} {P : DisjointPartition α (Fin N)}
    {f : Finset α → ℝ} {r : Fin N → ℕ} {φ : ℕ} (hφ : 0 < φ)
    {S : Finset α} (hS : S ∈ (randBlockGreedy P f r φ hφ).support) :
    IsPartitionCapFeasible P (fun j => φ * r j) S :=
  randBlockGreedyPrefix_cap hφ φ hS

/-! ### Per-partition gain bound (`Lemma lem:nonmono`, `main.tex:1053-1076`) -/

/-- Per-partition expected gain bound for `randBlockPart`: for any `O_j ⊆ P.part j` with
`O_j.card ≤ φ * r`,
`E[f(S') - f(S)] ≥ (1 / φ) * E[Δf(S', O_j)]`
(proves **Lemma `lem:nonmono`**, `main.tex:1053-1076`, and `main.tex:676-686`). -/
theorem randBlockPart_gain_bound {ι : Type*} [Fintype ι] {P : DisjointPartition α ι}
    {f : Finset α → ℝ} (hf : IsSubmodular f) {j : ι} {φ r : ℕ} (hφ : 0 < φ)
    {S : Finset α} (hS : S ⊆ P.ground)
    {O_j : Finset α} (hOj : O_j ⊆ P.part j) (hOj_card : O_j.card ≤ φ * r) :
    (1 / (φ : ℝ)) * pmfExpect P (randBlockPart f (P.part j) φ r hφ S)
      (fun S' => setMarginalGain f S' O_j) ≤
      pmfExpect P (randBlockPart f (P.part j) φ r hφ S) (fun S' => f S' - f S) := by
  by_cases hr : 0 < r
  · simp only [randBlockPart, hr, ↓reduceDIte]
    have hm : 0 < φ * r := Nat.mul_pos hφ hr
    have hmax_anti : ∀ {A B : Finset α}, A ⊆ B →
        (∑ a ∈ O_j, max (marginalGain f B a) 0) ≤ ∑ a ∈ O_j, max (marginalGain f A a) 0 := by
      intro A B hAB
      exact Finset.sum_le_sum fun a _ =>
        max_le (marginalGain_le_max_zero_of_subset hf hAB a) (le_max_right _ _)
    -- Induction on `t`: `((t : ℝ) / (φ * r)) * E[∑ a ∈ O_j, max(Δf(S_t, a), 0)] ≤ E[f S_t - f S]`
    have hstep_ind : ∀ t : ℕ,
        ((t : ℝ) / ((φ : ℝ) * (r : ℝ))) *
          pmfExpect P (randTopSteps f (P.part j) (φ * r) hm t S)
            (fun S' => ∑ a ∈ O_j, max (marginalGain f S' a) 0) ≤
          pmfExpect P (randTopSteps f (P.part j) (φ * r) hm t S) (fun S' => f S' - f S) := by
      intro t
      induction t with
      | zero =>
        simp [randTopSteps, pmfExpect_pure P hS]
      | succ t ih =>
        have hsupp_t : SupportedInGround P (randTopSteps f (P.part j) (φ * r) hm t S) := by
          refine ⟨fun T hT x hx => ?_⟩
          by_cases hxS : x ∈ S
          · exact hS hxS
          · exact P.part_subset_ground j
              ((randTopSteps_support_spec hm t hT).2.1 (Finset.mem_sdiff.mpr ⟨hx, hxS⟩))
        have hsupp_step : ∀ T ∈ (randTopSteps f (P.part j) (φ * r) hm t S).support,
            SupportedInGround P (randTopStep f (P.part j) (φ * r) hm T) := by
          intro T hT
          refine ⟨fun T' hT' x hx => ?_⟩
          by_cases hxT : x ∈ T
          · exact hsupp_t.subset T hT hxT
          · exact P.part_subset_ground j
              ((randTopStep_support_spec hm hT').2.1 (Finset.mem_sdiff.mpr ⟨hx, hxT⟩))
        -- Monotonicity of expected positive-part marginal gain:
        -- `E[∑ max(Δf(S_{t+1}, a), 0)] ≤ E[∑ max(Δf(S_t, a), 0)]`
        have hpos_decr :
            pmfExpect P (randTopSteps f (P.part j) (φ * r) hm (t + 1) S)
              (fun S' => ∑ a ∈ O_j, max (marginalGain f S' a) 0) ≤
            pmfExpect P (randTopSteps f (P.part j) (φ * r) hm t S)
              (fun T => ∑ a ∈ O_j, max (marginalGain f T a) 0) := by
          simp only [randTopSteps]
          rw [pmfExpect_bind hsupp_t]
          refine pmfExpect_mono_on_support fun T hT => ?_
          calc pmfExpect P (randTopStep f (P.part j) (φ * r) hm T)
                (fun S' => ∑ a ∈ O_j, max (marginalGain f S' a) 0)
              ≤ pmfExpect P (randTopStep f (P.part j) (φ * r) hm T)
                  (fun _ => ∑ a ∈ O_j, max (marginalGain f T a) 0) :=
                pmfExpect_mono_on_support fun S' hS' =>
                  hmax_anti (randTopStep_support_spec hm hS').1
            _ = ∑ a ∈ O_j, max (marginalGain f T a) 0 := pmfExpect_const (hsupp_step T hT) _
        -- One-step gain bound:
        -- `(1 / (φ * r)) * E[∑ max(Δf(S_t, a), 0)] ≤ E[f S_{t+1} - f S_t]`
        have hone_step :
            (1 / ((φ : ℝ) * (r : ℝ))) *
              pmfExpect P (randTopSteps f (P.part j) (φ * r) hm t S)
                (fun T => ∑ a ∈ O_j, max (marginalGain f T a) 0) ≤
              pmfExpect P (randTopSteps f (P.part j) (φ * r) hm (t + 1) S) (fun S' => f S' - f S) -
                pmfExpect P (randTopSteps f (P.part j) (φ * r) hm t S) (fun T => f T - f S) := by
          have hdiff :
              pmfExpect P (randTopSteps f (P.part j) (φ * r) hm (t + 1) S) (fun S' => f S' - f S) -
                pmfExpect P (randTopSteps f (P.part j) (φ * r) hm t S) (fun T => f T - f S) =
              pmfExpect P (randTopSteps f (P.part j) (φ * r) hm t S)
                (fun T => pmfExpect P (randTopStep f (P.part j) (φ * r) hm T)
                  (fun S' => f S' - f T)) := by
            simp only [randTopSteps]
            rw [pmfExpect_bind hsupp_t, ← pmfExpect_sub, pmfExpect_eq, pmfExpect_eq]
            refine Finset.sum_congr rfl fun T _ => ?_
            by_cases hTsupp : T ∈ (randTopSteps f (P.part j) (φ * r) hm t S).support
            · have hK : SupportedInGround P (randTopStep f (P.part j) (φ * r) hm T) :=
                hsupp_step T hTsupp
              have hsub_eq : pmfExpect P (randTopStep f (P.part j) (φ * r) hm T)
                  (fun S' => f S' - f S) - (f T - f S) =
                  pmfExpect P (randTopStep f (P.part j) (φ * r) hm T)
                    (fun S' => f S' - f T) := by
                rw [pmfExpect_sub, pmfExpect_sub, pmfExpect_const hK, pmfExpect_const hK]
                ring
              rw [hsub_eq]
            · have h0 : randTopSteps f (P.part j) (φ * r) hm t S T = 0 := by
                simpa [Function.mem_support] using hTsupp
              simp [h0]
          rw [hdiff, ← pmfExpect_const_mul]
          refine pmfExpect_mono_on_support fun T hT => ?_
          have hstep_T := randTopStep_expect_gain (f := f) hm (hsupp_t.subset T hT) hOj hOj_card
          have hcast_m : ((φ * r : ℕ) : ℝ) = (φ : ℝ) * (r : ℝ) := by push_cast; ring
          rwa [hcast_m] at hstep_T
        have hcoef : ((t + 1 : ℕ) : ℝ) / ((φ : ℝ) * (r : ℝ)) =
            ((t : ℝ) / ((φ : ℝ) * (r : ℝ))) + (1 / ((φ : ℝ) * (r : ℝ))) := by
          push_cast; ring
        rw [hcoef]
        have hnonneg_coef : 0 ≤ ((t : ℝ) / ((φ : ℝ) * (r : ℝ))) + (1 / ((φ : ℝ) * (r : ℝ))) := by
          positivity
        have h1 : (((t : ℝ) / ((φ : ℝ) * (r : ℝ))) + (1 / ((φ : ℝ) * (r : ℝ)))) *
            pmfExpect P (randTopSteps f (P.part j) (φ * r) hm (t + 1) S)
              (fun S' => ∑ a ∈ O_j, max (marginalGain f S' a) 0) ≤
            (((t : ℝ) / ((φ : ℝ) * (r : ℝ))) + (1 / ((φ : ℝ) * (r : ℝ)))) *
              pmfExpect P (randTopSteps f (P.part j) (φ * r) hm t S)
                (fun T => ∑ a ∈ O_j, max (marginalGain f T a) 0) :=
          mul_le_mul_of_nonneg_left hpos_decr hnonneg_coef
        linarith
    have hfinal := hstep_ind r
    have hrne : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hr)
    have hφne : (φ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hφ)
    have hsimp_coef : (r : ℝ) / ((φ : ℝ) * (r : ℝ)) = 1 / (φ : ℝ) := by
      field_simp
    rw [hsimp_coef] at hfinal
    have hset_le : pmfExpect P (randTopSteps f (P.part j) (φ * r) hm r S)
        (fun S' => setMarginalGain f S' O_j) ≤
      pmfExpect P (randTopSteps f (P.part j) (φ * r) hm r S)
        (fun S' => ∑ a ∈ O_j, max (marginalGain f S' a) 0) :=
      pmfExpect_mono fun S' _ =>
        (submodular_setMarginalGain_le_sum_marginalGain hf S' O_j).trans
          (Finset.sum_le_sum fun a _ => le_max_left _ _)
    calc (1 / (φ : ℝ)) * pmfExpect P (randTopSteps f (P.part j) (φ * r) hm r S)
          (fun S' => setMarginalGain f S' O_j)
        ≤ (1 / (φ : ℝ)) * pmfExpect P (randTopSteps f (P.part j) (φ * r) hm r S)
            (fun S' => ∑ a ∈ O_j, max (marginalGain f S' a) 0) :=
          mul_le_mul_of_nonneg_left hset_le (by positivity)
      _ ≤ pmfExpect P (randTopSteps f (P.part j) (φ * r) hm r S) (fun S' => f S' - f S) := hfinal
  · have hr0 : r = 0 := by omega
    subst hr0
    have hOj0 : O_j = ∅ := by simpa [Nat.mul_zero] using hOj_card
    subst hOj0
    simp [randBlockPart, pmfExpect_pure P hS, setMarginalGain_eq]

/-! ### Per-round gain bound and element inclusion probability -/

/-- Per-round gain bound: for any `O` satisfying `IsPartitionCapFeasible P (fun j => φ * r j) O`,
one outer round `randBlockRound` satisfies
`(1 / φ) * E[Δf(S', O)] ≤ E[f(S') - f(S)]` (`main.tex:688-701, 1080-1094`). -/
theorem randBlockRound_gain_bound {N : ℕ} {P : DisjointPartition α (Fin N)}
    {f : Finset α → ℝ} (hf : IsSubmodular f) {r : Fin N → ℕ} {φ : ℕ} (hφ : 0 < φ)
    {S : Finset α} (hS : S ⊆ P.ground)
    {O : Finset α} (hO : IsPartitionCapFeasible P (fun j => φ * r j) O) :
    (1 / (φ : ℝ)) * pmfExpect P (randBlockRound P f r φ hφ S)
      (fun S' => setMarginalGain f S' O) ≤
      pmfExpect P (randBlockRound P f r φ hφ S) (fun S' => f S' - f S) := by
  -- Induction on prefix `k ≤ N`:
  -- `(1 / φ) * E[∑_{j < k} Δf(S_k, O ∩ U_j)] ≤ E[f(S_k) - f(S)]`
  have hpref : ∀ (k : ℕ) (hk : k ≤ N),
      (1 / (φ : ℝ)) * pmfExpect P (randBlockRoundPrefix P f r φ hφ k hk S)
        (fun S' => ∑ j ∈ Finset.univ.filter (fun j : Fin N => j.val < k),
          setMarginalGain f S' (O ∩ P.part j)) ≤
        pmfExpect P (randBlockRoundPrefix P f r φ hφ k hk S) (fun S' => f S' - f S) := by
    intro k
    induction k with
    | zero =>
      intro hk
      simp [randBlockRoundPrefix, pmfExpect_pure P hS]
    | succ k ih =>
      intro hk
      have hk_le : k ≤ N := Nat.le_of_succ_le hk
      set μk := randBlockRoundPrefix P f r φ hφ k hk_le S
      set j₀ : Fin N := ⟨k, hk⟩
      have hsupp_k : SupportedInGround P μk := by
        refine ⟨fun T hT x hx => ?_⟩
        by_cases hxS : x ∈ S
        · exact hS hxS
        · obtain ⟨j, _, hxj⟩ := (randBlockRoundPrefix_support_spec hφ k hk_le hT).2.2 x
            (Finset.mem_sdiff.mpr ⟨hx, hxS⟩)
          exact P.part_subset_ground j hxj
      have hsupp_j : ∀ T ∈ μk.support,
          SupportedInGround P (randBlockPart f (P.part j₀) φ (r j₀) hφ T) :=
        fun T hT => randBlockPart_supported hφ (hsupp_k.subset T hT)
      -- Filter split for `j.val < k + 1`
      have hfilt_split :
          Finset.univ.filter (fun j : Fin N => j.val < k + 1) =
            insert j₀ (Finset.univ.filter (fun j : Fin N => j.val < k)) := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.ext_iff, j₀]
        omega
      have hj₀_not : j₀ ∉ Finset.univ.filter (fun j : Fin N => j.val < k) := by
        simp [j₀]
      -- Step 1: for `j < k`, adding elements in `U_k` does not touch `O ∩ U_j`, so
      -- `Δf(S_{k+1}, O ∩ U_j) ≤ Δf(S_k, O ∩ U_j)` by non-monotone submodularity!
      have hprev_anti :
          pmfExpect P (randBlockRoundPrefix P f r φ hφ (k + 1) hk S)
            (fun S' => ∑ j ∈ Finset.univ.filter (fun j : Fin N => j.val < k),
              setMarginalGain f S' (O ∩ P.part j)) ≤
          pmfExpect P μk
            (fun T => ∑ j ∈ Finset.univ.filter (fun j : Fin N => j.val < k),
              setMarginalGain f T (O ∩ P.part j)) := by
        simp only [randBlockRoundPrefix]
        rw [pmfExpect_bind hsupp_k]
        refine pmfExpect_mono_on_support fun T hT => ?_
        calc pmfExpect P (randBlockPart f (P.part j₀) φ (r j₀) hφ T)
              (fun S' => ∑ j ∈ Finset.univ.filter (fun j : Fin N => j.val < k),
                setMarginalGain f S' (O ∩ P.part j))
            ≤ pmfExpect P (randBlockPart f (P.part j₀) φ (r j₀) hφ T)
                (fun _ => ∑ j ∈ Finset.univ.filter (fun j : Fin N => j.val < k),
                  setMarginalGain f T (O ∩ P.part j)) := by
              refine pmfExpect_mono_on_support fun S' hS' => Finset.sum_le_sum fun j hj => ?_
              obtain ⟨hTS', hpartS', _⟩ := randBlockPart_support_spec hφ hS'
              have hjne : j₀ ≠ j := by
                intro heq
                have := (Finset.mem_filter.mp hj).2
                rw [← heq] at this
                exact Nat.lt_irrefl k this
              have hdisj : Disjoint (S' \ T) (O ∩ P.part j) :=
                (P.pairwise_disjoint hjne).mono hpartS' Finset.inter_subset_right
              exact submodular_setMarginalGain_disjoint_antitone hf hTS' hdisj
          _ = ∑ j ∈ Finset.univ.filter (fun j : Fin N => j.val < k),
                setMarginalGain f T (O ∩ P.part j) := pmfExpect_const (hsupp_j T hT) _
      -- Step 2: new partition `j₀` gain bound from `randBlockPart_gain_bound`
      have hnew_gain :
          (1 / (φ : ℝ)) * pmfExpect P (randBlockRoundPrefix P f r φ hφ (k + 1) hk S)
            (fun S' => setMarginalGain f S' (O ∩ P.part j₀)) ≤
          pmfExpect P (randBlockRoundPrefix P f r φ hφ (k + 1) hk S) (fun S' => f S' - f S) -
            pmfExpect P μk (fun T => f T - f S) := by
        have hdiff :
            pmfExpect P (randBlockRoundPrefix P f r φ hφ (k + 1) hk S) (fun S' => f S' - f S) -
              pmfExpect P μk (fun T => f T - f S) =
            pmfExpect P μk (fun T =>
              pmfExpect P (randBlockPart f (P.part j₀) φ (r j₀) hφ T) (fun S' => f S' - f T)) := by
          simp only [randBlockRoundPrefix]
          rw [pmfExpect_bind hsupp_k, ← pmfExpect_sub, pmfExpect_eq, pmfExpect_eq]
          refine Finset.sum_congr rfl fun T _ => ?_
          by_cases hTsupp : T ∈ μk.support
          · have hK := hsupp_j T hTsupp
            have hsub_eq : pmfExpect P (randBlockPart f (P.part j₀) φ (r j₀) hφ T)
                (fun S' => f S' - f S) - (f T - f S) =
                pmfExpect P (randBlockPart f (P.part j₀) φ (r j₀) hφ T)
                  (fun S' => f S' - f T) := by
              rw [pmfExpect_sub, pmfExpect_sub, pmfExpect_const hK, pmfExpect_const hK]
              ring
            rw [hsub_eq]
          · have h0 : μk T = 0 := by simpa [Function.mem_support] using hTsupp
            simp [h0]
        rw [hdiff]
        simp only [randBlockRoundPrefix]
        rw [pmfExpect_bind hsupp_k, ← pmfExpect_const_mul]
        refine pmfExpect_mono_on_support fun T hT => ?_
        exact randBlockPart_gain_bound hf hφ (hsupp_k.subset T hT) Finset.inter_subset_right
          (hO.cap j₀)
      -- Combine Steps 1, 2, and `ih`
      have hsplit_exp :
          pmfExpect P (randBlockRoundPrefix P f r φ hφ (k + 1) hk S)
            (fun S' => ∑ j ∈ Finset.univ.filter (fun j : Fin N => j.val < k + 1),
              setMarginalGain f S' (O ∩ P.part j)) =
          pmfExpect P (randBlockRoundPrefix P f r φ hφ (k + 1) hk S)
            (fun S' => setMarginalGain f S' (O ∩ P.part j₀)) +
          pmfExpect P (randBlockRoundPrefix P f r φ hφ (k + 1) hk S)
            (fun S' => ∑ j ∈ Finset.univ.filter (fun j : Fin N => j.val < k),
              setMarginalGain f S' (O ∩ P.part j)) := by
        rw [← pmfExpect_add]
        congr 1
        funext S'
        rw [hfilt_split, Finset.sum_insert hj₀_not]
      rw [hsplit_exp, mul_add]
      have hih := ih hk_le
      have hprev_scaled :
          (1 / (φ : ℝ)) * pmfExpect P (randBlockRoundPrefix P f r φ hφ (k + 1) hk S)
            (fun S' => ∑ j ∈ Finset.univ.filter (fun j : Fin N => j.val < k),
              setMarginalGain f S' (O ∩ P.part j)) ≤
          (1 / (φ : ℝ)) * pmfExpect P μk
            (fun T => ∑ j ∈ Finset.univ.filter (fun j : Fin N => j.val < k),
              setMarginalGain f T (O ∩ P.part j)) :=
        mul_le_mul_of_nonneg_left hprev_anti (by positivity)
      linarith
  have hall := hpref N le_rfl
  have hfilt_univ : Finset.univ.filter (fun j : Fin N => j.val < N) = Finset.univ := by
    ext j; simp
  rw [hfilt_univ] at hall
  have hsubadd : pmfExpect P (randBlockRound P f r φ hφ S) (fun S' => setMarginalGain f S' O) ≤
      pmfExpect P (randBlockRound P f r φ hφ S)
        (fun S' => ∑ j : Fin N, setMarginalGain f S' (O ∩ P.part j)) := by
    refine pmfExpect_mono fun S' _ => ?_
    conv_lhs => rw [← P.biUnion_inter_part hO.subset]
    exact submodular_setMarginalGain_biUnion_le_sum hf S' Finset.univ (fun j => O ∩ P.part j)
      (fun i _ j _ hij => P.pairwise_disjoint_inter O hij)
  calc (1 / (φ : ℝ)) * pmfExpect P (randBlockRound P f r φ hφ S)
        (fun S' => setMarginalGain f S' O)
      ≤ (1 / (φ : ℝ)) * pmfExpect P (randBlockRound P f r φ hφ S)
          (fun S' => ∑ j : Fin N, setMarginalGain f S' (O ∩ P.part j)) :=
        mul_le_mul_of_nonneg_left hsubadd (by positivity)
    _ ≤ pmfExpect P (randBlockRound P f r φ hφ S) (fun S' => f S' - f S) := hall

/-- Non-inclusion probability lower bound after `t` steps of `randTopSteps`. -/
private theorem randTopSteps_prob_not_mem {ι : Type*} [Fintype ι] {P : DisjointPartition α ι}
    {f : Finset α → ℝ} {j : ι} {m : ℕ} (hm : 0 < m) :
    ∀ (t : ℕ) {S : Finset α}, S ⊆ P.ground → ∀ {e : α}, e ∉ S →
      (if e ∈ P.part j then (1 - 1 / (m : ℝ)) ^ t else 1) ≤
        pmfProb P (randTopSteps f (P.part j) m hm t S) (fun S' => e ∉ S') := by
  intro t
  induction t with
  | zero =>
    intro S hS e heS
    have : pmfProb P (PMF.pure S) (fun S' => e ∉ S') = 1 := by
      rw [pmfProb_eq, pmfExpect_pure P hS]
      simp [heS]
    simp [randTopSteps, this]
  | succ t ih =>
    intro S hS e heS
    have hsupp_t : SupportedInGround P (randTopSteps f (P.part j) m hm t S) := by
      refine ⟨fun T hT x hx => ?_⟩
      by_cases hxS : x ∈ S
      · exact hS hxS
      · exact P.part_subset_ground j
          ((randTopSteps_support_spec hm t hT).2.1 (Finset.mem_sdiff.mpr ⟨hx, hxS⟩))
    simp only [randTopSteps]
    rw [pmfProb_bind hsupp_t]
    have hstep_le :
        pmfExpect P (randTopSteps f (P.part j) m hm t S)
          (fun T =>
            (if e ∉ T then (1 : ℝ) else 0) * (if e ∈ P.part j then 1 - 1 / (m : ℝ) else 1)) ≤
        pmfExpect P (randTopSteps f (P.part j) m hm t S)
          (fun T => pmfProb P (randTopStep f (P.part j) m hm T) (fun S' => e ∉ S')) := by
      refine pmfExpect_mono_on_support fun T hT => ?_
      by_cases heT : e ∉ T
      · simp only [heT, not_false_eq_true, ↓reduceIte, one_mul]
        exact randTopStep_prob_not_mem hm (hsupp_t.subset T hT) heT
      · simp only [heT, ↓reduceIte, zero_mul]
        exact pmfProb_nonneg P _ _
    have hfactor :
        pmfExpect P (randTopSteps f (P.part j) m hm t S)
          (fun T =>
            (if e ∉ T then (1 : ℝ) else 0) * (if e ∈ P.part j then 1 - 1 / (m : ℝ) else 1)) =
        (if e ∈ P.part j then 1 - 1 / (m : ℝ) else 1) *
          pmfProb P (randTopSteps f (P.part j) m hm t S) (fun T => e ∉ T) := by
      have hcomm : (fun T : Finset α => (if e ∉ T then (1 : ℝ) else 0) *
          (if e ∈ P.part j then 1 - 1 / (m : ℝ) else 1)) =
          (fun T : Finset α => (if e ∈ P.part j then 1 - 1 / (m : ℝ) else 1) *
            (if e ∉ T then (1 : ℝ) else 0)) := by funext T; ring
      rw [hcomm, pmfExpect_const_mul,
        ← pmfProb_eq P (randTopSteps f (P.part j) m hm t S) (fun T : Finset α => e ∉ T)]
    rw [hfactor] at hstep_le
    have hbase_nonneg : 0 ≤ (if e ∈ P.part j then 1 - 1 / (m : ℝ) else 1) := by
      split_ifs
      · have h1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
        have : 1 / (m : ℝ) ≤ 1 := div_le_one_of_le₀ h1 (by positivity)
        linarith
      · exact zero_le_one
    have hih := ih hS heS
    have hmul := mul_le_mul_of_nonneg_left hih hbase_nonneg
    have hpow : (if e ∈ P.part j then (1 - 1 / (m : ℝ)) ^ (t + 1) else 1) =
        (if e ∈ P.part j then 1 - 1 / (m : ℝ) else 1) *
          (if e ∈ P.part j then (1 - 1 / (m : ℝ)) ^ t else 1) := by
      split_ifs <;> ring
    linarith

/-- Non-inclusion probability lower bound across one partition block `randBlockPart`:
if `e ∉ S`, then `P(e ∉ S') ≥ (if e ∈ P.part j then 1 - 1 / φ else 1)`. -/
theorem randBlockPart_prob_not_mem {ι : Type*} [Fintype ι] {P : DisjointPartition α ι}
    {f : Finset α → ℝ} {j : ι} {φ r : ℕ} (hφ : 0 < φ)
    {S : Finset α} (hS : S ⊆ P.ground) {e : α} (heS : e ∉ S) :
    (if e ∈ P.part j then 1 - 1 / (φ : ℝ) else 1) ≤
      pmfProb P (randBlockPart f (P.part j) φ r hφ S) (fun S' => e ∉ S') := by
  by_cases hr : 0 < r
  · simp only [randBlockPart, hr, ↓reduceDIte]
    have hsteps := randTopSteps_prob_not_mem (f := f) (j := j) (Nat.mul_pos hφ hr) r hS heS
    by_cases hep : e ∈ P.part j
    · simp only [hep, ↓reduceIte] at hsteps ⊢
      have hcast : ((φ * r : ℕ) : ℝ) = (φ : ℝ) * (r : ℝ) := by push_cast; ring
      rw [hcast] at hsteps
      exact (one_sub_inv_mul_pow_ge hφ hr).trans hsteps
    · simpa [hep] using hsteps
  · simp only [randBlockPart, hr, ↓reduceDIte]
    have h1 : pmfProb P (PMF.pure S) (fun S' => e ∉ S') = 1 := by
      rw [pmfProb_eq, pmfExpect_pure P hS]
      simp [heS]
    rw [h1]
    split_ifs
    · have : 0 ≤ 1 / (φ : ℝ) := by positivity
      linarith
    · exact le_rfl

/-- Non-inclusion probability lower bound across one complete outer round `randBlockRound`:
if `e ∉ S`, then `P(e ∉ S') ≥ 1 - 1 / φ`. -/
theorem randBlockRound_prob_not_mem {N : ℕ} {P : DisjointPartition α (Fin N)}
    {f : Finset α → ℝ} {r : Fin N → ℕ} {φ : ℕ} (hφ : 0 < φ)
    {S : Finset α} (hS : S ⊆ P.ground) {e : α} (heS : e ∉ S) :
    1 - 1 / (φ : ℝ) ≤ pmfProb P (randBlockRound P f r φ hφ S) (fun S' => e ∉ S') := by
  -- Induction on prefix `k ≤ N`: `P(e ∉ S_k) ≥ if ∃ j < k, e ∈ P.part j then 1 - 1/φ else 1`
  have hpref : ∀ (k : ℕ) (hk : k ≤ N),
      (if ∃ j : Fin N, j.val < k ∧ e ∈ P.part j then 1 - 1 / (φ : ℝ) else 1) ≤
        pmfProb P (randBlockRoundPrefix P f r φ hφ k hk S) (fun S' => e ∉ S') := by
    intro k
    induction k with
    | zero =>
      intro hk
      have h1 : pmfProb P (PMF.pure S) (fun S' => e ∉ S') = 1 := by
        rw [pmfProb_eq, pmfExpect_pure P hS]
        simp [heS]
      simp [randBlockRoundPrefix, h1]
    | succ k ih =>
      intro hk
      have hk_le : k ≤ N := Nat.le_of_succ_le hk
      set μk := randBlockRoundPrefix P f r φ hφ k hk_le S
      set j₀ : Fin N := ⟨k, hk⟩
      have hsupp_k : SupportedInGround P μk := by
        refine ⟨fun T hT x hx => ?_⟩
        by_cases hxS : x ∈ S
        · exact hS hxS
        · obtain ⟨j, _, hxj⟩ := (randBlockRoundPrefix_support_spec hφ k hk_le hT).2.2 x
            (Finset.mem_sdiff.mpr ⟨hx, hxS⟩)
          exact P.part_subset_ground j hxj
      simp only [randBlockRoundPrefix]
      rw [pmfProb_bind hsupp_k]
      have hstep :
          (if e ∈ P.part j₀ then 1 - 1 / (φ : ℝ) else 1) * pmfProb P μk (fun T => e ∉ T) ≤
            pmfExpect P μk (fun T => pmfProb P (randBlockPart f (P.part j₀) φ (r j₀) hφ T)
              (fun S' => e ∉ S')) := by
        rw [pmfProb_eq, ← pmfExpect_const_mul]
        refine pmfExpect_mono_on_support fun T hT => ?_
        by_cases heT : e ∉ T
        · simp only [heT, not_false_eq_true, ↓reduceIte, mul_one]
          exact randBlockPart_prob_not_mem hφ (hsupp_k.subset T hT) heT
        · simp only [heT, ↓reduceIte, mul_zero]
          exact pmfProb_nonneg P _ _
      have hbase_nn : 0 ≤ (if e ∈ P.part j₀ then 1 - 1 / (φ : ℝ) else 1) := by
        split_ifs
        · have h1 : (1 : ℝ) ≤ φ := by exact_mod_cast hφ
          have : 1 / (φ : ℝ) ≤ 1 := div_le_one_of_le₀ h1 (by positivity)
          linarith
        · exact zero_le_one
      have hih := ih hk_le
      have hmul := mul_le_mul_of_nonneg_left hih hbase_nn
      -- Because blocks are pairwise disjoint, `e ∈ P.part j₀` excludes `∃ j < k, e ∈ P.part j`!
      by_cases hej₀ : e ∈ P.part j₀
      · have hnot_prev : ¬ ∃ j : Fin N, j.val < k ∧ e ∈ P.part j := by
          rintro ⟨j, hjlt, hje⟩
          have hjne : j₀ ≠ j := fun heq => by
            have := congrArg Fin.val heq; simp [j₀] at this; omega
          exact Finset.disjoint_left.mp (P.pairwise_disjoint hjne) hej₀ hje
        have hex_succ : ∃ j : Fin N, j.val < k + 1 ∧ e ∈ P.part j :=
          ⟨j₀, Nat.lt_succ_self k, hej₀⟩
        simp only [hej₀, hnot_prev, hex_succ, ↓reduceIte, mul_one] at hmul hstep ⊢
        linarith
      · have hiff : (∃ j : Fin N, j.val < k + 1 ∧ e ∈ P.part j) ↔
            (∃ j : Fin N, j.val < k ∧ e ∈ P.part j) := by
          constructor
          · rintro ⟨j, hjlt, hje⟩
            by_cases hjk : j.val = k
            · have : j = j₀ := Fin.ext hjk
              exact absurd (this ▸ hje) hej₀
            · exact ⟨j, by omega, hje⟩
          · rintro ⟨j, hjlt, hje⟩
            exact ⟨j, Nat.lt_succ_of_lt hjlt, hje⟩
        simp only [hej₀, ↓reduceIte, one_mul, hiff] at hmul hstep ⊢
        linarith
  have hall := hpref N le_rfl
  dsimp only [randBlockRound]
  by_cases hex : ∃ j : Fin N, j.val < N ∧ e ∈ P.part j
  · simp only [hex, ↓reduceIte] at hall
    exact hall
  · simp only [hex, ↓reduceIte] at hall
    have : 0 ≤ 1 / (φ : ℝ) := by positivity
    linarith

/-- After `i` outer rounds of `randBlockGreedyPrefix`, every `e ∈ P.ground` satisfies
`P(e ∈ S_i) ≤ 1 - (1 - 1 / φ)^i` (`main.tex:702, 1095`). -/
theorem randBlockGreedyPrefix_prob_mem_le {N : ℕ} {P : DisjointPartition α (Fin N)}
    {f : Finset α → ℝ} {r : Fin N → ℕ} {φ : ℕ} (hφ : 0 < φ) (i : ℕ) (e : α) :
    pmfProb P (randBlockGreedyPrefix P f r φ hφ i) (fun S => e ∈ S) ≤
      1 - (1 - 1 / (φ : ℝ)) ^ i := by
  have hnot_mem : ∀ k : ℕ,
      (1 - 1 / (φ : ℝ)) ^ k ≤
        pmfProb P (randBlockGreedyPrefix P f r φ hφ k) (fun S => e ∉ S) := by
    intro k
    induction k with
    | zero =>
      have : pmfProb P (PMF.pure ∅) (fun S => e ∉ S) = 1 := by
        rw [pmfProb_eq, pmfExpect_pure P (Finset.empty_subset _)]; simp
      simp [randBlockGreedyPrefix, this]
    | succ k ih =>
      have hsupp_k := randBlockGreedyPrefix_supported (P := P) (f := f) (r := r) hφ k
      simp only [randBlockGreedyPrefix]
      rw [pmfProb_bind hsupp_k]
      have hstep : (1 - 1 / (φ : ℝ)) *
          pmfProb P (randBlockGreedyPrefix P f r φ hφ k) (fun S => e ∉ S) ≤
          pmfExpect P (randBlockGreedyPrefix P f r φ hφ k)
            (fun S => pmfProb P (randBlockRound P f r φ hφ S) (fun S' => e ∉ S')) := by
        rw [pmfProb_eq, ← pmfExpect_const_mul]
        refine pmfExpect_mono_on_support fun S hS => ?_
        by_cases heS : e ∉ S
        · simp only [heS, not_false_eq_true, ↓reduceIte, mul_one]
          exact randBlockRound_prob_not_mem hφ (hsupp_k.subset S hS) heS
        · simp only [heS, ↓reduceIte, mul_zero]
          exact pmfProb_nonneg P _ _
      have hbase_nn : 0 ≤ 1 - 1 / (φ : ℝ) := by
        have h1 : (1 : ℝ) ≤ φ := by exact_mod_cast hφ
        have : 1 / (φ : ℝ) ≤ 1 := div_le_one_of_le₀ h1 (by positivity)
        linarith
      calc (1 - 1 / (φ : ℝ)) ^ (k + 1)
          = (1 - 1 / (φ : ℝ)) * (1 - 1 / (φ : ℝ)) ^ k := by ring
        _ ≤ (1 - 1 / (φ : ℝ)) *
              pmfProb P (randBlockGreedyPrefix P f r φ hφ k) (fun S => e ∉ S) :=
            mul_le_mul_of_nonneg_left ih hbase_nn
        _ ≤ _ := hstep
  have hcompl := pmfProb_compl (randBlockGreedyPrefix_supported (P := P) (f := f) (r := r) hφ i)
    (fun S => e ∈ S)
  have hge := hnot_mem i
  linarith

/-! ### Master expectation theorem for randomized block-greedy -/

/-- Master expectation bound for `randBlockGreedy`: for any `φ ≥ 2`, any nonnegative submodular
`f` on `P.ground`, and any `O` satisfying `IsPartitionCapFeasible P (fun j => φ * r j) O`,
`(1 / exp 1) * (1 - 2 / (φ + 1)) * f O ≤ pmfExpect P (randBlockGreedy P f r φ hφ) f`
(proves the shared core of **Theorem `thm:nonmonobi`** at `main.tex:706-719` and
**Theorem `thm:chunkgreedynonmono`** at `main.tex:1099-1111`). -/
theorem randBlockGreedy_expect_ge {N : ℕ} {P : DisjointPartition α (Fin N)}
    {f : Finset α → ℝ} (hf : IsSubmodular f) (hf_nonneg : ∀ S ⊆ P.ground, 0 ≤ f S)
    {r : Fin N → ℕ} {φ : ℕ} (hφ2 : 2 ≤ φ)
    {O : Finset α} (hO : IsPartitionCapFeasible P (fun j => φ * r j) O) :
    (1 / Real.exp 1) * (1 - 2 / ((φ : ℝ) + 1)) * f O ≤
      pmfExpect P (randBlockGreedy P f r φ (by omega)) f := by
  have hφ : 0 < φ := by omega
  have hφpos : (0 : ℝ) < φ := Nat.cast_pos.mpr hφ
  let E_f : ℕ → ℝ := fun i => pmfExpect P (randBlockGreedyPrefix P f r φ hφ i) f
  -- One-round recurrence:
  -- `E_f (i + 1) ≥ (φ / (φ + 1)) * E_f i + (1 / (φ + 1)) * (1 - 1/φ)^(i+1) * f O`
  have hrec : ∀ i : ℕ,
      ((φ : ℝ) / ((φ : ℝ) + 1)) * E_f i +
        (1 / ((φ : ℝ) + 1)) * (1 - 1 / (φ : ℝ)) ^ (i + 1) * f O ≤ E_f (i + 1) := by
    intro i
    have hsupp_i := randBlockGreedyPrefix_supported (P := P) (f := f) (r := r) hφ i
    have hsupp_i1 := randBlockGreedyPrefix_supported (P := P) (f := f) (r := r) hφ (i + 1)
    have hsupp_r : ∀ S ∈ (randBlockGreedyPrefix P f r φ hφ i).support,
        SupportedInGround P (randBlockRound P f r φ hφ S) :=
      fun S hS => randBlockRound_supported hφ (hsupp_i.subset S hS)
    -- Step A: `E[f(S_{i+1}) - f(S_i)] ≥ (1 / φ) * E[f(S_{i+1} ∪ O) - f(S_{i+1})]`
    have hgain : (1 / (φ : ℝ)) * pmfExpect P (randBlockGreedyPrefix P f r φ hφ (i + 1))
        (fun S' => setMarginalGain f S' O) ≤ E_f (i + 1) - E_f i := by
      have hdiff : E_f (i + 1) - E_f i =
          pmfExpect P (randBlockGreedyPrefix P f r φ hφ i)
            (fun S => pmfExpect P (randBlockRound P f r φ hφ S) (fun S' => f S' - f S)) := by
        dsimp only [E_f, randBlockGreedyPrefix]
        rw [pmfExpect_bind hsupp_i, ← pmfExpect_sub, pmfExpect_eq, pmfExpect_eq]
        refine Finset.sum_congr rfl fun S _ => ?_
        by_cases hS : S ∈ (randBlockGreedyPrefix P f r φ hφ i).support
        · have hK := hsupp_r S hS
          rw [pmfExpect_sub, pmfExpect_const hK]
        · have h0 : randBlockGreedyPrefix P f r φ hφ i S = 0 := by
            simpa [Function.mem_support] using hS
          simp [h0]
      rw [hdiff]
      dsimp only [randBlockGreedyPrefix]
      rw [pmfExpect_bind hsupp_i, ← pmfExpect_const_mul]
      refine pmfExpect_mono_on_support fun S hS =>
        randBlockRound_gain_bound hf hφ (hsupp_i.subset S hS) hO
    -- Step B: Buchbinder Lemma 2.2 gives `E[f(S_{i+1} ∪ O)] ≥ (1 - 1/φ)^(i+1) * f O`
    have hq0 : 0 ≤ 1 - (1 - 1 / (φ : ℝ)) ^ (i + 1) := by
      have hbase_le : 1 - 1 / (φ : ℝ) ≤ 1 := sub_le_self 1 (by positivity)
      have hbase_nn : 0 ≤ 1 - 1 / (φ : ℝ) := by
        have h1 : (1 : ℝ) ≤ φ := by exact_mod_cast hφ
        have : 1 / (φ : ℝ) ≤ 1 := div_le_one_of_le₀ h1 (by positivity)
        linarith
      have hpow_le : (1 - 1 / (φ : ℝ)) ^ (i + 1) ≤ 1 := pow_le_one₀ hbase_nn hbase_le
      linarith
    have hbuch := buchbinder_lemma_2_2_union hf hf_nonneg hsupp_i1 hO.subset hq0
      (fun x _ => randBlockGreedyPrefix_prob_mem_le hφ (i + 1) x)
    have hsimp_q : 1 - (1 - (1 - 1 / (φ : ℝ)) ^ (i + 1)) = (1 - 1 / (φ : ℝ)) ^ (i + 1) := by ring
    rw [hsimp_q] at hbuch
    -- Combine Step A and Step B
    have hmg_eq : pmfExpect P (randBlockGreedyPrefix P f r φ hφ (i + 1))
        (fun S' => setMarginalGain f S' O) =
        pmfExpect P (randBlockGreedyPrefix P f r φ hφ (i + 1)) (fun S' => f (S' ∪ O)) -
          E_f (i + 1) := by
      simp only [setMarginalGain_eq, E_f]
      exact pmfExpect_sub _ _ _ _
    rw [hmg_eq] at hgain
    -- Multiply by `φ > 0`: `E[f(S_{i+1} ∪ O)] - E_f(i+1) ≤ φ * (E_f(i+1) - E_f i)`
    have hmul_φ : pmfExpect P (randBlockGreedyPrefix P f r φ hφ (i + 1)) (fun S' => f (S' ∪ O)) -
        E_f (i + 1) ≤ (φ : ℝ) * (E_f (i + 1) - E_f i) := by
      have h := mul_le_mul_of_nonneg_left hgain hφpos.le
      rwa [← mul_assoc, mul_one_div_cancel hφpos.ne', one_mul] at h
    have hlin : (φ : ℝ) * E_f i + (1 - 1 / (φ : ℝ)) ^ (i + 1) * f O ≤
        ((φ : ℝ) + 1) * E_f (i + 1) := by linarith
    have hdiv := div_le_div_of_nonneg_right hlin (by positivity : (0 : ℝ) ≤ (φ : ℝ) + 1)
    have hrhs : ((φ : ℝ) + 1) * E_f (i + 1) / ((φ : ℝ) + 1) = E_f (i + 1) := by
      field_simp
    have hlhs : ((φ : ℝ) * E_f i + (1 - 1 / (φ : ℝ)) ^ (i + 1) * f O) / ((φ : ℝ) + 1) =
        ((φ : ℝ) / ((φ : ℝ) + 1)) * E_f i +
          (1 / ((φ : ℝ) + 1)) * (1 - 1 / (φ : ℝ)) ^ (i + 1) * f O := by
      ring
    linarith
  -- Induction on `k`: `E_f k ≥ (k / (φ + 1)) * (1 - 1/φ)^k * f O`
  have hind : ∀ k : ℕ, ((k : ℝ) / ((φ : ℝ) + 1)) * (1 - 1 / (φ : ℝ)) ^ k * f O ≤ E_f k := by
    intro k
    induction k with
    | zero =>
      have h0 : E_f 0 = f ∅ := by
        dsimp only [E_f, randBlockGreedyPrefix]
        exact pmfExpect_pure P (Finset.empty_subset _) f
      rw [h0]
      simpa using hf_nonneg ∅ (Finset.empty_subset _)
    | succ k ih =>
      have hstep := hrec k
      have hratio : 1 - 1 / (φ : ℝ) ≤ (φ : ℝ) / ((φ : ℝ) + 1) := by
        rw [le_div_iff₀ (by positivity : (0 : ℝ) < (φ : ℝ) + 1)]
        have : (1 - 1 / (φ : ℝ)) * ((φ : ℝ) + 1) = (φ : ℝ) - 1 / (φ : ℝ) := by
          field_simp; ring
        have hpos_inv : 0 ≤ 1 / (φ : ℝ) := by positivity
        linarith
      have hbase_nn : 0 ≤ 1 - 1 / (φ : ℝ) := by
        have h1 : (1 : ℝ) ≤ φ := by exact_mod_cast hφ
        have : 1 / (φ : ℝ) ≤ 1 := div_le_one_of_le₀ h1 (by positivity)
        linarith
      have hfO_nn : 0 ≤ f O := hf_nonneg O hO.subset
      have hterm_nn : 0 ≤ ((k : ℝ) / ((φ : ℝ) + 1)) * (1 - 1 / (φ : ℝ)) ^ k * f O := by
        positivity
      have h1 : (1 - 1 / (φ : ℝ)) * (((k : ℝ) / ((φ : ℝ) + 1)) * (1 - 1 / (φ : ℝ)) ^ k * f O) ≤
          ((φ : ℝ) / ((φ : ℝ) + 1)) * E_f k :=
        (mul_le_mul_of_nonneg_right hratio hterm_nn).trans
          (mul_le_mul_of_nonneg_left ih (by positivity))
      have halg : ((k + 1 : ℕ) : ℝ) / ((φ : ℝ) + 1) * (1 - 1 / (φ : ℝ)) ^ (k + 1) * f O =
          (1 - 1 / (φ : ℝ)) * (((k : ℝ) / ((φ : ℝ) + 1)) * (1 - 1 / (φ : ℝ)) ^ k * f O) +
            (1 / ((φ : ℝ) + 1)) * (1 - 1 / (φ : ℝ)) ^ (k + 1) * f O := by
        push_cast; ring
      linarith
  have hfinal := hind φ
  -- Final analytic bound: `(φ / (φ + 1)) * (1 - 1/φ)^φ ≥ (1 / exp 1) * (1 - 2 / (φ + 1))`
  have hexp := one_sub_inv_pow_pred_ge_exp_neg_one hφ2
  have hpow_split : (1 - 1 / (φ : ℝ)) ^ φ = (1 - 1 / (φ : ℝ)) * (1 - 1 / (φ : ℝ)) ^ (φ - 1) := by
    have hφ_eq : (φ - 1) + 1 = φ := by omega
    calc (1 - 1 / (φ : ℝ)) ^ φ
        = (1 - 1 / (φ : ℝ)) ^ ((φ - 1) + 1) := by rw [hφ_eq]
      _ = (1 - 1 / (φ : ℝ)) * (1 - 1 / (φ : ℝ)) ^ (φ - 1) := by rw [pow_succ, mul_comm]
  have halg_coef : ((φ : ℝ) / ((φ : ℝ) + 1)) * (1 - 1 / (φ : ℝ)) = 1 - 2 / ((φ : ℝ) + 1) := by
    have h1 : (φ : ℝ) + 1 ≠ 0 := by positivity
    have h2 : (φ : ℝ) ≠ 0 := hφpos.ne'
    field_simp
    ring
  have hcoef_nn : 0 ≤ 1 - 2 / ((φ : ℝ) + 1) := by
    have hφ2r : (2 : ℝ) ≤ φ := by exact_mod_cast hφ2
    have hle : 2 / ((φ : ℝ) + 1) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
    linarith
  have hfO_nn : 0 ≤ f O := hf_nonneg O hO.subset
  have hbound : (1 / Real.exp 1) * (1 - 2 / ((φ : ℝ) + 1)) ≤
      ((φ : ℝ) / ((φ : ℝ) + 1)) * (1 - 1 / (φ : ℝ)) ^ φ := by
    rw [Real.exp_neg, ← one_div] at hexp
    rw [hpow_split, ← mul_assoc, halg_coef, mul_comm (1 / Real.exp 1)]
    exact mul_le_mul_of_nonneg_left hexp hcoef_nn
  exact (mul_le_mul_of_nonneg_right hbound hfO_nn).trans hfinal

/-! ## Algorithm 1 (`nonmono-bi`) and Theorem `thm:nonmonobi` (`main.tex:399-423, 667-720`) -/

/-- Number of outer rounds `φ = ⌈2 / ε⌉` of Algorithm 1 (`nonmono-bi`, `main.tex:404`). -/
noncomputable def nonmonoBiRounds (ε : ℝ) : ℕ :=
  max 2 (Nat.ceil (2 / ε))

theorem two_le_nonmonoBiRounds (ε : ℝ) : 2 ≤ nonmonoBiRounds ε :=
  le_max_left 2 _

theorem two_div_eps_le_nonmonoBiRounds (ε : ℝ) : 2 / ε ≤ (nonmonoBiRounds ε : ℝ) := by
  dsimp only [nonmonoBiRounds]
  exact (Nat.le_ceil (2 / ε)).trans (by exact_mod_cast le_max_right 2 (Nat.ceil (2 / ε)))

/-- **Algorithm 1 (`nonmono-bi`, `main.tex:399-415`)**: runs `φ = max 2 ⌈2 / ε⌉` outer rounds,
taking `k_j = ⌊p_j v⌋` randomized top-`φ k_j` greedy steps in each partition `j`. -/
noncomputable def nonmonoBi {N : ℕ} (P : DisjointPartition α (Fin N))
    (f : Finset α → ℝ) (p : Fin N → ℝ) (v ε : ℝ) : PMF (Finset α) :=
  randBlockGreedy P f (fun j => Nat.floor (p j * v)) (nonmonoBiRounds ε)
    (by have := two_le_nonmonoBiRounds ε; omega)

/-- Value-query count upper bound of `nonmonoBi`: each step in partition `j` evaluates `f(S ∪ {x})`
for at most `|U_j| + 1` sets (including `f(S)`), totaling
`φ * ∑ j, ⌊p_j v⌋ * (|U_j| + 1)`. -/
noncomputable def nonmonoBiQueryCount {N : ℕ} (P : DisjointPartition α (Fin N))
    (p : Fin N → ℝ) (v ε : ℝ) : ℕ :=
  nonmonoBiRounds ε * ∑ j : Fin N, Nat.floor (p j * v) * ((P.part j).card + 1)

theorem nonmonoBiQueryCount_le {N : ℕ} (P : DisjointPartition α (Fin N))
    {p : Fin N → ℝ} (hp : ∀ j, 0 ≤ p j) (hsum : ∑ j : Fin N, p j = 1)
    {v : ℝ} (hv : 0 ≤ v) (ε : ℝ) :
    (nonmonoBiQueryCount P p v ε : ℝ) ≤
      (nonmonoBiRounds ε : ℝ) * v * ((P.ground.card : ℝ) + 1) := by
  dsimp only [nonmonoBiQueryCount]
  push_cast
  have hsum_le :
      (∑ j : Fin N, (Nat.floor (p j * v) : ℝ) * (((P.part j).card : ℝ) + 1)) ≤
      v * ((P.ground.card : ℝ) + 1) := by
    calc ∑ j : Fin N, (Nat.floor (p j * v) : ℝ) * (((P.part j).card : ℝ) + 1)
        ≤ ∑ j : Fin N, (p j * v) * ((P.ground.card : ℝ) + 1) := by
          refine Finset.sum_le_sum fun j _ => ?_
          have hfl : (Nat.floor (p j * v) : ℝ) ≤ p j * v :=
            Nat.floor_le (mul_nonneg (hp j) hv)
          have hcard : ((P.part j).card : ℝ) ≤ (P.ground.card : ℝ) :=
            Nat.cast_le.mpr (Finset.card_le_card (P.part_subset_ground j))
          have hnn1 : 0 ≤ (Nat.floor (p j * v) : ℝ) := Nat.cast_nonneg _
          have hnn2 : 0 ≤ ((P.part j).card : ℝ) + 1 := by positivity
          have hnn3 : 0 ≤ (P.ground.card : ℝ) + 1 := by positivity
          nlinarith
      _ = (∑ j : Fin N, p j) * (v * ((P.ground.card : ℝ) + 1)) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ => by ring
      _ = v * ((P.ground.card : ℝ) + 1) := by rw [hsum, one_mul]
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left hsum_le (Nat.cast_nonneg _)

/-- **Theorem `thm:nonmonobi`** (`main.tex:418-423, 667-720`):
For any non-monotone nonnegative submodular function `f`, partition `P` with nonnegative
proportions `p` summing to `1`, budget `v ≥ 0`, error parameter `ε ∈ (0, 1]`, and any SMP-feasible
optimal solution `OPT`, Algorithm 1 (`nonmonoBi`) outputs a distribution supported on the
`φ`-extension of `ℳ(v)` (where `φ = max 2 ⌈2 / ε⌉`, equal to `2 / ε` whenever `2 / ε ∈ ℕ`)
achieving expected value at least `(1 / e) * (1 - ε) * f OPT ≥ (1 / e - ε) * f OPT`
in at most `φ * v * (n + 1)` queries. -/
theorem nonmono_bi_guarantee {N : ℕ} {P : DisjointPartition α (Fin N)}
    {f : Finset α → ℝ} (hf : IsSubmodular f) (hf_nonneg : ∀ S ⊆ P.ground, 0 ≤ f S)
    {p : Fin N → ℝ} (hp : ∀ j, 0 ≤ p j) (hsum : ∑ j : Fin N, p j = 1)
    {v ε : ℝ} (hv : 0 ≤ v) (hε0 : 0 < ε)
    {OPT : Finset α} (hOPT : IsSMPFeasible P p v OPT) :
    (1 / Real.exp 1) * (1 - ε) * f OPT ≤ pmfExpect P (nonmonoBi P f p v ε) f ∧
    (1 / Real.exp 1 - ε) * f OPT ≤ pmfExpect P (nonmonoBi P f p v ε) f ∧
    (∀ S ∈ (nonmonoBi P f p v ε).support, IsSMPExtFeasible P p v (nonmonoBiRounds ε) S) ∧
    IsSMPRandBicriteriaApprox P f p v (1 / Real.exp 1 - ε) (nonmonoBiRounds ε : ℝ) OPT
      (nonmonoBi P f p v ε) ∧
    (nonmonoBiQueryCount P p v ε : ℝ) ≤
      (nonmonoBiRounds ε : ℝ) * v * ((P.ground.card : ℝ) + 1) := by
  set φ := nonmonoBiRounds ε
  have hφ2 : 2 ≤ φ := two_le_nonmonoBiRounds ε
  have hφ : 0 < φ := by omega
  have hOPT_cap : IsPartitionCapFeasible P (fun j => φ * Nat.floor (p j * v)) OPT := by
    refine ⟨hOPT.subset, fun j => ?_⟩
    have hfl : (OPT ∩ P.part j).card ≤ Nat.floor (p j * v) :=
      Nat.le_floor (hOPT.cap j)
    exact hfl.trans (Nat.le_mul_of_pos_left _ hφ)
  have hmain := randBlockGreedy_expect_ge hf hf_nonneg hφ2 hOPT_cap
  have h2div : 2 / ((φ : ℝ) + 1) ≤ ε := by
    have hφ_ge : 2 / ε ≤ (φ : ℝ) := two_div_eps_le_nonmonoBiRounds ε
    have h2le : 2 ≤ (φ : ℝ) * ε := (div_le_iff₀ hε0).mp hφ_ge
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < (φ : ℝ) + 1)]
    nlinarith
  have hfOPT_nn : 0 ≤ f OPT := hf_nonneg OPT hOPT.subset
  have hbound1 : (1 / Real.exp 1) * (1 - ε) * f OPT ≤ pmfExpect P (nonmonoBi P f p v ε) f := by
    have hcoef : (1 / Real.exp 1) * (1 - ε) ≤ (1 / Real.exp 1) * (1 - 2 / ((φ : ℝ) + 1)) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    exact (mul_le_mul_of_nonneg_right hcoef hfOPT_nn).trans hmain
  have hbound2 : (1 / Real.exp 1 - ε) * f OPT ≤ pmfExpect P (nonmonoBi P f p v ε) f := by
    have hexp_le : 1 / Real.exp 1 ≤ 1 := by
      rw [div_le_one (Real.exp_pos 1)]
      linarith [Real.add_one_le_exp (1 : ℝ)]
    have hcoef : 1 / Real.exp 1 - ε ≤ (1 / Real.exp 1) * (1 - ε) := by nlinarith
    exact (mul_le_mul_of_nonneg_right hcoef hfOPT_nn).trans hbound1
  have hsupp_ext : ∀ S ∈ (nonmonoBi P f p v ε).support, IsSMPExtFeasible P p v φ S := by
    intro S hS
    have hcap := randBlockGreedyPrefix_cap hφ φ hS
    exact ⟨hcap.subset, hcap.cap⟩
  have hbicrit : IsSMPRandBicriteriaApprox P f p v (1 / Real.exp 1 - ε) (φ : ℝ) OPT
      (nonmonoBi P f p v ε) := by
    refine ⟨hbound2, fun S hS => ?_⟩
    have hrel := (hsupp_ext S hS).to_relaxed (fun j => mul_nonneg (hp j) hv)
    refine ⟨hrel.subset, fun j => ?_⟩
    have := hrel.cap j
    linarith
  exact ⟨hbound1, hbound2, hsupp_ext, hbicrit, nonmonoBiQueryCount_le P hp hsum hv ε⟩

end RandBlockGreedy

end Papers.arxiv_2601_11755


