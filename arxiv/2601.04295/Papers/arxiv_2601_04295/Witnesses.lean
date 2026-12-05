module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paulo Henrique Cunha Gomes, "An explicit
   family of 30 blocks meeting every 6-set of [60] in at least two points", arXiv:2601.04295,
   https://arxiv.org/abs/2601.04295. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_04295.MainTheorem

import Mathlib.Tactic.FinCases

/-!
# Non-Vacuity and Sharpness Witnesses for the 30-Block Family on `[60]`

This module provides non-vacuity and sharpness/minimality witnesses for the `30`-block family
`explicitBlocks` constructed in `Papers.arxiv_2601_04295.Construction` and the general
`60`-point partition and Johnson-space theorems in `Papers.arxiv_2601_04295.MainTheorem`:

1. **Non-vacuity**: `[60]` contains explicit `6`-element subsets (e.g. `{1, 2, 3, 4, 5, 6}`), and
   `GroundPoint` has cardinality `60` and admits a `BlockDesign.IsParallelClass` of `6`-element
   blocks (witnessing the joint hypotheses of `exists_thirty_blocks_of_partition` and
   `exists_thirty_blocks_johnson_covering`).
2. **Subset-size sharpness**: The `5`-element subset `{1, 13, 25, 37, 49} ⊆ [60]` (selecting one
   element from each of the five pairs) meets every block `B ∈ explicitBlocks` in at most `1`
   element, proving that `#S = 6` cannot be lowered to `#S = 5`.
3. **Essentiality of all 30 blocks**: For every single block `B ∈ explicitBlocks`, there exists a
   `6`-subset `S ⊆ [60]` meeting every other block `B' ∈ explicitBlocks.erase B` in at most `1`
   element, proving that no proper subfamily of `explicitBlocks` satisfies the covering theorem.

## Main declarations

- `Papers.arxiv_2601_04295.exists_six_subset_groundSet`: non-vacuity of `6`-subsets of `[60]`.
- `Papers.arxiv_2601_04295.exists_isParallelClass_six_groundPoint`: non-vacuity witness for
  `exists_thirty_blocks_of_partition` and `exists_thirty_blocks_johnson_covering`.
- `Papers.arxiv_2601_04295.sharpness_five_subset_not_covered`: sharpness of `#S = 6`.
- `Papers.arxiv_2601_04295.explicitBlocks_essential`: every block of `explicitBlocks` is
  essential.

## Source correspondence

Complements Sections 2–5 of `main.tex` (`arXiv:2601.04295`) with
intended-domain non-vacuity and sharpness checks.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2601_04295

open Finset

/-- Non-vacuity: `[60]` possesses `6`-element subsets (e.g. `{1, 2, 3, 4, 5, 6}`). -/
theorem exists_six_subset_groundSet : ∃ S : Finset ℕ, S ⊆ groundSet ∧ #S = 6 := by
  refine ⟨{1, 2, 3, 4, 5, 6}, ?_, by decide⟩
  intro x hx
  simp only [mem_insert, mem_singleton] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

/-- Non-vacuity witness for `exists_thirty_blocks_of_partition` and
`exists_thirty_blocks_johnson_covering`: `GroundPoint` has cardinality `60` and admits a
`BlockDesign.IsParallelClass` of `6`-element blocks (namely the `10` explicit base blocks). -/
theorem exists_isParallelClass_six_groundPoint :
    Fintype.card GroundPoint = 60 ∧
    ∃ P : Finset (Finset GroundPoint),
      BlockDesign.IsParallelClass P ∧ ∀ G ∈ P, #G = 6 := by
  let G : Fin (2 * 5) → Finset GroundPoint := fun i ↦ groundPointBlock (baseBlock i)
  have hG_card : ∀ i, #(G i) = 6 := fun i ↦ by
    rw [card_groundPointBlock_of_subset (baseBlock_subset_groundSet i), card_baseBlock i]
  have hG_ne : ∀ i, (G i).Nonempty := fun i ↦
    Finset.card_pos.mp (by rw [hG_card i]; omega)
  have hG_disj : Pairwise (fun i j ↦ Disjoint (G i) (G j)) := by
    intro i j hij
    rw [Finset.disjoint_left]
    intro p hpi hpj
    rw [mem_groundPointBlock] at hpi hpj
    exact (Finset.disjoint_left.mp (pairwise_disjoint_baseBlock hij)) hpi hpj
  have hG_cov : ∀ x : GroundPoint, ∃ i, x ∈ G i := by
    intro x
    have hx : x.1 ∈ (Finset.univ : Finset (Fin 10)).biUnion baseBlock := by
      rw [biUnion_baseBlock_eq_groundSet, groundSet_def]
      exact x.2
    obtain ⟨i, _, hxi⟩ := Finset.mem_biUnion.mp hx
    exact ⟨i, mem_groundPointBlock.mpr hxi⟩
  refine ⟨card_groundPoint, baseBlockFamily G,
    isParallelClass_baseBlockFamily hG_disj hG_ne hG_cov, ?_⟩
  intro B hB
  obtain ⟨i, rfl⟩ := mem_baseBlockFamily.mp hB
  exact hG_card i

/-- Sharpness in the subset size `#S = 6`: the `5`-element subset `{1, 13, 25, 37, 49} ⊆ [60]`
(picking one element from each of the five pairs) meets every block of `explicitBlocks` in at most
`1` element. -/
theorem sharpness_five_subset_not_covered :
    let S : Finset ℕ := {1, 13, 25, 37, 49}
    S ⊆ groundSet ∧ #S = 5 ∧ ∀ B ∈ explicitBlocks, #(S ∩ B) ≤ 1 := by
  intro S
  refine ⟨?_, by decide, fun B hB ↦ ?_⟩
  · intro x hx
    simp only [S, mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl <;> simp
  · rw [explicitBlocks_eq_sectionFourBlocks, sectionFourBlocks_def, sectionFourBaseList_def,
      sectionFourRecombinedList_def] at hB
    simp only [mem_union, mem_insert, mem_singleton] at hB
    rcases hB with (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) |
      (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> decide

private lemma mem_baseBlock_of_mem_baseHalf {i : Fin 10} {u : Fin 2} {x : ℕ}
    (hx : x ∈ baseHalf i u) : x ∈ baseBlock i := by
  rw [← baseHalf_union_eq i]
  fin_cases u
  · exact mem_union_left _ hx
  · exact mem_union_right _ hx

private lemma mem_recombinedExplicitBlock_pair {p : Fin 5} {u v : Fin 2} {x : ℕ}
    (hx : x ∈ recombinedExplicitBlock p u v) :
    x ∈ baseBlock (pairedBaseLeft p) ∨ x ∈ baseBlock (pairedBaseRight p) := by
  rw [recombinedExplicitBlock_def, recombinedBlock_def, mem_union] at hx
  rcases hx with hL | hR
  · exact Or.inl (mem_baseBlock_of_mem_baseHalf hL)
  · exact Or.inr (mem_baseBlock_of_mem_baseHalf hR)

private lemma eq_of_mem_baseBlock_mem_recomb_left {q : Fin 5} {p : Fin 5} {u v : Fin 2} {x : ℕ}
    (hxq : x ∈ baseBlock (pairedBaseLeft q)) (hxr : x ∈ recombinedExplicitBlock p u v) :
    q = p := by
  rcases mem_recombinedExplicitBlock_pair hxr with hL | hR
  · have hidx : pairedBaseLeft q = pairedBaseLeft p := by
      by_contra hne
      exact (disjoint_left.mp (pairwise_disjoint_baseBlock hne)) hxq hL
    exact injective_pairedBaseLeft 5 hidx
  · have hidx : pairedBaseLeft q = pairedBaseRight p := by
      by_contra hne
      exact (disjoint_left.mp (pairwise_disjoint_baseBlock hne)) hxq hR
    have hval := congrArg Fin.val hidx
    simp only [val_pairedBaseLeft, val_pairedBaseRight] at hval
    omega

private lemma mem_base_pair_disjoint_recomb {i : Fin 10} {p : Fin 5} {u v : Fin 2} {x : ℕ}
    (hp : p ≠ pairIndex (m := 5) i) (hxi : x ∈ baseBlock i)
    (hxr : x ∈ recombinedExplicitBlock p u v) : False := by
  rcases mem_recombinedExplicitBlock_pair hxr with hL | hR
  · have hne : i ≠ pairedBaseLeft p := fun heq ↦
      hp (by simpa [pairIndex_pairedBaseLeft] using congrArg (pairIndex (m := 5)) heq.symm)
    exact (disjoint_left.mp (pairwise_disjoint_baseBlock hne)) hxi hL
  · have hne : i ≠ pairedBaseRight p := fun heq ↦
      hp (by simpa [pairIndex_pairedBaseRight] using congrArg (pairIndex (m := 5)) heq.symm)
    exact (disjoint_left.mp (pairwise_disjoint_baseBlock hne)) hxi hR

private def witnessBase (i : Fin 10) : Finset ℕ :=
  {6 * i.1 + 1, 6 * i.1 + 4} ∪
    ((Finset.univ.erase (pairIndex (m := 5) i)).image fun p ↦ 6 * (pairedBaseLeft p).1 + 1)

private lemma mem_witnessBase {i : Fin 10} {x : ℕ} :
    x ∈ witnessBase i ↔
      (x = 6 * i.1 + 1 ∨ x = 6 * i.1 + 4) ∨
      ∃ p ∈ Finset.univ.erase (pairIndex (m := 5) i), 6 * (pairedBaseLeft p).1 + 1 = x := by
  simp [witnessBase, or_assoc]

private lemma witnessBase_subset_and_card (i : Fin 10) :
    witnessBase i ⊆ groundSet ∧ #(witnessBase i) = 6 := by
  have h14 : 6 * i.1 + 1 ≠ 6 * i.1 + 4 := by omega
  have hdisj : Disjoint ({6 * i.1 + 1, 6 * i.1 + 4} : Finset ℕ)
      ((Finset.univ.erase (pairIndex (m := 5) i)).image
        fun p ↦ 6 * (pairedBaseLeft p).1 + 1) := by
    rw [disjoint_left]
    intro x hx2 hx4
    rw [mem_image] at hx4
    obtain ⟨p, hp, rfl⟩ := hx4
    have hne : p ≠ pairIndex (m := 5) i := (mem_erase.mp hp).1
    have hxi : 6 * (pairedBaseLeft p).1 + 1 ∈ baseBlock i := by
      simp only [mem_insert, mem_singleton] at hx2
      rw [mem_baseBlock]
      rcases hx2 with h1 | h4 <;> omega
    have hxp : 6 * (pairedBaseLeft p).1 + 1 ∈ baseBlock (pairedBaseLeft p) := by
      rw [mem_baseBlock]; omega
    have hne' : pairedBaseLeft p ≠ i := fun heq ↦
      hne (by simpa [pairIndex_pairedBaseLeft] using congrArg (pairIndex (m := 5)) heq)
    exact (disjoint_left.mp (pairwise_disjoint_baseBlock hne')) hxp hxi
  have hinj : Function.Injective (fun p : Fin 5 ↦ 6 * (pairedBaseLeft p).1 + 1) := by
    intro p q h
    simp only [val_pairedBaseLeft] at h
    exact Fin.ext (by omega)
  refine ⟨?_, ?_⟩
  · intro x hx
    rw [mem_witnessBase] at hx
    rcases hx with (rfl | rfl) | ⟨p, _, rfl⟩
    · rw [mem_groundSet]; omega
    · rw [mem_groundSet]; omega
    · rw [mem_groundSet]; have := (pairedBaseLeft p).2; omega
  · rw [witnessBase, card_union_of_disjoint hdisj, card_pair h14, card_image_of_injective _ hinj,
      card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]

private lemma card_inter_baseBlock_witnessBase_le_one {i j : Fin 10} (hij : j ≠ i) :
    #(witnessBase i ∩ baseBlock j) ≤ 1 := by
  have hsub : witnessBase i ∩ baseBlock j ⊆
      {6 * (pairedBaseLeft (pairIndex (m := 5) j)).1 + 1} := by
    intro x hx
    rw [mem_inter, mem_witnessBase] at hx
    rcases hx with ⟨hx2 | ⟨p, _, rfl⟩, hxj⟩
    · have hxi : x ∈ baseBlock i := by
        rw [mem_baseBlock]
        rcases hx2 with rfl | rfl <;> omega
      exact False.elim ((disjoint_left.mp (pairwise_disjoint_baseBlock hij)) hxj hxi)
    · have hxp : 6 * (pairedBaseLeft p).1 + 1 ∈ baseBlock (pairedBaseLeft p) := by
        rw [mem_baseBlock]; omega
      have hpeq : pairedBaseLeft p = j := by
        by_contra hne
        exact (disjoint_left.mp (pairwise_disjoint_baseBlock hne)) hxp hxj
      rw [← hpeq, pairIndex_pairedBaseLeft]
      exact mem_singleton_self _
  exact (card_le_card hsub).trans (card_singleton _).le

private lemma witnessBase_not_both_in_recomb (i : Fin 10) (u v : Fin 2) :
    ¬ (6 * i.1 + 1 ∈ recombinedExplicitBlock (pairIndex (m := 5) i) u v ∧
      6 * i.1 + 4 ∈ recombinedExplicitBlock (pairIndex (m := 5) i) u v) := by
  rintro ⟨h1, h4⟩
  have h1i : 6 * i.1 + 1 ∈ baseBlock i := by rw [mem_baseBlock]; omega
  have h4i : 6 * i.1 + 4 ∈ baseBlock i := by rw [mem_baseBlock]; omega
  set p₀ := pairIndex (m := 5) i
  rw [recombinedExplicitBlock_def, recombinedBlock_def, mem_union] at h1 h4
  rcases eq_pairedBaseLeft_or_pairedBaseRight_of_pairIndex_eq (rfl : pairIndex (m := 5) i = p₀)
      with hiL | hiR
  · have hne : i ≠ pairedBaseRight p₀ := by
      rw [hiL]; exact pairedBaseLeft_ne_pairedBaseRight p₀
    have hnotR1 : 6 * i.1 + 1 ∉ baseHalf (pairedBaseRight p₀) v := fun hm ↦
      (disjoint_left.mp (pairwise_disjoint_baseBlock hne)) h1i (mem_baseBlock_of_mem_baseHalf hm)
    have hnotR4 : 6 * i.1 + 4 ∉ baseHalf (pairedBaseRight p₀) v := fun hm ↦
      (disjoint_left.mp (pairwise_disjoint_baseBlock hne)) h4i (mem_baseBlock_of_mem_baseHalf hm)
    have h1L := h1.resolve_right hnotR1
    have h4L := h4.resolve_right hnotR4
    rw [← hiL, mem_baseHalf] at h1L h4L
    fin_cases u <;> simp at h1L h4L
  · have hne : i ≠ pairedBaseLeft p₀ := by
      rw [hiR]; exact (pairedBaseLeft_ne_pairedBaseRight p₀).symm
    have hnotL1 : 6 * i.1 + 1 ∉ baseHalf (pairedBaseLeft p₀) u := fun hm ↦
      (disjoint_left.mp (pairwise_disjoint_baseBlock hne)) h1i (mem_baseBlock_of_mem_baseHalf hm)
    have hnotL4 : 6 * i.1 + 4 ∉ baseHalf (pairedBaseLeft p₀) u := fun hm ↦
      (disjoint_left.mp (pairwise_disjoint_baseBlock hne)) h4i (mem_baseBlock_of_mem_baseHalf hm)
    have h1R := h1.resolve_left hnotL1
    have h4R := h4.resolve_left hnotL4
    rw [← hiR, mem_baseHalf] at h1R h4R
    fin_cases v <;> simp at h1R h4R

private lemma card_inter_recomb_witnessBase_le_one {i : Fin 10} {p : Fin 5} {u v : Fin 2} :
    #(witnessBase i ∩ recombinedExplicitBlock p u v) ≤ 1 := by
  by_cases hp : p = pairIndex (m := 5) i
  · subst hp
    have hdisj_other : ∀ q ∈ Finset.univ.erase (pairIndex (m := 5) i),
        6 * (pairedBaseLeft q).1 + 1 ∉ recombinedExplicitBlock (pairIndex (m := 5) i) u v := by
      intro q hq hmem
      have hxq : 6 * (pairedBaseLeft q).1 + 1 ∈ baseBlock (pairedBaseLeft q) := by
        rw [mem_baseBlock]; omega
      exact (mem_erase.mp hq).1 (eq_of_mem_baseBlock_mem_recomb_left hxq hmem)
    have hnot := witnessBase_not_both_in_recomb i u v
    by_cases h1 : 6 * i.1 + 1 ∈ recombinedExplicitBlock (pairIndex (m := 5) i) u v
    · have h4 : 6 * i.1 + 4 ∉ recombinedExplicitBlock (pairIndex (m := 5) i) u v :=
        fun h4 ↦ hnot ⟨h1, h4⟩
      have hsub : witnessBase i ∩ recombinedExplicitBlock (pairIndex (m := 5) i) u v ⊆
          {6 * i.1 + 1} := by
        intro x hx
        rw [mem_inter, mem_witnessBase] at hx
        rcases hx with ⟨hx2 | ⟨q, hq, rfl⟩, hxR⟩
        · rcases hx2 with rfl | rfl
          · exact mem_singleton_self _
          · exact False.elim (h4 hxR)
        · exact False.elim (hdisj_other q hq hxR)
      exact (card_le_card hsub).trans (card_singleton _).le
    · have hsub : witnessBase i ∩ recombinedExplicitBlock (pairIndex (m := 5) i) u v ⊆
          {6 * i.1 + 4} := by
        intro x hx
        rw [mem_inter, mem_witnessBase] at hx
        rcases hx with ⟨hx2 | ⟨q, hq, rfl⟩, hxR⟩
        · rcases hx2 with rfl | rfl
          · exact False.elim (h1 hxR)
          · exact mem_singleton_self _
        · exact False.elim (hdisj_other q hq hxR)
      exact (card_le_card hsub).trans (card_singleton _).le
  · have hsub : witnessBase i ∩ recombinedExplicitBlock p u v ⊆
        {6 * (pairedBaseLeft p).1 + 1} := by
      intro x hx
      rw [mem_inter, mem_witnessBase] at hx
      rcases hx with ⟨hx2 | ⟨q, _, rfl⟩, hxR⟩
      · have hxi : x ∈ baseBlock i := by
          rw [mem_baseBlock]
          rcases hx2 with rfl | rfl <;> omega
        exact False.elim (mem_base_pair_disjoint_recomb hp hxi hxR)
      · have hxq : 6 * (pairedBaseLeft q).1 + 1 ∈ baseBlock (pairedBaseLeft q) := by
          rw [mem_baseBlock]; omega
        rw [eq_of_mem_baseBlock_mem_recomb_left hxq hxR]
        exact mem_singleton_self _
    exact (card_le_card hsub).trans (card_singleton _).le

private def witnessRecomb (p₀ : Fin 5) (u₀ v₀ : Fin 2) : Finset ℕ :=
  {6 * (pairedBaseLeft p₀).1 + 3 * u₀.1 + 1,
    6 * (pairedBaseRight p₀).1 + 3 * v₀.1 + 1} ∪
    ((Finset.univ.erase p₀).image fun p ↦ 6 * (pairedBaseLeft p).1 + 1)

private lemma mem_witnessRecomb {p₀ : Fin 5} {u₀ v₀ : Fin 2} {x : ℕ} :
    x ∈ witnessRecomb p₀ u₀ v₀ ↔
      (x = 6 * (pairedBaseLeft p₀).1 + 3 * u₀.1 + 1 ∨
        x = 6 * (pairedBaseRight p₀).1 + 3 * v₀.1 + 1) ∨
      ∃ p ∈ Finset.univ.erase p₀, 6 * (pairedBaseLeft p).1 + 1 = x := by
  simp [witnessRecomb, or_assoc]

private lemma witnessRecomb_card_and_subset (p₀ : Fin 5) (u₀ v₀ : Fin 2) :
    witnessRecomb p₀ u₀ v₀ ⊆ groundSet ∧ #(witnessRecomb p₀ u₀ v₀) = 6 := by
  have hu : u₀.1 ≤ 1 := by omega
  have hv : v₀.1 ≤ 1 := by omega
  have hL_ne_R : 6 * (pairedBaseLeft p₀).1 + 3 * u₀.1 + 1 ≠
      6 * (pairedBaseRight p₀).1 + 3 * v₀.1 + 1 := by
    simp only [val_pairedBaseLeft, val_pairedBaseRight]; omega
  have hdisj : Disjoint
      ({6 * (pairedBaseLeft p₀).1 + 3 * u₀.1 + 1,
        6 * (pairedBaseRight p₀).1 + 3 * v₀.1 + 1} : Finset ℕ)
      ((Finset.univ.erase p₀).image fun p ↦ 6 * (pairedBaseLeft p).1 + 1) := by
    rw [disjoint_left]
    intro x hx2 hx4
    rw [mem_image] at hx4
    obtain ⟨p, hp, rfl⟩ := hx4
    have hne' : p.1 ≠ p₀.1 := Fin.val_ne_of_ne (mem_erase.mp hp).1
    simp only [mem_insert, mem_singleton, val_pairedBaseLeft, val_pairedBaseRight] at hx2
    rcases hx2 with h1 | h2 <;> omega
  have hinj : Function.Injective (fun p : Fin 5 ↦ 6 * (pairedBaseLeft p).1 + 1) := by
    intro p q h
    simp only [val_pairedBaseLeft] at h
    exact Fin.ext (by omega)
  refine ⟨?_, ?_⟩
  · intro x hx
    rw [mem_witnessRecomb] at hx
    rcases hx with (rfl | rfl) | ⟨p, _, rfl⟩
    · rw [mem_groundSet]; have := (pairedBaseLeft p₀).2; omega
    · rw [mem_groundSet]; have := (pairedBaseRight p₀).2; omega
    · rw [mem_groundSet]; have := (pairedBaseLeft p).2; omega
  · rw [witnessRecomb, card_union_of_disjoint hdisj, card_pair hL_ne_R,
      card_image_of_injective _ hinj, card_erase_of_mem (mem_univ p₀), card_univ, Fintype.card_fin]

private lemma card_inter_baseBlock_witnessRecomb_le_one {p₀ : Fin 5} {u₀ v₀ : Fin 2}
    (j : Fin 10) : #(witnessRecomb p₀ u₀ v₀ ∩ baseBlock j) ≤ 1 := by
  have hu : u₀.1 ≤ 1 := by omega
  have hv : v₀.1 ≤ 1 := by omega
  have hsub : ∃ c : ℕ, witnessRecomb p₀ u₀ v₀ ∩ baseBlock j ⊆ {c} := by
    by_cases hj : pairIndex (m := 5) j = p₀
    · rcases eq_pairedBaseLeft_or_pairedBaseRight_of_pairIndex_eq hj with rfl | rfl
      · refine ⟨6 * (pairedBaseLeft p₀).1 + 3 * u₀.1 + 1, fun x hx ↦ ?_⟩
        rw [mem_inter, mem_witnessRecomb] at hx
        rcases hx with ⟨hx2 | ⟨p, hp, rfl⟩, hxj⟩
        · rcases hx2 with rfl | rfl
          · exact mem_singleton_self _
          · rw [mem_baseBlock] at hxj
            simp only [val_pairedBaseLeft, val_pairedBaseRight] at hxj
            omega
        · have hne' : p.1 ≠ p₀.1 := Fin.val_ne_of_ne (mem_erase.mp hp).1
          rw [mem_baseBlock] at hxj
          simp only [val_pairedBaseLeft] at hxj
          omega
      · refine ⟨6 * (pairedBaseRight p₀).1 + 3 * v₀.1 + 1, fun x hx ↦ ?_⟩
        rw [mem_inter, mem_witnessRecomb] at hx
        rcases hx with ⟨hx2 | ⟨p, hp, rfl⟩, hxj⟩
        · rcases hx2 with rfl | rfl
          · rw [mem_baseBlock] at hxj
            simp only [val_pairedBaseLeft, val_pairedBaseRight] at hxj
            omega
          · exact mem_singleton_self _
        · have hne' : p.1 ≠ p₀.1 := Fin.val_ne_of_ne (mem_erase.mp hp).1
          rw [mem_baseBlock] at hxj
          simp only [val_pairedBaseLeft, val_pairedBaseRight] at hxj
          omega
    · refine ⟨6 * (pairedBaseLeft (pairIndex (m := 5) j)).1 + 1, fun x hx ↦ ?_⟩
      rw [mem_inter, mem_witnessRecomb] at hx
      rcases hx with ⟨hx2 | ⟨p, _, rfl⟩, hxj⟩
      · rcases hx2 with rfl | rfl
        · have hxL : 6 * (pairedBaseLeft p₀).1 + 3 * u₀.1 + 1 ∈
              baseBlock (pairedBaseLeft p₀) := by rw [mem_baseBlock]; omega
          have hne : pairedBaseLeft p₀ ≠ j := fun heq ↦
            hj (by simpa [pairIndex_pairedBaseLeft] using (congrArg (pairIndex (m := 5)) heq).symm)
          exact False.elim ((disjoint_left.mp (pairwise_disjoint_baseBlock hne)) hxL hxj)
        · have hxR : 6 * (pairedBaseRight p₀).1 + 3 * v₀.1 + 1 ∈
              baseBlock (pairedBaseRight p₀) := by rw [mem_baseBlock]; omega
          have hne : pairedBaseRight p₀ ≠ j := fun heq ↦
            hj (by simpa [pairIndex_pairedBaseRight] using (congrArg (pairIndex (m := 5)) heq).symm)
          exact False.elim ((disjoint_left.mp (pairwise_disjoint_baseBlock hne)) hxR hxj)
      · have hxp : 6 * (pairedBaseLeft p).1 + 1 ∈ baseBlock (pairedBaseLeft p) := by
          rw [mem_baseBlock]; omega
        have hidx : pairedBaseLeft p = j := by
          by_contra hne
          exact (disjoint_left.mp (pairwise_disjoint_baseBlock hne)) hxp hxj
        rw [← hidx, pairIndex_pairedBaseLeft]
        exact mem_singleton_self _
  obtain ⟨c, hc⟩ := hsub
  exact (card_le_card hc).trans (card_singleton c).le

private lemma card_inter_recomb_witnessRecomb_le_one {p₀ p : Fin 5} {u₀ v₀ u v : Fin 2}
    (hne : recombinedExplicitBlock p u v ≠ recombinedExplicitBlock p₀ u₀ v₀) :
    #(witnessRecomb p₀ u₀ v₀ ∩ recombinedExplicitBlock p u v) ≤ 1 := by
  have hu0 : u₀.1 ≤ 1 := by omega
  have hv0 : v₀.1 ≤ 1 := by omega
  by_cases hp : p = p₀
  · rcases hp.symm with rfl
    have hdisj_other : ∀ q ∈ Finset.univ.erase p₀,
        6 * (pairedBaseLeft q).1 + 1 ∉ recombinedExplicitBlock p₀ u v := by
      intro q hq hmem
      have hxq : 6 * (pairedBaseLeft q).1 + 1 ∈ baseBlock (pairedBaseLeft q) := by
        rw [mem_baseBlock]; omega
      exact (mem_erase.mp hq).1 (eq_of_mem_baseBlock_mem_recomb_left hxq hmem)
    have huv : u ≠ u₀ ∨ v ≠ v₀ := by
      by_contra hnot
      push Not at hnot
      exact hne (by rw [hnot.1, hnot.2])
    rcases huv with hu | hv
    · have hmissL : 6 * (pairedBaseLeft p₀).1 + 3 * u₀.1 + 1 ∉
          recombinedExplicitBlock p₀ u v := by
        intro hmem
        rw [recombinedExplicitBlock_def, recombinedBlock_def, mem_union] at hmem
        rcases hmem with hL | hR
        · rw [mem_baseHalf] at hL
          fin_cases u <;> fin_cases u₀ <;> simp at hu hL
        · have h1 : 6 * (pairedBaseLeft p₀).1 + 3 * u₀.1 + 1 ∈
              baseBlock (pairedBaseLeft p₀) := by rw [mem_baseBlock]; omega
          exact (disjoint_left.mp
            (pairwise_disjoint_baseBlock (pairedBaseLeft_ne_pairedBaseRight p₀)))
            h1 (mem_baseBlock_of_mem_baseHalf hR)
      have hsub : witnessRecomb p₀ u₀ v₀ ∩ recombinedExplicitBlock p₀ u v ⊆
          {6 * (pairedBaseRight p₀).1 + 3 * v₀.1 + 1} := by
        intro x hx
        rw [mem_inter, mem_witnessRecomb] at hx
        rcases hx with ⟨hx2 | ⟨q, hq, rfl⟩, hxR⟩
        · rcases hx2 with rfl | rfl
          · exact False.elim (hmissL hxR)
          · exact mem_singleton_self _
        · exact False.elim (hdisj_other q hq hxR)
      exact (card_le_card hsub).trans (card_singleton _).le
    · have hmissR : 6 * (pairedBaseRight p₀).1 + 3 * v₀.1 + 1 ∉
          recombinedExplicitBlock p₀ u v := by
        intro hmem
        rw [recombinedExplicitBlock_def, recombinedBlock_def, mem_union] at hmem
        rcases hmem with hL | hR
        · have h1 : 6 * (pairedBaseRight p₀).1 + 3 * v₀.1 + 1 ∈
              baseBlock (pairedBaseRight p₀) := by rw [mem_baseBlock]; omega
          exact (disjoint_left.mp
            (pairwise_disjoint_baseBlock (pairedBaseLeft_ne_pairedBaseRight p₀).symm))
            h1 (mem_baseBlock_of_mem_baseHalf hL)
        · rw [mem_baseHalf] at hR
          fin_cases v <;> fin_cases v₀ <;> simp at hv hR
      have hsub : witnessRecomb p₀ u₀ v₀ ∩ recombinedExplicitBlock p₀ u v ⊆
          {6 * (pairedBaseLeft p₀).1 + 3 * u₀.1 + 1} := by
        intro x hx
        rw [mem_inter, mem_witnessRecomb] at hx
        rcases hx with ⟨hx2 | ⟨q, hq, rfl⟩, hxR⟩
        · rcases hx2 with rfl | rfl
          · exact mem_singleton_self _
          · exact False.elim (hmissR hxR)
        · exact False.elim (hdisj_other q hq hxR)
      exact (card_le_card hsub).trans (card_singleton _).le
  · have hsub : witnessRecomb p₀ u₀ v₀ ∩ recombinedExplicitBlock p u v ⊆
        {6 * (pairedBaseLeft p).1 + 1} := by
      intro x hx
      rw [mem_inter, mem_witnessRecomb] at hx
      rcases hx with ⟨hx2 | ⟨q, _, rfl⟩, hxR⟩
      · have hx_in_p0 :
            x ∈ baseBlock (pairedBaseLeft p₀) ∨ x ∈ baseBlock (pairedBaseRight p₀) := by
          rcases hx2 with rfl | rfl
          · left; rw [mem_baseBlock]; omega
          · right; rw [mem_baseBlock]; omega
        exfalso
        rcases hx_in_p0 with h0 | h0 <;> rcases mem_recombinedExplicitBlock_pair hxR with h1 | h1
        · exact hp (injective_pairedBaseLeft 5 (by
            by_contra hne'; exact (disjoint_left.mp (pairwise_disjoint_baseBlock hne')) h1 h0))
        · have hidx : pairedBaseRight p = pairedBaseLeft p₀ := by
            by_contra hne'; exact (disjoint_left.mp (pairwise_disjoint_baseBlock hne')) h1 h0
          have hval := congrArg Fin.val hidx
          simp only [val_pairedBaseLeft, val_pairedBaseRight] at hval; omega
        · have hidx : pairedBaseLeft p = pairedBaseRight p₀ := by
            by_contra hne'; exact (disjoint_left.mp (pairwise_disjoint_baseBlock hne')) h1 h0
          have hval := congrArg Fin.val hidx
          simp only [val_pairedBaseLeft, val_pairedBaseRight] at hval; omega
        · exact hp (injective_pairedBaseRight 5 (by
            by_contra hne'; exact (disjoint_left.mp (pairwise_disjoint_baseBlock hne')) h1 h0))
      · have hxq : 6 * (pairedBaseLeft q).1 + 1 ∈ baseBlock (pairedBaseLeft q) := by
          rw [mem_baseBlock]; omega
        rw [eq_of_mem_baseBlock_mem_recomb_left hxq hxR]
        exact mem_singleton_self _
    exact (card_le_card hsub).trans (card_singleton _).le

/-- Essentiality of every single block in `explicitBlocks`: for each `B ∈ explicitBlocks`, there
exists a `6`-subset `S ⊆ [60]` that meets NO other block `B' ∈ explicitBlocks.erase B` in more
than `1` point, so no proper subfamily of `explicitBlocks` has the covering property. -/
theorem explicitBlocks_essential :
    ∀ B ∈ explicitBlocks, ∃ S : Finset ℕ, S ⊆ groundSet ∧ #S = 6 ∧
      ∀ B' ∈ explicitBlocks.erase B, #(S ∩ B') ≤ 1 := by
  intro B hB
  rcases mem_explicitBlocks.mp hB with ⟨i, rfl⟩ | ⟨p₀, u₀, v₀, rfl⟩
  · obtain ⟨hsub, hcard⟩ := witnessBase_subset_and_card i
    refine ⟨witnessBase i, hsub, hcard, fun B' hB' ↦ ?_⟩
    obtain ⟨hne, hmem⟩ := mem_erase.mp hB'
    rcases mem_explicitBlocks.mp hmem with ⟨j, rfl⟩ | ⟨p, u, v, rfl⟩
    · exact card_inter_baseBlock_witnessBase_le_one (fun heq ↦ hne (congrArg baseBlock heq))
    · exact card_inter_recomb_witnessBase_le_one
  · obtain ⟨hsub, hcard⟩ := witnessRecomb_card_and_subset p₀ u₀ v₀
    refine ⟨witnessRecomb p₀ u₀ v₀, hsub, hcard, fun B' hB' ↦ ?_⟩
    obtain ⟨hne, hmem⟩ := mem_erase.mp hB'
    rcases mem_explicitBlocks.mp hmem with ⟨j, rfl⟩ | ⟨p, u, v, rfl⟩
    · exact card_inter_baseBlock_witnessRecomb_le_one j
    · exact card_inter_recomb_witnessRecomb_le_one hne

end Papers.arxiv_2601_04295
