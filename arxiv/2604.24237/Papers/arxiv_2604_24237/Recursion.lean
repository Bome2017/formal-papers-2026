module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Simeon Pawlowski, Vincent Froese,
   "Computational Complexity of the Interval Ordering Problem", arXiv:2604.24237,
   https://arxiv.org/abs/2604.24237. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_24237.ElementaryCells
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Dynamic Programming Recurrence (Lemma 1)

This module formalizes the structural decomposition of optimal interval orderings from Section 3
of Pawlowski and Froese (arXiv:2604.24237):

## Main definitions

* `Papers.arxiv_2604_24237.restrictOrdering`: order-preserving restriction of an ordering of
  `ℐ` to a subset `A ⊆ ℐ`.
* `Papers.arxiv_2604_24237.recursionCandidates`: the finite set of exposed parts `E ∈ ℰ_ℐ`
  with `C \ E ∈ 𝒞_ℐ` appearing in Lemma 1 (`lem:recursion`).

## Main results

* `optCost_union_disjoint` and `optCost_eq_sum_components`: disjoint interval components decompose
  `optCost` additively.
* `ordering_last_exposed_decomp`: every ordering of `ℐ` with `C(ℐ) = C` decomposes around its last
  non-empty exposed part while preserving all exposed parts.
* `optCost_recursion` (Lemma 1, `lem:recursion`): exact dynamic-programming recurrence for
  `opt(ℐ)` when `C(ℐ)` is a single interval.
-/

public section

namespace Papers.arxiv_2604_24237

open scoped BigOperators

/-! ### Restricting and concatenating orderings -/

private noncomputable def posSortedList {ℐ A : Finset RealInterval} (σ : Ordering ℐ) :
    List (Fin ℐ.card) := by
  classical
  exact (Finset.univ.filter (fun i : Fin ℐ.card => (σ i : RealInterval) ∈ A)).sort (· ≤ ·)

private theorem posSortedList_length {ℐ A : Finset RealInterval} (hA : A ⊆ ℐ) (σ : Ordering ℐ) :
    (posSortedList (A := A) σ).length = A.card := by
  classical
  unfold posSortedList
  rw [Finset.length_sort]
  refine Finset.card_bij (fun i _ => (σ i : RealInterval)) ?_ ?_ ?_
  · intro i hi; exact (Finset.mem_filter.mp hi).2
  · intro i _ j _ h; exact σ.injective (Subtype.ext h)
  · intro I hI
    exact ⟨σ.symm ⟨I, hA hI⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hI⟩,
      by simp⟩

private theorem posSortedList_pairwise {ℐ A : Finset RealInterval} (σ : Ordering ℐ) :
    (posSortedList (A := A) σ).Pairwise (· < ·) := by
  classical
  unfold posSortedList
  have hle := Finset.pairwise_sort
    (Finset.univ.filter (fun i : Fin ℐ.card => (σ i : RealInterval) ∈ A)) (· ≤ ·)
  have hnd := Finset.sort_nodup
    (Finset.univ.filter (fun i : Fin ℐ.card => (σ i : RealInterval) ∈ A)) (· ≤ ·)
  exact (hle.and hnd).imp (fun {a b} h => lt_of_le_of_ne h.1 h.2)

private theorem posSortedList_nodup {ℐ A : Finset RealInterval} (σ : Ordering ℐ) :
    (posSortedList (A := A) σ).Nodup := by
  classical
  unfold posSortedList
  exact Finset.sort_nodup _ _

private theorem mem_posSortedList {ℐ A : Finset RealInterval} (σ : Ordering ℐ) (i : Fin ℐ.card) :
    i ∈ posSortedList (A := A) σ ↔ (σ i : RealInterval) ∈ A := by
  classical
  simp [posSortedList, Finset.mem_sort]

/-- Restricting an ordering `σ` of `ℐ` to a subset `A ⊆ ℐ` preserves relative order. -/
noncomputable def restrictOrdering {ℐ A : Finset RealInterval} (hA : A ⊆ ℐ)
    (σ : Ordering ℐ) : Ordering A := by
  set L := posSortedList (A := A) σ
  have hlen : L.length = A.card := posSortedList_length hA σ
  let toA : Fin A.card → A := fun k =>
    have hklt : k.val < L.length := by rw [hlen]; exact k.isLt
    let i := L[k.val]'hklt
    ⟨(σ i : RealInterval), (mem_posSortedList σ i).mp (List.getElem_mem hklt)⟩
  have hinj : Function.Injective toA := by
    intro k₁ k₂ h
    simp only [toA, Subtype.mk.injEq] at h
    have hi := σ.injective (Subtype.ext h)
    have hidx := (List.Nodup.getElem_inj_iff (posSortedList_nodup (A := A) σ)).mp hi
    exact Fin.ext hidx
  have hbij : Function.Bijective toA :=
    (Fintype.bijective_iff_injective_and_card toA).mpr ⟨hinj, by simp⟩
  exact Equiv.ofBijective toA hbij

theorem restrictOrdering_beforeSet {ℐ A : Finset RealInterval} (hA : A ⊆ ℐ)
    (σ : Ordering ℐ) (k : Fin A.card) :
    ∃ i : Fin ℐ.card,
      (σ i : RealInterval) = (restrictOrdering hA σ k : RealInterval) ∧
      beforeSet (restrictOrdering hA σ) k =
        (by classical exact beforeSet σ i ∩ A) := by
  classical
  set L := posSortedList (A := A) σ
  have hlen : L.length = A.card := posSortedList_length hA σ
  have hpw : L.Pairwise (· < ·) := posSortedList_pairwise (A := A) σ
  let ik : Fin ℐ.card := L[k.val]'(by omega)
  have hval_eq : ∀ j : Fin A.card,
      (restrictOrdering hA σ j : RealInterval) = (σ (L[j.val]'(by omega)) : RealInterval) := by
    intro j
    rfl
  refine ⟨ik, (hval_eq k).symm, ?_⟩
  ext J
  rw [mem_beforeSet, Finset.mem_inter, mem_beforeSet]
  constructor
  · rintro ⟨j, hjk, rfl⟩
    have hjlt : j.val < L.length := by omega
    let ij : Fin ℐ.card := L[j.val]'hjlt
    have hlt : ij < ik := (List.pairwise_iff_getElem.mp hpw) j.val k.val hjlt (by omega) hjk
    have hmemA : (σ ij : RealInterval) ∈ A :=
      (mem_posSortedList σ ij).mp (List.getElem_mem hjlt)
    rw [hval_eq j]
    exact ⟨⟨ij, hlt, rfl⟩, hmemA⟩
  · rintro ⟨⟨ij, hij, rfl⟩, hJA⟩
    have hij_mem : ij ∈ L := (mem_posSortedList σ ij).mpr hJA
    obtain ⟨jval, hjlt, hj_eq⟩ := List.getElem_of_mem hij_mem
    have hjk : jval < k.val := by
      by_contra hge
      have hle : k.val ≤ jval := Nat.le_of_not_lt hge
      rcases eq_or_lt_of_le hle with rfl | hkj
      · exact lt_irrefl _ (hj_eq ▸ hij)
      · have hgt := (List.pairwise_iff_getElem.mp hpw) k.val jval (by omega) hjlt hkj
        rw [hj_eq] at hgt
        exact lt_asymm hij hgt
    refine ⟨⟨jval, by omega⟩, hjk, ?_⟩
    rw [hval_eq ⟨jval, by omega⟩]
    dsimp only
    rw [hj_eq]

/-- Concatenating orderings of two disjoint sets `A` and `B` produces an ordering of `A ∪ B`. -/
private noncomputable def concatOrdering [DecidableEq RealInterval]
    {A B : Finset RealInterval} (hdisj : Disjoint A B)
    (σA : Ordering A) (σB : Ordering B) : Ordering (A ∪ B) := by
  have hcard : A.card + B.card = (A ∪ B).card := (Finset.card_union_of_disjoint hdisj).symm
  let toAB : Fin (A ∪ B).card → (A ∪ B : Finset RealInterval) := fun i =>
    if h : i.val < A.card then
      ⟨(σA ⟨i.val, h⟩ : RealInterval), Finset.mem_union_left B (σA ⟨i.val, h⟩).2⟩
    else
      ⟨(σB ⟨i.val - A.card, by omega⟩ : RealInterval),
        Finset.mem_union_right A (σB ⟨i.val - A.card, by omega⟩).2⟩
  have hinj : Function.Injective toAB := by
    intro i j hij
    by_cases hi : i.val < A.card <;> by_cases hj : j.val < A.card
    · simp only [toAB, hi, hj, ↓reduceDIte, Subtype.mk.injEq] at hij
      have hval := congrArg Fin.val (σA.injective (Subtype.ext hij))
      exact Fin.ext hval
    · simp only [toAB, hi, hj, ↓reduceDIte, Subtype.mk.injEq] at hij
      exact absurd (hij ▸ (σA ⟨i.val, hi⟩).2)
        (Finset.disjoint_right.mp hdisj (σB ⟨j.val - A.card, by omega⟩).2)
    · simp only [toAB, hi, hj, ↓reduceDIte, Subtype.mk.injEq] at hij
      exact absurd (hij.symm ▸ (σA ⟨j.val, hj⟩).2)
        (Finset.disjoint_right.mp hdisj (σB ⟨i.val - A.card, by omega⟩).2)
    · simp only [toAB, hi, hj, ↓reduceDIte, Subtype.mk.injEq] at hij
      have hval := congrArg Fin.val (σB.injective (Subtype.ext hij))
      dsimp only at hval
      exact Fin.ext (by omega)
  have hbij : Function.Bijective toAB :=
    (Fintype.bijective_iff_injective_and_card toAB).mpr ⟨hinj, by simp⟩
  exact Equiv.ofBijective toAB hbij

private theorem concatOrdering_seqCost_of_disjoint_coveredArea [DecidableEq RealInterval]
    (f : ℝ → ℝ) {A B : Finset RealInterval}
    (hcov : Disjoint (coveredArea A) (coveredArea B))
    (σA : Ordering A) (σB : Ordering B) :
    have hdisj : Disjoint A B := Finset.disjoint_left.mpr fun I hIA hIB =>
      Set.disjoint_left.mp hcov (mem_coveredArea.mpr ⟨I, hIA, I.startPt_mem⟩)
        (mem_coveredArea.mpr ⟨I, hIB, I.startPt_mem⟩)
    seqCost f (concatOrdering hdisj σA σB) = seqCost f σA + seqCost f σB := by
  intro hdisj
  have hcard : A.card + B.card = (A ∪ B).card := (Finset.card_union_of_disjoint hdisj).symm
  let σ := concatOrdering hdisj σA σB
  have hA_exp : ∀ k : Fin A.card,
      exposedPart σ ⟨k.val, by omega⟩ = exposedPart σA k := by
    intro k
    rw [exposedPart_eq, exposedPart_eq]
    have hval : (σ ⟨k.val, by omega⟩ : RealInterval) = (σA k : RealInterval) := by
      simp [σ, concatOrdering, k.isLt]
    have hbef : beforeSet σ ⟨k.val, by omega⟩ = beforeSet σA k := by
      ext J
      rw [mem_beforeSet, mem_beforeSet]
      constructor
      · rintro ⟨i, hik, rfl⟩
        have hilt : i.val < A.card := lt_trans hik k.isLt
        refine ⟨⟨i.val, hilt⟩, hik, ?_⟩
        simp [σ, concatOrdering, hilt]
      · rintro ⟨i, hik, rfl⟩
        refine ⟨⟨i.val, by omega⟩, hik, ?_⟩
        simp [σ, concatOrdering, i.isLt]
    rw [hval, hbef]
  have hB_exp : ∀ k : Fin B.card,
      exposedPart σ ⟨A.card + k.val, by omega⟩ = exposedPart σB k := by
    intro k
    rw [exposedPart_eq, exposedPart_eq]
    have hge : ¬ (A.card + k.val < A.card) := by omega
    have hval : (σ ⟨A.card + k.val, by omega⟩ : RealInterval) = (σB k : RealInterval) := by
      simp [σ, concatOrdering, hge]
    have hbef : beforeSet σ ⟨A.card + k.val, by omega⟩ = A ∪ beforeSet σB k := by
      ext J
      rw [mem_beforeSet, Finset.mem_union, mem_beforeSet]
      constructor
      · rintro ⟨i, hik, rfl⟩
        have hik_val : i.val < A.card + k.val := hik
        by_cases hi : i.val < A.card
        · left
          simp only [σ, concatOrdering, Equiv.ofBijective_apply, hi, ↓reduceDIte]
          exact (σA ⟨i.val, hi⟩).2
        · right
          simp only [σ, concatOrdering, Equiv.ofBijective_apply, hi, ↓reduceDIte]
          exact ⟨⟨i.val - A.card, by omega⟩, Fin.mk_lt_mk.mpr (by omega), rfl⟩
      · rintro (hJA | ⟨i, hik, rfl⟩)
        · let a := σA.symm ⟨J, hJA⟩
          refine ⟨⟨a.val, by omega⟩, Fin.mk_lt_mk.mpr (by have := a.isLt; omega), ?_⟩
          simp [σ, concatOrdering, a.isLt, a]
        · refine ⟨⟨A.card + i.val, by omega⟩,
            Fin.mk_lt_mk.mpr (by have : i.val < k.val := hik; omega), ?_⟩
          have hi : ¬ (A.card + i.val < A.card) := by omega
          simp [σ, concatOrdering, hi]
    rw [hval, hbef, coveredArea_union]
    ext x
    simp only [Set.mem_sdiff, Set.mem_union, not_or]
    constructor
    · exact fun ⟨hx, _, h2⟩ => ⟨hx, h2⟩
    · intro ⟨hx, h2⟩
      refine ⟨hx, fun hxA => ?_, h2⟩
      exact Set.disjoint_left.mp hcov hxA (mem_coveredArea.mpr ⟨_, (σB k).2, hx⟩)
  rw [seqCost_eq, seqCost_eq, seqCost_eq]
  have hpart : (Finset.univ : Finset (Fin (A ∪ B).card)) =
      Finset.univ.filter (fun i : Fin (A ∪ B).card => i.val < A.card) ∪
      Finset.univ.filter (fun i : Fin (A ∪ B).card => ¬ i.val < A.card) := by
    ext i
    simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, true_iff]
    exact em _
  rw [hpart, Finset.sum_union (Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1)]
  congr 1
  · refine Finset.sum_bij (fun i hi => ⟨i.val, (Finset.mem_filter.mp hi).2⟩) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro _ _ _ _ h; have hv := congrArg Fin.val h; exact Fin.ext hv
    · intro a _
      exact ⟨⟨a.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, a.isLt⟩, rfl⟩
    · intro i hi
      have heq : (⟨i.val, by omega⟩ : Fin (A ∪ B).card) = i := Fin.ext rfl
      rw [← hA_exp ⟨i.val, (Finset.mem_filter.mp hi).2⟩]
  · refine Finset.sum_bij (fun i hi => ⟨i.val - A.card, by
      have := (Finset.mem_filter.mp hi).2; omega⟩) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro a ha b hb h
      have ha' := (Finset.mem_filter.mp ha).2
      have hb' := (Finset.mem_filter.mp hb).2
      have hv := congrArg Fin.val h; dsimp only at hv
      exact Fin.ext (by omega)
    · intro b _
      exact ⟨⟨A.card + b.val, by omega⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩,
        Fin.ext (by dsimp only; omega)⟩
    · intro i hi
      have hi' := (Finset.mem_filter.mp hi).2
      have heq : (⟨A.card + (i.val - A.card), by omega⟩ : Fin (A ∪ B).card) = i :=
        Fin.ext (by dsimp only; omega)
      rw [← hB_exp ⟨i.val - A.card, by omega⟩, heq]

/-- Optimal cost is additive across unions of interval sets with disjoint covered areas. -/
theorem optCost_union_disjoint (f : ℝ → ℝ) [DecidableEq RealInterval]
    {A B : Finset RealInterval} (hcov : Disjoint (coveredArea A) (coveredArea B)) :
    optCost f (A ∪ B) = optCost f A + optCost f B := by
  have hdisj : Disjoint A B := Finset.disjoint_left.mpr fun I hIA hIB =>
    Set.disjoint_left.mp hcov (mem_coveredArea.mpr ⟨I, hIA, I.startPt_mem⟩)
      (mem_coveredArea.mpr ⟨I, hIB, I.startPt_mem⟩)
  apply le_antisymm
  · obtain ⟨σA, hσA⟩ := exists_optimalOrdering f A
    obtain ⟨σB, hσB⟩ := exists_optimalOrdering f B
    calc optCost f (A ∪ B)
        ≤ seqCost f (concatOrdering hdisj σA σB) := optCost_le f _
      _ = seqCost f σA + seqCost f σB :=
          concatOrdering_seqCost_of_disjoint_coveredArea f hcov σA σB
      _ = optCost f A + optCost f B := by rw [hσA, hσB]
  · rw [le_optCost_iff]
    intro σ
    let σA := restrictOrdering Finset.subset_union_left σ
    let σB := restrictOrdering Finset.subset_union_right σ
    have hsplit : seqCost f σ = seqCost f σA + seqCost f σB := by
      have hsumA : seqCost f σA = ∑ i ∈ Finset.univ.filter (fun i : Fin (A ∪ B).card =>
          (σ i : RealInterval) ∈ A), f (intervalSetLength (exposedPart σ i)) := by
        rw [seqCost_eq]
        refine Finset.sum_bij (fun k _ => σ.symm ⟨(σA k : RealInterval),
            Finset.mem_union_left B (σA k).2⟩) ?_ ?_ ?_ ?_
        · intro k _
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩
        · intro k₁ _ k₂ _ heq
          have h1 := congrArg (fun x => (σ x : RealInterval)) heq
          simp only [Equiv.apply_symm_apply] at h1
          exact σA.injective (Subtype.ext h1)
        · intro i hi
          have hmemA := (Finset.mem_filter.mp hi).2
          refine ⟨σA.symm ⟨(σ i : RealInterval), hmemA⟩, Finset.mem_univ _, ?_⟩
          apply σ.injective
          apply Subtype.ext; simp
        · intro k _
          obtain ⟨i, hi_eq, hbef⟩ := restrictOrdering_beforeSet Finset.subset_union_left σ k
          have hi_symm : σ.symm ⟨(σA k : RealInterval), Finset.mem_union_left B (σA k).2⟩ = i := by
            apply σ.injective
            apply Subtype.ext; simpa using hi_eq.symm
          rw [hi_symm]
          congr 2
          rw [exposedPart_eq, exposedPart_eq, hi_eq, hbef]
          ext x
          simp only [Set.mem_sdiff, mem_coveredArea, Finset.mem_inter]
          constructor
          · rintro ⟨hx, hnot⟩
            refine ⟨hx, ?_⟩
            rintro ⟨J, hJbef, hxJ⟩
            by_cases hJA : J ∈ A
            · exact hnot ⟨J, ⟨hJbef, hJA⟩, hxJ⟩
            · have hJB : J ∈ B :=
                (Finset.mem_union.mp (beforeSet_subset σ i hJbef)).resolve_left hJA
              exact Set.disjoint_left.mp hcov (mem_coveredArea.mpr ⟨_, (σA k).2, hx⟩)
                (mem_coveredArea.mpr ⟨J, hJB, hxJ⟩)
          · rintro ⟨hx, hnot⟩
            exact ⟨hx, fun ⟨J, ⟨hJbef, _⟩, hxJ⟩ => hnot ⟨J, hJbef, hxJ⟩⟩
      have hsumB : seqCost f σB = ∑ i ∈ Finset.univ.filter (fun i : Fin (A ∪ B).card =>
          (σ i : RealInterval) ∈ B), f (intervalSetLength (exposedPart σ i)) := by
        rw [seqCost_eq]
        refine Finset.sum_bij (fun k _ => σ.symm ⟨(σB k : RealInterval),
            Finset.mem_union_right A (σB k).2⟩) ?_ ?_ ?_ ?_
        · intro k _
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩
        · intro k₁ _ k₂ _ heq
          have h1 := congrArg (fun x => (σ x : RealInterval)) heq
          simp only [Equiv.apply_symm_apply] at h1
          exact σB.injective (Subtype.ext h1)
        · intro i hi
          have hmemB := (Finset.mem_filter.mp hi).2
          refine ⟨σB.symm ⟨(σ i : RealInterval), hmemB⟩, Finset.mem_univ _, ?_⟩
          apply σ.injective
          apply Subtype.ext; simp
        · intro k _
          obtain ⟨i, hi_eq, hbef⟩ := restrictOrdering_beforeSet Finset.subset_union_right σ k
          have hi_symm : σ.symm ⟨(σB k : RealInterval), Finset.mem_union_right A (σB k).2⟩ = i := by
            apply σ.injective
            apply Subtype.ext; simpa using hi_eq.symm
          rw [hi_symm]
          congr 2
          rw [exposedPart_eq, exposedPart_eq, hi_eq, hbef]
          ext x
          simp only [Set.mem_sdiff, mem_coveredArea, Finset.mem_inter]
          constructor
          · rintro ⟨hx, hnot⟩
            refine ⟨hx, ?_⟩
            rintro ⟨J, hJbef, hxJ⟩
            by_cases hJB : J ∈ B
            · exact hnot ⟨J, ⟨hJbef, hJB⟩, hxJ⟩
            · have hJA : J ∈ A :=
                (Finset.mem_union.mp (beforeSet_subset σ i hJbef)).resolve_right hJB
              exact Set.disjoint_left.mp hcov (mem_coveredArea.mpr ⟨J, hJA, hxJ⟩)
                (mem_coveredArea.mpr ⟨_, (σB k).2, hx⟩)
          · rintro ⟨hx, hnot⟩
            exact ⟨hx, fun ⟨J, ⟨hJbef, _⟩, hxJ⟩ => hnot ⟨J, hJbef, hxJ⟩⟩
      rw [hsumA, hsumB, ← Finset.sum_union]
      · rw [seqCost_eq]
        congr 1
        ext i
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, true_iff]
        exact Finset.mem_union.mp (σ i).2
      · rw [Finset.disjoint_left]
        intro i hiA hiB
        exact Finset.disjoint_left.mp hdisj
          (Finset.mem_filter.mp hiA).2 (Finset.mem_filter.mp hiB).2
    rw [hsplit]
    exact add_le_add (optCost_le f σA) (optCost_le f σB)

/-- Optimal cost and cardinality of `ℐ` decompose additively over the interval components of
`C(ℐ)`. -/
theorem optCost_eq_sum_components (f : ℝ → ℝ) (ℐ : Finset RealInterval)
    {L : List RealInterval} (hL : IsIntervalDecomposition (coveredArea ℐ) L) :
    optCost f ℐ = (L.map (fun C => optCost f (induced ℐ C.toSet))).sum ∧
    ℐ.card = (L.map (fun C => (induced ℐ C.toSet).card)).sum := by
  classical
  induction L generalizing ℐ with
  | nil =>
    have hemp : ℐ = ∅ := by
      ext I
      simp only [Finset.notMem_empty, iff_false]
      intro hI
      have hmem : I.startPt ∈ coveredArea ℐ := mem_coveredArea.mpr ⟨I, hI, I.startPt_mem⟩
      obtain ⟨_, hbot, _⟩ := hL.mem_iff.mp hmem
      exact List.not_mem_nil hbot
    subst hemp
    simp [optCost_empty]
  | cons C t ih =>
    have hpw := List.pairwise_cons.mp hL.pairwise
    set A : Finset RealInterval := induced ℐ C.toSet
    set B : Finset RealInterval := ℐ \ A
    have hAB_union : A ∪ B = ℐ := Finset.union_sdiff_of_subset (induced_subset ℐ C.toSet)
    have hcovA_sub : coveredArea A ⊆ C.toSet := coveredArea_induced_subset ℐ C.toSet
    have hcovB_eq : coveredArea B = ⋃ D ∈ t, D.toSet := by
      ext x
      simp only [mem_coveredArea, Set.mem_iUnion, exists_prop]
      constructor
      · rintro ⟨I, hIB, hxI⟩
        have hI := (Finset.mem_sdiff.mp hIB).1
        have hInotA := (Finset.mem_sdiff.mp hIB).2
        have hIsub : I.toSet ⊆ coveredArea ℐ := fun y hy => mem_coveredArea.mpr ⟨I, hI, hy⟩
        obtain ⟨D, hD, hID⟩ := hL.subset_component hIsub
        rcases List.mem_cons.mp hD with rfl | hDt
        · exact absurd (mem_induced.mpr ⟨hI, hID⟩) hInotA
        · exact ⟨D, hDt, hID hxI⟩
      · rintro ⟨D, hDt, hxD⟩
        have hx : x ∈ coveredArea ℐ := hL.mem_iff.mpr ⟨D, List.mem_cons_of_mem _ hDt, hxD⟩
        obtain ⟨I, hI, hxI⟩ := mem_coveredArea.mp hx
        refine ⟨I, Finset.mem_sdiff.mpr ⟨hI, fun hIA => ?_⟩, hxI⟩
        have hxC : x ∈ C.toSet := (mem_induced.mp hIA).2 hxI
        linarith [hpw.1 D hDt, hxC.2, hxD.1]
    have hcov_disj : Disjoint (coveredArea A) (coveredArea B) := by
      rw [hcovB_eq]
      refine Set.disjoint_left.mpr fun x hxA hxB => ?_
      have hxC := hcovA_sub hxA
      simp only [Set.mem_iUnion, exists_prop] at hxB
      obtain ⟨D, hDt, hxD⟩ := hxB
      linarith [hpw.1 D hDt, hxC.2, hxD.1]
    have hB_decomp : IsIntervalDecomposition (coveredArea B) t :=
      isIntervalDecomposition_iff.mpr ⟨hpw.2, hcovB_eq⟩
    have hind_B : ∀ D ∈ t, induced B D.toSet = induced ℐ D.toSet := by
      intro D hDt
      ext I
      simp only [mem_induced, B, Finset.mem_sdiff, A]
      constructor
      · exact fun ⟨⟨hI, _⟩, hsub⟩ => ⟨hI, hsub⟩
      · intro ⟨hI, hsub⟩
        refine ⟨⟨hI, fun hIC => ?_⟩, hsub⟩
        have hsD : I.startPt ∈ D.toSet := hsub I.startPt_mem
        have hsC : I.startPt ∈ C.toSet := hIC.2 I.startPt_mem
        linarith [hpw.1 D hDt, hsC.2, hsD.1]
    obtain ⟨hih_opt, hih_card⟩ := ih B hB_decomp
    have hmap_opt : t.map (fun D => optCost f (induced B D.toSet)) =
        t.map (fun D => optCost f (induced ℐ D.toSet)) :=
      List.map_congr_left fun D hD => by rw [hind_B D hD]
    have hmap_card : t.map (fun D => (induced B D.toSet).card) =
        t.map (fun D => (induced ℐ D.toSet).card) :=
      List.map_congr_left fun D hD => by rw [hind_B D hD]
    rw [hmap_opt] at hih_opt
    rw [hmap_card] at hih_card
    have hdisjAB : Disjoint A B := Finset.disjoint_sdiff
    constructor
    · calc optCost f ℐ = optCost f (A ∪ B) := by rw [hAB_union]
        _ = optCost f A + optCost f B := optCost_union_disjoint f hcov_disj
        _ = optCost f (induced ℐ C.toSet) +
              (t.map (fun D => optCost f (induced ℐ D.toSet))).sum := by rw [hih_opt]
        _ = ((C :: t).map (fun D => optCost f (induced ℐ D.toSet))).sum := rfl
    · calc ℐ.card = (A ∪ B).card := by rw [hAB_union]
        _ = A.card + B.card := Finset.card_union_of_disjoint hdisjAB
        _ = (induced ℐ C.toSet).card + (t.map (fun D => (induced ℐ D.toSet).card)).sum := by
              rw [hih_card]
        _ = ((C :: t).map (fun D => (induced ℐ D.toSet).card)).sum := rfl

/-! ### Lemma 1 (`lem:recursion`): Exact DP recurrence -/

/-- Candidate exposed parts `E ∈ ℰ_ℐ` with `C \ E ∈ 𝒞_ℐ` appearing in Lemma 1 (`lem:recursion`). -/
noncomputable def recursionCandidates (ℐ : Finset RealInterval) (C : RealInterval) :
    Finset (Set ℝ) := by
  classical
  exact (exposedPartsFinset ℐ).filter (fun E => C.toSet \ E ∈ coveredAreas ℐ)

theorem mem_recursionCandidates {ℐ : Finset RealInterval} {C : RealInterval} {E : Set ℝ} :
    E ∈ recursionCandidates ℐ C ↔ E ∈ exposedParts ℐ ∧ C.toSet \ E ∈ coveredAreas ℐ := by
  classical
  simp [recursionCandidates, mem_exposedPartsFinset]

theorem card_induced_sdiff_add_one_le {ℐ : Finset RealInterval} {C : RealInterval}
    {E : Set ℝ} (hE : E ∈ exposedParts ℐ) :
    (induced ℐ (C.toSet \ E)).card + 1 ≤ ℐ.card := by
  classical
  obtain ⟨hne, I, hI, P, _, _, rfl⟩ := mem_exposedParts_iff.mp hE
  have hInot : I ∉ induced ℐ (C.toSet \ (I.toSet \ coveredArea P)) := by
    intro hmem
    obtain ⟨x, hx⟩ := hne
    have hxsub := (mem_induced.mp hmem).2 hx.1
    exact hxsub.2 hx
  have hne_set : induced ℐ (C.toSet \ (I.toSet \ coveredArea P)) ≠ ℐ := fun heq => by
    rw [heq] at hInot
    exact hInot hI
  have hssub : induced ℐ (C.toSet \ (I.toSet \ coveredArea P)) ⊂ ℐ :=
    Finset.ssubset_iff_subset_ne.mpr ⟨induced_subset ℐ _, hne_set⟩
  have hlt := Finset.card_lt_card hssub
  omega

/-- Auxiliary structural lemma: given any ordering `σ` of `ℐ` (with `C(ℐ) = C`), there is an
exposed part `E = exposedPart σ k ∈ recursionCandidates ℐ C` achieved by a rearranged prefix
ordering `τ` of `ℐ_{C \ E}` preserving all non-empty exposed parts and the exact cost. -/
theorem ordering_last_exposed_decomp (f : ℝ → ℝ) {ℐ : Finset RealInterval} {C : RealInterval}
    (hC : coveredArea ℐ = C.toSet) (σ : Ordering ℐ) :
    ∃ (k : Fin ℐ.card) (τ : Ordering (induced ℐ (C.toSet \ exposedPart σ k))),
      exposedPart σ k ∈ recursionCandidates ℐ C ∧
      (∀ j : Fin (induced ℐ (C.toSet \ exposedPart σ k)).card,
        (exposedPart τ j).Nonempty →
        ∃ i : Fin ℐ.card, exposedPart τ j = exposedPart σ i) ∧
      seqCost f σ = f (intervalSetLength (exposedPart σ k)) +
        ((ℐ.card - (induced ℐ (C.toSet \ exposedPart σ k)).card - 1 : ℕ) : ℝ) * f 0 +
        seqCost f τ := by
  classical
  have hne_ℐ : ℐ.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty.mp hemp, coveredArea_empty] at hC
    exact absurd (hC.symm ▸ C.startPt_mem) (Set.notMem_empty _)
  have hpos_card : 0 < ℐ.card := Finset.card_pos.mpr hne_ℐ
  let nonEmptyPos : Finset (Fin ℐ.card) := Finset.univ.filter (fun i => (exposedPart σ i).Nonempty)
  have hne_pos : nonEmptyPos.Nonempty := by
    refine ⟨⟨0, hpos_card⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    rw [exposedPart_eq, beforeSet_zero σ hpos_card, coveredArea_empty, Set.sdiff_empty]
    exact (σ ⟨0, hpos_card⟩ : RealInterval).toSet_nonempty
  let k : Fin ℐ.card := nonEmptyPos.max' hne_pos
  have hk_ne : (exposedPart σ k).Nonempty :=
    (Finset.mem_filter.mp (Finset.max'_mem nonEmptyPos hne_pos)).2
  have hafter_empty : ∀ i : Fin ℐ.card, k < i → exposedPart σ i = ∅ := by
    intro i hki
    by_contra hne
    have hmem : i ∈ nonEmptyPos :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, Set.nonempty_iff_ne_empty.mpr hne⟩
    have hle := Finset.le_max' nonEmptyPos i hmem
    exact not_lt_of_ge hle hki
  set E : Set ℝ := exposedPart σ k
  set P : Finset RealInterval := beforeSet σ k
  have hcovP_eq : coveredArea P = C.toSet \ E := by
    have hcov_le_k : coveredArea (P ∪ {(σ k : RealInterval)}) = C.toSet := by
      refine Set.Subset.antisymm ?_ ?_
      · rw [← hC]
        refine coveredArea_mono ?_
        rw [Finset.union_subset_iff]
        exact ⟨beforeSet_subset σ k, Finset.singleton_subset_iff.mpr (σ k).2⟩
      · rw [← hC]
        intro x hx
        obtain ⟨I, hI, hxI⟩ := mem_coveredArea.mp hx
        let i := σ.symm ⟨I, hI⟩
        have hσi : (σ i : RealInterval) = I := by simp [i]
        by_cases hik : i ≤ k
        · rcases eq_or_lt_of_le hik with heq | hlt
          · exact mem_coveredArea.mpr ⟨I, Finset.mem_union_right _
              (Finset.mem_singleton.mpr (by rw [← hσi, heq])), hxI⟩
          · exact mem_coveredArea.mpr ⟨I, Finset.mem_union_left _
              ((mem_beforeSet σ k).mpr ⟨i, hlt, hσi⟩), hxI⟩
        · have hexp_emp : ∀ m : Fin ℐ.card, k < m → (σ m : RealInterval).toSet ⊆
              coveredArea (beforeSet σ m) := fun m hm =>
            Set.sdiff_eq_empty.mp (by rw [← exposedPart_eq]; exact hafter_empty m hm)
          have hsub_all : ∀ (d : ℕ) (m : Fin ℐ.card), m.val ≤ k.val + d →
              (σ m : RealInterval).toSet ⊆ coveredArea (P ∪ {(σ k : RealInterval)}) := by
            intro d
            induction d with
            | zero =>
              intro m hm
              rcases lt_or_eq_of_le hm with hlt | heq
              · intro y hy
                exact mem_coveredArea.mpr ⟨_, Finset.mem_union_left _
                  ((mem_beforeSet σ k).mpr ⟨m, hlt, rfl⟩), hy⟩
              · have hmk : m = k := Fin.ext heq
                rw [hmk]
                intro y hy
                exact mem_coveredArea.mpr ⟨_, Finset.mem_union_right _
                  (Finset.mem_singleton_self _), hy⟩
            | succ d ihd =>
              intro m hm
              by_cases hmk : m.val ≤ k.val + d
              · exact ihd m hmk
              · have hgt_m : k < m := Fin.lt_def.mpr (by omega)
                refine Set.Subset.trans (hexp_emp m hgt_m) ?_
                intro y hy
                obtain ⟨J, hJbef, hyJ⟩ := mem_coveredArea.mp hy
                obtain ⟨j, hjm, rfl⟩ := (mem_beforeSet σ m).mp hJbef
                have hj_le : j.val ≤ k.val + d := by
                  have hjm' : j.val < m.val := hjm; omega
                exact ihd j hj_le hyJ
          exact hsub_all (i.val - k.val) i (by omega) (hσi ▸ hxI)
    have hdisj_PE : Disjoint (coveredArea P) E := by
      rw [Set.disjoint_right]
      intro x hxE hxP
      rw [show E = (σ k : RealInterval).toSet \ coveredArea P from exposedPart_eq σ k] at hxE
      exact hxE.2 hxP
    have hunion_PE : coveredArea P ∪ E = C.toSet := by
      rw [← hcov_le_k, coveredArea_union, coveredArea_singleton,
        show E = (σ k : RealInterval).toSet \ coveredArea P from exposedPart_eq σ k]
      exact Set.union_sdiff_self
    ext x
    simp only [Set.mem_sdiff]
    constructor
    · intro hxP
      exact ⟨hunion_PE ▸ Or.inl hxP, fun hxE => Set.disjoint_left.mp hdisj_PE hxP hxE⟩
    · rintro ⟨hxC, hxnotE⟩
      rw [← hunion_PE] at hxC
      exact hxC.resolve_right hxnotE
  have hE_cand : E ∈ recursionCandidates ℐ C :=
    mem_recursionCandidates.mpr ⟨mem_exposedParts.mpr ⟨hk_ne, σ, k, rfl⟩,
      mem_coveredAreas.mpr ⟨P, beforeSet_subset σ k, hcovP_eq⟩⟩
  set Q : Finset RealInterval := induced ℐ (C.toSet \ E)
  have hP_sub_Q : P ⊆ Q := by
    intro I hIP
    refine mem_induced.mpr ⟨beforeSet_subset σ k hIP, ?_⟩
    rw [← hcovP_eq]
    intro x hx
    exact mem_coveredArea.mpr ⟨I, hIP, hx⟩
  have hdisj_P_QP : Disjoint P (Q \ P) := Finset.disjoint_sdiff
  have hunion_Q : P ∪ (Q \ P) = Q := Finset.union_sdiff_of_subset hP_sub_Q
  let σP : Ordering P := restrictOrdering (beforeSet_subset σ k) σ
  let σRest : Ordering (Q \ P) := Fintype.equivOfCardEq (by simp)
  have hcard_Q : P.card + (Q \ P).card = Q.card := by
    rw [← Finset.card_union_of_disjoint hdisj_P_QP, hunion_Q]
  let toQ : Fin Q.card → Q := fun j =>
    if h : j.val < P.card then
      ⟨(σP ⟨j.val, h⟩ : RealInterval), hP_sub_Q (σP ⟨j.val, h⟩).2⟩
    else
      ⟨(σRest ⟨j.val - P.card, by omega⟩ : RealInterval),
        Finset.sdiff_subset (σRest ⟨j.val - P.card, by omega⟩).2⟩
  have htoQ_inj : Function.Injective toQ := by
    intro i j hij
    by_cases hi : i.val < P.card <;> by_cases hj : j.val < P.card
    · simp only [toQ, hi, hj, ↓reduceDIte, Subtype.mk.injEq] at hij
      have hv := congrArg Fin.val (σP.injective (Subtype.ext hij))
      exact Fin.ext hv
    · simp only [toQ, hi, hj, ↓reduceDIte, Subtype.mk.injEq] at hij
      exact absurd (hij ▸ (σP ⟨i.val, hi⟩).2)
        (Finset.mem_sdiff.mp (σRest ⟨j.val - P.card, by omega⟩).2).2
    · simp only [toQ, hi, hj, ↓reduceDIte, Subtype.mk.injEq] at hij
      exact absurd (hij.symm ▸ (σP ⟨j.val, hj⟩).2)
        (Finset.mem_sdiff.mp (σRest ⟨i.val - P.card, by omega⟩).2).2
    · simp only [toQ, hi, hj, ↓reduceDIte, Subtype.mk.injEq] at hij
      have hval := congrArg Fin.val (σRest.injective (Subtype.ext hij))
      dsimp only at hval
      exact Fin.ext (by omega)
  let τ : Ordering Q :=
    Equiv.ofBijective toQ ((Fintype.bijective_iff_injective_and_card toQ).mpr ⟨htoQ_inj, by simp⟩)
  have hτ_lt : ∀ (j : Fin Q.card) (hj : j.val < P.card),
      exposedPart τ j = exposedPart σP ⟨j.val, hj⟩ := by
    intro j hj
    rw [exposedPart_eq, exposedPart_eq]
    have hval : (τ j : RealInterval) = (σP ⟨j.val, hj⟩ : RealInterval) := by
      simp [τ, toQ, hj]
    have hbef : beforeSet τ j = beforeSet σP ⟨j.val, hj⟩ := by
      ext J
      rw [mem_beforeSet, mem_beforeSet]
      constructor
      · rintro ⟨i, hij, rfl⟩
        have hi : i.val < P.card := lt_trans hij hj
        refine ⟨⟨i.val, hi⟩, hij, ?_⟩
        simp [τ, toQ, hi]
      · rintro ⟨i, hij, rfl⟩
        refine ⟨⟨i.val, by omega⟩, hij, ?_⟩
        simp [τ, toQ, i.isLt]
    rw [hval, hbef]
  have hτ_ge : ∀ (j : Fin Q.card) (hj : ¬ j.val < P.card),
      exposedPart τ j = ∅ := by
    intro j hj
    rw [exposedPart_eq, Set.sdiff_eq_empty]
    have hsub : (τ j : RealInterval).toSet ⊆ coveredArea P := by
      rw [hcovP_eq]
      exact (mem_induced.mp (τ j).2).2
    refine Set.Subset.trans hsub (coveredArea_mono ?_)
    intro J hJP
    let a := σP.symm ⟨J, hJP⟩
    refine (mem_beforeSet τ j).mpr ⟨⟨a.val, by omega⟩,
      Fin.mk_lt_mk.mpr (by have := a.isLt; omega), ?_⟩
    simp [τ, toQ, a.isLt, a]
  have hσP_eq : ∀ a : Fin P.card,
      ∃ i : Fin ℐ.card, i < k ∧ (σ i : RealInterval) = (σP a : RealInterval) ∧
        exposedPart σP a = exposedPart σ i := by
    intro a
    obtain ⟨i, hi_eq, hbef⟩ := restrictOrdering_beforeSet (beforeSet_subset σ k) σ a
    have hik : i < k := by
      have hmem : (σ i : RealInterval) ∈ P := hi_eq ▸ (σP a).2
      obtain ⟨i', hi'k, heq⟩ := (mem_beforeSet σ k).mp hmem
      have : i' = i := σ.injective (Subtype.ext heq)
      exact this ▸ hi'k
    have hbef_sub : beforeSet σ i ⊆ P := by
      intro J hJ
      obtain ⟨m, hmi, rfl⟩ := (mem_beforeSet σ i).mp hJ
      exact (mem_beforeSet σ k).mpr ⟨m, lt_trans hmi hik, rfl⟩
    refine ⟨i, hik, hi_eq, ?_⟩
    rw [exposedPart_eq, exposedPart_eq, hi_eq, hbef, Finset.inter_eq_left.mpr hbef_sub]
  refine ⟨k, τ, hE_cand, ?_, ?_⟩
  · intro j hne
    by_cases hj : j.val < P.card
    · rw [hτ_lt j hj]
      obtain ⟨i, _, _, hexp⟩ := hσP_eq ⟨j.val, hj⟩
      exact ⟨i, hexp⟩
    · rw [hτ_ge j hj] at hne
      exact absurd hne Set.not_nonempty_empty
  · have hP_card_eq : P.card = k.val := card_beforeSet σ k
    have hseq_σP : seqCost f σP = ∑ i ∈ Finset.univ.filter (fun i : Fin ℐ.card => i < k),
        f (intervalSetLength (exposedPart σ i)) := by
      rw [seqCost_eq]
      refine Finset.sum_bij
        (fun a _ => σ.symm ⟨(σP a : RealInterval), beforeSet_subset σ k (σP a).2⟩) ?_ ?_ ?_ ?_
      · intro a _
        obtain ⟨i, hik, hi_eq, _⟩ := hσP_eq a
        have hsymm : σ.symm ⟨(σP a : RealInterval), beforeSet_subset σ k (σP a).2⟩ = i := by
          apply σ.injective; apply Subtype.ext; simpa using hi_eq.symm
        rw [hsymm]
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hik⟩
      · intro a₁ _ a₂ _ heq
        have h1 := congrArg (fun x => (σ x : RealInterval)) heq
        simp only [Equiv.apply_symm_apply] at h1
        exact σP.injective (Subtype.ext h1)
      · intro i hi
        have hmemP : (σ i : RealInterval) ∈ P :=
          (mem_beforeSet σ k).mpr ⟨i, (Finset.mem_filter.mp hi).2, rfl⟩
        refine ⟨σP.symm ⟨(σ i : RealInterval), hmemP⟩, Finset.mem_univ _, ?_⟩
        apply σ.injective; apply Subtype.ext; simp
      · intro a _
        obtain ⟨i, _, hi_eq, hexp⟩ := hσP_eq a
        have hsymm : σ.symm ⟨(σP a : RealInterval), beforeSet_subset σ k (σP a).2⟩ = i := by
          apply σ.injective; apply Subtype.ext; simpa using hi_eq.symm
        rw [hsymm, hexp]
    have hseq_τ : seqCost f τ = seqCost f σP + ((Q \ P).card : ℝ) * f 0 := by
      rw [seqCost_eq, seqCost_eq]
      have hpart : (Finset.univ : Finset (Fin Q.card)) =
          Finset.univ.filter (fun j : Fin Q.card => j.val < P.card) ∪
          Finset.univ.filter (fun j : Fin Q.card => ¬ j.val < P.card) := by
        ext j
        simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, true_iff]
        exact em _
      rw [hpart, Finset.sum_union (Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1)]
      congr 1
      · refine Finset.sum_bij (fun j hj => ⟨j.val, (Finset.mem_filter.mp hj).2⟩) ?_ ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro _ _ _ _ h; have hv := congrArg Fin.val h; exact Fin.ext hv
        · intro a _
          exact ⟨⟨a.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, a.isLt⟩, rfl⟩
        · intro j hj
          rw [hτ_lt j (Finset.mem_filter.mp hj).2]
      · have hsum_const : ∑ j ∈ Finset.univ.filter (fun j : Fin Q.card => ¬ j.val < P.card),
            f (intervalSetLength (exposedPart τ j)) =
            ∑ _j ∈ Finset.univ.filter (fun j : Fin Q.card => ¬ j.val < P.card), f 0 := by
          refine Finset.sum_congr rfl fun j hj => ?_
          rw [hτ_ge j (Finset.mem_filter.mp hj).2, intervalSetLength_empty]
        rw [hsum_const, Finset.sum_const, nsmul_eq_mul]
        congr 1
        have hcard_ge : (Finset.univ.filter (fun j : Fin Q.card => ¬ j.val < P.card)).card =
            (Q \ P).card := by
          have hbij : (Finset.univ.filter (fun j : Fin Q.card => ¬ j.val < P.card)).card =
              (Finset.univ : Finset (Fin (Q \ P).card)).card := by
            refine Finset.card_bij (fun j hj => ⟨j.val - P.card, by
              have := (Finset.mem_filter.mp hj).2; omega⟩) ?_ ?_ ?_
            · intro _ _; exact Finset.mem_univ _
            · intro a ha b hb h
              have ha' := (Finset.mem_filter.mp ha).2
              have hb' := (Finset.mem_filter.mp hb).2
              have hv := congrArg Fin.val h; dsimp only at hv
              exact Fin.ext (by omega)
            · intro a _
              exact ⟨⟨P.card + a.val, by omega⟩,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩,
                Fin.ext (by dsimp only; omega)⟩
          simpa using hbij
        rw [hcard_ge]
    have hseq_σ : seqCost f σ =
        f (intervalSetLength E) + ((ℐ.card - k.val - 1 : ℕ) : ℝ) * f 0 + seqCost f σP := by
      rw [seqCost_eq]
      have hpart1 : (Finset.univ : Finset (Fin ℐ.card)) =
          Finset.univ.filter (fun i : Fin ℐ.card => i < k) ∪
          ({k} ∪ Finset.univ.filter (fun i : Fin ℐ.card => k < i)) := by
        ext i
        simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, Finset.mem_singleton,
          true_and, true_iff]
        rcases lt_trichotomy i k with h | h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr h)
      have hd1 : Disjoint (Finset.univ.filter (fun i : Fin ℐ.card => i < k))
          ({k} ∪ Finset.univ.filter (fun i : Fin ℐ.card => k < i)) := by
        rw [Finset.disjoint_left]
        intro i hi1 hi2
        have hlt := (Finset.mem_filter.mp hi1).2
        rcases Finset.mem_union.mp hi2 with heq | hgt
        · exact lt_irrefl _ ((Finset.mem_singleton.mp heq) ▸ hlt)
        · exact lt_asymm hlt (Finset.mem_filter.mp hgt).2
      have hd2 : Disjoint ({k} : Finset (Fin ℐ.card))
          (Finset.univ.filter (fun i : Fin ℐ.card => k < i)) := by
        rw [Finset.disjoint_singleton_left]; simp
      rw [hpart1, Finset.sum_union hd1, Finset.sum_union hd2, Finset.sum_singleton, ← hseq_σP]
      have hsum_gt : ∑ i ∈ Finset.univ.filter (fun i : Fin ℐ.card => k < i),
          f (intervalSetLength (exposedPart σ i)) =
          ((ℐ.card - k.val - 1 : ℕ) : ℝ) * f 0 := by
        have hcongr : ∑ i ∈ Finset.univ.filter (fun i : Fin ℐ.card => k < i),
            f (intervalSetLength (exposedPart σ i)) =
            ∑ _i ∈ Finset.univ.filter (fun i : Fin ℐ.card => k < i), f 0 := by
          refine Finset.sum_congr rfl fun i hi => ?_
          rw [hafter_empty i (Finset.mem_filter.mp hi).2, intervalSetLength_empty]
        rw [hcongr, Finset.sum_const, nsmul_eq_mul]
        congr 1
        have hcard_gt : (Finset.univ.filter (fun i : Fin ℐ.card => k < i)).card =
            ℐ.card - k.val - 1 := by
          have hbij : (Finset.univ.filter (fun i : Fin ℐ.card => k < i)).card =
              (Finset.univ : Finset (Fin (ℐ.card - k.val - 1))).card := by
            refine Finset.card_bij (fun i hi => ⟨i.val - (k.val + 1), by
              have hlt : k.val < i.val := (Finset.mem_filter.mp hi).2; omega⟩) ?_ ?_ ?_
            · intro _ _; exact Finset.mem_univ _
            · intro a ha b hb h
              have ha' : k.val < a.val := (Finset.mem_filter.mp ha).2
              have hb' : k.val < b.val := (Finset.mem_filter.mp hb).2
              have hv := congrArg Fin.val h; dsimp only at hv
              exact Fin.ext (by omega)
            · intro a _
              have hklt : k.val < ℐ.card := k.isLt
              have ha_lt : a.val < ℐ.card - k.val - 1 := a.isLt
              exact ⟨⟨k.val + 1 + a.val, by omega⟩,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                  show k.val < k.val + 1 + a.val from by omega⟩,
                Fin.ext (by dsimp only; omega)⟩
          simpa using hbij
        rw [hcard_gt]
      rw [hsum_gt]
      ring
    have hQ_le : Q.card + 1 ≤ ℐ.card :=
      card_induced_sdiff_add_one_le (mem_recursionCandidates.mp hE_cand).1
    have hnat_id : (ℐ.card - Q.card - 1) + (Q \ P).card = ℐ.card - k.val - 1 := by omega
    have hreal_id : ((ℐ.card - Q.card - 1 : ℕ) : ℝ) + ((Q \ P).card : ℝ) =
        ((ℐ.card - k.val - 1 : ℕ) : ℝ) := by
      exact_mod_cast hnat_id
    change seqCost f σ = f (intervalSetLength E) +
      ((ℐ.card - Q.card - 1 : ℕ) : ℝ) * f 0 + seqCost f τ
    rw [hseq_σ, hseq_τ, ← hreal_id]
    ring

theorem recursionCandidates_nonempty (ℐ : Finset RealInterval) (C : RealInterval)
    (hC : coveredArea ℐ = C.toSet) :
    (recursionCandidates ℐ C).Nonempty := by
  obtain ⟨σ⟩ := nonempty_ordering ℐ
  obtain ⟨k, _, hcand, _, _⟩ := ordering_last_exposed_decomp (fun _ => 0) hC σ
  exact ⟨exposedPart σ k, hcand⟩

/-- **Lemma 1 (`lem:recursion`)**: If `C = C(ℐ)` is a single interval, then
`opt(ℐ) = min { f(|E|) + (|ℐ| - |ℐ_{C \ E}| - 1) · f(0) + opt(ℐ_{C \ E}) | E ∈ ℰ_ℐ, C \ E ∈ 𝒞_ℐ }`.
-/
theorem optCost_recursion (f : ℝ → ℝ) (ℐ : Finset RealInterval) (C : RealInterval)
    (hC : coveredArea ℐ = C.toSet) :
    optCost f ℐ =
      (recursionCandidates ℐ C).inf' (recursionCandidates_nonempty ℐ C hC)
        (fun E => f (intervalSetLength E) +
          ((ℐ.card - (induced ℐ (C.toSet \ E)).card - 1 : ℕ) : ℝ) * f 0 +
          optCost f (induced ℐ (C.toSet \ E))) := by
  classical
  apply le_antisymm
  · rw [Finset.le_inf'_iff]
    intro E hE
    obtain ⟨hE_exp, hCE_cov⟩ := mem_recursionCandidates.mp hE
    obtain ⟨hne, I, hI, P, _, _, hE_eq⟩ := mem_exposedParts_iff.mp hE_exp
    set Q : Finset RealInterval := induced ℐ (C.toSet \ E)
    have hcovQ : coveredArea Q = C.toSet \ E :=
      coveredArea_induced_eq_of_mem_coveredAreas hCE_cov
    have hInotQ : I ∉ Q := by
      intro hIQ
      obtain ⟨x, hxE⟩ := hne
      have hxI : x ∈ I.toSet := (hE_eq ▸ hxE).1
      exact ((mem_induced.mp hIQ).2 hxI).2 hxE
    have hE_sub_I : E ⊆ I.toSet := by
      rw [← hE_eq]
      exact Set.sdiff_subset
    have hI_sub_C : I.toSet ⊆ C.toSet := by
      rw [← hC]
      intro x hx; exact mem_coveredArea.mpr ⟨I, hI, hx⟩
    set R : Finset RealInterval := (ℐ \ Q).erase I
    have hQ_sub : Q ⊆ ℐ := induced_subset ℐ _
    have hcard_eq : Q.card + 1 + R.card = ℐ.card := by
      have hI_in_sdiff : I ∈ ℐ \ Q := Finset.mem_sdiff.mpr ⟨hI, hInotQ⟩
      have h1 : R.card + 1 = (ℐ \ Q).card := Finset.card_erase_add_one hI_in_sdiff
      have h2 := Finset.card_sdiff_add_card_eq_card hQ_sub
      omega
    obtain ⟨σQ, hσQ⟩ := exists_optimalOrdering f Q
    let σR : Ordering R := Fintype.equivOfCardEq (by simp)
    let toℐ : Fin ℐ.card → ℐ := fun i =>
      if h1 : i.val < Q.card then
        ⟨(σQ ⟨i.val, h1⟩ : RealInterval), hQ_sub (σQ ⟨i.val, h1⟩).2⟩
      else if h2 : i.val = Q.card then
        ⟨I, hI⟩
      else
        ⟨(σR ⟨i.val - (Q.card + 1), by omega⟩ : RealInterval),
          (Finset.sdiff_subset (Finset.erase_subset I (ℐ \ Q)
            (σR ⟨i.val - (Q.card + 1), by omega⟩).2))⟩
    have hinj : Function.Injective toℐ := by
      intro i j hij
      by_cases hi1 : i.val < Q.card <;> by_cases hj1 : j.val < Q.card
      · simp only [toℐ, hi1, hj1, ↓reduceDIte, Subtype.mk.injEq] at hij
        have hv := congrArg Fin.val (σQ.injective (Subtype.ext hij))
        exact Fin.ext hv
      · by_cases hj2 : j.val = Q.card
        · simp only [toℐ, hi1, hj2, lt_irrefl, ↓reduceDIte, Subtype.mk.injEq] at hij
          exact absurd (hij ▸ (σQ ⟨i.val, hi1⟩).2) hInotQ
        · simp only [toℐ, hi1, hj1, hj2, ↓reduceDIte, Subtype.mk.injEq] at hij
          have hmem := (σR ⟨j.val - (Q.card + 1), by omega⟩).2
          rw [← hij] at hmem
          exact absurd (σQ ⟨i.val, hi1⟩).2 (Finset.mem_sdiff.mp (Finset.mem_erase.mp hmem).2).2
      · by_cases hi2 : i.val = Q.card
        · simp only [toℐ, hi2, hj1, lt_irrefl, ↓reduceDIte, Subtype.mk.injEq] at hij
          exact absurd (hij.symm ▸ (σQ ⟨j.val, hj1⟩).2) hInotQ
        · simp only [toℐ, hi1, hi2, hj1, ↓reduceDIte, Subtype.mk.injEq] at hij
          have hmem := (σR ⟨i.val - (Q.card + 1), by omega⟩).2
          rw [hij] at hmem
          exact absurd (σQ ⟨j.val, hj1⟩).2 (Finset.mem_sdiff.mp (Finset.mem_erase.mp hmem).2).2
      · by_cases hi2 : i.val = Q.card <;> by_cases hj2 : j.val = Q.card
        · exact Fin.ext (hi2.trans hj2.symm)
        · simp only [toℐ, hi2, hj1, hj2, lt_irrefl, ↓reduceDIte, Subtype.mk.injEq] at hij
          have hmem := (σR ⟨j.val - (Q.card + 1), by omega⟩).2
          rw [← hij] at hmem
          exact absurd rfl (Finset.mem_erase.mp hmem).1
        · simp only [toℐ, hi1, hi2, hj2, lt_irrefl, ↓reduceDIte, Subtype.mk.injEq] at hij
          have hmem := (σR ⟨i.val - (Q.card + 1), by omega⟩).2
          rw [hij] at hmem
          exact absurd rfl (Finset.mem_erase.mp hmem).1
        · simp only [toℐ, hi1, hi2, hj1, hj2, ↓reduceDIte, Subtype.mk.injEq] at hij
          have hval := congrArg Fin.val (σR.injective (Subtype.ext hij))
          dsimp only at hval
          exact Fin.ext (by omega)
    let σ : Ordering ℐ :=
      Equiv.ofBijective toℐ ((Fintype.bijective_iff_injective_and_card toℐ).mpr ⟨hinj, by simp⟩)
    let k : Fin ℐ.card := ⟨Q.card, by omega⟩
    have hlt_exp : ∀ (i : Fin ℐ.card) (hi : i.val < Q.card),
        exposedPart σ i = exposedPart σQ ⟨i.val, hi⟩ := by
      intro i hi
      rw [exposedPart_eq, exposedPart_eq]
      have hval : (σ i : RealInterval) = (σQ ⟨i.val, hi⟩ : RealInterval) := by
        simp [σ, toℐ, hi]
      have hbef : beforeSet σ i = beforeSet σQ ⟨i.val, hi⟩ := by
        ext J
        rw [mem_beforeSet, mem_beforeSet]
        constructor
        · rintro ⟨j, hji, rfl⟩
          have hj : j.val < Q.card := lt_trans hji hi
          exact ⟨⟨j.val, hj⟩, hji, by simp [σ, toℐ, hj]⟩
        · rintro ⟨j, hji, rfl⟩
          exact ⟨⟨j.val, by omega⟩, hji, by simp [σ, toℐ, j.isLt]⟩
      rw [hval, hbef]
    have hk_bef : beforeSet σ k = Q := by
      ext J
      rw [mem_beforeSet]
      constructor
      · rintro ⟨j, hjk, rfl⟩
        have hj : j.val < Q.card := hjk
        simp only [σ, Equiv.ofBijective_apply, toℐ, hj, ↓reduceDIte]
        exact (σQ ⟨j.val, hj⟩).2
      · intro hJQ
        let a := σQ.symm ⟨J, hJQ⟩
        exact ⟨⟨a.val, by omega⟩, a.isLt, by simp [σ, toℐ, a.isLt, a]⟩
    have hk_exp : exposedPart σ k = E := by
      rw [exposedPart_eq, hk_bef, hcovQ]
      have hval : (σ k : RealInterval) = I := by simp [σ, toℐ, k]
      rw [hval]
      ext x
      simp only [Set.mem_sdiff]
      constructor
      · rintro ⟨hxI, hnot⟩
        by_contra hxnotE
        exact hnot ⟨hI_sub_C hxI, hxnotE⟩
      · intro hxE
        exact ⟨hE_sub_I hxE, fun ⟨_, hnot⟩ => hnot hxE⟩
    have hgt_exp : ∀ (i : Fin ℐ.card), k < i → exposedPart σ i = ∅ := by
      intro i hki
      rw [exposedPart_eq, Set.sdiff_eq_empty]
      have hsubC : (σ i : RealInterval).toSet ⊆ C.toSet := by
        rw [← hC]; intro x hx; exact mem_coveredArea.mpr ⟨_, (σ i).2, hx⟩
      refine Set.Subset.trans hsubC ?_
      intro x hxC
      by_cases hxE : x ∈ E
      · refine mem_coveredArea.mpr ⟨I, ?_, hE_sub_I hxE⟩
        exact (mem_beforeSet σ i).mpr ⟨k, hki, by simp [σ, toℐ, k]⟩
      · have hxQ : x ∈ coveredArea Q := hcovQ ▸ ⟨hxC, hxE⟩
        obtain ⟨J, hJQ, hxJ⟩ := mem_coveredArea.mp hxQ
        refine mem_coveredArea.mpr ⟨J, ?_, hxJ⟩
        let a := σQ.symm ⟨J, hJQ⟩
        have hki_val : Q.card < i.val := hki
        have ha_lt : a.val < Q.card := a.isLt
        exact (mem_beforeSet σ i).mpr ⟨⟨a.val, by omega⟩,
          Fin.mk_lt_mk.mpr (by omega),
          by simp [σ, toℐ, a.isLt, a]⟩
    have hcost : seqCost f σ = f (intervalSetLength E) +
        ((ℐ.card - Q.card - 1 : ℕ) : ℝ) * f 0 + seqCost f σQ := by
      rw [seqCost_eq, seqCost_eq]
      have hpart1 : (Finset.univ : Finset (Fin ℐ.card)) =
          Finset.univ.filter (fun i : Fin ℐ.card => i < k) ∪
          ({k} ∪ Finset.univ.filter (fun i : Fin ℐ.card => k < i)) := by
        ext i
        simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, Finset.mem_singleton,
          true_and, true_iff]
        rcases lt_trichotomy i k with h | h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr h)
      have hd1 : Disjoint (Finset.univ.filter (fun i : Fin ℐ.card => i < k))
          ({k} ∪ Finset.univ.filter (fun i : Fin ℐ.card => k < i)) := by
        rw [Finset.disjoint_left]
        intro i hi1 hi2
        have hlt := (Finset.mem_filter.mp hi1).2
        rcases Finset.mem_union.mp hi2 with heq | hgt
        · exact lt_irrefl _ ((Finset.mem_singleton.mp heq) ▸ hlt)
        · exact lt_asymm hlt (Finset.mem_filter.mp hgt).2
      have hd2 : Disjoint ({k} : Finset (Fin ℐ.card))
          (Finset.univ.filter (fun i : Fin ℐ.card => k < i)) := by
        rw [Finset.disjoint_singleton_left]; simp
      rw [hpart1, Finset.sum_union hd1, Finset.sum_union hd2, Finset.sum_singleton, hk_exp]
      have hsum_lt : ∑ i ∈ Finset.univ.filter (fun i : Fin ℐ.card => i < k),
          f (intervalSetLength (exposedPart σ i)) =
          ∑ a : Fin Q.card, f (intervalSetLength (exposedPart σQ a)) := by
        refine Finset.sum_bij (fun i hi => ⟨i.val, (Finset.mem_filter.mp hi).2⟩) ?_ ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro _ _ _ _ h; have hv := congrArg Fin.val h; exact Fin.ext hv
        · intro a _
          exact ⟨⟨a.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, a.isLt⟩, rfl⟩
        · intro i hi
          rw [hlt_exp i (Finset.mem_filter.mp hi).2]
      have hsum_gt : ∑ i ∈ Finset.univ.filter (fun i : Fin ℐ.card => k < i),
          f (intervalSetLength (exposedPart σ i)) =
          ((ℐ.card - Q.card - 1 : ℕ) : ℝ) * f 0 := by
        have hcongr : ∑ i ∈ Finset.univ.filter (fun i : Fin ℐ.card => k < i),
            f (intervalSetLength (exposedPart σ i)) =
            ∑ _i ∈ Finset.univ.filter (fun i : Fin ℐ.card => k < i), f 0 := by
          refine Finset.sum_congr rfl fun i hi => ?_
          rw [hgt_exp i (Finset.mem_filter.mp hi).2, intervalSetLength_empty]
        rw [hcongr, Finset.sum_const, nsmul_eq_mul]
        congr 1
        have hcard_gt : (Finset.univ.filter (fun i : Fin ℐ.card => k < i)).card =
            ℐ.card - Q.card - 1 := by
          have hbij : (Finset.univ.filter (fun i : Fin ℐ.card => k < i)).card =
              (Finset.univ : Finset (Fin (ℐ.card - Q.card - 1))).card := by
            refine Finset.card_bij (fun i hi => ⟨i.val - (Q.card + 1), by
              have hlt : Q.card < i.val := (Finset.mem_filter.mp hi).2; omega⟩) ?_ ?_ ?_
            · intro _ _; exact Finset.mem_univ _
            · intro a ha b hb h
              have ha' : Q.card < a.val := (Finset.mem_filter.mp ha).2
              have hb' : Q.card < b.val := (Finset.mem_filter.mp hb).2
              have hv := congrArg Fin.val h; dsimp only at hv
              exact Fin.ext (by omega)
            · intro a _
              exact ⟨⟨Q.card + 1 + a.val, by omega⟩,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                  Fin.mk_lt_mk.mpr (by omega)⟩,
                Fin.ext (by dsimp only; omega)⟩
          simpa using hbij
        rw [hcard_gt]
      rw [hsum_lt, hsum_gt]
      ring
    calc optCost f ℐ ≤ seqCost f σ := optCost_le f σ
      _ = f (intervalSetLength E) + ((ℐ.card - Q.card - 1 : ℕ) : ℝ) * f 0 + optCost f Q := by
          rw [hcost, hσQ]
  · obtain ⟨σ, hσ⟩ := exists_optimalOrdering f ℐ
    obtain ⟨k, τ, hcand, _, hcost⟩ := ordering_last_exposed_decomp f hC σ
    have hle := Finset.inf'_le (f := fun E => f (intervalSetLength E) +
      ((ℐ.card - (induced ℐ (C.toSet \ E)).card - 1 : ℕ) : ℝ) * f 0 +
      optCost f (induced ℐ (C.toSet \ E))) hcand
    have hτ := optCost_le f τ
    linarith

end Papers.arxiv_2604_24237
