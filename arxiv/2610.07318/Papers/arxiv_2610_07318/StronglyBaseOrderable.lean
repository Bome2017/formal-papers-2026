

/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bence Garami, "A note on the list chromatic
   number of two matroids", arXiv:2610.07318v1, https://arxiv.org/abs/2610.07318v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.MatroidColoring.BaseOrderable
public import PaperLib.Combinatorics.MatroidColoring.ListColoring

/-!
# Strongly Base-Orderable Two-Colorable Matroids (`arXiv:2610.07318`, Section 2.2)

Formalizes Section 2.2 of Bence Garami, *A Note on the List Chromatic Number of Two Matroids*
(`arXiv:2610.07318`, `list_coloring.tex`): the unit-capacity
partition-matroid reduction with block sizes at most two for `2`-colorable strongly base-orderable
matroids (at full generality without finiteness), the `2`-list-colorability corollary for pairs of
finite strongly base-orderable `2`-colorable matroids, the `k = 2` Davies–McDiarmid equivalence,
and a concrete joint non-vacuity witness on `Fin 4`.

## Main declarations

- `Papers.arxiv_2610_07318.stronglyBaseOrderable_exists_unitPartition_reduction`
- `Papers.arxiv_2610_07318.stronglyBaseOrderable_isCommonChoosable_two`
- `Papers.arxiv_2610_07318.stronglyBaseOrderable_commonListChromaticNumber_le_two`
- `Papers.arxiv_2610_07318.stronglyBaseOrderable_commonListChromaticNumber_eq_two`
- `Papers.arxiv_2610_07318.stronglyBaseOrderable_commonColorable_two_iff`
- `Papers.arxiv_2610_07318.stronglyBaseOrderable_commonChromaticNumber_le_two_iff`
- `Papers.arxiv_2610_07318.sbo_two_colorable_nonvacuity_witness`

## Source correspondence

In `list_coloring.tex` (`\label{sec:sbo}`):
- `\label{prop:reduction}`: `stronglyBaseOrderable_exists_unitPartition_reduction`.
- `\label{cor:sbo}`: `stronglyBaseOrderable_isCommonChoosable_two`,
  `stronglyBaseOrderable_commonListChromaticNumber_le_two`,
  `stronglyBaseOrderable_commonListChromaticNumber_eq_two`.
- `\label{cor:sbo}` / `\label{sec:intro}` / `\label{sec:preliminaries}` (`k = 2` Davies–McDiarmid
  equivalence): `stronglyBaseOrderable_commonColorable_two_iff`,
  `stronglyBaseOrderable_commonChromaticNumber_le_two_iff`.
- Joint non-vacuity witness: `sbo_two_colorable_nonvacuity_witness`.
-/

@[expose] public section

open Set Function
open scoped Matroid

namespace Papers.arxiv_2610_07318

private lemma colorable_two_exists_disjoint_indep_cover {α : Type*} {M : Matroid α}
    (hcol : M.Colorable 2) :
    ∃ I J : Set α, M.Indep I ∧ M.Indep J ∧ Disjoint I J ∧ I ∪ J = M.E := by
  obtain ⟨Is, hIs, hcov⟩ := Matroid.colorable_iff.mp hcol
  refine ⟨Is 0, Is 1 \ Is 0, hIs 0, (hIs 1).subset sdiff_subset, disjoint_sdiff_self_right, ?_⟩
  rw [union_sdiff_self, ← hcov]
  ext x
  simp [Fin.exists_fin_two]

private lemma bijOn_sdiff_of_bijOn_id_inter {α : Type*} {φ : α → α} {B₁ B₂ : Set α}
    (hbij : Set.BijOn φ B₁ B₂) (hid : ∀ z ∈ B₁ ∩ B₂, φ z = z) :
    Set.BijOn φ (B₁ \ B₂) (B₂ \ B₁) := by
  refine ⟨fun x ⟨hx₁, hx₂⟩ ↦ ⟨hbij.mapsTo hx₁, fun hφx₁ ↦
      hx₂ (hbij.injOn hφx₁ hx₁ (hid (φ x) ⟨hφx₁, hbij.mapsTo hx₁⟩) ▸ hbij.mapsTo hx₁)⟩,
    hbij.injOn.mono sdiff_subset, fun y ⟨hy₂, hy₁⟩ ↦ ?_⟩
  obtain ⟨x, hx₁, rfl⟩ := hbij.surjOn hy₂
  exact ⟨x, ⟨hx₁, fun hx₂ ↦ hy₁ ((hid x ⟨hx₁, hx₂⟩).symm ▸ hx₁)⟩, rfl⟩

/-- Any strongly base-orderable matroid `M` whose ground set `M.E` is partitioned by two disjoint
independent sets `I` and `J` admits a `2`-colorable unit-capacity partition-matroid reduction `N`
whose partition classes cover `M.E` and each have size at most `2` (without finiteness hypotheses).
-/
theorem stronglyBaseOrderable_exists_unitPartition_reduction {α : Type*} {M : Matroid α}
    (hM : M.IsStronglyBaseOrderable) {I J : Set α} (hI : M.Indep I) (hJ : M.Indep J)
    (hdisj : Disjoint I J) (hcov : I ∪ J = M.E) :
    ∃ N : Matroid α, N.IsReduction M ∧ N.IsUnitPartitionMatroid ∧ N.Colorable 2 ∧
      ∃ (S : Set (Set α)) (hS : S.PairwiseDisjoint id),
        (∀ B ∈ S, B ⊆ M.E ∧ B.encard ≤ 2) ∧ ⋃₀ S = M.E ∧
          N = Matroid.partitionMatroid M.E (fun B : S ↦ B.1) (fun _ ↦ 1)
            (Matroid.pairwiseDisjoint_coe_of_pairwiseDisjoint hS) := by
  obtain ⟨B₁, hB₁, hIB₁⟩ := hI.exists_isBase_superset
  obtain ⟨B₂, hB₂, hJB₂⟩ := hJ.exists_isBase_superset
  let C : Set α := B₁ \ I
  let A : Set α := B₂ \ J
  have hCJ : C ⊆ J := fun x ⟨hxB₁, hxI⟩ ↦
    (hcov ▸ hB₁.subset_ground hxB₁).resolve_left hxI
  have hAI : A ⊆ I := fun x ⟨hxB₂, hxJ⟩ ↦
    (hcov ▸ hB₂.subset_ground hxB₂).resolve_right hxJ
  have hinter : B₁ ∩ B₂ = A ∪ C := by
    ext z
    simp only [mem_inter_iff, mem_union, mem_sdiff, A, C]
    constructor
    · rintro ⟨hz₁, hz₂⟩
      rcases hcov ▸ hB₁.subset_ground hz₁ with hzI | hzJ
      · exact Or.inl ⟨hz₂, fun h ↦ hdisj.le_bot ⟨hzI, h⟩⟩
      · exact Or.inr ⟨hz₁, fun h ↦ hdisj.le_bot ⟨h, hzJ⟩⟩
    · rintro (⟨hzB₂, hzJ⟩ | ⟨hzB₁, hzI⟩)
      · exact ⟨hIB₁ ((hcov ▸ hB₂.subset_ground hzB₂).resolve_right hzJ), hzB₂⟩
      · exact ⟨hzB₁, hJB₂ ((hcov ▸ hB₁.subset_ground hzB₁).resolve_left hzI)⟩
  have hsdiff₁ : B₁ \ B₂ = I \ A := by
    ext z
    simp only [mem_sdiff, A]
    constructor
    · rintro ⟨hzB₁, hzB₂⟩
      rcases hcov ▸ hB₁.subset_ground hzB₁ with hzI | hzJ
      · exact ⟨hzI, fun h ↦ hzB₂ h.1⟩
      · exact False.elim (hzB₂ (hJB₂ hzJ))
    · rintro ⟨hzI, hzA⟩
      exact ⟨hIB₁ hzI, fun hzB₂ ↦ hzA ⟨hzB₂, fun hzJ ↦ hdisj.le_bot ⟨hzI, hzJ⟩⟩⟩
  have hsdiff₂ : B₂ \ B₁ = J \ C := by
    ext z
    simp only [mem_sdiff, C]
    constructor
    · rintro ⟨hzB₂, hzB₁⟩
      rcases hcov ▸ hB₂.subset_ground hzB₂ with hzI | hzJ
      · exact False.elim (hzB₁ (hIB₁ hzI))
      · exact ⟨hzJ, fun h ↦ hzB₁ h.1⟩
    · rintro ⟨hzJ, hzC⟩
      exact ⟨hJB₂ hzJ, fun hzB₁ ↦ hzC ⟨hzB₁, fun hzI ↦ hdisj.le_bot ⟨hzI, hzJ⟩⟩⟩
  obtain ⟨φ, hbij, hid, hstrong⟩ := hM.exists_bijOn_id_inter hB₁ hB₂
  have hbij_sdiff : Set.BijOn φ (I \ A) (J \ C) := by
    rw [← hsdiff₁, ← hsdiff₂]
    exact bijOn_sdiff_of_bijOn_id_inter hbij hid
  let S : Set (Set α) :=
    (fun x ↦ ({x, φ x} : Set α)) '' (I \ A) ∪ (fun e ↦ ({e} : Set α)) '' (A ∪ C)
  have hS_eq_of_mem : ∀ ⦃B₁' B₂' : Set α⦄, B₁' ∈ S → B₂' ∈ S → ∀ z, z ∈ B₁' → z ∈ B₂' →
      B₁' = B₂' := by
    intro B₁' B₂' h₁ h₂ z hz₁ hz₂
    have hdisj_IA_JC : Disjoint (I \ A) (J \ C) := hdisj.mono sdiff_subset sdiff_subset
    have hnot_inter : ∀ {w : α}, w ∈ (I \ A) ∪ (J \ C) → w ∉ A ∪ C := by
      intro w hw hAC
      have hw_sdiff : w ∈ (B₁ \ B₂) ∪ (B₂ \ B₁) := by rwa [hsdiff₁, hsdiff₂]
      rw [← hinter] at hAC
      exact hw_sdiff.elim (fun h ↦ h.2 hAC.2) (fun h ↦ h.2 hAC.1)
    rcases h₁ with ⟨x₁, hx₁, rfl⟩ | ⟨e₁, he₁, rfl⟩ <;>
      rcases h₂ with ⟨x₂, hx₂, rfl⟩ | ⟨e₂, he₂, rfl⟩
    · rcases mem_insert_iff.mp hz₁ with rfl | hz₁' <;>
        rcases mem_insert_iff.mp hz₂ with hzx₂ | hz₂'
      · rw [hzx₂]
      · exact False.elim
          (hdisj_IA_JC.le_bot ⟨hx₁, (mem_singleton_iff.mp hz₂').symm ▸ hbij_sdiff.mapsTo hx₂⟩)
      · exact False.elim (hdisj_IA_JC.le_bot
          ⟨hzx₂ ▸ hx₂, (mem_singleton_iff.mp hz₁').symm ▸ hbij_sdiff.mapsTo hx₁⟩)
      · have hxe := hbij_sdiff.injOn hx₁ hx₂
          ((mem_singleton_iff.mp hz₁').symm.trans (mem_singleton_iff.mp hz₂'))
        rw [hxe]
    · have hzx : z ∈ (I \ A) ∪ (J \ C) := (mem_insert_iff.mp hz₁).elim
        (fun h ↦ Or.inl (h ▸ hx₁)) (fun h ↦ Or.inr (mem_singleton_iff.mp h ▸ hbij_sdiff.mapsTo hx₁))
      exact False.elim (hnot_inter hzx (mem_singleton_iff.mp hz₂ ▸ he₂))
    · have hzx : z ∈ (I \ A) ∪ (J \ C) := (mem_insert_iff.mp hz₂).elim
        (fun h ↦ Or.inl (h ▸ hx₂)) (fun h ↦ Or.inr (mem_singleton_iff.mp h ▸ hbij_sdiff.mapsTo hx₂))
      exact False.elim (hnot_inter hzx (mem_singleton_iff.mp hz₁ ▸ he₁))
    · rw [← mem_singleton_iff.mp hz₁, ← mem_singleton_iff.mp hz₂]
  have hS : S.PairwiseDisjoint id := fun B₁' h₁ B₂' h₂ hne ↦
    disjoint_left.mpr fun z hz₁ hz₂ ↦ hne (hS_eq_of_mem h₁ h₂ z hz₁ hz₂)
  have hS_prop : ∀ B ∈ S, B ⊆ M.E ∧ B.encard ≤ 2 := by
    intro B hB
    rcases hB with ⟨x, hx, rfl⟩ | ⟨e, he, rfl⟩
    · refine ⟨insert_subset (hcov ▸ Or.inl hx.1)
          (singleton_subset_iff.mpr (hcov ▸ Or.inr (hbij_sdiff.mapsTo hx).1)), ?_⟩
      exact (encard_insert_le {φ x} x).trans_eq (by rw [encard_singleton, one_add_one_eq_two])
    · refine ⟨singleton_subset_iff.mpr (hcov ▸ he.elim (fun h ↦ Or.inl (hAI h))
          (fun h ↦ Or.inr (hCJ h))), ?_⟩
      rw [encard_singleton]
      exact one_le_two
  have hS_cov : ⋃₀ S = M.E := by
    ext z
    refine ⟨fun ⟨B, hBS, hzB⟩ ↦ (hS_prop B hBS).1 hzB, fun hzE ↦ ?_⟩
    rcases hcov ▸ hzE with hzI | hzJ
    · by_cases hzA : z ∈ A
      · exact ⟨{z}, Or.inr ⟨z, Or.inl hzA, rfl⟩, mem_singleton z⟩
      · exact ⟨{z, φ z}, Or.inl ⟨z, ⟨hzI, hzA⟩, rfl⟩, mem_insert z _⟩
    · by_cases hzC : z ∈ C
      · exact ⟨{z}, Or.inr ⟨z, Or.inr hzC, rfl⟩, mem_singleton z⟩
      · obtain ⟨x, hx, hφx⟩ := hbij_sdiff.surjOn ⟨hzJ, hzC⟩
        exact ⟨{x, φ x}, Or.inl ⟨x, hx, rfl⟩, mem_insert_of_mem x (hφx ▸ mem_singleton z)⟩
  let N : Matroid α := Matroid.partitionMatroid M.E (fun B : S ↦ B.1) (fun _ ↦ 1)
    (Matroid.pairwiseDisjoint_coe_of_pairwiseDisjoint hS)
  have hcov_iUnion : M.E ⊆ ⋃ B : S, B.1 := by rw [← sUnion_eq_iUnion, hS_cov]
  have hN_red : N.IsReduction M := by
    rw [Matroid.isReduction_iff]
    refine ⟨rfl, fun T hT ↦ ?_⟩
    rw [Matroid.partitionMatroid_indep_iff_of_subset hcov_iUnion] at hT
    let X : Set α := {x ∈ I \ A | φ x ∈ T}
    have hX_sub : X ⊆ B₁ := fun x hx ↦ hIB₁ hx.1.1
    have hT_sub : T ⊆ (B₁ \ X) ∪ φ '' X := by
      intro z hzT
      rcases hcov ▸ hT.1 hzT with hzI | hzJ
      · by_cases hzA : z ∈ A
        · exact Or.inl ⟨hIB₁ hzI, fun h ↦ h.1.2 hzA⟩
        · have hzIA : z ∈ I \ A := ⟨hzI, hzA⟩
          have hz_notX : z ∉ X := by
            intro hzx
            have hcard := hT.2 ⟨{z, φ z}, Or.inl ⟨z, hzIA, rfl⟩⟩
            have hne : z ≠ φ z := fun h ↦
              hdisj.le_bot ⟨hzI, h ▸ (hbij_sdiff.mapsTo hzIA).1⟩
            have hinter_eq : T ∩ {z, φ z} = {z, φ z} :=
              inter_eq_right.mpr (insert_subset hzT (singleton_subset_iff.mpr hzx.2))
            rw [hinter_eq, encard_pair hne, Nat.cast_one] at hcard
            exact (by decide : ¬ ((2 : ℕ∞) ≤ 1)) hcard
          exact Or.inl ⟨hIB₁ hzI, hz_notX⟩
      · by_cases hzC : z ∈ C
        · exact Or.inl ⟨hzC.1, fun h ↦ hdisj.le_bot ⟨h.1.1, hCJ hzC⟩⟩
        · obtain ⟨x, hxIA, hφx⟩ := hbij_sdiff.surjOn ⟨hzJ, hzC⟩
          exact Or.inr ⟨x, ⟨hxIA, hφx.symm ▸ hzT⟩, hφx⟩
    exact (hstrong X hX_sub).indep.subset hT_sub
  have hN_unit : N.IsUnitPartitionMatroid :=
    Matroid.isUnitPartitionMatroid_iff.mpr ⟨S, hS, fun B hB ↦ (hS_prop B hB).1, hS_cov, rfl⟩
  have hN_col : N.Colorable 2 := by
    rw [Matroid.colorable_iff]
    refine ⟨fun i : Fin 2 ↦ match i with | ⟨0, _⟩ => I | ⟨1, _⟩ => J, fun i ↦ ?_, ?_⟩
    · rw [Matroid.partitionMatroid_indep_iff_of_subset hcov_iUnion]
      fin_cases i <;> dsimp only
      · refine ⟨hcov ▸ subset_union_left, fun ⟨B, hB⟩ ↦ ?_⟩
        rcases hB with ⟨x, hx, rfl⟩ | ⟨e, _, rfl⟩
        · have hinter_eq : I ∩ {x, φ x} = {x} := by
            ext z
            simp only [mem_inter_iff, mem_insert_iff, mem_singleton_iff]
            exact ⟨fun ⟨hzI, h⟩ ↦ h.elim id fun h' ↦
                False.elim (hdisj.le_bot ⟨hzI, h' ▸ (hbij_sdiff.mapsTo hx).1⟩),
              fun h ↦ ⟨h ▸ hx.1, Or.inl h⟩⟩
          rw [hinter_eq, encard_singleton, Nat.cast_one]
        · exact (encard_le_encard inter_subset_right).trans (by simp)
      · refine ⟨hcov ▸ subset_union_right, fun ⟨B, hB⟩ ↦ ?_⟩
        rcases hB with ⟨x, hx, rfl⟩ | ⟨e, _, rfl⟩
        · have hinter_eq : J ∩ {x, φ x} = {φ x} := by
            ext z
            simp only [mem_inter_iff, mem_insert_iff, mem_singleton_iff]
            exact ⟨fun ⟨hzJ, h⟩ ↦ h.elim (fun h' ↦
                False.elim (hdisj.le_bot ⟨h' ▸ hx.1, hzJ⟩)) id,
              fun h ↦ ⟨h ▸ (hbij_sdiff.mapsTo hx).1, Or.inr h⟩⟩
          rw [hinter_eq, encard_singleton, Nat.cast_one]
        · exact (encard_le_encard inter_subset_right).trans (by simp)
    · ext z
      simp only [mem_iUnion, Fin.exists_fin_two]
      dsimp only [N]
      rw [Matroid.partitionMatroid_ground, ← hcov, mem_union]
  exact ⟨N, hN_red, hN_unit, hN_col, S, hS, hS_prop, hS_cov, rfl⟩

/-- Any two finite strongly base-orderable `2`-colorable matroids on the same ground set are
commonly `2`-choosable. -/
theorem stronglyBaseOrderable_isCommonChoosable_two {α : Type*} {M₁ M₂ : Matroid α}
    [M₁.Finite] (hSBO₁ : M₁.IsStronglyBaseOrderable) (hSBO₂ : M₂.IsStronglyBaseOrderable)
    (hE : M₁.E = M₂.E) (hcol₁ : M₁.Colorable 2) (hcol₂ : M₂.Colorable 2) :
    M₁.IsCommonChoosable M₂ 2 := by
  obtain ⟨I₁, J₁, hI₁, hJ₁, hdisj₁, hcov₁⟩ := colorable_two_exists_disjoint_indep_cover hcol₁
  obtain ⟨I₂, J₂, hI₂, hJ₂, hdisj₂, hcov₂⟩ := colorable_two_exists_disjoint_indep_cover hcol₂
  obtain ⟨N₁, hr₁, hU₁, hc₁, -⟩ :=
    stronglyBaseOrderable_exists_unitPartition_reduction hSBO₁ hI₁ hJ₁ hdisj₁ hcov₁
  obtain ⟨N₂, hr₂, hU₂, hc₂, -⟩ :=
    stronglyBaseOrderable_exists_unitPartition_reduction hSBO₂ hI₂ hJ₂ hdisj₂ hcov₂
  have hN₁_fin : N₁.Finite := ⟨hr₁.1 ▸ M₁.ground_finite⟩
  have hN_ch : N₁.IsCommonChoosable N₂ 2 :=
    max_self 2 ▸ hU₁.isCommonChoosable_of_colorable hU₂ (hr₁.1.trans (hE.trans hr₂.1.symm)) hc₁ hc₂
  exact Matroid.isCommonChoosable_of_isReduction hr₁ hr₂ hN_ch

/-- If `M₁` and `M₂` are finite strongly base-orderable matroids on the same ground set with
chromatic numbers at most `2`, then their common list chromatic number is at most `2`. -/
theorem stronglyBaseOrderable_commonListChromaticNumber_le_two {α : Type*} {M₁ M₂ : Matroid α}
    [M₁.Finite] (hSBO₁ : M₁.IsStronglyBaseOrderable) (hSBO₂ : M₂.IsStronglyBaseOrderable)
    (hE : M₁.E = M₂.E) (hχ₁ : M₁.chromaticNumber ≤ 2) (hχ₂ : M₂.chromaticNumber ≤ 2) :
    M₁.commonListChromaticNumber M₂ ≤ 2 := by
  have hcol₁ : M₁.Colorable 2 := (M₁.chromaticNumber_le_iff_colorable (k := 2)).mp hχ₁
  have hcol₂ : M₂.Colorable 2 := (M₂.chromaticNumber_le_iff_colorable (k := 2)).mp hχ₂
  exact (stronglyBaseOrderable_isCommonChoosable_two hSBO₁ hSBO₂ hE hcol₁ hcol₂)
    |>.commonListChromaticNumber_le

/-- If two finite strongly base-orderable matroids on the same ground set have common chromatic
number `2`, then their common list chromatic number is also `2`. -/
theorem stronglyBaseOrderable_commonListChromaticNumber_eq_two {α : Type*} {M₁ M₂ : Matroid α}
    [M₁.Finite] (hSBO₁ : M₁.IsStronglyBaseOrderable) (hSBO₂ : M₂.IsStronglyBaseOrderable)
    (hE : M₁.E = M₂.E) (hχ : M₁.commonChromaticNumber M₂ = 2) :
    M₁.commonListChromaticNumber M₂ = 2 := by
  have hcc : M₁.CommonColorable M₂ 2 :=
    (M₁.commonChromaticNumber_le_iff_commonColorable M₂ (k := 2)).mp hχ.le
  have hle : M₁.commonListChromaticNumber M₂ ≤ 2 :=
    (stronglyBaseOrderable_isCommonChoosable_two hSBO₁ hSBO₂ hE
      hcc.colorable_left hcc.colorable_right).commonListChromaticNumber_le
  exact le_antisymm hle (hχ ▸ M₁.commonChromaticNumber_le_commonListChromaticNumber M₂)

/-- The `k = 2` Davies–McDiarmid equivalence: two finite strongly base-orderable matroids on the
same ground set are commonly `2`-colorable if and only if each is individually `2`-colorable. -/
theorem stronglyBaseOrderable_commonColorable_two_iff {α : Type*} {M₁ M₂ : Matroid α}
    [M₁.Finite] (hSBO₁ : M₁.IsStronglyBaseOrderable) (hSBO₂ : M₂.IsStronglyBaseOrderable)
    (hE : M₁.E = M₂.E) :
    M₁.CommonColorable M₂ 2 ↔ M₁.Colorable 2 ∧ M₂.Colorable 2 :=
  ⟨fun h ↦ ⟨h.colorable_left, h.colorable_right⟩, fun ⟨h₁, h₂⟩ ↦
    (stronglyBaseOrderable_isCommonChoosable_two hSBO₁ hSBO₂ hE h₁ h₂).commonColorable⟩

/-- Chromatic-number form of the `k = 2` Davies–McDiarmid equivalence: for two finite strongly
base-orderable matroids on the same ground set, `M₁.commonChromaticNumber M₂ ≤ 2` holds if and
only if `M₁.chromaticNumber ≤ 2` and `M₂.chromaticNumber ≤ 2`. -/
theorem stronglyBaseOrderable_commonChromaticNumber_le_two_iff {α : Type*} {M₁ M₂ : Matroid α}
    [M₁.Finite] (hSBO₁ : M₁.IsStronglyBaseOrderable) (hSBO₂ : M₂.IsStronglyBaseOrderable)
    (hE : M₁.E = M₂.E) :
    M₁.commonChromaticNumber M₂ ≤ 2 ↔ M₁.chromaticNumber ≤ 2 ∧ M₂.chromaticNumber ≤ 2 := by
  change M₁.commonChromaticNumber M₂ ≤ ((2 : ℕ) : ℕ∞) ↔
    M₁.chromaticNumber ≤ ((2 : ℕ) : ℕ∞) ∧ M₂.chromaticNumber ≤ ((2 : ℕ) : ℕ∞)
  rw [M₁.commonChromaticNumber_le_iff_commonColorable M₂ (k := 2),
    M₁.chromaticNumber_le_iff_colorable (k := 2),
    M₂.chromaticNumber_le_iff_colorable (k := 2)]
  exact stronglyBaseOrderable_commonColorable_two_iff hSBO₁ hSBO₂ hE

/-- Joint non-vacuity witness on `Fin 4`: the uniform matroid `Matroid.unif 2 4` and the
unit-capacity partition matroid with blocks `{0, 1}` and `{2, 3}` are distinct finite strongly
base-orderable matroids on `Set.univ : Set (Fin 4)`, each `2`-colorable and not `1`-colorable,
with common chromatic number `2` and common list chromatic number `2`. -/
theorem sbo_two_colorable_nonvacuity_witness :
    ∃ (M₁ M₂ : Matroid (Fin 4)) (hP : Pairwise (Disjoint on
        fun b : Bool ↦ if b then ({0, 1} : Set (Fin 4)) else {2, 3})),
      M₁ = Matroid.unif 2 4 ∧
      M₂ = Matroid.partitionMatroid Set.univ
        (fun b : Bool ↦ if b then ({0, 1} : Set (Fin 4)) else {2, 3}) (fun _ ↦ 1) hP ∧
      M₁.E = M₂.E ∧ M₁ ≠ M₂ ∧ M₁.Finite ∧ M₂.Finite ∧
      M₁.IsStronglyBaseOrderable ∧ M₂.IsStronglyBaseOrderable ∧
      M₁.Colorable 2 ∧ M₂.Colorable 2 ∧
      ¬ M₁.Colorable 1 ∧ ¬ M₂.Colorable 1 ∧
      M₁.commonChromaticNumber M₂ = 2 ∧ M₁.commonListChromaticNumber M₂ = 2 := by
  let P : Bool → Set (Fin 4) := fun b ↦ if b then ({0, 1} : Set (Fin 4)) else {2, 3}
  have hP : Pairwise (Disjoint on P) := by
    intro a b hab
    cases a <;> cases b
    · exact (hab rfl).elim
    · rw [Function.onFun, disjoint_left]
      intro x hx₁ hx₂
      simp only [P, ↓reduceIte, mem_insert_iff, mem_singleton_iff] at hx₁ hx₂
      rcases hx₁ with rfl | rfl <;> rcases hx₂ with h | h <;> exact absurd h (by decide)
    · rw [Function.onFun, disjoint_left]
      intro x hx₁ hx₂
      simp only [P, ↓reduceIte, mem_insert_iff, mem_singleton_iff] at hx₁ hx₂
      rcases hx₁ with rfl | rfl <;> rcases hx₂ with h | h <;> exact absurd h (by decide)
    · exact (hab rfl).elim
  let M₁ : Matroid (Fin 4) := Matroid.unif 2 4
  let M₂ : Matroid (Fin 4) := Matroid.partitionMatroid Set.univ P (fun _ ↦ 1) hP
  have hE : M₁.E = M₂.E := by simp [M₁, M₂]
  have hM₁_fin : M₁.Finite := inferInstance
  have hM₂_fin : M₂.Finite := ⟨by rw [Matroid.partitionMatroid_ground]; exact finite_univ⟩
  have hSBO₁ : M₁.IsStronglyBaseOrderable := Matroid.unif_isStronglyBaseOrderable 2 4
  have hSBO₂ : M₂.IsStronglyBaseOrderable :=
    Matroid.partitionMatroid_isStronglyBaseOrderable Set.univ P (fun _ ↦ 1) hP
  have hne : M₁ ≠ M₂ := by
    intro heq
    have h₁ : M₁.Indep ({0, 1} : Set (Fin 4)) := by
      rw [Matroid.unif_indep_iff, encard_pair (by decide)]
      rfl
    have h₂ : M₂.Indep ({0, 1} : Set (Fin 4)) := heq ▸ h₁
    rw [Matroid.partitionMatroid_indep_iff] at h₂
    have hcap := h₂.2.2 true
    have hinter : ({0, 1} : Set (Fin 4)) ∩ P true = {0, 1} := by simp [P]
    rw [hinter, encard_pair (by decide), Nat.cast_one] at hcap
    exact (by decide : ¬ ((2 : ℕ∞) ≤ 1)) hcap
  have hcol₁ : M₁.Colorable 2 := by
    rw [Matroid.colorable_iff]
    refine ⟨fun i : Fin 2 ↦ match i with | ⟨0, _⟩ => {0, 1} | ⟨1, _⟩ => {2, 3},
      fun i ↦ ?_, ?_⟩
    · fin_cases i <;> dsimp only
      · rw [Matroid.unif_indep_iff, encard_pair (by decide : (0 : Fin 4) ≠ 1)]
        rfl
      · rw [Matroid.unif_indep_iff, encard_pair (by decide : (2 : Fin 4) ≠ 3)]
        rfl
    · dsimp only [M₁]
      rw [Matroid.unif_ground]
      ext x
      simp only [mem_iUnion, Fin.exists_fin_two, mem_insert_iff, mem_singleton_iff, mem_univ,
        iff_true]
      fin_cases x <;> simp
  have hcol₂ : M₂.Colorable 2 := by
    rw [Matroid.colorable_iff]
    refine ⟨fun i : Fin 2 ↦ match i with | ⟨0, _⟩ => {0, 2} | ⟨1, _⟩ => {1, 3},
      fun i ↦ ?_, ?_⟩
    · rw [Matroid.partitionMatroid_indep_iff]
      refine ⟨subset_univ _, ?_, fun b ↦ ?_⟩
      · intro x _
        refine mem_iUnion.mpr ?_
        fin_cases x
        · exact ⟨true, by simp [P]⟩
        · exact ⟨true, by simp [P]⟩
        · exact ⟨false, by simp [P]⟩
        · exact ⟨false, by simp [P]⟩
      · fin_cases i <;> dsimp only <;> cases b
        · have hinter : ({0, 2} : Set (Fin 4)) ∩ P false = {2} := by
            ext x; simp only [P, mem_inter_iff, mem_insert_iff, mem_singleton_iff]
            fin_cases x <;> simp
          rw [hinter, encard_singleton, Nat.cast_one]
        · have hinter : ({0, 2} : Set (Fin 4)) ∩ P true = {0} := by
            ext x; simp only [P, mem_inter_iff, mem_insert_iff, mem_singleton_iff]
            fin_cases x <;> simp
          rw [hinter, encard_singleton, Nat.cast_one]
        · have hinter : ({1, 3} : Set (Fin 4)) ∩ P false = {3} := by
            ext x; simp only [P, mem_inter_iff, mem_insert_iff, mem_singleton_iff]
            fin_cases x <;> simp
          rw [hinter, encard_singleton, Nat.cast_one]
        · have hinter : ({1, 3} : Set (Fin 4)) ∩ P true = {1} := by
            ext x; simp only [P, mem_inter_iff, mem_insert_iff, mem_singleton_iff]
            fin_cases x <;> simp
          rw [hinter, encard_singleton, Nat.cast_one]
    · dsimp only [M₂]
      rw [Matroid.partitionMatroid_ground]
      ext x
      simp only [mem_iUnion, Fin.exists_fin_two, mem_insert_iff, mem_singleton_iff, mem_univ,
        iff_true]
      fin_cases x <;> simp
  have hnot1₁ : ¬ M₁.Colorable 1 := by
    rw [Matroid.colorable_one_iff, Matroid.unif_ground, Matroid.unif_indep_iff, encard_univ,
      ENat.card_eq_coe_fintype_card, Fintype.card_fin]
    decide
  have hnot1₂ : ¬ M₂.Colorable 1 := by
    rw [Matroid.colorable_one_iff, Matroid.partitionMatroid_ground,
      Matroid.partitionMatroid_indep_iff]
    rintro ⟨-, -, hcap⟩
    have htrue := hcap true
    have hinter : Set.univ ∩ P true = ({0, 1} : Set (Fin 4)) := by simp [P]
    rw [hinter, encard_pair (by decide), Nat.cast_one] at htrue
    exact (by decide : ¬ ((2 : ℕ∞) ≤ 1)) htrue
  have hchi : M₁.commonChromaticNumber M₂ = 2 := by
    have hcc : M₁.CommonColorable M₂ 2 :=
      (stronglyBaseOrderable_commonColorable_two_iff hSBO₁ hSBO₂ hE).mpr ⟨hcol₁, hcol₂⟩
    refine le_antisymm hcc.commonChromaticNumber_le ?_
    refine le_trans ?_ (M₁.chromaticNumber_le_commonChromaticNumber_left M₂)
    refine (M₁.le_chromaticNumber_iff (k := 2)).mpr fun n hn ↦ ?_
    by_contra! hlt
    exact hnot1₁ (hn.mono (Nat.lt_succ_iff.mp (by exact_mod_cast hlt)))
  have hlist : M₁.commonListChromaticNumber M₂ = 2 :=
    stronglyBaseOrderable_commonListChromaticNumber_eq_two hSBO₁ hSBO₂ hE hchi
  exact ⟨M₁, M₂, hP, rfl, rfl, hE, hne, hM₁_fin, hM₂_fin, hSBO₁, hSBO₂, hcol₁, hcol₂,
    hnot1₁, hnot1₂, hchi, hlist⟩

end Papers.arxiv_2610_07318
