module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Su Gao, Steve Jackson, "On regulated
   partitions", arXiv:2603.04693 (arXiv:2603.04693v1), https://arxiv.org/abs/2603.04693v1. Original
   paper copyright (c) 2026 Su Gao, Steve Jackson, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5 of CC BY
   4.0; see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2603_04693.ClopenFiveRegCases

import Mathlib.Tactic.Linarith

/-!
# Clopen $5$-Regulated Partitions in Dimension $3$

This module formalizes Section 7 (`\label{sec:7}`, Theorem `\label{thm:3dim5reg}`) of Su Gao and
Steve Jackson, *On regulated partitions* (`arXiv:2603.04693v1`), proving that there exists a clopen,
nondegenerate, $5$-regulated partition of the free part $F(2^{\mathbb{Z}^3})$ and hence
$\gamma_B(3) \le \gamma_c(3) \le 5$. All results hold under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2603_04693.exists_clopen_five_regulated_dim3`
- `Papers.arxiv_2603_04693.gammaC_three_le_five`
- `Papers.arxiv_2603_04693.gammaB_three_le_five`

## Source correspondence

- `RegulatedPartitions20260304.tex` (`arXiv:2603.04693v1`),
  Section 7: Theorem `\label{thm:3dim5reg}` and its corollary
  $\gamma_B(3) \le \gamma_c(3) \le 5$.
-/

public section

namespace Papers.arxiv_2603_04693

open BoxIntegral Set
open Combinatorics.Grid (GenIntRect)
open Descriptive (addFreePart intVecSupNorm intVecSupDist supBallFinset)

/-! ### 1. Orbit-Level Asymmetric Notch Surgery -/

section OrbitSurgery

private lemma oldOf_update_eq {α : Type*} (f : (Fin 3 → Bool) → α) (c : Fin 3)
    (h : ∀ σ, f (Function.update σ c true) = f (Function.update σ c false))
    (τ : Fin 3 → Bool) (b : Bool) :
    f (Function.update τ c b) = f τ := by
  cases hc : τ c <;> cases b
  · rw [show Function.update τ c false = τ from by simp [hc]]
  · have h' : Function.update τ c false = τ := by simp [hc]
    calc f (Function.update τ c true) = f (Function.update τ c false) := h τ
      _ = f τ := by rw [h']
  · have h' : Function.update τ c true = τ := by simp [hc]
    calc f (Function.update τ c false) = f (Function.update τ c true) := (h τ).symm
      _ = f τ := by rw [h']
  · rw [show Function.update τ c true = τ from by simp [hc]]

private lemma card_image_newOf_le_sum {α β : Type*} [DecidableEq α] [DecidableEq β]
    (oldOf : (Fin 3 → Bool) → α) (newOf : (Fin 3 → Bool) → β) :
    (Finset.univ.image newOf).card ≤
      ∑ R ∈ Finset.univ.image oldOf,
        ((Finset.univ.filter fun σ ↦ oldOf σ = R).image newOf).card := by
  have hbiU : Finset.univ.image newOf = (Finset.univ.image oldOf).biUnion
      fun R ↦ (Finset.univ.filter fun σ ↦ oldOf σ = R).image newOf := by
    ext Q
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_biUnion,
      Finset.mem_filter]
    exact ⟨fun ⟨σ, h⟩ ↦ ⟨oldOf σ, ⟨σ, rfl⟩, σ, rfl, h⟩, fun ⟨_, _, σ, _, h⟩ ↦ ⟨σ, h⟩⟩
  rw [hbiU]
  exact Finset.card_biUnion_le

private lemma image_eq_union_erase_biUnion {α β : Type*} [DecidableEq α] [DecidableEq β]
    (oldOf : (Fin 3 → Bool) → α) (newOf : (Fin 3 → Bool) → β) (R₀ : α) :
    Finset.univ.image newOf =
      ((Finset.univ.filter fun σ ↦ oldOf σ = R₀).image newOf) ∪
        (((Finset.univ.image oldOf).erase R₀).biUnion fun R ↦
          (Finset.univ.filter fun σ ↦ oldOf σ = R).image newOf) := by
  ext Q
  simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_union,
    Finset.mem_biUnion, Finset.mem_erase, Finset.mem_filter]
  constructor
  · rintro ⟨σ, rfl⟩
    by_cases hR : oldOf σ = R₀
    · exact Or.inl ⟨σ, hR, rfl⟩
    · exact Or.inr ⟨oldOf σ, ⟨hR, ⟨σ, rfl⟩⟩, σ, rfl, rfl⟩
  · rintro (⟨σ, _, rfl⟩ | ⟨_, _, σ, _, rfl⟩) <;> exact ⟨σ, rfl⟩

private lemma card_imOf_le_one_of_case3 {B D_max : ℕ} [DecidableEq (GenIntRect 3)]
    (d : OrbitSurgeryData B D_max) (u : Fin 3 → ℤ)
    {p : Fin 3} (hp2 : p ≠ 2) {σp σ₂ : Fin 3 → Bool}
    (hσp : d.piece (cornerCell u (Function.update σp p true)) ≠
      d.piece (cornerCell u (Function.update σp p false)))
    (hσ₂ : d.piece (cornerCell u (Function.update σ₂ 2 true)) ≠
      d.piece (cornerCell u (Function.update σ₂ 2 false)))
    {R : GenIntRect 3}
    (hR : R ∈ Finset.univ.image fun σ : Fin 3 → Bool ↦ d.piece (cornerCell u σ))
    (hnc : ¬ HasCutAt d R u (otherHoriz p)) :
    ((Finset.univ.filter fun σ : Fin 3 → Bool ↦ d.piece (cornerCell u σ) = R).image
      fun σ ↦ surgeryPiece d (cornerCell u σ)).card ≤ 1 := by
  classical
  obtain ⟨σ, _, rfl⟩ := Finset.mem_image.mp hR
  refine le_trans ?_ (by decide : 2 ^ (∅ : Finset (Fin 3)).card ≤ 1)
  convert card_imOf_le_pow d u (d.piece (cornerCell u σ)) ∅ fun c _ ↦ ?_
  rcases fin3_cases_horiz hp2 c with hcp | hcq | hc2
  · rw [hcp]; exact not_hasCutAt_of_oldFace d u p hσp
  · rw [hcq]; exact hnc
  · rw [hc2]; exact not_hasCutAt_of_oldFace d u 2 hσ₂

private lemma card_imOf_le_two_of_case3 {B D_max : ℕ} [DecidableEq (GenIntRect 3)]
    (d : OrbitSurgeryData B D_max) (u : Fin 3 → ℤ)
    {p : Fin 3} (hp2 : p ≠ 2) {σp σ₂ : Fin 3 → Bool}
    (hσp : d.piece (cornerCell u (Function.update σp p true)) ≠
      d.piece (cornerCell u (Function.update σp p false)))
    (hσ₂ : d.piece (cornerCell u (Function.update σ₂ 2 true)) ≠
      d.piece (cornerCell u (Function.update σ₂ 2 false)))
    {R : GenIntRect 3}
    (hR : R ∈ Finset.univ.image fun σ : Fin 3 → Bool ↦ d.piece (cornerCell u σ)) :
    ((Finset.univ.filter fun σ : Fin 3 → Bool ↦ d.piece (cornerCell u σ) = R).image
      fun σ ↦ surgeryPiece d (cornerCell u σ)).card ≤ 2 := by
  classical
  obtain ⟨σ, _, rfl⟩ := Finset.mem_image.mp hR
  refine le_trans ?_ (by simp : 2 ^ ({otherHoriz p} : Finset (Fin 3)).card ≤ 2)
  convert card_imOf_le_pow d u (d.piece (cornerCell u σ)) {otherHoriz p} fun c hc ↦ ?_
  rcases fin3_cases_horiz hp2 c with hcp | hcq | hc2
  · rw [hcp]; exact not_hasCutAt_of_oldFace d u p hσp
  · rw [hcq] at hc; exact absurd (Finset.mem_singleton_self _) hc
  · rw [hc2]; exact not_hasCutAt_of_oldFace d u 2 hσ₂

private lemma card_case12 {B D_max : ℕ} (d : OrbitSurgeryData B D_max) (u : Fin 3 → ℤ)
    (h0 : ∃ σ, d.piece (cornerCell u (Function.update σ 0 true)) ≠
      d.piece (cornerCell u (Function.update σ 0 false)))
    (h1 : ∃ σ, d.piece (cornerCell u (Function.update σ 1 true)) ≠
      d.piece (cornerCell u (Function.update σ 1 false))) :
    (by classical exact (Finset.univ.image fun σ : Fin 3 → Bool ↦
      surgeryPiece d (cornerCell u σ)).card) ≤ 5 := by
  classical
  by_cases htr : d.isTr u
  · exact card_of_isTr d htr
  · obtain ⟨σ₀, hσ₀⟩ := h0; obtain ⟨σ₁, hσ₁⟩ := h1
    let oldOf : (Fin 3 → Bool) → GenIntRect 3 := fun σ ↦ d.piece (cornerCell u σ)
    let newOf : (Fin 3 → Bool) → GenIntRect 3 := fun σ ↦ surgeryPiece d (cornerCell u σ)
    change (Finset.univ.image newOf).card ≤ 5
    let OldBoxes := Finset.univ.image oldOf
    let imOf (R : GenIntRect 3) := (Finset.univ.filter fun σ ↦ oldOf σ = R).image newOf
    have hsum : (Finset.univ.image newOf).card ≤ ∑ R ∈ OldBoxes, (imOf R).card :=
      card_image_newOf_le_sum oldOf newOf
    by_cases h2 : ∃ σ, oldOf (Function.update σ 2 true) ≠ oldOf (Function.update σ 2 false)
    · obtain ⟨σ₂, hσ₂⟩ := h2
      have hOld5 : OldBoxes.card ≤ 5 := by
        have hntr := (d.tr_iff u).symm; rw [isTroublesome_def] at hntr
        have hle5 : partitionNum (inducedRealPartition d.P) (realCorner u) ≤ 5 :=
          not_lt.mp fun h ↦ htr (hntr.mp h)
        have hp := partitionNum_eq_card_image_cellOf d.hP d.piece d.hpiece (realCorner u)
        simp only [cellOf_realCorner] at hp
        have hp' : partitionNum (inducedRealPartition d.P) (realCorner u) = OldBoxes.card := hp
        omega
      calc (Finset.univ.image newOf).card
          ≤ ∑ R ∈ OldBoxes, (imOf R).card := hsum
        _ ≤ ∑ _R ∈ OldBoxes, 1 := Finset.sum_le_sum fun R hR ↦ by
            obtain ⟨σ, _, rfl⟩ := Finset.mem_image.mp hR
            refine (card_imOf_le_pow d u (oldOf σ) ∅ fun c _ ↦ ?_).trans (by decide)
            fin_cases c
            · exact not_hasCutAt_of_oldFace d u 0 hσ₀
            · exact not_hasCutAt_of_oldFace d u 1 hσ₁
            · exact not_hasCutAt_of_oldFace d u 2 hσ₂
        _ = OldBoxes.card := by simp
        _ ≤ 5 := hOld5
    · push Not at h2
      have hOld4 : OldBoxes.card ≤ 4 :=
        card_image_fin3_bool_le_four_of_indep oldOf 2 fun σ ↦
          (oldOf_update_eq oldOf 2 h2 σ true).trans (oldOf_update_eq oldOf 2 h2 σ false).symm
      by_cases hex : ∃ R ∈ OldBoxes, HasCutAt d R u 2
      · obtain ⟨R₀, hR₀, hc0⟩ := hex
        obtain ⟨σR₀, _, rfl⟩ := Finset.mem_image.mp hR₀
        have hle1 : ∀ R ∈ OldBoxes.erase (oldOf σR₀), (imOf R).card ≤ 1 := fun R hR ↦ by
          obtain ⟨hneq, hRin⟩ := Finset.mem_erase.mp hR
          obtain ⟨σ, _, rfl⟩ := Finset.mem_image.mp hRin
          refine (card_imOf_le_pow d u (oldOf σ) ∅ fun c _ ↦ ?_).trans (by decide)
          fin_cases c
          · exact not_hasCutAt_of_oldFace d u 0 hσ₀
          · exact not_hasCutAt_of_oldFace d u 1 hσ₁
          · exact fun hc ↦ hneq (unique_z_cut_box d hc hc0)
        have hle2 : (imOf (oldOf σR₀)).card ≤ 2 :=
          (card_imOf_le_pow d u (oldOf σR₀) {2} fun c hc ↦ by
            fin_cases c
            · exact not_hasCutAt_of_oldFace d u 0 hσ₀
            · exact not_hasCutAt_of_oldFace d u 1 hσ₁
            · simp at hc).trans (by decide)
        rw [← Finset.add_sum_erase _ _ hR₀] at hsum
        have hs := Finset.sum_le_sum hle1
        simp only [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_erase_of_mem hR₀] at hs
        omega
      · push Not at hex
        calc (Finset.univ.image newOf).card
            ≤ ∑ R ∈ OldBoxes, (imOf R).card := hsum
          _ ≤ ∑ _R ∈ OldBoxes, 1 := Finset.sum_le_sum fun R hR ↦ by
              obtain ⟨σ, _, rfl⟩ := Finset.mem_image.mp hR
              refine (card_imOf_le_pow d u (oldOf σ) ∅ fun c _ ↦ ?_).trans (by decide)
              fin_cases c
              · exact not_hasCutAt_of_oldFace d u 0 hσ₀
              · exact not_hasCutAt_of_oldFace d u 1 hσ₁
              · exact hex _ hR
          _ = OldBoxes.card := by simp
          _ ≤ 5 := by omega

private lemma partner_z_eq_of_mem_corner {B D_max : ℕ} (d : OrbitSurgeryData B D_max)
    {v u : Fin 3 → ℤ} (htr : d.isTr v) (hv2 : v 2 = u 2) {sz : Bool} {τ : Fin 3 → Bool}
    (hmem : d.piece (cornerCell u τ) = partner d v sz) :
    τ 2 = sz := by
  have hps := (partner_spec d htr sz).2.1
  have hz := (hmem ▸ (d.hpiece (cornerCell u τ)).2) 2
  simp only [cornerCell_apply] at hz
  cases sz <;> cases hτ : τ 2 <;>
    simp only [hτ, Bool.false_eq_true, ↓reduceIte] at hps hz ⊢ <;> omega

private lemma partner_partner_z_eq {B D_max : ℕ} (d : OrbitSurgeryData B D_max)
    {v₁ vn u : Fin 3 → ℤ} (htr : d.isTr v₁) (hv2 : v₁ 2 = u 2) (sz_sec : Bool)
    {σn : Fin 3 → Bool} (hσn2 : σn 2 = sz_sec)
    (hvnP : vn ∈ partnersOf d (partner d v₁ sz_sec) true ∪
      partnersOf d (partner d v₁ sz_sec) false)
    (hmem_n : cornerCell u σn ∈ (notchBox d vn).toSet) :
    vn 2 = u 2 := by
  have htrn : d.isTr vn := (Finset.mem_union.mp hvnP).elim
    (fun h ↦ ((mem_partnersOf_iff d).mp h).1) (fun h ↦ ((mem_partnersOf_iff d).mp h).1)
  have hmemz := hmem_n 2
  have hc1n : d.trAxis vn ≠ 2 := (troublesomeGeom_def _ _ _ _ ▸ d.tr_geom vn htrn).1
  rw [notchBox_lower_of_isTr d htrn, notchBox_upper_of_isTr d htrn] at hmemz
  simp only [hc1n.symm, ↓reduceIte, cornerCell_apply, hσn2] at hmemz
  have hδn := d.delta_bounds vn htrn
  have hside := d.side_z_ge (partner_spec d htr sz_sec).1 2
  have hB := d.hB
  have hps0 := (partner_spec d htr sz_sec).2.1
  rcases Finset.mem_union.mp hvnP with hvt | hvf
  · have hpsn := (partner_spec d htrn true).2.1
    rw [((mem_partnersOf_iff d).mp hvt).2] at hpsn
    cases sz_sec <;> simp only [Bool.false_eq_true, ↓reduceIte] at hside hps0 hpsn hmemz <;> omega
  · have hpsn := (partner_spec d htrn false).2.1
    rw [((mem_partnersOf_iff d).mp hvf).2] at hpsn
    cases sz_sec <;> simp only [Bool.false_eq_true, ↓reduceIte] at hside hps0 hpsn hmemz <;> omega

private lemma card_union_le_five_of_inter_nonempty {α : Type*} [DecidableEq α]
    {A B : Finset α} {x : α} (hxA : x ∈ A) (hxB : x ∈ B) (hA : A.card ≤ 2) (hB : B.card ≤ 4) :
    (A ∪ B).card ≤ 5 := by
  have hinter : 1 ≤ (A ∩ B).card := Finset.one_le_card.mpr ⟨x, Finset.mem_inter.mpr ⟨hxA, hxB⟩⟩
  have hcu := Finset.card_union_add_card_inter A B
  omega

private lemma notchBox_mem_flip_z {B D_max : ℕ} (d : OrbitSurgeryData B D_max)
    {u vn : Fin 3 → ℤ} {σn : Fin 3 → Bool}
    (htrn : d.isTr vn) (hvn_z : vn 2 = u 2)
    (hmem_n : cornerCell u σn ∈ (notchBox d vn).toSet) :
    cornerCell u (Function.update σn 2 (!σn 2)) ∈ (notchBox d vn).toSet := by
  intro c
  by_cases hc2 : c = 2
  · rw [hc2]
    have hc1n : d.trAxis vn ≠ 2 := ((troublesomeGeom_def _ _ _ _).mp (d.tr_geom vn htrn)).1
    rw [notchBox_lower_of_isTr d htrn, notchBox_upper_of_isTr d htrn]
    have hδn := (d.delta_bounds vn htrn).1
    simp only [hc1n.symm, ↓reduceIte, cornerCell_apply, Function.update_self]
    cases σn 2 <;> simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true,
      ↓reduceIte] <;> omega
  · simpa [cornerCell_apply, Function.update_of_ne hc2] using hmem_n c

private lemma card_image_le_five_of_shared {α β : Type*} [DecidableEq α] [DecidableEq β]
    (oldOf : (Fin 3 → Bool) → α) (newOf : (Fin 3 → Bool) → β) (R₀ : α)
    (σ₁ σ₂ : Fin 3 → Bool) (y : β)
    (h1old : oldOf σ₁ = R₀) (h2old : oldOf σ₂ ≠ R₀)
    (h1new : newOf σ₁ = y) (h2new : newOf σ₂ = y)
    (hA : ((Finset.univ.filter fun σ ↦ oldOf σ = R₀).image newOf).card ≤ 2)
    (hB : (((Finset.univ.image oldOf).erase R₀).biUnion fun R ↦
      (Finset.univ.filter fun σ ↦ oldOf σ = R).image newOf).card ≤ 4) :
    (Finset.univ.image newOf).card ≤ 5 := by
  rw [image_eq_union_erase_biUnion oldOf newOf R₀]
  refine card_union_le_five_of_inter_nonempty (x := y) ?_ ?_ hA hB
  · simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨σ₁, h1old, h1new⟩
  · simp only [Finset.mem_biUnion, Finset.mem_erase, Finset.mem_image, Finset.mem_filter,
      Finset.mem_univ, true_and]
    exact ⟨oldOf σ₂, ⟨h2old, σ₂, rfl⟩, σ₂, rfl, h2new⟩

private lemma card_case3_two_cutBoxes_notch {B D_max : ℕ} [DecidableEq (GenIntRect 3)]
    (d : OrbitSurgeryData B D_max) (u : Fin 3 → ℤ)
    {v₁ : Fin 3 → ℤ} (htr : d.isTr v₁) (hv2_eq : v₁ 2 = u 2) (sz_sec : Bool)
    (herase_card : (((Finset.univ.image fun σ : Fin 3 → Bool ↦
      d.piece (cornerCell u σ)).erase (partner d v₁ sz_sec)).biUnion fun R ↦
        (Finset.univ.filter fun σ : Fin 3 → Bool ↦ d.piece (cornerCell u σ) = R).image
          fun σ ↦ surgeryPiece d (cornerCell u σ)).card ≤ 4)
    (hcard_sec : ((Finset.univ.filter fun σ : Fin 3 → Bool ↦
      d.piece (cornerCell u σ) = partner d v₁ sz_sec).image
        fun σ ↦ surgeryPiece d (cornerCell u σ)).card ≤ 2)
    (hex_n : ∃ σ : Fin 3 → Bool, d.piece (cornerCell u σ) = partner d v₁ sz_sec ∧
      ∃ v ∈ partnersOf d (partner d v₁ sz_sec) true ∪
        partnersOf d (partner d v₁ sz_sec) false,
        cornerCell u σ ∈ (notchBox d v).toSet) :
    (Finset.univ.image fun σ : Fin 3 → Bool ↦ surgeryPiece d (cornerCell u σ)).card ≤ 5 := by
  obtain ⟨σn, hσn_eq, vn, hvnP, hmem_n⟩ := hex_n
  have htrn : d.isTr vn := (Finset.mem_union.mp hvnP).elim
    (fun h ↦ ((mem_partnersOf_iff d).mp h).1) (fun h ↦ ((mem_partnersOf_iff d).mp h).1)
  have hσn2 : σn 2 = sz_sec := partner_z_eq_of_mem_corner d htr hv2_eq hσn_eq
  have hvn_z : vn 2 = u 2 := partner_partner_z_eq d htr hv2_eq sz_sec hσn2 hvnP hmem_n
  let σn' := Function.update σn 2 (!σn 2)
  have hmem_n' : cornerCell u σn' ∈ (notchBox d vn).toSet :=
    notchBox_mem_flip_z d htrn hvn_z hmem_n
  have hne_sec : d.piece (cornerCell u σn') ≠ partner d v₁ sz_sec := fun heq ↦ by
    have h1 := partner_z_eq_of_mem_corner d htr hv2_eq heq
    simp only [σn', Function.update_self, hσn2] at h1
    cases sz_sec <;> simp at h1
  exact card_image_le_five_of_shared (fun σ ↦ d.piece (cornerCell u σ))
    (fun σ ↦ surgeryPiece d (cornerCell u σ)) (partner d v₁ sz_sec) σn σn' (notchBox d vn)
    hσn_eq hne_sec (surgeryPiece_eq_notchBox d htrn hmem_n)
    (surgeryPiece_eq_notchBox d htrn hmem_n') hcard_sec herase_card

private lemma card_case3_two_cutBoxes_no_notch {B D_max : ℕ} [DecidableEq (GenIntRect 3)]
    (d : OrbitSurgeryData B D_max) (u : Fin 3 → ℤ)
    {p : Fin 3} (hp2 : p ≠ 2) {σp : Fin 3 → Bool}
    (hσp : d.piece (cornerCell u (Function.update σp p true)) ≠
      d.piece (cornerCell u (Function.update σp p false)))
    (hq : ∀ σ, d.piece (cornerCell u (Function.update σ (otherHoriz p) true)) =
      d.piece (cornerCell u (Function.update σ (otherHoriz p) false)))
    {v₁ : Fin 3 → ℤ} (htr : d.isTr v₁) (hv2_eq : v₁ 2 = u 2) (sz_sec : Bool)
    (hsz_def : sz_sec = decide (otherHoriz p = 0))
    (herase_card : (((Finset.univ.image fun σ : Fin 3 → Bool ↦
      d.piece (cornerCell u σ)).erase (partner d v₁ sz_sec)).biUnion fun R ↦
        (Finset.univ.filter fun σ : Fin 3 → Bool ↦ d.piece (cornerCell u σ) = R).image
          fun σ ↦ surgeryPiece d (cornerCell u σ)).card ≤ 4)
    (hno_n : ∀ σ : Fin 3 → Bool, d.piece (cornerCell u σ) = partner d v₁ sz_sec →
      ∀ v ∈ partnersOf d (partner d v₁ sz_sec) true ∪
        partnersOf d (partner d v₁ sz_sec) false,
        cornerCell u σ ∉ (notchBox d v).toSet) :
    (Finset.univ.image fun σ : Fin 3 → Bool ↦ surgeryPiece d (cornerCell u σ)).card ≤ 5 := by
  set q := otherHoriz p
  have hq2 : q ≠ 2 := otherHoriz_ne_two p; have hqp : q ≠ p := otherHoriz_ne_self hp2
  let oldOf : (Fin 3 → Bool) → GenIntRect 3 := fun σ ↦ d.piece (cornerCell u σ)
  let newOf : (Fin 3 → Bool) → GenIntRect 3 := fun σ ↦ surgeryPiece d (cornerCell u σ)
  let OldBoxes := Finset.univ.image oldOf
  let imOf (R : GenIntRect 3) := (Finset.univ.filter fun σ ↦ oldOf σ = R).image newOf
  let R_sec := partner d v₁ sz_sec
  have hsec_le1 : (imOf R_sec).card ≤ 1 := by
    refine Finset.card_le_one.mpr ?_
    rintro Q₁ hQ₁ Q₂ hQ₂
    obtain ⟨τ₁, hτ₁F, rfl⟩ := Finset.mem_image.mp hQ₁
    obtain ⟨τ₂, hτ₂F, rfl⟩ := Finset.mem_image.mp hQ₂
    have hτ₁ : oldOf τ₁ = R_sec := (Finset.mem_filter.mp hτ₁F).2
    have hτ₂ : oldOf τ₂ = R_sec := (Finset.mem_filter.mp hτ₂F).2
    have hτ₁2 : τ₁ 2 = sz_sec := partner_z_eq_of_mem_corner d htr hv2_eq hτ₁
    have hτ₂2 : τ₂ 2 = sz_sec := partner_z_eq_of_mem_corner d htr hv2_eq hτ₂
    have hsame_2 : τ₁ 2 = τ₂ 2 := hτ₁2.trans hτ₂2.symm
    have hreg_ne : ∀ A, regimeAt d R_sec (cornerCell u τ₂ 2) ≠ some (A, q) := by
      intro A hreg
      have hδ1 := (d.delta_bounds v₁ htr).1
      rw [regimeAt_eq_some_iff] at hreg
      by_cases hsz : sz_sec = true
      · have hvA : v₁ ∈ actBotOf d R_sec (cornerCell u τ₂ 2) := (mem_actBotOf_iff d).mpr
          ⟨(mem_partnersOf_iff d).mpr ⟨htr, by simp [R_sec, hsz]⟩, by
            simp [cornerCell_apply, hτ₂2, hsz, hv2_eq]; omega⟩
        have hnoT : ¬ (actTopOf d R_sec (cornerCell u τ₂ 2)).Nonempty := fun hT ↦
          actBot_actTop_not_both d (partner_spec d htr sz_sec).1 ⟨⟨v₁, hvA⟩, hT⟩
        rcases hreg with ⟨_, _, hq1⟩ | ⟨_, hT, _⟩
        · have hq0 : q = 0 := by simpa [q, hsz_def] using hsz
          rw [hq0] at hq1
          exact absurd hq1 (by decide)
        · exact hnoT hT
      · have hszf : sz_sec = false := Bool.eq_false_iff.mpr hsz
        have hvA : v₁ ∈ actTopOf d R_sec (cornerCell u τ₂ 2) := (mem_actTopOf_iff d).mpr
          ⟨(mem_partnersOf_iff d).mpr ⟨htr, by simp [R_sec, hszf]⟩, by
            simp [cornerCell_apply, hτ₂2, hszf, hv2_eq]; omega⟩
        have hnoB : ¬ (actBotOf d R_sec (cornerCell u τ₂ 2)).Nonempty := fun hB ↦
          actBot_actTop_not_both d (partner_spec d htr sz_sec).1 ⟨hB, ⟨v₁, hvA⟩⟩
        rcases hreg with ⟨hB, _⟩ | ⟨_, _, _, hq1⟩
        · exact hnoB hB
        · have hq0 : q ≠ 0 := by simpa [q, hsz_def] using hsz
          exact hq0 hq1
    have hflip_q : ∀ τ : Fin 3 → Bool, oldOf τ = R_sec →
        newOf (Function.update τ q false) = newOf (Function.update τ q true) := fun τ hτ ↦ by
      have hsame : oldOf (Function.update τ q false) = oldOf (Function.update τ q true) :=
        (hq τ).symm
      have hRt : oldOf (Function.update τ q true) = R_sec := by
        cases h : τ q
        · rw [← hsame, show Function.update τ q false = τ from by simp [h]]; exact hτ
        · rw [show Function.update τ q true = τ from by simp [h]]; exact hτ
      have hRf : oldOf (Function.update τ q false) = R_sec := hsame.trans hRt
      have hτ2' : τ 2 = sz_sec := partner_z_eq_of_mem_corner d htr hv2_eq hτ
      have h2z : cornerCell u (Function.update τ q true) 2 = cornerCell u τ₂ 2 := by
        simp [cornerCell_apply, Function.update_of_ne hq2.symm, hτ2', hτ₂2]
      have hRt' : d.piece (cornerCell u (Function.update τ q true)) = partner d v₁ sz_sec := hRt
      exact surgeryPiece_eq_of_not_in_notch_sec d hq2 hsame
        (fun v hv ↦ hno_n _ hRf v (by rwa [← hRt']))
        (fun v hv ↦ hno_n _ hRt v (by rwa [← hRt']))
        (fun A hreg ↦ hreg_ne A (by rwa [← hRt, ← h2z]))
    have hmid : oldOf (Function.update τ₁ q (τ₂ q)) = R_sec :=
      (oldOf_update_eq oldOf q hq τ₁ (τ₂ q)).trans hτ₁
    have hstep1 : newOf τ₁ = newOf (Function.update τ₁ q (τ₂ q)) := by
      cases h1 : τ₁ q <;> cases h2' : τ₂ q
      · rw [show Function.update τ₁ q false = τ₁ from by simp [h1]]
      · calc newOf τ₁ = newOf (Function.update τ₁ q false) := by
              rw [show Function.update τ₁ q false = τ₁ from by simp [h1]]
          _ = newOf (Function.update τ₁ q true) := hflip_q τ₁ hτ₁
      · calc newOf τ₁ = newOf (Function.update τ₁ q true) := by
              rw [show Function.update τ₁ q true = τ₁ from by simp [h1]]
          _ = newOf (Function.update τ₁ q false) := (hflip_q τ₁ hτ₁).symm
      · rw [show Function.update τ₁ q true = τ₁ from by simp [h1]]
    have hstep2 : newOf (Function.update τ₁ q (τ₂ q)) = newOf τ₂ := by
      by_cases heqp : τ₁ p = τ₂ p
      · congr 2; ext c; rcases fin3_cases_horiz hp2 c with hc | hc | hc
        · rw [hc]; simp [Function.update_of_ne hqp.symm, heqp]
        · rw [hc]; simp [q]
        · rw [hc]; simp [Function.update_of_ne hq2.symm, hsame_2]
      · have hf : Function.update τ₂ p false =
            if τ₂ p then Function.update τ₁ q (τ₂ q) else τ₂ := funext fun c ↦ by
          rcases fin3_cases_horiz hp2 c with hc | hc | hc
          · rw [hc]
            cases h1 : τ₁ p <;> cases h2' : τ₂ p
            · exact absurd (h1.trans h2'.symm) heqp
            · simp [Function.update_of_ne hqp.symm, h1]
            · simp [h2']
            · exact absurd (h1.trans h2'.symm) heqp
          · rw [hc]; split_ifs <;> simp [q, Function.update_of_ne hqp]
          · rw [hc]; split_ifs <;> simp [Function.update_of_ne hp2.symm,
              Function.update_of_ne hq2.symm, hsame_2]
        have ht : Function.update τ₂ p true =
            if τ₂ p then τ₂ else Function.update τ₁ q (τ₂ q) := funext fun c ↦ by
          rcases fin3_cases_horiz hp2 c with hc | hc | hc
          · rw [hc]
            cases h1 : τ₁ p <;> cases h2' : τ₂ p
            · exact absurd (h1.trans h2'.symm) heqp
            · simp [h2']
            · simp [Function.update_of_ne hqp.symm, h1]
            · exact absurd (h1.trans h2'.symm) heqp
          · rw [hc]; split_ifs <;> simp [q, Function.update_of_ne hqp]
          · rw [hc]; split_ifs <;> simp [Function.update_of_ne hp2.symm,
              Function.update_of_ne hq2.symm, hsame_2]
        have hsp := surgeryPiece_eq_of_not_hasCutAt d (c := p) (σ := τ₂)
          (by
            rw [hf, ht]; split_ifs
            · exact hmid.trans hτ₂.symm
            · exact hτ₂.trans hmid.symm)
          (not_hasCutAt_of_oldFace d u p hσp)
        change newOf (Function.update τ₂ p false) = newOf (Function.update τ₂ p true) at hsp
        rw [hf, ht] at hsp; split_ifs at hsp <;> [exact hsp; exact hsp.symm]
    exact hstep1.trans hstep2
  have hsplitU : Finset.univ.image newOf = imOf R_sec ∪ (OldBoxes.erase R_sec).biUnion imOf :=
    image_eq_union_erase_biUnion oldOf newOf R_sec
  have hun := Finset.card_union_le (imOf R_sec) ((OldBoxes.erase R_sec).biUnion imOf)
  have herase_card' : ((OldBoxes.erase R_sec).biUnion imOf).card ≤ 4 := herase_card
  calc (Finset.univ.image newOf).card
      = (imOf R_sec ∪ (OldBoxes.erase R_sec).biUnion imOf).card := congr_arg Finset.card hsplitU
    _ ≤ 5 := by omega

private lemma card_case3_two_cutBoxes {B D_max : ℕ} (d : OrbitSurgeryData B D_max) (u : Fin 3 → ℤ)
    {p : Fin 3} (hp2 : p ≠ 2) {σp σ₂ : Fin 3 → Bool}
    (hσp : d.piece (cornerCell u (Function.update σp p true)) ≠
      d.piece (cornerCell u (Function.update σp p false)))
    (hq : ∀ σ, d.piece (cornerCell u (Function.update σ (otherHoriz p) true)) =
      d.piece (cornerCell u (Function.update σ (otherHoriz p) false)))
    (hσ₂ : d.piece (cornerCell u (Function.update σ₂ 2 true)) ≠
      d.piece (cornerCell u (Function.update σ₂ 2 false)))
    {R₁ R₂ : GenIntRect 3}
    (hR₁O : R₁ ∈ Finset.univ.image fun σ : Fin 3 → Bool ↦ d.piece (cornerCell u σ))
    (hR₂O : R₂ ∈ Finset.univ.image fun σ : Fin 3 → Bool ↦ d.piece (cornerCell u σ))
    (hRne : R₁ ≠ R₂)
    (hc₁ : HasCutAt d R₁ u (otherHoriz p)) (hc₂ : HasCutAt d R₂ u (otherHoriz p)) :
    (by classical exact (Finset.univ.image fun σ : Fin 3 → Bool ↦
      surgeryPiece d (cornerCell u σ)).card) ≤ 5 := by
  classical
  set q := otherHoriz p
  let oldOf : (Fin 3 → Bool) → GenIntRect 3 := fun σ ↦ d.piece (cornerCell u σ)
  let newOf : (Fin 3 → Bool) → GenIntRect 3 := fun σ ↦ surgeryPiece d (cornerCell u σ)
  let OldBoxes := Finset.univ.image oldOf
  let imOf (R : GenIntRect 3) := (Finset.univ.filter fun σ ↦ oldOf σ = R).image newOf
  have hOld4 : OldBoxes.card ≤ 4 :=
    card_image_fin3_bool_le_four_of_indep oldOf q fun σ ↦
      (oldOf_update_eq oldOf q hq σ true).trans (oldOf_update_eq oldOf q hq σ false).symm
  have him_le1 : ∀ R ∈ OldBoxes, ¬ HasCutAt d R u q → (imOf R).card ≤ 1 := fun R hR hnc ↦
    card_imOf_le_one_of_case3 d u hp2 hσp hσ₂ hR hnc
  have him_le2 : ∀ R ∈ OldBoxes, (imOf R).card ≤ 2 := fun R hR ↦
    card_imOf_le_two_of_case3 d u hp2 hσp hσ₂ hR
  let CutBoxes := OldBoxes.filter fun R ↦ HasCutAt d R u q
  change R₁ ∈ OldBoxes at hR₁O; change R₂ ∈ OldBoxes at hR₂O
  obtain ⟨σ₁, _, hσ₁_eq⟩ := Finset.mem_image.mp hR₁O
  obtain ⟨σ₂, _, hσ₂_eq⟩ := Finset.mem_image.mp hR₂O
  rcases (hasCutAt_iff d _ _ _).mp hc₁ with ⟨_, _, v₁, hv₁, s₁, hu₁⟩
  rcases (hasCutAt_iff d _ _ _).mp hc₂ with ⟨_, _, v₂, hv₂, s₂, hu₂⟩
  obtain ⟨sz₁, hvp1⟩ : ∃ sz, v₁ ∈ partnersOf d R₁ sz :=
    (Finset.mem_union.mp hv₁).elim (fun h ↦ ⟨true, h⟩) (fun h ↦ ⟨false, h⟩)
  obtain ⟨sz₂, hvp2⟩ : ∃ sz, v₂ ∈ partnersOf d R₂ sz :=
    (Finset.mem_union.mp hv₂).elim (fun h ↦ ⟨true, h⟩) (fun h ↦ ⟨false, h⟩)
  have hveq : v₁ = v₂ := unique_partner_cutAt d u q (hσ₁_eq.symm ▸ hvp1)
    (hσ₂_eq.symm ▸ hvp2) hu₁ hu₂
  subst hveq
  obtain ⟨htr, hp1⟩ := (mem_partnersOf_iff d).mp hvp1
  obtain ⟨_, hp2'⟩ := (mem_partnersOf_iff d).mp hvp2
  have hCutSub : CutBoxes ⊆ {R₁, R₂} := fun R hRC ↦ by
    obtain ⟨hRO, hc'⟩ := Finset.mem_filter.mp hRC
    rcases (hasCutAt_iff d _ _ _).mp hc' with ⟨_, _, v', hv', s', hu'⟩
    obtain ⟨σ', _, hσ'_eq⟩ := Finset.mem_image.mp hRO
    obtain ⟨sz', hvp'⟩ : ∃ sz, v' ∈ partnersOf d R sz :=
      (Finset.mem_union.mp hv').elim (fun h ↦ ⟨true, h⟩) (fun h ↦ ⟨false, h⟩)
    have hv'eq : v' = v₁ := unique_partner_cutAt d u q (hσ'_eq.symm ▸ hvp')
      (hσ₁_eq.symm ▸ hvp1) hu' hu₁
    subst hv'eq
    have hp' := ((mem_partnersOf_iff d).mp hvp').2
    have hszne : sz₁ ≠ sz₂ := fun e ↦ hRne (hp1.symm.trans (e ▸ hp2'))
    simp only [Finset.mem_insert, Finset.mem_singleton]
    cases sz₁ <;> cases sz₂ <;> cases sz' <;> simp_all
  have hszne : sz₁ ≠ sz₂ := fun e ↦ hRne (hp1.symm.trans (e ▸ hp2'))
  have hv2_eq : v₁ 2 = u 2 := by
    have hps1 := (partner_spec d htr sz₁).2.1; rw [hp1] at hps1
    have hps2 := (partner_spec d htr sz₂).2.1; rw [hp2'] at hps2
    have hm1 : cornerCell u σ₁ ∈ R₁.toSet := hσ₁_eq ▸ (d.hpiece (cornerCell u σ₁)).2
    have hm2 : cornerCell u σ₂ ∈ R₂.toSet := hσ₂_eq ▸ (d.hpiece (cornerCell u σ₂)).2
    have h1z := hm1 2; have h2z := hm2 2
    simp only [cornerCell_apply] at h1z h2z
    cases sz₁ <;> cases sz₂ <;> cases h1 : σ₁ 2 <;> cases h2 : σ₂ 2 <;>
      simp only [h1, h2, Bool.false_eq_true, ↓reduceIte] at hszne hps1 hps2 h1z h2z <;>
      first | exact absurd rfl hszne | omega
  let sz_sec : Bool := decide (q = 0)
  let R_sec := partner d v₁ sz_sec; let R_pri := partner d v₁ (!sz_sec)
  have hset_eq : ({R₁, R₂} : Finset (GenIntRect 3)) = {R_sec, R_pri} := by
    ext R; simp only [Finset.mem_insert, Finset.mem_singleton, R_sec, R_pri]
    rw [← hp1, ← hp2']
    cases sz₁ <;> cases sz₂ <;> cases sz_sec <;> simp_all [or_comm]
  have hsec_in : R_sec ∈ OldBoxes := by
    have : R_sec ∈ ({R₁, R₂} : Finset _) := by rw [hset_eq]; simp
    rcases Finset.mem_insert.mp this with rfl | h
    · exact hR₁O
    · rw [Finset.mem_singleton.mp h]; exact hR₂O
  have herase_card : ((OldBoxes.erase R_sec).biUnion imOf).card ≤ 4 := by
    refine Finset.card_biUnion_le.trans ?_
    have hle : ∀ R ∈ OldBoxes.erase R_sec,
        (imOf R).card ≤ if R = R_pri then 2 else 1 := fun R hR ↦ by
      obtain ⟨hne, hRO⟩ := Finset.mem_erase.mp hR
      split_ifs with hP
      · exact him_le2 R hRO
      · refine him_le1 R hRO fun hc ↦ ?_
        have hmem : R ∈ ({R_sec, R_pri} : Finset _) := by
          rw [← hset_eq]; exact hCutSub (Finset.mem_filter.mpr ⟨hRO, hc⟩)
        rcases Finset.mem_insert.mp hmem with rfl | h'
        · exact hne rfl
        · exact hP (Finset.mem_singleton.mp h')
    calc ∑ R ∈ OldBoxes.erase R_sec, (imOf R).card
        ≤ ∑ R ∈ OldBoxes.erase R_sec, (if R = R_pri then 2 else 1) := Finset.sum_le_sum hle
      _ ≤ ∑ R ∈ OldBoxes.erase R_sec, (1 + if R = R_pri then 1 else 0) :=
          Finset.sum_le_sum fun R _ ↦ by split_ifs <;> omega
      _ = (OldBoxes.erase R_sec).card +
          ∑ R ∈ OldBoxes.erase R_sec, (if R = R_pri then 1 else 0) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one]
      _ ≤ 3 + 1 := by
          have h1 : (OldBoxes.erase R_sec).card ≤ 3 := by
            rw [Finset.card_erase_of_mem hsec_in]; omega
          have h2' : ∑ R ∈ OldBoxes.erase R_sec, (if R = R_pri then 1 else 0) ≤ 1 := by
            rw [Finset.sum_ite_eq']; split_ifs <;> omega
          omega
  by_cases hex_n : ∃ σ : Fin 3 → Bool, oldOf σ = R_sec ∧
      ∃ v ∈ partnersOf d R_sec true ∪ partnersOf d R_sec false,
        cornerCell u σ ∈ (notchBox d v).toSet
  · exact card_case3_two_cutBoxes_notch d u htr hv2_eq sz_sec herase_card (him_le2 R_sec hsec_in)
      hex_n
  · push Not at hex_n
    exact card_case3_two_cutBoxes_no_notch d u hp2 hσp hq htr hv2_eq sz_sec rfl herase_card hex_n

private lemma card_case3 {B D_max : ℕ} (d : OrbitSurgeryData B D_max) (u : Fin 3 → ℤ)
    {p : Fin 3} (hp2 : p ≠ 2)
    (hp : ∃ σ, d.piece (cornerCell u (Function.update σ p true)) ≠
      d.piece (cornerCell u (Function.update σ p false)))
    (hq : ∀ σ, d.piece (cornerCell u (Function.update σ (otherHoriz p) true)) =
      d.piece (cornerCell u (Function.update σ (otherHoriz p) false)))
    (h2 : ∃ σ, d.piece (cornerCell u (Function.update σ 2 true)) ≠
      d.piece (cornerCell u (Function.update σ 2 false))) :
    (by classical exact (Finset.univ.image fun σ : Fin 3 → Bool ↦
      surgeryPiece d (cornerCell u σ)).card) ≤ 5 := by
  classical
  set q := otherHoriz p
  obtain ⟨σp, hσp⟩ := hp; obtain ⟨σ₂, hσ₂⟩ := h2
  let oldOf : (Fin 3 → Bool) → GenIntRect 3 := fun σ ↦ d.piece (cornerCell u σ)
  let newOf : (Fin 3 → Bool) → GenIntRect 3 := fun σ ↦ surgeryPiece d (cornerCell u σ)
  let OldBoxes := Finset.univ.image oldOf
  let imOf (R : GenIntRect 3) := (Finset.univ.filter fun σ ↦ oldOf σ = R).image newOf
  have hOld4 : OldBoxes.card ≤ 4 :=
    card_image_fin3_bool_le_four_of_indep oldOf q fun σ ↦
      (oldOf_update_eq oldOf q hq σ true).trans (oldOf_update_eq oldOf q hq σ false).symm
  have him_le1 : ∀ R ∈ OldBoxes, ¬ HasCutAt d R u q → (imOf R).card ≤ 1 := fun R hR hnc ↦
    card_imOf_le_one_of_case3 d u hp2 hσp hσ₂ hR hnc
  have him_le2 : ∀ R ∈ OldBoxes, (imOf R).card ≤ 2 := fun R hR ↦
    card_imOf_le_two_of_case3 d u hp2 hσp hσ₂ hR
  let CutBoxes := OldBoxes.filter fun R ↦ HasCutAt d R u q
  by_cases hC1 : CutBoxes.card ≤ 1
  · have hsum : (Finset.univ.image newOf).card ≤ ∑ R ∈ OldBoxes, (imOf R).card :=
      card_image_newOf_le_sum oldOf newOf
    have hsplit := (Finset.sum_filter_add_sum_filter_not OldBoxes (fun R ↦ HasCutAt d R u q)
      (fun R ↦ (imOf R).card)).symm
    have h1 : ∑ R ∈ OldBoxes with HasCutAt d R u q, (imOf R).card ≤ 2 * CutBoxes.card := by
      calc ∑ R ∈ CutBoxes, (imOf R).card ≤ ∑ _R ∈ CutBoxes, 2 :=
            Finset.sum_le_sum fun R hR ↦ him_le2 R (Finset.mem_filter.mp hR).1
        _ = 2 * CutBoxes.card := by simp [mul_comm]
    have h2' : ∑ R ∈ OldBoxes with ¬ HasCutAt d R u q, (imOf R).card ≤
        (OldBoxes.filter fun R ↦ ¬ HasCutAt d R u q).card := by
      calc ∑ R ∈ OldBoxes with ¬ HasCutAt d R u q, (imOf R).card
          ≤ ∑ R ∈ OldBoxes with ¬ HasCutAt d R u q, 1 :=
            Finset.sum_le_sum fun R hR ↦ him_le1 R (Finset.mem_filter.mp hR).1
              (Finset.mem_filter.mp hR).2
        _ = (OldBoxes.filter fun R ↦ ¬ HasCutAt d R u q).card := by simp
    have hcs : CutBoxes.card + (OldBoxes.filter fun R ↦ ¬ HasCutAt d R u q).card =
        OldBoxes.card := by
      have hu : CutBoxes ∪ (OldBoxes.filter fun R ↦ ¬ HasCutAt d R u q) = OldBoxes := by
        ext R; simp only [CutBoxes, Finset.mem_union, Finset.mem_filter]
        refine ⟨fun h ↦ h.elim (fun h' ↦ h'.1) (fun h' ↦ h'.1), fun h ↦ ?_⟩
        by_cases hc : HasCutAt d R u q
        · exact Or.inl ⟨h, hc⟩
        · exact Or.inr ⟨h, hc⟩
      have hd : Disjoint CutBoxes (OldBoxes.filter fun R ↦ ¬ HasCutAt d R u q) :=
        Finset.disjoint_left.mpr fun R h1 h2 ↦ by
          have h1' := (Finset.mem_filter.mp h1).2
          have h2' := (Finset.mem_filter.mp h2).2
          exact h2' h1'
      have hcard_eq := congr_arg Finset.card hu
      rwa [Finset.card_union_of_disjoint hd] at hcard_eq
    calc (Finset.univ.image newOf).card
        ≤ ∑ R ∈ OldBoxes, (imOf R).card := hsum
      _ = (∑ R ∈ OldBoxes with HasCutAt d R u q, (imOf R).card) +
          (∑ R ∈ OldBoxes with ¬ HasCutAt d R u q, (imOf R).card) := hsplit
      _ ≤ 2 * CutBoxes.card + (OldBoxes.filter fun R ↦ ¬ HasCutAt d R u q).card :=
          Nat.add_le_add h1 h2'
      _ = CutBoxes.card + OldBoxes.card := by linarith
      _ ≤ 1 + 4 := Nat.add_le_add hC1 hOld4
      _ = 5 := rfl
  · push Not at hC1
    obtain ⟨R₁, hR₁C, R₂, hR₂C, hRne⟩ := Finset.one_lt_card.mp hC1
    obtain ⟨hR₁O, hc₁⟩ := Finset.mem_filter.mp hR₁C
    obtain ⟨hR₂O, hc₂⟩ := Finset.mem_filter.mp hR₂C
    exact card_case3_two_cutBoxes d u hp2 hσp hq hσ₂ hR₁O hR₂O hRne hc₁ hc₂

private lemma card_case4 {B D_max : ℕ} (d : OrbitSurgeryData B D_max) (u : Fin 3 → ℤ)
    {p : Fin 3} (hp2 : p ≠ 2)
    (hp : ∃ σ, d.piece (cornerCell u (Function.update σ p true)) ≠
      d.piece (cornerCell u (Function.update σ p false)))
    (hq : ∀ σ, d.piece (cornerCell u (Function.update σ (otherHoriz p) true)) =
      d.piece (cornerCell u (Function.update σ (otherHoriz p) false)))
    (h2 : ∀ σ, d.piece (cornerCell u (Function.update σ 2 true)) =
      d.piece (cornerCell u (Function.update σ 2 false))) :
    (by classical exact (Finset.univ.image fun σ : Fin 3 → Bool ↦
      surgeryPiece d (cornerCell u σ)).card) ≤ 5 := by
  classical
  set q := otherHoriz p
  have hq2 : q ≠ 2 := otherHoriz_ne_two p; have hqp : q ≠ p := otherHoriz_ne_self hp2
  obtain ⟨σp, hσp⟩ := hp
  let oldOf : (Fin 3 → Bool) → GenIntRect 3 := fun σ ↦ d.piece (cornerCell u σ)
  let newOf : (Fin 3 → Bool) → GenIntRect 3 := fun σ ↦ surgeryPiece d (cornerCell u σ)
  change (Finset.univ.image newOf).card ≤ 5
  let σf : Fin 3 → Bool := fun c ↦ if c = p then false else true
  let σt : Fin 3 → Bool := fun c ↦ if c = p then true else true
  set Rf := oldOf σf; set Rt := oldOf σt
  have hind : ∀ σ : Fin 3 → Bool, oldOf σ = if σ p then Rt else Rf := fun σ ↦ by
    have heq : Function.update (Function.update σ q true) 2 true =
        if σ p then σt else σf := funext fun c ↦ by
      rcases fin3_cases_horiz hp2 c with hcp | hcq | hc2
      · rw [hcp]; cases h : σ p <;>
          simp [σt, σf, h, Function.update_of_ne hp2, Function.update_of_ne hqp.symm]
      · rw [hcq]; split_ifs <;> simp [σt, σf, hqp, q, Function.update_of_ne hq2]
      · rw [hc2]; split_ifs <;> simp [σt, σf, hp2.symm]
    have h1 := (oldOf_update_eq oldOf 2 h2 (Function.update σ q true) true).trans
      (oldOf_update_eq oldOf q hq σ true)
    rw [heq] at h1; split_ifs at h1 ⊢ <;> exact h1.symm
  have hRf_up : Rf.upper p + 1 = u p := by
    have hne : Rf ≠ Rt := fun heq ↦ by
      have h1 := hind (Function.update σp p true); have h2' := hind (Function.update σp p false)
      simp only [Function.update_self, ↓reduceIte, Bool.false_eq_true] at h1 h2'
      exact hσp (h1.trans (heq.symm.trans h2'.symm))
    have hmem_f : Rf.lower p ≤ u p - 1 ∧ u p - 1 ≤ Rf.upper p := by
      have := (d.hpiece (cornerCell u σf)).2 p
      simpa only [cornerCell_apply, σf, ↓reduceIte, Bool.false_eq_true] using this
    by_contra hlt
    have hmem_t : cornerCell u σt ∈ Rf.toSet := fun c ↦ by
      by_cases hc : c = p
      · rw [hc]; simp only [cornerCell_apply, σt, ↓reduceIte]; omega
      · have : cornerCell u σt c = cornerCell u σf c := by simp [cornerCell_apply, σt, σf, hc]
        rw [this]; exact (d.hpiece _).2 c
    exact hne (d.piece_eq_of_mem (d.hpiece _).1 hmem_t).symm
  have hRt_lo : Rt.lower p = u p := by
    have hne : Rf ≠ Rt := fun heq ↦ by
      have h1 := hind (Function.update σp p true); have h2' := hind (Function.update σp p false)
      simp only [Function.update_self, ↓reduceIte, Bool.false_eq_true] at h1 h2'
      exact hσp (h1.trans (heq.symm.trans h2'.symm))
    have hmem_t : Rt.lower p ≤ u p ∧ u p ≤ Rt.upper p := by
      have := (d.hpiece (cornerCell u σt)).2 p
      simpa only [cornerCell_apply, σt, ↓reduceIte] using this
    by_contra hgt
    have hmem_f : cornerCell u σf ∈ Rt.toSet := fun c ↦ by
      by_cases hc : c = p
      · rw [hc]; simp only [cornerCell_apply, σf, ↓reduceIte, Bool.false_eq_true]; omega
      · have : cornerCell u σf c = cornerCell u σt c := by simp [cornerCell_apply, σt, σf, hc]
        rw [this]; exact (d.hpiece _).2 c
    exact hne (d.piece_eq_of_mem (d.hpiece _).1 hmem_f)
  have hnot_both : ∀ c : Fin 3, ¬ (HasCutAt d Rf u c ∧ HasCutAt d Rt u c) := by
    rintro c ⟨hc1, hc2⟩
    rcases (hasCutAt_iff d _ _ _).mp hc1 with ⟨_, _, v₁, hv₁, s₁, hu₁⟩
    rcases (hasCutAt_iff d _ _ _).mp hc2 with ⟨_, _, v₂, hv₂, s₂, hu₂⟩
    obtain ⟨sz₁, hvp1⟩ : ∃ sz, v₁ ∈ partnersOf d Rf sz :=
      (Finset.mem_union.mp hv₁).elim (fun h ↦ ⟨true, h⟩) (fun h ↦ ⟨false, h⟩)
    obtain ⟨sz₂, hvp2⟩ : ∃ sz, v₂ ∈ partnersOf d Rt sz :=
      (Finset.mem_union.mp hv₂).elim (fun h ↦ ⟨true, h⟩) (fun h ↦ ⟨false, h⟩)
    have hveq : v₁ = v₂ := unique_partner_cutAt d u c hvp1 hvp2 hu₁ hu₂
    subst hveq
    obtain ⟨htr, hp1⟩ := (mem_partnersOf_iff d).mp hvp1
    obtain ⟨_, hp2'⟩ := (mem_partnersOf_iff d).mp hvp2
    have hps1 := partner_spec d htr sz₁; rw [hp1] at hps1
    have hps2 := partner_spec d htr sz₂; rw [hp2'] at hps2
    have hc1 : d.trAxis v₁ ≠ 2 := (troublesomeGeom_def _ _ _ _ ▸ d.tr_geom v₁ htr).1
    have hRf_le := Rf.le p; have hRt_le := Rt.le p
    rcases fin3_cases_horiz hc1 p with hax | hax | hax
    · rw [hax] at hRf_up hRt_lo hRf_le hRt_le; omega
    · have h1 := hps1.2.2.1; have h2' := hps2.2.2.1; rw [← hax] at h1 h2'
      cases hs : d.trSide v₁ <;> simp only [hs, Bool.false_eq_true, ↓reduceIte] at h1 h2' <;> omega
    · exact absurd hax hp2
  let imOf (R : GenIntRect 3) := (Finset.univ.filter fun σ ↦ oldOf σ = R).image newOf
  have hunion : Finset.univ.image newOf ⊆ imOf Rf ∪ imOf Rt := fun Q hQ ↦ by
    obtain ⟨σ, _, rfl⟩ := Finset.mem_image.mp hQ
    have h := hind σ; split_ifs at h
    · exact Finset.mem_union_right _ (Finset.mem_image.mpr
        ⟨σ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩, rfl⟩)
    · exact Finset.mem_union_left _ (Finset.mem_image.mpr
        ⟨σ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩, rfl⟩)
  have hbound : ∀ (σ : Fin 3 → Bool) (b_q b_2 : Bool),
      (b_q = false → ¬ HasCutAt d (oldOf σ) u q) →
      (b_2 = false → ¬ HasCutAt d (oldOf σ) u 2) →
      (imOf (oldOf σ)).card ≤ 2 ^ ((if b_q then 1 else 0) + if b_2 then 1 else 0) := by
    intro σ b_q b_2 hnq hn2
    let S : Finset (Fin 3) := (if b_q then {q} else ∅) ∪ (if b_2 then {2} else ∅)
    have hScard : S.card ≤ (if b_q then 1 else 0) + if b_2 then 1 else 0 := by
      refine (Finset.card_union_le _ _).trans ?_
      cases b_q <;> cases b_2 <;> simp
    refine (card_imOf_le_pow d u (oldOf σ) S fun c hc ↦ ?_).trans
      (Nat.pow_le_pow_right (by decide) hScard)
    rcases fin3_cases_horiz hp2 c with hcp | hcq | hc2
    · rw [hcp]; exact not_hasCutAt_of_oldFace d u p hσp
    · rw [hcq]; cases hbq : b_q
      · exact hnq hbq
      · exfalso; apply hc
        exact Finset.mem_union_left _ (by simp [hbq, hcq, q])
    · rw [hc2]; cases hb2 : b_2
      · exact hn2 hb2
      · exfalso; apply hc
        exact Finset.mem_union_right _ (by simp [hb2, hc2])
  have hRf_c : (imOf Rf).card ≤ 2 ^ ((if decide (HasCutAt d Rf u q) then 1 else 0) +
      if decide (HasCutAt d Rf u 2) then 1 else 0) :=
    hbound σf _ _ (by intro h; simpa [Rf] using h) (by intro h; simpa [Rf] using h)
  have hRt_c : (imOf Rt).card ≤ 2 ^ ((if decide (HasCutAt d Rt u q) then 1 else 0) +
      if decide (HasCutAt d Rt u 2) then 1 else 0) :=
    hbound σt _ _ (by intro h; simpa [Rt] using h) (by intro h; simpa [Rt] using h)
  have hnbq := hnot_both q; have hnb2 := hnot_both 2
  refine (Finset.card_le_card hunion).trans ((Finset.card_union_le _ _).trans ?_)
  by_cases hfq : HasCutAt d Rf u q <;> by_cases hf2 : HasCutAt d Rf u 2 <;>
    by_cases htq : HasCutAt d Rt u q <;> by_cases ht2 : HasCutAt d Rt u 2 <;>
    simp only [hfq, hf2, htq, ht2, decide_true, decide_false, ↓reduceIte, Bool.false_eq_true]
      at hRf_c hRt_c
  all_goals
    first | (norm_num at hRf_c hRt_c; omega) | (exfalso; exact hnbq ⟨hfq, htq⟩)
          | (exfalso; exact hnb2 ⟨hf2, ht2⟩)

private lemma card_case56 {B D_max : ℕ} (d : OrbitSurgeryData B D_max) (u : Fin 3 → ℤ)
    (h0 : ∀ σ, d.piece (cornerCell u (Function.update σ 0 true)) =
      d.piece (cornerCell u (Function.update σ 0 false)))
    (h1 : ∀ σ, d.piece (cornerCell u (Function.update σ 1 true)) =
      d.piece (cornerCell u (Function.update σ 1 false))) :
    (by classical exact (Finset.univ.image fun σ : Fin 3 → Bool ↦
      surgeryPiece d (cornerCell u σ)).card) ≤ 5 := by
  classical
  let oldOf : (Fin 3 → Bool) → GenIntRect 3 := fun σ ↦ d.piece (cornerCell u σ)
  let newOf : (Fin 3 → Bool) → GenIntRect 3 := fun σ ↦ surgeryPiece d (cornerCell u σ)
  change (Finset.univ.image newOf).card ≤ 5
  let Rbot := oldOf (fun _ ↦ false); let Rtop := oldOf (fun _ ↦ true)
  have hbot_all : ∀ σ : Fin 3 → Bool, σ 2 = false → oldOf σ = Rbot := fun σ hσ ↦ by
    have heq : Function.update (Function.update σ 0 false) 1 false = fun _ ↦ false :=
      funext fun c ↦ by fin_cases c <;> simp [hσ]
    exact ((oldOf_update_eq oldOf 1 h1 (Function.update σ 0 false) false).trans
      (oldOf_update_eq oldOf 0 h0 σ false)).symm.trans (by rw [heq])
  have htop_all : ∀ σ : Fin 3 → Bool, σ 2 = true → oldOf σ = Rtop := fun σ hσ ↦ by
    have heq : Function.update (Function.update σ 0 true) 1 true = fun _ ↦ true :=
      funext fun c ↦ by fin_cases c <;> simp [hσ]
    exact ((oldOf_update_eq oldOf 1 h1 (Function.update σ 0 true) true).trans
      (oldOf_update_eq oldOf 0 h0 σ true)).symm.trans (by rw [heq])
  let Sb := (Finset.univ.filter fun σ : Fin 3 → Bool ↦ σ 2 = false).image newOf
  let St := (Finset.univ.filter fun σ : Fin 3 → Bool ↦ σ 2 = true).image newOf
  have hunion : Finset.univ.image newOf = Sb ∪ St := by
    ext Q; simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_union, Sb, St,
      Finset.mem_filter]
    exact ⟨fun ⟨σ, h⟩ ↦ by cases h2 : σ 2 <;> [exact Or.inl ⟨σ, h2, h⟩; exact Or.inr ⟨σ, h2, h⟩],
      fun h ↦ h.elim (fun ⟨σ, _, e⟩ ↦ ⟨σ, e⟩) (fun ⟨σ, _, e⟩ ↦ ⟨σ, e⟩)⟩
  obtain ⟨hSb3, hSb_ex⟩ := card_image_fixed_z_le_three d u false hbot_all
  obtain ⟨hSt3, hSt_ex⟩ := card_image_fixed_z_le_three d u true htop_all
  change Sb.card ≤ 3 at hSb3; change St.card ≤ 3 at hSt3
  rw [hunion]
  by_cases hboth : Sb.card = 3 ∧ St.card = 3
  · obtain ⟨σb, hσb2, vb, hvbP, hmem_b⟩ := hSb_ex hboth.1
    obtain ⟨σt, hσt2, vt, hvtP, hmem_t⟩ := hSt_ex hboth.2
    have htrb : d.isTr vb := (Finset.mem_union.mp hvbP).elim
      (fun h ↦ ((mem_partnersOf_iff d).mp h).1) (fun h ↦ ((mem_partnersOf_iff d).mp h).1)
    have htrt : d.isTr vt := (Finset.mem_union.mp hvtP).elim
      (fun h ↦ ((mem_partnersOf_iff d).mp h).1) (fun h ↦ ((mem_partnersOf_iff d).mp h).1)
    have hc1b : d.trAxis vb ≠ 2 := (troublesomeGeom_def _ _ _ _ ▸ d.tr_geom vb htrb).1
    have hc1t : d.trAxis vt ≠ 2 := (troublesomeGeom_def _ _ _ _ ▸ d.tr_geom vt htrt).1
    have hδb := d.delta_bounds vb htrb; have hδt := d.delta_bounds vt htrt; have hB := d.hB
    have hmem_bz := hmem_b 2
    rw [notchBox_lower_of_isTr d htrb, notchBox_upper_of_isTr d htrb] at hmem_bz
    simp only [hc1b.symm, ↓reduceIte, cornerCell_apply, hσb2, Bool.false_eq_true] at hmem_bz
    have hmem_tz := hmem_t 2
    rw [notchBox_lower_of_isTr d htrt, notchBox_upper_of_isTr d htrt] at hmem_tz
    simp only [hc1t.symm, ↓reduceIte, cornerCell_apply, hσt2] at hmem_tz
    have hRtop_z : Rtop.lower 2 ≤ u 2 ∧ u 2 ≤ Rtop.upper 2 := by
      have := (d.hpiece (cornerCell u fun _ ↦ true)).2 2
      simpa only [cornerCell_apply, ↓reduceIte] using this
    have hRbot_up : u 2 - 1 ≤ Rbot.upper 2 := by
      have := (d.hpiece (cornerCell u fun _ ↦ false)).2 2
      simp only [cornerCell_apply, Bool.false_eq_true, ↓reduceIte] at this; exact this.2
    have hside_bot : (16 * B + 19 : ℤ) ≤ Rbot.upper 2 - Rbot.lower 2 :=
      d.side_z_ge (d.hpiece (cornerCell u fun _ ↦ false)).1 2
    have hside_top : (16 * B + 19 : ℤ) ≤ Rtop.upper 2 - Rtop.lower 2 :=
      d.side_z_ge (d.hpiece (cornerCell u fun _ ↦ true)).1 2
    have hcut_b_top : u 2 ≤ vb 2 + (d.trDelta vb : ℤ) - 1 → 1 ≤ (Sb ∩ St).card := fun hle ↦ by
      let σb' := Function.update σb 2 true
      have hmem' : cornerCell u σb' ∈ (notchBox d vb).toSet := fun c ↦ by
        by_cases hc2 : c = 2
        · rw [hc2, notchBox_lower_of_isTr d htrb, notchBox_upper_of_isTr d htrb]
          simp only [hc1b.symm, ↓reduceIte, cornerCell_apply, σb', Function.update_self]; omega
        · simpa [cornerCell_apply, σb', Function.update_of_ne hc2] using hmem_b c
      exact Finset.one_le_card.mpr ⟨notchBox d vb, Finset.mem_inter.mpr
        ⟨Finset.mem_image.mpr ⟨σb, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hσb2⟩,
            surgeryPiece_eq_notchBox d htrb hmem_b⟩,
         Finset.mem_image.mpr ⟨σb', Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [σb']⟩,
            surgeryPiece_eq_notchBox d htrb hmem'⟩⟩⟩
    have hcut_t_bot : vt 2 - (d.trDelta vt : ℤ) ≤ u 2 - 1 → 1 ≤ (Sb ∩ St).card := fun hle ↦ by
      let σt' := Function.update σt 2 false
      have hmem' : cornerCell u σt' ∈ (notchBox d vt).toSet := fun c ↦ by
        by_cases hc2 : c = 2
        · rw [hc2, notchBox_lower_of_isTr d htrt, notchBox_upper_of_isTr d htrt]
          simp only [hc1t.symm, ↓reduceIte, cornerCell_apply, σt', Function.update_self,
            Bool.false_eq_true]; omega
        · simpa [cornerCell_apply, σt', Function.update_of_ne hc2] using hmem_t c
      exact Finset.one_le_card.mpr ⟨notchBox d vt, Finset.mem_inter.mpr
        ⟨Finset.mem_image.mpr ⟨σt', Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [σt']⟩,
            surgeryPiece_eq_notchBox d htrt hmem'⟩,
         Finset.mem_image.mpr ⟨σt, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hσt2⟩,
            surgeryPiece_eq_notchBox d htrt hmem_t⟩⟩⟩
    have hinter : 1 ≤ (Sb ∩ St).card := by
      rcases Finset.mem_union.mp hvtP with hvt1 | hvt2
      · have hps := (partner_spec d htrt true).2.1
        rw [((mem_partnersOf_iff d).mp hvt1).2] at hps
        simp only [↓reduceIte] at hps
        exact hcut_t_bot (by omega)
      · have hps_t := (partner_spec d htrt false).2.1
        rw [((mem_partnersOf_iff d).mp hvt2).2] at hps_t
        simp only [Bool.false_eq_true, ↓reduceIte] at hps_t
        have hRtop_lo_lt : Rtop.lower 2 < u 2 := by omega
        have hRbot_eq : Rbot = Rtop := by
          have hmem : cornerCell u (fun _ ↦ false) ∈ Rtop.toSet := fun c ↦ by
            by_cases hc2 : c = 2
            · rw [hc2]; have := (d.hpiece (cornerCell u fun _ ↦ true)).2 2
              simp only [cornerCell_apply, Bool.false_eq_true, ↓reduceIte] at this ⊢; omega
            · have h1'' : d.piece (cornerCell u fun a ↦ if a = 2 then true else false) = Rtop :=
                htop_all (fun a ↦ if a = 2 then true else false) rfl
              have := (h1'' ▸ (d.hpiece (cornerCell u fun a ↦ if a = 2 then true else false)).2) c
              simpa [cornerCell_apply, hc2] using this
          exact d.piece_eq_of_mem (d.hpiece _).1 hmem
        rcases Finset.mem_union.mp hvbP with hvb1 | hvb2
        · have hps_b := (partner_spec d htrb true).2.1
          rw [((mem_partnersOf_iff d).mp hvb1).2, hRbot_eq] at hps_b
          simp only [↓reduceIte] at hps_b; omega
        · have hps_b := (partner_spec d htrb false).2.1
          rw [((mem_partnersOf_iff d).mp hvb2).2, hRbot_eq] at hps_b
          simp only [Bool.false_eq_true, ↓reduceIte] at hps_b
          exact hcut_b_top (by omega)
    have hcu := Finset.card_union_add_card_inter Sb St; omega
  · have := Finset.card_union_le Sb St; omega

private theorem card_image_surgeryPiece_le_five {B D_max : ℕ} (d : OrbitSurgeryData B D_max)
    (u : Fin 3 → ℤ) :
    (by classical exact (Finset.univ.image fun σ : Fin 3 → Bool ↦
      surgeryPiece d (cornerCell u σ)).card) ≤ 5 := by
  classical
  by_cases h0 : ∃ σ, d.piece (cornerCell u (Function.update σ 0 true)) ≠
      d.piece (cornerCell u (Function.update σ 0 false))
  · by_cases h1 : ∃ σ, d.piece (cornerCell u (Function.update σ 1 true)) ≠
        d.piece (cornerCell u (Function.update σ 1 false))
    · exact card_case12 d u h0 h1
    · push Not at h1
      by_cases h2 : ∃ σ, d.piece (cornerCell u (Function.update σ 2 true)) ≠
          d.piece (cornerCell u (Function.update σ 2 false))
      · exact card_case3 d u (p := 0) (by decide) h0 (by simpa using h1) h2
      · push Not at h2
        exact card_case4 d u (p := 0) (by decide) h0 (by simpa using h1) h2
  · push Not at h0
    by_cases h1 : ∃ σ, d.piece (cornerCell u (Function.update σ 1 true)) ≠
        d.piece (cornerCell u (Function.update σ 1 false))
    · by_cases h2 : ∃ σ, d.piece (cornerCell u (Function.update σ 2 true)) ≠
          d.piece (cornerCell u (Function.update σ 2 false))
      · exact card_case3 d u (p := 1) (by decide) h1 (by simpa using h0) h2
      · push Not at h2
        exact card_case4 d u (p := 1) (by decide) h1 (by simpa using h0) h2
    · push Not at h1
      exact card_case56 d u h0 h1

private lemma surgeryPiece_five_regulated {B D_max : ℕ} (d : OrbitSurgeryData B D_max) :
    IsIntRectPartition (Set.range (surgeryPiece d)) ∧
    IsGammaRegulatedInt 5 (Set.range (surgeryPiece d)) := by
  have hpart : IsIntRectPartition (Set.range (surgeryPiece d)) := by
    rw [isIntRectPartition_def]
    refine ⟨fun w ↦ ⟨surgeryPiece d w, ⟨w, rfl⟩, mem_surgeryPiece_self d w⟩, ?_⟩
    rintro _ ⟨w₁, rfl⟩ _ ⟨w₂, rfl⟩ hne
    rw [Function.onFun, Set.disjoint_left]
    intro w hw₁ hw₂
    exact hne ((surgeryPiece_coherence d hw₁).symm.trans (surgeryPiece_coherence d hw₂))
  refine ⟨hpart, ?_⟩
  rw [isGammaRegulatedInt_def, isGammaRegulated_def]
  refine ⟨hpart, isRegulatedPartition_inducedRealPartition hpart, fun y ↦ ?_⟩
  by_cases hgt : 4 < partitionNum (inducedRealPartition (Set.range (surgeryPiece d))) y
  · obtain ⟨u, rfl⟩ := exists_realCorner_of_four_lt_partitionNum hpart hgt
    rw [partitionNum_eq_card_image_cellOf hpart (surgeryPiece d)
      (fun w ↦ ⟨⟨w, rfl⟩, mem_surgeryPiece_self d w⟩) (realCorner u)]
    simp only [cellOf_realCorner]
    exact card_image_surgeryPiece_le_five d u
  · omega

end OrbitSurgery

/-! ### 2. Global Clopen $5$-Regulated Partition of $F(2^{\mathbb{Z}^3})$ -/

section GlobalFiveRegulated

private lemma rectShift_injective (g : Fin 3 → ℤ) :
    Function.Injective (rectShift g : GenIntRect 3 → GenIntRect 3) := by
  intro R₁ R₂ h
  ext k
  · have := congr_arg (fun R : GenIntRect 3 ↦ R.lower k) h; simp at this; omega
  · have := congr_arg (fun R : GenIntRect 3 ↦ R.upper k) h; simp at this; omega

private lemma isTroublesome_orbitIntPartition_iff_shift {K : ℕ}
    (D : OrthogonalBoxData 3 cEll K (X := addFreePart Bool (Fin 3 → ℤ)))
    (x : addFreePart Bool (Fin 3 → ℤ)) (v g : Fin 3 → ℤ) :
    IsTroublesome (orbitIntPartition 3 (g +ᵥ x) (divPartition D)) v ↔
      IsTroublesome (orbitIntPartition 3 x (divPartition D)) (v + g) := by
  classical
  have hfree := isFreeAddAction_addFreePart 3
  have hact := isActionRegulatedPartition_divPartition hfree D
  have horb := (isActionRegulatedPartition_of_regionMap hfree (divRegionMap D)
    (divRegionMap_zero_mem D) (fun a _ hg ↦ divRegionMap_shift D a hg)).2.2.1
  have hP₁ := isIntRectPartition_orbitIntPartition hfree hact x
  have hP₂ := isIntRectPartition_orbitIntPartition hfree hact (g +ᵥ x)
  let p₁ : (Fin 3 → ℤ) → GenIntRect 3 := fun w ↦ rectShift w (divRegionMap D (w +ᵥ x))
  let p₂ : (Fin 3 → ℤ) → GenIntRect 3 := fun w ↦ rectShift w (divRegionMap D (w +ᵥ (g +ᵥ x)))
  have hp₁ : ∀ w, p₁ w ∈ orbitIntPartition 3 x (divPartition D) ∧ w ∈ (p₁ w).toSet :=
    fun w ↦ ⟨by rw [divPartition_def, horb x]; exact ⟨w, rfl⟩,
      mem_rectShift_toSet_iff.mpr (by rw [sub_self]; exact divRegionMap_zero_mem D (w +ᵥ x))⟩
  have hp₂ : ∀ w, p₂ w ∈ orbitIntPartition 3 (g +ᵥ x) (divPartition D) ∧ w ∈ (p₂ w).toSet :=
    fun w ↦ ⟨by rw [divPartition_def, horb (g +ᵥ x)]; exact ⟨w, rfl⟩,
      mem_rectShift_toSet_iff.mpr
        (by rw [sub_self]; exact divRegionMap_zero_mem D (w +ᵥ (g +ᵥ x)))⟩
  rw [isTroublesome_def, partitionNum_eq_card_image_cellOf hP₂ p₂ hp₂ (realCorner v),
    isTroublesome_def, partitionNum_eq_card_image_cellOf hP₁ p₁ hp₁ (realCorner (v + g))]
  simp only [cellOf_realCorner]
  have himg : (Finset.univ.image fun σ : Fin 3 → Bool ↦ p₂ (cornerCell v σ)) =
      (Finset.univ.image fun σ : Fin 3 → Bool ↦ p₁ (cornerCell (v + g) σ)).image
        (rectShift (-g)) := by
    rw [Finset.image_image]
    refine Finset.image_congr fun σ _ ↦ ?_
    simp only [Function.comp_apply, p₁, p₂]
    have hcell : cornerCell v σ + g = cornerCell (v + g) σ := funext fun k ↦ by
      simp [cornerCell_apply]; cases σ k <;> simp; ring
    have hadd : -g + cornerCell (v + g) σ = cornerCell v σ := by
      rw [← hcell]; abel
    rw [← rectShift_add, ← add_vadd, hcell, hadd]
  rw [himg, Finset.card_image_of_injective _ (rectShift_injective (-g))]

private noncomputable def orbitSurgeryDataAt {K : ℕ}
    (D : OrthogonalBoxData 3 cEll K (X := addFreePart Bool (Fin 3 → ℤ)))
    (col : addFreePart Bool (Fin 3 → ℤ) → ℕ)
    (hbd : ∀ x, 2 ≤ col x ∧ col x ≤ 2 * cBMax)
    (hold : ∀ x, ∀ R ∈ orbitIntPartition 3 x (divPartition D),
      (∃ w ∈ R.toSet, intVecSupDist w 0 ≤ 2 * cDMax + 4) →
      ∀ (c : Fin 3) (s : Bool) (lvl : ℤ), (lvl = R.lower c ∨ lvl = R.upper c + 1) →
      2 ≤ |(if s then (col x : ℤ) else -(col x : ℤ)) - lvl|)
    (hnew : ∀ x (g : Fin 3 → ℤ), g ≠ 0 → intVecSupNorm g ≤ 4 * cDMax + 8 →
      IsTroublesome (orbitIntPartition 3 x (divPartition D)) 0 →
      IsTroublesome (orbitIntPartition 3 x (divPartition D)) g →
      ∀ (c : Fin 3) (s₁ s₂ : Bool),
      2 ≤ |(if s₁ then (col x : ℤ) else -(col x : ℤ)) -
        (g c + if s₂ then (col (g +ᵥ x) : ℤ) else -(col (g +ᵥ x) : ℤ))|)
    (x : addFreePart Bool (Fin 3 → ℤ)) :
    OrbitSurgeryData cBMax cDMax := by
  classical
  have hfree := isFreeAddAction_addFreePart 3
  have hcEll : cEll = 16 * cBMax + 20 := cEll_def
  have hcDMax : cDMax = 2 * (adjRadius 3 cEll + adjMargin 3 cEll) := cDMax_def
  have hℓ : 1 ≤ cEll := by omega
  have hact := isActionRegulatedPartition_divPartition hfree D
  have horb := (isActionRegulatedPartition_of_regionMap hfree (divRegionMap D)
    (divRegionMap_zero_mem D) (fun a _ hg ↦ divRegionMap_shift D a hg)).2.2.1
  let piece : (Fin 3 → ℤ) → GenIntRect 3 := fun w ↦ rectShift w (divRegionMap D (w +ᵥ x))
  have hpiece : ∀ w, piece w ∈ orbitIntPartition 3 x (divPartition D) ∧ w ∈ (piece w).toSet :=
    fun w ↦ ⟨by rw [divPartition_def, horb x]; exact ⟨w, rfl⟩,
      mem_rectShift_toSet_iff.mpr (by rw [sub_self]; exact divRegionMap_zero_mem D (w +ᵥ x))⟩
  have htr_ex : ∀ v, IsTroublesome (orbitIntPartition 3 x (divPartition D)) v →
      ∃ p : Fin 3 × Bool, TroublesomeGeom (orbitIntPartition 3 x (divPartition D)) v p.1 p.2 :=
    fun v hv ↦ (divPartition_troublesome_existsUnique_geom hℓ hfree D x hv).exists
  have horb_shift : ∀ (v : Fin 3 → ℤ) {R : GenIntRect 3},
      R ∈ orbitIntPartition 3 x (divPartition D) →
      rectShift (-v) R ∈ orbitIntPartition 3 (v +ᵥ x) (divPartition D) := fun v R hR ↦ by
    rw [divPartition_def, horb x] at hR
    rw [divPartition_def, horb (v +ᵥ x)]
    rcases hR with ⟨h, rfl⟩
    refine ⟨h - v, ?_⟩
    rw [← rectShift_add, ← add_vadd, sub_add_cancel, neg_add_eq_sub]
  refine
    { hB := by rw [cBMax_def]; omega
      P := orbitIntPartition 3 x (divPartition D)
      hP := isIntRectPartition_orbitIntPartition hfree hact x
      piece := piece
      hpiece := hpiece
      side_ge := fun R hR c ↦ by
        rw [divPartition_def, horb x] at hR
        rcases hR with ⟨h, rfl⟩
        rw [rectShift_sideLen]
        have hlen := divRegionMap_sideLen_ge hℓ D (h +ᵥ x) c
        omega
      diam_le := fun R hR c ↦ by
        rw [divPartition_def, horb x] at hR
        rcases hR with ⟨h, rfl⟩
        simp only [rectShift_upper, rectShift_lower]
        have hdiam := (divRegionMap_diam_and_bounded hℓ hfree D (h +ᵥ x)).1 c
        omega
      isTr := fun v ↦ IsTroublesome (orbitIntPartition 3 x (divPartition D)) v
      trAxis := fun v ↦
        if h : IsTroublesome (orbitIntPartition 3 x (divPartition D)) v then
          (htr_ex v h).choose.1
        else 0
      trSide := fun v ↦
        if h : IsTroublesome (orbitIntPartition 3 x (divPartition D)) v then
          (htr_ex v h).choose.2
        else false
      trDelta := fun v ↦ col (v +ᵥ x)
      tr_iff := fun _ ↦ Iff.rfl
      tr_geom := fun v hv ↦ by simp only [hv, ↓reduceDIte]; exact (htr_ex v hv).choose_spec
      tr_edge_dist := fun v hv R hR hvR hlo hhi ↦ by
        simp only [hv, ↓reduceDIte] at hlo hhi ⊢
        have hed := divPartition_troublesome_edge_dist hℓ hfree D x
          (htr_ex v hv).choose_spec hR hvR ⟨hlo, hhi⟩
        omega
      tr_same_edge_sep := fun v v' hv hv' hne hax hside h2 h3 ↦ by
        simp only [hv, hv', ↓reduceDIte] at hax hside h2 ⊢
        have hgeom' : TroublesomeGeom (orbitIntPartition 3 x (divPartition D)) v'
            (htr_ex v hv).choose.1 (htr_ex v hv).choose.2 := by
          rw [hax, hside]; exact (htr_ex v' hv').choose_spec
        have hsep := divPartition_troublesome_same_edge_sep hℓ hfree D x
          (htr_ex v hv).choose_spec hgeom' hne h2 h3
        omega
      delta_bounds := fun v _ ↦ hbd (v +ᵥ x)
      sep_old := fun v _ R hR ⟨w, hwR, hdw⟩ c s f hf ↦ by
        have hR' : rectShift (-v) R ∈ orbitIntPartition 3 (v +ᵥ x) (divPartition D) :=
          horb_shift v hR
        have hw' : w - v ∈ (rectShift (-v) R).toSet :=
          mem_rectShift_toSet_iff.mpr (by simpa [sub_neg_eq_add] using hwR)
        have hdw' : intVecSupDist (w - v) 0 ≤ 2 * cDMax + 4 := by
          simpa [Descriptive.intVecSupDist_def] using hdw
        have hf' : f - v c = (rectShift (-v) R).lower c ∨
            f - v c = (rectShift (-v) R).upper c + 1 := by
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hf
          simp only [rectShift_lower, rectShift_upper, Pi.neg_apply]
          rcases hf with rfl | rfl <;> [left; right] <;> ring
        have hres := hold (v +ᵥ x) (rectShift (-v) R) hR' ⟨w - v, hw', hdw'⟩ c s (f - v c) hf'
        convert hres using 2; ring
      sep_new := fun v v' hv hv' hne hdist c s s' ↦ by
        have htr0 : IsTroublesome (orbitIntPartition 3 (v +ᵥ x) (divPartition D)) 0 :=
          (isTroublesome_orbitIntPartition_iff_shift D x 0 v).mpr (by simpa using hv)
        have htrg : IsTroublesome (orbitIntPartition 3 (v +ᵥ x) (divPartition D)) (v' - v) :=
          (isTroublesome_orbitIntPartition_iff_shift D x (v' - v) v).mpr
            (by simpa [sub_add_cancel] using hv')
        have hne' : v' - v ≠ 0 := sub_ne_zero.mpr hne.symm
        have hdist' : intVecSupNorm (v' - v) ≤ 4 * cDMax + 8 := by
          rw [Descriptive.intVecSupDist_comm v v', Descriptive.intVecSupDist_def] at hdist
          exact hdist
        have hres := hnew (v +ᵥ x) (v' - v) hne' hdist' htr0 htrg c s s'
        rw [← add_vadd, sub_add_cancel] at hres
        convert hres using 2; simp only [Pi.sub_apply]; ring }

private lemma orbitSurgeryDataAt_shift {K : ℕ}
    (D : OrthogonalBoxData 3 cEll K (X := addFreePart Bool (Fin 3 → ℤ)))
    (col : addFreePart Bool (Fin 3 → ℤ) → ℕ)
    (hbd : ∀ x, 2 ≤ col x ∧ col x ≤ 2 * cBMax)
    (hold : ∀ x, ∀ R ∈ orbitIntPartition 3 x (divPartition D),
      (∃ w ∈ R.toSet, intVecSupDist w 0 ≤ 2 * cDMax + 4) →
      ∀ (c : Fin 3) (s : Bool) (lvl : ℤ), (lvl = R.lower c ∨ lvl = R.upper c + 1) →
      2 ≤ |(if s then (col x : ℤ) else -(col x : ℤ)) - lvl|)
    (hnew : ∀ x (g : Fin 3 → ℤ), g ≠ 0 → intVecSupNorm g ≤ 4 * cDMax + 8 →
      IsTroublesome (orbitIntPartition 3 x (divPartition D)) 0 →
      IsTroublesome (orbitIntPartition 3 x (divPartition D)) g →
      ∀ (c : Fin 3) (s₁ s₂ : Bool),
      2 ≤ |(if s₁ then (col x : ℤ) else -(col x : ℤ)) -
        (g c + if s₂ then (col (g +ᵥ x) : ℤ) else -(col (g +ᵥ x) : ℤ))|)
    (x : addFreePart Bool (Fin 3 → ℤ)) (g : Fin 3 → ℤ) :
    surgeryPiece (orbitSurgeryDataAt D col hbd hold hnew (g +ᵥ x)) 0 =
      rectShift (-g) (surgeryPiece (orbitSurgeryDataAt D col hbd hold hnew x) g) := by
  have hfree := isFreeAddAction_addFreePart 3
  have hℓ : 1 ≤ cEll := by rw [cEll_def]; omega
  let d₁ := orbitSurgeryDataAt D col hbd hold hnew x
  let d₂ := orbitSurgeryDataAt D col hbd hold hnew (g +ᵥ x)
  have hpiece : ∀ w, d₂.piece w = rectShift (-g) (d₁.piece (w + g)) := fun w ↦ by
    dsimp only [d₁, d₂, orbitSurgeryDataAt]
    have hadd : -g + (w + g) = w := by abel
    rw [← rectShift_add, ← add_vadd, hadd]
  have htr : ∀ v, d₂.isTr v ↔ d₁.isTr (v + g) := fun v ↦
    isTroublesome_orbitIntPartition_iff_shift D x v g
  have hdata : ∀ v, d₂.isTr v →
      d₂.trAxis v = d₁.trAxis (v + g) ∧
      d₂.trSide v = d₁.trSide (v + g) ∧
      d₂.trDelta v = d₁.trDelta (v + g) := fun v hv ↦ by
    have hv₁ : d₁.isTr (v + g) := (htr v).mp hv
    have hg₂ : TroublesomeGeom (orbitIntPartition 3 (g +ᵥ x) (divPartition D)) v
        (d₂.trAxis v) (d₂.trSide v) := d₂.tr_geom v hv
    have hg₁ := d₁.tr_geom (v + g) hv₁
    have hg₁_pull : TroublesomeGeom (orbitIntPartition 3 (g +ᵥ x) (divPartition D)) v
        (d₁.trAxis (v + g)) (d₁.trSide (v + g)) := by
      rcases (troublesomeGeom_def _ _ _ _ ▸ hg₁) with ⟨hc1, p₁, hp₁, hcoll, hstruct⟩
      refine (troublesomeGeom_def _ _ _ _).mpr
        ⟨hc1, fun w ↦ rectShift (-g) (p₁ (w + g)), fun w ↦ ⟨?_, ?_⟩, fun σ hσ ↦ ?_,
          fun σ₁ σ₂ ↦ ?_⟩
      · dsimp only
        have hmem : p₁ (w + g) ∈ d₁.P := (hp₁ (w + g)).1
        have hpeq : d₁.piece (w + g) = p₁ (w + g) := d₁.piece_eq_of_mem hmem (hp₁ (w + g)).2
        rw [← hpeq, ← hpiece w]
        exact (d₂.hpiece w).1
      · dsimp only
        exact mem_rectShift_toSet_iff.mpr (by simpa [sub_neg_eq_add] using (hp₁ (w + g)).2)
      · dsimp only
        have hcell_t : cornerCell v (Function.update σ (d₁.trAxis (v + g)) true) + g =
            cornerCell (v + g) (Function.update σ (d₁.trAxis (v + g)) true) := funext fun k ↦ by
          simp [cornerCell_apply]; cases Function.update σ (d₁.trAxis (v + g)) true k <;> simp; ring
        have hcell_f : cornerCell v (Function.update σ (d₁.trAxis (v + g)) false) + g =
            cornerCell (v + g) (Function.update σ (d₁.trAxis (v + g)) false) := funext fun k ↦ by
          simp [cornerCell_apply]
          cases Function.update σ (d₁.trAxis (v + g)) false k <;> simp; ring
        rw [hcell_t, hcell_f, hcoll σ hσ]
      · dsimp only
        have hcell₁ : cornerCell v σ₁ + g = cornerCell (v + g) σ₁ := funext fun k ↦ by
          simp [cornerCell_apply]; cases σ₁ k <;> simp; ring
        have hcell₂ : cornerCell v σ₂ + g = cornerCell (v + g) σ₂ := funext fun k ↦ by
          simp [cornerCell_apply]; cases σ₂ k <;> simp; ring
        rw [hcell₁, hcell₂, ← hstruct σ₁ σ₂]
        exact ⟨fun h ↦ rectShift_injective (-g) h, fun h ↦ by rw [h]⟩
    have huniq := (divPartition_troublesome_existsUnique_geom hℓ hfree D (g +ᵥ x) hv).unique
      (y₁ := (d₂.trAxis v, d₂.trSide v)) (y₂ := (d₁.trAxis (v + g), d₁.trSide (v + g)))
      hg₂ hg₁_pull
    have hax : d₂.trAxis v = d₁.trAxis (v + g) := congr_arg Prod.fst huniq
    have hside : d₂.trSide v = d₁.trSide (v + g) := congr_arg Prod.snd huniq
    have hdel : d₂.trDelta v = d₁.trDelta (v + g) := by
      dsimp only [d₁, d₂, orbitSurgeryDataAt]
      rw [← add_vadd]
    exact ⟨hax, hside, hdel⟩
  have hsh := surgeryPiece_shift d₁ d₂ g hpiece htr hdata 0
  simpa only [zero_add] using hsh

private lemma orbitSurgeryDataAt_local_eq {K : ℕ}
    (D : OrthogonalBoxData 3 cEll K (X := addFreePart Bool (Fin 3 → ℤ)))
    (col : addFreePart Bool (Fin 3 → ℤ) → ℕ)
    (hbd : ∀ x, 2 ≤ col x ∧ col x ≤ 2 * cBMax)
    (hold : ∀ x, ∀ R ∈ orbitIntPartition 3 x (divPartition D),
      (∃ w ∈ R.toSet, intVecSupDist w 0 ≤ 2 * cDMax + 4) →
      ∀ (c : Fin 3) (s : Bool) (lvl : ℤ), (lvl = R.lower c ∨ lvl = R.upper c + 1) →
      2 ≤ |(if s then (col x : ℤ) else -(col x : ℤ)) - lvl|)
    (hnew : ∀ x (g : Fin 3 → ℤ), g ≠ 0 → intVecSupNorm g ≤ 4 * cDMax + 8 →
      IsTroublesome (orbitIntPartition 3 x (divPartition D)) 0 →
      IsTroublesome (orbitIntPartition 3 x (divPartition D)) g →
      ∀ (c : Fin 3) (s₁ s₂ : Bool),
      2 ≤ |(if s₁ then (col x : ℤ) else -(col x : ℤ)) -
        (g c + if s₂ then (col (g +ᵥ x) : ℤ) else -(col (g +ᵥ x) : ℤ))|)
    {x₁ x₂ : addFreePart Bool (Fin 3 → ℤ)}
    (hloc : ∀ u ∈ supBallFinset 3 (cDMax + 2),
      divRegionMap D (u +ᵥ x₁) = divRegionMap D (u +ᵥ x₂) ∧
      col (u +ᵥ x₁) = col (u +ᵥ x₂)) :
    surgeryPiece (orbitSurgeryDataAt D col hbd hold hnew x₁) 0 =
      surgeryPiece (orbitSurgeryDataAt D col hbd hold hnew x₂) 0 := by
  have hfree := isFreeAddAction_addFreePart 3
  have hℓ : 1 ≤ cEll := by rw [cEll_def]; omega
  have hact := isActionRegulatedPartition_divPartition hfree D
  let d₁ := orbitSurgeryDataAt D col hbd hold hnew x₁
  let d₂ := orbitSurgeryDataAt D col hbd hold hnew x₂
  have h0B : (0 : Fin 3 → ℤ) ∈ supBallFinset 3 (cDMax + 2) :=
    Descriptive.mem_supBallFinset_iff.mpr (by simp)
  have hpiece0 : d₂.piece 0 = d₁.piece 0 := by
    dsimp only [d₁, d₂, orbitSurgeryDataAt]
    rw [(hloc 0 h0B).1]
  have hdiam0 : ∀ c : Fin 3, (d₁.piece 0).upper c - (d₁.piece 0).lower c ≤ cDMax :=
    d₁.diam_le (d₁.piece 0) (d₁.hpiece 0).1
  have h0_in : (0 : Fin 3 → ℤ) ∈ (d₁.piece 0).toSet := (d₁.hpiece 0).2
  have hbox_ball : ∀ v ∈ Fintype.piFinset (fun c : Fin 3 ↦
      Finset.Icc ((d₁.piece 0).lower c) ((d₁.piece 0).upper c + 1)),
      intVecSupNorm v ≤ cDMax + 1 := fun v hv ↦ by
    have hvI := Fintype.mem_piFinset.mp hv
    rw [Descriptive.intVecSupNorm_le_iff]; intro c
    have hvc := Finset.mem_Icc.mp (hvI c); have h0c := h0_in c; have hdc := hdiam0 c
    simp only [Pi.zero_apply] at h0c
    exact natAbs_le_of_bounds (by omega) (by omega)
  have hpiece_eq : ∀ w : Fin 3 → ℤ, intVecSupNorm w ≤ cDMax + 2 → d₂.piece w = d₁.piece w :=
    fun w hw ↦ by
      dsimp only [d₁, d₂, orbitSurgeryDataAt]
      rw [(hloc w (Descriptive.mem_supBallFinset_iff.mpr hw)).1]
  refine (surgeryPiece_zero_congr d₁ d₂ hpiece0 fun v hvB ↦ ?_).symm
  have hvN : intVecSupNorm v ≤ cDMax + 1 := hbox_ball v hvB
  have hcell_eq : ∀ σ : Fin 3 → Bool, d₂.piece (cornerCell v σ) = d₁.piece (cornerCell v σ) :=
    fun σ ↦ hpiece_eq (cornerCell v σ) ((Descriptive.intVecSupNorm_le_iff _ _).mpr fun c ↦ by
      have := (Descriptive.intVecSupNorm_le_iff v _).mp hvN c
      simp only [cornerCell_apply]; cases σ c <;> simp <;> omega)
  have htr_iff : d₂.isTr v ↔ d₁.isTr v := by
    dsimp only [d₁, d₂, orbitSurgeryDataAt]
    have hP₁ := isIntRectPartition_orbitIntPartition hfree hact x₁
    have hP₂ := isIntRectPartition_orbitIntPartition hfree hact x₂
    rw [isTroublesome_def, partitionNum_eq_card_image_cellOf hP₂ d₂.piece d₂.hpiece (realCorner v),
      isTroublesome_def, partitionNum_eq_card_image_cellOf hP₁ d₁.piece d₁.hpiece (realCorner v)]
    simp only [cellOf_realCorner, hcell_eq]
  refine ⟨htr_iff, fun hv₁ ↦ ?_⟩
  have hv₂ : d₂.isTr v := htr_iff.mpr hv₁
  have hg₁ : TroublesomeGeom (orbitIntPartition 3 x₁ (divPartition D)) v
      (d₁.trAxis v) (d₁.trSide v) := d₁.tr_geom v hv₁
  have hg₂ := d₂.tr_geom v hv₂
  have hg₂_pull : TroublesomeGeom (orbitIntPartition 3 x₁ (divPartition D)) v
      (d₂.trAxis v) (d₂.trSide v) := by
    rcases (troublesomeGeom_def _ _ _ _ ▸ hg₂) with ⟨hc1, p₂, hp₂, hcoll, hstruct⟩
    have hpeq : ∀ w, p₂ w = d₂.piece w := fun w ↦
      (d₂.piece_eq_of_mem (hp₂ w).1 (hp₂ w).2).symm
    refine (troublesomeGeom_def _ _ _ _).mpr ⟨hc1, d₁.piece, d₁.hpiece, fun σ hσ ↦ ?_,
      fun σ₁ σ₂ ↦ ?_⟩
    · rw [← hcell_eq, ← hcell_eq, ← hpeq, ← hpeq]; exact hcoll σ hσ
    · rw [← hcell_eq σ₁, ← hcell_eq σ₂, ← hpeq, ← hpeq]; exact hstruct σ₁ σ₂
  have huniq := (divPartition_troublesome_existsUnique_geom hℓ hfree D x₁ hv₁).unique
    (y₁ := (d₂.trAxis v, d₂.trSide v)) (y₂ := (d₁.trAxis v, d₁.trSide v))
    hg₂_pull hg₁
  have hax : d₂.trAxis v = d₁.trAxis v := congr_arg Prod.fst huniq
  have hside : d₂.trSide v = d₁.trSide v := congr_arg Prod.snd huniq
  have hdel : d₂.trDelta v = d₁.trDelta v := by
    dsimp only [d₁, d₂, orbitSurgeryDataAt]
    exact (hloc v (Descriptive.mem_supBallFinset_iff.mpr (hvN.trans (by omega)))).2.symm
  have hp_fn : ∀ sz : Bool, partner d₂ v sz = partner d₁ v sz := fun sz ↦ by
    rw [partner_def, partner_def, hax, hside, hcell_eq]
  exact ⟨hax, hside, hdel, hp_fn true, hp_fn false⟩

/-- Theorem `\label{thm:3dim5reg}` (Section 7): there exists a clopen, nondegenerate,
$5$-regulated partition of $F(2^{\mathbb{Z}^3})$. -/
theorem exists_clopen_five_regulated_dim3 :
    ∃ P : Set (Set (Descriptive.addFreePart Bool (Fin 3 → ℤ))),
      IsClopenRegulatedPartition 3 P ∧
      IsNondegenerateActionPartition 3 P ∧
      IsGammaRegulatedAction 3 5 P := by
  classical
  let X := addFreePart Bool (Fin 3 → ℤ)
  have hfree := isFreeAddAction_addFreePart 3
  have hcont := isContinuousAddAction_addFreePart 3
  have hℱ : IsShiftClosed 3 {A : Set X | IsClopen A} := isShiftClosed_isClopen hcont
  set r₁ : ℝ := (adjRadius 3 cEll : ℝ) + 1 / 2
  set r₂ : ℝ := (12 * adjRadius 3 cEll : ℝ) + 2
  have hr₁ : 0 < r₁ := by positivity
  have hrad_pos : 0 < (adjRadius 3 cEll : ℝ) := by
    have : 1 ≤ adjRadius 3 cEll := by rw [adjRadius_def, cEll_def]; omega
    exact_mod_cast this
  have hr₂ : 2 * r₁ < r₂ := by dsimp only [r₁, r₂]; linarith
  obtain ⟨S₁, hS₁_cl, hS₁_sep, hS₁_cov⟩ := exists_clopen_marker_real 3 hr₁
  obtain ⟨S₂, _, hS₂_cl, hS₂_sep, hS₂_cov⟩ :=
    exists_clopen_submarker 3 hr₁ hr₂ hS₁_cl hS₁_sep hS₁_cov
  have hr₂_sub : r₂ - 2 * r₁ = (10 * adjRadius 3 cEll : ℝ) + 1 := by dsimp only [r₁, r₂]; ring
  have hr₂_add : r₁ + r₂ = (13 * adjRadius 3 cEll : ℝ) + 5 / 2 := by dsimp only [r₁, r₂]; ring
  rw [hr₂_sub] at hS₂_sep
  rw [hr₂_add] at hS₂_cov
  obtain ⟨K, D, hmeas, _⟩ := exists_orthogonalBoxData 3 cEll hfree hℱ hS₁_cl hS₂_cl
    hS₁_sep hS₁_cov hS₂_sep hS₂_cov
  obtain ⟨col, hbd, hcl, hold, hnew⟩ := exists_clopen_greedy_offset D hmeas
  let reg : X → GenIntRect 3 := fun x ↦ surgeryPiece (orbitSurgeryDataAt D col hbd hold hnew x) 0
  have hzero : ∀ x : X, (0 : Fin 3 → ℤ) ∈ (reg x).toSet := fun x ↦
    mem_surgeryPiece_self (orbitSurgeryDataAt D col hbd hold hnew x) 0
  have hshift : ∀ (x : X) (g : Fin 3 → ℤ), g ∈ (reg x).toSet →
      reg (g +ᵥ x) = rectShift (-g) (reg x) := fun x g hg ↦ by
    dsimp only [reg]
    rw [orbitSurgeryDataAt_shift D col hbd hold hnew x g]
    congr 1
    exact surgeryPiece_coherence (orbitSurgeryDataAt D col hbd hold hnew x) hg
  obtain ⟨hact, hfib, horb, hnd_builder⟩ :=
    isActionRegulatedPartition_of_regionMap hfree reg hzero hshift
  let P : Set (Set X) := {A : Set X | ∃ x : X, A = (fun g : Fin 3 → ℤ ↦ g +ᵥ x) '' (reg x).toSet}
  have hclop : IsClopenRegulatedPartition 3 P := by
    rw [isClopenRegulatedPartition_def]
    refine ⟨hact, fun g ↦ ?_⟩
    rw [hfib g]
    have hℓ : 1 ≤ cEll := by rw [cEll_def]; omega
    let F : X → GenIntRect 3 × ℕ := fun x ↦ (divRegionMap D x, col x)
    let SF : Finset (GenIntRect 3 × ℕ) := boundedRects 3 cDMax ×ˢ Finset.Icc 2 (2 * cBMax)
    have hF_mem : ∀ x : X, F x ∈ SF := fun x ↦ Finset.mem_product.mpr
      ⟨cDMax_def ▸ (divRegionMap_diam_and_bounded hℓ hfree D x).2, Finset.mem_Icc.mpr (hbd x)⟩
    have hF_fib : ∀ a ∈ SF, IsClopen {x : X | F x = a} := fun ⟨Q, k⟩ _ ↦ by
      have hQ : IsClopen {x : X | divRegionMap D x = Q} :=
        divRegionMap_fiber_mem_shiftClosed hfree hℱ D hmeas Q
      convert hQ.inter (hcl k) using 1
      ext x
      exact ⟨fun h ↦ by cases h; exact ⟨rfl, rfl⟩, fun ⟨h1, h2⟩ ↦ by dsimp [F]; rw [h1, h2]⟩
    let B := supBallFinset 3 (cDMax + 2)
    let φ : (B → GenIntRect 3 × ℕ) → Bool := fun cfg ↦
      if h : ∃ x : X, (fun u : B ↦ F (u.1 +ᵥ x)) = cfg then
        decide (g ∈ (reg h.choose).toSet)
      else false
    have heq : {u : X | g ∈ (reg u).toSet} = {u : X | φ (fun v : B ↦ F (v.1 +ᵥ u)) = true} := by
      ext u
      change g ∈ (reg u).toSet ↔ φ (fun v : B ↦ F (v.1 +ᵥ u)) = true
      have hex : ∃ x : X, (fun v : B ↦ F (v.1 +ᵥ x)) = fun v : B ↦ F (v.1 +ᵥ u) := ⟨u, rfl⟩
      dsimp only [φ]
      rw [dite_eq_left_of_eq_true (eq_true hex)]
      have hreg_eq : reg hex.choose = reg u :=
        orbitSurgeryDataAt_local_eq D col hbd hold hnew fun v hv ↦ by
          have hfv := congr_fun hex.choose_spec ⟨v, hv⟩
          exact ⟨congr_arg Prod.fst hfv, congr_arg Prod.snd hfv⟩
      rw [hreg_eq]
      simp
    rw [heq]
    exact hℱ.fiber_mem_of_local_rule hF_mem hF_fib B φ true
  have hnd : IsNondegenerateActionPartition 3 P :=
    hnd_builder fun x i ↦ surgeryPiece_sideLen_ge_one (orbitSurgeryDataAt D col hbd hold hnew x) 0 i
  have hgam : IsGammaRegulatedAction 3 5 P := by
    rw [isGammaRegulatedAction_def]
    refine ⟨hact, fun x ↦ ?_⟩
    have horb_eq : orbitIntPartition 3 x P =
        Set.range (surgeryPiece (orbitSurgeryDataAt D col hbd hold hnew x)) := by
      rw [horb x]
      ext R
      simp only [Set.mem_ofPred_eq, Set.mem_range]
      constructor
      · rintro ⟨h, rfl⟩
        refine ⟨h, ?_⟩
        dsimp only [reg]
        rw [orbitSurgeryDataAt_shift D col hbd hold hnew x h, ← rectShift_add, add_neg_cancel,
          rectShift_zero]
      · rintro ⟨h, rfl⟩
        refine ⟨h, ?_⟩
        dsimp only [reg]
        rw [orbitSurgeryDataAt_shift D col hbd hold hnew x h, ← rectShift_add, add_neg_cancel,
          rectShift_zero]
    rw [horb_eq]
    exact (surgeryPiece_five_regulated (orbitSurgeryDataAt D col hbd hold hnew x)).2
  exact ⟨P, hclop, hnd, hgam⟩

/-- Corollary of Theorem `\label{thm:3dim5reg}`: $\gamma_c(3) \le 5$. -/
theorem gammaC_three_le_five : gammaC 3 ≤ 5 := by
  rw [gammaC_def, continuousRegNum_def]
  exact Nat.sInf_le exists_clopen_five_regulated_dim3

/-- Corollary of Theorem `\label{thm:3dim5reg}`: $\gamma_B(3) \le 5$. -/
theorem gammaB_three_le_five : gammaB 3 ≤ 5 :=
  (gammaB_le_gammaC (by omega : 1 ≤ 3)).trans gammaC_three_le_five

end GlobalFiveRegulated

end Papers.arxiv_2603_04693
