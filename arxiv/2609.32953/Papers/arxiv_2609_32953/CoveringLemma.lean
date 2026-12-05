module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hongyu Cheng, Amitabh Basu, "A centerpoint
   theorem for three planar convex bodies", arXiv:2609.32953v1, https://arxiv.org/abs/2609.32953v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Body
public import Papers.arxiv_2609_32953.Defs

import PaperLib.Geometry.Convex.Tsintsifas
import Mathlib.Analysis.Convex.Radon
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Real

/-!
# Planar Covering Lemma (`arXiv:2609.32953`)

This module formalizes the planar covering lemma of §2 of Hongyu Cheng and Amitabh Basu,
*"A centerpoint theorem for three planar convex bodies"* (`arXiv:2609.32953`), reducing a finite
open-halfplane cover of a planar convex body via Helly's theorem to three halfplanes whose
boundary lines can be made concurrent at an interior point and analyzed via Tsintsifas's sector
ratio inequality.

## Main declarations

- `Papers.«arxiv-2609.32953».covering_lemma_set`: set-carrier form for a nonempty compact convex
  planar set `A`.
- `Papers.«arxiv-2609.32953».covering_lemma`: canonical `ConvexBody (EuclideanSpace ℝ (Fin 2))`
  form.

## Source correspondence

`three_slice_manuscript.tex` (`\label{sec:planar}`,
`arXiv:2609.32953`):
- `\label{lem:covering}` (`covering_lemma_set`, `covering_lemma`).
-/

public section

open MeasureTheory Set
open scoped RealInnerProductSpace

namespace Papers.arxiv_2609_32953

private abbrev Plane := EuclideanSpace ℝ (Fin 2)

private lemma volume_inner_sub_eq_zero {v : Plane} (hv : v ≠ 0) (o : Plane) :
    volume {x : Plane | ⟪v, x - o⟫ = 0} = 0 := by
  let s : AffineSubspace ℝ Plane :=
    { carrier := {x | ⟪v, x - o⟫ = 0}
      smul_vsub_vadd_mem' := fun k p₁ p₂ p₃ hp₁ hp₂ hp₃ ↦ by
        simp only [mem_ofPred_eq, vsub_eq_sub, vadd_eq_add] at hp₁ hp₂ hp₃ ⊢
        have hsub : k • (p₁ - p₂) + p₃ - o = k • ((p₁ - o) - (p₂ - o)) + (p₃ - o) := by module
        rw [hsub, inner_add_right, real_inner_smul_right, inner_sub_right, hp₁, hp₂, hp₃]
        ring }
  refine Measure.addHaar_affineSubspace volume s fun htop ↦ ?_
  have hmem : o + v ∈ s := by rw [htop]; trivial
  have hvv : ⟪v, (o + v) - o⟫ = 0 := hmem
  rw [add_sub_cancel_left] at hvv
  exact hv (inner_self_eq_zero.mp hvv)

private lemma helly_three_halfplanes {A : Set Plane} (hconv : Convex ℝ A) (hne : A.Nonempty)
    {m : ℕ} (G : Fin m → Set Plane) (hG : ∀ j : Fin m, IsOpenHalfspace (G j))
    (hcov : A ⊆ ⋃ j : Fin m, G j)
    (hno2 : ∀ r s : Fin m, volume (A \ (G r ∪ G s)) ≠ 0) :
    ∃ idx : Fin 3 → Fin m,
      (⋃ k : Fin 3, G (idx k) = univ) ∧
      (∀ k₁ k₂ : Fin 3, volume (A \ (G (idx k₁) ∪ G (idx k₂))) ≠ 0) := by
  classical
  have hJ_not_le2 : ∀ J : Finset (Fin m), J.card ≤ 2 → A ⊆ ⋃ j ∈ J, G j → False := by
    intro J hJc hJcov
    interval_cases hcard : J.card
    · obtain ⟨x, hx⟩ := hne
      have hx' := hJcov hx
      simp [Finset.card_eq_zero.mp hcard] at hx'
    · rcases Finset.card_eq_one.mp hcard with ⟨r, rfl⟩
      have hemp : A \ (G r ∪ G r) = ∅ := by
        rw [union_self, sdiff_eq_empty]
        simpa using hJcov
      exact hno2 r r (by rw [hemp, measure_empty])
    · rcases Finset.card_eq_two.mp hcard with ⟨r, s, _, rfl⟩
      have hemp : A \ (G r ∪ G s) = ∅ :=
        sdiff_eq_empty.mpr fun x hx ↦ by simpa using hJcov hx
      exact hno2 r s (by rw [hemp, measure_empty])
  let F : Option (Fin m) → Set Plane := fun i ↦
    match i with
    | none => A
    | some j => (G j)ᶜ
  have hF_conv : ∀ i ∈ (Finset.univ : Finset (Option (Fin m))), Convex ℝ (F i) := by
    rintro (_ | j) _
    · exact hconv
    · exact (hG j).isClosedHalfspace_compl.convex
  have hF_empty : ¬ (⋂ i ∈ (Finset.univ : Finset (Option (Fin m))), F i).Nonempty := by
    rintro ⟨x, hx⟩
    simp only [mem_iInter, Finset.mem_univ, forall_true_left] at hx
    obtain ⟨j, hj⟩ := mem_iUnion.mp (hcov (hx none))
    exact hx (some j) hj
  obtain ⟨I, _, hI_card, hI_empty⟩ : ∃ I ⊆ (Finset.univ : Finset (Option (Fin m))),
      I.card ≤ Module.finrank ℝ Plane + 1 ∧ ¬ (⋂ i ∈ I, F i).Nonempty := by
    by_contra! hall
    exact hF_empty (Convex.helly_theorem' hF_conv hall)
  rw [finrank_euclideanSpace_fin] at hI_card
  let J : Finset (Fin m) := Finset.univ.filter (fun j ↦ some j ∈ I)
  have hJ_card_eq : (J.image some).card = J.card :=
    Finset.card_image_of_injective J (Option.some_injective (Fin m))
  have hnone : none ∉ I := by
    intro hmem
    have himg : J.image some = I.erase none := by ext (_ | j) <;> simp [J]
    have hJc : J.card ≤ 2 := by
      rw [← hJ_card_eq, himg, Finset.card_erase_of_mem hmem]
      omega
    refine hJ_not_le2 J hJc fun x hxA ↦ ?_
    have hxI : x ∉ ⋂ i ∈ I, F i := fun h ↦ hI_empty ⟨x, h⟩
    simp only [mem_iInter, not_forall] at hxI
    rcases hxI with ⟨_ | j, hi, hxn⟩
    · exact (hxn hxA).elim
    · exact mem_iUnion.mpr ⟨j, mem_iUnion.mpr ⟨by simpa [J] using hi, by simpa [F] using hxn⟩⟩
  have himg : J.image some = I := by ext (_ | j) <;> simp [J, hnone]
  have hJc_le : J.card ≤ 3 := by rwa [← hJ_card_eq, himg]
  have hJ_univ : ⋃ j ∈ J, G j = univ := by
    ext x
    simp only [mem_iUnion, mem_univ, iff_true]
    have hxI : x ∉ ⋂ i ∈ I, F i := fun h ↦ hI_empty ⟨x, h⟩
    simp only [mem_iInter, not_forall] at hxI
    rcases hxI with ⟨_ | j, hi, hxn⟩
    · exact (hnone hi).elim
    · exact ⟨j, by simpa [J] using hi, by simpa [F] using hxn⟩
  have hJ_not_le : ¬ J.card ≤ 2 := fun hle ↦
    hJ_not_le2 J hle (by rw [hJ_univ]; exact subset_univ A)
  rcases Finset.card_eq_three.mp (by omega : J.card = 3) with ⟨j₀, j₁, j₂, _, _, _, hJ_eq⟩
  refine ⟨![j₀, j₁, j₂], ?_, fun k₁ k₂ ↦ hno2 _ _⟩
  ext x
  simp only [mem_iUnion, mem_univ, iff_true]
  have hx : x ∈ ⋃ j ∈ ({j₀, j₁, j₂} : Finset _), G j := by rw [← hJ_eq, hJ_univ]; trivial
  rcases mem_iUnion.mp hx with ⟨j, hj'⟩
  rcases mem_iUnion.mp hj' with ⟨hj, hxj⟩
  rcases Finset.mem_insert.mp hj with rfl | hj12
  · exact ⟨0, hxj⟩
  · rcases Finset.mem_insert.mp hj12 with rfl | hj2
    · exact ⟨1, hxj⟩
    · rw [Finset.mem_singleton.mp hj2] at hxj
      exact ⟨2, hxj⟩

private lemma halfspace_subset_of_pos_smul {w₁ w₂ : Plane} {b₁ b₂ r : ℝ}
    (hr : 0 < r) (hw : w₂ = r • w₁) :
    {x : Plane | 0 < ⟪w₁, x⟫ + b₁} ⊆ {x : Plane | 0 < ⟪w₂, x⟫ + b₂} ∨
      {x : Plane | 0 < ⟪w₂, x⟫ + b₂} ⊆ {x : Plane | 0 < ⟪w₁, x⟫ + b₁} := by
  rcases le_or_gt (r * b₁) b₂ with hle | hgt
  · left
    intro x hx
    simp only [mem_ofPred_eq] at hx ⊢
    rw [hw, real_inner_smul_left]
    nlinarith
  · right
    intro x hx
    simp only [mem_ofPred_eq] at hx ⊢
    rw [hw, real_inner_smul_left] at hx
    exact pos_of_mul_pos_right (by linarith : 0 < r * (⟪w₁, x⟫ + b₁)) hr.le

private lemma pairwise_linearIndependent_of_three_cover {w : Fin 3 → Plane} {b : Fin 3 → ℝ}
    (hw : ∀ k, w k ≠ 0)
    (hcov : (⋃ k : Fin 3, {x : Plane | 0 < ⟪w k, x⟫ + b k}) = univ)
    (hnot2 : ∀ k₁ k₂ : Fin 3,
      ({x : Plane | 0 < ⟪w k₁, x⟫ + b k₁} ∪ {x : Plane | 0 < ⟪w k₂, x⟫ + b k₂}) ≠ univ) :
    ∀ i j : Fin 3, i ≠ j → LinearIndependent ℝ ![w i, w j] := by
  let S : Fin 3 → Set Plane := fun k ↦ {x : Plane | 0 < ⟪w k, x⟫ + b k}
  have hsub_contra : ∀ a c : Fin 3, a ≠ c → S a ⊆ S c → False := by
    intro a c hac hsub
    let d : Fin 3 := -(a + c)
    refine hnot2 c d (eq_univ_of_forall fun x ↦ ?_)
    have hx : x ∈ ⋃ m : Fin 3, S m := by rw [hcov]; trivial
    rcases mem_iUnion.mp hx with ⟨m, hxm⟩
    by_cases hma : m = a
    · exact Or.inl (hsub (hma ▸ hxm))
    · by_cases hmc : m = c
      · exact Or.inl (hmc ▸ hxm)
      · have hmd : m = d := by
          fin_cases a <;> fin_cases c <;> fin_cases m <;>
            first | exact (hac rfl).elim | exact (hma rfl).elim | exact (hmc rfl).elim | rfl
        exact Or.inr (hmd ▸ hxm)
  intro i j hij
  by_contra hnot_li
  have hex_smul : ∃ r : ℝ, r ≠ 0 ∧ w j = r • w i := by
    rw [Fintype.linearIndependent_iff] at hnot_li
    push Not at hnot_li
    rcases hnot_li with ⟨g, hg, k₀, hgk₀⟩
    have hg01 : g 0 • w i + g 1 • w j = 0 := by simpa [Fin.sum_univ_two] using hg
    have hg1_ne : g 1 ≠ 0 := by
      intro hg1
      rw [hg1, zero_smul, add_zero] at hg01
      have hg0 : g 0 = 0 := (smul_eq_zero.mp hg01).resolve_right (hw i)
      fin_cases k₀ <;> simp_all
    have hg0_ne : g 0 ≠ 0 := by
      intro hg0
      rw [hg0, zero_smul, zero_add] at hg01
      exact hg1_ne ((smul_eq_zero.mp hg01).resolve_right (hw j))
    refine ⟨-(g 0 / g 1), neg_ne_zero.mpr (div_ne_zero hg0_ne hg1_ne), ?_⟩
    have hwj : g 1 • w j = (-g 0) • w i := by
      rw [neg_smul]
      exact eq_neg_of_add_eq_zero_right hg01
    calc w j = (g 1)⁻¹ • (g 1 • w j) := by rw [inv_smul_smul₀ hg1_ne]
      _ = (g 1)⁻¹ • ((-g 0) • w i) := by rw [hwj]
      _ = (-(g 0 / g 1)) • w i := by rw [smul_smul]; congr 1; ring
  rcases hex_smul with ⟨r, hr_ne, hwj⟩
  rcases lt_or_gt_of_ne hr_ne with hr_neg | hr_pos
  · let k : Fin 3 := -(i + j)
    have hki : k ≠ i := by
      fin_cases i <;> fin_cases j <;> first | exact (hij rfl).elim | decide
    have hkj : k ≠ j := by
      fin_cases i <;> fin_cases j <;> first | exact (hij rfl).elim | decide
    obtain ⟨x₀, hx₀⟩ : ∃ x₀ : Plane, x₀ ∉ S i ∪ S j := by
      by_contra! hall
      exact hnot2 i j (eq_univ_of_forall hall)
    simp only [S, mem_union, mem_ofPred_eq, not_or, not_lt] at hx₀
    let u : Plane := !₂[-(w i 1), w i 0]
    have hu_orth : ⟪w i, u⟫ = 0 := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
      simp [u]
      ring
    by_cases hwu : ⟪w k, u⟫ = 0
    · have hdet : w k 0 * w i 1 - w k 1 * w i 0 = 0 := by
        rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two] at hwu
        simp only [u, Matrix.cons_val_zero, Matrix.cons_val_one, star_trivial] at hwu
        linarith
      have hwi_norm : w i 0 ^ 2 + w i 1 ^ 2 ≠ 0 := by
        intro hz
        refine hw i (by
          ext m; fin_cases m
          · change w i 0 = 0; nlinarith [sq_nonneg (w i 0), sq_nonneg (w i 1)]
          · change w i 1 = 0; nlinarith [sq_nonneg (w i 0), sq_nonneg (w i 1)])
      let s : ℝ := (w k 0 * w i 0 + w k 1 * w i 1) / (w i 0 ^ 2 + w i 1 ^ 2)
      have hwk : w k = s • w i := by
        ext m; fin_cases m
        · change w k 0 = s * w i 0
          dsimp only [s]; field_simp [hwi_norm]; linear_combination w i 1 * hdet
        · change w k 1 = s * w i 1
          dsimp only [s]; field_simp [hwi_norm]; linear_combination -(w i 0) * hdet
      have hs_ne : s ≠ 0 := fun hs0 ↦ hw k (by rw [hs0, zero_smul] at hwk; exact hwk)
      rcases lt_or_gt_of_ne hs_ne with hs_neg | hs_pos
      · have hwk_wj : w k = (s / r) • w j := by
          rw [hwk, hwj, smul_smul, div_mul_cancel₀ _ hr_ne]
        rcases halfspace_subset_of_pos_smul (div_pos_of_neg_of_neg hs_neg hr_neg) hwk_wj
          with hsub | hsub
        · exact hsub_contra j k hkj.symm hsub
        · exact hsub_contra k j hkj hsub
      · rcases halfspace_subset_of_pos_smul hs_pos hwk with hsub | hsub
        · exact hsub_contra i k hki.symm hsub
        · exact hsub_contra k i hki hsub
    · let t : ℝ := -(⟪w k, x₀⟫ + b k + 1) / ⟪w k, u⟫
      let y : Plane := x₀ + t • u
      have hy_not_i : y ∉ S i := by
        simp only [S, mem_ofPred_eq, not_lt, y, inner_add_right, real_inner_smul_right,
          hu_orth, mul_zero, add_zero]
        exact hx₀.1
      have hy_not_j : y ∉ S j := by
        simp only [S, mem_ofPred_eq, not_lt, y, hwj, real_inner_smul_left, inner_add_right,
          real_inner_smul_right, hu_orth, mul_zero, add_zero]
        have : r * ⟪w i, x₀⟫ + b j = ⟪w j, x₀⟫ + b j := by rw [hwj, real_inner_smul_left]
        linarith [hx₀.2]
      have hy_not_k : y ∉ S k := by
        simp only [S, mem_ofPred_eq, not_lt, y, inner_add_right, real_inner_smul_right]
        linarith [div_mul_cancel₀ (-(⟪w k, x₀⟫ + b k + 1)) hwu]
      have hy_univ : y ∈ ⋃ m : Fin 3, S m := by rw [hcov]; trivial
      rcases mem_iUnion.mp hy_univ with ⟨m, hym⟩
      have hm_ne_i : m ≠ i := fun h ↦ hy_not_i (h ▸ hym)
      have hm_ne_j : m ≠ j := fun h ↦ hy_not_j (h ▸ hym)
      have hm_eq_k : m = k := by
        fin_cases i <;> fin_cases j <;> fin_cases m <;>
          first | exact (hij rfl).elim | exact (hm_ne_i rfl).elim | exact (hm_ne_j rfl).elim | rfl
      exact hy_not_k (hm_eq_k ▸ hym)
  · rcases halfspace_subset_of_pos_smul hr_pos hwj with hsub | hsub
    · exact hsub_contra i j hij hsub
    · exact hsub_contra j i hij.symm hsub

private noncomputable def dualPairEquiv {v₀ v₁ : Plane} (hli : LinearIndependent ℝ ![v₀, v₁]) :
    Plane ≃ₗ[ℝ] Plane :=
  let Φ : Plane →ₗ[ℝ] Plane :=
    { toFun := fun x ↦ !₂[⟪v₀, x⟫, ⟪v₁, x⟫]
      map_add' := fun x y ↦ by ext i; fin_cases i <;> simp [inner_add_right]
      map_smul' := fun r x ↦ by ext i; fin_cases i <;> simp [real_inner_smul_right] }
  have hker : LinearMap.ker Φ = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro x hx
    rw [LinearMap.mem_ker] at hx
    have h0 : ⟪v₀, x⟫ = 0 := by simpa [Φ] using congrArg (fun y ↦ y 0) hx
    have h1 : ⟪v₁, x⟫ = 0 := by simpa [Φ] using congrArg (fun y ↦ y 1) hx
    let S : Submodule ℝ Plane := Submodule.span ℝ (Set.range ![v₀, v₁])
    have hS_top : S = ⊤ := Submodule.eq_top_of_finrank_eq (by
      rw [finrank_span_eq_card hli, Fintype.card_fin, finrank_euclideanSpace_fin])
    have hxS : x ∈ S := by rw [hS_top]; trivial
    have hpair : Set.range ![v₀, v₁] = {v₀, v₁} := by ext y; simp [or_comm]
    change x ∈ Submodule.span ℝ (Set.range ![v₀, v₁]) at hxS
    rw [hpair, Submodule.mem_span_pair] at hxS
    rcases hxS with ⟨a, b, rfl⟩
    have hxx : ⟪a • v₀ + b • v₁, a • v₀ + b • v₁⟫ = 0 := by
      rw [inner_add_left, real_inner_smul_left (x := v₀), real_inner_smul_left (x := v₁),
        h0, h1, mul_zero, mul_zero, add_zero]
    exact inner_self_eq_zero.mp hxx
  LinearEquiv.ofInjectiveEndo Φ (LinearMap.ker_eq_bot.mp hker)

private lemma dualPairEquiv_apply_zero {v₀ v₁ : Plane} (hli : LinearIndependent ℝ ![v₀, v₁])
    (x : Plane) : dualPairEquiv hli x 0 = ⟪v₀, x⟫ := rfl

private lemma dualPairEquiv_apply_one {v₀ v₁ : Plane} (hli : LinearIndependent ℝ ![v₀, v₁])
    (x : Plane) : dualPairEquiv hli x 1 = ⟪v₁, x⟫ := rfl

private lemma concurrent_origin_and_pos_comb {v : Fin 3 → Plane} {b : Fin 3 → ℝ}
    (hv : ∀ k, v k ≠ 0)
    (hcov : (⋃ k : Fin 3, {x : Plane | 0 < ⟪v k, x⟫ + b k}) = univ)
    (hnot2 : ∀ k₁ k₂ : Fin 3,
      ({x : Plane | 0 < ⟪v k₁, x⟫ + b k₁} ∪ {x : Plane | 0 < ⟪v k₂, x⟫ + b k₂}) ≠ univ) :
    ∃ (o : Plane) (c₀ c₁ γ : ℝ),
      LinearIndependent ℝ ![v 0, v 1] ∧
      0 < c₀ ∧ 0 < c₁ ∧ 0 < γ ∧
      c₀ • v 0 + c₁ • v 1 + (1 : ℝ) • v 2 = 0 ∧
      {x : Plane | 0 < ⟪v 0, x⟫ + b 0} = {x : Plane | 0 < ⟪v 0, x - o⟫} ∧
      {x : Plane | 0 < ⟪v 1, x⟫ + b 1} = {x : Plane | 0 < ⟪v 1, x - o⟫} ∧
      {x : Plane | 0 < ⟪v 2, x⟫ + b 2} = {x : Plane | 0 < ⟪v 2, x - o⟫ + γ} := by
  have hli_all := pairwise_linearIndependent_of_three_cover hv hcov hnot2
  have hli01 : LinearIndependent ℝ ![v 0, v 1] := hli_all 0 1 (by decide)
  let L := dualPairEquiv hli01
  let o : Plane := L.symm !₂[-b 0, -b 1]
  have ho0 : ⟪v 0, o⟫ + b 0 = 0 := by
    have h := congrArg (fun y : Plane ↦ y 0) (L.apply_symm_apply !₂[-b 0, -b 1])
    rw [dualPairEquiv_apply_zero] at h
    simpa using add_eq_zero_iff_eq_neg.mpr h
  have ho1 : ⟪v 1, o⟫ + b 1 = 0 := by
    have h := congrArg (fun y : Plane ↦ y 1) (L.apply_symm_apply !₂[-b 0, -b 1])
    rw [dualPairEquiv_apply_one] at h
    simpa using add_eq_zero_iff_eq_neg.mpr h
  let γ : ℝ := ⟪v 2, o⟫ + b 2
  have hS0 : {x : Plane | 0 < ⟪v 0, x⟫ + b 0} = {x : Plane | 0 < ⟪v 0, x - o⟫} := by
    ext x; simp only [mem_ofPred_eq, inner_sub_right]; constructor <;> intro h <;> linarith
  have hS1 : {x : Plane | 0 < ⟪v 1, x⟫ + b 1} = {x : Plane | 0 < ⟪v 1, x - o⟫} := by
    ext x; simp only [mem_ofPred_eq, inner_sub_right]; constructor <;> intro h <;> linarith
  have hS2 : {x : Plane | 0 < ⟪v 2, x⟫ + b 2} = {x : Plane | 0 < ⟪v 2, x - o⟫ + γ} := by
    ext x; simp only [mem_ofPred_eq, inner_sub_right, γ]; constructor <;> intro h <;> linarith
  have hquad : ∀ s₀ s₁ : ℝ, 0 ≤ s₀ → 0 ≤ s₁ → 0 < ⟪v 2, L.symm !₂[-s₀, -s₁]⟫ + γ := by
    intro s₀ s₁ hs₀ hs₁
    let x : Plane := o + L.symm !₂[-s₀, -s₁]
    have hx_sub : x - o = L.symm !₂[-s₀, -s₁] := add_sub_cancel_left o _
    have hx0 : x ∉ {y : Plane | 0 < ⟪v 0, y⟫ + b 0} := by
      rw [hS0, mem_ofPred_eq, hx_sub, ← dualPairEquiv_apply_zero hli01, L.apply_symm_apply]
      simp [hs₀]
    have hx1 : x ∉ {y : Plane | 0 < ⟪v 1, y⟫ + b 1} := by
      rw [hS1, mem_ofPred_eq, hx_sub, ← dualPairEquiv_apply_one hli01, L.apply_symm_apply]
      simp [hs₁]
    have hx_univ : x ∈ ⋃ k : Fin 3, {y : Plane | 0 < ⟪v k, y⟫ + b k} := by rw [hcov]; trivial
    rcases mem_iUnion.mp hx_univ with ⟨k, hxk⟩
    fin_cases k
    · exact (hx0 hxk).elim
    · exact (hx1 hxk).elim
    · change x ∈ {y : Plane | 0 < ⟪v 2, y⟫ + b 2} at hxk
      rwa [hS2, mem_ofPred_eq, hx_sub] at hxk
  have hγ_pos : 0 < γ := by
    have h00 := hquad 0 0 le_rfl le_rfl
    have hz : (!₂[-(0 : ℝ), -(0 : ℝ)] : Plane) = 0 := by ext m; fin_cases m <;> simp
    rwa [hz, map_zero, inner_zero_right, zero_add] at h00
  have hv2_span : v 2 ∈ (⊤ : Submodule ℝ Plane) := trivial
  have htop : Submodule.span ℝ ({v 0, v 1} : Set Plane) = ⊤ := by
    have hpair : Set.range ![v 0, v 1] = {v 0, v 1} := by ext y; simp [or_comm]
    rw [← hpair]
    exact Submodule.eq_top_of_finrank_eq (by
      rw [finrank_span_eq_card hli01, Fintype.card_fin, finrank_euclideanSpace_fin])
  rw [← htop, Submodule.mem_span_pair] at hv2_span
  rcases hv2_span with ⟨α₀, α₁, hv2_eq⟩
  let c₀ : ℝ := -α₀
  let c₁ : ℝ := -α₁
  have hsum : c₀ • v 0 + c₁ • v 1 + (1 : ℝ) • v 2 = 0 := by
    dsimp [c₀, c₁]; rw [← hv2_eq, one_smul, neg_smul, neg_smul]; abel
  have hv2_inner : ∀ y : Plane, ⟪v 2, y⟫ = -c₀ * ⟪v 0, y⟫ - c₁ * ⟪v 1, y⟫ := fun y ↦ by
    rw [← hv2_eq, inner_add_left, real_inner_smul_left, real_inner_smul_left]
    dsimp [c₀, c₁]; ring
  have hquad' : ∀ s₀ s₁ : ℝ, 0 ≤ s₀ → 0 ≤ s₁ → 0 < c₀ * s₀ + c₁ * s₁ + γ := by
    intro s₀ s₁ hs₀ hs₁
    have hq := hquad s₀ s₁ hs₀ hs₁
    have h0 := congrArg (fun y : Plane ↦ y 0) (L.apply_symm_apply !₂[-s₀, -s₁])
    have h1 := congrArg (fun y : Plane ↦ y 1) (L.apply_symm_apply !₂[-s₀, -s₁])
    rw [dualPairEquiv_apply_zero] at h0
    rw [dualPairEquiv_apply_one] at h1
    change ⟪v 0, L.symm !₂[-s₀, -s₁]⟫ = -s₀ at h0
    change ⟪v 1, L.symm !₂[-s₀, -s₁]⟫ = -s₁ at h1
    rw [hv2_inner, h0, h1] at hq
    linarith
  have hc₀_nonneg : 0 ≤ c₀ := by
    by_contra hc₀_neg
    have hnc : 0 < -c₀ := neg_pos.mpr (not_le.mp hc₀_neg)
    have hq := hquad' ((γ + 1) / (-c₀)) 0 (div_nonneg (by linarith) hnc.le) le_rfl
    linarith [mul_div_cancel₀ (γ + 1) hnc.ne']
  have hc₁_nonneg : 0 ≤ c₁ := by
    by_contra hc₁_neg
    have hnc : 0 < -c₁ := neg_pos.mpr (not_le.mp hc₁_neg)
    have hq := hquad' 0 ((γ + 1) / (-c₁)) le_rfl (div_nonneg (by linarith) hnc.le)
    linarith [mul_div_cancel₀ (γ + 1) hnc.ne']
  have hc₀_ne : c₀ ≠ 0 := fun hc₀0 ↦ by
    have hv2_v1 : v 2 = (-c₁) • v 1 := by
      rw [← hv2_eq]; dsimp [c₀, c₁] at hc₀0 ⊢
      rw [(by linarith : α₀ = 0), zero_smul, zero_add, neg_neg]
    have hli12 := Fintype.linearIndependent_iff.mp (hli_all 1 2 (by decide)) ![c₁, 1] (by
      simp [Fin.sum_univ_two, hv2_v1]) 1
    norm_num at hli12
  have hc₁_ne : c₁ ≠ 0 := fun hc₁0 ↦ by
    have hv2_v0 : v 2 = (-c₀) • v 0 := by
      rw [← hv2_eq]; dsimp [c₀, c₁] at hc₁0 ⊢
      rw [(by linarith : α₁ = 0), zero_smul, add_zero, neg_neg]
    have hli02 := Fintype.linearIndependent_iff.mp (hli_all 0 2 (by decide)) ![c₀, 1] (by
      simp [Fin.sum_univ_two, hv2_v0]) 1
    norm_num at hli02
  exact ⟨o, c₀, c₁, γ, hli01, lt_of_le_of_ne hc₀_nonneg hc₀_ne.symm,
    lt_of_le_of_ne hc₁_nonneg hc₁_ne.symm, hγ_pos, hsum, hS0, hS1, hS2⟩

private lemma origin_mem_interior_of_uncovered_pos {A : Set Plane} (hconv : Convex ℝ A)
    {v : Fin 3 → Plane} (hv : ∀ k, v k ≠ 0) (hli : LinearIndependent ℝ ![v 0, v 1])
    {o : Plane} {c₀ c₁ γ : ℝ} (hc₀ : 0 < c₀) (hc₁ : 0 < c₁) (hγ : 0 < γ)
    (hsum : c₀ • v 0 + c₁ • v 1 + (1 : ℝ) • v 2 = 0)
    {G' : Fin 3 → Set Plane}
    (hG0 : G' 0 = {x : Plane | 0 < ⟪v 0, x - o⟫})
    (hG1 : G' 1 = {x : Plane | 0 < ⟪v 1, x - o⟫})
    (hG2 : G' 2 = {x : Plane | 0 < ⟪v 2, x - o⟫ + γ})
    (hno2 : ∀ k₁ k₂ : Fin 3, volume (A \ (G' k₁ ∪ G' k₂)) ≠ 0) :
    o ∈ interior A := by
  have hv2_inner : ∀ y : Plane, ⟪v 2, y⟫ = -(c₀ * ⟪v 0, y⟫ + c₁ * ⟪v 1, y⟫) := fun y ↦ by
    have h := congrArg (fun z : Plane ↦ ⟪z, y⟫) hsum
    simp only [inner_add_left, real_inner_smul_left, one_mul, inner_zero_left] at h
    linarith
  let Z : Set Plane := {x | ⟪v 0, x - o⟫ = 0} ∪ {x | ⟪v 1, x - o⟫ = 0}
  have hZ0 : volume Z = 0 := by
    rw [← le_zero_iff]
    calc volume Z ≤ volume {x : Plane | ⟪v 0, x - o⟫ = 0} +
          volume {x : Plane | ⟪v 1, x - o⟫ = 0} := measure_union_le _ _
      _ = 0 := by
        rw [volume_inner_sub_eq_zero (hv 0) o, volume_inner_sub_eq_zero (hv 1) o, add_zero]
  have hex_off : ∀ k₁ k₂ : Fin 3, ∃ p ∈ A \ (G' k₁ ∪ G' k₂), p ∉ Z := fun k₁ k₂ ↦ by
    by_contra! hsub
    exact hno2 k₁ k₂ (measure_mono_null hsub hZ0)
  obtain ⟨p₀, hp₀, hp₀Z⟩ := hex_off 1 2
  obtain ⟨p₁, hp₁, hp₁Z⟩ := hex_off 0 2
  obtain ⟨p₂, hp₂, hp₂Z⟩ := hex_off 0 1
  simp only [Z, mem_union, mem_ofPred_eq, not_or] at hp₀Z hp₁Z hp₂Z
  have hp₀_1 : ⟪v 1, p₀ - o⟫ < 0 :=
    lt_of_le_of_ne (by simpa [hG1] using fun h ↦ hp₀.2 (Or.inl h)) hp₀Z.2
  have hp₀_2 : ⟪v 2, p₀ - o⟫ + γ ≤ 0 := by simpa [hG2] using fun h ↦ hp₀.2 (Or.inr h)
  have hp₀_comb : γ ≤ c₀ * ⟪v 0, p₀ - o⟫ + c₁ * ⟪v 1, p₀ - o⟫ := by
    rw [hv2_inner] at hp₀_2; linarith
  have hp₀_0 : 0 < ⟪v 0, p₀ - o⟫ := pos_of_mul_pos_right (by nlinarith : 0 < c₀ * _) hc₀.le
  have hp₁_0 : ⟪v 0, p₁ - o⟫ < 0 :=
    lt_of_le_of_ne (by simpa [hG0] using fun h ↦ hp₁.2 (Or.inl h)) hp₁Z.1
  have hp₁_2 : ⟪v 2, p₁ - o⟫ + γ ≤ 0 := by simpa [hG2] using fun h ↦ hp₁.2 (Or.inr h)
  have hp₁_comb : γ ≤ c₀ * ⟪v 0, p₁ - o⟫ + c₁ * ⟪v 1, p₁ - o⟫ := by
    rw [hv2_inner] at hp₁_2; linarith
  have hp₁_1 : 0 < ⟪v 1, p₁ - o⟫ := pos_of_mul_pos_right (by nlinarith : 0 < c₁ * _) hc₁.le
  have hp₂_0 : ⟪v 0, p₂ - o⟫ < 0 :=
    lt_of_le_of_ne (by simpa [hG0] using fun h ↦ hp₂.2 (Or.inl h)) hp₂Z.1
  have hp₂_1 : ⟪v 1, p₂ - o⟫ < 0 :=
    lt_of_le_of_ne (by simpa [hG1] using fun h ↦ hp₂.2 (Or.inr h)) hp₂Z.2
  let a₀ : ℝ := ⟪v 0, p₀ - o⟫
  let b₀ : ℝ := -⟪v 1, p₀ - o⟫
  let a₁ : ℝ := -⟪v 0, p₁ - o⟫
  let b₁ : ℝ := ⟪v 1, p₁ - o⟫
  let a₂ : ℝ := -⟪v 0, p₂ - o⟫
  let b₂ : ℝ := -⟪v 1, p₂ - o⟫
  have ha₀ : 0 < a₀ := hp₀_0
  have hb₀ : 0 < b₀ := neg_pos.mpr hp₀_1
  have ha₁ : 0 < a₁ := neg_pos.mpr hp₁_0
  have hb₁ : 0 < b₁ := hp₁_1
  have ha₂ : 0 < a₂ := neg_pos.mpr hp₂_0
  have hb₂ : 0 < b₂ := neg_pos.mpr hp₂_1
  have hdet_pos : 0 < a₀ * b₁ - b₀ * a₁ := by
    have hmul : (c₁ * b₀) * (c₀ * a₁) < (c₀ * a₀) * (c₁ * b₁) :=
      mul_lt_mul'' (by dsimp [a₀, b₀]; linarith) (by dsimp [a₁, b₁]; linarith)
        (by positivity) (by positivity)
    exact pos_of_mul_pos_right (by linarith : 0 < (c₀ * c₁) * (a₀ * b₁ - b₀ * a₁))
      (mul_pos hc₀ hc₁).le
  let w₀ : ℝ := b₁ * a₂ + a₁ * b₂
  let w₁ : ℝ := b₀ * a₂ + a₀ * b₂
  let w₂ : ℝ := a₀ * b₁ - b₀ * a₁
  have hw₀ : 0 < w₀ := by positivity
  have hw₁ : 0 < w₁ := by positivity
  have hw₂ : 0 < w₂ := hdet_pos
  let W : ℝ := w₀ + w₁ + w₂
  have hW : 0 < W := by positivity
  let f₀ : Plane → ℝ := fun x ↦
    w₀ + ((b₁ + b₂) * ⟪v 0, x - o⟫ + (a₁ - a₂) * ⟪v 1, x - o⟫)
  let f₁ : Plane → ℝ := fun x ↦
    w₁ + ((b₀ - b₂) * ⟪v 0, x - o⟫ + (a₀ + a₂) * ⟪v 1, x - o⟫)
  let f₂ : Plane → ℝ := fun x ↦
    w₂ - ((b₀ + b₁) * ⟪v 0, x - o⟫ + (a₀ + a₁) * ⟪v 1, x - o⟫)
  have hcont_i0 : Continuous (fun x : Plane ↦ ⟪v 0, x - o⟫) :=
    continuous_const.inner (continuous_id.sub continuous_const)
  have hcont_i1 : Continuous (fun x : Plane ↦ ⟪v 1, x - o⟫) :=
    continuous_const.inner (continuous_id.sub continuous_const)
  have hcont₀ : Continuous f₀ :=
    continuous_const.add ((continuous_const.mul hcont_i0).add (continuous_const.mul hcont_i1))
  have hcont₁ : Continuous f₁ :=
    continuous_const.add ((continuous_const.mul hcont_i0).add (continuous_const.mul hcont_i1))
  have hcont₂ : Continuous f₂ :=
    continuous_const.sub ((continuous_const.mul hcont_i0).add (continuous_const.mul hcont_i1))
  let U : Set Plane := {x | 0 < f₀ x} ∩ ({x | 0 < f₁ x} ∩ {x | 0 < f₂ x})
  have hU_open : IsOpen U :=
    (isOpen_lt continuous_const hcont₀).inter
      ((isOpen_lt continuous_const hcont₁).inter (isOpen_lt continuous_const hcont₂))
  have ho_mem_U : o ∈ U :=
    ⟨by change 0 < f₀ o; simp [f₀, hw₀],
     by change 0 < f₁ o; simp [f₁, hw₁],
     by change 0 < f₂ o; simp [f₂, hw₂]⟩
  refine mem_interior.mpr ⟨U, fun x hxU ↦ ?_, hU_open, ho_mem_U⟩
  let α : Fin 3 → ℝ := ![f₀ x / W, f₁ x / W, f₂ x / W]
  let pts : Fin 3 → Plane := ![p₀, p₁, p₂]
  have hα_nonneg : ∀ k ∈ (Finset.univ : Finset (Fin 3)), 0 ≤ α k := fun k _ ↦ by
    fin_cases k
    · exact div_nonneg hxU.1.le hW.le
    · exact div_nonneg hxU.2.1.le hW.le
    · exact div_nonneg hxU.2.2.le hW.le
  have hα_sum : ∑ k : Fin 3, α k = 1 := by
    rw [Fin.sum_univ_three]
    change f₀ x / W + f₁ x / W + f₂ x / W = 1
    field_simp [hW.ne']
    dsimp only [f₀, f₁, f₂, W]
    ring
  have hpts_mem : ∀ k ∈ (Finset.univ : Finset (Fin 3)), pts k ∈ A := fun k _ ↦ by
    fin_cases k
    · exact hp₀.1
    · exact hp₁.1
    · exact hp₂.1
  have hcomb_mem : (∑ k : Fin 3, α k • pts k) ∈ A := hconv.sum_mem hα_nonneg hα_sum hpts_mem
  suffices hsub_eq : (∑ k : Fin 3, α k • pts k) - o = x - o by
    rwa [sub_left_inj.mp hsub_eq] at hcomb_mem
  have hshift : (∑ k : Fin 3, α k • pts k) - o =
      α 0 • (p₀ - o) + α 1 • (p₁ - o) + α 2 • (p₂ - o) := by
    rw [Fin.sum_univ_three]
    change (α 0 • p₀ + α 1 • p₁ + α 2 • p₂) - o =
      α 0 • (p₀ - o) + α 1 • (p₁ - o) + α 2 • (p₂ - o)
    have ho_sum : o = α 0 • o + α 1 • o + α 2 • o := by
      have h1 := hα_sum; rw [Fin.sum_univ_three] at h1
      rw [← add_smul, ← add_smul, h1, one_smul]
    conv_lhs => rw [ho_sum]
    simp only [smul_sub]; abel
  rw [hshift]
  let L := dualPairEquiv hli
  apply L.injective
  ext m; fin_cases m
  · change L (α 0 • (p₀ - o) + α 1 • (p₁ - o) + α 2 • (p₂ - o)) 0 = L (x - o) 0
    simp only [L, dualPairEquiv_apply_zero, inner_add_right, real_inner_smul_right]
    have lp1 : ⟪v 0, p₁ - o⟫ = -a₁ := by dsimp only [a₁]; ring
    have lp2 : ⟪v 0, p₂ - o⟫ = -a₂ := by dsimp only [a₂]; ring
    rw [show ⟪v 0, p₀ - o⟫ = a₀ from rfl, lp1, lp2]
    change (f₀ x / W) * a₀ + (f₁ x / W) * (-a₁) + (f₂ x / W) * (-a₂) = ⟪v 0, x - o⟫
    field_simp [hW.ne']; dsimp only [f₀, f₁, f₂, W, w₀, w₁, w₂]; ring
  · change L (α 0 • (p₀ - o) + α 1 • (p₁ - o) + α 2 • (p₂ - o)) 1 = L (x - o) 1
    simp only [L, dualPairEquiv_apply_one, inner_add_right, real_inner_smul_right]
    have lp0 : ⟪v 1, p₀ - o⟫ = -b₀ := by dsimp only [b₀]; ring
    have lp2 : ⟪v 1, p₂ - o⟫ = -b₂ := by dsimp only [b₂]; ring
    rw [lp0, show ⟪v 1, p₁ - o⟫ = b₁ from rfl, lp2]
    change (f₀ x / W) * (-b₀) + (f₁ x / W) * b₁ + (f₂ x / W) * (-b₂) = ⟪v 1, x - o⟫
    field_simp [hW.ne']; dsimp only [f₀, f₁, f₂, W, w₀, w₁, w₂]; ring

private lemma sector_volume_relations {A : Set Plane} (hcomp : IsCompact A)
    {v : Fin 3 → Plane} (hv : ∀ k, v k ≠ 0) {c : Fin 3 → ℝ} (hc : ∀ k, 0 < c k)
    (hsum : c 0 • v 0 + c 1 • v 1 + c 2 • v 2 = 0) {o : Plane} {γ : ℝ} (hγ : 0 < γ)
    {G' : Fin 3 → Set Plane}
    (hG0 : G' 0 = {x : Plane | 0 < ⟪v 0, x - o⟫})
    (hG1 : G' 1 = {x : Plane | 0 < ⟪v 1, x - o⟫})
    (hG2 : G' 2 = {x : Plane | 0 < ⟪v 2, x - o⟫ + γ})
    {β : ℝ} (hvol : ∀ k : Fin 3, volume.real (A ∩ G' k) ≤ β) :
    (∀ j : Fin 3,
      volume.real (A \ (G' (j + 1) ∪ G' (j + 2))) ≤
        volume.real (A ∩ Convex.singleSector o v j)) ∧
    (∀ j : Fin 3,
      volume.real (A ∩ Convex.doubleSector o v j) ≤
        volume.real (A ∩ G' (j + 1) ∩ G' (j + 2))) ∧
    ∑ j : Fin 3,
      (volume.real (A ∩ Convex.singleSector o v j) +
        2 * volume.real (A ∩ Convex.doubleSector o v j)) ≤ 3 * β := by
  have hfinA : volume A ≠ ⊤ := hcomp.measure_lt_top.ne
  let H : Fin 3 → Set Plane := fun k ↦ {x : Plane | 0 < ⟪v k, x - o⟫}
  have hH_sub_G : ∀ k : Fin 3, H k ⊆ G' k := fun k x hx ↦ by
    simp only [H, mem_ofPred_eq] at hx
    fin_cases k
    · change x ∈ G' 0; rwa [hG0]
    · change x ∈ G' 1; rwa [hG1]
    · change x ∈ G' 2; rw [hG2]; change 0 < ⟪v 2, x - o⟫ + γ
      change 0 < ⟪v 2, x - o⟫ at hx; linarith
  let Z : Set Plane :=
    {x | ⟪v 0, x - o⟫ = 0} ∪ {x | ⟪v 1, x - o⟫ = 0} ∪ {x | ⟪v 2, x - o⟫ = 0}
  have hZ_null : volume Z = 0 := by
    rw [← le_zero_iff]
    calc volume Z ≤ volume ({x | ⟪v 0, x - o⟫ = 0} ∪ {x | ⟪v 1, x - o⟫ = 0}) +
          volume {x | ⟪v 2, x - o⟫ = 0} := measure_union_le _ _
      _ ≤ (volume {x | ⟪v 0, x - o⟫ = 0} + volume {x | ⟪v 1, x - o⟫ = 0}) +
          volume {x | ⟪v 2, x - o⟫ = 0} := by gcongr; exact measure_union_le _ _
      _ = 0 := by
        rw [volume_inner_sub_eq_zero (hv 0) o, volume_inner_sub_eq_zero (hv 1) o,
          volume_inner_sub_eq_zero (hv 2) o, add_zero, add_zero]
  have hcomb_zero : ∀ x : Plane,
      c 0 * ⟪v 0, x - o⟫ + c 1 * ⟪v 1, x - o⟫ + c 2 * ⟪v 2, x - o⟫ = 0 := fun x ↦ by
    simpa [inner_add_left, real_inner_smul_left] using congrArg (fun z : Plane ↦ ⟪z, x - o⟫) hsum
  refine ⟨fun j ↦ ?_, fun j ↦ ?_, ?_⟩
  · have hsub : A \ (G' (j + 1) ∪ G' (j + 2)) ⊆ (A ∩ Convex.singleSector o v j) ∪ Z := by
      intro x ⟨hxA, hxnot⟩
      by_cases hxZ : x ∈ Z
      · exact Or.inr hxZ
      · refine Or.inl ⟨hxA, (Convex.mem_singleSector_iff o v j x).mpr ?_⟩
        have hxH1 : ⟪v (j + 1), x - o⟫ ≤ 0 :=
          not_lt.mp fun h : 0 < _ ↦ hxnot (Or.inl (hH_sub_G (j + 1) h))
        have hxH2 : ⟪v (j + 2), x - o⟫ ≤ 0 :=
          not_lt.mp fun h : 0 < _ ↦ hxnot (Or.inr (hH_sub_G (j + 2) h))
        simp only [Z, mem_union, mem_ofPred_eq, not_or] at hxZ
        have hlt1 : ⟪v (j + 1), x - o⟫ < 0 := by
          fin_cases j <;> exact lt_of_le_of_ne hxH1 (by simp [hxZ.1.1, hxZ.1.2, hxZ.2])
        have hlt2 : ⟪v (j + 2), x - o⟫ < 0 := by
          fin_cases j <;> exact lt_of_le_of_ne hxH2 (by simp [hxZ.1.1, hxZ.1.2, hxZ.2])
        have hcz := hcomb_zero x
        have hc0 := hc 0; have hc1 := hc 1; have hc2 := hc 2
        have hgt0 : 0 < ⟪v j, x - o⟫ := by
          fin_cases j
          · change ⟪v 1, x - o⟫ < 0 at hlt1; change ⟪v 2, x - o⟫ < 0 at hlt2
            exact pos_of_mul_pos_right (by nlinarith : 0 < c 0 * ⟪v 0, x - o⟫) hc0.le
          · change ⟪v 2, x - o⟫ < 0 at hlt1; change ⟪v 0, x - o⟫ < 0 at hlt2
            exact pos_of_mul_pos_right (by nlinarith : 0 < c 1 * ⟪v 1, x - o⟫) hc1.le
          · change ⟪v 0, x - o⟫ < 0 at hlt1; change ⟪v 1, x - o⟫ < 0 at hlt2
            exact pos_of_mul_pos_right (by nlinarith : 0 < c 2 * ⟪v 2, x - o⟫) hc2.le
        exact ⟨hgt0, hlt1, hlt2⟩
    have hvol_le : volume (A \ (G' (j + 1) ∪ G' (j + 2))) ≤
        volume (A ∩ Convex.singleSector o v j) := by
      calc volume (A \ (G' (j + 1) ∪ G' (j + 2)))
          ≤ volume ((A ∩ Convex.singleSector o v j) ∪ Z) := measure_mono hsub
        _ ≤ volume (A ∩ Convex.singleSector o v j) + volume Z := measure_union_le _ _
        _ = volume (A ∩ Convex.singleSector o v j) := by rw [hZ_null, add_zero]
    exact ENNReal.toReal_mono (ne_top_of_le_ne_top hfinA (measure_mono inter_subset_left)) hvol_le
  · refine ENNReal.toReal_mono
      (ne_top_of_le_ne_top hfinA (measure_mono (inter_subset_left.trans inter_subset_left)))
      (measure_mono fun x ⟨hxA, hxd⟩ ↦ ?_)
    rw [Convex.mem_doubleSector_iff] at hxd
    exact ⟨⟨hxA, hH_sub_G (j + 1) hxd.2.1⟩, hH_sub_G (j + 2) hxd.2.2⟩
  · have hper_k : ∀ k : Fin 3,
        volume.real (A ∩ Convex.singleSector o v k) +
          volume.real (A ∩ Convex.doubleSector o v (k + 1)) +
          volume.real (A ∩ Convex.doubleSector o v (k + 2)) ≤
          volume.real (A ∩ G' k) := fun k ↦ by
      let S₀ := A ∩ Convex.singleSector o v k
      let D₁ := A ∩ Convex.doubleSector o v (k + 1)
      let D₂ := A ∩ Convex.doubleSector o v (k + 2)
      have hdisj01 : Disjoint S₀ D₁ := Set.disjoint_left.mpr fun x hx0 hx1 ↦ by
        have h0 := (Convex.mem_singleSector_iff o v k x).mp hx0.2
        have h1 := (Convex.mem_doubleSector_iff o v (k + 1) x).mp hx1.2
        exact lt_irrefl _ (h0.2.2.trans (by fin_cases k <;> exact h1.2.1))
      have hdisj01_2 : Disjoint (S₀ ∪ D₁) D₂ := Set.disjoint_left.mpr fun x hx01 hx2 ↦ by
        have h2 := (Convex.mem_doubleSector_iff o v (k + 2) x).mp hx2.2
        have hgt2 : 0 < ⟪v (k + 1), x - o⟫ := by fin_cases k <;> exact h2.2.2
        rcases hx01 with hx0 | hx1
        · exact lt_irrefl _ (((Convex.mem_singleSector_iff o v k x).mp hx0.2).2.1.trans hgt2)
        · exact lt_irrefl _ (((Convex.mem_doubleSector_iff o v (k + 1) x).mp hx1.2).1.trans hgt2)
      have hmeasD₁ : MeasurableSet D₁ :=
        hcomp.isClosed.measurableSet.inter (Convex.measurableSet_doubleSector o v (k + 1))
      have hmeasD₂ : MeasurableSet D₂ :=
        hcomp.isClosed.measurableSet.inter (Convex.measurableSet_doubleSector o v (k + 2))
      have hfinS₀ : volume S₀ ≠ ⊤ := ne_top_of_le_ne_top hfinA (measure_mono inter_subset_left)
      have hfinD₁ : volume D₁ ≠ ⊤ := ne_top_of_le_ne_top hfinA (measure_mono inter_subset_left)
      have hfinD₂ : volume D₂ ≠ ⊤ := ne_top_of_le_ne_top hfinA (measure_mono inter_subset_left)
      have hfin01 : volume (S₀ ∪ D₁) ≠ ⊤ :=
        ne_top_of_le_ne_top hfinA (measure_mono (union_subset inter_subset_left inter_subset_left))
      have hu1 : volume.real (S₀ ∪ D₁ ∪ D₂) =
          volume.real S₀ + volume.real D₁ + volume.real D₂ := by
        rw [measureReal_union hdisj01_2 hmeasD₂ hfin01 hfinD₂,
          measureReal_union hdisj01 hmeasD₁ hfinS₀ hfinD₁]
      have hsub_k : S₀ ∪ D₁ ∪ D₂ ⊆ A ∩ G' k := by
        rintro x ((hx0 | hx1) | hx2)
        · exact ⟨hx0.1, hH_sub_G k ((Convex.mem_singleSector_iff o v k x).mp hx0.2).1⟩
        · refine ⟨hx1.1, hH_sub_G k ?_⟩
          have h1 := (Convex.mem_doubleSector_iff o v (k + 1) x).mp hx1.2
          fin_cases k <;> exact h1.2.2
        · refine ⟨hx2.1, hH_sub_G k ?_⟩
          have h2 := (Convex.mem_doubleSector_iff o v (k + 2) x).mp hx2.2
          fin_cases k <;> exact h2.2.1
      rw [← hu1]
      exact ENNReal.toReal_mono (ne_top_of_le_ne_top hfinA (measure_mono inter_subset_left))
        (measure_mono hsub_k)
    have hk0 := (hper_k 0).trans (hvol 0)
    have hk1 := (hper_k 1).trans (hvol 1)
    have hk2 := (hper_k 2).trans (hvol 2)
    rw [Fin.sum_univ_three]
    change (volume.real (A ∩ Convex.singleSector o v 0) +
        volume.real (A ∩ Convex.doubleSector o v 1) +
        volume.real (A ∩ Convex.doubleSector o v 2)) ≤ β at hk0
    change (volume.real (A ∩ Convex.singleSector o v 1) +
        volume.real (A ∩ Convex.doubleSector o v 2) +
        volume.real (A ∩ Convex.doubleSector o v 0)) ≤ β at hk1
    change (volume.real (A ∩ Convex.singleSector o v 2) +
        volume.real (A ∩ Convex.doubleSector o v 0) +
        volume.real (A ∩ Convex.doubleSector o v 1)) ≤ β at hk2
    linarith

private lemma exists_sector_sq_le_mul {β : ℝ} (hβ : 0 < β) {σ τ : Fin 3 → ℝ}
    (hpos : ∀ j : Fin 3, 0 < σ j ∧ 0 < τ j)
    (hmult : ∑ j : Fin 3, (σ j + 2 * τ j) ≤ 3 * β)
    (htsin : 3 / 2 ≤ ∑ j : Fin 3, τ j / σ j) :
    ∃ j : Fin 3, σ j ^ 2 ≤ β * τ j := by
  by_contra! hgt
  let ρ : Fin 3 → ℝ := fun j ↦ τ j / σ j
  have hρ_sum : 3 / 2 ≤ ρ 0 + ρ 1 + ρ 2 := by simpa [ρ, Fin.sum_univ_three] using htsin
  have hcs : 3 / 4 ≤ ρ 0 ^ 2 + ρ 1 ^ 2 + ρ 2 ^ 2 := by
    have hsq : 0 ≤ (ρ 0 - ρ 1) ^ 2 + (ρ 1 - ρ 2) ^ 2 + (ρ 2 - ρ 0) ^ 2 := by positivity
    have hsum_sq : (9 : ℝ) / 4 ≤ (ρ 0 + ρ 1 + ρ 2) ^ 2 := by nlinarith
    nlinarith
  have hterm : ∀ j : Fin 3, β * (ρ j + 2 * ρ j ^ 2) < σ j + 2 * τ j := fun j ↦ by
    have hσ : 0 < σ j := (hpos j).1
    have hρ_pos : 0 < ρ j := div_pos (hpos j).2 hσ
    have hτ_eq : τ j = ρ j * σ j := (div_mul_cancel₀ (τ j) hσ.ne').symm
    have hβρ : β * ρ j < σ j := by
      have h1 : β * (ρ j * σ j) < σ j ^ 2 := by rw [← hτ_eq]; exact hgt j
      nlinarith
    calc β * (ρ j + 2 * ρ j ^ 2)
        = (β * ρ j) * (1 + 2 * ρ j) := by ring
      _ < σ j * (1 + 2 * ρ j) := mul_lt_mul_of_pos_right hβρ (by positivity)
      _ = σ j + 2 * τ j := by rw [hτ_eq]; ring
  rw [Fin.sum_univ_three] at hmult
  have hlow : 3 * β ≤ β * ((ρ 0 + ρ 1 + ρ 2) + 2 * (ρ 0 ^ 2 + ρ 1 ^ 2 + ρ 2 ^ 2)) := by nlinarith
  linarith [hterm 0, hterm 1, hterm 2]

/-- Set-carrier form of the planar covering lemma (`\label{lem:covering}`): if `A ⊆ ℝ²` is a
nonempty compact convex set covered by open halfplanes `G 0, …, G (m - 1)` each capturing area at
most `β > 0` of `A`, then some pair `r, s` (possibly equal) satisfies
`|A \ (G r ∪ G s)| ^ 2 ≤ β * |A ∩ G r ∩ G s|`. -/
theorem covering_lemma_set {A : Set (EuclideanSpace ℝ (Fin 2))}
    (hconv : Convex ℝ A) (hcomp : IsCompact A) (hne : A.Nonempty)
    {β : ℝ} (hβ : 0 < β) {m : ℕ} (G : Fin m → Set (EuclideanSpace ℝ (Fin 2)))
    (hG : ∀ j : Fin m, IsOpenHalfspace (G j))
    (hcov : A ⊆ ⋃ j : Fin m, G j)
    (hvol : ∀ j : Fin m, volume.real (A ∩ G j) ≤ β) :
    ∃ r s : Fin m,
      volume.real (A \ (G r ∪ G s)) ^ 2 ≤ β * volume.real (A ∩ G r ∩ G s) := by
  by_cases hdeg : ∃ r s : Fin m, volume (A \ (G r ∪ G s)) = 0
  · rcases hdeg with ⟨r, s, hrs⟩
    refine ⟨r, s, ?_⟩
    have h0 : volume.real (A \ (G r ∪ G s)) = 0 := by simp [Measure.real, hrs]
    rw [h0, sq, mul_zero]
    exact mul_nonneg hβ.le ENNReal.toReal_nonneg
  · push Not at hdeg
    obtain ⟨idx, hcov3, hno2_3⟩ := helly_three_halfplanes hconv hne G hG hcov hdeg
    let G' : Fin 3 → Set Plane := fun k ↦ G (idx k)
    have hopen3 : ∀ k : Fin 3, ∃ (v : Plane) (b : ℝ),
        v ≠ 0 ∧ G' k = {x : Plane | 0 < ⟪v, x⟫ + b} := fun k ↦ by
      rcases (isOpenHalfspace_def (G' k)).mp (hG (idx k)) with ⟨u, d, hu, hGk⟩
      refine ⟨-u, d, neg_ne_zero.mpr hu, ?_⟩
      rw [hGk]; ext x; simp only [mem_ofPred_eq, inner_neg_left]
      exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
    choose v hv_ex using hopen3
    choose b hv hG'_eq using hv_ex
    have hcov_vb : (⋃ k : Fin 3, {x : Plane | 0 < ⟪v k, x⟫ + b k}) = univ := by
      simpa only [← hG'_eq] using hcov3
    have hnot2_vb : ∀ k₁ k₂ : Fin 3,
        ({x : Plane | 0 < ⟪v k₁, x⟫ + b k₁} ∪ {x : Plane | 0 < ⟪v k₂, x⟫ + b k₂}) ≠ univ := by
      intro k₁ k₂ huniv
      rw [← hG'_eq k₁, ← hG'_eq k₂] at huniv
      have hemp : A \ (G' k₁ ∪ G' k₂) = ∅ := by rw [huniv, sdiff_univ]
      exact hno2_3 k₁ k₂ (by rw [hemp, measure_empty])
    obtain ⟨o, c₀, c₁, γ, hli, hc₀, hc₁, hγ, hsum, hS0, hS1, hS2⟩ :=
      concurrent_origin_and_pos_comb hv hcov_vb hnot2_vb
    have hG0 : G' 0 = {x : Plane | 0 < ⟪v 0, x - o⟫} := (hG'_eq 0).trans hS0
    have hG1 : G' 1 = {x : Plane | 0 < ⟪v 1, x - o⟫} := (hG'_eq 1).trans hS1
    have hG2 : G' 2 = {x : Plane | 0 < ⟪v 2, x - o⟫ + γ} := (hG'_eq 2).trans hS2
    have ho : o ∈ interior A :=
      origin_mem_interior_of_uncovered_pos hconv hv hli hc₀ hc₁ hγ hsum hG0 hG1 hG2 hno2_3
    let c : Fin 3 → ℝ := ![c₀, c₁, 1]
    have hc : ∀ k : Fin 3, 0 < c k := fun k ↦ by fin_cases k <;> simp [c, hc₀, hc₁]
    obtain ⟨hpos, htsin⟩ :=
      Convex.tsintsifas_sector_ratio_sum finrank_euclideanSpace_fin hconv hcomp ho
        (v := v) (c := c) hc hsum hli
    obtain ⟨hle_uncov, hge_inter, hmult⟩ :=
      sector_volume_relations hcomp hv hc hsum hγ hG0 hG1 hG2 (fun k ↦ hvol (idx k))
    obtain ⟨j, hj⟩ := exists_sector_sq_le_mul hβ hpos hmult htsin
    refine ⟨idx (j + 1), idx (j + 2), ?_⟩
    exact ((pow_le_pow_left₀ ENNReal.toReal_nonneg (hle_uncov j) 2).trans hj).trans
      (mul_le_mul_of_nonneg_left (hge_inter j) hβ.le)

/-- **Planar Covering Lemma** (`\label{lem:covering}`): let `A` be a planar convex body, `β > 0`,
and `G 0, …, G (m - 1)` open halfplanes covering `A` with `|A ∩ G j| ≤ β` for all `j`. Then there
exist `r, s : Fin m` (possibly equal) such that `σ ^ 2 ≤ β * τ`, where `σ = |A \ (G r ∪ G s)|` and
`τ = |A ∩ G r ∩ G s|`. -/
theorem covering_lemma (A : ConvexBody (EuclideanSpace ℝ (Fin 2)))
    {β : ℝ} (hβ : 0 < β) {m : ℕ} (G : Fin m → Set (EuclideanSpace ℝ (Fin 2)))
    (hG : ∀ j : Fin m, IsOpenHalfspace (G j))
    (hcov : (A : Set (EuclideanSpace ℝ (Fin 2))) ⊆ ⋃ j : Fin m, G j)
    (hvol : ∀ j : Fin m, volume.real ((A : Set (EuclideanSpace ℝ (Fin 2))) ∩ G j) ≤ β) :
    ∃ r s : Fin m,
      volume.real ((A : Set (EuclideanSpace ℝ (Fin 2))) \ (G r ∪ G s)) ^ 2 ≤
        β * volume.real ((A : Set (EuclideanSpace ℝ (Fin 2))) ∩ G r ∩ G s) :=
  covering_lemma_set A.convex A.isCompact A.nonempty hβ G hG hcov hvol

end Papers.arxiv_2609_32953
