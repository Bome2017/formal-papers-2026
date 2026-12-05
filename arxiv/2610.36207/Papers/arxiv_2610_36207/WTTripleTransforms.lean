/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Carter, Kevin O'Bryant, Terence Tao,
   "On the diameter and distribution of Sidon sets", arXiv:2610.36207,
   https://arxiv.org/abs/2610.36207. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_36207.WTTriple

/-!
# WT-Triple Witness Transformations and the Classic `(1, 1, 1)` Witness

Formalization of WT-triple witness transformations — table stretching,
monotonicity in the window width `υ`, and scale-slide parameter rescaling
— together with the explicit Erdős--Turán strong WT-triple witness `(1, 1, 1)`
for `arXiv:2610.36207`.

## Main declarations

* `Papers.arxiv_2610_36207.stretchTable`,
  `Papers.arxiv_2610_36207.IsWTTripleWitness.stretch`,
  `Papers.arxiv_2610_36207.IsStrongWTTripleWitness.stretch`,
  `Papers.arxiv_2610_36207.IsWTTriple.exists_witness_of_two_mul_le`,
  `Papers.arxiv_2610_36207.IsStrongWTTriple.exists_witness_of_two_mul_le`,
  `Papers.arxiv_2610_36207.IsStrongWTTriple.exists_pair_witness_of_two_mul_le`,
  `Papers.arxiv_2610_36207.IsWTTriple.mono_upsilon`,
  `Papers.arxiv_2610_36207.IsStrongWTTriple.mono_upsilon`: table-stretching construction and
  monotonicity in `υ`.
* `Papers.arxiv_2610_36207.IsWTTripleWitness.rescale`,
  `Papers.arxiv_2610_36207.IsStrongWTTripleWitness.rescale`,
  `Papers.arxiv_2610_36207.IsWTTriple.rescale`,
  `Papers.arxiv_2610_36207.IsStrongWTTriple.rescale`: scale-slide invariance sending
  `(υ, α, β)` to `(υ / τ, α / τ, β * τ)` for `τ > 0`.
* `Papers.arxiv_2610_36207.realConv_stepIndicator_zero_one_neg_one_two`,
  `Papers.arxiv_2610_36207.isStrongWTTripleWitness_one_one_one`,
  `Papers.arxiv_2610_36207.isStrongWTTriple_one_one_one`: piecewise convolution formula for
  `1_{[0, 1)} * 1_{[-1, 2)}` and the strong WT-triple `(1, 1, 1)`.

## Source correspondence

Corresponds to Subsection `\label{subsec:WT-triples}` (`\label{lem:WT triples}` for `(1, 1,
1)`), and Claim `\label{claim:ET}` of
`main.tex` (`arXiv:2610.36207`).

## Formalization Notes

* In `\label{claim:ET}`, the piecewise formula for `w * t` lists `x` on `[-1, 0]` instead of
  `x + 1`, `4 - x` on `[2, 3]` instead of `3 - x`, and `0` for `x ≥ 4` instead of `x ≥ 3`.
-/

@[expose] public section

namespace Papers.arxiv_2610_36207

open MeasureTheory Filter Set

private lemma ae_notMem_pair (a b : ℝ) : ∀ᵐ y ∂volume, y ∉ ({a, b} : Set ℝ) :=
  ae_iff.mpr (by
    convert (Set.toFinite ({a, b} : Set ℝ)).measure_zero volume using 2
    ext y; simp [or_iff_not_imp_left])

section StretchTable

/-- Stretched table function: preserves `t` on `[-υ, 0)`, equals `1` on `[0, σ' - υ)`, shifts `t`
to `[σ' - υ, σ']`, and vanishes outside `[-υ, σ']`. -/
noncomputable def stretchTable (υ σ σ' : ℝ) (t : ℝ → ℝ) (x : ℝ) : ℝ :=
  if x ∈ Set.Ico (-υ) 0 then t x
  else if x ∈ Set.Ico 0 (σ' - υ) then 1
  else if x ∈ Set.Icc (σ' - υ) σ' then t (x - σ' + σ)
  else 0

/-- Definitional unfolding of `stretchTable`. -/
lemma stretchTable_def (υ σ σ' : ℝ) (t : ℝ → ℝ) (x : ℝ) :
    stretchTable υ σ σ' t x =
      if x ∈ Set.Ico (-υ) 0 then t x
      else if x ∈ Set.Ico 0 (σ' - υ) then 1
      else if x ∈ Set.Icc (σ' - υ) σ' then t (x - σ' + σ)
      else 0 := rfl

private lemma stretchTable_nonneg {υ σ σ' : ℝ} {t : ℝ → ℝ} (ht : ∀ x, 0 ≤ t x) (x : ℝ) :
    0 ≤ stretchTable υ σ σ' t x := by
  rw [stretchTable_def]; split_ifs <;> first | exact ht _ | exact zero_le_one | exact le_rfl

private lemma stretchTable_eq_zero_of_notMem {υ σ σ' : ℝ} (hυ : 0 < υ) (hσ' : 2 * υ ≤ σ')
    (t : ℝ → ℝ) {x : ℝ} (hx : x ∉ Set.Icc (-υ) σ') : stretchTable υ σ σ' t x = 0 := by
  rw [stretchTable_def]
  have h1 : x ∉ Set.Ico (-υ) 0 := fun hm ↦ hx ⟨hm.1, by linarith [hm.2]⟩
  have h2 : x ∉ Set.Ico 0 (σ' - υ) := fun hm ↦ hx ⟨by linarith [hm.1], by linarith [hm.2]⟩
  have h3 : x ∉ Set.Icc (σ' - υ) σ' := fun hm ↦ hx ⟨by linarith [hm.1], hm.2⟩
  simp [h1, h2, h3]

private lemma stretchTable_eq_one_of_mem_Ioo {υ σ σ' : ℝ} (t : ℝ → ℝ)
    {x : ℝ} (hx : x ∈ Set.Ioo 0 (σ' - υ)) : stretchTable υ σ σ' t x = 1 := by
  rw [stretchTable_def]
  have h1 : x ∉ Set.Ico (-υ) 0 := fun hm ↦ by linarith [hx.1, hm.2]
  have h2 : x ∈ Set.Ico 0 (σ' - υ) := ⟨hx.1.le, hx.2⟩
  simp [h1, h2]

private lemma stretchTable_eq_indicators {υ σ σ' : ℝ} (hυ : 0 < υ) (hσ' : 2 * υ ≤ σ')
    (t : ℝ → ℝ) (x : ℝ) :
    stretchTable υ σ σ' t x =
      (Set.Ico (-υ) 0).indicator t x + stepIndicator 0 (σ' - υ) x +
      (Set.Icc (σ' - υ) σ').indicator (fun y ↦ t (y - (σ' - σ))) x := by
  rw [stretchTable_def]
  by_cases h1 : x ∈ Set.Ico (-υ) 0
  · have h2 : x ∉ Set.Ico 0 (σ' - υ) := fun hm ↦ by linarith [h1.2, hm.1]
    have h3 : x ∉ Set.Icc (σ' - υ) σ' := fun hm ↦ by linarith [h1.2, hm.1, hυ, hσ']
    rw [ite_eq_left_of_eq_true _ _ (eq_true h1), Set.indicator_of_mem h1,
      stepIndicator_of_notMem h2, Set.indicator_of_notMem h3, add_zero, add_zero]
  · rw [ite_eq_right_of_eq_false _ _ (eq_false h1), Set.indicator_of_notMem h1, zero_add]
    by_cases h2 : x ∈ Set.Ico 0 (σ' - υ)
    · have h3 : x ∉ Set.Icc (σ' - υ) σ' := fun hm ↦ by linarith [h2.2, hm.1]
      rw [ite_eq_left_of_eq_true _ _ (eq_true h2), stepIndicator_of_mem h2,
        Set.indicator_of_notMem h3, add_zero]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false h2), stepIndicator_of_notMem h2, zero_add]
      by_cases h3 : x ∈ Set.Icc (σ' - υ) σ'
      · rw [ite_eq_left_of_eq_true _ _ (eq_true h3), Set.indicator_of_mem h3]; congr 1; ring
      · rw [ite_eq_right_of_eq_false _ _ (eq_false h3), Set.indicator_of_notMem h3]

private lemma stretchTable_sq_eq_indicators {υ σ σ' : ℝ} (hυ : 0 < υ) (hσ' : 2 * υ ≤ σ')
    (t : ℝ → ℝ) (x : ℝ) :
    stretchTable υ σ σ' t x ^ 2 =
      (Set.Ico (-υ) 0).indicator (fun y ↦ t y ^ 2) x + stepIndicator 0 (σ' - υ) x +
      (Set.Icc (σ' - υ) σ').indicator (fun y ↦ t (y - (σ' - σ)) ^ 2) x := by
  rw [stretchTable_eq_indicators hυ hσ']
  by_cases h1 : x ∈ Set.Ico (-υ) 0
  · have h2 : x ∉ Set.Ico 0 (σ' - υ) := fun hm ↦ by linarith [h1.2, hm.1]
    have h3 : x ∉ Set.Icc (σ' - υ) σ' := fun hm ↦ by linarith [h1.2, hm.1, hυ, hσ']
    rw [Set.indicator_of_mem h1, Set.indicator_of_mem h1, stepIndicator_of_notMem h2,
      Set.indicator_of_notMem h3, Set.indicator_of_notMem h3, add_zero, add_zero, add_zero,
      add_zero]
  · rw [Set.indicator_of_notMem h1, zero_add, Set.indicator_of_notMem h1, zero_add]
    by_cases h2 : x ∈ Set.Ico 0 (σ' - υ)
    · have h3 : x ∉ Set.Icc (σ' - υ) σ' := fun hm ↦ by linarith [h2.2, hm.1]
      rw [stepIndicator_of_mem h2, Set.indicator_of_notMem h3, add_zero,
        Set.indicator_of_notMem h3, add_zero, one_pow]
    · rw [stepIndicator_of_notMem h2, zero_add, zero_add]
      by_cases h3 : x ∈ Set.Icc (σ' - υ) σ'
      · rw [Set.indicator_of_mem h3, Set.indicator_of_mem h3]
      · rw [Set.indicator_of_notMem h3, Set.indicator_of_notMem h3]; ring

private lemma aestronglyMeasurable_stretchTable {υ σ σ' : ℝ} (hυ : 0 < υ) (hσ' : 2 * υ ≤ σ')
    {t : ℝ → ℝ} (ht_meas : AEStronglyMeasurable t volume) :
    AEStronglyMeasurable (stretchTable υ σ σ' t) volume := by
  rw [show stretchTable υ σ σ' t = fun x ↦
      (Set.Ico (-υ) 0).indicator t x + stepIndicator 0 (σ' - υ) x +
      (Set.Icc (σ' - υ) σ').indicator (fun y ↦ t (y - (σ' - σ))) x from
    funext (stretchTable_eq_indicators hυ hσ' t)]
  exact ((ht_meas.indicator measurableSet_Ico).add
    (measurable_stepIndicator 0 (σ' - υ)).aestronglyMeasurable).add
    ((ht_meas.comp_quasiMeasurePreserving
      (measurePreserving_sub_right volume (σ' - σ)).quasiMeasurePreserving).indicator
      measurableSet_Icc)

private lemma integrable_sq_stretchTable {υ σ σ' : ℝ} (hυ : 0 < υ) (hσ' : 2 * υ ≤ σ')
    {t : ℝ → ℝ} (ht2 : Integrable (fun x ↦ t x ^ 2)) :
    Integrable (fun x ↦ stretchTable υ σ σ' t x ^ 2) := by
  rw [show (fun x ↦ stretchTable υ σ σ' t x ^ 2) = fun x ↦
      (Set.Ico (-υ) 0).indicator (fun y ↦ t y ^ 2) x + stepIndicator 0 (σ' - υ) x +
      (Set.Icc (σ' - υ) σ').indicator (fun y ↦ t (y - (σ' - σ)) ^ 2) x from
    funext (stretchTable_sq_eq_indicators hυ hσ' t)]
  exact ((ht2.indicator measurableSet_Ico).add (integrable_stepIndicator 0 (σ' - υ))).add
    ((ht2.comp_sub_right (σ' - σ)).indicator measurableSet_Icc)

private lemma integral_sq_stretchTable {υ σ σ' : ℝ} (hυ : 0 < υ) (hσ : 2 * υ ≤ σ)
    (hσ' : 2 * υ ≤ σ') {t : ℝ → ℝ} (ht2 : Integrable (fun x ↦ t x ^ 2))
    (ht_supp : ∀ x, x ∉ Set.Icc (-υ) σ → t x = 0)
    (ht_flat : ∀ x ∈ Set.Ioo 0 (σ - υ), t x = 1) :
    ∫ x : ℝ, stretchTable υ σ σ' t x ^ 2 = (∫ x : ℝ, t x ^ 2) - σ + σ' := by
  let f1 : ℝ → ℝ := (Set.Ico (-υ) 0).indicator fun y ↦ t y ^ 2
  let f2 : ℝ → ℝ := (Set.Ico 0 (σ - υ)).indicator fun y ↦ t y ^ 2
  let f3 : ℝ → ℝ := (Set.Icc (σ - υ) σ).indicator fun y ↦ t y ^ 2
  let g2 : ℝ → ℝ := stepIndicator 0 (σ' - υ)
  let g3 : ℝ → ℝ := (Set.Icc (σ' - υ) σ').indicator fun y ↦ t (y - (σ' - σ)) ^ 2
  have hf1 : Integrable f1 := ht2.indicator measurableSet_Ico
  have hf2 : Integrable f2 := ht2.indicator measurableSet_Ico
  have hf3 : Integrable f3 := ht2.indicator measurableSet_Icc
  have hg2 : Integrable g2 := integrable_stepIndicator 0 (σ' - υ)
  have hg3 : Integrable g3 := (ht2.comp_sub_right (σ' - σ)).indicator measurableSet_Icc
  have hg12 : Integrable fun x : ℝ ↦ f1 x + g2 x := hf1.add hg2
  have hj_eq : ∫ x : ℝ, stretchTable υ σ σ' t x ^ 2 =
      (∫ x : ℝ, f1 x) + (σ' - υ) + ∫ x : ℝ, f3 x := by
    rw [show (fun x ↦ stretchTable υ σ σ' t x ^ 2) = fun x ↦ f1 x + g2 x + g3 x from
      funext (stretchTable_sq_eq_indicators hυ hσ' t), integral_add hg12 hg3,
      integral_add hf1 hg2, integral_stepIndicator, sub_zero, max_eq_right (by linarith)]
    congr 1
    have hshift : g3 = fun x : ℝ ↦ f3 (x - (σ' - σ)) := by
      ext x; dsimp only [g3, f3]
      have hiff : x ∈ Set.Icc (σ' - υ) σ' ↔ x - (σ' - σ) ∈ Set.Icc (σ - υ) σ := by
        simp only [Set.mem_Icc]; constructor <;> rintro ⟨ha, hb⟩ <;> constructor <;> linarith
      by_cases hx : x ∈ Set.Icc (σ' - υ) σ'
      · rw [Set.indicator_of_mem hx, Set.indicator_of_mem (hiff.mp hx)]
      · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem (mt hiff.mpr hx)]
    rw [hshift, integral_sub_right_eq_self]
  have hd12 : Disjoint (Set.Ico (-υ) 0) (Set.Ico 0 (σ - υ)) :=
    Set.disjoint_left.mpr fun z h1 h2 ↦ by linarith [h1.2, h2.1]
  have hd123 : Disjoint (Set.Ico (-υ) (σ - υ)) (Set.Icc (σ - υ) σ) :=
    Set.disjoint_left.mpr fun z h1 h2 ↦ by linarith [h1.2, h2.1]
  have hu12 := Set.Ico_union_Ico_eq_Ico (by linarith : -υ ≤ 0) (by linarith : (0 : ℝ) ≤ σ - υ)
  have hu123 := Set.Ico_union_Icc_eq_Icc (by linarith : -υ ≤ σ - υ) (by linarith : σ - υ ≤ σ)
  have ht_split : (fun x : ℝ ↦ t x ^ 2) = fun x : ℝ ↦ f1 x + f2 x + f3 x := by
    ext x; dsimp only [f1, f2, f3]
    rw [← congrFun (Set.indicator_union_of_disjoint hd12 (fun y ↦ t y ^ 2)) x, hu12,
      ← congrFun (Set.indicator_union_of_disjoint hd123 (fun y ↦ t y ^ 2)) x, hu123]
    by_cases hx : x ∈ Set.Icc (-υ) σ
    · rw [Set.indicator_of_mem hx]
    · rw [Set.indicator_of_notMem hx, ht_supp x hx, zero_pow two_ne_zero]
  have hmid : ∫ x : ℝ, f2 x = σ - υ := by
    have hae : f2 =ᵐ[volume] stepIndicator 0 (σ - υ) := by
      filter_upwards [ae_notMem_pair (0 : ℝ) 0] with x hx0
      have hxne : x ≠ 0 := fun h0 ↦ hx0 (by simp [h0])
      dsimp only [f2]
      by_cases hx : x ∈ Set.Ico 0 (σ - υ)
      · rw [Set.indicator_of_mem hx, stepIndicator_of_mem hx,
          ht_flat x ⟨lt_of_le_of_ne hx.1 hxne.symm, hx.2⟩, one_pow]
      · rw [Set.indicator_of_notMem hx, stepIndicator_of_notMem hx]
    rw [integral_congr_ae hae, integral_stepIndicator, sub_zero, max_eq_right (by linarith)]
  have hf12 : Integrable fun x : ℝ ↦ f1 x + f2 x := hf1.add hf2
  have ht_eq : ∫ x : ℝ, t x ^ 2 = (∫ x : ℝ, f1 x) + (σ - υ) + ∫ x : ℝ, f3 x := by
    rw [ht_split, integral_add hf12 hf3, integral_add hf1 hf2, hmid]
  linarith

private lemma realConv_stretchTable_le_upsilon {υ σ σ' : ℝ} (hσ : 2 * υ ≤ σ) (hσ' : 2 * υ ≤ σ')
    {w t : ℝ → ℝ} (hw_supp : ∀ x, x ∉ Set.Icc 0 υ → w x = 0)
    (ht_flat : ∀ x ∈ Set.Ioo 0 (σ - υ), t x = 1) {x : ℝ} (hx0 : 0 < x) (hxυ : x ≤ υ) :
    Real.realConv w (stretchTable υ σ σ' t) x = Real.realConv w t x := by
  refine integral_congr_ae ?_
  filter_upwards [ae_notMem_pair x (x - υ)] with y hy
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hy
  by_cases hyw : y ∈ Set.Icc 0 υ
  · have hxy0 : x - y ≠ 0 := sub_ne_zero.mpr (Ne.symm hy.1)
    have hxyυ : x - y ≠ υ := fun h ↦ hy.2 (by linarith)
    rcases lt_or_gt_of_ne hxy0 with hlt | hgt
    · rw [stretchTable_def]
      have hmem : x - y ∈ Set.Ico (-υ) 0 := ⟨by linarith [hx0, hyw.2], hlt⟩
      simp [hmem]
    · have hltυ : x - y < υ := lt_of_le_of_ne (by linarith [hxυ, hyw.1]) hxyυ
      rw [stretchTable_eq_one_of_mem_Ioo t ⟨hgt, by linarith⟩,
        ht_flat (x - y) ⟨hgt, by linarith⟩]
  · simp [hw_supp y hyw]

private lemma realConv_stretchTable_mid {υ σ σ' : ℝ} {w t : ℝ → ℝ}
    (hw_supp : ∀ x, x ∉ Set.Icc 0 υ → w x = 0) (hw_int : ∫ y : ℝ, w y = 1)
    {x : ℝ} (hx1 : υ < x) (hx2 : x < σ' - υ) :
    Real.realConv w (stretchTable υ σ σ' t) x = 1 := by
  have hfun : (fun y : ℝ ↦ w y * stretchTable υ σ σ' t (x - y)) = w := by
    ext y; by_cases hy : y ∈ Set.Icc 0 υ
    · rw [stretchTable_eq_one_of_mem_Ioo t ⟨by linarith [hx1, hy.2], by linarith [hx2, hy.1]⟩,
        mul_one]
    · rw [hw_supp y hy, zero_mul]
  rw [Real.realConv_def, hfun, hw_int]

private lemma realConv_stretchTable_right {υ σ σ' : ℝ} (hυ : 0 < υ) (hσ : 2 * υ ≤ σ)
    (hσ' : 2 * υ ≤ σ') {w t : ℝ → ℝ} (hw_supp : ∀ x, x ∉ Set.Icc 0 υ → w x = 0)
    (ht_flat : ∀ x ∈ Set.Ioo 0 (σ - υ), t x = 1) {x : ℝ} (hx1 : σ' - υ ≤ x) (hx2 : x < σ') :
    Real.realConv w (stretchTable υ σ σ' t) x = Real.realConv w t (x - σ' + σ) := by
  refine integral_congr_ae ?_
  filter_upwards [ae_notMem_pair (x - (σ' - υ)) (x - (σ' - 2 * υ))] with y hy
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hy
  by_cases hyw : y ∈ Set.Icc 0 υ
  · have hz1 : x - y ≠ σ' - υ := fun h ↦ hy.1 (by linarith)
    have hz2 : σ' - 2 * υ ≠ x - y := fun h ↦ hy.2 (by linarith)
    have hz_lo : σ' - 2 * υ < x - y := lt_of_le_of_ne (by linarith [hx1, hyw.2]) hz2
    rcases lt_or_gt_of_ne hz1 with hlt | hgt
    · rw [stretchTable_eq_one_of_mem_Ioo t ⟨by linarith, hlt⟩,
        ht_flat (x - σ' + σ - y) ⟨by linarith, by linarith⟩]
    · rw [stretchTable_def]
      have hnot1 : x - y ∉ Set.Ico (-υ) 0 := fun hm ↦ by linarith [hm.2, hυ, hσ', hgt]
      have hnot2 : x - y ∉ Set.Ico 0 (σ' - υ) := fun hm ↦ by linarith [hm.2, hgt]
      have hmem3 : x - y ∈ Set.Icc (σ' - υ) σ' := ⟨hgt.le, by linarith [hx2, hyw.1]⟩
      simp only [hnot1, ↓reduceIte, hnot2, hmem3]; congr 2; ring
  · simp [hw_supp y hyw]

/-- Any WT-triple witness `(σ; p, w, t)` can be stretched to a witness at any prescribed scale
`σ' ≥ 2υ` sharing the same probability weights `p` and window atoms `w`. -/
theorem IsWTTripleWitness.stretch {υ α β σ : ℝ} {K : ℕ} {p : Fin K → ℝ} {w t : Fin K → ℝ → ℝ}
    (h : IsWTTripleWitness υ α β σ p w t) {σ' : ℝ} (hσ' : 2 * υ ≤ σ') :
    IsWTTripleWitness υ α β σ' p w (fun i ↦ stretchTable υ σ σ' (t i)) := by
  refine ⟨h.pos_k, h.pos_upsilon, h.pos_alpha, h.pos_beta, hσ', h.p_nonneg, h.sum_p_eq_one,
    h.2.2.2.2.2.2.2.1, fun i ↦ ?_, ?_, h.sum_w_sq_le, h.expected_ww_nonneg, fun x hx ↦ ?_⟩
  · exact ⟨aestronglyMeasurable_stretchTable h.pos_upsilon hσ' (h.t_meas i),
      integrable_sq_stretchTable h.pos_upsilon hσ' (h.t_sq_int i),
      fun _ hnot ↦ stretchTable_eq_zero_of_notMem h.pos_upsilon hσ' (t i) hnot,
      fun _ hmem ↦ stretchTable_eq_one_of_mem_Ioo (t i) hmem⟩
  · have hterm (i : Fin K) :
        p i * (∫ x : ℝ, stretchTable υ σ σ' (t i) x ^ 2) =
          p i * (∫ x : ℝ, t i x ^ 2) + p i * (σ' - σ) := by
      rw [integral_sq_stretchTable h.pos_upsilon h.two_mul_le_sigma hσ' (h.t_sq_int i)
        (fun _ ↦ h.t_supp i) (fun _ ↦ h.t_flat i)]; ring
    simp_rw [hterm, Finset.sum_add_distrib, ← Finset.sum_mul, h.sum_p_eq_one, one_mul]
    linarith [h.sum_t_sq_le]
  · rcases le_or_gt x υ with hxυ | hxυ
    · have hconv (i : Fin K) :
          Real.realConv (w i) (stretchTable υ σ σ' (t i)) x = Real.realConv (w i) (t i) x :=
        realConv_stretchTable_le_upsilon h.two_mul_le_sigma hσ' (fun _ ↦ h.w_supp i)
          (fun _ ↦ h.t_flat i) hx.1 hxυ
      simp_rw [hconv]
      exact h.one_le_expected_wt ⟨hx.1, by linarith [h.pos_upsilon, h.two_mul_le_sigma]⟩
    · rcases lt_or_ge x (σ' - υ) with hxmid | hxright
      · have hconv (i : Fin K) : Real.realConv (w i) (stretchTable υ σ σ' (t i)) x = 1 :=
          realConv_stretchTable_mid (fun _ ↦ h.w_supp i) (h.w_int1 i) hxυ hxmid
        simp_rw [hconv, mul_one, h.sum_p_eq_one, le_rfl]
      · have hconv (i : Fin K) :
            Real.realConv (w i) (stretchTable υ σ σ' (t i)) x =
              Real.realConv (w i) (t i) (x - σ' + σ) :=
          realConv_stretchTable_right h.pos_upsilon h.two_mul_le_sigma hσ' (fun _ ↦ h.w_supp i)
            (fun _ ↦ h.t_flat i) hxright hx.2
        simp_rw [hconv]
        exact h.one_le_expected_wt
          ⟨by linarith [h.pos_upsilon, h.two_mul_le_sigma], by linarith [hx.2]⟩

/-- Any strong WT-triple witness `(σ; p, w, t)` can be stretched to a strong witness at any
prescribed scale `σ' ≥ 2υ` sharing the same probability weights `p` and window atoms `w`. -/
theorem IsStrongWTTripleWitness.stretch {υ α β σ : ℝ} {K : ℕ} {p : Fin K → ℝ}
    {w t : Fin K → ℝ → ℝ} (h : IsStrongWTTripleWitness υ α β σ p w t) {σ' : ℝ}
    (hσ' : 2 * υ ≤ σ') :
    IsStrongWTTripleWitness υ α β σ' p w (fun i ↦ stretchTable υ σ σ' (t i)) :=
  ⟨h.isWTTripleWitness.stretch hσ', h.w_nonneg, fun i ↦ stretchTable_nonneg (h.t_nonneg i)⟩

/-- Any WT-triple admits a witness with arbitrary prescribed table scale `σ' ≥ 2υ`. -/
theorem IsWTTriple.exists_witness_of_two_mul_le {υ α β : ℝ} (h : IsWTTriple υ α β)
    {σ' : ℝ} (hσ' : 2 * υ ≤ σ') :
    ∃ (K : ℕ) (p : Fin K → ℝ) (w t : Fin K → ℝ → ℝ), IsWTTripleWitness υ α β σ' p w t := by
  obtain ⟨σ, K, p, w, t, hw⟩ := h
  exact ⟨K, p, w, fun i ↦ stretchTable υ σ σ' (t i), hw.stretch hσ'⟩

/-- Any strong WT-triple admits a strong witness with arbitrary prescribed table scale
`σ' ≥ 2υ`. -/
theorem IsStrongWTTriple.exists_witness_of_two_mul_le {υ α β : ℝ} (h : IsStrongWTTriple υ α β)
    {σ' : ℝ} (hσ' : 2 * υ ≤ σ') :
    ∃ (K : ℕ) (p : Fin K → ℝ) (w t : Fin K → ℝ → ℝ),
      IsStrongWTTripleWitness υ α β σ' p w t := by
  obtain ⟨σ, K, p, w, t, hw⟩ := h
  exact ⟨K, p, w, fun i ↦ stretchTable υ σ σ' (t i), hw.stretch hσ'⟩

/-- Any strong WT-triple admits two strong witnesses at scales `σ₁, σ₂ ≥ 2υ` sharing the same
ensemble size `K`, probability weights `p`, and window atoms `w`. -/
theorem IsStrongWTTriple.exists_pair_witness_of_two_mul_le {υ α β : ℝ} (h : IsStrongWTTriple υ α β)
    {σ₁ σ₂ : ℝ} (hσ₁ : 2 * υ ≤ σ₁) (hσ₂ : 2 * υ ≤ σ₂) :
    ∃ (K : ℕ) (p : Fin K → ℝ) (w t₁ t₂ : Fin K → ℝ → ℝ),
      IsStrongWTTripleWitness υ α β σ₁ p w t₁ ∧ IsStrongWTTripleWitness υ α β σ₂ p w t₂ := by
  obtain ⟨σ, K, p, w, t, hw⟩ := h
  exact ⟨K, p, w, fun i ↦ stretchTable υ σ σ₁ (t i), fun i ↦ stretchTable υ σ σ₂ (t i),
    hw.stretch hσ₁, hw.stretch hσ₂⟩

private lemma isWTTripleWitness_mono_upsilon_stretch {υ υ' α β σ : ℝ} {K : ℕ} {p : Fin K → ℝ}
    {w t : Fin K → ℝ → ℝ} (h : IsWTTripleWitness υ α β σ p w t) (hυ : υ ≤ υ') :
    IsWTTripleWitness υ' α β (max σ (2 * υ')) p w
      (fun i ↦ stretchTable υ σ (max σ (2 * υ')) (t i)) := by
  have hs := h.stretch (σ' := max σ (2 * υ'))
    ((by linarith : 2 * υ ≤ 2 * υ').trans (le_max_right _ _))
  refine ⟨hs.pos_k, hs.pos_upsilon.trans_le hυ, hs.pos_alpha, hs.pos_beta, le_max_right _ _,
    hs.p_nonneg, hs.sum_p_eq_one, fun i ↦ ?_, fun i ↦ ?_, hs.sum_t_sq_le, hs.sum_w_sq_le,
    hs.expected_ww_nonneg, fun _ hx ↦ hs.one_le_expected_wt hx⟩
  · exact ⟨hs.w_meas i, hs.w_sq_int i,
      fun _ hnot ↦ hs.w_supp i fun hm ↦ hnot ⟨hm.1, hm.2.trans hυ⟩, hs.w_int1 i⟩
  · exact ⟨hs.t_meas i, hs.t_sq_int i,
      fun _ hnot ↦ hs.t_supp i fun hm ↦ hnot ⟨by linarith [hm.1], hm.2⟩,
      fun _ hm ↦ hs.t_flat i ⟨hm.1, by linarith [hm.2]⟩⟩

/-- Monotonicity of `IsWTTriple` in the window width `υ`. -/
theorem IsWTTriple.mono_upsilon {υ υ' α β : ℝ} (h : IsWTTriple υ α β) (hυ : υ ≤ υ') :
    IsWTTriple υ' α β := by
  obtain ⟨σ, K, p, w, t, hw⟩ := h
  exact ⟨max σ (2 * υ'), K, p, w, _, isWTTripleWitness_mono_upsilon_stretch hw hυ⟩

/-- Monotonicity of `IsStrongWTTriple` in the window width `υ`. -/
theorem IsStrongWTTriple.mono_upsilon {υ υ' α β : ℝ} (h : IsStrongWTTriple υ α β)
    (hυ : υ ≤ υ') : IsStrongWTTriple υ' α β := by
  obtain ⟨σ, K, p, w, t, hw⟩ := h
  exact ⟨max σ (2 * υ'), K, p, w, _,
    isWTTripleWitness_mono_upsilon_stretch hw.isWTTripleWitness hυ,
    hw.w_nonneg, fun i ↦ stretchTable_nonneg (hw.t_nonneg i)⟩

end StretchTable

section Rescale

/-- Scale-slide invariance for WT-triple witnesses: for `τ > 0`, `g_i(x) = τ w_i(τ x)` and
`h_i(x) = t_i(τ x)` witness `(υ / τ, α / τ, β * τ)` with table scale `σ / τ`. -/
theorem IsWTTripleWitness.rescale {υ α β σ : ℝ} {K : ℕ} {p : Fin K → ℝ}
    {w t : Fin K → ℝ → ℝ} (h : IsWTTripleWitness υ α β σ p w t) {τ : ℝ} (hτ : 0 < τ) :
    IsWTTripleWitness (υ / τ) (α / τ) (β * τ) (σ / τ) p
      (fun i x ↦ τ * w i (τ * x)) (fun i x ↦ t i (τ * x)) := by
  refine ⟨h.pos_k, div_pos h.pos_upsilon hτ, div_pos h.pos_alpha hτ, mul_pos h.pos_beta hτ,
    ?_, h.p_nonneg, h.sum_p_eq_one, fun i ↦ ?_, fun i ↦ ?_, ?_, ?_, fun x ↦ ?_, fun x hx ↦ ?_⟩
  · rw [show 2 * (υ / τ) = (2 * υ) / τ by ring]
    exact div_le_div_of_nonneg_right h.two_mul_le_sigma hτ.le
  · have hw_int := ((h.integrable_w i).comp_mul_left' hτ.ne').const_mul τ
    have hw_sq : Integrable (fun x : ℝ ↦ (τ * w i (τ * x)) ^ 2) := by
      simpa [mul_pow] using ((h.w_sq_int i).comp_mul_left' hτ.ne').const_mul (τ ^ 2)
    refine ⟨hw_int.aestronglyMeasurable, hw_sq, fun x hx ↦ ?_, ?_⟩
    · have htx : τ * x ∉ Set.Icc 0 υ := fun hm ↦ hx ⟨nonneg_of_mul_nonneg_right hm.1 hτ,
        (le_div_iff₀' hτ).mpr hm.2⟩
      simp [h.w_supp i htx]
    · rw [integral_const_mul, Measure.integral_comp_mul_left (w i) τ, smul_eq_mul, abs_inv,
        abs_of_pos hτ, h.w_int1 i, mul_one, mul_inv_cancel₀ hτ.ne']
  · refine ⟨((h.integrable_t i).comp_mul_left' hτ.ne').aestronglyMeasurable,
      (h.t_sq_int i).comp_mul_left' hτ.ne', fun x hx ↦ ?_, fun x hx ↦ ?_⟩
    · have htx : τ * x ∉ Set.Icc (-υ) σ := fun hm ↦ hx
        ⟨by rw [← neg_div, div_le_iff₀' hτ]; linarith [hm.1], (le_div_iff₀' hτ).mpr hm.2⟩
      exact h.t_supp i htx
    · have hx2 : x < (σ - υ) / τ := by linarith [hx.2, show σ / τ - υ / τ = (σ - υ) / τ by ring]
      exact h.t_flat i ⟨mul_pos hτ hx.1, by linarith [(lt_div_iff₀' hτ).mp hx2]⟩
  · have hterm (i : Fin K) :
        p i * (∫ x : ℝ, t i (τ * x) ^ 2) = τ⁻¹ * (p i * ∫ y : ℝ, t i y ^ 2) := by
      rw [Measure.integral_comp_mul_left (fun y ↦ t i y ^ 2) τ, smul_eq_mul, abs_inv,
        abs_of_pos hτ]; ring
    simp_rw [hterm, ← Finset.mul_sum]
    calc τ⁻¹ * ∑ i, p i * ∫ y : ℝ, t i y ^ 2 ≤ τ⁻¹ * (σ + α) :=
          mul_le_mul_of_nonneg_left h.sum_t_sq_le (inv_nonneg.mpr hτ.le)
      _ = σ / τ + α / τ := by ring
  · have hterm (i : Fin K) :
        p i * (∫ x : ℝ, (τ * w i (τ * x)) ^ 2) = τ * (p i * ∫ y : ℝ, w i y ^ 2) := by
      simp_rw [mul_pow]
      rw [integral_const_mul, Measure.integral_comp_mul_left (fun y ↦ w i y ^ 2) τ, smul_eq_mul,
        abs_inv, abs_of_pos hτ]; field_simp [hτ.ne']
    simp_rw [hterm, ← Finset.mul_sum]
    calc τ * ∑ i, p i * ∫ y : ℝ, w i y ^ 2 ≤ τ * β :=
          mul_le_mul_of_nonneg_left h.sum_w_sq_le hτ.le
      _ = β * τ := mul_comm τ β
  · have hconv (i : Fin K) :
        Real.realConv (fun y ↦ τ * w i (τ * y)) (tilde (fun y ↦ τ * w i (τ * y))) x =
          τ * Real.realConv (w i) (tilde (w i)) (τ * x) := by
      rw [Real.realConv_def, show (fun y : ℝ ↦ (τ * w i (τ * y)) *
          tilde (fun z ↦ τ * w i (τ * z)) (x - y)) =
          fun y : ℝ ↦ τ ^ 2 * (w i (τ * y) * tilde (w i) (τ * x - τ * y)) by
            ext y; simp only [tilde_apply]; ring_nf,
        integral_const_mul,
        Measure.integral_comp_mul_left (fun u : ℝ ↦ w i u * tilde (w i) (τ * x - u)) τ,
        smul_eq_mul, abs_inv, abs_of_pos hτ, ← Real.realConv_def]; field_simp [hτ.ne']
    simp_rw [hconv, show ∀ i, p i * (τ * Real.realConv (w i) (tilde (w i)) (τ * x)) =
      τ * (p i * Real.realConv (w i) (tilde (w i)) (τ * x)) by intro; ring, ← Finset.mul_sum]
    exact mul_nonneg hτ.le (h.expected_ww_nonneg (τ * x))
  · have hconv (i : Fin K) :
        Real.realConv (fun y ↦ τ * w i (τ * y)) (fun y ↦ t i (τ * y)) x =
          Real.realConv (w i) (t i) (τ * x) := by
      rw [Real.realConv_def, show (fun y : ℝ ↦ (τ * w i (τ * y)) * t i (τ * (x - y))) =
          fun y : ℝ ↦ τ * (w i (τ * y) * t i (τ * x - τ * y)) by ext y; ring_nf,
        integral_const_mul,
        Measure.integral_comp_mul_left (fun u : ℝ ↦ w i u * t i (τ * x - u)) τ,
        smul_eq_mul, abs_inv, abs_of_pos hτ, ← Real.realConv_def]; field_simp [hτ.ne']
    simp_rw [hconv]
    exact h.one_le_expected_wt ⟨mul_pos hτ hx.1, (lt_div_iff₀' hτ).mp hx.2⟩

/-- Scale-slide invariance for strong WT-triple witnesses under positive rescaling `τ > 0`. -/
theorem IsStrongWTTripleWitness.rescale {υ α β σ : ℝ} {K : ℕ} {p : Fin K → ℝ}
    {w t : Fin K → ℝ → ℝ} (h : IsStrongWTTripleWitness υ α β σ p w t) {τ : ℝ} (hτ : 0 < τ) :
    IsStrongWTTripleWitness (υ / τ) (α / τ) (β * τ) (σ / τ) p
      (fun i x ↦ τ * w i (τ * x)) (fun i x ↦ t i (τ * x)) :=
  ⟨h.isWTTripleWitness.rescale hτ, fun i x ↦ mul_nonneg hτ.le (h.w_nonneg i (τ * x)),
    fun i x ↦ h.t_nonneg i (τ * x)⟩

/-- Scale-slide invariance: if `(υ, α, β)` is a WT-triple and `τ > 0`, then `(υ / τ, α / τ, β * τ)`
is also a WT-triple. -/
theorem IsWTTriple.rescale {υ α β : ℝ} (h : IsWTTriple υ α β) {τ : ℝ} (hτ : 0 < τ) :
    IsWTTriple (υ / τ) (α / τ) (β * τ) := by
  obtain ⟨σ, K, p, w, t, hw⟩ := h
  exact ⟨σ / τ, K, p, fun i x ↦ τ * w i (τ * x), fun i x ↦ t i (τ * x), hw.rescale hτ⟩

/-- Scale-slide invariance: if `(υ, α, β)` is a strong WT-triple and `τ > 0`, then
`(υ / τ, α / τ, β * τ)` is also a strong WT-triple. -/
theorem IsStrongWTTriple.rescale {υ α β : ℝ} (h : IsStrongWTTriple υ α β) {τ : ℝ} (hτ : 0 < τ) :
    IsStrongWTTriple (υ / τ) (α / τ) (β * τ) := by
  obtain ⟨σ, K, p, w, t, hw⟩ := h
  exact ⟨σ / τ, K, p, fun i x ↦ τ * w i (τ * x), fun i x ↦ t i (τ * x), hw.rescale hτ⟩

end Rescale

section ErdosTuranWitness

/-- Exact piecewise formula for the convolution `1_{[0, 1)} * 1_{[-1, 2)}` on `ℝ`. -/
theorem realConv_stepIndicator_zero_one_neg_one_two (x : ℝ) :
    Real.realConv (stepIndicator 0 1) (stepIndicator (-1) 2) x =
      if x ∈ Set.Ico (-1) 0 then x + 1
      else if x ∈ Set.Icc 0 2 then 1
      else if x ∈ Set.Ioc 2 3 then 3 - x
      else 0 := by
  have hae : (fun y : ℝ ↦ stepIndicator 0 1 y * stepIndicator (-1) 2 (x - y)) =ᵐ[volume]
      stepIndicator (max 0 (x - 2)) (min 1 (x + 1)) := by
    filter_upwards [ae_notMem_pair (x - 2) (x + 1)] with y hy
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hy
    rw [stepIndicator_apply, stepIndicator_apply, stepIndicator_apply]
    have hiff : ((0 ≤ y ∧ y < 1) ∧ (-1 ≤ x - y ∧ x - y < 2)) ↔
        (max 0 (x - 2) ≤ y ∧ y < min 1 (x + 1)) := by
      rw [max_le_iff, lt_min_iff]
      exact ⟨fun ⟨⟨h0, h1⟩, _, _⟩ ↦ ⟨⟨h0, by linarith⟩, ⟨h1, lt_of_le_of_ne (by linarith) hy.2⟩⟩,
        fun ⟨⟨h0, _⟩, h1, _⟩ ↦ ⟨⟨h0, h1⟩, ⟨by linarith, lt_of_le_of_ne (by linarith)
          fun heq ↦ hy.1 (by linarith)⟩⟩⟩
    by_cases hC : max 0 (x - 2) ≤ y ∧ y < min 1 (x + 1)
    · obtain ⟨hA, hB⟩ := hiff.mpr hC
      rw [ite_eq_left_of_eq_true _ _ (eq_true hA), ite_eq_left_of_eq_true _ _ (eq_true hB),
        ite_eq_left_of_eq_true _ _ (eq_true hC), mul_one]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hC)]
      by_cases hA : 0 ≤ y ∧ y < 1
      · have hB : ¬ (-1 ≤ x - y ∧ x - y < 2) := fun hm ↦ hC (hiff.mp ⟨hA, hm⟩)
        rw [ite_eq_left_of_eq_true _ _ (eq_true hA), ite_eq_right_of_eq_false _ _ (eq_false hB),
          mul_zero]
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hA), zero_mul]
  rw [Real.realConv_def, integral_congr_ae hae, integral_stepIndicator]
  split_ifs with h1 h2 h3
  · rw [min_eq_right (by linarith [h1.2]),
      show max 0 (x - 2) = 0 from max_eq_left (by linarith [h1.2]), sub_zero,
      max_eq_right (by linarith [h1.1])]
  · rw [min_eq_left (by linarith [h2.1]),
      show max 0 (x - 2) = 0 from max_eq_left (by linarith [h2.2])]; norm_num
  · rw [min_eq_left (by linarith [h3.1]),
      show max 0 (x - 2) = x - 2 from max_eq_right (by linarith [h3.1]),
      show 1 - (x - 2) = 3 - x by ring, max_eq_right (by linarith [h3.2])]
  · have hle : min 1 (x + 1) - max 0 (x - 2) ≤ 0 := by
      rcases lt_or_ge x (-1) with hlt | hge
      · exact sub_nonpos.mpr ((min_le_right _ _).trans (le_trans (by linarith) (le_max_left _ _)))
      · have hgt3 : 3 < x := by
          by_contra hle3; push Not at hle3
          rcases lt_or_ge x 0 with h0 | h0
          · exact h1 ⟨hge, h0⟩
          · rcases le_or_gt x 2 with h2' | h2'
            · exact h2 ⟨h0, h2'⟩
            · exact h3 ⟨h2', hle3⟩
        exact sub_nonpos.mpr ((min_le_left _ _).trans (le_trans (by linarith) (le_max_right _ _)))
    exact max_eq_left hle

/-- Explicit deterministic strong WT-triple witness `(2; 1, 1_{[0, 1)}, 1_{[-1, 2)})` for
`(1, 1, 1)`. -/
theorem isStrongWTTripleWitness_one_one_one :
    IsStrongWTTripleWitness 1 1 1 2 (fun _ : Fin 1 ↦ 1)
      (fun _ ↦ stepIndicator 0 1) (fun _ ↦ stepIndicator (-1) 2) := by
  refine ⟨⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    fun _ ↦ zero_le_one, by simp, fun _ ↦ ?_, fun _ ↦ ?_, ?_, ?_, fun x ↦ ?_, fun x hx ↦ ?_⟩,
    fun _ x ↦ stepIndicator_nonneg 0 1 x, fun _ x ↦ stepIndicator_nonneg (-1) 2 x⟩
  · exact ⟨(measurable_stepIndicator 0 1).aestronglyMeasurable,
      by simp only [stepIndicator_sq]; exact integrable_stepIndicator 0 1,
      fun _ hx ↦ stepIndicator_of_notMem fun hm ↦ hx ⟨hm.1, hm.2.le⟩,
      by rw [integral_stepIndicator]; norm_num⟩
  · exact ⟨(measurable_stepIndicator (-1) 2).aestronglyMeasurable,
      by simp only [stepIndicator_sq]; exact integrable_stepIndicator (-1) 2,
      fun _ hx ↦ stepIndicator_of_notMem fun hm ↦ hx ⟨hm.1, hm.2.le⟩,
      fun _ hx ↦ stepIndicator_of_mem ⟨by linarith [hx.1], by linarith [hx.2]⟩⟩
  · rw [Fin.sum_univ_one, one_mul, integral_stepIndicator_sq]; norm_num
  · rw [Fin.sum_univ_one, one_mul, integral_stepIndicator_sq]; norm_num
  · simpa [realConv_stepIndicator_tilde_self zero_le_one x] using tent_nonneg x
  · have hcc : x ∈ Set.Icc 0 2 := ⟨hx.1.le, hx.2.le⟩
    have hnot : x ∉ Set.Ico (-1) 0 := fun hm ↦ by linarith [hx.1, hm.2]
    simp [realConv_stepIndicator_zero_one_neg_one_two x, hnot, hcc]

/-- The Erdős--Turán triple `(1, 1, 1)` is a strong WT-triple. -/
theorem isStrongWTTriple_one_one_one : IsStrongWTTriple 1 1 1 :=
  ⟨2, 1, fun _ ↦ 1, fun _ ↦ stepIndicator 0 1, fun _ ↦ stepIndicator (-1) 2,
    isStrongWTTripleWitness_one_one_one⟩

end ErdosTuranWitness

end Papers.arxiv_2610_36207
