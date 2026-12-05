/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gary Hu and Yumo Liu,
   "A 21-Coloring of the Plane Without Monochromatic Unit-Area Rectangles",
   arXiv:2609.00583 (v1), https://arxiv.org/abs/2609.00583.
   Original paper copyright (c) 2026 Gary Hu and Yumo Liu, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2609_00583.PlaneColoring

import Mathlib.MeasureTheory.Measure.Lebesgue.Complex

/-!
# Jordan Measurability and Minimum Color Number (`arXiv:2609.00583v1`)

This module formalizes Section 3 Remark 1 and Problem 1 of Gary Hu and
Yumo Liu, *A 21-Coloring of the Plane Without Monochromatic Unit-Area Rectangles*
(`arXiv:2609.00583v1`, proved under standard Lean axioms):
1. Every color class of the Hu--Liu $21$-coloring has topological frontier of two-dimensional
   Lebesgue measure zero, so the coloring is Jordan-measurable.
2. The extremal minimum number $r$ of colors required to avoid monochromatic unit-area rectangles
   in $\mathbb{R}^2$ satisfies $2 \le r \le 21$.

## Main declarations

* `Papers.arxiv_2609_00583.IsJordanMeasurableColoring`,
  `Papers.arxiv_2609_00583.isJordanMeasurableColoring_def`,
  `Papers.arxiv_2609_00583.volume_frontier_huLiuColorClass`,
  `Papers.arxiv_2609_00583.isJordanMeasurableColoring_huLiuPlaneColoring`:
  Jordan measurability (null-measure color-class boundaries) of the Hu--Liu $21$-coloring.
* `Papers.arxiv_2609_00583.IsUnitAreaRectangleFreeColoring`,
  `Papers.arxiv_2609_00583.minUnitAreaRectangleFreeColors`,
  `Papers.arxiv_2609_00583.isLeast_minUnitAreaRectangleFreeColors`,
  `Papers.arxiv_2609_00583.minUnitAreaRectangleFreeColors_le_twentyOne`,
  `Papers.arxiv_2609_00583.two_le_minUnitAreaRectangleFreeColors`:
  the minimum-color problem and the bounds $2 \le r \le 21$.

## Source correspondence

* `main.tex` (`arXiv:2609.00583v1`):
  - Section 3 Remark 1 (lines 126--128):
    `Papers.arxiv_2609_00583.IsJordanMeasurableColoring`,
    `Papers.arxiv_2609_00583.volume_frontier_huLiuColorClass`,
    `Papers.arxiv_2609_00583.isJordanMeasurableColoring_huLiuPlaneColoring`.
  - Section 3 Problem 1 (`\label{prob:min-colors}`, lines 130--134):
    `Papers.arxiv_2609_00583.IsUnitAreaRectangleFreeColoring`,
    `Papers.arxiv_2609_00583.minUnitAreaRectangleFreeColors`,
    `Papers.arxiv_2609_00583.isLeast_minUnitAreaRectangleFreeColors`,
    `Papers.arxiv_2609_00583.minUnitAreaRectangleFreeColors_le_twentyOne`,
    `Papers.arxiv_2609_00583.two_le_minUnitAreaRectangleFreeColors`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped Pointwise

namespace Papers.arxiv_2609_00583

/-! ### Jordan measurability -/

/-- A coloring `c : X → α` is Jordan-measurable with respect to `μ` when the topological frontier
of every color class `c ⁻¹' {j}` has measure zero. -/
def IsJordanMeasurableColoring {X α : Type*} [TopologicalSpace X] [MeasurableSpace X]
    (μ : MeasureTheory.Measure X) (c : X → α) : Prop :=
  ∀ j : α, μ (frontier (c ⁻¹' {j})) = 0

/-- Definitional unfolding of `IsJordanMeasurableColoring`. -/
theorem isJordanMeasurableColoring_def {X α : Type*} [TopologicalSpace X] [MeasurableSpace X]
    (μ : MeasureTheory.Measure X) (c : X → α) :
    IsJordanMeasurableColoring μ c = (∀ j : α, μ (frontier (c ⁻¹' {j})) = 0) :=
  rfl

private lemma frontier_huLiuColorClass_subset (j : Fin 21) :
    frontier (huLiuColorClass j) ⊆
      ⋃ lam ∈ (triangularLattice : Set ℂ),
        {z : ℂ | z ^ 2 ∈ (5 / 6 : ℝ) • (lam +ᵥ frontier triangularVoronoiCell)} := by
  intro z hz
  by_contra hnot
  simp only [Set.mem_iUnion, Set.mem_ofPred_eq, not_exists] at hnot
  set pq := (existsUnique_scaled_vadd_halfOpenVoronoiCell (z ^ 2)).exists.choose
  have hpq : z ^ 2 ∈
      (5 / 6 : ℝ) • (((pq.1 : ℂ) + (pq.2 : ℂ) * sixthRoot) +ᵥ halfOpenVoronoiCell) :=
    (existsUnique_scaled_vadd_halfOpenVoronoiCell (z ^ 2)).exists.choose_spec
  let lam₀ : ℂ := (pq.1 : ℂ) + (pq.2 : ℂ) * sixthRoot
  have hlam₀ : lam₀ ∈ (triangularLattice : Set ℂ) :=
    mem_triangularLattice_iff.mpr ⟨pq.1, pq.2, rfl⟩
  let j₀ : Fin 21 := huLiuComplexColoring z
  have hpq_mod : (pq.1 - 4 * pq.2) % 21 = (j₀.val : ℤ) := by
    have hnonneg : 0 ≤ (pq.1 - 4 * pq.2) % 21 := Int.emod_nonneg _ (by omega)
    dsimp only [j₀]
    change (pq.1 - 4 * pq.2) % 21 =
      ((((existsUnique_scaled_vadd_halfOpenVoronoiCell (z ^ 2)).exists.choose.1 -
        4 * (existsUnique_scaled_vadd_halfOpenVoronoiCell (z ^ 2)).exists.choose.2) % 21).toNat :
          ℤ)
    exact (Int.toNat_of_nonneg hnonneg).symm
  have hz_cell : z ^ 2 ∈ (5 / 6 : ℝ) • (lam₀ +ᵥ triangularVoronoiCell) := by
    rcases Set.mem_smul_set.mp hpq with ⟨u, hu, heq⟩
    rcases Set.mem_vadd_set.mp hu with ⟨e, he, rfl⟩
    exact Set.mem_smul_set.mpr ⟨lam₀ +ᵥ e,
      Set.mem_vadd_set.mpr ⟨e, halfOpenVoronoiCell_subset_triangularVoronoiCell he, rfl⟩, heq⟩
  let W : Set ℂ := (5 / 6 : ℝ) • (lam₀ +ᵥ interior triangularVoronoiCell)
  have hz_W : z ^ 2 ∈ W := by
    rcases Set.mem_smul_set.mp hz_cell with ⟨u, hu, heq⟩
    rcases Set.mem_vadd_set.mp hu with ⟨e, he, rfl⟩
    have he_not_fr : e ∉ frontier triangularVoronoiCell := by
      intro he_fr
      apply hnot lam₀ hlam₀
      exact Set.mem_smul_set.mpr ⟨lam₀ +ᵥ e, Set.mem_vadd_set.mpr ⟨e, he_fr, rfl⟩, heq⟩
    have he_int : e ∈ interior triangularVoronoiCell := by
      change e ∉ closure triangularVoronoiCell \ interior triangularVoronoiCell at he_not_fr
      rw [isClosed_triangularVoronoiCell.closure_eq] at he_not_fr
      by_contra he_nint
      exact he_not_fr ⟨he, he_nint⟩
    exact Set.mem_smul_set.mpr ⟨lam₀ +ᵥ e, Set.mem_vadd_set.mpr ⟨e, he_int, rfl⟩, heq⟩
  have hW_eq : W = (fun x : ℂ ↦ (5 / 6 : ℝ)⁻¹ • x - lam₀) ⁻¹' interior triangularVoronoiCell := by
    ext x
    have h56 : (5 / 6 : ℝ) ≠ 0 := by norm_num
    simp only [W, Set.mem_preimage, Set.mem_smul_set_iff_inv_smul_mem₀ h56, Set.mem_vadd_set,
      vadd_eq_add]
    constructor
    · rintro ⟨e, he, heq⟩
      have hsub : (5 / 6 : ℝ)⁻¹ • x - lam₀ = e := by
        rw [← heq]
        ring
      rwa [hsub]
    · intro hx
      refine ⟨(5 / 6 : ℝ)⁻¹ • x - lam₀, hx, ?_⟩
      simp only [Complex.real_smul]
      push_cast
      ring
  have hW_open : IsOpen W := by
    rw [hW_eq]
    exact isOpen_interior.preimage (by fun_prop)
  let U : Set ℂ := (fun w : ℂ ↦ w ^ 2) ⁻¹' W
  have hU_open : IsOpen U := hW_open.preimage (continuous_pow 2)
  have hz_U : z ∈ U := hz_W
  have hU_sub_j₀ : U ⊆ huLiuColorClass j₀ := by
    intro w hw
    rcases Set.mem_smul_set.mp hw with ⟨u, hu, heq⟩
    rcases Set.mem_vadd_set.mp hu with ⟨e, he, rfl⟩
    have he_half : e ∈ halfOpenVoronoiCell :=
      interior_triangularVoronoiCell_subset_halfOpenVoronoiCell he
    rw [huLiuColorClass_def]
    exact ⟨pq.1, pq.2, hpq_mod, Set.mem_smul_set.mpr
      ⟨lam₀ +ᵥ e, Set.mem_vadd_set.mpr ⟨e, he_half, rfl⟩, heq⟩⟩
  by_cases hj : j = j₀
  · rw [hj] at hz
    have hz_int : z ∈ interior (huLiuColorClass j₀) :=
      mem_interior.mpr ⟨U, hU_sub_j₀, hU_open, hz_U⟩
    exact hz.2 hz_int
  · have hU_disj : Disjoint U (huLiuColorClass j) := by
      rw [Set.disjoint_left]
      intro w hwU hwj
      have hwj₀ := hU_sub_j₀ hwU
      rw [mem_huLiuColorClass_iff] at hwj hwj₀
      exact hj (hwj.symm.trans hwj₀)
    have hz_nclos : z ∉ closure (huLiuColorClass j) := by
      rw [mem_closure_iff]
      push Not
      exact ⟨U, hU_open, hz_U, hU_disj.inter_eq⟩
    exact hz_nclos hz.1

private lemma volume_quadric_eq_zero {a b c : ℝ} (hab : a ≠ 0 ∨ b ≠ 0) :
    MeasureTheory.volume {z : ℂ | a * (z ^ 2).re + b * (z ^ 2).im = c} = 0 := by
  let w₀ : ℂ := (a : ℂ) - (b : ℂ) * Complex.I
  have hw₀_ne : w₀ ≠ 0 := by
    intro h0
    have hre : w₀.re = 0 := by rw [h0]; simp
    have him : w₀.im = 0 := by rw [h0]; simp
    simp only [w₀, Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
      Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, Complex.sub_im, Complex.mul_im,
      zero_sub, add_zero] at hre him
    rcases hab with ha | hb
    · exact ha hre
    · exact hb (neg_eq_zero.mp him)
  let r : ℝ := ‖w₀‖
  have hr_pos : 0 < r := norm_pos_iff.mpr hw₀_ne
  have hdiv_ne : w₀ / (r : ℂ) ≠ 0 := div_ne_zero hw₀_ne (Complex.ofReal_ne_zero.mpr hr_pos.ne')
  let u : ℂ := Complex.exp (Complex.log (w₀ / (r : ℂ)) / 2)
  have hu_sq : u ^ 2 = w₀ / (r : ℂ) := by
    dsimp only [u]
    rw [sq, ← Complex.exp_add, add_halves, Complex.exp_log hdiv_ne]
  have hu_norm : ‖u‖ = 1 := by
    have hsq : ‖u‖ ^ 2 = 1 := by
      rw [← norm_pow, hu_sq, norm_div, Complex.norm_of_nonneg hr_pos.le, div_self hr_pos.ne']
    nlinarith [norm_nonneg u]
  have hu_ne : u ≠ 0 := norm_ne_zero_iff.mp (by rw [hu_norm]; exact one_ne_zero)
  let e : ℂ ≃ₗᵢ[ℝ] ℂ :=
    { toFun := fun z ↦ u * z
      invFun := fun z ↦ u⁻¹ * z
      left_inv := fun z ↦ by dsimp only; rw [← mul_assoc, inv_mul_cancel₀ hu_ne, one_mul]
      right_inv := fun z ↦ by dsimp only; rw [← mul_assoc, mul_inv_cancel₀ hu_ne, one_mul]
      map_add' := fun x y ↦ mul_add u x y
      map_smul' := fun t z ↦ by simp only [Complex.real_smul, RingHom.id_apply]; ring
      norm_map' := fun z ↦ by change ‖u * z‖ = ‖z‖; rw [norm_mul, hu_norm, one_mul] }
  let T : Set ℂ := {z' : ℂ | z'.re ^ 2 - z'.im ^ 2 = c / r}
  have hT_closed : IsClosed T :=
    isClosed_eq ((Complex.continuous_re.pow 2).sub (Complex.continuous_im.pow 2)) continuous_const
  have hpre_e : {z : ℂ | a * (z ^ 2).re + b * (z ^ 2).im = c} = e ⁻¹' T := by
    ext z
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, T]
    have hez : (e z).re ^ 2 - (e z).im ^ 2 = (a * (z ^ 2).re + b * (z ^ 2).im) / r := by
      have hsq_re : (e z).re ^ 2 - (e z).im ^ 2 = ((e z) ^ 2).re := by
        symm
        rw [sq, Complex.mul_re, sq, sq]
      have hmul_sq : (e z) ^ 2 = (w₀ * z ^ 2) / (r : ℂ) := by
        change (u * z) ^ 2 = (w₀ * z ^ 2) / (r : ℂ)
        rw [mul_pow, hu_sq]
        ring
      have hdiv_re : ((w₀ * z ^ 2) / (r : ℂ)).re = (w₀ * z ^ 2).re / r := by
        rw [div_eq_mul_inv, ← Complex.ofReal_inv, mul_comm, Complex.re_ofReal_mul]
        ring
      have hw₀_re : (w₀ * z ^ 2).re = a * (z ^ 2).re + b * (z ^ 2).im := by
        simp only [w₀, Complex.mul_re, Complex.sub_re, Complex.ofReal_re, Complex.I_re, mul_zero,
          Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, Complex.sub_im, Complex.mul_im,
          zero_sub]
        ring
      rw [hsq_re, hmul_sq, hdiv_re, hw₀_re]
    rw [hez, div_eq_div_iff hr_pos.ne' hr_pos.ne']
    constructor
    · intro h; rw [h]
    · intro h; exact mul_right_cancel₀ hr_pos.ne' h
  let S : Set (ℝ × ℝ) := {xy : ℝ × ℝ | xy.1 ^ 2 - xy.2 ^ 2 = c / r}
  have hS_closed : IsClosed S :=
    isClosed_eq ((continuous_fst.pow 2).sub (continuous_snd.pow 2)) continuous_const
  have hpre_prod : T = Complex.measurableEquivRealProd ⁻¹' S := by
    ext z'
    simp [T, S]
  have hvol_S : MeasureTheory.volume S = 0 := by
    rw [MeasureTheory.Measure.volume_eq_prod,
      MeasureTheory.Measure.prod_apply hS_closed.measurableSet]
    have hfiber : ∀ x : ℝ, MeasureTheory.volume (Prod.mk x ⁻¹' S) = 0 := by
      intro x
      have hsub : Prod.mk x ⁻¹' S ⊆
          ({Real.sqrt (x ^ 2 - c / r), -Real.sqrt (x ^ 2 - c / r)} : Set ℝ) := by
        intro y hy
        change x ^ 2 - y ^ 2 = c / r at hy
        have hnonneg : 0 ≤ x ^ 2 - c / r := by nlinarith [sq_nonneg y]
        have hsq_y : y ^ 2 = Real.sqrt (x ^ 2 - c / r) ^ 2 := by
          rw [Real.sq_sqrt hnonneg]
          linarith
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq_y with h1 | h2
        · exact Set.mem_insert_iff.mpr (Or.inl h1)
        · exact Set.mem_insert_iff.mpr (Or.inr (Set.mem_singleton_iff.mpr h2))
      have hfin : ({Real.sqrt (x ^ 2 - c / r), -Real.sqrt (x ^ 2 - c / r)} : Set ℝ).Finite :=
        Set.toFinite _
      exact MeasureTheory.measure_mono_null hsub (hfin.measure_zero MeasureTheory.volume)
    simp_rw [hfiber, MeasureTheory.lintegral_zero]
  have hvol_T : MeasureTheory.volume T = 0 := by
    rw [hpre_prod, Complex.volume_preserving_equiv_real_prod.measure_preimage
      hS_closed.measurableSet.nullMeasurableSet, hvol_S]
  rw [hpre_e, e.measurePreserving.measure_preimage hT_closed.measurableSet.nullMeasurableSet,
    hvol_T]

private lemma volume_scaled_vadd_frontier_preimage_sq_eq_zero (lam : ℂ) :
    MeasureTheory.volume
      {z : ℂ | z ^ 2 ∈ (5 / 6 : ℝ) • (lam +ᵥ frontier triangularVoronoiCell)} = 0 := by
  let S1 : Set ℂ :=
    {z : ℂ | (12 / 5 : ℝ) * (z ^ 2).re + 0 * (z ^ 2).im = 2 * lam.re + 1}
  let S2 : Set ℂ :=
    {z : ℂ | (12 / 5 : ℝ) * (z ^ 2).re + 0 * (z ^ 2).im = 2 * lam.re - 1}
  let S3 : Set ℂ :=
    {z : ℂ | (6 / 5 : ℝ) * (z ^ 2).re + (6 * Real.sqrt 3 / 5 : ℝ) * (z ^ 2).im =
      lam.re + Real.sqrt 3 * lam.im + 1}
  let S4 : Set ℂ :=
    {z : ℂ | (6 / 5 : ℝ) * (z ^ 2).re + (6 * Real.sqrt 3 / 5 : ℝ) * (z ^ 2).im =
      lam.re + Real.sqrt 3 * lam.im - 1}
  let S5 : Set ℂ :=
    {z : ℂ | (-6 / 5 : ℝ) * (z ^ 2).re + (6 * Real.sqrt 3 / 5 : ℝ) * (z ^ 2).im =
      Real.sqrt 3 * lam.im - lam.re + 1}
  let S6 : Set ℂ :=
    {z : ℂ | (-6 / 5 : ℝ) * (z ^ 2).re + (6 * Real.sqrt 3 / 5 : ℝ) * (z ^ 2).im =
      Real.sqrt 3 * lam.im - lam.re - 1}
  have hsub :
      {z : ℂ | z ^ 2 ∈ (5 / 6 : ℝ) • (lam +ᵥ frontier triangularVoronoiCell)} ⊆
        S1 ∪ (S2 ∪ (S3 ∪ (S4 ∪ (S5 ∪ S6)))) := by
    intro z hz
    rcases Set.mem_smul_set.mp hz with ⟨u, hu, heq⟩
    rcases Set.mem_vadd_set.mp hu with ⟨w, hw, rfl⟩
    have hw_eq : w = ((6 / 5 : ℝ) : ℂ) * z ^ 2 - lam := by
      have hmul := congr_arg ((6 / 5 : ℝ) • ·) heq
      rw [smul_smul, show (6 / 5 : ℝ) * (5 / 6 : ℝ) = 1 by norm_num, one_smul,
        vadd_eq_add] at hmul
      rw [Complex.real_smul] at hmul
      rw [← hmul]
      ring
    have hw_re : w.re = (6 / 5 : ℝ) * (z ^ 2).re - lam.re := by
      rw [hw_eq, Complex.sub_re, Complex.re_ofReal_mul]
    have hw_im : w.im = (6 / 5 : ℝ) * (z ^ 2).im - lam.im := by
      rw [hw_eq, Complex.sub_im, Complex.im_ofReal_mul]
    have hlines := frontier_triangularVoronoiCell_subset_re_im hw
    change |2 * w.re| = 1 ∨ |w.re + Real.sqrt 3 * w.im| = 1 ∨
      |Real.sqrt 3 * w.im - w.re| = 1 at hlines
    rcases hlines with h1 | h2 | h3
    · rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1) |>.mp h1 with h1p | h1n
      · left; change (12 / 5 : ℝ) * (z ^ 2).re + 0 * (z ^ 2).im = 2 * lam.re + 1
        rw [hw_re] at h1p; linarith
      · right; left; change (12 / 5 : ℝ) * (z ^ 2).re + 0 * (z ^ 2).im = 2 * lam.re - 1
        rw [hw_re] at h1n; linarith
    · rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1) |>.mp h2 with h2p | h2n
      · right; right; left
        change (6 / 5 : ℝ) * (z ^ 2).re + (6 * Real.sqrt 3 / 5 : ℝ) * (z ^ 2).im =
          lam.re + Real.sqrt 3 * lam.im + 1
        rw [hw_re, hw_im] at h2p; linarith
      · right; right; right; left
        change (6 / 5 : ℝ) * (z ^ 2).re + (6 * Real.sqrt 3 / 5 : ℝ) * (z ^ 2).im =
          lam.re + Real.sqrt 3 * lam.im - 1
        rw [hw_re, hw_im] at h2n; linarith
    · rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1) |>.mp h3 with h3p | h3n
      · right; right; right; right; left
        change (-6 / 5 : ℝ) * (z ^ 2).re + (6 * Real.sqrt 3 / 5 : ℝ) * (z ^ 2).im =
          Real.sqrt 3 * lam.im - lam.re + 1
        rw [hw_re, hw_im] at h3p; linarith
      · right; right; right; right; right
        change (-6 / 5 : ℝ) * (z ^ 2).re + (6 * Real.sqrt 3 / 5 : ℝ) * (z ^ 2).im =
          Real.sqrt 3 * lam.im - lam.re - 1
        rw [hw_re, hw_im] at h3n; linarith
  have h1 : MeasureTheory.volume S1 = 0 := volume_quadric_eq_zero (Or.inl (by norm_num))
  have h2 : MeasureTheory.volume S2 = 0 := volume_quadric_eq_zero (Or.inl (by norm_num))
  have h3 : MeasureTheory.volume S3 = 0 := volume_quadric_eq_zero (Or.inl (by norm_num))
  have h4 : MeasureTheory.volume S4 = 0 := volume_quadric_eq_zero (Or.inl (by norm_num))
  have h5 : MeasureTheory.volume S5 = 0 := volume_quadric_eq_zero (Or.inl (by norm_num))
  have h6 : MeasureTheory.volume S6 = 0 := volume_quadric_eq_zero (Or.inl (by norm_num))
  refine MeasureTheory.measure_mono_null hsub ?_
  exact MeasureTheory.measure_union_null h1
    (MeasureTheory.measure_union_null h2
      (MeasureTheory.measure_union_null h3
        (MeasureTheory.measure_union_null h4
          (MeasureTheory.measure_union_null h5 h6))))

/-- Each color class `huLiuColorClass j` has a topological frontier of planar Lebesgue
measure zero. -/
theorem volume_frontier_huLiuColorClass (j : Fin 21) :
    MeasureTheory.volume (frontier (huLiuColorClass j)) = 0 := by
  refine MeasureTheory.measure_mono_null (frontier_huLiuColorClass_subset j) ?_
  rw [MeasureTheory.measure_biUnion_null_iff countable_triangularLattice]
  intro lam _
  exact volume_scaled_vadd_frontier_preimage_sq_eq_zero lam

/-- The planar Hu--Liu $21$-coloring `huLiuPlaneColoring` is Jordan-measurable
with respect to planar Lebesgue measure `MeasureTheory.volume`. -/
theorem isJordanMeasurableColoring_huLiuPlaneColoring :
    IsJordanMeasurableColoring MeasureTheory.volume huLiuPlaneColoring := by
  rw [isJordanMeasurableColoring_def]
  intro j
  have hpre : huLiuPlaneColoring ⁻¹' {j} =
      planeLinearIsometryEquiv.toHomeomorph ⁻¹' huLiuColorClass j := by
    ext x
    simp [huLiuPlaneColoring_def, huLiuColorClass_eq_preimage]
  rw [hpre, ← planeLinearIsometryEquiv.toHomeomorph.preimage_frontier]
  change MeasureTheory.volume
    (planeLinearIsometryEquiv ⁻¹' frontier (huLiuColorClass j)) = 0
  have hmeas : MeasurableSet (frontier (huLiuColorClass j)) :=
    isClosed_frontier.measurableSet
  rw [measurePreserving_planeLinearIsometryEquiv.measure_preimage hmeas.nullMeasurableSet]
  exact volume_frontier_huLiuColorClass j

/-! ### Minimum number of colors for unit-area rectangle avoidance -/

/-- A coloring `c : EuclideanSpace ℝ (Fin 2) → α` avoids monochromatic unit-area rectangles when
no rectangle `A B C D` with `dist A B * dist A D = 1` is monochromatic under `c`. -/
def IsUnitAreaRectangleFreeColoring {α : Type*} (c : EuclideanSpace ℝ (Fin 2) → α) : Prop :=
  ∀ A B C D : EuclideanSpace ℝ (Fin 2),
    IsRectangle A B C D → dist A B * dist A D = 1 → ¬ IsMonochromaticQuad c A B C D

/-- Definitional unfolding of `IsUnitAreaRectangleFreeColoring`. -/
theorem isUnitAreaRectangleFreeColoring_def {α : Type*} (c : EuclideanSpace ℝ (Fin 2) → α) :
    IsUnitAreaRectangleFreeColoring c =
      (∀ A B C D : EuclideanSpace ℝ (Fin 2),
        IsRectangle A B C D → dist A B * dist A D = 1 → ¬ IsMonochromaticQuad c A B C D) :=
  rfl

/-- The minimum number of colors `r : ℕ` admitting a unit-area-rectangle-free `r`-coloring of
`EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def minUnitAreaRectangleFreeColors : ℕ :=
  sInf {r : ℕ | ∃ c : EuclideanSpace ℝ (Fin 2) → Fin r, IsUnitAreaRectangleFreeColoring c}

/-- Definitional unfolding of `minUnitAreaRectangleFreeColors`. -/
theorem minUnitAreaRectangleFreeColors_def :
    minUnitAreaRectangleFreeColors =
      sInf {r : ℕ | ∃ c : EuclideanSpace ℝ (Fin 2) → Fin r, IsUnitAreaRectangleFreeColoring c} :=
  rfl

private lemma twentyOne_mem_unitAreaRectangleFreeColors :
    21 ∈ {r : ℕ | ∃ c : EuclideanSpace ℝ (Fin 2) → Fin r, IsUnitAreaRectangleFreeColoring c} := by
  refine ⟨huLiuPlaneColoring, fun A B C D hR hprod ↦ ?_⟩
  exact not_isMonochromaticQuad_huLiuPlaneColoring hR.isParallelogram hprod

/-- `minUnitAreaRectangleFreeColors` is the least natural number `r` admitting
a unit-area-rectangle-free `r`-coloring of the Euclidean plane. -/
theorem isLeast_minUnitAreaRectangleFreeColors :
    IsLeast {r : ℕ | ∃ c : EuclideanSpace ℝ (Fin 2) → Fin r, IsUnitAreaRectangleFreeColoring c}
      minUnitAreaRectangleFreeColors := by
  rw [minUnitAreaRectangleFreeColors_def]
  exact ⟨Nat.sInf_mem ⟨21, twentyOne_mem_unitAreaRectangleFreeColors⟩,
    fun _ hr ↦ Nat.sInf_le hr⟩

/-- Upper bound: at most $21$ colors are needed to avoid monochromatic unit-area rectangles in the
Euclidean plane. -/
theorem minUnitAreaRectangleFreeColors_le_twentyOne :
    minUnitAreaRectangleFreeColors ≤ 21 :=
  isLeast_minUnitAreaRectangleFreeColors.2 twentyOne_mem_unitAreaRectangleFreeColors

/-- Lower bound: at least $2$ colors are required to avoid monochromatic unit-area rectangles in the
Euclidean plane. -/
theorem two_le_minUnitAreaRectangleFreeColors :
    2 ≤ minUnitAreaRectangleFreeColors := by
  obtain ⟨c, hc⟩ := isLeast_minUnitAreaRectangleFreeColors.1
  let A : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(0 : ℝ), 0]
  let B : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(1 : ℝ), 0]
  let C : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(1 : ℝ), 1]
  let D : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(0 : ℝ), 1]
  have hR : IsRectangle A B C D := by
    rw [isRectangle_def, isParallelogram_def]
    refine ⟨?_, ?_⟩
    · ext i
      fin_cases i <;> simp [A, B, C, D]
    · rw [PiLp.inner_apply, Fin.sum_univ_two]
      simp [A, B, D]
  have hprod : dist A B * dist A D = 1 := by
    have hAB : dist A B = 1 := by
      rw [dist_comm, dist_eq_norm, EuclideanSpace.norm_eq, Fin.sum_univ_two]
      simp [A, B]
    have hAD : dist A D = 1 := by
      rw [dist_comm, dist_eq_norm, EuclideanSpace.norm_eq, Fin.sum_univ_two]
      simp [A, D]
    rw [hAB, hAD, mul_one]
  have hnot := hc A B C D hR hprod
  by_contra! hlt
  rcases (by omega : minUnitAreaRectangleFreeColors = 0 ∨
      minUnitAreaRectangleFreeColors = 1) with h0 | h1
  · have hlt0 : (c A).val < 0 := h0 ▸ (c A).isLt
    omega
  · have hfin : ∀ x y : EuclideanSpace ℝ (Fin 2), c x = c y := fun x y ↦ by
      apply Fin.ext
      have hx : (c x).val < 1 := h1 ▸ (c x).isLt
      have hy : (c y).val < 1 := h1 ▸ (c y).isLt
      omega
    exact hnot (by rw [isMonochromaticQuad_def]; exact ⟨hfin A B, hfin B C, hfin C D⟩)

end Papers.arxiv_2609_00583
