module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Calvin Ang, Sungyoon Kim, Mert Pilanci,
   "Optimal Scalar Quantization for Matrix Multiplication: Closed-Form Density and Phase
   Transition", arXiv:2603.19559 (v1), https://arxiv.org/abs/2603.19559. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.HasLaw
public import Papers.arxiv_2603_19559.CompandingQuantizer
public import Papers.arxiv_2603_19559.VarianceDecomposition

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.MeasureTheory.Integral.Prod
import Papers.arxiv_2603_19559.ScalarHighRate
import TauCeti.Probability.Density

/-!
# Orthogonal Product Variance Rearrangement and Compact-Box Partition Lower Bounds

This module formalizes the 1D variance rearrangement inequality, the orthogonal $L^2(U \times V)$
product variance lower bound, truncated cube-root density convergence, and the two-sided
compact-box partition distortion lower bound used in the general converse proofs of
`arXiv:2603.19559v1` under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2603.19559».div_twelve_cube_le_setIntegral_sub_sq`,
  `Papers.«arxiv-2603.19559».div_twelve_cube_le_setIntegral_sub_sq_of_subset_Icc`: 1D variance
  rearrangement inequalities.
- `Papers.«arxiv-2603.19559».setMean`, `Papers.«arxiv-2603.19559».setIntegral_prod_sub_mul_eq`,
  `Papers.«arxiv-2603.19559».setIntegral_prod_sub_mul_ge`,
  `Papers.«arxiv-2603.19559».setIntegral_prod_weighted_fubini_lb`,
  `Papers.«arxiv-2603.19559».setIntegral_prod_fubini_lb`: orthogonal $L^2(U \times V)$ product
  variance identity and Fubini lower bounds.
- `Papers.«arxiv-2603.19559».matMulMSE_ge_of_setIntegral_Icc`,
  `Papers.«arxiv-2603.19559».continuous_setIntegral_Icc_param`,
  `Papers.«arxiv-2603.19559».tendsto_setIntegral_Icc_of_integrable`,
  `Papers.«arxiv-2603.19559».tendsto_truncated_cubeRoot_of_ae`,
  `Papers.«arxiv-2603.19559».tendsto_truncated_cubeRootY_of_ae`,
  `Papers.«arxiv-2603.19559».ae_integrable_and_condSecondMoment_of_hasLaw`: pair-i.i.d. box
  truncation and almost-everywhere conditional second-moment identities.
- `Papers.«arxiv-2603.19559».integrableOn_fXY_quant_box`,
  `Papers.«arxiv-2603.19559».compact_box_two_sided_lb`: compact-box partition distortion lower
  bound.

## Source correspondence

- Section 2.2 (`\label{thm:main_general}`) and Appendix B.5 (`\label{app:scalar_converse}`):
  compact-box variance rearrangement and partition lower bounds.
-/

public section

noncomputable section

namespace Papers.arxiv_2603_19559

open MeasureTheory ProbabilityTheory Filter Topology Set
/-! ### Part 1: 1D Variance Rearrangement Inequality -/

/-- One-dimensional variance rearrangement inequality: for any measurable set `U : Set ℝ` of
finite measure and any `c : ℝ` such that `(x - c) ^ 2` is integrable on `U`,
`(volume.real U) ^ 3 / 12 ≤ ∫ x in U, (x - c) ^ 2`. -/
theorem div_twelve_cube_le_setIntegral_sub_sq {U : Set ℝ}
    (hU_meas : MeasurableSet U) (hU_fin : volume U ≠ ⊤) (c : ℝ)
    (hU_int : IntegrableOn (fun x : ℝ ↦ (x - c) ^ 2) U) :
    (volume.real U) ^ 3 / 12 ≤ ∫ x in U, (x - c) ^ 2 := by
  let w : ℝ := volume.real U
  let a : ℝ := c - w / 2; let b : ℝ := c + w / 2; let I : Set ℝ := Set.Icc a b
  have hw_nn : 0 ≤ w := measureReal_nonneg
  have hab : a ≤ b := by dsimp [a, b]; linarith
  have hI_fin : volume I ≠ ⊤ := (isCompact_Icc (a := a) (b := b)).measure_lt_top.ne
  have hI_vol : volume.real I = w := by rw [Real.volume_real_Icc_of_le hab]; dsimp [a, b]; ring
  have hI_int : IntegrableOn (fun x : ℝ ↦ (x - c) ^ 2) I :=
    ((continuous_id.sub continuous_const).pow 2).continuousOn.integrableOn_Icc
  have hUd_m : MeasurableSet (U \ I) := hU_meas.diff measurableSet_Icc
  have hId_m : MeasurableSet (I \ U) := measurableSet_Icc.diff hU_meas
  have hUI_fin : volume (U ∩ I) ≠ ⊤ := ne_top_of_le_ne_top hU_fin (measure_mono inter_subset_left)
  have hUd_fin : volume (U \ I) ≠ ⊤ := ne_top_of_le_ne_top hU_fin (measure_mono sdiff_subset)
  have hId_fin : volume (I \ U) ≠ ⊤ := ne_top_of_le_ne_top hI_fin (measure_mono sdiff_subset)
  have hdisj_IU : Disjoint (U ∩ I) (I \ U) := Set.disjoint_left.2 fun _ h1 h2 ↦ h2.2 h1.1
  have hvol_diff : volume.real (I \ U) = volume.real (U \ I) := by
    have hU := congrArg volume.real (inter_union_sdiff U I).symm
    have hI := congrArg volume.real (inter_union_sdiff I U).symm
    rw [measureReal_union disjoint_inf_sdiff hUd_m hUI_fin hUd_fin] at hU
    rw [inter_comm I U, measureReal_union hdisj_IU hId_m hUI_fin hId_fin, hI_vol] at hI
    change w = _ at hU; linarith
  have h_le_Ud : (w / 2) ^ 2 * volume.real (U \ I) ≤ ∫ x in U \ I, (x - c) ^ 2 := by
    have h1 := setIntegral_mono_on (integrableOn_const hUd_fin (C := (w / 2) ^ 2))
      (hU_int.mono_set sdiff_subset) hUd_m fun x hx ↦ by
        have h_abs : w / 2 < |x - c| := by
          by_contra! hle; rw [abs_le] at hle
          exact hx.2 ⟨by dsimp [a]; linarith, by dsimp [b]; linarith⟩
        rw [← sq_abs (x - c)]; exact pow_le_pow_left₀ (by positivity) h_abs.le 2
    rwa [setIntegral_const, smul_eq_mul, mul_comm] at h1
  have h_le_Id : ∫ x in I \ U, (x - c) ^ 2 ≤ (w / 2) ^ 2 * volume.real (I \ U) := by
    have h1 := setIntegral_mono_on (hI_int.mono_set sdiff_subset)
      (integrableOn_const hId_fin (C := (w / 2) ^ 2)) hId_m fun x hx ↦ by
        have h_abs : |x - c| ≤ w / 2 := by
          dsimp [I, a, b] at hx; exact abs_le.2 ⟨by linarith [hx.1.1], by linarith [hx.1.2]⟩
        rw [← sq_abs (x - c)]; exact pow_le_pow_left₀ (abs_nonneg _) h_abs 2
    rwa [setIntegral_const, smul_eq_mul, mul_comm] at h1
  have h_int_U : ∫ x in U, (x - c) ^ 2 =
      (∫ x in U ∩ I, (x - c) ^ 2) + ∫ x in U \ I, (x - c) ^ 2 := by
    conv_lhs => rw [(inter_union_sdiff U I).symm]
    exact setIntegral_union disjoint_inf_sdiff hUd_m
      (hU_int.mono_set inter_subset_left) (hU_int.mono_set sdiff_subset)
  have h_int_I : ∫ x in I, (x - c) ^ 2 =
      (∫ x in U ∩ I, (x - c) ^ 2) + ∫ x in I \ U, (x - c) ^ 2 := by
    conv_lhs => rw [(inter_union_sdiff I U).symm, inter_comm I U]
    exact setIntegral_union hdisj_IU hId_m
      (hI_int.mono_set inter_subset_right) (hI_int.mono_set sdiff_subset)
  have h_cube := div_twelve_cube_le_integral_Icc_sub_sq hab c
  rw [show b - a = w by dsimp [a, b]; ring] at h_cube
  linarith [hvol_diff ▸ h_le_Id]

/-- Bounded-interval specialization of `div_twelve_cube_le_setIntegral_sub_sq` for measurable
subsets of `Set.Icc (-M) M`. -/
theorem div_twelve_cube_le_setIntegral_sub_sq_of_subset_Icc {U : Set ℝ} {M : ℝ}
    (hU_meas : MeasurableSet U) (hU_sub : U ⊆ Set.Icc (-M) M) (c : ℝ) :
    (volume.real U) ^ 3 / 12 ≤ ∫ x in U, (x - c) ^ 2 :=
  div_twelve_cube_le_setIntegral_sub_sq hU_meas
    (ne_top_of_le_ne_top (isCompact_Icc (a := -M) (b := M)).measure_lt_top.ne
      (measure_mono hU_sub)) c
    (((continuous_id.sub continuous_const).pow 2).continuousOn.integrableOn_Icc.mono_set hU_sub)

/-! ### Part 2: Orthogonal $L^2(U \times V)$ Product Variance and Fubini Lower Bounds -/

/-- Mean value `(volume.real U)⁻¹ * ∫ x in U, x` of the identity function on `U : Set ℝ`. -/
def setMean (U : Set ℝ) : ℝ :=
  (volume.real U)⁻¹ * ∫ x in U, x

theorem setMean_def (U : Set ℝ) :
    setMean U = (volume.real U)⁻¹ * ∫ x in U, x := by
  rfl

private theorem volume_ne_top_of_isBounded {U : Set ℝ} (hU_bd : Bornology.IsBounded U) :
    volume U ≠ ⊤ :=
  ne_top_of_le_ne_top hU_bd.isCompact_closure.measure_lt_top.ne (measure_mono subset_closure)

private theorem integrableOn_continuous_of_isBounded {U : Set ℝ}
    (hU_bd : Bornology.IsBounded U) {g : ℝ → ℝ} (hg : Continuous g) : IntegrableOn g U :=
  (hg.continuousOn.integrableOn_compact hU_bd.isCompact_closure).mono_set subset_closure

private theorem setIntegral_sq_sub_eq {U : Set ℝ}
    (hU_bd : Bornology.IsBounded U) (hU_pos : 0 < volume.real U) (u v : ℝ) :
    ∫ x in U, (u * x - v) ^ 2 =
      u ^ 2 * (∫ x in U, (x - setMean U) ^ 2) + volume.real U * (u * setMean U - v) ^ 2 := by
  let mx : ℝ := setMean U; let d : ℝ := u * mx - v
  have hint_id : IntegrableOn (fun x : ℝ ↦ x) U :=
    integrableOn_continuous_of_isBounded hU_bd continuous_id
  have h_zero : ∫ x in U, (x - mx) = 0 := by
    rw [integral_sub hint_id (integrableOn_const (volume_ne_top_of_isBounded hU_bd)),
      setIntegral_const, smul_eq_mul,
      show mx = (volume.real U)⁻¹ * ∫ x in U, x from setMean_def U,
      ← mul_assoc, mul_inv_cancel₀ hU_pos.ne', one_mul, sub_self]
  have hid : (fun x : ℝ ↦ (u * x - v) ^ 2) =
      fun x ↦ (u ^ 2 * (x - mx) ^ 2 + d ^ 2) + 2 * u * d * (x - mx) := by ext x; dsimp [d]; ring
  have h1 : IntegrableOn (fun x : ℝ ↦ u ^ 2 * (x - mx) ^ 2) U :=
    integrableOn_continuous_of_isBounded hU_bd (by fun_prop)
  have h2 : IntegrableOn (fun _ : ℝ ↦ d ^ 2) U :=
    integrableOn_const (volume_ne_top_of_isBounded hU_bd)
  have h12 : IntegrableOn (fun x : ℝ ↦ u ^ 2 * (x - mx) ^ 2 + d ^ 2) U := h1.add h2
  have h3 : IntegrableOn (fun x : ℝ ↦ 2 * u * d * (x - mx)) U :=
    integrableOn_continuous_of_isBounded hU_bd (by fun_prop)
  rw [hid, integral_add h12 h3, integral_add h1 h2, integral_const_mul,
    integral_const_mul, h_zero, mul_zero, add_zero, setIntegral_const, smul_eq_mul,
    mul_comm (volume.real U)]

private theorem setIntegral_prod_swap_aux (U V : Set ℝ) (φ : ℝ × ℝ → ℝ) :
    ∫ p in U ×ˢ V, φ p = ∫ q in V ×ˢ U, φ (q.2, q.1) := by
  rw [Measure.volume_eq_prod ℝ ℝ]; exact (MeasureTheory.setIntegral_prod_swap U V φ).symm

/-- Exact four-term orthogonal $L^2(U \times V)$ variance decomposition for
`∫ p in U ×ˢ V, (p.1 * p.2 - a * b) ^ 2`. -/
theorem setIntegral_prod_sub_mul_eq {U V : Set ℝ}
    (hU_bd : Bornology.IsBounded U) (hV_bd : Bornology.IsBounded V)
    (hU_pos : 0 < volume.real U) (hV_pos : 0 < volume.real V) (a b : ℝ) :
    ∫ p in U ×ˢ V, (p.1 * p.2 - a * b) ^ 2 =
      (volume.real V * setMean V ^ 2) * (∫ x in U, (x - setMean U) ^ 2) +
        (volume.real U * setMean U ^ 2) * (∫ y in V, (y - setMean V) ^ 2) +
        (∫ x in U, (x - setMean U) ^ 2) * (∫ y in V, (y - setMean V) ^ 2) +
        volume.real U * volume.real V * (setMean U * setMean V - a * b) ^ 2 := by
  have hint : Integrable (fun p : ℝ × ℝ ↦ (p.1 * p.2 - a * b) ^ 2)
      ((volume.restrict U).prod (volume.restrict V)) := by
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod ℝ ℝ]
    exact ((by fun_prop : Continuous fun p : ℝ × ℝ ↦ (p.1 * p.2 - a * b) ^ 2).continuousOn
      |>.integrableOn_compact (hU_bd.prod hV_bd).isCompact_closure).mono_set subset_closure
  rw [Measure.volume_eq_prod ℝ ℝ, ← Measure.prod_restrict, integral_prod_symm _ hint]
  have h_in : ∀ y : ℝ, ∫ x in U, (x * y - a * b) ^ 2 = y ^ 2 * (∫ x in U, (x - setMean U) ^ 2) +
      volume.real U * (y * setMean U - a * b) ^ 2 := fun y ↦ by
    simpa [mul_comm y] using setIntegral_sq_sub_eq hU_bd hU_pos y (a * b)
  simp_rw [h_in]
  rw [integral_add (integrableOn_continuous_of_isBounded hV_bd (by fun_prop))
      (integrableOn_continuous_of_isBounded hV_bd (by fun_prop)),
    integral_mul_const, integral_const_mul]
  simp_rw [mul_comm _ (setMean U)]
  rw [show ∫ y in V, y ^ 2 = (∫ y in V, (y - setMean V) ^ 2) + volume.real V * setMean V ^ 2 by
      simpa using setIntegral_sq_sub_eq hV_bd hV_pos 1 0,
    setIntegral_sq_sub_eq hV_bd hV_pos (setMean U) (a * b)]
  ring

/-- Orthogonal $L^2(U \times V)$ product variance lower bound for arbitrary bounded measurable
sets `U, V : Set ℝ`. -/
theorem setIntegral_prod_sub_mul_ge {U V : Set ℝ}
    (hU_meas : MeasurableSet U) (hV_meas : MeasurableSet V)
    (hU_bd : Bornology.IsBounded U) (hV_bd : Bornology.IsBounded V) (a b : ℝ) :
    (volume.real V * setMean V ^ 2) * (∫ x in U, (x - setMean U) ^ 2) +
      (volume.real U * setMean U ^ 2) * (∫ y in V, (y - setMean V) ^ 2) ≤
      ∫ p in U ×ˢ V, (p.1 * p.2 - a * b) ^ 2 := by
  rcases eq_or_lt_of_le (measureReal_nonneg (μ := volume) (s := U)) with hU0 | hU_pos
  · have hU_vol0 := (measureReal_eq_zero_iff (volume_ne_top_of_isBounded hU_bd)).mp hU0.symm
    have hUV0 : volume (U ×ˢ V) = 0 := by
      rw [Measure.volume_eq_prod ℝ ℝ, Measure.prod_prod, hU_vol0, zero_mul]
    simp [← hU0, Measure.restrict_eq_zero.mpr hU_vol0, Measure.restrict_eq_zero.mpr hUV0]
  · rcases eq_or_lt_of_le (measureReal_nonneg (μ := volume) (s := V)) with hV0 | hV_pos
    · have hV_vol0 := (measureReal_eq_zero_iff (volume_ne_top_of_isBounded hV_bd)).mp hV0.symm
      have hUV0 : volume (U ×ˢ V) = 0 := by
        rw [Measure.volume_eq_prod ℝ ℝ, Measure.prod_prod, hV_vol0, mul_zero]
      simp [← hV0, Measure.restrict_eq_zero.mpr hV_vol0, Measure.restrict_eq_zero.mpr hUV0]
    · rw [setIntegral_prod_sub_mul_eq hU_bd hV_bd hU_pos hV_pos a b]
      have h3 : 0 ≤ (∫ x in U, (x - setMean U) ^ 2) * (∫ y in V, (y - setMean V) ^ 2) :=
        mul_nonneg (setIntegral_nonneg hU_meas fun _ _ ↦ sq_nonneg _)
          (setIntegral_nonneg hV_meas fun _ _ ↦ sq_nonneg _)
      have h4 : 0 ≤ volume.real U * volume.real V * (setMean U * setMean V - a * b) ^ 2 :=
        mul_nonneg (mul_nonneg measureReal_nonneg measureReal_nonneg) (sq_nonneg _)
      linarith

/-- Weighted Fubini lower bound on `U ×ˢ V` for a nonnegative bounded measurable weight `w(y)`
and bounded measurable `Q_Y(y)` on `V`. -/
theorem setIntegral_prod_weighted_fubini_lb {U V : Set ℝ}
    (hU_meas : MeasurableSet U) (hV_meas : MeasurableSet V)
    (hU_bd : Bornology.IsBounded U) (hV_bd : Bornology.IsBounded V)
    {w Q_Y : ℝ → ℝ} (hw_meas : Measurable w) (hw_nonneg : ∀ y, 0 ≤ w y)
    (hw_bd : ∃ C : ℝ, ∀ y ∈ V, w y ≤ C)
    (hQY_meas : Measurable Q_Y) (hQY_bd : ∃ C : ℝ, ∀ y ∈ V, |Q_Y y| ≤ C) (a : ℝ) :
    (∫ y in V, w y * y ^ 2) * (∫ x in U, (x - setMean U) ^ 2) ≤
      ∫ p in U ×ˢ V, w p.2 * (p.1 * p.2 - a * Q_Y p.2) ^ 2 := by
  rcases eq_or_lt_of_le (measureReal_nonneg (μ := volume) (s := U)) with hU0 | hU_pos
  · have hU_vol0 := (measureReal_eq_zero_iff (volume_ne_top_of_isBounded hU_bd)).mp hU0.symm
    rw [Measure.restrict_eq_zero.mpr hU_vol0, integral_zero_measure, mul_zero]
    exact setIntegral_nonneg (hU_meas.prod hV_meas) fun p _ ↦
      mul_nonneg (hw_nonneg p.2) (sq_nonneg _)
  · obtain ⟨C_w, hCw⟩ := hw_bd; obtain ⟨C_Q, hCQ⟩ := hQY_bd
    obtain ⟨R, hRU, hRV⟩ : ∃ R : ℝ, (∀ x ∈ U, |x| ≤ R) ∧ (∀ y ∈ V, |y| ≤ R) := by
      rcases (hU_bd.union hV_bd).subset_closedBall 0 with ⟨R, hR⟩
      exact ⟨R, fun x hx ↦ by simpa [Real.norm_eq_abs] using hR (Or.inl hx),
        fun y hy ↦ by simpa [Real.norm_eq_abs] using hR (Or.inr hy)⟩
    have hfin_UV : volume (U ×ˢ V) ≠ ⊤ := by
      rw [Measure.volume_eq_prod ℝ ℝ, Measure.prod_prod]
      exact ENNReal.mul_ne_top
        (volume_ne_top_of_isBounded hU_bd) (volume_ne_top_of_isBounded hV_bd)
    let μUV : Measure (ℝ × ℝ) := (volume.restrict U).prod (volume.restrict V)
    have hUV_eq : volume.restrict (U ×ˢ V) = μUV := by
      rw [Measure.volume_eq_prod ℝ ℝ, ← Measure.prod_restrict]
    have hF_meas : Measurable (fun p : ℝ × ℝ ↦ w p.2 * (p.1 * p.2 - a * Q_Y p.2) ^ 2) :=
      (hw_meas.comp measurable_snd).mul (((measurable_fst.mul measurable_snd).sub
        (measurable_const.mul (hQY_meas.comp measurable_snd))).pow_const 2)
    have hF_int : Integrable (fun p : ℝ × ℝ ↦ w p.2 * (p.1 * p.2 - a * Q_Y p.2) ^ 2) μUV := by
      rw [← hUV_eq]
      refine (integrableOn_const hfin_UV
        (C := max C_w 0 * (R ^ 2 + |a| * max C_Q 0) ^ 2)).mono' hF_meas.aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem (hU_meas.prod hV_meas)] with p hp
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hw_nonneg p.2), abs_sq,
        ← sq_abs (p.1 * p.2 - a * Q_Y p.2)]
      have h1 : |p.1 * p.2 - a * Q_Y p.2| ≤ |p.1| * |p.2| + |a| * |Q_Y p.2| := by
        simpa [abs_mul] using abs_sub (p.1 * p.2) (a * Q_Y p.2)
      have h2 : |p.1| * |p.2| ≤ R ^ 2 := by
        rw [sq]; exact mul_le_mul (hRU p.1 hp.1) (hRV p.2 hp.2) (abs_nonneg _)
          ((abs_nonneg _).trans (hRU p.1 hp.1))
      have h3 : |a| * |Q_Y p.2| ≤ |a| * max C_Q 0 :=
        mul_le_mul_of_nonneg_left ((hCQ p.2 hp.2).trans (le_max_left _ _)) (abs_nonneg _)
      exact mul_le_mul ((hCw p.2 hp.2).trans (le_max_left _ _))
        (pow_le_pow_left₀ (abs_nonneg _) (by linarith) 2) (sq_nonneg _) (le_max_right _ _)
    rw [hUV_eq, integral_prod_symm _ hF_int]
    have h_in : ∀ y : ℝ, w y * y ^ 2 * (∫ x in U, (x - setMean U) ^ 2) ≤
        ∫ x in U, w y * (x * y - a * Q_Y y) ^ 2 := fun y ↦ by
      rw [integral_const_mul]
      have h_sq := setIntegral_sq_sub_eq hU_bd hU_pos y (a * Q_Y y)
      simp_rw [mul_comm y] at h_sq; rw [h_sq]
      nlinarith [hw_nonneg y, mul_nonneg (measureReal_nonneg (μ := volume) (s := U))
        (sq_nonneg (setMean U * y - a * Q_Y y))]
    have h_wy2 : IntegrableOn (fun y : ℝ ↦ w y * y ^ 2) V := by
      refine (integrableOn_const (volume_ne_top_of_isBounded hV_bd)
        (C := max C_w 0 * R ^ 2)).mono'
        (hw_meas.mul (measurable_id.pow_const 2)).aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem hV_meas] with y hy
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hw_nonneg y), abs_sq]
      exact mul_le_mul ((hCw y hy).trans (le_max_left _ _))
        (by rw [← sq_abs y]; exact pow_le_pow_left₀ (abs_nonneg _) (hRV y hy) 2)
        (sq_nonneg _) (le_max_right _ _)
    rw [← integral_mul_const]
    exact integral_mono (h_wy2.mul_const _) hF_int.integral_prod_right h_in

/-- Unweighted Fubini lower bound on `U ×ˢ Set.Icc (-M) M`. -/
theorem setIntegral_prod_fubini_lb {U : Set ℝ} {M : ℝ}
    (hU_meas : MeasurableSet U) (hU_sub : U ⊆ Set.Icc (-M) M)
    {Q_Y : ℝ → ℝ} (hQY_meas : Measurable Q_Y)
    (hQY_bd : ∃ C : ℝ, ∀ y ∈ Set.Icc (-M) M, |Q_Y y| ≤ C) (a : ℝ) :
    (∫ y in Set.Icc (-M) M, y ^ 2) * (∫ x in U, (x - setMean U) ^ 2) ≤
      ∫ p in U ×ˢ Set.Icc (-M) M, (p.1 * p.2 - a * Q_Y p.2) ^ 2 := by
  simpa only [one_mul] using setIntegral_prod_weighted_fubini_lb hU_meas measurableSet_Icc
    (isCompact_Icc.isBounded.subset hU_sub) isCompact_Icc.isBounded (w := fun _ ↦ 1)
    measurable_const (fun _ ↦ zero_le_one) ⟨1, fun _ _ ↦ le_rfl⟩ hQY_meas hQY_bd a

/-! ### Part 3: Pair-i.i.d. Reduction and Truncated Density Convergence -/

private theorem integrable_pow_four_of_abs_rpow {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {Z : Ω → ℝ} (hZ : AEMeasurable Z μ)
    {eps : ℝ} (heps : 0 < eps) (hInt : Integrable (fun ω ↦ |Z ω| ^ ((4 : ℝ) + eps)) μ) :
    Integrable (fun ω ↦ Z ω ^ 4) μ := by
  refine ((integrable_const (1 : ℝ)).add hInt).mono' (hZ.pow_const 4).aestronglyMeasurable
    (Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_eq_abs, abs_pow]; dsimp only [Pi.add_apply]
  rcases le_or_gt |Z ω| 1 with hle | hgt
  · linarith [pow_le_one₀ (n := 4) (abs_nonneg (Z ω)) hle,
      Real.rpow_nonneg (abs_nonneg (Z ω)) (4 + eps)]
  · have h1 : |Z ω| ^ (4 : ℕ) = |Z ω| ^ (4 : ℝ) := (Real.rpow_natCast |Z ω| 4).symm
    have h2 := Real.rpow_le_rpow_of_exponent_le hgt.le (by linarith : (4 : ℝ) ≤ 4 + eps)
    exact (h1 ▸ h2).trans (le_add_of_nonneg_left zero_le_one)

private theorem integrable_sq_of_pow_four {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {Z : Ω → ℝ} (hZ : AEMeasurable Z μ)
    (hInt4 : Integrable (fun ω ↦ Z ω ^ 4) μ) : Integrable (fun ω ↦ Z ω ^ 2) μ := by
  refine ((integrable_const (1 : ℝ)).add hInt4).mono' (hZ.pow_const 2).aestronglyMeasurable
    (Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_eq_abs, abs_sq]; dsimp only [Pi.add_apply]; nlinarith [sq_nonneg (Z ω ^ 2 - 1)]

private theorem integrable_pairProdError_of_model {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {k : ℕ}
    (X Y : Fin k → Ω → ℝ) (X₀ Y₀ : Ω → ℝ) (hX₀ : AEMeasurable X₀ μ) (hY₀ : AEMeasurable Y₀ μ)
    (hRef : ∀ ℓ : Fin k, IdentDistrib (fun ω ↦ (X ℓ ω, Y ℓ ω)) (fun ω ↦ (X₀ ω, Y₀ ω)) μ μ)
    (hMom : ∃ eps : ℝ, 0 < eps ∧ Integrable (fun ω ↦ |X₀ ω| ^ ((4 : ℝ) + eps)) μ ∧
      Integrable (fun ω ↦ |Y₀ ω| ^ ((4 : ℝ) + eps)) μ)
    {K_X K_Y : ℕ} {Q_X Q_Y : ℝ → ℝ}
    (hQX : IsKLevelQuantizer K_X Q_X) (hQY : IsKLevelQuantizer K_Y Q_Y) :
    Integrable (fun ω ↦ pairProdError Q_X Q_Y (X₀ ω) (Y₀ ω) ^ 2) μ ∧
      Integrable (fun ω ↦ ((∑ ℓ : Fin k, X ℓ ω * Y ℓ ω) -
        (∑ ℓ : Fin k, Q_X (X ℓ ω) * Q_Y (Y ℓ ω))) ^ 2) μ := by
  obtain ⟨hQX_m, S_X, _, hSX⟩ := isKLevelQuantizer_iff.mp hQX
  obtain ⟨hQY_m, S_Y, _, hSY⟩ := isKLevelQuantizer_iff.mp hQY
  let C_X := S_X.sup' ⟨Q_X 0, hSX ⟨0, rfl⟩⟩ fun s ↦ |s|
  let C_Y := S_Y.sup' ⟨Q_Y 0, hSY ⟨0, rfl⟩⟩ fun s ↦ |s|
  obtain ⟨eps, heps, hX_m, hY_m⟩ := hMom
  have hX4 := integrable_pow_four_of_abs_rpow μ hX₀ heps hX_m
  have hY4 := integrable_pow_four_of_abs_rpow μ hY₀ heps hY_m
  have hψ : Measurable fun p : ℝ × ℝ ↦ pairProdError Q_X Q_Y p.1 p.2 := by
    simp_rw [pairProdError_def]
    exact (measurable_fst.mul measurable_snd).sub
      ((hQX_m.comp measurable_fst).mul (hQY_m.comp measurable_snd))
  have hIntSq : Integrable (fun ω ↦ pairProdError Q_X Q_Y (X₀ ω) (Y₀ ω) ^ 2) μ := by
    refine ((hX4.add hY4).add (integrable_const (2 * (C_X * C_Y) ^ 2))).mono'
      ((hψ.pow_const 2).comp_aemeasurable (hX₀.prodMk hY₀)).aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_sq, pairProdError_def]; dsimp only [Pi.add_apply]
    have hCX := Finset.le_sup' (fun s ↦ |s|) (hSX ⟨X₀ ω, rfl⟩)
    have hCY := Finset.le_sup' (fun s ↦ |s|) (hSY ⟨Y₀ ω, rfl⟩)
    have hQ_sq : (Q_X (X₀ ω) * Q_Y (Y₀ ω)) ^ 2 ≤ (C_X * C_Y) ^ 2 := by
      rw [← sq_abs (Q_X (X₀ ω) * Q_Y (Y₀ ω)), abs_mul]
      exact pow_le_pow_left₀ (by positivity)
        (mul_le_mul hCX hCY (abs_nonneg _) ((abs_nonneg _).trans hCX)) 2
    nlinarith [sq_nonneg (X₀ ω * Y₀ ω + Q_X (X₀ ω) * Q_Y (Y₀ ω)),
      sq_nonneg (X₀ ω ^ 2 - Y₀ ω ^ 2)]
  refine ⟨hIntSq, ?_⟩
  simp_rw [innerProdError_eq_sum_pairProdError]
  have h_sum := (Finset.aemeasurable_sum (Finset.univ : Finset (Fin k))
    (fun ℓ _ ↦ hψ.comp_aemeasurable (hRef ℓ).aemeasurable_fst)).pow_const 2
  have h_aem : AEStronglyMeasurable
      (fun ω ↦ (∑ ℓ : Fin k, pairProdError Q_X Q_Y (X ℓ ω) (Y ℓ ω)) ^ 2) μ := by
    convert h_sum.aestronglyMeasurable using 2 with ω; simp [Function.comp_def]
  have h_sum_int : Integrable
      (fun ω ↦ (k : ℝ) * ∑ ℓ : Fin k, pairProdError Q_X Q_Y (X ℓ ω) (Y ℓ ω) ^ 2) μ :=
    (integrable_finsetSum Finset.univ fun ℓ _ ↦
      ((hRef ℓ).comp (hψ.pow_const 2)).integrable_iff.mpr hIntSq).const_mul (k : ℝ)
  refine h_sum_int.mono' h_aem (Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_eq_abs, abs_sq]
  simpa using (sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin k)))
    (f := fun ℓ ↦ pairProdError Q_X Q_Y (X ℓ ω) (Y ℓ ω)))

/-- Lower bound on `matMulMSE` by the truncated `[-M, M]^2` weighted distortion integral. -/
theorem matMulMSE_ge_of_setIntegral_Icc {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {m k n : ℕ}
    (A : Ω → Matrix (Fin m) (Fin k) ℝ) (B : Ω → Matrix (Fin k) (Fin n) ℝ)
    (X Y : Fin k → Ω → ℝ) (X₀ Y₀ : Ω → ℝ) (fXY : ℝ → ℝ → ℝ)
    (hModel : IsPairIIDModel μ A B X Y X₀ Y₀)
    (hLaw : HasLaw (fun ω ↦ (X₀ ω, Y₀ ω))
      (volume.withDensity (fun p : ℝ × ℝ ↦ ENNReal.ofReal (fXY p.1 p.2))) μ)
    (hf_cont : Continuous (Function.uncurry fXY)) (hf_nonneg : ∀ x y, 0 ≤ fXY x y)
    {K_X K_Y : ℕ} {Q_X Q_Y : ℝ → ℝ}
    (hQX : IsKLevelQuantizer K_X Q_X) (hQY : IsKLevelQuantizer K_Y Q_Y) (M : ℝ) :
    (m : ℝ) * (n : ℝ) * (k : ℝ) *
        (∫ p in Set.Icc (-M) M ×ˢ Set.Icc (-M) M,
          fXY p.1 p.2 * (p.1 * p.2 - Q_X p.1 * Q_Y p.2) ^ 2) ≤
      matMulMSE μ Q_X Q_Y A B := by
  obtain ⟨hQX_m, _, _, _⟩ := isKLevelQuantizer_iff.mp hQX
  obtain ⟨hQY_m, _, _, _⟩ := isKLevelQuantizer_iff.mp hQY
  have hX₀ := measurable_fst.comp_aemeasurable hLaw.aemeasurable
  have hY₀ := measurable_snd.comp_aemeasurable hLaw.aemeasurable
  obtain ⟨hIntSq, hInt⟩ := integrable_pairProdError_of_model μ X Y X₀ Y₀ hX₀ hY₀
    hModel.refPair_identDistrib hModel.hasFiniteFourPlusEpsMoments hQX hQY
  have hkk : 0 ≤ (k : ℝ) * ((k : ℝ) - 1) := by
    rcases k with _ | k; · simp
    · push_cast; ring_nf; positivity
  have hmse_ge : (m : ℝ) * (n : ℝ) * (k : ℝ) *
      (∫ ω, pairProdError Q_X Q_Y (X₀ ω) (Y₀ ω) ^ 2 ∂μ) ≤ matMulMSE μ Q_X Q_Y A B := by
    rw [matMulMSE_eq_variance_decomp μ Q_X Q_Y A B X Y X₀ Y₀ hModel hQX_m hQY_m hInt hIntSq]
    nlinarith [mul_nonneg (by positivity : (0 : ℝ) ≤ (m : ℝ) * (n : ℝ))
      (mul_nonneg hkk (sq_nonneg (∫ ω, pairProdError Q_X Q_Y (X₀ ω) (Y₀ ω) ∂μ)))]
  let g : ℝ × ℝ → ℝ := fun p ↦ (p.1 * p.2 - Q_X p.1 * Q_Y p.2) ^ 2
  have hg_meas : Measurable g := ((measurable_fst.mul measurable_snd).sub
    ((hQX_m.comp measurable_fst).mul (hQY_m.comp measurable_snd))).pow_const 2
  have h_eq1 : (fun ω ↦ pairProdError Q_X Q_Y (X₀ ω) (Y₀ ω) ^ 2) = fun ω ↦ g (X₀ ω, Y₀ ω) := by
    ext ω; simp_rw [pairProdError_def]; rfl
  have h_law_int : (∫ ω, pairProdError Q_X Q_Y (X₀ ω) (Y₀ ω) ^ 2 ∂μ) =
      ∫ p : ℝ × ℝ, fXY p.1 p.2 * g p := by
    rw [h_eq1, ← integral_map hLaw.aemeasurable hg_meas.aestronglyMeasurable, hLaw.map_eq]
    exact (TauCeti.Probability.integral_withDensity_ofReal (ρ := fun p : ℝ × ℝ ↦ fXY p.1 p.2)
      hf_cont.aemeasurable (ae_of_all _ fun p ↦ hf_nonneg p.1 p.2) g).trans rfl
  have h_nu : Integrable g
      (volume.withDensity (fun p : ℝ × ℝ ↦ ENNReal.ofReal (fXY p.1 p.2))) := by
    rw [← hLaw.map_eq, integrable_map_measure hg_meas.aestronglyMeasurable hLaw.aemeasurable]
    simpa only [Function.comp_def, ← h_eq1] using hIntSq
  have h_prod_int : Integrable (fun p : ℝ × ℝ ↦ fXY p.1 p.2 * g p) := by
    simpa only [smul_eq_mul] using (TauCeti.Probability.integrable_withDensity_ofReal_iff
      (ρ := fun p : ℝ × ℝ ↦ fXY p.1 p.2) (g := g) hf_cont.aemeasurable
      (ae_of_all _ fun p ↦ hf_nonneg p.1 p.2)).mp h_nu
  have h_trunc : (∫ p in Set.Icc (-M) M ×ˢ Set.Icc (-M) M, fXY p.1 p.2 * g p) ≤
      ∫ ω, pairProdError Q_X Q_Y (X₀ ω) (Y₀ ω) ^ 2 ∂μ := by
    rw [h_law_int]
    exact setIntegral_le_integral h_prod_int
      (Eventually.of_forall fun p ↦ mul_nonneg (hf_nonneg p.1 p.2) (sq_nonneg _))
  exact (mul_le_mul_of_nonneg_left h_trunc (by positivity)).trans hmse_ge

/-- Continuity of the parametric box integral `x ↦ ∫ y in Set.Icc (-R) R, φ x y`. -/
theorem continuous_setIntegral_Icc_param {φ : ℝ → ℝ → ℝ}
    (hφ : Continuous (Function.uncurry φ)) (R : ℝ) :
    Continuous (fun x : ℝ ↦ ∫ y in Set.Icc (-R) R, φ x y) := by
  rcases lt_or_ge R 0 with hR | hR
  · simp only [Set.Icc_eq_empty (by linarith : ¬(-R ≤ R)), setIntegral_empty]
    exact continuous_const
  · rw [Metric.continuous_iff]; intro x₀ ε hε
    have huc := ((isCompact_Icc (a := x₀ - 1) (b := x₀ + 1)).prod
      (isCompact_Icc (a := -R) (b := R))).uniformContinuousOn_of_continuous hφ.continuousOn
    obtain ⟨δ, hδ_pos, hδ⟩ :=
      Metric.uniformContinuousOn_iff.1 huc (ε / (2 * R + 1)) (by positivity)
    refine ⟨min δ 1, lt_min hδ_pos one_pos, fun x hx ↦ ?_⟩
    rw [Real.dist_eq] at hx ⊢
    have hx_mem : x ∈ Set.Icc (x₀ - 1) (x₀ + 1) :=
      ⟨by linarith [(abs_lt.1 (hx.trans_le (min_le_right _ _))).1],
       by linarith [(abs_lt.1 (hx.trans_le (min_le_right _ _))).2]⟩
    have h_int : ∀ z : ℝ, IntegrableOn (fun y ↦ φ z y) (Set.Icc (-R) R) := fun z ↦
      (hφ.comp (continuous_const.prodMk continuous_id)).continuousOn.integrableOn_Icc
    have hpt : ∀ y ∈ Set.Icc (-R) R, ‖φ x y - φ x₀ y‖ ≤ ε / (2 * R + 1) := fun y hy ↦ by
      have hdist : dist (x, y) (x₀, y) < δ := by
        rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_self, abs_zero]
        exact max_lt (hx.trans_le (min_le_left _ _)) hδ_pos
      exact (hδ (x, y) ⟨hx_mem, hy⟩ (x₀, y) ⟨⟨by linarith, by linarith⟩, hy⟩ hdist).le
    have hbd := norm_setIntegral_le_of_norm_le_const
      ((isCompact_Icc (a := -R) (b := R)).measure_lt_top (μ := volume)) hpt
    rw [Real.volume_real_Icc_of_le (by linarith), Real.norm_eq_abs] at hbd
    rw [← integral_sub (h_int x) (h_int x₀)]
    exact hbd.trans_lt ((mul_lt_mul_of_pos_left (by linarith) (div_pos hε (by linarith))).trans_eq
      (div_mul_cancel₀ _ (by linarith)))

/-- Convergence of symmetric box integrals `∫ y in Set.Icc (-M) M, g y` to `∫ y, g y`. -/
theorem tendsto_setIntegral_Icc_of_integrable {g : ℝ → ℝ} (hg : Integrable g) :
    Tendsto (fun M : ℝ ↦ ∫ y in Set.Icc (-M) M, g y) atTop (𝓝 (∫ y : ℝ, g y)) := by
  rw [show (fun M : ℝ ↦ ∫ y in Set.Icc (-M) M, g y) =
      fun M ↦ ∫ y : ℝ, (Set.Icc (-M) M).indicator g y from
    funext fun M ↦ (integral_indicator measurableSet_Icc).symm]
  refine tendsto_integral_filter_of_dominated_convergence (fun y ↦ ‖g y‖)
    (Eventually.of_forall fun _ ↦ hg.aestronglyMeasurable.indicator measurableSet_Icc)
    (Eventually.of_forall fun _ ↦ Eventually.of_forall fun y ↦ norm_indicator_le_norm_self _ y)
    hg.norm (Eventually.of_forall fun y ↦ Tendsto.congr' ?_ tendsto_const_nhds)
  filter_upwards [eventually_ge_atTop |y|] with M hM
  exact (Set.indicator_of_mem (Set.mem_Icc.2 (abs_le.1 hM)) g).symm

/-- Convergence of truncated `X`-side cube-root marginal integrals to `integralConstX fXY`. -/
theorem tendsto_truncated_cubeRoot_of_ae {fXY : ℝ → ℝ → ℝ}
    (hf_cont : Continuous (Function.uncurry fXY)) (hf_nonneg : ∀ x y, 0 ≤ fXY x y)
    (h_ae : ∀ᵐ x ∂volume, Integrable (fun y : ℝ ↦ y ^ 2 * fXY x y) ∧
      marginalX fXY x * condSecondMomentX fXY x = ∫ y : ℝ, y ^ 2 * fXY x y)
    (hInt_crX : Integrable
      (fun x : ℝ ↦ (marginalX fXY x * condSecondMomentX fXY x) ^ ((1 : ℝ) / 3))) :
    Tendsto (fun M : ℝ ↦
      ∫ x in Set.Icc (-M) M, (∫ y in Set.Icc (-M) M, y ^ 2 * fXY x y) ^ ((1 : ℝ) / 3))
      atTop (𝓝 (integralConstX fXY)) := by
  rw [integralConstX_def]
  rw [show (fun M : ℝ ↦ ∫ x in Set.Icc (-M) M,
      (∫ y in Set.Icc (-M) M, y ^ 2 * fXY x y) ^ ((1 : ℝ) / 3)) = fun M ↦ ∫ x : ℝ,
      (Set.Icc (-M) M).indicator
        (fun x ↦ (∫ y in Set.Icc (-M) M, y ^ 2 * fXY x y) ^ ((1 : ℝ) / 3)) x from
    funext fun M ↦ (integral_indicator measurableSet_Icc).symm]
  have hφ : Continuous (Function.uncurry fun x y : ℝ ↦ y ^ 2 * fXY x y) :=
    (continuous_snd.pow 2).mul hf_cont
  refine tendsto_integral_filter_of_dominated_convergence
    (fun x ↦ ‖(marginalX fXY x * condSecondMomentX fXY x) ^ ((1 : ℝ) / 3)‖)
    (Eventually.of_forall fun M ↦ ((continuous_setIntegral_Icc_param hφ M).rpow_const fun _ ↦
      Or.inr (by norm_num)).aestronglyMeasurable.indicator measurableSet_Icc)
    (Eventually.of_forall fun M ↦ ?_) hInt_crX.norm ?_
  · filter_upwards [h_ae] with x ⟨hx_int, hx_eq⟩
    by_cases hmem : x ∈ Set.Icc (-M) M
    · rw [Set.indicator_of_mem hmem, Real.norm_eq_abs, Real.norm_eq_abs]
      have h0 : 0 ≤ ∫ y in Set.Icc (-M) M, y ^ 2 * fXY x y :=
        setIntegral_nonneg measurableSet_Icc fun y _ ↦ mul_nonneg (sq_nonneg _) (hf_nonneg x y)
      have hle : ∫ y in Set.Icc (-M) M, y ^ 2 * fXY x y ≤
          marginalX fXY x * condSecondMomentX fXY x := by
        rw [hx_eq]; exact setIntegral_le_integral hx_int
          (Eventually.of_forall fun y ↦ mul_nonneg (sq_nonneg _) (hf_nonneg x y))
      rw [abs_of_nonneg (Real.rpow_nonneg h0 _),
        abs_of_nonneg (Real.rpow_nonneg (h0.trans hle) _)]
      exact Real.rpow_le_rpow h0 hle (by norm_num)
    · rw [Set.indicator_of_notMem hmem, norm_zero]; exact norm_nonneg _
  · filter_upwards [h_ae] with x ⟨hx_int, hx_eq⟩
    have h_inner : Tendsto (fun M : ℝ ↦ ∫ y in Set.Icc (-M) M, y ^ 2 * fXY x y) atTop
        (𝓝 (marginalX fXY x * condSecondMomentX fXY x)) :=
      hx_eq ▸ tendsto_setIntegral_Icc_of_integrable hx_int
    have h_rpow : Tendsto (fun M : ℝ ↦ (∫ y in Set.Icc (-M) M, y ^ 2 * fXY x y) ^ ((1 : ℝ) / 3))
        atTop (𝓝 ((marginalX fXY x * condSecondMomentX fXY x) ^ ((1 : ℝ) / 3))) :=
      (Continuous.continuousAt (continuous_id.rpow_const
        fun _ ↦ Or.inr (by norm_num))).tendsto.comp h_inner
    refine h_rpow.congr' ?_
    filter_upwards [eventually_ge_atTop |x|] with M hM
    exact (Set.indicator_of_mem (Set.mem_Icc.2 (abs_le.1 hM))
      (fun x ↦ (∫ y in Set.Icc (-M) M, y ^ 2 * fXY x y) ^ ((1 : ℝ) / 3))).symm

/-- Convergence of truncated `Y`-side cube-root marginal integrals to `integralConstY fXY`. -/
theorem tendsto_truncated_cubeRootY_of_ae {fXY : ℝ → ℝ → ℝ}
    (hf_cont : Continuous (Function.uncurry fXY)) (hf_nonneg : ∀ x y, 0 ≤ fXY x y)
    (h_ae : ∀ᵐ y ∂volume, Integrable (fun x : ℝ ↦ x ^ 2 * fXY x y) ∧
      marginalY fXY y * condSecondMomentY fXY y = ∫ x : ℝ, x ^ 2 * fXY x y)
    (hInt_crY : Integrable
      (fun y : ℝ ↦ (marginalY fXY y * condSecondMomentY fXY y) ^ ((1 : ℝ) / 3))) :
    Tendsto (fun M : ℝ ↦
      ∫ y in Set.Icc (-M) M, (∫ x in Set.Icc (-M) M, x ^ 2 * fXY x y) ^ ((1 : ℝ) / 3))
      atTop (𝓝 (integralConstY fXY)) := by
  let gXY : ℝ → ℝ → ℝ := fun y x ↦ fXY x y
  have hmx : ∀ y, marginalX gXY y = marginalY fXY y := fun y ↦ by
    rw [marginalX_def, marginalY_def]
  have hcx : ∀ y, condSecondMomentX gXY y = condSecondMomentY fXY y := fun y ↦ by
    rw [condSecondMomentX_def, condSecondMomentY_def, hmx]
  have h_ae' : ∀ᵐ y ∂volume, Integrable (fun x : ℝ ↦ x ^ 2 * gXY y x) ∧
      marginalX gXY y * condSecondMomentX gXY y = ∫ x : ℝ, x ^ 2 * gXY y x := by
    filter_upwards [h_ae] with y hy; simpa only [hmx, hcx] using hy
  have hg_cont : Continuous (Function.uncurry gXY) := hf_cont.comp continuous_swap
  simpa only [integralConstX_def, integralConstY_def, hmx, hcx] using
    tendsto_truncated_cubeRoot_of_ae hg_cont (fun y x ↦ hf_nonneg x y) h_ae'
      (by simpa only [hmx, hcx] using hInt_crY)

/-- Almost-everywhere conditional second-moment identities under finite `(4 + ε)` moments. -/
theorem ae_integrable_and_condSecondMoment_of_hasLaw {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (X₀ Y₀ : Ω → ℝ) (fXY : ℝ → ℝ → ℝ)
    (hLaw : HasLaw (fun ω ↦ (X₀ ω, Y₀ ω))
      (volume.withDensity (fun p : ℝ × ℝ ↦ ENNReal.ofReal (fXY p.1 p.2))) μ)
    (hf_cont : Continuous (Function.uncurry fXY)) (hf_pos : ∀ x y : ℝ, 0 < fXY x y)
    (hMom : ∃ eps : ℝ, 0 < eps ∧ Integrable (fun ω ↦ |X₀ ω| ^ ((4 : ℝ) + eps)) μ ∧
      Integrable (fun ω ↦ |Y₀ ω| ^ ((4 : ℝ) + eps)) μ) :
    (∀ᵐ x ∂volume, Integrable (fun y : ℝ ↦ y ^ 2 * fXY x y) ∧
      marginalX fXY x * condSecondMomentX fXY x = ∫ y : ℝ, y ^ 2 * fXY x y) ∧
    (∀ᵐ y ∂volume, Integrable (fun x : ℝ ↦ x ^ 2 * fXY x y) ∧
      marginalY fXY y * condSecondMomentY fXY y = ∫ x : ℝ, x ^ 2 * fXY x y) := by
  have : IsProbabilityMeasure (Measure.map (fun ω ↦ (X₀ ω, Y₀ ω)) μ) :=
    (Measure.isProbabilityMeasure_map_iff hLaw.aemeasurable).mpr inferInstance
  have hf_int_vol : Integrable (fun p : ℝ × ℝ ↦ fXY p.1 p.2) (volume.prod volume) :=
    TauCeti.Probability.integrable_of_eq_withDensity
      (by simpa only [Measure.volume_eq_prod] using hLaw.map_eq)
      hf_cont.aemeasurable (ae_of_all _ fun p ↦ (hf_pos p.1 p.2).le)
  have hX₀ := measurable_fst.comp_aemeasurable hLaw.aemeasurable
  have hY₀ := measurable_snd.comp_aemeasurable hLaw.aemeasurable
  obtain ⟨eps, heps, hX_m, hY_m⟩ := hMom
  have h_coord : ∀ {φ : ℝ × ℝ → ℝ} (hφ : Measurable φ)
      (hInt : Integrable (fun ω ↦ φ (X₀ ω, Y₀ ω)) μ),
      Integrable (fun p : ℝ × ℝ ↦ φ p * fXY p.1 p.2) (volume.prod volume) := by
    intro φ hφ hInt
    have h1 : Integrable φ ((volume.prod volume).withDensity
        (fun p : ℝ × ℝ ↦ ENNReal.ofReal (fXY p.1 p.2))) := by
      rw [← Measure.volume_eq_prod ℝ ℝ, ← hLaw.map_eq,
        integrable_map_measure hφ.aestronglyMeasurable hLaw.aemeasurable]; exact hInt
    simpa only [smul_eq_mul, mul_comm] using
      (TauCeti.Probability.integrable_withDensity_ofReal_iff
        (ρ := fun p : ℝ × ℝ ↦ fXY p.1 p.2) (g := φ) hf_cont.aemeasurable
        (ae_of_all _ fun p ↦ (hf_pos p.1 p.2).le)).mp h1
  have h_x2_int := h_coord (measurable_fst.pow_const 2)
    (integrable_sq_of_pow_four μ hX₀ (integrable_pow_four_of_abs_rpow μ hX₀ heps hX_m))
  have h_y2_int := h_coord (measurable_snd.pow_const 2)
    (integrable_sq_of_pow_four μ hY₀ (integrable_pow_four_of_abs_rpow μ hY₀ heps hY_m))
  refine ⟨?_, ?_⟩
  · filter_upwards [hf_int_vol.prod_right_ae, h_y2_int.prod_right_ae] with x hfx hy2
    refine ⟨hy2, marginalX_mul_condSecondMomentX fXY x ?_⟩
    rw [marginalX_def]
    exact (ne_of_gt <| by
      rw [integral_pos_iff_support_of_nonneg (fun y ↦ (hf_pos x y).le) hfx]
      have hsupp : Function.support (fun y ↦ fXY x y) = Set.univ := by
        ext y; simp [(hf_pos x y).ne']
      simp [hsupp])
  · filter_upwards [hf_int_vol.prod_left_ae, h_x2_int.prod_left_ae] with y hfy hx2
    refine ⟨hx2, marginalY_mul_condSecondMomentY fXY y ?_⟩
    rw [marginalY_def]
    exact (ne_of_gt <| by
      rw [integral_pos_iff_support_of_nonneg (fun x ↦ (hf_pos x y).le) hfy]
      have hsupp : Function.support (fun x ↦ fXY x y) = Set.univ := by
        ext x; simp [(hf_pos x y).ne']
      simp [hsupp])

/-! ### Part 4: Compact-Box Partition Lower Bound -/

/-- The mean value `setMean U` lies in `Set.Icc (-M) M` when `U ⊆ Set.Icc (-M) M`. -/
theorem setMean_mem_Icc_of_subset {U : Set ℝ} {l u : ℝ} (hU_meas : MeasurableSet U)
    (hU_bd : Bornology.IsBounded U) (hU_pos : 0 < volume.real U)
    (hlu : ∀ x ∈ U, x ∈ Set.Icc l u) : setMean U ∈ Set.Icc l u := by
  have hint := integrableOn_continuous_of_isBounded hU_bd continuous_id
  have h_lo := setIntegral_mono_on (integrableOn_const (volume_ne_top_of_isBounded hU_bd)
    (C := l)) hint hU_meas fun x hx ↦ (hlu x hx).1
  have h_hi := setIntegral_mono_on hint (integrableOn_const (volume_ne_top_of_isBounded hU_bd)
    (C := u)) hU_meas fun x hx ↦ (hlu x hx).2
  rw [setIntegral_const, smul_eq_mul] at h_lo h_hi
  have h1 := mul_le_mul_of_nonneg_left h_lo (inv_nonneg.mpr hU_pos.le)
  have h2 := mul_le_mul_of_nonneg_left h_hi (inv_nonneg.mpr hU_pos.le)
  rw [← mul_assoc, inv_mul_cancel₀ hU_pos.ne', one_mul] at h1 h2
  exact ⟨h1.trans_eq (setMean_def U).symm, (setMean_def U).symm ▸ h2⟩

private theorem setMean_mem_Icc {U : Set ℝ} {M : ℝ} (hU_meas : MeasurableSet U)
    (hU_sub : U ⊆ Set.Icc (-M) M) (hU_pos : 0 < volume.real U) : setMean U ∈ Set.Icc (-M) M :=
  setMean_mem_Icc_of_subset hU_meas (isCompact_Icc.isBounded.subset hU_sub) hU_pos
    fun _ hx ↦ hU_sub hx

/-- Distance from any point in `U` to `setMean U` is bounded by the diameter `δ`. -/
theorem abs_sub_setMean_le {U : Set ℝ} {δ : ℝ} (hU_meas : MeasurableSet U)
    (hU_bd : Bornology.IsBounded U) (hU_pos : 0 < volume.real U)
    (h_diam : ∀ x₁ ∈ U, ∀ x₂ ∈ U, |x₁ - x₂| ≤ δ) {x : ℝ} (hx : x ∈ U) :
    |x - setMean U| ≤ δ := by
  have hm := setMean_mem_Icc_of_subset (l := x - δ) (u := x + δ) hU_meas hU_bd hU_pos fun y hy ↦
    ⟨by linarith [(abs_le.1 (h_diam x hx y hy)).2], by linarith [(abs_le.1 (h_diam x hx y hy)).1]⟩
  exact abs_le.2 ⟨by linarith [hm.2], by linarith [hm.1]⟩

private theorem rpow_one_third_add_le {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    (u + v) ^ ((1 : ℝ) / 3) ≤ u ^ ((1 : ℝ) / 3) + v ^ ((1 : ℝ) / 3) := by
  have hu3 := Real.rpow_nonneg hu ((1 : ℝ) / 3)
  have hv3 := Real.rpow_nonneg hv ((1 : ℝ) / 3)
  rw [← pow_le_pow_iff_left₀ (Real.rpow_nonneg (add_nonneg hu hv) _) (add_nonneg hu3 hv3)
    (by norm_num : 3 ≠ 0)]
  have hcube : ∀ t : ℝ, 0 ≤ t → (t ^ ((1 : ℝ) / 3)) ^ (3 : ℕ) = t := fun t ht ↦ by
    rw [← Real.rpow_natCast, ← Real.rpow_mul ht]; norm_num
  rw [hcube (u + v) (add_nonneg hu hv)]
  nlinarith [hcube u hu, hcube v hv, mul_nonneg hu3 hv3]

private theorem max_sub_cubeRoot_ge {u γ : ℝ} (hu : 0 ≤ u) (hγ : 0 ≤ γ) :
    u ^ ((1 : ℝ) / 3) - γ ^ ((1 : ℝ) / 3) ≤ (max (u - γ) 0) ^ ((1 : ℝ) / 3) := by
  have h1 := Real.rpow_le_rpow hu (by linarith [le_max_left (u - γ) 0] : u ≤ max (u - γ) 0 + γ)
    (by norm_num : (0 : ℝ) ≤ (1 : ℝ) / 3)
  linarith [rpow_one_third_add_le (le_max_right (u - γ) 0) hγ]

private theorem finset_sum_cubed_le {K : ℕ} (S : Finset ℝ) (hSK : S.card ≤ K)
    {a : ℝ → ℝ} (ha : ∀ s ∈ S, 0 ≤ a s) :
    (∑ s ∈ S, a s) ^ 3 ≤ (K : ℝ) ^ 2 * ∑ s ∈ S, (a s) ^ 3 := by
  let e : Fin S.card ≃ {s // s ∈ S} := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
  have h := sum_cubed_le_sq_mul_sum_cube hSK (a := fun i ↦ a (e i).1) fun i ↦ ha _ (e i).2
  rwa [e.sum_comp (fun i : {s // s ∈ S} ↦ a i.1), e.sum_comp (fun i : {s // s ∈ S} ↦ a i.1 ^ 3),
    Finset.sum_coe_sort S a, Finset.sum_coe_sort S (fun s ↦ a s ^ 3)] at h

/-- Total measure of a finite pairwise disjoint family of subsets of `Set.Icc (-M) M`. -/
theorem biUnion_volume_real_le {M : ℝ} (hM : 0 ≤ M) {S : Finset ℝ} {A : ℝ → Set ℝ}
    (hA_meas : ∀ a ∈ S, MeasurableSet (A a)) (hA_sub : ∀ a ∈ S, A a ⊆ Set.Icc (-M) M)
    (hA_disj : Set.Pairwise (S : Set ℝ) (Function.onFun Disjoint A)) :
    (∑ a ∈ S, volume.real (A a) = volume.real (⋃ a ∈ S, A a)) ∧
      volume.real (⋃ a ∈ S, A a) ≤ 2 * M := by
  have hI_fin : volume (Set.Icc (-M) M) ≠ ⊤ :=
    (isCompact_Icc (a := -M) (b := M)).measure_lt_top.ne
  have h1 := integral_biUnion_finset (f := fun _ : ℝ ↦ (1 : ℝ)) S hA_meas hA_disj
    fun a ha ↦ integrableOn_const (ne_top_of_le_ne_top hI_fin (measure_mono (hA_sub a ha)))
  refine ⟨by simpa only [setIntegral_const, smul_eq_mul, mul_one] using h1.symm, ?_⟩
  have h2 := measureReal_mono (μ := volume) (Set.iUnion₂_subset hA_sub) hI_fin
  rw [Real.volume_real_Icc_of_le (by linarith)] at h2; linarith

private theorem compact_box_one_side_lb {fXY : ℝ → ℝ → ℝ}
    (hf_cont : Continuous (Function.uncurry fXY)) (hf_nonneg : ∀ x y : ℝ, 0 ≤ fXY x y)
    {M δ η F_max ω_cr r_X r_Y : ℝ} (hM : 0 < M) (hδ : 0 ≤ δ) (hη : 0 ≤ η)
    (hF_nonneg : 0 ≤ F_max) (hω_nonneg : 0 ≤ ω_cr)
    (hF_bd : ∀ x ∈ Set.Icc (-M) M, ∀ y ∈ Set.Icc (-M) M, fXY x y ≤ F_max)
    (h_uc_f : ∀ x₁ ∈ Set.Icc (-M) M, ∀ y₁ ∈ Set.Icc (-M) M,
      ∀ x₂ ∈ Set.Icc (-M) M, ∀ y₂ ∈ Set.Icc (-M) M,
      |x₁ - x₂| ≤ δ → |y₁ - y₂| ≤ δ → |fXY x₁ y₁ - fXY x₂ y₂| ≤ η)
    (h_uc_h : ∀ x₁ ∈ Set.Icc (-M) M, ∀ x₂ ∈ Set.Icc (-M) M, |x₁ - x₂| ≤ δ →
      |(∫ y in Set.Icc (-M) M, y ^ 2 * fXY x₁ y) ^ ((1 : ℝ) / 3) -
        (∫ y in Set.Icc (-M) M, y ^ 2 * fXY x₂ y) ^ ((1 : ℝ) / 3)| ≤ ω_cr)
    {K_X : ℕ} (hKX : 1 ≤ K_X) {S_X S_Y : Finset ℝ} (hSX_card : S_X.card ≤ K_X)
    {A B : ℝ → Set ℝ}
    (hA_meas : ∀ a ∈ S_X, MeasurableSet (A a)) (hB_meas : ∀ b ∈ S_Y, MeasurableSet (B b))
    (hA_sub : ∀ a ∈ S_X, A a ⊆ Set.Icc (-M) M) (hB_sub : ∀ b ∈ S_Y, B b ⊆ Set.Icc (-M) M)
    (hA_disj : Set.Pairwise (S_X : Set ℝ) (Function.onFun Disjoint A))
    (hB_disj : Set.Pairwise (S_Y : Set ℝ) (Function.onFun Disjoint B))
    (hA_diam : ∀ a ∈ S_X, ∀ x₁ ∈ A a, ∀ x₂ ∈ A a, |x₁ - x₂| ≤ δ)
    (hB_diam : ∀ b ∈ S_Y, ∀ y₁ ∈ B b, ∀ y₂ ∈ B b, |y₁ - y₂| ≤ δ)
    (hr_X : volume.real (Set.Icc (-M) M \ ⋃ a ∈ S_X, A a) ≤ r_X)
    (hr_Y : volume.real (Set.Icc (-M) M \ ⋃ b ∈ S_Y, B b) ≤ r_Y) :
    let I_XM := ∫ x in Set.Icc (-M) M, (∫ y in Set.Icc (-M) M, y ^ 2 * fXY x y) ^ ((1 : ℝ) / 3)
    let γ := F_max * M ^ 2 * r_Y + 2 * M * (2 * η * M ^ 2 + 2 * M * F_max * δ)
    let I_rem := max (I_XM - (2 * F_max * M ^ 3) ^ ((1 : ℝ) / 3) * r_X -
      2 * M * (ω_cr + γ ^ ((1 : ℝ) / 3))) 0
    I_rem ^ 3 / (12 * (K_X : ℝ) ^ 2) ≤
      ∑ a ∈ S_X, ∑ b ∈ S_Y,
        (if 0 < volume.real (A a) ∧ 0 < volume.real (B b)
          then max (fXY (setMean (A a)) (setMean (B b)) - η) 0 else 0) *
        ((volume.real (B b) * setMean (B b) ^ 2) * ∫ x in A a, (x - setMean (A a)) ^ 2) := by
  intro I_XM γ I_rem
  have hrY_nn : 0 ≤ r_Y := measureReal_nonneg.trans hr_Y
  have hI_fin : volume (Set.Icc (-M) M) ≠ ⊤ :=
    (isCompact_Icc (a := -M) (b := M)).measure_lt_top.ne
  let hX : ℝ → ℝ := fun x ↦ ∫ y in Set.Icc (-M) M, y ^ 2 * fXY x y
  let α : ℝ := 2 * η * M ^ 2 + 2 * M * F_max * δ
  let c : ℝ → ℝ → ℝ := fun a b ↦ if 0 < volume.real (A a) ∧ 0 < volume.real (B b)
    then max (fXY (setMean (A a)) (setMean (B b)) - η) 0 else 0
  have hα_nonneg : 0 ≤ α := by positivity
  have hγ_nonneg : 0 ≤ γ := by positivity
  let A_tot : Set ℝ := ⋃ a ∈ S_X, A a
  let B_tot : Set ℝ := ⋃ b ∈ S_Y, B b
  have hA_tot_meas := Finset.measurableSet_biUnion S_X hA_meas
  have hB_tot_meas := Finset.measurableSet_biUnion S_Y hB_meas
  have hA_tot_sub : A_tot ⊆ Set.Icc (-M) M := Set.iUnion₂_subset hA_sub
  have hB_tot_sub : B_tot ⊆ Set.Icc (-M) M := Set.iUnion₂_subset hB_sub
  obtain ⟨hB_vol_sum, hB_vol_le⟩ := biUnion_volume_real_le hM.le hB_meas hB_sub hB_disj
  obtain ⟨hA_vol_sum, hA_vol_le⟩ := biUnion_volume_real_le hM.le hA_meas hA_sub hA_disj
  have h_cell_sum : ∀ a ∈ S_X, 0 < volume.real (A a) →
      max (hX (setMean (A a)) - γ) 0 ≤
        ∑ b ∈ S_Y, c a b * (volume.real (B b) * setMean (B b) ^ 2) := by
    intro a ha hAa_pos
    let xa := setMean (A a)
    have hxa_mem := setMean_mem_Icc (hA_meas a ha) (hA_sub a ha) hAa_pos
    have h_xa_Icc : IntegrableOn (fun y : ℝ ↦ y ^ 2 * fXY xa y) (Set.Icc (-M) M) :=
      ((continuous_id.pow 2).mul (hf_cont.comp
        (continuous_const.prodMk continuous_id))).continuousOn.integrableOn_Icc
    have h_b_le : ∀ b ∈ S_Y, ∫ y in B b, y ^ 2 * fXY xa y ≤
        c a b * (volume.real (B b) * setMean (B b) ^ 2) + α * volume.real (B b) := by
      intro b hb
      rcases eq_or_lt_of_le (measureReal_nonneg (μ := volume) (s := B b)) with hB0 | hBb_pos
      · have hB_vol0 := (measureReal_eq_zero_iff
          (ne_top_of_le_ne_top hI_fin (measure_mono (hB_sub b hb)))).mp hB0.symm
        simp [← hB0, Measure.restrict_eq_zero.mpr hB_vol0]
      · let yb := setMean (B b)
        have hyb_mem := setMean_mem_Icc (hB_meas b hb) (hB_sub b hb) hBb_pos
        have hc_eq : c a b = max (fXY xa yb - η) 0 := by
          dsimp [c, xa, yb]; simp [hAa_pos, hBb_pos]
        have h_int_le := setIntegral_mono_on (h_xa_Icc.mono_set (hB_sub b hb))
          (integrableOn_const (ne_top_of_le_ne_top hI_fin (measure_mono (hB_sub b hb)))
            (C := c a b * yb ^ 2 + α)) (hB_meas b hb) fun y hy ↦ by
          have hy_mem := hB_sub b hb hy
          have hy2 : y ^ 2 ≤ M ^ 2 := by
            rw [← sq_abs y]; exact pow_le_pow_left₀ (abs_nonneg _) (abs_le.2 hy_mem) 2
          have hyb2 : yb ^ 2 ≤ M ^ 2 := by
            rw [← sq_abs yb]; exact pow_le_pow_left₀ (abs_nonneg _) (abs_le.2 hyb_mem) 2
          have hy_diff := abs_sub_setMean_le (hB_meas b hb)
            (isCompact_Icc.isBounded.subset (hB_sub b hb)) hBb_pos (hB_diam b hb) hy
          have hf_diff := h_uc_f xa hxa_mem y hy_mem xa hxa_mem yb hyb_mem
            (by simpa using hδ) hy_diff
          have h1 : (fXY xa y - fXY xa yb) * y ^ 2 ≤ η * M ^ 2 :=
            mul_le_mul (abs_le.1 hf_diff).2 hy2 (sq_nonneg _) hη
          have hyd : |y ^ 2 - yb ^ 2| ≤ δ * (2 * M) := by
            rw [show y ^ 2 - yb ^ 2 = (y - yb) * (y + yb) by ring, abs_mul]
            exact mul_le_mul hy_diff ((abs_add_le y yb).trans
              (by linarith [abs_le.2 hy_mem, abs_le.2 hyb_mem] : |y| + |yb| ≤ 2 * M))
              (abs_nonneg _) hδ
          have h2 : fXY xa yb * (y ^ 2 - yb ^ 2) ≤ 2 * M * F_max * δ := by
            have hle := mul_le_mul (hF_bd xa hxa_mem yb hyb_mem) hyd (abs_nonneg _) hF_nonneg
            have habs : fXY xa yb * (y ^ 2 - yb ^ 2) ≤ fXY xa yb * |y ^ 2 - yb ^ 2| :=
              mul_le_mul_of_nonneg_left (le_abs_self _) (hf_nonneg xa yb)
            linarith
          have h3 : η * yb ^ 2 ≤ η * M ^ 2 := mul_le_mul_of_nonneg_left hyb2 hη
          have h4 : (fXY xa yb - η) * yb ^ 2 ≤ c a b * yb ^ 2 :=
            hc_eq ▸ mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)
          nlinarith
        rw [setIntegral_const, smul_eq_mul] at h_int_le; linarith
    have h_sum_B : ∫ y in B_tot, y ^ 2 * fXY xa y ≤
        (∑ b ∈ S_Y, c a b * (volume.real (B b) * setMean (B b) ^ 2)) + α * (2 * M) := by
      rw [integral_biUnion_finset S_Y hB_meas hB_disj fun b hb ↦ h_xa_Icc.mono_set (hB_sub b hb)]
      have hs := Finset.sum_le_sum h_b_le
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, hB_vol_sum] at hs
      linarith [mul_le_mul_of_nonneg_left hB_vol_le hα_nonneg]
    have h_rem_B : ∫ y in Set.Icc (-M) M \ B_tot, y ^ 2 * fXY xa y ≤ F_max * M ^ 2 * r_Y := by
      have h1 := setIntegral_mono_on (h_xa_Icc.mono_set sdiff_subset)
        (integrableOn_const (ne_top_of_le_ne_top hI_fin (measure_mono sdiff_subset))
          (C := F_max * M ^ 2)) (measurableSet_Icc.diff hB_tot_meas) fun y hy ↦ by
        have hy2 : y ^ 2 ≤ M ^ 2 := by
          rw [← sq_abs y]; exact pow_le_pow_left₀ (abs_nonneg _) (abs_le.2 hy.1) 2
        exact (mul_le_mul hy2 (hF_bd xa hxa_mem y hy.1) (hf_nonneg xa y) (sq_nonneg M)).trans_eq
          (mul_comm _ _)
      rw [setIntegral_const, smul_eq_mul, mul_comm] at h1
      exact h1.trans (mul_le_mul_of_nonneg_left hr_Y (by positivity))
    have h_split : hX xa = (∫ y in B_tot, y ^ 2 * fXY xa y) +
        ∫ y in Set.Icc (-M) M \ B_tot, y ^ 2 * fXY xa y := by
      have hu := setIntegral_union disjoint_sdiff_self_right (measurableSet_Icc.diff hB_tot_meas)
        (h_xa_Icc.mono_set hB_tot_sub) (h_xa_Icc.mono_set sdiff_subset)
      rwa [show B_tot ∪ (Set.Icc (-M) M \ B_tot) = Set.Icc (-M) M by
        have h := inter_union_sdiff (Set.Icc (-M) M) B_tot
        rwa [inter_eq_right.mpr hB_tot_sub] at h] at hu
    exact max_le (by dsimp [γ]; linarith) (Finset.sum_nonneg fun b _ ↦ mul_nonneg
      (by dsimp [c]; split_ifs <;> positivity) (mul_nonneg measureReal_nonneg (sq_nonneg _)))
  let u : ℝ → ℝ := fun a ↦ if 0 < volume.real (A a)
    then (max (hX (setMean (A a)) - γ) 0) ^ ((1 : ℝ) / 3) * volume.real (A a) else 0
  have hu_nn : ∀ a ∈ S_X, 0 ≤ u a := fun a _ ↦ by
    dsimp [u]; split_ifs
    · exact mul_nonneg (Real.rpow_nonneg (le_max_right _ _) _) measureReal_nonneg
    · exact le_rfl
  have hu_cube : ∀ a ∈ S_X, u a ^ 3 / 12 ≤ ∑ b ∈ S_Y, c a b *
      ((volume.real (B b) * setMean (B b) ^ 2) * ∫ x in A a, (x - setMean (A a)) ^ 2) := by
    intro a ha; dsimp [u]; split_ifs with hAa_pos
    · have h_cr : ((max (hX (setMean (A a)) - γ) 0) ^ ((1 : ℝ) / 3)) ^ 3 =
          max (hX (setMean (A a)) - γ) 0 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (le_max_right _ _)]; norm_num
      rw [show ((max (hX (setMean (A a)) - γ) 0) ^ ((1 : ℝ) / 3) *
          volume.real (A a)) ^ 3 / 12 =
          max (hX (setMean (A a)) - γ) 0 * ((volume.real (A a)) ^ 3 / 12) by
        rw [mul_pow, h_cr]; ring]
      have h_var := div_twelve_cube_le_setIntegral_sub_sq_of_subset_Icc
        (hA_meas a ha) (hA_sub a ha) (setMean (A a))
      have h_mul := (mul_le_mul_of_nonneg_right (h_cell_sum a ha hAa_pos) (by positivity)).trans
        (mul_le_mul_of_nonneg_left h_var (Finset.sum_nonneg fun b _ ↦
          mul_nonneg (by dsimp [c]; split_ifs <;> positivity)
            (mul_nonneg measureReal_nonneg (sq_nonneg _))))
      rw [Finset.sum_mul] at h_mul
      exact h_mul.trans_eq (Finset.sum_congr rfl fun b _ ↦ by ring)
    · simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div]
      exact Finset.sum_nonneg fun b _ ↦ mul_nonneg (by dsimp [c]; split_ifs <;> positivity)
        (mul_nonneg (mul_nonneg measureReal_nonneg (sq_nonneg _))
          (setIntegral_nonneg (hA_meas a ha) fun _ _ ↦ sq_nonneg _))
  have hK_pos : (0 : ℝ) < (K_X : ℝ) := Nat.cast_pos.2 hKX
  have h_holder_div : (∑ a ∈ S_X, u a) ^ 3 / (12 * (K_X : ℝ) ^ 2) ≤ ∑ a ∈ S_X, u a ^ 3 / 12 := by
    rw [← Finset.sum_div, div_le_div_iff₀ (by positivity) (by positivity)]
    linarith [mul_le_mul_of_nonneg_left (finset_sum_cubed_le S_X hSX_card hu_nn)
      (by norm_num : (0 : ℝ) ≤ 12)]
  have h_sum_rhs := h_holder_div.trans (Finset.sum_le_sum hu_cube)
  have hφ_hX : Continuous (Function.uncurry fun x y : ℝ ↦ y ^ 2 * fXY x y) :=
    (continuous_snd.pow 2).mul hf_cont
  have h_hX_Icc : IntegrableOn (fun x : ℝ ↦ (hX x) ^ ((1 : ℝ) / 3)) (Set.Icc (-M) M) :=
    ((continuous_setIntegral_Icc_param hφ_hX M).rpow_const
      fun _ ↦ Or.inr (by norm_num)).continuousOn.integrableOn_Icc
  have h_int_A : ∫ x in A_tot, (hX x) ^ ((1 : ℝ) / 3) ≤
      (∑ a ∈ S_X, u a) + 2 * M * (ω_cr + γ ^ ((1 : ℝ) / 3)) := by
    rw [integral_biUnion_finset S_X hA_meas hA_disj fun a ha ↦ h_hX_Icc.mono_set (hA_sub a ha)]
    have hs : ∑ a ∈ S_X, ∫ x in A a, (hX x) ^ ((1 : ℝ) / 3) ≤
        ∑ a ∈ S_X, (u a + (ω_cr + γ ^ ((1 : ℝ) / 3)) * volume.real (A a)) :=
      Finset.sum_le_sum fun a ha ↦ by
        rcases eq_or_lt_of_le (measureReal_nonneg (μ := volume) (s := A a)) with hA0 | hAa_pos
        · have hA_vol0 := (measureReal_eq_zero_iff
            (ne_top_of_le_ne_top hI_fin (measure_mono (hA_sub a ha)))).mp hA0.symm
          simp [u, ← hA0, Measure.restrict_eq_zero.mpr hA_vol0]
        · have hxa_mem := setMean_mem_Icc (hA_meas a ha) (hA_sub a ha) hAa_pos
          have h1 := setIntegral_mono_on (h_hX_Icc.mono_set (hA_sub a ha))
            (integrableOn_const (ne_top_of_le_ne_top hI_fin (measure_mono (hA_sub a ha)))
              (C := (max (hX (setMean (A a)) - γ) 0) ^ ((1 : ℝ) / 3) +
                (ω_cr + γ ^ ((1 : ℝ) / 3)))) (hA_meas a ha) fun x hx ↦ by
            have h_dx := abs_sub_setMean_le (hA_meas a ha)
              (isCompact_Icc.isBounded.subset (hA_sub a ha)) hAa_pos (hA_diam a ha) hx
            have h_uc := h_uc_h x (hA_sub a ha hx) (setMean (A a)) hxa_mem h_dx
            have hX_nn : 0 ≤ hX (setMean (A a)) := setIntegral_nonneg measurableSet_Icc
              fun y _ ↦ mul_nonneg (sq_nonneg _) (hf_nonneg _ y)
            linarith [(abs_le.1 h_uc).2, max_sub_cubeRoot_ge hX_nn hγ_nonneg]
          rw [setIntegral_const, smul_eq_mul, mul_comm (volume.real (A a)), add_mul] at h1
          simpa [u, hAa_pos] using h1
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, hA_vol_sum] at hs
    have h_add_nn : 0 ≤ ω_cr + γ ^ ((1 : ℝ) / 3) :=
      add_nonneg hω_nonneg (Real.rpow_nonneg hγ_nonneg ((1 : ℝ) / 3))
    nlinarith [mul_le_mul_of_nonneg_left hA_vol_le h_add_nn]
  have h_int_rem : ∫ x in Set.Icc (-M) M \ A_tot, (hX x) ^ ((1 : ℝ) / 3) ≤
      (2 * F_max * M ^ 3) ^ ((1 : ℝ) / 3) * r_X := by
    have h1 := setIntegral_mono_on (h_hX_Icc.mono_set sdiff_subset)
      (integrableOn_const (ne_top_of_le_ne_top hI_fin (measure_mono sdiff_subset))
        (C := (2 * F_max * M ^ 3) ^ ((1 : ℝ) / 3))) (measurableSet_Icc.diff hA_tot_meas)
      fun x hx ↦ by
        have h_int_x : IntegrableOn (fun y : ℝ ↦ y ^ 2 * fXY x y) (Set.Icc (-M) M) :=
          ((continuous_id.pow 2).mul (hf_cont.comp
            (continuous_const.prodMk continuous_id))).continuousOn.integrableOn_Icc
        have h2 := setIntegral_mono_on h_int_x (integrableOn_const hI_fin (C := M ^ 2 * F_max))
          measurableSet_Icc fun y hy ↦ mul_le_mul (by
            rw [← sq_abs y]; exact pow_le_pow_left₀ (abs_nonneg _) (abs_le.2 hy) 2)
          (hF_bd x hx.1 y hy) (hf_nonneg x y) (sq_nonneg M)
        rw [setIntegral_const, smul_eq_mul, Real.volume_real_Icc_of_le (by linarith)] at h2
        exact Real.rpow_le_rpow (setIntegral_nonneg measurableSet_Icc fun y _ ↦
          mul_nonneg (sq_nonneg _) (hf_nonneg x y)) (by linarith) (by norm_num)
    rw [setIntegral_const, smul_eq_mul, mul_comm] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left hr_X (Real.rpow_nonneg (by positivity) _))
  have h_split_X : I_XM = (∫ x in A_tot, (hX x) ^ ((1 : ℝ) / 3)) +
      ∫ x in Set.Icc (-M) M \ A_tot, (hX x) ^ ((1 : ℝ) / 3) := by
    have hu := setIntegral_union disjoint_sdiff_self_right (measurableSet_Icc.diff hA_tot_meas)
      (h_hX_Icc.mono_set hA_tot_sub) (h_hX_Icc.mono_set sdiff_subset)
    rwa [show A_tot ∪ (Set.Icc (-M) M \ A_tot) = Set.Icc (-M) M by
      have h := inter_union_sdiff (Set.Icc (-M) M) A_tot
      rwa [inter_eq_right.mpr hA_tot_sub] at h] at hu
  have h_Irem_le : I_rem ≤ ∑ a ∈ S_X, u a :=
    max_le (by dsimp [I_XM]; linarith) (Finset.sum_nonneg hu_nn)
  exact (div_le_div_of_nonneg_right (pow_le_pow_left₀ (le_max_right _ _) h_Irem_le 3)
    (by positivity)).trans h_sum_rhs

/-- Integrability of quantized product error weighted by `fXY_b` on `[-M, M]^2`. -/
theorem integrableOn_fXY_quant_box {K_X K_Y : ℕ} {fXY_b : ℝ → ℝ → ℝ}
    (hf_cont : Continuous (Function.uncurry fXY_b)) (hf_nonneg : ∀ x y : ℝ, 0 ≤ fXY_b x y)
    {M F_max : ℝ} (hM : 0 < M) (hF_nn : 0 ≤ F_max)
    (hF_bd : ∀ x ∈ Set.Icc (-M) M, ∀ y ∈ Set.Icc (-M) M, fXY_b x y ≤ F_max)
    {qX qY : ℝ → ℝ} (hqX : IsKLevelQuantizer K_X qX) (hqY : IsKLevelQuantizer K_Y qY) :
    IntegrableOn (fun p : ℝ × ℝ ↦ fXY_b p.1 p.2 * (p.1 * p.2 - qX p.1 * qY p.2) ^ 2)
      (Set.Icc (-M) M ×ˢ Set.Icc (-M) M) := by
  obtain ⟨hqX_m, S_X, _, hSX⟩ := isKLevelQuantizer_iff.mp hqX
  obtain ⟨hqY_m, S_Y, _, hSY⟩ := isKLevelQuantizer_iff.mp hqY
  let C_X := S_X.sup' ⟨qX 0, hSX ⟨0, rfl⟩⟩ fun s ↦ |s|
  let C_Y := S_Y.sup' ⟨qY 0, hSY ⟨0, rfl⟩⟩ fun s ↦ |s|
  refine (integrableOn_const ((isCompact_Icc (a := -M) (b := M)).prod
    (isCompact_Icc (a := -M) (b := M))).measure_lt_top.ne
    (C := F_max * (M ^ 2 + C_X * C_Y) ^ 2)).mono'
    (hf_cont.measurable.mul (((measurable_fst.mul measurable_snd).sub
      ((hqX_m.comp measurable_fst).mul (hqY_m.comp measurable_snd))).pow_const
      2)).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem (measurableSet_Icc.prod measurableSet_Icc)] with p hp
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hf_nonneg p.1 p.2), abs_sq,
    ← sq_abs (p.1 * p.2 - qX p.1 * qY p.2)]
  have hq1 := Finset.le_sup' (fun s ↦ |s|) (hSX ⟨p.1, rfl⟩)
  have hq2 := Finset.le_sup' (fun s ↦ |s|) (hSY ⟨p.2, rfl⟩)
  have h1' : |p.1 * p.2 - qX p.1 * qY p.2| ≤ |p.1| * |p.2| + |qX p.1| * |qY p.2| := by
    simpa [abs_mul] using abs_sub (p.1 * p.2) (qX p.1 * qY p.2)
  have h2' : |p.1| * |p.2| ≤ M ^ 2 := by
    rw [sq]; exact mul_le_mul (abs_le.2 hp.1) (abs_le.2 hp.2) (abs_nonneg _) hM.le
  have h3' : |qX p.1| * |qY p.2| ≤ C_X * C_Y :=
    mul_le_mul hq1 hq2 (abs_nonneg _) ((abs_nonneg _).trans hq1)
  exact mul_le_mul (hF_bd p.1 hp.1 p.2 hp.2)
    (pow_le_pow_left₀ (abs_nonneg _) (by linarith) 2) (sq_nonneg _) hF_nn

/-- Two-sided compact-box partition distortion lower bound on `Set.Icc (-M) M ^ 2`. -/
theorem compact_box_two_sided_lb {fXY : ℝ → ℝ → ℝ}
    (hf_cont : Continuous (Function.uncurry fXY)) (hf_nonneg : ∀ x y : ℝ, 0 ≤ fXY x y)
    {M δ η F_max ω_X ω_Y r_X r_Y : ℝ} (hM : 0 < M) (hδ : 0 ≤ δ) (hη : 0 ≤ η)
    (hF_nonneg : 0 ≤ F_max) (hωX_nn : 0 ≤ ω_X) (hωY_nn : 0 ≤ ω_Y)
    (hF_bd : ∀ x ∈ Set.Icc (-M) M, ∀ y ∈ Set.Icc (-M) M, fXY x y ≤ F_max)
    (h_uc_f : ∀ x₁ ∈ Set.Icc (-M) M, ∀ y₁ ∈ Set.Icc (-M) M,
      ∀ x₂ ∈ Set.Icc (-M) M, ∀ y₂ ∈ Set.Icc (-M) M,
      |x₁ - x₂| ≤ δ → |y₁ - y₂| ≤ δ → |fXY x₁ y₁ - fXY x₂ y₂| ≤ η)
    (h_uc_hX : ∀ x₁ ∈ Set.Icc (-M) M, ∀ x₂ ∈ Set.Icc (-M) M, |x₁ - x₂| ≤ δ →
      |(∫ y in Set.Icc (-M) M, y ^ 2 * fXY x₁ y) ^ ((1 : ℝ) / 3) -
        (∫ y in Set.Icc (-M) M, y ^ 2 * fXY x₂ y) ^ ((1 : ℝ) / 3)| ≤ ω_X)
    (h_uc_hY : ∀ y₁ ∈ Set.Icc (-M) M, ∀ y₂ ∈ Set.Icc (-M) M, |y₁ - y₂| ≤ δ →
      |(∫ x in Set.Icc (-M) M, x ^ 2 * fXY x y₁) ^ ((1 : ℝ) / 3) -
        (∫ x in Set.Icc (-M) M, x ^ 2 * fXY x y₂) ^ ((1 : ℝ) / 3)| ≤ ω_Y)
    {K_X K_Y : ℕ} {Q_X Q_Y : ℝ → ℝ} (hQX : IsKLevelQuantizer K_X Q_X)
    (hQY : IsKLevelQuantizer K_Y Q_Y) {S_X S_Y : Finset ℝ}
    (hSX_card : S_X.card ≤ K_X) (hSY_card : S_Y.card ≤ K_Y)
    (hSX_range : Set.range Q_X ⊆ ↑S_X) (hSY_range : Set.range Q_Y ⊆ ↑S_Y)
    {A B : ℝ → Set ℝ}
    (hA_meas : ∀ a ∈ S_X, MeasurableSet (A a)) (hB_meas : ∀ b ∈ S_Y, MeasurableSet (B b))
    (hA_sub : ∀ a ∈ S_X, A a ⊆ Set.Icc (-M) M) (hB_sub : ∀ b ∈ S_Y, B b ⊆ Set.Icc (-M) M)
    (hA_const : ∀ a ∈ S_X, ∀ x ∈ A a, Q_X x = a) (hB_const : ∀ b ∈ S_Y, ∀ y ∈ B b, Q_Y y = b)
    (hA_disj : Set.Pairwise (S_X : Set ℝ) (Function.onFun Disjoint A))
    (hB_disj : Set.Pairwise (S_Y : Set ℝ) (Function.onFun Disjoint B))
    (hA_diam : ∀ a ∈ S_X, ∀ x₁ ∈ A a, ∀ x₂ ∈ A a, |x₁ - x₂| ≤ δ)
    (hB_diam : ∀ b ∈ S_Y, ∀ y₁ ∈ B b, ∀ y₂ ∈ B b, |y₁ - y₂| ≤ δ)
    (hr_X : volume.real (Set.Icc (-M) M \ ⋃ a ∈ S_X, A a) ≤ r_X)
    (hr_Y : volume.real (Set.Icc (-M) M \ ⋃ b ∈ S_Y, B b) ≤ r_Y) :
    let I_XM := ∫ x in Set.Icc (-M) M, (∫ y in Set.Icc (-M) M, y ^ 2 * fXY x y) ^ ((1 : ℝ) / 3)
    let I_YM := ∫ y in Set.Icc (-M) M, (∫ x in Set.Icc (-M) M, x ^ 2 * fXY x y) ^ ((1 : ℝ) / 3)
    let γX := F_max * M ^ 2 * r_Y + 2 * M * (2 * η * M ^ 2 + 2 * M * F_max * δ)
    let γY := F_max * M ^ 2 * r_X + 2 * M * (2 * η * M ^ 2 + 2 * M * F_max * δ)
    let I_remX := max (I_XM - (2 * F_max * M ^ 3) ^ ((1 : ℝ) / 3) * r_X -
      2 * M * (ω_X + γX ^ ((1 : ℝ) / 3))) 0
    let I_remY := max (I_YM - (2 * F_max * M ^ 3) ^ ((1 : ℝ) / 3) * r_Y -
      2 * M * (ω_Y + γY ^ ((1 : ℝ) / 3))) 0
    I_remX ^ 3 / (12 * (K_X : ℝ) ^ 2) + I_remY ^ 3 / (12 * (K_Y : ℝ) ^ 2) ≤
      ∫ p in Set.Icc (-M) M ×ˢ Set.Icc (-M) M,
        fXY p.1 p.2 * (p.1 * p.2 - Q_X p.1 * Q_Y p.2) ^ 2 := by
  intro I_XM I_YM γX γY I_remX I_remY
  have hKX : 1 ≤ K_X :=
    Nat.succ_le_of_lt (Finset.Nonempty.card_pos ⟨Q_X 0, hSX_range ⟨0, rfl⟩⟩) |>.trans hSX_card
  have hKY : 1 ≤ K_Y :=
    Nat.succ_le_of_lt (Finset.Nonempty.card_pos ⟨Q_Y 0, hSY_range ⟨0, rfl⟩⟩) |>.trans hSY_card
  have hf_swap_cont : Continuous (Function.uncurry fun y x ↦ fXY x y) := by
    change Continuous ((Function.uncurry fXY) ∘ Prod.swap); exact hf_cont.comp continuous_swap
  have h_sideX := compact_box_one_side_lb hf_cont hf_nonneg hM hδ hη hF_nonneg hωX_nn
    hF_bd h_uc_f h_uc_hX hKX hSX_card hA_meas hB_meas hA_sub hB_sub
    hA_disj hB_disj hA_diam hB_diam hr_X hr_Y
  have h_sideY := compact_box_one_side_lb hf_swap_cont (fun y x ↦ hf_nonneg x y)
    hM hδ hη hF_nonneg hωY_nn (fun y hy x hx ↦ hF_bd x hx y hy)
    (fun y₁ hy₁ x₁ hx₁ y₂ hy₂ x₂ hx₂ hy hx ↦ h_uc_f x₁ hx₁ y₁ hy₁ x₂ hx₂ y₂ hy₂ hx hy)
    h_uc_hY hKY hSY_card hB_meas hA_meas hB_sub hA_sub hB_disj hA_disj hB_diam hA_diam hr_Y hr_X
  have h_box_int := integrableOn_fXY_quant_box hf_cont hf_nonneg hM hF_nonneg hF_bd hQX hQY
  let c : ℝ → ℝ → ℝ := fun a b ↦ if 0 < volume.real (A a) ∧ 0 < volume.real (B b)
    then max (fXY (setMean (A a)) (setMean (B b)) - η) 0 else 0
  have h_rect : ∀ a ∈ S_X, ∀ b ∈ S_Y, c a b *
      ((volume.real (B b) * setMean (B b) ^ 2) * (∫ x in A a, (x - setMean (A a)) ^ 2) +
        (volume.real (A a) * setMean (A a) ^ 2) * (∫ y in B b, (y - setMean (B b)) ^ 2)) ≤
      ∫ p in A a ×ˢ B b, fXY p.1 p.2 * (p.1 * p.2 - Q_X p.1 * Q_Y p.2) ^ 2 := by
    intro a ha b hb
    have h_l2 := setIntegral_prod_sub_mul_ge (hA_meas a ha) (hB_meas b hb)
      (isCompact_Icc.isBounded.subset (hA_sub a ha))
      (isCompact_Icc.isBounded.subset (hB_sub b hb)) a b
    have hc_nn : 0 ≤ c a b := by dsimp [c]; split_ifs <;> positivity
    have h1 : c a b * ((volume.real (B b) * setMean (B b) ^ 2) *
        (∫ x in A a, (x - setMean (A a)) ^ 2) +
        (volume.real (A a) * setMean (A a) ^ 2) * (∫ y in B b, (y - setMean (B b)) ^ 2)) ≤
        ∫ p in A a ×ˢ B b, c a b * (p.1 * p.2 - Q_X p.1 * Q_Y p.2) ^ 2 := by
      refine (mul_le_mul_of_nonneg_left h_l2 hc_nn).trans_eq ?_
      rw [← integral_const_mul]
      refine setIntegral_congr_fun ((hA_meas a ha).prod (hB_meas b hb)) fun p hp ↦ ?_
      rw [hA_const a ha p.1 hp.1, hB_const b hb p.2 hp.2]
    have h_int_ab := h_box_int.mono_set (Set.prod_mono (hA_sub a ha) (hB_sub b hb))
    have h_int_c := (integrableOn_fXY_quant_box (fXY_b := fun _ _ ↦ c a b) continuous_const
      (fun _ _ ↦ hc_nn) hM hc_nn (fun _ _ _ _ ↦ le_rfl) hQX hQY).mono_set
      (Set.prod_mono (hA_sub a ha) (hB_sub b hb))
    refine h1.trans (setIntegral_mono_on h_int_c h_int_ab ((hA_meas a ha).prod (hB_meas b hb))
      fun p hp ↦ mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
    dsimp [c]; split_ifs with h_pos
    · have huc := h_uc_f p.1 (hA_sub a ha hp.1) p.2 (hB_sub b hb hp.2)
        (setMean (A a)) (setMean_mem_Icc (hA_meas a ha) (hA_sub a ha) h_pos.1)
        (setMean (B b)) (setMean_mem_Icc (hB_meas b hb) (hB_sub b hb) h_pos.2)
        (abs_sub_setMean_le (hA_meas a ha) (isCompact_Icc.isBounded.subset (hA_sub a ha))
          h_pos.1 (hA_diam a ha) hp.1)
        (abs_sub_setMean_le (hB_meas b hb) (isCompact_Icc.isBounded.subset (hB_sub b hb))
          h_pos.2 (hB_diam b hb) hp.2)
      exact max_le (by linarith [(abs_le.1 huc).1]) (hf_nonneg p.1 p.2)
    · exact hf_nonneg p.1 p.2
  have h_sum_eq : ∑ a ∈ S_X, ∑ b ∈ S_Y,
      c a b * ((volume.real (B b) * setMean (B b) ^ 2) * (∫ x in A a, (x - setMean (A a)) ^ 2) +
        (volume.real (A a) * setMean (A a) ^ 2) * (∫ y in B b, (y - setMean (B b)) ^ 2)) =
      (∑ a ∈ S_X, ∑ b ∈ S_Y, c a b *
        ((volume.real (B b) * setMean (B b) ^ 2) * ∫ x in A a, (x - setMean (A a)) ^ 2)) +
      (∑ b ∈ S_Y, ∑ a ∈ S_X, (if 0 < volume.real (B b) ∧ 0 < volume.real (A a)
        then max (fXY (setMean (A a)) (setMean (B b)) - η) 0 else 0) *
        ((volume.real (A a) * setMean (A a) ^ 2) * ∫ y in B b, (y - setMean (B b)) ^ 2)) := by
    simp_rw [mul_add, Finset.sum_add_distrib]
    congr 1; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
    dsimp [c]; simp only [and_comm]
  refine ((add_le_add h_sideX h_sideY).trans_eq h_sum_eq.symm).trans
    ((Finset.sum_le_sum fun a ha ↦ Finset.sum_le_sum fun b hb ↦ h_rect a ha b hb).trans ?_)
  rw [← Finset.sum_product']
  have h_disj_prod : Set.Pairwise ((S_X ×ˢ S_Y : Finset (ℝ × ℝ)) : Set (ℝ × ℝ))
      (Function.onFun Disjoint fun ab : ℝ × ℝ ↦ A ab.1 ×ˢ B ab.2) := by
    rintro ⟨a₁, b₁⟩ h1 ⟨a₂, b₂⟩ h2 hne
    simp only [Finset.mem_coe, Finset.mem_product] at h1 h2
    dsimp only [Function.onFun]; rw [Set.disjoint_left]; rintro ⟨x, y⟩ ⟨hx1, hy1⟩ ⟨hx2, hy2⟩
    rcases ne_or_eq a₁ a₂ with ha | rfl
    · exact (hA_disj h1.1 h2.1 ha).le_bot ⟨hx1, hx2⟩
    · exact (hB_disj h1.2 h2.2 fun hb ↦ hne (by subst hb; rfl)).le_bot ⟨hy1, hy2⟩
  rw [← integral_biUnion_finset (S_X ×ˢ S_Y) (fun ab hab ↦ (hA_meas ab.1
      (Finset.mem_product.1 hab).1).prod (hB_meas ab.2 (Finset.mem_product.1 hab).2))
    h_disj_prod (fun ab hab ↦ h_box_int.mono_set (Set.prod_mono
      (hA_sub ab.1 (Finset.mem_product.1 hab).1) (hB_sub ab.2 (Finset.mem_product.1 hab).2)))]
  exact setIntegral_mono_set h_box_int (Eventually.of_forall fun p ↦ mul_nonneg
    (hf_nonneg p.1 p.2) (sq_nonneg _)) (Eventually.of_forall fun _ hp ↦
      Set.iUnion₂_subset (fun (ab : ℝ × ℝ) hab ↦ Set.prod_mono
        (hA_sub ab.1 (Finset.mem_product.1 hab).1)
        (hB_sub ab.2 (Finset.mem_product.1 hab).2)) hp)


end Papers.arxiv_2603_19559
