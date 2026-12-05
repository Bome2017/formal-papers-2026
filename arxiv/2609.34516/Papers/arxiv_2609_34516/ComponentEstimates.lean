module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohamed Jleli, Bessem Samet, "On the
   Nazarov--Shcheglova Conjecture for Sharp Sobolev Inequalities: The Case (n,p)=(3,2)",
   arXiv:2609.34516 (v1), https://arxiv.org/abs/2609.34516. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_34516.ReflectionAndKernels

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.WithDensity

/-!
# Odd Component Estimate and Remainder Polynomial Bounds

This module proves the sharp quadratic bound and equality characterization for the odd component
in the decomposition of `A^* g` (Lemma 2.6), and establishes the Bernstein polynomial positivity
expansions for `R_-` and `R_+` together with the tail inequalities
`\rho(x)^2 W(x) < 1 / 8` and `\rho(x)^2 (W(1) - W(x)) < 1 / 8` (equations (2.32)--(2.33)).

## Main declarations

* `Papers.arxiv_2609_34516.odd_component_norm_sq_le`,
  `Papers.arxiv_2609_34516.odd_component_norm_sq_eq_iff`: Lemma 2.6.
* `Papers.arxiv_2609_34516.weightW`, `Papers.arxiv_2609_34516.polyRMinus`,
  `Papers.arxiv_2609_34516.polyRPlus`, `Papers.arxiv_2609_34516.bernsteinBasis`,
  `Papers.arxiv_2609_34516.rhoFn`: cumulative weight `W`, remainder polynomials `R_-`, `R_+`,
  Bernstein basis `B_{i,j}`, and ratio `\rho = \kappa_+ / \kappa_-`.
* `Papers.arxiv_2609_34516.rhoFn_sq_mul_weightW_lt`,
  `Papers.arxiv_2609_34516.rhoFn_sq_mul_weightW_compl_lt`: strict tail bounds (2.32)--(2.33).

## Source correspondence

* `article.tex` (`arXiv:2609.34516v1`):
  * Lemma 2.6: `odd_component_norm_sq_le`, `odd_component_norm_sq_eq_iff`.
  * Equations (2.29)--(2.33): `weightW`, `polyRMinus`, `polyRPlus`,
    `bernsteinBasis`, `rhoFn`, `rhoFn_sq_mul_weightW_lt`, `rhoFn_sq_mul_weightW_compl_lt`.
-/

public section

noncomputable section

open Filter MeasureTheory Set TopologicalSpace intervalIntegral
open scoped ContDiff ENNReal InnerProductSpace Interval Topology

namespace Papers.arxiv_2609_34516

open TauCeti

local instance instIsFiniteMeasureIooComp :
    IsFiniteMeasure (volume.restrict (Ioo (0 : ℝ) 1)) := ⟨by simp⟩

private lemma ae_norm_coeFn_le_norm_top {μ : Measure ℝ} (g : Lp ℝ ∞ μ) :
    ∀ᵐ x ∂μ, ‖(g : ℝ → ℝ) x‖ ≤ ‖g‖ := by
  have hle : eLpNormEssSup (g : ℝ → ℝ) μ ≤ ENNReal.ofReal ‖g‖ := by
    rw [← eLpNorm_exponent_top (Lp.aestronglyMeasurable g), Lp.norm_def,
      ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top g)]
  filter_upwards [MeasureTheory.ae_le_eLpNormEssSup (f := (g : ℝ → ℝ)) (μ := μ)] with x hx
  have hx' : ‖(g : ℝ → ℝ) x‖ₑ ≤ ENNReal.ofReal ‖g‖ := hx.trans hle
  rw [← ofReal_norm] at hx'
  exact (ENNReal.ofReal_le_ofReal_iff (norm_nonneg g)).1 hx'

/-! ### Lemma 2.6: Odd component estimate -/

private lemma gramKernelMinus_continuous :
    Continuous (fun p : ℝ × ℝ ↦ gramKernelMinus p.1 p.2) := by
  simp only [gramKernelMinus_apply, gramKernel_apply]
  exact (continuous_inner.comp (continuous_projRampR.fst'.prodMk continuous_projRampR.snd')).sub
    (continuous_inner.comp
      (continuous_projRampR.fst'.prodMk (continuous_projRampR.comp continuous_neg).snd'))

private lemma gramKernelMinus_bound :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x ∈ Icc (-1 : ℝ) 1, ∀ y ∈ Icc (-1 : ℝ) 1,
      |gramKernelMinus x y| ≤ M := by
  refine ⟨2 * (8 / 3 : ℝ), by norm_num, fun x hx y hy ↦ ?_⟩
  rw [gramKernelMinus_apply, gramKernel_apply]
  have h1 : |⟪projRampR x, projRampR y⟫_ℝ| ≤ 8 / 3 := by
    calc |⟪projRampR x, projRampR y⟫_ℝ|
        ≤ ‖projRampR x‖ * ‖projRampR y‖ := abs_real_inner_le_norm _ _
      _ ≤ Real.sqrt (8 / 3) * Real.sqrt (8 / 3) :=
          mul_le_mul (norm_projRampR_le hx) (norm_projRampR_le hy) (norm_nonneg _)
            (Real.sqrt_nonneg _)
      _ = 8 / 3 := Real.mul_self_sqrt (by norm_num)
  have hy' : -y ∈ Icc (-1 : ℝ) 1 :=
    mem_Icc.2 ⟨by linarith [(mem_Icc.1 hy).2], by linarith [(mem_Icc.1 hy).1]⟩
  have h2 : |⟪projRampR x, projRampR (-y)⟫_ℝ| ≤ 8 / 3 := by
    calc |⟪projRampR x, projRampR (-y)⟫_ℝ|
        ≤ ‖projRampR x‖ * ‖projRampR (-y)‖ := abs_real_inner_le_norm _ _
      _ ≤ Real.sqrt (8 / 3) * Real.sqrt (8 / 3) :=
          mul_le_mul (norm_projRampR_le hx) (norm_projRampR_le hy') (norm_nonneg _)
            (Real.sqrt_nonneg _)
      _ = 8 / 3 := Real.mul_self_sqrt (by norm_num)
  calc |⟪projRampR x, projRampR y⟫_ℝ - ⟪projRampR x, projRampR (-y)⟫_ℝ|
      ≤ |⟪projRampR x, projRampR y⟫_ℝ| + |⟪projRampR x, projRampR (-y)⟫_ℝ| := abs_sub _ _
    _ ≤ 8 / 3 + 8 / 3 := add_le_add h1 h2
    _ = 2 * (8 / 3) := by ring

private lemma integrableOn_kappaMinus_mul_sq (a : Lp ℝ ∞ (volume.restrict (Ioo (0 : ℝ) 1))) :
    IntegrableOn (fun x ↦ kappaMinus x * (a : ℝ → ℝ) x ^ 2) (Ioo (0 : ℝ) 1) volume := by
  have haes : AEStronglyMeasurable (fun x ↦ kappaMinus x * (a : ℝ → ℝ) x ^ 2)
      (volume.restrict (Ioo (0 : ℝ) 1)) := by
    have hae : (fun x ↦ (x * (1 - x) ^ 2 * (2 * x + 1) / 48) * (a : ℝ → ℝ) x ^ 2)
        =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] fun x ↦ kappaMinus x * (a : ℝ → ℝ) x ^ 2 := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
      rw [kappaMinus_eq (mem_Ioo.1 hx).1 (mem_Ioo.1 hx).2]
    have h1 : AEStronglyMeasurable (fun x ↦ x * (1 - x) ^ 2 * (2 * x + 1) / 48)
        (volume.restrict (Ioo (0 : ℝ) 1)) := by fun_prop
    have h2 : AEStronglyMeasurable (fun x ↦ (a : ℝ → ℝ) x ^ 2)
        (volume.restrict (Ioo (0 : ℝ) 1)) :=
      (Lp.aestronglyMeasurable a).pow 2
    exact (h1.mul h2).congr hae
  refine Integrable.mono' (g := fun _ ↦ 1 * ‖a‖ ^ 2) (integrableOn_const (by simp)) haes ?_
  filter_upwards [ae_norm_coeFn_le_norm_top a, ae_restrict_mem measurableSet_Ioo] with x ha hx
  rw [kappaMinus_eq (mem_Ioo.1 hx).1 (mem_Ioo.1 hx).2, Real.norm_eq_abs, abs_mul, abs_pow]
  rw [Real.norm_eq_abs] at ha
  have hx0 : 0 ≤ x := (mem_Ioo.1 hx).1.le
  have hx1 : 0 ≤ 1 - x := by linarith [(mem_Ioo.1 hx).2]
  have hk_nonneg : 0 ≤ x * (1 - x) ^ 2 * (2 * x + 1) / 48 := by positivity
  have hk_le : x * (1 - x) ^ 2 * (2 * x + 1) / 48 ≤ 1 := by
    have h1 : x ≤ 1 := (mem_Ioo.1 hx).2.le
    have h2 : (1 - x) ^ 2 ≤ 1 := by nlinarith
    have h3 : 2 * x + 1 ≤ 3 := by linarith
    nlinarith
  rw [abs_of_nonneg hk_nonneg]
  have ha' : |(a : ℝ → ℝ) x| ^ 2 ≤ ‖a‖ ^ 2 := by
    simpa [Real.norm_eq_abs] using
      sq_le_sq' (by linarith [abs_nonneg ((a : ℝ → ℝ) x), norm_nonneg a]) ha
  exact mul_le_mul hk_le ha' (sq_nonneg _) zero_le_one

private lemma odd_component_norm_sq_identity (a : Lp ℝ ∞ (volume.restrict (Ioo (0 : ℝ) 1))) :
    ‖∫ x in Ioo (0 : ℝ) 1, (a : ℝ → ℝ) x • (projRampR x - projRampR (-x))‖ ^ 2 +
      ∫ x in Ioo (0 : ℝ) 1, ∫ y in Ioo (0 : ℝ) 1,
        ((a : ℝ → ℝ) x - (a : ℝ → ℝ) y) ^ 2 * gramKernelMinus x y =
    2 * ∫ x in Ioo (0 : ℝ) 1, kappaMinus x * (a : ℝ → ℝ) x ^ 2 := by
  let μ₀ := volume.restrict (Ioo (0 : ℝ) 1)
  set u := ∫ x in Ioo (0 : ℝ) 1, (a : ℝ → ℝ) x • (projRampR x - projRampR (-x))
  obtain ⟨M, hM0, hM⟩ := gramKernelMinus_bound
  have hprod_int : Integrable (fun p : ℝ × ℝ ↦ (a : ℝ → ℝ) p.1 * (a : ℝ → ℝ) p.2 *
      gramKernelMinus p.1 p.2) (μ₀.prod μ₀) := by
    have haes : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ (a : ℝ → ℝ) p.1 * (a : ℝ → ℝ) p.2 *
        gramKernelMinus p.1 p.2) (μ₀.prod μ₀) :=
      (((Lp.aestronglyMeasurable a).comp_quasiMeasurePreserving
        MeasureTheory.Measure.quasiMeasurePreserving_fst).mul
        ((Lp.aestronglyMeasurable a).comp_quasiMeasurePreserving
          MeasureTheory.Measure.quasiMeasurePreserving_snd)).mul
        gramKernelMinus_continuous.aestronglyMeasurable
    refine Integrable.mono' (g := fun _ ↦ ‖a‖ * ‖a‖ * M)
      (integrable_const _) haes ?_
    have hf1 : ∀ᵐ p : ℝ × ℝ ∂(μ₀.prod μ₀), ‖(a : ℝ → ℝ) p.1‖ ≤ ‖a‖ :=
      MeasureTheory.Measure.quasiMeasurePreserving_fst.ae (ae_norm_coeFn_le_norm_top a)
    have hf2 : ∀ᵐ p : ℝ × ℝ ∂(μ₀.prod μ₀), ‖(a : ℝ → ℝ) p.2‖ ≤ ‖a‖ :=
      MeasureTheory.Measure.quasiMeasurePreserving_snd.ae (ae_norm_coeFn_le_norm_top a)
    have hmem1 : ∀ᵐ p : ℝ × ℝ ∂(μ₀.prod μ₀), p.1 ∈ Ioo (0 : ℝ) 1 :=
      MeasureTheory.Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioo)
    have hmem2 : ∀ᵐ p : ℝ × ℝ ∂(μ₀.prod μ₀), p.2 ∈ Ioo (0 : ℝ) 1 :=
      MeasureTheory.Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioo)
    filter_upwards [hf1, hf2, hmem1, hmem2] with p h1 h2 hm1 hm2
    rw [Real.norm_eq_abs, abs_mul, abs_mul]
    have hm1' : p.1 ∈ Icc (-1 : ℝ) 1 :=
      mem_Icc.2 ⟨by linarith [(mem_Ioo.1 hm1).1], (mem_Ioo.1 hm1).2.le⟩
    have hm2' : p.2 ∈ Icc (-1 : ℝ) 1 :=
      mem_Icc.2 ⟨by linarith [(mem_Ioo.1 hm2).1], (mem_Ioo.1 hm2).2.le⟩
    rw [← Real.norm_eq_abs, ← Real.norm_eq_abs]
    exact mul_le_mul (mul_le_mul h1 h2 (norm_nonneg _) (norm_nonneg _))
      (hM p.1 hm1' p.2 hm2') (abs_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  have hsq1_int : Integrable (fun p : ℝ × ℝ ↦ (a : ℝ → ℝ) p.1 ^ 2 * gramKernelMinus p.1 p.2)
      (μ₀.prod μ₀) := by
    have haes : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ (a : ℝ → ℝ) p.1 ^ 2 * gramKernelMinus p.1 p.2)
        (μ₀.prod μ₀) :=
      (((Lp.aestronglyMeasurable a).comp_quasiMeasurePreserving
        MeasureTheory.Measure.quasiMeasurePreserving_fst).pow 2).mul
        gramKernelMinus_continuous.aestronglyMeasurable
    refine Integrable.mono' (g := fun _ ↦ ‖a‖ ^ 2 * M) (integrable_const _) haes ?_
    have hf1 : ∀ᵐ p : ℝ × ℝ ∂(μ₀.prod μ₀), ‖(a : ℝ → ℝ) p.1‖ ≤ ‖a‖ :=
      MeasureTheory.Measure.quasiMeasurePreserving_fst.ae (ae_norm_coeFn_le_norm_top a)
    have hmem1 : ∀ᵐ p : ℝ × ℝ ∂(μ₀.prod μ₀), p.1 ∈ Ioo (0 : ℝ) 1 :=
      MeasureTheory.Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioo)
    have hmem2 : ∀ᵐ p : ℝ × ℝ ∂(μ₀.prod μ₀), p.2 ∈ Ioo (0 : ℝ) 1 :=
      MeasureTheory.Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioo)
    filter_upwards [hf1, hmem1, hmem2] with p h1 hm1 hm2
    rw [Real.norm_eq_abs, abs_mul, abs_pow, ← Real.norm_eq_abs]
    have hm1' : p.1 ∈ Icc (-1 : ℝ) 1 :=
      mem_Icc.2 ⟨by linarith [(mem_Ioo.1 hm1).1], (mem_Ioo.1 hm1).2.le⟩
    have hm2' : p.2 ∈ Icc (-1 : ℝ) 1 :=
      mem_Icc.2 ⟨by linarith [(mem_Ioo.1 hm2).1], (mem_Ioo.1 hm2).2.le⟩
    exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) h1 2)
      (hM p.1 hm1' p.2 hm2') (abs_nonneg _) (sq_nonneg _)
  have hsq2_int : Integrable (fun p : ℝ × ℝ ↦ (a : ℝ → ℝ) p.2 ^ 2 * gramKernelMinus p.1 p.2)
      (μ₀.prod μ₀) := by
    have haes : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ (a : ℝ → ℝ) p.2 ^ 2 * gramKernelMinus p.1 p.2)
        (μ₀.prod μ₀) :=
      (((Lp.aestronglyMeasurable a).comp_quasiMeasurePreserving
        MeasureTheory.Measure.quasiMeasurePreserving_snd).pow 2).mul
        gramKernelMinus_continuous.aestronglyMeasurable
    refine Integrable.mono' (g := fun _ ↦ ‖a‖ ^ 2 * M) (integrable_const _) haes ?_
    have hf2 : ∀ᵐ p : ℝ × ℝ ∂(μ₀.prod μ₀), ‖(a : ℝ → ℝ) p.2‖ ≤ ‖a‖ :=
      MeasureTheory.Measure.quasiMeasurePreserving_snd.ae (ae_norm_coeFn_le_norm_top a)
    have hmem1 : ∀ᵐ p : ℝ × ℝ ∂(μ₀.prod μ₀), p.1 ∈ Ioo (0 : ℝ) 1 :=
      MeasureTheory.Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioo)
    have hmem2 : ∀ᵐ p : ℝ × ℝ ∂(μ₀.prod μ₀), p.2 ∈ Ioo (0 : ℝ) 1 :=
      MeasureTheory.Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioo)
    filter_upwards [hf2, hmem1, hmem2] with p h2 hm1 hm2
    rw [Real.norm_eq_abs, abs_mul, abs_pow, ← Real.norm_eq_abs]
    have hm1' : p.1 ∈ Icc (-1 : ℝ) 1 :=
      mem_Icc.2 ⟨by linarith [(mem_Ioo.1 hm1).1], (mem_Ioo.1 hm1).2.le⟩
    have hm2' : p.2 ∈ Icc (-1 : ℝ) 1 :=
      mem_Icc.2 ⟨by linarith [(mem_Ioo.1 hm2).1], (mem_Ioo.1 hm2).2.le⟩
    exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) h2 2)
      (hM p.1 hm1' p.2 hm2') (abs_nonneg _) (sq_nonneg _)
  have hu_sq : ‖u‖ ^ 2 = 2 * ∫ x in Ioo (0 : ℝ) 1, ∫ y in Ioo (0 : ℝ) 1,
      (a : ℝ → ℝ) x * (a : ℝ → ℝ) y * gramKernelMinus x y := by
    rw [← real_inner_self_eq_norm_sq]
    have hcomm1 := (innerSL ℝ u).integral_comp_comm (integrableOn_smul_diff_projRampR a)
    have hu_eq : ⟪u, u⟫_ℝ = ∫ x in Ioo (0 : ℝ) 1,
        (innerSL ℝ u) ((a : ℝ → ℝ) x • (projRampR x - projRampR (-x))) :=
      hcomm1.symm
    rw [hu_eq, ← MeasureTheory.integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only
    rw [innerSL_apply_apply, inner_smul_right, real_inner_comm (projRampR x - projRampR (-x)) u]
    have hcomm2 := (innerSL ℝ (projRampR x - projRampR (-x))).integral_comp_comm
      (integrableOn_smul_diff_projRampR a)
    have hrx_eq : ⟪projRampR x - projRampR (-x), u⟫_ℝ = ∫ y in Ioo (0 : ℝ) 1,
        (innerSL ℝ (projRampR x - projRampR (-x)))
          ((a : ℝ → ℝ) y • (projRampR y - projRampR (-y))) :=
      hcomm2.symm
    rw [hrx_eq, ← MeasureTheory.integral_const_mul, ← MeasureTheory.integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    dsimp only
    rw [innerSL_apply_apply, inner_smul_right, gramKernelMinus_eq_half_inner_diff x y]
    ring
  have hdiag1 : ∫ x in Ioo (0 : ℝ) 1, ∫ y in Ioo (0 : ℝ) 1,
      (a : ℝ → ℝ) x ^ 2 * gramKernelMinus x y =
      ∫ x in Ioo (0 : ℝ) 1, kappaMinus x * (a : ℝ → ℝ) x ^ 2 := by
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only
    rw [MeasureTheory.integral_const_mul, kappaMinus_apply]
    ring
  have hdiag2 : ∫ x in Ioo (0 : ℝ) 1, ∫ y in Ioo (0 : ℝ) 1,
      (a : ℝ → ℝ) y ^ 2 * gramKernelMinus x y =
      ∫ x in Ioo (0 : ℝ) 1, kappaMinus x * (a : ℝ → ℝ) x ^ 2 := by
    rw [MeasureTheory.integral_integral_swap hsq2_int]
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    dsimp only
    have hsymm : ∫ x in Ioo (0 : ℝ) 1, (a : ℝ → ℝ) y ^ 2 * gramKernelMinus x y =
        ∫ x in Ioo (0 : ℝ) 1, (a : ℝ → ℝ) y ^ 2 * gramKernelMinus y x :=
      integral_congr_ae (ae_of_all _ fun x ↦ by dsimp only; rw [gramKernelMinus_symm x y])
    rw [hsymm, MeasureTheory.integral_const_mul, kappaMinus_apply]
    ring
  have hexp : ∫ x in Ioo (0 : ℝ) 1, ∫ y in Ioo (0 : ℝ) 1,
      ((a : ℝ → ℝ) x - (a : ℝ → ℝ) y) ^ 2 * gramKernelMinus x y =
      (∫ x in Ioo (0 : ℝ) 1, ∫ y in Ioo (0 : ℝ) 1, (a : ℝ → ℝ) x ^ 2 * gramKernelMinus x y) +
      (∫ x in Ioo (0 : ℝ) 1, ∫ y in Ioo (0 : ℝ) 1, (a : ℝ → ℝ) y ^ 2 * gramKernelMinus x y) -
      2 * ∫ x in Ioo (0 : ℝ) 1, ∫ y in Ioo (0 : ℝ) 1,
        (a : ℝ → ℝ) x * (a : ℝ → ℝ) y * gramKernelMinus x y := by
    have hsub_int : Integrable
        (fun p : ℝ × ℝ ↦ (a : ℝ → ℝ) p.1 ^ 2 * gramKernelMinus p.1 p.2 +
          (a : ℝ → ℝ) p.2 ^ 2 * gramKernelMinus p.1 p.2 -
          2 * ((a : ℝ → ℝ) p.1 * (a : ℝ → ℝ) p.2 * gramKernelMinus p.1 p.2))
        (μ₀.prod μ₀) :=
      (hsq1_int.add hsq2_int).sub (hprod_int.const_mul 2)
    have h1 := MeasureTheory.integral_prod
      (fun p : ℝ × ℝ ↦ ((a : ℝ → ℝ) p.1 - (a : ℝ → ℝ) p.2) ^ 2 * gramKernelMinus p.1 p.2)
      (hsub_int.congr (ae_of_all _ fun p ↦ by ring))
    have h2 := MeasureTheory.integral_prod
      (fun p : ℝ × ℝ ↦ (a : ℝ → ℝ) p.1 ^ 2 * gramKernelMinus p.1 p.2) hsq1_int
    have h3 := MeasureTheory.integral_prod
      (fun p : ℝ × ℝ ↦ (a : ℝ → ℝ) p.2 ^ 2 * gramKernelMinus p.1 p.2) hsq2_int
    have h4 := MeasureTheory.integral_prod
      (fun p : ℝ × ℝ ↦ (a : ℝ → ℝ) p.1 * (a : ℝ → ℝ) p.2 * gramKernelMinus p.1 p.2) hprod_int
    calc ∫ x in Ioo (0 : ℝ) 1, ∫ y in Ioo (0 : ℝ) 1,
            ((a : ℝ → ℝ) x - (a : ℝ → ℝ) y) ^ 2 * gramKernelMinus x y
        = ∫ p : ℝ × ℝ, ((a : ℝ → ℝ) p.1 - (a : ℝ → ℝ) p.2) ^ 2 *
            gramKernelMinus p.1 p.2 ∂(μ₀.prod μ₀) := h1.symm
      _ = ∫ p : ℝ × ℝ, ((a : ℝ → ℝ) p.1 ^ 2 * gramKernelMinus p.1 p.2 +
            (a : ℝ → ℝ) p.2 ^ 2 * gramKernelMinus p.1 p.2 -
            2 * ((a : ℝ → ℝ) p.1 * (a : ℝ → ℝ) p.2 * gramKernelMinus p.1 p.2))
            ∂(μ₀.prod μ₀) :=
          MeasureTheory.integral_congr_ae (ae_of_all _ fun p ↦ by ring)
      _ = (∫ p : ℝ × ℝ, (a : ℝ → ℝ) p.1 ^ 2 * gramKernelMinus p.1 p.2 ∂(μ₀.prod μ₀) +
            ∫ p : ℝ × ℝ, (a : ℝ → ℝ) p.2 ^ 2 * gramKernelMinus p.1 p.2 ∂(μ₀.prod μ₀)) -
            2 * ∫ p : ℝ × ℝ, (a : ℝ → ℝ) p.1 * (a : ℝ → ℝ) p.2 * gramKernelMinus p.1 p.2
              ∂(μ₀.prod μ₀) := by
          rw [MeasureTheory.integral_sub
              (f := fun p : ℝ × ℝ ↦ (a : ℝ → ℝ) p.1 ^ 2 * gramKernelMinus p.1 p.2 +
                (a : ℝ → ℝ) p.2 ^ 2 * gramKernelMinus p.1 p.2)
              (g := fun p : ℝ × ℝ ↦
                2 * ((a : ℝ → ℝ) p.1 * (a : ℝ → ℝ) p.2 * gramKernelMinus p.1 p.2))
              (hsq1_int.add hsq2_int) (hprod_int.const_mul 2),
            MeasureTheory.integral_add
              (f := fun p : ℝ × ℝ ↦ (a : ℝ → ℝ) p.1 ^ 2 * gramKernelMinus p.1 p.2)
              (g := fun p : ℝ × ℝ ↦ (a : ℝ → ℝ) p.2 ^ 2 * gramKernelMinus p.1 p.2)
              hsq1_int hsq2_int,
            MeasureTheory.integral_const_mul]
      _ = (∫ x in Ioo (0 : ℝ) 1, ∫ y in Ioo (0 : ℝ) 1, (a : ℝ → ℝ) x ^ 2 * gramKernelMinus x y) +
            (∫ x in Ioo (0 : ℝ) 1, ∫ y in Ioo (0 : ℝ) 1, (a : ℝ → ℝ) y ^ 2 * gramKernelMinus x y) -
            2 * ∫ x in Ioo (0 : ℝ) 1, ∫ y in Ioo (0 : ℝ) 1,
              (a : ℝ → ℝ) x * (a : ℝ → ℝ) y * gramKernelMinus x y := by
          rw [h2, h3, h4]
  rw [hu_sq, hexp, hdiag1, hdiag2]
  ring

/-- Lemma 2.6 (`\label{lem:odd-estimate}`, inequality): for every `a \in L^\infty(0, 1)`,
`\|\int_0^1 a(x) (r_x - r_{-x})\,dx\|_{L^2(-1, 1)}^2 \le 2 \int_0^1 \kappa_-(x) a(x)^2\,dx`. -/
theorem odd_component_norm_sq_le (a : Lp ℝ ∞ (volume.restrict (Ioo (0 : ℝ) 1))) :
    ‖∫ x in Ioo (0 : ℝ) 1, (a : ℝ → ℝ) x • (projRampR x - projRampR (-x))‖ ^ 2 ≤
      2 * ∫ x in Ioo (0 : ℝ) 1, kappaMinus x * (a : ℝ → ℝ) x ^ 2 := by
  have hid := odd_component_norm_sq_identity a
  have hnonneg : 0 ≤ ∫ x in Ioo (0 : ℝ) 1, ∫ y in Ioo (0 : ℝ) 1,
      ((a : ℝ → ℝ) x - (a : ℝ → ℝ) y) ^ 2 * gramKernelMinus x y := by
    refine integral_nonneg_of_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    refine integral_nonneg_of_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
    have hk := gramKernelMinus_pos (mem_Ioo.1 hx).1 (mem_Ioo.1 hx).2
      (mem_Ioo.1 hy).1 (mem_Ioo.1 hy).2
    positivity
  linarith

/-- Lemma 2.6 (`\label{lem:odd-estimate}`, equality case): equality holds in
`odd_component_norm_sq_le` if and only if `a` is constant almost everywhere on `(0, 1)`. -/
theorem odd_component_norm_sq_eq_iff (a : Lp ℝ ∞ (volume.restrict (Ioo (0 : ℝ) 1))) :
    ‖∫ x in Ioo (0 : ℝ) 1, (a : ℝ → ℝ) x • (projRampR x - projRampR (-x))‖ ^ 2 =
      2 * ∫ x in Ioo (0 : ℝ) 1, kappaMinus x * (a : ℝ → ℝ) x ^ 2 ↔
    ∃ c : ℝ, (a : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] fun _ ↦ c := by
  let μ₀ := volume.restrict (Ioo (0 : ℝ) 1)
  constructor
  · intro heq
    have hid := odd_component_norm_sq_identity a
    have hzero : ∫ x in Ioo (0 : ℝ) 1, ∫ y in Ioo (0 : ℝ) 1,
        ((a : ℝ → ℝ) x - (a : ℝ → ℝ) y) ^ 2 * gramKernelMinus x y = 0 := by linarith
    obtain ⟨M, hM0, hM⟩ := gramKernelMinus_bound
    have hdiff_int : Integrable
        (fun p : ℝ × ℝ ↦ ((a : ℝ → ℝ) p.1 - (a : ℝ → ℝ) p.2) ^ 2 * gramKernelMinus p.1 p.2)
        (μ₀.prod μ₀) := by
      have haes : AEStronglyMeasurable
          (fun p : ℝ × ℝ ↦ ((a : ℝ → ℝ) p.1 - (a : ℝ → ℝ) p.2) ^ 2 * gramKernelMinus p.1 p.2)
          (μ₀.prod μ₀) :=
        ((((Lp.aestronglyMeasurable a).comp_quasiMeasurePreserving
          MeasureTheory.Measure.quasiMeasurePreserving_fst).sub
          ((Lp.aestronglyMeasurable a).comp_quasiMeasurePreserving
            MeasureTheory.Measure.quasiMeasurePreserving_snd)).pow 2).mul
          gramKernelMinus_continuous.aestronglyMeasurable
      refine Integrable.mono' (g := fun _ ↦ (2 * ‖a‖) ^ 2 * M) (integrable_const _) haes ?_
      have hf1 : ∀ᵐ p : ℝ × ℝ ∂(μ₀.prod μ₀), ‖(a : ℝ → ℝ) p.1‖ ≤ ‖a‖ :=
        MeasureTheory.Measure.quasiMeasurePreserving_fst.ae (ae_norm_coeFn_le_norm_top a)
      have hf2 : ∀ᵐ p : ℝ × ℝ ∂(μ₀.prod μ₀), ‖(a : ℝ → ℝ) p.2‖ ≤ ‖a‖ :=
        MeasureTheory.Measure.quasiMeasurePreserving_snd.ae (ae_norm_coeFn_le_norm_top a)
      have hmem1 : ∀ᵐ p : ℝ × ℝ ∂(μ₀.prod μ₀), p.1 ∈ Ioo (0 : ℝ) 1 :=
        MeasureTheory.Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioo)
      have hmem2 : ∀ᵐ p : ℝ × ℝ ∂(μ₀.prod μ₀), p.2 ∈ Ioo (0 : ℝ) 1 :=
        MeasureTheory.Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioo)
      filter_upwards [hf1, hf2, hmem1, hmem2] with p h1 h2 hm1 hm2
      rw [Real.norm_eq_abs, abs_mul, abs_pow]
      have hab : |(a : ℝ → ℝ) p.1 - (a : ℝ → ℝ) p.2| ≤ 2 * ‖a‖ := by
        calc |(a : ℝ → ℝ) p.1 - (a : ℝ → ℝ) p.2|
            ≤ |(a : ℝ → ℝ) p.1| + |(a : ℝ → ℝ) p.2| := abs_sub _ _
          _ ≤ ‖a‖ + ‖a‖ := add_le_add h1 h2
          _ = 2 * ‖a‖ := by ring
      have hm1' : p.1 ∈ Icc (-1 : ℝ) 1 :=
        mem_Icc.2 ⟨by linarith [(mem_Ioo.1 hm1).1], (mem_Ioo.1 hm1).2.le⟩
      have hm2' : p.2 ∈ Icc (-1 : ℝ) 1 :=
        mem_Icc.2 ⟨by linarith [(mem_Ioo.1 hm2).1], (mem_Ioo.1 hm2).2.le⟩
      exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hab 2)
        (hM p.1 hm1' p.2 hm2') (abs_nonneg _) (sq_nonneg _)
    have hprod_zero : ∫ p : ℝ × ℝ,
        ((a : ℝ → ℝ) p.1 - (a : ℝ → ℝ) p.2) ^ 2 * gramKernelMinus p.1 p.2 ∂(μ₀.prod μ₀) = 0 := by
      rw [MeasureTheory.integral_prod _ hdiff_int]
      exact hzero
    have hae_nonneg : ∀ᵐ p : ℝ × ℝ ∂(μ₀.prod μ₀),
        0 ≤ ((a : ℝ → ℝ) p.1 - (a : ℝ → ℝ) p.2) ^ 2 * gramKernelMinus p.1 p.2 := by
      have hmem1 : ∀ᵐ p : ℝ × ℝ ∂(μ₀.prod μ₀), p.1 ∈ Ioo (0 : ℝ) 1 :=
        MeasureTheory.Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioo)
      have hmem2 : ∀ᵐ p : ℝ × ℝ ∂(μ₀.prod μ₀), p.2 ∈ Ioo (0 : ℝ) 1 :=
        MeasureTheory.Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioo)
      filter_upwards [hmem1, hmem2] with p hm1 hm2
      have hk := gramKernelMinus_pos (mem_Ioo.1 hm1).1 (mem_Ioo.1 hm1).2
        (mem_Ioo.1 hm2).1 (mem_Ioo.1 hm2).2
      positivity
    have hae_zero :=
      (MeasureTheory.integral_eq_zero_iff_of_nonneg_ae hae_nonneg hdiff_int).1 hprod_zero
    have hmem1 : ∀ᵐ p : ℝ × ℝ ∂(μ₀.prod μ₀), p.1 ∈ Ioo (0 : ℝ) 1 :=
      MeasureTheory.Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioo)
    have hmem2 : ∀ᵐ p : ℝ × ℝ ∂(μ₀.prod μ₀), p.2 ∈ Ioo (0 : ℝ) 1 :=
      MeasureTheory.Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioo)
    have hae_eq : ∀ᵐ p : ℝ × ℝ ∂(μ₀.prod μ₀), (a : ℝ → ℝ) p.1 = (a : ℝ → ℝ) p.2 := by
      filter_upwards [hae_zero, hmem1, hmem2] with p hp hm1 hm2
      have hk := gramKernelMinus_pos (mem_Ioo.1 hm1).1 (mem_Ioo.1 hm1).2
        (mem_Ioo.1 hm2).1 (mem_Ioo.1 hm2).2
      have hsq0 : ((a : ℝ → ℝ) p.1 - (a : ℝ → ℝ) p.2) ^ 2 = 0 :=
        (mul_eq_zero.1 hp).resolve_right hk.ne'
      linarith [sq_eq_zero_iff.1 hsq0]
    have hcurry := MeasureTheory.Measure.ae_ae_of_ae_prod hae_eq
    have hne : NeBot (ae μ₀) := ae_neBot.2 (by simp [μ₀])
    obtain ⟨x₀, hx₀⟩ := hcurry.exists
    refine ⟨(a : ℝ → ℝ) x₀, ?_⟩
    filter_upwards [hx₀] with y hy
    exact hy.symm
  · rintro ⟨c, hc⟩
    have hid := odd_component_norm_sq_identity a
    have hzero : ∫ x in Ioo (0 : ℝ) 1, ∫ y in Ioo (0 : ℝ) 1,
        ((a : ℝ → ℝ) x - (a : ℝ → ℝ) y) ^ 2 * gramKernelMinus x y = 0 := by
      have hout : (fun x ↦ ∫ y in Ioo (0 : ℝ) 1,
          ((a : ℝ → ℝ) x - (a : ℝ → ℝ) y) ^ 2 * gramKernelMinus x y) =ᵐ[μ₀] fun _ ↦ 0 := by
        filter_upwards [hc] with x hx
        have hin : (fun y ↦ ((a : ℝ → ℝ) x - (a : ℝ → ℝ) y) ^ 2 * gramKernelMinus x y) =ᵐ[μ₀]
            fun _ ↦ 0 := by
          filter_upwards [hc] with y hy
          rw [hx, hy]
          ring
        rw [integral_congr_ae hin, MeasureTheory.integral_zero]
      rw [integral_congr_ae hout, MeasureTheory.integral_zero]
    linarith

/-! ### Weight function `W`, polynomials `R_-`, `R_+`, Bernstein basis, and ratio `\rho` -/

/-- Cumulative measure weight `W(x) = \int_0^x \kappa_-(s)\,ds = x^2(8x^3 - 15x^2 + 10)/960`
(`\eqref{eq:W}`). -/
@[expose] def weightW (x : ℝ) : ℝ :=
  x ^ 2 * (8 * x ^ 3 - 15 * x ^ 2 + 10) / 960

/-- Auxiliary polynomial `R_-(x)` controlling `\frac{1}{8} - \rho(x)^2 W(x)` on `(0, 1/2]`
(`\eqref{eq:diff}`). -/
@[expose] def polyRMinus (x : ℝ) : ℝ :=
  40 * x ^ 6 + 45 * x ^ 5 - 145 * x ^ 4 - 180 * x ^ 3 + 308 * x ^ 2 + 101 * x - 105

/-- Auxiliary polynomial `R_+(x)` controlling `\frac{1}{8} - \rho(x)^2 (W(1) - W(x))` on `[1/2, 1)`
(`\eqref{eq:diff2}`). -/
@[expose] def polyRPlus (x : ℝ) : ℝ :=
  120 * x ^ 9 + 255 * x ^ 8 - 180 * x ^ 7 - 720 * x ^ 6 + 204 * x ^ 5 +
    382 * x ^ 4 - 68 * x ^ 3 - 98 * x ^ 2 + 12 * x + 3

/-- Bernstein basis polynomial `B_{i, j}(s) = \binom{j}{i} s^i (1 - s)^{j - i}`. -/
@[expose] def bernsteinBasis (j i : ℕ) (s : ℝ) : ℝ :=
  (Nat.choose j i : ℝ) * s ^ i * (1 - s) ^ (j - i)

/-- Ratio `\rho(x) = \kappa_+(x) / \kappa_-(x)` on `(0, 1)`. -/
@[expose] def rhoFn (x : ℝ) : ℝ :=
  kappaPlus x / kappaMinus x

theorem weightW_apply (x : ℝ) :
    weightW x = x ^ 2 * (8 * x ^ 3 - 15 * x ^ 2 + 10) / 960 := rfl

theorem rhoFn_apply (x : ℝ) : rhoFn x = kappaPlus x / kappaMinus x := rfl

theorem weightW_zero : weightW 0 = 0 := by unfold weightW; norm_num

theorem weightW_one : weightW 1 = 1 / 320 := by unfold weightW; norm_num

theorem weightW_half : weightW (1 / 2) = 29 / 15360 := by unfold weightW; norm_num

theorem hasDerivAt_weightW (x : ℝ) :
    HasDerivAt weightW (x * (1 - x) ^ 2 * (2 * x + 1) / 48) x := by
  have heq : weightW = fun s : ℝ ↦ (8 * s ^ 5 - 15 * s ^ 4 + 10 * s ^ 2) / 960 := by
    ext s; unfold weightW; ring
  rw [heq]
  refine (((((hasDerivAt_pow 5 x).const_mul 8).sub
    ((hasDerivAt_pow 4 x).const_mul 15)).add
    ((hasDerivAt_pow 2 x).const_mul 10)).div_const 960).congr_deriv ?_
  norm_num
  ring

theorem weightW_strictMono : StrictMonoOn weightW (Icc (0 : ℝ) 1) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc (0 : ℝ) 1)
    (by unfold weightW; fun_prop) fun x hx ↦ ?_
  rw [interior_Icc] at hx
  rw [(hasDerivAt_weightW x).deriv]
  have hx0 : 0 < x := (mem_Ioo.1 hx).1
  have hx1 : 0 < 1 - x := by linarith [(mem_Ioo.1 hx).2]
  positivity

theorem integral_kappaMinus_Ioo {a b : ℝ} (ha0 : 0 ≤ a) (hab : a ≤ b) (hb1 : b ≤ 1) :
    ∫ s in Ioo a b, kappaMinus s = weightW b - weightW a := by
  have hae : kappaMinus =ᵐ[volume.restrict (uIoc a b)]
      fun s ↦ s * (1 - s) ^ 2 * (2 * s + 1) / 48 := by
    rw [uIoc_of_le hab]
    have hne1 : ∀ᵐ s ∂volume.restrict (Ioc a b), s ≠ (1 : ℝ) := ae_iff.2 (by simp)
    filter_upwards [ae_restrict_mem measurableSet_Ioc, hne1] with s hs hsne
    exact kappaMinus_eq (lt_of_le_of_lt ha0 (mem_Ioc.1 hs).1)
      (lt_of_le_of_ne ((mem_Ioc.1 hs).2.trans hb1) hsne)
  rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo (μ := volume),
    ← intervalIntegral.integral_of_le hab,
    intervalIntegral.integral_congr_ae ((ae_restrict_iff' measurableSet_uIoc).1 hae),
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hasDerivAt_weightW s)
      (by apply Continuous.intervalIntegrable; fun_prop)]

theorem polyRMinus_bernstein (s : ℝ) :
    -polyRMinus (s / 2) =
      105 * bernsteinBasis 6 0 s + (1159 / 12) * bernsteinBasis 6 1 s +
      (2491 / 30) * bernsteinBasis 6 2 s + (2619 / 40) * bernsteinBasis 6 3 s +
      (3651 / 80) * bernsteinBasis 6 4 s + (4919 / 192) * bernsteinBasis 6 5 s +
      (225 / 32) * bernsteinBasis 6 6 s := by
  unfold polyRMinus bernsteinBasis
  simp only [Nat.choose]
  norm_num
  ring

theorem polyRPlus_bernstein (s : ℝ) :
    -polyRPlus ((1 + s) / 2) =
      (1325 / 256) * bernsteinBasis 9 0 s + (4691 / 768) * bernsteinBasis 9 1 s +
      (8269 / 1152) * bernsteinBasis 9 2 s + (6019 / 672) * bernsteinBasis 9 3 s +
      (1577 / 126) * bernsteinBasis 9 4 s + (2453 / 126) * bernsteinBasis 9 5 s +
      (1775 / 56) * bernsteinBasis 9 6 s + (3625 / 72) * bernsteinBasis 9 7 s +
      (220 / 3) * bernsteinBasis 9 8 s + 90 * bernsteinBasis 9 9 s := by
  unfold polyRPlus bernsteinBasis
  simp only [Nat.choose]
  norm_num
  ring

private lemma bernsteinBasis_nonneg {j i : ℕ} {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    0 ≤ bernsteinBasis j i s := by
  unfold bernsteinBasis
  have h1 : 0 ≤ 1 - s := by linarith
  positivity

theorem polyRMinus_neg {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    polyRMinus x < 0 := by
  set s := 2 * x
  have hs0 : 0 ≤ s := by linarith
  have hs1 : s ≤ 1 := by linarith
  have hxs : x = s / 2 := by dsimp only [s]; ring
  rw [hxs]
  have hb := polyRMinus_bernstein s
  have h0 : 0 ≤ bernsteinBasis 6 0 s := bernsteinBasis_nonneg hs0 hs1
  have h1 : 0 ≤ bernsteinBasis 6 1 s := bernsteinBasis_nonneg hs0 hs1
  have h2 : 0 ≤ bernsteinBasis 6 2 s := bernsteinBasis_nonneg hs0 hs1
  have h3 : 0 ≤ bernsteinBasis 6 3 s := bernsteinBasis_nonneg hs0 hs1
  have h4 : 0 ≤ bernsteinBasis 6 4 s := bernsteinBasis_nonneg hs0 hs1
  have h5 : 0 ≤ bernsteinBasis 6 5 s := bernsteinBasis_nonneg hs0 hs1
  have h6 : 0 ≤ bernsteinBasis 6 6 s := bernsteinBasis_nonneg hs0 hs1
  have hstrict : 0 < bernsteinBasis 6 0 s + bernsteinBasis 6 6 s := by
    unfold bernsteinBasis
    norm_num
    by_cases hs : s = 0
    · rw [hs]; norm_num
    · have hsp : 0 < s := lt_of_le_of_ne hs0 (Ne.symm hs)
      have h1s : 0 ≤ (1 - s) ^ 6 := by positivity
      have hs6 : 0 < s ^ 6 := by positivity
      linarith
  linarith

theorem polyRPlus_neg {x : ℝ} (hx0 : 1 / 2 ≤ x) (hx1 : x ≤ 1) :
    polyRPlus x < 0 := by
  set s := 2 * x - 1
  have hs0 : 0 ≤ s := by linarith
  have hs1 : s ≤ 1 := by linarith
  have hxs : x = (1 + s) / 2 := by dsimp only [s]; ring
  rw [hxs]
  have hb := polyRPlus_bernstein s
  have h0 : 0 ≤ bernsteinBasis 9 0 s := bernsteinBasis_nonneg hs0 hs1
  have h1 : 0 ≤ bernsteinBasis 9 1 s := bernsteinBasis_nonneg hs0 hs1
  have h2 : 0 ≤ bernsteinBasis 9 2 s := bernsteinBasis_nonneg hs0 hs1
  have h3 : 0 ≤ bernsteinBasis 9 3 s := bernsteinBasis_nonneg hs0 hs1
  have h4 : 0 ≤ bernsteinBasis 9 4 s := bernsteinBasis_nonneg hs0 hs1
  have h5 : 0 ≤ bernsteinBasis 9 5 s := bernsteinBasis_nonneg hs0 hs1
  have h6 : 0 ≤ bernsteinBasis 9 6 s := bernsteinBasis_nonneg hs0 hs1
  have h7 : 0 ≤ bernsteinBasis 9 7 s := bernsteinBasis_nonneg hs0 hs1
  have h8 : 0 ≤ bernsteinBasis 9 8 s := bernsteinBasis_nonneg hs0 hs1
  have h9 : 0 ≤ bernsteinBasis 9 9 s := bernsteinBasis_nonneg hs0 hs1
  have hstrict : 0 < bernsteinBasis 9 0 s + bernsteinBasis 9 9 s := by
    unfold bernsteinBasis
    norm_num
    by_cases hs : s = 0
    · rw [hs]; norm_num
    · have hsp : 0 < s := lt_of_le_of_ne hs0 (Ne.symm hs)
      have h1s : 0 ≤ (1 - s) ^ 9 := by positivity
      have hs9 : 0 < s ^ 9 := by positivity
      linarith
  linarith

theorem rhoFn_sq_eq {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    rhoFn x ^ 2 = 12 * polyP x / (x ^ 2 * (1 - x) * (2 * x + 1) ^ 2) := by
  unfold rhoFn
  rw [div_pow, kappaPlus_sq_eq hx0 hx1, kappaMinus_eq hx0 hx1]
  have hxne : x ≠ 0 := hx0.ne'
  have h1xne : 1 - x ≠ 0 := by linarith
  have h2xne : 2 * x + 1 ≠ 0 := by linarith
  field_simp
  ring

theorem rhoFn_sq_mul_weightW_lt {x : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1 / 2) :
    rhoFn x ^ 2 * weightW x < 1 / 8 := by
  rw [rhoFn_sq_eq hx0 (by linarith)]
  have hxne : x ≠ 0 := hx0.ne'
  have h1xne : 1 - x ≠ 0 := by linarith
  have h2xne : 2 * x + 1 ≠ 0 := by linarith
  have hid : 1 / 8 - (12 * polyP x / (x ^ 2 * (1 - x) * (2 * x + 1) ^ 2)) * weightW x =
      3 * x ^ 2 * (-polyRMinus x) / (80 * (1 - x) * (2 * x + 1) ^ 2) := by
    rw [polyP_apply, weightW_apply]; unfold polyRMinus
    field_simp
    ring
  have hR := polyRMinus_neg hx0.le hx1
  have hnum : 0 < 3 * x ^ 2 * (-polyRMinus x) := by
    have hx2 : 0 < 3 * x ^ 2 := by positivity
    have hnegR : 0 < -polyRMinus x := by linarith
    positivity
  have hden : 0 < 80 * (1 - x) * (2 * x + 1) ^ 2 := by
    have h1 : 0 < 1 - x := by linarith
    positivity
  have hpos : 0 < 3 * x ^ 2 * (-polyRMinus x) / (80 * (1 - x) * (2 * x + 1) ^ 2) :=
    div_pos hnum hden
  linarith

theorem rhoFn_sq_mul_weightW_compl_lt {x : ℝ} (hx0 : 1 / 2 ≤ x) (hx1 : x < 1) :
    rhoFn x ^ 2 * (weightW 1 - weightW x) < 1 / 8 := by
  rw [rhoFn_sq_eq (by linarith) hx1]
  have hxne : x ≠ 0 := by linarith
  have h1xne : 1 - x ≠ 0 := by linarith
  have h2xne : 2 * x + 1 ≠ 0 := by linarith
  have hid : 1 / 8 - (12 * polyP x / (x ^ 2 * (1 - x) * (2 * x + 1) ^ 2)) *
      (weightW 1 - weightW x) =
      -polyRPlus x / (80 * x ^ 2 * (2 * x + 1) ^ 2) := by
    rw [polyP_apply, weightW_one, weightW_apply]; unfold polyRPlus
    field_simp
    ring
  have hR := polyRPlus_neg hx0 hx1.le
  have hnum : 0 < -polyRPlus x := by linarith
  have hden : 0 < 80 * x ^ 2 * (2 * x + 1) ^ 2 := by positivity
  have hpos : 0 < -polyRPlus x / (80 * x ^ 2 * (2 * x + 1) ^ 2) := div_pos hnum hden
  linarith

end Papers.arxiv_2609_34516

end
