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

public import Papers.arxiv_2609_34516.Primitives

import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import TauCeti.Analysis.Sobolev.WeakDeriv.Interval

/-!
# Affine Rescaling Equivalence Between `\lambda_3(3, 1, 2, 1)` and `C_*`

This module proves Lemma 2.2(iii)--(iv): the affine rescaling operator
`T : \mathring W_2^3(0, 1) \to X` is a linear bijection satisfying the norm rescaling identity
`\eqref{eq:rescaling}`, whence `\lambda_3(3, 1, 2, 1) = C_* / (4\sqrt{2})` and `u` is extremal for
`\lambda_3(3, 1, 2, 1)` iff `Tu` is extremal for `C_*`.

## Main declarations

* `Papers.arxiv_2609_34516.rescaleOpT_bijective`: `Function.Bijective rescaleOpT`
  (`\label{lem:reduction}`(iii)).
* `Papers.arxiv_2609_34516.rescaleOpT_norm_ratio`: `\eqref{eq:rescaling}`.
* `Papers.arxiv_2609_34516.lambda3_3_1_2_1_eq_of_CStar`:
  `\lambda_3(3, 1, 2, 1) = C_* / (4\sqrt{2})` (`\label{lem:reduction}`(iv)).
* `Papers.arxiv_2609_34516.isExtremalLambda3_3_1_2_1_iff_isExtremalCStar`: equivalence of
  extremals under `T` (`\label{lem:reduction}`(iv)).

## Source correspondence

* `article.tex` (`arXiv:2609.34516v1`):
  * `\label{lem:reduction}` (parts (iii)--(iv)) and `\eqref{eq:rescaling}`: `rescaleOpT_bijective`,
    `rescaleOpT_norm_ratio`, `lambda3_3_1_2_1_eq_of_CStar`,
    `isExtremalLambda3_3_1_2_1_iff_isExtremalCStar`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Set TopologicalSpace intervalIntegral
open scoped ContDiff ENNReal InnerProductSpace Interval Pointwise Topology

namespace Papers.arxiv_2609_34516

local instance instIsFiniteMeasureSymmIooRescale :
    IsFiniteMeasure (volume.restrict (symmIoo : Set ℝ)) := ⟨by simp⟩

open TauCeti

local instance instIsFiniteMeasureIooRescale {a b : ℝ} :
    IsFiniteMeasure (volume.restrict (Ioo a b)) := ⟨by simp⟩

private lemma memLp_comp_two_mul_sub_one {f : ℝ → ℝ}
    (hf : MemLp f 2 (volume.restrict (Ioo (-1 : ℝ) 1))) :
    MemLp (fun x ↦ f (2 * x - 1)) 2 (volume.restrict (Ioo (0 : ℝ) 1)) := by
  let ψ : ℝ → ℝ := fun x ↦ 2 * x + (-1 : ℝ)
  have hψ : ∀ x : ℝ, 2 * x - 1 = ψ x := fun x ↦ sub_eq_add_neg (2 * x) 1
  have hpsi_eq : ψ = ((Homeomorph.mulRight₀ (2 : ℝ) (by norm_num)).trans
      (Homeomorph.addRight (-1 : ℝ))) := by
    ext x
    simp only [ψ, Homeomorph.trans_apply, Homeomorph.coe_mulRight₀, Homeomorph.coe_addRight]
    ring
  have hemb : MeasurableEmbedding ψ := by
    rw [hpsi_eq]
    exact Homeomorph.measurableEmbedding _
  have hmap : Measure.map ψ (volume.restrict (Ioo (0 : ℝ) 1)) =
      (2 : ℝ≥0∞)⁻¹ • volume.restrict (Ioo (-1 : ℝ) 1) := by
    have hpre : ψ ⁻¹' Ioo (-1 : ℝ) 1 = Ioo (0 : ℝ) 1 := by
      ext x
      simp only [ψ, mem_preimage, mem_Ioo]
      constructor <;> intro hx <;> constructor <;> linarith
    rw [← hpre, ← Measure.restrict_map hemb.measurable measurableSet_Ioo]
    have hvol : Measure.map ψ volume = (2 : ℝ≥0∞)⁻¹ • volume := by
      have hcomp : ψ = (fun y : ℝ ↦ y + (-1 : ℝ)) ∘ (fun x : ℝ ↦ (2 : ℝ) * x) := rfl
      have hmap_comp : Measure.map ψ volume =
          Measure.map (fun y : ℝ ↦ y + (-1 : ℝ))
            (Measure.map (fun x : ℝ ↦ (2 : ℝ) * x) volume) := by
        rw [hcomp]
        exact (Measure.map_map (measurable_add_const (-1 : ℝ))
          (measurable_const_mul (2 : ℝ))).symm
      rw [hmap_comp,
        Real.map_volume_mul_left (by norm_num : (2 : ℝ) ≠ 0), Measure.map_smul,
        (measurePreserving_add_right volume (-1 : ℝ)).map_eq,
        abs_of_pos (by norm_num : (0 : ℝ) < 2⁻¹),
        ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 2)]
      · norm_num
      · exact (measurable_add_const (-1 : ℝ)).aemeasurable
    rw [hvol, Measure.restrict_smul]
  have hf_map : MemLp f 2 (Measure.map ψ (volume.restrict (Ioo (0 : ℝ) 1))) := by
    rw [hmap]
    exact hf.smul_measure (by norm_num)
  have hres : MemLp (fun x ↦ f (ψ x)) 2 (volume.restrict (Ioo (0 : ℝ) 1)) :=
    hemb.memLp_map_measure_iff.1 hf_map
  simpa only [hψ] using hres

private lemma zeroBoundarySobolev01_eq_zero_of_deriv1_eq_zero
    {u : zeroBoundarySobolev01 3 2}
    (hv1 : ∀ x : Icc (0 : ℝ) 1,
      W1p.intervalRepresentativeL zero_lt_one (sobolevDerivW1pL 0 1 2 3 1 (by decide) u.1) x = 0) :
    u = 0 := by
  have h0_zero : W1p.intervalRepresentativeL zero_lt_one
      (sobolevDerivW1pL 0 1 2 3 0 (by decide) u.1) = 0 := by
    ext x
    rw [ContinuousMap.zero_apply]
    have hftc := W1p.integral_gradient_eq_intervalRepresentativeL_sub zero_lt_one
      (sobolevDerivW1pL 0 1 2 3 0 (by decide) u.1)
      ⟨0, left_mem_Icc.2 zero_le_one⟩ x
    have hu0 : W1p.intervalRepresentativeL zero_lt_one
        (sobolevDerivW1pL 0 1 2 3 0 (by decide) u.1) ⟨0, left_mem_Icc.2 zero_le_one⟩ = 0 := by
      have htr := u.2 0 (by decide)
      rw [W1p.intervalTraceL_apply] at htr
      exact congrArg Prod.fst htr
    have hgrad_ae : (W1p.gradient (sobolevDerivW1pL 0 1 2 3 0 (by decide) u.1) : ℝ → ℝ) =ᵐ[
        volume.restrict (Ioo (0 : ℝ) 1)] fun _ ↦ (0 : ℝ) := by
      have hgrad_eq : W1p.gradient (sobolevDerivW1pL 0 1 2 3 0 (by decide) u.1) =
          W1p.value (sobolevDerivW1pL 0 1 2 3 1 (by decide) u.1) := by
        rw [value_sobolevDerivW1pL, sobolevDerivW1pL_apply, iteratedDerivW1pL_zero,
          Wkp.firstOrderL_apply, Wkp.firstOrder_zero, sobolevDerivL_one_three,
          truncateWkpL_succ_apply 0 1 2 (by decide : 1 ≤ 2),
          truncateWkpL_succ_apply 0 1 2 (le_refl 1), truncateWkpL_refl,
          ContinuousLinearMap.id_apply]
      rw [hgrad_eq]
      filter_upwards [W1p.value_ae_eq_intervalRepresentativeL zero_lt_one
        (sobolevDerivW1pL 0 1 2 3 1 (by decide) u.1)] with s hs
      rw [hs, hv1]
    have hint0 : ∫ s in (0 : ℝ)..x.1,
        (W1p.gradient (sobolevDerivW1pL 0 1 2 3 0 (by decide) u.1) : ℝ → ℝ) s = 0 := by
      rw [intervalIntegral.integral_congr_ae ?_, intervalIntegral.integral_zero]
      have hae := (ae_restrict_iff' measurableSet_Ioo).1 hgrad_ae
      have hne1 : ∀ᵐ s ∂volume, s ≠ (1 : ℝ) := ae_iff.2 (by simp)
      filter_upwards [hae, hne1] with s hs hs1 hsI
      rw [uIoc_of_le (mem_Icc.1 x.2).1] at hsI
      have hs' := mem_Ioc.1 hsI
      exact hs ⟨hs'.1, lt_of_le_of_ne (hs'.2.trans (mem_Icc.1 x.2).2) hs1⟩
    rw [hint0, hu0, sub_zero] at hftc
    exact hftc.symm
  have hw1_zero : sobolevDerivW1pL 0 1 2 3 0 (by decide) u.1 = 0 :=
    W1p.intervalRepresentativeL_injective zero_lt_one (h0_zero.trans (map_zero _).symm)
  have hval_zero : Wkp.value 3 u.1 = Wkp.value 3 (0 : Wkp volume unitIoo 2 3) := by
    have hv := value_sobolevDerivW1pL 0 1 2 (by decide : 0 < 3) u.1
    rw [sobolevDerivL_zero] at hv
    rw [← hv, hw1_zero, ← W1p.valueL_apply, map_zero, ← Wkp.valueL_apply, map_zero]
  exact Subtype.ext (Wkp.ext 3 hval_zero)

private lemma norm_sobolevDeriv3_eq_zero_imp_eq_zero {u : zeroBoundarySobolev01 3 2}
    (h0 : ‖sobolevDerivL 0 1 2 3 3 le_rfl u.1‖ = 0) : u = 0 := by
  apply zeroBoundarySobolev01_eq_zero_of_deriv1_eq_zero
  have hv2_zero : ∀ x : Icc (0 : ℝ) 1,
      W1p.intervalRepresentativeL zero_lt_one
        (sobolevDerivW1pL 0 1 2 3 2 (by decide) u.1) x = 0 := by
    intro x
    have hftc := W1p.integral_gradient_eq_intervalRepresentativeL_sub zero_lt_one
      (sobolevDerivW1pL 0 1 2 3 2 (by decide) u.1) ⟨0, left_mem_Icc.2 zero_le_one⟩ x
    have hu2_0 : W1p.intervalRepresentativeL zero_lt_one
        (sobolevDerivW1pL 0 1 2 3 2 (by decide) u.1) ⟨0, left_mem_Icc.2 zero_le_one⟩ = 0 :=
      congrArg Prod.fst ((W1p.intervalTraceL_apply _ _).symm.trans (u.2 2 (by decide)))
    have h0_ae : (sobolevDerivL 0 1 2 3 3 le_rfl u.1 : ℝ → ℝ) =ᵐ[
        volume.restrict (Ioo (0 : ℝ) 1)] fun _ ↦ (0 : ℝ) := by
      rw [norm_eq_zero.1 h0]
      exact Lp.coeFn_zero ℝ 2 _
    have hgrad_ae : (W1p.gradient (sobolevDerivW1pL 0 1 2 3 2 (by decide) u.1) : ℝ → ℝ) =ᵐ[
        volume.restrict (Ioo (0 : ℝ) 1)] fun _ ↦ (0 : ℝ) := by
      rw [sobolevDerivW1pL_apply, gradient_iteratedDerivW1pL_succ 0 1 2 1 _]
      filter_upwards [h0_ae] with s hs
      exact hs
    have hint0 : ∫ s in (0 : ℝ)..x.1,
        (W1p.gradient (sobolevDerivW1pL 0 1 2 3 2 (by decide) u.1) : ℝ → ℝ) s = 0 := by
      rw [intervalIntegral.integral_congr_ae ?_, intervalIntegral.integral_zero]
      have hae := (ae_restrict_iff' measurableSet_Ioo).1 hgrad_ae
      have hne1 : ∀ᵐ s ∂volume, s ≠ (1 : ℝ) := ae_iff.2 (by simp)
      filter_upwards [hae, hne1] with s hs hs1 hsI
      rw [uIoc_of_le (mem_Icc.1 x.2).1] at hsI
      have hs' := mem_Ioc.1 hsI
      exact hs ⟨hs'.1, lt_of_le_of_ne (hs'.2.trans (mem_Icc.1 x.2).2) hs1⟩
    rw [hint0, hu2_0, sub_zero] at hftc
    exact hftc.symm
  intro x
  have hftc := W1p.integral_gradient_eq_intervalRepresentativeL_sub zero_lt_one
    (sobolevDerivW1pL 0 1 2 3 1 (by decide) u.1) ⟨0, left_mem_Icc.2 zero_le_one⟩ x
  have hu1_0 : W1p.intervalRepresentativeL zero_lt_one
      (sobolevDerivW1pL 0 1 2 3 1 (by decide) u.1) ⟨0, left_mem_Icc.2 zero_le_one⟩ = 0 :=
    congrArg Prod.fst ((W1p.intervalTraceL_apply _ _).symm.trans (u.2 1 (by decide)))
  have hgrad_ae : (W1p.gradient (sobolevDerivW1pL 0 1 2 3 1 (by decide) u.1) : ℝ → ℝ) =ᵐ[
      volume.restrict (Ioo (0 : ℝ) 1)] fun _ ↦ (0 : ℝ) := by
    have hgrad_eq : W1p.gradient (sobolevDerivW1pL 0 1 2 3 1 (by decide) u.1) =
        W1p.value (sobolevDerivW1pL 0 1 2 3 2 (by decide) u.1) := by
      rw [value_sobolevDerivW1pL, sobolevDerivW1pL_apply, gradient_iteratedDerivW1pL_succ 0 1 2 0 _,
        sobolevDerivL_succ, sobolevDerivL_succ, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.comp_apply, truncateWkpL_refl, ContinuousLinearMap.id_apply]
    rw [hgrad_eq]
    filter_upwards [W1p.value_ae_eq_intervalRepresentativeL zero_lt_one
      (sobolevDerivW1pL 0 1 2 3 2 (by decide) u.1)] with s hs
    rw [hs, hv2_zero]
  have hint0 : ∫ s in (0 : ℝ)..x.1,
      (W1p.gradient (sobolevDerivW1pL 0 1 2 3 1 (by decide) u.1) : ℝ → ℝ) s = 0 := by
    rw [intervalIntegral.integral_congr_ae ?_, intervalIntegral.integral_zero]
    have hae := (ae_restrict_iff' measurableSet_Ioo).1 hgrad_ae
    have hne1 : ∀ᵐ s ∂volume, s ≠ (1 : ℝ) := ae_iff.2 (by simp)
    filter_upwards [hae, hne1] with s hs hs1 hsI
    rw [uIoc_of_le (mem_Icc.1 x.2).1] at hsI
    have hs' := mem_Ioc.1 hsI
    exact hs ⟨hs'.1, lt_of_le_of_ne (hs'.2.trans (mem_Icc.1 x.2).2) hs1⟩
  rw [hint0, hu1_0, sub_zero] at hftc
  exact hftc.symm

/-- The affine rescaling operator `T : \mathring W_2^3(0, 1) →ₗ[ℝ] X` is a bijection
(`\label{lem:reduction}`(iii)). -/
theorem rescaleOpT_bijective : Function.Bijective rescaleOpT := by
  constructor
  · rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro u hu
    rw [LinearMap.mem_ker] at hu
    have hV0 : W1p.intervalRepresentativeL (by norm_num : (-1 : ℝ) < 1)
        (Wkp.firstOrderL 1 (rescaleOpT u).1) = 0 := by
      rw [hu]
      change W1p.intervalRepresentativeL (by norm_num : (-1 : ℝ) < 1) (Wkp.firstOrderL 1 0) = 0
      rw [map_zero, map_zero]
    have hv1_zero : ∀ x : Icc (0 : ℝ) 1,
        W1p.intervalRepresentativeL zero_lt_one
          (sobolevDerivW1pL 0 1 2 3 1 (by decide) u.1) x = 0 := by
      intro x
      have hx : 2 * x.1 - 1 ∈ Icc (-1 : ℝ) 1 :=
        mem_Icc.2 ⟨by linarith [(mem_Icc.1 x.2).1], by linarith [(mem_Icc.1 x.2).2]⟩
      have h := intervalRepresentativeL_rescaleOpT u ⟨2 * x.1 - 1, hx⟩
      rw [hV0, ContinuousMap.zero_apply] at h
      have hpt : (⟨(2 * x.1 - 1 + 1) / 2, mem_Icc.2 ⟨by linarith [(mem_Icc.1 x.2).1],
          by linarith [(mem_Icc.1 x.2).2]⟩⟩ : Icc (0 : ℝ) 1) = x := Subtype.ext (by ring)
      rw [hpt] at h
      exact h.symm
    exact zeroBoundarySobolev01_eq_zero_of_deriv1_eq_zero hv1_zero
  · intro V
    let f : ℝ → ℝ := operatorD2 V
    let h : ℝ → ℝ := fun x ↦ 4 * f (2 * x - 1)
    have hh_mem : MemLp h 2 (volume.restrict (Ioo (0 : ℝ) 1)) :=
      (memLp_comp_two_mul_sub_one (Lp.memLp _)).const_mul 4
    obtain ⟨u0, hu0, hu1, hu2, _⟩ := exists_wkp3_of_primitive zero_lt_one hh_mem
    have hf_ae : f =ᵐ[volume.restrict (Ioo (-1 : ℝ) 1)]
        (W1p.gradient (Wkp.derivW1pL (-1) 1 2 V.1) : ℝ → ℝ) := by
      filter_upwards [sobolevDerivL_two_two_ae (-1) 1 2 V.1,
        Wkp.gradient_derivW1pL_ae V.1] with t ht1 ht2
      change (sobolevDerivL (-1) 1 2 2 2 le_rfl V.1 : ℝ → ℝ) t = _
      rw [ht1, ← ht2]
    have hV_deriv1 : ∀ t : Icc (-1 : ℝ) 1,
        W1p.intervalRepresentativeL (by norm_num : (-1 : ℝ) < 1) (Wkp.derivW1pL (-1) 1 2 V.1) t =
        ∫ s in (-1 : ℝ)..t.1, f s := by
      intro t
      have hftc := W1p.integral_gradient_eq_intervalRepresentativeL_sub (by norm_num : (-1 : ℝ) < 1)
        (Wkp.derivW1pL (-1) 1 2 V.1) ⟨-1, left_mem_Icc.2 (by norm_num)⟩ t
      have hVm1 : W1p.intervalRepresentativeL (by norm_num : (-1 : ℝ) < 1)
          (Wkp.derivW1pL (-1) 1 2 V.1) ⟨-1, left_mem_Icc.2 (by norm_num)⟩ = 0 := by
        have htr := V.2.2.1
        rw [W1p.intervalTraceL_apply] at htr
        exact congrArg Prod.fst htr
      rw [hVm1, sub_zero] at hftc
      rw [← hftc]
      refine intervalIntegral.integral_congr_ae ?_
      have hae := (ae_restrict_iff' measurableSet_Ioo).1 hf_ae
      have hne1 : ∀ᵐ s ∂volume, s ≠ (1 : ℝ) := ae_iff.2 (by simp)
      filter_upwards [hae, hne1] with s hs hs1 hsI
      rw [uIoc_of_le (mem_Icc.1 t.2).1] at hsI
      have hs' := mem_Ioc.1 hsI
      exact (hs ⟨hs'.1, lt_of_le_of_ne (hs'.2.trans (mem_Icc.1 t.2).2) hs1⟩).symm
    have hV_val : ∀ t : Icc (-1 : ℝ) 1,
        W1p.intervalRepresentativeL (by norm_num : (-1 : ℝ) < 1) (Wkp.firstOrderL 1 V.1) t =
        ∫ r in (-1 : ℝ)..t.1,
          W1p.intervalRepresentativeL (by norm_num : (-1 : ℝ) < 1)
            (Wkp.derivW1pL (-1) 1 2 V.1) (projIcc (-1) 1 (by norm_num) r) := by
      intro t
      have hftc := W1p.integral_gradient_eq_intervalRepresentativeL_sub (by norm_num : (-1 : ℝ) < 1)
        (Wkp.firstOrderL 1 V.1) ⟨-1, left_mem_Icc.2 (by norm_num)⟩ t
      have hVm1 : W1p.intervalRepresentativeL (by norm_num : (-1 : ℝ) < 1)
          (Wkp.firstOrderL 1 V.1) ⟨-1, left_mem_Icc.2 (by norm_num)⟩ = 0 := by
        have htr := V.2.1
        rw [W1p.intervalTraceL_apply] at htr
        exact congrArg Prod.fst htr
      rw [hVm1, sub_zero] at hftc
      rw [← hftc]
      refine intervalIntegral.integral_congr_ae ?_
      have hae := (ae_restrict_iff' measurableSet_Ioo).1
        (Wkp.gradient_lowerOrder_ae_eq_derivIntervalRepresentativeL
          (by norm_num : (-1 : ℝ) < 1) V.1)
      have hne1 : ∀ᵐ r ∂volume, r ≠ (1 : ℝ) := ae_iff.2 (by simp)
      filter_upwards [hae, hne1] with r hr hr1 hrI
      rw [uIoc_of_le (mem_Icc.1 t.2).1] at hrI
      have hr' := mem_Ioc.1 hrI
      have hr'' := hr ⟨hr'.1, lt_of_le_of_ne (hr'.2.trans (mem_Icc.1 t.2).2) hr1⟩
      rw [Wkp.derivIntervalRepresentativeL_def] at hr''
      rw [Wkp.firstOrderL_apply, Wkp.firstOrder_one]
      exact hr''
    have hu2_eq : ∀ x : Icc (0 : ℝ) 1,
        W1p.intervalRepresentativeL zero_lt_one (sobolevDerivW1pL 0 1 2 3 2 (by decide) u0) x =
        2 * W1p.intervalRepresentativeL (by norm_num : (-1 : ℝ) < 1)
          (Wkp.derivW1pL (-1) 1 2 V.1)
          ⟨2 * x.1 - 1, mem_Icc.2 ⟨by linarith [(mem_Icc.1 x.2).1],
            by linarith [(mem_Icc.1 x.2).2]⟩⟩ := by
      intro x
      rw [hu2 x, hV_deriv1]
      have hlin : ∀ s : ℝ, h s = 4 * f ((2 : ℝ) * s + (-1 : ℝ)) := fun s ↦ by
        dsimp only [h]; ring_nf
      simp_rw [hlin]
      rw [intervalIntegral.integral_const_mul,
        intervalIntegral.integral_comp_mul_add f (by norm_num : (2 : ℝ) ≠ 0) (-1 : ℝ)]
      have h0 : (2 : ℝ) * 0 + -1 = -1 := by ring
      have h1 : (2 : ℝ) * x.1 + -1 = 2 * x.1 - 1 := by ring
      rw [h0, h1]
      ring
    have hu1_eq : ∀ x : Icc (0 : ℝ) 1,
        W1p.intervalRepresentativeL zero_lt_one (sobolevDerivW1pL 0 1 2 3 1 (by decide) u0) x =
        W1p.intervalRepresentativeL (by norm_num : (-1 : ℝ) < 1) (Wkp.firstOrderL 1 V.1)
          ⟨2 * x.1 - 1, mem_Icc.2 ⟨by linarith [(mem_Icc.1 x.2).1],
            by linarith [(mem_Icc.1 x.2).2]⟩⟩ := by
      intro x
      rw [hu1 x, hV_val]
      have hcongr : ∫ s in (0 : ℝ)..x.1, ∫ r in (0 : ℝ)..s, h r =
          ∫ s in (0 : ℝ)..x.1, 2 * W1p.intervalRepresentativeL (by norm_num : (-1 : ℝ) < 1)
            (Wkp.derivW1pL (-1) 1 2 V.1) (projIcc (-1) 1 (by norm_num) (2 * s - 1)) := by
        refine intervalIntegral.integral_congr fun s hs ↦ ?_
        rw [uIcc_of_le (mem_Icc.1 x.2).1] at hs
        have hsI : 2 * s - 1 ∈ Icc (-1 : ℝ) 1 :=
          mem_Icc.2 ⟨by linarith [hs.1], by linarith [hs.2, (mem_Icc.1 x.2).2]⟩
        rw [← hu2 ⟨s, ⟨hs.1, hs.2.trans (mem_Icc.1 x.2).2⟩⟩,
          hu2_eq ⟨s, ⟨hs.1, hs.2.trans (mem_Icc.1 x.2).2⟩⟩,
          projIcc_of_mem (by norm_num : (-1 : ℝ) ≤ 1) hsI]
      rw [hcongr]
      have hlin : ∀ s : ℝ,
          2 * W1p.intervalRepresentativeL (by norm_num : (-1 : ℝ) < 1)
            (Wkp.derivW1pL (-1) 1 2 V.1) (projIcc (-1) 1 (by norm_num) (2 * s - 1)) =
          2 * W1p.intervalRepresentativeL (by norm_num : (-1 : ℝ) < 1)
            (Wkp.derivW1pL (-1) 1 2 V.1) (projIcc (-1) 1 (by norm_num) ((2 : ℝ) * s + (-1 : ℝ))) :=
        fun s ↦ by ring_nf
      simp_rw [hlin]
      rw [intervalIntegral.integral_const_mul,
        intervalIntegral.integral_comp_mul_add
          (fun r ↦ W1p.intervalRepresentativeL (by norm_num : (-1 : ℝ) < 1)
            (Wkp.derivW1pL (-1) 1 2 V.1) (projIcc (-1) 1 (by norm_num) r))
          (by norm_num : (2 : ℝ) ≠ 0) (-1 : ℝ)]
      have h0 : (2 : ℝ) * 0 + -1 = -1 := by ring
      have h1 : (2 : ℝ) * x.1 + -1 = 2 * x.1 - 1 := by ring
      rw [h0, h1, smul_eq_mul]
      ring
    have hu0_eq : ∀ x : Icc (0 : ℝ) 1,
        W1p.intervalRepresentativeL zero_lt_one (sobolevDerivW1pL 0 1 2 3 0 (by decide) u0) x =
        ∫ s in (0 : ℝ)..x.1,
          W1p.intervalRepresentativeL (by norm_num : (-1 : ℝ) < 1) (Wkp.firstOrderL 1 V.1)
            (projIcc (-1) 1 (by norm_num) (2 * s - 1)) := by
      intro x
      rw [hu0 x]
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [uIcc_of_le (mem_Icc.1 x.2).1] at hs
      have hsI : 2 * s - 1 ∈ Icc (-1 : ℝ) 1 :=
        mem_Icc.2 ⟨by linarith [hs.1], by linarith [hs.2, (mem_Icc.1 x.2).2]⟩
      rw [← hu1 ⟨s, ⟨hs.1, hs.2.trans (mem_Icc.1 x.2).2⟩⟩,
        hu1_eq ⟨s, ⟨hs.1, hs.2.trans (mem_Icc.1 x.2).2⟩⟩,
        projIcc_of_mem (by norm_num : (-1 : ℝ) ≤ 1) hsI]
    have hV_int : ∫ r in (-1 : ℝ)..1,
        W1p.intervalRepresentativeL (by norm_num : (-1 : ℝ) < 1) (Wkp.firstOrderL 1 V.1)
          (projIcc (-1) 1 (by norm_num) r) = 0 := by
      rw [intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
        MeasureTheory.integral_Ioc_eq_integral_Ioo]
      have hae : (fun r ↦ W1p.intervalRepresentativeL (by norm_num : (-1 : ℝ) < 1)
          (Wkp.firstOrderL 1 V.1) (projIcc (-1) 1 (by norm_num) r)) =ᵐ[
          volume.restrict (Ioo (-1 : ℝ) 1)] (Wkp.value 2 V.1 : ℝ → ℝ) := by
        rw [← Wkp.value_firstOrder 1 V.1, ← Wkp.firstOrderL_apply]
        exact (W1p.value_ae_eq_intervalRepresentativeL (by norm_num : (-1 : ℝ) < 1)
          (Wkp.firstOrderL 1 V.1)).symm
      rw [integral_congr_ae hae, V.2.2.2]
    have hu0_mem : u0 ∈ zeroBoundarySobolev01 3 2 := by
      intro j hj
      interval_cases j
      · rw [W1p.intervalTraceL_apply]
        refine Prod.ext ?_ ?_
        · rw [hu0_eq ⟨0, left_mem_Icc.2 zero_le_one⟩, intervalIntegral.integral_same]
        · rw [hu0_eq ⟨1, right_mem_Icc.2 zero_le_one⟩]
          have hlin : ∀ s : ℝ,
              W1p.intervalRepresentativeL (by norm_num : (-1 : ℝ) < 1) (Wkp.firstOrderL 1 V.1)
                (projIcc (-1) 1 (by norm_num) (2 * s - 1)) =
              W1p.intervalRepresentativeL (by norm_num : (-1 : ℝ) < 1) (Wkp.firstOrderL 1 V.1)
                (projIcc (-1) 1 (by norm_num) ((2 : ℝ) * s + (-1 : ℝ))) := fun s ↦ by ring_nf
          simp_rw [hlin]
          rw [intervalIntegral.integral_comp_mul_add
            (fun r ↦ W1p.intervalRepresentativeL (by norm_num : (-1 : ℝ) < 1)
              (Wkp.firstOrderL 1 V.1) (projIcc (-1) 1 (by norm_num) r))
            (by norm_num : (2 : ℝ) ≠ 0) (-1 : ℝ)]
          have h0 : (2 : ℝ) * 0 + -1 = -1 := by ring
          have h1 : (2 : ℝ) * 1 + -1 = 1 := by ring
          rw [h0, h1, hV_int, smul_zero]
      · rw [W1p.intervalTraceL_apply]
        have htr1 := V.2.1
        rw [W1p.intervalTraceL_apply] at htr1
        refine Prod.ext ?_ ?_
        · rw [hu1_eq ⟨0, left_mem_Icc.2 zero_le_one⟩]
          have hpt : (⟨2 * (0 : ℝ) - 1, mem_Icc.2 ⟨by norm_num, by norm_num⟩⟩ : Icc (-1 : ℝ) 1) =
              ⟨-1, left_mem_Icc.2 (by norm_num)⟩ := Subtype.ext (by norm_num)
          rw [hpt]
          exact (Prod.mk.inj htr1).1
        · rw [hu1_eq ⟨1, right_mem_Icc.2 zero_le_one⟩]
          have hpt : (⟨2 * (1 : ℝ) - 1, mem_Icc.2 ⟨by norm_num, by norm_num⟩⟩ : Icc (-1 : ℝ) 1) =
              ⟨1, right_mem_Icc.2 (by norm_num)⟩ := Subtype.ext (by norm_num)
          rw [hpt]
          exact (Prod.mk.inj htr1).2
      · rw [W1p.intervalTraceL_apply]
        have htr2 := V.2.2.1
        rw [W1p.intervalTraceL_apply] at htr2
        refine Prod.ext ?_ ?_
        · rw [hu2_eq ⟨0, left_mem_Icc.2 zero_le_one⟩]
          have hpt : (⟨2 * (0 : ℝ) - 1, mem_Icc.2 ⟨by norm_num, by norm_num⟩⟩ : Icc (-1 : ℝ) 1) =
              ⟨-1, left_mem_Icc.2 (by norm_num)⟩ := Subtype.ext (by norm_num)
          rw [hpt, (Prod.mk.inj htr2).1, mul_zero]
        · rw [hu2_eq ⟨1, right_mem_Icc.2 zero_le_one⟩]
          have hpt : (⟨2 * (1 : ℝ) - 1, mem_Icc.2 ⟨by norm_num, by norm_num⟩⟩ : Icc (-1 : ℝ) 1) =
              ⟨1, right_mem_Icc.2 (by norm_num)⟩ := Subtype.ext (by norm_num)
          rw [hpt, (Prod.mk.inj htr2).2, mul_zero]
    refine ⟨⟨u0, hu0_mem⟩, ?_⟩
    apply Subtype.ext
    apply Wkp.ext 2
    rw [← Wkp.value_firstOrder 1, ← Wkp.firstOrderL_apply, ← Wkp.value_firstOrder 1,
      ← Wkp.firstOrderL_apply]
    congr 1
    apply W1p.intervalRepresentativeL_injective (by norm_num : (-1 : ℝ) < 1)
    ext t
    rw [intervalRepresentativeL_rescaleOpT ⟨u0, hu0_mem⟩ t, hu1_eq]
    congr 1
    exact Subtype.ext (by ring)

private lemma l2_norm_sq_eq_integral {I : Set ℝ} (f : Lp ℝ 2 (volume.restrict I)) :
    ‖f‖ ^ 2 = ∫ x in I, ‖(f : ℝ → ℝ) x‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  dsimp only
  rw [RCLike.inner_apply, conj_trivial, Real.norm_eq_abs, sq_abs, sq]

/-- Norm rescaling identity `\eqref{eq:rescaling}`: for every `u ∈ \mathring W_2^3(0, 1)`,
`\|u'\|_{L^1(0, 1)} / \|u'''\|_{L^2(0, 1)} =`
`(4\sqrt{2})^{-1} \|Tu\|_{L^1(-1, 1)} / \|(Tu)''\|_{L^2(-1, 1)}`. -/
theorem rescaleOpT_norm_ratio (u : zeroBoundarySobolev01 3 2) :
    ‖sobolevDeriv01Lp 3 1 (by decide) 2 1 u‖ / ‖sobolevDerivL 0 1 2 3 3 le_rfl u.1‖ =
      (1 / (4 * Real.sqrt 2)) *
        ((∫ t in Ioo (-1 : ℝ) 1, |Wkp.value 2 (rescaleOpT u).1 t|) /
          ‖operatorD2 (rescaleOpT u)‖) := by
  let v0 : C(Icc (0 : ℝ) 1, ℝ) :=
    W1p.intervalRepresentativeL zero_lt_one (sobolevDerivW1pL 0 1 2 3 1 (by decide) u.1)
  have hL1_01 : ‖sobolevDeriv01Lp 3 1 (by decide) 2 1 u‖ =
      ∫ x in Ioo (0 : ℝ) 1, |v0 (projIcc (0 : ℝ) 1 zero_le_one x)| := by
    rw [L1.norm_eq_integral_norm]
    let fn : ℝ → ℝ := fun x ↦ v0 (projIcc (0 : ℝ) 1 zero_le_one x)
    have hmem : MemLp fn 1 (volume.restrict (Ioo (0 : ℝ) 1)) :=
      MemLp.of_bound (v0.continuous.comp continuous_projIcc).aestronglyMeasurable ‖v0‖
        (ae_of_all _ fun _ ↦ v0.norm_coe_le_norm _)
    refine integral_congr_ae ?_
    filter_upwards [hmem.coeFn_toLp] with x hx
    rw [sobolevDeriv01Lp_def]
    change ‖(hmem.toLp fn : ℝ → ℝ) x‖ = |fn x|
    rw [hx, Real.norm_eq_abs]
  have hL1_M11 : ∫ t in Ioo (-1 : ℝ) 1, |Wkp.value 2 (rescaleOpT u).1 t| =
      2 * ‖sobolevDeriv01Lp 3 1 (by decide) 2 1 u‖ := by
    have hae : (fun t ↦ |Wkp.value 2 (rescaleOpT u).1 t|) =ᵐ[volume.restrict (Ioo (-1 : ℝ) 1)]
        fun t ↦ |v0 (projIcc (0 : ℝ) 1 zero_le_one ((t + 1) / 2))| := by
      rw [← Wkp.value_firstOrder 1 (rescaleOpT u).1, ← Wkp.firstOrderL_apply]
      filter_upwards [W1p.value_ae_eq_intervalRepresentativeL (by norm_num : (-1 : ℝ) < 1)
        (Wkp.firstOrderL 1 (rescaleOpT u).1), ae_restrict_mem measurableSet_Ioo] with t ht hmem
      rw [ht, projIcc_of_mem (by norm_num : (-1 : ℝ) ≤ 1) (Ioo_subset_Icc_self hmem),
        intervalRepresentativeL_rescaleOpT u ⟨t, Ioo_subset_Icc_self hmem⟩,
        projIcc_of_mem zero_le_one
          ⟨by linarith [(mem_Ioo.1 hmem).1], by linarith [(mem_Ioo.1 hmem).2]⟩]
    rw [integral_congr_ae hae, ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
    have hlin : ∀ t : ℝ, |v0 (projIcc (0 : ℝ) 1 zero_le_one ((t + 1) / 2))| =
        |v0 (projIcc (0 : ℝ) 1 zero_le_one ((1 / 2 : ℝ) * t + (1 / 2 : ℝ)))| := fun t ↦ by
      ring_nf
    simp_rw [hlin]
    rw [intervalIntegral.integral_comp_mul_add
      (fun x ↦ |v0 (projIcc (0 : ℝ) 1 zero_le_one x)|) (by norm_num : (1 / 2 : ℝ) ≠ 0) (1 / 2 : ℝ)]
    have h0 : (1 / 2 : ℝ) * -1 + 1 / 2 = 0 := by norm_num
    have h1 : (1 / 2 : ℝ) * 1 + 1 / 2 = 1 := by norm_num
    rw [h0, h1, intervalIntegral.integral_of_le zero_le_one,
      MeasureTheory.integral_Ioc_eq_integral_Ioo, hL1_01]
    norm_num
  have hL2_sq : ‖operatorD2 (rescaleOpT u)‖ ^ 2 =
      (1 / 8 : ℝ) * ‖sobolevDerivL 0 1 2 3 3 le_rfl u.1‖ ^ 2 := by
    rw [l2_norm_sq_eq_integral, l2_norm_sq_eq_integral]
    have hae : (fun t ↦ ‖(operatorD2 (rescaleOpT u) : ℝ → ℝ) t‖ ^ 2) =ᵐ[
        volume.restrict (Ioo (-1 : ℝ) 1)]
        fun t ↦ (1 / 16 : ℝ) *
          ‖(sobolevDerivL 0 1 2 3 3 le_rfl u.1 : ℝ → ℝ) ((t + 1) / 2)‖ ^ 2 := by
      filter_upwards [operatorD2_rescaleOpT_ae u] with t ht
      rw [ht, norm_mul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
      ring
    rw [integral_congr_ae hae, ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
    have hlin : ∀ t : ℝ,
        (1 / 16 : ℝ) * ‖(sobolevDerivL 0 1 2 3 3 le_rfl u.1 : ℝ → ℝ) ((t + 1) / 2)‖ ^ 2 =
        (1 / 16 : ℝ) * ‖(sobolevDerivL 0 1 2 3 3 le_rfl u.1 : ℝ → ℝ)
          ((1 / 2 : ℝ) * t + (1 / 2 : ℝ))‖ ^ 2 := fun t ↦ by ring_nf
    simp_rw [hlin]
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_mul_add
        (fun x ↦ ‖(sobolevDerivL 0 1 2 3 3 le_rfl u.1 : ℝ → ℝ) x‖ ^ 2)
        (by norm_num : (1 / 2 : ℝ) ≠ 0) (1 / 2 : ℝ)]
    have h0 : (1 / 2 : ℝ) * -1 + 1 / 2 = 0 := by norm_num
    have h1 : (1 / 2 : ℝ) * 1 + 1 / 2 = 1 := by norm_num
    rw [h0, h1, intervalIntegral.integral_of_le zero_le_one,
      MeasureTheory.integral_Ioc_eq_integral_Ioo]
    ring
  have hL2_eq : ‖operatorD2 (rescaleOpT u)‖ =
      ‖sobolevDerivL 0 1 2 3 3 le_rfl u.1‖ / (2 * Real.sqrt 2) := by
    have hpos : 0 < 2 * Real.sqrt 2 := by positivity
    have hmul : (2 * Real.sqrt 2 * ‖operatorD2 (rescaleOpT u)‖) ^ 2 =
        ‖sobolevDerivL 0 1 2 3 3 le_rfl u.1‖ ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num), hL2_sq]
      ring
    have heq1 : 2 * Real.sqrt 2 * ‖operatorD2 (rescaleOpT u)‖ =
        ‖sobolevDerivL 0 1 2 3 3 le_rfl u.1‖ :=
      (sq_eq_sq₀ (by positivity) (norm_nonneg _)).1 hmul
    exact (eq_div_iff hpos.ne').2 (by linarith)
  rw [hL1_M11, hL2_eq]
  have hsqrt : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.2 (by norm_num)
  field_simp [hsqrt]
  ring

private lemma value_rescaleOpT_eq_zero_imp_eq_zero {u : zeroBoundarySobolev01 3 2}
    (hTu : rescaleOpT u ≠ 0) (h : Wkp.value 2 (rescaleOpT u).1 = 0) : False := by
  have h' : Wkp.value 2 (rescaleOpT u).1 = Wkp.value 2 (0 : Wkp volume symmIoo 2 2) := by
    rw [h, ← Wkp.valueL_apply, map_zero]
  exact hTu (Subtype.ext (Wkp.ext 2 h'))

/-- Lemma 2.2(iv): `\lambda_3(3, 1, 2, 1) = C_* / (4\sqrt{2})`. -/
theorem lambda3_3_1_2_1_eq_of_CStar :
    lambda3 3 1 2 1 = constantCStar / (4 * Real.sqrt 2) := by
  have hk : (1 : ℕ) < 3 := by decide
  rw [lambda3_def, dite_eq_left hk, constantCStar_def]
  set S1 : Set ℝ := {r : ℝ | ∃ (u : zeroBoundarySobolev01 3 2), u ≠ 0 ∧
    r = ‖sobolevDeriv01Lp 3 1 hk 2 1 u‖ / ‖sobolevDerivL 0 1 2 3 3 le_rfl u.1‖}
  set S2 : Set ℝ := {r : ℝ | ∃ (V : spaceX), V ≠ 0 ∧
    r = (∫ t in Ioo (-1 : ℝ) 1, |Wkp.value 2 V.1 t|) / ‖operatorD2 V‖}
  have hS1 : S1 = ((4 * Real.sqrt 2)⁻¹ : ℝ) • S2 := by
    ext r
    simp only [S1, S2, mem_ofPred_eq, mem_smul_set, smul_eq_mul]
    constructor
    · rintro ⟨u, hu, rfl⟩
      have hTu : rescaleOpT u ≠ 0 := fun h ↦ hu (rescaleOpT_bijective.1 (h.trans (map_zero _).symm))
      refine ⟨(∫ t in Ioo (-1 : ℝ) 1, |Wkp.value 2 (rescaleOpT u).1 t|) /
          ‖operatorD2 (rescaleOpT u)‖, ⟨rescaleOpT u, hTu, rfl⟩, ?_⟩
      rw [rescaleOpT_norm_ratio u]
      ring
    · rintro ⟨q, ⟨V, hV, rfl⟩, rfl⟩
      obtain ⟨u, rfl⟩ := rescaleOpT_bijective.2 V
      have hu : u ≠ 0 := fun h ↦ hV (by rw [h, map_zero])
      refine ⟨u, hu, ?_⟩
      rw [rescaleOpT_norm_ratio u]
      ring
  rw [hS1, Real.sSup_smul_of_nonneg (by positivity), smul_eq_mul, inv_mul_eq_div]

/-- Lemma 2.2(iv): `u ∈ \mathring W_2^3(0, 1)` is an extremal function
for `\lambda_3(3, 1, 2, 1)` if and only if `Tu ∈ X` is an extremal function for
`\eqref{eq:Cstar}`. -/
theorem isExtremalLambda3_3_1_2_1_iff_isExtremalCStar (u : zeroBoundarySobolev01 3 2) :
    IsExtremalLambda3 3 1 2 1 u ↔ IsExtremalCStar (rescaleOpT u) := by
  have hk : (1 : ℕ) < 3 := by decide
  constructor
  · rintro ⟨_, hu, heq⟩
    have hTu : rescaleOpT u ≠ 0 := fun h ↦ hu (rescaleOpT_bijective.1 (h.trans (map_zero _).symm))
    refine ⟨hTu, ?_⟩
    have hratio := rescaleOpT_norm_ratio u
    rw [heq, lambda3_3_1_2_1_eq_of_CStar] at hratio
    have hsqrt : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.2 (by norm_num)
    have hnorm3 : ‖sobolevDerivL 0 1 2 3 3 le_rfl u.1‖ ≠ 0 :=
      fun h0 ↦ hu (norm_sobolevDeriv3_eq_zero_imp_eq_zero h0)
    have hD2_ne : ‖operatorD2 (rescaleOpT u)‖ ≠ 0 := by
      intro h0
      rw [h0, div_zero] at hratio
      have hC0 : constantCStar = 0 := by
        have h1 : (constantCStar / (4 * Real.sqrt 2) * ‖sobolevDerivL 0 1 2 3 3 le_rfl u.1‖) /
            ‖sobolevDerivL 0 1 2 3 3 le_rfl u.1‖ = constantCStar / (4 * Real.sqrt 2) :=
          mul_div_cancel_right₀ _ hnorm3
        rw [h1] at hratio
        field_simp [hsqrt] at hratio
        exact hratio
      rw [lambda3_3_1_2_1_eq_of_CStar, hC0, zero_div, zero_mul] at heq
      apply hu
      apply zeroBoundarySobolev01_eq_zero_of_deriv1_eq_zero
      intro x
      have hae : (fun s ↦ |W1p.intervalRepresentativeL zero_lt_one
          (sobolevDerivW1pL 0 1 2 3 1 hk u.1) (projIcc 0 1 zero_le_one s)|) =ᵐ[
          volume.restrict (Ioo (0 : ℝ) 1)] fun _ ↦ (0 : ℝ) := by
        have h0' : sobolevDeriv01Lp 3 1 hk 2 1 u = 0 := norm_eq_zero.1 heq
        rw [sobolevDeriv01Lp_def] at h0'
        let v0 := W1p.intervalRepresentativeL (zero_lt_one (α := ℝ))
          (sobolevDerivW1pL 0 1 2 3 1 hk u.1)
        let hmem : MemLp (fun y ↦ v0 (projIcc (0 : ℝ) 1 zero_le_one y)) 1
            (volume.restrict (Ioo (0 : ℝ) 1)) :=
          MemLp.of_bound (v0.continuous.comp continuous_projIcc).aestronglyMeasurable ‖v0‖
            (ae_of_all _ fun _ ↦ v0.norm_coe_le_norm _)
        have h0_ae : (hmem.toLp (fun y ↦ v0 (projIcc (0 : ℝ) 1 zero_le_one y)) : ℝ → ℝ) =ᵐ[
            volume.restrict (Ioo (0 : ℝ) 1)] fun _ ↦ (0 : ℝ) := by
          rw [h0']
          exact Lp.coeFn_zero ℝ 1 _
        filter_upwards [h0_ae, hmem.coeFn_toLp] with s hs1 hs2
        rw [← hs2, hs1, abs_zero]
      have hcont_lhs : Continuous (fun s ↦ |W1p.intervalRepresentativeL zero_lt_one
          (sobolevDerivW1pL 0 1 2 3 1 hk u.1) (projIcc 0 1 zero_le_one s)|) :=
        continuous_abs.comp ((W1p.intervalRepresentativeL zero_lt_one
          (sobolevDerivW1pL 0 1 2 3 1 hk u.1)).continuous.comp continuous_projIcc)
      have heq_on : EqOn (fun s ↦ |W1p.intervalRepresentativeL zero_lt_one
          (sobolevDerivW1pL 0 1 2 3 1 hk u.1) (projIcc 0 1 zero_le_one s)|)
          (fun _ ↦ (0 : ℝ)) (Ioo (0 : ℝ) 1) :=
        Measure.eqOn_open_of_ae_eq hae isOpen_Ioo hcont_lhs.continuousOn continuousOn_const
      have hclos := heq_on.closure hcont_lhs continuous_const
      rw [closure_Ioo zero_ne_one] at hclos
      have hx' := hclos x.2
      simp only [projIcc_of_mem zero_le_one x.2, abs_eq_zero] at hx'
      exact hx'
    have hmul : constantCStar / (4 * Real.sqrt 2) =
        (1 / (4 * Real.sqrt 2)) *
          ((∫ t in Ioo (-1 : ℝ) 1, |Wkp.value 2 (rescaleOpT u).1 t|) /
            ‖operatorD2 (rescaleOpT u)‖) := by
      have h1 : (constantCStar / (4 * Real.sqrt 2) * ‖sobolevDerivL 0 1 2 3 3 le_rfl u.1‖) /
          ‖sobolevDerivL 0 1 2 3 3 le_rfl u.1‖ = constantCStar / (4 * Real.sqrt 2) :=
        mul_div_cancel_right₀ _ hnorm3
      linarith
    have hq : constantCStar =
        (∫ t in Ioo (-1 : ℝ) 1, |Wkp.value 2 (rescaleOpT u).1 t|) /
          ‖operatorD2 (rescaleOpT u)‖ := by
      field_simp [hsqrt] at hmul
      exact (eq_div_iff hD2_ne).2 hmul
    exact (div_eq_iff hD2_ne).1 hq.symm
  · rintro ⟨hTu, heq⟩
    have hu : u ≠ 0 := fun h ↦ hTu (by rw [h, map_zero])
    refine ⟨hk, hu, ?_⟩
    have hratio := rescaleOpT_norm_ratio u
    rw [heq] at hratio
    have hD2_ne : ‖operatorD2 (rescaleOpT u)‖ ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at heq
      apply value_rescaleOpT_eq_zero_imp_eq_zero hTu
      apply Lp.ext
      filter_upwards [(integral_eq_zero_iff_of_nonneg (fun _ ↦ abs_nonneg _)
        ((Lp.memLp (Wkp.value 2 (rescaleOpT u).1)).integrable
          (μ := volume.restrict (Ioo (-1 : ℝ) 1)) one_le_two).abs).1 heq,
        Lp.coeFn_zero ℝ 2 _] with t ht1 ht2
      rw [abs_eq_zero.1 ht1, ht2, Pi.zero_apply]
    rw [mul_div_cancel_right₀ _ hD2_ne] at hratio
    rw [lambda3_3_1_2_1_eq_of_CStar]
    have hnorm3 : ‖sobolevDerivL 0 1 2 3 3 le_rfl u.1‖ ≠ 0 :=
      fun h0 ↦ hu (norm_sobolevDeriv3_eq_zero_imp_eq_zero h0)
    have h1 := (div_eq_iff hnorm3).1 hratio
    rw [h1]
    ring

end Papers.arxiv_2609_34516

end
