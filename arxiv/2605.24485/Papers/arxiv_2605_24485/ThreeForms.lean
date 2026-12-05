/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qin Li, Sixu Li, Eitan Tadmor, Emmanuel
   Trélat, "Optimal drift optimizer for non-convex optimization", arXiv:2605.24485,
   https://arxiv.org/abs/2605.24485v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_24485.DoobKernel

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.PDE.HeatKernel.Bounds
import TauCeti.Analysis.PDE.HeatKernel.Derivatives
import TauCeti.Analysis.PDE.HeatKernel.HeatEquation

/-!
# Three Equivalent Representations of the Optimal Drift

Formalization of Proposition `\ref{three_forms}` (`\eqref{potential_form}`,
`\eqref{gradient_and_barycenter}`, `\eqref{def_a_lambda}`) and Corollary `\ref{conditional_cor}`
from Section 2.3 of Qin Li, Sixu Li, Eitan Tadmor, and Emmanuel Trélat, *Optimal drift optimizer
for non-convex optimization* (`arXiv:2605.24485`).

## Main declarations

Inside `namespace Papers.arxiv_2605_24485`:

* `contDiff_phiLambda`: spatial `C^∞` smoothness of the regularized potential `Φ_λ(t, ·)`.
* `optimalDrift_eq_neg_gradient_phiLambda`, `optimalDrift_eq_averaged_gradient`,
  `optimalDrift_eq_averaged_gradient_measure`, `optimalDrift_eq_barycentric`,
  `barycenter_eq_sub_smul_gradient_phiLambda`: the potential, averaged-gradient, and barycentric
  representations of the optimal Markov feedback (`Prop \ref{three_forms}`).
* `barycenter_eq_integral_doobMeasure`, `optimalDrift_eq_averaged_gradient_doobMeasure`,
  `optimalDrift_eq_barycentric_doobMeasure`: conditional terminal expectation identities under the
  Doob transition law (`Cor \ref{conditional_cor}`).

## Source correspondence

Read against `LLTT_optimal_optimizer.tex` (`arXiv:2605.24485`):
* Proposition `\ref{three_forms}` (`lines 465–506`): `optimalDrift_eq_neg_gradient_phiLambda`,
  `optimalDrift_eq_averaged_gradient`, `optimalDrift_eq_averaged_gradient_measure`,
  `optimalDrift_eq_barycentric`, `barycenter_eq_sub_smul_gradient_phiLambda`.
* Corollary `\ref{conditional_cor}` (`lines 661–674`): `barycenter_eq_integral_doobMeasure`,
  `optimalDrift_eq_averaged_gradient_doobMeasure`, `optimalDrift_eq_barycentric_doobMeasure`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2605_24485

open Filter InnerProductSpace Laplacian MeasureTheory Metric Real Set Topology
open scoped Convolution ENNReal InnerProductSpace Matrix NNReal ProbabilityTheory
open scoped RealInnerProductSpace

/-! ### 1. Integration by Parts and Gibbs-Heat Derivative Helpers -/

section Helpers

variable {d : ℕ}

/-- Integration by parts on `ℝ^d`: if `F : ℝ^d → ℝ` is `C^1` and both `F` and `‖DF‖` are Lebesgue
integrable, then `∫ y, fderiv ℝ F y v = 0` for every direction `v`. -/
private lemma integral_fderiv_eq_zero {F : EuclideanSpace ℝ (Fin d) → ℝ}
    (hF_cd : ContDiff ℝ 1 F) (hF_int : Integrable F)
    (hDF_int : Integrable fun y ↦ ‖fderiv ℝ F y‖) (v : EuclideanSpace ℝ (Fin d)) :
    ∫ y, fderiv ℝ F y v = 0 := by
  have hDF_cont : Continuous (fderiv ℝ F) :=
    (hF_cd.fderiv_right (m := 0) le_rfl).continuous
  have h_ftc : ∀ y : EuclideanSpace ℝ (Fin d),
      ∫ s in (0 : ℝ)..1, fderiv ℝ F (y + s • v) v = F (y + v) - F y := fun y ↦ by
    have hd : ∀ s ∈ uIcc (0 : ℝ) 1,
        HasDerivAt (fun r : ℝ ↦ F (y + r • v)) (fderiv ℝ F (y + s • v) v) s := fun s _ ↦ by
      have hline : HasDerivAt (fun r : ℝ ↦ y + r • v) v s := by
        simpa using ((hasDerivAt_id s).smul_const v).const_add y
      exact (hF_cd.differentiable one_ne_zero (y + s • v)).hasFDerivAt.comp_hasDerivAt s hline
    have hint : IntervalIntegrable (fun s : ℝ ↦ fderiv ℝ F (y + s • v) v) volume 0 1 :=
      ((hDF_cont.comp (continuous_const.add (continuous_id.smul continuous_const))).clm_apply
        continuous_const).intervalIntegrable 0 1
    have hres := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint
    simpa [one_smul, zero_smul, add_zero] using hres
  have h_prod_int : Integrable
      (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ fderiv ℝ F (p.2 + p.1 • v) v)
      ((volume.restrict (Ioc (0 : ℝ) 1)).prod volume) := by
    have hcont : Continuous
        (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ fderiv ℝ F (p.2 + p.1 • v) v) :=
      (hDF_cont.comp (continuous_snd.add (continuous_fst.smul continuous_const))).clm_apply
        continuous_const
    rw [integrable_prod_iff hcont.aestronglyMeasurable]
    refine ⟨ae_of_all _ fun s ↦ ?_, ?_⟩
    · refine ((hDF_int.norm.mul_const ‖v‖).comp_add_right (s • v)).mono'
        (hcont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
        (ae_of_all _ fun y ↦ ?_)
      simp only [Real.norm_eq_abs, abs_norm]
      exact (fderiv ℝ F (y + s • v)).le_opNorm v
    · have hconst : (fun s : ℝ ↦ ∫ y, ‖fderiv ℝ F (y + s • v) v‖) =
          fun _ ↦ ∫ y, ‖fderiv ℝ F y v‖ := funext fun s ↦
        integral_add_right_eq_self (fun y ↦ ‖fderiv ℝ F y v‖) (s • v)
      rw [hconst]
      exact integrableOn_const measure_Ioc_lt_top.ne
  have h_fub : ∫ y, ∫ s in (0 : ℝ)..1, fderiv ℝ F (y + s • v) v =
      ∫ s in (0 : ℝ)..1, ∫ y, fderiv ℝ F (y + s • v) v := by
    simp_rw [intervalIntegral.integral_of_le zero_le_one]
    exact (integral_integral_swap h_prod_int).symm
  have h_lhs : ∫ y, ∫ s in (0 : ℝ)..1, fderiv ℝ F (y + s • v) v = 0 := by
    simp_rw [h_ftc]
    rw [integral_sub (hF_int.comp_add_right v) hF_int, integral_add_right_eq_self F v, sub_self]
  have h_rhs : ∫ s in (0 : ℝ)..1, ∫ y, fderiv ℝ F (y + s • v) v = ∫ y, fderiv ℝ F y v := by
    have hshift : ∀ s : ℝ, ∫ y, fderiv ℝ F (y + s • v) v = ∫ y, fderiv ℝ F y v := fun s ↦
      integral_add_right_eq_self (fun y ↦ fderiv ℝ F y v) (s • v)
    simp_rw [hshift, intervalIntegral.integral_const, sub_zero, one_smul]
  linarith

/-- Directional derivative of `diffHeatKernel β r` at `z`:
`fderiv ℝ (diffHeatKernel β r) z v = -(1 / (2 * β * r)) * ⟪z, v⟫_ℝ * diffHeatKernel β r z`. -/
private lemma fderiv_diffHeatKernel_apply {β r : ℝ} (hβ : 0 < β) (hr : 0 < r)
    (z v : EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ (diffHeatKernel β r) z v =
      -(1 / (2 * β * r)) * ⟪z, v⟫_ℝ * diffHeatKernel β r z := by
  have hbr : 0 < β * r := mul_pos hβ hr
  have hfun : diffHeatKernel β r = fun w : EuclideanSpace ℝ (Fin d) ↦
      (4 * π * (β * r)) ^ (-(d : ℝ) / 2) * Real.exp (-‖w‖ ^ 2 / (4 * (β * r))) :=
    funext (diffHeatKernel_apply β r)
  have hnorm : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin d) ↦ ‖w‖ ^ 2)
      ((2 : ℝ) • innerSL ℝ z) z :=
    ((hasFDerivAt_id z).norm_sq).congr_fderiv (by ext w; simp)
  have harg : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin d) ↦ -‖w‖ ^ 2 / (4 * (β * r)))
      ((-(1 / (2 * β * r))) • innerSL ℝ z) z := by
    have h1 := (hnorm.neg).mul_const ((4 * (β * r))⁻¹)
    refine h1.congr_fderiv ?_
    ext w
    simp only [smul_apply, neg_apply, innerSL_apply_apply, smul_eq_mul]
    field_simp [hβ.ne', hr.ne']
    ring
  have hexp := (Real.hasDerivAt_exp (-‖z‖ ^ 2 / (4 * (β * r)))).comp_hasFDerivAt z harg
  have hfull := hexp.const_mul ((4 * π * (β * r)) ^ (-(d : ℝ) / 2))
  have hfd_eq : fderiv ℝ (fun w : EuclideanSpace ℝ (Fin d) ↦
      (4 * π * (β * r)) ^ (-(d : ℝ) / 2) * Real.exp (-‖w‖ ^ 2 / (4 * (β * r)))) z =
      (4 * π * (β * r)) ^ (-(d : ℝ) / 2) •
        (Real.exp (-‖z‖ ^ 2 / (4 * (β * r))) • ((-(1 / (2 * β * r))) • innerSL ℝ z)) :=
    hfull.fderiv
  rw [hfun, hfd_eq]
  simp only [smul_apply, innerSL_apply_apply, smul_eq_mul]
  ring

/-- Gradient of `diffHeatKernel β r` at `z`:
`gradient (diffHeatKernel β r) z = (-(1 / (2 * β * r)) * diffHeatKernel β r z) • z`. -/
private lemma gradient_diffHeatKernel {β r : ℝ} (hβ : 0 < β) (hr : 0 < r)
    (z : EuclideanSpace ℝ (Fin d)) :
    gradient (diffHeatKernel β r) z =
      (-(1 / (2 * β * r)) * diffHeatKernel β r z) • z := by
  refine (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).injective ?_
  ext v
  simp only [InnerProductSpace.toDual_apply_apply, inner_gradient_left, inner_smul_left,
    conj_trivial]
  rw [fderiv_diffHeatKernel_apply hβ hr z v]
  ring

/-- Directional derivative of `gibbsDensity f T β lam` at `y`:
`fderiv ℝ (gibbsDensity f T β lam) y v =
-invTemp T β lam * gibbsDensity f T β lam y * fderiv ℝ f y v`. -/
private lemma fderiv_gibbsDensity_apply {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : BasicAssumptions f) (T β lam : ℝ) (y v : EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ (gibbsDensity f T β lam) y v =
      -invTemp T β lam * gibbsDensity f T β lam y * fderiv ℝ f y v := by
  have hfun : gibbsDensity f T β lam = fun z ↦
      Real.exp (-invTemp T β lam * f z) * (partitionFunc f T β lam)⁻¹ :=
    funext fun z ↦ by simp [gibbsDensity_def, div_eq_mul_inv]
  have hf_diff : HasFDerivAt f (fderiv ℝ f y) y :=
    (hf.contDiff.differentiable (by norm_num) y).hasFDerivAt
  have harg : HasFDerivAt (fun z ↦ -invTemp T β lam * f z)
      ((-invTemp T β lam) • fderiv ℝ f y) y :=
    hf_diff.const_mul (-invTemp T β lam)
  have hexp := (Real.hasDerivAt_exp (-invTemp T β lam * f y)).comp_hasFDerivAt y harg
  have hfull := hexp.mul_const ((partitionFunc f T β lam)⁻¹)
  have hfd_eq : fderiv ℝ (fun z ↦
      Real.exp (-invTemp T β lam * f z) * (partitionFunc f T β lam)⁻¹) y =
      (partitionFunc f T β lam)⁻¹ •
        (Real.exp (-invTemp T β lam * f y) • ((-invTemp T β lam) • fderiv ℝ f y)) :=
    hfull.fderiv
  rw [hfun, hfd_eq]
  simp only [smul_apply, smul_eq_mul]
  ring

/-- `gibbsDensity f T β lam` is `C^2` under `BasicAssumptions f`. -/
private lemma contDiff_gibbsDensity_two {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : BasicAssumptions f) (T β lam : ℝ) :
    ContDiff ℝ 2 (gibbsDensity f T β lam) := by
  have hfun : gibbsDensity f T β lam = fun z ↦
      Real.exp (-invTemp T β lam * f z) / partitionFunc f T β lam :=
    funext (gibbsDensity_def f T β lam)
  rw [hfun]
  exact ((Real.contDiff_exp.of_le le_top).comp (contDiff_const.mul hf.contDiff)).div_const _

/-- `‖fderiv ℝ (gibbsDensity f T β lam)‖` is Lebesgue integrable under `BasicAssumptions f`. -/
private lemma integrable_norm_fderiv_gibbsDensity {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : BasicAssumptions f) {T β lam : ℝ} (hT : 0 < T) (hβ : 0 < β) (hlam : 0 < lam) :
    Integrable fun y ↦ ‖fderiv ℝ (gibbsDensity f T β lam) y‖ := by
  have hα : 0 < invTemp T β lam := invTemp_pos hT hβ hlam
  have hcd := contDiff_gibbsDensity_two hf T β lam
  have hcont : Continuous fun y ↦ ‖fderiv ℝ (gibbsDensity f T β lam) y‖ :=
    (hcd.fderiv_right (m := 1) (by norm_num)).continuous.norm
  have hint := (hf.integrable_fderiv_mul_exp hα).const_mul
    (invTemp T β lam / partitionFunc f T β lam)
  refine hint.mono' hcont.aestronglyMeasurable (ae_of_all _ fun y ↦ ?_)
  rw [norm_norm]
  have hfd : fderiv ℝ (gibbsDensity f T β lam) y =
      (-invTemp T β lam * gibbsDensity f T β lam y) • fderiv ℝ f y := by
    ext v
    simp only [smul_apply, smul_eq_mul]
    exact fderiv_gibbsDensity_apply hf T β lam y v
  rw [hfd, norm_smul, Real.norm_eq_abs, abs_mul, abs_neg, abs_of_pos hα,
    abs_of_pos (gibbsDensity_pos hf hT hβ hlam y), gibbsDensity_def]
  have heq : invTemp T β lam * (Real.exp (-invTemp T β lam * f y) / partitionFunc f T β lam) *
      ‖fderiv ℝ f y‖ =
      invTemp T β lam / partitionFunc f T β lam *
        (‖fderiv ℝ f y‖ * Real.exp (-invTemp T β lam * f y)) := by
    ring
  exact heq.le

/-- First Fréchet derivative of `hLambda f T β lam t` in space:
`fderiv ℝ (hLambda f T β lam t) x v =
∫ y, fderiv ℝ (diffHeatKernel β (T - t)) (x - y) v * gibbsDensity f T β lam y`. -/
private lemma fderiv_hLambda_apply {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : BasicAssumptions f) {T β lam t : ℝ} (hT : 0 < T) (hβ : 0 < β) (hlam : 0 < lam)
    (ht : t < T) (x v : EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ (hLambda f T β lam t) x v =
      ∫ y, fderiv ℝ (diffHeatKernel β (T - t)) (x - y) v * gibbsDensity f T β lam y := by
  have hsub : 0 < T - t := sub_pos.2 ht
  have hβsub : 0 < β * (T - t) := mul_pos hβ hsub
  set B : ℝ := Real.exp (-invTemp T β lam * minVal f) / partitionFunc f T β lam
  have hπ_meas : AEStronglyMeasurable (gibbsDensity f T β lam) volume :=
    (contDiff_gibbsDensity_two hf T β lam).continuous.aestronglyMeasurable
  have hπ_bd : ∀ᵐ y : EuclideanSpace ℝ (Fin d), ‖gibbsDensity f T β lam y‖ ≤ B :=
    ae_of_all _ fun y ↦ by
      rw [norm_of_nonneg (gibbsDensity_pos hf hT hβ hlam y).le]
      exact gibbsDensity_le hf hT hβ hlam y
  have h1 := TauCeti.iteratedFDeriv_heatKernel_convolution hβsub hπ_meas hπ_bd 1 x
  have hker : hLambda f T β lam t = TauCeti.heatKernel (β * (T - t)) ⋆ gibbsDensity f T β lam := by
    ext z; exact hLambda_def f T β lam t z
  have h1_int : Integrable (fun z : EuclideanSpace ℝ (Fin d) ↦
      (iteratedFDeriv ℝ 1 (TauCeti.heatKernel (β * (T - t))) z).smulRight
        (gibbsDensity f T β lam (x - z))) := by
    have hcont : Continuous (fun z : EuclideanSpace ℝ (Fin d) ↦
        (iteratedFDeriv ℝ 1 (TauCeti.heatKernel (β * (T - t))) z).smulRight
          (gibbsDensity f T β lam (x - z))) :=
      (ContinuousMultilinearMap.smulRightL ℝ
        (fun _ : Fin 1 ↦ EuclideanSpace ℝ (Fin d)) ℝ).continuous₂.comp₂
        (((TauCeti.contDiff_heatKernel (E := EuclideanSpace ℝ (Fin d)) (k := 1)
          (β * (T - t))).iteratedFDeriv_right (m := 0) le_rfl).continuous)
        ((contDiff_gibbsDensity_two hf T β lam).continuous.comp
          (continuous_const.sub continuous_id))
    have hdom : Integrable fun z : EuclideanSpace ℝ (Fin d) ↦
        B * ‖iteratedFDeriv ℝ 1 (TauCeti.heatKernel (β * (T - t)) :
          EuclideanSpace ℝ (Fin d) → ℝ) z‖ := by
      have hi : Integrable fun z : EuclideanSpace ℝ (Fin d) ↦
          ‖iteratedFDeriv ℝ 1 (TauCeti.heatKernel (β * (T - t)) :
            EuclideanSpace ℝ (Fin d) → ℝ) z‖ := by
        simpa using TauCeti.integrable_norm_iteratedFDeriv_heatKernel_mul_rpow hβsub 1 (le_refl 0)
      exact hi.const_mul B
    refine hdom.mono' hcont.aestronglyMeasurable (ae_of_all _ fun z ↦ ?_)
    rw [ContinuousMultilinearMap.norm_smulRight, mul_comm,
      norm_of_nonneg (r := gibbsDensity f T β lam (x - z))
        (gibbsDensity_pos hf hT hβ hlam (x - z)).le]
    exact mul_le_mul_of_nonneg_right (gibbsDensity_le hf hT hβ hlam (x - z))
      (norm_nonneg (iteratedFDeriv ℝ 1 (TauCeti.heatKernel (β * (T - t))) z))
  have h1_v : iteratedFDeriv ℝ 1 (TauCeti.heatKernel (β * (T - t)) ⋆ gibbsDensity f T β lam) x
      ![v] =
      ∫ z, fderiv ℝ (TauCeti.heatKernel (β * (T - t))) z v * gibbsDensity f T β lam (x - z) := by
    rw [h1, ContinuousMultilinearMap.integral_apply h1_int]
    refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
    simp only [ContinuousMultilinearMap.smulRight_apply, iteratedFDeriv_one_apply,
      Matrix.cons_val_zero, smul_eq_mul]
  rw [hker,
    show fderiv ℝ (TauCeti.heatKernel (β * (T - t)) ⋆ gibbsDensity f T β lam) x v =
      iteratedFDeriv ℝ 1 (TauCeti.heatKernel (β * (T - t)) ⋆ gibbsDensity f T β lam) x ![v] by
      simp [iteratedFDeriv_one_apply],
    h1_v,
    ← integral_sub_left_eq_self
      (fun y ↦ fderiv ℝ (TauCeti.heatKernel (β * (T - t))) y v *
        gibbsDensity f T β lam (x - y)) volume x]
  refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
  have hk_eq : diffHeatKernel (d := d) β (T - t) = TauCeti.heatKernel (β * (T - t)) :=
    funext (diffHeatKernel_def β (T - t))
  simp only [sub_sub_cancel, hk_eq]

/-- Gradient of `hLambda f T β lam t` in space:
`gradient (hLambda f T β lam t) x =
∫ y, gibbsDensity f T β lam y • gradient (diffHeatKernel β (T - t)) (x - y)`. -/
private lemma gradient_hLambda_eq_integral_heatKernel {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : BasicAssumptions f) {T β lam t : ℝ} (hT : 0 < T) (hβ : 0 < β) (hlam : 0 < lam)
    (ht : t < T) (x : EuclideanSpace ℝ (Fin d)) :
    gradient (hLambda f T β lam t) x =
      ∫ y, gibbsDensity f T β lam y • gradient (diffHeatKernel β (T - t)) (x - y) := by
  have hsub : 0 < T - t := sub_pos.2 ht
  have hβsub : 0 < β * (T - t) := mul_pos hβ hsub
  set B : ℝ := Real.exp (-invTemp T β lam * minVal f) / partitionFunc f T β lam
  have hk_eq : diffHeatKernel (d := d) β (T - t) = TauCeti.heatKernel (β * (T - t)) :=
    funext (diffHeatKernel_def β (T - t))
  have hint : Integrable fun y : EuclideanSpace ℝ (Fin d) ↦
      gibbsDensity f T β lam y • gradient (diffHeatKernel β (T - t)) (x - y) := by
    have hcont : Continuous fun y : EuclideanSpace ℝ (Fin d) ↦
        gibbsDensity f T β lam y • gradient (diffHeatKernel β (T - t)) (x - y) :=
      (contDiff_gibbsDensity_two hf T β lam).continuous.smul
        (((contDiff_diffHeatKernel (d := d) (k := 2) β (T - t)).gradient_right
          (m := 1) (by norm_num)).continuous.comp (continuous_const.sub continuous_id))
    have hdom : Integrable fun y : EuclideanSpace ℝ (Fin d) ↦
        B * ‖fderiv ℝ (TauCeti.heatKernel (β * (T - t))) (x - y)‖ := by
      have hi : Integrable fun z : EuclideanSpace ℝ (Fin d) ↦
          ‖iteratedFDeriv ℝ 1 (TauCeti.heatKernel (β * (T - t))) z‖ := by
        simpa using TauCeti.integrable_norm_iteratedFDeriv_heatKernel_mul_rpow hβsub 1 (le_refl 0)
      simpa only [norm_iteratedFDeriv_one] using (hi.comp_sub_left x).const_mul B
    refine hdom.mono' hcont.aestronglyMeasurable (ae_of_all _ fun y ↦ ?_)
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (gibbsDensity_pos hf hT hβ hlam y),
      TauCeti.norm_gradient_eq_norm_fderiv, hk_eq]
    exact mul_le_mul_of_nonneg_right (gibbsDensity_le hf hT hβ hlam y) (norm_nonneg _)
  set L : EuclideanSpace ℝ (Fin d) →L[ℝ] StrongDual ℝ (EuclideanSpace ℝ (Fin d)) :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).toContinuousLinearMap
  have hL_eval : ∀ (w z : EuclideanSpace ℝ (Fin d)),
      L w z = (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) w) z := fun _ _ ↦ rfl
  refine (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).injective ?_
  ext v
  have hL_int : (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))
      (∫ y, gibbsDensity f T β lam y • gradient (diffHeatKernel β (T - t)) (x - y))) v =
      ∫ y, (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))
        (gibbsDensity f T β lam y • gradient (diffHeatKernel β (T - t)) (x - y))) v := by
    simp_rw [← hL_eval]
    rw [← L.integral_comp_comm hint, ContinuousLinearMap.integral_apply (L.integrable_comp hint) v]
  rw [InnerProductSpace.toDual_apply_apply, inner_gradient_left,
    fderiv_hLambda_apply hf hT hβ hlam ht x v, hL_int]
  refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
  simp only [InnerProductSpace.toDual_apply_apply, inner_smul_left, inner_gradient_left,
    conj_trivial]
  ring

/-- Integration-by-parts identity `∇_x h_λ(t, x) = ∫ G_{T-t}(x - y) ∇π_λ(y) dy`. -/
private lemma gradient_hLambda_eq_integral_gibbs {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : BasicAssumptions f) {T β lam t : ℝ} (hT : 0 < T) (hβ : 0 < β) (hlam : 0 < lam)
    (ht : t < T) (x : EuclideanSpace ℝ (Fin d)) :
    gradient (hLambda f T β lam t) x =
      ∫ y, diffHeatKernel β (T - t) (x - y) • gradient (gibbsDensity f T β lam) y := by
  have hsub : 0 < T - t := sub_pos.2 ht
  have hβsub : 0 < β * (T - t) := mul_pos hβ hsub
  set K : ℝ := (4 * π * (β * (T - t))) ^ (-(d : ℝ) / 2)
  have hint_rhs : Integrable fun y : EuclideanSpace ℝ (Fin d) ↦
      diffHeatKernel β (T - t) (x - y) • gradient (gibbsDensity f T β lam) y := by
    have hcont : Continuous fun y : EuclideanSpace ℝ (Fin d) ↦
        diffHeatKernel β (T - t) (x - y) • gradient (gibbsDensity f T β lam) y :=
      ((contDiff_diffHeatKernel (d := d) (k := 0) β (T - t)).continuous.comp
        (continuous_const.sub continuous_id)).smul
        ((contDiff_gibbsDensity_two hf T β lam).gradient_right (m := 1) (by norm_num)).continuous
    refine ((integrable_norm_fderiv_gibbsDensity hf hT hβ hlam).const_mul K).mono'
      hcont.aestronglyMeasurable (ae_of_all _ fun y ↦ ?_)
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (diffHeatKernel_pos hβ hsub _),
      TauCeti.norm_gradient_eq_norm_fderiv]
    exact mul_le_mul_of_nonneg_right (diffHeatKernel_le hβ hsub (x - y)) (norm_nonneg _)
  set L : EuclideanSpace ℝ (Fin d) →L[ℝ] StrongDual ℝ (EuclideanSpace ℝ (Fin d)) :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).toContinuousLinearMap
  have hL_eval : ∀ (w z : EuclideanSpace ℝ (Fin d)),
      L w z = (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) w) z := fun _ _ ↦ rfl
  refine (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).injective ?_
  ext v
  have hL_int : (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))
      (∫ y, diffHeatKernel β (T - t) (x - y) • gradient (gibbsDensity f T β lam) y)) v =
      ∫ y, (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))
        (diffHeatKernel β (T - t) (x - y) • gradient (gibbsDensity f T β lam) y)) v := by
    simp_rw [← hL_eval]
    rw [← L.integral_comp_comm hint_rhs,
      ContinuousLinearMap.integral_apply (L.integrable_comp hint_rhs) v]
  rw [InnerProductSpace.toDual_apply_apply, inner_gradient_left,
    fderiv_hLambda_apply hf hT hβ hlam ht x v, hL_int]
  simp only [InnerProductSpace.toDual_apply_apply, inner_smul_left, inner_gradient_left,
    conj_trivial]
  set F : EuclideanSpace ℝ (Fin d) → ℝ :=
    fun y ↦ diffHeatKernel β (T - t) (x - y) * gibbsDensity f T β lam y
  have hG_cd : ContDiff ℝ 1 (fun y ↦ diffHeatKernel β (T - t) (x - y)) :=
    (contDiff_diffHeatKernel (d := d) (k := 1) β (T - t)).comp (contDiff_const.sub contDiff_id)
  have hπ_cd : ContDiff ℝ 1 (gibbsDensity f T β lam) :=
    (contDiff_gibbsDensity_two hf T β lam).of_le (by norm_num)
  have hF_cd : ContDiff ℝ 1 F := hG_cd.mul hπ_cd
  have hF_int : Integrable F := by
    refine (((integrable_diffHeatKernel hβ hsub).comp_sub_left x).bdd_mul
      (c := Real.exp (-invTemp T β lam * minVal f) / partitionFunc f T β lam)
      (contDiff_gibbsDensity_two hf T β lam).continuous.aestronglyMeasurable
      (ae_of_all _ fun y ↦ ?_)).congr (ae_of_all _ fun y ↦ mul_comm _ _)
    rw [Real.norm_eq_abs, abs_of_pos (gibbsDensity_pos hf hT hβ hlam y)]
    exact gibbsDensity_le hf hT hβ hlam y
  have hG_fd : ∀ y, fderiv ℝ (fun z ↦ diffHeatKernel β (T - t) (x - z)) y =
      -(fderiv ℝ (diffHeatKernel β (T - t)) (x - y)) := fun y ↦ by
    have hc := ((contDiff_diffHeatKernel (d := d) (k := 1) β (T - t)).differentiable one_ne_zero
      (x - y)).hasFDerivAt.comp y ((hasFDerivAt_id y).const_sub x)
    have hfd : fderiv ℝ (fun z ↦ diffHeatKernel β (T - t) (x - z)) y =
        fderiv ℝ (diffHeatKernel β (T - t)) (x - y) ∘SL
          (-ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))) := hc.fderiv
    rw [hfd]
    ext w
    simp
  have hF_fd : ∀ y, fderiv ℝ F y =
      gibbsDensity f T β lam y • fderiv ℝ (fun z ↦ diffHeatKernel β (T - t) (x - z)) y +
        diffHeatKernel β (T - t) (x - y) • fderiv ℝ (gibbsDensity f T β lam) y := fun y ↦ by
    rw [show F = (fun z ↦ diffHeatKernel β (T - t) (x - z)) * gibbsDensity f T β lam from rfl,
      ((hG_cd.differentiable one_ne_zero y).hasFDerivAt.mul
        (hπ_cd.differentiable one_ne_zero y).hasFDerivAt).fderiv, add_comm]
  have hk_eq : diffHeatKernel (d := d) β (T - t) = TauCeti.heatKernel (β * (T - t)) :=
    funext (diffHeatKernel_def β (T - t))
  have hDF_int : Integrable fun y ↦ ‖fderiv ℝ F y‖ := by
    have hcont : Continuous fun y ↦ ‖fderiv ℝ F y‖ :=
      (hF_cd.fderiv_right (m := 0) le_rfl).continuous.norm
    set B : ℝ := Real.exp (-invTemp T β lam * minVal f) / partitionFunc f T β lam
    have h1 : Integrable fun y : EuclideanSpace ℝ (Fin d) ↦
        B * ‖fderiv ℝ (TauCeti.heatKernel (β * (T - t))) (x - y)‖ := by
      have hi : Integrable fun z : EuclideanSpace ℝ (Fin d) ↦
          ‖iteratedFDeriv ℝ 1 (TauCeti.heatKernel (β * (T - t))) z‖ := by
        simpa using TauCeti.integrable_norm_iteratedFDeriv_heatKernel_mul_rpow hβsub 1 (le_refl 0)
      simpa only [norm_iteratedFDeriv_one] using (hi.comp_sub_left x).const_mul B
    have h2 : Integrable fun y : EuclideanSpace ℝ (Fin d) ↦
        K * ‖fderiv ℝ (gibbsDensity f T β lam) y‖ :=
      (integrable_norm_fderiv_gibbsDensity hf hT hβ hlam).const_mul K
    refine (h1.add h2).mono' hcont.aestronglyMeasurable (ae_of_all _ fun y ↦ ?_)
    rw [norm_norm, hF_fd y]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (gibbsDensity_pos hf hT hβ hlam y),
        hG_fd y, norm_neg, hk_eq]
      exact mul_le_mul_of_nonneg_right (gibbsDensity_le hf hT hβ hlam y) (norm_nonneg _)
    · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (diffHeatKernel_pos hβ hsub _)]
      exact mul_le_mul_of_nonneg_right (diffHeatKernel_le hβ hsub (x - y)) (norm_nonneg _)
  have hibp := integral_fderiv_eq_zero hF_cd hF_int hDF_int v
  have hint1 : Integrable fun y ↦
      fderiv ℝ (diffHeatKernel β (T - t)) (x - y) v * gibbsDensity f T β lam y := by
    have hcont : Continuous fun y ↦
        fderiv ℝ (diffHeatKernel β (T - t)) (x - y) v * gibbsDensity f T β lam y :=
      ((((contDiff_diffHeatKernel (d := d) (k := 1) β (T - t)).fderiv_right
        (m := 0) le_rfl).continuous.comp (continuous_const.sub continuous_id)).clm_apply
        continuous_const).mul (contDiff_gibbsDensity_two hf T β lam).continuous
    set B : ℝ := Real.exp (-invTemp T β lam * minVal f) / partitionFunc f T β lam
    have h1 : Integrable fun y : EuclideanSpace ℝ (Fin d) ↦
        (B * ‖v‖) * ‖fderiv ℝ (TauCeti.heatKernel (β * (T - t))) (x - y)‖ := by
      have hi : Integrable fun z : EuclideanSpace ℝ (Fin d) ↦
          ‖iteratedFDeriv ℝ 1 (TauCeti.heatKernel (β * (T - t))) z‖ := by
        simpa using TauCeti.integrable_norm_iteratedFDeriv_heatKernel_mul_rpow hβsub 1 (le_refl 0)
      simpa only [norm_iteratedFDeriv_one] using (hi.comp_sub_left x).const_mul (B * ‖v‖)
    refine h1.mono' hcont.aestronglyMeasurable (ae_of_all _ fun y ↦ ?_)
    rw [norm_mul, Real.norm_of_nonneg (gibbsDensity_pos hf hT hβ hlam y).le, hk_eq]
    calc ‖fderiv ℝ (TauCeti.heatKernel (β * (T - t))) (x - y) v‖ * gibbsDensity f T β lam y
        ≤ (‖fderiv ℝ (TauCeti.heatKernel (β * (T - t))) (x - y)‖ * ‖v‖) * B :=
          mul_le_mul ((fderiv ℝ _ (x - y)).le_opNorm v) (gibbsDensity_le hf hT hβ hlam y)
            (gibbsDensity_pos hf hT hβ hlam y).le (by positivity)
      _ = (B * ‖v‖) * ‖fderiv ℝ (TauCeti.heatKernel (β * (T - t))) (x - y)‖ := by ring
  have hint2 : Integrable fun y ↦
      diffHeatKernel β (T - t) (x - y) * fderiv ℝ (gibbsDensity f T β lam) y v := by
    have hcont : Continuous fun y ↦
        diffHeatKernel β (T - t) (x - y) * fderiv ℝ (gibbsDensity f T β lam) y v :=
      ((contDiff_diffHeatKernel (d := d) (k := 0) β (T - t)).continuous.comp
        (continuous_const.sub continuous_id)).mul
        (((contDiff_gibbsDensity_two hf T β lam).fderiv_right
          (m := 0) (by norm_num)).continuous.clm_apply continuous_const)
    refine ((integrable_norm_fderiv_gibbsDensity hf hT hβ hlam).const_mul (K * ‖v‖)).mono'
      hcont.aestronglyMeasurable (ae_of_all _ fun y ↦ ?_)
    rw [norm_mul, Real.norm_eq_abs, abs_of_pos (diffHeatKernel_pos hβ hsub _)]
    calc diffHeatKernel β (T - t) (x - y) * ‖fderiv ℝ (gibbsDensity f T β lam) y v‖
        ≤ K * (‖fderiv ℝ (gibbsDensity f T β lam) y‖ * ‖v‖) :=
          mul_le_mul (diffHeatKernel_le hβ hsub (x - y))
            ((fderiv ℝ _ y).le_opNorm v) (norm_nonneg _) (by positivity)
      _ = (K * ‖v‖) * ‖fderiv ℝ (gibbsDensity f T β lam) y‖ := by ring
  have hsplit : ∫ y, fderiv ℝ F y v =
      -(∫ y, fderiv ℝ (diffHeatKernel β (T - t)) (x - y) v * gibbsDensity f T β lam y) +
        ∫ y, diffHeatKernel β (T - t) (x - y) * fderiv ℝ (gibbsDensity f T β lam) y v := by
    have hpw : ∀ y, fderiv ℝ F y v =
        (-fun y ↦ fderiv ℝ (diffHeatKernel β (T - t)) (x - y) v * gibbsDensity f T β lam y) y +
          diffHeatKernel β (T - t) (x - y) * fderiv ℝ (gibbsDensity f T β lam) y v := fun y ↦ by
      rw [hF_fd y]
      simp only [add_apply, smul_apply, hG_fd y, neg_apply, Pi.neg_apply, smul_eq_mul]
      ring
    simp_rw [hpw]
    rw [integral_add hint1.neg hint2]
    simp_rw [Pi.neg_apply]
    rw [integral_neg]
  linarith

end Helpers

/-! ### 2. Three Equivalent Representations of the Optimal Drift (`Prop \ref{three_forms}`) -/

section ThreeForms

variable {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}

/-- `phiLambda f T β lam t` is `C^∞` in space for `t < T` under `BasicAssumptions f` and
`T, β, lam > 0`. -/
theorem contDiff_phiLambda (hf : BasicAssumptions f) {T β lam t : ℝ}
    (hT : 0 < T) (hβ : 0 < β) (hlam : 0 < lam) (ht : t < T) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (phiLambda f T β lam t) := by
  have hfun : phiLambda f T β lam t = fun x ↦ -2 * β * Real.log (hLambda f T β lam t x) :=
    funext (phiLambda_def f T β lam t)
  have hh_cd : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (hLambda f T β lam t) := by
    have hker : hLambda f T β lam t =
        TauCeti.heatKernel (β * (T - t)) ⋆ gibbsDensity f T β lam := by
      ext x; exact hLambda_def f T β lam t x
    rw [hker]
    exact TauCeti.contDiff_heatKernel_convolution (mul_pos hβ (sub_pos.2 ht))
      (ae_of_all _ fun y ↦ by
        rw [norm_of_nonneg (gibbsDensity_pos hf hT hβ hlam y).le]
        exact gibbsDensity_le hf hT hβ hlam y)
  rw [hfun]
  exact contDiff_const.mul (hh_cd.log fun x ↦ (hLambda_pos hf hT hβ hlam ht x).ne')

/-- **Proposition 2.4(1) (Potential representation `\eqref{potential_form}`).**
`u_λ^*(t, x) = -∇ Φ_λ(t, x)`. -/
theorem optimalDrift_eq_neg_gradient_phiLambda (T β lam t : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    optimalDrift f T β lam t x = -gradient (phiLambda f T β lam t) x := by
  have hfun : phiLambda f T β lam t = (-2 * β) • fun y ↦ Real.log (hLambda f T β lam t y) :=
    funext fun y ↦ by simp [phiLambda_def]
  rw [optimalDrift_def, hfun, TauCeti.gradient_const_smul, conj_trivial]
  module

/-- **Proposition 2.4(2) (Averaged-gradient representation `\eqref{gradient_and_barycenter}`,
density integral).**
`u_λ^*(t, x) = -(T / λ) • ∫ y, η_{λ,t,x}(y) • ∇f(y) dy`. -/
theorem optimalDrift_eq_averaged_gradient (hf : BasicAssumptions f) {T β lam t : ℝ}
    (hT : 0 < T) (hβ : 0 < β) (hlam : 0 < lam) (ht : t < T)
    (x : EuclideanSpace ℝ (Fin d)) :
    optimalDrift f T β lam t x =
      -(T / lam) • ∫ y, condTermDensity f T β lam t x y • gradient f y := by
  have hh_pos : 0 < hLambda f T β lam t x := hLambda_pos hf hT hβ hlam ht x
  have hh_diff : DifferentiableAt ℝ (hLambda f T β lam t) x := by
    have hker : hLambda f T β lam t =
        TauCeti.heatKernel (β * (T - t)) ⋆ gibbsDensity f T β lam := by
      ext z; exact hLambda_def f T β lam t z
    rw [hker]
    exact (TauCeti.contDiff_heatKernel_convolution (mul_pos hβ (sub_pos.2 ht))
      (ae_of_all _ fun y ↦ by
        rw [norm_of_nonneg (gibbsDensity_pos hf hT hβ hlam y).le]
        exact gibbsDensity_le hf hT hβ hlam y)).differentiable (by simp) x
  have hgrad_log : gradient (fun y ↦ Real.log (hLambda f T β lam t y)) x =
      (hLambda f T β lam t x)⁻¹ • gradient (hLambda f T β lam t) x :=
    ((Real.hasDerivAt_log hh_pos.ne').comp_hasGradientAt hh_diff.hasGradientAt).gradient
  have hgrad_π : ∀ y, gradient (gibbsDensity f T β lam) y =
      (-invTemp T β lam * gibbsDensity f T β lam y) • gradient f y := fun y ↦ by
    refine (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).injective ?_
    ext v
    simp only [InnerProductSpace.toDual_apply_apply, inner_gradient_left, inner_smul_left,
      conj_trivial]
    exact fderiv_gibbsDensity_apply hf T β lam y v
  rw [optimalDrift_def, hgrad_log, gradient_hLambda_eq_integral_gibbs hf hT hβ hlam ht x,
    ← integral_smul]
  have hpw : ∀ y, (hLambda f T β lam t x)⁻¹ •
      (diffHeatKernel β (T - t) (x - y) • gradient (gibbsDensity f T β lam) y) =
      (-invTemp T β lam) • (condTermDensity f T β lam t x y • gradient f y) := fun y ↦ by
    rw [hgrad_π y, condTermDensity_def, smul_smul, smul_smul, smul_smul]
    congr 1
    field_simp [hh_pos.ne']
  simp_rw [hpw]
  rw [integral_smul, smul_smul]
  congr 1
  have h2βα := two_mul_beta_mul_invTemp (T := T) hβ.ne' hlam.ne'
  linarith

/-- **Proposition 2.4(2) (Averaged-gradient representation `\eqref{gradient_and_barycenter}`,
measure integral).**
`u_λ^*(t, x) = -(T / λ) • ∫ y, ∇f(y) ∂(condTermMeasure f T β lam t x)`. -/
theorem optimalDrift_eq_averaged_gradient_measure (hf : BasicAssumptions f) {T β lam t : ℝ}
    (hT : 0 < T) (hβ : 0 < β) (hlam : 0 < lam) (ht : t < T)
    (x : EuclideanSpace ℝ (Fin d)) :
    optimalDrift f T β lam t x =
      -(T / lam) • ∫ y, gradient f y ∂(condTermMeasure f T β lam t x) := by
  have hcont_d : Continuous (condTermDensity f T β lam t x) := by
    have hfun : condTermDensity f T β lam t x = fun y ↦
        diffHeatKernel β (T - t) (x - y) * gibbsDensity f T β lam y / hLambda f T β lam t x :=
      funext (condTermDensity_def f T β lam t x)
    rw [hfun]
    exact (((contDiff_diffHeatKernel (d := d) (k := 0) β (T - t)).continuous.comp
      (continuous_const.sub continuous_id)).mul
      (contDiff_gibbsDensity_two hf T β lam).continuous).div_const _
  rw [optimalDrift_eq_averaged_gradient hf hT hβ hlam ht x, condTermMeasure_def,
    integral_withDensity_eq_integral_toReal_smul
      hcont_d.measurable.ennreal_ofReal (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  refine congrArg (-(T / lam) • ·) (integral_congr_ae (ae_of_all _ fun y ↦ ?_))
  dsimp only
  rw [ENNReal.toReal_ofReal (condTermDensity_pos hf hT hβ hlam ht x y).le]

/-- **Proposition 2.4(3) (Barycentric representation `\eqref{def_a_lambda}`).**
`u_λ^*(t, x) = -((1 / (T - t)) • (x - a_λ(t, x)))`. -/
theorem optimalDrift_eq_barycentric (hf : BasicAssumptions f) {T β lam t : ℝ}
    (hT : 0 < T) (hβ : 0 < β) (hlam : 0 < lam) (ht : t < T)
    (x : EuclideanSpace ℝ (Fin d)) :
    optimalDrift f T β lam t x =
      -((1 / (T - t)) • (x - barycenter f T β lam t x)) := by
  have hsub : 0 < T - t := sub_pos.2 ht
  have hh_pos : 0 < hLambda f T β lam t x := hLambda_pos hf hT hβ hlam ht x
  have hh_diff : DifferentiableAt ℝ (hLambda f T β lam t) x := by
    have hker : hLambda f T β lam t =
        TauCeti.heatKernel (β * (T - t)) ⋆ gibbsDensity f T β lam := by
      ext z; exact hLambda_def f T β lam t z
    rw [hker]
    exact (TauCeti.contDiff_heatKernel_convolution (mul_pos hβ hsub)
      (ae_of_all _ fun y ↦ by
        rw [norm_of_nonneg (gibbsDensity_pos hf hT hβ hlam y).le]
        exact gibbsDensity_le hf hT hβ hlam y)).differentiable (by simp) x
  have hgrad_log : gradient (fun y ↦ Real.log (hLambda f T β lam t y)) x =
      (hLambda f T β lam t x)⁻¹ • gradient (hLambda f T β lam t) x :=
    ((Real.hasDerivAt_log hh_pos.ne').comp_hasGradientAt hh_diff.hasGradientAt).gradient
  have hint_x : Integrable fun y : EuclideanSpace ℝ (Fin d) ↦
      condTermDensity f T β lam t x y • x :=
    (integrable_condTermDensity hf hT hβ hlam ht x).smul_const x
  have hint_y : Integrable fun y : EuclideanSpace ℝ (Fin d) ↦
      condTermDensity f T β lam t x y • y := by
    have hcont : Continuous fun y : EuclideanSpace ℝ (Fin d) ↦
        condTermDensity f T β lam t x y • y :=
      ((((contDiff_diffHeatKernel (d := d) (k := 0) β (T - t)).continuous.comp
        (continuous_const.sub continuous_id)).mul
        (contDiff_gibbsDensity_two hf T β lam).continuous).div_const _).smul continuous_id
    refine (integrable_norm_pow_mul_condTermDensity hf hT hβ hlam ht x 1).mono'
      hcont.aestronglyMeasurable (ae_of_all _ fun y ↦ ?_)
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (condTermDensity_pos hf hT hβ hlam ht x y),
      pow_one, mul_comm]
  rw [optimalDrift_def, hgrad_log, gradient_hLambda_eq_integral_heatKernel hf hT hβ hlam ht x,
    ← integral_smul]
  have hpw : ∀ y, (hLambda f T β lam t x)⁻¹ •
      (gibbsDensity f T β lam y • gradient (diffHeatKernel β (T - t)) (x - y)) =
      (-(1 / (2 * β * (T - t)))) •
        (condTermDensity f T β lam t x y • x - condTermDensity f T β lam t x y • y) := fun y ↦ by
    rw [gradient_diffHeatKernel hβ hsub (x - y), condTermDensity_def, smul_smul, smul_smul,
      ← smul_sub, smul_smul]
    congr 1
    field_simp [hh_pos.ne', hβ.ne', hsub.ne']
  simp_rw [hpw]
  rw [integral_smul, integral_sub hint_x hint_y, integral_smul_const,
    integral_condTermDensity hf hT hβ hlam ht x, one_smul,
    ← barycenter_eq_integral hf hT hβ hlam ht x, smul_smul]
  have hcoef : (2 * β) * -(1 / (2 * β * (T - t))) = -(1 / (T - t)) := by
    field_simp [hβ.ne', hsub.ne']
  rw [hcoef, neg_smul]

/-- Algebraic rearrangement of Proposition 2.4(1) and 2.4(3):
`a_λ(t, x) = x - (T - t) • ∇ Φ_λ(t, x)`. -/
theorem barycenter_eq_sub_smul_gradient_phiLambda (hf : BasicAssumptions f) {T β lam t : ℝ}
    (hT : 0 < T) (hβ : 0 < β) (hlam : 0 < lam) (ht : t < T)
    (x : EuclideanSpace ℝ (Fin d)) :
    barycenter f T β lam t x = x - (T - t) • gradient (phiLambda f T β lam t) x := by
  have hsub : T - t ≠ 0 := (sub_pos.2 ht).ne'
  have h13 := (optimalDrift_eq_neg_gradient_phiLambda (f := f) T β lam t x).symm.trans
    (optimalDrift_eq_barycentric hf hT hβ hlam ht x)
  have hmul : (T - t) • (-gradient (phiLambda f T β lam t) x) =
      (T - t) • (-((1 / (T - t)) • (x - barycenter f T β lam t x))) :=
    congrArg ((T - t) • ·) h13
  rw [smul_neg, smul_neg, smul_smul, mul_one_div_cancel hsub, one_smul] at hmul
  have heq : (T - t) • gradient (phiLambda f T β lam t) x = x - barycenter f T β lam t x :=
    neg_injective hmul
  rw [heq]
  abel

/-! ### 3. Conditional Terminal Expectations (`Cor \ref{conditional_cor}`) -/

/-- **Corollary 2.8(1):** `a_λ(t, x) = E[X_T^* | X_t^* = x]` under the terminal Doob transition
measure `doobMeasure f T β lam t x T`. -/
theorem barycenter_eq_integral_doobMeasure (T β lam t : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    barycenter f T β lam t x = ∫ y, y ∂(doobMeasure f T β lam t x T) := by
  rw [barycenter_def, doobMeasure_T]

/-- **Corollary 2.8(2):** `u_λ^*(t, x) = -(T / λ) E[∇f(X_T^*) | X_t^* = x]` under the terminal
Doob transition measure `doobMeasure f T β lam t x T`. -/
theorem optimalDrift_eq_averaged_gradient_doobMeasure (hf : BasicAssumptions f) {T β lam t : ℝ}
    (hT : 0 < T) (hβ : 0 < β) (hlam : 0 < lam) (ht : t < T)
    (x : EuclideanSpace ℝ (Fin d)) :
    optimalDrift f T β lam t x =
      -(T / lam) • ∫ y, gradient f y ∂(doobMeasure f T β lam t x T) := by
  rw [optimalDrift_eq_averaged_gradient_measure hf hT hβ hlam ht x, doobMeasure_T]

/-- **Corollary 2.8(3):** `u_λ^*(t, x) = -((1 / (T - t)) • (x - E[X_T^* | X_t^* = x]))` under
the terminal Doob transition measure `doobMeasure f T β lam t x T`. -/
theorem optimalDrift_eq_barycentric_doobMeasure (hf : BasicAssumptions f) {T β lam t : ℝ}
    (hT : 0 < T) (hβ : 0 < β) (hlam : 0 < lam) (ht : t < T)
    (x : EuclideanSpace ℝ (Fin d)) :
    optimalDrift f T β lam t x =
      -((1 / (T - t)) • (x - ∫ y, y ∂(doobMeasure f T β lam t x T))) := by
  rw [optimalDrift_eq_barycentric hf hT hβ hlam ht x, barycenter_eq_integral_doobMeasure]

end ThreeForms

end Papers.arxiv_2605_24485

end
