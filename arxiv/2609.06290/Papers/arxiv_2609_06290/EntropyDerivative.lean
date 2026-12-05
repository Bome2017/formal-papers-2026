module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Weinan Wang, "The entropy production is not
   always monotone for the Kac equation", arXiv:2609.06290v1,
   https://arxiv.org/abs/2609.06290. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_06290.EntropyFlow
import Papers.arxiv_2609_06290.GaussianReduction

import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.ContinuousMap.Compact

/-!
# Derivative of Entropy Production Along the Kac Flow

Establishes the signed-measure Gaussian gain pairing, the pointwise PDE time derivative
$\partial_t Q(f, f) = Q(Q, f) + Q(f, Q)$ along `kacFlow`, integrability of $Q^2 / f$ and $Q L_f$,
the exact time-derivative identity (`lem:derivative`, `eq:derivative`)
$\frac{\mathrm{d}}{\mathrm{d}t} D(f(t)) = -\int_{\mathbb{R}} \frac{Q^2}{f}\,dv +
\int_{\mathbb{R}} Q L_f\,dv$, $C^\infty$ smoothness of $t \mapsto D(f(t))$ on $[0, \infty)$, and
evaluation of $\dot{D}(f_R)$ at $t = 0$.

## Main declarations

- `kacCollision_kacFlow_hasDerivWithinAt`: pointwise time derivative
  $\partial_t Q(f, f) = Q(Q, f) + Q(f, Q)$.
- `kacCollision_sq_div_kacFlow_integrable`, `kacLOp_kacFlow_integrable`: integrability of $Q^2 / f$
  and $Q L_f$ along the Kac flow.
- `kacEntropyProd_kacFlow_hasDerivWithinAt`: identity for $\frac{\mathrm{d}}{\mathrm{d}t} D(f(t))$
  (`lem:derivative`, `eq:derivative`).
- `kacEntropyProd_kacFlow_contDiffOn`, `kacEntropyProdDeriv_kacFlow_zero`: smoothness of $D(f(t))$
  and initial derivative formula for $\dot{D}(f_R)$.

## Source correspondence

- `main0905.tex` (`arXiv:2609.06290v1`): lines 203, 265–315
  (`lem:flow`, `lem:derivative`, `eq:L`, `eq:derivative`).

## Formalization notes

None.
-/

public section

noncomputable section

open Filter InformationTheory MeasureTheory Real Set
open scoped ContDiff NNReal Topology

namespace Papers.arxiv_2609_06290

/-! ### 1. Signed-measure Gaussian pairing and `∂_t Q(f, f)` (`lem:derivative`) -/

private def tempDensity (R : ℝ) (ν : RadonSignedMeasure (Set.Icc (1 : ℝ) R)) (v : ℝ) : ℝ :=
  ν.toContinuousMapDual (gaussianTempMap R v)

private theorem hasGaussBound_tempDensity {R : ℝ} (hR : 1 ≤ R)
    (ν : RadonSignedMeasure (Set.Icc (1 : ℝ) R)) : HasGaussBound (tempDensity R ν) := by
  have hRpos : 0 < R := zero_lt_one.trans_le hR
  refine (hasGaussBound_iff _).mpr
    ⟨ν.toContinuousMapDual.continuous.comp (continuous_gaussianTempMap R),
      ‖ν‖ * Real.sqrt R * (Real.sqrt (2 * π * R))⁻¹, (2 * R)⁻¹, by positivity, fun v ↦ ?_⟩
  have h1 : |tempDensity R ν v| ≤ ‖ν‖ * (Real.sqrt R * isotropicGaussianPDF R v) := by
    rw [tempDensity, ← evalTempCLM_apply, ← Real.norm_eq_abs]
    calc ‖evalTempCLM (Set.Icc (1 : ℝ) R) (gaussianTempMap R v) ν‖
        ≤ ‖evalTempCLM (Set.Icc (1 : ℝ) R) (gaussianTempMap R v)‖ * ‖ν‖ :=
          (evalTempCLM _ (gaussianTempMap R v)).le_opNorm ν
      _ ≤ ‖gaussianTempMap R v‖ * ‖ν‖ :=
          mul_le_mul_of_nonneg_right (norm_evalTempCLM_le _) (norm_nonneg ν)
      _ = ‖ν‖ * ‖gaussianTempMap R v‖ := mul_comm _ _
      _ ≤ ‖ν‖ * (Real.sqrt R * isotropicGaussianPDF R v) :=
          mul_le_mul_of_nonneg_left (norm_gaussianTempMap_le R v) (norm_nonneg ν)
  refine h1.trans_eq ?_
  rw [isotropicGaussianPDF_real_apply hRpos]
  ring_nf

private theorem tempDensity_abs_le (R : ℝ)
    (ν : RadonSignedMeasure (Set.Icc (1 : ℝ) R)) (v : ℝ) :
    |tempDensity R ν v| ≤ ‖ν‖ * Real.sqrt R * isotropicGaussianPDF R v := by
  rw [tempDensity, ← evalTempCLM_apply, ← Real.norm_eq_abs]
  calc ‖evalTempCLM (Set.Icc (1 : ℝ) R) (gaussianTempMap R v) ν‖
      ≤ ‖evalTempCLM (Set.Icc (1 : ℝ) R) (gaussianTempMap R v)‖ * ‖ν‖ :=
        (evalTempCLM _ (gaussianTempMap R v)).le_opNorm ν
    _ ≤ ‖gaussianTempMap R v‖ * ‖ν‖ :=
        mul_le_mul_of_nonneg_right (norm_evalTempCLM_le _) (norm_nonneg ν)
    _ = ‖ν‖ * ‖gaussianTempMap R v‖ := mul_comm _ _
    _ ≤ ‖ν‖ * (Real.sqrt R * isotropicGaussianPDF R v) :=
        mul_le_mul_of_nonneg_left (norm_gaussianTempMap_le R v) (norm_nonneg ν)
    _ = ‖ν‖ * Real.sqrt R * isotropicGaussianPDF R v := (mul_assoc _ _ _).symm

private theorem kacGain_sub_right {g h₁ h₂ : ℝ → ℝ} (hg : HasGaussBound g) (hh₁ : HasGaussBound h₁)
    (hh₂ : HasGaussBound h₂) (v : ℝ) :
    kacGain g (fun x ↦ h₁ x - h₂ x) v = kacGain g h₁ v - kacGain g h₂ v := by
  rw [kacGain_comm g, kacGain_comm g h₁, kacGain_comm g h₂]
  exact kacGain_sub_left hh₁ hh₂ hg v

private theorem gaussianPDF_rot_mul {R : ℝ} (hR : 0 < R) (v vStar θ : ℝ) :
    isotropicGaussianPDF R (kacVel' v vStar θ) *
      isotropicGaussianPDF R (kacVelStar' v vStar θ) =
      isotropicGaussianPDF R v * isotropicGaussianPDF R vStar := by
  simp_rw [isotropicGaussianPDF_real_apply hR]
  have hs (x y : ℝ) : (Real.sqrt (2 * π * R))⁻¹ * Real.exp (-x ^ 2 / (2 * R)) *
      ((Real.sqrt (2 * π * R))⁻¹ * Real.exp (-y ^ 2 / (2 * R))) =
      (Real.sqrt (2 * π * R))⁻¹ * (Real.sqrt (2 * π * R))⁻¹ *
        Real.exp (-(x ^ 2 + y ^ 2) / (2 * R)) := by
    rw [mul_mul_mul_comm, ← Real.exp_add]; congr 2; ring
  rw [hs, kacVel'_sq_add_kacVelStar'_sq, ← hs]

private theorem continuous_isotropicGaussianPDF_Icc' (R : ℝ) :
    Continuous (fun p : ℝ × Set.Icc (1 : ℝ) R ↦ isotropicGaussianPDF p.2.1 p.1) :=
  (continuous_isotropicGaussianPDF_comp continuous_subtype_val
    (fun T : Set.Icc (1 : ℝ) R ↦ lt_of_lt_of_le one_pos T.2.1)).comp continuous_swap

private theorem kacTempBilinear_dual_gaussian_ofMeasure {R : ℝ}
    (ρ₁ ρ₂ : Measure (Set.Icc (1 : ℝ) R)) [IsFiniteMeasure ρ₁] [IsFiniteMeasure ρ₂] (v : ℝ) :
    (kacTempBilinear R (RadonSignedMeasure.ofMeasure ρ₁)
        (RadonSignedMeasure.ofMeasure ρ₂)).toContinuousMapDual (gaussianTempMap R v) =
      kacGain (tempDensity R (RadonSignedMeasure.ofMeasure ρ₁))
        (tempDensity R (RadonSignedMeasure.ofMeasure ρ₂)) v := by
  let g₁ := tempDensity R (RadonSignedMeasure.ofMeasure ρ₁)
  let g₂ := tempDensity R (RadonSignedMeasure.ofMeasure ρ₂)
  have hg₁ w : g₁ w = ∫ a : Set.Icc (1 : ℝ) R, isotropicGaussianPDF a.1 w ∂ρ₁ := by
    simp only [g₁, tempDensity, RadonSignedMeasure.toContinuousMapDual_ofMeasure,
      gaussianTempMap_apply]
  have hg₂ w : g₂ w = ∫ b : Set.Icc (1 : ℝ) R, isotropicGaussianPDF b.1 w ∂ρ₂ := by
    simp only [g₂, tempDensity, RadonSignedMeasure.toContinuousMapDual_ofMeasure,
      gaussianTempMap_apply]
  have hslice (θ : ℝ) : Integrable (Function.uncurry fun vStar
      (p : Set.Icc (1 : ℝ) R × Set.Icc (1 : ℝ) R) ↦ isotropicGaussianPDF p.1.1 (kacVel' v vStar θ) *
        isotropicGaussianPDF p.2.1 (kacVelStar' v vStar θ)) (volume.prod (ρ₁.prod ρ₂)) := by
    have hcont : Continuous (fun q : ℝ × Set.Icc (1 : ℝ) R × Set.Icc (1 : ℝ) R ↦
        isotropicGaussianPDF q.2.1.1 (kacVel' v q.1 θ) *
          isotropicGaussianPDF q.2.2.1 (kacVelStar' v q.1 θ)) := by
      simp_rw [kacVel'_apply, kacVelStar'_apply]
      exact ((continuous_isotropicGaussianPDF_Icc' R).comp (((continuous_const.mul
        continuous_const).sub (continuous_fst.mul continuous_const)).prodMk
        (continuous_fst.comp continuous_snd))).mul ((continuous_isotropicGaussianPDF_Icc' R).comp
        (((continuous_const.mul continuous_const).add (continuous_fst.mul
          continuous_const)).prodMk (continuous_snd.comp continuous_snd)))
    refine Integrable.mono' (((integrable_isotropicGaussianPDF (E := ℝ) R).const_mul
      (R * isotropicGaussianPDF R v)).comp_fst (ρ₁.prod ρ₂)) hcont.measurable.aestronglyMeasurable
      (ae_of_all _ fun ⟨vStar, ⟨a, b⟩⟩ ↦ ?_)
    dsimp only [Function.uncurry]
    rw [Real.norm_of_nonneg
      (mul_nonneg (isotropicGaussianPDF_nonneg _ _) (isotropicGaussianPDF_nonneg _ _))]
    have hR0 : 0 ≤ R := le_trans zero_le_one (a.2.1.trans a.2.2)
    have hM := mul_le_mul (isotropicGaussianPDF_le_sqrt_mul a.2.1 a.2.2 (kacVel' v vStar θ))
      (isotropicGaussianPDF_le_sqrt_mul b.2.1 b.2.2 (kacVelStar' v vStar θ))
      (isotropicGaussianPDF_nonneg _ _) (mul_nonneg (Real.sqrt_nonneg _)
      (isotropicGaussianPDF_nonneg _ _))
    refine hM.trans_eq ?_
    by_cases hRp : 0 < R
    · calc (Real.sqrt R * isotropicGaussianPDF R (kacVel' v vStar θ)) *
            (Real.sqrt R * isotropicGaussianPDF R (kacVelStar' v vStar θ))
          = (Real.sqrt R * Real.sqrt R) * (isotropicGaussianPDF R (kacVel' v vStar θ) *
              isotropicGaussianPDF R (kacVelStar' v vStar θ)) := by ring
        _ = R * isotropicGaussianPDF R v * isotropicGaussianPDF R vStar := by
            rw [Real.mul_self_sqrt hR0, gaussianPDF_rot_mul hRp, mul_assoc]
    · simp [isotropicGaussianPDF_of_nonpos (le_of_not_gt hRp)]
  have hθ_int : Integrable (Function.uncurry fun θ
      (p : Set.Icc (1 : ℝ) R × Set.Icc (1 : ℝ) R) ↦
        isotropicGaussianPDF (tempBlend p.1 p.2 θ).1 v)
      ((volume.restrict (Set.uIoc 0 (2 * π))).prod (ρ₁.prod ρ₂)) := by
    have hcont : Continuous (fun q : ℝ × Set.Icc (1 : ℝ) R × Set.Icc (1 : ℝ) R ↦
        isotropicGaussianPDF (tempBlend q.2.1 q.2.2 q.1).1 v) :=
      (continuous_isotropicGaussianPDF_Icc' R).comp (continuous_const.prodMk
        (Continuous.subtype_mk (by simp_rw [tempBlend_coe]; fun_prop) _))
    have : IsFiniteMeasure (volume.restrict (Set.uIoc (0 : ℝ) (2 * π))) := ⟨by
      rw [Measure.restrict_apply .univ, Set.univ_inter, Real.volume_uIoc]
      exact ENNReal.ofReal_lt_top⟩
    refine Integrable.mono' (integrable_const (Real.sqrt R * isotropicGaussianPDF R v))
      hcont.measurable.aestronglyMeasurable (ae_of_all _ fun ⟨θ, ⟨a, b⟩⟩ ↦ ?_)
    dsimp only [Function.uncurry]; rw [Real.norm_of_nonneg (isotropicGaussianPDF_nonneg _ _)]
    exact isotropicGaussianPDF_le_sqrt_mul (tempBlend a b θ).2.1 (tempBlend a b θ).2.2 v
  have hrhs : kacGain g₁ g₂ v = ∫ p : Set.Icc (1 : ℝ) R × Set.Icc (1 : ℝ) R,
      kacTempKernel R (gaussianTempMap R v) p.1 p.2 ∂(ρ₁.prod ρ₂) := by
    rw [kacGain_apply, angularAvg_apply]
    have hinner (θ : ℝ) : (∫ vStar : ℝ, g₁ (kacVel' v vStar θ) * g₂ (kacVelStar' v vStar θ)) =
        ∫ p : Set.Icc (1 : ℝ) R × Set.Icc (1 : ℝ) R,
          isotropicGaussianPDF (tempBlend p.1 p.2 θ).1 v ∂(ρ₁.prod ρ₂) := by
      simp_rw [hg₁, hg₂, ← integral_prod_mul]; rw [integral_integral_swap (hslice θ)]
      refine integral_congr_ae (ae_of_all _ fun ⟨a, b⟩ ↦ ?_); dsimp only; rw [tempBlend_coe]
      exact integral_kacVel'_isotropicGaussianPDF (lt_of_lt_of_le one_pos a.2.1)
        (lt_of_lt_of_le one_pos b.2.1) v θ
    simp_rw [hinner]; rw [intervalIntegral_integral_swap hθ_int, ← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun ⟨a, b⟩ ↦ by
      simp only [kacTempKernel_apply, angularAvg_apply, gaussianTempMap_apply])
  have hker_int : Integrable (fun p : Set.Icc (1 : ℝ) R × Set.Icc (1 : ℝ) R ↦
      kacTempKernel R (gaussianTempMap R v) p.1 p.2) (ρ₁.prod ρ₂) :=
    Integrable.mono' (integrable_const (Real.sqrt R * isotropicGaussianPDF R v))
      (continuous_eval.comp (((continuous_kacTempKernel R (gaussianTempMap R v)).comp
        continuous_fst).prodMk continuous_snd)).measurable.aestronglyMeasurable
      (ae_of_all _ fun ⟨a, b⟩ ↦ ((kacTempKernel R (gaussianTempMap R v) a).norm_coe_le_norm
        b).trans ((norm_kacTempKernel_le R (gaussianTempMap R v) a).trans
        (norm_gaussianTempMap_le R v)))
  rw [kacTempBilinear_integral, RadonSignedMeasure.toContinuousMapDual_ofMeasure]
  refine (Eq.trans ?_ hrhs.symm); rw [integral_prod _ hker_int]
  exact integral_congr_ae (ae_of_all _ fun a ↦ by
    rw [kacTempOuter_apply, RadonSignedMeasure.toContinuousMapDual_ofMeasure])

private theorem kacTempBilinear_dual_gaussian {R : ℝ} (hR : 1 ≤ R)
    (ν₁ ν₂ : RadonSignedMeasure (Set.Icc (1 : ℝ) R)) (v : ℝ) :
    (kacTempBilinear R ν₁ ν₂).toContinuousMapDual (gaussianTempMap R v) =
      kacGain (tempDensity R ν₁) (tempDensity R ν₂) v := by
  have hs (μ : RadonSignedMeasure (Set.Icc (1 : ℝ) R)) :
      tempDensity R μ = fun w ↦ tempDensity R μ.posPart w - tempDensity R μ.negPart w := by
    ext w
    change μ.toContinuousMapDual (gaussianTempMap R w) = _
    conv_lhs => rw [← μ.posPart_sub_negPart]
    rw [map_sub, sub_apply]
    simp [tempDensity]
  have h1p := hasGaussBound_tempDensity hR ν₁.posPart
  have h1n := hasGaussBound_tempDensity hR ν₁.negPart
  have h2p := hasGaussBound_tempDensity hR ν₂.posPart
  have h2n := hasGaussBound_tempDensity hR ν₂.negPart
  have h1 := hasGaussBound_tempDensity hR ν₁
  have hrhs : kacGain (tempDensity R ν₁) (tempDensity R ν₂) v =
      (kacGain (tempDensity R ν₁.posPart) (tempDensity R ν₂.posPart) v -
        kacGain (tempDensity R ν₁.negPart) (tempDensity R ν₂.posPart) v) -
      (kacGain (tempDensity R ν₁.posPart) (tempDensity R ν₂.negPart) v -
        kacGain (tempDensity R ν₁.negPart) (tempDensity R ν₂.negPart) v) := by
    rw [hs ν₂, kacGain_sub_right h1 h2p h2n v, hs ν₁,
      kacGain_sub_left h1p h1n h2p v, kacGain_sub_left h1p h1n h2n v]
  rw [hrhs]
  have hlhs : (kacTempBilinear R ν₁ ν₂).toContinuousMapDual (gaussianTempMap R v) =
      ((kacTempBilinear R ν₁.posPart ν₂.posPart).toContinuousMapDual (gaussianTempMap R v) -
        (kacTempBilinear R ν₁.negPart ν₂.posPart).toContinuousMapDual (gaussianTempMap R v)) -
      ((kacTempBilinear R ν₁.posPart ν₂.negPart).toContinuousMapDual (gaussianTempMap R v) -
        (kacTempBilinear R ν₁.negPart ν₂.negPart).toContinuousMapDual (gaussianTempMap R v)) := by
    conv_lhs => rw [← ν₁.posPart_sub_negPart, ← ν₂.posPart_sub_negPart]
    simp only [map_sub, sub_apply]
  rw [hlhs]
  simp_rw [RadonSignedMeasure.posPart_def, RadonSignedMeasure.negPart_def,
    kacTempBilinear_dual_gaussian_ofMeasure]

private theorem tempDensity_kacMeasureFlow (p R : ℝ) (hR : 1 ≤ R) (t : ℝ) :
    tempDensity R (kacMeasureFlow p R hR t) = kacFlow p R hR t :=
  funext fun w ↦ by rw [tempDensity, ← kacFlow_apply]

private theorem tempDensity_kacMeasureFlow_deriv {p R : ℝ} (hR : 1 ≤ R) (hp0 : 0 ≤ p)
    (hp1 : p ≤ 1) {t : ℝ} (ht : 0 ≤ t) :
    tempDensity R (kacTempBilinear R (kacMeasureFlow p R hR t) (kacMeasureFlow p R hR t) -
        kacMeasureFlow p R hR t) =
      kacCollision (kacFlow p R hR t) (kacFlow p R hR t) := by
  ext w
  rw [tempDensity]
  simp only [map_sub, sub_apply]
  rw [kacTempBilinear_kacMeasureFlow_gaussian hR hp0 hp1 ht w, ← kacFlow_apply,
    kacCollision_kacFlow_eq_kacGain_sub hR hp0 hp1 ht w]

private theorem tempDensity_kacTempBilinear_left {p R : ℝ} (hR : 1 ≤ R) (hp0 : 0 ≤ p)
    (hp1 : p ≤ 1) {t : ℝ} (ht : 0 ≤ t) (ν : RadonSignedMeasure (Set.Icc (1 : ℝ) R)) :
    tempDensity R (kacTempBilinear R ν (kacMeasureFlow p R hR t) - ν) =
      kacCollision (tempDensity R ν) (kacFlow p R hR t) := by
  ext v
  rw [tempDensity]
  simp only [map_sub, sub_apply]
  rw [kacTempBilinear_dual_gaussian hR ν (kacMeasureFlow p R hR t) v,
    tempDensity_kacMeasureFlow p R hR t]
  obtain ⟨ha, hb⟩ := hasGaussBound_kacIntegrable (hasGaussBound_tempDensity hR ν)
    (tempDensity_kacMeasureFlow p R hR t ▸ hasGaussBound_tempDensity hR (kacMeasureFlow p R hR t)) v
  rw [kacCollision_eq_kacGain_sub (kacFlow_isProbabilityDensity hR hp0 hp1 ht).integrable
    (fun θ _ ↦ ha θ) hb, (kacFlow_isProbabilityDensity hR hp0 hp1 ht).integral_eq_one, mul_one,
    tempDensity]

private theorem tempDensity_kacMeasureFlow_second_deriv {p R : ℝ} (hR : 1 ≤ R) (hp0 : 0 ≤ p)
    (hp1 : p ≤ 1) {t : ℝ} (ht : 0 ≤ t) (v : ℝ) :
    evalTempCLM (Set.Icc (1 : ℝ) R) (gaussianTempMap R v)
        (kacTempBilinear R (kacTempBilinear R (kacMeasureFlow p R hR t)
            (kacMeasureFlow p R hR t) - kacMeasureFlow p R hR t) (kacMeasureFlow p R hR t) +
          kacTempBilinear R (kacMeasureFlow p R hR t)
            (kacTempBilinear R (kacMeasureFlow p R hR t) (kacMeasureFlow p R hR t) -
              kacMeasureFlow p R hR t) -
          (kacTempBilinear R (kacMeasureFlow p R hR t) (kacMeasureFlow p R hR t) -
            kacMeasureFlow p R hR t)) =
      kacCollision (kacCollision (kacFlow p R hR t) (kacFlow p R hR t)) (kacFlow p R hR t) v +
        kacCollision (kacFlow p R hR t)
          (kacCollision (kacFlow p R hR t) (kacFlow p R hR t)) v := by
  let μ := kacMeasureFlow p R hR t
  let μ' := kacTempBilinear R μ μ - μ
  have hQ_eq := tempDensity_kacMeasureFlow_deriv hR hp0 hp1 ht
  have hf_eq := tempDensity_kacMeasureFlow p R hR t
  have hf_gb : HasGaussBound (kacFlow p R hR t) := by
    rw [← hf_eq]; exact hasGaussBound_tempDensity hR μ
  have hQ_gb : HasGaussBound (kacCollision (kacFlow p R hR t) (kacFlow p R hR t)) := by
    rw [← hQ_eq]; exact hasGaussBound_tempDensity hR μ'
  obtain ⟨h2a, h2b⟩ := hasGaussBound_kacIntegrable hf_gb hQ_gb v
  have hleft := congrFun (tempDensity_kacTempBilinear_left hR hp0 hp1 ht μ') v
  have hright : (kacTempBilinear R μ μ').toContinuousMapDual (gaussianTempMap R v) =
      kacCollision (kacFlow p R hR t) (kacCollision (kacFlow p R hR t) (kacFlow p R hR t)) v := by
    rw [kacTempBilinear_dual_gaussian hR μ μ' v, hf_eq, hQ_eq,
      kacCollision_eq_kacGain_sub (integrable_kacCollision_kacFlow hR hp0 hp1 ht)
        (fun θ _ ↦ h2a θ) h2b,
      integral_kacCollision_kacFlow_eq_zero hR hp0 hp1 ht, mul_zero, sub_zero]
  rw [evalTempCLM_apply]
  change (kacTempBilinear R μ' μ + kacTempBilinear R μ μ' - μ').toContinuousMapDual
    (gaussianTempMap R v) = _
  simp only [map_sub, map_add, sub_apply, add_apply]
  rw [← hright]
  have hleft' : (kacTempBilinear R μ' μ).toContinuousMapDual (gaussianTempMap R v) -
      μ'.toContinuousMapDual (gaussianTempMap R v) =
      kacCollision (kacCollision (kacFlow p R hR t) (kacFlow p R hR t))
        (kacFlow p R hR t) v := by
    change tempDensity R (kacTempBilinear R μ' (kacMeasureFlow p R hR t) - μ') v = _ at hleft
    rw [tempDensity, map_sub, sub_apply] at hleft
    rwa [hQ_eq] at hleft
  linarith

/-- Pointwise time derivative of the collision term along the Kac flow:
$\partial_t Q(f, f) = Q(Q, f) + Q(f, Q)$ on $[0, \infty)$ (`lem:derivative`). -/
theorem kacCollision_kacFlow_hasDerivWithinAt {p R : ℝ} (hR : 1 ≤ R) (hp0 : 0 ≤ p)
    (hp1 : p ≤ 1) {t : ℝ} (ht : 0 ≤ t) (v : ℝ) :
    HasDerivWithinAt (fun s ↦ kacCollision (kacFlow p R hR s) (kacFlow p R hR s) v)
      (kacCollision (kacCollision (kacFlow p R hR t) (kacFlow p R hR t))
        (kacFlow p R hR t) v +
       kacCollision (kacFlow p R hR t)
        (kacCollision (kacFlow p R hR t) (kacFlow p R hR t)) v)
      (Set.Ici 0) t := by
  let μ := kacMeasureFlow p R hR
  let ν := fun s ↦ kacTempBilinear R (μ s) (μ s) - μ s
  let μ' := kacTempBilinear R (μ t) (μ t) - μ t
  have hμ : HasDerivWithinAt μ μ' (Set.Ici 0) t := kacMeasureFlow_hasDerivWithinAt hR hp0 hp1 ht
  have hB : HasDerivWithinAt (fun s ↦ kacTempBilinear R (μ s) (μ s))
      (kacTempBilinear R μ' (μ t) + kacTempBilinear R (μ t) μ') (Set.Ici 0) t :=
    ((kacTempBilinear R).hasFDerivAt.comp_hasDerivWithinAt t hμ).clm_apply hμ
  have hν : HasDerivWithinAt ν (kacTempBilinear R μ' (μ t) + kacTempBilinear R (μ t) μ' - μ')
      (Set.Ici 0) t := hB.sub hμ
  have heval := (evalTempCLM (Set.Icc (1 : ℝ) R)
    (gaussianTempMap R v)).hasFDerivAt.comp_hasDerivWithinAt t hν
  have heq : ∀ s ∈ Set.Ici (0 : ℝ),
      evalTempCLM (Set.Icc (1 : ℝ) R) (gaussianTempMap R v) (ν s) =
        kacCollision (kacFlow p R hR s) (kacFlow p R hR s) v := fun s hs ↦ by
    simpa only [evalTempCLM_apply, tempDensity] using
      congrFun (tempDensity_kacMeasureFlow_deriv hR hp0 hp1 hs) v
  exact (tempDensity_kacMeasureFlow_second_deriv hR hp0 hp1 ht v ▸ heval).congr
    (fun s hs ↦ (heq s hs).symm) (heq t ht).symm

private theorem kacCollision_deriv_kacFlow_data {p R : ℝ} (hR : 1 ≤ R) (hp0 : 0 ≤ p)
    (hp1 : p ≤ 1) {t : ℝ} (ht : 0 ≤ t) :
    Continuous (fun v ↦
        kacCollision (kacCollision (kacFlow p R hR t) (kacFlow p R hR t)) (kacFlow p R hR t) v +
        kacCollision (kacFlow p R hR t)
          (kacCollision (kacFlow p R hR t) (kacFlow p R hR t)) v) ∧
      ∀ v : ℝ,
        |kacCollision (kacCollision (kacFlow p R hR t) (kacFlow p R hR t)) (kacFlow p R hR t) v +
          kacCollision (kacFlow p R hR t)
            (kacCollision (kacFlow p R hR t) (kacFlow p R hR t)) v| ≤
          6 * Real.sqrt R * isotropicGaussianPDF R v := by
  let μ := kacMeasureFlow p R hR t
  let μ' := kacTempBilinear R μ μ - μ
  let ν := kacTempBilinear R μ' μ + kacTempBilinear R μ μ' - μ'
  have h_eq : (fun v ↦
      kacCollision (kacCollision (kacFlow p R hR t) (kacFlow p R hR t)) (kacFlow p R hR t) v +
      kacCollision (kacFlow p R hR t)
        (kacCollision (kacFlow p R hR t) (kacFlow p R hR t)) v) = tempDensity R ν := by
    ext v
    simpa only [evalTempCLM_apply, tempDensity] using
      (tempDensity_kacMeasureFlow_second_deriv hR hp0 hp1 ht v).symm
  have hμn : ‖μ‖ = 1 := (kacMeasureFlow_prob hR hp0 hp1 ht).2
  have hμ'n : ‖μ'‖ ≤ 2 := by
    refine (norm_sub_le _ _).trans ?_
    linarith [(norm_kacTempBilinear_le R μ μ).trans_eq (by rw [hμn, mul_one]), hμn]
  have hνn : ‖ν‖ ≤ 6 := by
    refine (norm_sub_le _ _).trans ((add_le_add (norm_add_le _ _) hμ'n).trans ?_)
    have h1 := (norm_kacTempBilinear_le R μ' μ).trans (by rw [hμn, mul_one])
    have h2 := (norm_kacTempBilinear_le R μ μ').trans (by rw [hμn, one_mul])
    linarith
  refine ⟨h_eq ▸ (hasGaussBound_tempDensity hR ν).continuous, fun v ↦ ?_⟩
  rw [congrFun h_eq v]
  exact (tempDensity_abs_le R ν v).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hνn (Real.sqrt_nonneg _))
      (isotropicGaussianPDF_nonneg _ _))

/-! ### 2. Integrability of $Q^2 / f$ and $Q L_f$, and `lem:derivative` (`eq:derivative`) -/

/-- Integrability of $Q(f(t), f(t))^2 / f(t)$ on $\mathbb{R}$ for $0 < p \le 1$, $R \ge 1$,
$t \ge 0$. -/
theorem kacCollision_sq_div_kacFlow_integrable {p R : ℝ} (hR : 1 ≤ R) (hp0 : 0 < p)
    (hp1 : p ≤ 1) {t : ℝ} (ht : 0 ≤ t) :
    Integrable (fun v : ℝ ↦
      kacCollision (kacFlow p R hR t) (kacFlow p R hR t) v ^ 2 / kacFlow p R hR t v) volume := by
  have hRpos : 0 < R := zero_lt_one.trans_le hR
  have hcont : Continuous (fun v : ℝ ↦
      kacCollision (kacFlow p R hR t) (kacFlow p R hR t) v ^ 2 / kacFlow p R hR t v) :=
    ((continuous_kacCollision_kacFlow hR hp0.le hp1 ht).pow 2).div
      (kacFlow_continuous_space hR hp0.le hp1 ht) fun v ↦ (kacFlow_pos hR hp0 hp1 ht v).ne'
  refine ((integrable_isotropicGaussianPDF (E := ℝ) R).const_mul
    (4 * R / (p * Real.exp (-t)))).mono' hcont.aestronglyMeasurable (ae_of_all _ fun v ↦ ?_)
  have hfpos := kacFlow_pos hR hp0 hp1 ht v
  have hflo := kacFlow_lower_bound hR hp0.le hp1 ht v
  have hQhi := kacCollision_kacFlow_abs_le hR hp0.le hp1 ht v
  rw [Real.norm_of_nonneg (div_nonneg (sq_nonneg _) hfpos.le), div_le_iff₀ hfpos]
  have hsq : kacCollision (kacFlow p R hR t) (kacFlow p R hR t) v ^ 2 ≤
      4 * R * isotropicGaussianPDF R v * isotropicGaussianPDF R v := by
    rw [← sq_abs (kacCollision (kacFlow p R hR t) (kacFlow p R hR t) v)]
    refine (pow_le_pow_left₀ (abs_nonneg _) hQhi 2).trans_eq ?_
    rw [mul_pow, mul_pow, Real.sq_sqrt hRpos.le]; ring
  have hcpos : 0 < p * Real.exp (-t) := mul_pos hp0 (Real.exp_pos _)
  calc kacCollision (kacFlow p R hR t) (kacFlow p R hR t) v ^ 2
      ≤ 4 * R * isotropicGaussianPDF R v * isotropicGaussianPDF R v := hsq
    _ = (4 * R / (p * Real.exp (-t)) * isotropicGaussianPDF R v) *
          (p * Real.exp (-t) * isotropicGaussianPDF R v) := by field_simp [hcpos.ne']
    _ ≤ (4 * R / (p * Real.exp (-t)) * isotropicGaussianPDF R v) * kacFlow p R hR t v :=
        mul_le_mul_of_nonneg_left hflo
          (mul_nonneg (by positivity) (isotropicGaussianPDF_nonneg _ _))

private theorem kacLOp_kacFlow_bounded_continuous {p R : ℝ} (hR : 1 ≤ R) (hp0 : 0 < p)
    (hp1 : p ≤ 1) {t : ℝ} (ht : 0 ≤ t) :
    Continuous (kacLOp (kacFlow p R hR t)) ∧
      ∃ M : ℝ, 0 ≤ M ∧ ∀ v : ℝ, |kacLOp (kacFlow p R hR t) v| ≤ M := by
  have hRpos : 0 < R := zero_lt_one.trans_le hR
  let f := kacFlow p R hR t
  let c₁ := p * Real.exp (-t)
  let c₂ := Real.sqrt R
  have hc₁ : 0 < c₁ := mul_pos hp0 (Real.exp_pos _)
  have hc₂ : 0 < c₂ := Real.sqrt_pos.mpr hRpos
  have hratio_lo (v : ℝ) : c₁ ≤ f v / isotropicGaussianPDF R v :=
    (le_div_iff₀ (isotropicGaussianPDF_pos hRpos v)).mpr (kacFlow_lower_bound hR hp0.le hp1 ht v)
  have hratio_hi (v : ℝ) : f v / isotropicGaussianPDF R v ≤ c₂ :=
    (div_le_iff₀ (isotropicGaussianPDF_pos hRpos v)).mpr (kacFlow_upper_bound hR hp0.le hp1 ht v)
  have hlog_bd (v vStar θ : ℝ) :
      |Real.log (f v * f vStar / (f (kacVel' v vStar θ) * f (kacVelStar' v vStar θ)))| ≤
        2 * Real.log (c₂ / c₁) := by
    have hm1 := isotropicGaussianPDF_pos hRpos v
    have hm2 := isotropicGaussianPDF_pos hRpos vStar
    have hm3 := isotropicGaussianPDF_pos hRpos (kacVel' v vStar θ)
    have hm4 := isotropicGaussianPDF_pos hRpos (kacVelStar' v vStar θ)
    have hf1 := kacFlow_pos hR hp0 hp1 ht v
    have hf2 := kacFlow_pos hR hp0 hp1 ht vStar
    have hf3 := kacFlow_pos hR hp0 hp1 ht (kacVel' v vStar θ)
    have hf4 := kacFlow_pos hR hp0 hp1 ht (kacVelStar' v vStar θ)
    have hquot : f v * f vStar / (f (kacVel' v vStar θ) * f (kacVelStar' v vStar θ)) =
        ((f v / isotropicGaussianPDF R v) * (f vStar / isotropicGaussianPDF R vStar)) /
          ((f (kacVel' v vStar θ) / isotropicGaussianPDF R (kacVel' v vStar θ)) *
            (f (kacVelStar' v vStar θ) / isotropicGaussianPDF R (kacVelStar' v vStar θ))) := by
      field_simp [hm1.ne', hm2.ne', hm3.ne', hm4.ne', hf3.ne', hf4.ne']
      rw [mul_assoc (f v * f vStar), mul_assoc (f v * f vStar), gaussianPDF_rot_mul hRpos]
    have hup : f v * f vStar / (f (kacVel' v vStar θ) * f (kacVelStar' v vStar θ)) ≤
        (c₂ / c₁) ^ 2 := by
      rw [hquot]
      have hnum : (f v / isotropicGaussianPDF R v) * (f vStar / isotropicGaussianPDF R vStar) ≤
          c₂ * c₂ :=
        mul_le_mul (hratio_hi v) (hratio_hi vStar) (div_nonneg hf2.le hm2.le) hc₂.le
      have hden : c₁ * c₁ ≤ (f (kacVel' v vStar θ) / isotropicGaussianPDF R (kacVel' v vStar θ)) *
          (f (kacVelStar' v vStar θ) / isotropicGaussianPDF R (kacVelStar' v vStar θ)) :=
        mul_le_mul (hratio_lo _) (hratio_lo _) hc₁.le (div_nonneg hf3.le hm3.le)
      exact (div_le_div₀ (mul_nonneg hc₂.le hc₂.le)
        hnum (mul_pos hc₁ hc₁) hden).trans_eq (by rw [sq, div_mul_div_comm])
    have hlo : ((c₂ / c₁) ^ 2)⁻¹ ≤
        f v * f vStar / (f (kacVel' v vStar θ) * f (kacVelStar' v vStar θ)) := by
      rw [hquot]
      have hnum : c₁ * c₁ ≤ (f v / isotropicGaussianPDF R v) *
          (f vStar / isotropicGaussianPDF R vStar) :=
        mul_le_mul (hratio_lo v) (hratio_lo vStar) hc₁.le (div_nonneg hf1.le hm1.le)
      have hden : (f (kacVel' v vStar θ) / isotropicGaussianPDF R (kacVel' v vStar θ)) *
          (f (kacVelStar' v vStar θ) / isotropicGaussianPDF R (kacVelStar' v vStar θ)) ≤ c₂ * c₂ :=
        mul_le_mul (hratio_hi _) (hratio_hi _) (div_nonneg hf4.le hm4.le) hc₂.le
      have hdiv : c₁ * c₁ / (c₂ * c₂) ≤
          (f v / isotropicGaussianPDF R v * (f vStar / isotropicGaussianPDF R vStar)) /
            (f (kacVel' v vStar θ) / isotropicGaussianPDF R (kacVel' v vStar θ) *
              (f (kacVelStar' v vStar θ) / isotropicGaussianPDF R (kacVelStar' v vStar θ))) :=
        (div_le_div_of_nonneg_left (mul_nonneg hc₁.le hc₁.le)
          (mul_pos (div_pos hf3 hm3) (div_pos hf4 hm4)) hden).trans
          (div_le_div_of_nonneg_right hnum
            (mul_nonneg (div_nonneg hf3.le hm3.le) (div_nonneg hf4.le hm4.le)))
      rwa [show c₁ * c₁ / (c₂ * c₂) = ((c₂ / c₁) ^ 2)⁻¹ from by
        field_simp [hc₁.ne', hc₂.ne']] at hdiv
    have hlog_hi := Real.log_le_log (by positivity) hup
    have hlog_lo := Real.log_le_log (by positivity) hlo
    rw [Real.log_pow, Nat.cast_two] at hlog_hi
    rw [Real.log_inv, Real.log_pow, Nat.cast_two] at hlog_lo
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have h1c2 : c₁ ≤ c₂ := (hratio_lo 0).trans (hratio_hi 0)
  have hM0 : 0 ≤ 2 * Real.log (c₂ / c₁) :=
    mul_nonneg two_pos.le (Real.log_nonneg ((one_le_div hc₁).mpr h1c2))
  let M := 2 * Real.log (c₂ / c₁)
  have hf_cont := kacFlow_continuous_space hR hp0.le hp1 ht
  have hf_prob := kacFlow_isProbabilityDensity hR hp0.le hp1 ht
  let Φ : ℝ × ℝ → ℝ → ℝ := fun q vStar ↦ f vStar *
    Real.log (f q.1 * f vStar / (f (kacVel' q.1 vStar q.2) * f (kacVelStar' q.1 vStar q.2)))
  have hΦ_cont : Continuous (fun qv : (ℝ × ℝ) × ℝ ↦ Φ qv.1 qv.2) := by
    have hv1 : Continuous (fun qv : (ℝ × ℝ) × ℝ ↦ kacVel' qv.1.1 qv.2 qv.1.2) := by
      simp_rw [kacVel'_def]; fun_prop
    have hv2 : Continuous (fun qv : (ℝ × ℝ) × ℝ ↦ kacVelStar' qv.1.1 qv.2 qv.1.2) := by
      simp_rw [kacVelStar'_def]; fun_prop
    exact (hf_cont.comp continuous_snd).mul (Continuous.log
      (((hf_cont.comp (continuous_fst.comp continuous_fst)).mul (hf_cont.comp continuous_snd)).div
        ((hf_cont.comp hv1).mul (hf_cont.comp hv2))
        fun _ ↦ mul_ne_zero (kacFlow_pos hR hp0 hp1 ht _).ne'
          (kacFlow_pos hR hp0 hp1 ht _).ne')
      fun _ ↦ div_ne_zero (mul_ne_zero (kacFlow_pos hR hp0 hp1 ht _).ne'
        (kacFlow_pos hR hp0 hp1 ht _).ne') (mul_ne_zero (kacFlow_pos hR hp0 hp1 ht _).ne'
        (kacFlow_pos hR hp0 hp1 ht _).ne'))
  have hΦ_bd (q : ℝ × ℝ) (vStar : ℝ) : ‖Φ q vStar‖ ≤ M * f vStar := by
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hf_prob.nonneg vStar), mul_comm]
    exact mul_le_mul_of_nonneg_right (hlog_bd q.1 vStar q.2) (hf_prob.nonneg vStar)
  have hinner_cont : Continuous (fun q : ℝ × ℝ ↦ ∫ vStar : ℝ, Φ q vStar) :=
    continuous_of_dominated (fun q ↦ (hΦ_cont.comp (continuous_const.prodMk
      continuous_id)).aestronglyMeasurable) (fun q ↦ ae_of_all _ (hΦ_bd q))
      (hf_prob.integrable.const_mul M) (ae_of_all _ fun vStar ↦
      hΦ_cont.comp (continuous_id.prodMk continuous_const))
  have hinner_bd (q : ℝ × ℝ) : |∫ vStar : ℝ, Φ q vStar| ≤ M := by
    have hintq : Integrable (Φ q) volume :=
      (hf_prob.integrable.const_mul M).mono'
        (hΦ_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
        (ae_of_all _ (hΦ_bd q))
    refine (abs_integral_le_integral_abs).trans ((integral_mono hintq.abs
      (hf_prob.integrable.const_mul M) fun vStar ↦ by
        simpa only [Real.norm_eq_abs] using hΦ_bd q vStar).trans_eq ?_)
    rw [integral_const_mul, hf_prob.integral_eq_one, mul_one]
  refine ⟨?_, M, hM0, fun v ↦ ?_⟩
  · have heq : kacLOp f = fun v ↦ (2 * π)⁻¹ * ∫ θ in (0 : ℝ)..(2 * π),
        (∫ vStar : ℝ, Φ (v, θ) vStar) := by
      ext v; rw [kacLOp_apply, angularAvg_apply]
    rw [heq]
    refine continuous_const.mul (intervalIntegral.continuous_of_dominated_interval
      (bound := fun _ ↦ M) (fun v ↦ (hinner_cont.comp (continuous_const.prodMk
        continuous_id)).aestronglyMeasurable)
      (fun v ↦ ae_of_all _ fun θ _ ↦ by simpa only [Real.norm_eq_abs] using hinner_bd (v, θ))
      intervalIntegrable_const (ae_of_all _ fun θ _ ↦
        hinner_cont.comp (continuous_id.prodMk continuous_const)))
  · rw [kacLOp_apply]
    exact (abs_angularAvg_le _).trans ((angularAvg_mono
      ((hinner_cont.comp (continuous_const.prodMk continuous_id)).abs.intervalIntegrable _ _)
      intervalIntegrable_const fun θ _ ↦ hinner_bd (v, θ)).trans_eq (angularAvg_const M))

/-- Integrability of $Q(f(t), f(t)) L_{f(t)}$ on $\mathbb{R}$ for $0 < p \le 1$, $R \ge 1$,
$t \ge 0$. -/
theorem kacLOp_kacFlow_integrable {p R : ℝ} (hR : 1 ≤ R) (hp0 : 0 < p) (hp1 : p ≤ 1)
    {t : ℝ} (ht : 0 ≤ t) :
    Integrable (fun v : ℝ ↦
      kacCollision (kacFlow p R hR t) (kacFlow p R hR t) v *
        kacLOp (kacFlow p R hR t) v) volume := by
  obtain ⟨hL_cont, M, _, hL_bd⟩ := kacLOp_kacFlow_bounded_continuous hR hp0 hp1 ht
  have hcont := (continuous_kacCollision_kacFlow hR hp0.le hp1 ht).mul hL_cont
  refine ((integrable_isotropicGaussianPDF (E := ℝ) R).const_mul
    (2 * Real.sqrt R * M)).mono' hcont.aestronglyMeasurable (ae_of_all _ fun v ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul]
  exact (mul_le_mul (kacCollision_kacFlow_abs_le hR hp0.le hp1 ht v) (hL_bd v)
    (abs_nonneg _) ((abs_nonneg _).trans
      (kacCollision_kacFlow_abs_le hR hp0.le hp1 ht v))).trans_eq (by ring)

private theorem neg_integral_kacCollision_deriv_mul_log {p R : ℝ} (hR : 1 ≤ R) (hp0 : 0 < p)
    (hp1 : p ≤ 1) {t : ℝ} (ht : 0 ≤ t) :
    -(∫ v : ℝ, (kacCollision (kacCollision (kacFlow p R hR t) (kacFlow p R hR t))
        (kacFlow p R hR t) v +
        kacCollision (kacFlow p R hR t)
          (kacCollision (kacFlow p R hR t) (kacFlow p R hR t)) v) *
        Real.log (kacFlow p R hR t v)) =
      ∫ v : ℝ, kacCollision (kacFlow p R hR t) (kacFlow p R hR t) v *
        kacLOp (kacFlow p R hR t) v := by
  let μθ : Measure ℝ := volume.restrict (Ioc (0 : ℝ) (2 * π))
  have : IsFiniteMeasure μθ := ⟨by
    rw [Measure.restrict_apply .univ, univ_inter, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
  let f := kacFlow p R hR t
  let Q := kacCollision f f
  obtain ⟨C, hC0, hlog⟩ := kacFlow_log_abs_le hR hp0 hp1 ht
  have hf_int : Integrable (fun v ↦ (1 + v ^ 2) * isotropicGaussianPDF R v) volume := by
    simpa only [one_mul] using integrable_one_add_sq_mul_gaussian 1 R
  have hf_bound (v : ℝ) : |f v| ≤ 2 * Real.sqrt R * isotropicGaussianPDF R v := by
    rw [abs_of_nonneg (kacFlow_pos hR hp0 hp1 ht v).le, mul_assoc]
    exact (kacFlow_upper_bound hR hp0.le hp1 ht v).trans
      (le_mul_of_one_le_left
        (mul_nonneg (Real.sqrt_nonneg _) (isotropicGaussianPDF_nonneg _ _)) one_le_two)
  have hQ_bound (v : ℝ) : |Q v| ≤ 2 * Real.sqrt R * isotropicGaussianPDF R v :=
    kacCollision_kacFlow_abs_le hR hp0.le hp1 ht v
  have hQ_cont : Continuous Q := continuous_kacCollision_kacFlow hR hp0.le hp1 ht
  have hf_cont : Continuous f := kacFlow_continuous_space hR hp0.le hp1 ht
  have hlog_cont : Continuous (fun v ↦ Real.log (f v)) :=
    hf_cont.log fun v ↦ (kacFlow_pos hR hp0 hp1 ht v).ne'
  have hdom_vel_v : Integrable (fun q : ℝ × ℝ ↦
      (4 * R * C) * (((1 + q.1 ^ 2) * isotropicGaussianPDF R q.1) * isotropicGaussianPDF R q.2 +
        isotropicGaussianPDF R q.1 * ((1 + q.2 ^ 2) * isotropicGaussianPDF R q.2))) volume := by
    rw [Measure.volume_eq_prod]
    exact ((hf_int.mul_prod (integrable_isotropicGaussianPDF R)).add
      ((integrable_isotropicGaussianPDF R).mul_prod hf_int)).const_mul (4 * R * C)
  have hk_prod (g₁ g₂ : ℝ → ℝ) (hg₁c : Continuous g₁) (hg₂c : Continuous g₂)
      (hg₁b : ∀ v, |g₁ v| ≤ 2 * Real.sqrt R * isotropicGaussianPDF R v)
      (hg₂b : ∀ v, |g₂ v| ≤ 2 * Real.sqrt R * isotropicGaussianPDF R v)
      (φ : ℝ × ℝ → ℝ) (hφc : Continuous φ)
      (hφb : ∀ q : ℝ × ℝ, φ q ^ 2 ≤ q.1 ^ 2 + q.2 ^ 2) :
      Integrable (fun q : ℝ × ℝ ↦ g₁ q.1 * g₂ q.2 * Real.log (f (φ q))) volume := by
    have hc : Continuous (fun q : ℝ × ℝ ↦ g₁ q.1 * g₂ q.2 * Real.log (f (φ q))) :=
      ((hg₁c.comp continuous_fst).mul (hg₂c.comp continuous_snd)).mul (hlog_cont.comp hφc)
    refine hdom_vel_v.mono' hc.aestronglyMeasurable (ae_of_all _ fun ⟨v, vStar⟩ ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_mul]
    have hlogφ : |Real.log (f (φ (v, vStar)))| ≤ C * ((1 + v ^ 2) + (1 + vStar ^ 2)) :=
      (hlog t ⟨ht, le_rfl⟩ _).trans (mul_le_mul_of_nonneg_left (by linarith [hφb (v, vStar)]) hC0)
    have h1 := mul_le_mul (hg₁b v) (hg₂b vStar) (abs_nonneg _) ((abs_nonneg _).trans (hg₁b v))
    have h2 := mul_le_mul h1 hlogφ (abs_nonneg _)
      ((mul_nonneg (abs_nonneg _) (abs_nonneg _)).trans h1)
    refine h2.trans_eq ?_
    have hsq : Real.sqrt R * Real.sqrt R = R := Real.mul_self_sqrt (by linarith)
    calc 2 * Real.sqrt R * isotropicGaussianPDF R v *
          (2 * Real.sqrt R * isotropicGaussianPDF R vStar) *
          (C * (1 + v ^ 2 + (1 + vStar ^ 2)))
        = (4 * (Real.sqrt R * Real.sqrt R) * C) *
            (((1 + v ^ 2) * isotropicGaussianPDF R v) * isotropicGaussianPDF R vStar +
              isotropicGaussianPDF R v * ((1 + vStar ^ 2) * isotropicGaussianPDF R vStar)) := by
          ring
      _ = _ := by rw [hsq]
  have hint_Qf := hk_prod Q f hQ_cont hf_cont hQ_bound hf_bound Prod.fst continuous_fst
    fun q ↦ by linarith [sq_nonneg q.2]
  have hint_fQ := hk_prod f Q hf_cont hQ_cont hf_bound hQ_bound Prod.fst continuous_fst
    fun q ↦ by linarith [sq_nonneg q.2]
  have hk_vel (k : ℝ → ℝ → ℝ → ℝ) (hkc : Continuous (fun z : ℝ × ℝ × ℝ ↦ k z.2.1 z.2.2 z.1))
      (hkm : ∀ θ v vStar, k v vStar θ ^ 2 ≤ v ^ 2 + vStar ^ 2)
      (g₁ g₂ : ℝ → ℝ) (hg₁c : Continuous g₁) (hg₂c : Continuous g₂)
      (hg₁b : ∀ v, |g₁ v| ≤ 2 * Real.sqrt R * isotropicGaussianPDF R v)
      (hg₂b : ∀ v, |g₂ v| ≤ 2 * Real.sqrt R * isotropicGaussianPDF R v) :
      Integrable (fun z : ℝ × ℝ × ℝ ↦ g₁ z.2.1 * g₂ z.2.2 * Real.log (f (k z.2.1 z.2.2 z.1)))
        (μθ.prod volume) := by
    have hc : Continuous (fun z : ℝ × ℝ × ℝ ↦
        g₁ z.2.1 * g₂ z.2.2 * Real.log (f (k z.2.1 z.2.2 z.1))) :=
      ((hg₁c.comp (continuous_fst.comp continuous_snd)).mul
        (hg₂c.comp (continuous_snd.comp continuous_snd))).mul
        ((hf_cont.comp hkc).log fun z ↦ (kacFlow_pos hR hp0 hp1 ht _).ne')
    refine (hdom_vel_v.comp_snd μθ).mono' hc.aestronglyMeasurable
      (ae_of_all _ fun ⟨θ, v, vStar⟩ ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_mul]
    have hlogk : |Real.log (f (k v vStar θ))| ≤ C * ((1 + v ^ 2) + (1 + vStar ^ 2)) :=
      (hlog t ⟨ht, le_rfl⟩ _).trans (mul_le_mul_of_nonneg_left (by linarith [hkm θ v vStar]) hC0)
    have h1 := mul_le_mul (hg₁b v) (hg₂b vStar) (abs_nonneg _) ((abs_nonneg _).trans (hg₁b v))
    have h2 := mul_le_mul h1 hlogk (abs_nonneg _)
      ((mul_nonneg (abs_nonneg _) (abs_nonneg _)).trans h1)
    refine h2.trans_eq ?_
    have hsq : Real.sqrt R * Real.sqrt R = R := Real.mul_self_sqrt (by linarith)
    calc 2 * Real.sqrt R * isotropicGaussianPDF R v *
          (2 * Real.sqrt R * isotropicGaussianPDF R vStar) *
          (C * (1 + v ^ 2 + (1 + vStar ^ 2)))
        = (4 * (Real.sqrt R * Real.sqrt R) * C) *
            (((1 + v ^ 2) * isotropicGaussianPDF R v) * isotropicGaussianPDF R vStar +
              isotropicGaussianPDF R v * ((1 + vStar ^ 2) * isotropicGaussianPDF R vStar)) := by
          ring
      _ = _ := by rw [hsq]
  have hint₁_Qf := hk_vel kacVel' (by simp_rw [kacVel'_def]; fun_prop)
    (fun θ v vStar ↦ by
      linarith [kacVel'_sq_add_kacVelStar'_sq v vStar θ, sq_nonneg (kacVelStar' v vStar θ)])
    Q f hQ_cont hf_cont hQ_bound hf_bound
  have hint₁_fQ := hk_vel kacVel' (by simp_rw [kacVel'_def]; fun_prop)
    (fun θ v vStar ↦ by
      linarith [kacVel'_sq_add_kacVelStar'_sq v vStar θ, sq_nonneg (kacVelStar' v vStar θ)])
    f Q hf_cont hQ_cont hf_bound hQ_bound
  have hint_Qff : Integrable (fun v : ℝ ↦ kacCollision Q f v * Real.log (f v)) volume := by
    let μt := kacMeasureFlow p R hR t
    let μ't := kacTempBilinear R μt μt - μt
    have hEq : kacCollision Q f = tempDensity R (kacTempBilinear R μ't μt - μ't) := by
      dsimp only [Q, f]
      rw [← tempDensity_kacMeasureFlow_deriv hR hp0.le hp1 ht,
        ← tempDensity_kacTempBilinear_left hR hp0.le hp1 ht μ't]
    have hcb : Continuous (kacCollision Q f) := by
      rw [hEq]; exact (hasGaussBound_tempDensity hR _).continuous
    have hμn : ‖μt‖ = 1 := (kacMeasureFlow_prob hR hp0.le hp1 ht).2
    have hμ'n : ‖μ't‖ ≤ 2 := by
      refine (norm_sub_le _ _).trans ?_
      linarith [(norm_kacTempBilinear_le R μt μt).trans_eq (by rw [hμn, mul_one]), hμn]
    have hνn : ‖kacTempBilinear R μ't μt - μ't‖ ≤ 4 := by
      refine (norm_sub_le _ _).trans ?_
      have h1 := (norm_kacTempBilinear_le R μ't μt).trans (by rw [hμn, mul_one])
      linarith
    refine (integrable_one_add_sq_mul_gaussian (4 * Real.sqrt R * C) R).mono'
      (hcb.mul hlog_cont).aestronglyMeasurable (ae_of_all _ fun v ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, congrFun hEq v]
    have hbd := (tempDensity_abs_le R _ v).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hνn (Real.sqrt_nonneg _))
        (isotropicGaussianPDF_nonneg _ _))
    exact (mul_le_mul hbd (hlog t ⟨ht, le_rfl⟩ v) (abs_nonneg _)
      ((abs_nonneg _).trans hbd)).trans_eq (by ring)
  have hint_fQf : Integrable (fun v : ℝ ↦ kacCollision f Q v * Real.log (f v)) volume := by
    have hsum_int : Integrable (fun v : ℝ ↦
        (kacCollision Q f v + kacCollision f Q v) * Real.log (f v)) volume := by
      refine (integrable_one_add_sq_mul_gaussian (6 * Real.sqrt R * C) R).mono'
        ((kacCollision_deriv_kacFlow_data hR hp0.le hp1 ht).1.mul hlog_cont).aestronglyMeasurable
        (ae_of_all _ fun v ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul]
      exact (mul_le_mul ((kacCollision_deriv_kacFlow_data hR hp0.le hp1 ht).2 v)
        (hlog t ⟨ht, le_rfl⟩ v) (abs_nonneg _)
        ((abs_nonneg _).trans ((kacCollision_deriv_kacFlow_data hR hp0.le hp1 ht).2 v))).trans_eq
        (by ring)
    exact (hsum_int.sub hint_Qff).congr (ae_of_all _ fun v ↦ by
      change (kacCollision Q f v + kacCollision f Q v) * Real.log (f v) -
        kacCollision Q f v * Real.log (f v) = _
      ring)
  have hw1 := integral_kacCollision_mul hQ_cont.measurable hf_cont.measurable hlog_cont.measurable
    hint_Qf hint₁_Qf
  have hw2 := integral_kacCollision_mul hf_cont.measurable hQ_cont.measurable hlog_cont.measurable
    hint_fQ hint₁_fQ
  let A₁ (z : ℝ × ℝ × ℝ) := Q z.2.1 * f z.2.2 * (Real.log (f (kacVel' z.2.1 z.2.2 z.1)) -
    Real.log (f z.2.1))
  let A₂ (z : ℝ × ℝ × ℝ) := Q z.2.1 * f z.2.2 * (Real.log (f (kacVelStar' z.2.1 z.2.2 z.1)) -
    Real.log (f z.2.2))
  have hA₁_int : Integrable A₁ (μθ.prod volume) := (hint₁_Qf.sub (hint_Qf.comp_snd μθ)).congr
    (ae_of_all _ fun z ↦ by dsimp only [Pi.sub_apply, A₁]; ring)
  have hA₂_int : Integrable A₂ (μθ.prod volume) := by
    have h1 := hk_vel kacVelStar' (by simp_rw [kacVelStar'_def]; fun_prop)
      (fun θ v vStar ↦ by
        linarith [kacVel'_sq_add_kacVelStar'_sq v vStar θ, sq_nonneg (kacVel' v vStar θ)])
      Q f hQ_cont hf_cont hQ_bound hf_bound
    have h0 : Integrable (fun z : ℝ × ℝ × ℝ ↦ Q z.2.1 * f z.2.2 * Real.log (f z.2.2))
        (μθ.prod volume) :=
      (hk_prod Q f hQ_cont hf_cont hQ_bound hf_bound Prod.snd continuous_snd
        fun q ↦ by linarith [sq_nonneg q.1]).comp_snd μθ
    exact (h1.sub h0).congr (ae_of_all _ fun z ↦ by dsimp only [Pi.sub_apply, A₂]; ring)
  have hk_swap (θ v vStar : ℝ) : kacVel' vStar v (-θ) = kacVelStar' v vStar θ := by
    simp only [kacVel'_apply, kacVelStar'_apply, cos_neg, sin_neg]; ring
  have hw2_eq : ∫ v : ℝ, kacCollision f Q v * Real.log (f v) =
      angularAvg fun θ ↦ ∫ p : ℝ × ℝ, A₂ (θ, p) := by
    rw [hw2]
    have hswap (θ : ℝ) : (∫ p : ℝ × ℝ, f p.1 * Q p.2 *
        (Real.log (f (kacVel' p.1 p.2 θ)) - Real.log (f p.1))) =
        ∫ p : ℝ × ℝ, A₂ (-θ, p) := by
      have hc := (Measure.measurePreserving_swap (μ := volume) (ν := volume)).integral_comp
        MeasurableEquiv.prodComm.measurableEmbedding (fun p : ℝ × ℝ ↦ A₂ (-θ, p))
      rw [← Measure.volume_eq_prod] at hc
      rw [← hc]
      refine congrArg _ (funext fun p ↦ ?_)
      change f p.1 * Q p.2 * (Real.log (f (kacVel' p.1 p.2 θ)) - Real.log (f p.1)) =
        Q p.2 * f p.1 * (Real.log (f (kacVelStar' p.2 p.1 (-θ))) - Real.log (f p.1))
      have h := hk_swap (-θ) p.2 p.1
      rw [neg_neg] at h
      rw [h, mul_comm (f p.1)]
    simp_rw [hswap]
    exact angularAvg_neg_theta (a := fun θ ↦ ∫ p : ℝ × ℝ, A₂ (θ, p)) fun θ ↦ by
      dsimp only [A₂]
      congr 1; ext p
      rw [kacVelStar'_periodic]
  let H : ℝ → ℝ → ℝ → ℝ := fun θ v vStar ↦ Q v * (f vStar *
    Real.log (f v * f vStar / (f (kacVel' v vStar θ) * f (kacVelStar' v vStar θ))))
  have hH_eq (z : ℝ × ℝ × ℝ) : -(A₁ z + A₂ z) = H z.1 z.2.1 z.2.2 := by
    dsimp only [A₁, A₂, H]
    rw [Real.log_div (mul_pos (kacFlow_pos hR hp0 hp1 ht _) (kacFlow_pos hR hp0 hp1 ht _)).ne'
      (mul_pos (kacFlow_pos hR hp0 hp1 ht _) (kacFlow_pos hR hp0 hp1 ht _)).ne',
      Real.log_mul (kacFlow_pos hR hp0 hp1 ht _).ne' (kacFlow_pos hR hp0 hp1 ht _).ne',
      Real.log_mul (kacFlow_pos hR hp0 hp1 ht _).ne' (kacFlow_pos hR hp0 hp1 ht _).ne']
    ring
  have hH_int : Integrable (fun z : (ℝ × ℝ) × ℝ ↦ H z.1.1 z.1.2 z.2)
      ((μθ.prod volume).prod volume) := by
    have hH_prod : Integrable (fun z : ℝ × ℝ × ℝ ↦ H z.1 z.2.1 z.2.2) (μθ.prod volume) :=
      (hA₁_int.add hA₂_int).neg.congr (ae_of_all _ hH_eq)
    rw [Measure.volume_eq_prod] at hH_prod
    exact ((measurePreserving_prodAssoc μθ volume volume).integrable_comp_emb
      MeasurableEquiv.prodAssoc.measurableEmbedding).mpr hH_prod
  let F : ℝ → ℝ → ℝ := fun θ v ↦ ∫ vStar : ℝ, H θ v vStar
  have hF_int : Integrable (Function.uncurry F) (μθ.prod volume) := hH_int.integral_prod_left
  have hsum_add : -(∫ v : ℝ, (kacCollision Q f v + kacCollision f Q v) * Real.log (f v)) =
      angularAvg fun θ ↦ ∫ v : ℝ, F θ v := by
    simp_rw [add_mul]
    rw [integral_add hint_Qff hint_fQf, hw1, hw2_eq]
    have hae_add : (fun θ ↦ (∫ p : ℝ × ℝ, A₁ (θ, p)) + ∫ p : ℝ × ℝ, A₂ (θ, p)) =ᵐ[μθ]
        fun θ ↦ ∫ p : ℝ × ℝ, (A₁ (θ, p) + A₂ (θ, p)) :=
      (hA₁_int.prod_right_ae.and hA₂_int.prod_right_ae).mono fun _ ⟨h1, h2⟩ ↦
        (integral_add h1 h2).symm
    have hcomb : angularAvg (fun θ ↦ ∫ p : ℝ × ℝ, A₁ (θ, p)) +
        angularAvg (fun θ ↦ ∫ p : ℝ × ℝ, A₂ (θ, p)) =
        angularAvg fun θ ↦ ∫ p : ℝ × ℝ, (A₁ (θ, p) + A₂ (θ, p)) := by
      simp_rw [angularAvg_apply, intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * π)]
      rw [← mul_add, ← integral_add hA₁_int.integral_prod_left hA₂_int.integral_prod_left,
        integral_congr_ae hae_add]
    rw [hcomb, ← angularAvg_neg]
    have hae_neg : (fun θ ↦ -∫ p : ℝ × ℝ, (A₁ (θ, p) + A₂ (θ, p))) =ᵐ[μθ]
        fun θ ↦ ∫ v : ℝ, F θ v := by
      have hH_prod : Integrable (fun z : ℝ × ℝ × ℝ ↦ H z.1 z.2.1 z.2.2) (μθ.prod volume) :=
        (hA₁_int.add hA₂_int).neg.congr (ae_of_all _ hH_eq)
      rw [Measure.volume_eq_prod] at hH_prod
      filter_upwards [hH_prod.prod_right_ae] with θ hθ
      dsimp only [F]
      rw [← integral_neg, show (fun p : ℝ × ℝ ↦ -(A₁ (θ, p) + A₂ (θ, p))) =
          fun p ↦ H θ p.1 p.2 from funext fun p ↦ hH_eq (θ, p)]
      change ∫ p : ℝ × ℝ, H θ p.1 p.2 ∂(volume.prod volume) = _
      exact integral_prod _ hθ
    simp_rw [angularAvg_apply, intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * π)]
    rw [integral_congr_ae hae_neg]
  rw [hsum_add, ← (integral_angularAvg_swap hF_int).2]
  refine integral_congr_ae (ae_of_all _ fun v ↦ ?_)
  dsimp only [F, H]
  simp_rw [integral_const_mul, angularAvg_const_mul]
  rw [← kacLOp_apply]

/-- Time derivative of entropy production along the Kac flow (`lem:derivative`, `eq:derivative`):
$\frac{\mathrm{d}}{\mathrm{d}t} D(f(t)) = -\int_{\mathbb{R}} \frac{Q^2}{f}\,dv +
\int_{\mathbb{R}} Q L_f\,dv$. -/
theorem kacEntropyProd_kacFlow_hasDerivWithinAt {p R : ℝ} (hR : 1 ≤ R) (hp0 : 0 < p)
    (hp1 : p ≤ 1) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun s ↦ kacEntropyProd (kacFlow p R hR s))
      (-(∫ v : ℝ, kacCollision (kacFlow p R hR t) (kacFlow p R hR t) v ^ 2 /
          kacFlow p R hR t v) +
        ∫ v : ℝ, kacCollision (kacFlow p R hR t) (kacFlow p R hR t) v *
          kacLOp (kacFlow p R hR t) v)
      (Set.Ici 0) t := by
  set T₀ := t + 1
  have hT₀ : 0 ≤ T₀ := by linarith
  obtain ⟨C, hC0, hlog⟩ := kacFlow_log_abs_le hR hp0 hp1 hT₀
  let G : ℝ → ℝ → ℝ := fun s v ↦
    kacCollision (kacFlow p R hR s) (kacFlow p R hR s) v * Real.log (kacFlow p R hR s v)
  let G' : ℝ → ℝ → ℝ := fun s v ↦
    (kacCollision (kacCollision (kacFlow p R hR s) (kacFlow p R hR s)) (kacFlow p R hR s) v +
      kacCollision (kacFlow p R hR s)
        (kacCollision (kacFlow p R hR s) (kacFlow p R hR s)) v) *
      Real.log (kacFlow p R hR s v) +
    kacCollision (kacFlow p R hR s) (kacFlow p R hR s) v ^ 2 / kacFlow p R hR s v
  let K : ℝ := 6 * Real.sqrt R * C + 4 * R / (p * Real.exp (-T₀))
  have hderiv_pt (v s : ℝ) (hs : s ∈ Set.Icc 0 T₀) :
      HasDerivWithinAt (fun r ↦ G r v) (G' s v) (Set.Ici 0) s := by
    have hQ := kacCollision_kacFlow_hasDerivWithinAt hR hp0.le hp1 hs.1 v
    have hf := kacFlow_hasDerivWithinAt hR hp0.le hp1 hs.1 v
    have hfpos := kacFlow_pos hR hp0 hp1 hs.1 v
    have hmul := hQ.mul (hf.log hfpos.ne')
    refine hmul.congr_deriv ?_
    dsimp only [G']
    rw [mul_div_assoc', sq]
  have hG_meas (s : ℝ) (hs : s ∈ Set.Icc 0 T₀) : AEStronglyMeasurable (G s) volume :=
    (integrable_kacCollision_kacFlow_mul_log hR hp0 hp1 hs.1).aestronglyMeasurable
  have hB_bound (s : ℝ) (hs : s ∈ Set.Icc 0 T₀) (v : ℝ) :
      |G' s v| ≤ K * (1 + v ^ 2) * isotropicGaussianPDF R v := by
    have h1 : |(kacCollision (kacCollision (kacFlow p R hR s) (kacFlow p R hR s))
        (kacFlow p R hR s) v +
        kacCollision (kacFlow p R hR s)
          (kacCollision (kacFlow p R hR s) (kacFlow p R hR s)) v) *
        Real.log (kacFlow p R hR s v)| ≤
        6 * Real.sqrt R * C * (1 + v ^ 2) * isotropicGaussianPDF R v := by
      rw [abs_mul]
      exact (mul_le_mul ((kacCollision_deriv_kacFlow_data hR hp0.le hp1 hs.1).2 v)
        (hlog s hs v) (abs_nonneg _)
        ((abs_nonneg _).trans
          ((kacCollision_deriv_kacFlow_data hR hp0.le hp1 hs.1).2 v))).trans_eq (by ring)
    have h2 : |kacCollision (kacFlow p R hR s) (kacFlow p R hR s) v ^ 2 /
        kacFlow p R hR s v| ≤
        4 * R / (p * Real.exp (-T₀)) * (1 + v ^ 2) * isotropicGaussianPDF R v := by
      have hfpos := kacFlow_pos hR hp0 hp1 hs.1 v
      have hflo := kacFlow_lower_bound_of_le hR hp0.le hp1 hs.1 hs.2 v
      have hQhi := kacCollision_kacFlow_abs_le hR hp0.le hp1 hs.1 v
      have hRpos : 0 < R := zero_lt_one.trans_le hR
      have hcpos : 0 < p * Real.exp (-T₀) := mul_pos hp0 (Real.exp_pos _)
      rw [abs_of_nonneg (div_nonneg (sq_nonneg _) hfpos.le), div_le_iff₀ hfpos]
      have hsq : kacCollision (kacFlow p R hR s) (kacFlow p R hR s) v ^ 2 ≤
          4 * R * isotropicGaussianPDF R v * isotropicGaussianPDF R v := by
        rw [← sq_abs (kacCollision (kacFlow p R hR s) (kacFlow p R hR s) v)]
        refine (pow_le_pow_left₀ (abs_nonneg _) hQhi 2).trans_eq ?_
        rw [mul_pow, mul_pow, Real.sq_sqrt hRpos.le]; ring
      have h1v2 : (1 : ℝ) ≤ 1 + v ^ 2 := by linarith [sq_nonneg v]
      calc kacCollision (kacFlow p R hR s) (kacFlow p R hR s) v ^ 2
          ≤ 4 * R * isotropicGaussianPDF R v * isotropicGaussianPDF R v := hsq
        _ = (4 * R / (p * Real.exp (-T₀)) * isotropicGaussianPDF R v) *
              (p * Real.exp (-T₀) * isotropicGaussianPDF R v) := by field_simp [hcpos.ne']
        _ ≤ (4 * R / (p * Real.exp (-T₀)) * (1 + v ^ 2) * isotropicGaussianPDF R v) *
              kacFlow p R hR s v := by
            refine mul_le_mul ?_ hflo (mul_nonneg hcpos.le (isotropicGaussianPDF_nonneg _ _))
              (mul_nonneg (mul_nonneg (by positivity) (by linarith))
                (isotropicGaussianPDF_nonneg _ _))
            exact mul_le_mul_of_nonneg_right
              (le_mul_of_one_le_right (by positivity) h1v2) (isotropicGaussianPDF_nonneg _ _)
    exact (abs_add_le _ _).trans ((add_le_add h1 h2).trans_eq (by dsimp only [K]; ring))
  have hint_deriv := hasDerivWithinAt_integral_of_dominated_on_Ici ht (lt_add_one t) hG_meas
    (integrable_kacCollision_kacFlow_mul_log hR hp0 hp1 ht)
    (integrable_one_add_sq_mul_gaussian K R) hB_bound hderiv_pt
  have hint_term1 : Integrable (fun v : ℝ ↦
      (kacCollision (kacCollision (kacFlow p R hR t) (kacFlow p R hR t)) (kacFlow p R hR t) v +
        kacCollision (kacFlow p R hR t)
          (kacCollision (kacFlow p R hR t) (kacFlow p R hR t)) v) *
        Real.log (kacFlow p R hR t v)) volume := by
    have hc := (kacCollision_deriv_kacFlow_data hR hp0.le hp1 ht).1.mul
      ((kacFlow_continuous_space hR hp0.le hp1 ht).log
        fun v ↦ (kacFlow_pos hR hp0 hp1 ht v).ne')
    refine (integrable_one_add_sq_mul_gaussian (6 * Real.sqrt R * C) R).mono'
      hc.aestronglyMeasurable (ae_of_all _ fun v ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul]
    exact (mul_le_mul ((kacCollision_deriv_kacFlow_data hR hp0.le hp1 ht).2 v)
      (hlog t ⟨ht, by linarith⟩ v) (abs_nonneg _)
      ((abs_nonneg _).trans ((kacCollision_deriv_kacFlow_data hR hp0.le hp1 ht).2 v))).trans_eq
      (by ring)
  have hval : -(∫ v : ℝ, G' t v) =
      -(∫ v : ℝ, kacCollision (kacFlow p R hR t) (kacFlow p R hR t) v ^ 2 /
          kacFlow p R hR t v) +
        ∫ v : ℝ, kacCollision (kacFlow p R hR t) (kacFlow p R hR t) v *
          kacLOp (kacFlow p R hR t) v := by
    dsimp only [G']
    rw [integral_add hint_term1 (kacCollision_sq_div_kacFlow_integrable hR hp0 hp1 ht), neg_add,
      add_comm, neg_integral_kacCollision_deriv_mul_log hR hp0 hp1 ht]
  have hderiv_neg : HasDerivWithinAt (fun s ↦ kacEntropyProd (kacFlow p R hR s))
      (-∫ v : ℝ, G' t v) (Set.Ici 0) t :=
    (hint_deriv.neg).congr (fun s _ ↦ by simp only [Pi.neg_apply, kacEntropyProd_apply, G])
      (by simp only [Pi.neg_apply, kacEntropyProd_apply, G])
  exact hval ▸ hderiv_neg

/-- Infinite differentiability of entropy production $t \mapsto D(f(t))$ on $[0, \infty)$ along
the Kac flow (`lem:flow`). -/
theorem kacEntropyProd_kacFlow_contDiffOn {p R : ℝ} (hR : 1 ≤ R) (hp0 : 0 < p) (hp1 : p ≤ 1) :
    ContDiffOn ℝ ∞ (fun t ↦ kacEntropyProd (kacFlow p R hR t)) (Set.Ici 0) := by
  have heq : Set.EqOn
      (derivWithin (fun s ↦ InformationTheory.shannonDiffEntropy (kacFlow p R hR s)) (Set.Ici 0))
      (fun t ↦ kacEntropyProd (kacFlow p R hR t)) (Set.Ici 0) := fun t ht ↦
    (shannonDiffEntropy_kacFlow_hasDerivWithinAt hR hp0 hp1 ht).derivWithin
      ((uniqueDiffOn_Ici 0) t ht)
  exact ((shannonDiffEntropy_kacFlow_contDiffOn hR hp0 hp1).derivWithin
    (uniqueDiffOn_Ici 0) (by simp)).congr fun t ht ↦ (heq ht).symm

/-- Initial time derivative of entropy production (`lem:derivative`, `eq:derivative` at $t = 0$):
$\dot{D}(f_R) = -\int_{\mathbb{R}} \frac{Q(f_R, f_R)^2}{f_R}\,dv +
\int_{\mathbb{R}} Q(f_R, f_R) L_{f_R}\,dv$. -/
theorem kacEntropyProdDeriv_kacFlow_zero {p R : ℝ} (hR : 1 ≤ R) (hp0 : 0 < p) (hp1 : p ≤ 1) :
    kacEntropyProdDeriv (kacFlow p R hR) 0 =
      -(∫ v : ℝ, kacCollision (twoTempMixture p R) (twoTempMixture p R) v ^ 2 /
          twoTempMixture p R v) +
        ∫ v : ℝ, kacCollision (twoTempMixture p R) (twoTempMixture p R) v *
          kacLOp (twoTempMixture p R) v := by
  rw [kacEntropyProdDeriv_apply,
    (kacEntropyProd_kacFlow_hasDerivWithinAt hR hp0 hp1 le_rfl).derivWithin
      ((uniqueDiffOn_Ici 0) 0 (Set.mem_Ici.mpr le_rfl)),
    kacFlow_zero]

end Papers.arxiv_2609_06290
