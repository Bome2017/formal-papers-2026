/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Weiming Ou, Xiao Wang, "Revisiting AdaGrad
   in Stochastic Convex Optimization: Last Iterates, High Probability, and Lower Bounds",
   arXiv:2609.32729, https://arxiv.org/abs/2609.32729. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_32729.Setup

import PaperLib.Optimization.FirstOrder.ConvexGradient
import PaperLib.Optimization.FirstOrder.AdaptiveStepsize
import PaperLib.Probability.StochasticApproximation.MartingaleDifference
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Noise-Adaptive Average-Iterate Upper Bounds Under the ABC Condition

Formalization of the noise-adaptive expected average-iterate upper bounds for AdaGrad-Norm and
coordinate-wise AdaGrad under smoothness, conditional unbiasedness, the conditional ABC
second-moment condition, and almost-sure trajectory stability, together with the Markov
high-probability corollary and a concrete 2D anisotropic witness.

## Main declarations

* `Papers.arxiv_2609_32729.adaGradNorm_abc_root_bound`,
  `Papers.arxiv_2609_32729.adaGradNorm_abc_upper_bound`:
  root-form and linear noise-adaptive expected average-iterate bounds for AdaGrad-Norm.
* `Papers.arxiv_2609_32729.adaGradNorm_abc_zero_residual_bound`,
  `Papers.arxiv_2609_32729.adaGradNorm_bounded_variance_upper_bound`:
  `C = 0` (`O(T⁻¹)`) and bounded-variance (`O(T⁻¹ + σ T⁻¹/²)`) specializations for AdaGrad-Norm.
* `Papers.arxiv_2609_32729.adaGradNorm_markov_high_prob`:
  Markov `1 / δ` high-probability bound for the averaged iterate under bounded variance.
* `Papers.arxiv_2609_32729.adaGradCoord_abc_root_bound`,
  `Papers.arxiv_2609_32729.adaGradCoord_abc_upper_bound`,
  `Papers.arxiv_2609_32729.adaGradCoord_abc_zero_residual_bound`,
  `Papers.arxiv_2609_32729.adaGradCoord_bounded_variance_upper_bound`:
  corresponding root-form, linear, `C = 0`, and bounded-variance bounds for coordinate-wise
  AdaGrad on `EuclideanSpace ℝ (Fin d)`.
* `Papers.arxiv_2609_32729.coordInitNorm_const`:
  uniform coordinate initialization identity `√(∑ i : Fin d, b₀ ^ 2) = √d * b₀`.
* `Papers.arxiv_2609_32729.exists_anisotropic_2d_upperBound_witness`:
  joint intended-domain non-vacuity witness in dimension `2`.

## Source correspondence

* `reults.tex` `\label{thm:norm upper bound}`, and `appendix-new.tex`
  Section `\label{app:positive}`:
  all AdaGrad-Norm and coordinate-wise AdaGrad upper bounds.
* `reults.tex` `\label{rem:hp-confidence}`:
  `adaGradNorm_markov_high_prob`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2609_32729

/-! ### Shared quadratic-root, averaging, and ABC second-moment helpers -/

private lemma quadratic_sqrt_solve {S Λ B Q : ℝ} (hS : 0 ≤ S) (_hΛ : 0 ≤ Λ) (_hB : 0 ≤ B)
    (_hQ : 0 ≤ Q) (h : S ≤ Λ * Real.sqrt (B + Q * S)) :
    S ≤ (Λ ^ 2 * Q + Real.sqrt (Λ ^ 4 * Q ^ 2 + 4 * Λ ^ 2 * B)) / 2 := by
  have hsq : S ^ 2 ≤ Λ ^ 2 * (B + Q * S) := by
    have h1 := pow_le_pow_left₀ hS h 2
    rw [mul_pow] at h1
    by_cases hrad : 0 ≤ B + Q * S
    · rwa [Real.sq_sqrt hrad] at h1
    · push Not at hrad
      rw [Real.sqrt_eq_zero_of_nonpos hrad.le, zero_pow two_ne_zero, mul_zero] at h1
      have hS0 : S = 0 := le_antisymm (by nlinarith) hS
      rw [hS0, zero_pow two_ne_zero] at h1 ⊢
      nlinarith [_hB, _hQ]
  have hdisc : (2 * S - Λ ^ 2 * Q) ^ 2 ≤ Λ ^ 4 * Q ^ 2 + 4 * Λ ^ 2 * B := by
    nlinarith
  have hle_sqrt : 2 * S - Λ ^ 2 * Q ≤ Real.sqrt (Λ ^ 4 * Q ^ 2 + 4 * Λ ^ 2 * B) := by
    by_cases hneg : 2 * S - Λ ^ 2 * Q ≤ 0
    · exact hneg.trans (Real.sqrt_nonneg _)
    · push Not at hneg
      rw [← Real.sqrt_sq hneg.le]
      exact Real.sqrt_le_sqrt hdisc
  linarith

private lemma sqrt_root_linear_le {Λ Q β₀ C : ℝ} {T : ℕ} (hΛ : 0 ≤ Λ) (hQ : 0 ≤ Q)
    (hβ₀ : 0 ≤ β₀) (hC : 0 ≤ C) (hT : 1 ≤ T) :
    (Λ ^ 2 * Q + Real.sqrt (Λ ^ 4 * Q ^ 2 + 4 * Λ ^ 2 * (β₀ ^ 2 + C * T))) / (2 * T) ≤
      (Λ ^ 2 * Q + Λ * β₀) / T + Λ * Real.sqrt (C / T) := by
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have h1 : Real.sqrt (Λ ^ 4 * Q ^ 2 + 4 * Λ ^ 2 * (β₀ ^ 2 + C * T)) ≤
      Λ ^ 2 * Q + 2 * Λ * β₀ + 2 * Λ * Real.sqrt (C * T) := by
    have hsq : Λ ^ 4 * Q ^ 2 + 4 * Λ ^ 2 * (β₀ ^ 2 + C * T) ≤
        (Λ ^ 2 * Q + 2 * Λ * β₀ + 2 * Λ * Real.sqrt (C * T)) ^ 2 := by
      have hct : Real.sqrt (C * T) ^ 2 = C * T := Real.sq_sqrt (by positivity)
      have hnn1 : 0 ≤ Λ ^ 2 * Q * (2 * Λ * β₀) := by positivity
      have hnn2 : 0 ≤ Λ ^ 2 * Q * (2 * Λ * Real.sqrt (C * T)) := by positivity
      have hnn3 : 0 ≤ 2 * Λ * β₀ * (2 * Λ * Real.sqrt (C * T)) := by positivity
      nlinarith [hct]
    calc Real.sqrt (Λ ^ 4 * Q ^ 2 + 4 * Λ ^ 2 * (β₀ ^ 2 + C * T))
        ≤ Real.sqrt ((Λ ^ 2 * Q + 2 * Λ * β₀ + 2 * Λ * Real.sqrt (C * T)) ^ 2) :=
          Real.sqrt_le_sqrt hsq
      _ = Λ ^ 2 * Q + 2 * Λ * β₀ + 2 * Λ * Real.sqrt (C * T) :=
          Real.sqrt_sq (by positivity)
  have hsqrt_div : Real.sqrt (C * T) / T = Real.sqrt (C / T) := by
    rw [Real.sqrt_mul hC, Real.sqrt_div hC, mul_div_assoc]
    congr 1
    have hsqrt_pos : 0 < Real.sqrt (T : ℝ) := Real.sqrt_pos.mpr hT_pos
    rw [div_eq_iff hT_pos.ne', eq_inv_mul_iff_mul_eq₀ hsqrt_pos.ne',
      Real.mul_self_sqrt hT_pos.le]
  have hdiv : (Λ ^ 2 * Q + Real.sqrt (Λ ^ 4 * Q ^ 2 + 4 * Λ ^ 2 * (β₀ ^ 2 + C * T))) / (2 * T) ≤
      (Λ ^ 2 * Q + Λ * β₀) / T + Λ * (Real.sqrt (C * T) / T) := by
    rw [div_le_iff₀ (by positivity)]
    have h2 : (Λ ^ 2 * Q + Λ * β₀) / T + Λ * (Real.sqrt (C * T) / T) =
        (2 * (Λ ^ 2 * Q + Λ * β₀ + Λ * Real.sqrt (C * T))) / (2 * T) := by
      field_simp [hT_pos.ne']
    rw [h2, div_mul_cancel₀ _ (by positivity)]
    linarith
  rwa [hsqrt_div] at hdiv

private lemma integral_sub_le_half_mul_sq {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {P : Measure Ω} [IsProbabilityMeasure P]
    {L R : ℝ} {f : E → ℝ} {gradF : E → E} {xStar : E}
    (hsmooth : TauCeti.HasLipschitzGrad L f gradF) (hmin : IsMinOn f Set.univ xStar)
    {y : Ω → E} (hy_meas : AEStronglyMeasurable y P) (hy_bdd : ∀ᵐ ω ∂P, ‖y ω - xStar‖ ≤ R) :
    Integrable (fun ω ↦ f (y ω) - f xStar) P := by
  have hcont : Continuous (fun z : E ↦ f z - f xStar) :=
    hsmooth.continuous.sub continuous_const
  have hae : AEStronglyMeasurable (fun ω ↦ f (y ω) - f xStar) P :=
    hcont.comp_aestronglyMeasurable hy_meas
  refine (integrable_const (L / 2 * max R 0 ^ 2)).mono' hae ?_
  filter_upwards [hy_bdd] with ω hω
  have hnn : 0 ≤ f (y ω) - f xStar := sub_nonneg.mpr (hmin (Set.mem_univ _))
  have hle := hsmooth.sub_le_half_mul_norm_sub_sq_of_isMin hmin (y ω)
  have hR : ‖y ω - xStar‖ ≤ max R 0 := hω.trans (le_max_left _ _)
  have hsq : ‖y ω - xStar‖ ^ 2 ≤ max R 0 ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hR 2
  rw [Real.norm_eq_abs, abs_of_nonneg hnn]
  exact hle.trans (mul_le_mul_of_nonneg_left hsq (div_nonneg hsmooth.nonneg zero_le_two))

private lemma integrable_grad_of_bdd {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {P : Measure Ω} [IsProbabilityMeasure P]
    {L R : ℝ} {f : E → ℝ} {gradF : E → E} {xStar : E}
    (hsmooth : TauCeti.HasLipschitzGrad L f gradF) (hmin : IsMinOn f Set.univ xStar)
    {y : Ω → E} (hy_meas : AEStronglyMeasurable y P) (hy_bdd : ∀ᵐ ω ∂P, ‖y ω - xStar‖ ≤ R) :
    MemLp (fun ω ↦ gradF (y ω)) 2 P := by
  have hae : AEStronglyMeasurable (fun ω ↦ gradF (y ω)) P :=
    hsmooth.continuous_grad.comp_aestronglyMeasurable hy_meas
  refine (memLp_const (L * max R 0)).mono' hae ?_
  filter_upwards [hy_bdd] with ω hω
  have hlip := hsmooth.lipschitz (y ω) xStar
  rw [hsmooth.grad_eq_zero_of_isMin hmin, sub_zero] at hlip
  exact hlip.trans (mul_le_mul_of_nonneg_left (hω.trans (le_max_left _ _)) hsmooth.nonneg)

private lemma sum_integral_norm_sq_le_abc {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ mΩ} {L A B C R : ℝ} {f : E → ℝ} {gradF : E → E} {xStar : E}
    {x g : ℕ → Ω → E}
    (hsmooth : TauCeti.HasLipschitzGrad L f gradF) (hmin : IsMinOn f Set.univ xStar)
    (habc : HasABCNoise P ℱ A B C f gradF xStar x g)
    (hx_meas : ∀ t, StronglyMeasurable[ℱ t] (x t))
    (hx_bdd : ∀ t, ∀ᵐ ω ∂P, ‖x t ω - xStar‖ ≤ R) (T : ℕ) :
    ∑ t ∈ Finset.range T, ∫ ω, ‖g t ω‖ ^ 2 ∂P ≤
      (A + 2 * L * B) * (∑ t ∈ Finset.range T, ∫ ω, f (x t ω) - f xStar ∂P) + C * T := by
  rcases habc with ⟨hA, hB, hC, hg_sq_int, hcond⟩
  have hstep : ∀ t : ℕ, ∫ ω, ‖g t ω‖ ^ 2 ∂P ≤
      (A + 2 * L * B) * (∫ ω, f (x t ω) - f xStar ∂P) + C := fun t ↦ by
    have hxt_meas : AEStronglyMeasurable (x t) P :=
      ((hx_meas t).mono (ℱ.le t)).aestronglyMeasurable
    have hΔ_int := integral_sub_le_half_mul_sq hsmooth hmin hxt_meas (hx_bdd t)
    have hgrad_L2 := integrable_grad_of_bdd hsmooth hmin hxt_meas (hx_bdd t)
    have hgrad_sq_int : Integrable (fun ω ↦ ‖gradF (x t ω)‖ ^ 2) P :=
      hgrad_L2.integrable_norm_pow (by norm_num)
    have hrhs_int : Integrable (fun ω ↦
        A * (f (x t ω) - f xStar) + B * ‖gradF (x t ω)‖ ^ 2 + C) P :=
      ((hΔ_int.const_mul A).add (hgrad_sq_int.const_mul B)).add (integrable_const C)
    have hce_int := integral_mono_ae integrable_condExp hrhs_int (hcond t)
    rw [integral_condExp (ℱ.le t)] at hce_int
    have hsb_int : Integrable (fun ω ↦ 2 * L * (f (x t ω) - f xStar)) P :=
      hΔ_int.const_mul (2 * L)
    have hgrad_le : ∫ ω, ‖gradF (x t ω)‖ ^ 2 ∂P ≤
        2 * L * ∫ ω, f (x t ω) - f xStar ∂P := by
      have hmono := integral_mono hgrad_sq_int hsb_int fun ω ↦
        hsmooth.norm_grad_sq_le_two_mul_sub_of_isMin hmin (x t ω)
      rwa [integral_const_mul] at hmono
    have hrhs12 : Integrable (fun ω ↦ A * (f (x t ω) - f xStar) + B * ‖gradF (x t ω)‖ ^ 2) P :=
      (hΔ_int.const_mul A).add (hgrad_sq_int.const_mul B)
    have hrhs_eq : ∫ ω, A * (f (x t ω) - f xStar) + B * ‖gradF (x t ω)‖ ^ 2 + C ∂P =
        A * (∫ ω, f (x t ω) - f xStar ∂P) + B * (∫ ω, ‖gradF (x t ω)‖ ^ 2 ∂P) + C := by
      rw [integral_add hrhs12 (integrable_const C),
        integral_add (hΔ_int.const_mul A) (hgrad_sq_int.const_mul B),
        integral_const_mul, integral_const_mul, integral_const, probReal_univ, one_smul]
    rw [hrhs_eq] at hce_int
    nlinarith
  calc ∑ t ∈ Finset.range T, ∫ ω, ‖g t ω‖ ^ 2 ∂P
      ≤ ∑ t ∈ Finset.range T, ((A + 2 * L * B) * (∫ ω, f (x t ω) - f xStar ∂P) + C) :=
        Finset.sum_le_sum fun t _ ↦ hstep t
    _ = (A + 2 * L * B) * (∑ t ∈ Finset.range T, ∫ ω, f (x t ω) - f xStar ∂P) + C * T := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range,
          nsmul_eq_mul, mul_comm (T : ℝ) C]

private lemma integral_avgIter_sub_le_avg_sum {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {P : Measure Ω} [IsProbabilityMeasure P]
    {L R : ℝ} {f : E → ℝ} {gradF : E → E} {xStar : E} {x : ℕ → Ω → E}
    (hconv : ConvexOn ℝ Set.univ f) (hsmooth : TauCeti.HasLipschitzGrad L f gradF)
    (hmin : IsMinOn f Set.univ xStar) (hx_meas : ∀ t, AEStronglyMeasurable (x t) P)
    (hx_bdd : ∀ t, ∀ᵐ ω ∂P, ‖x t ω - xStar‖ ≤ R) {T : ℕ} (hT : 1 ≤ T) :
    ∫ ω, f (avgIter x T ω) - f xStar ∂P ≤
      (∑ t ∈ Finset.range T, ∫ ω, f (x t ω) - f xStar ∂P) / T := by
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have havg_meas : AEStronglyMeasurable (avgIter x T) P := by
    have hdef : avgIter x T = fun ω ↦ (T : ℝ)⁻¹ • ∑ t ∈ Finset.range T, x t ω := by
      ext ω; rfl
    rw [hdef]
    exact (Finset.aestronglyMeasurable_fun_sum _ fun t _ ↦ hx_meas t).const_smul (T : ℝ)⁻¹
  have havg_bdd : ∀ᵐ ω ∂P, ‖avgIter x T ω - xStar‖ ≤ max R 0 := by
    have hae_all : ∀ᵐ ω ∂P, ∀ t ∈ Finset.range T, ‖x t ω - xStar‖ ≤ max R 0 :=
      ae_ball_iff (Finset.countable_toSet _) |>.mpr fun t _ ↦
        (hx_bdd t).mono fun ω h ↦ h.trans (le_max_left _ _)
    filter_upwards [hae_all] with ω hω
    have hsplit : avgIter x T ω - xStar =
        (T : ℝ)⁻¹ • ∑ t ∈ Finset.range T, (x t ω - xStar) := by
      rw [avgIter_def, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, smul_sub,
        ← Nat.cast_smul_eq_nsmul ℝ T xStar, smul_smul, inv_mul_cancel₀ hT_pos.ne', one_smul]
    rw [hsplit, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hT_pos.le)]
    calc (T : ℝ)⁻¹ * ‖∑ t ∈ Finset.range T, (x t ω - xStar)‖
        ≤ (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, ‖x t ω - xStar‖ :=
          mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr hT_pos.le)
      _ ≤ (T : ℝ)⁻¹ * ∑ _ ∈ Finset.range T, max R 0 :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum hω) (inv_nonneg.mpr hT_pos.le)
      _ = max R 0 := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← mul_assoc,
            inv_mul_cancel₀ hT_pos.ne', one_mul]
  have havg_int := integral_sub_le_half_mul_sq hsmooth hmin havg_meas havg_bdd
  have hterm_int : ∀ t ∈ Finset.range T, Integrable (fun ω ↦ f (x t ω) - f xStar) P :=
    fun t _ ↦ integral_sub_le_half_mul_sq hsmooth hmin (hx_meas t) (hx_bdd t)
  have hsum_int : Integrable (fun ω ↦ (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, (f (x t ω) - f xStar)) P :=
    (integrable_finsetSum (Finset.range T) hterm_int).const_mul (T : ℝ)⁻¹
  have hpt : ∀ ω, f (avgIter x T ω) - f xStar ≤
      (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, (f (x t ω) - f xStar) := fun ω ↦ by
    have hjc := hconv.map_sum_le (t := Finset.range T) (w := fun _ ↦ (T : ℝ)⁻¹)
      (p := fun t ↦ x t ω) (fun _ _ ↦ inv_nonneg.mpr hT_pos.le)
      (by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_inv_cancel₀ hT_pos.ne'])
      (fun _ _ ↦ Set.mem_univ _)
    have hsm : ∑ t ∈ Finset.range T, (T : ℝ)⁻¹ • x t ω = avgIter x T ω := by
      rw [← Finset.smul_sum, avgIter_def]
    rw [hsm] at hjc
    simp only [smul_eq_mul] at hjc
    have hjc' : f (avgIter x T ω) - f xStar ≤
        (∑ t ∈ Finset.range T, (T : ℝ)⁻¹ * f (x t ω)) - f xStar := sub_le_sub_right hjc (f xStar)
    have hsum_split : (∑ t ∈ Finset.range T, (T : ℝ)⁻¹ * f (x t ω)) - f xStar =
        (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, (f (x t ω) - f xStar) := by
      calc (∑ t ∈ Finset.range T, (T : ℝ)⁻¹ * f (x t ω)) - f xStar
          = (∑ t ∈ Finset.range T, (T : ℝ)⁻¹ * f (x t ω)) -
              ∑ _ ∈ Finset.range T, (T : ℝ)⁻¹ * f xStar := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← mul_assoc,
              mul_inv_cancel₀ hT_pos.ne', one_mul]
        _ = ∑ t ∈ Finset.range T, ((T : ℝ)⁻¹ * f (x t ω) - (T : ℝ)⁻¹ * f xStar) :=
            (Finset.sum_sub_distrib (s := Finset.range T)
              (f := fun t ↦ (T : ℝ)⁻¹ * f (x t ω)) (g := fun _ ↦ (T : ℝ)⁻¹ * f xStar)).symm
        _ = (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, (f (x t ω) - f xStar) := by
            simp_rw [← mul_sub, ← Finset.mul_sum]
    exact hjc'.trans_eq hsum_split
  have hint := integral_mono havg_int hsum_int hpt
  rw [integral_const_mul, integral_finsetSum (Finset.range T) hterm_int, inv_mul_eq_div] at hint
  exact hint

private lemma sq_integral_le_integral_sq {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {φ : Ω → ℝ} (hφ_meas : AEStronglyMeasurable φ P)
    (hφ_sq : Integrable (fun ω ↦ φ ω ^ 2) P) :
    (∫ ω, φ ω ∂P) ^ 2 ≤ ∫ ω, φ ω ^ 2 ∂P := by
  have hφ_norm_sq : Integrable (fun ω ↦ ‖φ ω‖ ^ 2) P := by
    simpa only [Real.norm_eq_abs, sq_abs] using hφ_sq
  have hφ_int : Integrable φ P :=
    ((memLp_two_iff_integrable_sq_norm hφ_meas).mpr hφ_norm_sq).integrable one_le_two
  set m : ℝ := ∫ ω, φ ω ∂P
  have hvar12 : Integrable (fun ω ↦ φ ω ^ 2 - 2 * m * φ ω) P :=
    hφ_sq.sub (hφ_int.const_mul (2 * m))
  have hvar_nn : 0 ≤ ∫ ω, (φ ω - m) ^ 2 ∂P := integral_nonneg fun _ ↦ sq_nonneg _
  have hvar_eq : ∫ ω, (φ ω - m) ^ 2 ∂P = ∫ ω, φ ω ^ 2 ∂P - m ^ 2 := by
    have hpt : (fun ω ↦ (φ ω - m) ^ 2) = fun ω ↦ φ ω ^ 2 - 2 * m * φ ω + m ^ 2 := by
      ext ω; ring
    rw [hpt, integral_add hvar12 (integrable_const (m ^ 2)),
      integral_sub hφ_sq (hφ_int.const_mul (2 * m)), integral_const_mul, integral_const,
      probReal_univ, one_smul]
    change ∫ ω, φ ω ^ 2 ∂P - 2 * m * m + m ^ 2 = ∫ ω, φ ω ^ 2 ∂P - m ^ 2
    ring
  linarith

private lemma integral_le_sqrt_integral_sq {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {φ : Ω → ℝ} (hφ_meas : AEStronglyMeasurable φ P)
    (hφ_sq : Integrable (fun ω ↦ φ ω ^ 2) P) :
    ∫ ω, φ ω ∂P ≤ Real.sqrt (∫ ω, φ ω ^ 2 ∂P) := by
  by_cases hneg : ∫ ω, φ ω ∂P ≤ 0
  · exact hneg.trans (Real.sqrt_nonneg _)
  · push Not at hneg
    rw [← Real.sqrt_sq hneg.le]
    exact Real.sqrt_le_sqrt (sq_integral_le_integral_sq hφ_meas hφ_sq)

private lemma integral_inner_oracle_eq_grad {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ} {L R : ℝ}
    {f : E → ℝ} {gradF : E → E} {xStar : E} {x g : ℕ → Ω → E}
    (hsmooth : TauCeti.HasLipschitzGrad L f gradF) (hmin : IsMinOn f Set.univ xStar)
    (hunb : IsUnbiasedOracle P ℱ gradF x g) (hg_sq : ∀ t, Integrable (fun ω ↦ ‖g t ω‖ ^ 2) P)
    (hx_meas : ∀ t, StronglyMeasurable[ℱ t] (x t))
    (hx_bdd : ∀ t, ∀ᵐ ω ∂P, ‖x t ω - xStar‖ ≤ R) (t : ℕ) :
    ∫ ω, ⟪g t ω, x t ω - xStar⟫ ∂P = ∫ ω, ⟪gradF (x t ω), x t ω - xStar⟫ ∂P := by
  let z : Ω → E := fun ω ↦ x t ω - xStar
  have hz_meas : StronglyMeasurable[ℱ t] z := (hx_meas t).sub stronglyMeasurable_const
  have hz_ae : AEStronglyMeasurable z P := (hz_meas.mono (ℱ.le t)).aestronglyMeasurable
  have hg_int : Integrable (g t) P := hunb.1 t
  have hgrad_int : Integrable (fun ω ↦ gradF (x t ω)) P := hunb.2.1 t
  have hgz_int : Integrable (fun ω ↦ ⟪g t ω, z ω⟫) P := by
    have hdom : Integrable (fun ω ↦ max R 0 * ‖g t ω‖) P := hg_int.norm.const_mul (max R 0)
    refine hdom.mono' (hg_int.aestronglyMeasurable.inner hz_ae) ?_
    filter_upwards [hx_bdd t] with ω hω
    rw [Real.norm_eq_abs]
    calc |⟪g t ω, z ω⟫| ≤ ‖g t ω‖ * ‖z ω‖ := abs_real_inner_le_norm _ _
      _ ≤ ‖g t ω‖ * max R 0 := mul_le_mul_of_nonneg_left (hω.trans (le_max_left _ _))
          (norm_nonneg _)
      _ = max R 0 * ‖g t ω‖ := mul_comm _ _
  have hgrz_int : Integrable (fun ω ↦ ⟪gradF (x t ω), z ω⟫) P := by
    have hdom : Integrable (fun ω ↦ max R 0 * ‖gradF (x t ω)‖) P :=
      hgrad_int.norm.const_mul (max R 0)
    refine hdom.mono' (hgrad_int.aestronglyMeasurable.inner hz_ae) ?_
    filter_upwards [hx_bdd t] with ω hω
    rw [Real.norm_eq_abs]
    calc |⟪gradF (x t ω), z ω⟫| ≤ ‖gradF (x t ω)‖ * ‖z ω‖ := abs_real_inner_le_norm _ _
      _ ≤ ‖gradF (x t ω)‖ * max R 0 := mul_le_mul_of_nonneg_left (hω.trans (le_max_left _ _))
          (norm_nonneg _)
      _ = max R 0 * ‖gradF (x t ω)‖ := mul_comm _ _
  have hpull : P[fun ω ↦ ⟪g t ω, z ω⟫ | ℱ t] =ᵐ[P] fun ω ↦ ⟪P[g t | ℱ t] ω, z ω⟫ :=
    condExp_bilin_of_stronglyMeasurable_right (innerSL ℝ) hz_meas hgz_int hg_int
  have hce_eq : P[fun ω ↦ ⟪g t ω, z ω⟫ | ℱ t] =ᵐ[P] fun ω ↦ ⟪gradF (x t ω), z ω⟫ := by
    filter_upwards [hpull, hunb.2.2 t] with ω hp hu
    rw [hp, hu]
  have _ := (hg_sq t)
  have _ := (hsmooth.grad_eq_zero_of_isMin hmin)
  rw [← integral_condExp (ℱ.le t), integral_congr_ae hce_eq]

/-! ### Part 1: AdaGrad-Norm noise-adaptive upper bounds -/

section AdaGradNorm

private lemma adaGradNorm_step_identity {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {η b : ℝ} (hη : 0 < η) (hb : 0 < b) (z g : E) :
    ⟪g, z⟫ = b / (2 * η) * (‖z‖ ^ 2 - ‖z - (η / b) • g‖ ^ 2) + η * ‖g‖ ^ 2 / (2 * b) := by
  have hexp : ‖z - (η / b) • g‖ ^ 2 =
      ‖z‖ ^ 2 - 2 * (η / b) * ⟪g, z⟫ + (η / b) ^ 2 * ‖g‖ ^ 2 := by
    rw [norm_sub_sq_real, inner_smul_right, norm_smul, Real.norm_of_nonneg (div_nonneg hη.le hb.le)]
    rw [real_inner_comm z g]
    ring
  rw [hexp]
  field_simp [hη.ne', hb.ne']
  ring

private lemma adaGradNorm_pathwise_regret {Ω E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {η b₀ D : ℝ} (hη : 0 < η) (hb₀ : 0 < b₀) (_hD : 0 ≤ D)
    {xStar : E} {g : ℕ → Ω → E} {x₁ : E} (T : ℕ) {ω : Ω}
    (hbdd : ∀ t ≤ T, ‖adaGradNormIter η b₀ x₁ g t ω - xStar‖ ≤ D) :
    ∑ t ∈ Finset.range T, ⟪g t ω, adaGradNormIter η b₀ x₁ g t ω - xStar⟫ ≤
      (D ^ 2 / (2 * η) + η) * adaGradNormAccum b₀ g T ω := by
  let b : ℕ → ℝ := fun t ↦ adaGradNormAccum b₀ g t ω
  let z : ℕ → E := fun t ↦ adaGradNormIter η b₀ x₁ g t ω - xStar
  have hb_pos : ∀ t, 0 < b t := fun t ↦ adaGradNormAccum_pos hb₀ g t ω
  have hb_mono : Monotone b := adaGradNormAccum_mono b₀ g ω
  have hsum_eq : ∑ t ∈ Finset.range T, ⟪g t ω, z t⟫ =
      (2 * η)⁻¹ * ∑ t ∈ Finset.range T, b (t + 1) * (‖z t‖ ^ 2 - ‖z (t + 1)‖ ^ 2) +
        (η / 2) * ∑ t ∈ Finset.range T, ‖g t ω‖ ^ 2 / b (t + 1) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    have hz_succ : z (t + 1) = z t - (η / b (t + 1)) • g t ω := by
      dsimp only [z, b]
      rw [adaGradNormIter_succ]
      abel
    have hid := adaGradNorm_step_identity hη (hb_pos (t + 1)) (z t) (g t ω)
    rw [← hz_succ] at hid
    rw [hid]
    ring
  have habel : ∑ t ∈ Finset.range T, b (t + 1) * (‖z t‖ ^ 2 - ‖z (t + 1)‖ ^ 2) ≤
      b T * D ^ 2 := by
    cases T with
    | zero =>
      simp only [Finset.range_zero, Finset.sum_empty]
      exact mul_nonneg (hb_pos 0).le (sq_nonneg D)
    | succ n =>
      exact Optimization.sum_mul_sub_le_mul_of_bdd (A := fun t ↦ b (t + 1))
        (B := fun t ↦ ‖z t‖ ^ 2) (n := n) (M := D ^ 2)
        (hb_pos 1).le (fun i _ ↦ hb_mono (Nat.succ_le_succ (Nat.le_succ i)))
        (sq_nonneg _) fun t ht ↦
          pow_le_pow_left₀ (norm_nonneg _) (hbdd t (ht.trans (Nat.le_succ n))) 2
  have hgrad_sum : ∑ t ∈ Finset.range T, ‖g t ω‖ ^ 2 / b (t + 1) ≤ 2 * (b T - b 0) := by
    have hstep : ∀ t : ℕ, ‖g t ω‖ ^ 2 / b (t + 1) ≤ 2 * (b (t + 1) - b t) := fun t ↦ by
      have hsq_diff : ‖g t ω‖ ^ 2 = b (t + 1) ^ 2 - b t ^ 2 := by
        dsimp [b]
        rw [adaGradNormAccum_sq, adaGradNormAccum_sq, adaGradNormAccumSq_succ]
        ring
      rw [hsq_diff]
      have hbt1 : 0 < b (t + 1) := hb_pos (t + 1)
      have hle : b t ≤ b (t + 1) := hb_mono (Nat.le_succ t)
      rw [div_le_iff₀ hbt1]
      nlinarith
    calc ∑ t ∈ Finset.range T, ‖g t ω‖ ^ 2 / b (t + 1)
        ≤ ∑ t ∈ Finset.range T, 2 * (b (t + 1) - b t) := Finset.sum_le_sum fun t _ ↦ hstep t
      _ = 2 * (b T - b 0) := by
          rw [← Finset.mul_sum, Finset.sum_range_sub b T]
  have hb0_ge : 0 ≤ b 0 := (hb_pos 0).le
  rw [hsum_eq]
  have h1 : (2 * η)⁻¹ * ∑ t ∈ Finset.range T, b (t + 1) * (‖z t‖ ^ 2 - ‖z (t + 1)‖ ^ 2) ≤
      (D ^ 2 / (2 * η)) * b T := by
    have hmul := mul_le_mul_of_nonneg_left habel (inv_nonneg.mpr (by positivity : (0 : ℝ) ≤ 2 * η))
    have hrew : (2 * η)⁻¹ * (b T * D ^ 2) = D ^ 2 / (2 * η) * b T := by ring
    exact hmul.trans_eq hrew
  have h2 : (η / 2) * ∑ t ∈ Finset.range T, ‖g t ω‖ ^ 2 / b (t + 1) ≤ η * b T := by
    have hle : η / 2 * (2 * (b T - b 0)) ≤ η * b T := by nlinarith
    exact (mul_le_mul_of_nonneg_left hgrad_sum (by positivity)).trans hle
  linarith

/-- Sharp square-root form of the noise-adaptive average-iterate upper bound for AdaGrad-Norm
under smoothness, conditional unbiasedness, the ABC condition, and almost-sure trajectory
stability. -/
theorem adaGradNorm_abc_root_bound {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ}
    {L A B C b₀ η D : ℝ} {f : E → ℝ} {gradF : E → E} {xStar x₁ : E} {g : ℕ → Ω → E}
    (hL : 0 < L) (hconv : ConvexOn ℝ Set.univ f) (hsmooth : TauCeti.HasLipschitzGrad L f gradF)
    (hmin : IsMinOn f Set.univ xStar) (hb₀ : 0 < b₀) (hη : 0 < η) (hD : 0 ≤ D)
    (hg_meas : ∀ t, StronglyMeasurable[ℱ (t + 1)] (g t))
    (hunb : IsUnbiasedOracle P ℱ gradF (adaGradNormIter η b₀ x₁ g) g)
    (habc : HasABCNoise P ℱ A B C f gradF xStar (adaGradNormIter η b₀ x₁ g) g)
    (hbdd : ∀ t, ∀ᵐ ω ∂P, ‖adaGradNormIter η b₀ x₁ g t ω - xStar‖ ≤ D)
    {T : ℕ} (hT : 1 ≤ T) :
    ∫ ω, f (avgIter (adaGradNormIter η b₀ x₁ g) T ω) - f xStar ∂P ≤
      ((D ^ 2 / (2 * η) + η) ^ 2 * (A + 2 * L * B) +
        Real.sqrt ((D ^ 2 / (2 * η) + η) ^ 4 * (A + 2 * L * B) ^ 2 +
          4 * (D ^ 2 / (2 * η) + η) ^ 2 * (b₀ ^ 2 + C * T))) / (2 * T) := by
  let x := adaGradNormIter η b₀ x₁ g
  let Γ : ℝ := D ^ 2 / (2 * η) + η
  let Q : ℝ := A + 2 * L * B
  let S : ℝ := ∑ t ∈ Finset.range T, ∫ ω, f (x t ω) - f xStar ∂P
  have hx_meas : ∀ t, StronglyMeasurable[ℱ t] (x t) :=
    fun t ↦ stronglyMeasurable_adaGradNormIter hg_meas t
  have hx_ae : ∀ t, AEStronglyMeasurable (x t) P :=
    fun t ↦ ((hx_meas t).mono (ℱ.le t)).aestronglyMeasurable
  have hS_nn : 0 ≤ S := Finset.sum_nonneg fun t _ ↦
    integral_nonneg fun ω ↦ sub_nonneg.mpr (hmin (Set.mem_univ _))
  have hΓ_nn : 0 ≤ Γ := by dsimp [Γ]; positivity
  have hQ_nn : 0 ≤ Q := by
    rcases habc with ⟨hA, hB, _⟩
    dsimp [Q]; positivity
  have hC_nn : 0 ≤ C := habc.2.2.1
  have hpath : ∀ᵐ ω ∂P, ∑ t ∈ Finset.range T, ⟪g t ω, x t ω - xStar⟫ ≤
      Γ * adaGradNormAccum b₀ g T ω := by
    have hae_all : ∀ᵐ ω ∂P, ∀ t ≤ T, ‖x t ω - xStar‖ ≤ D :=
      (ae_ball_iff (Set.finite_le_nat T).countable).mpr fun t _ ↦ hbdd t
    filter_upwards [hae_all] with ω hω
    exact adaGradNorm_pathwise_regret hη hb₀ hD T hω
  have hterm_int : ∀ t ∈ Finset.range T, Integrable (fun ω ↦ ⟪g t ω, x t ω - xStar⟫) P := by
    intro t _
    have hdom : Integrable (fun ω ↦ D * ‖g t ω‖) P := (hunb.1 t).norm.const_mul D
    have hae : AEStronglyMeasurable (fun ω ↦ ⟪g t ω, x t ω - xStar⟫) P :=
      (hunb.1 t).aestronglyMeasurable.inner ((hx_ae t).sub aestronglyMeasurable_const)
    refine hdom.mono' hae ?_
    filter_upwards [hbdd t] with ω hω
    rw [Real.norm_eq_abs]
    calc |⟪g t ω, x t ω - xStar⟫| ≤ ‖g t ω‖ * ‖x t ω - xStar‖ := abs_real_inner_le_norm _ _
      _ ≤ ‖g t ω‖ * D := mul_le_mul_of_nonneg_left hω (norm_nonneg _)
      _ = D * ‖g t ω‖ := mul_comm _ _
  have hbT_sq_int : Integrable (fun ω ↦ adaGradNormAccum b₀ g T ω ^ 2) P := by
    have heq : (fun ω ↦ adaGradNormAccum b₀ g T ω ^ 2) =
        fun ω ↦ b₀ ^ 2 + ∑ t ∈ Finset.range T, ‖g t ω‖ ^ 2 := by
      ext ω
      rw [adaGradNormAccum_sq, adaGradNormAccumSq_def]
    rw [heq]
    exact (integrable_const _).add (integrable_finsetSum (Finset.range T) fun t _ ↦ habc.2.2.2.1 t)
  have hbT_norm_sq : Integrable (fun ω ↦ ‖adaGradNormAccum b₀ g T ω‖ ^ 2) P := by
    simpa only [Real.norm_eq_abs, sq_abs] using hbT_sq_int
  have hbT_meas : AEStronglyMeasurable (adaGradNormAccum b₀ g T) P :=
    ((stronglyMeasurable_adaGradNormAccum hg_meas T).mono (ℱ.le T)).aestronglyMeasurable
  have hbT_int : Integrable (adaGradNormAccum b₀ g T) P :=
    ((memLp_two_iff_integrable_sq_norm hbT_meas).mpr hbT_norm_sq).integrable one_le_two
  have hS_le_exp : S ≤ Γ * ∫ ω, adaGradNormAccum b₀ g T ω ∂P := by
    have hconv_le : ∀ t ∈ Finset.range T,
        ∫ ω, f (x t ω) - f xStar ∂P ≤ ∫ ω, ⟪g t ω, x t ω - xStar⟫ ∂P := by
      intro t ht
      have hΔ_int := integral_sub_le_half_mul_sq hsmooth hmin (hx_ae t) (hbdd t)
      have hgrz_int : Integrable (fun ω ↦ ⟪gradF (x t ω), x t ω - xStar⟫) P := by
        have hdom : Integrable (fun ω ↦ D * ‖gradF (x t ω)‖) P :=
          (hunb.2.1 t).norm.const_mul D
        refine hdom.mono'
          ((hunb.2.1 t).aestronglyMeasurable.inner ((hx_ae t).sub aestronglyMeasurable_const)) ?_
        filter_upwards [hbdd t] with ω hω
        rw [Real.norm_eq_abs]
        calc |⟪gradF (x t ω), x t ω - xStar⟫| ≤ ‖gradF (x t ω)‖ * ‖x t ω - xStar‖ :=
              abs_real_inner_le_norm _ _
          _ ≤ ‖gradF (x t ω)‖ * D := mul_le_mul_of_nonneg_left hω (norm_nonneg _)
          _ = D * ‖gradF (x t ω)‖ := mul_comm _ _
      have hmono := integral_mono hΔ_int hgrz_int fun ω ↦ by
        have hsup := hconv.add_inner_le_of_hasFDerivAt (hsmooth.hasFDerivAt (x t ω)) xStar
        rw [show xStar - x t ω = -(x t ω - xStar) by abel, inner_neg_right] at hsup
        linarith
      rw [← integral_inner_oracle_eq_grad hsmooth hmin hunb habc.2.2.2.1 hx_meas hbdd t] at hmono
      exact hmono
    have hsum_le : S ≤ ∫ ω, ∑ t ∈ Finset.range T, ⟪g t ω, x t ω - xStar⟫ ∂P := by
      rw [integral_finsetSum (Finset.range T) hterm_int]
      exact Finset.sum_le_sum hconv_le
    have hint_path := integral_mono_ae (integrable_finsetSum (Finset.range T) hterm_int)
      (hbT_int.const_mul Γ) hpath
    rw [integral_const_mul] at hint_path
    exact hsum_le.trans hint_path
  have hS_self : S ≤ Γ * Real.sqrt (b₀ ^ 2 + C * T + Q * S) := by
    have hj := integral_le_sqrt_integral_sq hbT_meas hbT_sq_int
    have habc_sum := sum_integral_norm_sq_le_abc hsmooth hmin habc hx_meas hbdd T
    have hsq_eq : ∫ ω, adaGradNormAccum b₀ g T ω ^ 2 ∂P =
        b₀ ^ 2 + ∑ t ∈ Finset.range T, ∫ ω, ‖g t ω‖ ^ 2 ∂P := by
      have heq : (fun ω ↦ adaGradNormAccum b₀ g T ω ^ 2) =
          fun ω ↦ b₀ ^ 2 + ∑ t ∈ Finset.range T, ‖g t ω‖ ^ 2 := by
        ext ω
        rw [adaGradNormAccum_sq, adaGradNormAccumSq_def]
      rw [heq, integral_add (integrable_const _)
          (integrable_finsetSum (Finset.range T) fun t _ ↦ habc.2.2.2.1 t),
        integral_const, probReal_univ, one_smul,
        integral_finsetSum (Finset.range T) fun t _ ↦ habc.2.2.2.1 t]
    have hrad : ∫ ω, adaGradNormAccum b₀ g T ω ^ 2 ∂P ≤ b₀ ^ 2 + C * T + Q * S := by
      rw [hsq_eq]
      linarith
    exact hS_le_exp.trans (mul_le_mul_of_nonneg_left (hj.trans (Real.sqrt_le_sqrt hrad)) hΓ_nn)
  have hS_quad := quadratic_sqrt_solve hS_nn hΓ_nn (by positivity) hQ_nn hS_self
  have havg := integral_avgIter_sub_le_avg_sum hconv hsmooth hmin hx_ae hbdd hT
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have hdiv : S / T ≤ (Γ ^ 2 * Q + Real.sqrt (Γ ^ 4 * Q ^ 2 + 4 * Γ ^ 2 * (b₀ ^ 2 + C * T))) /
      (2 * T) := by
    have hdiv' : S / T ≤
        ((Γ ^ 2 * Q + Real.sqrt (Γ ^ 4 * Q ^ 2 + 4 * Γ ^ 2 * (b₀ ^ 2 + C * T))) / 2) / T :=
      div_le_div_of_nonneg_right (by simpa [add_assoc, add_comm, add_left_comm] using hS_quad)
        hT_pos.le
    simpa [div_div, mul_comm (2 : ℝ) (T : ℝ)] using hdiv'
  exact havg.trans hdiv

/-- Main noise-adaptive expected average-iterate upper bound for AdaGrad-Norm under the ABC
condition (`(Γ ^ 2 * Q + Γ * b₀) / T + Γ * √(C / T)`). -/
theorem adaGradNorm_abc_upper_bound {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ}
    {L A B C b₀ η D : ℝ} {f : E → ℝ} {gradF : E → E} {xStar x₁ : E} {g : ℕ → Ω → E}
    (hL : 0 < L) (hconv : ConvexOn ℝ Set.univ f) (hsmooth : TauCeti.HasLipschitzGrad L f gradF)
    (hmin : IsMinOn f Set.univ xStar) (hb₀ : 0 < b₀) (hη : 0 < η) (hD : 0 ≤ D)
    (hg_meas : ∀ t, StronglyMeasurable[ℱ (t + 1)] (g t))
    (hunb : IsUnbiasedOracle P ℱ gradF (adaGradNormIter η b₀ x₁ g) g)
    (habc : HasABCNoise P ℱ A B C f gradF xStar (adaGradNormIter η b₀ x₁ g) g)
    (hbdd : ∀ t, ∀ᵐ ω ∂P, ‖adaGradNormIter η b₀ x₁ g t ω - xStar‖ ≤ D)
    {T : ℕ} (hT : 1 ≤ T) :
    ∫ ω, f (avgIter (adaGradNormIter η b₀ x₁ g) T ω) - f xStar ∂P ≤
      ((D ^ 2 / (2 * η) + η) ^ 2 * (A + 2 * L * B) + (D ^ 2 / (2 * η) + η) * b₀) / T +
        (D ^ 2 / (2 * η) + η) * Real.sqrt (C / T) := by
  have hroot := adaGradNorm_abc_root_bound hL hconv hsmooth hmin hb₀ hη hD hg_meas hunb habc hbdd hT
  rcases habc with ⟨hA, hB, hC, _⟩
  exact hroot.trans (sqrt_root_linear_le (by positivity) (by positivity) hb₀.le hC hT)

/-- `O(1 / T)` specialization of `adaGradNorm_abc_upper_bound` when the additive ABC residual
coefficient `C` vanishes (`C = 0`). -/
theorem adaGradNorm_abc_zero_residual_bound {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ}
    {L A B b₀ η D : ℝ} {f : E → ℝ} {gradF : E → E} {xStar x₁ : E} {g : ℕ → Ω → E}
    (hL : 0 < L) (hconv : ConvexOn ℝ Set.univ f) (hsmooth : TauCeti.HasLipschitzGrad L f gradF)
    (hmin : IsMinOn f Set.univ xStar) (hb₀ : 0 < b₀) (hη : 0 < η) (hD : 0 ≤ D)
    (hg_meas : ∀ t, StronglyMeasurable[ℱ (t + 1)] (g t))
    (hunb : IsUnbiasedOracle P ℱ gradF (adaGradNormIter η b₀ x₁ g) g)
    (habc : HasABCNoise P ℱ A B 0 f gradF xStar (adaGradNormIter η b₀ x₁ g) g)
    (hbdd : ∀ t, ∀ᵐ ω ∂P, ‖adaGradNormIter η b₀ x₁ g t ω - xStar‖ ≤ D)
    {T : ℕ} (hT : 1 ≤ T) :
    ∫ ω, f (avgIter (adaGradNormIter η b₀ x₁ g) T ω) - f xStar ∂P ≤
      ((D ^ 2 / (2 * η) + η) ^ 2 * (A + 2 * L * B) + (D ^ 2 / (2 * η) + η) * b₀) / T := by
  have h := adaGradNorm_abc_upper_bound hL hconv hsmooth hmin hb₀ hη hD hg_meas hunb habc hbdd hT
  simpa using h

/-- Bounded-variance specialization of `adaGradNorm_abc_upper_bound` (`(A, B, C) = (0, 1, σ²)`),
yielding `(2 * L * Γ ^ 2 + Γ * b₀) / T + Γ * σ / √T`. -/
theorem adaGradNorm_bounded_variance_upper_bound {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ}
    {L σ b₀ η D : ℝ} {f : E → ℝ} {gradF : E → E} {xStar x₁ : E} {g : ℕ → Ω → E}
    (hL : 0 < L) (hconv : ConvexOn ℝ Set.univ f) (hsmooth : TauCeti.HasLipschitzGrad L f gradF)
    (hmin : IsMinOn f Set.univ xStar) (hb₀ : 0 < b₀) (hη : 0 < η) (hD : 0 ≤ D)
    (hg_meas : ∀ t, StronglyMeasurable[ℱ (t + 1)] (g t))
    (hunb : IsUnbiasedOracle P ℱ gradF (adaGradNormIter η b₀ x₁ g) g)
    (hbv : HasBoundedVarianceNoise P ℱ σ gradF (adaGradNormIter η b₀ x₁ g) g)
    (hbdd : ∀ t, ∀ᵐ ω ∂P, ‖adaGradNormIter η b₀ x₁ g t ω - xStar‖ ≤ D)
    {T : ℕ} (hT : 1 ≤ T) :
    ∫ ω, f (avgIter (adaGradNormIter η b₀ x₁ g) T ω) - f xStar ∂P ≤
      (2 * L * (D ^ 2 / (2 * η) + η) ^ 2 + (D ^ 2 / (2 * η) + η) * b₀) / T +
        (D ^ 2 / (2 * η) + η) * σ / Real.sqrt T := by
  let x := adaGradNormIter η b₀ x₁ g
  have hx_meas : ∀ t, StronglyMeasurable[ℱ t] (x t) :=
    fun t ↦ stronglyMeasurable_adaGradNormIter hg_meas t
  have hgrad_meas : ∀ t, StronglyMeasurable[ℱ t] (fun ω ↦ gradF (x t ω)) :=
    fun t ↦ hsmooth.continuous_grad.comp_stronglyMeasurable (hx_meas t)
  have hgrad_L2 : ∀ t, MemLp (fun ω ↦ gradF (x t ω)) 2 P :=
    fun t ↦ integrable_grad_of_bdd hsmooth hmin ((hx_meas t).mono (ℱ.le t)).aestronglyMeasurable
      (hbdd t)
  have habc := hasABCNoise_of_hasBoundedVarianceNoise (f := f) (xStar := xStar)
    hunb hbv hgrad_meas hgrad_L2
  have h := adaGradNorm_abc_upper_bound hL hconv hsmooth hmin hb₀ hη hD hg_meas hunb habc hbdd hT
  have hσ : 0 ≤ σ := hbv.1
  have hsq : Real.sqrt (σ ^ 2 / T) = σ / Real.sqrt T := by
    rw [Real.sqrt_div (sq_nonneg σ), Real.sqrt_sq hσ]
  rw [hsq] at h
  rw [show (0 : ℝ) + 2 * L * 1 = 2 * L by ring, mul_comm ((D ^ 2 / (2 * η) + η) ^ 2) (2 * L),
    mul_div_assoc'] at h
  exact h

/-- Markov `1 / δ` high-probability bound for the uniformly averaged AdaGrad-Norm iterate under
bounded variance, complementing the polylogarithmic-confidence impossibility theorem. -/
theorem adaGradNorm_markov_high_prob {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ}
    {L σ b₀ η D δ : ℝ} {f : E → ℝ} {gradF : E → E} {xStar x₁ : E} {g : ℕ → Ω → E}
    (hL : 0 < L) (hconv : ConvexOn ℝ Set.univ f) (hsmooth : TauCeti.HasLipschitzGrad L f gradF)
    (hmin : IsMinOn f Set.univ xStar) (hb₀ : 0 < b₀) (hη : 0 < η) (hD : 0 ≤ D) (hδ : 0 < δ)
    (hg_meas : ∀ t, StronglyMeasurable[ℱ (t + 1)] (g t))
    (hunb : IsUnbiasedOracle P ℱ gradF (adaGradNormIter η b₀ x₁ g) g)
    (hbv : HasBoundedVarianceNoise P ℱ σ gradF (adaGradNormIter η b₀ x₁ g) g)
    (hbdd : ∀ t, ∀ᵐ ω ∂P, ‖adaGradNormIter η b₀ x₁ g t ω - xStar‖ ≤ D)
    {T : ℕ} (hT : 1 ≤ T) :
    P.real {ω | δ⁻¹ * ((2 * L * (D ^ 2 / (2 * η) + η) ^ 2 + (D ^ 2 / (2 * η) + η) * b₀) / T +
      (D ^ 2 / (2 * η) + η) * σ / Real.sqrt T) <
        f (avgIter (adaGradNormIter η b₀ x₁ g) T ω) - f xStar} ≤ δ := by
  let x := adaGradNormIter η b₀ x₁ g
  let Γ : ℝ := D ^ 2 / (2 * η) + η
  let M : ℝ := (2 * L * Γ ^ 2 + Γ * b₀) / T + Γ * σ / Real.sqrt T
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have hM_pos : 0 < M := by
    have hΓ_pos : 0 < Γ := by dsimp [Γ]; positivity
    have hterm1 : 0 < (2 * L * Γ ^ 2 + Γ * b₀) / T := div_pos (by positivity) hT_pos
    have hterm2 : 0 ≤ Γ * σ / Real.sqrt T := div_nonneg (mul_nonneg hΓ_pos.le hbv.1)
      (Real.sqrt_nonneg _)
    linarith
  have hx_meas : ∀ t, StronglyMeasurable[ℱ t] (x t) :=
    fun t ↦ stronglyMeasurable_adaGradNormIter hg_meas t
  have havg_meas : AEStronglyMeasurable (avgIter x T) P :=
    ((stronglyMeasurable_avgIter hx_meas T).mono (ℱ.le T)).aestronglyMeasurable
  have havg_bdd : ∀ᵐ ω ∂P, ‖avgIter x T ω - xStar‖ ≤ D := by
    have hae_all : ∀ᵐ ω ∂P, ∀ t ∈ Finset.range T, ‖x t ω - xStar‖ ≤ D :=
      ae_ball_iff (Finset.countable_toSet _) |>.mpr fun t _ ↦ hbdd t
    filter_upwards [hae_all] with ω hω
    have hsplit : avgIter x T ω - xStar =
        (T : ℝ)⁻¹ • ∑ t ∈ Finset.range T, (x t ω - xStar) := by
      rw [avgIter_def, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, smul_sub]
      rw [← Nat.cast_smul_eq_nsmul ℝ T xStar, smul_smul, inv_mul_cancel₀ hT_pos.ne', one_smul]
    rw [hsplit, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hT_pos.le)]
    calc (T : ℝ)⁻¹ * ‖∑ t ∈ Finset.range T, (x t ω - xStar)‖
        ≤ (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, ‖x t ω - xStar‖ :=
          mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr hT_pos.le)
      _ ≤ (T : ℝ)⁻¹ * ∑ _ ∈ Finset.range T, D :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum hω) (inv_nonneg.mpr hT_pos.le)
      _ = D := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← mul_assoc,
            inv_mul_cancel₀ hT_pos.ne', one_mul]
  have havg_int := integral_sub_le_half_mul_sq hsmooth hmin havg_meas havg_bdd
  have hexp := adaGradNorm_bounded_variance_upper_bound hL hconv hsmooth hmin hb₀ hη hD hg_meas
    hunb hbv hbdd hT
  have hmarkov := mul_meas_ge_le_integral_of_nonneg
    (Eventually.of_forall fun ω ↦ sub_nonneg.mpr (hmin (Set.mem_univ (avgIter x T ω))))
    havg_int (δ⁻¹ * M)
  have hsub : {ω | δ⁻¹ * M < f (avgIter x T ω) - f xStar} ⊆
      {ω | δ⁻¹ * M ≤ f (avgIter x T ω) - f xStar} := fun _ h ↦ le_of_lt (Set.mem_ofPred.mp h)
  have hmeas_le := measureReal_mono hsub (measure_ne_top P _)
  have hpos_coeff : 0 < δ⁻¹ * M := mul_pos (inv_pos.mpr hδ) hM_pos
  have hfinal := le_of_mul_le_mul_left (by
    calc (δ⁻¹ * M) * P.real {ω | δ⁻¹ * M < f (avgIter x T ω) - f xStar}
        ≤ (δ⁻¹ * M) * P.real {ω | δ⁻¹ * M ≤ f (avgIter x T ω) - f xStar} :=
          mul_le_mul_of_nonneg_left hmeas_le hpos_coeff.le
      _ ≤ ∫ ω, f (avgIter x T ω) - f xStar ∂P := hmarkov
      _ ≤ M := hexp
      _ = (δ⁻¹ * M) * δ := by field_simp [hδ.ne']) hpos_coeff
  exact hfinal

end AdaGradNorm

/-! ### Part 2: Coordinate-wise AdaGrad noise-adaptive upper bounds -/

section AdaGradCoord

private lemma adaGradCoord_pathwise_regret {Ω : Type*} {d : ℕ} {η : ℝ} {b₀ D : Fin d → ℝ}
    (hη : 0 < η) (hb₀ : ∀ i, 0 < b₀ i) (_hD : ∀ i, 0 ≤ D i)
    {xStar : EuclideanSpace ℝ (Fin d)} {g : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    {x₁ : EuclideanSpace ℝ (Fin d)} (T : ℕ) {ω : Ω}
    (hbdd : ∀ t ≤ T, ∀ i : Fin d, |adaGradCoordIter η b₀ x₁ g t ω i - xStar i| ≤ D i) :
    ∑ t ∈ Finset.range T, ⟪g t ω, adaGradCoordIter η b₀ x₁ g t ω - xStar⟫ ≤
      ∑ i : Fin d, ((D i) ^ 2 / (2 * η) + η) * adaGradCoordAccum b₀ g T i ω := by
  have hinner : ∀ t : ℕ, ⟪g t ω, adaGradCoordIter η b₀ x₁ g t ω - xStar⟫ =
      ∑ i : Fin d, g t ω i * (adaGradCoordIter η b₀ x₁ g t ω i - xStar i) := fun t ↦ by
    rw [PiLp.inner_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [RCLike.inner_apply, mul_comm]
  simp_rw [hinner]
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  let b : ℕ → ℝ := fun t ↦ adaGradCoordAccum b₀ g t i ω
  let z : ℕ → ℝ := fun t ↦ adaGradCoordIter η b₀ x₁ g t ω i - xStar i
  have hb_pos : ∀ t, 0 < b t := fun t ↦ adaGradCoordAccum_pos hb₀ g t i ω
  have hb_mono : Monotone b := adaGradCoordAccum_mono b₀ g i ω
  have hsum_eq : ∑ t ∈ Finset.range T, g t ω i * z t =
      (2 * η)⁻¹ * ∑ t ∈ Finset.range T, b (t + 1) * (z t ^ 2 - z (t + 1) ^ 2) +
        (η / 2) * ∑ t ∈ Finset.range T, (g t ω i) ^ 2 / b (t + 1) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    have hz_succ : z (t + 1) = z t - (η / b (t + 1)) * g t ω i := by
      change adaGradCoordIter η b₀ x₁ g (t + 1) ω i - xStar i = _
      rw [adaGradCoordIter_succ_apply]
      change adaGradCoordIter η b₀ x₁ g t ω i - (η / b (t + 1)) * g t ω i - xStar i = _
      ring
    have hbt1 : b (t + 1) ≠ 0 := (hb_pos (t + 1)).ne'
    rw [hz_succ]
    field_simp [hη.ne', hbt1]
    ring
  have habel : ∑ t ∈ Finset.range T, b (t + 1) * (z t ^ 2 - z (t + 1) ^ 2) ≤
      b T * (D i) ^ 2 := by
    cases T with
    | zero =>
      simp only [Finset.range_zero, Finset.sum_empty]
      exact mul_nonneg (hb_pos 0).le (sq_nonneg (D i))
    | succ n =>
      exact Optimization.sum_mul_sub_le_mul_of_bdd (A := fun t ↦ b (t + 1))
        (B := fun t ↦ z t ^ 2) (n := n) (M := (D i) ^ 2)
        (hb_pos 1).le (fun j _ ↦ hb_mono (Nat.succ_le_succ (Nat.le_succ j)))
        (sq_nonneg _) fun t ht ↦ by
          have hsq := pow_le_pow_left₀ (abs_nonneg _)
            (hbdd t (ht.trans (Nat.le_succ n)) i) 2
          simpa [sq_abs] using hsq
  have hgrad_sum : ∑ t ∈ Finset.range T, (g t ω i) ^ 2 / b (t + 1) ≤ 2 * (b T - b 0) := by
    have hstep : ∀ t : ℕ, (g t ω i) ^ 2 / b (t + 1) ≤ 2 * (b (t + 1) - b t) := fun t ↦ by
      have hsq_diff : (g t ω i) ^ 2 = b (t + 1) ^ 2 - b t ^ 2 := by
        dsimp [b]
        rw [adaGradCoordAccum_sq, adaGradCoordAccum_sq, adaGradCoordAccumSq_succ]
        ring
      rw [hsq_diff]
      have hbt1 : 0 < b (t + 1) := hb_pos (t + 1)
      have hle : b t ≤ b (t + 1) := hb_mono (Nat.le_succ t)
      rw [div_le_iff₀ hbt1]
      nlinarith
    calc ∑ t ∈ Finset.range T, (g t ω i) ^ 2 / b (t + 1)
        ≤ ∑ t ∈ Finset.range T, 2 * (b (t + 1) - b t) := Finset.sum_le_sum fun t _ ↦ hstep t
      _ = 2 * (b T - b 0) := by
          rw [← Finset.mul_sum, Finset.sum_range_sub b T]
  have hb0_ge : 0 ≤ b 0 := (hb_pos 0).le
  rw [hsum_eq]
  have h1 : (2 * η)⁻¹ * ∑ t ∈ Finset.range T, b (t + 1) * (z t ^ 2 - z (t + 1) ^ 2) ≤
      ((D i) ^ 2 / (2 * η)) * b T := by
    have hmul := mul_le_mul_of_nonneg_left habel (inv_nonneg.mpr (by positivity : (0 : ℝ) ≤ 2 * η))
    have hrew : (2 * η)⁻¹ * (b T * (D i) ^ 2) = (D i) ^ 2 / (2 * η) * b T := by ring
    exact hmul.trans_eq hrew
  have h2 : (η / 2) * ∑ t ∈ Finset.range T, (g t ω i) ^ 2 / b (t + 1) ≤ η * b T := by
    have hle : η / 2 * (2 * (b T - b 0)) ≤ η * b T := by nlinarith
    exact (mul_le_mul_of_nonneg_left hgrad_sum (by positivity)).trans hle
  linarith

private lemma norm_sub_le_of_coord_abs_le {d : ℕ} {D : Fin d → ℝ}
    {x xStar : EuclideanSpace ℝ (Fin d)} (h : ∀ i : Fin d, |x i - xStar i| ≤ D i) :
    ‖x - xStar‖ ≤ Real.sqrt (∑ i : Fin d, (D i) ^ 2) := by
  rw [← Real.sqrt_sq (norm_nonneg _)]
  refine Real.sqrt_le_sqrt ?_
  rw [PiLp.norm_sq_eq_of_L2]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hsq := pow_le_pow_left₀ (abs_nonneg _) (h i) 2
  simpa [Real.norm_eq_abs, sq_abs] using hsq

/-- Sharp square-root form of the noise-adaptive average-iterate upper bound for coordinate-wise
AdaGrad on `EuclideanSpace ℝ (Fin d)` under smoothness, conditional unbiasedness, the ABC
condition, and almost-sure coordinate-wise trajectory stability. -/
theorem adaGradCoord_abc_root_bound {Ω : Type*} {mΩ : MeasurableSpace Ω} {d : ℕ}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ}
    {L A B C η : ℝ} {b₀ D : Fin d → ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {gradF : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {xStar x₁ : EuclideanSpace ℝ (Fin d)} {g : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    (hL : 0 < L) (hconv : ConvexOn ℝ Set.univ f) (hsmooth : TauCeti.HasLipschitzGrad L f gradF)
    (hmin : IsMinOn f Set.univ xStar) (hb₀ : ∀ i, 0 < b₀ i) (hη : 0 < η) (hD : ∀ i, 0 ≤ D i)
    (hg_meas : ∀ t, StronglyMeasurable[ℱ (t + 1)] (g t))
    (hunb : IsUnbiasedOracle P ℱ gradF (adaGradCoordIter η b₀ x₁ g) g)
    (habc : HasABCNoise P ℱ A B C f gradF xStar (adaGradCoordIter η b₀ x₁ g) g)
    (hbdd : ∀ t (i : Fin d), ∀ᵐ ω ∂P, |adaGradCoordIter η b₀ x₁ g t ω i - xStar i| ≤ D i)
    {T : ℕ} (hT : 1 ≤ T) :
    ∫ ω, f (avgIter (adaGradCoordIter η b₀ x₁ g) T ω) - f xStar ∂P ≤
      ((∑ i : Fin d, ((D i) ^ 2 / (2 * η) + η) ^ 2) * (A + 2 * L * B) +
        Real.sqrt ((∑ i : Fin d, ((D i) ^ 2 / (2 * η) + η) ^ 2) ^ 2 * (A + 2 * L * B) ^ 2 +
          4 * (∑ i : Fin d, ((D i) ^ 2 / (2 * η) + η) ^ 2) *
            ((∑ i : Fin d, (b₀ i) ^ 2) + C * T))) / (2 * T) := by
  let x := adaGradCoordIter η b₀ x₁ g
  let Γ : Fin d → ℝ := fun i ↦ (D i) ^ 2 / (2 * η) + η
  let Λ : ℝ := Real.sqrt (∑ i : Fin d, (Γ i) ^ 2)
  let β₀ : ℝ := Real.sqrt (∑ i : Fin d, (b₀ i) ^ 2)
  let R : ℝ := Real.sqrt (∑ i : Fin d, (D i) ^ 2)
  let Q : ℝ := A + 2 * L * B
  let S : ℝ := ∑ t ∈ Finset.range T, ∫ ω, f (x t ω) - f xStar ∂P
  have hΛ_sq : Λ ^ 2 = ∑ i : Fin d, (Γ i) ^ 2 :=
    Real.sq_sqrt (Finset.sum_nonneg fun i _ ↦ sq_nonneg (Γ i))
  have hβ₀_sq : β₀ ^ 2 = ∑ i : Fin d, (b₀ i) ^ 2 :=
    Real.sq_sqrt (Finset.sum_nonneg fun i _ ↦ sq_nonneg (b₀ i))
  have hx_meas : ∀ t, StronglyMeasurable[ℱ t] (x t) :=
    fun t ↦ stronglyMeasurable_adaGradCoordIter hg_meas t
  have hx_ae : ∀ t, AEStronglyMeasurable (x t) P :=
    fun t ↦ ((hx_meas t).mono (ℱ.le t)).aestronglyMeasurable
  have hx_norm_bdd : ∀ t, ∀ᵐ ω ∂P, ‖x t ω - xStar‖ ≤ R := fun t ↦ by
    have hae : ∀ᵐ ω ∂P, ∀ i : Fin d, |x t ω i - xStar i| ≤ D i :=
      ae_all_iff.mpr fun i ↦ hbdd t i
    filter_upwards [hae] with ω hω
    exact norm_sub_le_of_coord_abs_le hω
  have hS_nn : 0 ≤ S := Finset.sum_nonneg fun t _ ↦
    integral_nonneg fun ω ↦ sub_nonneg.mpr (hmin (Set.mem_univ _))
  have hΛ_nn : 0 ≤ Λ := Real.sqrt_nonneg _
  have hQ_nn : 0 ≤ Q := by
    rcases habc with ⟨hA, hB, _⟩
    dsimp [Q]; positivity
  have hC_nn : 0 ≤ C := habc.2.2.1
  have hpath : ∀ᵐ ω ∂P, ∑ t ∈ Finset.range T, ⟪g t ω, x t ω - xStar⟫ ≤
      ∑ i : Fin d, Γ i * adaGradCoordAccum b₀ g T i ω := by
    have hae_all : ∀ᵐ ω ∂P, ∀ t ≤ T, ∀ i : Fin d, |x t ω i - xStar i| ≤ D i :=
      (ae_ball_iff (Set.finite_le_nat T).countable).mpr fun t _ ↦ ae_all_iff.mpr fun i ↦ hbdd t i
    filter_upwards [hae_all] with ω hω
    exact adaGradCoord_pathwise_regret hη hb₀ hD T hω
  have hterm_int : ∀ t ∈ Finset.range T, Integrable (fun ω ↦ ⟪g t ω, x t ω - xStar⟫) P := by
    intro t _
    have hdom : Integrable (fun ω ↦ R * ‖g t ω‖) P := (hunb.1 t).norm.const_mul R
    have hae : AEStronglyMeasurable (fun ω ↦ ⟪g t ω, x t ω - xStar⟫) P :=
      (hunb.1 t).aestronglyMeasurable.inner ((hx_ae t).sub aestronglyMeasurable_const)
    refine hdom.mono' hae ?_
    filter_upwards [hx_norm_bdd t] with ω hω
    rw [Real.norm_eq_abs]
    calc |⟪g t ω, x t ω - xStar⟫| ≤ ‖g t ω‖ * ‖x t ω - xStar‖ := abs_real_inner_le_norm _ _
      _ ≤ ‖g t ω‖ * R := mul_le_mul_of_nonneg_left hω (norm_nonneg _)
      _ = R * ‖g t ω‖ := mul_comm _ _
  have hgi_sq_int : ∀ (t : ℕ) (i : Fin d), Integrable (fun ω ↦ (g t ω i) ^ 2) P := fun t i ↦ by
    refine (habc.2.2.2.1 t).mono' ?_ (Eventually.of_forall fun ω ↦ ?_)
    · exact ((PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i).comp_aestronglyMeasurable
        (hunb.1 t).aestronglyMeasurable).pow 2
    · rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), PiLp.norm_sq_eq_of_L2]
      simpa [Real.norm_eq_abs, sq_abs] using
        Finset.single_le_sum (fun j _ ↦ sq_nonneg (g t ω j)) (Finset.mem_univ i)
  have hbTi_sq_int : ∀ i : Fin d, Integrable (fun ω ↦ adaGradCoordAccum b₀ g T i ω ^ 2) P :=
    fun i ↦ by
      have heq : (fun ω ↦ adaGradCoordAccum b₀ g T i ω ^ 2) =
          fun ω ↦ (b₀ i) ^ 2 + ∑ t ∈ Finset.range T, (g t ω i) ^ 2 := by
        ext ω
        rw [adaGradCoordAccum_sq, adaGradCoordAccumSq_def]
      rw [heq]
      exact (integrable_const _).add
        (integrable_finsetSum (Finset.range T) fun t _ ↦ hgi_sq_int t i)
  have hbTi_norm_sq : ∀ i : Fin d,
      Integrable (fun ω ↦ ‖adaGradCoordAccum b₀ g T i ω‖ ^ 2) P := fun i ↦ by
    simpa only [Real.norm_eq_abs, sq_abs] using hbTi_sq_int i
  have hbTi_meas : ∀ i : Fin d, AEStronglyMeasurable (fun ω ↦ adaGradCoordAccum b₀ g T i ω) P :=
    fun i ↦
      ((stronglyMeasurable_adaGradCoordAccum hg_meas T i).mono (ℱ.le T)).aestronglyMeasurable
  have hbTi_int : ∀ i : Fin d, Integrable (fun ω ↦ adaGradCoordAccum b₀ g T i ω) P := fun i ↦
    ((memLp_two_iff_integrable_sq_norm (hbTi_meas i)).mpr (hbTi_norm_sq i)).integrable one_le_two
  have hS_le_exp : S ≤ ∑ i : Fin d, Γ i * ∫ ω, adaGradCoordAccum b₀ g T i ω ∂P := by
    have hconv_le : ∀ t ∈ Finset.range T,
        ∫ ω, f (x t ω) - f xStar ∂P ≤ ∫ ω, ⟪g t ω, x t ω - xStar⟫ ∂P := by
      intro t ht
      have hΔ_int := integral_sub_le_half_mul_sq hsmooth hmin (hx_ae t) (hx_norm_bdd t)
      have hgrz_int : Integrable (fun ω ↦ ⟪gradF (x t ω), x t ω - xStar⟫) P := by
        have hdom : Integrable (fun ω ↦ R * ‖gradF (x t ω)‖) P :=
          (hunb.2.1 t).norm.const_mul R
        refine hdom.mono'
          ((hunb.2.1 t).aestronglyMeasurable.inner ((hx_ae t).sub aestronglyMeasurable_const)) ?_
        filter_upwards [hx_norm_bdd t] with ω hω
        rw [Real.norm_eq_abs]
        calc |⟪gradF (x t ω), x t ω - xStar⟫| ≤ ‖gradF (x t ω)‖ * ‖x t ω - xStar‖ :=
              abs_real_inner_le_norm _ _
          _ ≤ ‖gradF (x t ω)‖ * R := mul_le_mul_of_nonneg_left hω (norm_nonneg _)
          _ = R * ‖gradF (x t ω)‖ := mul_comm _ _
      have hmono := integral_mono hΔ_int hgrz_int fun ω ↦ by
        have hsup := hconv.add_inner_le_of_hasFDerivAt (hsmooth.hasFDerivAt (x t ω)) xStar
        rw [show xStar - x t ω = -(x t ω - xStar) by abel, inner_neg_right] at hsup
        linarith
      rw [← integral_inner_oracle_eq_grad hsmooth hmin hunb habc.2.2.2.1 hx_meas hx_norm_bdd t]
        at hmono
      exact hmono
    have hsum_le : S ≤ ∫ ω, ∑ t ∈ Finset.range T, ⟪g t ω, x t ω - xStar⟫ ∂P := by
      rw [integral_finsetSum (Finset.range T) hterm_int]
      exact Finset.sum_le_sum hconv_le
    have hrhs_int : Integrable (fun ω ↦ ∑ i : Fin d, Γ i * adaGradCoordAccum b₀ g T i ω) P :=
      integrable_finsetSum (Finset.univ : Finset (Fin d)) fun i _ ↦ (hbTi_int i).const_mul (Γ i)
    have hint_path := integral_mono_ae (integrable_finsetSum (Finset.range T) hterm_int)
      hrhs_int hpath
    rw [integral_finsetSum (Finset.univ : Finset (Fin d)) fun i _ ↦ (hbTi_int i).const_mul (Γ i)]
      at hint_path
    simp_rw [integral_const_mul] at hint_path
    exact hsum_le.trans hint_path
  have hS_self : S ≤ Λ * Real.sqrt (β₀ ^ 2 + C * T + Q * S) := by
    have hterm_cs : S ≤ ∑ i : Fin d,
        Γ i * Real.sqrt ((b₀ i) ^ 2 + ∑ t ∈ Finset.range T, ∫ ω, (g t ω i) ^ 2 ∂P) := by
      refine hS_le_exp.trans (Finset.sum_le_sum fun i _ ↦ ?_)
      have hj := integral_le_sqrt_integral_sq (hbTi_meas i) (hbTi_sq_int i)
      have hsq_eq : ∫ ω, adaGradCoordAccum b₀ g T i ω ^ 2 ∂P =
          (b₀ i) ^ 2 + ∑ t ∈ Finset.range T, ∫ ω, (g t ω i) ^ 2 ∂P := by
        have heq : (fun ω ↦ adaGradCoordAccum b₀ g T i ω ^ 2) =
            fun ω ↦ (b₀ i) ^ 2 + ∑ t ∈ Finset.range T, (g t ω i) ^ 2 := by
          ext ω
          rw [adaGradCoordAccum_sq, adaGradCoordAccumSq_def]
        rw [heq, integral_add (integrable_const _)
            (integrable_finsetSum (Finset.range T) fun t _ ↦ hgi_sq_int t i),
          integral_const, probReal_univ, one_smul,
          integral_finsetSum (Finset.range T) fun t _ ↦ hgi_sq_int t i]
      rw [hsq_eq] at hj
      exact mul_le_mul_of_nonneg_left hj (by dsimp [Γ]; positivity)
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin d)) Γ
      (fun i ↦ Real.sqrt ((b₀ i) ^ 2 + ∑ t ∈ Finset.range T, ∫ ω, (g t ω i) ^ 2 ∂P))
    have hsum_sq_eq :
        ∑ i : Fin d, (Real.sqrt ((b₀ i) ^ 2 + ∑ t ∈ Finset.range T, ∫ ω, (g t ω i) ^ 2 ∂P)) ^ 2 =
          β₀ ^ 2 + ∑ t ∈ Finset.range T, ∫ ω, ‖g t ω‖ ^ 2 ∂P := by
      have hsq_i : ∀ i : Fin d,
          (Real.sqrt ((b₀ i) ^ 2 + ∑ t ∈ Finset.range T, ∫ ω, (g t ω i) ^ 2 ∂P)) ^ 2 =
            (b₀ i) ^ 2 + ∑ t ∈ Finset.range T, ∫ ω, (g t ω i) ^ 2 ∂P := fun i ↦
        Real.sq_sqrt (add_nonneg (sq_nonneg _) (Finset.sum_nonneg fun t _ ↦
          integral_nonneg fun ω ↦ sq_nonneg _))
      simp_rw [hsq_i, Finset.sum_add_distrib, ← hβ₀_sq]
      congr 1
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      rw [← integral_finsetSum (Finset.univ : Finset (Fin d)) fun i _ ↦ hgi_sq_int t i]
      refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
      dsimp only
      rw [PiLp.norm_sq_eq_of_L2]
      simp [Real.norm_eq_abs, sq_abs]
    rw [hsum_sq_eq, ← hΛ_sq] at hcs
    have hsum_nn : 0 ≤ ∑ i : Fin d,
        Γ i * Real.sqrt ((b₀ i) ^ 2 + ∑ t ∈ Finset.range T, ∫ ω, (g t ω i) ^ 2 ∂P) :=
      Finset.sum_nonneg fun i _ ↦ mul_nonneg (by dsimp [Γ]; positivity) (Real.sqrt_nonneg _)
    have hcs_sqrt : ∑ i : Fin d,
        Γ i * Real.sqrt ((b₀ i) ^ 2 + ∑ t ∈ Finset.range T, ∫ ω, (g t ω i) ^ 2 ∂P) ≤
        Λ * Real.sqrt (β₀ ^ 2 + ∑ t ∈ Finset.range T, ∫ ω, ‖g t ω‖ ^ 2 ∂P) := by
      rw [← Real.sqrt_sq hsum_nn, ← Real.sqrt_sq hΛ_nn, ← Real.sqrt_mul (sq_nonneg Λ)]
      exact Real.sqrt_le_sqrt hcs
    have habc_sum := sum_integral_norm_sq_le_abc hsmooth hmin habc hx_meas hx_norm_bdd T
    have hrad : β₀ ^ 2 + ∑ t ∈ Finset.range T, ∫ ω, ‖g t ω‖ ^ 2 ∂P ≤ β₀ ^ 2 + C * T + Q * S := by
      linarith
    exact hterm_cs.trans (hcs_sqrt.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hrad) hΛ_nn))
  have hS_quad := quadratic_sqrt_solve hS_nn hΛ_nn (by positivity) hQ_nn hS_self
  have havg := integral_avgIter_sub_le_avg_sum hconv hsmooth hmin hx_ae hx_norm_bdd hT
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have hdiv : S / T ≤ (Λ ^ 2 * Q + Real.sqrt (Λ ^ 4 * Q ^ 2 + 4 * Λ ^ 2 * (β₀ ^ 2 + C * T))) /
      (2 * T) := by
    have hdiv' : S / T ≤
        ((Λ ^ 2 * Q + Real.sqrt (Λ ^ 4 * Q ^ 2 + 4 * Λ ^ 2 * (β₀ ^ 2 + C * T))) / 2) / T :=
      div_le_div_of_nonneg_right (by simpa [add_assoc, add_comm, add_left_comm] using hS_quad)
        hT_pos.le
    simpa [div_div, mul_comm (2 : ℝ) (T : ℝ)] using hdiv'
  have hΛ_pow4 : Λ ^ 4 = (∑ i : Fin d, (Γ i) ^ 2) ^ 2 := by
    rw [show Λ ^ 4 = (Λ ^ 2) ^ 2 by ring, hΛ_sq]
  rw [hΛ_sq, hΛ_pow4, hβ₀_sq] at hdiv
  exact havg.trans hdiv

/-- Main noise-adaptive expected average-iterate upper bound for coordinate-wise AdaGrad on
`EuclideanSpace ℝ (Fin d)` under the ABC condition (`(Λ ^ 2 * Q + Λ * β₀) / T + Λ * √(C / T)`). -/
theorem adaGradCoord_abc_upper_bound {Ω : Type*} {mΩ : MeasurableSpace Ω} {d : ℕ}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ}
    {L A B C η : ℝ} {b₀ D : Fin d → ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {gradF : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {xStar x₁ : EuclideanSpace ℝ (Fin d)} {g : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    (hL : 0 < L) (hconv : ConvexOn ℝ Set.univ f) (hsmooth : TauCeti.HasLipschitzGrad L f gradF)
    (hmin : IsMinOn f Set.univ xStar) (hb₀ : ∀ i, 0 < b₀ i) (hη : 0 < η) (hD : ∀ i, 0 ≤ D i)
    (hg_meas : ∀ t, StronglyMeasurable[ℱ (t + 1)] (g t))
    (hunb : IsUnbiasedOracle P ℱ gradF (adaGradCoordIter η b₀ x₁ g) g)
    (habc : HasABCNoise P ℱ A B C f gradF xStar (adaGradCoordIter η b₀ x₁ g) g)
    (hbdd : ∀ t (i : Fin d), ∀ᵐ ω ∂P, |adaGradCoordIter η b₀ x₁ g t ω i - xStar i| ≤ D i)
    {T : ℕ} (hT : 1 ≤ T) :
    ∫ ω, f (avgIter (adaGradCoordIter η b₀ x₁ g) T ω) - f xStar ∂P ≤
      ((Real.sqrt (∑ i : Fin d, ((D i) ^ 2 / (2 * η) + η) ^ 2)) ^ 2 * (A + 2 * L * B) +
        Real.sqrt (∑ i : Fin d, ((D i) ^ 2 / (2 * η) + η) ^ 2) *
          Real.sqrt (∑ i : Fin d, (b₀ i) ^ 2)) / T +
        Real.sqrt (∑ i : Fin d, ((D i) ^ 2 / (2 * η) + η) ^ 2) * Real.sqrt (C / T) := by
  have hroot :=
    adaGradCoord_abc_root_bound hL hconv hsmooth hmin hb₀ hη hD hg_meas hunb habc hbdd hT
  let Λ : ℝ := Real.sqrt (∑ i : Fin d, ((D i) ^ 2 / (2 * η) + η) ^ 2)
  let β₀ : ℝ := Real.sqrt (∑ i : Fin d, (b₀ i) ^ 2)
  have hΛ_sq : Λ ^ 2 = ∑ i : Fin d, ((D i) ^ 2 / (2 * η) + η) ^ 2 :=
    Real.sq_sqrt (Finset.sum_nonneg fun i _ ↦ sq_nonneg _)
  have hβ₀_sq : β₀ ^ 2 = ∑ i : Fin d, (b₀ i) ^ 2 :=
    Real.sq_sqrt (Finset.sum_nonneg fun i _ ↦ sq_nonneg _)
  have hΛ_pow4 : Λ ^ 4 = (Λ ^ 2) ^ 2 := by ring
  rw [← hΛ_sq, ← hβ₀_sq] at hroot
  rw [← hΛ_pow4] at hroot
  rcases habc with ⟨hA, hB, hC, _⟩
  exact hroot.trans (sqrt_root_linear_le (Real.sqrt_nonneg _) (by positivity)
    (Real.sqrt_nonneg _) hC hT)

/-- `O(1 / T)` specialization of `adaGradCoord_abc_upper_bound` when `C = 0`. -/
theorem adaGradCoord_abc_zero_residual_bound {Ω : Type*} {mΩ : MeasurableSpace Ω} {d : ℕ}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ}
    {L A B η : ℝ} {b₀ D : Fin d → ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {gradF : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {xStar x₁ : EuclideanSpace ℝ (Fin d)} {g : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    (hL : 0 < L) (hconv : ConvexOn ℝ Set.univ f) (hsmooth : TauCeti.HasLipschitzGrad L f gradF)
    (hmin : IsMinOn f Set.univ xStar) (hb₀ : ∀ i, 0 < b₀ i) (hη : 0 < η) (hD : ∀ i, 0 ≤ D i)
    (hg_meas : ∀ t, StronglyMeasurable[ℱ (t + 1)] (g t))
    (hunb : IsUnbiasedOracle P ℱ gradF (adaGradCoordIter η b₀ x₁ g) g)
    (habc : HasABCNoise P ℱ A B 0 f gradF xStar (adaGradCoordIter η b₀ x₁ g) g)
    (hbdd : ∀ t (i : Fin d), ∀ᵐ ω ∂P, |adaGradCoordIter η b₀ x₁ g t ω i - xStar i| ≤ D i)
    {T : ℕ} (hT : 1 ≤ T) :
    ∫ ω, f (avgIter (adaGradCoordIter η b₀ x₁ g) T ω) - f xStar ∂P ≤
      ((Real.sqrt (∑ i : Fin d, ((D i) ^ 2 / (2 * η) + η) ^ 2)) ^ 2 * (A + 2 * L * B) +
        Real.sqrt (∑ i : Fin d, ((D i) ^ 2 / (2 * η) + η) ^ 2) *
          Real.sqrt (∑ i : Fin d, (b₀ i) ^ 2)) / T := by
  have h := adaGradCoord_abc_upper_bound hL hconv hsmooth hmin hb₀ hη hD hg_meas hunb habc hbdd hT
  simpa using h

/-- Bounded-variance specialization of `adaGradCoord_abc_upper_bound` (`(A, B, C) = (0, 1, σ²)`). -/
theorem adaGradCoord_bounded_variance_upper_bound {Ω : Type*} {mΩ : MeasurableSpace Ω} {d : ℕ}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ}
    {L σ η : ℝ} {b₀ D : Fin d → ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {gradF : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {xStar x₁ : EuclideanSpace ℝ (Fin d)} {g : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    (hL : 0 < L) (hconv : ConvexOn ℝ Set.univ f) (hsmooth : TauCeti.HasLipschitzGrad L f gradF)
    (hmin : IsMinOn f Set.univ xStar) (hb₀ : ∀ i, 0 < b₀ i) (hη : 0 < η) (hD : ∀ i, 0 ≤ D i)
    (hg_meas : ∀ t, StronglyMeasurable[ℱ (t + 1)] (g t))
    (hunb : IsUnbiasedOracle P ℱ gradF (adaGradCoordIter η b₀ x₁ g) g)
    (hbv : HasBoundedVarianceNoise P ℱ σ gradF (adaGradCoordIter η b₀ x₁ g) g)
    (hbdd : ∀ t (i : Fin d), ∀ᵐ ω ∂P, |adaGradCoordIter η b₀ x₁ g t ω i - xStar i| ≤ D i)
    {T : ℕ} (hT : 1 ≤ T) :
    ∫ ω, f (avgIter (adaGradCoordIter η b₀ x₁ g) T ω) - f xStar ∂P ≤
      (2 * L * (Real.sqrt (∑ i : Fin d, ((D i) ^ 2 / (2 * η) + η) ^ 2)) ^ 2 +
        Real.sqrt (∑ i : Fin d, ((D i) ^ 2 / (2 * η) + η) ^ 2) *
          Real.sqrt (∑ i : Fin d, (b₀ i) ^ 2)) / T +
        Real.sqrt (∑ i : Fin d, ((D i) ^ 2 / (2 * η) + η) ^ 2) * σ / Real.sqrt T := by
  let x := adaGradCoordIter η b₀ x₁ g
  let R : ℝ := Real.sqrt (∑ i : Fin d, (D i) ^ 2)
  have hx_meas : ∀ t, StronglyMeasurable[ℱ t] (x t) :=
    fun t ↦ stronglyMeasurable_adaGradCoordIter hg_meas t
  have hx_norm_bdd : ∀ t, ∀ᵐ ω ∂P, ‖x t ω - xStar‖ ≤ R := fun t ↦ by
    have hae : ∀ᵐ ω ∂P, ∀ i : Fin d, |x t ω i - xStar i| ≤ D i :=
      ae_all_iff.mpr fun i ↦ hbdd t i
    filter_upwards [hae] with ω hω
    exact norm_sub_le_of_coord_abs_le hω
  have hgrad_meas : ∀ t, StronglyMeasurable[ℱ t] (fun ω ↦ gradF (x t ω)) :=
    fun t ↦ hsmooth.continuous_grad.comp_stronglyMeasurable (hx_meas t)
  have hgrad_L2 : ∀ t, MemLp (fun ω ↦ gradF (x t ω)) 2 P :=
    fun t ↦ integrable_grad_of_bdd hsmooth hmin ((hx_meas t).mono (ℱ.le t)).aestronglyMeasurable
      (hx_norm_bdd t)
  have habc := hasABCNoise_of_hasBoundedVarianceNoise (f := f) (xStar := xStar)
    hunb hbv hgrad_meas hgrad_L2
  have h := adaGradCoord_abc_upper_bound hL hconv hsmooth hmin hb₀ hη hD hg_meas hunb habc hbdd hT
  have hsq : Real.sqrt (σ ^ 2 / T) = σ / Real.sqrt T := by
    rw [Real.sqrt_div (sq_nonneg σ), Real.sqrt_sq hbv.1]
  rw [hsq] at h
  rw [show (0 : ℝ) + 2 * L * 1 = 2 * L by ring,
    mul_comm ((Real.sqrt (∑ i : Fin d, ((D i) ^ 2 / (2 * η) + η) ^ 2)) ^ 2) (2 * L),
    mul_div_assoc'] at h
  exact h

/-- For a uniform coordinate initialization `b₀ i = b₀` (`0 ≤ b₀`), the combined initialization
constant `β₀ = √(∑ i : Fin d, b₀ ^ 2)` equals `√d * b₀`. -/
theorem coordInitNorm_const (d : ℕ) {b₀ : ℝ} (hb₀ : 0 ≤ b₀) :
    Real.sqrt (∑ _ : Fin d, b₀ ^ 2) = Real.sqrt d * b₀ := by
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Real.sqrt_mul (Nat.cast_nonneg d), Real.sqrt_sq hb₀]

end AdaGradCoord

/-! ### Non-degenerate 2D intended-domain witness -/

section Witness2D

private def witness2DObj (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (1 / 2 : ℝ) * (x 0 ^ 2 + 2 * x 1 ^ 2)

private def witness2DGrad (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![x 0, 2 * x 1]

private lemma hasLipschitzGrad_witness2DObj :
    TauCeti.HasLipschitzGrad 2 witness2DObj witness2DGrad := by
  refine ⟨by norm_num, fun x ↦ ?_, fun x y ↦ ?_⟩
  · rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
    intro c hc
    filter_upwards [Metric.ball_mem_nhds (0 : EuclideanSpace ℝ (Fin 2)) hc] with h hh
    rw [mem_ball_zero_iff] at hh
    have hdiff : witness2DObj (x + h) - witness2DObj x -
        (innerSL ℝ (witness2DGrad x)) h = (1 / 2 : ℝ) * (h 0 ^ 2 + 2 * h 1 ^ 2) := by
      rw [innerSL_apply_apply, PiLp.inner_apply, Fin.sum_univ_two]
      simp only [witness2DObj, witness2DGrad, PiLp.add_apply, RCLike.inner_apply, conj_trivial,
        WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one]
      ring
    rw [hdiff, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have hnorm_sq : ‖h‖ ^ 2 = h 0 ^ 2 + h 1 ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
      simp [Real.norm_eq_abs, sq_abs]
    have hle : (1 / 2 : ℝ) * (h 0 ^ 2 + 2 * h 1 ^ 2) ≤ ‖h‖ ^ 2 := by linarith [sq_nonneg (h 0)]
    calc (1 / 2 : ℝ) * (h 0 ^ 2 + 2 * h 1 ^ 2)
        ≤ ‖h‖ * ‖h‖ := by nlinarith [hnorm_sq]
      _ ≤ c * ‖h‖ := mul_le_mul_of_nonneg_right hh.le (norm_nonneg h)
  · rw [← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_sq (mul_nonneg zero_le_two (norm_nonneg _))]
    refine Real.sqrt_le_sqrt ?_
    rw [mul_pow, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
    simp [witness2DGrad, Fin.sum_univ_two]
    nlinarith [sq_nonneg (x.ofLp 0 - y.ofLp 0), sq_nonneg (x.ofLp 1 - y.ofLp 1)]

private lemma convexOn_witness2DObj : ConvexOn ℝ Set.univ witness2DObj := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [witness2DObj, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  have h0 : 0 ≤ a * b * (x.ofLp 0 - y.ofLp 0) ^ 2 := by positivity
  have h1 : 0 ≤ a * b * (x.ofLp 1 - y.ofLp 1) ^ 2 := by positivity
  have hid0 : (a * x.ofLp 0 + b * y.ofLp 0) ^ 2 =
      a * x.ofLp 0 ^ 2 + b * y.ofLp 0 ^ 2 - a * b * (x.ofLp 0 - y.ofLp 0) ^ 2 := by
    have : (a + b) * (a * x.ofLp 0 ^ 2 + b * y.ofLp 0 ^ 2) - (a * x.ofLp 0 + b * y.ofLp 0) ^ 2 =
        a * b * (x.ofLp 0 - y.ofLp 0) ^ 2 := by ring
    rw [hab, one_mul] at this
    linarith
  have hid1 : (a * x.ofLp 1 + b * y.ofLp 1) ^ 2 =
      a * x.ofLp 1 ^ 2 + b * y.ofLp 1 ^ 2 - a * b * (x.ofLp 1 - y.ofLp 1) ^ 2 := by
    have : (a + b) * (a * x.ofLp 1 ^ 2 + b * y.ofLp 1 ^ 2) - (a * x.ofLp 1 + b * y.ofLp 1) ^ 2 =
        a * b * (x.ofLp 1 - y.ofLp 1) ^ 2 := by ring
    rw [hab, one_mul] at this
    linarith
  linarith

private lemma isMinOn_witness2DObj : IsMinOn witness2DObj Set.univ 0 := fun x _ ↦ by
  simp only [witness2DObj, PiLp.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, mul_zero, add_zero]
  exact mul_nonneg (by positivity) (add_nonneg (sq_nonneg _) (mul_nonneg zero_le_two (sq_nonneg _)))

private def witness2DMes : Measure Bool :=
  (2⁻¹ : ℝ≥0∞) • Measure.dirac true + (2⁻¹ : ℝ≥0∞) • Measure.dirac false

private lemma isProb_witness2DMes : IsProbabilityMeasure witness2DMes where
  measure_univ := by
    simp only [witness2DMes, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
      Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, smul_eq_mul,
      mul_one]
    exact ENNReal.inv_two_add_inv_two

private def witness2DX₁ : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![1, 1]

private def witness2DV : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![1 / 2, 1 / 2]

private def witness2DFirstG (b : Bool) : EuclideanSpace ℝ (Fin 2) :=
  if b then witness2DGrad witness2DX₁ + witness2DV else witness2DGrad witness2DX₁ - witness2DV

private lemma witness2D_first_step_bdd {b0 b1 : ℝ} (hb0 : 2 ≤ b0) (hb1 : 2 ≤ b1) (b : Bool) :
    |1 - (1 / b0) * witness2DFirstG b 0| ≤ 1 ∧
      |1 - (1 / b1) * witness2DFirstG b 1| ≤ 5 / 4 := by
  have hb0_pos : 0 < b0 := by linarith
  have hb1_pos : 0 < b1 := by linarith
  have hinv0 : 1 / b0 ≤ 1 / 2 := (one_div_le_one_div hb0_pos (by norm_num)).mpr hb0
  have hinv1 : 1 / b1 ≤ 1 / 2 := (one_div_le_one_div hb1_pos (by norm_num)).mpr hb1
  have hinv0_nn : 0 ≤ 1 / b0 := by positivity
  have hinv1_nn : 0 ≤ 1 / b1 := by positivity
  cases b <;>
    simp only [witness2DFirstG, witness2DGrad, witness2DX₁, witness2DV, ↓reduceIte,
      Bool.false_eq_true, PiLp.add_apply, PiLp.sub_apply, WithLp.ofLp_toLp,
      Matrix.cons_val_zero, Matrix.cons_val_one] <;>
    constructor <;> rw [abs_le] <;> constructor <;> nlinarith

private lemma witness2D_contract_bdd {x0 x1 b0 b1 : ℝ} (hx0 : |x0| ≤ 1) (hx1 : |x1| ≤ 5 / 4)
    (hb0 : 2 ≤ b0) (hb1 : 2 ≤ b1) :
    |(1 - 1 / b0) * x0| ≤ 1 ∧ |(1 - 2 / b1) * x1| ≤ 5 / 4 := by
  have hb0_pos : 0 < b0 := by linarith
  have hb1_pos : 0 < b1 := by linarith
  have h1 : 1 / b0 ≤ 1 / 2 := (one_div_le_one_div hb0_pos (by norm_num)).mpr hb0
  have h2 : 2 / b1 ≤ 1 := (div_le_one hb1_pos).mpr hb1
  have hc0_nn : 0 ≤ 1 - 1 / b0 := by linarith
  have hc0_le : 1 - 1 / b0 ≤ 1 := by linarith [show 0 ≤ 1 / b0 by positivity]
  have hc1_nn : 0 ≤ 1 - 2 / b1 := by linarith
  have hc1_le : 1 - 2 / b1 ≤ 1 := by linarith [show 0 ≤ 2 / b1 by positivity]
  constructor
  · rw [abs_mul, abs_of_nonneg hc0_nn]
    exact (mul_le_mul hc0_le hx0 (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
  · rw [abs_mul, abs_of_nonneg hc1_nn]
    exact (mul_le_mul hc1_le hx1 (abs_nonneg _) zero_le_one).trans_eq (one_mul _)

private def witness2DStateN : ℕ → Bool → EuclideanSpace ℝ (Fin 2) × ℝ
  | 0, _ => (witness2DX₁, 4)
  | t + 1, b =>
    let st := witness2DStateN t b
    let g := if t = 0 then witness2DFirstG b else witness2DGrad st.1
    let bSq := st.2 + ‖g‖ ^ 2
    (st.1 - (1 / Real.sqrt bSq) • g, bSq)

private def witness2DOracleN (t : ℕ) (b : Bool) : EuclideanSpace ℝ (Fin 2) :=
  if t = 0 then witness2DFirstG b else witness2DGrad (witness2DStateN t b).1

private lemma witness2DStateN_eq (t : ℕ) (b : Bool) :
    adaGradNormIter 1 2 witness2DX₁ witness2DOracleN t b = (witness2DStateN t b).1 ∧
      adaGradNormAccumSq 2 witness2DOracleN t b = (witness2DStateN t b).2 := by
  induction t with
  | zero =>
    refine ⟨rfl, ?_⟩
    rw [adaGradNormAccumSq_zero]
    norm_num [witness2DStateN]
  | succ k ih =>
    rcases ih with ⟨ihx, ihb⟩
    have hg : (if k = 0 then witness2DFirstG b else witness2DGrad (witness2DStateN k b).1) =
        witness2DOracleN k b := by
      cases k <;> rfl
    have haccum : adaGradNormAccumSq 2 witness2DOracleN (k + 1) b =
        (witness2DStateN (k + 1) b).2 := by
      rw [adaGradNormAccumSq_succ, ihb]
      simp only [witness2DStateN, hg]
    refine ⟨?_, haccum⟩
    rw [adaGradNormIter_succ, adaGradNormAccum_def, haccum, ihx]
    simp only [witness2DStateN, hg]

private lemma witness2DStateN_bSq_ge (t : ℕ) (b : Bool) : 4 ≤ (witness2DStateN t b).2 := by
  rw [← (witness2DStateN_eq t b).2, adaGradNormAccumSq_def]
  have hsum : 0 ≤ ∑ s ∈ Finset.range t, ‖witness2DOracleN s b‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  linarith

private lemma witness2DStateN_coord_bdd (t : ℕ) (b : Bool) :
    |(witness2DStateN t b).1 0| ≤ 1 ∧ |(witness2DStateN t b).1 1| ≤ 5 / 4 := by
  induction t with
  | zero =>
    simp [witness2DStateN, witness2DX₁]
    norm_num
  | succ k ih =>
    have hb_ge : (2 : ℝ) ≤ Real.sqrt (witness2DStateN (k + 1) b).2 := by
      rw [show (2 : ℝ) = Real.sqrt 4 by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]]
      exact Real.sqrt_le_sqrt (witness2DStateN_bSq_ge (k + 1) b)
    cases k with
    | zero =>
      simpa [witness2DStateN, witness2DX₁] using witness2D_first_step_bdd hb_ge hb_ge b
    | succ k' =>
      have hx0 : (witness2DStateN (k' + 2) b).1 0 =
          (1 - 1 / Real.sqrt (witness2DStateN (k' + 2) b).2) *
            (witness2DStateN (k' + 1) b).1 0 := by
        simp [witness2DStateN, witness2DGrad]; ring
      have hx1 : (witness2DStateN (k' + 2) b).1 1 =
          (1 - 2 / Real.sqrt (witness2DStateN (k' + 2) b).2) *
            (witness2DStateN (k' + 1) b).1 1 := by
        simp [witness2DStateN, witness2DGrad]; ring
      rw [hx0, hx1]
      exact witness2D_contract_bdd ih.1 ih.2 hb_ge hb_ge

private def witness2DStateC : ℕ → Bool → EuclideanSpace ℝ (Fin 2) × (Fin 2 → ℝ)
  | 0, _ => (witness2DX₁, fun _ ↦ 4)
  | t + 1, b =>
    let st := witness2DStateC t b
    let g := if t = 0 then witness2DFirstG b else witness2DGrad st.1
    let bSq : Fin 2 → ℝ := fun i ↦ st.2 i + (g i) ^ 2
    (WithLp.toLp 2 fun i ↦ st.1 i - (1 / Real.sqrt (bSq i)) * g i, bSq)

private def witness2DOracleC (t : ℕ) (b : Bool) : EuclideanSpace ℝ (Fin 2) :=
  if t = 0 then witness2DFirstG b else witness2DGrad (witness2DStateC t b).1

private lemma witness2DStateC_eq (t : ℕ) (b : Bool) :
    adaGradCoordIter 1 (fun _ ↦ 2) witness2DX₁ witness2DOracleC t b = (witness2DStateC t b).1 ∧
      (∀ i : Fin 2, adaGradCoordAccumSq (fun _ ↦ 2) witness2DOracleC t i b =
        (witness2DStateC t b).2 i) := by
  induction t with
  | zero =>
    refine ⟨rfl, fun i ↦ ?_⟩
    rw [adaGradCoordAccumSq_zero]
    norm_num [witness2DStateC]
  | succ k ih =>
    rcases ih with ⟨ihx, ihb⟩
    have hg : (if k = 0 then witness2DFirstG b else witness2DGrad (witness2DStateC k b).1) =
        witness2DOracleC k b := by
      cases k <;> rfl
    have haccum : ∀ i : Fin 2,
        adaGradCoordAccumSq (fun _ ↦ 2) witness2DOracleC (k + 1) i b =
          (witness2DStateC (k + 1) b).2 i := fun i ↦ by
      rw [adaGradCoordAccumSq_succ, ihb i]
      simp only [witness2DStateC, hg]
    refine ⟨?_, haccum⟩
    ext i
    rw [adaGradCoordIter_succ_apply, adaGradCoordAccum_def, haccum i, ihx]
    simp only [witness2DStateC, hg]

private lemma witness2DStateC_bSq_ge (t : ℕ) (b : Bool) (i : Fin 2) :
    4 ≤ (witness2DStateC t b).2 i := by
  rw [← (witness2DStateC_eq t b).2 i, adaGradCoordAccumSq_def]
  have hsum : 0 ≤ ∑ s ∈ Finset.range t, (witness2DOracleC s b i) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  linarith

private lemma witness2DStateC_coord_bdd (t : ℕ) (b : Bool) :
    |(witness2DStateC t b).1 0| ≤ 1 ∧ |(witness2DStateC t b).1 1| ≤ 5 / 4 := by
  induction t with
  | zero =>
    simp [witness2DStateC, witness2DX₁]
    norm_num
  | succ k ih =>
    have hb_ge : ∀ i : Fin 2, (2 : ℝ) ≤ Real.sqrt ((witness2DStateC (k + 1) b).2 i) := fun i ↦ by
      rw [show (2 : ℝ) = Real.sqrt 4 by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]]
      exact Real.sqrt_le_sqrt (witness2DStateC_bSq_ge (k + 1) b i)
    cases k with
    | zero =>
      simpa [witness2DStateC, witness2DX₁] using witness2D_first_step_bdd (hb_ge 0) (hb_ge 1) b
    | succ k' =>
      have hx0 : (witness2DStateC (k' + 2) b).1 0 =
          (1 - 1 / Real.sqrt ((witness2DStateC (k' + 2) b).2 0)) *
            (witness2DStateC (k' + 1) b).1 0 := by
        simp [witness2DStateC, witness2DGrad]; ring
      have hx1 : (witness2DStateC (k' + 2) b).1 1 =
          (1 - 2 / Real.sqrt ((witness2DStateC (k' + 2) b).2 1)) *
            (witness2DStateC (k' + 1) b).1 1 := by
        simp [witness2DStateC, witness2DGrad]; ring
      rw [hx0, hx1]
      exact witness2D_contract_bdd ih.1 ih.2 (hb_ge 0) (hb_ge 1)

private lemma witness2DMes_integral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (φ : Bool → E) :
    ∫ b, φ b ∂witness2DMes = (2⁻¹ : ℝ) • φ true + (2⁻¹ : ℝ) • φ false := by
  have hi1 : Integrable φ ((2⁻¹ : ℝ≥0∞) • Measure.dirac true) :=
    (integrable_dirac (by simp)).smul_measure (by simp)
  have hi2 : Integrable φ ((2⁻¹ : ℝ≥0∞) • Measure.dirac false) :=
    (integrable_dirac (by simp)).smul_measure (by simp)
  rw [witness2DMes, integral_add_measure hi1 hi2, integral_smul_measure, integral_smul_measure,
    integral_dirac, integral_dirac]
  simp [ENNReal.toReal_inv]

private lemma witness2D_unb_of_eq (ℱ : Filtration ℕ (inferInstance : MeasurableSpace Bool))
    (h0 : ℱ 0 = ⊥) (hsucc : ∀ k, ℱ (k + 1) = ⊤)
    (g : ℕ → Bool → EuclideanSpace ℝ (Fin 2)) (x : ℕ → Bool → EuclideanSpace ℝ (Fin 2))
    (hg0 : g 0 = witness2DFirstG) (hx0 : ∀ b, x 0 b = witness2DX₁)
    (hsucc_eq : ∀ k b, g (k + 1) b = witness2DGrad (x (k + 1) b)) :
    IsUnbiasedOracle witness2DMes ℱ witness2DGrad x g := by
  have hprob : IsProbabilityMeasure witness2DMes := isProb_witness2DMes
  refine ⟨fun _ ↦ Integrable.of_finite, fun _ ↦ Integrable.of_finite, fun t ↦ ?_⟩
  cases t with
  | zero =>
    have hce : witness2DMes[g 0 | ℱ 0] =ᵐ[witness2DMes] fun _ ↦ ∫ b, g 0 b ∂witness2DMes := by
      rw [h0]
      exact Eventually.of_forall (congrFun (condExp_bot (g 0)))
    have hint_eq : ∫ b, g 0 b ∂witness2DMes = witness2DGrad witness2DX₁ := by
      rw [witness2DMes_integral, hg0]
      ext i
      simp only [witness2DFirstG, ↓reduceIte, Bool.false_eq_true, PiLp.add_apply, PiLp.smul_apply,
        PiLp.sub_apply, smul_eq_mul]
      ring
    filter_upwards [hce] with b hb
    rw [hb, hint_eq, hx0 b]
  | succ k =>
    have heq : g (k + 1) = fun b ↦ witness2DGrad (x (k + 1) b) := funext (hsucc_eq k)
    have hsm : StronglyMeasurable[ℱ (k + 1)] (fun b ↦ witness2DGrad (x (k + 1) b)) := by
      rw [hsucc]
      exact StronglyMeasurable.of_discrete
    rw [heq, condExp_of_stronglyMeasurable (ℱ.le (k + 1)) hsm Integrable.of_finite]

private lemma witness2D_abc_of_eq (ℱ : Filtration ℕ (inferInstance : MeasurableSpace Bool))
    (h0 : ℱ 0 = ⊥) (hsucc : ∀ k, ℱ (k + 1) = ⊤)
    (g : ℕ → Bool → EuclideanSpace ℝ (Fin 2)) (x : ℕ → Bool → EuclideanSpace ℝ (Fin 2))
    (hg0 : g 0 = witness2DFirstG) (hx0 : ∀ b, x 0 b = witness2DX₁)
    (hsucc_eq : ∀ k b, g (k + 1) b = witness2DGrad (x (k + 1) b)) :
    HasABCNoise witness2DMes ℱ 0 1 1 witness2DObj witness2DGrad 0 x g := by
  have hprob : IsProbabilityMeasure witness2DMes := isProb_witness2DMes
  refine ⟨le_rfl, zero_le_one, zero_le_one, fun _ ↦ Integrable.of_finite, fun t ↦ ?_⟩
  cases t with
  | zero =>
    have hce : witness2DMes[fun b ↦ ‖g 0 b‖ ^ 2 | ℱ 0] =ᵐ[witness2DMes]
        fun _ ↦ ∫ b, ‖g 0 b‖ ^ 2 ∂witness2DMes := by
      rw [h0]
      exact Eventually.of_forall (congrFun (condExp_bot (fun b ↦ ‖g 0 b‖ ^ 2)))
    have hint_eq : ∫ b, ‖g 0 b‖ ^ 2 ∂witness2DMes = ‖witness2DGrad witness2DX₁‖ ^ 2 + 1 / 2 := by
      rw [witness2DMes_integral, hg0]
      simp only [witness2DFirstG, ↓reduceIte, Bool.false_eq_true, smul_eq_mul,
        norm_add_sq_real, norm_sub_sq_real]
      have hv : ‖witness2DV‖ ^ 2 = 1 / 2 := by
        rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
        simp [witness2DV]
        norm_num
      rw [hv]
      ring
    filter_upwards [hce] with b hb
    rw [hb, hint_eq, hx0 b]
    linarith
  | succ k =>
    have heq : (fun b ↦ ‖g (k + 1) b‖ ^ 2) = fun b ↦ ‖witness2DGrad (x (k + 1) b)‖ ^ 2 := by
      ext b; rw [hsucc_eq k b]
    have hsm : StronglyMeasurable[ℱ (k + 1)] (fun b ↦ ‖witness2DGrad (x (k + 1) b)‖ ^ 2) := by
      rw [hsucc]
      exact StronglyMeasurable.of_discrete
    rw [heq, condExp_of_stronglyMeasurable (ℱ.le (k + 1)) hsm Integrable.of_finite]
    refine Eventually.of_forall fun b ↦ ?_
    have hΔ : 0 ≤ witness2DObj (x (k + 1) b) - witness2DObj 0 :=
      sub_nonneg.mpr (isMinOn_witness2DObj (Set.mem_univ _))
    linarith

/-- Non-degenerate 2D intended-domain witness: on `EuclideanSpace ℝ (Fin 2)` with anisotropic
`2`-smooth strongly convex objective `(x₀² + 2 x₁²) / 2`, nontrivial stochastic first-step noise,
and parameters `b₀ = 2`, `η = 1`, all hypotheses of the noise-adaptive ABC upper bounds hold
simultaneously for both AdaGrad-Norm and coordinate-wise AdaGrad. -/
theorem exists_anisotropic_2d_upperBound_witness :
    ∃ (P : Measure Bool) (ℱ : Filtration ℕ (inferInstance : MeasurableSpace Bool))
      (f : EuclideanSpace ℝ (Fin 2) → ℝ)
      (gradF : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (gN gC : ℕ → Bool → EuclideanSpace ℝ (Fin 2)),
      IsProbabilityMeasure P ∧
      ConvexOn ℝ Set.univ f ∧
      TauCeti.HasLipschitzGrad 2 f gradF ∧
      IsMinOn f Set.univ 0 ∧
      (∀ t, StronglyMeasurable[ℱ (t + 1)] (gN t)) ∧
      (∀ t, StronglyMeasurable[ℱ (t + 1)] (gC t)) ∧
      IsUnbiasedOracle P ℱ gradF
        (adaGradNormIter 1 2 (WithLp.toLp 2 ![1, 1]) gN) gN ∧
      HasABCNoise P ℱ 0 1 1 f gradF 0
        (adaGradNormIter 1 2 (WithLp.toLp 2 ![1, 1]) gN) gN ∧
      (∀ t, ∀ᵐ ω ∂P, ‖adaGradNormIter 1 2 (WithLp.toLp 2 ![1, 1]) gN t ω - 0‖ ≤ 3) ∧
      IsUnbiasedOracle P ℱ gradF
        (adaGradCoordIter 1 (fun _ ↦ 2) (WithLp.toLp 2 ![1, 1]) gC) gC ∧
      HasABCNoise P ℱ 0 1 1 f gradF 0
        (adaGradCoordIter 1 (fun _ ↦ 2) (WithLp.toLp 2 ![1, 1]) gC) gC ∧
      (∀ t (i : Fin 2), ∀ᵐ ω ∂P,
        |adaGradCoordIter 1 (fun _ ↦ 2) (WithLp.toLp 2 ![1, 1]) gC t ω i - 0| ≤ 3) := by
  let ℱ : Filtration ℕ (inferInstance : MeasurableSpace Bool) :=
    { seq := fun | 0 => ⊥ | _ + 1 => ⊤
      mono' := fun i j hij ↦ by
        cases i with | zero => exact bot_le | succ _ => cases j <;> [omega; rfl]
      le' := fun _ _ _ ↦ trivial }
  have hN_succ : ∀ k b, witness2DOracleN (k + 1) b =
      witness2DGrad (adaGradNormIter 1 2 witness2DX₁ witness2DOracleN (k + 1) b) := fun k b ↦ by
    rw [(witness2DStateN_eq (k + 1) b).1]; rfl
  have hC_succ : ∀ k b, witness2DOracleC (k + 1) b = witness2DGrad
      (adaGradCoordIter 1 (fun _ ↦ 2) witness2DX₁ witness2DOracleC (k + 1) b) := fun k b ↦ by
    rw [(witness2DStateC_eq (k + 1) b).1]; rfl
  have hN_unb : IsUnbiasedOracle witness2DMes ℱ witness2DGrad
      (adaGradNormIter 1 2 witness2DX₁ witness2DOracleN) witness2DOracleN :=
    witness2D_unb_of_eq ℱ rfl (fun _ ↦ rfl) witness2DOracleN
      (adaGradNormIter 1 2 witness2DX₁ witness2DOracleN) rfl (fun _ ↦ rfl) hN_succ
  have hN_abc : HasABCNoise witness2DMes ℱ 0 1 1 witness2DObj witness2DGrad 0
      (adaGradNormIter 1 2 witness2DX₁ witness2DOracleN) witness2DOracleN :=
    witness2D_abc_of_eq ℱ rfl (fun _ ↦ rfl) witness2DOracleN
      (adaGradNormIter 1 2 witness2DX₁ witness2DOracleN) rfl (fun _ ↦ rfl) hN_succ
  have hC_unb : IsUnbiasedOracle witness2DMes ℱ witness2DGrad
      (adaGradCoordIter 1 (fun _ ↦ 2) witness2DX₁ witness2DOracleC) witness2DOracleC :=
    witness2D_unb_of_eq ℱ rfl (fun _ ↦ rfl) witness2DOracleC
      (adaGradCoordIter 1 (fun _ ↦ 2) witness2DX₁ witness2DOracleC) rfl (fun _ ↦ rfl) hC_succ
  have hC_abc : HasABCNoise witness2DMes ℱ 0 1 1 witness2DObj witness2DGrad 0
      (adaGradCoordIter 1 (fun _ ↦ 2) witness2DX₁ witness2DOracleC) witness2DOracleC :=
    witness2D_abc_of_eq ℱ rfl (fun _ ↦ rfl) witness2DOracleC
      (adaGradCoordIter 1 (fun _ ↦ 2) witness2DX₁ witness2DOracleC) rfl (fun _ ↦ rfl) hC_succ
  refine ⟨witness2DMes, ℱ, witness2DObj, witness2DGrad, witness2DOracleN, witness2DOracleC,
    isProb_witness2DMes, convexOn_witness2DObj, hasLipschitzGrad_witness2DObj, isMinOn_witness2DObj,
    fun _ ↦ StronglyMeasurable.of_discrete, fun _ ↦ StronglyMeasurable.of_discrete,
    hN_unb, hN_abc, ?_, hC_unb, hC_abc, ?_⟩
  · intro t
    refine Eventually.of_forall fun b ↦ ?_
    change ‖adaGradNormIter 1 2 witness2DX₁ witness2DOracleN t b - 0‖ ≤ 3
    rw [sub_zero, (witness2DStateN_eq t b).1]
    rcases witness2DStateN_coord_bdd t b with ⟨h0, h1⟩
    rw [← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3)]
    refine Real.sqrt_le_sqrt ?_
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
    have hs0 : ‖(witness2DStateN t b).1 0‖ ^ 2 ≤ 1 := by
      rw [Real.norm_eq_abs, sq_abs]
      nlinarith [sq_abs ((witness2DStateN t b).1 0), abs_nonneg ((witness2DStateN t b).1 0),
        pow_le_pow_left₀ (abs_nonneg _) h0 2]
    have hs1 : ‖(witness2DStateN t b).1 1‖ ^ 2 ≤ (5 / 4 : ℝ) ^ 2 := by
      rw [Real.norm_eq_abs, sq_abs]
      nlinarith [sq_abs ((witness2DStateN t b).1 1), abs_nonneg ((witness2DStateN t b).1 1),
        pow_le_pow_left₀ (abs_nonneg _) h1 2]
    linarith
  · intro t i
    refine Eventually.of_forall fun b ↦ ?_
    change |adaGradCoordIter 1 (fun _ ↦ 2) witness2DX₁ witness2DOracleC t b i - 0| ≤ 3
    rw [sub_zero, (witness2DStateC_eq t b).1]
    rcases witness2DStateC_coord_bdd t b with ⟨h0, h1⟩
    fin_cases i
    · exact h0.trans (by norm_num)
    · exact h1.trans (by norm_num)

end Witness2D

end Papers.arxiv_2609_32729

end
