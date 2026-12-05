module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ganzhao Yuan, "OptEMA: Adaptive Exponential
   Moving Average for Stochastic Optimization with Zero-Noise Optimality", arXiv:2603.09923,
   https://arxiv.org/abs/2603.09923. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_09923.OptEMAVBasic

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import TauCeti.Probability.Moments.Variance

/-!
# Convergence Rate Analysis for OptEMA-V

Explicit rate constants, expected logarithmic objective growth,
weighted true-gradient energy bridge, and unified
noise-adaptive convergence bounds for OptEMA-V with constant first-moment
parameter `α ∈ (0, 1]` in Ganzhao Yuan, *OptEMA: Adaptive Exponential Moving Average for
Stochastic Optimization with Zero-Noise Optimality* (`arXiv:2603.09923`).

## Main declarations

* **Rate constants**: `optEMAVCe`, `optEMAVCf`, `optEMAVCh`, `optEMAVCz` (`_def`, `_nonneg`).
* **Objective growth**: `ae_sum_Icc_optEMAVGamma_sq_mul_m_sq_le`,
  `sum_Icc_optEMAVGamma_residual_le`, `ae_sum_Icc_emaProd_optEMAVE_le`,
  `integral_f_sub_optEMAVX_le`.
* **Gradient-energy bridge**:
  `integral_optEMAV_weighted_grad_energy_le`, `integral_sqrt_sum_Icc_norm_grad_optEMAVX_le`.
* **Convergence rates**: `optEMAV_convergence_explicit`,
  `optEMAV_convergence_bigO`, `optEMAV_zero_noise_rate`, `optEMAV_random_output_convergence`.

## Source correspondence

* Section 4.2 and Appendices `\label{app:lemma:OptEMAV:G:bound}`, `\label{app:the:it:EMA:V}`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Finset MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace

namespace Papers.arxiv_2603_09923

/-! ### Explicit rate constants for OptEMA-V (`α ∈ (0, 1]`) -/

section RateConstants

/-- Explicit EMA-error constant `C_e` in `\label{lemma:OptEMAV:G:bound}`. -/
def optEMAVCe (L θ ε α gHat : ℝ) : ℝ :=
  (θ ^ 2 * L / ε ^ 2) / α + (1 + gHat) ^ 2 * ((2 * θ * (ε + gHat) * gHat ^ 2 / ε ^ 4) / α ^ 2)
/-- Definitional unfolding of `optEMAVCe`. -/
theorem optEMAVCe_def (L θ ε α gHat : ℝ) :
    optEMAVCe L θ ε α gHat =
      (θ ^ 2 * L / ε ^ 2) / α +
        (1 + gHat) ^ 2 * ((2 * θ * (ε + gHat) * gHat ^ 2 / ε ^ 4) / α ^ 2) := by rfl
/-- Nonnegativity of `optEMAVCe`. -/
theorem optEMAVCe_nonneg {L θ ε α gHat : ℝ} (hL : 0 ≤ L) (hθ : 0 ≤ θ) (hε : 0 ≤ ε)
    (hα : 0 ≤ α) (hgHat : 0 ≤ gHat) : 0 ≤ optEMAVCe L θ ε α gHat := by
  rw [optEMAVCe_def]; positivity

/-- Explicit objective-growth constant `C_f` in `\label{lemma:OptEMAV:G:bound}`. -/
def optEMAVCf (f₁ fStar L θ ε α gHat : ℝ) : ℝ :=
  (f₁ - fStar) + (θ * gHat ^ 2 / ε) / α +
    (L * θ ^ 2 / (2 * ε ^ 2) + optEMAVCe L θ ε α gHat) * Real.log (Real.exp 1 + gHat ^ 2)
/-- Definitional unfolding of `optEMAVCf`. -/
theorem optEMAVCf_def (f₁ fStar L θ ε α gHat : ℝ) :
    optEMAVCf f₁ fStar L θ ε α gHat =
      (f₁ - fStar) + (θ * gHat ^ 2 / ε) / α +
        (L * θ ^ 2 / (2 * ε ^ 2) + optEMAVCe L θ ε α gHat) *
          Real.log (Real.exp 1 + gHat ^ 2) := by rfl
/-- Nonnegativity of `optEMAVCf`. -/
theorem optEMAVCf_nonneg {f₁ fStar L θ ε α gHat : ℝ} (hf1 : fStar ≤ f₁) (hL : 0 ≤ L)
    (hθ : 0 ≤ θ) (hε : 0 ≤ ε) (hα : 0 ≤ α) (hgHat : 0 ≤ gHat) :
    0 ≤ optEMAVCf f₁ fStar L θ ε α gHat := by
  rw [optEMAVCf_def]
  have hfsub : 0 ≤ f₁ - fStar := sub_nonneg.mpr hf1
  have hce : 0 ≤ optEMAVCe L θ ε α gHat := optEMAVCe_nonneg hL hθ hε hα hgHat
  have hlog : 0 ≤ Real.log (Real.exp 1 + gHat ^ 2) :=
    zero_le_one.trans (one_le_log_exp_add (sq_nonneg gHat)).1
  positivity

/-- Explicit weighted-gradient-energy constant `C_h` in `\label{lemma:bound:sum:nabla}`. -/
def optEMAVCh (f₁ fStar L θ ε α gHat : ℝ) : ℝ :=
  (1 / ((θ / (2 * (ε + gHat))) * α)) *
    (optEMAVCe L θ ε α gHat + (f₁ - fStar) + L * θ ^ 2 / (2 * ε ^ 2) +
      (θ * gHat ^ 2 / ε) / α) * Real.log (Real.exp 1 + gHat ^ 2)
/-- Definitional unfolding of `optEMAVCh`. -/
theorem optEMAVCh_def (f₁ fStar L θ ε α gHat : ℝ) :
    optEMAVCh f₁ fStar L θ ε α gHat =
      (1 / ((θ / (2 * (ε + gHat))) * α)) *
        (optEMAVCe L θ ε α gHat + (f₁ - fStar) + L * θ ^ 2 / (2 * ε ^ 2) +
          (θ * gHat ^ 2 / ε) / α) * Real.log (Real.exp 1 + gHat ^ 2) := by rfl
/-- Nonnegativity of `optEMAVCh`. -/
theorem optEMAVCh_nonneg {f₁ fStar L θ ε α gHat : ℝ} (hf1 : fStar ≤ f₁) (hL : 0 ≤ L)
    (hθ : 0 ≤ θ) (hε : 0 ≤ ε) (hα : 0 ≤ α) (hgHat : 0 ≤ gHat) :
    0 ≤ optEMAVCh f₁ fStar L θ ε α gHat := by
  rw [optEMAVCh_def]
  have hfsub : 0 ≤ f₁ - fStar := sub_nonneg.mpr hf1
  have hce : 0 ≤ optEMAVCe L θ ε α gHat := optEMAVCe_nonneg hL hθ hε hα hgHat
  have hlog : 0 ≤ Real.log (Real.exp 1 + gHat ^ 2) :=
    zero_le_one.trans (one_le_log_exp_add (sq_nonneg gHat)).1
  positivity

/-- Explicit square-root rate constant `C_z := √C_h` in `\label{lemma:bound:sum:nabla}`. -/
def optEMAVCz (f₁ fStar L θ ε α gHat : ℝ) : ℝ := Real.sqrt (optEMAVCh f₁ fStar L θ ε α gHat)
/-- Definitional unfolding of `optEMAVCz`. -/
theorem optEMAVCz_def (f₁ fStar L θ ε α gHat : ℝ) :
    optEMAVCz f₁ fStar L θ ε α gHat = Real.sqrt (optEMAVCh f₁ fStar L θ ε α gHat) := by rfl
/-- Nonnegativity of `optEMAVCz`. -/
theorem optEMAVCz_nonneg (f₁ fStar L θ ε α gHat : ℝ) :
    0 ≤ optEMAVCz f₁ fStar L θ ε α gHat := Real.sqrt_nonneg _

end RateConstants

/-! ### Private scalar, Cauchy-Schwarz, measurability, and integrability helpers -/

section PrivateHelpers

private lemma sqrt_add_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Real.sqrt (a + b) ≤ Real.sqrt a + Real.sqrt b :=
  Real.sqrt_le_iff.mpr ⟨by positivity, by
    rw [add_sq, Real.sq_sqrt ha, Real.sq_sqrt hb]
    linarith [mul_nonneg (Real.sqrt_nonneg a) (Real.sqrt_nonneg b)]⟩

private lemma le_quad_of_le_mul_sqrt_add {z a b : ℝ} (hz : 0 ≤ z)
    (h : z ≤ a * Real.sqrt z + b) : z ≤ max (4 * a ^ 2) (2 * b) := by
  by_cases hcmp : a * Real.sqrt z ≤ b
  · exact (show z ≤ 2 * b by linarith).trans (le_max_right _ _)
  · refine le_trans ?_ (le_max_left _ _)
    by_cases hz0 : z = 0
    · subst hz0; positivity
    · have hsp : 0 < Real.sqrt z := Real.sqrt_pos.mpr (lt_of_le_of_ne hz (Ne.symm hz0))
      have hrt : Real.sqrt z ≤ 2 * a := (mul_le_mul_iff_left₀ hsp).mp (by
        simpa [Real.mul_self_sqrt hz, mul_assoc] using (show z ≤ 2 * a * Real.sqrt z by linarith))
      exact (Real.sq_sqrt hz).symm.trans_le
        ((pow_le_pow_left₀ (Real.sqrt_nonneg z) hrt 2).trans_eq (by ring))

private lemma sum_Icc_one_eq_add_Icc_two (f : ℕ → ℝ) {m : ℕ} (hm : 1 ≤ m) :
    ∑ j ∈ Icc 1 m, f j = f 1 + ∑ j ∈ Icc 2 m, f j := by
  induction m, hm using Nat.le_induction with
  | base => simp
  | succ k hk ih => rw [sum_Icc_succ_top (by omega), ih, sum_Icc_succ_top (by omega), add_assoc]

private lemma sum_Icc_telescope_sub (F : ℕ → ℝ) (K : ℕ) :
    ∑ s ∈ Icc 1 K, (F (s + 1) - F s) = F (K + 1) - F 1 := by
  induction K with
  | zero => simp
  | succ m ih => rw [sum_Icc_succ_top (Nat.succ_pos m), ih]; ring

private lemma integral_sqrt_mul_sqrt_le {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    {f g : Ω → ℝ} (hf_m : AEStronglyMeasurable f μ) (hg_m : AEStronglyMeasurable g μ)
    (hf_nn : ∀ᵐ ω ∂μ, 0 ≤ f ω) (hg_nn : ∀ᵐ ω ∂μ, 0 ≤ g ω)
    (hf_int : Integrable f μ) (hg_int : Integrable g μ) :
    ∫ ω, Real.sqrt (f ω) * Real.sqrt (g ω) ∂μ ≤
      Real.sqrt (∫ ω, f ω ∂μ) * Real.sqrt (∫ ω, g ω ∂μ) := by
  have hm : AEStronglyMeasurable (fun ω ↦ Real.sqrt (f ω) * Real.sqrt (g ω)) μ :=
    ((Real.continuous_sqrt.measurable.comp_aemeasurable hf_m.aemeasurable).mul
      (Real.continuous_sqrt.measurable.comp_aemeasurable hg_m.aemeasurable)).aestronglyMeasurable
  have hint : Integrable (fun ω ↦ Real.sqrt (f ω) * Real.sqrt (g ω)) μ := by
    refine ((hf_int.add hg_int).div_const 2).mono' hm ?_
    filter_upwards [hf_nn, hg_nn] with ω hfa hgb
    change ‖Real.sqrt (f ω) * Real.sqrt (g ω)‖ ≤ (f ω + g ω) / 2
    rw [Real.norm_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))]
    nlinarith [sq_nonneg (Real.sqrt (f ω) - Real.sqrt (g ω)), Real.sq_sqrt hfa, Real.sq_sqrt hgb]
  set A := ∫ ω, f ω ∂μ; set B := ∫ ω, g ω ∂μ
  have hAnn : 0 ≤ A := integral_nonneg_of_ae hf_nn
  have hBnn : 0 ≤ B := integral_nonneg_of_ae hg_nn
  by_cases hA0 : A = 0
  · have hz : (fun ω ↦ Real.sqrt (f ω) * Real.sqrt (g ω)) =ᵐ[μ] fun _ ↦ 0 :=
      ((integral_eq_zero_iff_of_nonneg_ae hf_nn hf_int).mp hA0).mono fun _ h ↦ by simp [h]
    rw [integral_congr_ae hz, integral_zero, hA0, Real.sqrt_zero, zero_mul]
  · by_cases hB0 : B = 0
    · have hz : (fun ω ↦ Real.sqrt (f ω) * Real.sqrt (g ω)) =ᵐ[μ] fun _ ↦ 0 :=
        ((integral_eq_zero_iff_of_nonneg_ae hg_nn hg_int).mp hB0).mono fun _ h ↦ by simp [h]
      rw [integral_congr_ae hz, integral_zero, hB0, Real.sqrt_zero, mul_zero]
    · have hAp : 0 < A := lt_of_le_of_ne hAnn (Ne.symm hA0)
      have hBp : 0 < B := lt_of_le_of_ne hBnn (Ne.symm hB0)
      have hden : 0 < Real.sqrt A * Real.sqrt B :=
        mul_pos (Real.sqrt_pos.mpr hAp) (Real.sqrt_pos.mpr hBp)
      have hpt : (fun ω ↦ Real.sqrt (f ω) * Real.sqrt (g ω)) ≤ᵐ[μ]
          fun ω ↦ (Real.sqrt A * Real.sqrt B / 2) * (f ω / A + g ω / B) := by
        filter_upwards [hf_nn, hg_nn] with ω hfa hgb
        have hsq := sq_nonneg (Real.sqrt (f ω / A) - Real.sqrt (g ω / B))
        have h1 : Real.sqrt (f ω / A) ^ 2 = f ω / A := Real.sq_sqrt (div_nonneg hfa hAp.le)
        have h2 : Real.sqrt (g ω / B) ^ 2 = g ω / B := Real.sq_sqrt (div_nonneg hgb hBp.le)
        have hm' : Real.sqrt (f ω / A) * Real.sqrt (g ω / B) =
            (Real.sqrt (f ω) * Real.sqrt (g ω)) / (Real.sqrt A * Real.sqrt B) := by
          rw [Real.sqrt_div hfa, Real.sqrt_div hgb]; ring
        have hle : Real.sqrt (f ω) * Real.sqrt (g ω) ≤
            (Real.sqrt A * Real.sqrt B) * ((f ω / A + g ω / B) / 2) := by
          rw [← div_le_iff₀' hden]; linarith
        linarith
      refine (integral_mono_ae hint (((hf_int.div_const A).add (hg_int.div_const B)).const_mul _)
        hpt).trans_eq ?_
      have hsum : ∫ ω, ((fun x ↦ f x / A) + fun x ↦ g x / B) ω ∂μ = A / A + B / B := by
        change ∫ ω, f ω / A + g ω / B ∂μ = _
        rw [integral_add (hf_int.div_const A) (hg_int.div_const B), integral_div, integral_div]
      rw [integral_const_mul, hsum, div_self hAp.ne', div_self hBp.ne']
      ring

private lemma optEMAV_meas {n : ℕ} {Ω Ξ : Type*} {mΩ : MeasurableSpace Ω} [MeasurableSpace Ξ]
    {μ : Measure Ω} {ℱ : Filtration ℕ mΩ} {D : Measure Ξ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {sg : EuclideanSpace ℝ (Fin n) → Ξ → EuclideanSpace ℝ (Fin n)} {σ : ℝ}
    (hσ : IsStochGradOracle f sg D σ) (x₁ : EuclideanSpace ℝ (Fin n)) {ξ : ℕ → Ω → Ξ}
    (hIID : IsAdaptedIIDNoise ξ ℱ μ D) (θ ε : ℝ) (αSeq : ℕ → ℝ) (τ : ℝ) (k : ℕ) :
    Measurable[ℱ k] (fun ω ↦ optEMAVX sg x₁ (fun j ↦ ξ j ω) θ ε αSeq τ k) ∧
      Measurable[ℱ k] (fun ω ↦ optEMAVM sg x₁ (fun j ↦ ξ j ω) θ ε αSeq τ k) ∧
      Measurable[ℱ k] (fun ω ↦ optEMAVG sg x₁ (fun j ↦ ξ j ω) θ ε αSeq τ k) ∧
      Measurable[ℱ k] (fun ω ↦ optEMAVGradEnergy sg x₁ (fun j ↦ ξ j ω) θ ε αSeq τ k) ∧
      Measurable[ℱ k] (fun ω ↦ optEMAVBeta sg x₁ (fun j ↦ ξ j ω) θ ε αSeq τ k) ∧
      Measurable[ℱ k] (fun ω ↦ optEMAVGamma sg x₁ (fun j ↦ ξ j ω) θ ε αSeq τ k) := by
  obtain ⟨hαm, hβm, hγm⟩ := optEMAV_measurable_rules αSeq
  have h := optEMA_measurable_all (isStochGradOracle_iff.mp hσ).2.1 x₁
    (isAdaptedIIDNoise_iff.mp hIID).1 θ ε τ (chooseAlpha := fun j _ ↦ αSeq j)
    (chooseBeta := fun _ r ↦ r) (chooseGamma := optEMAVGammaRule) hαm hβm hγm k
  simp_rw [optEMAVX_eq, optEMAVM_eq, optEMAVG_eq, optEMAVGradEnergy_eq, optEMAVBeta_eq,
    optEMAVGamma_eq]
  exact ⟨h.1, h.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.1⟩

private lemma integrable_of_meas_ae_norm_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {m : MeasurableSpace Ω} (hm : m ≤ mΩ)
    {φ : Ω → ℝ} (hφ : Measurable[m] φ) (C : ℝ) (hC : ∀ᵐ ω ∂μ, ‖φ ω‖ ≤ C) :
    Integrable φ μ :=
  (MemLp.of_bound (hφ.stronglyMeasurable.mono hm).aestronglyMeasurable C hC).integrable one_le_two

private lemma ae_forall_Icc_norm_optEMAVG_le {n : ℕ} {Ω Ξ : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} {sg : EuclideanSpace ℝ (Fin n) → Ξ → EuclideanSpace ℝ (Fin n)}
    {x₁ : EuclideanSpace ℝ (Fin n)} {ξ : ℕ → Ω → Ξ} {θ ε α τ gHat : ℝ}
    (hBG : HasBoundedStochGrad
      (fun t ω ↦ optEMAVG sg x₁ (fun j ↦ ξ j ω) θ ε (fun _ ↦ α) τ t) μ gHat) (T : ℕ) :
    ∀ᵐ ω ∂μ, ∀ i : ℕ, 1 ≤ i → i ≤ T →
      ‖optEMAVG sg x₁ (fun j ↦ ξ j ω) θ ε (fun _ ↦ α) τ i‖ ≤ gHat := by
  rw [ae_all_iff]; intro i
  by_cases hi : 1 ≤ i ∧ i ≤ T
  · exact ((hasBoundedStochGrad_iff.mp hBG).2 i hi.1).mono fun _ h _ _ ↦ h
  · exact ae_of_all _ fun _ h1 h2 ↦ (hi ⟨h1, h2⟩).elim

private lemma ae_optEMAVGradEnergy_le {n : ℕ} {Ω Ξ : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} {sg : EuclideanSpace ℝ (Fin n) → Ξ → EuclideanSpace ℝ (Fin n)}
    {x₁ : EuclideanSpace ℝ (Fin n)} {ξ : ℕ → Ω → Ξ} {θ ε α τ gHat : ℝ}
    (hBG : HasBoundedStochGrad
      (fun t ω ↦ optEMAVG sg x₁ (fun j ↦ ξ j ω) θ ε (fun _ ↦ α) τ t) μ gHat) (T : ℕ) :
    ∀ᵐ ω ∂μ, optEMAVGradEnergy sg x₁ (fun j ↦ ξ j ω) θ ε (fun _ ↦ α) τ T ≤
      (T : ℝ) * gHat ^ 2 := by
  filter_upwards [ae_forall_Icc_norm_optEMAVG_le hBG T] with ω hω
  rw [optEMAVGradEnergy_eq, optEMAGradEnergy_eq_gradEnergy, gradEnergy_def]
  simp_rw [← optEMAVG_eq]
  simpa [Nat.card_Icc, nsmul_eq_mul] using sum_le_sum fun i hi ↦ pow_le_pow_left₀ (norm_nonneg _)
    (hω i (mem_Icc.mp hi).1 (mem_Icc.mp hi).2) 2

private lemma ae_forall_Icc_norm_grad_optEMAVX_le {n : ℕ} {Ω Ξ : Type*} {mΩ : MeasurableSpace Ω}
    [MeasurableSpace Ξ] {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ}
    {D : Measure Ξ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {sg : EuclideanSpace ℝ (Fin n) → Ξ → EuclideanSpace ℝ (Fin n)} {σ gHat : ℝ}
    (hσ : IsStochGradOracle f sg D σ) (x₁ : EuclideanSpace ℝ (Fin n)) {ξ : ℕ → Ω → Ξ}
    (hIID : IsAdaptedIIDNoise ξ ℱ μ D) (θ ε α τ : ℝ)
    (hBG : HasBoundedStochGrad
      (fun t ω ↦ optEMAVG sg x₁ (fun j ↦ ξ j ω) θ ε (fun _ ↦ α) τ t) μ gHat) (T : ℕ) :
    ∀ᵐ ω ∂μ, ∀ t ∈ Icc 1 T,
      ‖gradient f (optEMAVX sg x₁ (fun j ↦ ξ j ω) θ ε (fun _ ↦ α) τ t)‖ ≤ gHat := by
  rw [ae_all_iff]; intro t
  by_cases ht : t ∈ Icc 1 T
  · exact (ae_norm_gradient_optEMAVX_le hσ x₁ hIID θ ε (fun _ ↦ α) τ hBG t).mono fun _ h _ ↦ h
  · exact ae_of_all _ fun _ h ↦ (ht h).elim

private lemma optEMAV_grad_sq_sum_meas_int {n : ℕ} {Ω Ξ : Type*} {mΩ : MeasurableSpace Ω}
    [MeasurableSpace Ξ] {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ}
    {D : Measure Ξ} {f : EuclideanSpace ℝ (Fin n) → ℝ} {L : ℝ}
    (hf : Optimization.IsLipschitzGrad L f)
    {sg : EuclideanSpace ℝ (Fin n) → Ξ → EuclideanSpace ℝ (Fin n)} {σ gHat : ℝ}
    (hσ : IsStochGradOracle f sg D σ) (x₁ : EuclideanSpace ℝ (Fin n)) {ξ : ℕ → Ω → Ξ}
    (hIID : IsAdaptedIIDNoise ξ ℱ μ D) (θ ε α τ : ℝ)
    (hBG : HasBoundedStochGrad
      (fun t ω ↦ optEMAVG sg x₁ (fun j ↦ ξ j ω) θ ε (fun _ ↦ α) τ t) μ gHat) (T : ℕ) :
    Measurable[ℱ T] (fun ω ↦ ∑ t ∈ Icc 1 T,
        ‖gradient f (optEMAVX sg x₁ (fun j ↦ ξ j ω) θ ε (fun _ ↦ α) τ t)‖ ^ 2) ∧
      Integrable (fun ω ↦ Real.sqrt (∑ t ∈ Icc 1 T,
        ‖gradient f (optEMAVX sg x₁ (fun j ↦ ξ j ω) θ ε (fun _ ↦ α) τ t)‖ ^ 2)) μ := by
  have hm : Measurable[ℱ T] (fun ω ↦ ∑ t ∈ Icc 1 T,
      ‖gradient f (optEMAVX sg x₁ (fun j ↦ ξ j ω) θ ε (fun _ ↦ α) τ t)‖ ^ 2) :=
    Finset.measurable_sum _ fun t ht ↦ ((continuous_norm.measurable.comp
      (hf.continuous_gradient.measurable.comp ((optEMAV_meas hσ x₁ hIID θ ε (fun _ ↦ α) τ t).1.mono
        (ℱ.mono (mem_Icc.mp ht).2) le_rfl))).pow_const 2)
  refine ⟨hm, integrable_of_meas_ae_norm_le (ℱ.le T) (Real.continuous_sqrt.measurable.comp hm)
    (Real.sqrt ((T : ℝ) * gHat ^ 2)) ?_⟩
  filter_upwards [ae_forall_Icc_norm_grad_optEMAVX_le hσ x₁ hIID θ ε α τ hBG T] with ω hω
  rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  exact Real.sqrt_le_sqrt ((sum_le_sum fun t ht ↦
    pow_le_pow_left₀ (norm_nonneg _) (hω t ht) 2).trans_eq (by simp [Nat.card_Icc, nsmul_eq_mul]))

end PrivateHelpers

/-! ### Expected logarithmic objective growth (`lemma:OptEMAV:G:bound`) -/

section ObjectiveGrowth

private lemma sum_Icc_optEMAVGamma_sq_mul_m_sq_le {n : ℕ} {Ξ : Type*}
    (sg : EuclideanSpace ℝ (Fin n) → Ξ → EuclideanSpace ℝ (Fin n))
    (x₁ : EuclideanSpace ℝ (Fin n)) (ξ : ℕ → Ξ) (θ ε : ℝ) {α : ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (τ : ℝ) (T : ℕ) :
    ∑ t ∈ Icc 1 T, optEMAVGamma sg x₁ ξ θ ε (fun _ ↦ α) τ t ^ 2 *
        ‖optEMAVM sg x₁ ξ θ ε (fun _ ↦ α) τ t‖ ^ 2 ≤
      Real.log (Real.exp 1 + optEMAVGradEnergy sg x₁ ξ θ ε (fun _ ↦ α) τ T) := by
  cases T with
  | zero =>
    simp only [show Icc 1 0 = ∅ by decide, sum_empty, optEMAVGradEnergy_eq,
      optEMAGradEnergy_zero, add_zero, Real.log_exp]; exact zero_le_one
  | succ K =>
    have hMG := sum_Icc_norm_optEMAVM_sq_le sg x₁ ξ θ ε (fun _ ↦ α) τ (Nat.succ_pos K)
      (fun _ _ _ ↦ ⟨hα0, hα1⟩) (fun _ _ _ _ _ ↦ le_rfl)
    rw [div_self hα0.ne', one_mul] at hMG
    have hterm : ∑ t ∈ Icc 1 (K + 1), optEMAVGamma sg x₁ ξ θ ε (fun _ ↦ α) τ t ^ 2 *
          ‖optEMAVM sg x₁ ξ θ ε (fun _ ↦ α) τ t‖ ^ 2 =
        ∑ t ∈ Icc 1 (K + 1), ‖optEMAVM sg x₁ ξ θ ε (fun _ ↦ α) τ t‖ ^ 2 /
          (1 + ∑ i ∈ Icc 1 t, ‖optEMAVM sg x₁ ξ θ ε (fun _ ↦ α) τ i‖ ^ 2) :=
      sum_congr rfl fun t _ ↦ by
        have hMnn : 0 ≤ optEMAVMNormSum sg x₁ ξ θ ε (fun _ ↦ α) τ t := by
          rw [optEMAVMNormSum_eq]; exact optEMAMNormSum_nonneg ..
        rw [optEMAVGamma_eq_inv_sqrt, div_pow, one_pow, Real.sq_sqrt (by linarith),
          optEMAVMNormSum_eq, optEMAMNormSum_eq_sum]; simp_rw [optEMAVM_eq]; ring
    rw [hterm]
    refine (sum_Icc_div_one_add_partialSum_le_log (T := K + 1)
      (b := fun t ↦ ‖optEMAVM sg x₁ ξ θ ε (fun _ ↦ α) τ t‖ ^ 2)
      (fun _ _ ↦ sq_nonneg _)).trans (Real.log_le_log
      (add_pos_of_pos_of_nonneg one_pos (sum_nonneg fun _ _ ↦ sq_nonneg _)) ?_)
    have hGe : optEMAVGradEnergy sg x₁ ξ θ ε (fun _ ↦ α) τ (K + 1) =
        ∑ t ∈ Icc 1 (K + 1), ‖optEMAVG sg x₁ ξ θ ε (fun _ ↦ α) τ t‖ ^ 2 := by
      rw [optEMAVGradEnergy_eq, optEMAGradEnergy_eq_gradEnergy, gradEnergy_def]
      simp_rw [optEMAVG_eq]
    linarith [Real.one_le_exp zero_le_one]

/-- Almost-sure logarithmic bound on `∑ t ∈ Icc 1 T, γ_t^2 ‖m_t‖^2` in
`\label{lemma:OptEMAV:G:bound}`. -/
theorem ae_sum_Icc_optEMAVGamma_sq_mul_m_sq_le {n : ℕ} {Ω Ξ : Type*} {mΩ : MeasurableSpace Ω}
    (μ : Measure Ω) (sg : EuclideanSpace ℝ (Fin n) → Ξ → EuclideanSpace ℝ (Fin n))
    (x₁ : EuclideanSpace ℝ (Fin n)) (ξ : ℕ → Ω → Ξ) (θ ε : ℝ) {α : ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (τ : ℝ) (T : ℕ) :
    ∀ᵐ ω ∂μ, ∑ t ∈ Icc 1 T,
        optEMAVGamma sg x₁ (fun i ↦ ξ i ω) θ ε (fun _ ↦ α) τ t ^ 2 *
          ‖optEMAVM sg x₁ (fun i ↦ ξ i ω) θ ε (fun _ ↦ α) τ t‖ ^ 2 ≤
      Real.log (Real.exp 1 + optEMAVGradEnergy sg x₁ (fun i ↦ ξ i ω) θ ε (fun _ ↦ α) τ T) :=
  ae_of_all μ fun ω ↦ sum_Icc_optEMAVGamma_sq_mul_m_sq_le sg x₁ (fun i ↦ ξ i ω) θ ε hα0 hα1 τ T

/-- Pathwise telescoping residual bound for OptEMA-V stepsize differences in
`\label{lemma:OptEMAV:G:bound}`. -/
theorem sum_Icc_optEMAVGamma_residual_le {n : ℕ} {Ξ : Type*}
    (sg : EuclideanSpace ℝ (Fin n) → Ξ → EuclideanSpace ℝ (Fin n))
    (x₁ : EuclideanSpace ℝ (Fin n)) (ξ : ℕ → Ξ) (θ ε : ℝ) {α : ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (τ : ℝ) {c₀ : ℝ} (hc₀ : 0 ≤ c₀) (T : ℕ) :
    c₀ * ∑ t ∈ Icc 1 T,
        (optEMAVGamma sg x₁ ξ θ ε (fun _ ↦ α) τ (t - 1) -
          optEMAVGamma sg x₁ ξ θ ε (fun _ ↦ α) τ t) +
      c₀ * ∑ t ∈ Icc 1 T, ∑ j ∈ Icc 2 t,
        emaProd (fun _ ↦ α) j t * (1 - α) *
          (optEMAVGamma sg x₁ ξ θ ε (fun _ ↦ α) τ (j - 2) -
            optEMAVGamma sg x₁ ξ θ ε (fun _ ↦ α) τ (j - 1)) ≤ c₀ / α := by
  let γ := optEMAVGamma sg x₁ ξ θ ε (fun _ ↦ α) τ
  have hγ0 : γ 0 = 1 := by simp [γ, optEMAVGamma_eq]
  have hγ_anti : ∀ s t, s ≤ t → γ t ≤ γ s := fun _ _ hst ↦ optEMAVGamma_antitone _ _ _ _ _ _ _ hst
  have htel1 : ∀ K : ℕ, ∑ t ∈ Icc 1 K, (γ (t - 1) - γ t) ≤ 1 := fun K ↦ by
    have hEq : ∑ t ∈ Icc 1 K, (γ (t - 1) - γ t) = 1 - γ K := by
      induction K with
      | zero => simp [hγ0]
      | succ m ih =>
        rw [sum_Icc_succ_top (Nat.succ_pos m), ih]
        simp only [Nat.add_sub_cancel]; ring
    rw [hEq]; linarith [(optEMAVGamma_pos sg x₁ ξ θ ε (fun _ ↦ α) τ K).le]
  let A : ℕ → ℝ := fun j ↦ if j ≤ 1 then 0 else (1 - α) * (γ (j - 2) - γ (j - 1))
  have hAnn : ∀ j ∈ Icc 1 T, 0 ≤ A j := fun j _ ↦ by
    by_cases hj : j ≤ 1
    · simp [A, hj]
    · simp only [A, hj, ↓reduceIte]
      exact mul_nonneg (sub_nonneg.mpr hα1) (sub_nonneg.mpr (hγ_anti _ _ (by omega)))
  have hsum2 : ∑ t ∈ Icc 1 T, ∑ j ∈ Icc 2 t, emaProd (fun _ ↦ α) j t * (1 - α) *
        (γ (j - 2) - γ (j - 1)) ≤ (1 - α) / α := by
    cases T with
    | zero => simpa using div_nonneg (sub_nonneg.mpr hα1) hα0.le
    | succ K =>
      have hsplit : ∑ t ∈ Icc 1 (K + 1), ∑ j ∈ Icc 2 t, emaProd (fun _ ↦ α) j t * (1 - α) *
            (γ (j - 2) - γ (j - 1)) =
          ∑ t ∈ Icc 1 (K + 1), ∑ j ∈ Icc 1 t, emaProd (fun _ ↦ α) j t * A j :=
        sum_congr rfl fun t ht ↦ by
          rw [sum_Icc_one_eq_add_Icc_two _ (mem_Icc.mp ht).1]
          simp only [A, le_refl, ↓reduceIte, mul_zero, zero_add]
          exact sum_congr rfl fun j hj ↦ by
            have hj2 : ¬ j ≤ 1 := by simp only [mem_Icc] at hj; omega
            simp only [hj2, ↓reduceIte, mul_assoc]
      rw [hsplit]
      have hema := (sum_Icc_le_sum_emaProd_and_le (Nat.succ_pos K) hAnn
        (fun _ _ _ ↦ ⟨hα0, hα1⟩) (fun _ _ _ _ _ ↦ le_rfl)).2
      have hsumA : ∑ j ∈ Icc 1 (K + 1), A j ≤ 1 - α := by
        rw [sum_Icc_one_eq_add_Icc_two A (Nat.succ_pos K)]
        simp only [A, le_refl, ↓reduceIte, zero_add]
        have hc : ∑ j ∈ Icc 2 (K + 1),
              (if j ≤ 1 then 0 else (1 - α) * (γ (j - 2) - γ (j - 1))) =
            (1 - α) * ∑ j ∈ Icc 2 (K + 1), (γ (j - 2) - γ (j - 1)) := by
          rw [mul_sum]; refine sum_congr rfl fun j hj ↦ ?_
          have hj2 : ¬ j ≤ 1 := by simp only [mem_Icc] at hj; omega
          simp [hj2]
        rw [hc]
        have htel2 : ∑ j ∈ Icc 2 (K + 1), (γ (j - 2) - γ (j - 1)) ≤ 1 := by
          cases K with
          | zero => simp
          | succ m =>
            have hsh : ∑ j ∈ Icc 2 (m + 2), (γ (j - 2) - γ (j - 1)) =
                ∑ t ∈ Icc 1 (m + 1), (γ (t - 1) - γ t) :=
              sum_bij (fun j _ ↦ j - 1)
                (fun _ hj ↦ mem_Icc.mpr (by simp only [mem_Icc] at hj; omega))
                (fun _ h1 _ h2 _ ↦ by simp only [mem_Icc] at h1 h2; omega)
                (fun t ht ↦ ⟨t + 1, mem_Icc.mpr (by simp only [mem_Icc] at ht; omega),
                  Nat.add_sub_cancel t 1⟩) (fun _ _ ↦ by congr 2)
            rw [hsh]; exact htel1 (m + 1)
        exact (mul_le_mul_of_nonneg_left htel2 (sub_nonneg.mpr hα1)).trans_eq (mul_one _)
      exact hema.trans ((mul_le_mul_of_nonneg_left hsumA (by positivity)).trans_eq (by ring))
  refine (add_le_add (mul_le_mul_of_nonneg_left (htel1 T) hc₀)
    (mul_le_mul_of_nonneg_left hsum2 hc₀)).trans_eq ?_
  field_simp [hα0.ne']; ring

/-- Almost-sure EMA-weighted error bound
`∑ t ∈ Icc 1 T, ∑ j ∈ Icc 1 t, Π_{j,t} E_j ≤ C_e log (e+G_T)` in
`\label{lemma:OptEMAV:G:bound}`. -/
theorem ae_sum_Icc_emaProd_optEMAVE_le {n : ℕ} {Ω Ξ : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} {sg : EuclideanSpace ℝ (Fin n) → Ξ → EuclideanSpace ℝ (Fin n)}
    (x₁ : EuclideanSpace ℝ (Fin n)) (ξ : ℕ → Ω → Ξ) {L θ ε α τ gHat : ℝ}
    (hL : 0 ≤ L) (hθ : 0 < θ) (hε : 0 < ε) (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1)
    (hBG : HasBoundedStochGrad
      (fun t ω ↦ optEMAVG sg x₁ (fun j ↦ ξ j ω) θ ε (fun _ ↦ α) τ t) μ gHat) (T : ℕ) :
    ∀ᵐ ω ∂μ, ∑ t ∈ Icc 1 T, ∑ j ∈ Icc 1 t, emaProd (fun _ ↦ α) j t *
        optEMAVE sg x₁ (fun i ↦ ξ i ω) L θ ε gHat (fun _ ↦ α) τ j ≤
      optEMAVCe L θ ε α gHat *
        Real.log (Real.exp 1 + optEMAVGradEnergy sg x₁ (fun i ↦ ξ i ω) θ ε (fun _ ↦ α) τ T) := by
  have hgHat_pos := (hasBoundedStochGrad_iff.mp hBG).1
  cases T with
  | zero =>
    refine ae_of_all μ fun ω ↦ ?_
    simp only [show Icc 1 0 = ∅ by decide, sum_empty, optEMAVGradEnergy_eq,
      optEMAGradEnergy_zero, add_zero, Real.log_exp, mul_one]
    exact optEMAVCe_nonneg hL hθ.le hε.le hα0.le hgHat_pos.le
  | succ K =>
    have hM_ae := ae_all_iff.mpr fun t : ℕ ↦ ae_norm_optEMAVM_le x₁ ξ θ ε (fun _ ↦ α) τ
      (fun _ _ ↦ ⟨hα0.le, hα1⟩) hBG t
    filter_upwards [ae_forall_Icc_norm_optEMAVG_le hBG (K + 1), hM_ae] with ω hgω hmω
    let E := optEMAVE sg x₁ (fun i ↦ ξ i ω) L θ ε gHat (fun _ ↦ α) τ
    let m := optEMAVM sg x₁ (fun i ↦ ξ i ω) θ ε (fun _ ↦ α) τ
    let g := optEMAVG sg x₁ (fun i ↦ ξ i ω) θ ε (fun _ ↦ α) τ
    let γ := optEMAVGamma sg x₁ (fun i ↦ ξ i ω) θ ε (fun _ ↦ α) τ
    let β := optEMAVBeta sg x₁ (fun i ↦ ξ i ω) θ ε (fun _ ↦ α) τ
    let G := optEMAVGradEnergy sg x₁ (fun i ↦ ξ i ω) θ ε (fun _ ↦ α) τ
    let M := optEMAVMNormSum sg x₁ (fun i ↦ ξ i ω) θ ε (fun _ ↦ α) τ
    have hEnn : ∀ j ∈ Icc 1 (K + 1), 0 ≤ E j := fun j _ ↦ by
      dsimp only [E]; rw [optEMAVE_def]
      have hβp := optEMAVBeta_pos sg x₁ (fun i ↦ ξ i ω) θ ε (fun _ ↦ α) hτ0 j
      have hγp := optEMAVGamma_pos sg x₁ (fun i ↦ ξ i ω) θ ε (fun _ ↦ α) τ (j - 1); positivity
    have hema := (sum_Icc_le_sum_emaProd_and_le (Nat.succ_pos K) hEnn
      (fun _ _ _ ↦ ⟨hα0, hα1⟩) (fun _ _ _ _ _ ↦ le_rfl)).2
    have hsplit : (1 / α) * ∑ t ∈ Icc 1 (K + 1), E t =
        (θ ^ 2 * L / ε ^ 2) / α * ∑ t ∈ Icc 1 (K + 1), γ (t - 1) ^ 2 * ‖m (t - 1)‖ ^ 2 +
          ((2 * θ * (ε + gHat) * gHat ^ 2 / ε ^ 4) / α ^ 2) *
            ∑ t ∈ Icc 1 (K + 1), β t * γ (t - 1) * ‖m t‖ ^ 2 := by
      have hc : ∑ t ∈ Icc 1 (K + 1), E t =
          (θ ^ 2 * L / ε ^ 2) * ∑ t ∈ Icc 1 (K + 1), γ (t - 1) ^ 2 * ‖m (t - 1)‖ ^ 2 +
            ((2 * θ * (ε + gHat) * gHat ^ 2 / ε ^ 4) / α) *
              ∑ t ∈ Icc 1 (K + 1), β t * γ (t - 1) * ‖m t‖ ^ 2 := by
        simp_rw [mul_sum, ← sum_add_distrib]
        exact sum_congr rfl fun t _ ↦ by dsimp only [E, γ, m, β]; rw [optEMAVE_def]; ring
      rw [hc]; ring
    have hT1 : ∑ t ∈ Icc 1 (K + 1), γ (t - 1) ^ 2 * ‖m (t - 1)‖ ^ 2 ≤
        Real.log (Real.exp 1 + G (K + 1)) := by
      have hsh : ∑ t ∈ Icc 1 (K + 1), γ (t - 1) ^ 2 * ‖m (t - 1)‖ ^ 2 =
          ∑ t ∈ Icc 1 K, γ t ^ 2 * ‖m t‖ ^ 2 := by
        rw [sum_Icc_one_eq_add_Icc_two _ (Nat.succ_pos K)]
        have hm0 : m 0 = 0 := by simp [m, optEMAVM_eq]
        rw [Nat.sub_self, hm0, norm_zero, zero_pow two_ne_zero, mul_zero, zero_add]
        exact sum_bij (fun t _ ↦ t - 1)
          (fun _ ht ↦ mem_Icc.mpr (by simp only [mem_Icc] at ht; omega))
          (fun _ h1 _ h2 _ ↦ by simp only [mem_Icc] at h1 h2; omega)
          (fun t ht ↦ ⟨t + 1, mem_Icc.mpr (by simp only [mem_Icc] at ht; omega),
            Nat.add_sub_cancel t 1⟩) (fun _ _ ↦ rfl)
      rw [hsh]
      exact (sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc_right (Nat.le_succ K))
        fun _ _ _ ↦ by positivity).trans
        (sum_Icc_optEMAVGamma_sq_mul_m_sq_le sg x₁ (fun i ↦ ξ i ω) θ ε hα0 hα1 τ (K + 1))
    have hMG : ∀ t, 1 ≤ t → M t ≤ G t := fun t ht ↦ by
      have h := sum_Icc_norm_optEMAVM_sq_le sg x₁ (fun i ↦ ξ i ω) θ ε (fun _ ↦ α) τ ht
        (fun _ _ _ ↦ ⟨hα0, hα1⟩) (fun _ _ _ _ _ ↦ le_rfl)
      rw [div_self hα0.ne', one_mul] at h
      simpa [M, m, G, g, optEMAVMNormSum_eq, optEMAMNormSum_eq_sum, optEMAVGradEnergy_eq,
        optEMAGradEnergy_eq_gradEnergy, gradEnergy_def, optEMAVM_eq, optEMAVG_eq] using h
    have hT2_term : ∀ t ∈ Icc 1 (K + 1),
        β t * γ (t - 1) * ‖m t‖ ^ 2 ≤ (1 + gHat) ^ 2 * (‖m t‖ ^ 2 / (1 + M t)) := fun t ht ↦ by
      rcases mem_Icc.mp ht with ⟨ht1, htK⟩
      have hGnn : 0 ≤ G t := by
        dsimp [G]; rw [optEMAVGradEnergy_eq]; exact optEMAGradEnergy_nonneg ..
      have hMnn : 0 ≤ M t := by
        dsimp [M]; rw [optEMAVMNormSum_eq]; exact optEMAMNormSum_nonneg ..
      have hGe : G t = gradEnergy g t := by
        dsimp [G, g]; rw [optEMAVGradEnergy_eq, optEMAGradEnergy_eq_gradEnergy]
        congr 1; funext i; exact (optEMAVG_eq ..).symm
      have hβle : β t ≤ (1 + gHat) / Real.sqrt (1 + G t) := by
        have hsq := correctedRho_sq_le hτ0 hτ1 g ht1; rw [← hGe] at hsq
        have hmx := maxGradNorm_le_of_forall hgHat_pos.le (g := g)
          fun i hi1 hit ↦ hgω i hi1 (hit.trans htK)
        have hnum : 1 + maxGradNorm g t ^ 2 ≤ (1 + gHat) ^ 2 := by
          have := pow_le_pow_left₀ (maxGradNorm_nonneg g t) hmx 2; nlinarith [hgHat_pos]
        have hβe : β t = correctedRho τ g t := by dsimp [β]; rw [optEMAVBeta_eq_correctedRho]
        have hrt : β t ^ 2 ≤ ((1 + gHat) / Real.sqrt (1 + G t)) ^ 2 := by
          rw [hβe, div_pow, Real.sq_sqrt (by linarith)]
          exact hsq.trans (div_le_div_of_nonneg_right hnum (by linarith))
        exact (abs_le_of_sq_le_sq' hrt (by positivity)).2
      have hγle := optEMAVGamma_pred_le_mul_of_le sg x₁ (fun i ↦ ξ i ω) θ ε (fun _ ↦ α) τ ht1
        (hmω t)
      have hMleG := hMG t ht1
      have hprod : 1 + M t ≤ Real.sqrt (1 + M t) * Real.sqrt (1 + G t) :=
        (Real.mul_self_sqrt (by linarith)).symm.trans_le
          (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by linarith)) (Real.sqrt_nonneg _))
      have hβ0 : 0 ≤ β t := by
        dsimp [β]; exact (optEMAVBeta_pos sg x₁ (fun i ↦ ξ i ω) θ ε (fun _ ↦ α) hτ0 t).le
      have hγ0 : 0 ≤ γ (t - 1) := (optEMAVGamma_pos ..).le
      have h1 : β t * γ (t - 1) * ‖m t‖ ^ 2 ≤
          ((1 + gHat) / Real.sqrt (1 + G t)) * ((1 + gHat) * γ t) * ‖m t‖ ^ 2 := by gcongr
      have h2 : ((1 + gHat) / Real.sqrt (1 + G t)) * ((1 + gHat) * γ t) * ‖m t‖ ^ 2 =
          (1 + gHat) ^ 2 * (‖m t‖ ^ 2 / (Real.sqrt (1 + M t) * Real.sqrt (1 + G t))) := by
        dsimp [γ]; rw [optEMAVGamma_eq_inv_sqrt]; ring
      exact h1.trans (h2 ▸ mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_left (sq_nonneg _) (by linarith) hprod) (sq_nonneg _))
    have hT2 : ∑ t ∈ Icc 1 (K + 1), β t * γ (t - 1) * ‖m t‖ ^ 2 ≤
        (1 + gHat) ^ 2 * Real.log (Real.exp 1 + G (K + 1)) := by
      have hs1 : ∑ t ∈ Icc 1 (K + 1), β t * γ (t - 1) * ‖m t‖ ^ 2 ≤
          (1 + gHat) ^ 2 * ∑ t ∈ Icc 1 (K + 1), ‖m t‖ ^ 2 / (1 + M t) := by
        rw [mul_sum]; exact sum_le_sum hT2_term
      have hMe : ∀ t, 1 + M t = 1 + ∑ i ∈ Icc 1 t, ‖m i‖ ^ 2 := fun t ↦ by
        dsimp [M, m]; rw [optEMAVMNormSum_eq, optEMAMNormSum_eq_sum]; simp_rw [optEMAVM_eq]
      simp_rw [hMe] at hs1
      have hlog1 := sum_Icc_div_one_add_partialSum_le_log (T := K + 1)
        (b := fun t ↦ ‖m t‖ ^ 2) (fun _ _ ↦ sq_nonneg _)
      have hGe : G (K + 1) = ∑ i ∈ Icc 1 (K + 1), ‖g i‖ ^ 2 := by
        dsimp [G, g]; rw [optEMAVGradEnergy_eq, optEMAGradEnergy_eq_gradEnergy, gradEnergy_def]
        simp_rw [optEMAVG_eq]
      have hMle := hMG (K + 1) (Nat.succ_pos K)
      have hlog2 : Real.log (1 + ∑ t ∈ Icc 1 (K + 1), ‖m t‖ ^ 2) ≤
          Real.log (Real.exp 1 + G (K + 1)) := by
        refine Real.log_le_log (add_pos_of_pos_of_nonneg one_pos
          (sum_nonneg fun _ _ ↦ sq_nonneg _)) ?_
        have hMsum : M (K + 1) = ∑ t ∈ Icc 1 (K + 1), ‖m t‖ ^ 2 := by
          dsimp [M, m]; rw [optEMAVMNormSum_eq, optEMAMNormSum_eq_sum]; simp_rw [optEMAVM_eq]
        linarith [Real.one_le_exp zero_le_one]
      exact hs1.trans (mul_le_mul_of_nonneg_left (hlog1.trans hlog2) (sq_nonneg _))
    calc ∑ t ∈ Icc 1 (K + 1), ∑ j ∈ Icc 1 t, emaProd (fun _ ↦ α) j t * E j
        ≤ (1 / α) * ∑ t ∈ Icc 1 (K + 1), E t := hema
      _ = (θ ^ 2 * L / ε ^ 2) / α * ∑ t ∈ Icc 1 (K + 1), γ (t - 1) ^ 2 * ‖m (t - 1)‖ ^ 2 +
            ((2 * θ * (ε + gHat) * gHat ^ 2 / ε ^ 4) / α ^ 2) *
              ∑ t ∈ Icc 1 (K + 1), β t * γ (t - 1) * ‖m t‖ ^ 2 := hsplit
      _ ≤ (θ ^ 2 * L / ε ^ 2) / α * Real.log (Real.exp 1 + G (K + 1)) +
            ((2 * θ * (ε + gHat) * gHat ^ 2 / ε ^ 4) / α ^ 2) *
              ((1 + gHat) ^ 2 * Real.log (Real.exp 1 + G (K + 1))) := by gcongr
      _ = optEMAVCe L θ ε α gHat * Real.log (Real.exp 1 + G (K + 1)) := by
          rw [optEMAVCe_def]; ring

private lemma optEMAV_sum_descent_integrable {n : ℕ} {Ω Ξ : Type*} {mΩ : MeasurableSpace Ω}
    [MeasurableSpace Ξ] {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ}
    {D : Measure Ξ} {f : EuclideanSpace ℝ (Fin n) → ℝ} {L : ℝ}
    (hf : Optimization.IsLipschitzGrad L f)
    {sg : EuclideanSpace ℝ (Fin n) → Ξ → EuclideanSpace ℝ (Fin n)} {σ gHat : ℝ}
    (hσ : IsStochGradOracle f sg D σ) (x₁ : EuclideanSpace ℝ (Fin n)) {ξ : ℕ → Ω → Ξ}
    (hIID : IsAdaptedIIDNoise ξ ℱ μ D) {θ ε α τ : ℝ} (hθ : 0 < θ) (hε : 0 < ε)
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1)
    (hBG : HasBoundedStochGrad
      (fun t ω ↦ optEMAVG sg x₁ (fun j ↦ ξ j ω) θ ε (fun _ ↦ α) τ t) μ gHat) (s : ℕ) :
    Integrable (fun ω ↦
      (L * θ ^ 2 / (2 * ε ^ 2)) * optEMAVGamma sg x₁ (fun j ↦ ξ j ω) θ ε (fun _ ↦ α) τ s ^ 2 *
          ‖optEMAVM sg x₁ (fun j ↦ ξ j ω) θ ε (fun _ ↦ α) τ s‖ ^ 2 +
        ∑ j ∈ Icc 1 s, emaProd (fun _ ↦ α) j s *
          (optEMAVE sg x₁ (fun i ↦ ξ i ω) L θ ε gHat (fun _ ↦ α) τ j -
            optEMAVD f sg x₁ (fun i ↦ ξ i ω) θ ε gHat (fun _ ↦ α) τ j) +
        (θ * gHat ^ 2 / ε) *
          (optEMAVGamma sg x₁ (fun j ↦ ξ j ω) θ ε (fun _ ↦ α) τ (s - 1) -
            optEMAVGamma sg x₁ (fun j ↦ ξ j ω) θ ε (fun _ ↦ α) τ s) +
        (θ * gHat ^ 2 / ε) * ∑ j ∈ Icc 2 s, emaProd (fun _ ↦ α) j s * (1 - α) *
          (optEMAVGamma sg x₁ (fun i ↦ ξ i ω) θ ε (fun _ ↦ α) τ (j - 2) -
            optEMAVGamma sg x₁ (fun i ↦ ξ i ω) θ ε (fun _ ↦ α) τ (j - 1))) μ := by
  have hL := hf.nonneg; have hgHat := (hasBoundedStochGrad_iff.mp hBG).1
  have hm := fun k ↦ optEMAV_meas hσ x₁ hIID θ ε (fun _ ↦ α) τ k
  have hm_ae := fun k ↦ ae_norm_optEMAVM_le x₁ ξ θ ε (fun _ ↦ α) τ (fun _ _ ↦ ⟨hα0.le, hα1⟩) hBG k
  have hγ_int (k : ℕ) :
      Integrable (fun ω ↦ optEMAVGamma sg x₁ (fun j ↦ ξ j ω) θ ε (fun _ ↦ α) τ k) μ :=
    integrable_of_meas_ae_norm_le (ℱ.le k) (hm k).2.2.2.2.2 1 (ae_of_all _ fun ω ↦ by
      rw [Real.norm_of_nonneg (optEMAVGamma_pos ..).le]; exact optEMAVGamma_le_one ..)
  have hγm_int (k : ℕ) : Integrable (fun ω ↦
      optEMAVGamma sg x₁ (fun j ↦ ξ j ω) θ ε (fun _ ↦ α) τ k ^ 2 *
        ‖optEMAVM sg x₁ (fun j ↦ ξ j ω) θ ε (fun _ ↦ α) τ k‖ ^ 2) μ :=
    integrable_of_meas_ae_norm_le (ℱ.le k) (((hm k).2.2.2.2.2.pow_const 2).mul
      ((continuous_norm.measurable.comp (hm k).2.1).pow_const 2)) (gHat ^ 2)
      ((hm_ae k).mono fun ω hω ↦ by
        have hγ0 := (optEMAVGamma_pos sg x₁ (fun j ↦ ξ j ω) θ ε (fun _ ↦ α) τ k).le
        have hγ1 := optEMAVGamma_le_one sg x₁ (fun j ↦ ξ j ω) θ ε (fun _ ↦ α) τ k
        rw [Real.norm_of_nonneg (by positivity)]
        exact (mul_le_mul (by simpa using pow_le_pow_left₀ hγ0 hγ1 2)
          (pow_le_pow_left₀ (norm_nonneg _) hω 2) (sq_nonneg _) zero_le_one).trans_eq (one_mul _))
  have hE_int (j : ℕ) :
      Integrable (fun ω ↦ optEMAVE sg x₁ (fun i ↦ ξ i ω) L θ ε gHat (fun _ ↦ α) τ j) μ := by
    have hm1 := (hm (j - 1)).2.1.mono (ℱ.mono (Nat.sub_le j 1)) le_rfl
    have hγ1 := (hm (j - 1)).2.2.2.2.2.mono (ℱ.mono (Nat.sub_le j 1)) le_rfl
    refine integrable_of_meas_ae_norm_le (ℱ.le j) (by
      simp_rw [optEMAVE_def]
      exact ((measurable_const.mul (hγ1.pow_const 2)).mul
        ((continuous_norm.measurable.comp hm1).pow_const 2)).add
        (((measurable_const.mul ((hm j).2.2.2.2.1.div_const α)).mul hγ1).mul
          ((continuous_norm.measurable.comp (hm j).2.1).pow_const 2)))
      ((θ ^ 2 * L / ε ^ 2) * gHat ^ 2 +
        (2 * θ * (ε + gHat) * gHat ^ 2 / ε ^ 4) * (1 / α) * gHat ^ 2) ?_
    filter_upwards [hm_ae (j - 1), hm_ae j] with ω h1 h2
    rw [optEMAVE_def]
    have hγ0 := (optEMAVGamma_pos sg x₁ (fun i ↦ ξ i ω) θ ε (fun _ ↦ α) τ (j - 1)).le
    have hγl := optEMAVGamma_le_one sg x₁ (fun i ↦ ξ i ω) θ ε (fun _ ↦ α) τ (j - 1)
    have hβ0 := (optEMAVBeta_pos sg x₁ (fun i ↦ ξ i ω) θ ε (fun _ ↦ α) hτ0 j).le
    have hβ1 := optEMAVBeta_le_one sg x₁ (fun i ↦ ξ i ω) θ ε (fun _ ↦ α) hτ1 j
    rw [Real.norm_of_nonneg (by positivity)]
    have hsq0 : optEMAVGamma sg x₁ (fun i ↦ ξ i ω) θ ε (fun _ ↦ α) τ (j - 1) ^ 2 ≤ 1 := by
      simpa using pow_le_pow_left₀ hγ0 hγl 2
    have hsq1 := pow_le_pow_left₀ (norm_nonneg _) h1 2
    have hsq2 := pow_le_pow_left₀ (norm_nonneg _) h2 2
    have hdiv : optEMAVBeta sg x₁ (fun i ↦ ξ i ω) θ ε (fun _ ↦ α) τ j / α ≤ 1 / α :=
      div_le_div_of_nonneg_right hβ1 hα0.le
    have h1a : (θ ^ 2 * L / ε ^ 2) *
        optEMAVGamma sg x₁ (fun i ↦ ξ i ω) θ ε (fun _ ↦ α) τ (j - 1) ^ 2 *
        ‖optEMAVM sg x₁ (fun i ↦ ξ i ω) θ ε (fun _ ↦ α) τ (j - 1)‖ ^ 2 ≤
        (θ ^ 2 * L / ε ^ 2) * gHat ^ 2 := by
      calc _ ≤ (θ ^ 2 * L / ε ^ 2) * 1 * gHat ^ 2 := by gcongr
        _ = _ := by ring
    have h2a : (2 * θ * (ε + gHat) * gHat ^ 2 / ε ^ 4) *
        (optEMAVBeta sg x₁ (fun i ↦ ξ i ω) θ ε (fun _ ↦ α) τ j / α) *
        optEMAVGamma sg x₁ (fun i ↦ ξ i ω) θ ε (fun _ ↦ α) τ (j - 1) *
        ‖optEMAVM sg x₁ (fun i ↦ ξ i ω) θ ε (fun _ ↦ α) τ j‖ ^ 2 ≤
        (2 * θ * (ε + gHat) * gHat ^ 2 / ε ^ 4) * (1 / α) * gHat ^ 2 := by
      calc _ ≤ (2 * θ * (ε + gHat) * gHat ^ 2 / ε ^ 4) * (1 / α) * 1 * gHat ^ 2 := by gcongr
        _ = _ := by ring
    linarith
  have hD_int (j : ℕ) :
      Integrable (fun ω ↦ optEMAVD f sg x₁ (fun i ↦ ξ i ω) θ ε gHat (fun _ ↦ α) τ j) μ := by
    have hγ1 := (hm (j - 1)).2.2.2.2.2.mono (ℱ.mono (Nat.sub_le j 1)) le_rfl
    refine integrable_of_meas_ae_norm_le (ℱ.le j) (by
      simp_rw [optEMAVD_def]
      exact ((measurable_const.mul measurable_const).mul hγ1).mul
        ((continuous_norm.measurable.comp (hf.continuous_gradient.measurable.comp
          (hm j).1)).pow_const 2)) (θ / (2 * (ε + gHat)) * α * gHat ^ 2) ?_
    filter_upwards [ae_norm_gradient_optEMAVX_le hσ x₁ hIID θ ε (fun _ ↦ α) τ hBG j] with ω hω
    rw [optEMAVD_def]
    have hγ0 := (optEMAVGamma_pos sg x₁ (fun i ↦ ξ i ω) θ ε (fun _ ↦ α) τ (j - 1)).le
    have hγ1' := optEMAVGamma_le_one sg x₁ (fun i ↦ ξ i ω) θ ε (fun _ ↦ α) τ (j - 1)
    rw [Real.norm_of_nonneg (by positivity)]
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hω 2
    calc θ / (2 * (ε + gHat)) * α * optEMAVGamma sg x₁ (fun i ↦ ξ i ω) θ ε (fun _ ↦ α) τ (j - 1) *
          ‖gradient f (optEMAVX sg x₁ (fun i ↦ ξ i ω) θ ε (fun _ ↦ α) τ j)‖ ^ 2
        ≤ θ / (2 * (ε + gHat)) * α * 1 * gHat ^ 2 := by gcongr
      _ = _ := by ring
  refine (((((hγm_int s).const_mul (L * θ ^ 2 / (2 * ε ^ 2))).congr
      (ae_of_all _ fun _ ↦ by ring)).add
      (integrable_finsetSum _ fun j _ ↦ ((hE_int j).sub (hD_int j)).const_mul _)).add
      (((hγ_int (s - 1)).sub (hγ_int s)).const_mul _)).add
      ((integrable_finsetSum _ fun j _ ↦
        (((hγ_int (j - 2)).sub (hγ_int (j - 1))).const_mul _)).const_mul _)

private lemma integral_optEMAV_telescoped_descent_le {n : ℕ} {Ω Ξ : Type*}
    {mΩ : MeasurableSpace Ω} [MeasurableSpace Ξ] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℕ mΩ} {D : Measure Ξ} {f : EuclideanSpace ℝ (Fin n) → ℝ} {L fStar : ℝ}
    (hf : Optimization.IsLipschitzGrad L f) (hfF : IsLowerBounded f fStar)
    {sg : EuclideanSpace ℝ (Fin n) → Ξ → EuclideanSpace ℝ (Fin n)} {σ gHat : ℝ}
    (hσ : IsStochGradOracle f sg D σ) (x₁ : EuclideanSpace ℝ (Fin n)) {ξ : ℕ → Ω → Ξ}
    (hIID : IsAdaptedIIDNoise ξ ℱ μ D) {θ ε α τ : ℝ} (hθ : 0 < θ) (hε : 0 < ε)
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1)
    (hBG : HasBoundedStochGrad
      (fun t ω ↦ optEMAVG sg x₁ (fun j ↦ ξ j ω) θ ε (fun _ ↦ α) τ t) μ gHat)
    {K M : ℕ} (hKM : K ≤ M) :
    ∫ ω, (f (optEMAVX sg x₁ (fun j ↦ ξ j ω) θ ε (fun _ ↦ α) τ (K + 1)) - fStar) ∂μ -
        (f x₁ - fStar) + (θ / (2 * (ε + gHat))) * α * ∫ ω, ∑ t ∈ Icc 1 K,
          optEMAVGamma sg x₁ (fun j ↦ ξ j ω) θ ε (fun _ ↦ α) τ (t - 1) *
            ‖gradient f (optEMAVX sg x₁ (fun j ↦ ξ j ω) θ ε (fun _ ↦ α) τ t)‖ ^ 2 ∂μ ≤
      (θ * gHat ^ 2 / ε) / α + (L * θ ^ 2 / (2 * ε ^ 2) + optEMAVCe L θ ε α gHat) *
        Real.log (Real.exp 1 + gHat ^ 2) * Real.log (Real.exp 1 + M) := by
  have hgHat := (hasBoundedStochGrad_iff.mp hBG).1
  obtain ⟨hαm, hβm, hγm⟩ := optEMAV_measurable_rules (fun _ : ℕ ↦ α)
  have hF_int (s : ℕ) :
      Integrable (fun ω ↦ f (optEMAVX sg x₁ (fun j ↦ ξ j ω) θ ε (fun _ ↦ α) τ s) - fStar) μ := by
    simpa only [optEMAVX_eq] using integrable_f_sub_optEMAX hf hfF
      (isStochGradOracle_iff.mp hσ).2.1 x₁ (isAdaptedIIDNoise_iff.mp hIID).1 hθ hε hαm hβm hγm
      (fun ω k ↦ by simpa [optEMAAlpha_succ] using And.intro hα0.le hα1)
      (fun ω k ↦ ⟨by rw [← optEMAVGamma_eq]; exact (optEMAVGamma_pos ..).le,
        by rw [← optEMAVGamma_eq]; exact optEMAVGamma_le_one ..⟩)
      (by simpa [optEMAVG_eq] using hBG) s
  have htel : ∫ ω, (f (optEMAVX sg x₁ (fun j ↦ ξ j ω) θ ε (fun _ ↦ α) τ (K + 1)) - fStar) ∂μ -
        (f x₁ - fStar) =
      ∑ s ∈ Icc 1 K, ∫ ω, (f (optEMAVX sg x₁ (fun j ↦ ξ j ω) θ ε (fun _ ↦ α) τ (s + 1)) -
        f (optEMAVX sg x₁ (fun j ↦ ξ j ω) θ ε (fun _ ↦ α) τ s)) ∂μ := by
    have hstep (s : ℕ) :
        ∫ ω, (f (optEMAVX sg x₁ (fun j ↦ ξ j ω) θ ε (fun _ ↦ α) τ (s + 1)) -
            f (optEMAVX sg x₁ (fun j ↦ ξ j ω) θ ε (fun _ ↦ α) τ s)) ∂μ =
          ∫ ω, (f (optEMAVX sg x₁ (fun j ↦ ξ j ω) θ ε (fun _ ↦ α) τ (s + 1)) - fStar) ∂μ -
            ∫ ω, (f (optEMAVX sg x₁ (fun j ↦ ξ j ω) θ ε (fun _ ↦ α) τ s) - fStar) ∂μ := by
      rw [← integral_sub (hF_int (s + 1)) (hF_int s)]
      exact integral_congr_ae (ae_of_all _ fun ω ↦ by ring)
    rw [Finset.sum_congr rfl fun s _ ↦ hstep s, sum_Icc_telescope_sub
      (fun s ↦ ∫ ω, (f (optEMAVX sg x₁ (fun j ↦ ξ j ω) θ ε (fun _ ↦ α) τ s) - fStar) ∂μ) K]
    have hx1 : ∀ ω, optEMAVX sg x₁ (fun j ↦ ξ j ω) θ ε (fun _ ↦ α) τ 1 = x₁ := fun ω ↦ by
      rw [optEMAVX_eq, optEMAX_one]
    simp_rw [hx1, integral_const, Measure.real_def, measure_univ, ENNReal.toReal_one, one_smul]
  let H (ω : Ω) : ℝ := ∑ t ∈ Icc 1 K,
    optEMAVGamma sg x₁ (fun j ↦ ξ j ω) θ ε (fun _ ↦ α) τ (t - 1) *
      ‖gradient f (optEMAVX sg x₁ (fun j ↦ ξ j ω) θ ε (fun _ ↦ α) τ t)‖ ^ 2
  have hH_int : Integrable H μ := integrable_finsetSum _ fun t _ ↦ by
    have hmt := optEMAV_meas hσ x₁ hIID θ ε (fun _ ↦ α) τ t
    have hγp := (optEMAV_meas hσ x₁ hIID θ ε (fun _ ↦ α) τ (t - 1)).2.2.2.2.2.mono
      (ℱ.mono (Nat.sub_le t 1)) le_rfl
    refine integrable_of_meas_ae_norm_le (ℱ.le t) (hγp.mul ((continuous_norm.measurable.comp
      (hf.continuous_gradient.measurable.comp hmt.1)).pow_const 2)) (gHat ^ 2) ?_
    filter_upwards [ae_norm_gradient_optEMAVX_le hσ x₁ hIID θ ε (fun _ ↦ α) τ hBG t] with ω hω
    have hγ0 := (optEMAVGamma_pos sg x₁ (fun j ↦ ξ j ω) θ ε (fun _ ↦ α) τ (t - 1)).le
    have hγ1 := optEMAVGamma_le_one sg x₁ (fun j ↦ ξ j ω) θ ε (fun _ ↦ α) τ (t - 1)
    rw [Real.norm_of_nonneg (by positivity)]
    exact (mul_le_mul hγ1 (pow_le_pow_left₀ (norm_nonneg _) hω 2) (sq_nonneg _)
      zero_le_one).trans_eq (one_mul _)
  let Φ (s : ℕ) (ω : Ω) : ℝ :=
    (L * θ ^ 2 / (2 * ε ^ 2)) * optEMAVGamma sg x₁ (fun j ↦ ξ j ω) θ ε (fun _ ↦ α) τ s ^ 2 *
        ‖optEMAVM sg x₁ (fun j ↦ ξ j ω) θ ε (fun _ ↦ α) τ s‖ ^ 2 +
      ∑ j ∈ Icc 1 s, emaProd (fun _ ↦ α) j s *
        (optEMAVE sg x₁ (fun i ↦ ξ i ω) L θ ε gHat (fun _ ↦ α) τ j -
          optEMAVD f sg x₁ (fun i ↦ ξ i ω) θ ε gHat (fun _ ↦ α) τ j) +
      (θ * gHat ^ 2 / ε) * (optEMAVGamma sg x₁ (fun j ↦ ξ j ω) θ ε (fun _ ↦ α) τ (s - 1) -
        optEMAVGamma sg x₁ (fun j ↦ ξ j ω) θ ε (fun _ ↦ α) τ s) +
      (θ * gHat ^ 2 / ε) * ∑ j ∈ Icc 2 s, emaProd (fun _ ↦ α) j s * (1 - α) *
        (optEMAVGamma sg x₁ (fun i ↦ ξ i ω) θ ε (fun _ ↦ α) τ (j - 2) -
          optEMAVGamma sg x₁ (fun i ↦ ξ i ω) θ ε (fun _ ↦ α) τ (j - 1))
  have hsum_desc :
      ∫ ω, (f (optEMAVX sg x₁ (fun j ↦ ξ j ω) θ ε (fun _ ↦ α) τ (K + 1)) - fStar) ∂μ -
        (f x₁ - fStar) ≤ ∫ ω, ∑ s ∈ Icc 1 K, Φ s ω ∂μ := by
    rw [htel]
    have h1 := sum_le_sum fun s (hs : s ∈ Icc 1 K) ↦ integral_optEMAV_descent_ineq hf hσ x₁ hIID
      hθ hε (fun _ ↦ α) (fun _ _ ↦ ⟨hα0, hα1⟩) hτ0 hτ1 hBG (mem_Icc.mp hs).1
    rwa [integral_finsetSum _ fun s _ ↦ optEMAV_sum_descent_integrable hf hσ x₁ hIID hθ hε hα0
      hα1 hτ0 hτ1 hBG s]
  let c₄ : ℝ := θ / (2 * (ε + gHat))
  let C₂ : ℝ := (θ * gHat ^ 2 / ε) / α + (L * θ ^ 2 / (2 * ε ^ 2) + optEMAVCe L θ ε α gHat) *
    Real.log (Real.exp 1 + gHat ^ 2) * Real.log (Real.exp 1 + M)
  have hae_Φ : (fun ω ↦ ∑ s ∈ Icc 1 K, Φ s ω) ≤ᵐ[μ] fun ω ↦ C₂ - c₄ * α * H ω := by
    filter_upwards [ae_sum_Icc_optEMAVGamma_sq_mul_m_sq_le μ sg x₁ ξ θ ε hα0 hα1 τ K,
      ae_sum_Icc_emaProd_optEMAVE_le x₁ ξ hf.nonneg hθ hε hα0 hα1 hτ0 hτ1 hBG K,
      ae_optEMAVGradEnergy_le hBG K] with ω hγmω hEω hGω
    have hD_ema : c₄ * α * H ω ≤ ∑ t ∈ Icc 1 K, ∑ j ∈ Icc 1 t, emaProd (fun _ ↦ α) j t *
        optEMAVD f sg x₁ (fun i ↦ ξ i ω) θ ε gHat (fun _ ↦ α) τ j := by
      have hDs : ∑ t ∈ Icc 1 K, optEMAVD f sg x₁ (fun i ↦ ξ i ω) θ ε gHat (fun _ ↦ α) τ t =
          c₄ * α * H ω := by
        dsimp only [H, c₄]; rw [mul_sum]; exact sum_congr rfl fun t _ ↦ by rw [optEMAVD_def]; ring
      rw [← hDs]
      by_cases hK : 1 ≤ K
      · exact (sum_Icc_le_sum_emaProd_and_le hK (fun j _ ↦ by
          rw [optEMAVD_def]; have := (optEMAVGamma_pos sg x₁ (fun i ↦ ξ i ω) θ ε (fun _ ↦ α) τ
            (j - 1)).le; positivity) (fun _ _ _ ↦ ⟨hα0, hα1⟩) (fun _ _ _ _ _ ↦ le_rfl)).1
      · obtain rfl : K = 0 := by omega
        simp
    have hres := sum_Icc_optEMAVGamma_residual_le sg x₁ (fun j ↦ ξ j ω) θ ε hα0 hα1 τ
      (c₀ := θ * gHat ^ 2 / ε) (by positivity) K
    have hlogG : Real.log (Real.exp 1 +
          optEMAVGradEnergy sg x₁ (fun i ↦ ξ i ω) θ ε (fun _ ↦ α) τ K) ≤
        Real.log (Real.exp 1 + gHat ^ 2) * Real.log (Real.exp 1 + (M : ℝ)) := by
      have hG2 : optEMAVGradEnergy sg x₁ (fun i ↦ ξ i ω) θ ε (fun _ ↦ α) τ K ≤ gHat ^ 2 * M :=
        hGω.trans ((mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hKM) (sq_nonneg gHat)).trans_eq
          (mul_comm _ _))
      have hGnn : 0 ≤ optEMAVGradEnergy sg x₁ (fun i ↦ ξ i ω) θ ε (fun _ ↦ α) τ K := by
        rw [optEMAVGradEnergy_eq]; exact optEMAGradEnergy_nonneg ..
      exact (Real.log_le_log (by linarith [Real.exp_pos 1]) (add_le_add le_rfl hG2)).trans
        (log_exp_add_mul_le (sq_nonneg gHat) (Nat.cast_nonneg M))
    have hΦ_eq : ∑ s ∈ Icc 1 K, Φ s ω =
        (L * θ ^ 2 / (2 * ε ^ 2)) * ∑ s ∈ Icc 1 K,
          optEMAVGamma sg x₁ (fun j ↦ ξ j ω) θ ε (fun _ ↦ α) τ s ^ 2 *
            ‖optEMAVM sg x₁ (fun j ↦ ξ j ω) θ ε (fun _ ↦ α) τ s‖ ^ 2 +
        ∑ s ∈ Icc 1 K, ∑ j ∈ Icc 1 s, emaProd (fun _ ↦ α) j s *
          optEMAVE sg x₁ (fun i ↦ ξ i ω) L θ ε gHat (fun _ ↦ α) τ j -
        ∑ s ∈ Icc 1 K, ∑ j ∈ Icc 1 s, emaProd (fun _ ↦ α) j s *
          optEMAVD f sg x₁ (fun i ↦ ξ i ω) θ ε gHat (fun _ ↦ α) τ j +
        ((θ * gHat ^ 2 / ε) * ∑ s ∈ Icc 1 K,
          (optEMAVGamma sg x₁ (fun j ↦ ξ j ω) θ ε (fun _ ↦ α) τ (s - 1) -
            optEMAVGamma sg x₁ (fun j ↦ ξ j ω) θ ε (fun _ ↦ α) τ s) +
          (θ * gHat ^ 2 / ε) * ∑ s ∈ Icc 1 K, ∑ j ∈ Icc 2 s, emaProd (fun _ ↦ α) j s * (1 - α) *
            (optEMAVGamma sg x₁ (fun i ↦ ξ i ω) θ ε (fun _ ↦ α) τ (j - 2) -
              optEMAVGamma sg x₁ (fun i ↦ ξ i ω) θ ε (fun _ ↦ α) τ (j - 1))) := by
      have hterm1 : ∑ s ∈ Icc 1 K, (L * θ ^ 2 / (2 * ε ^ 2)) *
            optEMAVGamma sg x₁ (fun j ↦ ξ j ω) θ ε (fun _ ↦ α) τ s ^ 2 *
            ‖optEMAVM sg x₁ (fun j ↦ ξ j ω) θ ε (fun _ ↦ α) τ s‖ ^ 2 =
          (L * θ ^ 2 / (2 * ε ^ 2)) * ∑ s ∈ Icc 1 K,
            optEMAVGamma sg x₁ (fun j ↦ ξ j ω) θ ε (fun _ ↦ α) τ s ^ 2 *
              ‖optEMAVM sg x₁ (fun j ↦ ξ j ω) θ ε (fun _ ↦ α) τ s‖ ^ 2 := by
        simp_rw [mul_assoc, ← mul_sum]
      have hterm2 : ∑ s ∈ Icc 1 K, ∑ j ∈ Icc 1 s, emaProd (fun _ ↦ α) j s *
            (optEMAVE sg x₁ (fun i ↦ ξ i ω) L θ ε gHat (fun _ ↦ α) τ j -
              optEMAVD f sg x₁ (fun i ↦ ξ i ω) θ ε gHat (fun _ ↦ α) τ j) =
          ∑ s ∈ Icc 1 K, ∑ j ∈ Icc 1 s, emaProd (fun _ ↦ α) j s *
            optEMAVE sg x₁ (fun i ↦ ξ i ω) L θ ε gHat (fun _ ↦ α) τ j -
          ∑ s ∈ Icc 1 K, ∑ j ∈ Icc 1 s, emaProd (fun _ ↦ α) j s *
            optEMAVD f sg x₁ (fun i ↦ ξ i ω) θ ε gHat (fun _ ↦ α) τ j := by
        simp_rw [mul_sub, sum_sub_distrib]
      dsimp only [Φ]
      simp only [sum_add_distrib, hterm1, hterm2, ← mul_sum]
      ring
    have hLnn := hf.nonneg
    have hce := optEMAVCe_nonneg hLnn hθ.le hε.le hα0.le hgHat.le
    have h1 := mul_le_mul_of_nonneg_left hγmω (by positivity : 0 ≤ L * θ ^ 2 / (2 * ε ^ 2))
    have h2 := mul_le_mul_of_nonneg_left hlogG (by positivity :
      0 ≤ L * θ ^ 2 / (2 * ε ^ 2) + optEMAVCe L θ ε α gHat)
    rw [hΦ_eq]; dsimp only [C₂]; linarith
  have hint_Φ : Integrable (fun ω ↦ ∑ s ∈ Icc 1 K, Φ s ω) μ := integrable_finsetSum _ fun s _ ↦
    optEMAV_sum_descent_integrable hf hσ x₁ hIID hθ hε hα0 hα1 hτ0 hτ1 hBG s
  have hint_rhs : Integrable (fun ω ↦ C₂ - c₄ * α * H ω) μ :=
    (integrable_const C₂).sub (hH_int.const_mul (c₄ * α))
  have hmono := integral_mono_ae hint_Φ hint_rhs hae_Φ
  rw [integral_sub (integrable_const C₂) (hH_int.const_mul (c₄ * α)), integral_const,
    Measure.real_def, measure_univ, ENNReal.toReal_one, one_smul, integral_const_mul] at hmono
  dsimp only [H, c₄, C₂] at hmono; linarith

/-- **Lemma `lemma:OptEMAV:G:bound` (expected logarithmic objective growth)**: for fixed
`α ∈ (0, 1]` and `1 ≤ t`, `𝔼[f(x_t) - f_*] ≤ C_f * log (e + t)`. -/
theorem integral_f_sub_optEMAVX_le {n : ℕ} {Ω Ξ : Type*} {mΩ : MeasurableSpace Ω}
    [MeasurableSpace Ξ] {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ}
    {D : Measure Ξ} {f : EuclideanSpace ℝ (Fin n) → ℝ} {L fStar : ℝ}
    (hf : Optimization.IsLipschitzGrad L f) (hfF : IsLowerBounded f fStar)
    {sg : EuclideanSpace ℝ (Fin n) → Ξ → EuclideanSpace ℝ (Fin n)} {σ gHat : ℝ}
    (hσ : IsStochGradOracle f sg D σ) (x₁ : EuclideanSpace ℝ (Fin n)) {ξ : ℕ → Ω → Ξ}
    (hIID : IsAdaptedIIDNoise ξ ℱ μ D) {θ ε α τ : ℝ} (hθ : 0 < θ) (hε : 0 < ε)
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1)
    (hBG : HasBoundedStochGrad
      (fun t ω ↦ optEMAVG sg x₁ (fun j ↦ ξ j ω) θ ε (fun _ ↦ α) τ t) μ gHat)
    {t : ℕ} (ht : 1 ≤ t) :
    ∫ ω, (f (optEMAVX sg x₁ (fun j ↦ ξ j ω) θ ε (fun _ ↦ α) τ t) - fStar) ∂μ ≤
      optEMAVCf (f x₁) fStar L θ ε α gHat * Real.log (Real.exp 1 + t) := by
  have hgHat := (hasBoundedStochGrad_iff.mp hBG).1
  obtain ⟨K, rfl⟩ : ∃ K, t = K + 1 := ⟨t - 1, (Nat.sub_add_cancel ht).symm⟩
  have htel := integral_optEMAV_telescoped_descent_le hf hfF hσ x₁ hIID hθ hε hα0 hα1 hτ0 hτ1
    hBG (Nat.le_succ K)
  have hHnn : 0 ≤ (θ / (2 * (ε + gHat))) * α * ∫ ω, ∑ s ∈ Icc 1 K,
      optEMAVGamma sg x₁ (fun j ↦ ξ j ω) θ ε (fun _ ↦ α) τ (s - 1) *
        ‖gradient f (optEMAVX sg x₁ (fun j ↦ ξ j ω) θ ε (fun _ ↦ α) τ s)‖ ^ 2 ∂μ :=
    mul_nonneg (by positivity) (integral_nonneg fun _ ↦
      sum_nonneg fun _ _ ↦ mul_nonneg (optEMAVGamma_pos ..).le (sq_nonneg _))
  have hf1 : 0 ≤ f x₁ - fStar := sub_nonneg.mpr (isLowerBounded_iff.mp hfF x₁)
  have h1 := le_mul_of_one_le_right (show 0 ≤ (f x₁ - fStar) + (θ * gHat ^ 2 / ε) / α by positivity)
    (one_le_log_exp_add (Nat.cast_nonneg (K + 1))).1
  rw [optEMAVCf_def]; linarith

end ObjectiveGrowth

/-! ### Weighted true-gradient energy bridge (`lemma:bound:sum:nabla`) -/

section WeightedGradEnergyBridge

/-- **Lemma `lemma:bound:sum:nabla` (first part)**: for fixed `α ∈ (0, 1]` and all `T : ℕ`,
`𝔼[∑ t ∈ Icc 1 T, γ_{t-1} * ‖∇f(x_t)‖^2] ≤ C_h * log (e + T)`. -/
theorem integral_optEMAV_weighted_grad_energy_le {n : ℕ} {Ω Ξ : Type*} {mΩ : MeasurableSpace Ω}
    [MeasurableSpace Ξ] {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ}
    {D : Measure Ξ} {f : EuclideanSpace ℝ (Fin n) → ℝ} {L fStar : ℝ}
    (hf : Optimization.IsLipschitzGrad L f) (hfF : IsLowerBounded f fStar)
    {sg : EuclideanSpace ℝ (Fin n) → Ξ → EuclideanSpace ℝ (Fin n)} {σ gHat : ℝ}
    (hσ : IsStochGradOracle f sg D σ) (x₁ : EuclideanSpace ℝ (Fin n)) {ξ : ℕ → Ω → Ξ}
    (hIID : IsAdaptedIIDNoise ξ ℱ μ D) {θ ε α τ : ℝ} (hθ : 0 < θ) (hε : 0 < ε)
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1)
    (hBG : HasBoundedStochGrad
      (fun t ω ↦ optEMAVG sg x₁ (fun j ↦ ξ j ω) θ ε (fun _ ↦ α) τ t) μ gHat)
    (T : ℕ) :
    ∫ ω, ∑ t ∈ Icc 1 T,
        optEMAVGamma sg x₁ (fun j ↦ ξ j ω) θ ε (fun _ ↦ α) τ (t - 1) *
          ‖gradient f (optEMAVX sg x₁ (fun j ↦ ξ j ω) θ ε (fun _ ↦ α) τ t)‖ ^ 2 ∂μ ≤
      optEMAVCh (f x₁) fStar L θ ε α gHat * Real.log (Real.exp 1 + T) := by
  have hgHat := (hasBoundedStochGrad_iff.mp hBG).1
  have htel := integral_optEMAV_telescoped_descent_le hf hfF hσ x₁ hIID hθ hε hα0 hα1 hτ0 hτ1
    hBG (K := T) (M := T) le_rfl
  have hFlow : 0 ≤ ∫ ω, (f (optEMAVX sg x₁ (fun j ↦ ξ j ω) θ ε (fun _ ↦ α) τ (T + 1)) - fStar) ∂μ :=
    integral_nonneg fun _ ↦ sub_nonneg.mpr (isLowerBounded_iff.mp hfF _)
  have hlog := one_le_mul_of_one_le_of_one_le (one_le_log_exp_add (sq_nonneg gHat)).1
    (one_le_log_exp_add (Nat.cast_nonneg T)).1
  have hf1 : 0 ≤ f x₁ - fStar := sub_nonneg.mpr (isLowerBounded_iff.mp hfF x₁)
  have h1 := le_mul_of_one_le_right (show 0 ≤ (f x₁ - fStar) + (θ * gHat ^ 2 / ε) / α by positivity)
    hlog
  have hc4 : 0 < (θ / (2 * (ε + gHat))) * α := by positivity
  have hbd : (θ / (2 * (ε + gHat))) * α * ∫ ω, ∑ t ∈ Icc 1 T,
        optEMAVGamma sg x₁ (fun j ↦ ξ j ω) θ ε (fun _ ↦ α) τ (t - 1) *
          ‖gradient f (optEMAVX sg x₁ (fun j ↦ ξ j ω) θ ε (fun _ ↦ α) τ t)‖ ^ 2 ∂μ ≤
      (optEMAVCe L θ ε α gHat + (f x₁ - fStar) + L * θ ^ 2 / (2 * ε ^ 2) +
        (θ * gHat ^ 2 / ε) / α) *
        (Real.log (Real.exp 1 + gHat ^ 2) * Real.log (Real.exp 1 + T)) := by
    linarith
  refine ((div_le_div_of_nonneg_right hbd hc4.le).trans_eq' ?_).trans_eq ?_
  · field_simp [hc4.ne']
  · rw [optEMAVCh_def]; ring

/-- **Lemma `lemma:bound:sum:nabla` (second part)**: for fixed `α ∈ (0, 1]` and `1 ≤ T`,
`𝔼[√(∑ t ∈ Icc 1 T, ‖∇f(x_t)‖^2)] ≤ C_z * √(𝔼[√(1 + G_T)]) * √(log (e + T))`. -/
theorem integral_sqrt_sum_Icc_norm_grad_optEMAVX_le {n : ℕ} {Ω Ξ : Type*}
    {mΩ : MeasurableSpace Ω} [MeasurableSpace Ξ] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℕ mΩ} {D : Measure Ξ} {f : EuclideanSpace ℝ (Fin n) → ℝ} {L fStar : ℝ}
    (hf : Optimization.IsLipschitzGrad L f) (hfF : IsLowerBounded f fStar)
    {sg : EuclideanSpace ℝ (Fin n) → Ξ → EuclideanSpace ℝ (Fin n)} {σ gHat : ℝ}
    (hσ : IsStochGradOracle f sg D σ) (x₁ : EuclideanSpace ℝ (Fin n)) {ξ : ℕ → Ω → Ξ}
    (hIID : IsAdaptedIIDNoise ξ ℱ μ D) {θ ε α τ : ℝ} (hθ : 0 < θ) (hε : 0 < ε)
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1)
    (hBG : HasBoundedStochGrad
      (fun t ω ↦ optEMAVG sg x₁ (fun j ↦ ξ j ω) θ ε (fun _ ↦ α) τ t) μ gHat)
    {T : ℕ} (hT : 1 ≤ T) :
    ∫ ω, Real.sqrt (∑ t ∈ Icc 1 T,
        ‖gradient f (optEMAVX sg x₁ (fun j ↦ ξ j ω) θ ε (fun _ ↦ α) τ t)‖ ^ 2) ∂μ ≤
      optEMAVCz (f x₁) fStar L θ ε α gHat *
        Real.sqrt (∫ ω, Real.sqrt (1 +
          optEMAVGradEnergy sg x₁ (fun j ↦ ξ j ω) θ ε (fun _ ↦ α) τ T) ∂μ) *
        Real.sqrt (Real.log (Real.exp 1 + T)) := by
  have hgHat := (hasBoundedStochGrad_iff.mp hBG).1
  let A (ω : Ω) := ∑ t ∈ Icc 1 T,
    ‖gradient f (optEMAVX sg x₁ (fun j ↦ ξ j ω) θ ε (fun _ ↦ α) τ t)‖ ^ 2
  let H (ω : Ω) := ∑ t ∈ Icc 1 T, optEMAVGamma sg x₁ (fun j ↦ ξ j ω) θ ε (fun _ ↦ α) τ (t - 1) *
    ‖gradient f (optEMAVX sg x₁ (fun j ↦ ξ j ω) θ ε (fun _ ↦ α) τ t)‖ ^ 2
  let W (ω : Ω) := Real.sqrt (1 + optEMAVGradEnergy sg x₁ (fun j ↦ ξ j ω) θ ε (fun _ ↦ α) τ T)
  obtain ⟨_, hA_int⟩ := optEMAV_grad_sq_sum_meas_int hf hσ x₁ hIID θ ε α τ hBG T
  have hH_meas : Measurable[ℱ T] H := Finset.measurable_sum _ fun t ht ↦
    ((optEMAV_meas hσ x₁ hIID θ ε (fun _ ↦ α) τ (t - 1)).2.2.2.2.2.mono
      (ℱ.mono ((Nat.sub_le t 1).trans (mem_Icc.mp ht).2)) le_rfl).mul
      ((continuous_norm.measurable.comp (hf.continuous_gradient.measurable.comp
        ((optEMAV_meas hσ x₁ hIID θ ε (fun _ ↦ α) τ t).1.mono
          (ℱ.mono (mem_Icc.mp ht).2) le_rfl))).pow_const 2)
  have hW_meas : Measurable[ℱ T] W := Real.continuous_sqrt.measurable.comp
    (measurable_const.add (optEMAV_meas hσ x₁ hIID θ ε (fun _ ↦ α) τ T).2.2.2.1)
  have hgrad_ae := ae_forall_Icc_norm_grad_optEMAVX_le hσ x₁ hIID θ ε α τ hBG T
  have hH_int : Integrable H μ :=
    integrable_of_meas_ae_norm_le (ℱ.le T) hH_meas ((T : ℝ) * gHat ^ 2)
      (hgrad_ae.mono fun ω hω ↦ by
        rw [Real.norm_of_nonneg
          (sum_nonneg fun _ _ ↦ mul_nonneg (optEMAVGamma_pos ..).le (sq_nonneg _))]
        simpa [Nat.card_Icc, nsmul_eq_mul] using sum_le_sum fun t ht ↦ (mul_le_mul
          (optEMAVGamma_le_one ..) (pow_le_pow_left₀ (norm_nonneg _) (hω t ht) 2)
          (sq_nonneg _) zero_le_one).trans_eq (one_mul _))
  have hW_int : Integrable W μ := integrable_of_meas_ae_norm_le (ℱ.le T) hW_meas
    (Real.sqrt (1 + (T : ℝ) * gHat ^ 2)) ((ae_optEMAVGradEnergy_le hBG T).mono fun ω hω ↦ by
      rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]; exact Real.sqrt_le_sqrt (by linarith))
  have hpt : ∀ ω, Real.sqrt (A ω) ≤ Real.sqrt (H ω) * Real.sqrt (W ω) := fun ω ↦ by
    have hHnn : 0 ≤ H ω := sum_nonneg fun _ _ ↦ mul_nonneg (optEMAVGamma_pos ..).le (sq_nonneg _)
    have hγA : optEMAVGamma sg x₁ (fun j ↦ ξ j ω) θ ε (fun _ ↦ α) τ T * A ω ≤ H ω := by
      dsimp only [A, H]; rw [mul_sum]
      exact sum_le_sum fun t ht ↦ mul_le_mul_of_nonneg_right
        (optEMAVGamma_antitone _ _ _ _ _ _ _ ((Nat.sub_le t 1).trans (mem_Icc.mp ht).2))
        (sq_nonneg _)
    have hMnn : 0 ≤ optEMAVMNormSum sg x₁ (fun j ↦ ξ j ω) θ ε (fun _ ↦ α) τ T := by
      rw [optEMAVMNormSum_eq]; exact optEMAMNormSum_nonneg ..
    have hMG : optEMAVMNormSum sg x₁ (fun j ↦ ξ j ω) θ ε (fun _ ↦ α) τ T ≤
        optEMAVGradEnergy sg x₁ (fun j ↦ ξ j ω) θ ε (fun _ ↦ α) τ T := by
      have h := sum_Icc_norm_optEMAVM_sq_le sg x₁ (fun j ↦ ξ j ω) θ ε (fun _ ↦ α) τ hT
        (fun _ _ _ ↦ ⟨hα0, hα1⟩) (fun _ _ _ _ _ ↦ le_rfl)
      rw [div_self hα0.ne', one_mul] at h
      simpa only [optEMAVMNormSum_eq, optEMAMNormSum_eq_sum, optEMAVGradEnergy_eq,
        optEMAGradEnergy_eq_gradEnergy, gradEnergy_def, optEMAVM_eq, optEMAVG_eq] using h
    have hrtM : 0 < Real.sqrt (1 + optEMAVMNormSum sg x₁ (fun j ↦ ξ j ω) θ ε (fun _ ↦ α) τ T) :=
      Real.sqrt_pos.mpr (by linarith)
    rw [optEMAVGamma_eq_inv_sqrt, one_div_mul_eq_div, div_le_iff₀ hrtM] at hγA
    exact (Real.sqrt_le_sqrt (hγA.trans (mul_le_mul_of_nonneg_left
      (Real.sqrt_le_sqrt (by linarith)) hHnn))).trans_eq (Real.sqrt_mul hHnn _)
  have hRHS_int : Integrable (fun ω ↦ Real.sqrt (H ω) * Real.sqrt (W ω)) μ := by
    refine ((hH_int.add hW_int).div_const 2).mono' (((Real.continuous_sqrt.measurable.comp
      hH_meas).mul (Real.continuous_sqrt.measurable.comp hW_meas)).mono (ℱ.le T)
      le_rfl).aestronglyMeasurable (ae_of_all _ fun ω ↦ ?_)
    change ‖Real.sqrt (H ω) * Real.sqrt (W ω)‖ ≤ (H ω + W ω) / 2
    have hHnn : 0 ≤ H ω := sum_nonneg fun _ _ ↦ mul_nonneg (optEMAVGamma_pos ..).le (sq_nonneg _)
    rw [Real.norm_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))]
    nlinarith [sq_nonneg (Real.sqrt (H ω) - Real.sqrt (W ω)),
      Real.sq_sqrt hHnn, Real.sq_sqrt (Real.sqrt_nonneg _ : 0 ≤ W ω)]
  have hCS := integral_sqrt_mul_sqrt_le
    (hH_meas.mono (ℱ.le T) le_rfl).stronglyMeasurable.aestronglyMeasurable
    (hW_meas.mono (ℱ.le T) le_rfl).stronglyMeasurable.aestronglyMeasurable
    (ae_of_all _ fun _ ↦ sum_nonneg fun _ _ ↦ mul_nonneg (optEMAVGamma_pos ..).le (sq_nonneg _))
    (ae_of_all _ fun _ ↦ Real.sqrt_nonneg _) hH_int hW_int
  have hHbd :=
    integral_optEMAV_weighted_grad_energy_le hf hfF hσ x₁ hIID hθ hε hα0 hα1 hτ0 hτ1 hBG T
  have hCh := optEMAVCh_nonneg (isLowerBounded_iff.mp hfF x₁) hf.nonneg hθ.le hε.le hα0.le hgHat.le
  calc ∫ ω, Real.sqrt (A ω) ∂μ
      ≤ ∫ ω, Real.sqrt (H ω) * Real.sqrt (W ω) ∂μ := integral_mono hA_int hRHS_int hpt
    _ ≤ Real.sqrt (∫ ω, H ω ∂μ) * Real.sqrt (∫ ω, W ω ∂μ) := hCS
    _ ≤ Real.sqrt (optEMAVCh (f x₁) fStar L θ ε α gHat * Real.log (Real.exp 1 + T)) *
          Real.sqrt (∫ ω, W ω ∂μ) :=
        mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hHbd) (Real.sqrt_nonneg _)
    _ = optEMAVCz (f x₁) fStar L θ ε α gHat * Real.sqrt (∫ ω, W ω ∂μ) *
          Real.sqrt (Real.log (Real.exp 1 + T)) := by
        rw [Real.sqrt_mul hCh, ← optEMAVCz_def]; ring

end WeightedGradEnergyBridge

/-! ### Convergence rate theorems (`the:it:EMA:V`) -/

section ConvergenceRate

/-- **Theorem `the:it:EMA:V` (explicit non-asymptotic rate)**: for fixed `α ∈ (0, 1]` and `1 ≤ T`,
`𝔼[(1/T) ∑_{t=1}^T ‖∇f(x_t)‖] ≤ C_z(2+3 C_z) T^{-1/2} log(e+T) + 2 C_z √σ T^{-1/4} √(log(e+T))`. -/
theorem optEMAV_convergence_explicit {n : ℕ} {Ω Ξ : Type*} {mΩ : MeasurableSpace Ω}
    [MeasurableSpace Ξ] {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ}
    {D : Measure Ξ} {f : EuclideanSpace ℝ (Fin n) → ℝ} {L fStar : ℝ}
    (hf : Optimization.IsLipschitzGrad L f) (hfF : IsLowerBounded f fStar)
    {sg : EuclideanSpace ℝ (Fin n) → Ξ → EuclideanSpace ℝ (Fin n)} {σ gHat : ℝ}
    (hσ : IsStochGradOracle f sg D σ) (x₁ : EuclideanSpace ℝ (Fin n)) {ξ : ℕ → Ω → Ξ}
    (hIID : IsAdaptedIIDNoise ξ ℱ μ D) {θ ε α τ : ℝ} (hθ : 0 < θ) (hε : 0 < ε)
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1)
    (hBG : HasBoundedStochGrad
      (fun t ω ↦ optEMAVG sg x₁ (fun j ↦ ξ j ω) θ ε (fun _ ↦ α) τ t) μ gHat)
    {T : ℕ} (hT : 1 ≤ T) :
    ∫ ω, (T : ℝ)⁻¹ * ∑ t ∈ Icc 1 T,
        ‖gradient f (optEMAVX sg x₁ (fun j ↦ ξ j ω) θ ε (fun _ ↦ α) τ t)‖ ∂μ ≤
      optEMAVCz (f x₁) fStar L θ ε α gHat * (2 + 3 * optEMAVCz (f x₁) fStar L θ ε α gHat) *
          ((T : ℝ) ^ (-(1 / 2 : ℝ)) * Real.log (Real.exp 1 + T)) +
        2 * optEMAVCz (f x₁) fStar L θ ε α gHat *
          (Real.sqrt σ * (T : ℝ) ^ (-(1 / 4 : ℝ)) * Real.sqrt (Real.log (Real.exp 1 + T))) := by
  have hgHat := (hasBoundedStochGrad_iff.mp hBG).1; have hσ_nn := (isStochGradOracle_iff.mp hσ).1
  let A (ω : Ω) := ∑ t ∈ Icc 1 T,
    ‖gradient f (optEMAVX sg x₁ (fun j ↦ ξ j ω) θ ε (fun _ ↦ α) τ t)‖ ^ 2
  let N (ω : Ω) := ∑ t ∈ Icc 1 T, ‖optEMAVG sg x₁ (fun j ↦ ξ j ω) θ ε (fun _ ↦ α) τ t -
    gradient f (optEMAVX sg x₁ (fun j ↦ ξ j ω) θ ε (fun _ ↦ α) τ t)‖ ^ 2
  let G (ω : Ω) := optEMAVGradEnergy sg x₁ (fun j ↦ ξ j ω) θ ε (fun _ ↦ α) τ T
  let Z := ∫ ω, Real.sqrt (1 + G ω) ∂μ; let S := ∫ ω, Real.sqrt (A ω) ∂μ
  let C_z := optEMAVCz (f x₁) fStar L θ ε α gHat
  have hS_bd : S ≤ C_z * Real.sqrt Z * Real.sqrt (Real.log (Real.exp 1 + T)) :=
    integral_sqrt_sum_Icc_norm_grad_optEMAVX_le hf hfF hσ x₁ hIID hθ hε hα0 hα1 hτ0 hτ1 hBG hT
  obtain ⟨_, hsqrtA_int⟩ := optEMAV_grad_sq_sum_meas_int hf hσ x₁ hIID θ ε α τ hBG T
  have hG_meas : Measurable[ℱ T] G := (optEMAV_meas hσ x₁ hIID θ ε (fun _ ↦ α) τ T).2.2.2.1
  have hdiff_m : ∀ t ∈ Icc 1 T, Measurable[ℱ T] (fun ω ↦
      optEMAVG sg x₁ (fun j ↦ ξ j ω) θ ε (fun _ ↦ α) τ t -
        gradient f (optEMAVX sg x₁ (fun j ↦ ξ j ω) θ ε (fun _ ↦ α) τ t)) := fun t ht ↦
    ((optEMAV_meas hσ x₁ hIID θ ε (fun _ ↦ α) τ t).2.2.1.mono (ℱ.mono (mem_Icc.mp ht).2)
      le_rfl).sub (hf.continuous_gradient.measurable.comp
        ((optEMAV_meas hσ x₁ hIID θ ε (fun _ ↦ α) τ t).1.mono (ℱ.mono (mem_Icc.mp ht).2) le_rfl))
  have hN_meas : Measurable[ℱ T] N := Finset.measurable_sum _ fun t ht ↦
    (continuous_norm.measurable.comp (hdiff_m t ht)).pow_const 2
  have hgrad_ae := ae_forall_Icc_norm_grad_optEMAVX_le hσ x₁ hIID θ ε α τ hBG T
  have hsqrtG_int : Integrable (fun ω ↦ Real.sqrt (1 + G ω)) μ :=
    integrable_of_meas_ae_norm_le (ℱ.le T) (Real.continuous_sqrt.measurable.comp
      (measurable_const.add hG_meas)) (Real.sqrt (1 + (T : ℝ) * gHat ^ 2))
      ((ae_optEMAVGradEnergy_le hBG T).mono fun ω hω ↦ by
        rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]; exact Real.sqrt_le_sqrt (by linarith))
  have hsqrtN_L2 : MemLp (fun ω ↦ Real.sqrt (N ω)) 2 μ := by
    refine MemLp.of_bound ((Real.continuous_sqrt.measurable.comp hN_meas).mono
      (ℱ.le T) le_rfl).stronglyMeasurable.aestronglyMeasurable
      (Real.sqrt ((T : ℝ) * (2 * gHat) ^ 2)) ?_
    filter_upwards [ae_forall_Icc_norm_optEMAVG_le hBG T, hgrad_ae] with ω hgω hgfω
    rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    exact Real.sqrt_le_sqrt ((sum_le_sum fun t ht ↦
      pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans
        ((add_le_add (hgω t (mem_Icc.mp ht).1 (mem_Icc.mp ht).2) (hgfω t ht)).trans_eq
          (two_mul gHat).symm)) 2).trans_eq (by simp [Nat.card_Icc, nsmul_eq_mul]))
  have hsqrtN_int := hsqrtN_L2.integrable one_le_two
  have hN_int : ∀ t ∈ Icc 1 T, Integrable (fun ω ↦
      ‖optEMAVG sg x₁ (fun j ↦ ξ j ω) θ ε (fun _ ↦ α) τ t -
        gradient f (optEMAVX sg x₁ (fun j ↦ ξ j ω) θ ε (fun _ ↦ α) τ t)‖ ^ 2) μ := fun t ht ↦ by
    refine integrable_of_meas_ae_norm_le (ℱ.le T)
      ((continuous_norm.measurable.comp (hdiff_m t ht)).pow_const 2) ((2 * gHat) ^ 2) ?_
    filter_upwards [ae_forall_Icc_norm_optEMAVG_le hBG T, hgrad_ae] with ω hgω hgfω
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans
      ((add_le_add (hgω t (mem_Icc.mp ht).1 (mem_Icc.mp ht).2) (hgfω t ht)).trans_eq
        (two_mul gHat).symm)) 2
  have hnoise_bd : ∫ ω, Real.sqrt (N ω) ∂μ ≤ σ * Real.sqrt T := by
    have h1 := MeasureTheory.integral_le_sqrt_integral_sq hsqrtN_L2
    rw [integral_congr_ae (ae_of_all _ fun ω ↦ Real.sq_sqrt (sum_nonneg fun _ _ ↦ sq_nonneg _))]
      at h1
    have hN_le : ∫ ω, N ω ∂μ ≤ (T : ℝ) * σ ^ 2 := by
      dsimp only [N]; rw [integral_finsetSum _ hN_int]
      obtain ⟨hαm, hβm, hγm⟩ := optEMAV_measurable_rules (fun _ : ℕ ↦ α)
      have hBG' : HasBoundedStochGrad (fun t ω ↦ optEMAG sg x₁ (fun j ↦ ξ j ω) θ ε τ
          (fun k _ ↦ α) (fun _ r ↦ r) optEMAVGammaRule t) μ gHat :=
        hasBoundedStochGrad_iff.mpr ⟨(hasBoundedStochGrad_iff.mp hBG).1, fun t ht ↦ by
          simpa only [← optEMAVG_eq] using (hasBoundedStochGrad_iff.mp hBG).2 t ht⟩
      refine (sum_le_sum (g := fun _ ↦ σ ^ 2) fun t ht ↦ ?_).trans_eq (by simp)
      simpa only [optEMAVG_eq, optEMAVX_eq] using
        integral_norm_optEMANoise_sq_le hf hσ x₁ hIID θ ε τ hαm hβm hγm hBG'
          (mem_Icc.mp ht).1
    exact h1.trans ((Real.sqrt_le_sqrt hN_le).trans_eq
      (by rw [Real.sqrt_mul (Nat.cast_nonneg T), Real.sqrt_sq hσ_nn, mul_comm]))
  have hZ_pt : ∀ ω, Real.sqrt (1 + G ω) ≤
      1 + Real.sqrt 2 * Real.sqrt (A ω) + Real.sqrt 2 * Real.sqrt (N ω) := fun ω ↦ by
    have hGe : G ω =
        ∑ t ∈ Icc 1 T, ‖optEMAVG sg x₁ (fun j ↦ ξ j ω) θ ε (fun _ ↦ α) τ t‖ ^ 2 := by
      dsimp only [G]; rw [optEMAVGradEnergy_eq, optEMAGradEnergy_eq_gradEnergy, gradEnergy_def]
      simp_rw [optEMAVG_eq]
    have hG_le : 1 + G ω ≤ 1 + (2 * A ω + 2 * N ω) := by
      rw [hGe]
      have hsum :
          ∑ t ∈ Icc 1 T, ‖optEMAVG sg x₁ (fun j ↦ ξ j ω) θ ε (fun _ ↦ α) τ t‖ ^ 2 ≤
            2 * A ω + 2 * N ω := by
        dsimp only [A, N]; rw [mul_sum, mul_sum, ← sum_add_distrib]
        refine sum_le_sum fun t _ ↦ ?_
        simpa [add_sub_cancel] using norm_add_sq_le_two_norm_sq
          (gradient f (optEMAVX sg x₁ (fun j ↦ ξ j ω) θ ε (fun _ ↦ α) τ t))
          (optEMAVG sg x₁ (fun j ↦ ξ j ω) θ ε (fun _ ↦ α) τ t -
            gradient f (optEMAVX sg x₁ (fun j ↦ ξ j ω) θ ε (fun _ ↦ α) τ t))
      linarith
    have hAnn : 0 ≤ A ω := sum_nonneg fun _ _ ↦ sq_nonneg _
    have hNnn : 0 ≤ N ω := sum_nonneg fun _ _ ↦ sq_nonneg _
    calc Real.sqrt (1 + G ω)
        ≤ Real.sqrt (1 + (2 * A ω + 2 * N ω)) := Real.sqrt_le_sqrt hG_le
      _ ≤ Real.sqrt 1 + Real.sqrt (2 * A ω + 2 * N ω) := sqrt_add_le zero_le_one (by positivity)
      _ ≤ 1 + (Real.sqrt (2 * A ω) + Real.sqrt (2 * N ω)) := by
            rw [Real.sqrt_one]
            exact add_le_add le_rfl (sqrt_add_le (by positivity) (by positivity))
      _ = 1 + Real.sqrt 2 * Real.sqrt (A ω) + Real.sqrt 2 * Real.sqrt (N ω) := by
            rw [Real.sqrt_mul zero_le_two, Real.sqrt_mul zero_le_two]; ring
  have hZ_ineq : Z ≤ Real.sqrt 2 * C_z * Real.sqrt (Real.log (Real.exp 1 + T)) * Real.sqrt Z +
      (1 + Real.sqrt 2 * (σ * Real.sqrt T)) := by
    have hint1 : Integrable (fun ω ↦ 1 + Real.sqrt 2 * Real.sqrt (A ω)) μ :=
      (integrable_const 1).add (hsqrtA_int.const_mul (Real.sqrt 2))
    have hint_rhs : Integrable (fun ω ↦
        (1 + Real.sqrt 2 * Real.sqrt (A ω)) + Real.sqrt 2 * Real.sqrt (N ω)) μ :=
      hint1.add (hsqrtN_int.const_mul (Real.sqrt 2))
    have hmono : Z ≤ ∫ ω, ((1 + Real.sqrt 2 * Real.sqrt (A ω)) +
        Real.sqrt 2 * Real.sqrt (N ω)) ∂μ := integral_mono hsqrtG_int hint_rhs hZ_pt
    have heq1 : ∫ ω, ((1 + Real.sqrt 2 * Real.sqrt (A ω)) + Real.sqrt 2 * Real.sqrt (N ω)) ∂μ =
        ∫ ω, (1 + Real.sqrt 2 * Real.sqrt (A ω)) ∂μ +
          ∫ ω, Real.sqrt 2 * Real.sqrt (N ω) ∂μ := by
      have := integral_add hint1 (hsqrtN_int.const_mul (Real.sqrt 2))
      simpa only [Pi.add_apply, smul_eq_mul] using this
    have heq2 : ∫ ω, (1 + Real.sqrt 2 * Real.sqrt (A ω)) ∂μ =
        1 + Real.sqrt 2 * S := by
      have := integral_add (integrable_const (1 : ℝ)) (hsqrtA_int.const_mul (Real.sqrt 2))
      simp only [smul_eq_mul, integral_const, Measure.real_def, measure_univ,
        ENNReal.toReal_one, one_mul, integral_const_mul] at this
      exact this
    have heq3 : ∫ ω, Real.sqrt 2 * Real.sqrt (N ω) ∂μ =
        Real.sqrt 2 * ∫ ω, Real.sqrt (N ω) ∂μ :=
      integral_const_mul _ _
    have hS1 := mul_le_mul_of_nonneg_left hS_bd (Real.sqrt_nonneg 2)
    have hN1 := mul_le_mul_of_nonneg_left hnoise_bd (Real.sqrt_nonneg 2)
    linarith
  have hZnn : 0 ≤ Z := integral_nonneg fun _ ↦ Real.sqrt_nonneg _
  have hCznn : 0 ≤ C_z := optEMAVCz_nonneg ..
  have hlogT := (one_le_log_exp_add (Nat.cast_nonneg T)).1
  have hZ_bd : Z ≤ (2 + 8 * C_z ^ 2) * Real.log (Real.exp 1 + T) +
      2 * Real.sqrt 2 * σ * Real.sqrt T := by
    refine (le_quad_of_le_mul_sqrt_add hZnn hZ_ineq).trans (max_le ?_ ?_)
    · have heq : 4 * (Real.sqrt 2 * C_z * Real.sqrt (Real.log (Real.exp 1 + T))) ^ 2 =
          8 * C_z ^ 2 * Real.log (Real.exp 1 + T) := by
        rw [mul_pow, mul_pow, Real.sq_sqrt zero_le_two, Real.sq_sqrt (by linarith)]; ring
      rw [heq]; have h1 : 0 ≤ 2 * Real.log (Real.exp 1 + (T : ℝ)) := by linarith
      have h2 : 0 ≤ 2 * Real.sqrt 2 * σ * Real.sqrt T := by positivity
      linarith
    · have h2le : (2 : ℝ) ≤ 2 * Real.log (Real.exp 1 + (T : ℝ)) := by linarith
      have ht : 0 ≤ 8 * C_z ^ 2 * Real.log (Real.exp 1 + (T : ℝ)) := by positivity
      linarith
  have hS_final : S ≤ C_z * (2 + 3 * C_z) * Real.log (Real.exp 1 + T) +
      2 * C_z * Real.sqrt σ * (T : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt (Real.log (Real.exp 1 + T)) := by
    have h1 := (Real.sqrt_le_sqrt hZ_bd).trans (sqrt_add_le (by positivity) (by positivity))
    have h2 : Real.sqrt ((2 + 8 * C_z ^ 2) * Real.log (Real.exp 1 + T)) ≤
        (2 + 3 * C_z) * Real.sqrt (Real.log (Real.exp 1 + T)) := by
      rw [Real.sqrt_mul (by positivity)]
      exact mul_le_mul_of_nonneg_right (Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith⟩)
        (Real.sqrt_nonneg _)
    have hrt2 : Real.sqrt 2 ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
    have h2rt2 : Real.sqrt (2 * Real.sqrt 2) ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith⟩
    have hT14 : Real.sqrt (Real.sqrt (T : ℝ)) = (T : ℝ) ^ (1 / 4 : ℝ) := by
      rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul (Nat.cast_nonneg T)]; norm_num
    have h3 : Real.sqrt (2 * Real.sqrt 2 * σ * Real.sqrt T) ≤
        2 * Real.sqrt σ * (T : ℝ) ^ (1 / 4 : ℝ) := by
      rw [show 2 * Real.sqrt 2 * σ * Real.sqrt T = (2 * Real.sqrt 2) * (σ * Real.sqrt T) by ring,
        Real.sqrt_mul (by positivity), Real.sqrt_mul hσ_nn, hT14]
      exact (mul_le_mul_of_nonneg_right h2rt2 (by positivity)).trans_eq (by ring)
    calc S ≤ C_z * Real.sqrt Z * Real.sqrt (Real.log (Real.exp 1 + T)) := hS_bd
      _ ≤ C_z * ((2 + 3 * C_z) * Real.sqrt (Real.log (Real.exp 1 + T)) +
            2 * Real.sqrt σ * (T : ℝ) ^ (1 / 4 : ℝ)) * Real.sqrt (Real.log (Real.exp 1 + T)) := by
          have hrtZ : Real.sqrt Z ≤ (2 + 3 * C_z) * Real.sqrt (Real.log (Real.exp 1 + T)) +
              2 * Real.sqrt σ * (T : ℝ) ^ (1 / 4 : ℝ) := by linarith
          gcongr
      _ = C_z * (2 + 3 * C_z) * (Real.sqrt (Real.log (Real.exp 1 + T)) ^ 2) +
            2 * C_z * Real.sqrt σ * (T : ℝ) ^ (1 / 4 : ℝ) *
              Real.sqrt (Real.log (Real.exp 1 + T)) := by ring
      _ = _ := by rw [Real.sq_sqrt (by linarith)]
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have havg_int : Integrable (fun ω ↦ (T : ℝ)⁻¹ * ∑ t ∈ Icc 1 T,
      ‖gradient f (optEMAVX sg x₁ (fun j ↦ ξ j ω) θ ε (fun _ ↦ α) τ t)‖) μ :=
    integrable_of_meas_ae_norm_le (ℱ.le T) (measurable_const.mul (Finset.measurable_sum _ fun t ht ↦
      continuous_norm.measurable.comp (hf.continuous_gradient.measurable.comp
        ((optEMAV_meas hσ x₁ hIID θ ε (fun _ ↦ α) τ t).1.mono (ℱ.mono (mem_Icc.mp ht).2)
          le_rfl)))) gHat (hgrad_ae.mono fun ω hω ↦ by
      rw [Real.norm_of_nonneg (mul_nonneg (inv_nonneg.mpr hT_pos.le)
        (sum_nonneg fun _ _ ↦ norm_nonneg _))]
      have hs : ∑ t ∈ Icc 1 T,
          ‖gradient f (optEMAVX sg x₁ (fun j ↦ ξ j ω) θ ε (fun _ ↦ α) τ t)‖ ≤ (T : ℝ) * gHat := by
        simpa [Nat.card_Icc, nsmul_eq_mul] using sum_le_sum fun t ht ↦ hω t ht
      exact (mul_le_mul_of_nonneg_left hs (inv_nonneg.mpr hT_pos.le)).trans_eq
        (by field_simp [hT_pos.ne']))
  have hpt_avg : ∀ ω, (T : ℝ)⁻¹ * ∑ t ∈ Icc 1 T,
        ‖gradient f (optEMAVX sg x₁ (fun j ↦ ξ j ω) θ ε (fun _ ↦ α) τ t)‖ ≤
      (T : ℝ)⁻¹ * Real.sqrt T * Real.sqrt (A ω) := fun ω ↦ by
    have hcs := sq_sum_le_card_mul_sum_sq (s := Icc 1 T)
      (f := fun t ↦ ‖gradient f (optEMAVX sg x₁ (fun j ↦ ξ j ω) θ ε (fun _ ↦ α) τ t)‖)
    simp only [Nat.card_Icc, Nat.add_sub_cancel] at hcs
    have hrt := Real.sqrt_le_sqrt hcs
    rw [Real.sqrt_sq (sum_nonneg fun _ _ ↦ norm_nonneg _), Real.sqrt_mul (Nat.cast_nonneg T)] at hrt
    exact (mul_le_mul_of_nonneg_left hrt (inv_nonneg.mpr hT_pos.le)).trans_eq (by ring)
  have hmono_avg := integral_mono havg_int (hsqrtA_int.const_mul ((T : ℝ)⁻¹ * Real.sqrt T)) hpt_avg
  rw [integral_const_mul ((T : ℝ)⁻¹ * Real.sqrt T)] at hmono_avg
  have hhalf : (T : ℝ)⁻¹ * Real.sqrt T = (T : ℝ) ^ (-(1 / 2 : ℝ)) := by
    rw [← Real.rpow_neg_one, Real.sqrt_eq_rpow, ← Real.rpow_add hT_pos]; norm_num
  have hqtr : (T : ℝ) ^ (-(1 / 2 : ℝ)) * (T : ℝ) ^ (1 / 4 : ℝ) = (T : ℝ) ^ (-(1 / 4 : ℝ)) := by
    rw [← Real.rpow_add hT_pos]; norm_num
  calc ∫ ω, (T : ℝ)⁻¹ * ∑ t ∈ Icc 1 T,
        ‖gradient f (optEMAVX sg x₁ (fun j ↦ ξ j ω) θ ε (fun _ ↦ α) τ t)‖ ∂μ
      ≤ ((T : ℝ)⁻¹ * Real.sqrt T) * S := hmono_avg
    _ = (T : ℝ) ^ (-(1 / 2 : ℝ)) * S := by rw [hhalf]
    _ ≤ (T : ℝ) ^ (-(1 / 2 : ℝ)) * (C_z * (2 + 3 * C_z) * Real.log (Real.exp 1 + T) +
          2 * C_z * Real.sqrt σ * (T : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt (Real.log (Real.exp 1 + T))) :=
        mul_le_mul_of_nonneg_left hS_final (Real.rpow_nonneg hT_pos.le _)
    _ = C_z * (2 + 3 * C_z) * ((T : ℝ) ^ (-(1 / 2 : ℝ)) * Real.log (Real.exp 1 + T)) +
          2 * C_z * (Real.sqrt σ * ((T : ℝ) ^ (-(1 / 2 : ℝ)) * (T : ℝ) ^ (1 / 4 : ℝ)) *
            Real.sqrt (Real.log (Real.exp 1 + T))) := by ring
    _ = _ := by rw [hqtr]

/-- **Theorem `the:it:EMA:V` (big-O existential-constant form)**: there exist `C₀, C₁ ≥ 0`
independent of `T` and `σ` such that for all `1 ≤ T`,
`𝔼[(1/T) ∑_{t=1}^T ‖∇f(x_t)‖] ≤ C₀ T^{-1/2} log(e+T) + C₁ √σ T^{-1/4} √(log(e+T))`. -/
theorem optEMAV_convergence_bigO {n : ℕ} {Ω Ξ : Type*} {mΩ : MeasurableSpace Ω}
    [MeasurableSpace Ξ] {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ}
    {D : Measure Ξ} {f : EuclideanSpace ℝ (Fin n) → ℝ} {L fStar : ℝ}
    (hf : Optimization.IsLipschitzGrad L f) (hfF : IsLowerBounded f fStar)
    {sg : EuclideanSpace ℝ (Fin n) → Ξ → EuclideanSpace ℝ (Fin n)} {σ gHat : ℝ}
    (hσ : IsStochGradOracle f sg D σ) (x₁ : EuclideanSpace ℝ (Fin n)) {ξ : ℕ → Ω → Ξ}
    (hIID : IsAdaptedIIDNoise ξ ℱ μ D) {θ ε α τ : ℝ} (hθ : 0 < θ) (hε : 0 < ε)
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1)
    (hBG : HasBoundedStochGrad
      (fun t ω ↦ optEMAVG sg x₁ (fun j ↦ ξ j ω) θ ε (fun _ ↦ α) τ t) μ gHat) :
    ∃ C₀ C₁ : ℝ, 0 ≤ C₀ ∧ 0 ≤ C₁ ∧ ∀ T : ℕ, 1 ≤ T →
      ∫ ω, (T : ℝ)⁻¹ * ∑ t ∈ Icc 1 T,
          ‖gradient f (optEMAVX sg x₁ (fun j ↦ ξ j ω) θ ε (fun _ ↦ α) τ t)‖ ∂μ ≤
        C₀ * ((T : ℝ) ^ (-(1 / 2 : ℝ)) * Real.log (Real.exp 1 + T)) +
          C₁ * (Real.sqrt σ * (T : ℝ) ^ (-(1 / 4 : ℝ)) * Real.sqrt (Real.log (Real.exp 1 + T))) :=
  ⟨optEMAVCz (f x₁) fStar L θ ε α gHat * (2 + 3 * optEMAVCz (f x₁) fStar L θ ε α gHat),
    2 * optEMAVCz (f x₁) fStar L θ ε α gHat,
    by have := optEMAVCz_nonneg (f x₁) fStar L θ ε α gHat; positivity,
    by have := optEMAVCz_nonneg (f x₁) fStar L θ ε α gHat; positivity,
    fun _ hT ↦ optEMAV_convergence_explicit hf hfF hσ x₁ hIID hθ hε hα0 hα1 hτ0 hτ1 hBG hT⟩

/-- **Theorem `the:it:EMA:V` (zero-noise rate)**: when `σ = 0`, OptEMA-V recovers the
nearly deterministic rate `C_z * (2 + 3 * C_z) * T^{-1/2} log (e + T)`. -/
theorem optEMAV_zero_noise_rate {n : ℕ} {Ω Ξ : Type*} {mΩ : MeasurableSpace Ω}
    [MeasurableSpace Ξ] {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ}
    {D : Measure Ξ} {f : EuclideanSpace ℝ (Fin n) → ℝ} {L fStar : ℝ}
    (hf : Optimization.IsLipschitzGrad L f) (hfF : IsLowerBounded f fStar)
    {sg : EuclideanSpace ℝ (Fin n) → Ξ → EuclideanSpace ℝ (Fin n)} {gHat : ℝ}
    (hσ : IsStochGradOracle f sg D 0) (x₁ : EuclideanSpace ℝ (Fin n)) {ξ : ℕ → Ω → Ξ}
    (hIID : IsAdaptedIIDNoise ξ ℱ μ D) {θ ε α τ : ℝ} (hθ : 0 < θ) (hε : 0 < ε)
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1)
    (hBG : HasBoundedStochGrad
      (fun t ω ↦ optEMAVG sg x₁ (fun j ↦ ξ j ω) θ ε (fun _ ↦ α) τ t) μ gHat)
    {T : ℕ} (hT : 1 ≤ T) :
    ∫ ω, (T : ℝ)⁻¹ * ∑ t ∈ Icc 1 T,
        ‖gradient f (optEMAVX sg x₁ (fun j ↦ ξ j ω) θ ε (fun _ ↦ α) τ t)‖ ∂μ ≤
      optEMAVCz (f x₁) fStar L θ ε α gHat * (2 + 3 * optEMAVCz (f x₁) fStar L θ ε α gHat) *
        ((T : ℝ) ^ (-(1 / 2 : ℝ)) * Real.log (Real.exp 1 + T)) := by
  simpa using optEMAV_convergence_explicit hf hfF hσ x₁ hIID hθ hε hα0 hα1 hτ0 hτ1 hBG hT

/-- **Theorem `the:it:EMA:V` (random-output convergence)**: if `R` is uniformly distributed on
`{1, ..., T}` (`1 ≤ T`) and independent of `ℱ T`, then `𝔼[‖∇f(x_R)‖]` satisfies the same
noise-adaptive upper bound. -/
theorem optEMAV_random_output_convergence {n : ℕ} {Ω Ξ : Type*} {mΩ : MeasurableSpace Ω}
    [MeasurableSpace Ξ] {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ}
    {D : Measure Ξ} {f : EuclideanSpace ℝ (Fin n) → ℝ} {L fStar : ℝ}
    (hf : Optimization.IsLipschitzGrad L f) (hfF : IsLowerBounded f fStar)
    {sg : EuclideanSpace ℝ (Fin n) → Ξ → EuclideanSpace ℝ (Fin n)} {σ gHat : ℝ}
    (hσ : IsStochGradOracle f sg D σ) (x₁ : EuclideanSpace ℝ (Fin n)) {ξ : ℕ → Ω → Ξ}
    (hIID : IsAdaptedIIDNoise ξ ℱ μ D) {θ ε α τ : ℝ} (hθ : 0 < θ) (hε : 0 < ε)
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1)
    (hBG : HasBoundedStochGrad
      (fun t ω ↦ optEMAVG sg x₁ (fun j ↦ ξ j ω) θ ε (fun _ ↦ α) τ t) μ gHat)
    {T : ℕ} (hT : 1 ≤ T) {R : Ω → ℕ} (hR : Measurable[mΩ] R)
    (hR_indep : Indep (MeasurableSpace.comap R inferInstance) (ℱ T) μ)
    (hR_unif : ∀ t ∈ Icc 1 T, μ.real {ω | R ω = t} = (T : ℝ)⁻¹) :
    ∫ ω, ‖gradient f (optEMAVX sg x₁ (fun j ↦ ξ j ω) θ ε (fun _ ↦ α) τ (R ω))‖ ∂μ ≤
      optEMAVCz (f x₁) fStar L θ ε α gHat * (2 + 3 * optEMAVCz (f x₁) fStar L θ ε α gHat) *
          ((T : ℝ) ^ (-(1 / 2 : ℝ)) * Real.log (Real.exp 1 + T)) +
        2 * optEMAVCz (f x₁) fStar L θ ε α gHat *
          (Real.sqrt σ * (T : ℝ) ^ (-(1 / 4 : ℝ)) * Real.sqrt (Real.log (Real.exp 1 + T))) := by
  let φ (t : ℕ) (ω : Ω) : ℝ :=
    ‖gradient f (optEMAVX sg x₁ (fun j ↦ ξ j ω) θ ε (fun _ ↦ α) τ t)‖
  have hφm : ∀ t ∈ Icc 1 T, Measurable[ℱ T] (φ t) := fun t ht ↦ continuous_norm.measurable.comp
    (hf.continuous_gradient.measurable.comp ((optEMAV_meas hσ x₁ hIID θ ε (fun _ ↦ α) τ t).1.mono
      (ℱ.mono (mem_Icc.mp ht).2) le_rfl))
  have hφi : ∀ t ∈ Icc 1 T, Integrable (φ t) μ := fun t ht ↦
    integrable_of_meas_ae_norm_le (ℱ.le T) (hφm t ht) gHat
      ((ae_norm_gradient_optEMAVX_le hσ x₁ hIID θ ε (fun _ ↦ α) τ hBG t).mono fun ω hω ↦ by
        dsimp only [φ]; rw [Real.norm_of_nonneg (norm_nonneg _)]; exact hω)
  rw [show (fun ω ↦ ‖gradient f (optEMAVX sg x₁ (fun j ↦ ξ j ω) θ ε (fun _ ↦ α) τ (R ω))‖) =
      fun ω ↦ φ (R ω) ω from rfl, integral_random_index_eq_avg hT hR hR_indep hR_unif hφm hφi]
  exact optEMAV_convergence_explicit hf hfF hσ x₁ hIID hθ hε hα0 hα1 hτ0 hτ1 hBG hT

end ConvergenceRate

end Papers.arxiv_2603_09923
