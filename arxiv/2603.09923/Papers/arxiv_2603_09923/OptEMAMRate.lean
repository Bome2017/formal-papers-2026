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

public import Papers.arxiv_2603_09923.OptEMAMBasic

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import TauCeti.Probability.Moments.Variance

/-!
# Convergence Rate of OptEMA-M

Formalization of the logarithmic growth bounds (`\label{lemma:sum:tail}` and
`\label{lemma:OptEMAM:G:bound}`) for OptEMA-M (`arXiv:2603.09923`, Section `\label{sect:it:EMA:M}`
and Appendices `\label{app:lemma:sum:tail}`--`\label{app:lemma:OptEMAM:G:bound}`).

## Main declarations

* **Rate constants** (independent of `T` and `σ`): `optEMAMKappa`, `optEMAMLam1`, `optEMAMLam2`,
  `optEMAMCb`, `optEMAMCc`, `optEMAMCd`, `optEMAMCf`, `optEMAMCu`, `optEMAMCw`, `optEMAMCv`,
  `optEMAMCz`.
* **`\label{lemma:sum:tail}`**: `optEMAMB`, `sum_Icc_optEMAMB_le_of_forall`,
  `ae_sum_Icc_optEMAMB_le`, `integral_sum_Icc_optEMAMGamma_mul_s_sq_le_alpha`,
  `integral_sum_Icc_optEMAMAlpha_mul_s_sq_le`.
* **`\label{lemma:OptEMAM:G:bound}`**: `sum_Icc_optEMAMGamma_sq_mul_m_sq_le_of_forall`,
  `ae_sum_Icc_optEMAMGamma_sq_mul_m_sq_le`, `integral_f_sub_optEMAMX_le`.
-/

public section

noncomputable section

open Finset MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace

namespace Papers.arxiv_2603_09923

/-! ### Explicit rate constants for OptEMA-M (independent of `T` and `σ`) -/

section OptEMAMConstants

/-- Momentum-to-gradient energy multiplier `κ := 2 * (1 + √τ * gHat)`. -/
def optEMAMKappa (τ gHat : ℝ) : ℝ := 2 * (1 + Real.sqrt τ * gHat)
theorem optEMAMKappa_def (τ gHat : ℝ) :
    optEMAMKappa τ gHat = 2 * (1 + Real.sqrt τ * gHat) := by rfl
theorem one_le_optEMAMKappa (τ : ℝ) {gHat : ℝ} (hgHat : 0 ≤ gHat) : 1 ≤ optEMAMKappa τ gHat := by
  rw [optEMAMKappa_def]; nlinarith [Real.sqrt_nonneg τ]
theorem optEMAMKappa_nonneg (τ : ℝ) {gHat : ℝ} (hgHat : 0 ≤ gHat) : 0 ≤ optEMAMKappa τ gHat :=
  zero_le_one.trans (one_le_optEMAMKappa τ hgHat)

/-- Tracking-error coefficient `λ₁ := 3 * θ^2 * L^2 / ε^2 * (1 + gHat)`. -/
def optEMAMLam1 (L θ ε gHat : ℝ) : ℝ := 3 * θ ^ 2 * L ^ 2 / ε ^ 2 * (1 + gHat)
theorem optEMAMLam1_def (L θ ε gHat : ℝ) :
    optEMAMLam1 L θ ε gHat = 3 * θ ^ 2 * L ^ 2 / ε ^ 2 * (1 + gHat) := by rfl
theorem optEMAMLam1_nonneg (L θ ε : ℝ) {gHat : ℝ} (hgHat : 0 ≤ gHat) :
    0 ≤ optEMAMLam1 L θ ε gHat := by rw [optEMAMLam1_def]; positivity

/-- Self-normalized noise multiplier `λ₂ := (1 + gHat^2 + 10 * gHat^3) * (4 + 2 * gHat^2)`. -/
def optEMAMLam2 (gHat : ℝ) : ℝ := (1 + gHat ^ 2 + 10 * gHat ^ 3) * (4 + 2 * gHat ^ 2)
theorem optEMAMLam2_def (gHat : ℝ) :
    optEMAMLam2 gHat = (1 + gHat ^ 2 + 10 * gHat ^ 3) * (4 + 2 * gHat ^ 2) := by rfl
theorem optEMAMLam2_nonneg {gHat : ℝ} (hgHat : 0 ≤ gHat) : 0 ≤ optEMAMLam2 gHat := by
  rw [optEMAMLam2_def]; positivity

/-- Cumulative tracking-noise constant `C_b`. -/
def optEMAMCb (L θ ε τ gHat : ℝ) : ℝ :=
  (optEMAMLam1 L θ ε gHat + optEMAMLam2 gHat) * (1 + Real.log (optEMAMKappa τ gHat)) *
    Real.log (Real.exp 1 + gHat ^ 2)
theorem optEMAMCb_def (L θ ε τ gHat : ℝ) :
    optEMAMCb L θ ε τ gHat = (optEMAMLam1 L θ ε gHat + optEMAMLam2 gHat) *
      (1 + Real.log (optEMAMKappa τ gHat)) * Real.log (Real.exp 1 + gHat ^ 2) := by rfl
theorem optEMAMCb_nonneg (L θ ε τ : ℝ) {gHat : ℝ} (hgHat : 0 ≤ gHat) :
    0 ≤ optEMAMCb L θ ε τ gHat := by
  rw [optEMAMCb_def]; have := optEMAMLam1_nonneg L θ ε hgHat; have := optEMAMLam2_nonneg hgHat
  have := Real.log_nonneg (one_le_optEMAMKappa τ hgHat)
  have := zero_le_one.trans (one_le_log_exp_add (sq_nonneg gHat)).1; positivity

/-- Cumulative tracking-error constant `C_c`. -/
def optEMAMCc (L θ ε τ gHat : ℝ) : ℝ :=
  4 * (1 + gHat) * gHat ^ 2 + 4 * (1 + gHat) * optEMAMCb L θ ε τ gHat
theorem optEMAMCc_def (L θ ε τ gHat : ℝ) : optEMAMCc L θ ε τ gHat =
    4 * (1 + gHat) * gHat ^ 2 + 4 * (1 + gHat) * optEMAMCb L θ ε τ gHat := by rfl
theorem optEMAMCc_nonneg (L θ ε τ : ℝ) {gHat : ℝ} (hgHat : 0 ≤ gHat) :
    0 ≤ optEMAMCc L θ ε τ gHat := by
  rw [optEMAMCc_def]; have := optEMAMCb_nonneg L θ ε τ hgHat; positivity

/-- Cumulative squared-stepsize energy constant `C_d := log (e + κ * gHat^2)`. -/
def optEMAMCd (τ gHat : ℝ) : ℝ := Real.log (Real.exp 1 + optEMAMKappa τ gHat * gHat ^ 2)
theorem optEMAMCd_def (τ gHat : ℝ) :
    optEMAMCd τ gHat = Real.log (Real.exp 1 + optEMAMKappa τ gHat * gHat ^ 2) := by rfl
theorem optEMAMCd_nonneg (τ : ℝ) {gHat : ℝ} (hgHat : 0 ≤ gHat) : 0 ≤ optEMAMCd τ gHat := by
  rw [optEMAMCd_def]
  exact zero_le_one.trans (one_le_log_exp_add (mul_nonneg (optEMAMKappa_nonneg τ hgHat)
    (sq_nonneg gHat))).1

/-- Expected objective growth constant `C_f`. -/
def optEMAMCf (f₁ fStar L θ ε τ gHat : ℝ) : ℝ :=
  (f₁ - fStar) + (θ / (2 * ε ^ 2) * (1 + gHat)) * optEMAMCc L θ ε τ gHat +
    (L * θ ^ 2 / (2 * ε ^ 2)) * optEMAMCd τ gHat
theorem optEMAMCf_def (f₁ fStar L θ ε τ gHat : ℝ) :
    optEMAMCf f₁ fStar L θ ε τ gHat = (f₁ - fStar) + (θ / (2 * ε ^ 2) * (1 + gHat)) *
      optEMAMCc L θ ε τ gHat + (L * θ ^ 2 / (2 * ε ^ 2)) * optEMAMCd τ gHat := by rfl
theorem optEMAMCf_nonneg {f₁ fStar L θ : ℝ} (hf : fStar ≤ f₁) (hL : 0 ≤ L) (hθ : 0 ≤ θ)
    (ε τ : ℝ) {gHat : ℝ} (hgHat : 0 ≤ gHat) : 0 ≤ optEMAMCf f₁ fStar L θ ε τ gHat := by
  rw [optEMAMCf_def]; have := sub_nonneg.mpr hf; have := optEMAMCc_nonneg L θ ε τ hgHat
  have := optEMAMCd_nonneg τ hgHat; positivity

/-- Second-moment tracking error constant `C_u`. -/
def optEMAMCu (L θ ε τ gHat : ℝ) : ℝ :=
  optEMAMCc L θ ε τ gHat * (4 * gHat ^ 2 + 8 * optEMAMCb L θ ε τ gHat + 32 * gHat ^ 2)
theorem optEMAMCu_def (L θ ε τ gHat : ℝ) : optEMAMCu L θ ε τ gHat =
    optEMAMCc L θ ε τ gHat * (4 * gHat ^ 2 + 8 * optEMAMCb L θ ε τ gHat + 32 * gHat ^ 2) := by rfl
theorem optEMAMCu_nonneg (L θ ε τ : ℝ) {gHat : ℝ} (hgHat : 0 ≤ gHat) :
    0 ≤ optEMAMCu L θ ε τ gHat := by
  rw [optEMAMCu_def]; have := optEMAMCc_nonneg L θ ε τ hgHat
  have := optEMAMCb_nonneg L θ ε τ hgHat; positivity

/-- Weighted momentum expectation constant `C_w`. -/
def optEMAMCw (f₁ fStar L θ ε τ gHat : ℝ) : ℝ :=
  (1 / (θ / (2 * (1 + gHat)))) * optEMAMCf f₁ fStar L θ ε τ gHat
theorem optEMAMCw_def (f₁ fStar L θ ε τ gHat : ℝ) : optEMAMCw f₁ fStar L θ ε τ gHat =
    (1 / (θ / (2 * (1 + gHat)))) * optEMAMCf f₁ fStar L θ ε τ gHat := by rfl
theorem optEMAMCw_nonneg {f₁ fStar L θ : ℝ} (hf : fStar ≤ f₁) (hL : 0 ≤ L) (hθ : 0 ≤ θ)
    (ε τ : ℝ) {gHat : ℝ} (hgHat : 0 ≤ gHat) : 0 ≤ optEMAMCw f₁ fStar L θ ε τ gHat := by
  rw [optEMAMCw_def]; have := optEMAMCf_nonneg hf hL hθ ε τ hgHat; positivity

/-- Weighted momentum-energy bridge constant `C_v`. -/
def optEMAMCv (f₁ fStar L θ ε τ gHat : ℝ) : ℝ :=
  2 * optEMAMCw f₁ fStar L θ ε τ gHat + (6 / (θ / (2 * (1 + gHat))) ^ 2) *
    ((f₁ - fStar) ^ 2 + (θ / (2 * ε ^ 2) * (1 + gHat)) ^ 2 * optEMAMCu L θ ε τ gHat +
      (L * θ ^ 2 / (2 * ε ^ 2)) ^ 2 * optEMAMCd τ gHat ^ 2)
theorem optEMAMCv_def (f₁ fStar L θ ε τ gHat : ℝ) :
    optEMAMCv f₁ fStar L θ ε τ gHat = 2 * optEMAMCw f₁ fStar L θ ε τ gHat +
      (6 / (θ / (2 * (1 + gHat))) ^ 2) * ((f₁ - fStar) ^ 2 +
        (θ / (2 * ε ^ 2) * (1 + gHat)) ^ 2 * optEMAMCu L θ ε τ gHat +
        (L * θ ^ 2 / (2 * ε ^ 2)) ^ 2 * optEMAMCd τ gHat ^ 2) := by rfl
theorem optEMAMCv_nonneg {f₁ fStar L θ : ℝ} (hf : fStar ≤ f₁) (hL : 0 ≤ L) (hθ : 0 ≤ θ)
    (ε τ : ℝ) {gHat : ℝ} (hgHat : 0 ≤ gHat) : 0 ≤ optEMAMCv f₁ fStar L θ ε τ gHat := by
  rw [optEMAMCv_def]; have := optEMAMCw_nonneg hf hL hθ ε τ hgHat
  have := optEMAMCu_nonneg L θ ε τ hgHat; positivity

/-- Gradient-norm accumulation constant `C_z := √2 * (√C_v + √C_c)`. -/
def optEMAMCz (f₁ fStar L θ ε τ gHat : ℝ) : ℝ :=
  Real.sqrt 2 * (Real.sqrt (optEMAMCv f₁ fStar L θ ε τ gHat) +
    Real.sqrt (optEMAMCc L θ ε τ gHat))
theorem optEMAMCz_def (f₁ fStar L θ ε τ gHat : ℝ) : optEMAMCz f₁ fStar L θ ε τ gHat =
    Real.sqrt 2 * (Real.sqrt (optEMAMCv f₁ fStar L θ ε τ gHat) +
      Real.sqrt (optEMAMCc L θ ε τ gHat)) := by rfl
theorem optEMAMCz_nonneg (f₁ fStar L θ ε τ gHat : ℝ) : 0 ≤ optEMAMCz f₁ fStar L θ ε τ gHat := by
  rw [optEMAMCz_def]; positivity

end OptEMAMConstants

/-! ### Private measure-theoretic, algebraic, and trajectory helpers -/

section PrivateHelpers

private lemma integrable_of_meas_ae_bound {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (μ : Measure Ω) [IsFiniteMeasure μ] {m : MeasurableSpace Ω} (hm : m ≤ mΩ) {φ : Ω → ℝ}
    (hφ : Measurable[m] φ) (C : ℝ) (hC : ∀ᵐ ω ∂μ, ‖φ ω‖ ≤ C) : Integrable φ μ :=
  (MemLp.of_bound (hφ.stronglyMeasurable.mono hm).aestronglyMeasurable C hC).integrable one_le_two

private lemma hasBoundedStochGrad_optEMA_of_optEMAM {n : ℕ} {Ω Ξ : Type*}
    {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    {sg : EuclideanSpace ℝ (Fin n) → Ξ → EuclideanSpace ℝ (Fin n)} {gHat : ℝ}
    {x₁ : EuclideanSpace ℝ (Fin n)} {ξ : ℕ → Ω → Ξ} {θ ε βFix τ : ℝ} (hBG : HasBoundedStochGrad
      (fun t ω ↦ optEMAMG sg x₁ (fun j ↦ ξ j ω) θ ε βFix τ t) μ gHat) :
    HasBoundedStochGrad (fun t ω ↦ optEMAG sg x₁ (fun j ↦ ξ j ω) θ ε τ
      (fun _ r ↦ r) (fun _ _ ↦ βFix) optEMAMGammaRule t) μ gHat :=
  hasBoundedStochGrad_iff.mpr ⟨(hasBoundedStochGrad_iff.mp hBG).1, fun t ht ↦ by
    simpa only [← optEMAMG_eq] using (hasBoundedStochGrad_iff.mp hBG).2 t ht⟩

private lemma ae_forall_Icc_norm_optEMAMG_le {n : ℕ} {Ω Ξ : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} {sg : EuclideanSpace ℝ (Fin n) → Ξ → EuclideanSpace ℝ (Fin n)} {gHat : ℝ}
    (x₁ : EuclideanSpace ℝ (Fin n)) (ξ : ℕ → Ω → Ξ) (θ ε βFix τ : ℝ) (hBG : HasBoundedStochGrad
      (fun t ω ↦ optEMAMG sg x₁ (fun j ↦ ξ j ω) θ ε βFix τ t) μ gHat) (T : ℕ) :
    ∀ᵐ ω ∂μ, ∀ i : ℕ, 1 ≤ i → i ≤ T →
      ‖optEMAMG sg x₁ (fun j ↦ ξ j ω) θ ε βFix τ i‖ ≤ gHat := by
  rw [ae_all_iff]; exact fun i ↦ if hi : 1 ≤ i ∧ i ≤ T then
    ((hasBoundedStochGrad_iff.mp hBG).2 i hi.1).mono fun _ h _ _ ↦ h
  else ae_of_all _ fun _ hi1 hiT ↦ (hi ⟨hi1, hiT⟩).elim

private lemma optEMAMGamma_sq_div_alpha_le {n : ℕ} {Ξ : Type*}
    (sg : EuclideanSpace ℝ (Fin n) → Ξ → EuclideanSpace ℝ (Fin n)) (x₁ : EuclideanSpace ℝ (Fin n))
    (ξ : ℕ → Ξ) (θ ε βFix : ℝ) {τ : ℝ} (hτ0 : 0 ≤ τ) {t : ℕ} (ht : 1 ≤ t) :
    optEMAMGamma sg x₁ ξ θ ε βFix τ t ^ 2 / optEMAMAlpha sg x₁ ξ θ ε βFix τ t ≤
      1 / (1 + ∑ i ∈ Icc 1 t, ‖optEMAMM sg x₁ ξ θ ε βFix τ i‖ ^ 2) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp ht)
  have hα := optEMAMAlpha_pos hτ0 sg x₁ ξ θ ε βFix (k + 1)
  have hM := optEMAMMNormSum_nonneg sg x₁ ξ θ ε βFix τ (k + 1)
  have hγ := optEMAMGamma_pos hτ0 sg x₁ ξ θ ε βFix (k + 1)
  have hγ_le : optEMAMGamma sg x₁ ξ θ ε βFix τ (k + 1) ≤
      Real.sqrt (optEMAMAlpha sg x₁ ξ θ ε βFix τ (k + 1)) /
        Real.sqrt (1 + optEMAMMNormSum sg x₁ ξ θ ε βFix τ (k + 1)) := by
    rw [optEMAMGamma_succ, optEMAMGammaRule_def]; exact min_le_right _ _
  have hsq : optEMAMGamma sg x₁ ξ θ ε βFix τ (k + 1) ^ 2 ≤
      optEMAMAlpha sg x₁ ξ θ ε βFix τ (k + 1) /
        (1 + optEMAMMNormSum sg x₁ ξ θ ε βFix τ (k + 1)) := (pow_le_pow_left₀ hγ.le hγ_le 2
    ).trans_eq (by rw [div_pow, Real.sq_sqrt hα.le, Real.sq_sqrt (by linarith)])
  have hdiv : optEMAMGamma sg x₁ ξ θ ε βFix τ (k + 1) ^ 2 /
      optEMAMAlpha sg x₁ ξ θ ε βFix τ (k + 1) ≤
      1 / (1 + optEMAMMNormSum sg x₁ ξ θ ε βFix τ (k + 1)) :=
    (div_le_div_of_nonneg_right hsq hα.le).trans_eq (by field_simp [hα.ne'])
  simpa only [optEMAMMNormSum_eq, optEMAMNormSum_eq_sum, optEMAMM_eq] using hdiv

private lemma sum_Icc_telescope_sub (g : ℕ → ℝ) {T : ℕ} (hT : 1 ≤ T) :
    ∑ t ∈ Finset.Icc 1 T, (g (t - 1) - g t) = g 0 - g T := by
  obtain ⟨k, rfl⟩ : ∃ k, T = k + 1 := ⟨T - 1, (Nat.sub_add_cancel hT).symm⟩
  clear hT; induction k with | zero => simp | succ m ih =>
    rw [sum_Icc_succ_top (m + 1).succ_pos, ih, Nat.add_sub_cancel]; ring

private lemma sum_Icc_telescope_succ_sub (g : ℕ → ℝ) {T : ℕ} (hT : 1 ≤ T) :
    ∑ t ∈ Finset.Icc 1 (T - 1), (g (t + 1) - g t) = g T - g 1 := by
  obtain ⟨k, rfl⟩ : ∃ k, T = k + 1 := ⟨T - 1, (Nat.sub_add_cancel hT).symm⟩
  rw [Nat.add_sub_cancel]; clear hT; induction k with | zero => simp | succ m ih =>
    rw [sum_Icc_succ_top m.succ_pos, ih]; ring

private lemma measurable_optEMAMS {n : ℕ} {Ω Ξ : Type*} {mΩ : MeasurableSpace Ω}
    [MeasurableSpace Ξ] {f : EuclideanSpace ℝ (Fin n) → ℝ} {L : ℝ}
    (hf : Optimization.IsLipschitzGrad L f)
    {sg : EuclideanSpace ℝ (Fin n) → Ξ → EuclideanSpace ℝ (Fin n)}
    (hsg : StronglyMeasurable (Function.uncurry sg)) (x₁ : EuclideanSpace ℝ (Fin n))
    {ℱ : Filtration ℕ mΩ} {ξ : ℕ → Ω → Ξ}
    (hξ : ∀ t : ℕ, 1 ≤ t → Measurable[ℱ t] (ξ t)) (θ ε βFix τ : ℝ) (t : ℕ) :
    Measurable[ℱ t] (fun ω ↦ optEMAMS f sg x₁ (fun j ↦ ξ j ω) θ ε βFix τ t) := by
  have h := optEMAM_measurable_all hsg x₁ hξ θ ε βFix τ t
  have hfun : (fun ω ↦ optEMAMS f sg x₁ (fun j ↦ ξ j ω) θ ε βFix τ t) = fun ω ↦ optEMAMM sg x₁
      (fun j ↦ ξ j ω) θ ε βFix τ t - gradient f (optEMAMX sg x₁ (fun j ↦ ξ j ω) θ ε βFix τ t) :=
    funext fun _ ↦ optEMAMS_def ..
  rw [hfun]; exact h.2.1.sub (hf.continuous_gradient.measurable.comp h.1)

private lemma integrable_unit_mul_s_sq {n : ℕ} {Ω Ξ : Type*} {mΩ : MeasurableSpace Ω}
    [MeasurableSpace Ξ] {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ}
    {D : Measure Ξ} {f : EuclideanSpace ℝ (Fin n) → ℝ} {L : ℝ}
    (hf : Optimization.IsLipschitzGrad L f)
    {sg : EuclideanSpace ℝ (Fin n) → Ξ → EuclideanSpace ℝ (Fin n)} {σ gHat : ℝ}
    (hσ : IsStochGradOracle f sg D σ) (x₁ : EuclideanSpace ℝ (Fin n)) {ξ : ℕ → Ω → Ξ}
    (hIID : IsAdaptedIIDNoise ξ ℱ μ D) (θ ε βFix : ℝ) {τ : ℝ} (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1)
    (hBG : HasBoundedStochGrad
      (fun t ω ↦ optEMAMG sg x₁ (fun j ↦ ξ j ω) θ ε βFix τ t) μ gHat) {t k : ℕ}
    (c : Ω → ℝ) (hcm : Measurable[ℱ k] c) (hc0 : ∀ ω, 0 ≤ c ω) (hc1 : ∀ ω, c ω ≤ 1) :
    Integrable (fun ω ↦ c ω * ‖optEMAMS f sg x₁ (fun j ↦ ξ j ω) θ ε βFix τ t‖ ^ 2) μ := by
  have hsg := (isStochGradOracle_iff.mp hσ).2.1; have hξ := (isAdaptedIIDNoise_iff.mp hIID).1
  have hs := measurable_optEMAMS hf hsg x₁ hξ θ ε βFix τ t
  refine integrable_of_meas_ae_bound μ (ℱ.le (max k t))
    ((hcm.mono (ℱ.mono (le_max_left k t)) le_rfl).mul ((continuous_norm.measurable.comp
      (hs.mono (ℱ.mono (le_max_right k t)) le_rfl)).pow_const 2)) ((2 * gHat) ^ 2) ?_
  filter_upwards [ae_norm_optEMAMS_le hσ x₁ hIID θ ε βFix hτ0 hτ1 hBG t] with ω hω
  rw [Real.norm_of_nonneg (mul_nonneg (hc0 ω) (sq_nonneg _))]
  exact (mul_le_of_le_one_left (sq_nonneg _) (hc1 ω)).trans (pow_le_pow_left₀ (norm_nonneg _) hω 2)

end PrivateHelpers

/-! ### Tail error and weighted tracking error bounds (`lemma:sum:tail`) -/

section SumTailLemma

variable {n : ℕ} {Ω Ξ : Type*}

/-- Recursive tracking-error remainder `B_t`. -/
def optEMAMB (sg : EuclideanSpace ℝ (Fin n) → Ξ → EuclideanSpace ℝ (Fin n))
    (x₁ : EuclideanSpace ℝ (Fin n)) (ξ : ℕ → Ξ) (L θ ε βFix τ gHat : ℝ) (t : ℕ) : ℝ :=
  optEMAMLam1 L θ ε gHat * (optEMAMGamma sg x₁ ξ θ ε βFix τ (t - 1) ^ 2 /
      optEMAMAlpha sg x₁ ξ θ ε βFix τ (t - 1)) * ‖optEMAMM sg x₁ ξ θ ε βFix τ (t - 1)‖ ^ 2 +
    optEMAMLam2 gHat * (‖optEMAMG sg x₁ ξ θ ε βFix τ t‖ ^ 2 /
      (1 + optEMAMGradEnergy sg x₁ ξ θ ε βFix τ t))

theorem optEMAMB_def (sg : EuclideanSpace ℝ (Fin n) → Ξ → EuclideanSpace ℝ (Fin n))
    (x₁ : EuclideanSpace ℝ (Fin n)) (ξ : ℕ → Ξ) (L θ ε βFix τ gHat : ℝ) (t : ℕ) :
    optEMAMB sg x₁ ξ L θ ε βFix τ gHat t =
      optEMAMLam1 L θ ε gHat * (optEMAMGamma sg x₁ ξ θ ε βFix τ (t - 1) ^ 2 /
          optEMAMAlpha sg x₁ ξ θ ε βFix τ (t - 1)) * ‖optEMAMM sg x₁ ξ θ ε βFix τ (t - 1)‖ ^ 2 +
        optEMAMLam2 gHat * (‖optEMAMG sg x₁ ξ θ ε βFix τ t‖ ^ 2 /
          (1 + optEMAMGradEnergy sg x₁ ξ θ ε βFix τ t)) := by rfl

theorem optEMAMB_nonneg (sg : EuclideanSpace ℝ (Fin n) → Ξ → EuclideanSpace ℝ (Fin n))
    (x₁ : EuclideanSpace ℝ (Fin n)) (ξ : ℕ → Ξ) (L θ ε βFix : ℝ) {τ gHat : ℝ}
    (hτ0 : 0 ≤ τ) (hgHat : 0 ≤ gHat) (t : ℕ) : 0 ≤ optEMAMB sg x₁ ξ L θ ε βFix τ gHat t := by
  rw [optEMAMB_def]; have := optEMAMLam1_nonneg L θ ε hgHat; have := optEMAMLam2_nonneg hgHat
  have := (optEMAMAlpha_pos hτ0 sg x₁ ξ θ ε βFix (t - 1)).le
  have := optEMAMGradEnergy_nonneg sg x₁ ξ θ ε βFix τ t; positivity

/-- Deterministic pathwise bound for `\label{lemma:sum:tail}`:
`∑ t ∈ Icc 1 T, B_t ≤ C_b * log (e + T)`. -/
theorem sum_Icc_optEMAMB_le_of_forall
    (sg : EuclideanSpace ℝ (Fin n) → Ξ → EuclideanSpace ℝ (Fin n)) (x₁ : EuclideanSpace ℝ (Fin n))
    (ξ : ℕ → Ξ) (L θ ε βFix : ℝ) {τ gHat : ℝ} (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1) (hgHat : 0 ≤ gHat)
    (T : ℕ) (hg : ∀ i : ℕ, 1 ≤ i → i ≤ T → ‖optEMAMG sg x₁ ξ θ ε βFix τ i‖ ≤ gHat) :
    ∑ t ∈ Finset.Icc 1 T, optEMAMB sg x₁ ξ L θ ε βFix τ gHat t ≤
      optEMAMCb L θ ε τ gHat * Real.log (Real.exp 1 + (T : ℝ)) := by
  let m := optEMAMM sg x₁ ξ θ ε βFix τ; let g := optEMAMG sg x₁ ξ θ ε βFix τ
  let α := optEMAMAlpha sg x₁ ξ θ ε βFix τ; let γ := optEMAMGamma sg x₁ ξ θ ε βFix τ
  let G := optEMAMGradEnergy sg x₁ ξ θ ε βFix τ
  have hshift : ∑ t ∈ Icc 1 T, (γ (t - 1) ^ 2 / α (t - 1)) * ‖m (t - 1)‖ ^ 2 ≤
      ∑ t ∈ Icc 1 T, (γ t ^ 2 / α t) * ‖m t‖ ^ 2 := by
    cases T with | zero => simp | succ k =>
      have hsub : ∑ t ∈ Icc 1 (k + 1), (γ (t - 1) ^ 2 / α (t - 1)) * ‖m (t - 1)‖ ^ 2 =
          ∑ j ∈ Icc 0 k, (γ j ^ 2 / α j) * ‖m j‖ ^ 2 := sum_bij (fun t _ ↦ t - 1)
        (fun t ht ↦ mem_Icc.mpr ⟨by omega, by have := (mem_Icc.mp ht).2; omega⟩)
        (fun a ha b hb _ ↦ by have := (mem_Icc.mp ha).1; have := (mem_Icc.mp hb).1; omega)
        (fun j hj ↦ ⟨j + 1, mem_Icc.mpr ⟨Nat.succ_pos j, by
          have := (mem_Icc.mp hj).2; omega⟩, Nat.add_sub_cancel j 1⟩) (fun _ _ ↦ rfl)
      rw [hsub, ← insert_Icc_succ_left_eq_Icc k.zero_le, sum_insert (by simp),
        show (γ 0 ^ 2 / α 0) * ‖m 0‖ ^ 2 = 0 by simp [m], zero_add]
      exact sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc_right k.le_succ) fun t _ _ ↦ by
        have := (optEMAMAlpha_pos hτ0 sg x₁ ξ θ ε βFix t).le; positivity
  have hm_sum : ∑ t ∈ Icc 1 T, (γ t ^ 2 / α t) * ‖m t‖ ^ 2 ≤
      Real.log (1 + optEMAMKappa τ gHat * G T) := by
    have hγ_sq : ∀ t ∈ Icc 1 T,
        (γ t ^ 2 / α t) * ‖m t‖ ^ 2 ≤ ‖m t‖ ^ 2 / (1 + ∑ i ∈ Icc 1 t, ‖m i‖ ^ 2) := fun t ht ↦
      (mul_le_mul_of_nonneg_right (optEMAMGamma_sq_div_alpha_le sg x₁ ξ θ ε βFix hτ0
        (mem_Icc.mp ht).1) (sq_nonneg _)).trans_eq (by ring)
    have h1 := (sum_le_sum hγ_sq).trans (sum_Icc_div_one_add_partialSum_le_log (T := T)
      (b := fun t ↦ ‖m t‖ ^ 2) fun _ _ ↦ sq_nonneg _)
    have h2 := sum_Icc_norm_optEMAMM_sq_le_of_forall sg x₁ ξ θ ε βFix hτ0 hτ1 hgHat T hg
    have : 0 ≤ ∑ t ∈ Icc 1 T, ‖m t‖ ^ 2 := sum_nonneg fun _ _ ↦ sq_nonneg _
    rw [← optEMAMKappa_def, ← optEMAMGradEnergy_eq_sum] at h2
    exact h1.trans (Real.log_le_log (by linarith) (by linarith))
  have hg_sum : ∑ t ∈ Icc 1 T, ‖g t‖ ^ 2 / (1 + G t) ≤
      Real.log (1 + optEMAMKappa τ gHat * G T) := by
    have h1 : ∑ t ∈ Icc 1 T, ‖g t‖ ^ 2 / (1 + G t) =
        ∑ t ∈ Icc 1 T, ‖g t‖ ^ 2 / (1 + ∑ i ∈ Icc 1 t, ‖g i‖ ^ 2) :=
      sum_congr rfl fun t _ ↦ by dsimp [G, g]; rw [optEMAMGradEnergy_eq_sum]
    have h2 := sum_Icc_div_one_add_partialSum_le_log (T := T) (b := fun t ↦ ‖g t‖ ^ 2)
      fun _ _ ↦ sq_nonneg _
    have hG_nn := optEMAMGradEnergy_nonneg sg x₁ ξ θ ε βFix τ T
    have hk1 := one_le_optEMAMKappa τ hgHat; rw [h1, ← optEMAMGradEnergy_eq_sum] at *
    exact h2.trans (Real.log_le_log (by linarith) (by nlinarith))
  have hG_bdd : G T ≤ gHat ^ 2 * (T : ℝ) := by
    dsimp [G]; rw [optEMAMGradEnergy_eq_sum]; simpa [Nat.card_Icc, nsmul_eq_mul, mul_comm] using
      sum_le_sum fun i hi ↦ pow_le_pow_left₀ (norm_nonneg _)
        (hg i (mem_Icc.mp hi).1 (mem_Icc.mp hi).2) 2
  have hlog_step : Real.log (1 + optEMAMKappa τ gHat * G T) ≤
      (1 + Real.log (optEMAMKappa τ gHat)) * Real.log (Real.exp 1 + gHat ^ 2) *
        Real.log (Real.exp 1 + (T : ℝ)) := by
    have hk1 := one_le_optEMAMKappa τ hgHat
    have hG_nn := optEMAMGradEnergy_nonneg sg x₁ ξ θ ε βFix τ T
    have h2 := Real.log_le_log (by positivity)
      (by linarith : Real.exp 1 + G T ≤ Real.exp 1 + gHat ^ 2 * (T : ℝ))
    have hlogk : 0 ≤ 1 + Real.log (optEMAMKappa τ gHat) := by linarith [Real.log_nonneg hk1]
    exact (log_one_add_mul_le_one_add_log hk1 hG_nn).trans ((mul_le_mul_of_nonneg_left
      (h2.trans (log_exp_add_mul_le (sq_nonneg gHat) (Nat.cast_nonneg T))) hlogk).trans_eq
      (by ring))
  have hl1 := optEMAMLam1_nonneg L θ ε hgHat; have hl2 := optEMAMLam2_nonneg hgHat
  have hsplit : ∑ t ∈ Icc 1 T, optEMAMB sg x₁ ξ L θ ε βFix τ gHat t =
      optEMAMLam1 L θ ε gHat * ∑ t ∈ Icc 1 T, (γ (t - 1) ^ 2 / α (t - 1)) * ‖m (t - 1)‖ ^ 2 +
        optEMAMLam2 gHat * ∑ t ∈ Icc 1 T, ‖g t‖ ^ 2 / (1 + G t) := by
    simp only [m, g, α, γ, G, optEMAMB_def, sum_add_distrib, ← mul_sum, mul_assoc]
  rw [hsplit, optEMAMCb_def]
  calc optEMAMLam1 L θ ε gHat * ∑ t ∈ Icc 1 T, (γ (t - 1) ^ 2 / α (t - 1)) * ‖m (t - 1)‖ ^ 2 +
        optEMAMLam2 gHat * ∑ t ∈ Icc 1 T, ‖g t‖ ^ 2 / (1 + G t)
      ≤ (optEMAMLam1 L θ ε gHat + optEMAMLam2 gHat) *
          Real.log (1 + optEMAMKappa τ gHat * G T) := by
        nlinarith [mul_le_mul_of_nonneg_left (hshift.trans hm_sum) hl1,
          mul_le_mul_of_nonneg_left hg_sum hl2]
    _ ≤ _ := (mul_le_mul_of_nonneg_left hlog_step (add_nonneg hl1 hl2)).trans_eq (by ring)

/-- **Lemma `lemma:sum:tail` (almost-sure `B_t` sum bound)**. -/
theorem ae_sum_Icc_optEMAMB_le {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    {sg : EuclideanSpace ℝ (Fin n) → Ξ → EuclideanSpace ℝ (Fin n)} {gHat : ℝ}
    (x₁ : EuclideanSpace ℝ (Fin n)) (ξ : ℕ → Ω → Ξ) (L θ ε βFix : ℝ) {τ : ℝ}
    (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1) (hBG : HasBoundedStochGrad
      (fun t ω ↦ optEMAMG sg x₁ (fun j ↦ ξ j ω) θ ε βFix τ t) μ gHat) (T : ℕ) :
    ∀ᵐ ω ∂μ, ∑ t ∈ Finset.Icc 1 T, optEMAMB sg x₁ (fun j ↦ ξ j ω) L θ ε βFix τ gHat t ≤
      optEMAMCb L θ ε τ gHat * Real.log (Real.exp 1 + (T : ℝ)) :=
  (ae_forall_Icc_norm_optEMAMG_le x₁ ξ θ ε βFix τ hBG T).mono fun ω hω ↦
    sum_Icc_optEMAMB_le_of_forall sg x₁ (fun j ↦ ξ j ω) L θ ε βFix hτ0 hτ1
      (hasBoundedStochGrad_iff.mp hBG).1.le T hω

private lemma measurable_optEMAMB {mΩ : MeasurableSpace Ω} [MeasurableSpace Ξ]
    {sg : EuclideanSpace ℝ (Fin n) → Ξ → EuclideanSpace ℝ (Fin n)}
    (hsg : StronglyMeasurable (Function.uncurry sg)) (x₁ : EuclideanSpace ℝ (Fin n))
    {ℱ : Filtration ℕ mΩ} {ξ : ℕ → Ω → Ξ} (hξ : ∀ t : ℕ, 1 ≤ t → Measurable[ℱ t] (ξ t))
    (L θ ε βFix τ gHat : ℝ) (t : ℕ) :
    Measurable[ℱ t] (fun ω ↦ optEMAMB sg x₁ (fun j ↦ ξ j ω) L θ ε βFix τ gHat t) := by
  have hp := optEMAM_measurable_all hsg x₁ hξ θ ε βFix τ (t - 1)
  have hc := optEMAM_measurable_all hsg x₁ hξ θ ε βFix τ t
  have hle : ℱ (t - 1) ≤ ℱ t := ℱ.mono (Nat.sub_le t 1)
  have hfun : (fun ω ↦ optEMAMB sg x₁ (fun j ↦ ξ j ω) L θ ε βFix τ gHat t) = fun ω ↦
      optEMAMLam1 L θ ε gHat * (optEMAMGamma sg x₁ (fun j ↦ ξ j ω) θ ε βFix τ (t - 1) ^ 2 /
          optEMAMAlpha sg x₁ (fun j ↦ ξ j ω) θ ε βFix τ (t - 1)) *
        ‖optEMAMM sg x₁ (fun j ↦ ξ j ω) θ ε βFix τ (t - 1)‖ ^ 2 +
        optEMAMLam2 gHat * (‖optEMAMG sg x₁ (fun j ↦ ξ j ω) θ ε βFix τ t‖ ^ 2 /
          (1 + optEMAMGradEnergy sg x₁ (fun j ↦ ξ j ω) θ ε βFix τ t)) :=
    funext fun _ ↦ optEMAMB_def ..
  rw [hfun]
  exact ((measurable_const.mul (((hp.2.2.2.2.2.2.2.1.mono hle le_rfl).pow_const 2).div
      (hp.2.2.2.2.2.2.1.mono hle le_rfl))).mul
      ((continuous_norm.measurable.comp (hp.2.1.mono hle le_rfl)).pow_const 2)).add
    (measurable_const.mul (((continuous_norm.measurable.comp hc.2.2.2.1).pow_const 2).div
      (measurable_const.add hc.2.2.2.2.1)))

private lemma integrable_optEMAMB {mΩ : MeasurableSpace Ω} [MeasurableSpace Ξ]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ}
    {sg : EuclideanSpace ℝ (Fin n) → Ξ → EuclideanSpace ℝ (Fin n)} {gHat : ℝ}
    (hsg : StronglyMeasurable (Function.uncurry sg)) (x₁ : EuclideanSpace ℝ (Fin n))
    {ξ : ℕ → Ω → Ξ} (hξ : ∀ t : ℕ, 1 ≤ t → Measurable[ℱ t] (ξ t))
    (L θ ε βFix : ℝ) {τ : ℝ} (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1) (hBG : HasBoundedStochGrad
      (fun t ω ↦ optEMAMG sg x₁ (fun j ↦ ξ j ω) θ ε βFix τ t) μ gHat)
    {t : ℕ} (ht : 1 ≤ t) :
    Integrable (fun ω ↦ optEMAMB sg x₁ (fun j ↦ ξ j ω) L θ ε βFix τ gHat t) μ := by
  have hgHat := (hasBoundedStochGrad_iff.mp hBG).1.le
  refine integrable_of_meas_ae_bound μ (ℱ.le t)
    (measurable_optEMAMB hsg x₁ hξ L θ ε βFix τ gHat t)
    (optEMAMCb L θ ε τ gHat * Real.log (Real.exp 1 + (t : ℝ))) ?_
  filter_upwards [ae_sum_Icc_optEMAMB_le x₁ ξ L θ ε βFix hτ0 hτ1 hBG t] with ω hω
  rw [Real.norm_of_nonneg (optEMAMB_nonneg sg x₁ (fun j ↦ ξ j ω) L θ ε βFix hτ0 hgHat t)]
  exact (single_le_sum (fun i _ ↦ optEMAMB_nonneg sg x₁ (fun j ↦ ξ j ω) L θ ε βFix hτ0 hgHat i)
    (mem_Icc.mpr ⟨ht, le_rfl⟩)).trans hω

/-- **Lemma `lemma:sum:tail` (Stepsize comparison)**:
`E[∑ t ∈ Icc 1 T, γ_t * ‖s_t‖^2] ≤ E[∑ t ∈ Icc 1 T, α_t * ‖s_t‖^2]`. -/
theorem integral_sum_Icc_optEMAMGamma_mul_s_sq_le_alpha {mΩ : MeasurableSpace Ω}
    [MeasurableSpace Ξ] {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ}
    {D : Measure Ξ} {f : EuclideanSpace ℝ (Fin n) → ℝ} {L : ℝ}
    (hf : Optimization.IsLipschitzGrad L f)
    {sg : EuclideanSpace ℝ (Fin n) → Ξ → EuclideanSpace ℝ (Fin n)} {σ gHat : ℝ}
    (hσ : IsStochGradOracle f sg D σ) (x₁ : EuclideanSpace ℝ (Fin n)) {ξ : ℕ → Ω → Ξ}
    (hIID : IsAdaptedIIDNoise ξ ℱ μ D) (θ ε βFix : ℝ) {τ : ℝ} (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1)
    (hBG : HasBoundedStochGrad
      (fun t ω ↦ optEMAMG sg x₁ (fun j ↦ ξ j ω) θ ε βFix τ t) μ gHat) (T : ℕ) :
    ∫ ω, ∑ t ∈ Finset.Icc 1 T, optEMAMGamma sg x₁ (fun j ↦ ξ j ω) θ ε βFix τ t *
        ‖optEMAMS f sg x₁ (fun j ↦ ξ j ω) θ ε βFix τ t‖ ^ 2 ∂μ ≤
      ∫ ω, ∑ t ∈ Finset.Icc 1 T, optEMAMAlpha sg x₁ (fun j ↦ ξ j ω) θ ε βFix τ t *
        ‖optEMAMS f sg x₁ (fun j ↦ ξ j ω) θ ε βFix τ t‖ ^ 2 ∂μ := by
  have hsg := (isStochGradOracle_iff.mp hσ).2.1; have hξ := (isAdaptedIIDNoise_iff.mp hIID).1
  refine integral_mono (integrable_finsetSum _ fun t _ ↦ integrable_unit_mul_s_sq hf hσ x₁ hIID θ
      ε βFix hτ0 hτ1 hBG _ (optEMAM_measurable_all hsg x₁ hξ θ ε βFix τ t).2.2.2.2.2.2.2.1
      (fun ω ↦ (optEMAMGamma_pos hτ0 ..).le) (fun ω ↦ optEMAMGamma_le_one hτ1 ..))
    (integrable_finsetSum _ fun t _ ↦ integrable_unit_mul_s_sq hf hσ x₁ hIID θ ε βFix hτ0 hτ1 hBG
      _ (optEMAM_measurable_all hsg x₁ hξ θ ε βFix τ t).2.2.2.2.2.2.1
      (fun ω ↦ (optEMAMAlpha_pos hτ0 ..).le) (fun ω ↦ optEMAMAlpha_le_one hτ1 ..))
    fun _ ↦ sum_le_sum fun _ _ ↦ mul_le_mul_of_nonneg_right (optEMAMGamma_le_alpha ..) (sq_nonneg _)

/-- **Lemma `lemma:sum:tail` (Expected weighted tracking error)**:
`E[∑ t ∈ Icc 1 T, α_t * ‖s_t‖^2] ≤ C_c * log (e + T)`. -/
theorem integral_sum_Icc_optEMAMAlpha_mul_s_sq_le {mΩ : MeasurableSpace Ω} [MeasurableSpace Ξ]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ} {D : Measure Ξ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {L : ℝ} (hf : Optimization.IsLipschitzGrad L f)
    {sg : EuclideanSpace ℝ (Fin n) → Ξ → EuclideanSpace ℝ (Fin n)} {σ gHat : ℝ}
    (hσ : IsStochGradOracle f sg D σ) (x₁ : EuclideanSpace ℝ (Fin n)) {ξ : ℕ → Ω → Ξ}
    (hIID : IsAdaptedIIDNoise ξ ℱ μ D) {θ ε βFix τ : ℝ} (hθ : 0 < θ) (hε : 0 < ε)
    (hβ0 : 0 ≤ βFix) (hβ1 : βFix ≤ 1) (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1)
    (hBG : HasBoundedStochGrad
      (fun t ω ↦ optEMAMG sg x₁ (fun j ↦ ξ j ω) θ ε βFix τ t) μ gHat) (T : ℕ) :
    ∫ ω, ∑ t ∈ Finset.Icc 1 T, optEMAMAlpha sg x₁ (fun j ↦ ξ j ω) θ ε βFix τ t *
        ‖optEMAMS f sg x₁ (fun j ↦ ξ j ω) θ ε βFix τ t‖ ^ 2 ∂μ ≤
      optEMAMCc L θ ε τ gHat * Real.log (Real.exp 1 + (T : ℝ)) := by
  have hsg := (isStochGradOracle_iff.mp hσ).2.1; have hξ := (isAdaptedIIDNoise_iff.mp hIID).1
  have hgHat := (hasBoundedStochGrad_iff.mp hBG).1
  cases T with
  | zero =>
    simp only [Icc_eq_empty_of_lt zero_lt_one, sum_empty, integral_zero, Nat.cast_zero, add_zero,
      Real.log_exp, mul_one]; exact optEMAMCc_nonneg L θ ε τ hgHat.le
  | succ K =>
    let α s ω := optEMAMAlpha sg x₁ (fun j ↦ ξ j ω) θ ε βFix τ s
    let st s ω := optEMAMS f sg x₁ (fun j ↦ ξ j ω) θ ε βFix τ s
    let B s ω := optEMAMB sg x₁ (fun j ↦ ξ j ω) L θ ε βFix τ gHat s
    let P s ω := (1 - α (s + 1) ω / 4) * ‖st s ω‖ ^ 2
    have hst_int (s : ℕ) : Integrable (fun ω ↦ ‖st s ω‖ ^ 2) μ := by
      simpa using integrable_unit_mul_s_sq hf hσ x₁ hIID θ ε βFix hτ0 hτ1 hBG (t := s) (k := s)
        (fun _ ↦ 1) measurable_const (fun _ ↦ zero_le_one) (fun _ ↦ le_rfl)
    have hP_int (s : ℕ) : Integrable (P s) μ := integrable_unit_mul_s_sq hf hσ x₁ hIID θ ε βFix
      hτ0 hτ1 hBG (t := s) (k := s + 1) (fun ω ↦ 1 - α (s + 1) ω / 4)
      (measurable_const.sub ((optEMAM_measurable_all hsg x₁ hξ θ ε βFix τ
        (s + 1)).2.2.2.2.2.2.1.div_const 4))
      (fun ω ↦ by linarith [optEMAMAlpha_le_one hτ1 sg x₁ (fun j ↦ ξ j ω) θ ε βFix (s + 1)])
      (fun ω ↦ by linarith [(optEMAMAlpha_pos hτ0 sg x₁ (fun j ↦ ξ j ω) θ ε βFix (s + 1)).le])
    have hαs_int (s : ℕ) := integrable_unit_mul_s_sq hf hσ x₁ hIID θ ε βFix hτ0 hτ1 hBG (t := s)
      (k := s) (α s) (optEMAM_measurable_all hsg x₁ hξ θ ε βFix τ s).2.2.2.2.2.2.1
      (fun ω ↦ (optEMAMAlpha_pos hτ0 ..).le) (fun ω ↦ optEMAMAlpha_le_one hτ1 ..)
    have hstep (t : ℕ) (ht : 1 ≤ t) :
        ∫ ω, α t ω * ‖st t ω‖ ^ 2 ∂μ ≤ 4 * (1 + gHat) * ∫ ω, (P (t - 1) ω - P t ω + B t ω) ∂μ := by
      have hdec := integral_mul_optEMAMS_sq_le hf hσ x₁ hIID hθ hε hβ0 hβ1 hτ0 hτ1 hBG ht
        (H := fun _ ↦ (1 : ℝ)) measurable_const (ae_of_all _ fun _ ↦ zero_le_one)
        (integrable_const 1)
      simp only [one_mul] at hdec
      have hB_int := integrable_optEMAMB hsg x₁ hξ L θ ε βFix hτ0 hτ1 hBG ht
      have hdec' : ∫ ω, ‖st t ω‖ ^ 2 ∂μ ≤ ∫ ω, P (t - 1) ω ∂μ + ∫ ω, B t ω ∂μ :=
        (hdec.trans_eq (integral_congr_ae (ae_of_all _ fun ω ↦ by
          dsimp [P, B, st, α]; rw [Nat.sub_add_cancel ht, optEMAMB_def, optEMAMGradEnergy_eq_sum]
          rfl))).trans_eq (integral_add (hP_int (t - 1)) hB_int)
      have hsplit_s : (fun ω ↦ P t ω + (4 * (1 + gHat))⁻¹ * (α t ω * ‖st t ω‖ ^ 2)) ≤ᵐ[μ]
          fun ω ↦ ‖st t ω‖ ^ 2 := by
        filter_upwards [ae_forall_Icc_norm_optEMAMG_le x₁ ξ θ ε βFix τ hBG (t + 1)] with ω hgω
        have hinv := inv_correctedRho_le hτ0 hτ1 hgHat.le (t := t + 1) t.succ_pos hgω
        simp only [Nat.add_sub_cancel, ← optEMAMAlpha_eq_correctedRho] at hinv
        have hαt := optEMAMAlpha_pos hτ0 sg x₁ (fun j ↦ ξ j ω) θ ε βFix t
        have hαn := optEMAMAlpha_pos hτ0 sg x₁ (fun j ↦ ξ j ω) θ ε βFix (t + 1)
        have hdiv : α t ω ≤ (1 + gHat) * α (t + 1) ω := by
          have h1 := mul_le_mul_of_nonneg_right hinv (mul_nonneg hαt.le hαn.le)
          field_simp [hαt.ne', hαn.ne'] at h1; dsimp [α]; linarith
        have hdiv' : (4 * (1 + gHat))⁻¹ * α t ω ≤ α (t + 1) ω / 4 := by
          rw [inv_mul_eq_div, div_le_div_iff₀ (by positivity) zero_lt_four]; linarith
        have := mul_le_mul_of_nonneg_right hdiv' (sq_nonneg ‖st t ω‖)
        dsimp [P]; linarith
      have hint_lhs : Integrable (fun ω ↦ P t ω + (4 * (1 + gHat))⁻¹ * (α t ω * ‖st t ω‖ ^ 2)) μ :=
        (hP_int t).add ((hαs_int t).const_mul _)
      have hint_s := (integral_mono_ae hint_lhs (hst_int t) hsplit_s).trans_eq' (by
        rw [integral_add (hP_int t) ((hαs_int t).const_mul _), integral_const_mul])
      have hP_sub : Integrable (fun ω ↦ P (t - 1) ω - P t ω) μ := (hP_int (t - 1)).sub (hP_int t)
      have hcomb : (4 * (1 + gHat))⁻¹ * ∫ ω, α t ω * ‖st t ω‖ ^ 2 ∂μ ≤
          ∫ ω, (P (t - 1) ω - P t ω + B t ω) ∂μ := by
        rw [integral_add hP_sub hB_int, integral_sub (hP_int (t - 1)) (hP_int t)]; linarith
      have hpos : (0 : ℝ) < 4 * (1 + gHat) := by positivity
      exact (mul_le_mul_of_nonneg_left hcomb hpos.le).trans_eq' (by field_simp [hpos.ne'])
    have hB_sum_int : Integrable (fun ω ↦ ∑ t ∈ Icc 1 (K + 1), B t ω) μ :=
      integrable_finsetSum _ fun t ht ↦
        integrable_optEMAMB hsg x₁ hξ L θ ε βFix hτ0 hτ1 hBG (mem_Icc.mp ht).1
    have hsum_rhs : ∑ t ∈ Icc 1 (K + 1), ∫ ω, (P (t - 1) ω - P t ω + B t ω) ∂μ =
        ∫ ω, (P 0 ω - P (K + 1) ω + ∑ t ∈ Icc 1 (K + 1), B t ω) ∂μ := by
      rw [← integral_finsetSum (f := fun t ω ↦ P (t - 1) ω - P t ω + B t ω) _ fun t ht ↦
        ((hP_int (t - 1)).sub (hP_int t)).add
          (integrable_optEMAMB hsg x₁ hξ L θ ε βFix hτ0 hτ1 hBG (mem_Icc.mp ht).1)]
      refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
      dsimp only; rw [sum_add_distrib, sum_Icc_telescope_sub (fun s ↦ P s ω) K.succ_pos]
    have hrhs_int : Integrable (fun ω ↦ P 0 ω - P (K + 1) ω + ∑ t ∈ Icc 1 (K + 1), B t ω) μ :=
      ((hP_int 0).sub (hP_int (K + 1))).add hB_sum_int
    let C_top : ℝ := gHat ^ 2 + optEMAMCb L θ ε τ gHat * Real.log (Real.exp 1 + ((K + 1 : ℕ) : ℝ))
    have hbound : ∫ ω, (P 0 ω - P (K + 1) ω + ∑ t ∈ Icc 1 (K + 1), B t ω) ∂μ ≤ C_top := by
      refine (integral_mono_ae hrhs_int (integrable_const C_top) ?_).trans_eq (by simp)
      filter_upwards [ae_norm_gradient_optEMAMX_le hσ x₁ hIID θ ε βFix τ hBG 0,
        ae_sum_Icc_optEMAMB_le x₁ ξ L θ ε βFix hτ0 hτ1 hBG (K + 1)] with ω hgrad0 hBω
      have hP0 : P 0 ω ≤ gHat ^ 2 := by
        have hα1 := (optEMAMAlpha_pos hτ0 sg x₁ (fun j ↦ ξ j ω) θ ε βFix 1).le
        have hs0 : ‖st 0 ω‖ ≤ gHat := by simpa [st, optEMAMS_zero] using hgrad0
        dsimp [P]; exact (mul_le_of_le_one_left (sq_nonneg _) (by linarith)).trans
          (by simpa using pow_le_pow_left₀ (norm_nonneg _) hs0 2)
      have hPK : 0 ≤ P (K + 1) ω := mul_nonneg (by
        linarith [optEMAMAlpha_le_one hτ1 sg x₁ (fun j ↦ ξ j ω) θ ε βFix (K + 1 + 1)]) (sq_nonneg _)
      dsimp [C_top]; linarith
    have hlog_ge := (one_le_log_exp_add (Nat.cast_nonneg (K + 1))).1
    have h4 : 0 ≤ 4 * (1 + gHat) := by positivity
    rw [integral_finsetSum _ fun t _ ↦ hαs_int t]
    calc ∑ t ∈ Icc 1 (K + 1), ∫ ω, α t ω * ‖st t ω‖ ^ 2 ∂μ
        ≤ ∑ t ∈ Icc 1 (K + 1), 4 * (1 + gHat) * ∫ ω, (P (t - 1) ω - P t ω + B t ω) ∂μ :=
          sum_le_sum fun t ht ↦ hstep t (mem_Icc.mp ht).1
      _ = 4 * (1 + gHat) * ∫ ω, (P 0 ω - P (K + 1) ω + ∑ t ∈ Icc 1 (K + 1), B t ω) ∂μ := by
          rw [← mul_sum, hsum_rhs]
      _ ≤ 4 * (1 + gHat) * (gHat ^ 2 * Real.log (Real.exp 1 + ((K + 1 : ℕ) : ℝ)) +
            optEMAMCb L θ ε τ gHat * Real.log (Real.exp 1 + ((K + 1 : ℕ) : ℝ))) :=
          mul_le_mul_of_nonneg_left (hbound.trans (add_le_add
            (le_mul_of_one_le_right (sq_nonneg _) hlog_ge) le_rfl)) h4
      _ = optEMAMCc L θ ε τ gHat * Real.log (Real.exp 1 + ((K + 1 : ℕ) : ℝ)) := by
          rw [optEMAMCc_def]; ring

end SumTailLemma

/-! ### Logarithmic objective growth (`lemma:OptEMAM:G:bound`) -/

section ObjectiveGrowthLemma

variable {n : ℕ} {Ω Ξ : Type*}

/-- Deterministic pathwise bound for `D_T := ∑ t ∈ Icc 1 T, γ_t^2 * ‖m_t‖^2` in
`\label{lemma:OptEMAM:G:bound}`: `D_T ≤ C_d * log (e + T)`. -/
theorem sum_Icc_optEMAMGamma_sq_mul_m_sq_le_of_forall
    (sg : EuclideanSpace ℝ (Fin n) → Ξ → EuclideanSpace ℝ (Fin n)) (x₁ : EuclideanSpace ℝ (Fin n))
    (ξ : ℕ → Ξ) (θ ε βFix : ℝ) {τ gHat : ℝ} (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1) (hgHat : 0 ≤ gHat)
    (T : ℕ) (hg : ∀ i : ℕ, 1 ≤ i → i ≤ T → ‖optEMAMG sg x₁ ξ θ ε βFix τ i‖ ≤ gHat) :
    ∑ t ∈ Finset.Icc 1 T, optEMAMGamma sg x₁ ξ θ ε βFix τ t ^ 2 *
        ‖optEMAMM sg x₁ ξ θ ε βFix τ t‖ ^ 2 ≤
      optEMAMCd τ gHat * Real.log (Real.exp 1 + (T : ℝ)) := by
  let m := optEMAMM sg x₁ ξ θ ε βFix τ; let g := optEMAMG sg x₁ ξ θ ε βFix τ
  let α := optEMAMAlpha sg x₁ ξ θ ε βFix τ; let γ := optEMAMGamma sg x₁ ξ θ ε βFix τ
  have hterm : ∀ t ∈ Icc 1 T, γ t ^ 2 * ‖m t‖ ^ 2 ≤
      ‖m t‖ ^ 2 / (1 + ∑ i ∈ Icc 1 t, ‖m i‖ ^ 2) := fun t ht ↦ by
    have hαpos := optEMAMAlpha_pos hτ0 sg x₁ ξ θ ε βFix t
    have hα1 := optEMAMAlpha_le_one hτ1 sg x₁ ξ θ ε βFix t
    have hdiv := optEMAMGamma_sq_div_alpha_le sg x₁ ξ θ ε βFix hτ0 (mem_Icc.mp ht).1
    have hsq : γ t ^ 2 ≤ 1 / (1 + ∑ i ∈ Icc 1 t, ‖m i‖ ^ 2) := by
      have hsum_nn : 0 ≤ ∑ i ∈ Icc 1 t, ‖m i‖ ^ 2 := sum_nonneg fun _ _ ↦ sq_nonneg _
      have h2 : γ t ^ 2 ≤ α t * (1 / (1 + ∑ i ∈ Icc 1 t, ‖m i‖ ^ 2)) := by
        have hmul := mul_le_mul_of_nonneg_left hdiv hαpos.le
        rw [mul_div_cancel₀ _ hαpos.ne'] at hmul
        exact hmul
      exact h2.trans (mul_le_of_le_one_left (by positivity) hα1)
    exact (mul_le_mul_of_nonneg_right hsq (sq_nonneg _)).trans_eq (by ring)
  have h1 := (sum_le_sum hterm).trans (sum_Icc_div_one_add_partialSum_le_log (T := T)
    (b := fun t ↦ ‖m t‖ ^ 2) fun _ _ ↦ sq_nonneg _)
  have hm_le := sum_Icc_norm_optEMAMM_sq_le_of_forall sg x₁ ξ θ ε βFix hτ0 hτ1 hgHat T hg
  have hg_le : ∑ t ∈ Icc 1 T, ‖g t‖ ^ 2 ≤ (T : ℝ) * gHat ^ 2 := by
    simpa [Nat.card_Icc, nsmul_eq_mul] using sum_le_sum fun i hi ↦
      pow_le_pow_left₀ (norm_nonneg _) (hg i (mem_Icc.mp hi).1 (mem_Icc.mp hi).2) 2
  have hM_bdd : ∑ t ∈ Icc 1 T, ‖m t‖ ^ 2 ≤ (optEMAMKappa τ gHat * gHat ^ 2) * (T : ℝ) := by
    rw [← optEMAMKappa_def] at hm_le
    exact hm_le.trans ((mul_le_mul_of_nonneg_left hg_le (optEMAMKappa_nonneg τ hgHat)).trans_eq
      (by ring))
  have hlog := Real.log_le_log (by linarith [sum_nonneg (s := Icc 1 T) fun t _ ↦ sq_nonneg ‖m t‖])
    (by linarith : 1 + ∑ t ∈ Icc 1 T, ‖m t‖ ^ 2 ≤ 1 + (optEMAMKappa τ gHat * gHat ^ 2) * (T : ℝ))
  have hmul := log_one_add_mul_le_mul_log_exp
    (mul_nonneg (optEMAMKappa_nonneg τ hgHat) (sq_nonneg gHat)) (Nat.cast_nonneg T)
  rw [← optEMAMCd_def] at hmul; exact h1.trans (hlog.trans hmul)

/-- **Lemma `lemma:OptEMAM:G:bound` (almost-sure `D_T` bound)**. -/
theorem ae_sum_Icc_optEMAMGamma_sq_mul_m_sq_le {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    {sg : EuclideanSpace ℝ (Fin n) → Ξ → EuclideanSpace ℝ (Fin n)} {gHat : ℝ}
    (x₁ : EuclideanSpace ℝ (Fin n)) (ξ : ℕ → Ω → Ξ) (θ ε βFix : ℝ) {τ : ℝ}
    (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1) (hBG : HasBoundedStochGrad
      (fun t ω ↦ optEMAMG sg x₁ (fun j ↦ ξ j ω) θ ε βFix τ t) μ gHat) (T : ℕ) :
    ∀ᵐ ω ∂μ, ∑ t ∈ Finset.Icc 1 T, optEMAMGamma sg x₁ (fun j ↦ ξ j ω) θ ε βFix τ t ^ 2 *
        ‖optEMAMM sg x₁ (fun j ↦ ξ j ω) θ ε βFix τ t‖ ^ 2 ≤
      optEMAMCd τ gHat * Real.log (Real.exp 1 + (T : ℝ)) :=
  (ae_forall_Icc_norm_optEMAMG_le x₁ ξ θ ε βFix τ hBG T).mono fun ω hω ↦
    sum_Icc_optEMAMGamma_sq_mul_m_sq_le_of_forall sg x₁ (fun j ↦ ξ j ω) θ ε βFix hτ0 hτ1
      (hasBoundedStochGrad_iff.mp hBG).1.le T hω

private lemma integrable_sum_Icc_optEMAMGamma_sq_mul_m_sq {mΩ : MeasurableSpace Ω}
    [MeasurableSpace Ξ] {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ}
    {sg : EuclideanSpace ℝ (Fin n) → Ξ → EuclideanSpace ℝ (Fin n)} {gHat : ℝ}
    (hsg : StronglyMeasurable (Function.uncurry sg)) (x₁ : EuclideanSpace ℝ (Fin n))
    {ξ : ℕ → Ω → Ξ} (hξ : ∀ t : ℕ, 1 ≤ t → Measurable[ℱ t] (ξ t)) (θ ε βFix : ℝ) {τ : ℝ}
    (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1) (hBG : HasBoundedStochGrad
      (fun t ω ↦ optEMAMG sg x₁ (fun j ↦ ξ j ω) θ ε βFix τ t) μ gHat) (T : ℕ) :
    Integrable (fun ω ↦ ∑ t ∈ Finset.Icc 1 T, optEMAMGamma sg x₁ (fun j ↦ ξ j ω) θ ε βFix τ t ^ 2 *
      ‖optEMAMM sg x₁ (fun j ↦ ξ j ω) θ ε βFix τ t‖ ^ 2) μ := by
  refine integrable_finsetSum _ fun t _ ↦ ?_
  have hc := optEMAM_measurable_all hsg x₁ hξ θ ε βFix τ t
  refine integrable_of_meas_ae_bound μ (ℱ.le t)
    ((hc.2.2.2.2.2.2.2.1.pow_const 2).mul ((continuous_norm.measurable.comp hc.2.1).pow_const 2))
    (gHat ^ 2) ?_
  filter_upwards [ae_norm_optEMAMM_le x₁ ξ θ ε βFix hτ0 hτ1 hBG t] with ω hω
  have hγ0 := (optEMAMGamma_pos hτ0 sg x₁ (fun j ↦ ξ j ω) θ ε βFix t).le
  have hγ1 := optEMAMGamma_le_one hτ1 sg x₁ (fun j ↦ ξ j ω) θ ε βFix t
  rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))]
  exact (mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ hγ0 hγ1)).trans
    (pow_le_pow_left₀ (norm_nonneg _) hω 2)

/-- **Lemma `lemma:OptEMAM:G:bound` (Expected objective growth)**:
for `1 ≤ T`, `E[f(x_T) - f_*] ≤ C_f * log (e + T)`. -/
theorem integral_f_sub_optEMAMX_le {mΩ : MeasurableSpace Ω} [MeasurableSpace Ξ]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ} {D : Measure Ξ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {L : ℝ} (hf : Optimization.IsLipschitzGrad L f)
    {fStar : ℝ} (hfF : IsLowerBounded f fStar)
    {sg : EuclideanSpace ℝ (Fin n) → Ξ → EuclideanSpace ℝ (Fin n)} {σ gHat : ℝ}
    (hσ : IsStochGradOracle f sg D σ) (x₁ : EuclideanSpace ℝ (Fin n)) {ξ : ℕ → Ω → Ξ}
    (hIID : IsAdaptedIIDNoise ξ ℱ μ D) {θ ε βFix τ : ℝ} (hθ : 0 < θ) (hε0 : 0 < ε)
    (hε1 : ε ≤ 1) (hβ0 : 0 ≤ βFix) (hβ1 : βFix ≤ 1) (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1)
    (hBG : HasBoundedStochGrad
      (fun t ω ↦ optEMAMG sg x₁ (fun j ↦ ξ j ω) θ ε βFix τ t) μ gHat)
    {T : ℕ} (hT : 1 ≤ T) :
    ∫ ω, (f (optEMAMX sg x₁ (fun j ↦ ξ j ω) θ ε βFix τ T) - fStar) ∂μ ≤
      optEMAMCf (f x₁) fStar L θ ε τ gHat * Real.log (Real.exp 1 + (T : ℝ)) := by
  have hsg := (isStochGradOracle_iff.mp hσ).2.1; have hξ := (isAdaptedIIDNoise_iff.mp hIID).1
  have hgHat := (hasBoundedStochGrad_iff.mp hBG).1
  let x s ω := optEMAMX sg x₁ (fun j ↦ ξ j ω) θ ε βFix τ s
  let m s ω := optEMAMM sg x₁ (fun j ↦ ξ j ω) θ ε βFix τ s
  let γ s ω := optEMAMGamma sg x₁ (fun j ↦ ξ j ω) θ ε βFix τ s
  let st s ω := optEMAMS f sg x₁ (fun j ↦ ξ j ω) θ ε βFix τ s
  let c₁ : ℝ := θ / (2 * ε ^ 2) * (1 + gHat); let c₂ : ℝ := L * θ ^ 2 / (2 * ε ^ 2)
  have hc₁ : 0 ≤ c₁ := by dsimp [c₁]; positivity
  have hc₂ : 0 ≤ c₂ := by have := hf.nonneg; dsimp [c₂]; positivity
  have hdesc_all : ∀ᵐ ω ∂μ, ∀ t ∈ Icc 1 (T - 1), f (x (t + 1) ω) - f (x t ω) ≤
      c₁ * γ t ω * ‖st t ω‖ ^ 2 + c₂ * γ t ω ^ 2 * ‖m t ω‖ ^ 2 := by
    rw [ae_all_iff]; intro t; by_cases ht : t ∈ Icc 1 (T - 1)
    · filter_upwards [ae_optEMAM_descent_ineq hf sg x₁ ξ hθ hε0 hε1 hβ0 hβ1 hτ0 hτ1 hBG t]
        with ω hω _
      have := (optEMAMGamma_pos hτ0 sg x₁ (fun j ↦ ξ j ω) θ ε βFix t).le
      have hpos : 0 ≤ (θ / (2 * (1 + gHat))) * γ t ω * ‖gradient f (x t ω)‖ ^ 2 := by positivity
      linarith [hω.1]
    · exact ae_of_all _ fun _ h ↦ (ht h).elim
  have hpt : (fun ω ↦ f (x T ω) - fStar) ≤ᵐ[μ] fun ω ↦ (f x₁ - fStar) +
      c₁ * ∑ t ∈ Icc 1 T, γ t ω * ‖st t ω‖ ^ 2 + c₂ * ∑ t ∈ Icc 1 T, γ t ω ^ 2 * ‖m t ω‖ ^ 2 := by
    filter_upwards [hdesc_all] with ω hω
    have htele := (sum_Icc_telescope_succ_sub (fun s ↦ f (x s ω)) hT).symm
    have hx1 : x 1 ω = x₁ := by dsimp [x]; rw [optEMAMX_eq, optEMAX_one]
    rw [hx1] at htele
    have hsum1 : ∑ t ∈ Icc 1 (T - 1), (f (x (t + 1) ω) - f (x t ω)) ≤
        c₁ * ∑ t ∈ Icc 1 (T - 1), γ t ω * ‖st t ω‖ ^ 2 +
          c₂ * ∑ t ∈ Icc 1 (T - 1), γ t ω ^ 2 * ‖m t ω‖ ^ 2 :=
      (sum_le_sum hω).trans_eq (by simp only [sum_add_distrib, ← mul_sum, mul_assoc])
    have hsub1 : ∑ t ∈ Icc 1 (T - 1), γ t ω * ‖st t ω‖ ^ 2 ≤
        ∑ t ∈ Icc 1 T, γ t ω * ‖st t ω‖ ^ 2 := sum_le_sum_of_subset_of_nonneg
      (Icc_subset_Icc_right (Nat.sub_le T 1)) fun t _ _ ↦ mul_nonneg
        (optEMAMGamma_pos hτ0 sg x₁ (fun j ↦ ξ j ω) θ ε βFix t).le (sq_nonneg _)
    have hsub2 : ∑ t ∈ Icc 1 (T - 1), γ t ω ^ 2 * ‖m t ω‖ ^ 2 ≤
        ∑ t ∈ Icc 1 T, γ t ω ^ 2 * ‖m t ω‖ ^ 2 := sum_le_sum_of_subset_of_nonneg
      (Icc_subset_Icc_right (Nat.sub_le T 1)) fun t _ _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _)
    linarith [htele, mul_le_mul_of_nonneg_left hsub1 hc₁, mul_le_mul_of_nonneg_left hsub2 hc₂,
      isLowerBounded_iff.mp hfF (x T ω)]
  have hint_F : Integrable (fun ω ↦ f (x T ω) - fStar) μ := by
    obtain ⟨hαm, hβm, hγm⟩ := optEMAM_measurable_rules βFix
    simpa only [x, optEMAMX_eq] using integrable_f_sub_optEMAX hf hfF hsg x₁ hξ hθ hε0 hαm hβm hγm
      (fun ω k ↦ (optEMAMAlpha_eq ..) ▸ ⟨(optEMAMAlpha_pos hτ0 ..).le, optEMAMAlpha_le_one hτ1 ..⟩)
      (fun ω k ↦ (optEMAMGamma_eq ..) ▸ ⟨(optEMAMGamma_pos hτ0 ..).le, optEMAMGamma_le_one hτ1 ..⟩)
      (hasBoundedStochGrad_optEMA_of_optEMAM hBG) T
  have hint_U : Integrable (fun ω ↦ ∑ t ∈ Icc 1 T, γ t ω * ‖st t ω‖ ^ 2) μ :=
    integrable_finsetSum _ fun t _ ↦ integrable_unit_mul_s_sq hf hσ x₁ hIID θ ε βFix hτ0 hτ1 hBG
      (t := t) (k := t) (γ t) (optEMAM_measurable_all hsg x₁ hξ θ ε βFix τ t).2.2.2.2.2.2.2.1
      (fun ω ↦ (optEMAMGamma_pos hτ0 ..).le) (fun ω ↦ optEMAMGamma_le_one hτ1 ..)
  have hint_D := integrable_sum_Icc_optEMAMGamma_sq_mul_m_sq hsg x₁ hξ θ ε βFix hτ0 hτ1 hBG T
  have hint_1 : Integrable (fun ω ↦ (f x₁ - fStar) + c₁ * ∑ t ∈ Icc 1 T, γ t ω * ‖st t ω‖ ^ 2) μ :=
    (integrable_const _).add (hint_U.const_mul c₁)
  have hint_rhs : Integrable (fun ω ↦ (f x₁ - fStar) +
      c₁ * ∑ t ∈ Icc 1 T, γ t ω * ‖st t ω‖ ^ 2 + c₂ * ∑ t ∈ Icc 1 T, γ t ω ^ 2 * ‖m t ω‖ ^ 2) μ :=
    hint_1.add (hint_D.const_mul c₂)
  have hE := (integral_mono_ae hint_F hint_rhs hpt).trans_eq (by
    rw [integral_add hint_1 (hint_D.const_mul c₂), integral_add (integrable_const _)
      (hint_U.const_mul c₁), integral_const_mul, integral_const_mul, integral_const,
      Measure.real_def, measure_univ, ENNReal.toReal_one, one_smul])
  have hEU := (integral_sum_Icc_optEMAMGamma_mul_s_sq_le_alpha hf hσ x₁ hIID θ ε βFix hτ0 hτ1 hBG
    T).trans (integral_sum_Icc_optEMAMAlpha_mul_s_sq_le hf hσ x₁ hIID hθ hε0 hβ0 hβ1 hτ0 hτ1 hBG T)
  have hED : ∫ ω, ∑ t ∈ Icc 1 T, γ t ω ^ 2 * ‖m t ω‖ ^ 2 ∂μ ≤
      optEMAMCd τ gHat * Real.log (Real.exp 1 + (T : ℝ)) :=
    (integral_mono_ae hint_D (integrable_const _)
      (ae_sum_Icc_optEMAMGamma_sq_mul_m_sq_le x₁ ξ θ ε βFix hτ0 hτ1 hBG T)).trans_eq
      (by simp only [integral_const, Measure.real_def, measure_univ, ENNReal.toReal_one, one_smul])
  have hlog1 := (one_le_log_exp_add (Nat.cast_nonneg T)).1
  have hfx1 : 0 ≤ f x₁ - fStar := sub_nonneg.mpr (isLowerBounded_iff.mp hfF x₁)
  dsimp only [γ, st, m] at hE hED
  have hEU' := mul_le_mul_of_nonneg_left hEU hc₁
  have hED' := mul_le_mul_of_nonneg_left hED hc₂
  calc ∫ ω, (f (x T ω) - fStar) ∂μ
      ≤ (f x₁ - fStar) + c₁ * (optEMAMCc L θ ε τ gHat * Real.log (Real.exp 1 + (T : ℝ))) +
          c₂ * (optEMAMCd τ gHat * Real.log (Real.exp 1 + (T : ℝ))) := by linarith
    _ ≤ optEMAMCf (f x₁) fStar L θ ε τ gHat * Real.log (Real.exp 1 + (T : ℝ)) := by
        rw [optEMAMCf_def]; dsimp [c₁, c₂]; linarith [le_mul_of_one_le_right hfx1 hlog1]

end ObjectiveGrowthLemma

end Papers.arxiv_2603_09923
