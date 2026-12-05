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

public import Papers.arxiv_2603_09923.SupportingLemmas

import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Basic OptEMA-M Trajectory Bounds, Tracking Error Recursion, and One-Step Descent

Foundational lemmas for OptEMA-M (`α_t = ρ_t`, `β_t = βFix`,
`γ_t = min α_t (√α_t / √(1 + M_t))`) in Ganzhao Yuan, *OptEMA: Adaptive Exponential Moving
Average for Stochastic Optimization with Zero-Noise Optimality* (`arXiv:2603.09923`).

## Main declarations

* **Schedule & API**: `optEMAMAlpha_eq_correctedRho`, `optEMAMAlpha_{pos,le_one,antitone}`,
  `optEMAMGamma_{pos,le_alpha,le_one,antitone}`, `optEMAMV_coord_nonneg`, `optEMAMS`,
  `optEMAM_measurable_all`, `ae_norm_optEMAM{M,V,X_sub,S}_le`, `ae_norm_gradient_optEMAMX_le`.
* **`\label{lemma:bound:m:using:g:1}`**: `sum_Icc_norm_optEMAMM_sq_le_of_forall`,
  `ae_sum_Icc_norm_optEMAMM_sq_le`.
* **`\label{lemma:bound:EMA:M:v}`**: `ae_optEMAM_v_and_s_bounds`.
* **`\label{lemma:bound:eee:1}`**: `condExp_optEMAMS_sq_ae_le`, `integral_mul_optEMAMS_sq_le`.
* **`\label{lemma:OptEMA:M:suff:dec}`**: `optEMAM_descent_ineq_of_norm_v_le`,
  `ae_optEMAM_descent_ineq`.

## Source correspondence

Section 4.1 and Appendices `\label{app:lemma:bound:m:using:g:1}`,
`\label{app:lemma:OptEMA:M:suff:dec}`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Finset MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace

namespace Papers.arxiv_2603_09923

/-! ### Schedule, recurrence, and almost-sure bounds for OptEMA-M -/

section OptEMAMSchedule

variable {n : ℕ} {Ω Ξ : Type*}

private lemma optEMAG_eq_optEMAMG (sg : EuclideanSpace ℝ (Fin n) → Ξ → EuclideanSpace ℝ (Fin n))
    (x₁ : EuclideanSpace ℝ (Fin n)) (ξ : ℕ → Ξ) (θ ε βFix τ : ℝ) :
    optEMAG sg x₁ ξ θ ε τ (fun _ r ↦ r) (fun _ _ ↦ βFix) optEMAMGammaRule =
      optEMAMG sg x₁ ξ θ ε βFix τ := funext fun _ ↦ (optEMAMG_eq ..).symm

private lemma hasBoundedStochGrad_optEMA_of_optEMAM {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    {sg : EuclideanSpace ℝ (Fin n) → Ξ → EuclideanSpace ℝ (Fin n)} {gHat : ℝ}
    {x₁ : EuclideanSpace ℝ (Fin n)} {ξ : ℕ → Ω → Ξ} {θ ε βFix τ : ℝ} (hBG : HasBoundedStochGrad
      (fun t ω ↦ optEMAMG sg x₁ (fun j ↦ ξ j ω) θ ε βFix τ t) μ gHat) :
    HasBoundedStochGrad (fun t ω ↦ optEMAG sg x₁ (fun j ↦ ξ j ω) θ ε τ
      (fun _ r ↦ r) (fun _ _ ↦ βFix) optEMAMGammaRule t) μ gHat :=
  hasBoundedStochGrad_iff.mpr ⟨(hasBoundedStochGrad_iff.mp hBG).1, fun t ht ↦ by
    simpa only [← optEMAMG_eq] using (hasBoundedStochGrad_iff.mp hBG).2 t ht⟩

private lemma ae_forall_Icc_norm_optEMAMG_le {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    {sg : EuclideanSpace ℝ (Fin n) → Ξ → EuclideanSpace ℝ (Fin n)} {gHat : ℝ}
    (x₁ : EuclideanSpace ℝ (Fin n)) (ξ : ℕ → Ω → Ξ) (θ ε βFix τ : ℝ) (hBG : HasBoundedStochGrad
      (fun t ω ↦ optEMAMG sg x₁ (fun j ↦ ξ j ω) θ ε βFix τ t) μ gHat) (T : ℕ) :
    ∀ᵐ ω ∂μ, ∀ i : ℕ, 1 ≤ i → i ≤ T →
      ‖optEMAMG sg x₁ (fun j ↦ ξ j ω) θ ε βFix τ i‖ ≤ gHat := by
  rw [ae_all_iff]; exact fun i ↦ if hi : 1 ≤ i ∧ i ≤ T then
    ((hasBoundedStochGrad_iff.mp hBG).2 i hi.1).mono fun _ h _ _ ↦ h
  else ae_of_all _ fun _ hi1 hiT ↦ (hi ⟨hi1, hiT⟩).elim

section RecurrenceIdentities
variable (sg : EuclideanSpace ℝ (Fin n) → Ξ → EuclideanSpace ℝ (Fin n))
  (x₁ : EuclideanSpace ℝ (Fin n)) (ξ : ℕ → Ξ) (θ ε βFix τ : ℝ)
@[simp] theorem optEMAMX_zero : optEMAMX sg x₁ ξ θ ε βFix τ 0 = x₁ :=
  optEMAMX_eq .. ▸ optEMAX_zero ..
@[simp] theorem optEMAMM_zero : optEMAMM sg x₁ ξ θ ε βFix τ 0 = 0 :=
  optEMAMM_eq .. ▸ optEMAM_zero ..
@[simp] theorem optEMAMGamma_zero : optEMAMGamma sg x₁ ξ θ ε βFix τ 0 = 1 :=
  optEMAMGamma_eq .. ▸ optEMAGamma_zero ..
theorem optEMAMX_succ (k : ℕ) : optEMAMX sg x₁ ξ θ ε βFix τ (k + 1) =
    optEMAMX sg x₁ ξ θ ε βFix τ k - (θ * optEMAMGamma sg x₁ ξ θ ε βFix τ k) • vecDiv
      (optEMAMM sg x₁ ξ θ ε βFix τ k) (scalarAddVec ε (vecSqrt (optEMAMV sg x₁ ξ θ ε βFix τ k))) :=
  by rw [optEMAMX_eq, optEMAX_succ, ← optEMAMX_eq, ← optEMAMGamma_eq, ← optEMAMM_eq, ← optEMAMV_eq]
theorem optEMAMM_succ (k : ℕ) : optEMAMM sg x₁ ξ θ ε βFix τ (k + 1) =
    (1 - optEMAMAlpha sg x₁ ξ θ ε βFix τ (k + 1)) • optEMAMM sg x₁ ξ θ ε βFix τ k +
      optEMAMAlpha sg x₁ ξ θ ε βFix τ (k + 1) • optEMAMG sg x₁ ξ θ ε βFix τ (k + 1) := by
  rw [optEMAMM_eq, optEMAM_succ, ← optEMAMAlpha_eq, ← optEMAMM_eq, ← optEMAMG_eq]
theorem optEMAMGamma_succ (k : ℕ) : optEMAMGamma sg x₁ ξ θ ε βFix τ (k + 1) = optEMAMGammaRule
    (optEMAMAlpha sg x₁ ξ θ ε βFix τ (k + 1)) (optEMAMMNormSum sg x₁ ξ θ ε βFix τ (k + 1)) := by
  rw [optEMAMGamma_eq, optEMAGamma_succ, ← optEMAMAlpha_eq, ← optEMAMMNormSum_eq]
theorem optEMAMMNormSum_succ (k : ℕ) : optEMAMMNormSum sg x₁ ξ θ ε βFix τ (k + 1) =
    optEMAMMNormSum sg x₁ ξ θ ε βFix τ k + ‖optEMAMM sg x₁ ξ θ ε βFix τ (k + 1)‖ ^ 2 := by
  rw [optEMAMMNormSum_eq, optEMAMNormSum_succ, ← optEMAMMNormSum_eq, ← optEMAMM_eq]
theorem optEMAMGradEnergy_succ (k : ℕ) : optEMAMGradEnergy sg x₁ ξ θ ε βFix τ (k + 1) =
    optEMAMGradEnergy sg x₁ ξ θ ε βFix τ k + ‖optEMAMG sg x₁ ξ θ ε βFix τ (k + 1)‖ ^ 2 := by
  rw [optEMAMGradEnergy_eq, optEMAGradEnergy_succ, ← optEMAMGradEnergy_eq, ← optEMAMG_eq]
theorem optEMAMGradEnergy_eq_gradEnergy (t : ℕ) :
    optEMAMGradEnergy sg x₁ ξ θ ε βFix τ t = gradEnergy (optEMAMG sg x₁ ξ θ ε βFix τ) t := by
  rw [optEMAMGradEnergy_eq, optEMAGradEnergy_eq_gradEnergy, optEMAG_eq_optEMAMG]
theorem optEMAMGradEnergy_eq_sum (t : ℕ) : optEMAMGradEnergy sg x₁ ξ θ ε βFix τ t =
    ∑ i ∈ Finset.Icc 1 t, ‖optEMAMG sg x₁ ξ θ ε βFix τ i‖ ^ 2 := by
  rw [optEMAMGradEnergy_eq_gradEnergy, gradEnergy_def]
theorem optEMAMGradEnergy_nonneg (t : ℕ) : 0 ≤ optEMAMGradEnergy sg x₁ ξ θ ε βFix τ t :=
  (optEMAMGradEnergy_eq_gradEnergy ..).symm ▸ gradEnergy_nonneg _ t
theorem optEMAMMNormSum_nonneg (t : ℕ) : 0 ≤ optEMAMMNormSum sg x₁ ξ θ ε βFix τ t :=
  (optEMAMMNormSum_eq ..).symm ▸ optEMAMNormSum_nonneg ..
end RecurrenceIdentities

/-- For OptEMA-M, `α_t` equals `correctedRho τ (optEMAMG ...) t` at every step `t : ℕ`. -/
theorem optEMAMAlpha_eq_correctedRho (sg : EuclideanSpace ℝ (Fin n) → Ξ → EuclideanSpace ℝ (Fin n))
    (x₁ : EuclideanSpace ℝ (Fin n)) (ξ : ℕ → Ξ) (θ ε βFix τ : ℝ) (t : ℕ) :
    optEMAMAlpha sg x₁ ξ θ ε βFix τ t = correctedRho τ (optEMAMG sg x₁ ξ θ ε βFix τ) t := by
  cases t with
  | zero => rw [optEMAMAlpha_eq, optEMAAlpha_zero, correctedRho_zero]
  | succ k => rw [optEMAMAlpha_eq, optEMAAlpha_succ, optEMARho_eq_correctedRho, optEMAG_eq_optEMAMG]
/-- Positivity `0 < α_t` for OptEMA-M whenever `0 ≤ τ`. -/
theorem optEMAMAlpha_pos {τ : ℝ} (hτ0 : 0 ≤ τ)
    (sg : EuclideanSpace ℝ (Fin n) → Ξ → EuclideanSpace ℝ (Fin n)) (x₁ : EuclideanSpace ℝ (Fin n))
    (ξ : ℕ → Ξ) (θ ε βFix : ℝ) (t : ℕ) : 0 < optEMAMAlpha sg x₁ ξ θ ε βFix τ t :=
  (optEMAMAlpha_eq_correctedRho ..).symm ▸ correctedRho_pos hτ0 _ t
/-- Upper bound `α_t ≤ 1` for OptEMA-M whenever `τ ≤ 1`. -/
theorem optEMAMAlpha_le_one {τ : ℝ} (hτ1 : τ ≤ 1)
    (sg : EuclideanSpace ℝ (Fin n) → Ξ → EuclideanSpace ℝ (Fin n)) (x₁ : EuclideanSpace ℝ (Fin n))
    (ξ : ℕ → Ξ) (θ ε βFix : ℝ) (t : ℕ) : optEMAMAlpha sg x₁ ξ θ ε βFix τ t ≤ 1 :=
  (optEMAMAlpha_eq_correctedRho ..).symm ▸ correctedRho_le_one hτ1 _ t
/-- Pathwise monotonicity `α_t ≤ α_s` for `s ≤ t` in OptEMA-M when `0 ≤ τ ≤ 1`. -/
theorem optEMAMAlpha_antitone {τ : ℝ} (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1)
    (sg : EuclideanSpace ℝ (Fin n) → Ξ → EuclideanSpace ℝ (Fin n)) (x₁ : EuclideanSpace ℝ (Fin n))
    (ξ : ℕ → Ξ) (θ ε βFix : ℝ) {s t : ℕ} (hst : s ≤ t) :
    optEMAMAlpha sg x₁ ξ θ ε βFix τ t ≤ optEMAMAlpha sg x₁ ξ θ ε βFix τ s :=
  by simp_rw [optEMAMAlpha_eq_correctedRho]; exact correctedRho_antitone hτ0 hτ1 _ hst

/-- Positivity `0 < γ_t` for OptEMA-M whenever `0 ≤ τ`. -/
theorem optEMAMGamma_pos {τ : ℝ} (hτ0 : 0 ≤ τ)
    (sg : EuclideanSpace ℝ (Fin n) → Ξ → EuclideanSpace ℝ (Fin n)) (x₁ : EuclideanSpace ℝ (Fin n))
    (ξ : ℕ → Ξ) (θ ε βFix : ℝ) (t : ℕ) : 0 < optEMAMGamma sg x₁ ξ θ ε βFix τ t := by
  cases t with | zero => simp | succ k =>
    rw [optEMAMGamma_succ, optEMAMGammaRule_def]
    have := optEMAMAlpha_pos hτ0 sg x₁ ξ θ ε βFix (k + 1)
    have := optEMAMMNormSum_nonneg sg x₁ ξ θ ε βFix τ (k + 1); exact lt_min ‹_› (by positivity)
/-- Every OptEMA-M stepsize satisfies `γ_t ≤ α_t`. -/
theorem optEMAMGamma_le_alpha (sg : EuclideanSpace ℝ (Fin n) → Ξ → EuclideanSpace ℝ (Fin n))
    (x₁ : EuclideanSpace ℝ (Fin n)) (ξ : ℕ → Ξ) (θ ε βFix τ : ℝ) (t : ℕ) :
    optEMAMGamma sg x₁ ξ θ ε βFix τ t ≤ optEMAMAlpha sg x₁ ξ θ ε βFix τ t :=
  Nat.casesOn t (by rw [optEMAMGamma_zero, optEMAMAlpha_eq, optEMAAlpha_zero])
    fun k ↦ by rw [optEMAMGamma_succ, optEMAMGammaRule_def]; exact min_le_left _ _
/-- Upper bound `γ_t ≤ 1` for OptEMA-M whenever `τ ≤ 1`. -/
theorem optEMAMGamma_le_one {τ : ℝ} (hτ1 : τ ≤ 1)
    (sg : EuclideanSpace ℝ (Fin n) → Ξ → EuclideanSpace ℝ (Fin n)) (x₁ : EuclideanSpace ℝ (Fin n))
    (ξ : ℕ → Ξ) (θ ε βFix : ℝ) (t : ℕ) : optEMAMGamma sg x₁ ξ θ ε βFix τ t ≤ 1 :=
  (optEMAMGamma_le_alpha ..).trans (optEMAMAlpha_le_one hτ1 ..)
/-- Pathwise monotonicity `γ_t ≤ γ_s` for `s ≤ t` in OptEMA-M when `0 ≤ τ ≤ 1`. -/
theorem optEMAMGamma_antitone {τ : ℝ} (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1)
    (sg : EuclideanSpace ℝ (Fin n) → Ξ → EuclideanSpace ℝ (Fin n)) (x₁ : EuclideanSpace ℝ (Fin n))
    (ξ : ℕ → Ξ) (θ ε βFix : ℝ) {s t : ℕ} (hst : s ≤ t) :
    optEMAMGamma sg x₁ ξ θ ε βFix τ t ≤ optEMAMGamma sg x₁ ξ θ ε βFix τ s := by
  refine antitone_nat_of_succ_le (fun k ↦ ?_) hst; cases k with
  | zero => rw [optEMAMGamma_zero]; exact optEMAMGamma_le_one hτ1 ..
  | succ m =>
    rw [optEMAMGamma_succ, optEMAMGamma_succ]; simp only [optEMAMGammaRule_def]
    have hα := optEMAMAlpha_antitone hτ0 hτ1 sg x₁ ξ θ ε βFix (Nat.le_succ (m + 1))
    have := (optEMAMAlpha_pos hτ0 sg x₁ ξ θ ε βFix (m + 1 + 1)).le
    have := optEMAMMNormSum_nonneg sg x₁ ξ θ ε βFix τ (m + 1)
    have hM := (optEMAMMNormSum_succ sg x₁ ξ θ ε βFix τ (m + 1)).symm ▸
      le_add_of_nonneg_right (sq_nonneg ‖optEMAMM sg x₁ ξ θ ε βFix τ (m + 1 + 1)‖)
    exact min_le_min hα (by gcongr)

/-- Coordinatewise nonnegativity of `v_t` for OptEMA-M (`0 ≤ βFix ≤ 1`, `0 ≤ τ ≤ 1`). -/
theorem optEMAMV_coord_nonneg {βFix τ : ℝ} (hβ0 : 0 ≤ βFix) (hβ1 : βFix ≤ 1)
    (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1) (sg : EuclideanSpace ℝ (Fin n) → Ξ → EuclideanSpace ℝ (Fin n))
    (x₁ : EuclideanSpace ℝ (Fin n)) (ξ : ℕ → Ξ) (θ ε : ℝ) (t : ℕ) (i : Fin n) :
    0 ≤ optEMAMV sg x₁ ξ θ ε βFix τ t i :=
  (optEMAMV_eq ..).symm ▸ optEMAV_coord_nonneg sg x₁ ξ θ ε τ (fun _ r ↦ r) (fun _ _ ↦ βFix)
    optEMAMGammaRule (fun _ _ _ _ ↦ hβ0) (fun _ _ _ _ ↦ hβ1) (hτ0 := hτ0) (hτ1 := hτ1) t i

/-- Gradient tracking error `s_t := m_t - ∇f(x_t)` for OptEMA-M. -/
def optEMAMS (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (sg : EuclideanSpace ℝ (Fin n) → Ξ → EuclideanSpace ℝ (Fin n)) (x₁ : EuclideanSpace ℝ (Fin n))
    (ξ : ℕ → Ξ) (θ ε βFix τ : ℝ) (t : ℕ) : EuclideanSpace ℝ (Fin n) :=
  optEMAMM sg x₁ ξ θ ε βFix τ t - gradient f (optEMAMX sg x₁ ξ θ ε βFix τ t)
theorem optEMAMS_def (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (sg : EuclideanSpace ℝ (Fin n) → Ξ → EuclideanSpace ℝ (Fin n)) (x₁ : EuclideanSpace ℝ (Fin n))
    (ξ : ℕ → Ξ) (θ ε βFix τ : ℝ) (t : ℕ) : optEMAMS f sg x₁ ξ θ ε βFix τ t =
    optEMAMM sg x₁ ξ θ ε βFix τ t - gradient f (optEMAMX sg x₁ ξ θ ε βFix τ t) := by rfl
@[simp] theorem optEMAMS_zero (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (sg : EuclideanSpace ℝ (Fin n) → Ξ → EuclideanSpace ℝ (Fin n)) (x₁ : EuclideanSpace ℝ (Fin n))
    (ξ : ℕ → Ξ) (θ ε βFix τ : ℝ) : optEMAMS f sg x₁ ξ θ ε βFix τ 0 = -gradient f x₁ := by
  simp [optEMAMS_def]

/-- Filtration measurability for all OptEMA-M step-`k` quantities and `x_{k+1}`. -/
theorem optEMAM_measurable_all {mΩ : MeasurableSpace Ω} [MeasurableSpace Ξ]
    {sg : EuclideanSpace ℝ (Fin n) → Ξ → EuclideanSpace ℝ (Fin n)}
    (hsg : StronglyMeasurable (Function.uncurry sg)) (x₁ : EuclideanSpace ℝ (Fin n))
    {ℱ : Filtration ℕ mΩ} {ξ : ℕ → Ω → Ξ} (hξ : ∀ t : ℕ, 1 ≤ t → Measurable[ℱ t] (ξ t))
    (θ ε βFix τ : ℝ) (k : ℕ) :
    Measurable[ℱ k] (fun ω ↦ optEMAMX sg x₁ (fun j ↦ ξ j ω) θ ε βFix τ k) ∧
      Measurable[ℱ k] (fun ω ↦ optEMAMM sg x₁ (fun j ↦ ξ j ω) θ ε βFix τ k) ∧
      Measurable[ℱ k] (fun ω ↦ optEMAMV sg x₁ (fun j ↦ ξ j ω) θ ε βFix τ k) ∧
      Measurable[ℱ k] (fun ω ↦ optEMAMG sg x₁ (fun j ↦ ξ j ω) θ ε βFix τ k) ∧
      Measurable[ℱ k] (fun ω ↦ optEMAMGradEnergy sg x₁ (fun j ↦ ξ j ω) θ ε βFix τ k) ∧
      Measurable[ℱ k] (fun ω ↦ optEMAMMNormSum sg x₁ (fun j ↦ ξ j ω) θ ε βFix τ k) ∧
      Measurable[ℱ k] (fun ω ↦ optEMAMAlpha sg x₁ (fun j ↦ ξ j ω) θ ε βFix τ k) ∧
      Measurable[ℱ k] (fun ω ↦ optEMAMGamma sg x₁ (fun j ↦ ξ j ω) θ ε βFix τ k) ∧
      Measurable[ℱ k] (fun ω ↦ optEMAMX sg x₁ (fun j ↦ ξ j ω) θ ε βFix τ (k + 1)) := by
  obtain ⟨hα, hβ, hγ⟩ := optEMAM_measurable_rules βFix
  have h := optEMA_measurable_all hsg x₁ hξ θ ε τ (chooseAlpha := fun _ r ↦ r)
    (chooseBeta := fun _ _ ↦ βFix) (chooseGamma := optEMAMGammaRule) hα hβ hγ k
  simp_rw [optEMAMX_eq, optEMAMM_eq, optEMAMV_eq, optEMAMG_eq, optEMAMGradEnergy_eq,
    optEMAMMNormSum_eq, optEMAMAlpha_eq, optEMAMGamma_eq]
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1,
    h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2⟩

/-- Almost-sure momentum norm bound `‖m_t‖ ≤ gHat` for OptEMA-M (`0 ≤ τ ≤ 1`). -/
theorem ae_norm_optEMAMM_le {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    {sg : EuclideanSpace ℝ (Fin n) → Ξ → EuclideanSpace ℝ (Fin n)} {gHat : ℝ}
    (x₁ : EuclideanSpace ℝ (Fin n)) (ξ : ℕ → Ω → Ξ) (θ ε βFix : ℝ) {τ : ℝ} (hτ0 : 0 ≤ τ)
    (hτ1 : τ ≤ 1) (hBG : HasBoundedStochGrad
      (fun t ω ↦ optEMAMG sg x₁ (fun j ↦ ξ j ω) θ ε βFix τ t) μ gHat) (t : ℕ) :
    ∀ᵐ ω ∂μ, ‖optEMAMM sg x₁ (fun j ↦ ξ j ω) θ ε βFix τ t‖ ≤ gHat :=
  (ae_forall_Icc_norm_optEMAMG_le x₁ ξ θ ε βFix τ hBG t).mono fun ω hω ↦ (optEMAMM_eq ..) ▸
    norm_optEMAM_le_of_forall sg x₁ (fun j ↦ ξ j ω) θ ε τ _ _ _
      (hasBoundedStochGrad_iff.mp hBG).1.le
      (fun _ ↦ (optEMAMAlpha_eq ..) ▸ ⟨(optEMAMAlpha_pos hτ0 ..).le, optEMAMAlpha_le_one hτ1 ..⟩)
      (fun i hi1 hit ↦ (optEMAMG_eq ..) ▸ hω i hi1 hit)
/-- Almost-sure second-moment norm bound `‖v_t‖ ≤ gHat ^ 2` for OptEMA-M (`0 ≤ βFix ≤ 1`). -/
theorem ae_norm_optEMAMV_le {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    {sg : EuclideanSpace ℝ (Fin n) → Ξ → EuclideanSpace ℝ (Fin n)} {gHat : ℝ}
    (x₁ : EuclideanSpace ℝ (Fin n)) (ξ : ℕ → Ω → Ξ) (θ ε : ℝ) {βFix : ℝ} (hβ0 : 0 ≤ βFix)
    (hβ1 : βFix ≤ 1) (τ : ℝ) (hBG : HasBoundedStochGrad
      (fun t ω ↦ optEMAMG sg x₁ (fun j ↦ ξ j ω) θ ε βFix τ t) μ gHat) (t : ℕ) :
    ∀ᵐ ω ∂μ, ‖optEMAMV sg x₁ (fun j ↦ ξ j ω) θ ε βFix τ t‖ ≤ gHat ^ 2 :=
  (ae_forall_Icc_norm_optEMAMG_le x₁ ξ θ ε βFix τ hBG t).mono fun ω hω ↦ (optEMAMV_eq ..) ▸
    norm_optEMAV_le_of_forall sg x₁ (fun j ↦ ξ j ω) θ ε τ (fun _ r ↦ r) (fun _ _ ↦ βFix)
      optEMAMGammaRule (fun _ ↦ (optEMABeta_succ ..) ▸ ⟨hβ0, hβ1⟩)
      (fun i hi1 hit ↦ (optEMAMG_eq ..) ▸ hω i hi1 hit)
/-- Almost-sure iterate drift bound `‖x_t - x_1‖ ≤ t * (θ * gHat / ε)` for OptEMA-M. -/
theorem ae_norm_optEMAMX_sub_le {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    {sg : EuclideanSpace ℝ (Fin n) → Ξ → EuclideanSpace ℝ (Fin n)} {gHat : ℝ}
    (x₁ : EuclideanSpace ℝ (Fin n)) (ξ : ℕ → Ω → Ξ) {θ ε : ℝ} (hθ : 0 < θ) (hε : 0 < ε)
    (βFix : ℝ) {τ : ℝ} (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1) (hBG : HasBoundedStochGrad
      (fun t ω ↦ optEMAMG sg x₁ (fun j ↦ ξ j ω) θ ε βFix τ t) μ gHat) (t : ℕ) :
    ∀ᵐ ω ∂μ, ‖optEMAMX sg x₁ (fun j ↦ ξ j ω) θ ε βFix τ t - x₁‖ ≤ (t : ℝ) * (θ * gHat / ε) := by
  simp_rw [optEMAMX_eq]; exact ae_norm_optEMAX_sub_le x₁ ξ hθ hε (chooseAlpha := fun _ r ↦ r)
    (chooseBeta := fun _ _ ↦ βFix) (chooseGamma := optEMAMGammaRule)
    (fun ω k ↦ (optEMAMAlpha_eq ..) ▸ ⟨(optEMAMAlpha_pos hτ0 ..).le, optEMAMAlpha_le_one hτ1 ..⟩)
    (fun ω k ↦ (optEMAMGamma_eq ..) ▸ ⟨(optEMAMGamma_pos hτ0 ..).le, optEMAMGamma_le_one hτ1 ..⟩)
    (hasBoundedStochGrad_optEMA_of_optEMAM hBG) t
/-- Almost-sure true gradient bound `‖∇f(x_t)‖ ≤ gHat` for OptEMA-M across all `t : ℕ`. -/
theorem ae_norm_gradient_optEMAMX_le {mΩ : MeasurableSpace Ω} [MeasurableSpace Ξ]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ} {D : Measure Ξ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {sg : EuclideanSpace ℝ (Fin n) → Ξ → EuclideanSpace ℝ (Fin n)} {σ gHat : ℝ}
    (hσ : IsStochGradOracle f sg D σ) (x₁ : EuclideanSpace ℝ (Fin n)) {ξ : ℕ → Ω → Ξ}
    (hIID : IsAdaptedIIDNoise ξ ℱ μ D) (θ ε βFix τ : ℝ) (hBG : HasBoundedStochGrad
      (fun t ω ↦ optEMAMG sg x₁ (fun j ↦ ξ j ω) θ ε βFix τ t) μ gHat) (t : ℕ) :
    ∀ᵐ ω ∂μ, ‖gradient f (optEMAMX sg x₁ (fun j ↦ ξ j ω) θ ε βFix τ t)‖ ≤ gHat := by
  obtain ⟨hα, hβ, hγ⟩ := optEMAM_measurable_rules βFix; simp_rw [optEMAMX_eq]
  exact ae_norm_gradient_optEMAX_le hσ x₁ hIID θ ε τ (chooseAlpha := fun _ r ↦ r)
    (chooseBeta := fun _ _ ↦ βFix) (chooseGamma := optEMAMGammaRule) hα hβ hγ
    (hasBoundedStochGrad_optEMA_of_optEMAM hBG) t
/-- Almost-sure gradient tracking error bound `‖s_t‖ ≤ 2 * gHat` for OptEMA-M (`t : ℕ`). -/
theorem ae_norm_optEMAMS_le {mΩ : MeasurableSpace Ω} [MeasurableSpace Ξ]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ} {D : Measure Ξ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {sg : EuclideanSpace ℝ (Fin n) → Ξ → EuclideanSpace ℝ (Fin n)} {σ gHat : ℝ}
    (hσ : IsStochGradOracle f sg D σ) (x₁ : EuclideanSpace ℝ (Fin n)) {ξ : ℕ → Ω → Ξ}
    (hIID : IsAdaptedIIDNoise ξ ℱ μ D) (θ ε βFix : ℝ) {τ : ℝ} (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1)
    (hBG : HasBoundedStochGrad
      (fun t ω ↦ optEMAMG sg x₁ (fun j ↦ ξ j ω) θ ε βFix τ t) μ gHat) (t : ℕ) :
    ∀ᵐ ω ∂μ, ‖optEMAMS f sg x₁ (fun j ↦ ξ j ω) θ ε βFix τ t‖ ≤ 2 * gHat :=
  ((ae_norm_optEMAMM_le x₁ ξ θ ε βFix hτ0 hτ1 hBG t).and
    (ae_norm_gradient_optEMAMX_le hσ x₁ hIID θ ε βFix τ hBG t)).mono fun _ ⟨hmω, hgradω⟩ ↦
    (optEMAMS_def ..) ▸ (norm_sub_le _ _).trans (by linarith)

end OptEMAMSchedule

/-! ### Momentum vs. gradient energy (`lemma:bound:m:using:g:1`) and `lemma:bound:EMA:M:v` -/

section MomentumAndSecondMomentBounds

variable {n : ℕ} {Ω Ξ : Type*}

private lemma norm_conv_comb_sq_le {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (u v : E) :
    ‖(1 - a) • u + a • v‖ ^ 2 ≤ (1 - a) * ‖u‖ ^ 2 + a * ‖v‖ ^ 2 := by
  have h1 : ‖(1 - a) • u + a • v‖ ≤ (1 - a) * ‖u‖ + a * ‖v‖ := (norm_add_le _ _).trans_eq (by
    rw [norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr ha1), Real.norm_of_nonneg ha0])
  nlinarith [pow_le_pow_left₀ (norm_nonneg _) h1 2,
    mul_nonneg (mul_nonneg ha0 (sub_nonneg.mpr ha1)) (sq_nonneg (‖u‖ - ‖v‖))]

/-- **Lemma `lemma:bound:m:using:g:1` (pathwise)**: for `0 ≤ τ ≤ 1` and `‖g_i‖ ≤ gHat`
(`1 ≤ i ≤ T`), `∑ t ∈ Icc 1 T, ‖m_t‖^2 ≤ 2 * (1 + √τ * gHat) * ∑ t ∈ Icc 1 T, ‖g_t‖^2`. -/
theorem sum_Icc_norm_optEMAMM_sq_le_of_forall
    (sg : EuclideanSpace ℝ (Fin n) → Ξ → EuclideanSpace ℝ (Fin n)) (x₁ : EuclideanSpace ℝ (Fin n))
    (ξ : ℕ → Ξ) (θ ε βFix : ℝ) {τ gHat : ℝ} (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1) (hgHat : 0 ≤ gHat)
    (T : ℕ) (hg : ∀ i : ℕ, 1 ≤ i → i ≤ T → ‖optEMAMG sg x₁ ξ θ ε βFix τ i‖ ≤ gHat) :
    ∑ t ∈ Finset.Icc 1 T, ‖optEMAMM sg x₁ ξ θ ε βFix τ t‖ ^ 2 ≤ 2 * (1 + Real.sqrt τ * gHat) *
      ∑ t ∈ Finset.Icc 1 T, ‖optEMAMG sg x₁ ξ θ ε βFix τ t‖ ^ 2 := by
  let m := optEMAMM sg x₁ ξ θ ε βFix τ; let g := optEMAMG sg x₁ ξ θ ε βFix τ
  let α := optEMAMAlpha sg x₁ ξ θ ε βFix τ
  cases T with | zero => simp | succ K =>
    have hm_step (j : ℕ) :
        ‖m (j + 1)‖ ^ 2 ≤ (1 - α (j + 1)) * ‖m j‖ ^ 2 + α (j + 1) * ‖g (j + 1)‖ ^ 2 := by
      simpa only [m, α, g, optEMAMM_succ] using
        norm_conv_comb_sq_le (optEMAMAlpha_pos hτ0 ..).le (optEMAMAlpha_le_one hτ1 ..) _ _
    have htele (k : ℕ) : ‖m k‖ ^ 2 + ∑ t ∈ Icc 1 (k - 1), α (t + 1) * ‖m t‖ ^ 2 ≤
        ∑ t ∈ Icc 1 k, α t * ‖g t‖ ^ 2 := by
      induction k with | zero => simp [m] | succ j ih => cases j with
      | zero => simpa [m] using hm_step 0
      | succ p =>
        rw [Nat.add_sub_cancel, sum_Icc_succ_top p.succ_pos, sum_Icc_succ_top (p + 1).succ_pos]
        simp only [Nat.add_sub_cancel] at ih; linarith [hm_step (p + 1)]
    have hsum_m : ∑ t ∈ Icc 1 (K + 1), ‖m t‖ ^ 2 ≤
        (1 / α (K + 1)) * ∑ t ∈ Icc 1 (K + 1), α t * ‖g t‖ ^ 2 := by
      rw [one_div_mul_eq_div, le_div_iff₀ (optEMAMAlpha_pos hτ0 sg x₁ ξ θ ε βFix (K + 1)),
        mul_comm, sum_Icc_succ_top K.succ_pos, mul_add, mul_sum]
      have htail := sum_le_sum fun t (ht : t ∈ Icc 1 K) ↦ mul_le_mul_of_nonneg_right
        (optEMAMAlpha_antitone hτ0 hτ1 sg x₁ ξ θ ε βFix (Nat.succ_le_succ (mem_Icc.mp ht).2))
        (sq_nonneg ‖m t‖)
      have hcomb := htele (K + 1); rw [Nat.add_sub_cancel] at hcomb
      have h1 := mul_le_of_le_one_left (sq_nonneg ‖m (K + 1)‖)
        (optEMAMAlpha_le_one hτ1 sg x₁ ξ θ ε βFix (K + 1))
      change ∑ t ∈ Icc 1 K, α (K + 1) * ‖m t‖ ^ 2 + α (K + 1) * ‖m (K + 1)‖ ^ 2 ≤ _; linarith
    have hterm : ∀ t ∈ Icc 1 (K + 1), α t * ‖g t‖ ^ 2 ≤ Real.sqrt (1 + τ * gHat ^ 2) *
        (‖g t‖ ^ 2 / Real.sqrt (1 + ∑ i ∈ Icc 1 t, ‖g i‖ ^ 2)) := fun t ht ↦ by
      obtain ⟨j, rfl⟩ : ∃ j, t = j + 1 := ⟨t - 1, (Nat.sub_add_cancel (mem_Icc.mp ht).1).symm⟩
      have hj : (0 : ℝ) < (j + 1 : ℕ) := Nat.cast_pos.mpr j.succ_pos
      have hG_le : gradEnergy g (j + 1) ≤ ((j + 1 : ℕ) : ℝ) * gHat ^ 2 := by
        rw [gradEnergy_def]; simpa [Nat.card_Icc, nsmul_eq_mul] using sum_le_sum fun i hi ↦
          pow_le_pow_left₀ (norm_nonneg _)
            (hg i (mem_Icc.mp hi).1 ((mem_Icc.mp hi).2.trans (mem_Icc.mp ht).2)) 2
      have hα_le :
          α (j + 1) ≤ Real.sqrt (1 + τ * gHat ^ 2) / Real.sqrt (1 + gradEnergy g (j + 1)) := by
        rw [show α (j + 1) = correctedRho τ g (j + 1) from optEMAMAlpha_eq_correctedRho ..,
          correctedRho_succ, Real.sqrt_div (by have := gradEnergy_nonneg g (j + 1); positivity)]
        have h1 := (mul_le_mul_of_nonneg_left hG_le (div_nonneg hτ0 hj.le)).trans_eq
          (by rw [← mul_assoc, div_mul_cancel₀ _ hj.ne'])
        exact div_le_div_of_nonneg_right (Real.sqrt_le_sqrt (by linarith)) (Real.sqrt_nonneg _)
      exact (mul_le_mul_of_nonneg_right hα_le (sq_nonneg _)).trans_eq (by rw [gradEnergy_def]; ring)
    have hsum2 : ∑ t ∈ Icc 1 (K + 1), α t * ‖g t‖ ^ 2 ≤ 2 * Real.sqrt (1 + τ * gHat ^ 2) *
        (Real.sqrt (1 + gradEnergy g (K + 1)) - 1) := by
      have hb := sum_Icc_div_sqrt_one_add_partialSum_le (b := fun t ↦ ‖g t‖ ^ 2) (T := K + 1)
        fun _ _ ↦ sq_nonneg _
      rw [← gradEnergy_def g (K + 1)] at hb; exact (((sum_le_sum hterm).trans_eq (mul_sum ..).symm
        ).trans (mul_le_mul_of_nonneg_left hb (Real.sqrt_nonneg _))).trans_eq (by ring)
    have hinv : 1 / α (K + 1) ≤ Real.sqrt (1 + gradEnergy g (K + 1)) := by
      dsimp [α]; rw [optEMAMAlpha_eq_correctedRho]
      exact inv_correctedRho_le_sqrt_one_add_gradEnergy hτ0 g (K + 1)
    have hprod : Real.sqrt (1 + gradEnergy g (K + 1)) *
        (Real.sqrt (1 + gradEnergy g (K + 1)) - 1) ≤ gradEnergy g (K + 1) := by
      nlinarith [Real.mul_self_sqrt (add_nonneg zero_le_one (gradEnergy_nonneg g (K + 1))),
        Real.one_le_sqrt.mpr (le_add_of_nonneg_right (gradEnergy_nonneg g (K + 1)))]
    have hsqrt_tau : Real.sqrt (1 + τ * gHat ^ 2) ≤ 1 + Real.sqrt τ * gHat := Real.sqrt_le_iff.mpr
      ⟨by positivity, by nlinarith [Real.sq_sqrt hτ0, mul_nonneg (Real.sqrt_nonneg τ) hgHat]⟩
    exact hsum_m.trans ((((mul_le_mul hinv hsum2 (sum_nonneg fun t _ ↦ mul_nonneg
        (optEMAMAlpha_pos hτ0 ..).le (sq_nonneg _)) (Real.sqrt_nonneg _)).trans_eq (by ring)).trans
      (mul_le_mul_of_nonneg_left hprod (by positivity))).trans ((mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hsqrt_tau zero_le_two) (gradEnergy_nonneg g (K + 1))).trans_eq
      (by rw [gradEnergy_def])))

/-- **Lemma `lemma:bound:m:using:g:1` (almost-sure)**: under `HasBoundedStochGrad` and `0 ≤ τ ≤ 1`,
`∑ t ∈ Icc 1 T, ‖m_t‖^2 ≤ 2 * (1 + √τ * gHat) * ∑ t ∈ Icc 1 T, ‖g_t‖^2` almost surely. -/
theorem ae_sum_Icc_norm_optEMAMM_sq_le {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    {sg : EuclideanSpace ℝ (Fin n) → Ξ → EuclideanSpace ℝ (Fin n)} {gHat : ℝ}
    (x₁ : EuclideanSpace ℝ (Fin n)) (ξ : ℕ → Ω → Ξ) (θ ε βFix : ℝ) {τ : ℝ} (hτ0 : 0 ≤ τ)
    (hτ1 : τ ≤ 1) (hBG : HasBoundedStochGrad
      (fun t ω ↦ optEMAMG sg x₁ (fun j ↦ ξ j ω) θ ε βFix τ t) μ gHat) (T : ℕ) :
    ∀ᵐ ω ∂μ, ∑ t ∈ Finset.Icc 1 T, ‖optEMAMM sg x₁ (fun j ↦ ξ j ω) θ ε βFix τ t‖ ^ 2 ≤
      2 * (1 + Real.sqrt τ * gHat) *
        ∑ t ∈ Finset.Icc 1 T, ‖optEMAMG sg x₁ (fun j ↦ ξ j ω) θ ε βFix τ t‖ ^ 2 :=
  (ae_forall_Icc_norm_optEMAMG_le x₁ ξ θ ε βFix τ hBG T).mono fun ω hω ↦
    sum_Icc_norm_optEMAMM_sq_le_of_forall sg x₁ (fun j ↦ ξ j ω) θ ε βFix hτ0 hτ1
      (hasBoundedStochGrad_iff.mp hBG).1.le T hω

/-- **Lemma `lemma:bound:EMA:M:v`**: for `0 ≤ βFix ≤ 1`, `0 ≤ τ ≤ 1`, and all `t : ℕ`,
`‖v_t‖ ≤ gHat ^ 2` and `‖m_t - ∇f(x_t)‖ ≤ 2 * gHat` almost surely. -/
theorem ae_optEMAM_v_and_s_bounds {mΩ : MeasurableSpace Ω} [MeasurableSpace Ξ]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ} {D : Measure Ξ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {sg : EuclideanSpace ℝ (Fin n) → Ξ → EuclideanSpace ℝ (Fin n)} {σ gHat : ℝ}
    (hσ : IsStochGradOracle f sg D σ) (x₁ : EuclideanSpace ℝ (Fin n)) {ξ : ℕ → Ω → Ξ}
    (hIID : IsAdaptedIIDNoise ξ ℱ μ D) (θ ε : ℝ) {βFix τ : ℝ} (hβ0 : 0 ≤ βFix)
    (hβ1 : βFix ≤ 1) (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1) (hBG : HasBoundedStochGrad
      (fun t ω ↦ optEMAMG sg x₁ (fun j ↦ ξ j ω) θ ε βFix τ t) μ gHat) (t : ℕ) :
    ∀ᵐ ω ∂μ, ‖optEMAMV sg x₁ (fun j ↦ ξ j ω) θ ε βFix τ t‖ ≤ gHat ^ 2 ∧
      ‖optEMAMM sg x₁ (fun j ↦ ξ j ω) θ ε βFix τ t -
        gradient f (optEMAMX sg x₁ (fun j ↦ ξ j ω) θ ε βFix τ t)‖ ≤ 2 * gHat :=
  ((ae_norm_optEMAMV_le x₁ ξ θ ε hβ0 hβ1 τ hBG t).and
    (ae_norm_optEMAMS_le (f := f) hσ x₁ hIID θ ε βFix hτ0 hτ1 hBG t)).mono fun _ ⟨hv, hs⟩ ↦
    ⟨hv, by simpa [optEMAMS_def] using hs⟩

end MomentumAndSecondMomentBounds

/-! ### Tracking error recursion (`lemma:bound:eee:1`) -/

section TrackingErrorRecursion

variable {n : ℕ} {Ω Ξ : Type*}

private lemma young_mul_le {η u v : ℝ} (hη : 0 < η) : 2 * u * v ≤ u ^ 2 / η + η * v ^ 2 := by
  have := (div_nonneg (sq_nonneg (u - η * v)) hη.le).trans_eq
    (show (u - η * v) ^ 2 / η = u ^ 2 / η + η * v ^ 2 - 2 * u * v by field_simp [hη.ne']; ring)
  linarith

private lemma two_inner_le_young {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]
    {η : ℝ} (hη : 0 < η) (u v : E) : 2 * inner ℝ u v ≤ ‖u‖ ^ 2 / η + η * ‖v‖ ^ 2 :=
  (show 2 * inner ℝ u v ≤ 2 * ‖u‖ * ‖v‖ by linarith [real_inner_le_norm u v]).trans
    (young_mul_le hη)

private lemma one_sub_sq_mul_add_sq_le {a u v : ℝ} (ha0 : 0 < a) (ha1 : a ≤ 1) :
    (1 - a) ^ 2 * (u + v) ^ 2 ≤ (1 - a) * u ^ 2 + (1 / a) * v ^ 2 := by
  have hy : 2 * u * v ≤ a * u ^ 2 + (1 / a) * v ^ 2 := (young_mul_le (u := u) (v := v)
    (inv_pos.mpr ha0)).trans_eq (by rw [div_inv_eq_mul, div_eq_mul_inv]; ring)
  have h1 : (1 - a) ^ 2 * (1 + a) ≤ 1 - a := by nlinarith [sq_nonneg a, sub_nonneg.mpr ha1]
  have h2 : (1 - a) ^ 2 * (1 + 1 / a) ≤ 1 / a := by
    rw [le_div_iff₀ ha0, show (1 - a) ^ 2 * (1 + 1 / a) * a = (1 - a) ^ 2 * (a + 1) by
      field_simp [ha0.ne']]; nlinarith [sq_nonneg a, sub_nonneg.mpr ha1]
  exact (mul_le_mul_of_nonneg_left (by nlinarith : (u + v) ^ 2 ≤
      (1 + a) * u ^ 2 + (1 + 1 / a) * v ^ 2) (sq_nonneg _)).trans
    (by nlinarith [mul_le_mul_of_nonneg_right h1 (sq_nonneg u),
      mul_le_mul_of_nonneg_right h2 (sq_nonneg v)])

private lemma integrable_of_sm_ae_bound {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    [BorelSpace E] [SecondCountableTopology E] {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsFiniteMeasure μ] {m : MeasurableSpace Ω} (hm : m ≤ mΩ) {f : Ω → E}
    (hf : Measurable[m] f) (C : ℝ) (hC : ∀ᵐ ω ∂μ, ‖f ω‖ ≤ C) : Integrable f μ :=
  (MemLp.of_bound (hf.stronglyMeasurable.mono hm).aestronglyMeasurable C hC).integrable one_le_two

private lemma optEMAMS_sq_pathwise_le {f : EuclideanSpace ℝ (Fin n) → ℝ} {L : ℝ}
    (hf : Optimization.IsLipschitzGrad L f)
    (sg : EuclideanSpace ℝ (Fin n) → Ξ → EuclideanSpace ℝ (Fin n)) (x₁ : EuclideanSpace ℝ (Fin n))
    (ξ : ℕ → Ξ) {θ ε βFix τ gHat : ℝ} (hθ : 0 < θ) (hε : 0 < ε) (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1)
    (hgHat : 0 ≤ gHat) (k : ℕ)
    (hg : ∀ i : ℕ, 1 ≤ i → i ≤ k + 1 → ‖optEMAMG sg x₁ ξ θ ε βFix τ i‖ ≤ gHat) :
    ‖optEMAMS f sg x₁ ξ θ ε βFix τ (k + 1)‖ ^ 2 ≤ (1 - optEMAMAlpha sg x₁ ξ θ ε βFix τ (k + 1)
      / 4) * ‖optEMAMS f sg x₁ ξ θ ε βFix τ k‖ ^ 2 + (3 * θ ^ 2 * L ^ 2 / ε ^ 2 * (1 + gHat)) *
      (optEMAMGamma sg x₁ ξ θ ε βFix τ k ^ 2 / optEMAMAlpha sg x₁ ξ θ ε βFix τ k) *
      ‖optEMAMM sg x₁ ξ θ ε βFix τ k‖ ^ 2 + (1 + gHat ^ 2 + 10 * gHat ^ 3) *
      (‖optEMAMG sg x₁ ξ θ ε βFix τ (k + 1) - gradient f (optEMAMX sg x₁ ξ θ ε βFix τ
      (k + 1))‖ ^ 2 / (1 + optEMAMGradEnergy sg x₁ ξ θ ε βFix τ (k + 1))) + inner ℝ ((2 *
      optEMAMAlpha sg x₁ ξ θ ε βFix τ k) • ((1 - optEMAMAlpha sg x₁ ξ θ ε βFix τ k) •
      (optEMAMS f sg x₁ ξ θ ε βFix τ k + (gradient f (optEMAMX sg x₁ ξ θ ε βFix τ k) -
      gradient f (optEMAMX sg x₁ ξ θ ε βFix τ (k + 1)))))) (optEMAMG sg x₁ ξ θ ε βFix τ
      (k + 1) - gradient f (optEMAMX sg x₁ ξ θ ε βFix τ (k + 1))) := by
  let x := optEMAMX sg x₁ ξ θ ε βFix τ; let m := optEMAMM sg x₁ ξ θ ε βFix τ
  let v := optEMAMV sg x₁ ξ θ ε βFix τ; let g := optEMAMG sg x₁ ξ θ ε βFix τ
  let G := optEMAMGradEnergy sg x₁ ξ θ ε βFix τ; let α := optEMAMAlpha sg x₁ ξ θ ε βFix τ
  let γ := optEMAMGamma sg x₁ ξ θ ε βFix τ; let s := optEMAMS f sg x₁ ξ θ ε βFix τ
  set a := α (k + 1); set a0 := α k; set Δ := a0 - a; set lam := θ ^ 2 * L ^ 2 / ε ^ 2
  set eps := g (k + 1) - gradient f (x (k + 1)); have hlam : 0 ≤ lam := by positivity
  set A := s k + (gradient f (x k) - gradient f (x (k + 1)))
  set z := (1 - a) • A; set zHat := (1 - a0) • A
  have ha : 0 < a := optEMAMAlpha_pos hτ0 ..; have ha1 : a ≤ 1 := optEMAMAlpha_le_one hτ1 ..
  have ha0 : 0 < a0 := optEMAMAlpha_pos hτ0 ..; have ha01 : a0 ≤ 1 := optEMAMAlpha_le_one hτ1 ..
  have hΔ_nn : 0 ≤ Δ := sub_nonneg.mpr (optEMAMAlpha_antitone hτ0 hτ1 sg x₁ ξ θ ε βFix k.le_succ)
  have hγ : 0 ≤ γ k := (optEMAMGamma_pos hτ0 sg x₁ ξ θ ε βFix k).le
  have hgrad_diff : ‖gradient f (x k) - gradient f (x (k + 1))‖ ^ 2 ≤ lam * γ k ^ 2 * ‖m k‖ ^ 2 :=
    (pow_le_pow_left₀ (norm_nonneg _) ((hf.norm_gradient_sub_le (x k) (x (k + 1))).trans
      (mul_le_mul_of_nonneg_left ((show ‖x k - x (k + 1)‖ = (θ * γ k) *
          ‖vecDiv (m k) (scalarAddVec ε (vecSqrt (v k)))‖ by dsimp [x]; rw [optEMAMX_succ,
          sub_sub_cancel, norm_smul, Real.norm_of_nonneg (by positivity)]).trans_le
        (mul_le_mul_of_nonneg_left (norm_vecDiv_scalarAddVec_sqrt_le hε (m k) (v k))
          (by positivity))) hf.nonneg)) 2).trans_eq (by dsimp [lam]; ring)
  have hs_rec : s (k + 1) = z + a • eps := by
    dsimp [s, z, A, eps, a]; rw [optEMAMS_def, optEMAMS_def, optEMAMM_succ]
    simp only [smul_add, smul_sub, sub_smul, one_smul]; abel
  have hz_sq : ‖z‖ ^ 2 ≤ (1 - a) * ‖s k‖ ^ 2 + (lam / a) * γ k ^ 2 * ‖m k‖ ^ 2 :=
    ((by dsimp [z]; rw [norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr ha1), mul_pow]
         gcongr; exact norm_add_le _ _ : ‖z‖ ^ 2 ≤
        (1 - a) ^ 2 * (‖s k‖ + ‖gradient f (x k) - gradient f (x (k + 1))‖) ^ 2).trans
      (one_sub_sq_mul_add_sq_le ha ha1)).trans (add_le_add le_rfl
        ((mul_le_mul_of_nonneg_left hgrad_diff (div_nonneg zero_le_one ha.le)).trans_eq (by ring)))
  have hz_diff_sq :
      ‖z - zHat‖ ^ 2 ≤ 2 * Δ ^ 2 * ‖s k‖ ^ 2 + 2 * Δ ^ 2 * lam * γ k ^ 2 * ‖m k‖ ^ 2 := by
    have := norm_add_sq_le_two_norm_sq (s k) (gradient f (x k) - gradient f (x (k + 1)))
    rw [show z - zHat = Δ • A by dsimp [z, zHat, Δ]; rw [← sub_smul]; congr 1; ring,
      norm_smul, Real.norm_of_nonneg hΔ_nn, mul_pow]; nlinarith [sq_nonneg Δ]
  have hcross1 : 2 * inner ℝ (z - zHat) (a0 • eps) ≤ (a / 4) * ‖s k‖ ^ 2 +
      (a * lam / 4) * γ k ^ 2 * ‖m k‖ ^ 2 + (8 * Δ ^ 2 / a) * a0 ^ 2 * ‖eps‖ ^ 2 := by
    by_cases hΔ0 : Δ = 0
    · rw [show z - zHat = 0 by dsimp [z, zHat]; rw [show a = a0 by linarith, sub_self],
        inner_zero_left, mul_zero]; positivity
    · have hη : 0 < 8 * Δ ^ 2 / a := div_pos (by positivity) ha
      linarith [two_inner_le_young hη (z - zHat) (a0 • eps), show ‖z - zHat‖ ^ 2 / (8 * Δ ^ 2 / a) ≤
          (a / 4) * ‖s k‖ ^ 2 + (a * lam / 4) * γ k ^ 2 * ‖m k‖ ^ 2 from
          (div_le_div_of_nonneg_right hz_diff_sq hη.le).trans_eq
            (by field_simp [hΔ0, ha.ne']; ring),
        show (8 * Δ ^ 2 / a) * ‖a0 • eps‖ ^ 2 = (8 * Δ ^ 2 / a) * a0 ^ 2 * ‖eps‖ ^ 2 by
          rw [norm_smul, Real.norm_of_nonneg ha0.le, mul_pow]; ring]
  have hcross2 : 2 * inner ℝ z ((a - a0) • eps) ≤ (a / 2) * ‖z‖ ^ 2 + (2 * Δ ^ 2 / a) * ‖eps‖ ^ 2 :=
    (two_inner_le_young (div_pos zero_lt_two ha) z ((a - a0) • eps)).trans_eq (by
      rw [show ‖(a - a0) • eps‖ = Δ * ‖eps‖ by
        rw [show a - a0 = -Δ by dsimp [Δ]; ring, norm_smul, norm_neg, Real.norm_of_nonneg hΔ_nn]]
      field_simp [ha.ne'])
  have hexpand : ‖s (k + 1)‖ ^ 2 = ‖z‖ ^ 2 + 2 * inner ℝ (z - zHat) (a0 • eps) + 2 * inner ℝ z
      ((a - a0) • eps) + a ^ 2 * ‖eps‖ ^ 2 + inner ℝ ((2 * a0) • zHat) eps := by
    rw [hs_rec, norm_add_sq_real, norm_smul a eps, Real.norm_of_nonneg ha.le, mul_pow]
    simp only [inner_sub_left, inner_smul_right, real_inner_smul_left]; ring
  have hcomb_z : (1 + a / 2) * ‖z‖ ^ 2 + (a / 4) * ‖s k‖ ^ 2 + (a * lam / 4) * γ k ^ 2 * ‖m k‖ ^ 2 ≤
      (1 - a / 4) * ‖s k‖ ^ 2 + (3 * lam / a) * γ k ^ 2 * ‖m k‖ ^ 2 :=
    have hcm : (1 + a / 2) * (lam / a) + a * lam / 4 ≤ 3 * lam / a := (le_of_eq (by
      field_simp [ha.ne'])).trans ((mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg a, ha1] :
      1 + a / 2 + a ^ 2 / 4 ≤ 3) (div_nonneg hlam ha.le)).trans_eq (by ring))
    by linarith [mul_le_mul_of_nonneg_left hz_sq (by positivity : 0 ≤ 1 + a / 2),
      mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg a] : (1 + a / 2) * (1 - a) + a / 4 ≤
        1 - a / 4) (sq_nonneg ‖s k‖),
      mul_le_mul_of_nonneg_right hcm (by positivity : 0 ≤ γ k ^ 2 * ‖m k‖ ^ 2)]
  have hrho_eps : (a ^ 2 + (8 * Δ ^ 2 / a) * a0 ^ 2 + 2 * Δ ^ 2 / a) * ‖eps‖ ^ 2 ≤
      (1 + gHat ^ 2 + 10 * gHat ^ 3) * (‖eps‖ ^ 2 / (1 + G (k + 1))) := by
    have hmax := maxGradNorm_le_of_forall hgHat hg; have hmax_nn := maxGradNorm_nonneg g (k + 1)
    have hG_nn := gradEnergy_nonneg g (k + 1)
    have hsq : a ^ 2 ≤ (1 + gHat ^ 2) / (1 + gradEnergy g (k + 1)) := by
      dsimp [a, α]; rw [optEMAMAlpha_eq_correctedRho]
      exact (correctedRho_sq_le hτ0 hτ1 g k.succ_pos).trans
        (div_le_div_of_nonneg_right (by linarith [pow_le_pow_left₀ hmax_nn hmax 2]) (by linarith))
    have hd : Δ ^ 2 / a ≤ gHat ^ 3 / (1 + gradEnergy g (k + 1)) := by
      have h1 := correctedRho_diff_sq_div_le hτ0 hτ1 g (t := k + 1) k.succ_pos
      dsimp [Δ, a0, a, α]; rw [Nat.add_sub_cancel] at h1; simp_rw [optEMAMAlpha_eq_correctedRho]
      exact h1.trans (div_le_div_of_nonneg_right (pow_le_pow_left₀ hmax_nn hmax 3) (by linarith))
    have hc : a ^ 2 + (8 * Δ ^ 2 / a) * a0 ^ 2 + 2 * Δ ^ 2 / a ≤
        (1 + gHat ^ 2 + 10 * gHat ^ 3) / (1 + gradEnergy g (k + 1)) := by
      have h8 := mul_le_of_le_one_right (by positivity : 0 ≤ 8 * Δ ^ 2 / a)
        (pow_le_one₀ (n := 2) ha0.le ha01)
      linarith [show 8 * Δ ^ 2 / a + 2 * Δ ^ 2 / a = 10 * (Δ ^ 2 / a) by ring,
        mul_le_mul_of_nonneg_left hd (by norm_num : (0 : ℝ) ≤ 10), show (1 + gHat ^ 2 +
          10 * gHat ^ 3) / (1 + gradEnergy g (k + 1)) = (1 + gHat ^ 2) / (1 + gradEnergy g
          (k + 1)) + 10 * (gHat ^ 3 / (1 + gradEnergy g (k + 1))) by ring]
    dsimp [G]; rw [optEMAMGradEnergy_eq_gradEnergy]
    exact (mul_le_mul_of_nonneg_right hc (sq_nonneg ‖eps‖)).trans_eq (by ring)
  have hrho_m : (3 * lam / a) * γ k ^ 2 * ‖m k‖ ^ 2 ≤
      (3 * θ ^ 2 * L ^ 2 / ε ^ 2 * (1 + gHat)) * (γ k ^ 2 / a0) * ‖m k‖ ^ 2 := by
    have hinv := inv_correctedRho_le hτ0 hτ1 hgHat (t := k + 1) k.succ_pos hg
    dsimp [a, a0, α]; rw [optEMAMAlpha_eq_correctedRho, optEMAMAlpha_eq_correctedRho]
    rw [Nat.add_sub_cancel] at hinv; exact (le_of_eq (by ring)).trans ((mul_le_mul_of_nonneg_left
      hinv (by positivity : 0 ≤ 3 * lam * γ k ^ 2 * ‖m k‖ ^ 2)).trans_eq (by dsimp [lam]; ring))
  linarith [hexpand, hcross1, hcross2, hcomb_z, hrho_m, hrho_eps]

private lemma optEMAM_step_data_and_condExp {mΩ : MeasurableSpace Ω} [MeasurableSpace Ξ]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ} {D : Measure Ξ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {L : ℝ} (hf : Optimization.IsLipschitzGrad L f)
    {sg : EuclideanSpace ℝ (Fin n) → Ξ → EuclideanSpace ℝ (Fin n)} {σ gHat : ℝ}
    (hσ : IsStochGradOracle f sg D σ) (x₁ : EuclideanSpace ℝ (Fin n)) {ξ : ℕ → Ω → Ξ}
    (hIID : IsAdaptedIIDNoise ξ ℱ μ D) {θ ε βFix τ : ℝ} (hθ : 0 < θ) (hε : 0 < ε) (hτ0 : 0 ≤ τ)
    (hτ1 : τ ≤ 1) (hBG : HasBoundedStochGrad
      (fun t ω ↦ optEMAMG sg x₁ (fun j ↦ ξ j ω) θ ε βFix τ t) μ gHat) (k : ℕ) :
    let m s ω := optEMAMM sg x₁ (fun j ↦ ξ j ω) θ ε βFix τ s
    let g s ω := optEMAMG sg x₁ (fun j ↦ ξ j ω) θ ε βFix τ s
    let G s ω := optEMAMGradEnergy sg x₁ (fun j ↦ ξ j ω) θ ε βFix τ s
    let α s ω := optEMAMAlpha sg x₁ (fun j ↦ ξ j ω) θ ε βFix τ s
    let γ s ω := optEMAMGamma sg x₁ (fun j ↦ ξ j ω) θ ε βFix τ s
    let st s ω := optEMAMS f sg x₁ (fun j ↦ ξ j ω) θ ε βFix τ s
    let lam1 := 3 * θ ^ 2 * L ^ 2 / ε ^ 2 * (1 + gHat)
    let lam2 := (1 + gHat ^ 2 + 10 * gHat ^ 3) * (4 + 2 * gHat ^ 2)
    let lhs : Ω → ℝ := fun ω ↦ ‖st (k + 1) ω‖ ^ 2
    let rhs : Ω → ℝ := fun ω ↦ (1 - α (k + 1) ω / 4) * ‖st k ω‖ ^ 2 +
      (lam1 * (γ k ω ^ 2 / α k ω) * ‖m k ω‖ ^ 2 + lam2 * (‖g (k + 1) ω‖ ^ 2 / (1 + G (k + 1) ω)))
    Measurable[ℱ (k + 1)] lhs ∧ (∀ᵐ ω ∂μ, ‖lhs ω‖ ≤ (2 * gHat) ^ 2) ∧ Integrable lhs μ ∧
      Measurable[ℱ (k + 1)] rhs ∧ (∀ᵐ ω ∂μ, ‖rhs ω‖ ≤
        (2 * gHat) ^ 2 + lam1 * Real.sqrt (1 + (k : ℝ) * gHat ^ 2) * gHat ^ 2 + lam2) ∧
      Integrable rhs μ ∧ μ[lhs | ℱ k] ≤ᵐ[μ] μ[rhs | ℱ k] := by
  intro m g G α γ st lam1 lam2 lhs rhs
  have hsg := (isStochGradOracle_iff.mp hσ).2.1; have hξ := (isAdaptedIIDNoise_iff.mp hIID).1
  obtain ⟨hgHat_pos, hBG_bdd⟩ := hasBoundedStochGrad_iff.mp hBG
  have hm_prev := ℱ.le k; have hm_cur := ℱ.le (k + 1); have hle_k := ℱ.mono k.le_succ
  obtain ⟨hxk, hmk, _, _, _, _, hαk, hγk, hxk1⟩ := optEMAM_measurable_all hsg x₁ hξ θ ε βFix τ k
  obtain ⟨_, hmn, _, hgn, hGn, _, hαn, _⟩ := optEMAM_measurable_all hsg x₁ hξ θ ε βFix τ (k + 1)
  have msq {u : Ω → EuclideanSpace ℝ (Fin n)} {m0} (hu : Measurable[m0] u) :
      Measurable[m0] (fun ω ↦ ‖u ω‖ ^ 2) := (continuous_norm.measurable.comp hu).pow_const 2
  let x s ω := optEMAMX sg x₁ (fun j ↦ ξ j ω) θ ε βFix τ s
  let gradNext ω := gradient f (x (k + 1) ω); let c0 : ℝ := 1 + gHat ^ 2 + 10 * gHat ^ 3
  let eps ω := g (k + 1) ω - gradNext ω; let ψ_g ω := ‖g (k + 1) ω‖ ^ 2 / (1 + G (k + 1) ω)
  let ψ_eps ω := ‖eps ω‖ ^ 2 / (1 + G (k + 1) ω)
  let t12 ω := (1 - α (k + 1) ω / 4) * ‖st k ω‖ ^ 2 + lam1 * (γ k ω ^ 2 / α k ω) * ‖m k ω‖ ^ 2
  let W ω := (2 * α k ω) • ((1 - α k ω) • (st k ω + (gradient f (x k ω) - gradNext ω)))
  let t3 : Ω → ℝ := c0 • ψ_eps; let gTerm : Ω → ℝ := lam2 • ψ_g
  let t4 ω := inner ℝ (W ω) (eps ω)
  have hα_m (s ω) : 0 < α s ω ∧ α s ω ≤ 1 := ⟨optEMAMAlpha_pos hτ0 .., optEMAMAlpha_le_one hτ1 ..⟩
  have hgk_m := hf.continuous_gradient.measurable.comp hxk
  have hgn_m : Measurable[ℱ k] gradNext := hf.continuous_gradient.measurable.comp hxk1
  have hlhs_m : Measurable[ℱ (k + 1)] lhs := msq (hmn.sub (hgn_m.mono hle_k le_rfl))
  have hlhs_bd : ∀ᵐ ω ∂μ, ‖lhs ω‖ ≤ (2 * gHat) ^ 2 :=
    (ae_norm_optEMAMS_le (f := f) hσ x₁ hIID θ ε βFix hτ0 hτ1 hBG (k + 1)).mono fun _ h ↦
      (Real.norm_of_nonneg (sq_nonneg _)).trans_le (pow_le_pow_left₀ (norm_nonneg _) h 2)
  have ht12_m : Measurable[ℱ (k + 1)] t12 := ((measurable_const.sub (hαn.div_const 4)).mul (msq
    ((hmk.sub hgk_m).mono hle_k le_rfl))).add ((measurable_const.mul (((hγk.mono hle_k le_rfl
    ).pow_const 2).div (hαk.mono hle_k le_rfl))).mul (msq (hmk.mono hle_k le_rfl)))
  have hlam1 : 0 ≤ lam1 := by dsimp [lam1]; positivity
  have ht12_bd : ∀ᵐ ω ∂μ, ‖t12 ω‖ ≤
      (2 * gHat) ^ 2 + lam1 * Real.sqrt (1 + (k : ℝ) * gHat ^ 2) * gHat ^ 2 := by
    filter_upwards [ae_norm_optEMAMS_le (f := f) hσ x₁ hIID θ ε βFix hτ0 hτ1 hBG k,
      ae_norm_optEMAMM_le x₁ ξ θ ε βFix hτ0 hτ1 hBG k,
      ae_forall_Icc_norm_optEMAMG_le x₁ ξ θ ε βFix τ hBG k] with ω hsω hmω hgω
    have h1a : 0 ≤ 1 - α (k + 1) ω / 4 := by linarith [(hα_m (k + 1) ω).2]
    have hG_le : gradEnergy (fun s ↦ g s ω) k ≤ (k : ℝ) * gHat ^ 2 := by
      rw [gradEnergy_def]; simpa [Nat.card_Icc, nsmul_eq_mul] using sum_le_sum fun i hi ↦
        pow_le_pow_left₀ (norm_nonneg _) (hgω i (mem_Icc.mp hi).1 (mem_Icc.mp hi).2) 2
    have hdiv : γ k ω ^ 2 / α k ω ≤ Real.sqrt (1 + (k : ℝ) * gHat ^ 2) := by
      have h0 := inv_correctedRho_le_sqrt_one_add_gradEnergy hτ0 (fun s ↦ g s ω) k
      rw [← optEMAMAlpha_eq_correctedRho] at h0
      exact (div_le_div_of_nonneg_right (pow_le_one₀ (n := 2) (optEMAMGamma_pos hτ0 ..).le
        (optEMAMGamma_le_one hτ1 ..)) (hα_m k ω).1.le).trans
        (h0.trans (Real.sqrt_le_sqrt (by linarith)))
    have := pow_le_pow_left₀ (norm_nonneg _) hmω 2
    rw [Real.norm_of_nonneg (show 0 ≤ t12 ω by dsimp [t12]; have := (hα_m k ω).1; positivity)]
    exact add_le_add ((mul_le_mul (by linarith [(hα_m (k + 1) ω).1] : 1 - α (k + 1) ω / 4 ≤ 1)
      (pow_le_pow_left₀ (norm_nonneg _) hsω 2) (sq_nonneg _) zero_le_one).trans_eq (one_mul _))
      (by gcongr)
  have hψ_m : Measurable[ℱ (k + 1)] ψ_g := (msq hgn).div (measurable_const.add hGn)
  have hψ_bd : ∀ᵐ ω ∂μ, ‖ψ_g ω‖ ≤ 1 := ae_of_all _ fun ω ↦ by
    have : G (k + 1) ω = G k ω + ‖g (k + 1) ω‖ ^ 2 := optEMAMGradEnergy_succ ..
    have : 0 ≤ G k ω := optEMAMGradEnergy_nonneg ..
    have hpos : 0 ≤ 1 + G (k + 1) ω := by linarith [sq_nonneg ‖g (k + 1) ω‖]
    rw [Real.norm_of_nonneg (div_nonneg (sq_nonneg _) hpos)]
    exact div_le_one_of_le₀ (by linarith) hpos
  have hrhs_eq : rhs = t12 + gTerm := by ext ω; simp [rhs, t12, gTerm, ψ_g]; ring
  have hlam2 : 0 ≤ lam2 := by dsimp [lam2]; positivity
  have hrhs_bd : ∀ᵐ ω ∂μ, ‖rhs ω‖ ≤
      (2 * gHat) ^ 2 + lam1 * Real.sqrt (1 + (k : ℝ) * gHat ^ 2) * gHat ^ 2 + lam2 :=
    (ht12_bd.and hψ_bd).mono fun ω ⟨h12, h3⟩ ↦ by
      rw [hrhs_eq, Pi.add_apply]; exact (norm_add_le _ _).trans (add_le_add h12 ((norm_mul lam2
        _).trans_le ((mul_le_of_le_one_right (norm_nonneg _) h3).trans_eq
        (Real.norm_of_nonneg hlam2))))
  have heps_meas : Measurable[ℱ (k + 1)] eps := hgn.sub (hgn_m.mono hle_k le_rfl)
  have hW_meas : Measurable[ℱ k] W := (measurable_const.mul hαk).smul
    ((measurable_const.sub hαk).smul ((hmk.sub hgk_m).add (hgk_m.sub hgn_m)))
  have hgn_bdd := ae_norm_gradient_optEMAMX_le hσ x₁ hIID θ ε βFix τ hBG (k + 1)
  have heps_bdd : ∀ᵐ ω ∂μ, ‖eps ω‖ ≤ 2 * gHat := ((hBG_bdd (k + 1) k.succ_pos).and
    hgn_bdd).mono fun _ ⟨h1, h2⟩ ↦ (norm_sub_le _ _).trans (by linarith)
  have hW_bdd : ∀ᵐ ω ∂μ, ‖W ω‖ ≤ 8 * gHat := by
    filter_upwards [ae_norm_optEMAMS_le (f := f) hσ x₁ hIID θ ε βFix hτ0 hτ1 hBG k,
      ae_norm_gradient_optEMAMX_le hσ x₁ hIID θ ε βFix τ hBG k, hgn_bdd] with ω hs hg0 hg1
    have hA : ‖st k ω + (gradient f (x k ω) - gradNext ω)‖ ≤ 4 * gHat := (norm_add_le _ _).trans
      ((add_le_add hs ((norm_sub_le _ _).trans (add_le_add hg0 hg1))).trans_eq (by ring))
    have hα0 := (hα_m k ω).1.le; have hα1 := sub_nonneg.mpr (hα_m k ω).2
    dsimp [W]; rw [norm_smul, norm_smul, Real.norm_of_nonneg (mul_nonneg zero_le_two hα0),
      Real.norm_of_nonneg hα1]
    exact (mul_le_mul (by linarith [(hα_m k ω).2] : 2 * α k ω ≤ 2) ((mul_le_of_le_one_left
      (norm_nonneg _) (by linarith)).trans hA) (mul_nonneg hα1 (norm_nonneg _))
      zero_le_two).trans_eq (by ring)
  obtain ⟨hα, hβ, hγ⟩ := optEMAM_measurable_rules βFix
  have heps_zero : μ[eps | ℱ k] =ᵐ[μ] 0 := by
    have hg_ce := condExp_optEMAG_ae_eq_gradient hσ x₁ hIID θ ε τ (chooseAlpha := fun _ r ↦ r)
      (chooseBeta := fun _ _ ↦ βFix) (chooseGamma := optEMAMGammaRule) hα hβ hγ
      (hasBoundedStochGrad_optEMA_of_optEMAM hBG) (t := k + 1) k.succ_pos
    simp only [Nat.add_sub_cancel, ← optEMAMG_eq, ← optEMAMX_eq] at hg_ce
    have hgn_i := integrable_of_sm_ae_bound hm_prev hgn_m gHat hgn_bdd
    filter_upwards [condExp_sub (f := g (k + 1)) (g := gradNext) (integrable_of_sm_ae_bound hm_cur
      hgn gHat (hBG_bdd (k + 1) k.succ_pos)) hgn_i (ℱ k), hg_ce] with ω hs hu
    change μ[g (k + 1) - gradNext | ℱ k] ω = (0 : Ω → EuclideanSpace ℝ (Fin n)) ω
    rw [hs, Pi.sub_apply, (hu : μ[g (k + 1) | ℱ k] ω = gradNext ω), congrFun
      (condExp_of_stronglyMeasurable hm_prev hgn_m.stronglyMeasurable hgn_i) ω, sub_self,
      Pi.zero_apply]
  have hψ_eps_int : Integrable ψ_eps μ := integrable_of_sm_ae_bound hm_cur
    ((msq heps_meas).div (measurable_const.add hGn)) ((2 * gHat) ^ 2) (heps_bdd.mono fun ω hω ↦ by
      have := optEMAMGradEnergy_nonneg sg x₁ (fun j ↦ ξ j ω) θ ε βFix τ (k + 1)
      rw [Real.norm_of_nonneg (by positivity)]
      exact (div_le_self (sq_nonneg _) (by linarith)).trans (pow_le_pow_left₀ (norm_nonneg _) hω 2))
  have ht4_int : Integrable t4 μ := integrable_of_sm_ae_bound hm_cur
    (continuous_inner.measurable.comp ((hW_meas.mono hle_k le_rfl).prodMk heps_meas))
    ((8 * gHat) * (2 * gHat)) ((hW_bdd.and heps_bdd).mono fun _ ⟨hWω, hepsω⟩ ↦
      (abs_real_inner_le_norm ..).trans (mul_le_mul hWω hepsω (norm_nonneg _) (by positivity)))
  have hpt : lhs ≤ᵐ[μ] (t12 + t3) + t4 :=
    (ae_forall_Icc_norm_optEMAMG_le x₁ ξ θ ε βFix τ hBG (k + 1)).mono fun ω hgω ↦
      optEMAMS_sq_pathwise_le hf sg x₁ (fun j ↦ ξ j ω) hθ hε hτ0 hτ1 hgHat_pos.le k hgω
  have hce_t4 : μ[t4 | ℱ k] =ᵐ[μ] 0 := by
    have hpull := condExp_stronglyMeasurable_bilin_of_bound (innerSL ℝ) hm_prev
      hW_meas.stronglyMeasurable (integrable_of_sm_ae_bound hm_cur heps_meas (2 * gHat) heps_bdd)
      (8 * gHat) hW_bdd
    filter_upwards [hpull, heps_zero] with ω h1 h2
    have h1' : μ[t4 | ℱ k] ω = (innerSL ℝ) (W ω) (μ[eps | ℱ k] ω) := h1
    change μ[t4 | ℱ k] ω = (0 : Ω → ℝ) ω; rw [h1', h2, Pi.zero_apply, map_zero, Pi.zero_apply]
  have hce_t3 : μ[t3 | ℱ k] ≤ᵐ[μ] μ[gTerm | ℱ k] := by
    have hself := condExp_optEMA_selfNormalizedNoise_ae_le hf hσ x₁ hIID θ ε τ (chooseAlpha :=
      fun _ r ↦ r) (chooseBeta := fun _ _ ↦ βFix) (chooseGamma := optEMAMGammaRule) hα hβ hγ
      (hasBoundedStochGrad_optEMA_of_optEMAM hBG) (t := k + 1) k.succ_pos
    simp only [Nat.add_sub_cancel, ← optEMAMG_eq, ← optEMAMX_eq, ← optEMAMGradEnergy_eq] at hself
    filter_upwards [condExp_smul (m₀ := mΩ) (μ := μ) c0 ψ_eps (ℱ k),
      condExp_smul (m₀ := mΩ) (μ := μ) lam2 ψ_g (ℱ k), hself] with ω hs1 hs2 hs
    rw [hs1, hs2]; simp only [Pi.smul_apply, smul_eq_mul]
    exact (mul_le_mul_of_nonneg_left (hs : μ[ψ_eps | ℱ k] ω ≤ _)
      (by dsimp [c0]; positivity)).trans_eq (by dsimp [lam2]; ring)
  have hlhs_int := integrable_of_sm_ae_bound hm_cur hlhs_m _ hlhs_bd
  have ht12_int := integrable_of_sm_ae_bound hm_cur ht12_m _ ht12_bd
  have hrhs_m : Measurable[ℱ (k + 1)] rhs := hrhs_eq ▸ ht12_m.add (measurable_const.mul hψ_m)
  refine ⟨hlhs_m, hlhs_bd, hlhs_int, hrhs_m, hrhs_bd,
    integrable_of_sm_ae_bound hm_cur hrhs_m _ hrhs_bd, ?_⟩
  rw [hrhs_eq]
  filter_upwards [condExp_mono (m := ℱ k) hlhs_int ((ht12_int.add (hψ_eps_int.smul c0)).add
      ht4_int) hpt, condExp_add (ht12_int.add (hψ_eps_int.smul c0)) ht4_int (ℱ k),
    condExp_add ht12_int (hψ_eps_int.smul c0) (ℱ k), hce_t4, hce_t3, condExp_add ht12_int
      ((integrable_of_sm_ae_bound hm_cur hψ_m _ hψ_bd).smul lam2) (ℱ k)] with
    ω hmω ha1ω ha2ω ht4ω ht3ω hrω
  dsimp [t3, gTerm] at ht3ω
  rw [ha1ω, Pi.add_apply, ha2ω, Pi.add_apply, ht4ω, Pi.zero_apply] at hmω
  rw [hrω, Pi.add_apply]; linarith

/-- **Lemma `lemma:bound:eee:1` (conditional form)**: for `t ≥ 1`,
`E[‖s_t‖^2 | ℱ (t - 1)] ≤ E[(1 - α_t / 4) * ‖s_{t-1}‖^2 + B_t | ℱ (t - 1)]` a.s. -/
theorem condExp_optEMAMS_sq_ae_le {mΩ : MeasurableSpace Ω} [MeasurableSpace Ξ]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ} {D : Measure Ξ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {L : ℝ} (hf : Optimization.IsLipschitzGrad L f)
    {sg : EuclideanSpace ℝ (Fin n) → Ξ → EuclideanSpace ℝ (Fin n)} {σ gHat : ℝ}
    (hσ : IsStochGradOracle f sg D σ) (x₁ : EuclideanSpace ℝ (Fin n)) {ξ : ℕ → Ω → Ξ}
    (hIID : IsAdaptedIIDNoise ξ ℱ μ D) {θ ε βFix τ : ℝ} (hθ : 0 < θ) (hε : 0 < ε)
    (_hβ0 : 0 ≤ βFix) (_hβ1 : βFix ≤ 1) (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1) (hBG : HasBoundedStochGrad
      (fun t ω ↦ optEMAMG sg x₁ (fun j ↦ ξ j ω) θ ε βFix τ t) μ gHat) {t : ℕ} (ht : 1 ≤ t) :
    μ[(fun ω ↦ ‖optEMAMS f sg x₁ (fun j ↦ ξ j ω) θ ε βFix τ t‖ ^ 2) | ℱ (t - 1)] ≤ᵐ[μ]
      μ[(fun ω ↦ (1 - optEMAMAlpha sg x₁ (fun j ↦ ξ j ω) θ ε βFix τ t / 4) *
        ‖optEMAMS f sg x₁ (fun j ↦ ξ j ω) θ ε βFix τ (t - 1)‖ ^ 2 + ((3 * θ ^ 2 * L ^ 2 / ε ^ 2 *
        (1 + gHat)) * (optEMAMGamma sg x₁ (fun j ↦ ξ j ω) θ ε βFix τ (t - 1) ^ 2 / optEMAMAlpha
        sg x₁ (fun j ↦ ξ j ω) θ ε βFix τ (t - 1)) * ‖optEMAMM sg x₁ (fun j ↦ ξ j ω) θ ε βFix τ
        (t - 1)‖ ^ 2 + (1 + gHat ^ 2 + 10 * gHat ^ 3) * (4 + 2 * gHat ^ 2) * (‖optEMAMG sg x₁
        (fun j ↦ ξ j ω) θ ε βFix τ t‖ ^ 2 / (1 + ∑ i ∈ Finset.Icc 1 t, ‖optEMAMG sg x₁
        (fun j ↦ ξ j ω) θ ε βFix τ i‖ ^ 2)))) | ℱ (t - 1)] := by
  obtain ⟨k, rfl⟩ : ∃ k, t = k + 1 := ⟨t - 1, (Nat.sub_add_cancel ht).symm⟩
  rw [Nat.add_sub_cancel]; simp_rw [← optEMAMGradEnergy_eq_sum]
  exact (optEMAM_step_data_and_condExp hf hσ x₁ hIID hθ hε hτ0 hτ1 hBG k).2.2.2.2.2.2

/-- **Lemma `lemma:bound:eee:1` (predictable-multiplier expectation form)**: for `t ≥ 1` and
any nonnegative integrable `ℱ (t - 1)`-measurable `H`,
`E[H * ‖s_t‖^2] ≤ E[H * ((1 - α_t / 4) * ‖s_{t-1}‖^2 + B_t)]`. -/
theorem integral_mul_optEMAMS_sq_le {mΩ : MeasurableSpace Ω} [MeasurableSpace Ξ]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ} {D : Measure Ξ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {L : ℝ} (hf : Optimization.IsLipschitzGrad L f)
    {sg : EuclideanSpace ℝ (Fin n) → Ξ → EuclideanSpace ℝ (Fin n)} {σ gHat : ℝ}
    (hσ : IsStochGradOracle f sg D σ) (x₁ : EuclideanSpace ℝ (Fin n)) {ξ : ℕ → Ω → Ξ}
    (hIID : IsAdaptedIIDNoise ξ ℱ μ D) {θ ε βFix τ : ℝ} (hθ : 0 < θ) (hε : 0 < ε)
    (_hβ0 : 0 ≤ βFix) (_hβ1 : βFix ≤ 1) (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1) (hBG : HasBoundedStochGrad
      (fun t ω ↦ optEMAMG sg x₁ (fun j ↦ ξ j ω) θ ε βFix τ t) μ gHat) {t : ℕ} (ht : 1 ≤ t)
    {H : Ω → ℝ} (hH_meas : Measurable[ℱ (t - 1)] H) (hH_nn : ∀ᵐ ω ∂μ, 0 ≤ H ω)
    (hH_int : Integrable H μ) :
    ∫ ω, H ω * ‖optEMAMS f sg x₁ (fun j ↦ ξ j ω) θ ε βFix τ t‖ ^ 2 ∂μ ≤
      ∫ ω, H ω * ((1 - optEMAMAlpha sg x₁ (fun j ↦ ξ j ω) θ ε βFix τ t / 4) *
        ‖optEMAMS f sg x₁ (fun j ↦ ξ j ω) θ ε βFix τ (t - 1)‖ ^ 2 + ((3 * θ ^ 2 * L ^ 2 / ε ^ 2 *
        (1 + gHat)) * (optEMAMGamma sg x₁ (fun j ↦ ξ j ω) θ ε βFix τ (t - 1) ^ 2 / optEMAMAlpha
        sg x₁ (fun j ↦ ξ j ω) θ ε βFix τ (t - 1)) * ‖optEMAMM sg x₁ (fun j ↦ ξ j ω) θ ε βFix τ
        (t - 1)‖ ^ 2 + (1 + gHat ^ 2 + 10 * gHat ^ 3) * (4 + 2 * gHat ^ 2) * (‖optEMAMG sg x₁
        (fun j ↦ ξ j ω) θ ε βFix τ t‖ ^ 2 / (1 + ∑ i ∈ Finset.Icc 1 t, ‖optEMAMG sg x₁
        (fun j ↦ ξ j ω) θ ε βFix τ i‖ ^ 2)))) ∂μ := by
  obtain ⟨k, rfl⟩ : ∃ k, t = k + 1 := ⟨t - 1, (Nat.sub_add_cancel ht).symm⟩
  rw [Nat.add_sub_cancel] at hH_meas ⊢; simp_rw [← optEMAMGradEnergy_eq_sum]
  obtain ⟨hlm, hlb, hli, hrm, hrb, hri, hcond⟩ :=
    optEMAM_step_data_and_condExp hf hσ x₁ hIID hθ hε hτ0 hτ1 hBG k
  have hmul {u : Ω → ℝ} (hum : Measurable[ℱ (k + 1)] u) {C : ℝ} (hub : ∀ᵐ ω ∂μ, ‖u ω‖ ≤ C) :
      Integrable (fun ω ↦ H ω * u ω) μ := (hH_int.bdd_mul
    (hum.mono (ℱ.le (k + 1)) le_rfl).stronglyMeasurable.aestronglyMeasurable hub).congr
    (ae_of_all _ fun _ ↦ mul_comm _ _)
  refine (integral_condExp (ℱ.le k)).symm.trans_le ((integral_mono_ae integrable_condExp
    integrable_condExp ?_).trans_eq (integral_condExp (ℱ.le k)))
  filter_upwards [condExp_mul_of_stronglyMeasurable_left hH_meas.stronglyMeasurable
    (hmul hlm hlb) hli, condExp_mul_of_stronglyMeasurable_left hH_meas.stronglyMeasurable
    (hmul hrm hrb) hri, hcond, hH_nn] with ω h1 h2 hc hHω
  exact (le_of_eq h1).trans ((mul_le_mul_of_nonneg_left hc hHω).trans_eq h2.symm)

end TrackingErrorRecursion

/-! ### One-step descent inequality (`lemma:OptEMA:M:suff:dec`) -/

section OneStepDescent

variable {n : ℕ} {Ω Ξ : Type*}

private lemma neg_sq_div_add_mul_div_le_of_le {h H ε x y : ℝ} (hh : 0 < h) (hH : h ≤ H)
    (hε : 0 < ε) :
    -(x ^ 2 / h) + (y / ε) * x ≤ -(x ^ 2 / (2 * H)) + (H / (2 * ε ^ 2)) * y ^ 2 := by
  have h1 := (div_nonneg (sq_nonneg (x - h * y / ε)) (by positivity : 0 ≤ 2 * h)).trans_eq
    (by field_simp [hh.ne', hε.ne']; ring : (x - h * y / ε) ^ 2 / (2 * h) =
      x ^ 2 / (2 * h) - (y / ε) * x + (h / (2 * ε ^ 2)) * y ^ 2)
  linarith [neg_le_neg (div_le_div_of_nonneg_left (sq_nonneg x) (by positivity : 0 < 2 * h)
      (by linarith : 2 * h ≤ 2 * H)), mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hH
      (by positivity : 0 ≤ 2 * ε ^ 2)) (sq_nonneg y),
    show x ^ 2 / h = x ^ 2 / (2 * h) + x ^ 2 / (2 * h) by field_simp [hh.ne']; ring]

/-- **Lemma `lemma:OptEMA:M:suff:dec` (deterministic pathwise form)**: under
`IsLipschitzGrad L f`, `0 < θ`, `0 < ε ≤ 1`, `0 ≤ τ`, `0 ≤ gHat`, and `‖v_t‖ ≤ gHat ^ 2`,
both one-step descent inequalities hold at step `t`. -/
theorem optEMAM_descent_ineq_of_norm_v_le {f : EuclideanSpace ℝ (Fin n) → ℝ} {L : ℝ}
    (hf : Optimization.IsLipschitzGrad L f)
    (sg : EuclideanSpace ℝ (Fin n) → Ξ → EuclideanSpace ℝ (Fin n)) (x₁ : EuclideanSpace ℝ (Fin n))
    (ξ : ℕ → Ξ) {θ ε βFix τ gHat : ℝ} (hθ : 0 < θ) (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hτ0 : 0 ≤ τ)
    (hgHat : 0 ≤ gHat) (t : ℕ) (hv : ‖optEMAMV sg x₁ ξ θ ε βFix τ t‖ ≤ gHat ^ 2) :
    (θ / (2 * (1 + gHat))) * optEMAMGamma sg x₁ ξ θ ε βFix τ t *
        ‖gradient f (optEMAMX sg x₁ ξ θ ε βFix τ t)‖ ^ 2 +
        f (optEMAMX sg x₁ ξ θ ε βFix τ (t + 1)) - f (optEMAMX sg x₁ ξ θ ε βFix τ t) ≤
      (θ / (2 * ε ^ 2) * (1 + gHat)) * optEMAMGamma sg x₁ ξ θ ε βFix τ t *
        ‖optEMAMS f sg x₁ ξ θ ε βFix τ t‖ ^ 2 + (L * θ ^ 2 / (2 * ε ^ 2)) *
        optEMAMGamma sg x₁ ξ θ ε βFix τ t ^ 2 * ‖optEMAMM sg x₁ ξ θ ε βFix τ t‖ ^ 2 ∧
    (θ / (2 * (1 + gHat))) * optEMAMGamma sg x₁ ξ θ ε βFix τ t *
        ‖optEMAMM sg x₁ ξ θ ε βFix τ t‖ ^ 2 +
        f (optEMAMX sg x₁ ξ θ ε βFix τ (t + 1)) - f (optEMAMX sg x₁ ξ θ ε βFix τ t) ≤
      (θ / (2 * ε ^ 2) * (1 + gHat)) * optEMAMGamma sg x₁ ξ θ ε βFix τ t *
        ‖optEMAMS f sg x₁ ξ θ ε βFix τ t‖ ^ 2 + (L * θ ^ 2 / (2 * ε ^ 2)) *
        optEMAMGamma sg x₁ ξ θ ε βFix τ t ^ 2 * ‖optEMAMM sg x₁ ξ θ ε βFix τ t‖ ^ 2 := by
  let x := optEMAMX sg x₁ ξ θ ε βFix τ; let m := optEMAMM sg x₁ ξ θ ε βFix τ
  let v := optEMAMV sg x₁ ξ θ ε βFix τ; let γ := optEMAMGamma sg x₁ ξ θ ε βFix τ
  let s := optEMAMS f sg x₁ ξ θ ε βFix τ; let d := scalarAddVec ε (vecSqrt (v t))
  let gf := gradient f (x t); let h : ℝ := ε + Real.sqrt (vecSupNorm (v t))
  have hθγ_nn : 0 ≤ θ * γ t := mul_nonneg hθ.le (optEMAMGamma_pos hτ0 ..).le
  have hh_pos : 0 < h := hε0.trans_le (le_add_of_nonneg_right (Real.sqrt_nonneg _))
  have hh_le : h ≤ 1 + gHat := add_le_add hε1
    ((Real.sqrt_le_sqrt ((vecSupNorm_le_norm (v t)).trans hv)).trans_eq (Real.sqrt_sq hgHat))
  have hx_diff : x (t + 1) - x t = -(θ * γ t) • vecDiv (m t) d := by
    dsimp [x]; rw [optEMAMX_succ, sub_sub_cancel_left, neg_smul]
  have hstep_sq : (L / 2) * ‖x (t + 1) - x t‖ ^ 2 ≤
      (L * θ ^ 2 / (2 * ε ^ 2)) * γ t ^ 2 * ‖m t‖ ^ 2 := by
    have := hf.nonneg; have hnorm : ‖x (t + 1) - x t‖ ≤ θ * γ t * (‖m t‖ / ε) := by
      rw [hx_diff, neg_smul, norm_neg, norm_smul, Real.norm_of_nonneg hθγ_nn]
      exact mul_le_mul_of_nonneg_left (norm_vecDiv_scalarAddVec_sqrt_le hε0 (m t) (v t)) hθγ_nn
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hnorm 2)
      (by positivity)).trans_eq (by ring)
  have hfin {u : ℝ} (hin : -(inner ℝ gf (vecDiv (m t) d)) ≤ -(u ^ 2 / (2 * (1 + gHat))) +
      ((1 + gHat) / (2 * ε ^ 2)) * ‖s t‖ ^ 2) : (θ / (2 * (1 + gHat))) * γ t * u ^ 2 +
      f (x (t + 1)) - f (x t) ≤ (θ / (2 * ε ^ 2) * (1 + gHat)) * γ t * ‖s t‖ ^ 2 +
      (L * θ ^ 2 / (2 * ε ^ 2)) * γ t ^ 2 * ‖m t‖ ^ 2 := by
    have hin' : inner ℝ gf (x (t + 1) - x t) ≤ -((θ / (2 * (1 + gHat))) * γ t * u ^ 2) +
        (θ / (2 * ε ^ 2) * (1 + gHat)) * γ t * ‖s t‖ ^ 2 := (le_of_eq (by
      rw [hx_diff, inner_smul_right]; ring)).trans ((mul_le_mul_of_nonneg_left hin
      hθγ_nn).trans_eq (by ring))
    linarith [hf.apply_le_quadratic_upper (x t) (x (t + 1))]
  refine ⟨hfin ?_, hfin ?_⟩
  · rw [show vecDiv (m t) d = vecDiv gf d + vecDiv (s t) d by
        ext i; simp only [PiLp.add_apply, vecDiv_apply, s, optEMAMS_def, gf, PiLp.sub_apply]; ring,
      inner_add_right]
    linarith [(inner_vecDiv_scalarAddVec_sqrt_ge hε0 gf (v t) : ‖gf‖ ^ 2 / h ≤
        inner ℝ gf (vecDiv gf d)), (neg_le_abs _).trans ((abs_real_inner_le_norm gf
        (vecDiv (s t) d)).trans (mul_le_mul_of_nonneg_left (norm_vecDiv_scalarAddVec_sqrt_le hε0
        (s t) (v t)) (norm_nonneg gf))), neg_sq_div_add_mul_div_le_of_le hh_pos hh_le hε0
        (x := ‖gf‖) (y := ‖s t‖)]
  · rw [show gf = m t - s t by ext i; simp only [gf, s, optEMAMS_def, PiLp.sub_apply]; ring,
      inner_sub_left]
    linarith [(inner_vecDiv_scalarAddVec_sqrt_ge hε0 (m t) (v t) : ‖m t‖ ^ 2 / h ≤
        inner ℝ (m t) (vecDiv (m t) d)), (show inner ℝ (s t) (vecDiv (m t) d) ≤
        (‖s t‖ / ε) * ‖m t‖ from (real_inner_le_norm ..).trans ((mul_le_mul_of_nonneg_left
        (norm_vecDiv_scalarAddVec_sqrt_le hε0 (m t) (v t)) (norm_nonneg _)).trans_eq (by ring))),
      neg_sq_div_add_mul_div_le_of_le hh_pos hh_le hε0 (x := ‖m t‖) (y := ‖s t‖)]

/-- **Lemma `lemma:OptEMA:M:suff:dec` (almost-sure form)**: for all `t : ℕ`, both one-step
descent inequalities hold almost surely under `0 < θ`, `0 < ε ≤ 1`, `0 ≤ βFix ≤ 1`,
`0 ≤ τ ≤ 1`, `IsLipschitzGrad L f`, and `HasBoundedStochGrad`. -/
theorem ae_optEMAM_descent_ineq {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {L : ℝ} (hf : Optimization.IsLipschitzGrad L f)
    (sg : EuclideanSpace ℝ (Fin n) → Ξ → EuclideanSpace ℝ (Fin n)) (x₁ : EuclideanSpace ℝ (Fin n))
    (ξ : ℕ → Ω → Ξ) {θ ε βFix τ gHat : ℝ} (hθ : 0 < θ) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hβ0 : 0 ≤ βFix) (hβ1 : βFix ≤ 1) (hτ0 : 0 ≤ τ) (_hτ1 : τ ≤ 1) (hBG : HasBoundedStochGrad
      (fun t ω ↦ optEMAMG sg x₁ (fun j ↦ ξ j ω) θ ε βFix τ t) μ gHat) (t : ℕ) :
    ∀ᵐ ω ∂μ, (θ / (2 * (1 + gHat))) * optEMAMGamma sg x₁ (fun j ↦ ξ j ω) θ ε βFix τ t *
        ‖gradient f (optEMAMX sg x₁ (fun j ↦ ξ j ω) θ ε βFix τ t)‖ ^ 2 +
        f (optEMAMX sg x₁ (fun j ↦ ξ j ω) θ ε βFix τ (t + 1)) - f (optEMAMX sg x₁
          (fun j ↦ ξ j ω) θ ε βFix τ t) ≤ (θ / (2 * ε ^ 2) * (1 + gHat)) *
        optEMAMGamma sg x₁ (fun j ↦ ξ j ω) θ ε βFix τ t * ‖optEMAMS f sg x₁ (fun j ↦ ξ j ω)
          θ ε βFix τ t‖ ^ 2 + (L * θ ^ 2 / (2 * ε ^ 2)) * optEMAMGamma sg x₁ (fun j ↦ ξ j ω)
        θ ε βFix τ t ^ 2 * ‖optEMAMM sg x₁ (fun j ↦ ξ j ω) θ ε βFix τ t‖ ^ 2 ∧
    (θ / (2 * (1 + gHat))) * optEMAMGamma sg x₁ (fun j ↦ ξ j ω) θ ε βFix τ t *
        ‖optEMAMM sg x₁ (fun j ↦ ξ j ω) θ ε βFix τ t‖ ^ 2 + f (optEMAMX sg x₁
          (fun j ↦ ξ j ω) θ ε βFix τ (t + 1)) - f (optEMAMX sg x₁ (fun j ↦ ξ j ω) θ ε βFix
          τ t) ≤ (θ / (2 * ε ^ 2) * (1 + gHat)) * optEMAMGamma sg x₁ (fun j ↦ ξ j ω)
        θ ε βFix τ t * ‖optEMAMS f sg x₁ (fun j ↦ ξ j ω) θ ε βFix τ t‖ ^ 2 +
        (L * θ ^ 2 / (2 * ε ^ 2)) * optEMAMGamma sg x₁ (fun j ↦ ξ j ω) θ ε βFix τ t ^ 2 *
        ‖optEMAMM sg x₁ (fun j ↦ ξ j ω) θ ε βFix τ t‖ ^ 2 :=
  (ae_norm_optEMAMV_le x₁ ξ θ ε hβ0 hβ1 τ hBG t).mono fun ω hvω ↦
    optEMAM_descent_ineq_of_norm_v_le hf sg x₁ (fun j ↦ ξ j ω) hθ hε0 hε1 hτ0
      (hasBoundedStochGrad_iff.mp hBG).1.le t hvω

end OneStepDescent

end Papers.arxiv_2603_09923
