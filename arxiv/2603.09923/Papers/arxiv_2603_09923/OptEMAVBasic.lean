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

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.MeanInequalities
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Basic Bounds and One-Step Descent Inequality for OptEMA-V

Pathwise and a.s. state bounds, one-step descent inequality,
momentum-gradient energy bound, stepsize ratio bound, and EMA accumulation bound.

## Formalization Notes
None.
-/

public section
noncomputable section
namespace Papers.arxiv_2603_09923

open Finset MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace

/-! ### OptEMA-V trajectory API -/
section OptEMAVTrajectoryAPI
variable {n : ℕ} {Ξ : Type*} (stochGrad : EuclideanSpace ℝ (Fin n) → Ξ → EuclideanSpace ℝ (Fin n))
  (x₁ : EuclideanSpace ℝ (Fin n)) (ξ : ℕ → Ξ) (θ ε : ℝ)
/-- OptEMA-V uses `α_t = αSeq t` for every `t ≥ 1`. -/
@[simp] theorem optEMAVAlpha_eq (τ : ℝ) (αSeq : ℕ → ℝ) (k : ℕ) :
    optEMAAlpha stochGrad x₁ ξ θ ε τ (fun j _ ↦ αSeq j) (fun _ r ↦ r) optEMAVGammaRule
      (k + 1) = αSeq (k + 1) := by rw [optEMAAlpha_succ]
/-- OptEMA-V sets `β_t = ρ_t = correctedRho τ g t`. -/
theorem optEMAVBeta_eq_correctedRho (αSeq : ℕ → ℝ) (τ : ℝ) (t : ℕ) :
    optEMAVBeta stochGrad x₁ ξ θ ε αSeq τ t =
      correctedRho τ (optEMAVG stochGrad x₁ ξ θ ε αSeq τ) t := by
  rw [show optEMAVG stochGrad x₁ ξ θ ε αSeq τ = optEMAG stochGrad x₁ ξ θ ε τ
    (fun j _ ↦ αSeq j) (fun _ r ↦ r) optEMAVGammaRule from funext fun _ ↦ optEMAVG_eq ..]
  cases t <;> simp [optEMAVBeta_eq, optEMABeta_succ, optEMARho_eq_correctedRho]
/-- Positivity of `optEMAVBeta` for `0 ≤ τ`. -/
theorem optEMAVBeta_pos (αSeq : ℕ → ℝ) {τ : ℝ} (hτ : 0 ≤ τ) (t : ℕ) :
    0 < optEMAVBeta stochGrad x₁ ξ θ ε αSeq τ t := by
  rw [optEMAVBeta_eq_correctedRho]; exact correctedRho_pos hτ _ t
/-- Upper bound `optEMAVBeta ≤ 1` for `τ ≤ 1`. -/
theorem optEMAVBeta_le_one (αSeq : ℕ → ℝ) {τ : ℝ} (hτ : τ ≤ 1) (t : ℕ) :
    optEMAVBeta stochGrad x₁ ξ θ ε αSeq τ t ≤ 1 := by
  rw [optEMAVBeta_eq_correctedRho]; exact correctedRho_le_one hτ _ t
private lemma optEMAVMNormSum_nonneg (αSeq : ℕ → ℝ) (τ : ℝ) (t : ℕ) :
    0 ≤ optEMAVMNormSum stochGrad x₁ ξ θ ε αSeq τ t :=
  (optEMAVMNormSum_eq ..).symm ▸ optEMAMNormSum_nonneg ..
/-- Monotonicity of `optEMAVMNormSum` in `t`. -/
theorem optEMAVMNormSum_mono (αSeq : ℕ → ℝ) (τ : ℝ) {s t : ℕ} (hst : s ≤ t) :
    optEMAVMNormSum stochGrad x₁ ξ θ ε αSeq τ s ≤ optEMAVMNormSum stochGrad x₁ ξ θ ε αSeq τ t := by
  rw [optEMAVMNormSum_eq, optEMAVMNormSum_eq, optEMAMNormSum_eq_sum, optEMAMNormSum_eq_sum]
  exact sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc_right hst) fun _ _ _ ↦ sq_nonneg _
/-- Effective stepsize identity `γ_t = 1 / √(1 + M_t)` for all `t : ℕ`. -/
theorem optEMAVGamma_eq_inv_sqrt (αSeq : ℕ → ℝ) (τ : ℝ) (t : ℕ) :
    optEMAVGamma stochGrad x₁ ξ θ ε αSeq τ t =
      1 / Real.sqrt (1 + optEMAVMNormSum stochGrad x₁ ξ θ ε αSeq τ t) := by
  cases t <;> simp [optEMAVGamma_eq, optEMAVMNormSum_eq, optEMAGamma_succ, optEMAVGammaRule_def]
/-- Positivity of the OptEMA-V stepsize `γ_t` for all `t : ℕ`. -/
theorem optEMAVGamma_pos (αSeq : ℕ → ℝ) (τ : ℝ) (t : ℕ) :
    0 < optEMAVGamma stochGrad x₁ ξ θ ε αSeq τ t := by
  have := optEMAVMNormSum_nonneg stochGrad x₁ ξ θ ε αSeq τ t
  rw [optEMAVGamma_eq_inv_sqrt]; positivity
/-- Antitonicity of `γ_t` for OptEMA-V: `γ_t ≤ γ_s` whenever `s ≤ t`. -/
theorem optEMAVGamma_antitone (αSeq : ℕ → ℝ) (τ : ℝ) {s t : ℕ} (hst : s ≤ t) :
    optEMAVGamma stochGrad x₁ ξ θ ε αSeq τ t ≤ optEMAVGamma stochGrad x₁ ξ θ ε αSeq τ s := by
  have := optEMAVMNormSum_nonneg stochGrad x₁ ξ θ ε αSeq τ s
  have := optEMAVMNormSum_mono stochGrad x₁ ξ θ ε αSeq τ hst
  rw [optEMAVGamma_eq_inv_sqrt, optEMAVGamma_eq_inv_sqrt]
  exact one_div_le_one_div_of_le (Real.sqrt_pos.mpr (by linarith)) (Real.sqrt_le_sqrt (by linarith))
/-- Upper bound `γ_t ≤ 1` for OptEMA-V for all `t : ℕ`. -/
theorem optEMAVGamma_le_one (αSeq : ℕ → ℝ) (τ : ℝ) (t : ℕ) :
    optEMAVGamma stochGrad x₁ ξ θ ε αSeq τ t ≤ 1 :=
  (optEMAVGamma_antitone stochGrad x₁ ξ θ ε αSeq τ t.zero_le).trans_eq (by simp [optEMAVGamma_eq])
/-- Every coordinate of `optEMAVV` is nonnegative for `0 ≤ τ ≤ 1`. -/
theorem optEMAVV_coord_nonneg (αSeq : ℕ → ℝ) {τ : ℝ} (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1) (t : ℕ)
    (i : Fin n) : 0 ≤ optEMAVV stochGrad x₁ ξ θ ε αSeq τ t i :=
  (optEMAVV_eq ..).symm ▸ optEMAV_coord_nonneg stochGrad x₁ ξ θ ε τ (fun j _ ↦ αSeq j)
    (fun _ r ↦ r) optEMAVGammaRule (fun _ _ h _ ↦ h) (fun _ _ _ h ↦ h) (hτ0 := hτ0)
    (hτ1 := hτ1) t i
end OptEMAVTrajectoryAPI

section OptEMAVAEMomentBounds
variable {n : ℕ} {Ω Ξ : Type*} {mΩ : MeasurableSpace Ω}
private lemma ae_forall_Icc_norm_optEMAVG_le {μ : Measure Ω}
    {sg : EuclideanSpace ℝ (Fin n) → Ξ → EuclideanSpace ℝ (Fin n)} {gHat : ℝ}
    {x₁ : EuclideanSpace ℝ (Fin n)} {ξ : ℕ → Ω → Ξ} {θ ε : ℝ} {αSeq : ℕ → ℝ} {τ : ℝ}
    (hBG : HasBoundedStochGrad (fun t ω ↦ optEMAVG sg x₁ (fun j ↦ ξ j ω) θ ε αSeq τ t) μ gHat)
    (t : ℕ) : ∀ᵐ ω ∂μ, ∀ i ∈ Icc 1 t, ‖optEMAVG sg x₁ (fun j ↦ ξ j ω) θ ε αSeq τ i‖ ≤ gHat :=
  ae_all_iff.mpr fun i ↦ (em (i ∈ Icc 1 t)).elim
    (fun hi ↦ ((hasBoundedStochGrad_iff.mp hBG).2 i (mem_Icc.mp hi).1).mono fun _ h _ ↦ h)
    (fun hi ↦ ae_of_all _ fun _ h ↦ (hi h).elim)
/-- Almost-sure momentum norm bound `‖m_t‖ ≤ gHat` for OptEMA-V. -/
theorem ae_norm_optEMAVM_le {μ : Measure Ω}
    {stochGrad : EuclideanSpace ℝ (Fin n) → Ξ → EuclideanSpace ℝ (Fin n)} {gHat : ℝ}
    (x₁ : EuclideanSpace ℝ (Fin n)) (ξ : ℕ → Ω → Ξ) (θ ε : ℝ) (αSeq : ℕ → ℝ) (τ : ℝ)
    (hα : ∀ t : ℕ, 1 ≤ t → 0 ≤ αSeq t ∧ αSeq t ≤ 1)
    (hBG : HasBoundedStochGrad
      (fun t ω ↦ optEMAVG stochGrad x₁ (fun j ↦ ξ j ω) θ ε αSeq τ t) μ gHat) (t : ℕ) :
    ∀ᵐ ω ∂μ, ‖optEMAVM stochGrad x₁ (fun j ↦ ξ j ω) θ ε αSeq τ t‖ ≤ gHat := by
  filter_upwards [ae_forall_Icc_norm_optEMAVG_le hBG t] with ω hω; rw [optEMAVM_eq]
  exact norm_optEMAM_le_of_forall stochGrad x₁ (fun j ↦ ξ j ω) θ ε τ (fun j _ ↦ αSeq j)
    (fun _ r ↦ r) optEMAVGammaRule (hasBoundedStochGrad_iff.mp hBG).1.le
    (fun k ↦ by simpa [optEMAVAlpha_eq] using hα (k + 1) (Nat.succ_pos k))
    fun i hi1 hit ↦ by simpa [optEMAVG_eq] using hω i (mem_Icc.mpr ⟨hi1, hit⟩)
/-- Almost-sure second-moment norm bound `‖v_t‖ ≤ gHat ^ 2` for OptEMA-V. -/
theorem ae_norm_optEMAVV_le {μ : Measure Ω}
    {stochGrad : EuclideanSpace ℝ (Fin n) → Ξ → EuclideanSpace ℝ (Fin n)} {gHat : ℝ}
    (x₁ : EuclideanSpace ℝ (Fin n)) (ξ : ℕ → Ω → Ξ) (θ ε : ℝ) (αSeq : ℕ → ℝ) {τ : ℝ}
    (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1)
    (hBG : HasBoundedStochGrad
      (fun t ω ↦ optEMAVG stochGrad x₁ (fun j ↦ ξ j ω) θ ε αSeq τ t) μ gHat) (t : ℕ) :
    ∀ᵐ ω ∂μ, ‖optEMAVV stochGrad x₁ (fun j ↦ ξ j ω) θ ε αSeq τ t‖ ≤ gHat ^ 2 := by
  filter_upwards [ae_forall_Icc_norm_optEMAVG_le hBG t] with ω hω; rw [optEMAVV_eq]
  refine norm_optEMAV_le_of_forall stochGrad x₁ (fun j ↦ ξ j ω) θ ε τ (fun j _ ↦ αSeq j)
    (fun _ r ↦ r) optEMAVGammaRule (fun k ↦ by
      simpa [optEMAVBeta_eq] using And.intro (optEMAVBeta_pos _ _ _ _ _ _ hτ0 (k + 1)).le
        (optEMAVBeta_le_one _ _ _ _ _ _ hτ1 (k + 1)))
    fun i hi1 hit ↦ by simpa [optEMAVG_eq] using hω i (mem_Icc.mpr ⟨hi1, hit⟩)
end OptEMAVAEMomentBounds

section OptEMAVAEGradBound
variable {n : ℕ} {Ω Ξ : Type*} {mΩ : MeasurableSpace Ω} [MeasurableSpace Ξ]
/-- Almost-sure gradient norm bound `‖∇f(x_t)‖ ≤ gHat` for OptEMA-V. -/
theorem ae_norm_gradient_optEMAVX_le {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℕ mΩ} {D : Measure Ξ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {stochGrad : EuclideanSpace ℝ (Fin n) → Ξ → EuclideanSpace ℝ (Fin n)} {σ gHat : ℝ}
    (hσ : IsStochGradOracle f stochGrad D σ) (x₁ : EuclideanSpace ℝ (Fin n)) {ξ : ℕ → Ω → Ξ}
    (hIID : IsAdaptedIIDNoise ξ ℱ μ D) (θ ε : ℝ) (αSeq : ℕ → ℝ) (τ : ℝ)
    (hBG : HasBoundedStochGrad
      (fun t ω ↦ optEMAVG stochGrad x₁ (fun j ↦ ξ j ω) θ ε αSeq τ t) μ gHat) (t : ℕ) :
    ∀ᵐ ω ∂μ, ‖gradient f (optEMAVX stochGrad x₁ (fun j ↦ ξ j ω) θ ε αSeq τ t)‖ ≤ gHat := by
  obtain ⟨hαm, hβm, hγm⟩ := optEMAV_measurable_rules αSeq
  simpa [optEMAVX_eq] using ae_norm_gradient_optEMAX_le hσ x₁ hIID θ ε τ hαm hβm hγm
    (by simpa [optEMAVG_eq] using hBG) t
end OptEMAVAEGradBound

/-! ### Momentum-gradient energy bound (`lemma:bound:m:using:g:2`) -/
section MomentumEnergyBound
variable {n : ℕ} {Ξ : Type*}
/-- **Lemma `lemma:bound:m:using:g:2`**: `∑ t ∈ Icc 1 T, ‖m_t‖^2 ≤ (α_1 / α_T) * ∑ t, ‖g_t‖^2`. -/
theorem sum_Icc_norm_optEMAVM_sq_le
    (stochGrad : EuclideanSpace ℝ (Fin n) → Ξ → EuclideanSpace ℝ (Fin n))
    (x₁ : EuclideanSpace ℝ (Fin n)) (ξ : ℕ → Ξ) (θ ε : ℝ) (αSeq : ℕ → ℝ) (τ : ℝ)
    {T : ℕ} (hT : 1 ≤ T) (hα : ∀ t : ℕ, 1 ≤ t → t ≤ T → 0 < αSeq t ∧ αSeq t ≤ 1)
    (hα_mono : ∀ s t : ℕ, 1 ≤ s → s ≤ t → t ≤ T → αSeq t ≤ αSeq s) :
    ∑ t ∈ Icc 1 T, ‖optEMAVM stochGrad x₁ ξ θ ε αSeq τ t‖ ^ 2 ≤
      (αSeq 1 / αSeq T) * ∑ t ∈ Icc 1 T, ‖optEMAVG stochGrad x₁ ξ θ ε αSeq τ t‖ ^ 2 := by
  let m := optEMAVM stochGrad x₁ ξ θ ε αSeq τ; let g := optEMAVG stochGrad x₁ ξ θ ε αSeq τ
  have hstep (t : ℕ) (ht : t ∈ Icc 1 T) :
      ‖m t‖ ^ 2 ≤ (1 - αSeq t) * ‖m (t - 1)‖ ^ 2 + αSeq t * ‖g t‖ ^ 2 := by
    obtain ⟨k, rfl⟩ : ∃ k, t = k + 1 := ⟨t - 1, (Nat.sub_add_cancel (mem_Icc.mp ht).1).symm⟩
    obtain ⟨ha0, ha1⟩ := hα _ (mem_Icc.mp ht).1 (mem_Icc.mp ht).2
    rw [Nat.add_sub_cancel, show m (k + 1) = (1 - αSeq (k + 1)) • m k + αSeq (k + 1) • g (k + 1)
        by simp only [m, g, optEMAVM_eq, optEMAVG_eq, optEMAM_succ, optEMAVAlpha_eq],
      norm_add_sq_real, norm_smul, norm_smul, inner_smul_left, inner_smul_right, starRingEnd_apply,
      star_trivial, Real.norm_of_nonneg (sub_nonneg.mpr ha1), Real.norm_of_nonneg ha0.le]
    nlinarith [sq_nonneg ‖m k - g (k + 1)‖, norm_sub_sq_real (m k) (g (k + 1)),
      mul_nonneg ha0.le (sub_nonneg.mpr ha1)]
  obtain ⟨K, rfl⟩ : ∃ K, T = K + 1 := ⟨T - 1, (Nat.sub_add_cancel hT).symm⟩
  have hsp (k : ℕ) : ∑ t ∈ Icc 1 (k + 1), (1 - αSeq t) * ‖m (t - 1)‖ ^ 2 =
      ∑ t ∈ Icc 1 k, (1 - αSeq (t + 1)) * ‖m t‖ ^ 2 := Nat.rec (by simp [m, optEMAVM_eq])
    (fun k ih ↦ by
      rw [sum_Icc_succ_top (by omega), ih, sum_Icc_succ_top (by omega), Nat.add_sub_cancel]) k
  have hprev : ∑ t ∈ Icc 1 K, (1 - αSeq (t + 1)) * ‖m t‖ ^ 2 ≤
      (1 - αSeq (K + 1)) * ∑ t ∈ Icc 1 K, ‖m t‖ ^ 2 := by
    rw [mul_sum]; exact sum_le_sum fun t ht ↦ mul_le_mul_of_nonneg_right (sub_le_sub_left
      (hα_mono (t + 1) (K + 1) (by omega) (by simp at ht; omega) le_rfl) 1) (sq_nonneg _)
  have hg : ∑ t ∈ Icc 1 (K + 1), αSeq t * ‖g t‖ ^ 2 ≤
      αSeq 1 * ∑ t ∈ Icc 1 (K + 1), ‖g t‖ ^ 2 := by
    rw [mul_sum]; exact sum_le_sum fun t ht ↦ mul_le_mul_of_nonneg_right
      (hα_mono 1 t le_rfl (mem_Icc.mp ht).1 (mem_Icc.mp ht).2) (sq_nonneg _)
  have hsum := sum_le_sum hstep; rw [sum_add_distrib, hsp K, sum_Icc_succ_top hT] at hsum
  obtain ⟨haT_pos, haT_le⟩ := hα (K + 1) hT le_rfl
  rw [div_mul_eq_mul_div, le_div_iff₀ haT_pos, sum_Icc_succ_top hT]
  nlinarith [mul_le_of_le_one_left (sq_nonneg ‖m (K + 1)‖) haT_le]
end MomentumEnergyBound

/-! ### State and stepsize ratio bounds (`lemma:bound:v`) -/
section StateAndRatioBounds
variable {n : ℕ} {Ξ : Type*}
/-- Deterministic pathwise stepsize ratio bound `γ_{t-1} ≤ (1 + gHat) * γ_t`. -/
theorem optEMAVGamma_pred_le_mul_of_le
    (stochGrad : EuclideanSpace ℝ (Fin n) → Ξ → EuclideanSpace ℝ (Fin n))
    (x₁ : EuclideanSpace ℝ (Fin n)) (ξ : ℕ → Ξ) (θ ε : ℝ) (αSeq : ℕ → ℝ) (τ : ℝ)
    {gHat : ℝ} {t : ℕ} (ht : 1 ≤ t) (hm : ‖optEMAVM stochGrad x₁ ξ θ ε αSeq τ t‖ ≤ gHat) :
    optEMAVGamma stochGrad x₁ ξ θ ε αSeq τ (t - 1) ≤
      (1 + gHat) * optEMAVGamma stochGrad x₁ ξ θ ε αSeq τ t := by
  obtain ⟨k, rfl⟩ : ∃ k, t = k + 1 := ⟨t - 1, (Nat.sub_add_cancel ht).symm⟩
  rw [Nat.add_sub_cancel, optEMAVGamma_eq_inv_sqrt, optEMAVGamma_eq_inv_sqrt]
  have hgHat : 0 ≤ gHat := (norm_nonneg _).trans hm
  have hMk := optEMAVMNormSum_nonneg stochGrad x₁ ξ θ ε αSeq τ k
  have hM1 := optEMAVMNormSum_nonneg stochGrad x₁ ξ θ ε αSeq τ (k + 1)
  have hsq : 1 + optEMAVMNormSum stochGrad x₁ ξ θ ε αSeq τ (k + 1) ≤
      (1 + optEMAVMNormSum stochGrad x₁ ξ θ ε αSeq τ k) * (1 + gHat) ^ 2 := by
    rw [optEMAVMNormSum_eq, optEMAMNormSum_succ, ← optEMAVMNormSum_eq, ← optEMAVM_eq]
    nlinarith [pow_le_pow_left₀ (norm_nonneg _) hm 2, sq_nonneg gHat]
  rw [mul_one_div, div_le_div_iff₀ (Real.sqrt_pos.mpr (by linarith))
    (Real.sqrt_pos.mpr (by linarith))]
  linarith [(Real.sqrt_le_sqrt hsq).trans_eq
    (by rw [Real.sqrt_mul (by linarith), Real.sqrt_sq (by linarith)])]
end StateAndRatioBounds

section AEStateAndRatioBounds
variable {n : ℕ} {Ω Ξ : Type*} {mΩ : MeasurableSpace Ω}
/-- **Lemma `lemma:bound:v`**: almost surely
`‖v_t‖ ≤ gHat^2 ∧ ‖m_t‖ ≤ gHat ∧ γ_t ≤ γ_{t-1} ≤ (1+gHat)γ_t`. -/
theorem ae_optEMAV_bounds {μ : Measure Ω}
    {stochGrad : EuclideanSpace ℝ (Fin n) → Ξ → EuclideanSpace ℝ (Fin n)} {gHat : ℝ}
    (x₁ : EuclideanSpace ℝ (Fin n)) (ξ : ℕ → Ω → Ξ) (θ ε : ℝ) (αSeq : ℕ → ℝ) {τ : ℝ}
    (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1) (hα : ∀ t : ℕ, 1 ≤ t → 0 < αSeq t ∧ αSeq t ≤ 1)
    (hBG : HasBoundedStochGrad
      (fun t ω ↦ optEMAVG stochGrad x₁ (fun j ↦ ξ j ω) θ ε αSeq τ t) μ gHat) (t : ℕ) :
    ∀ᵐ ω ∂μ,
      ‖optEMAVV stochGrad x₁ (fun j ↦ ξ j ω) θ ε αSeq τ t‖ ≤ gHat ^ 2 ∧
        ‖optEMAVM stochGrad x₁ (fun j ↦ ξ j ω) θ ε αSeq τ t‖ ≤ gHat ∧
        optEMAVGamma stochGrad x₁ (fun j ↦ ξ j ω) θ ε αSeq τ t ≤
          optEMAVGamma stochGrad x₁ (fun j ↦ ξ j ω) θ ε αSeq τ (t - 1) ∧
        optEMAVGamma stochGrad x₁ (fun j ↦ ξ j ω) θ ε αSeq τ (t - 1) ≤
          (1 + gHat) * optEMAVGamma stochGrad x₁ (fun j ↦ ξ j ω) θ ε αSeq τ t := by
  filter_upwards [ae_norm_optEMAVV_le x₁ ξ θ ε αSeq hτ0 hτ1 hBG t,
    ae_norm_optEMAVM_le x₁ ξ θ ε αSeq τ (fun s hs ↦ ⟨(hα s hs).1.le, (hα s hs).2⟩) hBG t]
    with ω hvω hmω
  refine ⟨hvω, hmω, optEMAVGamma_antitone _ _ _ _ _ _ _ (Nat.sub_le t 1), ?_⟩
  rcases t with _ | k
  · simp [optEMAVGamma_eq]; linarith [(hasBoundedStochGrad_iff.mp hBG).1]
  · exact optEMAVGamma_pred_le_mul_of_le _ _ _ _ _ _ _ (Nat.succ_pos k) hmω
end AEStateAndRatioBounds

/-! ### EMA accumulation bound (`lemma:alpha:b:gamma`) -/
section EMAAccumulationBound
/-- EMA product weight `Π_{j, t} = ∏_{k = j + 1}^t (1 - αSeq k)` (`1` when `j ≥ t`). -/
def emaProd (αSeq : ℕ → ℝ) (j t : ℕ) : ℝ := ∏ k ∈ Icc (j + 1) t, (1 - αSeq k)
theorem emaProd_def (αSeq : ℕ → ℝ) (j t : ℕ) :
    emaProd αSeq j t = ∏ k ∈ Icc (j + 1) t, (1 - αSeq k) := by rfl
@[simp] theorem emaProd_self (αSeq : ℕ → ℝ) (t : ℕ) : emaProd αSeq t t = 1 := by simp [emaProd_def]
theorem emaProd_succ (αSeq : ℕ → ℝ) {j t : ℕ} (hjt : j ≤ t) :
    emaProd αSeq j (t + 1) = (1 - αSeq (t + 1)) * emaProd αSeq j t := by
  rw [emaProd_def, emaProd_def, prod_Icc_succ_top (by omega : j + 1 ≤ t + 1), mul_comm]
theorem emaProd_nonneg {αSeq : ℕ → ℝ} {j t : ℕ}
    (hα : ∀ k : ℕ, j + 1 ≤ k → k ≤ t → αSeq k ≤ 1) : 0 ≤ emaProd αSeq j t :=
  prod_nonneg fun k hk ↦ sub_nonneg.mpr (hα k (mem_Icc.mp hk).1 (mem_Icc.mp hk).2)
theorem emaProd_le_one {αSeq : ℕ → ℝ} {j t : ℕ}
    (hα : ∀ k : ℕ, j + 1 ≤ k → k ≤ t → 0 ≤ αSeq k ∧ αSeq k ≤ 1) : emaProd αSeq j t ≤ 1 :=
  prod_le_one₀ (fun k hk ↦ sub_nonneg.mpr (hα k (mem_Icc.mp hk).1 (mem_Icc.mp hk).2).2)
    (fun k hk ↦ sub_le_self _ (hα k (mem_Icc.mp hk).1 (mem_Icc.mp hk).2).1)
/-- **Lemma `lemma:alpha:b:gamma`**: `∑ A_t ≤ ∑_t ∑_{j ≤ t} Π_{j,t} A_j ≤ (1 / α_T) ∑ A_t`. -/
theorem sum_Icc_le_sum_emaProd_and_le {A αSeq : ℕ → ℝ} {T : ℕ} (hT : 1 ≤ T)
    (hA : ∀ j ∈ Icc 1 T, 0 ≤ A j) (hα : ∀ t : ℕ, 1 ≤ t → t ≤ T → 0 < αSeq t ∧ αSeq t ≤ 1)
    (hα_mono : ∀ s t : ℕ, 1 ≤ s → s ≤ t → t ≤ T → αSeq t ≤ αSeq s) :
    ∑ t ∈ Icc 1 T, A t ≤ ∑ t ∈ Icc 1 T, ∑ j ∈ Icc 1 t, emaProd αSeq j t * A j ∧
      ∑ t ∈ Icc 1 T, ∑ j ∈ Icc 1 t, emaProd αSeq j t * A j ≤
        (1 / αSeq T) * ∑ t ∈ Icc 1 T, A t := by
  refine ⟨sum_le_sum fun t ht ↦ ?_, ?_⟩
  · rcases mem_Icc.mp ht with ⟨ht1, htT⟩
    obtain ⟨m, rfl⟩ : ∃ m, t = m + 1 := ⟨t - 1, (Nat.sub_add_cancel ht1).symm⟩
    rw [sum_Icc_succ_top (by omega : 1 ≤ m + 1), emaProd_self, one_mul]
    exact le_add_of_nonneg_of_le (sum_nonneg fun j hj ↦ mul_nonneg (emaProd_nonneg fun k _ _ ↦
      (hα k (by omega) (by omega)).2) (hA j (Icc_subset_Icc_right (by omega : m ≤ T) hj))) le_rfl
  · have hswap : ∑ t ∈ Icc 1 T, ∑ j ∈ Icc 1 t, emaProd αSeq j t * A j =
        ∑ j ∈ Icc 1 T, ∑ t ∈ Icc j T, emaProd αSeq j t * A j := by
      rw [sum_sigma', sum_sigma']; refine sum_bij (fun p _ ↦ ⟨p.2, p.1⟩)
        (fun _ hp ↦ by simp at hp ⊢; omega) (fun ⟨_, _⟩ _ ⟨_, _⟩ _ h ↦ by cases h; rfl)
        (fun ⟨j, t⟩ hq ↦ ⟨⟨t, j⟩, by simp at hq ⊢; omega, rfl⟩) (fun _ _ ↦ rfl)
    rw [hswap, mul_sum]; refine sum_le_sum fun j hj ↦ ?_
    have hjT := (mem_Icc.mp hj).2; obtain ⟨haT_pos, haT_le⟩ := hα T hT le_rfl
    rw [← sum_mul]; refine mul_le_mul_of_nonneg_right ?_ (hA j hj)
    have hterm : ∑ t ∈ Icc j T, emaProd αSeq j t ≤ ∑ t ∈ Icc j T, (1 - αSeq T) ^ (t - j) :=
      sum_le_sum fun t ht ↦ by
        have htT := (mem_Icc.mp ht).2
        simpa [emaProd_def, prod_const, Nat.card_Icc, show t + 1 - (j + 1) = t - j by omega]
          using prod_le_prod₀ (s := Icc (j + 1) t) (f := fun k ↦ 1 - αSeq k)
            (g := fun _ ↦ 1 - αSeq T) (fun k hk ↦ sub_nonneg.mpr
              (hα k (by simp at hk; omega) (by simp at hk; omega)).2)
            (fun k hk ↦ sub_le_sub_left (hα_mono k T (by simp at hk; omega)
              (by simp at hk; omega) le_rfl) 1)
    have hre : ∑ t ∈ Icc j T, (1 - αSeq T) ^ (t - j) =
        ∑ i ∈ Finset.range (T - j + 1), (1 - αSeq T) ^ i := sum_bij (fun t _ ↦ t - j)
      (fun _ ht ↦ mem_range.mpr (by simp at ht; omega)) (fun _ h1 _ h2 _ ↦ by simp at h1 h2; omega)
      (fun i hi ↦ ⟨j + i, by simp at hi ⊢; omega, by omega⟩) (fun _ _ ↦ rfl)
    refine (hterm.trans_eq hre).trans ?_; rw [le_div_iff₀ haT_pos]
    nlinarith [pow_nonneg (sub_nonneg.mpr haT_le) (T - j + 1),
      geom_sum_mul (1 - αSeq T) (T - j + 1)]
end EMAAccumulationBound

/-! ### One-step descent inequality (`lemma:OptEMA:V:suff:dec`) -/
section OneStepDescent
section DescentDefs
variable {n : ℕ} {Ξ : Type*}
/-- One-step error term `E_t` in Lemma `\label{lemma:OptEMA:V:suff:dec}`. -/
def optEMAVE (stochGrad : EuclideanSpace ℝ (Fin n) → Ξ → EuclideanSpace ℝ (Fin n))
    (x₁ : EuclideanSpace ℝ (Fin n)) (ξ : ℕ → Ξ) (L θ ε gHat : ℝ) (αSeq : ℕ → ℝ) (τ : ℝ)
    (t : ℕ) : ℝ :=
  (θ ^ 2 * L / ε ^ 2) * optEMAVGamma stochGrad x₁ ξ θ ε αSeq τ (t - 1) ^ 2 *
      ‖optEMAVM stochGrad x₁ ξ θ ε αSeq τ (t - 1)‖ ^ 2 +
    (2 * θ * (ε + gHat) * gHat ^ 2 / ε ^ 4) *
      (optEMAVBeta stochGrad x₁ ξ θ ε αSeq τ t / αSeq t) *
      optEMAVGamma stochGrad x₁ ξ θ ε αSeq τ (t - 1) * ‖optEMAVM stochGrad x₁ ξ θ ε αSeq τ t‖ ^ 2
theorem optEMAVE_def (stochGrad : EuclideanSpace ℝ (Fin n) → Ξ → EuclideanSpace ℝ (Fin n))
    (x₁ : EuclideanSpace ℝ (Fin n)) (ξ : ℕ → Ξ) (L θ ε gHat : ℝ) (αSeq : ℕ → ℝ) (τ : ℝ)
    (t : ℕ) : optEMAVE stochGrad x₁ ξ L θ ε gHat αSeq τ t =
      (θ ^ 2 * L / ε ^ 2) * optEMAVGamma stochGrad x₁ ξ θ ε αSeq τ (t - 1) ^ 2 *
          ‖optEMAVM stochGrad x₁ ξ θ ε αSeq τ (t - 1)‖ ^ 2 +
        (2 * θ * (ε + gHat) * gHat ^ 2 / ε ^ 4) *
          (optEMAVBeta stochGrad x₁ ξ θ ε αSeq τ t / αSeq t) *
          optEMAVGamma stochGrad x₁ ξ θ ε αSeq τ (t - 1) *
          ‖optEMAVM stochGrad x₁ ξ θ ε αSeq τ t‖ ^ 2 := by rfl
/-- One-step descent term `D_t` in Lemma `\label{lemma:OptEMA:V:suff:dec}`. -/
def optEMAVD (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (stochGrad : EuclideanSpace ℝ (Fin n) → Ξ → EuclideanSpace ℝ (Fin n))
    (x₁ : EuclideanSpace ℝ (Fin n)) (ξ : ℕ → Ξ) (θ ε gHat : ℝ) (αSeq : ℕ → ℝ) (τ : ℝ)
    (t : ℕ) : ℝ :=
  (θ / (2 * (ε + gHat))) * αSeq t * optEMAVGamma stochGrad x₁ ξ θ ε αSeq τ (t - 1) *
    ‖gradient f (optEMAVX stochGrad x₁ ξ θ ε αSeq τ t)‖ ^ 2
theorem optEMAVD_def (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (stochGrad : EuclideanSpace ℝ (Fin n) → Ξ → EuclideanSpace ℝ (Fin n))
    (x₁ : EuclideanSpace ℝ (Fin n)) (ξ : ℕ → Ξ) (θ ε gHat : ℝ) (αSeq : ℕ → ℝ) (τ : ℝ)
    (t : ℕ) : optEMAVD f stochGrad x₁ ξ θ ε gHat αSeq τ t =
      (θ / (2 * (ε + gHat))) * αSeq t * optEMAVGamma stochGrad x₁ ξ θ ε αSeq τ (t - 1) *
        ‖gradient f (optEMAVX stochGrad x₁ ξ θ ε αSeq τ t)‖ ^ 2 := by rfl
private def optEMAVTheta (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (sg : EuclideanSpace ℝ (Fin n) → Ξ → EuclideanSpace ℝ (Fin n))
    (x₁ : EuclideanSpace ℝ (Fin n)) (ξ : ℕ → Ξ) (θ ε : ℝ) (αSeq : ℕ → ℝ) (τ : ℝ) (t : ℕ) : ℝ :=
  -θ * inner ℝ (gradient f (optEMAVX sg x₁ ξ θ ε αSeq τ t))
    (vecDiv (optEMAVM sg x₁ ξ θ ε αSeq τ t)
      (scalarAddVec ε (vecSqrt (optEMAVV sg x₁ ξ θ ε αSeq τ t))))

section DescentPrivate
variable {f : EuclideanSpace ℝ (Fin n) → ℝ}
  {sg : EuclideanSpace ℝ (Fin n) → Ξ → EuclideanSpace ℝ (Fin n)}
  {x₁ : EuclideanSpace ℝ (Fin n)} {ξ : ℕ → Ξ} {θ ε : ℝ} {αSeq : ℕ → ℝ} {τ : ℝ}
private lemma abs_optEMAVTheta_le {gHat : ℝ} (hθ : 0 < θ) (hε : 0 < ε) {t : ℕ}
    (hgf : ‖gradient f (optEMAVX sg x₁ ξ θ ε αSeq τ t)‖ ≤ gHat)
    (hm : ‖optEMAVM sg x₁ ξ θ ε αSeq τ t‖ ≤ gHat) :
    |optEMAVTheta f sg x₁ ξ θ ε αSeq τ t| ≤ θ * gHat ^ 2 / ε := by
  rw [optEMAVTheta, abs_mul, abs_neg, abs_of_pos hθ]
  exact (mul_le_mul_of_nonneg_left ((abs_real_inner_le_norm _ _).trans (mul_le_mul hgf
    ((norm_vecDiv_scalarAddVec_sqrt_le hε _ _).trans (div_le_div_of_nonneg_right hm hε.le))
    (norm_nonneg _) ((norm_nonneg _).trans hm))) hθ.le).trans_eq (by ring)
private lemma optEMAVX_succ_sub (t : ℕ) :
    optEMAVX sg x₁ ξ θ ε αSeq τ (t + 1) - optEMAVX sg x₁ ξ θ ε αSeq τ t =
      -(θ * optEMAVGamma sg x₁ ξ θ ε αSeq τ t) • vecDiv (optEMAVM sg x₁ ξ θ ε αSeq τ t)
        (scalarAddVec ε (vecSqrt (optEMAVV sg x₁ ξ θ ε αSeq τ t))) := by
  rw [optEMAVX_eq, optEMAVX_eq, optEMAX_succ, ← optEMAVGamma_eq, ← optEMAVM_eq, ← optEMAVV_eq,
    sub_sub_cancel_left, neg_smul]
private lemma norm_optEMAVX_succ_sub_le (hθ : 0 < θ) (hε : 0 < ε) (t : ℕ) :
    ‖optEMAVX sg x₁ ξ θ ε αSeq τ (t + 1) - optEMAVX sg x₁ ξ θ ε αSeq τ t‖ ≤
      θ * optEMAVGamma sg x₁ ξ θ ε αSeq τ t * (‖optEMAVM sg x₁ ξ θ ε αSeq τ t‖ / ε) := by
  have hc : 0 ≤ θ * optEMAVGamma sg x₁ ξ θ ε αSeq τ t := mul_nonneg hθ.le (optEMAVGamma_pos ..).le
  rw [optEMAVX_succ_sub, neg_smul, norm_neg, norm_smul, Real.norm_of_nonneg hc]
  exact mul_le_mul_of_nonneg_left (norm_vecDiv_scalarAddVec_sqrt_le hε _ _) hc
private lemma add_sqrt_vecSupNorm_le {gHat : ℝ} {v : EuclideanSpace ℝ (Fin n)}
    (hgHat : 0 ≤ gHat) (hv : ‖v‖ ≤ gHat ^ 2) : ε + Real.sqrt (vecSupNorm v) ≤ ε + gHat :=
  add_le_add le_rfl ((Real.sqrt_le_sqrt ((vecSupNorm_le_norm _).trans hv)).trans_eq
    (Real.sqrt_sq hgHat))
private lemma optEMAVTheta_gamma1_le {gHat θ ε α ρ : ℝ} (hθ : 0 < θ) (hε : 0 < ε) (hα : 0 < α)
    (hρ : 0 ≤ ρ) {gf m vPrev vCur g : EuclideanSpace ℝ (Fin n)} (hv0 : ∀ i, 0 ≤ vPrev i)
    (hv1 : ∀ i, 0 ≤ vCur i) (hv_eq : vPrev - vCur = ρ • (vPrev - vecSq g))
    (hv : ‖vPrev‖ ≤ gHat ^ 2) (hg : ‖g‖ ≤ gHat) :
    inner ℝ gf (θ • (vecDiv m (scalarAddVec ε (vecSqrt vPrev)) -
        vecDiv m (scalarAddVec ε (vecSqrt vCur)))) ≤
      (θ * α / (4 * (ε + Real.sqrt (vecSupNorm vPrev)))) * ‖gf‖ ^ 2 +
        (2 * θ * (ε + gHat) * gHat ^ 2 / ε ^ 4) * (ρ / α) * ‖m‖ ^ 2 := by
  set hPrev := ε + Real.sqrt (vecSupNorm vPrev); set ϖ : ℝ := θ * α / (4 * hPrev)
  set Δ := θ • (vecDiv m (scalarAddVec ε (vecSqrt vPrev)) -
    vecDiv m (scalarAddVec ε (vecSqrt vCur)))
  have hϖ : 0 < ϖ := by positivity
  have hhPrev_le := add_sqrt_vecSupNorm_le (ε := ε) ((norm_nonneg _).trans hg) hv
  have hyoung : inner ℝ gf Δ ≤ ϖ * ‖gf‖ ^ 2 + ‖Δ‖ ^ 2 / (4 * ϖ) := by
    have := sq_nonneg (2 * ϖ * ‖gf‖ - ‖Δ‖); field_simp; nlinarith [real_inner_le_norm gf Δ]
  have hv_diff : vecSupNorm (vPrev - vCur) ≤ 2 * ρ * gHat ^ 2 := by
    rw [hv_eq]; refine (vecSupNorm_le_norm _).trans ?_; rw [norm_smul, Real.norm_of_nonneg hρ]
    nlinarith [(norm_vecSq_le g).trans (pow_le_pow_left₀ (norm_nonneg _) hg 2),
      norm_sub_le vPrev (vecSq g)]
  have hΔ_bd : ‖Δ‖ ^ 2 ≤ θ ^ 2 * (‖m‖ ^ 2 * (2 * ρ * gHat ^ 2) / ε ^ 4) := by
    simp only [Δ, norm_smul, Real.norm_of_nonneg hθ.le, mul_pow]
    exact mul_le_mul_of_nonneg_left ((norm_vecDiv_scalarAddVec_sub_sq_le hε m vPrev vCur hv0
      hv1).trans (by gcongr)) (sq_nonneg θ)
  have h1 : ‖Δ‖ ^ 2 / (4 * ϖ) ≤
      (2 * θ * (ε + gHat) * gHat ^ 2 / ε ^ 4) * ((ρ / α) * ‖m‖ ^ 2) :=
    ((div_le_div_of_nonneg_right hΔ_bd (by positivity)).trans_eq (show _ =
      (2 * θ * hPrev * gHat ^ 2 / ε ^ 4) * ((ρ / α) * ‖m‖ ^ 2) by simp only [ϖ]; field_simp)).trans
      (by gcongr)
  linarith
private lemma optEMAVTheta_eq_gamma1_add_gamma2 (k : ℕ) :
    let dPrev := scalarAddVec ε (vecSqrt (optEMAVV sg x₁ ξ θ ε αSeq τ k))
    let dCur := scalarAddVec ε (vecSqrt (optEMAVV sg x₁ ξ θ ε αSeq τ (k + 1)))
    optEMAVTheta f sg x₁ ξ θ ε αSeq τ (k + 1) =
      inner ℝ (gradient f (optEMAVX sg x₁ ξ θ ε αSeq τ (k + 1)))
          (θ • (vecDiv (optEMAVM sg x₁ ξ θ ε αSeq τ (k + 1)) dPrev -
            vecDiv (optEMAVM sg x₁ ξ θ ε αSeq τ (k + 1)) dCur)) +
        (1 - αSeq (k + 1)) * optEMAVTheta f sg x₁ ξ θ ε αSeq τ k +
        θ * (1 - αSeq (k + 1)) * inner ℝ (gradient f (optEMAVX sg x₁ ξ θ ε αSeq τ k) -
            gradient f (optEMAVX sg x₁ ξ θ ε αSeq τ (k + 1)))
          (vecDiv (optEMAVM sg x₁ ξ θ ε αSeq τ k) dPrev) -
        θ * αSeq (k + 1) * inner ℝ (gradient f (optEMAVX sg x₁ ξ θ ε αSeq τ (k + 1)))
          (vecDiv (optEMAVG sg x₁ ξ θ ε αSeq τ (k + 1)) dPrev) := by
  intro dPrev dCur
  have hm_div : vecDiv (optEMAVM sg x₁ ξ θ ε αSeq τ (k + 1)) dPrev = (1 - αSeq (k + 1)) •
      vecDiv (optEMAVM sg x₁ ξ θ ε αSeq τ k) dPrev +
      αSeq (k + 1) • vecDiv (optEMAVG sg x₁ ξ θ ε αSeq τ (k + 1)) dPrev := by
    rw [optEMAVM_eq, optEMAM_succ, ← optEMAVM_eq, optEMAVAlpha_eq, ← optEMAVG_eq]
    ext i; simp [vecDiv_apply]; ring
  simp only [optEMAVTheta]; rw [inner_smul_right, inner_sub_right, hm_div, inner_add_right,
    inner_smul_right, inner_smul_right, inner_sub_left]; ring
private lemma optEMAV_smooth_term_le {L θ ε α γk : ℝ} (hf : Optimization.IsLipschitzGrad L f)
    (hθ : 0 < θ) (hε : 0 < ε) (hγk : 0 < γk) (ha0 : 0 ≤ α) (ha1 : α ≤ 1)
    {xk xk1 mk vk : EuclideanSpace ℝ (Fin n)}
    (hx : xk - xk1 = (θ * γk) • vecDiv mk (scalarAddVec ε (vecSqrt vk))) :
    θ * (1 - α) * γk * inner ℝ (gradient f xk - gradient f xk1)
        (vecDiv mk (scalarAddVec ε (vecSqrt vk))) ≤ (θ ^ 2 * L / ε ^ 2) * γk ^ 2 * ‖mk‖ ^ 2 := by
  have hL := hf.nonneg; have hq := norm_vecDiv_scalarAddVec_sqrt_le hε mk vk
  have hin : inner ℝ (gradient f xk - gradient f xk1)
      (vecDiv mk (scalarAddVec ε (vecSqrt vk))) ≤ L * (θ * γk * (‖mk‖ / ε)) * (‖mk‖ / ε) :=
    (real_inner_le_norm _ _).trans ((mul_le_mul_of_nonneg_right
      ((hf.norm_gradient_sub_le xk xk1).trans_eq (by rw [hx, norm_smul, Real.norm_of_nonneg
        (mul_nonneg hθ.le hγk.le)])) (norm_nonneg _)).trans (by gcongr))
  exact (mul_le_mul_of_nonneg_left hin (by positivity)).trans ((mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (sub_le_self _ ha0) hθ.le) hγk.le)
    (by positivity)).trans_eq (by ring))
end DescentPrivate
end DescentDefs

section DescentProof
variable {n : ℕ} {Ω Ξ : Type*} {mΩ : MeasurableSpace Ω} [MeasurableSpace Ξ]
private lemma int_add {μ : Measure Ω} {f g : Ω → ℝ}
    (hf : Integrable f μ) (hg : Integrable g μ) : Integrable (fun ω ↦ f ω + g ω) μ := hf.add hg
private lemma int_sub {μ : Measure Ω} {f g : Ω → ℝ}
    (hf : Integrable f μ) (hg : Integrable g μ) : Integrable (fun ω ↦ f ω - g ω) μ := hf.sub hg
private lemma optEMAV_meas {μ : Measure Ω} {ℱ : Filtration ℕ mΩ} {D : Measure Ξ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {sg : EuclideanSpace ℝ (Fin n) → Ξ → EuclideanSpace ℝ (Fin n)} {σ : ℝ}
    (hσ : IsStochGradOracle f sg D σ) (x₁ : EuclideanSpace ℝ (Fin n)) {ξ : ℕ → Ω → Ξ}
    (hIID : IsAdaptedIIDNoise ξ ℱ μ D) (θ ε : ℝ) (αSeq : ℕ → ℝ) (τ : ℝ) (k : ℕ) :
    Measurable[ℱ k] (fun ω ↦ optEMAVX sg x₁ (fun j ↦ ξ j ω) θ ε αSeq τ k) ∧
      Measurable[ℱ k] (fun ω ↦ optEMAVM sg x₁ (fun j ↦ ξ j ω) θ ε αSeq τ k) ∧
      Measurable[ℱ k] (fun ω ↦ optEMAVV sg x₁ (fun j ↦ ξ j ω) θ ε αSeq τ k) ∧
      Measurable[ℱ k] (fun ω ↦ optEMAVG sg x₁ (fun j ↦ ξ j ω) θ ε αSeq τ k) ∧
      Measurable[ℱ k] (fun ω ↦ optEMAVBeta sg x₁ (fun j ↦ ξ j ω) θ ε αSeq τ k) ∧
      Measurable[ℱ k] (fun ω ↦ optEMAVGamma sg x₁ (fun j ↦ ξ j ω) θ ε αSeq τ k) ∧
      Measurable[ℱ k] (fun ω ↦ optEMAVX sg x₁ (fun j ↦ ξ j ω) θ ε αSeq τ (k + 1)) := by
  obtain ⟨hαm, hβm, hγm⟩ := optEMAV_measurable_rules αSeq
  have h := optEMA_measurable_all (isStochGradOracle_iff.mp hσ).2.1 x₁
    (isAdaptedIIDNoise_iff.mp hIID).1 θ ε τ (chooseAlpha := fun j _ ↦ αSeq j)
    (chooseBeta := fun _ r ↦ r) (chooseGamma := optEMAVGammaRule) hαm hβm hγm k
  simp_rw [optEMAVX_eq, optEMAVM_eq, optEMAVV_eq, optEMAVG_eq, optEMAVBeta_eq, optEMAVGamma_eq]
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.1,
    h.2.2.2.2.2.2.2.2.2.2⟩
private lemma integrable_of_meas_ae_norm_le {μ : Measure Ω} [IsProbabilityMeasure μ]
    {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] {m : MeasurableSpace Ω} (hm : m ≤ mΩ) {φ : Ω → E}
    (hφ : Measurable[m] φ) (C : ℝ) (hC : ∀ᵐ ω ∂μ, ‖φ ω‖ ≤ C) : Integrable φ μ :=
  (MemLp.of_bound (hφ.stronglyMeasurable.mono hm).aestronglyMeasurable C hC).integrable one_le_two
private lemma integrable_gamma_inner_vecDiv {μ : Measure Ω} [IsProbabilityMeasure μ]
    {m : MeasurableSpace Ω} (hm : m ≤ mΩ) {ε c M₁ M₂ : ℝ} (hε : 0 < ε) (hM₁ : 0 ≤ M₁)
    {γ : Ω → ℝ} {u w v : Ω → EuclideanSpace ℝ (Fin n)} (hγm : Measurable[m] γ)
    (hum : Measurable[m] u) (hwm : Measurable[m] w) (hvm : Measurable[m] v)
    (hγ_bd : ∀ ω, 0 ≤ γ ω ∧ γ ω ≤ 1) (hu_bd : ∀ᵐ ω ∂μ, ‖u ω‖ ≤ M₁)
    (hw_bd : ∀ᵐ ω ∂μ, ‖w ω‖ ≤ M₂) : Integrable (fun ω ↦ c * γ ω *
      inner ℝ (u ω) (vecDiv (w ω) (scalarAddVec ε (vecSqrt (v ω))))) μ := by
  refine integrable_of_meas_ae_norm_le hm ((hγm.const_mul c).mul
    ((continuous_inner (𝕜 := ℝ)).measurable.comp (hum.prodMk (measurable_vecDiv.comp
      (hwm.prodMk ((measurable_scalarAddVec ε).comp (measurable_vecSqrt.comp hvm)))))))
    (|c| * M₁ * (M₂ / ε)) ?_
  filter_upwards [hu_bd, hw_bd] with ω huω hwω
  have h1 := (abs_real_inner_le_norm _ _).trans (mul_le_mul huω
    ((norm_vecDiv_scalarAddVec_sqrt_le hε (w ω) (v ω)).trans (div_le_div_of_nonneg_right hwω
      hε.le)) (norm_nonneg _) hM₁)
  have ⟨hγ0, hγ1⟩ := hγ_bd ω; rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hγ0]
  exact (show |c| * γ ω * |inner ℝ (u ω) _| ≤ |c| * 1 * (M₁ * (M₂ / ε)) by gcongr).trans_eq
    (by ring)
private lemma integrable_mul_gamma_pow_norm_sq {μ : Measure Ω} [IsProbabilityMeasure μ]
    {m : MeasurableSpace Ω} (hm : m ≤ mΩ) (c B M : ℝ) (p : ℕ) (b : Ω → ℝ) {γ : Ω → ℝ}
    {u : Ω → EuclideanSpace ℝ (Fin n)} (hbm : Measurable[m] b) (hγm : Measurable[m] γ)
    (hum : Measurable[m] u) (hb_bd : ∀ ω, 0 ≤ b ω ∧ b ω ≤ B) (hγ_bd : ∀ ω, 0 ≤ γ ω ∧ γ ω ≤ 1)
    (hu_bd : ∀ᵐ ω ∂μ, ‖u ω‖ ≤ M) :
    Integrable (fun ω ↦ c * b ω * γ ω ^ p * ‖u ω‖ ^ 2) μ := by
  refine integrable_of_meas_ae_norm_le hm (((hbm.const_mul c).mul (hγm.pow_const p)).mul
    ((continuous_norm.measurable.comp hum).pow_const 2)) (|c| * B * M ^ 2) ?_
  filter_upwards [hu_bd] with ω huω
  have ⟨hb0, hb1⟩ := hb_bd ω; have ⟨hγ0, hγ1⟩ := hγ_bd ω; have hB := hb0.trans hb1
  have hp := pow_le_one₀ (n := p) hγ0 hγ1; have h2 := pow_le_pow_left₀ (norm_nonneg _) huω 2
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_nonneg hb0,
    abs_of_nonneg (pow_nonneg hγ0 p), abs_of_nonneg (sq_nonneg ‖u ω‖)]
  exact (show |c| * b ω * γ ω ^ p * ‖u ω‖ ^ 2 ≤ |c| * B * 1 * M ^ 2 by gcongr).trans_eq (by ring)
private lemma innerSL_smul_vecDiv (c : ℝ) (u d v : EuclideanSpace ℝ (Fin n)) :
    innerSL ℝ (c • vecDiv u d) v = c * inner ℝ u (vecDiv v d) := by
  simp only [innerSL_apply_apply, inner_smul_left, starRingEnd_apply, star_trivial,
    PiLp.inner_apply, RCLike.inner_apply, vecDiv_apply, mul_sum]
  exact sum_congr rfl fun i _ ↦ by ring

section DescentHelpers
variable {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ} {D : Measure Ξ}
  {f : EuclideanSpace ℝ (Fin n) → ℝ} {L : ℝ}
  {sg : EuclideanSpace ℝ (Fin n) → Ξ → EuclideanSpace ℝ (Fin n)} {σ gHat : ℝ}
  {x₁ : EuclideanSpace ℝ (Fin n)} {ξ : ℕ → Ω → Ξ} {θ ε : ℝ} {αSeq : ℕ → ℝ} {τ : ℝ}
private abbrev GradMap (n : ℕ) (Ξ : Type*) :=
  EuclideanSpace ℝ (Fin n) → Ξ → EuclideanSpace ℝ (Fin n)
private abbrev vX (s : GradMap n Ξ) x₁ (ξ : ℕ → Ω → Ξ) θ ε a τ t ω :=
  optEMAVX s x₁ (fun j ↦ ξ j ω) θ ε a τ t
private abbrev vM (s : GradMap n Ξ) x₁ (ξ : ℕ → Ω → Ξ) θ ε a τ t ω :=
  optEMAVM s x₁ (fun j ↦ ξ j ω) θ ε a τ t
private abbrev vV (s : GradMap n Ξ) x₁ (ξ : ℕ → Ω → Ξ) θ ε a τ t ω :=
  optEMAVV s x₁ (fun j ↦ ξ j ω) θ ε a τ t
private abbrev vG (s : GradMap n Ξ) x₁ (ξ : ℕ → Ω → Ξ) θ ε a τ t ω :=
  optEMAVG s x₁ (fun j ↦ ξ j ω) θ ε a τ t
private abbrev vB (s : GradMap n Ξ) x₁ (ξ : ℕ → Ω → Ξ) θ ε a τ t ω :=
  optEMAVBeta s x₁ (fun j ↦ ξ j ω) θ ε a τ t
private abbrev vΓ (s : GradMap n Ξ) x₁ (ξ : ℕ → Ω → Ξ) θ ε a τ t ω :=
  optEMAVGamma s x₁ (fun j ↦ ξ j ω) θ ε a τ t
private abbrev vΘ f (s : GradMap n Ξ) x₁ (ξ : ℕ → Ω → Ξ) θ ε a τ t ω :=
  optEMAVTheta f s x₁ (fun j ↦ ξ j ω) θ ε a τ t
private abbrev vE (s : GradMap n Ξ) x₁ (ξ : ℕ → Ω → Ξ) L θ ε gH a τ t ω :=
  optEMAVE s x₁ (fun j ↦ ξ j ω) L θ ε gH a τ t
private abbrev vD f (s : GradMap n Ξ) x₁ (ξ : ℕ → Ω → Ξ) θ ε gH a τ t ω :=
  optEMAVD f s x₁ (fun j ↦ ξ j ω) θ ε gH a τ t
private abbrev emaS₁ f (s : GradMap n Ξ) x₁ (ξ : ℕ → Ω → Ξ) L θ ε gH a τ t ω :=
  ∑ j ∈ Icc 1 t, emaProd a j t * (vE s x₁ ξ L θ ε gH a τ j ω - vD f s x₁ ξ θ ε gH a τ j ω)
private abbrev emaS₂ (s : GradMap n Ξ) x₁ (ξ : ℕ → Ω → Ξ) θ ε gH a τ t ω :=
  (θ * gH ^ 2 / ε) * ∑ j ∈ Icc 2 t, emaProd a j t * (1 - a j) *
    (vΓ s x₁ ξ θ ε a τ (j - 2) ω - vΓ s x₁ ξ θ ε a τ (j - 1) ω)
omit [MeasurableSpace Ξ] [IsProbabilityMeasure μ] in
private lemma integrable_emaS
    (hΓ : ∀ a b : ℕ, Integrable (fun ω ↦ vΓ sg x₁ ξ θ ε αSeq τ a ω -
      vΓ sg x₁ ξ θ ε αSeq τ b ω) μ)
    (hE : ∀ j : ℕ, 1 ≤ j → Integrable (vE sg x₁ ξ L θ ε gHat αSeq τ j) μ)
    (hD : ∀ j : ℕ, 1 ≤ j → Integrable (vD f sg x₁ ξ θ ε gHat αSeq τ j) μ) (t : ℕ) :
    Integrable (emaS₁ f sg x₁ ξ L θ ε gHat αSeq τ t) μ ∧
      Integrable (emaS₂ sg x₁ ξ θ ε gHat αSeq τ t) μ :=
  ⟨integrable_finsetSum _ fun j hj ↦ (int_sub (hE j (mem_Icc.mp hj).1)
    (hD j (mem_Icc.mp hj).1)).const_mul _,
   (integrable_finsetSum _ fun _ _ ↦ (hΓ _ _).const_mul _).const_mul _⟩

section
variable (hf : Optimization.IsLipschitzGrad L f) (hσ : IsStochGradOracle f sg D σ)
  (hIID : IsAdaptedIIDNoise ξ ℱ μ D) (hθ : 0 < θ) (hε : 0 < ε)
  (hα : ∀ t : ℕ, 1 ≤ t → 0 < αSeq t ∧ αSeq t ≤ 1) (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1)
  (hBG : HasBoundedStochGrad
    (fun t ω ↦ optEMAVG sg x₁ (fun j ↦ ξ j ω) θ ε αSeq τ t) μ gHat)
include hf hσ hIID hθ hε hα hτ0 hτ1 hBG
omit hθ in
private lemma integrable_optEMAV_aux :
    (∀ s t, Integrable (fun ω ↦ vΓ sg x₁ ξ θ ε αSeq τ s ω * vΘ f sg x₁ ξ θ ε αSeq τ t ω) μ) ∧
      (∀ a b, Integrable (fun ω ↦ vΓ sg x₁ ξ θ ε αSeq τ a ω - vΓ sg x₁ ξ θ ε αSeq τ b ω) μ) ∧
      (∀ j : ℕ, 1 ≤ j → Integrable (vE sg x₁ ξ L θ ε gHat αSeq τ j) μ) ∧
      (∀ j : ℕ, 1 ≤ j → Integrable (vD f sg x₁ ξ θ ε gHat αSeq τ j) μ) ∧
      (∀ t : ℕ, Integrable (fun ω ↦
        vΓ sg x₁ ξ θ ε αSeq τ t ω ^ 2 * ‖vM sg x₁ ξ θ ε αSeq τ t ω‖ ^ 2) μ) := by
  have hgHat_pos := (hasBoundedStochGrad_iff.mp hBG).1
  have hm := fun s ↦ optEMAV_meas hσ x₁ hIID θ ε αSeq τ s
  have hγ_bd : ∀ s ω, 0 ≤ vΓ sg x₁ ξ θ ε αSeq τ s ω ∧ vΓ sg x₁ ξ θ ε αSeq τ s ω ≤ 1 :=
    fun s ω ↦ ⟨(optEMAVGamma_pos ..).le, optEMAVGamma_le_one ..⟩
  have hm_ae := fun s ↦ ae_norm_optEMAVM_le x₁ ξ θ ε αSeq τ
    (fun s hs ↦ ⟨(hα s hs).1.le, (hα s hs).2⟩) hBG s
  have hγp j : Measurable[ℱ j] (vΓ sg x₁ ξ θ ε αSeq τ (j - 1)) :=
    (hm (j - 1)).2.2.2.2.2.1.mono (ℱ.mono (Nat.sub_le j 1)) le_rfl
  have hγ_int s : Integrable (vΓ sg x₁ ξ θ ε αSeq τ s) μ := integrable_of_meas_ae_norm_le (ℱ.le s)
    (hm s).2.2.2.2.2.1 1 (ae_of_all _ fun ω ↦ by
      rw [Real.norm_of_nonneg (hγ_bd s ω).1]; exact (hγ_bd s ω).2)
  refine ⟨fun s t ↦ (integrable_gamma_inner_vecDiv (ℱ.le (max s t)) hε hgHat_pos.le (c := -θ)
      ((hm s).2.2.2.2.2.1.mono (ℱ.mono (le_max_left s t)) le_rfl)
      ((hf.continuous_gradient.measurable.comp (hm t).1).mono (ℱ.mono (le_max_right s t)) le_rfl)
      ((hm t).2.1.mono (ℱ.mono (le_max_right s t)) le_rfl)
      ((hm t).2.2.1.mono (ℱ.mono (le_max_right s t)) le_rfl) (hγ_bd s)
      (ae_norm_gradient_optEMAVX_le hσ x₁ hIID θ ε αSeq τ hBG t) (hm_ae t)).congr
      (ae_of_all _ fun ω ↦ by simp only [vΘ, vΓ, optEMAVTheta, Function.comp_apply]; ring),
    fun a b ↦ (hγ_int a).sub (hγ_int b), fun j hj ↦ ?_, fun j hj ↦ ?_, fun t ↦ ?_⟩
  · exact ((integrable_mul_gamma_pow_norm_sq (ℱ.le j) (θ ^ 2 * L / ε ^ 2) 1 gHat 2 (fun _ ↦ 1)
      measurable_const (hγp j) ((hm (j - 1)).2.1.mono (ℱ.mono (Nat.sub_le j 1)) le_rfl)
      (fun _ ↦ ⟨zero_le_one, le_rfl⟩) (hγ_bd (j - 1)) (hm_ae (j - 1))).add
      (integrable_mul_gamma_pow_norm_sq (ℱ.le j) (2 * θ * (ε + gHat) * gHat ^ 2 / ε ^ 4)
        (1 / αSeq j) gHat 1 (fun ω ↦ vB sg x₁ ξ θ ε αSeq τ j ω / αSeq j)
        ((hm j).2.2.2.2.1.div_const _) (hγp j) (hm j).2.1
        (fun _ ↦ ⟨div_nonneg (optEMAVBeta_pos _ _ _ _ _ _ hτ0 j).le (hα j hj).1.le,
          div_le_div_of_nonneg_right (optEMAVBeta_le_one _ _ _ _ _ _ hτ1 j) (hα j hj).1.le⟩)
        (hγ_bd (j - 1)) (hm_ae j))).congr
      (ae_of_all _ fun _ ↦ by simp [vE, optEMAVE_def, vB, vΓ])
  · exact (integrable_mul_gamma_pow_norm_sq (ℱ.le j) (θ / (2 * (ε + gHat)) * αSeq j) 1 gHat 1
      (fun _ ↦ 1) measurable_const (hγp j) (hf.continuous_gradient.measurable.comp (hm j).1)
      (fun _ ↦ ⟨zero_le_one, le_rfl⟩) (hγ_bd (j - 1))
      (ae_norm_gradient_optEMAVX_le hσ x₁ hIID θ ε αSeq τ hBG j)).congr
      (ae_of_all _ fun _ ↦ by simp [vD, optEMAVD_def, vΓ])
  · exact (integrable_mul_gamma_pow_norm_sq (ℱ.le t) 1 1 gHat 2 (fun _ ↦ 1) measurable_const
      (hm t).2.2.2.2.2.1 (hm t).2.1 (fun _ ↦ ⟨zero_le_one, le_rfl⟩) (hγ_bd t) (hm_ae t)).congr
      (ae_of_all _ fun _ ↦ by simp)
omit hτ0 hτ1 in
private lemma integrable_f_sub_optEMAVX (t : ℕ) : Integrable (fun ω ↦
    f (vX sg x₁ ξ θ ε αSeq τ (t + 1) ω) - f (vX sg x₁ ξ θ ε αSeq τ t ω)) μ := by
  have hgHat_pos := (hasBoundedStochGrad_iff.mp hBG).1
  have hm := optEMAV_meas hσ x₁ hIID θ ε αSeq τ t
  refine integrable_of_meas_ae_norm_le (ℱ.le t)
    ((hf.differentiable.continuous.measurable.comp hm.2.2.2.2.2.2).sub
      (hf.differentiable.continuous.measurable.comp hm.1))
    (gHat * (θ * gHat / ε) + (L / 2) * (θ * gHat / ε) ^ 2) ?_
  filter_upwards [ae_norm_gradient_optEMAVX_le hσ x₁ hIID θ ε αSeq τ hBG t,
    ae_norm_gradient_optEMAVX_le hσ x₁ hIID θ ε αSeq τ hBG (t + 1),
    ae_norm_optEMAVM_le x₁ ξ θ ε αSeq τ (fun s hs ↦ ⟨(hα s hs).1.le, (hα s hs).2⟩) hBG t]
    with ω hgt hgt1 hmt
  have hγ0 := (optEMAVGamma_pos sg x₁ (fun j ↦ ξ j ω) θ ε αSeq τ t).le
  have hγ1 := optEMAVGamma_le_one sg x₁ (fun j ↦ ξ j ω) θ ε αSeq τ t
  have hstep : ‖vX sg x₁ ξ θ ε αSeq τ (t + 1) ω - vX sg x₁ ξ θ ε αSeq τ t ω‖ ≤ θ * gHat / ε :=
    (norm_optEMAVX_succ_sub_le (sg := sg) (x₁ := x₁) (ξ := fun j ↦ ξ j ω)
      (αSeq := αSeq) (τ := τ) hθ hε t).trans ((by gcongr : θ * vΓ sg x₁ ξ θ ε αSeq τ t ω *
      (‖vM sg x₁ ξ θ ε αSeq τ t ω‖ / ε) ≤ θ * 1 * (gHat / ε)).trans_eq (by ring))
  have hL := hf.nonneg
  have hquad (a b : _) (ha : ‖gradient f a‖ ≤ gHat) (hab : ‖b - a‖ ≤ θ * gHat / ε) :
      f b - f a ≤ gHat * (θ * gHat / ε) + (L / 2) * (θ * gHat / ε) ^ 2 := by
    nlinarith [hf.apply_le_quadratic_upper a b, (real_inner_le_norm (gradient f a) (b - a)).trans
      (mul_le_mul ha hab (norm_nonneg _) hgHat_pos.le),
      show (L / 2) * ‖b - a‖ ^ 2 ≤ (L / 2) * (θ * gHat / ε) ^ 2 by gcongr]
  rw [Real.norm_eq_abs]; exact abs_le.mpr
    ⟨by linarith [hquad _ _ hgt1 (by simpa [norm_sub_rev] using hstep)],
      by linarith [hquad _ _ hgt hstep]⟩
omit hf hτ0 hτ1 in
private lemma ae_gamma_mul_theta_le_pred (k : ℕ) :
    (fun ω ↦ vΓ sg x₁ ξ θ ε αSeq τ k ω * vΘ f sg x₁ ξ θ ε αSeq τ k ω) ≤ᵐ[μ] fun ω ↦
      vΓ sg x₁ ξ θ ε αSeq τ (k - 1) ω * vΘ f sg x₁ ξ θ ε αSeq τ k ω +
        (θ * gHat ^ 2 / ε) * (vΓ sg x₁ ξ θ ε αSeq τ (k - 1) ω - vΓ sg x₁ ξ θ ε αSeq τ k ω) := by
  filter_upwards [ae_norm_gradient_optEMAVX_le hσ x₁ hIID θ ε αSeq τ hBG k,
    ae_norm_optEMAVM_le x₁ ξ θ ε αSeq τ (fun s hs ↦ ⟨(hα s hs).1.le, (hα s hs).2⟩) hBG k]
    with ω hgf hmω
  nlinarith [sub_nonneg.mpr (optEMAVGamma_antitone sg x₁ (fun j ↦ ξ j ω) θ ε αSeq τ
    (Nat.sub_le k 1)), (neg_le_abs _).trans (abs_optEMAVTheta_le hθ hε hgf hmω)]
private lemma integral_optEMAVGamma_mul_theta_step (k : ℕ) :
    ∫ ω, vΓ sg x₁ ξ θ ε αSeq τ k ω * vΘ f sg x₁ ξ θ ε αSeq τ (k + 1) ω ∂μ ≤
      (1 - αSeq (k + 1)) * ∫ ω, vΓ sg x₁ ξ θ ε αSeq τ k ω * vΘ f sg x₁ ξ θ ε αSeq τ k ω ∂μ +
        ∫ ω, (vE sg x₁ ξ L θ ε gHat αSeq τ (k + 1) ω -
          vD f sg x₁ ξ θ ε gHat αSeq τ (k + 1) ω) ∂μ := by
  have hint := integrable_optEMAV_aux hf hσ hIID hε hα hτ0 hτ1 hBG
  obtain ⟨hgHat_pos, hg_bdd⟩ := hasBoundedStochGrad_iff.mp hBG
  have hα' : ∀ s, 1 ≤ s → 0 ≤ αSeq s ∧ αSeq s ≤ 1 := fun s hs ↦ ⟨(hα s hs).1.le, (hα s hs).2⟩
  obtain ⟨ha0, ha1⟩ := hα (k + 1) (Nat.succ_pos k)
  let γ := vΓ sg x₁ ξ θ ε αSeq τ; let m := vM sg x₁ ξ θ ε αSeq τ; let v := vV sg x₁ ξ θ ε αSeq τ
  let g := vG sg x₁ ξ θ ε αSeq τ; let Θ := vΘ f sg x₁ ξ θ ε αSeq τ
  let grad s ω := gradient f (vX sg x₁ ξ θ ε αSeq τ s ω)
  let dVec s ω := scalarAddVec ε (vecSqrt (v s ω))
  let Γ₁ ω := inner ℝ (grad (k + 1) ω)
    (θ • (vecDiv (m (k + 1) ω) (dVec k ω) - vecDiv (m (k + 1) ω) (dVec (k + 1) ω)))
  let sm ω := θ * (1 - αSeq (k + 1)) * inner ℝ (grad k ω - grad (k + 1) ω)
    (vecDiv (m k ω) (dVec k ω))
  let unb ω := θ * αSeq (k + 1) * γ k ω * inner ℝ (grad (k + 1) ω) (vecDiv (g (k + 1) ω)
    (dVec k ω))
  let unbGrad ω := θ * αSeq (k + 1) * γ k ω * inner ℝ (grad (k + 1) ω)
    (vecDiv (grad (k + 1) ω) (dVec k ω))
  have hid (ω : Ω) : γ k ω * Θ (k + 1) ω =
      γ k ω * Γ₁ ω + (1 - αSeq (k + 1)) * (γ k ω * Θ k ω) + γ k ω * sm ω - unb ω := by
    dsimp only [γ, Θ, Γ₁, sm, unb, grad, m, v, g, dVec, vΓ, vΘ, vX, vM, vV, vG]
    rw [optEMAVTheta_eq_gamma1_add_gamma2 k]; ring
  have hm_k := optEMAV_meas hσ x₁ hIID θ ε αSeq τ k
  have hm_k1 := optEMAV_meas hσ x₁ hIID θ ε αSeq τ (k + 1)
  have hle := ℱ.mono (Nat.le_succ k); have hg11 := hg_bdd (k + 1) (Nat.succ_pos k)
  have hγ_bd : ∀ s ω, 0 ≤ γ s ω ∧ γ s ω ≤ 1 := fun s ω ↦
    ⟨(optEMAVGamma_pos ..).le, optEMAVGamma_le_one ..⟩
  have hg_k1 := ae_norm_gradient_optEMAVX_le hσ x₁ hIID θ ε αSeq τ hBG (k + 1)
  have hmk1 := ae_norm_optEMAVM_le x₁ ξ θ ε αSeq τ hα' hBG (k + 1)
  have hgrad_m : Measurable[ℱ k] (grad (k + 1)) :=
    hf.continuous_gradient.measurable.comp hm_k.2.2.2.2.2.2
  let int1 {c M : ℝ} {w v' : Ω → EuclideanSpace ℝ (Fin n)} (hwm : Measurable[ℱ (k + 1)] w)
      (hvm' : Measurable[ℱ (k + 1)] v') (hw : ∀ᵐ ω ∂μ, ‖w ω‖ ≤ M) :=
    integrable_gamma_inner_vecDiv (ℱ.le (k + 1)) hε hgHat_pos.le (c := c)
      (hm_k.2.2.2.2.2.1.mono hle le_rfl) (hgrad_m.mono hle le_rfl) hwm hvm' (hγ_bd k) hg_k1 hw
  have hΓ₁_int : Integrable (fun ω ↦ γ k ω * Γ₁ ω) μ :=
    ((int1 hm_k1.2.1 (hm_k.2.2.1.mono hle le_rfl) hmk1).sub (int1 hm_k1.2.1 hm_k1.2.2.1 hmk1)).congr
      (ae_of_all _ fun _ ↦ by
        simp only [Pi.sub_apply, Γ₁, dVec, inner_smul_right, inner_sub_right]; ring)
  have hsm_int : Integrable (fun ω ↦ γ k ω * sm ω) μ := (integrable_gamma_inner_vecDiv (ℱ.le k) hε
    (M₁ := 2 * gHat) (by positivity) (c := θ * (1 - αSeq (k + 1))) hm_k.2.2.2.2.2.1
    ((hf.continuous_gradient.measurable.comp hm_k.1).sub hgrad_m) hm_k.2.1 hm_k.2.2.1 (hγ_bd k)
    (hg_k1.mp ((ae_norm_gradient_optEMAVX_le hσ x₁ hIID θ ε αSeq τ hBG k).mono fun ω h1 h2 ↦
      (norm_sub_le _ _).trans ((add_le_add h1 h2).trans_eq (by ring))))
    (ae_norm_optEMAVM_le x₁ ξ θ ε αSeq τ hα' hBG k)).congr
    (ae_of_all _ fun _ ↦ by simp only [Pi.sub_apply, Function.comp_apply, sm, dVec]; ring)
  have hunb_int : Integrable unb μ := int1 hm_k1.2.2.2.1 (hm_k.2.2.1.mono hle le_rfl) hg11
  have hunbGrad_int : Integrable unbGrad μ := integrable_gamma_inner_vecDiv (ℱ.le k) hε
    hgHat_pos.le (c := θ * αSeq (k + 1)) hm_k.2.2.2.2.2.1 hgrad_m hgrad_m hm_k.2.2.1
    (hγ_bd k) hg_k1 hg_k1
  have hunb_eq : ∫ ω, unb ω ∂μ = ∫ ω, unbGrad ω ∂μ := by
    let u ω := (θ * αSeq (k + 1) * γ k ω) • vecDiv (grad (k + 1) ω) (dVec k ω)
    have hum : Measurable[ℱ k] u := (hm_k.2.2.2.2.2.1.const_mul _).smul (measurable_vecDiv.comp
      (hgrad_m.prodMk ((measurable_scalarAddVec ε).comp (measurable_vecSqrt.comp hm_k.2.2.1))))
    have hpull := MeasureTheory.condExp_bilin_of_stronglyMeasurable_left (innerSL ℝ)
      (m := ℱ k) (mΩ := mΩ) (μ := μ) hum.stronglyMeasurable
      (hunb_int.congr (ae_of_all _ fun ω ↦ (innerSL_smul_vecDiv ..).symm))
      (integrable_of_meas_ae_norm_le (ℱ.le (k + 1)) hm_k1.2.2.2.1 gHat hg11)
    obtain ⟨hαm, hβm, hγm⟩ := optEMAV_measurable_rules αSeq
    have hcond : μ[fun ω ↦ optEMAVG sg x₁ (fun j ↦ ξ j ω) θ ε αSeq τ (k + 1) | ℱ k] =ᵐ[μ]
        grad (k + 1) := by
      simpa only [optEMAVG_eq, grad, vX, optEMAVX_eq, Nat.succ_eq_add_one, Nat.add_sub_cancel]
        using condExp_optEMAG_ae_eq_gradient hσ x₁ hIID θ ε τ hαm hβm hγm
          (by simpa [optEMAVG_eq] using hBG) (Nat.succ_pos k)
    rw [show unb = fun ω ↦ innerSL ℝ (u ω) (g (k + 1) ω) from
        funext fun ω ↦ (innerSL_smul_vecDiv ..).symm,
      ← integral_condExp (m := ℱ k) (m₀ := mΩ) (μ := μ) (ℱ.le k)]
    refine integral_congr_ae ?_; filter_upwards [hpull, hcond] with ω hp hc
    rw [hp, hc]; exact innerSL_smul_vecDiv ..
  have h_ae : (fun ω ↦ γ k ω * Γ₁ ω + (1 - αSeq (k + 1)) * (γ k ω * Θ k ω) + γ k ω * sm ω -
      unbGrad ω) ≤ᵐ[μ] fun ω ↦ (1 - αSeq (k + 1)) * (γ k ω * Θ k ω) +
        (vE sg x₁ ξ L θ ε gHat αSeq τ (k + 1) ω - vD f sg x₁ ξ θ ε gHat αSeq τ (k + 1) ω) := by
    filter_upwards [ae_norm_optEMAVV_le x₁ ξ θ ε αSeq hτ0 hτ1 hBG k, hg11] with ω hvω hgω
    set hPrev := ε + Real.sqrt (vecSupNorm (v k ω))
    set qTerm := (θ * αSeq (k + 1) / (4 * hPrev)) * γ k ω * ‖grad (k + 1) ω‖ ^ 2
    have hγ0 := (hγ_bd k ω).1; have hh_le := add_sqrt_vecSupNorm_le (ε := ε) hgHat_pos.le hvω
    have h1 : γ k ω * Γ₁ ω ≤ qTerm + (2 * θ * (ε + gHat) * gHat ^ 2 / ε ^ 4) *
        (vB sg x₁ ξ θ ε αSeq τ (k + 1) ω / αSeq (k + 1)) * γ k ω * ‖m (k + 1) ω‖ ^ 2 :=
      (mul_le_mul_of_nonneg_left (optEMAVTheta_gamma1_le (gf := grad (k + 1) ω) (m := m (k + 1) ω)
        hθ hε ha0 (optEMAVBeta_pos sg x₁ _ θ ε αSeq hτ0 (k + 1)).le
        (optEMAVV_coord_nonneg sg x₁ _ θ ε αSeq hτ0 hτ1 k)
        (optEMAVV_coord_nonneg sg x₁ _ θ ε αSeq hτ0 hτ1 (k + 1))
        (by simp only [optEMAVV_eq, optEMAVBeta_eq, optEMAVG_eq, optEMAV_succ]; module)
        hvω hgω) hγ0).trans_eq (by dsimp [qTerm, m, v, vB, vV, vM]; ring)
    have h2 : γ k ω * sm ω ≤ (θ ^ 2 * L / ε ^ 2) * γ k ω ^ 2 * ‖m k ω‖ ^ 2 :=
      (optEMAV_smooth_term_le hf hθ hε (optEMAVGamma_pos ..) ha0.le ha1 (by
        rw [← neg_sub (vX sg x₁ ξ θ ε αSeq τ (k + 1) ω), optEMAVX_succ_sub, neg_smul,
          neg_neg])).trans_eq' (by dsimp [γ, sm, grad, m, v, dVec]; ring)
    have hunb_ge : 4 * qTerm ≤ unbGrad ω := (mul_le_mul_of_nonneg_left
      (inner_vecDiv_scalarAddVec_sqrt_ge hε (grad (k + 1) ω) (v k ω)) (by positivity)).trans_eq'
      (by dsimp [qTerm]; rw [div_mul_eq_div_div]; ring)
    have hcoef : θ / (2 * (ε + gHat)) ≤ 3 * θ / (4 * hPrev) :=
      (div_le_div_iff₀ (by positivity) (by positivity)).mpr (by nlinarith)
    have h3q : (θ / (2 * (ε + gHat))) * αSeq (k + 1) * γ k ω * ‖grad (k + 1) ω‖ ^ 2 ≤
        3 * qTerm := (show _ ≤ (3 * θ / (4 * hPrev)) * αSeq (k + 1) * γ k ω *
      ‖grad (k + 1) ω‖ ^ 2 by gcongr).trans_eq (by dsimp [qTerm]; ring)
    simp only [vE, vD, optEMAVE_def, optEMAVD_def, Nat.add_sub_cancel]
    dsimp only [γ, grad, vΓ, vX] at h3q ⊢; linarith
  have hΘ_int := (hint.1 k k).const_mul (1 - αSeq (k + 1))
  have hED_int := int_sub (hint.2.2.1 _ (Nat.succ_pos k)) (hint.2.2.2.1 _ (Nat.succ_pos k))
  have hLHS_int := int_add (int_add hΓ₁_int hΘ_int) hsm_int
  have hsplit : ∫ ω, γ k ω * Θ (k + 1) ω ∂μ = ∫ ω, (γ k ω * Γ₁ ω +
      (1 - αSeq (k + 1)) * (γ k ω * Θ k ω) + γ k ω * sm ω - unbGrad ω) ∂μ := by
    rw [integral_sub hLHS_int hunbGrad_int, ← hunb_eq, ← integral_sub hLHS_int hunb_int]
    exact integral_congr_ae (ae_of_all _ hid)
  exact hsplit.le.trans ((integral_mono_ae (int_sub hLHS_int hunbGrad_int)
    (int_add hΘ_int hED_int) h_ae).trans_eq (by rw [integral_add hΘ_int hED_int,
      integral_const_mul]))
private lemma integral_optEMAVGamma_mul_theta_unroll {t : ℕ} (ht : 1 ≤ t) :
    ∫ ω, vΓ sg x₁ ξ θ ε αSeq τ (t - 1) ω * vΘ f sg x₁ ξ θ ε αSeq τ t ω ∂μ ≤
      ∫ ω, (emaS₁ f sg x₁ ξ L θ ε gHat αSeq τ t ω + emaS₂ sg x₁ ξ θ ε gHat αSeq τ t ω) ∂μ := by
  have hint := integrable_optEMAV_aux hf hσ hIID hε hα hτ0 hτ1 hBG
  let γ := vΓ sg x₁ ξ θ ε αSeq τ; let Θ := vΘ f sg x₁ ξ θ ε αSeq τ
  let E := vE sg x₁ ξ L θ ε gHat αSeq τ; let D := vD f sg x₁ ξ θ ε gHat αSeq τ
  let S₁ := emaS₁ f sg x₁ ξ L θ ε gHat αSeq τ; let S₂ := emaS₂ sg x₁ ξ θ ε gHat αSeq τ
  induction t, ht using Nat.le_induction with
  | base =>
    simpa only [γ, Θ, vΘ, S₁, S₂, emaS₁, emaS₂, optEMAVTheta, optEMAVM_eq, optEMAM_zero,
      vecDiv_zero_left, inner_zero_right, mul_zero, integral_zero, add_zero, Nat.sub_self,
      Icc_self, sum_singleton, emaProd_self, one_mul, show Icc 2 1 = ∅ by decide, sum_empty,
      zero_add] using integral_optEMAVGamma_mul_theta_step hf hσ hIID hθ hε hα hτ0 hτ1 hBG 0
  | succ k hk ih =>
    have hsh_int : Integrable (fun ω ↦ (θ * gHat ^ 2 / ε) * (γ (k - 1) ω - γ k ω)) μ :=
      (hint.2.1 (k - 1) k).const_mul _
    have hshift : ∫ ω, γ k ω * Θ k ω ∂μ ≤
        ∫ ω, γ (k - 1) ω * Θ k ω ∂μ + (θ * gHat ^ 2 / ε) * ∫ ω, (γ (k - 1) ω - γ k ω) ∂μ :=
      (integral_mono_ae (hint.1 k k) (int_add (hint.1 (k - 1) k) hsh_int)
        (ae_gamma_mul_theta_le_pred hσ hIID hθ hε hα hBG k)).trans_eq
        (by rw [integral_add (hint.1 (k - 1) k) hsh_int,
          integral_const_mul (μ := μ) (θ * gHat ^ 2 / ε) (fun ω ↦ γ (k - 1) ω - γ k ω)])
    have hid_sum (ω : Ω) : (1 - αSeq (k + 1)) * (S₁ k ω + S₂ k ω + (θ * gHat ^ 2 / ε) *
        (γ (k - 1) ω - γ k ω)) + (E (k + 1) ω - D (k + 1) ω) = S₁ (k + 1) ω + S₂ (k + 1) ω := by
      simp only [S₁, S₂, emaS₁, emaS₂, sum_Icc_succ_top (by omega : 1 ≤ k + 1),
        sum_Icc_succ_top (by omega : 2 ≤ k + 1), emaProd_self, one_mul,
        show k + 1 - 2 = k - 1 by omega, Nat.add_sub_cancel]
      rw [mul_add, mul_add, mul_sum, mul_left_comm (1 - αSeq (k + 1)) (θ * gHat ^ 2 / ε), mul_sum,
        show ∑ j ∈ Icc 1 k, (1 - αSeq (k + 1)) * (emaProd αSeq j k * (E j ω - D j ω)) =
          ∑ j ∈ Icc 1 k, emaProd αSeq j (k + 1) * (E j ω - D j ω) from
          sum_congr rfl fun j hj ↦ by rw [← mul_assoc, ← emaProd_succ αSeq (mem_Icc.mp hj).2],
        show ∑ j ∈ Icc 2 k, (1 - αSeq (k + 1)) * (emaProd αSeq j k * (1 - αSeq j) *
            (γ (j - 2) ω - γ (j - 1) ω)) = ∑ j ∈ Icc 2 k, emaProd αSeq j (k + 1) *
            (1 - αSeq j) * (γ (j - 2) ω - γ (j - 1) ω) from sum_congr rfl fun j hj ↦ by
          rw [← mul_assoc, ← mul_assoc, ← emaProd_succ αSeq (mem_Icc.mp hj).2]]
      dsimp only [E, D]; ring
    have hED_int := int_sub (hint.2.2.1 _ (Nat.succ_pos k)) (hint.2.2.2.1 _ (Nat.succ_pos k))
    have ⟨hS₁_int, hS₂_int⟩ := integrable_emaS hint.2.1 hint.2.2.1 hint.2.2.2.1 k
    have hS_int := int_add hS₁_int hS₂_int
    refine ((integral_optEMAVGamma_mul_theta_step hf hσ hIID hθ hε hα hτ0 hτ1 hBG k).trans
      (add_le_add (mul_le_mul_of_nonneg_left (hshift.trans (add_le_add ih le_rfl))
        (sub_nonneg.mpr (hα (k + 1) (Nat.succ_pos k)).2)) le_rfl)).trans_eq ?_
    rw [← integral_const_mul (θ * gHat ^ 2 / ε), ← integral_add hS_int hsh_int,
      ← integral_const_mul (1 - αSeq (k + 1)),
      ← integral_add ((int_add hS_int hsh_int).const_mul _) hED_int]
    exact integral_congr_ae (ae_of_all μ hid_sum)
end
end DescentHelpers

/-- **Lemma `lemma:OptEMA:V:suff:dec` (One-Step Descent Inequality)**:
for `t ≥ 1`, under `IsLipschitzGrad L f`, `IsStochGradOracle`, `IsAdaptedIIDNoise`,
`HasBoundedStochGrad`, `0 < θ`, `0 < ε`, `0 ≤ τ ≤ 1`, and deterministic `αSeq ∈ (0, 1]`,
`𝔼[f(x_{t+1}) - f(x_t)] ≤ 𝔼[c₃ γ_t^2 ‖m_t‖^2 + ∑_{j=1}^t Π_{j,t}(E_j - D_j) + ...]`. -/
theorem integral_optEMAV_descent_ineq {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℕ mΩ} {D : Measure Ξ} {f : EuclideanSpace ℝ (Fin n) → ℝ} {L : ℝ}
    (hf : Optimization.IsLipschitzGrad L f)
    {stochGrad : EuclideanSpace ℝ (Fin n) → Ξ → EuclideanSpace ℝ (Fin n)} {σ gHat : ℝ}
    (hσ : IsStochGradOracle f stochGrad D σ) (x₁ : EuclideanSpace ℝ (Fin n)) {ξ : ℕ → Ω → Ξ}
    (hIID : IsAdaptedIIDNoise ξ ℱ μ D) {θ ε : ℝ} (hθ : 0 < θ) (hε : 0 < ε)
    (αSeq : ℕ → ℝ) (hα : ∀ t : ℕ, 1 ≤ t → 0 < αSeq t ∧ αSeq t ≤ 1)
    {τ : ℝ} (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1)
    (hBG : HasBoundedStochGrad
      (fun t ω ↦ optEMAVG stochGrad x₁ (fun j ↦ ξ j ω) θ ε αSeq τ t) μ gHat)
    {t : ℕ} (ht : 1 ≤ t) :
    ∫ ω, (f (optEMAVX stochGrad x₁ (fun j ↦ ξ j ω) θ ε αSeq τ (t + 1)) -
        f (optEMAVX stochGrad x₁ (fun j ↦ ξ j ω) θ ε αSeq τ t)) ∂μ ≤
      ∫ ω, ((L * θ ^ 2 / (2 * ε ^ 2)) *
          optEMAVGamma stochGrad x₁ (fun j ↦ ξ j ω) θ ε αSeq τ t ^ 2 *
          ‖optEMAVM stochGrad x₁ (fun j ↦ ξ j ω) θ ε αSeq τ t‖ ^ 2 +
        ∑ j ∈ Icc 1 t, emaProd αSeq j t *
          (optEMAVE stochGrad x₁ (fun i ↦ ξ i ω) L θ ε gHat αSeq τ j -
            optEMAVD f stochGrad x₁ (fun i ↦ ξ i ω) θ ε gHat αSeq τ j) +
        (θ * gHat ^ 2 / ε) *
          (optEMAVGamma stochGrad x₁ (fun j ↦ ξ j ω) θ ε αSeq τ (t - 1) -
            optEMAVGamma stochGrad x₁ (fun j ↦ ξ j ω) θ ε αSeq τ t) +
        (θ * gHat ^ 2 / ε) * ∑ j ∈ Icc 2 t, emaProd αSeq j t * (1 - αSeq j) *
          (optEMAVGamma stochGrad x₁ (fun i ↦ ξ i ω) θ ε αSeq τ (j - 2) -
            optEMAVGamma stochGrad x₁ (fun i ↦ ξ i ω) θ ε αSeq τ (j - 1))) ∂μ := by
  have hint := integrable_optEMAV_aux hf hσ hIID hε hα hτ0 hτ1 hBG
  let x := vX stochGrad x₁ ξ θ ε αSeq τ; let γ := vΓ stochGrad x₁ ξ θ ε αSeq τ
  let m := vM stochGrad x₁ ξ θ ε αSeq τ; let Θ := vΘ f stochGrad x₁ ξ θ ε αSeq τ
  let c₃m ω := (L * θ ^ 2 / (2 * ε ^ 2)) * γ t ω ^ 2 * ‖m t ω‖ ^ 2
  let c₀g ω := (θ * gHat ^ 2 / ε) * (γ (t - 1) ω - γ t ω)
  have h_ae : (fun ω ↦ f (x (t + 1) ω) - f (x t ω)) ≤ᵐ[μ]
      fun ω ↦ c₃m ω + γ (t - 1) ω * Θ t ω + c₀g ω := by
    filter_upwards [ae_gamma_mul_theta_le_pred hσ hIID hθ hε hα hBG t] with ω hshift
    have hL := hf.nonneg
    have hin : inner ℝ (gradient f (x t ω)) (x (t + 1) ω - x t ω) = γ t ω * Θ t ω := by
      rw [optEMAVX_succ_sub, inner_smul_right]; dsimp only [Θ, vΘ, m, γ, vΓ]
      rw [optEMAVTheta]; ring
    have hnorm_sq : (L / 2) * ‖x (t + 1) ω - x t ω‖ ^ 2 ≤ c₃m ω := (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) (norm_optEMAVX_succ_sub_le (sg := stochGrad) (x₁ := x₁)
        (ξ := fun j ↦ ξ j ω) (αSeq := αSeq) (τ := τ) hθ hε t) 2) (by positivity)).trans_eq
      (by dsimp [c₃m, γ, m]; ring)
    dsimp [γ, Θ, c₀g] at hshift ⊢; linarith [hf.apply_le_quadratic_upper (x t ω) (x (t + 1) ω)]
  have hm_int : Integrable c₃m μ := by
    simpa only [c₃m, γ, m, mul_assoc] using (hint.2.2.2.2 t).const_mul (L * θ ^ 2 / (2 * ε ^ 2))
  have hc₀g_int : Integrable c₀g μ := (hint.2.1 (t - 1) t).const_mul (θ * gHat ^ 2 / ε)
  have ⟨hS₁_int, hS₂_int⟩ := integrable_emaS hint.2.1 hint.2.2.1 hint.2.2.2.1 t
  have hS_int := int_add hS₁_int hS₂_int
  have hmono := integral_mono_ae (integrable_f_sub_optEMAVX hf hσ hIID hθ hε hα hBG t)
    (int_add (int_add hm_int (hint.1 (t - 1) t)) hc₀g_int) h_ae
  rw [integral_add (int_add hm_int (hint.1 (t - 1) t)) hc₀g_int,
    integral_add hm_int (hint.1 (t - 1) t)] at hmono
  refine (hmono.trans (add_le_add (add_le_add le_rfl
    (integral_optEMAVGamma_mul_theta_unroll hf hσ hIID hθ hε hα hτ0 hτ1 hBG ht)) le_rfl)).trans_eq
    ?_
  rw [← integral_add hm_int hS_int, ← integral_add (int_add hm_int hS_int) hc₀g_int]
  exact integral_congr_ae (ae_of_all μ fun ω ↦ by ring)
end DescentProof
end OneStepDescent
end Papers.arxiv_2603_09923
