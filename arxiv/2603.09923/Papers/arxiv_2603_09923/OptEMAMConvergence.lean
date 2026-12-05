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

public import Papers.arxiv_2603_09923.OptEMAMBridge

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import TauCeti.Probability.Moments.Variance

/-!
# Gradient Norm Accumulation and Convergence Rate of OptEMA-M

Formalization of the gradient norm accumulation bound and unified
noise-adaptive convergence rates for OptEMA-M in Ganzhao Yuan, *OptEMA:
Adaptive Exponential Moving Average for Stochastic Optimization with Zero-Noise Optimality*
(`arXiv:2603.09923`).

## Main declarations

* **`\label{lemma:M:sum:m}`**: `integral_sqrt_sum_Icc_norm_grad_optEMAMX_le`.
* **`\label{the:it:EMA:M}`**: `optEMAM_convergence_explicit`, `optEMAM_convergence_bigO`,
  `optEMAM_zero_noise_rate`, `optEMAM_random_output_convergence`.

## Source correspondence

* Section 4.1, Lemma `\label{lemma:M:sum:m}`, and Theorem
  `\label{the:it:EMA:M}`.
* Appendices `\label{app:lemma:M:sum:m}` and `\label{app:the:it:EMA:M}`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Finset MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace

namespace Papers.arxiv_2603_09923

/-! ### Private measure-theoretic and analytic helpers -/

section PrivateHelpers

private lemma integrable_of_meas_ae_norm_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {m : MeasurableSpace Ω} (hm : m ≤ mΩ)
    {φ : Ω → ℝ} (hφ : Measurable[m] φ) (C : ℝ) (hC : ∀ᵐ ω ∂μ, ‖φ ω‖ ≤ C) :
    Integrable φ μ :=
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
  rw [ae_all_iff]
  exact fun i ↦ if hi : 1 ≤ i ∧ i ≤ T then
    ((hasBoundedStochGrad_iff.mp hBG).2 i hi.1).mono fun _ h _ _ ↦ h
  else ae_of_all _ fun _ hi1 hiT ↦ (hi ⟨hi1, hiT⟩).elim

private lemma ae_forall_le_norm_optEMAMS_le {n : ℕ} {Ω Ξ : Type*} {mΩ : MeasurableSpace Ω}
    [MeasurableSpace Ξ] {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ}
    {D : Measure Ξ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {sg : EuclideanSpace ℝ (Fin n) → Ξ → EuclideanSpace ℝ (Fin n)} {σ gHat : ℝ}
    (hσ : IsStochGradOracle f sg D σ) (x₁ : EuclideanSpace ℝ (Fin n)) {ξ : ℕ → Ω → Ξ}
    (hIID : IsAdaptedIIDNoise ξ ℱ μ D) (θ ε βFix : ℝ) {τ : ℝ} (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1)
    (hBG : HasBoundedStochGrad
      (fun t ω ↦ optEMAMG sg x₁ (fun j ↦ ξ j ω) θ ε βFix τ t) μ gHat) (T : ℕ) :
    ∀ᵐ ω ∂μ, ∀ t ≤ T, ‖optEMAMS f sg x₁ (fun j ↦ ξ j ω) θ ε βFix τ t‖ ≤ 2 * gHat := by
  rw [ae_all_iff]
  exact fun t ↦ if ht : t ≤ T then
    (ae_norm_optEMAMS_le hσ x₁ hIID θ ε βFix hτ0 hτ1 hBG t).mono fun _ h _ ↦ h
  else ae_of_all _ fun _ ht' ↦ (ht ht').elim

private lemma ae_forall_le_norm_optEMAMM_le {n : ℕ} {Ω Ξ : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} {sg : EuclideanSpace ℝ (Fin n) → Ξ → EuclideanSpace ℝ (Fin n)} {gHat : ℝ}
    (x₁ : EuclideanSpace ℝ (Fin n)) (ξ : ℕ → Ω → Ξ) (θ ε βFix : ℝ) {τ : ℝ} (hτ0 : 0 ≤ τ)
    (hτ1 : τ ≤ 1) (hBG : HasBoundedStochGrad
      (fun t ω ↦ optEMAMG sg x₁ (fun j ↦ ξ j ω) θ ε βFix τ t) μ gHat) (T : ℕ) :
    ∀ᵐ ω ∂μ, ∀ t ≤ T, ‖optEMAMM sg x₁ (fun j ↦ ξ j ω) θ ε βFix τ t‖ ≤ gHat := by
  rw [ae_all_iff]
  exact fun t ↦ if ht : t ≤ T then
    (ae_norm_optEMAMM_le x₁ ξ θ ε βFix hτ0 hτ1 hBG t).mono fun _ h _ ↦ h
  else ae_of_all _ fun _ ht' ↦ (ht ht').elim

private lemma ae_forall_Icc_norm_grad_optEMAMX_le {n : ℕ} {Ω Ξ : Type*} {mΩ : MeasurableSpace Ω}
    [MeasurableSpace Ξ] {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ}
    {D : Measure Ξ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {sg : EuclideanSpace ℝ (Fin n) → Ξ → EuclideanSpace ℝ (Fin n)} {σ gHat : ℝ}
    (hσ : IsStochGradOracle f sg D σ) (x₁ : EuclideanSpace ℝ (Fin n)) {ξ : ℕ → Ω → Ξ}
    (hIID : IsAdaptedIIDNoise ξ ℱ μ D) (θ ε βFix τ : ℝ) (hBG : HasBoundedStochGrad
      (fun t ω ↦ optEMAMG sg x₁ (fun j ↦ ξ j ω) θ ε βFix τ t) μ gHat) (T : ℕ) :
    ∀ᵐ ω ∂μ, ∀ t ∈ Icc 1 T,
      ‖gradient f (optEMAMX sg x₁ (fun j ↦ ξ j ω) θ ε βFix τ t)‖ ≤ gHat := by
  rw [ae_all_iff]
  exact fun t ↦ if ht : t ∈ Icc 1 T then
    (ae_norm_gradient_optEMAMX_le hσ x₁ hIID θ ε βFix τ hBG t).mono fun _ h _ ↦ h
  else ae_of_all _ fun _ h ↦ (ht h).elim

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
      (fun j ↦ ξ j ω) θ ε βFix τ t -
        gradient f (optEMAMX sg x₁ (fun j ↦ ξ j ω) θ ε βFix τ t) :=
    funext fun _ ↦ optEMAMS_def ..
  rw [hfun]
  exact h.2.1.sub (hf.continuous_gradient.measurable.comp h.1)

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

private lemma integral_sqrt_mul_sqrt_le {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    {u v : Ω → ℝ} (hu_nn : ∀ᵐ ω ∂μ, 0 ≤ u ω) (hv_nn : ∀ᵐ ω ∂μ, 0 ≤ v ω)
    (hu : Integrable u μ) (hv : Integrable v μ) :
    ∫ ω, Real.sqrt (u ω) * Real.sqrt (v ω) ∂μ ≤
      Real.sqrt (∫ ω, u ω ∂μ) * Real.sqrt (∫ ω, v ω ∂μ) := by
  set A : ℝ := ∫ ω, u ω ∂μ
  set B : ℝ := ∫ ω, v ω ∂μ
  have hA : 0 ≤ A := integral_nonneg_of_ae hu_nn
  have hB : 0 ≤ B := integral_nonneg_of_ae hv_nn
  have huv_int : Integrable (fun ω ↦ Real.sqrt (u ω) * Real.sqrt (v ω)) μ := by
    refine ((hu.const_mul (1 / 2)).add (hv.const_mul (1 / 2))).mono'
      ((Real.continuous_sqrt.comp_aestronglyMeasurable hu.aestronglyMeasurable).mul
        (Real.continuous_sqrt.comp_aestronglyMeasurable hv.aestronglyMeasurable)) ?_
    filter_upwards [hu_nn, hv_nn] with ω huω hvω
    rw [Real.norm_of_nonneg (by positivity)]
    change Real.sqrt (u ω) * Real.sqrt (v ω) ≤ (1 / 2) * u ω + (1 / 2) * v ω
    nlinarith [Real.sq_sqrt huω, Real.sq_sqrt hvω, sq_nonneg (Real.sqrt (u ω) - Real.sqrt (v ω))]
  rcases eq_or_lt_of_le hA with hA0 | hApos
  · have h0 : (fun ω ↦ Real.sqrt (u ω) * Real.sqrt (v ω)) =ᵐ[μ] fun _ ↦ 0 :=
      ((integral_eq_zero_iff_of_nonneg_ae hu_nn hu).1 hA0.symm).mono fun ω hω ↦ by simp [hω]
    exact (integral_congr_ae h0).trans_le (by simp only [integral_zero]; positivity)
  rcases eq_or_lt_of_le hB with hB0 | hBpos
  · have h0 : (fun ω ↦ Real.sqrt (u ω) * Real.sqrt (v ω)) =ᵐ[μ] fun _ ↦ 0 :=
      ((integral_eq_zero_iff_of_nonneg_ae hv_nn hv).1 hB0.symm).mono fun ω hω ↦ by simp [hω]
    exact (integral_congr_ae h0).trans_le (by simp only [integral_zero]; positivity)
  set t : ℝ := Real.sqrt B / Real.sqrt A
  have ht : 0 < t := div_pos (Real.sqrt_pos.mpr hBpos) (Real.sqrt_pos.mpr hApos)
  have hpt : (fun ω ↦ Real.sqrt (u ω) * Real.sqrt (v ω)) ≤ᵐ[μ]
      fun ω ↦ (t / 2) * u ω + (1 / (2 * t)) * v ω := by
    filter_upwards [hu_nn, hv_nn] with ω huω hvω
    have h1 : t * (Real.sqrt (u ω) * Real.sqrt (v ω)) ≤ (t ^ 2 / 2) * u ω + (1 / 2) * v ω := by
      nlinarith [Real.sq_sqrt huω, Real.sq_sqrt hvω,
        sq_nonneg (t * Real.sqrt (u ω) - Real.sqrt (v ω))]
    have h2 : Real.sqrt (u ω) * Real.sqrt (v ω) ≤ ((t ^ 2 / 2) * u ω + (1 / 2) * v ω) / t :=
      (le_div_iff₀ ht).mpr (by linarith)
    exact h2.trans_eq (by field_simp [ht.ne'])
  have hint : Integrable (fun ω ↦ (t / 2) * u ω + (1 / (2 * t)) * v ω) μ :=
    (hu.const_mul _).add (hv.const_mul _)
  have hmono : ∫ ω, Real.sqrt (u ω) * Real.sqrt (v ω) ∂μ ≤
      (t / 2) * A + (1 / (2 * t)) * B := by
    refine (integral_mono_ae huv_int hint hpt).trans_eq ?_
    rw [integral_add (hu.const_mul _) (hv.const_mul _), integral_const_mul,
      integral_const_mul]
  refine hmono.trans_eq ?_
  have hsA := Real.sq_sqrt hA
  have hsB := Real.sq_sqrt hB
  dsimp [t]
  field_simp [(Real.sqrt_pos.mpr hApos).ne', (Real.sqrt_pos.mpr hBpos).ne']
  nlinarith [hsA, hsB]

end PrivateHelpers

/-! ### Gradient norm accumulation bound (`lemma:M:sum:m`) -/

section GradientNormAccumulation

variable {n : ℕ} {Ω Ξ : Type*}

/-- **Lemma `lemma:M:sum:m` (Gradient Norm Accumulation Bound)**:
for all `T : ℕ`, `E[√(∑ t ∈ Icc 1 T, ‖∇f(x_t)‖^2)] ≤ C_z * √Z_T * log(e + T)`,
where `Z_T := E[√(1 + G_T)]`. -/
theorem integral_sqrt_sum_Icc_norm_grad_optEMAMX_le {mΩ : MeasurableSpace Ω} [MeasurableSpace Ξ]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ} {D : Measure Ξ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {L : ℝ} (hf : Optimization.IsLipschitzGrad L f)
    {fStar : ℝ} (hfF : IsLowerBounded f fStar)
    {sg : EuclideanSpace ℝ (Fin n) → Ξ → EuclideanSpace ℝ (Fin n)} {σ gHat : ℝ}
    (hσ : IsStochGradOracle f sg D σ) (x₁ : EuclideanSpace ℝ (Fin n)) {ξ : ℕ → Ω → Ξ}
    (hIID : IsAdaptedIIDNoise ξ ℱ μ D) {θ ε βFix τ : ℝ} (hθ : 0 < θ) (hε0 : 0 < ε)
    (hε1 : ε ≤ 1) (hβ0 : 0 ≤ βFix) (hβ1 : βFix ≤ 1) (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1)
    (hBG : HasBoundedStochGrad
      (fun t ω ↦ optEMAMG sg x₁ (fun j ↦ ξ j ω) θ ε βFix τ t) μ gHat) (T : ℕ) :
    ∫ ω, Real.sqrt (∑ t ∈ Finset.Icc 1 T,
        ‖gradient f (optEMAMX sg x₁ (fun j ↦ ξ j ω) θ ε βFix τ t)‖ ^ 2) ∂μ ≤
      optEMAMCz (f x₁) fStar L θ ε τ gHat *
        Real.sqrt (∫ ω, Real.sqrt (1 +
          optEMAMGradEnergy sg x₁ (fun j ↦ ξ j ω) θ ε βFix τ T) ∂μ) *
        Real.log (Real.exp 1 + (T : ℝ)) := by
  have hsg := (isStochGradOracle_iff.mp hσ).2.1
  have hξ := (isAdaptedIIDNoise_iff.mp hIID).1
  have hgHat := (hasBoundedStochGrad_iff.mp hBG).1
  let A ω := ∑ t ∈ Icc 1 T, ‖gradient f (optEMAMX sg x₁ (fun j ↦ ξ j ω) θ ε βFix τ t)‖ ^ 2
  let S ω := ∑ t ∈ Icc 1 T, ‖optEMAMS f sg x₁ (fun j ↦ ξ j ω) θ ε βFix τ t‖ ^ 2
  let M ω := optEMAMMNormSum sg x₁ (fun j ↦ ξ j ω) θ ε βFix τ T
  let G ω := optEMAMGradEnergy sg x₁ (fun j ↦ ξ j ω) θ ε βFix τ T
  let α s ω := optEMAMAlpha sg x₁ (fun j ↦ ξ j ω) θ ε βFix τ s
  let invα ω := (α T ω)⁻¹
  let W_S ω := ∑ t ∈ Icc 1 T, α t ω * ‖optEMAMS f sg x₁ (fun j ↦ ξ j ω) θ ε βFix τ t‖ ^ 2
  let W_M ω := α T ω * M ω
  have hA_meas : Measurable[ℱ T] A := Finset.measurable_sum _ fun t ht ↦
    (continuous_norm.measurable.comp (hf.continuous_gradient.measurable.comp
      ((optEMAM_measurable_all hsg x₁ hξ θ ε βFix τ t).1.mono (ℱ.mono (mem_Icc.mp ht).2)
        le_rfl))).pow_const 2
  have hS_meas : Measurable[ℱ T] S := Finset.measurable_sum _ fun t ht ↦
    ((continuous_norm.measurable.comp (measurable_optEMAMS hf hsg x₁ hξ θ ε βFix τ t)).mono
      (ℱ.mono (mem_Icc.mp ht).2) le_rfl).pow_const 2
  have hM_meas : Measurable[ℱ T] M :=
    (optEMAM_measurable_all hsg x₁ hξ θ ε βFix τ T).2.2.2.2.2.1
  have hG_meas : Measurable[ℱ T] G :=
    (optEMAM_measurable_all hsg x₁ hξ θ ε βFix τ T).2.2.2.2.1
  have hαT_meas : Measurable[ℱ T] (α T) :=
    (optEMAM_measurable_all hsg x₁ hξ θ ε βFix τ T).2.2.2.2.2.2.1
  have hWS_meas : Measurable[ℱ T] W_S := Finset.measurable_sum _ fun t ht ↦
    ((optEMAM_measurable_all hsg x₁ hξ θ ε βFix τ t).2.2.2.2.2.2.1.mono
      (ℱ.mono (mem_Icc.mp ht).2) le_rfl).mul
      (((continuous_norm.measurable.comp (measurable_optEMAMS hf hsg x₁ hξ θ ε βFix τ t)).mono
        (ℱ.mono (mem_Icc.mp ht).2) le_rfl).pow_const 2)
  have hWM_meas : Measurable[ℱ T] W_M := hαT_meas.mul hM_meas
  have hG_ae_bd : ∀ᵐ ω ∂μ, G ω ≤ (T : ℝ) * gHat ^ 2 := by
    filter_upwards [ae_forall_Icc_norm_optEMAMG_le x₁ ξ θ ε βFix τ hBG T] with ω hgω
    dsimp only [G]
    rw [optEMAMGradEnergy_eq_sum]
    have hsum : ∑ i ∈ Icc 1 T, ‖optEMAMG sg x₁ (fun j ↦ ξ j ω) θ ε βFix τ i‖ ^ 2 ≤
        ∑ _i ∈ Icc 1 T, gHat ^ 2 :=
      sum_le_sum fun i hi ↦
        pow_le_pow_left₀ (norm_nonneg _) (hgω i (mem_Icc.mp hi).1 (mem_Icc.mp hi).2) 2
    exact hsum.trans_eq (by simp [Nat.card_Icc, nsmul_eq_mul])
  have hinvα_ae : ∀ᵐ ω ∂μ, invα ω ≤ Real.sqrt (1 + G ω) := by
    refine ae_of_all _ fun ω ↦ ?_
    have h1 := inv_correctedRho_le_sqrt_one_add_gradEnergy hτ0
      (optEMAMG sg x₁ (fun j ↦ ξ j ω) θ ε βFix τ) T
    rw [← optEMAMAlpha_eq_correctedRho, ← optEMAMGradEnergy_eq_gradEnergy, one_div] at h1
    exact h1
  have hinvα_int : Integrable invα μ := by
    refine integrable_of_meas_ae_norm_le (ℱ.le T) hαT_meas.inv
      (Real.sqrt (1 + (T : ℝ) * gHat ^ 2)) ?_
    filter_upwards [hinvα_ae, hG_ae_bd] with ω h1 h2
    have hnn : 0 ≤ invα ω := inv_nonneg.mpr
      (optEMAMAlpha_pos hτ0 sg x₁ (fun j ↦ ξ j ω) θ ε βFix T).le
    rw [Real.norm_of_nonneg hnn]
    exact h1.trans (Real.sqrt_le_sqrt (by linarith))
  have hsqrtG_int : Integrable (fun ω ↦ Real.sqrt (1 + G ω)) μ :=
    integrable_of_meas_ae_norm_le (ℱ.le T) (Real.continuous_sqrt.measurable.comp
      (measurable_const.add hG_meas)) (Real.sqrt (1 + (T : ℝ) * gHat ^ 2))
      (hG_ae_bd.mono fun ω hω ↦ by
        rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
        exact Real.sqrt_le_sqrt (by linarith))
  have hEZ : ∫ ω, invα ω ∂μ ≤ ∫ ω, Real.sqrt (1 + G ω) ∂μ :=
    integral_mono_ae hinvα_int hsqrtG_int hinvα_ae
  have hWS_int : Integrable W_S μ := by
    refine integrable_of_meas_ae_norm_le (ℱ.le T) hWS_meas ((T : ℝ) * (2 * gHat) ^ 2) ?_
    filter_upwards [ae_forall_le_norm_optEMAMS_le hσ x₁ hIID θ ε βFix hτ0 hτ1 hBG T] with ω hsω
    have hnn : 0 ≤ W_S ω := sum_nonneg fun t _ ↦
      mul_nonneg (optEMAMAlpha_pos hτ0 sg x₁ (fun j ↦ ξ j ω) θ ε βFix t).le (sq_nonneg _)
    rw [Real.norm_of_nonneg hnn]
    have hsum : W_S ω ≤ ∑ _t ∈ Icc 1 T, (2 * gHat) ^ 2 :=
      sum_le_sum fun t ht ↦
        (mul_le_mul (optEMAMAlpha_le_one hτ1 sg x₁ (fun j ↦ ξ j ω) θ ε βFix t)
          (pow_le_pow_left₀ (norm_nonneg _) (hsω t (mem_Icc.mp ht).2) 2)
          (sq_nonneg _) zero_le_one).trans_eq (one_mul _)
    exact hsum.trans_eq (by simp [Nat.card_Icc, nsmul_eq_mul])
  have hWM_int : Integrable W_M μ := by
    refine integrable_of_meas_ae_norm_le (ℱ.le T) hWM_meas ((T : ℝ) * gHat ^ 2) ?_
    filter_upwards [ae_forall_le_norm_optEMAMM_le x₁ ξ θ ε βFix hτ0 hτ1 hBG T] with ω hmω
    have hα0 := (optEMAMAlpha_pos hτ0 sg x₁ (fun j ↦ ξ j ω) θ ε βFix T).le
    have hα1 := optEMAMAlpha_le_one hτ1 sg x₁ (fun j ↦ ξ j ω) θ ε βFix T
    have hMnn := optEMAMMNormSum_nonneg sg x₁ (fun j ↦ ξ j ω) θ ε βFix τ T
    rw [Real.norm_of_nonneg (mul_nonneg hα0 hMnn)]
    have hMle : M ω ≤ (T : ℝ) * gHat ^ 2 := by
      dsimp only [M]
      rw [optEMAMMNormSum_eq, optEMAMNormSum_eq_sum]
      simp_rw [← optEMAMM_eq]
      have hsum : ∑ t ∈ Icc 1 T, ‖optEMAMM sg x₁ (fun j ↦ ξ j ω) θ ε βFix τ t‖ ^ 2 ≤
          ∑ _t ∈ Icc 1 T, gHat ^ 2 :=
        sum_le_sum fun t ht ↦ pow_le_pow_left₀ (norm_nonneg _) (hmω t (mem_Icc.mp ht).2) 2
      exact hsum.trans_eq (by simp [Nat.card_Icc, nsmul_eq_mul])
    exact (mul_le_of_le_one_left hMnn hα1).trans hMle
  have hsqrtS_int : Integrable (fun ω ↦ Real.sqrt (S ω)) μ := by
    refine integrable_of_meas_ae_norm_le (ℱ.le T) (Real.continuous_sqrt.measurable.comp hS_meas)
      (Real.sqrt ((T : ℝ) * (2 * gHat) ^ 2)) ?_
    filter_upwards [ae_forall_le_norm_optEMAMS_le hσ x₁ hIID θ ε βFix hτ0 hτ1 hBG T] with ω hsω
    rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    have hsum : S ω ≤ (T : ℝ) * (2 * gHat) ^ 2 :=
      (sum_le_sum fun t ht ↦
        pow_le_pow_left₀ (norm_nonneg _) (hsω t (mem_Icc.mp ht).2) 2).trans_eq
        (by simp [Nat.card_Icc, nsmul_eq_mul])
    exact Real.sqrt_le_sqrt hsum
  have hsqrtM_int : Integrable (fun ω ↦ Real.sqrt (M ω)) μ := by
    refine integrable_of_meas_ae_norm_le (ℱ.le T) (Real.continuous_sqrt.measurable.comp hM_meas)
      (Real.sqrt ((T : ℝ) * gHat ^ 2)) ?_
    filter_upwards [ae_forall_le_norm_optEMAMM_le x₁ ξ θ ε βFix hτ0 hτ1 hBG T] with ω hmω
    rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    apply Real.sqrt_le_sqrt
    dsimp only [M]
    rw [optEMAMMNormSum_eq, optEMAMNormSum_eq_sum]
    simp_rw [← optEMAMM_eq]
    have hsum : ∑ t ∈ Icc 1 T, ‖optEMAMM sg x₁ (fun j ↦ ξ j ω) θ ε βFix τ t‖ ^ 2 ≤
        ∑ _t ∈ Icc 1 T, gHat ^ 2 :=
      sum_le_sum fun t ht ↦ pow_le_pow_left₀ (norm_nonneg _) (hmω t (mem_Icc.mp ht).2) 2
    exact hsum.trans_eq (by simp [Nat.card_Icc, nsmul_eq_mul])
  have hsqrtA_int : Integrable (fun ω ↦ Real.sqrt (A ω)) μ := by
    refine integrable_of_meas_ae_norm_le (ℱ.le T) (Real.continuous_sqrt.measurable.comp hA_meas)
      (Real.sqrt ((T : ℝ) * gHat ^ 2)) ?_
    filter_upwards [ae_forall_Icc_norm_grad_optEMAMX_le hσ x₁ hIID θ ε βFix τ hBG T] with ω hgfω
    rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    have hsum : A ω ≤ (T : ℝ) * gHat ^ 2 :=
      (sum_le_sum fun t ht ↦ pow_le_pow_left₀ (norm_nonneg _) (hgfω t ht) 2).trans_eq
        (by simp [Nat.card_Icc, nsmul_eq_mul])
    exact Real.sqrt_le_sqrt hsum
  have hprod_int (u : Ω → ℝ) (hu_meas : Measurable[ℱ T] u) (hu_nn : ∀ ω, 0 ≤ u ω)
      (hu_int : Integrable u μ) : Integrable (fun ω ↦ Real.sqrt (invα ω) * Real.sqrt (u ω)) μ := by
    refine ((hinvα_int.add hu_int).div_const 2).mono'
      (((Real.continuous_sqrt.measurable.comp hαT_meas.inv).mul
        (Real.continuous_sqrt.measurable.comp hu_meas)).mono (ℱ.le T)
        le_rfl).aestronglyMeasurable (ae_of_all _ fun ω ↦ ?_)
    have hinv_nn : 0 ≤ invα ω := inv_nonneg.mpr
      (optEMAMAlpha_pos hτ0 sg x₁ (fun j ↦ ξ j ω) θ ε βFix T).le
    change ‖Real.sqrt (invα ω) * Real.sqrt (u ω)‖ ≤ (invα ω + u ω) / 2
    rw [Real.norm_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))]
    nlinarith [sq_nonneg (Real.sqrt (invα ω) - Real.sqrt (u ω)),
      Real.sq_sqrt hinv_nn, Real.sq_sqrt (hu_nn ω)]
  have hinvα_nn : ∀ᵐ ω ∂μ, 0 ≤ invα ω := ae_of_all _ fun ω ↦
    inv_nonneg.mpr (optEMAMAlpha_pos hτ0 sg x₁ (fun j ↦ ξ j ω) θ ε βFix T).le
  have hWS_nn : ∀ ω, 0 ≤ W_S ω := fun ω ↦ sum_nonneg fun t _ ↦
    mul_nonneg (optEMAMAlpha_pos hτ0 sg x₁ (fun j ↦ ξ j ω) θ ε βFix t).le (sq_nonneg _)
  have hWM_nn : ∀ ω, 0 ≤ W_M ω := fun ω ↦ mul_nonneg
    (optEMAMAlpha_pos hτ0 sg x₁ (fun j ↦ ξ j ω) θ ε βFix T).le (optEMAMMNormSum_nonneg ..)
  have hES : ∫ ω, Real.sqrt (S ω) ∂μ ≤
      Real.sqrt (optEMAMCc L θ ε τ gHat) *
        Real.sqrt (∫ ω, Real.sqrt (1 + G ω) ∂μ) * Real.log (Real.exp 1 + (T : ℝ)) := by
    have hpt : ∀ ω, Real.sqrt (S ω) ≤ Real.sqrt (invα ω) * Real.sqrt (W_S ω) := fun ω ↦ by
      have hαT := optEMAMAlpha_pos hτ0 sg x₁ (fun j ↦ ξ j ω) θ ε βFix T
      have hS_le : S ω ≤ invα ω * W_S ω := by
        dsimp only [S, W_S, invα]
        rw [mul_sum]
        refine sum_le_sum fun t ht ↦ ?_
        have h1 : ‖optEMAMS f sg x₁ (fun j ↦ ξ j ω) θ ε βFix τ t‖ ^ 2 =
            (α T ω)⁻¹ * (α T ω * ‖optEMAMS f sg x₁ (fun j ↦ ξ j ω) θ ε βFix τ t‖ ^ 2) := by
          dsimp only [α]
          field_simp [hαT.ne']
        nth_rw 1 [h1]
        have hanti : α T ω ≤ α t ω :=
          optEMAMAlpha_antitone hτ0 hτ1 sg x₁ (fun j ↦ ξ j ω) θ ε βFix (mem_Icc.mp ht).2
        have hmul := mul_le_mul_of_nonneg_right hanti
          (sq_nonneg ‖optEMAMS f sg x₁ (fun j ↦ ξ j ω) θ ε βFix τ t‖)
        exact (mul_le_mul_of_nonneg_left hmul (inv_nonneg.mpr hαT.le)).trans_eq (by ring)
      exact (Real.sqrt_le_sqrt hS_le).trans_eq (Real.sqrt_mul
        (inv_nonneg.mpr hαT.le) _)
    have hCS := integral_sqrt_mul_sqrt_le hinvα_nn (ae_of_all _ hWS_nn) hinvα_int hWS_int
    have hWS_bd := integral_sum_Icc_optEMAMAlpha_mul_s_sq_le hf hσ x₁ hIID hθ hε0 hβ0 hβ1 hτ0 hτ1
      hBG T
    have hZ_nn : 0 ≤ ∫ ω, Real.sqrt (1 + G ω) ∂μ := integral_nonneg fun _ ↦ Real.sqrt_nonneg _
    have hCc := optEMAMCc_nonneg L θ ε τ hgHat.le
    have hlog := one_le_log_exp_add (Nat.cast_nonneg T)
    have hrt_log : Real.sqrt (Real.log (Real.exp 1 + (T : ℝ))) ≤ Real.log (Real.exp 1 + (T : ℝ)) :=
      Real.sqrt_le_iff.mpr ⟨by linarith [hlog.1], hlog.2⟩
    calc ∫ ω, Real.sqrt (S ω) ∂μ
        ≤ ∫ ω, Real.sqrt (invα ω) * Real.sqrt (W_S ω) ∂μ :=
          integral_mono hsqrtS_int (hprod_int W_S hWS_meas hWS_nn hWS_int) hpt
      _ ≤ Real.sqrt (∫ ω, invα ω ∂μ) * Real.sqrt (∫ ω, W_S ω ∂μ) := hCS
      _ ≤ Real.sqrt (∫ ω, Real.sqrt (1 + G ω) ∂μ) *
            Real.sqrt (optEMAMCc L θ ε τ gHat * Real.log (Real.exp 1 + (T : ℝ))) :=
          mul_le_mul (Real.sqrt_le_sqrt hEZ) (Real.sqrt_le_sqrt hWS_bd) (Real.sqrt_nonneg _)
            (Real.sqrt_nonneg _)
      _ = Real.sqrt (optEMAMCc L θ ε τ gHat) *
            Real.sqrt (∫ ω, Real.sqrt (1 + G ω) ∂μ) *
            Real.sqrt (Real.log (Real.exp 1 + (T : ℝ))) := by
          rw [Real.sqrt_mul hCc]; ring
      _ ≤ Real.sqrt (optEMAMCc L θ ε τ gHat) *
            Real.sqrt (∫ ω, Real.sqrt (1 + G ω) ∂μ) *
            Real.log (Real.exp 1 + (T : ℝ)) := by gcongr
  have hEM : ∫ ω, Real.sqrt (M ω) ∂μ ≤
      Real.sqrt (optEMAMCv (f x₁) fStar L θ ε τ gHat) *
        Real.sqrt (∫ ω, Real.sqrt (1 + G ω) ∂μ) * Real.log (Real.exp 1 + (T : ℝ)) := by
    have hpt : ∀ ω, Real.sqrt (M ω) = Real.sqrt (invα ω) * Real.sqrt (W_M ω) := fun ω ↦ by
      have hαT := optEMAMAlpha_pos hτ0 sg x₁ (fun j ↦ ξ j ω) θ ε βFix T
      have hM_eq : M ω = invα ω * W_M ω := by dsimp only [invα, W_M, α]; field_simp [hαT.ne']
      rw [hM_eq, Real.sqrt_mul (inv_nonneg.mpr hαT.le)]
    have hCS := integral_sqrt_mul_sqrt_le hinvα_nn (ae_of_all _ hWM_nn) hinvα_int hWM_int
    have hWM_bd := integral_optEMAMAlpha_mul_MNormSum_le hf hfF hσ x₁ hIID hθ hε0 hε1 hβ0 hβ1 hτ0
      hτ1 hBG T
    have hCv := optEMAMCv_nonneg (isLowerBounded_iff.mp hfF x₁) hf.nonneg hθ.le ε τ hgHat.le
    have hlog := one_le_log_exp_add (Nat.cast_nonneg T)
    calc ∫ ω, Real.sqrt (M ω) ∂μ
        = ∫ ω, Real.sqrt (invα ω) * Real.sqrt (W_M ω) ∂μ :=
          integral_congr_ae (ae_of_all _ hpt)
      _ ≤ Real.sqrt (∫ ω, invα ω ∂μ) * Real.sqrt (∫ ω, W_M ω ∂μ) := hCS
      _ ≤ Real.sqrt (∫ ω, Real.sqrt (1 + G ω) ∂μ) *
            Real.sqrt (optEMAMCv (f x₁) fStar L θ ε τ gHat *
              Real.log (Real.exp 1 + (T : ℝ)) ^ 2) :=
          mul_le_mul (Real.sqrt_le_sqrt hEZ) (Real.sqrt_le_sqrt hWM_bd) (Real.sqrt_nonneg _)
            (Real.sqrt_nonneg _)
      _ = Real.sqrt (optEMAMCv (f x₁) fStar L θ ε τ gHat) *
            Real.sqrt (∫ ω, Real.sqrt (1 + G ω) ∂μ) *
            Real.log (Real.exp 1 + (T : ℝ)) := by
          rw [Real.sqrt_mul hCv, Real.sqrt_sq (by linarith [hlog.1])]; ring
  have hptA : ∀ ω, Real.sqrt (A ω) ≤
      Real.sqrt 2 * Real.sqrt (M ω) + Real.sqrt 2 * Real.sqrt (S ω) := fun ω ↦ by
    have hA_le : A ω ≤ 2 * M ω + 2 * S ω := by
      dsimp only [A, M, S]
      rw [optEMAMMNormSum_eq, optEMAMNormSum_eq_sum]
      simp_rw [← optEMAMM_eq]
      rw [mul_sum, mul_sum, ← sum_add_distrib]
      refine sum_le_sum fun t _ ↦ ?_
      have hsub : gradient f (optEMAMX sg x₁ (fun j ↦ ξ j ω) θ ε βFix τ t) =
          optEMAMM sg x₁ (fun j ↦ ξ j ω) θ ε βFix τ t -
            optEMAMS f sg x₁ (fun j ↦ ξ j ω) θ ε βFix τ t := by
        rw [optEMAMS_def, sub_sub_cancel]
      rw [hsub]
      exact norm_sub_sq_le_two_norm_sq ..
    have hMnn := optEMAMMNormSum_nonneg sg x₁ (fun j ↦ ξ j ω) θ ε βFix τ T
    have hSnn : 0 ≤ S ω := sum_nonneg fun _ _ ↦ sq_nonneg _
    calc Real.sqrt (A ω)
        ≤ Real.sqrt (2 * M ω + 2 * S ω) := Real.sqrt_le_sqrt hA_le
      _ ≤ Real.sqrt (2 * M ω) + Real.sqrt (2 * S ω) :=
          sqrt_add_le (by positivity) (by positivity)
      _ = Real.sqrt 2 * Real.sqrt (M ω) + Real.sqrt 2 * Real.sqrt (S ω) := by
          rw [Real.sqrt_mul zero_le_two, Real.sqrt_mul zero_le_two]
  have hint_rhs : Integrable (fun ω ↦
      Real.sqrt 2 * Real.sqrt (M ω) + Real.sqrt 2 * Real.sqrt (S ω)) μ :=
    (hsqrtM_int.const_mul _).add (hsqrtS_int.const_mul _)
  have hmonoA := integral_mono hsqrtA_int hint_rhs hptA
  have hrhsA : ∫ ω, Real.sqrt 2 * Real.sqrt (M ω) + Real.sqrt 2 * Real.sqrt (S ω) ∂μ =
      Real.sqrt 2 * ∫ ω, Real.sqrt (M ω) ∂μ + Real.sqrt 2 * ∫ ω, Real.sqrt (S ω) ∂μ := by
    rw [integral_add (hsqrtM_int.const_mul _) (hsqrtS_int.const_mul _),
      integral_const_mul, integral_const_mul]
  rw [hrhsA] at hmonoA
  rw [optEMAMCz_def]
  calc ∫ ω, Real.sqrt (A ω) ∂μ
      ≤ Real.sqrt 2 * ∫ ω, Real.sqrt (M ω) ∂μ + Real.sqrt 2 * ∫ ω, Real.sqrt (S ω) ∂μ := hmonoA
    _ ≤ Real.sqrt 2 * (Real.sqrt (optEMAMCv (f x₁) fStar L θ ε τ gHat) *
          Real.sqrt (∫ ω, Real.sqrt (1 + G ω) ∂μ) * Real.log (Real.exp 1 + (T : ℝ))) +
        Real.sqrt 2 * (Real.sqrt (optEMAMCc L θ ε τ gHat) *
          Real.sqrt (∫ ω, Real.sqrt (1 + G ω) ∂μ) * Real.log (Real.exp 1 + (T : ℝ))) := by
        gcongr
    _ = _ := by ring

end GradientNormAccumulation

/-! ### Convergence rate theorems (`the:it:EMA:M`) -/

section ConvergenceRate

variable {n : ℕ} {Ω Ξ : Type*}

/-- **Theorem `the:it:EMA:M` (explicit non-asymptotic rate)**: for `1 ≤ T`,
`𝔼[(1/T) ∑_{t=1}^T ‖∇f(x_t)‖] ≤ C_z(2+3 C_z) T^{-1/2} log^2(e+T) + 2 C_z √σ T^{-1/4} log(e+T)`. -/
theorem optEMAM_convergence_explicit {mΩ : MeasurableSpace Ω} [MeasurableSpace Ξ]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ} {D : Measure Ξ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {L fStar : ℝ}
    (hf : Optimization.IsLipschitzGrad L f) (hfF : IsLowerBounded f fStar)
    {sg : EuclideanSpace ℝ (Fin n) → Ξ → EuclideanSpace ℝ (Fin n)} {σ gHat : ℝ}
    (hσ : IsStochGradOracle f sg D σ) (x₁ : EuclideanSpace ℝ (Fin n)) {ξ : ℕ → Ω → Ξ}
    (hIID : IsAdaptedIIDNoise ξ ℱ μ D) {θ ε βFix τ : ℝ} (hθ : 0 < θ) (hε0 : 0 < ε)
    (hε1 : ε ≤ 1) (hβ0 : 0 ≤ βFix) (hβ1 : βFix ≤ 1) (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1)
    (hBG : HasBoundedStochGrad
      (fun t ω ↦ optEMAMG sg x₁ (fun j ↦ ξ j ω) θ ε βFix τ t) μ gHat)
    {T : ℕ} (hT : 1 ≤ T) :
    ∫ ω, (T : ℝ)⁻¹ * ∑ t ∈ Icc 1 T,
        ‖gradient f (optEMAMX sg x₁ (fun j ↦ ξ j ω) θ ε βFix τ t)‖ ∂μ ≤
      optEMAMCz (f x₁) fStar L θ ε τ gHat * (2 + 3 * optEMAMCz (f x₁) fStar L θ ε τ gHat) *
          ((T : ℝ) ^ (-(1 / 2 : ℝ)) * Real.log (Real.exp 1 + T) ^ 2) +
        2 * optEMAMCz (f x₁) fStar L θ ε τ gHat *
          (Real.sqrt σ * (T : ℝ) ^ (-(1 / 4 : ℝ)) * Real.log (Real.exp 1 + T)) := by
  have hsg := (isStochGradOracle_iff.mp hσ).2.1
  have hξ := (isAdaptedIIDNoise_iff.mp hIID).1
  have hgHat := (hasBoundedStochGrad_iff.mp hBG).1
  have hσ_nn := (isStochGradOracle_iff.mp hσ).1
  let A ω := ∑ t ∈ Icc 1 T, ‖gradient f (optEMAMX sg x₁ (fun j ↦ ξ j ω) θ ε βFix τ t)‖ ^ 2
  let N ω := ∑ t ∈ Icc 1 T, ‖optEMAMG sg x₁ (fun j ↦ ξ j ω) θ ε βFix τ t -
    gradient f (optEMAMX sg x₁ (fun j ↦ ξ j ω) θ ε βFix τ t)‖ ^ 2
  let G ω := optEMAMGradEnergy sg x₁ (fun j ↦ ξ j ω) θ ε βFix τ T
  let Z := ∫ ω, Real.sqrt (1 + G ω) ∂μ
  let S := ∫ ω, Real.sqrt (A ω) ∂μ
  let C_z := optEMAMCz (f x₁) fStar L θ ε τ gHat
  have hS_bd : S ≤ C_z * Real.sqrt Z * Real.log (Real.exp 1 + T) :=
    integral_sqrt_sum_Icc_norm_grad_optEMAMX_le hf hfF hσ x₁ hIID hθ hε0 hε1 hβ0 hβ1 hτ0 hτ1
      hBG T
  have hA_meas : Measurable[ℱ T] A := Finset.measurable_sum _ fun t ht ↦
    (continuous_norm.measurable.comp (hf.continuous_gradient.measurable.comp
      ((optEMAM_measurable_all hsg x₁ hξ θ ε βFix τ t).1.mono (ℱ.mono (mem_Icc.mp ht).2)
        le_rfl))).pow_const 2
  have hgrad_ae := ae_forall_Icc_norm_grad_optEMAMX_le hσ x₁ hIID θ ε βFix τ hBG T
  have hsqrtA_int : Integrable (fun ω ↦ Real.sqrt (A ω)) μ :=
    integrable_of_meas_ae_norm_le (ℱ.le T) (Real.continuous_sqrt.measurable.comp hA_meas)
      (Real.sqrt ((T : ℝ) * gHat ^ 2)) (hgrad_ae.mono fun ω hω ↦ by
        rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
        have hsum : A ω ≤ (T : ℝ) * gHat ^ 2 :=
          (sum_le_sum fun t ht ↦ pow_le_pow_left₀ (norm_nonneg _) (hω t ht) 2).trans_eq
            (by simp [Nat.card_Icc, nsmul_eq_mul])
        exact Real.sqrt_le_sqrt hsum)
  have hdiff_m : ∀ t ∈ Icc 1 T, Measurable[ℱ T] (fun ω ↦
      optEMAMG sg x₁ (fun j ↦ ξ j ω) θ ε βFix τ t -
        gradient f (optEMAMX sg x₁ (fun j ↦ ξ j ω) θ ε βFix τ t)) := fun t ht ↦
    ((optEMAM_measurable_all hsg x₁ hξ θ ε βFix τ t).2.2.2.1.mono (ℱ.mono (mem_Icc.mp ht).2)
      le_rfl).sub (hf.continuous_gradient.measurable.comp
        ((optEMAM_measurable_all hsg x₁ hξ θ ε βFix τ t).1.mono (ℱ.mono (mem_Icc.mp ht).2)
          le_rfl))
  have hN_meas : Measurable[ℱ T] N := Finset.measurable_sum _ fun t ht ↦
    (continuous_norm.measurable.comp (hdiff_m t ht)).pow_const 2
  have hG_meas : Measurable[ℱ T] G := (optEMAM_measurable_all hsg x₁ hξ θ ε βFix τ T).2.2.2.2.1
  have hG_ae_bd : ∀ᵐ ω ∂μ, G ω ≤ (T : ℝ) * gHat ^ 2 := by
    filter_upwards [ae_forall_Icc_norm_optEMAMG_le x₁ ξ θ ε βFix τ hBG T] with ω hgω
    dsimp only [G]
    rw [optEMAMGradEnergy_eq_sum]
    have hsum : ∑ i ∈ Icc 1 T, ‖optEMAMG sg x₁ (fun j ↦ ξ j ω) θ ε βFix τ i‖ ^ 2 ≤
        ∑ _i ∈ Icc 1 T, gHat ^ 2 :=
      sum_le_sum fun i hi ↦
        pow_le_pow_left₀ (norm_nonneg _) (hgω i (mem_Icc.mp hi).1 (mem_Icc.mp hi).2) 2
    exact hsum.trans_eq (by simp [Nat.card_Icc, nsmul_eq_mul])
  have hsqrtG_int : Integrable (fun ω ↦ Real.sqrt (1 + G ω)) μ :=
    integrable_of_meas_ae_norm_le (ℱ.le T) (Real.continuous_sqrt.measurable.comp
      (measurable_const.add hG_meas)) (Real.sqrt (1 + (T : ℝ) * gHat ^ 2))
      (hG_ae_bd.mono fun ω hω ↦ by
        rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]; exact Real.sqrt_le_sqrt (by linarith))
  have hsqrtN_L2 : MemLp (fun ω ↦ Real.sqrt (N ω)) 2 μ := by
    refine MemLp.of_bound ((Real.continuous_sqrt.measurable.comp hN_meas).mono
      (ℱ.le T) le_rfl).stronglyMeasurable.aestronglyMeasurable
      (Real.sqrt ((T : ℝ) * (2 * gHat) ^ 2)) ?_
    filter_upwards [ae_forall_Icc_norm_optEMAMG_le x₁ ξ θ ε βFix τ hBG T, hgrad_ae] with
        ω hgω hgfω
    rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    exact Real.sqrt_le_sqrt ((sum_le_sum fun t ht ↦
      pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans
        ((add_le_add (hgω t (mem_Icc.mp ht).1 (mem_Icc.mp ht).2) (hgfω t ht)).trans_eq
          (two_mul gHat).symm)) 2).trans_eq (by simp [Nat.card_Icc, nsmul_eq_mul]))
  have hsqrtN_int := hsqrtN_L2.integrable one_le_two
  have hN_int : ∀ t ∈ Icc 1 T, Integrable (fun ω ↦
      ‖optEMAMG sg x₁ (fun j ↦ ξ j ω) θ ε βFix τ t -
        gradient f (optEMAMX sg x₁ (fun j ↦ ξ j ω) θ ε βFix τ t)‖ ^ 2) μ := fun t ht ↦ by
    refine integrable_of_meas_ae_norm_le (ℱ.le T)
      ((continuous_norm.measurable.comp (hdiff_m t ht)).pow_const 2) ((2 * gHat) ^ 2) ?_
    filter_upwards [ae_forall_Icc_norm_optEMAMG_le x₁ ξ θ ε βFix τ hBG T, hgrad_ae] with
        ω hgω hgfω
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
      obtain ⟨hαm, hβm, hγm⟩ := optEMAM_measurable_rules βFix
      refine (sum_le_sum (g := fun _ ↦ σ ^ 2) fun t ht ↦ ?_).trans_eq (by simp)
      simpa only [optEMAMG_eq, optEMAMX_eq] using
        integral_norm_optEMANoise_sq_le hf hσ x₁ hIID θ ε τ hαm hβm hγm
          (hasBoundedStochGrad_optEMA_of_optEMAM hBG) (mem_Icc.mp ht).1
    exact h1.trans ((Real.sqrt_le_sqrt hN_le).trans_eq
      (by rw [Real.sqrt_mul (Nat.cast_nonneg T), Real.sqrt_sq hσ_nn, mul_comm]))
  have hZ_pt : ∀ ω, Real.sqrt (1 + G ω) ≤
      1 + Real.sqrt 2 * Real.sqrt (A ω) + Real.sqrt 2 * Real.sqrt (N ω) := fun ω ↦ by
    have hGe : G ω = ∑ t ∈ Icc 1 T, ‖optEMAMG sg x₁ (fun j ↦ ξ j ω) θ ε βFix τ t‖ ^ 2 := by
      dsimp only [G]; rw [optEMAMGradEnergy_eq_sum]
    have hG_le : 1 + G ω ≤ 1 + (2 * A ω + 2 * N ω) := by
      rw [hGe]
      have hsum : ∑ t ∈ Icc 1 T, ‖optEMAMG sg x₁ (fun j ↦ ξ j ω) θ ε βFix τ t‖ ^ 2 ≤
          2 * A ω + 2 * N ω := by
        dsimp only [A, N]; rw [mul_sum, mul_sum, ← sum_add_distrib]
        refine sum_le_sum fun t _ ↦ ?_
        simpa [add_sub_cancel] using norm_add_sq_le_two_norm_sq
          (gradient f (optEMAMX sg x₁ (fun j ↦ ξ j ω) θ ε βFix τ t))
          (optEMAMG sg x₁ (fun j ↦ ξ j ω) θ ε βFix τ t -
            gradient f (optEMAMX sg x₁ (fun j ↦ ξ j ω) θ ε βFix τ t))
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
  have hZ_ineq : Z ≤ Real.sqrt 2 * C_z * Real.log (Real.exp 1 + T) * Real.sqrt Z +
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
    have heq2 : ∫ ω, (1 + Real.sqrt 2 * Real.sqrt (A ω)) ∂μ = 1 + Real.sqrt 2 * S := by
      have := integral_add (integrable_const (1 : ℝ)) (hsqrtA_int.const_mul (Real.sqrt 2))
      simp only [smul_eq_mul, integral_const, Measure.real_def, measure_univ,
        ENNReal.toReal_one, one_mul, integral_const_mul] at this
      exact this
    have heq3 : ∫ ω, Real.sqrt 2 * Real.sqrt (N ω) ∂μ = Real.sqrt 2 * ∫ ω, Real.sqrt (N ω) ∂μ :=
      integral_const_mul _ _
    have hS1 := mul_le_mul_of_nonneg_left hS_bd (Real.sqrt_nonneg 2)
    have hN1 := mul_le_mul_of_nonneg_left hnoise_bd (Real.sqrt_nonneg 2)
    linarith
  have hZnn : 0 ≤ Z := integral_nonneg fun _ ↦ Real.sqrt_nonneg _
  have hCznn : 0 ≤ C_z := optEMAMCz_nonneg ..
  have hlogT := one_le_log_exp_add (Nat.cast_nonneg T)
  have hZ_bd : Z ≤ (2 + 8 * C_z ^ 2) * Real.log (Real.exp 1 + T) ^ 2 +
      2 * Real.sqrt 2 * σ * Real.sqrt T := by
    refine (le_quad_of_le_mul_sqrt_add hZnn hZ_ineq).trans (max_le ?_ ?_)
    · have heq : 4 * (Real.sqrt 2 * C_z * Real.log (Real.exp 1 + T)) ^ 2 =
          8 * C_z ^ 2 * Real.log (Real.exp 1 + T) ^ 2 := by
        rw [mul_pow, mul_pow, Real.sq_sqrt zero_le_two]; ring
      rw [heq]
      have h1 : 0 ≤ 2 * Real.log (Real.exp 1 + (T : ℝ)) ^ 2 := by positivity
      have h2 : 0 ≤ 2 * Real.sqrt 2 * σ * Real.sqrt T := by positivity
      linarith
    · have hlog_sq : (1 : ℝ) ≤ Real.log (Real.exp 1 + (T : ℝ)) ^ 2 := by nlinarith [hlogT.1]
      have h2le : (2 : ℝ) ≤ 2 * Real.log (Real.exp 1 + (T : ℝ)) ^ 2 := by linarith
      have ht : 0 ≤ 8 * C_z ^ 2 * Real.log (Real.exp 1 + (T : ℝ)) ^ 2 := by positivity
      linarith
  have hS_final : S ≤ C_z * (2 + 3 * C_z) * Real.log (Real.exp 1 + T) ^ 2 +
      2 * C_z * Real.sqrt σ * (T : ℝ) ^ (1 / 4 : ℝ) * Real.log (Real.exp 1 + T) := by
    have h1 := (Real.sqrt_le_sqrt hZ_bd).trans (sqrt_add_le (by positivity) (by positivity))
    have h2 : Real.sqrt ((2 + 8 * C_z ^ 2) * Real.log (Real.exp 1 + T) ^ 2) ≤
        (2 + 3 * C_z) * Real.log (Real.exp 1 + T) := by
      rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by linarith [hlogT.1])]
      exact mul_le_mul_of_nonneg_right (Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith⟩)
        (by linarith [hlogT.1])
    have hrt2 : Real.sqrt 2 ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
    have h2rt2 : Real.sqrt (2 * Real.sqrt 2) ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith⟩
    have hT14 : Real.sqrt (Real.sqrt (T : ℝ)) = (T : ℝ) ^ (1 / 4 : ℝ) := by
      rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul (Nat.cast_nonneg T)]; norm_num
    have h3 : Real.sqrt (2 * Real.sqrt 2 * σ * Real.sqrt T) ≤
        2 * Real.sqrt σ * (T : ℝ) ^ (1 / 4 : ℝ) := by
      rw [show 2 * Real.sqrt 2 * σ * Real.sqrt T = (2 * Real.sqrt 2) * (σ * Real.sqrt T) by ring,
        Real.sqrt_mul (by positivity), Real.sqrt_mul hσ_nn, hT14]
      exact (mul_le_mul_of_nonneg_right h2rt2 (by positivity)).trans_eq (by ring)
    calc S ≤ C_z * Real.sqrt Z * Real.log (Real.exp 1 + T) := hS_bd
      _ ≤ C_z * ((2 + 3 * C_z) * Real.log (Real.exp 1 + T) +
            2 * Real.sqrt σ * (T : ℝ) ^ (1 / 4 : ℝ)) * Real.log (Real.exp 1 + T) := by
          have hrtZ : Real.sqrt Z ≤ (2 + 3 * C_z) * Real.log (Real.exp 1 + T) +
              2 * Real.sqrt σ * (T : ℝ) ^ (1 / 4 : ℝ) := by linarith
          gcongr; linarith [hlogT.1]
      _ = _ := by ring
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have havg_int : Integrable (fun ω ↦ (T : ℝ)⁻¹ * ∑ t ∈ Icc 1 T,
      ‖gradient f (optEMAMX sg x₁ (fun j ↦ ξ j ω) θ ε βFix τ t)‖) μ :=
    integrable_of_meas_ae_norm_le (ℱ.le T) (measurable_const.mul (Finset.measurable_sum _ fun t ht ↦
      continuous_norm.measurable.comp (hf.continuous_gradient.measurable.comp
        ((optEMAM_measurable_all hsg x₁ hξ θ ε βFix τ t).1.mono (ℱ.mono (mem_Icc.mp ht).2)
          le_rfl)))) gHat (hgrad_ae.mono fun ω hω ↦ by
      rw [Real.norm_of_nonneg (mul_nonneg (inv_nonneg.mpr hT_pos.le)
        (sum_nonneg fun _ _ ↦ norm_nonneg _))]
      have hs : ∑ t ∈ Icc 1 T,
          ‖gradient f (optEMAMX sg x₁ (fun j ↦ ξ j ω) θ ε βFix τ t)‖ ≤ (T : ℝ) * gHat :=
        (sum_le_sum fun t ht ↦ hω t ht).trans_eq (by simp [Nat.card_Icc, nsmul_eq_mul])
      exact (mul_le_mul_of_nonneg_left hs (inv_nonneg.mpr hT_pos.le)).trans_eq
        (by field_simp [hT_pos.ne']))
  have hpt_avg : ∀ ω, (T : ℝ)⁻¹ * ∑ t ∈ Icc 1 T,
        ‖gradient f (optEMAMX sg x₁ (fun j ↦ ξ j ω) θ ε βFix τ t)‖ ≤
      (T : ℝ)⁻¹ * Real.sqrt T * Real.sqrt (A ω) := fun ω ↦ by
    have hcs := sq_sum_le_card_mul_sum_sq (s := Icc 1 T)
      (f := fun t ↦ ‖gradient f (optEMAMX sg x₁ (fun j ↦ ξ j ω) θ ε βFix τ t)‖)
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
        ‖gradient f (optEMAMX sg x₁ (fun j ↦ ξ j ω) θ ε βFix τ t)‖ ∂μ
      ≤ ((T : ℝ)⁻¹ * Real.sqrt T) * S := hmono_avg
    _ = (T : ℝ) ^ (-(1 / 2 : ℝ)) * S := by rw [hhalf]
    _ ≤ (T : ℝ) ^ (-(1 / 2 : ℝ)) * (C_z * (2 + 3 * C_z) * Real.log (Real.exp 1 + T) ^ 2 +
          2 * C_z * Real.sqrt σ * (T : ℝ) ^ (1 / 4 : ℝ) * Real.log (Real.exp 1 + T)) :=
        mul_le_mul_of_nonneg_left hS_final (Real.rpow_nonneg hT_pos.le _)
    _ = C_z * (2 + 3 * C_z) * ((T : ℝ) ^ (-(1 / 2 : ℝ)) * Real.log (Real.exp 1 + T) ^ 2) +
          2 * C_z * (Real.sqrt σ * ((T : ℝ) ^ (-(1 / 2 : ℝ)) * (T : ℝ) ^ (1 / 4 : ℝ)) *
            Real.log (Real.exp 1 + T)) := by ring
    _ = _ := by rw [hqtr]

/-- **Theorem `the:it:EMA:M` (big-O existential-constant form)**: there exist `C₀, C₁ ≥ 0`
independent of `T` and `σ` such that for all `1 ≤ T`,
`𝔼[(1/T) ∑_{t=1}^T ‖∇f(x_t)‖] ≤ C₀ T^{-1/2} log^2(e+T) + C₁ √σ T^{-1/4} log(e+T)`. -/
theorem optEMAM_convergence_bigO {mΩ : MeasurableSpace Ω} [MeasurableSpace Ξ]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ} {D : Measure Ξ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {L fStar : ℝ}
    (hf : Optimization.IsLipschitzGrad L f) (hfF : IsLowerBounded f fStar)
    {sg : EuclideanSpace ℝ (Fin n) → Ξ → EuclideanSpace ℝ (Fin n)} {σ gHat : ℝ}
    (hσ : IsStochGradOracle f sg D σ) (x₁ : EuclideanSpace ℝ (Fin n)) {ξ : ℕ → Ω → Ξ}
    (hIID : IsAdaptedIIDNoise ξ ℱ μ D) {θ ε βFix τ : ℝ} (hθ : 0 < θ) (hε0 : 0 < ε)
    (hε1 : ε ≤ 1) (hβ0 : 0 ≤ βFix) (hβ1 : βFix ≤ 1) (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1)
    (hBG : HasBoundedStochGrad
      (fun t ω ↦ optEMAMG sg x₁ (fun j ↦ ξ j ω) θ ε βFix τ t) μ gHat) :
    ∃ C₀ C₁ : ℝ, 0 ≤ C₀ ∧ 0 ≤ C₁ ∧ ∀ T : ℕ, 1 ≤ T →
      ∫ ω, (T : ℝ)⁻¹ * ∑ t ∈ Icc 1 T,
          ‖gradient f (optEMAMX sg x₁ (fun j ↦ ξ j ω) θ ε βFix τ t)‖ ∂μ ≤
        C₀ * ((T : ℝ) ^ (-(1 / 2 : ℝ)) * Real.log (Real.exp 1 + T) ^ 2) +
          C₁ * (Real.sqrt σ * (T : ℝ) ^ (-(1 / 4 : ℝ)) * Real.log (Real.exp 1 + T)) :=
  ⟨optEMAMCz (f x₁) fStar L θ ε τ gHat * (2 + 3 * optEMAMCz (f x₁) fStar L θ ε τ gHat),
    2 * optEMAMCz (f x₁) fStar L θ ε τ gHat,
    by have := optEMAMCz_nonneg (f x₁) fStar L θ ε τ gHat; positivity,
    by have := optEMAMCz_nonneg (f x₁) fStar L θ ε τ gHat; positivity,
    fun _ hT ↦ optEMAM_convergence_explicit hf hfF hσ x₁ hIID hθ hε0 hε1 hβ0 hβ1 hτ0 hτ1 hBG hT⟩

/-- **Theorem `the:it:EMA:M` (zero-noise rate)**: when `σ = 0`, OptEMA-M recovers the
nearly deterministic rate `C_z * (2 + 3 * C_z) * T^{-1/2} log^2 (e + T)`. -/
theorem optEMAM_zero_noise_rate {mΩ : MeasurableSpace Ω} [MeasurableSpace Ξ]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ} {D : Measure Ξ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {L fStar : ℝ}
    (hf : Optimization.IsLipschitzGrad L f) (hfF : IsLowerBounded f fStar)
    {sg : EuclideanSpace ℝ (Fin n) → Ξ → EuclideanSpace ℝ (Fin n)} {gHat : ℝ}
    (hσ : IsStochGradOracle f sg D 0) (x₁ : EuclideanSpace ℝ (Fin n)) {ξ : ℕ → Ω → Ξ}
    (hIID : IsAdaptedIIDNoise ξ ℱ μ D) {θ ε βFix τ : ℝ} (hθ : 0 < θ) (hε0 : 0 < ε)
    (hε1 : ε ≤ 1) (hβ0 : 0 ≤ βFix) (hβ1 : βFix ≤ 1) (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1)
    (hBG : HasBoundedStochGrad
      (fun t ω ↦ optEMAMG sg x₁ (fun j ↦ ξ j ω) θ ε βFix τ t) μ gHat)
    {T : ℕ} (hT : 1 ≤ T) :
    ∫ ω, (T : ℝ)⁻¹ * ∑ t ∈ Icc 1 T,
        ‖gradient f (optEMAMX sg x₁ (fun j ↦ ξ j ω) θ ε βFix τ t)‖ ∂μ ≤
      optEMAMCz (f x₁) fStar L θ ε τ gHat * (2 + 3 * optEMAMCz (f x₁) fStar L θ ε τ gHat) *
        ((T : ℝ) ^ (-(1 / 2 : ℝ)) * Real.log (Real.exp 1 + T) ^ 2) := by
  simpa using optEMAM_convergence_explicit hf hfF hσ x₁ hIID hθ hε0 hε1 hβ0 hβ1 hτ0 hτ1 hBG hT

/-- **Theorem `the:it:EMA:M` (random-output convergence)**: if `R` is uniformly distributed on
`{1, ..., T}` (`1 ≤ T`) and independent of `ℱ T`, then `𝔼[‖∇f(x_R)‖]` satisfies the same
noise-adaptive upper bound. -/
theorem optEMAM_random_output_convergence {mΩ : MeasurableSpace Ω} [MeasurableSpace Ξ]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ} {D : Measure Ξ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {L fStar : ℝ}
    (hf : Optimization.IsLipschitzGrad L f) (hfF : IsLowerBounded f fStar)
    {sg : EuclideanSpace ℝ (Fin n) → Ξ → EuclideanSpace ℝ (Fin n)} {σ gHat : ℝ}
    (hσ : IsStochGradOracle f sg D σ) (x₁ : EuclideanSpace ℝ (Fin n)) {ξ : ℕ → Ω → Ξ}
    (hIID : IsAdaptedIIDNoise ξ ℱ μ D) {θ ε βFix τ : ℝ} (hθ : 0 < θ) (hε0 : 0 < ε)
    (hε1 : ε ≤ 1) (hβ0 : 0 ≤ βFix) (hβ1 : βFix ≤ 1) (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1)
    (hBG : HasBoundedStochGrad
      (fun t ω ↦ optEMAMG sg x₁ (fun j ↦ ξ j ω) θ ε βFix τ t) μ gHat)
    {T : ℕ} (hT : 1 ≤ T) {R : Ω → ℕ} (hR : Measurable[mΩ] R)
    (hR_indep : Indep (MeasurableSpace.comap R inferInstance) (ℱ T) μ)
    (hR_unif : ∀ t ∈ Icc 1 T, μ.real {ω | R ω = t} = (T : ℝ)⁻¹) :
    ∫ ω, ‖gradient f (optEMAMX sg x₁ (fun j ↦ ξ j ω) θ ε βFix τ (R ω))‖ ∂μ ≤
      optEMAMCz (f x₁) fStar L θ ε τ gHat * (2 + 3 * optEMAMCz (f x₁) fStar L θ ε τ gHat) *
          ((T : ℝ) ^ (-(1 / 2 : ℝ)) * Real.log (Real.exp 1 + T) ^ 2) +
        2 * optEMAMCz (f x₁) fStar L θ ε τ gHat *
          (Real.sqrt σ * (T : ℝ) ^ (-(1 / 4 : ℝ)) * Real.log (Real.exp 1 + T)) := by
  have hsg := (isStochGradOracle_iff.mp hσ).2.1
  have hξ := (isAdaptedIIDNoise_iff.mp hIID).1
  let φ (t : ℕ) (ω : Ω) : ℝ :=
    ‖gradient f (optEMAMX sg x₁ (fun j ↦ ξ j ω) θ ε βFix τ t)‖
  have hφm : ∀ t ∈ Icc 1 T, Measurable[ℱ T] (φ t) := fun t ht ↦ continuous_norm.measurable.comp
    (hf.continuous_gradient.measurable.comp
      ((optEMAM_measurable_all hsg x₁ hξ θ ε βFix τ t).1.mono (ℱ.mono (mem_Icc.mp ht).2) le_rfl))
  have hφi : ∀ t ∈ Icc 1 T, Integrable (φ t) μ := fun t ht ↦
    integrable_of_meas_ae_norm_le (ℱ.le T) (hφm t ht) gHat
      ((ae_norm_gradient_optEMAMX_le hσ x₁ hIID θ ε βFix τ hBG t).mono fun ω hω ↦ by
        dsimp only [φ]; rw [Real.norm_of_nonneg (norm_nonneg _)]; exact hω)
  rw [show (fun ω ↦ ‖gradient f (optEMAMX sg x₁ (fun j ↦ ξ j ω) θ ε βFix τ (R ω))‖) =
      fun ω ↦ φ (R ω) ω from rfl, integral_random_index_eq_avg hT hR hR_indep hR_unif hφm hφi]
  exact optEMAM_convergence_explicit hf hfF hσ x₁ hIID hθ hε0 hε1 hβ0 hβ1 hτ0 hτ1 hBG hT

end ConvergenceRate

end Papers.arxiv_2603_09923
