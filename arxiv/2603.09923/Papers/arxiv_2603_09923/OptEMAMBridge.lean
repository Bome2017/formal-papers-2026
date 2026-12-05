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

public import Papers.arxiv_2603_09923.OptEMAMRate

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Second-Moment Tracking Error and Momentum-Energy Bridge for OptEMA-M

Formalization of the squared weighted tracking error and weighted
momentum-energy bridge for OptEMA-M in Ganzhao Yuan, *OptEMA:
Adaptive Exponential Moving Average for Stochastic Optimization with Zero-Noise Optimality*
(`arXiv:2603.09923`).

## Main declarations

* **`\label{lemma:M:U2}`**: `optEMAMU` (`_def`, `_zero`, `_nonneg`, `_mono`),
  `integral_optEMAMU_sq_le`.
* **`\label{lemma:M:weighted:m}`**: `optEMAMW` (`_def`, `_zero`, `_nonneg`),
  `integral_optEMAMAlpha_mul_MNormSum_le`.

## Source correspondence

* Section 4.1, Lemmas `\label{lemma:M:U2}` and
  `\label{lemma:M:weighted:m}`.
* Appendices `\label{app:lemma:M:U2}` and `\label{app:lemma:M:weighted:m}`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Finset MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace

namespace Papers.arxiv_2603_09923

/-! ### Private measure-theoretic and algebraic helpers -/

section PrivateHelpers

private lemma integrable_of_meas_ae_norm_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {m : MeasurableSpace Ω} (hm : m ≤ mΩ)
    {φ : Ω → ℝ} (hφ : Measurable[m] φ) (C : ℝ) (hC : ∀ᵐ ω ∂μ, ‖φ ω‖ ≤ C) :
    Integrable φ μ :=
  (MemLp.of_bound (hφ.stronglyMeasurable.mono hm).aestronglyMeasurable C hC).integrable one_le_two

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

private lemma measurable_optEMAMB {n : ℕ} {Ω Ξ : Type*} {mΩ : MeasurableSpace Ω}
    [MeasurableSpace Ξ] {sg : EuclideanSpace ℝ (Fin n) → Ξ → EuclideanSpace ℝ (Fin n)}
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

private lemma add_add_sq_le_three (a b c : ℝ) :
    (a + b + c) ^ 2 ≤ 3 * (a ^ 2 + b ^ 2 + c ^ 2) := by
  nlinarith [sq_nonneg (a - b), sq_nonneg (b - c), sq_nonneg (c - a)]

private lemma sum_Icc_sq_eq (a : ℕ → ℝ) (T : ℕ) :
    (∑ t ∈ Finset.Icc 1 T, a t) ^ 2 = ∑ t ∈ Finset.Icc 1 T, a t ^ 2 +
      2 * ∑ t ∈ Finset.Icc 1 T, (∑ i ∈ Finset.Icc 1 (t - 1), a i) * a t := by
  induction T with
  | zero => simp
  | succ k ih =>
    rw [sum_Icc_succ_top k.succ_pos, add_pow_two, ih, sum_Icc_succ_top k.succ_pos,
      sum_Icc_succ_top k.succ_pos, Nat.add_sub_cancel]
    ring

private lemma sum_Icc_telescope_succ_sub (g : ℕ → ℝ) (T : ℕ) :
    ∑ t ∈ Finset.Icc 1 T, (g (t + 1) - g t) = g (T + 1) - g 1 := by
  induction T with
  | zero => simp
  | succ m ih =>
    rw [sum_Icc_succ_top m.succ_pos, ih]
    ring

end PrivateHelpers

/-! ### Squared weighted tracking error (`lemma:M:U2`) -/

section SquaredTrackingError

variable {n : ℕ} {Ω Ξ : Type*}

/-- Weighted tracking-error accumulation `U_T := ∑ t ∈ Icc 1 T, γ_t * ‖s_t‖^2`. -/
def optEMAMU (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (sg : EuclideanSpace ℝ (Fin n) → Ξ → EuclideanSpace ℝ (Fin n))
    (x₁ : EuclideanSpace ℝ (Fin n)) (ξ : ℕ → Ξ) (θ ε βFix τ : ℝ) (T : ℕ) : ℝ :=
  ∑ t ∈ Finset.Icc 1 T,
    optEMAMGamma sg x₁ ξ θ ε βFix τ t * ‖optEMAMS f sg x₁ ξ θ ε βFix τ t‖ ^ 2

/-- Definitional unfolding of `optEMAMU`. -/
theorem optEMAMU_def (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (sg : EuclideanSpace ℝ (Fin n) → Ξ → EuclideanSpace ℝ (Fin n))
    (x₁ : EuclideanSpace ℝ (Fin n)) (ξ : ℕ → Ξ) (θ ε βFix τ : ℝ) (T : ℕ) :
    optEMAMU f sg x₁ ξ θ ε βFix τ T = ∑ t ∈ Finset.Icc 1 T,
      optEMAMGamma sg x₁ ξ θ ε βFix τ t * ‖optEMAMS f sg x₁ ξ θ ε βFix τ t‖ ^ 2 := by
  rfl

@[simp]
theorem optEMAMU_zero (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (sg : EuclideanSpace ℝ (Fin n) → Ξ → EuclideanSpace ℝ (Fin n))
    (x₁ : EuclideanSpace ℝ (Fin n)) (ξ : ℕ → Ξ) (θ ε βFix τ : ℝ) :
    optEMAMU f sg x₁ ξ θ ε βFix τ 0 = 0 := by
  simp [optEMAMU_def]

/-- Nonnegativity of `optEMAMU` for `0 ≤ τ`. -/
theorem optEMAMU_nonneg (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (sg : EuclideanSpace ℝ (Fin n) → Ξ → EuclideanSpace ℝ (Fin n))
    (x₁ : EuclideanSpace ℝ (Fin n)) (ξ : ℕ → Ξ) (θ ε βFix : ℝ) {τ : ℝ} (hτ0 : 0 ≤ τ)
    (T : ℕ) : 0 ≤ optEMAMU f sg x₁ ξ θ ε βFix τ T := by
  rw [optEMAMU_def]
  exact sum_nonneg fun t _ ↦ mul_nonneg (optEMAMGamma_pos hτ0 sg x₁ ξ θ ε βFix t).le (sq_nonneg _)

/-- Monotonicity of `optEMAMU` in `T` for `0 ≤ τ`. -/
theorem optEMAMU_mono (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (sg : EuclideanSpace ℝ (Fin n) → Ξ → EuclideanSpace ℝ (Fin n))
    (x₁ : EuclideanSpace ℝ (Fin n)) (ξ : ℕ → Ξ) (θ ε βFix : ℝ) {τ : ℝ} (hτ0 : 0 ≤ τ)
    {s t : ℕ} (hst : s ≤ t) :
    optEMAMU f sg x₁ ξ θ ε βFix τ s ≤ optEMAMU f sg x₁ ξ θ ε βFix τ t := by
  rw [optEMAMU_def, optEMAMU_def]
  exact sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc_right hst) fun i _ _ ↦
    mul_nonneg (optEMAMGamma_pos hτ0 sg x₁ ξ θ ε βFix i).le (sq_nonneg _)

private lemma measurable_optEMAMU {mΩ : MeasurableSpace Ω} [MeasurableSpace Ξ]
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {L : ℝ} (hf : Optimization.IsLipschitzGrad L f)
    {sg : EuclideanSpace ℝ (Fin n) → Ξ → EuclideanSpace ℝ (Fin n)}
    (hsg : StronglyMeasurable (Function.uncurry sg)) (x₁ : EuclideanSpace ℝ (Fin n))
    {ℱ : Filtration ℕ mΩ} {ξ : ℕ → Ω → Ξ} (hξ : ∀ t : ℕ, 1 ≤ t → Measurable[ℱ t] (ξ t))
    (θ ε βFix τ : ℝ) (T : ℕ) :
    Measurable[ℱ T] (fun ω ↦ optEMAMU f sg x₁ (fun j ↦ ξ j ω) θ ε βFix τ T) := by
  simp_rw [optEMAMU_def]
  exact Finset.measurable_sum _ fun t ht ↦
    (((optEMAM_measurable_all hsg x₁ hξ θ ε βFix τ t).2.2.2.2.2.2.2.1.mono
      (ℱ.mono (mem_Icc.mp ht).2) le_rfl).mul
      (((continuous_norm.measurable.comp (measurable_optEMAMS hf hsg x₁ hξ θ ε βFix τ t)).mono
        (ℱ.mono (mem_Icc.mp ht).2) le_rfl).pow_const 2))

private lemma ae_optEMAMU_le {mΩ : MeasurableSpace Ω} [MeasurableSpace Ξ]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ} {D : Measure Ξ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {sg : EuclideanSpace ℝ (Fin n) → Ξ → EuclideanSpace ℝ (Fin n)} {σ gHat : ℝ}
    (hσ : IsStochGradOracle f sg D σ) (x₁ : EuclideanSpace ℝ (Fin n)) {ξ : ℕ → Ω → Ξ}
    (hIID : IsAdaptedIIDNoise ξ ℱ μ D) (θ ε βFix : ℝ) {τ : ℝ} (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1)
    (hBG : HasBoundedStochGrad
      (fun t ω ↦ optEMAMG sg x₁ (fun j ↦ ξ j ω) θ ε βFix τ t) μ gHat) (T : ℕ) :
    ∀ᵐ ω ∂μ, optEMAMU f sg x₁ (fun j ↦ ξ j ω) θ ε βFix τ T ≤ (T : ℝ) * (2 * gHat) ^ 2 := by
  filter_upwards [ae_forall_le_norm_optEMAMS_le hσ x₁ hIID θ ε βFix hτ0 hτ1 hBG T] with ω hω
  rw [optEMAMU_def]
  have hsum : ∑ t ∈ Icc 1 T,
      optEMAMGamma sg x₁ (fun j ↦ ξ j ω) θ ε βFix τ t *
        ‖optEMAMS f sg x₁ (fun j ↦ ξ j ω) θ ε βFix τ t‖ ^ 2 ≤
      ∑ _t ∈ Icc 1 T, (2 * gHat) ^ 2 := by
    refine sum_le_sum fun t ht ↦ ?_
    have hγ1 := optEMAMGamma_le_one hτ1 sg x₁ (fun j ↦ ξ j ω) θ ε βFix t
    exact (mul_le_mul hγ1 (pow_le_pow_left₀ (norm_nonneg _) (hω t (mem_Icc.mp ht).2) 2)
      (sq_nonneg _) zero_le_one).trans_eq (one_mul _)
  exact hsum.trans_eq (by simp [Nat.card_Icc, nsmul_eq_mul])

private lemma integral_optEMAMU_le {mΩ : MeasurableSpace Ω} [MeasurableSpace Ξ]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ} {D : Measure Ξ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {L : ℝ} (hf : Optimization.IsLipschitzGrad L f)
    {sg : EuclideanSpace ℝ (Fin n) → Ξ → EuclideanSpace ℝ (Fin n)} {σ gHat : ℝ}
    (hσ : IsStochGradOracle f sg D σ) (x₁ : EuclideanSpace ℝ (Fin n)) {ξ : ℕ → Ω → Ξ}
    (hIID : IsAdaptedIIDNoise ξ ℱ μ D) {θ ε βFix τ : ℝ} (hθ : 0 < θ) (hε : 0 < ε)
    (hβ0 : 0 ≤ βFix) (hβ1 : βFix ≤ 1) (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1)
    (hBG : HasBoundedStochGrad
      (fun t ω ↦ optEMAMG sg x₁ (fun j ↦ ξ j ω) θ ε βFix τ t) μ gHat) (T : ℕ) :
    ∫ ω, optEMAMU f sg x₁ (fun j ↦ ξ j ω) θ ε βFix τ T ∂μ ≤
      optEMAMCc L θ ε τ gHat * Real.log (Real.exp 1 + (T : ℝ)) :=
  (integral_sum_Icc_optEMAMGamma_mul_s_sq_le_alpha hf hσ x₁ hIID θ ε βFix hτ0 hτ1 hBG T).trans
    (integral_sum_Icc_optEMAMAlpha_mul_s_sq_le hf hσ x₁ hIID hθ hε hβ0 hβ1 hτ0 hτ1 hBG T)

/-- **Lemma `lemma:M:U2` (Squared Weighted Tracking Error)**:
for `U_T := ∑ t ∈ Icc 1 T, γ_t * ‖s_t‖^2` and all `T : ℕ`,
`E[U_T^2] ≤ C_u * log(e + T)^2`. -/
theorem integral_optEMAMU_sq_le {mΩ : MeasurableSpace Ω} [MeasurableSpace Ξ]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ} {D : Measure Ξ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {L : ℝ} (hf : Optimization.IsLipschitzGrad L f)
    {sg : EuclideanSpace ℝ (Fin n) → Ξ → EuclideanSpace ℝ (Fin n)} {σ gHat : ℝ}
    (hσ : IsStochGradOracle f sg D σ) (x₁ : EuclideanSpace ℝ (Fin n)) {ξ : ℕ → Ω → Ξ}
    (hIID : IsAdaptedIIDNoise ξ ℱ μ D) {θ ε βFix τ : ℝ} (hθ : 0 < θ) (hε : 0 < ε)
    (hβ0 : 0 ≤ βFix) (hβ1 : βFix ≤ 1) (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1)
    (hBG : HasBoundedStochGrad
      (fun t ω ↦ optEMAMG sg x₁ (fun j ↦ ξ j ω) θ ε βFix τ t) μ gHat) (T : ℕ) :
    ∫ ω, optEMAMU f sg x₁ (fun j ↦ ξ j ω) θ ε βFix τ T ^ 2 ∂μ ≤
      optEMAMCu L θ ε τ gHat * Real.log (Real.exp 1 + (T : ℝ)) ^ 2 := by
  have hsg := (isStochGradOracle_iff.mp hσ).2.1
  have hξ := (isAdaptedIIDNoise_iff.mp hIID).1
  have hgHat := (hasBoundedStochGrad_iff.mp hBG).1
  let U s ω := optEMAMU f sg x₁ (fun j ↦ ξ j ω) θ ε βFix τ s
  let B s ω := optEMAMB sg x₁ (fun j ↦ ξ j ω) L θ ε βFix τ gHat s
  let α s ω := optEMAMAlpha sg x₁ (fun j ↦ ξ j ω) θ ε βFix τ s
  let γ s ω := optEMAMGamma sg x₁ (fun j ↦ ξ j ω) θ ε βFix τ s
  let st s ω := optEMAMS f sg x₁ (fun j ↦ ξ j ω) θ ε βFix τ s
  have hU_meas (s : ℕ) : Measurable[ℱ s] (U s) := measurable_optEMAMU hf hsg x₁ hξ θ ε βFix τ s
  have hU_int (s : ℕ) : Integrable (U s) μ :=
    integrable_of_meas_ae_norm_le (ℱ.le s) (hU_meas s) ((s : ℝ) * (2 * gHat) ^ 2)
      ((ae_optEMAMU_le hσ x₁ hIID θ ε βFix hτ0 hτ1 hBG s).mono fun ω hω ↦ by
        rw [Real.norm_of_nonneg (optEMAMU_nonneg f sg x₁ _ θ ε βFix hτ0 s)]
        exact hω)
  have hI_Uγs (t : ℕ) : Integrable (fun ω ↦ U (t - 1) ω * γ t ω * ‖st t ω‖ ^ 2) μ := by
    have hU_t : Measurable[ℱ t] (U (t - 1)) :=
      (hU_meas (t - 1)).mono (ℱ.mono (Nat.sub_le t 1)) le_rfl
    have hγ_t : Measurable[ℱ t] (γ t) :=
      (optEMAM_measurable_all hsg x₁ hξ θ ε βFix τ t).2.2.2.2.2.2.2.1
    have hst_cur : Measurable[ℱ t] (fun ω ↦ ‖st t ω‖ ^ 2) :=
      (continuous_norm.measurable.comp
        (measurable_optEMAMS hf hsg x₁ hξ θ ε βFix τ t)).pow_const 2
    refine integrable_of_meas_ae_norm_le (ℱ.le t) ((hU_t.mul hγ_t).mul hst_cur)
      (((t - 1 : ℕ) : ℝ) * (2 * gHat) ^ 2 * (2 * gHat) ^ 2) ?_
    filter_upwards [ae_optEMAMU_le hσ x₁ hIID θ ε βFix hτ0 hτ1 hBG (t - 1),
      ae_norm_optEMAMS_le hσ x₁ hIID θ ε βFix hτ0 hτ1 hBG t] with ω hUω hsω
    have hUnn := optEMAMU_nonneg f sg x₁ (fun j ↦ ξ j ω) θ ε βFix hτ0 (t - 1)
    have hγ0 := (optEMAMGamma_pos hτ0 sg x₁ (fun j ↦ ξ j ω) θ ε βFix t).le
    have hγ1 := optEMAMGamma_le_one hτ1 sg x₁ (fun j ↦ ξ j ω) θ ε βFix t
    have hss := pow_le_pow_left₀ (norm_nonneg _) hsω 2
    rw [Real.norm_of_nonneg (by positivity)]
    exact (mul_le_mul (mul_le_of_le_one_right hUnn hγ1) hss (sq_nonneg _) hUnn).trans
      (mul_le_mul_of_nonneg_right hUω (by positivity))
  have hI_UB (t : ℕ) (ht : 1 ≤ t) : Integrable (fun ω ↦ U (t - 1) ω * B t ω) μ := by
    have hU_t : Measurable[ℱ t] (U (t - 1)) :=
      (hU_meas (t - 1)).mono (ℱ.mono (Nat.sub_le t 1)) le_rfl
    have hB_t : Measurable[ℱ t] (B t) := measurable_optEMAMB hsg x₁ hξ L θ ε βFix τ gHat t
    let CU : ℝ := ((t - 1 : ℕ) : ℝ) * (2 * gHat) ^ 2
    let CB : ℝ := optEMAMCb L θ ε τ gHat * Real.log (Real.exp 1 + (t : ℝ))
    have hCU : 0 ≤ CU := by positivity
    refine integrable_of_meas_ae_norm_le (ℱ.le t) (hU_t.mul hB_t) (CU * CB) ?_
    filter_upwards [ae_optEMAMU_le hσ x₁ hIID θ ε βFix hτ0 hτ1 hBG (t - 1),
      ae_sum_Icc_optEMAMB_le x₁ ξ L θ ε βFix hτ0 hτ1 hBG t] with ω hUω hBω
    have hUnn := optEMAMU_nonneg f sg x₁ (fun j ↦ ξ j ω) θ ε βFix hτ0 (t - 1)
    have hBnn := optEMAMB_nonneg sg x₁ (fun j ↦ ξ j ω) L θ ε βFix hτ0 hgHat.le t
    have hBt : B t ω ≤ ∑ i ∈ Icc 1 t, B i ω := single_le_sum
      (fun i _ ↦ optEMAMB_nonneg sg x₁ (fun j ↦ ξ j ω) L θ ε βFix hτ0 hgHat.le i)
      (mem_Icc.mpr ⟨ht, le_rfl⟩)
    rw [Real.norm_of_nonneg (mul_nonneg hUnn hBnn)]
    exact mul_le_mul hUω (hBt.trans hBω) hBnn hCU
  have hI_sp (t : ℕ) :
      Integrable (fun ω ↦ (U (t - 1) ω * (1 - α t ω / 4)) * ‖st (t - 1) ω‖ ^ 2) μ := by
    have hU_t : Measurable[ℱ t] (U (t - 1)) :=
      (hU_meas (t - 1)).mono (ℱ.mono (Nat.sub_le t 1)) le_rfl
    have hα_t : Measurable[ℱ t] (α t) :=
      (optEMAM_measurable_all hsg x₁ hξ θ ε βFix τ t).2.2.2.2.2.2.1
    have hst_prev : Measurable[ℱ t] (fun ω ↦ ‖st (t - 1) ω‖ ^ 2) :=
      ((continuous_norm.measurable.comp
        (measurable_optEMAMS hf hsg x₁ hξ θ ε βFix τ (t - 1))).mono
        (ℱ.mono (Nat.sub_le t 1)) le_rfl).pow_const 2
    let CU : ℝ := ((t - 1 : ℕ) : ℝ) * (2 * gHat) ^ 2
    let CS : ℝ := (2 * gHat) ^ 2
    have hCU : 0 ≤ CU := by positivity
    refine integrable_of_meas_ae_norm_le (ℱ.le t)
      ((hU_t.mul (measurable_const.sub (hα_t.div_const 4))).mul hst_prev) (CU * CS) ?_
    filter_upwards [ae_optEMAMU_le hσ x₁ hIID θ ε βFix hτ0 hτ1 hBG (t - 1),
      ae_norm_optEMAMS_le hσ x₁ hIID θ ε βFix hτ0 hτ1 hBG (t - 1)] with ω hUω hsω
    have hUnn := optEMAMU_nonneg f sg x₁ (fun j ↦ ξ j ω) θ ε βFix hτ0 (t - 1)
    have h1a0 : 0 ≤ 1 - α t ω / 4 := by
      linarith [optEMAMAlpha_le_one hτ1 sg x₁ (fun j ↦ ξ j ω) θ ε βFix t]
    have h1a1 : 1 - α t ω / 4 ≤ 1 := by
      linarith [optEMAMAlpha_pos hτ0 sg x₁ (fun j ↦ ξ j ω) θ ε βFix t]
    have hss := pow_le_pow_left₀ (norm_nonneg _) hsω 2
    rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg hUnn h1a0) (sq_nonneg _))]
    exact mul_le_mul ((mul_le_of_le_one_right hUnn h1a1).trans hUω) hss (sq_nonneg _) hCU
  have hI_sc (t : ℕ) :
      Integrable (fun ω ↦ (U (t - 1) ω * (1 - α t ω / 4)) * ‖st t ω‖ ^ 2) μ := by
    have hU_t : Measurable[ℱ t] (U (t - 1)) :=
      (hU_meas (t - 1)).mono (ℱ.mono (Nat.sub_le t 1)) le_rfl
    have hα_t : Measurable[ℱ t] (α t) :=
      (optEMAM_measurable_all hsg x₁ hξ θ ε βFix τ t).2.2.2.2.2.2.1
    have hst_cur : Measurable[ℱ t] (fun ω ↦ ‖st t ω‖ ^ 2) :=
      (continuous_norm.measurable.comp
        (measurable_optEMAMS hf hsg x₁ hξ θ ε βFix τ t)).pow_const 2
    let CU : ℝ := ((t - 1 : ℕ) : ℝ) * (2 * gHat) ^ 2
    let CS : ℝ := (2 * gHat) ^ 2
    have hCU : 0 ≤ CU := by positivity
    refine integrable_of_meas_ae_norm_le (ℱ.le t)
      ((hU_t.mul (measurable_const.sub (hα_t.div_const 4))).mul hst_cur) (CU * CS) ?_
    filter_upwards [ae_optEMAMU_le hσ x₁ hIID θ ε βFix hτ0 hτ1 hBG (t - 1),
      ae_norm_optEMAMS_le hσ x₁ hIID θ ε βFix hτ0 hτ1 hBG t] with ω hUω hsω
    have hUnn := optEMAMU_nonneg f sg x₁ (fun j ↦ ξ j ω) θ ε βFix hτ0 (t - 1)
    have h1a0 : 0 ≤ 1 - α t ω / 4 := by
      linarith [optEMAMAlpha_le_one hτ1 sg x₁ (fun j ↦ ξ j ω) θ ε βFix t]
    have h1a1 : 1 - α t ω / 4 ≤ 1 := by
      linarith [optEMAMAlpha_pos hτ0 sg x₁ (fun j ↦ ξ j ω) θ ε βFix t]
    have hss := pow_le_pow_left₀ (norm_nonneg _) hsω 2
    rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg hUnn h1a0) (sq_nonneg _))]
    exact mul_le_mul ((mul_le_of_le_one_right hUnn h1a1).trans hUω) hss (sq_nonneg _) hCU
  have hI_diff (t : ℕ) : Integrable
      (fun ω ↦ (U (t - 1) ω * (1 - α t ω / 4)) * (‖st (t - 1) ω‖ ^ 2 - ‖st t ω‖ ^ 2)) μ :=
    ((hI_sp t).sub (hI_sc t)).congr (ae_of_all _ fun _ ↦ (mul_sub ..).symm)
  have hstep (t : ℕ) (ht : 1 ≤ t) :
      ∫ ω, U (t - 1) ω * γ t ω * ‖st t ω‖ ^ 2 ∂μ ≤
        4 * ∫ ω, U (t - 1) ω * B t ω ∂μ +
          4 * ∫ ω, (U (t - 1) ω * (1 - α t ω / 4)) * (‖st (t - 1) ω‖ ^ 2 - ‖st t ω‖ ^ 2) ∂μ := by
    have hrec := integral_mul_optEMAMS_sq_le hf hσ x₁ hIID hθ hε hβ0 hβ1 hτ0 hτ1 hBG ht
      (H := U (t - 1)) (hU_meas (t - 1))
      (ae_of_all _ fun ω ↦ optEMAMU_nonneg f sg x₁ _ θ ε βFix hτ0 (t - 1)) (hU_int (t - 1))
    have hU_bd := ae_optEMAMU_le hσ x₁ hIID θ ε βFix hτ0 hτ1 hBG (t - 1)
    have hst_bd := ae_norm_optEMAMS_le hσ x₁ hIID θ ε βFix hτ0 hτ1 hBG t
    have hU_t : Measurable[ℱ t] (U (t - 1)) :=
      (hU_meas (t - 1)).mono (ℱ.mono (Nat.sub_le t 1)) le_rfl
    have hα_t : Measurable[ℱ t] (α t) :=
      (optEMAM_measurable_all hsg x₁ hξ θ ε βFix τ t).2.2.2.2.2.2.1
    have hst_cur : Measurable[ℱ t] (fun ω ↦ ‖st t ω‖ ^ 2) :=
      (continuous_norm.measurable.comp
        (measurable_optEMAMS hf hsg x₁ hξ θ ε βFix τ t)).pow_const 2
    let CU : ℝ := ((t - 1 : ℕ) : ℝ) * (2 * gHat) ^ 2
    let CS : ℝ := (2 * gHat) ^ 2
    have hCU : 0 ≤ CU := by positivity
    have hI_s : Integrable (fun ω ↦ U (t - 1) ω * ‖st t ω‖ ^ 2) μ := by
      refine integrable_of_meas_ae_norm_le (ℱ.le t) (hU_t.mul hst_cur) (CU * CS) ?_
      filter_upwards [hU_bd, hst_bd] with ω hUω hsω
      have hUnn := optEMAMU_nonneg f sg x₁ (fun j ↦ ξ j ω) θ ε βFix hτ0 (t - 1)
      have hss := pow_le_pow_left₀ (norm_nonneg _) hsω 2
      rw [Real.norm_of_nonneg (by positivity)]
      exact mul_le_mul hUω hss (sq_nonneg _) hCU
    have hI_α : Integrable (fun ω ↦ U (t - 1) ω * α t ω * ‖st t ω‖ ^ 2) μ := by
      refine integrable_of_meas_ae_norm_le (ℱ.le t) ((hU_t.mul hα_t).mul hst_cur)
        (CU * CS) ?_
      filter_upwards [hU_bd, hst_bd] with ω hUω hsω
      have hUnn := optEMAMU_nonneg f sg x₁ (fun j ↦ ξ j ω) θ ε βFix hτ0 (t - 1)
      have hα0 := (optEMAMAlpha_pos hτ0 sg x₁ (fun j ↦ ξ j ω) θ ε βFix t).le
      have hα1 := optEMAMAlpha_le_one hτ1 sg x₁ (fun j ↦ ξ j ω) θ ε βFix t
      have hss := pow_le_pow_left₀ (norm_nonneg _) hsω 2
      rw [Real.norm_of_nonneg (by positivity)]
      exact (mul_le_mul (mul_le_of_le_one_right hUnn hα1) hss (sq_nonneg _) hUnn).trans
        (mul_le_mul_of_nonneg_right hUω (by positivity))
    have hrec_eq : ∫ ω, U (t - 1) ω * ((1 - optEMAMAlpha sg x₁ (fun j ↦ ξ j ω) θ ε βFix τ t / 4) *
          ‖optEMAMS f sg x₁ (fun j ↦ ξ j ω) θ ε βFix τ (t - 1)‖ ^ 2 +
          (3 * θ ^ 2 * L ^ 2 / ε ^ 2 * (1 + gHat) *
              (optEMAMGamma sg x₁ (fun j ↦ ξ j ω) θ ε βFix τ (t - 1) ^ 2 /
                optEMAMAlpha sg x₁ (fun j ↦ ξ j ω) θ ε βFix τ (t - 1)) *
            ‖optEMAMM sg x₁ (fun j ↦ ξ j ω) θ ε βFix τ (t - 1)‖ ^ 2 +
          (1 + gHat ^ 2 + 10 * gHat ^ 3) * (4 + 2 * gHat ^ 2) *
            (‖optEMAMG sg x₁ (fun j ↦ ξ j ω) θ ε βFix τ t‖ ^ 2 /
              (1 + ∑ i ∈ Icc 1 t, ‖optEMAMG sg x₁ (fun j ↦ ξ j ω) θ ε βFix τ i‖ ^ 2)))) ∂μ =
        ∫ ω, (U (t - 1) ω * (1 - α t ω / 4)) * ‖st (t - 1) ω‖ ^ 2 ∂μ +
          ∫ ω, U (t - 1) ω * B t ω ∂μ := by
      rw [← integral_add (hI_sp t) (hI_UB t ht)]
      refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
      dsimp only [U, B, α, γ, st]
      rw [optEMAMB_def, optEMAMLam1_def, optEMAMLam2_def, optEMAMGradEnergy_eq_sum]
      ring
    have hrec' : ∫ ω, U (t - 1) ω * ‖st t ω‖ ^ 2 ∂μ ≤
        ∫ ω, (U (t - 1) ω * (1 - α t ω / 4)) * ‖st (t - 1) ω‖ ^ 2 ∂μ +
          ∫ ω, U (t - 1) ω * B t ω ∂μ :=
      hrec.trans_eq hrec_eq
    have hsplit : ∫ ω, U (t - 1) ω * ‖st t ω‖ ^ 2 ∂μ =
        ∫ ω, (U (t - 1) ω * (1 - α t ω / 4)) * ‖st t ω‖ ^ 2 ∂μ +
          (1 / 4 : ℝ) * ∫ ω, U (t - 1) ω * α t ω * ‖st t ω‖ ^ 2 ∂μ := by
      rw [← integral_const_mul, ← integral_add (hI_sc t) (hI_α.const_mul (1 / 4))]
      exact integral_congr_ae (ae_of_all _ fun ω ↦ by ring)
    have hγα : ∫ ω, U (t - 1) ω * γ t ω * ‖st t ω‖ ^ 2 ∂μ ≤
        ∫ ω, U (t - 1) ω * α t ω * ‖st t ω‖ ^ 2 ∂μ :=
      integral_mono (hI_Uγs t) hI_α fun ω ↦ by
        have hUnn := optEMAMU_nonneg f sg x₁ (fun j ↦ ξ j ω) θ ε βFix hτ0 (t - 1)
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (optEMAMGamma_le_alpha ..) hUnn) (sq_nonneg _)
    have hdiff_int : ∫ ω, (U (t - 1) ω * (1 - α t ω / 4)) *
          (‖st (t - 1) ω‖ ^ 2 - ‖st t ω‖ ^ 2) ∂μ =
        ∫ ω, (U (t - 1) ω * (1 - α t ω / 4)) * ‖st (t - 1) ω‖ ^ 2 ∂μ -
          ∫ ω, (U (t - 1) ω * (1 - α t ω / 4)) * ‖st t ω‖ ^ 2 ∂μ := by
      rw [← integral_sub (hI_sp t) (hI_sc t)]
      exact integral_congr_ae (ae_of_all _ fun ω ↦ by ring)
    linarith
  have hU_int_T := hU_int T
  have hIU_T : ∫ ω, U T ω ∂μ ≤ optEMAMCc L θ ε τ gHat * Real.log (Real.exp 1 + (T : ℝ)) :=
    integral_optEMAMU_le hf hσ x₁ hIID hθ hε hβ0 hβ1 hτ0 hτ1 hBG T
  have hlog := one_le_log_exp_add (Nat.cast_nonneg T)
  have hCc := optEMAMCc_nonneg L θ ε τ hgHat.le
  have hCb := optEMAMCb_nonneg L θ ε τ hgHat.le
  have hTermI : ∫ ω, ∑ t ∈ Icc 1 T, U (t - 1) ω * B t ω ∂μ ≤
      optEMAMCb L θ ε τ gHat * optEMAMCc L θ ε τ gHat * Real.log (Real.exp 1 + (T : ℝ)) ^ 2 := by
    let CB : ℝ := optEMAMCb L θ ε τ gHat * Real.log (Real.exp 1 + (T : ℝ))
    have hCB : 0 ≤ CB := mul_nonneg hCb (zero_le_one.trans hlog.1)
    have hint1 : Integrable (fun ω ↦ ∑ t ∈ Icc 1 T, U (t - 1) ω * B t ω) μ :=
      integrable_finsetSum _ fun t ht ↦ hI_UB t (mem_Icc.mp ht).1
    have hmono : ∫ ω, ∑ t ∈ Icc 1 T, U (t - 1) ω * B t ω ∂μ ≤ ∫ ω, CB * U T ω ∂μ := by
      refine integral_mono_ae hint1 (hU_int_T.const_mul CB) ?_
      filter_upwards [ae_sum_Icc_optEMAMB_le x₁ ξ L θ ε βFix hτ0 hτ1 hBG T] with ω hBω
      have hUnn := optEMAMU_nonneg f sg x₁ (fun j ↦ ξ j ω) θ ε βFix hτ0 T
      have hs1 : ∑ t ∈ Icc 1 T, U (t - 1) ω * B t ω ≤ ∑ t ∈ Icc 1 T, U T ω * B t ω :=
        sum_le_sum fun t ht ↦ mul_le_mul_of_nonneg_right
          (optEMAMU_mono f sg x₁ (fun j ↦ ξ j ω) θ ε βFix hτ0
            ((Nat.sub_le t 1).trans (mem_Icc.mp ht).2))
          (optEMAMB_nonneg sg x₁ (fun j ↦ ξ j ω) L θ ε βFix hτ0 hgHat.le t)
      calc ∑ t ∈ Icc 1 T, U (t - 1) ω * B t ω
          ≤ U T ω * ∑ t ∈ Icc 1 T, B t ω := hs1.trans_eq (mul_sum ..).symm
        _ ≤ U T ω * CB := mul_le_mul_of_nonneg_left hBω hUnn
        _ = CB * U T ω := mul_comm _ _
    rw [integral_const_mul] at hmono
    exact hmono.trans ((mul_le_mul_of_nonneg_left hIU_T hCB).trans_eq (by dsimp [CB]; ring))
  have hTermII : ∫ ω, ∑ t ∈ Icc 1 T,
        (U (t - 1) ω * (1 - α t ω / 4)) * (‖st (t - 1) ω‖ ^ 2 - ‖st t ω‖ ^ 2) ∂μ ≤
      4 * gHat ^ 2 * optEMAMCc L θ ε τ gHat * Real.log (Real.exp 1 + (T : ℝ)) := by
    have hint1 : Integrable (fun ω ↦ ∑ t ∈ Icc 1 T,
        (U (t - 1) ω * (1 - α t ω / 4)) * (‖st (t - 1) ω‖ ^ 2 - ‖st t ω‖ ^ 2)) μ :=
      integrable_finsetSum _ fun t _ ↦ hI_diff t
    have hmono : ∫ ω, ∑ t ∈ Icc 1 T,
        (U (t - 1) ω * (1 - α t ω / 4)) * (‖st (t - 1) ω‖ ^ 2 - ‖st t ω‖ ^ 2) ∂μ ≤
        ∫ ω, (2 * gHat) ^ 2 * U T ω ∂μ := by
      refine integral_mono_ae hint1 (hU_int_T.const_mul ((2 * gHat) ^ 2)) ?_
      filter_upwards [ae_forall_le_norm_optEMAMS_le hσ x₁ hIID θ ε βFix hτ0 hτ1 hBG T] with
          ω hsω
      let Aω : ℕ → ℝ := fun t ↦ U (t - 1) ω * (1 - α t ω / 4)
      have hA_nn : ∀ t ∈ Icc 1 T, 0 ≤ Aω t := fun t _ ↦ mul_nonneg
        (optEMAMU_nonneg f sg x₁ (fun j ↦ ξ j ω) θ ε βFix hτ0 (t - 1))
        (by linarith [optEMAMAlpha_le_one hτ1 sg x₁ (fun j ↦ ξ j ω) θ ε βFix t])
      have hA_mono : ∀ t, 1 ≤ t → t < T → Aω t ≤ Aω (t + 1) := fun t _ _ ↦ by
        dsimp only [Aω]
        rw [Nat.add_sub_cancel]
        have h1a0 : 0 ≤ 1 - α t ω / 4 := by
          linarith [optEMAMAlpha_le_one hτ1 sg x₁ (fun j ↦ ξ j ω) θ ε βFix t]
        have hαm : α (t + 1) ω ≤ α t ω :=
          optEMAMAlpha_antitone hτ0 hτ1 sg x₁ (fun j ↦ ξ j ω) θ ε βFix t.le_succ
        exact mul_le_mul (optEMAMU_mono f sg x₁ (fun j ↦ ξ j ω) θ ε βFix hτ0 (Nat.sub_le t 1))
          (by linarith) h1a0 (optEMAMU_nonneg f sg x₁ (fun j ↦ ξ j ω) θ ε βFix hτ0 t)
      have hAT_nn : 0 ≤ Aω T := mul_nonneg
        (optEMAMU_nonneg f sg x₁ (fun j ↦ ξ j ω) θ ε βFix hτ0 (T - 1))
        (by linarith [optEMAMAlpha_le_one hτ1 sg x₁ (fun j ↦ ξ j ω) θ ε βFix T])
      have habel := sum_Icc_mul_sub_pred_le_mul_of_bdd (A := Aω) (r := fun t ↦ ‖st t ω‖ ^ 2)
        (T := T) (M := (2 * gHat) ^ 2) hA_nn hA_mono (sq_nonneg _) (sq_nonneg _)
        (fun t ht ↦ pow_le_pow_left₀ (norm_nonneg _) (hsω t ht) 2) hAT_nn
      have hAT_le : Aω T ≤ U T ω := by
        have h1 : 1 - α T ω / 4 ≤ 1 := by
          linarith [optEMAMAlpha_pos hτ0 sg x₁ (fun j ↦ ξ j ω) θ ε βFix T]
        exact (mul_le_of_le_one_right
          (optEMAMU_nonneg f sg x₁ (fun j ↦ ξ j ω) θ ε βFix hτ0 (T - 1)) h1).trans
          (optEMAMU_mono f sg x₁ (fun j ↦ ξ j ω) θ ε βFix hτ0 (Nat.sub_le T 1))
      exact habel.trans ((mul_le_mul_of_nonneg_right hAT_le (sq_nonneg _)).trans_eq (mul_comm _ _))
    rw [integral_const_mul] at hmono
    exact hmono.trans ((mul_le_mul_of_nonneg_left hIU_T (sq_nonneg _)).trans_eq (by ring))
  have hcross : ∫ ω, ∑ t ∈ Icc 1 T, U (t - 1) ω * γ t ω * ‖st t ω‖ ^ 2 ∂μ ≤
      (4 * optEMAMCb L θ ε τ gHat * optEMAMCc L θ ε τ gHat +
        16 * gHat ^ 2 * optEMAMCc L θ ε τ gHat) * Real.log (Real.exp 1 + (T : ℝ)) ^ 2 := by
    rw [integral_finsetSum _ fun t _ ↦ hI_Uγs t]
    have hsum : ∑ t ∈ Icc 1 T, ∫ ω, U (t - 1) ω * γ t ω * ‖st t ω‖ ^ 2 ∂μ ≤
        4 * ∫ ω, ∑ t ∈ Icc 1 T, U (t - 1) ω * B t ω ∂μ +
          4 * ∫ ω, ∑ t ∈ Icc 1 T,
            (U (t - 1) ω * (1 - α t ω / 4)) * (‖st (t - 1) ω‖ ^ 2 - ‖st t ω‖ ^ 2) ∂μ := by
      have h1 := sum_le_sum (s := Icc 1 T) fun t ht ↦ hstep t (mem_Icc.mp ht).1
      rw [sum_add_distrib, ← mul_sum, ← mul_sum,
        ← integral_finsetSum _ (fun t ht ↦ hI_UB t (mem_Icc.mp ht).1),
        ← integral_finsetSum _ (fun t _ ↦ hI_diff t)] at h1
      exact h1
    have hlog2 := mul_le_mul_of_nonneg_left hlog.2 (by positivity : 0 ≤ 16 * gHat ^ 2 *
      optEMAMCc L θ ε τ gHat)
    linarith [hsum, hTermI, hTermII, hlog2]
  have hU_sq_int : Integrable (fun ω ↦ U T ω ^ 2) μ := by
    refine integrable_of_meas_ae_norm_le (ℱ.le T) ((hU_meas T).pow_const 2)
      (((T : ℝ) * (2 * gHat) ^ 2) ^ 2) ?_
    filter_upwards [ae_optEMAMU_le hσ x₁ hIID θ ε βFix hτ0 hτ1 hBG T] with ω hω
    have hUnn := optEMAMU_nonneg f sg x₁ (fun j ↦ ξ j ω) θ ε βFix hτ0 T
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ hUnn hω 2
  have hcross_int : Integrable (fun ω ↦ ∑ t ∈ Icc 1 T, U (t - 1) ω * γ t ω * ‖st t ω‖ ^ 2) μ :=
    integrable_finsetSum _ fun t _ ↦ hI_Uγs t
  have hae_sq : (fun ω ↦ U T ω ^ 2) ≤ᵐ[μ] fun ω ↦
      4 * gHat ^ 2 * U T ω + 2 * ∑ t ∈ Icc 1 T, U (t - 1) ω * γ t ω * ‖st t ω‖ ^ 2 := by
    filter_upwards [ae_forall_le_norm_optEMAMS_le hσ x₁ hIID θ ε βFix hτ0 hτ1 hBG T] with ω hsω
    have hsq := sum_Icc_sq_eq (fun t ↦ γ t ω * ‖st t ω‖ ^ 2) T
    have hdiag : ∑ t ∈ Icc 1 T, (γ t ω * ‖st t ω‖ ^ 2) ^ 2 ≤ 4 * gHat ^ 2 * U T ω := by
      dsimp only [U]
      rw [optEMAMU_def, mul_sum]
      refine sum_le_sum fun t ht ↦ ?_
      have hγ0 := (optEMAMGamma_pos hτ0 sg x₁ (fun j ↦ ξ j ω) θ ε βFix t).le
      have hγ1 := optEMAMGamma_le_one hτ1 sg x₁ (fun j ↦ ξ j ω) θ ε βFix t
      have hss := pow_le_pow_left₀ (norm_nonneg _) (hsω t (mem_Icc.mp ht).2) 2
      have h1 : (γ t ω * ‖st t ω‖ ^ 2) ^ 2 = (γ t ω * ‖st t ω‖ ^ 2) * (γ t ω * ‖st t ω‖ ^ 2) := by
        ring
      have h2 : γ t ω * ‖st t ω‖ ^ 2 ≤ 4 * gHat ^ 2 :=
        (mul_le_of_le_one_left (sq_nonneg _) hγ1).trans (hss.trans_eq (by ring))
      rw [h1]
      exact (mul_le_mul_of_nonneg_left h2 (mul_nonneg hγ0 (sq_nonneg _))).trans_eq (by ring)
    have hcross_eq : ∑ t ∈ Icc 1 T, (∑ i ∈ Icc 1 (t - 1), γ i ω * ‖st i ω‖ ^ 2) *
        (γ t ω * ‖st t ω‖ ^ 2) = ∑ t ∈ Icc 1 T, U (t - 1) ω * γ t ω * ‖st t ω‖ ^ 2 :=
      sum_congr rfl fun t _ ↦ by dsimp only [U]; rw [optEMAMU_def, mul_assoc]
    have hlhs : U T ω ^ 2 = ∑ t ∈ Icc 1 T, (γ t ω * ‖st t ω‖ ^ 2) ^ 2 +
        2 * ∑ t ∈ Icc 1 T, U (t - 1) ω * γ t ω * ‖st t ω‖ ^ 2 := by
      dsimp only [U]
      rw [optEMAMU_def, hsq, hcross_eq]
    linarith
  have hint_rhs : Integrable (fun ω ↦
      4 * gHat ^ 2 * U T ω + 2 * ∑ t ∈ Icc 1 T, U (t - 1) ω * γ t ω * ‖st t ω‖ ^ 2) μ :=
    (hU_int_T.const_mul _).add (hcross_int.const_mul 2)
  have hE := integral_mono_ae hU_sq_int hint_rhs hae_sq
  have hE_eq : ∫ ω, 4 * gHat ^ 2 * U T ω +
        2 * ∑ t ∈ Icc 1 T, U (t - 1) ω * γ t ω * ‖st t ω‖ ^ 2 ∂μ =
      4 * gHat ^ 2 * ∫ ω, U T ω ∂μ +
        2 * ∫ ω, ∑ t ∈ Icc 1 T, U (t - 1) ω * γ t ω * ‖st t ω‖ ^ 2 ∂μ := by
    rw [integral_add (hU_int_T.const_mul _) (hcross_int.const_mul 2), integral_const_mul,
      integral_const_mul]
  rw [hE_eq] at hE
  have h1 := mul_le_mul_of_nonneg_left hIU_T (by positivity : 0 ≤ 4 * gHat ^ 2)
  have h2 := mul_le_mul_of_nonneg_left hlog.2 (by positivity :
    0 ≤ 4 * gHat ^ 2 * optEMAMCc L θ ε τ gHat)
  rw [optEMAMCu_def]
  change ∫ ω, U T ω ^ 2 ∂μ ≤ _
  linarith

end SquaredTrackingError

/-! ### Weighted momentum-energy bridge (`lemma:M:weighted:m`) -/

section MomentumEnergyBridge

variable {n : ℕ} {Ω Ξ : Type*}

/-- Weighted momentum-energy accumulation `W_T := ∑ t ∈ Icc 1 T, γ_t * ‖m_t‖^2`. -/
def optEMAMW (sg : EuclideanSpace ℝ (Fin n) → Ξ → EuclideanSpace ℝ (Fin n))
    (x₁ : EuclideanSpace ℝ (Fin n)) (ξ : ℕ → Ξ) (θ ε βFix τ : ℝ) (T : ℕ) : ℝ :=
  ∑ t ∈ Finset.Icc 1 T,
    optEMAMGamma sg x₁ ξ θ ε βFix τ t * ‖optEMAMM sg x₁ ξ θ ε βFix τ t‖ ^ 2

/-- Definitional unfolding of `optEMAMW`. -/
theorem optEMAMW_def (sg : EuclideanSpace ℝ (Fin n) → Ξ → EuclideanSpace ℝ (Fin n))
    (x₁ : EuclideanSpace ℝ (Fin n)) (ξ : ℕ → Ξ) (θ ε βFix τ : ℝ) (T : ℕ) :
    optEMAMW sg x₁ ξ θ ε βFix τ T = ∑ t ∈ Finset.Icc 1 T,
      optEMAMGamma sg x₁ ξ θ ε βFix τ t * ‖optEMAMM sg x₁ ξ θ ε βFix τ t‖ ^ 2 := by
  rfl

@[simp]
theorem optEMAMW_zero (sg : EuclideanSpace ℝ (Fin n) → Ξ → EuclideanSpace ℝ (Fin n))
    (x₁ : EuclideanSpace ℝ (Fin n)) (ξ : ℕ → Ξ) (θ ε βFix τ : ℝ) :
    optEMAMW sg x₁ ξ θ ε βFix τ 0 = 0 := by
  simp [optEMAMW_def]

/-- Nonnegativity of `optEMAMW` for `0 ≤ τ`. -/
theorem optEMAMW_nonneg (sg : EuclideanSpace ℝ (Fin n) → Ξ → EuclideanSpace ℝ (Fin n))
    (x₁ : EuclideanSpace ℝ (Fin n)) (ξ : ℕ → Ξ) (θ ε βFix : ℝ) {τ : ℝ} (hτ0 : 0 ≤ τ)
    (T : ℕ) : 0 ≤ optEMAMW sg x₁ ξ θ ε βFix τ T := by
  rw [optEMAMW_def]
  exact sum_nonneg fun t _ ↦ mul_nonneg (optEMAMGamma_pos hτ0 sg x₁ ξ θ ε βFix t).le (sq_nonneg _)

/-- **Lemma `lemma:M:weighted:m` (Weighted Momentum-Energy Bridge)**:
for all `T : ℕ`, `E[α_T * M_T] ≤ C_v * log(e + T)^2`. -/
theorem integral_optEMAMAlpha_mul_MNormSum_le {mΩ : MeasurableSpace Ω} [MeasurableSpace Ξ]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ} {D : Measure Ξ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {L : ℝ} (hf : Optimization.IsLipschitzGrad L f)
    {fStar : ℝ} (hfF : IsLowerBounded f fStar)
    {sg : EuclideanSpace ℝ (Fin n) → Ξ → EuclideanSpace ℝ (Fin n)} {σ gHat : ℝ}
    (hσ : IsStochGradOracle f sg D σ) (x₁ : EuclideanSpace ℝ (Fin n)) {ξ : ℕ → Ω → Ξ}
    (hIID : IsAdaptedIIDNoise ξ ℱ μ D) {θ ε βFix τ : ℝ} (hθ : 0 < θ) (hε0 : 0 < ε)
    (hε1 : ε ≤ 1) (hβ0 : 0 ≤ βFix) (hβ1 : βFix ≤ 1) (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1)
    (hBG : HasBoundedStochGrad
      (fun t ω ↦ optEMAMG sg x₁ (fun j ↦ ξ j ω) θ ε βFix τ t) μ gHat) (T : ℕ) :
    ∫ ω, optEMAMAlpha sg x₁ (fun j ↦ ξ j ω) θ ε βFix τ T *
        optEMAMMNormSum sg x₁ (fun j ↦ ξ j ω) θ ε βFix τ T ∂μ ≤
      optEMAMCv (f x₁) fStar L θ ε τ gHat * Real.log (Real.exp 1 + (T : ℝ)) ^ 2 := by
  have hsg := (isStochGradOracle_iff.mp hσ).2.1
  have hξ := (isAdaptedIIDNoise_iff.mp hIID).1
  have hgHat := (hasBoundedStochGrad_iff.mp hBG).1
  cases T with
  | zero =>
    simp only [optEMAMMNormSum_eq, optEMAMNormSum_zero, mul_zero, integral_zero, Nat.cast_zero,
      add_zero, Real.log_exp, one_pow, mul_one]
    exact optEMAMCv_nonneg (isLowerBounded_iff.mp hfF x₁) hf.nonneg hθ.le ε τ hgHat.le
  | succ K =>
    let T := K + 1
    let x s ω := optEMAMX sg x₁ (fun j ↦ ξ j ω) θ ε βFix τ s
    let m s ω := optEMAMM sg x₁ (fun j ↦ ξ j ω) θ ε βFix τ s
    let α s ω := optEMAMAlpha sg x₁ (fun j ↦ ξ j ω) θ ε βFix τ s
    let γ s ω := optEMAMGamma sg x₁ (fun j ↦ ξ j ω) θ ε βFix τ s
    let st s ω := optEMAMS f sg x₁ (fun j ↦ ξ j ω) θ ε βFix τ s
    let W ω := optEMAMW sg x₁ (fun j ↦ ξ j ω) θ ε βFix τ T
    let U ω := optEMAMU f sg x₁ (fun j ↦ ξ j ω) θ ε βFix τ T
    let D ω := ∑ t ∈ Icc 1 T, γ t ω ^ 2 * ‖m t ω‖ ^ 2
    let M ω := optEMAMMNormSum sg x₁ (fun j ↦ ξ j ω) θ ε βFix τ T
    let c₀ : ℝ := θ / (2 * (1 + gHat))
    let c₁ : ℝ := θ / (2 * ε ^ 2) * (1 + gHat)
    let c₂ : ℝ := L * θ ^ 2 / (2 * ε ^ 2)
    have hc₀_pos : 0 < c₀ := by dsimp [c₀]; positivity
    have hc₁_nn : 0 ≤ c₁ := by dsimp [c₁]; positivity
    have hc₂_nn : 0 ≤ c₂ := by have := hf.nonneg; dsimp [c₂]; positivity
    have hW_meas : Measurable[ℱ T] W := by
      simp only [W, optEMAMW_def]
      exact Finset.measurable_sum _ fun t ht ↦
        ((optEMAM_measurable_all hsg x₁ hξ θ ε βFix τ t).2.2.2.2.2.2.2.1.mono
          (ℱ.mono (mem_Icc.mp ht).2) le_rfl).mul
          (((continuous_norm.measurable.comp
            (optEMAM_measurable_all hsg x₁ hξ θ ε βFix τ t).2.1).mono
            (ℱ.mono (mem_Icc.mp ht).2) le_rfl).pow_const 2)
    have hW_ae_bd : ∀ᵐ ω ∂μ, W ω ≤ (T : ℝ) * gHat ^ 2 := by
      filter_upwards [ae_forall_le_norm_optEMAMM_le x₁ ξ θ ε βFix hτ0 hτ1 hBG T] with ω hmω
      dsimp only [W]
      rw [optEMAMW_def]
      have hsum : ∑ t ∈ Icc 1 T, γ t ω * ‖m t ω‖ ^ 2 ≤ ∑ _t ∈ Icc 1 T, gHat ^ 2 := by
        refine sum_le_sum fun t ht ↦ ?_
        exact (mul_le_mul (optEMAMGamma_le_one hτ1 sg x₁ (fun j ↦ ξ j ω) θ ε βFix t)
          (pow_le_pow_left₀ (norm_nonneg _) (hmω t (mem_Icc.mp ht).2) 2)
          (sq_nonneg _) zero_le_one).trans_eq (one_mul _)
      exact hsum.trans_eq (by simp [Nat.card_Icc, nsmul_eq_mul])
    have hW_int : Integrable W μ :=
      integrable_of_meas_ae_norm_le (ℱ.le T) hW_meas ((T : ℝ) * gHat ^ 2)
        (hW_ae_bd.mono fun ω hω ↦ by
          rw [Real.norm_of_nonneg (optEMAMW_nonneg sg x₁ (fun j ↦ ξ j ω) θ ε βFix hτ0 T)]
          exact hω)
    have hW_sq_int : Integrable (fun ω ↦ W ω ^ 2) μ :=
      integrable_of_meas_ae_norm_le (ℱ.le T) (hW_meas.pow_const 2) (((T : ℝ) * gHat ^ 2) ^ 2)
        (hW_ae_bd.mono fun ω hω ↦ by
          rw [Real.norm_of_nonneg (sq_nonneg _)]
          exact pow_le_pow_left₀ (optEMAMW_nonneg sg x₁ (fun j ↦ ξ j ω) θ ε βFix hτ0 T) hω 2)
    have hU_meas : Measurable[ℱ T] U := measurable_optEMAMU hf hsg x₁ hξ θ ε βFix τ T
    have hU_ae_bd : ∀ᵐ ω ∂μ, U ω ≤ (T : ℝ) * (2 * gHat) ^ 2 :=
      ae_optEMAMU_le hσ x₁ hIID θ ε βFix hτ0 hτ1 hBG T
    have hU_int : Integrable U μ :=
      integrable_of_meas_ae_norm_le (ℱ.le T) hU_meas ((T : ℝ) * (2 * gHat) ^ 2)
        (hU_ae_bd.mono fun ω hω ↦ by
          rw [Real.norm_of_nonneg (optEMAMU_nonneg f sg x₁ (fun j ↦ ξ j ω) θ ε βFix hτ0 T)]
          exact hω)
    have hU_sq_int : Integrable (fun ω ↦ U ω ^ 2) μ :=
      integrable_of_meas_ae_norm_le (ℱ.le T) (hU_meas.pow_const 2)
        (((T : ℝ) * (2 * gHat) ^ 2) ^ 2)
        (hU_ae_bd.mono fun ω hω ↦ by
          rw [Real.norm_of_nonneg (sq_nonneg _)]
          exact pow_le_pow_left₀ (optEMAMU_nonneg f sg x₁ (fun j ↦ ξ j ω) θ ε βFix hτ0 T) hω 2)
    have hD_meas : Measurable[ℱ T] D := Finset.measurable_sum _ fun t ht ↦
      (((optEMAM_measurable_all hsg x₁ hξ θ ε βFix τ t).2.2.2.2.2.2.2.1.mono
        (ℱ.mono (mem_Icc.mp ht).2) le_rfl).pow_const 2).mul
        (((continuous_norm.measurable.comp
          (optEMAM_measurable_all hsg x₁ hξ θ ε βFix τ t).2.1).mono
          (ℱ.mono (mem_Icc.mp ht).2) le_rfl).pow_const 2)
    have hD_ae_bd := ae_sum_Icc_optEMAMGamma_sq_mul_m_sq_le x₁ ξ θ ε βFix hτ0 hτ1 hBG T
    have hD_int : Integrable D μ :=
      integrable_of_meas_ae_norm_le (ℱ.le T) hD_meas
        (optEMAMCd τ gHat * Real.log (Real.exp 1 + (T : ℝ)))
        (hD_ae_bd.mono fun ω hω ↦ by
          rw [Real.norm_of_nonneg (sum_nonneg fun _ _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _))]
          exact hω)
    have hq_meas : Measurable[ℱ T] (fun ω ↦ α T ω * M ω) :=
      (optEMAM_measurable_all hsg x₁ hξ θ ε βFix τ T).2.2.2.2.2.2.1.mul
        (optEMAM_measurable_all hsg x₁ hξ θ ε βFix τ T).2.2.2.2.2.1
    have hM_ae_bd : ∀ᵐ ω ∂μ, M ω ≤ (T : ℝ) * gHat ^ 2 := by
      filter_upwards [ae_forall_le_norm_optEMAMM_le x₁ ξ θ ε βFix hτ0 hτ1 hBG T] with ω hmω
      dsimp only [M]
      rw [optEMAMMNormSum_eq, optEMAMNormSum_eq_sum]
      simp_rw [← optEMAMM_eq]
      have hsum : ∑ t ∈ Icc 1 T, ‖optEMAMM sg x₁ (fun j ↦ ξ j ω) θ ε βFix τ t‖ ^ 2 ≤
          ∑ _t ∈ Icc 1 T, gHat ^ 2 :=
        sum_le_sum fun t ht ↦ pow_le_pow_left₀ (norm_nonneg _) (hmω t (mem_Icc.mp ht).2) 2
      exact hsum.trans_eq (by simp [Nat.card_Icc, nsmul_eq_mul])
    have hq_int : Integrable (fun ω ↦ α T ω * M ω) μ :=
      integrable_of_meas_ae_norm_le (ℱ.le T) hq_meas ((T : ℝ) * gHat ^ 2)
        (hM_ae_bd.mono fun ω hMω ↦ by
          have hα0 := (optEMAMAlpha_pos hτ0 sg x₁ (fun j ↦ ξ j ω) θ ε βFix T).le
          have hα1 := optEMAMAlpha_le_one hτ1 sg x₁ (fun j ↦ ξ j ω) θ ε βFix T
          have hMnn := optEMAMMNormSum_nonneg sg x₁ (fun j ↦ ξ j ω) θ ε βFix τ T
          rw [Real.norm_of_nonneg (mul_nonneg hα0 hMnn)]
          exact (mul_le_of_le_one_left hMnn hα1).trans hMω)
    have hdesc_all : ∀ᵐ ω ∂μ, ∀ t ∈ Icc 1 T,
        c₀ * γ t ω * ‖m t ω‖ ^ 2 + f (x (t + 1) ω) - f (x t ω) ≤
          c₁ * γ t ω * ‖st t ω‖ ^ 2 + c₂ * γ t ω ^ 2 * ‖m t ω‖ ^ 2 := by
      rw [ae_all_iff]
      intro t
      by_cases ht : t ∈ Icc 1 T
      · filter_upwards [ae_optEMAM_descent_ineq hf sg x₁ ξ hθ hε0 hε1 hβ0 hβ1 hτ0 hτ1 hBG t]
          with ω hω _
        exact hω.2
      · exact ae_of_all _ fun _ h ↦ (ht h).elim
    have hpath : ∀ᵐ ω ∂μ, W ω ≤ (1 / c₀) * ((f x₁ - fStar) + c₁ * U ω + c₂ * D ω) := by
      filter_upwards [hdesc_all] with ω hω
      have htele := sum_Icc_telescope_succ_sub (fun s ↦ f (x s ω)) (T := T)
      have hx1 : x 1 ω = x₁ := by dsimp only [x]; rw [optEMAMX_eq, optEMAX_one]
      rw [hx1] at htele
      have hsum_ineq := sum_le_sum hω
      have hlhs : ∑ t ∈ Icc 1 T, (c₀ * γ t ω * ‖m t ω‖ ^ 2 + f (x (t + 1) ω) - f (x t ω)) =
          c₀ * W ω + (f (x (T + 1) ω) - f x₁) := by
        simp_rw [add_sub_assoc]
        rw [sum_add_distrib, htele]
        dsimp only [W]
        rw [optEMAMW_def, mul_sum]
        congr 1
        refine sum_congr rfl fun t _ ↦ ?_
        ring
      have hrhs : ∑ t ∈ Icc 1 T, (c₁ * γ t ω * ‖st t ω‖ ^ 2 + c₂ * γ t ω ^ 2 * ‖m t ω‖ ^ 2) =
          c₁ * U ω + c₂ * D ω := by
        rw [sum_add_distrib]
        dsimp only [U, D, γ, st]
        rw [optEMAMU_def, mul_sum, mul_sum]
        simp_rw [mul_assoc]
      have hflow : fStar ≤ f (x (T + 1) ω) := isLowerBounded_iff.mp hfF _
      have hc0W : W ω * c₀ ≤ (f x₁ - fStar) + c₁ * U ω + c₂ * D ω := by linarith
      exact ((le_div_iff₀ hc₀_pos).mpr hc0W).trans_eq (by ring)
    have hlog := one_le_log_exp_add (Nat.cast_nonneg T)
    have hf1 : 0 ≤ f x₁ - fStar := sub_nonneg.mpr (isLowerBounded_iff.mp hfF x₁)
    have hCd : 0 ≤ optEMAMCd τ gHat := optEMAMCd_nonneg τ hgHat.le
    have hEU : ∫ ω, U ω ∂μ ≤ optEMAMCc L θ ε τ gHat * Real.log (Real.exp 1 + (T : ℝ)) :=
      integral_optEMAMU_le hf hσ x₁ hIID hθ hε0 hβ0 hβ1 hτ0 hτ1 hBG T
    have hEU_sq : ∫ ω, U ω ^ 2 ∂μ ≤
        optEMAMCu L θ ε τ gHat * Real.log (Real.exp 1 + (T : ℝ)) ^ 2 :=
      integral_optEMAMU_sq_le hf hσ x₁ hIID hθ hε0 hβ0 hβ1 hτ0 hτ1 hBG T
    have hED : ∫ ω, D ω ∂μ ≤ optEMAMCd τ gHat * Real.log (Real.exp 1 + (T : ℝ)) :=
      (integral_mono_ae hD_int (integrable_const _) hD_ae_bd).trans_eq
        (by simp only [integral_const, Measure.real_def, measure_univ, ENNReal.toReal_one,
          one_smul])
    have hint_lin : Integrable (fun ω ↦ (1 / c₀) * ((f x₁ - fStar) + c₁ * U ω + c₂ * D ω)) μ :=
      (((integrable_const _).add (hU_int.const_mul c₁)).add (hD_int.const_mul c₂)).const_mul _
    have hEW : ∫ ω, W ω ∂μ ≤
        optEMAMCw (f x₁) fStar L θ ε τ gHat * Real.log (Real.exp 1 + (T : ℝ)) := by
      have hmono := integral_mono_ae hW_int hint_lin hpath
      have h1 : ∫ ω, (f x₁ - fStar) + c₁ * U ω + c₂ * D ω ∂μ =
          ∫ ω, (f x₁ - fStar) + c₁ * U ω ∂μ + ∫ ω, c₂ * D ω ∂μ :=
        integral_add ((integrable_const _).add (hU_int.const_mul c₁)) (hD_int.const_mul c₂)
      have h2_int : ∫ ω, (f x₁ - fStar) + c₁ * U ω ∂μ =
          ∫ _ : Ω, (f x₁ - fStar) ∂μ + ∫ ω, c₁ * U ω ∂μ :=
        integral_add (integrable_const _) (hU_int.const_mul c₁)
      have hlin_eq : ∫ ω, (1 / c₀) * ((f x₁ - fStar) + c₁ * U ω + c₂ * D ω) ∂μ =
          (1 / c₀) * ((f x₁ - fStar) + c₁ * ∫ ω, U ω ∂μ + c₂ * ∫ ω, D ω ∂μ) := by
        rw [integral_const_mul, h1, h2_int, integral_const, integral_const_mul,
          integral_const_mul, Measure.real_def, measure_univ, ENNReal.toReal_one, one_smul]
      rw [hlin_eq] at hmono
      have hf1_log : f x₁ - fStar ≤ (f x₁ - fStar) * Real.log (Real.exp 1 + (T : ℝ)) :=
        le_mul_of_one_le_right hf1 hlog.1
      have h2 : (1 / c₀) * ((f x₁ - fStar) + c₁ * ∫ ω, U ω ∂μ + c₂ * ∫ ω, D ω ∂μ) ≤
          (1 / c₀) * ((f x₁ - fStar) * Real.log (Real.exp 1 + (T : ℝ)) +
            c₁ * (optEMAMCc L θ ε τ gHat * Real.log (Real.exp 1 + (T : ℝ))) +
            c₂ * (optEMAMCd τ gHat * Real.log (Real.exp 1 + (T : ℝ)))) := by
        have h1_c0 : 0 ≤ 1 / c₀ := by positivity
        gcongr
      refine hmono.trans (h2.trans_eq ?_)
      rw [optEMAMCw_def, optEMAMCf_def]
      dsimp only [c₀, c₁, c₂]
      ring
    have hpath_sq : ∀ᵐ ω ∂μ, W ω ^ 2 ≤ (3 / c₀ ^ 2) * ((f x₁ - fStar) ^ 2 +
        c₁ ^ 2 * U ω ^ 2 +
        c₂ ^ 2 * (optEMAMCd τ gHat * Real.log (Real.exp 1 + (T : ℝ))) ^ 2) := by
      filter_upwards [hpath, hD_ae_bd] with ω hWω hDω
      have hWnn := optEMAMW_nonneg sg x₁ (fun j ↦ ξ j ω) θ ε βFix hτ0 T
      have hDnn : 0 ≤ D ω := sum_nonneg fun _ _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _)
      have hsq1 : W ω ^ 2 ≤ ((1 / c₀) * ((f x₁ - fStar) + c₁ * U ω + c₂ * D ω)) ^ 2 :=
        pow_le_pow_left₀ hWnn hWω 2
      have hsq2 : ((f x₁ - fStar) + c₁ * U ω + c₂ * D ω) ^ 2 ≤
          3 * ((f x₁ - fStar) ^ 2 + (c₁ * U ω) ^ 2 + (c₂ * D ω) ^ 2) :=
        add_add_sq_le_three ..
      have hD_sq : D ω ^ 2 ≤ (optEMAMCd τ gHat * Real.log (Real.exp 1 + (T : ℝ))) ^ 2 :=
        pow_le_pow_left₀ hDnn hDω 2
      have h3c0 : 0 ≤ 3 / c₀ ^ 2 := by positivity
      have hpow_c0 : ((1 / c₀) * ((f x₁ - fStar) + c₁ * U ω + c₂ * D ω)) ^ 2 =
          (1 / c₀ ^ 2) * ((f x₁ - fStar) + c₁ * U ω + c₂ * D ω) ^ 2 := by ring
      have h3_eq : (1 / c₀ ^ 2) * (3 * ((f x₁ - fStar) ^ 2 + (c₁ * U ω) ^ 2 + (c₂ * D ω) ^ 2)) =
          (3 / c₀ ^ 2) * ((f x₁ - fStar) ^ 2 + c₁ ^ 2 * U ω ^ 2 + c₂ ^ 2 * D ω ^ 2) := by ring
      have hfin : (3 / c₀ ^ 2) * ((f x₁ - fStar) ^ 2 + c₁ ^ 2 * U ω ^ 2 + c₂ ^ 2 * D ω ^ 2) ≤
          (3 / c₀ ^ 2) * ((f x₁ - fStar) ^ 2 + c₁ ^ 2 * U ω ^ 2 +
            c₂ ^ 2 * (optEMAMCd τ gHat * Real.log (Real.exp 1 + (T : ℝ))) ^ 2) := by
        gcongr
      calc W ω ^ 2
          ≤ ((1 / c₀) * ((f x₁ - fStar) + c₁ * U ω + c₂ * D ω)) ^ 2 := hsq1
        _ = (1 / c₀ ^ 2) * ((f x₁ - fStar) + c₁ * U ω + c₂ * D ω) ^ 2 := hpow_c0
        _ ≤ (1 / c₀ ^ 2) * (3 * ((f x₁ - fStar) ^ 2 + (c₁ * U ω) ^ 2 + (c₂ * D ω) ^ 2)) :=
            mul_le_mul_of_nonneg_left hsq2 (by positivity)
        _ = (3 / c₀ ^ 2) * ((f x₁ - fStar) ^ 2 + c₁ ^ 2 * U ω ^ 2 + c₂ ^ 2 * D ω ^ 2) := h3_eq
        _ ≤ _ := hfin
    have hint_sq : Integrable (fun ω ↦ (3 / c₀ ^ 2) * ((f x₁ - fStar) ^ 2 +
        c₁ ^ 2 * U ω ^ 2 +
        c₂ ^ 2 * (optEMAMCd τ gHat * Real.log (Real.exp 1 + (T : ℝ))) ^ 2)) μ :=
      (((integrable_const _).add (hU_sq_int.const_mul _)).add (integrable_const _)).const_mul _
    have hEW_sq : ∫ ω, W ω ^ 2 ∂μ ≤ (3 / c₀ ^ 2) * ((f x₁ - fStar) ^ 2 +
        c₁ ^ 2 * optEMAMCu L θ ε τ gHat + c₂ ^ 2 * optEMAMCd τ gHat ^ 2) *
          Real.log (Real.exp 1 + (T : ℝ)) ^ 2 := by
      have hmono := integral_mono_ae hW_sq_int hint_sq hpath_sq
      have h1 : ∫ ω, (f x₁ - fStar) ^ 2 + c₁ ^ 2 * U ω ^ 2 +
            c₂ ^ 2 * (optEMAMCd τ gHat * Real.log (Real.exp 1 + (T : ℝ))) ^ 2 ∂μ =
          ∫ ω, (f x₁ - fStar) ^ 2 + c₁ ^ 2 * U ω ^ 2 ∂μ +
            ∫ _ : Ω, c₂ ^ 2 * (optEMAMCd τ gHat * Real.log (Real.exp 1 + (T : ℝ))) ^ 2 ∂μ :=
        integral_add ((integrable_const _).add (hU_sq_int.const_mul _)) (integrable_const _)
      have h2_int : ∫ ω, (f x₁ - fStar) ^ 2 + c₁ ^ 2 * U ω ^ 2 ∂μ =
          ∫ _ : Ω, (f x₁ - fStar) ^ 2 ∂μ + ∫ ω, c₁ ^ 2 * U ω ^ 2 ∂μ :=
        integral_add (integrable_const _) (hU_sq_int.const_mul _)
      have hsq_eq : ∫ ω, (3 / c₀ ^ 2) * ((f x₁ - fStar) ^ 2 + c₁ ^ 2 * U ω ^ 2 +
            c₂ ^ 2 * (optEMAMCd τ gHat * Real.log (Real.exp 1 + (T : ℝ))) ^ 2) ∂μ =
          (3 / c₀ ^ 2) * ((f x₁ - fStar) ^ 2 + c₁ ^ 2 * ∫ ω, U ω ^ 2 ∂μ +
            c₂ ^ 2 * (optEMAMCd τ gHat * Real.log (Real.exp 1 + (T : ℝ))) ^ 2) := by
        rw [integral_const_mul, h1, h2_int, integral_const_mul, integral_const, integral_const,
          Measure.real_def, measure_univ, ENNReal.toReal_one]
        simp_rw [one_smul]
      rw [hsq_eq] at hmono
      have hlog_sq_ge : 1 ≤ Real.log (Real.exp 1 + (T : ℝ)) ^ 2 := by nlinarith [hlog.1]
      have hf1_sq :
          (f x₁ - fStar) ^ 2 ≤ (f x₁ - fStar) ^ 2 * Real.log (Real.exp 1 + (T : ℝ)) ^ 2 :=
        le_mul_of_one_le_right (sq_nonneg _) hlog_sq_ge
      have hc0_sq : 0 ≤ 3 / c₀ ^ 2 := by positivity
      have h2 : (3 / c₀ ^ 2) * ((f x₁ - fStar) ^ 2 + c₁ ^ 2 * ∫ ω, U ω ^ 2 ∂μ +
            c₂ ^ 2 * (optEMAMCd τ gHat * Real.log (Real.exp 1 + (T : ℝ))) ^ 2) ≤
          (3 / c₀ ^ 2) * ((f x₁ - fStar) ^ 2 * Real.log (Real.exp 1 + (T : ℝ)) ^ 2 +
            c₁ ^ 2 * (optEMAMCu L θ ε τ gHat * Real.log (Real.exp 1 + (T : ℝ)) ^ 2) +
            c₂ ^ 2 * (optEMAMCd τ gHat * Real.log (Real.exp 1 + (T : ℝ))) ^ 2) := by
        gcongr
      exact hmono.trans (h2.trans_eq (by ring))
    have hq_pt : ∀ ω, α T ω * M ω ≤ 2 * W ω + 2 * W ω ^ 2 := fun ω ↦ by
      have hα_pos := optEMAMAlpha_pos hτ0 sg x₁ (fun j ↦ ξ j ω) θ ε βFix T
      have hM_nn := optEMAMMNormSum_nonneg sg x₁ (fun j ↦ ξ j ω) θ ε βFix τ T
      have hq_nn : 0 ≤ α T ω * M ω := mul_nonneg hα_pos.le hM_nn
      have hγM_le_W : γ T ω * M ω ≤ W ω := by
        dsimp only [W, M]
        rw [optEMAMW_def, optEMAMMNormSum_eq, optEMAMNormSum_eq_sum, mul_sum]
        simp_rw [← optEMAMM_eq]
        refine sum_le_sum fun t ht ↦ mul_le_mul_of_nonneg_right
          (optEMAMGamma_antitone hτ0 hτ1 sg x₁ (fun j ↦ ξ j ω) θ ε βFix (mem_Icc.mp ht).2)
          (sq_nonneg _)
      have hdiv_le_γM : (α T ω * M ω) / Real.sqrt (1 + α T ω * M ω) ≤ γ T ω * M ω := by
        dsimp only [γ, α, M, T]
        rw [optEMAMGamma_succ, optEMAMGammaRule_def, min_mul_of_nonneg _ _ hM_nn]
        set aT : ℝ := optEMAMAlpha sg x₁ (fun j ↦ ξ j ω) θ ε βFix τ (K + 1)
        set MT : ℝ := optEMAMMNormSum sg x₁ (fun j ↦ ξ j ω) θ ε βFix τ (K + 1)
        have hα1' : 0 ≤ aT := hα_pos.le
        have hα_le1 : aT ≤ 1 := optEMAMAlpha_le_one hτ1 sg x₁ (fun j ↦ ξ j ω) θ ε βFix (K + 1)
        have hq_nn' : 0 ≤ aT * MT := hq_nn
        refine le_min (div_le_self hq_nn' (Real.one_le_sqrt.mpr (by linarith))) ?_
        have hs1 : 0 < Real.sqrt (1 + aT * MT) := Real.sqrt_pos.mpr (by linarith)
        have hs2 : 0 < Real.sqrt (1 + MT) := Real.sqrt_pos.mpr (by linarith)
        rw [div_mul_eq_mul_div, div_le_div_iff₀ hs1 hs2]
        have hsqrt_le : Real.sqrt aT * Real.sqrt (1 + MT) ≤ Real.sqrt (1 + aT * MT) := by
          rw [← Real.sqrt_mul hα1']
          exact Real.sqrt_le_sqrt (by nlinarith)
        calc aT * MT * Real.sqrt (1 + MT)
            = (Real.sqrt aT * MT) * (Real.sqrt aT * Real.sqrt (1 + MT)) := by
              rw [mul_mul_mul_comm, Real.mul_self_sqrt hα1']; ring
          _ ≤ (Real.sqrt aT * MT) * Real.sqrt (1 + aT * MT) :=
              mul_le_mul_of_nonneg_left hsqrt_le (by positivity)
      exact le_two_mul_add_two_mul_sq_of_div_sqrt hq_nn (hdiv_le_γM.trans hγM_le_W)
    have hint_2W : Integrable (fun ω ↦ 2 * W ω + 2 * W ω ^ 2) μ :=
      (hW_int.const_mul 2).add (hW_sq_int.const_mul 2)
    have hE_q := integral_mono hq_int hint_2W hq_pt
    have h2W_eq : ∫ ω, 2 * W ω + 2 * W ω ^ 2 ∂μ =
        2 * ∫ ω, W ω ∂μ + 2 * ∫ ω, W ω ^ 2 ∂μ := by
      rw [integral_add (hW_int.const_mul 2) (hW_sq_int.const_mul 2), integral_const_mul,
        integral_const_mul]
    rw [h2W_eq] at hE_q
    have hCw : 0 ≤ optEMAMCw (f x₁) fStar L θ ε τ gHat :=
      optEMAMCw_nonneg (isLowerBounded_iff.mp hfF x₁) hf.nonneg hθ.le ε τ hgHat.le
    have hEW_sq_log : 2 * ∫ ω, W ω ∂μ ≤
        2 * optEMAMCw (f x₁) fStar L θ ε τ gHat * Real.log (Real.exp 1 + (T : ℝ)) ^ 2 := by
      have := mul_le_mul_of_nonneg_left hlog.2 (by positivity :
        0 ≤ 2 * optEMAMCw (f x₁) fStar L θ ε τ gHat)
      linarith
    have hEW_sq_2 : 2 * ∫ ω, W ω ^ 2 ∂μ ≤ (6 / (θ / (2 * (1 + gHat))) ^ 2) *
        ((f x₁ - fStar) ^ 2 + (θ / (2 * ε ^ 2) * (1 + gHat)) ^ 2 * optEMAMCu L θ ε τ gHat +
          (L * θ ^ 2 / (2 * ε ^ 2)) ^ 2 * optEMAMCd τ gHat ^ 2) *
          Real.log (Real.exp 1 + (T : ℝ)) ^ 2 := by
      have hmul := mul_le_mul_of_nonneg_left hEW_sq zero_le_two
      refine hmul.trans_eq ?_
      dsimp only [c₀, c₁, c₂]
      ring
    rw [optEMAMCv_def]
    linarith

end MomentumEnergyBridge

end Papers.arxiv_2603_09923
