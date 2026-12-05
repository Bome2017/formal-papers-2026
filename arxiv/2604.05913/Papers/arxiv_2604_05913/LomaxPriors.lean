module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joonas Lahtinen and Alexandra Koulouri,
   "Overview of Bayesian Solvers in EEG Distributed Source Models: Prior Selection, Algorithmic
   Implementation, and Depth Bias Reduction", arXiv:2604.05913 (v1),
   https://arxiv.org/abs/2604.05913v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md. -/

public import PaperLib.Statistics.Bayesian.GammaLaplaceMixture
public import Papers.arxiv_2604_05913.GaussianScaleMixtures

import TauCeti.MeasureTheory.Integral.OddSymmetric
import TauCeti.Probability.Distributions.Gamma.Basic
import TauCeti.Probability.Distributions.Gamma.PDF

/-!
# Multivariate Lomax (`wCL`) and Group Lomax (`wCGL`) Priors (Part II)

Formalization of the hierarchical Gamma--Laplace and Gamma--Group-Laplace scale-mixture priors
(`wCL` and `wCGL`) and their exact marginalizations, normalizations, and second-moment covariance
matrices from Section 3 of Lahtinen and Koulouri (*Overview of Bayesian Solvers in EEG Distributed
Source Models: Prior Selection, Algorithmic Implementation, and Depth Bias Reduction*,
`arXiv:2604.05913v1`), on `EuclideanSpace ℝ (Fin d)`.

## Main declarations

### Multivariate Lomax (`wCL`) prior
* `multivariateLomaxPDF`, `multivariateLomaxPDF_def`,
  `multivariateLomaxPDF_of_pos`,
  `multivariateLomaxPDF_of_not_pos`,
  `multivariateLomaxPDF_nonneg`, `multivariateLomaxPDF_pos`,
  `measurable_multivariateLomaxPDF`,
  `blockLaplacePDF_mul_gammaPDFReal_of_ne_zero`,
  `blockLaplacePDF_mul_gammaPDFReal`,
  `integral_blockLaplacePDF_mul_gammaPDFReal`,
  `integrable_multivariateLomaxPDF`,
  `integral_multivariateLomaxPDF_eq_one`,
  `integral_coord_multivariateLomaxPDF_eq_zero`,
  `integral_mul_multivariateLomaxPDF`,
  `integral_mul_multivariateLomaxPDF_eq_gamma`,
  `multivariateLomax_line675_counterexample`.

### Multivariate Group Lomax (`wCGL`) prior
* `groupLomaxNormConst`, `groupLomaxNormConst_def`,
  `groupLomaxNormConst_pos`, `groupLomaxPDF`,
  `groupLomaxPDF_def`, `groupLomaxPDF_of_pos`,
  `groupLomaxPDF_of_nonpos`, `groupLomaxPDF_nonneg`,
  `groupLomaxPDF_pos`, `measurable_groupLomaxPDF`,
  `groupLaplacePDF_mul_gammaPDFReal_of_ne_zero`,
  `groupLaplacePDF_mul_gammaPDFReal`,
  `integral_groupLaplacePDF_mul_gammaPDFReal`,
  `integrable_groupLomaxPDF`,
  `integral_groupLomaxPDF_eq_one`,
  `integral_coord_groupLomaxPDF_eq_zero`,
  `integral_mul_groupLomaxPDF`.

## Source correspondence

* `imag-ms-template-instr.tex`:
  - Section 3 (lines 660--696): multivariate Lomax (`wCL`, lines 660--683), and multivariate
    Group Lomax (`wCGL`, lines 689--696).

## Formalization Notes

* Line 675 (`wCL` multivariate Lomax): writes `2 \Gamma(\alpha_k)` in the denominator instead of
  `2^d \Gamma(\alpha_k)`; refuted at `d = 2, \alpha = 1, \beta = 1`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2604_05913

open MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped ENNReal NNReal BigOperators

section GammaHelpers

private lemma integral_gammaPDFReal_eq_one {a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    ∫ γ : ℝ, gammaPDFReal a r γ = 1 := by
  let _ := isProbabilityMeasure_gammaMeasure ha hr
  have h := TauCeti.Probability.integral_gammaMeasure_eq ha hr (fun _ : ℝ ↦ (1 : ℝ))
  simp only [smul_eq_mul, mul_one, integral_const, probReal_univ] at h
  simpa using h.symm

private lemma integrable_inv_sq_mul_gammaPDFReal {α β : ℝ} (hα : 2 < α) (hβ : 0 < β) :
    Integrable (fun γ : ℝ ↦ (γ ^ 2)⁻¹ * gammaPDFReal α β γ) := by
  have hα0 : 0 < α := by linarith
  have hinv := (integrable_inv_pow_gammaMeasure_iff hα0 hβ 2).mpr (by simpa using hα)
  rw [TauCeti.Probability.integrable_gammaMeasure_iff hα0 hβ] at hinv
  exact hinv.congr (ae_of_all _ fun γ ↦ by simp [smul_eq_mul, mul_comm])

private lemma integral_inv_sq_mul_gammaPDFReal {α β : ℝ} (hα : 2 < α) (hβ : 0 < β) :
    ∫ γ : ℝ, (γ ^ 2)⁻¹ * gammaPDFReal α β γ = β ^ 2 / ((α - 1) * (α - 2)) := by
  have hα0 : 0 < α := by linarith
  have hinv := integral_inv_pow_gammaMeasure hβ 2 (by simpa using hα)
  rw [TauCeti.Probability.integral_gammaMeasure_eq hα0 hβ] at hinv
  have hG1 : Real.Gamma α = (α - 1) * Real.Gamma (α - 1) := by
    simpa using Real.Gamma_add_one (by linarith : α - 1 ≠ 0)
  have hG2 : Real.Gamma (α - 1) = (α - 2) * Real.Gamma (α - 2) := by
    simpa [show α - 2 + 1 = α - 1 by ring] using Real.Gamma_add_one (by linarith : α - 2 ≠ 0)
  norm_num only [Nat.cast_ofNat] at hinv
  rw [hG1, hG2] at hinv
  have hGne : Real.Gamma (α - 2) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  rw [show (fun γ : ℝ ↦ (γ ^ 2)⁻¹ * gammaPDFReal α β γ) =
      fun γ : ℝ ↦ gammaPDFReal α β γ • (γ ^ 2)⁻¹ from
      funext fun _ ↦ by simp [smul_eq_mul, mul_comm], hinv]
  field_simp [hGne, (by linarith : α - 1 ≠ 0), (by linarith : α - 2 ≠ 0)]

end GammaHelpers

section MultivariateLomax

/-- Multivariate Lomax (`wCL`) density
`p(x) = β^α * Γ(d + α) / (2^d * Γ(α)) * (∑ i, |x i| + β)^(-(d + α))` for `0 < α ∧ 0 < β`,
vanishing outside the positive parameter domain. -/
def multivariateLomaxPDF (d : ℕ) (α β : ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  if 0 < α ∧ 0 < β then
    β ^ α * Real.Gamma ((d : ℝ) + α) / (2 ^ d * Real.Gamma α) *
      ((∑ i : Fin d, |x i|) + β) ^ (-((d : ℝ) + α))
  else 0

/-- Unfolding equation for `multivariateLomaxPDF`. -/
theorem multivariateLomaxPDF_def (d : ℕ) (α β : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    multivariateLomaxPDF d α β x =
      if 0 < α ∧ 0 < β then
        β ^ α * Real.Gamma ((d : ℝ) + α) / (2 ^ d * Real.Gamma α) *
          ((∑ i : Fin d, |x i|) + β) ^ (-((d : ℝ) + α))
      else 0 := rfl

/-- Evaluation of `multivariateLomaxPDF` for `0 < α` and `0 < β`. -/
theorem multivariateLomaxPDF_of_pos (d : ℕ) {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (x : EuclideanSpace ℝ (Fin d)) :
    multivariateLomaxPDF d α β x =
      β ^ α * Real.Gamma ((d : ℝ) + α) / (2 ^ d * Real.Gamma α) *
        ((∑ i : Fin d, |x i|) + β) ^ (-((d : ℝ) + α)) :=
  ite_eq_left ⟨hα, hβ⟩

/-- Vanishing of `multivariateLomaxPDF` outside `0 < α ∧ 0 < β`. -/
@[simp, grind =]
theorem multivariateLomaxPDF_of_not_pos (d : ℕ) {α β : ℝ} (h : ¬ (0 < α ∧ 0 < β))
    (x : EuclideanSpace ℝ (Fin d)) :
    multivariateLomaxPDF d α β x = 0 :=
  ite_eq_right h

/-- Nonnegativity of `multivariateLomaxPDF`. -/
theorem multivariateLomaxPDF_nonneg (d : ℕ) (α β : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    0 ≤ multivariateLomaxPDF d α β x := by
  by_cases h : 0 < α ∧ 0 < β
  · rw [multivariateLomaxPDF_of_pos d h.1 h.2]
    have hG1 : 0 < Real.Gamma ((d : ℝ) + α) := by
      apply Real.Gamma_pos_of_pos; linarith [h.1, Nat.cast_nonneg (α := ℝ) d]
    have hG2 : 0 < Real.Gamma α := Real.Gamma_pos_of_pos h.1
    have hbase : 0 < (∑ i : Fin d, |x i|) + β :=
      add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) h.2
    exact mul_nonneg (div_nonneg (mul_nonneg (Real.rpow_nonneg h.2.le _) hG1.le)
      (mul_pos (pow_pos two_pos d) hG2).le) (Real.rpow_nonneg hbase.le _)
  · rw [multivariateLomaxPDF_of_not_pos d h]

/-- Positivity of `multivariateLomaxPDF` when `0 < α` and `0 < β`. -/
theorem multivariateLomaxPDF_pos (d : ℕ) {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (x : EuclideanSpace ℝ (Fin d)) :
    0 < multivariateLomaxPDF d α β x := by
  rw [multivariateLomaxPDF_of_pos d hα hβ]
  have hG1 : 0 < Real.Gamma ((d : ℝ) + α) := Real.Gamma_pos_of_pos (by positivity)
  have hG2 : 0 < Real.Gamma α := Real.Gamma_pos_of_pos hα
  have hbase : 0 < (∑ i : Fin d, |x i|) + β :=
    add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) hβ
  exact mul_pos (div_pos (mul_pos (Real.rpow_pos_of_pos hβ α) hG1)
    (mul_pos (pow_pos two_pos d) hG2)) (Real.rpow_pos_of_pos hbase _)

/-- Measurability of `multivariateLomaxPDF d α β`. -/
@[fun_prop]
theorem measurable_multivariateLomaxPDF (d : ℕ) (α β : ℝ) :
    Measurable (multivariateLomaxPDF d α β) := by
  by_cases h : 0 < α ∧ 0 < β
  · rw [show multivariateLomaxPDF d α β = fun x : EuclideanSpace ℝ (Fin d) ↦
        β ^ α * Real.Gamma ((d : ℝ) + α) / (2 ^ d * Real.Gamma α) *
          ((∑ i : Fin d, |x i|) + β) ^ (-((d : ℝ) + α)) from
      funext (multivariateLomaxPDF_of_pos d h.1 h.2)]
    fun_prop
  · rw [show multivariateLomaxPDF d α β = fun _ ↦ 0 from
      funext (multivariateLomaxPDF_of_not_pos d h)]
    exact measurable_const

/-- Conjugate Gamma--Laplace pointwise density factorization across all `γ ≠ 0` (lines 664--677
repaired): `blockLaplacePDF d γ x * gammaPDFReal α β γ = multivariateLomaxPDF d α β x *
gammaPDFReal (α + d) (β + ∑ i, |x i|) γ`. -/
theorem blockLaplacePDF_mul_gammaPDFReal_of_ne_zero (d : ℕ) {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    {γ : ℝ} (hγ0 : γ ≠ 0) (x : EuclideanSpace ℝ (Fin d)) :
    blockLaplacePDF d γ x * gammaPDFReal α β γ =
      multivariateLomaxPDF d α β x *
        gammaPDFReal (α + d) (β + ∑ i : Fin d, |x i|) γ := by
  rcases lt_or_gt_of_ne hγ0 with hγ | hγ
  · rw [blockLaplacePDF_of_nonpos d hγ.le, zero_mul,
      gammaPDFReal, ite_eq_right (not_le.mpr hγ), mul_zero]
  · set s1 : ℝ := ∑ i : Fin d, |x i|
    have hs1 : 0 ≤ s1 := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    have hrpost : 0 < β + s1 := add_pos_of_pos_of_nonneg hβ hs1
    have hαd : 0 < α + (d : ℝ) := by positivity
    rw [blockLaplacePDF_of_pos d hγ, multivariateLomaxPDF_of_pos d hα hβ,
      TauCeti.Probability.gammaPDFReal_of_nonneg hγ.le,
      TauCeti.Probability.gammaPDFReal_of_nonneg hγ.le]
    have hγpow : γ ^ d * γ ^ (α - 1) = γ ^ (α + d - 1) := by
      rw [← Real.rpow_natCast γ d, ← Real.rpow_add hγ]; congr 1; ring
    have hexp : Real.exp (-γ * s1) * Real.exp (-(β * γ)) = Real.exp (-((β + s1) * γ)) := by
      rw [← Real.exp_add]; congr 1; ring
    have hrpow_cancel : (s1 + β) ^ (-((d : ℝ) + α)) * (β + s1) ^ (α + d) = 1 := by
      rw [add_comm s1 β, add_comm (d : ℝ) α, ← Real.rpow_add hrpost, neg_add_cancel,
        Real.rpow_zero]
    have hGa : Real.Gamma α ≠ 0 := (Real.Gamma_pos_of_pos hα).ne'
    have hGad : Real.Gamma (α + d) ≠ 0 := (Real.Gamma_pos_of_pos hαd).ne'
    calc (γ / 2) ^ d * Real.exp (-γ * s1) *
          (β ^ α / Real.Gamma α * γ ^ (α - 1) * Real.exp (-(β * γ)))
        = (β ^ α / (2 ^ d * Real.Gamma α)) * (γ ^ d * γ ^ (α - 1)) *
            (Real.exp (-γ * s1) * Real.exp (-(β * γ))) := by rw [div_pow]; ring
      _ = (β ^ α * Real.Gamma ((d : ℝ) + α) / (2 ^ d * Real.Gamma α)) *
            ((s1 + β) ^ (-((d : ℝ) + α)) * (β + s1) ^ (α + d)) *
            (1 / Real.Gamma (α + d) * γ ^ (α + d - 1) * Real.exp (-((β + s1) * γ))) := by
          rw [hγpow, hexp, hrpow_cancel, add_comm (d : ℝ) α]; field_simp [hGa, hGad]
      _ = _ := by
          change (β ^ α * Real.Gamma ((d : ℝ) + α) / (2 ^ d * Real.Gamma α)) *
              ((s1 + β) ^ (-((d : ℝ) + α)) * (β + s1) ^ (α + d)) *
              (1 / Real.Gamma (α + d) * γ ^ (α + d - 1) * Real.exp (-((β + s1) * γ))) =
            (β ^ α * Real.Gamma ((d : ℝ) + α) / (2 ^ d * Real.Gamma α) *
              (s1 + β) ^ (-((d : ℝ) + α))) *
              ((β + s1) ^ (α + d) / Real.Gamma (α + d) * γ ^ (α + d - 1) *
                Real.exp (-((β + s1) * γ)))
          ring

/-- Conjugate Gamma--Laplace pointwise density factorization across all `γ : ℝ` when `0 < d`
(lines 664--677 repaired). -/
theorem blockLaplacePDF_mul_gammaPDFReal {d : ℕ} (hd : 0 < d) {α β : ℝ} (hα : 0 < α)
    (hβ : 0 < β) (γ : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    blockLaplacePDF d γ x * gammaPDFReal α β γ =
      multivariateLomaxPDF d α β x *
        gammaPDFReal (α + d) (β + ∑ i : Fin d, |x i|) γ := by
  by_cases hγ0 : γ = 0
  · subst hγ0
    rw [blockLaplacePDF_of_nonpos d le_rfl, zero_mul]
    have hexp_pos : α + (d : ℝ) - 1 ≠ 0 := by
      have : (1 : ℝ) ≤ d := by exact_mod_cast hd
      linarith
    rw [TauCeti.Probability.gammaPDFReal_of_nonneg le_rfl, Real.zero_rpow hexp_pos]; simp
  · exact blockLaplacePDF_mul_gammaPDFReal_of_ne_zero d hα hβ hγ0 x

/-- Exact Gamma--Laplace marginalization to `multivariateLomaxPDF d α β x` (lines 664--677
repaired). -/
theorem integral_blockLaplacePDF_mul_gammaPDFReal (d : ℕ) {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (x : EuclideanSpace ℝ (Fin d)) :
    ∫ γ : ℝ, blockLaplacePDF d γ x * gammaPDFReal α β γ = multivariateLomaxPDF d α β x := by
  have hs1 : 0 ≤ ∑ i : Fin d, |x i| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hrpost : 0 < β + ∑ i : Fin d, |x i| := add_pos_of_pos_of_nonneg hβ hs1
  have hαd : 0 < α + (d : ℝ) := by positivity
  have hae : (fun γ : ℝ ↦ blockLaplacePDF d γ x * gammaPDFReal α β γ) =ᵐ[volume]
      fun γ : ℝ ↦ multivariateLomaxPDF d α β x *
        gammaPDFReal (α + d) (β + ∑ i : Fin d, |x i|) γ := by
    filter_upwards [Measure.ae_ne volume 0] with γ hγ0
    exact blockLaplacePDF_mul_gammaPDFReal_of_ne_zero d hα hβ hγ0 x
  rw [integral_congr_ae hae, integral_const_mul, integral_gammaPDFReal_eq_one hαd hrpost, mul_one]

private lemma measurable_blockLaplacePDF_prod (d : ℕ) :
    Measurable fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦ blockLaplacePDF d p.2 p.1 := by
  simp_rw [blockLaplacePDF_def]
  exact Measurable.ite (measurableSet_lt measurable_const measurable_snd) (by fun_prop)
    measurable_const

/-- Integrability of `multivariateLomaxPDF d α β` over
`EuclideanSpace ℝ (Fin d)`. -/
theorem integrable_multivariateLomaxPDF (d : ℕ) (α β : ℝ) :
    Integrable (multivariateLomaxPDF d α β) := by
  by_cases h : 0 < α ∧ 0 < β
  · obtain ⟨hα, hβ⟩ := h
    obtain ⟨hρ_meas, hρ_nn, hρ_supp, hρ_ae, hρ_int, hρ_one⟩ := gammaPDFReal_trunc_pair hα hβ
    have hmarg : ∀ x : EuclideanSpace ℝ (Fin d),
        ∫ γ : ℝ, blockLaplacePDF d γ x * (if 0 < γ then gammaPDFReal α β γ else 0) =
          multivariateLomaxPDF d α β x := fun x ↦ by
      rw [← integral_blockLaplacePDF_mul_gammaPDFReal d hα hβ x]
      exact integral_congr_ae (hρ_ae.mono fun γ hγ ↦ congrArg (blockLaplacePDF d γ x * ·) hγ)
    exact (scaleMixture_integrable_and_integral_eq_one
      (measurable_blockLaplacePDF_prod d)
      (fun γ x ↦ blockLaplacePDF_nonneg d γ x)
      (fun γ _ ↦ integrable_blockLaplacePDF d γ)
      (fun γ hγ ↦ integral_blockLaplacePDF_eq_one d hγ)
      hρ_meas hρ_nn hρ_supp hρ_int hρ_one hmarg).1
  · rw [show multivariateLomaxPDF d α β = fun _ ↦ 0 from
      funext (multivariateLomaxPDF_of_not_pos d h)]
    exact integrable_zero _ _ _

/-- Normalization of `multivariateLomaxPDF d α β` for `0 < α` and `0 < β`. -/
theorem integral_multivariateLomaxPDF_eq_one (d : ℕ) {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    ∫ x : EuclideanSpace ℝ (Fin d), multivariateLomaxPDF d α β x = 1 := by
  obtain ⟨hρ_meas, hρ_nn, hρ_supp, hρ_ae, hρ_int, hρ_one⟩ := gammaPDFReal_trunc_pair hα hβ
  have hmarg : ∀ x : EuclideanSpace ℝ (Fin d),
      ∫ γ : ℝ, blockLaplacePDF d γ x * (if 0 < γ then gammaPDFReal α β γ else 0) =
        multivariateLomaxPDF d α β x := fun x ↦ by
    rw [← integral_blockLaplacePDF_mul_gammaPDFReal d hα hβ x]
    exact integral_congr_ae (hρ_ae.mono fun γ hγ ↦ congrArg (blockLaplacePDF d γ x * ·) hγ)
  exact (scaleMixture_integrable_and_integral_eq_one
    (measurable_blockLaplacePDF_prod d)
    (fun γ x ↦ blockLaplacePDF_nonneg d γ x)
    (fun γ _ ↦ integrable_blockLaplacePDF d γ)
    (fun γ hγ ↦ integral_blockLaplacePDF_eq_one d hγ)
    hρ_meas hρ_nn hρ_supp hρ_int hρ_one hmarg).2

/-- Zero first coordinate moment of `multivariateLomaxPDF`. -/
theorem integral_coord_multivariateLomaxPDF_eq_zero (d : ℕ) (α β : ℝ) (i : Fin d) :
    ∫ x : EuclideanSpace ℝ (Fin d), x i * multivariateLomaxPDF d α β x = 0 := by
  have hodd : Function.Odd
      (fun x : EuclideanSpace ℝ (Fin d) ↦ x i * multivariateLomaxPDF d α β x) := by
    intro x
    by_cases h : 0 < α ∧ 0 < β
    · simp only [PiLp.neg_apply, multivariateLomaxPDF_of_pos d h.1 h.2, abs_neg]; ring
    · simp [multivariateLomaxPDF_of_not_pos d h]
  exact MeasureTheory.integral_eq_zero_of_odd hodd

/-- Exact second-moment covariance identity for `multivariateLomaxPDF` (line 681):
for `2 < α` and `0 < β`, `∫ x, x i * x j * multivariateLomaxPDF d α β x =
if i = j then 2 * β^2 / ((α - 1) * (α - 2)) else 0`. -/
theorem integral_mul_multivariateLomaxPDF {d : ℕ} {α β : ℝ} (hα : 2 < α) (hβ : 0 < β)
    (i j : Fin d) :
    ∫ x : EuclideanSpace ℝ (Fin d), x i * x j * multivariateLomaxPDF d α β x =
      if i = j then 2 * β ^ 2 / ((α - 1) * (α - 2)) else 0 := by
  have hα0 : 0 < α := by linarith
  obtain ⟨hρ_meas, hρ_nn, hρ_supp, hρ_ae, _, _⟩ := gammaPDFReal_trunc_pair hα0 hβ
  have hwr_int : Integrable (fun γ : ℝ ↦ (2 / γ ^ 2) *
      (if 0 < γ then gammaPDFReal α β γ else 0)) :=
    ((integrable_inv_sq_mul_gammaPDFReal hα hβ).const_mul 2).congr (hρ_ae.mono fun γ hγ ↦ by
      change 2 * ((γ ^ 2)⁻¹ * gammaPDFReal α β γ) =
        2 / γ ^ 2 * (if 0 < γ then gammaPDFReal α β γ else 0)
      dsimp only at hγ; rw [hγ]; ring)
  have hwr_mean : ∫ γ : ℝ, (2 / γ ^ 2) * (if 0 < γ then gammaPDFReal α β γ else 0) =
      2 * β ^ 2 / ((α - 1) * (α - 2)) := by
    have hcongr : (fun γ : ℝ ↦ (2 / γ ^ 2) * (if 0 < γ then gammaPDFReal α β γ else 0)) =ᵐ[volume]
        fun γ : ℝ ↦ 2 * ((γ ^ 2)⁻¹ * gammaPDFReal α β γ) := hρ_ae.mono fun γ hγ ↦ by
      change 2 / γ ^ 2 * (if 0 < γ then gammaPDFReal α β γ else 0) =
        2 * ((γ ^ 2)⁻¹ * gammaPDFReal α β γ)
      dsimp only at hγ; rw [hγ]; ring
    rw [integral_congr_ae hcongr, integral_const_mul, integral_inv_sq_mul_gammaPDFReal hα hβ]; ring
  have hmarg : ∀ x : EuclideanSpace ℝ (Fin d),
      ∫ γ : ℝ, blockLaplacePDF d γ x * (if 0 < γ then gammaPDFReal α β γ else 0) =
        multivariateLomaxPDF d α β x := fun x ↦ by
    rw [← integral_blockLaplacePDF_mul_gammaPDFReal d hα0 hβ x]
    exact integral_congr_ae (hρ_ae.mono fun γ hγ ↦ congrArg (blockLaplacePDF d γ x * ·) hγ)
  exact (scaleMixture_second_moment
    (fun γ _ ↦ by positivity)
    (measurable_blockLaplacePDF_prod d)
    (fun γ x ↦ blockLaplacePDF_nonneg d γ x)
    (fun γ _ ↦ integrable_mul_blockLaplacePDF d γ)
    (fun γ hγ ↦ integral_mul_blockLaplacePDF hγ)
    hρ_meas hρ_nn hρ_supp hwr_int hwr_mean hmarg i j).2

/-- Equivalent Gamma-function expression of the `multivariateLomaxPDF` second moment matching
line 681: `2 * β^2 / ((α - 1) * (α - 2)) = β^2 * Γ(α - 2) * Γ(3) / Γ(α)` for `2 < α`. -/
theorem integral_mul_multivariateLomaxPDF_eq_gamma {d : ℕ} {α β : ℝ} (hα : 2 < α) (hβ : 0 < β)
    (i j : Fin d) :
    ∫ x : EuclideanSpace ℝ (Fin d), x i * x j * multivariateLomaxPDF d α β x =
      if i = j then β ^ 2 * Real.Gamma (α - 2) * Real.Gamma 3 / Real.Gamma α else 0 := by
  rw [integral_mul_multivariateLomaxPDF hα hβ i j]
  split_ifs
  · have hG1 : Real.Gamma α = (α - 1) * Real.Gamma (α - 1) := by
      simpa using Real.Gamma_add_one (by linarith : α - 1 ≠ 0)
    have hG2 : Real.Gamma (α - 1) = (α - 2) * Real.Gamma (α - 2) := by
      simpa [show α - 2 + 1 = α - 1 by ring] using Real.Gamma_add_one (by linarith : α - 2 ≠ 0)
    have hG3 : Real.Gamma 3 = 2 := by
      rw [show (3 : ℝ) = ((2 : ℕ) : ℝ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]; norm_num
    have hGne : Real.Gamma (α - 2) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
    rw [hG1, hG2, hG3]
    field_simp [hGne, (by linarith : α - 1 ≠ 0), (by linarith : α - 2 ≠ 0)]
  · rfl

/-- Counterexample to line 675's normalizing denominator `2 * Γ(α)` for `wCL`: at `d = 2, α = 1,
β = 1`, replacing `2^d` by `2` doubles the density and gives integral `2 ≠ 1`. -/
theorem multivariateLomax_line675_counterexample :
    (∫ x : EuclideanSpace ℝ (Fin 2),
      ((1 : ℝ) ^ (1 : ℝ) * Real.Gamma (2 + 1) / (2 * Real.Gamma 1)) *
        ((∑ i : Fin 2, |x i|) + 1) ^ (-((2 : ℝ) + 1))) = 2 ∧
      (2 : ℝ) ≠ 1 := by
  have heq : (fun x : EuclideanSpace ℝ (Fin 2) ↦
      ((1 : ℝ) ^ (1 : ℝ) * Real.Gamma (2 + 1) / (2 * Real.Gamma 1)) *
        ((∑ i : Fin 2, |x i|) + 1) ^ (-((2 : ℝ) + 1))) =
      fun x : EuclideanSpace ℝ (Fin 2) ↦ 2 * multivariateLomaxPDF 2 1 1 x := by
    funext x; rw [multivariateLomaxPDF_of_pos 2 one_pos one_pos]; norm_num; ring
  rw [heq, integral_const_mul, integral_multivariateLomaxPDF_eq_one 2 one_pos one_pos, mul_one]
  exact ⟨rfl, by norm_num⟩

end MultivariateLomax

section GroupLomax

/-- Normalizing constant `β^α * Γ(α + d) / (2^d * π^((d - 1)/2) * Γ((d + 1)/2) * Γ(α))` of the
$d$-dimensional multivariate Group Lomax (`wCGL`) prior. -/
def groupLomaxNormConst (d : ℕ) (α β : ℝ) : ℝ :=
  β ^ α * Real.Gamma (α + d) /
    (2 ^ d * Real.pi ^ (((d : ℝ) - 1) / 2) * Real.Gamma (((d : ℝ) + 1) / 2) * Real.Gamma α)

/-- Unfolding equation for `groupLomaxNormConst`. -/
theorem groupLomaxNormConst_def (d : ℕ) (α β : ℝ) :
    groupLomaxNormConst d α β =
      β ^ α * Real.Gamma (α + d) /
        (2 ^ d * Real.pi ^ (((d : ℝ) - 1) / 2) * Real.Gamma (((d : ℝ) + 1) / 2) * Real.Gamma α) :=
  rfl

/-- Positivity of `groupLomaxNormConst d α β` for `0 < α` and `0 < β`. -/
theorem groupLomaxNormConst_pos (d : ℕ) {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    0 < groupLomaxNormConst d α β := by
  rw [groupLomaxNormConst_def]
  have hG1 : 0 < Real.Gamma (α + d) := Real.Gamma_pos_of_pos (by positivity)
  have hG2 : 0 < Real.Gamma (((d : ℝ) + 1) / 2) := Real.Gamma_pos_of_pos (by positivity)
  have hG3 : 0 < Real.Gamma α := Real.Gamma_pos_of_pos hα
  positivity

/-- Multivariate Group Lomax (`wCGL`) density
`groupLomaxNormConst d α β * (β + ‖x‖)^(-(α + d))` for `0 < α ∧ 0 < β`, vanishing outside the
positive parameter domain. -/
def groupLomaxPDF (d : ℕ) (α β : ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  if 0 < α ∧ 0 < β then groupLomaxNormConst d α β * (β + ‖x‖) ^ (-(α + (d : ℝ))) else 0

/-- Unfolding equation for `groupLomaxPDF`. -/
theorem groupLomaxPDF_def (d : ℕ) (α β : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    groupLomaxPDF d α β x =
      if 0 < α ∧ 0 < β then groupLomaxNormConst d α β * (β + ‖x‖) ^ (-(α + (d : ℝ))) else 0 :=
  rfl

/-- Evaluation of `groupLomaxPDF` for `0 < α` and `0 < β`. -/
theorem groupLomaxPDF_of_pos (d : ℕ) {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (x : EuclideanSpace ℝ (Fin d)) :
    groupLomaxPDF d α β x = groupLomaxNormConst d α β * (β + ‖x‖) ^ (-(α + (d : ℝ))) :=
  ite_eq_left ⟨hα, hβ⟩

/-- Vanishing of `groupLomaxPDF` outside `0 < α ∧ 0 < β`. -/
@[simp, grind =]
theorem groupLomaxPDF_of_nonpos (d : ℕ) {α β : ℝ} (h : ¬ (0 < α ∧ 0 < β))
    (x : EuclideanSpace ℝ (Fin d)) :
    groupLomaxPDF d α β x = 0 :=
  ite_eq_right h

/-- Nonnegativity of `groupLomaxPDF`. -/
theorem groupLomaxPDF_nonneg (d : ℕ) (α β : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    0 ≤ groupLomaxPDF d α β x := by
  by_cases h : 0 < α ∧ 0 < β
  · rw [groupLomaxPDF_of_pos d h.1 h.2]
    have hbase : 0 < β + ‖x‖ := add_pos_of_pos_of_nonneg h.2 (norm_nonneg _)
    exact mul_nonneg (groupLomaxNormConst_pos d h.1 h.2).le (Real.rpow_nonneg hbase.le _)
  · rw [groupLomaxPDF_of_nonpos d h]

/-- Positivity of `groupLomaxPDF` when `0 < α` and `0 < β`. -/
theorem groupLomaxPDF_pos (d : ℕ) {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (x : EuclideanSpace ℝ (Fin d)) :
    0 < groupLomaxPDF d α β x := by
  rw [groupLomaxPDF_of_pos d hα hβ]
  have hbase : 0 < β + ‖x‖ := add_pos_of_pos_of_nonneg hβ (norm_nonneg _)
  exact mul_pos (groupLomaxNormConst_pos d hα hβ) (Real.rpow_pos_of_pos hbase _)

/-- Measurability of `groupLomaxPDF d α β`. -/
@[fun_prop]
theorem measurable_groupLomaxPDF (d : ℕ) (α β : ℝ) : Measurable (groupLomaxPDF d α β) := by
  by_cases h : 0 < α ∧ 0 < β
  · rw [show groupLomaxPDF d α β =
        fun x : EuclideanSpace ℝ (Fin d) ↦
          groupLomaxNormConst d α β * (β + ‖x‖) ^ (-(α + (d : ℝ))) from
      funext (groupLomaxPDF_of_pos d h.1 h.2)]
    fun_prop
  · rw [show groupLomaxPDF d α β = fun _ ↦ 0 from funext (groupLomaxPDF_of_nonpos d h)]
    exact measurable_const

/-- Conjugate Gamma--Group-Laplace pointwise density factorization across all `γ ≠ 0` (lines
689--692): `groupLaplacePDF d γ x * gammaPDFReal α β γ = groupLomaxPDF d α β x *
gammaPDFReal (α + d) (β + ‖x‖) γ`. -/
theorem groupLaplacePDF_mul_gammaPDFReal_of_ne_zero (d : ℕ) {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    {γ : ℝ} (hγ0 : γ ≠ 0) (x : EuclideanSpace ℝ (Fin d)) :
    groupLaplacePDF d γ x * gammaPDFReal α β γ =
      groupLomaxPDF d α β x * gammaPDFReal (α + d) (β + ‖x‖) γ := by
  rcases lt_or_gt_of_ne hγ0 with hγ | hγ
  · rw [groupLaplacePDF_of_nonpos d hγ.le, zero_mul,
      gammaPDFReal, ite_eq_right (not_le.mpr hγ), mul_zero]
  · have hrpost : 0 < β + ‖x‖ := add_pos_of_pos_of_nonneg hβ (norm_nonneg _)
    have hαd : 0 < α + (d : ℝ) := by positivity
    rw [groupLaplacePDF_of_pos d hγ, groupLaplaceNormConst_def,
      groupLomaxPDF_of_pos d hα hβ, groupLomaxNormConst_def,
      TauCeti.Probability.gammaPDFReal_of_nonneg hγ.le,
      TauCeti.Probability.gammaPDFReal_of_nonneg hγ.le]
    have hγpow : γ ^ d * γ ^ (α - 1) = γ ^ (α + d - 1) := by
      rw [← Real.rpow_natCast γ d, ← Real.rpow_add hγ]; congr 1; ring
    have hexp : Real.exp (-γ * ‖x‖) * Real.exp (-(β * γ)) = Real.exp (-((β + ‖x‖) * γ)) := by
      rw [← Real.exp_add]; congr 1; ring
    have hrpow_cancel : (β + ‖x‖) ^ (-(α + (d : ℝ))) * (β + ‖x‖) ^ (α + d) = 1 := by
      rw [← Real.rpow_add hrpost, neg_add_cancel, Real.rpow_zero]
    have hGa : Real.Gamma α ≠ 0 := (Real.Gamma_pos_of_pos hα).ne'
    have hGad : Real.Gamma (α + d) ≠ 0 := (Real.Gamma_pos_of_pos hαd).ne'
    have hGh : Real.Gamma (((d : ℝ) + 1) / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
    have hpi : Real.pi ^ (((d : ℝ) - 1) / 2) ≠ 0 := (Real.rpow_pos_of_pos Real.pi_pos _).ne'
    calc (γ ^ d / (2 ^ d * Real.pi ^ (((d : ℝ) - 1) / 2) * Real.Gamma (((d : ℝ) + 1) / 2)) *
            Real.exp (-γ * ‖x‖)) *
          (β ^ α / Real.Gamma α * γ ^ (α - 1) * Real.exp (-(β * γ)))
        = (β ^ α / (2 ^ d * Real.pi ^ (((d : ℝ) - 1) / 2) *
            Real.Gamma (((d : ℝ) + 1) / 2) * Real.Gamma α)) *
            (γ ^ d * γ ^ (α - 1)) * (Real.exp (-γ * ‖x‖) * Real.exp (-(β * γ))) := by ring
      _ = (β ^ α * Real.Gamma (α + d) /
              (2 ^ d * Real.pi ^ (((d : ℝ) - 1) / 2) * Real.Gamma (((d : ℝ) + 1) / 2) *
                Real.Gamma α)) *
            ((β + ‖x‖) ^ (-(α + (d : ℝ))) * (β + ‖x‖) ^ (α + d)) *
            (1 / Real.Gamma (α + d) * γ ^ (α + d - 1) * Real.exp (-((β + ‖x‖) * γ))) := by
          rw [hγpow, hexp, hrpow_cancel]; field_simp [hGa, hGad, hGh, hpi]
      _ = _ := by ring

/-- Conjugate Gamma--Group-Laplace pointwise density factorization across all `γ : ℝ` when `0 < d`
(lines 689--692). -/
theorem groupLaplacePDF_mul_gammaPDFReal {d : ℕ} (hd : 0 < d) {α β : ℝ} (hα : 0 < α)
    (hβ : 0 < β) (γ : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    groupLaplacePDF d γ x * gammaPDFReal α β γ =
      groupLomaxPDF d α β x * gammaPDFReal (α + d) (β + ‖x‖) γ := by
  by_cases hγ0 : γ = 0
  · subst hγ0
    rw [groupLaplacePDF_of_nonpos d le_rfl, zero_mul]
    have hexp_pos : α + (d : ℝ) - 1 ≠ 0 := by
      have : (1 : ℝ) ≤ d := by exact_mod_cast hd
      linarith
    rw [TauCeti.Probability.gammaPDFReal_of_nonneg le_rfl, Real.zero_rpow hexp_pos]; simp
  · exact groupLaplacePDF_mul_gammaPDFReal_of_ne_zero d hα hβ hγ0 x

/-- Exact Gamma--Group-Laplace marginalization to `groupLomaxPDF d α β x` (lines 689--692). -/
theorem integral_groupLaplacePDF_mul_gammaPDFReal (d : ℕ) {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (x : EuclideanSpace ℝ (Fin d)) :
    ∫ γ : ℝ, groupLaplacePDF d γ x * gammaPDFReal α β γ = groupLomaxPDF d α β x := by
  have hrpost : 0 < β + ‖x‖ := add_pos_of_pos_of_nonneg hβ (norm_nonneg _)
  have hαd : 0 < α + (d : ℝ) := by positivity
  have hae : (fun γ : ℝ ↦ groupLaplacePDF d γ x * gammaPDFReal α β γ) =ᵐ[volume]
      fun γ : ℝ ↦ groupLomaxPDF d α β x * gammaPDFReal (α + d) (β + ‖x‖) γ := by
    filter_upwards [Measure.ae_ne volume 0] with γ hγ0
    exact groupLaplacePDF_mul_gammaPDFReal_of_ne_zero d hα hβ hγ0 x
  rw [integral_congr_ae hae, integral_const_mul, integral_gammaPDFReal_eq_one hαd hrpost, mul_one]

private lemma measurable_groupLaplacePDF_prod (d : ℕ) :
    Measurable fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦ groupLaplacePDF d p.2 p.1 := by
  simp_rw [groupLaplacePDF_def, groupLaplaceNormConst_def]
  exact Measurable.ite (measurableSet_lt measurable_const measurable_snd) (by fun_prop)
    measurable_const

/-- Integrability of `groupLomaxPDF d α β` over `EuclideanSpace ℝ (Fin d)`. -/
theorem integrable_groupLomaxPDF (d : ℕ) (α β : ℝ) : Integrable (groupLomaxPDF d α β) := by
  by_cases h : 0 < α ∧ 0 < β
  · obtain ⟨hα, hβ⟩ := h
    obtain ⟨hρ_meas, hρ_nn, hρ_supp, hρ_ae, hρ_int, hρ_one⟩ := gammaPDFReal_trunc_pair hα hβ
    have hmarg : ∀ x : EuclideanSpace ℝ (Fin d),
        ∫ γ : ℝ, groupLaplacePDF d γ x * (if 0 < γ then gammaPDFReal α β γ else 0) =
          groupLomaxPDF d α β x := fun x ↦ by
      rw [← integral_groupLaplacePDF_mul_gammaPDFReal d hα hβ x]
      exact integral_congr_ae (hρ_ae.mono fun γ hγ ↦ congrArg (groupLaplacePDF d γ x * ·) hγ)
    exact (scaleMixture_integrable_and_integral_eq_one
      (measurable_groupLaplacePDF_prod d)
      (fun γ x ↦ groupLaplacePDF_nonneg d γ x)
      (fun γ _ ↦ integrable_groupLaplacePDF d γ)
      (fun γ hγ ↦ integral_groupLaplacePDF_eq_one d hγ)
      hρ_meas hρ_nn hρ_supp hρ_int hρ_one hmarg).1
  · rw [show groupLomaxPDF d α β = fun _ ↦ 0 from funext (groupLomaxPDF_of_nonpos d h)]
    exact integrable_zero _ _ _

/-- Normalization of `groupLomaxPDF d α β` for `0 < α` and `0 < β`. -/
theorem integral_groupLomaxPDF_eq_one (d : ℕ) {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    ∫ x : EuclideanSpace ℝ (Fin d), groupLomaxPDF d α β x = 1 := by
  obtain ⟨hρ_meas, hρ_nn, hρ_supp, hρ_ae, hρ_int, hρ_one⟩ := gammaPDFReal_trunc_pair hα hβ
  have hmarg : ∀ x : EuclideanSpace ℝ (Fin d),
      ∫ γ : ℝ, groupLaplacePDF d γ x * (if 0 < γ then gammaPDFReal α β γ else 0) =
        groupLomaxPDF d α β x := fun x ↦ by
    rw [← integral_groupLaplacePDF_mul_gammaPDFReal d hα hβ x]
    exact integral_congr_ae (hρ_ae.mono fun γ hγ ↦ congrArg (groupLaplacePDF d γ x * ·) hγ)
  exact (scaleMixture_integrable_and_integral_eq_one
    (measurable_groupLaplacePDF_prod d)
    (fun γ x ↦ groupLaplacePDF_nonneg d γ x)
    (fun γ _ ↦ integrable_groupLaplacePDF d γ)
    (fun γ hγ ↦ integral_groupLaplacePDF_eq_one d hγ)
    hρ_meas hρ_nn hρ_supp hρ_int hρ_one hmarg).2

/-- Zero first coordinate moment of `groupLomaxPDF`. -/
theorem integral_coord_groupLomaxPDF_eq_zero (d : ℕ) (α β : ℝ) (i : Fin d) :
    ∫ x : EuclideanSpace ℝ (Fin d), x i * groupLomaxPDF d α β x = 0 := by
  have hodd : Function.Odd
      (fun x : EuclideanSpace ℝ (Fin d) ↦ x i * groupLomaxPDF d α β x) := by
    intro x
    by_cases h : 0 < α ∧ 0 < β
    · simp only [PiLp.neg_apply, groupLomaxPDF_of_pos d h.1 h.2, norm_neg]; ring
    · simp [groupLomaxPDF_of_nonpos d h]
  exact MeasureTheory.integral_eq_zero_of_odd hodd

/-- Exact second-moment covariance identity for `groupLomaxPDF` (line 694):
for `2 < α` and `0 < β`, `∫ x, x i * x j * groupLomaxPDF d α β x =
if i = j then (d + 1) * β^2 / ((α - 1) * (α - 2)) else 0`. -/
theorem integral_mul_groupLomaxPDF {d : ℕ} {α β : ℝ} (hα : 2 < α) (hβ : 0 < β) (i j : Fin d) :
    ∫ x : EuclideanSpace ℝ (Fin d), x i * x j * groupLomaxPDF d α β x =
      if i = j then ((d : ℝ) + 1) * β ^ 2 / ((α - 1) * (α - 2)) else 0 := by
  have hα0 : 0 < α := by linarith
  obtain ⟨hρ_meas, hρ_nn, hρ_supp, hρ_ae, _, _⟩ := gammaPDFReal_trunc_pair hα0 hβ
  have hwr_int : Integrable (fun γ : ℝ ↦ (((d : ℝ) + 1) / γ ^ 2) *
      (if 0 < γ then gammaPDFReal α β γ else 0)) :=
    ((integrable_inv_sq_mul_gammaPDFReal hα hβ).const_mul ((d : ℝ) + 1)).congr
      (hρ_ae.mono fun γ hγ ↦ by
        change ((d : ℝ) + 1) * ((γ ^ 2)⁻¹ * gammaPDFReal α β γ) =
          (((d : ℝ) + 1) / γ ^ 2) * (if 0 < γ then gammaPDFReal α β γ else 0)
        dsimp only at hγ; rw [hγ]; ring)
  have hwr_mean : ∫ γ : ℝ, (((d : ℝ) + 1) / γ ^ 2) *
      (if 0 < γ then gammaPDFReal α β γ else 0) =
      ((d : ℝ) + 1) * β ^ 2 / ((α - 1) * (α - 2)) := by
    have hcongr : (fun γ : ℝ ↦
        (((d : ℝ) + 1) / γ ^ 2) * (if 0 < γ then gammaPDFReal α β γ else 0)) =ᵐ[volume]
        fun γ : ℝ ↦ ((d : ℝ) + 1) * ((γ ^ 2)⁻¹ * gammaPDFReal α β γ) := hρ_ae.mono fun γ hγ ↦ by
      change (((d : ℝ) + 1) / γ ^ 2) * (if 0 < γ then gammaPDFReal α β γ else 0) =
        ((d : ℝ) + 1) * ((γ ^ 2)⁻¹ * gammaPDFReal α β γ)
      dsimp only at hγ; rw [hγ]; ring
    rw [integral_congr_ae hcongr, integral_const_mul, integral_inv_sq_mul_gammaPDFReal hα hβ]; ring
  have hmarg : ∀ x : EuclideanSpace ℝ (Fin d),
      ∫ γ : ℝ, groupLaplacePDF d γ x * (if 0 < γ then gammaPDFReal α β γ else 0) =
        groupLomaxPDF d α β x := fun x ↦ by
    rw [← integral_groupLaplacePDF_mul_gammaPDFReal d hα0 hβ x]
    exact integral_congr_ae (hρ_ae.mono fun γ hγ ↦ congrArg (groupLaplacePDF d γ x * ·) hγ)
  exact (scaleMixture_second_moment
    (fun γ _ ↦ by positivity)
    (measurable_groupLaplacePDF_prod d)
    (fun γ x ↦ groupLaplacePDF_nonneg d γ x)
    (fun γ hγ ↦ integrable_mul_groupLaplacePDF d hγ)
    (fun γ hγ ↦ integral_mul_groupLaplacePDF hγ)
    hρ_meas hρ_nn hρ_supp hwr_int hwr_mean hmarg i j).2

end GroupLomax

end Papers.arxiv_2604_05913
