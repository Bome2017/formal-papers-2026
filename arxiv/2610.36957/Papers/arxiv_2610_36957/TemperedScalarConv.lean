module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Satyajyoti Achar, Md Hasan Ali Biswas,
   Ramesh Manna, "Characterization of Fourier transform of Hilbert space Valued functions",
   arXiv:2610.36957 (v1), https://arxiv.org/abs/2610.36957v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Distribution.FourierMultiplier
public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
public import Mathlib.Analysis.Fourier.Convolution

import TauCeti.Analysis.Distribution.SchwartzSpace.Convolution

/-!
# Scalar Tempered-Schwartz Convolution

This module defines spatial reflection on `𝓢(ℝⁿ, ℂ)` and convolution `f * g` between a scalar
tempered distribution `f ∈ 𝓢'(ℝⁿ, ℂ)` and a scalar Schwartz function `g ∈ 𝓢(ℝⁿ, ℂ)`, together
with its Fourier multiplier identification, embedding compatibility, and Fourier / inverse Fourier
intertwining identities used in `CitedAleskerLemmas.lean`, `CitedAleskerCore.lean`, and
`CitedClassical.lean`.

## Main declarations

* `Papers.arxiv_2610_36957.scalarReflect`, `scalarReflect_def`, `scalarReflect_apply`: spatial
  reflection `g ↦ (x ↦ g (-x))` on `𝓢(ℝⁿ, ℂ)`.
* `Papers.arxiv_2610_36957.temperedConv`, `temperedConv_def`, `temperedConv_apply`:
  tempered-Schwartz convolution `𝓢'(ℝⁿ, ℂ) → 𝓢(ℝⁿ, ℂ) → 𝓢'(ℝⁿ, ℂ)`.
* `Papers.arxiv_2610_36957.temperedConv_eq_fourierMultiplierCLM`,
  `Papers.arxiv_2610_36957.temperedConv_coe_eq`: Fourier multiplier and Schwartz embedding
  compatibility.
* `Papers.arxiv_2610_36957.fourier_temperedConv`,
  `Papers.arxiv_2610_36957.fourier_smulLeftCLM_tempered`,
  `Papers.arxiv_2610_36957.fourierInv_temperedConv`,
  `Papers.arxiv_2610_36957.fourierInv_smulLeftCLM_tempered`: Fourier exchange identities.

## Source correspondence

* `Fourier_Char.tex` (arXiv:2610.36957v1): Section 1, background
  machinery for `th: 1.2` (`L62-68`) and `th: alesker` (`L53-60`).
-/

public section

open Complex MeasureTheory
open scoped FourierTransform RealInnerProductSpace SchwartzMap

namespace Papers.arxiv_2610_36957

private abbrev Euc (n : ℕ) := EuclideanSpace ℝ (Fin n)

section TemperedConvolution

/-- Spatial reflection `(scalarReflect g)(x) = g(-x)` on `𝓢(ℝⁿ, ℂ)`. -/
noncomputable def scalarReflect {n : ℕ} :
    𝓢(EuclideanSpace ℝ (Fin n), ℂ) →L[ℂ] 𝓢(EuclideanSpace ℝ (Fin n), ℂ) :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (ContinuousLinearEquiv.neg ℝ)

/-- Definitional unfolding of `scalarReflect`. -/
theorem scalarReflect_def {n : ℕ} :
    scalarReflect (n := n) =
      SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (ContinuousLinearEquiv.neg ℝ) := by
  rfl

/-- Pointwise evaluation of `scalarReflect`. -/
@[simp, grind =]
theorem scalarReflect_apply {n : ℕ} (g : 𝓢(EuclideanSpace ℝ (Fin n), ℂ))
    (x : EuclideanSpace ℝ (Fin n)) :
    scalarReflect g x = g (-x) := by
  rfl

/-- Convolution `f * g` of a scalar tempered distribution `f ∈ 𝓢'(ℝⁿ, ℂ)` with a scalar Schwartz
function `g ∈ 𝓢(ℝⁿ, ℂ)`, defined by `(temperedConv f g) φ = f (scalarReflect g ⋆ φ)`. -/
noncomputable def temperedConv {n : ℕ} (f : 𝓢'(EuclideanSpace ℝ (Fin n), ℂ))
    (g : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) : 𝓢'(EuclideanSpace ℝ (Fin n), ℂ) :=
  PointwiseConvergenceCLM.precomp ℂ
    (SchwartzMap.convolution (ContinuousLinearMap.lsmul ℂ ℂ) (scalarReflect g)) f

/-- Definitional unfolding of `temperedConv`. -/
theorem temperedConv_def {n : ℕ} (f : 𝓢'(EuclideanSpace ℝ (Fin n), ℂ))
    (g : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) :
    temperedConv f g = PointwiseConvergenceCLM.precomp ℂ
      (SchwartzMap.convolution (ContinuousLinearMap.lsmul ℂ ℂ) (scalarReflect g)) f := by
  rfl

/-- Evaluation of `temperedConv f g` on a Schwartz test function `φ`. -/
@[simp, grind =]
theorem temperedConv_apply {n : ℕ} (f : 𝓢'(EuclideanSpace ℝ (Fin n), ℂ))
    (g φ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) :
    temperedConv f g φ =
      f (SchwartzMap.convolution (ContinuousLinearMap.lsmul ℂ ℂ) (scalarReflect g) φ) := by
  rfl

private theorem fourierInv_scalarReflect {n : ℕ} (g : 𝓢(Euc n, ℂ)) :
    (𝓕⁻ (scalarReflect g) : 𝓢(Euc n, ℂ)) = 𝓕 g := by
  ext ξ
  rw [SchwartzMap.fourierInv_coe, SchwartzMap.fourier_coe, Real.fourierInv_eq, Real.fourier_eq,
    ← MeasureTheory.integral_neg_eq_self]
  exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by simp [inner_neg_left])

private theorem fourier_scalarReflect_fourier {n : ℕ} (g : 𝓢(Euc n, ℂ)) :
    (𝓕 (scalarReflect (𝓕 g : 𝓢(Euc n, ℂ))) : 𝓢(Euc n, ℂ)) = g := by
  have h : (𝓕 (scalarReflect (𝓕 g : 𝓢(Euc n, ℂ))) : 𝓢(Euc n, ℂ)) = 𝓕⁻ (𝓕 g : 𝓢(Euc n, ℂ)) := by
    ext x
    rw [SchwartzMap.fourier_coe, SchwartzMap.fourierInv_coe, Real.fourier_eq, Real.fourierInv_eq,
      ← MeasureTheory.integral_neg_eq_self]
    exact integral_congr_ae (Filter.Eventually.of_forall fun ξ ↦ by simp [inner_neg_left])
  exact h.trans (FourierTransform.fourierInv_fourier_eq g)

/-- Agreement of `temperedConv f g` with the Fourier multiplier operator of symbol `𝓕 g`. -/
theorem temperedConv_eq_fourierMultiplierCLM {n : ℕ}
    (f : 𝓢'(EuclideanSpace ℝ (Fin n), ℂ)) (g : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) :
    temperedConv f g =
      TemperedDistribution.fourierMultiplierCLM ℂ
        ((𝓕 g : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) : EuclideanSpace ℝ (Fin n) → ℂ) f := by
  ext φ
  rw [temperedConv_apply, TemperedDistribution.fourierMultiplierCLM_apply_apply]
  congr 1
  let ψ₁ : 𝓢(Euc n, ℂ) :=
    SchwartzMap.convolution (ContinuousLinearMap.lsmul ℂ ℂ) (scalarReflect g) φ
  let ψ₂ : 𝓢(Euc n, ℂ) :=
    SchwartzMap.smulLeftCLM ℂ ((𝓕 g : 𝓢(Euc n, ℂ)) : Euc n → ℂ) (𝓕⁻ φ : 𝓢(Euc n, ℂ))
  change ψ₁ = 𝓕 ψ₂
  rw [← FourierTransform.fourier_fourierInv_eq (F := 𝓢(Euc n, ℂ)) ψ₁]
  congr 1
  ext ξ
  rw [SchwartzMap.fourierInv_convolution_apply, fourierInv_scalarReflect,
    ContinuousLinearMap.lsmul_apply,
    SchwartzMap.smulLeftCLM_apply_apply (𝓕 g : 𝓢(Euc n, ℂ)).hasTemperateGrowth,
    smul_eq_mul]

/-- Compatibility of `temperedConv` with the canonical embedding `𝓢(ℝⁿ, ℂ) → 𝓢'(ℝⁿ, ℂ)`. -/
theorem temperedConv_coe_eq {n : ℕ} (f g : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) :
    temperedConv (f : 𝓢'(EuclideanSpace ℝ (Fin n), ℂ)) g =
      ((SchwartzMap.convolution (ContinuousLinearMap.lsmul ℂ ℂ) f g) :
        𝓢'(EuclideanSpace ℝ (Fin n), ℂ)) := by
  rw [temperedConv_eq_fourierMultiplierCLM]
  have h1 := TemperedDistribution.fourierMultiplierCLM_toTemperedDistributionCLM_eq (F := ℂ)
    (𝓕 g : 𝓢(Euc n, ℂ)).hasTemperateGrowth f
  have h2 : SchwartzMap.fourierMultiplierCLM ℂ ((𝓕 g : 𝓢(Euc n, ℂ)) : Euc n → ℂ) f =
      SchwartzMap.convolution (ContinuousLinearMap.lsmul ℂ ℂ) f g := by
    rw [SchwartzMap.fourierMultiplierCLM_eq_convolution, FourierTransform.fourierInv_fourier_eq]
    have hflip : (ContinuousLinearMap.lsmul ℂ ℂ).flip = ContinuousLinearMap.lsmul ℂ ℂ :=
      ContinuousLinearMap.ext fun a ↦ ContinuousLinearMap.ext fun b ↦ mul_comm b a
    conv_rhs => rw [← SchwartzMap.convolution_flip, hflip]
  exact h1.trans (congrArg _ h2)

/-- Fourier transform of tempered-Schwartz convolution: `𝓕 (temperedConv f g)` equals
pointwise multiplication by `𝓕 g` applied to `𝓕 f`. -/
theorem fourier_temperedConv {n : ℕ} (f : 𝓢'(EuclideanSpace ℝ (Fin n), ℂ))
    (g : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) :
    (𝓕 (temperedConv f g) : 𝓢'(EuclideanSpace ℝ (Fin n), ℂ)) =
      TemperedDistribution.smulLeftCLM ℂ
        ((𝓕 g : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) : EuclideanSpace ℝ (Fin n) → ℂ) (𝓕 f) := by
  rw [temperedConv_eq_fourierMultiplierCLM, TemperedDistribution.fourierMultiplierCLM_apply,
    FourierTransform.fourier_fourierInv_eq]

/-- Fourier transform of pointwise multiplication by a Schwartz function on `𝓢'(ℝⁿ, ℂ)`:
`𝓕 (g · f) = temperedConv (𝓕 f) (𝓕 g)`. -/
theorem fourier_smulLeftCLM_tempered {n : ℕ} (f : 𝓢'(EuclideanSpace ℝ (Fin n), ℂ))
    (g : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) :
    (𝓕 (TemperedDistribution.smulLeftCLM ℂ
        (g : EuclideanSpace ℝ (Fin n) → ℂ) f) : 𝓢'(EuclideanSpace ℝ (Fin n), ℂ)) =
      temperedConv (𝓕 f) (𝓕 g) := by
  ext φ
  rw [TemperedDistribution.fourier_apply, TemperedDistribution.smulLeftCLM_apply_apply,
    temperedConv_apply, TemperedDistribution.fourier_apply]
  congr 1
  rw [SchwartzMap.fourier_convolution, fourier_scalarReflect_fourier]
  ext x
  simp [SchwartzMap.smulLeftCLM_apply_apply g.hasTemperateGrowth]

/-- Inverse Fourier transform of tempered-Schwartz convolution: `𝓕⁻ (temperedConv f g)` equals
pointwise multiplication by `𝓕⁻ g` applied to `𝓕⁻ f`. -/
theorem fourierInv_temperedConv {n : ℕ} (f : 𝓢'(EuclideanSpace ℝ (Fin n), ℂ))
    (g : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) :
    (𝓕⁻ (temperedConv f g) : 𝓢'(EuclideanSpace ℝ (Fin n), ℂ)) =
      TemperedDistribution.smulLeftCLM ℂ
        ((𝓕⁻ g : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) : EuclideanSpace ℝ (Fin n) → ℂ) (𝓕⁻ f) := by
  have h := fourier_smulLeftCLM_tempered (𝓕⁻ f : 𝓢'(Euc n, ℂ)) (𝓕⁻ g : 𝓢(Euc n, ℂ))
  rw [FourierTransform.fourier_fourierInv_eq, FourierTransform.fourier_fourierInv_eq] at h
  rw [← h, FourierTransform.fourierInv_fourier_eq]

/-- Inverse Fourier transform of pointwise multiplication by a Schwartz function on `𝓢'(ℝⁿ, ℂ)`:
`𝓕⁻ (g · f) = temperedConv (𝓕⁻ f) (𝓕⁻ g)`. -/
theorem fourierInv_smulLeftCLM_tempered {n : ℕ} (f : 𝓢'(EuclideanSpace ℝ (Fin n), ℂ))
    (g : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) :
    (𝓕⁻ (TemperedDistribution.smulLeftCLM ℂ
        (g : EuclideanSpace ℝ (Fin n) → ℂ) f) : 𝓢'(EuclideanSpace ℝ (Fin n), ℂ)) =
      temperedConv (𝓕⁻ f) (𝓕⁻ g) := by
  have h := fourier_temperedConv (𝓕⁻ f : 𝓢'(Euc n, ℂ)) (𝓕⁻ g : 𝓢(Euc n, ℂ))
  rw [FourierTransform.fourier_fourierInv_eq, FourierTransform.fourier_fourierInv_eq] at h
  rw [← h, FourierTransform.fourierInv_fourier_eq]

end TemperedConvolution

end Papers.arxiv_2610_36957
