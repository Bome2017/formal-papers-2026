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

public import Mathlib.Topology.Algebra.Module.Determinant
public import Papers.arxiv_2610_36957.ContinuousSteps4To6

import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import TauCeti.Analysis.Distribution.SchwartzSpace.Fourier
import TauCeti.Analysis.Distribution.SchwartzSpace.Gaussian
import TauCeti.Analysis.Fourier.ChangeOfVariables

/-!
# Continuous Fourier Transform Characterization on `𝓢(ℝⁿ, H)`

This module proves the main continuous characterization theorems, corollaries, basis-independence
and additivity remarks, and non-vacuity witnesses of
`Fourier_Char.tex` (`arXiv:2610.36957v1`) for every dimension `n : ℕ`
under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2610_36957.th_main_th_r_1`: characterization of convolution-and-product
  preserving bijections `T` on `𝓢(ℝⁿ, H)`.
* `Papers.arxiv_2610_36957.th_main_th_r`: characterization of bijections `U` on `𝓢(ℝⁿ, H)`
  intertwining `(⧆)⊛` and `(■)⊗` under the repaired hypothesis `U' (δ_0^k) ∈ H`.
* `Papers.arxiv_2610_36957.cor_main_th_cor`: exact Fourier characterization (up to linear
  coordinate change with `|det B| = 1` and optional coordinatewise conjugation) under the
  dilated-Gaussian condition `U (g_k^ε) ξ = g_k (ε ξ)`.
* `Papers.arxiv_2610_36957.cor_main_th_involution`: characterization when `U^2` equals
  reflection on `S_H'` and only one of the two convolution-product intertwining laws is assumed.
* `Papers.arxiv_2610_36957.remark_beta_basis_independent`,
  `Papers.arxiv_2610_36957.remark_additive_beta`: Section 3 remarks (`L1327-1337`).
* `Papers.arxiv_2610_36957.nonvacuity_th_main_th_r_1`,
  `Papers.arxiv_2610_36957.nonvacuity_th_main_th_r`: joint inhabitation witnesses on the
  infinite-dimensional separable Hilbert space `ℓ²(ℕ, ℂ)` in dimension `n = 2`.

## Source correspondence

* `Fourier_Char.tex` (arXiv:2610.36957v1):
  Section 1 (`th: main th r` `L180-192`, `th: main th r 1` `L206-216`), Section 3 remarks
  (`L1327-1337`), and Corollaries (`cor: main th cor` `L1344-1357`, involution corollary
  `L1359-1378`).

## Formalization Notes

* In `th: main th r` (`L185`) and `L1362`, literal `U(e_k) ∈ H` is impossible for `n ≥ 1`
  (`erratum_continuous_Ue_impossible`); `th_main_th_r`, `cor_main_th_cor`, and
  `cor_main_th_involution` use the repaired condition `U' (δ_0^k) ∈ H`.
-/

public section

open Complex Filter MeasureTheory Set TopologicalSpace
open scoped BigOperators Convolution FourierTransform RealInnerProductSpace SchwartzMap Topology

namespace Papers.arxiv_2610_36957

section ContinuousHelpers

variable {n : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

private theorem distReflect_distTripleProd (Λ : SchwartzDual n H)
    (g h : 𝓢(EuclideanSpace ℝ (Fin n), H)) :
    distReflect (distTripleProd Λ g h) =
      distTripleProd (distReflect Λ) (reflectCLM _ H g) (reflectCLM _ H h) := by
  ext φ
  simp [distReflect_apply, distTripleProd_apply]

private theorem distReflect_constDist (v : H) :
    distReflect (constDist (n := n) v) = constDist (n := n) v := by
  ext φ
  rw [distReflect_apply, constDist_apply, constDist_apply,
    ← integral_neg_eq_self (μ := volume) _]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  simp [reflectCLM_apply]

end ContinuousHelpers

section ContinuousCharacterization

variable {n : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private theorem distFourier_constDist_eq (v : H) :
    distFourier (constDist (n := n) v) = deltaVec 0 v := by
  ext φ
  rw [distFourier_apply, constDist_apply, deltaVec_apply]
  have hint : Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦ 𝓕⁻ φ x) := (𝓕⁻ φ).integrable
  have hL : (∫ x : EuclideanSpace ℝ (Fin n), inner ℂ v (𝓕⁻ φ x)) =
      inner ℂ v (∫ x : EuclideanSpace ℝ (Fin n), 𝓕⁻ φ x) := by
    simpa only [innerSL_apply_apply] using (innerSL ℂ v).integral_comp_comm hint
  rw [hL]
  congr 1
  have hinv : 𝓕 (𝓕⁻ φ : 𝓢(EuclideanSpace ℝ (Fin n), H)) = φ :=
    FourierTransform.fourier_fourierInv_eq φ
  have hF := congrArg (fun g : 𝓢(EuclideanSpace ℝ (Fin n), H) ↦ g 0) hinv
  rw [SchwartzMap.fourier_coe, Real.fourier_eq] at hF
  simpa using hF

private theorem fourierInv_tensorVec (φ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) (v : H) :
    𝓕⁻ (tensorVec φ v) = tensorVec (𝓕⁻ φ) v := by
  ext x
  rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq, tensorVec_apply,
    SchwartzMap.fourierInv_coe, Real.fourierInv_eq]
  have hφ : Integrable (fun ξ : EuclideanSpace ℝ (Fin n) ↦
      Real.fourierChar (inner ℝ ξ x) • φ ξ) :=
    φ.integrable.norm.mono'
      (((Real.continuous_fourierChar.comp (continuous_id.inner continuous_const)).smul
        φ.continuous).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun ξ ↦ by simp [Circle.norm_smul])
  have heq : (fun ξ : EuclideanSpace ℝ (Fin n) ↦
      Real.fourierChar (inner ℝ ξ x) • tensorVec φ v ξ) =
      fun ξ ↦ (ContinuousLinearMap.toSpanSingleton ℂ v)
        (Real.fourierChar (inner ℝ ξ x) • φ ξ) := by
    ext ξ
    simp [tensorVec_apply, Circle.smul_def, smul_smul]
  rw [heq, (ContinuousLinearMap.toSpanSingleton ℂ v).integral_comp_comm hφ]
  rfl

private theorem distFourier_isOrthoTo (Λ : SchwartzDual n H) (v : H)
    (hΛ : IsOrthoTo Λ v) : IsOrthoTo (distFourier Λ) v := fun φ ↦ by
  rw [distFourier_apply, fourierInv_tensorVec]
  exact hΛ (𝓕⁻ φ)

private theorem distFourier_distFourier (Λ : SchwartzDual n H) :
    distFourier (distFourier Λ) = distReflect Λ := by
  ext φ
  rw [distFourier_apply, distFourier_apply, distReflect_apply]
  congr 1
  ext x
  rw [reflectCLM_apply, SchwartzMap.fourierInv_apply_eq_fourier_neg,
    FourierTransform.fourier_fourierInv_eq]

private theorem distReflect_distTripleConv (Λ : SchwartzDual n H)
    (g h : 𝓢(EuclideanSpace ℝ (Fin n), H)) :
    distReflect (distTripleConv Λ g h) =
      distTripleConv (distReflect Λ) (reflectCLM _ H g) (reflectCLM _ H h) := by
  ext φ
  simp [distReflect_apply, distTripleConv_apply]

private theorem distFourier_deltaCoord_zero (e : HilbertBasis ℕ ℂ H) (k : ℕ) :
    distFourier (deltaCoord (n := n) e 0 k) = constDist (n := n) (e k) := by
  have h : deltaCoord (n := n) e 0 k = distFourier (constDist (n := n) (e k)) :=
    (distFourier_constDist_eq (e k)).symm
  rw [h, distFourier_distFourier, distReflect_constDist]

/-- Main convolution-and-product preserving characterization theorem (`th: main th r 1`,
`L206-216`): every bijection `T : S_H → S_H` with bijective extension `T' : S_H' → S_H'`
preserving `(⧆)⊛`, `(■)⊗`, `IsOrthoTo · (e k)`, `constDist (e k) ∈ H`, and reflection satisfies
`⟨T g ξ, T f ξ⟩ = ⟨g (B ξ), f (B ξ)⟩` or `⟨f (B ξ), g (B ξ)⟩` for some invertible continuous
real-linear map `B : ℝⁿ ≃L[ℝ] ℝⁿ`. Valid for every `n : ℕ`. -/
theorem th_main_th_r_1 (e : HilbertBasis ℕ ℂ H)
    (T : 𝓢(EuclideanSpace ℝ (Fin n), H) → 𝓢(EuclideanSpace ℝ (Fin n), H))
    (T' : SchwartzDual n H → SchwartzDual n H)
    (hT_bij : Function.Bijective T) (hT'_bij : Function.Bijective T')
    (hext : ∀ f, T' (embedSchwartz f) = embedSchwartz (T f))
    (hconv : ∀ Λ g h, T' (distTripleConv Λ g h) = distTripleConv (T' Λ) (T g) (T h))
    (hprod : ∀ Λ g h, T' (distTripleProd Λ g h) = distTripleProd (T' Λ) (T g) (T h))
    (h_ortho : ∀ Λ k, IsOrthoTo Λ (e k) → IsOrthoTo (T' Λ) (e k))
    (h_const : ∀ k : ℕ, ∃ v : H, T' (constDist (e k)) = constDist v)
    (h_refl : ∀ f, T (reflectCLM _ H f) = reflectCLM _ H (T f)) :
    ∃ B : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n),
      (∀ (f g : 𝓢(EuclideanSpace ℝ (Fin n), H)) (ξ : EuclideanSpace ℝ (Fin n)),
        inner ℂ (T g ξ) (T f ξ) = inner ℂ (g (B ξ)) (f (B ξ))) ∨
      (∀ (f g : 𝓢(EuclideanSpace ℝ (Fin n), H)) (ξ : EuclideanSpace ℝ (Fin n)),
        inner ℂ (T g ξ) (T f ξ) = inner ℂ (f (B ξ)) (g (B ξ))) := by
  obtain ⟨_, T₁, T₁', _, hT₁_bij, hT₁'_bij, h1_ext, h1_conv, h1_prod, h1_ortho, h1_refl, h1_ek,
      h1_inner⟩ :=
    diagUnitary_normalize e hT_bij hT'_bij hext hconv hprod h_ortho h_refl h_const
  obtain ⟨u, γ, hγ_norm, hu_add, hdelta⟩ :=
    step6_delta_x e hT₁_bij hT₁'_bij h1_ext h1_conv h1_prod h1_ortho h1_refl h1_ek 0
  have hγ : γ ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hγ_norm; norm_num at hγ_norm
  obtain ⟨B, hB⟩ := th_main_th_r_1_of_delta_action e T₁ T₁' hT₁_bij hT₁'_bij h1_ext h1_conv
    h1_prod h1_ortho h1_refl h1_ek u γ hγ hu_add hdelta
  refine ⟨B, ?_⟩
  simpa only [h1_inner] using hB

/-- Main Fourier transform characterization theorem (`th: main th r`, `L180-192`, with the
repaired condition `U' (δ_0^k) ∈ H`): every bijection `U : S_H → S_H` with bijective extension
`U' : S_H' → S_H'` exchanging `(⧆)⊛` and `(■)⊗` and preserving `IsOrthoTo · (e k)`,
`U' (δ_0^k) ∈ H`, and reflection satisfies `⟨U g ω, U f ω⟩ = ⟨𝓕 g (B ω), 𝓕 f (B ω)⟩` or
`⟨𝓕 f (B ω), 𝓕 g (B ω)⟩` for some `B : ℝⁿ ≃L[ℝ] ℝⁿ`. Valid for every `n : ℕ`. -/
theorem th_main_th_r (e : HilbertBasis ℕ ℂ H)
    (U : 𝓢(EuclideanSpace ℝ (Fin n), H) → 𝓢(EuclideanSpace ℝ (Fin n), H))
    (U' : SchwartzDual n H → SchwartzDual n H)
    (hU_bij : Function.Bijective U) (hU'_bij : Function.Bijective U')
    (hext : ∀ f, U' (embedSchwartz f) = embedSchwartz (U f))
    (hU_conv : ∀ Λ g h, U' (distTripleConv Λ g h) = distTripleProd (U' Λ) (U g) (U h))
    (hU_prod : ∀ Λ g h, U' (distTripleProd Λ g h) = distTripleConv (U' Λ) (U g) (U h))
    (h_ortho : ∀ Λ k, IsOrthoTo Λ (e k) → IsOrthoTo (U' Λ) (e k))
    (h_const : ∀ k : ℕ, ∃ v : H, U' (deltaCoord e 0 k) = constDist v)
    (h_refl : ∀ f, U (reflectCLM _ H f) = reflectCLM _ H (U f)) :
    ∃ B : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n),
      (∀ (f g : 𝓢(EuclideanSpace ℝ (Fin n), H)) (ω : EuclideanSpace ℝ (Fin n)),
        inner ℂ (U g ω) (U f ω) = inner ℂ (𝓕 g (B ω)) (𝓕 f (B ω))) ∨
      (∀ (f g : 𝓢(EuclideanSpace ℝ (Fin n), H)) (ω : EuclideanSpace ℝ (Fin n)),
        inner ℂ (U g ω) (U f ω) = inner ℂ (𝓕 f (B ω)) (𝓕 g (B ω))) := by
  let eF : 𝓢(EuclideanSpace ℝ (Fin n), H) ≃ 𝓢(EuclideanSpace ℝ (Fin n), H) :=
    ⟨fun f ↦ 𝓕 f, 𝓕⁻, FourierTransform.fourierInv_fourier_eq,
      FourierTransform.fourier_fourierInv_eq⟩
  let eF' : SchwartzDual n H ≃ SchwartzDual n H :=
    ⟨distFourier, distFourierInv, distFourierInv_distFourier, distFourier_distFourierInv⟩
  let T : 𝓢(EuclideanSpace ℝ (Fin n), H) → 𝓢(EuclideanSpace ℝ (Fin n), H) := fun f ↦ U (eF f)
  let T' : SchwartzDual n H → SchwartzDual n H := fun Λ ↦ U' (eF' Λ)
  obtain ⟨B₁, hB₁⟩ := th_main_th_r_1 e T T'
    (hU_bij.comp eF.bijective) (hU'_bij.comp eF'.bijective)
    (fun f ↦ by dsimp [T, T', eF, eF']; rw [distFourier_embedSchwartz, hext])
    (fun Λ g h ↦ by dsimp [T, T', eF, eF']; rw [distFourier_distTripleConv, hU_prod])
    (fun Λ g h ↦ by dsimp [T, T', eF, eF']; rw [distFourier_distTripleProd, hU_conv])
    (fun Λ k hΛ ↦ h_ortho _ k (distFourier_isOrthoTo Λ (e k) hΛ))
    (fun k ↦ by
      obtain ⟨v, hv⟩ := h_const k
      refine ⟨v, ?_⟩
      dsimp [T', eF']
      rw [distFourier_constDist_eq]
      exact hv)
    (fun f ↦ by
      dsimp [T, eF]
      rw [fourier_reflectCLM, h_refl])
  let B : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n) :=
    B₁.trans (ContinuousLinearEquiv.neg ℝ)
  have hB_apply (f : 𝓢(EuclideanSpace ℝ (Fin n), H)) (ω : EuclideanSpace ℝ (Fin n)) :
      (𝓕⁻ f) (B₁ ω) = 𝓕 f (B ω) := by
    change (𝓕⁻ f) (B₁ ω) = 𝓕 f (-(B₁ ω))
    exact SchwartzMap.fourierInv_apply_eq_fourier_neg f (B₁ ω)
  refine ⟨B, ?_⟩
  rcases hB₁ with h | h
  · left; intro f g ω
    have h1 := h (𝓕⁻ f) (𝓕⁻ g) ω
    dsimp [T, eF] at h1
    rw [FourierTransform.fourier_fourierInv_eq, FourierTransform.fourier_fourierInv_eq,
      hB_apply g ω, hB_apply f ω] at h1
    exact h1
  · right; intro f g ω
    have h1 := h (𝓕⁻ f) (𝓕⁻ g) ω
    dsimp [T, eF] at h1
    rw [FourierTransform.fourier_fourierInv_eq, FourierTransform.fourier_fourierInv_eq,
      hB_apply f ω, hB_apply g ω] at h1
    exact h1

/-- Exact Fourier characterization (`cor: main th cor`, `L1344-1357`): adding
`U (g_k^ε) ξ = g_k (ε ξ)` to `th_main_th_r` pins `U` down to either `f ↦ 𝓕 f ∘ B` or its
basiswise conjugate, with `|det B| = 1`. -/
theorem cor_main_th_cor (e : HilbertBasis ℕ ℂ H)
    (U : 𝓢(EuclideanSpace ℝ (Fin n), H) → 𝓢(EuclideanSpace ℝ (Fin n), H))
    (U' : SchwartzDual n H → SchwartzDual n H)
    (hU_bij : Function.Bijective U) (hU'_bij : Function.Bijective U')
    (hext : ∀ f, U' (embedSchwartz f) = embedSchwartz (U f))
    (hU_conv : ∀ Λ g h, U' (distTripleConv Λ g h) = distTripleProd (U' Λ) (U g) (U h))
    (hU_prod : ∀ Λ g h, U' (distTripleProd Λ g h) = distTripleConv (U' Λ) (U g) (U h))
    (h_ortho : ∀ Λ k, IsOrthoTo Λ (e k) → IsOrthoTo (U' Λ) (e k))
    (h_const : ∀ k : ℕ, ∃ v : H, U' (deltaCoord e 0 k) = constDist v)
    (h_refl : ∀ f, U (reflectCLM _ H f) = reflectCLM _ H (U f))
    (hU_gauss : ∀ (k : ℕ) (ε : ℝ) (hε : 0 < ε) (ξ : EuclideanSpace ℝ (Fin n)),
      U (dilatedGaussianVec ε hε (e k)) ξ =
        Complex.exp (-((Real.pi : ℂ) * (‖ε • ξ‖ ^ 2 : ℂ))) • e k) :
    ∃ B : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n),
      |(B : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)).det| = 1 ∧
      ((∀ (f : 𝓢(EuclideanSpace ℝ (Fin n), H)) (ω : EuclideanSpace ℝ (Fin n)),
          U f ω = 𝓕 f (B ω)) ∨
       (∀ (f : 𝓢(EuclideanSpace ℝ (Fin n), H)) (ω : EuclideanSpace ℝ (Fin n)),
          U f ω = ∑' k : ℕ, starRingEnd ℂ (inner ℂ (e k) (𝓕 f (B ω))) • e k)) := by
  obtain ⟨B, hB⟩ := th_main_th_r e U U' hU_bij hU'_bij hext hU_conv hU_prod h_ortho h_const h_refl
  have hexp_tend (v : EuclideanSpace ℝ (Fin n)) :
      Tendsto (fun ε : ℝ ↦ Complex.exp (-((Real.pi : ℂ) * (‖ε • v‖ ^ 2 : ℂ))))
        (𝓝[>] 0) (𝓝 1) := by
    have hc : Continuous
        (fun ε : ℝ ↦ Complex.exp (-((Real.pi : ℂ) * (‖ε • v‖ ^ 2 : ℂ)))) := by
      fun_prop
    have h0 : Complex.exp (-((Real.pi : ℂ) * (‖(0 : ℝ) • v‖ ^ 2 : ℂ))) = 1 := by simp
    simpa [h0] using (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
  have hdet : |(B : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)).det| = 1 := by
    let hpi : (0 : ℝ) < (Real.pi : ℂ).re := by simp [Real.pi_pos]
    let g₀ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ) := SchwartzMap.gaussian hpi
    let g₁ := dilatedGaussianVec (n := n) 1 zero_lt_one (e 0)
    have hnorm_sq (ξ : EuclideanSpace ℝ (Fin n)) :
        inner ℂ (U g₁ ξ) (U g₁ ξ) = inner ℂ (𝓕 g₁ (B ξ)) (𝓕 g₁ (B ξ)) := by
      rcases hB with h | h
      · exact h g₁ g₁ ξ
      · exact h g₁ g₁ ξ
    have hUg1 (ξ : EuclideanSpace ℝ (Fin n)) : U g₁ ξ = g₀ ξ • e 0 := by
      have h := hU_gauss 0 1 zero_lt_one ξ
      simpa [g₁, g₀, SchwartzMap.gaussian_apply] using h
    have hFg1 (ξ : EuclideanSpace ℝ (Fin n)) : 𝓕 g₁ (B ξ) = g₀ (B ξ) • e 0 := by
      have h := fourier_dilatedGaussianVec (n := n) 1 zero_lt_one (e 0) (B ξ)
      simpa [g₁, g₀, SchwartzMap.gaussian_apply] using h
    have hreal (x : EuclideanSpace ℝ (Fin n)) :
        g₀ x = ((Real.exp (-Real.pi * ‖x‖ ^ 2) : ℝ) : ℂ) := by
      rw [Complex.ofReal_exp, SchwartzMap.gaussian_apply]
      congr 1
      push_cast
      ring
    have hg₀_eq (ξ : EuclideanSpace ℝ (Fin n)) : g₀ (B ξ) = g₀ ξ := by
      have hi := hnorm_sq ξ
      rw [hUg1, hFg1, inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
        inner_basis_self, mul_one, mul_one] at hi
      have hsq : Real.exp (-Real.pi * ‖ξ‖ ^ 2) ^ 2 = Real.exp (-Real.pi * ‖B ξ‖ ^ 2) ^ 2 := by
        refine Complex.ofReal_injective ?_
        have hre (x : EuclideanSpace ℝ (Fin n)) :
            starRingEnd ℂ (g₀ x) * g₀ x = ((Real.exp (-Real.pi * ‖x‖ ^ 2) ^ 2 : ℝ) : ℂ) := by
          rw [hreal, Complex.conj_ofReal, ← Complex.ofReal_mul, ← pow_two]
        simpa [hre] using hi
      have heq := (sq_eq_sq₀ (Real.exp_pos _).le (Real.exp_pos _).le).mp hsq
      rw [hreal (B ξ), hreal ξ, heq]
    have hFour0 : 𝓕 ((g₀ : EuclideanSpace ℝ (Fin n) → ℂ) ∘ B) 0 =
        𝓕 (g₀ : EuclideanSpace ℝ (Fin n) → ℂ) 0 := by
      rw [Real.fourier_eq, Real.fourier_eq]
      exact integral_congr_ae (Filter.Eventually.of_forall fun ξ ↦ by simp [hg₀_eq ξ])
    have hF1 : 𝓕 (g₀ : EuclideanSpace ℝ (Fin n) → ℂ) 0 = 1 := by
      rw [Real.fourier_eq]
      have hge : (fun x : EuclideanSpace ℝ (Fin n) ↦ Real.fourierChar (-inner ℝ x 0) • g₀ x) =
          fun x ↦ Complex.exp (-(Real.pi : ℂ) * ‖x‖ ^ 2) := by
        ext x; simp [g₀, SchwartzMap.gaussian_apply]
      rw [hge, GaussianFourier.integral_cexp_neg_mul_sq_norm hpi,
        div_self (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero), Complex.one_cpow]
    rw [ContinuousLinearEquiv.fourier_comp B (g₀ : EuclideanSpace ℝ (Fin n) → ℂ) 0,
      map_zero, hF1, Complex.real_smul, mul_one] at hFour0
    change |LinearMap.det (B : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))| = 1
    exact inv_eq_one.mp (Complex.ofReal_injective (by simpa using hFour0))
  refine ⟨B, hdet, ?_⟩
  rcases hB with h | h
  · refine Or.inl fun f ω ↦ hilbertBasis_ext e fun k ↦ ?_
    have hev : ∀ᶠ ε : ℝ in 𝓝[>] 0,
        Complex.exp (-((Real.pi : ℂ) * (‖ε • ω‖ ^ 2 : ℂ))) * inner ℂ (e k) (U f ω) =
          Complex.exp (-((Real.pi : ℂ) * (‖ε • (B ω)‖ ^ 2 : ℂ))) *
            inner ℂ (e k) (𝓕 f (B ω)) := by
      refine eventually_mem_nhdsWithin.mono fun ε (hε : 0 < ε) ↦ ?_
      have hi := h f (dilatedGaussianVec ε hε (e k)) ω
      rw [hU_gauss k ε hε ω, fourier_dilatedGaussianVec ε hε (e k) (B ω),
        inner_smul_left, inner_smul_left] at hi
      have hconj (v : EuclideanSpace ℝ (Fin n)) :
          starRingEnd ℂ (Complex.exp (-((Real.pi : ℂ) * (‖ε • v‖ ^ 2 : ℂ)))) =
            Complex.exp (-((Real.pi : ℂ) * (‖ε • v‖ ^ 2 : ℂ))) := by
        rw [← Complex.exp_conj]; congr 1; simp
      rwa [hconj ω, hconj (B ω)] at hi
    have htL := (hexp_tend ω).mul_const (inner ℂ (e k) (U f ω))
    have htR := ((hexp_tend (B ω)).mul_const (inner ℂ (e k) (𝓕 f (B ω)))).congr'
      (hev.mono fun _ hε ↦ hε.symm)
    simpa only [one_mul] using tendsto_nhds_unique htL htR
  · refine Or.inr fun f ω ↦ ?_
    have hcoord (k : ℕ) :
        e.repr (U f ω) k = starRingEnd ℂ (inner ℂ (e k) (𝓕 f (B ω))) := by
      have hev : ∀ᶠ ε : ℝ in 𝓝[>] 0,
          Complex.exp (-((Real.pi : ℂ) * (‖ε • ω‖ ^ 2 : ℂ))) * inner ℂ (e k) (U f ω) =
            Complex.exp (-((Real.pi : ℂ) * (‖ε • (B ω)‖ ^ 2 : ℂ))) *
              inner ℂ (𝓕 f (B ω)) (e k) := by
        refine eventually_mem_nhdsWithin.mono fun ε (hε : 0 < ε) ↦ ?_
        have hi := h f (dilatedGaussianVec ε hε (e k)) ω
        rw [hU_gauss k ε hε ω, fourier_dilatedGaussianVec ε hε (e k) (B ω),
          inner_smul_left, inner_smul_right] at hi
        have hconj : starRingEnd ℂ (Complex.exp (-((Real.pi : ℂ) * (‖ε • ω‖ ^ 2 : ℂ)))) =
            Complex.exp (-((Real.pi : ℂ) * (‖ε • ω‖ ^ 2 : ℂ))) := by
          rw [← Complex.exp_conj]; congr 1; simp
        rwa [hconj] at hi
      have htL := (hexp_tend ω).mul_const (inner ℂ (e k) (U f ω))
      have htR := ((hexp_tend (B ω)).mul_const (inner ℂ (𝓕 f (B ω)) (e k))).congr'
        (hev.mono fun _ hε ↦ hε.symm)
      rw [e.repr_apply_apply]
      have hid := tendsto_nhds_unique htL htR
      simp only [one_mul] at hid
      exact hid.trans (inner_conj_symm _ _).symm
    have hsum := e.hasSum_repr (U f ω)
    simp_rw [hcoord] at hsum
    exact hsum.tsum_eq.symm

/-- Second continuous corollary (`L1359-1378`, with repaired `U' (δ_0^k) ∈ H`): if `U'^2`
equals reflection on `S_H'`, then either `(⧆)⊛ ↦ (■)⊗` or `(■)⊗ ↦ (⧆)⊛` suffices to deduce the
conclusion of `th_main_th_r`. -/
theorem cor_main_th_involution (e : HilbertBasis ℕ ℂ H)
    (U : 𝓢(EuclideanSpace ℝ (Fin n), H) → 𝓢(EuclideanSpace ℝ (Fin n), H))
    (U' : SchwartzDual n H → SchwartzDual n H)
    (hU_bij : Function.Bijective U) (hU'_bij : Function.Bijective U')
    (hext : ∀ f, U' (embedSchwartz f) = embedSchwartz (U f))
    (h_ortho : ∀ Λ k, IsOrthoTo Λ (e k) → IsOrthoTo (U' Λ) (e k))
    (h_const : ∀ k : ℕ, ∃ v : H, U' (deltaCoord e 0 k) = constDist v)
    (h_refl : ∀ f, U (reflectCLM _ H f) = reflectCLM _ H (U f))
    (hU'_sq : ∀ Λ : SchwartzDual n H, U' (U' Λ) = distReflect Λ)
    (hU_intertwine :
      (∀ Λ g h, U' (distTripleConv Λ g h) = distTripleProd (U' Λ) (U g) (U h)) ∨
      (∀ Λ g h, U' (distTripleProd Λ g h) = distTripleConv (U' Λ) (U g) (U h))) :
    ∃ B : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n),
      (∀ (f g : 𝓢(EuclideanSpace ℝ (Fin n), H)) (ω : EuclideanSpace ℝ (Fin n)),
        inner ℂ (U g ω) (U f ω) = inner ℂ (𝓕 g (B ω)) (𝓕 f (B ω))) ∨
      (∀ (f g : 𝓢(EuclideanSpace ℝ (Fin n), H)) (ω : EuclideanSpace ℝ (Fin n)),
        inner ℂ (U g ω) (U f ω) = inner ℂ (𝓕 f (B ω)) (𝓕 g (B ω))) := by
  have hU_sq (f : 𝓢(EuclideanSpace ℝ (Fin n), H)) : U (U f) = reflectCLM _ H f := by
    apply embedSchwartz_injective
    rw [← hext, ← hext, hU'_sq, distReflect_embedSchwartz]
  rcases hU_intertwine with hconv | hprod
  · have hprod : ∀ Λ g h, U' (distTripleProd Λ g h) = distTripleConv (U' Λ) (U g) (U h) := by
      intro Λ g h
      apply hU'_bij.injective
      rw [hU'_sq, distReflect_distTripleProd, hconv, hU'_sq, hU_sq, hU_sq]
    exact th_main_th_r e U U' hU_bij hU'_bij hext hconv hprod h_ortho h_const h_refl
  · have hconv : ∀ Λ g h, U' (distTripleConv Λ g h) = distTripleProd (U' Λ) (U g) (U h) := by
      intro Λ g h
      apply hU'_bij.injective
      rw [hU'_sq, distReflect_distTripleConv, hprod, hU'_sq, hU_sq, hU_sq]
    exact th_main_th_r e U U' hU_bij hU'_bij hext hconv hprod h_ortho h_const h_refl

/-- Remark (`L1331-1337`): the character `β` defined along `e 0` satisfies
`T' (constDist (c • e k)) = constDist (β c • e k)` for every basis vector `e k`. -/
theorem remark_beta_basis_independent (e : HilbertBasis ℕ ℂ H)
    {T : 𝓢(EuclideanSpace ℝ (Fin n), H) → 𝓢(EuclideanSpace ℝ (Fin n), H)}
    {T' : SchwartzDual n H → SchwartzDual n H}
    (hT_bij : Function.Bijective T) (hext : ∀ f, T' (embedSchwartz f) = embedSchwartz (T f))
    (hconv : ∀ Λ g h, T' (distTripleConv Λ g h) = distTripleConv (T' Λ) (T g) (T h))
    (hprod : ∀ Λ g h, T' (distTripleProd Λ g h) = distTripleProd (T' Λ) (T g) (T h))
    (h_ortho : ∀ Λ k, IsOrthoTo Λ (e k) → IsOrthoTo (T' Λ) (e k))
    (h_ek : ∀ k, T' (constDist (e k)) = constDist (e k)) :
    ∃ β : ℂ → ℂ, ∀ (c : ℂ) (k : ℕ),
      T' (constDist (c • e k)) = constDist (β c • e k) := by
  have hclosed := step2_constDist_closed e hext hconv h_ortho (fun k ↦ ⟨e k, h_ek k⟩)
  let tConst : H → H := fun v ↦ Classical.choose (hclosed v)
  have htConst (v : H) : T' (constDist v) = constDist (tConst v) :=
    Classical.choose_spec (hclosed v)
  have ht_ek (k : ℕ) : tConst (e k) = e k :=
    constDist_injective ((htConst (e k)).symm.trans (h_ek k))
  let β : ℂ → ℂ := fun c ↦ inner ℂ (e 0) (tConst (c • e 0))
  refine ⟨β, fun c k ↦ ?_⟩
  rw [htConst]
  have hce : c • e k = inner ℂ (e 0) (c • e 0) • e k := by
    rw [inner_smul_right, inner_basis_self, mul_one]
  rw [hce, tConst_inner_smul tConst hT_bij hext hprod htConst (c • e 0) (e 0) (e k),
    ht_ek 0, ht_ek k]

/-- Remark (`L1327-1329`): if `T` is additionally additive, then `β` is additive and
multiplicative on `ℂ`, preserves conjugation, and equals `id` or `starRingEnd ℂ`. -/
theorem remark_additive_beta (e : HilbertBasis ℕ ℂ H)
    {T : 𝓢(EuclideanSpace ℝ (Fin n), H) → 𝓢(EuclideanSpace ℝ (Fin n), H)}
    {T' : SchwartzDual n H → SchwartzDual n H}
    (hT_bij : Function.Bijective T) (hext : ∀ f, T' (embedSchwartz f) = embedSchwartz (T f))
    (hconv : ∀ Λ g h, T' (distTripleConv Λ g h) = distTripleConv (T' Λ) (T g) (T h))
    (hprod : ∀ Λ g h, T' (distTripleProd Λ g h) = distTripleProd (T' Λ) (T g) (T h))
    (h_ortho : ∀ Λ k, IsOrthoTo Λ (e k) → IsOrthoTo (T' Λ) (e k))
    (h_ek : ∀ k, T' (constDist (e k)) = constDist (e k))
    (hT_add : ∀ f g, T (f + g) = T f + T g) :
    ∃ β : ℂ → ℂ, (∀ (c : ℂ) (k : ℕ), T' (constDist (c • e k)) = constDist (β c • e k)) ∧
      (β = id ∨ β = starRingEnd ℂ) := by
  have hclosed := step2_constDist_closed e hext hconv h_ortho (fun k ↦ ⟨e k, h_ek k⟩)
  let tConst : H → H := fun v ↦ Classical.choose (hclosed v)
  have htConst (v : H) : T' (constDist v) = constDist (tConst v) :=
    Classical.choose_spec (hclosed v)
  have ht_ek (k : ℕ) : tConst (e k) = e k :=
    constDist_injective ((htConst (e k)).symm.trans (h_ek k))
  let φ₀ : 𝓢(EuclideanSpace ℝ (Fin n), H) := tensorVec (stdGaussianScalar n) (e 0)
  let g₀ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ) := innerProj (e 0) (T φ₀)
  have hTφ₀ : T φ₀ = tensorVec g₀ (e 0) :=
    schwartz_eq_tensorVec_innerProj_of_isOrthoTo e fun l hl ↦ by
      rw [← hext]
      exact h_ortho _ l (embedSchwartz_tensorVec_isOrthoTo e (stdGaussianScalar n) hl)
  have hT0 : T 0 = 0 := by
    have h0 := hT_add 0 0
    rw [zero_add] at h0
    exact left_eq_add.mp h0
  have hg₀_ne0 : ∃ x₀ : EuclideanSpace ℝ (Fin n), g₀ x₀ ≠ 0 := by
    by_contra hall; push Not at hall
    have hT0' : T φ₀ = 0 := by rw [hTφ₀]; ext x; simp [tensorVec_apply, hall x]
    have hφ0 : φ₀ = 0 := hT_bij.injective (hT0'.trans hT0.symm)
    have hev := congrArg (fun f : 𝓢(EuclideanSpace ℝ (Fin n), H) ↦ inner ℂ (e 0) (f 0)) hφ0
    simp only [φ₀, tensorVec_apply, zero_apply, inner_zero_right] at hev
    rw [inner_smul_right, inner_basis_self, mul_one] at hev
    exact stdGaussianScalar_ne_zero n 0 hev
  obtain ⟨x₀, hx₀⟩ := hg₀_ne0
  have hT_vec (d : H) : T (tensorVec (stdGaussianScalar n) d) = tensorVec g₀ (tConst d) := by
    have hproj : innerProj (e 0) φ₀ = stdGaussianScalar n := by
      ext x
      simp only [φ₀, innerProj_apply, tensorVec_apply]
      rw [inner_smul_right, inner_basis_self, mul_one]
    have h := T_tensorVec_innerProj tConst hT_bij hext hprod htConst (e 0) d φ₀
    rwa [hproj, ht_ek 0] at h
  have htConst_add (u v : H) : tConst (u + v) = tConst u + tConst v := by
    have hten : tensorVec (stdGaussianScalar n) (u + v) =
        tensorVec (stdGaussianScalar n) u + tensorVec (stdGaussianScalar n) v := by
      ext x; simp [tensorVec_apply, smul_add]
    have hsum := congrArg (fun f : 𝓢(EuclideanSpace ℝ (Fin n), H) ↦ f x₀)
      (by rw [← hT_vec (u + v), hten, hT_add, hT_vec u, hT_vec v] :
        tensorVec g₀ (tConst (u + v)) = tensorVec g₀ (tConst u) + tensorVec g₀ (tConst v))
    simp only [add_apply, tensorVec_apply, ← smul_add] at hsum
    exact smul_right_injective H hx₀ hsum
  let β : ℂ → ℂ := fun c ↦ inner ℂ (e 0) (tConst (c • e 0))
  have hβ1 : β 1 = 1 := by simp [β, ht_ek 0, e.orthonormal.1]
  have hβ_add (a b : ℂ) : β (a + b) = β a + β b := by
    dsimp only [β]
    rw [add_smul, htConst_add, inner_add_right]
  have hβ_inner (d c : H) : β (inner ℂ d c) = inner ℂ (tConst d) (tConst c) := by
    have h := tConst_inner_smul tConst hT_bij hext hprod htConst c d (e 0)
    rw [ht_ek 0] at h
    simpa only [β, inner_smul_right, inner_basis_self, mul_one] using congrArg (inner ℂ (e 0)) h
  have hβ_mul (a b : ℂ) : β (a * b) = β a * β b := by
    have h : tConst ((a * b) • e 0) = tConst (inner ℂ (e 0) (a • e 0) • (b • e 0)) := by
      rw [inner_smul_right, inner_basis_self, mul_one, smul_smul]
    have hi := congrArg (inner ℂ (e 0)) h
    rw [tConst_inner_smul tConst hT_bij hext hprod htConst, ht_ek 0, inner_smul_right] at hi
    exact hi
  have hβ_conj (a : ℂ) : β (starRingEnd ℂ a) = starRingEnd ℂ (β a) := by
    have ht_ce0 : tConst (a • e 0) = β a • e 0 :=
      eq_inner_smul_of_ortho e 0 fun l hl ↦ by
        rw [← isOrthoTo_constDist_iff (n := n), ← htConst]
        exact h_ortho _ l ((isOrthoTo_constDist_iff _ _).mpr (by
          rw [inner_smul_right, e.orthonormal.2 hl, mul_zero]))
    have h := hβ_inner (a • e 0) (e 0)
    rwa [ht_ce0, ht_ek 0, inner_smul_left, inner_smul_left, inner_basis_self, mul_one,
      mul_one] at h
  refine ⟨β, fun c k ↦ ?_, beta_eq_id_or_conj_of_add_mul_conj hβ1 hβ_add hβ_mul hβ_conj⟩
  rw [htConst]
  have hce : c • e k = inner ℂ (e 0) (c • e 0) • e k := by
    rw [inner_smul_right, inner_basis_self, mul_one]
  rw [hce, tConst_inner_smul tConst hT_bij hext hprod htConst (c • e 0) (e 0) (e k),
    ht_ek 0, ht_ek k]

/-- Non-vacuity witness for `th_main_th_r_1` in dimension `n = 2` on the infinite-dimensional
separable Hilbert space `ℓ²(ℕ, ℂ)` via `T = id`, `T' = id`. -/
theorem nonvacuity_th_main_th_r_1 :
    let H := lp (fun _ : ℕ ↦ ℂ) 2
    let e : HilbertBasis ℕ ℂ H := default
    let T : 𝓢(EuclideanSpace ℝ (Fin 2), H) → 𝓢(EuclideanSpace ℝ (Fin 2), H) := id
    let T' : SchwartzDual 2 H → SchwartzDual 2 H := id
    0 < (2 : ℕ) ∧ e 0 ≠ e 1 ∧
    Function.Bijective T ∧ Function.Bijective T' ∧
    (∀ f, T' (embedSchwartz f) = embedSchwartz (T f)) ∧
    (∀ Λ g h, T' (distTripleConv Λ g h) = distTripleConv (T' Λ) (T g) (T h)) ∧
    (∀ Λ g h, T' (distTripleProd Λ g h) = distTripleProd (T' Λ) (T g) (T h)) ∧
    (∀ Λ k, IsOrthoTo Λ (e k) → IsOrthoTo (T' Λ) (e k)) ∧
    (∀ k : ℕ, ∃ v : H, T' (constDist (e k)) = constDist v) ∧
    (∀ f, T (reflectCLM _ H f) = reflectCLM _ H (T f)) := by
  let H := lp (fun _ : ℕ ↦ ℂ) 2
  let e : HilbertBasis ℕ ℂ H := default
  refine ⟨by norm_num, fun h01 ↦ ?_, Function.bijective_id, Function.bijective_id,
    (fun _ ↦ rfl), (fun _ _ _ ↦ rfl), (fun _ _ _ ↦ rfl), (fun _ _ h ↦ h),
    (fun k ↦ ⟨e k, rfl⟩), (fun _ ↦ rfl)⟩
  have h1 : inner ℂ (e 0) (e 1) = 0 := e.orthonormal.2 zero_ne_one
  rw [← h01, inner_basis_self] at h1
  exact one_ne_zero h1

private theorem nonvacuity_th_main_th_r_aux
    (e : HilbertBasis ℕ ℂ H) (hne : e 0 ≠ e 1) :
    ∃ (U : 𝓢(EuclideanSpace ℝ (Fin 2), H) → 𝓢(EuclideanSpace ℝ (Fin 2), H))
      (U' : SchwartzDual 2 H → SchwartzDual 2 H),
      0 < (2 : ℕ) ∧ e 0 ≠ e 1 ∧
      Function.Bijective U ∧ Function.Bijective U' ∧
      (∀ f, U' (embedSchwartz f) = embedSchwartz (U f)) ∧
      (∀ Λ g h, U' (distTripleConv Λ g h) = distTripleProd (U' Λ) (U g) (U h)) ∧
      (∀ Λ g h, U' (distTripleProd Λ g h) = distTripleConv (U' Λ) (U g) (U h)) ∧
      (∀ Λ k, IsOrthoTo Λ (e k) → IsOrthoTo (U' Λ) (e k)) ∧
      (∀ k : ℕ, ∃ v : H, U' (deltaCoord e 0 k) = constDist v) ∧
      (∀ f, U (reflectCLM _ H f) = reflectCLM _ H (U f)) ∧
      (∀ Λ : SchwartzDual 2 H, U' (U' Λ) = distReflect Λ) ∧
      (∀ (k : ℕ) (ε : ℝ) (hε : 0 < ε) (ξ : EuclideanSpace ℝ (Fin 2)),
        U (dilatedGaussianVec ε hε (e k)) ξ =
          Complex.exp (-((Real.pi : ℂ) * (‖ε • ξ‖ ^ 2 : ℂ))) • e k) := by
  let eF : 𝓢(EuclideanSpace ℝ (Fin 2), H) ≃ 𝓢(EuclideanSpace ℝ (Fin 2), H) :=
    ⟨fun f ↦ 𝓕 f, 𝓕⁻, FourierTransform.fourierInv_fourier_eq,
      FourierTransform.fourier_fourierInv_eq⟩
  let eF' : SchwartzDual 2 H ≃ SchwartzDual 2 H :=
    ⟨distFourier, distFourierInv, distFourierInv_distFourier, distFourier_distFourierInv⟩
  refine ⟨fun f ↦ 𝓕 f, distFourier, by norm_num, hne, eF.bijective, eF'.bijective,
    distFourier_embedSchwartz, distFourier_distTripleConv, distFourier_distTripleProd,
    (fun Λ k ↦ distFourier_isOrthoTo Λ (e k)),
    (fun k ↦ ⟨e k, distFourier_deltaCoord_zero e k⟩),
    fourier_reflectCLM, distFourier_distFourier,
    fun k ε hε ξ ↦ fourier_dilatedGaussianVec ε hε (e k) ξ⟩

/-- Joint non-vacuity witness for `th_main_th_r`, `cor_main_th_cor`, and
`cor_main_th_involution` in dimension `n = 2` on the infinite-dimensional separable Hilbert
space `ℓ²(ℕ, ℂ)` via `U = 𝓕`, `U' = distFourier`. -/
theorem nonvacuity_th_main_th_r :
    let H := lp (fun _ : ℕ ↦ ℂ) 2
    let e : HilbertBasis ℕ ℂ H := default
    ∃ (U : 𝓢(EuclideanSpace ℝ (Fin 2), H) → 𝓢(EuclideanSpace ℝ (Fin 2), H))
      (U' : SchwartzDual 2 H → SchwartzDual 2 H),
      0 < (2 : ℕ) ∧ e 0 ≠ e 1 ∧
      Function.Bijective U ∧ Function.Bijective U' ∧
      (∀ f, U' (embedSchwartz f) = embedSchwartz (U f)) ∧
      (∀ Λ g h, U' (distTripleConv Λ g h) = distTripleProd (U' Λ) (U g) (U h)) ∧
      (∀ Λ g h, U' (distTripleProd Λ g h) = distTripleConv (U' Λ) (U g) (U h)) ∧
      (∀ Λ k, IsOrthoTo Λ (e k) → IsOrthoTo (U' Λ) (e k)) ∧
      (∀ k : ℕ, ∃ v : H, U' (deltaCoord e 0 k) = constDist v) ∧
      (∀ f, U (reflectCLM _ H f) = reflectCLM _ H (U f)) ∧
      (∀ Λ : SchwartzDual 2 H, U' (U' Λ) = distReflect Λ) ∧
      (∀ (k : ℕ) (ε : ℝ) (hε : 0 < ε) (ξ : EuclideanSpace ℝ (Fin 2)),
        U (dilatedGaussianVec ε hε (e k)) ξ =
          Complex.exp (-((Real.pi : ℂ) * (‖ε • ξ‖ ^ 2 : ℂ))) • e k) := by
  let H := lp (fun _ : ℕ ↦ ℂ) 2
  let e : HilbertBasis ℕ ℂ H := default
  have hne : e 0 ≠ e 1 := fun h01 ↦ by
    have h1 : inner ℂ (e 0) (e 1) = 0 := e.orthonormal.2 zero_ne_one
    rw [← h01, inner_basis_self] at h1
    exact one_ne_zero h1
  exact nonvacuity_th_main_th_r_aux e hne

end ContinuousCharacterization

end Papers.arxiv_2610_36957
