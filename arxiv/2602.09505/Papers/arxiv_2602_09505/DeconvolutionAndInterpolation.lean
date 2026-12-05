module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin Sæbye Carøe, Mirza
   Karamehmedović, Pierre Maréchal, "Interpolating between Tikhonov regularization and
   spectral cutoff", arXiv:2602.09505 (v1), https://arxiv.org/abs/2602.09505v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convolution
public import Mathlib.Analysis.Fourier.LpSpace
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Papers.arxiv_2602_09505.PenaltyVariational
public import Papers.arxiv_2602_09505.SpectralRegularization
public import TauCeti.Analysis.Distribution.SchwartzSpace.Gaussian
public import TauCeti.Analysis.Fourier.L2Multiplier

import Mathlib.Analysis.Fourier.Convolution
import Mathlib.Analysis.Fourier.RiemannLebesgueLemma
import TauCeti.Analysis.Convolution.Young
import TauCeti.Analysis.Fourier.LpSpace

/-!
# Deconvolution Singular Value Expansion, Ill-Posedness, and Discrete Filtering

This module formalizes under standard Lean axioms the convolution/deconvolution operator
`T_γ f = γ * f` on `L²(E; ℂ)` for an integrable kernel `γ ∈ L¹(E; ℂ)` over a finite-dimensional
real inner product space `E`, its diagonalization by the Fourier–Plancherel unitary operator `U`,
its explicit singular value expansion `T_γ = U⁻¹ [σ] U` when `𝓕 γ` is almost everywhere strictly
positive real-valued, Riemann–Lebesgue ill-posedness (`minModulus T_γ = 0` and non-closed range),
Parseval's identity for the Tikhonov objective, instantiation with the interpolating regularization
filter `q_τ` and its variational minimizer, a joint non-vacuity witness on Gaussian deconvolution
in `ℝ^(n+1)`, and the discrete zero-padded convolution and spectral filtering reconstruction
formulas.

## Main declarations

* `Papers.arxiv_2602_09505.convolutionOp`,
  `Papers.arxiv_2602_09505.norm_convolutionOp_le`,
  `Papers.arxiv_2602_09505.convolutionOp_eq_fourierMultiplierCLM`,
  `Papers.arxiv_2602_09505.fourier_convolutionOp_apply_ae`,
  `Papers.arxiv_2602_09505.injective_convolutionOp_of_ae_fourier_ne_zero`: bounded linear
  convolution operator `T_γ : Lp ℂ 2 volume →L[ℂ] Lp ℂ 2 volume` via Young's `L¹ * L² → L²`
  inequality, its Fourier–Plancherel multiplier representation, and injectivity when
  `𝓕 γ ≠ 0` almost everywhere.
* `Papers.arxiv_2602_09505.deconvolutionSVE`,
  `Papers.arxiv_2602_09505.convolutionOp_comp_fourierInv`: explicit singular value expansion
  `T_γ = W [σ] V*` with `W = V = U⁻¹` and commutative diagram `T_γ ∘ U⁻¹ = U⁻¹ ∘ [σ]`.
* `Papers.arxiv_2602_09505.tendsto_fourier_cocompact`,
  `Papers.arxiv_2602_09505.not_ae_bddBelow_deconvolution_σ`,
  `Papers.arxiv_2602_09505.not_isClosed_range_convolutionOp`,
  `Papers.arxiv_2602_09505.minModulus_convolutionOp_eq_zero`: Riemann–Lebesgue decay at
  infinity of `𝓕 γ` and ill-posedness of `T_γ` on nontrivial `E`.
* `Papers.arxiv_2602_09505.parseval_tikhonov_functional`,
  `Papers.arxiv_2602_09505.isRegularization_deconvolution_interpFilter`,
  `Papers.arxiv_2602_09505.deconvolution_interpMinimizer_spec`: Parseval identity for the
  Tikhonov functional, regularization property of `q_τ` for deconvolution, and Fourier-domain
  characterization of the unique variational minimizer `f_α`.
* `Papers.arxiv_2602_09505.gaussianDeconvolution_joint_witness`: joint non-vacuity witness on
  `EuclideanSpace ℝ (Fin (n + 1))` with the normalized Gaussian kernel `γ(x) = exp(-π ‖x‖²)`.
* `Papers.arxiv_2602_09505.zeroPad`,
  `Papers.arxiv_2602_09505.discreteConv`,
  `Papers.arxiv_2602_09505.discreteForwardOp`,
  `Papers.arxiv_2602_09505.discreteSpectralSVE`,
  `Papers.arxiv_2602_09505.discreteSpectralFilterOp`,
  `Papers.arxiv_2602_09505.discreteSpectralFilterOp_eq_spectralRegOp`,
  `Papers.arxiv_2602_09505.discreteSpectralFilterOp_eq_interpMinimizer`: discrete zero-padded
  convolution and unitary discrete spectral filtering reconstruction coinciding with
  `spectralRegOp` and `interpMinimizer`.

## Source correspondence

Corresponds to `arXiv:2602.09505v1` (`main.tex`, lines 542–752):
* Section 2.1 (lines 542–603): `convolutionOp`, `convolutionOp_eq_fourierMultiplierCLM`,
  `injective_convolutionOp_of_ae_fourier_ne_zero`, `deconvolutionSVE`,
  `convolutionOp_comp_fourierInv`, `tendsto_fourier_cocompact`,
  `not_ae_bddBelow_deconvolution_σ`, `not_isClosed_range_convolutionOp`,
  `minModulus_convolutionOp_eq_zero`, `parseval_tikhonov_functional`.
* Section 2.2 (lines 637–697): `isRegularization_deconvolution_interpFilter`,
  `deconvolution_interpMinimizer_spec`.
* Section 3 (`\label{discrete_convolution}` and `\label{reconstruction_formula}`, lines 721–752):
  `zeroPad`, `discreteConv`, `discreteForwardOp`, `discreteSpectralSVE`,
  `discreteSpectralFilterOp`, `discreteSpectralFilterOp_eq_spectralRegOp`,
  `discreteSpectralFilterOp_eq_interpMinimizer`.

## Formalization Notes

None (uses the positive-singular-value domain `(0, ∞)` formulation of Theorem 2 from
`SpectralRegularization.lean`).
-/

@[expose] public section

noncomputable section

open ContinuousLinearMap Filter FourierTransform InnerProductSpace MeasureTheory Metric Topology
open scoped Convolution ENNReal FourierTransform InnerProductSpace SchwartzMap

namespace Papers.arxiv_2602_09505

/-! ### Part 1: Continuous `L²` convolution operator and Fourier multiplier representation -/

section ContinuousConvolution

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Young's `L¹ * L² → L²` membership for the convolution of an integrable kernel `γ : E → ℂ` with
an element `f ∈ Lp (α := E) ℂ 2 volume`. -/
theorem memLp_convolution_of_integrable (γ : E → ℂ) (hγ : Integrable γ volume)
    (f : Lp (α := E) ℂ 2 volume) :
    MemLp (γ ⋆[mul ℂ ℂ, volume] f) 2 volume := by
  have hyoung := eLpNorm_convolution_le (mul ℂ ℂ) hγ.aestronglyMeasurable
    (Lp.aestronglyMeasurable f) (by norm_num : (1 : ℝ≥0∞) ≤ 2)
  have hmul_lt : ‖mul ℂ ℂ‖ₑ < ⊤ := ENNReal.coe_lt_top
  have hγ_lt : eLpNorm γ 1 volume < ⊤ := (memLp_one_iff_integrable.mpr hγ).eLpNorm_lt_top
  have hf_lt : eLpNorm (f : E → ℂ) 2 volume < ⊤ := Lp.eLpNorm_lt_top f
  exact hyoung.trans_lt (ENNReal.mul_lt_top (ENNReal.mul_lt_top hmul_lt hγ_lt) hf_lt)

/-- `L²` norm bound `‖(γ * f)‖₂ ≤ (∫ x, ‖γ x‖) * ‖f‖₂` from Young's inequality. -/
theorem norm_toLp_convolution_le (γ : E → ℂ) (hγ : Integrable γ volume)
    (f : Lp (α := E) ℂ 2 volume) :
    ‖(memLp_convolution_of_integrable γ hγ f).toLp (γ ⋆[mul ℂ ℂ, volume] f)‖ ≤
      (∫ x, ‖γ x‖) * ‖f‖ := by
  rw [Lp.norm_toLp]
  have hyoung := eLpNorm_convolution_le (mul ℂ ℂ) hγ.aestronglyMeasurable
    (Lp.aestronglyMeasurable f) (by norm_num : (1 : ℝ≥0∞) ≤ 2)
  have hmul_norm : ‖mul ℂ ℂ‖ ≤ 1 :=
    opNorm_le_bound _ zero_le_one fun z ↦
      opNorm_le_bound _ (by positivity) fun w ↦ by simp [mul_apply']
  have hmul_le : ‖mul ℂ ℂ‖ₑ ≤ 1 := ENNReal.coe_le_one_iff.mpr hmul_norm
  have h1 : ‖mul ℂ ℂ‖ₑ * eLpNorm γ 1 volume * eLpNorm (f : E → ℂ) 2 volume ≤
      eLpNorm γ 1 volume * eLpNorm (f : E → ℂ) 2 volume := by
    calc ‖mul ℂ ℂ‖ₑ * eLpNorm γ 1 volume * eLpNorm (f : E → ℂ) 2 volume
        ≤ 1 * eLpNorm γ 1 volume * eLpNorm (f : E → ℂ) 2 volume := by gcongr
      _ = eLpNorm γ 1 volume * eLpNorm (f : E → ℂ) 2 volume := by rw [one_mul]
  have hγ_ne : eLpNorm γ 1 volume ≠ ⊤ := (memLp_one_iff_integrable.mpr hγ).eLpNorm_ne_top
  have hf_ne : eLpNorm (f : E → ℂ) 2 volume ≠ ⊤ := Lp.eLpNorm_ne_top f
  calc (eLpNorm (γ ⋆[mul ℂ ℂ, volume] f) 2 volume).toReal
      ≤ (eLpNorm γ 1 volume * eLpNorm (f : E → ℂ) 2 volume).toReal :=
        ENNReal.toReal_mono (ENNReal.mul_ne_top hγ_ne hf_ne) (hyoung.trans h1)
    _ = (eLpNorm γ 1 volume).toReal * (eLpNorm (f : E → ℂ) 2 volume).toReal :=
        ENNReal.toReal_mul
    _ = (∫ x, ‖γ x‖) * ‖f‖ := by
        rw [eLpNorm_one_eq_lintegral_eNorm, ← Lp.norm_def,
          integral_norm_eq_lintegral_eNorm hγ.aestronglyMeasurable]
        exact hγ.aestronglyMeasurable

/-- For `γ ∈ L¹(E; ℂ)` and `f ∈ L²(E; ℂ)`, the convolution integral `∫ t, γ t * f (x - t)` exists
absolutely for `volume`-almost every `x : E`. -/
theorem ae_convolutionExistsAt_of_integrable (γ : E → ℂ) (hγ : Integrable γ volume)
    (f : Lp (α := E) ℂ 2 volume) :
    ∀ᵐ x ∂volume, ConvolutionExistsAt γ f x (mul ℂ ℂ) volume := by
  let a : E → ℝ≥0∞ := fun t ↦ ‖γ t‖ₑ
  let b : E → ℝ≥0∞ := fun t ↦ ‖f t‖ₑ
  have ha : AEMeasurable a volume := hγ.aestronglyMeasurable.eNorm
  have hb : AEMeasurable b volume := (Lp.aestronglyMeasurable f).eNorm
  have ha_int : ∫⁻ y, a y ∂volume < ⊤ := hγ.hasFiniteIntegral
  have hb_int : ∫⁻ x, b x ^ 2 ∂volume < ⊤ := by
    have hf2 := Lp.eLpNorm_lt_top f
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
      (Lp.aestronglyMeasurable f)] at hf2
    simp only [ENNReal.toReal_ofNat] at hf2
    have hlt := ENNReal.rpow_lt_rpow hf2 two_pos
    rw [← ENNReal.rpow_mul, one_div_mul_cancel two_ne_zero, ENNReal.rpow_one,
      ENNReal.top_rpow_of_pos two_pos] at hlt
    exact_mod_cast hlt
  have hconv_lt : ∫⁻ x, (a ⋆ₗ[volume] b) x ^ 2 ∂volume < ⊤ :=
    (lintegral_lconvolution_sq_le ha hb).trans_lt
      (ENNReal.mul_lt_top (ENNReal.pow_lt_top ha_int) hb_int)
  have hae_sq : ∀ᵐ x ∂volume, (a ⋆ₗ[volume] b) x ^ 2 < ⊤ := ae_lt_top' (by fun_prop) hconv_lt.ne
  filter_upwards [hae_sq] with x hx
  have hfin : (a ⋆ₗ[volume] b) x < ⊤ := by
    by_contra htop
    rw [not_lt, top_le_iff] at htop
    rw [htop] at hx
    simp at hx
  refine ⟨hγ.aestronglyMeasurable.convolution_integrand_snd (mul ℂ ℂ)
    (Lp.aestronglyMeasurable f) x, ?_⟩
  change ∫⁻ t, ‖(mul ℂ ℂ) (γ t) (f (x - t))‖ₑ ∂volume < ⊤
  calc ∫⁻ t, ‖(mul ℂ ℂ) (γ t) (f (x - t))‖ₑ ∂volume
      = ∫⁻ t, a t * b (x - t) ∂volume :=
        lintegral_congr fun t ↦ by simp [a, b, mul_apply', eNorm_mul]
    _ = (a ⋆ₗ[volume] b) x := by
        rw [lconvolution_def]
        refine lintegral_congr fun t ↦ ?_
        rw [neg_add_eq_sub]
    _ < ⊤ := hfin

/-- The continuous deconvolution operator `T_γ : L²(E; ℂ) →L[ℂ] L²(E; ℂ)` defined by
`T_γ f = γ * f` for an integrable kernel `γ ∈ L¹(E; ℂ)`. -/
def convolutionOp (γ : E → ℂ) (hγ : Integrable γ volume) :
    Lp (α := E) ℂ 2 volume →L[ℂ] Lp (α := E) ℂ 2 volume :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ (memLp_convolution_of_integrable γ hγ f).toLp (γ ⋆[mul ℂ ℂ, volume] f)
      map_add' := fun f₁ f₂ ↦ by
        apply Lp.ext
        have hcongr : γ ⋆[mul ℂ ℂ, volume] ⇑(f₁ + f₂) = γ ⋆[mul ℂ ℂ, volume] (⇑f₁ + ⇑f₂) :=
          convolution_congr (mul ℂ ℂ) EventuallyEq.rfl (Lp.coeFn_add f₁ f₂)
        filter_upwards [MemLp.coeFn_toLp (memLp_convolution_of_integrable γ hγ (f₁ + f₂)),
          Lp.coeFn_add
            ((memLp_convolution_of_integrable γ hγ f₁).toLp (γ ⋆[mul ℂ ℂ, volume] f₁))
            ((memLp_convolution_of_integrable γ hγ f₂).toLp (γ ⋆[mul ℂ ℂ, volume] f₂)),
          MemLp.coeFn_toLp (memLp_convolution_of_integrable γ hγ f₁),
          MemLp.coeFn_toLp (memLp_convolution_of_integrable γ hγ f₂),
          ae_convolutionExistsAt_of_integrable γ hγ f₁,
          ae_convolutionExistsAt_of_integrable γ hγ f₂] with x h12 hadd h1 h2 hex1 hex2
        rw [h12, hadd, Pi.add_apply, h1, h2, hcongr, hex1.distrib_add hex2]
      map_smul' := fun c f ↦ by
        rw [RingHom.id_apply]
        apply Lp.ext
        have hcongr : γ ⋆[mul ℂ ℂ, volume] ⇑(c • f) = γ ⋆[mul ℂ ℂ, volume] (c • ⇑f) :=
          convolution_congr (mul ℂ ℂ) EventuallyEq.rfl (Lp.coeFn_smul c f)
        filter_upwards [MemLp.coeFn_toLp (memLp_convolution_of_integrable γ hγ (c • f)),
          Lp.coeFn_smul c
            ((memLp_convolution_of_integrable γ hγ f).toLp (γ ⋆[mul ℂ ℂ, volume] f)),
          MemLp.coeFn_toLp (memLp_convolution_of_integrable γ hγ f)] with x hcf hsmul hf
        rw [hcf, hsmul, Pi.smul_apply, hf, hcongr, convolution_smul, Pi.smul_apply] }
    (∫ x, ‖γ x‖)
    (norm_toLp_convolution_le γ hγ)

/-- Definitional formula for `convolutionOp`. -/
theorem convolutionOp_def (γ : E → ℂ) (hγ : Integrable γ volume) (f : Lp (α := E) ℂ 2 volume) :
    convolutionOp γ hγ f = (memLp_convolution_of_integrable γ hγ f).toLp (γ ⋆[mul ℂ ℂ, volume] f) :=
  rfl

/-- Almost-everywhere pointwise representation `(T_γ f)(x) = (γ * f)(x)`. -/
theorem convolutionOp_apply_ae (γ : E → ℂ) (hγ : Integrable γ volume)
    (f : Lp (α := E) ℂ 2 volume) :
    ∀ᵐ x ∂volume, (convolutionOp γ hγ f : Lp (α := E) ℂ 2 volume) x =
      (γ ⋆[mul ℂ ℂ, volume] f) x :=
  MemLp.coeFn_toLp (memLp_convolution_of_integrable γ hγ f)

/-- Almost-everywhere integral formula `(T_γ f)(x) = ∫ t, γ t * f (x - t)`. -/
theorem convolutionOp_apply_eq_integral_ae (γ : E → ℂ) (hγ : Integrable γ volume)
    (f : Lp (α := E) ℂ 2 volume) :
    ∀ᵐ x ∂volume, (convolutionOp γ hγ f : Lp (α := E) ℂ 2 volume) x = ∫ t, γ t * f (x - t) :=
  convolutionOp_apply_ae γ hγ f

/-- `L²` norm bound `‖T_γ f‖₂ ≤ (∫ x, ‖γ x‖) * ‖f‖₂`. -/
theorem norm_convolutionOp_apply_le (γ : E → ℂ) (hγ : Integrable γ volume)
    (f : Lp (α := E) ℂ 2 volume) :
    ‖convolutionOp γ hγ f‖ ≤ (∫ x, ‖γ x‖) * ‖f‖ :=
  norm_toLp_convolution_le γ hγ f

/-- Operator-norm bound `‖T_γ‖ ≤ ‖γ‖₁ = ∫ x, ‖γ x‖`. -/
theorem norm_convolutionOp_le (γ : E → ℂ) (hγ : Integrable γ volume) :
    ‖convolutionOp γ hγ‖ ≤ ∫ x, ‖γ x‖ :=
  LinearMap.mkContinuous_norm_le _ (integral_nonneg fun _ ↦ norm_nonneg _) _

/-- Continuity of the Fourier transform `𝓕 γ` for an integrable kernel `γ ∈ L¹(E; ℂ)`. -/
private lemma continuous_fourier_of_integrable (γ : E → ℂ) (hγ : Integrable γ volume) :
    Continuous (𝓕 γ) :=
  VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar continuous_inner hγ

/-- Uniform supremum bound `‖𝓕 γ ξ‖ ≤ ∫ x, ‖γ x‖` for an integrable kernel `γ ∈ L¹(E; ℂ)`. -/
private lemma norm_fourier_apply_le (γ : E → ℂ) (ξ : E) :
    ‖𝓕 γ ξ‖ ≤ ∫ x, ‖γ x‖ :=
  VectorFourier.norm_fourierIntegral_le_integral_norm _ _ _ _ _

/-- Essential boundedness `𝓕 γ ∈ L^∞(E; ℂ)` for an integrable kernel `γ ∈ L¹(E; ℂ)`. -/
theorem fourier_memLp_top (γ : E → ℂ) (hγ : Integrable γ volume) :
    MemLp (𝓕 γ) ∞ volume :=
  memLp_top_of_bound (continuous_fourier_of_integrable γ hγ).aestronglyMeasurable
    (∫ x, ‖γ x‖) (Eventually.of_forall (norm_fourier_apply_le γ))

private lemma fourier_toLp_convolution_schwartz (γ : E → ℂ) (hγ : Integrable γ volume)
    (φ : 𝓢(E, ℂ)) (hg_int : Integrable (γ ⋆[mul ℂ ℂ, volume] φ) volume)
    (hg₂ : MemLp (γ ⋆[mul ℂ ℂ, volume] φ) 2 volume) :
    𝓕 (hg₂.toLp (γ ⋆[mul ℂ ℂ, volume] φ)) =
      (((fourier_memLp_top γ hγ).toLp (𝓕 γ)) • (𝓕 φ).toLp 2 : Lp (α := E) ℂ 2 volume) := by
  let m : Lp ℂ ∞ (volume : Measure E) := (fourier_memLp_top γ hγ).toLp (𝓕 γ)
  have hconv_fourier : ∀ ξ, 𝓕 (γ ⋆[mul ℂ ℂ, volume] φ) ξ = 𝓕 γ ξ * 𝓕 φ ξ :=
    Real.fourier_mul_convolution_eq hγ φ.integrable
  apply Lp.ext
  filter_upwards [hg_int.coeFn_fourier_toLp hg₂,
    Lp.coeFn_lpSMul (r := 2) m ((𝓕 φ).toLp 2),
    (fourier_memLp_top γ hγ).coeFn_toLp,
    (𝓕 φ).coeFn_toLp 2] with ξ h1 h2 hm hφ
  have h1' :
      (𝓕 (hg₂.toLp (γ ⋆[mul ℂ ℂ, volume] φ)) : Lp (α := E) ℂ 2 volume) ξ =
        𝓕 (γ ⋆[mul ℂ ℂ, volume] φ) ξ := h1
  rw [h1', hconv_fourier ξ, h2, Pi.smul_apply', hm, hφ, smul_eq_mul]

private lemma convolutionOp_toLp_schwartz_eq (γ : E → ℂ) (hγ : Integrable γ volume) (φ : 𝓢(E, ℂ))
    (hg₂ : MemLp (γ ⋆[mul ℂ ℂ, volume] φ) 2 volume) :
    convolutionOp γ hγ (SchwartzMap.toLpCLM ℂ ℂ 2 volume φ) =
      hg₂.toLp (γ ⋆[mul ℂ ℂ, volume] φ) := by
  have hg_congr :
      (γ ⋆[mul ℂ ℂ, volume]
        (SchwartzMap.toLpCLM ℂ ℂ 2 volume φ : Lp (α := E) ℂ 2 volume)) =
        (γ ⋆[mul ℂ ℂ, volume] φ) :=
    convolution_congr (mul ℂ ℂ) EventuallyEq.rfl
      (SchwartzMap.toLpCLM_apply (𝕜 := ℂ) (F := ℂ) (p := 2) (μ := volume) (f := φ) ▸
        φ.coeFn_toLp 2)
  apply Lp.ext
  filter_upwards [convolutionOp_apply_ae γ hγ (SchwartzMap.toLpCLM ℂ ℂ 2 volume φ),
    hg₂.coeFn_toLp] with x h1 h2
  rw [h1, hg_congr, h2]

private lemma schwartz_toLp_fourier_eq (φ : 𝓢(E, ℂ)) :
    𝓕 (SchwartzMap.toLpCLM ℂ ℂ 2 volume φ) = (𝓕 φ).toLp 2 := by
  rw [SchwartzMap.toLpCLM_apply]
  exact SchwartzMap.toLp_fourier_eq φ

private lemma denseRange_schwartz_toLpCLM :
    DenseRange (SchwartzMap.toLpCLM ℂ ℂ 2 (volume : Measure E)) :=
  SchwartzMap.denseRange_toLpCLM (p := 2) ENNReal.ofNat_ne_top

private lemma memLp_convolution_schwartz (γ : E → ℂ) (hγ : Integrable γ volume) (φ : 𝓢(E, ℂ)) :
    MemLp (γ ⋆[mul ℂ ℂ, volume] φ) 2 volume := by
  have hyoung := eLpNorm_convolution_le (mul ℂ ℂ) hγ.aestronglyMeasurable
    (φ.memLp 2).aestronglyMeasurable (by norm_num : (1 : ℝ≥0∞) ≤ 2)
  exact hyoung.trans_lt (ENNReal.mul_lt_top
    (ENNReal.mul_lt_top ENNReal.coe_lt_top (memLp_one_iff_integrable.mpr hγ).eLpNorm_lt_top)
    (φ.memLp 2).eLpNorm_lt_top)

private lemma fourier_convolutionOp_schwartz (γ : E → ℂ) (hγ : Integrable γ volume)
    (φ : 𝓢(E, ℂ)) :
    𝓕 (convolutionOp γ hγ (SchwartzMap.toLpCLM ℂ ℂ 2 volume φ)) =
      (((fourier_memLp_top γ hγ).toLp (𝓕 γ)) •
        𝓕 (SchwartzMap.toLpCLM ℂ ℂ 2 volume φ) : Lp (α := E) ℂ 2 volume) := by
  have hg_int : Integrable (γ ⋆[mul ℂ ℂ, volume] φ) volume :=
    hγ.integrable_convolution (mul ℂ ℂ) φ.integrable
  have hg₂ : MemLp (γ ⋆[mul ℂ ℂ, volume] φ) 2 volume :=
    memLp_convolution_schwartz γ hγ φ
  calc 𝓕 (convolutionOp γ hγ (SchwartzMap.toLpCLM ℂ ℂ 2 volume φ))
      = 𝓕 (hg₂.toLp (γ ⋆[mul ℂ ℂ, volume] φ)) :=
        congrArg 𝓕 (convolutionOp_toLp_schwartz_eq γ hγ φ hg₂)
    _ = (((fourier_memLp_top γ hγ).toLp (𝓕 γ)) • (𝓕 φ).toLp 2 : Lp (α := E) ℂ 2 volume) :=
        fourier_toLp_convolution_schwartz γ hγ φ hg_int hg₂
    _ = (((fourier_memLp_top γ hγ).toLp (𝓕 γ)) •
          𝓕 (SchwartzMap.toLpCLM ℂ ℂ 2 volume φ) : Lp (α := E) ℂ 2 volume) :=
        congrArg (((fourier_memLp_top γ hγ).toLp (𝓕 γ)) • ·) (schwartz_toLp_fourier_eq φ).symm

private lemma fourier_convolutionOp_eq_smul (γ : E → ℂ) (hγ : Integrable γ volume)
    (f : Lp (α := E) ℂ 2 volume) :
    𝓕 (convolutionOp γ hγ f) =
      (((fourier_memLp_top γ hγ).toLp (𝓕 γ)) • 𝓕 f : Lp (α := E) ℂ 2 volume) := by
  have hc1 : Continuous (fun y : Lp (α := E) ℂ 2 volume ↦ 𝓕 (convolutionOp γ hγ y)) :=
    (Lp.fourierTransformₗᵢ E ℂ).continuous.comp (convolutionOp γ hγ).continuous
  have hc2 : Continuous (fun y : Lp (α := E) ℂ 2 volume ↦
      (((fourier_memLp_top γ hγ).toLp (𝓕 γ)) • 𝓕 y : Lp (α := E) ℂ 2 volume)) := by
    have hcont : Continuous (fun y : Lp (α := E) ℂ 2 volume ↦
        𝓕 (MeasureTheory.Lp.fourierMultiplierCLM ℂ ((fourier_memLp_top γ hγ).toLp (𝓕 γ)) y)) :=
      (Lp.fourierTransformₗᵢ E ℂ).continuous.comp
        (MeasureTheory.Lp.fourierMultiplierCLM ℂ ((fourier_memLp_top γ hγ).toLp (𝓕 γ))).continuous
    exact hcont.congr fun y ↦ Lp.fourier_fourierMultiplierCLM _ y
  exact DenseRange.induction_on denseRange_schwartz_toLpCLM f (isClosed_eq hc1 hc2)
    (fourier_convolutionOp_schwartz γ hγ)

/-- **Fourier diagonalization of convolution:** `T_γ` coincides on `L²(E; ℂ)` with the bounded
Fourier multiplier `𝓕⁻¹ [𝓕 γ] 𝓕`. -/
theorem convolutionOp_eq_fourierMultiplierCLM (γ : E → ℂ) (hγ : Integrable γ volume) :
    convolutionOp γ hγ =
      MeasureTheory.Lp.fourierMultiplierCLM ℂ ((fourier_memLp_top γ hγ).toLp (𝓕 γ)) :=
  Lp.eq_fourierMultiplierCLM_iff.mpr (fourier_convolutionOp_eq_smul γ hγ)

/-- Fourier-domain action `𝓕 (T_γ f) = [𝓕 γ] • 𝓕 f` in `L²(E; ℂ)`. -/
theorem fourier_convolutionOp_eq (γ : E → ℂ) (hγ : Integrable γ volume)
    (f : Lp (α := E) ℂ 2 volume) :
    𝓕 (convolutionOp γ hγ f) =
      (((fourier_memLp_top γ hγ).toLp (𝓕 γ)) • 𝓕 f : Lp (α := E) ℂ 2 volume) := by
  rw [convolutionOp_eq_fourierMultiplierCLM γ hγ, Lp.fourier_fourierMultiplierCLM]

/-- Almost-everywhere Fourier-domain product formula `(𝓕 (T_γ f))(ξ) = 𝓕 γ ξ * (𝓕 f)(ξ)`. -/
theorem fourier_convolutionOp_apply_ae (γ : E → ℂ) (hγ : Integrable γ volume)
    (f : Lp (α := E) ℂ 2 volume) :
    ∀ᵐ ξ ∂volume, (𝓕 (convolutionOp γ hγ f) : Lp (α := E) ℂ 2 volume) ξ =
      𝓕 γ ξ * (𝓕 f : Lp (α := E) ℂ 2 volume) ξ := by
  filter_upwards [Lp.ext_iff.mp (fourier_convolutionOp_eq γ hγ f),
    Lp.coeFn_lpSMul (r := 2) ((fourier_memLp_top γ hγ).toLp (𝓕 γ)) (𝓕 f),
    (fourier_memLp_top γ hγ).coeFn_toLp] with ξ h1 h2 hm
  rw [h1, h2, Pi.smul_apply', hm, smul_eq_mul]

/-- Injectivity of `T_γ` when `𝓕 γ ξ ≠ 0` for `volume`-almost every `ξ : E`. -/
theorem injective_convolutionOp_of_ae_fourier_ne_zero (γ : E → ℂ) (hγ : Integrable γ volume)
    (hne : ∀ᵐ ξ ∂volume, 𝓕 γ ξ ≠ 0) :
    Function.Injective (convolutionOp γ hγ) := by
  rw [injective_iff_map_eq_zero]
  intro f hf
  apply (Lp.fourierTransformₗᵢ E ℂ).injective
  rw [map_zero]
  apply Lp.ext
  filter_upwards [fourier_convolutionOp_apply_ae γ hγ f, Lp.coeFn_zero ℂ 2 volume, hne] with
    ξ hmul hzero hγξ
  have hprod : 𝓕 γ ξ * (𝓕 f : Lp (α := E) ℂ 2 volume) ξ = 0 := by
    have h0 : (𝓕 (convolutionOp γ hγ f) : Lp (α := E) ℂ 2 volume) ξ = 0 := by
      rw [hf]
      change ((Lp.fourierTransformₗᵢ E ℂ) 0 : Lp (α := E) ℂ 2 volume) ξ = 0
      rw [map_zero]
      exact hzero.trans (Pi.zero_apply ξ)
    exact hmul.symm.trans h0
  have hfz := (mul_eq_zero.mp hprod).resolve_left hγξ
  change (𝓕 f : Lp (α := E) ℂ 2 volume) ξ = (0 : Lp (α := E) ℂ 2 volume) ξ
  rw [hfz, hzero, Pi.zero_apply]

end ContinuousConvolution

/-! ### Part 2: Explicit deconvolution singular value expansion `T_γ = U⁻¹ [σ] U` -/

section DeconvolutionSVE

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Essential boundedness of a measurable real symbol `σ : E → ℝ` agreeing almost everywhere with
`𝓕 γ` for `γ ∈ L¹(E; ℂ)`. -/
theorem memLp_sigma_of_ae_fourier_eq (γ : E → ℂ) (σ : E → ℝ)
    (hσ_meas : Measurable σ) (hγ_real : ∀ᵐ ξ ∂volume, 𝓕 γ ξ = (σ ξ : ℂ)) :
    MemLp σ ∞ volume := by
  refine memLp_top_of_bound hσ_meas.aestronglyMeasurable (∫ x, ‖γ x‖) ?_
  filter_upwards [hγ_real] with ξ hξ
  rw [← Complex.norm_real, ← hξ]
  exact norm_fourier_apply_le γ ξ

/-- **Explicit singular value expansion for deconvolution:** when `𝓕 γ ξ = (σ ξ : ℂ)` with
`σ ξ > 0` almost everywhere, `T_γ = W [σ] V*` with `W = V = U⁻¹` where `U` is the
Fourier–Plancherel unitary operator on `L²(E; ℂ)`. -/
def deconvolutionSVE (γ : E → ℂ) (hγ : Integrable γ volume) (σ : E → ℝ)
    (hσ_meas : Measurable σ) (hγ_real : ∀ᵐ ξ ∂volume, 𝓕 γ ξ = (σ ξ : ℂ))
    (hσ_pos : ∀ᵐ ξ ∂volume, 0 < σ ξ) :
    SingularValueExpansion (convolutionOp γ hγ) where
  M := E
  μ := volume
  V := (MeasureTheory.Lp.fourierTransformₗᵢ E ℂ).symm
  W := ((MeasureTheory.Lp.fourierTransformₗᵢ E ℂ).symm).toLinearIsometry
  σ := σ
  measurable_σ := hσ_meas
  memLp_σ := memLp_sigma_of_ae_fourier_eq γ σ hσ_meas hγ_real
  ae_pos_σ := hσ_pos
  factorization := by
    have hmem_σ := memLp_sigma_of_ae_fourier_eq γ σ hσ_meas hγ_real
    ext1 f
    rw [convolutionOp_eq_fourierMultiplierCLM γ hγ, Lp.fourierMultiplierCLM_apply]
    simp only [comp_apply, LinearIsometry.coe_toContinuousLinearMap,
      LinearIsometryEquiv.coe_toLinearIsometry, LinearIsometryEquiv.symm_symm]
    change 𝓕⁻ (((fourier_memLp_top γ hγ).toLp (𝓕 γ)) • 𝓕 f : Lp (α := E) ℂ 2 volume) =
      𝓕⁻ (l2BoundedMult volume (fun ξ ↦ (σ ξ : ℂ)) (memLp_ofReal hmem_σ) (𝓕 f))
    congr 1
    apply Lp.ext
    filter_upwards [Lp.coeFn_lpSMul (r := 2) ((fourier_memLp_top γ hγ).toLp (𝓕 γ)) (𝓕 f),
      (fourier_memLp_top γ hγ).coeFn_toLp, hγ_real,
      l2BoundedMult_apply_ae volume (fun ξ ↦ (σ ξ : ℂ)) (memLp_ofReal hmem_σ) (𝓕 f)] with
      ξ hsmul hm hreal hmult
    rw [hsmul, Pi.smul_apply', hm, hreal, smul_eq_mul, hmult]
  range_W := by
    have hW_top :
        (((MeasureTheory.Lp.fourierTransformₗᵢ E ℂ).symm).toLinearIsometry).range = ⊤ := by
      ext y
      simp only [LinearMap.mem_range, LinearIsometry.coe_toLinearMap,
        LinearIsometryEquiv.coe_toLinearIsometry, Submodule.mem_top, iff_true]
      exact ⟨(Lp.fourierTransformₗᵢ E ℂ) y, (Lp.fourierTransformₗᵢ E ℂ).symm_apply_apply y⟩
    rw [hW_top, eq_comm, Submodule.topologicalClosure_eq_top_iff, orthogonal_range,
      LinearMap.ker_eq_bot]
    have hadj_inj : Function.Injective (convolutionOp γ hγ).adjoint := by
      rw [convolutionOp_eq_fourierMultiplierCLM γ hγ, Lp.adjoint_fourierMultiplierCLM,
        injective_iff_map_eq_zero]
      intro g hg
      apply (Lp.fourierTransformₗᵢ E ℂ).injective
      rw [map_zero]
      apply Lp.ext
      filter_upwards [Lp.ext_iff.mp (Lp.fourier_fourierMultiplierCLM
          (star ((fourier_memLp_top γ hγ).toLp (𝓕 γ))) g),
        Lp.coeFn_lpSMul (r := 2) (star ((fourier_memLp_top γ hγ).toLp (𝓕 γ))) (𝓕 g),
        Lp.coeFn_star ((fourier_memLp_top γ hγ).toLp (𝓕 γ)),
        (fourier_memLp_top γ hγ).coeFn_toLp,
        hγ_real, hσ_pos, Lp.coeFn_zero ℂ 2 volume] with
        ξ h1 h2 hstar hm hreal hpos hzero
      have h0 : (𝓕 (Lp.fourierMultiplierCLM ℂ
          (star ((fourier_memLp_top γ hγ).toLp (𝓕 γ))) g) : Lp (α := E) ℂ 2 volume) ξ = 0 := by
        rw [hg]
        change ((Lp.fourierTransformₗᵢ E ℂ) 0 : Lp (α := E) ℂ 2 volume) ξ = 0
        rw [map_zero]
        exact hzero.trans (Pi.zero_apply ξ)
      have hprod : star (σ ξ : ℂ) * (𝓕 g : Lp (α := E) ℂ 2 volume) ξ = 0 := by
        rw [← h0, h1, h2, Pi.smul_apply', hstar, Pi.star_apply, hm, hreal, smul_eq_mul]
      have hne : star (σ ξ : ℂ) ≠ 0 := star_ne_zero.mpr (Complex.ofReal_ne_zero.mpr hpos.ne')
      have hgz := (mul_eq_zero.mp hprod).resolve_left hne
      change (𝓕 g : Lp (α := E) ℂ 2 volume) ξ = (0 : Lp (α := E) ℂ 2 volume) ξ
      rw [hgz, hzero, Pi.zero_apply]
    exact hadj_inj

/-- Commutative diagram identity `T_γ ∘ U⁻¹ = U⁻¹ ∘ [σ]` for deconvolution. -/
theorem convolutionOp_comp_fourierInv (γ : E → ℂ) (hγ : Integrable γ volume) (σ : E → ℝ)
    (hσ_meas : Measurable σ) (hγ_real : ∀ᵐ ξ ∂volume, 𝓕 γ ξ = (σ ξ : ℂ))
    (hσ_pos : ∀ᵐ ξ ∂volume, 0 < σ ξ) :
    convolutionOp γ hγ ∘L
        ((MeasureTheory.Lp.fourierTransformₗᵢ E ℂ).symm :
          Lp (α := E) ℂ 2 volume →L[ℂ] Lp (α := E) ℂ 2 volume) =
      ((MeasureTheory.Lp.fourierTransformₗᵢ E ℂ).symm :
          Lp (α := E) ℂ 2 volume →L[ℂ] Lp (α := E) ℂ 2 volume) ∘L
        (deconvolutionSVE γ hγ σ hσ_meas hγ_real hσ_pos).multOp :=
  (deconvolutionSVE γ hγ σ hσ_meas hγ_real hσ_pos).comp_V

/-- Identification of `W*` in `deconvolutionSVE` with the Fourier–Plancherel operator `U`. -/
theorem W_adjoint_deconvolutionSVE (γ : E → ℂ) (hγ : Integrable γ volume) (σ : E → ℝ)
    (hσ_meas : Measurable σ) (hγ_real : ∀ᵐ ξ ∂volume, 𝓕 γ ξ = (σ ξ : ℂ))
    (hσ_pos : ∀ᵐ ξ ∂volume, 0 < σ ξ) :
    (deconvolutionSVE γ hγ σ hσ_meas hγ_real hσ_pos).W.toContinuousLinearMap.adjoint =
      ((MeasureTheory.Lp.fourierTransformₗᵢ E ℂ :
        Lp (α := E) ℂ 2 volume ≃ₗᵢ[ℂ] Lp (α := E) ℂ 2 volume) :
          Lp (α := E) ℂ 2 volume →L[ℂ] Lp (α := E) ℂ 2 volume) := by
  ext1 g
  refine ext_inner_right (𝕜 := ℂ) (E := Lp (α := E) ℂ 2 volume) fun f ↦ ?_
  calc ⟪(deconvolutionSVE γ hγ σ hσ_meas hγ_real hσ_pos).W.toContinuousLinearMap.adjoint g, f⟫_ℂ
      = ⟪g, (deconvolutionSVE γ hγ σ hσ_meas hγ_real hσ_pos).W.toContinuousLinearMap f⟫_ℂ :=
        ContinuousLinearMap.adjoint_inner_left _ f g
    _ = ⟪g, (Lp.fourierTransformₗᵢ E ℂ).symm f⟫_ℂ := rfl
    _ = ⟪(Lp.fourierTransformₗᵢ E ℂ) g,
          (Lp.fourierTransformₗᵢ E ℂ) ((Lp.fourierTransformₗᵢ E ℂ).symm f)⟫_ℂ :=
        ((Lp.fourierTransformₗᵢ E ℂ).inner_map_map _ _).symm
    _ = ⟪(Lp.fourierTransformₗᵢ E ℂ) g, f⟫_ℂ := by
        rw [(Lp.fourierTransformₗᵢ E ℂ).apply_symm_apply]

end DeconvolutionSVE

/-! ### Part 3: Riemann–Lebesgue lemma and ill-posedness of deconvolution -/

section DeconvolutionIllPosedness

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **Riemann–Lebesgue lemma:** for any integrable kernel `γ ∈ L¹(E; ℂ)` (and unconditionally
via Bochner totalization), `𝓕 γ ξ → 0` as `ξ → ∞` along `cocompact E`. -/
theorem tendsto_fourier_cocompact (γ : E → ℂ) :
    Tendsto (𝓕 γ) (cocompact E) (𝓝 0) := by
  have heq : 𝓕 γ = fun w ↦ ∫ v, Real.fourierChar (-⟪v, w⟫_ℝ) • γ v := funext (Real.fourier_eq γ)
  rw [heq]
  exact tendsto_integral_exp_inner_smul_cocompact γ

/-- On a nontrivial finite-dimensional real inner product space `E`, the deconvolution singular
value multiplier `σ` is never essentially bounded away from zero. -/
theorem not_ae_bddBelow_deconvolution_σ [Nontrivial E] (γ : E → ℂ) (hγ : Integrable γ volume)
    (σ : E → ℝ) (hσ_meas : Measurable σ) (hγ_real : ∀ᵐ ξ ∂volume, 𝓕 γ ξ = (σ ξ : ℂ))
    (hσ_pos : ∀ᵐ ξ ∂volume, 0 < σ ξ) :
    ¬ ∃ ε > 0, ∀ᵐ ξ ∂(volume : Measure E),
      ε ≤ (deconvolutionSVE γ hγ σ hσ_meas hγ_real hσ_pos).σ ξ := by
  rintro ⟨ε, hε, hae⟩
  dsimp only [deconvolutionSVE] at hae
  have hlim := tendsto_fourier_cocompact γ
  rw [Metric.tendsto_nhds] at hlim
  have hev := hlim ε hε
  rw [Filter.eventually_iff, Filter.mem_cocompact] at hev
  obtain ⟨K, hK_comp, hK⟩ := hev
  have hnot_comp : ¬ IsCompact (Set.univ : Set E) :=
    (inferInstance : NoncompactSpace E).noncompact_univ
  have hne_univ : K ≠ Set.univ := fun hKu ↦ hnot_comp (hKu ▸ hK_comp)
  have hcompl_ne : Kᶜ.Nonempty := Set.nonempty_compl.mpr hne_univ
  have hpos_vol : 0 < volume Kᶜ := hK_comp.isClosed.isOpen_compl.measure_pos volume hcompl_ne
  have hnull : ∀ᵐ ξ ∂volume, ξ ∉ Kᶜ := by
    filter_upwards [hae, hγ_real] with ξ hεξ hreal hmem
    have hlt : ‖𝓕 γ ξ‖ < ε := by
      simpa [dist_eq_norm] using hK hmem
    have hge : ε ≤ ‖𝓕 γ ξ‖ := by
      rw [hreal, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (lt_of_lt_of_le hε hεξ)]
      exact hεξ
    linarith
  have hzero_vol : volume Kᶜ = 0 := by
    simpa only [not_not, Set.ofPred_mem_eq] using ae_iff.mp hnull
  exact hpos_vol.ne' hzero_vol

/-- On nontrivial `E`, the range of `T_γ` is not closed in `L²(E; ℂ)`. -/
theorem not_isClosed_range_convolutionOp [Nontrivial E] (γ : E → ℂ) (hγ : Integrable γ volume)
    (σ : E → ℝ) (hσ_meas : Measurable σ) (hγ_real : ∀ᵐ ξ ∂volume, 𝓕 γ ξ = (σ ξ : ℂ))
    (hσ_pos : ∀ᵐ ξ ∂volume, 0 < σ ξ) :
    ¬ IsClosed ((convolutionOp γ hγ).range : Set (Lp (α := E) ℂ 2 volume)) :=
  (deconvolutionSVE γ hγ σ hσ_meas hγ_real hσ_pos).not_isClosed_range_iff_not_ae_bddBelow.mpr
    (not_ae_bddBelow_deconvolution_σ γ hγ σ hσ_meas hγ_real hσ_pos)

/-- On nontrivial `E`, the minimum modulus of `T_γ` vanishes: `minModulus T_γ = 0`. -/
theorem minModulus_convolutionOp_eq_zero [Nontrivial E] (γ : E → ℂ) (hγ : Integrable γ volume)
    (σ : E → ℝ) (hσ_meas : Measurable σ) (hγ_real : ∀ᵐ ξ ∂volume, 𝓕 γ ξ = (σ ξ : ℂ))
    (hσ_pos : ∀ᵐ ξ ∂volume, 0 < σ ξ) :
    minModulus (convolutionOp γ hγ) = 0 := by
  have : Nontrivial (Lp (α := E) ℂ 2 volume) := by
    let b := indicatorConstLp 2 measurableSet_ball
      (measure_ball_lt_top (μ := volume) (x := (0 : E)) (r := 1)).ne (1 : ℂ)
    refine ⟨⟨b, 0, fun hb0 ↦ ?_⟩⟩
    have hae_mem : ∀ᵐ x ∂volume, x ∈ Metric.ball (0 : E) 1 → b x = 1 :=
      indicatorConstLp_coeFn_mem
    have hae_zero : ∀ᵐ x ∂volume, b x = 0 := by
      filter_upwards [Lp.ext_iff.mp hb0, Lp.coeFn_zero ℂ 2 volume] with x hx hz
      exact hx.trans hz
    have hae_notMem : ∀ᵐ x ∂volume, x ∉ Metric.ball (0 : E) 1 := by
      filter_upwards [hae_mem, hae_zero] with x hmem hz hxb
      exact one_ne_zero ((hmem hxb).symm.trans hz)
    exact (Metric.measure_ball_pos volume (0 : E) zero_lt_one).ne'
      (by simpa only [not_not, Set.ofPred_mem_eq] using ae_iff.mp hae_notMem)
  exact (deconvolutionSVE γ hγ σ hσ_meas hγ_real hσ_pos).minModulus_eq_zero_iff_not_ae_bddBelow.mpr
    (not_ae_bddBelow_deconvolution_σ γ hγ σ hσ_meas hγ_real hσ_pos)

end DeconvolutionIllPosedness

/-! ### Part 4: Parseval identity and interpolating regularization for deconvolution -/

section DeconvolutionRegularization

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **Parseval identity for the Tikhonov functional:**
`‖g - T_γ f‖² + ‖f‖² = ‖U g - [σ] (U f)‖² + ‖U f‖²`. -/
theorem parseval_tikhonov_functional (γ : E → ℂ) (hγ : Integrable γ volume) (σ : E → ℝ)
    (hσ_meas : Measurable σ) (hγ_real : ∀ᵐ ξ ∂volume, 𝓕 γ ξ = (σ ξ : ℂ))
    (hσ_pos : ∀ᵐ ξ ∂volume, 0 < σ ξ) (f g : Lp (α := E) ℂ 2 volume) :
    let U := MeasureTheory.Lp.fourierTransformₗᵢ E ℂ
    ‖g - convolutionOp γ hγ f‖ ^ 2 + ‖f‖ ^ 2 =
      ‖U g - l2BoundedMult volume (fun ξ ↦ (σ ξ : ℂ))
        (memLp_ofReal (memLp_sigma_of_ae_fourier_eq γ σ hσ_meas hγ_real)) (U f)‖ ^ 2 +
        ‖U f‖ ^ 2 := by
  dsimp only
  set U := MeasureTheory.Lp.fourierTransformₗᵢ E ℂ
  have hTf : U (convolutionOp γ hγ f) =
      l2BoundedMult volume (fun ξ ↦ (σ ξ : ℂ))
        (memLp_ofReal (memLp_sigma_of_ae_fourier_eq γ σ hσ_meas hγ_real)) (U f) := by
    have heq : convolutionOp γ hγ f =
        U.symm ((deconvolutionSVE γ hγ σ hσ_meas hγ_real hσ_pos).multOp (U f)) :=
      (deconvolutionSVE γ hγ σ hσ_meas hγ_real hσ_pos).apply_eq f
    rw [heq]
    exact U.apply_symm_apply _
  rw [← U.norm_map (g - convolutionOp γ hγ f), map_sub, hTf, ← U.norm_map f]

/-- Measurability of the complex-valued interpolating filter `s ↦ (interpFilter τ α s : ℂ)`. -/
theorem measurable_ofReal_interpFilter (τ α : ℝ) :
    Measurable (fun s : ℝ ↦ (interpFilter τ α s : ℂ)) :=
  Complex.continuous_ofReal.measurable.comp (measurable_interpFilter τ α)

/-- Linear singular-value bound `‖(interpFilter τ α s : ℂ)‖ ≤ (1 / √α) * s` for `0 ≤ τ`,
`0 < α`, and `0 < s`. -/
theorem exists_linear_bound_ofReal_interpFilter {τ : ℝ} (hτ : 0 ≤ τ) :
    ∀ α > 0, ∃ c > 0, ∀ s > 0, ‖(interpFilter τ α s : ℂ)‖ ≤ c * s := by
  intro α hα
  refine ⟨1 / Real.sqrt α, by positivity, fun s hs ↦ ?_⟩
  rw [Complex.norm_real, Real.norm_eq_abs]
  exact interpFilter_le_inv_sqrt_mul hτ hα hs.le

/-- **Interpolating regularization of deconvolution:** for every `0 ≤ τ`, the spectral filter
operator family `spectralRegOp (deconvolutionSVE ...) (fun α s ↦ (interpFilter τ α s : ℂ))`
regularizes the unbounded Moore–Penrose pseudoinverse `T_γ†`. -/
theorem isRegularization_deconvolution_interpFilter (γ : E → ℂ) (hγ : Integrable γ volume)
    (σ : E → ℝ) (hσ_meas : Measurable σ) (hγ_real : ∀ᵐ ξ ∂volume, 𝓕 γ ξ = (σ ξ : ℂ))
    (hσ_pos : ∀ᵐ ξ ∂volume, 0 < σ ξ) {τ : ℝ} (hτ : 0 ≤ τ) :
    IsRegularization (convolutionOp γ hγ)
      (spectralRegOp (deconvolutionSVE γ hγ σ hσ_meas hγ_real hσ_pos)
        (fun α s ↦ (interpFilter τ α s : ℂ))
        (fun α _ ↦ measurable_ofReal_interpFilter τ α)
        (exists_linear_bound_ofReal_interpFilter hτ)) := by
  refine isRegularization_spectralRegOp
    (deconvolutionSVE γ hγ σ hσ_meas hγ_real hσ_pos)
    (fun α s ↦ (interpFilter τ α s : ℂ))
    (fun α _ ↦ measurable_ofReal_interpFilter τ α)
    ⟨(1 : ℝ), zero_lt_one, fun α _ s _ ↦ by
      rw [Complex.norm_real, Real.norm_eq_abs]
      exact abs_interpFilter_le_one τ α s⟩
    (exists_linear_bound_ofReal_interpFilter hτ)
    (fun s hs ↦ ?_)
  exact (Complex.continuous_ofReal.tendsto 1).comp (tendsto_interpFilter_nhdsGT_zero hτ hs)

/-- **Variational and Fourier characterization of deconvolution reconstructions:** for `0 ≤ τ`,
`0 < α`, and `g ∈ L²(E; ℂ)`, `f_α = interpMinimizer (deconvolutionSVE ...) τ hτ α hα g` is the
unique global minimizer of `interpObjective` over `D(H_α)` and satisfies
`(U f_α)(ξ) = σ(ξ)⁻¹ q_τ(α, σ(ξ)) (U g)(ξ)` almost everywhere. -/
theorem deconvolution_interpMinimizer_spec (γ : E → ℂ) (hγ : Integrable γ volume)
    (σ : E → ℝ) (hσ_meas : Measurable σ) (hγ_real : ∀ᵐ ξ ∂volume, 𝓕 γ ξ = (σ ξ : ℂ))
    (hσ_pos : ∀ᵐ ξ ∂volume, 0 < σ ξ) {τ : ℝ} (hτ : 0 ≤ τ) {α : ℝ} (hα : 0 < α)
    (g : Lp (α := E) ℂ 2 volume) :
    let SVE := deconvolutionSVE γ hγ σ hσ_meas hγ_real hσ_pos
    let f_α := interpMinimizer SVE τ hτ α hα g
    (∃! f : (penaltyOp SVE τ α).domain,
        IsLeast (Set.range (interpObjective SVE τ α g)) (interpObjective SVE τ α g f)) ∧
      IsLeast (Set.range (interpObjective SVE τ α g))
        (interpObjective SVE τ α g ⟨f_α, interpMinimizer_mem_penaltyDomain SVE hτ hα g⟩) ∧
      (∀ᵐ ξ ∂volume,
        (MeasureTheory.Lp.fourierTransformₗᵢ E ℂ f_α) ξ =
          (((σ ξ)⁻¹ * interpFilter τ α (σ ξ) : ℝ) : ℂ) *
            (MeasureTheory.Lp.fourierTransformₗᵢ E ℂ g) ξ) := by
  dsimp only
  set SVE := deconvolutionSVE γ hγ σ hσ_meas hγ_real hσ_pos
  refine ⟨existsUnique_isLeast_interpObjective SVE hτ hα g,
    isLeast_interpObjective SVE hτ hα g, ?_⟩
  have hae := symm_V_interpMinimizer_ae SVE hτ hα g
  have hW : SVE.W.toContinuousLinearMap.adjoint g = MeasureTheory.Lp.fourierTransformₗᵢ E ℂ g :=
    DFunLike.congr_fun (W_adjoint_deconvolutionSVE γ hγ σ hσ_meas hγ_real hσ_pos) g
  rw [hW] at hae
  exact hae

end DeconvolutionRegularization

/-! ### Part 5: Joint non-vacuity witness on Gaussian deconvolution in `ℝ^(n+1)` -/

section GaussianDeconvolutionWitness

/-- Normalized Gaussian kernel `γ(x) = exp(-π ‖x‖²)` on `EuclideanSpace ℝ (Fin (n + 1))`. -/
def gaussianDeconvolutionKernel (n : ℕ) : EuclideanSpace ℝ (Fin (n + 1)) → ℂ :=
  (SchwartzMap.gaussian (V := EuclideanSpace ℝ (Fin (n + 1))) (b := (Real.pi : ℂ))
    (by simp [Real.pi_pos]) : 𝓢(EuclideanSpace ℝ (Fin (n + 1)), ℂ))

/-- Definitional formula for `gaussianDeconvolutionKernel`. -/
theorem gaussianDeconvolutionKernel_def (n : ℕ) :
    gaussianDeconvolutionKernel n =
      (SchwartzMap.gaussian (V := EuclideanSpace ℝ (Fin (n + 1))) (b := (Real.pi : ℂ))
        (by simp [Real.pi_pos]) : 𝓢(EuclideanSpace ℝ (Fin (n + 1)), ℂ)) :=
  rfl

/-- Pointwise evaluation `gaussianDeconvolutionKernel n x = Complex.exp (-π * ‖x‖²)`. -/
@[simp]
theorem gaussianDeconvolutionKernel_apply (n : ℕ) (x : EuclideanSpace ℝ (Fin (n + 1))) :
    gaussianDeconvolutionKernel n x = Complex.exp (-(Real.pi : ℂ) * ‖x‖ ^ 2) :=
  SchwartzMap.gaussian_apply (by simp [Real.pi_pos]) x

/-- Real Gaussian Fourier multiplier `σ(ξ) = exp(-π ‖ξ‖²)` on `EuclideanSpace ℝ (Fin (n + 1))`. -/
def gaussianDeconvolutionSigma (n : ℕ) (ξ : EuclideanSpace ℝ (Fin (n + 1))) : ℝ :=
  Real.exp (-Real.pi * ‖ξ‖ ^ 2)

/-- Definitional formula for `gaussianDeconvolutionSigma`. -/
theorem gaussianDeconvolutionSigma_def (n : ℕ) :
    gaussianDeconvolutionSigma n = fun ξ ↦ Real.exp (-Real.pi * ‖ξ‖ ^ 2) :=
  rfl

/-- Pointwise evaluation `gaussianDeconvolutionSigma n ξ = Real.exp (-π ‖ξ‖²)`. -/
@[simp]
theorem gaussianDeconvolutionSigma_apply (n : ℕ) (ξ : EuclideanSpace ℝ (Fin (n + 1))) :
    gaussianDeconvolutionSigma n ξ = Real.exp (-Real.pi * ‖ξ‖ ^ 2) :=
  rfl

/-- Integrability of `gaussianDeconvolutionKernel n` on `EuclideanSpace ℝ (Fin (n + 1))`. -/
theorem integrable_gaussianDeconvolutionKernel (n : ℕ) :
    Integrable (gaussianDeconvolutionKernel n) volume := by
  let g : 𝓢(EuclideanSpace ℝ (Fin (n + 1)), ℂ) :=
    SchwartzMap.gaussian (V := EuclideanSpace ℝ (Fin (n + 1))) (b := (Real.pi : ℂ))
      (by simp [Real.pi_pos])
  exact g.integrable

/-- Borelian measurability of `gaussianDeconvolutionSigma n`. -/
theorem measurable_gaussianDeconvolutionSigma (n : ℕ) :
    Measurable (gaussianDeconvolutionSigma n) :=
  (Real.continuous_exp.comp (continuous_const.mul (continuous_norm.pow 2))).measurable

/-- Strict positivity `0 < gaussianDeconvolutionSigma n ξ` everywhere. -/
theorem gaussianDeconvolutionSigma_pos (n : ℕ) (ξ : EuclideanSpace ℝ (Fin (n + 1))) :
    0 < gaussianDeconvolutionSigma n ξ :=
  Real.exp_pos _

/-- Self-Fourier identity
`𝓕 (gaussianDeconvolutionKernel n) ξ = (gaussianDeconvolutionSigma n ξ : ℂ)` everywhere on
`EuclideanSpace ℝ (Fin (n + 1))`. -/
theorem fourier_gaussianDeconvolutionKernel (n : ℕ) (ξ : EuclideanSpace ℝ (Fin (n + 1))) :
    𝓕 (gaussianDeconvolutionKernel n) ξ = (gaussianDeconvolutionSigma n ξ : ℂ) := by
  let g : 𝓢(EuclideanSpace ℝ (Fin (n + 1)), ℂ) :=
    SchwartzMap.gaussian (V := EuclideanSpace ℝ (Fin (n + 1))) (b := (Real.pi : ℂ))
      (by simp [Real.pi_pos])
  have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hinv := SchwartzMap.fourierInv_gaussian
    (V := EuclideanSpace ℝ (Fin (n + 1))) (b := (Real.pi : ℂ)) (by simp [Real.pi_pos]) (-ξ)
  have hdiv : (Real.pi : ℂ) / (Real.pi : ℂ) = 1 := div_self hpi_ne
  have hexp :
      -(Real.pi : ℂ) ^ 2 * ‖-ξ‖ ^ 2 / (Real.pi : ℂ) = -(Real.pi : ℂ) * ‖ξ‖ ^ 2 := by
    rw [norm_neg]
    field_simp [hpi_ne]
  have hf_eq : 𝓕 (g : EuclideanSpace ℝ (Fin (n + 1)) → ℂ) ξ =
      𝓕⁻ (g : EuclideanSpace ℝ (Fin (n + 1)) → ℂ) (-ξ) := by
    rw [Real.fourierInv_eq_fourier_neg, neg_neg]
  change 𝓕 (g : EuclideanSpace ℝ (Fin (n + 1)) → ℂ) ξ = _
  rw [hf_eq, ← SchwartzMap.fourierInv_coe, hinv, hdiv, Complex.one_cpow, one_mul, hexp,
    gaussianDeconvolutionSigma_apply, Complex.ofReal_exp]
  congr 1
  push_cast
  ring

/-- **Joint non-vacuity witness on Gaussian deconvolution in `ℝ^(n+1)`:** `T_γ` with
`γ(x) = exp(-π ‖x‖²)` is bounded, injective, ill-posed (`minModulus = 0`, non-closed range),
admits `deconvolutionSVE`, is regularized by `q_τ` for every `τ ≥ 0`, and admits a unique
variational minimizer for every `τ ≥ 0, α > 0`. -/
theorem gaussianDeconvolution_joint_witness (n : ℕ) :
    let E := EuclideanSpace ℝ (Fin (n + 1))
    let γ := gaussianDeconvolutionKernel n
    let hγ := integrable_gaussianDeconvolutionKernel n
    let σ := gaussianDeconvolutionSigma n
    let SVE := deconvolutionSVE γ hγ σ (measurable_gaussianDeconvolutionSigma n)
      (Eventually.of_forall (fourier_gaussianDeconvolutionKernel n))
      (Eventually.of_forall (gaussianDeconvolutionSigma_pos n))
    (∀ ξ : E, 𝓕 γ ξ = (σ ξ : ℂ)) ∧
    (∀ ξ : E, 0 < σ ξ) ∧
    Function.Injective (convolutionOp γ hγ) ∧
    ¬ IsClosed ((convolutionOp γ hγ).range : Set (Lp (α := E) ℂ 2 volume)) ∧
    minModulus (convolutionOp γ hγ) = 0 ∧
    (∀ (τ : ℝ) (_ : 0 ≤ τ),
      IsRegularization (convolutionOp γ hγ)
        (spectralRegOp SVE (fun α s ↦ (interpFilter τ α s : ℂ))
          (fun α _ ↦ measurable_ofReal_interpFilter τ α)
          (exists_linear_bound_ofReal_interpFilter ‹0 ≤ τ›))) ∧
    (∀ (τ : ℝ) (_ : 0 ≤ τ) (α : ℝ) (_ : 0 < α) (g : Lp (α := E) ℂ 2 volume),
      ∃! f : (penaltyOp SVE τ α).domain,
        IsLeast (Set.range (interpObjective SVE τ α g)) (interpObjective SVE τ α g f)) := by
  dsimp only
  set E := EuclideanSpace ℝ (Fin (n + 1))
  set γ := gaussianDeconvolutionKernel n
  set hγ := integrable_gaussianDeconvolutionKernel n
  set σ := gaussianDeconvolutionSigma n
  have hae_real : ∀ᵐ ξ ∂volume, 𝓕 γ ξ = (σ ξ : ℂ) :=
    Eventually.of_forall (fourier_gaussianDeconvolutionKernel n)
  have hae_pos : ∀ᵐ ξ ∂volume, 0 < σ ξ :=
    Eventually.of_forall (gaussianDeconvolutionSigma_pos n)
  set SVE := deconvolutionSVE γ hγ σ (measurable_gaussianDeconvolutionSigma n) hae_real hae_pos
  refine ⟨fourier_gaussianDeconvolutionKernel n, gaussianDeconvolutionSigma_pos n,
    SVE.injective_T,
    not_isClosed_range_convolutionOp γ hγ σ (measurable_gaussianDeconvolutionSigma n)
      hae_real hae_pos,
    minModulus_convolutionOp_eq_zero γ hγ σ (measurable_gaussianDeconvolutionSigma n)
      hae_real hae_pos,
    fun τ hτ ↦ isRegularization_deconvolution_interpFilter γ hγ σ
      (measurable_gaussianDeconvolutionSigma n) hae_real hae_pos hτ,
    fun τ hτ α hα g ↦ existsUnique_isLeast_interpObjective SVE hτ hα g⟩

end GaussianDeconvolutionWitness

/-! ### Part 6: Discrete zero-padded convolution and discrete spectral filtering -/

section DiscreteFiltering

/-- Zero-padded extension of a finite sample vector `v : Fin n → 𝕜` to all integer indices
`k : ℤ`, equal to `v ⟨k.toNat, _⟩` when `0 ≤ k < n` and `0` otherwise. -/
def zeroPad {𝕜 : Type*} [Zero 𝕜] {n : ℕ} (v : Fin n → 𝕜) (k : ℤ) : 𝕜 :=
  if hk : 0 ≤ k ∧ k < n then v ⟨k.toNat, Int.ofNat_lt.mp (by omega)⟩ else 0

/-- Definitional formula for `zeroPad`. -/
theorem zeroPad_def {𝕜 : Type*} [Zero 𝕜] {n : ℕ} (v : Fin n → 𝕜) (k : ℤ) :
    zeroPad v k = if hk : 0 ≤ k ∧ k < n then v ⟨k.toNat, Int.ofNat_lt.mp (by omega)⟩ else 0 :=
  rfl

/-- Evaluation of `zeroPad` on an in-bounds `Fin n` index. -/
@[simp]
theorem zeroPad_coe {𝕜 : Type*} [Zero 𝕜] {n : ℕ} (v : Fin n → 𝕜) (i : Fin n) :
    zeroPad v (i : ℤ) = v i := by
  rw [zeroPad]
  have hk : 0 ≤ (i : ℤ) ∧ (i : ℤ) < n := ⟨Int.natCast_nonneg _, Int.ofNat_lt.mpr i.2⟩
  split_ifs
  congr 1

/-- Evaluation of `zeroPad` outside `0 ≤ k < n`. -/
theorem zeroPad_of_not_mem {𝕜 : Type*} [Zero 𝕜] {n : ℕ} (v : Fin n → 𝕜) {k : ℤ}
    (hk : ¬ (0 ≤ k ∧ k < n)) :
    zeroPad v k = 0 := by
  rw [zeroPad, dite_eq_right_iff.mpr fun h ↦ absurd h hk]

/-- **Discrete zero-padded convolution**:
`g_j = ∑_{j'=0}^{n-1} f_{j - j'} γ_{j'} h` with grid spacing `h` and zero-padded boundary
extension outside `{0, ..., n - 1}`. -/
def discreteConv {𝕜 : Type*} [Semiring 𝕜] {n : ℕ} (h : 𝕜) (f γ : Fin n → 𝕜)
    (j : Fin n) : 𝕜 :=
  ∑ j' : Fin n, zeroPad f ((j : ℤ) - (j' : ℤ)) * γ j' * h

/-- Definitional formula for `discreteConv`. -/
theorem discreteConv_def {𝕜 : Type*} [Semiring 𝕜] {n : ℕ} (h : 𝕜) (f γ : Fin n → 𝕜) :
    discreteConv h f γ = fun j : Fin n ↦ ∑ j' : Fin n, zeroPad f ((j : ℤ) - (j' : ℤ)) * γ j' * h :=
  rfl

/-- Pointwise evaluation of `discreteConv`. -/
@[simp]
theorem discreteConv_apply {𝕜 : Type*} [Semiring 𝕜] {n : ℕ} (h : 𝕜) (f γ : Fin n → 𝕜)
    (j : Fin n) :
    discreteConv h f γ j = ∑ j' : Fin n, zeroPad f ((j : ℤ) - (j' : ℤ)) * γ j' * h :=
  rfl

/-- Triangular lower-bandwidth reduction `discreteConv h f γ j = ∑ j' ≤ j, f (j - j') * γ j' * h`
resulting from zero-padding for negative indices. -/
theorem discreteConv_eq_sum_le {𝕜 : Type*} [Semiring 𝕜] {n : ℕ} (h : 𝕜) (f γ : Fin n → 𝕜)
    (j : Fin n) :
    discreteConv h f γ j = ∑ j' ∈ Finset.univ.filter (· ≤ j), f (j - j') * γ j' * h := by
  rw [discreteConv_apply, Finset.sum_filter]
  refine Finset.sum_congr rfl fun j' _ ↦ ?_
  by_cases hle : j' ≤ j
  · rw [ite_eq_left_iff.mpr fun hnot ↦ absurd hle hnot]
    have hsub : ((j : ℤ) - (j' : ℤ)) = ((j - j' : Fin n) : ℤ) := by
      rw [Fin.coe_sub_iff_le.mpr hle, Int.ofNat_sub hle]
    rw [hsub, zeroPad_coe]
  · rw [ite_eq_right_iff.mpr fun hnot ↦ absurd hnot hle]
    have hlt : (j : ℕ) < (j' : ℕ) := Nat.lt_of_not_ge hle
    rw [zeroPad_of_not_mem f (by omega), zero_mul, zero_mul]

/-- Unitary equivalence
`Lp ℂ 2 (Measure.count : Measure (Fin n)) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin n)`. -/
def lpCountEquivEuclidean (n : ℕ) :
    Lp ℂ 2 (Measure.count : Measure (Fin n)) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin n) where
  toFun := fun u ↦ WithLp.toLp 2 (fun j : Fin n ↦ u j)
  invFun := fun x ↦ (MemLp.of_discrete (μ := Measure.count)).toLp (fun j : Fin n ↦ x.ofLp j)
  left_inv := fun u ↦ by
    apply Lp.ext
    rw [Filter.EventuallyEq, Measure.ae_count_iff]
    intro j
    exact Measure.ae_count_iff.mp (MemLp.of_discrete (μ := Measure.count)).coeFn_toLp j
  right_inv := fun x ↦ by
    ext j
    exact Measure.ae_count_iff.mp (MemLp.of_discrete (μ := Measure.count)).coeFn_toLp j
  map_add' := fun u v ↦ by
    ext j
    exact Measure.ae_count_iff.mp (Lp.coeFn_add u v) j
  map_smul' := fun c u ↦ by
    ext j
    exact Measure.ae_count_iff.mp (Lp.coeFn_smul c u) j
  norm_map' := fun u ↦ by
    have hsq : ‖WithLp.toLp 2 (fun j : Fin n ↦ u j)‖ ^ 2 = ‖u‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, norm_sq_eq_re_inner (𝕜 := ℂ), L2.inner_def, integral_count]
      simp only [inner_self_eq_norm_sq_to_K, map_sum, RCLike.re_to_complex]
      exact Finset.sum_congr rfl fun _ _ ↦ by norm_cast
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- Coordinate evaluation of `lpCountEquivEuclidean n`. -/
@[simp]
theorem lpCountEquivEuclidean_apply (n : ℕ)
    (u : Lp ℂ 2 (Measure.count : Measure (Fin n))) (j : Fin n) :
    (lpCountEquivEuclidean n u).ofLp j = u j := by
  simp [lpCountEquivEuclidean]

/-- Coordinate evaluation of `(lpCountEquivEuclidean n).symm`. -/
@[simp]
theorem lpCountEquivEuclidean_symm_apply (n : ℕ) (x : EuclideanSpace ℂ (Fin n)) (j : Fin n) :
    ((lpCountEquivEuclidean n).symm x : Lp ℂ 2 (Measure.count : Measure (Fin n))) j =
      x.ofLp j :=
  Measure.ae_count_iff.mp (MemLp.of_discrete (μ := Measure.count)).coeFn_toLp j

/-- Bounded diagonal multiplication operator `x ↦ (j ↦ d j * x j)` on `EuclideanSpace ℂ (Fin n)`. -/
def euclideanDiagOp {n : ℕ} (d : Fin n → ℂ) :
    EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n) :=
  ((lpCountEquivEuclidean n :
    Lp ℂ 2 (Measure.count : Measure (Fin n)) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin n)) :
      Lp ℂ 2 (Measure.count : Measure (Fin n)) →L[ℂ] EuclideanSpace ℂ (Fin n)) ∘L
    l2BoundedMult (Measure.count : Measure (Fin n)) d MemLp.of_discrete ∘L
    (((lpCountEquivEuclidean n).symm :
      EuclideanSpace ℂ (Fin n) ≃ₗᵢ[ℂ] Lp ℂ 2 (Measure.count : Measure (Fin n))) :
        EuclideanSpace ℂ (Fin n) →L[ℂ] Lp ℂ 2 (Measure.count : Measure (Fin n)))

/-- Definitional formula for `euclideanDiagOp`. -/
theorem euclideanDiagOp_def {n : ℕ} (d : Fin n → ℂ) :
    euclideanDiagOp d =
      ((lpCountEquivEuclidean n :
        Lp ℂ 2 (Measure.count : Measure (Fin n)) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin n)) :
          Lp ℂ 2 (Measure.count : Measure (Fin n)) →L[ℂ] EuclideanSpace ℂ (Fin n)) ∘L
        l2BoundedMult (Measure.count : Measure (Fin n)) d MemLp.of_discrete ∘L
        (((lpCountEquivEuclidean n).symm :
          EuclideanSpace ℂ (Fin n) ≃ₗᵢ[ℂ] Lp ℂ 2 (Measure.count : Measure (Fin n))) :
            EuclideanSpace ℂ (Fin n) →L[ℂ] Lp ℂ 2 (Measure.count : Measure (Fin n))) :=
  rfl

/-- Coordinatewise action `(euclideanDiagOp d x).ofLp j = d j * x.ofLp j`. -/
@[simp]
theorem euclideanDiagOp_apply {n : ℕ} (d : Fin n → ℂ) (x : EuclideanSpace ℂ (Fin n)) (j : Fin n) :
    (euclideanDiagOp d x).ofLp j = d j * x.ofLp j := by
  rw [euclideanDiagOp_def]
  have hae : ∀ i : Fin n,
      (l2BoundedMult (Measure.count : Measure (Fin n)) d MemLp.of_discrete
        ((lpCountEquivEuclidean n).symm x) : Lp ℂ 2 (Measure.count : Measure (Fin n))) i =
        d i * ((lpCountEquivEuclidean n).symm x : Lp ℂ 2 (Measure.count : Measure (Fin n))) i :=
    Measure.ae_count_iff.mp
      (l2BoundedMult_apply_ae (Measure.count : Measure (Fin n)) d MemLp.of_discrete
        ((lpCountEquivEuclidean n).symm x))
  change (lpCountEquivEuclidean n
    (l2BoundedMult (Measure.count : Measure (Fin n)) d MemLp.of_discrete
      ((lpCountEquivEuclidean n).symm x))).ofLp j = d j * x.ofLp j
  rw [lpCountEquivEuclidean_apply, hae j, lpCountEquivEuclidean_symm_apply]

/-- Unitary discrete convolution/diagonal operator `T = U⁻¹ diag(γHat) U` on
`EuclideanSpace ℂ (Fin n)`. -/
def discreteForwardOp {n : ℕ}
    (U : EuclideanSpace ℂ (Fin n) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin n)) (γHat : Fin n → ℝ) :
    EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n) :=
  (U.symm : EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)) ∘L
    euclideanDiagOp (fun j ↦ (γHat j : ℂ)) ∘L
    (U : EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n))

/-- Definitional formula for `discreteForwardOp`. -/
theorem discreteForwardOp_def {n : ℕ}
    (U : EuclideanSpace ℂ (Fin n) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin n)) (γHat : Fin n → ℝ) :
    discreteForwardOp U γHat =
      (U.symm : EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)) ∘L
        euclideanDiagOp (fun j ↦ (γHat j : ℂ)) ∘L
        (U : EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)) :=
  rfl

/-- Pointwise application of `discreteForwardOp`. -/
@[simp]
theorem discreteForwardOp_apply {n : ℕ}
    (U : EuclideanSpace ℂ (Fin n) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin n)) (γHat : Fin n → ℝ)
    (x : EuclideanSpace ℂ (Fin n)) :
    discreteForwardOp U γHat x = U.symm (euclideanDiagOp (fun j ↦ (γHat j : ℂ)) (U x)) :=
  rfl

/-- Discrete singular value expansion of `discreteForwardOp U γHat` over `(Fin n, Measure.count)`
when `0 < γHat j` for all `j : Fin n`. -/
def discreteSpectralSVE {n : ℕ}
    (U : EuclideanSpace ℂ (Fin n) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin n)) (γHat : Fin n → ℝ)
    (hγHat : ∀ j : Fin n, 0 < γHat j) :
    SingularValueExpansion (discreteForwardOp U γHat) where
  M := Fin n
  μ := Measure.count
  V := (lpCountEquivEuclidean n).trans U.symm
  W := ((lpCountEquivEuclidean n).trans U.symm).toLinearIsometry
  σ := γHat
  measurable_σ := continuous_of_discreteTopology.measurable
  memLp_σ := MemLp.of_discrete
  ae_pos_σ := Eventually.of_forall hγHat
  factorization := by
    ext1 x
    rw [discreteForwardOp_apply]
    simp only [comp_apply, LinearIsometry.coe_toContinuousLinearMap,
      LinearIsometryEquiv.coe_toLinearIsometry, LinearIsometryEquiv.trans_apply]
    rfl
  range_W := by
    have hW_top : (((lpCountEquivEuclidean n).trans U.symm).toLinearIsometry).range = ⊤ := by
      ext y
      simp only [LinearMap.mem_range, LinearIsometry.coe_toLinearMap,
        LinearIsometryEquiv.coe_toLinearIsometry, Submodule.mem_top, iff_true]
      exact ⟨((lpCountEquivEuclidean n).trans U.symm).symm y,
        ((lpCountEquivEuclidean n).trans U.symm).apply_symm_apply y⟩
    rw [hW_top, eq_comm, Submodule.topologicalClosure_eq_top_iff, orthogonal_range,
      LinearMap.ker_eq_bot, injective_iff_map_eq_zero]
    intro x hx
    have hx' : (discreteForwardOp U γHat).adjoint x = 0 := hx
    let y : EuclideanSpace ℂ (Fin n) :=
      U.symm (euclideanDiagOp (fun j ↦ ((γHat j : ℂ))⁻¹) (U x))
    have hTy : discreteForwardOp U γHat y = x := by
      rw [discreteForwardOp_apply]
      dsimp only [y]
      rw [U.apply_symm_apply]
      have hdiag : euclideanDiagOp (fun j ↦ (γHat j : ℂ))
          (euclideanDiagOp (fun j ↦ ((γHat j : ℂ))⁻¹) (U x)) = U x := by
        ext j
        simp only [euclideanDiagOp_apply]
        have hne : (γHat j : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hγHat j).ne'
        rw [← mul_assoc, mul_inv_cancel₀ hne, one_mul]
      rw [hdiag, U.symm_apply_apply]
    have hinner : ⟪x, x⟫_ℂ = 0 := by
      calc ⟪x, x⟫_ℂ = ⟪x, discreteForwardOp U γHat y⟫_ℂ := by rw [hTy]
        _ = ⟪(discreteForwardOp U γHat).adjoint x, y⟫_ℂ :=
            ((discreteForwardOp U γHat).adjoint_inner_left y x).symm
        _ = 0 := by rw [hx', inner_zero_left]
    exact inner_self_eq_zero.mp hinner

/-- **Discrete spectral filtering reconstruction operator**:
`f_{α,τ} = U⁻¹ diag((γHat_j)⁻¹ q_τ(α, γHat_j)) U g` on `EuclideanSpace ℂ (Fin n)`. -/
def discreteSpectralFilterOp {n : ℕ}
    (U : EuclideanSpace ℂ (Fin n) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin n)) (γHat : Fin n → ℝ)
    (τ α : ℝ) :
    EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n) :=
  (U.symm : EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)) ∘L
    euclideanDiagOp (fun j ↦ (((γHat j)⁻¹ * interpFilter τ α (γHat j) : ℝ) : ℂ)) ∘L
    (U : EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n))

/-- Definitional formula for `discreteSpectralFilterOp`. -/
theorem discreteSpectralFilterOp_def {n : ℕ}
    (U : EuclideanSpace ℂ (Fin n) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin n)) (γHat : Fin n → ℝ)
    (τ α : ℝ) :
    discreteSpectralFilterOp U γHat τ α =
      (U.symm : EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)) ∘L
        euclideanDiagOp (fun j ↦ (((γHat j)⁻¹ * interpFilter τ α (γHat j) : ℝ) : ℂ)) ∘L
        (U : EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)) :=
  rfl

/-- Pointwise application of `discreteSpectralFilterOp`. -/
@[simp]
theorem discreteSpectralFilterOp_apply {n : ℕ}
    (U : EuclideanSpace ℂ (Fin n) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin n)) (γHat : Fin n → ℝ)
    (τ α : ℝ) (g : EuclideanSpace ℂ (Fin n)) :
    discreteSpectralFilterOp U γHat τ α g =
      U.symm (euclideanDiagOp (fun j ↦ (((γHat j)⁻¹ * interpFilter τ α (γHat j) : ℝ) : ℂ))
        (U g)) :=
  rfl

/-- Spectral-domain coordinate formula
`(U (f_{α,τ})).ofLp j = (γHat_j)⁻¹ q_τ(α, γHat_j) (U g).ofLp j` matching
`\label{reconstruction_formula}`. -/
theorem apply_discreteSpectralFilterOp_coord {n : ℕ}
    (U : EuclideanSpace ℂ (Fin n) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin n)) (γHat : Fin n → ℝ)
    (τ α : ℝ) (g : EuclideanSpace ℂ (Fin n)) (j : Fin n) :
    (U (discreteSpectralFilterOp U γHat τ α g)).ofLp j =
      (((γHat j)⁻¹ * interpFilter τ α (γHat j) : ℝ) : ℂ) * (U g).ofLp j := by
  rw [discreteSpectralFilterOp_apply, U.apply_symm_apply, euclideanDiagOp_apply]

/-- Adjoint of `W` in `discreteSpectralSVE U γHat hγHat` applied to `g` equals
`(lpCountEquivEuclidean n).symm (U g)`. -/
private lemma W_adjoint_discreteSpectralSVE_apply {n : ℕ}
    (U : EuclideanSpace ℂ (Fin n) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin n)) (γHat : Fin n → ℝ)
    (hγHat : ∀ j : Fin n, 0 < γHat j) (g : EuclideanSpace ℂ (Fin n)) :
    (discreteSpectralSVE U γHat hγHat).W.toContinuousLinearMap.adjoint g =
      (lpCountEquivEuclidean n).symm (U g) := by
  refine ext_inner_right (𝕜 := ℂ) (E := Lp ℂ 2 (Measure.count : Measure (Fin n))) fun u ↦ ?_
  calc ⟪(discreteSpectralSVE U γHat hγHat).W.toContinuousLinearMap.adjoint g, u⟫_ℂ
      = ⟪g, (discreteSpectralSVE U γHat hγHat).W.toContinuousLinearMap u⟫_ℂ :=
        ContinuousLinearMap.adjoint_inner_left _ u g
    _ = ⟪g, U.symm (lpCountEquivEuclidean n u)⟫_ℂ := rfl
    _ = ⟪U g, U (U.symm (lpCountEquivEuclidean n u))⟫_ℂ := (U.inner_map_map _ _).symm
    _ = ⟪U g, lpCountEquivEuclidean n u⟫_ℂ := by rw [U.apply_symm_apply]
    _ = ⟪lpCountEquivEuclidean n ((lpCountEquivEuclidean n).symm (U g)),
          lpCountEquivEuclidean n u⟫_ℂ := by rw [(lpCountEquivEuclidean n).apply_symm_apply]
    _ = ⟪(lpCountEquivEuclidean n).symm (U g), u⟫_ℂ :=
        (lpCountEquivEuclidean n).inner_map_map _ _

/-- **Equivalence with continuous-theory spectral regularization:** for `0 ≤ τ`, `0 < α`, and
`0 < γHat`, `discreteSpectralFilterOp U γHat τ α` coincides with `spectralRegOp` applied to
`discreteSpectralSVE U γHat hγHat`. -/
theorem discreteSpectralFilterOp_eq_spectralRegOp {n : ℕ}
    (U : EuclideanSpace ℂ (Fin n) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin n)) (γHat : Fin n → ℝ)
    (hγHat : ∀ j : Fin n, 0 < γHat j) {τ : ℝ} (hτ : 0 ≤ τ) {α : ℝ} (hα : 0 < α) :
    discreteSpectralFilterOp U γHat τ α =
      spectralRegOp (discreteSpectralSVE U γHat hγHat)
        (fun α' s ↦ (interpFilter τ α' s : ℂ))
        (fun α' _ ↦ measurable_ofReal_interpFilter τ α')
        (exists_linear_bound_ofReal_interpFilter hτ) α := by
  ext1 g
  rw [spectralRegOp_of_pos (discreteSpectralSVE U γHat hγHat) _ _ _ hα]
  simp only [comp_apply, W_adjoint_discreteSpectralSVE_apply]
  have hop := l2BoundedMult_congr_ae (Measure.count : Measure (Fin n))
    (MemLp.of_discrete (μ := Measure.count)
      (f := fun j : Fin n ↦ (((γHat j)⁻¹ * interpFilter τ α (γHat j) : ℝ) : ℂ)))
    (MemLp.of_discrete (μ := Measure.count)
      (f := spectralFilterSymbol (fun α' s ↦ (interpFilter τ α' s : ℂ)) γHat α))
    (Eventually.of_forall fun j ↦ by
      rw [spectralFilterSymbol_apply]
      push_cast
      rfl)
  exact congrArg
    (fun op ↦ U.symm (lpCountEquivEuclidean n (op ((lpCountEquivEuclidean n).symm (U g))))) hop

/-- **Equivalence with the discrete variational minimizer:** for `0 ≤ τ`, `0 < α`, and
`g : EuclideanSpace ℂ (Fin n)`, `discreteSpectralFilterOp U γHat τ α g` equals
`interpMinimizer (discreteSpectralSVE U γHat hγHat) τ hτ α hα g`. -/
theorem discreteSpectralFilterOp_eq_interpMinimizer {n : ℕ}
    (U : EuclideanSpace ℂ (Fin n) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin n)) (γHat : Fin n → ℝ)
    (hγHat : ∀ j : Fin n, 0 < γHat j) {τ : ℝ} (hτ : 0 ≤ τ) {α : ℝ} (hα : 0 < α)
    (g : EuclideanSpace ℂ (Fin n)) :
    discreteSpectralFilterOp U γHat τ α g =
      interpMinimizer (discreteSpectralSVE U γHat hγHat) τ hτ α hα g := by
  rw [interpMinimizer_def, W_adjoint_discreteSpectralSVE_apply]
  change U.symm (lpCountEquivEuclidean n
      (l2BoundedMult Measure.count
        (fun j ↦ (((γHat j)⁻¹ * interpFilter τ α (γHat j) : ℝ) : ℂ)) MemLp.of_discrete
        ((lpCountEquivEuclidean n).symm (U g)))) =
    U.symm (lpCountEquivEuclidean n
      (l2BoundedMult Measure.count
        (fun j ↦ (((γHat j)⁻¹ * interpFilter τ α (γHat j) : ℝ) : ℂ)) _
        ((lpCountEquivEuclidean n).symm (U g))))
  congr 2

end DiscreteFiltering

end Papers.arxiv_2602_09505
