module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guangqian Zhao, "Localized Centered
   Second-Chaos Operator", arXiv:2606.26065, https://arxiv.org/abs/2606.26065v1. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2606_26065/README.md.
-/

public import PaperLib.Analysis.FunctionalSpaces.BesselLift
public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
public import Papers.arxiv_2606_26065.Defs
public import TauCeti.Analysis.FunctionalSpaces.BesovSpace.FourierMultiplier
public import TauCeti.Analysis.FunctionalSpaces.BesovSpace.Multiplication
import Mathlib.Analysis.Convolution
import Mathlib.Analysis.Fourier.Convolution
import Mathlib.Analysis.Fourier.FourierTransform
import Mathlib.Analysis.Fourier.Inversion
import Papers.arxiv_2606_26065.PowerLawSummability
import TauCeti.Analysis.Distribution.TemperedDistribution.LittlewoodPaley

/-!
# Paracontrolled Bridge: Physical Localization, Soft Incidence, and Exponent Windows

Formalizes the localized Bony paraproduct bridge and paracontrolled exponent window calculations
in Section 3.4 and Section 3.5 (`\label{cor:paracontrolled-app}`, `\eqref{eq:Xspace}`--
`\eqref{eq:Yspace}`, `\eqref{eq:pc-operator-formal}`--`\eqref{eq:pc-equal-gain}`) of
`arXiv:2606.26065` ("Localized Centered Second-Chaos Operators").

## Main declarations

* `Papers.arxiv_2606_26065.cutoffSchwartz`,
  `Papers.arxiv_2606_26065.fourierCutoffKernel`,
  `Papers.arxiv_2606_26065.softIncidenceKernelRe`,
  `Papers.arxiv_2606_26065.softIncidenceKernelIm`,
  `Papers.arxiv_2606_26065.fourierCutoffKernel_im_eq_zero_of_even`: Schwartz Fourier kernel
  `k = \widehat{\varphi} ∈ L¹(ℝ^d) ∩ L²(ℝ^d)` associated with a smooth compactly supported
  physical cutoff `φ`, genuine `SoftIncidenceKernel d` realizations, and reality for even `φ`.
* `Papers.arxiv_2606_26065.fourier_mul_cutoff_eq_integral_softIncidence`,
  `Papers.arxiv_2606_26065.localized_threeLeg_fourier_eq_softIncidence`,
  `Papers.arxiv_2606_26065.lpBlockSchwartz`, `Papers.arxiv_2606_26065.bonyParaproduct`,
  `Papers.arxiv_2606_26065.bonyResonant`, `Papers.arxiv_2606_26065.localizedOp`,
  `Papers.arxiv_2606_26065.localizedDistOp`,
  `Papers.arxiv_2606_26065.localizedBonyParaproduct`,
  `Papers.arxiv_2606_26065.localizedBonyResonant`,
  `Papers.arxiv_2606_26065.localized_lpBlock_threeLeg_fourier_eq_softIncidence`,
  `Papers.arxiv_2606_26065.localized_cutoffBlock_fourier_eq_baseKernel`: Fourier-convolution
  soft-incidence identities and localized Bony operators connecting physical localization to `k`.
* `Papers.arxiv_2606_26065.besovTwoInfty_norm_eq_iSup_dyadicScale`,
  `Papers.arxiv_2606_26065.besovTwoTwo_norm_eq_tsum_dyadicScale`,
  `Papers.arxiv_2606_26065.dyadicSourceENorm_eq_besov_sup`,
  `Papers.arxiv_2606_26065.dyadicTargetENorm_eq_besov_sup_add_lintegral`,
  `Papers.arxiv_2606_26065.paracontrolled_lambda_window_of_gains`,
  `Papers.arxiv_2606_26065.paracontrolled_equal_gain_window`,
  `Papers.arxiv_2606_26065.paracontrolled_equal_gain_nonempty_iff`,
  `Papers.arxiv_2606_26065.paracontrolled_d3_equal_gain_nonempty_iff`,
  `Papers.arxiv_2606_26065.paracontrolled_d3_alpha_one`: Littlewood--Paley dyadic sequence
  equivalences and paracontrolled regularity windows.

## Source correspondence

Formalizes `\eqref{eq:Xspace}`--`\eqref{eq:Yspace}` (`zgq123456.tex:913-932`) and Section 3.5
(`zgq123456.tex:1258-1335`) of `zgq123456.tex`
(`arXiv:2606.26065`).

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2606_26065

open scoped ContDiff ENNReal FourierTransform RealInnerProductSpace SchwartzMap
open Filter MeasureTheory Set

/-! ### 1. Physical Cutoff Fourier Kernel `k = \widehat{\varphi} ∈ L¹ ∩ L²` -/

/-- Schwartz map realization of a smooth compactly supported real physical cutoff `φ ∈ C_c^∞(ℝ^d)`
embedded into `ℂ`. -/
def cutoffSchwartz {d : ℕ} (φ : FreqSpace d → ℝ)
    (hφ_diff : ContDiff ℝ (⊤ : ℕ∞) φ) (hφ_supp : HasCompactSupport φ) :
    𝓢(FreqSpace d, ℂ) :=
  (hφ_supp.comp_left Complex.ofReal_zero).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp hφ_diff)

/-- Coercion of `cutoffSchwartz` to a function `FreqSpace d → ℂ`. -/
lemma coe_cutoffSchwartz {d : ℕ} (φ : FreqSpace d → ℝ)
    (hφ_diff : ContDiff ℝ (⊤ : ℕ∞) φ) (hφ_supp : HasCompactSupport φ) :
    ⇑(cutoffSchwartz φ hφ_diff hφ_supp) = fun x ↦ (φ x : ℂ) := by
  unfold cutoffSchwartz; rfl

/-- Pointwise evaluation of `cutoffSchwartz`. -/
@[simp, grind =]
lemma cutoffSchwartz_apply {d : ℕ} (φ : FreqSpace d → ℝ)
    (hφ_diff : ContDiff ℝ (⊤ : ℕ∞) φ) (hφ_supp : HasCompactSupport φ) (x : FreqSpace d) :
    cutoffSchwartz φ hφ_diff hφ_supp x = (φ x : ℂ) := by
  unfold cutoffSchwartz; rfl

/-- Complex Fourier kernel `k = \widehat{\varphi}` of a smooth compactly supported physical
cutoff `φ ∈ C_c^∞(ℝ^d)`. -/
def fourierCutoffKernel {d : ℕ} (φ : FreqSpace d → ℝ)
    (hφ_diff : ContDiff ℝ (⊤ : ℕ∞) φ) (hφ_supp : HasCompactSupport φ) :
    FreqSpace d → ℂ :=
  ⇑(SchwartzMap.fourierTransformCLM ℂ (cutoffSchwartz φ hφ_diff hφ_supp))

/-- `fourierCutoffKernel` coincides pointwise with the Schwartz Fourier transform of
`cutoffSchwartz φ hφ_diff hφ_supp`, hence belongs to `𝓢(ℝ^d, ℂ)`. -/
theorem fourierCutoffKernel_eq_schwartz {d : ℕ} (φ : FreqSpace d → ℝ)
    (hφ_diff : ContDiff ℝ (⊤ : ℕ∞) φ) (hφ_supp : HasCompactSupport φ) (ξ : FreqSpace d) :
    fourierCutoffKernel φ hφ_diff hφ_supp ξ =
      SchwartzMap.fourierTransformCLM ℂ (cutoffSchwartz φ hφ_diff hφ_supp) ξ := by
  unfold fourierCutoffKernel; rfl

/-- Definitional identity identifying `fourierCutoffKernel` with `𝓕 (fun x ↦ (φ x : ℂ))`. -/
lemma fourierCutoffKernel_def {d : ℕ} (φ : FreqSpace d → ℝ)
    (hφ_diff : ContDiff ℝ (⊤ : ℕ∞) φ) (hφ_supp : HasCompactSupport φ) :
    fourierCutoffKernel φ hφ_diff hφ_supp = 𝓕 (fun x ↦ (φ x : ℂ)) := by
  ext ξ
  rw [fourierCutoffKernel_eq_schwartz, SchwartzMap.fourierTransformCLM_apply,
    SchwartzMap.fourier_coe, coe_cutoffSchwartz]

/-- Pointwise evaluation of `fourierCutoffKernel`. -/
@[simp, grind =]
lemma fourierCutoffKernel_apply {d : ℕ} (φ : FreqSpace d → ℝ)
    (hφ_diff : ContDiff ℝ (⊤ : ℕ∞) φ) (hφ_supp : HasCompactSupport φ) (ξ : FreqSpace d) :
    fourierCutoffKernel φ hφ_diff hφ_supp ξ = 𝓕 (fun x ↦ (φ x : ℂ)) ξ :=
  congrFun (fourierCutoffKernel_def φ hφ_diff hφ_supp) ξ

/-- Continuity of `fourierCutoffKernel`. -/
theorem continuous_fourierCutoffKernel {d : ℕ} (φ : FreqSpace d → ℝ)
    (hφ_diff : ContDiff ℝ (⊤ : ℕ∞) φ) (hφ_supp : HasCompactSupport φ) :
    Continuous (fourierCutoffKernel φ hφ_diff hφ_supp) := by
  unfold fourierCutoffKernel
  exact (SchwartzMap.fourierTransformCLM ℂ (cutoffSchwartz φ hφ_diff hφ_supp)).continuous

/-- `L¹(ℝ^d)` integrability of `fourierCutoffKernel`. -/
theorem integrable_fourierCutoffKernel {d : ℕ} (φ : FreqSpace d → ℝ)
    (hφ_diff : ContDiff ℝ (⊤ : ℕ∞) φ) (hφ_supp : HasCompactSupport φ) :
    Integrable (fourierCutoffKernel φ hφ_diff hφ_supp) volume := by
  unfold fourierCutoffKernel
  exact (SchwartzMap.fourierTransformCLM ℂ (cutoffSchwartz φ hφ_diff hφ_supp)).integrable

/-- `L²(ℝ^d)` membership of `fourierCutoffKernel`. -/
theorem memLp_two_fourierCutoffKernel {d : ℕ} (φ : FreqSpace d → ℝ)
    (hφ_diff : ContDiff ℝ (⊤ : ℕ∞) φ) (hφ_supp : HasCompactSupport φ) :
    MemLp (fourierCutoffKernel φ hφ_diff hφ_supp) 2 volume := by
  unfold fourierCutoffKernel
  exact (SchwartzMap.fourierTransformCLM ℂ (cutoffSchwartz φ hφ_diff hφ_supp)).memLp 2 volume

private lemma fourierCutoffKernel_postcomp {d : ℕ} (φ : FreqSpace d → ℝ)
    (hφ_diff : ContDiff ℝ (⊤ : ℕ∞) φ) (hφ_supp : HasCompactSupport φ) (T : ℂ →L[ℝ] ℝ) :
    (fun ξ ↦ T (fourierCutoffKernel φ hφ_diff hφ_supp ξ)) =
      ⇑((SchwartzMap.fourierTransformCLM ℂ
        (cutoffSchwartz φ hφ_diff hφ_supp)).postcompCLM T) := by
  ext ξ
  rw [SchwartzMap.postcompCLM_apply, fourierCutoffKernel_eq_schwartz]

/-- Real part `Re(\widehat{\varphi}) ∈ L¹(ℝ^d) ∩ L²(ℝ^d)` packaged as a `SoftIncidenceKernel`. -/
def softIncidenceKernelRe {d : ℕ} (φ : FreqSpace d → ℝ)
    (hφ_diff : ContDiff ℝ (⊤ : ℕ∞) φ) (hφ_supp : HasCompactSupport φ) :
    SoftIncidenceKernel d where
  kernel ξ := (fourierCutoffKernel φ hφ_diff hφ_supp ξ).re
  integrable := by
    rw [show (fun ξ ↦ (fourierCutoffKernel φ hφ_diff hφ_supp ξ).re) =
      fun ξ ↦ Complex.reCLM (fourierCutoffKernel φ hφ_diff hφ_supp ξ) from rfl,
      fourierCutoffKernel_postcomp]
    exact SchwartzMap.integrable _
  memLp_two := by
    rw [show (fun ξ ↦ (fourierCutoffKernel φ hφ_diff hφ_supp ξ).re) =
      fun ξ ↦ Complex.reCLM (fourierCutoffKernel φ hφ_diff hφ_supp ξ) from rfl,
      fourierCutoffKernel_postcomp]
    exact SchwartzMap.memLp _ 2 volume

/-- Definitional expansion of `(softIncidenceKernelRe ...).kernel`. -/
lemma softIncidenceKernelRe_kernel_def {d : ℕ} (φ : FreqSpace d → ℝ)
    (hφ_diff : ContDiff ℝ (⊤ : ℕ∞) φ) (hφ_supp : HasCompactSupport φ) :
    (softIncidenceKernelRe φ hφ_diff hφ_supp).kernel =
      fun ξ ↦ (fourierCutoffKernel φ hφ_diff hφ_supp ξ).re := by
  unfold softIncidenceKernelRe; rfl

/-- Pointwise evaluation of `(softIncidenceKernelRe ...).kernel`. -/
@[simp, grind =]
lemma softIncidenceKernelRe_kernel_apply {d : ℕ} (φ : FreqSpace d → ℝ)
    (hφ_diff : ContDiff ℝ (⊤ : ℕ∞) φ) (hφ_supp : HasCompactSupport φ) (ξ : FreqSpace d) :
    (softIncidenceKernelRe φ hφ_diff hφ_supp).kernel ξ =
      (fourierCutoffKernel φ hφ_diff hφ_supp ξ).re := by
  unfold softIncidenceKernelRe; rfl

/-- Imaginary part `Im(\widehat{\varphi}) ∈ L¹(ℝ^d) ∩ L²(ℝ^d)` packaged as a
`SoftIncidenceKernel`. -/
def softIncidenceKernelIm {d : ℕ} (φ : FreqSpace d → ℝ)
    (hφ_diff : ContDiff ℝ (⊤ : ℕ∞) φ) (hφ_supp : HasCompactSupport φ) :
    SoftIncidenceKernel d where
  kernel ξ := (fourierCutoffKernel φ hφ_diff hφ_supp ξ).im
  integrable := by
    rw [show (fun ξ ↦ (fourierCutoffKernel φ hφ_diff hφ_supp ξ).im) =
      fun ξ ↦ Complex.imCLM (fourierCutoffKernel φ hφ_diff hφ_supp ξ) from rfl,
      fourierCutoffKernel_postcomp]
    exact SchwartzMap.integrable _
  memLp_two := by
    rw [show (fun ξ ↦ (fourierCutoffKernel φ hφ_diff hφ_supp ξ).im) =
      fun ξ ↦ Complex.imCLM (fourierCutoffKernel φ hφ_diff hφ_supp ξ) from rfl,
      fourierCutoffKernel_postcomp]
    exact SchwartzMap.memLp _ 2 volume

/-- Definitional expansion of `(softIncidenceKernelIm ...).kernel`. -/
lemma softIncidenceKernelIm_kernel_def {d : ℕ} (φ : FreqSpace d → ℝ)
    (hφ_diff : ContDiff ℝ (⊤ : ℕ∞) φ) (hφ_supp : HasCompactSupport φ) :
    (softIncidenceKernelIm φ hφ_diff hφ_supp).kernel =
      fun ξ ↦ (fourierCutoffKernel φ hφ_diff hφ_supp ξ).im := by
  unfold softIncidenceKernelIm; rfl

/-- Pointwise evaluation of `(softIncidenceKernelIm ...).kernel`. -/
@[simp, grind =]
lemma softIncidenceKernelIm_kernel_apply {d : ℕ} (φ : FreqSpace d → ℝ)
    (hφ_diff : ContDiff ℝ (⊤ : ℕ∞) φ) (hφ_supp : HasCompactSupport φ) (ξ : FreqSpace d) :
    (softIncidenceKernelIm φ hφ_diff hφ_supp).kernel ξ =
      (fourierCutoffKernel φ hφ_diff hφ_supp ξ).im := by
  unfold softIncidenceKernelIm; rfl

/-- If the real physical cutoff `φ` is even (`φ (-x) = φ x`), then its Fourier transform
`fourierCutoffKernel φ` has identically zero imaginary part. -/
theorem fourierCutoffKernel_im_eq_zero_of_even {d : ℕ} (φ : FreqSpace d → ℝ)
    (hφ_diff : ContDiff ℝ (⊤ : ℕ∞) φ) (hφ_supp : HasCompactSupport φ)
    (hφ_even : ∀ x, φ (-x) = φ x) (ξ : FreqSpace d) :
    (fourierCutoffKernel φ hφ_diff hφ_supp ξ).im = 0 := by
  rw [fourierCutoffKernel_apply]
  have hconj : star (𝓕 (fun x ↦ (φ x : ℂ)) ξ) = 𝓕 (fun x ↦ (φ x : ℂ)) ξ := by
    have h1 : star (𝓕 (fun x ↦ (φ x : ℂ)) ξ) =
        ∫ x : FreqSpace d,
          star (Complex.exp (↑(-2 * Real.pi * ⟪x, ξ⟫) * Complex.I) * (φ x : ℂ)) ∂volume := by
      rw [Real.fourier_eq']
      simp_rw [smul_eq_mul, Complex.star_def]
      exact (integral_conj (μ := volume) (f := fun x : FreqSpace d ↦
        Complex.exp (↑(-2 * Real.pi * ⟪x, ξ⟫) * Complex.I) * (φ x : ℂ))).symm
    have h2 : (∫ x : FreqSpace d,
        star (Complex.exp (↑(-2 * Real.pi * ⟪x, ξ⟫) * Complex.I) * (φ x : ℂ)) ∂volume) =
        𝓕⁻ (fun x ↦ (φ x : ℂ)) ξ := by
      rw [Real.fourierInv_eq']
      refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
      dsimp only
      rw [smul_eq_mul, star_mul', Complex.star_def, Complex.conj_ofReal, ← Complex.exp_conj]
      simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, mul_neg]
      congr 2; push_cast; ring
    rw [h1, h2, Real.fourierInv_eq_fourier_comp_neg]
    simp_rw [hφ_even]
  exact Complex.conj_eq_iff_im.mp hconj

/-- If `φ` is real and even, `fourierCutoffKernel φ` equals the real `softIncidenceKernelRe`
embedded into `ℂ`. -/
theorem fourierCutoffKernel_eq_ofReal_softIncidenceKernelRe_of_even {d : ℕ} (φ : FreqSpace d → ℝ)
    (hφ_diff : ContDiff ℝ (⊤ : ℕ∞) φ) (hφ_supp : HasCompactSupport φ)
    (hφ_even : ∀ x, φ (-x) = φ x) (ξ : FreqSpace d) :
    fourierCutoffKernel φ hφ_diff hφ_supp ξ =
      ((softIncidenceKernelRe φ hφ_diff hφ_supp).kernel ξ : ℂ) := by
  rw [softIncidenceKernelRe_kernel_apply]
  exact Complex.ext rfl (fourierCutoffKernel_im_eq_zero_of_even φ hφ_diff hφ_supp hφ_even ξ)

/-- Real-and-imaginary decomposition of `fourierCutoffKernel φ` for an arbitrary smooth compactly
supported physical cutoff `φ ∈ C_c^∞(ℝ^d)` (no symmetry assumption on `φ`):
`\widehat{φ}(ξ) = k_Re(ξ) + i · k_Im(ξ)`. -/
theorem fourierCutoffKernel_eq_re_add_I_mul_im {d : ℕ} (φ : FreqSpace d → ℝ)
    (hφ_diff : ContDiff ℝ (⊤ : ℕ∞) φ) (hφ_supp : HasCompactSupport φ) (ξ : FreqSpace d) :
    fourierCutoffKernel φ hφ_diff hφ_supp ξ =
      ((softIncidenceKernelRe φ hφ_diff hφ_supp).kernel ξ : ℂ) +
        Complex.I * ((softIncidenceKernelIm φ hφ_diff hφ_supp).kernel ξ : ℂ) := by
  rw [softIncidenceKernelRe_kernel_apply, softIncidenceKernelIm_kernel_apply, mul_comm Complex.I]
  exact (Complex.re_add_im (fourierCutoffKernel φ hφ_diff hφ_supp ξ)).symm

/-! ### 2. Frequency-Side Convolution, Localized Bony Operators, and Soft Incidence -/

private lemma continuous_fourierInv {d : ℕ} {f : FreqSpace d → ℂ} (hf : Integrable f volume) :
    Continuous (𝓕⁻ f) := by
  have heq : 𝓕⁻ f =
      VectorFourier.fourierIntegral Real.fourierChar volume (-innerₗ (FreqSpace d)) f := by
    ext x
    rw [Real.fourierInv_eq]
    simp only [VectorFourier.fourierIntegral, LinearMap.neg_apply, innerₗ_apply_apply, neg_neg]
  rw [heq]
  exact VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
    (continuous_fst.inner (𝕜 := ℝ) continuous_snd).neg hf

private lemma fourier_mul_fourierInv_eq_integral {d : ℕ} {h f : FreqSpace d → ℂ}
    (hh : Integrable h volume) (hf : Integrable f volume) (ξ : FreqSpace d) :
    𝓕 (fun x ↦ h x * 𝓕⁻ f x) ξ = ∫ z : FreqSpace d, 𝓕 h (ξ - z) * f z ∂volume := by
  let g : FreqSpace d → ℂ := fun x ↦ (𝐞 (-⟪x, ξ⟫) : ℂ) * h x
  have hg_cont : Continuous fun x : FreqSpace d ↦ (𝐞 (-⟪x, ξ⟫) : ℂ) := by
    simp_rw [Real.fourierChar_apply]; fun_prop
  have hg : Integrable g volume := by
    refine hh.norm.mono' (hg_cont.aestronglyMeasurable.mul hh.1)
      (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only [g]
    rw [norm_mul, Circle.norm_coe, one_mul]
  have hflip : (-innerₗ (FreqSpace d)).flip = -innerₗ (FreqSpace d) :=
    LinearMap.ext₂ fun x y ↦ by simp [real_inner_comm]
  have hswap := VectorFourier.integral_fourierIntegral_smul_eq_flip
    (e := Real.fourierChar) (μ := volume) (ν := volume) (L := -innerₗ (FreqSpace d))
    Real.continuous_fourierChar ((continuous_fst.inner (𝕜 := ℝ) continuous_snd).neg) hf hg
  rw [hflip] at hswap
  have hfInv : ∀ x : FreqSpace d,
      VectorFourier.fourierIntegral Real.fourierChar volume (-innerₗ (FreqSpace d)) f x =
        𝓕⁻ f x := fun x ↦ by
    rw [Real.fourierInv_eq]
    simp only [VectorFourier.fourierIntegral, LinearMap.neg_apply, innerₗ_apply_apply, neg_neg]
  have hLHS : 𝓕 (fun x ↦ h x * 𝓕⁻ f x) ξ =
      ∫ x : FreqSpace d,
        VectorFourier.fourierIntegral Real.fourierChar volume (-innerₗ (FreqSpace d)) f x •
          g x ∂volume := by
    rw [Real.fourier_eq]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only [g]
    rw [hfInv x, Circle.smul_def, smul_eq_mul, smul_eq_mul]; ring
  have hRHS : ∫ z : FreqSpace d,
        f z • VectorFourier.fourierIntegral Real.fourierChar volume (-innerₗ (FreqSpace d)) g z
          ∂volume =
      ∫ z : FreqSpace d, 𝓕 h (ξ - z) * f z ∂volume := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
    dsimp only
    have hinner :
        VectorFourier.fourierIntegral Real.fourierChar volume (-innerₗ (FreqSpace d)) g z =
          𝓕 h (ξ - z) := by
      rw [Real.fourier_eq]
      refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
      dsimp only [g]
      simp only [LinearMap.neg_apply, innerₗ_apply_apply, neg_neg, Circle.smul_def, smul_eq_mul]
      rw [← mul_assoc, ← Circle.coe_mul, ← Real.fourierChar.map_add_eq_mul,
        show ⟪x, z⟫ + -⟪x, ξ⟫ = -⟪x, ξ - z⟫ by rw [inner_sub_right]; ring]
    rw [hinner, smul_eq_mul, mul_comm]
  rw [hLHS, hswap, hRHS]

/-- Fundamental frequency-side convolution identity for a smooth compactly supported physical
cutoff `φ`: `𝓕 (φ · 𝓕⁻ f)(n) = ∫ z, \widehat{φ}(n - z) f(z) dz`. -/
theorem fourier_mul_cutoff_eq_integral_softIncidence {d : ℕ} (φ : FreqSpace d → ℝ)
    (hφ_diff : ContDiff ℝ (⊤ : ℕ∞) φ) (hφ_supp : HasCompactSupport φ)
    {f : FreqSpace d → ℂ} (hf : Integrable f volume) (n : FreqSpace d) :
    𝓕 (fun x ↦ (φ x : ℂ) * 𝓕⁻ f x) n =
      ∫ z : FreqSpace d, fourierCutoffKernel φ hφ_diff hφ_supp (n - z) * f z ∂volume := by
  have hφ_int : Integrable (fun x ↦ (φ x : ℂ)) volume := by
    simpa only [coe_cutoffSchwartz] using (cutoffSchwartz φ hφ_diff hφ_supp).integrable
  simpa [fourierCutoffKernel_apply] using fourier_mul_fourierInv_eq_integral hφ_int hf n

/-- Three-leg physical-localization soft-incidence identity (`\eqref{eq:pc-operator-formal}`--
`\eqref{eq:pc-equals-B}`): multiplying three physical inverse-Fourier profiles `𝓕⁻ f_q`,
`𝓕⁻ g_1`, `𝓕⁻ g_2` by `φ` yields the three-fold frequency integral against `k(n - q - ℓ - η)`. -/
theorem localized_threeLeg_fourier_eq_softIncidence {d : ℕ} (φ : FreqSpace d → ℝ)
    (hφ_diff : ContDiff ℝ (⊤ : ℕ∞) φ) (hφ_supp : HasCompactSupport φ)
    {f_q g_1 g_2 : FreqSpace d → ℂ}
    (hf_q : Integrable f_q volume) (hg_1 : Integrable g_1 volume) (hg_2 : Integrable g_2 volume)
    (n : FreqSpace d) :
    𝓕 (fun x ↦ (φ x : ℂ) * 𝓕⁻ f_q x * 𝓕⁻ g_1 x * 𝓕⁻ g_2 x) n =
      ∫ q : FreqSpace d, ∫ ℓ : FreqSpace d, ∫ η : FreqSpace d,
        fourierCutoffKernel φ hφ_diff hφ_supp (n - q - ℓ - η) *
          (f_q q * g_1 ℓ * g_2 η) ∂volume ∂volume ∂volume := by
  have hv1 : Continuous (𝓕⁻ g_1) := continuous_fourierInv hg_1
  have hv2 : Continuous (𝓕⁻ g_2) := continuous_fourierInv hg_2
  have hφc : Continuous fun x ↦ (φ x : ℂ) := Complex.continuous_ofReal.comp hφ_diff.continuous
  have hφs : HasCompactSupport fun x ↦ (φ x : ℂ) := hφ_supp.comp_left Complex.ofReal_zero
  have h12_int : Integrable (fun x ↦ (φ x : ℂ) * 𝓕⁻ g_1 x * 𝓕⁻ g_2 x) volume :=
    ((hφc.mul hv1).mul hv2).integrable_of_hasCompactSupport (hφs.mul_right.mul_right)
  have h2_int : Integrable (fun x ↦ (φ x : ℂ) * 𝓕⁻ g_2 x) volume :=
    (hφc.mul hv2).integrable_of_hasCompactSupport hφs.mul_right
  have hrew1 : (fun x ↦ (φ x : ℂ) * 𝓕⁻ f_q x * 𝓕⁻ g_1 x * 𝓕⁻ g_2 x) =
      fun x ↦ ((φ x : ℂ) * 𝓕⁻ g_1 x * 𝓕⁻ g_2 x) * 𝓕⁻ f_q x := by ext x; ring
  rw [hrew1, fourier_mul_fourierInv_eq_integral h12_int hf_q n]
  refine integral_congr_ae (Filter.Eventually.of_forall fun q ↦ ?_)
  dsimp only
  have hrew2 : (fun x ↦ (φ x : ℂ) * 𝓕⁻ g_1 x * 𝓕⁻ g_2 x) =
      fun x ↦ ((φ x : ℂ) * 𝓕⁻ g_2 x) * 𝓕⁻ g_1 x := by ext x; ring
  rw [hrew2, fourier_mul_fourierInv_eq_integral h2_int hg_1 (n - q), ← integral_mul_const]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ℓ ↦ ?_)
  dsimp only
  rw [fourier_mul_cutoff_eq_integral_softIncidence φ hφ_diff hφ_supp hg_2 (n - q - ℓ),
    ← integral_mul_const, ← integral_mul_const]
  refine integral_congr_ae (Filter.Eventually.of_forall fun η ↦ ?_)
  dsimp only; ring

/-- Inhomogeneous Littlewood--Paley block `Δ_j` on Schwartz functions, realizing
`TemperedDistribution.littlewoodPaleyBlock ℂ ψ j` inside `𝓢(ℝ^d, ℂ)`. -/
def lpBlockSchwartz {d : ℕ} (ψ : ContDiffBump (0 : FreqSpace d)) (j : ℕ) :
    𝓢(FreqSpace d, ℂ) →L[ℂ] 𝓢(FreqSpace d, ℂ) :=
  SchwartzMap.fourierMultiplierCLM ℂ (fun ξ ↦ (ψ.inhomogeneousLittlewoodPaley j ξ : ℂ))

/-- Definitional expansion of `lpBlockSchwartz`. -/
lemma lpBlockSchwartz_def {d : ℕ} (ψ : ContDiffBump (0 : FreqSpace d)) (j : ℕ) :
    lpBlockSchwartz ψ j =
      SchwartzMap.fourierMultiplierCLM ℂ (fun ξ ↦ (ψ.inhomogeneousLittlewoodPaley j ξ : ℂ)) := by
  unfold lpBlockSchwartz; rfl

/-- Compatibility of `lpBlockSchwartz` with `TemperedDistribution.littlewoodPaleyBlock`. -/
theorem coe_lpBlockSchwartz_eq_littlewoodPaleyBlock {d : ℕ}
    (ψ : ContDiffBump (0 : FreqSpace d)) (j : ℕ) (f : 𝓢(FreqSpace d, ℂ)) :
    (lpBlockSchwartz ψ j f : 𝓢'(FreqSpace d, ℂ)) =
      TemperedDistribution.littlewoodPaleyBlock ℂ ψ j (f : 𝓢'(FreqSpace d, ℂ)) := by
  rw [lpBlockSchwartz_def]
  exact (TemperedDistribution.littlewoodPaleyBlock_toTemperedDistributionCLM_eq ψ j f).symm

/-- Fourier-side evaluation of `lpBlockSchwartz ψ j f`. -/
@[simp, grind =]
theorem fourier_lpBlockSchwartz_apply {d : ℕ} (ψ : ContDiffBump (0 : FreqSpace d))
    (j : ℕ) (f : 𝓢(FreqSpace d, ℂ)) (ξ : FreqSpace d) :
    𝓕 (lpBlockSchwartz ψ j f : FreqSpace d → ℂ) ξ =
      (ψ.inhomogeneousLittlewoodPaley j ξ : ℂ) * 𝓕 (f : FreqSpace d → ℂ) ξ := by
  have htg : (fun η ↦ (ψ.inhomogeneousLittlewoodPaley j η : ℂ)).HasTemperateGrowth :=
    ψ.hasTemperateGrowth_ofReal_inhomogeneousLittlewoodPaley j
  rw [lpBlockSchwartz_def, ← SchwartzMap.fourier_coe, SchwartzMap.fourierMultiplierCLM_apply,
    FourierTransform.fourier_fourierInv_eq, SchwartzMap.smulLeftCLM_apply_apply htg,
    smul_eq_mul, SchwartzMap.fourier_coe]

/-- Low-pass Littlewood--Paley partial sum `S_m f = ∑_{j < m} Δ_j f` on Schwartz functions. -/
def lpLowPassSchwartz {d : ℕ} (ψ : ContDiffBump (0 : FreqSpace d)) (m : ℕ) :
    𝓢(FreqSpace d, ℂ) →L[ℂ] 𝓢(FreqSpace d, ℂ) :=
  ∑ j ∈ Finset.range m, lpBlockSchwartz ψ j

/-- Evaluation of `lpLowPassSchwartz`. -/
@[simp, grind =]
lemma lpLowPassSchwartz_apply {d : ℕ} (ψ : ContDiffBump (0 : FreqSpace d)) (m : ℕ)
    (f : 𝓢(FreqSpace d, ℂ)) :
    lpLowPassSchwartz ψ m f = ∑ j ∈ Finset.range m, lpBlockSchwartz ψ j f := by
  unfold lpLowPassSchwartz; simp

/-- Truncated Bony low--high paraproduct `f ≺ g` up to dyadic level `N` with separation `gap`. -/
def bonyParaproduct {d : ℕ} (ψ : ContDiffBump (0 : FreqSpace d)) (gap N : ℕ)
    (f g : 𝓢(FreqSpace d, ℂ)) : 𝓢(FreqSpace d, ℂ) :=
  ∑ k ∈ Finset.range N,
    if gap ≤ k then
      SchwartzMap.pairing (ContinuousLinearMap.mul ℂ ℂ)
        (lpLowPassSchwartz ψ (k + 1 - gap) f) (lpBlockSchwartz ψ k g)
    else 0

/-- Definitional expansion of `bonyParaproduct`. -/
lemma bonyParaproduct_def {d : ℕ} (ψ : ContDiffBump (0 : FreqSpace d)) (gap N : ℕ)
    (f g : 𝓢(FreqSpace d, ℂ)) :
    bonyParaproduct ψ gap N f g =
      ∑ k ∈ Finset.range N,
        if gap ≤ k then
          SchwartzMap.pairing (ContinuousLinearMap.mul ℂ ℂ)
            (lpLowPassSchwartz ψ (k + 1 - gap) f) (lpBlockSchwartz ψ k g)
        else 0 := by
  unfold bonyParaproduct; rfl

/-- Pointwise evaluation of `bonyParaproduct`. -/
@[simp, grind =]
lemma bonyParaproduct_apply {d : ℕ} (ψ : ContDiffBump (0 : FreqSpace d)) (gap N : ℕ)
    (f g : 𝓢(FreqSpace d, ℂ)) (x : FreqSpace d) :
    bonyParaproduct ψ gap N f g x =
      ∑ k ∈ Finset.range N,
        if gap ≤ k then
          lpLowPassSchwartz ψ (k + 1 - gap) f x * lpBlockSchwartz ψ k g x
        else 0 := by
  rw [bonyParaproduct_def, sum_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  split_ifs <;> simp [← Finset.sum_mul]

/-- Truncated Bony resonant product `f ∘ g` up to dyadic level `N` with diagonal bandwidth
`gap` (`|j - k| < gap`). -/
def bonyResonant {d : ℕ} (ψ : ContDiffBump (0 : FreqSpace d)) (gap N : ℕ)
    (f g : 𝓢(FreqSpace d, ℂ)) : 𝓢(FreqSpace d, ℂ) :=
  ∑ j ∈ Finset.range N, ∑ k ∈ Finset.range N,
    if Int.natAbs ((j : ℤ) - k) < gap then
      SchwartzMap.pairing (ContinuousLinearMap.mul ℂ ℂ)
        (lpBlockSchwartz ψ j f) (lpBlockSchwartz ψ k g)
    else 0

/-- Definitional expansion of `bonyResonant`. -/
lemma bonyResonant_def {d : ℕ} (ψ : ContDiffBump (0 : FreqSpace d)) (gap N : ℕ)
    (f g : 𝓢(FreqSpace d, ℂ)) :
    bonyResonant ψ gap N f g =
      ∑ j ∈ Finset.range N, ∑ k ∈ Finset.range N,
        if Int.natAbs ((j : ℤ) - k) < gap then
          SchwartzMap.pairing (ContinuousLinearMap.mul ℂ ℂ)
            (lpBlockSchwartz ψ j f) (lpBlockSchwartz ψ k g)
        else 0 := by
  unfold bonyResonant; rfl

/-- Pointwise evaluation of `bonyResonant`. -/
@[simp, grind =]
lemma bonyResonant_apply {d : ℕ} (ψ : ContDiffBump (0 : FreqSpace d)) (gap N : ℕ)
    (f g : 𝓢(FreqSpace d, ℂ)) (x : FreqSpace d) :
    bonyResonant ψ gap N f g x =
      ∑ j ∈ Finset.range N, ∑ k ∈ Finset.range N,
        if Int.natAbs ((j : ℤ) - k) < gap then
          lpBlockSchwartz ψ j f x * lpBlockSchwartz ψ k g x
        else 0 := by
  rw [bonyResonant_def, sum_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [sum_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  split_ifs <;> simp

/-- Physical-space localization operator `u ↦ φ · u` on `𝓢(ℝ^d, ℂ)`. -/
def localizedOp {d : ℕ} (φ : FreqSpace d → ℝ)
    (hφ_diff : ContDiff ℝ (⊤ : ℕ∞) φ) (hφ_supp : HasCompactSupport φ) :
    𝓢(FreqSpace d, ℂ) →L[ℂ] 𝓢(FreqSpace d, ℂ) :=
  SchwartzMap.pairing (ContinuousLinearMap.mul ℂ ℂ) (cutoffSchwartz φ hφ_diff hφ_supp)

/-- Definitional expansion of `localizedOp`. -/
lemma localizedOp_def {d : ℕ} (φ : FreqSpace d → ℝ)
    (hφ_diff : ContDiff ℝ (⊤ : ℕ∞) φ) (hφ_supp : HasCompactSupport φ) :
    localizedOp φ hφ_diff hφ_supp =
      SchwartzMap.pairing (ContinuousLinearMap.mul ℂ ℂ) (cutoffSchwartz φ hφ_diff hφ_supp) := by
  unfold localizedOp; rfl

/-- Pointwise evaluation of `localizedOp`. -/
@[simp, grind =]
lemma localizedOp_apply {d : ℕ} (φ : FreqSpace d → ℝ)
    (hφ_diff : ContDiff ℝ (⊤ : ℕ∞) φ) (hφ_supp : HasCompactSupport φ)
    (f : 𝓢(FreqSpace d, ℂ)) (x : FreqSpace d) :
    localizedOp φ hφ_diff hφ_supp f x = (φ x : ℂ) * f x := by
  rw [localizedOp_def, SchwartzMap.pairing_apply_apply, ContinuousLinearMap.mul_apply',
    cutoffSchwartz_apply]

/-- Physical-space localization operator `u ↦ φ · u` on tempered distributions `𝓢'(ℝ^d, ℂ)`. -/
def localizedDistOp {d : ℕ} (φ : FreqSpace d → ℝ)
    (hφ_diff : ContDiff ℝ (⊤ : ℕ∞) φ) (hφ_supp : HasCompactSupport φ) :
    𝓢'(FreqSpace d, ℂ) →L[ℂ] 𝓢'(FreqSpace d, ℂ) :=
  TemperedDistribution.smulLeftCLM ℂ ⇑(cutoffSchwartz φ hφ_diff hφ_supp)

/-- Definitional expansion of `localizedDistOp`. -/
lemma localizedDistOp_def {d : ℕ} (φ : FreqSpace d → ℝ)
    (hφ_diff : ContDiff ℝ (⊤ : ℕ∞) φ) (hφ_supp : HasCompactSupport φ) :
    localizedDistOp φ hφ_diff hφ_supp =
      TemperedDistribution.smulLeftCLM ℂ ⇑(cutoffSchwartz φ hφ_diff hφ_supp) := by
  unfold localizedDistOp; rfl

/-- `localizedDistOp` extends `localizedOp` from `𝓢(ℝ^d, ℂ)` to `𝓢'(ℝ^d, ℂ)`. -/
theorem coe_localizedOp_eq_localizedDistOp {d : ℕ} (φ : FreqSpace d → ℝ)
    (hφ_diff : ContDiff ℝ (⊤ : ℕ∞) φ) (hφ_supp : HasCompactSupport φ)
    (f : 𝓢(FreqSpace d, ℂ)) :
    (localizedOp φ hφ_diff hφ_supp f : 𝓢'(FreqSpace d, ℂ)) =
      localizedDistOp φ hφ_diff hφ_supp (f : 𝓢'(FreqSpace d, ℂ)) := by
  ext ψ
  have htg := (cutoffSchwartz φ hφ_diff hφ_supp).hasTemperateGrowth
  simp only [SchwartzMap.coe_apply, localizedOp_apply, localizedDistOp_def,
    TemperedDistribution.smulLeftCLM_apply_apply, SchwartzMap.smulLeftCLM_apply_apply htg,
    smul_eq_mul, cutoffSchwartz_apply]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_); ring

/-- Physically localized Bony paraproduct `f ≺_{loc} g := φ · (f ≺ g)` (`zgq123456.tex:1264`). -/
def localizedBonyParaproduct {d : ℕ} (ψ : ContDiffBump (0 : FreqSpace d)) (gap N : ℕ)
    (φ : FreqSpace d → ℝ) (hφ_diff : ContDiff ℝ (⊤ : ℕ∞) φ) (hφ_supp : HasCompactSupport φ)
    (f g : 𝓢(FreqSpace d, ℂ)) : 𝓢(FreqSpace d, ℂ) :=
  localizedOp φ hφ_diff hφ_supp (bonyParaproduct ψ gap N f g)

/-- Pointwise evaluation of `localizedBonyParaproduct`. -/
@[simp, grind =]
lemma localizedBonyParaproduct_apply {d : ℕ} (ψ : ContDiffBump (0 : FreqSpace d)) (gap N : ℕ)
    (φ : FreqSpace d → ℝ) (hφ_diff : ContDiff ℝ (⊤ : ℕ∞) φ) (hφ_supp : HasCompactSupport φ)
    (f g : 𝓢(FreqSpace d, ℂ)) (x : FreqSpace d) :
    localizedBonyParaproduct ψ gap N φ hφ_diff hφ_supp f g x =
      (φ x : ℂ) * bonyParaproduct ψ gap N f g x := by
  unfold localizedBonyParaproduct; rw [localizedOp_apply]

/-- Physically localized Bony resonant product `f ∘_{loc} g := φ · (f ∘ g)`
(`zgq123456.tex:1265`). -/
def localizedBonyResonant {d : ℕ} (ψ : ContDiffBump (0 : FreqSpace d)) (gap N : ℕ)
    (φ : FreqSpace d → ℝ) (hφ_diff : ContDiff ℝ (⊤ : ℕ∞) φ) (hφ_supp : HasCompactSupport φ)
    (f g : 𝓢(FreqSpace d, ℂ)) : 𝓢(FreqSpace d, ℂ) :=
  localizedOp φ hφ_diff hφ_supp (bonyResonant ψ gap N f g)

/-- Pointwise evaluation of `localizedBonyResonant`. -/
@[simp, grind =]
lemma localizedBonyResonant_apply {d : ℕ} (ψ : ContDiffBump (0 : FreqSpace d)) (gap N : ℕ)
    (φ : FreqSpace d → ℝ) (hφ_diff : ContDiff ℝ (⊤ : ℕ∞) φ) (hφ_supp : HasCompactSupport φ)
    (f g : 𝓢(FreqSpace d, ℂ)) (x : FreqSpace d) :
    localizedBonyResonant ψ gap N φ hφ_diff hφ_supp f g x =
      (φ x : ℂ) * bonyResonant ψ gap N f g x := by
  unfold localizedBonyResonant; rw [localizedOp_apply]

private lemma sum_lowHigh_eq (gap N : ℕ) (a b : ℕ → ℂ) :
    (∑ k ∈ Finset.range N,
      if gap ≤ k then (∑ j ∈ Finset.range (k + 1 - gap), a j) * b k else 0) =
      ∑ j ∈ Finset.range N, ∑ k ∈ Finset.range N,
        if gap ≤ k ∧ j < k + 1 - gap then a j * b k else 0 := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkN : k < N := Finset.mem_range.mp hk
  split_ifs with hgk
  · rw [Finset.sum_mul, ← Finset.sum_subset (Finset.range_mono (by omega : k + 1 - gap ≤ N))]
    · refine Finset.sum_congr rfl fun j hj ↦ ?_
      simp [hgk, Finset.mem_range.mp hj]
    · intro j _ hj
      simp [Finset.mem_range.not.mp hj]
  · simp [hgk]

/-- Bony dyadic decomposition of the truncated low-pass Schwartz product
`(S_N f) · (S_N g) = (f ≺ g) + (g ≺ f) + (f ∘ g)` for any `1 ≤ gap`. -/
theorem lpLowPassSchwartz_mul_eq_bony {d : ℕ} (ψ : ContDiffBump (0 : FreqSpace d))
    {gap : ℕ} (hgap : 1 ≤ gap) (N : ℕ) (f g : 𝓢(FreqSpace d, ℂ)) :
    SchwartzMap.pairing (ContinuousLinearMap.mul ℂ ℂ)
        (lpLowPassSchwartz ψ N f) (lpLowPassSchwartz ψ N g) =
      bonyParaproduct ψ gap N f g + bonyParaproduct ψ gap N g f + bonyResonant ψ gap N f g := by
  ext x
  simp only [SchwartzMap.pairing_apply_apply, ContinuousLinearMap.mul_apply',
    lpLowPassSchwartz_apply, sum_apply, add_apply, bonyParaproduct_apply, bonyResonant_apply]
  have h1 := sum_lowHigh_eq gap N
    (fun j ↦ lpBlockSchwartz ψ j f x) (fun k ↦ lpBlockSchwartz ψ k g x)
  have h2 := sum_lowHigh_eq gap N
    (fun k ↦ lpBlockSchwartz ψ k g x) (fun j ↦ lpBlockSchwartz ψ j f x)
  rw [Finset.sum_comm] at h2
  rw [Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  rw [h1, h2]
  simp_rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  by_cases hA : gap ≤ k ∧ j < k + 1 - gap <;> by_cases hB : gap ≤ j ∧ k < j + 1 - gap <;>
    by_cases hC : Int.natAbs ((j : ℤ) - k) < gap <;>
    first | omega | simp [hA, hB, hC, mul_comm]

private lemma integrable_lpBlock_fourier {d : ℕ} (ψ : ContDiffBump (0 : FreqSpace d))
    (j : ℕ) (f : 𝓢(FreqSpace d, ℂ)) :
    Integrable (fun ξ ↦ (ψ.inhomogeneousLittlewoodPaley j ξ : ℂ) * 𝓕 (f : FreqSpace d → ℂ) ξ)
      volume := by
  refine ((SchwartzMap.fourierTransformCLM ℂ (lpBlockSchwartz ψ j f)).integrable
    (μ := volume)).congr (Filter.Eventually.of_forall fun ξ ↦ ?_)
  rw [SchwartzMap.fourierTransformCLM_apply, SchwartzMap.fourier_coe, fourier_lpBlockSchwartz_apply]

private lemma lpBlockSchwartz_eq_fourierInv {d : ℕ} (ψ : ContDiffBump (0 : FreqSpace d))
    (j : ℕ) (f : 𝓢(FreqSpace d, ℂ)) :
    (lpBlockSchwartz ψ j f : FreqSpace d → ℂ) =
      𝓕⁻ (fun ξ ↦ (ψ.inhomogeneousLittlewoodPaley j ξ : ℂ) * 𝓕 (f : FreqSpace d → ℂ) ξ) := by
  have hF : 𝓕 (lpBlockSchwartz ψ j f : FreqSpace d → ℂ) =
      fun ξ ↦ (ψ.inhomogeneousLittlewoodPaley j ξ : ℂ) * 𝓕 (f : FreqSpace d → ℂ) ξ :=
    funext (fourier_lpBlockSchwartz_apply ψ j f)
  have hint : Integrable (𝓕 (lpBlockSchwartz ψ j f : FreqSpace d → ℂ)) volume := by
    rw [hF]; exact integrable_lpBlock_fourier ψ j f
  rw [← hF]
  exact ((lpBlockSchwartz ψ j f).continuous.fourierInv_fourier_eq
    ((lpBlockSchwartz ψ j f).integrable (μ := volume)) hint).symm

/-- Block-level soft-incidence representation for Littlewood--Paley Schwartz blocks:
the output block `Δ_M [ φ · (Δ_Q w · Δ_N u_1 · Δ_N u_2) ]` has Fourier transform given by
the three-fold frequency integral against `k(n - q - ℓ - η)` (`\eqref{eq:pc-equals-B}`). -/
theorem localized_lpBlock_threeLeg_fourier_eq_softIncidence {d : ℕ}
    (ψ : ContDiffBump (0 : FreqSpace d))
    (φ : FreqSpace d → ℝ) (hφ_diff : ContDiff ℝ (⊤ : ℕ∞) φ) (hφ_supp : HasCompactSupport φ)
    (jN jQ jM : ℕ) (w u_1 u_2 : 𝓢(FreqSpace d, ℂ)) (n : FreqSpace d) :
    𝓕 (lpBlockSchwartz ψ jM
        (localizedOp φ hφ_diff hφ_supp
          (SchwartzMap.pairing (ContinuousLinearMap.mul ℂ ℂ)
            (SchwartzMap.pairing (ContinuousLinearMap.mul ℂ ℂ)
              (lpBlockSchwartz ψ jQ w) (lpBlockSchwartz ψ jN u_1))
            (lpBlockSchwartz ψ jN u_2))) : FreqSpace d → ℂ) n =
      ∫ q : FreqSpace d, ∫ ℓ : FreqSpace d, ∫ η : FreqSpace d,
        ((ψ.inhomogeneousLittlewoodPaley jM n : ℂ) *
          (ψ.inhomogeneousLittlewoodPaley jQ q : ℂ) *
          (ψ.inhomogeneousLittlewoodPaley jN ℓ : ℂ) *
          (ψ.inhomogeneousLittlewoodPaley jN η : ℂ) *
          fourierCutoffKernel φ hφ_diff hφ_supp (n - q - ℓ - η)) *
          (𝓕 (w : FreqSpace d → ℂ) q * 𝓕 (u_1 : FreqSpace d → ℂ) ℓ *
            𝓕 (u_2 : FreqSpace d → ℂ) η) ∂volume ∂volume ∂volume := by
  rw [fourier_lpBlockSchwartz_apply]
  have hfun : (⇑(localizedOp φ hφ_diff hφ_supp
      (SchwartzMap.pairing (ContinuousLinearMap.mul ℂ ℂ)
        (SchwartzMap.pairing (ContinuousLinearMap.mul ℂ ℂ)
          (lpBlockSchwartz ψ jQ w) (lpBlockSchwartz ψ jN u_1))
        (lpBlockSchwartz ψ jN u_2)))) =
      fun x ↦ (φ x : ℂ) *
        𝓕⁻ (fun q ↦ (ψ.inhomogeneousLittlewoodPaley jQ q : ℂ) * 𝓕 (w : FreqSpace d → ℂ) q) x *
        𝓕⁻ (fun ℓ ↦ (ψ.inhomogeneousLittlewoodPaley jN ℓ : ℂ) *
          𝓕 (u_1 : FreqSpace d → ℂ) ℓ) x *
        𝓕⁻ (fun η ↦ (ψ.inhomogeneousLittlewoodPaley jN η : ℂ) *
          𝓕 (u_2 : FreqSpace d → ℂ) η) x := by
    ext x
    simp only [localizedOp_apply, SchwartzMap.pairing_apply_apply, ContinuousLinearMap.mul_apply']
    rw [lpBlockSchwartz_eq_fourierInv ψ jQ w, lpBlockSchwartz_eq_fourierInv ψ jN u_1,
      lpBlockSchwartz_eq_fourierInv ψ jN u_2]; ring
  rw [hfun, localized_threeLeg_fourier_eq_softIncidence φ hφ_diff hφ_supp
    (integrable_lpBlock_fourier ψ jQ w) (integrable_lpBlock_fourier ψ jN u_1)
    (integrable_lpBlock_fourier ψ jN u_2) n, ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun q ↦ ?_); dsimp only
  rw [← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ℓ ↦ ?_); dsimp only
  rw [← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun η ↦ ?_); dsimp only; ring

private lemma integrable_ofReal_mul_bounded {d : ℕ} {g : FreqSpace d → ℝ} {f : FreqSpace d → ℂ}
    {C : ℝ} (hg : Continuous g) (hbd : ∀ x, |g x| ≤ C) (hf : Integrable f volume) :
    Integrable (fun x ↦ (g x : ℂ) * f x) volume :=
  (hf.norm.const_mul C).mono' ((Complex.continuous_ofReal.comp hg).aestronglyMeasurable.mul hf.1)
    (Filter.Eventually.of_forall fun x ↦ by
      simpa [norm_mul, Complex.norm_real, Real.norm_eq_abs] using
        mul_le_mul_of_nonneg_right (hbd x) (norm_nonneg _))

/-- Exact `baseKernel` block representation for a localized cutoff three-leg block with even
physical cutoff `φ` (`\eqref{eq:pc-equals-B}`). -/
theorem localized_cutoffBlock_fourier_eq_baseKernel {d : ℕ}
    (kDet : ℕ → ℝ) (cs : CutoffSystem d) (gm : GalerkinMultipliers d)
    (φ : FreqSpace d → ℝ) (hφ_diff : ContDiff ℝ (⊤ : ℕ∞) φ) (hφ_supp : HasCompactSupport φ)
    (hφ_even : ∀ x, φ (-x) = φ x)
    (Λ : GalerkinCutoff) (jN jQ jM : ℕ) (u : ℝ × ℝ)
    {f_q g_1 g_2 : FreqSpace d → ℂ}
    (hf_q : Integrable f_q volume) (hg_1 : Integrable g_1 volume) (hg_2 : Integrable g_2 volume)
    (n : FreqSpace d) :
    (kDet jN : ℂ) * (chiOutScale cs jM n : ℂ) *
        𝓕 (fun x ↦ (φ x : ℂ) *
          𝓕⁻ (fun q ↦ (chiInScale cs jQ q : ℂ) * f_q q) x *
          𝓕⁻ (fun ℓ ↦ (rhoGalerkin1 cs gm Λ jN ℓ : ℂ) * g_1 ℓ) x *
          𝓕⁻ (fun η ↦ (rhoGalerkin2 cs gm Λ jN η : ℂ) * g_2 η) x) n =
      ∫ q : FreqSpace d, ∫ ℓ : FreqSpace d, ∫ η : FreqSpace d,
        (baseKernel kDet cs gm (softIncidenceKernelRe φ hφ_diff hφ_supp)
          (fun _ _ _ _ _ _ ↦ 1) Λ jN jQ jM u (ℓ, η, q, n) : ℂ) *
          (f_q q * g_1 ℓ * g_2 η) ∂volume ∂volume ∂volume := by
  have hchiQ_int : Integrable (fun q ↦ (chiInScale cs jQ q : ℂ) * f_q q) volume := by
    refine integrable_ofReal_mul_bounded (C := 3) ?_ (fun q ↦ ?_) hf_q
    · rw [show chiInScale cs jQ = fun q ↦ cs.chiIn ((dyadicScale jQ)⁻¹ • q) from
        funext (chiInScale_apply cs jQ)]
      exact cs.smooth_chiIn.continuous.comp (continuous_const_smul _)
    · have := cs.linfty_bound 0 ((dyadicScale jQ)⁻¹ • q) 0
      rw [chiInScale_apply]; linarith [abs_nonneg (cs.rho 0), abs_nonneg (cs.chiOut 0)]
  have hrho1_int : Integrable (fun ℓ ↦ (rhoGalerkin1 cs gm Λ jN ℓ : ℂ) * g_1 ℓ) volume := by
    refine integrable_ofReal_mul_bounded (C := 3) ?_ (fun ℓ ↦ ?_) hg_1
    · rw [show rhoGalerkin1 cs gm Λ jN =
          fun ℓ ↦ cs.rho ((dyadicScale jN)⁻¹ • ℓ) * gm.mult1 Λ ℓ from
        funext fun ℓ ↦ by rw [rhoGalerkin1_apply, rhoScale_apply]]
      exact (cs.smooth_rho.continuous.comp (continuous_const_smul _)).mul (gm.smooth1 Λ).continuous
    · have := cs.linfty_bound ((dyadicScale jN)⁻¹ • ℓ) 0 0
      have h1 : |cs.rho ((dyadicScale jN)⁻¹ • ℓ)| ≤ 3 := by
        linarith [abs_nonneg (cs.chiIn 0), abs_nonneg (cs.chiOut 0)]
      rw [rhoGalerkin1_apply, rhoScale_apply, abs_mul]
      exact (mul_le_mul h1 (gm.abs_le_one1 Λ ℓ) (abs_nonneg _) (by norm_num)).trans (by norm_num)
  have hrho2_int : Integrable (fun η ↦ (rhoGalerkin2 cs gm Λ jN η : ℂ) * g_2 η) volume := by
    refine integrable_ofReal_mul_bounded (C := 3) ?_ (fun η ↦ ?_) hg_2
    · rw [show rhoGalerkin2 cs gm Λ jN =
          fun η ↦ cs.rho ((dyadicScale jN)⁻¹ • η) * gm.mult2 Λ η from
        funext fun η ↦ by rw [rhoGalerkin2_apply, rhoScale_apply]]
      exact (cs.smooth_rho.continuous.comp (continuous_const_smul _)).mul (gm.smooth2 Λ).continuous
    · have := cs.linfty_bound ((dyadicScale jN)⁻¹ • η) 0 0
      have h1 : |cs.rho ((dyadicScale jN)⁻¹ • η)| ≤ 3 := by
        linarith [abs_nonneg (cs.chiIn 0), abs_nonneg (cs.chiOut 0)]
      rw [rhoGalerkin2_apply, rhoScale_apply, abs_mul]
      exact (mul_le_mul h1 (gm.abs_le_one2 Λ η) (abs_nonneg _) (by norm_num)).trans (by norm_num)
  rw [localized_threeLeg_fourier_eq_softIncidence φ hφ_diff hφ_supp hchiQ_int hrho1_int hrho2_int n,
    ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun q ↦ ?_); dsimp only
  rw [← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ℓ ↦ ?_); dsimp only
  rw [← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun η ↦ ?_); dsimp only
  rw [fourierCutoffKernel_eq_ofReal_softIncidenceKernelRe_of_even φ hφ_diff hφ_supp hφ_even,
    baseKernel_apply]
  push_cast; ring

private lemma measurePreserving_shear_sub_snd {d : ℕ} :
    MeasurePreserving (fun p : FreqSpace d × FreqSpace d ↦ (p.2, p.1 - p.2))
      (volume.prod volume) (volume.prod volume) := by
  have hm : Measurable (fun p : FreqSpace d × FreqSpace d ↦ (p.2, p.1 - p.2)) :=
    measurable_snd.prodMk (measurable_fst.sub measurable_snd)
  refine ⟨hm, ?_⟩
  refine Measure.ext_of_lintegral _ fun g hg ↦ ?_
  rw [lintegral_map hg hm,
    lintegral_prod (fun p : FreqSpace d × FreqSpace d ↦ g (p.2, p.1 - p.2))
      (hg.comp hm).aemeasurable,
    lintegral_lintegral_swap (f := fun x y ↦ g (y, x - y)) (hg.comp hm).aemeasurable,
    lintegral_prod g hg.aemeasurable]
  refine lintegral_congr fun q ↦ ?_
  simpa using lintegral_sub_right_eq_self (fun ξ ↦ g (q, ξ)) q

/-- General three-leg Volterra soft-incidence identity (`\eqref{eq:pc-operator-formal}`--
`\eqref{eq:pc-equals-B}`) for an arbitrary smooth compactly supported physical cutoff
`φ ∈ C_c^∞(ℝ^d)` (no evenness assumption) and an arbitrary bounded continuous Fourier multiplier
`m_I : ℝ^d → ℝ` representing `I_λ(t, s)` acting on `Δ_Q w · Ψ^1_{Λ,N}`. -/
theorem localized_volterraThreeLeg_fourier_eq_softIncidence {d : ℕ} (φ : FreqSpace d → ℝ)
    (hφ_diff : ContDiff ℝ (⊤ : ℕ∞) φ) (hφ_supp : HasCompactSupport φ)
    {m_I : FreqSpace d → ℝ} {C_I : ℝ} (hm_cont : Continuous m_I) (hm_bd : ∀ ξ, |m_I ξ| ≤ C_I)
    {f_q g_1 g_2 : FreqSpace d → ℂ}
    (hf_q : Integrable f_q volume) (hg_1 : Integrable g_1 volume) (hg_2 : Integrable g_2 volume)
    (n : FreqSpace d) :
    𝓕 (fun x ↦ (φ x : ℂ) *
        𝓕⁻ (fun ξ ↦ (m_I ξ : ℂ) * ∫ q : FreqSpace d, f_q q * g_1 (ξ - q) ∂volume) x *
        𝓕⁻ g_2 x) n =
      ∫ q : FreqSpace d, ∫ ℓ : FreqSpace d, ∫ η : FreqSpace d,
        (m_I (q + ℓ) : ℂ) * fourierCutoffKernel φ hφ_diff hφ_supp (n - q - ℓ - η) *
          (f_q q * g_1 ℓ * g_2 η) ∂volume ∂volume ∂volume := by
  have hconv_eq : (fun ξ : FreqSpace d ↦ ∫ q : FreqSpace d, f_q q * g_1 (ξ - q) ∂volume) =
      MeasureTheory.convolution f_q g_1 (ContinuousLinearMap.mul ℂ ℂ) volume := by
    ext ξ; simp [MeasureTheory.convolution_def]
  have hconv_int : Integrable (fun ξ : FreqSpace d ↦ ∫ q : FreqSpace d,
      f_q q * g_1 (ξ - q) ∂volume) volume := by
    rw [hconv_eq]
    exact hf_q.integrable_convolution (ContinuousLinearMap.mul ℂ ℂ) hg_1
  have hh_int : Integrable (fun ξ : FreqSpace d ↦
      (m_I ξ : ℂ) * ∫ q : FreqSpace d, f_q q * g_1 (ξ - q) ∂volume) volume :=
    integrable_ofReal_mul_bounded hm_cont hm_bd hconv_int
  have hv2 : Continuous (𝓕⁻ g_2) := continuous_fourierInv hg_2
  have hφc : Continuous fun x ↦ (φ x : ℂ) := Complex.continuous_ofReal.comp hφ_diff.continuous
  have hφs : HasCompactSupport fun x ↦ (φ x : ℂ) := hφ_supp.comp_left Complex.ofReal_zero
  let h2 : FreqSpace d → ℂ := fun x ↦ (φ x : ℂ) * 𝓕⁻ g_2 x
  have hh2_int : Integrable h2 volume := (hφc.mul hv2).integrable_of_hasCompactSupport hφs.mul_right
  have hrew : (fun x ↦ (φ x : ℂ) *
        𝓕⁻ (fun ξ ↦ (m_I ξ : ℂ) * ∫ q : FreqSpace d, f_q q * g_1 (ξ - q) ∂volume) x *
        𝓕⁻ g_2 x) =
      fun x ↦ h2 x * 𝓕⁻ (fun ξ ↦ (m_I ξ : ℂ) *
        ∫ q : FreqSpace d, f_q q * g_1 (ξ - q) ∂volume) x := by
    ext x; dsimp only [h2]; ring
  rw [hrew, fourier_mul_fourierInv_eq_integral hh2_int hh_int n]
  have hF_prod : Integrable (Function.uncurry fun (ξ q : FreqSpace d) ↦
      (𝓕 h2 (n - ξ) * (m_I ξ : ℂ)) * (f_q q * g_1 (ξ - q))) (volume.prod volume) := by
    have hprod_base : Integrable (fun p : FreqSpace d × FreqSpace d ↦ ‖f_q p.1‖ * ‖g_1 p.2‖)
        (volume.prod volume) := hf_q.norm.mul_prod hg_1.norm
    have hshear : Integrable (fun p : FreqSpace d × FreqSpace d ↦ ‖f_q p.2‖ * ‖g_1 (p.1 - p.2)‖)
        (volume.prod volume) :=
      measurePreserving_shear_sub_snd.integrable_comp_of_integrable hprod_base
    have hfh2_cont : Continuous (𝓕 h2) := by
      have heq : 𝓕 h2 =
          VectorFourier.fourierIntegral Real.fourierChar volume (innerₗ (FreqSpace d)) h2 := by
        ext ξ; rw [Real.fourier_eq]; rfl
      rw [heq]
      exact VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
        (continuous_fst.inner (𝕜 := ℝ) continuous_snd) hh2_int
    have hmeas : AEStronglyMeasurable (Function.uncurry fun (ξ q : FreqSpace d) ↦
        (𝓕 h2 (n - ξ) * (m_I ξ : ℂ)) * (f_q q * g_1 (ξ - q))) (volume.prod volume) := by
      have hm1 : AEStronglyMeasurable (fun p : FreqSpace d × FreqSpace d ↦
          𝓕 h2 (n - p.1) * (m_I p.1 : ℂ)) (volume.prod volume) :=
        ((hfh2_cont.comp (continuous_const.sub continuous_fst)).mul
          (Complex.continuous_ofReal.comp (hm_cont.comp continuous_fst))).aestronglyMeasurable
      have hm2 : AEStronglyMeasurable (fun p : FreqSpace d × FreqSpace d ↦
          f_q p.2 * g_1 (p.1 - p.2)) (volume.prod volume) := by
        have hqmp := Measure.quasiMeasurePreserving_snd
          (μ := (volume : Measure (FreqSpace d))) (ν := (volume : Measure (FreqSpace d)))
        exact (hf_q.1.comp_quasiMeasurePreserving hqmp).mul
          ((hg_1.1.comp_quasiMeasurePreserving hqmp).comp_measurePreserving
            measurePreserving_shear_sub_snd)
      exact hm1.mul hm2
    have hC_nn : 0 ≤ C_I := (abs_nonneg (m_I 0)).trans (hm_bd 0)
    have hdom : Integrable (fun p : FreqSpace d × FreqSpace d ↦
        ((∫ x, ‖h2 x‖ ∂volume) * C_I) * (‖f_q p.2‖ * ‖g_1 (p.1 - p.2)‖)) (volume.prod volume) :=
      hshear.const_mul _
    refine hdom.mono' hmeas (Filter.Eventually.of_forall fun ⟨ξ, q⟩ ↦ ?_)
    dsimp only [Function.uncurry]
    have hfh2_bd : ‖𝓕 h2 (n - ξ)‖ ≤ ∫ x, ‖h2 x‖ ∂volume := by
      rw [Real.fourier_eq]
      exact VectorFourier.norm_fourierIntegral_le_integral_norm
        (e := Real.fourierChar) (μ := volume) (L := innerₗ (FreqSpace d)) h2 (n - ξ)
    have hm_n : ‖(m_I ξ : ℂ)‖ ≤ C_I := by
      simpa [Complex.norm_real, Real.norm_eq_abs] using hm_bd ξ
    rw [norm_mul, norm_mul, norm_mul]
    have hmul_bd := mul_le_mul hfh2_bd hm_n (norm_nonneg _)
      (integral_nonneg fun _ ↦ norm_nonneg _)
    exact mul_le_mul hmul_bd le_rfl (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      (mul_nonneg (integral_nonneg fun _ ↦ norm_nonneg _) hC_nn)
  have h1 : (∫ ξ : FreqSpace d,
        𝓕 h2 (n - ξ) * ((m_I ξ : ℂ) * ∫ q : FreqSpace d, f_q q * g_1 (ξ - q) ∂volume) ∂volume) =
      ∫ ξ : FreqSpace d, ∫ q : FreqSpace d,
        (𝓕 h2 (n - ξ) * (m_I ξ : ℂ)) * (f_q q * g_1 (ξ - q)) ∂volume ∂volume := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun ξ ↦ ?_)
    dsimp only
    rw [← mul_assoc, ← integral_const_mul]
  rw [h1, integral_integral_swap hF_prod]
  refine integral_congr_ae (Filter.Eventually.of_forall fun q ↦ ?_)
  dsimp only
  rw [← integral_add_left_eq_self (fun ξ : FreqSpace d ↦
    (𝓕 h2 (n - ξ) * (m_I ξ : ℂ)) * (f_q q * g_1 (ξ - q))) q]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ℓ ↦ ?_)
  dsimp only
  have hsub : q + ℓ - q = ℓ := by abel
  have hsub2 : ∀ η : FreqSpace d, n - (q + ℓ) - η = n - q - ℓ - η := fun η ↦ by abel
  rw [hsub, fourier_mul_cutoff_eq_integral_softIncidence φ hφ_diff hφ_supp hg_2 (n - (q + ℓ)),
    ← integral_mul_const, ← integral_mul_const]
  refine integral_congr_ae (Filter.Eventually.of_forall fun η ↦ ?_)
  dsimp only
  rw [hsub2 η]; ring

/-- General `baseKernel` block representation for a localized Volterra cutoff three-leg block
(`\eqref{eq:pc-operator-formal}`--`\eqref{eq:pc-equals-B}`) with an arbitrary smooth compactly
supported physical cutoff `φ ∈ C_c^∞(ℝ^d)` (no evenness assumption) and an arbitrary bounded
continuous Volterra Fourier multiplier `m_I` realized by the amplitude `m` via
`m Λ jN jQ jM u (ℓ, η, q, n) = m_I (q + ℓ)`. -/
theorem localized_volterraCutoffBlock_fourier_eq_baseKernel {d : ℕ}
    (kDet : ℕ → ℝ) (cs : CutoffSystem d) (gm : GalerkinMultipliers d)
    (φ : FreqSpace d → ℝ) (hφ_diff : ContDiff ℝ (⊤ : ℕ∞) φ) (hφ_supp : HasCompactSupport φ)
    (m : GalerkinCutoff → ℕ → ℕ → ℕ → (ℝ × ℝ) → JointFreq d → ℝ)
    (Λ : GalerkinCutoff) (jN jQ jM : ℕ) (u : ℝ × ℝ)
    {m_I : FreqSpace d → ℝ} {C_I : ℝ} (hm_cont : Continuous m_I) (hm_bd : ∀ ξ, |m_I ξ| ≤ C_I)
    (hm_eq : ∀ ℓ η q n, m Λ jN jQ jM u (ℓ, η, q, n) = m_I (q + ℓ))
    {f_q g_1 g_2 : FreqSpace d → ℂ}
    (hf_q : Integrable f_q volume) (hg_1 : Integrable g_1 volume) (hg_2 : Integrable g_2 volume)
    (n : FreqSpace d) :
    (kDet jN : ℂ) * (chiOutScale cs jM n : ℂ) *
        𝓕 (fun x ↦ (φ x : ℂ) *
          𝓕⁻ (fun ξ ↦ (m_I ξ : ℂ) *
            ∫ q : FreqSpace d,
              ((chiInScale cs jQ q : ℂ) * f_q q) *
              ((rhoGalerkin1 cs gm Λ jN (ξ - q) : ℂ) * g_1 (ξ - q)) ∂volume) x *
          𝓕⁻ (fun η ↦ (rhoGalerkin2 cs gm Λ jN η : ℂ) * g_2 η) x) n =
      ∫ q : FreqSpace d, ∫ ℓ : FreqSpace d, ∫ η : FreqSpace d,
        ((baseKernel kDet cs gm (softIncidenceKernelRe φ hφ_diff hφ_supp)
            m Λ jN jQ jM u (ℓ, η, q, n) : ℂ) +
          Complex.I *
            (baseKernel kDet cs gm (softIncidenceKernelIm φ hφ_diff hφ_supp)
              m Λ jN jQ jM u (ℓ, η, q, n) : ℂ)) *
          (f_q q * g_1 ℓ * g_2 η) ∂volume ∂volume ∂volume := by
  have hchiQ_int : Integrable (fun q ↦ (chiInScale cs jQ q : ℂ) * f_q q) volume := by
    refine integrable_ofReal_mul_bounded (C := 3) ?_ (fun q ↦ ?_) hf_q
    · rw [show chiInScale cs jQ = fun q ↦ cs.chiIn ((dyadicScale jQ)⁻¹ • q) from
        funext (chiInScale_apply cs jQ)]
      exact cs.smooth_chiIn.continuous.comp (continuous_const_smul _)
    · have := cs.linfty_bound 0 ((dyadicScale jQ)⁻¹ • q) 0
      rw [chiInScale_apply]; linarith [abs_nonneg (cs.rho 0), abs_nonneg (cs.chiOut 0)]
  have hrho1_int : Integrable (fun ℓ ↦ (rhoGalerkin1 cs gm Λ jN ℓ : ℂ) * g_1 ℓ) volume := by
    refine integrable_ofReal_mul_bounded (C := 3) ?_ (fun ℓ ↦ ?_) hg_1
    · rw [show rhoGalerkin1 cs gm Λ jN =
          fun ℓ ↦ cs.rho ((dyadicScale jN)⁻¹ • ℓ) * gm.mult1 Λ ℓ from
        funext fun ℓ ↦ by rw [rhoGalerkin1_apply, rhoScale_apply]]
      exact (cs.smooth_rho.continuous.comp (continuous_const_smul _)).mul (gm.smooth1 Λ).continuous
    · have := cs.linfty_bound ((dyadicScale jN)⁻¹ • ℓ) 0 0
      have h1 : |cs.rho ((dyadicScale jN)⁻¹ • ℓ)| ≤ 3 := by
        linarith [abs_nonneg (cs.chiIn 0), abs_nonneg (cs.chiOut 0)]
      rw [rhoGalerkin1_apply, rhoScale_apply, abs_mul]
      exact (mul_le_mul h1 (gm.abs_le_one1 Λ ℓ) (abs_nonneg _) (by norm_num)).trans (by norm_num)
  have hrho2_int : Integrable (fun η ↦ (rhoGalerkin2 cs gm Λ jN η : ℂ) * g_2 η) volume := by
    refine integrable_ofReal_mul_bounded (C := 3) ?_ (fun η ↦ ?_) hg_2
    · rw [show rhoGalerkin2 cs gm Λ jN =
          fun η ↦ cs.rho ((dyadicScale jN)⁻¹ • η) * gm.mult2 Λ η from
        funext fun η ↦ by rw [rhoGalerkin2_apply, rhoScale_apply]]
      exact (cs.smooth_rho.continuous.comp (continuous_const_smul _)).mul (gm.smooth2 Λ).continuous
    · have := cs.linfty_bound ((dyadicScale jN)⁻¹ • η) 0 0
      have h1 : |cs.rho ((dyadicScale jN)⁻¹ • η)| ≤ 3 := by
        linarith [abs_nonneg (cs.chiIn 0), abs_nonneg (cs.chiOut 0)]
      rw [rhoGalerkin2_apply, rhoScale_apply, abs_mul]
      exact (mul_le_mul h1 (gm.abs_le_one2 Λ η) (abs_nonneg _) (by norm_num)).trans (by norm_num)
  rw [localized_volterraThreeLeg_fourier_eq_softIncidence φ hφ_diff hφ_supp hm_cont hm_bd
    hchiQ_int hrho1_int hrho2_int n, ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun q ↦ ?_); dsimp only
  rw [← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ℓ ↦ ?_); dsimp only
  rw [← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun η ↦ ?_); dsimp only
  rw [fourierCutoffKernel_eq_re_add_I_mul_im φ hφ_diff hφ_supp,
    baseKernel_apply, baseKernel_apply, hm_eq ℓ η q n]
  push_cast; ring

/-! ### 3. Littlewood--Paley Dyadic Equivalence and Paracontrolled Exponent Windows -/

private lemma dyadicScale_rpow_eq (j : ℕ) (s : ℝ) :
    (dyadicScale j) ^ s = (2 : ℝ) ^ (s * j) := by
  rw [dyadicScale_apply, ← Real.rpow_natCast (2 : ℝ) j, ← Real.rpow_mul zero_le_two,
    mul_comm (j : ℝ) s]

/-- Embedding `L²_real(ℝ^d) → L²_complex(ℝ^d)` via `Complex.ofRealCLM.compLp` preserves `‖·‖ₑ`. -/
theorem enorm_ofRealCLM_compLp {d : ℕ} (f : L2Freq d) :
    ‖Complex.ofRealCLM.compLp f‖ₑ = ‖f‖ₑ := by
  have hf : ∀ᵐ x ∂(volume : Measure (FreqSpace d)),
      ‖(Complex.ofRealCLM.compLp f : FreqSpace d → ℂ) x‖ = ‖(f : FreqSpace d → ℝ) x‖ := by
    filter_upwards [Complex.ofRealCLM.coeFn_compLp f] with x hx
    rw [hx]; simp [Complex.ofRealCLM_apply]
  rw [Lp.eNorm_def, Lp.eNorm_def]
  exact eLpNorm_congr_norm_ae (Lp.aestronglyMeasurable _) (Lp.aestronglyMeasurable _) hf

/-- Exact dyadic-scale supremum formula for the `B^σ_{2,∞}` Besov norm (`\eqref{eq:Xspace}`). -/
theorem besovTwoInfty_norm_eq_iSup_dyadicScale {d : ℕ} (φ : ContDiffBump (0 : FreqSpace d))
    (σ : ℝ) (u : TauCeti.BesovSpace ℂ φ σ 2 ⊤) :
    ‖u‖ = ⨆ j : ℕ, (dyadicScale j) ^ σ * ‖u.block j‖ := by
  rw [TauCeti.BesovSpace.norm_eq_ciSup]
  exact iSup_congr fun j ↦ by rw [dyadicScale_rpow_eq]

/-- Exact extended norm `‖u‖ₑ` formula for `u ∈ B^σ_{2,∞}` (`\eqref{eq:Xspace}`). -/
theorem besovTwoInfty_enorm_eq_iSup_dyadicScale {d : ℕ} (φ : ContDiffBump (0 : FreqSpace d))
    (σ : ℝ) (u : TauCeti.BesovSpace ℂ φ σ 2 ⊤) :
    ‖u‖ₑ = ⨆ j : ℕ, ENNReal.ofReal ((dyadicScale j) ^ σ) * ‖u.block j‖ₑ := by
  rw [← ofReal_norm, besovTwoInfty_norm_eq_iSup_dyadicScale]
  have hbdd : BddAbove (Set.range fun j : ℕ ↦ (dyadicScale j) ^ σ * ‖u.block j‖) := by
    refine ⟨‖u‖, ?_⟩
    rintro _ ⟨j, rfl⟩
    dsimp only; rw [dyadicScale_rpow_eq]
    exact TauCeti.BesovSpace.rpow_mul_norm_block_le u j
  have hsup : ENNReal.ofReal (⨆ j : ℕ, (dyadicScale j) ^ σ * ‖u.block j‖) =
      ⨆ j : ℕ, ENNReal.ofReal ((dyadicScale j) ^ σ * ‖u.block j‖) := by
    refine le_antisymm ?_ (iSup_le fun j ↦ ENNReal.ofReal_le_ofReal (le_ciSup hbdd j))
    by_cases htop : (⨆ j : ℕ, ENNReal.ofReal ((dyadicScale j) ^ σ * ‖u.block j‖)) = ⊤
    · rw [htop]; exact le_top
    · refine ENNReal.ofReal_le_of_le_toReal (ciSup_le fun j ↦ ?_)
      have hj := le_iSup (fun k : ℕ ↦ ENNReal.ofReal ((dyadicScale k) ^ σ * ‖u.block k‖)) j
      rw [← ENNReal.toReal_ofReal (mul_nonneg (Real.rpow_nonneg (dyadicScale_pos j).le σ)
        (norm_nonneg _))]
      exact ENNReal.toReal_mono htop hj
  rw [hsup]
  exact iSup_congr fun j ↦ by
    rw [ENNReal.ofReal_mul (Real.rpow_nonneg (dyadicScale_pos j).le σ), ofReal_norm]

/-- Exact dyadic-scale `ℓ²` formula for the Hilbert Sobolev / Besov `H^β = B^β_{2,2}` norm
(`\eqref{eq:Yspace}`). -/
theorem besovTwoTwo_norm_eq_tsum_dyadicScale {d : ℕ} (φ : ContDiffBump (0 : FreqSpace d))
    (β : ℝ) (u : TauCeti.BesovSpace ℂ φ β 2 2) :
    ‖u‖ = (∑' j : ℕ, ((dyadicScale j) ^ β * ‖u.block j‖) ^ 2) ^ (1 / 2 : ℝ) := by
  rw [TauCeti.BesovSpace.norm_eq_tsum_rpow (by norm_num)]
  simp only [ENNReal.toReal_ofNat]
  congr 1
  exact tsum_congr fun j ↦ by rw [dyadicScale_rpow_eq, Real.rpow_two]

/-- Exact extended norm `‖u‖ₑ` formula for `u ∈ B^β_{2,2}` (`\eqref{eq:Yspace}`). -/
theorem besovTwoTwo_enorm_eq_tsum_dyadicScale {d : ℕ} (φ : ContDiffBump (0 : FreqSpace d))
    (β : ℝ) (u : TauCeti.BesovSpace ℂ φ β 2 2) :
    ‖u‖ₑ = (∑' j : ℕ, ENNReal.ofReal ((dyadicScale j) ^ (2 * β)) * ‖u.block j‖ₑ ^ (2 : ℝ)) ^
      ((1 : ℝ) / 2) := by
  have hs : Summable fun j : ℕ ↦ ((dyadicScale j) ^ β * ‖u.block j‖) ^ 2 := by
    have hm := (lp.memℓp u.weightedBlocks).summable (by norm_num : 0 < (2 : ℝ≥0∞).toReal)
    refine hm.congr fun j ↦ ?_
    rw [ENNReal.toReal_ofNat, TauCeti.BesovSpace.norm_weightedBlocks_apply,
      dyadicScale_rpow_eq, Real.rpow_two]
  rw [← ofReal_norm, besovTwoTwo_norm_eq_tsum_dyadicScale]
  rw [← ENNReal.ofReal_rpow_of_nonneg (tsum_nonneg fun _ ↦ by positivity)
    (by norm_num : (0 : ℝ) ≤ 1 / 2), ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hs]
  congr 1
  refine tsum_congr fun j ↦ ?_
  have hmul : ((dyadicScale j) ^ β * ‖u.block j‖) ^ 2 =
      (dyadicScale j) ^ (2 * β) * ‖u.block j‖ ^ (2 : ℝ) := by
    rw [mul_pow, ← Real.rpow_natCast ((dyadicScale j) ^ β) 2,
      ← Real.rpow_mul (dyadicScale_pos j).le]
    push_cast
    rw [mul_comm β 2, Real.rpow_two]
  rw [hmul, ENNReal.ofReal_mul (Real.rpow_nonneg (dyadicScale_pos j).le _),
    ← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 2), ofReal_norm]

/-- Continuous linear equivalence `B^β_{2,2}(ℝ^d) ≃L[ℂ] H^β(ℝ^d)` identifying the Littlewood--Paley
dyadic Sobolev space with the Bessel potential Sobolev space (`\eqref{eq:Yspace}`). -/
def besovTwoTwo_equivBesselPotentialSpace {d : ℕ} (φ : ContDiffBump (0 : FreqSpace d)) (β : ℝ) :
    TauCeti.BesovSpace ℂ φ β 2 2 ≃L[ℂ]
      BesselPotentialSpace (FreqSpace d) ℂ β 2 :=
  TauCeti.BesovSpace.equivBesselPotentialSpace ℂ φ β

/-- Continuous embedding `H^s = B^s_{2,2} ↪ B^{s'}_{2,∞}` for `s' ≤ s`. -/
def besovTwoTwo_inclusion_besovTwoInfty {d : ℕ} (φ : ContDiffBump (0 : FreqSpace d))
    {s s' : ℝ} (hs : s' ≤ s) :
    TauCeti.BesovSpace ℂ φ s 2 2 →L[ℂ] TauCeti.BesovSpace ℂ φ s' 2 ⊤ :=
  TauCeti.BesovSpace.inclusion ℂ φ 2 hs le_top

/-- Continuous embedding `B^s_{2,∞} ↪ H^{s'} = B^{s'}_{2,2}` for strict regularity loss `s' < s`. -/
def besovTwoInfty_inclusionOfLT_besovTwoTwo {d : ℕ} (φ : ContDiffBump (0 : FreqSpace d))
    {s s' : ℝ} (hs : s' < s) :
    TauCeti.BesovSpace ℂ φ s 2 ⊤ →L[ℂ] TauCeti.BesovSpace ℂ φ s' 2 2 :=
  TauCeti.BesovSpace.inclusionOfLT ℂ φ 2 ⊤ 2 hs

/-- Exact equivalence between `dyadicSourceENorm T σ w` (`\eqref{eq:Xspace}`) and the
`L_T^∞ L² + L_T^∞ B^σ_{2,∞}` norm when `w j t` encodes the `j`-th Littlewood--Paley blocks. -/
theorem dyadicSourceENorm_eq_besov_sup {d : ℕ} (φ : ContDiffBump (0 : FreqSpace d))
    (T σ : ℝ) (w : ℕ → ℝ → L2Freq d)
    (u₀ : ℝ → TauCeti.BesovSpace ℂ φ 0 2 2)
    (uσ : ℝ → TauCeti.BesovSpace ℂ φ σ 2 ⊤)
    (hblock0 : ∀ j t, ‖w j t‖ₑ = ‖(u₀ t).block j‖ₑ)
    (hblockσ : ∀ j t, ‖w j t‖ₑ = ‖(uσ t).block j‖ₑ) :
    dyadicSourceENorm T σ w =
      (⨆ t ∈ Icc (0 : ℝ) T, ‖u₀ t‖ₑ) + ⨆ t ∈ Icc (0 : ℝ) T, ‖uσ t‖ₑ := by
  rw [dyadicSourceENorm_def]
  congr 1
  · refine iSup_congr fun t ↦ iSup_congr fun _ ↦ ?_
    rw [besovTwoTwo_enorm_eq_tsum_dyadicScale]
    congr 1; exact tsum_congr fun j ↦ by simp [hblock0 j t]
  · calc ⨆ jQ : ℕ, ENNReal.ofReal ((dyadicScale jQ) ^ σ) * ⨆ t ∈ Icc (0 : ℝ) T, ‖w jQ t‖ₑ
        = ⨆ jQ : ℕ, ⨆ t ∈ Icc (0 : ℝ) T,
            ENNReal.ofReal ((dyadicScale jQ) ^ σ) * ‖(uσ t).block jQ‖ₑ :=
          iSup_congr fun jQ ↦ by simp_rw [ENNReal.mul_iSup, hblockσ jQ]
      _ = ⨆ t : ℝ, ⨆ jQ : ℕ, ⨆ (_ : t ∈ Icc (0 : ℝ) T),
            ENNReal.ofReal ((dyadicScale jQ) ^ σ) * ‖(uσ t).block jQ‖ₑ := iSup_comm
      _ = ⨆ t ∈ Icc (0 : ℝ) T, ‖uσ t‖ₑ := iSup_congr fun t ↦ by
          rw [iSup_comm]
          exact iSup_congr fun _ ↦ (besovTwoInfty_enorm_eq_iSup_dyadicScale φ σ (uσ t)).symm

/-- Exact equivalence between `dyadicTargetENorm T β ζ v` (`\eqref{eq:Yspace}`) and the
`L_T^∞ H^β + L_T^1 B^ζ_{2,∞}` norm when `v j t` encodes the `j`-th Littlewood--Paley blocks. -/
theorem dyadicTargetENorm_eq_besov_sup_add_lintegral {d : ℕ}
    (φ : ContDiffBump (0 : FreqSpace d)) (T β ζ : ℝ) (v : ℕ → ℝ → L2Freq d)
    (vβ : ℝ → TauCeti.BesovSpace ℂ φ β 2 2)
    (vζ : ℝ → TauCeti.BesovSpace ℂ φ ζ 2 ⊤)
    (hblockβ : ∀ j t, ‖v j t‖ₑ = ‖(vβ t).block j‖ₑ)
    (hblockζ : ∀ j t, ‖v j t‖ₑ = ‖(vζ t).block j‖ₑ) :
    dyadicTargetENorm T β ζ v =
      (⨆ t ∈ Icc (0 : ℝ) T, ‖vβ t‖ₑ) + ∫⁻ t in Ioc (0 : ℝ) T, ‖vζ t‖ₑ := by
  rw [dyadicTargetENorm_def]
  congr 1
  · refine iSup_congr fun t ↦ iSup_congr fun _ ↦ ?_
    rw [besovTwoTwo_enorm_eq_tsum_dyadicScale]
    congr 1; exact tsum_congr fun j ↦ by rw [hblockβ j t]
  · refine lintegral_congr fun t ↦ ?_
    rw [besovTwoInfty_enorm_eq_iSup_dyadicScale]
    exact iSup_congr fun j ↦ by rw [hblockζ j t]

/-- Model paracontrolled gain window (`\eqref{eq:pc-gamma-model}`, `\eqref{eq:pc-model-interval}`,
valid for any `λ : ℝ`, in particular smoothing gains `λ > 0`): for `Γ = λ + α₁ + α₂ > d / 2`,
`max 0 (d - Γ) < σ < 2 λ + α₁ + α₂ - d`, and `s < 2 λ + α₁ + α₂ - d`, there exists `ε > 0`
with `𝔖_H^{(ε)}(s - λ, σ) + 𝔖_B^{(ε)}(σ - λ, σ) < ∞`. -/
theorem paracontrolled_lambda_window_of_gains (d : ℕ) (adm : DyadicAdmissibility)
    (gEnv : ℕ → ℝ) (C_G lam α₁ α₂ s σ : ℝ) (hCG : 0 < C_G)
    (hg : ∀ jN, gEnv jN ≤ C_G * (dyadicScale jN) ^ (-(lam + α₁ + α₂)))
    (hΓ : (d : ℝ) / 2 < lam + α₁ + α₂)
    (hσ_lo : max 0 ((d : ℝ) - (lam + α₁ + α₂)) < σ)
    (hσ_hi : σ < 2 * lam + α₁ + α₂ - (d : ℝ))
    (hs : s < 2 * lam + α₁ + α₂ - (d : ℝ)) :
    ∃ eps : ℝ, 0 < eps ∧
      sobolevMajorant d adm gEnv eps (s - lam) σ +
        besovMajorant d adm gEnv eps (σ - lam) σ < ⊤ :=
  exists_eps_sobolevMajorant_add_besovMajorant_lt_top_of_lambda_window d adm gEnv C_G
    (lam + α₁ + α₂) lam s σ hCG hg hΓ (by linarith) hσ_lo (by linarith)

/-- Equal-gain model threshold `2 d / 7 < α` implies `d / 2 < 3 α` for every `d : ℕ`. -/
theorem paracontrolled_equal_gain_three_mul_gt (d : ℕ) {α : ℝ}
    (hα : 2 * (d : ℝ) / 7 < α) :
    (d : ℝ) / 2 < 3 * α := by
  have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg d; linarith

/-- Equal-gain model threshold `2 d / 7 < α` implies nonemptiness inequality
`max 0 (d - 3 α) < 4 α - d` for every `d : ℕ`. -/
theorem paracontrolled_equal_gain_lower_lt_upper (d : ℕ) {α : ℝ}
    (hα : 2 * (d : ℝ) / 7 < α) :
    max 0 ((d : ℝ) - 3 * α) < 4 * α - (d : ℝ) := by
  have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  exact max_lt (by linarith) (by linarith)

/-- Equal-gain paracontrolled window (`\eqref{eq:pc-equal-gain}`): when `λ = α₁ = α₂ = α` with
`α > 2 d / 7`, `max 0 (d - 3 α) < σ < 4 α - d`, and `s < 4 α - d`, one has `d / 2 < 3 α`,
`max 0 (d - 3 α) < 4 α - d`, and `𝔖_H^{(ε)}(s - α, σ) + 𝔖_B^{(ε)}(σ - α, σ) < ∞` for
sufficiently small `ε > 0`. -/
theorem paracontrolled_equal_gain_window (d : ℕ) (adm : DyadicAdmissibility)
    (gEnv : ℕ → ℝ) (C_G α s σ : ℝ) (hCG : 0 < C_G)
    (hg : ∀ jN, gEnv jN ≤ C_G * (dyadicScale jN) ^ (-(3 * α)))
    (hα : 2 * (d : ℝ) / 7 < α)
    (hσ_lo : max 0 ((d : ℝ) - 3 * α) < σ)
    (hσ_hi : σ < 4 * α - (d : ℝ))
    (hs : s < 4 * α - (d : ℝ)) :
    (d : ℝ) / 2 < 3 * α ∧
      max 0 ((d : ℝ) - 3 * α) < 4 * α - (d : ℝ) ∧
      ∃ eps : ℝ, 0 < eps ∧
        sobolevMajorant d adm gEnv eps (s - α) σ +
          besovMajorant d adm gEnv eps (σ - α) σ < ⊤ := by
  have h3 := paracontrolled_equal_gain_three_mul_gt d hα
  refine ⟨h3, paracontrolled_equal_gain_lower_lt_upper d hα, ?_⟩
  refine paracontrolled_lambda_window_of_gains d adm gEnv C_G α α α s σ hCG
    (fun jN ↦ by rw [show -(α + α + α) = -(3 * α) by ring]; exact hg jN) (by linarith)
    (by simpa [show α + α + α = 3 * α by ring] using hσ_lo) (by linarith) (by linarith)

/-- Universal nonemptiness criterion for the equal-gain paracontrolled input regularity interval:
`(max 0 (d - 3 α), 4 α - d)` is nonempty iff `2 d / 7 < α`, for all `d : ℕ` and `α : ℝ`. -/
theorem paracontrolled_equal_gain_nonempty_iff (d : ℕ) (α : ℝ) :
    Set.Nonempty {σ : ℝ | max 0 ((d : ℝ) - 3 * α) < σ ∧ σ < 4 * α - (d : ℝ)} ↔
      2 * (d : ℝ) / 7 < α := by
  change Set.Nonempty (Set.Ioo (max 0 ((d : ℝ) - 3 * α)) (4 * α - (d : ℝ))) ↔ _
  rw [Set.nonempty_Ioo, max_lt_iff]
  have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  exact ⟨fun ⟨_, h2⟩ ↦ by linarith, fun hα ↦ ⟨by linarith, by linarith⟩⟩

/-- When `3 α > d`, the lower endpoint `max 0 (d - 3 α)` collapses to `0`. -/
theorem paracontrolled_equal_gain_lower_zero_of_three_mul_gt (d : ℕ) {α : ℝ}
    (h : 3 * α > (d : ℝ)) :
    max 0 ((d : ℝ) - 3 * α) = 0 :=
  max_eq_left (by linarith)

/-- Dimension `d = 3` nonemptiness criterion (`\eqref{eq:pc-equal-gain}`): the equal-gain input
interval is nonempty iff `6 / 7 < α`. -/
theorem paracontrolled_d3_equal_gain_nonempty_iff (α : ℝ) :
    Set.Nonempty {σ : ℝ | max 0 ((3 : ℝ) - 3 * α) < σ ∧ σ < 4 * α - 3} ↔
      (6 : ℝ) / 7 < α := by
  have h := paracontrolled_equal_gain_nonempty_iff 3 α
  norm_num at h ⊢; exact h

/-- Explicit `d = 3`, `α = 1` paracontrolled regularity window: the admissible input interval is
`(0, 1)` and the output Sobolev threshold is `s < 1`. -/
theorem paracontrolled_d3_alpha_one (s : ℝ) :
    {σ : ℝ | max 0 ((3 : ℝ) - 3 * (1 : ℝ)) < σ ∧ σ < 4 * 1 - 3} = Set.Ioo (0 : ℝ) 1 ∧
      (s < 4 * (1 : ℝ) - 3 ↔ s < 1) :=
  ⟨by norm_num [Set.Ioo], by norm_num⟩

end Papers.arxiv_2606_26065
