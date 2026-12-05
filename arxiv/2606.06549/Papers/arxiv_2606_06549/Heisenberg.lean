module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jia-Yin Peng, Bing-Zhao Li, "The
   uncertainty principles of random signals related to the linear canonical transform",
   arXiv:2606.06549 (v1), https://arxiv.org/abs/2606.06549. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_06549.Transforms

import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Heisenberg Uncertainty Principle for Random Signals in the LCT Domain

This module formalizes Section 3 of Jia-Yin Peng and Bing-Zhao Li,
*The uncertainty principles of random signals related to the linear canonical transform*
(`arXiv:2606.06549v1`), establishing the time and linear canonical transform (LCT) frequency
means and durations, the LCT and fractional Fourier transform (FrFT) frequency duration
identities, the Heisenberg uncertainty principle (HUP) for random signals in the LCT domain
together with its FrFT and Fourier specializations, and a concrete non-degenerate Gaussian
random-signal witness.

## Main declarations

* `Papers.arxiv_2606_06549.timeMean`, `Papers.arxiv_2606_06549.lctFreqMean`,
  `Papers.arxiv_2606_06549.frftFreqMean`, `Papers.arxiv_2606_06549.fourierFreqMean`:
  mean time and mean LCT, FrFT, and Fourier frequencies (`\eqref{mt}`, `\eqref{mf}`,
  Definition 5 `\label{mlct}`, Corollary 1).
* `Papers.arxiv_2606_06549.timeDurationSq`, `Papers.arxiv_2606_06549.lctFreqDurationSq`,
  `Papers.arxiv_2606_06549.frftFreqDurationSq`,
  `Papers.arxiv_2606_06549.fourierFreqDurationSq`: samplewise squared time and frequency
  durations (`\label{3.3}`, `\eqref{ef}`).
* `Papers.arxiv_2606_06549.expectedTimeDurationSq`,
  `Papers.arxiv_2606_06549.expectedLCTFreqDurationSq`,
  `Papers.arxiv_2606_06549.expectedFrFTFreqDurationSq`,
  `Papers.arxiv_2606_06549.expectedFourierFreqDurationSq`: expected squared time and
  frequency durations (`\eqref{et}`).
* `Papers.arxiv_2606_06549.lctFreqDurationSq_eq`: polar-form expansion of the LCT frequency
  duration (Lemma 1).
* `Papers.arxiv_2606_06549.frftFreqDurationSq_eq`: polar-form expansion of the FrFT frequency
  duration (Corollary 1).
* `Papers.arxiv_2606_06549.lct_random_heisenberg_uncertainty`: Heisenberg uncertainty
  principle for random signals in the LCT domain (Theorem 1).
* `Papers.arxiv_2606_06549.frft_random_heisenberg_uncertainty`,
  `Papers.arxiv_2606_06549.fourier_random_heisenberg_uncertainty`: FrFT and Fourier
  specializations of Theorem 1 (Corollary 2 and `\eqref{HUPFT}`).
* `Papers.arxiv_2606_06549.exists_gaussian_random_signal_hup`: joint non-vacuity witness
  instantiating `lct_random_heisenberg_uncertainty` on a modulated Gaussian random signal over
  `Bool`.

## Source correspondence

* `elsarticle-template-num-names.tex`:
  * Definition 5: `timeMean`, `lctFreqMean`, `frftFreqMean`,
    `fourierFreqMean`, `timeDurationSq`, `lctFreqDurationSq`, `frftFreqDurationSq`,
    `fourierFreqDurationSq`, `expectedTimeDurationSq`, `expectedLCTFreqDurationSq`,
    `expectedFrFTFreqDurationSq`, `expectedFourierFreqDurationSq`.
  * Lemma 1: `lctFreqDurationSq_eq`.
  * Corollary 1: `frftFreqDurationSq_eq`.
  * Theorem 1: `lct_random_heisenberg_uncertainty`.
  * Corollary 2 & Fourier HUP (lines 768–803): `frft_random_heisenberg_uncertainty`,
    `fourier_random_heisenberg_uncertainty`.
-/

public section

noncomputable section

open Filter MeasureTheory Matrix
open scoped ENNReal InnerProductSpace MatrixGroups NNReal Real Topology

namespace Papers.arxiv_2606_06549

/-! ### Means and squared durations in time and transform domains -/

section MeansAndDurations

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Mean time $\mu_t = \int_\Omega \int_{-\infty}^{+\infty} t |f(t, \eta)|^2\,dt\,dP$ of a
random signal `f : ℝ → Ω → ℂ` (`\eqref{mt}`). -/
@[expose]
def timeMean (P : Measure Ω) (f : ℝ → Ω → ℂ) : ℝ :=
  ∫ η : Ω, ∫ t : ℝ, t * ‖f t η‖ ^ 2 ∂volume ∂P

/-- Definitional unfolding of `timeMean`. -/
theorem timeMean_def (P : Measure Ω) (f : ℝ → Ω → ℂ) :
    timeMean P f = ∫ η : Ω, ∫ t : ℝ, t * ‖f t η‖ ^ 2 ∂volume ∂P :=
  rfl

/-- Mean LCT frequency $\mu_u = \int_\Omega \int_{-\infty}^{+\infty} u |L_A(u, \eta)|^2\,du\,dP$
(Definition 5). -/
@[expose]
def lctFreqMean (P : Measure Ω) (A : SL(2, ℝ)) (f : ℝ → Ω → ℂ) : ℝ :=
  ∫ η : Ω, ∫ u : ℝ, u * ‖randomLCT A f u η‖ ^ 2 ∂volume ∂P

/-- Definitional unfolding of `lctFreqMean`. -/
theorem lctFreqMean_def (P : Measure Ω) (A : SL(2, ℝ)) (f : ℝ → Ω → ℂ) :
    lctFreqMean P A f = ∫ η : Ω, ∫ u : ℝ, u * ‖randomLCT A f u η‖ ^ 2 ∂volume ∂P :=
  rfl

/-- Mean FrFT frequency
$\mu_\rho = \int_\Omega \int_{-\infty}^{+\infty} \rho |F_\alpha(\rho, \eta)|^2\,d\rho\,dP$
(Corollary 1). -/
@[expose]
def frftFreqMean (P : Measure Ω) (α : ℝ) (f : ℝ → Ω → ℂ) : ℝ :=
  ∫ η : Ω, ∫ ρ : ℝ, ρ * ‖randomFrFT α f ρ η‖ ^ 2 ∂volume ∂P

/-- Definitional unfolding of `frftFreqMean`. -/
theorem frftFreqMean_def (P : Measure Ω) (α : ℝ) (f : ℝ → Ω → ℂ) :
    frftFreqMean P α f = ∫ η : Ω, ∫ ρ : ℝ, ρ * ‖randomFrFT α f ρ η‖ ^ 2 ∂volume ∂P :=
  rfl

/-- For `sin α ≠ 0`, `frftFreqMean P α f` coincides with
`lctFreqMean P (Matrix.SpecialLinearGroup.rotation α) f`. -/
theorem frftFreqMean_eq_lctFreqMean (P : Measure Ω) {α : ℝ} (hα : Real.sin α ≠ 0)
    (f : ℝ → Ω → ℂ) :
    frftFreqMean P α f = lctFreqMean P (Matrix.SpecialLinearGroup.rotation α) f := by
  simp only [frftFreqMean_def, lctFreqMean_def, randomLCT_rotation_eq_randomFrFT hα]

/-- Mean Fourier frequency
$\mu_\xi = \int_\Omega \int_{-\infty}^{+\infty} \xi |\hat{f}(\xi, \eta)|^2\,d\xi\,dP$
(`\eqref{mf}`). -/
@[expose]
def fourierFreqMean (P : Measure Ω) (f : ℝ → Ω → ℂ) : ℝ :=
  ∫ η : Ω, ∫ ξ : ℝ, ξ * ‖randomFourierTransform f ξ η‖ ^ 2 ∂volume ∂P

/-- Definitional unfolding of `fourierFreqMean`. -/
theorem fourierFreqMean_def (P : Measure Ω) (f : ℝ → Ω → ℂ) :
    fourierFreqMean P f = ∫ η : Ω, ∫ ξ : ℝ, ξ * ‖randomFourierTransform f ξ η‖ ^ 2 ∂volume ∂P :=
  rfl

/-- `fourierFreqMean P f` coincides with
`lctFreqMean P Matrix.SpecialLinearGroup.fourierMatrix f`. -/
theorem fourierFreqMean_eq_lctFreqMean (P : Measure Ω) (f : ℝ → Ω → ℂ) :
    fourierFreqMean P f = lctFreqMean P Matrix.SpecialLinearGroup.fourierMatrix f := by
  simp only [fourierFreqMean_def, lctFreqMean_def, norm_randomLCT_fourierMatrix]

/-- Samplewise squared time duration
$\sigma_t^2(\eta) = \int_{-\infty}^{+\infty} (t - \mu_t)^2 |f(t, \eta)|^2\,dt$. -/
@[expose]
def timeDurationSq (P : Measure Ω) (f : ℝ → Ω → ℂ) (η : Ω) : ℝ :=
  ∫ t : ℝ, (t - timeMean P f) ^ 2 * ‖f t η‖ ^ 2

/-- Definitional unfolding of `timeDurationSq`. -/
theorem timeDurationSq_def (P : Measure Ω) (f : ℝ → Ω → ℂ) (η : Ω) :
    timeDurationSq P f η = ∫ t : ℝ, (t - timeMean P f) ^ 2 * ‖f t η‖ ^ 2 :=
  rfl

/-- Samplewise squared LCT frequency duration
$\sigma_u^2(\eta) = \int_{-\infty}^{+\infty} (u - \mu_u)^2 |L_A(u, \eta)|^2\,du$
(Definition 5). -/
@[expose]
def lctFreqDurationSq (P : Measure Ω) (A : SL(2, ℝ)) (f : ℝ → Ω → ℂ) (η : Ω) : ℝ :=
  ∫ u : ℝ, (u - lctFreqMean P A f) ^ 2 * ‖randomLCT A f u η‖ ^ 2

/-- Definitional unfolding of `lctFreqDurationSq`. -/
theorem lctFreqDurationSq_def (P : Measure Ω) (A : SL(2, ℝ)) (f : ℝ → Ω → ℂ) (η : Ω) :
    lctFreqDurationSq P A f η = ∫ u : ℝ, (u - lctFreqMean P A f) ^ 2 * ‖randomLCT A f u η‖ ^ 2 :=
  rfl

/-- Samplewise squared FrFT frequency duration
$\sigma_\rho^2(\eta) = \int_{-\infty}^{+\infty} (\rho - \mu_\rho)^2 |F_\alpha(\rho, \eta)|^2\,d\rho$
(Corollary 1). -/
@[expose]
def frftFreqDurationSq (P : Measure Ω) (α : ℝ) (f : ℝ → Ω → ℂ) (η : Ω) : ℝ :=
  ∫ ρ : ℝ, (ρ - frftFreqMean P α f) ^ 2 * ‖randomFrFT α f ρ η‖ ^ 2

/-- Definitional unfolding of `frftFreqDurationSq`. -/
theorem frftFreqDurationSq_def (P : Measure Ω) (α : ℝ) (f : ℝ → Ω → ℂ) (η : Ω) :
    frftFreqDurationSq P α f η =
      ∫ ρ : ℝ, (ρ - frftFreqMean P α f) ^ 2 * ‖randomFrFT α f ρ η‖ ^ 2 :=
  rfl

/-- For `sin α ≠ 0`, `frftFreqDurationSq P α f η` coincides with
`lctFreqDurationSq P (Matrix.SpecialLinearGroup.rotation α) f η`. -/
theorem frftFreqDurationSq_eq_lctFreqDurationSq (P : Measure Ω) {α : ℝ} (hα : Real.sin α ≠ 0)
    (f : ℝ → Ω → ℂ) (η : Ω) :
    frftFreqDurationSq P α f η =
      lctFreqDurationSq P (Matrix.SpecialLinearGroup.rotation α) f η := by
  simp only [frftFreqDurationSq_def, lctFreqDurationSq_def, frftFreqMean_eq_lctFreqMean P hα,
    randomLCT_rotation_eq_randomFrFT hα]

/-- Samplewise squared Fourier frequency duration
$\sigma_\xi^2(\eta) = \int_{-\infty}^{+\infty} (\xi - \mu_\xi)^2 |\hat{f}(\xi, \eta)|^2\,d\xi$. -/
@[expose]
def fourierFreqDurationSq (P : Measure Ω) (f : ℝ → Ω → ℂ) (η : Ω) : ℝ :=
  ∫ ξ : ℝ, (ξ - fourierFreqMean P f) ^ 2 * ‖randomFourierTransform f ξ η‖ ^ 2

/-- Definitional unfolding of `fourierFreqDurationSq`. -/
theorem fourierFreqDurationSq_def (P : Measure Ω) (f : ℝ → Ω → ℂ) (η : Ω) :
    fourierFreqDurationSq P f η =
      ∫ ξ : ℝ, (ξ - fourierFreqMean P f) ^ 2 * ‖randomFourierTransform f ξ η‖ ^ 2 :=
  rfl

/-- `fourierFreqDurationSq P f η` coincides with
`lctFreqDurationSq P Matrix.SpecialLinearGroup.fourierMatrix f η`. -/
theorem fourierFreqDurationSq_eq_lctFreqDurationSq (P : Measure Ω) (f : ℝ → Ω → ℂ) (η : Ω) :
    fourierFreqDurationSq P f η =
      lctFreqDurationSq P Matrix.SpecialLinearGroup.fourierMatrix f η := by
  simp only [fourierFreqDurationSq_def, lctFreqDurationSq_def, fourierFreqMean_eq_lctFreqMean,
    norm_randomLCT_fourierMatrix]

/-- Expected squared time duration
$\mathbb{E}_\eta[\sigma_t^2(\eta)] = \int_\Omega \sigma_t^2(\eta)\,dP$ (`\eqref{et}`). -/
@[expose]
def expectedTimeDurationSq (P : Measure Ω) (f : ℝ → Ω → ℂ) : ℝ :=
  ∫ η : Ω, timeDurationSq P f η ∂P

/-- Definitional unfolding of `expectedTimeDurationSq`. -/
theorem expectedTimeDurationSq_def (P : Measure Ω) (f : ℝ → Ω → ℂ) :
    expectedTimeDurationSq P f = ∫ η : Ω, timeDurationSq P f η ∂P :=
  rfl

/-- Expected squared LCT frequency duration
$\mathbb{E}_\eta[\sigma_u^2(\eta)] = \int_\Omega \sigma_u^2(\eta)\,dP$. -/
@[expose]
def expectedLCTFreqDurationSq (P : Measure Ω) (A : SL(2, ℝ)) (f : ℝ → Ω → ℂ) : ℝ :=
  ∫ η : Ω, lctFreqDurationSq P A f η ∂P

/-- Definitional unfolding of `expectedLCTFreqDurationSq`. -/
theorem expectedLCTFreqDurationSq_def (P : Measure Ω) (A : SL(2, ℝ)) (f : ℝ → Ω → ℂ) :
    expectedLCTFreqDurationSq P A f = ∫ η : Ω, lctFreqDurationSq P A f η ∂P :=
  rfl

/-- Expected squared FrFT frequency duration
$\mathbb{E}_\eta[\sigma_\rho^2(\eta)] = \int_\Omega \sigma_\rho^2(\eta)\,dP$. -/
@[expose]
def expectedFrFTFreqDurationSq (P : Measure Ω) (α : ℝ) (f : ℝ → Ω → ℂ) : ℝ :=
  ∫ η : Ω, frftFreqDurationSq P α f η ∂P

/-- Definitional unfolding of `expectedFrFTFreqDurationSq`. -/
theorem expectedFrFTFreqDurationSq_def (P : Measure Ω) (α : ℝ) (f : ℝ → Ω → ℂ) :
    expectedFrFTFreqDurationSq P α f = ∫ η : Ω, frftFreqDurationSq P α f η ∂P :=
  rfl

/-- For `sin α ≠ 0`, `expectedFrFTFreqDurationSq P α f` coincides with
`expectedLCTFreqDurationSq P (Matrix.SpecialLinearGroup.rotation α) f`. -/
theorem expectedFrFTFreqDurationSq_eq_expectedLCTFreqDurationSq (P : Measure Ω) {α : ℝ}
    (hα : Real.sin α ≠ 0) (f : ℝ → Ω → ℂ) :
    expectedFrFTFreqDurationSq P α f =
      expectedLCTFreqDurationSq P (Matrix.SpecialLinearGroup.rotation α) f := by
  simp only [expectedFrFTFreqDurationSq_def, expectedLCTFreqDurationSq_def,
    frftFreqDurationSq_eq_lctFreqDurationSq P hα]

/-- Expected squared Fourier frequency duration
$\mathbb{E}_\eta[\sigma_\xi^2(\eta)] = \int_\Omega \sigma_\xi^2(\eta)\,dP$ (`\eqref{ef}`). -/
@[expose]
def expectedFourierFreqDurationSq (P : Measure Ω) (f : ℝ → Ω → ℂ) : ℝ :=
  ∫ η : Ω, fourierFreqDurationSq P f η ∂P

/-- Definitional unfolding of `expectedFourierFreqDurationSq`. -/
theorem expectedFourierFreqDurationSq_def (P : Measure Ω) (f : ℝ → Ω → ℂ) :
    expectedFourierFreqDurationSq P f = ∫ η : Ω, fourierFreqDurationSq P f η ∂P :=
  rfl

/-- `expectedFourierFreqDurationSq P f` coincides with
`expectedLCTFreqDurationSq P Matrix.SpecialLinearGroup.fourierMatrix f`. -/
theorem expectedFourierFreqDurationSq_eq_expectedLCTFreqDurationSq (P : Measure Ω)
    (f : ℝ → Ω → ℂ) :
    expectedFourierFreqDurationSq P f =
      expectedLCTFreqDurationSq P Matrix.SpecialLinearGroup.fourierMatrix f := by
  simp only [expectedFourierFreqDurationSq_def, expectedLCTFreqDurationSq_def,
    fourierFreqDurationSq_eq_lctFreqDurationSq]

end MeansAndDurations

/-! ### LCT and FrFT frequency duration identities (Lemma 1 & Corollary 1) -/

section LCTFreqDurationIdentity

private lemma norm_lctKernel1D (A : SL(2, ℝ)) (t u : ℝ) :
    ‖MeasureTheory.lctKernel1D A t u‖ = ‖MeasureTheory.lctNormConst (A 0 1)‖ := by
  rw [MeasureTheory.lctKernel1D_def]
  have hneg : -(((u * t / A 0 1 : ℝ) : ℂ) * Complex.I) =
      (((-(u * t / A 0 1) : ℝ) : ℂ) * Complex.I) := by
    rw [Complex.ofReal_neg, neg_mul]
  simp only [norm_mul, Complex.norm_exp_ofReal_mul_I, hneg, mul_one]

private lemma continuous_lctKernel1D_left (A : SL(2, ℝ)) (u : ℝ) :
    Continuous (fun t : ℝ ↦ MeasureTheory.lctKernel1D A t u) := by
  simp_rw [MeasureTheory.lctKernel1D_def]
  fun_prop

private lemma hasDerivAt_lctKernel1D {A : SL(2, ℝ)} (hb : A 0 1 ≠ 0) (t u : ℝ) :
    HasDerivAt (fun s : ℝ ↦ MeasureTheory.lctKernel1D A s u)
      ((((A 0 0 * t - u) / A 0 1 : ℝ) : ℂ) * Complex.I * MeasureTheory.lctKernel1D A t u) t := by
  have hd_sq : HasDerivAt (fun s : ℝ ↦ (((A 0 0 * s ^ 2 / (2 * A 0 1) : ℝ) : ℂ) * Complex.I))
      (((A 0 0 * t / A 0 1 : ℝ) : ℂ) * Complex.I) t := by
    have hpoly : HasDerivAt (fun s : ℝ ↦ A 0 0 * s ^ 2 / (2 * A 0 1))
        (A 0 0 * t / A 0 1) t := by
      convert ((hasDerivAt_pow 2 t).const_mul (A 0 0)).div_const (2 * A 0 1) using 1
      field_simp [hb]
      ring
    exact (hpoly.ofReal_comp).mul_const Complex.I
  have hd_lin : HasDerivAt (fun s : ℝ ↦ -(((u * s / A 0 1 : ℝ) : ℂ) * Complex.I))
      (-(((u / A 0 1 : ℝ) : ℂ) * Complex.I)) t := by
    have hpoly : HasDerivAt (fun s : ℝ ↦ u * s / A 0 1) (u / A 0 1) t := by
      simpa using ((hasDerivAt_id t).const_mul u).div_const (A 0 1)
    exact ((hpoly.ofReal_comp).mul_const Complex.I).neg
  have hprod := (hd_sq.cexp.const_mul (MeasureTheory.lctNormConst (A 0 1))).mul hd_lin.cexp
  have hfull := hprod.mul_const
    (Complex.exp (((A 1 1 * u ^ 2 / (2 * A 0 1) : ℝ) : ℂ) * Complex.I))
  have heq_fn : (fun s : ℝ ↦ MeasureTheory.lctKernel1D A s u) =
      fun s : ℝ ↦
        MeasureTheory.lctNormConst (A 0 1) *
          Complex.exp (((A 0 0 * s ^ 2 / (2 * A 0 1) : ℝ) : ℂ) * Complex.I) *
          Complex.exp (-(((u * s / A 0 1 : ℝ) : ℂ) * Complex.I)) *
          Complex.exp (((A 1 1 * u ^ 2 / (2 * A 0 1) : ℝ) : ℂ) * Complex.I) :=
    funext fun s ↦ MeasureTheory.lctKernel1D_def A s u
  rw [heq_fn]
  refine hfull.congr_deriv ?_
  rw [MeasureTheory.lctKernel1D_def]
  push_cast
  ring

private lemma deriv_lctKernel1D {A : SL(2, ℝ)} (hb : A 0 1 ≠ 0) (t u : ℝ) :
    deriv (fun s : ℝ ↦ MeasureTheory.lctKernel1D A s u) t =
      (((A 0 0 * t - u) / A 0 1 : ℝ) : ℂ) * Complex.I * MeasureTheory.lctKernel1D A t u :=
  (hasDerivAt_lctKernel1D hb t u).deriv

private lemma mul_lctKernel1D_eq {A : SL(2, ℝ)} (hb : A 0 1 ≠ 0) (t u : ℝ) :
    (u : ℂ) * MeasureTheory.lctKernel1D A t u =
      ((A 0 0 * t : ℝ) : ℂ) * MeasureTheory.lctKernel1D A t u +
        Complex.I * (A 0 1 : ℂ) * deriv (fun s : ℝ ↦ MeasureTheory.lctKernel1D A s u) t := by
  rw [deriv_lctKernel1D hb t u]
  have hbC : (A 0 1 : ℂ) ≠ 0 := by exact_mod_cast hb
  calc (u : ℂ) * MeasureTheory.lctKernel1D A t u
      = ((A 0 0 * t : ℝ) : ℂ) * MeasureTheory.lctKernel1D A t u -
          ((A 0 0 * t - u : ℝ) : ℂ) * MeasureTheory.lctKernel1D A t u := by
        push_cast; ring
    _ = ((A 0 0 * t : ℝ) : ℂ) * MeasureTheory.lctKernel1D A t u +
          Complex.I * (A 0 1 : ℂ) *
            ((((A 0 0 * t - u) / A 0 1 : ℝ) : ℂ) * Complex.I *
              MeasureTheory.lctKernel1D A t u) := by
        push_cast
        have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
        field_simp [hbC]
        linear_combination
          -(MeasureTheory.lctKernel1D A t u * ((A 0 0 : ℂ) * (t : ℂ) - (u : ℂ)) * hI)

private lemma integrable_mul_lctKernel1D (A : SL(2, ℝ)) (u : ℝ) {g : ℝ → ℂ}
    (hg : Integrable g volume) :
    Integrable (fun t : ℝ ↦ g t * MeasureTheory.lctKernel1D A t u) volume := by
  refine (hg.norm.const_mul ‖MeasureTheory.lctNormConst (A 0 1)‖).mono'
    (hg.aestronglyMeasurable.mul (continuous_lctKernel1D_left A u).aestronglyMeasurable)
    (.of_forall fun t ↦ ?_)
  rw [norm_mul, norm_lctKernel1D, mul_comm]

private lemma sub_mean_mul_randomLCT_eq {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {A : SL(2, ℝ)} (hb : A 0 1 ≠ 0) (f : ℝ → Ω → ℂ) (u : ℝ) (η : Ω)
    (hf_cd : Differentiable ℝ (fun s : ℝ ↦ f s η))
    (hf_int : Integrable (fun t : ℝ ↦ f t η) volume)
    (htf_int : Integrable (fun t : ℝ ↦ (t : ℂ) * f t η) volume)
    (hdf_int : Integrable (fun t : ℝ ↦ deriv (fun s : ℝ ↦ f s η) t) volume)
    (htendsto : Tendsto (fun t : ℝ ↦ f t η) (cocompact ℝ) (𝓝 0)) :
    ((u - lctFreqMean P A f : ℝ) : ℂ) * randomLCT A f u η =
      randomLCT A (fun t _ ↦
        ((A 0 0 * t - lctFreqMean P A f : ℝ) : ℂ) * f t η -
          Complex.I * (A 0 1 : ℂ) * deriv (fun s : ℝ ↦ f s η) t) u η := by
  set μu : ℝ := lctFreqMean P A f
  have hK_int := integrable_mul_lctKernel1D A u hf_int
  have htK_int := integrable_mul_lctKernel1D A u htf_int
  have hdK_int := integrable_mul_lctKernel1D A u hdf_int
  have hbC : (A 0 1 : ℂ) ≠ 0 := by exact_mod_cast hb
  have hfdK_int :
      Integrable (fun t : ℝ ↦ f t η * deriv (fun s : ℝ ↦ MeasureTheory.lctKernel1D A s u) t)
        volume := by
    have heq : (fun t : ℝ ↦ f t η * deriv (fun s : ℝ ↦ MeasureTheory.lctKernel1D A s u) t) =
        fun t : ℝ ↦
          (((A 0 0 / A 0 1 : ℝ) : ℂ) * Complex.I) * ((t : ℂ) * f t η *
            MeasureTheory.lctKernel1D A t u) -
          (((u / A 0 1 : ℝ) : ℂ) * Complex.I) * (f t η * MeasureTheory.lctKernel1D A t u) := by
      funext t
      rw [deriv_lctKernel1D hb t u]
      push_cast
      field_simp [hbC]
    rw [heq]
    exact (htK_int.const_mul _).sub (hK_int.const_mul _)
  have h_tendsto_zero : ∀ l : Filter ℝ, l ≤ cocompact ℝ →
      Tendsto (fun t : ℝ ↦ f t η * MeasureTheory.lctKernel1D A t u) l (𝓝 0) := by
    intro l hl
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hnorm : (fun t : ℝ ↦ ‖f t η * MeasureTheory.lctKernel1D A t u‖) =
        fun t : ℝ ↦ ‖MeasureTheory.lctNormConst (A 0 1)‖ * ‖f t η‖ := by
      funext t
      rw [norm_mul, norm_lctKernel1D, mul_comm]
    rw [hnorm]
    simpa using (tendsto_zero_iff_norm_tendsto_zero.mp (htendsto.mono_left hl)).const_mul
      ‖MeasureTheory.lctNormConst (A 0 1)‖
  have hibp :
      ∫ t : ℝ, f t η * deriv (fun s : ℝ ↦ MeasureTheory.lctKernel1D A s u) t =
        -∫ t : ℝ, deriv (fun s : ℝ ↦ f s η) t * MeasureTheory.lctKernel1D A t u := by
    have h := MeasureTheory.integral_mul_deriv_eq_deriv_mul
      (u := fun t : ℝ ↦ f t η)
      (u' := fun t : ℝ ↦ deriv (fun s : ℝ ↦ f s η) t)
      (v := fun t : ℝ ↦ MeasureTheory.lctKernel1D A t u)
      (v' := fun t : ℝ ↦ deriv (fun s : ℝ ↦ MeasureTheory.lctKernel1D A s u) t)
      (fun t _ ↦ (hf_cd t).hasDerivAt)
      (fun t _ ↦ (hasDerivAt_lctKernel1D hb t u).differentiableAt.hasDerivAt)
      hfdK_int hdK_int
      (h_tendsto_zero atBot atBot_le_cocompact)
      (h_tendsto_zero atTop atTop_le_cocompact)
    simpa using h
  rw [randomLCT_apply_of_ne_zero hb, randomLCT_apply_of_ne_zero hb, ← integral_const_mul]
  have hsplit1 :
      (∫ t : ℝ, ((u - μu : ℝ) : ℂ) * (f t η * MeasureTheory.lctKernel1D A t u)) =
        (∫ t : ℝ, f t η * ((u : ℂ) * MeasureTheory.lctKernel1D A t u)) -
          ((μu : ℂ) * ∫ t : ℝ, f t η * MeasureTheory.lctKernel1D A t u) := by
    have heq : (fun t : ℝ ↦ ((u - μu : ℝ) : ℂ) * (f t η * MeasureTheory.lctKernel1D A t u)) =
        fun t : ℝ ↦
          (u : ℂ) * (f t η * MeasureTheory.lctKernel1D A t u) -
            (μu : ℂ) * (f t η * MeasureTheory.lctKernel1D A t u) := by
      funext t
      push_cast
      ring
    rw [heq, integral_sub (hK_int.const_mul _) (hK_int.const_mul _),
      integral_const_mul, integral_const_mul]
    have heq2 : (fun t : ℝ ↦ f t η * ((u : ℂ) * MeasureTheory.lctKernel1D A t u)) =
        fun t : ℝ ↦ (u : ℂ) * (f t η * MeasureTheory.lctKernel1D A t u) :=
      funext fun t ↦ by ring
    rw [heq2, integral_const_mul]
  have hsplit2 :
      (∫ t : ℝ, f t η * ((u : ℂ) * MeasureTheory.lctKernel1D A t u)) =
        ((A 0 0 : ℂ) * ∫ t : ℝ, (t : ℂ) * f t η * MeasureTheory.lctKernel1D A t u) +
          Complex.I * (A 0 1 : ℂ) *
            ∫ t : ℝ, f t η * deriv (fun s : ℝ ↦ MeasureTheory.lctKernel1D A s u) t := by
    have hpt : (fun t : ℝ ↦ f t η * ((u : ℂ) * MeasureTheory.lctKernel1D A t u)) =
        fun t : ℝ ↦
          (A 0 0 : ℂ) * ((t : ℂ) * f t η * MeasureTheory.lctKernel1D A t u) +
            Complex.I * (A 0 1 : ℂ) *
              (f t η * deriv (fun s : ℝ ↦ MeasureTheory.lctKernel1D A s u) t) := by
      funext t
      rw [mul_lctKernel1D_eq hb t u]
      push_cast
      ring
    have h1 : (∫ t : ℝ, (A 0 0 : ℂ) * ((t : ℂ) * f t η * MeasureTheory.lctKernel1D A t u)) =
        (A 0 0 : ℂ) * ∫ t : ℝ, (t : ℂ) * f t η * MeasureTheory.lctKernel1D A t u :=
      integral_const_mul _ _
    have h2 : (∫ t : ℝ, Complex.I * (A 0 1 : ℂ) *
        (f t η * deriv (fun s : ℝ ↦ MeasureTheory.lctKernel1D A s u) t)) =
        Complex.I * (A 0 1 : ℂ) *
          ∫ t : ℝ, f t η * deriv (fun s : ℝ ↦ MeasureTheory.lctKernel1D A s u) t :=
      integral_const_mul _ _
    rw [hpt, integral_add (htK_int.const_mul _) (hfdK_int.const_mul _), h1, h2]
  have hsplit3 :
      (∫ t : ℝ,
        (((A 0 0 * t - μu : ℝ) : ℂ) * f t η -
          Complex.I * (A 0 1 : ℂ) * deriv (fun s : ℝ ↦ f s η) t) *
          MeasureTheory.lctKernel1D A t u) =
        ((A 0 0 : ℂ) * ∫ t : ℝ, (t : ℂ) * f t η * MeasureTheory.lctKernel1D A t u) -
          ((μu : ℂ) * ∫ t : ℝ, f t η * MeasureTheory.lctKernel1D A t u) -
          Complex.I * (A 0 1 : ℂ) *
            ∫ t : ℝ, deriv (fun s : ℝ ↦ f s η) t * MeasureTheory.lctKernel1D A t u := by
    have h12 : Integrable (fun t : ℝ ↦
        (A 0 0 : ℂ) * ((t : ℂ) * f t η * MeasureTheory.lctKernel1D A t u) -
          (μu : ℂ) * (f t η * MeasureTheory.lctKernel1D A t u)) volume :=
      (htK_int.const_mul _).sub (hK_int.const_mul _)
    have hpt : (fun t : ℝ ↦
        (((A 0 0 * t - μu : ℝ) : ℂ) * f t η -
          Complex.I * (A 0 1 : ℂ) * deriv (fun s : ℝ ↦ f s η) t) *
          MeasureTheory.lctKernel1D A t u) =
        fun t : ℝ ↦
          ((A 0 0 : ℂ) * ((t : ℂ) * f t η * MeasureTheory.lctKernel1D A t u) -
            (μu : ℂ) * (f t η * MeasureTheory.lctKernel1D A t u)) -
          Complex.I * (A 0 1 : ℂ) *
            (deriv (fun s : ℝ ↦ f s η) t * MeasureTheory.lctKernel1D A t u) := by
      funext t
      push_cast
      ring
    have h1 : (∫ t : ℝ, (A 0 0 : ℂ) * ((t : ℂ) * f t η * MeasureTheory.lctKernel1D A t u)) =
        (A 0 0 : ℂ) * ∫ t : ℝ, (t : ℂ) * f t η * MeasureTheory.lctKernel1D A t u :=
      integral_const_mul _ _
    have h2 : (∫ t : ℝ, (μu : ℂ) * (f t η * MeasureTheory.lctKernel1D A t u)) =
        (μu : ℂ) * ∫ t : ℝ, f t η * MeasureTheory.lctKernel1D A t u :=
      integral_const_mul _ _
    have h3 : (∫ t : ℝ, Complex.I * (A 0 1 : ℂ) *
        (deriv (fun s : ℝ ↦ f s η) t * MeasureTheory.lctKernel1D A t u)) =
        Complex.I * (A 0 1 : ℂ) *
          ∫ t : ℝ, deriv (fun s : ℝ ↦ f s η) t * MeasureTheory.lctKernel1D A t u :=
      integral_const_mul _ _
    rw [hpt, integral_sub h12 (hdK_int.const_mul _),
      integral_sub (htK_int.const_mul _) (hK_int.const_mul _), h1, h2, h3]
  rw [hsplit1, hsplit2, hibp, hsplit3]
  ring

private lemma integral_norm_sq_Lp_eq_norm_sq {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (F : Lp ℂ 2 μ) : ∫ x : α, ‖F x‖ ^ 2 ∂μ = ‖F‖ ^ 2 := by
  have h1 : RCLike.re ⟪F, F⟫_ℂ = ‖F‖ ^ 2 := by
    rw [inner_self_eq_norm_sq_to_K]
    norm_cast
  rw [← h1, L2.inner_def, ← integral_re (L2.integrable_inner F F)]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  dsimp only
  rw [inner_self_eq_norm_sq_to_K]
  norm_cast

private lemma deriv_polar {ψ θ : ℝ → ℝ} (hψ : Differentiable ℝ ψ) (hθ : Differentiable ℝ θ)
    (t : ℝ) :
    deriv (fun s : ℝ ↦ (ψ s : ℂ) * Complex.exp ((θ s : ℂ) * Complex.I)) t =
      ((deriv ψ t : ℝ) : ℂ) * Complex.exp ((θ t : ℂ) * Complex.I) +
        (ψ t : ℂ) * Complex.exp ((θ t : ℂ) * Complex.I) *
          (((deriv θ t : ℝ) : ℂ) * Complex.I) := by
  have hd1 : HasDerivAt (fun s : ℝ ↦ (ψ s : ℂ)) ((deriv ψ t : ℝ) : ℂ) t :=
    (hψ t).hasDerivAt.ofReal_comp
  have hd2 : HasDerivAt (fun s : ℝ ↦ Complex.exp ((θ s : ℂ) * Complex.I))
      (Complex.exp ((θ t : ℂ) * Complex.I) * (((deriv θ t : ℝ) : ℂ) * Complex.I)) t :=
    (((hθ t).hasDerivAt.ofReal_comp).mul_const Complex.I).cexp
  convert (hd1.mul hd2).deriv using 1
  ring

private lemma norm_sq_polar_diff_op (a b μ : ℝ) {ψ θ : ℝ → ℝ}
    (hψ : Differentiable ℝ ψ) (hθ : Differentiable ℝ θ) (t : ℝ) :
    ‖((a * t - μ : ℝ) : ℂ) * ((ψ t : ℂ) * Complex.exp ((θ t : ℂ) * Complex.I)) -
        Complex.I * (b : ℂ) *
          deriv (fun s : ℝ ↦ (ψ s : ℂ) * Complex.exp ((θ s : ℂ) * Complex.I)) t‖ ^ 2 =
      (a * t + b * deriv θ t - μ) ^ 2 * ψ t ^ 2 + b ^ 2 * deriv ψ t ^ 2 := by
  rw [deriv_polar hψ hθ t]
  have hfac :
      ((a * t - μ : ℝ) : ℂ) * ((ψ t : ℂ) * Complex.exp ((θ t : ℂ) * Complex.I)) -
        Complex.I * (b : ℂ) *
          (((deriv ψ t : ℝ) : ℂ) * Complex.exp ((θ t : ℂ) * Complex.I) +
            (ψ t : ℂ) * Complex.exp ((θ t : ℂ) * Complex.I) *
              (((deriv θ t : ℝ) : ℂ) * Complex.I)) =
      Complex.exp ((θ t : ℂ) * Complex.I) *
        ((((a * t + b * deriv θ t - μ) * ψ t : ℝ) : ℂ) +
          (((-b * deriv ψ t : ℝ) : ℂ) * Complex.I)) := by
    push_cast
    have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
    linear_combination -(b : ℂ) * (ψ t : ℂ) * ((deriv θ t : ℝ) : ℂ) *
      Complex.exp ((θ t : ℂ) * Complex.I) * hI
  rw [hfac, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, ← Complex.normSq_eq_norm_sq]
  have hre :
      ((((a * t + b * deriv θ t - μ) * ψ t : ℝ) : ℂ) +
        (((-b * deriv ψ t : ℝ) : ℂ) * Complex.I)).re =
      (a * t + b * deriv θ t - μ) * ψ t := by
    simp
  have him :
      ((((a * t + b * deriv θ t - μ) * ψ t : ℝ) : ℂ) +
        (((-b * deriv ψ t : ℝ) : ℂ) * Complex.I)).im =
      -b * deriv ψ t := by
    simp
  rw [Complex.normSq_apply, hre, him]
  ring

/-- **Lemma 1** (`\label{lem1}`, eq. `\label{lemeq1}`): for `A : SL(2, ℝ)` with `A 0 1 ≠ 0` and
polar representation `f(t, η) = ψ(t, η) exp(i θ(t, η))` with `C¹` amplitude and phase and
`f(·, η), t f(·, η), ∂_t f(·, η) ∈ L¹(ℝ) ∩ L²(ℝ)` vanishing at `±∞`, the squared LCT frequency
duration decomposes as
$$\sigma_u^2(\eta) = \int_{-\infty}^{+\infty} (a t + b \partial_t\theta(t, \eta) - \mu_u)^2
\psi^2(t, \eta)\,dt + b^2 \int_{-\infty}^{+\infty} |\partial_t\psi(t, \eta)|^2\,dt.$$ -/
theorem lctFreqDurationSq_eq {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {A : SL(2, ℝ)}
    (hb : A 0 1 ≠ 0) (f : ℝ → Ω → ℂ) (ψ θ : ℝ → Ω → ℝ) (η : Ω)
    (hpolar : ∀ t : ℝ, f t η = (ψ t η : ℂ) * Complex.exp ((θ t η : ℂ) * Complex.I))
    (hψ_cd : ContDiff ℝ 1 (fun t : ℝ ↦ ψ t η))
    (hθ_cd : ContDiff ℝ 1 (fun t : ℝ ↦ θ t η))
    (hf_int : Integrable (fun t : ℝ ↦ f t η) volume)
    (hf_memLp : MemLp (fun t : ℝ ↦ f t η) 2 volume)
    (htf_int : Integrable (fun t : ℝ ↦ (t : ℂ) * f t η) volume)
    (htf_memLp : MemLp (fun t : ℝ ↦ (t : ℂ) * f t η) 2 volume)
    (hdf_int : Integrable (fun t : ℝ ↦ deriv (fun s : ℝ ↦ f s η) t) volume)
    (hdf_memLp : MemLp (fun t : ℝ ↦ deriv (fun s : ℝ ↦ f s η) t) 2 volume)
    (htendsto : Tendsto (fun t : ℝ ↦ f t η) (cocompact ℝ) (𝓝 0)) :
    lctFreqDurationSq P A f η =
      (∫ t : ℝ, (A 0 0 * t + A 0 1 * deriv (fun s ↦ θ s η) t - lctFreqMean P A f) ^ 2 *
        ψ t η ^ 2) +
      A 0 1 ^ 2 * ∫ t : ℝ, (deriv (fun s ↦ ψ s η) t) ^ 2 := by
  have hψ_diff : Differentiable ℝ (fun s : ℝ ↦ ψ s η) := hψ_cd.differentiable one_ne_zero
  have hθ_diff : Differentiable ℝ (fun s : ℝ ↦ θ s η) := hθ_cd.differentiable one_ne_zero
  have hf_eq : (fun s : ℝ ↦ f s η) =
      fun s : ℝ ↦ (ψ s η : ℂ) * Complex.exp ((θ s η : ℂ) * Complex.I) :=
    funext hpolar
  have hf_diff : Differentiable ℝ (fun s : ℝ ↦ f s η) := by
    rw [hf_eq]
    exact (Complex.ofRealCLM.differentiable.comp hψ_diff).mul
      (((Complex.ofRealCLM.differentiable.comp hθ_diff).mul_const Complex.I).cexp)
  set μu : ℝ := lctFreqMean P A f
  let g : ℝ → ℂ := fun t ↦
    ((A 0 0 * t - μu : ℝ) : ℂ) * f t η -
      Complex.I * (A 0 1 : ℂ) * deriv (fun s : ℝ ↦ f s η) t
  have hg_eq : g = fun t : ℝ ↦
      (A 0 0 : ℂ) * ((t : ℂ) * f t η) - (μu : ℂ) * f t η -
        (Complex.I * (A 0 1 : ℂ)) * deriv (fun s : ℝ ↦ f s η) t := by
    funext t
    dsimp only [g]
    push_cast
    ring
  have hg_int : Integrable g volume := by
    rw [hg_eq]
    exact ((htf_int.const_mul _).sub (hf_int.const_mul _)).sub (hdf_int.const_mul _)
  have hg_memLp : MemLp g 2 volume := by
    rw [hg_eq]
    exact ((htf_memLp.const_mul _).sub (hf_memLp.const_mul _)).sub (hdf_memLp.const_mul _)
  let G : Lp ℂ 2 volume := hg_memLp.toLp g
  have hplanch : lctFreqDurationSq P A f η = ∫ t : ℝ, ‖g t‖ ^ 2 := by
    rw [lctFreqDurationSq_def]
    have hae : (fun u : ℝ ↦ (u - μu) ^ 2 * ‖randomLCT A f u η‖ ^ 2) =ᵐ[volume]
        fun u : ℝ ↦ ‖(MeasureTheory.lct1DLIE A G) u‖ ^ 2 := by
      filter_upwards [coeFn_lct1DLIE_toLp_of_integrable hb hg_int hg_memLp] with u hu
      rw [hu, ← randomLCT_apply_of_ne_zero hb (fun t _ ↦ g t) u η,
        ← sub_mean_mul_randomLCT_eq P hb f u η hf_diff hf_int htf_int hdf_int htendsto,
        norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
    rw [integral_congr_ae hae, integral_norm_sq_Lp_eq_norm_sq, MeasureTheory.norm_lct1DLIE,
      ← integral_norm_sq_Lp_eq_norm_sq G]
    refine integral_congr_ae ?_
    filter_upwards [hg_memLp.coeFn_toLp] with t ht
    rw [ht]
  have hnorm_sq : ∀ t : ℝ, ‖g t‖ ^ 2 =
      (A 0 0 * t + A 0 1 * deriv (fun s ↦ θ s η) t - μu) ^ 2 * ψ t η ^ 2 +
        A 0 1 ^ 2 * (deriv (fun s ↦ ψ s η) t) ^ 2 := fun t ↦ by
    dsimp only [g]
    rw [hf_eq, hpolar t]
    exact norm_sq_polar_diff_op (A 0 0) (A 0 1) μu hψ_diff hθ_diff t
  have hsum_int : Integrable (fun t : ℝ ↦ ‖g t‖ ^ 2) volume := by
    simpa [Real.norm_of_nonneg (norm_nonneg _)] using
      (memLp_two_iff_integrable_sq (f := fun t : ℝ ↦ ‖g t‖)
        hg_memLp.norm.aestronglyMeasurable).mp hg_memLp.norm
  have hterm1_int :
      Integrable (fun t : ℝ ↦
        (A 0 0 * t + A 0 1 * deriv (fun s ↦ θ s η) t - μu) ^ 2 * ψ t η ^ 2) volume := by
    have hcont : Continuous (fun t : ℝ ↦
        (A 0 0 * t + A 0 1 * deriv (fun s ↦ θ s η) t - μu) ^ 2 * ψ t η ^ 2) := by
      have hdθ : Continuous (fun t : ℝ ↦ deriv (fun s ↦ θ s η) t) :=
        hθ_cd.continuous_deriv le_rfl
      have hψc : Continuous (fun t : ℝ ↦ ψ t η) := hψ_cd.continuous
      fun_prop
    refine hsum_int.mono' hcont.aestronglyMeasurable (.of_forall fun t ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)), hnorm_sq t]
    exact le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) (sq_nonneg _))
  have hterm2_int :
      Integrable (fun t : ℝ ↦ A 0 1 ^ 2 * (deriv (fun s ↦ ψ s η) t) ^ 2) volume := by
    have hcont : Continuous (fun t : ℝ ↦ A 0 1 ^ 2 * (deriv (fun s ↦ ψ s η) t) ^ 2) := by
      have hdψ : Continuous (fun t : ℝ ↦ deriv (fun s ↦ ψ s η) t) :=
        hψ_cd.continuous_deriv le_rfl
      fun_prop
    refine hsum_int.mono' hcont.aestronglyMeasurable (.of_forall fun t ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)), hnorm_sq t]
    exact le_add_of_nonneg_left (mul_nonneg (sq_nonneg _) (sq_nonneg _))
  rw [hplanch]
  simp_rw [hnorm_sq]
  rw [integral_add hterm1_int hterm2_int, integral_const_mul]

/-- **Corollary 1**: specializing Lemma 1 to the fractional Fourier transform
rotation matrix `A = Matrix.SpecialLinearGroup.rotation α` with `sin α ≠ 0` yields
$$\sigma_\rho^2(\eta) = \int_{-\infty}^{+\infty}
(t\cos\alpha + \sin\alpha\,\partial_t\theta(t, \eta) - \mu_\rho)^2 \psi^2(t, \eta)\,dt +
\sin^2\alpha \int_{-\infty}^{+\infty} |\partial_t\psi(t, \eta)|^2\,dt.$$ -/
theorem frftFreqDurationSq_eq {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {α : ℝ}
    (hα : Real.sin α ≠ 0) (f : ℝ → Ω → ℂ) (ψ θ : ℝ → Ω → ℝ) (η : Ω)
    (hpolar : ∀ t : ℝ, f t η = (ψ t η : ℂ) * Complex.exp ((θ t η : ℂ) * Complex.I))
    (hψ_cd : ContDiff ℝ 1 (fun t : ℝ ↦ ψ t η))
    (hθ_cd : ContDiff ℝ 1 (fun t : ℝ ↦ θ t η))
    (hf_int : Integrable (fun t : ℝ ↦ f t η) volume)
    (hf_memLp : MemLp (fun t : ℝ ↦ f t η) 2 volume)
    (htf_int : Integrable (fun t : ℝ ↦ (t : ℂ) * f t η) volume)
    (htf_memLp : MemLp (fun t : ℝ ↦ (t : ℂ) * f t η) 2 volume)
    (hdf_int : Integrable (fun t : ℝ ↦ deriv (fun s : ℝ ↦ f s η) t) volume)
    (hdf_memLp : MemLp (fun t : ℝ ↦ deriv (fun s : ℝ ↦ f s η) t) 2 volume)
    (htendsto : Tendsto (fun t : ℝ ↦ f t η) (cocompact ℝ) (𝓝 0)) :
    frftFreqDurationSq P α f η =
      (∫ t : ℝ, (t * Real.cos α + Real.sin α * deriv (fun s ↦ θ s η) t - frftFreqMean P α f) ^ 2 *
        ψ t η ^ 2) +
      Real.sin α ^ 2 * ∫ t : ℝ, (deriv (fun s ↦ ψ s η) t) ^ 2 := by
  have hb : (Matrix.SpecialLinearGroup.rotation α) 0 1 ≠ 0 := by
    simpa [Matrix.SpecialLinearGroup.coe_rotation] using hα
  rw [frftFreqDurationSq_eq_lctFreqDurationSq P hα, frftFreqMean_eq_lctFreqMean P hα,
    lctFreqDurationSq_eq P hb f ψ θ η hpolar hψ_cd hθ_cd hf_int hf_memLp htf_int htf_memLp
      hdf_int hdf_memLp htendsto]
  simp only [Matrix.SpecialLinearGroup.coe_rotation, Matrix.of_apply, Matrix.cons_val',
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  congr 1
  refine integral_congr_ae (.of_forall fun t ↦ ?_)
  dsimp only
  rw [mul_comm (Real.cos α) t]

end LCTFreqDurationIdentity

/-! ### Heisenberg uncertainty principle for random signals in the LCT domain (Theorem 1) -/

section RandomLCTHeisenberg

private lemma integral_sub_mean_mul_psi_mul_deriv_psi (μt : ℝ) {f : ℝ → ℂ} {ψ θ : ℝ → ℝ}
    (hpolar : ∀ t : ℝ, f t = (ψ t : ℂ) * Complex.exp ((θ t : ℂ) * Complex.I))
    (hψ_cd : ContDiff ℝ 1 ψ)
    (hθ_cd : ContDiff ℝ 1 θ)
    (hf_memLp : MemLp f 2 volume)
    (htf_memLp : MemLp (fun t : ℝ ↦ (t : ℂ) * f t) 2 volume)
    (hdf_memLp : MemLp (fun t : ℝ ↦ deriv f t) 2 volume) :
    ∫ t : ℝ, (t - μt) * ψ t * deriv ψ t = -(1 / 2 : ℝ) * ∫ t : ℝ, ψ t ^ 2 := by
  have hψ_diff : Differentiable ℝ ψ := hψ_cd.differentiable one_ne_zero
  have hθ_diff : Differentiable ℝ θ := hθ_cd.differentiable one_ne_zero
  have hnorm_f : ∀ t : ℝ, ‖f t‖ = |ψ t| := fun t ↦ by
    rw [hpolar t, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
      Real.norm_eq_abs]
  have hpsi_memLp : MemLp ψ 2 volume := by
    refine hf_memLp.norm.mono hψ_cd.continuous.aestronglyMeasurable (.of_forall fun t ↦ ?_)
    rw [Real.norm_eq_abs, hnorm_f t, Real.norm_of_nonneg (abs_nonneg _)]
  have htpsi_memLp : MemLp (fun t : ℝ ↦ t * ψ t) 2 volume := by
    refine htf_memLp.norm.mono (continuous_id.mul hψ_cd.continuous).aestronglyMeasurable
      (.of_forall fun t ↦ ?_)
    simp [Real.norm_eq_abs, hnorm_f t]
  have hdpsi_memLp : MemLp (fun t : ℝ ↦ deriv ψ t) 2 volume := by
    refine hdf_memLp.norm.mono (hψ_cd.continuous_deriv le_rfl).aestronglyMeasurable
      (.of_forall fun t ↦ ?_)
    have hfeq : f = fun s : ℝ ↦ (ψ s : ℂ) * Complex.exp ((θ s : ℂ) * Complex.I) :=
      funext hpolar
    have hdf_norm_sq : ‖deriv f t‖ ^ 2 = deriv ψ t ^ 2 + (ψ t * deriv θ t) ^ 2 := by
      rw [hfeq, deriv_polar hψ_diff hθ_diff t]
      have hfac :
          ((deriv ψ t : ℝ) : ℂ) * Complex.exp ((θ t : ℂ) * Complex.I) +
            (ψ t : ℂ) * Complex.exp ((θ t : ℂ) * Complex.I) *
              (((deriv θ t : ℝ) : ℂ) * Complex.I) =
          Complex.exp ((θ t : ℂ) * Complex.I) *
            (((deriv ψ t : ℝ) : ℂ) + ((ψ t * deriv θ t : ℝ) : ℂ) * Complex.I) := by
        push_cast
        ring
      rw [hfac, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, ← Complex.normSq_eq_norm_sq,
        Complex.normSq_apply]
      simp
      ring
    have hsq : |deriv ψ t| ^ 2 ≤ ‖deriv f t‖ ^ 2 := by
      rw [sq_abs, hdf_norm_sq]
      exact le_add_of_nonneg_right (sq_nonneg _)
    rw [Real.norm_eq_abs, norm_norm]
    nlinarith [abs_nonneg (deriv ψ t), norm_nonneg (deriv f t)]
  have hpsi2 : Integrable (fun t : ℝ ↦ ψ t * ψ t) volume := hpsi_memLp.integrable_mul hpsi_memLp
  have htpsi2 : Integrable (fun t : ℝ ↦ (t * ψ t) * ψ t) volume :=
    htpsi_memLp.integrable_mul hpsi_memLp
  have hpsidpsi : Integrable (fun t : ℝ ↦ ψ t * deriv ψ t) volume :=
    hpsi_memLp.integrable_mul hdpsi_memLp
  have htpsidpsi : Integrable (fun t : ℝ ↦ (t * ψ t) * deriv ψ t) volume :=
    htpsi_memLp.integrable_mul hdpsi_memLp
  have huv : Integrable (fun t : ℝ ↦ (t - μt) * ψ t ^ 2) volume := by
    have heq : (fun t : ℝ ↦ (t - μt) * ψ t ^ 2) =
        fun t : ℝ ↦ (t * ψ t) * ψ t - μt * (ψ t * ψ t) := by
      funext t
      ring
    rw [heq]
    exact htpsi2.sub (hpsi2.const_mul μt)
  have hu'v : Integrable (fun t : ℝ ↦ (1 : ℝ) * ψ t ^ 2) volume := by
    simpa [sq] using hpsi2
  have huv' : Integrable (fun t : ℝ ↦ (t - μt) * (2 * ψ t * deriv ψ t)) volume := by
    have heq : (fun t : ℝ ↦ (t - μt) * (2 * ψ t * deriv ψ t)) =
        fun t : ℝ ↦ 2 * ((t * ψ t) * deriv ψ t) - (2 * μt) * (ψ t * deriv ψ t) := by
      funext t
      ring
    rw [heq]
    exact (htpsidpsi.const_mul 2).sub (hpsidpsi.const_mul (2 * μt))
  have hibp := MeasureTheory.integral_mul_deriv_eq_deriv_mul_of_integrable
    (u := fun t : ℝ ↦ t - μt)
    (u' := fun _ : ℝ ↦ (1 : ℝ))
    (v := fun t : ℝ ↦ ψ t ^ 2)
    (v' := fun t : ℝ ↦ 2 * ψ t * deriv ψ t)
    (fun t _ ↦ (hasDerivAt_id t).sub_const μt)
    (fun t _ ↦ by
      convert (hψ_diff t).hasDerivAt.pow 2 using 1
      norm_num)
    huv' hu'v huv
  have hleft :
      ∫ t : ℝ, (t - μt) * (2 * ψ t * deriv ψ t) = 2 * ∫ t : ℝ, (t - μt) * ψ t * deriv ψ t := by
    rw [← integral_const_mul]
    refine integral_congr_ae (.of_forall fun t ↦ ?_)
    dsimp only
    ring
  simp only [one_mul] at hibp
  rw [hleft] at hibp
  linarith

private lemma cauchy_schwarz_abs_sq {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {F G : α → ℝ} (hF : MemLp F 2 μ) (hG : MemLp G 2 μ) :
    (∫ p : α, |F p * G p| ∂μ) ^ 2 ≤ (∫ p : α, F p ^ 2 ∂μ) * (∫ p : α, G p ^ 2 ∂μ) := by
  have hF2 : ENNReal.ofReal 2 = 2 := by norm_num
  have hhold := MeasureTheory.integral_mul_norm_le_Lp_mul_Lq
    (μ := μ) (f := F) (g := G) Real.HolderConjugate.two_two (hF2 ▸ hF) (hF2 ▸ hG)
  simp only [Real.norm_eq_abs, ← abs_mul, Real.rpow_two, sq_abs] at hhold
  have hnonneg_lhs : 0 ≤ ∫ p : α, |F p * G p| ∂μ := integral_nonneg fun _ ↦ abs_nonneg _
  have hnonneg_F : 0 ≤ ∫ p : α, F p ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
  have hnonneg_G : 0 ≤ ∫ p : α, G p ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
  have hsq : (∫ p : α, |F p * G p| ∂μ) ^ 2 ≤
      ((∫ p : α, F p ^ 2 ∂μ) ^ (1 / 2 : ℝ) * (∫ p : α, G p ^ 2 ∂μ) ^ (1 / 2 : ℝ)) ^ 2 :=
    pow_le_pow_left₀ hnonneg_lhs hhold 2
  have hsq1 : ((∫ p : α, F p ^ 2 ∂μ) ^ (1 / 2 : ℝ)) ^ 2 = ∫ p : α, F p ^ 2 ∂μ := by
    rw [← Real.rpow_natCast ((∫ p : α, F p ^ 2 ∂μ) ^ (1 / 2 : ℝ)), ← Real.rpow_mul hnonneg_F]
    norm_num
  have hsq2 : ((∫ p : α, G p ^ 2 ∂μ) ^ (1 / 2 : ℝ)) ^ 2 = ∫ p : α, G p ^ 2 ∂μ := by
    rw [← Real.rpow_natCast ((∫ p : α, G p ^ 2 ∂μ) ^ (1 / 2 : ℝ)), ← Real.rpow_mul hnonneg_G]
    norm_num
  rw [mul_pow, hsq1, hsq2] at hsq
  exact hsq

private lemma cauchy_schwarz_sq {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {F G : α → ℝ} (hF : MemLp F 2 μ) (hG : MemLp G 2 μ) :
    (∫ p : α, F p * G p ∂μ) ^ 2 ≤ (∫ p : α, F p ^ 2 ∂μ) * (∫ p : α, G p ^ 2 ∂μ) := by
  have habs : |∫ p : α, F p * G p ∂μ| ≤ ∫ p : α, |F p * G p| ∂μ :=
    abs_integral_le_integral_abs
  have hsq1 : (∫ p : α, F p * G p ∂μ) ^ 2 ≤ (∫ p : α, |F p * G p| ∂μ) ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) habs 2
  exact hsq1.trans (cauchy_schwarz_abs_sq hF hG)

/-- **Theorem 1**: Heisenberg uncertainty principle for random signals in the
LCT domain. Under the unit-energy normalization $\int_\Omega \int_{-\infty}^{+\infty}
|f(t, \eta)|^2\,dt\,dP = 1$ and the regularity/integrability assumptions of Lemma 1 for
$A = \begin{pmatrix} a & b \\ c & d \end{pmatrix} \in \mathrm{SL}(2, \mathbb{R})$ with $b \neq 0$,
$$\mathbb{E}_\eta[\sigma_t^2(\eta)]\,\mathbb{E}_\eta[\sigma_u^2(\eta)] \geq
\frac{b^2}{4} + \left[\int_\Omega\int_{-\infty}^{+\infty}
\left|(t - \mu_t)(a t + b\partial_t\theta(t, \eta) - \mu_u)\right|
\psi^2(t, \eta)\,dt\,dP\right]^2.$$ -/
theorem lct_random_heisenberg_uncertainty {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {A : SL(2, ℝ)} (hb : A 0 1 ≠ 0) (f : ℝ → Ω → ℂ)
    (ψ θ : ℝ → Ω → ℝ)
    (henergy : ∫ η : Ω, ∫ t : ℝ, ‖f t η‖ ^ 2 ∂volume ∂P = 1)
    (hpolar : ∀ (t : ℝ) (η : Ω), f t η = (ψ t η : ℂ) * Complex.exp ((θ t η : ℂ) * Complex.I))
    (hψ_cd : ∀ᵐ η ∂P, ContDiff ℝ 1 (fun t : ℝ ↦ ψ t η))
    (hθ_cd : ∀ᵐ η ∂P, ContDiff ℝ 1 (fun t : ℝ ↦ θ t η))
    (hf_int : ∀ᵐ η ∂P, Integrable (fun t : ℝ ↦ f t η) volume)
    (hf_memLp : ∀ᵐ η ∂P, MemLp (fun t : ℝ ↦ f t η) 2 volume)
    (htf_int : ∀ᵐ η ∂P, Integrable (fun t : ℝ ↦ (t : ℂ) * f t η) volume)
    (htf_memLp : ∀ᵐ η ∂P, MemLp (fun t : ℝ ↦ (t : ℂ) * f t η) 2 volume)
    (hdf_int : ∀ᵐ η ∂P, Integrable (fun t : ℝ ↦ deriv (fun s : ℝ ↦ f s η) t) volume)
    (hdf_memLp : ∀ᵐ η ∂P, MemLp (fun t : ℝ ↦ deriv (fun s : ℝ ↦ f s η) t) 2 volume)
    (htendsto : ∀ᵐ η ∂P, Tendsto (fun t : ℝ ↦ f t η) (cocompact ℝ) (𝓝 0))
    (hF1 : MemLp (fun p : ℝ × Ω ↦ (p.1 - timeMean P f) * ψ p.1 p.2) 2 (volume.prod P))
    (hF2 : MemLp (fun p : ℝ × Ω ↦ deriv (fun s : ℝ ↦ ψ s p.2) p.1) 2 (volume.prod P))
    (hF3 : MemLp (fun p : ℝ × Ω ↦
      (A 0 0 * p.1 + A 0 1 * deriv (fun s : ℝ ↦ θ s p.2) p.1 - lctFreqMean P A f) * ψ p.1 p.2)
      2 (volume.prod P)) :
    expectedTimeDurationSq P f * expectedLCTFreqDurationSq P A f ≥
      A 0 1 ^ 2 / 4 +
        (∫ η : Ω, ∫ t : ℝ,
          |(t - timeMean P f) *
            (A 0 0 * t + A 0 1 * deriv (fun s ↦ θ s η) t - lctFreqMean P A f)| *
            ψ t η ^ 2 ∂volume ∂P) ^ 2 := by
  let μ : Measure (ℝ × Ω) := volume.prod P
  let F₁ : ℝ × Ω → ℝ := fun p ↦ (p.1 - timeMean P f) * ψ p.1 p.2
  let F₂ : ℝ × Ω → ℝ := fun p ↦ deriv (fun s : ℝ ↦ ψ s p.2) p.1
  let F₃ : ℝ × Ω → ℝ := fun p ↦
    (A 0 0 * p.1 + A 0 1 * deriv (fun s : ℝ ↦ θ s p.2) p.1 - lctFreqMean P A f) * ψ p.1 p.2
  have hF1_sq_int : Integrable (fun p : ℝ × Ω ↦ F₁ p ^ 2) μ := by
    simpa [F₁, Real.norm_eq_abs, sq_abs] using
      (memLp_two_iff_integrable_sq hF1.aestronglyMeasurable).mp hF1
  have hF2_sq_int : Integrable (fun p : ℝ × Ω ↦ F₂ p ^ 2) μ := by
    simpa [F₂, Real.norm_eq_abs, sq_abs] using
      (memLp_two_iff_integrable_sq hF2.aestronglyMeasurable).mp hF2
  have hF3_sq_int : Integrable (fun p : ℝ × Ω ↦ F₃ p ^ 2) μ := by
    simpa [F₃, Real.norm_eq_abs, sq_abs] using
      (memLp_two_iff_integrable_sq hF3.aestronglyMeasurable).mp hF3
  have hnorm_sq : ∀ (t : ℝ) (η : Ω), ‖f t η‖ ^ 2 = ψ t η ^ 2 := fun t η ↦ by
    rw [hpolar t η, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
      Real.norm_eq_abs, sq_abs]
  have hEt : expectedTimeDurationSq P f = ∫ p : ℝ × Ω, F₁ p ^ 2 ∂μ := by
    rw [expectedTimeDurationSq_def, integral_prod_symm _ hF1_sq_int]
    refine integral_congr_ae (.of_forall fun η ↦ ?_)
    rw [timeDurationSq_def]
    refine integral_congr_ae (.of_forall fun t ↦ ?_)
    dsimp only [F₁]
    rw [hnorm_sq t η]
    ring
  have hEu : expectedLCTFreqDurationSq P A f =
      (∫ p : ℝ × Ω, F₃ p ^ 2 ∂μ) + A 0 1 ^ 2 * ∫ p : ℝ × Ω, F₂ p ^ 2 ∂μ := by
    have hae : (fun η : Ω ↦ lctFreqDurationSq P A f η) =ᵐ[P]
        fun η : Ω ↦ (∫ t : ℝ, F₃ (t, η) ^ 2) + A 0 1 ^ 2 * ∫ t : ℝ, F₂ (t, η) ^ 2 := by
      filter_upwards [hψ_cd, hθ_cd, hf_int, hf_memLp, htf_int, htf_memLp, hdf_int, hdf_memLp,
        htendsto] with η h1 h2 h3 h4 h5 h6 h7 h8 h9
      rw [lctFreqDurationSq_eq P hb f ψ θ η (fun t ↦ hpolar t η) h1 h2 h3 h4 h5 h6 h7 h8 h9]
      congr 1
      refine integral_congr_ae (.of_forall fun t ↦ ?_)
      dsimp only [F₃]
      ring
    rw [expectedLCTFreqDurationSq_def, integral_congr_ae hae,
      integral_add hF3_sq_int.integral_prod_right (hF2_sq_int.integral_prod_right.const_mul _),
      integral_const_mul, integral_prod_symm _ hF3_sq_int, integral_prod_symm _ hF2_sq_int]
  have hF1F2_int : Integrable (fun p : ℝ × Ω ↦ F₁ p * F₂ p) μ := hF1.integrable_mul hF2
  have hibp_prod : ∫ p : ℝ × Ω, F₁ p * F₂ p ∂μ = -(1 / 2 : ℝ) := by
    rw [integral_prod_symm _ hF1F2_int]
    have hae : (fun η : Ω ↦ ∫ t : ℝ, F₁ (t, η) * F₂ (t, η)) =ᵐ[P]
        fun η : Ω ↦ -(1 / 2 : ℝ) * ∫ t : ℝ, ‖f t η‖ ^ 2 := by
      filter_upwards [hψ_cd, hθ_cd, hf_memLp, htf_memLp, hdf_memLp] with η h1 h2 h3 h4 h5
      have hsub := integral_sub_mean_mul_psi_mul_deriv_psi (timeMean P f)
        (fun t ↦ hpolar t η) h1 h2 h3 h4 h5
      have hpt : (fun t : ℝ ↦ F₁ (t, η) * F₂ (t, η)) =
          fun t : ℝ ↦ (t - timeMean P f) * ψ t η * deriv (fun s ↦ ψ s η) t := by
        funext t
        dsimp only [F₁, F₂]
      rw [hpt, hsub]
      congr 1
      refine integral_congr_ae (.of_forall fun t ↦ ?_)
      dsimp only
      rw [hnorm_sq t η]
    rw [integral_congr_ae hae, integral_const_mul, henergy, mul_one]
  have hcs1 : A 0 1 ^ 2 * ((∫ p : ℝ × Ω, F₁ p ^ 2 ∂μ) * (∫ p : ℝ × Ω, F₂ p ^ 2 ∂μ)) ≥
      A 0 1 ^ 2 / 4 := by
    have h1 := cauchy_schwarz_sq hF1 hF2
    rw [hibp_prod] at h1
    have h2 : (-(1 / 2 : ℝ)) ^ 2 = 1 / 4 := by norm_num
    rw [h2] at h1
    nlinarith [sq_nonneg (A 0 1)]
  have hF1F3_abs_int : Integrable (fun p : ℝ × Ω ↦ |F₁ p * F₃ p|) μ :=
    (hF1.integrable_mul hF3).norm
  have hcs2 : (∫ p : ℝ × Ω, F₁ p ^ 2 ∂μ) * (∫ p : ℝ × Ω, F₃ p ^ 2 ∂μ) ≥
      (∫ η : Ω, ∫ t : ℝ,
        |(t - timeMean P f) *
          (A 0 0 * t + A 0 1 * deriv (fun s ↦ θ s η) t - lctFreqMean P A f)| *
          ψ t η ^ 2 ∂volume ∂P) ^ 2 := by
    have h1 := cauchy_schwarz_abs_sq hF1 hF3
    have hfub : ∫ p : ℝ × Ω, |F₁ p * F₃ p| ∂μ =
        ∫ η : Ω, ∫ t : ℝ,
          |(t - timeMean P f) *
            (A 0 0 * t + A 0 1 * deriv (fun s ↦ θ s η) t - lctFreqMean P A f)| *
            ψ t η ^ 2 ∂volume ∂P := by
      rw [integral_prod_symm _ hF1F3_abs_int]
      refine integral_congr_ae (.of_forall fun η ↦ ?_)
      refine integral_congr_ae (.of_forall fun t ↦ ?_)
      dsimp only [F₁, F₃]
      have hrearr :
          ((t - timeMean P f) * ψ t η) *
            ((A 0 0 * t + A 0 1 * deriv (fun s ↦ θ s η) t - lctFreqMean P A f) * ψ t η) =
          ((t - timeMean P f) *
            (A 0 0 * t + A 0 1 * deriv (fun s ↦ θ s η) t - lctFreqMean P A f)) * ψ t η ^ 2 := by
        ring
      rw [hrearr, abs_mul, abs_of_nonneg (sq_nonneg (ψ t η))]
    rw [hfub] at h1
    exact h1
  rw [ge_iff_le, hEt, hEu]
  linarith

/-- **Corollary 2** (line 768): Heisenberg uncertainty principle for random signals in the
fractional Fourier transform domain for `sin α ≠ 0`. -/
theorem frft_random_heisenberg_uncertainty {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {α : ℝ} (hα : Real.sin α ≠ 0) (f : ℝ → Ω → ℂ)
    (ψ θ : ℝ → Ω → ℝ)
    (henergy : ∫ η : Ω, ∫ t : ℝ, ‖f t η‖ ^ 2 ∂volume ∂P = 1)
    (hpolar : ∀ (t : ℝ) (η : Ω), f t η = (ψ t η : ℂ) * Complex.exp ((θ t η : ℂ) * Complex.I))
    (hψ_cd : ∀ᵐ η ∂P, ContDiff ℝ 1 (fun t : ℝ ↦ ψ t η))
    (hθ_cd : ∀ᵐ η ∂P, ContDiff ℝ 1 (fun t : ℝ ↦ θ t η))
    (hf_int : ∀ᵐ η ∂P, Integrable (fun t : ℝ ↦ f t η) volume)
    (hf_memLp : ∀ᵐ η ∂P, MemLp (fun t : ℝ ↦ f t η) 2 volume)
    (htf_int : ∀ᵐ η ∂P, Integrable (fun t : ℝ ↦ (t : ℂ) * f t η) volume)
    (htf_memLp : ∀ᵐ η ∂P, MemLp (fun t : ℝ ↦ (t : ℂ) * f t η) 2 volume)
    (hdf_int : ∀ᵐ η ∂P, Integrable (fun t : ℝ ↦ deriv (fun s : ℝ ↦ f s η) t) volume)
    (hdf_memLp : ∀ᵐ η ∂P, MemLp (fun t : ℝ ↦ deriv (fun s : ℝ ↦ f s η) t) 2 volume)
    (htendsto : ∀ᵐ η ∂P, Tendsto (fun t : ℝ ↦ f t η) (cocompact ℝ) (𝓝 0))
    (hF1 : MemLp (fun p : ℝ × Ω ↦ (p.1 - timeMean P f) * ψ p.1 p.2) 2 (volume.prod P))
    (hF2 : MemLp (fun p : ℝ × Ω ↦ deriv (fun s : ℝ ↦ ψ s p.2) p.1) 2 (volume.prod P))
    (hF3 : MemLp (fun p : ℝ × Ω ↦
      (p.1 * Real.cos α + Real.sin α * deriv (fun s : ℝ ↦ θ s p.2) p.1 - frftFreqMean P α f) *
        ψ p.1 p.2) 2 (volume.prod P)) :
    expectedTimeDurationSq P f * expectedFrFTFreqDurationSq P α f ≥
      Real.sin α ^ 2 / 4 +
        (∫ η : Ω, ∫ t : ℝ,
          |(t - timeMean P f) *
            (t * Real.cos α + Real.sin α * deriv (fun s ↦ θ s η) t - frftFreqMean P α f)| *
            ψ t η ^ 2 ∂volume ∂P) ^ 2 := by
  have hb : (Matrix.SpecialLinearGroup.rotation α) 0 1 ≠ 0 := by
    simpa [Matrix.SpecialLinearGroup.coe_rotation] using hα
  have hF3' : MemLp (fun p : ℝ × Ω ↦
      ((Matrix.SpecialLinearGroup.rotation α) 0 0 * p.1 +
        (Matrix.SpecialLinearGroup.rotation α) 0 1 * deriv (fun s : ℝ ↦ θ s p.2) p.1 -
        lctFreqMean P (Matrix.SpecialLinearGroup.rotation α) f) * ψ p.1 p.2)
      2 (volume.prod P) := by
    have hfn :
        (fun p : ℝ × Ω ↦
          ((Matrix.SpecialLinearGroup.rotation α) 0 0 * p.1 +
            (Matrix.SpecialLinearGroup.rotation α) 0 1 * deriv (fun s : ℝ ↦ θ s p.2) p.1 -
            lctFreqMean P (Matrix.SpecialLinearGroup.rotation α) f) * ψ p.1 p.2) =
        (fun p : ℝ × Ω ↦
          (p.1 * Real.cos α + Real.sin α * deriv (fun s : ℝ ↦ θ s p.2) p.1 -
            frftFreqMean P α f) * ψ p.1 p.2) := by
      funext p
      simp only [Matrix.SpecialLinearGroup.coe_rotation, Matrix.of_apply, Matrix.cons_val',
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        frftFreqMean_eq_lctFreqMean P hα]
      ring
    rw [hfn]
    exact hF3
  have hmain := lct_random_heisenberg_uncertainty P hb f ψ θ henergy hpolar hψ_cd hθ_cd hf_int
    hf_memLp htf_int htf_memLp hdf_int hdf_memLp htendsto hF1 hF2 hF3'
  rw [expectedFrFTFreqDurationSq_eq_expectedLCTFreqDurationSq P hα,
    frftFreqMean_eq_lctFreqMean P hα]
  convert hmain using 4
  · simp [Matrix.SpecialLinearGroup.coe_rotation]
  · simp [Matrix.SpecialLinearGroup.coe_rotation, mul_comm (Real.cos α)]

/-- **Fourier HUP specialization** (line 803, `\eqref{HUPFT}`): specializing Theorem 1 to
`A = Matrix.SpecialLinearGroup.fourierMatrix` yields
$$\mathbb{E}_\eta[\sigma_t^2(\eta)]\,\mathbb{E}_\eta[\sigma_\xi^2(\eta)] \geq
\frac{1}{4} + \left[\int_\Omega\int_{-\infty}^{+\infty}
\left|(t - \mu_t)\left(\frac{\partial\theta(t, \eta)}{\partial t} - \mu_\xi\right)\right|
\psi^2(t, \eta)\,dt\,dP\right]^2.$$ -/
theorem fourier_random_heisenberg_uncertainty {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (f : ℝ → Ω → ℂ) (ψ θ : ℝ → Ω → ℝ)
    (henergy : ∫ η : Ω, ∫ t : ℝ, ‖f t η‖ ^ 2 ∂volume ∂P = 1)
    (hpolar : ∀ (t : ℝ) (η : Ω), f t η = (ψ t η : ℂ) * Complex.exp ((θ t η : ℂ) * Complex.I))
    (hψ_cd : ∀ᵐ η ∂P, ContDiff ℝ 1 (fun t : ℝ ↦ ψ t η))
    (hθ_cd : ∀ᵐ η ∂P, ContDiff ℝ 1 (fun t : ℝ ↦ θ t η))
    (hf_int : ∀ᵐ η ∂P, Integrable (fun t : ℝ ↦ f t η) volume)
    (hf_memLp : ∀ᵐ η ∂P, MemLp (fun t : ℝ ↦ f t η) 2 volume)
    (htf_int : ∀ᵐ η ∂P, Integrable (fun t : ℝ ↦ (t : ℂ) * f t η) volume)
    (htf_memLp : ∀ᵐ η ∂P, MemLp (fun t : ℝ ↦ (t : ℂ) * f t η) 2 volume)
    (hdf_int : ∀ᵐ η ∂P, Integrable (fun t : ℝ ↦ deriv (fun s : ℝ ↦ f s η) t) volume)
    (hdf_memLp : ∀ᵐ η ∂P, MemLp (fun t : ℝ ↦ deriv (fun s : ℝ ↦ f s η) t) 2 volume)
    (htendsto : ∀ᵐ η ∂P, Tendsto (fun t : ℝ ↦ f t η) (cocompact ℝ) (𝓝 0))
    (hF1 : MemLp (fun p : ℝ × Ω ↦ (p.1 - timeMean P f) * ψ p.1 p.2) 2 (volume.prod P))
    (hF2 : MemLp (fun p : ℝ × Ω ↦ deriv (fun s : ℝ ↦ ψ s p.2) p.1) 2 (volume.prod P))
    (hF3 : MemLp (fun p : ℝ × Ω ↦
      (deriv (fun s : ℝ ↦ θ s p.2) p.1 - fourierFreqMean P f) * ψ p.1 p.2) 2 (volume.prod P)) :
    expectedTimeDurationSq P f * expectedFourierFreqDurationSq P f ≥
      1 / 4 +
        (∫ η : Ω, ∫ t : ℝ,
          |(t - timeMean P f) * (deriv (fun s ↦ θ s η) t - fourierFreqMean P f)| *
            ψ t η ^ 2 ∂volume ∂P) ^ 2 := by
  have hb : Matrix.SpecialLinearGroup.fourierMatrix 0 1 ≠ 0 := by
    rw [Matrix.SpecialLinearGroup.fourierMatrix_apply_zero_one]
    exact one_ne_zero
  have hF3' : MemLp (fun p : ℝ × Ω ↦
      (Matrix.SpecialLinearGroup.fourierMatrix 0 0 * p.1 +
        Matrix.SpecialLinearGroup.fourierMatrix 0 1 * deriv (fun s : ℝ ↦ θ s p.2) p.1 -
        lctFreqMean P Matrix.SpecialLinearGroup.fourierMatrix f) * ψ p.1 p.2)
      2 (volume.prod P) := by
    have hfn :
        (fun p : ℝ × Ω ↦
          (Matrix.SpecialLinearGroup.fourierMatrix 0 0 * p.1 +
            Matrix.SpecialLinearGroup.fourierMatrix 0 1 * deriv (fun s : ℝ ↦ θ s p.2) p.1 -
            lctFreqMean P Matrix.SpecialLinearGroup.fourierMatrix f) * ψ p.1 p.2) =
        (fun p : ℝ × Ω ↦
          (deriv (fun s : ℝ ↦ θ s p.2) p.1 - fourierFreqMean P f) * ψ p.1 p.2) := by
      funext p
      simp [fourierFreqMean_eq_lctFreqMean]
    rw [hfn]
    exact hF3
  have hmain := lct_random_heisenberg_uncertainty P hb f ψ θ henergy hpolar hψ_cd hθ_cd hf_int
    hf_memLp htf_int htf_memLp hdf_int hdf_memLp htendsto hF1 hF2 hF3'
  rw [expectedFourierFreqDurationSq_eq_expectedLCTFreqDurationSq, fourierFreqMean_eq_lctFreqMean]
  convert hmain using 4 <;> simp

end RandomLCTHeisenberg

/-! ### Joint non-vacuity witness on a modulated Gaussian random signal -/

section NonVacuityWitness

private lemma integrable_pow_mul_exp_neg_mul_sq {b : ℝ} (hb : 0 < b) (n : ℕ) :
    Integrable (fun t : ℝ ↦ |t| ^ n * Real.exp (-b * t ^ 2)) volume := by
  have hn : (-1 : ℝ) < (n : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hpos : IntegrableOn (fun t : ℝ ↦ |t| ^ n * Real.exp (-b * t ^ 2)) (Set.Ioi 0) volume := by
    refine (integrableOn_rpow_mul_exp_neg_mul_sq hb hn).congr_fun (fun t ht ↦ ?_) measurableSet_Ioi
    dsimp only
    rw [abs_of_pos ht, Real.rpow_natCast]
  have hio : IntegrableOn (fun t : ℝ ↦ |t| ^ n * Real.exp (-b * t ^ 2)) (Set.Iio 0) volume := by
    rw [← (Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
      (Homeomorph.neg ℝ).measurableEmbedding]
    simpa [Function.comp_def, abs_neg, neg_sq, Set.neg_preimage, Set.neg_Iio, neg_zero] using hpos
  have hneg : IntegrableOn (fun t : ℝ ↦ |t| ^ n * Real.exp (-b * t ^ 2)) (Set.Iic 0) volume := by
    rw [← Set.Iio_union_right]
    exact hio.union (integrableOn_singleton (by simp) (by simp))
  rw [← integrableOn_univ, ← Set.Iic_union_Ioi, integrableOn_union]
  exact ⟨hneg, hpos⟩

private lemma memLp_two_of_bound_gaussian {g : ℝ → ℂ} (hg_cont : Continuous g) (C₁ C₂ : ℝ)
    (hbound : ∀ t : ℝ, ‖g t‖ ≤ C₁ * Real.exp (-(t ^ 2 / 2)) + C₂ * |t| * Real.exp (-(t ^ 2 / 2))) :
    MemLp g 2 volume := by
  have hint0 : Integrable (fun t : ℝ ↦ |t| ^ 0 * Real.exp (-1 * t ^ 2)) volume :=
    integrable_pow_mul_exp_neg_mul_sq zero_lt_one 0
  have hint2 : Integrable (fun t : ℝ ↦ |t| ^ 2 * Real.exp (-1 * t ^ 2)) volume :=
    integrable_pow_mul_exp_neg_mul_sq zero_lt_one 2
  have hdom : Integrable (fun t : ℝ ↦
      (2 * C₁ ^ 2) * (|t| ^ 0 * Real.exp (-1 * t ^ 2)) +
        (2 * C₂ ^ 2) * (|t| ^ 2 * Real.exp (-1 * t ^ 2))) volume :=
    (hint0.const_mul _).add (hint2.const_mul _)
  have hint_sq : Integrable (fun t : ℝ ↦ ‖g t‖ ^ 2) volume := by
    refine hdom.mono' (hg_cont.norm.pow 2).aestronglyMeasurable (.of_forall fun t ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have hb := hbound t
    have hsq1 : ‖g t‖ ^ 2 ≤
        (C₁ * Real.exp (-(t ^ 2 / 2)) + C₂ * |t| * Real.exp (-(t ^ 2 / 2))) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hb 2
    have hexp_sq : (Real.exp (-(t ^ 2 / 2))) ^ 2 = Real.exp (-1 * t ^ 2) := by
      rw [← Real.exp_nat_mul]
      congr 1
      push_cast
      ring
    have hsq2 : (C₁ * Real.exp (-(t ^ 2 / 2)) + C₂ * |t| * Real.exp (-(t ^ 2 / 2))) ^ 2 ≤
        2 * (C₁ * Real.exp (-(t ^ 2 / 2))) ^ 2 + 2 * (C₂ * |t| * Real.exp (-(t ^ 2 / 2))) ^ 2 := by
      nlinarith [sq_nonneg (C₁ * Real.exp (-(t ^ 2 / 2)) - C₂ * |t| * Real.exp (-(t ^ 2 / 2)))]
    calc ‖g t‖ ^ 2
        ≤ 2 * (C₁ * Real.exp (-(t ^ 2 / 2))) ^ 2 +
            2 * (C₂ * |t| * Real.exp (-(t ^ 2 / 2))) ^ 2 := hsq1.trans hsq2
      _ = (2 * C₁ ^ 2) * (|t| ^ 0 * Real.exp (-1 * t ^ 2)) +
            (2 * C₂ ^ 2) * (|t| ^ 2 * Real.exp (-1 * t ^ 2)) := by
          simp only [pow_zero, one_mul, mul_pow, hexp_sq]
          ring
  have hnorm_memLp : MemLp (fun t : ℝ ↦ ‖g t‖) 2 volume :=
    (memLp_two_iff_integrable_sq
      (f := fun t : ℝ ↦ ‖g t‖) hg_cont.norm.aestronglyMeasurable).mpr hint_sq
  refine hnorm_memLp.mono hg_cont.aestronglyMeasurable (.of_forall fun t ↦ ?_)
  rw [Real.norm_of_nonneg (norm_nonneg _)]

private lemma memLp_two_real_of_bound_gaussian {g : ℝ → ℝ} (hg_cont : Continuous g) (C₁ C₂ : ℝ)
    (hbound : ∀ t : ℝ, |g t| ≤ C₁ * Real.exp (-(t ^ 2 / 2)) + C₂ * |t| * Real.exp (-(t ^ 2 / 2))) :
    MemLp g 2 volume := by
  have hc : MemLp (fun t : ℝ ↦ (g t : ℂ)) 2 volume :=
    memLp_two_of_bound_gaussian (Complex.continuous_ofReal.comp hg_cont) C₁ C₂ fun t ↦ by
      rw [Complex.norm_real, Real.norm_eq_abs]
      exact hbound t
  refine hc.norm.mono hg_cont.aestronglyMeasurable (.of_forall fun t ↦ ?_)
  rw [Complex.norm_real, norm_norm]

/-- Joint non-vacuity witness for `lct_random_heisenberg_uncertainty`: over `Ω = Bool` equipped
with the uniform probability measure `P = (1/2) δ_true + (1/2) δ_false`, the normalized
chirp-modulated Gaussian random signal
`f(t, η) = π^{-1/4} exp(-t²/2) exp(i (if η then t else -t))` satisfies every hypothesis of
`lct_random_heisenberg_uncertainty` for every `A : SL(2, ℝ)` with `A 0 1 ≠ 0`. -/
theorem exists_gaussian_random_signal_hup {A : SL(2, ℝ)} (hb : A 0 1 ≠ 0) :
    let P : Measure Bool :=
      (1 / 2 : ℝ≥0∞) • Measure.dirac true + (1 / 2 : ℝ≥0∞) • Measure.dirac false
    let ψ : ℝ → Bool → ℝ := fun t _ ↦ Real.pi ^ (-(1 / 4 : ℝ)) * Real.exp (-(t ^ 2 / 2))
    let θ : ℝ → Bool → ℝ := fun t η ↦ if η then t else -t
    let f : ℝ → Bool → ℂ := fun t η ↦
      (Real.pi ^ (-(1 / 4 : ℝ)) : ℝ) * Complex.exp (-((t ^ 2 / 2 : ℝ) : ℂ)) *
        Complex.exp (((if η then t else -t : ℝ) : ℂ) * Complex.I)
    IsProbabilityMeasure P ∧
    (∫ η : Bool, ∫ t : ℝ, ‖f t η‖ ^ 2 ∂volume ∂P = 1) ∧
    (∀ t η, f t η = (ψ t η : ℂ) * Complex.exp ((θ t η : ℂ) * Complex.I)) ∧
    expectedTimeDurationSq P f * expectedLCTFreqDurationSq P A f ≥
      A 0 1 ^ 2 / 4 +
        (∫ η : Bool, ∫ t : ℝ,
          |(t - timeMean P f) *
            (A 0 0 * t + A 0 1 * deriv (fun s ↦ θ s η) t - lctFreqMean P A f)| *
            ψ t η ^ 2 ∂volume ∂P) ^ 2 := by
  intro P ψ θ f
  have hP_prob : IsProbabilityMeasure P := by
    refine ⟨?_⟩
    simp only [P, add_apply, smul_apply, Measure.dirac_apply' _ MeasurableSet.univ,
      Set.mem_univ, Set.indicator_of_mem, Pi.one_apply, smul_eq_mul, mul_one]
    exact ENNReal.add_halves 1
  have hpolar : ∀ t η, f t η = (ψ t η : ℂ) * Complex.exp ((θ t η : ℂ) * Complex.I) := fun t η ↦ by
    dsimp only [f, ψ, θ]
    rw [Complex.ofReal_mul, Complex.ofReal_exp, Complex.ofReal_neg, Complex.ofReal_div,
      Complex.ofReal_pow, Complex.ofReal_ofNat]
  have hψ_cd : ∀ η : Bool, ContDiff ℝ 1 (fun t : ℝ ↦ ψ t η) := fun _ ↦ by
    dsimp only [ψ]
    fun_prop
  have hθ_cd : ∀ η : Bool, ContDiff ℝ 1 (fun t : ℝ ↦ θ t η) := fun η ↦ by
    cases η
    · change ContDiff ℝ 1 (fun t : ℝ ↦ -t)
      fun_prop
    · change ContDiff ℝ 1 (fun t : ℝ ↦ t)
      fun_prop
  have hψ_deriv : ∀ t (η : Bool), deriv (fun s : ℝ ↦ ψ s η) t = -t * ψ t η := fun t _ ↦ by
    have hd : HasDerivAt (fun s : ℝ ↦ ψ s true) (-t * ψ t true) t := by
      dsimp only [ψ]
      have h1 : HasDerivAt (fun s : ℝ ↦ -(s ^ 2 / 2)) (-t) t := by
        convert ((hasDerivAt_pow 2 t).div_const 2).neg using 1
        ring
      convert (h1.exp.const_mul (Real.pi ^ (-(1 / 4 : ℝ)))) using 1
      ring
    exact hd.deriv
  have hθ_deriv : ∀ t (η : Bool), deriv (fun s : ℝ ↦ θ s η) t = if η then 1 else -1 := by
    intro t η
    cases η
    · change deriv (fun s : ℝ ↦ -s) t = -1
      exact (hasDerivAt_id t).neg.deriv
    · change deriv (fun s : ℝ ↦ s) t = 1
      exact (hasDerivAt_id t).deriv
  let c : ℝ := Real.pi ^ (-(1 / 4 : ℝ))
  have hc_pos : 0 < c := Real.rpow_pos_of_pos Real.pi_pos _
  have hnorm_f : ∀ t (η : Bool), ‖f t η‖ = c * Real.exp (-(t ^ 2 / 2)) := fun t η ↦ by
    rw [hpolar t η, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos (mul_pos hc_pos (Real.exp_pos _))]
  have hfib_energy : ∀ η : Bool, ∫ t : ℝ, ‖f t η‖ ^ 2 = 1 := fun η ↦ by
    have heq : (fun t : ℝ ↦ ‖f t η‖ ^ 2) =
        fun t : ℝ ↦ Real.pi ^ (-(1 / 2 : ℝ)) * Real.exp (-1 * t ^ 2) := by
      funext t
      have hexp_sq : (Real.exp (-(t ^ 2 / 2))) ^ 2 = Real.exp (-1 * t ^ 2) := by
        rw [← Real.exp_nat_mul]
        congr 1
        push_cast
        ring
      have hc2 : c ^ 2 = Real.pi ^ (-(1 / 2 : ℝ)) := by
        dsimp only [c]
        rw [← Real.rpow_natCast, ← Real.rpow_mul Real.pi_pos.le]
        congr 1
        norm_num
      rw [hnorm_f t η, mul_pow, hexp_sq, hc2]
    rw [heq, integral_const_mul, integral_gaussian 1, div_one, Real.sqrt_eq_rpow,
      ← Real.rpow_add Real.pi_pos, neg_add_cancel, Real.rpow_zero]
  have hint_P : ∀ g : Bool → ℝ, ∫ η : Bool, g η ∂P = (1 / 2 : ℝ) * g true + (1 / 2 : ℝ) * g false :=
    fun g ↦ by
      have hf1 : Integrable g ((1 / 2 : ℝ≥0∞) • Measure.dirac true) :=
        (integrable_dirac (by simp)).smul_measure (by norm_num)
      have hf2 : Integrable g ((1 / 2 : ℝ≥0∞) • Measure.dirac false) :=
        (integrable_dirac (by simp)).smul_measure (by norm_num)
      simp only [P, integral_add_measure hf1 hf2, integral_smul_measure, integral_dirac,
        ENNReal.toReal_ofNat, ENNReal.toReal_div, ENNReal.toReal_one, smul_eq_mul]
  have henergy : ∫ η : Bool, ∫ t : ℝ, ‖f t η‖ ^ 2 ∂volume ∂P = 1 := by
    simp_rw [hfib_energy]
    rw [hint_P]
    norm_num
  have hcont_f : ∀ η : Bool, Continuous (fun t : ℝ ↦ f t η) := fun η ↦ by
    have heq : (fun t : ℝ ↦ f t η) =
        fun t : ℝ ↦ (ψ t η : ℂ) * Complex.exp ((θ t η : ℂ) * Complex.I) :=
      funext fun t ↦ hpolar t η
    rw [heq]
    fun_prop
  have hf_int : ∀ η : Bool, Integrable (fun t : ℝ ↦ f t η) volume := fun η ↦ by
    have hdom := (integrable_pow_mul_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2) 0).const_mul c
    refine hdom.mono' (hcont_f η).aestronglyMeasurable (.of_forall fun t ↦ ?_)
    rw [hnorm_f t η]
    have hhalf : -(1 / 2 : ℝ) * t ^ 2 = -(t ^ 2 / 2) := by ring
    simp only [pow_zero, one_mul, hhalf]
    exact le_rfl
  have hf_memLp : ∀ η : Bool, MemLp (fun t : ℝ ↦ f t η) 2 volume := fun η ↦
    memLp_two_of_bound_gaussian (hcont_f η) c 0 fun t ↦ by
      rw [hnorm_f t η]
      simp
  have hcont_tf : ∀ η : Bool, Continuous (fun t : ℝ ↦ (t : ℂ) * f t η) := fun η ↦
    Complex.continuous_ofReal.mul (hcont_f η)
  have htf_int : ∀ η : Bool, Integrable (fun t : ℝ ↦ (t : ℂ) * f t η) volume := fun η ↦ by
    have hdom := (integrable_pow_mul_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2) 1).const_mul c
    refine hdom.mono' (hcont_tf η).aestronglyMeasurable (.of_forall fun t ↦ ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, hnorm_f t η]
    have hhalf : -(1 / 2 : ℝ) * t ^ 2 = -(t ^ 2 / 2) := by ring
    simp only [pow_one, hhalf]
    linarith [mul_nonneg (abs_nonneg t) (mul_pos hc_pos (Real.exp_pos (-(t ^ 2 / 2)))).le]
  have htf_memLp : ∀ η : Bool, MemLp (fun t : ℝ ↦ (t : ℂ) * f t η) 2 volume := fun η ↦
    memLp_two_of_bound_gaussian (hcont_tf η) 0 c fun t ↦ by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, hnorm_f t η]
      simp only [zero_mul, zero_add]
      linarith [mul_nonneg (abs_nonneg t) (mul_pos hc_pos (Real.exp_pos (-(t ^ 2 / 2)))).le]
  have hdf_eq : ∀ η : Bool, (fun t : ℝ ↦ deriv (fun s : ℝ ↦ f s η) t) =
      fun t : ℝ ↦
        ((-t + (if η then (1 : ℝ) else -1) * Complex.I) : ℂ) * f t η := fun η ↦ by
    funext t
    have heq : (fun s : ℝ ↦ f s η) =
        fun s : ℝ ↦ (ψ s η : ℂ) * Complex.exp ((θ s η : ℂ) * Complex.I) :=
      funext fun s ↦ hpolar s η
    rw [heq, deriv_polar ((hψ_cd η).differentiable one_ne_zero)
      ((hθ_cd η).differentiable one_ne_zero) t,
      hψ_deriv t η, hθ_deriv t η, hpolar t η]
    dsimp only [ψ, θ]
    push_cast
    ring
  have hdf_int : ∀ η : Bool, Integrable (fun t : ℝ ↦ deriv (fun s : ℝ ↦ f s η) t) volume :=
    fun η ↦ by
      rw [hdf_eq η]
      have heq : (fun t : ℝ ↦ ((-t + (if η then (1 : ℝ) else -1) * Complex.I) : ℂ) * f t η) =
          fun t : ℝ ↦ -((t : ℂ) * f t η) +
            (((if η then (1 : ℝ) else -1) : ℂ) * Complex.I) * f t η := by
        funext t
        cases η <;> simp <;> ring
      rw [heq]
      exact (htf_int η).neg.add ((hf_int η).const_mul _)
  have hdf_memLp : ∀ η : Bool, MemLp (fun t : ℝ ↦ deriv (fun s : ℝ ↦ f s η) t) 2 volume :=
    fun η ↦ by
      rw [hdf_eq η]
      have heq : (fun t : ℝ ↦ ((-t + (if η then (1 : ℝ) else -1) * Complex.I) : ℂ) * f t η) =
          fun t : ℝ ↦ -((t : ℂ) * f t η) +
            (((if η then (1 : ℝ) else -1) : ℂ) * Complex.I) * f t η := by
        funext t
        cases η <;> simp <;> ring
      rw [heq]
      exact (htf_memLp η).neg.add ((hf_memLp η).const_mul _)
  have htendsto : ∀ η : Bool, Tendsto (fun t : ℝ ↦ f t η) (cocompact ℝ) (𝓝 0) := fun η ↦ by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hnorm : (fun t : ℝ ↦ ‖f t η‖) = fun t : ℝ ↦ c * Real.exp (-(t ^ 2 / 2)) :=
      funext fun t ↦ hnorm_f t η
    rw [hnorm]
    have hsq_top : Tendsto (fun t : ℝ ↦ t ^ 2) (cocompact ℝ) atTop := by
      have heq : (fun t : ℝ ↦ t ^ 2) = fun t : ℝ ↦ ‖t‖ ^ 2 := by
        funext t
        rw [Real.norm_eq_abs, sq_abs]
      rw [heq]
      exact (tendsto_pow_atTop two_ne_zero).comp tendsto_norm_cocompact_atTop
    have hhalf_top : Tendsto (fun t : ℝ ↦ t ^ 2 / 2) (cocompact ℝ) atTop := by
      have heq : (fun t : ℝ ↦ t ^ 2 / 2) = fun t : ℝ ↦ t ^ 2 * (2⁻¹ : ℝ) := by
        funext t; rw [div_eq_mul_inv]
      rw [heq]
      exact hsq_top.atTop_mul_const (by norm_num : (0 : ℝ) < 2⁻¹)
    have hlim : Tendsto (fun t : ℝ ↦ -(t ^ 2 / 2)) (cocompact ℝ) atBot :=
      tendsto_neg_atTop_atBot.comp hhalf_top
    simpa using (Real.tendsto_exp_atBot.comp hlim).const_mul c
  have hprod_memLp : ∀ (G : ℝ → Bool → ℝ),
      (∀ η : Bool, Continuous (fun t : ℝ ↦ G t η)) →
      (∀ η : Bool, MemLp (fun t : ℝ ↦ G t η) 2 volume) →
      MemLp (fun p : ℝ × Bool ↦ G p.1 p.2) 2 (volume.prod P) := by
    intro G hG_cont hG_memLp
    have hcont : Continuous (fun p : ℝ × Bool ↦ G p.1 p.2) := by
      rw [continuous_iff_continuousAt]
      rintro ⟨t, η⟩
      have hopen : IsOpen ((Prod.snd : ℝ × Bool → Bool) ⁻¹' ({η} : Set Bool)) :=
        continuous_snd.isOpen_preimage _ (isOpen_discrete _)
      have hev : (fun p : ℝ × Bool ↦ G p.1 p.2) =ᶠ[𝓝 (t, η)] fun p : ℝ × Bool ↦ G p.1 η :=
        Filter.eventuallyEq_of_mem (hopen.mem_nhds rfl) fun p hp ↦ by
          rw [Set.mem_preimage, Set.mem_singleton_iff] at hp
          rw [hp]
      exact ((hG_cont η).continuousAt.comp continuous_fst.continuousAt).congr_of_eventuallyEq hev
    have hcont_sq : Continuous (fun p : ℝ × Bool ↦ ‖G p.1 p.2‖ ^ 2) := by fun_prop
    have hint_sq : Integrable (fun p : ℝ × Bool ↦ ‖G p.1 p.2‖ ^ 2) (volume.prod P) := by
      refine (integrable_prod_iff'
        (f := fun p : ℝ × Bool ↦ ‖G p.1 p.2‖ ^ 2) hcont_sq.aestronglyMeasurable).mpr ⟨?_, ?_⟩
      · refine .of_forall fun η ↦ ?_
        have h := (memLp_two_iff_integrable_sq
          (f := fun t : ℝ ↦ G t η) (hG_memLp η).aestronglyMeasurable).mp (hG_memLp η)
        simpa [Real.norm_eq_abs, sq_abs] using h
      · have hf1 : Integrable (fun η : Bool ↦ ∫ t : ℝ, ‖‖G t η‖ ^ 2‖)
            ((1 / 2 : ℝ≥0∞) • Measure.dirac true) :=
          (integrable_dirac (by simp)).smul_measure (by norm_num)
        have hf2 : Integrable (fun η : Bool ↦ ∫ t : ℝ, ‖‖G t η‖ ^ 2‖)
            ((1 / 2 : ℝ≥0∞) • Measure.dirac false) :=
          (integrable_dirac (by simp)).smul_measure (by norm_num)
        exact hf1.add_measure hf2
    have hint_sq' : Integrable (fun p : ℝ × Bool ↦ G p.1 p.2 ^ 2) (volume.prod P) := by
      simpa [Real.norm_eq_abs, sq_abs] using hint_sq
    exact (memLp_two_iff_integrable_sq
      (f := fun p : ℝ × Bool ↦ G p.1 p.2) hcont.aestronglyMeasurable).mpr hint_sq'
  have hF1 : MemLp (fun p : ℝ × Bool ↦ (p.1 - timeMean P f) * ψ p.1 p.2) 2 (volume.prod P) := by
    refine hprod_memLp (fun t η ↦ (t - timeMean P f) * ψ t η) (fun _ ↦ by dsimp only [ψ]; fun_prop)
      (fun η ↦ memLp_two_real_of_bound_gaussian (by dsimp only [ψ]; fun_prop)
        (|timeMean P f| * c) c fun t ↦ ?_)
    dsimp only [ψ]
    have hexp_pos : 0 < Real.exp (-(t ^ 2 / 2)) := Real.exp_pos _
    calc |(t - timeMean P f) * (c * Real.exp (-(t ^ 2 / 2)))|
        = |t - timeMean P f| * c * Real.exp (-(t ^ 2 / 2)) := by
          rw [abs_mul, abs_of_pos (mul_pos hc_pos hexp_pos), mul_assoc]
      _ ≤ (|t| + |timeMean P f|) * c * Real.exp (-(t ^ 2 / 2)) := by
          gcongr
          exact abs_sub t (timeMean P f)
      _ = |timeMean P f| * c * Real.exp (-(t ^ 2 / 2)) + c * |t| * Real.exp (-(t ^ 2 / 2)) := by
          ring
  have hF2 : MemLp (fun p : ℝ × Bool ↦ deriv (fun s : ℝ ↦ ψ s p.2) p.1) 2 (volume.prod P) := by
    refine hprod_memLp (fun t η ↦ deriv (fun s : ℝ ↦ ψ s η) t)
      (fun η ↦ (hψ_cd η).continuous_deriv le_rfl)
      (fun η ↦ memLp_two_real_of_bound_gaussian ((hψ_cd η).continuous_deriv le_rfl)
        0 c fun t ↦ ?_)
    rw [hψ_deriv t η]
    dsimp only [ψ]
    have hexp_pos : 0 < Real.exp (-(t ^ 2 / 2)) := Real.exp_pos _
    rw [abs_mul, abs_neg, abs_of_pos (mul_pos hc_pos hexp_pos)]
    simp only [zero_mul, zero_add]
    linarith [mul_nonneg (abs_nonneg t) (mul_pos hc_pos hexp_pos).le]
  have hF3 : MemLp (fun p : ℝ × Bool ↦
      (A 0 0 * p.1 + A 0 1 * deriv (fun s : ℝ ↦ θ s p.2) p.1 - lctFreqMean P A f) * ψ p.1 p.2)
      2 (volume.prod P) := by
    refine hprod_memLp
      (fun t η ↦ (A 0 0 * t + A 0 1 * deriv (fun s : ℝ ↦ θ s η) t - lctFreqMean P A f) * ψ t η)
      (fun η ↦ ((continuous_const.mul continuous_id).add
        (continuous_const.mul ((hθ_cd η).continuous_deriv le_rfl)) |>.sub
        continuous_const).mul (hψ_cd η).continuous)
      (fun η ↦ memLp_two_real_of_bound_gaussian
        (((continuous_const.mul continuous_id).add
          (continuous_const.mul ((hθ_cd η).continuous_deriv le_rfl)) |>.sub
          continuous_const).mul (hψ_cd η).continuous)
        ((|A 0 1| + |lctFreqMean P A f|) * c) (|A 0 0| * c) fun t ↦ ?_)
    rw [hθ_deriv t η]
    dsimp only [ψ]
    have hexp_pos : 0 < Real.exp (-(t ^ 2 / 2)) := Real.exp_pos _
    have hcoeff : |A 0 0 * t + A 0 1 * (if η then (1 : ℝ) else -1) - lctFreqMean P A f| ≤
        |A 0 0| * |t| + |A 0 1| + |lctFreqMean P A f| := by
      have hif : |(if η then (1 : ℝ) else -1)| = 1 := by cases η <;> norm_num
      calc |A 0 0 * t + A 0 1 * (if η then (1 : ℝ) else -1) - lctFreqMean P A f|
          ≤ |A 0 0 * t + A 0 1 * (if η then (1 : ℝ) else -1)| + |lctFreqMean P A f| :=
            abs_sub _ _
        _ ≤ |A 0 0 * t| + |A 0 1 * (if η then (1 : ℝ) else -1)| + |lctFreqMean P A f| :=
            add_le_add_left (abs_add_le _ _) _
        _ = |A 0 0| * |t| + |A 0 1| + |lctFreqMean P A f| := by
            rw [abs_mul, abs_mul, hif, mul_one]
    calc |(A 0 0 * t + A 0 1 * (if η then (1 : ℝ) else -1) - lctFreqMean P A f) *
          (c * Real.exp (-(t ^ 2 / 2)))|
        = |A 0 0 * t + A 0 1 * (if η then (1 : ℝ) else -1) - lctFreqMean P A f| *
            (c * Real.exp (-(t ^ 2 / 2))) := by
          rw [abs_mul, abs_of_pos (mul_pos hc_pos hexp_pos)]
      _ ≤ (|A 0 0| * |t| + |A 0 1| + |lctFreqMean P A f|) * (c * Real.exp (-(t ^ 2 / 2))) :=
          mul_le_mul_of_nonneg_right hcoeff (mul_pos hc_pos hexp_pos).le
      _ = (|A 0 1| + |lctFreqMean P A f|) * c * Real.exp (-(t ^ 2 / 2)) +
            |A 0 0| * c * |t| * Real.exp (-(t ^ 2 / 2)) := by
          ring
  refine ⟨hP_prob, henergy, hpolar, ?_⟩
  exact lct_random_heisenberg_uncertainty P hb f ψ θ henergy hpolar
    (.of_forall hψ_cd) (.of_forall hθ_cd) (.of_forall hf_int) (.of_forall hf_memLp)
    (.of_forall htf_int) (.of_forall htf_memLp) (.of_forall hdf_int) (.of_forall hdf_memLp)
    (.of_forall htendsto) hF1 hF2 hF3

end NonVacuityWitness

end Papers.arxiv_2606_06549

end
