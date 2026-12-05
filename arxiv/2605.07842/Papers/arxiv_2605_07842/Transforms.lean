module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cheng Cheng, Baixiang Wu, Jun Xian, "Stable
   phase retrieval from short-time linear canonical transforms of signals in Gaussian
   shift-invariant spaces", arXiv:2605.07842, https://arxiv.org/abs/2605.07842. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Gabor.FractionalFourier
public import PaperLib.Analysis.Gabor.ShortTimeFourier
public import PaperLib.Analysis.LinearCanonicalTransform.SL2Factorization
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex

import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import TauCeti.Analysis.Fourier.LpSpace

/-!
# Time-Frequency Transforms, STLCT Identities, and Gaussian Shift-Invariant Spaces

This module develops the foundational integral transforms, auxiliary signal products, and
shift-invariant function spaces for `arXiv:2605.07842` (Subsections 2.1 and 2.2):

1. **Linear canonical transform and STLCT** (`lctKernel`, `lct`, `stlct`, `stlctLp`): kernel and
   integral/Plancherel definitions for matrices `A : SL(2, ℝ)`, auxiliary functions `chirpMod`,
   `windowedChirp`, `tensorProd`, and `l2Inner`, together with the STFT/Fourier reduction identities
   `stlct_eq_stft`, `stlct_eq_fourier_windowedChirp`, `norm_stlct_sq_eq`, and the Gabor
   specialization `stlct_gabor_norm` for `Matrix.SpecialLinearGroup.fourierMatrix`.
2. **Gaussian generator and shift-invariant spaces**: `gaussianGen`, `shiftInvariantSeries`,
   `MemGenShiftInvariantInfty`, `MemShiftInvariantInfty`, `gaussianShiftSubspace`,
   `tensorGaussianShiftSubspace`, exact Fourier transforms `fourier_gaussianGen` and
   `fourier_tensorGaussian`, Wiener shift space membership, and uniform `ℓ^∞` series convergence.

## Main declarations

* `lctKernel`, `lct`, `stlct`, `stlctLp`, `chirpMod`, `windowedChirp`, `tensorProd`, `l2Inner`
* `stlct_eq_stft`, `stlct_eq_fourier_windowedChirp`, `norm_stlct_sq_eq`, `stlct_gabor_norm`
* `memLp_two_windowedChirp`, `memLp_two_stlctLp`, `stlctLp_ae_eq_stlct`
* `gaussianGen`, `shiftInvariantSeries`, `MemGenShiftInvariantInfty`, `MemShiftInvariantInfty`
* `gaussianShiftSubspace`, `tensorGaussianShiftSubspace`, `fourier_gaussianGen`,
  `fourier_tensorGaussian`

## Source correspondence

Corresponds to Section 2 (Subsections 2.1--2.2) of
`stlct_pr_arXiv.tex`.

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory Complex Real Set Filter
open scoped ENNReal FourierTransform InnerProductSpace ComplexConjugate MatrixGroups

namespace Papers.arxiv_2605_07842

/-! ### Subsection 2.1: Linear Canonical Transform, STLCT, and Auxiliary Functions -/

/-- Integral kernel `K_A(ξ, t) = (i b)^{-1/2} exp(i π / b * (a t² - 2 ξ t + d ξ²))`
of the linear canonical transform for `A : SL(2, ℝ)`. -/
def lctKernel (A : SL(2, ℝ)) (ξ t : ℝ) : ℂ :=
  1 / (Complex.I * (A 0 1 : ℂ)) ^ (1 / 2 : ℂ) *
    Complex.exp (Complex.I * Real.pi / (A 0 1 : ℂ) *
      ((A 0 0 : ℂ) * (t : ℂ) ^ 2 - 2 * (ξ : ℂ) * (t : ℂ) +
        (A 1 1 : ℂ) * (ξ : ℂ) ^ 2))

theorem lctKernel_def (A : SL(2, ℝ)) (ξ t : ℝ) :
    lctKernel A ξ t =
      1 / (Complex.I * (A 0 1 : ℂ)) ^ (1 / 2 : ℂ) *
        Complex.exp (Complex.I * Real.pi / (A 0 1 : ℂ) *
          ((A 0 0 : ℂ) * (t : ℂ) ^ 2 - 2 * (ξ : ℂ) * (t : ℂ) +
            (A 1 1 : ℂ) * (ξ : ℂ) ^ 2)) := by rfl

@[simp, grind =]
theorem lctKernel_apply (A : SL(2, ℝ)) (ξ t : ℝ) :
    lctKernel A ξ t =
      1 / (Complex.I * (A 0 1 : ℂ)) ^ (1 / 2 : ℂ) *
        Complex.exp (Complex.I * Real.pi / (A 0 1 : ℂ) *
          ((A 0 0 : ℂ) * (t : ℂ) ^ 2 - 2 * (ξ : ℂ) * (t : ℂ) +
            (A 1 1 : ℂ) * (ξ : ℂ) ^ 2)) := by rfl

/-- One-dimensional linear canonical transform `F_A f ξ` for `A : SL(2, ℝ)`. -/
def lct (A : SL(2, ℝ)) (f : ℝ → ℂ) (ξ : ℝ) : ℂ :=
  if A 0 1 = 0 then
    ((A 1 1 : ℂ) ^ (1 / 2 : ℂ)) *
      Complex.exp (Complex.I * Real.pi * (A 1 0 : ℂ) * (A 1 1 : ℂ) * (ξ : ℂ) ^ 2) *
      f (A 1 1 * ξ)
  else
    ∫ t : ℝ, f t * lctKernel A ξ t

theorem lct_def (A : SL(2, ℝ)) (f : ℝ → ℂ) (ξ : ℝ) :
    lct A f ξ =
      if A 0 1 = 0 then
        ((A 1 1 : ℂ) ^ (1 / 2 : ℂ)) *
          Complex.exp (Complex.I * Real.pi * (A 1 0 : ℂ) * (A 1 1 : ℂ) * (ξ : ℂ) ^ 2) *
          f (A 1 1 * ξ)
      else
        ∫ t : ℝ, f t * lctKernel A ξ t := by rfl

@[simp, grind =]
theorem lct_apply (A : SL(2, ℝ)) (f : ℝ → ℂ) (ξ : ℝ) :
    lct A f ξ =
      if A 0 1 = 0 then
        ((A 1 1 : ℂ) ^ (1 / 2 : ℂ)) *
          Complex.exp (Complex.I * Real.pi * (A 1 0 : ℂ) * (A 1 1 : ℂ) * (ξ : ℂ) ^ 2) *
          f (A 1 1 * ξ)
      else
        ∫ t : ℝ, f t * lctKernel A ξ t := by rfl

/-- Evaluation of `lct` when `A 0 1 ≠ 0`. -/
theorem lct_apply_of_ne_zero {A : SL(2, ℝ)} (hb : A 0 1 ≠ 0) (f : ℝ → ℂ) (ξ : ℝ) :
    lct A f ξ = ∫ t : ℝ, f t * lctKernel A ξ t := by
  rw [lct_apply, ite_eq_right (fun h ↦ False.elim (hb h))]

/-- Evaluation of `lct` when `A 0 1 = 0`. -/
theorem lct_apply_of_eq_zero {A : SL(2, ℝ)} (hb : A 0 1 = 0) (f : ℝ → ℂ) (ξ : ℝ) :
    lct A f ξ =
      ((A 1 1 : ℂ) ^ (1 / 2 : ℂ)) *
        Complex.exp (Complex.I * Real.pi * (A 1 0 : ℂ) * (A 1 1 : ℂ) * (ξ : ℂ) ^ 2) *
        f (A 1 1 * ξ) := by
  simp [lct_apply, hb]

/-- Short-time linear canonical transform `S_ω^A f (x, ξ)` with window `ω` and `A : SL(2, ℝ)`. -/
def stlct (A : SL(2, ℝ)) (ω f : ℝ → ℂ) (x ξ : ℝ) : ℂ :=
  ∫ t : ℝ, f t * star (ω (t - x)) * lctKernel A ξ t

theorem stlct_def (A : SL(2, ℝ)) (ω f : ℝ → ℂ) (x ξ : ℝ) :
    stlct A ω f x ξ = ∫ t : ℝ, f t * star (ω (t - x)) * lctKernel A ξ t := by rfl

@[simp, grind =]
theorem stlct_apply (A : SL(2, ℝ)) (ω f : ℝ → ℂ) (x ξ : ℝ) :
    stlct A ω f x ξ = ∫ t : ℝ, f t * star (ω (t - x)) * lctKernel A ξ t := by rfl

/-- Chirp-modulated signal `check f (t) = exp(i π (a / b) t²) f(t)` associated with `A`. -/
def chirpMod (A : SL(2, ℝ)) (f : ℝ → ℂ) (t : ℝ) : ℂ :=
  Complex.exp (Complex.I * Real.pi * ((A 0 0 : ℂ) / (A 0 1 : ℂ)) * (t : ℂ) ^ 2) * f t

theorem chirpMod_def (A : SL(2, ℝ)) (f : ℝ → ℂ) (t : ℝ) :
    chirpMod A f t =
      Complex.exp (Complex.I * Real.pi * ((A 0 0 : ℂ) / (A 0 1 : ℂ)) * (t : ℂ) ^ 2) * f t := by
  rfl

@[simp, grind =]
theorem chirpMod_apply (A : SL(2, ℝ)) (f : ℝ → ℂ) (t : ℝ) :
    chirpMod A f t =
      Complex.exp (Complex.I * Real.pi * ((A 0 0 : ℂ) / (A 0 1 : ℂ)) * (t : ℂ) ^ 2) * f t := by
  rfl

/-- Windowed chirp-modulated signal
`f^{ω, x}(t) = f(t) conj(ω(t - x)) exp(i π (a / b) t²)`. -/
def windowedChirp (A : SL(2, ℝ)) (f ω : ℝ → ℂ) (x t : ℝ) : ℂ :=
  f t * star (ω (t - x)) *
    Complex.exp (Complex.I * Real.pi * ((A 0 0 : ℂ) / (A 0 1 : ℂ)) * (t : ℂ) ^ 2)

theorem windowedChirp_def (A : SL(2, ℝ)) (f ω : ℝ → ℂ) (x t : ℝ) :
    windowedChirp A f ω x t =
      f t * star (ω (t - x)) *
        Complex.exp (Complex.I * Real.pi * ((A 0 0 : ℂ) / (A 0 1 : ℂ)) * (t : ℂ) ^ 2) := by
  rfl

@[simp, grind =]
theorem windowedChirp_apply (A : SL(2, ℝ)) (f ω : ℝ → ℂ) (x t : ℝ) :
    windowedChirp A f ω x t =
      f t * star (ω (t - x)) *
        Complex.exp (Complex.I * Real.pi * ((A 0 0 : ℂ) / (A 0 1 : ℂ)) * (t : ℂ) ^ 2) := by
  rfl

/-- `L^2`-extension of the STLCT via the Plancherel Fourier transform of `windowedChirp`:
valid whenever `windowedChirp A f ω x ∈ L^2(ℝ)` (e.g., `f ∈ L^∞(ℝ)` and `ω ∈ L^2(ℝ)`). -/
def stlctLp (A : SL(2, ℝ)) (ω f : ℝ → ℂ) (x ξ : ℝ) : ℂ :=
  @dite ℂ (MemLp (windowedChirp A f ω x) 2 volume) (Classical.propDecidable _)
    (fun h ↦
      1 / (Complex.I * (A 0 1 : ℂ)) ^ (1 / 2 : ℂ) *
        Complex.exp (Complex.I * Real.pi * ((A 1 1 : ℂ) / (A 0 1 : ℂ)) * (ξ : ℂ) ^ 2) *
        (Lp.fourierTransformₗᵢ ℝ ℂ (h.toLp (windowedChirp A f ω x)) : ℝ → ℂ) (ξ / A 0 1))
    (fun _ ↦ 0)

theorem stlctLp_def (A : SL(2, ℝ)) (ω f : ℝ → ℂ) (x ξ : ℝ) :
    stlctLp A ω f x ξ =
      @dite ℂ (MemLp (windowedChirp A f ω x) 2 volume) (Classical.propDecidable _)
        (fun h ↦
          1 / (Complex.I * (A 0 1 : ℂ)) ^ (1 / 2 : ℂ) *
            Complex.exp (Complex.I * Real.pi * ((A 1 1 : ℂ) / (A 0 1 : ℂ)) * (ξ : ℂ) ^ 2) *
            (Lp.fourierTransformₗᵢ ℝ ℂ (h.toLp (windowedChirp A f ω x)) : ℝ → ℂ) (ξ / A 0 1))
        (fun _ ↦ 0) := by rfl

/-- Evaluation of `stlctLp` when `windowedChirp A f ω x ∈ L^2(ℝ)`. -/
theorem stlctLp_of_memLp {A : SL(2, ℝ)} {ω f : ℝ → ℂ} {x : ℝ}
    (h : MemLp (windowedChirp A f ω x) 2 volume) (ξ : ℝ) :
    stlctLp A ω f x ξ =
      1 / (Complex.I * (A 0 1 : ℂ)) ^ (1 / 2 : ℂ) *
        Complex.exp (Complex.I * Real.pi * ((A 1 1 : ℂ) / (A 0 1 : ℂ)) * (ξ : ℂ) ^ 2) *
        (Lp.fourierTransformₗᵢ ℝ ℂ (h.toLp (windowedChirp A f ω x)) : ℝ → ℂ) (ξ / A 0 1) := by
  rw [stlctLp_def]
  split_ifs
  rfl

/-- Shifted conjugate product `f_ξ(t) = f(t - ξ) conj(f(t))`. -/
def tensorProd (f : ℝ → ℂ) (ξ t : ℝ) : ℂ := f (t - ξ) * star (f t)

theorem tensorProd_def (f : ℝ → ℂ) (ξ t : ℝ) :
    tensorProd f ξ t = f (t - ξ) * star (f t) := by rfl

@[simp, grind =]
theorem tensorProd_apply (f : ℝ → ℂ) (ξ t : ℝ) :
    tensorProd f ξ t = f (t - ξ) * star (f t) := by rfl

/-- Continuity of `tensorProd f ξ` for continuous `f`. -/
@[fun_prop]
theorem continuous_tensorProd {f : ℝ → ℂ} (hf : Continuous f) (ξ : ℝ) :
    Continuous (tensorProd f ξ) := by
  unfold tensorProd
  fun_prop

/-- Pointwise `L²(ℝ)` inner product `⟪f, g⟫ = ∫ t, f(t) conj(g(t)) dt`, linear in `f`. -/
def l2Inner (f g : ℝ → ℂ) : ℂ := ∫ t : ℝ, f t * star (g t)

theorem l2Inner_def (f g : ℝ → ℂ) :
    l2Inner f g = ∫ t : ℝ, f t * star (g t) := by rfl

@[simp, grind =]
theorem l2Inner_apply (f g : ℝ → ℂ) :
    l2Inner f g = ∫ t : ℝ, f t * star (g t) := by rfl

/-- Conjugate symmetry of `l2Inner`. -/
theorem l2Inner_conj_symm (f g : ℝ → ℂ) :
    l2Inner g f = star (l2Inner f g) := by
  change ∫ t : ℝ, g t * star (f t) = (starRingEnd ℂ) (∫ t : ℝ, f t * star (g t))
  rw [← integral_conj]
  refine integral_congr_ae (.of_forall fun t ↦ ?_)
  dsimp only
  rw [← Complex.star_def, star_mul', star_star, mul_comm]

/-- Bridge between `l2Inner` on `MemLp` functions and the `Lp ℂ 2` inner product. -/
theorem l2Inner_eq_lp_inner {f g : ℝ → ℂ} (hf : MemLp f 2 volume) (hg : MemLp g 2 volume) :
    l2Inner f g = ⟪hg.toLp g, hf.toLp f⟫_ℂ := by
  rw [l2Inner_apply, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with t hft hgt
  rw [hft, hgt, RCLike.inner_apply, starRingEnd_apply, mul_comm]

private lemma lctKernel_eq_chirp_split {A : SL(2, ℝ)} (hb : A 0 1 ≠ 0) (ξ t : ℝ) :
    lctKernel A ξ t =
      (1 / (Complex.I * (A 0 1 : ℂ)) ^ (1 / 2 : ℂ) *
        Complex.exp (Complex.I * Real.pi * ((A 1 1 : ℂ) / (A 0 1 : ℂ)) * (ξ : ℂ) ^ 2)) *
      (Complex.exp (Complex.I * Real.pi * ((A 0 0 : ℂ) / (A 0 1 : ℂ)) * (t : ℂ) ^ 2) *
        Complex.exp (-2 * Real.pi * Complex.I * (t : ℂ) * ((ξ / A 0 1 : ℝ) : ℂ))) := by
  have hb' : (A 0 1 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hb
  rw [lctKernel_apply, ← Complex.exp_add, mul_assoc (1 / _), ← Complex.exp_add]
  congr 2; push_cast; field_simp [hb']; ring

/-- Relation between the STLCT and the short-time Fourier transform (`Gabor.stftFun`). -/
theorem stlct_eq_stft {A : SL(2, ℝ)} (hb : A 0 1 ≠ 0) (ω f : ℝ → ℂ) (x ξ : ℝ) :
    stlct A ω f x ξ =
      1 / (Complex.I * (A 0 1 : ℂ)) ^ (1 / 2 : ℂ) *
        Complex.exp (Complex.I * Real.pi * ((A 1 1 : ℂ) / (A 0 1 : ℂ)) * (ξ : ℂ) ^ 2) *
        Gabor.stftFun ω (chirpMod A f) x (ξ / A 0 1) := by
  rw [stlct_apply, Gabor.stftFun_apply, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun t ↦ ?_)
  dsimp only; rw [lctKernel_eq_chirp_split hb ξ t, chirpMod_apply]; ring

/-- Relation between the STLCT and the Fourier transform of the windowed chirp `f^{ω, x}`. -/
theorem stlct_eq_fourier_windowedChirp {A : SL(2, ℝ)} (hb : A 0 1 ≠ 0)
    (ω f : ℝ → ℂ) (x ξ : ℝ) :
    stlct A ω f x ξ =
      1 / (Complex.I * (A 0 1 : ℂ)) ^ (1 / 2 : ℂ) *
        Complex.exp (Complex.I * Real.pi * ((A 1 1 : ℂ) / (A 0 1 : ℂ)) * (ξ : ℂ) ^ 2) *
        𝓕 (windowedChirp A f ω x) (ξ / A 0 1) := by
  rw [stlct_apply, Real.fourier_eq', ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun t ↦ ?_)
  dsimp only; rw [lctKernel_eq_chirp_split hb ξ t, windowedChirp_apply]
  simp only [smul_eq_mul, RCLike.inner_apply, conj_trivial]
  have hexp :
      (↑(-2 * Real.pi * (ξ / A 0 1 * t)) * Complex.I : ℂ) =
        -2 * Real.pi * Complex.I * (t : ℂ) * ((ξ / A 0 1 : ℝ) : ℂ) := by push_cast; ring
  rw [hexp]; ring

private lemma norm_inv_sqrt_I_mul_sq {b : ℝ} (hb : b ≠ 0) :
    ‖1 / (Complex.I * (b : ℂ)) ^ (1 / 2 : ℂ)‖ ^ 2 = |b|⁻¹ := by
  have hne : Complex.I * (b : ℂ) ≠ 0 :=
    mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hb)
  rw [one_div, norm_inv, inv_pow, Complex.norm_cpow_of_ne_zero hne]
  simp only [div_ofNat_re, one_re, div_ofNat_im, one_im, zero_div, mul_zero,
    Real.exp_zero, div_one, norm_mul, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs, one_mul]
  rw [← Real.sqrt_eq_rpow, Real.sq_sqrt (abs_nonneg b)]

private lemma norm_chirp_factor_eq_one (r ξ : ℝ) :
    ‖Complex.exp (Complex.I * Real.pi * (r : ℂ) * (ξ : ℂ) ^ 2)‖ = 1 := by
  have hexp : Complex.I * (Real.pi : ℂ) * (r : ℂ) * (ξ : ℂ) ^ 2 =
      ((Real.pi * r * ξ ^ 2 : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [hexp, Complex.norm_exp_ofReal_mul_I]

/-- Squared-modulus identity for the STLCT when `A 0 1 ≠ 0`. -/
theorem norm_stlct_sq_eq_of_ne_zero {A : SL(2, ℝ)} (hb : A 0 1 ≠ 0) (ω f : ℝ → ℂ) (x ξ : ℝ) :
    ‖stlct A ω f x ξ‖ ^ 2 = |A 0 1|⁻¹ * ‖𝓕 (windowedChirp A f ω x) (ξ / A 0 1)‖ ^ 2 := by
  rw [stlct_eq_fourier_windowedChirp hb, norm_mul, norm_mul, mul_pow, mul_pow]
  have hch : ‖Complex.exp (Complex.I * Real.pi * ((A 1 1 : ℂ) / (A 0 1 : ℂ)) * (ξ : ℂ) ^ 2)‖ =
      1 := by simpa [Complex.ofReal_div] using norm_chirp_factor_eq_one (A 1 1 / A 0 1) ξ
  rw [hch, one_pow, mul_one, norm_inv_sqrt_I_mul_sq hb]

/-- Squared-modulus identity for the STLCT when `0 < A 0 1`. -/
theorem norm_stlct_sq_eq {A : SL(2, ℝ)} (hb : 0 < A 0 1) (ω f : ℝ → ℂ) (x ξ : ℝ) :
    ‖stlct A ω f x ξ‖ ^ 2 = (A 0 1)⁻¹ * ‖𝓕 (windowedChirp A f ω x) (ξ / A 0 1)‖ ^ 2 := by
  rw [norm_stlct_sq_eq_of_ne_zero hb.ne', abs_of_pos hb]

/-- Squared-modulus STFT identity for the STLCT when `0 < A 0 1`. -/
theorem norm_stlct_sq_eq_stft {A : SL(2, ℝ)} (hb : 0 < A 0 1) (ω f : ℝ → ℂ) (x ξ : ℝ) :
    ‖stlct A ω f x ξ‖ ^ 2 = (A 0 1)⁻¹ * ‖Gabor.stftFun ω (chirpMod A f) x (ξ / A 0 1)‖ ^ 2 := by
  rw [stlct_eq_stft hb.ne', norm_mul, norm_mul, mul_pow, mul_pow]
  have hch : ‖Complex.exp (Complex.I * Real.pi * ((A 1 1 : ℂ) / (A 0 1 : ℂ)) * (ξ : ℂ) ^ 2)‖ =
      1 := by simpa [Complex.ofReal_div] using norm_chirp_factor_eq_one (A 1 1 / A 0 1) ξ
  rw [hch, one_pow, mul_one, norm_inv_sqrt_I_mul_sq hb.ne', abs_of_pos hb]

/-- At `Matrix.SpecialLinearGroup.fourierMatrix`, `chirpMod` is the identity. -/
@[simp, grind =]
theorem chirpMod_fourierMatrix (f : ℝ → ℂ) :
    chirpMod Matrix.SpecialLinearGroup.fourierMatrix f = f := by
  funext t
  simp [chirpMod_apply]

/-- Gabor special case: for `Matrix.SpecialLinearGroup.fourierMatrix`, the STLCT magnitude
coincides with the short-time Fourier transform magnitude. -/
theorem stlct_gabor_norm (ω f : ℝ → ℂ) (x ξ : ℝ) :
    ‖stlct Matrix.SpecialLinearGroup.fourierMatrix ω f x ξ‖ = ‖Gabor.stftFun ω f x ξ‖ := by
  have hb : (0 : ℝ) < Matrix.SpecialLinearGroup.fourierMatrix 0 1 := by simp
  have hsq :
      ‖stlct Matrix.SpecialLinearGroup.fourierMatrix ω f x ξ‖ ^ 2 =
        ‖Gabor.stftFun ω f x ξ‖ ^ 2 := by
    rw [norm_stlct_sq_eq_stft hb]
    simp
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- `L^2(ℝ)` membership of `windowedChirp A f ω x` when `f ∈ L^∞(ℝ)` and `ω ∈ L^2(ℝ)`. -/
theorem memLp_two_windowedChirp (A : SL(2, ℝ)) {f ω : ℝ → ℂ}
    (hf : MemLp f ⊤ volume) (hω : MemLp ω 2 volume) (x : ℝ) :
    MemLp (windowedChirp A f ω x) 2 volume := by
  have hω_tr : MemLp (fun t : ℝ ↦ ω (t - x)) 2 volume :=
    hω.comp_measurePreserving (measurePreserving_sub_right volume x)
  have hmeas : AEStronglyMeasurable (windowedChirp A f ω x) volume := by
    have hch : AEStronglyMeasurable (fun t : ℝ ↦
        Complex.exp (Complex.I * Real.pi * ((A 0 0 : ℂ) / (A 0 1 : ℂ)) * (t : ℂ) ^ 2)) volume :=
      (by fun_prop : Continuous fun t : ℝ ↦
        Complex.exp (Complex.I * Real.pi * ((A 0 0 : ℂ) / (A 0 1 : ℂ)) * (t : ℂ) ^ 2))
        |>.aestronglyMeasurable
    exact (hf.aestronglyMeasurable.mul hω_tr.aestronglyMeasurable.star).mul hch
  let C : ℝ := (eLpNormEssSup f volume).toReal
  refine (hω_tr.norm.const_mul C).mono' hmeas ?_
  filter_upwards [ae_le_eLpNormEssSup (f := f) (μ := volume)] with t ht
  have htop : eLpNormEssSup f volume ≠ ⊤ := by
    have hlt := hf.eLpNorm_lt_top.ne
    rwa [eLpNorm_exponent_top hf.aestronglyMeasurable] at hlt
  have hft : ‖f t‖ ≤ C := by
    simpa [C, toReal_eNorm] using ENNReal.toReal_mono htop ht
  have hch_norm :
      ‖Complex.exp (Complex.I * Real.pi * ((A 0 0 : ℂ) / (A 0 1 : ℂ)) * (t : ℂ) ^ 2)‖ = 1 := by
    simpa [Complex.ofReal_div] using norm_chirp_factor_eq_one (A 0 0 / A 0 1) t
  rw [windowedChirp_apply, norm_mul, norm_mul, hch_norm, mul_one, norm_star]
  exact mul_le_mul_of_nonneg_right hft (norm_nonneg _)

/-- `L^2(ℝ)` membership of `stlctLp A ω f x` when `0 < A 0 1` and `windowedChirp A f ω x ∈ L^2`.
-/
theorem memLp_two_stlctLp {A : SL(2, ℝ)} (hb : 0 < A 0 1) {ω f : ℝ → ℂ} {x : ℝ}
    (h : MemLp (windowedChirp A f ω x) 2 volume) :
    MemLp (stlctLp A ω f x) 2 volume := by
  let u := Lp.fourierTransformₗᵢ ℝ ℂ (h.toLp (windowedChirp A f ω x))
  let d := Gabor.dilateLp (A 0 1) hb u
  have hmeas : AEStronglyMeasurable (stlctLp A ω f x) volume := by
    have hqmp := Measure.quasiMeasurePreserving_smul (volume : Measure ℝ) (inv_ne_zero hb.ne')
    have hu_meas : AEStronglyMeasurable (fun ξ : ℝ ↦ (u : ℝ → ℂ) (ξ / A 0 1)) volume := by
      simpa [Function.comp_def, smul_eq_mul, inv_mul_eq_div] using
        (Lp.aestronglyMeasurable u).comp_quasiMeasurePreserving hqmp
    have hpre : AEStronglyMeasurable (fun ξ : ℝ ↦
        1 / (Complex.I * (A 0 1 : ℂ)) ^ (1 / 2 : ℂ) *
          Complex.exp (Complex.I * Real.pi * ((A 1 1 : ℂ) / (A 0 1 : ℂ)) * (ξ : ℂ) ^ 2))
        volume :=
      (by fun_prop : Continuous fun ξ : ℝ ↦
        1 / (Complex.I * (A 0 1 : ℂ)) ^ (1 / 2 : ℂ) *
          Complex.exp (Complex.I * Real.pi * ((A 1 1 : ℂ) / (A 0 1 : ℂ)) * (ξ : ℂ) ^ 2))
        |>.aestronglyMeasurable
    exact (hpre.mul hu_meas).congr
      (Eventually.of_forall fun ξ ↦ (stlctLp_of_memLp h ξ).symm)
  refine (Lp.memLp d).norm.mono' hmeas ?_
  filter_upwards [Gabor.coeFn_dilateLp hb u] with ξ hξ
  rw [stlctLp_of_memLp h ξ, hξ, Gabor.dilateFun_apply, norm_mul, norm_mul, norm_mul]
  have hch : ‖Complex.exp (Complex.I * Real.pi * ((A 1 1 : ℂ) / (A 0 1 : ℂ)) * (ξ : ℂ) ^ 2)‖ =
      1 := by simpa [Complex.ofReal_div] using norm_chirp_factor_eq_one (A 1 1 / A 0 1) ξ
  have hrt : ‖1 / (Complex.I * (A 0 1 : ℂ)) ^ (1 / 2 : ℂ)‖ =
      ‖((Real.sqrt (A 0 1) : ℂ)⁻¹)‖ := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [norm_inv_sqrt_I_mul_sq hb.ne', abs_of_pos hb, ← Complex.ofReal_inv, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)), inv_pow,
      Real.sq_sqrt hb.le]
  rw [hch, mul_one, hrt]

/-- Almost-everywhere agreement between `stlctLp` and pointwise `stlct` when `windowedChirp` is
both `L^1(ℝ)` and `L^2(ℝ)`. -/
theorem stlctLp_ae_eq_stlct {A : SL(2, ℝ)} (hb : 0 < A 0 1) {ω f : ℝ → ℂ} {x : ℝ}
    (h1 : Integrable (windowedChirp A f ω x) volume)
    (h2 : MemLp (windowedChirp A f ω x) 2 volume) :
    stlctLp A ω f x =ᵐ[volume] stlct A ω f x := by
  have hae_ft :
      (⇑(Lp.fourierTransformₗᵢ ℝ ℂ (h2.toLp (windowedChirp A f ω x))) : ℝ → ℂ) =ᵐ[volume]
        𝓕 (windowedChirp A f ω x) := h1.coeFn_fourier_toLp h2
  have hqmp := Measure.quasiMeasurePreserving_smul (volume : Measure ℝ) (inv_ne_zero hb.ne')
  have hcomp :
      (fun ξ : ℝ ↦ (Lp.fourierTransformₗᵢ ℝ ℂ
        (h2.toLp (windowedChirp A f ω x)) : ℝ → ℂ) (ξ / A 0 1)) =ᵐ[volume]
        fun ξ : ℝ ↦ 𝓕 (windowedChirp A f ω x) (ξ / A 0 1) := by
    simpa [Function.comp_def, smul_eq_mul, inv_mul_eq_div] using hqmp.ae_eq_comp hae_ft
  filter_upwards [hcomp] with ξ hξ
  rw [stlctLp_of_memLp h2 ξ, stlct_eq_fourier_windowedChirp hb.ne', hξ]

/-! ### Subsection 2.2: Gaussian Generator, Shift-Invariant Spaces, and Fourier Formulas -/

/-- Gaussian generator `φ(t) = exp(-t² / (2 σ²))`. -/
def gaussianGen (σ t : ℝ) : ℝ := Real.exp (-t ^ 2 / (2 * σ ^ 2))

theorem gaussianGen_def (σ t : ℝ) :
    gaussianGen σ t = Real.exp (-t ^ 2 / (2 * σ ^ 2)) := by rfl

@[simp, grind =]
theorem gaussianGen_apply (σ t : ℝ) :
    gaussianGen σ t = Real.exp (-t ^ 2 / (2 * σ ^ 2)) := by rfl

@[fun_prop]
theorem continuous_gaussianGen (σ : ℝ) : Continuous (gaussianGen σ) := by
  unfold gaussianGen; fun_prop

/-- Shift-invariant synthesis series `∑' k : ℤ, c k * h (t - β * k)`. -/
def shiftInvariantSeries (h : ℝ → ℂ) (β : ℝ) (c : ℤ → ℂ) (t : ℝ) : ℂ :=
  ∑' k : ℤ, c k * h (t - β * k)

theorem shiftInvariantSeries_def (h : ℝ → ℂ) (β : ℝ) (c : ℤ → ℂ) (t : ℝ) :
    shiftInvariantSeries h β c t = ∑' k : ℤ, c k * h (t - β * k) := by rfl

@[simp, grind =]
theorem shiftInvariantSeries_apply (h : ℝ → ℂ) (β : ℝ) (c : ℤ → ℂ) (t : ℝ) :
    shiftInvariantSeries h β c t = ∑' k : ℤ, c k * h (t - β * k) := by rfl

/-- Membership in the general `ℓ^∞` shift-invariant space `V_β^∞(h)`. -/
def MemGenShiftInvariantInfty (h : ℝ → ℂ) (β : ℝ) (f : ℝ → ℂ) : Prop :=
  ∃ c : ℤ → ℂ, Memℓp c ⊤ ∧ (∀ t : ℝ, Summable (fun k : ℤ ↦ c k * h (t - β * k))) ∧
    f = shiftInvariantSeries h β c

theorem memGenShiftInvariantInfty_def (h : ℝ → ℂ) (β : ℝ) (f : ℝ → ℂ) :
    MemGenShiftInvariantInfty h β f =
      (∃ c : ℤ → ℂ, Memℓp c ⊤ ∧ (∀ t : ℝ, Summable (fun k : ℤ ↦ c k * h (t - β * k))) ∧
        f = shiftInvariantSeries h β c) := by rfl

@[simp, grind =]
theorem memGenShiftInvariantInfty_iff {h : ℝ → ℂ} {β : ℝ} {f : ℝ → ℂ} :
    MemGenShiftInvariantInfty h β f ↔
      ∃ c : ℤ → ℂ, Memℓp c ⊤ ∧ (∀ t : ℝ, Summable (fun k : ℤ ↦ c k * h (t - β * k))) ∧
        f = shiftInvariantSeries h β c := by rfl

/-- Membership in the Gaussian `ℓ^∞` shift-invariant space `V_β^∞(φ)`. -/
def MemShiftInvariantInfty (σ β : ℝ) (f : ℝ → ℂ) : Prop :=
  MemGenShiftInvariantInfty (fun t ↦ (gaussianGen σ t : ℂ)) β f

theorem memShiftInvariantInfty_def (σ β : ℝ) (f : ℝ → ℂ) :
    MemShiftInvariantInfty σ β f =
      MemGenShiftInvariantInfty (fun t ↦ (gaussianGen σ t : ℂ)) β f := by rfl

@[simp, grind =]
theorem memShiftInvariantInfty_iff {σ β : ℝ} {f : ℝ → ℂ} :
    MemShiftInvariantInfty σ β f ↔
      MemGenShiftInvariantInfty (fun t ↦ (gaussianGen σ t : ℂ)) β f := by rfl

/-- `L^1(ℝ)` integrability of the complexified Gaussian generator `gaussianGen σ` for `σ > 0`. -/
theorem integrable_gaussianGen {σ : ℝ} (hσ : 0 < σ) :
    Integrable (fun t : ℝ ↦ (gaussianGen σ t : ℂ)) volume := by
  have hb : (0 : ℝ) < 1 / (2 * σ ^ 2) := by positivity
  refine (integrable_exp_neg_mul_sq hb).ofReal.congr (.of_forall fun t ↦ ?_)
  dsimp only; rw [gaussianGen_apply]; congr 2; ring

/-- `L^2(ℝ)` membership of the complexified Gaussian generator `gaussianGen σ` for `σ > 0`. -/
theorem memLp_two_gaussianGen {σ : ℝ} (hσ : 0 < σ) :
    MemLp (fun t : ℝ ↦ (gaussianGen σ t : ℂ)) 2 volume := by
  rw [memLp_two_iff_integrable_sq_norm (by fun_prop : Continuous fun t : ℝ ↦
    (gaussianGen σ t : ℂ)).aestronglyMeasurable]
  have hb : (0 : ℝ) < 1 / σ ^ 2 := by positivity
  refine (integrable_exp_neg_mul_sq hb).congr (.of_forall fun t ↦ ?_)
  dsimp only
  rw [Complex.norm_real, gaussianGen_apply, Real.norm_of_nonneg (Real.exp_nonneg _),
    ← Real.exp_nat_mul]
  congr 1; field_simp; norm_num

/-- `L^1(ℝ)` integrability of `tensorProd (gaussianGen σ) ξ` for `σ > 0`. -/
theorem integrable_tensorGaussian {σ : ℝ} (hσ : 0 < σ) (ξ : ℝ) :
    Integrable (tensorProd (fun t : ℝ ↦ (gaussianGen σ t : ℂ)) ξ) volume := by
  have hb : (0 : ℝ) < 1 / σ ^ 2 := by positivity
  have hshift : Integrable (fun t : ℝ ↦
      Real.exp (-ξ ^ 2 / (4 * σ ^ 2)) * Real.exp (-(1 / σ ^ 2) * (t - ξ / 2) ^ 2)) volume :=
    ((integrable_exp_neg_mul_sq hb).comp_sub_right (ξ / 2)).const_mul _
  have hpt :
      (fun t : ℝ ↦ ((Real.exp (-ξ ^ 2 / (4 * σ ^ 2)) *
        Real.exp (-(1 / σ ^ 2) * (t - ξ / 2) ^ 2) : ℝ) : ℂ)) =
        tensorProd (fun t : ℝ ↦ (gaussianGen σ t : ℂ)) ξ := by
    funext t
    rw [tensorProd_apply, Complex.star_def, Complex.conj_ofReal, gaussianGen_apply,
      gaussianGen_apply, ← Real.exp_add, Complex.ofReal_exp, Complex.ofReal_exp,
      Complex.ofReal_exp, ← Complex.exp_add]
    congr 1; push_cast
    have hσ' : (σ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hσ.ne'
    field_simp [hσ']; ring
  exact hpt ▸ hshift.ofReal

/-- `L^2(ℝ)` membership of `tensorProd (gaussianGen σ) ξ` for `σ > 0`. -/
theorem memLp_two_tensorGaussian {σ : ℝ} (hσ : 0 < σ) (ξ : ℝ) :
    MemLp (tensorProd (fun t : ℝ ↦ (gaussianGen σ t : ℂ)) ξ) 2 volume := by
  rw [memLp_two_iff_integrable_sq_norm (by fun_prop : Continuous
    (tensorProd (fun t : ℝ ↦ (gaussianGen σ t : ℂ)) ξ)).aestronglyMeasurable]
  have hb : (0 : ℝ) < 2 / σ ^ 2 := by positivity
  have hshift : Integrable (fun t : ℝ ↦
      Real.exp (-ξ ^ 2 / (2 * σ ^ 2)) * Real.exp (-(2 / σ ^ 2) * (t - ξ / 2) ^ 2)) volume :=
    ((integrable_exp_neg_mul_sq hb).comp_sub_right (ξ / 2)).const_mul _
  refine hshift.congr (.of_forall fun t ↦ ?_)
  dsimp only
  rw [tensorProd_apply, Complex.star_def, Complex.conj_ofReal, norm_mul, Complex.norm_real,
    Complex.norm_real, gaussianGen_apply, gaussianGen_apply,
    Real.norm_of_nonneg (Real.exp_nonneg _), Real.norm_of_nonneg (Real.exp_nonneg _),
    mul_pow, ← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add]
  congr 1; field_simp; ring

/-- Closed Gaussian shift-invariant subspace `V_β^2(φ) ⊆ L²(ℝ, ℂ)` via
`Gabor.shiftInvariantSubspaceLp`. -/
def gaussianShiftSubspace (σ β : ℝ) : Submodule ℂ (Lp ℂ 2 (volume : Measure ℝ)) :=
  if hσ : 0 < σ then
    Gabor.shiftInvariantSubspaceLp β ((memLp_two_gaussianGen hσ).toLp _)
  else
    ⊥

/-- Unfolding `gaussianShiftSubspace σ β` for `σ > 0`. -/
theorem gaussianShiftSubspace_of_pos {σ : ℝ} (hσ : 0 < σ) (β : ℝ) :
    gaussianShiftSubspace σ β =
      Gabor.shiftInvariantSubspaceLp β ((memLp_two_gaussianGen hσ).toLp _) := by
  rw [gaussianShiftSubspace]
  split_ifs
  rfl

/-- Closed tensor-Gaussian shift-invariant subspace `V_{β/2}^2(φ_ξ) ⊆ L²(ℝ, ℂ)` via
`Gabor.shiftInvariantSubspaceLp`. -/
def tensorGaussianShiftSubspace (σ β ξ : ℝ) : Submodule ℂ (Lp ℂ 2 (volume : Measure ℝ)) :=
  if hσ : 0 < σ then
    Gabor.shiftInvariantSubspaceLp (β / 2) ((memLp_two_tensorGaussian hσ ξ).toLp _)
  else
    ⊥

/-- Unfolding `tensorGaussianShiftSubspace σ β ξ` for `σ > 0`. -/
theorem tensorGaussianShiftSubspace_of_pos {σ : ℝ} (hσ : 0 < σ) (β ξ : ℝ) :
    tensorGaussianShiftSubspace σ β ξ =
      Gabor.shiftInvariantSubspaceLp (β / 2) ((memLp_two_tensorGaussian hσ ξ).toLp _) := by
  rw [tensorGaussianShiftSubspace]
  split_ifs
  rfl

/-- Exact Fourier transform of the Gaussian generator `φ(t) = exp(-t² / (2 σ²))`. -/
theorem fourier_gaussianGen {σ : ℝ} (hσ : 0 < σ) (γ : ℝ) :
    𝓕 (fun t : ℝ ↦ (gaussianGen σ t : ℂ)) γ =
      ((Real.sqrt (2 * Real.pi) * σ *
        Real.exp (-2 * Real.pi ^ 2 * σ ^ 2 * γ ^ 2) : ℝ) : ℂ) := by
  have hb : ((- (1 / (2 * σ ^ 2)) : ℝ) : ℂ).re < 0 := by
    rw [Complex.ofReal_re, neg_lt_zero]; positivity
  have hint :
      𝓕 (fun t : ℝ ↦ (gaussianGen σ t : ℂ)) γ =
        ∫ t : ℝ, Complex.exp (((- (1 / (2 * σ ^ 2)) : ℝ) : ℂ) * (t : ℂ) ^ 2 +
          (-2 * Real.pi * Complex.I * (γ : ℂ)) * (t : ℂ) + 0) := by
    rw [Real.fourier_eq']
    refine integral_congr_ae (.of_forall fun t ↦ ?_)
    dsimp only
    rw [gaussianGen_apply, smul_eq_mul, RCLike.inner_apply, conj_trivial, Complex.ofReal_exp,
      ← Complex.exp_add, add_zero]
    congr 1; push_cast; ring
  rw [hint, integral_cexp_quadratic hb]
  have hsqrt : (Real.pi / -((- (1 / (2 * σ ^ 2)) : ℝ) : ℂ)) ^ (1 / 2 : ℂ) =
      ((Real.sqrt (2 * Real.pi) * σ : ℝ) : ℂ) := by
    have hpos : (0 : ℝ) ≤ 2 * Real.pi * σ ^ 2 := by positivity
    rw [show (Real.pi : ℂ) / -((- (1 / (2 * σ ^ 2)) : ℝ) : ℂ) =
        ((2 * Real.pi * σ ^ 2 : ℝ) : ℂ) by push_cast; field_simp,
      show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num,
      ← Complex.ofReal_cpow hpos, ← Real.sqrt_eq_rpow, Real.sqrt_mul (by positivity),
      Real.sqrt_sq hσ.le]
  have hexp :
      Complex.exp (0 - (-2 * Real.pi * Complex.I * (γ : ℂ)) ^ 2 /
          (4 * ((- (1 / (2 * σ ^ 2)) : ℝ) : ℂ))) =
        ((Real.exp (-2 * Real.pi ^ 2 * σ ^ 2 * γ ^ 2) : ℝ) : ℂ) := by
    rw [Complex.ofReal_exp]; congr 1; push_cast
    have hσ' : (σ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hσ.ne'
    field_simp [hσ']; ring_nf; simp [Complex.I_sq]
  rw [hsqrt, hexp, ← Complex.ofReal_mul]

/-- Exact Fourier transform of the shifted conjugate Gaussian product
`φ_ξ(t) = φ(t - ξ) conj(φ(t))`. -/
theorem fourier_tensorGaussian {σ : ℝ} (hσ : 0 < σ) (ξ γ : ℝ) :
    𝓕 (tensorProd (fun t : ℝ ↦ (gaussianGen σ t : ℂ)) ξ) γ =
      ((Real.sqrt Real.pi * σ * Real.exp (-ξ ^ 2 / (4 * σ ^ 2)) *
        Real.exp (-Real.pi ^ 2 * σ ^ 2 * γ ^ 2) : ℝ) : ℂ) *
        Complex.exp (-(Real.pi * γ * ξ : ℝ) * Complex.I) := by
  have hb : ((- (1 / σ ^ 2) : ℝ) : ℂ).re < 0 := by
    rw [Complex.ofReal_re, neg_lt_zero]; positivity
  have hint :
      𝓕 (tensorProd (fun t : ℝ ↦ (gaussianGen σ t : ℂ)) ξ) γ =
        ∫ t : ℝ, Complex.exp (((- (1 / σ ^ 2) : ℝ) : ℂ) * (t : ℂ) ^ 2 +
          (((ξ / σ ^ 2 : ℝ) : ℂ) - 2 * Real.pi * Complex.I * (γ : ℂ)) * (t : ℂ) +
          ((-(ξ ^ 2 / (2 * σ ^ 2)) : ℝ) : ℂ)) := by
    rw [Real.fourier_eq']
    refine integral_congr_ae (.of_forall fun t ↦ ?_)
    dsimp only
    rw [tensorProd_apply, gaussianGen_apply, gaussianGen_apply, Complex.star_def,
      Complex.conj_ofReal, smul_eq_mul, RCLike.inner_apply, conj_trivial,
      Complex.ofReal_exp, Complex.ofReal_exp, ← Complex.exp_add, ← Complex.exp_add]
    congr 1; push_cast
    have hσ' : (σ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hσ.ne'
    field_simp [hσ']; ring
  rw [hint, integral_cexp_quadratic hb]
  have hsqrt : (Real.pi / -((- (1 / σ ^ 2) : ℝ) : ℂ)) ^ (1 / 2 : ℂ) =
      ((Real.sqrt Real.pi * σ : ℝ) : ℂ) := by
    have hpos : (0 : ℝ) ≤ Real.pi * σ ^ 2 := by positivity
    rw [show (Real.pi : ℂ) / -((- (1 / σ ^ 2) : ℝ) : ℂ) = ((Real.pi * σ ^ 2 : ℝ) : ℂ) by
        push_cast; field_simp,
      show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num,
      ← Complex.ofReal_cpow hpos, ← Real.sqrt_eq_rpow, Real.sqrt_mul Real.pi_pos.le,
      Real.sqrt_sq hσ.le]
  have hexp :
      Complex.exp (((-(ξ ^ 2 / (2 * σ ^ 2)) : ℝ) : ℂ) -
          (((ξ / σ ^ 2 : ℝ) : ℂ) - 2 * Real.pi * Complex.I * (γ : ℂ)) ^ 2 /
            (4 * ((- (1 / σ ^ 2) : ℝ) : ℂ))) =
        ((Real.exp (-ξ ^ 2 / (4 * σ ^ 2)) *
          Real.exp (-Real.pi ^ 2 * σ ^ 2 * γ ^ 2) : ℝ) : ℂ) *
          Complex.exp (-(Real.pi * γ * ξ : ℝ) * Complex.I) := by
    rw [Complex.ofReal_mul, Complex.ofReal_exp, Complex.ofReal_exp, ← Complex.exp_add,
      ← Complex.exp_add]
    congr 1; push_cast
    have hσ' : (σ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hσ.ne'
    field_simp [hσ']; ring_nf; simp only [Complex.I_sq]; ring
  rw [hsqrt, hexp]; push_cast; ring

/-! ### Wiener Shift-Space Membership and `ℓ^∞` Series Convergence -/

private lemma exp_decay_of_gaussian {α : ℝ} (hα : 0 < α) (x : ℝ) :
    Real.exp (-α * x ^ 2) ≤ Real.exp α * Real.exp (-α * |x|) := by
  rw [← Real.exp_add, Real.exp_le_exp]
  have habs : |x| ≤ x ^ 2 + 1 := by
    rcases le_total |x| 1 with h1 | h1
    · linarith [sq_nonneg x]
    · nlinarith [sq_abs x]
  nlinarith

/-- The Gaussian generator `gaussianGen σ` belongs to the Wiener shift space `W(L^∞, ℓ^1)`
for every `σ > 0`. -/
theorem memWienerShiftSpace_gaussianGen {σ : ℝ} (hσ : 0 < σ) :
    Gabor.MemWienerShiftSpace (fun t : ℝ ↦ (gaussianGen σ t : ℂ)) := by
  have hα : 0 < 1 / (2 * σ ^ 2) := by positivity
  refine Gabor.memWienerShiftSpace_of_exp_decay
    (by fun_prop : Continuous fun t : ℝ ↦ (gaussianGen σ t : ℂ)).aestronglyMeasurable
    hα (Real.exp_pos (1 / (2 * σ ^ 2))).le fun t ↦ ?_
  rw [Complex.norm_real, gaussianGen_apply, Real.norm_of_nonneg (Real.exp_nonneg _),
    show -t ^ 2 / (2 * σ ^ 2) = -(1 / (2 * σ ^ 2)) * t ^ 2 by ring]
  exact exp_decay_of_gaussian hα t

/-- The tensor Gaussian generator `tensorProd (gaussianGen σ) ξ` belongs to `W(L^∞, ℓ^1)`
for every `σ > 0` and `ξ : ℝ`. -/
theorem memWienerShiftSpace_tensorGaussian {σ : ℝ} (hσ : 0 < σ) (ξ : ℝ) :
    Gabor.MemWienerShiftSpace (tensorProd (fun t : ℝ ↦ (gaussianGen σ t : ℂ)) ξ) := by
  have hα : 0 < 1 / σ ^ 2 := by positivity
  have hC : 0 ≤ Real.exp (-ξ ^ 2 / (4 * σ ^ 2)) * Real.exp (1 / σ ^ 2) *
      Real.exp ((1 / σ ^ 2) * |ξ / 2|) := by positivity
  refine Gabor.memWienerShiftSpace_of_exp_decay
    (by fun_prop : Continuous
      (tensorProd (fun t : ℝ ↦ (gaussianGen σ t : ℂ)) ξ)).aestronglyMeasurable
    hα hC fun t ↦ ?_
  have hnorm : ‖tensorProd (fun t : ℝ ↦ (gaussianGen σ t : ℂ)) ξ t‖ =
      Real.exp (-ξ ^ 2 / (4 * σ ^ 2)) * Real.exp (-(1 / σ ^ 2) * (t - ξ / 2) ^ 2) := by
    rw [tensorProd_apply, Complex.star_def, Complex.conj_ofReal, norm_mul, Complex.norm_real,
      Complex.norm_real, gaussianGen_apply, gaussianGen_apply,
      Real.norm_of_nonneg (Real.exp_nonneg _), Real.norm_of_nonneg (Real.exp_nonneg _),
      ← Real.exp_add, ← Real.exp_add]
    congr 1; field_simp; ring
  rw [hnorm]
  have hdec := exp_decay_of_gaussian hα (t - ξ / 2)
  have htri : |t| - |ξ / 2| ≤ |t - ξ / 2| := by
    have h := abs_add_le (t - ξ / 2) (ξ / 2); rw [sub_add_cancel] at h; linarith
  have hexp2 : Real.exp (-(1 / σ ^ 2) * |t - ξ / 2|) ≤
      Real.exp ((1 / σ ^ 2) * |ξ / 2|) * Real.exp (-(1 / σ ^ 2) * |t|) := by
    rw [← Real.exp_add, Real.exp_le_exp]; nlinarith
  calc Real.exp (-ξ ^ 2 / (4 * σ ^ 2)) * Real.exp (-(1 / σ ^ 2) * (t - ξ / 2) ^ 2)
      ≤ Real.exp (-ξ ^ 2 / (4 * σ ^ 2)) *
          (Real.exp (1 / σ ^ 2) * Real.exp (-(1 / σ ^ 2) * |t - ξ / 2|)) :=
        mul_le_mul_of_nonneg_left hdec (Real.exp_nonneg _)
    _ ≤ Real.exp (-ξ ^ 2 / (4 * σ ^ 2)) *
          (Real.exp (1 / σ ^ 2) *
            (Real.exp ((1 / σ ^ 2) * |ξ / 2|) * Real.exp (-(1 / σ ^ 2) * |t|))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hexp2 (Real.exp_nonneg _))
          (Real.exp_nonneg _)
    _ = _ := by ring

/-- Pointwise summability and uniform boundedness of `shiftInvariantSeries` for any window in
`W(L^∞, ℓ^1)` with step size `β > 0` and coefficients in `ℓ^∞(ℤ)`. -/
theorem summable_and_bound_shiftInvariantSeries_of_memWiener {h : ℝ → ℂ}
    (hh : Gabor.MemWienerShiftSpace h) {β : ℝ} (hβ : 0 < β) {c : ℤ → ℂ} (hc : Memℓp c ⊤) :
    ∃ M : ℝ, 0 ≤ M ∧
      (∀ t : ℝ, Summable (fun k : ℤ ↦ ‖c k * h (t - β * k)‖)) ∧
      (∀ t : ℝ, ‖shiftInvariantSeries h β c t‖ ≤ M) := by
  obtain ⟨C, hC0, hC⟩ := hh.summable_shift_scaled hβ
  obtain ⟨B, hB⟩ := memℓp_infty_iff.mp hc
  let B' : ℝ := max B 0
  have hB'0 : 0 ≤ B' := le_max_right B 0
  have hc_le : ∀ k : ℤ, ‖c k‖ ≤ B' := fun k ↦
    (hB (Set.mem_range_self k)).trans (le_max_left B 0)
  have hsum_pos (t : ℝ) : Summable (fun k : ℤ ↦ ‖h (t - β * k)‖) :=
    ((Equiv.neg ℤ).summable_iff.mpr (hC t).1).congr fun k ↦ by
      simp [sub_eq_add_neg, mul_neg]
  have hsum_term (t : ℝ) : Summable (fun k : ℤ ↦ ‖c k * h (t - β * k)‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
      (fun k ↦ by rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hc_le k) (norm_nonneg _))
      ((hsum_pos t).mul_left B')
  refine ⟨B' * C, mul_nonneg hB'0 hC0, hsum_term, fun t ↦ ?_⟩
  have htsum_eq : (∑' k : ℤ, ‖h (t - β * k)‖) = ∑' k : ℤ, ‖h (t + β * k)‖ := by
    rw [← (Equiv.neg ℤ).tsum_eq]
    exact tsum_congr fun k ↦ by simp [sub_eq_add_neg, mul_neg]
  calc ‖shiftInvariantSeries h β c t‖
      = ‖∑' k : ℤ, c k * h (t - β * k)‖ := rfl
    _ ≤ ∑' k : ℤ, ‖c k * h (t - β * k)‖ := norm_tsum_le_tsum_norm (hsum_term t)
    _ ≤ ∑' k : ℤ, B' * ‖h (t - β * k)‖ :=
        (hsum_term t).tsum_le_tsum
          (fun k ↦ by rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hc_le k) (norm_nonneg _))
          ((hsum_pos t).mul_left B')
    _ = B' * ∑' k : ℤ, ‖h (t - β * k)‖ := tsum_mul_left
    _ = B' * ∑' k : ℤ, ‖h (t + β * k)‖ := by rw [htsum_eq]
    _ ≤ B' * C := mul_le_mul_of_nonneg_left (hC t).2 hB'0

/-- Equivalence between `MemShiftInvariantInfty σ β f` and `ℓ^∞(ℤ)` series representation
when `σ > 0` and `β > 0`. -/
theorem memShiftInvariantInfty_iff_exists_memℓp {σ β : ℝ} (hσ : 0 < σ) (hβ : 0 < β)
    {f : ℝ → ℂ} :
    MemShiftInvariantInfty σ β f ↔
      ∃ c : ℤ → ℂ, Memℓp c ⊤ ∧
        f = shiftInvariantSeries (fun t ↦ (gaussianGen σ t : ℂ)) β c := by
  refine ⟨fun ⟨c, hc, _, hf⟩ ↦ ⟨c, hc, hf⟩, fun ⟨c, hc, hf⟩ ↦ ?_⟩
  obtain ⟨_, _, hsum, _⟩ :=
    summable_and_bound_shiftInvariantSeries_of_memWiener (memWienerShiftSpace_gaussianGen hσ) hβ hc
  exact ⟨c, hc, fun t ↦ (hsum t).of_norm, hf⟩

/-- Equivalence between `MemGenShiftInvariantInfty (tensorProd (gaussianGen σ) ξ) (β / 2) f`
and `ℓ^∞(ℤ)` series representation when `σ > 0` and `β > 0`. -/
theorem memGenShiftInvariantInfty_tensorGaussian_iff {σ β : ℝ} (hσ : 0 < σ) (hβ : 0 < β)
    (ξ : ℝ) {f : ℝ → ℂ} :
    MemGenShiftInvariantInfty (tensorProd (fun t ↦ (gaussianGen σ t : ℂ)) ξ) (β / 2) f ↔
      ∃ c : ℤ → ℂ, Memℓp c ⊤ ∧
        f = shiftInvariantSeries (tensorProd (fun t : ℝ ↦ (gaussianGen σ t : ℂ)) ξ) (β / 2) c := by
  refine ⟨fun ⟨c, hc, _, hf⟩ ↦ ⟨c, hc, hf⟩, fun ⟨c, hc, hf⟩ ↦ ?_⟩
  obtain ⟨_, _, hsum, _⟩ :=
    summable_and_bound_shiftInvariantSeries_of_memWiener
      (memWienerShiftSpace_tensorGaussian hσ ξ) (half_pos hβ) hc
  exact ⟨c, hc, fun t ↦ (hsum t).of_norm, hf⟩

end Papers.arxiv_2605_07842
