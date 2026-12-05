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

public import Papers.arxiv_2605_07842.TensorShift

import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import TauCeti.Analysis.Fourier.LpSpace

/-!
# Uniqueness and Explicit Reconstruction for STLCT Phase Retrieval

This module formalizes the phaseless coefficient identity and semi-discrete uniqueness /
reconstruction theorems in Section 3 and Appendix A.2 of `arXiv:2605.07842`:

1. **Encoding of biorthogonal coefficients in phaseless STLCT measurements
   (`l2Inner_tensorProd_eq_fourier_stlctLp`, `l2Inner_tensorProd_eq_fourier_stlct`)**.
2. **Semi-discrete uniqueness and explicit reconstruction (`stlct_reconstruction_formula`,
   `phaseEquiv_of_stlct_semiDiscrete_eq`)**, together with the Gabor specialization
   (`gabor_reconstruction_formula`, `phaseEquiv_of_stft_semiDiscrete_eq`).

## Main declarations

* `integrable_norm_stlctLp_sq`, `l2Inner_tensorProd_eq_fourier_stlctLp`
* `integrable_norm_stlct_sq`, `l2Inner_tensorProd_eq_fourier_stlct`
* `tensorProd_eq_tsum_stlct`, `norm_sq_eq_tsum_stlct`, `norm_eq_sqrt_tsum_stlct`
* `stlct_reconstruction_formula`, `phaseEquiv_of_stlct_semiDiscrete_eq`,
  `phaseEquiv_iff_stlct_semiDiscrete_eq`
* `gabor_reconstruction_formula`, `phaseEquiv_of_stft_semiDiscrete_eq`,
  `phaseEquiv_iff_stft_semiDiscrete_eq`

## Source correspondence

Corresponds to Section 3, Section 5, and Appendix A.2 of `stlct_pr_arXiv.tex`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Set Topology
open scoped ENNReal FourierTransform Real InnerProductSpace ComplexConjugate MatrixGroups

namespace Papers.arxiv_2605_07842

/-! ### Subsection 3.1: Phaseless STLCT Coefficient Identity -/

private lemma memLp_two_chirpMod (A : SL(2, ℝ)) {ω : ℝ → ℂ} (hω : MemLp ω 2 volume) :
    MemLp (chirpMod A ω) 2 volume := by
  have hch : Continuous fun t : ℝ ↦
      Complex.exp (Complex.I * Real.pi * ((A 0 0 : ℂ) / (A 0 1 : ℂ)) * (t : ℂ) ^ 2) := by
    fun_prop
  have hmeas : AEStronglyMeasurable (chirpMod A ω) volume :=
    (hch.aestronglyMeasurable.mul hω.aestronglyMeasurable).congr
      (Eventually.of_forall fun t ↦ (chirpMod_apply A ω t).symm)
  refine hω.norm.mono' hmeas (Eventually.of_forall fun t ↦ ?_)
  rw [chirpMod_apply, norm_mul]
  have hexp :
      ‖Complex.exp (Complex.I * Real.pi * ((A 0 0 : ℂ) / (A 0 1 : ℂ)) * (t : ℂ) ^ 2)‖ = 1 := by
    have harg : Complex.I * (Real.pi : ℂ) * ((A 0 0 : ℂ) / (A 0 1 : ℂ)) * (t : ℂ) ^ 2 =
        ((Real.pi * (A 0 0 / A 0 1) * t ^ 2 : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [harg, Complex.norm_exp_ofReal_mul_I]
  rw [hexp, one_mul]

/-- `L¹(ℝ)` integrability of the squared Plancherel STLCT magnitude `s ↦ ‖S_{ω̌}^A f(x, s)‖²`
whenever `0 < A 0 1`, `f ∈ L^∞(ℝ)`, and `ω ∈ L²(ℝ)`. -/
theorem integrable_norm_stlctLp_sq {A : SL(2, ℝ)} (hb : 0 < A 0 1) {f ω : ℝ → ℂ}
    (hf : MemLp f ⊤ volume) (hω : MemLp ω 2 volume) (x : ℝ) :
    Integrable (fun s : ℝ ↦ ‖stlctLp A (chirpMod A ω) f x s‖ ^ 2) volume := by
  have hg := memLp_two_windowedChirp A hf (memLp_two_chirpMod A hω) x
  have hs := memLp_two_stlctLp hb hg
  exact (memLp_two_iff_integrable_sq_norm hs.aestronglyMeasurable).mp hs

private lemma windowedChirp_chirpMod_shift_mul_star {A : SL(2, ℝ)} (hb : A 0 1 ≠ 0)
    (f ω : ℝ → ℂ) (x ξ t : ℝ) :
    windowedChirp A f (chirpMod A ω) x (t - ξ) *
        star (windowedChirp A f (chirpMod A ω) x t) =
      Complex.exp (-2 * Real.pi * Complex.I * (A 0 0 : ℂ) * (x : ℂ) * (ξ : ℂ) / (A 0 1 : ℂ)) *
        (tensorProd f ξ t * star (tensorProd ω ξ (t - x))) := by
  have hb' : (A 0 1 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hb
  rw [windowedChirp_apply, windowedChirp_apply, chirpMod_apply, chirpMod_apply,
    tensorProd_apply, tensorProd_apply]
  simp only [Complex.star_def, map_mul, map_pow, map_div₀, map_neg, Complex.conj_ofReal,
    Complex.conj_I, neg_neg, ← Complex.exp_conj, RingHomCompTriple.comp_apply, RingHom.id_apply]
  have hsub : t - x - ξ = t - ξ - x := by ring
  rw [hsub]
  have hexp :
      Complex.exp (-Complex.I * ↑π * (↑(A 0 0) / ↑(A 0 1)) * ↑(t - ξ - x) ^ 2) *
        Complex.exp (Complex.I * ↑π * (↑(A 0 0) / ↑(A 0 1)) * ↑(t - ξ) ^ 2) *
        Complex.exp (Complex.I * ↑π * (↑(A 0 0) / ↑(A 0 1)) * ↑(t - x) ^ 2) *
        Complex.exp (-Complex.I * ↑π * (↑(A 0 0) / ↑(A 0 1)) * ↑t ^ 2) =
        Complex.exp (-2 * Real.pi * Complex.I * (A 0 0 : ℂ) * (x : ℂ) * (ξ : ℂ) /
          (A 0 1 : ℂ)) := by
    rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
    congr 1; push_cast; field_simp [hb']; ring
  calc f (t - ξ) * (Complex.exp (-Complex.I * ↑π * (↑(A 0 0) / ↑(A 0 1)) * ↑(t - ξ - x) ^ 2) *
          (starRingEnd ℂ) (ω (t - ξ - x))) *
        Complex.exp (Complex.I * ↑π * (↑(A 0 0) / ↑(A 0 1)) * ↑(t - ξ) ^ 2) *
        ((starRingEnd ℂ) (f t) *
          (Complex.exp (Complex.I * ↑π * (↑(A 0 0) / ↑(A 0 1)) * ↑(t - x) ^ 2) * ω (t - x)) *
          Complex.exp (-Complex.I * ↑π * (↑(A 0 0) / ↑(A 0 1)) * ↑t ^ 2))
      = (Complex.exp (-Complex.I * ↑π * (↑(A 0 0) / ↑(A 0 1)) * ↑(t - ξ - x) ^ 2) *
          Complex.exp (Complex.I * ↑π * (↑(A 0 0) / ↑(A 0 1)) * ↑(t - ξ) ^ 2) *
          Complex.exp (Complex.I * ↑π * (↑(A 0 0) / ↑(A 0 1)) * ↑(t - x) ^ 2) *
          Complex.exp (-Complex.I * ↑π * (↑(A 0 0) / ↑(A 0 1)) * ↑t ^ 2)) *
          (f (t - ξ) * (starRingEnd ℂ) (f t) * ((starRingEnd ℂ) (ω (t - ξ - x)) * ω (t - x))) := by
        ring
    _ = _ := by rw [hexp]

/-- Encoding of biorthogonal inner products in phaseless `L²`-STLCT measurements:
for `0 < A 0 1`, `f ∈ L^∞(ℝ)`, `ω ∈ L²(ℝ)`, and `x, ξ : ℝ`,
`⟪f_ξ, T_x ω_ξ⟫ = exp(2π i a x ξ / b) (𝓕 ‖S_{ω̌}^A f(x, ·)‖²)(ξ / b)`. -/
theorem l2Inner_tensorProd_eq_fourier_stlctLp {A : SL(2, ℝ)} (hb : 0 < A 0 1)
    {f ω : ℝ → ℂ} (hf : MemLp f ⊤ volume) (hω : MemLp ω 2 volume) (x ξ : ℝ) :
    l2Inner (tensorProd f ξ) (fun t : ℝ ↦ tensorProd ω ξ (t - x)) =
      Complex.exp (2 * Real.pi * Complex.I * (A 0 0 : ℂ) * (x : ℂ) * (ξ : ℂ) / (A 0 1 : ℂ)) *
        𝓕 (fun s : ℝ ↦ (‖stlctLp A (chirpMod A ω) f x s‖ ^ 2 : ℂ)) (ξ / A 0 1) := by
  let g : ℝ → ℂ := windowedChirp A f (chirpMod A ω) x
  have hg : MemLp g 2 volume := memLp_two_windowedChirp A hf (memLp_two_chirpMod A hω) x
  have hg_shift : MemLp (fun t : ℝ ↦ g (t - ξ)) 2 volume :=
    hg.comp_measurePreserving (measurePreserving_sub_right volume ξ)
  let gLp : Lp ℂ 2 (volume : Measure ℝ) := hg.toLp g
  let G : Lp ℂ 2 (volume : Measure ℝ) := Lp.fourierTransformₗᵢ ℝ ℂ gLp
  have htr_eq : hg_shift.toLp (fun t : ℝ ↦ g (t - ξ)) = Gabor.translateLp ξ gLp := by
    apply Lp.ext_iff.mpr
    have htr_ae : (fun t : ℝ ↦ g (t - ξ)) =ᵐ[volume] Gabor.translateFun ξ g :=
      Eventually.of_forall fun t ↦ (Gabor.translateFun_apply ξ g t).symm
    exact hg_shift.coeFn_toLp.trans (htr_ae.trans (Gabor.coeFn_translateLp_toLp ξ hg).symm)
  have hinner_planch :
      l2Inner (fun t : ℝ ↦ g (t - ξ)) g =
        ∫ u : ℝ, (‖(G : ℝ → ℂ) u‖ ^ 2 : ℂ) *
          Complex.exp (-2 * Real.pi * Complex.I * (ξ : ℂ) * (u : ℂ)) := by
    rw [l2Inner_eq_lp_inner hg_shift hg, htr_eq,
      ← (Lp.fourierTransformₗᵢ ℝ ℂ).inner_map_map gLp (Gabor.translateLp ξ gLp),
      Gabor.fourierTransform_translateLp]
    change ⟪G, Gabor.modulateLp (-ξ) G⟫_ℂ = _
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [Gabor.coeFn_modulateLp (-ξ) G] with u hu
    rw [hu, Gabor.modulateFun_apply, RCLike.inner_apply]
    have hnorm_sq : (G : ℝ → ℂ) u * (starRingEnd ℂ) ((G : ℝ → ℂ) u) =
        (‖(G : ℝ → ℂ) u‖ ^ 2 : ℂ) := by
      rw [mul_comm, Complex.conj_mul']
    calc Complex.exp (2 * ↑π * Complex.I * ↑(-ξ) * ↑u) * (G : ℝ → ℂ) u *
          (starRingEnd ℂ) ((G : ℝ → ℂ) u)
        = ((G : ℝ → ℂ) u * (starRingEnd ℂ) ((G : ℝ → ℂ) u)) *
            Complex.exp (2 * ↑π * Complex.I * ↑(-ξ) * ↑u) := by ring
      _ = (‖(G : ℝ → ℂ) u‖ ^ 2 : ℂ) *
            Complex.exp (-2 * Real.pi * Complex.I * (ξ : ℂ) * (u : ℂ)) := by
          rw [hnorm_sq]; congr 2; push_cast; ring
  have hnorm_stlct (s : ℝ) :
      ‖stlctLp A (chirpMod A ω) f x s‖ ^ 2 = (A 0 1)⁻¹ * ‖(G : ℝ → ℂ) (s / A 0 1)‖ ^ 2 := by
    rw [stlctLp_of_memLp hg s, norm_mul, norm_mul, mul_pow, mul_pow]
    have hch : ‖Complex.exp (Complex.I * Real.pi * ((A 1 1 : ℂ) / (A 0 1 : ℂ)) * (s : ℂ) ^ 2)‖ =
        1 := by
      have harg : Complex.I * (Real.pi : ℂ) * ((A 1 1 : ℂ) / (A 0 1 : ℂ)) * (s : ℂ) ^ 2 =
          ((Real.pi * (A 1 1 / A 0 1) * s ^ 2 : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [harg, Complex.norm_exp_ofReal_mul_I]
    have hpre : ‖1 / (Complex.I * (A 0 1 : ℂ)) ^ (1 / 2 : ℂ)‖ ^ 2 = (A 0 1)⁻¹ := by
      have hne : Complex.I * (A 0 1 : ℂ) ≠ 0 :=
        mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hb.ne')
      rw [one_div, norm_inv, inv_pow, Complex.norm_cpow_of_ne_zero hne]
      simp only [div_ofNat_re, one_re, div_ofNat_im, one_im, zero_div, mul_zero,
        Real.exp_zero, div_one, norm_mul, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs,
        one_mul, abs_of_pos hb]
      rw [← Real.sqrt_eq_rpow, Real.sq_sqrt hb.le]
    rw [hch, one_pow, mul_one, hpre]
  have hfour_eq :
      𝓕 (fun s : ℝ ↦ (‖stlctLp A (chirpMod A ω) f x s‖ ^ 2 : ℂ)) (ξ / A 0 1) =
        ∫ u : ℝ, (‖(G : ℝ → ℂ) u‖ ^ 2 : ℂ) *
          Complex.exp (-2 * Real.pi * Complex.I * (ξ : ℂ) * (u : ℂ)) := by
    rw [Real.fourier_eq']
    have hbC : (A 0 1 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hb.ne'
    have hsub_int := Measure.integral_comp_div
      (fun u : ℝ ↦ (‖(G : ℝ → ℂ) u‖ ^ 2 : ℂ) *
        Complex.exp (-2 * Real.pi * Complex.I * (ξ : ℂ) * (u : ℂ))) (A 0 1)
    rw [abs_of_pos hb, real_smul] at hsub_int
    have hrhs :
        (∫ u : ℝ, (‖(G : ℝ → ℂ) u‖ ^ 2 : ℂ) *
            Complex.exp (-2 * Real.pi * Complex.I * (ξ : ℂ) * (u : ℂ))) =
          ((A 0 1 : ℂ)⁻¹) * ∫ s : ℝ, (‖(G : ℝ → ℂ) (s / A 0 1)‖ ^ 2 : ℂ) *
            Complex.exp (-2 * Real.pi * Complex.I * (ξ : ℂ) * ((s / A 0 1 : ℝ) : ℂ)) := by
      rw [hsub_int, ← mul_assoc, inv_mul_cancel₀ hbC, one_mul]
    rw [hrhs, ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun s ↦ ?_)
    dsimp only
    have hnormC : (‖stlctLp A (chirpMod A ω) f x s‖ : ℂ) ^ 2 =
        (((A 0 1)⁻¹ * ‖(G : ℝ → ℂ) (s / A 0 1)‖ ^ 2 : ℝ) : ℂ) := by
      exact_mod_cast hnorm_stlct s
    rw [hnormC, smul_eq_mul, RCLike.inner_apply, conj_trivial]
    have harg : (↑(-2 * Real.pi * (ξ / A 0 1 * s)) * Complex.I : ℂ) =
        -2 * Real.pi * Complex.I * (ξ : ℂ) * ((s / A 0 1 : ℝ) : ℂ) := by push_cast; ring
    rw [harg]; push_cast
    field_simp [hbC]
  have hlhs :
      l2Inner (fun t : ℝ ↦ g (t - ξ)) g =
        Complex.exp (-2 * Real.pi * Complex.I * (A 0 0 : ℂ) * (x : ℂ) * (ξ : ℂ) / (A 0 1 : ℂ)) *
          l2Inner (tensorProd f ξ) (fun t : ℝ ↦ tensorProd ω ξ (t - x)) := by
    rw [l2Inner_apply, l2Inner_apply, ← integral_const_mul]
    exact integral_congr_ae
      (.of_forall fun t ↦ windowedChirp_chirpMod_shift_mul_star hb.ne' f ω x ξ t)
  rw [← hfour_eq, hlhs] at hinner_planch
  calc l2Inner (tensorProd f ξ) (fun t : ℝ ↦ tensorProd ω ξ (t - x))
      = Complex.exp (2 * Real.pi * Complex.I * (A 0 0 : ℂ) * (x : ℂ) * (ξ : ℂ) / (A 0 1 : ℂ)) *
          (Complex.exp (-2 * Real.pi * Complex.I * (A 0 0 : ℂ) * (x : ℂ) * (ξ : ℂ) / (A 0 1 : ℂ)) *
            l2Inner (tensorProd f ξ) (fun t : ℝ ↦ tensorProd ω ξ (t - x))) := by
        rw [← mul_assoc, ← Complex.exp_add]
        have hz : 2 * ↑π * Complex.I * ↑(A 0 0) * ↑x * ↑ξ / ↑(A 0 1) +
            -2 * ↑π * Complex.I * ↑(A 0 0) * ↑x * ↑ξ / ↑(A 0 1) = 0 := by ring
        rw [hz, Complex.exp_zero, one_mul]
    _ = _ := by rw [hinner_planch]

private lemma integrable_windowedChirp_chirpMod (A : SL(2, ℝ)) {f ω : ℝ → ℂ}
    (hf : MemLp f ⊤ volume) (hω1 : Integrable ω volume) (x : ℝ) :
    Integrable (windowedChirp A f (chirpMod A ω) x) volume := by
  have hω_tr : Integrable (fun t : ℝ ↦ ω (t - x)) volume := hω1.comp_sub_right x
  have hch : Continuous fun t : ℝ ↦
      Complex.exp (Complex.I * Real.pi * ((A 0 0 : ℂ) / (A 0 1 : ℂ)) * (t : ℂ) ^ 2) := by
    fun_prop
  have hch_tr : Continuous fun t : ℝ ↦
      Complex.exp (Complex.I * Real.pi * ((A 0 0 : ℂ) / (A 0 1 : ℂ)) * ((t - x : ℝ) : ℂ) ^ 2) := by
    fun_prop
  have hmeas : AEStronglyMeasurable (windowedChirp A f (chirpMod A ω) x) volume :=
    ((hf.aestronglyMeasurable.mul
      (hch_tr.aestronglyMeasurable.mul hω_tr.aestronglyMeasurable).star).mul
      hch.aestronglyMeasurable).congr
      (Eventually.of_forall fun t ↦ by
        dsimp only [Pi.mul_apply, Pi.star_apply]
        rw [windowedChirp_apply, chirpMod_apply])
  let C : ℝ := (eLpNormEssSup f volume).toReal
  refine (hω_tr.norm.const_mul C).mono' hmeas ?_
  filter_upwards [ae_le_eLpNormEssSup (f := f) (μ := volume)] with t ht
  have htop : eLpNormEssSup f volume ≠ ⊤ := by
    have hlt := hf.eLpNorm_lt_top.ne
    rwa [eLpNorm_exponent_top hf.aestronglyMeasurable] at hlt
  have hft : ‖f t‖ ≤ C := by simpa [C, toReal_eNorm] using ENNReal.toReal_mono htop ht
  rw [windowedChirp_apply, chirpMod_apply, norm_mul, norm_mul, norm_star, norm_mul]
  have h1 : ‖Complex.exp (Complex.I * Real.pi * ((A 0 0 : ℂ) / (A 0 1 : ℂ)) *
      ((t - x : ℝ) : ℂ) ^ 2)‖ = 1 := by
    have harg : Complex.I * (Real.pi : ℂ) * ((A 0 0 : ℂ) / (A 0 1 : ℂ)) * ((t - x : ℝ) : ℂ) ^ 2 =
        ((Real.pi * (A 0 0 / A 0 1) * (t - x) ^ 2 : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [harg, Complex.norm_exp_ofReal_mul_I]
  have h2 :
      ‖Complex.exp (Complex.I * Real.pi * ((A 0 0 : ℂ) / (A 0 1 : ℂ)) * (t : ℂ) ^ 2)‖ = 1 := by
    have harg : Complex.I * (Real.pi : ℂ) * ((A 0 0 : ℂ) / (A 0 1 : ℂ)) * (t : ℂ) ^ 2 =
        ((Real.pi * (A 0 0 / A 0 1) * t ^ 2 : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [harg, Complex.norm_exp_ofReal_mul_I]
  rw [h1, h2, one_mul, mul_one]
  exact mul_le_mul_of_nonneg_right hft (norm_nonneg _)

/-- `L¹(ℝ)` integrability of the pointwise squared STLCT magnitude `s ↦ ‖S_{ω̌}^A f(x, s)‖²`
when `0 < A 0 1`, `f ∈ L^∞(ℝ)`, and `ω ∈ L¹(ℝ) ∩ L²(ℝ)`. -/
theorem integrable_norm_stlct_sq {A : SL(2, ℝ)} (hb : 0 < A 0 1) {f ω : ℝ → ℂ}
    (hf : MemLp f ⊤ volume) (hω1 : Integrable ω volume) (hω2 : MemLp ω 2 volume) (x : ℝ) :
    Integrable (fun s : ℝ ↦ ‖stlct A (chirpMod A ω) f x s‖ ^ 2) volume := by
  have h1 := integrable_windowedChirp_chirpMod A hf hω1 x
  have h2 := memLp_two_windowedChirp A hf (memLp_two_chirpMod A hω2) x
  have hae := stlctLp_ae_eq_stlct hb h1 h2
  refine (integrable_norm_stlctLp_sq hb hf hω2 x).congr ?_
  filter_upwards [hae] with s hs
  rw [hs]

/-- Pointwise STLCT form of the phaseless inner-product identity when `ω ∈ L¹(ℝ) ∩ L²(ℝ)`. -/
theorem l2Inner_tensorProd_eq_fourier_stlct {A : SL(2, ℝ)} (hb : 0 < A 0 1)
    {f ω : ℝ → ℂ} (hf : MemLp f ⊤ volume) (hω1 : Integrable ω volume) (hω2 : MemLp ω 2 volume)
    (x ξ : ℝ) :
    l2Inner (tensorProd f ξ) (fun t : ℝ ↦ tensorProd ω ξ (t - x)) =
      Complex.exp (2 * Real.pi * Complex.I * (A 0 0 : ℂ) * (x : ℂ) * (ξ : ℂ) / (A 0 1 : ℂ)) *
        𝓕 (fun s : ℝ ↦ (‖stlct A (chirpMod A ω) f x s‖ ^ 2 : ℂ)) (ξ / A 0 1) := by
  rw [l2Inner_tensorProd_eq_fourier_stlctLp hb hf hω2 x ξ]
  congr 1
  rw [Real.fourier_eq', Real.fourier_eq']
  have hae := stlctLp_ae_eq_stlct hb (integrable_windowedChirp_chirpMod A hf hω1 x)
    (memLp_two_windowedChirp A hf (memLp_two_chirpMod A hω2) x)
  refine integral_congr_ae ?_
  filter_upwards [hae] with s hs
  rw [hs]

/-! ### Subsection 3.2: Explicit Reconstruction Formula, Uniqueness, and Gabor Corollary -/

/-- Continuous semi-discrete STLCT expansion of `f_ξ(t)` for `f ∈ V_β^∞(φ)`. -/
theorem tensorProd_eq_tsum_stlct {A : SL(2, ℝ)} (hb : 0 < A 0 1) {σ β : ℝ}
    (hσ : 0 < σ) (hβ : 0 < β) {f : ℝ → ℂ} (hf : MemShiftInvariantInfty σ β f) (ξ t : ℝ) :
    tensorProd f ξ t =
      ∑' n : ℤ,
        Complex.exp (Real.pi * Complex.I * (A 0 0 : ℂ) * (β : ℂ) * (n : ℂ) * (ξ : ℂ) /
          (A 0 1 : ℂ)) *
        (∫ u : ℝ,
          (‖stlct A (chirpMod A (fun s : ℝ ↦ (gaussianGen σ s : ℂ))) f ((β / 2) * n) u‖ ^ 2 : ℂ) *
            Complex.exp (-2 * Real.pi * Complex.I * (ξ : ℂ) * (u : ℂ) / (A 0 1 : ℂ))) *
        dualTensorGaussian σ β ξ (t - (β / 2) * n) := by
  have hf_xi := memGenShiftInvariantInfty_tensorProd hσ hβ hf ξ
  rw [memGenShiftInvariantInfty_iff] at hf_xi
  obtain ⟨d, hd, _, hd_eq⟩ := hf_xi
  obtain ⟨M, hM⟩ := memℓp_infty_iff.mp hd
  have hbio := biorthogonal_expansion_tensorGaussian (hFun := tensorProd f ξ) hσ hβ ξ d
    ⟨M, fun m ↦ hM (Set.mem_range_self m)⟩
    (fun s ↦ by rw [hd_eq, shiftInvariantSeries_apply]) t
  rw [hbio]
  have hf_top := memLp_top_of_memShiftInvariantInfty hσ hβ hf
  refine tsum_congr fun n ↦ ?_
  have hlem4 := l2Inner_tensorProd_eq_fourier_stlct hb hf_top (integrable_gaussianGen hσ)
    (memLp_two_gaussianGen hσ) ((β / 2) * n) ξ
  rw [hlem4]
  congr 1
  have hexp1 :
      2 * (Real.pi : ℂ) * Complex.I * (A 0 0 : ℂ) * (((β / 2) * (n : ℝ) : ℝ) : ℂ) * (ξ : ℂ) /
        (A 0 1 : ℂ) =
      (Real.pi : ℂ) * Complex.I * (A 0 0 : ℂ) * (β : ℂ) * (n : ℂ) * (ξ : ℂ) / (A 0 1 : ℂ) := by
    push_cast; ring
  rw [hexp1]
  congr 1
  rw [Real.fourier_eq']
  refine integral_congr_ae (.of_forall fun u ↦ ?_)
  dsimp only
  rw [smul_eq_mul, RCLike.inner_apply, conj_trivial, mul_comm]
  congr 2; push_cast; ring

/-- Summability of the real squared-amplitude reconstruction series at `ξ = 0` for `f ∈ V_β^∞(φ)`.
-/
theorem summable_norm_sq_stlct_series {A : SL(2, ℝ)} (hb : 0 < A 0 1) {σ β : ℝ}
    (hσ : 0 < σ) (hβ : 0 < β) {f : ℝ → ℂ} (hf : MemShiftInvariantInfty σ β f) (p : ℝ) :
    Summable fun n : ℤ ↦
      (∫ u : ℝ, ‖stlct A (chirpMod A (fun s : ℝ ↦ (gaussianGen σ s : ℂ))) f ((β / 2) * n) u‖ ^ 2) *
        (dualTensorGaussian σ β 0 (p - (β / 2) * n)).re := by
  have hf_top := memLp_top_of_memShiftInvariantInfty hσ hβ hf
  let C : ℝ := (eLpNormEssSup f volume).toReal ^ 2 * (σ * Real.sqrt Real.pi)
  have htop : eLpNormEssSup f volume ≠ ⊤ := by
    have hlt := hf_top.eLpNorm_lt_top.ne
    rwa [eLpNorm_exponent_top hf_top.aestronglyMeasurable] at hlt
  have hint_bound (n : ℤ) :
      ∫ u : ℝ, ‖stlct A (chirpMod A (fun s : ℝ ↦ (gaussianGen σ s : ℂ))) f ((β / 2) * n) u‖ ^ 2 ≤
        C := by
    have hlem4 := l2Inner_tensorProd_eq_fourier_stlct hb hf_top (integrable_gaussianGen hσ)
      (memLp_two_gaussianGen hσ) ((β / 2) * n) 0
    have hfour0 :
        𝓕 (fun s : ℝ ↦ (‖stlct A (chirpMod A (fun s' : ℝ ↦ (gaussianGen σ s' : ℂ))) f
          ((β / 2) * n) s‖ ^ 2 : ℂ)) 0 =
          ((∫ u : ℝ, ‖stlct A (chirpMod A (fun s' : ℝ ↦ (gaussianGen σ s' : ℂ))) f
            ((β / 2) * n) u‖ ^ 2 : ℝ) : ℂ) := by
      rw [Real.fourier_eq']
      simp only [mul_zero, Complex.ofReal_zero, zero_mul, Complex.exp_zero,
        RCLike.inner_apply, conj_trivial, one_smul]
      simp_rw [← Complex.ofReal_pow]
      exact integral_ofReal
    have hexp0 :
        Complex.exp (2 * Real.pi * Complex.I * (A 0 0 : ℂ) * (((β / 2) * (n : ℝ) : ℝ) : ℂ) *
          ((0 : ℝ) : ℂ) / (A 0 1 : ℂ)) = 1 := by
      simp
    rw [hexp0, one_mul, zero_div] at hlem4
    rw [hfour0] at hlem4
    have hre := congrArg Complex.re hlem4.symm
    rw [Complex.ofReal_re] at hre
    rw [hre]
    calc (l2Inner (tensorProd f 0)
            (fun t : ℝ ↦ tensorProd (fun s : ℝ ↦ (gaussianGen σ s : ℂ)) 0
              (t - (β / 2) * n))).re
        ≤ ‖l2Inner (tensorProd f 0)
            (fun t : ℝ ↦ tensorProd (fun s : ℝ ↦ (gaussianGen σ s : ℂ)) 0
              (t - (β / 2) * n))‖ := Complex.re_le_norm _
      _ ≤ ∫ t : ℝ, ‖tensorProd f 0 t *
            star (tensorProd (fun s : ℝ ↦ (gaussianGen σ s : ℂ)) 0 (t - (β / 2) * n))‖ := by
          rw [l2Inner_apply]; exact norm_integral_le_integral_norm _
      _ ≤ ∫ t : ℝ, (eLpNormEssSup f volume).toReal ^ 2 *
            Real.exp (-(1 / σ ^ 2) * (t - (β / 2) * n) ^ 2) := by
          have hg_int : Integrable (fun t : ℝ ↦
              (eLpNormEssSup f volume).toReal ^ 2 *
                Real.exp (-(1 / σ ^ 2) * (t - (β / 2) * n) ^ 2)) volume :=
            ((integrable_exp_neg_mul_sq (by positivity : 0 < 1 / σ ^ 2)).comp_sub_right
              ((β / 2) * n)).const_mul _
          refine integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _) hg_int ?_
          filter_upwards [ae_le_eLpNormEssSup (f := f) (μ := volume)] with t ht
          have hft : ‖f t‖ ≤ (eLpNormEssSup f volume).toReal := by
            simpa [toReal_eNorm] using ENNReal.toReal_mono htop ht
          rw [norm_mul, norm_star, tensorProd_apply, tensorProd_apply, sub_zero, sub_zero,
            norm_mul, norm_star, ← sq, norm_mul, norm_star, Complex.norm_real,
            gaussianGen_apply, Real.norm_of_nonneg (Real.exp_nonneg _), ← sq, ← Real.exp_nat_mul]
          have hexp_eq : (2 : ℕ) * (-(t - (β / 2) * (n : ℝ)) ^ 2 / (2 * σ ^ 2)) =
              -(1 / σ ^ 2) * (t - (β / 2) * (n : ℝ)) ^ 2 := by
            push_cast; field_simp [hσ.ne']
          rw [hexp_eq]
          exact mul_le_mul_of_nonneg_right
            (pow_le_pow_left₀ (norm_nonneg _) hft 2) (Real.exp_nonneg _)
      _ = C := by
          rw [integral_const_mul,
            integral_sub_right_eq_self (fun a : ℝ ↦ Real.exp (-(1 / σ ^ 2) * a ^ 2))
              ((β / 2) * n)]
          have hg := integral_gaussian (1 / σ ^ 2)
          have hsqrt : Real.sqrt (Real.pi / (1 / σ ^ 2)) = σ * Real.sqrt Real.pi := by
            rw [div_div_eq_mul_div, div_one, Real.sqrt_mul Real.pi_pos.le, Real.sqrt_sq hσ.le,
              mul_comm]
          simpa only [C, neg_mul, hsqrt] using congrArg ((eLpNormEssSup f volume).toReal ^ 2 * ·) hg
  have hs_dual := (summable_and_tsum_norm_translate_dualTensorGaussian_le hσ hβ 0 p).1
  refine Summable.of_norm_bounded (hs_dual.mul_left C) fun n ↦ ?_
  rw [Real.norm_eq_abs, abs_mul,
    abs_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)]
  have hd_le : |(dualTensorGaussian σ β 0 (p - (β / 2) * n)).re| ≤
      ‖dualTensorGaussian σ β 0 (p - (β / 2) * n)‖ := Complex.abs_re_le_norm _
  exact mul_le_mul (hint_bound n) hd_le (abs_nonneg _)
    (mul_nonneg (sq_nonneg _) (by positivity))

/-- Squared-modulus identity from semi-discrete phaseless STLCT measurements at any `p : ℝ`. -/
theorem norm_sq_eq_tsum_stlct {A : SL(2, ℝ)} (hb : 0 < A 0 1) {σ β : ℝ}
    (hσ : 0 < σ) (hβ : 0 < β) {f : ℝ → ℂ} (hf : MemShiftInvariantInfty σ β f) (p : ℝ) :
    ‖f p‖ ^ 2 =
      ∑' n : ℤ,
        (∫ u : ℝ,
          ‖stlct A (chirpMod A (fun s : ℝ ↦ (gaussianGen σ s : ℂ))) f ((β / 2) * n) u‖ ^ 2) *
          (dualTensorGaussian σ β 0 (p - (β / 2) * n)).re := by
  have h0 := tensorProd_eq_tsum_stlct hb hσ hβ hf 0 p
  have hlhs : (tensorProd f 0 p).re = ‖f p‖ ^ 2 := by
    rw [tensorProd_apply, sub_zero, Complex.star_def, mul_comm, Complex.conj_mul',
      ← Complex.ofReal_pow, Complex.ofReal_re]
  rw [← hlhs, h0]
  have hterm_eq (n : ℤ) :
      Complex.exp (Real.pi * Complex.I * (A 0 0 : ℂ) * (β : ℂ) * (n : ℂ) * ((0 : ℝ) : ℂ) /
          (A 0 1 : ℂ)) *
        (∫ u : ℝ,
          (‖stlct A (chirpMod A (fun s : ℝ ↦ (gaussianGen σ s : ℂ))) f ((β / 2) * n) u‖ ^ 2 : ℂ) *
            Complex.exp (-2 * Real.pi * Complex.I * ((0 : ℝ) : ℂ) * (u : ℂ) / (A 0 1 : ℂ))) *
        dualTensorGaussian σ β 0 (p - (β / 2) * n) =
      (((∫ u : ℝ,
          ‖stlct A (chirpMod A (fun s : ℝ ↦ (gaussianGen σ s : ℂ))) f ((β / 2) * n) u‖ ^ 2) *
          (dualTensorGaussian σ β 0 (p - (β / 2) * n)).re : ℝ) : ℂ) := by
    have hexp1 :
        Complex.exp (Real.pi * Complex.I * (A 0 0 : ℂ) * (β : ℂ) * (n : ℂ) * ((0 : ℝ) : ℂ) /
          (A 0 1 : ℂ)) = 1 := by
      simp
    have hint_real :
        (∫ u : ℝ,
          (‖stlct A (chirpMod A (fun s : ℝ ↦ (gaussianGen σ s : ℂ))) f ((β / 2) * n) u‖ ^ 2 : ℂ) *
            Complex.exp (-2 * Real.pi * Complex.I * ((0 : ℝ) : ℂ) * (u : ℂ) / (A 0 1 : ℂ))) =
        ((∫ u : ℝ,
          ‖stlct A (chirpMod A (fun s : ℝ ↦ (gaussianGen σ s : ℂ))) f
            ((β / 2) * n) u‖ ^ 2 : ℝ) : ℂ) := by
      have hcongr :
          (fun u : ℝ ↦
            (‖stlct A (chirpMod A (fun s : ℝ ↦ (gaussianGen σ s : ℂ))) f
              ((β / 2) * n) u‖ ^ 2 : ℂ) *
              Complex.exp (-2 * Real.pi * Complex.I * ((0 : ℝ) : ℂ) * (u : ℂ) / (A 0 1 : ℂ))) =
          fun u : ℝ ↦
            ((‖stlct A (chirpMod A (fun s : ℝ ↦ (gaussianGen σ s : ℂ))) f
              ((β / 2) * n) u‖ ^ 2 : ℝ) : ℂ) := by
        funext u
        have hz : -2 * (Real.pi : ℂ) * Complex.I * ((0 : ℝ) : ℂ) * (u : ℂ) / (A 0 1 : ℂ) = 0 := by
          simp
        rw [hz, Complex.exp_zero, mul_one, Complex.ofReal_pow]
      rw [hcongr]
      exact integral_ofReal
    have hd : dualTensorGaussian σ β 0 (p - (β / 2) * n) =
        ((dualTensorGaussian σ β 0 (p - (β / 2) * n)).re : ℂ) :=
      (Complex.conj_eq_iff_re.mp
        (Complex.conj_eq_iff_im.mpr (dualTensorGaussian_im_eq_zero σ β 0 _))).symm
    rw [hexp1, one_mul, hint_real, hd, Complex.ofReal_re, Complex.ofReal_mul]
  rw [tsum_congr hterm_eq, ← Complex.ofReal_tsum, Complex.ofReal_re]

/-- Pointwise modulus recovery formula from semi-discrete phaseless STLCT measurements. -/
theorem norm_eq_sqrt_tsum_stlct {A : SL(2, ℝ)} (hb : 0 < A 0 1) {σ β : ℝ}
    (hσ : 0 < σ) (hβ : 0 < β) {f : ℝ → ℂ} (hf : MemShiftInvariantInfty σ β f) (p : ℝ) :
    ‖f p‖ =
      Real.sqrt
        (∑' n : ℤ,
          (∫ u : ℝ,
            ‖stlct A (chirpMod A (fun s : ℝ ↦ (gaussianGen σ s : ℂ))) f ((β / 2) * n) u‖ ^ 2) *
            (dualTensorGaussian σ β 0 (p - (β / 2) * n)).re) := by
  rw [← norm_sq_eq_tsum_stlct hb hσ hβ hf p, Real.sqrt_sq (norm_nonneg (f p))]

/-- Explicit reconstruction formula for `f ∈ V_β^∞(φ)` from semi-discrete phaseless STLCT
measurements on `(β / 2) ℤ × ℝ` given a reference point `p : ℝ` with `f p ≠ 0`. -/
theorem stlct_reconstruction_formula {A : SL(2, ℝ)} (hb : 0 < A 0 1) {σ β : ℝ}
    (hσ : 0 < σ) (hβ : 0 < β) {f : ℝ → ℂ} (hf : MemShiftInvariantInfty σ β f)
    {p : ℝ} (hp : f p ≠ 0) :
    ∃ τ : ℂ, ‖τ‖ = 1 ∧
      (∀ ξ : ℝ,
        f (p + ξ) =
          τ * ((‖f p‖ : ℂ)⁻¹) *
            ∑' n : ℤ,
              Complex.exp (-Real.pi * Complex.I * (A 0 0 : ℂ) * (β : ℂ) * (n : ℂ) * (ξ : ℂ) /
                (A 0 1 : ℂ)) *
              (∫ t : ℝ,
                (‖stlct A (chirpMod A (fun s : ℝ ↦ (gaussianGen σ s : ℂ))) f
                  ((β / 2) * n) t‖ ^ 2 : ℂ) *
                  Complex.exp (2 * Real.pi * Complex.I * (ξ : ℂ) * (t : ℂ) / (A 0 1 : ℂ))) *
              dualTensorGaussian σ β ξ (p + ξ - (β / 2) * n)) ∧
      ‖f p‖ =
        Real.sqrt
          (∑' n : ℤ,
            (∫ t : ℝ,
              ‖stlct A (chirpMod A (fun s : ℝ ↦ (gaussianGen σ s : ℂ))) f ((β / 2) * n) t‖ ^ 2) *
              (dualTensorGaussian σ β 0 (p - (β / 2) * n)).re) := by
  have hfp_pos : 0 < ‖f p‖ := norm_pos_iff.mpr hp
  have hfpC : (‖f p‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hfp_pos.ne'
  refine ⟨f p / (‖f p‖ : ℂ), by rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hfp_pos.le,
    div_self hfp_pos.ne'], ?_, norm_eq_sqrt_tsum_stlct hb hσ hβ hf p⟩
  intro ξ
  have hrel :
      f (p + ξ) = (f p / (‖f p‖ : ℂ)) * ((‖f p‖ : ℂ)⁻¹) * star (tensorProd f ξ (p + ξ)) := by
    rw [tensorProd_apply, add_sub_cancel_right, star_mul', star_star]
    have hconj : f p * star (f p) = (‖f p‖ : ℂ) ^ 2 := by
      rw [Complex.star_def, mul_comm, Complex.conj_mul']
    calc f (p + ξ)
        = (f p * star (f p)) / ((‖f p‖ : ℂ) ^ 2) * f (p + ξ) := by
          rw [hconj, div_self (pow_ne_zero 2 hfpC), one_mul]
      _ = (f p / (‖f p‖ : ℂ)) * ((‖f p‖ : ℂ)⁻¹) * (star (f p) * f (p + ξ)) := by
          field_simp [hfpC]
  rw [hrel, tensorProd_eq_tsum_stlct hb hσ hβ hf ξ (p + ξ), Complex.star_def, Complex.conj_tsum]
  congr 1
  refine tsum_congr fun n ↦ ?_
  rw [map_mul, map_mul]
  have hd_conj : (starRingEnd ℂ) (dualTensorGaussian σ β ξ (p + ξ - (β / 2) * n)) =
      dualTensorGaussian σ β ξ (p + ξ - (β / 2) * n) :=
    star_dualTensorGaussian σ β ξ (p + ξ - (β / 2) * n)
  have hexp_conj :
      (starRingEnd ℂ)
        (Complex.exp (Real.pi * Complex.I * (A 0 0 : ℂ) * (β : ℂ) * (n : ℂ) * (ξ : ℂ) /
          (A 0 1 : ℂ))) =
        Complex.exp (-Real.pi * Complex.I * (A 0 0 : ℂ) * (β : ℂ) * (n : ℂ) * (ξ : ℂ) /
          (A 0 1 : ℂ)) := by
    rw [← Complex.exp_conj]
    congr 1
    simp only [map_div₀, map_mul, map_intCast, Complex.conj_ofReal, Complex.conj_I]
    ring
  have hint_conj :
      (starRingEnd ℂ)
        (∫ t : ℝ,
          (‖stlct A (chirpMod A (fun s : ℝ ↦ (gaussianGen σ s : ℂ))) f
            ((β / 2) * n) t‖ ^ 2 : ℂ) *
            Complex.exp (-2 * Real.pi * Complex.I * (ξ : ℂ) * (t : ℂ) / (A 0 1 : ℂ))) =
        ∫ t : ℝ,
          (‖stlct A (chirpMod A (fun s : ℝ ↦ (gaussianGen σ s : ℂ))) f
            ((β / 2) * n) t‖ ^ 2 : ℂ) *
            Complex.exp (2 * Real.pi * Complex.I * (ξ : ℂ) * (t : ℂ) / (A 0 1 : ℂ)) := by
    rw [← integral_conj]
    refine integral_congr_ae (.of_forall fun t ↦ ?_)
    dsimp only
    rw [map_mul, ← Complex.exp_conj]
    congr 1
    · rw [← Complex.ofReal_pow]
      exact Complex.conj_ofReal _
    · congr 1
      simp only [map_div₀, map_mul, map_neg, map_ofNat, Complex.conj_ofReal, Complex.conj_I]
      ring
  rw [hexp_conj, hint_conj, hd_conj]

/-- Uniqueness of STLCT phase retrieval in `V_β^∞(φ)` from semi-discrete phaseless measurements
on `(β / 2) ℤ × ℝ`: if `f, g ∈ V_β^∞(φ)` have identical STLCT magnitudes on `(β / 2) ℤ × ℝ`, then
`Gabor.PhaseEquiv f g` holds. -/
theorem phaseEquiv_of_stlct_semiDiscrete_eq {A : SL(2, ℝ)} (hb : 0 < A 0 1) {σ β : ℝ}
    (hσ : 0 < σ) (hβ : 0 < β) {f g : ℝ → ℂ}
    (hf : MemShiftInvariantInfty σ β f) (hg : MemShiftInvariantInfty σ β g)
    (heq : ∀ (n : ℤ) (t : ℝ),
      ‖stlct A (chirpMod A (fun s : ℝ ↦ (gaussianGen σ s : ℂ))) f ((β / 2) * n) t‖ =
        ‖stlct A (chirpMod A (fun s : ℝ ↦ (gaussianGen σ s : ℂ))) g ((β / 2) * n) t‖) :
    Gabor.PhaseEquiv f g := by
  by_cases hf0 : ∀ x : ℝ, f x = 0
  · refine Gabor.phaseEquiv_of_const_mul_unit_norm norm_one fun x ↦ ?_
    have hgx_sq : ‖g x‖ ^ 2 = ‖f x‖ ^ 2 := by
      rw [norm_sq_eq_tsum_stlct hb hσ hβ hg x, norm_sq_eq_tsum_stlct hb hσ hβ hf x]
      exact tsum_congr fun n ↦ by simp_rw [heq n]
    rw [hf0 x, norm_zero, zero_pow (by decide : 2 ≠ 0), sq_eq_zero_iff, norm_eq_zero] at hgx_sq
    rw [hf0 x, hgx_sq, mul_zero]
  · push Not at hf0
    obtain ⟨p, hp⟩ := hf0
    have hnorm_eq : ‖g p‖ = ‖f p‖ := by
      rw [norm_eq_sqrt_tsum_stlct hb hσ hβ hg p, norm_eq_sqrt_tsum_stlct hb hσ hβ hf p]
      congr 1
      exact tsum_congr fun n ↦ by simp_rw [heq n]
    have hgp : g p ≠ 0 := norm_ne_zero_iff.mp (hnorm_eq.trans_ne (norm_ne_zero_iff.mpr hp))
    obtain ⟨τ₁, hτ₁_norm, hτ₁_f, _⟩ := stlct_reconstruction_formula hb hσ hβ hf hp
    obtain ⟨τ₂, hτ₂_norm, hτ₂_g, _⟩ := stlct_reconstruction_formula hb hσ hβ hg hgp
    have hτ₂_ne : τ₂ ≠ 0 := norm_ne_zero_iff.mp (hτ₂_norm.trans_ne one_ne_zero)
    refine Gabor.phaseEquiv_of_const_mul_unit_norm
      (c := τ₁ / τ₂) (by rw [norm_div, hτ₁_norm, hτ₂_norm, div_one]) fun x ↦ ?_
    have hfx := hτ₁_f (x - p)
    have hgx := hτ₂_g (x - p)
    rw [add_sub_cancel p x] at hfx hgx
    have hsum_eq :
        (∑' n : ℤ,
          Complex.exp (-Real.pi * Complex.I * (A 0 0 : ℂ) * (β : ℂ) * (n : ℂ) *
              ((x - p : ℝ) : ℂ) / (A 0 1 : ℂ)) *
            (∫ t : ℝ,
              (‖stlct A (chirpMod A (fun s : ℝ ↦ (gaussianGen σ s : ℂ))) f
                ((β / 2) * n) t‖ ^ 2 : ℂ) *
                Complex.exp (2 * Real.pi * Complex.I * ((x - p : ℝ) : ℂ) * (t : ℂ) /
                  (A 0 1 : ℂ))) *
            dualTensorGaussian σ β (x - p) (x - (β / 2) * n)) =
        ∑' n : ℤ,
          Complex.exp (-Real.pi * Complex.I * (A 0 0 : ℂ) * (β : ℂ) * (n : ℂ) *
              ((x - p : ℝ) : ℂ) / (A 0 1 : ℂ)) *
            (∫ t : ℝ,
              (‖stlct A (chirpMod A (fun s : ℝ ↦ (gaussianGen σ s : ℂ))) g
                ((β / 2) * n) t‖ ^ 2 : ℂ) *
                Complex.exp (2 * Real.pi * Complex.I * ((x - p : ℝ) : ℂ) * (t : ℂ) /
                  (A 0 1 : ℂ))) *
            dualTensorGaussian σ β (x - p) (x - (β / 2) * n) :=
      tsum_congr fun n ↦ by simp_rw [heq n]
    rw [hfx, hgx, hnorm_eq, hsum_eq]
    have hcancel (a b : ℂ) : τ₁ * a * b = τ₁ / τ₂ * (τ₂ * a * b) := by
      field_simp [hτ₂_ne]
    exact hcancel _ _

/-- Equivalence between `Gabor.PhaseEquiv f g` and equality of semi-discrete STLCT magnitudes on
`(β / 2) ℤ × ℝ` for signals `f, g ∈ V_β^∞(φ)`. -/
theorem phaseEquiv_iff_stlct_semiDiscrete_eq {A : SL(2, ℝ)} (hb : 0 < A 0 1) {σ β : ℝ}
    (hσ : 0 < σ) (hβ : 0 < β) {f g : ℝ → ℂ}
    (hf : MemShiftInvariantInfty σ β f) (hg : MemShiftInvariantInfty σ β g) :
    Gabor.PhaseEquiv f g ↔
      ∀ (n : ℤ) (t : ℝ),
        ‖stlct A (chirpMod A (fun s : ℝ ↦ (gaussianGen σ s : ℂ))) f ((β / 2) * n) t‖ =
          ‖stlct A (chirpMod A (fun s : ℝ ↦ (gaussianGen σ s : ℂ))) g ((β / 2) * n) t‖ := by
  refine ⟨fun h n t ↦ ?_, phaseEquiv_of_stlct_semiDiscrete_eq hb hσ hβ hf hg⟩
  rw [Gabor.phaseEquiv_iff] at h
  obtain ⟨θ, hθ⟩ := h
  have hfn : f = fun u : ℝ ↦ Complex.exp (Complex.I * (θ : ℂ)) * g u := funext hθ
  rw [hfn, stlct_apply, stlct_apply]
  have hint :
      (∫ u : ℝ, Complex.exp (Complex.I * (θ : ℂ)) * g u *
          star (chirpMod A (fun s : ℝ ↦ (gaussianGen σ s : ℂ)) (u - (β / 2) * n)) *
          lctKernel A t u) =
        Complex.exp (Complex.I * (θ : ℂ)) *
          ∫ u : ℝ, g u *
            star (chirpMod A (fun s : ℝ ↦ (gaussianGen σ s : ℂ)) (u - (β / 2) * n)) *
            lctKernel A t u := by
    rw [← integral_const_mul]
    exact integral_congr_ae (.of_forall fun u ↦ by dsimp only; ring)
  rw [hint, norm_mul,
    show Complex.I * (θ : ℂ) = (θ : ℂ) * Complex.I by ring,
    Complex.norm_exp_ofReal_mul_I, one_mul]

/-- Gabor reconstruction formula from semi-discrete short-time Fourier transform magnitudes
`‖Gabor.stftFun φ f ((β / 2) n, t)‖` for `f ∈ V_β^∞(φ)` at `p : ℝ` with `f p ≠ 0`, obtained by
specializing `A = Matrix.SpecialLinearGroup.fourierMatrix`. -/
theorem gabor_reconstruction_formula {σ β : ℝ} (hσ : 0 < σ) (hβ : 0 < β)
    {f : ℝ → ℂ} (hf : MemShiftInvariantInfty σ β f) {p : ℝ} (hp : f p ≠ 0) :
    ∃ τ : ℂ, ‖τ‖ = 1 ∧
      (∀ ξ : ℝ,
        f (p + ξ) =
          τ * ((‖f p‖ : ℂ)⁻¹) *
            ∑' n : ℤ,
              (∫ t : ℝ,
                (‖Gabor.stftFun (fun s : ℝ ↦ (gaussianGen σ s : ℂ)) f
                  ((β / 2) * n) t‖ ^ 2 : ℂ) *
                  Complex.exp (2 * Real.pi * Complex.I * (ξ : ℂ) * (t : ℂ))) *
              dualTensorGaussian σ β ξ (p + ξ - (β / 2) * n)) ∧
      ‖f p‖ =
        Real.sqrt
          (∑' n : ℤ,
            (∫ t : ℝ,
              ‖Gabor.stftFun (fun s : ℝ ↦ (gaussianGen σ s : ℂ)) f ((β / 2) * n) t‖ ^ 2) *
              (dualTensorGaussian σ β 0 (p - (β / 2) * n)).re) := by
  have hb : (0 : ℝ) < Matrix.SpecialLinearGroup.fourierMatrix 0 1 := by simp
  obtain ⟨τ, hτ, hrec, hnorm⟩ := stlct_reconstruction_formula hb hσ hβ hf hp
  refine ⟨τ, hτ, fun ξ ↦ ?_, ?_⟩
  · rw [hrec ξ]
    congr 1
    refine tsum_congr fun n ↦ ?_
    simp only [Matrix.SpecialLinearGroup.fourierMatrix_apply_zero_zero,
      Matrix.SpecialLinearGroup.fourierMatrix_apply_zero_one, chirpMod_fourierMatrix,
      stlct_gabor_norm, Complex.ofReal_zero, Complex.ofReal_one, mul_zero, zero_mul,
      Complex.exp_zero, one_mul, div_one]
  · rw [hnorm]
    congr 1
    refine tsum_congr fun n ↦ ?_
    simp only [chirpMod_fourierMatrix, stlct_gabor_norm]

/-- Uniqueness of Gabor phase retrieval in `V_β^∞(φ)` from semi-discrete short-time Fourier
transform magnitudes on `(β / 2) ℤ × ℝ`. -/
theorem phaseEquiv_of_stft_semiDiscrete_eq {σ β : ℝ} (hσ : 0 < σ) (hβ : 0 < β)
    {f g : ℝ → ℂ} (hf : MemShiftInvariantInfty σ β f) (hg : MemShiftInvariantInfty σ β g)
    (heq : ∀ (n : ℤ) (t : ℝ),
      ‖Gabor.stftFun (fun s : ℝ ↦ (gaussianGen σ s : ℂ)) f ((β / 2) * n) t‖ =
        ‖Gabor.stftFun (fun s : ℝ ↦ (gaussianGen σ s : ℂ)) g ((β / 2) * n) t‖) :
    Gabor.PhaseEquiv f g := by
  have hb : (0 : ℝ) < Matrix.SpecialLinearGroup.fourierMatrix 0 1 := by simp
  refine phaseEquiv_of_stlct_semiDiscrete_eq hb hσ hβ hf hg fun n t ↦ ?_
  simpa only [chirpMod_fourierMatrix, stlct_gabor_norm] using heq n t

/-- Equivalence between `Gabor.PhaseEquiv f g` and equality of semi-discrete Gabor STFT magnitudes
on `(β / 2) ℤ × ℝ` for signals `f, g ∈ V_β^∞(φ)`. -/
theorem phaseEquiv_iff_stft_semiDiscrete_eq {σ β : ℝ} (hσ : 0 < σ) (hβ : 0 < β)
    {f g : ℝ → ℂ} (hf : MemShiftInvariantInfty σ β f) (hg : MemShiftInvariantInfty σ β g) :
    Gabor.PhaseEquiv f g ↔
      ∀ (n : ℤ) (t : ℝ),
        ‖Gabor.stftFun (fun s : ℝ ↦ (gaussianGen σ s : ℂ)) f ((β / 2) * n) t‖ =
          ‖Gabor.stftFun (fun s : ℝ ↦ (gaussianGen σ s : ℂ)) g ((β / 2) * n) t‖ := by
  have hb : (0 : ℝ) < Matrix.SpecialLinearGroup.fourierMatrix 0 1 := by simp
  simpa only [chirpMod_fourierMatrix, stlct_gabor_norm] using
    phaseEquiv_iff_stlct_semiDiscrete_eq hb hσ hβ hf hg

end Papers.arxiv_2605_07842
