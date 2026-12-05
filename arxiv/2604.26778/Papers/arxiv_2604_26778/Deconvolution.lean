module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Weijiang Zhao, Yifeng Xiong, "Input
   Distribution Design for Ranging-Oriented OFDM-ISAC Systems Under Frequency-Selective Fading",
   arXiv:2604.26778 (v1), https://arxiv.org/abs/2604.26778. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Entropy.JaynesEntropy.Basic

import Papers.arxiv_2604_26778.MaxEntropyBase
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Complex Gaussian Noise Moments, Subcarrier Output Moments, and Deconvolution Tightness

Formalization of Section 4.1 (, ,
, eqs. (23)–(26)), Section 4.2 Algorithm 2 raw updates (lines 370–374),
and Section 6 (eq. (42)) of Weijiang Zhao and Yifeng Xiong, *"Input Distribution Design for
Ranging-Oriented OFDM-ISAC Systems Under Frequency-Selective Fading"* (`arXiv:2604.26778`).

## Main declarations

- `complexStdNormalPDF`, mass, moments (orders 1–4), symmetry moments, and differential entropy.
- `norm_add_sq_complex`, `norm_add_pow_four_complex`, subcarrier output moment identities,
  `subcarrierOutputMoment2`, `subcarrierOutputMoment4`, `posPart`, `rawPowerUpdate`,
  `rawDistortionUpdate`, `channelOutputDensity`, `HasComplexMoments`, and radial mixture witnesses.
- `singleSubcarrierMaxOutputEntropy`, `maxEntUpperBound`, `bddAbove_maxEntUpperBound`,
  `nonempty_singleSubcarrierMaxOutputEntropy_set`,
  `singleSubcarrierMaxOutputEntropy_le_maxEntUpperBound`,
  `hasComplexMoments_of_channelOutputDensity_eq_ae`,
  `singleSubcarrierMaxOutputEntropy_eq_maxEntUpperBound_of_deconvolution`, and
  `exists_singleSubcarrier_deconvolution_witness`.

## Source correspondence

Section 4.1 eqs. (23)–(26) & Section 6 eq. (42): subcarrier moments, `HasComplexMoments`,
`singleSubcarrierMaxOutputEntropy`, `maxEntUpperBound`, and deconvolution tightness;
Section 4.2 lines 354, 370–374: `posPart`, `rawPowerUpdate`, `rawDistortionUpdate`.
-/

public section

open Filter InformationTheory MeasureTheory PaperLib.InformationTheory Real Set
open scoped Real Topology ENNReal

namespace Papers.arxiv_2604_26778

private lemma integrable_add_fn {μ : Measure ℂ} {f g : ℂ → ℝ}
    (hf : Integrable f μ) (hg : Integrable g μ) : Integrable (fun x ↦ f x + g x) μ := hf.add hg

/-! ### 1. Standard circularly symmetric complex Gaussian density `CN(0, 1)` -/

section ComplexStdNormal

/-- Standard complex Gaussian density $p_{\rv{n}}(n) = \pi^{-1} \exp(-\|n\|^2)$. -/
noncomputable def complexStdNormalPDF (n : ℂ) : ℝ := Real.pi⁻¹ * Real.exp (-‖n‖ ^ 2)

/-- Definitional unfolding of `complexStdNormalPDF`. -/
theorem complexStdNormalPDF_def (n : ℂ) :
    complexStdNormalPDF n = Real.pi⁻¹ * Real.exp (-‖n‖ ^ 2) := by rfl

/-- Strict positivity of `complexStdNormalPDF`. -/
theorem complexStdNormalPDF_pos (n : ℂ) : 0 < complexStdNormalPDF n :=
  mul_pos (inv_pos.mpr Real.pi_pos) (Real.exp_pos _)

/-- Nonnegativity of `complexStdNormalPDF`. -/
theorem complexStdNormalPDF_nonneg (n : ℂ) : 0 ≤ complexStdNormalPDF n :=
  (complexStdNormalPDF_pos n).le

/-- Uniform bound `complexStdNormalPDF n ≤ π⁻¹`. -/
theorem complexStdNormalPDF_le_inv_pi (n : ℂ) : complexStdNormalPDF n ≤ Real.pi⁻¹ :=
  mul_le_of_le_one_right (inv_nonneg.mpr Real.pi_pos.le)
    (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg _)))

/-- Continuity of `complexStdNormalPDF`. -/
theorem continuous_complexStdNormalPDF : Continuous complexStdNormalPDF :=
  continuous_const.mul (Real.continuous_exp.comp (continuous_norm.pow 2).neg)

private lemma pow_mul_std_eq (k : ℕ) : (fun n : ℂ ↦ (‖n‖ ^ 2) ^ k * complexStdNormalPDF n) =
    fun n : ℂ ↦ (fun η : ℝ ↦ Real.pi⁻¹ * (η ^ k * Real.exp (-η))) (‖n‖ ^ 2) :=
  funext fun n ↦ by dsimp only; rw [complexStdNormalPDF_def]; ring

private lemma integrable_pow_mul_std (k : ℕ) :
    Integrable (fun n : ℂ ↦ (‖n‖ ^ 2) ^ k * complexStdNormalPDF n) volume := by
  rw [pow_mul_std_eq k]
  exact integrable_complex_comp_norm_sq (continuous_const.mul ((continuous_pow k).mul
    (Real.continuous_exp.comp continuous_neg))) ((Real.GammaIntegral_convergent
    (Nat.cast_add_one_pos k)).congr_fun (fun η _ ↦ by
      simp only [Pi.mul_apply, Function.comp_apply, add_sub_cancel_right, Real.rpow_natCast,
        mul_comm]) measurableSet_Ioi |>.const_mul _)

private lemma integral_pow_mul_std (k : ℕ) :
    ∫ n : ℂ, (‖n‖ ^ 2) ^ k * complexStdNormalPDF n = (Nat.factorial k : ℝ) := by
  rw [pow_mul_std_eq k, integral_complex_comp_norm_sq fun η ↦ Real.pi⁻¹ * (η ^ k * Real.exp (-η)),
    integral_const_mul, setIntegral_congr_fun measurableSet_Ioi (fun _ _ ↦ by
      dsimp only; rw [add_sub_cancel_right, Real.rpow_natCast, mul_comm] : Set.EqOn
        (fun η : ℝ ↦ η ^ k * Real.exp (-η)) (fun η ↦ Real.exp (-η) * η ^ (((k : ℝ) + 1) - 1))
        (Set.Ioi 0)), ← Real.Gamma_eq_integral (Nat.cast_add_one_pos k),
    Real.Gamma_nat_eq_factorial, ← mul_assoc, mul_inv_cancel₀ Real.pi_pos.ne', one_mul]

/-- Integrability of `complexStdNormalPDF` on `ℂ`. -/
theorem integrable_complexStdNormalPDF : Integrable complexStdNormalPDF volume := by
  simpa only [pow_zero, one_mul] using integrable_pow_mul_std 0

/-- Normalization $\int_{\mathbb{C}} p_{\rv{n}}(n)\,\mathrm{d}n = 1$. -/
theorem integral_complexStdNormalPDF : ∫ n : ℂ, complexStdNormalPDF n = 1 := by
  simpa only [pow_zero, one_mul, Nat.factorial_zero, Nat.cast_one] using integral_pow_mul_std 0

/-- `complexStdNormalPDF` is a probability density on `ℂ`. -/
theorem isProbDensity_complexStdNormalPDF : IsProbDensity volume complexStdNormalPDF :=
  isProbDensity_iff.mpr ⟨continuous_complexStdNormalPDF.aemeasurable, ae_of_all _
    complexStdNormalPDF_nonneg, integrable_complexStdNormalPDF, integral_complexStdNormalPDF⟩

/-- Integrability of $n \mapsto \|n\|^2 p_{\rv{n}}(n)$. -/
theorem integrable_norm_sq_mul_complexStdNormalPDF :
    Integrable (fun n : ℂ ↦ ‖n‖ ^ 2 * complexStdNormalPDF n) volume := by
  simpa only [pow_one] using integrable_pow_mul_std 1

/-- Second moment $\int_{\mathbb{C}} \|n\|^2 p_{\rv{n}}(n)\,\mathrm{d}n = 1$. -/
theorem integral_norm_sq_mul_complexStdNormalPDF :
    ∫ n : ℂ, ‖n‖ ^ 2 * complexStdNormalPDF n = 1 := by
  simpa only [pow_one, Nat.factorial_one, Nat.cast_one] using integral_pow_mul_std 1

/-- Integrability of $n \mapsto \|n\|^4 p_{\rv{n}}(n)$. -/
theorem integrable_norm_pow_four_mul_complexStdNormalPDF :
    Integrable (fun n : ℂ ↦ ‖n‖ ^ 4 * complexStdNormalPDF n) volume := by
  simpa only [show ∀ n : ℂ, ‖n‖ ^ 4 = (‖n‖ ^ 2) ^ 2 from fun _ ↦ by ring] using
    integrable_pow_mul_std 2

/-- Fourth moment $\int_{\mathbb{C}} \|n\|^4 p_{\rv{n}}(n)\,\mathrm{d}n = 2$. -/
theorem integral_norm_pow_four_mul_complexStdNormalPDF :
    ∫ n : ℂ, ‖n‖ ^ 4 * complexStdNormalPDF n = 2 := by
  rw [show (fun n : ℂ ↦ ‖n‖ ^ 4 * complexStdNormalPDF n) = fun n : ℂ ↦ (‖n‖ ^ 2) ^ 2 *
    complexStdNormalPDF n from by ext n; ring, integral_pow_mul_std 2]; norm_num

private lemma complexStdNormalPDF_mul_log_eq :
    (fun n : ℂ ↦ complexStdNormalPDF n * Real.log (complexStdNormalPDF n)) = fun n : ℂ ↦
      (-Real.log Real.pi) * complexStdNormalPDF n - ‖n‖ ^ 2 * complexStdNormalPDF n := by
  ext n; conv_lhs => rhs; rw [complexStdNormalPDF_def]
  rw [Real.log_mul (inv_pos.mpr Real.pi_pos).ne' (Real.exp_pos _).ne', Real.log_inv, Real.log_exp]
  ring

/-- Integrability of $n \mapsto p_{\rv{n}}(n) \ln p_{\rv{n}}(n)$. -/
theorem integrable_complexStdNormalPDF_mul_log :
    Integrable (fun n : ℂ ↦ complexStdNormalPDF n * Real.log (complexStdNormalPDF n)) volume :=
  complexStdNormalPDF_mul_log_eq ▸
    (integrable_complexStdNormalPDF.const_mul _).sub integrable_norm_sq_mul_complexStdNormalPDF

/-- Differential entropy $h(\mathcal{CN}(0, 1)) = \ln \pi + 1$. -/
theorem densityDiffEntropy_complexStdNormalPDF :
    densityDiffEntropy volume complexStdNormalPDF = Real.log Real.pi + 1 := by
  rw [densityDiffEntropy_def, complexStdNormalPDF_mul_log_eq, integral_sub
      (integrable_complexStdNormalPDF.const_mul _) integrable_norm_sq_mul_complexStdNormalPDF,
    integral_const_mul, integral_complexStdNormalPDF, integral_norm_sq_mul_complexStdNormalPDF]
  ring

private noncomputable def mulILIE : ℂ ≃ₗᵢ[ℝ] ℂ where
  toFun n := Complex.I * n; invFun n := -Complex.I * n; map_add' := mul_add Complex.I
  left_inv n := by simp [← mul_assoc]
  right_inv n := by simp [← mul_assoc]
  map_smul' r n := by simp [mul_left_comm]
  norm_map' n := by simp

private lemma integral_symm_std {g : ℂ → ℝ} (e : ℂ ≃ᵐ ℂ) (he : MeasurePreserving e volume volume)
    (hnorm : ∀ n, ‖e n‖ = ‖n‖) (hg : ∀ n, g (e n) = -g n) :
    ∫ n : ℂ, g n * complexStdNormalPDF n = 0 := by
  have hstd (n : ℂ) : complexStdNormalPDF (e n) = complexStdNormalPDF n := by
    simp only [complexStdNormalPDF_def, hnorm]
  have h1 := he.integral_comp e.measurableEmbedding (fun n ↦ g n * complexStdNormalPDF n)
  simp_rw [hg, hstd, neg_mul, integral_neg] at h1; linarith

private lemma integral_neg_symm {g : ℂ → ℝ} (hg : ∀ n, g (-n) = -g n) :
    ∫ n : ℂ, g n * complexStdNormalPDF n = 0 :=
  integral_symm_std (MeasurableEquiv.neg ℂ) (Measure.measurePreserving_neg volume) norm_neg hg

private lemma integral_rot_symm {g : ℂ → ℝ} (hg : ∀ n, g (Complex.I * n) = -g n) :
    ∫ n : ℂ, g n * complexStdNormalPDF n = 0 :=
  integral_symm_std mulILIE.toMeasurableEquiv mulILIE.measurePreserving mulILIE.norm_map hg

private lemma integrable_mul_std_of_le {g : ℂ → ℝ} (hg : Continuous g) (a b c : ℝ)
    (hbd : ∀ n : ℂ, |g n| ≤ a + b * ‖n‖ ^ 2 + c * ‖n‖ ^ 4) :
    Integrable (fun n : ℂ ↦ g n * complexStdNormalPDF n) volume :=
  (((integrable_complexStdNormalPDF.const_mul a).add (integrable_norm_sq_mul_complexStdNormalPDF
      |>.const_mul b)).add (integrable_norm_pow_four_mul_complexStdNormalPDF.const_mul c)).mono'
    (hg.mul continuous_complexStdNormalPDF).aestronglyMeasurable (ae_of_all _ fun n ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (complexStdNormalPDF_nonneg n)]
      exact (mul_le_mul_of_nonneg_right (hbd n) (complexStdNormalPDF_nonneg n)).trans_eq
        (by simp only [Pi.add_apply]; ring))

/-- Integrability of $n \mapsto \mathrm{Re}(n) p_{\rv{n}}(n)$. -/
theorem integrable_re_mul_complexStdNormalPDF :
    Integrable (fun n : ℂ ↦ n.re * complexStdNormalPDF n) volume :=
  integrable_mul_std_of_le Complex.continuous_re 1 1 0 fun n ↦ by
    nlinarith [sq_nonneg (‖n‖ - 1), Complex.abs_re_le_norm n]

/-- Zero mean real part $\int_{\mathbb{C}} \mathrm{Re}(n) p_{\rv{n}}(n)\,\mathrm{d}n = 0$. -/
theorem integral_re_mul_complexStdNormalPDF : ∫ n : ℂ, n.re * complexStdNormalPDF n = 0 :=
  integral_neg_symm Complex.neg_re

/-- Integrability of $n \mapsto \mathrm{Im}(n) p_{\rv{n}}(n)$. -/
theorem integrable_im_mul_complexStdNormalPDF :
    Integrable (fun n : ℂ ↦ n.im * complexStdNormalPDF n) volume :=
  integrable_mul_std_of_le Complex.continuous_im 1 1 0 fun n ↦ by
    nlinarith [sq_nonneg (‖n‖ - 1), Complex.abs_im_le_norm n]

/-- Zero mean imaginary part $\int_{\mathbb{C}} \mathrm{Im}(n) p_{\rv{n}}(n)\,\mathrm{d}n = 0$. -/
theorem integral_im_mul_complexStdNormalPDF : ∫ n : ℂ, n.im * complexStdNormalPDF n = 0 :=
  integral_neg_symm Complex.neg_im

private lemma abs_norm_sq_mul_le (r t : ℝ) (ht : |t| ≤ r) :
    |r ^ 2 * t| ≤ 0 + 1 * r ^ 2 + 1 * r ^ 4 := by
  rw [abs_mul, abs_of_nonneg (sq_nonneg r)]
  nlinarith [mul_le_mul_of_nonneg_left ht (sq_nonneg r), sq_nonneg (r ^ 2 - r)]

/-- Integrability of $n \mapsto \mathrm{Re}(n^2) p_{\rv{n}}(n)$. -/
theorem integrable_sq_re_mul_complexStdNormalPDF :
    Integrable (fun n : ℂ ↦ (n ^ 2).re * complexStdNormalPDF n) volume :=
  integrable_mul_std_of_le (Complex.continuous_re.comp (continuous_pow 2)) 0 1 0 fun n ↦ by
    linarith [(Complex.abs_re_le_norm (n ^ 2)).trans_eq (norm_pow n 2)]

/-- Circular symmetry $\int_{\mathbb{C}} \mathrm{Re}(n^2) p_{\rv{n}}(n)\,\mathrm{d}n = 0$. -/
theorem integral_sq_re_mul_complexStdNormalPDF : ∫ n : ℂ, (n ^ 2).re * complexStdNormalPDF n = 0 :=
  integral_rot_symm fun n ↦ by rw [mul_pow, Complex.I_sq, neg_one_mul, Complex.neg_re]

/-- Integrability of $n \mapsto \mathrm{Im}(n^2) p_{\rv{n}}(n)$. -/
theorem integrable_sq_im_mul_complexStdNormalPDF :
    Integrable (fun n : ℂ ↦ (n ^ 2).im * complexStdNormalPDF n) volume :=
  integrable_mul_std_of_le (Complex.continuous_im.comp (continuous_pow 2)) 0 1 0 fun n ↦ by
    linarith [(Complex.abs_im_le_norm (n ^ 2)).trans_eq (norm_pow n 2)]

/-- Circular symmetry $\int_{\mathbb{C}} \mathrm{Im}(n^2) p_{\rv{n}}(n)\,\mathrm{d}n = 0$. -/
theorem integral_sq_im_mul_complexStdNormalPDF : ∫ n : ℂ, (n ^ 2).im * complexStdNormalPDF n = 0 :=
  integral_rot_symm fun n ↦ by rw [mul_pow, Complex.I_sq, neg_one_mul, Complex.neg_im]

/-- Integrability of $n \mapsto (\|n\|^2 \mathrm{Re}(n)) p_{\rv{n}}(n)$. -/
theorem integrable_norm_sq_mul_re_mul_complexStdNormalPDF :
    Integrable (fun n : ℂ ↦ (‖n‖ ^ 2 * n.re) * complexStdNormalPDF n) volume :=
  integrable_mul_std_of_le ((continuous_norm.pow 2).mul Complex.continuous_re) 0 1 1 fun n ↦
    abs_norm_sq_mul_le ‖n‖ n.re (Complex.abs_re_le_norm n)

/-- Zero moment $\int_{\mathbb{C}} \|n\|^2 \mathrm{Re}(n) p_{\rv{n}}(n)\,\mathrm{d}n = 0$. -/
theorem integral_norm_sq_mul_re_mul_complexStdNormalPDF :
    ∫ n : ℂ, (‖n‖ ^ 2 * n.re) * complexStdNormalPDF n = 0 :=
  integral_neg_symm fun n ↦ by rw [norm_neg, Complex.neg_re, mul_neg]

/-- Integrability of $n \mapsto (\|n\|^2 \mathrm{Im}(n)) p_{\rv{n}}(n)$. -/
theorem integrable_norm_sq_mul_im_mul_complexStdNormalPDF :
    Integrable (fun n : ℂ ↦ (‖n‖ ^ 2 * n.im) * complexStdNormalPDF n) volume :=
  integrable_mul_std_of_le ((continuous_norm.pow 2).mul Complex.continuous_im) 0 1 1 fun n ↦
    abs_norm_sq_mul_le ‖n‖ n.im (Complex.abs_im_le_norm n)

/-- Zero moment $\int_{\mathbb{C}} \|n\|^2 \mathrm{Im}(n) p_{\rv{n}}(n)\,\mathrm{d}n = 0$. -/
theorem integral_norm_sq_mul_im_mul_complexStdNormalPDF :
    ∫ n : ℂ, (‖n‖ ^ 2 * n.im) * complexStdNormalPDF n = 0 :=
  integral_neg_symm fun n ↦ by rw [norm_neg, Complex.neg_im, mul_neg]

end ComplexStdNormal

/-! ### 2. Subcarrier output moment expansions and Algorithm 2 raw-update inverse -/

section SubcarrierMomentsAndUpdates

/-- Pointwise complex squared-magnitude expansion $\|w + n\|^2$. -/
theorem norm_add_sq_complex (w n : ℂ) :
    ‖w + n‖ ^ 2 = ‖w‖ ^ 2 + ‖n‖ ^ 2 + 2 * (w * starRingEnd ℂ n).re := by
  simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.mul_re, Complex.conj_re, Complex.conj_im]; ring

/-- Identity $4(\mathrm{Re}(w \bar{n}))^2 = 2\|w\|^2\|n\|^2 + 2\,\mathrm{Re}(w^2\bar{n}^2)$. -/
theorem four_mul_sq_re_mul_conj_complex (w n : ℂ) : 4 * (w * starRingEnd ℂ n).re ^ 2 =
    2 * ‖w‖ ^ 2 * ‖n‖ ^ 2 + 2 * (w ^ 2 * starRingEnd ℂ (n ^ 2)).re := by
  rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
  simp only [Complex.normSq_apply, sq, Complex.mul_re, Complex.mul_im, Complex.conj_re,
    Complex.conj_im]; ring

/-- Pointwise complex fourth-power magnitude expansion $\|w + n\|^4$. -/
theorem norm_add_pow_four_complex (w n : ℂ) :
    ‖w + n‖ ^ 4 = ‖w‖ ^ 4 + 4 * ‖w‖ ^ 2 * ‖n‖ ^ 2 + ‖n‖ ^ 4 +
      2 * (w ^ 2 * starRingEnd ℂ (n ^ 2)).re +
      4 * (‖w‖ ^ 2 + ‖n‖ ^ 2) * (w * starRingEnd ℂ n).re := by
  rw [show ‖w + n‖ ^ 4 = (‖w + n‖ ^ 2) ^ 2 by ring, norm_add_sq_complex w n,
    show (‖w‖ ^ 2 + ‖n‖ ^ 2 + 2 * (w * starRingEnd ℂ n).re) ^ 2 = (‖w‖ ^ 2) ^ 2 + 2 * ‖w‖ ^ 2 *
      ‖n‖ ^ 2 + (‖n‖ ^ 2) ^ 2 + 4 * (w * starRingEnd ℂ n).re ^ 2 + 4 * (‖w‖ ^ 2 + ‖n‖ ^ 2) *
      (w * starRingEnd ℂ n).re by ring, four_mul_sq_re_mul_conj_complex w n]; ring

/-- Conditional expectation of $\|w + N\|^2$ over unit-variance zero-mean complex noise. -/
theorem integral_norm_add_sq_noise (μ_N : Measure ℂ) [IsProbabilityMeasure μ_N] (w : ℂ)
    (hN2_int : Integrable (fun n : ℂ ↦ ‖n‖ ^ 2) μ_N) (hN_re_int : Integrable (fun n : ℂ ↦ n.re) μ_N)
    (hN_im_int : Integrable (fun n : ℂ ↦ n.im) μ_N) (hN2_val : ∫ n : ℂ, ‖n‖ ^ 2 ∂μ_N = 1)
    (hN_re_val : ∫ n : ℂ, n.re ∂μ_N = 0) (hN_im_val : ∫ n : ℂ, n.im ∂μ_N = 0) :
    (∫ n : ℂ, ‖w + n‖ ^ 2 ∂μ_N) = ‖w‖ ^ 2 + 1 := by
  rw [show (fun n : ℂ ↦ ‖w + n‖ ^ 2) = fun n ↦ (‖w‖ ^ 2 + ‖n‖ ^ 2) + (2 * w.re * n.re + 2 *
      w.im * n.im) from funext fun n ↦ by rw [norm_add_sq_complex]; simp only [Complex.mul_re,
        Complex.conj_re, Complex.conj_im]; ring, integral_add (integrable_add_fn (integrable_const
      _) hN2_int) (integrable_add_fn (hN_re_int.const_mul _) (hN_im_int.const_mul _)),
    integral_add (integrable_const _) hN2_int, integral_add (hN_re_int.const_mul _)
      (hN_im_int.const_mul _), integral_const, probReal_univ, smul_eq_mul, one_mul,
    integral_const_mul, integral_const_mul, hN2_val, hN_re_val, hN_im_val]; ring

private lemma integral_lin_pair_eq_zero {μ : Measure ℂ} (a b : ℝ) {g h : ℂ → ℝ}
    (hg : Integrable g μ) (hh : Integrable h μ) (hg0 : ∫ n, g n ∂μ = 0) (hh0 : ∫ n, h n ∂μ = 0) :
    Integrable (fun n ↦ a * g n + b * h n) μ ∧ ∫ n, a * g n + b * h n ∂μ = 0 :=
  ⟨integrable_add_fn (hg.const_mul a) (hh.const_mul b), by
    rw [integral_add (hg.const_mul a) (hh.const_mul b), integral_const_mul, integral_const_mul,
      hg0, hh0]; ring⟩

/-- Conditional expectation of $\|w + N\|^4$ over proper circular unit-variance noise. -/
theorem integral_norm_add_pow_four_noise (μ_N : Measure ℂ) [IsProbabilityMeasure μ_N] (w : ℂ)
    (hN2_int : Integrable (fun n ↦ ‖n‖ ^ 2) μ_N) (hN4_int : Integrable (fun n ↦ ‖n‖ ^ 4) μ_N)
    (hN_re_int : Integrable (fun n ↦ n.re) μ_N) (hN_im_int : Integrable (fun n ↦ n.im) μ_N)
    (hN_sq_re_int : Integrable (fun n : ℂ ↦ (n ^ 2).re) μ_N)
    (hN_sq_im_int : Integrable (fun n : ℂ ↦ (n ^ 2).im) μ_N)
    (hN3_re_int : Integrable (fun n ↦ ‖n‖ ^ 2 * n.re) μ_N)
    (hN3_im_int : Integrable (fun n ↦ ‖n‖ ^ 2 * n.im) μ_N)
    (hN2_val : ∫ n, ‖n‖ ^ 2 ∂μ_N = 1) (hN4_val : ∫ n, ‖n‖ ^ 4 ∂μ_N = 2)
    (hN_re_val : ∫ n, n.re ∂μ_N = 0) (hN_im_val : ∫ n, n.im ∂μ_N = 0)
    (hN_sq_re_val : ∫ n, (n ^ 2).re ∂μ_N = 0) (hN_sq_im_val : ∫ n, (n ^ 2).im ∂μ_N = 0)
    (hN3_re_val : ∫ n, ‖n‖ ^ 2 * n.re ∂μ_N = 0) (hN3_im_val : ∫ n, ‖n‖ ^ 2 * n.im ∂μ_N = 0) :
    (∫ n : ℂ, ‖w + n‖ ^ 4 ∂μ_N) = ‖w‖ ^ 4 + 4 * ‖w‖ ^ 2 + 2 := by
  obtain ⟨hI2, hi2⟩ := integral_lin_pair_eq_zero (2 * (w ^ 2).re) (2 * (w ^ 2).im)
    hN_sq_re_int hN_sq_im_int hN_sq_re_val hN_sq_im_val
  obtain ⟨hI3, hi3⟩ := integral_lin_pair_eq_zero (4 * ‖w‖ ^ 2 * w.re) (4 * ‖w‖ ^ 2 * w.im)
    hN_re_int hN_im_int hN_re_val hN_im_val
  obtain ⟨hI4, hi4⟩ := integral_lin_pair_eq_zero (4 * w.re) (4 * w.im)
    hN3_re_int hN3_im_int hN3_re_val hN3_im_val
  have hI12 := integrable_add_fn (integrable_const (‖w‖ ^ 4)) (hN2_int.const_mul (4 * ‖w‖ ^ 2))
  rw [show (fun n : ℂ ↦ ‖w + n‖ ^ 4) = fun n ↦ ((‖w‖ ^ 4 + 4 * ‖w‖ ^ 2 * ‖n‖ ^ 2) + ‖n‖ ^ 4) +
      ((2 * (w ^ 2).re * (n ^ 2).re + 2 * (w ^ 2).im * (n ^ 2).im) +
        ((4 * ‖w‖ ^ 2 * w.re * n.re + 4 * ‖w‖ ^ 2 * w.im * n.im) + (4 * w.re * (‖n‖ ^ 2 * n.re) +
          4 * w.im * (‖n‖ ^ 2 * n.im)))) from funext fun n ↦ by
      rw [norm_add_pow_four_complex]
      simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im]; ring,
    integral_add (integrable_add_fn hI12 hN4_int) (integrable_add_fn hI2 (integrable_add_fn hI3
      hI4)), integral_add hI2 (integrable_add_fn hI3 hI4), integral_add hI3 hI4, hi2, hi3, hi4,
    integral_add hI12 hN4_int, integral_add (integrable_const _) (hN2_int.const_mul _),
    integral_const, probReal_univ, smul_eq_mul, one_mul, integral_const_mul, hN2_val, hN4_val]; ring

private lemma integral_sq_x (μ_X : Measure ℂ) [IsProbabilityMeasure μ_X] (h_i : ℂ)
    (hX2_int : Integrable (fun x : ℂ ↦ ‖x‖ ^ 2) μ_X) :
    (∫ x : ℂ, ‖h_i‖ ^ 2 * ‖x‖ ^ 2 + 1 ∂μ_X) = ‖h_i‖ ^ 2 * (∫ x : ℂ, ‖x‖ ^ 2 ∂μ_X) + 1 := by
  rw [integral_add (hX2_int.const_mul _) (integrable_const _), integral_const_mul,
    integral_const, probReal_univ, smul_eq_mul, one_mul]

private lemma integral_quartic_x (μ_X : Measure ℂ) [IsProbabilityMeasure μ_X] (h_i : ℂ)
    (hX2_int : Integrable (fun x ↦ ‖x‖ ^ 2) μ_X) (hX4_int : Integrable (fun x ↦ ‖x‖ ^ 4) μ_X) :
    (∫ x : ℂ, (‖h_i‖ ^ 4 * ‖x‖ ^ 4 + 4 * (‖h_i‖ ^ 2 * ‖x‖ ^ 2)) + 2 ∂μ_X) = ‖h_i‖ ^ 4 *
      (∫ x : ℂ, ‖x‖ ^ 4 ∂μ_X) + 4 * ‖h_i‖ ^ 2 * (∫ x : ℂ, ‖x‖ ^ 2 ∂μ_X) + 2 := by
  rw [integral_add (integrable_add_fn (hX4_int.const_mul _) ((hX2_int.const_mul _).const_mul _))
      (integrable_const _), integral_add (hX4_int.const_mul _) ((hX2_int.const_mul _).const_mul _),
    integral_const_mul, integral_const_mul, integral_const_mul, integral_const, probReal_univ,
    smul_eq_mul, one_mul, mul_assoc]

/-- **Subcarrier Output Second Moment Identity (Section 4.1, line 282)**:
$\mathbb{E}[\|h_i \rv{x}_i + \rv{n}_i\|^2] = \|h_i\|^2 \mathbb{E}[\|\rv{x}_i\|^2] + 1$. -/
theorem expected_subcarrier_output_second_moment (μ_X μ_N : Measure ℂ)
    [IsProbabilityMeasure μ_X] [IsProbabilityMeasure μ_N] (h_i : ℂ)
    (hX2_int : Integrable (fun x : ℂ ↦ ‖x‖ ^ 2) μ_X)
    (hN2_int : Integrable (fun n : ℂ ↦ ‖n‖ ^ 2) μ_N) (hN_re_int : Integrable (fun n : ℂ ↦ n.re) μ_N)
    (hN_im_int : Integrable (fun n : ℂ ↦ n.im) μ_N) (hN2_val : ∫ n : ℂ, ‖n‖ ^ 2 ∂μ_N = 1)
    (hN_re_val : ∫ n : ℂ, n.re ∂μ_N = 0) (hN_im_val : ∫ n : ℂ, n.im ∂μ_N = 0) :
    (∫ x : ℂ, (∫ n : ℂ, ‖h_i * x + n‖ ^ 2 ∂μ_N) ∂μ_X) =
      ‖h_i‖ ^ 2 * (∫ x : ℂ, ‖x‖ ^ 2 ∂μ_X) + 1 := by
  simp_rw [fun x ↦ integral_norm_add_sq_noise μ_N (h_i * x) hN2_int hN_re_int hN_im_int hN2_val
    hN_re_val hN_im_val, norm_mul, mul_pow]; exact integral_sq_x μ_X h_i hX2_int

/-- **Subcarrier Output Fourth Moment Identity (Section 4.1, line 283)**:
$\mathbb{E}[\|h_i \rv{x}_i + \rv{n}_i\|^4] =
\|h_i\|^4 \mathbb{E}[\|\rv{x}_i\|^4] + 4\|h_i\|^2 \mathbb{E}[\|\rv{x}_i\|^2] + 2$. -/
theorem expected_subcarrier_output_fourth_moment (μ_X μ_N : Measure ℂ)
    [IsProbabilityMeasure μ_X] [IsProbabilityMeasure μ_N] (h_i : ℂ)
    (hX2_int : Integrable (fun x ↦ ‖x‖ ^ 2) μ_X) (hX4_int : Integrable (fun x ↦ ‖x‖ ^ 4) μ_X)
    (hN2_int : Integrable (fun n ↦ ‖n‖ ^ 2) μ_N) (hN4_int : Integrable (fun n ↦ ‖n‖ ^ 4) μ_N)
    (hN_re_int : Integrable (fun n ↦ n.re) μ_N) (hN_im_int : Integrable (fun n ↦ n.im) μ_N)
    (hN_sq_re_int : Integrable (fun n : ℂ ↦ (n ^ 2).re) μ_N)
    (hN_sq_im_int : Integrable (fun n : ℂ ↦ (n ^ 2).im) μ_N)
    (hN3_re_int : Integrable (fun n ↦ ‖n‖ ^ 2 * n.re) μ_N)
    (hN3_im_int : Integrable (fun n ↦ ‖n‖ ^ 2 * n.im) μ_N)
    (hN2_val : ∫ n, ‖n‖ ^ 2 ∂μ_N = 1) (hN4_val : ∫ n, ‖n‖ ^ 4 ∂μ_N = 2)
    (hN_re_val : ∫ n, n.re ∂μ_N = 0) (hN_im_val : ∫ n, n.im ∂μ_N = 0)
    (hN_sq_re_val : ∫ n, (n ^ 2).re ∂μ_N = 0) (hN_sq_im_val : ∫ n, (n ^ 2).im ∂μ_N = 0)
    (hN3_re_val : ∫ n, ‖n‖ ^ 2 * n.re ∂μ_N = 0) (hN3_im_val : ∫ n, ‖n‖ ^ 2 * n.im ∂μ_N = 0) :
    (∫ x : ℂ, (∫ n : ℂ, ‖h_i * x + n‖ ^ 4 ∂μ_N) ∂μ_X) =
      ‖h_i‖ ^ 4 * (∫ x : ℂ, ‖x‖ ^ 4 ∂μ_X) + 4 * ‖h_i‖ ^ 2 * (∫ x : ℂ, ‖x‖ ^ 2 ∂μ_X) + 2 := by
  simp_rw [fun x ↦ (integral_norm_add_pow_four_noise μ_N (h_i * x) hN2_int hN4_int hN_re_int
    hN_im_int hN_sq_re_int hN_sq_im_int hN3_re_int hN3_im_int hN2_val hN4_val hN_re_val hN_im_val
    hN_sq_re_val hN_sq_im_val hN3_re_val hN3_im_val).trans (by rw [norm_mul]; ring : ‖h_i * x‖ ^ 4 +
      4 * ‖h_i * x‖ ^ 2 + 2 = (‖h_i‖ ^ 4 * ‖x‖ ^ 4 + 4 * (‖h_i‖ ^ 2 * ‖x‖ ^ 2)) + 2)]
  exact integral_quartic_x μ_X h_i hX2_int hX4_int

private lemma integral_w_std (f : ℂ → ℝ) : (∫ n : ℂ, f n ∂weightedMeasure volume
    complexStdNormalPDF) = ∫ n : ℂ, f n * complexStdNormalPDF n := by
  rw [integral_weightedMeasure continuous_complexStdNormalPDF.aemeasurable
    (ae_of_all _ complexStdNormalPDF_nonneg)]; congr 1; ext n; rw [smul_eq_mul, mul_comm]

private lemma iw_std {f : ℂ → ℝ} (hf : Integrable (fun n ↦ f n * complexStdNormalPDF n) volume) :
    Integrable f (weightedMeasure volume complexStdNormalPDF) := by
  rw [integrable_weightedMeasure_iff continuous_complexStdNormalPDF.aemeasurable
    (ae_of_all _ complexStdNormalPDF_nonneg)]; simpa only [smul_eq_mul, mul_comm] using hf

private lemma jw_std {f : ℂ → ℝ} {v : ℝ} (h : ∫ n, f n * complexStdNormalPDF n = v) :
    ∫ n, f n ∂weightedMeasure volume complexStdNormalPDF = v := integral_w_std f ▸ h

private lemma isProbMeasure_w_std :
    IsProbabilityMeasure (weightedMeasure volume complexStdNormalPDF) :=
  weightedMeasure_def volume complexStdNormalPDF ▸
    isProbDensity_complexStdNormalPDF.isProbabilityMeasure_withDensity

/-- Pointwise conditional second moment over `complexStdNormalPDF`. -/
theorem integral_norm_add_sq_complexStdNormalPDF (w : ℂ) :
    (∫ n : ℂ, ‖w + n‖ ^ 2 * complexStdNormalPDF n) = ‖w‖ ^ 2 + 1 := by
  have := isProbMeasure_w_std; rw [← integral_w_std]
  exact integral_norm_add_sq_noise _ w (iw_std integrable_norm_sq_mul_complexStdNormalPDF)
    (iw_std integrable_re_mul_complexStdNormalPDF) (iw_std integrable_im_mul_complexStdNormalPDF)
    (jw_std integral_norm_sq_mul_complexStdNormalPDF) (jw_std integral_re_mul_complexStdNormalPDF)
    (jw_std integral_im_mul_complexStdNormalPDF)

/-- Pointwise conditional fourth moment over `complexStdNormalPDF`. -/
theorem integral_norm_add_pow_four_complexStdNormalPDF (w : ℂ) :
    (∫ n : ℂ, ‖w + n‖ ^ 4 * complexStdNormalPDF n) = ‖w‖ ^ 4 + 4 * ‖w‖ ^ 2 + 2 := by
  have := isProbMeasure_w_std; rw [← integral_w_std]; let i := @iw_std; let j := @jw_std
  exact integral_norm_add_pow_four_noise _ w (i integrable_norm_sq_mul_complexStdNormalPDF)
    (i integrable_norm_pow_four_mul_complexStdNormalPDF) (i integrable_re_mul_complexStdNormalPDF)
    (i integrable_im_mul_complexStdNormalPDF) (i integrable_sq_re_mul_complexStdNormalPDF)
    (i integrable_sq_im_mul_complexStdNormalPDF)
      (i integrable_norm_sq_mul_re_mul_complexStdNormalPDF)
    (i integrable_norm_sq_mul_im_mul_complexStdNormalPDF)
      (j integral_norm_sq_mul_complexStdNormalPDF)
    (j integral_norm_pow_four_mul_complexStdNormalPDF) (j integral_re_mul_complexStdNormalPDF)
    (j integral_im_mul_complexStdNormalPDF) (j integral_sq_re_mul_complexStdNormalPDF)
    (j integral_sq_im_mul_complexStdNormalPDF) (j integral_norm_sq_mul_re_mul_complexStdNormalPDF)
    (j integral_norm_sq_mul_im_mul_complexStdNormalPDF)

/-- Specialization of `expected_subcarrier_output_second_moment` to `complexStdNormalPDF`. -/
theorem expected_subcarrier_output_second_moment_complexStdNormalPDF (μ_X : Measure ℂ)
    [IsProbabilityMeasure μ_X] (h_i : ℂ) (hX2_int : Integrable (fun x : ℂ ↦ ‖x‖ ^ 2) μ_X) :
    (∫ x : ℂ, (∫ n : ℂ, ‖h_i * x + n‖ ^ 2 * complexStdNormalPDF n) ∂μ_X) =
      ‖h_i‖ ^ 2 * (∫ x : ℂ, ‖x‖ ^ 2 ∂μ_X) + 1 := by
  simp_rw [integral_norm_add_sq_complexStdNormalPDF, norm_mul, mul_pow]
  exact integral_sq_x μ_X h_i hX2_int

/-- Specialization of `expected_subcarrier_output_fourth_moment` to `complexStdNormalPDF`. -/
theorem expected_subcarrier_output_fourth_moment_complexStdNormalPDF (μ_X : Measure ℂ)
    [IsProbabilityMeasure μ_X] (h_i : ℂ) (hX2_int : Integrable (fun x : ℂ ↦ ‖x‖ ^ 2) μ_X)
    (hX4_int : Integrable (fun x : ℂ ↦ ‖x‖ ^ 4) μ_X) :
    (∫ x : ℂ, (∫ n : ℂ, ‖h_i * x + n‖ ^ 4 * complexStdNormalPDF n) ∂μ_X) = ‖h_i‖ ^ 4 *
      (∫ x : ℂ, ‖x‖ ^ 4 ∂μ_X) + 4 * ‖h_i‖ ^ 2 * (∫ x : ℂ, ‖x‖ ^ 2 ∂μ_X) + 2 := by
  simp_rw [fun x ↦ (integral_norm_add_pow_four_complexStdNormalPDF (h_i * x)).trans (by
    rw [norm_mul]; ring : ‖h_i * x‖ ^ 4 + 4 * ‖h_i * x‖ ^ 2 + 2 =
      (‖h_i‖ ^ 4 * ‖x‖ ^ 4 + 4 * (‖h_i‖ ^ 2 * ‖x‖ ^ 2)) + 2)]
  exact integral_quartic_x μ_X h_i hX2_int hX4_int

/-- Output second moment $M_{2,i} = \|h_i\|^2 p_i + 1$ (eq. (24), Algorithm 2 line 370). -/
noncomputable def subcarrierOutputMoment2 (h_i : ℂ) (p_i : ℝ) : ℝ := ‖h_i‖ ^ 2 * p_i + 1

/-- Definitional unfolding of `subcarrierOutputMoment2`. -/
theorem subcarrierOutputMoment2_def (h_i : ℂ) (p_i : ℝ) :
    subcarrierOutputMoment2 h_i p_i = ‖h_i‖ ^ 2 * p_i + 1 := by rfl

/-- Output fourth moment $M_{4,i}$ (eq. (24), Algorithm 2 line 370). -/
noncomputable def subcarrierOutputMoment4 (h_i : ℂ) (p_i d_i : ℝ) : ℝ :=
  ‖h_i‖ ^ 4 * (d_i + p_i ^ 2) + 4 * ‖h_i‖ ^ 2 * p_i + 2

/-- Definitional unfolding of `subcarrierOutputMoment4`. -/
theorem subcarrierOutputMoment4_def (h_i : ℂ) (p_i d_i : ℝ) : subcarrierOutputMoment4 h_i p_i
    d_i = ‖h_i‖ ^ 4 * (d_i + p_i ^ 2) + 4 * ‖h_i‖ ^ 2 * p_i + 2 := by rfl

/-- Rectified linear function $(x)_+ = \max(x, 0)$ (Section 4.2, line 354). -/
def posPart (x : ℝ) : ℝ := max x 0

/-- Definitional unfolding of `posPart`. -/
theorem posPart_def (x : ℝ) : posPart x = max x 0 := by rfl

/-- `posPart x` is always nonnegative. -/
theorem posPart_nonneg (x : ℝ) : 0 ≤ posPart x := le_max_right x 0

/-- When $x \ge 0$, $(x)_+ = x$. -/
@[simp, grind =] theorem posPart_eq_self {x : ℝ} (hx : 0 ≤ x) : posPart x = x := max_eq_left hx

/-- When $x \le 0$, $(x)_+ = 0$. -/
@[simp, grind =] theorem posPart_eq_zero {x : ℝ} (hx : x ≤ 0) : posPart x = 0 := max_eq_right hx

/-- Decomposition $x = (x)_+ - (-x)_+$. -/
theorem posPart_sub_posPart_neg (x : ℝ) : posPart x - posPart (-x) = x :=
  (le_total 0 x).elim (fun hx ↦ by rw [posPart_eq_self hx, posPart_eq_zero (neg_nonpos.mpr hx),
    sub_zero]) fun hx ↦ by rw [posPart_eq_zero hx, posPart_eq_self (neg_nonneg.mpr hx), zero_sub,
    neg_neg]

/-- Product orthogonality $(x)_+ \cdot (-x)_+ = 0$. -/
@[simp, grind =] theorem posPart_mul_posPart_neg (x : ℝ) : posPart x * posPart (-x) = 0 :=
  (le_total 0 x).elim (fun hx ↦ by rw [posPart_eq_zero (neg_nonpos.mpr hx), mul_zero]) fun hx ↦
    by rw [posPart_eq_zero hx, zero_mul]

/-- Raw power update in Algorithm 2 (line 373). -/
noncomputable def rawPowerUpdate (h_i : ℂ) (p_temp : ℝ) : ℝ := posPart ((p_temp - 1) / ‖h_i‖ ^ 2)

/-- Definitional unfolding of `rawPowerUpdate`. -/
theorem rawPowerUpdate_def (h_i : ℂ) (p_temp : ℝ) :
    rawPowerUpdate h_i p_temp = posPart ((p_temp - 1) / ‖h_i‖ ^ 2) := by rfl

/-- Raw excess-fourth-moment update in Algorithm 2 (line 374). -/
noncomputable def rawDistortionUpdate (h_i : ℂ) (p_temp d_temp : ℝ) : ℝ :=
  posPart ((d_temp - (p_temp - 1) ^ 2 - 4 * (p_temp - 1) - 2) / ‖h_i‖ ^ 4)

/-- Definitional unfolding of `rawDistortionUpdate`. -/
theorem rawDistortionUpdate_def (h_i : ℂ) (p_temp d_temp : ℝ) : rawDistortionUpdate h_i p_temp
    d_temp = posPart ((d_temp - (p_temp - 1) ^ 2 - 4 * (p_temp - 1) - 2) / ‖h_i‖ ^ 4) := by rfl

/-- Exact left-inverse recovery of $p_i \ge 0$ by `rawPowerUpdate` when $h_i \ne 0$. -/
@[simp, grind =] theorem rawPowerUpdate_subcarrierOutputMoment2 {h_i : ℂ} (hh : h_i ≠ 0)
    {p_i : ℝ} (hp : 0 ≤ p_i) : rawPowerUpdate h_i (subcarrierOutputMoment2 h_i p_i) = p_i := by
  rw [rawPowerUpdate_def, subcarrierOutputMoment2_def, add_sub_cancel_right,
    mul_div_cancel_left₀ p_i (pow_ne_zero 2 (norm_ne_zero_iff.mpr hh)), posPart_eq_self hp]

/-- Exact left-inverse recovery of $d_i \ge 0$ by `rawDistortionUpdate` when $h_i \ne 0$. -/
@[simp, grind =] theorem rawDistortionUpdate_subcarrierOutputMoment4 {h_i : ℂ} (hh : h_i ≠ 0)
    {p_i d_i : ℝ} (hd : 0 ≤ d_i) : rawDistortionUpdate h_i (subcarrierOutputMoment2 h_i p_i)
      (subcarrierOutputMoment4 h_i p_i d_i) = d_i := by
  rw [rawDistortionUpdate_def, subcarrierOutputMoment2_def, subcarrierOutputMoment4_def,
    show ‖h_i‖ ^ 4 * (d_i + p_i ^ 2) + 4 * ‖h_i‖ ^ 2 * p_i + 2 - (‖h_i‖ ^ 2 * p_i + 1 - 1) ^ 2 -
      4 * (‖h_i‖ ^ 2 * p_i + 1 - 1) - 2 = ‖h_i‖ ^ 4 * d_i by ring,
    mul_div_cancel_left₀ d_i (pow_ne_zero 4 (norm_ne_zero_iff.mpr hh)), posPart_eq_self hd]

/-- Output probability density of $z = h_i x + n$ (eq. (25) , line 295). -/
noncomputable def channelOutputDensity (h_i : ℂ) (p_n p_x : ℂ → ℝ) (z : ℂ) : ℝ :=
  ∫ x : ℂ, p_x x * p_n (z - h_i * x)

/-- Definitional unfolding of `channelOutputDensity`. -/
theorem channelOutputDensity_def (h_i : ℂ) (p_n p_x : ℂ → ℝ) (z : ℂ) :
    channelOutputDensity h_i p_n p_x z = ∫ x : ℂ, p_x x * p_n (z - h_i * x) := by rfl

end SubcarrierMomentsAndUpdates

/-! ### 3. Complex moment predicate `HasComplexMoments` and radial mixture witnesses -/

section HasComplexMomentsAndWitnesses

/-- A probability density $p : \mathbb{C} \to \mathbb{R}$ with integrable and prescribed second
moment $M_2$ and fourth moment $M_4$ (eq. (26) , lines 306–312). -/
def HasComplexMoments (p : ℂ → ℝ) (M2 M4 : ℝ) : Prop :=
  IsProbDensity volume p ∧ Integrable (fun z : ℂ ↦ ‖z‖ ^ 2 * p z) volume ∧
  Integrable (fun z : ℂ ↦ ‖z‖ ^ 4 * p z) volume ∧
  (∫ z : ℂ, ‖z‖ ^ 2 * p z = M2) ∧ (∫ z : ℂ, ‖z‖ ^ 4 * p z = M4)

/-- Definitional unfolding of `HasComplexMoments`. -/
theorem hasComplexMoments_def (p : ℂ → ℝ) (M2 M4 : ℝ) :
    HasComplexMoments p M2 M4 ↔ IsProbDensity volume p ∧
      Integrable (fun z : ℂ ↦ ‖z‖ ^ 2 * p z) volume ∧
      Integrable (fun z : ℂ ↦ ‖z‖ ^ 4 * p z) volume ∧
      (∫ z : ℂ, ‖z‖ ^ 2 * p z = M2) ∧ (∫ z : ℂ, ‖z‖ ^ 4 * p z = M4) := by rfl

private lemma integrable_of_bounded_closedBall {f : ℂ → ℝ} (hf : Measurable f) {r C : ℝ}
    (hbd : ∀ z ∈ Metric.closedBall (0 : ℂ) r, ‖f z‖ ≤ C)
    (hsupp : ∀ z : ℂ, z ∉ Metric.closedBall (0 : ℂ) r → f z = 0) : Integrable f volume := by
  refine ((integrable_indicator_iff measurableSet_closedBall).mpr (integrableOn_const
    measure_closedBall_lt_top.ne) : Integrable ((Metric.closedBall (0 : ℂ) r).indicator
    (fun _ : ℂ ↦ C)) volume).mono' hf.aestronglyMeasurable (ae_of_all _ fun z ↦ ?_)
  by_cases hz : z ∈ Metric.closedBall (0 : ℂ) r
  · rw [Set.indicator_of_mem hz]; exact hbd z hz
  · rw [Set.indicator_of_notMem hz, hsupp z hz, norm_zero]

private lemma integral_Ioi_Ioc_mul_pow {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) (c : ℝ) (k : ℕ) :
    ∫ η in Set.Ioi (0 : ℝ), (Set.Ioc u v).indicator (fun r ↦ c * r ^ k) η =
      c * ((v ^ (k + 1) - u ^ (k + 1)) / ((k : ℝ) + 1)) := by
  rw [setIntegral_indicator measurableSet_Ioc, show Set.Ioi (0 : ℝ) ∩ Set.Ioc u v = Set.Ioc u v
      from Set.inter_eq_right.mpr fun _ h ↦ hu.trans_lt h.1, integral_const_mul,
    ← intervalIntegral.integral_of_le huv, intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun η _ ↦ ((hasDerivAt_pow (k + 1) η).div_const ((k : ℝ) + 1)).congr_deriv (by
        simp only [Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel]
        field_simp [(Nat.cast_add_one_pos k).ne']))
      ((continuous_pow k).intervalIntegrable u v), sub_div]

private lemma integrableOn_Ioi_Ioc_mul_pow {u v c : ℝ} (k : ℕ) :
    IntegrableOn ((Set.Ioc u v).indicator fun r : ℝ ↦ c * r ^ k) (Set.Ioi 0) := by
  have hIcc : IntegrableOn (fun r : ℝ ↦ c * r ^ k) (Set.Icc u v) volume :=
    (continuous_const.mul (continuous_pow k)).continuousOn.integrableOn_Icc
  exact (integrableOn_indicator_iff measurableSet_Ioc.nullMeasurableSet).mpr
    (hIcc.mono_set (Set.inter_subset_left.trans Set.Ioc_subset_Icc_self))

private noncomputable def radialMix (c₁ c₂ δ a b : ℝ) (z : ℂ) : ℝ :=
  (Set.Ioc 0 δ).indicator (fun _ ↦ c₁) (‖z‖ ^ 2) +
    (Set.Ioc a b).indicator (fun _ ↦ c₂) (‖z‖ ^ 2)

private lemma radialMix_properties {c₁ c₂ δ a b C : ℝ} (hδ : 0 < δ) (hgap : δ < a) (hab : a ≤ b)
    (hc₁ : 0 ≤ c₁ ∧ c₁ ≤ C) (hc₂ : 0 ≤ c₂ ∧ c₂ ≤ C) : Measurable (radialMix c₁ c₂ δ a b) ∧
    (∀ z : ℂ, 0 ≤ radialMix c₁ c₂ δ a b z ∧ radialMix c₁ c₂ δ a b z ≤ C) ∧
    (∀ k : ℕ, Integrable (fun z : ℂ ↦ (‖z‖ ^ 2) ^ k * radialMix c₁ c₂ δ a b z) volume) ∧
    Integrable (fun z : ℂ ↦ radialMix c₁ c₂ δ a b z * Real.log (radialMix c₁ c₂ δ a b z))
      volume ∧ (∀ k : ℕ, ∫ z : ℂ, (‖z‖ ^ 2) ^ k * radialMix c₁ c₂ δ a b z = Real.pi *
        (c₁ * ((δ ^ (k + 1) - (0 : ℝ) ^ (k + 1)) / ((k : ℝ) + 1)) +
          c₂ * ((b ^ (k + 1) - a ^ (k + 1)) / ((k : ℝ) + 1)))) := by
  let p := radialMix c₁ c₂ δ a b; have hb_pos : 0 < b := lt_of_lt_of_le (hδ.trans hgap) hab
  have hp_meas : Measurable p := ((measurable_const.indicator measurableSet_Ioc).comp
    (measurable_norm.pow_const 2)).add ((measurable_const.indicator measurableSet_Ioc).comp
    (measurable_norm.pow_const 2))
  have hp_val (z : ℂ) : p z = 0 ∨ p z = c₁ ∨ p z = c₂ := by
    dsimp only [p, radialMix]; by_cases h1 : ‖z‖ ^ 2 ∈ Set.Ioc 0 δ
    · have h12 : ‖z‖ ^ 2 ∉ Set.Ioc a b := fun h ↦ by linarith [h1.2, h.1]
      simp [h1, h12]
    · by_cases h2 : ‖z‖ ^ 2 ∈ Set.Ioc a b <;> simp [h1, h2]
  have hp_bd (z : ℂ) : 0 ≤ p z ∧ p z ≤ C := by
    rcases hp_val z with h | h | h <;> rw [h]; exacts [⟨le_rfl, hc₁.1.trans hc₁.2⟩, hc₁, hc₂]
  have hp_supp (z : ℂ) (hz : z ∉ Metric.closedBall (0 : ℂ) (Real.sqrt b)) : p z = 0 := by
    rw [Metric.mem_closedBall, dist_zero_right, not_le] at hz
    have hsq := Real.sq_sqrt hb_pos.le ▸ pow_lt_pow_left₀ hz (Real.sqrt_nonneg _) two_ne_zero
    dsimp only [p]; rw [radialMix, Set.indicator_of_notMem fun h ↦ by linarith [h.2, hgap, hab,
      hsq], Set.indicator_of_notMem fun h ↦ by linarith [h.2, hsq], add_zero]
  refine ⟨hp_meas, hp_bd, fun k ↦ integrable_of_bounded_closedBall ((measurable_norm.pow_const 2
      |>.pow_const k).mul hp_meas) (fun z hz ↦ by
      rw [Metric.mem_closedBall, dist_zero_right] at hz
      have hsq : ‖z‖ ^ 2 ≤ b := Real.sq_sqrt hb_pos.le ▸ pow_le_pow_left₀ (norm_nonneg z) hz 2
      rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg (sq_nonneg _) k) (hp_bd z).1)]
      exact mul_le_mul (pow_le_pow_left₀ (sq_nonneg _) hsq k) (hp_bd z).2 (hp_bd z).1
        (pow_nonneg hb_pos.le k)) fun z hz ↦ by
        change (‖z‖ ^ 2) ^ k * p z = 0; rw [hp_supp z hz, mul_zero],
    integrable_of_bounded_closedBall (Real.continuous_mul_log.measurable.comp hp_meas)
      (r := Real.sqrt b) (C := max |c₁ * Real.log c₁| |c₂ * Real.log c₂|) (fun z _ ↦ by
        change ‖p z * Real.log (p z)‖ ≤ _
        rcases hp_val z with h | h | h <;> rw [h, Real.norm_eq_abs]
        exacts [by rw [zero_mul, abs_zero]; exact le_max_of_le_left (abs_nonneg _),
          le_max_left _ _, le_max_right _ _]) fun z hz ↦ by
        change p z * Real.log (p z) = 0; rw [hp_supp z hz, zero_mul],
    fun k ↦ ?_⟩
  let g : ℝ → ℝ := fun u ↦ (Set.Ioc 0 δ).indicator (fun r ↦ c₁ * r ^ k) u +
    (Set.Ioc a b).indicator (fun r ↦ c₂ * r ^ k) u
  rw [show (fun z : ℂ ↦ (‖z‖ ^ 2) ^ k * p z) = fun z ↦ g (‖z‖ ^ 2) from funext fun z ↦ by
      dsimp only [p, radialMix, g]; by_cases h1 : ‖z‖ ^ 2 ∈ Set.Ioc 0 δ <;>
        by_cases h2 : ‖z‖ ^ 2 ∈ Set.Ioc a b <;> simp [h1, h2] <;> ring,
    integral_complex_comp_norm_sq g, show (∫ η in Set.Ioi (0 : ℝ), g η) = (∫ η in Set.Ioi 0,
      (Set.Ioc 0 δ).indicator (fun u ↦ c₁ * u ^ k) η) + ∫ η in Set.Ioi 0, (Set.Ioc a b).indicator
      (fun u ↦ c₂ * u ^ k) η from integral_add (integrableOn_Ioi_Ioc_mul_pow k)
      (integrableOn_Ioi_Ioc_mul_pow k), integral_Ioi_Ioc_mul_pow le_rfl hδ.le c₁ k,
    integral_Ioi_Ioc_mul_pow (hδ.trans hgap).le hab c₂ k]

private noncomputable def twoIntervalRadialPDF (M2 M4 δ : ℝ) : ℂ → ℝ :=
  let t := M2 - δ / 2; let s := (M4 - M2 ^ 2) - δ ^ 2 / 12; let R := M2 + s / t
  radialMix ((s / (t ^ 2 + s)) / (Real.pi * δ)) ((t ^ 2 / (t ^ 2 + s)) / (Real.pi * δ))
    δ (R - δ / 2) (R + δ / 2)

private lemma twoIntervalRadialPDF_properties {M2 M4 δ : ℝ} (hδ : 0 < δ) (hM2 : δ ≤ M2)
    (hvar : δ ^ 2 ≤ 2 * (M4 - M2 ^ 2)) : HasComplexMoments (twoIntervalRadialPDF M2 M4 δ) M2 M4 ∧
    Integrable (fun z : ℂ ↦ twoIntervalRadialPDF M2 M4 δ z *
      Real.log (twoIntervalRadialPDF M2 M4 δ z)) volume ∧ (∀ z : ℂ,
        0 ≤ twoIntervalRadialPDF M2 M4 δ z ∧ twoIntervalRadialPDF M2 M4 δ z ≤ (Real.pi * δ)⁻¹) := by
  let t := M2 - δ / 2; let s := (M4 - M2 ^ 2) - δ ^ 2 / 12; let R := M2 + s / t
  let w₁ := s / (t ^ 2 + s); let w₂ := t ^ 2 / (t ^ 2 + s)
  have hpiδ_pos := mul_pos Real.pi_pos hδ; have ht_pos : 0 < t := by dsimp only [t]; linarith
  have hs4 : δ ^ 2 / 4 < s := by dsimp only [s]; linarith [sq_pos_of_pos hδ]
  have hs_pos : 0 < s := lt_trans (div_pos (sq_pos_of_pos hδ) four_pos) hs4
  have hden_pos := add_pos_of_nonneg_of_pos (sq_nonneg t) hs_pos
  have hw_sum : w₁ + w₂ = 1 := by
    dsimp only [w₁, w₂]; rw [← add_div, add_comm s (t ^ 2), div_self hden_pos.ne']
  have hR_gap : δ < R - δ / 2 := by
    dsimp only [R]; rw [lt_sub_iff_add_lt, ← sub_lt_iff_lt_add', lt_div_iff₀ ht_pos]
    linarith [sq_nonneg (M2 - δ), hs4,
      show (δ + δ / 2 - M2) * t + (M2 - δ) ^ 2 = δ ^ 2 / 4 by dsimp only [t]; ring]
  have hbd_w {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ t ^ 2 + s) : 0 ≤ (u / (t ^ 2 + s)) /
      (Real.pi * δ) ∧ (u / (t ^ 2 + s)) / (Real.pi * δ) ≤ (Real.pi * δ)⁻¹ :=
    ⟨div_nonneg (div_nonneg hu0 hden_pos.le) hpiδ_pos.le, (by
      rw [div_eq_mul_inv]
      exact mul_le_of_le_one_left (inv_nonneg.mpr hpiδ_pos.le) ((div_le_one hden_pos).mpr hu1))⟩
  obtain ⟨hp_meas, hp_bd, hint_pow, hint_log, hrad⟩ :=
    radialMix_properties (a := R - δ / 2) (b := R + δ / 2) hδ hR_gap (by linarith)
      (hbd_w hs_pos.le (by linarith [sq_nonneg t])) (hbd_w (sq_nonneg t) (by linarith [hs_pos]))
  have hpic (w : ℝ) : Real.pi * (w / (Real.pi * δ)) = w / δ := by field_simp [Real.pi_pos.ne']
  have hrad' (k : ℕ) : ∫ z : ℂ, (‖z‖ ^ 2) ^ k * twoIntervalRadialPDF M2 M4 δ z =
      w₁ / δ * ((δ ^ (k + 1) - (0 : ℝ) ^ (k + 1)) / ((k : ℝ) + 1)) + w₂ / δ *
        (((R + δ / 2) ^ (k + 1) - (R - δ / 2) ^ (k + 1)) / ((k : ℝ) + 1)) := by
    change ∫ z : ℂ, (‖z‖ ^ 2) ^ k * radialMix _ _ _ _ _ z = _; rw [hrad k, mul_add, ← mul_assoc,
      ← mul_assoc, hpic w₁, hpic w₂]
  have hstep (u v : ℝ) : w₁ / δ * (δ * u) + w₂ / δ * (δ * v) = w₁ * u + w₂ * v := by
    rw [← mul_assoc, div_mul_cancel₀ _ hδ.ne', ← mul_assoc, div_mul_cancel₀ _ hδ.ne']
  have htR : t * R = t * M2 + s := by dsimp only [R]; rw [mul_add, mul_div_cancel₀ _ ht_pos.ne']
  have hw_lin (u v x : ℝ) (h : s * u + t ^ 2 * v = x * (t ^ 2 + s)) : w₁ * u + w₂ * v = x := by
    dsimp only [w₁, w₂]; rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div,
      div_eq_iff hden_pos.ne', h]
  have hmass : ∫ z : ℂ, twoIntervalRadialPDF M2 M4 δ z = 1 := by
    have h0 := hrad' 0; simp only [pow_zero, one_mul, zero_add, pow_one, Nat.cast_zero, div_one,
      sub_zero] at h0; rw [h0, show R + δ / 2 - (R - δ / 2) = δ by ring,
      div_mul_cancel₀ _ hδ.ne', div_mul_cancel₀ _ hδ.ne', hw_sum]
  have hm2 : ∫ z : ℂ, ‖z‖ ^ 2 * twoIntervalRadialPDF M2 M4 δ z = M2 := by
    have h1 := hrad' 1; simp only [pow_one, Nat.cast_one] at h1
    rw [h1, show (δ ^ (1 + 1) - (0 : ℝ) ^ (1 + 1)) / (1 + 1) = δ * (δ / 2) by ring, show ((R +
      δ / 2) ^ (1 + 1) - (R - δ / 2) ^ (1 + 1)) / (1 + 1) = δ * R by ring, hstep]
    exact hw_lin _ _ _ (by rw [show t ^ 2 * R = t * (t * R) by ring, htR]; dsimp only [t]; ring)
  have hm4 : ∫ z : ℂ, ‖z‖ ^ 4 * twoIntervalRadialPDF M2 M4 δ z = M4 := by
    have h2 := hrad' 2; simp only [Nat.cast_ofNat] at h2
    rw [show (fun z : ℂ ↦ ‖z‖ ^ 4 * twoIntervalRadialPDF M2 M4 δ z) = fun z ↦ (‖z‖ ^ 2) ^ 2 *
        twoIntervalRadialPDF M2 M4 δ z from funext fun z ↦ by ring, h2,
      show (δ ^ (2 + 1) - (0 : ℝ) ^ (2 + 1)) / (2 + 1) = δ * (δ ^ 2 / 3) by ring,
      show ((R + δ / 2) ^ (2 + 1) - (R - δ / 2) ^ (2 + 1)) / (2 + 1) =
        δ * (R ^ 2 + δ ^ 2 / 12) by ring, hstep, show w₁ * (δ ^ 2 / 3) + w₂ *
        (R ^ 2 + δ ^ 2 / 12) = (w₁ * (δ / 2) ^ 2 + w₂ * R ^ 2) + (w₁ + w₂) * (δ ^ 2 / 12) by ring,
      hw_sum, one_mul, hw_lin _ _ (M2 ^ 2 + s) (by
        rw [show t ^ 2 * R ^ 2 = (t * R) ^ 2 by ring, htR]; dsimp only [t]; ring)]
    dsimp only [s]; ring
  exact ⟨⟨isProbDensity_iff.mpr ⟨hp_meas.aemeasurable, ae_of_all _ fun z ↦ (hp_bd z).1,
    (hint_pow 0).congr (ae_of_all _ fun _ ↦ by simp only [pow_zero, one_mul]; rfl), hmass⟩,
    (hint_pow 1).congr (ae_of_all _ fun _ ↦ by simp only [pow_one]; rfl), (hint_pow 2).congr
    (ae_of_all _ fun z ↦ by
      change (‖z‖ ^ 2) ^ 2 * twoIntervalRadialPDF M2 M4 δ z =
        ‖z‖ ^ 4 * twoIntervalRadialPDF M2 M4 δ z
      ring), hm2, hm4⟩, hint_log, hp_bd⟩

/-- Explicit two-interval radial mixture witness for $0 < M_2$ and $M_2^2 < M_4$. -/
theorem exists_hasComplexMoments_of_sq_lt {M2 M4 : ℝ} (hM2 : 0 < M2) (hvar : M2 ^ 2 < M4) :
    ∃ p : ℂ → ℝ, HasComplexMoments p M2 M4 ∧
      Integrable (fun z : ℂ ↦ p z * Real.log (p z)) volume := by
  let δ := min M2 (Real.sqrt (M4 - M2 ^ 2)); have hV : 0 < M4 - M2 ^ 2 := sub_pos.mpr hvar
  have hδ_pos : 0 < δ := lt_min hM2 (Real.sqrt_pos.mpr hV)
  have h2 := pow_le_pow_left₀ hδ_pos.le (min_le_right M2 (Real.sqrt (M4 - M2 ^ 2))) 2
  rw [Real.sq_sqrt hV.le] at h2
  obtain ⟨hmom, hlog, _⟩ :=
    twoIntervalRadialPDF_properties (M2 := M2) (M4 := M4) hδ_pos (min_le_left _ _) (by linarith)
  exact ⟨twoIntervalRadialPDF M2 M4 δ, hmom, hlog⟩

/-- Existence of a valid input density $p_x$ for $p_i > 0$ and $d_i > 0$. -/
theorem exists_hasComplexMoments_input {p_i d_i : ℝ} (hp : 0 < p_i) (hd : 0 < d_i) :
    ∃ p_x : ℂ → ℝ, HasComplexMoments p_x p_i (d_i + p_i ^ 2) :=
  let ⟨p_x, hmom, _⟩ := exists_hasComplexMoments_of_sq_lt hp (by linarith); ⟨p_x, hmom⟩

/-- Existence of a valid output density $p_z$ with log-integrability and positive entropy for
$p_i \ge 0$ and $d_i \ge 0$. -/
theorem exists_hasComplexMoments_output (h_i : ℂ) {p_i d_i : ℝ} (hp : 0 ≤ p_i) (hd : 0 ≤ d_i) :
    ∃ p_z : ℂ → ℝ, HasComplexMoments p_z
        (subcarrierOutputMoment2 h_i p_i) (subcarrierOutputMoment4 h_i p_i d_i) ∧
      Integrable (fun z : ℂ ↦ p_z z * Real.log (p_z z)) volume ∧
      0 < densityDiffEntropy volume p_z := by
  let M2 := subcarrierOutputMoment2 h_i p_i; let M4 := subcarrierOutputMoment4 h_i p_i d_i
  have hM2_ge : 1 ≤ M2 := by
    dsimp only [M2]; rw [subcarrierOutputMoment2_def]
    exact le_add_of_nonneg_left (mul_nonneg (sq_nonneg _) hp)
  have hV_ge : 1 ≤ M4 - M2 ^ 2 := by
    rw [show M4 - M2 ^ 2 = ‖h_i‖ ^ 4 * d_i + 2 * ‖h_i‖ ^ 2 * p_i + 1 from by
      dsimp only [M2, M4]; rw [subcarrierOutputMoment2_def, subcarrierOutputMoment4_def]; ring]
    linarith [mul_nonneg (pow_nonneg (norm_nonneg h_i) 4) hd, mul_nonneg (sq_nonneg ‖h_i‖) hp]
  obtain ⟨hmom, hlog, hbd⟩ := twoIntervalRadialPDF_properties one_pos hM2_ge (by linarith)
  have hint := integral_mono (hmom.1.integrable.const_mul (Real.log Real.pi)) hlog.neg fun z ↦ by
    dsimp only [Pi.neg_apply]
    rcases (hbd z).1.eq_or_lt with h0 | hpos
    · dsimp only [M2, M4] at h0 ⊢; rw [← h0, zero_mul, neg_zero, mul_zero]
    · have hm := mul_le_mul_of_nonneg_left ((Real.log_le_log hpos
        ((hbd z).2.trans_eq (by rw [mul_one]))).trans_eq (Real.log_inv Real.pi)) hpos.le
      rw [mul_neg, mul_comm _ (Real.log Real.pi)] at hm; linarith
  dsimp only [Pi.neg_apply] at hint
  rw [integral_const_mul, hmom.1.integral_eq_one, mul_one, integral_neg,
    ← densityDiffEntropy_def] at hint
  exact ⟨twoIntervalRadialPDF M2 M4 1, hmom, hlog,
    (Real.log_pos (by linarith [Real.two_le_pi])).trans_le hint⟩

end HasComplexMomentsAndWitnesses

/-! ### 4. Single-subcarrier optimization problem and upper bound -/

section SubcarrierEntropyOptimization

/-- Single-subcarrier maximum output differential entropy $\tilde{R}_i(p_i, d_i)$ over input
densities $p_x$ under standard complex Gaussian noise `complexStdNormalPDF` (eq. (23)). -/
noncomputable def singleSubcarrierMaxOutputEntropy (h_i : ℂ) (p_i d_i : ℝ) : ℝ :=
  sSup ((fun p_x : ℂ → ℝ ↦ densityDiffEntropy volume (channelOutputDensity h_i
    complexStdNormalPDF p_x)) '' {p_x : ℂ → ℝ | HasComplexMoments p_x p_i (d_i + p_i ^ 2) ∧
    Integrable (fun z : ℂ ↦ channelOutputDensity h_i complexStdNormalPDF p_x z *
      Real.log (channelOutputDensity h_i complexStdNormalPDF p_x z)) volume})

/-- Definitional unfolding of `singleSubcarrierMaxOutputEntropy`. -/
theorem singleSubcarrierMaxOutputEntropy_def (h_i : ℂ) (p_i d_i : ℝ) :
    singleSubcarrierMaxOutputEntropy h_i p_i d_i = sSup ((fun p_x : ℂ → ℝ ↦ densityDiffEntropy
      volume (channelOutputDensity h_i complexStdNormalPDF p_x)) '' {p_x : ℂ → ℝ |
      HasComplexMoments p_x p_i (d_i + p_i ^ 2) ∧ Integrable (fun z : ℂ ↦ channelOutputDensity
      h_i complexStdNormalPDF p_x z * Real.log (channelOutputDensity h_i complexStdNormalPDF p_x
      z)) volume}) := by rfl

/-- Moment-constrained maximum-entropy upper bound $\overline{R}_i(p_i, d_i)$ (eq. (24)). -/
noncomputable def maxEntUpperBound (h_i : ℂ) (p_i d_i : ℝ) : ℝ :=
  sSup (densityDiffEntropy volume '' {p_z : ℂ → ℝ | HasComplexMoments p_z
      (subcarrierOutputMoment2 h_i p_i) (subcarrierOutputMoment4 h_i p_i d_i) ∧
    Integrable (fun z : ℂ ↦ p_z z * Real.log (p_z z)) volume})

/-- Definitional unfolding of `maxEntUpperBound`. -/
theorem maxEntUpperBound_def (h_i : ℂ) (p_i d_i : ℝ) : maxEntUpperBound h_i p_i d_i =
    sSup (densityDiffEntropy volume '' {p_z : ℂ → ℝ | HasComplexMoments p_z
      (subcarrierOutputMoment2 h_i p_i) (subcarrierOutputMoment4 h_i p_i d_i) ∧
      Integrable (fun z : ℂ ↦ p_z z * Real.log (p_z z)) volume}) := by rfl

end SubcarrierEntropyOptimization

/-! ### 5. Non-tautological upper bound, inverse moments, and deconvolution tightness -/

section DeconvolutionTightness

private lemma continuous_std_sub (h_i : ℂ) :
    Continuous fun p : ℂ × ℂ ↦ complexStdNormalPDF (p.1 - h_i * p.2) :=
  continuous_complexStdNormalPDF.comp (continuous_fst.sub (continuous_const.mul continuous_snd))

private lemma integrable_channelOutput_kernel (h_i : ℂ) {p_x : ℂ → ℝ}
    (hpx : IsProbDensity volume p_x) (z : ℂ) :
    Integrable (fun x : ℂ ↦ p_x x * complexStdNormalPDF (z - h_i * x)) volume :=
  (hpx.integrable.mul_const Real.pi⁻¹).mono' (hpx.aemeasurable.aestronglyMeasurable.mul
    (continuous_complexStdNormalPDF.comp (continuous_const.sub (continuous_const.mul
      continuous_id))).aestronglyMeasurable) (hpx.ae_nonneg.mono fun _ hx ↦ by
    rw [Real.norm_of_nonneg (mul_nonneg hx (complexStdNormalPDF_nonneg _))]
    exact mul_le_mul_of_nonneg_left (complexStdNormalPDF_le_inv_pi _) hx)

/-- Nonnegativity of `channelOutputDensity h_i complexStdNormalPDF p_x z` everywhere. -/
theorem channelOutputDensity_complexStdNormalPDF_nonneg (h_i : ℂ) {p_x : ℂ → ℝ}
    (hpx : IsProbDensity volume p_x) (z : ℂ) :
    0 ≤ channelOutputDensity h_i complexStdNormalPDF p_x z :=
  integral_nonneg_of_ae (hpx.ae_nonneg.mono fun _ hx ↦ mul_nonneg hx (complexStdNormalPDF_nonneg _))

/-- Pointwise upper bound `channelOutputDensity h_i complexStdNormalPDF p_x z ≤ π⁻¹`. -/
theorem channelOutputDensity_complexStdNormalPDF_le_inv_pi (h_i : ℂ) {p_x : ℂ → ℝ}
    (hpx : IsProbDensity volume p_x) (z : ℂ) :
    channelOutputDensity h_i complexStdNormalPDF p_x z ≤ Real.pi⁻¹ :=
  (integral_mono_ae (integrable_channelOutput_kernel h_i hpx z) (hpx.integrable.mul_const _)
    (hpx.ae_nonneg.mono fun _ hx ↦ mul_le_mul_of_nonneg_left (complexStdNormalPDF_le_inv_pi _)
      hx)).trans_eq (by rw [integral_mul_const, hpx.integral_eq_one, one_mul])

private lemma integrable_prod_channelOutput_kernel (h_i : ℂ) {p_x : ℂ → ℝ}
    (hpx : IsProbDensity volume p_x) : Integrable (fun p : ℂ × ℂ ↦
      p_x p.2 * complexStdNormalPDF (p.1 - h_i * p.2)) (volume.prod volume) :=
  (integrable_prod_iff' (hpx.aemeasurable.aestronglyMeasurable.comp_snd.mul
    (continuous_std_sub h_i).aestronglyMeasurable)).mpr ⟨hpx.ae_nonneg.mono fun x _ ↦
      (integrable_complexStdNormalPDF.comp_sub_right (h_i * x)).const_mul (p_x x),
    hpx.integrable.congr (hpx.ae_nonneg.mono fun x hx ↦ by
      change p_x x = ∫ z : ℂ, ‖p_x x * complexStdNormalPDF (z - h_i * x)‖
      rw [integral_congr_ae (ae_of_all _ fun z ↦ Real.norm_of_nonneg (mul_nonneg hx
        (complexStdNormalPDF_nonneg _))), integral_const_mul, integral_sub_right_eq_self
        complexStdNormalPDF _, integral_complexStdNormalPDF, mul_one])⟩

/-- `channelOutputDensity h_i complexStdNormalPDF p_x` is a probability density on `ℂ`. -/
theorem isProbDensity_channelOutputDensity_complexStdNormalPDF (h_i : ℂ) {p_x : ℂ → ℝ}
    (hpx : IsProbDensity volume p_x) :
    IsProbDensity volume (channelOutputDensity h_i complexStdNormalPDF p_x) := by
  have hf := integrable_prod_channelOutput_kernel h_i hpx
  refine isProbDensity_iff.mpr ⟨hf.integral_prod_left.aemeasurable, ae_of_all _
    (channelOutputDensity_complexStdNormalPDF_nonneg h_i hpx), hf.integral_prod_left, ?_⟩
  change ∫ z : ℂ, ∫ x : ℂ, p_x x * complexStdNormalPDF (z - h_i * x) = 1
  rw [integral_integral_swap hf, show (fun x : ℂ ↦ ∫ z : ℂ, p_x x * complexStdNormalPDF
      (z - h_i * x)) = p_x from funext fun x ↦ by rw [integral_const_mul,
    integral_sub_right_eq_self complexStdNormalPDF _, integral_complexStdNormalPDF, mul_one],
    hpx.integral_eq_one]

private lemma norm_add_sq_le_two (w n : ℂ) : ‖w + n‖ ^ 2 ≤ 2 * ‖w‖ ^ 2 + 2 * ‖n‖ ^ 2 :=
  (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le w n) 2).trans (by linarith [sq_nonneg (‖w‖ - ‖n‖)])

private lemma integrable_norm_add_pow_mul_std {k : ℕ} {C : ℝ} (w : ℂ)
    (hint : Integrable (fun n : ℂ ↦ ‖n‖ ^ k * complexStdNormalPDF n) volume)
    (hbd : ∀ n : ℂ, ‖w + n‖ ^ k ≤ C * ‖w‖ ^ k + C * ‖n‖ ^ k) :
    Integrable (fun n : ℂ ↦ ‖w + n‖ ^ k * complexStdNormalPDF n) volume :=
  (integrable_add_fn (integrable_complexStdNormalPDF.const_mul (C * ‖w‖ ^ k))
    (hint.const_mul C)).mono' (((continuous_const.add continuous_id).norm.pow k |>.mul
    continuous_complexStdNormalPDF).aestronglyMeasurable) (ae_of_all _ fun n ↦ by
      rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg (norm_nonneg _) k)
        (complexStdNormalPDF_nonneg n))]
      exact (mul_le_mul_of_nonneg_right (hbd n) (complexStdNormalPDF_nonneg n)).trans_eq (by ring))

private lemma integrable_norm_add_sq_mul_std (w : ℂ) :
    Integrable (fun n : ℂ ↦ ‖w + n‖ ^ 2 * complexStdNormalPDF n) volume :=
  integrable_norm_add_pow_mul_std (C := 2) w integrable_norm_sq_mul_complexStdNormalPDF
    (norm_add_sq_le_two w)

private lemma integrable_norm_add_pow_four_mul_std (w : ℂ) :
    Integrable (fun n : ℂ ↦ ‖w + n‖ ^ 4 * complexStdNormalPDF n) volume :=
  integrable_norm_add_pow_mul_std (C := 8) w integrable_norm_pow_four_mul_complexStdNormalPDF
    fun n ↦ (show ‖w + n‖ ^ 4 = (‖w + n‖ ^ 2) ^ 2 by ring) ▸ ((pow_le_pow_left₀ (sq_nonneg _)
      (norm_add_sq_le_two w n) 2).trans (by linarith [sq_nonneg (‖w‖ ^ 2 - ‖n‖ ^ 2)]))

private lemma moment_channelOutputDensity_aux (h_i : ℂ) (k : ℕ) {p_x P : ℂ → ℝ}
    (hpx_pdf : IsProbDensity volume p_x)
    (hn_int : ∀ w : ℂ, Integrable (fun n : ℂ ↦ ‖w + n‖ ^ k * complexStdNormalPDF n) volume)
    (hn_val : ∀ x : ℂ, (∫ n : ℂ, ‖h_i * x + n‖ ^ k * complexStdNormalPDF n) = P x)
    (hP_int : Integrable (fun x : ℂ ↦ P x * p_x x) volume) :
    Integrable (fun z : ℂ ↦ ‖z‖ ^ k * channelOutputDensity h_i complexStdNormalPDF p_x z)
      volume ∧ (∫ z : ℂ, ‖z‖ ^ k * channelOutputDensity h_i complexStdNormalPDF p_x z =
        ∫ x : ℂ, P x * p_x x) := by
  let F : ℂ × ℂ → ℝ := fun p ↦ ‖p.1‖ ^ k * (p_x p.2 * complexStdNormalPDF (p.1 - h_i * p.2))
  have hm : AEStronglyMeasurable F (volume.prod volume) :=
    (continuous_fst.norm.pow k).aestronglyMeasurable.mul (hpx_pdf.aemeasurable
      |>.aestronglyMeasurable.comp_snd.mul (continuous_std_sub h_i).aestronglyMeasurable)
  have hpt (x z : ℂ) : F (z, x) = p_x x * (‖h_i * x + (z - h_i * x)‖ ^ k *
      complexStdNormalPDF (z - h_i * x)) := by dsimp only [F]; rw [add_sub_cancel]; ring
  have hinner (x : ℂ) : (∫ z : ℂ, F (z, x)) = P x * p_x x := by
    rw [show (fun z ↦ F (z, x)) = _ from funext (hpt x), integral_const_mul,
      integral_sub_right_eq_self (fun n ↦ ‖h_i * x + n‖ ^ k * complexStdNormalPDF n) _,
      hn_val x, mul_comm]
  have hF_int := (integrable_prod_iff' hm).mpr ⟨hpx_pdf.ae_nonneg.mono fun x _ ↦ (((hn_int _)
      |>.comp_sub_right _).const_mul _).congr (ae_of_all _ fun z ↦ (hpt x z).symm),
    hP_int.congr (hpx_pdf.ae_nonneg.mono fun x hx ↦ by
      dsimp only; rw [← hinner x]; exact integral_congr_ae (ae_of_all _ fun z ↦
        (Real.norm_of_nonneg (mul_nonneg (pow_nonneg (norm_nonneg _) k)
          (mul_nonneg hx (complexStdNormalPDF_nonneg _)))).symm))⟩
  have heq : (fun z : ℂ ↦ ‖z‖ ^ k * channelOutputDensity h_i complexStdNormalPDF p_x z) =
      fun z ↦ ∫ x, F (z, x) := funext fun z ↦ by
    dsimp only [F]; rw [channelOutputDensity_def, ← integral_const_mul]
  exact ⟨hF_int.integral_prod_left.congr (ae_of_all _ fun z ↦ (congrFun heq z).symm), by
    rw [heq, integral_integral_swap hF_int]; exact integral_congr_ae (ae_of_all _ hinner)⟩

private lemma moment2_channelOutputDensity (h_i : ℂ) {p_x : ℂ → ℝ} (hpx_pdf : IsProbDensity
    volume p_x) (hpx_m2 : Integrable (fun x : ℂ ↦ ‖x‖ ^ 2 * p_x x) volume) :
    Integrable (fun z : ℂ ↦ ‖z‖ ^ 2 * channelOutputDensity h_i complexStdNormalPDF p_x z) volume ∧
    (∫ z : ℂ, ‖z‖ ^ 2 * channelOutputDensity h_i complexStdNormalPDF p_x z =
      ‖h_i‖ ^ 2 * (∫ x : ℂ, ‖x‖ ^ 2 * p_x x) + 1) := by
  have hP_eq : (fun x : ℂ ↦ (‖h_i‖ ^ 2 * ‖x‖ ^ 2 + 1) * p_x x) = fun x ↦ ‖h_i‖ ^ 2 *
      (‖x‖ ^ 2 * p_x x) + p_x x := funext fun x ↦ by ring
  obtain ⟨hint, hm⟩ := moment_channelOutputDensity_aux h_i 2 hpx_pdf integrable_norm_add_sq_mul_std
    (fun x ↦ by rw [integral_norm_add_sq_complexStdNormalPDF, norm_mul, mul_pow])
    (hP_eq ▸ integrable_add_fn (hpx_m2.const_mul _) hpx_pdf.integrable)
  exact ⟨hint, hm.trans (by rw [hP_eq, integral_add (hpx_m2.const_mul _) hpx_pdf.integrable,
    integral_const_mul, hpx_pdf.integral_eq_one])⟩

private lemma moment4_channelOutputDensity (h_i : ℂ) {p_x : ℂ → ℝ}
    (hpx_pdf : IsProbDensity volume p_x) (hpx_m2 : Integrable (fun x : ℂ ↦ ‖x‖ ^ 2 * p_x x) volume)
    (hpx_m4 : Integrable (fun x : ℂ ↦ ‖x‖ ^ 4 * p_x x) volume) :
    Integrable (fun z : ℂ ↦ ‖z‖ ^ 4 * channelOutputDensity h_i complexStdNormalPDF p_x z) volume ∧
    (∫ z : ℂ, ‖z‖ ^ 4 * channelOutputDensity h_i complexStdNormalPDF p_x z = ‖h_i‖ ^ 4 *
      (∫ x : ℂ, ‖x‖ ^ 4 * p_x x) + 4 * ‖h_i‖ ^ 2 * (∫ x : ℂ, ‖x‖ ^ 2 * p_x x) + 2) := by
  have h12 := integrable_add_fn (hpx_m4.const_mul (‖h_i‖ ^ 4)) (hpx_m2.const_mul (4 * ‖h_i‖ ^ 2))
  have hP_eq : (fun x : ℂ ↦ (‖h_i‖ ^ 4 * ‖x‖ ^ 4 + 4 * ‖h_i‖ ^ 2 * ‖x‖ ^ 2 + 2) * p_x x) = fun x ↦
      (‖h_i‖ ^ 4 * (‖x‖ ^ 4 * p_x x) + 4 * ‖h_i‖ ^ 2 * (‖x‖ ^ 2 * p_x x)) + 2 * p_x x :=
    funext fun x ↦ by ring
  obtain ⟨hint, hm⟩ := moment_channelOutputDensity_aux h_i 4 hpx_pdf
    integrable_norm_add_pow_four_mul_std (fun x ↦ by
      rw [integral_norm_add_pow_four_complexStdNormalPDF, norm_mul, mul_pow, mul_pow]; ring)
    (hP_eq ▸ integrable_add_fn h12 (hpx_pdf.integrable.const_mul 2))
  exact ⟨hint, hm.trans (by rw [hP_eq, integral_add h12 (hpx_pdf.integrable.const_mul 2),
    integral_add (hpx_m4.const_mul _) (hpx_m2.const_mul _), integral_const_mul,
    integral_const_mul, integral_const_mul, hpx_pdf.integral_eq_one]; ring)⟩

/-- Forward moment propagation through `channelOutputDensity h_i complexStdNormalPDF p_x`. -/
theorem hasComplexMoments_channelOutputDensity_complexStdNormalPDF (h_i : ℂ) {p_x : ℂ → ℝ}
    {p_i d_i : ℝ} (hpx : HasComplexMoments p_x p_i (d_i + p_i ^ 2)) :
    HasComplexMoments (channelOutputDensity h_i complexStdNormalPDF p_x)
      (subcarrierOutputMoment2 h_i p_i) (subcarrierOutputMoment4 h_i p_i d_i) := by
  rcases hpx with ⟨hpx_pdf, hpx_m2_int, hpx_m4_int, hpx_m2, hpx_m4⟩
  obtain ⟨hm2_int, hm2_eq⟩ := moment2_channelOutputDensity h_i hpx_pdf hpx_m2_int
  obtain ⟨hm4_int, hm4_eq⟩ := moment4_channelOutputDensity h_i hpx_pdf hpx_m2_int hpx_m4_int
  exact ⟨isProbDensity_channelOutputDensity_complexStdNormalPDF h_i hpx_pdf, hm2_int, hm4_int,
    by rw [hm2_eq, hpx_m2, subcarrierOutputMoment2_def],
    by rw [hm4_eq, hpx_m2, hpx_m4, subcarrierOutputMoment4_def]⟩

private lemma mul_log_ge_mul_log_add_sub {u g : ℝ} (hu : 0 ≤ u) (hg : 0 < g) :
    u * Real.log g + u - g ≤ u * Real.log u := by
  rcases hu.eq_or_lt with rfl | hp
  · simp only [zero_mul, zero_add, zero_sub, neg_nonpos]; exact hg.le
  have hm := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos hg hp)) hp.le
  rw [Real.log_div hg.ne' hp.ne', mul_sub, mul_sub, mul_div_cancel₀ g hp.ne', mul_one] at hm
  linarith

/-- Log-integrability of `channelOutputDensity h_i complexStdNormalPDF p_x`. -/
theorem integrable_channelOutputDensity_complexStdNormalPDF_mul_log (h_i : ℂ) {p_x : ℂ → ℝ}
    (hpx_pdf : IsProbDensity volume p_x)
    (hpx_m2 : Integrable (fun x : ℂ ↦ ‖x‖ ^ 2 * p_x x) volume) :
    Integrable (fun z : ℂ ↦ channelOutputDensity h_i complexStdNormalPDF p_x z *
      Real.log (channelOutputDensity h_i complexStdNormalPDF p_x z)) volume := by
  let p_z := channelOutputDensity h_i complexStdNormalPDF p_x
  have hpz_pdf := isProbDensity_channelOutputDensity_complexStdNormalPDF h_i hpx_pdf
  obtain ⟨hm2_int, _⟩ := moment2_channelOutputDensity h_i hpx_pdf hpx_m2
  have hexp : Integrable (fun z : ℂ ↦ Real.exp (-‖z‖ ^ 2)) volume :=
    (integrable_complexStdNormalPDF.const_mul Real.pi).congr (ae_of_all _ fun z ↦ by
      dsimp only; rw [complexStdNormalPDF_def, mul_inv_cancel_left₀ Real.pi_pos.ne'])
  refine (integrable_add_fn hm2_int hexp).mono' (Real.continuous_mul_log.comp_aestronglyMeasurable
    hpz_pdf.aemeasurable.aestronglyMeasurable) (ae_of_all _ fun z ↦ ?_)
  have hpz_nn := channelOutputDensity_complexStdNormalPDF_nonneg h_i hpx_pdf z
  have hpz_lt : p_z z < 1 := (channelOutputDensity_complexStdNormalPDF_le_inv_pi h_i hpx_pdf z
    ).trans_lt (inv_lt_one_of_one_lt₀ (by linarith [Real.two_le_pi]))
  have hnonpos : p_z z * Real.log (p_z z) ≤ 0 := hpz_nn.eq_or_lt.elim (fun h0 ↦ by
    dsimp only [p_z]; rw [← h0, zero_mul]) fun hp ↦
    mul_nonpos_of_nonneg_of_nonpos hp.le (Real.log_nonpos hp.le hpz_lt.le)
  have hlb := Real.log_exp (-‖z‖ ^ 2) ▸ mul_log_ge_mul_log_add_sub hpz_nn (Real.exp_pos (-‖z‖ ^ 2))
  change ‖p_z z * Real.log (p_z z)‖ ≤ ‖z‖ ^ 2 * p_z z + Real.exp (-‖z‖ ^ 2)
  rw [Real.norm_eq_abs, abs_of_nonpos hnonpos]; linarith

private lemma densityDiffEntropy_le_of_gaussian {a c : ℝ} (hc : 0 < c) {q : ℂ → ℝ}
    (hq_pdf : IsProbDensity volume q)
    (hg_pdf : IsProbDensity volume (fun z : ℂ ↦ c⁻¹ * Real.exp (-a * ‖z‖ ^ 2)))
    (hq_m2 : Integrable (fun z : ℂ ↦ ‖z‖ ^ 2 * q z) volume)
    (hq_log : Integrable (fun z : ℂ ↦ q z * Real.log (q z)) volume) :
    densityDiffEntropy volume q ≤ Real.log c + a * ∫ z : ℂ, ‖z‖ ^ 2 * q z := by
  have hg_pos (z : ℂ) : 0 < c⁻¹ * Real.exp (-a * ‖z‖ ^ 2) := mul_pos (inv_pos.mpr hc)
    (Real.exp_pos _)
  have hdiv_ae : (fun z : ℂ ↦ q z * Real.log (q z / (c⁻¹ * Real.exp (-a * ‖z‖ ^ 2)))) =ᵐ[volume]
      fun z ↦ (q z * Real.log (q z) + Real.log c * q z) + a * (‖z‖ ^ 2 * q z) :=
    hq_pdf.ae_nonneg.mono fun z hqz ↦ hqz.eq_or_lt.elim
      (fun h0 ↦ by dsimp only; simp only [← h0, zero_mul, mul_zero, add_zero]) fun hp ↦ by
      dsimp only; rw [Real.log_div hp.ne' (hg_pos z).ne', Real.log_mul (inv_pos.mpr hc).ne'
        (Real.exp_pos _).ne', Real.log_inv, Real.log_exp]; ring
  have h12 := integrable_add_fn hq_log (hq_pdf.integrable.const_mul (Real.log c))
  have hkl := densityRelEntropy_nonneg hq_pdf.ae_nonneg (ae_of_all _ fun z ↦ (hg_pos z).le)
    (ae_of_all _ fun z h0 ↦ absurd h0 (hg_pos z).ne') hq_pdf.integrable hg_pdf.integrable
    (hq_pdf.integral_eq_one.trans hg_pdf.integral_eq_one.symm)
    ((integrable_add_fn h12 (hq_m2.const_mul a)).congr hdiv_ae.symm)
  rw [densityRelEntropy_def, integral_congr_ae hdiv_ae, integral_add h12 (hq_m2.const_mul _),
    integral_add hq_log (hq_pdf.integrable.const_mul _), integral_const_mul, integral_const_mul,
    hq_pdf.integral_eq_one, show ∫ z : ℂ, q z * Real.log (q z) = -densityDiffEntropy volume q by
      rw [densityDiffEntropy_def, neg_neg]] at hkl; linarith

/-- Unconditional boundedness above of `maxEntUpperBound` via `densityRelEntropy_nonneg`. -/
theorem bddAbove_maxEntUpperBound (h_i : ℂ) (p_i d_i : ℝ) : BddAbove (densityDiffEntropy volume
    '' {p_z : ℂ → ℝ | HasComplexMoments p_z (subcarrierOutputMoment2 h_i p_i)
      (subcarrierOutputMoment4 h_i p_i d_i) ∧ Integrable (fun z ↦ p_z z * Real.log (p_z z))
      volume}) := by
  refine ⟨Real.log Real.pi + subcarrierOutputMoment2 h_i p_i, ?_⟩
  rintro _ ⟨p_z, ⟨⟨hpz_pdf, hpz_m2_int, _, hpz_m2, _⟩, hpz_log⟩, rfl⟩
  exact (densityDiffEntropy_le_of_gaussian Real.pi_pos hpz_pdf ((funext fun z ↦ by
    rw [complexStdNormalPDF_def, neg_one_mul] : (fun z : ℂ ↦ Real.pi⁻¹ *
      Real.exp (-(1 : ℝ) * ‖z‖ ^ 2)) = complexStdNormalPDF).symm ▸
    isProbDensity_complexStdNormalPDF) hpz_m2_int hpz_log).trans_eq (by rw [hpz_m2, one_mul])

/-- Nonemptiness of the feasible set in `singleSubcarrierMaxOutputEntropy` for $p_i, d_i > 0$. -/
theorem nonempty_singleSubcarrierMaxOutputEntropy_set (h_i : ℂ) {p_i d_i : ℝ} (hp : 0 < p_i)
    (hd : 0 < d_i) : {p_x : ℂ → ℝ | HasComplexMoments p_x p_i (d_i + p_i ^ 2) ∧ Integrable
      (fun z : ℂ ↦ channelOutputDensity h_i complexStdNormalPDF p_x z *
        Real.log (channelOutputDensity h_i complexStdNormalPDF p_x z)) volume}.Nonempty :=
  let ⟨p_x, hpx⟩ := exists_hasComplexMoments_input hp hd
  ⟨p_x, hpx, integrable_channelOutputDensity_complexStdNormalPDF_mul_log h_i hpx.1 hpx.2.1⟩

/-- **Maximum-Entropy Upper Bound $\tilde{R}_i(p_i, d_i) \le \overline{R}_i(p_i, d_i)$
(eq. (24) , lines 287–292)** for all $p_i \ge 0$ and $d_i \ge 0$. -/
theorem singleSubcarrierMaxOutputEntropy_le_maxEntUpperBound (h_i : ℂ) {p_i d_i : ℝ}
    (hp : 0 ≤ p_i) (hd : 0 ≤ d_i) :
    singleSubcarrierMaxOutputEntropy h_i p_i d_i ≤ maxEntUpperBound h_i p_i d_i := by
  rw [singleSubcarrierMaxOutputEntropy_def, maxEntUpperBound_def]
  have hbdd := bddAbove_maxEntUpperBound h_i p_i d_i
  by_cases hne : {p_x : ℂ → ℝ | HasComplexMoments p_x p_i (d_i + p_i ^ 2) ∧
      Integrable (fun z : ℂ ↦ channelOutputDensity h_i complexStdNormalPDF p_x z *
        Real.log (channelOutputDensity h_i complexStdNormalPDF p_x z)) volume}.Nonempty
  · refine csSup_le (hne.image _) ?_; rintro _ ⟨p_x, ⟨hpx, hlog⟩, rfl⟩
    exact le_csSup hbdd ⟨channelOutputDensity h_i complexStdNormalPDF p_x,
      ⟨hasComplexMoments_channelOutputDensity_complexStdNormalPDF h_i hpx, hlog⟩, rfl⟩
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, Set.image_empty, Real.sSup_empty]
    obtain ⟨p_z, hpz, hpz_log, hpz_pos⟩ := exists_hasComplexMoments_output h_i hp hd
    exact hpz_pos.le.trans (le_csSup hbdd ⟨p_z, ⟨hpz, hpz_log⟩, rfl⟩)

private lemma lintegral_norm_pow_mul_channelOutputDensity (h_i : ℂ) (k : ℕ) {p_x : ℂ → ℝ}
    (hpx_pdf : IsProbDensity volume p_x) (hn_int : ∀ x : ℂ, Integrable
      (fun n : ℂ ↦ ‖h_i * x + n‖ ^ k * complexStdNormalPDF n) volume) :
    ∫⁻ z : ℂ, ENNReal.ofReal (‖z‖ ^ k * channelOutputDensity h_i complexStdNormalPDF p_x z) =
      ∫⁻ x : ℂ, ENNReal.ofReal (p_x x) *
        ENNReal.ofReal (∫ n : ℂ, ‖h_i * x + n‖ ^ k * complexStdNormalPDF n) := by
  have hlhs : ∫⁻ z : ℂ, ENNReal.ofReal (‖z‖ ^ k * channelOutputDensity h_i complexStdNormalPDF
      p_x z) = ∫⁻ z : ℂ, ∫⁻ x : ℂ, ENNReal.ofReal (‖z‖ ^ k) * (ENNReal.ofReal (p_x x) *
        ENNReal.ofReal (complexStdNormalPDF (z - h_i * x))) := lintegral_congr fun z ↦ by
    rw [ENNReal.ofReal_mul (pow_nonneg (norm_nonneg z) k), channelOutputDensity_def,
      ofReal_integral_eq_lintegral_ofReal (integrable_channelOutput_kernel h_i hpx_pdf z)
        (hpx_pdf.ae_nonneg.mono fun _ hx ↦ mul_nonneg hx (complexStdNormalPDF_nonneg _)),
      lintegral_congr_ae (hpx_pdf.ae_nonneg.mono fun _ hx ↦ ENNReal.ofReal_mul hx)]
    exact (lintegral_const_mul'' _ (hpx_pdf.aemeasurable.ennreal_ofReal.mul ((continuous_std_sub
      h_i).comp (continuous_const.prodMk continuous_id)).aemeasurable.ennreal_ofReal)).symm
  rw [hlhs, lintegral_lintegral_swap (((measurable_norm.pow_const k).comp measurable_fst)
    |>.aemeasurable.ennreal_ofReal.mul ((hpx_pdf.aemeasurable.ennreal_ofReal
    |>.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd).mul
    (continuous_std_sub h_i).aemeasurable.ennreal_ofReal))]
  exact lintegral_congr fun x ↦ by
    rw [show (fun z : ℂ ↦ ENNReal.ofReal (‖z‖ ^ k) * (ENNReal.ofReal (p_x x) * ENNReal.ofReal
        (complexStdNormalPDF (z - h_i * x)))) = fun z ↦ ENNReal.ofReal (p_x x) * ENNReal.ofReal
        (‖h_i * x + (z - h_i * x)‖ ^ k * complexStdNormalPDF (z - h_i * x)) from funext fun z ↦
        by rw [add_sub_cancel, ENNReal.ofReal_mul (pow_nonneg (norm_nonneg z) k)]; ring,
      lintegral_const_mul'' _ ((hn_int x).comp_sub_right _).aemeasurable.ennreal_ofReal,
      lintegral_sub_right_eq_self (fun n ↦ ENNReal.ofReal (‖h_i * x + n‖ ^ k *
        complexStdNormalPDF n)) _, ofReal_integral_eq_lintegral_ofReal (hn_int x) (ae_of_all _
        fun n ↦ mul_nonneg (pow_nonneg (norm_nonneg _) k) (complexStdNormalPDF_nonneg n))]

private lemma integrable_pow_mul_of_deconv {h_i : ℂ} (hh : h_i ≠ 0) {k : ℕ}
    {p_x p_z : ℂ → ℝ} (hpx_pdf : IsProbDensity volume p_x)
    (hdeconv : channelOutputDensity h_i complexStdNormalPDF p_x =ᵐ[volume] p_z)
    (hpz_mk : Integrable (fun z : ℂ ↦ ‖z‖ ^ k * p_z z) volume)
    (hlb : ∀ x : ℂ, ‖h_i‖ ^ k * ‖x‖ ^ k ≤ ∫ n : ℂ, ‖h_i * x + n‖ ^ k * complexStdNormalPDF n)
    (hn_int : ∀ x : ℂ, Integrable (fun n : ℂ ↦ ‖h_i * x + n‖ ^ k * complexStdNormalPDF n)
      volume) : Integrable (fun x : ℂ ↦ ‖x‖ ^ k * p_x x) volume := by
  let G : ℂ → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (‖x‖ ^ k) * ENNReal.ofReal (p_x x)
  have hqz_fin : ∫⁻ z : ℂ, ENNReal.ofReal (‖z‖ ^ k * channelOutputDensity h_i complexStdNormalPDF
      p_x z) < ∞ := (lintegral_congr_ae (ae_of_all _ fun z ↦ (Real.eNorm_of_nonneg (mul_nonneg
    (pow_nonneg (norm_nonneg z) k) (channelOutputDensity_complexStdNormalPDF_nonneg h_i hpx_pdf
    z))).symm)).trans_lt (hasFiniteIntegral_iff_eNorm.mp (hpz_mk.congr (hdeconv.mono fun z hz ↦
      by simp only [hz])).hasFiniteIntegral)
  have hlower : ENNReal.ofReal (‖h_i‖ ^ k) * ∫⁻ x, G x ≤ ∫⁻ z : ℂ, ENNReal.ofReal (‖z‖ ^ k *
      channelOutputDensity h_i complexStdNormalPDF p_x z) := by
    have hGm : AEMeasurable (fun x ↦ ENNReal.ofReal (‖x‖ ^ k) * ENNReal.ofReal (p_x x)) volume :=
      (measurable_norm.pow_const k).aemeasurable.ennreal_ofReal.mul
        hpx_pdf.aemeasurable.ennreal_ofReal
    dsimp only [G]
    rw [← lintegral_const_mul'' _ hGm, lintegral_norm_pow_mul_channelOutputDensity h_i k
      hpx_pdf hn_int]
    exact lintegral_mono fun x ↦ by
      rw [mul_comm (ENNReal.ofReal (‖x‖ ^ k)), mul_left_comm,
        ← ENNReal.ofReal_mul (pow_nonneg (norm_nonneg h_i) k)]
      exact mul_le_mul_of_nonneg_left (ENNReal.ofReal_le_ofReal (hlb x)) zero_le
  have hint_lt : ∫⁻ x, G x < ∞ := (ENNReal.mul_lt_top_iff.mp (hlower.trans_lt hqz_fin)).elim
    (fun h ↦ h.2) fun h0 ↦ h0.elim (fun h ↦ absurd h (ENNReal.ofReal_pos.mpr
      (pow_pos (norm_pos_iff.mpr hh) k)).ne') fun h ↦ h.symm ▸ ENNReal.zero_lt_top
  exact ⟨(measurable_norm.pow_const k).aemeasurable.aestronglyMeasurable.mul
    hpx_pdf.aemeasurable.aestronglyMeasurable, hasFiniteIntegral_iff_eNorm.mpr
    ((lintegral_congr_ae (hpx_pdf.ae_nonneg.mono fun x hx ↦ by dsimp only [G]; rw
      [Real.eNorm_of_nonneg (mul_nonneg (pow_nonneg (norm_nonneg x) k) hx),
      ENNReal.ofReal_mul (pow_nonneg (norm_nonneg x) k)])).trans_lt hint_lt)⟩

/-- Inverse moment deduction via Tonelli on $\mathbb{R}_{\ge 0}^\infty$ when $h_i \ne 0$. -/
theorem hasComplexMoments_of_channelOutputDensity_eq_ae {h_i : ℂ} (hh : h_i ≠ 0) {p_i d_i : ℝ}
    {p_x p_z : ℂ → ℝ} (hpx_pdf : IsProbDensity volume p_x) (hpz : HasComplexMoments p_z
      (subcarrierOutputMoment2 h_i p_i) (subcarrierOutputMoment4 h_i p_i d_i))
    (hdeconv : channelOutputDensity h_i complexStdNormalPDF p_x =ᵐ[volume] p_z) :
    HasComplexMoments p_x p_i (d_i + p_i ^ 2) := by
  rcases hpz with ⟨_, hpz_m2_int, hpz_m4_int, hpz_m2, hpz_m4⟩
  have hpx_m2_int := integrable_pow_mul_of_deconv hh hpx_pdf hdeconv hpz_m2_int (fun x ↦ by
    rw [integral_norm_add_sq_complexStdNormalPDF, norm_mul, mul_pow]; linarith) fun x ↦
      integrable_norm_add_sq_mul_std (h_i * x)
  have hpx_m4_int := integrable_pow_mul_of_deconv hh hpx_pdf hdeconv hpz_m4_int (fun x ↦ by
    rw [integral_norm_add_pow_four_complexStdNormalPDF, norm_mul, mul_pow, mul_pow]
    linarith [mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) (mul_nonneg (sq_nonneg ‖h_i‖)
      (sq_nonneg ‖x‖))]) fun x ↦ integrable_norm_add_pow_four_mul_std (h_i * x)
  obtain ⟨_, hfwd2⟩ := moment2_channelOutputDensity h_i hpx_pdf hpx_m2_int
  obtain ⟨_, hfwd4⟩ := moment4_channelOutputDensity h_i hpx_pdf hpx_m2_int hpx_m4_int
  have hcon (k : ℕ) : ∫ z : ℂ, ‖z‖ ^ k * channelOutputDensity h_i complexStdNormalPDF p_x z =
      ∫ z : ℂ, ‖z‖ ^ k * p_z z := integral_congr_ae (hdeconv.mono fun z hz ↦ by simp only [hz])
  have hm2_eq : ∫ x : ℂ, ‖x‖ ^ 2 * p_x x = p_i := mul_left_cancel₀ (pow_ne_zero 2
    (norm_ne_zero_iff.mpr hh)) <| by
    have hc := (hcon 2).trans hpz_m2; rw [hfwd2, subcarrierOutputMoment2_def] at hc; linarith
  have hm4_eq : ∫ x : ℂ, ‖x‖ ^ 4 * p_x x = d_i + p_i ^ 2 := mul_left_cancel₀ (pow_ne_zero 4
    (norm_ne_zero_iff.mpr hh)) <| by
    have hc := (hcon 4).trans hpz_m4; rw [hfwd4, hm2_eq, subcarrierOutputMoment4_def] at hc
    linarith
  exact ⟨hpx_pdf, hpx_m2_int, hpx_m4_int, hm2_eq, hm4_eq⟩

/-- **Deconvolution Tightness Theorem (eqs. (24)–(25) & (42), lines 293–296, 525–531)**:
for $h_i \ne 0$, any $p_x$ solving $p_{\rv{z}}^{\mathrm{opt}} = p_x * \mathcal{CN}(0, 1)$
satisfies the input moment constraints and $\tilde{R}_i(p_i, d_i) = \overline{R}_i(p_i, d_i)$. -/
theorem singleSubcarrierMaxOutputEntropy_eq_maxEntUpperBound_of_deconvolution
    {h_i : ℂ} (hh : h_i ≠ 0) (p_i d_i : ℝ) {p_x p_z_opt : ℂ → ℝ}
    (hpx_pdf : IsProbDensity volume p_x)
    (hpz_mem : HasComplexMoments p_z_opt (subcarrierOutputMoment2 h_i p_i)
        (subcarrierOutputMoment4 h_i p_i d_i) ∧
      Integrable (fun z : ℂ ↦ p_z_opt z * Real.log (p_z_opt z)) volume)
    (hdeconv : channelOutputDensity h_i complexStdNormalPDF p_x =ᵐ[volume] p_z_opt)
    (hopt : densityDiffEntropy volume p_z_opt = maxEntUpperBound h_i p_i d_i) :
    singleSubcarrierMaxOutputEntropy h_i p_i d_i = maxEntUpperBound h_i p_i d_i := by
  have hpx := hasComplexMoments_of_channelOutputDensity_eq_ae hh hpx_pdf hpz_mem.1 hdeconv
  have hpx_log := integrable_channelOutputDensity_complexStdNormalPDF_mul_log h_i hpx.1 hpx.2.1
  have hmem_le : ∀ y ∈ (fun q_x ↦ densityDiffEntropy volume (channelOutputDensity h_i
      complexStdNormalPDF q_x)) '' {q_x | HasComplexMoments q_x p_i (d_i + p_i ^ 2) ∧ Integrable
      (fun z ↦ channelOutputDensity h_i complexStdNormalPDF q_x z * Real.log (channelOutputDensity
      h_i complexStdNormalPDF q_x z)) volume}, y ≤ maxEntUpperBound h_i p_i d_i := by
    rintro _ ⟨q_x, ⟨hqx, hq_log⟩, rfl⟩; exact le_csSup (bddAbove_maxEntUpperBound h_i p_i d_i)
      ⟨_, ⟨hasComplexMoments_channelOutputDensity_complexStdNormalPDF h_i hqx, hq_log⟩, rfl⟩
  rw [singleSubcarrierMaxOutputEntropy_def]
  refine le_antisymm (csSup_le ⟨_, ⟨p_x, ⟨hpx, hpx_log⟩, rfl⟩⟩ hmem_le) ?_
  rw [← hopt, ← densityDiffEntropy_congr_ae hdeconv]
  exact le_csSup ⟨maxEntUpperBound h_i p_i d_i, hmem_le⟩ ⟨p_x, ⟨hpx, hpx_log⟩, rfl⟩

private lemma hasComplexMoments_congr_ae {p q : ℂ → ℝ} {M2 M4 : ℝ} (hp : HasComplexMoments p
    M2 M4) (h : p =ᵐ[volume] q) : HasComplexMoments q M2 M4 :=
  ⟨hp.1.congr_ae h, hp.2.1.congr (h.mono fun _ hx ↦ by simp only [hx]), hp.2.2.1.congr (h.mono
    fun _ hx ↦ by simp only [hx]), (integral_congr_ae (h.mono fun _ hx ↦ by rw [hx])).symm.trans
    hp.2.2.2.1, (integral_congr_ae (h.mono fun _ hx ↦ by rw [hx])).symm.trans hp.2.2.2.2⟩

/-- Witness for `singleSubcarrierMaxOutputEntropy_eq_maxEntUpperBound_of_deconvolution`:
for $h_i = 1, p_i = 1, d_i = 1$, $p_x = \mathcal{CN}(0, 1)$ gives $p_z = \mathcal{CN}(0, 2)$. -/
theorem exists_singleSubcarrier_deconvolution_witness :
    ∃ p_x p_z_opt : ℂ → ℝ, HasComplexMoments p_x 1 (1 + 1 ^ 2) ∧
      HasComplexMoments p_z_opt (subcarrierOutputMoment2 1 1) (subcarrierOutputMoment4 1 1 1) ∧
      Integrable (fun z : ℂ ↦ p_z_opt z * Real.log (p_z_opt z)) volume ∧
      channelOutputDensity 1 complexStdNormalPDF p_x =ᵐ[volume] p_z_opt ∧
      densityDiffEntropy volume p_z_opt = maxEntUpperBound 1 1 1 ∧
      singleSubcarrierMaxOutputEntropy 1 1 1 = maxEntUpperBound 1 1 1 := by
  let p_z_opt : ℂ → ℝ := fun z : ℂ ↦ (2 * Real.pi)⁻¹ * Real.exp (-(1 / 2 : ℝ) * ‖z‖ ^ 2)
  have hpx_mom : HasComplexMoments complexStdNormalPDF 1 (1 + 1 ^ 2) :=
    ⟨isProbDensity_complexStdNormalPDF, integrable_norm_sq_mul_complexStdNormalPDF,
      integrable_norm_pow_four_mul_complexStdNormalPDF, integral_norm_sq_mul_complexStdNormalPDF,
      by rw [integral_norm_pow_four_mul_complexStdNormalPDF]; norm_num⟩
  have hhalf : ∫ η in Set.Ioi (0 : ℝ), Real.exp (-2 * η) = 1 / 2 := by
    simpa only [sub_self, Real.rpow_zero, one_mul, neg_mul, Real.rpow_one, Real.Gamma_one, mul_one]
      using integral_rpow_mul_exp_neg_mul_Ioi (a := 1) (r := 2) one_pos two_pos
  have hdeconv : channelOutputDensity 1 complexStdNormalPDF complexStdNormalPDF =ᵐ[volume]
      p_z_opt := ae_of_all _ fun z ↦ by
    have hpt (x : ℂ) : complexStdNormalPDF x * complexStdNormalPDF (z - 1 * x) =
        (Real.pi⁻¹ * Real.pi⁻¹ * Real.exp (-(1 / 2 : ℝ) * ‖z‖ ^ 2)) *
          Real.exp (-2 * ‖x - (1 / 2 : ℂ) * z‖ ^ 2) := by
      rw [complexStdNormalPDF_def, complexStdNormalPDF_def, mul_mul_mul_comm, ← Real.exp_add,
        mul_assoc (Real.pi⁻¹ * Real.pi⁻¹), ← Real.exp_add]; congr 2
      simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, one_mul, Complex.sub_re,
        Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.div_ofNat_re,
        Complex.div_ofNat_im, Complex.one_re, Complex.one_im]; ring
    rw [channelOutputDensity_def, funext hpt, integral_const_mul, integral_sub_right_eq_self
        (fun u : ℂ ↦ Real.exp (-2 * ‖u‖ ^ 2)) ((1 / 2 : ℂ) * z), integral_complex_comp_norm_sq
        (fun η : ℝ ↦ Real.exp (-2 * η)), hhalf]
    dsimp only [p_z_opt]; field_simp [Real.pi_pos.ne']
  have hpz_mom := hasComplexMoments_congr_ae
    (hasComplexMoments_channelOutputDensity_complexStdNormalPDF 1 hpx_mom) hdeconv
  have hpz_log_int : Integrable (fun z : ℂ ↦ p_z_opt z * Real.log (p_z_opt z)) volume :=
    (integrable_channelOutputDensity_complexStdNormalPDF_mul_log 1 hpx_mom.1 hpx_mom.2.1).congr
      (hdeconv.mono fun z hz ↦ by simp only [hz])
  have hint_p : ∫ z : ℂ, p_z_opt z = 1 := hpz_mom.1.integral_eq_one
  have hint_m2 : ∫ z : ℂ, ‖z‖ ^ 2 * p_z_opt z = 2 := by
    rw [hpz_mom.2.2.2.1, subcarrierOutputMoment2_def, norm_one]; norm_num
  have hpz_ent : densityDiffEntropy volume p_z_opt = Real.log (2 * Real.pi) + 1 := by
    rw [densityDiffEntropy_def, show (fun z : ℂ ↦ p_z_opt z * Real.log (p_z_opt z)) = fun z ↦
        (-Real.log (2 * Real.pi)) * p_z_opt z - (1 / 2 : ℝ) * (‖z‖ ^ 2 * p_z_opt z) from
      funext fun z ↦ by dsimp only [p_z_opt]; rw [Real.log_mul (inv_pos.mpr (mul_pos two_pos
        Real.pi_pos)).ne' (Real.exp_pos _).ne', Real.log_inv, Real.log_exp]; ring,
      integral_sub (hpz_mom.1.integrable.const_mul _) (hpz_mom.2.1.const_mul _),
      show ∫ z : ℂ, (-Real.log (2 * Real.pi)) * p_z_opt z = -Real.log (2 * Real.pi) by
        rw [integral_const_mul, hint_p, mul_one],
      show ∫ z : ℂ, (1 / 2 : ℝ) * (‖z‖ ^ 2 * p_z_opt z) = 1 by
        rw [integral_const_mul, hint_m2]; norm_num]
    ring
  have hopt : densityDiffEntropy volume p_z_opt = maxEntUpperBound 1 1 1 := by
    rw [maxEntUpperBound_def]
    refine le_antisymm
      (le_csSup (bddAbove_maxEntUpperBound 1 1 1) ⟨p_z_opt, ⟨hpz_mom, hpz_log_int⟩, rfl⟩)
      (csSup_le ⟨_, ⟨p_z_opt, ⟨hpz_mom, hpz_log_int⟩, rfl⟩⟩ ?_)
    rintro _ ⟨q, ⟨⟨hq_pdf, hq_m2_int, _, hq_m2, _⟩, hq_log⟩, rfl⟩
    have hle := densityDiffEntropy_le_of_gaussian (a := 1 / 2) (c := 2 * Real.pi)
      (mul_pos two_pos Real.pi_pos) hq_pdf hpz_mom.1 hq_m2_int hq_log
    rw [hpz_ent]; rw [hq_m2, subcarrierOutputMoment2_def, norm_one] at hle; linarith
  exact ⟨complexStdNormalPDF, p_z_opt, hpx_mom, hpz_mom, hpz_log_int, hdeconv, hopt,
    singleSubcarrierMaxOutputEntropy_eq_maxEntUpperBound_of_deconvolution
      one_ne_zero 1 1 hpx_mom.1 ⟨hpz_mom, hpz_log_int⟩ hdeconv hopt⟩

end DeconvolutionTightness

end Papers.arxiv_2604_26778
