module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qiyu Yang, Shengbo Zhao, "An Omega result
   for partial sums of the Riemann zeta function", arXiv:2609.18938,
   https://arxiv.org/abs/2609.18938. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_18938.Resonator

import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform

/-!
# Gaussian Kernel, Resonance Integrals, and Dirichlet Lower Bounds

This module formalizes the Gaussian kernel $\phi(t) = e^{-t^2/2}$ and its Fourier transform
$\widehat{\phi}_\alpha(\omega) = \frac{\sqrt{2\pi}}{\alpha} e^{-\omega^2 / (2\alpha^2)}$, the
four resonance integrals $M_1, M_2, I_1, I_2$, the maximum ratio bound
$\lVert M_2 \rVert / M_1 \le \sup_{T^\theta \le t \le T} \lVert \zeta_N(\sigma + i t) \rVert$,
the symmetric truncation error bounds relating $2 M_1$ to $I_1$ and $2 \mathrm{Re}(M_2)$ to $I_2$,
and the Dirichlet series lower bounds on $I_1$ and $\mathrm{Re}(I_2) / I_1$ from Yang and Zhao
(`arXiv:2609.18938`).

## Main declarations

* `gaussianKernel`, `gaussianKernel_def`, `gaussianKernel_zero`, `gaussianKernel_pos`,
  `gaussianKernel_nonneg`, `gaussianKernel_le_one`, `gaussianKernel_neg`,
  `continuous_gaussianKernel`, `integrable_gaussianKernel_mul`, `integral_gaussianKernel_mul`:
  the Gaussian kernel $\phi(t) = e^{-t^2/2}$ and its scaled real integral.
* `gaussianFourierWeight`, `gaussianFourierWeight_def`, `gaussianFourierWeight_pos`,
  `gaussianFourierWeight_zero`, `integrable_cexp_mul_gaussianKernel`,
  `integral_cexp_mul_gaussianKernel`, `integral_div_natCast_cpow_mul_gaussianKernel`:
  the scaled Gaussian Fourier transform and logarithmic ratio integrals.
* `resonanceDenomInt`, `resonanceNumInt`, `resonanceFullDenomInt`, `resonanceFullNumInt`,
  `resonanceDenomInt_def`, `resonanceNumInt_def`, `resonanceFullDenomInt_def`,
  `resonanceFullNumInt_def`, `resonanceDenomInt_pos`, `norm_resonanceNumInt_div_le_sSup`:
  the four resonance integrals $M_1, M_2, I_1, I_2$ and the maximum ratio inequality.
* `abs_resonanceFullDenomInt_sub_two_mul_le`, `norm_resonanceFullNumInt_sub_two_mul_re_le`,
  `norm_resonanceFullNumInt_le_mul`, `resonanceFullNumInt_im_eq_zero`: truncation error
  estimates, global ratio bound, and reality $\mathrm{Im}(I_2) = 0$.
* `resonanceFullDenomInt_ge`, `resonanceFullDenomInt_pos`, `re_resonanceFullNumInt_ge_mul`,
  `re_resonanceFullNumInt_div_ge`: Dirichlet series expansion, lower bound on $I_1$, and
  positivity-based lower bound on $\mathrm{Re}(I_2) / I_1$.

## Source correspondence

* Section 3 (, `main.tex`, lines 272--340):
  `gaussianKernel`, `gaussianFourierWeight`, `integral_cexp_mul_gaussianKernel`,
  `integral_div_natCast_cpow_mul_gaussianKernel`, `resonanceDenomInt`, `resonanceNumInt`,
  `resonanceFullDenomInt`, `resonanceFullNumInt`, `resonanceDenomInt_pos`,
  `norm_resonanceNumInt_div_le_sSup`, `abs_resonanceFullDenomInt_sub_two_mul_le`,
  `norm_resonanceFullNumInt_sub_two_mul_re_le`, `norm_resonanceFullNumInt_le_mul`,
  `resonanceFullNumInt_im_eq_zero`, `resonanceFullDenomInt_ge`, `resonanceFullDenomInt_pos`,
  `re_resonanceFullNumInt_ge_mul`, `re_resonanceFullNumInt_div_ge` (`\eqref{error1}`,
  `\eqref{error2}`, `\eqref{M1I1}`, `\eqref{I1lower}`, `\eqref{I2I1lower}`).

## Formalization Notes

None.
-/

public section

open Filter Finset MeasureTheory
open scoped Topology

namespace Papers.arxiv_2609_18938

/-! ### 1. Gaussian Kernel and Fourier Integral -/

/-- The Gaussian kernel $\phi(t) = \exp(-t^2 / 2)$. -/
noncomputable def gaussianKernel (t : ℝ) : ℝ := Real.exp (-t ^ 2 / 2)
/-- Definitional unfolding of `gaussianKernel`. -/
theorem gaussianKernel_def (t : ℝ) : gaussianKernel t = Real.exp (-t ^ 2 / 2) := by rfl
/-- At $t = 0$, `gaussianKernel 0 = 1`. -/
@[simp, grind =]
theorem gaussianKernel_zero : gaussianKernel 0 = 1 := by simp [gaussianKernel]
/-- Strict positivity `0 < gaussianKernel t` for all $t \in \mathbb{R}$. -/
theorem gaussianKernel_pos (t : ℝ) : 0 < gaussianKernel t := Real.exp_pos _
/-- Nonnegativity `0 ≤ gaussianKernel t` for all $t \in \mathbb{R}$. -/
theorem gaussianKernel_nonneg (t : ℝ) : 0 ≤ gaussianKernel t := (gaussianKernel_pos t).le
/-- Upper bound `gaussianKernel t ≤ 1` for all $t \in \mathbb{R}$. -/
theorem gaussianKernel_le_one (t : ℝ) : gaussianKernel t ≤ 1 := by
  rw [gaussianKernel_def, Real.exp_le_one_iff]; nlinarith [sq_nonneg t]
/-- Evenness `gaussianKernel (-t) = gaussianKernel t` for all $t \in \mathbb{R}$. -/
@[simp, grind =]
theorem gaussianKernel_neg (t : ℝ) : gaussianKernel (-t) = gaussianKernel t := by
  simp [gaussianKernel]
/-- Continuity of `gaussianKernel` on $\mathbb{R}$. -/
theorem continuous_gaussianKernel : Continuous gaussianKernel := by
  rw [show gaussianKernel = fun t : ℝ ↦ Real.exp (-t ^ 2 / 2) from rfl]; fun_prop
/-- Integrability of $t \mapsto \phi(\alpha t)$ on $\mathbb{R}$ for $\alpha > 0$. -/
theorem integrable_gaussianKernel_mul {α : ℝ} (hα : 0 < α) :
    Integrable (fun t : ℝ ↦ gaussianKernel (α * t)) := by
  have heq : (fun t : ℝ ↦ gaussianKernel (α * t)) =
      fun t : ℝ ↦ Real.exp (-(α ^ 2 / 2) * t ^ 2) := by
    ext t; rw [gaussianKernel_def]; congr 1; ring
  rw [heq]; exact integrable_exp_neg_mul_sq (by positivity)
/-- Real Gaussian integral $\int_{\mathbb{R}} \phi(\alpha t)\,dt = \frac{\sqrt{2\pi}}{\alpha}$ for
$\alpha > 0$. -/
theorem integral_gaussianKernel_mul {α : ℝ} (hα : 0 < α) :
    ∫ t : ℝ, gaussianKernel (α * t) = Real.sqrt (2 * Real.pi) / α := by
  have heq : (fun t : ℝ ↦ gaussianKernel (α * t)) =
      fun t : ℝ ↦ Real.exp (-(α ^ 2 / 2) * t ^ 2) := by
    ext t; rw [gaussianKernel_def]; congr 1; ring
  rw [heq, integral_gaussian (α ^ 2 / 2), show Real.pi / (α ^ 2 / 2) = (2 * Real.pi) / α ^ 2 by
    field_simp, Real.sqrt_div (by positivity), Real.sqrt_sq hα.le]

/-- The Fourier transform weight
$W(\alpha, \omega) = \frac{\sqrt{2\pi}}{\alpha} \exp\bigl(-\frac{\omega^2}{2\alpha^2}\bigr)$. -/
noncomputable def gaussianFourierWeight (α ω : ℝ) : ℝ :=
  (Real.sqrt (2 * Real.pi) / α) * Real.exp (-(ω ^ 2 / (2 * α ^ 2)))
/-- Definitional unfolding of `gaussianFourierWeight`. -/
theorem gaussianFourierWeight_def (α ω : ℝ) :
    gaussianFourierWeight α ω =
      (Real.sqrt (2 * Real.pi) / α) * Real.exp (-(ω ^ 2 / (2 * α ^ 2))) := by rfl
/-- Strict positivity of `gaussianFourierWeight α ω` for $\alpha > 0$. -/
theorem gaussianFourierWeight_pos {α : ℝ} (hα : 0 < α) (ω : ℝ) :
    0 < gaussianFourierWeight α ω :=
  mul_pos (div_pos (Real.sqrt_pos.mpr (by positivity)) hα) (Real.exp_pos _)
/-- Zero-frequency evaluation `gaussianFourierWeight α 0 = √(2π) / α`. -/
@[simp, grind =]
theorem gaussianFourierWeight_zero (α : ℝ) :
    gaussianFourierWeight α 0 = Real.sqrt (2 * Real.pi) / α := by
  simp [gaussianFourierWeight]
/-- Integrability of $t \mapsto e^{i \omega t} \phi(\alpha t)$ on $\mathbb{R}$ for $\alpha > 0$.
-/
theorem integrable_cexp_mul_gaussianKernel {α : ℝ} (hα : 0 < α) (ω : ℝ) :
    Integrable (fun t : ℝ ↦
      Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) * (gaussianKernel (α * t) : ℂ)) := by
  refine (integrable_gaussianKernel_mul hα).mono' ?_ (Filter.Eventually.of_forall fun t ↦ ?_)
  · exact (Continuous.aestronglyMeasurable (by have h := continuous_gaussianKernel; fun_prop))
  · have hre : (Complex.I * (ω : ℂ) * (t : ℂ)).re = 0 := by simp
    rw [norm_mul, Complex.norm_exp, hre, Real.exp_zero, one_mul, Complex.norm_real,
      Real.norm_of_nonneg (gaussianKernel_nonneg _)]
/-- Explicit Fourier integral
$\int_{\mathbb{R}} e^{i \omega t} \phi(\alpha t)\,dt = W(\alpha, \omega)$ for $\alpha > 0$. -/
theorem integral_cexp_mul_gaussianKernel {α : ℝ} (hα : 0 < α) (ω : ℝ) :
    ∫ t : ℝ, Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) * (gaussianKernel (α * t) : ℂ) =
      (gaussianFourierWeight α ω : ℂ) := by
  set b : ℂ := ((α ^ 2 / 2 : ℝ) : ℂ)
  have hb : 0 < b.re := by dsimp [b]; positivity
  have heq : (fun t : ℝ ↦
        Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) * (gaussianKernel (α * t) : ℂ)) =
      fun t : ℝ ↦ Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) *
        Complex.exp (-b * (t : ℂ) ^ 2) := by
    ext t; rw [gaussianKernel_def, Complex.ofReal_exp]; congr 2; push_cast [b]; ring
  rw [heq, fourierIntegral_gaussian hb (ω : ℂ)]
  have h1 : (Real.pi : ℂ) / b = ((2 * Real.pi / α ^ 2 : ℝ) : ℂ) := by
    dsimp [b]; push_cast; field_simp
  have h2 : -((ω : ℂ) ^ 2) / (4 * b) = ((-(ω ^ 2 / (2 * α ^ 2)) : ℝ) : ℂ) := by
    dsimp [b]; push_cast; field_simp; ring
  have hsqrt : ((2 * Real.pi / α ^ 2 : ℝ) : ℂ) ^ (1 / 2 : ℂ) =
      ((Real.sqrt (2 * Real.pi) / α : ℝ) : ℂ) := by
    rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num,
      ← Complex.ofReal_cpow (by positivity : 0 ≤ 2 * Real.pi / α ^ 2),
      ← Real.sqrt_eq_rpow, Real.sqrt_div (by positivity), Real.sqrt_sq hα.le]
  rw [h1, hsqrt, h2, ← Complex.ofReal_exp, ← Complex.ofReal_mul, gaussianFourierWeight_def]
/-- Logarithmic ratio Fourier integral
$\int_{\mathbb{R}} (m / n)^{i t} \phi(\alpha t)\,dt = W(\alpha, \log(m / n))$ for $\alpha > 0$
and $m, n \ge 1$. -/
theorem integral_div_natCast_cpow_mul_gaussianKernel {α : ℝ} (hα : 0 < α) {m n : ℕ}
    (hm : 1 ≤ m) (hn : 1 ≤ n) :
    ∫ t : ℝ, ((m : ℂ) / (n : ℂ)) ^ (Complex.I * (t : ℂ)) * (gaussianKernel (α * t) : ℂ) =
      (gaussianFourierWeight α (Real.log ((m : ℝ) / (n : ℝ))) : ℂ) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hmn_ne : ((m : ℂ) / (n : ℂ)) ≠ 0 :=
    div_ne_zero (Nat.cast_ne_zero.mpr (by omega)) (Nat.cast_ne_zero.mpr (by omega))
  have hlog : Complex.log ((m : ℂ) / (n : ℂ)) = (Real.log ((m : ℝ) / (n : ℝ)) : ℂ) := by
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_natCast, ← Complex.ofReal_div,
      Complex.ofReal_log (div_pos hm_pos hn_pos).le]
  have heq : (fun t : ℝ ↦
        ((m : ℂ) / (n : ℂ)) ^ (Complex.I * (t : ℂ)) * (gaussianKernel (α * t) : ℂ)) =
      fun t : ℝ ↦ Complex.exp (Complex.I * (Real.log ((m : ℝ) / (n : ℝ)) : ℂ) * (t : ℂ)) *
        (gaussianKernel (α * t) : ℂ) := by
    ext t; rw [Complex.cpow_def_of_ne_zero hmn_ne, hlog]; congr 2; ring
  rw [heq, integral_cexp_mul_gaussianKernel hα]

/-! ### 2. Four Resonance Integrals and Maximum Ratio Bound -/

/-- The truncated denominator resonance integral
$M_1(\theta, T) = \int_{T^\theta}^T \lVert R_X(t) \rVert^2 \phi(t \log T / T)\,dt$. -/
noncomputable def resonanceDenomInt (θ T : ℝ) : ℝ :=
  ∫ t in (T ^ θ)..T, ‖resonator (resonatorCutoff θ T) t‖ ^ 2 * gaussianKernel (t * Real.log T / T)
/-- Definitional unfolding of `resonanceDenomInt`. -/
theorem resonanceDenomInt_def (θ T : ℝ) :
    resonanceDenomInt θ T =
      ∫ t in (T ^ θ)..T,
        ‖resonator (resonatorCutoff θ T) t‖ ^ 2 * gaussianKernel (t * Real.log T / T) := by rfl
/-- The truncated numerator resonance integral
$M_2(\theta, T, \sigma, N) =
\int_{T^\theta}^T \zeta_N(\sigma + i t) \lVert R_X(t) \rVert^2 \phi(t \log T / T)\,dt$. -/
noncomputable def resonanceNumInt (θ T σ N : ℝ) : ℂ :=
  ∫ t in (T ^ θ)..T,
    zetaPartialSum N ((σ : ℂ) + Complex.I * (t : ℂ)) *
      ((‖resonator (resonatorCutoff θ T) t‖ ^ 2 : ℝ) : ℂ) *
      (gaussianKernel (t * Real.log T / T) : ℂ)
/-- Definitional unfolding of `resonanceNumInt`. -/
theorem resonanceNumInt_def (θ T σ N : ℝ) :
    resonanceNumInt θ T σ N =
      ∫ t in (T ^ θ)..T,
        zetaPartialSum N ((σ : ℂ) + Complex.I * (t : ℂ)) *
          ((‖resonator (resonatorCutoff θ T) t‖ ^ 2 : ℝ) : ℂ) *
          (gaussianKernel (t * Real.log T / T) : ℂ) := by rfl
/-- The full-line denominator resonance integral
$I_1(\theta, T) = \int_{\mathbb{R}} \lVert R_X(t) \rVert^2 \phi(t \log T / T)\,dt$. -/
noncomputable def resonanceFullDenomInt (θ T : ℝ) : ℝ :=
  ∫ t : ℝ, ‖resonator (resonatorCutoff θ T) t‖ ^ 2 * gaussianKernel (t * Real.log T / T)
/-- Definitional unfolding of `resonanceFullDenomInt`. -/
theorem resonanceFullDenomInt_def (θ T : ℝ) :
    resonanceFullDenomInt θ T =
      ∫ t : ℝ,
        ‖resonator (resonatorCutoff θ T) t‖ ^ 2 * gaussianKernel (t * Real.log T / T) := by rfl
/-- The full-line numerator resonance integral
$I_2(\theta, T, \sigma, N) =
\int_{\mathbb{R}} \zeta_N(\sigma + i t) \lVert R_X(t) \rVert^2 \phi(t \log T / T)\,dt$. -/
noncomputable def resonanceFullNumInt (θ T σ N : ℝ) : ℂ :=
  ∫ t : ℝ,
    zetaPartialSum N ((σ : ℂ) + Complex.I * (t : ℂ)) *
      ((‖resonator (resonatorCutoff θ T) t‖ ^ 2 : ℝ) : ℂ) *
      (gaussianKernel (t * Real.log T / T) : ℂ)
/-- Definitional unfolding of `resonanceFullNumInt`. -/
theorem resonanceFullNumInt_def (θ T σ N : ℝ) :
    resonanceFullNumInt θ T σ N =
      ∫ t : ℝ,
        zetaPartialSum N ((σ : ℂ) + Complex.I * (t : ℂ)) *
          ((‖resonator (resonatorCutoff θ T) t‖ ^ 2 : ℝ) : ℂ) *
          (gaussianKernel (t * Real.log T / T) : ℂ) := by rfl

private lemma continuous_resonanceDenomIntegrand (θ T : ℝ) :
    Continuous (fun t : ℝ ↦
      ‖resonator (resonatorCutoff θ T) t‖ ^ 2 * gaussianKernel (t * Real.log T / T)) :=
  ((continuous_resonator _).norm.pow 2).mul (continuous_gaussianKernel.comp (by fun_prop))

private lemma continuous_resonanceNumIntegrand (θ T σ N : ℝ) :
    Continuous (fun t : ℝ ↦
      zetaPartialSum N ((σ : ℂ) + Complex.I * (t : ℂ)) *
        ((‖resonator (resonatorCutoff θ T) t‖ ^ 2 : ℝ) : ℂ) *
        (gaussianKernel (t * Real.log T / T) : ℂ)) := by
  have h1 := continuous_zetaPartialSum_vertical N (σ : ℂ)
  have h2 := (continuous_resonator (resonatorCutoff θ T)).norm.pow 2
  have h3 := continuous_gaussianKernel.comp
    (by fun_prop : Continuous fun t : ℝ ↦ t * Real.log T / T)
  exact (h1.mul (Complex.continuous_ofReal.comp h2)).mul (Complex.continuous_ofReal.comp h3)

private lemma norm_resonanceNumIntegrand_le {X α σ N K : ℝ} {t : ℝ}
    (hZ : ‖zetaPartialSum N ((σ : ℂ) + Complex.I * (t : ℂ))‖ ≤ K) :
    ‖zetaPartialSum N ((σ : ℂ) + Complex.I * (t : ℂ)) *
        ((‖resonator X t‖ ^ 2 : ℝ) : ℂ) * (gaussianKernel α : ℂ)‖ ≤
      K * (‖resonator X t‖ ^ 2 * gaussianKernel α) := by
  rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg (sq_nonneg _), Real.norm_of_nonneg (gaussianKernel_nonneg _), mul_assoc]
  exact mul_le_mul_of_nonneg_right hZ (mul_nonneg (sq_nonneg _) (gaussianKernel_nonneg _))

private lemma resonator_norm_le_tsum (X t : ℝ) :
    ‖resonator X t‖ ≤ ∑' n : ℕ, resonatorCoeff X n := by
  rw [resonator_def]
  refine (norm_tsum_le_tsum_norm (summable_norm_resonator_term X t)).trans ?_
  refine (summable_norm_resonator_term X t).tsum_le_tsum (fun n ↦ ?_) (summable_resonatorCoeff X)
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    have hre : (Complex.I * (t : ℂ)).re = 0 := by simp
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (resonatorCoeff_nonneg X n),
      ← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hn_pos, hre, Real.rpow_zero,
      mul_one]

private lemma integrable_resonator_sq_mul_gaussianKernel (X : ℝ) {α : ℝ} (hα : 0 < α) :
    Integrable (fun t : ℝ ↦ ‖resonator X t‖ ^ 2 * gaussianKernel (α * t)) := by
  set C : ℝ := (∑' n : ℕ, resonatorCoeff X n) ^ 2
  refine ((integrable_gaussianKernel_mul hα).const_mul C).mono' ?_
    (Filter.Eventually.of_forall fun t ↦ ?_)
  · exact (((continuous_resonator X).norm.pow 2).mul
      (continuous_gaussianKernel.comp (continuous_const.mul continuous_id))).aestronglyMeasurable
  · rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (gaussianKernel_nonneg _))]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (norm_nonneg _) (resonator_norm_le_tsum X t) 2) (gaussianKernel_nonneg _)

private lemma integrable_resonanceDenomIntegrand {θ T : ℝ} (hT : 1 < T) :
    Integrable (fun t : ℝ ↦
      ‖resonator (resonatorCutoff θ T) t‖ ^ 2 * gaussianKernel (t * Real.log T / T)) := by
  have hα : 0 < Real.log T / T := div_pos (Real.log_pos hT) (zero_lt_one.trans hT)
  simpa [mul_div_assoc, mul_comm] using
    integrable_resonator_sq_mul_gaussianKernel (resonatorCutoff θ T) hα

private lemma integrable_resonanceNumIntegrand {θ T : ℝ} (hT : 1 < T) (σ N : ℝ) :
    Integrable (fun t : ℝ ↦
      zetaPartialSum N ((σ : ℂ) + Complex.I * (t : ℂ)) *
        ((‖resonator (resonatorCutoff θ T) t‖ ^ 2 : ℝ) : ℂ) *
        (gaussianKernel (t * Real.log T / T) : ℂ)) :=
  ((integrable_resonanceDenomIntegrand (θ := θ) hT).const_mul
      (∑ n ∈ Finset.Icc 1 ⌊N⌋₊, (n : ℝ) ^ (-σ))).mono'
    (continuous_resonanceNumIntegrand θ T σ N).aestronglyMeasurable
    (Filter.Eventually.of_forall fun t ↦
      norm_resonanceNumIntegrand_le (norm_zetaPartialSum_le_sum_rpow N σ t))

/-- Strict positivity of the truncated denominator resonance integral $M_1(\theta, T) > 0$ for
$\theta < 1$ and $T > 1$. -/
theorem resonanceDenomInt_pos {θ T : ℝ} (hθ1 : θ < 1) (hT : 1 < T) :
    0 < resonanceDenomInt θ T := by
  have hlt : T ^ θ < T := by
    simpa only [Real.rpow_one] using Real.rpow_lt_rpow_of_exponent_lt hT hθ1
  exact intervalIntegral.intervalIntegral_pos_of_pos
    ((continuous_resonanceDenomIntegrand θ T).intervalIntegrable _ _)
    (fun t ↦ mul_pos (sq_pos_of_pos (norm_resonator_pos _ t)) (gaussianKernel_pos _)) hlt

/-- Maximum principle bound $\lVert M_2(\theta, T, \sigma, N) \rVert / M_1(\theta, T) \le
\sup_{T^\theta \le t \le T} \lVert \zeta_N(\sigma + i t) \rVert$ for $\theta < 1$ and $T > 1$. -/
theorem norm_resonanceNumInt_div_le_sSup {θ T : ℝ} (hθ1 : θ < 1) (hT : 1 < T) (σ N : ℝ) :
    ‖resonanceNumInt θ T σ N‖ / resonanceDenomInt θ T ≤
      sSup ((fun t : ℝ ↦ ‖zetaPartialSum N ((σ : ℂ) + Complex.I * (t : ℂ))‖) ''
        Set.Icc (T ^ θ) T) := by
  have hle : T ^ θ ≤ T := (Real.rpow_lt_rpow_of_exponent_lt hT hθ1).le.trans_eq (Real.rpow_one T)
  set S : ℝ := sSup ((fun t : ℝ ↦ ‖zetaPartialSum N ((σ : ℂ) + Complex.I * (t : ℂ))‖) ''
    Set.Icc (T ^ θ) T)
  have hbdd : BddAbove ((fun t : ℝ ↦ ‖zetaPartialSum N ((σ : ℂ) + Complex.I * (t : ℂ))‖) ''
      Set.Icc (T ^ θ) T) :=
    (isCompact_Icc.image (continuous_norm_zetaPartialSum_vertical N (σ : ℂ))).bddAbove
  have hnum_le : ‖resonanceNumInt θ T σ N‖ ≤ S * resonanceDenomInt θ T := by
    rw [resonanceNumInt_def]
    refine (intervalIntegral.norm_integral_le_integral_norm hle).trans ?_
    refine (intervalIntegral.integral_mono_on hle
      ((continuous_resonanceNumIntegrand θ T σ N).norm.intervalIntegrable _ _)
      (((continuous_resonanceDenomIntegrand θ T).const_mul S).intervalIntegrable _ _)
      fun t ht ↦
        norm_resonanceNumIntegrand_le (le_csSup hbdd (Set.mem_image_of_mem _ ht))).trans_eq
      ?_
    rw [intervalIntegral.integral_const_mul, resonanceDenomInt_def]
  exact (div_le_iff₀ (resonanceDenomInt_pos hθ1 hT)).mpr hnum_le

/-! ### 3. Symmetric Truncation Error Bounds -/

private lemma resonanceDenomInt_eq_neg_interval (θ T : ℝ) :
    ∫ t in (-T)..(-(T ^ θ)),
        ‖resonator (resonatorCutoff θ T) t‖ ^ 2 * gaussianKernel (t * Real.log T / T) =
      resonanceDenomInt θ T := by
  rw [resonanceDenomInt_def, ← intervalIntegral.integral_comp_neg]
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  rw [norm_resonator_neg, neg_mul, neg_div, gaussianKernel_neg]

private lemma intervalIntegral_conj {a b : ℝ} {f : ℝ → ℂ} :
    ∫ t in a..b, starRingEnd ℂ (f t) = starRingEnd ℂ (∫ t in a..b, f t) := by
  rcases le_total a b with hab | hab
  · simp only [intervalIntegral.integral_of_le hab, integral_conj]
  · simp only [intervalIntegral.integral_of_ge hab, map_neg, integral_conj]

private lemma resonanceNumInt_conj_eq_neg_interval (θ T σ N : ℝ) :
    ∫ t in (-T)..(-(T ^ θ)),
        zetaPartialSum N ((σ : ℂ) + Complex.I * (t : ℂ)) *
          ((‖resonator (resonatorCutoff θ T) t‖ ^ 2 : ℝ) : ℂ) *
          (gaussianKernel (t * Real.log T / T) : ℂ) =
      starRingEnd ℂ (resonanceNumInt θ T σ N) := by
  rw [resonanceNumInt_def, ← intervalIntegral_conj, ← intervalIntegral.integral_comp_neg]
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  rw [Complex.ofReal_neg, mul_neg, ← sub_eq_add_neg, zetaPartialSum_sub_mul_I,
    norm_resonator_neg, neg_mul, neg_div, gaussianKernel_neg, map_mul, map_mul,
    Complex.conj_ofReal, Complex.conj_ofReal]

private lemma integral_sub_symm_intervals {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} (hf : Integrable f) (a b : ℝ) :
    (∫ t : ℝ, f t) - ((∫ t in (-b)..(-a), f t) + (∫ t in a..b, f t)) =
      (∫ t in Set.Iic (-b), f t) + (∫ t in (-a)..a, f t) + (∫ t in Set.Ioi b, f t) := by
  have h1 : ∫ t : ℝ, f t = (∫ t in Set.Iic b, f t) + ∫ t in Set.Ioi b, f t :=
    (intervalIntegral.integral_Iic_add_Ioi hf.integrableOn hf.integrableOn).symm
  have h2 : (∫ t in Set.Iic b, f t) - (∫ t in Set.Iic (-b), f t) = ∫ t in (-b)..b, f t :=
    intervalIntegral.integral_Iic_sub_Iic hf.integrableOn hf.integrableOn
  have h3a : (∫ t in (-b)..(-a), f t) + ∫ t in (-a)..a, f t = ∫ t in (-b)..a, f t :=
    intervalIntegral.integral_add_adjacent_intervals hf.intervalIntegrable hf.intervalIntegrable
  have h3b : (∫ t in (-b)..a, f t) + ∫ t in a..b, f t = ∫ t in (-b)..b, f t :=
    intervalIntegral.integral_add_adjacent_intervals hf.intervalIntegrable hf.intervalIntegrable
  rw [h1, eq_add_of_sub_eq h2, ← h3b, ← h3a]; abel

private lemma integral_Ioi_mul_gaussianKernel {α : ℝ} (hα : 0 < α) (T : ℝ) :
    ∫ t in Set.Ioi T, t * gaussianKernel (α * t) = (1 / α ^ 2) * gaussianKernel (α * T) := by
  let F : ℝ → ℝ := fun t ↦ -(1 / α ^ 2) * gaussianKernel (α * t)
  have hderiv : ∀ t ∈ Set.Ici T, HasDerivAt F (t * gaussianKernel (α * t)) t := fun t _ ↦ by
    have hlin : HasDerivAt (fun x : ℝ ↦ α * x) α t := by
      simpa using (hasDerivAt_id t).const_mul α
    have hinner : HasDerivAt (fun x : ℝ ↦ -(α * x) ^ 2 / 2) (-(α ^ 2 * t)) t := by
      convert (hlin.pow 2).neg.div_const 2 using 1; ring
    have hexp : HasDerivAt (fun x : ℝ ↦ gaussianKernel (α * x))
        (gaussianKernel (α * t) * (-(α ^ 2 * t))) t := by
      simpa only [gaussianKernel_def] using hinner.exp
    convert hexp.const_mul (-(1 / α ^ 2)) using 1; field_simp [hα.ne']
  have hint : IntegrableOn (fun t : ℝ ↦ t * gaussianKernel (α * t)) (Set.Ioi T) := by
    have heq : (fun t : ℝ ↦ t * gaussianKernel (α * t)) =
        fun t : ℝ ↦ t * Real.exp (-(α ^ 2 / 2) * t ^ 2) := by
      ext t; rw [gaussianKernel_def]; congr 2; ring
    rw [heq]; exact (integrable_mul_exp_neg_mul_sq (by positivity)).integrableOn
  have htend : Tendsto F atTop (𝓝 0) := by
    have hsq : Tendsto (fun t : ℝ ↦ (α * t) ^ 2 / 2) atTop atTop :=
      ((tendsto_pow_atTop two_ne_zero).comp (tendsto_id.const_mul_atTop hα)).atTop_div_const
        two_pos
    have hexp : Tendsto (fun t : ℝ ↦ Real.exp (-((α * t) ^ 2 / 2))) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hsq)
    have heqF : F = fun t : ℝ ↦ -(1 / α ^ 2) * Real.exp (-((α * t) ^ 2 / 2)) := by
      ext t; simp [F, gaussianKernel_def, neg_div]
    rw [heqF, show (0 : ℝ) = -(1 / α ^ 2) * 0 by ring]; exact hexp.const_mul _
  rw [MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint htend, zero_sub]
  dsimp [F]; ring

private lemma integral_Ioi_gaussianKernel_tail_le {T : ℝ} (hT : Real.exp 12 ≤ T) :
    T * ∫ t in Set.Ioi T, gaussianKernel (t * Real.log T / T) ≤ 1 := by
  have hT_pos : 0 < T := lt_of_lt_of_le (Real.exp_pos 12) hT
  have hlogT_ge : 12 ≤ Real.log T := by
    have h := Real.log_le_log (Real.exp_pos 12) hT; rwa [Real.log_exp] at h
  have hlogT_pos : 0 < Real.log T := by linarith
  set α : ℝ := Real.log T / T
  have hα : 0 < α := div_pos hlogT_pos hT_pos
  have hint_t : IntegrableOn (fun t : ℝ ↦ t * gaussianKernel (α * t)) (Set.Ioi T) := by
    have heq : (fun t : ℝ ↦ t * gaussianKernel (α * t)) =
        fun t : ℝ ↦ t * Real.exp (-(α ^ 2 / 2) * t ^ 2) := by
      ext t; rw [gaussianKernel_def]; congr 2; ring
    rw [heq]; exact (integrable_mul_exp_neg_mul_sq (by positivity)).integrableOn
  have hle : ∫ t in Set.Ioi T, gaussianKernel (t * Real.log T / T) ≤
      (1 / T) * ∫ t in Set.Ioi T, t * gaussianKernel (α * t) := by
    rw [← MeasureTheory.integral_const_mul]
    refine MeasureTheory.setIntegral_mono_on
      ((integrable_gaussianKernel_mul hα).integrableOn.congr_fun
        (fun t _ ↦ by simp [α, mul_div_assoc, mul_comm]) measurableSet_Ioi)
      (hint_t.const_mul (1 / T)) measurableSet_Ioi fun t ht ↦ ?_
    calc gaussianKernel (t * Real.log T / T)
        = 1 * gaussianKernel (α * t) := by simp [α, mul_div_assoc, mul_comm]
      _ ≤ (1 / T * t) * gaussianKernel (α * t) :=
          mul_le_mul_of_nonneg_right
            (by rw [one_div, inv_mul_eq_div, one_le_div hT_pos]; exact le_of_lt ht)
            (gaussianKernel_nonneg _)
      _ = 1 / T * (t * gaussianKernel (α * t)) := by ring
  have hTsq : T ^ 2 = Real.exp (2 * Real.log T) := by
    rw [← Real.rpow_natCast, Real.rpow_def_of_pos hT_pos, Nat.cast_ofNat, mul_comm]
  have hcalc : T * ((1 / T) * ((1 / α ^ 2) * gaussianKernel (α * T))) =
      Real.exp (2 * Real.log T - (Real.log T) ^ 2 / 2) / (Real.log T) ^ 2 := by
    have hαT : α * T = Real.log T := by dsimp [α]; field_simp [hT_pos.ne']
    rw [hαT, gaussianKernel_def]
    calc T * ((1 / T) * ((1 / (Real.log T / T) ^ 2) * Real.exp (-(Real.log T) ^ 2 / 2)))
        = (T ^ 2 * Real.exp (-(Real.log T) ^ 2 / 2)) / (Real.log T) ^ 2 := by
          field_simp [hT_pos.ne', hlogT_pos.ne']
      _ = Real.exp (2 * Real.log T - (Real.log T) ^ 2 / 2) / (Real.log T) ^ 2 := by
          rw [hTsq, ← Real.exp_add, sub_eq_add_neg]; ring_nf
  have hexp_le : Real.exp (2 * Real.log T - (Real.log T) ^ 2 / 2) ≤ 1 := by
    rw [Real.exp_le_one_iff]; nlinarith
  calc T * ∫ t in Set.Ioi T, gaussianKernel (t * Real.log T / T)
      ≤ T * ((1 / T) * ∫ t in Set.Ioi T, t * gaussianKernel (α * t)) :=
        mul_le_mul_of_nonneg_left hle hT_pos.le
    _ = Real.exp (2 * Real.log T - (Real.log T) ^ 2 / 2) / (Real.log T) ^ 2 := by
        rw [integral_Ioi_mul_gaussianKernel hα T, hcalc]
    _ ≤ 1 / 1 := div_le_div₀ (by norm_num) hexp_le zero_lt_one (by nlinarith)
    _ = 1 := by norm_num

private lemma integral_Ioi_resonator_sq_tail_le {θ ε T : ℝ}
    (hε1 : 2 * ((1 - θ) / 4) + ε ≤ 1) (hT : Real.exp 12 ≤ T)
    (hR : ∀ t : ℝ, ‖resonator (resonatorCutoff θ T) t‖ ^ 2 ≤ T ^ (2 * ((1 - θ) / 4) + ε)) :
    ∫ t in Set.Ioi T,
        ‖resonator (resonatorCutoff θ T) t‖ ^ 2 * gaussianKernel (t * Real.log T / T) ≤ 1 := by
  have hT_ge1 : 1 ≤ T := (Real.one_le_exp (by norm_num)).trans hT
  have hT_gt1 : 1 < T := lt_of_lt_of_le (Real.one_lt_exp_iff.mpr (by norm_num)) hT
  have hα : 0 < Real.log T / T := div_pos (Real.log_pos hT_gt1) (zero_lt_one.trans hT_gt1)
  have hpow_le : T ^ (2 * ((1 - θ) / 4) + ε) ≤ T := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hT_ge1 hε1
  have hint_g : IntegrableOn (fun t : ℝ ↦ gaussianKernel (t * Real.log T / T)) (Set.Ioi T) :=
    (integrable_gaussianKernel_mul hα).integrableOn.congr_fun
      (fun t _ ↦ by simp [mul_div_assoc, mul_comm]) measurableSet_Ioi
  calc ∫ t in Set.Ioi T,
          ‖resonator (resonatorCutoff θ T) t‖ ^ 2 * gaussianKernel (t * Real.log T / T)
      ≤ ∫ t in Set.Ioi T, T * gaussianKernel (t * Real.log T / T) :=
        MeasureTheory.setIntegral_mono_on
          (integrable_resonanceDenomIntegrand hT_gt1).integrableOn (hint_g.const_mul T)
          measurableSet_Ioi fun t _ ↦
            mul_le_mul_of_nonneg_right ((hR t).trans hpow_le) (gaussianKernel_nonneg _)
    _ = T * ∫ t in Set.Ioi T, gaussianKernel (t * Real.log T / T) :=
        MeasureTheory.integral_const_mul T _
    _ ≤ 1 := integral_Ioi_gaussianKernel_tail_le hT

private lemma integral_Iic_resonator_sq_tail_le {θ ε T : ℝ}
    (hε1 : 2 * ((1 - θ) / 4) + ε ≤ 1) (hT : Real.exp 12 ≤ T)
    (hR : ∀ t : ℝ, ‖resonator (resonatorCutoff θ T) t‖ ^ 2 ≤ T ^ (2 * ((1 - θ) / 4) + ε)) :
    ∫ t in Set.Iic (-T),
        ‖resonator (resonatorCutoff θ T) t‖ ^ 2 * gaussianKernel (t * Real.log T / T) ≤ 1 := by
  let f : ℝ → ℝ := fun t ↦
    ‖resonator (resonatorCutoff θ T) t‖ ^ 2 * gaussianKernel (t * Real.log T / T)
  have hpre : (fun t : ℝ ↦ -t) ⁻¹' Set.Ici T = Set.Iic (-T) := by ext t; simp [Set.mem_Iic]
  have hneg : (fun t : ℝ ↦ f (-t)) = f := by
    ext t; dsimp [f]; rw [norm_resonator_neg, neg_mul, neg_div, gaussianKernel_neg]
  have hmp := (Measure.measurePreserving_neg (volume : Measure ℝ)).setIntegral_preimage_emb
    (Homeomorph.neg ℝ).measurableEmbedding f (Set.Ici T)
  rw [hpre, hneg, MeasureTheory.integral_Ici_eq_integral_Ioi] at hmp
  dsimp only [f] at hmp
  exact hmp.trans_le (integral_Ioi_resonator_sq_tail_le hε1 hT hR)

private lemma integral_center_resonator_sq_le {θ ε T : ℝ} (hT : Real.exp 12 ≤ T)
    (hR : ∀ t : ℝ, ‖resonator (resonatorCutoff θ T) t‖ ^ 2 ≤ T ^ (2 * ((1 - θ) / 4) + ε)) :
    ∫ t in (-(T ^ θ))..(T ^ θ),
        ‖resonator (resonatorCutoff θ T) t‖ ^ 2 * gaussianKernel (t * Real.log T / T) ≤
      2 * T ^ (θ + 2 * ((1 - θ) / 4) + ε) := by
  have hT_pos : 0 < T := lt_of_lt_of_le (Real.exp_pos 12) hT
  have hle : -(T ^ θ) ≤ T ^ θ := by have := Real.rpow_nonneg hT_pos.le θ; linarith
  calc ∫ t in (-(T ^ θ))..(T ^ θ),
          ‖resonator (resonatorCutoff θ T) t‖ ^ 2 * gaussianKernel (t * Real.log T / T)
      ≤ ∫ _t in (-(T ^ θ))..(T ^ θ), T ^ (2 * ((1 - θ) / 4) + ε) := by
        refine intervalIntegral.integral_mono_on hle
          ((continuous_resonanceDenomIntegrand θ T).intervalIntegrable _ _)
          intervalIntegrable_const fun t _ ↦ ?_
        calc ‖resonator (resonatorCutoff θ T) t‖ ^ 2 * gaussianKernel (t * Real.log T / T)
            ≤ T ^ (2 * ((1 - θ) / 4) + ε) * 1 :=
              mul_le_mul (hR t) (gaussianKernel_le_one _) (gaussianKernel_nonneg _)
                (Real.rpow_nonneg hT_pos.le _)
          _ = T ^ (2 * ((1 - θ) / 4) + ε) := mul_one _
    _ = 2 * T ^ θ * T ^ (2 * ((1 - θ) / 4) + ε) := by
        rw [intervalIntegral.integral_const, smul_eq_mul]; ring
    _ = 2 * T ^ (θ + 2 * ((1 - θ) / 4) + ε) := by
        rw [mul_assoc, ← Real.rpow_add hT_pos, add_assoc]

/-- Symmetric truncation error bound for the denominator resonance integral:
$|I_1(\theta, T) - 2 M_1(\theta, T)| \le 2 T^{\theta + 2\eta + \varepsilon} + 2$. -/
theorem abs_resonanceFullDenomInt_sub_two_mul_le {θ ε T : ℝ}
    (hε1 : 2 * ((1 - θ) / 4) + ε ≤ 1) (hT : Real.exp 12 ≤ T)
    (hR : ∀ t : ℝ, ‖resonator (resonatorCutoff θ T) t‖ ^ 2 ≤ T ^ (2 * ((1 - θ) / 4) + ε)) :
    |resonanceFullDenomInt θ T - 2 * resonanceDenomInt θ T| ≤
      2 * T ^ (θ + 2 * ((1 - θ) / 4) + ε) + 2 := by
  have hT_gt1 : 1 < T := lt_of_lt_of_le (Real.one_lt_exp_iff.mpr (by norm_num)) hT
  let f : ℝ → ℝ := fun t ↦
    ‖resonator (resonatorCutoff θ T) t‖ ^ 2 * gaussianKernel (t * Real.log T / T)
  have hsplit :=
    integral_sub_symm_intervals (integrable_resonanceDenomIntegrand (θ := θ) hT_gt1) (T ^ θ) T
  have h2M : (∫ t in (-T)..(-(T ^ θ)), f t) + (∫ t in (T ^ θ)..T, f t) =
      2 * resonanceDenomInt θ T := by
    rw [resonanceDenomInt_eq_neg_interval, ← resonanceDenomInt_def]; ring
  rw [← resonanceFullDenomInt_def, h2M] at hsplit
  have htail1 : ∫ t in Set.Iic (-T), f t ≤ 1 := integral_Iic_resonator_sq_tail_le hε1 hT hR
  have htail2 : ∫ t in Set.Ioi T, f t ≤ 1 := integral_Ioi_resonator_sq_tail_le hε1 hT hR
  have hcent : ∫ t in (-(T ^ θ))..(T ^ θ), f t ≤ 2 * T ^ (θ + 2 * ((1 - θ) / 4) + ε) :=
    integral_center_resonator_sq_le hT hR
  have hnn1 : 0 ≤ ∫ t in Set.Iic (-T), f t :=
    MeasureTheory.setIntegral_nonneg measurableSet_Iic fun t _ ↦
      mul_nonneg (sq_nonneg _) (gaussianKernel_nonneg _)
  have hnn2 : 0 ≤ ∫ t in Set.Ioi T, f t :=
    MeasureTheory.setIntegral_nonneg measurableSet_Ioi fun t _ ↦
      mul_nonneg (sq_nonneg _) (gaussianKernel_nonneg _)
  have hle_cent : -(T ^ θ) ≤ T ^ θ := by
    have := Real.rpow_nonneg (zero_lt_one.trans hT_gt1).le θ; linarith
  have hnn3 : 0 ≤ ∫ t in (-(T ^ θ))..(T ^ θ), f t :=
    intervalIntegral.integral_nonneg hle_cent fun t _ ↦
      mul_nonneg (sq_nonneg _) (gaussianKernel_nonneg _)
  rw [hsplit, abs_of_nonneg (by linarith)]; linarith

/-- Symmetric truncation error bound for the numerator resonance integral:
$\lVert I_2(\theta, T, \sigma, N) - 2 \mathrm{Re} M_2(\theta, T, \sigma, N) \rVert \le
2 K T^{\theta + 2\eta + \varepsilon} + 2 K$. -/
theorem norm_resonanceFullNumInt_sub_two_mul_re_le {θ ε T σ N K : ℝ}
    (hε1 : 2 * ((1 - θ) / 4) + ε ≤ 1) (hT : Real.exp 12 ≤ T)
    (hR : ∀ t : ℝ, ‖resonator (resonatorCutoff θ T) t‖ ^ 2 ≤ T ^ (2 * ((1 - θ) / 4) + ε))
    (hK0 : 0 ≤ K) (hZ : ∀ t : ℝ, ‖zetaPartialSum N ((σ : ℂ) + Complex.I * (t : ℂ))‖ ≤ K) :
    ‖resonanceFullNumInt θ T σ N - ((2 * (resonanceNumInt θ T σ N).re : ℝ) : ℂ)‖ ≤
      2 * K * T ^ (θ + 2 * ((1 - θ) / 4) + ε) + 2 * K := by
  have hT_gt1 : 1 < T := lt_of_lt_of_le (Real.one_lt_exp_iff.mpr (by norm_num)) hT
  let f : ℝ → ℝ := fun t ↦
    ‖resonator (resonatorCutoff θ T) t‖ ^ 2 * gaussianKernel (t * Real.log T / T)
  let g : ℝ → ℂ := fun t ↦
    zetaPartialSum N ((σ : ℂ) + Complex.I * (t : ℂ)) *
      ((‖resonator (resonatorCutoff θ T) t‖ ^ 2 : ℝ) : ℂ) *
      (gaussianKernel (t * Real.log T / T) : ℂ)
  have hf_int : Integrable f := integrable_resonanceDenomIntegrand hT_gt1
  have hg_int : Integrable g := integrable_resonanceNumIntegrand hT_gt1 σ N
  have hsplit := integral_sub_symm_intervals hg_int (T ^ θ) T
  have h2M : (∫ t in (-T)..(-(T ^ θ)), g t) + (∫ t in (T ^ θ)..T, g t) =
      ((2 * (resonanceNumInt θ T σ N).re : ℝ) : ℂ) := by
    rw [resonanceNumInt_conj_eq_neg_interval, ← resonanceNumInt_def, add_comm, Complex.add_conj]
  rw [← resonanceFullNumInt_def, h2M] at hsplit
  have htail : ∀ s : Set ℝ, MeasurableSet s → (∫ t in s, f t ≤ 1) →
      ‖∫ t in s, g t‖ ≤ K := fun s hs hle ↦ by
    calc ‖∫ t in s, g t‖ ≤ ∫ t in s, ‖g t‖ := MeasureTheory.norm_integral_le_integral_norm _
      _ ≤ ∫ t in s, K * f t :=
          MeasureTheory.setIntegral_mono_on hg_int.norm.integrableOn
            (hf_int.const_mul K).integrableOn hs fun t _ ↦ norm_resonanceNumIntegrand_le (hZ t)
      _ = K * ∫ t in s, f t := MeasureTheory.integral_const_mul K _
      _ ≤ K * 1 := mul_le_mul_of_nonneg_left hle hK0
      _ = K := mul_one K
  have htail1 :=
    htail (Set.Iic (-T)) measurableSet_Iic (integral_Iic_resonator_sq_tail_le hε1 hT hR)
  have htail2 := htail (Set.Ioi T) measurableSet_Ioi (integral_Ioi_resonator_sq_tail_le hε1 hT hR)
  have hle_cent : -(T ^ θ) ≤ T ^ θ := by
    have := Real.rpow_nonneg (zero_lt_one.trans hT_gt1).le θ; linarith
  have hcent : ‖∫ t in (-(T ^ θ))..(T ^ θ), g t‖ ≤ 2 * K * T ^ (θ + 2 * ((1 - θ) / 4) + ε) := by
    calc ‖∫ t in (-(T ^ θ))..(T ^ θ), g t‖
        ≤ ∫ t in (-(T ^ θ))..(T ^ θ), ‖g t‖ :=
          intervalIntegral.norm_integral_le_integral_norm hle_cent
      _ ≤ ∫ t in (-(T ^ θ))..(T ^ θ), K * f t :=
          intervalIntegral.integral_mono_on hle_cent (hg_int.norm.intervalIntegrable)
            ((hf_int.const_mul K).intervalIntegrable) fun t _ ↦
              norm_resonanceNumIntegrand_le (hZ t)
      _ = K * ∫ t in (-(T ^ θ))..(T ^ θ), f t := intervalIntegral.integral_const_mul K _
      _ ≤ K * (2 * T ^ (θ + 2 * ((1 - θ) / 4) + ε)) :=
          mul_le_mul_of_nonneg_left (integral_center_resonator_sq_le hT hR) hK0
      _ = 2 * K * T ^ (θ + 2 * ((1 - θ) / 4) + ε) := by ring
  have htri : ‖(∫ t in Set.Iic (-T), g t) + (∫ t in (-(T ^ θ))..(T ^ θ), g t) +
        (∫ t in Set.Ioi T, g t)‖ ≤
      ‖∫ t in Set.Iic (-T), g t‖ + ‖∫ t in (-(T ^ θ))..(T ^ θ), g t‖ +
        ‖∫ t in Set.Ioi T, g t‖ :=
    calc ‖(∫ t in Set.Iic (-T), g t) + (∫ t in (-(T ^ θ))..(T ^ θ), g t) +
            (∫ t in Set.Ioi T, g t)‖
        ≤ ‖(∫ t in Set.Iic (-T), g t) + (∫ t in (-(T ^ θ))..(T ^ θ), g t)‖ +
            ‖∫ t in Set.Ioi T, g t‖ := norm_add_le _ _
      _ ≤ ‖∫ t in Set.Iic (-T), g t‖ + ‖∫ t in (-(T ^ θ))..(T ^ θ), g t‖ +
            ‖∫ t in Set.Ioi T, g t‖ := by gcongr; exact norm_add_le _ _
  rw [hsplit]; linarith

/-- Global norm bound $\lVert I_2(\theta, T, \sigma, N) \rVert \le K \, I_1(\theta, T)$ whenever
$\lVert \zeta_N(\sigma + i t) \rVert \le K$ for all $t \in \mathbb{R}$. -/
theorem norm_resonanceFullNumInt_le_mul {θ T σ N K : ℝ} (hT : 1 < T)
    (hZ : ∀ t : ℝ, ‖zetaPartialSum N ((σ : ℂ) + Complex.I * (t : ℂ))‖ ≤ K) :
    ‖resonanceFullNumInt θ T σ N‖ ≤ K * resonanceFullDenomInt θ T := by
  have hf_int := integrable_resonanceDenomIntegrand (θ := θ) hT
  have hg_int := integrable_resonanceNumIntegrand (θ := θ) hT σ N
  rw [resonanceFullNumInt_def, resonanceFullDenomInt_def]
  calc ‖∫ t : ℝ,
          zetaPartialSum N ((σ : ℂ) + Complex.I * (t : ℂ)) *
            ((‖resonator (resonatorCutoff θ T) t‖ ^ 2 : ℝ) : ℂ) *
            (gaussianKernel (t * Real.log T / T) : ℂ)‖
      ≤ ∫ t : ℝ, ‖zetaPartialSum N ((σ : ℂ) + Complex.I * (t : ℂ)) *
          ((‖resonator (resonatorCutoff θ T) t‖ ^ 2 : ℝ) : ℂ) *
          (gaussianKernel (t * Real.log T / T) : ℂ)‖ :=
        MeasureTheory.norm_integral_le_integral_norm _
    _ ≤ ∫ t : ℝ, K * (‖resonator (resonatorCutoff θ T) t‖ ^ 2 *
          gaussianKernel (t * Real.log T / T)) :=
        MeasureTheory.integral_mono hg_int.norm (hf_int.const_mul K) fun t ↦
          norm_resonanceNumIntegrand_le (hZ t)
    _ = K * ∫ t : ℝ, ‖resonator (resonatorCutoff θ T) t‖ ^ 2 *
          gaussianKernel (t * Real.log T / T) := MeasureTheory.integral_const_mul K _

/-- Reality of the full-line numerator resonance integral:
$\mathrm{Im}\, I_2(\theta, T, \sigma, N) = 0$ for $T > 1$. -/
theorem resonanceFullNumInt_im_eq_zero {θ T σ N : ℝ} (hT : 1 < T) :
    (resonanceFullNumInt θ T σ N).im = 0 := by
  let g : ℝ → ℂ := fun t ↦
    zetaPartialSum N ((σ : ℂ) + Complex.I * (t : ℂ)) *
      ((‖resonator (resonatorCutoff θ T) t‖ ^ 2 : ℝ) : ℂ) *
      (gaussianKernel (t * Real.log T / T) : ℂ)
  have hg : Integrable g := integrable_resonanceNumIntegrand (θ := θ) hT σ N
  have hconj_int : ∫ t : ℝ, starRingEnd ℂ (g t) = starRingEnd ℂ (∫ t : ℝ, g t) := by
    have h := Complex.conjCLE.toContinuousLinearMap.integral_comp_comm hg
    change ∫ t : ℝ, starRingEnd ℂ (g t) = starRingEnd ℂ (∫ t : ℝ, g t) at h
    exact h
  have hcomp : ∫ t : ℝ, g (-t) = ∫ t : ℝ, g t :=
    (Measure.measurePreserving_neg (volume : Measure ℝ)).integral_comp
      (Homeomorph.neg ℝ).measurableEmbedding g
  have hconj : starRingEnd ℂ (resonanceFullNumInt θ T σ N) = resonanceFullNumInt θ T σ N := by
    rw [resonanceFullNumInt_def]
    change starRingEnd ℂ (∫ t : ℝ, g t) = ∫ t : ℝ, g t
    rw [← hconj_int, ← hcomp]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
    dsimp only [g]
    rw [map_mul, map_mul, Complex.conj_ofReal, Complex.conj_ofReal,
      ← zetaPartialSum_sub_mul_I, sub_eq_add_neg, ← mul_neg, ← Complex.ofReal_neg,
      norm_resonator_neg, neg_mul, neg_div, gaussianKernel_neg]
  exact Complex.conj_eq_iff_im.mp hconj

/-! ### 4. Dirichlet Series Expansion and Lower Bounds for $I_1$ and $I_2 / I_1$ -/

private lemma norm_natCast_cpow_mul_I {k : ℕ} (hk : 1 ≤ k) (t : ℝ) :
    ‖(k : ℂ) ^ (Complex.I * (t : ℂ))‖ = 1 := by
  rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos (Nat.cast_pos.mpr hk)]
  simp

private lemma norm_natCast_cpow_neg_mul_I {k : ℕ} (hk : 1 ≤ k) (t : ℝ) :
    ‖(k : ℂ) ^ (-(Complex.I * (t : ℂ)))‖ = 1 := by
  rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos (Nat.cast_pos.mpr hk)]
  simp

private lemma resonance_sq_eq_tsum (X t : ℝ) :
    ((‖resonator X t‖ ^ 2 : ℝ) : ℂ) =
      ∑' p : ℕ × ℕ, (resonatorCoeff X p.1 * resonatorCoeff X p.2 : ℂ) *
        ((p.1 : ℂ) ^ (Complex.I * (t : ℂ)) *
          starRingEnd ℂ ((p.2 : ℂ) ^ (Complex.I * (t : ℂ)))) := by
  rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, resonator_def, Complex.conj_tsum]
  have hs1 :
      Summable (fun n : ℕ ↦ ‖(resonatorCoeff X n : ℂ) * (n : ℂ) ^ (Complex.I * (t : ℂ))‖) :=
    summable_norm_resonator_term X t
  have hs2 : Summable (fun n : ℕ ↦
      ‖starRingEnd ℂ ((resonatorCoeff X n : ℂ) * (n : ℂ) ^ (Complex.I * (t : ℂ)))‖) := by
    simpa only [RCLike.norm_conj] using hs1
  rw [tsum_mul_tsum_of_summable_norm hs1 hs2]
  refine tsum_congr fun p ↦ ?_
  rw [map_mul, Complex.conj_ofReal]; ring

private lemma cpow_mul_conj_mul_neg_eq_div {m n k : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) (hk : 1 ≤ k)
    (t : ℝ) :
    (m : ℂ) ^ (Complex.I * (t : ℂ)) * starRingEnd ℂ ((n : ℂ) ^ (Complex.I * (t : ℂ))) *
        (k : ℂ) ^ (-(Complex.I * (t : ℂ))) =
      ((m : ℂ) / ((k * n : ℕ) : ℂ)) ^ (Complex.I * (t : ℂ)) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hm_ne : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hk_ne : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hdiv_pos : 0 < (m : ℝ) / ((k * n : ℕ) : ℝ) := by positivity
  have hdiv_ne : ((m : ℂ) / ((k * n : ℕ) : ℂ)) ≠ 0 :=
    div_ne_zero hm_ne (Nat.cast_ne_zero.mpr (Nat.mul_pos hk hn).ne')
  have hlog : ∀ {r : ℕ}, 1 ≤ r → Complex.log (r : ℂ) = (Real.log r : ℂ) := fun {r} hr ↦ by
    rw [← Complex.ofReal_natCast, Complex.ofReal_log (Nat.cast_pos.mpr hr).le]
  have hconj : starRingEnd ℂ ((n : ℂ) ^ (Complex.I * (t : ℂ))) =
      (n : ℂ) ^ (-(Complex.I * (t : ℂ))) := by
    rw [Complex.cpow_def_of_ne_zero hn_ne, Complex.cpow_def_of_ne_zero hn_ne, hlog hn,
      ← Complex.exp_conj, map_mul, Complex.conj_ofReal]
    simp
  have hlog_div : Complex.log ((m : ℂ) / ((k * n : ℕ) : ℂ)) =
      (Real.log m - Real.log n - Real.log k : ℂ) := by
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_natCast, ← Complex.ofReal_div,
      ← Complex.ofReal_log hdiv_pos.le, Nat.cast_mul, Real.log_div hm_pos.ne' (by positivity),
      Real.log_mul hk_pos.ne' hn_pos.ne']
    push_cast; ring
  rw [hconj, Complex.cpow_def_of_ne_zero hm_ne, Complex.cpow_def_of_ne_zero hn_ne,
    Complex.cpow_def_of_ne_zero hk_ne, Complex.cpow_def_of_ne_zero hdiv_ne,
    hlog hm, hlog hn, hlog hk, hlog_div, ← Complex.exp_add, ← Complex.exp_add]
  congr 1; push_cast; ring

private lemma summable_resonatorCoeff_prod_weight (X : ℝ) {α : ℝ} (hα : 0 < α) (k : ℕ) :
    Summable (fun p : ℕ × ℕ ↦ resonatorCoeff X p.1 * resonatorCoeff X p.2 *
      gaussianFourierWeight α (Real.log ((p.1 : ℝ) / ((k * p.2 : ℕ) : ℝ)))) := by
  have hs : Summable (fun p : ℕ × ℕ ↦
      (resonatorCoeff X p.1 * resonatorCoeff X p.2) * (Real.sqrt (2 * Real.pi) / α)) :=
    ((summable_resonatorCoeff X).mul_of_nonneg (summable_resonatorCoeff X)
      (resonatorCoeff_nonneg X) (resonatorCoeff_nonneg X)).mul_right _
  refine Summable.of_nonneg_of_le (fun p ↦ mul_nonneg (mul_nonneg
      (resonatorCoeff_nonneg X p.1) (resonatorCoeff_nonneg X p.2))
      (gaussianFourierWeight_pos hα _).le) (fun p ↦ ?_) hs
  refine mul_le_mul_of_nonneg_left ?_
    (mul_nonneg (resonatorCoeff_nonneg X p.1) (resonatorCoeff_nonneg X p.2))
  rw [gaussianFourierWeight_def]
  refine mul_le_of_le_one_right (div_nonneg (Real.sqrt_nonneg _) hα.le) ?_
  rw [Real.exp_le_one_iff]; exact neg_nonpos.mpr (by positivity)

private lemma integral_natCast_cpow_neg_mul_resonator_sq (X : ℝ) {α : ℝ} (hα : 0 < α)
    {k : ℕ} (hk : 1 ≤ k) :
    ∫ t : ℝ, (k : ℂ) ^ (-(Complex.I * (t : ℂ))) * ((‖resonator X t‖ ^ 2 : ℝ) : ℂ) *
        (gaussianKernel (α * t) : ℂ) =
      ((∑' p : ℕ × ℕ, resonatorCoeff X p.1 * resonatorCoeff X p.2 *
        gaussianFourierWeight α (Real.log ((p.1 : ℝ) / ((k * p.2 : ℕ) : ℝ))) : ℝ) : ℂ) := by
  let F : ℕ × ℕ → ℝ → ℂ := fun p t ↦
    (resonatorCoeff X p.1 * resonatorCoeff X p.2 : ℂ) *
      ((p.1 : ℂ) ^ (Complex.I * (t : ℂ)) * starRingEnd ℂ ((p.2 : ℂ) ^ (Complex.I * (t : ℂ))) *
        (k : ℂ) ^ (-(Complex.I * (t : ℂ)))) * (gaussianKernel (α * t) : ℂ)
  have heq_sum : (fun t : ℝ ↦ (k : ℂ) ^ (-(Complex.I * (t : ℂ))) *
        ((‖resonator X t‖ ^ 2 : ℝ) : ℂ) * (gaussianKernel (α * t) : ℂ)) =
      fun t : ℝ ↦ ∑' p : ℕ × ℕ, F p t := by
    ext t; rw [resonance_sq_eq_tsum, ← tsum_mul_left, ← tsum_mul_right]
    refine tsum_congr fun p ↦ ?_; dsimp [F]; ring
  have hnorm : ∀ p : ℕ × ℕ, ∀ t : ℝ,
      ‖F p t‖ = resonatorCoeff X p.1 * resonatorCoeff X p.2 * gaussianKernel (α * t) := by
    intro p t
    rcases eq_or_ne p.1 0 with hp1 | hp1; · simp [F, hp1]
    rcases eq_or_ne p.2 0 with hp2 | hp2; · simp [F, hp2]
    dsimp [F]
    simp only [norm_mul, RCLike.norm_conj,
      norm_natCast_cpow_mul_I (Nat.pos_of_ne_zero hp1) t,
      norm_natCast_cpow_mul_I (Nat.pos_of_ne_zero hp2) t, norm_natCast_cpow_neg_mul_I hk t,
      mul_one, Complex.norm_real, Real.norm_of_nonneg (resonatorCoeff_nonneg X _),
      Real.norm_of_nonneg (gaussianKernel_nonneg _)]
  have hF_cont : ∀ p : ℕ × ℕ, Continuous (F p) := fun p ↦ by
    rcases eq_or_ne p.1 0 with hp1 | hp1; · simpa [F, hp1] using continuous_const
    rcases eq_or_ne p.2 0 with hp2 | hp2; · simpa [F, hp2] using continuous_const
    have hp1_ne : (p.1 : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp1
    have hp2_ne : (p.2 : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp2
    have hk_ne : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hF_eq : F p = fun t : ℝ ↦ (resonatorCoeff X p.1 * resonatorCoeff X p.2 : ℂ) *
        (Complex.exp (Complex.log (p.1 : ℂ) * (Complex.I * (t : ℂ))) *
          starRingEnd ℂ (Complex.exp (Complex.log (p.2 : ℂ) * (Complex.I * (t : ℂ)))) *
          Complex.exp (Complex.log (k : ℂ) * (-(Complex.I * (t : ℂ))))) *
        (gaussianKernel (α * t) : ℂ) := by
      ext t; dsimp [F]
      rw [Complex.cpow_def_of_ne_zero hp1_ne, Complex.cpow_def_of_ne_zero hp2_ne,
        Complex.cpow_def_of_ne_zero hk_ne]
    rw [hF_eq]
    have hg := continuous_gaussianKernel
    have hconj : Continuous (starRingEnd ℂ) := Complex.continuous_conj
    fun_prop
  have hF_int : ∀ p : ℕ × ℕ, Integrable (F p) := fun p ↦
    ((integrable_gaussianKernel_mul hα).const_mul
      (resonatorCoeff X p.1 * resonatorCoeff X p.2)).mono'
      (hF_cont p).aestronglyMeasurable (Filter.Eventually.of_forall fun t ↦ (hnorm p t).le)
  have hF_sum : Summable (fun p : ℕ × ℕ ↦ ∫ t : ℝ, ‖F p t‖) := by
    have heq : (fun p : ℕ × ℕ ↦ ∫ t : ℝ, ‖F p t‖) = fun p : ℕ × ℕ ↦
        (resonatorCoeff X p.1 * resonatorCoeff X p.2) * (Real.sqrt (2 * Real.pi) / α) := by
      ext p; simp_rw [hnorm p, MeasureTheory.integral_const_mul, integral_gaussianKernel_mul hα]
    rw [heq]
    exact ((summable_resonatorCoeff X).mul_of_nonneg (summable_resonatorCoeff X)
      (resonatorCoeff_nonneg X) (resonatorCoeff_nonneg X)).mul_right _
  rw [heq_sum, ← MeasureTheory.integral_tsum_of_summable_integral_norm hF_int hF_sum,
    Complex.ofReal_tsum]
  refine tsum_congr fun p ↦ ?_
  rcases eq_or_ne p.1 0 with hp1 | hp1; · simp [F, hp1]
  rcases eq_or_ne p.2 0 with hp2 | hp2; · simp [F, hp2]
  have hterm : F p = fun t : ℝ ↦ ((resonatorCoeff X p.1 * resonatorCoeff X p.2 : ℝ) : ℂ) *
      (((p.1 : ℂ) / ((k * p.2 : ℕ) : ℂ)) ^ (Complex.I * (t : ℂ)) *
        (gaussianKernel (α * t) : ℂ)) := by
    ext t; dsimp [F]
    rw [cpow_mul_conj_mul_neg_eq_div (Nat.pos_of_ne_zero hp1) (Nat.pos_of_ne_zero hp2) hk t]
    push_cast; ring
  rw [hterm, MeasureTheory.integral_const_mul,
    integral_div_natCast_cpow_mul_gaussianKernel hα (Nat.pos_of_ne_zero hp1)
      (Nat.mul_pos hk (Nat.pos_of_ne_zero hp2)),
    ← Complex.ofReal_mul]

private lemma resonanceFullDenomInt_eq_tsum {θ T : ℝ} (hT : 1 < T) :
    resonanceFullDenomInt θ T =
      ∑' p : ℕ × ℕ, resonatorCoeff (resonatorCutoff θ T) p.1 *
        resonatorCoeff (resonatorCutoff θ T) p.2 *
        gaussianFourierWeight (Real.log T / T) (Real.log ((p.1 : ℝ) / ((1 * p.2 : ℕ) : ℝ))) := by
  have hα : 0 < Real.log T / T := div_pos (Real.log_pos hT) (zero_lt_one.trans hT)
  rw [← Complex.ofReal_inj,
    ← integral_natCast_cpow_neg_mul_resonator_sq (resonatorCutoff θ T) hα (by decide : 1 ≤ 1),
    resonanceFullDenomInt_def, ← integral_complex_ofReal]
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
  simp [mul_div_assoc, mul_comm]

/-- Dirichlet series lower bound $I_1(\theta, T) \ge \sqrt{2\pi} \, T / \log T$ for $T > 1$. -/
theorem resonanceFullDenomInt_ge (θ : ℝ) {T : ℝ} (hT : 1 < T) :
    Real.sqrt (2 * Real.pi) * (T / Real.log T) ≤ resonanceFullDenomInt θ T := by
  have hα : 0 < Real.log T / T := div_pos (Real.log_pos hT) (zero_lt_one.trans hT)
  set X : ℝ := resonatorCutoff θ T
  have hle := (summable_resonatorCoeff_prod_weight X hα 1).le_tsum (1, 1) fun p _ ↦
    mul_nonneg (mul_nonneg (resonatorCoeff_nonneg X p.1) (resonatorCoeff_nonneg X p.2))
      (gaussianFourierWeight_pos hα _).le
  rw [← resonanceFullDenomInt_eq_tsum hT] at hle
  dsimp only at hle
  simp only [Nat.cast_one] at hle
  have h11 : resonatorCoeff X 1 * resonatorCoeff X 1 *
        gaussianFourierWeight (Real.log T / T) (Real.log ((1 : ℝ) / ((1 * 1 : ℕ) : ℝ))) =
      Real.sqrt (2 * Real.pi) * (T / Real.log T) := by
    simp only [resonatorCoeff_one, one_mul, Nat.cast_one, div_one, Real.log_one,
      gaussianFourierWeight_zero]
    rw [div_div_eq_mul_div, mul_div_assoc']
  exact h11.symm.trans_le hle

/-- Strict positivity $I_1(\theta, T) > 0$ for $T > 1$. -/
theorem resonanceFullDenomInt_pos (θ : ℝ) {T : ℝ} (hT : 1 < T) : 0 < resonanceFullDenomInt θ T :=
  lt_of_lt_of_le (mul_pos (Real.sqrt_pos.mpr (by positivity))
    (div_pos (zero_lt_one.trans hT) (Real.log_pos hT))) (resonanceFullDenomInt_ge θ hT)

/-- Lower bound $\bigl(\sum_{1 \le k \le N} r_X(k) k^{-\sigma}\bigr) I_1(\theta, T) \le
\mathrm{Re} I_2(\theta, T, \sigma, N)$ for $T > 1$. -/
theorem re_resonanceFullNumInt_ge_mul (θ : ℝ) {T : ℝ} (hT : 1 < T) (σ N : ℝ) :
    (∑ k ∈ Finset.Icc 1 ⌊N⌋₊, resonatorCoeff (resonatorCutoff θ T) k * (k : ℝ) ^ (-σ)) *
        resonanceFullDenomInt θ T ≤
      (resonanceFullNumInt θ T σ N).re := by
  have hα : 0 < Real.log T / T := div_pos (Real.log_pos hT) (zero_lt_one.trans hT)
  set α : ℝ := Real.log T / T
  set X : ℝ := resonatorCutoff θ T
  have hI2_expand : resonanceFullNumInt θ T σ N =
      ∑ k ∈ Finset.Icc 1 ⌊N⌋₊, (((k : ℝ) ^ (-σ) : ℝ) : ℂ) *
        ∫ t : ℝ, (k : ℂ) ^ (-(Complex.I * (t : ℂ))) * ((‖resonator X t‖ ^ 2 : ℝ) : ℂ) *
          (gaussianKernel (α * t) : ℂ) := by
    rw [resonanceFullNumInt_def]
    have hfn : (fun t : ℝ ↦ zetaPartialSum N ((σ : ℂ) + Complex.I * (t : ℂ)) *
          ((‖resonator X t‖ ^ 2 : ℝ) : ℂ) * (gaussianKernel (t * Real.log T / T) : ℂ)) =
        fun t : ℝ ↦ ∑ k ∈ Finset.Icc 1 ⌊N⌋₊, (((k : ℝ) ^ (-σ) : ℝ) : ℂ) *
          ((k : ℂ) ^ (-(Complex.I * (t : ℂ))) * ((‖resonator X t‖ ^ 2 : ℝ) : ℂ) *
            (gaussianKernel (α * t) : ℂ)) := by
      ext t; rw [zetaPartialSum_def, Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
      have hk_ne : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hpow : 1 / (k : ℂ) ^ ((σ : ℂ) + Complex.I * (t : ℂ)) =
          (((k : ℝ) ^ (-σ) : ℝ) : ℂ) * (k : ℂ) ^ (-(Complex.I * (t : ℂ))) := by
        rw [one_div, ← Complex.cpow_neg, neg_add, Complex.cpow_add _ _ hk_ne,
          ← Complex.ofReal_natCast, ← Complex.ofReal_neg,
          Complex.ofReal_cpow (Nat.cast_pos.mpr hk1).le]
      rw [hpow, show t * Real.log T / T = α * t by dsimp [α]; ring]; ring
    have hint_k : ∀ k ∈ Finset.Icc 1 ⌊N⌋₊, Integrable (fun t : ℝ ↦
        (((k : ℝ) ^ (-σ) : ℝ) : ℂ) * ((k : ℂ) ^ (-(Complex.I * (t : ℂ))) *
          ((‖resonator X t‖ ^ 2 : ℝ) : ℂ) * (gaussianKernel (α * t) : ℂ))) := fun k hk ↦ by
      have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
      have hk_ne : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      refine ((integrable_resonator_sq_mul_gaussianKernel X hα).const_mul
        ((k : ℝ) ^ (-σ))).mono' ?_ (Filter.Eventually.of_forall fun t ↦ ?_)
      · have hcont_k : Continuous (fun t : ℝ ↦ (k : ℂ) ^ (-(Complex.I * (t : ℂ)))) := by
          have heq : (fun t : ℝ ↦ (k : ℂ) ^ (-(Complex.I * (t : ℂ)))) =
              fun t : ℝ ↦ Complex.exp (Complex.log (k : ℂ) * (-(Complex.I * (t : ℂ)))) := by
            ext t; exact Complex.cpow_def_of_ne_zero hk_ne _
          rw [heq]; fun_prop
        have hg := continuous_gaussianKernel
        have hr := continuous_resonator X
        fun_prop
      · rw [norm_mul, norm_mul, norm_mul, norm_natCast_cpow_neg_mul_I hk1 t, one_mul,
          Complex.norm_real, Complex.norm_real, Complex.norm_real,
          Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg k) _),
          Real.norm_of_nonneg (sq_nonneg _), Real.norm_of_nonneg (gaussianKernel_nonneg _)]
    rw [hfn, MeasureTheory.integral_finsetSum _ hint_k]
    exact Finset.sum_congr rfl fun k _ ↦ MeasureTheory.integral_const_mul _ _
  have hre : (resonanceFullNumInt θ T σ N).re =
      ∑ k ∈ Finset.Icc 1 ⌊N⌋₊, (k : ℝ) ^ (-σ) *
        (∑' p : ℕ × ℕ, resonatorCoeff X p.1 * resonatorCoeff X p.2 *
          gaussianFourierWeight α (Real.log ((p.1 : ℝ) / ((k * p.2 : ℕ) : ℝ)))) := by
    rw [hI2_expand, Complex.re_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [integral_natCast_cpow_neg_mul_resonator_sq X hα (Finset.mem_Icc.mp hk).1,
      ← Complex.ofReal_mul, Complex.ofReal_re]
  rw [hre, Finset.sum_mul]
  refine Finset.sum_le_sum fun k hk ↦ ?_
  have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk1
  have hinj : Function.Injective (fun q : ℕ × ℕ ↦ (k * q.1, q.2)) := fun q₁ q₂ heq ↦
    let hq := Prod.ext_iff.mp heq
    Prod.ext (Nat.mul_left_cancel hk1 hq.1) hq.2
  have hsub : resonatorCoeff X k * resonanceFullDenomInt θ T ≤
      ∑' p : ℕ × ℕ, resonatorCoeff X p.1 * resonatorCoeff X p.2 *
        gaussianFourierWeight α (Real.log ((p.1 : ℝ) / ((k * p.2 : ℕ) : ℝ))) := by
    rw [resonanceFullDenomInt_eq_tsum hT, ← tsum_mul_left]
    refine (summable_resonatorCoeff_prod_weight X hα 1 |>.mul_left
      (resonatorCoeff X k)).tsum_le_tsum_of_inj
      (fun q : ℕ × ℕ ↦ (k * q.1, q.2)) hinj
      (fun p _ ↦
        mul_nonneg (mul_nonneg (resonatorCoeff_nonneg X p.1) (resonatorCoeff_nonneg X p.2))
          (gaussianFourierWeight_pos hα _).le)
      (fun q ↦ le_of_eq ?_)
      (summable_resonatorCoeff_prod_weight X hα k)
    rcases eq_or_ne q.1 0 with hq1 | hq1; · simp [hq1]
    rcases eq_or_ne q.2 0 with hq2 | hq2; · simp [hq2]
    have hdiv : ((k * q.1 : ℕ) : ℝ) / ((k * q.2 : ℕ) : ℝ) = (q.1 : ℝ) / ((1 * q.2 : ℕ) : ℝ) := by
      push_cast; field_simp [hk_pos.ne']
    rw [resonatorCoeff_mul, hdiv]; ring
  calc resonatorCoeff X k * (k : ℝ) ^ (-σ) * resonanceFullDenomInt θ T
      = (k : ℝ) ^ (-σ) * (resonatorCoeff X k * resonanceFullDenomInt θ T) := by ring
    _ ≤ (k : ℝ) ^ (-σ) *
          (∑' p : ℕ × ℕ, resonatorCoeff X p.1 * resonatorCoeff X p.2 *
            gaussianFourierWeight α (Real.log ((p.1 : ℝ) / ((k * p.2 : ℕ) : ℝ)))) :=
        mul_le_mul_of_nonneg_left hsub (Real.rpow_nonneg hk_pos.le _)

/-- Ratio lower bound $\sum_{1 \le k \le N} r_X(k) k^{-\sigma} \le
\mathrm{Re}(I_2(\theta, T, \sigma, N)) / I_1(\theta, T)$ for $T > 1$. -/
theorem re_resonanceFullNumInt_div_ge (θ : ℝ) {T : ℝ} (hT : 1 < T) (σ N : ℝ) :
    ∑ k ∈ Finset.Icc 1 ⌊N⌋₊, resonatorCoeff (resonatorCutoff θ T) k * (k : ℝ) ^ (-σ) ≤
      (resonanceFullNumInt θ T σ N).re / resonanceFullDenomInt θ T :=
  (le_div_iff₀ (resonanceFullDenomInt_pos θ hT)).mpr
    (re_resonanceFullNumInt_ge_mul θ hT σ N)

end Papers.arxiv_2609_18938
