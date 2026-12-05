module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Naomichi Hatano, Gonzalo Ordonez,
   "Non-Hermitian Quantum Mechanics of Open Quantum Systems: Revisiting The One-Body Problem",
   arXiv:2602.14105 (v1), https://arxiv.org/abs/2602.14105v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.RadonTransform.BesselZero
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Papers.arxiv_2602_14105.ContourDynamicsAndBessel
public import Papers.arxiv_2602_14105.QuadraticCompleteness

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Bessel Representation of Resonant Mode Dynamics (`arXiv:2602.14105`)

Formalization of `RMP-Hatano-Ordonez.tex` Sec. 4.2 (`eq1200`, `L2357`--`L2367`) and App. E.3
(`L3176`--`L3253`, `eqE260`--`eqE270`): the smooth kernel `besselJ1Div x = J₁(x) / x`, the
Fubini/Laplace reduction of `chiMode`, the half-line Bessel Laplace identity, the repaired
`eq1200` scalar amplitude `chiMode_eq_bessel`, and errata disproofs (`L3180`, `L3195`,
`L3219`, `L3237`, `L3243`, `L3249`, and `eq1200` projector/prefactor).
-/

public section

namespace Papers.arxiv_2602_14105

open scoped Matrix

noncomputable section

/-! ### 1. Smooth Bessel Kernel `besselJ1Div` & Brillouin-Zone Integrals (`L3213`–`3223`) -/

/-- Smooth removable-singularity kernel `J₁(x) / x`, extended by `1 / 2` at `x = 0`. -/
def besselJ1Div (x : ℝ) : ℝ := if x = 0 then 1 / 2 else Real.besselJ 1 x / x
theorem besselJ1Div_def :
    besselJ1Div = fun x : ℝ ↦ if x = 0 then 1 / 2 else Real.besselJ 1 x / x := by rfl
@[simp, grind =] theorem besselJ1Div_zero : besselJ1Div 0 = 1 / 2 := by simp [besselJ1Div_def]
@[simp, grind =] theorem besselJ1Div_of_ne_zero {x : ℝ} (hx : x ≠ 0) :
    besselJ1Div x = Real.besselJ 1 x / x := by simp [besselJ1Div_def, hx]
theorem besselJ1Div_neg (x : ℝ) : besselJ1Div (-x) = besselJ1Div x := by
  by_cases hx : x = 0; · subst hx; simp
  · rw [besselJ1Div_of_ne_zero (neg_ne_zero.mpr hx), besselJ1Div_of_ne_zero hx,
      Real.odd_besselJ_one, neg_div_neg_eq]
private lemma norm_exp_I_mul_ofReal (x : ℝ) : ‖Complex.exp (Complex.I * (x : ℂ))‖ = 1 := by
  rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
private lemma integral_odd_eq_zero {a : ℝ} {f : ℝ → ℂ} (hodd : ∀ x, f (-x) = -f x) :
    ∫ x in (-a)..a, f x = 0 := by
  have h1 : (∫ x in (-a)..a, f x) = ∫ x in (-a)..a, f (-x) := by
    rw [intervalIntegral.integral_comp_neg f, neg_neg]
  have h2 : (∫ x in (-a)..a, f (-x)) = -∫ x in (-a)..a, f x := by
    rw [← intervalIntegral.integral_neg]; exact intervalIntegral.integral_congr fun x _ ↦ hodd x
  exact (mul_eq_zero.mp (by linear_combination h1.trans h2 : (2 : ℂ) * _ = 0)).resolve_left
    two_ne_zero
private lemma integral_sin_sq_neg_pi_pi :
    ∫ θ in (-Real.pi)..Real.pi, Real.sin θ ^ 2 = Real.pi := by
  simpa [sq] using integral_sin_mul_sin_neg_pi_pi 0 0

/-- Angular Bessel identity (`L3213`--`3223`):
`z ∫_{-π}^{π} sin² θ exp(i z cos θ) dθ = 2 π J₁(z)`. -/
theorem integral_sin_sq_mul_cexp_cos (z : ℝ) :
    (z : ℂ) * ∫ θ in (-Real.pi)..Real.pi,
        (Real.sin θ : ℂ) ^ 2 * Complex.exp (Complex.I * (z : ℂ) * Real.cos θ) =
      2 * Real.pi * (Real.besselJ 1 z : ℂ) := by
  let v : ℝ → ℂ := fun θ ↦ Complex.exp (Complex.I * (z : ℂ) * Real.cos θ)
  let v' : ℝ → ℂ := fun θ ↦ -Complex.I * (z : ℂ) * (Real.sin θ : ℂ) * v θ
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (fun θ _ ↦ (Real.hasDerivAt_sin θ).ofReal_comp)
    (fun θ _ ↦ (((Real.hasDerivAt_cos θ).ofReal_comp).const_mul (Complex.I *
      (z : ℂ))).cexp.congr_deriv (by dsimp [v', v]; simp only [Complex.ofReal_neg]; ring))
    (Continuous.intervalIntegrable (by fun_prop) (-Real.pi) Real.pi)
    (Continuous.intervalIntegrable (u := v') (by dsimp [v', v]; fun_prop) (-Real.pi) Real.pi)
  rw [show (Real.sin Real.pi : ℂ) * v Real.pi - (Real.sin (-Real.pi) : ℂ) * v (-Real.pi) = 0
      by simp, zero_sub, show (∫ θ in (-Real.pi)..Real.pi, (Real.sin θ : ℂ) * v' θ) =
      (-Complex.I * (z : ℂ)) * ∫ θ in (-Real.pi)..Real.pi, (Real.sin θ : ℂ) ^ 2 * v θ by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun θ _ ↦ by dsimp [v', v]; ring] at hibp
  have hodd : ∫ θ in (-Real.pi)..Real.pi, (Real.sin θ : ℂ) * v θ = 0 :=
    integral_odd_eq_zero fun θ ↦ by dsimp [v]; simp [Real.sin_neg, Real.cos_neg]
  have hja := Real.integral_jacobiAnger_neg_pi_to_pi 1 z
  rw [show (∫ θ in (-Real.pi)..Real.pi, Complex.exp (Complex.I * ((1 : ℕ) : ℂ) * θ) * v θ) =
      (∫ θ in (-Real.pi)..Real.pi, (Real.cos θ : ℂ) * v θ) + Complex.I *
        ∫ θ in (-Real.pi)..Real.pi, (Real.sin θ : ℂ) * v θ by
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add
        (Continuous.intervalIntegrable (by dsimp [v]; fun_prop) _ _)
        (Continuous.intervalIntegrable (by dsimp [v]; fun_prop) _ _)]
      refine intervalIntegral.integral_congr fun θ _ ↦ ?_; rw [Nat.cast_one, mul_one,
        mul_comm Complex.I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
      ring, hodd, mul_zero, add_zero] at hja
  have hm := congrArg (Complex.I * ·) hibp
  rw [show ∫ θ in (-Real.pi)..Real.pi, (Real.cos θ : ℂ) * v θ = 2 * Real.pi * Complex.I *
      (Real.besselJ 1 z : ℂ) by simpa [pow_one] using hja, ← mul_assoc, ← mul_assoc, mul_neg,
    Complex.I_mul_I, neg_neg, one_mul] at hm
  rw [hm]; linear_combination -Complex.I_sq * (2 * (Real.pi : ℂ) * (Real.besselJ 1 z : ℂ))

/-- Smooth integral representation of `besselJ1Div` for all `z : ℝ`. -/
theorem integral_sin_sq_mul_cexp_cos_eq_besselJ1Div (z : ℝ) :
    ∫ θ in (-Real.pi)..Real.pi,
        (Real.sin θ : ℂ) ^ 2 * Complex.exp (Complex.I * (z : ℂ) * Real.cos θ) =
      2 * Real.pi * (besselJ1Div z : ℂ) := by
  by_cases hz : z = 0
  · subst hz; rw [show (∫ θ in (-Real.pi)..Real.pi, (Real.sin θ : ℂ) ^ 2 * Complex.exp
        (Complex.I * ((0 : ℝ) : ℂ) * Real.cos θ)) = ((∫ θ in (-Real.pi)..Real.pi,
        Real.sin θ ^ 2 : ℝ) : ℂ) by rw [← intervalIntegral.integral_ofReal]; exact
        intervalIntegral.integral_congr fun θ _ ↦ by simp, integral_sin_sq_neg_pi_pi,
      besselJ1Div_zero]; push_cast; ring
  · have hzC : (z : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hz
    apply mul_left_cancel₀ hzC
    rw [integral_sin_sq_mul_cexp_cos z, besselJ1Div_of_ne_zero hz]; push_cast; field_simp [hzC]

/-- Continuity of `besselJ1Div` across `ℝ`, including the removable singularity at `0`. -/
theorem continuous_besselJ1Div : Continuous besselJ1Div := by
  rw [show besselJ1Div = fun z : ℝ ↦ ((2 * (Real.pi : ℂ))⁻¹ * ∫ θ in (-Real.pi)..Real.pi,
        (Real.sin θ : ℂ) ^ 2 * Complex.exp (Complex.I * (z : ℂ) * Real.cos θ)).re by
      ext z; rw [integral_sin_sq_mul_cexp_cos_eq_besselJ1Div z, ← mul_assoc, inv_mul_cancel₀
        (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)), one_mul,
        Complex.ofReal_re]]
  exact Complex.continuous_re.comp (continuous_const.mul
    (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (by fun_prop) (-Real.pi) Real.pi))

/-- Uniform contraction bound `|besselJ1Div z| ≤ 1 / 2` for all `z : ℝ`. -/
theorem abs_besselJ1Div_le_half (z : ℝ) : |besselJ1Div z| ≤ 1 / 2 := by
  have hn := intervalIntegral.norm_integral_le_integral_norm (a := -Real.pi) (b := Real.pi)
    (μ := MeasureTheory.volume) (f := fun θ : ℝ ↦ (Real.sin θ : ℂ) ^ 2 *
      Complex.exp (Complex.I * (z : ℂ) * Real.cos θ)) (by linarith [Real.pi_pos])
  rw [integral_sin_sq_mul_cexp_cos_eq_besselJ1Div z, norm_mul, norm_mul, Complex.norm_ofNat,
    Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_real, Real.norm_eq_abs,
    show (∫ θ in (-Real.pi)..Real.pi, ‖(Real.sin θ : ℂ) ^ 2 * Complex.exp (Complex.I *
      (z : ℂ) * Real.cos θ)‖) = ∫ θ in (-Real.pi)..Real.pi, Real.sin θ ^ 2 from
      intervalIntegral.integral_congr fun θ _ ↦ by rw [norm_mul, show Complex.I * (z : ℂ) *
        (Real.cos θ : ℂ) = Complex.I * ((z * Real.cos θ : ℝ) : ℂ) by push_cast; ring,
        norm_exp_I_mul_ofReal, mul_one, norm_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs],
    integral_sin_sq_neg_pi_pi] at hn
  nlinarith [Real.pi_pos]

/-- Brillouin-zone `sin²(ka) exp(i (τ - t) E(k) / ℏ)` integral (`L3222`). -/
theorem brillouinZone_sin_sq_exp_integral (tb : TightBindingImpurity) (t τ ℏ : ℝ)
    (hℏ : ℏ ≠ 0) :
    (∫ k in (-Real.pi / tb.a)..(Real.pi / tb.a), (Real.sin (k * tb.a) : ℂ) ^ 2 *
        Complex.exp (Complex.I * ((τ - t : ℝ) : ℂ) * tb.dispersion k / (ℏ : ℂ))) =
      ((2 * Real.pi / tb.a : ℝ) : ℂ) * (besselJ1Div (2 * tb.W * (t - τ) / ℏ) : ℂ) := by
  let g : ℝ → ℂ := fun θ ↦ (Real.sin θ : ℂ) ^ 2 *
    Complex.exp (Complex.I * ((2 * tb.W * (t - τ) / ℏ : ℝ) : ℂ) * Real.cos θ)
  have hc : (∫ k in (-Real.pi / tb.a)..(Real.pi / tb.a), (Real.sin (k * tb.a) : ℂ) ^ 2 *
        Complex.exp (Complex.I * ((τ - t : ℝ) : ℂ) * tb.dispersion k / (ℏ : ℂ))) =
      ∫ k in (-Real.pi / tb.a)..(Real.pi / tb.a), g (k * tb.a) :=
    intervalIntegral.integral_congr fun k _ ↦ by
      dsimp [g]; rw [TightBindingImpurity.dispersion_apply,
        ← Complex.ofReal_mul, Complex.ofReal_cos]; congr 2; push_cast; field_simp [hℏ]; ring
  have hs := intervalIntegral.integral_comp_mul_right g tb.ha.ne'
    (a := -Real.pi / tb.a) (b := Real.pi / tb.a)
  rw [div_mul_cancel₀ _ tb.ha.ne', div_mul_cancel₀ _ tb.ha.ne'] at hs
  rw [hc, hs, integral_sin_sq_mul_cexp_cos_eq_besselJ1Div, Complex.real_smul]; push_cast
  field_simp [tb.ha.ne']

/-- Non-degenerate form of `brillouinZone_sin_sq_exp_integral` when `t ≠ τ` (`L3222`). -/
theorem brillouinZone_sin_sq_exp_integral_of_ne (tb : TightBindingImpurity) {t τ ℏ : ℝ}
    (ht : t ≠ τ) (hℏ : ℏ ≠ 0) :
    (∫ k in (-Real.pi / tb.a)..(Real.pi / tb.a), (Real.sin (k * tb.a) : ℂ) ^ 2 *
        Complex.exp (Complex.I * ((τ - t : ℝ) : ℂ) * tb.dispersion k / (ℏ : ℂ))) =
      ((Real.pi * ℏ / (tb.W * tb.a) : ℝ) : ℂ) *
        ((Real.besselJ 1 (2 * tb.W * (t - τ) / ℏ) / (t - τ) : ℝ) : ℂ) := by
  have hz : 2 * tb.W * (t - τ) / ℏ ≠ 0 :=
    div_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero tb.hW.ne') (sub_ne_zero.mpr ht)) hℏ
  rw [brillouinZone_sin_sq_exp_integral tb t τ ℏ hℏ, besselJ1Div_of_ne_zero hz]; push_cast
  field_simp [Complex.ofReal_ne_zero.mpr tb.hW.ne', Complex.ofReal_ne_zero.mpr tb.ha.ne',
    Complex.ofReal_ne_zero.mpr hℏ, Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr ht)]

/-! ### 2. Laplace Representation `eqE260`–`eqE270` (`L3184`–`3237`) -/

/-- Exact denominator factorization (`L3188`--`3193`):
`E(k) - E_n = W (e^{-i k a} - λ_n⁻¹) (e^{i k a} λ_n - 1)`. -/
theorem dispersion_sub_energyOfLambda_factor (tb : TightBindingImpurity) (k : ℝ) {lam_n : ℂ}
    (hlamn : lam_n ≠ 0) :
    tb.dispersion k - tb.energyOfLambda lam_n =
      (tb.W : ℂ) * (Complex.exp (-Complex.I * (k : ℂ) * (tb.a : ℂ)) - lam_n⁻¹) *
        (Complex.exp (Complex.I * (k : ℂ) * (tb.a : ℂ)) * lam_n - 1) := by
  let e : ℂ := Complex.exp (Complex.I * (k : ℂ) * (tb.a : ℂ))
  rw [TightBindingImpurity.dispersion_apply, Complex.cos,
    show Complex.exp ((k : ℂ) * (tb.a : ℂ) * Complex.I) = e by congr 1; ring,
    show Complex.exp (-((k : ℂ) * (tb.a : ℂ)) * Complex.I) = e⁻¹ by
      rw [← Complex.exp_neg]; congr 1; ring,
    show Complex.exp (-Complex.I * (k : ℂ) * (tb.a : ℂ)) = e⁻¹ by
      rw [← Complex.exp_neg]; congr 1; ring, TightBindingImpurity.energyOfLambda_apply]
  linear_combination (tb.W : ℂ) * e * (inv_mul_cancel₀ hlamn) -
    (tb.W : ℂ) * lam_n * (mul_inv_cancel₀ (Complex.exp_ne_zero _))

/-- Exact integrand rewrite (`L3192`):
`sin(ka) / (e^{-ika} - λ_n⁻¹) = W (e^{ika} λ_n - 1) sin(ka) / (E(k) - E_n)`. -/
theorem sin_div_exp_sub_inv_eq (tb : TightBindingImpurity) (k : ℝ) {lam_n : ℂ}
    (hlamn : lam_n ≠ 0) (hne : tb.dispersion k - tb.energyOfLambda lam_n ≠ 0) :
    Complex.sin ((k : ℂ) * (tb.a : ℂ)) /
        (Complex.exp (-Complex.I * (k : ℂ) * (tb.a : ℂ)) - lam_n⁻¹) =
      (tb.W : ℂ) * (Complex.exp (Complex.I * (k : ℂ) * (tb.a : ℂ)) * lam_n - 1) *
        Complex.sin ((k : ℂ) * (tb.a : ℂ)) / (tb.dispersion k - tb.energyOfLambda lam_n) := by
  rw [dispersion_sub_energyOfLambda_factor tb k hlamn] at hne ⊢
  rw [div_eq_div_iff (fun h0 ↦ hne (by rw [h0]; ring)) hne]; ring

private lemma re_I_mul_mul_ofReal_div (w : ℂ) (t ℏ : ℝ) :
    (Complex.I * w * (t : ℂ) / (ℏ : ℂ)).re = -w.im * t / ℏ := by
  rw [show Complex.I * w * (t : ℂ) / (ℏ : ℂ) = ((t / ℏ : ℝ) : ℂ) * (Complex.I * w) by
      push_cast; ring, Complex.re_ofReal_mul, Complex.mul_re, Complex.I_re, Complex.I_im]; ring

/-- Exponential Laplace representation of `w⁻¹` for `0 < Im w` and `0 < ℏ` (`eqE260`). -/
theorem laplace_inv_sub_energy {w : ℂ} (hw : 0 < w.im) {ℏ : ℝ} (hℏ : 0 < ℏ) :
    (-Complex.I / (ℏ : ℂ)) *
        ∫ τ in Set.Ioi (0 : ℝ), Complex.exp (Complex.I * (τ : ℂ) * w / (ℏ : ℂ)) = w⁻¹ := by
  let c : ℂ := Complex.I * w / (ℏ : ℂ)
  have hc_re : c.re < 0 := by
    have hre := re_I_mul_mul_ofReal_div w 1 ℏ; simp only [Complex.ofReal_one, mul_one] at hre
    rw [show c = Complex.I * w / (ℏ : ℂ) from rfl,
      hre]; exact div_neg_of_neg_of_pos (by linarith) hℏ
  rw [show (∫ τ in Set.Ioi (0 : ℝ), Complex.exp (Complex.I * (τ : ℂ) * w / (ℏ : ℂ))) =
      ∫ τ in Set.Ioi (0 : ℝ), Complex.exp (c * (τ : ℂ)) from
      MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun τ _ ↦ by dsimp [c]; congr 1; ring,
    integral_exp_mul_complex_Ioi hc_re 0, Complex.ofReal_zero, mul_zero, Complex.exp_zero]
  have hw0 : w ≠ 0 := fun h ↦ by rw [h, Complex.zero_im] at hw; exact hw.false
  dsimp [c]; field_simp [Complex.ofReal_ne_zero.mpr hℏ.ne', Complex.I_ne_zero, hw0]

private lemma tb_dispersion_ofReal (tb : TightBindingImpurity) (k : ℝ) :
    tb.dispersion k = ((-2 * tb.W * Real.cos (k * tb.a) : ℝ) : ℂ) := by
  rw [TightBindingImpurity.dispersion_apply, ← Complex.ofReal_mul, ← Complex.ofReal_cos]
  push_cast; ring

/-- Smooth Bessel resonant kernel `e^{i E_n t' / ℏ} (2 W / ℏ) besselJ1Div(2 W t' / ℏ)`. -/
def besselResonantKernel (tb : TightBindingImpurity) (E_n : ℂ) (ℏ t' : ℝ) : ℂ :=
  Complex.exp (Complex.I * E_n * (t' : ℂ) / (ℏ : ℂ)) *
    ((2 * tb.W / ℏ : ℝ) : ℂ) * (besselJ1Div (2 * tb.W * t' / ℏ) : ℂ)
theorem besselResonantKernel_def :
    besselResonantKernel = fun (tb : TightBindingImpurity) (E_n : ℂ) (ℏ t' : ℝ) ↦
      Complex.exp (Complex.I * E_n * (t' : ℂ) / (ℏ : ℂ)) *
        ((2 * tb.W / ℏ : ℝ) : ℂ) * (besselJ1Div (2 * tb.W * t' / ℏ) : ℂ) := by rfl
@[simp, grind =] theorem besselResonantKernel_apply (tb : TightBindingImpurity) (E_n : ℂ)
    (ℏ t' : ℝ) : besselResonantKernel tb E_n ℏ t' = Complex.exp (Complex.I * E_n * (t' : ℂ) /
      (ℏ : ℂ)) * ((2 * tb.W / ℏ : ℝ) : ℂ) * (besselJ1Div (2 * tb.W * t' / ℏ) : ℂ) := by rfl

/-- Continuity of `besselResonantKernel tb E_n ℏ` in `t' : ℝ`. -/
theorem continuous_besselResonantKernel (tb : TightBindingImpurity) (E_n : ℂ) (ℏ : ℝ) :
    Continuous (besselResonantKernel tb E_n ℏ) := by
  simp_rw [besselResonantKernel_def]
  exact ((Complex.continuous_exp.comp ((continuous_const.mul
    Complex.continuous_ofReal).div_const _)).mul continuous_const).mul
    (Complex.continuous_ofReal.comp (continuous_besselJ1Div.comp (by fun_prop)))

/-- Exponential integrability of `besselResonantKernel tb E_n ℏ` on `(-∞, t]` for `Im E_n < 0`. -/
theorem integrableOn_besselResonantKernel_Iic (tb : TightBindingImpurity) {E_n : ℂ}
    (hIm : E_n.im < 0) {ℏ : ℝ} (hℏ : 0 < ℏ) (t : ℝ) :
    MeasureTheory.IntegrableOn (besselResonantKernel tb E_n ℏ) (Set.Iic t) := by
  have hW0 : 0 ≤ tb.W := tb.hW.le
  refine ((integrableOn_exp_mul_Iic (div_pos (neg_pos.mpr hIm) hℏ) t).const_mul (tb.W / ℏ)).mono'
    (continuous_besselResonantKernel tb E_n ℏ).aestronglyMeasurable
    (Filter.Eventually.of_forall fun t' ↦ ?_)
  rw [besselResonantKernel_apply, norm_mul, norm_mul, Complex.norm_exp, re_I_mul_mul_ofReal_div,
    Complex.norm_real, Real.norm_of_nonneg (by positivity), Complex.norm_real, Real.norm_eq_abs,
    show -E_n.im * t' / ℏ = (-E_n.im / ℏ) * t' by ring]
  exact (mul_le_mul_of_nonneg_left (abs_besselJ1Div_le_half _) (by positivity)).trans_eq (by ring)

private lemma integral_Iic_eq_Iic_zero_add_intervalIntegral {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : ℝ → E} (hf0 : MeasureTheory.IntegrableOn f (Set.Iic 0))
    {t : ℝ} (hft : MeasureTheory.IntegrableOn f (Set.Iic t)) :
    ∫ t' in Set.Iic t, f t' = (∫ t' in Set.Iic 0, f t') + ∫ t' in (0 : ℝ)..t, f t' := by
  rcases le_total 0 t with ht | ht
  · rw [← Set.Iic_union_Ioc_eq_Iic ht, MeasureTheory.setIntegral_union
      (Set.Iic_disjoint_Ioc (le_refl 0)) measurableSet_Ioc hf0
      (hft.mono_set Set.Ioc_subset_Iic_self), intervalIntegral.integral_of_le ht]
  · have h0 := MeasureTheory.setIntegral_union (Set.Iic_disjoint_Ioc (le_refl t))
      measurableSet_Ioc hft (hf0.mono_set Set.Ioc_subset_Iic_self)
    rw [Set.Iic_union_Ioc_eq_Iic ht, ← intervalIntegral.integral_of_le ht,
      intervalIntegral.integral_symm 0 t] at h0
    have h1 := eq_sub_of_add_eq h0.symm; rwa [sub_neg_eq_add] at h1

private lemma chiMode_F_integrable (tb : TightBindingImpurity) (lam_n E_n : ℂ) (t : ℝ) {ℏ : ℝ}
    (hℏ : 0 < ℏ) (hIm : E_n.im < 0) :
    MeasureTheory.Integrable (Function.uncurry fun k τ : ℝ ↦
      Complex.exp (-Complex.I * tb.dispersion k * (t : ℂ) / (ℏ : ℂ)) *
        (Complex.exp (Complex.I * (k : ℂ) * (tb.a : ℂ)) * lam_n - 1) *
        Complex.sin ((k : ℂ) * (tb.a : ℂ)) *
        Complex.exp (Complex.I * (τ : ℂ) * (tb.dispersion k - E_n) / (ℏ : ℂ)))
      ((MeasureTheory.volume.restrict (Set.Ioc (-Real.pi / tb.a) (Real.pi / tb.a))).prod
        (MeasureTheory.volume.restrict (Set.Ioi (0 : ℝ)))) := by
  let F : ℝ → ℝ → ℂ := fun k τ ↦
    Complex.exp (-Complex.I * tb.dispersion k * (t : ℂ) / (ℏ : ℂ)) *
      (Complex.exp (Complex.I * (k : ℂ) * (tb.a : ℂ)) * lam_n - 1) *
      Complex.sin ((k : ℂ) * (tb.a : ℂ)) *
      Complex.exp (Complex.I * (τ : ℂ) * (tb.dispersion k - E_n) / (ℏ : ℂ))
  change MeasureTheory.Integrable (Function.uncurry F) _
  have hFc : Continuous (Function.uncurry F) := by
    change Continuous fun p : ℝ × ℝ ↦ _; dsimp [F]; simp_rw [tb_dispersion_ofReal]; fun_prop
  refine ((MeasureTheory.integrableOn_const (by simp) (by simp) : MeasureTheory.IntegrableOn
      (fun _ : ℝ ↦ (1 : ℝ)) (Set.Ioc (-Real.pi / tb.a) (Real.pi / tb.a))).mul_prod
    ((integrableOn_exp_mul_Ioi (div_neg_of_neg_of_pos hIm hℏ) 0).const_mul (‖lam_n‖ + 1))).mono'
    hFc.aestronglyMeasurable (Filter.Eventually.of_forall fun ⟨k, τ⟩ ↦ ?_)
  dsimp only [Function.uncurry, F]; rw [norm_mul, norm_mul, norm_mul]
  have hn1 : ‖Complex.exp (-Complex.I * tb.dispersion k * (t : ℂ) / (ℏ : ℂ))‖ = 1 := by
    rw [tb_dispersion_ofReal, show -Complex.I * ((-2 * tb.W * Real.cos (k * tb.a) : ℝ) : ℂ) *
      (t : ℂ) / (ℏ : ℂ) = Complex.I * ((2 * tb.W * Real.cos (k * tb.a) * t / ℏ : ℝ) : ℂ) by
      push_cast; ring, norm_exp_I_mul_ofReal]
  have hn2 : ‖Complex.exp (Complex.I * (k : ℂ) * (tb.a : ℂ)) * lam_n - 1‖ ≤ ‖lam_n‖ + 1 :=
    (norm_sub_le _ 1).trans <| by rw [norm_mul, show Complex.I * (k : ℂ) * (tb.a : ℂ) =
      Complex.I * ((k * tb.a : ℝ) : ℂ) by push_cast; ring, norm_exp_I_mul_ofReal, one_mul, norm_one]
  have hn3 : ‖Complex.sin ((k : ℂ) * (tb.a : ℂ))‖ ≤ 1 := by
    rw [← Complex.ofReal_mul, ← Complex.ofReal_sin, Complex.norm_real, Real.norm_eq_abs]
    exact Real.abs_sin_le_one _
  have hn4 : ‖Complex.exp (Complex.I * (τ : ℂ) * (tb.dispersion k - E_n) / (ℏ : ℂ))‖ =
      Real.exp ((E_n.im / ℏ) * τ) := by
    rw [Complex.norm_exp, show Complex.I * (τ : ℂ) * (tb.dispersion k - E_n) / (ℏ : ℂ) = Complex.I *
      (tb.dispersion k - E_n) * (τ : ℂ) / (ℏ : ℂ) by ring, re_I_mul_mul_ofReal_div,
      tb_dispersion_ofReal, Complex.sub_im, Complex.ofReal_im]; ring_nf
  calc _ ≤ 1 * (‖lam_n‖ + 1) * 1 * Real.exp ((E_n.im / ℏ) * τ) := by rw [hn1, hn4]; gcongr
    _ = 1 * ((‖lam_n‖ + 1) * Real.exp ((E_n.im / ℏ) * τ)) := by ring

/-- Laplace + Fubini representation (`eqE260`--`eqE270`, `L3235`):
`χₙ(t) = -i λₙ e^{-i E_n t / ℏ} (∫_{-∞}^0 + ∫_0^t) besselResonantKernel(t') dt'`. -/
theorem chiMode_eq_bessel_split (tb : TightBindingImpurity) (K_n : ℂ) (t : ℝ) {ℏ : ℝ}
    (hℏ : 0 < ℏ)
    (hIm : (tb.energyOfLambda (Complex.exp (Complex.I * K_n * (tb.a : ℂ)))).im < 0) :
    let lam_n := Complex.exp (Complex.I * K_n * (tb.a : ℂ))
    let E_n := tb.energyOfLambda lam_n
    chiMode tb K_n t ℏ = -Complex.I * lam_n * Complex.exp (-Complex.I * E_n * (t : ℂ) / (ℏ : ℂ)) *
      ((∫ t' in Set.Iic (0 : ℝ), besselResonantKernel tb E_n ℏ t') +
        ∫ t' in (0 : ℝ)..t, besselResonantKernel tb E_n ℏ t') := by
  intro lam_n E_n
  have hlamn : lam_n ≠ 0 := Complex.exp_ne_zero _
  have hk_le : (-Real.pi / tb.a) ≤ Real.pi / tb.a :=
    div_le_div_of_nonneg_right (by linarith [Real.pi_pos]) tb.ha.le
  let F : ℝ → ℝ → ℂ := fun k τ ↦
    Complex.exp (-Complex.I * tb.dispersion k * (t : ℂ) / (ℏ : ℂ)) *
      (Complex.exp (Complex.I * (k : ℂ) * (tb.a : ℂ)) * lam_n - 1) *
      Complex.sin ((k : ℂ) * (tb.a : ℂ)) *
      Complex.exp (Complex.I * (τ : ℂ) * (tb.dispersion k - E_n) / (ℏ : ℂ))
  have hchi_lap : chiMode tb K_n t ℏ =
      ((tb.a : ℂ) / (Real.pi * Complex.I)) * ((tb.W : ℂ) * (-Complex.I / (ℏ : ℂ))) *
        ∫ k in Set.Ioc (-Real.pi / tb.a) (Real.pi / tb.a), ∫ τ in Set.Ioi (0 : ℝ), F k τ := by
    rw [chiMode_def, show Complex.exp (-Complex.I * K_n * (tb.a : ℂ)) = lam_n⁻¹ by
        dsimp [lam_n]; rw [← Complex.exp_neg]; congr 1; ring,
      mul_assoc ((tb.a : ℂ) / (Real.pi * Complex.I)), ← intervalIntegral.integral_of_le hk_le]
    congr 1; rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun k _ ↦ ?_
    have hsub_im : 0 < (tb.dispersion k - E_n).im := by
      rw [tb_dispersion_ofReal, Complex.sub_im, Complex.ofReal_im, zero_sub]; exact neg_pos.mpr hIm
    rw [mul_div_assoc, sin_div_exp_sub_inv_eq tb k hlamn (fun h ↦ by
        rw [h, Complex.zero_im] at hsub_im; exact hsub_im.false),
      div_eq_mul_inv (b := tb.dispersion k - E_n), ← laplace_inv_sub_energy hsub_im hℏ,
      show (∫ τ in Set.Ioi (0 : ℝ), F k τ) = (Complex.exp (-Complex.I * tb.dispersion k * (t : ℂ) /
        (ℏ : ℂ)) * (Complex.exp (Complex.I * (k : ℂ) * (tb.a : ℂ)) * lam_n - 1) *
        Complex.sin ((k : ℂ) * (tb.a : ℂ))) * ∫ τ in Set.Ioi (0 : ℝ), Complex.exp (Complex.I *
        (τ : ℂ) * (tb.dispersion k - E_n) / (ℏ : ℂ)) from MeasureTheory.integral_const_mul _ _]
    ring
  have hF_int : MeasureTheory.Integrable (Function.uncurry F)
      ((MeasureTheory.volume.restrict (Set.Ioc (-Real.pi / tb.a) (Real.pi / tb.a))).prod
        (MeasureTheory.volume.restrict (Set.Ioi (0 : ℝ)))) :=
    chiMode_F_integrable tb lam_n E_n t hℏ hIm
  rw [hchi_lap, MeasureTheory.integral_integral_swap hF_int]
  have hinner (τ : ℝ) : (∫ k in Set.Ioc (-Real.pi / tb.a) (Real.pi / tb.a), F k τ) =
      Complex.I * lam_n * Complex.exp (-Complex.I * E_n * (τ : ℂ) / (ℏ : ℂ)) *
        ((2 * Real.pi / tb.a : ℝ) : ℂ) * (besselJ1Div (2 * tb.W * (t - τ) / ℏ) : ℂ) := by
    rw [← intervalIntegral.integral_of_le hk_le]
    let g_odd : ℝ → ℂ := fun k ↦ Complex.exp (-Complex.I * E_n * (τ : ℂ) / (ℏ : ℂ)) *
      Complex.exp (Complex.I * ((τ - t : ℝ) : ℂ) * tb.dispersion k / (ℏ : ℂ)) *
      (Complex.cos ((k : ℂ) * (tb.a : ℂ)) * lam_n - 1) * Complex.sin ((k : ℂ) * (tb.a : ℂ))
    let g_even : ℝ → ℂ := fun k ↦ (Complex.I * lam_n * Complex.exp (-Complex.I * E_n * (τ : ℂ) /
      (ℏ : ℂ))) * ((Real.sin (k * tb.a) : ℂ) ^ 2 *
        Complex.exp (Complex.I * ((τ - t : ℝ) : ℂ) * tb.dispersion k / (ℏ : ℂ)))
    have hsplit : (∫ k in (-Real.pi / tb.a)..(Real.pi / tb.a), F k τ) =
        ∫ k in (-Real.pi / tb.a)..(Real.pi / tb.a), (g_odd k + g_even k) := by
      refine intervalIntegral.integral_congr fun k _ ↦ ?_; dsimp [F, g_odd, g_even]
      rw [show ∀ a b c d : ℂ, a * b * c * d = (a * d) * (b * c) by intros; ring,
        show Complex.exp (-Complex.I * tb.dispersion k * (t : ℂ) / (ℏ : ℂ)) *
            Complex.exp (Complex.I * (τ : ℂ) * (tb.dispersion k - E_n) / (ℏ : ℂ)) =
            Complex.exp (-Complex.I * E_n * (τ : ℂ) / (ℏ : ℂ)) *
              Complex.exp (Complex.I * ((τ - t : ℝ) : ℂ) * tb.dispersion k / (ℏ : ℂ)) by
          rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; push_cast; ring,
        show Complex.exp (Complex.I * (k : ℂ) * (tb.a : ℂ)) = Complex.cos ((k : ℂ) * (tb.a : ℂ)) +
          Complex.I * Complex.sin ((k : ℂ) * (tb.a : ℂ)) by rw [show Complex.I * (k : ℂ) *
          (tb.a : ℂ) = ((k : ℂ) * (tb.a : ℂ)) * Complex.I by ring, Complex.exp_mul_I]; ring,
        ← show (Real.sin (k * tb.a) : ℂ) = Complex.sin ((k : ℂ) * (tb.a : ℂ)) by
          rw [← Complex.ofReal_mul, Complex.ofReal_sin]]; ring
    have hodd0 : ∫ k in (-Real.pi / tb.a)..(Real.pi / tb.a), g_odd k = 0 := by
      rw [show -Real.pi / tb.a = -(Real.pi / tb.a) by ring]
      exact integral_odd_eq_zero fun k ↦ by
        dsimp [g_odd]; simp [TightBindingImpurity.dispersion_apply, Complex.cos_neg,
          Complex.sin_neg]
    have hgo : Continuous g_odd := by dsimp [g_odd]; simp_rw [tb_dispersion_ofReal]; fun_prop
    have hge : Continuous g_even := by dsimp [g_even]; simp_rw [tb_dispersion_ofReal]; fun_prop
    rw [hsplit, intervalIntegral.integral_add (hgo.intervalIntegrable _ _)
      (hge.intervalIntegrable _ _), hodd0, zero_add]
    dsimp [g_even]; rw [intervalIntegral.integral_const_mul,
      brillouinZone_sin_sq_exp_integral tb t τ ℏ hℏ.ne']; ring
  simp_rw [hinner]
  have ⟨hW, ha, hpi, hℏ0⟩ : (tb.W : ℂ) ≠ 0 ∧ (tb.a : ℂ) ≠ 0 ∧ (Real.pi : ℂ) ≠ 0 ∧ (ℏ : ℂ) ≠ 0 :=
    ⟨Complex.ofReal_ne_zero.mpr tb.hW.ne', Complex.ofReal_ne_zero.mpr tb.ha.ne',
      Complex.ofReal_ne_zero.mpr Real.pi_ne_zero, Complex.ofReal_ne_zero.mpr hℏ.ne'⟩
  have hpull : (∫ τ in Set.Ioi (0 : ℝ), Complex.I * lam_n *
      Complex.exp (-Complex.I * E_n * (τ : ℂ) / (ℏ : ℂ)) * ((2 * Real.pi / tb.a : ℝ) : ℂ) *
      (besselJ1Div (2 * tb.W * (t - τ) / ℏ) : ℂ)) =
      (Complex.I * lam_n * ((Real.pi * ℏ / (tb.W * tb.a) : ℝ) : ℂ) *
        Complex.exp (-Complex.I * E_n * (t : ℂ) / (ℏ : ℂ))) *
        ∫ τ in Set.Ioi (0 : ℝ), besselResonantKernel tb E_n ℏ (t - τ) := by
    rw [← MeasureTheory.integral_const_mul]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun τ _ ↦ ?_
    rw [besselResonantKernel_apply, show Complex.exp (-Complex.I * E_n * (τ : ℂ) / (ℏ : ℂ)) =
        Complex.exp (-Complex.I * E_n * (t : ℂ) / (ℏ : ℂ)) *
          Complex.exp (Complex.I * E_n * ((t - τ : ℝ) : ℂ) / (ℏ : ℂ)) by
        rw [← Complex.exp_add]; congr 1; push_cast; ring]; push_cast; field_simp [hW, ha, hℏ0]
  have hshift : (∫ τ in Set.Ioi (0 : ℝ), besselResonantKernel tb E_n ℏ (t - τ)) =
      ∫ t' in Set.Iic t, besselResonantKernel tb E_n ℏ t' := by
    have hmp := (MeasureTheory.Measure.measurePreserving_sub_left MeasureTheory.volume t)
      |>.setIntegral_preimage_emb (MeasurableEquiv.subLeft t).measurableEmbedding
      (besselResonantKernel tb E_n ℏ) (Set.Iio t)
    rw [show (fun τ : ℝ ↦ t - τ) ⁻¹' Set.Iio t = Set.Ioi (0 : ℝ) by ext τ; simp] at hmp
    exact hmp.trans (MeasureTheory.integral_Iic_eq_integral_Iio).symm
  rw [hpull, hshift, integral_Iic_eq_Iic_zero_add_intervalIntegral
    (integrableOn_besselResonantKernel_Iic tb hIm hℏ 0)
    (integrableOn_besselResonantKernel_Iic tb hIm hℏ t)]
  push_cast; rw [← mul_assoc]; congr 1; field_simp [hW, ha, hpi, hℏ0, Complex.I_ne_zero]

/-! ### 3. Negative-Half Identity (`L3241`–`3249`) & Repaired `eq1200` (`chiMode_eq_bessel`) -/

/-- Exact negative-half integral (`L3241`--`3249`):
`∫_{-∞}^0 besselResonantKernel tb E_n ℏ t' dt' = i λ_n⁻¹`. -/
theorem besselResonantKernel_integral_Iic (tb : TightBindingImpurity) (K_n : ℂ)
    (hnorm : 1 < ‖Complex.exp (Complex.I * K_n * (tb.a : ℂ))‖) {ℏ : ℝ} (hℏ : 0 < ℏ)
    (hIm : (tb.energyOfLambda (Complex.exp (Complex.I * K_n * (tb.a : ℂ)))).im < 0) :
    let lam_n := Complex.exp (Complex.I * K_n * (tb.a : ℂ))
    let E_n := tb.energyOfLambda lam_n
    ∫ t' in Set.Iic (0 : ℝ), besselResonantKernel tb E_n ℏ t' = Complex.I * lam_n⁻¹ := by
  intro lam_n E_n; have hsplit := chiMode_eq_bessel_split tb K_n 0 hℏ hIm
  simp only [chiMode_zero tb hnorm ℏ, Complex.ofReal_zero, mul_zero, zero_div, Complex.exp_zero,
    mul_one, intervalIntegral.integral_same, add_zero] at hsplit
  have hm := congrArg ((Complex.I * lam_n⁻¹) * ·) hsplit
  rw [← mul_assoc, show (Complex.I * lam_n⁻¹) * (-Complex.I * lam_n) = 1 by
    calc (Complex.I * lam_n⁻¹) * (-Complex.I * lam_n)
        = (-Complex.I * Complex.I) * (lam_n * lam_n⁻¹) := by ring
      _ = 1 * 1 := by
          rw [neg_mul, Complex.I_mul_I, neg_neg, mul_inv_cancel₀ (Complex.exp_ne_zero _)]
      _ = 1 := mul_one 1, one_mul, mul_one] at hm
  exact hm.symm

private lemma besselResonantKernel_eq_mul (tb : TightBindingImpurity) (E_n : ℂ) {ℏ t' : ℝ}
    (hℏ : 0 < ℏ) (ht : t' ≠ 0) :
    besselResonantKernel tb E_n ℏ t' = Complex.exp (Complex.I * E_n * (t' : ℂ) / (ℏ : ℂ)) *
      ((Real.besselJ 1 (2 * tb.W * t' / ℏ) / t' : ℝ) : ℂ) := by
  rw [besselResonantKernel_apply, besselJ1Div_of_ne_zero
    (div_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero tb.hW.ne') ht) hℏ.ne')]; push_cast
  field_simp [Complex.ofReal_ne_zero.mpr tb.hW.ne', Complex.ofReal_ne_zero.mpr hℏ.ne',
    Complex.ofReal_ne_zero.mpr ht]

/-- Half-line Bessel Laplace identity (`L3241`--`3249`):
`∫_0^∞ e^{-i E_n u / ℏ} (J₁(2 W u / ℏ) / u) du = i e^{-i K_n a}`. -/
theorem bessel_laplace_halfline (tb : TightBindingImpurity) (K_n : ℂ)
    (hnorm : 1 < ‖Complex.exp (Complex.I * K_n * (tb.a : ℂ))‖) {ℏ : ℝ} (hℏ : 0 < ℏ)
    (hIm : (tb.energyOfLambda (Complex.exp (Complex.I * K_n * (tb.a : ℂ)))).im < 0) :
    let E_n := tb.energyOfLambda (Complex.exp (Complex.I * K_n * (tb.a : ℂ)))
    ∫ u in Set.Ioi (0 : ℝ), Complex.exp (-Complex.I * E_n * (u : ℂ) / (ℏ : ℂ)) *
        ((Real.besselJ 1 (2 * tb.W * u / ℏ) / u : ℝ) : ℂ) =
      Complex.I * Complex.exp (-Complex.I * K_n * (tb.a : ℂ)) := by
  intro E_n
  have hneg := (MeasureTheory.Measure.measurePreserving_neg MeasureTheory.volume)
    |>.setIntegral_preimage_emb (MeasurableEquiv.neg ℝ).measurableEmbedding
    (besselResonantKernel tb E_n ℏ) (Set.Iio (0 : ℝ))
  rw [show (Neg.neg : ℝ → ℝ) ⁻¹' Set.Iio (0 : ℝ) = Set.Ioi (0 : ℝ) by ext u; simp,
    ← MeasureTheory.integral_Iic_eq_integral_Iio] at hneg
  rw [show (∫ u in Set.Ioi (0 : ℝ), Complex.exp (-Complex.I * E_n * (u : ℂ) / (ℏ : ℂ)) *
        ((Real.besselJ 1 (2 * tb.W * u / ℏ) / u : ℝ) : ℂ)) =
      ∫ u in Set.Ioi (0 : ℝ), besselResonantKernel tb E_n ℏ (-u) from
      MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun u hu ↦ by
        rw [besselResonantKernel_eq_mul tb E_n hℏ (neg_ne_zero.mpr (Set.mem_Ioi.mp hu).ne'),
          show 2 * tb.W * (-u) / ℏ = -(2 * tb.W * u / ℏ) by ring, Real.odd_besselJ_one]
        push_cast; simp [neg_div_neg_eq],
    hneg, besselResonantKernel_integral_Iic tb K_n hnorm hℏ hIm,
    show (Complex.exp (Complex.I * K_n * (tb.a : ℂ)))⁻¹ =
      Complex.exp (-Complex.I * K_n * (tb.a : ℂ)) by rw [← Complex.exp_neg]; congr 1; ring]

/-- **Repaired `eq1200` scalar amplitude**: `χₙ(t)` equals
`e^{-i E_n t / ℏ} (1 - i e^{i K_n a} ∫_0^t e^{i E_n t' / ℏ} (J₁(2 W t' / ℏ) / t') dt')`. -/
theorem chiMode_eq_bessel (tb : TightBindingImpurity) (K_n : ℂ) (t : ℝ)
    (hnorm : 1 < ‖Complex.exp (Complex.I * K_n * (tb.a : ℂ))‖) {ℏ : ℝ} (hℏ : 0 < ℏ)
    (hIm : (tb.energyOfLambda (Complex.exp (Complex.I * K_n * (tb.a : ℂ)))).im < 0) :
    let E_n := tb.energyOfLambda (Complex.exp (Complex.I * K_n * (tb.a : ℂ)))
    chiMode tb K_n t ℏ = Complex.exp (-Complex.I * E_n * (t : ℂ) / (ℏ : ℂ)) *
      (1 - Complex.I * Complex.exp (Complex.I * K_n * (tb.a : ℂ)) *
        ∫ t' in (0 : ℝ)..t, Complex.exp (Complex.I * E_n * (t' : ℂ) / (ℏ : ℂ)) *
          ((Real.besselJ 1 (2 * tb.W * t' / ℏ) / t' : ℝ) : ℂ)) := by
  intro E_n; let lam_n := Complex.exp (Complex.I * K_n * (tb.a : ℂ))
  have hcongr : (∫ t' in (0 : ℝ)..t, besselResonantKernel tb E_n ℏ t') =
      ∫ t' in (0 : ℝ)..t, Complex.exp (Complex.I * E_n * (t' : ℂ) / (ℏ : ℂ)) *
        ((Real.besselJ 1 (2 * tb.W * t' / ℏ) / t' : ℝ) : ℂ) :=
    intervalIntegral.integral_congr_ae <| by
      filter_upwards [MeasureTheory.ae_iff.mpr
        (by simp : MeasureTheory.volume {t' : ℝ | ¬t' ≠ 0} = 0)] with t' ht' _
      exact besselResonantKernel_eq_mul tb E_n hℏ ht'
  have hsp := chiMode_eq_bessel_split tb K_n t hℏ hIm
  have hIic := besselResonantKernel_integral_Iic tb K_n hnorm hℏ hIm
  dsimp only at hsp hIic; rw [hIic, hcongr] at hsp
  have hc : -Complex.I * lam_n * (Complex.I * lam_n⁻¹) = 1 := by
    calc -Complex.I * lam_n * (Complex.I * lam_n⁻¹)
        = (-Complex.I * Complex.I) * (lam_n * lam_n⁻¹) := by ring
      _ = 1 * 1 := by
          rw [neg_mul, Complex.I_mul_I, neg_neg, mul_inv_cancel₀ (Complex.exp_ne_zero _)]
      _ = 1 := mul_one 1
  rw [hsp]; linear_combination (Complex.exp (-Complex.I * E_n * (t : ℂ) / (ℏ : ℂ))) * hc

private lemma tableOneLam₁_props :
    tableOneLam₁.re = 1 / 3 ∧ tableOneLam₁.im = Real.sqrt 11 / 3 ∧ tableOneLam₁ ≠ 0 ∧
      1 < ‖tableOneLam₁‖ ∧ (tableOneConfig.energyOfLambda tableOneLam₁).im < 0 ∧
      tableOneConfig.dispersion 0 - tableOneConfig.energyOfLambda tableOneLam₁ ≠ 0 := by
  have hre : tableOneLam₁.re = 1 / 3 ∧ tableOneLam₁.im = Real.sqrt 11 / 3 := by
    rw [tableOneBenchmark_row1.1]; simp only [resonanceRoot_re, resonanceRoot_im,
      tableOneConfig_v₀, tableOneConfig_w₁, tableOneConfig_theta]
    rw [show (4 * (3 / 4) - (0 + (-1 : ℝ) * (1 / 2)) ^ 2 : ℝ) = 11 * (1 / 2) ^ 2 by norm_num,
      Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]; exact ⟨by ring, by ring⟩
  have hne : tableOneLam₁ ≠ 0 := fun h ↦ by
    have hr := congrArg Complex.re h; rw [hre.1, Complex.zero_re] at hr; norm_num at hr
  have hnorm : 1 < ‖tableOneLam₁‖ := by
    nlinarith [tableOneBenchmark_row1.2.2.2.2.1, norm_nonneg tableOneLam₁]
  have him : (tableOneConfig.energyOfLambda tableOneLam₁).im < 0 :=
    (energyOfLambda_secondSheet_im tableOneConfig hnorm).1.mpr (by rw [hre.2]; positivity)
  refine ⟨hre.1, hre.2, hne, hnorm, him, fun h ↦ ?_⟩
  have hi := congrArg Complex.im h; rw [← Complex.ofReal_zero, tb_dispersion_ofReal] at hi
  simp only [Complex.sub_im, Complex.ofReal_im, zero_sub, neg_eq_zero] at hi; exact him.ne hi

/-- Non-vacuity check: Table 1 mode `n = 1` satisfies both hypotheses of `chiMode_eq_bessel`
and `bessel_laplace_halfline` on `tableOneConfig`. -/
theorem tableOne_mode1_resonant_hypotheses :
    let K₁ := waveNumberOfLambda tableOneConfig tableOneLam₁
    1 < ‖Complex.exp (Complex.I * K₁ * (tableOneConfig.a : ℂ))‖ ∧
      (tableOneConfig.energyOfLambda (Complex.exp (Complex.I * K₁ * (tableOneConfig.a : ℂ)))).im <
        0 := by
  dsimp only; rw [exp_waveNumberOfLambda tableOneConfig tableOneLam₁_props.2.2.1]
  exact ⟨tableOneLam₁_props.2.2.2.1, tableOneLam₁_props.2.2.2.2.1⟩

/-! ### 4. App. E.3 & `eq1200` Errata Disproofs (`L3180`–`L3249`, `eq1200`) -/

private lemma integral_neg_pi_pi_of_periodic_pi {g : ℝ → ℂ} (hper : Function.Periodic g Real.pi)
    (hg : Continuous g) :
    (∫ k in (-Real.pi)..Real.pi, g k) = 2 * ∫ k in (-Real.pi / 2)..(Real.pi / 2), g k := by
  have hs1 := hper.intervalIntegral_add_eq (-Real.pi) (-Real.pi / 2)
  have hs2 := hper.intervalIntegral_add_eq 0 (-Real.pi / 2)
  rw [show -Real.pi + Real.pi = 0 by ring, show -Real.pi / 2 + Real.pi = Real.pi / 2 by ring]
    at hs1
  rw [zero_add, show -Real.pi / 2 + Real.pi = Real.pi / 2 by ring] at hs2
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hg.intervalIntegrable _ _) (hg.intervalIntegrable _ _), hs1, hs2, two_mul]

/-- **Erratum `L3180`**: integration over `[-π, π]` instead of `[-π / a, π / a]` gives `2 ≠ 1`
when `a = 2` at `t = 0`. -/
theorem erratum_L3180_interval_disproof :
    let tb : TightBindingImpurity := ⟨1, 1 / 2, 0, 2, zero_lt_one, by norm_num, by norm_num⟩
    let K_n := waveNumberOfLambda tb tableOneLam₁
    chiMode tb K_n 0 1 = 1 ∧
      ((tb.a : ℂ) / (Real.pi * Complex.I)) * ∫ k in (-Real.pi)..Real.pi,
          Complex.exp (-Complex.I * tb.dispersion k * (0 : ℂ) / (1 : ℂ)) *
            Complex.sin ((k : ℂ) * (tb.a : ℂ)) /
            (Complex.exp (-Complex.I * (k : ℂ) * (tb.a : ℂ)) -
              Complex.exp (-Complex.I * K_n * (tb.a : ℂ))) = 2 ∧
      ((tb.a : ℂ) / (Real.pi * Complex.I)) * ∫ k in (-Real.pi)..Real.pi,
          Complex.exp (-Complex.I * tb.dispersion k * (0 : ℂ) / (1 : ℂ)) *
            Complex.sin ((k : ℂ) * (tb.a : ℂ)) /
            (Complex.exp (-Complex.I * (k : ℂ) * (tb.a : ℂ)) -
              Complex.exp (-Complex.I * K_n * (tb.a : ℂ))) ≠ 1 := by
  dsimp only
  let tb : TightBindingImpurity := ⟨1, 1 / 2, 0, 2, zero_lt_one, by norm_num, by norm_num⟩
  let K_n := waveNumberOfLambda tb tableOneLam₁
  have hnorm : 1 < ‖Complex.exp (Complex.I * K_n * (tb.a : ℂ))‖ := by
    rw [exp_waveNumberOfLambda tb tableOneLam₁_props.2.2.1]; exact tableOneLam₁_props.2.2.2.1
  have hchi0 : chiMode tb K_n 0 1 = 1 := chiMode_zero tb hnorm 1
  let g : ℝ → ℂ := fun k ↦ Complex.exp (-Complex.I * tb.dispersion k * (0 : ℂ) / (1 : ℂ)) *
    Complex.sin ((k : ℂ) * (tb.a : ℂ)) / (Complex.exp (-Complex.I * (k : ℂ) * (tb.a : ℂ)) -
      Complex.exp (-Complex.I * K_n * (tb.a : ℂ)))
  have hper : Function.Periodic g Real.pi := fun k ↦ by
    dsimp [g]; have ha : (tb.a : ℂ) = 2 := by simp [tb]
    simp only [mul_zero, zero_div, Complex.exp_zero, one_mul, ha]
    rw [show ((k + Real.pi : ℝ) : ℂ) * 2 = (k : ℂ) * 2 + 2 * Real.pi by push_cast; ring,
      Complex.sin_add_two_pi, show -Complex.I * ((k + Real.pi : ℝ) : ℂ) * 2 = -Complex.I *
        (k : ℂ) * 2 + (-1 : ℤ) * (2 * Real.pi * Complex.I) by push_cast; ring,
      Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  have hden : ∀ k : ℝ, Complex.exp (-Complex.I * (k : ℂ) * (tb.a : ℂ)) -
      Complex.exp (-Complex.I * K_n * (tb.a : ℂ)) ≠ 0 := fun k h ↦ by
    have hn1 : ‖Complex.exp (-Complex.I * (k : ℂ) * (tb.a : ℂ))‖ = 1 := by
      rw [show -Complex.I * (k : ℂ) * (tb.a : ℂ) = Complex.I * ((-(k * tb.a) : ℝ) : ℂ) by
        push_cast; ring, norm_exp_I_mul_ofReal]
    have hlt : ‖Complex.exp (-Complex.I * K_n * (tb.a : ℂ))‖ < 1 := by
      rw [show Complex.exp (-Complex.I * K_n * (tb.a : ℂ)) =
        (Complex.exp (Complex.I * K_n * (tb.a : ℂ)))⁻¹ by rw [← Complex.exp_neg]; congr 1; ring,
        norm_inv]; exact inv_lt_one_of_one_lt₀ hnorm
    rw [sub_eq_zero.mp h] at hn1; linarith
  have hval : ((tb.a : ℂ) / (Real.pi * Complex.I)) * ∫ k in (-Real.pi)..Real.pi, g k = 2 := by
    rw [integral_neg_pi_pi_of_periodic_pi hper (by
      dsimp [g]; simp only [mul_zero, zero_div, Complex.exp_zero, one_mul]
      exact Continuous.div (by fun_prop) (by fun_prop) hden), ← mul_assoc,
      mul_comm ((tb.a : ℂ) / _), mul_assoc, show ((tb.a : ℂ) / (Real.pi * Complex.I)) *
        ∫ k in (-Real.pi / 2)..(Real.pi / 2), g k = chiMode tb K_n 0 1 by
        rw [chiMode_def]; congr 2, hchi0, mul_one]
  exact ⟨hchi0, hval, by rw [hval]; norm_num⟩

/-- **Erratum `L3195`**: the literal `E_n = -W (λ_n - λ_n⁻¹)` has the wrong sign on `λ_n⁻¹`
and differs from `tb.energyOfLambda λ_n = -W (λ_n + λ_n⁻¹)` by `2 W λ_n⁻¹ ≠ 0`. -/
theorem erratum_L3195_energy_sign_disproof :
    (∀ (tb : TightBindingImpurity) {lam_n : ℂ}, lam_n ≠ 0 →
      -(tb.W : ℂ) * (lam_n - lam_n⁻¹) - tb.energyOfLambda lam_n = 2 * (tb.W : ℂ) * lam_n⁻¹ ∧
      -(tb.W : ℂ) * (lam_n - lam_n⁻¹) ≠ tb.energyOfLambda lam_n) ∧
    -(tableOneConfig.W : ℂ) * (tableOneLam₁ - tableOneLam₁⁻¹) ≠
      tableOneConfig.energyOfLambda tableOneLam₁ := by
  have hgen : ∀ (tb : TightBindingImpurity) {lam_n : ℂ}, lam_n ≠ 0 →
      -(tb.W : ℂ) * (lam_n - lam_n⁻¹) - tb.energyOfLambda lam_n = 2 * (tb.W : ℂ) * lam_n⁻¹ ∧
      -(tb.W : ℂ) * (lam_n - lam_n⁻¹) ≠ tb.energyOfLambda lam_n := fun tb lam_n hlamn ↦ by
    have hdiff : -(tb.W : ℂ) * (lam_n - lam_n⁻¹) - tb.energyOfLambda lam_n =
        2 * (tb.W : ℂ) * lam_n⁻¹ := by rw [TightBindingImpurity.energyOfLambda_apply]; ring
    exact ⟨hdiff, fun h ↦ (mul_ne_zero (mul_ne_zero two_ne_zero
      (Complex.ofReal_ne_zero.mpr tb.hW.ne')) (inv_ne_zero hlamn)) (by rw [← hdiff, h, sub_self])⟩
  exact ⟨hgen, (hgen tableOneConfig tableOneLam₁_props.2.2.1).2⟩

/-- Strictly positive lower bound `0 < J₁(1)` via `hasSum_besselJ_natCast 1 1`. -/
theorem besselJ_one_one_pos : 0 < Real.besselJ 1 1 := by
  let f : ℕ → ℝ := fun j ↦
    (-1 : ℝ) ^ j * (1 / 2 : ℝ) ^ (2 * j + 1) / ((Nat.factorial j : ℝ) * Nat.factorial (j + 1))
  have hs0 := Real.hasSum_besselJ_natCast 1 1; rw [Nat.cast_one] at hs0
  have hs : HasSum f (Real.besselJ 1 1) := hs0.congr_fun fun j ↦ by simp [f, one_div, inv_pow]
  have he : Summable fun m : ℕ ↦ f (2 * m) := hs.summable.comp_injective fun _ _ h ↦ by omega
  have ho : Summable fun m : ℕ ↦ f (2 * m + 1) :=
    hs.summable.comp_injective fun _ _ h ↦ by omega
  have hpos : ∀ m : ℕ, 0 < f (2 * m) + f (2 * m + 1) := fun m ↦ by
    have hp : (1 / 2 : ℝ) ^ (2 * (2 * m + 1) + 1) =
        (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ (2 * (2 * m) + 1) := by
      rw [show 2 * (2 * m + 1) + 1 = (2 * (2 * m) + 1) + 2 by omega, pow_add]; norm_num; ring
    have hd : 0 < (Nat.factorial (2 * m) : ℝ) * Nat.factorial (2 * m + 1) := by positivity
    have hid : f (2 * m) + f (2 * m + 1) = ((1 / 2 : ℝ) ^ (2 * (2 * m) + 1) /
        ((Nat.factorial (2 * m) : ℝ) * Nat.factorial (2 * m + 1))) *
        (1 - 1 / (4 * (2 * (m : ℝ) + 1) * (2 * (m : ℝ) + 2))) := by
      dsimp [f]; rw [show (-1 : ℝ) ^ (2 * m) = 1 by simp [pow_mul], show (-1 : ℝ) ^ (2 * m + 1) =
        -1 by simp [pow_succ, pow_mul], hp, show (Nat.factorial (2 * m + 1 + 1) : ℝ) =
        (2 * (m : ℝ) + 2) * (2 * (m : ℝ) + 1) * (Nat.factorial (2 * m) : ℝ) by
        push_cast [Nat.factorial_succ]; ring]
      field_simp [hd.ne', (by positivity : (2 * (m : ℝ) + 1) ≠ 0),
        (by positivity : (2 * (m : ℝ) + 2) ≠ 0)]; ring
    have hb : 1 / (4 * (2 * (m : ℝ) + 1) * (2 * (m : ℝ) + 2)) ≤ 1 / 8 :=
      one_div_le_one_div_of_le (by norm_num) (by nlinarith [Nat.cast_nonneg (α := ℝ) m])
    rw [hid]; exact mul_pos (div_pos (by positivity) hd) (by linarith)
  have hle := (he.add ho).le_tsum 0 fun m _ ↦ (hpos m).le
  rw [he.tsum_add ho, tsum_even_add_odd he ho, hs.tsum_eq] at hle; linarith [hpos 0]

/-- **Erratum `L3219`**: writing `∫_{-π}^{π}` instead of `∫_{-π/a}^{π/a}` fails by factor `2` at
`a = 2`, `2 W (t - τ) / ℏ = 1`, since `0 < J₁(1)`. -/
theorem erratum_L3219_bessel_limits_disproof :
    let tb : TightBindingImpurity := ⟨1, 1 / 2, 0, 2, zero_lt_one, by norm_num, by norm_num⟩
    let t : ℝ := 1; let τ : ℝ := 0; let ℏ : ℝ := 2
    (∫ k in (-Real.pi)..Real.pi, (Real.sin (k * tb.a) : ℂ) ^ 2 *
        Complex.exp (2 * Complex.I * ((t - τ : ℝ) : ℂ) * (tb.W : ℂ) *
          Real.cos (k * tb.a) / (ℏ : ℂ))) =
      2 * (Real.pi : ℂ) * (Real.besselJ 1 1 : ℂ) ∧
    ((Real.pi * ℏ / (tb.W * tb.a) : ℝ) : ℂ) *
        ((Real.besselJ 1 (2 * tb.W * (t - τ) / ℏ) / (t - τ) : ℝ) : ℂ) =
      (Real.pi : ℂ) * (Real.besselJ 1 1 : ℂ) ∧
    (∫ k in (-Real.pi)..Real.pi, (Real.sin (k * tb.a) : ℂ) ^ 2 *
        Complex.exp (2 * Complex.I * ((t - τ : ℝ) : ℂ) * (tb.W : ℂ) *
          Real.cos (k * tb.a) / (ℏ : ℂ))) ≠
      ((Real.pi * ℏ / (tb.W * tb.a) : ℝ) : ℂ) *
        ((Real.besselJ 1 (2 * tb.W * (t - τ) / ℏ) / (t - τ) : ℝ) : ℂ) := by
  dsimp only
  let tb : TightBindingImpurity := ⟨1, 1 / 2, 0, 2, zero_lt_one, by norm_num, by norm_num⟩
  have hW : tb.W = 1 := rfl; have ha : tb.a = 2 := rfl
  let g : ℝ → ℂ := fun k ↦ (Real.sin (k * tb.a) : ℂ) ^ 2 * Complex.exp
    (2 * Complex.I * ((1 - 0 : ℝ) : ℂ) * (tb.W : ℂ) * Real.cos (k * tb.a) / ((2 : ℝ) : ℂ))
  have hper : Function.Periodic g Real.pi := fun k ↦ by
    dsimp [g]; rw [ha, show (k + Real.pi) * 2 = k * 2 + 2 * Real.pi by ring,
      Real.sin_add_two_pi, Real.cos_add_two_pi]
  have hhalf : (∫ k in (-Real.pi / 2)..(Real.pi / 2), g k) =
      (Real.pi : ℂ) * (Real.besselJ 1 1 : ℂ) := by
    have hc : (∫ k in (-Real.pi / 2)..(Real.pi / 2), g k) =
        ∫ k in (-Real.pi / tb.a)..(Real.pi / tb.a), (Real.sin (k * tb.a) : ℂ) ^ 2 *
          Complex.exp (Complex.I * ((0 - 1 : ℝ) : ℂ) * tb.dispersion k / ((2 : ℝ) : ℂ)) := by
      rw [ha]; refine intervalIntegral.integral_congr fun k _ ↦ ?_
      dsimp [g]; rw [tb_dispersion_ofReal, hW]; push_cast; congr 2; ring
    rw [hc, brillouinZone_sin_sq_exp_integral_of_ne tb one_ne_zero two_ne_zero, hW, ha]; norm_num
  have hlhs : (∫ k in (-Real.pi)..Real.pi, g k) = 2 * (Real.pi : ℂ) * (Real.besselJ 1 1 : ℂ) := by
    rw [integral_neg_pi_pi_of_periodic_pi hper (by dsimp [g]; fun_prop), hhalf]; ring
  have hrhs : ((Real.pi * 2 / (tb.W * tb.a) : ℝ) : ℂ) *
      ((Real.besselJ 1 (2 * tb.W * (1 - 0) / 2) / (1 - 0) : ℝ) : ℂ) =
      (Real.pi : ℂ) * (Real.besselJ 1 1 : ℂ) := by rw [hW, ha]; norm_num
  refine ⟨hlhs, hrhs, fun h ↦ ?_⟩
  rw [show (∫ k in (-Real.pi)..Real.pi, (Real.sin (k * tb.a) : ℂ) ^ 2 * Complex.exp (2 *
    Complex.I * ((1 - 0 : ℝ) : ℂ) * (tb.W : ℂ) * Real.cos (k * tb.a) / ((2 : ℝ) : ℂ))) =
    ∫ k in (-Real.pi)..Real.pi, g k from rfl, hlhs, hrhs] at h
  have hre := congrArg Complex.re h
  simp only [Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat,
    Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero] at hre
  linarith [mul_pos Real.pi_pos besselJ_one_one_pos]

/-- **Erratum `L3243`**: substituting `t' = -u` flips the exponent to `exp(-i E_n u / ℏ)`, whereas
the literal positive-sign integrand `exp(+i E_n u / ℏ)` has modulus `> 1` for all `u > 0` whenever
`Im E_n < 0`. -/
theorem erratum_L3243_sign_disproof (tb : TightBindingImpurity) (E_n : ℂ) {ℏ : ℝ}
    (hIm : E_n.im < 0) (hℏ : 0 < ℏ) :
    (∀ u : ℝ, u ≠ 0 →
      Complex.exp (Complex.I * E_n * ((-u : ℝ) : ℂ) / (ℏ : ℂ)) *
          ((Real.besselJ 1 (2 * tb.W * (-u) / ℏ) / (-u) : ℝ) : ℂ) =
        Complex.exp (-Complex.I * E_n * (u : ℂ) / (ℏ : ℂ)) *
          ((Real.besselJ 1 (2 * tb.W * u / ℏ) / u : ℝ) : ℂ)) ∧
    (∀ u : ℝ, 0 < u →
      1 < ‖Complex.exp (Complex.I * E_n * (u : ℂ) / (ℏ : ℂ))‖ ∧
      ‖Complex.exp (-Complex.I * E_n * (u : ℂ) / (ℏ : ℂ))‖ < 1 ∧
      Complex.exp (Complex.I * E_n * (u : ℂ) / (ℏ : ℂ)) ≠
        Complex.exp (-Complex.I * E_n * (u : ℂ) / (ℏ : ℂ))) := by
  refine ⟨fun u _ ↦ ?_, fun u hu ↦ ?_⟩
  · rw [show 2 * tb.W * (-u) / ℏ = -(2 * tb.W * u / ℏ) by ring, Real.odd_besselJ_one]
    push_cast; ring
  · have hre_pos : 0 < (Complex.I * E_n * (u : ℂ) / (ℏ : ℂ)).re := by
      rw [re_I_mul_mul_ofReal_div]; exact div_pos (mul_pos (neg_pos.mpr hIm) hu) hℏ
    have hn1 : 1 < ‖Complex.exp (Complex.I * E_n * (u : ℂ) / (ℏ : ℂ))‖ :=
      (Complex.norm_exp _).symm ▸ Real.one_lt_exp_iff.mpr hre_pos
    have hn2 : ‖Complex.exp (-Complex.I * E_n * (u : ℂ) / (ℏ : ℂ))‖ < 1 := by
      rw [show -Complex.I * E_n * (u : ℂ) / (ℏ : ℂ) = -(Complex.I * E_n * (u : ℂ) / (ℏ : ℂ)) by
        ring, Complex.norm_exp, Complex.neg_re]
      exact Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hre_pos)
    exact ⟨hn1, hn2, fun h ↦ by rw [h] at hn1; linarith⟩

/-- Explicit Table 1 mode-1 normalized eigenvector matching
`QuadraticCompleteness.tableOnePsiSmall 0`. -/
def tableOneMode1Vec : Fin 2 → ℂ :=
  Complex.exp (Complex.log ((2 * (1 - (3 / 4 : ℂ) * tableOneLam₁ ^ 2))⁻¹) / 2) • ![1, 1]
theorem tableOneMode1Vec_def : tableOneMode1Vec =
    Complex.exp (Complex.log ((2 * (1 - (3 / 4 : ℂ) * tableOneLam₁ ^ 2))⁻¹) / 2) • ![1, 1] := by
  rfl
@[simp, grind =] theorem tableOneMode1Vec_apply (i : Fin 2) : tableOneMode1Vec i =
    Complex.exp (Complex.log ((2 * (1 - (3 / 4 : ℂ) * tableOneLam₁ ^ 2))⁻¹) / 2) *
      (![1, 1] : Fin 2 → ℂ) i := by rfl

private lemma tableOne_denom_props : 2 * (1 - (3 / 4 : ℂ) * tableOneLam₁ ^ 2) ≠ 0 ∧
    ((2 * (1 - (3 / 4 : ℂ) * tableOneLam₁ ^ 2))⁻¹).im ≠ 0 := by
  have hsq : (tableOneLam₁ ^ 2).im = 2 * (1 / 3) * (Real.sqrt 11 / 3) := by
    rw [sq, Complex.mul_im, tableOneLam₁_props.1, tableOneLam₁_props.2.1]; ring
  have hd_im : (2 * (1 - (3 / 4 : ℂ) * tableOneLam₁ ^ 2)).im = -(Real.sqrt 11 / 3) := by
    simp only [Complex.mul_im, Complex.sub_im, Complex.one_im, Complex.re_ofNat, Complex.im_ofNat,
      Complex.div_ofNat_re, Complex.div_ofNat_im, zero_mul, add_zero, zero_sub]; rw [hsq]; ring
  have hd_ne : 2 * (1 - (3 / 4 : ℂ) * tableOneLam₁ ^ 2) ≠ 0 := fun h ↦ by
    have hi := congrArg Complex.im h; rw [hd_im, Complex.zero_im] at hi
    exact (by positivity : (0 : ℝ) < Real.sqrt 11 / 3).ne' (neg_eq_zero.mp hi)
  refine ⟨hd_ne, fun h ↦ ?_⟩; rw [Complex.inv_im, hd_im, neg_neg] at h
  have hns : 0 < Complex.normSq (2 * (1 - (3 / 4 : ℂ) * tableOneLam₁ ^ 2)) :=
    Complex.normSq_pos.mpr hd_ne
  exact (by positivity : (0 : ℝ) < Real.sqrt 11 / 3 /
    Complex.normSq (2 * (1 - (3 / 4 : ℂ) * tableOneLam₁ ^ 2))).ne' h

private lemma pencilLift_tableOne_matB (ψ : Fin 2 → ℂ) :
    (pencilLift tableOneLam₁ ψ) ⬝ᵥ
        ((QuadraticPencil.ofTightBinding tableOneConfig).matB *ᵥ pencilLift tableOneLam₁ ψ) =
      (ψ 0 ^ 2 + ψ 1 ^ 2) * (1 - (3 / 4 : ℂ) * tableOneLam₁ ^ 2) := by
  have hθ : (tableOneConfig.theta : ℂ) = 3 / 4 := by rw [tableOneConfig_theta]; norm_num
  rw [QuadraticPencil.matB_def, QuadraticPencil.ofTightBinding_thetaMat, hθ]
  simp [pencilLift_def, dotProduct, Matrix.mulVec, Fintype.sum_sum_type, Fin.sum_univ_two,
    Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
    Matrix.fromBlocks_apply₂₂]; ring

/-- `tableOneMode1Vec` is a biorthogonally normalized eigenvector of `tableOneConfig` at `λ₁`. -/
theorem tableOneMode1Vec_eigen_and_norm :
    tableOneConfig.effectiveMatrix tableOneLam₁ *ᵥ tableOneMode1Vec =
        tableOneEnergy₁ • tableOneMode1Vec ∧
      (pencilLift tableOneLam₁ tableOneMode1Vec) ⬝ᵥ
          ((QuadraticPencil.ofTightBinding tableOneConfig).matB *ᵥ
            pencilLift tableOneLam₁ tableOneMode1Vec) = 1 := by
  refine ⟨by rw [tableOneMode1Vec_def, Matrix.mulVec_smul, tableOneBenchmark_row1.2.2.2.1,
    smul_comm], ?_⟩
  have hsq : Complex.exp (Complex.log ((2 * (1 - (3 / 4 : ℂ) * tableOneLam₁ ^ 2))⁻¹) / 2) ^ 2 =
      (2 * (1 - (3 / 4 : ℂ) * tableOneLam₁ ^ 2))⁻¹ := by
    rw [sq, ← Complex.exp_add, add_halves, Complex.exp_log (inv_ne_zero tableOne_denom_props.1)]
  rw [pencilLift_tableOne_matB]
  simp only [tableOneMode1Vec_apply, Matrix.cons_val_zero, Matrix.cons_val_one, mul_one]
  rw [← two_mul, hsq]; linear_combination inv_mul_cancel₀ tableOne_denom_props.1

/-- **Erratum `eq1200` (`L2361`)**: the projector `|ψ_n⟩⟨ψ_n|` (`vecMulVec ψ (star ψ)`) differs
from the biorthogonal projector `|ψ_n⟩⟨ψ̃_n|` (`vecMulVec ψ ψ`) for every normalized mode-1
eigenvector `ψ` of `tableOneConfig` (including `tableOneMode1Vec`). -/
theorem erratum_eq1200_projector_disproof :
    (∀ ψ : Fin 2 → ℂ,
      tableOneConfig.effectiveMatrix tableOneLam₁ *ᵥ ψ = tableOneEnergy₁ • ψ →
      (pencilLift tableOneLam₁ ψ) ⬝ᵥ
          ((QuadraticPencil.ofTightBinding tableOneConfig).matB *ᵥ
            pencilLift tableOneLam₁ ψ) = 1 →
      Matrix.vecMulVec ψ (star ψ) ≠ Matrix.vecMulVec ψ ψ) ∧
    Matrix.vecMulVec tableOneMode1Vec (star tableOneMode1Vec) ≠
      Matrix.vecMulVec tableOneMode1Vec tableOneMode1Vec := by
  have hgen : ∀ ψ : Fin 2 → ℂ,
      tableOneConfig.effectiveMatrix tableOneLam₁ *ᵥ ψ = tableOneEnergy₁ • ψ →
      (pencilLift tableOneLam₁ ψ) ⬝ᵥ ((QuadraticPencil.ofTightBinding tableOneConfig).matB *ᵥ
        pencilLift tableOneLam₁ ψ) = 1 → Matrix.vecMulVec ψ (star ψ) ≠ Matrix.vecMulVec ψ ψ := by
    intro ψ hEig hNorm heq
    have hr0 := congrFun hEig 0; have hi0 := congrFun tableOneBenchmark_row1.2.2.2.1 0
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, Pi.smul_apply, smul_eq_mul, mul_one] at hr0 hi0
    have h01 : tableOneConfig.effectiveMatrix tableOneLam₁ 0 1 * (ψ 1 - ψ 0) = 0 := by
      linear_combination hr0 - ψ 0 * hi0
    have hne01 : tableOneConfig.effectiveMatrix tableOneLam₁ 0 1 ≠ 0 := by
      rw [TightBindingImpurity.effectiveMatrix_01]
      exact neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr tableOneConfig.hW₁.ne')
    have h0_eq : ψ 0 = ψ 1 := (sub_eq_zero.mp ((mul_eq_zero.mp h01).resolve_left hne01)).symm
    rw [pencilLift_tableOne_matB, ← h0_eq] at hNorm
    have hsq : ψ 0 ^ 2 = (2 * (1 - (3 / 4 : ℂ) * tableOneLam₁ ^ 2))⁻¹ :=
      eq_inv_of_mul_eq_one_left (by linear_combination hNorm)
    have him00 := congrArg Complex.im (congrFun (congrFun heq 0) 0)
    simp only [Matrix.vecMulVec_apply, Pi.star_apply, Complex.star_def, ← sq] at him00
    have hreal : (ψ 0 * (starRingEnd ℂ) (ψ 0)).im = 0 := by
      simp only [Complex.mul_im, Complex.conj_re, Complex.conj_im]; ring
    rw [hreal, hsq] at him00; exact tableOne_denom_props.2 him00.symm
  exact ⟨hgen, hgen tableOneMode1Vec tableOneMode1Vec_eigen_and_norm.1
    tableOneMode1Vec_eigen_and_norm.2⟩

/-- **Erratum `eq1200` (`L2361` stray prefactor)**: `eq1200` retains an extra `a / (π i)` outside
`χₙ(t)`, which fails at `t = 0` on `tableOneConfig` since `(a / (π i)) · 1 ≠ 1`. -/
theorem erratum_eq1200_prefactor_disproof :
    let K₁ := waveNumberOfLambda tableOneConfig tableOneLam₁
    chiMode tableOneConfig K₁ 0 1 = 1 ∧
      ((tableOneConfig.a : ℂ) / (Real.pi * Complex.I)) * chiMode tableOneConfig K₁ 0 1 ≠ 1 := by
  dsimp only
  have hchi : chiMode tableOneConfig (waveNumberOfLambda tableOneConfig tableOneLam₁) 0 1 = 1 :=
    chiMode_zero tableOneConfig tableOne_mode1_resonant_hypotheses.1 1
  refine ⟨hchi, fun h ↦ ?_⟩; rw [hchi, mul_one, tableOneConfig_a, Complex.ofReal_one] at h
  have him := congrArg Complex.im h
  have hdiv : (1 : ℂ) / ((Real.pi : ℂ) * Complex.I) = -(Complex.I / (Real.pi : ℂ)) := by
    field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero, Complex.I_ne_zero]
    rw [Complex.I_sq]; ring
  rw [hdiv, Complex.neg_im, Complex.div_ofReal_im, Complex.I_im, Complex.one_im] at him
  linarith [one_div_pos.mpr Real.pi_pos]

/-- **DLMF algebraic branch verification (`L3247`--`3249`)**: for `1 < ‖λ_n‖` and
`E_n = -W (λ_n + λ_n⁻¹)`, the principal branch `(1 - 4 W² / E_n²) ^ (1 / 2)` equals
`(λ_n - λ_n⁻¹) / (λ_n + λ_n⁻¹)`, so `(W / (i E_n)) (1 / 2 + 1 / 2 √(1 - 4 W² / E_n²))⁻¹ = i λ_n⁻¹`
(note `L3249` writes `K` for `K_n`, and `L3237` writes upper limit `t'` for `t`). -/
theorem bessel_dlmf_branch_identity (tb : TightBindingImpurity) {lam_n : ℂ}
    (hnorm : 1 < ‖lam_n‖) :
    let E_n := tb.energyOfLambda lam_n
    ((tb.W : ℂ) / (Complex.I * E_n)) *
        ((1 / 2 : ℂ) + (1 / 2 : ℂ) * (1 - 4 * (tb.W : ℂ) ^ 2 / E_n ^ 2) ^ (1 / 2 : ℂ))⁻¹ =
      Complex.I * lam_n⁻¹ := by
  intro E_n
  have hlam0 : lam_n ≠ 0 := norm_ne_zero_iff.mp (by linarith)
  have hnsq : 1 < Complex.normSq lam_n := by
    rw [Complex.normSq_eq_norm_sq]; nlinarith [norm_nonneg lam_n]
  have h1_ne : 1 + lam_n ^ 2 ≠ 0 := fun h ↦ by
    have hn : ‖lam_n ^ 2‖ = 1 := by
      rw [show lam_n ^ 2 = -1 by linear_combination h, norm_neg, norm_one]
    rw [norm_pow] at hn; nlinarith [norm_nonneg lam_n]
  have h1_ne' : lam_n ^ 2 + 1 ≠ 0 := fun h ↦ h1_ne (by linear_combination h)
  have hsum_ne : lam_n + lam_n⁻¹ ≠ 0 := fun h ↦ h1_ne (by
    have hm := congrArg (· * lam_n) h
    rw [add_mul, inv_mul_cancel₀ hlam0, zero_mul] at hm; linear_combination hm)
  have hW : (tb.W : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr tb.hW.ne'
  let s : ℂ := (lam_n - lam_n⁻¹) / (lam_n + lam_n⁻¹)
  have hs_sq : 1 - 4 * (tb.W : ℂ) ^ 2 / E_n ^ 2 = s ^ 2 := by
    dsimp [s, E_n]; rw [TightBindingImpurity.energyOfLambda_apply]
    have hE2 : (-(tb.W : ℂ) * (lam_n + lam_n⁻¹)) ^ 2 ≠ 0 :=
      pow_ne_zero 2 (mul_ne_zero (neg_ne_zero.mpr hW) hsum_ne)
    rw [one_sub_div hE2, div_pow, show (-(tb.W : ℂ) * (lam_n + lam_n⁻¹)) ^ 2 - 4 * (tb.W : ℂ) ^ 2 =
        (tb.W : ℂ) ^ 2 * (lam_n - lam_n⁻¹) ^ 2 by
        linear_combination 4 * (tb.W : ℂ) ^ 2 * (mul_inv_cancel₀ hlam0),
      show (-(tb.W : ℂ) * (lam_n + lam_n⁻¹)) ^ 2 = (tb.W : ℂ) ^ 2 * (lam_n + lam_n⁻¹) ^ 2 by ring,
      mul_div_mul_left _ _ (pow_ne_zero 2 hW)]
  have hs_re : 0 < s.re := by
    dsimp [s]; rw [Complex.div_re, ← add_div, show (lam_n - lam_n⁻¹).re * (lam_n + lam_n⁻¹).re +
        (lam_n - lam_n⁻¹).im * (lam_n + lam_n⁻¹).im =
        Complex.normSq lam_n - Complex.normSq lam_n⁻¹ by
        simp only [Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
          Complex.normSq_apply]; ring]
    exact div_pos (by linarith [Complex.normSq_inv lam_n ▸ inv_lt_one_of_one_lt₀ hnsq])
      (Complex.normSq_pos.mpr hsum_ne)
  have hs_half : (2⁻¹ : ℂ) + (2⁻¹ : ℂ) * s = lam_n / (lam_n + lam_n⁻¹) := by
    dsimp [s]; field_simp [hsum_ne, hlam0, h1_ne]; ring
  rw [hs_sq, show (1 / 2 : ℂ) = 2⁻¹ by norm_num, Complex.sq_cpow_two_inv hs_re, hs_half]
  dsimp [E_n]; rw [TightBindingImpurity.energyOfLambda_apply, inv_div]
  field_simp [hW, hsum_ne, hlam0, h1_ne', Complex.I_ne_zero]; exact Complex.I_sq.symm

end

end Papers.arxiv_2602_14105
