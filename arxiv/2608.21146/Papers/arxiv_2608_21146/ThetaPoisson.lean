module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin Lind, "On the $p$-variation of
   Riemann's "nondifferentiable'' function", arXiv:2608.21146, https://arxiv.org/abs/2608.21146.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Papers.arxiv_2608_21146.Defs
public import Papers.arxiv_2608_21146.VitaliCriterion

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.Analysis.Fourier.ExpNegAbs

/-!
# Jacobi Theta Series and Poisson Derivative Bridge for Riemann's Function

Upper-half-plane Jacobi theta series $\theta(z) = \sum_{n \in \mathbb{Z}} e^{\pi i n^2 z}$,
Fourier-inversion Poisson kernel evaluation, Poisson-derivative integral representation of
$(\theta(x + iy) - 1) / 2$ against $\Phi(x + h) - \Phi(x)$, and the contrapositive boundary
decay $y^{1/4} |\theta(x + iy)| \to 0$ when $\Phi(x + h) - \Phi(x) = o(|h|^{3/4})$.

## Main declarations

- `thetaUpper`, `thetaUpper_def`, `summable_thetaUpper_term`, `thetaUpper_eq_one_add_two_mul_tsum`:
  Jacobi theta series on the upper half-plane, summability for `0 < z.im`, and cosine-index fold.
- `summable_exp_neg_mul_int_sq`: Gaussian-type exponential summability on `ℤ`.
- `integral_poissonKernel_mul_exp`: Fourier-inversion evaluation of the Poisson kernel against
  $e^{i \omega h}$ for `0 < ω` and `0 < y`.
- `integral_poissonKernelDeriv_mul_exp_sub`, `thetaUpper_sub_one_div_two_eq_integral`:
  integration-by-parts and dominated-convergence identity expressing $(\theta(x + iy) - 1)/2$ as
  the integral of $\Phi(x + h) - \Phi(x)$ against the differentiated Poisson kernel.
- `tendsto_rpow_quarter_mul_norm_thetaUpper_of_limsup_eq_zero`: contrapositive boundary decay
  $y^{1/4} |\theta(x + iy)| \to 0$ as $y \to 0^+$ when the $3/4$-Hölder quotient has `limsup = 0`.

## Source correspondence

Corresponds to the Poisson-theta bridge underlying Hardy's oscillation estimate cited in
`main__6_.tex`, Section 3 (preceding Proposition 3.1 and proof of
Theorem 1.2(a)).

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory Set
open scoped Complex Topology Real FourierTransform ENNReal

namespace Papers.arxiv_2608_21146

section PoissonBridge

/-- Upper-half-plane Jacobi theta series
$\theta(z) = \sum_{n \in \mathbb{Z}} \exp(\pi i n^2 z)$. -/
noncomputable def thetaUpper (z : ℂ) : ℂ :=
  ∑' n : ℤ, Complex.exp (Real.pi * Complex.I * (n : ℂ) ^ 2 * z)

/-- Explicit unfolding of `thetaUpper`. -/
theorem thetaUpper_def (z : ℂ) :
    thetaUpper z = ∑' n : ℤ, Complex.exp (Real.pi * Complex.I * (n : ℂ) ^ 2 * z) := by rfl

private lemma re_pi_I_sq_mul {n : ℤ} {z : ℂ} :
    ((Real.pi : ℂ) * Complex.I * (n : ℂ) ^ 2 * z).re = -(Real.pi * (n : ℝ) ^ 2 * z.im) := by
  have h : (Real.pi : ℂ) * Complex.I * (n : ℂ) ^ 2 * z =
      (((Real.pi * (n : ℝ) ^ 2 : ℝ) : ℂ) * z) * Complex.I := by
    push_cast; ring
  rw [h, Complex.mul_I_re, Complex.im_ofReal_mul]

private lemma norm_exp_thetaUpper_term (n : ℤ) (z : ℂ) :
    ‖Complex.exp (Real.pi * Complex.I * (n : ℂ) ^ 2 * z)‖ =
      Real.exp (-(Real.pi * (n : ℝ) ^ 2 * z.im)) := by
  rw [Complex.norm_exp, re_pi_I_sq_mul]

private lemma summable_exp_neg_mul_nat_sq {c : ℝ} (hc : 0 < c) :
    Summable fun n : ℕ ↦ Real.exp (-(c * (n : ℝ) ^ 2)) := by
  have hr : Real.exp (-c) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hc)
  refine (summable_geometric_of_lt_one (Real.exp_pos _).le hr).of_nonneg_of_le
    (fun _ ↦ (Real.exp_pos _).le) fun n ↦ ?_
  rw [← Real.exp_nat_mul]
  refine Real.exp_le_exp.mpr ?_
  have hnsq : (n : ℝ) ≤ (n : ℝ) ^ 2 := by
    rcases n with _ | n
    · simp
    · have h1 : (1 : ℝ) ≤ (n + 1 : ℕ) := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le n)
      push_cast at h1 ⊢
      nlinarith
  nlinarith

/-- Summability of `n ↦ exp (-c * n^2)` on `ℤ` for `0 < c`. -/
theorem summable_exp_neg_mul_int_sq {c : ℝ} (hc : 0 < c) :
    Summable fun n : ℤ ↦ Real.exp (-(c * (n : ℝ) ^ 2)) := by
  rw [summable_int_iff_summable_nat_and_neg]
  refine ⟨?_, ?_⟩
  · simpa using summable_exp_neg_mul_nat_sq hc
  · simpa using summable_exp_neg_mul_nat_sq hc

/-- Summability of the series defining `thetaUpper z` for `0 < z.im`. -/
theorem summable_thetaUpper_term {z : ℂ} (hz : 0 < z.im) :
    Summable fun n : ℤ ↦ Complex.exp (Real.pi * Complex.I * (n : ℂ) ^ 2 * z) := by
  refine (summable_exp_neg_mul_int_sq (mul_pos Real.pi_pos hz)).of_norm_bounded fun n ↦ ?_
  rw [norm_exp_thetaUpper_term]
  exact le_of_eq (by ring_nf)

/-- Representation of `thetaUpper (x + i y)` (`0 < y`) as `1 + 2 * ∑' n : ℕ, ...`. -/
theorem thetaUpper_eq_one_add_two_mul_tsum {x y : ℝ} (hy : 0 < y) :
    thetaUpper ((x : ℂ) + Complex.I * y) =
      1 + 2 * ∑' n : ℕ,
        Complex.exp (Real.pi * Complex.I * (((n + 1 : ℝ) : ℂ) ^ 2) *
          ((x : ℂ) + Complex.I * y)) := by
  let z : ℂ := (x : ℂ) + Complex.I * y
  have hz : 0 < z.im := by simp [z, hy]
  have hs : Summable fun n : ℤ ↦ Complex.exp (Real.pi * Complex.I * (n : ℂ) ^ 2 * z) :=
    summable_thetaUpper_term hz
  have heven : Function.Even fun n : ℤ ↦ Complex.exp (Real.pi * Complex.I * (n : ℂ) ^ 2 * z) :=
    fun n ↦ by simp only [Int.cast_neg, neg_sq]
  rw [thetaUpper_def]
  change (∑' n : ℤ, Complex.exp (Real.pi * Complex.I * (n : ℂ) ^ 2 * z)) =
    1 + 2 * ∑' n : ℕ, Complex.exp (Real.pi * Complex.I * (((n + 1 : ℝ) : ℂ) ^ 2) * z)
  rw [tsum_int_eq_zero_add_two_mul_tsum_pnat heven hs]
  simp only [Int.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
    zero_mul, Complex.exp_zero, nsmul_eq_mul, Nat.cast_ofNat]
  congr 2
  simp only [Int.cast_natCast]
  rw [tsum_pnat_eq_tsum_succ
    (f := fun n : ℕ ↦ Complex.exp (Real.pi * Complex.I * (n : ℂ) ^ 2 * z))]
  refine tsum_congr fun n ↦ ?_
  push_cast
  rfl

private lemma integrable_poissonKernel {a : ℝ} (ha : 0 < a) :
    Integrable fun h : ℝ ↦ a / (Real.pi * (h ^ 2 + a ^ 2)) := by
  have h1 : Integrable fun h : ℝ ↦ (1 + (a⁻¹ * h) ^ 2)⁻¹ :=
    integrable_inv_one_add_sq.comp_mul_left' (inv_ne_zero ha.ne')
  have h2 : Integrable fun h : ℝ ↦ (1 / (Real.pi * a)) * (1 + (a⁻¹ * h) ^ 2)⁻¹ :=
    h1.const_mul (1 / (Real.pi * a))
  refine h2.congr (.of_forall fun h ↦ ?_)
  field_simp [ha.ne', Real.pi_ne_zero]
  ring

private lemma integral_poissonKernel {a : ℝ} (ha : 0 < a) :
    ∫ h : ℝ, a / (Real.pi * (h ^ 2 + a ^ 2)) = 1 := by
  have hcongr : (fun h : ℝ ↦ a / (Real.pi * (h ^ 2 + a ^ 2))) =
      fun h : ℝ ↦ (1 / (Real.pi * a)) * (1 + (a⁻¹ * h) ^ 2)⁻¹ := by
    ext h
    field_simp [ha.ne', Real.pi_ne_zero]
    ring
  rw [hcongr, integral_const_mul, Measure.integral_comp_mul_left (fun t : ℝ ↦ (1 + t ^ 2)⁻¹) a⁻¹,
    integral_univ_inv_one_add_sq, smul_eq_mul, inv_inv, abs_of_pos ha]
  field_simp [ha.ne', Real.pi_ne_zero]

/-- Fourier-inversion identity for the Poisson kernel: for `0 < ω` and `0 < y`,
`∫ h : ℝ, (y / (π * (h^2 + y^2))) * exp (i ω h) dh = exp (-ω * y)`. -/
theorem integral_poissonKernel_mul_exp {ω y : ℝ} (hω : 0 < ω) (hy : 0 < y) :
    (∫ h : ℝ, ((y / (Real.pi * (h ^ 2 + y ^ 2)) : ℝ) : ℂ) *
        Complex.exp (Complex.I * (ω : ℂ) * (h : ℂ))) = (Real.exp (-ω * y) : ℂ) := by
  let a : ℝ := 2 * Real.pi * y
  have ha : 0 < a := by positivity
  let f : ℝ → ℂ := fun t ↦ (Real.exp (-(a * |t|)) : ℂ)
  have hf_cont : Continuous f := by fun_prop
  have hf_int : Integrable f := (TauCeti.integrable_exp_neg_mul_abs ha).ofReal
  have hFf_eq : 𝓕 f = fun h : ℝ ↦ ((y / (Real.pi * (h ^ 2 + y ^ 2)) : ℝ) : ℂ) := by
    ext h
    rw [TauCeti.fourier_exp_neg_mul_abs ha h]
    congr 1
    dsimp only [a]
    have hden1 : (2 * Real.pi * y) ^ 2 + (2 * Real.pi * h) ^ 2 ≠ 0 := by positivity
    have hden2 : Real.pi * (h ^ 2 + y ^ 2) ≠ 0 := by positivity
    field_simp [hden1, hden2]
    ring
  have hFf_int : Integrable (𝓕 f) := by
    rw [hFf_eq]
    exact (integrable_poissonKernel hy).ofReal
  have hinv := congrFun (hf_cont.fourierInv_fourier_eq hf_int hFf_int) (ω / (2 * Real.pi))
  rw [Real.fourierInv_eq'] at hinv
  have hlhs : (∫ h : ℝ,
        Complex.exp ((↑(2 * Real.pi * inner ℝ h (ω / (2 * Real.pi))) * Complex.I)) •
          𝓕 f h) =
      ∫ h : ℝ, ((y / (Real.pi * (h ^ 2 + y ^ 2)) : ℝ) : ℂ) *
        Complex.exp (Complex.I * (ω : ℂ) * (h : ℂ)) := by
    refine integral_congr_ae (.of_forall fun h ↦ ?_)
    dsimp only
    rw [hFf_eq, smul_eq_mul, mul_comm, RCLike.inner_apply, conj_trivial]
    congr 1
    congr 1
    push_cast
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    field_simp [hpi]
  have hrhs : f (ω / (2 * Real.pi)) = (Real.exp (-ω * y) : ℂ) := by
    dsimp only [f, a]
    congr 1
    rw [abs_of_pos (div_pos hω (by positivity))]
    field_simp [Real.pi_ne_zero]
  rw [hlhs, hrhs] at hinv
  exact hinv

private lemma poissonKernel_bound {y : ℝ} (hy : 0 < y) (h : ℝ) :
    |(2 * y * h) / (Real.pi * (h ^ 2 + y ^ 2) ^ 2)| ≤ 1 / (Real.pi * (h ^ 2 + y ^ 2)) := by
  have h2yh : 2 * y * |h| ≤ h ^ 2 + y ^ 2 := by
    have hsq : 0 ≤ (|h| - y) ^ 2 := sq_nonneg _
    rw [sub_sq, sq_abs] at hsq
    linarith
  rw [abs_div, abs_of_pos (by positivity : 0 < Real.pi * (h ^ 2 + y ^ 2) ^ 2),
    abs_mul, abs_mul, abs_of_pos two_pos, abs_of_pos hy]
  calc (2 * y * |h|) / (Real.pi * (h ^ 2 + y ^ 2) ^ 2)
      ≤ (h ^ 2 + y ^ 2) / (Real.pi * (h ^ 2 + y ^ 2) ^ 2) :=
        div_le_div_of_nonneg_right h2yh (by positivity)
    _ = 1 / (Real.pi * (h ^ 2 + y ^ 2)) := by
        field_simp [Real.pi_ne_zero, (by positivity : h ^ 2 + y ^ 2 ≠ 0)]

private lemma integrable_poissonKernelDeriv_norm {y : ℝ} (hy : 0 < y) :
    Integrable fun h : ℝ ↦ |(2 * y * h) / (Real.pi * (h ^ 2 + y ^ 2) ^ 2)| := by
  have hint : Integrable fun h : ℝ ↦ (1 / y) * (y / (Real.pi * (h ^ 2 + y ^ 2))) :=
    (integrable_poissonKernel hy).const_mul (1 / y)
  have hcont : Continuous fun h : ℝ ↦ |(2 * y * h) / (Real.pi * (h ^ 2 + y ^ 2) ^ 2)| :=
    (Continuous.div (by fun_prop) (by fun_prop) fun h ↦ by positivity).abs
  refine hint.mono hcont.aestronglyMeasurable (.of_forall fun h ↦ ?_)
  rw [Real.norm_eq_abs, abs_abs]
  have hpos : 0 ≤ (1 / y) * (y / (Real.pi * (h ^ 2 + y ^ 2))) := by positivity
  rw [Real.norm_of_nonneg hpos]
  calc |(2 * y * h) / (Real.pi * (h ^ 2 + y ^ 2) ^ 2)|
      ≤ 1 / (Real.pi * (h ^ 2 + y ^ 2)) := poissonKernel_bound hy h
    _ = (1 / y) * (y / (Real.pi * (h ^ 2 + y ^ 2))) := by
        field_simp [hy.ne', Real.pi_ne_zero]

private lemma hasDerivAt_poissonKernel_complex {y : ℝ} (hy : 0 < y) (h : ℝ) :
    HasDerivAt (fun t : ℝ ↦ ((y / (Real.pi * (t ^ 2 + y ^ 2)) : ℝ) : ℂ))
      (((-(2 * y * h) / (Real.pi * (h ^ 2 + y ^ 2) ^ 2) : ℝ) : ℂ)) h := by
  have hden : Real.pi * (h ^ 2 + y ^ 2) ≠ 0 := by positivity
  have hsq : HasDerivAt (fun t : ℝ ↦ Real.pi * (t ^ 2 + y ^ 2)) (Real.pi * (2 * h)) h := by
    have ht := (hasDerivAt_pow 2 h).add_const (y ^ 2)
    simpa [mul_comm] using ht.const_mul Real.pi
  have hreal : HasDerivAt (fun t : ℝ ↦ y / (Real.pi * (t ^ 2 + y ^ 2)))
      (-(2 * y * h) / (Real.pi * (h ^ 2 + y ^ 2) ^ 2)) h := by
    convert (hasDerivAt_const h y).div hsq hden using 1
    field_simp [Real.pi_ne_zero, (by positivity : h ^ 2 + y ^ 2 ≠ 0)]
    ring
  exact hreal.ofReal_comp

private lemma hasDerivAt_exp_sub_div {ω : ℝ} (hω : 0 < ω) (x h : ℝ) :
    HasDerivAt
      (fun t : ℝ ↦ (Complex.exp ((ω : ℂ) * Complex.I * ((x + t : ℝ) : ℂ)) -
        Complex.exp ((ω : ℂ) * Complex.I * (x : ℂ))) / ((ω : ℂ) * Complex.I))
      (Complex.exp ((ω : ℂ) * Complex.I * ((x + h : ℝ) : ℂ))) h := by
  have hωc : (ω : ℂ) * Complex.I ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.mpr hω.ne') Complex.I_ne_zero
  have hlin : HasDerivAt (fun t : ℝ ↦ (ω : ℂ) * Complex.I * ((x + t : ℝ) : ℂ))
      ((ω : ℂ) * Complex.I) h := by
    have h1 : HasDerivAt (fun t : ℝ ↦ (x : ℂ) + (t : ℂ)) 1 h := by
      simpa using (hasDerivAt_id h).ofReal_comp.const_add (x : ℂ)
    convert h1.const_mul ((ω : ℂ) * Complex.I) using 1
    · ext t; simp [Complex.ofReal_add]
    · ring
  have hexp : HasDerivAt (fun t : ℝ ↦ Complex.exp ((ω : ℂ) * Complex.I * ((x + t : ℝ) : ℂ)))
      (Complex.exp ((ω : ℂ) * Complex.I * ((x + h : ℝ) : ℂ)) * ((ω : ℂ) * Complex.I)) h :=
    hlin.cexp
  convert (hexp.sub_const _).div_const ((ω : ℂ) * Complex.I) using 1
  exact (mul_div_cancel_right₀ _ hωc).symm

/-- Integration-by-parts identity relating the differentiated Poisson kernel to the exponential
Fourier modes `exp (π i (n + 1)^2 (x + i y))`. -/
theorem integral_poissonKernelDeriv_mul_exp_sub {x y : ℝ} (hy : 0 < y) (n : ℕ) :
    (∫ h : ℝ, (((2 * y * h) / (Real.pi * (h ^ 2 + y ^ 2) ^ 2) : ℝ) : ℂ) *
        ((Complex.exp (Real.pi * Complex.I * (((n + 1 : ℝ) : ℂ) ^ 2) * ((x + h : ℝ) : ℂ)) -
          Complex.exp (Real.pi * Complex.I * (((n + 1 : ℝ) : ℂ) ^ 2) * (x : ℂ))) /
          (Real.pi * Complex.I * (((n + 1 : ℝ) : ℂ) ^ 2)))) =
      Complex.exp (Real.pi * Complex.I * (((n + 1 : ℝ) : ℂ) ^ 2) * ((x : ℂ) + Complex.I * y)) := by
  let ω : ℝ := Real.pi * ((n + 1 : ℝ) ^ 2)
  have hω : 0 < ω := mul_pos Real.pi_pos (by positivity)
  let u : ℝ → ℂ := fun h ↦ ((y / (Real.pi * (h ^ 2 + y ^ 2)) : ℝ) : ℂ)
  let u' : ℝ → ℂ := fun h ↦ ((-(2 * y * h) / (Real.pi * (h ^ 2 + y ^ 2) ^ 2) : ℝ) : ℂ)
  let v : ℝ → ℂ := fun h ↦
    (Complex.exp ((ω : ℂ) * Complex.I * ((x + h : ℝ) : ℂ)) -
      Complex.exp ((ω : ℂ) * Complex.I * (x : ℂ))) / ((ω : ℂ) * Complex.I)
  let v' : ℝ → ℂ := fun h ↦ Complex.exp ((ω : ℂ) * Complex.I * ((x + h : ℝ) : ℂ))
  have huv' : Integrable (u * v') := by
    have hnorm : Integrable fun h : ℝ ↦ y / (Real.pi * (h ^ 2 + y ^ 2)) :=
      integrable_poissonKernel hy
    refine hnorm.mono (by fun_prop) (.of_forall fun h ↦ ?_)
    have harg : (ω : ℂ) * Complex.I * ((x + h : ℝ) : ℂ) =
        (((ω * (x + h) : ℝ) : ℂ) * Complex.I) := by push_cast; ring
    have hnonneg : 0 ≤ y / (Real.pi * (h ^ 2 + y ^ 2)) := by positivity
    simp only [Pi.mul_apply, u, v', norm_mul, Complex.norm_real, harg,
      Complex.norm_exp_ofReal_mul_I, mul_one, Real.norm_of_nonneg hnonneg, le_refl]
  have hv_bdd : ∀ h : ℝ, ‖v h‖ ≤ 2 / ω := by
    intro h
    dsimp only [v]
    have h1 : (((ω : ℂ) * Complex.I * ((x + h : ℝ) : ℂ))) =
        (((ω * (x + h) : ℝ) : ℂ) * Complex.I) := by push_cast; ring
    have h2 : (((ω : ℂ) * Complex.I * (x : ℂ))) =
        (((ω * x : ℝ) : ℂ) * Complex.I) := by push_cast; ring
    rw [norm_div, h1, h2]
    have hnum : ‖Complex.exp (((ω * (x + h) : ℝ) : ℂ) * Complex.I) -
        Complex.exp (((ω * x : ℝ) : ℂ) * Complex.I)‖ ≤ 2 := by
      calc _ ≤ ‖Complex.exp (((ω * (x + h) : ℝ) : ℂ) * Complex.I)‖ +
            ‖Complex.exp (((ω * x : ℝ) : ℂ) * Complex.I)‖ := norm_sub_le _ _
        _ = 1 + 1 := by rw [Complex.norm_exp_ofReal_mul_I, Complex.norm_exp_ofReal_mul_I]
        _ = 2 := one_add_one_eq_two
    have hden : ‖(ω : ℂ) * Complex.I‖ = ω := by
      rw [norm_mul, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_of_nonneg hω.le]
    rw [hden]
    exact div_le_div_of_nonneg_right hnum hω.le
  have hu'v : Integrable (u' * v) := by
    refine ((integrable_poissonKernelDeriv_norm hy).const_mul (2 / ω)).mono (by fun_prop)
      (.of_forall fun h ↦ ?_)
    simp only [Pi.mul_apply, u', norm_mul, Complex.norm_real, Real.norm_eq_abs, neg_div, abs_neg,
      abs_abs, abs_of_nonneg (div_nonneg two_pos.le hω.le), mul_comm (2 / ω)]
    exact mul_le_mul_of_nonneg_left (hv_bdd h) (abs_nonneg _)
  have hu_tendsto : Tendsto (fun h : ℝ ↦ ‖u h‖) (cocompact ℝ) (𝓝 0) := by
    have hle : ∀ h : ℝ, 0 ≤ ‖u h‖ := fun _ ↦ norm_nonneg _
    have hbd : ∀ h : ℝ, h ≠ 0 → ‖u h‖ ≤ (y / Real.pi) * (h ^ 2)⁻¹ := fun h _ ↦ by
      dsimp only [u]
      rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      calc y / (Real.pi * (h ^ 2 + y ^ 2))
          ≤ y / (Real.pi * h ^ 2) := by
            gcongr
            linarith [sq_nonneg y]
        _ = (y / Real.pi) * (h ^ 2)⁻¹ := by ring
    have h0 : Tendsto (fun h : ℝ ↦ (y / Real.pi) * (h ^ 2)⁻¹) (cocompact ℝ) (𝓝 0) := by
      rw [← mul_zero (y / Real.pi)]
      refine tendsto_const_nhds.mul (Tendsto.inv_tendsto_atTop ?_)
      rw [cocompact_eq_atBot_atTop, tendsto_sup]
      refine ⟨?_, ?_⟩
      · have hneg : (fun h : ℝ ↦ h ^ 2) = (fun h : ℝ ↦ h ^ 2) ∘ Neg.neg := by ext h; simp
        rw [hneg]
        exact (tendsto_pow_atTop two_ne_zero).comp tendsto_neg_atBot_atTop
      · exact tendsto_pow_atTop two_ne_zero
    have hne : ∀ᶠ h : ℝ in cocompact ℝ, h ≠ 0 :=
      Filter.mem_cocompact.mpr ⟨{0}, isCompact_singleton, fun _ hx ↦ hx⟩
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h0
      (.of_forall hle) ?_
    filter_upwards [hne] with h hh
    exact hbd h hh
  have huv_tendsto : Tendsto (u * v) (cocompact ℝ) (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hbd : ∀ h : ℝ, ‖(u * v) h‖ ≤ (2 / ω) * ‖u h‖ := fun h ↦ by
      simp only [Pi.mul_apply, norm_mul]
      rw [mul_comm (2 / ω)]
      exact mul_le_mul_of_nonneg_left (hv_bdd h) (norm_nonneg _)
    have h0 : Tendsto (fun h : ℝ ↦ (2 / ω) * ‖u h‖) (cocompact ℝ) (𝓝 0) := by
      simpa using hu_tendsto.const_mul (2 / ω)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h0
      (.of_forall fun _ ↦ norm_nonneg _) (.of_forall hbd)
  have hbot : Tendsto (u * v) atBot (𝓝 0) :=
    huv_tendsto.mono_left atBot_le_cocompact
  have htop : Tendsto (u * v) atTop (𝓝 0) :=
    huv_tendsto.mono_left atTop_le_cocompact
  have hibp := integral_mul_deriv_eq_deriv_mul
    (fun h _ ↦ hasDerivAt_poissonKernel_complex hy h)
    (fun h _ ↦ hasDerivAt_exp_sub_div hω x h) huv' hu'v hbot htop
  have hibp' : - ∫ h : ℝ, u' h * v h = ∫ h : ℝ, u h * v' h := by
    rw [hibp]
    ring
  have hlhs_eq : (∫ h : ℝ, (((2 * y * h) / (Real.pi * (h ^ 2 + y ^ 2) ^ 2) : ℝ) : ℂ) *
        ((Complex.exp (Real.pi * Complex.I * (((n + 1 : ℝ) : ℂ) ^ 2) * ((x + h : ℝ) : ℂ)) -
          Complex.exp (Real.pi * Complex.I * (((n + 1 : ℝ) : ℂ) ^ 2) * (x : ℂ))) /
          (Real.pi * Complex.I * (((n + 1 : ℝ) : ℂ) ^ 2)))) =
      - ∫ h : ℝ, u' h * v h := by
    rw [← integral_neg]
    refine integral_congr_ae (.of_forall fun h ↦ ?_)
    dsimp only [u', v, ω]
    have hω_cast : ((Real.pi * ((n + 1 : ℝ) ^ 2) : ℝ) : ℂ) * Complex.I =
        Real.pi * Complex.I * (((n + 1 : ℝ) : ℂ) ^ 2) := by push_cast; ring
    have hnum_neg : -(((-(2 * y * h) / (Real.pi * (h ^ 2 + y ^ 2) ^ 2) : ℝ) : ℂ)) =
        (((2 * y * h) / (Real.pi * (h ^ 2 + y ^ 2) ^ 2) : ℝ) : ℂ) := by
      push_cast; ring
    rw [← neg_mul, hnum_neg, hω_cast]
  have hrhs_eq : ∫ h : ℝ, u h * v' h =
      Complex.exp (Real.pi * Complex.I * (((n + 1 : ℝ) : ℂ) ^ 2) * ((x : ℂ) + Complex.I * y)) := by
    have hsplit : (fun h : ℝ ↦ u h * v' h) =
        fun h : ℝ ↦ Complex.exp (Complex.I * (ω : ℂ) * (x : ℂ)) *
          (u h * Complex.exp (Complex.I * (ω : ℂ) * (h : ℂ))) := by
      ext h
      have hv' : v' h =
          Complex.exp (Complex.I * (ω : ℂ) * (x : ℂ)) *
            Complex.exp (Complex.I * (ω : ℂ) * (h : ℂ)) := by
        dsimp only [v']
        rw [← Complex.exp_add]
        congr 1
        push_cast
        ring
      rw [hv']
      ring
    rw [hsplit, integral_const_mul, integral_poissonKernel_mul_exp hω hy, Complex.ofReal_exp,
      ← Complex.exp_add]
    congr 1
    dsimp only [ω]
    push_cast
    ring_nf
    rw [Complex.I_sq]
    ring
  rw [hlhs_eq, hibp', hrhs_eq]

/-- Exact Poisson-derivative representation of `(thetaUpper (x + i y) - 1) / 2` in terms of
`riemannPhi (x + h) - riemannPhi x` for `0 < y`. -/
theorem thetaUpper_sub_one_div_two_eq_integral {x y : ℝ} (hy : 0 < y) :
    (thetaUpper ((x : ℂ) + Complex.I * y) - 1) / 2 =
      ∫ h : ℝ, (((2 * y * h) / (Real.pi * (h ^ 2 + y ^ 2) ^ 2) : ℝ) : ℂ) *
        (riemannPhi (x + h) - riemannPhi x) := by
  let K : ℝ → ℂ := fun h ↦ (((2 * y * h) / (Real.pi * (h ^ 2 + y ^ 2) ^ 2) : ℝ) : ℂ)
  let F : ℕ → ℝ → ℂ := fun n h ↦
    K h * ((Complex.exp (Real.pi * Complex.I * (((n + 1 : ℝ) : ℂ) ^ 2) * ((x + h : ℝ) : ℂ)) -
      Complex.exp (Real.pi * Complex.I * (((n + 1 : ℝ) : ℂ) ^ 2) * (x : ℂ))) /
      (Real.pi * Complex.I * (((n + 1 : ℝ) : ℂ) ^ 2)))
  have hnorm_diff : ∀ n : ℕ, ∀ h : ℝ,
      ‖(Complex.exp (Real.pi * Complex.I * (((n + 1 : ℝ) : ℂ) ^ 2) * ((x + h : ℝ) : ℂ)) -
          Complex.exp (Real.pi * Complex.I * (((n + 1 : ℝ) : ℂ) ^ 2) * (x : ℂ))) /
          (Real.pi * Complex.I * (((n + 1 : ℝ) : ℂ) ^ 2))‖ ≤
        (2 / Real.pi) / ((n + 1 : ℝ) ^ 2) := by
    intro n h
    have h1 : (Real.pi : ℂ) * Complex.I * (((n + 1 : ℝ) : ℂ) ^ 2) * ((x + h : ℝ) : ℂ) =
        (((Real.pi * ((n + 1 : ℝ) ^ 2) * (x + h) : ℝ) : ℂ) * Complex.I) := by push_cast; ring
    have h2 : (Real.pi : ℂ) * Complex.I * (((n + 1 : ℝ) : ℂ) ^ 2) * (x : ℂ) =
        (((Real.pi * ((n + 1 : ℝ) ^ 2) * x : ℝ) : ℂ) * Complex.I) := by push_cast; ring
    rw [norm_div, h1, h2]
    have hnum : ‖Complex.exp (((Real.pi * ((n + 1 : ℝ) ^ 2) * (x + h) : ℝ) : ℂ) * Complex.I) -
        Complex.exp (((Real.pi * ((n + 1 : ℝ) ^ 2) * x : ℝ) : ℂ) * Complex.I)‖ ≤ 2 := by
      calc _ ≤ ‖Complex.exp (((Real.pi * ((n + 1 : ℝ) ^ 2) * (x + h) : ℝ) : ℂ) * Complex.I)‖ +
            ‖Complex.exp (((Real.pi * ((n + 1 : ℝ) ^ 2) * x : ℝ) : ℂ) * Complex.I)‖ :=
            norm_sub_le _ _
        _ = 1 + 1 := by rw [Complex.norm_exp_ofReal_mul_I, Complex.norm_exp_ofReal_mul_I]
        _ = 2 := one_add_one_eq_two
    have hden : ‖(Real.pi : ℂ) * Complex.I * (((n + 1 : ℝ) : ℂ) ^ 2)‖ =
        Real.pi * ((n + 1 : ℝ) ^ 2) := by
      rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_I, mul_one, norm_pow,
        Complex.norm_real, Real.norm_of_nonneg Real.pi_nonneg,
        Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ n + 1)]
    rw [hden]
    calc _ ≤ 2 / (Real.pi * ((n + 1 : ℝ) ^ 2)) :=
          div_le_div_of_nonneg_right hnum (by positivity)
      _ = (2 / Real.pi) / ((n + 1 : ℝ) ^ 2) := by
          field_simp [Real.pi_ne_zero]
  have hF_int : ∀ n : ℕ, Integrable (F n) := by
    intro n
    have hcont : AEStronglyMeasurable (F n) volume := by
      refine Continuous.aestronglyMeasurable ?_
      dsimp only [F, K]
      fun_prop (disch := intro t; positivity)
    refine ((integrable_poissonKernelDeriv_norm hy).const_mul
      ((2 / Real.pi) / ((n + 1 : ℝ) ^ 2))).mono hcont (.of_forall fun h ↦ ?_)
    dsimp only [F, K]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_of_nonneg (mul_nonneg (by positivity) (abs_nonneg _)), mul_comm ((2 / Real.pi) / _)]
    exact mul_le_mul_of_nonneg_left (hnorm_diff n h) (abs_nonneg _)
  have hK_int_bound : ∫ h : ℝ, |(2 * y * h) / (Real.pi * (h ^ 2 + y ^ 2) ^ 2)| ≤ 1 / y := by
    have hint : Integrable fun h : ℝ ↦ (1 / y) * (y / (Real.pi * (h ^ 2 + y ^ 2))) :=
      (integrable_poissonKernel hy).const_mul (1 / y)
    have hmono := integral_mono (integrable_poissonKernelDeriv_norm hy) hint fun h ↦ by
      calc |(2 * y * h) / (Real.pi * (h ^ 2 + y ^ 2) ^ 2)|
          ≤ 1 / (Real.pi * (h ^ 2 + y ^ 2)) := poissonKernel_bound hy h
        _ = (1 / y) * (y / (Real.pi * (h ^ 2 + y ^ 2))) := by
            field_simp [hy.ne', Real.pi_ne_zero]
    rwa [integral_const_mul, integral_poissonKernel hy, mul_one] at hmono
  have hF_sum : Summable fun n : ℕ ↦ ∫ h : ℝ, ‖F n h‖ := by
    have h1 : Summable fun n : ℕ ↦ ((n : ℝ) ^ (2 : ℕ))⁻¹ :=
      Real.summable_nat_pow_inv.mpr one_lt_two
    have hs_inv : Summable fun n : ℕ ↦ (1 : ℝ) / ((n + 1 : ℝ) ^ 2) := by
      simpa only [Nat.cast_add, Nat.cast_one, one_div] using (summable_nat_add_iff 1).mpr h1
    have hdom : Summable fun n : ℕ ↦ ((2 / Real.pi) * (1 / y)) * (1 / ((n + 1 : ℝ) ^ 2)) :=
      hs_inv.mul_left _
    refine hdom.of_nonneg_of_le (fun n ↦ integral_nonneg fun _ ↦ norm_nonneg _) fun n ↦ ?_
    have hmono := integral_mono (hF_int n).norm
      ((integrable_poissonKernelDeriv_norm hy).const_mul ((2 / Real.pi) / ((n + 1 : ℝ) ^ 2)))
      fun h ↦ by
        dsimp only [F, K]
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_comm ((2 / Real.pi) / _)]
        exact mul_le_mul_of_nonneg_left (hnorm_diff n h) (abs_nonneg _)
    rw [integral_const_mul] at hmono
    calc ∫ h : ℝ, ‖F n h‖
        ≤ ((2 / Real.pi) / ((n + 1 : ℝ) ^ 2)) *
            ∫ h : ℝ, |(2 * y * h) / (Real.pi * (h ^ 2 + y ^ 2) ^ 2)| := hmono
      _ ≤ ((2 / Real.pi) / ((n + 1 : ℝ) ^ 2)) * (1 / y) := by gcongr
      _ = ((2 / Real.pi) * (1 / y)) * (1 / ((n + 1 : ℝ) ^ 2)) := by ring
  have htsum_eq : ∑' n : ℕ, ∫ h : ℝ, F n h = ∫ h : ℝ, ∑' n : ℕ, F n h :=
    integral_tsum_of_summable_integral_norm hF_int hF_sum
  have hpointwise : ∀ h : ℝ, ∑' n : ℕ, F n h = K h * (riemannPhi (x + h) - riemannPhi x) := by
    intro h
    rw [riemannPhi_def, riemannPhi_def, ← (summable_riemannPhi_term (x + h)).tsum_sub
      (summable_riemannPhi_term x), ← tsum_mul_left]
    refine tsum_congr fun n ↦ ?_
    dsimp only [F]
    push_cast
    rw [← sub_div]
  rw [thetaUpper_eq_one_add_two_mul_tsum hy]
  have h_lhs : (1 + 2 * ∑' n : ℕ, Complex.exp (Real.pi * Complex.I * (((n + 1 : ℝ) : ℂ) ^ 2) *
        ((x : ℂ) + Complex.I * y)) - 1) / 2 =
      ∑' n : ℕ, Complex.exp (Real.pi * Complex.I * (((n + 1 : ℝ) : ℂ) ^ 2) *
        ((x : ℂ) + Complex.I * y)) := by ring
  rw [h_lhs]
  calc ∑' n : ℕ, Complex.exp (Real.pi * Complex.I * (((n + 1 : ℝ) : ℂ) ^ 2) *
          ((x : ℂ) + Complex.I * y))
      = ∑' n : ℕ, ∫ h : ℝ, F n h := by
        refine tsum_congr fun n ↦ (integral_poissonKernelDeriv_mul_exp_sub hy n).symm
    _ = ∫ h : ℝ, ∑' n : ℕ, F n h := htsum_eq
    _ = ∫ h : ℝ, K h * (riemannPhi (x + h) - riemannPhi x) := by
        refine integral_congr_ae (.of_forall hpointwise)

private lemma eHolderQuotient_lt_ofReal_iff {f : ℝ → ℂ} {β x h ε : ℝ}
    (hε : 0 < ε) (hh : h ≠ 0) :
    eHolderQuotient f β x h < ENNReal.ofReal ε ↔ ‖f (x + h) - f x‖ < ε * |h| ^ β := by
  have habs : 0 < |h| := abs_pos.mpr hh
  have hpow : 0 < |h| ^ β := Real.rpow_pos_of_pos habs β
  have hden0 : ENNReal.ofReal (|h| ^ β) ≠ 0 := (ENNReal.ofReal_pos.mpr hpow).ne'
  have hdenT : ENNReal.ofReal (|h| ^ β) ≠ ⊤ := ENNReal.ofReal_ne_top
  rw [eHolderQuotient_def, ENNReal.div_lt_iff (Or.inl hden0) (Or.inl hdenT),
    ← ENNReal.ofReal_mul hε.le, ← ofReal_norm]
  exact ENNReal.ofReal_lt_ofReal_iff (mul_pos hε hpow)

private lemma kernel_rpow_three_quarters_le {y h : ℝ} (hy : 0 < y) :
    y * |h| * |h| ^ (3 / 4 : ℝ) ≤ y ^ (3 / 4 : ℝ) * (h ^ 2 + y ^ 2) := by
  by_cases h0 : h = 0
  · simp only [h0, abs_zero, mul_zero, Real.zero_rpow (by norm_num : (3 / 4 : ℝ) ≠ 0)]
    positivity
  have habs : 0 < |h| := abs_pos.mpr h0
  have hmul : |h| * |h| ^ (3 / 4 : ℝ) = |h| ^ (7 / 4 : ℝ) := by
    nth_rewrite 1 [← Real.rpow_one |h|]
    rw [← Real.rpow_add habs]
    norm_num
  rw [mul_assoc y |h|, hmul]
  rcases le_total |h| y with hle | hle
  · have hpow : |h| ^ (7 / 4 : ℝ) ≤ y ^ (7 / 4 : ℝ) :=
      Real.rpow_le_rpow habs.le hle (by positivity)
    have hmul_y : y * |h| ^ (7 / 4 : ℝ) ≤ y * y ^ (7 / 4 : ℝ) :=
      mul_le_mul_of_nonneg_left hpow hy.le
    have hy_pow : y * y ^ (7 / 4 : ℝ) = y ^ (3 / 4 : ℝ) * y ^ 2 := by
      nth_rewrite 1 [← Real.rpow_one y]
      rw [← Real.rpow_two y, ← Real.rpow_add hy, ← Real.rpow_add hy]
      norm_num
    calc y * |h| ^ (7 / 4 : ℝ)
        ≤ y ^ (3 / 4 : ℝ) * y ^ 2 := hmul_y.trans_eq hy_pow
      _ ≤ y ^ (3 / 4 : ℝ) * (h ^ 2 + y ^ 2) := by gcongr; linarith [sq_nonneg h]
  · have hy_pow : y ^ (1 / 4 : ℝ) ≤ |h| ^ (1 / 4 : ℝ) :=
      Real.rpow_le_rpow hy.le hle (by positivity)
    have hy_split : y = y ^ (3 / 4 : ℝ) * y ^ (1 / 4 : ℝ) := by
      rw [← Real.rpow_add hy]
      norm_num
    have hpow2 : |h| ^ (1 / 4 : ℝ) * |h| ^ (7 / 4 : ℝ) = h ^ 2 := by
      rw [← Real.rpow_add habs]
      norm_num [Real.rpow_two]
    calc y * |h| ^ (7 / 4 : ℝ)
        = y ^ (3 / 4 : ℝ) * (y ^ (1 / 4 : ℝ) * |h| ^ (7 / 4 : ℝ)) := by
          nth_rewrite 1 [hy_split]
          rw [mul_assoc]
      _ ≤ y ^ (3 / 4 : ℝ) * (|h| ^ (1 / 4 : ℝ) * |h| ^ (7 / 4 : ℝ)) := by
          gcongr
      _ = y ^ (3 / 4 : ℝ) * h ^ 2 := by rw [hpow2]
      _ ≤ y ^ (3 / 4 : ℝ) * (h ^ 2 + y ^ 2) := by gcongr; linarith [sq_nonneg y]

private lemma kernel_tail_le {y δ h : ℝ} (hδ : 0 < δ) (habs : δ ≤ |h|) :
    |h| / (h ^ 2 + y ^ 2) ^ 2 ≤ 2 / (δ * (h ^ 2 + δ ^ 2)) := by
  have h_pos : 0 < |h| := lt_of_lt_of_le hδ habs
  have hne : h ≠ 0 := abs_pos.mp h_pos
  have h_le2 : h ^ 4 ≤ (h ^ 2 + y ^ 2) ^ 2 := by
    have : (h ^ 2) ^ 2 ≤ (h ^ 2 + y ^ 2) ^ 2 := by
      gcongr
      linarith [sq_nonneg y]
    linarith [show (h ^ 2) ^ 2 = h ^ 4 by ring]
  have h_le3 : |h| * (δ * h ^ 2) ≤ |h| * (|h| * h ^ 2) := by gcongr
  have h_eq : |h| * (|h| * h ^ 2) = h ^ 4 := by
    calc |h| * (|h| * h ^ 2) = (|h| * |h|) * h ^ 2 := by ring
      _ = h ^ 2 * h ^ 2 := by rw [← sq, sq_abs]
      _ = h ^ 4 := by ring
  have h_le4 : δ * (h ^ 2 + δ ^ 2) ≤ 2 * (δ * h ^ 2) := by
    have hδsq : δ ^ 2 ≤ h ^ 2 := by nlinarith [abs_nonneg h, sq_abs h]
    nlinarith
  calc |h| / (h ^ 2 + y ^ 2) ^ 2
      ≤ |h| / h ^ 4 := div_le_div_of_nonneg_left (abs_nonneg h) (by positivity) h_le2
    _ ≤ |h| / (|h| * (δ * h ^ 2)) := by
        rw [← h_eq]
        exact div_le_div_of_nonneg_left (abs_nonneg h) (by positivity) h_le3
    _ = 1 / (δ * h ^ 2) := by
        field_simp [h_pos.ne']
    _ = 2 / (2 * (δ * h ^ 2)) := by ring
    _ ≤ 2 / (δ * (h ^ 2 + δ ^ 2)) :=
        div_le_div_of_nonneg_left two_pos.le (by positivity) h_le4

private lemma norm_thetaUpper_sub_one_div_two_le_of_local_holder {x y ε δ : ℝ}
    (hy : 0 < y) (hε : 0 < ε) (hδ : 0 < δ)
    (hsmall : ∀ h : ℝ, |h| < δ → ‖riemannPhi (x + h) - riemannPhi x‖ ≤ ε * |h| ^ (3 / 4 : ℝ)) :
    ‖(thetaUpper ((x : ℂ) + Complex.I * y) - 1) / 2‖ ≤
      2 * ε * y ^ (-(1 / 4 : ℝ)) + 16 * y / (Real.pi * δ ^ 2) := by
  let G : ℝ → ℂ := fun h ↦
    (((2 * y * h) / (Real.pi * (h ^ 2 + y ^ 2) ^ 2) : ℝ) : ℂ) * (riemannPhi (x + h) - riemannPhi x)
  have hG_int : Integrable (fun h : ℝ ↦ ‖G h‖) := by
    have hphi : ∀ h : ℝ, ‖riemannPhi (x + h) - riemannPhi x‖ ≤ 4 / Real.pi := fun h ↦ by
      calc ‖riemannPhi (x + h) - riemannPhi x‖
          ≤ ‖riemannPhi (x + h)‖ + ‖riemannPhi x‖ := norm_sub_le _ _
        _ ≤ 2 / Real.pi + 2 / Real.pi := add_le_add (norm_riemannPhi_le _) (norm_riemannPhi_le _)
        _ = 4 / Real.pi := by ring
    have hcont : AEStronglyMeasurable (fun h : ℝ ↦ ‖G h‖) volume := by
      refine (Continuous.norm ?_).aestronglyMeasurable
      dsimp only [G]
      refine Continuous.mul ?_
        ((continuous_riemannPhi.comp (continuous_const.add continuous_id)).sub continuous_const)
      refine Complex.continuous_ofReal.comp ?_
      fun_prop (disch := intro t; positivity)
    refine ((integrable_poissonKernelDeriv_norm hy).const_mul (4 / Real.pi)).mono hcont
      (.of_forall fun h ↦ ?_)
    dsimp only [G]
    rw [Real.norm_of_nonneg (norm_nonneg _), norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have hnonneg : 0 ≤ (4 / Real.pi) * |(2 * y * h) / (Real.pi * (h ^ 2 + y ^ 2) ^ 2)| := by
      positivity
    rw [Real.norm_of_nonneg hnonneg, mul_comm (4 / Real.pi)]
    exact mul_le_mul_of_nonneg_left (hphi h) (abs_nonneg _)
  let H : ℝ → ℝ := fun h ↦
    (2 * ε * y ^ (-(1 / 4 : ℝ))) * (y / (Real.pi * (h ^ 2 + y ^ 2))) +
      (16 * y / (Real.pi * δ ^ 2)) * (δ / (Real.pi * (h ^ 2 + δ ^ 2)))
  have hH_int : Integrable H :=
    ((integrable_poissonKernel hy).const_mul _).add ((integrable_poissonKernel hδ).const_mul _)
  have hG_le_H : ∀ h : ℝ, ‖G h‖ ≤ H h := by
    intro h
    dsimp only [G, H]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_div,
      abs_of_pos (by positivity : 0 < Real.pi * (h ^ 2 + y ^ 2) ^ 2),
      abs_mul, abs_mul, abs_of_pos two_pos, abs_of_pos hy]
    by_cases hh : |h| < δ
    · have h1 : (2 * y * |h|) / (Real.pi * (h ^ 2 + y ^ 2) ^ 2) *
          ‖riemannPhi (x + h) - riemannPhi x‖ ≤
          (2 * ε * y ^ (-(1 / 4 : ℝ))) * (y / (Real.pi * (h ^ 2 + y ^ 2))) := by
        have hsmall_h := hsmall h hh
        have hker := kernel_rpow_three_quarters_le hy (h := h)
        have hneg : y ^ (-(1 / 4 : ℝ)) * y = y ^ (3 / 4 : ℝ) := by
          nth_rewrite 2 [← Real.rpow_one y]
          rw [← Real.rpow_add hy]
          norm_num
        calc (2 * y * |h|) / (Real.pi * (h ^ 2 + y ^ 2) ^ 2) *
              ‖riemannPhi (x + h) - riemannPhi x‖
            ≤ (2 * y * |h|) / (Real.pi * (h ^ 2 + y ^ 2) ^ 2) * (ε * |h| ^ (3 / 4 : ℝ)) := by
              gcongr
          _ = (2 * ε) * (y * |h| * |h| ^ (3 / 4 : ℝ)) / (Real.pi * (h ^ 2 + y ^ 2) ^ 2) := by
              ring
          _ ≤ (2 * ε) * (y ^ (3 / 4 : ℝ) * (h ^ 2 + y ^ 2)) /
                (Real.pi * (h ^ 2 + y ^ 2) ^ 2) := by gcongr
          _ = (2 * ε * y ^ (-(1 / 4 : ℝ))) * (y / (Real.pi * (h ^ 2 + y ^ 2))) := by
              rw [← hneg]
              field_simp [Real.pi_ne_zero, (by positivity : h ^ 2 + y ^ 2 ≠ 0)]
      exact h1.trans (le_add_of_nonneg_right (by positivity))
    · have hδh : δ ≤ |h| := le_of_not_gt hh
      have hphi : ‖riemannPhi (x + h) - riemannPhi x‖ ≤ 4 / Real.pi := by
        calc _ ≤ ‖riemannPhi (x + h)‖ + ‖riemannPhi x‖ := norm_sub_le _ _
          _ ≤ 2 / Real.pi + 2 / Real.pi := add_le_add (norm_riemannPhi_le _) (norm_riemannPhi_le _)
          _ = 4 / Real.pi := by ring
      have htail := kernel_tail_le (y := y) hδ hδh
      have h2 : (2 * y * |h|) / (Real.pi * (h ^ 2 + y ^ 2) ^ 2) *
          ‖riemannPhi (x + h) - riemannPhi x‖ ≤
          (16 * y / (Real.pi * δ ^ 2)) * (δ / (Real.pi * (h ^ 2 + δ ^ 2))) := by
        calc (2 * y * |h|) / (Real.pi * (h ^ 2 + y ^ 2) ^ 2) *
              ‖riemannPhi (x + h) - riemannPhi x‖
            ≤ (2 * y * |h|) / (Real.pi * (h ^ 2 + y ^ 2) ^ 2) * (4 / Real.pi) := by gcongr
          _ = (8 * y / Real.pi ^ 2) * (|h| / (h ^ 2 + y ^ 2) ^ 2) := by
              field_simp [Real.pi_ne_zero]
              ring
          _ ≤ (8 * y / Real.pi ^ 2) * (2 / (δ * (h ^ 2 + δ ^ 2))) := by gcongr
          _ = (16 * y / (Real.pi * δ ^ 2)) * (δ / (Real.pi * (h ^ 2 + δ ^ 2))) := by
              field_simp [Real.pi_ne_zero, hδ.ne', (by positivity : h ^ 2 + δ ^ 2 ≠ 0)]
              ring
      exact h2.trans (le_add_of_nonneg_left (by positivity))
  rw [thetaUpper_sub_one_div_two_eq_integral hy]
  calc ‖∫ h : ℝ, G h‖
      ≤ ∫ h : ℝ, ‖G h‖ := norm_integral_le_integral_norm G
    _ ≤ ∫ h : ℝ, H h := integral_mono hG_int hH_int hG_le_H
    _ = (2 * ε * y ^ (-(1 / 4 : ℝ))) * (∫ h : ℝ, y / (Real.pi * (h ^ 2 + y ^ 2))) +
          (16 * y / (Real.pi * δ ^ 2)) * (∫ h : ℝ, δ / (Real.pi * (h ^ 2 + δ ^ 2))) := by
        dsimp only [H]
        rw [integral_add ((integrable_poissonKernel hy).const_mul _)
          ((integrable_poissonKernel hδ).const_mul _), integral_const_mul, integral_const_mul]
    _ = 2 * ε * y ^ (-(1 / 4 : ℝ)) + 16 * y / (Real.pi * δ ^ 2) := by
        rw [integral_poissonKernel hy, integral_poissonKernel hδ, mul_one, mul_one]

/-- If the `3/4`-Hölder difference quotient of `riemannPhi` at `x` has `limsup = 0` along
`nhdsWithin 0 {0}ᶜ`, then `y ^ (1 / 4) * ‖thetaUpper (x + i y)‖ → 0` as `y → 0⁺`. -/
theorem tendsto_rpow_quarter_mul_norm_thetaUpper_of_limsup_eq_zero {x : ℝ}
    (hlim :
      Filter.limsup (eHolderQuotient riemannPhi (3 / 4) x) (nhdsWithin 0 {(0 : ℝ)}ᶜ) = 0) :
    Tendsto (fun y : ℝ ↦ y ^ (1 / 4 : ℝ) * ‖thetaUpper ((x : ℂ) + Complex.I * y)‖)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  rw [Metric.tendsto_nhds]
  intro η hη
  let ε : ℝ := η / 8
  have hε : 0 < ε := by positivity
  have hev : ∀ᶠ h in nhdsWithin (0 : ℝ) {(0 : ℝ)}ᶜ,
      eHolderQuotient riemannPhi (3 / 4) x h < ENNReal.ofReal ε :=
    Filter.eventually_lt_of_limsup_lt (by rw [hlim]; exact ENNReal.ofReal_pos.mpr hε)
  have hbasis : (nhdsWithin (0 : ℝ) {(0 : ℝ)}ᶜ).HasBasis
      (fun δ : ℝ ↦ 0 < δ) (fun δ ↦ Metric.ball 0 δ ∩ {(0 : ℝ)}ᶜ) :=
    Metric.nhds_basis_ball.inf_principal _
  obtain ⟨δ, hδ, hball⟩ := hbasis.eventually_iff.mp hev
  have hsmall : ∀ h : ℝ, |h| < δ →
      ‖riemannPhi (x + h) - riemannPhi x‖ ≤ ε * |h| ^ (3 / 4 : ℝ) := by
    intro h hh
    by_cases hh0 : h = 0
    · simp [hh0]
    · have hmem : h ∈ Metric.ball 0 δ ∩ {(0 : ℝ)}ᶜ :=
        ⟨by simpa [Metric.mem_ball, dist_zero_right] using hh, hh0⟩
      exact ((eHolderQuotient_lt_ofReal_iff hε hh0).mp (hball hmem)).le
  let C : ℝ := 32 / (Real.pi * δ ^ 2)
  have hy_tend1 : Tendsto (fun y : ℝ ↦ y ^ (1 / 4 : ℝ)) (nhdsWithin 0 (Set.Ioi 0)) (𝓝 0) := by
    have hcont : ContinuousAt (fun y : ℝ ↦ y ^ (1 / 4 : ℝ)) 0 :=
      (Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 1 / 4)).continuousAt
    rw [ContinuousAt, Real.zero_rpow (by norm_num)] at hcont
    exact hcont.mono_left nhdsWithin_le_nhds
  have hy_tend2 :
      Tendsto (fun y : ℝ ↦ C * y ^ (5 / 4 : ℝ)) (nhdsWithin 0 (Set.Ioi 0)) (𝓝 0) := by
    have hcont : ContinuousAt (fun y : ℝ ↦ C * y ^ (5 / 4 : ℝ)) 0 :=
      (continuous_const.mul
        (Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 5 / 4))).continuousAt
    rw [ContinuousAt, Real.zero_rpow (by norm_num), mul_zero] at hcont
    exact hcont.mono_left nhdsWithin_le_nhds
  have hev1 : ∀ᶠ y in nhdsWithin (0 : ℝ) (Set.Ioi 0), y ^ (1 / 4 : ℝ) < η / 4 :=
    hy_tend1 (Iio_mem_nhds (by linarith))
  have hev2 : ∀ᶠ y in nhdsWithin (0 : ℝ) (Set.Ioi 0), C * y ^ (5 / 4 : ℝ) < η / 4 :=
    hy_tend2 (Iio_mem_nhds (by linarith))
  filter_upwards [self_mem_nhdsWithin, hev1, hev2] with y hy hy1 hy2
  rw [Set.mem_Ioi] at hy
  rw [Real.dist_eq, sub_zero,
    abs_of_nonneg (mul_nonneg (Real.rpow_nonneg hy.le _) (norm_nonneg _))]
  have hint_bound : ‖(thetaUpper ((x : ℂ) + Complex.I * y) - 1) / 2‖ ≤
      2 * ε * y ^ (-(1 / 4 : ℝ)) + 16 * y / (Real.pi * δ ^ 2) :=
    norm_thetaUpper_sub_one_div_two_le_of_local_holder hy hε hδ hsmall
  have htheta_norm : ‖thetaUpper ((x : ℂ) + Complex.I * y)‖ ≤
      1 + 2 * ‖(thetaUpper ((x : ℂ) + Complex.I * y) - 1) / 2‖ := by
    have heq : thetaUpper ((x : ℂ) + Complex.I * y) =
        1 + 2 * ((thetaUpper ((x : ℂ) + Complex.I * y) - 1) / 2) := by ring
    calc ‖thetaUpper ((x : ℂ) + Complex.I * y)‖
        = ‖1 + 2 * ((thetaUpper ((x : ℂ) + Complex.I * y) - 1) / 2)‖ := by nth_rewrite 1 [heq]; rfl
      _ ≤ ‖(1 : ℂ)‖ + ‖2 * ((thetaUpper ((x : ℂ) + Complex.I * y) - 1) / 2)‖ :=
          norm_add_le _ _
      _ = 1 + 2 * ‖(thetaUpper ((x : ℂ) + Complex.I * y) - 1) / 2‖ := by
          rw [norm_one, norm_mul, show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, Complex.norm_real,
            Real.norm_of_nonneg two_pos.le]
  have hpow_cancel : y ^ (1 / 4 : ℝ) * y ^ (-(1 / 4 : ℝ)) = 1 := by
    rw [← Real.rpow_add hy, add_neg_cancel, Real.rpow_zero]
  have hpow_54 : y ^ (1 / 4 : ℝ) * y = y ^ (5 / 4 : ℝ) := by
    nth_rewrite 2 [← Real.rpow_one y]
    rw [← Real.rpow_add hy]
    norm_num
  have hfinal : y ^ (1 / 4 : ℝ) * ‖thetaUpper ((x : ℂ) + Complex.I * y)‖ ≤
      y ^ (1 / 4 : ℝ) + 4 * ε + C * y ^ (5 / 4 : ℝ) := by
    calc y ^ (1 / 4 : ℝ) * ‖thetaUpper ((x : ℂ) + Complex.I * y)‖
        ≤ y ^ (1 / 4 : ℝ) *
            (1 + 2 * (2 * ε * y ^ (-(1 / 4 : ℝ)) + 16 * y / (Real.pi * δ ^ 2))) := by
          gcongr
          exact htheta_norm.trans
            (add_le_add le_rfl (mul_le_mul_of_nonneg_left hint_bound two_pos.le))
      _ = y ^ (1 / 4 : ℝ) + 4 * ε * (y ^ (1 / 4 : ℝ) * y ^ (-(1 / 4 : ℝ))) +
            (32 / (Real.pi * δ ^ 2)) * (y ^ (1 / 4 : ℝ) * y) := by ring
      _ = y ^ (1 / 4 : ℝ) + 4 * ε + C * y ^ (5 / 4 : ℝ) := by
          rw [hpow_cancel, hpow_54, mul_one]
  dsimp only [ε] at hfinal
  linarith

end PoissonBridge

end Papers.arxiv_2608_21146
