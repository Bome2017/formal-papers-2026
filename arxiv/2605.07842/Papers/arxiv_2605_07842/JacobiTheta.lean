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

public import PaperLib.Analysis.Gabor.ShiftInvariantRiesz
public import PaperLib.Analysis.MacdonaldPolynomialsAt.QPochhammer
public import Mathlib.NumberTheory.ModularForms.JacobiTheta.TwoVariable
public import Papers.arxiv_2605_07842.Transforms

import PaperLib.Analysis.QCalculus.QGauss
import PaperLib.NumberTheory.QSeries.ThetaAsymptotics

/-!
# Jacobi Theta of the Third Kind, Modular Identity, and Strip Lower Bounds

This module develops the analytic properties of the Jacobi theta function of the third kind
`ϑ₃(z, c)` and the dual multiplier `Λ(t)` for `arXiv:2605.07842` (Subsections 2.2 and 4):

1. **Definitions** (`jacobiThetaThree`, `lambdaFun`, `complexLambda`, `stripThetaConst`):
   series definition of `ϑ₃(z, c)`, the real-axis and complexified rational-Gaussian multiplier
   `Λ(z)`, and the infinite-product strip lower bound `stripThetaConst c`.
2. **Analyticity and modular transformation**: identification with Mathlib's `jacobiTheta₂`
   (`jacobiThetaThree_eq_jacobiTheta₂`), entirety on `ℂ` (`differentiable_jacobiThetaThree`),
   and Poisson modular identity (`jacobiThetaThree_modular`).
3. **Triple product, real-axis extrema, and horizontal strip bounds**: Jacobi triple product
   factorization (`jacobiThetaThree_eq_tripleProduct`), real-axis reality
   (`jacobiThetaThree_im_eq_zero`, `lambdaFun_im_eq_zero`), strict positivity
   (`jacobiThetaThree_re_pos`, `jacobiThetaThree_ne_zero_of_real`), global extrema at `π / 2` and
   `0` (`jacobiThetaThree_pi_div_two_le`, `jacobiThetaThree_le_zero`), and uniform strip positivity
   (`norm_jacobiThetaThree_strip_pos`).
4. **Explicit Gaussian periodization formulas**: `periodizationPsi_gaussian` for `φ` and
   `periodizationPsi_tensorGaussian` for `φ_ξ` on `Gabor.periodizationPsi`.

## Main declarations

* `jacobiThetaThree`, `lambdaFun`, `complexLambda`, `stripThetaConst`
* `jacobiThetaThree_modular`, `jacobiThetaThree_eq_tripleProduct`, `norm_jacobiThetaThree_strip_pos`
* `jacobiThetaThree_im_eq_zero`, `jacobiThetaThree_re_pos`, `jacobiThetaThree_ne_zero_of_real`
* `jacobiThetaThree_pi_div_two_le`, `jacobiThetaThree_le_zero`, `lambdaFun_im_eq_zero`
* `periodizationPsi_gaussian`, `periodizationPsi_tensorGaussian`

## Source correspondence

Corresponds to Section 2 (Subsection 2.2) and Section 4 of
`stlct_pr_arXiv.tex`.

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory Complex Real Set Filter
open scoped ENNReal FourierTransform InnerProductSpace ComplexConjugate

namespace Papers.arxiv_2605_07842

/-! ### Jacobi Theta of the Third Kind `ϑ₃(z, c)` and `Λ` -/

/-- Jacobi theta function of the third kind `ϑ₃(z, c) = ∑' n : ℤ, c^{n²} exp(2 n i z)`. -/
def jacobiThetaThree (z : ℂ) (c : ℝ) : ℂ :=
  ∑' n : ℤ, (c : ℂ) ^ (n.natAbs ^ 2) * Complex.exp (2 * (n : ℂ) * Complex.I * z)

theorem jacobiThetaThree_def (z : ℂ) (c : ℝ) :
    jacobiThetaThree z c =
      ∑' n : ℤ, (c : ℂ) ^ (n.natAbs ^ 2) * Complex.exp (2 * (n : ℂ) * Complex.I * z) := by rfl

@[simp, grind =]
theorem jacobiThetaThree_apply (z : ℂ) (c : ℝ) :
    jacobiThetaThree z c =
      ∑' n : ℤ, (c : ℂ) ^ (n.natAbs ^ 2) * Complex.exp (2 * (n : ℂ) * Complex.I * z) := by rfl

/-- Dual-window Fourier multiplier
`Λ(t) = exp(-π² σ² t²) / ϑ₃((β / 2) π t, exp(-β² / (8 σ²)))`. -/
def lambdaFun (σ β t : ℝ) : ℂ :=
  (Real.exp (-Real.pi ^ 2 * σ ^ 2 * t ^ 2) : ℂ) /
    jacobiThetaThree ((β / 2 * Real.pi * t : ℝ) : ℂ) (Real.exp (-β ^ 2 / (8 * σ ^ 2)))

theorem lambdaFun_def (σ β t : ℝ) :
    lambdaFun σ β t =
      (Real.exp (-Real.pi ^ 2 * σ ^ 2 * t ^ 2) : ℂ) /
        jacobiThetaThree ((β / 2 * Real.pi * t : ℝ) : ℂ) (Real.exp (-β ^ 2 / (8 * σ ^ 2))) := by
  rfl

@[simp, grind =]
theorem lambdaFun_apply (σ β t : ℝ) :
    lambdaFun σ β t =
      (Real.exp (-Real.pi ^ 2 * σ ^ 2 * t ^ 2) : ℂ) /
        jacobiThetaThree ((β / 2 * Real.pi * t : ℝ) : ℂ) (Real.exp (-β ^ 2 / (8 * σ ^ 2))) := by
  rfl

/-- Holomorphic continuation of `lambdaFun σ β` to the complex plane:
`Λ(z) = exp(-π² σ² z²) / ϑ₃((β / 2) π z, exp(-β² / (8 σ²)))`. -/
def complexLambda (σ β : ℝ) (z : ℂ) : ℂ :=
  Complex.exp (-Real.pi ^ 2 * (σ : ℂ) ^ 2 * z ^ 2) /
    jacobiThetaThree ((Real.pi * β / 2 : ℝ) * z) (Real.exp (-β ^ 2 / (8 * σ ^ 2)))

theorem complexLambda_def (σ β : ℝ) (z : ℂ) :
    complexLambda σ β z =
      Complex.exp (-Real.pi ^ 2 * (σ : ℂ) ^ 2 * z ^ 2) /
        jacobiThetaThree ((Real.pi * β / 2 : ℝ) * z) (Real.exp (-β ^ 2 / (8 * σ ^ 2))) := by rfl

@[simp, grind =]
theorem complexLambda_apply (σ β : ℝ) (z : ℂ) :
    complexLambda σ β z =
      Complex.exp (-Real.pi ^ 2 * (σ : ℂ) ^ 2 * z ^ 2) /
        jacobiThetaThree ((Real.pi * β / 2 : ℝ) * z) (Real.exp (-β ^ 2 / (8 * σ ^ 2))) := by rfl

/-- On the real axis, `complexLambda σ β (x : ℂ)` coincides with `lambdaFun σ β x`. -/
theorem complexLambda_ofReal (σ β x : ℝ) :
    complexLambda σ β (x : ℂ) = lambdaFun σ β x := by
  rw [complexLambda_apply, lambdaFun_apply]
  have h1 : -Real.pi ^ 2 * (σ : ℂ) ^ 2 * (x : ℂ) ^ 2 =
      ((-Real.pi ^ 2 * σ ^ 2 * x ^ 2 : ℝ) : ℂ) := by push_cast; ring
  have h2 : ((Real.pi * β / 2 : ℝ) : ℂ) * (x : ℂ) = ((β / 2 * Real.pi * x : ℝ) : ℂ) := by
    push_cast; ring
  rw [h1, ← Complex.ofReal_exp, h2]

private lemma cpow_natAbs_sq_eq_exp_log {c : ℝ} (hc0 : 0 < c) (n : ℤ) :
    (c : ℂ) ^ (n.natAbs ^ 2) = Complex.exp ((Real.log c : ℂ) * (n : ℂ) ^ 2) := by
  have h1 : (c : ℂ) = Complex.exp (Real.log c) := by
    rw [← Complex.ofReal_exp, Real.exp_log hc0]
  have h2 : ((n.natAbs ^ 2 : ℕ) : ℤ) = n ^ 2 := by rw [Nat.cast_pow, Int.natAbs_sq]
  have hcast : ((n.natAbs ^ 2 : ℕ) : ℂ) = (n : ℂ) ^ 2 := by
    rw [← Int.cast_natCast (n.natAbs ^ 2), h2, Int.cast_pow]
  rw [h1, ← Complex.exp_nat_mul, mul_comm, hcast]

/-- Identification of `jacobiThetaThree z c` with Mathlib's two-variable `jacobiTheta₂`. -/
theorem jacobiThetaThree_eq_jacobiTheta₂ (z : ℂ) {c : ℝ} (hc0 : 0 < c) :
    jacobiThetaThree z c =
      jacobiTheta₂ (z / Real.pi) (((-Real.log c / Real.pi : ℝ) : ℂ) * Complex.I) := by
  rw [jacobiThetaThree_apply, jacobiTheta₂]
  refine tsum_congr fun n ↦ ?_
  rw [jacobiTheta₂_term, cpow_natAbs_sq_eq_exp_log hc0 n, ← Complex.exp_add]
  congr 1; push_cast
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  field_simp [hpi]; ring_nf; simp only [Complex.I_sq]; ring

/-- Entirety of `z ↦ jacobiThetaThree z c` on `ℂ` for `0 < c < 1`. -/
@[fun_prop]
theorem differentiable_jacobiThetaThree {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) :
    Differentiable ℂ (fun z : ℂ ↦ jacobiThetaThree z c) := by
  have hlog : Real.log c < 0 := Real.log_neg hc0 hc1
  have him : 0 < (((-Real.log c / Real.pi : ℝ) : ℂ) * Complex.I).im := by
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.I_im, mul_one, Complex.ofReal_im,
      Complex.I_re, mul_zero, add_zero]
    exact div_pos (neg_pos.mpr hlog) Real.pi_pos
  have hfn : (fun z : ℂ ↦ jacobiThetaThree z c) =
      fun z : ℂ ↦ jacobiTheta₂ (z / Real.pi) (((-Real.log c / Real.pi : ℝ) : ℂ) * Complex.I) :=
    funext fun z ↦ jacobiThetaThree_eq_jacobiTheta₂ z hc0
  rw [hfn]
  intro z
  exact (differentiableAt_jacobiTheta₂_fst (z / Real.pi) him).comp z
    ((differentiableAt_id).div_const (Real.pi : ℂ))

/-- Poisson modular transformation formula for `jacobiThetaThree z c` (`0 < c < 1`):
`ϑ₃(z, c) = √(π / (-log c)) ∑' n : ℤ, exp((z + π n)² / log c)`. -/
theorem jacobiThetaThree_modular (z : ℂ) {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) :
    jacobiThetaThree z c =
      ((Real.sqrt (Real.pi / -Real.log c) : ℝ) : ℂ) *
        ∑' n : ℤ, Complex.exp ((z + Real.pi * (n : ℂ)) ^ 2 / (Real.log c : ℂ)) := by
  have hlog : Real.log c < 0 := Real.log_neg hc0 hc1
  let a : ℂ := ((-Real.log c / Real.pi : ℝ) : ℂ)
  have ha : 0 < a.re := by
    rw [Complex.ofReal_re]; exact div_pos (neg_pos.mpr hlog) Real.pi_pos
  let b : ℂ := Complex.I * z / Real.pi
  have hpoi := Complex.tsum_exp_neg_quadratic ha b
  have hlhs : jacobiThetaThree z c =
      ∑' n : ℤ, Complex.exp (-Real.pi * a * (n : ℂ) ^ 2 + 2 * Real.pi * b * (n : ℂ)) := by
    rw [jacobiThetaThree_apply]
    refine tsum_congr fun n ↦ ?_
    rw [cpow_natAbs_sq_eq_exp_log hc0 n, ← Complex.exp_add]
    congr 1; dsimp only [a, b]; push_cast
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    field_simp [hpi]
  have hsqrt : 1 / a ^ (1 / 2 : ℂ) = ((Real.sqrt (Real.pi / -Real.log c) : ℝ) : ℂ) := by
    have hpos : 0 ≤ -Real.log c / Real.pi := div_nonneg (neg_nonneg.mpr hlog.le) Real.pi_pos.le
    dsimp only [a]
    rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, ← Complex.ofReal_cpow hpos,
      ← Real.sqrt_eq_rpow, ← Complex.ofReal_one, ← Complex.ofReal_div, one_div,
      ← Real.sqrt_inv, inv_div]
  have hrhs : (∑' n : ℤ, Complex.exp (-Real.pi / a * ((n : ℂ) + Complex.I * b) ^ 2)) =
      ∑' n : ℤ, Complex.exp ((z + Real.pi * (n : ℂ)) ^ 2 / (Real.log c : ℂ)) := by
    rw [← (Equiv.neg ℤ).tsum_eq]
    refine tsum_congr fun n ↦ ?_
    congr 1; dsimp only [a, b]
    simp only [Equiv.neg_apply, Int.cast_neg]; push_cast
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have hlc : (Real.log c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hlog.ne
    have hI4 : Complex.I ^ 4 = 1 := by
      calc Complex.I ^ 4 = (Complex.I ^ 2) ^ 2 := by ring
        _ = (-1 : ℂ) ^ 2 := by rw [Complex.I_sq]
        _ = 1 := by norm_num
    field_simp [hpi, hlc]; ring_nf; simp only [Complex.I_sq, hI4]; ring
  rw [hlhs, hpoi, hsqrt, hrhs]

/-- Jacobi triple product factorization of `jacobiThetaThree z c` for `0 < c < 1`:
`ϑ₃(z, c) = (c²; c²)_\infty (-c e^{2iz}; c²)_\infty (-c e^{-2iz}; c²)_\infty`. -/
theorem jacobiThetaThree_eq_tripleProduct (z : ℂ) {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) :
    jacobiThetaThree z c =
      TauCeti.qPochhammerInf ((c ^ 2 : ℝ) : ℂ) ((c ^ 2 : ℝ) : ℂ) *
        TauCeti.qPochhammerInf (-(c : ℂ) * Complex.exp (2 * Complex.I * z)) ((c ^ 2 : ℝ) : ℂ) *
        TauCeti.qPochhammerInf (-(c : ℂ) * Complex.exp (-2 * Complex.I * z)) ((c ^ 2 : ℝ) : ℂ) := by
  have hq : ‖((c ^ 2 : ℝ) : ℂ)‖ < 1 := by
    rw [Complex.norm_real, Real.norm_of_nonneg (sq_nonneg c)]; nlinarith
  let w : ℂ := (c : ℂ) * Complex.exp (2 * Complex.I * z)
  have hw : w ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr hc0.ne') (Complex.exp_ne_zero _)
  have hjtp := QCalculus.tsum_jacobi_triple_product_pos hq hw
  have hsum : jacobiThetaThree z c =
      ∑' n : ℤ, ((c ^ 2 : ℝ) : ℂ) ^ (n * (n - 1) / 2) * w ^ n := by
    rw [jacobiThetaThree_apply]
    refine tsum_congr fun n ↦ ?_
    have hc' : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc0.ne'
    have hexp : 2 * (n * (n - 1) / 2) + n = ((n.natAbs ^ 2 : ℕ) : ℤ) := by
      obtain ⟨m, hm⟩ := (Int.even_mul_pred_self n).two_dvd
      have hn2 : ((n.natAbs ^ 2 : ℕ) : ℤ) = n ^ 2 := by rw [Nat.cast_pow, Int.natAbs_sq]
      rw [show n * (n - 1) / 2 = m by omega, hn2]; linarith
    dsimp only [w]
    rw [← zpow_natCast (c : ℂ) (n.natAbs ^ 2), ← hexp, zpow_add₀ hc',
      mul_zpow, ← Complex.exp_int_mul, ← mul_assoc]
    congr 1
    · rw [Complex.ofReal_pow, ← zpow_natCast (c : ℂ) 2, ← zpow_mul, Nat.cast_ofNat]
    · congr 1; ring
  have hquot : -((c ^ 2 : ℝ) : ℂ) / w = -(c : ℂ) * Complex.exp (-2 * Complex.I * z) := by
    dsimp only [w]
    have hc' : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc0.ne'
    rw [Complex.ofReal_pow, sq, div_mul_eq_div_div, neg_div, mul_div_cancel_right₀ _ hc',
      div_eq_mul_inv, ← Complex.exp_neg]
    congr 2; ring
  rw [hsum, hjtp, hquot]
  dsimp only [w]
  simp only [neg_mul]

/-- On the real axis `x ∈ ℝ`, `jacobiThetaThree (x : ℂ) c` is real-valued. -/
theorem jacobiThetaThree_im_eq_zero (x c : ℝ) :
    (jacobiThetaThree (x : ℂ) c).im = 0 := by
  rw [← Complex.conj_eq_iff_im, jacobiThetaThree_apply, Complex.conj_tsum,
    ← (Equiv.neg ℤ).tsum_eq]
  refine tsum_congr fun n ↦ ?_
  rw [Equiv.neg_apply, Int.natAbs_neg, map_mul, ← Complex.exp_conj]
  simp only [map_pow, Complex.conj_ofReal, map_mul, Int.cast_neg, map_neg, map_intCast,
    Complex.conj_ofNat, Complex.conj_I, neg_mul, mul_neg, neg_neg]

/-- On the real axis, `lambdaFun σ β t` is real-valued. -/
theorem lambdaFun_im_eq_zero (σ β t : ℝ) :
    (lambdaFun σ β t).im = 0 := by
  rw [← Complex.conj_eq_iff_im, lambdaFun_apply, map_div₀, Complex.conj_ofReal,
    Complex.conj_eq_iff_im.mpr (jacobiThetaThree_im_eq_zero _ _)]

private lemma tprod_le_tprod_of_nonneg {f g : ℕ → ℝ} (hf : Multipliable f) (hg : Multipliable g)
    (h0 : ∀ n, 0 ≤ f n) (hle : ∀ n, f n ≤ g n) :
    ∏' n : ℕ, f n ≤ ∏' n : ℕ, g n := by
  refine tendsto_le_of_eventuallyLE hf.hasProd hg.hasProd (Eventually.of_forall fun s ↦ ?_)
  dsimp only
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact mul_le_mul (hle a) ih (Finset.prod_nonneg fun n _ ↦ h0 n) ((h0 a).trans (hle a))

private lemma real_theta_factor_mul (c x : ℝ) (n : ℕ) :
    (1 - (-(c : ℂ) * Complex.exp (2 * Complex.I * (x : ℂ))) * ((c ^ 2 : ℝ) : ℂ) ^ n) *
      (1 - (-(c : ℂ) * Complex.exp (-2 * Complex.I * (x : ℂ))) * ((c ^ 2 : ℝ) : ℂ) ^ n) =
      ((1 + 2 * c ^ (2 * n + 1) * Real.cos (2 * x) + c ^ (4 * n + 2) : ℝ) : ℂ) := by
  have hcos : Complex.exp (2 * Complex.I * (x : ℂ)) + Complex.exp (-2 * Complex.I * (x : ℂ)) =
      ((2 * Real.cos (2 * x) : ℝ) : ℂ) := by
    have h1 := Complex.exp_ofReal_mul_I (2 * x)
    have h2 := Complex.exp_ofReal_mul_I (-(2 * x))
    rw [Real.cos_neg, Real.sin_neg] at h2
    have he1 : 2 * Complex.I * (x : ℂ) = ((2 * x : ℝ) : ℂ) * Complex.I := by push_cast; ring
    have he2 : -2 * Complex.I * (x : ℂ) = ((-(2 * x) : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [he1, he2, h1, h2]; push_cast; ring
  have hexp0 : Complex.exp (2 * Complex.I * (x : ℂ)) * Complex.exp (-2 * Complex.I * (x : ℂ)) = 1 :=
    by rw [← Complex.exp_add]; simp
  calc (1 - (-(c : ℂ) * Complex.exp (2 * Complex.I * (x : ℂ))) * ((c ^ 2 : ℝ) : ℂ) ^ n) *
        (1 - (-(c : ℂ) * Complex.exp (-2 * Complex.I * (x : ℂ))) * ((c ^ 2 : ℝ) : ℂ) ^ n)
      = 1 + (c : ℂ) * ((c ^ 2 : ℝ) : ℂ) ^ n *
          (Complex.exp (2 * Complex.I * (x : ℂ)) + Complex.exp (-2 * Complex.I * (x : ℂ))) +
          (c : ℂ) ^ 2 * (((c ^ 2 : ℝ) : ℂ) ^ n) ^ 2 *
          (Complex.exp (2 * Complex.I * (x : ℂ)) * Complex.exp (-2 * Complex.I * (x : ℂ))) := by
        ring
    _ = 1 + (c : ℂ) ^ (2 * n + 1) * ((2 * Real.cos (2 * x) : ℝ) : ℂ) +
          (c : ℂ) ^ (4 * n + 2) := by
        rw [hcos, hexp0, mul_one]; push_cast
        rw [← pow_mul, ← pow_succ', ← pow_mul, ← pow_add]; ring_nf
    _ = ((1 + 2 * c ^ (2 * n + 1) * Real.cos (2 * x) + c ^ (4 * n + 2) : ℝ) : ℂ) := by
        push_cast; ring

private lemma real_theta_factor_pos {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) (x : ℝ) (n : ℕ) :
    0 < 1 + 2 * c ^ (2 * n + 1) * Real.cos (2 * x) + c ^ (4 * n + 2) := by
  have hc_pow : c ^ (2 * n + 1) < 1 := pow_lt_one₀ hc0.le hc1 (by omega)
  have hcos : -1 ≤ Real.cos (2 * x) := Real.neg_one_le_cos (2 * x)
  have hsq : 1 + 2 * c ^ (2 * n + 1) * Real.cos (2 * x) + c ^ (4 * n + 2) ≥
      (1 - c ^ (2 * n + 1)) ^ 2 := by
    have h4 : c ^ (4 * n + 2) = (c ^ (2 * n + 1)) ^ 2 := by rw [← pow_mul]; ring_nf
    have hmul : -2 * c ^ (2 * n + 1) ≤ 2 * c ^ (2 * n + 1) * Real.cos (2 * x) := by
      nlinarith [pow_pos hc0 (2 * n + 1)]
    linarith
  have hpos : 0 < (1 - c ^ (2 * n + 1)) ^ 2 := sq_pos_of_pos (sub_pos.mpr hc_pow)
  linarith

private lemma multipliable_real_theta_factor {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) (x : ℝ) :
    Multipliable fun n : ℕ ↦ 1 + 2 * c ^ (2 * n + 1) * Real.cos (2 * x) + c ^ (4 * n + 2) := by
  have hsum : Summable fun n : ℕ ↦ ‖2 * c ^ (2 * n + 1) * Real.cos (2 * x) + c ^ (4 * n + 2)‖ := by
    have hg : Summable fun n : ℕ ↦ 3 * (c ^ 2) ^ n :=
      (summable_geometric_of_lt_one (sq_nonneg c) (by nlinarith)).mul_left 3
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hg
    rw [Real.norm_eq_abs]
    have h1 : |2 * c ^ (2 * n + 1) * Real.cos (2 * x)| ≤ 2 * (c ^ 2) ^ n := by
      rw [abs_mul, abs_mul, abs_of_pos two_pos, abs_of_pos (pow_pos hc0 _)]
      have hc2 : c ^ (2 * n + 1) ≤ (c ^ 2) ^ n := by
        rw [← pow_mul, pow_succ]
        exact mul_le_of_le_one_right (pow_nonneg hc0.le _) hc1.le
      calc 2 * c ^ (2 * n + 1) * |Real.cos (2 * x)|
          ≤ 2 * c ^ (2 * n + 1) * 1 :=
            mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (by positivity)
        _ ≤ 2 * (c ^ 2) ^ n := by linarith
    have h2 : |c ^ (4 * n + 2)| ≤ (c ^ 2) ^ n := by
      rw [abs_of_pos (pow_pos hc0 _), ← pow_mul]
      exact pow_le_pow_of_le_one hc0.le hc1.le (by omega)
    calc |2 * c ^ (2 * n + 1) * Real.cos (2 * x) + c ^ (4 * n + 2)|
        ≤ |2 * c ^ (2 * n + 1) * Real.cos (2 * x)| + |c ^ (4 * n + 2)| := abs_add_le _ _
      _ ≤ 2 * (c ^ 2) ^ n + (c ^ 2) ^ n := add_le_add h1 h2
      _ = 3 * (c ^ 2) ^ n := by ring
  simpa only [add_assoc] using multipliable_one_add_of_summable hsum

/-- Product representation of `(jacobiThetaThree (x : ℂ) c).re` for `x : ℝ` and `0 < c < 1`. -/
theorem jacobiThetaThree_re_eq_tprod (x : ℝ) {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) :
    (jacobiThetaThree (x : ℂ) c).re =
      (∏' n : ℕ, (1 - (c ^ 2) ^ (n + 1))) *
        ∏' n : ℕ, (1 + 2 * c ^ (2 * n + 1) * Real.cos (2 * x) + c ^ (4 * n + 2)) := by
  have hq : ‖((c ^ 2 : ℝ) : ℂ)‖ < 1 := by
    rw [Complex.norm_real, Real.norm_of_nonneg (sq_nonneg c)]; nlinarith
  have hqR : ‖c ^ 2‖ < 1 := by rw [Real.norm_of_nonneg (sq_nonneg c)]; nlinarith
  have hc2 : ((c ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (sq_pos_of_pos hc0).ne'
  have hm0 : Multipliable fun n : ℕ ↦ 1 - (c ^ 2) ^ (n + 1) := by
    simpa using TauCeti.multipliable_one_sub_pow_mul hqR (1 : ℝ)
  have h1 : TauCeti.qPochhammerInf ((c ^ 2 : ℝ) : ℂ) ((c ^ 2 : ℝ) : ℂ) =
      ((∏' n : ℕ, (1 - (c ^ 2) ^ (n + 1)) : ℝ) : ℂ) := by
    rw [QSeries.qPochhammerInf_self_eq_tprod hq]
    change (∏' n : ℕ, (1 - ((c ^ 2 : ℝ) : ℂ) ^ (n + 1))) =
      Complex.ofRealHom (∏' n : ℕ, (1 - (c ^ 2) ^ (n + 1)))
    rw [← (hm0.hasProd.map Complex.ofRealHom continuous_ofReal).tprod_eq]
    exact tprod_congr fun n ↦ by simp
  let w₁ : ℂ := -(c : ℂ) * Complex.exp (2 * Complex.I * (x : ℂ))
  let w₂ : ℂ := -(c : ℂ) * Complex.exp (-2 * Complex.I * (x : ℂ))
  have hm₁ : Multipliable fun n : ℕ ↦ 1 - w₁ * ((c ^ 2 : ℝ) : ℂ) ^ n := by
    have h := TauCeti.multipliable_one_sub_pow_mul hq (w₁ / ((c ^ 2 : ℝ) : ℂ))
    refine h.congr fun n ↦ ?_; rw [pow_succ, mul_assoc, mul_div_cancel₀ _ hc2, mul_comm w₁]
  have hm₂ : Multipliable fun n : ℕ ↦ 1 - w₂ * ((c ^ 2 : ℝ) : ℂ) ^ n := by
    have h := TauCeti.multipliable_one_sub_pow_mul hq (w₂ / ((c ^ 2 : ℝ) : ℂ))
    refine h.congr fun n ↦ ?_; rw [pow_succ, mul_assoc, mul_div_cancel₀ _ hc2, mul_comm w₂]
  have hm_real := multipliable_real_theta_factor hc0 hc1 x
  have h23 :
      TauCeti.qPochhammerInf w₁ ((c ^ 2 : ℝ) : ℂ) *
        TauCeti.qPochhammerInf w₂ ((c ^ 2 : ℝ) : ℂ) =
      ((∏' n : ℕ, (1 + 2 * c ^ (2 * n + 1) * Real.cos (2 * x) + c ^ (4 * n + 2)) : ℝ) : ℂ) := by
    rw [QSeries.qPochhammerInf_eq_tprod w₁ hq, QSeries.qPochhammerInf_eq_tprod w₂ hq,
      ← hm₁.tprod_mul hm₂]
    change (∏' b : ℕ, (1 - w₁ * ((c ^ 2 : ℝ) : ℂ) ^ b) * (1 - w₂ * ((c ^ 2 : ℝ) : ℂ) ^ b)) =
      Complex.ofRealHom (∏' n : ℕ, (1 + 2 * c ^ (2 * n + 1) * Real.cos (2 * x) + c ^ (4 * n + 2)))
    rw [← (hm_real.hasProd.map Complex.ofRealHom continuous_ofReal).tprod_eq]
    exact tprod_congr fun n ↦ real_theta_factor_mul c x n
  have hprod : jacobiThetaThree (x : ℂ) c =
      (((∏' n : ℕ, (1 - (c ^ 2) ^ (n + 1))) *
        ∏' n : ℕ, (1 + 2 * c ^ (2 * n + 1) * Real.cos (2 * x) + c ^ (4 * n + 2)) : ℝ) : ℂ) := by
    rw [jacobiThetaThree_eq_tripleProduct (x : ℂ) hc0 hc1, h1, mul_assoc, h23, Complex.ofReal_mul]
  rw [hprod, Complex.ofReal_re]

private lemma jacobiThetaThree_pi_div_two_pos {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) :
    0 < (jacobiThetaThree ((Real.pi / 2 : ℝ) : ℂ) c).re := by
  rw [jacobiThetaThree_re_eq_tprod (Real.pi / 2) hc0 hc1]
  have hqR : ‖c ^ 2‖ < 1 := by rw [Real.norm_of_nonneg (sq_nonneg c)]; nlinarith
  have hp1_ne : (∏' n : ℕ, (1 - (c ^ 2) ^ (n + 1))) ≠ 0 :=
    TauCeti.tprod_one_sub_pow_ne_zero hqR
  have hp1_pos : 0 < ∏' n : ℕ, (1 - (c ^ 2) ^ (n + 1)) :=
    lt_of_le_of_ne (tprod_nonneg fun n ↦
      sub_nonneg.mpr (pow_le_one₀ (sq_nonneg c) (by nlinarith))) hp1_ne.symm
  have hsq : ∀ n : ℕ, (c ^ 2) ^ (n + 1) * (c / c ^ 2) = c ^ (2 * n + 1) := by
    intro n
    have hc2 : c ^ 2 ≠ 0 := (sq_pos_of_pos hc0).ne'
    field_simp [hc2]; rw [← pow_mul]; ring_nf
  have hodd_ne : (∏' n : ℕ, (1 - (c ^ 2) ^ (n + 1) * (c / c ^ 2))) ≠ 0 := by
    refine TauCeti.tprod_one_sub_pow_mul_ne_zero hqR fun n h0 ↦ ?_
    have hlt : (c ^ 2) ^ (n + 1) * (c / c ^ 2) < 1 := by
      rw [hsq n]; exact pow_lt_one₀ hc0.le hc1 (by omega)
    linarith [sub_eq_zero.mp h0]
  have hm_odd : Multipliable fun n : ℕ ↦ 1 - (c ^ 2) ^ (n + 1) * (c / c ^ 2) :=
    TauCeti.multipliable_one_sub_pow_mul hqR (c / c ^ 2)
  have hp2_eq :
      (∏' n : ℕ, (1 + 2 * c ^ (2 * n + 1) * Real.cos (2 * (Real.pi / 2)) + c ^ (4 * n + 2))) =
        (∏' n : ℕ, (1 - (c ^ 2) ^ (n + 1) * (c / c ^ 2))) ^ 2 := by
    rw [← (hm_odd.tprod_pow 2)]
    refine tprod_congr fun n ↦ ?_
    rw [show 2 * (Real.pi / 2) = Real.pi by ring, Real.cos_pi, hsq n,
      show 4 * n + 2 = 2 * (2 * n + 1) by omega, pow_mul]
    ring
  rw [hp2_eq]
  exact mul_pos hp1_pos (sq_pos_of_ne_zero hodd_ne)

/-- Global real-axis minimum of `jacobiThetaThree`: `ϑ₃(π / 2, c) ≤ ϑ₃(x, c)` for all `x : ℝ`
and `0 < c < 1`. -/
theorem jacobiThetaThree_pi_div_two_le (x : ℝ) {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) :
    (jacobiThetaThree ((Real.pi / 2 : ℝ) : ℂ) c).re ≤ (jacobiThetaThree (x : ℂ) c).re := by
  rw [jacobiThetaThree_re_eq_tprod (Real.pi / 2) hc0 hc1, jacobiThetaThree_re_eq_tprod x hc0 hc1]
  have hp1_nonneg : 0 ≤ ∏' n : ℕ, (1 - (c ^ 2) ^ (n + 1)) :=
    tprod_nonneg fun n ↦ sub_nonneg.mpr (pow_le_one₀ (sq_nonneg c) (by nlinarith))
  refine mul_le_mul_of_nonneg_left (tprod_le_tprod_of_nonneg
    (multipliable_real_theta_factor hc0 hc1 (Real.pi / 2))
    (multipliable_real_theta_factor hc0 hc1 x)
    (fun n ↦ (real_theta_factor_pos hc0 hc1 (Real.pi / 2) n).le)
    fun n ↦ ?_) hp1_nonneg
  have hcos : Real.cos (2 * (Real.pi / 2)) ≤ Real.cos (2 * x) := by
    rw [show 2 * (Real.pi / 2) = Real.pi by ring, Real.cos_pi]
    exact Real.neg_one_le_cos (2 * x)
  have hcpow : 0 ≤ 2 * c ^ (2 * n + 1) := by positivity
  linarith [mul_le_mul_of_nonneg_left hcos hcpow]

/-- Strict positivity of `(jacobiThetaThree (x : ℂ) c).re` for all `x : ℝ` and `0 < c < 1`. -/
theorem jacobiThetaThree_re_pos (x : ℝ) {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) :
    0 < (jacobiThetaThree (x : ℂ) c).re :=
  (jacobiThetaThree_pi_div_two_pos hc0 hc1).trans_le (jacobiThetaThree_pi_div_two_le x hc0 hc1)

/-- Nonvanishing of `jacobiThetaThree (x : ℂ) c` for all `x : ℝ` and `0 < c < 1`. -/
theorem jacobiThetaThree_ne_zero_of_real (x : ℝ) {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) :
    jacobiThetaThree (x : ℂ) c ≠ 0 := by
  intro h0
  have hpos := jacobiThetaThree_re_pos x hc0 hc1
  rw [h0, Complex.zero_re] at hpos
  exact lt_irrefl 0 hpos

/-- Global real-axis maximum of `jacobiThetaThree`: `ϑ₃(x, c) ≤ ϑ₃(0, c)` for all `x : ℝ`
and `0 < c < 1`. -/
theorem jacobiThetaThree_le_zero (x : ℝ) {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) :
    (jacobiThetaThree (x : ℂ) c).re ≤ (jacobiThetaThree 0 c).re := by
  rw [jacobiThetaThree_re_eq_tprod x hc0 hc1, show (0 : ℂ) = ((0 : ℝ) : ℂ) by rfl,
    jacobiThetaThree_re_eq_tprod 0 hc0 hc1]
  have hp1_nonneg : 0 ≤ ∏' n : ℕ, (1 - (c ^ 2) ^ (n + 1)) :=
    tprod_nonneg fun n ↦ sub_nonneg.mpr (pow_le_one₀ (sq_nonneg c) (by nlinarith))
  refine mul_le_mul_of_nonneg_left (tprod_le_tprod_of_nonneg
    (multipliable_real_theta_factor hc0 hc1 x)
    (multipliable_real_theta_factor hc0 hc1 0)
    (fun n ↦ (real_theta_factor_pos hc0 hc1 x n).le)
    fun n ↦ ?_) hp1_nonneg
  have hcos : Real.cos (2 * x) ≤ Real.cos (2 * 0) := by
    rw [mul_zero, Real.cos_zero]; exact Real.cos_le_one (2 * x)
  have hcpow : 0 ≤ 2 * c ^ (2 * n + 1) := by positivity
  linarith [mul_le_mul_of_nonneg_left hcos hcpow]

/-! ### Explicit Periodization Identities for `φ` and `φ_ξ` -/

/-- Explicit theta formula for `Gabor.periodizationPsi` of the Gaussian generator `φ`:
`Ψ_β(t) = √π σ β ϑ₃(π β t, exp(-β² / (4 σ²)))`. -/
theorem periodizationPsi_gaussian {σ β : ℝ} (hσ : 0 < σ) (hβ : 0 < β) (t : ℝ) :
    Gabor.periodizationPsi (fun s : ℝ ↦ (gaussianGen σ s : ℂ)) β t =
      Real.sqrt Real.pi * σ * β *
        (jacobiThetaThree ((Real.pi * β * t : ℝ) : ℂ) (Real.exp (-β ^ 2 / (4 * σ ^ 2)))).re := by
  let c : ℝ := Real.exp (-β ^ 2 / (4 * σ ^ 2))
  have hc0 : 0 < c := Real.exp_pos _
  have hc1 : c < 1 := Real.exp_lt_one_iff.mpr (by rw [neg_div, neg_lt_zero]; positivity)
  have hmod := congrArg Complex.re
    (jacobiThetaThree_modular ((Real.pi * β * t : ℝ) : ℂ) hc0 hc1)
  have hlog : Real.log c = -β ^ 2 / (4 * σ ^ 2) := Real.log_exp _
  have hsqrt : Real.sqrt (Real.pi / -Real.log c) = 2 * Real.sqrt Real.pi * σ / β := by
    rw [hlog, neg_div, neg_neg, div_div_eq_mul_div,
      show Real.pi * (4 * σ ^ 2) / β ^ 2 = (2 * Real.sqrt Real.pi * σ / β) ^ 2 by
        rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt Real.pi_pos.le]; ring,
      Real.sqrt_sq (by positivity)]
  have hsum : (∑' n : ℤ, Complex.exp
      ((((Real.pi * β * t : ℝ) : ℂ) + Real.pi * (n : ℂ)) ^ 2 / (Real.log c : ℂ))).re =
      ∑' n : ℤ, Real.exp (-4 * Real.pi ^ 2 * σ ^ 2 * (t + n / β) ^ 2) := by
    have hterm : (fun n : ℤ ↦ Complex.exp
        ((((Real.pi * β * t : ℝ) : ℂ) + Real.pi * (n : ℂ)) ^ 2 / (Real.log c : ℂ))) =
        fun n : ℤ ↦ ((Real.exp (-4 * Real.pi ^ 2 * σ ^ 2 * (t + n / β) ^ 2) : ℝ) : ℂ) := by
      funext n; rw [Complex.ofReal_exp]; congr 1; rw [hlog]; push_cast
      have hσ' : (σ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hσ.ne'
      have hβ' : (β : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hβ.ne'
      field_simp [hσ', hβ']
    rw [hterm, ← Complex.ofReal_tsum, Complex.ofReal_re]
  rw [Complex.re_ofReal_mul, hsqrt, hsum] at hmod
  rw [Gabor.periodizationPsi_apply]
  have hpsi : (fun n : ℤ ↦ ‖𝓕 (fun s : ℝ ↦ (gaussianGen σ s : ℂ)) (t + n / β)‖ ^ 2) =
      fun n : ℤ ↦ (2 * Real.pi * σ ^ 2) *
        Real.exp (-4 * Real.pi ^ 2 * σ ^ 2 * (t + n / β) ^ 2) := by
    funext n
    rw [fourier_gaussianGen hσ, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    simp only [mul_pow, ← Real.exp_nat_mul, Nat.cast_ofNat]
    rw [Real.sq_sqrt (by positivity)]; congr 1; congr 1; ring
  rw [hpsi, tsum_mul_left, hmod, ← mul_assoc]
  congr 1; field_simp [hβ.ne']; exact (Real.sq_sqrt Real.pi_pos.le).symm

/-- Explicit theta formula for `Gabor.periodizationPsi` of the tensor Gaussian `φ_ξ`:
`Ψ_{β/2}(t) = (σ β √π / (2 √2)) exp(-ξ² / (2 σ²)) ϑ₃(π β t / 2, exp(-β² / (8 σ²)))`. -/
theorem periodizationPsi_tensorGaussian {σ β : ℝ} (hσ : 0 < σ) (hβ : 0 < β) (ξ t : ℝ) :
    Gabor.periodizationPsi (tensorProd (fun s : ℝ ↦ (gaussianGen σ s : ℂ)) ξ) (β / 2) t =
      (σ * β * Real.sqrt Real.pi / (2 * Real.sqrt 2)) * Real.exp (-ξ ^ 2 / (2 * σ ^ 2)) *
        (jacobiThetaThree ((Real.pi * β * t / 2 : ℝ) : ℂ)
          (Real.exp (-β ^ 2 / (8 * σ ^ 2)))).re := by
  let c : ℝ := Real.exp (-β ^ 2 / (8 * σ ^ 2))
  have hc0 : 0 < c := Real.exp_pos _
  have hc1 : c < 1 := Real.exp_lt_one_iff.mpr (by rw [neg_div, neg_lt_zero]; positivity)
  have hmod := congrArg Complex.re
    (jacobiThetaThree_modular ((Real.pi * β * t / 2 : ℝ) : ℂ) hc0 hc1)
  have hlog : Real.log c = -β ^ 2 / (8 * σ ^ 2) := Real.log_exp _
  have hsqrt : Real.sqrt (Real.pi / -Real.log c) =
      2 * Real.sqrt 2 * Real.sqrt Real.pi * σ / β := by
    rw [hlog, neg_div, neg_neg, div_div_eq_mul_div,
      show Real.pi * (8 * σ ^ 2) / β ^ 2 =
          (2 * Real.sqrt 2 * Real.sqrt Real.pi * σ / β) ^ 2 by
        rw [div_pow, mul_pow, mul_pow, mul_pow, Real.sq_sqrt zero_le_two,
          Real.sq_sqrt Real.pi_pos.le]; ring,
      Real.sqrt_sq (by positivity)]
  have hsum : (∑' n : ℤ, Complex.exp
      ((((Real.pi * β * t / 2 : ℝ) : ℂ) + Real.pi * (n : ℂ)) ^ 2 / (Real.log c : ℂ))).re =
      ∑' n : ℤ, Real.exp (-2 * Real.pi ^ 2 * σ ^ 2 * (t + n / (β / 2)) ^ 2) := by
    have hterm : (fun n : ℤ ↦ Complex.exp
        ((((Real.pi * β * t / 2 : ℝ) : ℂ) + Real.pi * (n : ℂ)) ^ 2 / (Real.log c : ℂ))) =
        fun n : ℤ ↦ ((Real.exp (-2 * Real.pi ^ 2 * σ ^ 2 * (t + n / (β / 2)) ^ 2) : ℝ) : ℂ) := by
      funext n; rw [Complex.ofReal_exp]; congr 1; rw [hlog]; push_cast
      have hσ' : (σ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hσ.ne'
      have hβ' : (β : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hβ.ne'
      field_simp [hσ', hβ']; ring
    rw [hterm, ← Complex.ofReal_tsum, Complex.ofReal_re]
  rw [Complex.re_ofReal_mul, hsqrt, hsum] at hmod
  rw [Gabor.periodizationPsi_apply]
  have hpsi : (fun n : ℤ ↦
      ‖𝓕 (tensorProd (fun s : ℝ ↦ (gaussianGen σ s : ℂ)) ξ) (t + n / (β / 2))‖ ^ 2) =
      fun n : ℤ ↦ (Real.pi * σ ^ 2 * Real.exp (-ξ ^ 2 / (2 * σ ^ 2))) *
        Real.exp (-2 * Real.pi ^ 2 * σ ^ 2 * (t + n / (β / 2)) ^ 2) := by
    funext n
    rw [fourier_tensorGaussian hσ ξ, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have hexp : -(Real.pi * (t + n / (β / 2)) * ξ : ℝ) * Complex.I =
        ((-(Real.pi * (t + n / (β / 2)) * ξ) : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [hexp, Complex.norm_exp_ofReal_mul_I, mul_one, sq_abs]
    simp only [mul_pow, ← Real.exp_nat_mul, Nat.cast_ofNat]
    rw [Real.sq_sqrt Real.pi_pos.le]; congr 1
    · congr 1; congr 1; ring
    · congr 1; ring
  rw [hpsi, tsum_mul_left, hmod, ← mul_assoc]
  congr 1
  have hrt2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
  field_simp [hβ.ne', hrt2]; exact (Real.sq_sqrt Real.pi_pos.le).symm

/-! ### Uniform Horizontal-Strip Nonvanishing of `ϑ₃` -/

private lemma norm_qPochhammerInf_ge_tprod_one_sub {r q : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hq0 : 0 ≤ q) (hq1 : q < 1) (w zq : ℂ) (hw : ‖w‖ ≤ r) (hzq : ‖zq‖ ≤ q) :
    ∏' n : ℕ, (1 - r * q ^ n) ≤ ‖TauCeti.qPochhammerInf w zq‖ := by
  have hqnorm : ‖zq‖ < 1 := hzq.trans_lt hq1
  rw [QSeries.qPochhammerInf_eq_tprod w hqnorm]
  have hmultiC : Multipliable fun n : ℕ ↦ 1 - w * zq ^ n := by
    have hs : Summable fun n : ℕ ↦ ‖-(w * zq ^ n)‖ := by
      simpa only [norm_neg, norm_mul, norm_pow] using
        (summable_geometric_of_lt_one (norm_nonneg _) hqnorm).mul_left ‖w‖
    simpa only [← sub_eq_add_neg] using multipliable_one_add_of_summable hs
  have hmultiR : Multipliable fun n : ℕ ↦ 1 - r * q ^ n := by
    have hs : Summable fun n : ℕ ↦ ‖-(r * q ^ n)‖ := by
      simpa only [norm_neg, norm_mul, norm_pow, Real.norm_of_nonneg hr0,
        Real.norm_of_nonneg hq0] using (summable_geometric_of_lt_one hq0 hq1).mul_left r
    simpa only [← sub_eq_add_neg] using multipliable_one_add_of_summable hs
  refine tendsto_le_of_eventuallyLE hmultiR.hasProd (hmultiC.hasProd.norm)
    (Eventually.of_forall fun s ↦ ?_)
  dsimp only
  rw [norm_prod]
  induction s using Finset.induction_on with
  | empty => simp
  | @insert n s hn ih =>
    rw [Finset.prod_insert hn, Finset.prod_insert hn]
    have h1 : q ^ n ≤ 1 := pow_le_one₀ hq0 hq1.le
    have h0n : 0 ≤ 1 - r * q ^ n := by nlinarith
    have hmul : ‖w * zq ^ n‖ ≤ r * q ^ n := by
      rw [norm_mul, norm_pow]
      exact mul_le_mul hw (pow_le_pow_left₀ (norm_nonneg _) hzq n)
        (pow_nonneg (norm_nonneg _) n) hr0
    have htri : 1 - ‖w * zq ^ n‖ ≤ ‖(1 : ℂ) - w * zq ^ n‖ := by
      simpa using norm_sub_norm_le (1 : ℂ) (w * zq ^ n)
    exact mul_le_mul (by linarith) ih (Finset.prod_nonneg fun k _ ↦ by
      have hk : q ^ k ≤ 1 := pow_le_one₀ hq0 hq1.le; nlinarith) (h0n.trans (by linarith))

/-- Uniform strip lower bound constant for `ϑ₃(z, c)` on `|z.im| ≤ -Real.log c / 4`. -/
def stripThetaConst (c : ℝ) : ℝ :=
  (∏' n : ℕ, (1 - (c ^ 2) ^ (n + 1))) *
    (∏' n : ℕ, (1 - Real.sqrt c * (c ^ 2) ^ n)) ^ 2

theorem stripThetaConst_def (c : ℝ) :
    stripThetaConst c =
      (∏' n : ℕ, (1 - (c ^ 2) ^ (n + 1))) *
        (∏' n : ℕ, (1 - Real.sqrt c * (c ^ 2) ^ n)) ^ 2 := by rfl

/-- Uniform lower bound on `‖jacobiThetaThree z c‖` on the horizontal strip
`|z.im| ≤ -Real.log c / 4` for any `0 < c < 1`. -/
theorem norm_jacobiThetaThree_strip_pos {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) :
    0 < stripThetaConst c ∧ ∀ z : ℂ, |z.im| ≤ -Real.log c / 4 →
      stripThetaConst c ≤ ‖jacobiThetaThree z c‖ := by
  let r : ℝ := Real.sqrt c
  have hr0 : 0 < r := Real.sqrt_pos.mpr hc0
  have hr1 : r < 1 := (Real.sqrt_lt' one_pos).mpr (by simpa using hc1)
  have hc2 : ‖c ^ 2‖ < 1 := by rw [Real.norm_of_nonneg (sq_nonneg c)]; nlinarith
  have hm0 : Multipliable fun n : ℕ ↦ 1 - (c ^ 2) ^ (n + 1) := by
    simpa using TauCeti.multipliable_one_sub_pow_mul hc2 (1 : ℝ)
  have hp0_ne : (∏' n : ℕ, (1 - (c ^ 2) ^ (n + 1))) ≠ 0 :=
    TauCeti.tprod_one_sub_pow_ne_zero hc2
  have hp0 : 0 < ∏' n : ℕ, (1 - (c ^ 2) ^ (n + 1)) :=
    lt_of_le_of_ne (tprod_nonneg fun n ↦
      sub_nonneg.mpr (pow_le_one₀ (sq_nonneg c) (by nlinarith))) hp0_ne.symm
  have hsq_eq (n : ℕ) : (c ^ 2) ^ (n + 1) * (r / c ^ 2) = r * (c ^ 2) ^ n := by
    have hc2_ne : c ^ 2 ≠ 0 := (sq_pos_of_pos hc0).ne'; field_simp [hc2_ne]; ring
  have hpr_ne : (∏' n : ℕ, (1 - r * (c ^ 2) ^ n)) ≠ 0 := by
    have h0 : (∏' n : ℕ, (1 - (c ^ 2) ^ (n + 1) * (r / c ^ 2))) ≠ 0 := by
      refine TauCeti.tprod_one_sub_pow_mul_ne_zero hc2 fun n hn ↦ ?_
      have h1 : (c ^ 2) ^ n ≤ 1 := pow_le_one₀ (sq_nonneg c) (by nlinarith)
      rw [hsq_eq n] at hn; nlinarith
    simpa only [hsq_eq] using h0
  have hpr : 0 < ∏' n : ℕ, (1 - r * (c ^ 2) ^ n) :=
    lt_of_le_of_ne (tprod_nonneg fun n ↦ by
      have h1 : (c ^ 2) ^ n ≤ 1 := pow_le_one₀ (sq_nonneg c) (by nlinarith); nlinarith) hpr_ne.symm
  refine ⟨by rw [stripThetaConst_def]; positivity, fun z hz ↦ ?_⟩
  rw [stripThetaConst_def, jacobiThetaThree_eq_tripleProduct z hc0 hc1, norm_mul, norm_mul]
  have hq : ‖((c ^ 2 : ℝ) : ℂ)‖ ≤ c ^ 2 := by
    rw [Complex.norm_real, Real.norm_of_nonneg (sq_nonneg c)]
  have hq' : ‖((c ^ 2 : ℝ) : ℂ)‖ < 1 := by
    rw [Complex.norm_real, Real.norm_of_nonneg (sq_nonneg c)]; nlinarith
  have hfactor0 : ∏' n : ℕ, (1 - (c ^ 2) ^ (n + 1)) =
      ‖TauCeti.qPochhammerInf ((c ^ 2 : ℝ) : ℂ) ((c ^ 2 : ℝ) : ℂ)‖ := by
    rw [QSeries.qPochhammerInf_self_eq_tprod hq']
    have hprod :
        HasProd (fun n : ℕ ↦ 1 - ((c ^ 2 : ℝ) : ℂ) ^ (n + 1))
          (Complex.ofRealHom (∏' n : ℕ, (1 - (c ^ 2) ^ (n + 1)))) := by
      convert hm0.hasProd.map Complex.ofRealHom continuous_ofReal using 1; funext n; simp
    rw [hprod.tprod_eq, Complex.ofRealHom_eq_coe, Complex.norm_real, Real.norm_of_nonneg hp0.le]
  have hw_bound (s t : ℝ) (hs : s ≤ 2 * |z.im|) :
      ‖-(c : ℂ) * Complex.exp ((s : ℂ) + (t : ℂ) * Complex.I)‖ ≤ r := by
    rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg hc0.le, Complex.exp_add,
      norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, ← Complex.ofReal_exp, Complex.norm_real,
      Real.norm_of_nonneg (Real.exp_nonneg s)]
    have hs_le : s ≤ -Real.log c / 2 := by linarith [hz]
    have hrexp : Real.exp s ≤ r⁻¹ := by
      have hr_eq : r⁻¹ = Real.exp (-Real.log c / 2) := by
        dsimp only [r]
        rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hc0.le, Real.rpow_def_of_pos hc0]
        congr 1; ring
      rw [hr_eq, Real.exp_le_exp]
      exact hs_le
    calc c * Real.exp s ≤ c * r⁻¹ := mul_le_mul_of_nonneg_left hrexp hc0.le
      _ = r := by
        dsimp only [r]
        rw [mul_inv_eq_iff_eq_mul₀ (Real.sqrt_ne_zero'.mpr hc0), Real.mul_self_sqrt hc0.le]
  have hw1 : ‖-(c : ℂ) * Complex.exp (2 * Complex.I * z)‖ ≤ r := by
    have harg : 2 * Complex.I * z =
        ((-2 * z.im : ℝ) : ℂ) + ((2 * z.re : ℝ) : ℂ) * Complex.I := by
      apply Complex.ext <;> simp [mul_comm]
    rw [harg]
    exact hw_bound (-2 * z.im) (2 * z.re) (by linarith [neg_abs_le z.im])
  have hw2 : ‖-(c : ℂ) * Complex.exp (-2 * Complex.I * z)‖ ≤ r := by
    have harg : -2 * Complex.I * z =
        ((2 * z.im : ℝ) : ℂ) + ((-2 * z.re : ℝ) : ℂ) * Complex.I := by
      apply Complex.ext <;> simp [mul_comm]
    rw [harg]
    exact hw_bound (2 * z.im) (-2 * z.re) (by linarith [le_abs_self z.im])
  have hf1 := norm_qPochhammerInf_ge_tprod_one_sub hr0.le hr1 (sq_nonneg c) (by nlinarith)
    (-(c : ℂ) * Complex.exp (2 * Complex.I * z)) ((c ^ 2 : ℝ) : ℂ) hw1 hq
  have hf2 := norm_qPochhammerInf_ge_tprod_one_sub hr0.le hr1 (sq_nonneg c) (by nlinarith)
    (-(c : ℂ) * Complex.exp (-2 * Complex.I * z)) ((c ^ 2 : ℝ) : ℂ) hw2 hq
  calc (∏' n : ℕ, (1 - (c ^ 2) ^ (n + 1))) * (∏' n : ℕ, (1 - Real.sqrt c * (c ^ 2) ^ n)) ^ 2
      = ‖TauCeti.qPochhammerInf ((c ^ 2 : ℝ) : ℂ) ((c ^ 2 : ℝ) : ℂ)‖ *
          ((∏' n : ℕ, (1 - r * (c ^ 2) ^ n)) * (∏' n : ℕ, (1 - r * (c ^ 2) ^ n))) := by
        dsimp only [r]; rw [hfactor0, sq (∏' n : ℕ, (1 - Real.sqrt c * (c ^ 2) ^ n))]
    _ ≤ ‖TauCeti.qPochhammerInf ((c ^ 2 : ℝ) : ℂ) ((c ^ 2 : ℝ) : ℂ)‖ *
          (‖TauCeti.qPochhammerInf (-(c : ℂ) * Complex.exp (2 * Complex.I * z))
              ((c ^ 2 : ℝ) : ℂ)‖ *
            ‖TauCeti.qPochhammerInf (-(c : ℂ) * Complex.exp (-2 * Complex.I * z))
              ((c ^ 2 : ℝ) : ℂ)‖) :=
        mul_le_mul_of_nonneg_left (mul_le_mul hf1 hf2 hpr.le (norm_nonneg _)) (norm_nonneg _)
    _ = _ := by ring

end Papers.arxiv_2605_07842
