module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Qihao Zhou, "Tight Stochastic Condition-Number Dependence in Nonconvex-Strongly-Concave Minimax
Optimization", arXiv:2609.30877 (v1), https://arxiv.org/abs/2609.30877. Original paper copyright
(c) 2026 Qihao Zhou, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical definitions, statements, and proofs translated and formalized in Lean 4;
no endorsement by the original author is implied. See README.md. -/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Nonconvex Zero-Chain Scalar Links and Potential

Scalar building blocks $\psi$, $\varphi$, $\varphi_0$, and $\bar\varphi$ together with the
$T$-dimensional nonconvex zero-chain potential $F_T : \mathbb{R}^T \to \mathbb{R}$ on
`EuclideanSpace ℝ (Fin T)`, proving smoothness ($C^\infty$), explicit first and second derivative
formulas, uniform scalar bounds, initial-to-infimum gap bounds, explicit gradient coordinates, and
the nonstationarity lower bound $\| \nabla F_T(u) \| > 1$ whenever $|u_T| < 1$.

## Main declarations

* `Papers.arxiv_2609_30877.chainPsi`: smooth flat-junction link function $\psi(t)$ vanishing on
  $(-\infty, 1/2]$ and equal to $\exp(1 - (2t - 1)^{-2})$ for $t > 1/2$.
* `Papers.arxiv_2609_30877.chainPhi0`, `Papers.arxiv_2609_30877.chainPhi`,
  `Papers.arxiv_2609_30877.chainBarPhi`:
  scaled Gaussian cumulative link $\varphi(t) = \sqrt{e} \int_{-\infty}^t e^{-s^2/2}\,\mathrm{d}s$,
  its midpoint value $\varphi_0 = \sqrt{\pi e / 2}$, and odd centered shift
  $\bar\varphi(t) = \varphi(t) - \varphi_0$.
* `Papers.arxiv_2609_30877.chainF`, `Papers.arxiv_2609_30877.chainFGrad`: the $T$-coordinate
  nonconvex chain
  potential $F_T(u)$ and its explicit gradient vector $\nabla F_T(u)$ in
  `EuclideanSpace ℝ (Fin T)`.
* `Papers.arxiv_2609_30877.contDiff_chainPsi`, `Papers.arxiv_2609_30877.contDiff_chainPhi`,
  `Papers.arxiv_2609_30877.contDiff_chainF`: infinite differentiability ($C^\infty$) of $\psi$,
  $\varphi$, and $F_T$.
* `Papers.arxiv_2609_30877.deriv_chainPsi_le`,
  `Papers.arxiv_2609_30877.abs_deriv_deriv_chainPsi_le`,
  `Papers.arxiv_2609_30877.deriv_chainPhi_le`,
  `Papers.arxiv_2609_30877.abs_deriv_deriv_chainPhi_le`: sharp and
  numerical derivative bounds on $\psi$ and $\varphi$.
* `Papers.arxiv_2609_30877.chainF_zero_sub_inf_le`,
  `Papers.arxiv_2609_30877.hasGradientAt_chainF`,
  `Papers.arxiv_2609_30877.one_lt_norm_gradient_chainF`: function-value gap bound
  $F_T(0) - \inf_u F_T(u) \le 12 T$, gradient formula, and large-gradient certificate
  $|u_T| < 1 \implies \|\nabla F_T(u)\| > 1$.

## Source correspondence

* `\label{eq:scalar}` (`main.tex`, lines 286–294):
  `Papers.arxiv_2609_30877.chainPsi`, `Papers.arxiv_2609_30877.chainPhi0`,
  `Papers.arxiv_2609_30877.chainPhi`,
  `Papers.arxiv_2609_30877.chainBarPhi`,
  `Papers.arxiv_2609_30877.chainPhi_eq_sqrt_exp_mul_integral_Iic`.
* `\label{eq:chain}` (`main.tex`, lines 295–299):
  `Papers.arxiv_2609_30877.chainF`, `Papers.arxiv_2609_30877.chainF_of_pos`,
  `Papers.arxiv_2609_30877.chainF_succ`,
  `Papers.arxiv_2609_30877.chainPsi_one`.
* `\label{lem:basic}` and `\label{eq:chain-gradient}` (`main.tex`, lines 302–314), proved in
  `\label{app:basic}` (`main.tex`, lines 573–615):
  `Papers.arxiv_2609_30877.contDiff_chainPsi`, `Papers.arxiv_2609_30877.contDiff_chainPhi`,
  `Papers.arxiv_2609_30877.contDiff_chainF`, `Papers.arxiv_2609_30877.chainPsi_of_le`,
  `Papers.arxiv_2609_30877.deriv_chainPsi_of_le`, `Papers.arxiv_2609_30877.chainPsi_nonneg`,
  `Papers.arxiv_2609_30877.chainPsi_lt_exp_one`,
  `Papers.arxiv_2609_30877.deriv_chainPsi_nonneg`,
  `Papers.arxiv_2609_30877.deriv_chainPsi_le`, `Papers.arxiv_2609_30877.deriv_chainPsi_lt`,
  `Papers.arxiv_2609_30877.abs_deriv_deriv_chainPsi_le`, `Papers.arxiv_2609_30877.chainPhi_pos`,
  `Papers.arxiv_2609_30877.chainPhi_lt`, `Papers.arxiv_2609_30877.deriv_chainPhi`,
  `Papers.arxiv_2609_30877.deriv_deriv_chainPhi`, `Papers.arxiv_2609_30877.deriv_chainPhi_pos`,
  `Papers.arxiv_2609_30877.deriv_chainPhi_le`,
  `Papers.arxiv_2609_30877.abs_deriv_deriv_chainPhi_le`,
  `Papers.arxiv_2609_30877.chainBarPhi_neg`, `Papers.arxiv_2609_30877.abs_chainBarPhi_lt`,
  `Papers.arxiv_2609_30877.chainF_zero`, `Papers.arxiv_2609_30877.chainF_gt_neg_twelve_mul`,
  `Papers.arxiv_2609_30877.bddBelow_range_chainF`,
  `Papers.arxiv_2609_30877.chainF_zero_sub_inf_le`,
  `Papers.arxiv_2609_30877.hasGradientAt_chainF`,
  `Papers.arxiv_2609_30877.one_lt_norm_gradient_chainF`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Polynomial Real
open scoped ContDiff Real Topology InnerProductSpace

namespace Papers.arxiv_2609_30877

/-! ### Scalar transition link $\psi$ -/

/-- The smooth scalar link function $\psi : \mathbb{R} \to \mathbb{R}$ equal to $0$ for
$t \le 1/2$ and $\exp(1 - (2t - 1)^{-2})$ for $t > 1/2$. -/
def chainPsi (t : ℝ) : ℝ :=
  if t ≤ 1 / 2 then 0 else Real.exp (1 - (2 * t - 1) ^ (-2 : ℤ))

/-- Explicit piecewise definition of `chainPsi`. -/
theorem chainPsi_def (t : ℝ) :
    chainPsi t = if t ≤ 1 / 2 then 0 else Real.exp (1 - (2 * t - 1) ^ (-2 : ℤ)) :=
  rfl

/-- `chainPsi t` vanishes for every $t \le 1/2$. -/
theorem chainPsi_of_le {t : ℝ} (ht : t ≤ 1 / 2) : chainPsi t = 0 := by
  simp only [chainPsi_def, ht, ↓reduceIte]

/-- For $t > 1/2$, `chainPsi t = exp (1 - (2 * t - 1) ^ (-2 : ℤ))`. -/
theorem chainPsi_of_gt {t : ℝ} (ht : 1 / 2 < t) :
    chainPsi t = Real.exp (1 - (2 * t - 1) ^ (-2 : ℤ)) := by
  simp only [chainPsi_def, not_le.mpr ht, ↓reduceIte]

/-- For $t > 1/2$, `chainPsi t = exp (1 - ((2 * t - 1) ^ 2)⁻¹)`. -/
theorem chainPsi_of_gt_sq {t : ℝ} (ht : 1 / 2 < t) :
    chainPsi t = Real.exp (1 - ((2 * t - 1) ^ 2)⁻¹) := by
  rw [chainPsi_of_gt ht, zpow_neg, zpow_ofNat]

@[simp, grind =]
theorem chainPsi_zero : chainPsi 0 = 0 :=
  chainPsi_of_le (by norm_num)

@[grind =]
theorem chainPsi_half : chainPsi (1 / 2) = 0 :=
  chainPsi_of_le le_rfl

/-- Normalization $\psi(1) = 1$. -/
@[simp, grind =]
theorem chainPsi_one : chainPsi 1 = 1 := by
  rw [chainPsi_of_gt (by norm_num)]
  norm_num

/-- `chainPsi t` is strictly positive for $t > 1/2$. -/
theorem chainPsi_pos {t : ℝ} (ht : 1 / 2 < t) : 0 < chainPsi t := by
  rw [chainPsi_of_gt ht]
  exact Real.exp_pos _

/-- `chainPsi` is everywhere nonnegative: $0 \le \psi(t)$. -/
theorem chainPsi_nonneg (t : ℝ) : 0 ≤ chainPsi t := by
  rcases le_or_gt t (1 / 2) with ht | ht
  · rw [chainPsi_of_le ht]
  · exact (chainPsi_pos ht).le

@[simp, grind =]
theorem chainPsi_eq_zero_iff {t : ℝ} : chainPsi t = 0 ↔ t ≤ 1 / 2 :=
  ⟨fun h ↦ not_lt.mp fun ht ↦ (chainPsi_pos ht).ne' h, chainPsi_of_le⟩

/-- `chainPsi` is strictly bounded above by $e$: $\psi(t) < e$ for all $t \in \mathbb{R}$. -/
theorem chainPsi_lt_exp_one (t : ℝ) : chainPsi t < Real.exp 1 := by
  rcases le_or_gt t (1 / 2) with ht | ht
  · rw [chainPsi_of_le ht]
    exact Real.exp_pos 1
  · rw [chainPsi_of_gt_sq ht]
    have hs : 0 < ((2 * t - 1) ^ 2)⁻¹ := inv_pos.mpr (sq_pos_of_pos (by linarith))
    exact Real.exp_lt_exp.mpr (by linarith)

/-- `chainPsi` is monotone nondecreasing on $\mathbb{R}$. -/
theorem chainPsi_monotone : Monotone chainPsi := by
  intro a b hab
  rcases le_or_gt a (1 / 2) with ha | ha
  · rw [chainPsi_of_le ha]
    exact chainPsi_nonneg b
  · have hb : 1 / 2 < b := ha.trans_le hab
    rw [chainPsi_of_gt_sq ha, chainPsi_of_gt_sq hb]
    apply Real.exp_le_exp.mpr
    have hsa : 0 < 2 * a - 1 := by linarith
    have hsq : (2 * a - 1) ^ 2 ≤ (2 * b - 1) ^ 2 := by nlinarith
    linarith [inv_anti₀ (sq_pos_of_pos hsa) hsq]

/-- Whenever $|t| \ge 1$, $\psi(t) + \psi(-t) \ge 1$. -/
theorem one_le_chainPsi_add_chainPsi_neg {t : ℝ} (ht : 1 ≤ |t|) :
    1 ≤ chainPsi t + chainPsi (-t) := by
  rcases le_abs.mp ht with h | h
  · have h1 : 1 ≤ chainPsi t := chainPsi_one ▸ chainPsi_monotone h
    linarith [chainPsi_nonneg (-t)]
  · have h1 : 1 ≤ chainPsi (-t) := chainPsi_one ▸ chainPsi_monotone h
    linarith [chainPsi_nonneg t]

/-- At any $t \in \mathbb{R}$, at least one of $\psi(t)$ and $\psi(-t)$ vanishes. -/
theorem chainPsi_eq_zero_or_neg_eq_zero (t : ℝ) : chainPsi t = 0 ∨ chainPsi (-t) = 0 := by
  rcases le_or_gt t (1 / 2) with ht | ht
  · exact Or.inl (chainPsi_of_le ht)
  · exact Or.inr (chainPsi_of_le (by linarith))

/-! ### Smoothness and derivatives of $\psi$ -/

private def expNegInvSq (s : ℝ) : ℝ :=
  if s ≤ 0 then 0 else Real.exp (-(s ^ 2)⁻¹)

private lemma expNegInvSq_of_nonpos {s : ℝ} (hs : s ≤ 0) : expNegInvSq s = 0 := by
  simp [expNegInvSq, hs]

private lemma expNegInvSq_of_pos {s : ℝ} (hs : 0 < s) :
    expNegInvSq s = Real.exp (-(s ^ 2)⁻¹) := by
  simp [expNegInvSq, not_le.mpr hs]

private lemma expNegInvSq_nonneg (s : ℝ) : 0 ≤ expNegInvSq s := by
  rcases le_or_gt s 0 with hs | hs
  · rw [expNegInvSq_of_nonpos hs]
  · rw [expNegInvSq_of_pos hs]
    exact (Real.exp_pos _).le

private lemma expNegInvSq_le_expNegInvGlue {s : ℝ} (hs : s ≤ 1) :
    expNegInvSq s ≤ expNegInvGlue s := by
  rcases le_or_gt s 0 with hs0 | hs0
  · rw [expNegInvSq_of_nonpos hs0, expNegInvGlue.zero_of_nonpos hs0]
  · rw [expNegInvSq_of_pos hs0, expNegInvGlue]
    simp only [not_le.mpr hs0, ↓reduceIte]
    apply Real.exp_le_exp.mpr
    have hsq : s ^ 2 ≤ s := by nlinarith
    linarith [inv_anti₀ (sq_pos_of_pos hs0) hsq]

private lemma tendsto_polynomial_inv_mul_expNegInvSq_zero (p : ℝ[X]) :
    Tendsto (fun s ↦ p.eval s⁻¹ * expNegInvSq s) (𝓝 0) (𝓝 0) := by
  have hnorm : Tendsto (fun x ↦ ‖p.eval x⁻¹ * expNegInvGlue x‖) (𝓝 0) (𝓝 0) := by
    simpa using (expNegInvGlue.tendsto_polynomial_inv_mul_zero p).norm
  refine squeeze_zero_norm' ?_ hnorm
  filter_upwards [Iio_mem_nhds zero_lt_one] with s hs
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul,
    abs_of_nonneg (expNegInvSq_nonneg s), abs_of_nonneg (expNegInvGlue.nonneg s)]
  exact mul_le_mul_of_nonneg_left (expNegInvSq_le_expNegInvGlue hs.le) (abs_nonneg _)

private lemma hasDerivAt_polynomial_eval_inv_mul_expNegInvSq (p : ℝ[X]) (s : ℝ) :
    HasDerivAt (fun x ↦ p.eval x⁻¹ * expNegInvSq x)
      ((Polynomial.X ^ 2 * (2 * Polynomial.X * p - Polynomial.derivative p)).eval s⁻¹ *
        expNegInvSq s) s := by
  rcases lt_trichotomy s 0 with hs | rfl | hs
  · rw [expNegInvSq_of_nonpos hs.le, mul_zero]
    refine (hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [gt_mem_nhds hs] with y hy
    rw [expNegInvSq_of_nonpos hy.le, mul_zero]
  · rw [expNegInvSq_of_nonpos le_rfl, mul_zero, hasDerivAt_iff_tendsto_slope]
    refine ((tendsto_polynomial_inv_mul_expNegInvSq_zero (p * Polynomial.X)).mono_left
      inf_le_left).congr fun x ↦ ?_
    simp [slope_def_field, div_eq_mul_inv, expNegInvSq_of_nonpos le_rfl]
    ring
  · have hinv : HasDerivAt (fun y : ℝ ↦ y⁻¹) (-(s ^ 2)⁻¹) s := hasDerivAt_inv hs.ne'
    have hp : HasDerivAt (fun y : ℝ ↦ p.eval y⁻¹)
        ((Polynomial.derivative p).eval s⁻¹ * -(s ^ 2)⁻¹) s :=
      (p.hasDerivAt s⁻¹).comp s hinv
    have hpow : HasDerivAt (fun y : ℝ ↦ -(y⁻¹ ^ 2)) (-(2 * s⁻¹ ^ 1 * -(s ^ 2)⁻¹)) s :=
      (hinv.pow 2).neg
    have hexp : HasDerivAt (fun y : ℝ ↦ Real.exp (-(y⁻¹ ^ 2)))
        (Real.exp (-(s⁻¹ ^ 2)) * -(2 * s⁻¹ ^ 1 * -(s ^ 2)⁻¹)) s :=
      hpow.exp
    have hmul := hp.mul hexp
    refine (hmul.congr_of_eventuallyEq ?_).congr_deriv ?_
    · filter_upwards [lt_mem_nhds hs] with y hy
      simp [expNegInvSq_of_pos hy, inv_pow]
    · simp [expNegInvSq_of_pos hs, inv_pow]
      ring

private lemma differentiable_polynomial_eval_inv_mul_expNegInvSq (p : ℝ[X]) :
    Differentiable ℝ (fun x ↦ p.eval x⁻¹ * expNegInvSq x) :=
  fun s ↦ (hasDerivAt_polynomial_eval_inv_mul_expNegInvSq p s).differentiableAt

private lemma contDiff_polynomial_eval_inv_mul_expNegInvSq {n : ℕ∞} (p : ℝ[X]) :
    ContDiff ℝ n (fun x ↦ p.eval x⁻¹ * expNegInvSq x) := by
  apply contDiff_all_iff_nat.2 (fun m ↦ ?_) n
  induction m generalizing p with
  | zero =>
    exact contDiff_zero.2 (differentiable_polynomial_eval_inv_mul_expNegInvSq p).continuous
  | succ m ihm =>
    rw [show ((m + 1 : ℕ) : ℕ∞ω) = m + 1 from rfl]
    refine contDiff_succ_iff_deriv.2
      ⟨differentiable_polynomial_eval_inv_mul_expNegInvSq p, by simp, ?_⟩
    convert! ihm (Polynomial.X ^ 2 * (2 * Polynomial.X * p - Polynomial.derivative p)) using 2
    exact (hasDerivAt_polynomial_eval_inv_mul_expNegInvSq p _).deriv

private lemma contDiff_expNegInvSq {n : ℕ∞} : ContDiff ℝ n expNegInvSq := by
  simpa using contDiff_polynomial_eval_inv_mul_expNegInvSq (n := n) 1

private lemma chainPsi_eq_exp_mul_expNegInvSq (t : ℝ) :
    chainPsi t = Real.exp 1 * expNegInvSq (2 * t - 1) := by
  rcases le_or_gt t (1 / 2) with ht | ht
  · rw [chainPsi_of_le ht, expNegInvSq_of_nonpos (by linarith), mul_zero]
  · rw [chainPsi_of_gt_sq ht, expNegInvSq_of_pos (by linarith), ← Real.exp_add, sub_eq_add_neg]

/-- `chainPsi` is $C^n$ on $\mathbb{R}$ for every $n \in \mathbb{N} \cup \{\infty\}$. -/
@[fun_prop]
theorem contDiff_chainPsi_nat_infty {n : ℕ∞} : ContDiff ℝ n chainPsi := by
  have hfun : chainPsi = fun t : ℝ ↦ Real.exp 1 * expNegInvSq (2 * t - 1) :=
    funext chainPsi_eq_exp_mul_expNegInvSq
  rw [hfun]
  exact contDiff_const.mul
    (contDiff_expNegInvSq.comp ((contDiff_const.mul contDiff_id).sub contDiff_const))

/-- `chainPsi` is infinitely differentiable ($C^\infty$) on $\mathbb{R}$. -/
theorem contDiff_chainPsi : ContDiff ℝ ∞ chainPsi :=
  contDiff_chainPsi_nat_infty

/-- `chainPsi` is differentiable everywhere on $\mathbb{R}$. -/
@[fun_prop]
theorem differentiable_chainPsi : Differentiable ℝ chainPsi :=
  contDiff_chainPsi.differentiable (by simp)

/-- Pointwise derivative of `chainPsi` across all $t \in \mathbb{R}$. -/
theorem hasDerivAt_chainPsi (t : ℝ) :
    HasDerivAt chainPsi (if t ≤ 1 / 2 then 0 else 4 * chainPsi t / (2 * t - 1) ^ 3) t := by
  have hp := hasDerivAt_polynomial_eval_inv_mul_expNegInvSq 1 (2 * t - 1)
  have hlin : HasDerivAt (fun x : ℝ ↦ 2 * x - 1) 2 t := by
    have h1 := ((hasDerivAt_id' t).const_mul (2 : ℝ)).sub_const 1
    exact h1.congr_deriv (by ring)
  have hcomp := (hp.comp t hlin).const_mul (Real.exp 1)
  refine (hcomp.congr_of_eventuallyEq ?_).congr_deriv ?_
  · exact Eventually.of_forall fun x ↦ by simp [chainPsi_eq_exp_mul_expNegInvSq]
  · rcases le_or_gt t (1 / 2) with ht | ht
    · simp only [ht, ↓reduceIte, expNegInvSq_of_nonpos (by linarith : 2 * t - 1 ≤ 0)]
      ring
    · simp only [not_le.mpr ht, ↓reduceIte, chainPsi_eq_exp_mul_expNegInvSq,
        Polynomial.derivative_one, sub_zero, mul_one, eval_mul, eval_pow, eval_X, eval_ofNat]
      have hs : 2 * t - 1 ≠ 0 := by linarith
      field_simp
      ring

/-- Explicit piecewise formula for $\psi'(t)$ on $\mathbb{R}$. -/
theorem deriv_chainPsi_eq (t : ℝ) :
    deriv chainPsi t = if t ≤ 1 / 2 then 0 else 4 * chainPsi t / (2 * t - 1) ^ 3 :=
  (hasDerivAt_chainPsi t).deriv

/-- $\psi'(t) = 0$ for all $t \le 1/2$. -/
theorem deriv_chainPsi_of_le {t : ℝ} (ht : t ≤ 1 / 2) : deriv chainPsi t = 0 := by
  simp only [deriv_chainPsi_eq, ht, ↓reduceIte]

/-- For $t > 1/2$, $\psi'(t) = 4 \psi(t) / (2t - 1)^3$. -/
theorem deriv_chainPsi_of_gt {t : ℝ} (ht : 1 / 2 < t) :
    deriv chainPsi t = 4 * chainPsi t / (2 * t - 1) ^ 3 := by
  simp only [deriv_chainPsi_eq, not_le.mpr ht, ↓reduceIte]

@[simp, grind =]
theorem deriv_chainPsi_zero : deriv chainPsi 0 = 0 :=
  deriv_chainPsi_of_le (by norm_num)

/-- $\psi'(t) \ge 0$ for every $t \in \mathbb{R}$. -/
theorem deriv_chainPsi_nonneg (t : ℝ) : 0 ≤ deriv chainPsi t := by
  rcases le_or_gt t (1 / 2) with ht | ht
  · rw [deriv_chainPsi_of_le ht]
  · rw [deriv_chainPsi_of_gt ht]
    have hs : 0 < 2 * t - 1 := by linarith
    have hpsi : 0 ≤ chainPsi t := chainPsi_nonneg t
    positivity

/-- At any $t \in \mathbb{R}$, at least one of $\psi'(t)$ and $\psi'(-t)$ vanishes. -/
theorem deriv_chainPsi_eq_zero_or_neg_eq_zero (t : ℝ) :
    deriv chainPsi t = 0 ∨ deriv chainPsi (-t) = 0 := by
  rcases le_or_gt t (1 / 2) with ht | ht
  · exact Or.inl (deriv_chainPsi_of_le ht)
  · exact Or.inr (deriv_chainPsi_of_le (by linarith))

/-- Sharp upper bound $\psi'(t) \le \sqrt{54 / e}$ for all $t \in \mathbb{R}$. -/
theorem deriv_chainPsi_le (t : ℝ) : deriv chainPsi t ≤ √(54 / Real.exp 1) := by
  rcases le_or_gt t (1 / 2) with ht | ht
  · rw [deriv_chainPsi_of_le ht]
    exact Real.sqrt_nonneg _
  · apply Real.le_sqrt_of_sq_le
    rw [deriv_chainPsi_of_gt ht, chainPsi_of_gt_sq ht]
    set s : ℝ := 2 * t - 1
    have hs : 0 < s := by linarith
    set u : ℝ := 2 / (3 * s ^ 2)
    have hu_pos : 0 < u := by positivity
    have hue : u * Real.exp (1 - u) ≤ 1 := by
      have h1 : u ≤ Real.exp (u - 1) := by linarith [Real.add_one_le_exp (u - 1)]
      calc u * Real.exp (1 - u)
          ≤ Real.exp (u - 1) * Real.exp (1 - u) :=
            mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
        _ = Real.exp ((u - 1) + (1 - u)) := (Real.exp_add _ _).symm
        _ = 1 := by norm_num
    have hue_nonneg : 0 ≤ u * Real.exp (1 - u) := mul_nonneg hu_pos.le (Real.exp_pos _).le
    have hcube : (u * Real.exp (1 - u)) ^ 3 ≤ 1 := by
      nlinarith [sq_nonneg (u * Real.exp (1 - u))]
    have hid : (4 * Real.exp (1 - (s ^ 2)⁻¹) / s ^ 3) ^ 2 =
        (54 / Real.exp 1) * (u * Real.exp (1 - u)) ^ 3 := by
      have hexp : Real.exp (1 - (s ^ 2)⁻¹) ^ 2 =
          (Real.exp (1 - u)) ^ 3 / Real.exp 1 := by
        rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_sub]
        congr 1
        have hs2 : s ^ 2 ≠ 0 := (sq_pos_of_pos hs).ne'
        dsimp [u]
        field_simp
        ring
      rw [div_pow, mul_pow, hexp]
      have hs2 : s ≠ 0 := hs.ne'
      have he1 : Real.exp 1 ≠ 0 := (Real.exp_pos 1).ne'
      dsimp [u]
      field_simp
      ring
    rw [hid]
    exact mul_le_of_le_one_right (by positivity) hcube

/-- Numerical upper bound $\psi'(t) < 4.46$ for all $t \in \mathbb{R}$. -/
theorem deriv_chainPsi_lt (t : ℝ) : deriv chainPsi t < 4.46 := by
  refine (deriv_chainPsi_le t).trans_lt ?_
  rw [Real.sqrt_lt' (by norm_num)]
  rw [div_lt_iff₀ (Real.exp_pos 1)]
  linarith [Real.exp_one_gt_d9]

/-- Pointwise second derivative of `chainPsi` across all $t \in \mathbb{R}$. -/
theorem hasDerivAt_deriv_chainPsi (t : ℝ) :
    HasDerivAt (deriv chainPsi)
      (if t ≤ 1 / 2 then 0
       else 8 * chainPsi t * (2 - 3 * (2 * t - 1) ^ 2) / (2 * t - 1) ^ 6) t := by
  have hp := hasDerivAt_polynomial_eval_inv_mul_expNegInvSq (4 * Polynomial.X ^ 3) (2 * t - 1)
  have hlin : HasDerivAt (fun x : ℝ ↦ 2 * x - 1) 2 t := by
    have h1 := ((hasDerivAt_id' t).const_mul (2 : ℝ)).sub_const 1
    exact h1.congr_deriv (by ring)
  have hcomp := (hp.comp t hlin).const_mul (Real.exp 1)
  refine (hcomp.congr_of_eventuallyEq ?_).congr_deriv ?_
  · refine Eventually.of_forall fun x ↦ ?_
    dsimp only [Function.comp_def]
    rcases le_or_gt x (1 / 2) with hx | hx
    · rw [deriv_chainPsi_of_le hx, expNegInvSq_of_nonpos (by linarith), mul_zero, mul_zero]
    · rw [deriv_chainPsi_of_gt hx, chainPsi_eq_exp_mul_expNegInvSq]
      simp only [eval_mul, eval_ofNat, eval_pow, eval_X, div_eq_mul_inv, inv_pow]
      ring
  · rcases le_or_gt t (1 / 2) with ht | ht
    · simp only [ht, ↓reduceIte, expNegInvSq_of_nonpos (by linarith : 2 * t - 1 ≤ 0)]
      ring
    · simp only [not_le.mpr ht, ↓reduceIte, chainPsi_eq_exp_mul_expNegInvSq,
        Polynomial.derivative_mul, Polynomial.derivative_ofNat, zero_mul,
        Polynomial.derivative_X_pow, Nat.cast_ofNat, zero_add, eval_mul, eval_sub,
        eval_pow, eval_X, eval_ofNat, eval_C]
      have hs : 2 * t - 1 ≠ 0 := by linarith
      rw [show (3 : ℕ) - 1 = 2 from rfl]
      field_simp
      ring

/-- Explicit piecewise formula for $\psi''(t)$ on $\mathbb{R}$. -/
theorem deriv_deriv_chainPsi_eq (t : ℝ) :
    deriv (deriv chainPsi) t =
      if t ≤ 1 / 2 then 0
      else 8 * chainPsi t * (2 - 3 * (2 * t - 1) ^ 2) / (2 * t - 1) ^ 6 :=
  (hasDerivAt_deriv_chainPsi t).deriv

/-- $\psi''(t) = 0$ for all $t \le 1/2$. -/
theorem deriv_deriv_chainPsi_of_le {t : ℝ} (ht : t ≤ 1 / 2) :
    deriv (deriv chainPsi) t = 0 := by
  simp only [deriv_deriv_chainPsi_eq, ht, ↓reduceIte]

/-- For $t > 1/2$, $\psi''(t) = 8 \psi(t) (2 - 3 (2t - 1)^2) / (2t - 1)^6$. -/
theorem deriv_deriv_chainPsi_of_gt {t : ℝ} (ht : 1 / 2 < t) :
    deriv (deriv chainPsi) t =
      8 * chainPsi t * (2 - 3 * (2 * t - 1) ^ 2) / (2 * t - 1) ^ 6 := by
  simp only [deriv_deriv_chainPsi_eq, not_le.mpr ht, ↓reduceIte]

@[simp, grind =]
theorem deriv_deriv_chainPsi_zero : deriv (deriv chainPsi) 0 = 0 :=
  deriv_deriv_chainPsi_of_le (by norm_num)

/-- At any $t \in \mathbb{R}$, at least one of $\psi''(t)$ and $\psi''(-t)$ vanishes. -/
theorem deriv_deriv_chainPsi_eq_zero_or_neg_eq_zero (t : ℝ) :
    deriv (deriv chainPsi) t = 0 ∨ deriv (deriv chainPsi) (-t) = 0 := by
  rcases le_or_gt t (1 / 2) with ht | ht
  · exact Or.inl (deriv_deriv_chainPsi_of_le ht)
  · exact Or.inr (deriv_deriv_chainPsi_of_le (by linarith))

/-- Strict uniform second-derivative bound $|\psi''(t)| < 32.5$ for all $t \in \mathbb{R}$. -/
theorem abs_deriv_deriv_chainPsi_lt (t : ℝ) : |deriv (deriv chainPsi) t| < 32.5 := by
  rcases le_or_gt t (1 / 2) with ht | ht
  · rw [deriv_deriv_chainPsi_of_le ht, abs_zero]
    norm_num
  · rw [deriv_deriv_chainPsi_of_gt ht, chainPsi_of_gt_sq ht]
    set s : ℝ := 2 * t - 1
    have hs : 0 < s := by linarith
    set r : ℝ := (s ^ 2)⁻¹
    have hr_pos : 0 < r := inv_pos.mpr (sq_pos_of_pos hs)
    have hrewrite :
        8 * Real.exp (1 - (s ^ 2)⁻¹) * (2 - 3 * s ^ 2) / s ^ 6 =
          8 * Real.exp (1 - r) * (2 * r ^ 3 - 3 * r ^ 2) := by
      have hs_ne : s ≠ 0 := hs.ne'
      dsimp [r]
      field_simp
    rw [hrewrite, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8),
      abs_of_pos (Real.exp_pos _)]
    rcases le_or_gt r (3 / 2) with hr | hr
    · have hpoly_nonpos : 2 * r ^ 3 - 3 * r ^ 2 ≤ 0 := by
        have h1 : 2 * r - 3 ≤ 0 := by linarith
        nlinarith [sq_nonneg r]
      have hpoly_ge : -1 ≤ 2 * r ^ 3 - 3 * r ^ 2 := by
        have hid : 2 * r ^ 3 - 3 * r ^ 2 + 1 = (r - 1) ^ 2 * (2 * r + 1) := by ring
        have hnn : 0 ≤ (r - 1) ^ 2 * (2 * r + 1) := by positivity
        linarith
      have habs : |2 * r ^ 3 - 3 * r ^ 2| ≤ 1 := by
        rw [abs_of_nonpos hpoly_nonpos]
        linarith
      have hexp_lt : Real.exp (1 - r) < 3 :=
        (Real.exp_lt_exp.mpr (by linarith)).trans Real.exp_one_lt_three
      nlinarith [Real.exp_pos (1 - r), abs_nonneg (2 * r ^ 3 - 3 * r ^ 2)]
    · have hpoly_pos : 0 < 2 * r ^ 3 - 3 * r ^ 2 := by
        have h1 : 0 < 2 * r - 3 := by linarith
        have h2 : 0 < r ^ 2 := sq_pos_of_pos hr_pos
        have hid : 2 * r ^ 3 - 3 * r ^ 2 = r ^ 2 * (2 * r - 3) := by ring
        rw [hid]
        positivity
      rw [abs_of_pos hpoly_pos]
      have hb1 : 4 * r / 15 ≤ Real.exp (4 * r / 15 - 1) := by
        linarith [Real.add_one_le_exp (4 * r / 15 - 1)]
      have hb1_sq : (4 * r / 15) ^ 2 ≤ Real.exp (8 * r / 15 - 2) := by
        have hsq : (4 * r / 15) ^ 2 ≤ Real.exp (4 * r / 15 - 1) ^ 2 :=
          pow_le_pow_left₀ (by positivity) hb1 2
        refine hsq.trans_eq ?_
        rw [← Real.exp_nat_mul]
        congr 1
        ring
      have hb2 : 7 * (2 * r - 3) / 30 ≤ Real.exp (7 * (2 * r - 3) / 30 - 1) := by
        linarith [Real.add_one_le_exp (7 * (2 * r - 3) / 30 - 1)]
      have hprod :
          (4 * r / 15) ^ 2 * (7 * (2 * r - 3) / 30) ≤
            Real.exp (8 * r / 15 - 2) * Real.exp (7 * (2 * r - 3) / 30 - 1) :=
        mul_le_mul hb1_sq hb2 (by linarith) (Real.exp_pos _).le
      have hexp_combine :
          Real.exp (8 * r / 15 - 2) * Real.exp (7 * (2 * r - 3) / 30 - 1) =
            Real.exp (r - 37 / 10) := by
        rw [← Real.exp_add]
        congr 1
        ring
      rw [hexp_combine] at hprod
      have hdom :
          8 * Real.exp (1 - r) * (2 * r ^ 3 - 3 * r ^ 2) ≤
            (3375 / 7 : ℝ) * Real.exp (-27 / 10) := by
        have halg : 2 * r ^ 3 - 3 * r ^ 2 =
            (3375 / 56 : ℝ) * ((4 * r / 15) ^ 2 * (7 * (2 * r - 3) / 30)) := by ring
        calc 8 * Real.exp (1 - r) * (2 * r ^ 3 - 3 * r ^ 2)
            = (3375 / 7 : ℝ) * Real.exp (1 - r) *
                ((4 * r / 15) ^ 2 * (7 * (2 * r - 3) / 30)) := by
              rw [halg]; ring
          _ ≤ (3375 / 7 : ℝ) * Real.exp (1 - r) * Real.exp (r - 37 / 10) :=
              mul_le_mul_of_nonneg_left hprod (by positivity)
          _ = (3375 / 7 : ℝ) * (Real.exp (1 - r) * Real.exp (r - 37 / 10)) := by ring
          _ = (3375 / 7 : ℝ) * Real.exp (-27 / 10) := by
              rw [← Real.exp_add]
              congr 2
              ring
      have htaylor : (14.85 : ℝ) < Real.exp (27 / 10) := by
        have hsum := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 27 / 10) 9
        refine lt_of_lt_of_le ?_ hsum
        norm_num [Finset.sum_range_succ, Nat.factorial]
      have hfinal : (3375 / 7 : ℝ) * Real.exp (-27 / 10) < 32.5 := by
        rw [show (-27 / 10 : ℝ) = -(27 / 10) by norm_num, Real.exp_neg,
          ← div_eq_mul_inv, div_lt_iff₀ (Real.exp_pos _)]
        linarith
      exact hdom.trans_lt hfinal

/-- Uniform second-derivative bound $|\psi''(t)| \le 32.5$ for all $t \in \mathbb{R}$. -/
theorem abs_deriv_deriv_chainPsi_le (t : ℝ) : |deriv (deriv chainPsi) t| ≤ 32.5 :=
  (abs_deriv_deriv_chainPsi_lt t).le

/-! ### Scaled Gaussian cumulative link $\varphi$, midpoint $\varphi_0$, and $\bar\varphi$ -/

/-- The midpoint value $\varphi_0 = \sqrt{\pi e / 2}$ of the Gaussian cumulative link $\varphi$. -/
def chainPhi0 : ℝ :=
  √(Real.pi * Real.exp 1 / 2)

/-- Explicit formula for `chainPhi0`. -/
theorem chainPhi0_def : chainPhi0 = √(Real.pi * Real.exp 1 / 2) :=
  rfl

/-- The scaled Gaussian cumulative link
$\varphi(t) = \sqrt{\pi e / 2} + \sqrt{e} \int_0^t e^{-s^2 / 2}\,\mathrm{d}s$. -/
def chainPhi (t : ℝ) : ℝ :=
  √(Real.pi * Real.exp 1 / 2) + √(Real.exp 1) * ∫ s in (0 : ℝ)..t, Real.exp (-s ^ 2 / 2)

/-- Explicit interval-integral definition of `chainPhi`. -/
theorem chainPhi_def (t : ℝ) :
    chainPhi t =
      √(Real.pi * Real.exp 1 / 2) + √(Real.exp 1) * ∫ s in (0 : ℝ)..t, Real.exp (-s ^ 2 / 2) :=
  rfl

/-- The centered odd shift $\bar\varphi(t) = \varphi(t) - \varphi_0$. -/
def chainBarPhi (t : ℝ) : ℝ :=
  chainPhi t - chainPhi0

/-- Explicit definition of `chainBarPhi`. -/
theorem chainBarPhi_def (t : ℝ) : chainBarPhi t = chainPhi t - chainPhi0 :=
  rfl

/-- Decomposition $\varphi(t) = \bar\varphi(t) + \varphi_0$. -/
theorem chainPhi_eq_chainBarPhi_add (t : ℝ) : chainPhi t = chainBarPhi t + chainPhi0 := by
  rw [chainBarPhi_def, sub_add_cancel]

/-- Strict positivity $\varphi_0 > 0$. -/
theorem chainPhi0_pos : 0 < chainPhi0 := by
  rw [chainPhi0_def]
  exact Real.sqrt_pos.mpr (by positivity)

/-- Nonnegativity $\varphi_0 \ge 0$. -/
theorem chainPhi0_nonneg : 0 ≤ chainPhi0 :=
  chainPhi0_pos.le

/-- Square identity $\varphi_0^2 = \pi e / 2$. -/
@[simp, grind =]
theorem sq_chainPhi0 : chainPhi0 ^ 2 = Real.pi * Real.exp 1 / 2 := by
  rw [chainPhi0_def, Real.sq_sqrt (by positivity)]

/-- Doubling identity $2 \varphi_0 = \sqrt{2 \pi e}$. -/
theorem two_mul_chainPhi0 : 2 * chainPhi0 = √(2 * Real.pi * Real.exp 1) := by
  refine (sq_eq_sq₀ (mul_nonneg zero_le_two chainPhi0_nonneg) (by positivity)).mp ?_
  rw [mul_pow, sq_chainPhi0, Real.sq_sqrt (by positivity)]
  ring

@[simp, grind =]
theorem chainPhi_zero : chainPhi 0 = chainPhi0 := by
  rw [chainPhi_def, chainPhi0_def, intervalIntegral.integral_same, mul_zero, add_zero]

@[simp, grind =]
theorem chainBarPhi_zero : chainBarPhi 0 = 0 := by
  rw [chainBarPhi_def, chainPhi_zero, sub_self]

private lemma integrable_gaussian_half :
    Integrable (fun s : ℝ ↦ Real.exp (-s ^ 2 / 2)) :=
  (integrable_exp_neg_mul_sq (b := 1 / 2) (by norm_num)).congr
    (Eventually.of_forall fun s ↦ congr_arg Real.exp (by ring))

private lemma integral_univ_gaussian_half :
    ∫ s : ℝ, Real.exp (-s ^ 2 / 2) = √(2 * Real.pi) := by
  have h := integral_gaussian (1 / 2 : ℝ)
  have heq : (∫ s : ℝ, Real.exp (-s ^ 2 / 2)) = ∫ s : ℝ, Real.exp (-(1 / 2) * s ^ 2) :=
    integral_congr_ae (Eventually.of_forall fun s ↦ congr_arg Real.exp (by ring))
  rw [heq, h, show Real.pi / (1 / 2 : ℝ) = 2 * Real.pi by ring]

private lemma integral_Iic_zero_gaussian_half :
    ∫ s in Set.Iic (0 : ℝ), Real.exp (-s ^ 2 / 2) = √(Real.pi / 2) := by
  let g : ℝ → ℝ := fun s ↦ Real.exp (-s ^ 2 / 2)
  have hneg : ∫ s in Set.Iic (0 : ℝ), g s = ∫ s in Set.Ioi (0 : ℝ), g s := by
    calc ∫ s in Set.Iic (0 : ℝ), g s
        = ∫ s in Set.Ioi (0 : ℝ), g (-s) := by
          simpa [g] using (integral_comp_neg_Ioi 0 g).symm
      _ = ∫ s in Set.Ioi (0 : ℝ), g s := by
          refine setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ ?_
          simp [g]
  rw [hneg]
  have hIoi := integral_gaussian_Ioi (1 / 2 : ℝ)
  have heq : (∫ s in Set.Ioi (0 : ℝ), g s) =
      ∫ s in Set.Ioi (0 : ℝ), Real.exp (-(1 / 2) * s ^ 2) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ ?_
    dsimp [g]
    congr 1
    ring
  rw [heq, hIoi]
  refine (sq_eq_sq₀ (by positivity) (by positivity)).mp ?_
  rw [div_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
  ring

/-- `chainPhi t` agrees with the half-line Gaussian integral
$\sqrt{e} \int_{-\infty}^t e^{-s^2 / 2}\,\mathrm{d}s$. -/
theorem chainPhi_eq_sqrt_exp_mul_integral_Iic (t : ℝ) :
    chainPhi t = √(Real.exp 1) * ∫ s in Set.Iic t, Real.exp (-s ^ 2 / 2) := by
  have hg := integrable_gaussian_half
  have hsub := intervalIntegral.integral_Iic_sub_Iic (μ := volume)
    (a := (0 : ℝ)) (b := t) hg.integrableOn hg.integrableOn
  have hIic : ∫ s in Set.Iic t, Real.exp (-s ^ 2 / 2) =
      √(Real.pi / 2) + ∫ s in (0 : ℝ)..t, Real.exp (-s ^ 2 / 2) := by
    linarith [integral_Iic_zero_gaussian_half, hsub]
  rw [hIic, mul_add, chainPhi_def]
  congr 1
  rw [← Real.sqrt_mul (Real.exp_pos 1).le]
  congr 1
  ring

/-- Strict positivity $0 < \varphi(t)$ for all $t \in \mathbb{R}$. -/
theorem chainPhi_pos (t : ℝ) : 0 < chainPhi t := by
  rw [chainPhi_eq_sqrt_exp_mul_integral_Iic]
  refine mul_pos (Real.sqrt_pos.mpr (Real.exp_pos 1)) ?_
  rw [setIntegral_pos_iff_support_of_nonneg_ae
    (Eventually.of_forall fun s ↦ (Real.exp_pos _).le) integrable_gaussian_half.integrableOn]
  have hsupp : Function.support (fun s : ℝ ↦ Real.exp (-s ^ 2 / 2)) = Set.univ :=
    Set.eq_univ_iff_forall.mpr fun s ↦ (Real.exp_pos _).ne'
  rw [hsupp, Set.univ_inter, Real.volume_Iic]
  exact ENNReal.zero_lt_top

/-- Nonnegativity $0 \le \varphi(t)$ for all $t \in \mathbb{R}$. -/
theorem chainPhi_nonneg (t : ℝ) : 0 ≤ chainPhi t :=
  (chainPhi_pos t).le

/-- Strict upper bound $\varphi(t) < \sqrt{2 \pi e}$ for all $t \in \mathbb{R}$. -/
theorem chainPhi_lt (t : ℝ) : chainPhi t < √(2 * Real.pi * Real.exp 1) := by
  rw [chainPhi_eq_sqrt_exp_mul_integral_Iic]
  have hg := integrable_gaussian_half
  have hsplit := intervalIntegral.integral_Iic_add_Ioi (μ := volume) (b := t)
    hg.integrableOn hg.integrableOn
  have hIoi_pos : 0 < ∫ s in Set.Ioi t, Real.exp (-s ^ 2 / 2) := by
    rw [setIntegral_pos_iff_support_of_nonneg_ae
      (Eventually.of_forall fun s ↦ (Real.exp_pos _).le) hg.integrableOn]
    have hsupp : Function.support (fun s : ℝ ↦ Real.exp (-s ^ 2 / 2)) = Set.univ :=
      Set.eq_univ_iff_forall.mpr fun s ↦ (Real.exp_pos _).ne'
    rw [hsupp, Set.univ_inter, Real.volume_Ioi]
    exact ENNReal.zero_lt_top
  have hlt : ∫ s in Set.Iic t, Real.exp (-s ^ 2 / 2) < √(2 * Real.pi) := by
    linarith [integral_univ_gaussian_half, hsplit]
  calc √(Real.exp 1) * ∫ s in Set.Iic t, Real.exp (-s ^ 2 / 2)
      < √(Real.exp 1) * √(2 * Real.pi) :=
        mul_lt_mul_of_pos_left hlt (Real.sqrt_pos.mpr (Real.exp_pos 1))
    _ = √(2 * Real.pi * Real.exp 1) := by
        rw [← Real.sqrt_mul (Real.exp_pos 1).le]
        congr 1
        ring

/-- Oddness of $\bar\varphi$: $\bar\varphi(-t) = -\bar\varphi(t)$ for all $t \in \mathbb{R}$. -/
@[simp, grind =]
theorem chainBarPhi_neg (t : ℝ) : chainBarPhi (-t) = -chainBarPhi t := by
  have hbar : ∀ x : ℝ,
      chainBarPhi x = √(Real.exp 1) * ∫ s in (0 : ℝ)..x, Real.exp (-s ^ 2 / 2) := by
    intro x
    rw [chainBarPhi_def, chainPhi_def, chainPhi0_def, add_sub_cancel_left]
  rw [hbar (-t), hbar t]
  have hint : (∫ s in (0 : ℝ)..(-t), Real.exp (-s ^ 2 / 2)) =
      -(∫ s in (0 : ℝ)..t, Real.exp (-s ^ 2 / 2)) := by
    have heven : (∫ s in (0 : ℝ)..(-t), Real.exp (-s ^ 2 / 2)) =
        ∫ s in (0 : ℝ)..(-t), Real.exp (-(-s) ^ 2 / 2) := by
      simp only [neg_sq]
    rw [heven, intervalIntegral.integral_comp_neg (f := fun s : ℝ ↦ Real.exp (-s ^ 2 / 2)),
      neg_neg, neg_zero, intervalIntegral.integral_symm]
  rw [hint, mul_neg]

/-- Reflection symmetry $\varphi(-t) = 2 \varphi_0 - \varphi(t)$ for all $t \in \mathbb{R}$. -/
theorem chainPhi_neg (t : ℝ) : chainPhi (-t) = 2 * chainPhi0 - chainPhi t := by
  linarith [chainPhi_eq_chainBarPhi_add (-t), chainPhi_eq_chainBarPhi_add t, chainBarPhi_neg t]

/-- Uniform magnitude bound $|\bar\varphi(t)| < \varphi_0$ for all $t \in \mathbb{R}$. -/
theorem abs_chainBarPhi_lt (t : ℝ) : |chainBarPhi t| < chainPhi0 := by
  rw [chainBarPhi_def, abs_lt]
  have hpos := chainPhi_pos t
  have hlt := chainPhi_lt t
  rw [← two_mul_chainPhi0] at hlt
  constructor <;> linarith

/-- Numerical bound $e + \varphi_0 < 4.8$. -/
theorem exp_one_add_chainPhi0_lt : Real.exp 1 + chainPhi0 < 4.8 := by
  have he : Real.exp 1 < 2.7183 := Real.exp_one_lt_d9.trans (by norm_num)
  have hphi0 : chainPhi0 < 2.08 := by
    rw [chainPhi0_def, Real.sqrt_lt' (by norm_num)]
    have hpi : Real.pi < 3.1416 := Real.pi_lt_d4
    nlinarith [Real.pi_pos, Real.exp_pos 1]
  linarith

/-! ### Smoothness and derivatives of $\varphi$ and $\bar\varphi$ -/

/-- Pointwise derivative $\varphi'(t) = \sqrt{e} \exp(-t^2 / 2)$ for all $t \in \mathbb{R}$. -/
theorem hasDerivAt_chainPhi (t : ℝ) :
    HasDerivAt chainPhi (√(Real.exp 1) * Real.exp (-t ^ 2 / 2)) t := by
  have hcont : Continuous (fun s : ℝ ↦ Real.exp (-s ^ 2 / 2)) := by fun_prop
  have hint : HasDerivAt (fun x : ℝ ↦ ∫ s in (0 : ℝ)..x, Real.exp (-s ^ 2 / 2))
      (Real.exp (-t ^ 2 / 2)) t :=
    intervalIntegral.integral_hasDerivAt_right (hcont.intervalIntegrable 0 t)
      (hcont.stronglyMeasurableAtFilter volume (𝓝 t)) hcont.continuousAt
  rw [funext chainPhi_def]
  exact (hint.const_mul √(Real.exp 1)).const_add √(Real.pi * Real.exp 1 / 2)

/-- Explicit formula $\varphi'(t) = \sqrt{e} \exp(-t^2 / 2)$. -/
@[simp, grind =]
theorem deriv_chainPhi (t : ℝ) :
    deriv chainPhi t = √(Real.exp 1) * Real.exp (-t ^ 2 / 2) :=
  (hasDerivAt_chainPhi t).deriv

@[grind =]
theorem deriv_chainPhi_zero : deriv chainPhi 0 = √(Real.exp 1) := by
  simp [deriv_chainPhi]

/-- `chainPhi` is differentiable everywhere on $\mathbb{R}$. -/
@[fun_prop]
theorem differentiable_chainPhi : Differentiable ℝ chainPhi :=
  fun t ↦ (hasDerivAt_chainPhi t).differentiableAt

/-- `chainPhi` is infinitely differentiable ($C^\infty$) on $\mathbb{R}$. -/
theorem contDiff_chainPhi : ContDiff ℝ ∞ chainPhi := by
  rw [contDiff_infty_iff_deriv]
  refine ⟨differentiable_chainPhi, ?_⟩
  rw [funext deriv_chainPhi]
  fun_prop

/-- `chainPhi` is $C^n$ on $\mathbb{R}$ for every $n \in \mathbb{N} \cup \{\infty\}$. -/
@[fun_prop]
theorem contDiff_chainPhi_nat_infty {n : ℕ∞} : ContDiff ℝ n chainPhi :=
  contDiff_chainPhi.of_le (WithTop.coe_le_coe.mpr le_top)

/-- `chainBarPhi` is $C^n$ on $\mathbb{R}$ for every $n \in \mathbb{N} \cup \{\infty\}$. -/
@[fun_prop]
theorem contDiff_chainBarPhi_nat_infty {n : ℕ∞} : ContDiff ℝ n chainBarPhi := by
  have hfun : chainBarPhi = fun t ↦ chainPhi t - chainPhi0 := funext chainBarPhi_def
  rw [hfun]
  exact contDiff_chainPhi_nat_infty.sub contDiff_const

/-- `chainBarPhi` is infinitely differentiable ($C^\infty$) on $\mathbb{R}$. -/
theorem contDiff_chainBarPhi : ContDiff ℝ ∞ chainBarPhi :=
  contDiff_chainBarPhi_nat_infty

/-- Pointwise derivative of `chainBarPhi`. -/
theorem hasDerivAt_chainBarPhi (t : ℝ) :
    HasDerivAt chainBarPhi (√(Real.exp 1) * Real.exp (-t ^ 2 / 2)) t := by
  rw [funext chainBarPhi_def]
  exact (hasDerivAt_chainPhi t).sub_const chainPhi0

@[simp, grind =]
theorem deriv_chainBarPhi (t : ℝ) :
    deriv chainBarPhi t = √(Real.exp 1) * Real.exp (-t ^ 2 / 2) :=
  (hasDerivAt_chainBarPhi t).deriv

/-- Evenness of $\varphi'$: $\varphi'(-t) = \varphi'(t)$ for all $t \in \mathbb{R}$. -/
theorem deriv_chainPhi_even (t : ℝ) : deriv chainPhi (-t) = deriv chainPhi t := by
  simp [deriv_chainPhi]

/-- Strict positivity $0 < \varphi'(t)$ for all $t \in \mathbb{R}$. -/
theorem deriv_chainPhi_pos (t : ℝ) : 0 < deriv chainPhi t := by
  rw [deriv_chainPhi]
  exact mul_pos (Real.sqrt_pos.mpr (Real.exp_pos 1)) (Real.exp_pos _)

/-- Sharp upper bound $\varphi'(t) \le \sqrt{e}$ for all $t \in \mathbb{R}$. -/
theorem deriv_chainPhi_le (t : ℝ) : deriv chainPhi t ≤ √(Real.exp 1) := by
  rw [deriv_chainPhi]
  have hexp : Real.exp (-t ^ 2 / 2) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg t])
  exact mul_le_of_le_one_right (Real.sqrt_nonneg _) hexp

/-- Whenever $|t| < 1$, $\varphi'(t) > 1$. -/
theorem one_lt_deriv_chainPhi_of_abs_lt_one {t : ℝ} (ht : |t| < 1) :
    1 < deriv chainPhi t := by
  rw [deriv_chainPhi]
  have hsq : t ^ 2 < 1 := by nlinarith [abs_lt.mp ht]
  have hsqrt : √(Real.exp 1) = Real.exp (1 / 2) := by
    rw [Real.sqrt_eq_iff_eq_sq (Real.exp_pos 1).le (Real.exp_pos _).le, ← Real.exp_nat_mul]
    norm_num
  rw [hsqrt, ← Real.exp_add]
  exact Real.one_lt_exp_iff.mpr (by linarith)

/-- Pointwise second derivative $\varphi''(t) = -t \sqrt{e} \exp(-t^2 / 2)$ for all
$t \in \mathbb{R}$. -/
theorem hasDerivAt_deriv_chainPhi (t : ℝ) :
    HasDerivAt (deriv chainPhi) (-t * √(Real.exp 1) * Real.exp (-t ^ 2 / 2)) t := by
  have hquad : HasDerivAt (fun s : ℝ ↦ -s ^ 2 / 2) (-t) t := by
    have h := ((hasDerivAt_pow 2 t).neg).div_const (2 : ℝ)
    exact h.congr_deriv (by ring)
  have hexp : HasDerivAt (fun s : ℝ ↦ √(Real.exp 1) * Real.exp (-s ^ 2 / 2))
      (√(Real.exp 1) * (Real.exp (-t ^ 2 / 2) * (-t))) t :=
    hquad.exp.const_mul √(Real.exp 1)
  rw [← funext deriv_chainPhi] at hexp
  exact hexp.congr_deriv (by ring)

/-- Explicit formula $\varphi''(t) = -t \sqrt{e} \exp(-t^2 / 2)$. -/
@[simp, grind =]
theorem deriv_deriv_chainPhi (t : ℝ) :
    deriv (deriv chainPhi) t = -t * √(Real.exp 1) * Real.exp (-t ^ 2 / 2) :=
  (hasDerivAt_deriv_chainPhi t).deriv

@[simp, grind =]
theorem deriv_deriv_chainBarPhi (t : ℝ) :
    deriv (deriv chainBarPhi) t = -t * √(Real.exp 1) * Real.exp (-t ^ 2 / 2) := by
  rw [funext deriv_chainBarPhi, ← funext deriv_chainPhi, deriv_deriv_chainPhi]

/-- Sharp uniform second-derivative bound $|\varphi''(t)| \le 1$ for all $t \in \mathbb{R}$. -/
theorem abs_deriv_deriv_chainPhi_le (t : ℝ) : |deriv (deriv chainPhi) t| ≤ 1 := by
  rw [deriv_deriv_chainPhi]
  have hsq_le : (-t * √(Real.exp 1) * Real.exp (-t ^ 2 / 2)) ^ 2 ≤ 1 ^ 2 := by
    have hid : (-t * √(Real.exp 1) * Real.exp (-t ^ 2 / 2)) ^ 2 =
        t ^ 2 * Real.exp (1 - t ^ 2) := by
      have h1 : √(Real.exp 1) ^ 2 = Real.exp 1 := Real.sq_sqrt (Real.exp_pos 1).le
      have h2 : Real.exp (-t ^ 2 / 2) ^ 2 = Real.exp (-t ^ 2) := by
        rw [← Real.exp_nat_mul]
        congr 1
        ring
      calc (-t * √(Real.exp 1) * Real.exp (-t ^ 2 / 2)) ^ 2
          = t ^ 2 * √(Real.exp 1) ^ 2 * Real.exp (-t ^ 2 / 2) ^ 2 := by ring
        _ = t ^ 2 * (Real.exp 1 * Real.exp (-t ^ 2)) := by rw [h1, h2]; ring
        _ = t ^ 2 * Real.exp (1 - t ^ 2) := by rw [← Real.exp_add, sub_eq_add_neg]
    rw [hid, one_pow]
    have ht_exp : t ^ 2 ≤ Real.exp (t ^ 2 - 1) := by
      linarith [Real.add_one_le_exp (t ^ 2 - 1)]
    calc t ^ 2 * Real.exp (1 - t ^ 2)
        ≤ Real.exp (t ^ 2 - 1) * Real.exp (1 - t ^ 2) :=
          mul_le_mul_of_nonneg_right ht_exp (Real.exp_pos _).le
      _ = Real.exp ((t ^ 2 - 1) + (1 - t ^ 2)) := (Real.exp_add _ _).symm
      _ = 1 := by norm_num
  exact abs_le.mpr (abs_le_of_sq_le_sq' hsq_le zero_le_one)

/-! ### Nonconvex zero-chain potential $F_T$ and function-value gap -/

/-- The $T$-coordinate nonconvex zero-chain potential
$F_T(u) = -\varphi(u_1) +
  \sum_{i=1}^{T-1} [\psi(-u_i)\varphi(-u_{i+1}) - \psi(u_i)\varphi(u_{i+1})]$
on `EuclideanSpace ℝ (Fin T)` (equal to $0$ when $T = 0$). -/
def chainF (T : ℕ) (u : EuclideanSpace ℝ (Fin T)) : ℝ :=
  if hT : 0 < T then
    -chainPhi (u ⟨0, hT⟩) +
      ∑ i : Fin (T - 1),
        (chainPsi (-u ⟨i.1, by omega⟩) * chainPhi (-u ⟨i.1 + 1, by omega⟩) -
          chainPsi (u ⟨i.1, by omega⟩) * chainPhi (u ⟨i.1 + 1, by omega⟩))
  else 0

/-- Explicit definition of `chainF`. -/
theorem chainF_def (T : ℕ) (u : EuclideanSpace ℝ (Fin T)) :
    chainF T u =
      if hT : 0 < T then
        -chainPhi (u ⟨0, hT⟩) +
          ∑ i : Fin (T - 1),
            (chainPsi (-u ⟨i.1, by omega⟩) * chainPhi (-u ⟨i.1 + 1, by omega⟩) -
              chainPsi (u ⟨i.1, by omega⟩) * chainPhi (u ⟨i.1 + 1, by omega⟩))
      else 0 :=
  rfl

@[simp, grind =]
theorem chainF_zero_dim (u : EuclideanSpace ℝ (Fin 0)) : chainF 0 u = 0 := by
  simp [chainF]

/-- Formula for $F_T(u)$ whenever $T > 0$. -/
theorem chainF_of_pos {T : ℕ} (hT : 0 < T) (u : EuclideanSpace ℝ (Fin T)) :
    chainF T u =
      -chainPhi (u ⟨0, hT⟩) +
        ∑ i : Fin (T - 1),
          (chainPsi (-u ⟨i.1, by omega⟩) * chainPhi (-u ⟨i.1 + 1, by omega⟩) -
            chainPsi (u ⟨i.1, by omega⟩) * chainPhi (u ⟨i.1 + 1, by omega⟩)) := by
  simp [chainF, hT]

/-- Formula for $F_{n+1}(u)$ using `Fin.castSucc` and `Fin.succ`. -/
@[simp, grind =]
theorem chainF_succ (n : ℕ) (u : EuclideanSpace ℝ (Fin (n + 1))) :
    chainF (n + 1) u =
      -chainPhi (u 0) +
        ∑ i : Fin n,
          (chainPsi (-u i.castSucc) * chainPhi (-u i.succ) -
            chainPsi (u i.castSucc) * chainPhi (u i.succ)) := by
  rw [chainF_of_pos (Nat.succ_pos n)]
  rfl

/-- `chainF T` is $C^n$ on `EuclideanSpace ℝ (Fin T)` for every $T \in \mathbb{N}$ and
$n \in \mathbb{N} \cup \{\infty\}$. -/
@[fun_prop]
theorem contDiff_chainF_nat_infty (T : ℕ) {n : ℕ∞} : ContDiff ℝ n (chainF T) := by
  by_cases hT : 0 < T
  · let proj : Fin T → (EuclideanSpace ℝ (Fin T) →L[ℝ] ℝ) :=
      fun j ↦ PiLp.proj (p := 2) (𝕜 := ℝ) (β := fun _ : Fin T ↦ ℝ) j
    have hfun : chainF T = fun u : EuclideanSpace ℝ (Fin T) ↦
        -chainPhi (proj ⟨0, hT⟩ u) +
          ∑ i : Fin (T - 1),
            (chainPsi (-proj ⟨i.1, by omega⟩ u) * chainPhi (-proj ⟨i.1 + 1, by omega⟩ u) -
             chainPsi (proj ⟨i.1, by omega⟩ u) * chainPhi (proj ⟨i.1 + 1, by omega⟩ u)) := by
      ext u
      simp [chainF_of_pos hT, proj]
    rw [hfun]
    refine (contDiff_chainPhi_nat_infty.comp (proj ⟨0, hT⟩).contDiff).neg.add ?_
    refine ContDiff.sum fun i _ ↦ ?_
    exact ((contDiff_chainPsi_nat_infty.comp (proj ⟨i.1, by omega⟩).contDiff.neg).mul
      (contDiff_chainPhi_nat_infty.comp (proj ⟨i.1 + 1, by omega⟩).contDiff.neg)).sub
      ((contDiff_chainPsi_nat_infty.comp (proj ⟨i.1, by omega⟩).contDiff).mul
      (contDiff_chainPhi_nat_infty.comp (proj ⟨i.1 + 1, by omega⟩).contDiff))
  · have h0 : T = 0 := Nat.eq_zero_of_not_pos hT
    subst h0
    have hfun : chainF 0 = fun _ ↦ (0 : ℝ) := funext chainF_zero_dim
    rw [hfun]
    exact contDiff_const

/-- `chainF T` is infinitely differentiable ($C^\infty$) on `EuclideanSpace ℝ (Fin T)`. -/
theorem contDiff_chainF (T : ℕ) : ContDiff ℝ ∞ (chainF T) :=
  contDiff_chainF_nat_infty T

/-- `chainF T` is differentiable everywhere on `EuclideanSpace ℝ (Fin T)`. -/
@[fun_prop]
theorem differentiable_chainF (T : ℕ) : Differentiable ℝ (chainF T) :=
  (contDiff_chainF T).differentiable (by simp)

/-- At the origin $u = 0$, $F_T(0) = -\varphi_0$ whenever $T \ge 1$. -/
theorem chainF_zero {T : ℕ} (hT : 1 ≤ T) : chainF T 0 = -chainPhi0 := by
  rw [chainF_of_pos hT]
  simp

private lemma exp_one_mul_sqrt_two_pi_exp_lt_twelve :
    Real.exp 1 * √(2 * Real.pi * Real.exp 1) < 12 := by
  have he : Real.exp 1 < 2.72 := Real.exp_one_lt_d9.trans (by norm_num)
  have hpi : Real.pi < 3.15 := Real.pi_lt_d2
  have hrad : √(2 * Real.pi * Real.exp 1) < 12 / 2.72 := by
    rw [Real.sqrt_lt' (by norm_num)]
    nlinarith [Real.pi_pos, Real.exp_pos 1]
  have hpos : 0 < √(2 * Real.pi * Real.exp 1) := Real.sqrt_pos.mpr (by positivity)
  nlinarith

/-- Uniform strict lower bound $F_T(u) > -12 T$ for all $T \ge 1$ and $u \in \mathbb{R}^T$. -/
theorem chainF_gt_neg_twelve_mul {T : ℕ} (hT : 1 ≤ T) (u : EuclideanSpace ℝ (Fin T)) :
    -(12 * (T : ℝ)) < chainF T u := by
  rw [chainF_of_pos hT]
  have h12 := exp_one_mul_sqrt_two_pi_exp_lt_twelve
  have h_init : -12 < -chainPhi (u ⟨0, hT⟩) := by
    have hlt := chainPhi_lt (u ⟨0, hT⟩)
    have he1 : 1 < Real.exp 1 := Real.one_lt_exp_iff.mpr one_pos
    have hpos : 0 < √(2 * Real.pi * Real.exp 1) := Real.sqrt_pos.mpr (by positivity)
    nlinarith
  have h_link : ∀ i : Fin (T - 1),
      (-12 : ℝ) ≤
        chainPsi (-u ⟨i.1, by omega⟩) * chainPhi (-u ⟨i.1 + 1, by omega⟩) -
          chainPsi (u ⟨i.1, by omega⟩) * chainPhi (u ⟨i.1 + 1, by omega⟩) := by
    intro i
    have hpos_term : 0 ≤ chainPsi (-u ⟨i.1, by omega⟩) * chainPhi (-u ⟨i.1 + 1, by omega⟩) :=
      mul_nonneg (chainPsi_nonneg _) (chainPhi_nonneg _)
    have hneg_term : chainPsi (u ⟨i.1, by omega⟩) * chainPhi (u ⟨i.1 + 1, by omega⟩) < 12 := by
      have hpsi_nn := chainPsi_nonneg (u ⟨i.1, by omega⟩)
      have hpsi_lt := chainPsi_lt_exp_one (u ⟨i.1, by omega⟩)
      have hphi_lt := chainPhi_lt (u ⟨i.1 + 1, by omega⟩)
      have hrad_pos : 0 < √(2 * Real.pi * Real.exp 1) := Real.sqrt_pos.mpr (by positivity)
      calc chainPsi (u ⟨i.1, by omega⟩) * chainPhi (u ⟨i.1 + 1, by omega⟩)
          ≤ chainPsi (u ⟨i.1, by omega⟩) * √(2 * Real.pi * Real.exp 1) :=
            mul_le_mul_of_nonneg_left hphi_lt.le hpsi_nn
        _ < Real.exp 1 * √(2 * Real.pi * Real.exp 1) :=
            mul_lt_mul_of_pos_right hpsi_lt hrad_pos
        _ < 12 := h12
    linarith
  have h_sum : (-12 : ℝ) * ((T : ℝ) - 1) ≤
      ∑ i : Fin (T - 1),
        (chainPsi (-u ⟨i.1, by omega⟩) * chainPhi (-u ⟨i.1 + 1, by omega⟩) -
          chainPsi (u ⟨i.1, by omega⟩) * chainPhi (u ⟨i.1 + 1, by omega⟩)) := by
    calc (-12 : ℝ) * ((T : ℝ) - 1)
        = ∑ _i : Fin (T - 1), (-12 : ℝ) := by
          simp [Nat.cast_sub hT, mul_comm]
      _ ≤ ∑ i : Fin (T - 1),
            (chainPsi (-u ⟨i.1, by omega⟩) * chainPhi (-u ⟨i.1 + 1, by omega⟩) -
              chainPsi (u ⟨i.1, by omega⟩) * chainPhi (u ⟨i.1 + 1, by omega⟩)) :=
          Finset.sum_le_sum fun i _ ↦ h_link i
  linarith

/-- Uniform lower bound $F_T(u) \ge -12 T$ for all $T \in \mathbb{N}$ and $u \in \mathbb{R}^T$. -/
theorem chainF_ge_neg_twelve_mul (T : ℕ) (u : EuclideanSpace ℝ (Fin T)) :
    -(12 * (T : ℝ)) ≤ chainF T u := by
  rcases Nat.eq_zero_or_pos T with rfl | hT
  · simp
  · exact (chainF_gt_neg_twelve_mul hT u).le

/-- The range of $F_T$ is bounded below in $\mathbb{R}$. -/
theorem bddBelow_range_chainF (T : ℕ) : BddBelow (Set.range (chainF T)) :=
  ⟨-(12 * (T : ℝ)), by rintro _ ⟨u, rfl⟩; exact chainF_ge_neg_twelve_mul T u⟩

/-- Initial-to-infimum gap bound $F_T(0) - \inf_u F_T(u) \le 12 T$. -/
theorem chainF_zero_sub_inf_le (T : ℕ) :
    chainF T 0 - sInf (Set.range (chainF T)) ≤ 12 * (T : ℝ) := by
  have h_inf : -(12 * (T : ℝ)) ≤ sInf (Set.range (chainF T)) := by
    refine le_csInf ⟨chainF T 0, 0, rfl⟩ ?_
    rintro _ ⟨u, rfl⟩
    exact chainF_ge_neg_twelve_mul T u
  rcases Nat.eq_zero_or_pos T with rfl | hT
  · have hrange : Set.range (chainF 0) = {(0 : ℝ)} := by
      ext y
      simp [eq_comm]
    rw [chainF_zero_dim, hrange, csInf_singleton]
    norm_num
  · rw [chainF_zero hT]
    linarith [chainPhi0_pos]

/-! ### Explicit gradient formula and large-gradient certificate -/

/-- Explicit gradient vector $\nabla F_T(u)$ in `EuclideanSpace ℝ (Fin T)`. -/
def chainFGrad (T : ℕ) (u : EuclideanSpace ℝ (Fin T)) : EuclideanSpace ℝ (Fin T) :=
  WithLp.toLp 2 fun k : Fin T ↦
    (if k.1 = 0 then
      -deriv chainPhi (u k)
    else
      -chainPsi (-u ⟨k.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) k.isLt⟩) *
          deriv chainPhi (-u k) -
        chainPsi (u ⟨k.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) k.isLt⟩) *
          deriv chainPhi (u k)) +
    (if hkT : k.1 + 1 < T then
      -deriv chainPsi (-u k) * chainPhi (-u ⟨k.1 + 1, hkT⟩) -
        deriv chainPsi (u k) * chainPhi (u ⟨k.1 + 1, hkT⟩)
    else 0)

/-- Explicit definition of `chainFGrad`. -/
theorem chainFGrad_def (T : ℕ) (u : EuclideanSpace ℝ (Fin T)) :
    chainFGrad T u =
      WithLp.toLp 2 fun k : Fin T ↦
        (if k.1 = 0 then
          -deriv chainPhi (u k)
        else
          -chainPsi (-u ⟨k.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) k.isLt⟩) *
              deriv chainPhi (-u k) -
            chainPsi (u ⟨k.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) k.isLt⟩) *
              deriv chainPhi (u k)) +
        (if hkT : k.1 + 1 < T then
          -deriv chainPsi (-u k) * chainPhi (-u ⟨k.1 + 1, hkT⟩) -
            deriv chainPsi (u k) * chainPhi (u ⟨k.1 + 1, hkT⟩)
        else 0) :=
  rfl

@[simp, grind =]
theorem chainFGrad_apply (T : ℕ) (u : EuclideanSpace ℝ (Fin T)) (k : Fin T) :
    chainFGrad T u k =
      (if k.1 = 0 then
        -deriv chainPhi (u k)
      else
        -chainPsi (-u ⟨k.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) k.isLt⟩) *
            deriv chainPhi (-u k) -
          chainPsi (u ⟨k.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) k.isLt⟩) *
            deriv chainPhi (u k)) +
      (if hkT : k.1 + 1 < T then
        -deriv chainPsi (-u k) * chainPhi (-u ⟨k.1 + 1, hkT⟩) -
          deriv chainPsi (u k) * chainPhi (u ⟨k.1 + 1, hkT⟩)
      else 0) :=
  rfl

private lemma hasGradientAt_comp_coord {T : ℕ} {g : ℝ → ℝ} {g' : ℝ} (k : Fin T)
    (u : EuclideanSpace ℝ (Fin T)) (hg : HasDerivAt g g' (u k)) :
    HasGradientAt (fun v : EuclideanSpace ℝ (Fin T) ↦ g (v k))
      (EuclideanSpace.single k g') u := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hproj : HasFDerivAt (fun v : EuclideanSpace ℝ (Fin T) ↦ v k)
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin T)) (EuclideanSpace.single k 1)) u := by
    have heq : (fun v : EuclideanSpace ℝ (Fin T) ↦ v k) =
        ⇑(InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin T))
          (EuclideanSpace.single k (1 : ℝ))) := by
      ext v
      simp [InnerProductSpace.toDual_apply_apply, EuclideanSpace.inner_single_left]
    rw [heq]
    exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin T))
      (EuclideanSpace.single k 1)).hasFDerivAt
  refine (hg.comp_hasFDerivAt u hproj).congr_fderiv ?_
  ext v
  simp [InnerProductSpace.toDual_apply_apply, EuclideanSpace.inner_single_left]

private lemma hasGradientAt_comp_neg_coord {T : ℕ} {g : ℝ → ℝ} {g' : ℝ} (k : Fin T)
    (u : EuclideanSpace ℝ (Fin T)) (hg : HasDerivAt g g' (-u k)) :
    HasGradientAt (fun v : EuclideanSpace ℝ (Fin T) ↦ g (-v k))
      (EuclideanSpace.single k (-g')) u := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hproj : HasFDerivAt (fun v : EuclideanSpace ℝ (Fin T) ↦ -v k)
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin T)) (EuclideanSpace.single k (-1))) u := by
    have heq : (fun v : EuclideanSpace ℝ (Fin T) ↦ -v k) =
        ⇑(InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin T))
          (EuclideanSpace.single k (-1 : ℝ))) := by
      ext v
      simp [InnerProductSpace.toDual_apply_apply, EuclideanSpace.inner_single_left]
    rw [heq]
    exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin T))
      (EuclideanSpace.single k (-1))).hasFDerivAt
  refine (hg.comp_hasFDerivAt u hproj).congr_fderiv ?_
  ext v
  simp [InnerProductSpace.toDual_apply_apply, EuclideanSpace.inner_single_left]

private lemma hasGradientAt_neg_fn {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {f : E → ℝ} {g u : E} (hf : HasGradientAt f g u) :
    HasGradientAt (fun v ↦ -f v) (-g) u := by
  rw [hasGradientAt_iff_hasFDerivAt, map_neg]
  exact hf.hasFDerivAt.neg

private lemma hasGradientAt_add_fn {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {f₁ f₂ : E → ℝ} {g₁ g₂ u : E}
    (hf₁ : HasGradientAt f₁ g₁ u) (hf₂ : HasGradientAt f₂ g₂ u) :
    HasGradientAt (fun v ↦ f₁ v + f₂ v) (g₁ + g₂) u := by
  rw [hasGradientAt_iff_hasFDerivAt, map_add]
  exact hf₁.hasFDerivAt.add hf₂.hasFDerivAt

private lemma hasGradientAt_sub_fn {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {f₁ f₂ : E → ℝ} {g₁ g₂ u : E}
    (hf₁ : HasGradientAt f₁ g₁ u) (hf₂ : HasGradientAt f₂ g₂ u) :
    HasGradientAt (fun v ↦ f₁ v - f₂ v) (g₁ - g₂) u := by
  rw [hasGradientAt_iff_hasFDerivAt, map_sub]
  exact hf₁.hasFDerivAt.sub hf₂.hasFDerivAt

private lemma hasGradientAt_mul_fn {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {f₁ f₂ : E → ℝ} {g₁ g₂ u : E}
    (hf₁ : HasGradientAt f₁ g₁ u) (hf₂ : HasGradientAt f₂ g₂ u) :
    HasGradientAt (fun v ↦ f₁ v * f₂ v) (f₁ u • g₂ + f₂ u • g₁) u := by
  rw [hasGradientAt_iff_hasFDerivAt, map_add, map_smul, map_smul]
  exact hf₁.hasFDerivAt.mul hf₂.hasFDerivAt

private lemma hasGradientAt_sum_fn {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (s : Finset ι) {f : ι → E → ℝ} {g : ι → E} {u : E}
    (hf : ∀ i ∈ s, HasGradientAt (f i) (g i) u) :
    HasGradientAt (fun v ↦ ∑ i ∈ s, f i v) (∑ i ∈ s, g i) u := by
  rw [hasGradientAt_iff_hasFDerivAt, map_sum]
  exact (HasFDerivAt.sum fun i hi ↦ (hf i hi).hasFDerivAt).congr_of_eventuallyEq
    (Eventually.of_forall fun v ↦ (Finset.sum_apply v s f).symm)

/-- `chainF T` has explicit gradient `chainFGrad T u` at every $u \in \mathbb{R}^T$. -/
theorem hasGradientAt_chainF (T : ℕ) (u : EuclideanSpace ℝ (Fin T)) :
    HasGradientAt (chainF T) (chainFGrad T u) u := by
  rcases Nat.eq_zero_or_pos T with rfl | hT
  · have hfun : chainF 0 = fun _ ↦ (0 : ℝ) := funext chainF_zero_dim
    rw [hfun, Subsingleton.elim (chainFGrad 0 u) 0]
    exact hasGradientAt_const u 0
  · have hfun : chainF T = fun v : EuclideanSpace ℝ (Fin T) ↦
        -chainPhi (v ⟨0, hT⟩) +
          ∑ i : Fin (T - 1),
            (chainPsi (-v ⟨i.1, by omega⟩) * chainPhi (-v ⟨i.1 + 1, by omega⟩) -
              chainPsi (v ⟨i.1, by omega⟩) * chainPhi (v ⟨i.1 + 1, by omega⟩)) :=
      funext (chainF_of_pos hT)
    rw [hfun]
    have h0 : HasGradientAt (fun v : EuclideanSpace ℝ (Fin T) ↦ -chainPhi (v ⟨0, hT⟩))
        (-EuclideanSpace.single ⟨0, hT⟩ (deriv chainPhi (u ⟨0, hT⟩))) u :=
      hasGradientAt_neg_fn
        (hasGradientAt_comp_coord ⟨0, hT⟩ u (differentiable_chainPhi _).hasDerivAt)
    have hlink : ∀ i ∈ (Finset.univ : Finset (Fin (T - 1))),
        HasGradientAt
          (fun v : EuclideanSpace ℝ (Fin T) ↦
            chainPsi (-v ⟨i.1, by omega⟩) * chainPhi (-v ⟨i.1 + 1, by omega⟩) -
              chainPsi (v ⟨i.1, by omega⟩) * chainPhi (v ⟨i.1 + 1, by omega⟩))
          ((chainPsi (-u ⟨i.1, by omega⟩) •
              EuclideanSpace.single ⟨i.1 + 1, by omega⟩ (-deriv chainPhi (-u ⟨i.1 + 1, by omega⟩)) +
            chainPhi (-u ⟨i.1 + 1, by omega⟩) •
              EuclideanSpace.single ⟨i.1, by omega⟩ (-deriv chainPsi (-u ⟨i.1, by omega⟩))) -
           (chainPsi (u ⟨i.1, by omega⟩) •
              EuclideanSpace.single ⟨i.1 + 1, by omega⟩ (deriv chainPhi (u ⟨i.1 + 1, by omega⟩)) +
            chainPhi (u ⟨i.1 + 1, by omega⟩) •
              EuclideanSpace.single ⟨i.1, by omega⟩ (deriv chainPsi (u ⟨i.1, by omega⟩)))) u := by
      intro i _
      exact hasGradientAt_sub_fn
        (hasGradientAt_mul_fn
          (hasGradientAt_comp_neg_coord ⟨i.1, by omega⟩ u (differentiable_chainPsi _).hasDerivAt)
          (hasGradientAt_comp_neg_coord ⟨i.1 + 1, by omega⟩ u
            (differentiable_chainPhi _).hasDerivAt))
        (hasGradientAt_mul_fn
          (hasGradientAt_comp_coord ⟨i.1, by omega⟩ u (differentiable_chainPsi _).hasDerivAt)
          (hasGradientAt_comp_coord ⟨i.1 + 1, by omega⟩ u (differentiable_chainPhi _).hasDerivAt))
    have hraw := hasGradientAt_add_fn h0 (hasGradientAt_sum_fn Finset.univ hlink)
    suffices (-EuclideanSpace.single ⟨0, hT⟩ (deriv chainPhi (u ⟨0, hT⟩)) +
        ∑ i : Fin (T - 1),
          ((chainPsi (-u ⟨i.1, by omega⟩) •
              EuclideanSpace.single ⟨i.1 + 1, by omega⟩
                (-deriv chainPhi (-u ⟨i.1 + 1, by omega⟩)) +
            chainPhi (-u ⟨i.1 + 1, by omega⟩) •
              EuclideanSpace.single ⟨i.1, by omega⟩ (-deriv chainPsi (-u ⟨i.1, by omega⟩))) -
           (chainPsi (u ⟨i.1, by omega⟩) •
              EuclideanSpace.single ⟨i.1 + 1, by omega⟩
                (deriv chainPhi (u ⟨i.1 + 1, by omega⟩)) +
            chainPhi (u ⟨i.1 + 1, by omega⟩) •
              EuclideanSpace.single ⟨i.1, by omega⟩ (deriv chainPsi (u ⟨i.1, by omega⟩))))) =
        chainFGrad T u by
      exact this ▸ hraw
    ext k
    simp only [chainFGrad_apply, PiLp.add_apply, PiLp.neg_apply, WithLp.ofLp_sum, Finset.sum_apply,
      PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, PiLp.single_apply, Fin.ext_iff]
    have hsplit :
        ∑ i : Fin (T - 1),
          ((chainPsi (-u ⟨i.1, by omega⟩) *
              (if k.1 = i.1 + 1 then -deriv chainPhi (-u ⟨i.1 + 1, by omega⟩) else 0) +
            chainPhi (-u ⟨i.1 + 1, by omega⟩) *
              (if k.1 = i.1 then -deriv chainPsi (-u ⟨i.1, by omega⟩) else 0)) -
           (chainPsi (u ⟨i.1, by omega⟩) *
              (if k.1 = i.1 + 1 then deriv chainPhi (u ⟨i.1 + 1, by omega⟩) else 0) +
            chainPhi (u ⟨i.1 + 1, by omega⟩) *
              (if k.1 = i.1 then deriv chainPsi (u ⟨i.1, by omega⟩) else 0))) =
        (∑ i : Fin (T - 1),
          if k.1 = i.1 + 1 then
            -chainPsi (-u ⟨i.1, by omega⟩) * deriv chainPhi (-u ⟨i.1 + 1, by omega⟩) -
              chainPsi (u ⟨i.1, by omega⟩) * deriv chainPhi (u ⟨i.1 + 1, by omega⟩)
          else 0) +
        (∑ i : Fin (T - 1),
          if k.1 = i.1 then
            -deriv chainPsi (-u ⟨i.1, by omega⟩) * chainPhi (-u ⟨i.1 + 1, by omega⟩) -
              deriv chainPsi (u ⟨i.1, by omega⟩) * chainPhi (u ⟨i.1 + 1, by omega⟩)
          else 0) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      split_ifs <;> ring
    rw [hsplit]
    have hin :
        (∑ i : Fin (T - 1),
          if k.1 = i.1 + 1 then
            -chainPsi (-u ⟨i.1, by omega⟩) * deriv chainPhi (-u ⟨i.1 + 1, by omega⟩) -
              chainPsi (u ⟨i.1, by omega⟩) * deriv chainPhi (u ⟨i.1 + 1, by omega⟩)
          else 0) =
        if k.1 = 0 then 0
        else
          -chainPsi (-u ⟨k.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) k.isLt⟩) *
              deriv chainPhi (-u k) -
            chainPsi (u ⟨k.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) k.isLt⟩) *
              deriv chainPhi (u k) := by
      split_ifs with hk0
      · refine Finset.sum_eq_zero fun i _ ↦ ?_
        split_ifs with hi
        · omega
        · rfl
      · rw [Finset.sum_eq_single ⟨k.1 - 1, by omega⟩]
        · split_ifs with hk_cond
          · have hk_eq : (⟨k.1 - 1 + 1, by omega⟩ : Fin T) = k := by
              ext; dsimp; omega
            dsimp
            rw [hk_eq]
          · dsimp at hk_cond
            omega
        · intro i _ hne
          split_ifs with hi
          · exfalso
            apply hne
            ext; dsimp; omega
          · rfl
        · intro habs
          exact absurd (Finset.mem_univ _) habs
    have hout :
        (∑ i : Fin (T - 1),
          if k.1 = i.1 then
            -deriv chainPsi (-u ⟨i.1, by omega⟩) * chainPhi (-u ⟨i.1 + 1, by omega⟩) -
              deriv chainPsi (u ⟨i.1, by omega⟩) * chainPhi (u ⟨i.1 + 1, by omega⟩)
          else 0) =
        if hkT : k.1 + 1 < T then
          -deriv chainPsi (-u k) * chainPhi (-u ⟨k.1 + 1, hkT⟩) -
            deriv chainPsi (u k) * chainPhi (u ⟨k.1 + 1, hkT⟩)
        else 0 := by
      split_ifs with hkT
      · rw [Finset.sum_eq_single ⟨k.1, by omega⟩]
        · simp
        · intro i _ hne
          split_ifs with hi
          · exfalso
            apply hne
            ext; exact hi.symm
          · rfl
        · intro habs
          exact absurd (Finset.mem_univ _) habs
      · refine Finset.sum_eq_zero fun i _ ↦ ?_
        split_ifs with hi
        · omega
        · rfl
    rw [hin, hout]
    by_cases hk0 : k.1 = 0
    · have hk_zero : k = ⟨0, hT⟩ := by ext; exact hk0
      subst hk_zero
      simp
    · simp [hk0]

/-- The gradient `gradient (chainF T) u` equals `chainFGrad T u`. -/
@[simp, grind =]
theorem gradient_chainF (T : ℕ) (u : EuclideanSpace ℝ (Fin T)) :
    gradient (chainF T) u = chainFGrad T u :=
  (hasGradientAt_chainF T u).gradient

/-- At the origin $u = 0$, $\nabla F_T(0) = -\sqrt{e}\,e_1$ whenever $T \ge 1$. -/
theorem chainFGrad_zero {T : ℕ} (hT : 1 ≤ T) :
    chainFGrad T 0 = EuclideanSpace.single ⟨0, hT⟩ (-√(Real.exp 1)) := by
  ext k
  rw [chainFGrad_apply, PiLp.single_apply]
  by_cases hk0 : k.1 = 0
  · have hk : k = ⟨0, hT⟩ := by ext; exact hk0
    subst hk
    simp
  · have hk_ne : k ≠ ⟨0, hT⟩ := fun h ↦ hk0 (congrArg Fin.val h)
    simp [hk0, hk_ne]

/-- Norm of the gradient at the origin: $\|\nabla F_T(0)\| = \sqrt{e}$ for $T \ge 1$. -/
theorem norm_gradient_chainF_zero {T : ℕ} (hT : 1 ≤ T) :
    ‖gradient (chainF T) 0‖ = √(Real.exp 1) := by
  rw [gradient_chainF, chainFGrad_zero hT, PiLp.norm_single, Real.norm_eq_abs, abs_neg,
    abs_of_pos (Real.sqrt_pos.mpr (Real.exp_pos 1))]

/-- Every coordinate of $\nabla F_T(u)$ is nonpositive. -/
theorem chainFGrad_apply_nonpos (T : ℕ) (u : EuclideanSpace ℝ (Fin T)) (k : Fin T) :
    chainFGrad T u k ≤ 0 := by
  rw [chainFGrad_apply]
  refine add_nonpos ?_ ?_
  · split_ifs with hk0
    · linarith [deriv_chainPhi_pos (u k)]
    · have h1 : 0 ≤ chainPsi (-u ⟨k.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) k.isLt⟩) *
          deriv chainPhi (-u k) :=
        mul_nonneg (chainPsi_nonneg _) (deriv_chainPhi_pos _).le
      have h2 : 0 ≤ chainPsi (u ⟨k.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) k.isLt⟩) *
          deriv chainPhi (u k) :=
        mul_nonneg (chainPsi_nonneg _) (deriv_chainPhi_pos _).le
      linarith
  · split_ifs with hkT
    · have h1 : 0 ≤ deriv chainPsi (-u k) * chainPhi (-u ⟨k.1 + 1, hkT⟩) :=
        mul_nonneg (deriv_chainPsi_nonneg _) (chainPhi_nonneg _)
      have h2 : 0 ≤ deriv chainPsi (u k) * chainPhi (u ⟨k.1 + 1, hkT⟩) :=
        mul_nonneg (deriv_chainPsi_nonneg _) (chainPhi_nonneg _)
      linarith
    · exact le_rfl

/-- Nonstationarity lower bound along the chain: for $T \ge 1$, if $|u_T| < 1$, then
$\|\nabla F_T(u)\| > 1$. -/
theorem one_lt_norm_gradient_chainF {T : ℕ} (hT : 1 ≤ T) {u : EuclideanSpace ℝ (Fin T)}
    (hu : |u ⟨T - 1, by omega⟩| < 1) :
    1 < ‖gradient (chainF T) u‖ := by
  rw [gradient_chainF]
  classical
  let S : Finset (Fin T) := Finset.univ.filter fun k : Fin T ↦ |u k| < 1
  have hmem_last : (⟨T - 1, by omega⟩ : Fin T) ∈ S := by
    simp [S, hu]
  let k₀ : Fin T := S.min' ⟨_, hmem_last⟩
  have hk₀_mem : k₀ ∈ S := Finset.min'_mem S ⟨_, hmem_last⟩
  have hk₀_abs : |u k₀| < 1 := (Finset.mem_filter.mp hk₀_mem).2
  have hk₀_prev : ∀ j : Fin T, j < k₀ → 1 ≤ |u j| := by
    intro j hj
    by_contra hlt
    push Not at hlt
    have hj_mem : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hlt⟩
    exact not_le_of_gt hj (Finset.min'_le S j hj_mem)
  have hout_nonpos :
      (if hkT : k₀.1 + 1 < T then
        -deriv chainPsi (-u k₀) * chainPhi (-u ⟨k₀.1 + 1, hkT⟩) -
          deriv chainPsi (u k₀) * chainPhi (u ⟨k₀.1 + 1, hkT⟩)
      else 0) ≤ 0 := by
    split_ifs with hkT
    · have h1 : 0 ≤ deriv chainPsi (-u k₀) * chainPhi (-u ⟨k₀.1 + 1, hkT⟩) :=
        mul_nonneg (deriv_chainPsi_nonneg _) (chainPhi_nonneg _)
      have h2 : 0 ≤ deriv chainPsi (u k₀) * chainPhi (u ⟨k₀.1 + 1, hkT⟩) :=
        mul_nonneg (deriv_chainPsi_nonneg _) (chainPhi_nonneg _)
      linarith
    · exact le_rfl
  have hin_lt_neg_one :
      (if k₀.1 = 0 then
        -deriv chainPhi (u k₀)
      else
        -chainPsi (-u ⟨k₀.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) k₀.isLt⟩) *
            deriv chainPhi (-u k₀) -
          chainPsi (u ⟨k₀.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) k₀.isLt⟩) *
            deriv chainPhi (u k₀)) < -1 := by
    split_ifs with hk0
    · linarith [one_lt_deriv_chainPhi_of_abs_lt_one hk₀_abs]
    · let prev : Fin T := ⟨k₀.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) k₀.isLt⟩
      have hprev_lt : prev < k₀ := by
        rw [Fin.lt_def]
        dsimp [prev]
        omega
      have hpsi_sum : 1 ≤ chainPsi (u prev) + chainPsi (-u prev) :=
        one_le_chainPsi_add_chainPsi_neg (hk₀_prev prev hprev_lt)
      have hdphi_gt : 1 < deriv chainPhi (u k₀) :=
        one_lt_deriv_chainPhi_of_abs_lt_one hk₀_abs
      have heq :
          -chainPsi (-u prev) * deriv chainPhi (-u k₀) -
            chainPsi (u prev) * deriv chainPhi (u k₀) =
          -((chainPsi (u prev) + chainPsi (-u prev)) * deriv chainPhi (u k₀)) := by
        rw [deriv_chainPhi_even]
        ring
      rw [heq]
      nlinarith
  have hcoord_lt : chainFGrad T u k₀ < -1 := by
    rw [chainFGrad_apply]
    linarith
  have hcoord_norm : 1 < ‖chainFGrad T u k₀‖ := by
    rw [Real.norm_eq_abs, abs_of_neg (by linarith)]
    linarith
  exact hcoord_norm.trans_le (PiLp.norm_apply_le (chainFGrad T u) k₀)

end Papers.arxiv_2609_30877

end

