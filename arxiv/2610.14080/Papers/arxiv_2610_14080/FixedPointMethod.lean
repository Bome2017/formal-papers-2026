module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Muhammet Karagöz, Nihal Özgür, "Zeros and
   Their Distribution for Leonardo Polynomials", arXiv:2610.14080 (v1),
   https://arxiv.org/abs/2610.14080. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.FibonacciPolynomial.Basic
public import PaperLib.NumberTheory.FibonacciPolynomial.Leonardo
public import PaperLib.NumberTheory.FibonacciPolynomial.Lucas
public import PaperLib.Analysis.SpecialFunctions.ComplexArcsin
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Topology.MetricSpace.Contracting
public import Mathlib.Topology.UniformSpace.UniformEmbedding

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.MetricSpace
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ComplexDeriv

/-!
# Fixed-Point Method for Leonardo Polynomial Zeros

This module formalizes the constructive fixed-point method for locating and approximating all
complex zeros of the Leonardo polynomials $\mathcal{L}_n$ (`Polynomial.leonardoPoly`). Under the
parametrization $x = 2 i \cos \theta$, the polynomial equation $\mathcal{L}_n(x) = 0$ is
transformed into $n$ decoupled contraction mappings $T_{n,k}$ (`fpMap`) on pairwise disjoint
closed disks $D_{n,k}$ (`fpDisk`) centered at $k \pi / (n + 1)$ (`fpCenter`) of radius
$1 / (n + 1)$.

## Main declarations

* `fpLambda`, `fpLambda_def`, `norm_fpLambda`, `conj_fpLambda`, `fpCenter`, `fpCenter_def`,
  `fpDisk`, `fpDisk_def`, `mem_fpDisk_iff`, `fpCenter_mem_fpDisk`, `fpKappa`, `fpKappa_def`,
  `fpKappa_nonneg`, `fpKappa_pos`, `fpKappa_lt_one`, `fpMap`, `fpMap_def`, `fpIter`,
  `fpIter_zero`, `fpIter_succ`: branch parameters, invariant disks, contraction constant
  $\kappa_n = \sqrt{61} / (8(n + 1))$, fixed-point maps, and iterates.
* `eval_leonardoPoly_two_mul_I_ne_zero`, `eval_leonardoPoly_neg_two_mul_I_ne_zero`,
  `eval_leonardoPoly_two_mul_I_mul_cos_eq_zero_iff`, `sin_eq_fpLambda_mul_sin_iff_exists_fpMap`:
  nonvanishing at $\pm 2i$ and trigonometric/inverse-sine equivalence for $\mathcal{L}_n$.
* `norm_fpLambda_mul_sin_le`, `fpMap_mapsTo_fpDisk`, `fpMap_lipschitz_on_fpDisk`:
  self-mapping and contraction estimates on each disk $D_{n,k}$.
* `fpFixedPoint`, `fpFixedPoint_mem_fpDisk`, `fpMap_fpFixedPoint`, `fpFixedPoint_unique`,
  `tendsto_fpIter_fpFixedPoint`, `norm_fpIter_sub_fpFixedPoint_le`:
  existence, uniqueness, geometric convergence, and a priori error bounds for branch fixed points.
* `fpZero`, `fpZero_def`, `fpZero_injOn`, `eval_leonardoPoly_fpZero`,
  `leonardoPoly_zeroSet_eq_image_fpZero`, `leonardoPoly_rootMultiplicity_eq_one`,
  `tendsto_two_mul_I_mul_cos_fpIter`:
  completeness, distinctness, simplicity, and limit representations of all $n$ zeros of
  $\mathcal{L}_n$.
* `fpFixedPoint_symm`, `fpZero_symm`, `fpZero_midpoint_pos_real`, `fpZero_even_neg`,
  `fpIter_center_symm`:
  conjugation symmetry between branches $k$ and $n + 1 - k$, the midpoint positive real root for
  odd degrees, negation symmetry for even degrees, and preservation along central iterations.
* `abs_re_le_of_eval_leonardoPoly_eq_zero`, `tendsto_max_abs_re_leonardoPoly_zero`,
  `tendsto_iSup_mem_abs_re_leonardoPoly_zero`:
  vertical strip localization $|\mathrm{Re}\, z| \le 2 \sinh(1 / (n + 1))$ and asymptotic
  concentration along the imaginary axis.
* `aposteriori_angle_error`, `aposteriori_root_error`, `aposteriori_root_error_lt_of_step_lt`:
  a posteriori angle and root error estimates and stopping-criterion bounds.

## Source correspondence

* `arxiv-zeros.tex` (`arXiv:2610.14080v1`, Section 4):
  - `\label{eq:fp-map}`: `fpLambda`, `fpMap`, `fpIter`.
  - `\label{lem:fp-equivalence}`: `eval_leonardoPoly_two_mul_I_ne_zero`,
    `eval_leonardoPoly_neg_two_mul_I_ne_zero`, `eval_leonardoPoly_two_mul_I_mul_cos_eq_zero_iff`,
    `sin_eq_fpLambda_mul_sin_iff_exists_fpMap`.
  - `\label{thm:fp-contraction}`: `fpCenter`, `fpDisk`, `fpKappa`, `norm_fpLambda_mul_sin_le`,
    `fpMap_mapsTo_fpDisk`, `fpMap_lipschitz_on_fpDisk`.
  - `\label{thm:fp-convergence}`: `fpFixedPoint`, `fpFixedPoint_mem_fpDisk`, `fpMap_fpFixedPoint`,
    `fpFixedPoint_unique`, `tendsto_fpIter_fpFixedPoint`, `norm_fpIter_sub_fpFixedPoint_le`.
  - `\label{thm:fp-all-zeros}`: `fpZero`, `fpZero_injOn`, `eval_leonardoPoly_fpZero`,
    `leonardoPoly_zeroSet_eq_image_fpZero`, `leonardoPoly_rootMultiplicity_eq_one`,
    `tendsto_two_mul_I_mul_cos_fpIter`.
  - `\label{prop:fp-symmetry}`: `fpFixedPoint_symm`, `fpZero_symm`, `fpZero_midpoint_pos_real`,
    `fpZero_even_neg`.
  - `\label{rem:fp-symmetry-computation}`: `fpIter_center_symm`.
  - `\label{thm:fp-strip}`: `abs_re_le_of_eval_leonardoPoly_eq_zero`,
    `tendsto_max_abs_re_leonardoPoly_zero`, `tendsto_iSup_mem_abs_re_leonardoPoly_zero`.
  - `\label{cor:fp-aposteriori}`: `aposteriori_angle_error`, `aposteriori_root_error`,
    `aposteriori_root_error_lt_of_step_lt`.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2610_14080

@[expose] public section

/-! ### Core Definitions and Parameter API -/

/-- Branch multiplier $\lambda_n = 1 / (2 i^n)$ in the trigonometric zero equation for
$\mathcal{L}_n$. -/
noncomputable def fpLambda (n : ℕ) : ℂ :=
  1 / (2 * Complex.I ^ n)

/-- Definitional unfolding of `fpLambda`. -/
theorem fpLambda_def (n : ℕ) : fpLambda n = 1 / (2 * Complex.I ^ n) := rfl

/-- The branch multiplier $\lambda_n$ has modulus $1 / 2$ for every $n \in \mathbb{N}$. -/
theorem norm_fpLambda (n : ℕ) : ‖fpLambda n‖ = 1 / 2 := by
  simp [fpLambda_def]

/-- Complex conjugation identity $\overline{\lambda_n} = (-1)^n \lambda_n$. -/
theorem conj_fpLambda (n : ℕ) :
    starRingEnd ℂ (fpLambda n) = (-1 : ℂ) ^ n * fpLambda n := by
  rw [fpLambda_def]
  simp only [map_div₀, map_one, map_mul, map_ofNat, map_pow, Complex.conj_I]
  have hpow : (-Complex.I) ^ n = (-1 : ℂ) ^ n * Complex.I ^ n := by
    rw [neg_eq_neg_one_mul, mul_pow]
  have hsign : (-1 : ℂ) ^ n * (-1 : ℂ) ^ n = 1 := by
    rw [← mul_pow]
    norm_num
  have h2I : (2 : ℂ) * Complex.I ^ n ≠ 0 :=
    mul_ne_zero two_ne_zero (pow_ne_zero n Complex.I_ne_zero)
  have hsign_ne : (-1 : ℂ) ^ n ≠ 0 := pow_ne_zero n (by norm_num)
  calc 1 / (2 * (-Complex.I) ^ n)
      = 1 / (2 * ((-1 : ℂ) ^ n * Complex.I ^ n)) := by rw [hpow]
    _ = ((-1 : ℂ) ^ n * (-1 : ℂ) ^ n) / (2 * ((-1 : ℂ) ^ n * Complex.I ^ n)) := by
        rw [hsign]
    _ = (-1 : ℂ) ^ n * (1 / (2 * Complex.I ^ n)) := by
        field_simp

/-- Center $k \pi / (n + 1)$ of the $k$-th invariant disk $D_{n,k}$. -/
noncomputable def fpCenter (n k : ℕ) : ℂ :=
  (k : ℂ) * Real.pi / (n + 1)

/-- Definitional unfolding of `fpCenter`. -/
theorem fpCenter_def (n k : ℕ) : fpCenter n k = (k : ℂ) * Real.pi / (n + 1) := rfl

/-- Closed invariant disk $D_{n,k} = \{ \theta \in \mathbb{C} :
|\theta - k \pi / (n + 1)| \le 1 / (n + 1) \}$. -/
noncomputable def fpDisk (n k : ℕ) : Set ℂ :=
  Metric.closedBall (fpCenter n k) (1 / (n + 1 : ℝ))

/-- Definitional unfolding of `fpDisk`. -/
theorem fpDisk_def (n k : ℕ) :
    fpDisk n k = Metric.closedBall (fpCenter n k) (1 / (n + 1 : ℝ)) := rfl

/-- Characterization of membership in `fpDisk n k`. -/
@[simp]
theorem mem_fpDisk_iff (n k : ℕ) (θ : ℂ) :
    θ ∈ fpDisk n k ↔ ‖θ - fpCenter n k‖ ≤ 1 / (n + 1 : ℝ) := by
  rw [fpDisk_def, Metric.mem_closedBall, dist_eq_norm]

/-- The center $k \pi / (n + 1)$ belongs to `fpDisk n k`. -/
theorem fpCenter_mem_fpDisk (n k : ℕ) : fpCenter n k ∈ fpDisk n k := by
  rw [mem_fpDisk_iff, sub_self, norm_zero]
  positivity

/-- Contraction constant $\kappa_n = \sqrt{61} / (8(n + 1))$ on `fpDisk n k`. -/
noncomputable def fpKappa (n : ℕ) : ℝ :=
  √61 / (8 * (n + 1))

/-- Definitional unfolding of `fpKappa`. -/
theorem fpKappa_def (n : ℕ) : fpKappa n = √61 / (8 * (n + 1)) := rfl

/-- Nonnegativity of the contraction constant `fpKappa n`. -/
theorem fpKappa_nonneg (n : ℕ) : 0 ≤ fpKappa n := by
  rw [fpKappa_def]
  positivity

/-- Positivity of the contraction constant `fpKappa n`. -/
theorem fpKappa_pos (n : ℕ) : 0 < fpKappa n := by
  rw [fpKappa_def]
  positivity

/-- Strict contraction bound $\kappa_n < 1$ for all $n \ge 1$. -/
theorem fpKappa_lt_one {n : ℕ} (hn : 1 ≤ n) : fpKappa n < 1 := by
  rw [fpKappa_def]
  have hsqrt : √61 < 8 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have hden : (8 : ℝ) < 8 * (n + 1 : ℝ) := by
    have hn' : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
    linarith
  exact (div_lt_one (by positivity)).mpr (hsqrt.trans hden)

/-- Branch fixed-point map
$T_{n,k}(\theta) = (k \pi + (-1)^k \arcsin(\lambda_n \sin \theta)) / (n + 1)$. -/
noncomputable def fpMap (n : ℕ) (k : ℤ) (θ : ℂ) : ℂ :=
  ((k : ℂ) * Real.pi + (-1 : ℂ) ^ k * Complex.arcsin (fpLambda n * Complex.sin θ)) / (n + 1)

/-- Definitional unfolding of `fpMap`. -/
theorem fpMap_def (n : ℕ) (k : ℤ) (θ : ℂ) :
    fpMap n k θ =
      ((k : ℂ) * Real.pi + (-1 : ℂ) ^ k * Complex.arcsin (fpLambda n * Complex.sin θ)) /
        (n + 1) := rfl

/-- Fixed-point iteration sequence $\theta_{r+1}^{(k)} = T_{n,k}(\theta_r^{(k)})$ starting from
$\theta_0$. -/
noncomputable def fpIter (n : ℕ) (k : ℤ) (θ₀ : ℂ) : ℕ → ℂ
  | 0 => θ₀
  | r + 1 => fpMap n k (fpIter n k θ₀ r)

/-- Base step of `fpIter`. -/
@[simp]
theorem fpIter_zero (n : ℕ) (k : ℤ) (θ₀ : ℂ) : fpIter n k θ₀ 0 = θ₀ := rfl

/-- Inductive step of `fpIter`. -/
@[simp]
theorem fpIter_succ (n : ℕ) (k : ℤ) (θ₀ : ℂ) (r : ℕ) :
    fpIter n k θ₀ (r + 1) = fpMap n k (fpIter n k θ₀ r) := rfl

/-! ### Equivalence of the Zero Equation and Fixed-Point Equations -/

private lemma eval_chebyshevU_one (n : ℕ) :
    (Polynomial.Chebyshev.U ℂ n).eval 1 = (n + 1 : ℂ) := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one =>
    rw [show ((1 : ℕ) : ℤ) = 1 from rfl, Polynomial.Chebyshev.U_one, Polynomial.eval_mul,
      Polynomial.eval_ofNat, Polynomial.eval_X]
    norm_num
  | more n ih0 ih1 =>
    rw [show ((n + 2 : ℕ) : ℤ) = (n : ℤ) + 2 from by push_cast; ring,
      Polynomial.Chebyshev.U_add_two, Polynomial.eval_sub, Polynomial.eval_mul,
      Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_X,
      show (n : ℤ) + 1 = ((n + 1 : ℕ) : ℤ) from by push_cast; ring, ih1, ih0]
    push_cast
    ring

private lemma eval_chebyshevU_neg_one (n : ℕ) :
    (Polynomial.Chebyshev.U ℂ n).eval (-1) = (-1 : ℂ) ^ n * (n + 1 : ℂ) := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one =>
    rw [show ((1 : ℕ) : ℤ) = 1 from rfl, Polynomial.Chebyshev.U_one, Polynomial.eval_mul,
      Polynomial.eval_ofNat, Polynomial.eval_X, pow_one]
    ring
  | more n ih0 ih1 =>
    rw [show ((n + 2 : ℕ) : ℤ) = (n : ℤ) + 2 from by push_cast; ring,
      Polynomial.Chebyshev.U_add_two, Polynomial.eval_sub, Polynomial.eval_mul,
      Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_X,
      show (n : ℤ) + 1 = ((n + 1 : ℕ) : ℤ) from by push_cast; ring, ih1, ih0, pow_succ]
    push_cast
    ring

private lemma norm_two_mul_unit_pow_mul_add_one_ne_one (u : ℂ) (hu : ‖u‖ = 1) (n : ℕ) :
    2 * u * (n + 1 : ℂ) - 1 ≠ 0 := by
  intro h
  have h1 : 2 * u * (n + 1 : ℂ) = 1 := sub_eq_zero.mp h
  have hnorm := congr_arg norm h1
  simp only [norm_mul, Complex.norm_ofNat, hu, mul_one, norm_one] at hnorm
  have hn1 : (1 : ℝ) ≤ ‖(n + 1 : ℂ)‖ := by
    rw [show (n + 1 : ℂ) = ((n + 1 : ℕ) : ℂ) by push_cast; rfl, Complex.norm_natCast]
    exact_mod_cast Nat.succ_pos n
  linarith

/-- The point $2i$ is never a zero of $\mathcal{L}_n$. -/
theorem eval_leonardoPoly_two_mul_I_ne_zero (n : ℕ) :
    (Polynomial.leonardoPoly ℂ n).eval (2 * Complex.I) ≠ 0 := by
  rw [Polynomial.leonardoPoly_eval_eq_chebyshevU]
  have h2I : (2 : ℂ) * Complex.I ≠ 0 := mul_ne_zero two_ne_zero Complex.I_ne_zero
  rw [div_self h2I, eval_chebyshevU_one]
  exact norm_two_mul_unit_pow_mul_add_one_ne_one (Complex.I ^ n) (by simp) n

/-- The point $-2i$ is never a zero of $\mathcal{L}_n$. -/
theorem eval_leonardoPoly_neg_two_mul_I_ne_zero (n : ℕ) :
    (Polynomial.leonardoPoly ℂ n).eval (-2 * Complex.I) ≠ 0 := by
  rw [Polynomial.leonardoPoly_eval_eq_chebyshevU]
  have h2I : (2 : ℂ) * Complex.I ≠ 0 := mul_ne_zero two_ne_zero Complex.I_ne_zero
  have hdiv : (-2 * Complex.I) / (2 * Complex.I) = -1 := by
    field_simp
  rw [hdiv, eval_chebyshevU_neg_one]
  rw [show 2 * Complex.I ^ n * ((-1 : ℂ) ^ n * (n + 1 : ℂ)) - 1 =
    2 * ((-1 : ℂ) ^ n * Complex.I ^ n) * (n + 1 : ℂ) - 1 by ring]
  exact norm_two_mul_unit_pow_mul_add_one_ne_one ((-1 : ℂ) ^ n * Complex.I ^ n) (by simp) n

/-- For $\sin \theta \neq 0$, $\mathcal{L}_n(2i \cos \theta) = 0$ if and only if
$\sin((n + 1)\theta) = \lambda_n \sin \theta$. -/
theorem eval_leonardoPoly_two_mul_I_mul_cos_eq_zero_iff (n : ℕ) {θ : ℂ}
    (hsin : Complex.sin θ ≠ 0) :
    (Polynomial.leonardoPoly ℂ n).eval (2 * Complex.I * Complex.cos θ) = 0 ↔
      Complex.sin ((n + 1 : ℕ) * θ) = fpLambda n * Complex.sin θ := by
  rw [Polynomial.leonardoPoly_eval_two_mul_I_mul_cos n hsin, fpLambda_def]
  have h2I : (2 : ℂ) * Complex.I ^ n ≠ 0 :=
    mul_ne_zero two_ne_zero (pow_ne_zero n Complex.I_ne_zero)
  constructor
  · intro h
    have h1 : 2 * Complex.I ^ n * Complex.sin ((n + 1 : ℕ) * θ) / Complex.sin θ = 1 :=
      sub_eq_zero.mp h
    field_simp at h1 ⊢
    exact h1
  · intro h
    field_simp at h ⊢
    rw [mul_zero]
    exact sub_eq_zero.mpr h

/-- Whenever $\|\lambda_n \sin \theta\| < 1$, $\sin((n + 1)\theta) = \lambda_n \sin \theta$ holds if
and only if $\theta = T_{n,k}(\theta)$ for some $k \in \mathbb{Z}$. -/
theorem sin_eq_fpLambda_mul_sin_iff_exists_fpMap (n : ℕ) {θ : ℂ}
    (hw : ‖fpLambda n * Complex.sin θ‖ < 1) :
    Complex.sin ((n + 1 : ℕ) * θ) = fpLambda n * Complex.sin θ ↔
      ∃ k : ℤ, θ = fpMap n k θ := by
  rw [← Complex.sin_arcsin_of_norm_lt_one hw, Complex.sin_eq_sin_iff_int_mul_pi_add]
  refine exists_congr fun k ↦ ?_
  rw [fpMap_def]
  have hn1 : (n : ℂ) + 1 ≠ 0 := by
    exact_mod_cast Nat.succ_ne_zero n
  push_cast
  constructor
  · intro h
    rw [eq_div_iff hn1]
    linear_combination h
  · intro h
    rw [eq_div_iff hn1] at h
    linear_combination h

/-! ### Contraction Property on Invariant Disks -/

private lemma cosh_one_div_two_le : Real.cosh (1 / 2) ≤ 7 / 6 := by
  have hexp_neg : Real.exp (-1 / 2) ≤ 2 / 3 := by
    have h1 : (3 / 2 : ℝ) ≤ Real.exp (1 / 2) := by
      linarith [Real.add_one_le_exp (1 / 2 : ℝ)]
    rw [show (-1 / 2 : ℝ) = -(1 / 2) by ring, Real.exp_neg]
    calc (Real.exp (1 / 2))⁻¹ ≤ (3 / 2)⁻¹ := inv_anti₀ (by norm_num) h1
      _ = 2 / 3 := by norm_num
  have hexp_pos : Real.exp (1 / 2) ≤ 5 / 3 := by
    have h1 : Real.exp 1 < 25 / 9 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have hsq : Real.exp (1 / 2) ^ 2 < (5 / 3) ^ 2 := by
      rw [sq, ← Real.exp_add, show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num]
      linarith
    exact (abs_le_of_sq_le_sq' hsq.le (by norm_num)).2
  rw [Real.cosh_eq]
  linarith

private lemma norm_sin_le_cosh (θ : ℂ) : ‖Complex.sin θ‖ ≤ Real.cosh θ.im := by
  have hsq : ‖Complex.sin θ‖ ^ 2 ≤ Real.cosh θ.im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq]
    have hsin : Complex.sin θ =
        ((Real.sin θ.re * Real.cosh θ.im : ℝ) : ℂ) +
          ((Real.cos θ.re * Real.sinh θ.im : ℝ) : ℂ) * Complex.I := by
      have h := Complex.sin_add_mul_I θ.re θ.im
      rw [Complex.re_add_im] at h
      rw [h]
      push_cast [Complex.ofReal_sin, Complex.ofReal_cos, Complex.ofReal_sinh, Complex.ofReal_cosh]
      ring
    rw [hsin, Complex.normSq_add_mul_I]
    have h1 : Real.sin θ.re ^ 2 ≤ 1 := Real.sin_sq_le_one θ.re
    have h3 : 0 ≤ Real.sinh θ.im ^ 2 := sq_nonneg _
    have htrig : Real.sin θ.re ^ 2 + Real.cos θ.re ^ 2 = 1 := Real.sin_sq_add_cos_sq θ.re
    have hcosh : Real.cosh θ.im ^ 2 = 1 + Real.sinh θ.im ^ 2 := by
      linarith [Real.cosh_sq_sub_sinh_sq θ.im]
    calc (Real.sin θ.re * Real.cosh θ.im) ^ 2 + (Real.cos θ.re * Real.sinh θ.im) ^ 2
        = Real.sin θ.re ^ 2 * Real.cosh θ.im ^ 2 + Real.cos θ.re ^ 2 * Real.sinh θ.im ^ 2 := by
          ring
      _ = Real.sin θ.re ^ 2 * (1 + Real.sinh θ.im ^ 2) +
            Real.cos θ.re ^ 2 * Real.sinh θ.im ^ 2 := by rw [hcosh]
      _ = Real.sin θ.re ^ 2 + (Real.sin θ.re ^ 2 + Real.cos θ.re ^ 2) * Real.sinh θ.im ^ 2 := by
          ring
      _ = Real.sin θ.re ^ 2 + Real.sinh θ.im ^ 2 := by rw [htrig, one_mul]
      _ ≤ 1 + Real.sinh θ.im ^ 2 := add_le_add_left h1 _
      _ = Real.cosh θ.im ^ 2 := hcosh.symm
  exact (abs_le_of_sq_le_sq' hsq (Real.cosh_pos θ.im).le).2

private lemma im_fpCenter (n k : ℕ) : (fpCenter n k).im = 0 := by
  rw [fpCenter_def, show (k : ℂ) * Real.pi / (n + 1 : ℂ) =
    (((k : ℝ) * Real.pi / (n + 1 : ℝ) : ℝ) : ℂ) by push_cast; rfl, Complex.ofReal_im]

private lemma re_fpCenter (n k : ℕ) : (fpCenter n k).re = (k : ℝ) * Real.pi / (n + 1 : ℝ) := by
  rw [fpCenter_def, show (k : ℂ) * Real.pi / (n + 1 : ℂ) =
    (((k : ℝ) * Real.pi / (n + 1 : ℝ) : ℝ) : ℂ) by push_cast; rfl, Complex.ofReal_re]

private lemma abs_im_le_of_mem_fpDisk {n k : ℕ} {θ : ℂ} (hθ : θ ∈ fpDisk n k) :
    |θ.im| ≤ 1 / (n + 1 : ℝ) := by
  rw [mem_fpDisk_iff] at hθ
  have him : |θ.im| = |(θ - fpCenter n k).im| := by
    rw [Complex.sub_im, im_fpCenter, sub_zero]
  rw [him]
  exact (Complex.abs_im_le_norm _).trans hθ

/-- On any disk `fpDisk n k` with $n \ge 1$, $\|\lambda_n \sin \theta\| \le 7 / 12$. -/
theorem norm_fpLambda_mul_sin_le {n : ℕ} (hn : 1 ≤ n) (k : ℕ) {θ : ℂ}
    (hθ : θ ∈ fpDisk n k) : ‖fpLambda n * Complex.sin θ‖ ≤ 7 / 12 := by
  have him : |θ.im| ≤ 1 / 2 := by
    have h1 := abs_im_le_of_mem_fpDisk hθ
    have hn2 : (2 : ℝ) ≤ n + 1 := by
      have : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
      linarith
    exact h1.trans (one_div_le_one_div_of_le (by norm_num) hn2)
  have hcosh : Real.cosh θ.im ≤ 7 / 6 := by
    calc Real.cosh θ.im = Real.cosh |θ.im| := (Real.cosh_abs θ.im).symm
      _ ≤ Real.cosh (1 / 2) := Real.cosh_le_cosh.mpr (by simpa using him)
      _ ≤ 7 / 6 := cosh_one_div_two_le
  rw [norm_mul, norm_fpLambda]
  calc (1 / 2 : ℝ) * ‖Complex.sin θ‖
      ≤ (1 / 2 : ℝ) * Real.cosh θ.im := by gcongr; exact norm_sin_le_cosh θ
    _ ≤ (1 / 2 : ℝ) * (7 / 6) := by gcongr
    _ = 7 / 12 := by norm_num

/-- Each disk `fpDisk n k` ($1 \le k \le n$) is mapped into itself by `fpMap n k`. -/
theorem fpMap_mapsTo_fpDisk {n k : ℕ} (hn : 1 ≤ n) (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    Set.MapsTo (fpMap n k) (fpDisk n k) (fpDisk n k) := by
  intro θ hθ
  have hle : 1 ≤ n ∧ 1 ≤ k ∧ k ≤ n := ⟨hn, hk1, hkn⟩
  have hw : ‖fpLambda n * Complex.sin θ‖ ≤ 3 / 5 :=
    (norm_fpLambda_mul_sin_le hle.1 k hθ).trans (by norm_num)
  have harcsin : ‖Complex.arcsin (fpLambda n * Complex.sin θ)‖ ≤ 3 / 4 :=
    Complex.norm_arcsin_le_three_fourths hw
  rw [mem_fpDisk_iff, fpMap_def, fpCenter_def]
  have hsub :
      (((k : ℤ) : ℂ) * Real.pi +
        (-1 : ℂ) ^ (k : ℤ) * Complex.arcsin (fpLambda n * Complex.sin θ)) / (n + 1) -
        (k : ℂ) * Real.pi / (n + 1) =
      (-1 : ℂ) ^ (k : ℤ) * Complex.arcsin (fpLambda n * Complex.sin θ) / (n + 1) := by
    push_cast
    ring
  rw [hsub, norm_div, norm_mul]
  have hsign : ‖(-1 : ℂ) ^ (k : ℤ)‖ = 1 := by simp
  have hden : ‖(n + 1 : ℂ)‖ = (n + 1 : ℝ) := by
    rw [show (n + 1 : ℂ) = ((n + 1 : ℕ) : ℂ) by push_cast; rfl, Complex.norm_natCast]
    push_cast
    rfl
  rw [hsign, one_mul, hden]
  calc ‖Complex.arcsin (fpLambda n * Complex.sin θ)‖ / (n + 1 : ℝ)
      ≤ (3 / 4) / (n + 1 : ℝ) := by gcongr
    _ ≤ 1 / (n + 1 : ℝ) := by gcongr; norm_num

/-- On each disk `fpDisk n k` ($1 \le k \le n$), `fpMap n k` is a contraction with Lipschitz
constant `fpKappa n`. -/
theorem fpMap_lipschitz_on_fpDisk {n k : ℕ} (hn : 1 ≤ n) (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    ∀ θ ∈ fpDisk n k, ∀ η ∈ fpDisk n k,
      ‖fpMap n k θ - fpMap n k η‖ ≤ fpKappa n * ‖θ - η‖ := by
  have hle : 1 ≤ n ∧ 1 ≤ k ∧ k ≤ n := ⟨hn, hk1, hkn⟩
  let f' : ℂ → ℂ := fun z ↦
    ((-1 : ℂ) ^ (k : ℤ) * (fpLambda n * Complex.cos z) /
      Complex.sqrt (1 - (fpLambda n * Complex.sin z) ^ 2)) / (n + 1 : ℂ)
  have hderiv : ∀ z ∈ fpDisk n k, HasDerivWithinAt (fpMap n k) (f' z) (fpDisk n k) z := by
    intro z hz
    have hw_le : ‖fpLambda n * Complex.sin z‖ ≤ 7 / 12 := norm_fpLambda_mul_sin_le hle.1 k hz
    have hw_lt : ‖fpLambda n * Complex.sin z‖ < 1 := hw_le.trans_lt (by norm_num)
    have h1 : HasDerivAt (fun x : ℂ ↦ fpLambda n * Complex.sin x) (fpLambda n * Complex.cos z) z :=
      (Complex.hasDerivAt_sin z).const_mul (fpLambda n)
    have h2 := (Complex.hasDerivAt_arcsin_of_norm_lt_one hw_lt).comp z h1
    have h3 : HasDerivAt (fpMap n k) (f' z) z := by
      have hconst := ((h2.const_mul ((-1 : ℂ) ^ (k : ℤ))).const_add ((k : ℂ) * Real.pi)).div_const
        (n + 1 : ℂ)
      refine hconst.congr_deriv ?_
      dsimp [f']
      ring
    exact h3.hasDerivWithinAt
  have hbound : ∀ z ∈ fpDisk n k, ‖f' z‖ ≤ fpKappa n := by
    intro z hz
    set w : ℂ := fpLambda n * Complex.sin z
    have hw_le : ‖w‖ ≤ 3 / 5 := (norm_fpLambda_mul_sin_le hle.1 k hz).trans (by norm_num)
    have hsin_le : ‖Complex.sin z‖ ≤ 6 / 5 := by
      have hmul : (1 / 2 : ℝ) * ‖Complex.sin z‖ ≤ 3 / 5 := by
        simpa [w, norm_mul, norm_fpLambda] using hw_le
      linarith
    have hcos_le : ‖Complex.cos z‖ ≤ √61 / 5 := by
      have hsq : ‖Complex.cos z‖ ^ 2 ≤ (√61 / 5) ^ 2 := by
        rw [← norm_pow, show Complex.cos z ^ 2 = 1 - Complex.sin z ^ 2 by
          linear_combination Complex.cos_sq_add_sin_sq z]
        have htri : ‖(1 : ℂ) - Complex.sin z ^ 2‖ ≤ 1 + ‖Complex.sin z‖ ^ 2 := by
          calc ‖(1 : ℂ) - Complex.sin z ^ 2‖
              ≤ ‖(1 : ℂ)‖ + ‖Complex.sin z ^ 2‖ := norm_sub_le _ _
            _ = 1 + ‖Complex.sin z‖ ^ 2 := by rw [norm_one, norm_pow]
        have hnum : 1 + ‖Complex.sin z‖ ^ 2 ≤ (√61 / 5) ^ 2 := by
          rw [div_pow, Real.sq_sqrt (by norm_num)]
          nlinarith [norm_nonneg (Complex.sin z)]
        exact htri.trans hnum
      exact (abs_le_of_sq_le_sq' hsq (by positivity)).2
    have hsqrt_ge : (4 / 5 : ℝ) ≤ ‖Complex.sqrt (1 - w ^ 2)‖ := by
      have h1 : (4 / 5 : ℝ) ≤ √(1 - ‖w‖ ^ 2) :=
        Real.le_sqrt_of_sq_le (by nlinarith [norm_nonneg w])
      exact h1.trans
        (Complex.sqrt_one_sub_norm_sq_le_norm_sqrt_one_sub_sq (hw_le.trans (by norm_num)))
    dsimp [f']
    rw [norm_div, norm_div, norm_mul, norm_mul]
    have hsign : ‖(-1 : ℂ) ^ (k : ℤ)‖ = 1 := by simp
    have hden : ‖(n + 1 : ℂ)‖ = (n + 1 : ℝ) := by
      rw [show (n + 1 : ℂ) = ((n + 1 : ℕ) : ℂ) by push_cast; rfl, Complex.norm_natCast]
      push_cast
      rfl
    rw [hsign, one_mul, norm_fpLambda, hden, fpKappa_def]
    calc (1 / 2 * ‖Complex.cos z‖) / ‖Complex.sqrt (1 - w ^ 2)‖ / (n + 1 : ℝ)
        ≤ (1 / 2 * (√61 / 5)) / (4 / 5) / (n + 1 : ℝ) := by
          gcongr
      _ = √61 / (8 * (n + 1 : ℝ)) := by
          field_simp
          ring
  intro θ hθ η hη
  have hconv := convex_closedBall (fpCenter n k) (1 / (n + 1 : ℝ))
  exact hconv.norm_image_sub_le_of_norm_hasDerivWithin_le hderiv hbound hη hθ

/-! ### Existence, Uniqueness, and Convergence of Branch Fixed Points -/

end

public section

private lemma fpDisk_contractingWith (n k : ℕ) (hn : 1 ≤ n) (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    ContractingWith (⟨fpKappa n, fpKappa_nonneg n⟩ : NNReal)
      (fun θ : ↥(fpDisk n k) ↦
        (⟨fpMap n k θ.1, fpMap_mapsTo_fpDisk hn hk1 hkn θ.2⟩ : ↥(fpDisk n k))) := by
  refine ⟨fpKappa_lt_one hn, lipschitzWith_iff_dist_le_mul.mpr fun θ η ↦ ?_⟩
  rw [Subtype.dist_eq, dist_eq_norm, Subtype.dist_eq, dist_eq_norm]
  exact fpMap_lipschitz_on_fpDisk hn hk1 hkn θ.1 θ.2 η.1 η.2

private lemma fpDisk_completeSpace (n k : ℕ) : CompleteSpace ↥(fpDisk n k) :=
  completeSpace_coe_iff_isComplete.mpr Metric.isClosed_closedBall.isComplete

/-- Unique fixed point $\theta_*^{(k)}$ of $T_{n,k}$ inside `fpDisk n k` for $1 \le k \le n$. -/
noncomputable def fpFixedPoint (n k : ℕ) : ℂ :=
  if h : 1 ≤ n ∧ 1 ≤ k ∧ k ≤ n then
    (@ContractingWith.fixedPoint ↥(fpDisk n k) _
      ⟨fpKappa n, fpKappa_nonneg n⟩
      (fun θ ↦ ⟨fpMap n k θ.1, fpMap_mapsTo_fpDisk h.1 h.2.1 h.2.2 θ.2⟩)
      (fpDisk_contractingWith n k h.1 h.2.1 h.2.2)
      ⟨⟨fpCenter n k, fpCenter_mem_fpDisk n k⟩⟩
      (fpDisk_completeSpace n k)).1
  else 0

end

@[expose] public section

/-- The fixed point $\theta_*^{(k)}$ lies in `fpDisk n k`. -/
theorem fpFixedPoint_mem_fpDisk {n k : ℕ} (hn : 1 ≤ n) (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    fpFixedPoint n k ∈ fpDisk n k := by
  rw [fpFixedPoint, dite_eq_left ⟨hn, hk1, hkn⟩]
  exact Subtype.coe_prop _

/-- Fixed-point equation $T_{n,k}(\theta_*^{(k)}) = \theta_*^{(k)}$. -/
theorem fpMap_fpFixedPoint {n k : ℕ} (hn : 1 ≤ n) (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    fpMap n k (fpFixedPoint n k) = fpFixedPoint n k := by
  rw [fpFixedPoint, dite_eq_left ⟨hn, hk1, hkn⟩]
  exact congr_arg Subtype.val
    (@ContractingWith.fixedPoint_isFixedPt ↥(fpDisk n k) _
      ⟨fpKappa n, fpKappa_nonneg n⟩
      (fun θ ↦ ⟨fpMap n k θ.1, fpMap_mapsTo_fpDisk hn hk1 hkn θ.2⟩)
      (fpDisk_contractingWith n k hn hk1 hkn)
      ⟨⟨fpCenter n k, fpCenter_mem_fpDisk n k⟩⟩
      (fpDisk_completeSpace n k))

/-- Uniqueness of the fixed point $\theta_*^{(k)}$ in `fpDisk n k`. -/
theorem fpFixedPoint_unique {n k : ℕ} (hn : 1 ≤ n) (hk1 : 1 ≤ k) (hkn : k ≤ n) {θ : ℂ}
    (hθ : θ ∈ fpDisk n k) (hfp : fpMap n k θ = θ) : θ = fpFixedPoint n k := by
  rw [fpFixedPoint, dite_eq_left ⟨hn, hk1, hkn⟩]
  exact congr_arg Subtype.val
    (@ContractingWith.fixedPoint_unique ↥(fpDisk n k) _
      ⟨fpKappa n, fpKappa_nonneg n⟩
      (fun θ ↦ ⟨fpMap n k θ.1, fpMap_mapsTo_fpDisk hn hk1 hkn θ.2⟩)
      (fpDisk_contractingWith n k hn hk1 hkn)
      ⟨⟨fpCenter n k, fpCenter_mem_fpDisk n k⟩⟩
      (fpDisk_completeSpace n k)
      ⟨θ, hθ⟩ (Subtype.ext hfp))

private lemma fpIter_mem_fpDisk {n k : ℕ} (hn : 1 ≤ n) (hk1 : 1 ≤ k) (hkn : k ≤ n)
    {θ₀ : ℂ} (hθ₀ : θ₀ ∈ fpDisk n k) (r : ℕ) : fpIter n k θ₀ r ∈ fpDisk n k := by
  induction r with
  | zero => exact hθ₀
  | succ r ih => exact fpMap_mapsTo_fpDisk hn hk1 hkn ih

private lemma fpIter_eq_iterate {n k : ℕ} (hn : 1 ≤ n) (hk1 : 1 ≤ k) (hkn : k ≤ n)
    {θ₀ : ℂ} (hθ₀ : θ₀ ∈ fpDisk n k) (r : ℕ) :
    fpIter n k θ₀ r =
      ((fun θ : ↥(fpDisk n k) ↦
        (⟨fpMap n k θ.1, fpMap_mapsTo_fpDisk hn hk1 hkn θ.2⟩ : ↥(fpDisk n k)))^[r]
        ⟨θ₀, hθ₀⟩).1 := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [fpIter_succ, Function.iterate_succ_apply', ih]

/-- Convergence of the iteration `fpIter n k θ₀` to `fpFixedPoint n k` from any starting point
$\theta_0 \in D_{n,k}$. -/
theorem tendsto_fpIter_fpFixedPoint {n k : ℕ} (hn : 1 ≤ n) (hk1 : 1 ≤ k) (hkn : k ≤ n)
    {θ₀ : ℂ} (hθ₀ : θ₀ ∈ fpDisk n k) :
    Filter.Tendsto (fpIter n k θ₀) Filter.atTop (nhds (fpFixedPoint n k)) := by
  rw [fpFixedPoint, dite_eq_left ⟨hn, hk1, hkn⟩]
  have ht := @ContractingWith.tendsto_iterate_fixedPoint ↥(fpDisk n k) _
    ⟨fpKappa n, fpKappa_nonneg n⟩
    (fun θ ↦ ⟨fpMap n k θ.1, fpMap_mapsTo_fpDisk hn hk1 hkn θ.2⟩)
    (fpDisk_contractingWith n k hn hk1 hkn)
    ⟨⟨fpCenter n k, fpCenter_mem_fpDisk n k⟩⟩
    (fpDisk_completeSpace n k)
    ⟨θ₀, hθ₀⟩
  have hcont := continuous_subtype_val.continuousAt.tendsto.comp ht
  refine hcont.congr fun r ↦ ?_
  exact (fpIter_eq_iterate hn hk1 hkn hθ₀ r).symm

private lemma norm_fpIter_step_le {n k : ℕ} (hn : 1 ≤ n) (hk1 : 1 ≤ k) (hkn : k ≤ n)
    {θ₀ : ℂ} (hθ₀ : θ₀ ∈ fpDisk n k) (r : ℕ) :
    ‖fpIter n k θ₀ (r + 1) - fpIter n k θ₀ r‖ ≤ fpKappa n ^ r * ‖fpIter n k θ₀ 1 - θ₀‖ := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [fpIter_succ, fpIter_succ]
    have hlip := fpMap_lipschitz_on_fpDisk hn hk1 hkn _
      (fpIter_mem_fpDisk hn hk1 hkn hθ₀ (r + 1)) _ (fpIter_mem_fpDisk hn hk1 hkn hθ₀ r)
    calc ‖fpMap n k (fpIter n k θ₀ (r + 1)) - fpMap n k (fpIter n k θ₀ r)‖
        ≤ fpKappa n * ‖fpIter n k θ₀ (r + 1) - fpIter n k θ₀ r‖ := hlip
      _ ≤ fpKappa n * (fpKappa n ^ r * ‖fpIter n k θ₀ 1 - θ₀‖) := by
          gcongr
          exact fpKappa_nonneg n
      _ = fpKappa n ^ (r + 1) * ‖fpIter n k θ₀ 1 - θ₀‖ := by ring

private lemma norm_sub_fpFixedPoint_le_step {n k : ℕ} (hn : 1 ≤ n) (hk1 : 1 ≤ k) (hkn : k ≤ n)
    {θ : ℂ} (hθ : θ ∈ fpDisk n k) :
    ‖θ - fpFixedPoint n k‖ ≤ ‖fpMap n k θ - θ‖ / (1 - fpKappa n) := by
  have h1k : 0 < 1 - fpKappa n := sub_pos.mpr (fpKappa_lt_one hn)
  have htri : ‖θ - fpFixedPoint n k‖ ≤
      ‖fpMap n k θ - θ‖ + ‖fpMap n k θ - fpMap n k (fpFixedPoint n k)‖ := by
    rw [fpMap_fpFixedPoint hn hk1 hkn]
    calc ‖θ - fpFixedPoint n k‖
        = ‖-(fpMap n k θ - θ) + (fpMap n k θ - fpFixedPoint n k)‖ := by ring_nf
      _ ≤ ‖-(fpMap n k θ - θ)‖ + ‖fpMap n k θ - fpFixedPoint n k‖ := norm_add_le _ _
      _ = ‖fpMap n k θ - θ‖ + ‖fpMap n k θ - fpFixedPoint n k‖ := by rw [norm_neg]
  have hlip := fpMap_lipschitz_on_fpDisk hn hk1 hkn θ hθ (fpFixedPoint n k)
    (fpFixedPoint_mem_fpDisk hn hk1 hkn)
  have hmul : (1 - fpKappa n) * ‖θ - fpFixedPoint n k‖ ≤ ‖fpMap n k θ - θ‖ := by linarith
  exact (le_div_iff₀' h1k).mpr hmul

/-- A priori geometric error estimate
$\|\theta_r^{(k)} - \theta_*^{(k)}\| \le \frac{\kappa_n^r}{1 - \kappa_n}
\|\theta_1^{(k)} - \theta_0\|$. -/
theorem norm_fpIter_sub_fpFixedPoint_le {n k : ℕ} (hn : 1 ≤ n) (hk1 : 1 ≤ k) (hkn : k ≤ n)
    {θ₀ : ℂ} (hθ₀ : θ₀ ∈ fpDisk n k) (r : ℕ) :
    ‖fpIter n k θ₀ r - fpFixedPoint n k‖ ≤
      fpKappa n ^ r / (1 - fpKappa n) * ‖fpIter n k θ₀ 1 - θ₀‖ := by
  have h1k : 0 < 1 - fpKappa n := sub_pos.mpr (fpKappa_lt_one hn)
  have h1 := norm_sub_fpFixedPoint_le_step hn hk1 hkn (fpIter_mem_fpDisk hn hk1 hkn hθ₀ r)
  have h2 := norm_fpIter_step_le hn hk1 hkn hθ₀ r
  rw [← fpIter_succ] at h1
  calc ‖fpIter n k θ₀ r - fpFixedPoint n k‖
      ≤ ‖fpIter n k θ₀ (r + 1) - fpIter n k θ₀ r‖ / (1 - fpKappa n) := h1
    _ ≤ (fpKappa n ^ r * ‖fpIter n k θ₀ 1 - θ₀‖) / (1 - fpKappa n) := by gcongr
    _ = fpKappa n ^ r / (1 - fpKappa n) * ‖fpIter n k θ₀ 1 - θ₀‖ := by ring

/-! ### Complete Zero Set, Simplicity, and Limit Representation -/

/-- Branch zero $x_k = 2 i \cos \theta_*^{(k)}$ of $\mathcal{L}_n$ associated with the $k$-th
fixed point. -/
noncomputable def fpZero (n k : ℕ) : ℂ :=
  2 * Complex.I * Complex.cos (fpFixedPoint n k)

/-- Definitional unfolding of `fpZero`. -/
theorem fpZero_def (n k : ℕ) :
    fpZero n k = 2 * Complex.I * Complex.cos (fpFixedPoint n k) := rfl

private lemma re_mem_fpDisk_bounds {n k : ℕ} {θ : ℂ} (hθ : θ ∈ fpDisk n k) :
    ((k : ℝ) * Real.pi - 1) / (n + 1 : ℝ) ≤ θ.re ∧
      θ.re ≤ ((k : ℝ) * Real.pi + 1) / (n + 1 : ℝ) := by
  rw [mem_fpDisk_iff] at hθ
  have hre : |θ.re - (k : ℝ) * Real.pi / (n + 1 : ℝ)| ≤ 1 / (n + 1 : ℝ) := by
    rw [← re_fpCenter n k, ← Complex.sub_re]
    exact (Complex.abs_re_le_norm _).trans hθ
  rcases abs_le.mp hre with ⟨hl, hr⟩
  constructor <;> linarith [show ((k : ℝ) * Real.pi - 1) / (n + 1 : ℝ) =
    (k : ℝ) * Real.pi / (n + 1 : ℝ) - 1 / (n + 1 : ℝ) by ring,
    show ((k : ℝ) * Real.pi + 1) / (n + 1 : ℝ) =
    (k : ℝ) * Real.pi / (n + 1 : ℝ) + 1 / (n + 1 : ℝ) by ring]

private lemma re_mem_fpDisk_strip {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) {θ : ℂ}
    (hθ : θ ∈ fpDisk n k) : 0 < θ.re ∧ θ.re < Real.pi := by
  rcases re_mem_fpDisk_bounds hθ with ⟨hl, hr⟩
  have hpi : 3 < Real.pi := Real.pi_gt_three
  have hden : (0 : ℝ) < n + 1 := by positivity
  have hk1' : (1 : ℝ) ≤ k := Nat.one_le_cast.mpr hk1
  have hkn' : (k : ℝ) ≤ n := Nat.cast_le.mpr hkn
  constructor
  · have hnum : 0 < (k : ℝ) * Real.pi - 1 := by nlinarith
    exact lt_of_lt_of_le (div_pos hnum hden) hl
  · have hnum : (k : ℝ) * Real.pi + 1 < Real.pi * (n + 1 : ℝ) := by nlinarith
    have hlt : ((k : ℝ) * Real.pi + 1) / (n + 1 : ℝ) < Real.pi := by
      rw [div_lt_iff₀ hden]
      exact hnum
    exact lt_of_le_of_lt hr hlt

private lemma sin_ne_zero_of_re_strip {θ : ℂ} (h0 : 0 < θ.re) (hpi : θ.re < Real.pi) :
    Complex.sin θ ≠ 0 := by
  rw [Complex.sin_ne_zero_iff]
  intro m hm
  have hre := congr_arg Complex.re hm
  simp only [Complex.mul_re, Complex.intCast_re, Complex.ofReal_re, Complex.intCast_im,
    Complex.ofReal_im, mul_zero, sub_zero] at hre
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  rcases le_or_gt m 0 with hm0 | hm1
  · have hm' : (m : ℝ) ≤ 0 := Int.cast_nonpos.mpr hm0
    nlinarith
  · have hm' : (1 : ℝ) ≤ m := Int.cast_one_le_of_pos hm1
    nlinarith

private lemma fpDisk_disjoint {n k₁ k₂ : ℕ} (hk : k₁ ≠ k₂) {θ : ℂ}
    (h1 : θ ∈ fpDisk n k₁) (h2 : θ ∈ fpDisk n k₂) : False := by
  wlog hlt : k₁ < k₂ generalizing k₁ k₂
  · exact this hk.symm h2 h1 (lt_of_le_of_ne (not_lt.mp hlt) hk.symm)
  rcases re_mem_fpDisk_bounds h1 with ⟨_, hr1⟩
  rcases re_mem_fpDisk_bounds h2 with ⟨hl2, _⟩
  have hpi : 3 < Real.pi := Real.pi_gt_three
  have hden : (0 : ℝ) < n + 1 := by positivity
  have hk_diff : (1 : ℝ) ≤ (k₂ : ℝ) - k₁ := by
    have : k₁ + 1 ≤ k₂ := hlt
    have : (k₁ : ℝ) + 1 ≤ k₂ := by exact_mod_cast this
    linarith
  have hnum : (k₁ : ℝ) * Real.pi + 1 < (k₂ : ℝ) * Real.pi - 1 := by nlinarith
  have hdiv : ((k₁ : ℝ) * Real.pi + 1) / (n + 1 : ℝ) <
      ((k₂ : ℝ) * Real.pi - 1) / (n + 1 : ℝ) :=
    div_lt_div_of_pos_right hnum hden
  linarith

private lemma cos_injOn_re_strip :
    Set.InjOn Complex.cos {θ : ℂ | 0 < θ.re ∧ θ.re < Real.pi} := by
  rintro θ ⟨hθ0, hθpi⟩ η ⟨hη0, hηpi⟩ hcos
  rw [Complex.cos_eq_cos_iff] at hcos
  rcases hcos with ⟨m, h | h⟩
  · have hre := congr_arg Complex.re h
    simp only [Complex.add_re, Complex.mul_re, Complex.re_ofNat, Complex.intCast_re,
      Complex.ofReal_re, Complex.im_ofNat, Complex.intCast_im, mul_zero, sub_zero,
      Complex.ofReal_im] at hre
    have hm0 : m = 0 := by
      by_contra hm
      rcases lt_or_gt_of_ne hm with hm_neg | hm_pos
      · have : (m : ℝ) ≤ -1 := Int.cast_le_neg_one_of_neg hm_neg
        nlinarith [Real.pi_pos]
      · have : (1 : ℝ) ≤ m := Int.cast_one_le_of_pos hm_pos
        nlinarith [Real.pi_pos]
    subst hm0
    simp only [Int.cast_zero, mul_zero, zero_mul, zero_add] at h
    exact h.symm
  · have hre := congr_arg Complex.re h
    simp only [Complex.sub_re, Complex.mul_re, Complex.re_ofNat, Complex.intCast_re,
      Complex.ofReal_re, Complex.im_ofNat, Complex.intCast_im, mul_zero, sub_zero,
      Complex.ofReal_im] at hre
    exfalso
    rcases le_or_gt m 0 with hm_nonpos | hm_pos
    · have : (m : ℝ) ≤ 0 := Int.cast_nonpos.mpr hm_nonpos
      nlinarith [Real.pi_pos]
    · have : (1 : ℝ) ≤ m := Int.cast_one_le_of_pos hm_pos
      nlinarith [Real.pi_pos]

/-- The branch zeros `fpZero n k` for $k = 1, \ldots, n$ are pairwise distinct. -/
theorem fpZero_injOn {n : ℕ} (hn : 1 ≤ n) : Set.InjOn (fpZero n) (Set.Icc 1 n) := by
  rintro k₁ ⟨hk₁1, hk₁n⟩ k₂ ⟨hk₂1, hk₂n⟩ hzero
  by_contra hne
  have hmem1 := fpFixedPoint_mem_fpDisk hn hk₁1 hk₁n
  have hmem2 := fpFixedPoint_mem_fpDisk hn hk₂1 hk₂n
  have h2I : (2 : ℂ) * Complex.I ≠ 0 := mul_ne_zero two_ne_zero Complex.I_ne_zero
  have hcos : Complex.cos (fpFixedPoint n k₁) = Complex.cos (fpFixedPoint n k₂) :=
    mul_left_cancel₀ h2I (by simpa [fpZero_def] using hzero)
  have hfp_eq : fpFixedPoint n k₁ = fpFixedPoint n k₂ :=
    cos_injOn_re_strip (re_mem_fpDisk_strip hk₁1 hk₁n hmem1)
      (re_mem_fpDisk_strip hk₂1 hk₂n hmem2) hcos
  exact fpDisk_disjoint hne hmem1 (hfp_eq ▸ hmem2)

/-- Every branch point `fpZero n k` ($1 \le k \le n$) is a zero of $\mathcal{L}_n$. -/
theorem eval_leonardoPoly_fpZero {n k : ℕ} (hn : 1 ≤ n) (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    (Polynomial.leonardoPoly ℂ n).eval (fpZero n k) = 0 := by
  rw [fpZero_def]
  have hmem := fpFixedPoint_mem_fpDisk hn hk1 hkn
  rcases re_mem_fpDisk_strip hk1 hkn hmem with ⟨h0, hpi⟩
  have hsin : Complex.sin (fpFixedPoint n k) ≠ 0 := sin_ne_zero_of_re_strip h0 hpi
  have hw : ‖fpLambda n * Complex.sin (fpFixedPoint n k)‖ < 1 :=
    (norm_fpLambda_mul_sin_le hn k hmem).trans_lt (by norm_num)
  rw [eval_leonardoPoly_two_mul_I_mul_cos_eq_zero_iff n hsin,
    sin_eq_fpLambda_mul_sin_iff_exists_fpMap n hw]
  exact ⟨(k : ℤ), (fpMap_fpFixedPoint hn hk1 hkn).symm⟩

private lemma roots_toFinset_eq_image_fpZero (m : ℕ) :
    (Polynomial.leonardoPoly ℂ (m + 1)).roots.toFinset =
      (Finset.Icc 1 (m + 1)).image (fpZero (m + 1)) ∧
    (Polynomial.leonardoPoly ℂ (m + 1)).roots.Nodup := by
  have hn : 1 ≤ m + 1 := Nat.le_add_left 1 m
  let P : Polynomial ℂ := Polynomial.leonardoPoly ℂ (m + 1)
  have hP_ne : P ≠ 0 := Polynomial.leonardoPoly_ne_zero ℂ (m + 1)
  have hdeg : P.natDegree = m + 1 := Polynomial.natDegree_leonardoPoly_succ ℂ m
  let S : Finset ℂ := (Finset.Icc 1 (m + 1)).image (fpZero (m + 1))
  have hS_card : S.card = m + 1 := by
    rw [Finset.card_image_of_injOn (by simpa using fpZero_injOn hn), Nat.card_Icc]
    omega
  have hS_sub : S ⊆ P.roots.toFinset := by
    intro z hz
    rw [Finset.mem_image] at hz
    rcases hz with ⟨k, hk, rfl⟩
    rw [Finset.mem_Icc] at hk
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hP_ne, Polynomial.IsRoot]
    exact eval_leonardoPoly_fpZero hn hk.1 hk.2
  have hcard_le : P.roots.toFinset.card ≤ S.card := by
    calc P.roots.toFinset.card
        ≤ P.roots.card := Multiset.toFinset_card_le P.roots
      _ ≤ P.natDegree := Polynomial.card_roots' P
      _ = S.card := hdeg.trans hS_card.symm
  have hS_eq : S = P.roots.toFinset := Finset.eq_of_subset_of_card_le hS_sub hcard_le
  have hnodup : P.roots.Nodup := by
    rw [← Multiset.toFinset_card_eq_card_iff_nodup]
    have h1 : S.card ≤ P.roots.toFinset.card := Finset.card_le_card hS_sub
    have h2 : P.roots.toFinset.card ≤ P.roots.card := Multiset.toFinset_card_le P.roots
    have h3 : P.roots.card ≤ P.natDegree := Polynomial.card_roots' P
    omega
  exact ⟨hS_eq.symm, hnodup⟩

/-- For every $n \ge 1$, the complex zero set of $\mathcal{L}_n$ equals the image of
$\{1, \ldots, n\}$ under `fpZero n`. -/
theorem leonardoPoly_zeroSet_eq_image_fpZero {n : ℕ} (hn : 1 ≤ n) :
    {z : ℂ | (Polynomial.leonardoPoly ℂ n).eval z = 0} = (fpZero n) '' Set.Icc 1 n := by
  obtain ⟨m, hm⟩ : ∃ m, n = m + 1 := ⟨n - 1, (Nat.sub_add_cancel hn).symm⟩
  subst hm
  have hP_ne : Polynomial.leonardoPoly ℂ (m + 1) ≠ 0 :=
    Polynomial.leonardoPoly_ne_zero ℂ (m + 1)
  have hS_eq := (roots_toFinset_eq_image_fpZero m).1
  ext z
  simp only [Set.mem_ofPred_eq, Set.mem_image, Set.mem_Icc]
  have hz_mem : z ∈ (Polynomial.leonardoPoly ℂ (m + 1)).roots.toFinset ↔
      z ∈ (Finset.Icc 1 (m + 1)).image (fpZero (m + 1)) := by
    rw [hS_eq]
  rw [Multiset.mem_toFinset, Polynomial.mem_roots hP_ne, Polynomial.IsRoot] at hz_mem
  simpa using hz_mem

/-- Every complex zero of $\mathcal{L}_n$ ($n \ge 1$) is simple (has multiplicity $1$). -/
theorem leonardoPoly_rootMultiplicity_eq_one {n : ℕ} (hn : 1 ≤ n) {z : ℂ}
    (hz : (Polynomial.leonardoPoly ℂ n).eval z = 0) :
    (Polynomial.leonardoPoly ℂ n).rootMultiplicity z = 1 := by
  obtain ⟨m, hm⟩ : ∃ m, n = m + 1 := ⟨n - 1, (Nat.sub_add_cancel hn).symm⟩
  subst hm
  have hP_ne : Polynomial.leonardoPoly ℂ (m + 1) ≠ 0 :=
    Polynomial.leonardoPoly_ne_zero ℂ (m + 1)
  have hnodup := (roots_toFinset_eq_image_fpZero m).2
  have hcount_le : (Polynomial.leonardoPoly ℂ (m + 1)).roots.count z ≤ 1 :=
    Multiset.nodup_iff_count_le_one.mp hnodup z
  have hpos : 0 < (Polynomial.leonardoPoly ℂ (m + 1)).rootMultiplicity z :=
    (Polynomial.rootMultiplicity_pos hP_ne).mpr hz
  have hcnt : (Polynomial.leonardoPoly ℂ (m + 1)).roots.count z =
      (Polynomial.leonardoPoly ℂ (m + 1)).rootMultiplicity z :=
    Polynomial.count_roots _
  omega

/-- Convergence of $2i \cos(\theta_r^{(k)})$ to the branch zero `fpZero n k` as $r \to \infty$. -/
theorem tendsto_two_mul_I_mul_cos_fpIter {n k : ℕ} (hn : 1 ≤ n) (hk1 : 1 ≤ k) (hkn : k ≤ n)
    {θ₀ : ℂ} (hθ₀ : θ₀ ∈ fpDisk n k) :
    Filter.Tendsto (fun r ↦ 2 * Complex.I * Complex.cos (fpIter n k θ₀ r))
      Filter.atTop (nhds (fpZero n k)) := by
  rw [fpZero_def]
  have hcont : Continuous (fun θ : ℂ ↦ 2 * Complex.I * Complex.cos θ) :=
    continuous_const.mul Complex.continuous_cos
  exact hcont.continuousAt.tendsto.comp (tendsto_fpIter_fpFixedPoint hn hk1 hkn hθ₀)

/-! ### Branch Symmetries and Real/Imaginary Structure -/

private lemma fpCenter_reflect {n k : ℕ} (hkn : k ≤ n) :
    fpCenter n (n + 1 - k) = Real.pi - fpCenter n k := by
  rw [fpCenter_def, fpCenter_def]
  have hk_le : k ≤ n + 1 := Nat.le_succ_of_le hkn
  have hcast : ((n + 1 - k : ℕ) : ℂ) = (n : ℂ) + 1 - k := by
    rw [Nat.cast_sub hk_le]
    push_cast
    rfl
  have hn1 : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  rw [hcast]
  field_simp

private lemma conj_fpCenter (n k : ℕ) :
    starRingEnd ℂ (fpCenter n k) = fpCenter n k := by
  rw [fpCenter_def]
  simp

private lemma reflect_mem_fpDisk {n k : ℕ} (hkn : k ≤ n) {θ : ℂ} (hθ : θ ∈ fpDisk n k) :
    Real.pi - starRingEnd ℂ θ ∈ fpDisk n (n + 1 - k) := by
  rw [mem_fpDisk_iff] at hθ ⊢
  rw [fpCenter_reflect hkn]
  have hsub : Real.pi - starRingEnd ℂ θ - (Real.pi - fpCenter n k) =
      -starRingEnd ℂ (θ - fpCenter n k) := by
    rw [map_sub, conj_fpCenter]
    ring
  rw [hsub, norm_neg, Complex.norm_conj]
  exact hθ

private lemma fpMap_reflect {n k : ℕ} (hn : 1 ≤ n) (hkn : k ≤ n) {θ : ℂ}
    (hθ : θ ∈ fpDisk n k) :
    fpMap n (n + 1 - k) (Real.pi - starRingEnd ℂ θ) = Real.pi - starRingEnd ℂ (fpMap n k θ) := by
  have hw_lt : ‖fpLambda n * Complex.sin θ‖ < 1 :=
    (norm_fpLambda_mul_sin_le hn k hθ).trans_lt (by norm_num)
  have hsin_ref : Complex.sin (Real.pi - starRingEnd ℂ θ) = starRingEnd ℂ (Complex.sin θ) := by
    rw [Complex.sin_pi_sub, Complex.sin_conj]
  have hsign_sq : (-1 : ℂ) ^ n * (-1 : ℂ) ^ n = 1 := by
    rw [← mul_pow]
    norm_num
  have hlam : fpLambda n * Complex.sin (Real.pi - starRingEnd ℂ θ) =
      (-1 : ℂ) ^ n * starRingEnd ℂ (fpLambda n * Complex.sin θ) := by
    rw [hsin_ref, map_mul, conj_fpLambda]
    calc fpLambda n * starRingEnd ℂ (Complex.sin θ)
        = ((-1 : ℂ) ^ n * (-1 : ℂ) ^ n) * (fpLambda n * starRingEnd ℂ (Complex.sin θ)) := by
          rw [hsign_sq, one_mul]
      _ = (-1 : ℂ) ^ n * ((-1 : ℂ) ^ n * fpLambda n * starRingEnd ℂ (Complex.sin θ)) := by ring
  have harcsin :
      Complex.arcsin (fpLambda n * Complex.sin (Real.pi - starRingEnd ℂ θ)) =
        (-1 : ℂ) ^ n * starRingEnd ℂ (Complex.arcsin (fpLambda n * Complex.sin θ)) := by
    rw [hlam]
    have hw_conj : ‖starRingEnd ℂ (fpLambda n * Complex.sin θ)‖ < 1 := by
      simpa using hw_lt
    rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · have hpow : (-1 : ℂ) ^ (m + m) = 1 := by
        rw [show m + m = 2 * m by ring, pow_mul]
        norm_num
      rw [hpow, one_mul, one_mul, Complex.arcsin_conj_of_norm_lt_one hw_lt]
    · have hpow : (-1 : ℂ) ^ (2 * m + 1) = -1 := by
        rw [pow_succ, pow_mul]
        norm_num
      rw [hpow, neg_one_mul, neg_one_mul, Complex.arcsin_neg_of_norm_lt_one hw_conj,
        Complex.arcsin_conj_of_norm_lt_one hw_lt]
  have hpow_j : (-1 : ℂ) ^ ((n + 1 - k : ℕ) : ℤ) * (-1 : ℂ) ^ n = -(-1 : ℂ) ^ (k : ℤ) := by
    rw [zpow_natCast, zpow_natCast, ← pow_add, show n + 1 - k + n = 2 * n + 1 - k by omega]
    have hsq_k : (-1 : ℂ) ^ k * (-1 : ℂ) ^ k = 1 := by
      rw [← mul_pow]
      norm_num
    have hmul : (-1 : ℂ) ^ (2 * n + 1 - k) * (-1 : ℂ) ^ k = -1 := by
      rw [← pow_add, show 2 * n + 1 - k + k = 2 * n + 1 by omega, pow_succ, pow_mul]
      norm_num
    calc (-1 : ℂ) ^ (2 * n + 1 - k)
        = (-1 : ℂ) ^ (2 * n + 1 - k) * ((-1 : ℂ) ^ k * (-1 : ℂ) ^ k) := by rw [hsq_k, mul_one]
      _ = ((-1 : ℂ) ^ (2 * n + 1 - k) * (-1 : ℂ) ^ k) * (-1 : ℂ) ^ k := by ring
      _ = -(-1 : ℂ) ^ k := by rw [hmul, neg_one_mul]
  have hjk : (n : ℤ) + 1 - k = ((n + 1 - k : ℕ) : ℤ) := by omega
  rw [fpMap_def, fpMap_def, harcsin, hjk]
  simp only [map_div₀, map_add, map_mul, map_intCast, Complex.conj_ofReal, map_zpow₀, map_neg,
    map_one, map_natCast]
  have hj_pi : (((n + 1 - k : ℕ) : ℤ) : ℂ) * Real.pi = ((n : ℂ) + 1 - k) * Real.pi := by
    rw [Int.cast_natCast, Nat.cast_sub (Nat.le_succ_of_le hkn)]
    push_cast
    rfl
  have hrearr :
      (-1 : ℂ) ^ ((n + 1 - k : ℕ) : ℤ) *
        ((-1 : ℂ) ^ n * starRingEnd ℂ (Complex.arcsin (fpLambda n * Complex.sin θ))) =
      -(-1 : ℂ) ^ (k : ℤ) * starRingEnd ℂ (Complex.arcsin (fpLambda n * Complex.sin θ)) := by
    rw [← mul_assoc, hpow_j]
  have hn1 : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  rw [hj_pi, hrearr]
  field_simp
  push_cast
  ring

/-- Reflection symmetry $\theta_*^{(n + 1 - k)} = \pi - \overline{\theta_*^{(k)}}$ between paired
branch fixed points. -/
theorem fpFixedPoint_symm {n k : ℕ} (hn : 1 ≤ n) (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    fpFixedPoint n (n + 1 - k) = Real.pi - starRingEnd ℂ (fpFixedPoint n k) := by
  have hj1 : 1 ≤ n + 1 - k := by omega
  have hjn : n + 1 - k ≤ n := by omega
  have hmem : Real.pi - starRingEnd ℂ (fpFixedPoint n k) ∈ fpDisk n (n + 1 - k) :=
    reflect_mem_fpDisk hkn (fpFixedPoint_mem_fpDisk hn hk1 hkn)
  have hjk : (n : ℤ) + 1 - k = ((n + 1 - k : ℕ) : ℤ) := by omega
  have hfp : fpMap n ((n + 1 - k : ℕ) : ℤ) (Real.pi - starRingEnd ℂ (fpFixedPoint n k)) =
      Real.pi - starRingEnd ℂ (fpFixedPoint n k) := by
    rw [← hjk, fpMap_reflect hn hkn (fpFixedPoint_mem_fpDisk hn hk1 hkn),
      fpMap_fpFixedPoint hn hk1 hkn]
  exact (fpFixedPoint_unique hn hj1 hjn hmem hfp).symm

/-- Conjugate symmetry $x_{n + 1 - k} = \overline{x_k}$ between paired zeros of
$\mathcal{L}_n$. -/
theorem fpZero_symm {n k : ℕ} (hn : 1 ≤ n) (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    fpZero n (n + 1 - k) = starRingEnd ℂ (fpZero n k) := by
  rw [fpZero_def, fpZero_def, fpFixedPoint_symm hn hk1 hkn, Complex.cos_pi_sub,
    Complex.cos_conj]
  simp only [map_mul, map_ofNat, Complex.conj_I]
  ring

/-- For odd degree $n$, the central branch $k = (n + 1) / 2$ yields a positive real zero of
$\mathcal{L}_n$. -/
theorem fpZero_midpoint_pos_real {n : ℕ} (hn : Odd n) :
    (fpZero n ((n + 1) / 2)).im = 0 ∧
      0 < (fpZero n ((n + 1) / 2)).re ∧
      (Polynomial.leonardoPoly ℝ n).eval (fpZero n ((n + 1) / 2)).re = 0 := by
  rcases hn with ⟨m, rfl⟩
  have hn1 : 1 ≤ 2 * m + 1 := by omega
  have hk_eq : (2 * m + 1 + 1) / 2 = m + 1 := by omega
  rw [hk_eq]
  have hk1 : 1 ≤ m + 1 := by omega
  have hkn : m + 1 ≤ 2 * m + 1 := by omega
  have hsymm : fpZero (2 * m + 1) (m + 1) = starRingEnd ℂ (fpZero (2 * m + 1) (m + 1)) := by
    have h := fpZero_symm hn1 hk1 hkn
    rwa [show 2 * m + 1 + 1 - (m + 1) = m + 1 by omega] at h
  have him : (fpZero (2 * m + 1) (m + 1)).im = 0 := by
    have h := congr_arg Complex.im hsymm
    simp only [Complex.conj_im] at h
    linarith
  set x : ℝ := (fpZero (2 * m + 1) (m + 1)).re
  have hx_eq : ((x : ℝ) : ℂ) = fpZero (2 * m + 1) (m + 1) :=
    Complex.ext rfl him.symm
  have heval_c : (Polynomial.leonardoPoly ℂ (2 * m + 1)).eval ((x : ℝ) : ℂ) = 0 := by
    rw [hx_eq]
    exact eval_leonardoPoly_fpZero hn1 hk1 hkn
  have heval_r : (Polynomial.leonardoPoly ℝ (2 * m + 1)).eval x = 0 := by
    have hmap : (Polynomial.leonardoPoly ℂ (2 * m + 1)).eval ((x : ℝ) : ℂ) =
        algebraMap ℝ ℂ ((Polynomial.leonardoPoly ℝ (2 * m + 1)).eval x) := by
      rw [← Polynomial.map_leonardoPoly (algebraMap ℝ ℂ) (2 * m + 1), Polynomial.eval_map,
        ← Complex.coe_algebraMap, Polynomial.eval₂_hom]
    apply Complex.ofReal_injective
    rw [Complex.ofReal_zero, ← Complex.coe_algebraMap, ← hmap, heval_c]
  have hx_pos : 0 < x := by
    by_contra hx_nonpos
    push Not at hx_nonpos
    rw [Polynomial.leonardoPoly_eq_sum, Polynomial.eval_sub, Polynomial.eval_mul,
      Polynomial.eval_ofNat, Polynomial.eval_one] at heval_r
    have hsum_eval :
        (∑ j ∈ Finset.range ((2 * m + 1) / 2 + 1),
          Polynomial.C (((2 * m + 1 - j).choose j : ℝ)) *
            Polynomial.X ^ (2 * m + 1 - 2 * j)).eval x =
        ∑ j ∈ Finset.range ((2 * m + 1) / 2 + 1),
          ((2 * m + 1 - j).choose j : ℝ) * x ^ (2 * m + 1 - 2 * j) := by
      change (Polynomial.evalRingHom x) _ = _
      rw [map_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      change Polynomial.eval x
        (Polynomial.C (((2 * m + 1 - j).choose j : ℝ)) *
          Polynomial.X ^ (2 * m + 1 - 2 * j)) = _
      simp
    rw [hsum_eval] at heval_r
    have hsum_nonpos :
        ∑ j ∈ Finset.range ((2 * m + 1) / 2 + 1),
          ((2 * m + 1 - j).choose j : ℝ) * x ^ (2 * m + 1 - 2 * j) ≤ 0 := by
      refine Finset.sum_nonpos fun j hj ↦ ?_
      rw [Finset.mem_range] at hj
      have hj_le : j ≤ m := by omega
      have hodd : Odd (2 * m + 1 - 2 * j) := ⟨m - j, by omega⟩
      exact mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (hodd.pow_nonpos hx_nonpos)
    linarith
  exact ⟨him, hx_pos, heval_r⟩

/-- For even degree $n \ge 1$, the paired zeros satisfy $x_{n + 1 - k} = -x_k$. -/
theorem fpZero_even_neg {n k : ℕ} (hn1 : 1 ≤ n) (hne : Even n) (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    fpZero n (n + 1 - k) = -fpZero n k := by
  rcases hne with ⟨m, rfl⟩
  have hlam_conj : starRingEnd ℂ (fpLambda (m + m)) = fpLambda (m + m) := by
    rw [conj_fpLambda]
    have hpow : (-1 : ℂ) ^ (m + m) = 1 := by
      rw [show m + m = 2 * m by ring, pow_mul]
      norm_num
    rw [hpow, one_mul]
  set θ := fpFixedPoint (m + m) k
  have hmem : θ ∈ fpDisk (m + m) k := fpFixedPoint_mem_fpDisk hn1 hk1 hkn
  have hconj_mem : starRingEnd ℂ θ ∈ fpDisk (m + m) k := by
    rw [mem_fpDisk_iff] at hmem ⊢
    rw [← conj_fpCenter (m + m) k, ← map_sub, Complex.norm_conj]
    exact hmem
  have hw_lt : ‖fpLambda (m + m) * Complex.sin θ‖ < 1 :=
    (norm_fpLambda_mul_sin_le hn1 k hmem).trans_lt (by norm_num)
  have hconj_fp : fpMap (m + m) k (starRingEnd ℂ θ) = starRingEnd ℂ θ := by
    have harg : fpLambda (m + m) * Complex.sin (starRingEnd ℂ θ) =
        starRingEnd ℂ (fpLambda (m + m) * Complex.sin θ) := by
      rw [Complex.sin_conj, map_mul, hlam_conj]
    have hmap_conj : fpMap (m + m) k (starRingEnd ℂ θ) = starRingEnd ℂ (fpMap (m + m) k θ) := by
      rw [fpMap_def, fpMap_def, harg, Complex.arcsin_conj_of_norm_lt_one hw_lt]
      simp only [map_div₀, map_add, map_mul, map_intCast, Complex.conj_ofReal, map_zpow₀, map_neg,
        map_one, map_natCast]
    rw [hmap_conj, fpMap_fpFixedPoint hn1 hk1 hkn]
  have hθ_real : starRingEnd ℂ θ = θ :=
    fpFixedPoint_unique hn1 hk1 hkn hconj_mem hconj_fp
  have hzero_conj : starRingEnd ℂ (fpZero (m + m) k) = -fpZero (m + m) k := by
    rw [fpZero_def, map_mul, map_mul, map_ofNat, Complex.conj_I, ← Complex.cos_conj]
    change 2 * -Complex.I * Complex.cos (starRingEnd ℂ θ) = -(2 * Complex.I * Complex.cos θ)
    rw [hθ_real]
    ring
  rw [fpZero_symm hn1 hk1 hkn, hzero_conj]

/-- Symmetry $\theta_r^{(n + 1 - k)} = \pi - \overline{\theta_r^{(k)}}$ along iterations
initialized at the disk centers. -/
theorem fpIter_center_symm {n k : ℕ} (hn : 1 ≤ n) (hk1 : 1 ≤ k) (hkn : k ≤ n) (r : ℕ) :
    fpIter n (n + 1 - k) (fpCenter n (n + 1 - k)) r =
      Real.pi - starRingEnd ℂ (fpIter n k (fpCenter n k) r) := by
  induction r with
  | zero =>
    rw [fpIter_zero, fpIter_zero, fpCenter_reflect hkn, conj_fpCenter]
  | succ r ih =>
    rw [fpIter_succ, fpIter_succ, ih]
    exact fpMap_reflect hn hkn (fpIter_mem_fpDisk hn hk1 hkn (fpCenter_mem_fpDisk n k) r)

/-! ### Vertical Strip Localization and Asymptotic Concentration -/

/-- Every complex zero $z$ of $\mathcal{L}_n$ ($n \ge 1$) satisfies
$|\mathrm{Re}\, z| \le 2 \sinh(1 / (n + 1))$. -/
theorem abs_re_le_of_eval_leonardoPoly_eq_zero {n : ℕ} (hn : 1 ≤ n) {z : ℂ}
    (hz : (Polynomial.leonardoPoly ℂ n).eval z = 0) :
    |z.re| ≤ 2 * Real.sinh (1 / (n + 1 : ℝ)) := by
  have hz_img : z ∈ (fpZero n) '' Set.Icc 1 n := by
    rw [← leonardoPoly_zeroSet_eq_image_fpZero hn]
    exact hz
  rcases hz_img with ⟨k, ⟨hk1, hkn⟩, rfl⟩
  set θ := fpFixedPoint n k
  have hmem : θ ∈ fpDisk n k := fpFixedPoint_mem_fpDisk hn hk1 hkn
  have hcos : Complex.cos θ =
      ((Real.cos θ.re * Real.cosh θ.im : ℝ) : ℂ) -
        ((Real.sin θ.re * Real.sinh θ.im : ℝ) : ℂ) * Complex.I := by
    have h := Complex.cos_add_mul_I θ.re θ.im
    rw [Complex.re_add_im] at h
    rw [h]
    push_cast [Complex.ofReal_cos, Complex.ofReal_sin, Complex.ofReal_cosh, Complex.ofReal_sinh]
    ring
  have hre : (fpZero n k).re = 2 * Real.sin θ.re * Real.sinh θ.im := by
    rw [fpZero_def, hcos]
    simp only [Complex.mul_re, Complex.re_ofNat, Complex.I_re, mul_zero, Complex.im_ofNat,
      Complex.I_im, mul_one, zero_sub, Complex.sub_im, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, add_zero, sub_self]
    ring
  have him : |θ.im| ≤ 1 / (n + 1 : ℝ) := abs_im_le_of_mem_fpDisk hmem
  have hsinh : |Real.sinh θ.im| ≤ Real.sinh (1 / (n + 1 : ℝ)) := by
    rw [Real.abs_sinh]
    exact Real.sinh_le_sinh.mpr him
  rw [hre, abs_mul, abs_mul, abs_of_pos (by norm_num)]
  calc 2 * |Real.sin θ.re| * |Real.sinh θ.im|
      ≤ 2 * 1 * Real.sinh (1 / (n + 1 : ℝ)) := by
        gcongr
        exact Real.abs_sin_le_one θ.re
    _ = 2 * Real.sinh (1 / (n + 1 : ℝ)) := by ring

private lemma tendsto_two_mul_sinh_one_div_add_one :
    Filter.Tendsto (fun n : ℕ ↦ 2 * Real.sinh (1 / (n + 1 : ℝ))) Filter.atTop (nhds 0) := by
  have h0 : Filter.Tendsto (fun n : ℕ ↦ (1 / (n + 1 : ℝ))) Filter.atTop (nhds 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have h1 : Filter.Tendsto (fun n : ℕ ↦ 2 * Real.sinh (1 / (n + 1 : ℝ))) Filter.atTop
      (nhds (2 * Real.sinh 0)) :=
    (continuous_const.mul Real.continuous_sinh).continuousAt.tendsto.comp h0
  simpa using h1

/-- Maximum real-part magnitude over all zeros of $\mathcal{L}_n$ tends to $0$ as $n \to \infty$. -/
theorem tendsto_max_abs_re_leonardoPoly_zero :
    Filter.Tendsto
      (fun n : ℕ ↦
        ⨆ z : {w : ℂ // (Polynomial.leonardoPoly ℂ n).eval w = 0}, |(z : ℂ).re|)
      Filter.atTop (nhds 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    tendsto_two_mul_sinh_one_div_add_one ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hne : Nonempty {w : ℂ // (Polynomial.leonardoPoly ℂ n).eval w = 0} :=
      ⟨⟨fpZero n 1, eval_leonardoPoly_fpZero hn le_rfl hn⟩⟩
    have hbdd : BddAbove (Set.range
        (fun z : {w : ℂ // (Polynomial.leonardoPoly ℂ n).eval w = 0} ↦ |(z : ℂ).re|)) :=
      ⟨2 * Real.sinh (1 / (n + 1 : ℝ)), by
        rintro _ ⟨z, rfl⟩
        exact abs_re_le_of_eval_leonardoPoly_eq_zero hn z.2⟩
    rcases hne with ⟨z₀⟩
    exact le_trans (abs_nonneg _) (le_ciSup hbdd z₀)
  · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hne : Nonempty {w : ℂ // (Polynomial.leonardoPoly ℂ n).eval w = 0} :=
      ⟨⟨fpZero n 1, eval_leonardoPoly_fpZero hn le_rfl hn⟩⟩
    exact ciSup_le fun z ↦ abs_re_le_of_eval_leonardoPoly_eq_zero hn z.2

/-- Set-indexed supremum form of `tendsto_max_abs_re_leonardoPoly_zero`. -/
theorem tendsto_iSup_mem_abs_re_leonardoPoly_zero :
    Filter.Tendsto
      (fun n : ℕ ↦ ⨆ z ∈ {w : ℂ | (Polynomial.leonardoPoly ℂ n).eval w = 0}, |z.re|)
      Filter.atTop (nhds 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    tendsto_two_mul_sinh_one_div_add_one ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hbdd : BddAbove (Set.range (fun z : ℂ ↦
        ⨆ (_ : z ∈ {w : ℂ | (Polynomial.leonardoPoly ℂ n).eval w = 0}), |z.re|)) := by
      refine ⟨2 * Real.sinh (1 / (n + 1 : ℝ)), ?_⟩
      rintro _ ⟨z, rfl⟩
      dsimp only
      by_cases hz : (Polynomial.leonardoPoly ℂ n).eval z = 0
      · have hne : Nonempty (z ∈ {w : ℂ | (Polynomial.leonardoPoly ℂ n).eval w = 0}) := ⟨hz⟩
        exact ciSup_le fun _ ↦ abs_re_le_of_eval_leonardoPoly_eq_zero hn hz
      · have : IsEmpty (z ∈ {w : ℂ | (Polynomial.leonardoPoly ℂ n).eval w = 0}) := ⟨hz⟩
        rw [iSup_of_empty', Real.sSup_empty]
        exact mul_nonneg (by norm_num) (Real.sinh_nonneg_iff.mpr (by positivity))
    have hz1 : (Polynomial.leonardoPoly ℂ n).eval (fpZero n 1) = 0 :=
      eval_leonardoPoly_fpZero hn le_rfl hn
    have hle := le_ciSup hbdd (fpZero n 1)
    have hne : Nonempty (fpZero n 1 ∈ {w : ℂ | (Polynomial.leonardoPoly ℂ n).eval w = 0}) :=
      ⟨hz1⟩
    rw [ciSup_const] at hle
    exact le_trans (abs_nonneg _) hle
  · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    refine ciSup_le fun z ↦ ?_
    by_cases hz : (Polynomial.leonardoPoly ℂ n).eval z = 0
    · have hne : Nonempty (z ∈ {w : ℂ | (Polynomial.leonardoPoly ℂ n).eval w = 0}) := ⟨hz⟩
      exact ciSup_le fun _ ↦ abs_re_le_of_eval_leonardoPoly_eq_zero hn hz
    · have : IsEmpty (z ∈ {w : ℂ | (Polynomial.leonardoPoly ℂ n).eval w = 0}) := ⟨hz⟩
      rw [iSup_of_empty', Real.sSup_empty]
      exact mul_nonneg (by norm_num) (Real.sinh_nonneg_iff.mpr (by positivity))

/-! ### A Posteriori Error Estimates and Stopping Criterion -/

/-- A posteriori angle error bound
$\|\theta_{r+1}^{(k)} - \theta_*^{(k)}\| \le \frac{\kappa_n}{1 - \kappa_n}
\|\theta_{r+1}^{(k)} - \theta_r^{(k)}\|$. -/
theorem aposteriori_angle_error {n k : ℕ} (hn : 1 ≤ n) (hk1 : 1 ≤ k) (hkn : k ≤ n)
    {θ₀ : ℂ} (hθ₀ : θ₀ ∈ fpDisk n k) (r : ℕ) :
    ‖fpIter n k θ₀ (r + 1) - fpFixedPoint n k‖ ≤
      (fpKappa n / (1 - fpKappa n)) * ‖fpIter n k θ₀ (r + 1) - fpIter n k θ₀ r‖ := by
  have h1k : 0 < 1 - fpKappa n := sub_pos.mpr (fpKappa_lt_one hn)
  have hmem_r := fpIter_mem_fpDisk hn hk1 hkn hθ₀ r
  have hmem_fp := fpFixedPoint_mem_fpDisk hn hk1 hkn
  have hlip := fpMap_lipschitz_on_fpDisk hn hk1 hkn _ hmem_r _ hmem_fp
  rw [← fpIter_succ, fpMap_fpFixedPoint hn hk1 hkn] at hlip
  have htri : ‖fpIter n k θ₀ r - fpFixedPoint n k‖ ≤
      ‖fpIter n k θ₀ (r + 1) - fpIter n k θ₀ r‖ + ‖fpIter n k θ₀ (r + 1) - fpFixedPoint n k‖ := by
    calc ‖fpIter n k θ₀ r - fpFixedPoint n k‖
        = ‖-(fpIter n k θ₀ (r + 1) - fpIter n k θ₀ r) +
            (fpIter n k θ₀ (r + 1) - fpFixedPoint n k)‖ := by ring_nf
      _ ≤ ‖-(fpIter n k θ₀ (r + 1) - fpIter n k θ₀ r)‖ +
            ‖fpIter n k θ₀ (r + 1) - fpFixedPoint n k‖ := norm_add_le _ _
      _ = ‖fpIter n k θ₀ (r + 1) - fpIter n k θ₀ r‖ +
            ‖fpIter n k θ₀ (r + 1) - fpFixedPoint n k‖ := by rw [norm_neg]
  have hk_nonneg : 0 ≤ fpKappa n := fpKappa_nonneg n
  have hmul : (1 - fpKappa n) * ‖fpIter n k θ₀ (r + 1) - fpFixedPoint n k‖ ≤
      fpKappa n * ‖fpIter n k θ₀ (r + 1) - fpIter n k θ₀ r‖ := by
    nlinarith
  rw [div_mul_eq_mul_div, le_div_iff₀' h1k]
  exact hmul

/-- A posteriori root error bound
$\|\widehat{x}_k - x_k\| \le 2 \cosh(1 / (n + 1)) \frac{\kappa_n}{1 - \kappa_n}
\|\theta_{r+1}^{(k)} - \theta_r^{(k)}\|$. -/
theorem aposteriori_root_error {n k : ℕ} (hn : 1 ≤ n) (hk1 : 1 ≤ k) (hkn : k ≤ n)
    {θ₀ : ℂ} (hθ₀ : θ₀ ∈ fpDisk n k) (r : ℕ) :
    ‖2 * Complex.I * Complex.cos (fpIter n k θ₀ (r + 1)) - fpZero n k‖ ≤
      2 * Real.cosh (1 / (n + 1 : ℝ)) * (fpKappa n / (1 - fpKappa n)) *
        ‖fpIter n k θ₀ (r + 1) - fpIter n k θ₀ r‖ := by
  let g : ℂ → ℂ := fun θ ↦ 2 * Complex.I * Complex.cos θ
  have hderiv : ∀ θ ∈ fpDisk n k,
      HasDerivWithinAt g (-2 * Complex.I * Complex.sin θ) (fpDisk n k) θ := by
    intro θ _
    have hcos := (Complex.hasDerivAt_cos θ).const_mul (2 * Complex.I)
    refine (hcos.congr_deriv ?_).hasDerivWithinAt
    ring
  have hbound : ∀ θ ∈ fpDisk n k,
      ‖-2 * Complex.I * Complex.sin θ‖ ≤ 2 * Real.cosh (1 / (n + 1 : ℝ)) := by
    intro θ hθ
    rw [norm_mul, norm_mul, norm_neg, Complex.norm_ofNat, Complex.norm_I, mul_one]
    have h1 : ‖Complex.sin θ‖ ≤ Real.cosh θ.im := norm_sin_le_cosh θ
    have h2 : Real.cosh θ.im ≤ Real.cosh (1 / (n + 1 : ℝ)) := by
      refine Real.cosh_le_cosh.mpr ?_
      exact (abs_im_le_of_mem_fpDisk hθ).trans (le_abs_self _)
    linarith
  have hmem_succ := fpIter_mem_fpDisk hn hk1 hkn hθ₀ (r + 1)
  have hmem_fp := fpFixedPoint_mem_fpDisk hn hk1 hkn
  have hconv := convex_closedBall (fpCenter n k) (1 / (n + 1 : ℝ))
  have hmv := hconv.norm_image_sub_le_of_norm_hasDerivWithin_le hderiv hbound hmem_fp hmem_succ
  rw [fpZero_def]
  have hang := aposteriori_angle_error hn hk1 hkn hθ₀ r
  have hcosh_nonneg : 0 ≤ 2 * Real.cosh (1 / (n + 1 : ℝ)) := by positivity
  calc ‖2 * Complex.I * Complex.cos (fpIter n k θ₀ (r + 1)) -
          2 * Complex.I * Complex.cos (fpFixedPoint n k)‖
      ≤ 2 * Real.cosh (1 / (n + 1 : ℝ)) * ‖fpIter n k θ₀ (r + 1) - fpFixedPoint n k‖ := hmv
    _ ≤ 2 * Real.cosh (1 / (n + 1 : ℝ)) *
          ((fpKappa n / (1 - fpKappa n)) * ‖fpIter n k θ₀ (r + 1) - fpIter n k θ₀ r‖) :=
        mul_le_mul_of_nonneg_left hang hcosh_nonneg
    _ = 2 * Real.cosh (1 / (n + 1 : ℝ)) * (fpKappa n / (1 - fpKappa n)) *
          ‖fpIter n k θ₀ (r + 1) - fpIter n k θ₀ r‖ := by ring

/-- Stopping-criterion root error bound: if $\|\theta_{r+1}^{(k)} - \theta_r^{(k)}\| < \varepsilon$
with $\varepsilon > 0$, then $\|\widehat{x}_k - x_k\| < 2 \cosh(1 / (n + 1))
\frac{\kappa_n}{1 - \kappa_n} \varepsilon$. -/
theorem aposteriori_root_error_lt_of_step_lt {n k : ℕ} (hn : 1 ≤ n) (hk1 : 1 ≤ k) (hkn : k ≤ n)
    {θ₀ : ℂ} (hθ₀ : θ₀ ∈ fpDisk n k) (r : ℕ) {ε : ℝ} (hε : 0 < ε)
    (hstep : ‖fpIter n k θ₀ (r + 1) - fpIter n k θ₀ r‖ < ε) :
    ‖2 * Complex.I * Complex.cos (fpIter n k θ₀ (r + 1)) - fpZero n k‖ <
      2 * Real.cosh (1 / (n + 1 : ℝ)) * (fpKappa n / (1 - fpKappa n)) * ε := by
  have h1k : 0 < 1 - fpKappa n := sub_pos.mpr (fpKappa_lt_one hn)
  have hcoeff : 0 < 2 * Real.cosh (1 / (n + 1 : ℝ)) * (fpKappa n / (1 - fpKappa n)) :=
    mul_pos (mul_pos (by norm_num) (Real.cosh_pos _)) (div_pos (fpKappa_pos n) h1k)
  have hratio : ‖fpIter n k θ₀ (r + 1) - fpIter n k θ₀ r‖ / ε < 1 :=
    (div_lt_one hε).mpr hstep
  calc ‖2 * Complex.I * Complex.cos (fpIter n k θ₀ (r + 1)) - fpZero n k‖
      ≤ 2 * Real.cosh (1 / (n + 1 : ℝ)) * (fpKappa n / (1 - fpKappa n)) *
          ‖fpIter n k θ₀ (r + 1) - fpIter n k θ₀ r‖ :=
        aposteriori_root_error hn hk1 hkn hθ₀ r
    _ = (2 * Real.cosh (1 / (n + 1 : ℝ)) * (fpKappa n / (1 - fpKappa n)) * ε) *
          (‖fpIter n k θ₀ (r + 1) - fpIter n k θ₀ r‖ / ε) := by
        field_simp [hε.ne']
    _ < (2 * Real.cosh (1 / (n + 1 : ℝ)) * (fpKappa n / (1 - fpKappa n)) * ε) * 1 :=
        mul_lt_mul_of_pos_left hratio (mul_pos hcoeff hε)
    _ = 2 * Real.cosh (1 / (n + 1 : ℝ)) * (fpKappa n / (1 - fpKappa n)) * ε := mul_one _

end

end Papers.arxiv_2610_14080
