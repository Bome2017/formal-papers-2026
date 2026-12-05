module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nabadwip Sarkar, Pradip Das, "Sharp Hankel
   and Hermitian--Toeplitz Determinants Involving Logarithmic and Inverse Logarithmic
   Coefficients for the class \(\mathcal{S}_{car}^*\)", arXiv:2608.05915,
   https://arxiv.org/abs/2608.05915. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_05915.Defs

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.Exponential

/-!
# Third-Order Hermitian--Toeplitz Determinant for $\mathcal{S}_{car}^*$

This module formalizes Section 4, Theorem 4.1 of N. Sarkar and P. Das (`arXiv:2608.05915`,
`NS_PD.tex`, lines 496--624), proving the sharp two-sided bounds
$$
  -\frac{841}{2295} \le T_{3,1}(f) \le 1
$$
for the third-order Hermitian--Toeplitz determinant $T_{3,1}(f)$ of every function
$f \in \mathcal{S}_{car}^*$, together with explicit extremal functions $f_3$ and $f_4$ realizing
the upper bound $1$ and lower bound $-\frac{841}{2295}$.

## Main declarations

- `htUpperPoly`, `htUpperPoly_def`, `htUpperPoly_apply`, `htUpperPoly_le`: the bivariate upper
  bounding polynomial $F(x, y)$ (`\eqref{eq:F}`) and its sharp upper bound $F(x, y) \le 1296$
  for $x \in [0, 4]$.
- `htLowerPoly`, `htLowerPoly_def`, `htLowerPoly_apply`, `htLowerPoly_ge`: the quadratic lower
  bounding polynomial $G(x, 1)$ (`\eqref{eq:HT6}`) and its sharp minimum $-\frac{40368}{85}$.
- `hermitianToeplitzDet_three_one_eq_caratheodory`: exact Carathéodory parameterization of
  $T_{3,1}(f)$ (`\eqref{eq:HT4}`).
- `hermitianToeplitzDet_three_one_bounds`: Theorem 4.1 sharp bounds
  $-\frac{841}{2295} \le \mathrm{Re}\,T_{3,1}(f) \le 1$ on $\mathcal{S}_{car}^*$.
- `htUpperCaratheodoryFun`, `htUpperExtremalFun`, `isCardioidStarlike_htUpperExtremalFun`,
  `logDerivNormalized_htUpperExtremalFun`, `taylorCoeff_htUpperExtremalFun`,
  `hermitianToeplitzDet_three_one_htUpperExtremalFun`,
  `exists_isCardioidStarlike_hermitianToeplitzDet_three_one_eq_one`: upper sharpness via $p_2, f_3$.
- `htLowerCaratheodoryFun`, `htLowerCaratheodoryFun_eq_caratheodoryExtremalTwo`,
  `isNormalizedCaratheodory_htLowerCaratheodoryFun`,
  `exists_isCardioidStarlike_hermitianToeplitzDet_three_one_eq_lower`: lower sharpness via
  $p_3, f_4$.

## Source correspondence

In `NS_PD.tex` (`arXiv:2608.05915`):

- Section 4, Theorem 4.1 (lines 500--624), `\eqref{eq:HT1}`--`\eqref{eq:HT6}`, `\eqref{eq:F}`,
  and extremal functions $p_2, f_3$ (lines 599--610) and $p_3, f_4$ (lines 612--623):
  `htUpperPoly`, `htLowerPoly`, `hermitianToeplitzDet_three_one_eq_caratheodory`,
  `hermitianToeplitzDet_three_one_bounds`, `htUpperExtremalFun`, `htLowerCaratheodoryFun`,
  `exists_isCardioidStarlike_hermitianToeplitzDet_three_one_eq_one`, and
  `exists_isCardioidStarlike_hermitianToeplitzDet_three_one_eq_lower`.

## Formalization Notes

Theorem 4.1 and both sharpness bounds are valid. On line 609 of `NS_PD.tex`, the series display
for $f_3$ (defined via $p_2(z) = (1 + z^3)/(1 - z^3)$) prints $z + \frac{4}{9} z^3 + \cdots$
instead of $z + \frac{4}{9} z^4 + \cdots$; the actual coefficients from lines 601--606 are
$a_2 = 0, a_3 = 0, a_4 = 4/9$, giving $T_{3,1}(f_3) = 1$. See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2608_05915

open Complex PaperLib.Complex Metric Set

/-! ### Polynomial bounds and Carathéodory parameterization of $T_{3,1}(f)$ -/

section Bounds

/-- The upper bounding polynomial
$F(x, y) = 1296 + 231 x^2 - 1152 x + 60 x(4 - x)y - 36(4 - x)^2 y^2$ from `\eqref{eq:F}`
(`NS_PD.tex`, line 553). -/
@[expose]
def htUpperPoly (x y : ℝ) : ℝ :=
  1296 + 231 * x ^ 2 - 1152 * x + 60 * x * (4 - x) * y - 36 * (4 - x) ^ 2 * y ^ 2

/-- Function-level definitional identity for `htUpperPoly`. -/
theorem htUpperPoly_def :
    htUpperPoly = fun x y : ℝ ↦
      1296 + 231 * x ^ 2 - 1152 * x + 60 * x * (4 - x) * y - 36 * (4 - x) ^ 2 * y ^ 2 := rfl

/-- Pointwise evaluation identity for `htUpperPoly`. -/
@[simp, grind =]
theorem htUpperPoly_apply (x y : ℝ) :
    htUpperPoly x y =
      1296 + 231 * x ^ 2 - 1152 * x + 60 * x * (4 - x) * y - 36 * (4 - x) ^ 2 * y ^ 2 := rfl

/-- Sharp upper bound $F(x, y) \le 1296$ for all $x \in [0, 4]$ and $y \in \mathbb{R}$. -/
theorem htUpperPoly_le {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 4) (y : ℝ) :
    htUpperPoly x y ≤ 1296 := by
  have hid : 1296 - htUpperPoly x y =
      (6 * (4 - x) * y - 5 * x) ^ 2 + 128 * x * (9 - 2 * x) := by
    rw [htUpperPoly_apply]
    ring
  have h1 : 0 ≤ (6 * (4 - x) * y - 5 * x) ^ 2 := sq_nonneg _
  have h2 : 0 ≤ 128 * x * (9 - 2 * x) := by nlinarith [hx.1, hx.2]
  linarith

/-- The lower bounding quadratic $G(x, 1) = 255 x^2 - 1104 x + 720$ from `NS_PD.tex` (line 587). -/
@[expose]
def htLowerPoly (x : ℝ) : ℝ :=
  255 * x ^ 2 - 1104 * x + 720

/-- Function-level definitional identity for `htLowerPoly`. -/
theorem htLowerPoly_def :
    htLowerPoly = fun x : ℝ ↦ 255 * x ^ 2 - 1104 * x + 720 := rfl

/-- Pointwise evaluation identity for `htLowerPoly`. -/
@[simp, grind =]
theorem htLowerPoly_apply (x : ℝ) :
    htLowerPoly x = 255 * x ^ 2 - 1104 * x + 720 := rfl

/-- Sharp lower bound $G(x, 1) \ge -\frac{40368}{85}$ for all $x \in \mathbb{R}$, attained at
$x_0 = \frac{184}{85}$. -/
theorem htLowerPoly_ge (x : ℝ) : -(40368 / 85 : ℝ) ≤ htLowerPoly x := by
  have hid : htLowerPoly x - -(40368 / 85 : ℝ) = 255 * (x - 184 / 85) ^ 2 := by
    rw [htLowerPoly_apply]
    ring
  nlinarith [sq_nonneg (x - 184 / 85)]

/-- Carathéodory parameterization of $T_{3,1}(f)$ (`\eqref{eq:HT4}`, `NS_PD.tex` line 539) under
rotational normalization $c_1 \in \mathbb{R}$ and $2 c_2 = c_1^2 + (4 - c_1^2)\xi$. -/
theorem hermitianToeplitzDet_three_one_eq_caratheodory {f : ℂ → ℂ} (hf : IsNormalizedAnalytic f)
    {u c₂ ξ : ℂ} {c₁ : ℝ} (hu : ‖u‖ = 1)
    (ha2 : u * taylorCoeffZero f 2 = 2 / 3 * (c₁ : ℂ))
    (ha3 : u ^ 2 * taylorCoeffZero f 3 = 1 / 3 * c₂ + 5 / 36 * (c₁ : ℂ) ^ 2)
    (hc2 : 2 * c₂ = (c₁ : ℂ) ^ 2 + (4 - (c₁ : ℂ) ^ 2) * ξ) :
    (hermitianToeplitzDet (taylorCoeffZero f) 3 1).re =
      (1296 + 231 * c₁ ^ 4 - 1152 * c₁ ^ 2 +
        60 * c₁ ^ 2 * (4 - c₁ ^ 2) * ξ.re -
        36 * (4 - c₁ ^ 2) ^ 2 * ‖ξ‖ ^ 2) / 1296 := by
  let a₂ : ℂ := taylorCoeffZero f 2
  let a₃ : ℂ := taylorCoeffZero f 3
  have hu2 : u * starRingEnd ℂ u = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hu]
    norm_num
  have hprod : a₂ ^ 2 * starRingEnd ℂ a₃ =
      (u * a₂) ^ 2 * starRingEnd ℂ (u ^ 2 * a₃) := by
    simp only [map_mul, map_pow]
    calc
      a₂ ^ 2 * starRingEnd ℂ a₃ =
          (u * starRingEnd ℂ u) ^ 2 * (a₂ ^ 2 * starRingEnd ℂ a₃) := by rw [hu2]; ring
      _ = (u * a₂) ^ 2 * ((starRingEnd ℂ u) ^ 2 * starRingEnd ℂ a₃) := by ring
  have hna2 : ‖a₂‖ = ‖u * a₂‖ := by rw [norm_mul, hu, one_mul]
  have hna3 : ‖a₃‖ = ‖u ^ 2 * a₃‖ := by rw [norm_mul, norm_pow, hu, one_pow, one_mul]
  have ha3' : u ^ 2 * a₃ =
      ((11 / 36 * c₁ ^ 2 : ℝ) : ℂ) + (((4 - c₁ ^ 2) / 6 : ℝ) : ℂ) * ξ := by
    have hc2' : c₂ = ((c₁ : ℂ) ^ 2 + (4 - (c₁ : ℂ) ^ 2) * ξ) / 2 := by
      linear_combination hc2 / 2
    rw [ha3, hc2']
    push_cast
    ring
  have ha2_re : (u * a₂).re = 2 / 3 * c₁ := by
    rw [ha2, show (2 / 3 : ℂ) * (c₁ : ℂ) = ((2 / 3 * c₁ : ℝ) : ℂ) by push_cast; ring, ofReal_re]
  have ha2_norm_sq : ‖u * a₂‖ ^ 2 = 4 / 9 * c₁ ^ 2 := by
    rw [ha2, show (2 / 3 : ℂ) * (c₁ : ℂ) = ((2 / 3 * c₁ : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_real, Real.norm_eq_abs, sq_abs]
    ring
  have ha3_re : (u ^ 2 * a₃).re = 11 / 36 * c₁ ^ 2 + (4 - c₁ ^ 2) / 6 * ξ.re := by
    rw [ha3']
    simp only [add_re, ofReal_re, mul_re, ofReal_im, zero_mul, sub_zero]
  have ha3_im : (u ^ 2 * a₃).im = (4 - c₁ ^ 2) / 6 * ξ.im := by
    rw [ha3']
    simp only [add_im, ofReal_im, mul_im, ofReal_re, zero_mul, add_zero, zero_add]
  have ha3_norm_sq :
      ‖u ^ 2 * a₃‖ ^ 2 =
        (11 / 36 * c₁ ^ 2) ^ 2 + 11 / 108 * c₁ ^ 2 * (4 - c₁ ^ 2) * ξ.re +
          ((4 - c₁ ^ 2) / 6) ^ 2 * ‖ξ‖ ^ 2 := by
    have hξ : ‖ξ‖ ^ 2 = ξ.re ^ 2 + ξ.im ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      ring
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, ha3_re, ha3_im, hξ]
    ring
  have hcross :
      ((u * a₂) ^ 2 * starRingEnd ℂ (u ^ 2 * a₃)).re =
        4 / 9 * c₁ ^ 2 * (11 / 36 * c₁ ^ 2 + (4 - c₁ ^ 2) / 6 * ξ.re) := by
    rw [ha2, show ((2 / 3 : ℂ) * (c₁ : ℂ)) ^ 2 = ((4 / 9 * c₁ ^ 2 : ℝ) : ℂ) by push_cast; ring,
      mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero, conj_re, ha3_re]
  rw [hermitianToeplitzDet_three_one_re_eq hf]
  change 2 * (a₂ ^ 2 * starRingEnd ℂ a₃).re - 2 * ‖a₂‖ ^ 2 - ‖a₃‖ ^ 2 + 1 = _
  rw [hprod, hna2, hna3, hcross, ha2_norm_sq, ha3_norm_sq]
  ring

/-- Theorem 4.1 (`NS_PD.tex`, lines 500--506): for every $f \in \mathcal{S}_{car}^*$,
$-\frac{841}{2295} \le \mathrm{Re}\,T_{3,1}(f) \le 1$ (and $\mathrm{Im}\,T_{3,1}(f) = 0$ by
`hermitianToeplitzDet_three_one_im_eq_zero`). -/
theorem hermitianToeplitzDet_three_one_bounds {f : ℂ → ℂ} (hf : IsCardioidStarlike f) :
    -(841 / 2295 : ℝ) ≤ (hermitianToeplitzDet (taylorCoeffZero f) 3 1).re ∧
      (hermitianToeplitzDet (taylorCoeffZero f) 3 1).re ≤ 1 := by
  obtain ⟨u, q, hu, hq, hre, him, ha2, ha3, _, _, _, _, _, _, _⟩ :=
    cardioidStarlike_exists_isNormalizedCaratheodory_coeffs_nonneg hf
  obtain ⟨ξ, hξ, hc2⟩ := lem_coeff1 hq
  let c₁ : ℝ := (deriv q 0).re
  have hc1_eq : deriv q 0 = (c₁ : ℂ) := Complex.ext rfl (by simpa using him)
  have hc1_le : c₁ ≤ 2 := by
    have hbd := hq.norm_iteratedDeriv_zero_div_factorial_le (n := 1) le_rfl
    simp only [iteratedDeriv_one, Nat.factorial_one, Nat.cast_one, div_one, hc1_eq,
      Complex.norm_real, Real.norm_eq_abs] at hbd
    exact (abs_le.mp hbd).2
  have hT := hermitianToeplitzDet_three_one_eq_caratheodory
    ((isCardioidStarlike_iff f).mp hf).isNormalizedAnalytic hu
    (by rwa [hc1_eq] at ha2) (by rwa [hc1_eq] at ha3) (by rwa [hc1_eq] at hc2)
  have hx : c₁ ^ 2 ∈ Icc (0 : ℝ) 4 := ⟨sq_nonneg c₁, by nlinarith⟩
  have hξ_le : ‖ξ‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hξ
  have hre_le : ξ.re ≤ ‖ξ‖ := (abs_le.mp (abs_re_le_norm ξ)).2
  have hre_ge : -‖ξ‖ ≤ ξ.re := (abs_le.mp (abs_re_le_norm ξ)).1
  have h4x : 0 ≤ 4 - c₁ ^ 2 := sub_nonneg.mpr hx.2
  have h60 : 0 ≤ 60 * c₁ ^ 2 * (4 - c₁ ^ 2) := by positivity
  have h36 : 0 ≤ 36 * (4 - c₁ ^ 2) ^ 2 := by positivity
  constructor
  · have hlow1 :
        1296 + 231 * c₁ ^ 4 - 1152 * c₁ ^ 2 - 60 * c₁ ^ 2 * (4 - c₁ ^ 2) * ‖ξ‖ -
            36 * (4 - c₁ ^ 2) ^ 2 * ‖ξ‖ ^ 2 ≤
          1296 + 231 * c₁ ^ 4 - 1152 * c₁ ^ 2 + 60 * c₁ ^ 2 * (4 - c₁ ^ 2) * ξ.re -
            36 * (4 - c₁ ^ 2) ^ 2 * ‖ξ‖ ^ 2 := by
      nlinarith
    have hlow2 : htLowerPoly (c₁ ^ 2) ≤
        1296 + 231 * c₁ ^ 4 - 1152 * c₁ ^ 2 - 60 * c₁ ^ 2 * (4 - c₁ ^ 2) * ‖ξ‖ -
          36 * (4 - c₁ ^ 2) ^ 2 * ‖ξ‖ ^ 2 := by
      have hξ2 : ‖ξ‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg ξ]
      rw [htLowerPoly_apply]
      nlinarith
    have hmin := htLowerPoly_ge (c₁ ^ 2)
    rw [hT]
    linarith
  · have hup1 :
        1296 + 231 * c₁ ^ 4 - 1152 * c₁ ^ 2 + 60 * c₁ ^ 2 * (4 - c₁ ^ 2) * ξ.re -
            36 * (4 - c₁ ^ 2) ^ 2 * ‖ξ‖ ^ 2 ≤
          htUpperPoly (c₁ ^ 2) ‖ξ‖ := by
      rw [htUpperPoly_apply]
      nlinarith
    have hup2 := htUpperPoly_le hx ‖ξ‖
    rw [hT]
    linarith

end Bounds

/-! ### Upper sharpness witness $f_3$ (`p_2(z) = (1 + z^3)/(1 - z^3)`) -/

section UpperSharpness

/-- The Carathéodory function $p_2(z) = \frac{1 + z^3}{1 - z^3}$ from `NS_PD.tex` (line 601). -/
@[expose]
noncomputable def htUpperCaratheodoryFun (z : ℂ) : ℂ :=
  (1 + z ^ 3) / (1 - z ^ 3)

/-- Pointwise evaluation identity for `htUpperCaratheodoryFun`. -/
@[simp, grind =]
theorem htUpperCaratheodoryFun_apply (z : ℂ) :
    htUpperCaratheodoryFun z = (1 + z ^ 3) / (1 - z ^ 3) := rfl

/-- The upper extremal function $f_3(z) = z \exp\bigl(\frac{4}{9} z^3 + \frac{1}{9} z^6\bigr)$
solving `NS_PD.tex` line 605. -/
@[expose]
noncomputable def htUpperExtremalFun (z : ℂ) : ℂ :=
  z * Complex.exp ((4 / 9 : ℂ) * z ^ 3 + (1 / 9 : ℂ) * z ^ 6)

/-- Function-level definitional identity for `htUpperExtremalFun`. -/
theorem htUpperExtremalFun_def :
    htUpperExtremalFun =
      fun z : ℂ ↦ z * Complex.exp ((4 / 9 : ℂ) * z ^ 3 + (1 / 9 : ℂ) * z ^ 6) := rfl

/-- Pointwise evaluation identity for `htUpperExtremalFun`. -/
@[simp, grind =]
theorem htUpperExtremalFun_apply (z : ℂ) :
    htUpperExtremalFun z = z * Complex.exp ((4 / 9 : ℂ) * z ^ 3 + (1 / 9 : ℂ) * z ^ 6) := rfl

private lemma isCardioidStarlike_and_logDeriv_htUpperExtremalFun :
    IsCardioidStarlike htUpperExtremalFun ∧
      ∀ z ∈ Metric.ball (0 : ℂ) 1,
        logDerivNormalized htUpperExtremalFun z = cardioidKernel (z ^ 3) := by
  let g : ℂ → ℂ := fun z ↦ (4 / 9 : ℂ) * z ^ 3 + (1 / 9 : ℂ) * z ^ 6
  let ω : ℂ → ℂ := fun z ↦ z ^ 3
  have hg_diff : DifferentiableOn ℂ g (Metric.ball 0 1) := by
    intro z _
    have h1 : DifferentiableAt ℂ (fun w : ℂ ↦ (4 / 9 : ℂ) * w ^ 3) z :=
      (differentiableAt_const _).mul (differentiableAt_id.pow 3)
    have h2 : DifferentiableAt ℂ (fun w : ℂ ↦ (1 / 9 : ℂ) * w ^ 6) z :=
      (differentiableAt_const _).mul (differentiableAt_id.pow 6)
    exact (h1.add h2).differentiableWithinAt
  have hg0 : g 0 = 0 := by simp [g]
  have hω : IsSchwarzMap ω := by
    rw [isSchwarzMap_iff]
    refine ⟨fun z _ ↦ (differentiableAt_id.pow 3).differentiableWithinAt, fun z hz ↦ ?_,
      by simp [ω]⟩
    have hz1 : ‖z‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hz
    rw [Metric.mem_ball, dist_zero_right]
    dsimp [ω]
    rw [norm_pow]
    have hsq : ‖z‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg z]
    nlinarith [norm_nonneg z]
  have hode : ∀ z ∈ Metric.ball (0 : ℂ) 1, 1 + z * deriv g z = cardioidKernel (ω z) := by
    intro z _
    have hd1 : HasDerivAt (fun w : ℂ ↦ (4 / 9 : ℂ) * w ^ 3) (4 / 3 * z ^ 2) z := by
      have hp := (hasDerivAt_pow 3 z).const_mul (4 / 9 : ℂ)
      refine hp.congr_deriv ?_
      push_cast
      ring
    have hd2 : HasDerivAt (fun w : ℂ ↦ (1 / 9 : ℂ) * w ^ 6) (2 / 3 * z ^ 5) z := by
      have hp := (hasDerivAt_pow 6 z).const_mul (1 / 9 : ℂ)
      refine hp.congr_deriv ?_
      push_cast
      ring
    have hd : HasDerivAt g (4 / 3 * z ^ 2 + 2 / 3 * z ^ 5) z := hd1.add hd2
    rw [hd.deriv, cardioidKernel_apply]
    dsimp [ω]
    ring
  simpa [htUpperExtremalFun_def, g, ω] using isCardioidStarlike_mul_exp hg_diff hg0 hω hode

/-- The upper extremal function $f_3$ belongs to $\mathcal{S}_{car}^*$. -/
theorem isCardioidStarlike_htUpperExtremalFun :
    IsCardioidStarlike htUpperExtremalFun :=
  isCardioidStarlike_and_logDeriv_htUpperExtremalFun.1

/-- `htUpperExtremalFun` satisfies the defining differential relation of `NS_PD.tex` (line 605):
$L_{f_3}(z) = \phi\bigl((p_2(z) - 1)/(p_2(z) + 1)\bigr)$ on $\mathbb{D}$. -/
theorem logDerivNormalized_htUpperExtremalFun {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    logDerivNormalized htUpperExtremalFun z =
      cardioidKernel (cayleySchwarzMap htUpperCaratheodoryFun z) := by
  rw [isCardioidStarlike_and_logDeriv_htUpperExtremalFun.2 z hz]
  have h1z : 1 - z ^ 3 ≠ 0 := by
    have hz1 : ‖z‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hz
    intro h0
    have hEq : z ^ 3 = 1 := by linear_combination -h0
    have hnorm : ‖z‖ ^ 3 = 1 := by rw [← norm_pow, hEq, norm_one]
    have hsq : ‖z‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg z]
    nlinarith [norm_nonneg z]
  congr 1
  rw [cayleySchwarzMap_apply, htUpperCaratheodoryFun_apply]
  have hnum : (1 + z ^ 3) / (1 - z ^ 3) - 1 = 2 * z ^ 3 / (1 - z ^ 3) := by
    field_simp [h1z]
    ring
  have hden : (1 + z ^ 3) / (1 - z ^ 3) + 1 = 2 / (1 - z ^ 3) := by
    field_simp [h1z]
    ring
  rw [hnum, hden]
  field_simp [h1z]

/-- Exact initial Taylor coefficients of $f_3$: $a_2 = 0$, $a_3 = 0$, and $a_4 = \frac{4}{9}$. -/
theorem taylorCoeff_htUpperExtremalFun :
    taylorCoeffZero htUpperExtremalFun 2 = 0 ∧
      taylorCoeffZero htUpperExtremalFun 3 = 0 ∧
      taylorCoeffZero htUpperExtremalFun 4 = 4 / 9 := by
  have hp2 : htUpperCaratheodoryFun = caratheodoryExtremalThree 0 0 1 := by
    ext z
    rw [htUpperCaratheodoryFun_apply, caratheodoryExtremalThree_apply]
    simp
  have hp2_car : IsNormalizedCaratheodory htUpperCaratheodoryFun := by
    rw [hp2]
    exact isNormalizedCaratheodory_caratheodoryExtremalThree_zero_zero_one
  have hc1 : deriv htUpperCaratheodoryFun 0 = 0 := by
    rw [hp2, deriv_caratheodoryExtremalThree_zero]
    ring
  have hc2 : iteratedDeriv 2 htUpperCaratheodoryFun 0 / 2 = 0 := by
    rw [hp2, iteratedDeriv_two_caratheodoryExtremalThree_zero_div_two]
    simp
  have hc3 : iteratedDeriv 3 htUpperCaratheodoryFun 0 / 6 = 2 := by
    rw [hp2, iteratedDeriv_three_caratheodoryExtremalThree_zero_div_six]
    simp
  have hf := isCardioidStarlike_htUpperExtremalFun
  have hma := (isCardioidStarlike_iff _).mp hf
  obtain ⟨ha2, ha3, ha4, _, _, _, _, _, _⟩ :=
    cardioidStarlike_coeff_eq_of_logDerivNormalized_eq
      hma.isNormalizedAnalytic (fun _ hz ↦ hma.dslope_ne_zero hz) hp2_car
      (fun z hz ↦ logDerivNormalized_htUpperExtremalFun hz)
  rw [hc1] at ha2 ha3 ha4
  rw [hc2] at ha3 ha4
  rw [hc3] at ha4
  refine ⟨by rw [ha2]; ring, by rw [ha3]; ring, by rw [ha4]; ring⟩

/-- The extremal function $f_3$ attains $\mathrm{Re}\,T_{3,1}(f_3) = 1$. -/
theorem hermitianToeplitzDet_three_one_htUpperExtremalFun :
    (hermitianToeplitzDet (taylorCoeffZero htUpperExtremalFun) 3 1).re = 1 := by
  obtain ⟨ha2, ha3, _⟩ := taylorCoeff_htUpperExtremalFun
  rw [hermitianToeplitzDet_three_one_re_eq
    ((isCardioidStarlike_iff _).mp isCardioidStarlike_htUpperExtremalFun).isNormalizedAnalytic,
    ha2, ha3]
  simp

/-- Upper sharpness of Theorem 4.1: there exists $f \in \mathcal{S}_{car}^*$ with
$\mathrm{Re}\,T_{3,1}(f) = 1$. -/
theorem exists_isCardioidStarlike_hermitianToeplitzDet_three_one_eq_one :
    ∃ f : ℂ → ℂ, IsCardioidStarlike f ∧
      (hermitianToeplitzDet (taylorCoeffZero f) 3 1).re = 1 :=
  ⟨htUpperExtremalFun, isCardioidStarlike_htUpperExtremalFun,
    hermitianToeplitzDet_three_one_htUpperExtremalFun⟩

end UpperSharpness

/-! ### Lower sharpness witness $f_4$ (`p_3(z) = (1 - z^2)/(1 - √(184/85) z + z^2)`) -/

section LowerSharpness

/-- The Carathéodory function
$p_3(z) = \frac{1 - z^2}{1 - \sqrt{\frac{184}{85}} z + z^2}$ from `NS_PD.tex` (line 614). -/
@[expose]
noncomputable def htLowerCaratheodoryFun (z : ℂ) : ℂ :=
  (1 - z ^ 2) / (1 - (Real.sqrt (184 / 85) : ℂ) * z + z ^ 2)

/-- Pointwise evaluation identity for `htLowerCaratheodoryFun`. -/
@[simp, grind =]
theorem htLowerCaratheodoryFun_apply (z : ℂ) :
    htLowerCaratheodoryFun z =
      (1 - z ^ 2) / (1 - (Real.sqrt (184 / 85) : ℂ) * z + z ^ 2) := rfl

/-- `htLowerCaratheodoryFun` coincides with the second-order extremal Carathéodory function
`caratheodoryExtremalTwo (√(184/85)/2) (-1)`. -/
theorem htLowerCaratheodoryFun_eq_caratheodoryExtremalTwo :
    htLowerCaratheodoryFun =
      caratheodoryExtremalTwo ((Real.sqrt (184 / 85) / 2 : ℝ) : ℂ) (-1) := by
  ext z
  rw [htLowerCaratheodoryFun_apply, caratheodoryExtremalTwo_apply, Complex.conj_ofReal]
  push_cast
  ring

/-- `htLowerCaratheodoryFun` belongs to the normalized Carathéodory class $\mathcal{P}$. -/
theorem isNormalizedCaratheodory_htLowerCaratheodoryFun :
    IsNormalizedCaratheodory htLowerCaratheodoryFun := by
  rw [htLowerCaratheodoryFun_eq_caratheodoryExtremalTwo]
  have ht1 : ‖((Real.sqrt (184 / 85) / 2 : ℝ) : ℂ)‖ < 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have hsq : (Real.sqrt (184 / 85)) ^ 2 = 184 / 85 := Real.sq_sqrt (by norm_num)
    have hlt : Real.sqrt (184 / 85) < 2 := by nlinarith [Real.sqrt_nonneg (184 / 85)]
    linarith
  have ht2 : ‖(-1 : ℂ)‖ ≤ 1 := by simp
  exact isNormalizedCaratheodory_caratheodoryExtremalTwo ht1 ht2

/-- Lower sharpness of Theorem 4.1 (`NS_PD.tex`, lines 612--623): there exists
$f_4 \in \mathcal{S}_{car}^*$ satisfying $L_{f_4}(z) = \phi\bigl((p_3(z) - 1)/(p_3(z) + 1)\bigr)$
on $\mathbb{D}$, with $a_2 = \frac{2}{3}\sqrt{\frac{184}{85}}$, $a_3 = \frac{16}{45}$, and
$\mathrm{Re}\,T_{3,1}(f_4) = -\frac{841}{2295}$. -/
theorem exists_isCardioidStarlike_hermitianToeplitzDet_three_one_eq_lower :
    ∃ f : ℂ → ℂ, IsCardioidStarlike f ∧
      (∀ z ∈ Metric.ball (0 : ℂ) 1,
        logDerivNormalized f z = cardioidKernel (cayleySchwarzMap htLowerCaratheodoryFun z)) ∧
      taylorCoeffZero f 2 = 2 / 3 * (Real.sqrt (184 / 85) : ℂ) ∧
      taylorCoeffZero f 3 = 16 / 45 ∧
      (hermitianToeplitzDet (taylorCoeffZero f) 3 1).re = -(841 / 2295 : ℝ) := by
  obtain ⟨f, hf, hlog⟩ :=
    exists_isCardioidStarlike_of_isNormalizedCaratheodory
      isNormalizedCaratheodory_htLowerCaratheodoryFun
  have hma := (isCardioidStarlike_iff _).mp hf
  have hsq : Real.sqrt (184 / 85) ^ 2 = 184 / 85 := Real.sq_sqrt (by norm_num)
  have hsqC : (Real.sqrt (184 / 85) : ℂ) ^ 2 = 184 / 85 := by
    rw [← ofReal_pow, hsq]
    norm_num
  have hc1 : deriv htLowerCaratheodoryFun 0 = (Real.sqrt (184 / 85) : ℂ) := by
    rw [htLowerCaratheodoryFun_eq_caratheodoryExtremalTwo, deriv_caratheodoryExtremalTwo_zero]
    push_cast
    ring
  have hc2 : iteratedDeriv 2 htLowerCaratheodoryFun 0 / 2 = 14 / 85 := by
    rw [htLowerCaratheodoryFun_eq_caratheodoryExtremalTwo,
      iteratedDeriv_two_caratheodoryExtremalTwo_zero_div_two]
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
    push_cast
    rw [div_pow, hsqC]
    ring
  obtain ⟨ha2, ha3, _, _, _, _, _, _, _⟩ :=
    cardioidStarlike_coeff_eq_of_logDerivNormalized_eq
      hma.isNormalizedAnalytic (fun _ hz ↦ hma.dslope_ne_zero hz)
      isNormalizedCaratheodory_htLowerCaratheodoryFun hlog
  rw [hc1] at ha2 ha3
  rw [hc2] at ha3
  have ha3' : taylorCoeffZero f 3 = 16 / 45 := by
    rw [ha3, hsqC]
    ring
  have hT : (hermitianToeplitzDet (taylorCoeffZero f) 3 1).re = -(841 / 2295 : ℝ) := by
    rw [hermitianToeplitzDet_three_one_re_eq hma.isNormalizedAnalytic, ha2, ha3']
    have ha2_sq : ((2 / 3 : ℂ) * (Real.sqrt (184 / 85) : ℂ)) ^ 2 =
        ((4 / 9 * (184 / 85) : ℝ) : ℂ) := by
      have : ((2 / 3 : ℂ) * (Real.sqrt (184 / 85) : ℂ)) ^ 2 =
          4 / 9 * (Real.sqrt (184 / 85) : ℂ) ^ 2 := by ring
      rw [this, hsqC]
      norm_num
    have ha2_norm : ‖(2 / 3 : ℂ) * (Real.sqrt (184 / 85) : ℂ)‖ ^ 2 = 4 / 9 * (184 / 85) := by
      rw [show (2 / 3 : ℂ) * (Real.sqrt (184 / 85) : ℂ) =
          ((2 / 3 * Real.sqrt (184 / 85) : ℝ) : ℂ) by push_cast; ring,
        Complex.norm_real, Real.norm_eq_abs, sq_abs]
      nlinarith [hsq]
    have ha3_norm : ‖(16 / 45 : ℂ)‖ ^ 2 = (16 / 45 : ℝ) ^ 2 := by
      rw [show (16 / 45 : ℂ) = ((16 / 45 : ℝ) : ℂ) by norm_num, Complex.norm_real,
        Real.norm_eq_abs, sq_abs]
    have hconj16 : starRingEnd ℂ (16 / 45 : ℂ) = ((16 / 45 : ℝ) : ℂ) := by
      rw [show (16 / 45 : ℂ) = ((16 / 45 : ℝ) : ℂ) by norm_num, Complex.conj_ofReal]
    rw [ha2_sq, hconj16, ha2_norm, ha3_norm, ← ofReal_mul, ofReal_re]
    norm_num
  exact ⟨f, hf, hlog, ha2, ha3', hT⟩

end LowerSharpness

end Papers.arxiv_2608_05915
