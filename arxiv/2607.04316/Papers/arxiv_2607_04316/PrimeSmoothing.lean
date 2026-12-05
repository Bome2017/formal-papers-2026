module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Netzer Moriya, "A Gaussian-Perron
   Prime-Side Defect and Local Profiles Near Critical-Line Zeros of the Riemann Zeta Function",
   arXiv:2607.04316, https://arxiv.org/abs/2607.04316. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.LaplaceTransform.BromwichRieszKernel
public import Mathlib.Analysis.Calculus.LogDeriv
public import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import TauCeti.Analysis.SpecialFunctions.Erf.Basic

import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.NumberTheory.LSeries.Dirichlet

/-!
# Gaussian–Perron Prime Smoothing and Prime-Side Representation

This module formalizes Section 2 and the
truncated prime-power approximation from Section 8 of Netzer Moriya, *"A Gaussian–Perron
Prime-Side Defect and Local Profiles Near Critical-Line Zeros of the Riemann Zeta Function"*
(`arXiv:2607.04316`).

## Main declarations

- `gaussianPerronKernel`: the Gaussian–Perron smoothing kernel
  $H_{X,\alpha}(z) = X^z \exp(\alpha^2 (\log X) z^2)$, together with `norm_exp_alpha_sq` and
  `norm_gaussianPerronKernel_add_mul_I`.
- `smoothedPrimeIntegral` and `smoothedPrimeField`: the contour-integral smoothed prime field
  $P_{X,\alpha}(s)$ along $\mathrm{Re}(z) = c > \max\{0, 1 - \mathrm{Re}(s)\}$ and its canonical
  $c$-independent realization at $c_0 = \max\{0, 1 - \mathrm{Re}(s)\} + 1$.
- `gaussianPerronWeightIntegral` and `gaussianPerronWeight`: the vertical-line weight integral
  $W_{X,\alpha}(n)$ and its closed-form complementary error function formula
  $\frac{1}{2}\mathrm{erfc}\!\left(\frac{\log n - \log X}{2\alpha\sqrt{\log X}}\right)$ for
  $n \ge 1$ (vanishing at $n = 0$).
- `gaussianPerronWeightIntegral_eq_erfc`, `smoothedPrimeIntegral_eq_tsum`,
  `summable_vonMangoldt_div_cpow_mul_gaussianPerronWeight`,
  `smoothedPrimeIntegral_eq_smoothedPrimeField`, and `smoothedPrimeField_eq_tsum`: the
  prime-side representation theorem and universal convergence of the smoothed Dirichlet series for
  all $s \in \mathbb{C}$.
- `primeForceDefect` and `primeForceDefect_eq_of_c`: the prime-force defect
  $\Delta_{X,\alpha}(s) = (\mathrm{Re}(s) - \frac{1}{2})
  \mathrm{Re}\!\left(P_{X,\alpha}(s) - \frac{\zeta'}{\zeta}(s)\right)$.
- `truncatedPrimePowerField`, `truncatedPrimePowerField_eq_sum_vonMangoldt`, and
  `tendsto_truncatedPrimePowerField`: the finite prime-power truncation $P_{X,\alpha}^{(N)}(s)$
  and its convergence to $P_{X,\alpha}(s)$ as $N \to \infty$.

## Source correspondence

In `nRHD_8.tex`:

- Section 2, Eq. `\eqref{eq:kernel}`:
  `gaussianPerronKernel`, `norm_exp_alpha_sq`, `norm_gaussianPerronKernel_add_mul_I`
- Eq. `\eqref{eq:PXalpha-definition}`: `smoothedPrimeIntegral`, `smoothedPrimeField`
- Proposition (Prime-side representation) and Eq. `\eqref{eq:erfc-weight}`:
  `gaussianPerronWeightIntegral`, `gaussianPerronWeight`, `gaussianPerronWeightIntegral_eq_erfc`,
  `smoothedPrimeIntegral_eq_tsum`, `summable_vonMangoldt_div_cpow_mul_gaussianPerronWeight`,
  `smoothedPrimeIntegral_eq_smoothedPrimeField`, `smoothedPrimeField_eq_tsum`
- Eq. `\eqref{eq:defect-definition}`: `primeForceDefect`, `primeForceDefect_eq_of_c`
- Section 8, Eq. for $P_{X,\alpha}^{(N)}(s)$:
  `truncatedPrimePowerField`, `truncatedPrimePowerField_eq_sum_vonMangoldt`,
  `tendsto_truncatedPrimePowerField`

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2607_04316

section PrimeSmoothing

open MeasureTheory Filter
open scoped ArithmeticFunction Topology

/-! ### Gaussian–Perron kernel -/

/-- The Gaussian–Perron smoothing kernel
$$H_{X,\alpha}(z) = X^z \exp\!\left(\alpha^2 (\log X) z^2\right).$$ -/
noncomputable def gaussianPerronKernel (X α : ℝ) (z : ℂ) : ℂ :=
  (X : ℂ) ^ z * Complex.exp ((α : ℂ) ^ 2 * (Real.log X : ℂ) * z ^ 2)

/-- Unfolding lemma for `gaussianPerronKernel`. -/
lemma gaussianPerronKernel_def (X α : ℝ) (z : ℂ) :
    gaussianPerronKernel X α z =
      (X : ℂ) ^ z * Complex.exp ((α : ℂ) ^ 2 * (Real.log X : ℂ) * z ^ 2) :=
  rfl

/-- At $z = 0$, the Gaussian–Perron kernel equals $1$. -/
@[simp, grind =]
lemma gaussianPerronKernel_zero (X α : ℝ) : gaussianPerronKernel X α 0 = 1 := by
  simp [gaussianPerronKernel_def]

/-- Norm of the Gaussian damping factor $\exp(\alpha^2 Y z^2)$ along a vertical line
$z = c + i v$. -/
lemma norm_exp_alpha_sq (α Y c v : ℝ) :
    ‖Complex.exp ((α : ℂ) ^ 2 * (Y : ℂ) * ((c : ℂ) + (v : ℂ) * Complex.I) ^ 2)‖ =
      Real.exp (α ^ 2 * Y * (c ^ 2 - v ^ 2)) := by
  rw [Complex.norm_exp]
  congr 1
  simp only [sq, Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
  ring

/-- Norm of the Gaussian–Perron kernel along a vertical line $z = c + i v$ for $X > 0$:
$$\|H_{X,\alpha}(c + i v)\| = X^c \exp\!\left(\alpha^2 (\log X)(c^2 - v^2)\right).$$ -/
lemma norm_gaussianPerronKernel_add_mul_I {X : ℝ} (hX : 0 < X) (α c v : ℝ) :
    ‖gaussianPerronKernel X α ((c : ℂ) + (v : ℂ) * Complex.I)‖ =
      X ^ c * Real.exp (α ^ 2 * Real.log X * (c ^ 2 - v ^ 2)) := by
  rw [gaussianPerronKernel_def, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hX,
    norm_exp_alpha_sq]
  simp

/-- Norm of $H_{X,\alpha}(c + i v) / (c + i v)$ along a vertical line for $X > 0$. -/
lemma norm_gaussianPerronKernel_div_add_mul_I {X : ℝ} (hX : 0 < X) (α c v : ℝ) :
    ‖gaussianPerronKernel X α ((c : ℂ) + (v : ℂ) * Complex.I) /
        ((c : ℂ) + (v : ℂ) * Complex.I)‖ =
      X ^ c * Real.exp (α ^ 2 * Real.log X * (c ^ 2 - v ^ 2)) /
        ‖(c : ℂ) + (v : ℂ) * Complex.I‖ := by
  rw [norm_div, norm_gaussianPerronKernel_add_mul_I hX]

/-! ### Smoothed prime field and Perron weights -/

/-- Contour-integral definition of the Gaussian–Perron smoothed prime field along the vertical line
$\mathrm{Re}(z) = c$:
$$P_{X,\alpha}(s) = \frac{1}{2\pi i} \int_{(c)} \frac{\zeta'}{\zeta}(s + z)
  \frac{H_{X,\alpha}(z)}{z}\,dz.$$ -/
noncomputable def smoothedPrimeIntegral (X α c : ℝ) (s : ℂ) : ℂ :=
  verticalLineIntegral c
    (fun z ↦ logDeriv riemannZeta (s + z) * (gaussianPerronKernel X α z / z))

/-- Unfolding lemma for `smoothedPrimeIntegral`. -/
lemma smoothedPrimeIntegral_def (X α c : ℝ) (s : ℂ) :
    smoothedPrimeIntegral X α c s =
      verticalLineIntegral c
        (fun z ↦ logDeriv riemannZeta (s + z) * (gaussianPerronKernel X α z / z)) :=
  rfl

/-- Canonical $c$-independent realization of the Gaussian–Perron smoothed prime field, evaluated
along the vertical line $\mathrm{Re}(z) = \max(0, 1 - \mathrm{Re}(s)) + 1$. -/
noncomputable def smoothedPrimeField (X α : ℝ) (s : ℂ) : ℂ :=
  smoothedPrimeIntegral X α (max 0 (1 - s.re) + 1) s

/-- Unfolding lemma for `smoothedPrimeField`. -/
lemma smoothedPrimeField_def (X α : ℝ) (s : ℂ) :
    smoothedPrimeField X α s = smoothedPrimeIntegral X α (max 0 (1 - s.re) + 1) s :=
  rfl

/-- The vertical-line Perron weight integral for index $n \in \mathbb{N}$ along
$\mathrm{Re}(z) = c$:
$$W_{X,\alpha}(n) = \frac{1}{2\pi i} \int_{(c)} \frac{H_{X,\alpha}(z)}{z} n^{-z}\,dz.$$ -/
noncomputable def gaussianPerronWeightIntegral (X α c : ℝ) (n : ℕ) : ℂ :=
  verticalLineIntegral c (fun z ↦ (gaussianPerronKernel X α z / z) * (n : ℂ) ^ (-z))

/-- Unfolding lemma for `gaussianPerronWeightIntegral`. -/
lemma gaussianPerronWeightIntegral_def (X α c : ℝ) (n : ℕ) :
    gaussianPerronWeightIntegral X α c n =
      verticalLineIntegral c (fun z ↦ (gaussianPerronKernel X α z / z) * (n : ℂ) ^ (-z)) :=
  rfl

/-- For $c > 0$, the Perron weight integral vanishes at $n = 0$. -/
@[simp, grind =]
lemma gaussianPerronWeightIntegral_zero {X α c : ℝ} (hc : 0 < c) :
    gaussianPerronWeightIntegral X α c 0 = 0 := by
  rw [gaussianPerronWeightIntegral_def]
  have hcongr : ∀ y : ℝ,
      (gaussianPerronKernel X α ((c : ℂ) + (y : ℂ) * Complex.I) /
          ((c : ℂ) + (y : ℂ) * Complex.I)) *
        ((0 : ℕ) : ℂ) ^ (-((c : ℂ) + (y : ℂ) * Complex.I)) = 0 := by
    intro y
    have hne : -((c : ℂ) + (y : ℂ) * Complex.I) ≠ 0 := by
      intro h
      have hre := congrArg Complex.re h
      simp at hre
      linarith
    rw [Nat.cast_zero, Complex.zero_cpow hne, mul_zero]
  simp only [verticalLineIntegral_def, hcongr, integral_zero, mul_zero]

/-- The real Gaussian–Perron weight
$$W_{X,\alpha}(n) = \frac{1}{2}\mathrm{erfc}\!\left(\frac{\log n - \log X}
  {2\alpha\sqrt{\log X}}\right)$$
for $n \ge 1$, guarded to $0$ at $n = 0$. -/
noncomputable def gaussianPerronWeight (X α : ℝ) (n : ℕ) : ℝ :=
  if 1 ≤ n then
    (1 / 2 : ℝ) *
      TauCeti.Real.erfc ((Real.log n - Real.log X) / (2 * α * Real.sqrt (Real.log X)))
  else 0

/-- Unfolding lemma for `gaussianPerronWeight`. -/
lemma gaussianPerronWeight_def (X α : ℝ) (n : ℕ) :
    gaussianPerronWeight X α n =
      if 1 ≤ n then
        (1 / 2 : ℝ) *
          TauCeti.Real.erfc ((Real.log n - Real.log X) / (2 * α * Real.sqrt (Real.log X)))
      else 0 :=
  rfl

/-- At $n = 0$, `gaussianPerronWeight` vanishes. -/
@[simp, grind =]
lemma gaussianPerronWeight_zero (X α : ℝ) : gaussianPerronWeight X α 0 = 0 := by
  simp [gaussianPerronWeight_def]

/-- Evaluation of `gaussianPerronWeight` for $n \ge 1$. -/
@[simp, grind =]
lemma gaussianPerronWeight_of_one_le (X α : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    gaussianPerronWeight X α n =
      (1 / 2 : ℝ) *
        TauCeti.Real.erfc ((Real.log n - Real.log X) / (2 * α * Real.sqrt (Real.log X))) := by
  simp [gaussianPerronWeight_def, hn]

/-- `gaussianPerronWeight` is always nonnegative. -/
lemma gaussianPerronWeight_nonneg (X α : ℝ) (n : ℕ) : 0 ≤ gaussianPerronWeight X α n := by
  rw [gaussianPerronWeight_def]
  split_ifs
  · exact mul_nonneg (by positivity) (TauCeti.Real.erfc_pos _).le
  · exact le_rfl

/-- For $n \ge 1$, `gaussianPerronWeight` is strictly positive. -/
lemma gaussianPerronWeight_pos_of_one_le (X α : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    0 < gaussianPerronWeight X α n := by
  rw [gaussianPerronWeight_of_one_le X α hn]
  exact mul_pos (by positivity) (TauCeti.Real.erfc_pos _)

/-- `gaussianPerronWeight` is strictly less than $1$. -/
lemma gaussianPerronWeight_lt_one (X α : ℝ) (n : ℕ) : gaussianPerronWeight X α n < 1 := by
  rw [gaussianPerronWeight_def]
  split_ifs
  · linarith [TauCeti.Real.erfc_lt_two
      ((Real.log n - Real.log X) / (2 * α * Real.sqrt (Real.log X)))]
  · norm_num

/-- For $n \ge 1$, `gaussianPerronWeight` is strictly less than $1$. -/
lemma gaussianPerronWeight_lt_one_of_one_le (X α : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    gaussianPerronWeight X α n < 1 := by
  rw [gaussianPerronWeight_of_one_le X α hn]
  linarith [TauCeti.Real.erfc_lt_two
    ((Real.log n - Real.log X) / (2 * α * Real.sqrt (Real.log X)))]

/-! ### Evaluation of the Perron weight integral via differentiation under the integral sign -/

private lemma add_mul_I_ne_zero {c : ℝ} (hc : 0 < c) (v : ℝ) :
    (c : ℂ) + (v : ℂ) * Complex.I ≠ 0 := by
  intro h
  have hre := congrArg Complex.re h
  simp at hre
  linarith

private lemma re_le_norm_add_mul_I (c v : ℝ) :
    c ≤ ‖(c : ℂ) + (v : ℂ) * Complex.I‖ := by
  simpa using Complex.re_le_norm ((c : ℂ) + (v : ℂ) * Complex.I)

private noncomputable def phiIntegrand (α Y c u v : ℝ) : ℂ :=
  Complex.exp ((α : ℂ) ^ 2 * (Y : ℂ) * ((c : ℂ) + (v : ℂ) * Complex.I) ^ 2 -
    (u : ℂ) * ((c : ℂ) + (v : ℂ) * Complex.I)) / ((c : ℂ) + (v : ℂ) * Complex.I)

private noncomputable def phiDerivIntegrand (α Y c u v : ℝ) : ℂ :=
  -Complex.exp ((α : ℂ) ^ 2 * (Y : ℂ) * ((c : ℂ) + (v : ℂ) * Complex.I) ^ 2 -
    (u : ℂ) * ((c : ℂ) + (v : ℂ) * Complex.I))

private noncomputable def phiIntegral (α Y c u : ℝ) : ℂ :=
  (1 / (2 * (Real.pi : ℂ))) * ∫ v : ℝ, phiIntegrand α Y c u v

private lemma norm_exp_quad_sub (α Y c u v : ℝ) :
    ‖Complex.exp ((α : ℂ) ^ 2 * (Y : ℂ) * ((c : ℂ) + (v : ℂ) * Complex.I) ^ 2 -
        (u : ℂ) * ((c : ℂ) + (v : ℂ) * Complex.I))‖ =
      Real.exp (α ^ 2 * Y * c ^ 2 - u * c) * Real.exp (-(α ^ 2 * Y) * v ^ 2) := by
  rw [Complex.norm_exp, ← Real.exp_add]
  congr 1
  simp only [sq, Complex.sub_re, Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
  ring

private lemma norm_phiDerivIntegrand (α Y c u v : ℝ) :
    ‖phiDerivIntegrand α Y c u v‖ =
      Real.exp (α ^ 2 * Y * c ^ 2 - u * c) * Real.exp (-(α ^ 2 * Y) * v ^ 2) := by
  rw [phiDerivIntegrand, norm_neg, norm_exp_quad_sub]

private lemma integrable_phiDerivIntegrand {α Y : ℝ} (hα : 0 < α) (hY : 0 < Y) (c u : ℝ) :
    Integrable (fun v : ℝ ↦ phiDerivIntegrand α Y c u v) := by
  have hmeas : AEStronglyMeasurable (fun v : ℝ ↦ phiDerivIntegrand α Y c u v) := by
    refine Continuous.aestronglyMeasurable ?_
    unfold phiDerivIntegrand
    fun_prop
  have hdom : Integrable (fun v : ℝ ↦
      Real.exp (α ^ 2 * Y * c ^ 2 - u * c) * Real.exp (-(α ^ 2 * Y) * v ^ 2)) :=
    (integrable_exp_neg_mul_sq (by positivity : 0 < α ^ 2 * Y)).const_mul _
  refine hdom.mono' hmeas (Eventually.of_forall fun v ↦ ?_)
  rw [norm_phiDerivIntegrand]

private lemma integrable_phiIntegrand {α Y c : ℝ} (hα : 0 < α) (hY : 0 < Y) (hc : 0 < c)
    (u : ℝ) : Integrable (fun v : ℝ ↦ phiIntegrand α Y c u v) := by
  have hcont : Continuous (fun v : ℝ ↦ phiIntegrand α Y c u v) := by
    unfold phiIntegrand
    exact Continuous.div (by fun_prop) (by fun_prop) (fun v ↦ add_mul_I_ne_zero hc v)
  have hdom : Integrable (fun v : ℝ ↦
      c⁻¹ * Real.exp (α ^ 2 * Y * c ^ 2 - u * c) * Real.exp (-(α ^ 2 * Y) * v ^ 2)) := by
    have h1 := (integrable_exp_neg_mul_sq (by positivity : 0 < α ^ 2 * Y)).const_mul
      (c⁻¹ * Real.exp (α ^ 2 * Y * c ^ 2 - u * c))
    exact h1.congr (Eventually.of_forall fun v ↦ by ring)
  refine hdom.mono' hcont.aestronglyMeasurable (Eventually.of_forall fun v ↦ ?_)
  rw [phiIntegrand, norm_div, norm_exp_quad_sub, div_eq_inv_mul]
  calc ‖(c : ℂ) + (v : ℂ) * Complex.I‖⁻¹ *
        (Real.exp (α ^ 2 * Y * c ^ 2 - u * c) * Real.exp (-(α ^ 2 * Y) * v ^ 2))
      ≤ c⁻¹ * (Real.exp (α ^ 2 * Y * c ^ 2 - u * c) * Real.exp (-(α ^ 2 * Y) * v ^ 2)) :=
        mul_le_mul_of_nonneg_right (inv_anti₀ hc (re_le_norm_add_mul_I c v)) (by positivity)
    _ = c⁻¹ * Real.exp (α ^ 2 * Y * c ^ 2 - u * c) * Real.exp (-(α ^ 2 * Y) * v ^ 2) := by
        ring

private lemma hasDerivAt_phiIntegrand {c : ℝ} (hc : 0 < c) (α Y u v : ℝ) :
    HasDerivAt (fun x : ℝ ↦ phiIntegrand α Y c x v) (phiDerivIntegrand α Y c u v) u := by
  let z : ℂ := (c : ℂ) + (v : ℂ) * Complex.I
  have hz : z ≠ 0 := add_mul_I_ne_zero hc v
  have hd : HasDerivAt
      (fun w : ℂ ↦ Complex.exp ((α : ℂ) ^ 2 * (Y : ℂ) * z ^ 2 - w * z) / z)
      (-Complex.exp ((α : ℂ) ^ 2 * (Y : ℂ) * z ^ 2 - (u : ℂ) * z)) (u : ℂ) := by
    have h1 : HasDerivAt (fun w : ℂ ↦ (α : ℂ) ^ 2 * (Y : ℂ) * z ^ 2 - w * z) (-z) (u : ℂ) := by
      simpa using ((hasDerivAt_id (u : ℂ)).mul_const z).const_sub ((α : ℂ) ^ 2 * (Y : ℂ) * z ^ 2)
    have h2 := (h1.cexp).div_const z
    convert h2 using 1
    rw [mul_neg, neg_div, mul_div_cancel_right₀ _ hz]
  simpa only [phiIntegrand, phiDerivIntegrand, Function.comp_def] using hd.comp_ofReal

private lemma integral_phiDerivIntegrand {α Y : ℝ} (hα : 0 < α) (hY : 0 < Y) (c u : ℝ) :
    (1 / (2 * (Real.pi : ℂ))) * ∫ v : ℝ, phiDerivIntegrand α Y c u v =
      -((1 / (2 * Real.sqrt Real.pi * α * Real.sqrt Y) *
          Real.exp (-u ^ 2 / (4 * α ^ 2 * Y)) : ℝ) : ℂ) := by
  let b : ℂ := -((α : ℂ) ^ 2 * (Y : ℂ))
  let k : ℂ := (2 * (α : ℂ) ^ 2 * (Y : ℂ) * (c : ℂ) - (u : ℂ)) * Complex.I
  let d : ℂ := (α : ℂ) ^ 2 * (Y : ℂ) * (c : ℂ) ^ 2 - (u : ℂ) * (c : ℂ)
  have hcongr : (fun v : ℝ ↦ phiDerivIntegrand α Y c u v) =
      fun v : ℝ ↦ -Complex.exp (b * (v : ℂ) ^ 2 + k * (v : ℂ) + d) := by
    ext v
    unfold phiDerivIntegrand
    congr 2
    dsimp [b, k, d]
    ring_nf
    simp only [Complex.I_sq]
    ring
  have hb : b.re < 0 := by
    have hbre : b.re = -(α ^ 2 * Y) := by
      dsimp [b]
      norm_cast
    rw [hbre]
    linarith [mul_pos (pow_pos hα 2) hY]
  rw [hcongr, integral_neg, integral_cexp_quadratic hb k d]
  have hnegb : -b = ((α ^ 2 * Y : ℝ) : ℂ) := by
    dsimp [b]
    push_cast
    ring
  have hsqrt : ((Real.pi : ℂ) / -b) ^ (1 / 2 : ℂ) =
      (Real.sqrt (Real.pi / (α ^ 2 * Y)) : ℂ) := by
    rw [hnegb, ← Complex.ofReal_div,
      show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num,
      ← Complex.ofReal_cpow (by positivity), ← Real.sqrt_eq_rpow]
  have hexp_arg : d - k ^ 2 / (4 * b) = ((-u ^ 2 / (4 * α ^ 2 * Y) : ℝ) : ℂ) := by
    have hαc : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hα.ne'
    have hYc : (Y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hY.ne'
    have hbc : 4 * b ≠ 0 := by
      dsimp [b]
      exact mul_ne_zero (by norm_num) (neg_ne_zero.mpr (mul_ne_zero (pow_ne_zero 2 hαc) hYc))
    dsimp [b, k, d]
    push_cast
    field_simp
    ring_nf
    simp only [Complex.I_sq]
    ring
  rw [hsqrt, hexp_arg, ← Complex.ofReal_exp, mul_neg]
  have hreal_eq :
      1 / (2 * Real.pi) * (Real.sqrt (Real.pi / (α ^ 2 * Y)) *
          Real.exp (-u ^ 2 / (4 * α ^ 2 * Y))) =
        1 / (2 * Real.sqrt Real.pi * α * Real.sqrt Y) *
          Real.exp (-u ^ 2 / (4 * α ^ 2 * Y)) := by
    have hsqrt_eq : Real.sqrt (Real.pi / (α ^ 2 * Y)) =
        Real.sqrt Real.pi / (α * Real.sqrt Y) := by
      rw [Real.sqrt_div Real.pi_pos.le, Real.sqrt_mul (sq_nonneg α), Real.sqrt_sq hα.le]
    have hpi : Real.pi = Real.sqrt Real.pi * Real.sqrt Real.pi :=
      (Real.mul_self_sqrt Real.pi_pos.le).symm
    rw [hsqrt_eq]
    have hpi_s : Real.sqrt Real.pi ≠ 0 := Real.sqrt_ne_zero'.mpr Real.pi_pos
    have hY_s : Real.sqrt Y ≠ 0 := Real.sqrt_ne_zero'.mpr hY
    calc
      1 / (2 * Real.pi) * (Real.sqrt Real.pi / (α * Real.sqrt Y) *
          Real.exp (-u ^ 2 / (4 * α ^ 2 * Y)))
        = 1 / (2 * (Real.sqrt Real.pi * Real.sqrt Real.pi)) *
            (Real.sqrt Real.pi / (α * Real.sqrt Y) * Real.exp (-u ^ 2 / (4 * α ^ 2 * Y))) := by
          nth_rw 1 [hpi]
      _ = 1 / (2 * Real.sqrt Real.pi * α * Real.sqrt Y) *
            Real.exp (-u ^ 2 / (4 * α ^ 2 * Y)) := by
          field_simp
  have hcast := congrArg (fun r : ℝ ↦ -(r : ℂ)) hreal_eq
  simpa only [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat]
    using hcast

private lemma hasDerivAt_phiIntegral {α Y c : ℝ} (hα : 0 < α) (hY : 0 < Y) (hc : 0 < c)
    (u₀ : ℝ) :
    HasDerivAt (phiIntegral α Y c)
      (-((1 / (2 * Real.sqrt Real.pi * α * Real.sqrt Y) *
          Real.exp (-u₀ ^ 2 / (4 * α ^ 2 * Y)) : ℝ) : ℂ)) u₀ := by
  let bound : ℝ → ℝ := fun v ↦
    Real.exp (α ^ 2 * Y * c ^ 2 + (|u₀| + 1) * c) * Real.exp (-(α ^ 2 * Y) * v ^ 2)
  have hs : Metric.ball u₀ 1 ∈ 𝓝 u₀ := Metric.ball_mem_nhds u₀ one_pos
  have hF_meas : ∀ᶠ u in 𝓝 u₀, AEStronglyMeasurable (fun v ↦ phiIntegrand α Y c u v) :=
    Eventually.of_forall fun u ↦ (integrable_phiIntegrand hα hY hc u).aestronglyMeasurable
  have hF_int : Integrable (fun v ↦ phiIntegrand α Y c u₀ v) := integrable_phiIntegrand hα hY hc u₀
  have hF'_meas : AEStronglyMeasurable (fun v ↦ phiDerivIntegrand α Y c u₀ v) :=
    (integrable_phiDerivIntegrand hα hY c u₀).aestronglyMeasurable
  have h_bound : ∀ᵐ v ∂volume, ∀ u ∈ Metric.ball u₀ 1,
      ‖phiDerivIntegrand α Y c u v‖ ≤ bound v := by
    refine Eventually.of_forall fun v u hu ↦ ?_
    have hdist : |u - u₀| < 1 := by simpa [Real.dist_eq] using Metric.mem_ball.mp hu
    have hu_neg : -u ≤ |u₀| + 1 := by
      have : -u ≤ -u₀ + 1 := by linarith [(abs_lt.mp hdist).1]
      linarith [neg_le_abs u₀]
    rw [norm_phiDerivIntegrand]
    dsimp [bound]
    rw [← Real.exp_add, ← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    nlinarith [hc.le]
  have h_bound_int : Integrable bound :=
    (integrable_exp_neg_mul_sq (by positivity : 0 < α ^ 2 * Y)).const_mul _
  have h_diff : ∀ᵐ v ∂volume, ∀ u ∈ Metric.ball u₀ 1,
      HasDerivAt (fun x : ℝ ↦ phiIntegrand α Y c x v) (phiDerivIntegrand α Y c u v) u :=
    Eventually.of_forall fun v u _ ↦ hasDerivAt_phiIntegrand hc α Y u v
  have hderiv := (hasDerivAt_integral_of_dominated_loc_of_deriv_le hs hF_meas hF_int hF'_meas
    h_bound h_bound_int h_diff).2
  have hmul : HasDerivAt (fun y : ℝ ↦ (1 / (2 * (Real.pi : ℂ))) * ∫ v : ℝ, phiIntegrand α Y c y v)
      ((1 / (2 * (Real.pi : ℂ))) * ∫ v : ℝ, phiDerivIntegrand α Y c u₀ v) u₀ :=
    hderiv.const_mul (1 / (2 * (Real.pi : ℂ)))
  rw [integral_phiDerivIntegrand hα hY c u₀] at hmul
  exact hmul

private lemma tendsto_phiIntegral_atTop {α Y c : ℝ} (hα : 0 < α) (hY : 0 < Y) (hc : 0 < c) :
    Tendsto (phiIntegral α Y c) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  let I : ℝ := ∫ v : ℝ, Real.exp (-(α ^ 2 * Y) * v ^ 2)
  let C : ℝ := ‖1 / (2 * (Real.pi : ℂ))‖ * (c⁻¹ * Real.exp (α ^ 2 * Y * c ^ 2) * I)
  have hbound : ∀ u : ℝ, ‖phiIntegral α Y c u‖ ≤ C * Real.exp (-c * u) := by
    intro u
    rw [phiIntegral, norm_mul]
    have hnorm_le : ‖∫ v : ℝ, phiIntegrand α Y c u v‖ ≤
        ∫ v : ℝ, c⁻¹ * Real.exp (α ^ 2 * Y * c ^ 2 - u * c) * Real.exp (-(α ^ 2 * Y) * v ^ 2) := by
      refine (norm_integral_le_integral_norm _).trans ?_
      refine integral_mono (integrable_phiIntegrand hα hY hc u).norm ?_ fun v ↦ ?_
      · have h1 := (integrable_exp_neg_mul_sq (by positivity : 0 < α ^ 2 * Y)).const_mul
          (c⁻¹ * Real.exp (α ^ 2 * Y * c ^ 2 - u * c))
        exact h1.congr (Eventually.of_forall fun v ↦ by ring)
      · rw [phiIntegrand, norm_div, norm_exp_quad_sub, div_eq_inv_mul]
        calc ‖(c : ℂ) + (v : ℂ) * Complex.I‖⁻¹ *
              (Real.exp (α ^ 2 * Y * c ^ 2 - u * c) * Real.exp (-(α ^ 2 * Y) * v ^ 2))
            ≤ c⁻¹ * (Real.exp (α ^ 2 * Y * c ^ 2 - u * c) * Real.exp (-(α ^ 2 * Y) * v ^ 2)) :=
              mul_le_mul_of_nonneg_right (inv_anti₀ hc (re_le_norm_add_mul_I c v)) (by positivity)
          _ = c⁻¹ * Real.exp (α ^ 2 * Y * c ^ 2 - u * c) * Real.exp (-(α ^ 2 * Y) * v ^ 2) := by
              ring
    have hstep : ‖∫ v : ℝ, phiIntegrand α Y c u v‖ ≤
        c⁻¹ * Real.exp (α ^ 2 * Y * c ^ 2) * I * Real.exp (-c * u) := by
      refine hnorm_le.trans_eq ?_
      rw [integral_const_mul]
      have hexp : Real.exp (α ^ 2 * Y * c ^ 2 - u * c) =
          Real.exp (α ^ 2 * Y * c ^ 2) * Real.exp (-c * u) := by
        rw [← Real.exp_add]
        congr 1
        ring
      rw [hexp]
      dsimp [I]
      ring
    calc ‖1 / (2 * (Real.pi : ℂ))‖ * ‖∫ v : ℝ, phiIntegrand α Y c u v‖
        ≤ ‖1 / (2 * (Real.pi : ℂ))‖ *
            (c⁻¹ * Real.exp (α ^ 2 * Y * c ^ 2) * I * Real.exp (-c * u)) :=
          mul_le_mul_of_nonneg_left hstep (norm_nonneg _)
      _ = C * Real.exp (-c * u) := by dsimp [C]; ring
  have hlim : Tendsto (fun u : ℝ ↦ C * Real.exp (-c * u)) atTop (𝓝 0) := by
    have hlin : Tendsto (fun u : ℝ ↦ -c * u) atTop atBot :=
      tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hc)
    simpa using (Real.tendsto_exp_atBot.comp hlin).const_mul C
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
    (fun u ↦ norm_nonneg _) hbound

private lemma phiIntegral_eq_erfc {α Y c : ℝ} (hα : 0 < α) (hY : 0 < Y) (hc : 0 < c) (u : ℝ) :
    phiIntegral α Y c u =
      (((1 / 2 : ℝ) * TauCeti.Real.erfc (u / (2 * α * Real.sqrt Y)) : ℝ) : ℂ) := by
  let g : ℝ → ℝ := fun x ↦ (1 / 2 : ℝ) * TauCeti.Real.erfc (x / (2 * α * Real.sqrt Y))
  let diff : ℝ → ℂ := fun x ↦ phiIntegral α Y c x - (g x : ℂ)
  have hg_deriv : ∀ x : ℝ, HasDerivAt g
      (-(1 / (2 * Real.sqrt Real.pi * α * Real.sqrt Y) *
          Real.exp (-x ^ 2 / (4 * α ^ 2 * Y)))) x := by
    intro x
    have hinner : HasDerivAt (fun t : ℝ ↦ t / (2 * α * Real.sqrt Y))
        (1 / (2 * α * Real.sqrt Y)) x := by
      simpa using (hasDerivAt_id x).div_const (2 * α * Real.sqrt Y)
    have hcomp : HasDerivAt g
        ((1 / 2 : ℝ) * (-(2 / Real.sqrt Real.pi * Real.exp (-(x / (2 * α * Real.sqrt Y)) ^ 2)) *
          (1 / (2 * α * Real.sqrt Y)))) x :=
      ((TauCeti.Real.hasDerivAt_erfc (x / (2 * α * Real.sqrt Y))).comp x hinner).const_mul
        (1 / 2 : ℝ)
    convert hcomp using 1
    have hY0 : Y ≠ 0 := hY.ne'
    have hYs : Real.sqrt Y ≠ 0 := Real.sqrt_ne_zero'.mpr hY
    have hpis : Real.sqrt Real.pi ≠ 0 := Real.sqrt_ne_zero'.mpr Real.pi_pos
    have hα0 : α ≠ 0 := hα.ne'
    have hsq : -(x / (2 * α * Real.sqrt Y)) ^ 2 = -x ^ 2 / (4 * α ^ 2 * Y) := by
      rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt hY.le]
      ring
    rw [hsq]
    field_simp
  have hdiff_deriv : ∀ x : ℝ, HasDerivAt diff 0 x := by
    intro x
    have h1 := hasDerivAt_phiIntegral hα hY hc x
    have h2 := (hg_deriv x).ofReal_comp
    have hsub : HasDerivAt (fun y : ℝ ↦ phiIntegral α Y c y - (g y : ℂ))
        (-((1 / (2 * Real.sqrt Real.pi * α * Real.sqrt Y) *
            Real.exp (-x ^ 2 / (4 * α ^ 2 * Y)) : ℝ) : ℂ) -
          ((-(1 / (2 * Real.sqrt Real.pi * α * Real.sqrt Y) *
            Real.exp (-x ^ 2 / (4 * α ^ 2 * Y))) : ℝ) : ℂ)) x := h1.sub h2
    simpa only [Complex.ofReal_neg, sub_self] using hsub
  have hconst : ∀ x : ℝ, diff u = diff x := fun x ↦
    is_const_of_deriv_eq_zero (fun y ↦ (hdiff_deriv y).differentiableAt)
      (fun y ↦ (hdiff_deriv y).deriv) u x
  have hlim_g : Tendsto (fun x : ℝ ↦ (g x : ℂ)) atTop (𝓝 0) := by
    have hdiv : Tendsto (fun x : ℝ ↦ x / (2 * α * Real.sqrt Y)) atTop atTop :=
      tendsto_id.atTop_div_const (by positivity)
    have hreal : Tendsto g atTop (𝓝 0) := by
      simpa [g] using (TauCeti.Real.tendsto_erfc_atTop.comp hdiv).const_mul (1 / 2 : ℝ)
    have hcomp := Complex.continuous_ofReal.continuousAt.tendsto.comp hreal
    simpa only [Function.comp_def, Complex.ofReal_zero] using hcomp
  have hlim_diff : Tendsto diff atTop (𝓝 0) := by
    simpa [diff] using (tendsto_phiIntegral_atTop hα hY hc).sub hlim_g
  have hlim_const : Tendsto diff atTop (𝓝 (diff u)) :=
    (tendsto_const_nhds (x := diff u)).congr hconst
  have hzero : diff u = 0 := tendsto_nhds_unique hlim_const hlim_diff
  exact sub_eq_zero.mp hzero

private lemma gaussianPerronKernel_mul_natCast_cpow {X : ℝ} (hX : 0 < X) (α : ℝ)
    {n : ℕ} (hn : 1 ≤ n) (z : ℂ) :
    gaussianPerronKernel X α z * (n : ℂ) ^ (-z) =
      Complex.exp ((α : ℂ) ^ 2 * (Real.log X : ℂ) * z ^ 2 -
        ((Real.log n - Real.log X : ℝ) : ℂ) * z) := by
  have hXc : (X : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hX.ne'
  have hnc : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.one_le_iff_ne_zero.mp hn)
  rw [gaussianPerronKernel_def, mul_right_comm, Complex.cpow_def_of_ne_zero hXc,
    Complex.cpow_def_of_ne_zero hnc, ← Complex.ofReal_log hX.le, ← Complex.natCast_log,
    ← Complex.exp_add, ← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- **Prime-side weight evaluation**: for $X > 1$, $\alpha > 0$, $c > 0$, and $n \ge 1$,
$$W_{X,\alpha}(n) = \frac{1}{2}\mathrm{erfc}\!\left(\frac{\log n - \log X}
  {2\alpha\sqrt{\log X}}\right).$$ -/
theorem gaussianPerronWeightIntegral_eq_erfc {X α : ℝ} (hX : 1 < X) (hα : 0 < α)
    {c : ℝ} (hc : 0 < c) {n : ℕ} (hn : 1 ≤ n) :
    gaussianPerronWeightIntegral X α c n = (gaussianPerronWeight X α n : ℂ) := by
  have hXpos : 0 < X := zero_lt_one.trans hX
  have hYpos : 0 < Real.log X := Real.log_pos hX
  have heq : gaussianPerronWeightIntegral X α c n =
      phiIntegral α (Real.log X) c (Real.log n - Real.log X) := by
    rw [gaussianPerronWeightIntegral_def, verticalLineIntegral_def, phiIntegral]
    congr 2
    ext v
    rw [div_mul_eq_mul_div, gaussianPerronKernel_mul_natCast_cpow hXpos α hn]
    rfl
  rw [heq, phiIntegral_eq_erfc hα hYpos hc, gaussianPerronWeight_of_one_le X α hn]

/-! ### Prime-side series representation and universal summability -/

private lemma verticalLineIntegral_vonMangoldt_term {X α : ℝ} (hX : 1 < X) (hα : 0 < α)
    (s : ℂ) {c : ℝ} (hc : 0 < c) (n : ℕ) :
    verticalLineIntegral c
        (fun z ↦ LSeries.term (fun k ↦ (Λ k : ℂ)) (s + z) n *
          (gaussianPerronKernel X α z / z)) =
      (Λ n : ℂ) / (n : ℂ) ^ s * (gaussianPerronWeight X α n : ℂ) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [ArithmeticFunction.map_zero]
  · have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn
    have hnc : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
    have hcongr : ∀ v : ℝ,
        LSeries.term (fun k ↦ (Λ k : ℂ)) (s + ((c : ℂ) + (v : ℂ) * Complex.I)) n *
            (gaussianPerronKernel X α ((c : ℂ) + (v : ℂ) * Complex.I) /
              ((c : ℂ) + (v : ℂ) * Complex.I)) =
          ((Λ n : ℂ) / (n : ℂ) ^ s) *
            ((gaussianPerronKernel X α ((c : ℂ) + (v : ℂ) * Complex.I) /
                ((c : ℂ) + (v : ℂ) * Complex.I)) *
              (n : ℂ) ^ (-((c : ℂ) + (v : ℂ) * Complex.I))) := by
      intro v
      rw [LSeries.term_of_ne_zero hn, Complex.cpow_add _ _ hnc, Complex.cpow_neg]
      ring
    rw [verticalLineIntegral_congr
        (g := fun z ↦ ((Λ n : ℂ) / (n : ℂ) ^ s) *
          ((gaussianPerronKernel X α z / z) * (n : ℂ) ^ (-z)))
        hcongr,
      verticalLineIntegral_const_mul, ← gaussianPerronWeightIntegral_def,
      gaussianPerronWeightIntegral_eq_erfc hX hα hc hn1]

private lemma norm_mul_gaussianPerronKernel_div_le {X α c v M : ℝ} (hX : 0 < X) (hc : 0 < c)
    {w : ℂ} (hw : ‖w‖ ≤ M) :
    ‖w * (gaussianPerronKernel X α ((c : ℂ) + (v : ℂ) * Complex.I) /
        ((c : ℂ) + (v : ℂ) * Complex.I))‖ ≤
      M * (X ^ c * Real.exp (α ^ 2 * Real.log X * c ^ 2) / c) *
        Real.exp (-(α ^ 2 * Real.log X) * v ^ 2) := by
  have hM0 : 0 ≤ M := (norm_nonneg w).trans hw
  have hexp : Real.exp (α ^ 2 * Real.log X * (c ^ 2 - v ^ 2)) =
      Real.exp (α ^ 2 * Real.log X * c ^ 2) * Real.exp (-(α ^ 2 * Real.log X) * v ^ 2) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [norm_mul, norm_gaussianPerronKernel_div_add_mul_I hX, hexp]
  have hdiv : X ^ c * (Real.exp (α ^ 2 * Real.log X * c ^ 2) *
        Real.exp (-(α ^ 2 * Real.log X) * v ^ 2)) / ‖(c : ℂ) + (v : ℂ) * Complex.I‖ =
      X ^ c * (Real.exp (α ^ 2 * Real.log X * c ^ 2) / ‖(c : ℂ) + (v : ℂ) * Complex.I‖) *
        Real.exp (-(α ^ 2 * Real.log X) * v ^ 2) := by
    ring
  rw [hdiv, ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  have hfac : X ^ c * (Real.exp (α ^ 2 * Real.log X * c ^ 2) / ‖(c : ℂ) + (v : ℂ) * Complex.I‖) ≤
      X ^ c * Real.exp (α ^ 2 * Real.log X * c ^ 2) / c := by
    rw [mul_div_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    exact div_le_div_of_nonneg_left (Real.exp_pos _).le hc (re_le_norm_add_mul_I c v)
  exact mul_le_mul hw hfac (by positivity) hM0

private lemma verticalIntegrable_vonMangoldt_term {X α : ℝ} (hX : 1 < X) (hα : 0 < α)
    (s : ℂ) {c : ℝ} (hc : 0 < c) (n : ℕ) :
    Complex.VerticalIntegrable
      (fun z ↦ LSeries.term (fun k ↦ (Λ k : ℂ)) (s + z) n *
        (gaussianPerronKernel X α z / z)) c := by
  have hXpos : 0 < X := zero_lt_one.trans hX
  have hYpos : 0 < Real.log X := Real.log_pos hX
  rcases eq_or_ne n 0 with rfl | hn
  · simp [Complex.VerticalIntegrable]
  · have hnc : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
    have hcont : Continuous (fun v : ℝ ↦
        LSeries.term (fun k ↦ (Λ k : ℂ)) (s + ((c : ℂ) + (v : ℂ) * Complex.I)) n *
          (gaussianPerronKernel X α ((c : ℂ) + (v : ℂ) * Complex.I) /
            ((c : ℂ) + (v : ℂ) * Complex.I))) := by
      refine Continuous.mul ?_ ?_
      · simp_rw [LSeries.term_of_ne_zero hn]
        refine continuous_const.div ?_ (fun v ↦ Complex.cpow_ne_zero_iff.mpr (Or.inl hnc))
        exact Continuous.const_cpow (by fun_prop) (Or.inl hnc)
      · refine Continuous.div ?_ (by fun_prop) (fun v ↦ add_mul_I_ne_zero hc v)
        unfold gaussianPerronKernel
        exact (Continuous.const_cpow (by fun_prop)
          (Or.inl (Complex.ofReal_ne_zero.mpr hXpos.ne'))).mul (by fun_prop)
    let K : ℝ := ‖LSeries.term (fun k ↦ (Λ k : ℂ)) (s + (c : ℂ)) n‖ *
      (X ^ c * Real.exp (α ^ 2 * Real.log X * c ^ 2) / c)
    have hdom : Integrable (fun v : ℝ ↦ K * Real.exp (-(α ^ 2 * Real.log X) * v ^ 2)) :=
      (integrable_exp_neg_mul_sq (by positivity : 0 < α ^ 2 * Real.log X)).const_mul K
    refine hdom.mono' hcont.aestronglyMeasurable (Eventually.of_forall fun v ↦ ?_)
    have hre : (s + ((c : ℂ) + (v : ℂ) * Complex.I)).re = (s + (c : ℂ)).re := by simp
    have hterm : ‖LSeries.term (fun k ↦ (Λ k : ℂ)) (s + ((c : ℂ) + (v : ℂ) * Complex.I)) n‖ ≤
        ‖LSeries.term (fun k ↦ (Λ k : ℂ)) (s + (c : ℂ)) n‖ := by
      simp [LSeries.norm_term_eq, hre]
    exact norm_mul_gaussianPerronKernel_div_le hXpos hc hterm

private lemma summable_integral_norm_vonMangoldt_term {X α : ℝ} (hX : 1 < X) (hα : 0 < α)
    {s : ℂ} {c : ℝ} (hc : max 0 (1 - s.re) < c) :
    Summable fun n : ℕ ↦
      ∫ v : ℝ, ‖LSeries.term (fun k ↦ (Λ k : ℂ)) (s + ((c : ℂ) + (v : ℂ) * Complex.I)) n *
        (gaussianPerronKernel X α ((c : ℂ) + (v : ℂ) * Complex.I) /
          ((c : ℂ) + (v : ℂ) * Complex.I))‖ := by
  have hXpos : 0 < X := zero_lt_one.trans hX
  have hYpos : 0 < Real.log X := Real.log_pos hX
  have hc_pos : 0 < c := lt_of_le_of_lt (le_max_left _ _) hc
  have hsc : 1 < (s + (c : ℂ)).re := by
    have : 1 - s.re < c := lt_of_le_of_lt (le_max_right _ _) hc
    simp only [Complex.add_re, Complex.ofReal_re]
    linarith
  have hL : Summable (fun n : ℕ ↦ ‖LSeries.term (fun k ↦ (Λ k : ℂ)) (s + (c : ℂ)) n‖) :=
    (ArithmeticFunction.LSeriesSummable_vonMangoldt hsc).norm
  let C : ℝ := (X ^ c * Real.exp (α ^ 2 * Real.log X * c ^ 2) / c) *
    ∫ v : ℝ, Real.exp (-(α ^ 2 * Real.log X) * v ^ 2)
  refine (hL.mul_right C).of_nonneg_of_le (fun n ↦ integral_nonneg fun _ ↦ norm_nonneg _)
    (fun n ↦ ?_)
  have hint_n := (verticalIntegrable_vonMangoldt_term hX hα s hc_pos n).norm
  have hdom_n : Integrable (fun v : ℝ ↦
      ‖LSeries.term (fun k ↦ (Λ k : ℂ)) (s + (c : ℂ)) n‖ *
        (X ^ c * Real.exp (α ^ 2 * Real.log X * c ^ 2) / c) *
        Real.exp (-(α ^ 2 * Real.log X) * v ^ 2)) :=
    (integrable_exp_neg_mul_sq (by positivity : 0 < α ^ 2 * Real.log X)).const_mul _
  refine (integral_mono hint_n hdom_n fun v ↦ ?_).trans_eq ?_
  · have hre : (s + ((c : ℂ) + (v : ℂ) * Complex.I)).re = (s + (c : ℂ)).re := by simp
    have hterm : ‖LSeries.term (fun k ↦ (Λ k : ℂ)) (s + ((c : ℂ) + (v : ℂ) * Complex.I)) n‖ ≤
        ‖LSeries.term (fun k ↦ (Λ k : ℂ)) (s + (c : ℂ)) n‖ := by
      simp [LSeries.norm_term_eq, hre]
    exact norm_mul_gaussianPerronKernel_div_le hXpos hc_pos hterm
  · rw [integral_const_mul]
    dsimp [C]
    ring

/-- The vertical-line integrand defining `gaussianPerronWeightIntegral` is
`Complex.VerticalIntegrable` along $\mathrm{Re}(z) = c$ for $X > 1$, $\alpha > 0$, $c > 0$,
and $n \in \mathbb{N}$. -/
theorem verticalIntegrable_gaussianPerronWeight {X α : ℝ} (hX : 1 < X) (hα : 0 < α)
    {c : ℝ} (hc : 0 < c) (n : ℕ) :
    Complex.VerticalIntegrable
      (fun z ↦ (gaussianPerronKernel X α z / z) * (n : ℂ) ^ (-z)) c := by
  have hXpos : 0 < X := zero_lt_one.trans hX
  have hYpos : 0 < Real.log X := Real.log_pos hX
  rcases eq_or_ne n 0 with rfl | hn
  · have hzero : (fun v : ℝ ↦ (gaussianPerronKernel X α ((c : ℂ) + (v : ℂ) * Complex.I) /
        ((c : ℂ) + (v : ℂ) * Complex.I)) * ((0 : ℕ) : ℂ) ^ (-((c : ℂ) + (v : ℂ) * Complex.I))) =
        0 := by
      ext v
      have hne : -((c : ℂ) + (v : ℂ) * Complex.I) ≠ 0 := by
        intro h
        have hre := congrArg Complex.re h
        simp at hre
        linarith
      rw [Nat.cast_zero, Complex.zero_cpow hne, mul_zero]
      rfl
    rw [Complex.VerticalIntegrable, hzero]
    exact integrable_zero ℝ ℂ volume
  · have hcongr : (fun v : ℝ ↦ (gaussianPerronKernel X α ((c : ℂ) + (v : ℂ) * Complex.I) /
        ((c : ℂ) + (v : ℂ) * Complex.I)) * (n : ℂ) ^ (-((c : ℂ) + (v : ℂ) * Complex.I))) =
        fun v : ℝ ↦ phiIntegrand α (Real.log X) c (Real.log n - Real.log X) v := by
      ext v
      rw [div_mul_eq_mul_div,
        gaussianPerronKernel_mul_natCast_cpow hXpos α (Nat.one_le_iff_ne_zero.mpr hn)]
      rfl
    rw [Complex.VerticalIntegrable, hcongr]
    exact integrable_phiIntegrand hα hYpos hc (Real.log n - Real.log X)

/-- The vertical-line integrand defining `smoothedPrimeIntegral` is `Complex.VerticalIntegrable`
along $\mathrm{Re}(z) = c$ whenever $X > 1$, $\alpha > 0$, and $c > \max(0, 1 - \mathrm{Re}(s))$. -/
theorem verticalIntegrable_smoothedPrime {X α : ℝ} (hX : 1 < X) (hα : 0 < α)
    {s : ℂ} {c : ℝ} (hc : max 0 (1 - s.re) < c) :
    Complex.VerticalIntegrable
      (fun z ↦ logDeriv riemannZeta (s + z) * (gaussianPerronKernel X α z / z)) c := by
  have hXpos : 0 < X := zero_lt_one.trans hX
  have hYpos : 0 < Real.log X := Real.log_pos hX
  have hc_pos : 0 < c := lt_of_le_of_lt (le_max_left _ _) hc
  have hsc : 1 < (s + (c : ℂ)).re := by
    have : 1 - s.re < c := lt_of_le_of_lt (le_max_right _ _) hc
    simp only [Complex.add_re, Complex.ofReal_re]
    linarith
  have hne1 : ∀ v : ℝ, s + ((c : ℂ) + (v : ℂ) * Complex.I) ≠ 1 := by
    intro v h
    have hre := congrArg Complex.re h
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_im, mul_zero, mul_one, sub_self, add_zero, Complex.one_re] at hre
    simp only [Complex.add_re, Complex.ofReal_re] at hsc
    linarith
  have hcont_zeta : Continuous (fun v : ℝ ↦
      logDeriv riemannZeta (s + ((c : ℂ) + (v : ℂ) * Complex.I))) := by
    have hsub : Continuous (fun v : ℝ ↦ s + ((c : ℂ) + (v : ℂ) * Complex.I)) := by fun_prop
    have hcont_deriv : Continuous (fun v : ℝ ↦
        deriv riemannZeta (s + ((c : ℂ) + (v : ℂ) * Complex.I))) :=
      (analyticOn_riemannZeta.deriv.continuousOn).comp_continuous hsub fun v ↦
        Set.mem_compl_singleton_iff.mpr (hne1 v)
    have hcont_val : Continuous (fun v : ℝ ↦
        riemannZeta (s + ((c : ℂ) + (v : ℂ) * Complex.I))) :=
      differentiableOn_riemannZeta.continuousOn.comp_continuous hsub fun v ↦
        Set.mem_compl_singleton_iff.mpr (hne1 v)
    refine hcont_deriv.div hcont_val fun v ↦ riemannZeta_ne_zero_of_one_lt_re ?_
    simpa [Complex.add_re, Complex.ofReal_re] using hsc
  have hcont_kern : Continuous (fun v : ℝ ↦
      gaussianPerronKernel X α ((c : ℂ) + (v : ℂ) * Complex.I) /
        ((c : ℂ) + (v : ℂ) * Complex.I)) := by
    refine Continuous.div ?_ (by fun_prop) (fun v ↦ add_mul_I_ne_zero hc_pos v)
    unfold gaussianPerronKernel
    exact (Continuous.const_cpow (by fun_prop)
      (Or.inl (Complex.ofReal_ne_zero.mpr hXpos.ne'))).mul (by fun_prop)
  have hL : Summable (fun n : ℕ ↦ ‖LSeries.term (fun k ↦ (Λ k : ℂ)) (s + (c : ℂ)) n‖) :=
    (ArithmeticFunction.LSeriesSummable_vonMangoldt hsc).norm
  let M : ℝ := ∑' n : ℕ, ‖LSeries.term (fun k ↦ (Λ k : ℂ)) (s + (c : ℂ)) n‖
  let K : ℝ := M * (X ^ c * Real.exp (α ^ 2 * Real.log X * c ^ 2) / c)
  have hdom : Integrable (fun v : ℝ ↦ K * Real.exp (-(α ^ 2 * Real.log X) * v ^ 2)) :=
    (integrable_exp_neg_mul_sq (by positivity : 0 < α ^ 2 * Real.log X)).const_mul K
  refine hdom.mono' (hcont_zeta.mul hcont_kern).aestronglyMeasurable
    (Eventually.of_forall fun v ↦ ?_)
  have hre_v : 1 < (s + ((c : ℂ) + (v : ℂ) * Complex.I)).re := by
    simpa [Complex.add_re, Complex.ofReal_re] using hsc
  have hlog : logDeriv riemannZeta (s + ((c : ℂ) + (v : ℂ) * Complex.I)) =
      -LSeries (fun k ↦ (Λ k : ℂ)) (s + ((c : ℂ) + (v : ℂ) * Complex.I)) := by
    rw [ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hre_v, logDeriv_apply,
      neg_div, neg_neg]
  have hnorm_log : ‖logDeriv riemannZeta (s + ((c : ℂ) + (v : ℂ) * Complex.I))‖ ≤ M := by
    rw [hlog, norm_neg, LSeries]
    refine (norm_tsum_le_tsum_norm ?_).trans_eq ?_
    · exact (ArithmeticFunction.LSeriesSummable_vonMangoldt hre_v).norm
    · refine tsum_congr fun n ↦ ?_
      have hre : (s + ((c : ℂ) + (v : ℂ) * Complex.I)).re = (s + (c : ℂ)).re := by simp
      simp [LSeries.norm_term_eq, hre]
  exact norm_mul_gaussianPerronKernel_div_le hXpos hc_pos hnorm_log

/-- **Prime-side series representation** along any vertical line $\mathrm{Re}(z) = c$ with
$c > \max(0, 1 - \mathrm{Re}(s))$: for $X > 1$ and $\alpha > 0$,
$$P_{X,\alpha}(s) = -\sum_{n=1}^{\infty} \frac{\Lambda(n)}{n^s} W_{X,\alpha}(n).$$ -/
theorem smoothedPrimeIntegral_eq_tsum {X α : ℝ} (hX : 1 < X) (hα : 0 < α) {s : ℂ} {c : ℝ}
    (hc : max 0 (1 - s.re) < c) :
    smoothedPrimeIntegral X α c s =
      -∑' n : ℕ, (Λ n : ℂ) / (n : ℂ) ^ s * (gaussianPerronWeight X α n : ℂ) := by
  have hc_pos : 0 < c := lt_of_le_of_lt (le_max_left _ _) hc
  have hsc : 1 < s.re + c := by
    have : 1 - s.re < c := lt_of_le_of_lt (le_max_right _ _) hc
    linarith
  let F : ℕ → ℂ → ℂ := fun n z ↦
    LSeries.term (fun k ↦ (Λ k : ℂ)) (s + z) n * (gaussianPerronKernel X α z / z)
  have hint : ∀ n : ℕ, Complex.VerticalIntegrable (F n) c :=
    verticalIntegrable_vonMangoldt_term hX hα s hc_pos
  have hsum : Summable fun n : ℕ ↦ ∫ v : ℝ, ‖F n ((c : ℂ) + (v : ℂ) * Complex.I)‖ :=
    summable_integral_norm_vonMangoldt_term hX hα hc
  have htsum := verticalLineIntegral_tsum hint hsum
  have hlhs : verticalLineIntegral c (fun z ↦ ∑' n : ℕ, F n z) =
      -smoothedPrimeIntegral X α c s := by
    rw [smoothedPrimeIntegral_def, ← verticalLineIntegral_neg]
    refine verticalLineIntegral_congr fun v ↦ ?_
    have hre_v : 1 < (s + ((c : ℂ) + (v : ℂ) * Complex.I)).re := by
      simpa [Complex.add_re, Complex.ofReal_re] using hsc
    have hLsum := ArithmeticFunction.LSeriesSummable_vonMangoldt hre_v
    have hlog := ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hre_v
    dsimp [F]
    rw [tsum_mul_right]
    change LSeries (fun k ↦ (Λ k : ℂ)) (s + ((c : ℂ) + (v : ℂ) * Complex.I)) * _ = _
    rw [hlog, logDeriv_apply]
    ring
  have hrhs : (∑' n : ℕ, verticalLineIntegral c (F n)) =
      ∑' n : ℕ, (Λ n : ℂ) / (n : ℂ) ^ s * (gaussianPerronWeight X α n : ℂ) :=
    tsum_congr (verticalLineIntegral_vonMangoldt_term hX hα s hc_pos)
  rw [hlhs, hrhs] at htsum
  exact neg_eq_iff_eq_neg.mp htsum

/-- Universal summability of the Gaussian–Perron smoothed Dirichlet series for all
$s \in \mathbb{C}$ whenever $X > 1$ and $\alpha > 0$. -/
theorem summable_vonMangoldt_div_cpow_mul_gaussianPerronWeight {X α : ℝ} (hX : 1 < X)
    (hα : 0 < α) (s : ℂ) :
    Summable (fun n : ℕ ↦ (Λ n : ℂ) / (n : ℂ) ^ s * (gaussianPerronWeight X α n : ℂ)) := by
  let c₀ : ℝ := max 0 (1 - s.re) + 1
  have hc₀ : max 0 (1 - s.re) < c₀ := lt_add_one _
  have hc₀_pos : 0 < c₀ := lt_of_le_of_lt (le_max_left _ _) hc₀
  let F : ℕ → ℂ → ℂ := fun n z ↦
    LSeries.term (fun k ↦ (Λ k : ℂ)) (s + z) n * (gaussianPerronKernel X α z / z)
  have hint : ∀ n : ℕ, Complex.VerticalIntegrable (F n) c₀ :=
    verticalIntegrable_vonMangoldt_term hX hα s hc₀_pos
  have hsum : Summable fun n : ℕ ↦ ∫ v : ℝ, ‖F n ((c₀ : ℂ) + (v : ℂ) * Complex.I)‖ :=
    summable_integral_norm_vonMangoldt_term hX hα hc₀
  have hS := (hasSum_verticalLineIntegral hint hsum).summable
  exact hS.congr (verticalLineIntegral_vonMangoldt_term hX hα s hc₀_pos)

/-- Line independence of `smoothedPrimeIntegral`: for all $c > \max(0, 1 - \mathrm{Re}(s))$,
the vertical-line integral equals the canonical field `smoothedPrimeField`. -/
theorem smoothedPrimeIntegral_eq_smoothedPrimeField {X α : ℝ} (hX : 1 < X) (hα : 0 < α)
    {s : ℂ} {c : ℝ} (hc : max 0 (1 - s.re) < c) :
    smoothedPrimeIntegral X α c s = smoothedPrimeField X α s := by
  rw [smoothedPrimeIntegral_eq_tsum hX hα hc, smoothedPrimeField_def,
    smoothedPrimeIntegral_eq_tsum hX hα (lt_add_one (max 0 (1 - s.re)))]

/-- Prime-side series representation of `smoothedPrimeField` for every $s \in \mathbb{C}$:
$$P_{X,\alpha}(s) = -\sum_{n=1}^{\infty} \frac{\Lambda(n)}{n^s} W_{X,\alpha}(n).$$ -/
theorem smoothedPrimeField_eq_tsum {X α : ℝ} (hX : 1 < X) (hα : 0 < α) (s : ℂ) :
    smoothedPrimeField X α s =
      -∑' n : ℕ, (Λ n : ℂ) / (n : ℂ) ^ s * (gaussianPerronWeight X α n : ℂ) := by
  rw [smoothedPrimeField_def]
  exact smoothedPrimeIntegral_eq_tsum hX hα (lt_add_one (max 0 (1 - s.re)))

/-- `HasSum` version of the prime-side series representation of `smoothedPrimeField`. -/
theorem hasSum_smoothedPrimeField {X α : ℝ} (hX : 1 < X) (hα : 0 < α) (s : ℂ) :
    HasSum (fun n : ℕ ↦ -((Λ n : ℂ) / (n : ℂ) ^ s * (gaussianPerronWeight X α n : ℂ)))
      (smoothedPrimeField X α s) := by
  rw [smoothedPrimeField_eq_tsum hX hα s, ← tsum_neg]
  exact (summable_vonMangoldt_div_cpow_mul_gaussianPerronWeight hX hα s).neg.hasSum

/-! ### Prime-force defect and finite prime-power truncation -/

/-- The Gaussian–Perron prime-force defect
$$\Delta_{X,\alpha}(s) = \left(\mathrm{Re}(s) - \frac{1}{2}\right)
  \mathrm{Re}\!\left(P_{X,\alpha}(s) - \frac{\zeta'}{\zeta}(s)\right).$$ -/
noncomputable def primeForceDefect (X α : ℝ) (s : ℂ) : ℝ :=
  (s.re - 1 / 2) * (smoothedPrimeField X α s - logDeriv riemannZeta s).re

/-- Unfolding lemma for `primeForceDefect`. -/
lemma primeForceDefect_def (X α : ℝ) (s : ℂ) :
    primeForceDefect X α s =
      (s.re - 1 / 2) * (smoothedPrimeField X α s - logDeriv riemannZeta s).re :=
  rfl

/-- Equivalent expression for `primeForceDefect` using `smoothedPrimeIntegral` along any vertical
line $\mathrm{Re}(z) = c > \max(0, 1 - \mathrm{Re}(s))$. -/
theorem primeForceDefect_eq_of_c {X α : ℝ} (hX : 1 < X) (hα : 0 < α) {s : ℂ} {c : ℝ}
    (hc : max 0 (1 - s.re) < c) :
    primeForceDefect X α s =
      (s.re - 1 / 2) * (smoothedPrimeIntegral X α c s - logDeriv riemannZeta s).re := by
  rw [primeForceDefect_def, smoothedPrimeIntegral_eq_smoothedPrimeField hX hα hc]

/-- The truncated prime-power sum
$$P_{X,\alpha}^{(N)}(s) = -\sum_{\substack{n = p^k \\ 1 \le n \le N}}
  \frac{\Lambda(n)}{n^s} W_{X,\alpha}(n).$$ -/
noncomputable def truncatedPrimePowerField (X α : ℝ) (N : ℕ) (s : ℂ) : ℂ :=
  -∑ n ∈ (Finset.Icc 1 N).filter IsPrimePow,
    (Λ n : ℂ) / (n : ℂ) ^ s * (gaussianPerronWeight X α n : ℂ)

/-- Unfolding lemma for `truncatedPrimePowerField`. -/
lemma truncatedPrimePowerField_def (X α : ℝ) (N : ℕ) (s : ℂ) :
    truncatedPrimePowerField X α N s =
      -∑ n ∈ (Finset.Icc 1 N).filter IsPrimePow,
        (Λ n : ℂ) / (n : ℂ) ^ s * (gaussianPerronWeight X α n : ℂ) :=
  rfl

/-- Since $\Lambda(n) = 0$ unless $n$ is a prime power, `truncatedPrimePowerField` equals the
full sum over $1 \le n \le N$. -/
theorem truncatedPrimePowerField_eq_sum_vonMangoldt (X α : ℝ) (N : ℕ) (s : ℂ) :
    truncatedPrimePowerField X α N s =
      -∑ n ∈ Finset.Icc 1 N, (Λ n : ℂ) / (n : ℂ) ^ s * (gaussianPerronWeight X α n : ℂ) := by
  rw [truncatedPrimePowerField_def]
  congr 1
  refine Finset.sum_filter_of_ne fun n _ hne ↦ ?_
  by_contra hnot
  apply hne
  simp [ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr hnot]

/-- As the truncation cutoff $N \to \infty$, the truncated prime-power field converges to
`smoothedPrimeField` for every $s \in \mathbb{C}$. -/
theorem tendsto_truncatedPrimePowerField {X α : ℝ} (hX : 1 < X) (hα : 0 < α) (s : ℂ) :
    Tendsto (fun N : ℕ ↦ truncatedPrimePowerField X α N s) atTop
      (𝓝 (smoothedPrimeField X α s)) := by
  let f : ℕ → ℂ := fun n ↦ (Λ n : ℂ) / (n : ℂ) ^ s * (gaussianPerronWeight X α n : ℂ)
  have hf0 : f 0 = 0 := by simp [f, ArithmeticFunction.map_zero]
  have heq : ∀ N : ℕ, truncatedPrimePowerField X α N s =
      -∑ n ∈ Finset.range (N + 1), f n := by
    intro N
    rw [truncatedPrimePowerField_eq_sum_vonMangoldt]
    congr 1
    have hrange : Finset.range (N + 1) = insert 0 (Finset.Icc 1 N) := by
      ext n
      simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
      omega
    rw [hrange, Finset.sum_insert (by simp), hf0, zero_add]
  have hhasSum : HasSum f (-smoothedPrimeField X α s) := by
    simpa only [neg_neg] using (hasSum_smoothedPrimeField hX hα s).neg
  have htend : Tendsto (fun N : ℕ ↦ -∑ n ∈ Finset.range (N + 1), f n) atTop
      (𝓝 (smoothedPrimeField X α s)) := by
    have h1 : Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.range N, f n) atTop
        (𝓝 (-smoothedPrimeField X α s)) := hhasSum.tendsto_sum_nat
    have h2 := (h1.comp (tendsto_add_atTop_nat 1)).neg
    simpa only [Function.comp_def, neg_neg] using h2
  exact htend.congr fun N ↦ (heq N).symm

end PrimeSmoothing

end Papers.arxiv_2607_04316
