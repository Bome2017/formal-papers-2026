module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gang Yang, Yaping Mao, "Complete Resolution
   of the Butler-Costello-Graham Conjecture on Monochromatic Constellations", arXiv:2604.02115,
   https://arxiv.org/abs/2604.02115. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic

/-!
# Fourier Mode Integrals and Mixed Correlations on the Unit Square

Formalizes the oscillatory interval integrals, Fourier modes, and mixed correlation estimates
used to construct a negative second-variation direction for monochromatic constellations,
under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2604_02115.expIntervalIntegral`,
  `Papers.arxiv_2604_02115.expIntervalIntegral_eq`,
  `Papers.arxiv_2604_02115.expIntervalIntegral_int`,
  `Papers.arxiv_2604_02115.expIntervalIntegral_eq_exp_mul_sinc`,
  `Papers.arxiv_2604_02115.expIntervalIntegral_mul_sub`,
  `Papers.arxiv_2604_02115.expIntervalIntegral_mul_sub_of_ne`.
* `Papers.arxiv_2604_02115.fourierModeU`, `Papers.arxiv_2604_02115.fourierModeV`,
  `Papers.arxiv_2604_02115.affineBlend`,
  `Papers.arxiv_2604_02115.contDiff_fourierModeU`,
  `Papers.arxiv_2604_02115.contDiff_fourierModeV`,
  `Papers.arxiv_2604_02115.abs_fourierModeU_le_one`,
  `Papers.arxiv_2604_02115.abs_fourierModeV_le_one`,
  `Papers.arxiv_2604_02115.integral_cos_two_pi_linear`,
  `Papers.arxiv_2604_02115.integral_fourierModeU_affineBlend_mul_eq_zero`.
* `Papers.arxiv_2604_02115.corrU`, `Papers.arxiv_2604_02115.corrU_eq`,
  `Papers.arxiv_2604_02115.corrU_right`, `Papers.arxiv_2604_02115.corrU_pos`,
  `Papers.arxiv_2604_02115.corrU_nonneg`.
* `Papers.arxiv_2604_02115.corrV`, `Papers.arxiv_2604_02115.corrV_eq`,
  `Papers.arxiv_2604_02115.corrV_zero`, `Papers.arxiv_2604_02115.corrV_pos`,
  `Papers.arxiv_2604_02115.corrV_nonneg`.

## Source correspondence

* `Ramsey_Minimal_Graphs.tex` (`arXiv:2604.02115`):
  * `\label{eq:J-def}` — `expIntervalIntegral`, `expIntervalIntegral_eq`,
    `expIntervalIntegral_int`.
  * `\label{lem:J-product}`, `\label{eq:J-product}` — `expIntervalIntegral_mul_sub`,
    `expIntervalIntegral_mul_sub_of_ne`.
  * `\label{lem:T2u-zero}` (pair orthogonality) — `integral_fourierModeU_affineBlend_mul_eq_zero`.
  * `\label{lem:Uab}`, `\label{eq:Uab}` — `corrU`, `corrU_eq`, `corrU_right`, `corrU_pos`.
  * `\label{lem:Vab}`, `\label{eq:Vab}` — `corrV`, `corrV_eq`, `corrV_zero`, `corrV_pos`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2604_02115

/-! ### Exponential interval integral `J(θ)` -/

/-- The oscillatory exponential integral `∫₀¹ exp(2πiθx) dx` for `θ : ℝ`. -/
noncomputable def expIntervalIntegral (θ : ℝ) : ℂ :=
  ∫ x in (0 : ℝ)..1, Complex.exp (2 * Real.pi * Complex.I * θ * x)

lemma expIntervalIntegral_def (θ : ℝ) :
    expIntervalIntegral θ = ∫ x in (0 : ℝ)..1, Complex.exp (2 * Real.pi * Complex.I * θ * x) := by
  rfl

/-- Explicit piecewise evaluation of `expIntervalIntegral θ`. -/
theorem expIntervalIntegral_eq (θ : ℝ) :
    expIntervalIntegral θ =
      if θ = 0 then 1
      else (Complex.exp (2 * Real.pi * Complex.I * θ) - 1) / (2 * Real.pi * Complex.I * θ) := by
  rw [expIntervalIntegral_def]
  split_ifs with hθ
  · subst hθ
    simp
  · let c : ℂ := 2 * Real.pi * Complex.I * θ
    have hc : c ≠ 0 := by
      simp [c, Real.pi_ne_zero, Complex.I_ne_zero, hθ]
    have hint :
        (∫ x in (0 : ℝ)..1, Complex.exp (2 * Real.pi * Complex.I * θ * x)) =
          ∫ x in (0 : ℝ)..1, Complex.exp (c * x) := by
      refine intervalIntegral.integral_congr fun x _ ↦ ?_
      simp [c, mul_assoc]
    rw [hint, integral_exp_mul_complex hc]
    simp [c]

@[simp]
theorem expIntervalIntegral_zero : expIntervalIntegral 0 = 1 := by
  rw [expIntervalIntegral_eq]
  simp

/-- At integer frequencies `m : ℤ`, `expIntervalIntegral m` equals `1` if `m = 0` and `0`
otherwise. -/
theorem expIntervalIntegral_int (m : ℤ) :
    expIntervalIntegral m = if m = 0 then 1 else 0 := by
  by_cases hm : m = 0
  · subst hm
    simp
  · have hmR : (m : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hm
    rw [expIntervalIntegral_eq, ite_eq_right hmR, ite_eq_right hm]
    have hexp : Complex.exp (2 * Real.pi * Complex.I * (m : ℂ)) = 1 := by
      have hcomm :
          2 * Real.pi * Complex.I * (m : ℂ) = (m : ℂ) * (2 * Real.pi * Complex.I) := by
        ring
      rw [hcomm, Complex.exp_int_mul_two_pi_mul_I]
    simp [hexp]

/-- Expresses `expIntervalIntegral θ` via `Complex.exp (πiθ) * sinc(πθ)` across all `θ : ℝ`. -/
theorem expIntervalIntegral_eq_exp_mul_sinc (θ : ℝ) :
    expIntervalIntegral θ =
      Complex.exp (Real.pi * Complex.I * θ) * (Real.sinc (Real.pi * θ) : ℂ) := by
  by_cases hθ : θ = 0
  · subst hθ
    simp
  · rw [expIntervalIntegral_eq, ite_eq_right hθ]
    have hpiθ : Real.pi * θ ≠ 0 := mul_ne_zero Real.pi_ne_zero hθ
    rw [Real.sinc_of_ne_zero hpiθ]
    set z : ℂ := Real.pi * Complex.I * θ
    have h2z : 2 * Real.pi * Complex.I * θ = z + z := by
      dsimp [z]
      ring
    have hexp_sub :
        Complex.exp z - Complex.exp (-z) = 2 * Complex.I * Real.sin (Real.pi * θ) := by
      have hz' : z = ((Real.pi * θ : ℝ) : ℂ) * Complex.I := by
        dsimp [z]
        push_cast
        ring
      have hnegz' : -(((Real.pi * θ : ℝ) : ℂ) * Complex.I) =
          ((-(Real.pi * θ) : ℝ) : ℂ) * Complex.I := by
        push_cast
        ring
      calc
        Complex.exp z - Complex.exp (-z)
          = Complex.exp (((Real.pi * θ : ℝ) : ℂ) * Complex.I) -
              Complex.exp (((-(Real.pi * θ) : ℝ) : ℂ) * Complex.I) := by
            rw [hz', hnegz']
        _ = 2 * Complex.I * Real.sin (Real.pi * θ) := by
            rw [Complex.exp_mul_I, Complex.exp_mul_I]
            simp only [Complex.ofReal_neg, Complex.cos_neg, Complex.sin_neg, Complex.ofReal_sin]
            ring
    have hnum :
        Complex.exp (2 * Real.pi * Complex.I * θ) - 1 =
          Complex.exp z * (2 * Complex.I * Real.sin (Real.pi * θ)) := by
      have hexp_inv : Complex.exp z * Complex.exp (-z) = 1 := by
        rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
      rw [h2z, Complex.exp_add, ← hexp_sub, mul_sub, hexp_inv]
    rw [hnum]
    have hden : 2 * Real.pi * Complex.I * θ = (2 * Complex.I) * ((Real.pi * θ : ℝ) : ℂ) := by
      push_cast
      ring
    rw [hden]
    simp only [Complex.ofReal_div, Complex.ofReal_mul]
    have h2I : (2 * Complex.I : ℂ) ≠ 0 := by simp
    have hpiθC : (Real.pi : ℂ) * (θ : ℂ) ≠ 0 := by
      exact_mod_cast hpiθ
    field_simp [h2I, hpiθC]

/-- Uniform continuous-extension product identity for `J(θ) * J(N - θ)` valid for all
`N : ℤ` and `θ : ℝ`. -/
theorem expIntervalIntegral_mul_sub (N : ℤ) (θ : ℝ) :
    expIntervalIntegral θ * expIntervalIntegral (N - θ) =
      (-1 : ℂ) ^ N * ((Real.sinc (Real.pi * θ) * Real.sinc (Real.pi * (N - θ)) : ℝ) : ℂ) := by
  rw [expIntervalIntegral_eq_exp_mul_sinc θ, expIntervalIntegral_eq_exp_mul_sinc (N - θ)]
  have hexp :
      Complex.exp (Real.pi * Complex.I * θ) *
          Complex.exp (Real.pi * Complex.I * (((N : ℝ) - θ : ℝ) : ℂ)) =
        (-1 : ℂ) ^ N := by
    rw [← Complex.exp_add]
    have harg :
        Real.pi * Complex.I * θ + Real.pi * Complex.I * (((N : ℝ) - θ : ℝ) : ℂ) =
          (N : ℂ) * (Real.pi * Complex.I) := by
      push_cast
      ring
    rw [harg, Complex.exp_int_mul, Complex.exp_pi_mul_I]
  have hreord :
      (Complex.exp (Real.pi * Complex.I * θ) * (Real.sinc (Real.pi * θ) : ℂ)) *
          (Complex.exp (Real.pi * Complex.I * (((N : ℝ) - θ : ℝ) : ℂ)) *
            (Real.sinc (Real.pi * (N - θ)) : ℂ)) =
        (Complex.exp (Real.pi * Complex.I * θ) *
            Complex.exp (Real.pi * Complex.I * (((N : ℝ) - θ : ℝ) : ℂ))) *
          ((Real.sinc (Real.pi * θ) * Real.sinc (Real.pi * (N - θ)) : ℝ) : ℂ) := by
    simp only [Complex.ofReal_mul]
    ring
  rw [hreord, hexp]

/-- Explicit quotient form of the product identity for `J(θ) * J(N - θ)` when `θ ≠ 0` and
`θ ≠ N`. -/
theorem expIntervalIntegral_mul_sub_of_ne (N : ℤ) {θ : ℝ} (hθ0 : θ ≠ 0) (hθN : θ ≠ N) :
    expIntervalIntegral θ * expIntervalIntegral (N - θ) =
      -((Real.sin (Real.pi * θ) ^ 2 / (Real.pi ^ 2 * θ * (N - θ)) : ℝ) : ℂ) := by
  have hreal :
      (-1 : ℝ) ^ N * (Real.sinc (Real.pi * θ) * Real.sinc (Real.pi * (N - θ))) =
        -(Real.sin (Real.pi * θ) ^ 2 / (Real.pi ^ 2 * θ * (N - θ))) := by
    have h1 : Real.pi * θ ≠ 0 := mul_ne_zero Real.pi_ne_zero hθ0
    have hNθ : (N : ℝ) - θ ≠ 0 := sub_ne_zero.mpr hθN.symm
    have h2 : Real.pi * ((N : ℝ) - θ) ≠ 0 := mul_ne_zero Real.pi_ne_zero hNθ
    rw [Real.sinc_of_ne_zero h1, Real.sinc_of_ne_zero h2]
    have hsin :
        Real.sin (Real.pi * ((N : ℝ) - θ)) = -((-1 : ℝ) ^ N * Real.sin (Real.pi * θ)) := by
      have harg : Real.pi * ((N : ℝ) - θ) = -(Real.pi * θ) + (N : ℤ) * Real.pi := by ring
      rw [harg, Real.sin_add_int_mul_pi, Real.sin_neg]
      ring
    have hpow : ((-1 : ℝ) ^ N) ^ 2 = 1 := by
      rw [sq, ← mul_zpow]
      simp
    rw [hsin]
    field_simp
    rw [hpow]
    ring
  rw [expIntervalIntegral_mul_sub N θ]
  have hc := congrArg ((↑) : ℝ → ℂ) hreal
  simpa only [Complex.ofReal_mul, Complex.ofReal_zpow, Complex.ofReal_neg,
    Complex.ofReal_one] using hc

private lemma expIntervalIntegral_mul_re_of_add_eq_int (N : ℤ) {α β : ℝ}
    (hsum : α + β = N) (hα : α ≠ 0) (hβ : β ≠ 0) :
    (expIntervalIntegral α * expIntervalIntegral β).re =
      -(Real.sin (Real.pi * α) ^ 2 / (Real.pi ^ 2 * α * β)) := by
  have hβeq : β = (N : ℝ) - α := by linarith
  have hαN : α ≠ N := by
    intro heq
    rw [heq, sub_self] at hβeq
    exact hβ hβeq
  rw [hβeq, expIntervalIntegral_mul_sub_of_ne N hα hαN]
  simp only [Complex.neg_re, Complex.ofReal_re]

/-! ### Fourier modes and affine blends -/

/-- The `D`-frequency cosine Fourier mode `x ↦ cos(2πDx)`. -/
noncomputable def fourierModeU (D : ℕ) (x : ℝ) : ℝ :=
  Real.cos (2 * Real.pi * D * x)

/-- The `(D + 1)`-frequency cosine Fourier mode `x ↦ cos(2π(D + 1)x)`. -/
noncomputable def fourierModeV (D : ℕ) (x : ℝ) : ℝ :=
  Real.cos (2 * Real.pi * (D + 1) * x)

/-- The affine blend `(1 - s / D) x + (s / D) y` on `[0, 1]^2`. -/
noncomputable def affineBlend (D s : ℕ) (x y : ℝ) : ℝ :=
  (1 - (s : ℝ) / D) * x + ((s : ℝ) / D) * y

lemma fourierModeU_def (D : ℕ) (x : ℝ) :
    fourierModeU D x = Real.cos (2 * Real.pi * D * x) := by
  rfl

lemma fourierModeV_def (D : ℕ) (x : ℝ) :
    fourierModeV D x = Real.cos (2 * Real.pi * (D + 1) * x) := by
  rfl

lemma affineBlend_def (D s : ℕ) (x y : ℝ) :
    affineBlend D s x y = (1 - (s : ℝ) / D) * x + ((s : ℝ) / D) * y := by
  rfl

/-- The Fourier mode `fourierModeU D` is `C^n`-smooth for every `n`. -/
@[fun_prop]
theorem contDiff_fourierModeU (D : ℕ) {n : WithTop ℕ∞} : ContDiff ℝ n (fourierModeU D) := by
  change ContDiff ℝ n fun x ↦ Real.cos (2 * Real.pi * D * x)
  fun_prop

/-- The Fourier mode `fourierModeV D` is `C^n`-smooth for every `n`. -/
@[fun_prop]
theorem contDiff_fourierModeV (D : ℕ) {n : WithTop ℕ∞} : ContDiff ℝ n (fourierModeV D) := by
  change ContDiff ℝ n fun x ↦ Real.cos (2 * Real.pi * (D + 1) * x)
  fun_prop

/-- Pointwise unit bound `|fourierModeU D x| ≤ 1`. -/
theorem abs_fourierModeU_le_one (D : ℕ) (x : ℝ) : |fourierModeU D x| ≤ 1 :=
  Real.abs_cos_le_one _

/-- Pointwise unit bound `|fourierModeV D x| ≤ 1`. -/
theorem abs_fourierModeV_le_one (D : ℕ) (x : ℝ) : |fourierModeV D x| ≤ 1 :=
  Real.abs_cos_le_one _

private lemma integral_cos_two_pi_linear_inner (α β x : ℝ) :
    ∫ y in (0 : ℝ)..1, Real.cos (2 * Real.pi * (β * x + α * y)) =
      (Complex.exp (2 * Real.pi * Complex.I * β * x) * expIntervalIntegral α).re := by
  have hre :
      ∀ y : ℝ,
        Real.cos (2 * Real.pi * (β * x + α * y)) =
          (Complex.exp (2 * Real.pi * Complex.I * β * x) *
            Complex.exp (2 * Real.pi * Complex.I * α * y)).re := by
    intro y
    rw [← Complex.exp_add]
    have harg :
        2 * Real.pi * Complex.I * β * (x : ℂ) + 2 * Real.pi * Complex.I * α * (y : ℂ) =
          ((2 * Real.pi * (β * x + α * y) : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    rw [harg, Complex.exp_ofReal_mul_I_re]
  simp_rw [hre]
  have hint :
      IntervalIntegrable
        (fun y : ℝ ↦
          Complex.exp (2 * Real.pi * Complex.I * β * x) *
            Complex.exp (2 * Real.pi * Complex.I * α * y))
        MeasureTheory.volume 0 1 :=
    Continuous.intervalIntegrable (by fun_prop) 0 1
  simp_rw [← RCLike.re_eq_complex_re]
  rw [intervalIntegral.intervalIntegral_re hint, intervalIntegral.integral_const_mul,
    expIntervalIntegral_def, RCLike.re_eq_complex_re]

private lemma integral_cos_two_pi_linear_outer (α β : ℝ) :
    ∫ x in (0 : ℝ)..1,
        (Complex.exp (2 * Real.pi * Complex.I * β * x) * expIntervalIntegral α).re =
      (expIntervalIntegral α * expIntervalIntegral β).re := by
  have hint :
      IntervalIntegrable
        (fun x : ℝ ↦ Complex.exp (2 * Real.pi * Complex.I * β * x) * expIntervalIntegral α)
        MeasureTheory.volume 0 1 :=
    Continuous.intervalIntegrable (by fun_prop) 0 1
  simp_rw [← RCLike.re_eq_complex_re]
  rw [intervalIntegral.intervalIntegral_re hint, intervalIntegral.integral_mul_const,
    ← expIntervalIntegral_def β, mul_comm, RCLike.re_eq_complex_re]

/-- Evaluates the 2D unit-square integral of `cos(2π(βx + αy))` as `Re(J(α) J(β))`. -/
theorem integral_cos_two_pi_linear (α β : ℝ) :
    ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, Real.cos (2 * Real.pi * (β * x + α * y)) =
      (expIntervalIntegral α * expIntervalIntegral β).re := by
  simp_rw [integral_cos_two_pi_linear_inner]
  exact integral_cos_two_pi_linear_outer α β

private lemma integral_cos_two_pi_linear_mul (a₁ b₁ a₂ b₂ : ℝ) :
    ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1,
        Real.cos (2 * Real.pi * (b₁ * x + a₁ * y)) *
          Real.cos (2 * Real.pi * (b₂ * x + a₂ * y)) =
      ((expIntervalIntegral (a₁ - a₂) * expIntervalIntegral (b₁ - b₂)).re +
        (expIntervalIntegral (a₁ + a₂) * expIntervalIntegral (b₁ + b₂)).re) / 2 := by
  have hprod :
      ∀ x y : ℝ,
        Real.cos (2 * Real.pi * (b₁ * x + a₁ * y)) *
            Real.cos (2 * Real.pi * (b₂ * x + a₂ * y)) =
          (Real.cos (2 * Real.pi * ((b₁ - b₂) * x + (a₁ - a₂) * y)) +
            Real.cos (2 * Real.pi * ((b₁ + b₂) * x + (a₁ + a₂) * y))) / 2 := by
    intro x y
    have hcos :=
      Real.two_mul_cos_mul_cos
        (2 * Real.pi * (b₁ * x + a₁ * y)) (2 * Real.pi * (b₂ * x + a₂ * y))
    have hdiff :
        2 * Real.pi * (b₁ * x + a₁ * y) - 2 * Real.pi * (b₂ * x + a₂ * y) =
          2 * Real.pi * ((b₁ - b₂) * x + (a₁ - a₂) * y) := by
      ring
    have hsum :
        2 * Real.pi * (b₁ * x + a₁ * y) + 2 * Real.pi * (b₂ * x + a₂ * y) =
          2 * Real.pi * ((b₁ + b₂) * x + (a₁ + a₂) * y) := by
      ring
    rw [hdiff, hsum] at hcos
    linarith
  have hinner :
      ∀ x : ℝ,
        ∫ y in (0 : ℝ)..1,
            Real.cos (2 * Real.pi * (b₁ * x + a₁ * y)) *
              Real.cos (2 * Real.pi * (b₂ * x + a₂ * y)) =
          ((Complex.exp (2 * Real.pi * Complex.I * (b₁ - b₂ : ℝ) * x) *
                expIntervalIntegral (a₁ - a₂)).re +
              (Complex.exp (2 * Real.pi * Complex.I * (b₁ + b₂ : ℝ) * x) *
                expIntervalIntegral (a₁ + a₂)).re) / 2 := by
    intro x
    simp_rw [hprod x]
    have h1 :
        IntervalIntegrable
          (fun y : ℝ ↦ Real.cos (2 * Real.pi * ((b₁ - b₂) * x + (a₁ - a₂) * y)))
          MeasureTheory.volume 0 1 :=
      Continuous.intervalIntegrable (by fun_prop) 0 1
    have h2 :
        IntervalIntegrable
          (fun y : ℝ ↦ Real.cos (2 * Real.pi * ((b₁ + b₂) * x + (a₁ + a₂) * y)))
          MeasureTheory.volume 0 1 :=
      Continuous.intervalIntegrable (by fun_prop) 0 1
    rw [intervalIntegral.integral_div, intervalIntegral.integral_add h1 h2,
      integral_cos_two_pi_linear_inner, integral_cos_two_pi_linear_inner]
  simp_rw [hinner]
  have hx1 :
      IntervalIntegrable
        (fun x : ℝ ↦
          (Complex.exp (2 * Real.pi * Complex.I * (b₁ - b₂ : ℝ) * x) *
            expIntervalIntegral (a₁ - a₂)).re)
        MeasureTheory.volume 0 1 :=
    Continuous.intervalIntegrable (by fun_prop) 0 1
  have hx2 :
      IntervalIntegrable
        (fun x : ℝ ↦
          (Complex.exp (2 * Real.pi * Complex.I * (b₁ + b₂ : ℝ) * x) *
            expIntervalIntegral (a₁ + a₂)).re)
        MeasureTheory.volume 0 1 :=
    Continuous.intervalIntegrable (by fun_prop) 0 1
  rw [intervalIntegral.integral_div, intervalIntegral.integral_add hx1 hx2,
    integral_cos_two_pi_linear_outer, integral_cos_two_pi_linear_outer]

private lemma fourierModeU_affineBlend_eq {D s : ℕ} (hD : 0 < D) (x y : ℝ) :
    fourierModeU D (affineBlend D s x y) =
      Real.cos (2 * Real.pi * (((D : ℝ) - s) * x + (s : ℝ) * y)) := by
  have hDne : (D : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hD.ne'
  rw [fourierModeU_def, affineBlend_def]
  congr 1
  field_simp [hDne]

private lemma fourierModeV_affineBlend_eq {D s : ℕ} (hD : 0 < D) (x y : ℝ) :
    fourierModeV D (affineBlend D s x y) =
      Real.cos (2 * Real.pi *
        (((D : ℝ) + 1 - s - (s : ℝ) / D) * x + ((s : ℝ) + (s : ℝ) / D) * y)) := by
  have hDne : (D : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hD.ne'
  rw [fourierModeV_def, affineBlend_def]
  congr 1
  field_simp [hDne]
  ring

/-- Orthogonality of distinct affine blends of the `D`-frequency mode `fourierModeU D` on the
unit square when `0 < D` and `s < t` (in particular for `s < t ≤ D`). -/
theorem integral_fourierModeU_affineBlend_mul_eq_zero {D s t : ℕ}
    (hD : 0 < D) (hst : s < t) :
    ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1,
      fourierModeU D (affineBlend D s x y) * fourierModeU D (affineBlend D t x y) = 0 := by
  simp_rw [fourierModeU_affineBlend_eq hD]
  rw [integral_cos_two_pi_linear_mul]
  have hsub : (s : ℝ) - (t : ℝ) = (((s : ℤ) - t : ℤ) : ℝ) := by
    push_cast
    ring
  have hsub_ne : (s : ℤ) - t ≠ 0 := by omega
  have hadd : (s : ℝ) + (t : ℝ) = (((s + t : ℕ) : ℤ) : ℝ) := by
    push_cast
    ring
  have hadd_ne : ((s + t : ℕ) : ℤ) ≠ 0 := by omega
  rw [hsub, expIntervalIntegral_int, ite_eq_right hsub_ne, hadd, expIntervalIntegral_int,
    ite_eq_right hadd_ne]
  simp

/-! ### Mixed correlations `U_{s,t}` and `V_{s,t}` -/

/-- The mixed correlation integral `U_{s,t}` of `fourierModeU D (L_s)` and `fourierModeV D (L_t)`
over the unit square. -/
noncomputable def corrU (D s t : ℕ) : ℝ :=
  ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1,
    fourierModeU D (affineBlend D s x y) * fourierModeV D (affineBlend D t x y)

/-- The mixed correlation integral `V_{s,t}` of `fourierModeV D (L_s)` and `fourierModeU D (L_t)`
over the unit square. -/
noncomputable def corrV (D s t : ℕ) : ℝ :=
  ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1,
    fourierModeV D (affineBlend D s x y) * fourierModeU D (affineBlend D t x y)

lemma corrU_def (D s t : ℕ) :
    corrU D s t =
      ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1,
        fourierModeU D (affineBlend D s x y) * fourierModeV D (affineBlend D t x y) := by
  rfl

lemma corrV_def (D s t : ℕ) :
    corrV D s t =
      ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1,
        fourierModeV D (affineBlend D s x y) * fourierModeU D (affineBlend D t x y) := by
  rfl

private lemma sin_sq_pi_add_int (x : ℝ) (n : ℤ) :
    Real.sin (Real.pi * (x + n)) ^ 2 = Real.sin (Real.pi * x) ^ 2 := by
  have harg : Real.pi * (x + (n : ℝ)) = Real.pi * x + n * Real.pi := by ring
  rw [harg, Real.sin_add_int_mul_pi, mul_pow]
  have hsq : ((-1 : ℝ) ^ n) ^ 2 = 1 := by
    rw [sq, ← mul_zpow]
    simp
  rw [hsq, one_mul]

private lemma one_div_sub_one_div_pos {a₁ b₁ a₂ b₂ : ℝ}
    (ha₁ : 0 < a₁) (hb₁ : 0 < b₁) (hlt : a₁ * b₁ < a₂ * b₂) :
    0 < 1 / (a₁ * b₁) - 1 / (a₂ * b₂) :=
  sub_pos.mpr (one_div_lt_one_div_of_lt (mul_pos ha₁ hb₁) hlt)

/-- Closed-form identity for `corrU D s t` when `0 < D` and `s < t ≤ D`. -/
theorem corrU_eq {D s t : ℕ} (hD : 0 < D) (hst : s < t) (ht : t ≤ D) :
    corrU D s t =
      (Real.sin (Real.pi * t / D) ^ 2 / (2 * Real.pi ^ 2)) *
        (1 / (((t : ℝ) - s + t / D) * ((t : ℝ) - s - 1 + t / D)) -
          1 / (((s : ℝ) + t + t / D) * (2 * D - s - t + 1 - t / D))) := by
  rw [corrU_def]
  simp_rw [fourierModeU_affineBlend_eq hD, fourierModeV_affineBlend_eq hD]
  rw [integral_cos_two_pi_linear_mul]
  have hDpos : (0 : ℝ) < D := Nat.cast_pos.mpr hD
  have htpos : (0 : ℝ) < t := Nat.cast_pos.mpr (lt_of_le_of_lt (Nat.zero_le s) hst)
  have htD_pos : (0 : ℝ) < (t : ℝ) / D := div_pos htpos hDpos
  have htD_le : (t : ℝ) / D ≤ 1 := (div_le_one hDpos).mpr (by exact_mod_cast ht)
  have hts : (1 : ℝ) ≤ (t : ℝ) - s := by
    have : (s : ℝ) + 1 ≤ t := by exact_mod_cast hst
    linarith
  have hsD : (s : ℝ) + 1 ≤ D := by exact_mod_cast lt_of_lt_of_le hst ht
  set αMinus : ℝ := (s : ℝ) - ((t : ℝ) + (t : ℝ) / D)
  set βMinus : ℝ := (D : ℝ) - s - ((D : ℝ) + 1 - t - (t : ℝ) / D)
  set αPlus : ℝ := (s : ℝ) + ((t : ℝ) + (t : ℝ) / D)
  set βPlus : ℝ := (D : ℝ) - s + ((D : ℝ) + 1 - t - (t : ℝ) / D)
  have hβMinus_eq : βMinus = (t : ℝ) - s - 1 + t / D := by
    dsimp [βMinus]
    ring
  have hαPlus_eq : αPlus = (s : ℝ) + t + t / D := by
    dsimp [αPlus]
    ring
  have hβPlus_eq : βPlus = 2 * D - s - t + 1 - t / D := by
    dsimp [βPlus]
    ring
  have hαMinus_ne : αMinus ≠ 0 := by
    dsimp [αMinus]
    linarith
  have hβMinus_ne : βMinus ≠ 0 := by
    rw [hβMinus_eq]
    linarith
  have hαPlus_ne : αPlus ≠ 0 := by
    have hs0 : (0 : ℝ) ≤ s := Nat.cast_nonneg s
    dsimp [αPlus]
    linarith
  have hβPlus_ne : βPlus ≠ 0 := by
    have ht_le : (t : ℝ) ≤ D := by exact_mod_cast ht
    rw [hβPlus_eq]
    linarith
  have hsumMinus : αMinus + βMinus = ((-1 : ℤ) : ℝ) := by
    dsimp [αMinus, βMinus]
    push_cast
    ring
  have hsumPlus : αPlus + βPlus = ((2 * (D : ℤ) + 1 : ℤ) : ℝ) := by
    dsimp [αPlus, βPlus]
    push_cast
    ring
  rw [expIntervalIntegral_mul_re_of_add_eq_int (-1) hsumMinus hαMinus_ne hβMinus_ne,
    expIntervalIntegral_mul_re_of_add_eq_int (2 * (D : ℤ) + 1) hsumPlus hαPlus_ne hβPlus_ne]
  have hsinMinus : Real.sin (Real.pi * αMinus) ^ 2 = Real.sin (Real.pi * t / D) ^ 2 := by
    have hshift : αMinus = -((t : ℝ) / D) + (((s : ℤ) - t : ℤ) : ℝ) := by
      dsimp [αMinus]
      push_cast
      ring
    rw [hshift, sin_sq_pi_add_int, mul_neg, Real.sin_neg, neg_sq, mul_div_assoc]
  have hsinPlus : Real.sin (Real.pi * αPlus) ^ 2 = Real.sin (Real.pi * t / D) ^ 2 := by
    have hshift : αPlus = (t : ℝ) / D + (((s + t : ℕ) : ℤ) : ℝ) := by
      dsimp [αPlus]
      push_cast
      ring
    rw [hshift, sin_sq_pi_add_int, mul_div_assoc]
  rw [hsinMinus, hsinPlus, hβMinus_eq, hαPlus_eq, hβPlus_eq]
  have hnegα : αMinus = -((t : ℝ) - s + t / D) := by
    dsimp [αMinus]
    ring
  rw [hnegα]
  simp only [div_eq_mul_inv, mul_inv, inv_neg]
  ring

/-- Vanishing of `corrU D s D` for `0 < D` and `s < D`. -/
theorem corrU_right {D s : ℕ} (hD : 0 < D) (hs : s < D) : corrU D s D = 0 := by
  rw [corrU_eq hD hs (le_refl D)]
  have hDne : (D : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hD.ne'
  rw [mul_div_cancel_right₀ Real.pi hDne, Real.sin_pi]
  ring

/-- Strict positivity of `corrU D s t` when `0 < D` and `s < t < D`. -/
theorem corrU_pos {D s t : ℕ} (hD : 0 < D) (hst : s < t) (ht : t < D) :
    0 < corrU D s t := by
  rw [corrU_eq hD hst ht.le]
  have hDpos : (0 : ℝ) < D := Nat.cast_pos.mpr hD
  have htpos : (0 : ℝ) < t := Nat.cast_pos.mpr (lt_of_le_of_lt (Nat.zero_le s) hst)
  have hsin_pos : 0 < Real.sin (Real.pi * t / D) := by
    refine Real.sin_pos_of_pos_of_lt_pi ?_ ?_
    · positivity
    · rw [mul_div_assoc, mul_lt_iff_lt_one_right Real.pi_pos, div_lt_one hDpos]
      exact_mod_cast ht
  have hpref : 0 < Real.sin (Real.pi * t / D) ^ 2 / (2 * Real.pi ^ 2) := by
    positivity
  have hts : (1 : ℝ) ≤ (t : ℝ) - s := by
    have : (s : ℝ) + 1 ≤ t := by exact_mod_cast hst
    linarith
  have htD_pos : (0 : ℝ) < (t : ℝ) / D := div_pos htpos hDpos
  have htD_lt : (t : ℝ) / D < 1 := (div_lt_one hDpos).mpr (by exact_mod_cast ht)
  have ht_le : (t : ℝ) + 1 ≤ D := by exact_mod_cast ht
  have hs0 : (0 : ℝ) ≤ s := Nat.cast_nonneg s
  set P₁ : ℝ := (t : ℝ) - s + t / D
  set Q₁ : ℝ := (t : ℝ) - s - 1 + t / D
  set P₂ : ℝ := (s : ℝ) + t + t / D
  set Q₂ : ℝ := 2 * D - s - t + 1 - t / D
  have hP₁ : 0 < P₁ := by dsimp [P₁]; linarith
  have hQ₁ : 0 < Q₁ := by dsimp [Q₁]; linarith
  have hP_le : P₁ ≤ P₂ := by dsimp [P₁, P₂]; linarith
  have hQ_lt : Q₁ < Q₂ := by dsimp [Q₁, Q₂]; linarith
  have hmul_lt : P₁ * Q₁ < P₂ * Q₂ :=
    mul_lt_mul_of_le_of_lt_of_pos_of_nonneg hP_le hQ_lt hP₁ (lt_trans hQ₁ hQ_lt).le
  exact mul_pos hpref (one_div_sub_one_div_pos hP₁ hQ₁ hmul_lt)

/-- Nonnegativity of `corrU D s t` for all `0 < D` and `s < t ≤ D`. -/
theorem corrU_nonneg {D s t : ℕ} (hD : 0 < D) (hst : s < t) (ht : t ≤ D) :
    0 ≤ corrU D s t := by
  rcases lt_or_eq_of_le ht with ht_lt | rfl
  · exact (corrU_pos hD hst ht_lt).le
  · exact (corrU_right hD hst).ge

/-- Closed-form identity for `corrV D s t` when `0 < D` and `s < t ≤ D`. -/
theorem corrV_eq {D s t : ℕ} (hD : 0 < D) (hst : s < t) (ht : t ≤ D) :
    corrV D s t =
      (Real.sin (Real.pi * s / D) ^ 2 / (2 * Real.pi ^ 2)) *
        (1 / (((t : ℝ) - s - s / D) * ((t : ℝ) - s + 1 - s / D)) -
          1 / (((s : ℝ) + t + s / D) * (2 * D - s - t + 1 - s / D))) := by
  rw [corrV_def]
  simp_rw [fourierModeV_affineBlend_eq hD, fourierModeU_affineBlend_eq hD]
  rw [integral_cos_two_pi_linear_mul]
  have hDpos : (0 : ℝ) < D := Nat.cast_pos.mpr hD
  have hs0 : (0 : ℝ) ≤ s := Nat.cast_nonneg s
  have htpos : (0 : ℝ) < t := Nat.cast_pos.mpr (lt_of_le_of_lt (Nat.zero_le s) hst)
  have hsD_nonneg : (0 : ℝ) ≤ (s : ℝ) / D := div_nonneg hs0 hDpos.le
  have hsD_lt : (s : ℝ) / D < 1 :=
    (div_lt_one hDpos).mpr (by exact_mod_cast lt_of_lt_of_le hst ht)
  have hts : (1 : ℝ) ≤ (t : ℝ) - s := by
    have : (s : ℝ) + 1 ≤ t := by exact_mod_cast hst
    linarith
  have ht_le : (t : ℝ) ≤ D := by exact_mod_cast ht
  set αMinus : ℝ := (s : ℝ) + (s : ℝ) / D - t
  set βMinus : ℝ := (D : ℝ) + 1 - s - (s : ℝ) / D - ((D : ℝ) - t)
  set αPlus : ℝ := (s : ℝ) + (s : ℝ) / D + t
  set βPlus : ℝ := (D : ℝ) + 1 - s - (s : ℝ) / D + ((D : ℝ) - t)
  have hβMinus_eq : βMinus = (t : ℝ) - s + 1 - s / D := by
    dsimp [βMinus]
    ring
  have hαPlus_eq : αPlus = (s : ℝ) + t + s / D := by
    dsimp [αPlus]
    ring
  have hβPlus_eq : βPlus = 2 * D - s - t + 1 - s / D := by
    dsimp [βPlus]
    ring
  have hαMinus_ne : αMinus ≠ 0 := by
    dsimp [αMinus]
    linarith
  have hβMinus_ne : βMinus ≠ 0 := by
    rw [hβMinus_eq]
    linarith
  have hαPlus_ne : αPlus ≠ 0 := by
    dsimp [αPlus]
    linarith
  have hβPlus_ne : βPlus ≠ 0 := by
    rw [hβPlus_eq]
    linarith
  have hsumMinus : αMinus + βMinus = ((1 : ℤ) : ℝ) := by
    dsimp [αMinus, βMinus]
    push_cast
    ring
  have hsumPlus : αPlus + βPlus = ((2 * (D : ℤ) + 1 : ℤ) : ℝ) := by
    dsimp [αPlus, βPlus]
    push_cast
    ring
  rw [expIntervalIntegral_mul_re_of_add_eq_int 1 hsumMinus hαMinus_ne hβMinus_ne,
    expIntervalIntegral_mul_re_of_add_eq_int (2 * (D : ℤ) + 1) hsumPlus hαPlus_ne hβPlus_ne]
  have hsinMinus : Real.sin (Real.pi * αMinus) ^ 2 = Real.sin (Real.pi * s / D) ^ 2 := by
    have hshift : αMinus = (s : ℝ) / D + (((s : ℤ) - t : ℤ) : ℝ) := by
      dsimp [αMinus]
      push_cast
      ring
    rw [hshift, sin_sq_pi_add_int, mul_div_assoc]
  have hsinPlus : Real.sin (Real.pi * αPlus) ^ 2 = Real.sin (Real.pi * s / D) ^ 2 := by
    have hshift : αPlus = (s : ℝ) / D + (((s + t : ℕ) : ℤ) : ℝ) := by
      dsimp [αPlus]
      push_cast
      ring
    rw [hshift, sin_sq_pi_add_int, mul_div_assoc]
  rw [hsinMinus, hsinPlus, hβMinus_eq, hαPlus_eq, hβPlus_eq]
  have hnegα : αMinus = -((t : ℝ) - s - s / D) := by
    dsimp [αMinus]
    ring
  rw [hnegα]
  simp only [div_eq_mul_inv, mul_inv, inv_neg]
  ring

/-- Vanishing of `corrV D 0 t` for `0 < D` and `0 < t ≤ D`. -/
theorem corrV_zero {D t : ℕ} (hD : 0 < D) (ht : 0 < t) (htD : t ≤ D) :
    corrV D 0 t = 0 := by
  rw [corrV_eq hD ht htD]
  simp

/-- Strict positivity of `corrV D s t` when `0 < D` and `0 < s < t ≤ D`. -/
theorem corrV_pos {D s t : ℕ} (hD : 0 < D) (hs : 0 < s) (hst : s < t) (ht : t ≤ D) :
    0 < corrV D s t := by
  rw [corrV_eq hD hst ht]
  have hDpos : (0 : ℝ) < D := Nat.cast_pos.mpr hD
  have hspos : (0 : ℝ) < s := Nat.cast_pos.mpr hs
  have hsD_pos : (0 : ℝ) < (s : ℝ) / D := div_pos hspos hDpos
  have hsD_lt : (s : ℝ) / D < 1 :=
    (div_lt_one hDpos).mpr (by exact_mod_cast lt_of_lt_of_le hst ht)
  have hsin_pos : 0 < Real.sin (Real.pi * s / D) := by
    refine Real.sin_pos_of_pos_of_lt_pi ?_ ?_
    · positivity
    · rw [mul_div_assoc, mul_lt_iff_lt_one_right Real.pi_pos]
      exact hsD_lt
  have hpref : 0 < Real.sin (Real.pi * s / D) ^ 2 / (2 * Real.pi ^ 2) := by
    positivity
  have hts : (1 : ℝ) ≤ (t : ℝ) - s := by
    have : (s : ℝ) + 1 ≤ t := by exact_mod_cast hst
    linarith
  have ht_le : (t : ℝ) ≤ D := by exact_mod_cast ht
  set P₁ : ℝ := (t : ℝ) - s - s / D
  set Q₁ : ℝ := (t : ℝ) - s + 1 - s / D
  set P₂ : ℝ := (s : ℝ) + t + s / D
  set Q₂ : ℝ := 2 * D - s - t + 1 - s / D
  have hP₁ : 0 < P₁ := by dsimp [P₁]; linarith
  have hQ₁ : 0 < Q₁ := by dsimp [Q₁]; linarith
  have hP_lt : P₁ < P₂ := by dsimp [P₁, P₂]; linarith
  have hQ_le : Q₁ ≤ Q₂ := by dsimp [Q₁, Q₂]; linarith
  have hmul_lt : P₁ * Q₁ < P₂ * Q₂ :=
    mul_lt_mul_of_lt_of_le_of_nonneg_of_pos hP_lt hQ_le hP₁.le (lt_of_lt_of_le hQ₁ hQ_le)
  exact mul_pos hpref (one_div_sub_one_div_pos hP₁ hQ₁ hmul_lt)

/-- Nonnegativity of `corrV D s t` for all `0 < D` and `s < t ≤ D`. -/
theorem corrV_nonneg {D s t : ℕ} (hD : 0 < D) (hst : s < t) (ht : t ≤ D) :
    0 ≤ corrV D s t := by
  rcases Nat.eq_zero_or_pos s with rfl | hs_pos
  · exact (corrV_zero hD hst ht).ge
  · exact (corrV_pos hD hs_pos hst ht).le

end Papers.arxiv_2604_02115

end
