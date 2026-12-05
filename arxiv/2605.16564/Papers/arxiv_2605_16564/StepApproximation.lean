module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Kapil Chawla, Sanghyun Lee, and Yeonjong Shin, "A Parallel and Adaptive Mesh-Free Method for
Discontinuous Coefficient Fields in Heterogeneous Porous Media", arXiv:2605.16564 (v1),
https://arxiv.org/abs/2605.16564v1. Original paper copyright (c) 2026 Kapil Chawla, Sanghyun Lee,
and Yeonjong Shin, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
legalcode: https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
(Section 5). Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Analysis.SpecialFunctions.Sigmoid
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2605_16564.ShepardRBF

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import TauCeti.MeasureTheory.Integral.Bochner.Basic

/-!
# Step-Function Approximation by Shepard-Normalized Gaussian RBFs

This module formalizes the analytical approximation theory for discontinuous hyperplane step
functions by two-center Shepard-normalized Gaussian radial basis functions, the exact 1D
$L^1(\mathbb{R})$ error formula $(\log 2)\,\sigma^2 / (c + b)$, arbitrary-$L^1$-accuracy existence
across unit-normal hyperplanes in $\mathbb{R}^d$, a concrete two-dimensional oblique-interface
instantiation, and the one-dimensional baseline step-permeability benchmark on $[0, 0.03125]$ from
Sections 3.5 and 4 of Kapil Chawla, Sanghyun Lee, and Yeonjong Shin, *A Parallel and Adaptive
Mesh-Free Method for Discontinuous Coefficient Fields in Heterogeneous Porous Media*
(`arXiv:2605.16564v1`).

## Main declarations

* **Half-maximum Heaviside and hyperplane step functions**:
  `heavisideHalfMax`, `heavisideHalfMax_neg`, `measurable_heavisideHalfMax`,
  `hyperplaneHeaviside`, `hyperplaneHeaviside_normalLine`.
* **Two-center Shepard-normalized Gaussian RBF construction and logistic reduction**:
  `stepShepardGamma`, `stepShepardCenter`, `stepShepardCoeff`, `stepShepardSurrogate`,
  `stepLogisticProfile`, `stepLogisticProfile_eq_sigmoid`, `contDiff_stepLogisticProfile`,
  `stepShepardCenter_zero_sub_one`, `stepShepardCenter_zero_sub_one_of_norm_eq_one`,
  `norm_sq_stepShepardCenter_sub`, `norm_sq_stepShepardCenter_sub_of_norm_eq_one`,
  `stepShepardSurrogate_eq_stepLogisticProfile`, `stepShepardSurrogate_eq_half_on_hyperplane`.
* **Pointwise error, analytical $L^1(\mathbb{R})$ error formula, and existence**:
  `abs_heavisideHalfMax_sub_stepLogisticProfile_zero`,
  `abs_heavisideHalfMax_sub_stepLogisticProfile_of_ne_zero`,
  `abs_hyperplaneHeaviside_sub_stepShepardSurrogate`,
  `intervalIntegral_abs_heavisideHalfMax_sub_stepLogisticProfile`,
  `integrable_abs_heavisideHalfMax_sub_stepLogisticProfile`,
  `integral_abs_heavisideHalfMax_sub_stepLogisticProfile`,
  `integral_abs_heavisideHalfMax_sub_stepLogisticProfile_zero`,
  `integrable_normalLine_abs_hyperplaneHeaviside_sub_stepShepardSurrogate`,
  `integral_normalLine_abs_hyperplaneHeaviside_sub_stepShepardSurrogate`,
  `exists_gaussianShepard_step_L1_lt`, `obliqueUnitNormal2D`, `norm_obliqueUnitNormal2D`,
  `exists_oblique2D_gaussianShepard_step_L1_lt`.
* **Baseline one-dimensional step permeability on $[0, 0.03125]$**:
  `example1StepPerm`, `example1Center`, `example1Width`, `example1Coeff`,
  `example1_sum_gaussianShepardWeight_eq_one`,
  `example1_rbfSurrogate_gaussianShepardWeight_bounds`,
  `example1_unnormalized_rbfSurrogate_overshoot`, `example1_overshoot_vs_shepard_bounds`.

## Source correspondence

* Section 3.5: `example1StepPerm`,
  `example1Center`, `example1Width`, `example1Coeff`, `example1_sum_gaussianShepardWeight_eq_one`,
  `example1_rbfSurrogate_gaussianShepardWeight_bounds`,
  `example1_unnormalized_rbfSurrogate_overshoot`, `example1_overshoot_vs_shepard_bounds`.
* Section 4.1 (hyperplane Heaviside approximation theorem and proof):
  `heavisideHalfMax`, `hyperplaneHeaviside`, `stepShepardGamma`, `stepShepardCenter`,
  `stepShepardCoeff`, `stepShepardSurrogate`, `stepLogisticProfile`,
  `stepShepardCenter_zero_sub_one`, `norm_sq_stepShepardCenter_sub`,
  `stepShepardSurrogate_eq_stepLogisticProfile`,
  `abs_heavisideHalfMax_sub_stepLogisticProfile_of_ne_zero`,
  `abs_hyperplaneHeaviside_sub_stepShepardSurrogate`,
  `intervalIntegral_abs_heavisideHalfMax_sub_stepLogisticProfile`,
  `integral_abs_heavisideHalfMax_sub_stepLogisticProfile`, `exists_gaussianShepard_step_L1_lt`.
* Section 3.5 and Section 4.2: `integrable_abs_heavisideHalfMax_sub_stepLogisticProfile`,
  `integral_abs_heavisideHalfMax_sub_stepLogisticProfile`,
  `integral_abs_heavisideHalfMax_sub_stepLogisticProfile_zero`,
  `integrable_normalLine_abs_hyperplaneHeaviside_sub_stepShepardSurrogate`,
  `integral_normalLine_abs_hyperplaneHeaviside_sub_stepShepardSurrogate`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2605_16564

open Filter MeasureTheory Set
open scoped Topology

/-! ### 1. Half-Maximum Heaviside Function and $d$-Dimensional Hyperplane Step Function -/

/-- Univariate Heaviside step function $H : \mathbb{R} \to \mathbb{R}$ using the half-maximum
convention $H(0) = 1 / 2$, $H(y) = 0$ for $y < 0$, and $H(y) = 1$ for $y > 0$. -/
noncomputable def heavisideHalfMax (y : ℝ) : ℝ :=
  if y < 0 then 0 else if y = 0 then 1 / 2 else 1

theorem heavisideHalfMax_def (y : ℝ) :
    heavisideHalfMax y = if y < 0 then 0 else if y = 0 then 1 / 2 else 1 := by rfl

@[simp] theorem heavisideHalfMax_of_neg {y : ℝ} (hy : y < 0) : heavisideHalfMax y = 0 := by
  rw [heavisideHalfMax_def]; split_ifs; rfl

@[simp, grind =] theorem heavisideHalfMax_zero : heavisideHalfMax 0 = 1 / 2 := by
  norm_num [heavisideHalfMax_def]

@[simp] theorem heavisideHalfMax_of_pos {y : ℝ} (hy : 0 < y) : heavisideHalfMax y = 1 := by
  rw [heavisideHalfMax_def]; split_ifs <;> linarith

/-- Odd-symmetry reflection identity $H(-y) = 1 - H(y)$ for the half-maximum Heaviside step
function at every $y \in \mathbb{R}$ (including $y = 0$). -/
theorem heavisideHalfMax_neg (y : ℝ) : heavisideHalfMax (-y) = 1 - heavisideHalfMax y := by
  rcases lt_trichotomy y 0 with hy | rfl | hy
  · rw [heavisideHalfMax_of_pos (neg_pos.mpr hy), heavisideHalfMax_of_neg hy, sub_zero]
  · norm_num [heavisideHalfMax_zero]
  · rw [heavisideHalfMax_of_neg (neg_lt_zero.mpr hy), heavisideHalfMax_of_pos hy, sub_self]

/-- Pointwise nonnegativity $0 \le H(y)$ of `heavisideHalfMax`. -/
theorem heavisideHalfMax_nonneg (y : ℝ) : 0 ≤ heavisideHalfMax y := by
  rcases lt_trichotomy y 0 with hy | rfl | hy <;> [simp [hy]; norm_num; simp [hy]]

/-- Pointwise upper bound $H(y) \le 1$ of `heavisideHalfMax`. -/
theorem heavisideHalfMax_le_one (y : ℝ) : heavisideHalfMax y ≤ 1 := by
  rcases lt_trichotomy y 0 with hy | rfl | hy <;> [simp [hy]; norm_num; simp [hy]]

/-- Borel measurability of `heavisideHalfMax` on $\mathbb{R}$. -/
theorem measurable_heavisideHalfMax : Measurable heavisideHalfMax := by
  have heq : heavisideHalfMax = fun y : ℝ ↦
      if y ∈ Iio (0 : ℝ) then (0 : ℝ) else if y ∈ ({0} : Set ℝ) then 1 / 2 else 1 := by
    ext y; simp [heavisideHalfMax_def]
  rw [heq]
  exact Measurable.ite measurableSet_Iio measurable_const
    (Measurable.ite (measurableSet_singleton (0 : ℝ)) measurable_const measurable_const)

/-- The $d$-dimensional Heaviside step function
$H_d(\mathbf{x}) = H(\langle \mathbf{v}, \mathbf{x} \rangle + b)$ across the affine hyperplane
$\{\mathbf{x} \in \mathbb{R}^d \mid \langle \mathbf{v}, \mathbf{x} \rangle + b = 0\}$. -/
noncomputable def hyperplaneHeaviside {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) (b : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  heavisideHalfMax (inner ℝ v x + b)

theorem hyperplaneHeaviside_def {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) (b : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    hyperplaneHeaviside v b x = heavisideHalfMax (inner ℝ v x + b) := by rfl

/-- Evaluation of `hyperplaneHeaviside` on the negative open half-space
$\langle \mathbf{v}, \mathbf{x} \rangle + b < 0$. -/
theorem hyperplaneHeaviside_of_inner_add_neg {d : ℕ} {v x : EuclideanSpace ℝ (Fin d)} {b : ℝ}
    (h : inner ℝ v x + b < 0) : hyperplaneHeaviside v b x = 0 := by
  rw [hyperplaneHeaviside_def, heavisideHalfMax_of_neg h]

/-- Evaluation of `hyperplaneHeaviside` on the interface hyperplane
$\langle \mathbf{v}, \mathbf{x} \rangle + b = 0$. -/
theorem hyperplaneHeaviside_of_inner_add_eq_zero {d : ℕ} {v x : EuclideanSpace ℝ (Fin d)} {b : ℝ}
    (h : inner ℝ v x + b = 0) : hyperplaneHeaviside v b x = 1 / 2 := by
  rw [hyperplaneHeaviside_def, h, heavisideHalfMax_zero]

/-- Evaluation of `hyperplaneHeaviside` on the positive open half-space
$0 < \langle \mathbf{v}, \mathbf{x} \rangle + b$. -/
theorem hyperplaneHeaviside_of_inner_add_pos {d : ℕ} {v x : EuclideanSpace ℝ (Fin d)} {b : ℝ}
    (h : 0 < inner ℝ v x + b) : hyperplaneHeaviside v b x = 1 := by
  rw [hyperplaneHeaviside_def, heavisideHalfMax_of_pos h]

private lemma inner_normalLine_add {d : ℕ} {v xPerp : EuclideanSpace ℝ (Fin d)} (hv : ‖v‖ = 1)
    (hperp : inner ℝ v xPerp = 0) (b y : ℝ) :
    inner ℝ v ((y - b) • v + xPerp) + b = y := by
  rw [inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq, hv, hperp]; ring

/-- Along any affine line $y \mapsto (y - b)\mathbf{v} + \mathbf{x}_\perp$ normal to the unit
vector $\mathbf{v}$ ($\|\mathbf{v}\| = 1$, $\langle \mathbf{v}, \mathbf{x}_\perp \rangle = 0$),
`hyperplaneHeaviside v b` reduces directly to `heavisideHalfMax y`. -/
theorem hyperplaneHeaviside_normalLine {d : ℕ} {v xPerp : EuclideanSpace ℝ (Fin d)}
    (hv : ‖v‖ = 1) (hperp : inner ℝ v xPerp = 0) (b y : ℝ) :
    hyperplaneHeaviside v b ((y - b) • v + xPerp) = heavisideHalfMax y := by
  rw [hyperplaneHeaviside_def, inner_normalLine_add hv hperp b y]

/-! ### 2. Two-Center Shepard-Normalized Gaussian RBF Construction and Sigmoid Reduction -/

/-- Asymmetry factor $\gamma = -1 - 2b / (c\,\|\mathbf{v}\|^2)$ placing the second Gaussian RBF
center across the shifted hyperplane $\langle \mathbf{v}, \mathbf{x} \rangle + b = 0$. -/
noncomputable def stepShepardGamma {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) (b c : ℝ) : ℝ :=
  -1 - 2 * b / (c * ‖v‖ ^ 2)

theorem stepShepardGamma_def {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) (b c : ℝ) :
    stepShepardGamma v b c = -1 - 2 * b / (c * ‖v‖ ^ 2) := by rfl

/-- The two Gaussian RBF centers $\mathbf{c}_1 = c\mathbf{v}$ and
$\mathbf{c}_2 = \gamma c\mathbf{v}$ aligned with the normal vector $\mathbf{v}$. -/
noncomputable def stepShepardCenter {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) (b c : ℝ) :
    Fin 2 → EuclideanSpace ℝ (Fin d)
  | 0 => c • v
  | 1 => (stepShepardGamma v b c * c) • v

@[simp, grind =] theorem stepShepardCenter_zero {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) (b c : ℝ) :
    stepShepardCenter v b c 0 = c • v := by rfl

@[simp, grind =] theorem stepShepardCenter_one {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) (b c : ℝ) :
    stepShepardCenter v b c 1 = (stepShepardGamma v b c * c) • v := by rfl

/-- Binary coefficient vector $\boldsymbol{\beta} = (1, 0)$ selecting the first Shepard-normalized
Gaussian weight in the step-function surrogate. -/
noncomputable def stepShepardCoeff : Fin 2 → ℝ := ![1, 0]

theorem stepShepardCoeff_def : stepShepardCoeff = ![1, 0] := by rfl
@[simp, grind =] theorem stepShepardCoeff_zero : stepShepardCoeff 0 = 1 := by rfl
@[simp, grind =] theorem stepShepardCoeff_one : stepShepardCoeff 1 = 0 := by rfl

/-- Two-center Shepard-normalized Gaussian RBF surrogate $K^*(\mathbf{x})$ with centers
`stepShepardCenter v b c`, common width $\sigma$, and coefficients `stepShepardCoeff = ![1, 0]`. -/
noncomputable def stepShepardSurrogate {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) (b c σ : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  rbfSurrogate (gaussianShepardWeight (stepShepardCenter v b c) (fun _ ↦ σ)) stepShepardCoeff x

theorem stepShepardSurrogate_def {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) (b c σ : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    stepShepardSurrogate v b c σ x =
      rbfSurrogate (gaussianShepardWeight (stepShepardCenter v b c) (fun _ ↦ σ))
        stepShepardCoeff x := by rfl

/-- Global $C^\infty$ smoothness of `stepShepardSurrogate v b c σ` on `EuclideanSpace ℝ (Fin d)`. -/
theorem contDiff_stepShepardSurrogate {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) (b c σ : ℝ) :
    ContDiff ℝ ⊤ (stepShepardSurrogate v b c σ) :=
  contDiff_rbfSurrogate_gaussianShepardWeight (stepShepardCenter v b c) (fun _ ↦ σ)
    stepShepardCoeff

/-- One-dimensional logistic profile
$K^*(y) = \bigl(1 + \exp(-(2(b + c)/\sigma^2)\,y)\bigr)^{-1}$ governing the normal cross-section of
the two-center Shepard-normalized Gaussian RBF surrogate. -/
noncomputable def stepLogisticProfile (b c σ y : ℝ) : ℝ :=
  1 / (1 + Real.exp (-(2 * (b + c) / σ ^ 2) * y))

theorem stepLogisticProfile_def (b c σ y : ℝ) :
    stepLogisticProfile b c σ y = 1 / (1 + Real.exp (-(2 * (b + c) / σ ^ 2) * y)) := by rfl

/-- Exact bridge between `stepLogisticProfile` and `Real.sigmoid`. -/
theorem stepLogisticProfile_eq_sigmoid (b c σ y : ℝ) :
    stepLogisticProfile b c σ y = Real.sigmoid ((2 * (b + c) / σ ^ 2) * y) := by
  rw [stepLogisticProfile_def, Real.sigmoid_def, one_div]; congr 3; ring

@[simp, grind =] theorem stepLogisticProfile_zero (b c σ : ℝ) :
    stepLogisticProfile b c σ 0 = 1 / 2 := by
  rw [stepLogisticProfile_eq_sigmoid, mul_zero, Real.sigmoid_zero]; norm_num

/-- Strict positivity $0 < K^*(y)$ of `stepLogisticProfile` everywhere on $\mathbb{R}$. -/
theorem stepLogisticProfile_pos (b c σ y : ℝ) : 0 < stepLogisticProfile b c σ y := by
  rw [stepLogisticProfile_eq_sigmoid]; exact Real.sigmoid_pos _

/-- Strict upper bound $K^*(y) < 1$ of `stepLogisticProfile` everywhere on $\mathbb{R}$. -/
theorem stepLogisticProfile_lt_one (b c σ y : ℝ) : stepLogisticProfile b c σ y < 1 := by
  rw [stepLogisticProfile_eq_sigmoid]; exact Real.sigmoid_lt_one _

/-- Reflection identity $K^*(-y) = 1 - K^*(y)$ for `stepLogisticProfile`. -/
theorem stepLogisticProfile_neg (b c σ y : ℝ) :
    stepLogisticProfile b c σ (-y) = 1 - stepLogisticProfile b c σ y := by
  rw [stepLogisticProfile_eq_sigmoid, stepLogisticProfile_eq_sigmoid, mul_neg, Real.sigmoid_neg]

/-- Global $C^\infty$ smoothness of `stepLogisticProfile b c σ` on $\mathbb{R}$. -/
theorem contDiff_stepLogisticProfile (b c σ : ℝ) : ContDiff ℝ ⊤ (stepLogisticProfile b c σ) := by
  rw [show stepLogisticProfile b c σ =
      fun y ↦ 1 / (1 + Real.exp (-(2 * (b + c) / σ ^ 2) * y)) from rfl]
  exact contDiff_const.div
    (contDiff_const.add (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)))
    (fun _ ↦ by positivity)

/-- Center-difference identity $\mathbf{c}_1 - \mathbf{c}_2 = (1 - \gamma)\,c\,\mathbf{v}$. -/
theorem stepShepardCenter_zero_sub_one {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) (b c : ℝ) :
    stepShepardCenter v b c 0 - stepShepardCenter v b c 1 =
      ((1 - stepShepardGamma v b c) * c) • v := by
  rw [stepShepardCenter_zero, stepShepardCenter_one, ← sub_smul]; congr 1; ring

/-- For a unit vector $\|\mathbf{v}\| = 1$ and $c \ne 0$, the center difference simplifies to
$\mathbf{c}_1 - \mathbf{c}_2 = 2(b + c)\,\mathbf{v}$. -/
theorem stepShepardCenter_zero_sub_one_of_norm_eq_one {d : ℕ} {v : EuclideanSpace ℝ (Fin d)}
    (hv : ‖v‖ = 1) (b : ℝ) {c : ℝ} (hc : c ≠ 0) :
    stepShepardCenter v b c 0 - stepShepardCenter v b c 1 = (2 * (b + c)) • v := by
  rw [stepShepardCenter_zero_sub_one, stepShepardGamma_def, hv]
  congr 1; field_simp [hc]; ring

/-- Squared-norm difference identity
$\|\mathbf{c}_1\|^2 - \|\mathbf{c}_2\|^2 = (1 - \gamma^2)\,\|c\mathbf{v}\|^2$. -/
theorem norm_sq_stepShepardCenter_sub {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) (b c : ℝ) :
    ‖stepShepardCenter v b c 0‖ ^ 2 - ‖stepShepardCenter v b c 1‖ ^ 2 =
      (1 - stepShepardGamma v b c ^ 2) * ‖c • v‖ ^ 2 := by
  rw [stepShepardCenter_zero, stepShepardCenter_one, mul_smul,
    norm_smul (stepShepardGamma v b c), Real.norm_eq_abs, mul_pow, sq_abs]
  ring

/-- For a unit vector $\|\mathbf{v}\| = 1$ and $c \ne 0$, the squared-norm difference of the two
centers simplifies to $\|\mathbf{c}_1\|^2 - \|\mathbf{c}_2\|^2 = -4b(b + c)$. -/
theorem norm_sq_stepShepardCenter_sub_of_norm_eq_one {d : ℕ} {v : EuclideanSpace ℝ (Fin d)}
    (hv : ‖v‖ = 1) (b : ℝ) {c : ℝ} (hc : c ≠ 0) :
    ‖stepShepardCenter v b c 0‖ ^ 2 - ‖stepShepardCenter v b c 1‖ ^ 2 = -4 * b * (b + c) := by
  rw [norm_sq_stepShepardCenter_sub, stepShepardGamma_def, norm_smul, Real.norm_eq_abs, hv,
    mul_one, sq_abs]
  field_simp [hc]; ring

private lemma norm_sq_sub_stepShepardCenter {d : ℕ} {v : EuclideanSpace ℝ (Fin d)} (hv : ‖v‖ = 1)
    (b : ℝ) {c : ℝ} (hc : c ≠ 0) (x : EuclideanSpace ℝ (Fin d)) :
    ‖x - stepShepardCenter v b c 0‖ ^ 2 - ‖x - stepShepardCenter v b c 1‖ ^ 2 =
      -4 * (b + c) * (inner ℝ v x + b) := by
  have hdiff : ‖x - stepShepardCenter v b c 0‖ ^ 2 - ‖x - stepShepardCenter v b c 1‖ ^ 2 =
      -2 * inner ℝ x (stepShepardCenter v b c 0 - stepShepardCenter v b c 1) +
        (‖stepShepardCenter v b c 0‖ ^ 2 - ‖stepShepardCenter v b c 1‖ ^ 2) := by
    rw [norm_sub_sq_real, norm_sub_sq_real, inner_sub_right]; ring
  rw [hdiff, stepShepardCenter_zero_sub_one_of_norm_eq_one hv b hc,
    norm_sq_stepShepardCenter_sub_of_norm_eq_one hv b hc, inner_smul_right, real_inner_comm]
  ring

private lemma stepShepardSurrogate_eq_weight_zero {d : ℕ} (v : EuclideanSpace ℝ (Fin d))
    (b c σ : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    stepShepardSurrogate v b c σ x =
      gaussianShepardWeight (stepShepardCenter v b c) (fun _ ↦ σ) 0 x := by
  rw [stepShepardSurrogate_def, rbfSurrogate_def, Fin.sum_univ_two, stepShepardCoeff_zero,
    stepShepardCoeff_one]
  ring

/-- **Dimensional reduction to a logistic profile**: for $\|\mathbf{v}\| = 1$, $c \ne 0$, and
$\sigma \ne 0$, the $d$-dimensional two-center Shepard-normalized Gaussian RBF surrogate
$K^*(\mathbf{x})$ reduces to `stepLogisticProfile b c σ (inner ℝ v x + b)`. -/
theorem stepShepardSurrogate_eq_stepLogisticProfile {d : ℕ} {v : EuclideanSpace ℝ (Fin d)}
    (hv : ‖v‖ = 1) (b : ℝ) {c σ : ℝ} (hc : c ≠ 0) (hσ : σ ≠ 0)
    (x : EuclideanSpace ℝ (Fin d)) :
    stepShepardSurrogate v b c σ x = stepLogisticProfile b c σ (inner ℝ v x + b) := by
  rw [stepShepardSurrogate_eq_weight_zero, gaussianShepardWeight_eq_div, Fin.sum_univ_two,
    gaussianRBF_def, gaussianRBF_def, stepLogisticProfile_def]
  set a₀ : ℝ := -‖x - stepShepardCenter v b c 0‖ ^ 2 / (2 * σ ^ 2)
  set a₁ : ℝ := -‖x - stepShepardCenter v b c 1‖ ^ 2 / (2 * σ ^ 2)
  have hsub : a₁ - a₀ = -(2 * (b + c) / σ ^ 2) * (inner ℝ v x + b) := by
    have hnsq := norm_sq_sub_stepShepardCenter hv b hc x
    have hσ2 : σ ^ 2 ≠ 0 := pow_ne_zero 2 hσ
    dsimp only [a₀, a₁]; field_simp [hσ2]; linarith
  rw [← hsub]
  have hden1 : Real.exp a₀ + Real.exp a₁ ≠ 0 := by positivity
  have hden2 : 1 + Real.exp (a₁ - a₀) ≠ 0 := by positivity
  rw [div_eq_div_iff hden1 hden2, one_mul, mul_add, mul_one, ← Real.exp_add, add_sub_cancel]

/-- Along the hyperplane $\langle \mathbf{v}, \mathbf{x} \rangle + b = 0$ ($\|\mathbf{v}\| = 1$,
$c \ne 0$), `stepShepardSurrogate` and `hyperplaneHeaviside` coincide (both equal $1 / 2$). -/
theorem stepShepardSurrogate_eq_half_on_hyperplane {d : ℕ} {v : EuclideanSpace ℝ (Fin d)}
    (hv : ‖v‖ = 1) {b c : ℝ} (hc : c ≠ 0) (σ : ℝ) {x : EuclideanSpace ℝ (Fin d)}
    (hx : inner ℝ v x + b = 0) :
    stepShepardSurrogate v b c σ x = hyperplaneHeaviside v b x := by
  have hnsq : ‖x - stepShepardCenter v b c 0‖ ^ 2 = ‖x - stepShepardCenter v b c 1‖ ^ 2 := by
    have h := norm_sq_sub_stepShepardCenter hv b hc x
    rw [hx, mul_zero] at h; linarith
  rw [stepShepardSurrogate_eq_weight_zero, gaussianShepardWeight_eq_div, Fin.sum_univ_two,
    gaussianRBF_def, gaussianRBF_def, hnsq, hyperplaneHeaviside_of_inner_add_eq_zero hx]
  have hpos : 0 < Real.exp (-‖x - stepShepardCenter v b c 1‖ ^ 2 / (2 * σ ^ 2)) := Real.exp_pos _
  field_simp [hpos.ne']; ring

/-! ### 3. Pointwise Error, Exact Analytical $L^1(\mathbb{R})$ Formula, and Existence -/

/-- Exact vanishing of the pointwise approximation error $|H(0) - K^*(0)| = 0$ at $y = 0$. -/
theorem abs_heavisideHalfMax_sub_stepLogisticProfile_zero (b c σ : ℝ) :
    |heavisideHalfMax 0 - stepLogisticProfile b c σ 0| = 0 := by simp

/-- Off the interface ($y \ne 0$), the pointwise absolute error between `heavisideHalfMax` and
`stepLogisticProfile` equals $\bigl(1 + \exp((2(b + c)/\sigma^2)\,|y|)\bigr)^{-1}$. -/
theorem abs_heavisideHalfMax_sub_stepLogisticProfile_of_ne_zero (b c σ : ℝ) {y : ℝ} (hy : y ≠ 0) :
    |heavisideHalfMax y - stepLogisticProfile b c σ y| =
      1 / (1 + Real.exp ((2 * (b + c) / σ ^ 2) * |y|)) := by
  rcases lt_or_gt_of_ne hy with hneg | hpos
  · rw [heavisideHalfMax_of_neg hneg, zero_sub, abs_neg,
      abs_of_pos (stepLogisticProfile_pos b c σ y), stepLogisticProfile_def, abs_of_neg hneg]
    congr 3; ring
  · have hsub : 0 < 1 - stepLogisticProfile b c σ y :=
      sub_pos.mpr (stepLogisticProfile_lt_one b c σ y)
    rw [heavisideHalfMax_of_pos hpos, abs_of_pos hsub, ← stepLogisticProfile_neg,
      stepLogisticProfile_def, abs_of_pos hpos]
    congr 3; ring

/-- Pointwise absolute error formula in $\mathbb{R}^d$ away from the interface hyperplane
$\langle \mathbf{v}, \mathbf{x} \rangle + b = 0$. -/
theorem abs_hyperplaneHeaviside_sub_stepShepardSurrogate {d : ℕ}
    {v x : EuclideanSpace ℝ (Fin d)} (hv : ‖v‖ = 1) {b c σ : ℝ} (hc : c ≠ 0) (hσ : σ ≠ 0)
    (hx : inner ℝ v x + b ≠ 0) :
    |hyperplaneHeaviside v b x - stepShepardSurrogate v b c σ x| =
      1 / (1 + Real.exp ((2 * (b + c) / σ ^ 2) * |inner ℝ v x + b|)) := by
  rw [hyperplaneHeaviside_def, stepShepardSurrogate_eq_stepLogisticProfile hv b hc hσ x,
    abs_heavisideHalfMax_sub_stepLogisticProfile_of_ne_zero b c σ hx]

private noncomputable def logisticTail (k y : ℝ) : ℝ := 1 / (1 + Real.exp (k * y))

private noncomputable def logisticAntideriv (k y : ℝ) : ℝ :=
  -(1 / k) * Real.log (1 + Real.exp (-k * y))

private lemma hasDerivAt_logisticAntideriv {k : ℝ} (hk : k ≠ 0) (y : ℝ) :
    HasDerivAt (logisticAntideriv k) (logisticTail k y) y := by
  have hlin : HasDerivAt (fun t : ℝ ↦ -k * t) (-k) y := by
    simpa using (hasDerivAt_id y).const_mul (-k)
  have hexp : HasDerivAt (fun t : ℝ ↦ 1 + Real.exp (-k * t)) (Real.exp (-k * y) * (-k)) y :=
    (hlin.exp).const_add 1
  have hlog : HasDerivAt (fun t : ℝ ↦ Real.log (1 + Real.exp (-k * t)))
      (Real.exp (-k * y) * (-k) / (1 + Real.exp (-k * y))) y :=
    hexp.log (by positivity)
  refine (hlog.const_mul (-(1 / k))).congr_deriv ?_
  have hd1 : -(1 / k) * (Real.exp (-k * y) * (-k) / (1 + Real.exp (-k * y))) =
      Real.exp (-k * y) / (1 + Real.exp (-k * y)) := by field_simp [hk]
  rw [hd1, logisticTail]
  have hd2 : 1 + Real.exp (-k * y) ≠ 0 := by positivity
  have hd3 : 1 + Real.exp (k * y) ≠ 0 := by positivity
  have hz : -k * y + k * y = 0 := by ring
  rw [div_eq_div_iff hd2 hd3, one_mul, mul_add, mul_one, ← Real.exp_add, hz, Real.exp_zero,
    add_comm]

private lemma tendsto_logisticAntideriv_atTop {k : ℝ} (hk : 0 < k) :
    Tendsto (logisticAntideriv k) atTop (𝓝 0) := by
  have hky : Tendsto (fun y : ℝ ↦ k * y) atTop atTop := Tendsto.const_mul_atTop hk tendsto_id
  have hexp : Tendsto (fun y : ℝ ↦ Real.exp (-k * y)) atTop (𝓝 0) := by
    have heq : (fun y : ℝ ↦ Real.exp (-k * y)) = fun y ↦ Real.exp (-(k * y)) := by ext y; ring_nf
    rw [heq]; exact Real.tendsto_exp_neg_atTop_nhds_zero.comp hky
  have hadd : Tendsto (fun y : ℝ ↦ 1 + Real.exp (-k * y)) atTop (𝓝 1) := by
    simpa using hexp.const_add (1 : ℝ)
  have hlog : Tendsto (fun y : ℝ ↦ Real.log (1 + Real.exp (-k * y))) atTop (𝓝 0) := by
    rw [← Real.log_one]
    exact (Real.continuousAt_log one_ne_zero).tendsto.comp hadd
  have hmul := hlog.const_mul (-(1 / k))
  rw [mul_zero] at hmul
  exact hmul

private lemma abs_heaviside_sub_logistic_ae_eq (b c σ : ℝ) :
    (fun y : ℝ ↦ |heavisideHalfMax y - stepLogisticProfile b c σ y|) =ᵐ[volume]
      fun y : ℝ ↦ logisticTail (2 * (b + c) / σ ^ 2) |y| := by
  filter_upwards [mem_ae_iff.mpr (by simp : volume ({(0 : ℝ)}ᶜ)ᶜ = 0)] with y hy
  exact abs_heavisideHalfMax_sub_stepLogisticProfile_of_ne_zero b c σ hy

private lemma continuous_logisticTail (k : ℝ) : Continuous (logisticTail k) :=
  continuous_const.div (continuous_const.add (Real.continuous_exp.comp
    (continuous_const.mul continuous_id))) (fun _ ↦ by positivity)

private lemma intervalIntegral_zero_to_r_logisticTail {k r : ℝ} (hk : k ≠ 0) :
    ∫ y in (0 : ℝ)..r, logisticTail k y = (1 / k) * Real.log (2 / (1 + Real.exp (-k * r))) := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun y _ ↦ hasDerivAt_logisticAntideriv hk y)
    ((continuous_logisticTail k).intervalIntegrable 0 r)]
  simp only [logisticAntideriv, mul_zero, Real.exp_zero]
  rw [show (1 : ℝ) + 1 = 2 by norm_num,
    Real.log_div two_ne_zero (by positivity : 1 + Real.exp (-k * r) ≠ 0)]
  ring

/-- Symmetric finite-interval error integral on $[-r, r]$ ($r \ge 0$) for `heavisideHalfMax`
against `stepLogisticProfile`:
$$\int_{-r}^r |H(y) - K^*(y)|\,dy = \frac{\sigma^2}{c + b}\,
\log\!\left(\frac{2}{1 + \exp(-(2(b + c)/\sigma^2)\,r)}\right).$$ -/
theorem intervalIntegral_abs_heavisideHalfMax_sub_stepLogisticProfile {b c σ r : ℝ}
    (hbc : 0 < b + c) (hσ : 0 < σ) (hr : 0 ≤ r) :
    ∫ y in (-r)..r, |heavisideHalfMax y - stepLogisticProfile b c σ y| =
      (σ ^ 2 / (c + b)) * Real.log (2 / (1 + Real.exp (-(2 * (b + c) / σ ^ 2) * r))) := by
  set k : ℝ := 2 * (b + c) / σ ^ 2
  have hk : 0 < k := by positivity
  have hae : ∀ᵐ y ∂volume, y ∈ uIoc (-r) r →
      |heavisideHalfMax y - stepLogisticProfile b c σ y| = logisticTail k |y| := by
    filter_upwards [abs_heaviside_sub_logistic_ae_eq b c σ] with y hy _ using hy
  rw [intervalIntegral.integral_congr_ae hae]
  have hcont : Continuous (fun y : ℝ ↦ logisticTail k |y|) :=
    (continuous_logisticTail k).comp continuous_abs
  rw [← intervalIntegral.integral_add_adjacent_intervals (hcont.intervalIntegrable (-r) 0)
    (hcont.intervalIntegrable 0 r)]
  have hsym : (∫ y in (-r)..(0 : ℝ), logisticTail k |y|) =
      ∫ y in (0 : ℝ)..r, logisticTail k |y| := by
    have hneg := intervalIntegral.integral_comp_neg (a := -r) (b := 0)
      (fun y : ℝ ↦ logisticTail k |y|)
    simpa [abs_neg] using hneg
  have hpos_int : (∫ y in (0 : ℝ)..r, logisticTail k |y|) =
      ∫ y in (0 : ℝ)..r, logisticTail k y := by
    refine intervalIntegral.integral_congr fun y hy ↦ ?_
    rw [uIcc_of_le hr] at hy; rw [abs_of_nonneg hy.1]
  rw [hsym, hpos_int, ← two_mul, intervalIntegral_zero_to_r_logisticTail hk.ne']
  have hcb : c + b ≠ 0 := by linarith
  have hbc' : b + c ≠ 0 := by linarith
  have hσ2 : σ ^ 2 ≠ 0 := pow_ne_zero 2 hσ.ne'
  have hscale : 2 * (1 / k) = σ ^ 2 / (c + b) := by
    dsimp only [k]; field_simp [hcb, hbc', hσ2]; ring
  have hexp_arg : -k * r = -(2 * (b + c) / σ ^ 2) * r := by rfl
  rw [hexp_arg, ← mul_assoc, hscale]

/-- Lebesgue integrability over $\mathbb{R}$ of the pointwise step-approximation error
$|H(y) - K^*(y)|$ whenever $0 < b + c$ and $0 < \sigma$. -/
theorem integrable_abs_heavisideHalfMax_sub_stepLogisticProfile {b c σ : ℝ}
    (hbc : 0 < b + c) (hσ : 0 < σ) :
    Integrable (fun y : ℝ ↦ |heavisideHalfMax y - stepLogisticProfile b c σ y|) volume := by
  set k : ℝ := 2 * (b + c) / σ ^ 2
  have hk : 0 < k := by positivity
  have hIoi : IntegrableOn (logisticTail k) (Ioi 0) volume :=
    integrableOn_Ioi_deriv_of_nonneg' (fun y _ ↦ hasDerivAt_logisticAntideriv hk.ne' y)
      (fun y _ ↦ by dsimp [logisticTail]; positivity) (tendsto_logisticAntideriv_atTop hk)
  exact (TauCeti.MeasureTheory.integrable_comp_abs hIoi).congr
    (abs_heaviside_sub_logistic_ae_eq b c σ).symm

/-- **Exact analytical $L^1(\mathbb{R})$ step-approximation error formula**: for $0 < b + c$ and
$0 < \sigma$,
$$\int_{\mathbb{R}} |H(y) - K^*(y)|\,dy = (\log 2)\,\frac{\sigma^2}{c + b}.$$ -/
theorem integral_abs_heavisideHalfMax_sub_stepLogisticProfile {b c σ : ℝ}
    (hbc : 0 < b + c) (hσ : 0 < σ) :
    (∫ y : ℝ, |heavisideHalfMax y - stepLogisticProfile b c σ y|) =
      Real.log 2 * (σ ^ 2 / (c + b)) := by
  set k : ℝ := 2 * (b + c) / σ ^ 2
  have hk : 0 < k := by positivity
  rw [integral_congr_ae (abs_heaviside_sub_logistic_ae_eq b c σ), integral_comp_abs]
  have hIoi : (∫ y in Ioi (0 : ℝ), logisticTail k y) = 0 - logisticAntideriv k 0 :=
    integral_Ioi_of_hasDerivAt_of_nonneg' (fun y _ ↦ hasDerivAt_logisticAntideriv hk.ne' y)
      (fun y _ ↦ by dsimp [logisticTail]; positivity) (tendsto_logisticAntideriv_atTop hk)
  rw [hIoi]
  simp only [logisticAntideriv, mul_zero, Real.exp_zero, zero_sub]
  rw [show (1 : ℝ) + 1 = 2 by norm_num]
  have hcb : c + b ≠ 0 := by linarith
  have hbc' : b + c ≠ 0 := by linarith
  have hσ2 : σ ^ 2 ≠ 0 := pow_ne_zero 2 hσ.ne'
  dsimp only [k]; field_simp [hcb, hbc', hσ2]; ring

/-- Specialization of the exact $L^1(\mathbb{R})$ error formula to an unshifted origin interface
($b = 0$): for $0 < c$ and $0 < \sigma$,
$$\int_{\mathbb{R}} |H(y) - K^*(y)|\,dy = (\log 2)\,\frac{\sigma^2}{c}.$$ -/
theorem integral_abs_heavisideHalfMax_sub_stepLogisticProfile_zero {c σ : ℝ}
    (hc : 0 < c) (hσ : 0 < σ) :
    (∫ y : ℝ, |heavisideHalfMax y - stepLogisticProfile 0 c σ y|) =
      Real.log 2 * (σ ^ 2 / c) := by
  rw [integral_abs_heavisideHalfMax_sub_stepLogisticProfile (by linarith : 0 < 0 + c) hσ, add_zero]

private lemma normalLine_abs_sub_eq {d : ℕ} {v xPerp : EuclideanSpace ℝ (Fin d)} (hv : ‖v‖ = 1)
    {b c σ : ℝ} (hc : 0 < c) (hσ : 0 < σ) (hperp : inner ℝ v xPerp = 0) :
    (fun y : ℝ ↦ |hyperplaneHeaviside v b ((y - b) • v + xPerp) -
        stepShepardSurrogate v b c σ ((y - b) • v + xPerp)|) =
      fun y : ℝ ↦ |heavisideHalfMax y - stepLogisticProfile b c σ y| := by
  ext y
  rw [hyperplaneHeaviside_normalLine hv hperp b y,
    stepShepardSurrogate_eq_stepLogisticProfile hv b hc.ne' hσ.ne',
    inner_normalLine_add hv hperp b y]

/-- Lebesgue integrability of the normal-line step-approximation error across a $d$-dimensional
unit-normal hyperplane whenever $0 < c$, $0 < b + c$, and $0 < \sigma$. -/
theorem integrable_normalLine_abs_hyperplaneHeaviside_sub_stepShepardSurrogate {d : ℕ}
    {v xPerp : EuclideanSpace ℝ (Fin d)} (hv : ‖v‖ = 1) {b c σ : ℝ} (hc : 0 < c)
    (hbc : 0 < b + c) (hσ : 0 < σ) (hperp : inner ℝ v xPerp = 0) :
    Integrable (fun y : ℝ ↦ |hyperplaneHeaviside v b ((y - b) • v + xPerp) -
        stepShepardSurrogate v b c σ ((y - b) • v + xPerp)|) volume := by
  rw [normalLine_abs_sub_eq hv hc hσ hperp]
  exact integrable_abs_heavisideHalfMax_sub_stepLogisticProfile hbc hσ

/-- **Normal-line $L^1(\mathbb{R})$ error across the $d$-dimensional hyperplane**: along any line
$y \mapsto (y - b)\mathbf{v} + \mathbf{x}_\perp$ orthogonal to the unit normal $\mathbf{v}$
($\|\mathbf{v}\| = 1$, $\langle \mathbf{v}, \mathbf{x}_\perp \rangle = 0$), the $L^1(\mathbb{R})$
error between `hyperplaneHeaviside v b` and `stepShepardSurrogate v b c σ` equals
$(\log 2)\,\sigma^2 / (c + b)$. -/
theorem integral_normalLine_abs_hyperplaneHeaviside_sub_stepShepardSurrogate {d : ℕ}
    {v xPerp : EuclideanSpace ℝ (Fin d)} (hv : ‖v‖ = 1) {b c σ : ℝ} (hc : 0 < c)
    (hbc : 0 < b + c) (hσ : 0 < σ) (hperp : inner ℝ v xPerp = 0) :
    (∫ y : ℝ, |hyperplaneHeaviside v b ((y - b) • v + xPerp) -
        stepShepardSurrogate v b c σ ((y - b) • v + xPerp)|) =
      Real.log 2 * (σ ^ 2 / (c + b)) := by
  rw [normalLine_abs_sub_eq hv hc hσ hperp]
  exact integral_abs_heavisideHalfMax_sub_stepLogisticProfile hbc hσ

/-- **Arbitrary normal-$L^1$ approximation of a $d$-dimensional hyperplane step function by a
two-center Shepard-normalized Gaussian RBF**: for every unit normal $\mathbf{v} \in \mathbb{R}^d$
($\|\mathbf{v}\| = 1$), offset $b \in \mathbb{R}$, and tolerance $\varepsilon > 0$, there exist two
Gaussian centers $\mathbf{c}_1, \mathbf{c}_2 \in \mathbb{R}^d$, strictly positive widths
$\sigma_1, \sigma_2 > 0$, coefficients $\beta_1, \beta_2 \in \mathbb{R}$, and a one-dimensional
profile $K^* : \mathbb{R} \to \mathbb{R}$ such that the Shepard-normalized Gaussian RBF surrogate
equals $K^*(\langle \mathbf{v}, \mathbf{x} \rangle + b)$ everywhere on $\mathbb{R}^d$ and satisfies
$\int_{\mathbb{R}} |H(y) - K^*(y)|\,dy < \varepsilon$. -/
theorem exists_gaussianShepard_step_L1_lt {d : ℕ} {v : EuclideanSpace ℝ (Fin d)}
    (hv : ‖v‖ = 1) (b : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ (c : Fin 2 → EuclideanSpace ℝ (Fin d)) (σ : Fin 2 → ℝ) (β : Fin 2 → ℝ)
        (KStar1D : ℝ → ℝ),
      (∀ m : Fin 2, 0 < σ m) ∧
      (∀ x : EuclideanSpace ℝ (Fin d),
        rbfSurrogate (gaussianShepardWeight c σ) β x = KStar1D (inner ℝ v x + b)) ∧
      MeasureTheory.Integrable (fun y : ℝ ↦ |heavisideHalfMax y - KStar1D y|)
        MeasureTheory.volume ∧
      (∫ y : ℝ, |heavisideHalfMax y - KStar1D y|) < ε := by
  let cParam : ℝ := max 1 (1 - b)
  have hc : 0 < cParam := lt_of_lt_of_le zero_lt_one (le_max_left 1 (1 - b))
  have hbc : 0 < b + cParam := by linarith [le_max_right 1 (1 - b)]
  have hcb : 0 < cParam + b := by linarith
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  let rad : ℝ := ε * (cParam + b) / (2 * Real.log 2)
  have hrad : 0 < rad := by positivity
  let σParam : ℝ := Real.sqrt rad
  have hσ : 0 < σParam := Real.sqrt_pos.mpr hrad
  refine ⟨stepShepardCenter v b cParam, fun _ ↦ σParam, stepShepardCoeff,
    stepLogisticProfile b cParam σParam, fun _ ↦ hσ,
    fun x ↦ stepShepardSurrogate_eq_stepLogisticProfile hv b hc.ne' hσ.ne' x,
    integrable_abs_heavisideHalfMax_sub_stepLogisticProfile hbc hσ, ?_⟩
  rw [integral_abs_heavisideHalfMax_sub_stepLogisticProfile hbc hσ]
  have hval : Real.log 2 * (σParam ^ 2 / (cParam + b)) = ε / 2 := by
    rw [Real.sq_sqrt hrad.le]; dsimp only [rad]; field_simp [hlog2.ne', hcb.ne']
  rw [hval]
  exact half_lt_self hε

/-- Concrete oblique unit normal $\mathbf{v} = (3/5, 4/5) \in \mathbb{R}^2$. -/
noncomputable def obliqueUnitNormal2D : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![3 / 5, 4 / 5]

/-- The oblique two-dimensional normal vector `obliqueUnitNormal2D` has unit Euclidean norm. -/
theorem norm_obliqueUnitNormal2D : ‖obliqueUnitNormal2D‖ = 1 := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
  simp only [obliqueUnitNormal2D, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, Real.norm_eq_abs, sq_abs]
  norm_num

/-- Non-degenerate 2D instantiation of `exists_gaussianShepard_step_L1_lt` across the oblique line
$\frac{3}{5}x_1 + \frac{4}{5}x_2 - \frac{1}{2} = 0$ in `EuclideanSpace ℝ (Fin 2)`. -/
theorem exists_oblique2D_gaussianShepard_step_L1_lt {ε : ℝ} (hε : 0 < ε) :
    ∃ (c : Fin 2 → EuclideanSpace ℝ (Fin 2)) (σ : Fin 2 → ℝ) (β : Fin 2 → ℝ)
        (KStar1D : ℝ → ℝ),
      (∀ m : Fin 2, 0 < σ m) ∧
      (∀ x : EuclideanSpace ℝ (Fin 2),
        rbfSurrogate (gaussianShepardWeight c σ) β x =
          KStar1D (inner ℝ obliqueUnitNormal2D x + (-1 / 2))) ∧
      Integrable (fun y : ℝ ↦ |heavisideHalfMax y - KStar1D y|) volume ∧
      (∫ y : ℝ, |heavisideHalfMax y - KStar1D y|) < ε :=
  exists_gaussianShepard_step_L1_lt norm_obliqueUnitNormal2D (-1 / 2) hε

/-! ### 4. Baseline One-Dimensional Step Permeability on $[0, 0.03125]$ -/

/-- One-dimensional discontinuous step permeability field on $\Omega = [0, 0.03125]$ jumping from
$10^{-4}$ for $x < 0.015625$ to $10^{-1}$ for $x \ge 0.015625$. -/
noncomputable def example1StepPerm (x : ℝ) : ℝ :=
  if x < 0.015625 then 1e-4 else 1e-1

theorem example1StepPerm_def (x : ℝ) :
    example1StepPerm x = if x < 0.015625 then 1e-4 else 1e-1 := by rfl

@[simp] theorem example1StepPerm_of_lt {x : ℝ} (hx : x < 0.015625) :
    example1StepPerm x = 1e-4 := by
  rw [example1StepPerm_def]; split_ifs; rfl

@[simp] theorem example1StepPerm_of_ge {x : ℝ} (hx : 0.015625 ≤ x) :
    example1StepPerm x = 1e-1 := by
  rw [example1StepPerm_def]; split_ifs <;> linarith

/-- Away from the jump point $x_0 = 0.015625$, `example1StepPerm` is an affine rescaling of
`heavisideHalfMax (x - 0.015625)`. -/
theorem example1StepPerm_eq_affine_heavisideHalfMax_of_ne {x : ℝ} (hx : x ≠ 0.015625) :
    example1StepPerm x = 1e-4 + (1e-1 - 1e-4) * heavisideHalfMax (x - 0.015625) := by
  rcases lt_or_gt_of_ne hx with hlt | hgt
  · rw [example1StepPerm_of_lt hlt, heavisideHalfMax_of_neg (sub_lt_zero.mpr hlt)]; norm_num
  · rw [example1StepPerm_of_ge hgt.le, heavisideHalfMax_of_pos (sub_pos.mpr hgt)]; norm_num

/-- Two symmetric 1D Gaussian RBF centers $c_1 = 0.0078125 \in [0, 0.015625)$ and
$c_2 = 0.0234375 \in (0.015625, 0.03125]$, one at the midpoint of each half of
$\Omega = [0, 0.03125]$. -/
noncomputable def example1Center : Fin 2 → EuclideanSpace ℝ (Fin 1)
  | 0 => WithLp.toLp 2 ![0.0078125]
  | 1 => WithLp.toLp 2 ![0.0234375]

@[simp, grind =] theorem example1Center_zero :
    example1Center 0 = WithLp.toLp 2 ![0.0078125] := by rfl
@[simp, grind =] theorem example1Center_one :
    example1Center 1 = WithLp.toLp 2 ![0.0234375] := by rfl

/-- The two 1D centers `example1Center 0` and `example1Center 1` lie strictly on opposite sides of
the jump interface $x_0 = 0.015625$ inside $[0, 0.03125]$. -/
theorem example1Center_mem_halves :
    example1Center 0 0 ∈ Ico (0 : ℝ) 0.015625 ∧
      example1Center 1 0 ∈ Ioc (0.015625 : ℝ) 0.03125 := by
  constructor <;> simp [example1Center] <;> norm_num

/-- The two 1D benchmark centers `example1Center` are distinct. -/
theorem injective_example1Center : Function.Injective example1Center := by
  intro i j hij
  have h0 : example1Center i 0 = example1Center j 0 := congrArg (fun v ↦ v 0) hij
  fin_cases i <;> fin_cases j <;> first | rfl | (exfalso; norm_num [example1Center] at h0)

/-- Common Gaussian kernel width $\sigma = 0.0019$ for the baseline 1D step benchmark. -/
noncomputable def example1Width : ℝ := 0.0019

theorem example1Width_def : example1Width = 0.0019 := by rfl

/-- Strict positivity $0 < \sigma$ of `example1Width`. -/
theorem example1Width_pos : 0 < example1Width := by norm_num [example1Width_def]

/-- Baseline two-level step coefficient vector $\boldsymbol{\beta} = (10^{-4}, 10^{-1})$. -/
noncomputable def example1Coeff : Fin 2 → ℝ := ![1e-4, 1e-1]

theorem example1Coeff_def : example1Coeff = ![1e-4, 1e-1] := by rfl
@[simp, grind =] theorem example1Coeff_zero : example1Coeff 0 = 1e-4 := by rfl
@[simp, grind =] theorem example1Coeff_one : example1Coeff 1 = 1e-1 := by rfl

/-- Partition-of-unity identity $\sum_{m=1}^2 w_m(x) = 1$ for the two-center 1D Shepard-normalized
Gaussian basis with width `example1Width`. -/
theorem example1_sum_gaussianShepardWeight_eq_one (x : EuclideanSpace ℝ (Fin 1)) :
    ∑ m : Fin 2, gaussianShepardWeight example1Center (fun _ ↦ example1Width) m x = 1 :=
  sum_gaussianShepardWeight_eq_one example1Center (fun _ ↦ example1Width) x

/-- **Convex-hull stability without overshoot**: for every $x \in \mathbb{R}^1$, the
Shepard-normalized two-center Gaussian reconstruction of the $[10^{-4}, 10^{-1}]$ step stays
enclosed within $[10^{-4}, 10^{-1}]$. -/
theorem example1_rbfSurrogate_gaussianShepardWeight_bounds (x : EuclideanSpace ℝ (Fin 1)) :
    1e-4 ≤ rbfSurrogate (gaussianShepardWeight example1Center (fun _ ↦ example1Width))
        ![1e-4, 1e-1] x ∧
      rbfSurrogate (gaussianShepardWeight example1Center (fun _ ↦ example1Width))
        ![1e-4, 1e-1] x ≤ 1e-1 := by
  have hlow := inf'_le_rbfSurrogate_gaussianShepardWeight example1Center
    (fun _ ↦ example1Width) ![1e-4, 1e-1] x
  have hhigh := rbfSurrogate_gaussianShepardWeight_le_sup' example1Center
    (fun _ ↦ example1Width) ![1e-4, 1e-1] x
  have hinf : (1e-4 : ℝ) ≤ Finset.univ.inf' Finset.univ_nonempty (![1e-4, 1e-1] : Fin 2 → ℝ) := by
    rw [Finset.le_inf'_iff]; intro m _; fin_cases m <;> norm_num
  have hsup : Finset.univ.sup' Finset.univ_nonempty (![1e-4, 1e-1] : Fin 2 → ℝ) ≤ 1e-1 := by
    rw [Finset.sup'_le_iff]; intro m _; fin_cases m <;> norm_num
  exact ⟨hinf.trans hlow, hhigh.trans hsup⟩

/-- **Unnormalized overlap overshoot**: with step coefficients $\boldsymbol{\beta} = (10^{-4},
10^{-1})$, the unnormalized two-center Gaussian RBF surrogate strictly overshoots the upper plateau
$10^{-1}$ at the right-half center `example1Center 1` inside $[0, 0.03125]$. -/
theorem example1_unnormalized_rbfSurrogate_overshoot :
    1e-1 < rbfSurrogate (fun m ↦ gaussianRBF (example1Center m) example1Width)
      ![1e-4, 1e-1] (example1Center 1) := by
  rw [rbfSurrogate_def, Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, gaussianRBF_self,
    mul_one]
  linarith [gaussianRBF_pos (example1Center 0) example1Width (example1Center 1)]

/-- Direct contrast on $[0, 0.03125]$ between unnormalized Gaussian overlap overshoot above
$10^{-1}$ at `example1Center 1` and global $[10^{-4}, 10^{-1}]$ stability under Shepard
normalization. -/
theorem example1_overshoot_vs_shepard_bounds :
    1e-1 < rbfSurrogate (fun m ↦ gaussianRBF (example1Center m) example1Width)
        ![1e-4, 1e-1] (example1Center 1) ∧
      ∀ x : EuclideanSpace ℝ (Fin 1),
        1e-4 ≤ rbfSurrogate (gaussianShepardWeight example1Center (fun _ ↦ example1Width))
            ![1e-4, 1e-1] x ∧
          rbfSurrogate (gaussianShepardWeight example1Center (fun _ ↦ example1Width))
            ![1e-4, 1e-1] x ≤ 1e-1 :=
  ⟨example1_unnormalized_rbfSurrogate_overshoot, example1_rbfSurrogate_gaussianShepardWeight_bounds⟩

end Papers.arxiv_2605_16564
