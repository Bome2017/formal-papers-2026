module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qingsong Wang, Jiaxing He, Bingzhe Hou,
   Tieru Wu, Yang Cao, Cailing Yao, "G-LoG Bi-filtration for Medical Image Classification",
   arXiv:2602.18329 (v1), https://arxiv.org/abs/2602.18329v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Topology.ContinuousMap.Bounded.Normed

/-!
# Uniform Function Norm, Gaussian Kernel, and Laplacian-of-Gaussian Integrals on `ℝ^n`

This module formalizes the analytic kernel definitions, coordinatewise second partial derivative
identity, and multi-dimensional Gaussian and Laplacian-of-Gaussian integrals used in Section 3 of
Qingsong Wang, Jiaxing He, Bingzhe Hou, Tieru Wu, Yang Cao, and Cailing Yao,
*G-LoG Bi-filtration for Medical Image Classification* (`arXiv:2602.18329v1`) under standard Lean
axioms:

1. **Spatial carrier `EuclideanSpace ℝ (Fin n)` and uniform supremum norm `funcSupNorm`**:
   the totalized uniform (`L^∞`) norm `funcSupNorm φ = ⨆ x : EuclideanSpace ℝ (Fin n), |φ x|` on
   real-valued functions over `ℝ^n`, its algebraic and order properties, evaluation on constant
   functions, and compatibility with the norm on
   `BoundedContinuousFunction (EuclideanSpace ℝ (Fin n)) ℝ`.
2. **Gaussian kernel `G` and Laplacian of Gaussian kernel `ΔG`**:
   the `n`-dimensional Gaussian kernel
   `gaussianKernel σ x = exp (- (∑ i : Fin n, (x i) ^ 2) / (2 * σ ^ 2))`, its product
   factorization across coordinates, the Laplacian of Gaussian kernel
   `laplacianGaussianKernel σ x = ((∑ i, (x i) ^ 2 - n * σ ^ 2) / σ ^ 4) * gaussianKernel σ x`,
   and the differential identity showing that summing the second partial derivatives of
   `gaussianKernel σ` along all `n` coordinate axes equals `laplacianGaussianKernel σ x`.
3. **Multi-dimensional Gaussian and second-moment integrals**:
   integrability and closed-form evaluation of the `n`-dimensional Gaussian integral
   `∫ α, gaussianKernel σ α = (2 * π * σ ^ 2) ^ (n / 2)`, the single-coordinate and full radial
   second-moment Gaussian integrals
   `∫ α, (∑ i, (α i) ^ 2) * gaussianKernel σ α = n * σ ^ 2 * (2 * π * σ ^ 2) ^ (n / 2)`, vanishing
   of the integral of `laplacianGaussianKernel σ`, and the `L^1` majorant bound
   `∫ α, |laplacianGaussianKernel σ α| ≤ 2 * n * (2 * π * σ ^ 2) ^ (n / 2) / σ ^ 2`.

## Main declarations

- `Papers.arxiv_2602_18329.funcSupNorm`,
  `Papers.arxiv_2602_18329.funcSupNorm_nonneg`,
  `Papers.arxiv_2602_18329.abs_apply_le_funcSupNorm`,
  `Papers.arxiv_2602_18329.abs_sub_le_funcSupNorm_sub`,
  `Papers.arxiv_2602_18329.funcSupNorm_const`,
  `Papers.arxiv_2602_18329.funcSupNorm_bcf_eq_norm`,
  `Papers.arxiv_2602_18329.funcSupNorm_bcf_sub_eq_norm`: uniform supremum norm on
  `EuclideanSpace ℝ (Fin n) → ℝ` and bridge to `BoundedContinuousFunction`.
- `Papers.arxiv_2602_18329.gaussianKernel`,
  `Papers.arxiv_2602_18329.gaussianKernel_eq_prod`,
  `Papers.arxiv_2602_18329.laplacianGaussianKernel`,
  `Papers.arxiv_2602_18329.coordSlice`,
  `Papers.arxiv_2602_18329.secondPartial_gaussianKernel_eq`,
  `Papers.arxiv_2602_18329.sum_secondPartial_gaussianKernel_eq_laplacianGaussianKernel`:
  Gaussian and Laplacian-of-Gaussian kernels on `EuclideanSpace ℝ (Fin n)` and coordinatewise
  second partial derivative identity `∑ i, ∂²G/∂x_i² = ΔG`.
- `Papers.arxiv_2602_18329.integrable_gaussianKernel`,
  `Papers.arxiv_2602_18329.integral_gaussianKernel`,
  `Papers.arxiv_2602_18329.integral_abs_gaussianKernel`,
  `Papers.arxiv_2602_18329.integrable_norm_sq_mul_gaussianKernel`,
  `Papers.arxiv_2602_18329.integral_norm_sq_mul_gaussianKernel`,
  `Papers.arxiv_2602_18329.integrable_laplacianGaussianKernel`,
  `Papers.arxiv_2602_18329.integral_laplacianGaussianKernel`,
  `Papers.arxiv_2602_18329.abs_laplacianGaussianKernel_le`,
  `Papers.arxiv_2602_18329.integral_abs_laplacianGaussianKernel_le`: `n`-dimensional Gaussian,
  second-moment, and Laplacian-of-Gaussian integrals.

## Source correspondence

* Source file: `G-LoG_ams_arxiv.tex` (Section 3, lines 292–338):
  - Line 292 (function space $\Phi$ on $\mathbb{R}^n$ and uniform norm
    $\|\varphi_1 - \varphi_2\|_\infty = \sup_{x \in \mathbb{R}^n} |\varphi_1(x) - \varphi_2(x)|$):
    `funcSupNorm`, `funcSupNorm_def`, `funcSupNorm_zero`, `funcSupNorm_nonneg`,
    `funcSupNorm_neg`, `funcSupNorm_sub_comm`, `funcSupNorm_le`, `funcSupNorm_sub_le`,
    `abs_apply_le_funcSupNorm`, `abs_sub_le_funcSupNorm_sub`, `funcSupNorm_add_le`,
    `funcSupNorm_const`, `funcSupNorm_bcf_eq_norm`, `funcSupNorm_bcf_sub_eq_norm`.
  - Lines 296–302 and Equation (3.1) (`\label{kerg}`, Gaussian kernel $G$ and Laplacian of Gaussian
    $\triangle G = \sum_{i=1}^n \frac{\partial^2}{\partial x_i^2} G$):
    `gaussianKernel`, `gaussianKernel_def`, `gaussianKernel_eq_exp_norm_sq`,
    `gaussianKernel_eq_prod`, `gaussianKernel_pos`, `gaussianKernel_nonneg`,
    `gaussianKernel_zero`, `gaussianKernel_neg`, `continuous_gaussianKernel`,
    `laplacianGaussianKernel`, `laplacianGaussianKernel_def`, `laplacianGaussianKernel_zero`,
    `laplacianGaussianKernel_neg`, `continuous_laplacianGaussianKernel`,
    `coordSlice`, `hasDerivAt_gaussianKernel_coordSlice`, `deriv_gaussianKernel_coordSlice`,
    `hasDerivAt_deriv_gaussianKernel_coordSlice`, `secondPartial_gaussianKernel_eq`,
    `sum_secondPartial_gaussianKernel_eq_laplacianGaussianKernel`.
  - Lines 320–338 and Equation (3.2) (`\label{4.2}`, Gaussian integral, second-moment evaluation,
    and $L^1$ majorant for $\triangle G$):
    `integrable_gaussianKernel`, `integral_gaussianKernel`, `integral_abs_gaussianKernel`,
    `integrable_coord_sq_mul_gaussianKernel`, `integral_coord_sq_mul_gaussianKernel`,
    `integrable_norm_sq_mul_gaussianKernel`, `integral_norm_sq_mul_gaussianKernel`,
    `integrable_laplacianGaussianKernel`, `integral_laplacianGaussianKernel`,
    `abs_laplacianGaussianKernel_le`, `integral_abs_laplacianGaussianKernel_le`.

## Formalization Notes

None.
-/

public section

open scoped NNReal ENNReal Real Topology BoundedContinuousFunction
open MeasureTheory

namespace Papers.arxiv_2602_18329

/-! ### Spatial carrier `EuclideanSpace ℝ (Fin n)` and uniform supremum norm -/

section FuncSupNorm

variable {n : ℕ}

/-- Totalized uniform (`L^∞`) supremum norm
`‖φ‖_∞ = ⨆ x : EuclideanSpace ℝ (Fin n), |φ x|` of a real-valued function on `ℝ^n`. -/
noncomputable def funcSupNorm (φ : EuclideanSpace ℝ (Fin n) → ℝ) : ℝ :=
  ⨆ x : EuclideanSpace ℝ (Fin n), |φ x|

/-- Definitional unfolding of `funcSupNorm`. -/
lemma funcSupNorm_def (φ : EuclideanSpace ℝ (Fin n) → ℝ) :
    funcSupNorm φ = ⨆ x : EuclideanSpace ℝ (Fin n), |φ x| := by
  rfl

/-- The uniform supremum norm of the zero function on `EuclideanSpace ℝ (Fin n)` is `0`. -/
@[simp]
theorem funcSupNorm_zero :
    funcSupNorm (0 : EuclideanSpace ℝ (Fin n) → ℝ) = 0 := by
  simp [funcSupNorm]

/-- Nonnegativity of `funcSupNorm φ` for any function `φ : EuclideanSpace ℝ (Fin n) → ℝ`. -/
theorem funcSupNorm_nonneg (φ : EuclideanSpace ℝ (Fin n) → ℝ) :
    0 ≤ funcSupNorm φ := by
  rw [funcSupNorm_def]
  exact Real.iSup_nonneg fun x ↦ abs_nonneg (φ x)

/-- Negation invariance of `funcSupNorm`: `funcSupNorm (-φ) = funcSupNorm φ`. -/
@[simp]
theorem funcSupNorm_neg (φ : EuclideanSpace ℝ (Fin n) → ℝ) :
    funcSupNorm (-φ) = funcSupNorm φ := by
  simp only [funcSupNorm_def, Pi.neg_apply, abs_neg]

/-- Symmetry of `funcSupNorm` on differences:
`funcSupNorm (φ₁ - φ₂) = funcSupNorm (φ₂ - φ₁)`. -/
theorem funcSupNorm_sub_comm (φ₁ φ₂ : EuclideanSpace ℝ (Fin n) → ℝ) :
    funcSupNorm (φ₁ - φ₂) = funcSupNorm (φ₂ - φ₁) := by
  rw [← funcSupNorm_neg (φ₁ - φ₂), neg_sub]

/-- Upper bound for `funcSupNorm φ`: if `0 ≤ C` and `|φ x| ≤ C` for all
`x : EuclideanSpace ℝ (Fin n)`, then `funcSupNorm φ ≤ C`. -/
theorem funcSupNorm_le {φ : EuclideanSpace ℝ (Fin n) → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ x : EuclideanSpace ℝ (Fin n), |φ x| ≤ C) :
    funcSupNorm φ ≤ C := by
  rw [funcSupNorm_def]
  exact Real.iSup_le h hC

/-- Upper bound for `funcSupNorm (φ₁ - φ₂)`: if `0 ≤ C` and `|φ₁ x - φ₂ x| ≤ C` for all
`x : EuclideanSpace ℝ (Fin n)`, then `funcSupNorm (φ₁ - φ₂) ≤ C`. -/
theorem funcSupNorm_sub_le {φ₁ φ₂ : EuclideanSpace ℝ (Fin n) → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ x : EuclideanSpace ℝ (Fin n), |φ₁ x - φ₂ x| ≤ C) :
    funcSupNorm (φ₁ - φ₂) ≤ C :=
  funcSupNorm_le hC h

/-- Pointwise bound `|φ x| ≤ funcSupNorm φ` for any bounded function
`φ : EuclideanSpace ℝ (Fin n) → ℝ` (`∃ C : ℝ, ∀ x, |φ x| ≤ C`). -/
theorem abs_apply_le_funcSupNorm {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    (h : ∃ C : ℝ, ∀ x : EuclideanSpace ℝ (Fin n), |φ x| ≤ C)
    (x : EuclideanSpace ℝ (Fin n)) :
    |φ x| ≤ funcSupNorm φ := by
  rcases h with ⟨C, hC⟩
  exact le_ciSup ⟨C, by rintro _ ⟨y, rfl⟩; exact hC y⟩ x

/-- Pointwise difference bound `|φ₁ x - φ₂ x| ≤ funcSupNorm (φ₁ - φ₂)` whenever `φ₁ - φ₂` is
bounded on `EuclideanSpace ℝ (Fin n)`. -/
theorem abs_sub_le_funcSupNorm_sub {φ₁ φ₂ : EuclideanSpace ℝ (Fin n) → ℝ}
    (h : ∃ C : ℝ, ∀ x : EuclideanSpace ℝ (Fin n), |φ₁ x - φ₂ x| ≤ C)
    (x : EuclideanSpace ℝ (Fin n)) :
    |φ₁ x - φ₂ x| ≤ funcSupNorm (φ₁ - φ₂) :=
  abs_apply_le_funcSupNorm h x

/-- If `φ₁` and `φ₂` are each bounded on `EuclideanSpace ℝ (Fin n)`, then their difference
`φ₁ - φ₂` is bounded. -/
theorem bounded_sub_of_bounded {φ₁ φ₂ : EuclideanSpace ℝ (Fin n) → ℝ}
    (h₁ : ∃ C : ℝ, ∀ x : EuclideanSpace ℝ (Fin n), |φ₁ x| ≤ C)
    (h₂ : ∃ C : ℝ, ∀ x : EuclideanSpace ℝ (Fin n), |φ₂ x| ≤ C) :
    ∃ C : ℝ, ∀ x : EuclideanSpace ℝ (Fin n), |φ₁ x - φ₂ x| ≤ C := by
  rcases h₁ with ⟨C₁, hC₁⟩
  rcases h₂ with ⟨C₂, hC₂⟩
  exact ⟨C₁ + C₂, fun x ↦ (abs_sub (φ₁ x) (φ₂ x)).trans (add_le_add (hC₁ x) (hC₂ x))⟩

/-- Triangle inequality for `funcSupNorm` on bounded functions
`φ₁, φ₂ : EuclideanSpace ℝ (Fin n) → ℝ`. -/
theorem funcSupNorm_add_le {φ₁ φ₂ : EuclideanSpace ℝ (Fin n) → ℝ}
    (h₁ : ∃ C : ℝ, ∀ x : EuclideanSpace ℝ (Fin n), |φ₁ x| ≤ C)
    (h₂ : ∃ C : ℝ, ∀ x : EuclideanSpace ℝ (Fin n), |φ₂ x| ≤ C) :
    funcSupNorm (φ₁ + φ₂) ≤ funcSupNorm φ₁ + funcSupNorm φ₂ := by
  refine funcSupNorm_le (add_nonneg (funcSupNorm_nonneg φ₁) (funcSupNorm_nonneg φ₂)) fun x ↦ ?_
  calc
    |(φ₁ + φ₂) x| = |φ₁ x + φ₂ x| := rfl
    _ ≤ |φ₁ x| + |φ₂ x| := abs_add_le (φ₁ x) (φ₂ x)
    _ ≤ funcSupNorm φ₁ + funcSupNorm φ₂ :=
      add_le_add (abs_apply_le_funcSupNorm h₁ x) (abs_apply_le_funcSupNorm h₂ x)

/-- On a constant function `Function.const (EuclideanSpace ℝ (Fin n)) c`, `funcSupNorm` equals
`|c|`. -/
@[simp]
theorem funcSupNorm_const (c : ℝ) :
    funcSupNorm (Function.const (EuclideanSpace ℝ (Fin n)) c) = |c| := by
  simp [funcSupNorm]

/-- Every `φ : (EuclideanSpace ℝ (Fin n)) →ᵇ ℝ` is uniformly bounded by `‖φ‖`. -/
theorem bcf_exists_abs_le (φ : (EuclideanSpace ℝ (Fin n)) →ᵇ ℝ) :
    ∃ C : ℝ, ∀ x : EuclideanSpace ℝ (Fin n), |φ x| ≤ C :=
  ⟨‖φ‖, fun x ↦ by simpa only [Real.norm_eq_abs] using φ.norm_coe_le_norm x⟩

/-- Compatibility of `funcSupNorm` with the norm on
`BoundedContinuousFunction (EuclideanSpace ℝ (Fin n)) ℝ`: `funcSupNorm φ = ‖φ‖`. -/
@[simp]
theorem funcSupNorm_bcf_eq_norm (φ : (EuclideanSpace ℝ (Fin n)) →ᵇ ℝ) :
    funcSupNorm (φ : EuclideanSpace ℝ (Fin n) → ℝ) = ‖φ‖ := by
  simp [funcSupNorm, BoundedContinuousFunction.norm_eq_iSup_norm]

/-- Compatibility of `funcSupNorm` on differences of bounded continuous functions:
`funcSupNorm (⇑φ₁ - ⇑φ₂) = ‖φ₁ - φ₂‖`. -/
@[simp]
theorem funcSupNorm_bcf_sub_eq_norm (φ₁ φ₂ : (EuclideanSpace ℝ (Fin n)) →ᵇ ℝ) :
    funcSupNorm ((φ₁ : EuclideanSpace ℝ (Fin n) → ℝ) - (φ₂ : EuclideanSpace ℝ (Fin n) → ℝ)) =
      ‖φ₁ - φ₂‖ := by
  change funcSupNorm ((φ₁ - φ₂ : (EuclideanSpace ℝ (Fin n)) →ᵇ ℝ) :
    EuclideanSpace ℝ (Fin n) → ℝ) = ‖φ₁ - φ₂‖
  exact funcSupNorm_bcf_eq_norm (φ₁ - φ₂)

end FuncSupNorm

/-! ### Gaussian kernel `G`, Laplacian of Gaussian `ΔG`, and second partial derivatives -/

section Kernels

variable {n : ℕ}

/-- The unnormalized `n`-dimensional Gaussian kernel
`G(x) = exp (- (∑ i : Fin n, (x i) ^ 2) / (2 * σ ^ 2))` on `EuclideanSpace ℝ (Fin n)`. -/
noncomputable def gaussianKernel (σ : ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  Real.exp (-(∑ i : Fin n, (x i) ^ 2) / (2 * σ ^ 2))

/-- Definitional unfolding of `gaussianKernel`. -/
lemma gaussianKernel_def (σ : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    gaussianKernel σ x = Real.exp (-(∑ i : Fin n, (x i) ^ 2) / (2 * σ ^ 2)) := by
  rfl

/-- Representation of `gaussianKernel` in terms of the squared Euclidean norm `‖x‖ ^ 2`. -/
theorem gaussianKernel_eq_exp_norm_sq (σ : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    gaussianKernel σ x = Real.exp (-‖x‖ ^ 2 / (2 * σ ^ 2)) := by
  rw [gaussianKernel_def, EuclideanSpace.real_norm_sq_eq]

/-- Product factorization of the `n`-dimensional Gaussian kernel into `1`-dimensional coordinate
Gaussians: `gaussianKernel σ x = ∏ i : Fin n, exp (- (x i) ^ 2 / (2 * σ ^ 2))`. -/
theorem gaussianKernel_eq_prod (σ : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    gaussianKernel σ x = ∏ i : Fin n, Real.exp (-(x i) ^ 2 / (2 * σ ^ 2)) := by
  rw [gaussianKernel_def, ← Real.exp_sum]
  congr 1
  rw [← Finset.sum_div, Finset.sum_neg_distrib]

/-- Strict positivity of `gaussianKernel σ x` at every point `x : EuclideanSpace ℝ (Fin n)`. -/
theorem gaussianKernel_pos (σ : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    0 < gaussianKernel σ x :=
  Real.exp_pos _

/-- Nonnegativity of `gaussianKernel σ x` at every point `x : EuclideanSpace ℝ (Fin n)`. -/
theorem gaussianKernel_nonneg (σ : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    0 ≤ gaussianKernel σ x :=
  (gaussianKernel_pos σ x).le

/-- Upper bound `gaussianKernel σ x ≤ 1` for every `x : EuclideanSpace ℝ (Fin n)`. -/
theorem gaussianKernel_le_one (σ : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    gaussianKernel σ x ≤ 1 := by
  rw [gaussianKernel_eq_exp_norm_sq]
  exact Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _))
    (by positivity))

/-- Absolute value of `gaussianKernel σ x` equals `gaussianKernel σ x`. -/
@[simp]
theorem abs_gaussianKernel (σ : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    |gaussianKernel σ x| = gaussianKernel σ x :=
  abs_of_pos (gaussianKernel_pos σ x)

/-- At the origin `0 : EuclideanSpace ℝ (Fin n)`, `gaussianKernel σ 0 = 1`. -/
@[simp]
theorem gaussianKernel_zero (σ : ℝ) :
    gaussianKernel σ (0 : EuclideanSpace ℝ (Fin n)) = 1 := by
  simp [gaussianKernel]

/-- Reflection symmetry of `gaussianKernel`: `gaussianKernel σ (-x) = gaussianKernel σ x`. -/
@[simp]
theorem gaussianKernel_neg (σ : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    gaussianKernel σ (-x) = gaussianKernel σ x := by
  rw [gaussianKernel_eq_exp_norm_sq, gaussianKernel_eq_exp_norm_sq, norm_neg]

/-- Continuity of `gaussianKernel σ : EuclideanSpace ℝ (Fin n) → ℝ`. -/
@[fun_prop]
theorem continuous_gaussianKernel (σ : ℝ) :
    Continuous (gaussianKernel (n := n) σ) := by
  have h : gaussianKernel (n := n) σ =
      fun x : EuclideanSpace ℝ (Fin n) ↦ Real.exp (-‖x‖ ^ 2 / (2 * σ ^ 2)) :=
    funext (gaussianKernel_eq_exp_norm_sq σ)
  rw [h]
  fun_prop

/-- The Laplacian of Gaussian (LoG) kernel
`ΔG(x) = ((∑ i : Fin n, (x i) ^ 2 - n * σ ^ 2) / σ ^ 4) * G(x)` on
`EuclideanSpace ℝ (Fin n)`. -/
noncomputable def laplacianGaussianKernel (σ : ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ((∑ i : Fin n, (x i) ^ 2 - (n : ℝ) * σ ^ 2) / σ ^ 4) * gaussianKernel σ x

/-- Definitional unfolding of `laplacianGaussianKernel`. -/
lemma laplacianGaussianKernel_def (σ : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    laplacianGaussianKernel σ x =
      ((∑ i : Fin n, (x i) ^ 2 - (n : ℝ) * σ ^ 2) / σ ^ 4) * gaussianKernel σ x := by
  rfl

/-- Representation of `laplacianGaussianKernel` in terms of the squared Euclidean norm `‖x‖ ^ 2`. -/
theorem laplacianGaussianKernel_eq_norm_sq (σ : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    laplacianGaussianKernel σ x =
      ((‖x‖ ^ 2 - (n : ℝ) * σ ^ 2) / σ ^ 4) * gaussianKernel σ x := by
  rw [laplacianGaussianKernel_def, EuclideanSpace.real_norm_sq_eq]

/-- Value of `laplacianGaussianKernel σ` at the origin `0 : EuclideanSpace ℝ (Fin n)`. -/
@[simp]
theorem laplacianGaussianKernel_zero (σ : ℝ) :
    laplacianGaussianKernel σ (0 : EuclideanSpace ℝ (Fin n)) =
      -((n : ℝ) * σ ^ 2) / σ ^ 4 := by
  simp [laplacianGaussianKernel, neg_div]

/-- Reflection symmetry of `laplacianGaussianKernel`:
`laplacianGaussianKernel σ (-x) = laplacianGaussianKernel σ x`. -/
@[simp]
theorem laplacianGaussianKernel_neg (σ : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    laplacianGaussianKernel σ (-x) = laplacianGaussianKernel σ x := by
  rw [laplacianGaussianKernel_eq_norm_sq, laplacianGaussianKernel_eq_norm_sq, norm_neg,
    gaussianKernel_neg]

/-- Continuity of `laplacianGaussianKernel σ : EuclideanSpace ℝ (Fin n) → ℝ`. -/
@[fun_prop]
theorem continuous_laplacianGaussianKernel (σ : ℝ) :
    Continuous (laplacianGaussianKernel (n := n) σ) := by
  have h : laplacianGaussianKernel (n := n) σ =
      fun x : EuclideanSpace ℝ (Fin n) ↦
        ((‖x‖ ^ 2 - (n : ℝ) * σ ^ 2) / σ ^ 4) * gaussianKernel σ x :=
    funext (laplacianGaussianKernel_eq_norm_sq σ)
  rw [h]
  fun_prop

/-- Coordinate line slice `t ↦ WithLp.toLp 2 (Function.update x.ofLp i t)` in
`EuclideanSpace ℝ (Fin n)` replacing the `i`-th coordinate of `x` by `t : ℝ`. -/
def coordSlice (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) (t : ℝ) :
    EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (Function.update x.ofLp i t)

/-- Definitional unfolding of `coordSlice`. -/
lemma coordSlice_def (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) (t : ℝ) :
    coordSlice x i t = WithLp.toLp 2 (Function.update x.ofLp i t) := by
  rfl

/-- Evaluation of `coordSlice x i t` at the updated coordinate `i`. -/
@[simp, grind =]
lemma coordSlice_apply_same (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) (t : ℝ) :
    coordSlice x i t i = t := by
  change Function.update x.ofLp i t i = t
  exact Function.update_self i t x.ofLp

/-- Evaluation of `coordSlice x i t` at a coordinate `j ≠ i`. -/
@[simp]
lemma coordSlice_apply_of_ne (x : EuclideanSpace ℝ (Fin n)) {i j : Fin n} (t : ℝ) (h : j ≠ i) :
    coordSlice x i t j = x j := by
  change Function.update x.ofLp i t j = x.ofLp j
  exact Function.update_of_ne h t x.ofLp

/-- At `t = x i`, `coordSlice x i (x i)` recovers `x`. -/
@[simp, grind =]
lemma coordSlice_self (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    coordSlice x i (x i) = x := by
  ext j
  by_cases h : j = i
  · subst h; exact coordSlice_apply_same x j (x j)
  · exact coordSlice_apply_of_ne x (x i) h

private lemma sum_sq_coordSlice (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) (t : ℝ) :
    (∑ j : Fin n, (coordSlice x i t j) ^ 2) =
      t ^ 2 + ∑ j ∈ Finset.univ.erase i, (x j) ^ 2 := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), coordSlice_apply_same]
  congr 1
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [coordSlice_apply_of_ne x t (Finset.ne_of_mem_erase hj)]

/-- First partial derivative of `gaussianKernel σ` along coordinate `i : Fin n` at parameter `t`:
`d/dt G(coordSlice x i t) = (-t / σ ^ 2) * G(coordSlice x i t)` for `σ ≠ 0`. -/
theorem hasDerivAt_gaussianKernel_coordSlice {σ : ℝ} (hσ : σ ≠ 0)
    (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) (t : ℝ) :
    HasDerivAt (fun s ↦ gaussianKernel σ (coordSlice x i s))
      ((-t / σ ^ 2) * gaussianKernel σ (coordSlice x i t)) t := by
  let R : ℝ := ∑ j ∈ Finset.univ.erase i, (x j) ^ 2
  have hfun : (fun s ↦ gaussianKernel σ (coordSlice x i s)) =
      fun s ↦ Real.exp (-(s ^ 2 + R) / (2 * σ ^ 2)) := by
    ext s
    simp only [gaussianKernel_def, sum_sq_coordSlice, R]
  rw [hfun]
  have hinner : HasDerivAt (fun s : ℝ ↦ -(s ^ 2 + R) / (2 * σ ^ 2)) (-t / σ ^ 2) t := by
    convert (((hasDerivAt_pow 2 t).add_const R).neg.div_const (2 * σ ^ 2)) using 1
    field_simp
    ring
  convert hinner.exp using 1
  rw [gaussianKernel_def, sum_sq_coordSlice]
  ring

/-- Formula for the first coordinate derivative
`deriv (fun s ↦ gaussianKernel σ (coordSlice x i s)) t` when `σ ≠ 0`. -/
theorem deriv_gaussianKernel_coordSlice {σ : ℝ} (hσ : σ ≠ 0)
    (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) (t : ℝ) :
    deriv (fun s ↦ gaussianKernel σ (coordSlice x i s)) t =
      (-t / σ ^ 2) * gaussianKernel σ (coordSlice x i t) :=
  (hasDerivAt_gaussianKernel_coordSlice hσ x i t).deriv

/-- Second partial derivative of `gaussianKernel σ` along coordinate `i : Fin n` at parameter `t`
for `σ ≠ 0`. -/
theorem hasDerivAt_deriv_gaussianKernel_coordSlice {σ : ℝ} (hσ : σ ≠ 0)
    (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) (t : ℝ) :
    HasDerivAt (fun s ↦ deriv (fun u ↦ gaussianKernel σ (coordSlice x i u)) s)
      (((t ^ 2 - σ ^ 2) / σ ^ 4) * gaussianKernel σ (coordSlice x i t)) t := by
  have hfun : (fun s ↦ deriv (fun u ↦ gaussianKernel σ (coordSlice x i u)) s) =
      fun s ↦ (-s / σ ^ 2) * gaussianKernel σ (coordSlice x i s) := by
    ext s
    exact deriv_gaussianKernel_coordSlice hσ x i s
  rw [hfun]
  have h1 : HasDerivAt (fun s : ℝ ↦ -s / σ ^ 2) (-1 / σ ^ 2) t :=
    (hasDerivAt_id' t).neg.div_const (σ ^ 2)
  have h2 := hasDerivAt_gaussianKernel_coordSlice hσ x i t
  convert h1.mul h2 using 1
  field_simp
  ring

/-- Second partial derivative of `gaussianKernel σ` along coordinate `i : Fin n` evaluated at `x`:
`∂²G/∂x_i² (x) = (((x i) ^ 2 - σ ^ 2) / σ ^ 4) * G(x)` for `σ ≠ 0`. -/
theorem secondPartial_gaussianKernel_eq {σ : ℝ} (hσ : σ ≠ 0)
    (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    deriv (fun s ↦ deriv (fun t ↦ gaussianKernel σ (coordSlice x i t)) s) (x i) =
      (((x i) ^ 2 - σ ^ 2) / σ ^ 4) * gaussianKernel σ x := by
  simpa only [coordSlice_self] using
    (hasDerivAt_deriv_gaussianKernel_coordSlice hσ x i (x i)).deriv

/-- Differential identity for the Laplacian of Gaussian kernel: summing the second partial
derivatives of `gaussianKernel σ` over all coordinates `i : Fin n` yields
`laplacianGaussianKernel σ x`. -/
theorem sum_secondPartial_gaussianKernel_eq_laplacianGaussianKernel {σ : ℝ} (hσ : σ ≠ 0)
    (x : EuclideanSpace ℝ (Fin n)) :
    (∑ i : Fin n,
      deriv (fun s ↦ deriv (fun t ↦ gaussianKernel σ (coordSlice x i t)) s) (x i)) =
      laplacianGaussianKernel σ x := by
  simp_rw [secondPartial_gaussianKernel_eq hσ x, ← Finset.sum_mul, ← Finset.sum_div,
    Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    laplacianGaussianKernel_def]

end Kernels

/-! ### Multi-dimensional Gaussian, second-moment, and Laplacian-of-Gaussian integrals -/

section GaussianIntegrals

variable {n : ℕ}

/-- Integrability of the `1`-dimensional Gaussian `t ↦ exp (- t ^ 2 / (2 * σ ^ 2))` on `ℝ` for
`0 < σ`. -/
theorem integrable_exp_neg_sq_div_two_sq {σ : ℝ} (hσ : 0 < σ) :
    Integrable (fun t : ℝ ↦ Real.exp (-t ^ 2 / (2 * σ ^ 2))) := by
  have hb : 0 < (2 * σ ^ 2)⁻¹ := by positivity
  have h := integrable_exp_neg_mul_sq hb
  refine h.congr (Filter.Eventually.of_forall fun t ↦ ?_)
  dsimp only
  ring_nf

/-- Evaluation of the `1`-dimensional Gaussian integral on `ℝ` for `0 < σ`:
`∫ t : ℝ, exp (- t ^ 2 / (2 * σ ^ 2)) = √(2 * π * σ ^ 2)`. -/
theorem integral_exp_neg_sq_div_two_sq {σ : ℝ} (hσ : 0 < σ) :
    (∫ t : ℝ, Real.exp (-t ^ 2 / (2 * σ ^ 2))) = √(2 * Real.pi * σ ^ 2) := by
  have heq : (fun t : ℝ ↦ Real.exp (-t ^ 2 / (2 * σ ^ 2))) =
      fun t : ℝ ↦ Real.exp (-(2 * σ ^ 2)⁻¹ * t ^ 2) := by
    ext t; ring_nf
  rw [heq, integral_gaussian ((2 * σ ^ 2)⁻¹)]
  congr 1
  field_simp

/-- Integrability of the `1`-dimensional second-moment Gaussian
`t ↦ t ^ 2 * exp (- t ^ 2 / (2 * σ ^ 2))` on `ℝ` for `0 < σ`. -/
theorem integrable_sq_mul_exp_neg_sq_div_two_sq {σ : ℝ} (hσ : 0 < σ) :
    Integrable (fun t : ℝ ↦ t ^ 2 * Real.exp (-t ^ 2 / (2 * σ ^ 2))) := by
  have hb : 0 < (2 * σ ^ 2)⁻¹ := by positivity
  have h := integrable_rpow_mul_exp_neg_mul_sq hb (s := 2) (by norm_num)
  refine h.congr (Filter.Eventually.of_forall fun t ↦ ?_)
  dsimp only
  rw [Real.rpow_two]
  ring_nf

/-- Evaluation of the `1`-dimensional second-moment Gaussian integral on `ℝ` for `0 < σ`:
`∫ t : ℝ, t ^ 2 * exp (- t ^ 2 / (2 * σ ^ 2)) = σ ^ 2 * √(2 * π * σ ^ 2)`. -/
theorem integral_sq_mul_exp_neg_sq_div_two_sq {σ : ℝ} (hσ : 0 < σ) :
    (∫ t : ℝ, t ^ 2 * Real.exp (-t ^ 2 / (2 * σ ^ 2))) =
      σ ^ 2 * √(2 * Real.pi * σ ^ 2) := by
  let v : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩
  have hv : v ≠ 0 := by
    intro h
    exact pow_ne_zero 2 hσ.ne' (congrArg NNReal.toReal h)
  have hvar : ProbabilityTheory.variance (fun x : ℝ ↦ x)
      (ProbabilityTheory.gaussianReal 0 v) = σ ^ 2 :=
    ProbabilityTheory.variance_fun_id_gaussianReal (μ := 0) (v := v)
  rw [ProbabilityTheory.variance_eq_integral measurable_id'.aemeasurable,
    ProbabilityTheory.integral_id_gaussianReal] at hvar
  simp only [sub_zero, ProbabilityTheory.integral_gaussianReal_eq_integral_smul hv,
    ProbabilityTheory.gaussianPDFReal, smul_eq_mul] at hvar
  change (∫ x : ℝ, (√(2 * Real.pi * σ ^ 2))⁻¹ * Real.exp (-x ^ 2 / (2 * σ ^ 2)) * x ^ 2) =
    σ ^ 2 at hvar
  have hmul :
      (fun x : ℝ ↦ (√(2 * Real.pi * σ ^ 2))⁻¹ * Real.exp (-x ^ 2 / (2 * σ ^ 2)) * x ^ 2) =
      fun x : ℝ ↦ (√(2 * Real.pi * σ ^ 2))⁻¹ * (x ^ 2 * Real.exp (-x ^ 2 / (2 * σ ^ 2))) := by
    ext x; ring
  rw [hmul, integral_const_mul] at hvar
  have hsqrt : √(2 * Real.pi * σ ^ 2) ≠ 0 := by positivity
  calc
    (∫ t : ℝ, t ^ 2 * Real.exp (-t ^ 2 / (2 * σ ^ 2))) =
        √(2 * Real.pi * σ ^ 2) *
          ((√(2 * Real.pi * σ ^ 2))⁻¹ *
            ∫ t : ℝ, t ^ 2 * Real.exp (-t ^ 2 / (2 * σ ^ 2))) := by
      rw [← mul_assoc, mul_inv_cancel₀ hsqrt, one_mul]
    _ = σ ^ 2 * √(2 * Real.pi * σ ^ 2) := by
      rw [hvar, mul_comm]

/-- Integrability of the `n`-dimensional Gaussian kernel `gaussianKernel σ` on
`EuclideanSpace ℝ (Fin n)` for `0 < σ`. -/
theorem integrable_gaussianKernel {σ : ℝ} (hσ : 0 < σ) :
    Integrable (gaussianKernel (n := n) σ) := by
  rw [← (PiLp.volume_preserving_toLp (Fin n)).integrable_comp_emb
    (MeasurableEquiv.toLp 2 (Fin n → ℝ)).measurableEmbedding]
  have hcomp :
      gaussianKernel σ ∘ WithLp.toLp 2 =
        fun x : Fin n → ℝ ↦ ∏ i : Fin n, Real.exp (-(x i) ^ 2 / (2 * σ ^ 2)) := by
    ext x
    exact gaussianKernel_eq_prod σ (WithLp.toLp 2 x)
  rw [hcomp]
  exact Integrable.fintype_prod
    (f := fun (_ : Fin n) (t : ℝ) ↦ Real.exp (-t ^ 2 / (2 * σ ^ 2)))
    (μ := fun _ ↦ volume) (fun _ ↦ integrable_exp_neg_sq_div_two_sq hσ)

/-- Closed-form `n`-dimensional Gaussian integral on `EuclideanSpace ℝ (Fin n)` for `0 < σ`:
`∫ α : EuclideanSpace ℝ (Fin n), gaussianKernel σ α = (2 * π * σ ^ 2) ^ (n / 2)`. -/
theorem integral_gaussianKernel {σ : ℝ} (hσ : 0 < σ) :
    (∫ α : EuclideanSpace ℝ (Fin n), gaussianKernel σ α) =
      (2 * Real.pi * σ ^ 2) ^ ((n : ℝ) / 2) := by
  rw [← (PiLp.volume_preserving_toLp (Fin n)).integral_comp
    (MeasurableEquiv.toLp 2 (Fin n → ℝ)).measurableEmbedding]
  simp_rw [gaussianKernel_eq_prod]
  change (∫ x : Fin n → ℝ, ∏ i : Fin n, Real.exp (-(x i) ^ 2 / (2 * σ ^ 2))) =
    (2 * Real.pi * σ ^ 2) ^ ((n : ℝ) / 2)
  rw [integral_fintype_prod_volume_eq_pow (fun t : ℝ ↦ Real.exp (-t ^ 2 / (2 * σ ^ 2))),
    Fintype.card_fin, integral_exp_neg_sq_div_two_sq hσ, Real.sqrt_eq_rpow, ← Real.rpow_natCast]
  rw [← Real.rpow_mul (by positivity)]
  ring_nf

/-- Because `gaussianKernel σ` is everywhere positive, the integral of `|gaussianKernel σ α|` on
`EuclideanSpace ℝ (Fin n)` equals `(2 * π * σ ^ 2) ^ (n / 2)` for `0 < σ`. -/
theorem integral_abs_gaussianKernel {σ : ℝ} (hσ : 0 < σ) :
    (∫ α : EuclideanSpace ℝ (Fin n), |gaussianKernel σ α|) =
      (2 * Real.pi * σ ^ 2) ^ ((n : ℝ) / 2) := by
  simp_rw [abs_gaussianKernel]
  exact integral_gaussianKernel hσ

private lemma coord_sq_mul_gaussianKernel_eq_prod (σ : ℝ) (j : Fin n)
    (α : EuclideanSpace ℝ (Fin n)) :
    (α j) ^ 2 * gaussianKernel σ α =
      ∏ i : Fin n,
        ((if i = j then (α i) ^ 2 else 1) * Real.exp (-(α i) ^ 2 / (2 * σ ^ 2))) := by
  rw [Finset.prod_mul_distrib, ← gaussianKernel_eq_prod]
  congr 1
  simp only [Finset.prod_ite_eq', Finset.mem_univ, ↓reduceIte]

/-- Integrability of the single-coordinate second moment
`α ↦ (α j) ^ 2 * gaussianKernel σ α` on `EuclideanSpace ℝ (Fin n)` for `0 < σ`. -/
theorem integrable_coord_sq_mul_gaussianKernel {σ : ℝ} (hσ : 0 < σ) (j : Fin n) :
    Integrable (fun α : EuclideanSpace ℝ (Fin n) ↦ (α j) ^ 2 * gaussianKernel σ α) := by
  rw [← (PiLp.volume_preserving_toLp (Fin n)).integrable_comp_emb
    (MeasurableEquiv.toLp 2 (Fin n → ℝ)).measurableEmbedding]
  have hcomp :
      ((fun α : EuclideanSpace ℝ (Fin n) ↦ (α j) ^ 2 * gaussianKernel σ α) ∘ WithLp.toLp 2) =
        fun x : Fin n → ℝ ↦
          ∏ i : Fin n,
            ((if i = j then (x i) ^ 2 else 1) * Real.exp (-(x i) ^ 2 / (2 * σ ^ 2))) := by
    ext x
    exact coord_sq_mul_gaussianKernel_eq_prod σ j (WithLp.toLp 2 x)
  rw [hcomp]
  refine Integrable.fintype_prod
    (f := fun (i : Fin n) (t : ℝ) ↦
      (if i = j then t ^ 2 else 1) * Real.exp (-t ^ 2 / (2 * σ ^ 2)))
    (μ := fun _ ↦ volume) fun i ↦ ?_
  by_cases hij : i = j
  · simp only [hij, ↓reduceIte]
    exact integrable_sq_mul_exp_neg_sq_div_two_sq hσ
  · simp only [hij, ↓reduceIte, one_mul]
    exact integrable_exp_neg_sq_div_two_sq hσ

/-- Single-coordinate second-moment Gaussian integral on `EuclideanSpace ℝ (Fin n)` for `0 < σ`:
`∫ α, (α j) ^ 2 * gaussianKernel σ α = σ ^ 2 * (2 * π * σ ^ 2) ^ (n / 2)`. -/
theorem integral_coord_sq_mul_gaussianKernel {σ : ℝ} (hσ : 0 < σ) (j : Fin n) :
    (∫ α : EuclideanSpace ℝ (Fin n), (α j) ^ 2 * gaussianKernel σ α) =
      σ ^ 2 * (2 * Real.pi * σ ^ 2) ^ ((n : ℝ) / 2) := by
  rw [← (PiLp.volume_preserving_toLp (Fin n)).integral_comp
    (MeasurableEquiv.toLp 2 (Fin n → ℝ)).measurableEmbedding]
  have hcomp :
      (∫ x : Fin n → ℝ, (WithLp.toLp 2 x j) ^ 2 * gaussianKernel σ (WithLp.toLp 2 x)) =
      ∫ x : Fin n → ℝ,
        ∏ i : Fin n,
          ((if i = j then (x i) ^ 2 else 1) * Real.exp (-(x i) ^ 2 / (2 * σ ^ 2))) := by
    congr 1 with x
    exact coord_sq_mul_gaussianKernel_eq_prod σ j (WithLp.toLp 2 x)
  rw [hcomp, integral_fintype_prod_volume_eq_prod
    (fun (i : Fin n) (t : ℝ) ↦
      (if i = j then t ^ 2 else 1) * Real.exp (-t ^ 2 / (2 * σ ^ 2)))]
  have hfactor :
      (∏ i : Fin n,
        ∫ t : ℝ, (if i = j then t ^ 2 else 1) * Real.exp (-t ^ 2 / (2 * σ ^ 2))) =
      ∏ i : Fin n, ((if i = j then σ ^ 2 else 1) * √(2 * Real.pi * σ ^ 2)) := by
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    by_cases hij : i = j
    · simp only [hij, ↓reduceIte]
      exact integral_sq_mul_exp_neg_sq_div_two_sq hσ
    · simp only [hij, ↓reduceIte, one_mul]
      exact integral_exp_neg_sq_div_two_sq hσ
  rw [hfactor, Finset.prod_mul_distrib]
  simp only [Finset.prod_ite_eq', Finset.mem_univ, ↓reduceIte, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin]
  congr 1
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
  ring_nf

/-- Integrability of the radial second-moment Gaussian
`α ↦ (∑ i : Fin n, (α i) ^ 2) * gaussianKernel σ α` on `EuclideanSpace ℝ (Fin n)` for `0 < σ`. -/
theorem integrable_norm_sq_mul_gaussianKernel {σ : ℝ} (hσ : 0 < σ) :
    Integrable (fun α : EuclideanSpace ℝ (Fin n) ↦
      (∑ i : Fin n, (α i) ^ 2) * gaussianKernel σ α) := by
  simp_rw [Finset.sum_mul]
  exact integrable_finsetSum Finset.univ fun i _ ↦ integrable_coord_sq_mul_gaussianKernel hσ i

/-- Closed-form radial second-moment Gaussian integral on `EuclideanSpace ℝ (Fin n)` for `0 < σ`:
`∫ α, (∑ i : Fin n, (α i) ^ 2) * gaussianKernel σ α = n * σ ^ 2 * (2 * π * σ ^ 2) ^ (n / 2)`. -/
theorem integral_norm_sq_mul_gaussianKernel {σ : ℝ} (hσ : 0 < σ) :
    (∫ α : EuclideanSpace ℝ (Fin n), (∑ i : Fin n, (α i) ^ 2) * gaussianKernel σ α) =
      (n : ℝ) * σ ^ 2 * (2 * Real.pi * σ ^ 2) ^ ((n : ℝ) / 2) := by
  simp_rw [Finset.sum_mul]
  rw [integral_finsetSum Finset.univ fun i _ ↦ integrable_coord_sq_mul_gaussianKernel hσ i]
  simp_rw [integral_coord_sq_mul_gaussianKernel hσ]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-- Because `(∑ i : Fin n, (α i) ^ 2) * gaussianKernel σ α ≥ 0`, the integral of its absolute value
equals `n * σ ^ 2 * (2 * π * σ ^ 2) ^ (n / 2)` for `0 < σ`. -/
theorem integral_abs_norm_sq_mul_gaussianKernel {σ : ℝ} (hσ : 0 < σ) :
    (∫ α : EuclideanSpace ℝ (Fin n), |(∑ i : Fin n, (α i) ^ 2) * gaussianKernel σ α|) =
      (n : ℝ) * σ ^ 2 * (2 * Real.pi * σ ^ 2) ^ ((n : ℝ) / 2) := by
  have hnonneg : ∀ α : EuclideanSpace ℝ (Fin n),
      0 ≤ (∑ i : Fin n, (α i) ^ 2) * gaussianKernel σ α :=
    fun α ↦ mul_nonneg (Finset.sum_nonneg fun i _ ↦ sq_nonneg (α i)) (gaussianKernel_nonneg σ α)
  simp_rw [abs_of_nonneg (hnonneg _)]
  exact integral_norm_sq_mul_gaussianKernel hσ

/-- Integrability of the Laplacian of Gaussian kernel `laplacianGaussianKernel σ` on
`EuclideanSpace ℝ (Fin n)` for `0 < σ`. -/
theorem integrable_laplacianGaussianKernel {σ : ℝ} (hσ : 0 < σ) :
    Integrable (laplacianGaussianKernel (n := n) σ) := by
  have hrew : laplacianGaussianKernel (n := n) σ =
      fun α : EuclideanSpace ℝ (Fin n) ↦
        ((∑ i : Fin n, (α i) ^ 2) * gaussianKernel σ α -
          (n : ℝ) * σ ^ 2 * gaussianKernel σ α) / σ ^ 4 := by
    ext α
    rw [laplacianGaussianKernel_def]
    ring
  rw [hrew]
  exact ((integrable_norm_sq_mul_gaussianKernel hσ).sub
    ((integrable_gaussianKernel hσ).const_mul ((n : ℝ) * σ ^ 2))).div_const (σ ^ 4)

/-- The integral of `laplacianGaussianKernel σ` over `EuclideanSpace ℝ (Fin n)` vanishes for
`0 < σ`. -/
theorem integral_laplacianGaussianKernel {σ : ℝ} (hσ : 0 < σ) :
    (∫ α : EuclideanSpace ℝ (Fin n), laplacianGaussianKernel σ α) = 0 := by
  have hrew : (fun α : EuclideanSpace ℝ (Fin n) ↦ laplacianGaussianKernel σ α) =
      fun α : EuclideanSpace ℝ (Fin n) ↦
        ((∑ i : Fin n, (α i) ^ 2) * gaussianKernel σ α -
          (n : ℝ) * σ ^ 2 * gaussianKernel σ α) / σ ^ 4 := by
    ext α
    rw [laplacianGaussianKernel_def]
    ring
  rw [hrew, integral_div, integral_sub (integrable_norm_sq_mul_gaussianKernel hσ)
    ((integrable_gaussianKernel hσ).const_mul ((n : ℝ) * σ ^ 2)),
    integral_const_mul, integral_norm_sq_mul_gaussianKernel hσ, integral_gaussianKernel hσ,
    sub_self, zero_div]

/-- Pointwise triangle-inequality majorant for `|laplacianGaussianKernel σ α|` when `0 < σ`:
`|ΔG(α)| ≤ ((∑ i, (α i) ^ 2) * G(α) + n * σ ^ 2 * G(α)) / σ ^ 4`. -/
theorem abs_laplacianGaussianKernel_le {σ : ℝ} (hσ : 0 < σ) (α : EuclideanSpace ℝ (Fin n)) :
    |laplacianGaussianKernel σ α| ≤
      ((∑ i : Fin n, (α i) ^ 2) * gaussianKernel σ α +
        (n : ℝ) * σ ^ 2 * gaussianKernel σ α) / σ ^ 4 := by
  have hsum : 0 ≤ ∑ i : Fin n, (α i) ^ 2 := Finset.sum_nonneg fun i _ ↦ sq_nonneg (α i)
  have hnσ : 0 ≤ (n : ℝ) * σ ^ 2 := by positivity
  have hσ4 : 0 < σ ^ 4 := by positivity
  rw [laplacianGaussianKernel_def, abs_mul, abs_div, abs_of_pos hσ4, abs_gaussianKernel]
  have habs : |∑ i : Fin n, (α i) ^ 2 - (n : ℝ) * σ ^ 2| ≤
      (∑ i : Fin n, (α i) ^ 2) + (n : ℝ) * σ ^ 2 := by
    calc
      |∑ i : Fin n, (α i) ^ 2 - (n : ℝ) * σ ^ 2| ≤
          |∑ i : Fin n, (α i) ^ 2| + |(n : ℝ) * σ ^ 2| := abs_sub _ _
      _ = (∑ i : Fin n, (α i) ^ 2) + (n : ℝ) * σ ^ 2 := by
        rw [abs_of_nonneg hsum, abs_of_nonneg hnσ]
  calc
    |∑ i : Fin n, (α i) ^ 2 - (n : ℝ) * σ ^ 2| / σ ^ 4 * gaussianKernel σ α ≤
        ((∑ i : Fin n, (α i) ^ 2) + (n : ℝ) * σ ^ 2) / σ ^ 4 * gaussianKernel σ α := by
      gcongr
      exact gaussianKernel_nonneg σ α
    _ = ((∑ i : Fin n, (α i) ^ 2) * gaussianKernel σ α +
          (n : ℝ) * σ ^ 2 * gaussianKernel σ α) / σ ^ 4 := by
      ring

/-- `L^1` upper bound for the Laplacian of Gaussian kernel on `EuclideanSpace ℝ (Fin n)` for
`0 < σ`:
`∫ α, |laplacianGaussianKernel σ α| ≤ 2 * n * (2 * π * σ ^ 2) ^ (n / 2) / σ ^ 2`. -/
theorem integral_abs_laplacianGaussianKernel_le {σ : ℝ} (hσ : 0 < σ) :
    (∫ α : EuclideanSpace ℝ (Fin n), |laplacianGaussianKernel σ α|) ≤
      2 * (n : ℝ) * (2 * Real.pi * σ ^ 2) ^ ((n : ℝ) / 2) / σ ^ 2 := by
  have hint_maj : Integrable (fun α : EuclideanSpace ℝ (Fin n) ↦
      ((∑ i : Fin n, (α i) ^ 2) * gaussianKernel σ α +
        (n : ℝ) * σ ^ 2 * gaussianKernel σ α) / σ ^ 4) :=
    ((integrable_norm_sq_mul_gaussianKernel hσ).add
      ((integrable_gaussianKernel hσ).const_mul ((n : ℝ) * σ ^ 2))).div_const (σ ^ 4)
  refine (integral_mono (integrable_laplacianGaussianKernel hσ).abs hint_maj
    (abs_laplacianGaussianKernel_le hσ)).trans_eq ?_
  rw [integral_div, integral_add (integrable_norm_sq_mul_gaussianKernel hσ)
    ((integrable_gaussianKernel hσ).const_mul ((n : ℝ) * σ ^ 2)),
    integral_const_mul, integral_norm_sq_mul_gaussianKernel hσ, integral_gaussianKernel hσ]
  have hσ0 : σ ≠ 0 := hσ.ne'
  field_simp
  ring

end GaussianIntegrals

end Papers.arxiv_2602_18329
