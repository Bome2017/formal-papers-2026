module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Abhisek Ganguly, Santosh Ansumali, and Sauro Succi, "Kinetic-based regularization: Learning spatial
derivatives and PDE applications", arXiv:2603.06380, https://arxiv.org/abs/2603.06380v1. Original
paper copyright (c) 2026 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2603_06380/README.md. -/

public import PaperLib.NumericalAnalysis.FiniteDifference.NonuniformThreePoint
public import Mathlib.LinearAlgebra.Vandermonde
public import Papers.arxiv_2603_06380.KernelMoments
public import Papers.arxiv_2603_06380.QuadraticModel

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Implicit KBR Derivative Scheme, Non-Singularity, and 2D Extension

Formalization of the implicit kinetic-based regularization (KBR) derivative extraction scheme in 1D
and 2D (`arXiv:2603.06380`, Section 3 and Appendix A.3, Algorithm 3):

1. **1D implicit linear system**: the `3 × 3` moment matrix `implicitMatrix1D`, right-hand side
   `implicitRHS1D`, quadratic moment identity `implicitMatrix1D_mulVec_quadratic`, and exact
   recovery of quadratic coefficients, gradient (`deriv`), and Laplacian (`deriv (deriv)`)
   whenever `(implicitMatrix1D x P PMinus PPlus).det ≠ 0`.
2. **Gaussian KBR non-singularity via Rolle's theorem**: exponential linear independence on a
   strictly monotone 3-point stencil (`exp_vecMul_eq_zero_of_strictMono`), Vandermonde–exponential
   matrix factorization, universal non-singularity `det_gaussianImplicitMatrix1D_ne_zero` for any
   `StrictMono` `3`-point stencil, `0 < θ`, `xTilde`, and `ε ≠ 0`, and a concrete 3-point witness
   with `ε = 1 / 40 = 0.025 * √1` using `existsUnique_lagrangeMultiplier_gaussianKBRWeight`.
3. **Right-hand side ordering discrepancy**: `implicitRHSPaperSwapped` and Gaussian-kernel
   counterexamples (`θ = 1`, `ε = 1 / 40`) showing that swapping the second and third right-hand
   side entries flips the recovered linear slope on `quadratic1D 0 1 0` from `1` to `-1` at
   `x₀ = 1` and corrupts the fitted coefficient vector at unseen `x₀ = 1 / 2`.
4. **2D implicit linear system**: normalized 2D Gaussian KBR weights `gaussianKBRWeight2D`, the
   `6 × 6` moment matrix `implicitMatrix2D`, right-hand side `implicitRHS2D`, quadratic exactness,
   gradient and Hessian recovery matching `b + 2 C x` and `2 C` from `QuadraticModel`, and a
   strictly positive normalized 2D Gaussian 6-point witness `implicitScheme2D_gaussian_witness`.
5. **Equivalence with non-uniform 3-point finite differences and convergence orders**: exact
   coincidence of `implicitGradient1D` and `implicitLaplacian1D` with `nonUniformFD1` and
   `nonUniformFD2` on any 3-point stencil `![x₀ - hMinus, x₀, x₀ + hPlus]` whenever `det ≠ 0`,
   yielding second-order `(M / 6) * (hMinus * hPlus)` and first-order
   `(M / 3) * max hMinus hPlus` convergence bounds for the 1D Gaussian KBR scheme.

## Main declarations

* `Papers.arxiv_2603_06380.implicitMatrix1D`, `Papers.arxiv_2603_06380.implicitMatrix1D_def`,
  `Papers.arxiv_2603_06380.implicitMatrix1D_apply_eq_sum_pow`,
  `Papers.arxiv_2603_06380.implicitRHS1D`, `Papers.arxiv_2603_06380.implicitRHS1D_def`,
  `Papers.arxiv_2603_06380.implicitMatrix1D_mulVec_quadratic`: 1D implicit moment matrix,
  right-hand side, and exact quadratic linear system relation.
* `Papers.arxiv_2603_06380.implicitCoeffs1D`, `Papers.arxiv_2603_06380.implicitCoeffs1D_def`,
  `Papers.arxiv_2603_06380.implicitGradient1D`,
  `Papers.arxiv_2603_06380.implicitGradient1D_def`,
  `Papers.arxiv_2603_06380.implicitLaplacian1D`,
  `Papers.arxiv_2603_06380.implicitLaplacian1D_def`,
  `Papers.arxiv_2603_06380.implicitCoeffs1D_quadratic`,
  `Papers.arxiv_2603_06380.implicitGradient1D_quadratic`,
  `Papers.arxiv_2603_06380.implicitLaplacian1D_quadratic`: 1D implicit solver and exact derivative
  recovery theorems under `det ≠ 0`.
* `Papers.arxiv_2603_06380.exp_vecMul_eq_zero_of_strictMono`,
  `Papers.arxiv_2603_06380.implicitMatrix1D_eq_weightMatrix_mul_vandermonde`,
  `Papers.arxiv_2603_06380.det_gaussianImplicitMatrix1D_ne_zero`,
  `Papers.arxiv_2603_06380.implicitScheme1D_gaussian_witness`: Rolle-based exponential linear
  independence, matrix factorization, universal non-singularity of the Gaussian 3-point implicit
  matrix, and concrete Lagrange-multiplier witness.
* `Papers.arxiv_2603_06380.implicitRHSPaperSwapped`,
  `Papers.arxiv_2603_06380.implicitRHSPaperSwapped_def`,
  `Papers.arxiv_2603_06380.implicitRHSPaperSwapped_counterexample`,
  `Papers.arxiv_2603_06380.implicitRHSPaperSwapped_offCenter_gaussian_counterexample`: swapped
  right-hand side from the display equation and perturbed Gaussian KBR counterexamples.
* `Papers.arxiv_2603_06380.gaussianUnnorm2D`, `Papers.arxiv_2603_06380.gaussianUnnorm2D_def`,
  `Papers.arxiv_2603_06380.gaussianUnnorm2D_eq_gaussianKernel`,
  `Papers.arxiv_2603_06380.gaussianKBRWeight2D`,
  `Papers.arxiv_2603_06380.gaussianKBRWeight2D_def`,
  `Papers.arxiv_2603_06380.gaussianKBRWeight2D_pos`,
  `Papers.arxiv_2603_06380.sum_gaussianKBRWeight2D_eq_one`,
  `Papers.arxiv_2603_06380.implicitMatrix2D`, `Papers.arxiv_2603_06380.implicitMatrix2D_def`,
  `Papers.arxiv_2603_06380.implicitRHS2D`, `Papers.arxiv_2603_06380.implicitRHS2D_def`,
  `Papers.arxiv_2603_06380.implicitMatrix2D_mulVec_quadratic2D`,
  `Papers.arxiv_2603_06380.implicitCoeffs2D`, `Papers.arxiv_2603_06380.implicitCoeffs2D_def`,
  `Papers.arxiv_2603_06380.implicitGradient2D`,
  `Papers.arxiv_2603_06380.implicitGradient2D_def`,
  `Papers.arxiv_2603_06380.implicitHessian2D`, `Papers.arxiv_2603_06380.implicitHessian2D_def`,
  `Papers.arxiv_2603_06380.isSymm_implicitHessian2D`,
  `Papers.arxiv_2603_06380.implicitCoeffs2D_quadratic`,
  `Papers.arxiv_2603_06380.implicitGradient2D_quadratic`,
  `Papers.arxiv_2603_06380.implicitGradient2D_quadratic_eq_gradient`,
  `Papers.arxiv_2603_06380.implicitHessian2D_quadratic`,
  `Papers.arxiv_2603_06380.implicitHessian2D_quadratic_eq_secondPartial`,
  `Papers.arxiv_2603_06380.implicitScheme2D_gaussian_witness`: 2D Gaussian KBR weights,
  2D implicit moment system, exact gradient and Hessian recovery, and strictly positive 6-point
  Gaussian witness.
* `Papers.arxiv_2603_06380.implicitGradient1D_eq_nonUniformFD1`,
  `Papers.arxiv_2603_06380.implicitLaplacian1D_eq_nonUniformFD2`,
  `Papers.arxiv_2603_06380.implicitGradient1D_gaussian_error_le`,
  `Papers.arxiv_2603_06380.implicitLaplacian1D_gaussian_error_le`: equivalence of the 1D
  implicit KBR gradient and Laplacian with non-uniform three-point finite differences
  `nonUniformFD1` and `nonUniformFD2`, and second-order / first-order `C^3` convergence bounds
  for the Gaussian 1D implicit scheme.

## Source correspondence

All references are to `iclr2026_conference.tex`:
* Section 3 (line 150, convergence comparison against non-uniform three-point finite differences):
  `implicitGradient1D_eq_nonUniformFD1`, `implicitLaplacian1D_eq_nonUniformFD2`,
  `implicitGradient1D_gaussian_error_le`, and `implicitLaplacian1D_gaussian_error_le`.
* Appendix A.3 (`\label{asec:implicit}`, lines 485–574):
  `implicitMatrix1D`, `implicitRHS1D`, `implicitCoeffs1D`, `implicitGradient1D`,
  `implicitLaplacian1D`, `det_gaussianImplicitMatrix1D_ne_zero`, and
  `implicitScheme1D_gaussian_witness` (with `ε = 0.025 * √θ = 1 / 40` at `θ = 1`, line 516).
* Appendix A.3 (lines 500–515 vs. lines 542–559): `implicitRHSPaperSwapped`,
  `implicitRHSPaperSwapped_counterexample`, and
  `implicitRHSPaperSwapped_offCenter_gaussian_counterexample`.
* Section 2 and Appendix A.3 (Eqs. (21)–(23),
  lines 590–616): `gaussianKBRWeight2D`, `implicitMatrix2D`, `implicitRHS2D`,
  `implicitCoeffs2D`, `implicitGradient2D`, `implicitHessian2D`, and
  `implicitScheme2D_gaussian_witness`.

## Formalization notes

In Appendix A.3 of `iclr2026_conference.tex` (lines 500–515), rows
2 and 3 of the displayed matrix `A` use `ξ̃⁻` and `ξ̃⁺` respectively, whereas the displayed
right-hand side vector `B` in lines 512–514 lists `[φ̂(x₀), φ̂⁺(x₀), φ̂⁻(x₀)]ᵀ` in transposed order.
Algorithm 3 (lines 542–559) uses `[φ̂(x), φ̂⁻(x), φ̂⁺(x)]ᵀ`, which agrees with the row ordering
of `A`. Both `implicitRHS1D` (consistent) and `implicitRHSPaperSwapped` (lines 512–514) are
formalized here, with `implicitRHSPaperSwapped_counterexample` and
`implicitRHSPaperSwapped_offCenter_gaussian_counterexample` refuting the swapped RHS using
perturbed positive Gaussian KBR weights.
-/

@[expose] public section

open scoped Matrix

namespace Papers.arxiv_2603_06380

private lemma inv_mulVec_cancel_of_det_ne_zero {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hdet : A.det ≠ 0) (v : n → ℝ) :
    A⁻¹ *ᵥ (A *ᵥ v) = v := by
  rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul A (isUnit_iff_ne_zero.mpr hdet),
    Matrix.one_mulVec]

/-! ### 1. 1D Implicit Linear System (Appendix A.3, Algorithm 3) -/

section Implicit1D

/-- Implicit 1D KBR moment matrix `A` with rows corresponding to weights `P`, `PMinus`, `PPlus`
and columns storing zeroth, first, and second stencil moments `(∑ Wᵢ, ∑ xᵢ Wᵢ, ∑ xᵢ² Wᵢ)`. -/
def implicitMatrix1D {ι : Type*} [Fintype ι] (x P PMinus PPlus : ι → ℝ) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun k j ↦
    let W : ι → ℝ := if k = 0 then P else if k = 1 then PMinus else PPlus
    if j = 0 then ∑ i, W i else if j = 1 then ∑ i, x i * W i else ∑ i, x i ^ 2 * W i

/-- Definitional expansion of `implicitMatrix1D`. -/
theorem implicitMatrix1D_def {ι : Type*} [Fintype ι] (x P PMinus PPlus : ι → ℝ) :
    implicitMatrix1D x P PMinus PPlus =
      Matrix.of fun k j ↦
        let W : ι → ℝ := if k = 0 then P else if k = 1 then PMinus else PPlus
        if j = 0 then ∑ i, W i else if j = 1 then ∑ i, x i * W i else ∑ i, x i ^ 2 * W i :=
  rfl

/-- Entry `(k, j)` of `implicitMatrix1D` expressed in monomial power form
`∑ i, W_k i * x i ^ (j : ℕ)`. -/
theorem implicitMatrix1D_apply_eq_sum_pow {ι : Type*} [Fintype ι]
    (x P PMinus PPlus : ι → ℝ) (k j : Fin 3) :
    implicitMatrix1D x P PMinus PPlus k j =
      ∑ i, (if k = 0 then P i else if k = 1 then PMinus i else PPlus i) * x i ^ (j : ℕ) := by
  rw [implicitMatrix1D_def, Matrix.of_apply]
  fin_cases j <;> fin_cases k <;> simp [mul_comm]

/-- Zeroth-row entry of `implicitMatrix1D`. -/
@[simp, grind =]
theorem implicitMatrix1D_zero_apply {ι : Type*} [Fintype ι]
    (x P PMinus PPlus : ι → ℝ) (j : Fin 3) :
    implicitMatrix1D x P PMinus PPlus 0 j =
      if j = 0 then ∑ i, P i else if j = 1 then ∑ i, x i * P i else ∑ i, x i ^ 2 * P i := by
  simp [implicitMatrix1D_def]

/-- First-row entry of `implicitMatrix1D`. -/
@[simp, grind =]
theorem implicitMatrix1D_one_apply {ι : Type*} [Fintype ι]
    (x P PMinus PPlus : ι → ℝ) (j : Fin 3) :
    implicitMatrix1D x P PMinus PPlus 1 j =
      if j = 0 then ∑ i, PMinus i
      else if j = 1 then ∑ i, x i * PMinus i
      else ∑ i, x i ^ 2 * PMinus i := by
  simp [implicitMatrix1D_def]

/-- Second-row entry of `implicitMatrix1D`. -/
@[simp, grind =]
theorem implicitMatrix1D_two_apply {ι : Type*} [Fintype ι]
    (x P PMinus PPlus : ι → ℝ) (j : Fin 3) :
    implicitMatrix1D x P PMinus PPlus 2 j =
      if j = 0 then ∑ i, PPlus i
      else if j = 1 then ∑ i, x i * PPlus i
      else ∑ i, x i ^ 2 * PPlus i := by
  simp [implicitMatrix1D_def]

/-- Right-hand side vector `[kbrWeightedSum x φ P, kbrWeightedSum x φ PMinus,
kbrWeightedSum x φ PPlus]` of the 1D implicit KBR linear system. -/
def implicitRHS1D {ι : Type*} [Fintype ι] (x : ι → ℝ) (φ : ℝ → ℝ)
    (P PMinus PPlus : ι → ℝ) : Fin 3 → ℝ :=
  ![kbrWeightedSum x φ P, kbrWeightedSum x φ PMinus, kbrWeightedSum x φ PPlus]

/-- Definitional expansion of `implicitRHS1D`. -/
theorem implicitRHS1D_def {ι : Type*} [Fintype ι] (x : ι → ℝ) (φ : ℝ → ℝ)
    (P PMinus PPlus : ι → ℝ) :
    implicitRHS1D x φ P PMinus PPlus =
      ![kbrWeightedSum x φ P, kbrWeightedSum x φ PMinus, kbrWeightedSum x φ PPlus] :=
  rfl

/-- Zeroth coordinate of `implicitRHS1D`. -/
@[simp, grind =]
theorem implicitRHS1D_zero {ι : Type*} [Fintype ι] (x : ι → ℝ) (φ : ℝ → ℝ)
    (P PMinus PPlus : ι → ℝ) :
    implicitRHS1D x φ P PMinus PPlus 0 = kbrWeightedSum x φ P :=
  rfl

/-- First coordinate of `implicitRHS1D`. -/
@[simp, grind =]
theorem implicitRHS1D_one {ι : Type*} [Fintype ι] (x : ι → ℝ) (φ : ℝ → ℝ)
    (P PMinus PPlus : ι → ℝ) :
    implicitRHS1D x φ P PMinus PPlus 1 = kbrWeightedSum x φ PMinus :=
  rfl

/-- Second coordinate of `implicitRHS1D`. -/
@[simp, grind =]
theorem implicitRHS1D_two {ι : Type*} [Fintype ι] (x : ι → ℝ) (φ : ℝ → ℝ)
    (P PMinus PPlus : ι → ℝ) :
    implicitRHS1D x φ P PMinus PPlus 2 = kbrWeightedSum x φ PPlus :=
  rfl

/-- Applying `implicitMatrix1D x P PMinus PPlus` to `[a, b, c]` reproduces
`implicitRHS1D x (quadratic1D a b c) P PMinus PPlus`. -/
theorem implicitMatrix1D_mulVec_quadratic {ι : Type*} [Fintype ι]
    (x P PMinus PPlus : ι → ℝ) (a b c : ℝ) :
    implicitMatrix1D x P PMinus PPlus *ᵥ ![a, b, c] =
      implicitRHS1D x (quadratic1D a b c) P PMinus PPlus := by
  ext k
  rw [Matrix.mulVec, dotProduct, Fin.sum_univ_three, implicitMatrix1D_apply_eq_sum_pow,
    implicitMatrix1D_apply_eq_sum_pow, implicitMatrix1D_apply_eq_sum_pow]
  have hrow : kbrWeightedSum x (quadratic1D a b c)
      (if k = 0 then P else if k = 1 then PMinus else PPlus) =
      implicitRHS1D x (quadratic1D a b c) P PMinus PPlus k := by
    fin_cases k <;> rfl
  rw [← hrow, kbrWeightedSum_def]
  simp only [quadratic1D_def, Fin.val_zero, pow_zero, mul_one, Fin.val_one, pow_one, Fin.val_two,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Finset.sum_mul,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  split_ifs <;> ring

/-- Coefficient vector `X = A⁻¹ B` solving the 1D implicit KBR linear system when `A` is
nonsingular. -/
noncomputable def implicitCoeffs1D {ι : Type*} [Fintype ι]
    (x : ι → ℝ) (φ : ℝ → ℝ) (P PMinus PPlus : ι → ℝ) : Fin 3 → ℝ :=
  (implicitMatrix1D x P PMinus PPlus)⁻¹ *ᵥ implicitRHS1D x φ P PMinus PPlus

/-- Definitional expansion of `implicitCoeffs1D`. -/
theorem implicitCoeffs1D_def {ι : Type*} [Fintype ι]
    (x : ι → ℝ) (φ : ℝ → ℝ) (P PMinus PPlus : ι → ℝ) :
    implicitCoeffs1D x φ P PMinus PPlus =
      (implicitMatrix1D x P PMinus PPlus)⁻¹ *ᵥ implicitRHS1D x φ P PMinus PPlus :=
  rfl

/-- Implicit 1D KBR gradient estimate `X 1 + 2 * X 2 * x₀` at `x₀`, where
`X = implicitCoeffs1D x φ P PMinus PPlus`. -/
noncomputable def implicitGradient1D {ι : Type*} [Fintype ι]
    (x : ι → ℝ) (φ : ℝ → ℝ) (P PMinus PPlus : ι → ℝ) (x₀ : ℝ) : ℝ :=
  let X := implicitCoeffs1D x φ P PMinus PPlus
  X 1 + 2 * X 2 * x₀

/-- Definitional expansion of `implicitGradient1D`. -/
theorem implicitGradient1D_def {ι : Type*} [Fintype ι]
    (x : ι → ℝ) (φ : ℝ → ℝ) (P PMinus PPlus : ι → ℝ) (x₀ : ℝ) :
    implicitGradient1D x φ P PMinus PPlus x₀ =
      implicitCoeffs1D x φ P PMinus PPlus 1 +
        2 * implicitCoeffs1D x φ P PMinus PPlus 2 * x₀ :=
  rfl

/-- Implicit 1D KBR Laplacian estimate `2 * X 2`, where `X = implicitCoeffs1D x φ P PMinus PPlus`.
-/
noncomputable def implicitLaplacian1D {ι : Type*} [Fintype ι]
    (x : ι → ℝ) (φ : ℝ → ℝ) (P PMinus PPlus : ι → ℝ) : ℝ :=
  2 * implicitCoeffs1D x φ P PMinus PPlus 2

/-- Definitional expansion of `implicitLaplacian1D`. -/
theorem implicitLaplacian1D_def {ι : Type*} [Fintype ι]
    (x : ι → ℝ) (φ : ℝ → ℝ) (P PMinus PPlus : ι → ℝ) :
    implicitLaplacian1D x φ P PMinus PPlus =
      2 * implicitCoeffs1D x φ P PMinus PPlus 2 :=
  rfl

/-- When `(implicitMatrix1D x P PMinus PPlus).det ≠ 0`, `implicitCoeffs1D` recovers `[a, b, c]`
exactly on `quadratic1D a b c`. -/
theorem implicitCoeffs1D_quadratic {ι : Type*} [Fintype ι]
    {x P PMinus PPlus : ι → ℝ} (hdet : (implicitMatrix1D x P PMinus PPlus).det ≠ 0)
    (a b c : ℝ) :
    implicitCoeffs1D x (quadratic1D a b c) P PMinus PPlus = ![a, b, c] := by
  rw [implicitCoeffs1D_def, ← implicitMatrix1D_mulVec_quadratic]
  exact inv_mulVec_cancel_of_det_ne_zero hdet ![a, b, c]

/-- When `(implicitMatrix1D x P PMinus PPlus).det ≠ 0`, `implicitGradient1D` recovers
`deriv (quadratic1D a b c) x₀` exactly for every `x₀ : ℝ`. -/
theorem implicitGradient1D_quadratic {ι : Type*} [Fintype ι]
    {x P PMinus PPlus : ι → ℝ} (hdet : (implicitMatrix1D x P PMinus PPlus).det ≠ 0)
    (a b c x₀ : ℝ) :
    implicitGradient1D x (quadratic1D a b c) P PMinus PPlus x₀ =
      deriv (quadratic1D a b c) x₀ := by
  rw [implicitGradient1D_def, implicitCoeffs1D_quadratic hdet, deriv_quadratic1D]
  rfl

/-- When `(implicitMatrix1D x P PMinus PPlus).det ≠ 0`, `implicitLaplacian1D` recovers
`deriv (deriv (quadratic1D a b c)) x₀` exactly for every `x₀ : ℝ`. -/
theorem implicitLaplacian1D_quadratic {ι : Type*} [Fintype ι]
    {x P PMinus PPlus : ι → ℝ} (hdet : (implicitMatrix1D x P PMinus PPlus).det ≠ 0)
    (a b c x₀ : ℝ) :
    implicitLaplacian1D x (quadratic1D a b c) P PMinus PPlus =
      deriv (deriv (quadratic1D a b c)) x₀ := by
  rw [implicitLaplacian1D_def, implicitCoeffs1D_quadratic hdet, deriv_deriv_quadratic1D]
  rfl

end Implicit1D

/-! ### 2. Non-Singularity of the Gaussian KBR Implicit Matrix via Rolle's Theorem -/

section GaussianNonSingularity

private lemma hasDerivAt_const_mul_exp (a c t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ a * Real.exp (c * s)) (a * c * Real.exp (c * t)) t := by
  have hlin : HasDerivAt (fun s : ℝ ↦ c * s) c t := by
    simpa using (hasDerivAt_id t).const_mul c
  have hmul : HasDerivAt (fun s : ℝ ↦ a * Real.exp (c * s)) (a * (Real.exp (c * t) * c)) t :=
    hlin.exp.const_mul a
  convert hmul using 1
  ring

/-- Linear independence of exponential columns on a strictly monotone 3-point stencil: if
`x : Fin 3 → ℝ` is strictly increasing, `r : Fin 3 → ℝ` is injective, and
`∑ k : Fin 3, α k * Real.exp (r k * x i) = 0` for all `i : Fin 3`, then `α = 0`. -/
theorem exp_vecMul_eq_zero_of_strictMono {x r α : Fin 3 → ℝ}
    (hx : StrictMono x) (hr : Function.Injective r)
    (h : ∀ i : Fin 3, ∑ k : Fin 3, α k * Real.exp (r k * x i) = 0) :
    α = 0 := by
  let g : ℝ → ℝ := fun t ↦
    α 0 + α 1 * Real.exp ((r 1 - r 0) * t) + α 2 * Real.exp ((r 2 - r 0) * t)
  let g' : ℝ → ℝ := fun t ↦
    α 1 * (r 1 - r 0) * Real.exp ((r 1 - r 0) * t) +
      α 2 * (r 2 - r 0) * Real.exp ((r 2 - r 0) * t)
  have hg_eq : ∀ t : ℝ, (∑ k : Fin 3, α k * Real.exp (r k * t)) * Real.exp (-(r 0 * t)) = g t := by
    intro t
    rw [Fin.sum_univ_three]
    have h0 : α 0 * Real.exp (r 0 * t) * Real.exp (-(r 0 * t)) = α 0 := by
      rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
    have h1 : α 1 * Real.exp (r 1 * t) * Real.exp (-(r 0 * t)) =
        α 1 * Real.exp ((r 1 - r 0) * t) := by
      rw [mul_assoc, ← Real.exp_add]
      congr 2
      ring
    have h2 : α 2 * Real.exp (r 2 * t) * Real.exp (-(r 0 * t)) =
        α 2 * Real.exp ((r 2 - r 0) * t) := by
      rw [mul_assoc, ← Real.exp_add]
      congr 2
      ring
    simp only [add_mul, h0, h1, h2, g]
  have hg_zero : ∀ i : Fin 3, g (x i) = 0 := fun i ↦ by
    rw [← hg_eq (x i), h i, zero_mul]
  have hg_hasDeriv : ∀ t : ℝ, HasDerivAt g (g' t) t := fun t ↦ by
    have hd := ((hasDerivAt_const t (α 0)).fun_add
      (hasDerivAt_const_mul_exp (α 1) (r 1 - r 0) t)).fun_add
      (hasDerivAt_const_mul_exp (α 2) (r 2 - r 0) t)
    simpa [g, g'] using hd
  have hg_cont : Continuous g :=
    continuous_iff_continuousAt.mpr fun t ↦ (hg_hasDeriv t).continuousAt
  obtain ⟨ξ₁, hξ₁_mem, hξ₁_deriv⟩ := exists_deriv_eq_zero
    (hx (by decide : (0 : Fin 3) < 1)) hg_cont.continuousOn
    ((hg_zero 0).trans (hg_zero 1).symm)
  obtain ⟨ξ₂, hξ₂_mem, hξ₂_deriv⟩ := exists_deriv_eq_zero
    (hx (by decide : (1 : Fin 3) < 2)) hg_cont.continuousOn
    ((hg_zero 1).trans (hg_zero 2).symm)
  have hg'1 : g' ξ₁ = 0 := by rw [← (hg_hasDeriv ξ₁).deriv]; exact hξ₁_deriv
  have hg'2 : g' ξ₂ = 0 := by rw [← (hg_hasDeriv ξ₂).deriv]; exact hξ₂_deriv
  let hfun : ℝ → ℝ := fun t ↦
    α 1 * (r 1 - r 0) + α 2 * (r 2 - r 0) * Real.exp ((r 2 - r 1) * t)
  have hh_eq : ∀ t : ℝ, g' t * Real.exp (-((r 1 - r 0) * t)) = hfun t := by
    intro t
    have ha : α 1 * (r 1 - r 0) * Real.exp ((r 1 - r 0) * t) * Real.exp (-((r 1 - r 0) * t)) =
        α 1 * (r 1 - r 0) := by
      rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
    have hb : α 2 * (r 2 - r 0) * Real.exp ((r 2 - r 0) * t) * Real.exp (-((r 1 - r 0) * t)) =
        α 2 * (r 2 - r 0) * Real.exp ((r 2 - r 1) * t) := by
      rw [mul_assoc, ← Real.exp_add]
      congr 2
      ring
    simp only [g', add_mul, ha, hb, hfun]
  have hh1 : hfun ξ₁ = 0 := by rw [← hh_eq ξ₁, hg'1, zero_mul]
  have hh2 : hfun ξ₂ = 0 := by rw [← hh_eq ξ₂, hg'2, zero_mul]
  have hh_hasDeriv : ∀ t : ℝ,
      HasDerivAt hfun (α 2 * (r 2 - r 0) * (r 2 - r 1) * Real.exp ((r 2 - r 1) * t)) t := by
    intro t
    have hd := (hasDerivAt_const t (α 1 * (r 1 - r 0))).fun_add
      (hasDerivAt_const_mul_exp (α 2 * (r 2 - r 0)) (r 2 - r 1) t)
    simpa [hfun, mul_assoc] using hd
  have hh_cont : Continuous hfun :=
    continuous_iff_continuousAt.mpr fun t ↦ (hh_hasDeriv t).continuousAt
  have hξ_lt : ξ₁ < ξ₂ := hξ₁_mem.2.trans hξ₂_mem.1
  obtain ⟨η, _, hη_deriv⟩ := exists_deriv_eq_zero hξ_lt hh_cont.continuousOn (hh1.trans hh2.symm)
  have hη_val : α 2 * (r 2 - r 0) * (r 2 - r 1) * Real.exp ((r 2 - r 1) * η) = 0 := by
    rw [← (hh_hasDeriv η).deriv]
    exact hη_deriv
  have hr20 : r 2 - r 0 ≠ 0 := sub_ne_zero.mpr (hr.ne (by decide))
  have hr21 : r 2 - r 1 ≠ 0 := sub_ne_zero.mpr (hr.ne (by decide))
  have hr10 : r 1 - r 0 ≠ 0 := sub_ne_zero.mpr (hr.ne (by decide))
  have hα2 : α 2 = 0 := by
    simpa [hr20, hr21, Real.exp_ne_zero] using hη_val
  have hα1 : α 1 = 0 := by
    have hh1' : α 1 * (r 1 - r 0) = 0 := by
      simpa [hfun, hα2] using hh1
    exact (mul_eq_zero.mp hh1').resolve_right hr10
  have hα0 : α 0 = 0 := by
    simpa [g, hα1, hα2] using hg_zero 0
  ext k
  fin_cases k <;> simp [hα0, hα1, hα2]

/-- Matrix factorization of `implicitMatrix1D x P PMinus PPlus` on a 3-point stencil as
`W * Matrix.vandermonde x`, where the rows of `W` are the weight vectors `P`, `PMinus`, `PPlus`.
-/
theorem implicitMatrix1D_eq_weightMatrix_mul_vandermonde
    (x P PMinus PPlus : Fin 3 → ℝ) :
    implicitMatrix1D x P PMinus PPlus =
      (Matrix.of fun k i : Fin 3 ↦ if k = 0 then P i else if k = 1 then PMinus i else PPlus i) *
        Matrix.vandermonde x := by
  ext k j
  rw [implicitMatrix1D_apply_eq_sum_pow, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.of_apply, Matrix.vandermonde_apply]

/-- Universal non-singularity of the 1D Gaussian KBR implicit matrix: for ANY strictly monotone
3-point stencil `x : Fin 3 → ℝ`, ANY `0 < θ`, ANY `xTilde : ℝ`, and ANY `ε ≠ 0`, the implicit
matrix assembled from `gaussianKBRWeight x θ xTilde`, `gaussianKBRWeight x θ (xTilde - ε)`, and
`gaussianKBRWeight x θ (xTilde + ε)` has nonzero determinant. -/
theorem det_gaussianImplicitMatrix1D_ne_zero {x : Fin 3 → ℝ} (hx : StrictMono x)
    {θ : ℝ} (hθ : 0 < θ) (xTilde : ℝ) {ε : ℝ} (hε : ε ≠ 0) :
    (implicitMatrix1D x (gaussianKBRWeight x θ xTilde)
      (gaussianKBRWeight x θ (xTilde - ε))
      (gaussianKBRWeight x θ (xTilde + ε))).det ≠ 0 := by
  let y : Fin 3 → ℝ := ![xTilde, xTilde - ε, xTilde + ε]
  let P := gaussianKBRWeight x θ xTilde
  let PMinus := gaussianKBRWeight x θ (xTilde - ε)
  let PPlus := gaussianKBRWeight x θ (xTilde + ε)
  let W : Matrix (Fin 3) (Fin 3) ℝ :=
    Matrix.of fun k i ↦ if k = 0 then P i else if k = 1 then PMinus i else PPlus i
  let dRow : Fin 3 → ℝ := fun k ↦
    Real.exp (-(y k ^ 2) / θ) / ∑ j : Fin 3, gaussianUnnorm x θ (y k) j
  let E : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun k i ↦ Real.exp ((2 * y k / θ) * x i)
  let dCol : Fin 3 → ℝ := fun i ↦ Real.exp (-(x i ^ 2) / θ)
  have hW_eq : W = Matrix.diagonal dRow * E * Matrix.diagonal dCol := by
    ext k i
    simp only [W, Matrix.of_apply, Matrix.mul_diagonal, Matrix.diagonal_mul, dRow, E, dCol]
    have hwy : (if k = 0 then P i else if k = 1 then PMinus i else PPlus i) =
        gaussianKBRWeight x θ (y k) i := by
      fin_cases k <;> rfl
    rw [hwy, gaussianKBRWeight_def, gaussianUnnorm_def]
    have hexp : Real.exp (-(y k ^ 2) / θ) * Real.exp ((2 * y k / θ) * x i) *
        Real.exp (-(x i ^ 2) / θ) = Real.exp (-((x i - y k) ^ 2) / θ) := by
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1
      ring
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, hexp]
  have hdRow_ne : (Matrix.diagonal dRow).det ≠ 0 := by
    rw [Matrix.det_diagonal]
    refine Finset.prod_ne_zero_iff.mpr fun k _ ↦ ?_
    have hden : 0 < ∑ j : Fin 3, gaussianUnnorm x θ (y k) j :=
      Finset.sum_pos (fun j _ ↦ gaussianUnnorm_pos x θ (y k) j) Finset.univ_nonempty
    exact (div_pos (Real.exp_pos _) hden).ne'
  have hdCol_ne : (Matrix.diagonal dCol).det ≠ 0 := by
    rw [Matrix.det_diagonal]
    exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ (Real.exp_pos _).ne'
  have hE_ne : E.det ≠ 0 := by
    intro hdet0
    obtain ⟨α, hα_ne, hα_mul⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr hdet0
    have hy_inj : Function.Injective y := by
      intro a b hab
      fin_cases a <;> fin_cases b <;>
        simp only [y, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val] at hab
      all_goals first | rfl | (exfalso; apply hε; linarith)
    have hr_inj : Function.Injective (fun k : Fin 3 ↦ 2 * y k / θ) := by
      intro a b hab
      apply hy_inj
      have hmul : 2 * y a = 2 * y b := by
        have h' := congrArg (· * θ) hab
        simpa [div_mul_cancel₀ _ hθ.ne'] using h'
      linarith
    have hsum : ∀ i : Fin 3, ∑ k : Fin 3, α k * Real.exp ((2 * y k / θ) * x i) = 0 := fun i ↦ by
      have hi := congrFun hα_mul i
      simpa [Matrix.vecMul, dotProduct, E] using hi
    exact hα_ne (exp_vecMul_eq_zero_of_strictMono hx hr_inj hsum)
  have hV_ne : (Matrix.vandermonde x).det ≠ 0 :=
    Matrix.det_vandermonde_ne_zero_iff.mpr hx.injective
  have hfac : implicitMatrix1D x P PMinus PPlus = W * Matrix.vandermonde x :=
    implicitMatrix1D_eq_weightMatrix_mul_vandermonde x P PMinus PPlus
  rw [show implicitMatrix1D x (gaussianKBRWeight x θ xTilde)
      (gaussianKBRWeight x θ (xTilde - ε))
      (gaussianKBRWeight x θ (xTilde + ε)) = W * Matrix.vandermonde x from hfac,
    Matrix.det_mul, hW_eq, Matrix.det_mul, Matrix.det_mul]
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero hdRow_ne hE_ne) hdCol_ne) hV_ne

/-- Concrete non-vacuity witness for the 1D implicit Gaussian KBR scheme on `x = ![0, 1, 2]`,
`θ = 1`, `x₀ = 1 / 2`, and `ε = 1 / 40 = 0.025 * √1`:
`existsUnique_lagrangeMultiplier_gaussianKBRWeight` supplies a unique consistent Lagrange
multiplier `xTilde`, `det_gaussianImplicitMatrix1D_ne_zero` yields invertibility, and
`implicitCoeffs1D`, `implicitGradient1D`, and `implicitLaplacian1D` recover `![a, b, c]`,
`deriv (quadratic1D a b c) (1 / 2)`, and `deriv (deriv (quadratic1D a b c)) (1 / 2)` for every
`a b c : ℝ`. -/
theorem implicitScheme1D_gaussian_witness :
    ∃ xTilde : ℝ,
      let x : Fin 3 → ℝ := ![0, 1, 2]
      let P := gaussianKBRWeight x 1 xTilde
      let PMinus := gaussianKBRWeight x 1 (xTilde - 1 / 40)
      let PPlus := gaussianKBRWeight x 1 (xTilde + 1 / 40)
      IsFirstMomentConsistent x P (1 / 2) ∧
        0 < secondMomentError x P (1 / 2) ∧
        (implicitMatrix1D x P PMinus PPlus).det ≠ 0 ∧
        ∀ a b c : ℝ,
          implicitCoeffs1D x (quadratic1D a b c) P PMinus PPlus = ![a, b, c] ∧
          implicitGradient1D x (quadratic1D a b c) P PMinus PPlus (1 / 2) =
            deriv (quadratic1D a b c) (1 / 2) ∧
          implicitLaplacian1D x (quadratic1D a b c) P PMinus PPlus =
            deriv (deriv (quadratic1D a b c)) (1 / 2) := by
  let x : Fin 3 → ℝ := ![0, 1, 2]
  have hx_mono : StrictMono x := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp [x] at hij ⊢
  have hinf : Finset.univ.inf' Finset.univ_nonempty x = 0 := by
    apply le_antisymm
    · exact Finset.inf'_le x (Finset.mem_univ 0)
    · rw [Finset.le_inf'_iff]
      intro i _
      fin_cases i <;> simp [x]
  have hsup : Finset.univ.sup' Finset.univ_nonempty x = 2 := by
    apply le_antisymm
    · rw [Finset.sup'_le_iff]
      intro i _
      fin_cases i <;> simp [x]
    · exact Finset.le_sup' x (Finset.mem_univ 2)
  have hx₀ : (1 / 2 : ℝ) ∈ Set.Ioo (Finset.univ.inf' Finset.univ_nonempty x)
      (Finset.univ.sup' Finset.univ_nonempty x) := by
    rw [hinf, hsup]
    constructor <;> norm_num
  obtain ⟨xTilde, ⟨hcons, hsec⟩, _⟩ :=
    existsUnique_lagrangeMultiplier_gaussianKBRWeight one_pos hx₀
  have hdet : (implicitMatrix1D x (gaussianKBRWeight x 1 xTilde)
      (gaussianKBRWeight x 1 (xTilde - 1 / 40))
      (gaussianKBRWeight x 1 (xTilde + 1 / 40))).det ≠ 0 :=
    det_gaussianImplicitMatrix1D_ne_zero hx_mono one_pos xTilde (by norm_num)
  refine ⟨xTilde, hcons, hsec, hdet, fun a b c ↦ ?_⟩
  exact ⟨implicitCoeffs1D_quadratic hdet a b c,
    implicitGradient1D_quadratic hdet a b c (1 / 2),
    implicitLaplacian1D_quadratic hdet a b c (1 / 2)⟩

end GaussianNonSingularity

/-! ### 3. Swapped Right-Hand Side Discrepancy (Appendix A.3, Lines 512–514) -/

section SwappedRHS

/-- Swapped right-hand side `[kbrWeightedSum x φ P, kbrWeightedSum x φ PPlus,
kbrWeightedSum x φ PMinus]` ordering the perturbed test predictions in opposite order to the
rows `(P, PMinus, PPlus)` of `implicitMatrix1D`. -/
def implicitRHSPaperSwapped {ι : Type*} [Fintype ι] (x : ι → ℝ) (φ : ℝ → ℝ)
    (P PMinus PPlus : ι → ℝ) : Fin 3 → ℝ :=
  ![kbrWeightedSum x φ P, kbrWeightedSum x φ PPlus, kbrWeightedSum x φ PMinus]

/-- Definitional expansion of `implicitRHSPaperSwapped`. -/
theorem implicitRHSPaperSwapped_def {ι : Type*} [Fintype ι] (x : ι → ℝ) (φ : ℝ → ℝ)
    (P PMinus PPlus : ι → ℝ) :
    implicitRHSPaperSwapped x φ P PMinus PPlus =
      ![kbrWeightedSum x φ P, kbrWeightedSum x φ PPlus, kbrWeightedSum x φ PMinus] :=
  rfl

/-- Zeroth coordinate of `implicitRHSPaperSwapped`. -/
@[simp, grind =]
theorem implicitRHSPaperSwapped_zero {ι : Type*} [Fintype ι] (x : ι → ℝ) (φ : ℝ → ℝ)
    (P PMinus PPlus : ι → ℝ) :
    implicitRHSPaperSwapped x φ P PMinus PPlus 0 = kbrWeightedSum x φ P :=
  rfl

/-- First coordinate of `implicitRHSPaperSwapped`. -/
@[simp, grind =]
theorem implicitRHSPaperSwapped_one {ι : Type*} [Fintype ι] (x : ι → ℝ) (φ : ℝ → ℝ)
    (P PMinus PPlus : ι → ℝ) :
    implicitRHSPaperSwapped x φ P PMinus PPlus 1 = kbrWeightedSum x φ PPlus :=
  rfl

/-- Second coordinate of `implicitRHSPaperSwapped`. -/
@[simp, grind =]
theorem implicitRHSPaperSwapped_two {ι : Type*} [Fintype ι] (x : ι → ℝ) (φ : ℝ → ℝ)
    (P PMinus PPlus : ι → ℝ) :
    implicitRHSPaperSwapped x φ P PMinus PPlus 2 = kbrWeightedSum x φ PMinus :=
  rfl

/-- Perturbed Gaussian KBR counterexample on `x = ![0, 1, 2]` with `θ = 1`, `x₀ = 1`, `xTilde = 1`,
and `ε = 1 / 40 = 0.025 * √1`: `P`, `PMinus`, and `PPlus` are strictly positive normalized
Gaussian KBR weights with `IsFirstMomentConsistent x P 1` and `A.det ≠ 0`, yet solving
`A X = implicitRHSPaperSwapped` for `quadratic1D 0 1 0` (whose true derivative is `1`) yields
`X 1 = -1 ≠ 1`. -/
theorem implicitRHSPaperSwapped_counterexample :
    let x : Fin 3 → ℝ := ![0, 1, 2]
    let P := gaussianKBRWeight x 1 1
    let PMinus := gaussianKBRWeight x 1 (1 - 1 / 40)
    let PPlus := gaussianKBRWeight x 1 (1 + 1 / 40)
    let A := implicitMatrix1D x P PMinus PPlus
    let B := implicitRHSPaperSwapped x (quadratic1D 0 1 0) P PMinus PPlus
    (∀ i, 0 < P i ∧ 0 < PMinus i ∧ 0 < PPlus i) ∧
      IsFirstMomentConsistent x P 1 ∧
      A.det ≠ 0 ∧ (A⁻¹ *ᵥ B) 1 = -1 ∧ (A⁻¹ *ᵥ B) 1 ≠ 1 ∧
      ∀ X : Fin 3 → ℝ, A *ᵥ X = B → X 1 = -1 ∧ X 1 ≠ 1 := by
  intro x P PMinus PPlus A B
  have hx_mono : StrictMono x := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp [x] at hij ⊢
  have hpos : ∀ i, 0 < P i ∧ 0 < PMinus i ∧ 0 < PPlus i := fun i ↦
    ⟨gaussianKBRWeight_pos x 1 1 i, gaussianKBRWeight_pos x 1 (1 - 1 / 40) i,
      gaussianKBRWeight_pos x 1 (1 + 1 / 40) i⟩
  have hrev_x : ∀ i : Fin 3, x (Fin.rev i) = 2 - x i := fun i ↦ by
    fin_cases i <;> norm_num [x, Fin.rev]
  have hcons : IsFirstMomentConsistent x P 1 := by
    refine ⟨weightSum_gaussianKBRWeight x 1 1, ?_⟩
    have hu02 : gaussianUnnorm x 1 1 0 = gaussianUnnorm x 1 1 2 := by
      simp only [gaussianUnnorm_def, x, Matrix.cons_val_zero, Matrix.cons_val]
      congr 2; norm_num
    have hP02 : P 0 = P 2 := by
      simp only [P, gaussianKBRWeight_def, hu02]
    have hsum := sum_gaussianKBRWeight_eq_one x 1 1
    rw [Fin.sum_univ_three] at hsum
    rw [firstMoment_def, Fin.sum_univ_three]
    simp only [x, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    linarith [hP02]
  have hdet : A.det ≠ 0 :=
    det_gaussianImplicitMatrix1D_ne_zero hx_mono one_pos 1 (by norm_num)
  have hu_sym : ∀ i : Fin 3,
      gaussianUnnorm x 1 (1 - 1 / 40) i = gaussianUnnorm x 1 (1 + 1 / 40) (Fin.rev i) :=
    fun i ↦ by
      rw [gaussianUnnorm_def, gaussianUnnorm_def, hrev_x i]
      congr 2; ring
  have hden_sym : ∑ j : Fin 3, gaussianUnnorm x 1 (1 - 1 / 40) j =
      ∑ j : Fin 3, gaussianUnnorm x 1 (1 + 1 / 40) j := by
    simp_rw [hu_sym]
    exact Fintype.sum_equiv Fin.revPerm _ _ fun _ ↦ rfl
  have hP_sym : ∀ i : Fin 3, PMinus i = PPlus (Fin.rev i) := fun i ↦ by
    dsimp only [PMinus, PPlus]
    rw [gaussianKBRWeight_def, gaussianKBRWeight_def, hu_sym, hden_sym]
  have hsol : A *ᵥ ![2, -1, 0] = B := by
    rw [show (![2, -1, 0] : Fin 3 → ℝ) = ![2, -1, 0] from rfl]
    change implicitMatrix1D x P PMinus PPlus *ᵥ ![2, -1, 0] =
      implicitRHSPaperSwapped x (quadratic1D 0 1 0) P PMinus PPlus
    rw [implicitMatrix1D_mulVec_quadratic]
    ext k
    have hq_lin : ∀ t, quadratic1D 0 1 0 t = t := fun t ↦ by rw [quadratic1D_def]; ring
    have hq_flip : ∀ t, quadratic1D 2 (-1) 0 t = 2 - t := fun t ↦ by rw [quadratic1D_def]; ring
    fin_cases k
    · change implicitRHS1D x (quadratic1D 2 (-1) 0) P PMinus PPlus 0 =
        implicitRHSPaperSwapped x (quadratic1D 0 1 0) P PMinus PPlus 0
      simp only [implicitRHS1D_zero, implicitRHSPaperSwapped_zero, kbrWeightedSum_def, hq_lin,
        hq_flip]
      simp_rw [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum]
      have hs1 : ∑ i : Fin 3, P i = 1 := sum_gaussianKBRWeight_eq_one x 1 1
      have hs2 : ∑ i : Fin 3, x i * P i = 1 := by rw [← firstMoment_def]; exact hcons.2
      rw [hs1, hs2]; ring
    · change implicitRHS1D x (quadratic1D 2 (-1) 0) P PMinus PPlus 1 =
        implicitRHSPaperSwapped x (quadratic1D 0 1 0) P PMinus PPlus 1
      simp only [implicitRHS1D_one, implicitRHSPaperSwapped_one, kbrWeightedSum_def, hq_lin,
        hq_flip]
      have hterm : ∑ i : Fin 3, (2 - x i) * PMinus i =
          ∑ i : Fin 3, x (Fin.rev i) * PPlus (Fin.rev i) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [hrev_x i, hP_sym i]
      rw [hterm]
      exact Fintype.sum_equiv Fin.revPerm _ _ fun _ ↦ rfl
    · change implicitRHS1D x (quadratic1D 2 (-1) 0) P PMinus PPlus 2 =
        implicitRHSPaperSwapped x (quadratic1D 0 1 0) P PMinus PPlus 2
      simp only [implicitRHS1D_two, implicitRHSPaperSwapped_two, kbrWeightedSum_def, hq_lin,
        hq_flip]
      have hterm : ∑ i : Fin 3, (2 - x i) * PPlus i =
          ∑ i : Fin 3, x (Fin.rev i) * PMinus (Fin.rev i) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [hrev_x i, hP_sym (Fin.rev i), Fin.rev_rev]
      rw [hterm]
      exact Fintype.sum_equiv Fin.revPerm _ _ fun _ ↦ rfl
  have hinv : A⁻¹ *ᵥ B = ![2, -1, 0] := by
    rw [← hsol]
    exact inv_mulVec_cancel_of_det_ne_zero hdet ![2, -1, 0]
  have hinv1 : (A⁻¹ *ᵥ B) 1 = -1 := by
    rw [hinv]
    rfl
  refine ⟨hpos, hcons, hdet, hinv1, by rw [hinv1]; norm_num, fun X hX ↦ ?_⟩
  have hXeq : X = ![2, -1, 0] := by
    have h1 : A⁻¹ *ᵥ (A *ᵥ X) = A⁻¹ *ᵥ B := congrArg (A⁻¹ *ᵥ ·) hX
    rw [inv_mulVec_cancel_of_det_ne_zero hdet X, hinv] at h1
    exact h1
  have hX1 : X 1 = -1 := by
    rw [hXeq]
    rfl
  exact ⟨hX1, by rw [hX1]; norm_num⟩

/-- Off-center unseen-point Gaussian KBR counterexample on `x = ![0, 1, 2]` with `θ = 1`,
`x₀ = 1 / 2`, and `ε = 1 / 40`: solving `A X = implicitRHSPaperSwapped` for `quadratic1D 0 1 0`
fails to recover `![0, 1, 0]`. -/
theorem implicitRHSPaperSwapped_offCenter_gaussian_counterexample :
    ∃ xTilde : ℝ,
      let x : Fin 3 → ℝ := ![0, 1, 2]
      let P := gaussianKBRWeight x 1 xTilde
      let PMinus := gaussianKBRWeight x 1 (xTilde - 1 / 40)
      let PPlus := gaussianKBRWeight x 1 (xTilde + 1 / 40)
      let A := implicitMatrix1D x P PMinus PPlus
      let B := implicitRHSPaperSwapped x (quadratic1D 0 1 0) P PMinus PPlus
      (∀ i, 0 < P i ∧ 0 < PMinus i ∧ 0 < PPlus i) ∧
        IsFirstMomentConsistent x P (1 / 2) ∧
        A.det ≠ 0 ∧ A⁻¹ *ᵥ B ≠ ![0, 1, 0] := by
  obtain ⟨xTilde, hcons, _, hdet, _⟩ := implicitScheme1D_gaussian_witness
  let x : Fin 3 → ℝ := ![0, 1, 2]
  let P := gaussianKBRWeight x 1 xTilde
  let PMinus := gaussianKBRWeight x 1 (xTilde - 1 / 40)
  let PPlus := gaussianKBRWeight x 1 (xTilde + 1 / 40)
  let A := implicitMatrix1D x P PMinus PPlus
  let B := implicitRHSPaperSwapped x (quadratic1D 0 1 0) P PMinus PPlus
  have hx_mono : StrictMono x := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp [x] at hij ⊢
  have hmono := strictMono_firstMoment_gaussianKBRWeight (x := x) one_pos ⟨0, 1, by norm_num [x]⟩
  have hlt_fm : firstMoment x PMinus < firstMoment x PPlus :=
    hmono (by linarith)
  have hne : A⁻¹ *ᵥ B ≠ ![0, 1, 0] := by
    intro heq
    have hmul : A *ᵥ (A⁻¹ *ᵥ B) = A *ᵥ ![0, 1, 0] := congrArg (A *ᵥ ·) heq
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv A (isUnit_iff_ne_zero.mpr hdet),
      Matrix.one_mulVec, implicitMatrix1D_mulVec_quadratic] at hmul
    have hrow1 := congrFun hmul 1
    simp only [B, implicitRHSPaperSwapped_one, implicitRHS1D_one, kbrWeightedSum_def,
      quadratic1D_def] at hrow1
    have hsum_m : firstMoment x PMinus = ∑ i, (0 + 1 * x i + 0 * x i ^ 2) * PMinus i := by
      rw [firstMoment_def]
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    have hsum_p : firstMoment x PPlus = ∑ i, (0 + 1 * x i + 0 * x i ^ 2) * PPlus i := by
      rw [firstMoment_def]
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    rw [← hsum_m, ← hsum_p] at hrow1
    exact hlt_fm.ne' hrow1
  refine ⟨xTilde, fun i ↦ ⟨gaussianKBRWeight_pos x 1 xTilde i,
    gaussianKBRWeight_pos x 1 (xTilde - 1 / 40) i,
    gaussianKBRWeight_pos x 1 (xTilde + 1 / 40) i⟩, hcons, hdet, hne⟩

end SwappedRHS

/-! ### 4. 2D Implicit Linear System (Appendix A.3, Lines 590–616) -/

section Implicit2D

/-- Implicit 2D KBR moment matrix `A₂` with rows indexed by weights `W k` (`k : Fin 6`) and
columns storing the six quadratic moments
`1, xᵢ 0, xᵢ 1, (xᵢ 0) ^ 2, 2 * xᵢ 0 * xᵢ 1, (xᵢ 1) ^ 2`. -/
def implicitMatrix2D {ι : Type*} [Fintype ι] (x : ι → Fin 2 → ℝ) (W : Fin 6 → ι → ℝ) :
    Matrix (Fin 6) (Fin 6) ℝ :=
  Matrix.of fun k j ↦
    ∑ i, (if j = 0 then 1
      else if j = 1 then x i 0
      else if j = 2 then x i 1
      else if j = 3 then (x i 0) ^ 2
      else if j = 4 then 2 * x i 0 * x i 1
      else (x i 1) ^ 2) * W k i

/-- Definitional expansion of `implicitMatrix2D`. -/
theorem implicitMatrix2D_def {ι : Type*} [Fintype ι] (x : ι → Fin 2 → ℝ) (W : Fin 6 → ι → ℝ) :
    implicitMatrix2D x W =
      Matrix.of fun k j ↦
        ∑ i, (if j = 0 then 1
          else if j = 1 then x i 0
          else if j = 2 then x i 1
          else if j = 3 then (x i 0) ^ 2
          else if j = 4 then 2 * x i 0 * x i 1
          else (x i 1) ^ 2) * W k i :=
  rfl

/-- Column-0 evaluation of `implicitMatrix2D`. -/
@[simp, grind =]
theorem implicitMatrix2D_apply_zero {ι : Type*} [Fintype ι] (x : ι → Fin 2 → ℝ)
    (W : Fin 6 → ι → ℝ) (k : Fin 6) :
    implicitMatrix2D x W k 0 = ∑ i, W k i := by
  simp [implicitMatrix2D_def]

/-- Column-1 evaluation of `implicitMatrix2D`. -/
@[simp, grind =]
theorem implicitMatrix2D_apply_one {ι : Type*} [Fintype ι] (x : ι → Fin 2 → ℝ)
    (W : Fin 6 → ι → ℝ) (k : Fin 6) :
    implicitMatrix2D x W k 1 = ∑ i, x i 0 * W k i := by
  simp [implicitMatrix2D_def]

/-- Column-2 evaluation of `implicitMatrix2D`. -/
@[simp, grind =]
theorem implicitMatrix2D_apply_two {ι : Type*} [Fintype ι] (x : ι → Fin 2 → ℝ)
    (W : Fin 6 → ι → ℝ) (k : Fin 6) :
    implicitMatrix2D x W k 2 = ∑ i, x i 1 * W k i := by
  simp [implicitMatrix2D_def]

/-- Column-3 evaluation of `implicitMatrix2D`. -/
@[simp, grind =]
theorem implicitMatrix2D_apply_three {ι : Type*} [Fintype ι] (x : ι → Fin 2 → ℝ)
    (W : Fin 6 → ι → ℝ) (k : Fin 6) :
    implicitMatrix2D x W k 3 = ∑ i, (x i 0) ^ 2 * W k i := by
  simp [implicitMatrix2D_def]

/-- Column-4 evaluation of `implicitMatrix2D`. -/
@[simp, grind =]
theorem implicitMatrix2D_apply_four {ι : Type*} [Fintype ι] (x : ι → Fin 2 → ℝ)
    (W : Fin 6 → ι → ℝ) (k : Fin 6) :
    implicitMatrix2D x W k 4 = ∑ i, 2 * x i 0 * x i 1 * W k i := by
  simp [implicitMatrix2D_def]

/-- Column-5 evaluation of `implicitMatrix2D`. -/
@[simp, grind =]
theorem implicitMatrix2D_apply_five {ι : Type*} [Fintype ι] (x : ι → Fin 2 → ℝ)
    (W : Fin 6 → ι → ℝ) (k : Fin 6) :
    implicitMatrix2D x W k 5 = ∑ i, (x i 1) ^ 2 * W k i := by
  simp [implicitMatrix2D_def]

/-- Right-hand side vector `k ↦ ∑ i, φ (x i) * W k i` of the 2D implicit KBR linear system. -/
def implicitRHS2D {ι : Type*} [Fintype ι] (x : ι → Fin 2 → ℝ) (φ : (Fin 2 → ℝ) → ℝ)
    (W : Fin 6 → ι → ℝ) : Fin 6 → ℝ :=
  fun k ↦ ∑ i, φ (x i) * W k i

/-- Definitional expansion of `implicitRHS2D`. -/
theorem implicitRHS2D_def {ι : Type*} [Fintype ι] (x : ι → Fin 2 → ℝ) (φ : (Fin 2 → ℝ) → ℝ)
    (W : Fin 6 → ι → ℝ) :
    implicitRHS2D x φ W = fun k ↦ ∑ i, φ (x i) * W k i :=
  rfl

/-- Coordinate evaluation of `implicitRHS2D`. -/
@[simp, grind =]
theorem implicitRHS2D_apply {ι : Type*} [Fintype ι] (x : ι → Fin 2 → ℝ) (φ : (Fin 2 → ℝ) → ℝ)
    (W : Fin 6 → ι → ℝ) (k : Fin 6) :
    implicitRHS2D x φ W k = ∑ i, φ (x i) * W k i :=
  rfl

/-- Applying `implicitMatrix2D x W` to `[a, b₁, b₂, c₁₁, c₁₂, c₂₂]` reproduces
`implicitRHS2D x (quadratic2D a b₁ b₂ c₁₁ c₁₂ c₂₂) W`. -/
theorem implicitMatrix2D_mulVec_quadratic2D {ι : Type*} [Fintype ι]
    (x : ι → Fin 2 → ℝ) (W : Fin 6 → ι → ℝ) (a b₁ b₂ c₁₁ c₁₂ c₂₂ : ℝ) :
    implicitMatrix2D x W *ᵥ ![a, b₁, b₂, c₁₁, c₁₂, c₂₂] =
      implicitRHS2D x (quadratic2D a b₁ b₂ c₁₁ c₁₂ c₂₂) W := by
  ext k
  rw [Matrix.mulVec, dotProduct, Fin.sum_univ_six, implicitRHS2D_apply]
  simp only [implicitMatrix2D_apply_zero, implicitMatrix2D_apply_one, implicitMatrix2D_apply_two,
    implicitMatrix2D_apply_three, implicitMatrix2D_apply_four, implicitMatrix2D_apply_five,
    quadratic2D_def, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  simp only [Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- Coefficient vector `X = A₂⁻¹ B₂` solving the 2D implicit KBR linear system when `A₂` is
nonsingular. -/
noncomputable def implicitCoeffs2D {ι : Type*} [Fintype ι]
    (x : ι → Fin 2 → ℝ) (φ : (Fin 2 → ℝ) → ℝ) (W : Fin 6 → ι → ℝ) : Fin 6 → ℝ :=
  (implicitMatrix2D x W)⁻¹ *ᵥ implicitRHS2D x φ W

/-- Definitional expansion of `implicitCoeffs2D`. -/
theorem implicitCoeffs2D_def {ι : Type*} [Fintype ι]
    (x : ι → Fin 2 → ℝ) (φ : (Fin 2 → ℝ) → ℝ) (W : Fin 6 → ι → ℝ) :
    implicitCoeffs2D x φ W = (implicitMatrix2D x W)⁻¹ *ᵥ implicitRHS2D x φ W :=
  rfl

/-- Implicit 2D KBR gradient estimate `b + 2 C x₀` in `EuclideanSpace ℝ (Fin 2)`, where
`b = quadratic2DVec (X 1) (X 2)` and `C = quadratic2DMatrix (X 3) (X 4) (X 5)` are extracted from
`X = implicitCoeffs2D x φ W`. -/
noncomputable def implicitGradient2D {ι : Type*} [Fintype ι]
    (x : ι → Fin 2 → ℝ) (φ : (Fin 2 → ℝ) → ℝ) (W : Fin 6 → ι → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  let X := implicitCoeffs2D x φ W
  quadratic2DVec (X 1) (X 2) +
    (2 : ℝ) • WithLp.toLp 2 (quadratic2DMatrix (X 3) (X 4) (X 5) *ᵥ x₀.ofLp)

/-- Definitional expansion of `implicitGradient2D`. -/
theorem implicitGradient2D_def {ι : Type*} [Fintype ι]
    (x : ι → Fin 2 → ℝ) (φ : (Fin 2 → ℝ) → ℝ) (W : Fin 6 → ι → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin 2)) :
    implicitGradient2D x φ W x₀ =
      let X := implicitCoeffs2D x φ W
      quadratic2DVec (X 1) (X 2) +
        (2 : ℝ) • WithLp.toLp 2 (quadratic2DMatrix (X 3) (X 4) (X 5) *ᵥ x₀.ofLp) :=
  rfl

/-- Implicit 2D KBR Hessian matrix `2 C`, where `C = quadratic2DMatrix (X 3) (X 4) (X 5)` is
extracted from `X = implicitCoeffs2D x φ W`. -/
noncomputable def implicitHessian2D {ι : Type*} [Fintype ι]
    (x : ι → Fin 2 → ℝ) (φ : (Fin 2 → ℝ) → ℝ) (W : Fin 6 → ι → ℝ) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  let X := implicitCoeffs2D x φ W
  (2 : ℝ) • quadratic2DMatrix (X 3) (X 4) (X 5)

/-- Definitional expansion of `implicitHessian2D`. -/
theorem implicitHessian2D_def {ι : Type*} [Fintype ι]
    (x : ι → Fin 2 → ℝ) (φ : (Fin 2 → ℝ) → ℝ) (W : Fin 6 → ι → ℝ) :
    implicitHessian2D x φ W =
      let X := implicitCoeffs2D x φ W
      (2 : ℝ) • quadratic2DMatrix (X 3) (X 4) (X 5) :=
  rfl

/-- `implicitHessian2D x φ W` is always symmetric. -/
theorem isSymm_implicitHessian2D {ι : Type*} [Fintype ι]
    (x : ι → Fin 2 → ℝ) (φ : (Fin 2 → ℝ) → ℝ) (W : Fin 6 → ι → ℝ) :
    (implicitHessian2D x φ W).IsSymm := by
  rw [implicitHessian2D_def]
  exact (isSymm_quadratic2DMatrix _ _ _).smul 2

/-- When `(implicitMatrix2D x W).det ≠ 0`, `implicitCoeffs2D` recovers
`![a, b₁, b₂, c₁₁, c₁₂, c₂₂]` exactly on `quadratic2D a b₁ b₂ c₁₁ c₁₂ c₂₂`. -/
theorem implicitCoeffs2D_quadratic {ι : Type*} [Fintype ι]
    {x : ι → Fin 2 → ℝ} {W : Fin 6 → ι → ℝ} (hdet : (implicitMatrix2D x W).det ≠ 0)
    (a b₁ b₂ c₁₁ c₁₂ c₂₂ : ℝ) :
    implicitCoeffs2D x (quadratic2D a b₁ b₂ c₁₁ c₁₂ c₂₂) W =
      ![a, b₁, b₂, c₁₁, c₁₂, c₂₂] := by
  rw [implicitCoeffs2D_def, ← implicitMatrix2D_mulVec_quadratic2D]
  exact inv_mulVec_cancel_of_det_ne_zero hdet ![a, b₁, b₂, c₁₁, c₁₂, c₂₂]

/-- When `(implicitMatrix2D x W).det ≠ 0`, `implicitGradient2D` recovers `b + 2 C x₀` on
`quadratic2D a b₁ b₂ c₁₁ c₁₂ c₂₂`. -/
theorem implicitGradient2D_quadratic {ι : Type*} [Fintype ι]
    {x : ι → Fin 2 → ℝ} {W : Fin 6 → ι → ℝ} (hdet : (implicitMatrix2D x W).det ≠ 0)
    (a b₁ b₂ c₁₁ c₁₂ c₂₂ : ℝ) (x₀ : EuclideanSpace ℝ (Fin 2)) :
    implicitGradient2D x (quadratic2D a b₁ b₂ c₁₁ c₁₂ c₂₂) W x₀ =
      quadratic2DVec b₁ b₂ +
        (2 : ℝ) • WithLp.toLp 2 (quadratic2DMatrix c₁₁ c₁₂ c₂₂ *ᵥ x₀.ofLp) := by
  rw [implicitGradient2D_def, implicitCoeffs2D_quadratic hdet]
  rfl

/-- When `(implicitMatrix2D x W).det ≠ 0`, `implicitGradient2D` equals the exact Euclidean
gradient `gradient (fun y ↦ quadratic2D a b₁ b₂ c₁₁ c₁₂ c₂₂ y.ofLp) x₀`. -/
theorem implicitGradient2D_quadratic_eq_gradient {ι : Type*} [Fintype ι]
    {x : ι → Fin 2 → ℝ} {W : Fin 6 → ι → ℝ} (hdet : (implicitMatrix2D x W).det ≠ 0)
    (a b₁ b₂ c₁₁ c₁₂ c₂₂ : ℝ) (x₀ : EuclideanSpace ℝ (Fin 2)) :
    implicitGradient2D x (quadratic2D a b₁ b₂ c₁₁ c₁₂ c₂₂) W x₀ =
      gradient (fun y : EuclideanSpace ℝ (Fin 2) ↦
        quadratic2D a b₁ b₂ c₁₁ c₁₂ c₂₂ y.ofLp) x₀ := by
  rw [implicitGradient2D_quadratic hdet, gradient_quadratic2D]

/-- When `(implicitMatrix2D x W).det ≠ 0`, `implicitHessian2D` recovers `2 C` on
`quadratic2D a b₁ b₂ c₁₁ c₁₂ c₂₂`. -/
theorem implicitHessian2D_quadratic {ι : Type*} [Fintype ι]
    {x : ι → Fin 2 → ℝ} {W : Fin 6 → ι → ℝ} (hdet : (implicitMatrix2D x W).det ≠ 0)
    (a b₁ b₂ c₁₁ c₁₂ c₂₂ : ℝ) :
    implicitHessian2D x (quadratic2D a b₁ b₂ c₁₁ c₁₂ c₂₂) W =
      (2 : ℝ) • quadratic2DMatrix c₁₁ c₁₂ c₂₂ := by
  rw [implicitHessian2D_def, implicitCoeffs2D_quadratic hdet]
  rfl

/-- When `(implicitMatrix2D x W).det ≠ 0`, entry `(α, β)` of `implicitHessian2D` equals the
exact second partial derivative of `quadratic2D a b₁ b₂ c₁₁ c₁₂ c₂₂` at `x₀`. -/
theorem implicitHessian2D_quadratic_eq_secondPartial {ι : Type*} [Fintype ι]
    {x : ι → Fin 2 → ℝ} {W : Fin 6 → ι → ℝ} (hdet : (implicitMatrix2D x W).det ≠ 0)
    (a b₁ b₂ c₁₁ c₁₂ c₂₂ : ℝ) (x₀ : EuclideanSpace ℝ (Fin 2)) (α β : Fin 2) :
    implicitHessian2D x (quadratic2D a b₁ b₂ c₁₁ c₁₂ c₂₂) W α β =
      fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 2) ↦
        gradient (fun z : EuclideanSpace ℝ (Fin 2) ↦
          quadratic2D a b₁ b₂ c₁₁ c₁₂ c₂₂ z.ofLp) y α) x₀ (EuclideanSpace.single β 1) := by
  rw [implicitHessian2D_quadratic hdet, secondPartial_quadratic2D]
  rfl

/-- Unnormalized 2D radial Gaussian KBR kernel weight
`exp(-((x i 0 - c 0) ^ 2 + (x i 1 - c 1) ^ 2) / θ)` at evaluation center `c` and bandwidth `θ`.
-/
noncomputable def gaussianUnnorm2D {ι : Type*} (x : ι → Fin 2 → ℝ) (θ : ℝ)
    (c : Fin 2 → ℝ) (i : ι) : ℝ :=
  Real.exp (-((x i 0 - c 0) ^ 2 + (x i 1 - c 1) ^ 2) / θ)

/-- Definitional expansion of `gaussianUnnorm2D`. -/
theorem gaussianUnnorm2D_def {ι : Type*} (x : ι → Fin 2 → ℝ) (θ : ℝ)
    (c : Fin 2 → ℝ) (i : ι) :
    gaussianUnnorm2D x θ c i = Real.exp (-((x i 0 - c 0) ^ 2 + (x i 1 - c 1) ^ 2) / θ) :=
  rfl

/-- `gaussianUnnorm2D` coincides with the canonical Gaussian radial basis kernel
`RadialBasis.gaussianKernel` at shape parameter `1 / θ` on `EuclideanSpace ℝ (Fin 2)`. -/
theorem gaussianUnnorm2D_eq_gaussianKernel {ι : Type*} (x : ι → Fin 2 → ℝ) (θ : ℝ)
    (c : Fin 2 → ℝ) (i : ι) :
    gaussianUnnorm2D x θ c i =
      RadialBasis.gaussianKernel (1 / θ) (WithLp.toLp 2 (x i)) (WithLp.toLp 2 c) := by
  rw [gaussianUnnorm2D_def, RadialBasis.gaussianKernel_def, EuclideanSpace.norm_sq_eq]
  simp only [Fin.sum_univ_two, PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
  congr 1
  ring

/-- Strict positivity of `gaussianUnnorm2D`. -/
theorem gaussianUnnorm2D_pos {ι : Type*} (x : ι → Fin 2 → ℝ) (θ : ℝ)
    (c : Fin 2 → ℝ) (i : ι) : 0 < gaussianUnnorm2D x θ c i :=
  Real.exp_pos _

/-- Normalized 2D radial Gaussian KBR kernel weight
`gaussianUnnorm2D x θ c i / ∑ j, gaussianUnnorm2D x θ c j`. -/
noncomputable def gaussianKBRWeight2D {ι : Type*} [Fintype ι] (x : ι → Fin 2 → ℝ) (θ : ℝ)
    (c : Fin 2 → ℝ) (i : ι) : ℝ :=
  gaussianUnnorm2D x θ c i / ∑ j, gaussianUnnorm2D x θ c j

/-- Definitional expansion of `gaussianKBRWeight2D`. -/
theorem gaussianKBRWeight2D_def {ι : Type*} [Fintype ι] (x : ι → Fin 2 → ℝ) (θ : ℝ)
    (c : Fin 2 → ℝ) (i : ι) :
    gaussianKBRWeight2D x θ c i =
      gaussianUnnorm2D x θ c i / ∑ j, gaussianUnnorm2D x θ c j :=
  rfl

private theorem sum_gaussianUnnorm2D_pos {ι : Type*} [Fintype ι] [Nonempty ι]
    (x : ι → Fin 2 → ℝ) (θ : ℝ) (c : Fin 2 → ℝ) :
    0 < ∑ j, gaussianUnnorm2D x θ c j :=
  Finset.sum_pos (fun j _ ↦ gaussianUnnorm2D_pos x θ c j) Finset.univ_nonempty

/-- Strict positivity of normalized 2D Gaussian KBR weights when `ι` is nonempty. -/
theorem gaussianKBRWeight2D_pos {ι : Type*} [Fintype ι] [Nonempty ι]
    (x : ι → Fin 2 → ℝ) (θ : ℝ) (c : Fin 2 → ℝ) (i : ι) :
    0 < gaussianKBRWeight2D x θ c i :=
  div_pos (gaussianUnnorm2D_pos x θ c i) (sum_gaussianUnnorm2D_pos x θ c)

/-- Normalized 2D Gaussian KBR weights sum to `1` when `ι` is nonempty. -/
@[simp, grind =]
theorem sum_gaussianKBRWeight2D_eq_one {ι : Type*} [Fintype ι] [Nonempty ι]
    (x : ι → Fin 2 → ℝ) (θ : ℝ) (c : Fin 2 → ℝ) :
    ∑ i, gaussianKBRWeight2D x θ c i = 1 := by
  simp_rw [gaussianKBRWeight2D_def, ← Finset.sum_div]
  exact div_self (sum_gaussianUnnorm2D_pos x θ c).ne'

private lemma exp_neg_mul_log2 (n : ℕ) :
    Real.exp (-((n : ℝ) * Real.log 2)) = (1 / 2 : ℝ) ^ n := by
  have harg : -((n : ℝ) * Real.log 2) = (n : ℝ) * Real.log (1 / 2) := by
    rw [show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num, Real.log_inv]
    ring
  rw [harg, Real.exp_nat_mul, Real.exp_log (by norm_num)]

private lemma implicitScheme2D_gaussian_gram_det_ne_zero :
    (let x : Fin 6 → Fin 2 → ℝ := fun k ↦
      if k = 0 then ![0, 0]
      else if k = 1 then ![1, 0]
      else if k = 2 then ![0, 1]
      else if k = 3 then ![-1, 0]
      else if k = 4 then ![0, -1]
      else ![1, 1]
    let θ : ℝ := 1 / Real.log 2
    let U : Matrix (Fin 6) (Fin 6) ℝ := Matrix.of fun k i ↦ gaussianUnnorm2D x θ (x k) i
    U.det ≠ 0) := by
  intro x θ U
  let Urat : Matrix (Fin 6) (Fin 6) ℝ := Matrix.of fun k i ↦
    if k = 0 then ![1, 1 / 2, 1 / 2, 1 / 2, 1 / 2, 1 / 4] i
    else if k = 1 then ![1 / 2, 1, 1 / 4, 1 / 16, 1 / 4, 1 / 2] i
    else if k = 2 then ![1 / 2, 1 / 4, 1, 1 / 4, 1 / 16, 1 / 2] i
    else if k = 3 then ![1 / 2, 1 / 16, 1 / 4, 1, 1 / 4, 1 / 32] i
    else if k = 4 then ![1 / 2, 1 / 4, 1 / 16, 1 / 4, 1, 1 / 32] i
    else ![1 / 4, 1 / 2, 1 / 2, 1 / 32, 1 / 32, 1] i
  have h1 : Real.exp (-Real.log 2) = 1 / 2 := by
    rw [Real.exp_neg, Real.exp_log (by norm_num), one_div]
  have h2 : Real.exp (-(2 * Real.log 2)) = 1 / 4 := by
    simpa [Nat.cast_ofNat] using (exp_neg_mul_log2 2).trans (by norm_num)
  have h4 : Real.exp (-(4 * Real.log 2)) = 1 / 16 := by
    simpa [Nat.cast_ofNat] using (exp_neg_mul_log2 4).trans (by norm_num)
  have h5 : Real.exp (-(5 * Real.log 2)) = 1 / 32 := by
    simpa [Nat.cast_ofNat] using (exp_neg_mul_log2 5).trans (by norm_num)
  have hU_eq : U = Urat := by
    ext k i
    simp only [U, Urat, Matrix.of_apply, gaussianUnnorm2D_def]
    fin_cases k <;> fin_cases i <;>
    · dsimp [x, θ]
      first
      | (norm_num; done)
      | (norm_num; exact h1)
      | (norm_num; exact h2)
      | (norm_num; exact h4)
      | (norm_num; exact h5)
  let Uinv : Matrix (Fin 6) (Fin 6) ℝ := Matrix.of fun k i ↦
    if k = 0 then ![26 / 9, -10 / 9, -10 / 9, -8 / 9, -8 / 9, 4 / 9] i
    else if k = 1 then ![-10 / 9, 28 / 15, 4 / 9, 16 / 45, 0, -8 / 9] i
    else if k = 2 then ![-10 / 9, 4 / 9, 28 / 15, 0, 16 / 45, -8 / 9] i
    else if k = 3 then ![-8 / 9, 16 / 45, 0, 64 / 45, 0, 0] i
    else if k = 4 then ![-8 / 9, 0, 16 / 45, 0, 64 / 45, 0] i
    else ![4 / 9, -8 / 9, -8 / 9, 0, 0, 16 / 9] i
  have hmul : Uinv * Urat = 1 := by
    ext k j
    rw [Matrix.mul_apply, Fin.sum_univ_six, Matrix.one_apply]
    fin_cases k <;> fin_cases j <;>
    · simp only [Uinv, Urat, Matrix.of_apply]
      norm_num
  have hdet : Uinv.det * Urat.det = 1 := by
    rw [← Matrix.det_mul, hmul, Matrix.det_one]
  rw [hU_eq]
  intro h0
  rw [h0, mul_zero] at hdet
  norm_num at hdet

/-- Genuine 2D Gaussian KBR joint non-vacuity witness on the 6-point stencil
`{(0, 0), (1, 0), (0, 1), (-1, 0), (0, -1), (1, 1)}` with bandwidth `θ = 1 / Real.log 2 > 0`
and perturbed centers matching the six stencil nodes: all kernel weights are strictly positive and
row-normalized (`gaussianKBRWeight2D`), the `6 × 6` moment matrix `implicitMatrix2D x W` is
nonsingular, and `implicitCoeffs2D`, `implicitGradient2D`, and `implicitHessian2D` recover exact
coefficients, Euclidean gradient, and second partial derivatives of every 2D quadratic field. -/
theorem implicitScheme2D_gaussian_witness :
    let x : Fin 6 → Fin 2 → ℝ := fun k ↦
      if k = 0 then ![0, 0]
      else if k = 1 then ![1, 0]
      else if k = 2 then ![0, 1]
      else if k = 3 then ![-1, 0]
      else if k = 4 then ![0, -1]
      else ![1, 1]
    let θ : ℝ := 1 / Real.log 2
    let W : Fin 6 → Fin 6 → ℝ := fun k ↦ gaussianKBRWeight2D x θ (x k)
    0 < θ ∧
      (∀ k i, 0 < W k i) ∧
      (∀ k, ∑ i, W k i = 1) ∧
      (implicitMatrix2D x W).det ≠ 0 ∧
      ∀ (a b₁ b₂ c₁₁ c₁₂ c₂₂ : ℝ) (x₀ : EuclideanSpace ℝ (Fin 2)),
        implicitCoeffs2D x (quadratic2D a b₁ b₂ c₁₁ c₁₂ c₂₂) W =
          ![a, b₁, b₂, c₁₁, c₁₂, c₂₂] ∧
        implicitGradient2D x (quadratic2D a b₁ b₂ c₁₁ c₁₂ c₂₂) W x₀ =
          gradient (fun y : EuclideanSpace ℝ (Fin 2) ↦
            quadratic2D a b₁ b₂ c₁₁ c₁₂ c₂₂ y.ofLp) x₀ ∧
        ∀ α β : Fin 2,
          implicitHessian2D x (quadratic2D a b₁ b₂ c₁₁ c₁₂ c₂₂) W α β =
            fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 2) ↦
              gradient (fun z : EuclideanSpace ℝ (Fin 2) ↦
                quadratic2D a b₁ b₂ c₁₁ c₁₂ c₂₂ z.ofLp) y α) x₀ (EuclideanSpace.single β 1) := by
  intro x θ W
  have hθ : 0 < θ := one_div_pos.mpr (Real.log_pos (by norm_num))
  have hW_pos : ∀ k i, 0 < W k i := fun k i ↦ gaussianKBRWeight2D_pos x θ (x k) i
  have hW_sum : ∀ k, ∑ i, W k i = 1 := fun k ↦ sum_gaussianKBRWeight2D_eq_one x θ (x k)
  let d : Fin 6 → ℝ := fun k ↦ (∑ j : Fin 6, gaussianUnnorm2D x θ (x k) j)⁻¹
  let U : Matrix (Fin 6) (Fin 6) ℝ := Matrix.of fun k i ↦ gaussianUnnorm2D x θ (x k) i
  let Id6 : Fin 6 → Fin 6 → ℝ := fun k i ↦ if i = k then 1 else 0
  let Phi : Matrix (Fin 6) (Fin 6) ℝ := implicitMatrix2D x Id6
  have hPhi_det : Phi.det ≠ 0 := by
    intro hdet0
    obtain ⟨v, hv_ne, hv_mul⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet0
    have hrow : ∀ k : Fin 6, (Phi *ᵥ v) k = 0 := fun k ↦ congrFun hv_mul k
    have hr0 := hrow 0
    have hr1 := hrow 1
    have hr2 := hrow 2
    have hr3 := hrow 3
    have hr4 := hrow 4
    have hr5 := hrow 5
    simp only [Phi, Matrix.mulVec, dotProduct, Fin.sum_univ_six, implicitMatrix2D_apply_zero,
      implicitMatrix2D_apply_one, implicitMatrix2D_apply_two, implicitMatrix2D_apply_three,
      implicitMatrix2D_apply_four, implicitMatrix2D_apply_five] at hr0 hr1 hr2 hr3 hr4 hr5
    norm_num [x, Id6] at hr0 hr1 hr2 hr3 hr4 hr5
    apply hv_ne
    ext k
    fin_cases k <;> simp only [Pi.zero_apply, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;>
      linarith
  have hfac : implicitMatrix2D x W = Matrix.diagonal d * (U * Phi) := by
    ext k j
    rw [Matrix.diagonal_mul, Matrix.mul_apply, implicitMatrix2D_def, Matrix.of_apply]
    have hphi : ∀ i : Fin 6, Phi i j =
        (if j = 0 then 1
         else if j = 1 then x i 0
         else if j = 2 then x i 1
         else if j = 3 then (x i 0) ^ 2
         else if j = 4 then 2 * x i 0 * x i 1
         else (x i 1) ^ 2) := fun i ↦ by
      fin_cases j <;> simp [Phi, Id6]
    simp_rw [hphi]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [U, Matrix.of_apply, d, W, gaussianKBRWeight2D_def]
    ring
  have hd_det : (Matrix.diagonal d).det ≠ 0 := by
    rw [Matrix.det_diagonal]
    refine Finset.prod_ne_zero_iff.mpr fun k _ ↦ ?_
    exact inv_ne_zero (sum_gaussianUnnorm2D_pos x θ (x k)).ne'
  have hU_det : U.det ≠ 0 := implicitScheme2D_gaussian_gram_det_ne_zero
  have hdet : (implicitMatrix2D x W).det ≠ 0 := by
    rw [hfac, Matrix.det_mul, Matrix.det_mul]
    exact mul_ne_zero hd_det (mul_ne_zero hU_det hPhi_det)
  refine ⟨hθ, hW_pos, hW_sum, hdet, fun a b₁ b₂ c₁₁ c₁₂ c₂₂ x₀ ↦ ?_⟩
  exact ⟨implicitCoeffs2D_quadratic hdet a b₁ b₂ c₁₁ c₁₂ c₂₂,
    implicitGradient2D_quadratic_eq_gradient hdet a b₁ b₂ c₁₁ c₁₂ c₂₂ x₀,
    fun α β ↦ implicitHessian2D_quadratic_eq_secondPartial hdet a b₁ b₂ c₁₁ c₁₂ c₂₂ x₀ α β⟩

end Implicit2D

/-! ### 5. Equivalence with Non-Uniform 3-Point Finite Differences and Convergence Orders -/

section NonUniformFDEquivalence

private lemma implicitRHS1D_congr_stencil {ι : Type*} [Fintype ι]
    {x P PMinus PPlus : ι → ℝ} {f q : ℝ → ℝ} (hfq : ∀ i, q (x i) = f (x i)) :
    implicitRHS1D x f P PMinus PPlus = implicitRHS1D x q P PMinus PPlus := by
  have hsum : ∀ W : ι → ℝ, kbrWeightedSum x f W = kbrWeightedSum x q W := fun W ↦ by
    rw [kbrWeightedSum_def, kbrWeightedSum_def]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hfq i]
  ext k
  fin_cases k <;> simp [hsum]

private lemma implicitCoeffs1D_threePoint_eq (f : ℝ → ℝ) {x₀ hMinus hPlus : ℝ}
    {P PMinus PPlus : Fin 3 → ℝ}
    (hm : hMinus ≠ 0) (hp : hPlus ≠ 0) (hsum : hMinus + hPlus ≠ 0)
    (hdet : (implicitMatrix1D (![x₀ - hMinus, x₀, x₀ + hPlus] : Fin 3 → ℝ)
      P PMinus PPlus).det ≠ 0) :
    let a : ℝ := NumericalAnalysis.FiniteDifference.nonUniformFD2 f x₀ hMinus hPlus / 2
    let b : ℝ := NumericalAnalysis.FiniteDifference.nonUniformFD1 f x₀ hMinus hPlus - 2 * a * x₀
    let c₀ : ℝ := f x₀ - a * x₀ ^ 2 - b * x₀
    implicitCoeffs1D (![x₀ - hMinus, x₀, x₀ + hPlus] : Fin 3 → ℝ) f P PMinus PPlus =
      ![c₀, b, a] := by
  intro a b c₀
  have hfq : ∀ i : Fin 3,
      quadratic1D c₀ b a ((![x₀ - hMinus, x₀, x₀ + hPlus] : Fin 3 → ℝ) i) =
        f ((![x₀ - hMinus, x₀, x₀ + hPlus] : Fin 3 → ℝ) i) := by
    intro i
    fin_cases i
    · simp only [Fin.zero_eta, Matrix.cons_val_zero, quadratic1D_def, a, b, c₀,
        NumericalAnalysis.FiniteDifference.nonUniformFD1_def,
        NumericalAnalysis.FiniteDifference.nonUniformFD2_def]
      field_simp [hm, hp, hsum]
      ring
    · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero, quadratic1D_def,
        a, b, c₀]
      ring
    · simp only [Fin.reduceFinMk, Matrix.cons_val, quadratic1D_def, a, b, c₀,
        NumericalAnalysis.FiniteDifference.nonUniformFD1_def,
        NumericalAnalysis.FiniteDifference.nonUniformFD2_def]
      field_simp [hm, hp, hsum]
      ring
  have hrhs := implicitRHS1D_congr_stencil (P := P) (PMinus := PMinus) (PPlus := PPlus) hfq
  rw [implicitCoeffs1D_def, hrhs, ← implicitCoeffs1D_def,
    implicitCoeffs1D_quadratic hdet c₀ b a]

private lemma strictMono_threePointStencil {x₀ hMinus hPlus : ℝ}
    (hm : 0 < hMinus) (hp : 0 < hPlus) :
    StrictMono (![x₀ - hMinus, x₀, x₀ + hPlus] : Fin 3 → ℝ) := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;> linarith

/-- On any 3-point stencil `![x₀ - hMinus, x₀, x₀ + hPlus]` with `hMinus ≠ 0`, `hPlus ≠ 0`, and
`hMinus + hPlus ≠ 0`, the 1D implicit KBR gradient `implicitGradient1D` equals
`NumericalAnalysis.FiniteDifference.nonUniformFD1 f x₀ hMinus hPlus` whenever the implicit moment
matrix is nonsingular. -/
theorem implicitGradient1D_eq_nonUniformFD1 (f : ℝ → ℝ) {x₀ hMinus hPlus : ℝ}
    {P PMinus PPlus : Fin 3 → ℝ}
    (hm : hMinus ≠ 0) (hp : hPlus ≠ 0) (hsum : hMinus + hPlus ≠ 0)
    (hdet : (implicitMatrix1D (![x₀ - hMinus, x₀, x₀ + hPlus] : Fin 3 → ℝ)
      P PMinus PPlus).det ≠ 0) :
    implicitGradient1D (![x₀ - hMinus, x₀, x₀ + hPlus] : Fin 3 → ℝ) f P PMinus PPlus x₀ =
      NumericalAnalysis.FiniteDifference.nonUniformFD1 f x₀ hMinus hPlus := by
  rw [implicitGradient1D_def, implicitCoeffs1D_threePoint_eq f hm hp hsum hdet]
  simp only [Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.cons_val]
  ring

/-- On any 3-point stencil `![x₀ - hMinus, x₀, x₀ + hPlus]` with `hMinus ≠ 0`, `hPlus ≠ 0`, and
`hMinus + hPlus ≠ 0`, the 1D implicit KBR Laplacian `implicitLaplacian1D` equals
`NumericalAnalysis.FiniteDifference.nonUniformFD2 f x₀ hMinus hPlus` whenever the implicit moment
matrix is nonsingular. -/
theorem implicitLaplacian1D_eq_nonUniformFD2 (f : ℝ → ℝ) {x₀ hMinus hPlus : ℝ}
    {P PMinus PPlus : Fin 3 → ℝ}
    (hm : hMinus ≠ 0) (hp : hPlus ≠ 0) (hsum : hMinus + hPlus ≠ 0)
    (hdet : (implicitMatrix1D (![x₀ - hMinus, x₀, x₀ + hPlus] : Fin 3 → ℝ)
      P PMinus PPlus).det ≠ 0) :
    implicitLaplacian1D (![x₀ - hMinus, x₀, x₀ + hPlus] : Fin 3 → ℝ) f P PMinus PPlus =
      NumericalAnalysis.FiniteDifference.nonUniformFD2 f x₀ hMinus hPlus := by
  rw [implicitLaplacian1D_def, implicitCoeffs1D_threePoint_eq f hm hp hsum hdet]
  simp only [Matrix.cons_val]
  ring

/-- Second-order convergence bound for the 1D implicit Gaussian KBR gradient on a 3-point stencil
`![x₀ - hMinus, x₀, x₀ + hPlus]` with `0 < hMinus`, `0 < hPlus`, `0 < θ`, `xTilde : ℝ`, and
`ε ≠ 0`: for any `C^3` function `f` with `|iteratedDeriv 3 f| ≤ M` on `[x₀ - hMinus, x₀ + hPlus]`,
`|implicitGradient1D x f P PMinus PPlus x₀ - deriv f x₀| ≤ (M / 6) * (hMinus * hPlus)`. -/
theorem implicitGradient1D_gaussian_error_le {f : ℝ → ℝ} {x₀ hMinus hPlus M : ℝ}
    (hm : 0 < hMinus) (hp : 0 < hPlus) {θ : ℝ} (hθ : 0 < θ) (xTilde : ℝ) {ε : ℝ} (hε : ε ≠ 0)
    (hf : ContDiffOn ℝ 3 f (Set.Icc (x₀ - hMinus) (x₀ + hPlus)))
    (hM : ∀ y ∈ Set.Icc (x₀ - hMinus) (x₀ + hPlus), |iteratedDeriv 3 f y| ≤ M) :
    let x : Fin 3 → ℝ := ![x₀ - hMinus, x₀, x₀ + hPlus]
    let P := gaussianKBRWeight x θ xTilde
    let PMinus := gaussianKBRWeight x θ (xTilde - ε)
    let PPlus := gaussianKBRWeight x θ (xTilde + ε)
    |implicitGradient1D x f P PMinus PPlus x₀ - deriv f x₀| ≤ (M / 6) * (hMinus * hPlus) := by
  intro x P PMinus PPlus
  have hdet : (implicitMatrix1D x P PMinus PPlus).det ≠ 0 :=
    det_gaussianImplicitMatrix1D_ne_zero (strictMono_threePointStencil hm hp) hθ xTilde hε
  rw [implicitGradient1D_eq_nonUniformFD1 f hm.ne' hp.ne' (add_pos hm hp).ne' hdet]
  exact NumericalAnalysis.FiniteDifference.nonUniformFD1_error_le hm hp hf hM

/-- First-order convergence bound for the 1D implicit Gaussian KBR Laplacian on a 3-point stencil
`![x₀ - hMinus, x₀, x₀ + hPlus]` with `0 < hMinus`, `0 < hPlus`, `0 < θ`, `xTilde : ℝ`, and
`ε ≠ 0`: for any `C^3` function `f` with `|iteratedDeriv 3 f| ≤ M` on `[x₀ - hMinus, x₀ + hPlus]`,
`|implicitLaplacian1D x f P PMinus PPlus - deriv (deriv f) x₀| ≤ (M / 3) * max hMinus hPlus`. -/
theorem implicitLaplacian1D_gaussian_error_le {f : ℝ → ℝ} {x₀ hMinus hPlus M : ℝ}
    (hm : 0 < hMinus) (hp : 0 < hPlus) {θ : ℝ} (hθ : 0 < θ) (xTilde : ℝ) {ε : ℝ} (hε : ε ≠ 0)
    (hf : ContDiffOn ℝ 3 f (Set.Icc (x₀ - hMinus) (x₀ + hPlus)))
    (hM : ∀ y ∈ Set.Icc (x₀ - hMinus) (x₀ + hPlus), |iteratedDeriv 3 f y| ≤ M) :
    let x : Fin 3 → ℝ := ![x₀ - hMinus, x₀, x₀ + hPlus]
    let P := gaussianKBRWeight x θ xTilde
    let PMinus := gaussianKBRWeight x θ (xTilde - ε)
    let PPlus := gaussianKBRWeight x θ (xTilde + ε)
    |implicitLaplacian1D x f P PMinus PPlus - deriv (deriv f) x₀| ≤
      (M / 3) * max hMinus hPlus := by
  intro x P PMinus PPlus
  have hdet : (implicitMatrix1D x P PMinus PPlus).det ≠ 0 :=
    det_gaussianImplicitMatrix1D_ne_zero (strictMono_threePointStencil hm hp) hθ xTilde hε
  rw [implicitLaplacian1D_eq_nonUniformFD2 f hm.ne' hp.ne' (add_pos hm hp).ne' hdet]
  exact NumericalAnalysis.FiniteDifference.nonUniformFD2_error_le hm hp hf hM

end NonUniformFDEquivalence

end Papers.arxiv_2603_06380
