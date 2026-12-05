module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Jean-Pierre Delmas and Habti Abeida, "The Gaussian data assumption does not always lead to the
largest CRB" (arXiv metadata title: "The Gaussian data assumption does not always lead to the
largest Cramér-Rao bound"), arXiv:2604.06974 (v2), https://arxiv.org/abs/2604.06974. Original
paper copyright (c) 2026 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import PaperLib.LinearAlgebra.Matrix.Kronecker
public import PaperLib.Statistics.Whitening.Basic
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Vec
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Distributions.Gaussian.Real
public import TauCeti.LinearAlgebra.Matrix.SchurComplement
public import TauCeti.Probability.Distributions.Gaussian.Affine
public import TauCeti.Probability.Distributions.Gaussian.Density
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.MeasureTheory.Group.Integral
import TauCeti.MeasureTheory.Measure.WithDensity
import TauCeti.Probability.Density
import TauCeti.Probability.Distributions.Gaussian.Pi

/-!
# Multivariate Location-Scale Model, Pushforward Measures, and Kronecker Identities

Formalization of Section IV-A (Equation (1)), Loewner matrix inversion reversal, block-diagonal
inversion (Equation (4)), measure-level pushforward linkage to `multivariateGaussian`, and the
Kronecker-vectorization identity from Jean-Pierre Delmas and Habti Abeida, *"The Gaussian data
assumption does not always lead to the largest Cramér-Rao bound"* (`arXiv:2604.06974v2`,
`paper4.tex`).

## Main declarations

- `posDef_of_posDef_of_posSemidef_sub`, `posSemidef_inv_sub_inv_of_posDef`, `inv_le_inv_of_posDef`:
  Loewner order preservation and inversion reversal $0 < A \le B \implies B^{-1} \le A^{-1}$.
- `inv_fromBlocks_zero_of_isUnit`, `inv_fromBlocks_zero_of_posDef`,
  `toBlocks₁₁_inv_fromBlocks_zero_of_posDef`, `toBlocks₂₂_inv_fromBlocks_zero_of_posDef`:
  block-diagonal Fisher information matrix inversion (Equation (4)).
- `covSqrt_diagonal_of_pos`, `posDefInvSqrt_diagonal_of_pos`, `det_covSqrt_of_posDef`:
  matrix square-root evaluation and determinant identities.
- `IsIdentifiableParam`, `normalizedVec`, `locationScaleVec`, `locationScalePDF`,
  `locationScalePDF_symm_about_mean_iff`, `stdGaussianNormalizedPDF`, `densityMeasure`,
  `map_locationScaleVec_densityMeasure`, `densityMeasure_stdGaussianNormalizedPDF_eq_pi`,
  `map_toLp_densityMeasure_locationScalePDF_stdGaussian`:
  location-scale parameterization (Equation (1)), pushforward measure linkage, and correspondence
  with `TauCeti.Probability.multivariateGaussian`.
- `kroneckerIdentityVec`, `mulVec_apply_eq_sum_vec`, `mulVec_eq_kronecker_vec`,
  `normalizedVec_eq_kronecker_vec`, `kroneckerIdentityVec_eq_kronecker_mulVec`:
  Kronecker-vectorization identities used in the score derivations.
-/

public section

namespace Papers.arxiv_2604_06974

open MeasureTheory ProbabilityTheory Matrix
open scoped Matrix MatrixOrder Kronecker ENNReal NNReal

/-! ### 1. Positive-definite Loewner order reversal and block-diagonal inversion -/

section LoewnerOrderAndBlocks

/-- If `A` is positive definite and `B - A` is positive semidefinite (`A ≤ B` in the Loewner order),
then `B` is positive definite. -/
theorem posDef_of_posDef_of_posSemidef_sub {ι : Type*} {A B : Matrix ι ι ℝ}
    (hA : A.PosDef) (hAB : (B - A).PosSemidef) :
    B.PosDef := by
  have h : B = A + (B - A) := (add_sub_cancel A B).symm
  rw [h]
  exact hA.add_posSemidef hAB

variable {ι q₁ q₂ : Type*} [Fintype ι] [Fintype q₁] [Fintype q₂]

/-- **Loewner order reversal for positive-definite matrix inverses**: if `A` is positive definite
and `B - A` is positive semidefinite, then `A⁻¹ - B⁻¹` is positive semidefinite. -/
theorem posSemidef_inv_sub_inv_of_posDef [DecidableEq ι] {A B : Matrix ι ι ℝ}
    (hA : A.PosDef) (hAB : (B - A).PosSemidef) :
    (A⁻¹ - B⁻¹).PosSemidef := by
  have hB : B.PosDef := posDef_of_posDef_of_posSemidef_sub hA hAB
  have hAdet : IsUnit A.det := isUnit_iff_ne_zero.mpr hA.det_pos.ne'
  have hBdet : IsUnit B.det := isUnit_iff_ne_zero.mpr hB.det_pos.ne'
  let L₁ : Matrix (ι ⊕ ι) ι ℝ := Matrix.fromRows 1 0
  let L₂ : Matrix (ι ⊕ ι) ι ℝ := Matrix.fromRows A 1
  have hM₁ : (L₁ * (B - A) * L₁ᴴ).PosSemidef := hAB.mul_mul_conjTranspose_same L₁
  have hM₂ : (L₂ * A⁻¹ * L₂ᴴ).PosSemidef := hA.inv.posSemidef.mul_mul_conjTranspose_same L₂
  have hL₁ : L₁ * (B - A) * L₁ᴴ = Matrix.fromBlocks (B - A) 0 0 0 := by
    dsimp [L₁]
    rw [conjTranspose_fromRows_eq_fromCols_conjTranspose, conjTranspose_one, conjTranspose_zero,
      fromRows_mul, fromRows_mul_fromCols]
    simp
  have hL₂ : L₂ * A⁻¹ * L₂ᴴ = Matrix.fromBlocks A 1 1 A⁻¹ := by
    dsimp [L₂]
    rw [conjTranspose_fromRows_eq_fromCols_conjTranspose, hA.isHermitian.eq, conjTranspose_one,
      fromRows_mul, fromRows_mul_fromCols]
    simp only [Matrix.one_mul, Matrix.mul_one, mul_nonsing_inv _ hAdet, nonsing_inv_mul _ hAdet]
  have hM : (Matrix.fromBlocks B 1 (1 : Matrix ι ι ℝ)ᴴ A⁻¹).PosSemidef := by
    have hsum : (L₁ * (B - A) * L₁ᴴ) + (L₂ * A⁻¹ * L₂ᴴ) =
        Matrix.fromBlocks B 1 (1 : Matrix ι ι ℝ)ᴴ A⁻¹ := by
      rw [hL₁, hL₂, fromBlocks_add]
      simp
    rw [← hsum]
    exact hM₁.add hM₂
  have hBinv : B⁻¹ * B * B⁻¹ = B⁻¹ := by rw [nonsing_inv_mul _ hBdet, Matrix.one_mul]
  simpa [conjTranspose_one, Matrix.one_mul, Matrix.mul_one] using
    hM.schur_complement₁₁ hB.inv.isHermitian hBinv

/-- In `MatrixOrder`, if `A` is positive definite and `A ≤ B`, then `B⁻¹ ≤ A⁻¹`. -/
theorem inv_le_inv_of_posDef [DecidableEq ι] {A B : Matrix ι ι ℝ}
    (hA : A.PosDef) (hAB : A ≤ B) :
    B⁻¹ ≤ A⁻¹ := by
  rw [Matrix.le_iff] at hAB ⊢
  exact posSemidef_inv_sub_inv_of_posDef hA hAB

/-- The inverse of a block-diagonal matrix with invertible diagonal blocks `I₁₁` and `I₂₂` is the
block-diagonal matrix of their inverses (`\label{eq:CRB theta1 theta2}`, Eq. (4)). -/
theorem inv_fromBlocks_zero_of_isUnit [DecidableEq q₁] [DecidableEq q₂]
    {I₁₁ : Matrix q₁ q₁ ℝ} {I₂₂ : Matrix q₂ q₂ ℝ} (h₁ : IsUnit I₁₁) (h₂ : IsUnit I₂₂) :
    (Matrix.fromBlocks I₁₁ 0 0 I₂₂)⁻¹ = Matrix.fromBlocks I₁₁⁻¹ 0 0 I₂₂⁻¹ := by
  have hiff : IsUnit I₁₁ ↔ IsUnit I₂₂ := ⟨fun _ ↦ h₂, fun _ ↦ h₁⟩
  simpa using Matrix.inv_fromBlocks_zero₂₁_of_isUnit_iff I₁₁ 0 I₂₂ hiff

/-- The inverse of a block-diagonal matrix with positive-definite diagonal blocks `I₁₁` and `I₂₂`
is the block-diagonal matrix of their inverses (`\label{eq:CRB theta1 theta2}`, Eq. (4)). -/
theorem inv_fromBlocks_zero_of_posDef [DecidableEq q₁] [DecidableEq q₂]
    {I₁₁ : Matrix q₁ q₁ ℝ} {I₂₂ : Matrix q₂ q₂ ℝ} (h₁ : I₁₁.PosDef) (h₂ : I₂₂.PosDef) :
    (Matrix.fromBlocks I₁₁ 0 0 I₂₂)⁻¹ = Matrix.fromBlocks I₁₁⁻¹ 0 0 I₂₂⁻¹ :=
  inv_fromBlocks_zero_of_isUnit h₁.isUnit h₂.isUnit

/-- The `(1,1)` block of the inverse of a block-diagonal Fisher information matrix with
positive-definite blocks `I₁₁` and `I₂₂` is `I₁₁⁻¹` (`\label{eq:CRB theta1 theta2}`, Eq. (4)). -/
theorem toBlocks₁₁_inv_fromBlocks_zero_of_posDef [DecidableEq q₁] [DecidableEq q₂]
    {I₁₁ : Matrix q₁ q₁ ℝ} {I₂₂ : Matrix q₂ q₂ ℝ} (h₁ : I₁₁.PosDef) (h₂ : I₂₂.PosDef) :
    ((Matrix.fromBlocks I₁₁ 0 0 I₂₂)⁻¹).toBlocks₁₁ = I₁₁⁻¹ := by
  rw [inv_fromBlocks_zero_of_posDef h₁ h₂, Matrix.toBlocks_fromBlocks₁₁]

/-- The `(2,2)` block of the inverse of a block-diagonal Fisher information matrix with
positive-definite blocks `I₁₁` and `I₂₂` is `I₂₂⁻¹` (`\label{eq:CRB theta1 theta2}`, Eq. (4)). -/
theorem toBlocks₂₂_inv_fromBlocks_zero_of_posDef [DecidableEq q₁] [DecidableEq q₂]
    {I₁₁ : Matrix q₁ q₁ ℝ} {I₂₂ : Matrix q₂ q₂ ℝ} (h₁ : I₁₁.PosDef) (h₂ : I₂₂.PosDef) :
    ((Matrix.fromBlocks I₁₁ 0 0 I₂₂)⁻¹).toBlocks₂₂ = I₂₂⁻¹ := by
  rw [inv_fromBlocks_zero_of_posDef h₁ h₂, Matrix.toBlocks_fromBlocks₂₂]

end LoewnerOrderAndBlocks

/-! ### 2. Matrix square-root evaluators and determinant identity -/

section MatrixSqrtHelpers

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- For a positive-definite diagonal matrix `Matrix.diagonal d` with `∀ i, 0 < d i`, its unique
positive-semidefinite square root `Matrix.covSqrt` is `Matrix.diagonal (fun i ↦ √(d i))`. -/
theorem covSqrt_diagonal_of_pos {d : ι → ℝ} (hd : ∀ i, 0 < d i) :
    Matrix.covSqrt (Matrix.diagonal d) = Matrix.diagonal (fun i ↦ Real.sqrt (d i)) := by
  have hS : (Matrix.diagonal d).PosDef := Matrix.PosDef.diagonal hd
  have hB : (Matrix.diagonal (fun i ↦ Real.sqrt (d i))).PosDef :=
    Matrix.PosDef.diagonal fun i ↦ Real.sqrt_pos.mpr (hd i)
  symm
  rw [hS.posSemidef.eq_covSqrt_iff hB.posSemidef, Matrix.diagonal_mul_diagonal]
  ext i j
  by_cases hij : i = j
  · subst hij; simp [Real.mul_self_sqrt (hd i).le]
  · simp [hij]

/-- For a positive-definite diagonal matrix `Matrix.diagonal d` with `∀ i, 0 < d i`, its inverse
square root `Matrix.posDefInvSqrt` is `Matrix.diagonal (fun i ↦ (√(d i))⁻¹)`. -/
theorem posDefInvSqrt_diagonal_of_pos {d : ι → ℝ} (hd : ∀ i, 0 < d i) :
    Matrix.posDefInvSqrt (Matrix.diagonal d) =
      Matrix.diagonal (fun i ↦ (Real.sqrt (d i))⁻¹) := by
  have hS : (Matrix.diagonal d).PosDef := Matrix.PosDef.diagonal hd
  have hV : Matrix.varDiag (Matrix.diagonal d) = Matrix.diagonal d := by
    ext i j; by_cases hij : i = j <;> simp [hij]
  have hVI : Matrix.varDiagInvSqrt (Matrix.diagonal d) =
      Matrix.diagonal (fun i ↦ (Real.sqrt (d i))⁻¹) := by
    ext i j; by_cases hij : i = j <;> simp [hij]
  symm
  rw [hS.eq_posDefInvSqrt_iff (hVI ▸ hS.posDef_varDiagInvSqrt.posSemidef),
    ← hVI, hS.varDiagInvSqrt_mul_self, hV]

/-- Determinant of the covariance square root: `(Matrix.covSqrt S).det = Real.sqrt S.det` for any
positive-definite real matrix `S`. -/
theorem det_covSqrt_of_posDef {S : Matrix ι ι ℝ} (hS : S.PosDef) :
    (Matrix.covSqrt S).det = Real.sqrt S.det := by
  have hsq : S.det = (Matrix.covSqrt S).det ^ 2 := by
    conv_lhs => rw [← hS.posSemidef.covSqrt_mul_self]
    rw [Matrix.det_mul, sq]
  rw [hsq, Real.sqrt_sq hS.posDef_covSqrt.det_pos.le]

end MatrixSqrtHelpers

/-! ### 3. Section IV-A: Location-scale parameterization and pushforward measures -/

section LocationScaleModel

/-- A parameter mapping `f : Θ → α` (such as
$\boldsymbol{\theta}_1 \mapsto \mathbf{m}(\boldsymbol{\theta}_1)$ or
$\boldsymbol{\theta}_2 \mapsto \mathbf{\Sigma}(\boldsymbol{\theta}_2)$) is *identifiable* if it is
injective (`\label{sec:problem statement and parameterization}`, Footnote 1, line 160). -/
def IsIdentifiableParam {Θ α : Type*} (f : Θ → α) : Prop :=
  Function.Injective f

theorem isIdentifiableParam_def {Θ α : Type*} (f : Θ → α) :
    IsIdentifiableParam f ↔ Function.Injective f := Iff.rfl

@[simp, grind =]
theorem isIdentifiableParam_iff {Θ α : Type*} {f : Θ → α} :
    IsIdentifiableParam f ↔ Function.Injective f := Iff.rfl

variable {ι : Type*} [Fintype ι]

/-- The normalized (whitened) vector $\mathbf{y} = \mathbf{\Sigma}^{-1/2}(\mathbf{x} - \mathbf{m})$
associated to location $\mathbf{m}$ and covariance matrix $\mathbf{\Sigma}$
(`\label{sec:problem statement and parameterization}`, line 163). -/
noncomputable def normalizedVec [DecidableEq ι]
    (m : ι → ℝ) (S : Matrix ι ι ℝ) (x : ι → ℝ) : ι → ℝ :=
  Matrix.posDefInvSqrt S *ᵥ (x - m)

theorem normalizedVec_apply [DecidableEq ι]
    (m : ι → ℝ) (S : Matrix ι ι ℝ) (x : ι → ℝ) (i : ι) :
    normalizedVec m S x i = (Matrix.posDefInvSqrt S *ᵥ (x - m)) i := by rfl

@[simp, grind =]
theorem normalizedVec_self [DecidableEq ι] (m : ι → ℝ) (S : Matrix ι ι ℝ) :
    normalizedVec m S m = 0 := by simp [normalizedVec]

@[simp, grind =]
theorem normalizedVec_add_right [DecidableEq ι]
    (m : ι → ℝ) (S : Matrix ι ι ℝ) (u : ι → ℝ) :
    normalizedVec m S (m + u) = Matrix.posDefInvSqrt S *ᵥ u := by simp [normalizedVec]

@[simp, grind =]
theorem normalizedVec_sub_right [DecidableEq ι]
    (m : ι → ℝ) (S : Matrix ι ι ℝ) (u : ι → ℝ) :
    normalizedVec m S (m - u) = -(Matrix.posDefInvSqrt S *ᵥ u) := by
  rw [normalizedVec, sub_sub_cancel_left, Matrix.mulVec_neg]

/-- The inverse location-scale transformation
$\mathbf{x} = \mathbf{m} + \mathbf{\Sigma}^{1/2}\mathbf{y}$ mapping a normalized vector
$\mathbf{y}$ back to the observation space. -/
noncomputable def locationScaleVec (m : ι → ℝ) (S : Matrix ι ι ℝ) (y : ι → ℝ) : ι → ℝ :=
  m + Matrix.covSqrt S *ᵥ y

theorem locationScaleVec_def (m : ι → ℝ) (S : Matrix ι ι ℝ) (y : ι → ℝ) :
    locationScaleVec m S y = m + Matrix.covSqrt S *ᵥ y := by rfl

theorem locationScaleVec_apply (m : ι → ℝ) (S : Matrix ι ι ℝ) (y : ι → ℝ) (i : ι) :
    locationScaleVec m S y i = m i + (Matrix.covSqrt S *ᵥ y) i := by rfl

@[simp, grind =]
theorem locationScaleVec_zero (m : ι → ℝ) (S : Matrix ι ι ℝ) :
    locationScaleVec m S 0 = m := by simp [locationScaleVec]

/-- Continuity of the location-scale transformation `locationScaleVec m S`. -/
theorem continuous_locationScaleVec (m : ι → ℝ) (S : Matrix ι ι ℝ) :
    Continuous (locationScaleVec m S) := by
  rw [continuous_pi_iff]
  intro i
  simp only [locationScaleVec_apply, Matrix.mulVec, dotProduct]
  fun_prop

/-- Measurability of the location-scale transformation `locationScaleVec m S`. -/
theorem measurable_locationScaleVec (m : ι → ℝ) (S : Matrix ι ι ℝ) :
    Measurable (locationScaleVec m S) :=
  (continuous_locationScaleVec m S).measurable

/-- Continuity of the whitening map `normalizedVec m S`. -/
theorem continuous_normalizedVec [DecidableEq ι] (m : ι → ℝ) (S : Matrix ι ι ℝ) :
    Continuous (normalizedVec m S) := by
  rw [continuous_pi_iff]
  intro i
  simp only [normalizedVec_apply, Matrix.mulVec, dotProduct]
  fun_prop

/-- Measurability of the whitening map `normalizedVec m S`. -/
theorem measurable_normalizedVec [DecidableEq ι] (m : ι → ℝ) (S : Matrix ι ι ℝ) :
    Measurable (normalizedVec m S) :=
  (continuous_normalizedVec m S).measurable

/-- For positive-definite $\mathbf{\Sigma}$, `normalizedVec m S` is a left inverse of
`locationScaleVec m S`. -/
@[simp, grind =]
theorem normalizedVec_locationScaleVec [DecidableEq ι]
    (m : ι → ℝ) {S : Matrix ι ι ℝ} (hS : S.PosDef) (y : ι → ℝ) :
    normalizedVec m S (locationScaleVec m S y) = y := by
  rw [locationScaleVec, normalizedVec_add_right, Matrix.mulVec_mulVec,
    hS.posDefInvSqrt_mul_covSqrt, Matrix.one_mulVec]

/-- For positive-definite $\mathbf{\Sigma}$, `locationScaleVec m S` is a left inverse of
`normalizedVec m S`. -/
@[simp, grind =]
theorem locationScaleVec_normalizedVec [DecidableEq ι]
    (m : ι → ℝ) {S : Matrix ι ι ℝ} (hS : S.PosDef) (x : ι → ℝ) :
    locationScaleVec m S (normalizedVec m S x) = x := by
  rw [locationScaleVec, normalizedVec, Matrix.mulVec_mulVec,
    hS.covSqrt_mul_posDefInvSqrt, Matrix.one_mulVec, add_sub_cancel]

/-- The general multivariate location-scale probability density function
$p_x(\mathbf{x}) = |\mathbf{\Sigma}|^{-1/2}\,p_y(\mathbf{\Sigma}^{-1/2}(\mathbf{x} - \mathbf{m}))$
(`\label{eq:pdf general}`, Eq. (1), line 168). -/
noncomputable def locationScalePDF [DecidableEq ι]
    (m : ι → ℝ) (S : Matrix ι ι ℝ) (py : (ι → ℝ) → ℝ) (x : ι → ℝ) : ℝ :=
  S.det ^ (-(1 / 2 : ℝ)) * py (normalizedVec m S x)

theorem locationScalePDF_apply [DecidableEq ι]
    (m : ι → ℝ) (S : Matrix ι ι ℝ) (py : (ι → ℝ) → ℝ) (x : ι → ℝ) :
    locationScalePDF m S py x = S.det ^ (-(1 / 2 : ℝ)) * py (normalizedVec m S x) := by rfl

/-- Nonnegativity of `locationScalePDF` when `0 ≤ S.det` and `py` is nonnegative. -/
theorem locationScalePDF_nonneg [DecidableEq ι]
    (m : ι → ℝ) {S : Matrix ι ι ℝ} {py : (ι → ℝ) → ℝ}
    (hdet : 0 ≤ S.det) (hpy : ∀ y, 0 ≤ py y) (x : ι → ℝ) :
    0 ≤ locationScalePDF m S py x :=
  mul_nonneg (Real.rpow_nonneg hdet _) (hpy _)

/-- Strict positivity of `locationScalePDF` when `S` is positive definite and `py` is strictly
positive. -/
theorem locationScalePDF_pos [DecidableEq ι]
    (m : ι → ℝ) {S : Matrix ι ι ℝ} {py : (ι → ℝ) → ℝ}
    (hS : S.PosDef) (hpy : ∀ y, 0 < py y) (x : ι → ℝ) :
    0 < locationScalePDF m S py x :=
  mul_pos (Real.rpow_pos_of_pos hS.det_pos _) (hpy _)

/-- For positive-definite $\mathbf{\Sigma}$, the location-scale density $p_x(\mathbf{x})$ is
symmetric about the mean $\mathbf{m}$
($p_x(\mathbf{m} + \mathbf{u}) = p_x(\mathbf{m} - \mathbf{u})$ for all $\mathbf{u}$) if and only if
the normalized density $p_y(\mathbf{y})$ is an even function
($p_y(-\mathbf{y}) = p_y(\mathbf{y})$ for all $\mathbf{y}$) (lines 227–228). -/
theorem locationScalePDF_symm_about_mean_iff [DecidableEq ι]
    (m : ι → ℝ) {S : Matrix ι ι ℝ} (hS : S.PosDef) (py : (ι → ℝ) → ℝ) :
    (∀ u : ι → ℝ, locationScalePDF m S py (m + u) = locationScalePDF m S py (m - u)) ↔
      (∀ y : ι → ℝ, py (-y) = py y) := by
  have hscale : S.det ^ (-(1 / 2 : ℝ)) ≠ 0 := (Real.rpow_pos_of_pos hS.det_pos _).ne'
  constructor
  · intro hsym y
    have hy := hsym (Matrix.covSqrt S *ᵥ y)
    rw [locationScalePDF_apply, locationScalePDF_apply, normalizedVec_add_right,
      normalizedVec_sub_right, Matrix.mulVec_mulVec, hS.posDefInvSqrt_mul_covSqrt,
      Matrix.one_mulVec, mul_right_inj' hscale] at hy
    exact hy.symm
  · intro heven u
    rw [locationScalePDF_apply, locationScalePDF_apply, normalizedVec_add_right,
      normalizedVec_sub_right, heven]

/-- The standard multivariate Gaussian normalized probability density function
$p_y(\mathbf{y}) = (2\pi)^{-n/2} \exp(-\|\mathbf{y}\|^2 / 2)$ on $\mathbb{R}^\iota$ (line 362). -/
noncomputable def stdGaussianNormalizedPDF (y : ι → ℝ) : ℝ :=
  (2 * Real.pi) ^ (-((Fintype.card ι : ℝ) / 2)) * Real.exp (-(y ⬝ᵥ y) / 2)

theorem stdGaussianNormalizedPDF_apply (y : ι → ℝ) :
    stdGaussianNormalizedPDF y =
      (2 * Real.pi) ^ (-((Fintype.card ι : ℝ) / 2)) * Real.exp (-(y ⬝ᵥ y) / 2) := by rfl

/-- The standard multivariate Gaussian normalized density is strictly positive everywhere. -/
theorem stdGaussianNormalizedPDF_pos (y : ι → ℝ) :
    0 < stdGaussianNormalizedPDF y :=
  mul_pos (Real.rpow_pos_of_pos (by positivity) _) (Real.exp_pos _)

/-- The standard multivariate Gaussian normalized density is an even function of `y`. -/
theorem stdGaussianNormalizedPDF_neg (y : ι → ℝ) :
    stdGaussianNormalizedPDF (-y) = stdGaussianNormalizedPDF y := by
  simp [stdGaussianNormalizedPDF]

/-- Smoothness (`ContDiff ℝ ⊤`) of `stdGaussianNormalizedPDF`. -/
theorem contDiff_stdGaussianNormalizedPDF :
    ContDiff ℝ (⊤ : ℕ∞) (stdGaussianNormalizedPDF (ι := ι)) := by
  have hdot : ContDiff ℝ (⊤ : ℕ∞) (fun y : ι → ℝ ↦ y ⬝ᵥ y) := by
    simp_rw [dotProduct]
    exact ContDiff.sum fun i _ ↦
      (contDiff_apply ℝ (fun _ : ι ↦ ℝ) i).mul (contDiff_apply ℝ (fun _ : ι ↦ ℝ) i)
  exact contDiff_const.mul ((hdot.neg.div_const 2).exp)

/-- Continuity of `stdGaussianNormalizedPDF`. -/
theorem continuous_stdGaussianNormalizedPDF : Continuous (stdGaussianNormalizedPDF (ι := ι)) :=
  (contDiff_stdGaussianNormalizedPDF).continuous

/-- Measurability of `stdGaussianNormalizedPDF`. -/
theorem measurable_stdGaussianNormalizedPDF : Measurable (stdGaussianNormalizedPDF (ι := ι)) :=
  continuous_stdGaussianNormalizedPDF.measurable

/-! #### Measure-level density and Gaussian pushforward linkage -/

/-- The Lebesgue-weighted measure on `ι → ℝ` associated to a real density function `f`. -/
noncomputable def densityMeasure (f : (ι → ℝ) → ℝ) : Measure (ι → ℝ) :=
  volume.withDensity fun y ↦ ENNReal.ofReal (f y)

theorem densityMeasure_def (f : (ι → ℝ) → ℝ) :
    densityMeasure f = volume.withDensity fun y ↦ ENNReal.ofReal (f y) := by rfl

/-- Integrability under `densityMeasure py` reduces to integrability of the `py`-weighted
function against Lebesgue measure `volume`. -/
theorem integrable_densityMeasure_iff {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {py : (ι → ℝ) → ℝ} (hpy_meas : Measurable py) (hpy_nonneg : ∀ y, 0 ≤ py y)
    {g : (ι → ℝ) → F} :
    Integrable g (densityMeasure py) ↔ Integrable (fun y ↦ py y • g y) volume :=
  TauCeti.Probability.integrable_withDensity_ofReal_iff hpy_meas.aemeasurable
    (Filter.Eventually.of_forall hpy_nonneg)

/-- Integration against `densityMeasure py` equals `volume`-integration weighted by `py`. -/
theorem integral_densityMeasure {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {py : (ι → ℝ) → ℝ} (hpy_meas : Measurable py) (hpy_nonneg : ∀ y, 0 ≤ py y)
    (g : (ι → ℝ) → F) :
    ∫ y, g y ∂(densityMeasure py) = ∫ y, py y • g y :=
  TauCeti.Probability.integral_withDensity_ofReal hpy_meas.aemeasurable
    (Filter.Eventually.of_forall hpy_nonneg) g

/-- Real-valued scalar integration against `densityMeasure py`. -/
theorem integral_densityMeasure_real {py : (ι → ℝ) → ℝ}
    (hpy_meas : Measurable py) (hpy_nonneg : ∀ y, 0 ≤ py y) (g : (ι → ℝ) → ℝ) :
    ∫ y, g y ∂(densityMeasure py) = ∫ y, g y * py y := by
  rw [integral_densityMeasure hpy_meas hpy_nonneg]
  exact integral_congr_ae (Filter.Eventually.of_forall fun y ↦ mul_comm _ _)

/-- A nonnegative normalized density integrating to `1` induces a probability measure
`densityMeasure py`. -/
theorem isProbabilityMeasure_densityMeasure {py : (ι → ℝ) → ℝ}
    (hpy_nonneg : ∀ y, 0 ≤ py y) (hpy_one : ∫ y, py y = 1) :
    IsProbabilityMeasure (densityMeasure py) := by
  refine ⟨?_⟩
  have hint : Integrable py volume := by
    by_contra hnot
    rw [integral_undef hnot] at hpy_one
    norm_num at hpy_one
  rw [densityMeasure_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hint (Filter.Eventually.of_forall hpy_nonneg),
    hpy_one, ENNReal.ofReal_one]

/-- Pushing `densityMeasure py` forward under negation negates the argument of `py`. -/
theorem densityMeasure_map_neg (py : (ι → ℝ) → ℝ) :
    (densityMeasure py).map Neg.neg = densityMeasure (fun y ↦ py (-y)) := by
  have hmap : (MeasurableEquiv.neg (ι → ℝ) : (ι → ℝ) → (ι → ℝ)) = Neg.neg := rfl
  rw [densityMeasure_def, ← hmap, MeasurableEquiv.map_withDensity]
  simp [hmap, Measure.map_neg_eq_self, densityMeasure_def]

/-- When `py` is even (`py (-y) = py y`), `densityMeasure py` is negation-invariant. -/
theorem isNegInvariant_densityMeasure {py : (ι → ℝ) → ℝ} (hpy : ∀ y, py (-y) = py y) :
    (densityMeasure py).IsNegInvariant := by
  refine ⟨?_⟩
  change (densityMeasure py).map Neg.neg = densityMeasure py
  rw [densityMeasure_map_neg]
  exact congrArg densityMeasure (funext hpy)

/-- **Measure-level pushforward under the location-scale transformation**: for positive-definite
`S`, pushing `densityMeasure py` forward along `locationScaleVec m S` produces
`densityMeasure (locationScalePDF m S py)` (`\label{eq:pdf general}`, Eq. (1)). -/
theorem map_locationScaleVec_densityMeasure [DecidableEq ι]
    (m : ι → ℝ) {S : Matrix ι ι ℝ} (hS : S.PosDef) (py : (ι → ℝ) → ℝ) :
    (densityMeasure py).map (locationScaleVec m S) =
      densityMeasure (locationScalePDF m S py) := by
  let L_lin : (ι → ℝ) ≃ₗ[ℝ] (ι → ℝ) :=
    { toFun := fun y ↦ Matrix.covSqrt S *ᵥ y
      invFun := fun x ↦ Matrix.posDefInvSqrt S *ᵥ x
      map_add' := fun u v ↦ Matrix.mulVec_add _ u v
      map_smul' := fun c u ↦ Matrix.mulVec_smul _ c u
      left_inv := fun y ↦ by
        dsimp only
        rw [Matrix.mulVec_mulVec, hS.posDefInvSqrt_mul_covSqrt, Matrix.one_mulVec]
      right_inv := fun x ↦ by
        dsimp only
        rw [Matrix.mulVec_mulVec, hS.covSqrt_mul_posDefInvSqrt, Matrix.one_mulVec] }
  let A : (ι → ℝ) ≃L[ℝ] (ι → ℝ) :=
    { toLinearEquiv := L_lin
      continuous_toFun := L_lin.toLinearMap.continuous_of_finiteDimensional
      continuous_invFun := L_lin.symm.toLinearMap.continuous_of_finiteDimensional }
  have hAfun : (fun y ↦ m + A y) = locationScaleVec m S := by
    ext y i; rfl
  have hAsymm : ∀ x, A.symm (x - m) = normalizedVec m S x := fun _ ↦ rfl
  have hdetA : LinearMap.det (A : (ι → ℝ) →ₗ[ℝ] (ι → ℝ)) = (Matrix.covSqrt S).det := by
    have hcoe : (A : (ι → ℝ) →ₗ[ℝ] (ι → ℝ)) = Matrix.toLin' (Matrix.covSqrt S) := by
      ext x i
      simp [A, L_lin, Matrix.toLin'_apply]
    rw [hcoe, LinearMap.det_toLin']
  have hrpow : |(LinearMap.det (A : (ι → ℝ) →ₗ[ℝ] (ι → ℝ)))⁻¹| = S.det ^ (-(1 / 2 : ℝ)) := by
    rw [hdetA, det_covSqrt_of_posDef hS, abs_of_pos (inv_pos.mpr (Real.sqrt_pos.mpr hS.det_pos)),
      Real.sqrt_eq_rpow, ← Real.rpow_neg hS.det_pos.le]
  rw [densityMeasure_def, ← hAfun, Measure.map_affine_withDensity volume A m]
  refine withDensity_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [hrpow, hAsymm, locationScalePDF_apply,
    ENNReal.ofReal_mul (Real.rpow_nonneg hS.det_pos.le _)]

/-- **Standard multivariate Gaussian measure identity**: `densityMeasure stdGaussianNormalizedPDF`
coincides with the product of univariate standard Gaussian measures
`Measure.pi fun _ : ι ↦ gaussianReal 0 1`. -/
theorem densityMeasure_stdGaussianNormalizedPDF_eq_pi :
    densityMeasure (stdGaussianNormalizedPDF (ι := ι)) =
      Measure.pi fun _ : ι ↦ gaussianReal 0 1 := by
  rw [TauCeti.Probability.pi_gaussianReal_eq_withDensity, densityMeasure_def, ← volume_pi]
  refine withDensity_congr_ae (Filter.Eventually.of_forall fun y ↦ congrArg ENNReal.ofReal ?_)
  rw [TauCeti.Probability.prod_gaussianPDFReal_zero_one, stdGaussianNormalizedPDF_apply]
  congr 1
  · rw [neg_div]
  · congr 2
    simp [dotProduct, sq]

/-- Pushing `densityMeasure stdGaussianNormalizedPDF` to `EuclideanSpace ℝ ι` yields
`stdGaussian (EuclideanSpace ℝ ι)`. -/
theorem map_toLp_densityMeasure_stdGaussianNormalizedPDF_eq_stdGaussian :
    (densityMeasure (stdGaussianNormalizedPDF (ι := ι))).map (WithLp.toLp 2) =
      stdGaussian (EuclideanSpace ℝ ι) := by
  rw [densityMeasure_stdGaussianNormalizedPDF_eq_pi, map_pi_eq_stdGaussian]

/-- Pushing `densityMeasure stdGaussianNormalizedPDF` to `EuclideanSpace ℝ ι` yields
`multivariateGaussian 0 1`. -/
theorem map_toLp_densityMeasure_stdGaussianNormalizedPDF [DecidableEq ι] :
    (densityMeasure (stdGaussianNormalizedPDF (ι := ι))).map (WithLp.toLp 2) =
      multivariateGaussian 0 (1 : Matrix ι ι ℝ) := by
  have hpi : (Measure.pi fun _ : ι ↦ gaussianReal 0 1) =
      Measure.pi fun i : ι ↦ gaussianReal ((0 : EuclideanSpace ℝ ι) i) 1 := by simp
  rw [densityMeasure_stdGaussianNormalizedPDF_eq_pi, hpi,
    ← TauCeti.Probability.multivariateGaussian_one_eq_map_pi 0]

/-- **Gaussian location-scale pushforward linkage**: for positive-definite `S`, pushing
`densityMeasure (locationScalePDF m S stdGaussianNormalizedPDF)` to `EuclideanSpace ℝ ι` equals
`TauCeti.Probability.multivariateGaussian (WithLp.toLp 2 m) S`. -/
theorem map_toLp_densityMeasure_locationScalePDF_stdGaussian [DecidableEq ι]
    (m : ι → ℝ) {S : Matrix ι ι ℝ} (hS : S.PosDef) :
    (densityMeasure (locationScalePDF m S stdGaussianNormalizedPDF)).map (WithLp.toLp 2) =
      multivariateGaussian (WithLp.toLp 2 m) S := by
  have hcomp : ((WithLp.toLp 2 : (ι → ℝ) → EuclideanSpace ℝ ι) ∘ locationScaleVec m S) =
      (fun z : EuclideanSpace ℝ ι ↦
        (Matrix.covSqrt S).toEuclideanLin z + WithLp.toLp 2 m) ∘
        (WithLp.toLp 2 : (ι → ℝ) → EuclideanSpace ℝ ι) := by
    ext y i
    simp [locationScaleVec_apply, add_comm]
  rw [← map_locationScaleVec_densityMeasure m hS stdGaussianNormalizedPDF,
    Measure.map_map (by fun_prop) (measurable_locationScaleVec m S), hcomp,
    ← Measure.map_map (by fun_prop) (by fun_prop), map_toLp_densityMeasure_stdGaussianNormalizedPDF,
    TauCeti.Probability.map_affine_multivariateGaussian 0 Matrix.PosSemidef.one
      (Matrix.covSqrt S) (WithLp.toLp 2 m)]
  simp [(Matrix.isSymm_covSqrt S).eq, hS.posSemidef.covSqrt_mul_self]

end LocationScaleModel

/-! ### 4. Kronecker-vectorization identities -/

section KroneckerVec

/-- The action `[v ⊗ \mathbf{I}_n]\,w` mapping vectors `v w : ι → ℝ` to the pair-indexed
vector `(j, i) ↦ v j * w i` appearing in Equation (3) (`\label{eq:score theta2}`, line 221). -/
def kroneckerIdentityVec {ι : Type*} (v w : ι → ℝ) : ι × ι → ℝ :=
  fun ji ↦ v ji.1 * w ji.2

theorem kroneckerIdentityVec_apply {ι : Type*} (v w : ι → ℝ) (ji : ι × ι) :
    kroneckerIdentityVec v w ji = v ji.1 * w ji.2 := by rfl

/-- `kroneckerIdentityVec v w` equals the column-stacked vectorization
`(Matrix.vecMulVec w v).vec`. -/
theorem kroneckerIdentityVec_eq_vec_vecMulVec {ι : Type*} (v w : ι → ℝ) :
    kroneckerIdentityVec v w = (Matrix.vecMulVec w v).vec := by
  ext ⟨j, i⟩; simp [kroneckerIdentityVec, Matrix.vec, Matrix.vecMulVec_apply, mul_comm]

/-- Simultaneous negation of `v` and `w` leaves `kroneckerIdentityVec v w` invariant. -/
@[simp, grind =]
theorem kroneckerIdentityVec_neg_neg {ι : Type*} (v w : ι → ℝ) :
    kroneckerIdentityVec (-v) (-w) = kroneckerIdentityVec v w := by
  ext ⟨j, i⟩; simp [kroneckerIdentityVec]

variable {ι : Type*} [Fintype ι]

/-- Entrywise expansion of `A *ᵥ v` in terms of the column-stacked vectorization `A.vec`. -/
theorem mulVec_apply_eq_sum_vec (A : Matrix ι ι ℝ) (v : ι → ℝ) (i : ι) :
    (A *ᵥ v) i = ∑ j : ι, v j * A.vec (j, i) := by
  simp [Matrix.mulVec, dotProduct, Matrix.vec, mul_comm]

/-- **Kronecker-vectorization identity** (Section IV-B, line 203): for any matrix
`A : Matrix ι ι ℝ` and vector `v : ι → ℝ`, $[v^T \otimes \mathbf{I}_n]\,\mathrm{vec}(A)$ equals
$A v$ (indexed over `Unit × ι`). -/
theorem mulVec_eq_kronecker_vec [DecidableEq ι] (A : Matrix ι ι ℝ) (v : ι → ℝ) :
    (Matrix.replicateRow Unit v ⊗ₖ (1 : Matrix ι ι ℝ)) *ᵥ A.vec =
      fun oi ↦ (A *ᵥ v) oi.2 := by
  rw [Matrix.kronecker_mulVec_vec, Matrix.one_mul]
  ext ⟨_, i⟩
  simp [Matrix.vec, Matrix.mul_apply, Matrix.mulVec, dotProduct]

/-- Specialization of the Kronecker-vectorization identity (line 203) to the normalized vector
$\mathbf{y} = \mathbf{\Sigma}^{-1/2}(\mathbf{x} - \mathbf{m}) =
[(\mathbf{x} - \mathbf{m})^T \otimes \mathbf{I}_n]\,\mathrm{vec}(\mathbf{\Sigma}^{-1/2})$. -/
theorem normalizedVec_eq_kronecker_vec [DecidableEq ι]
    (m : ι → ℝ) (S : Matrix ι ι ℝ) (x : ι → ℝ) :
    (Matrix.replicateRow Unit (x - m) ⊗ₖ (1 : Matrix ι ι ℝ)) *ᵥ
        (Matrix.posDefInvSqrt S).vec =
      fun oi ↦ normalizedVec m S x oi.2 :=
  mulVec_eq_kronecker_vec (Matrix.posDefInvSqrt S) (x - m)

/-- `kroneckerIdentityVec v w` agrees with the Kronecker matrix-vector product
$(v \otimes \mathbf{I}_n) w$ (identifying $v$ with the $n \times 1$ matrix
`Matrix.replicateCol Unit v`). -/
theorem kroneckerIdentityVec_eq_kronecker_mulVec [DecidableEq ι] (v w : ι → ℝ) :
    (Matrix.replicateCol Unit v ⊗ₖ (1 : Matrix ι ι ℝ)) *ᵥ (fun oi : Unit × ι ↦ w oi.2) =
      kroneckerIdentityVec v w := by
  ext ⟨j, i⟩
  simp [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.one_apply, kroneckerIdentityVec]

end KroneckerVec

end Papers.arxiv_2604_06974
