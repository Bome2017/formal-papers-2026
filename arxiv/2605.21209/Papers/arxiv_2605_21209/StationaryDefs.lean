module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anna Aksamit, Małgorzata M. O'Reilly,
   Zbigniew Palmowski, "Sensitivity analysis of Stochastic Fluid Models: Stationary and
   transient quantities with applications", arXiv:2605.21209, https://arxiv.org/abs/2605.21209.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_21209.Defs

import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Stationary Distribution and Laplace Transform Definitions for Stochastic Fluid Models

Stationary objects from Section 3 of `arXiv:2605.21209` (`sens_sfms_2024_v32.tex`): the
zero-padded boundary row `[ξ | 0]`, gain matrix `M_ξ = [I_- | 0] (-T_{⊖⊖})⁻¹ T_{⊖+} Ψ`,
density factor `W_π = [C_+⁻¹ | Ψ |C_-|⁻¹]`, normalizing constant `α(θ)`, boundary probability
mass `[p_-(θ) | p_0(θ)]`, stationary probability density `[π_+(x; θ) | π_-(x; θ) | π_0(x; θ)]`,
repaired Laplace transform `L_π(v; θ)` with `(v I - K(θ))⁻¹`, Laplace integral identities,
total stationary mass normalization, and matrix-Laplace differentiation interchange helpers.

## Main declarations

* `sfmOnesCol`, `sfmZeroPad`, `stationaryGainMatrix`, `stationaryDensityFactor`,
  `stationaryFluidK`, `stationaryNonposMassVec`, `stationaryZeroReturnVec`,
  `stationaryNonposReturnVec`, `stationaryAlphaDenom`, `stationaryAlphaMat`, `stationaryAlpha`,
  `stationaryBoundaryProb`, `stationaryBoundaryProbNeg`, `stationaryBoundaryProbZero`.
* `stationaryDensityActive`, `stationaryDensityPos`, `stationaryDensityNeg`,
  `stationaryDensityZero`, `stationaryDensity`.
* `stationaryLaplaceActive`, `stationaryLaplaceZero`, `stationaryLaplace`,
  `stationaryLaplaceActive_eq_integral`, `stationaryLaplaceZero_eq_integral`,
  `stationaryLaplace_eq_integral`, `stationaryTotalMass_eq_one`.
* `isParamDiffAt_stationaryFluidK`, `stationaryFluidK_paramDeriv_of_isEmpty`,
  `laplace_mul_exp_smul_mul_eq`, `laplace_paramDeriv_mul_exp_smul_mul_eq`.

## Source correspondence

`sens_sfms_2024_v32.tex` (`arXiv:2605.21209`):
* Section 2.2 (`L414-427`): `K(θ) = K(0; θ) = Q_{++}(0; θ) + Ψ(0; θ) Q_{-+}(0; θ)`.
* Section 3 (`L675-713`, `L1058-1116`, `L1446-1547`): `[ξ | 0]`, `α(θ)`, `[p_- | p_0]`,
  `π(x; θ)`, and `L_π(v; θ)`.

## Formalization Notes

In `L1514-1547` (and `L803-899`, `L948-955`), the source drops `v I` and writes `(-K(θ))⁻¹` in
`L_π(v; θ)` for general `v`. The true Laplace transform `∫₀^∞ e^{-vx} exp(x K(θ)) dx` equals
`(v I - K(θ))⁻¹ = -(K(θ) - v I)⁻¹`, agreeing with `(-K(θ))⁻¹` at `v = 0` inside `α(θ)`.
-/

public section

noncomputable section

open Filter Matrix MeasureTheory NormedSpace ProbabilityTheory Topology
open scoped BigOperators Kronecker Matrix Topology

namespace Papers.arxiv_2605_21209

/-! ### 1. Structural Vectors, Gain Matrix, and Fluid Matrix `K(θ)` -/

section Helpers

/-- Column vector of ones of type `Matrix n Unit R`. -/
def sfmOnesCol (n R : Type*) [One R] : Matrix n Unit R :=
  Matrix.of fun _ _ ↦ 1

lemma sfmOnesCol_def (n R : Type*) [One R] :
    sfmOnesCol n R = Matrix.of fun _ _ ↦ (1 : R) := by
  unfold sfmOnesCol; rfl

@[simp, grind =] lemma sfmOnesCol_apply (n R : Type*) [One R] (i : n) (u : Unit) :
    sfmOnesCol n R i u = 1 := by
  rw [sfmOnesCol_def, Matrix.of_apply]

lemma mul_sfmOnesCol_apply {m n R : Type*} [Fintype n] [NonAssocSemiring R]
    (A : Matrix m n R) (i : m) (u : Unit) :
    (A * sfmOnesCol n R) i u = ∑ j : n, A i j := by
  rw [Matrix.mul_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [sfmOnesCol_apply, mul_one]

lemma isParamDiffAt_sfmOnesCol {ι n 𝕂 : Type*} [RCLike 𝕂] [DecidableEq ι] (θ : ι → ℝ) :
    IsParamDiffAt (fun _ : ι → ℝ ↦ sfmOnesCol n 𝕂) θ :=
  isParamDiffAt_const _ θ

lemma paramDeriv_sfmOnesCol {ι n 𝕂 : Type*} [RCLike 𝕂] [DecidableEq ι] (θ : ι → ℝ) :
    paramDeriv (fun _ : ι → ℝ ↦ sfmOnesCol n 𝕂) θ = 0 :=
  paramDeriv_const _ θ

/-- Zero-padding `[ξ | 0]` extending a matrix on `Sneg` columns to `Sneg ⊕ Szero` columns. -/
def sfmZeroPad {m Sneg Szero R : Type*} [Zero R] (ξ : Matrix m Sneg R) :
    Matrix m (Sneg ⊕ Szero) R :=
  Matrix.fromCols ξ (0 : Matrix m Szero R)

lemma sfmZeroPad_def {m Sneg Szero R : Type*} [Zero R] (ξ : Matrix m Sneg R) :
    sfmZeroPad (Szero := Szero) ξ = Matrix.fromCols ξ (0 : Matrix m Szero R) := by
  unfold sfmZeroPad; rfl

@[simp, grind =] lemma sfmZeroPad_apply_inl {m Sneg Szero R : Type*} [Zero R]
    (ξ : Matrix m Sneg R) (i : m) (j : Sneg) :
    sfmZeroPad (Szero := Szero) ξ i (.inl j) = ξ i j := by
  rw [sfmZeroPad_def, Matrix.fromCols_apply_inl]

@[simp, grind =] lemma sfmZeroPad_apply_inr {m Sneg Szero R : Type*} [Zero R]
    (ξ : Matrix m Sneg R) (i : m) (k : Szero) :
    sfmZeroPad (Szero := Szero) ξ i (.inr k) = 0 := by
  rw [sfmZeroPad_def, Matrix.fromCols_apply_inr, Matrix.zero_apply]

/-- Identity `[ξ | 0] = ξ * [I_- | 0]`. -/
lemma sfmZeroPad_eq_mul_sfmZeroRowSelector {m Sneg Szero R : Type*}
    [Fintype Sneg] [DecidableEq Sneg] [NonAssocSemiring R] (ξ : Matrix m Sneg R) :
    sfmZeroPad (Szero := Szero) ξ = ξ * sfmZeroRowSelector Sneg Szero R := by
  ext i (j | k)
  · rw [sfmZeroPad_apply_inl, Matrix.mul_apply, Fintype.sum_eq_single j]
    · simp
    · intro j' hj'; simp [hj']
  · rw [sfmZeroPad_apply_inr, Matrix.mul_apply]
    simp

/-- Parametric differentiability of `[ξ(θ) | 0]`. -/
theorem isParamDiffAt_sfmZeroPad {ι m Sneg Szero 𝕂 : Type*} [RCLike 𝕂] [DecidableEq ι]
    {ξ : (ι → ℝ) → Matrix m Sneg 𝕂} {θ : ι → ℝ} (hξ : IsParamDiffAt ξ θ) :
    IsParamDiffAt (fun θ' ↦ sfmZeroPad (Szero := Szero) (ξ θ')) θ := by
  rintro k i (j | l)
  · simpa only [sfmZeroPad_apply_inl] using hξ k i j
  · simp only [sfmZeroPad_apply_inr]; exact differentiableAt_const 0

/-- Parametric block-concatenated derivative of `[ξ(θ) | 0]` as `[∂_θ ξ(θ) | 0]`. -/
theorem paramDeriv_sfmZeroPad {ι m Sneg Szero 𝕂 : Type*} [RCLike 𝕂] [DecidableEq ι]
    {ξ : (ι → ℝ) → Matrix m Sneg 𝕂} {θ : ι → ℝ} (hξ : IsParamDiffAt ξ θ) :
    paramDeriv (fun θ' ↦ sfmZeroPad (Szero := Szero) (ξ θ')) θ =
      Matrix.reindex (Equiv.refl m) (colBlockShuffle ι Sneg Szero)
        (Matrix.fromCols (paramDeriv ξ θ) (0 : Matrix m (ι × Szero) 𝕂)) := by
  have h0 : IsParamDiffAt (fun _ : ι → ℝ ↦ (0 : Matrix m Szero 𝕂)) θ := isParamDiffAt_zero θ
  have heq : (fun θ' ↦ sfmZeroPad (Szero := Szero) (ξ θ')) =
      fun θ' ↦ Matrix.fromCols (ξ θ') (0 : Matrix m Szero 𝕂) := by
    funext θ'; exact sfmZeroPad_def (ξ θ')
  rw [heq, paramDeriv_fromCols hξ h0, paramDeriv_zero]

/-- Multiplicative identity `∂_θ [ξ(θ) | 0] = (∂_θ ξ(θ)) * (I ⊗ [I_- | 0])`. -/
theorem paramDeriv_sfmZeroPad_eq_mul {ι m Sneg Szero 𝕂 : Type*} [RCLike 𝕂]
    [DecidableEq ι] [Fintype ι] [Fintype Sneg] [DecidableEq Sneg]
    {ξ : (ι → ℝ) → Matrix m Sneg 𝕂} {θ : ι → ℝ} (hξ : IsParamDiffAt ξ θ) :
    paramDeriv (fun θ' ↦ sfmZeroPad (Szero := Szero) (ξ θ')) θ =
      paramDeriv ξ θ * ((1 : Matrix ι ι 𝕂) ⊗ₖ sfmZeroRowSelector Sneg Szero 𝕂) := by
  have heq : (fun θ' ↦ sfmZeroPad (Szero := Szero) (ξ θ')) =
      fun θ' ↦ ξ θ' * sfmZeroRowSelector Sneg Szero 𝕂 := by
    funext θ'; exact sfmZeroPad_eq_mul_sfmZeroRowSelector (ξ θ')
  rw [heq, paramDeriv_mul hξ (isParamDiffAt_const _ θ), paramDeriv_const, Matrix.mul_zero,
    add_zero]

private lemma unit_matrix_mul_eq_smul {n R : Type*} [CommRing R]
    (A : Matrix Unit Unit R) (B : Matrix Unit n R) :
    A * B = A () () • B := by
  ext ⟨⟩ j; simp [Matrix.mul_apply]

/-- Right Kronecker multiplication by a `1 × 1` matrix reduces to scalar multiplication. -/
lemma mul_one_kronecker_unit_matrix {ι m R : Type*} [CommRing R]
    [Fintype ι] [DecidableEq ι] (M : Matrix m (ι × Unit) R) (A : Matrix Unit Unit R) :
    M * ((1 : Matrix ι ι R) ⊗ₖ A) = A () () • M := by
  ext i ⟨k, ⟨⟩⟩
  rw [mul_one_kronecker_right_apply, Fintype.sum_unique, Matrix.smul_apply, smul_eq_mul, mul_comm]

private lemma unit_matrix_inv_eq {K : Type*} [Field K] (A : Matrix Unit Unit K) :
    A⁻¹ = Matrix.of fun _ _ ↦ (A () ())⁻¹ := by
  by_cases hA : A () () = 0
  · have hzero : A = 0 := by ext ⟨⟩ ⟨⟩; exact hA
    have hnu : ¬ IsUnit A.det := by rw [hzero, Matrix.det_zero]; exact not_isUnit_zero
    rw [Matrix.nonsing_inv_apply_not_isUnit _ hnu, hA, _root_.inv_zero]
    ext ⟨⟩ ⟨⟩; rfl
  · refine Matrix.inv_eq_right_inv ?_
    ext ⟨⟩ ⟨⟩
    simp [Matrix.mul_apply, hA]

private lemma unit_matrix_isUnit_iff {K : Type*} [Field K] (A : Matrix Unit Unit K) :
    IsUnit A ↔ A () () ≠ 0 := by
  rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_unique, isUnit_iff_ne_zero]

end Helpers

/-! ### 2. Stationary Building Blocks and Normalizing Constant `α(θ)` -/

section StationaryObjects

variable {Spos Sneg Szero : Type*}

/-- Stationary return-to-zero gain matrix `M_ξ = [I_- | 0] (-T_{⊖⊖})⁻¹ T_{⊖+} Ψ`. -/
def stationaryGainMatrix [Fintype Spos] [Fintype Sneg] [DecidableEq Sneg]
    [Fintype Szero] [DecidableEq Szero]
    (T : Matrix ((Spos ⊕ Sneg) ⊕ Szero) ((Spos ⊕ Sneg) ⊕ Szero) ℝ)
    (Ψ : Matrix Spos Sneg ℝ) : Matrix Sneg Sneg ℝ :=
  sfmZeroRowSelector Sneg Szero ℝ * (-sfmBlockThetaTheta T)⁻¹ * sfmBlockThetaPos T * Ψ

lemma stationaryGainMatrix_def [Fintype Spos] [Fintype Sneg] [DecidableEq Sneg]
    [Fintype Szero] [DecidableEq Szero]
    (T : Matrix ((Spos ⊕ Sneg) ⊕ Szero) ((Spos ⊕ Sneg) ⊕ Szero) ℝ)
    (Ψ : Matrix Spos Sneg ℝ) :
    stationaryGainMatrix T Ψ =
      sfmZeroRowSelector Sneg Szero ℝ * (-sfmBlockThetaTheta T)⁻¹ * sfmBlockThetaPos T * Ψ := by
  unfold stationaryGainMatrix; rfl

/-- Reduction of the left-hand side of the stationary `ξ` equation to
`ξ * stationaryGainMatrix T Ψ`. -/
lemma sfmZeroPad_mul_neg_inv_mul_thetaPos_mul [Fintype Spos] [Fintype Sneg] [DecidableEq Sneg]
    [Fintype Szero] [DecidableEq Szero]
    (T : Matrix ((Spos ⊕ Sneg) ⊕ Szero) ((Spos ⊕ Sneg) ⊕ Szero) ℝ)
    (Ψ : Matrix Spos Sneg ℝ) (ξ : Matrix Unit Sneg ℝ) :
    sfmZeroPad (Szero := Szero) ξ * (-sfmBlockThetaTheta T)⁻¹ * sfmBlockThetaPos T * Ψ =
      ξ * stationaryGainMatrix T Ψ := by
  rw [sfmZeroPad_eq_mul_sfmZeroRowSelector, stationaryGainMatrix_def]
  simp only [Matrix.mul_assoc]

/-- Stationary density right factor `W_π = [C_+⁻¹ | Ψ |C_-|⁻¹]`. -/
def stationaryDensityFactor [Fintype Spos] [DecidableEq Spos] [Fintype Sneg] [DecidableEq Sneg]
    (cPos : Spos → ℝ) (cNeg : Sneg → ℝ) (Ψ : Matrix Spos Sneg ℝ) : Matrix Spos (Spos ⊕ Sneg) ℝ :=
  Matrix.fromCols (fluidCPos cPos)⁻¹ (Ψ * (fluidAbsCNeg cNeg)⁻¹)

lemma stationaryDensityFactor_def [Fintype Spos] [DecidableEq Spos] [Fintype Sneg]
    [DecidableEq Sneg] (cPos : Spos → ℝ) (cNeg : Sneg → ℝ) (Ψ : Matrix Spos Sneg ℝ) :
    stationaryDensityFactor cPos cNeg Ψ =
      Matrix.fromCols (fluidCPos cPos)⁻¹ (Ψ * (fluidAbsCNeg cNeg)⁻¹) := by
  unfold stationaryDensityFactor; rfl

@[simp, grind =] lemma stationaryDensityFactor_apply_inl [Fintype Spos] [DecidableEq Spos]
    [Fintype Sneg] [DecidableEq Sneg] (cPos : Spos → ℝ) (cNeg : Sneg → ℝ)
    (Ψ : Matrix Spos Sneg ℝ) (i₁ i₂ : Spos) :
    stationaryDensityFactor cPos cNeg Ψ i₁ (.inl i₂) = (fluidCPos cPos)⁻¹ i₁ i₂ := by
  rw [stationaryDensityFactor_def, Matrix.fromCols_apply_inl]

@[simp, grind =] lemma stationaryDensityFactor_apply_inr [Fintype Spos] [DecidableEq Spos]
    [Fintype Sneg] [DecidableEq Sneg] (cPos : Spos → ℝ) (cNeg : Sneg → ℝ)
    (Ψ : Matrix Spos Sneg ℝ) (i : Spos) (j : Sneg) :
    stationaryDensityFactor cPos cNeg Ψ i (.inr j) = (Ψ * (fluidAbsCNeg cNeg)⁻¹) i j := by
  rw [stationaryDensityFactor_def, Matrix.fromCols_apply_inr]

/-- Stationary matrix `K(θ) = K(0; θ) = Q_{++}(0; θ) + Ψ(θ) Q_{-+}(0; θ)`. -/
def stationaryFluidK [Fintype Spos] [DecidableEq Spos] [Fintype Sneg] [DecidableEq Sneg]
    [Fintype Szero] [DecidableEq Szero]
    (T : Matrix ((Spos ⊕ Sneg) ⊕ Szero) ((Spos ⊕ Sneg) ⊕ Szero) ℝ)
    (cPos : Spos → ℝ) (cNeg : Sneg → ℝ) (Ψ : Matrix Spos Sneg ℝ) : Matrix Spos Spos ℝ :=
  fluidKOfReal T cPos cNeg 0 Ψ

lemma stationaryFluidK_def [Fintype Spos] [DecidableEq Spos] [Fintype Sneg] [DecidableEq Sneg]
    [Fintype Szero] [DecidableEq Szero]
    (T : Matrix ((Spos ⊕ Sneg) ⊕ Szero) ((Spos ⊕ Sneg) ⊕ Szero) ℝ)
    (cPos : Spos → ℝ) (cNeg : Sneg → ℝ) (Ψ : Matrix Spos Sneg ℝ) :
    stationaryFluidK T cPos cNeg Ψ = fluidKOfReal T cPos cNeg 0 Ψ := by
  unfold stationaryFluidK; rfl

lemma stationaryFluidK_eq [Fintype Spos] [DecidableEq Spos] [Fintype Sneg] [DecidableEq Sneg]
    [Fintype Szero] [DecidableEq Szero]
    (T : Matrix ((Spos ⊕ Sneg) ⊕ Szero) ((Spos ⊕ Sneg) ⊕ Szero) ℝ)
    (cPos : Spos → ℝ) (cNeg : Sneg → ℝ) (Ψ : Matrix Spos Sneg ℝ) :
    stationaryFluidK T cPos cNeg Ψ =
      (fluidCPos cPos)⁻¹ * (sfmBlockPP T + sfmBlockP0 T * (-sfmBlock00 T)⁻¹ * sfmBlock0P T) +
        Ψ * ((fluidAbsCNeg cNeg)⁻¹ *
          (sfmBlockMP T + sfmBlockM0 T * (-sfmBlock00 T)⁻¹ * sfmBlock0P T)) := by
  rw [stationaryFluidK_def, fluidKOfReal_def, fluidQppReal_def, fluidQmpReal_def]
  simp only [zero_smul, sub_zero, zero_sub]

lemma stationaryFluidK_of_isEmpty [Fintype Spos] [DecidableEq Spos] [Fintype Sneg]
    [DecidableEq Sneg] [Fintype Szero] [DecidableEq Szero] [IsEmpty Szero]
    (T : Matrix ((Spos ⊕ Sneg) ⊕ Szero) ((Spos ⊕ Sneg) ⊕ Szero) ℝ)
    (cPos : Spos → ℝ) (cNeg : Sneg → ℝ) (Ψ : Matrix Spos Sneg ℝ) :
    stationaryFluidK T cPos cNeg Ψ =
      (fluidCPos cPos)⁻¹ * sfmBlockPP T + Ψ * ((fluidAbsCNeg cNeg)⁻¹ * sfmBlockMP T) := by
  rw [stationaryFluidK_def, fluidKOfReal_def, fluidQppReal_of_isEmpty, fluidQmpReal_of_isEmpty]
  simp

/-- Unnormalized non-positive boundary mass row `[ξ | 0] (-T_{⊖⊖})⁻¹`. -/
def stationaryNonposMassVec [Fintype Sneg] [DecidableEq Sneg] [Fintype Szero] [DecidableEq Szero]
    (T : Matrix ((Spos ⊕ Sneg) ⊕ Szero) ((Spos ⊕ Sneg) ⊕ Szero) ℝ)
    (ξ : Matrix Unit Sneg ℝ) : Matrix Unit (Sneg ⊕ Szero) ℝ :=
  sfmZeroPad (Szero := Szero) ξ * (-sfmBlockThetaTheta T)⁻¹

lemma stationaryNonposMassVec_def [Fintype Sneg] [DecidableEq Sneg] [Fintype Szero]
    [DecidableEq Szero]
    (T : Matrix ((Spos ⊕ Sneg) ⊕ Szero) ((Spos ⊕ Sneg) ⊕ Szero) ℝ)
    (ξ : Matrix Unit Sneg ℝ) :
    stationaryNonposMassVec T ξ = sfmZeroPad (Szero := Szero) ξ * (-sfmBlockThetaTheta T)⁻¹ := by
  unfold stationaryNonposMassVec; rfl

/-- Zero-rate continuation column `1 + T_{±0} (-T_{00})⁻¹ 1` on active phases `Spos ⊕ Sneg`. -/
def stationaryZeroReturnVec [Fintype Szero] [DecidableEq Szero]
    (T : Matrix ((Spos ⊕ Sneg) ⊕ Szero) ((Spos ⊕ Sneg) ⊕ Szero) ℝ) :
    Matrix (Spos ⊕ Sneg) Unit ℝ :=
  sfmOnesCol (Spos ⊕ Sneg) ℝ +
    sfmBlockPosNegZero T * (-sfmBlock00 T)⁻¹ * sfmOnesCol Szero ℝ

lemma stationaryZeroReturnVec_def [Fintype Szero] [DecidableEq Szero]
    (T : Matrix ((Spos ⊕ Sneg) ⊕ Szero) ((Spos ⊕ Sneg) ⊕ Szero) ℝ) :
    stationaryZeroReturnVec T =
      sfmOnesCol (Spos ⊕ Sneg) ℝ +
        sfmBlockPosNegZero T * (-sfmBlock00 T)⁻¹ * sfmOnesCol Szero ℝ := by
  unfold stationaryZeroReturnVec; rfl

/-- Non-positive continuation column `1 + T_{⊖+} (-K)⁻¹ W_π (1 + T_{±0} (-T_{00})⁻¹ 1)`. -/
def stationaryNonposReturnVec [Fintype Spos] [DecidableEq Spos] [Fintype Sneg] [DecidableEq Sneg]
    [Fintype Szero] [DecidableEq Szero]
    (T : Matrix ((Spos ⊕ Sneg) ⊕ Szero) ((Spos ⊕ Sneg) ⊕ Szero) ℝ)
    (cPos : Spos → ℝ) (cNeg : Sneg → ℝ) (Ψ : Matrix Spos Sneg ℝ)
    (K : Matrix Spos Spos ℝ) : Matrix (Sneg ⊕ Szero) Unit ℝ :=
  sfmOnesCol (Sneg ⊕ Szero) ℝ +
    sfmBlockThetaPos T * (-K)⁻¹ * stationaryDensityFactor cPos cNeg Ψ *
      stationaryZeroReturnVec T

lemma stationaryNonposReturnVec_def [Fintype Spos] [DecidableEq Spos] [Fintype Sneg]
    [DecidableEq Sneg] [Fintype Szero] [DecidableEq Szero]
    (T : Matrix ((Spos ⊕ Sneg) ⊕ Szero) ((Spos ⊕ Sneg) ⊕ Szero) ℝ)
    (cPos : Spos → ℝ) (cNeg : Sneg → ℝ) (Ψ : Matrix Spos Sneg ℝ)
    (K : Matrix Spos Spos ℝ) :
    stationaryNonposReturnVec T cPos cNeg Ψ K =
      sfmOnesCol (Sneg ⊕ Szero) ℝ +
        sfmBlockThetaPos T * (-K)⁻¹ * stationaryDensityFactor cPos cNeg Ψ *
          stationaryZeroReturnVec T := by
  unfold stationaryNonposReturnVec; rfl

/-- `1 × 1` normalizing denominator `D(θ)` in `\label{alpha}`. -/
def stationaryAlphaDenom [Fintype Spos] [DecidableEq Spos] [Fintype Sneg] [DecidableEq Sneg]
    [Fintype Szero] [DecidableEq Szero]
    (T : Matrix ((Spos ⊕ Sneg) ⊕ Szero) ((Spos ⊕ Sneg) ⊕ Szero) ℝ)
    (cPos : Spos → ℝ) (cNeg : Sneg → ℝ) (Ψ : Matrix Spos Sneg ℝ)
    (K : Matrix Spos Spos ℝ) (ξ : Matrix Unit Sneg ℝ) : Matrix Unit Unit ℝ :=
  stationaryNonposMassVec T ξ * stationaryNonposReturnVec T cPos cNeg Ψ K

lemma stationaryAlphaDenom_def [Fintype Spos] [DecidableEq Spos] [Fintype Sneg]
    [DecidableEq Sneg] [Fintype Szero] [DecidableEq Szero]
    (T : Matrix ((Spos ⊕ Sneg) ⊕ Szero) ((Spos ⊕ Sneg) ⊕ Szero) ℝ)
    (cPos : Spos → ℝ) (cNeg : Sneg → ℝ) (Ψ : Matrix Spos Sneg ℝ)
    (K : Matrix Spos Spos ℝ) (ξ : Matrix Unit Sneg ℝ) :
    stationaryAlphaDenom T cPos cNeg Ψ K ξ =
      stationaryNonposMassVec T ξ * stationaryNonposReturnVec T cPos cNeg Ψ K := by
  unfold stationaryAlphaDenom; rfl

lemma stationaryAlphaDenom_eq [Fintype Spos] [DecidableEq Spos] [Fintype Sneg] [DecidableEq Sneg]
    [Fintype Szero] [DecidableEq Szero]
    (T : Matrix ((Spos ⊕ Sneg) ⊕ Szero) ((Spos ⊕ Sneg) ⊕ Szero) ℝ)
    (cPos : Spos → ℝ) (cNeg : Sneg → ℝ) (Ψ : Matrix Spos Sneg ℝ)
    (K : Matrix Spos Spos ℝ) (ξ : Matrix Unit Sneg ℝ) :
    stationaryAlphaDenom T cPos cNeg Ψ K ξ =
      sfmZeroPad (Szero := Szero) ξ * (-sfmBlockThetaTheta T)⁻¹ *
        (sfmOnesCol (Sneg ⊕ Szero) ℝ +
          sfmBlockThetaPos T * (-K)⁻¹ * stationaryDensityFactor cPos cNeg Ψ *
            (sfmOnesCol (Spos ⊕ Sneg) ℝ +
              sfmBlockPosNegZero T * (-sfmBlock00 T)⁻¹ * sfmOnesCol Szero ℝ)) := by
  rw [stationaryAlphaDenom_def, stationaryNonposMassVec_def, stationaryNonposReturnVec_def,
    stationaryZeroReturnVec_def]

lemma stationaryAlphaDenom_isUnit [Fintype Spos] [DecidableEq Spos] [Fintype Sneg]
    [DecidableEq Sneg] [Fintype Szero] [DecidableEq Szero]
    (T : Matrix ((Spos ⊕ Sneg) ⊕ Szero) ((Spos ⊕ Sneg) ⊕ Szero) ℝ)
    (cPos : Spos → ℝ) (cNeg : Sneg → ℝ) (Ψ : Matrix Spos Sneg ℝ)
    (K : Matrix Spos Spos ℝ) (ξ : Matrix Unit Sneg ℝ) :
    IsUnit (stationaryAlphaDenom T cPos cNeg Ψ K ξ) ↔
      stationaryAlphaDenom T cPos cNeg Ψ K ξ () () ≠ 0 :=
  unit_matrix_isUnit_iff _

/-- `1 × 1` matrix form of the normalizing constant `α(θ) = D(θ)⁻¹`. -/
def stationaryAlphaMat [Fintype Spos] [DecidableEq Spos] [Fintype Sneg] [DecidableEq Sneg]
    [Fintype Szero] [DecidableEq Szero]
    (T : Matrix ((Spos ⊕ Sneg) ⊕ Szero) ((Spos ⊕ Sneg) ⊕ Szero) ℝ)
    (cPos : Spos → ℝ) (cNeg : Sneg → ℝ) (Ψ : Matrix Spos Sneg ℝ)
    (K : Matrix Spos Spos ℝ) (ξ : Matrix Unit Sneg ℝ) : Matrix Unit Unit ℝ :=
  (stationaryAlphaDenom T cPos cNeg Ψ K ξ)⁻¹

lemma stationaryAlphaMat_def [Fintype Spos] [DecidableEq Spos] [Fintype Sneg] [DecidableEq Sneg]
    [Fintype Szero] [DecidableEq Szero]
    (T : Matrix ((Spos ⊕ Sneg) ⊕ Szero) ((Spos ⊕ Sneg) ⊕ Szero) ℝ)
    (cPos : Spos → ℝ) (cNeg : Sneg → ℝ) (Ψ : Matrix Spos Sneg ℝ)
    (K : Matrix Spos Spos ℝ) (ξ : Matrix Unit Sneg ℝ) :
    stationaryAlphaMat T cPos cNeg Ψ K ξ = (stationaryAlphaDenom T cPos cNeg Ψ K ξ)⁻¹ := by
  unfold stationaryAlphaMat; rfl

/-- Scalar normalizing constant `α(θ)`. -/
def stationaryAlpha [Fintype Spos] [DecidableEq Spos] [Fintype Sneg] [DecidableEq Sneg]
    [Fintype Szero] [DecidableEq Szero]
    (T : Matrix ((Spos ⊕ Sneg) ⊕ Szero) ((Spos ⊕ Sneg) ⊕ Szero) ℝ)
    (cPos : Spos → ℝ) (cNeg : Sneg → ℝ) (Ψ : Matrix Spos Sneg ℝ)
    (K : Matrix Spos Spos ℝ) (ξ : Matrix Unit Sneg ℝ) : ℝ :=
  stationaryAlphaMat T cPos cNeg Ψ K ξ () ()

lemma stationaryAlpha_def [Fintype Spos] [DecidableEq Spos] [Fintype Sneg] [DecidableEq Sneg]
    [Fintype Szero] [DecidableEq Szero]
    (T : Matrix ((Spos ⊕ Sneg) ⊕ Szero) ((Spos ⊕ Sneg) ⊕ Szero) ℝ)
    (cPos : Spos → ℝ) (cNeg : Sneg → ℝ) (Ψ : Matrix Spos Sneg ℝ)
    (K : Matrix Spos Spos ℝ) (ξ : Matrix Unit Sneg ℝ) :
    stationaryAlpha T cPos cNeg Ψ K ξ = stationaryAlphaMat T cPos cNeg Ψ K ξ () () := by
  unfold stationaryAlpha; rfl

@[simp] lemma stationaryAlphaMat_apply [Fintype Spos] [DecidableEq Spos] [Fintype Sneg]
    [DecidableEq Sneg] [Fintype Szero] [DecidableEq Szero]
    (T : Matrix ((Spos ⊕ Sneg) ⊕ Szero) ((Spos ⊕ Sneg) ⊕ Szero) ℝ)
    (cPos : Spos → ℝ) (cNeg : Sneg → ℝ) (Ψ : Matrix Spos Sneg ℝ)
    (K : Matrix Spos Spos ℝ) (ξ : Matrix Unit Sneg ℝ) (u v : Unit) :
    stationaryAlphaMat T cPos cNeg Ψ K ξ u v = stationaryAlpha T cPos cNeg Ψ K ξ := by
  cases u; cases v; exact (stationaryAlpha_def T cPos cNeg Ψ K ξ).symm

lemma stationaryAlpha_eq_inv [Fintype Spos] [DecidableEq Spos] [Fintype Sneg] [DecidableEq Sneg]
    [Fintype Szero] [DecidableEq Szero]
    (T : Matrix ((Spos ⊕ Sneg) ⊕ Szero) ((Spos ⊕ Sneg) ⊕ Szero) ℝ)
    (cPos : Spos → ℝ) (cNeg : Sneg → ℝ) (Ψ : Matrix Spos Sneg ℝ)
    (K : Matrix Spos Spos ℝ) (ξ : Matrix Unit Sneg ℝ) :
    stationaryAlpha T cPos cNeg Ψ K ξ = (stationaryAlphaDenom T cPos cNeg Ψ K ξ () ())⁻¹ := by
  rw [stationaryAlpha_def, stationaryAlphaMat_def, unit_matrix_inv_eq, Matrix.of_apply]

/-- Stationary boundary probability mass vector `p(θ) = [p_-(θ) | p_0(θ)]`. -/
def stationaryBoundaryProb [Fintype Spos] [DecidableEq Spos] [Fintype Sneg] [DecidableEq Sneg]
    [Fintype Szero] [DecidableEq Szero]
    (T : Matrix ((Spos ⊕ Sneg) ⊕ Szero) ((Spos ⊕ Sneg) ⊕ Szero) ℝ)
    (cPos : Spos → ℝ) (cNeg : Sneg → ℝ) (Ψ : Matrix Spos Sneg ℝ)
    (K : Matrix Spos Spos ℝ) (ξ : Matrix Unit Sneg ℝ) : Matrix Unit (Sneg ⊕ Szero) ℝ :=
  stationaryAlpha T cPos cNeg Ψ K ξ • stationaryNonposMassVec T ξ

lemma stationaryBoundaryProb_def [Fintype Spos] [DecidableEq Spos] [Fintype Sneg]
    [DecidableEq Sneg] [Fintype Szero] [DecidableEq Szero]
    (T : Matrix ((Spos ⊕ Sneg) ⊕ Szero) ((Spos ⊕ Sneg) ⊕ Szero) ℝ)
    (cPos : Spos → ℝ) (cNeg : Sneg → ℝ) (Ψ : Matrix Spos Sneg ℝ)
    (K : Matrix Spos Spos ℝ) (ξ : Matrix Unit Sneg ℝ) :
    stationaryBoundaryProb T cPos cNeg Ψ K ξ =
      stationaryAlpha T cPos cNeg Ψ K ξ • stationaryNonposMassVec T ξ := by
  unfold stationaryBoundaryProb; rfl

lemma stationaryBoundaryProb_eq_mul [Fintype Spos] [DecidableEq Spos] [Fintype Sneg]
    [DecidableEq Sneg] [Fintype Szero] [DecidableEq Szero]
    (T : Matrix ((Spos ⊕ Sneg) ⊕ Szero) ((Spos ⊕ Sneg) ⊕ Szero) ℝ)
    (cPos : Spos → ℝ) (cNeg : Sneg → ℝ) (Ψ : Matrix Spos Sneg ℝ)
    (K : Matrix Spos Spos ℝ) (ξ : Matrix Unit Sneg ℝ) :
    stationaryBoundaryProb T cPos cNeg Ψ K ξ =
      stationaryAlphaMat T cPos cNeg Ψ K ξ * stationaryNonposMassVec T ξ := by
  rw [stationaryBoundaryProb_def, unit_matrix_mul_eq_smul, stationaryAlpha_def]

/-- Negative-phase component `p_-(θ)` of `p(θ)`. -/
def stationaryBoundaryProbNeg [Fintype Spos] [DecidableEq Spos] [Fintype Sneg] [DecidableEq Sneg]
    [Fintype Szero] [DecidableEq Szero]
    (T : Matrix ((Spos ⊕ Sneg) ⊕ Szero) ((Spos ⊕ Sneg) ⊕ Szero) ℝ)
    (cPos : Spos → ℝ) (cNeg : Sneg → ℝ) (Ψ : Matrix Spos Sneg ℝ)
    (K : Matrix Spos Spos ℝ) (ξ : Matrix Unit Sneg ℝ) : Matrix Unit Sneg ℝ :=
  fun u j ↦ stationaryBoundaryProb T cPos cNeg Ψ K ξ u (.inl j)

/-- Zero-rate component `p_0(θ)` of `p(θ)`. -/
def stationaryBoundaryProbZero [Fintype Spos] [DecidableEq Spos] [Fintype Sneg] [DecidableEq Sneg]
    [Fintype Szero] [DecidableEq Szero]
    (T : Matrix ((Spos ⊕ Sneg) ⊕ Szero) ((Spos ⊕ Sneg) ⊕ Szero) ℝ)
    (cPos : Spos → ℝ) (cNeg : Sneg → ℝ) (Ψ : Matrix Spos Sneg ℝ)
    (K : Matrix Spos Spos ℝ) (ξ : Matrix Unit Sneg ℝ) : Matrix Unit Szero ℝ :=
  fun u k ↦ stationaryBoundaryProb T cPos cNeg Ψ K ξ u (.inr k)

@[simp, grind =] lemma stationaryBoundaryProbNeg_apply [Fintype Spos] [DecidableEq Spos]
    [Fintype Sneg] [DecidableEq Sneg] [Fintype Szero] [DecidableEq Szero]
    (T : Matrix ((Spos ⊕ Sneg) ⊕ Szero) ((Spos ⊕ Sneg) ⊕ Szero) ℝ)
    (cPos : Spos → ℝ) (cNeg : Sneg → ℝ) (Ψ : Matrix Spos Sneg ℝ)
    (K : Matrix Spos Spos ℝ) (ξ : Matrix Unit Sneg ℝ) (u : Unit) (j : Sneg) :
    stationaryBoundaryProbNeg T cPos cNeg Ψ K ξ u j =
      stationaryBoundaryProb T cPos cNeg Ψ K ξ u (.inl j) := by
  unfold stationaryBoundaryProbNeg; rfl

@[simp, grind =] lemma stationaryBoundaryProbZero_apply [Fintype Spos] [DecidableEq Spos]
    [Fintype Sneg] [DecidableEq Sneg] [Fintype Szero] [DecidableEq Szero]
    (T : Matrix ((Spos ⊕ Sneg) ⊕ Szero) ((Spos ⊕ Sneg) ⊕ Szero) ℝ)
    (cPos : Spos → ℝ) (cNeg : Sneg → ℝ) (Ψ : Matrix Spos Sneg ℝ)
    (K : Matrix Spos Spos ℝ) (ξ : Matrix Unit Sneg ℝ) (u : Unit) (k : Szero) :
    stationaryBoundaryProbZero T cPos cNeg Ψ K ξ u k =
      stationaryBoundaryProb T cPos cNeg Ψ K ξ u (.inr k) := by
  unfold stationaryBoundaryProbZero; rfl

lemma stationaryBoundaryProb_eq_fromCols [Fintype Spos] [DecidableEq Spos] [Fintype Sneg]
    [DecidableEq Sneg] [Fintype Szero] [DecidableEq Szero]
    (T : Matrix ((Spos ⊕ Sneg) ⊕ Szero) ((Spos ⊕ Sneg) ⊕ Szero) ℝ)
    (cPos : Spos → ℝ) (cNeg : Sneg → ℝ) (Ψ : Matrix Spos Sneg ℝ)
    (K : Matrix Spos Spos ℝ) (ξ : Matrix Unit Sneg ℝ) :
    stationaryBoundaryProb T cPos cNeg Ψ K ξ =
      Matrix.fromCols (stationaryBoundaryProbNeg T cPos cNeg Ψ K ξ)
        (stationaryBoundaryProbZero T cPos cNeg Ψ K ξ) := by
  ext u (j | k) <;> rfl

end StationaryObjects

/-! ### 3. Stationary Density `π(x; θ)` and Laplace Transform `L_π(v; θ)` -/

section StationaryDensityAndLaplace

variable {Spos Sneg Szero : Type*} [Fintype Spos] [DecidableEq Spos]
  [Fintype Sneg] [DecidableEq Sneg] [Fintype Szero] [DecidableEq Szero]

/-- Active-phase stationary density `[π_+(x; θ) | π_-(x; θ)]` for `x > 0` (`L1462-1484`). -/
def stationaryDensityActive (x : ℝ)
    (T : Matrix ((Spos ⊕ Sneg) ⊕ Szero) ((Spos ⊕ Sneg) ⊕ Szero) ℝ)
    (cPos : Spos → ℝ) (cNeg : Sneg → ℝ) (Ψ : Matrix Spos Sneg ℝ)
    (K : Matrix Spos Spos ℝ) (ξ : Matrix Unit Sneg ℝ) : Matrix Unit (Spos ⊕ Sneg) ℝ :=
  stationaryBoundaryProb T cPos cNeg Ψ K ξ * sfmBlockThetaPos T *
    NormedSpace.exp (x • K) * stationaryDensityFactor cPos cNeg Ψ

lemma stationaryDensityActive_def (x : ℝ)
    (T : Matrix ((Spos ⊕ Sneg) ⊕ Szero) ((Spos ⊕ Sneg) ⊕ Szero) ℝ)
    (cPos : Spos → ℝ) (cNeg : Sneg → ℝ) (Ψ : Matrix Spos Sneg ℝ)
    (K : Matrix Spos Spos ℝ) (ξ : Matrix Unit Sneg ℝ) :
    stationaryDensityActive x T cPos cNeg Ψ K ξ =
      stationaryBoundaryProb T cPos cNeg Ψ K ξ * sfmBlockThetaPos T *
        NormedSpace.exp (x • K) * stationaryDensityFactor cPos cNeg Ψ := by
  unfold stationaryDensityActive; rfl

/-- Positive-phase stationary density `π_+(x; θ)`. -/
def stationaryDensityPos (x : ℝ)
    (T : Matrix ((Spos ⊕ Sneg) ⊕ Szero) ((Spos ⊕ Sneg) ⊕ Szero) ℝ)
    (cPos : Spos → ℝ) (cNeg : Sneg → ℝ) (Ψ : Matrix Spos Sneg ℝ)
    (K : Matrix Spos Spos ℝ) (ξ : Matrix Unit Sneg ℝ) : Matrix Unit Spos ℝ :=
  fun u i ↦ stationaryDensityActive x T cPos cNeg Ψ K ξ u (.inl i)

/-- Negative-phase stationary density `π_-(x; θ)`. -/
def stationaryDensityNeg (x : ℝ)
    (T : Matrix ((Spos ⊕ Sneg) ⊕ Szero) ((Spos ⊕ Sneg) ⊕ Szero) ℝ)
    (cPos : Spos → ℝ) (cNeg : Sneg → ℝ) (Ψ : Matrix Spos Sneg ℝ)
    (K : Matrix Spos Spos ℝ) (ξ : Matrix Unit Sneg ℝ) : Matrix Unit Sneg ℝ :=
  fun u j ↦ stationaryDensityActive x T cPos cNeg Ψ K ξ u (.inr j)

@[simp, grind =] lemma stationaryDensityPos_apply (x : ℝ)
    (T : Matrix ((Spos ⊕ Sneg) ⊕ Szero) ((Spos ⊕ Sneg) ⊕ Szero) ℝ)
    (cPos : Spos → ℝ) (cNeg : Sneg → ℝ) (Ψ : Matrix Spos Sneg ℝ)
    (K : Matrix Spos Spos ℝ) (ξ : Matrix Unit Sneg ℝ) (u : Unit) (i : Spos) :
    stationaryDensityPos x T cPos cNeg Ψ K ξ u i =
      stationaryDensityActive x T cPos cNeg Ψ K ξ u (.inl i) := by
  unfold stationaryDensityPos; rfl

@[simp, grind =] lemma stationaryDensityNeg_apply (x : ℝ)
    (T : Matrix ((Spos ⊕ Sneg) ⊕ Szero) ((Spos ⊕ Sneg) ⊕ Szero) ℝ)
    (cPos : Spos → ℝ) (cNeg : Sneg → ℝ) (Ψ : Matrix Spos Sneg ℝ)
    (K : Matrix Spos Spos ℝ) (ξ : Matrix Unit Sneg ℝ) (u : Unit) (j : Sneg) :
    stationaryDensityNeg x T cPos cNeg Ψ K ξ u j =
      stationaryDensityActive x T cPos cNeg Ψ K ξ u (.inr j) := by
  unfold stationaryDensityNeg; rfl

lemma stationaryDensityActive_eq_fromCols (x : ℝ)
    (T : Matrix ((Spos ⊕ Sneg) ⊕ Szero) ((Spos ⊕ Sneg) ⊕ Szero) ℝ)
    (cPos : Spos → ℝ) (cNeg : Sneg → ℝ) (Ψ : Matrix Spos Sneg ℝ)
    (K : Matrix Spos Spos ℝ) (ξ : Matrix Unit Sneg ℝ) :
    stationaryDensityActive x T cPos cNeg Ψ K ξ =
      Matrix.fromCols (stationaryDensityPos x T cPos cNeg Ψ K ξ)
        (stationaryDensityNeg x T cPos cNeg Ψ K ξ) := by
  ext u (i | j) <;> rfl

/-- Zero-rate stationary density `π_0(x; θ)`. -/
def stationaryDensityZero (x : ℝ)
    (T : Matrix ((Spos ⊕ Sneg) ⊕ Szero) ((Spos ⊕ Sneg) ⊕ Szero) ℝ)
    (cPos : Spos → ℝ) (cNeg : Sneg → ℝ) (Ψ : Matrix Spos Sneg ℝ)
    (K : Matrix Spos Spos ℝ) (ξ : Matrix Unit Sneg ℝ) : Matrix Unit Szero ℝ :=
  stationaryDensityActive x T cPos cNeg Ψ K ξ * sfmBlockPosNegZero T * (-sfmBlock00 T)⁻¹

lemma stationaryDensityZero_def (x : ℝ)
    (T : Matrix ((Spos ⊕ Sneg) ⊕ Szero) ((Spos ⊕ Sneg) ⊕ Szero) ℝ)
    (cPos : Spos → ℝ) (cNeg : Sneg → ℝ) (Ψ : Matrix Spos Sneg ℝ)
    (K : Matrix Spos Spos ℝ) (ξ : Matrix Unit Sneg ℝ) :
    stationaryDensityZero x T cPos cNeg Ψ K ξ =
      stationaryDensityActive x T cPos cNeg Ψ K ξ * sfmBlockPosNegZero T * (-sfmBlock00 T)⁻¹ := by
  unfold stationaryDensityZero; rfl

/-- Full stationary probability density row `[π_+(x; θ) | π_-(x; θ) | π_0(x; θ)]`. -/
def stationaryDensity (x : ℝ)
    (T : Matrix ((Spos ⊕ Sneg) ⊕ Szero) ((Spos ⊕ Sneg) ⊕ Szero) ℝ)
    (cPos : Spos → ℝ) (cNeg : Sneg → ℝ) (Ψ : Matrix Spos Sneg ℝ)
    (K : Matrix Spos Spos ℝ) (ξ : Matrix Unit Sneg ℝ) :
    Matrix Unit ((Spos ⊕ Sneg) ⊕ Szero) ℝ :=
  Matrix.fromCols (stationaryDensityActive x T cPos cNeg Ψ K ξ)
    (stationaryDensityZero x T cPos cNeg Ψ K ξ)

lemma stationaryDensity_def (x : ℝ)
    (T : Matrix ((Spos ⊕ Sneg) ⊕ Szero) ((Spos ⊕ Sneg) ⊕ Szero) ℝ)
    (cPos : Spos → ℝ) (cNeg : Sneg → ℝ) (Ψ : Matrix Spos Sneg ℝ)
    (K : Matrix Spos Spos ℝ) (ξ : Matrix Unit Sneg ℝ) :
    stationaryDensity x T cPos cNeg Ψ K ξ =
      Matrix.fromCols (stationaryDensityActive x T cPos cNeg Ψ K ξ)
        (stationaryDensityZero x T cPos cNeg Ψ K ξ) := by
  unfold stationaryDensity; rfl

@[simp, grind =] lemma stationaryDensity_apply_inl (x : ℝ)
    (T : Matrix ((Spos ⊕ Sneg) ⊕ Szero) ((Spos ⊕ Sneg) ⊕ Szero) ℝ)
    (cPos : Spos → ℝ) (cNeg : Sneg → ℝ) (Ψ : Matrix Spos Sneg ℝ)
    (K : Matrix Spos Spos ℝ) (ξ : Matrix Unit Sneg ℝ) (u : Unit) (a : Spos ⊕ Sneg) :
    stationaryDensity x T cPos cNeg Ψ K ξ u (.inl a) =
      stationaryDensityActive x T cPos cNeg Ψ K ξ u a := by
  rw [stationaryDensity_def, Matrix.fromCols_apply_inl]

@[simp, grind =] lemma stationaryDensity_apply_inr (x : ℝ)
    (T : Matrix ((Spos ⊕ Sneg) ⊕ Szero) ((Spos ⊕ Sneg) ⊕ Szero) ℝ)
    (cPos : Spos → ℝ) (cNeg : Sneg → ℝ) (Ψ : Matrix Spos Sneg ℝ)
    (K : Matrix Spos Spos ℝ) (ξ : Matrix Unit Sneg ℝ) (u : Unit) (k : Szero) :
    stationaryDensity x T cPos cNeg Ψ K ξ u (.inr k) =
      stationaryDensityZero x T cPos cNeg Ψ K ξ u k := by
  rw [stationaryDensity_def, Matrix.fromCols_apply_inr]

/-- Repaired active-phase Laplace transform
`L_π(v; θ)_{±} = p(θ) T_{⊖+}(θ) (v I - K(θ))⁻¹ [C_+(θ)⁻¹ | Ψ(θ) |C_-(θ)|⁻¹]`. -/
def stationaryLaplaceActive (v : ℝ)
    (T : Matrix ((Spos ⊕ Sneg) ⊕ Szero) ((Spos ⊕ Sneg) ⊕ Szero) ℝ)
    (cPos : Spos → ℝ) (cNeg : Sneg → ℝ) (Ψ : Matrix Spos Sneg ℝ)
    (K : Matrix Spos Spos ℝ) (ξ : Matrix Unit Sneg ℝ) : Matrix Unit (Spos ⊕ Sneg) ℝ :=
  stationaryBoundaryProb T cPos cNeg Ψ K ξ * sfmBlockThetaPos T *
    (v • (1 : Matrix Spos Spos ℝ) - K)⁻¹ * stationaryDensityFactor cPos cNeg Ψ

lemma stationaryLaplaceActive_def (v : ℝ)
    (T : Matrix ((Spos ⊕ Sneg) ⊕ Szero) ((Spos ⊕ Sneg) ⊕ Szero) ℝ)
    (cPos : Spos → ℝ) (cNeg : Sneg → ℝ) (Ψ : Matrix Spos Sneg ℝ)
    (K : Matrix Spos Spos ℝ) (ξ : Matrix Unit Sneg ℝ) :
    stationaryLaplaceActive v T cPos cNeg Ψ K ξ =
      stationaryBoundaryProb T cPos cNeg Ψ K ξ * sfmBlockThetaPos T *
        (v • (1 : Matrix Spos Spos ℝ) - K)⁻¹ * stationaryDensityFactor cPos cNeg Ψ := by
  unfold stationaryLaplaceActive; rfl

/-- Zero-rate Laplace transform
`L_π(v; θ)_0 = L_π(v; θ)_{±} T_{±0}(θ) (-T_{00}(θ))⁻¹`. -/
def stationaryLaplaceZero (v : ℝ)
    (T : Matrix ((Spos ⊕ Sneg) ⊕ Szero) ((Spos ⊕ Sneg) ⊕ Szero) ℝ)
    (cPos : Spos → ℝ) (cNeg : Sneg → ℝ) (Ψ : Matrix Spos Sneg ℝ)
    (K : Matrix Spos Spos ℝ) (ξ : Matrix Unit Sneg ℝ) : Matrix Unit Szero ℝ :=
  stationaryLaplaceActive v T cPos cNeg Ψ K ξ * sfmBlockPosNegZero T * (-sfmBlock00 T)⁻¹

lemma stationaryLaplaceZero_def (v : ℝ)
    (T : Matrix ((Spos ⊕ Sneg) ⊕ Szero) ((Spos ⊕ Sneg) ⊕ Szero) ℝ)
    (cPos : Spos → ℝ) (cNeg : Sneg → ℝ) (Ψ : Matrix Spos Sneg ℝ)
    (K : Matrix Spos Spos ℝ) (ξ : Matrix Unit Sneg ℝ) :
    stationaryLaplaceZero v T cPos cNeg Ψ K ξ =
      stationaryLaplaceActive v T cPos cNeg Ψ K ξ * sfmBlockPosNegZero T * (-sfmBlock00 T)⁻¹ := by
  unfold stationaryLaplaceZero; rfl

/-- Full stationary Laplace transform `L_π(v; θ) = [L_π(v; θ)_{±} | L_π(v; θ)_0]`. -/
def stationaryLaplace (v : ℝ)
    (T : Matrix ((Spos ⊕ Sneg) ⊕ Szero) ((Spos ⊕ Sneg) ⊕ Szero) ℝ)
    (cPos : Spos → ℝ) (cNeg : Sneg → ℝ) (Ψ : Matrix Spos Sneg ℝ)
    (K : Matrix Spos Spos ℝ) (ξ : Matrix Unit Sneg ℝ) :
    Matrix Unit ((Spos ⊕ Sneg) ⊕ Szero) ℝ :=
  Matrix.fromCols (stationaryLaplaceActive v T cPos cNeg Ψ K ξ)
    (stationaryLaplaceZero v T cPos cNeg Ψ K ξ)

lemma stationaryLaplace_def (v : ℝ)
    (T : Matrix ((Spos ⊕ Sneg) ⊕ Szero) ((Spos ⊕ Sneg) ⊕ Szero) ℝ)
    (cPos : Spos → ℝ) (cNeg : Sneg → ℝ) (Ψ : Matrix Spos Sneg ℝ)
    (K : Matrix Spos Spos ℝ) (ξ : Matrix Unit Sneg ℝ) :
    stationaryLaplace v T cPos cNeg Ψ K ξ =
      Matrix.fromCols (stationaryLaplaceActive v T cPos cNeg Ψ K ξ)
        (stationaryLaplaceZero v T cPos cNeg Ψ K ξ) := by
  unfold stationaryLaplace; rfl

@[simp, grind =] lemma stationaryLaplace_apply_inl (v : ℝ)
    (T : Matrix ((Spos ⊕ Sneg) ⊕ Szero) ((Spos ⊕ Sneg) ⊕ Szero) ℝ)
    (cPos : Spos → ℝ) (cNeg : Sneg → ℝ) (Ψ : Matrix Spos Sneg ℝ)
    (K : Matrix Spos Spos ℝ) (ξ : Matrix Unit Sneg ℝ) (u : Unit) (a : Spos ⊕ Sneg) :
    stationaryLaplace v T cPos cNeg Ψ K ξ u (.inl a) =
      stationaryLaplaceActive v T cPos cNeg Ψ K ξ u a := by
  rw [stationaryLaplace_def, Matrix.fromCols_apply_inl]

@[simp, grind =] lemma stationaryLaplace_apply_inr (v : ℝ)
    (T : Matrix ((Spos ⊕ Sneg) ⊕ Szero) ((Spos ⊕ Sneg) ⊕ Szero) ℝ)
    (cPos : Spos → ℝ) (cNeg : Sneg → ℝ) (Ψ : Matrix Spos Sneg ℝ)
    (K : Matrix Spos Spos ℝ) (ξ : Matrix Unit Sneg ℝ) (u : Unit) (k : Szero) :
    stationaryLaplace v T cPos cNeg Ψ K ξ u (.inr k) =
      stationaryLaplaceZero v T cPos cNeg Ψ K ξ u k := by
  rw [stationaryLaplace_def, Matrix.fromCols_apply_inr]

end StationaryDensityAndLaplace

/-! ### 4. Laplace Transform Integral Identities and Total Mass Normalization -/

section LaplaceIntegrals

private lemma mul_exp_smul_mul_apply {m n p : Type*} [Fintype n]
    (L : Matrix m n ℝ) (E : Matrix n n ℝ) (R : Matrix n p ℝ) (i : m) (j : p) :
    (L * E * R) i j = ∑ a : n, ∑ b : n, (L i a * R b j) * E a b := by
  simp only [Matrix.mul_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
  ring

private lemma triple_mul_apply {ι m n p : Type*} [Fintype ι] [DecidableEq ι] [Fintype n]
    (A : Matrix m n ℝ) (B : Matrix n n ℝ) (C : Matrix n p ℝ)
    (DA : Matrix m (ι × n) ℝ) (DB : Matrix n (ι × n) ℝ) (DC : Matrix n (ι × p) ℝ)
    (i : m) (k : ι) (j : p) :
    (DA * ((1 : Matrix ι ι ℝ) ⊗ₖ (B * C)) +
      A * DB * ((1 : Matrix ι ι ℝ) ⊗ₖ C) +
      A * B * DC) i (k, j) =
      ∑ a : n, ∑ b : n,
        (DA i (k, a) * C b j * B a b +
         A i a * C b j * DB a (k, b) +
         A i a * DC b (k, j) * B a b) := by
  simp only [Matrix.add_apply, mul_one_kronecker_right_apply]
  simp only [Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm (f := fun b a ↦ A i a * DB a (k, b) * C b j),
    Finset.sum_comm (f := fun b a ↦ A i a * B a b * DC b (k, j))]
  simp only [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
  ring

/-- General Laplace transform of `x ↦ L * exp (x • K) * R` on `(0, ∞)` at rate `v > M`. -/
theorem laplace_mul_exp_smul_mul_eq {m n p : Type*} [Fintype n] [DecidableEq n]
    (L : Matrix m n ℝ) (K : Matrix n n ℝ) (R : Matrix n p ℝ) {C M v : ℝ}
    (hg : HasExpGrowthBound K C M) (hv : M < v) (i : m) (j : p) :
    IntegrableOn (fun x : ℝ ↦ Real.exp (-v * x) • (L * NormedSpace.exp (x • K) * R) i j)
        (Set.Ioi 0) ∧
      ∫ x in Set.Ioi (0 : ℝ), Real.exp (-v * x) • (L * NormedSpace.exp (x • K) * R) i j =
        (L * (v • (1 : Matrix n n ℝ) - K)⁻¹ * R) i j := by
  have hterm : ∀ a b : n, IntegrableOn
      (fun x : ℝ ↦ (L i a * R b j) * (Real.exp (-v * x) • NormedSpace.exp (x • K) a b))
      (Set.Ioi 0) := fun a b ↦ (hg.integrableOn_exp_neg_smul_exp hv a b).const_mul _
  have hsum_int : IntegrableOn (fun x : ℝ ↦
      ∑ a : n, ∑ b : n, (L i a * R b j) * (Real.exp (-v * x) • NormedSpace.exp (x • K) a b))
      (Set.Ioi 0) :=
    integrable_finsetSum Finset.univ fun a _ ↦ integrable_finsetSum Finset.univ fun b _ ↦
      hterm a b
  have heq : (fun x : ℝ ↦ Real.exp (-v * x) • (L * NormedSpace.exp (x • K) * R) i j) =
      fun x : ℝ ↦ ∑ a : n, ∑ b : n,
        (L i a * R b j) * (Real.exp (-v * x) • NormedSpace.exp (x • K) a b) := by
    funext x
    rw [mul_exp_smul_mul_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    simp only [smul_eq_mul]; ring
  rw [heq]
  refine ⟨hsum_int, ?_⟩
  rw [integral_finsetSum _ fun a _ ↦ integrable_finsetSum Finset.univ fun b _ ↦ hterm a b,
    mul_exp_smul_mul_apply]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [integral_finsetSum _ fun b _ ↦ hterm a b]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [integral_const_mul, hg.laplace_exp_smul_eq hv a b]
  simp only [RCLike.ofReal_real_eq_id, id_eq]

/-- Matrix-Laplace differentiation interchange for `x ↦ L(θ) * exp(x • K(θ)) * R(θ)` at rate
`v > M`. -/
theorem laplace_paramDeriv_mul_exp_smul_mul_eq {ι m n p : Type*} [Finite ι] [DecidableEq ι]
    [Fintype n] [DecidableEq n] {L : (ι → ℝ) → Matrix m n ℝ} {K : (ι → ℝ) → Matrix n n ℝ}
    {R : (ι → ℝ) → Matrix n p ℝ} {θ : ι → ℝ} (hL : IsParamDiffAt L θ)
    (hK : IsParamDiffAt K θ) (hR : IsParamDiffAt R θ) {C M v : ℝ}
    (hg : HasExpGrowthBound (K θ) C M) (hv : M < v) (i : m) (k : ι) (j : p) :
    IntegrableOn (fun x : ℝ ↦ Real.exp (-v * x) •
        paramDeriv (fun θ' ↦ L θ' * NormedSpace.exp (x • K θ') * R θ') θ i (k, j))
        (Set.Ioi 0) ∧
      ∫ x in Set.Ioi (0 : ℝ), Real.exp (-v * x) •
          paramDeriv (fun θ' ↦ L θ' * NormedSpace.exp (x • K θ') * R θ') θ i (k, j) =
        paramDeriv (fun θ' ↦ L θ' * (v • (1 : Matrix n n ℝ) - K θ')⁻¹ * R θ') θ i (k, j) := by
  let : Fintype ι := Fintype.ofFinite ι
  have hinv_diff : IsParamDiffAt (fun θ' ↦ (v • (1 : Matrix n n ℝ) - K θ')⁻¹) θ :=
    hK.inv_smul_one_sub v (hg.isUnit_smul_one_sub hv)
  have hterm1 : ∀ a b : n, IntegrableOn (fun x : ℝ ↦
      (paramDeriv L θ i (k, a) * R θ b j) * (Real.exp (-v * x) • NormedSpace.exp (x • K θ) a b))
      (Set.Ioi 0) := fun a b ↦ (hg.integrableOn_exp_neg_smul_exp hv a b).const_mul _
  have hterm2 : ∀ a b : n, IntegrableOn (fun x : ℝ ↦
      (L θ i a * R θ b j) * (Real.exp (-v * x) •
        paramDeriv (fun θ' ↦ NormedSpace.exp (x • K θ')) θ a (k, b))) (Set.Ioi 0) :=
    fun a b ↦ (hK.hasParamDerivAt.laplace_paramDeriv_exp_smul_eq hg hv a b k).1.const_mul _
  have hterm3 : ∀ a b : n, IntegrableOn (fun x : ℝ ↦
      (L θ i a * paramDeriv R θ b (k, j)) * (Real.exp (-v * x) • NormedSpace.exp (x • K θ) a b))
      (Set.Ioi 0) := fun a b ↦ (hg.integrableOn_exp_neg_smul_exp hv a b).const_mul _
  have hi1 : IntegrableOn (fun x : ℝ ↦ ∑ a : n, ∑ b : n,
      (paramDeriv L θ i (k, a) * R θ b j) * (Real.exp (-v * x) • NormedSpace.exp (x • K θ) a b))
      (Set.Ioi 0) :=
    integrable_finsetSum Finset.univ fun a _ ↦ integrable_finsetSum Finset.univ fun b _ ↦
      hterm1 a b
  have hi2 : IntegrableOn (fun x : ℝ ↦ ∑ a : n, ∑ b : n, (L θ i a * R θ b j) *
      (Real.exp (-v * x) • paramDeriv (fun θ' ↦ NormedSpace.exp (x • K θ')) θ a (k, b)))
      (Set.Ioi 0) :=
    integrable_finsetSum Finset.univ fun a _ ↦ integrable_finsetSum Finset.univ fun b _ ↦
      hterm2 a b
  have hi3 : IntegrableOn (fun x : ℝ ↦ ∑ a : n, ∑ b : n,
      (L θ i a * paramDeriv R θ b (k, j)) * (Real.exp (-v * x) • NormedSpace.exp (x • K θ) a b))
      (Set.Ioi 0) :=
    integrable_finsetSum Finset.univ fun a _ ↦ integrable_finsetSum Finset.univ fun b _ ↦
      hterm3 a b
  have heq : (fun x : ℝ ↦ Real.exp (-v * x) •
        paramDeriv (fun θ' ↦ L θ' * NormedSpace.exp (x • K θ') * R θ') θ i (k, j)) =
      fun x : ℝ ↦
        (∑ a : n, ∑ b : n,
          (paramDeriv L θ i (k, a) * R θ b j) *
            (Real.exp (-v * x) • NormedSpace.exp (x • K θ) a b)) +
        (∑ a : n, ∑ b : n, (L θ i a * R θ b j) * (Real.exp (-v * x) •
          paramDeriv (fun θ' ↦ NormedSpace.exp (x • K θ')) θ a (k, b))) +
        (∑ a : n, ∑ b : n,
          (L θ i a * paramDeriv R θ b (k, j)) *
            (Real.exp (-v * x) • NormedSpace.exp (x • K θ) a b)) := by
    funext x
    rw [matrixTripleProductDeriv hL (hK.exp_smul x) hR, triple_mul_apply, smul_eq_mul,
      Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    simp only [smul_eq_mul]
    ring
  rw [heq]
  refine ⟨(hi1.add hi2).add hi3, ?_⟩
  have hsplit : (∫ x in Set.Ioi (0 : ℝ),
        (∑ a : n, ∑ b : n, (paramDeriv L θ i (k, a) * R θ b j) *
          (Real.exp (-v * x) • NormedSpace.exp (x • K θ) a b)) +
        (∑ a : n, ∑ b : n, (L θ i a * R θ b j) * (Real.exp (-v * x) •
          paramDeriv (fun θ' ↦ NormedSpace.exp (x • K θ')) θ a (k, b))) +
        (∑ a : n, ∑ b : n, (L θ i a * paramDeriv R θ b (k, j)) *
          (Real.exp (-v * x) • NormedSpace.exp (x • K θ) a b))) =
      (∫ x in Set.Ioi (0 : ℝ), ∑ a : n, ∑ b : n,
          (paramDeriv L θ i (k, a) * R θ b j) *
            (Real.exp (-v * x) • NormedSpace.exp (x • K θ) a b)) +
        (∫ x in Set.Ioi (0 : ℝ), ∑ a : n, ∑ b : n, (L θ i a * R θ b j) *
          (Real.exp (-v * x) • paramDeriv (fun θ' ↦ NormedSpace.exp (x • K θ')) θ a (k, b))) +
        (∫ x in Set.Ioi (0 : ℝ), ∑ a : n, ∑ b : n,
          (L θ i a * paramDeriv R θ b (k, j)) *
            (Real.exp (-v * x) • NormedSpace.exp (x • K θ) a b)) := by
    calc _ = (∫ x in Set.Ioi (0 : ℝ),
            (∑ a : n, ∑ b : n, (paramDeriv L θ i (k, a) * R θ b j) *
              (Real.exp (-v * x) • NormedSpace.exp (x • K θ) a b)) +
            (∑ a : n, ∑ b : n, (L θ i a * R θ b j) * (Real.exp (-v * x) •
              paramDeriv (fun θ' ↦ NormedSpace.exp (x • K θ')) θ a (k, b)))) +
          (∫ x in Set.Ioi (0 : ℝ), ∑ a : n, ∑ b : n,
            (L θ i a * paramDeriv R θ b (k, j)) *
              (Real.exp (-v * x) • NormedSpace.exp (x • K θ) a b)) :=
          integral_add (hi1.add hi2) hi3
      _ = _ := congrArg (· + _) (integral_add hi1 hi2)
  rw [hsplit,
    integral_finsetSum _ fun a _ ↦ integrable_finsetSum Finset.univ fun b _ ↦ hterm1 a b,
    integral_finsetSum _ fun a _ ↦ integrable_finsetSum Finset.univ fun b _ ↦ hterm2 a b,
    integral_finsetSum _ fun a _ ↦ integrable_finsetSum Finset.univ fun b _ ↦ hterm3 a b,
    matrixTripleProductDeriv hL hinv_diff hR, triple_mul_apply,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [integral_finsetSum _ fun b _ ↦ hterm1 a b,
    integral_finsetSum _ fun b _ ↦ hterm2 a b,
    integral_finsetSum _ fun b _ ↦ hterm3 a b,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [integral_const_mul, integral_const_mul, integral_const_mul,
    hg.laplace_exp_smul_eq hv a b,
    laplace_expDeriv_eq_paramDeriv_inv hK hg hv a b k]
  simp only [RCLike.ofReal_real_eq_id, id_eq]

section StationaryIntegrals

variable {Spos Sneg Szero : Type*} [Fintype Spos] [DecidableEq Spos]
  [Fintype Sneg] [DecidableEq Sneg] [Fintype Szero] [DecidableEq Szero]

/-- Entrywise Laplace transform identity for the active-phase stationary density
`[π_+(x; θ) | π_-(x; θ)]` at rate `v > M`. -/
theorem stationaryLaplaceActive_eq_integral
    (T : Matrix ((Spos ⊕ Sneg) ⊕ Szero) ((Spos ⊕ Sneg) ⊕ Szero) ℝ)
    (cPos : Spos → ℝ) (cNeg : Sneg → ℝ) (Ψ : Matrix Spos Sneg ℝ)
    (K : Matrix Spos Spos ℝ) (ξ : Matrix Unit Sneg ℝ)
    {C M v : ℝ} (hg : HasExpGrowthBound K C M) (hv : M < v) (u : Unit) (a : Spos ⊕ Sneg) :
    IntegrableOn (fun x : ℝ ↦
        Real.exp (-v * x) • stationaryDensityActive x T cPos cNeg Ψ K ξ u a) (Set.Ioi 0) ∧
      ∫ x in Set.Ioi (0 : ℝ),
          Real.exp (-v * x) • stationaryDensityActive x T cPos cNeg Ψ K ξ u a =
        stationaryLaplaceActive v T cPos cNeg Ψ K ξ u a :=
  laplace_mul_exp_smul_mul_eq
    (stationaryBoundaryProb T cPos cNeg Ψ K ξ * sfmBlockThetaPos T)
    K (stationaryDensityFactor cPos cNeg Ψ) hg hv u a

/-- Entrywise Laplace transform identity for the zero-rate stationary density `π_0(x; θ)` at rate
`v > M`. -/
theorem stationaryLaplaceZero_eq_integral
    (T : Matrix ((Spos ⊕ Sneg) ⊕ Szero) ((Spos ⊕ Sneg) ⊕ Szero) ℝ)
    (cPos : Spos → ℝ) (cNeg : Sneg → ℝ) (Ψ : Matrix Spos Sneg ℝ)
    (K : Matrix Spos Spos ℝ) (ξ : Matrix Unit Sneg ℝ)
    {C M v : ℝ} (hg : HasExpGrowthBound K C M) (hv : M < v) (u : Unit) (k : Szero) :
    IntegrableOn (fun x : ℝ ↦
        Real.exp (-v * x) • stationaryDensityZero x T cPos cNeg Ψ K ξ u k) (Set.Ioi 0) ∧
      ∫ x in Set.Ioi (0 : ℝ),
          Real.exp (-v * x) • stationaryDensityZero x T cPos cNeg Ψ K ξ u k =
        stationaryLaplaceZero v T cPos cNeg Ψ K ξ u k := by
  have h := laplace_mul_exp_smul_mul_eq
    (stationaryBoundaryProb T cPos cNeg Ψ K ξ * sfmBlockThetaPos T)
    K (stationaryDensityFactor cPos cNeg Ψ * sfmBlockPosNegZero T * (-sfmBlock00 T)⁻¹)
    hg hv u k
  have heq_dens : (fun x : ℝ ↦ Real.exp (-v * x) • stationaryDensityZero x T cPos cNeg Ψ K ξ u k) =
      fun x : ℝ ↦ Real.exp (-v * x) •
        ((stationaryBoundaryProb T cPos cNeg Ψ K ξ * sfmBlockThetaPos T) *
          NormedSpace.exp (x • K) *
          (stationaryDensityFactor cPos cNeg Ψ *
            sfmBlockPosNegZero T * (-sfmBlock00 T)⁻¹)) u k := by
    funext x
    simp only [stationaryDensityZero_def, stationaryDensityActive_def, Matrix.mul_assoc]
  rw [heq_dens, stationaryLaplaceZero_def, stationaryLaplaceActive_def]
  simpa only [Matrix.mul_assoc] using h

/-- Entrywise Laplace transform identity for the full stationary density `π(x; θ)` at rate
`v > M`. -/
theorem stationaryLaplace_eq_integral
    (T : Matrix ((Spos ⊕ Sneg) ⊕ Szero) ((Spos ⊕ Sneg) ⊕ Szero) ℝ)
    (cPos : Spos → ℝ) (cNeg : Sneg → ℝ) (Ψ : Matrix Spos Sneg ℝ)
    (K : Matrix Spos Spos ℝ) (ξ : Matrix Unit Sneg ℝ)
    {C M v : ℝ} (hg : HasExpGrowthBound K C M) (hv : M < v)
    (u : Unit) (a : (Spos ⊕ Sneg) ⊕ Szero) :
    IntegrableOn (fun x : ℝ ↦
        Real.exp (-v * x) • stationaryDensity x T cPos cNeg Ψ K ξ u a) (Set.Ioi 0) ∧
      ∫ x in Set.Ioi (0 : ℝ),
          Real.exp (-v * x) • stationaryDensity x T cPos cNeg Ψ K ξ u a =
        stationaryLaplace v T cPos cNeg Ψ K ξ u a := by
  rcases a with b | k
  · simpa only [stationaryDensity_apply_inl, stationaryLaplace_apply_inl] using
      stationaryLaplaceActive_eq_integral T cPos cNeg Ψ K ξ hg hv u b
  · simpa only [stationaryDensity_apply_inr, stationaryLaplace_apply_inr] using
      stationaryLaplaceZero_eq_integral T cPos cNeg Ψ K ξ hg hv u k

/-- Total stationary probability normalization: `p(θ) 1 + ∫₀^∞ π(x; θ) 1 dx = 1` whenever `K`
decays exponentially (`M < 0`) and `D(θ) ≠ 0`. -/
theorem stationaryTotalMass_eq_one
    (T : Matrix ((Spos ⊕ Sneg) ⊕ Szero) ((Spos ⊕ Sneg) ⊕ Szero) ℝ)
    (cPos : Spos → ℝ) (cNeg : Sneg → ℝ) (Ψ : Matrix Spos Sneg ℝ)
    (K : Matrix Spos Spos ℝ) (ξ : Matrix Unit Sneg ℝ)
    {C M : ℝ} (hg : HasExpGrowthBound K C M) (hM : M < 0)
    (hD : stationaryAlphaDenom T cPos cNeg Ψ K ξ () () ≠ 0) :
    (∑ a : Sneg ⊕ Szero, stationaryBoundaryProb T cPos cNeg Ψ K ξ () a) +
      ∑ b : (Spos ⊕ Sneg) ⊕ Szero,
        ∫ x in Set.Ioi (0 : ℝ), stationaryDensity x T cPos cNeg Ψ K ξ () b = 1 := by
  have hint : ∀ b : (Spos ⊕ Sneg) ⊕ Szero,
      ∫ x in Set.Ioi (0 : ℝ), stationaryDensity x T cPos cNeg Ψ K ξ () b =
        stationaryLaplace 0 T cPos cNeg Ψ K ξ () b := fun b ↦ by
    have h := (stationaryLaplace_eq_integral T cPos cNeg Ψ K ξ hg hM () b).2
    simpa only [neg_zero, zero_mul, Real.exp_zero, one_smul] using h
  simp_rw [hint]
  have hsum_p : (∑ a : Sneg ⊕ Szero, stationaryBoundaryProb T cPos cNeg Ψ K ξ () a) =
      (stationaryBoundaryProb T cPos cNeg Ψ K ξ * sfmOnesCol (Sneg ⊕ Szero) ℝ) () () := by
    rw [mul_sfmOnesCol_apply]
  have hsum_L : (∑ b : (Spos ⊕ Sneg) ⊕ Szero,
      stationaryLaplace 0 T cPos cNeg Ψ K ξ () b) =
      (stationaryLaplaceActive 0 T cPos cNeg Ψ K ξ * sfmOnesCol (Spos ⊕ Sneg) ℝ +
        stationaryLaplaceZero 0 T cPos cNeg Ψ K ξ * sfmOnesCol Szero ℝ) () () := by
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
    simp only [stationaryLaplace_apply_inl, stationaryLaplace_apply_inr, mul_sfmOnesCol_apply,
      Fintype.sum_sum_type, Matrix.add_apply]
  rw [hsum_p, hsum_L, ← Matrix.add_apply]
  have hmat : stationaryBoundaryProb T cPos cNeg Ψ K ξ * sfmOnesCol (Sneg ⊕ Szero) ℝ +
      (stationaryLaplaceActive 0 T cPos cNeg Ψ K ξ * sfmOnesCol (Spos ⊕ Sneg) ℝ +
        stationaryLaplaceZero 0 T cPos cNeg Ψ K ξ * sfmOnesCol Szero ℝ) = 1 := by
    have hprod : stationaryAlphaMat T cPos cNeg Ψ K ξ *
        stationaryAlphaDenom T cPos cNeg Ψ K ξ = 1 := by
      rw [stationaryAlphaMat_def]
      exact Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp
        ((stationaryAlphaDenom_isUnit T cPos cNeg Ψ K ξ).mpr hD))
    rw [← hprod, stationaryBoundaryProb_eq_mul, stationaryLaplaceZero_def,
      stationaryLaplaceActive_def, stationaryBoundaryProb_eq_mul, stationaryAlphaDenom_def,
      stationaryNonposReturnVec_def, stationaryZeroReturnVec_def]
    simp only [zero_smul, zero_sub, Matrix.mul_add, Matrix.mul_assoc]
  rw [hmat, Matrix.one_apply_eq]

end StationaryIntegrals

end LaplaceIntegrals

/-! ### 5. Parametric Differentiability of `K(θ) = K(0; θ)` -/

section FluidKDiff

variable {ι Spos Sneg Szero : Type*} [DecidableEq ι] [Fintype Spos] [DecidableEq Spos]
  [Fintype Sneg] [DecidableEq Sneg] [Fintype Szero] [DecidableEq Szero]

/-- Parametric differentiability of `K(θ) = Q_{++}(0; θ) + Ψ(θ) Q_{-+}(0; θ)`. -/
theorem isParamDiffAt_stationaryFluidK
    {T : (ι → ℝ) → Matrix ((Spos ⊕ Sneg) ⊕ Szero) ((Spos ⊕ Sneg) ⊕ Szero) ℝ}
    {cPos : (ι → ℝ) → Spos → ℝ} {cNeg : (ι → ℝ) → Sneg → ℝ}
    {Ψ : (ι → ℝ) → Matrix Spos Sneg ℝ} {θ : ι → ℝ}
    (hT : IsParamDiffAt T θ)
    (hcPos : IsParamDiffAt (fun θ' ↦ fluidCPos (cPos θ')) θ) (hpos : ∀ i, cPos θ i ≠ 0)
    (hcNeg : IsParamDiffAt (fun θ' ↦ fluidAbsCNeg (cNeg θ')) θ) (hneg : ∀ j, cNeg θ j ≠ 0)
    (h00 : IsUnit (-sfmBlock00 (T θ))) (hΨ : IsParamDiffAt Ψ θ) :
    IsParamDiffAt (fun θ' ↦ stationaryFluidK (T θ') (cPos θ') (cNeg θ') (Ψ θ')) θ := by
  have heq : (fun θ' ↦ stationaryFluidK (T θ') (cPos θ') (cNeg θ') (Ψ θ')) = fun θ' ↦
      (fluidCPos (cPos θ'))⁻¹ *
          (sfmBlockPP (T θ') + sfmBlockP0 (T θ') * (-sfmBlock00 (T θ'))⁻¹ * sfmBlock0P (T θ')) +
        Ψ θ' * ((fluidAbsCNeg (cNeg θ'))⁻¹ *
          (sfmBlockMP (T θ') +
            sfmBlockM0 (T θ') * (-sfmBlock00 (T θ'))⁻¹ * sfmBlock0P (T θ'))) := by
    funext θ'; exact stationaryFluidK_eq (T θ') (cPos θ') (cNeg θ') (Ψ θ')
  have hinv00 : IsParamDiffAt (fun θ' ↦ (-sfmBlock00 (T θ'))⁻¹) θ :=
    (isParamDiffAt_sfmBlock00 hT).neg.inv h00
  have hQpp : IsParamDiffAt (fun θ' ↦ (fluidCPos (cPos θ'))⁻¹ *
      (sfmBlockPP (T θ') + sfmBlockP0 (T θ') * (-sfmBlock00 (T θ'))⁻¹ * sfmBlock0P (T θ'))) θ :=
    (hcPos.inv (isUnit_fluidCPos hpos)).mul
      ((isParamDiffAt_sfmBlockPP hT).add
        (((isParamDiffAt_sfmBlockP0 hT).mul hinv00).mul (isParamDiffAt_sfmBlock0P hT)))
  have hQmp : IsParamDiffAt (fun θ' ↦ (fluidAbsCNeg (cNeg θ'))⁻¹ *
      (sfmBlockMP (T θ') + sfmBlockM0 (T θ') * (-sfmBlock00 (T θ'))⁻¹ * sfmBlock0P (T θ'))) θ :=
    (hcNeg.inv (isUnit_fluidAbsCNeg hneg)).mul
      ((isParamDiffAt_sfmBlockMP hT).add
        (((isParamDiffAt_sfmBlockM0 hT).mul hinv00).mul (isParamDiffAt_sfmBlock0P hT)))
  rw [heq]; exact hQpp.add (hΨ.mul hQmp)

/-- Expanded derivative of `K(θ)` when `Szero` is empty. -/
theorem stationaryFluidK_paramDeriv_of_isEmpty [Fintype ι] [IsEmpty Szero]
    {T : (ι → ℝ) → Matrix ((Spos ⊕ Sneg) ⊕ Szero) ((Spos ⊕ Sneg) ⊕ Szero) ℝ}
    {cPos : (ι → ℝ) → Spos → ℝ} {cNeg : (ι → ℝ) → Sneg → ℝ}
    {Ψ : (ι → ℝ) → Matrix Spos Sneg ℝ} {θ : ι → ℝ}
    (hT : IsParamDiffAt T θ)
    (hcPos : IsParamDiffAt (fun θ' ↦ fluidCPos (cPos θ')) θ) (hpos : ∀ i, cPos θ i ≠ 0)
    (hcNeg : IsParamDiffAt (fun θ' ↦ fluidAbsCNeg (cNeg θ')) θ) (hneg : ∀ j, cNeg θ j ≠ 0)
    (hΨ : IsParamDiffAt Ψ θ) :
    paramDeriv (fun θ' ↦ stationaryFluidK (T θ') (cPos θ') (cNeg θ') (Ψ θ')) θ =
      paramDeriv (fun θ' ↦ (fluidCPos (cPos θ'))⁻¹) θ *
          ((1 : Matrix ι ι ℝ) ⊗ₖ sfmBlockPP (T θ)) +
        (fluidCPos (cPos θ))⁻¹ * paramDeriv (fun θ' ↦ sfmBlockPP (T θ')) θ +
        (paramDeriv Ψ θ *
          ((1 : Matrix ι ι ℝ) ⊗ₖ ((fluidAbsCNeg (cNeg θ))⁻¹ * sfmBlockMP (T θ))) +
          Ψ θ * (paramDeriv (fun θ' ↦ (fluidAbsCNeg (cNeg θ'))⁻¹) θ *
              ((1 : Matrix ι ι ℝ) ⊗ₖ sfmBlockMP (T θ)) +
            (fluidAbsCNeg (cNeg θ))⁻¹ * paramDeriv (fun θ' ↦ sfmBlockMP (T θ')) θ)) := by
  have heq : (fun θ' ↦ stationaryFluidK (T θ') (cPos θ') (cNeg θ') (Ψ θ')) = fun θ' ↦
      (fluidCPos (cPos θ'))⁻¹ * sfmBlockPP (T θ') +
        Ψ θ' * ((fluidAbsCNeg (cNeg θ'))⁻¹ * sfmBlockMP (T θ')) := by
    funext θ'; exact stationaryFluidK_of_isEmpty (T θ') (cPos θ') (cNeg θ') (Ψ θ')
  have hinvPos := hcPos.inv (isUnit_fluidCPos hpos)
  have hinvNeg := hcNeg.inv (isUnit_fluidAbsCNeg hneg)
  rw [heq, paramDeriv_add (hinvPos.mul (isParamDiffAt_sfmBlockPP hT))
      (hΨ.mul (hinvNeg.mul (isParamDiffAt_sfmBlockMP hT))),
    paramDeriv_mul hinvPos (isParamDiffAt_sfmBlockPP hT),
    paramDeriv_mul hΨ (hinvNeg.mul (isParamDiffAt_sfmBlockMP hT)),
    paramDeriv_mul hinvNeg (isParamDiffAt_sfmBlockMP hT)]

end FluidKDiff

end Papers.arxiv_2605_21209
