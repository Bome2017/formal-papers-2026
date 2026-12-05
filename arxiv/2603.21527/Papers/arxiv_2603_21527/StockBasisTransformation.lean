module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Umpei Miyamoto, "A linear-algebraic
   formulation of dimensional analysis with constraints", arXiv:2603.21527 (v2),
   https://arxiv.org/abs/2603.21527. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_21527.BasisTransformation
public import Papers.arxiv_2603_21527.StockMarketIndicators

import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Basis Transformation for Stock-Market Indicators (`arXiv:2603.21527v2`, Appendix B.2)

Formalization of Appendix B.2 ("Example for stock-market indicators") of Umpei Miyamoto, *A
linear-algebraic formulation of dimensional analysis with constraints* (`arXiv:2603.21527v2`),
verified using only standard Lean axioms.

## Main declarations

- `Papers.arxiv_2603_21527.stockM`, `Papers.arxiv_2603_21527.stockMInv`: explicit `8 × 8`
  invertible basis-change matrix `M ∈ GL_8(ℝ)` (Eq. 84) and its exact inverse.
- `Papers.arxiv_2603_21527.stockETilde`,
  `Papers.arxiv_2603_21527.stockETilde_isKernelBasisMatrix`: transformed kernel basis matrix
  `Ẽ = E * M` of `ker stockA`.
- `Papers.arxiv_2603_21527.piVec_stockETilde_0`..`Papers.arxiv_2603_21527.piVec_stockETilde_7`:
  explicit transformed dimensionless quantities `π̃₁, …, π̃₈` in terms of `π₁, …, π₈` (Eq. 85).
- `Papers.arxiv_2603_21527.stockCTilde`, `Papers.arxiv_2603_21527.stockCTilde_rank`,
  `Papers.arxiv_2603_21527.stock_tilde_effectiveDimlessCount`,
  `Papers.arxiv_2603_21527.stock_tilde_ker_equiv`: transformed reduced constraint matrix
  `C̃ = C (Mᵀ)⁻¹`, rank invariance `rank C̃ = rank C = 6`, unchanged effective count `d_eff = 2`,
  and linear isomorphism `ker C ≃ₗ[ℝ] ker C̃`.
- `Papers.arxiv_2603_21527.stock_basisTransformation_witness`: unconditional non-degenerate
  firm-state witness verifying the basis transformation and Eq. (85) numerically.

## Source correspondence

- `arxiv_v2.tex` (`arXiv:2603.21527v2`, Appendix B.2, lines
  971–1004):
  - Equation (84): `stockM`, `stockMInv`, `stockM_mul_inv`, `stockMInv_mul`, `stockM_isUnit`,
    `stockM_inv_eq`, `stockETilde`, `stockETilde_isKernelBasisMatrix`.
  - Equation (85): `piVec_stockETilde_0`..`piVec_stockETilde_7`.
  - Lines 1003–1004: `stockCTilde`, `stockCTilde_eq_mul_inv_transpose`,
    `stockCTilde_eq_reducedConstraintMatrix`, `stockCTilde_rank`, `stockCTilde_rank_eq_stockC_rank`,
    `stock_tilde_effectiveDimlessCount`, `stock_tilde_ker_equiv`.

## Formalization notes

None in Appendix B.2.
-/

public section

namespace Papers.arxiv_2603_21527

open Function Matrix Module Set
open scoped Matrix

/-! ### Basis-change matrix `M ∈ GL_8(ℝ)` and transformed kernel basis `Ẽ` (Eq. 84) -/

/-- Explicit `8 × 8` change-of-basis matrix `M ∈ GL_8(ℝ)` for the stock-market system (Eq. 84). -/
@[expose] def stockM : Matrix (Fin 8) (Fin 8) ℝ :=
  Matrix.of
    ![![ 1, -2, 0,  0,  0,  0, 0, 0],
      ![ 0,  1, 0,  0,  0,  2, 0, 0],
      ![ 0,  0, 1,  0,  0,  0, 1, 0],
      ![ 0,  0, 0,  1,  0, -2, 0, 3],
      ![ 0,  0, 0,  0,  1,  0, 0, 0],
      ![ 0,  0, 0,  0, -1,  1, 0, 0],
      ![-2,  0, 0, -2,  0,  0, 1, 0],
      ![ 0,  0, 0,  0,  0,  0, 0, 1]]

/-- Explicit inverse `M⁻¹` of `stockM`. -/
@[expose] def stockMInv : Matrix (Fin 8) (Fin 8) ℝ :=
  Matrix.of
    ![![ 1,  2, 0,  0, -4, -4,  0,  0],
      ![ 0,  1, 0,  0, -2, -2,  0,  0],
      ![-2, -4, 1, -2,  4,  4, -1,  6],
      ![ 0,  0, 0,  1,  2,  2,  0, -3],
      ![ 0,  0, 0,  0,  1,  0,  0,  0],
      ![ 0,  0, 0,  0,  1,  1,  0,  0],
      ![ 2,  4, 0,  2, -4, -4,  1, -6],
      ![ 0,  0, 0,  0,  0,  0,  0,  1]]

/-- Right inverse identity `stockM * stockMInv = 1`. -/
theorem stockM_mul_inv : stockM * stockMInv = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [stockM, stockMInv, Matrix.mul_apply, Fin.sum_univ_eight] <;> norm_num

/-- Left inverse identity `stockMInv * stockM = 1`. -/
theorem stockMInv_mul : stockMInv * stockM = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [stockM, stockMInv, Matrix.mul_apply, Fin.sum_univ_eight] <;> norm_num

/-- Invertibility of `stockM` (`M ∈ GL_8(ℝ)`, Eq. 84). -/
theorem stockM_isUnit : IsUnit stockM :=
  ⟨⟨stockM, stockMInv, stockM_mul_inv, stockMInv_mul⟩, rfl⟩

/-- `stockM` is nontrivial (`stockM ≠ 1`). -/
theorem stockM_ne_one : stockM ≠ 1 := fun h ↦ by
  have h01 := congrFun (congrFun h 0) 1
  simp [stockM] at h01

/-- Explicit identification `stockM⁻¹ = stockMInv`. -/
theorem stockM_inv_eq : stockM⁻¹ = stockMInv :=
  Matrix.inv_eq_right_inv stockM_mul_inv

/-- Explicit identification `(stockMᵀ)⁻¹ = stockMInvᵀ`. -/
theorem stockM_transpose_inv_eq : (stockMᵀ)⁻¹ = stockMInvᵀ := by
  refine Matrix.inv_eq_right_inv ?_
  rw [← Matrix.transpose_mul, stockMInv_mul, Matrix.transpose_one]

/-- Transformed kernel basis matrix `Ẽ = E * M` for the stock-market system (Eq. 84). -/
@[expose] def stockETilde : Matrix (Fin 10) (Fin 8) ℝ :=
  stockE * stockM

theorem stockETilde_def : stockETilde = stockE * stockM := rfl

/-- `stockETilde` is a kernel basis matrix of `stockA`. -/
theorem stockETilde_isKernelBasisMatrix : IsKernelBasisMatrix stockA stockETilde :=
  isKernelBasisMatrix_mul stockE_isKernelBasisMatrix stockM_isUnit

/-- `stockETilde` differs from the original basis `stockE`. -/
theorem stockETilde_ne_stockE : stockETilde ≠ stockE := fun h ↦ by
  have h01 := congrFun (congrFun h 0) 1
  have hE0 : stockE 0 = ![1, 0, 0, 0, 0, 0, 0, 0] := rfl
  simp only [stockETilde_def, Matrix.mul_apply, Fin.sum_univ_eight, hE0] at h01
  simp [stockM] at h01

/-! ### Transformed dimensionless quantities `π̃₁, …, π̃₈` (Eq. 85) -/

/-- Logarithmic transformation `ln π̃ = Mᵀ ln π` for the stock-market basis change. -/
theorem logVec_piVec_stockETilde {x : Fin 10 → ℝ} (hx : IsPosVec x) :
    logVec (piVec stockETilde x) = Matrix.toEuclideanLin stockMᵀ (logVec (piVec stockE x)) :=
  logVec_piVec_mul stockE stockM hx

private lemma piVec_stockETilde_eval {x : Fin 10 → ℝ} (hx : IsPosVec x) (k : Fin 8) :
    piVec stockETilde x k =
      piVec stockE x 0 ^ stockM 0 k * piVec stockE x 1 ^ stockM 1 k *
      piVec stockE x 2 ^ stockM 2 k * piVec stockE x 3 ^ stockM 3 k *
      piVec stockE x 4 ^ stockM 4 k * piVec stockE x 5 ^ stockM 5 k *
      piVec stockE x 6 ^ stockM 6 k * piVec stockE x 7 ^ stockM 7 k := by
  rw [stockETilde_def, piVec_mul_apply stockE stockM hx k, Fin.prod_univ_eight]

/-- `π̃₁ = π₁ π₇⁻²` (Eq. 85). -/
theorem piVec_stockETilde_0 {x : Fin 10 → ℝ} (hx : IsPosVec x) :
    piVec stockETilde x 0 = piVec stockE x 0 * piVec stockE x 6 ^ (-2 : ℝ) := by
  rw [piVec_stockETilde_eval hx]; simp [stockM]

/-- `π̃₂ = π₁⁻² π₂` (Eq. 85). -/
theorem piVec_stockETilde_1 {x : Fin 10 → ℝ} (hx : IsPosVec x) :
    piVec stockETilde x 1 = piVec stockE x 0 ^ (-2 : ℝ) * piVec stockE x 1 := by
  rw [piVec_stockETilde_eval hx]; simp [stockM]

/-- `π̃₃ = π₃` (Eq. 85). -/
theorem piVec_stockETilde_2 {x : Fin 10 → ℝ} (hx : IsPosVec x) :
    piVec stockETilde x 2 = piVec stockE x 2 := by
  rw [piVec_stockETilde_eval hx]; simp [stockM]

/-- `π̃₄ = π₄ π₇⁻²` (Eq. 85). -/
theorem piVec_stockETilde_3 {x : Fin 10 → ℝ} (hx : IsPosVec x) :
    piVec stockETilde x 3 = piVec stockE x 3 * piVec stockE x 6 ^ (-2 : ℝ) := by
  rw [piVec_stockETilde_eval hx]; simp [stockM]

/-- `π̃₅ = π₅ / π₆` (Eq. 85). -/
theorem piVec_stockETilde_4 {x : Fin 10 → ℝ} (hx : IsPosVec x) :
    piVec stockETilde x 4 = piVec stockE x 4 / piVec stockE x 5 := by
  rw [piVec_stockETilde_eval hx]
  simp [stockM, Real.rpow_neg_one, div_eq_mul_inv]

/-- `π̃₆ = π₂² π₄⁻² π₆` (Eq. 85). -/
theorem piVec_stockETilde_5 {x : Fin 10 → ℝ} (hx : IsPosVec x) :
    piVec stockETilde x 5 =
      piVec stockE x 1 ^ (2 : ℝ) * piVec stockE x 3 ^ (-2 : ℝ) * piVec stockE x 5 := by
  rw [piVec_stockETilde_eval hx]; simp [stockM, mul_assoc]

/-- `π̃₇ = π₃ π₇` (Eq. 85). -/
theorem piVec_stockETilde_6 {x : Fin 10 → ℝ} (hx : IsPosVec x) :
    piVec stockETilde x 6 = piVec stockE x 2 * piVec stockE x 6 := by
  rw [piVec_stockETilde_eval hx]; simp [stockM]

/-- `π̃₈ = π₄³ π₈` (Eq. 85). -/
theorem piVec_stockETilde_7 {x : Fin 10 → ℝ} (hx : IsPosVec x) :
    piVec stockETilde x 7 = piVec stockE x 3 ^ (3 : ℝ) * piVec stockE x 7 := by
  rw [piVec_stockETilde_eval hx]; simp [stockM]

/-! ### Transformed constraint matrix `C̃`, rank invariance, and admissible subspace -/

/-- Transformed reduced constraint matrix `C̃ = C (Mᵀ)⁻¹ = C (M⁻¹)ᵀ` for the stock-market
basis change (`arXiv:2603.21527v2`, lines 1003–1004). -/
@[expose] def stockCTilde : Matrix (Fin 6) (Fin 8) ℝ :=
  stockC * stockMInvᵀ

theorem stockCTilde_def : stockCTilde = stockC * stockMInvᵀ := rfl

/-- Explicit `6 × 8` entries of `stockCTilde`. -/
theorem stockCTilde_eq_matrix :
    stockCTilde = Matrix.of
      ![![ 1,  1, -2,  0, 0, 0,  2, 0],
        ![-1,  0,  2,  0, 0, 0, -1, 0],
        ![-1, -1,  0,  1, 0, 0,  0, 0],
        ![-6, -3,  9,  2, 1, 1, -8, 0],
        ![-3, -2,  2,  2, 0, 1, -2, 0],
        ![ 2,  1,  2, -3, 0, 0, -2, 1]] := by
  have hC : stockC = Matrix.of
      ![![-1, 1, 0, 0, 0, 0, 0, 0],
        ![-1, 0, 1, 0, 0, 0, 1, 0],
        ![1, -1, 0, 1, 0, 0, 0, 0],
        ![0, -1, 1, 0, 1, 0, 0, 0],
        ![1, 0, 0, 0, 0, 1, 0, 0],
        ![0, 1, 0, 0, 0, 0, 0, 1]] := rfl
  rw [stockCTilde_def, hC]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [stockMInv, Matrix.mul_apply, Fin.sum_univ_eight] <;> norm_num

/-- `stockCTilde = stockC * (stockMᵀ)⁻¹` (Eq. 82). -/
theorem stockCTilde_eq_mul_inv_transpose : stockCTilde = stockC * (stockMᵀ)⁻¹ := by
  rw [stockCTilde_def, stockM_transpose_inv_eq]

/-- Factorization `C̃ Ẽᵀ = J` in the transformed stock-market basis. -/
theorem stockCTilde_mul_transpose : stockCTilde * stockETildeᵀ = stockJ := by
  calc stockCTilde * stockETildeᵀ
      = stockC * (stockMInvᵀ * stockMᵀ) * stockEᵀ := by
        simp only [stockCTilde_def, stockETilde_def, Matrix.transpose_mul, Matrix.mul_assoc]
    _ = stockC * (stockM * stockMInv)ᵀ * stockEᵀ := by rw [← Matrix.transpose_mul]
    _ = stockC * stockEᵀ := by rw [stockM_mul_inv, Matrix.transpose_one, Matrix.mul_one]
    _ = stockJ := stockC_mul_transpose

/-- Identification `stockCTilde = reducedConstraintMatrix stockJ stockETilde`. -/
theorem stockCTilde_eq_reducedConstraintMatrix :
    stockCTilde = reducedConstraintMatrix stockJ stockETilde :=
  eq_reducedConstraintMatrix_of_mul_transpose_eq stockETilde_isKernelBasisMatrix
    stockCTilde_mul_transpose

/-- `stockCTilde` differs from the original reduced constraint matrix `stockC`. -/
theorem stockCTilde_ne_stockC : stockCTilde ≠ stockC := fun h ↦ by
  have h00 := congrFun (congrFun h 0) 0
  have hC00 : stockC 0 0 = -1 := rfl
  rw [stockCTilde_eq_matrix, hC00] at h00
  simp at h00
  norm_num at h00

/-- Direct rank computation `rank stockCTilde = 6`. -/
theorem stockCTilde_rank : stockCTilde.rank = 6 := by
  rw [stockCTilde_eq_reducedConstraintMatrix, stockETilde_def,
    rank_reducedConstraintMatrix_mul stockE_isKernelBasisMatrix stockM_isUnit stockJ,
    reducedConstraintMatrix_stock, stockC_rank]

/-- Rank invariance `rank stockCTilde = rank stockC`. -/
theorem stockCTilde_rank_eq_stockC_rank : stockCTilde.rank = stockC.rank := by
  rw [stockCTilde_rank, stockC_rank]

/-- Unchanged effective dimensionless count `d_eff = 2` in the transformed basis `Ẽ`. -/
theorem stock_tilde_effectiveDimlessCount : effectiveDimlessCount stockJ stockETilde = 2 := by
  rw [stockETilde_def, effectiveDimlessCount_mul stockE_isKernelBasisMatrix stockM_isUnit stockJ,
    stock_effectiveDimlessCount]

/-- Evaluation invariance `C̃ (Mᵀ v) = C v` for the stock-market constraint matrices. -/
theorem stockCTilde_mulVec_transpose (v : Fin 8 → ℝ) :
    stockCTilde *ᵥ (stockMᵀ *ᵥ v) = stockC *ᵥ v := by
  rw [stockCTilde_def, Matrix.mulVec_mulVec, Matrix.mul_assoc, ← Matrix.transpose_mul,
    stockM_mul_inv, Matrix.transpose_one, Matrix.mul_one]

/-- Admissible variation equivalence `C v = 0 ↔ C̃ (Mᵀ v) = 0`. -/
theorem stockCTilde_mulVec_eq_zero_iff (v : Fin 8 → ℝ) :
    stockC *ᵥ v = 0 ↔ stockCTilde *ᵥ (stockMᵀ *ᵥ v) = 0 := by
  rw [stockCTilde_mulVec_transpose]

/-- Linear isomorphism `ker stockC ≃ₗ[ℝ] ker stockCTilde` induced by `v ↦ Mᵀ *ᵥ v`. -/
def stock_tilde_ker_equiv :
    LinearMap.ker stockC.mulVecLin ≃ₗ[ℝ] LinearMap.ker stockCTilde.mulVecLin where
  toFun v := ⟨stockMᵀ *ᵥ v.1, by
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, stockCTilde_mulVec_transpose]
    simpa only [LinearMap.mem_ker, Matrix.mulVecLin_apply] using v.2⟩
  invFun w := ⟨stockMInvᵀ *ᵥ w.1, by
    have hw : stockCTilde *ᵥ w.1 = 0 := by
      simpa only [LinearMap.mem_ker, Matrix.mulVecLin_apply] using w.2
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec]
    exact hw⟩
  left_inv v := by
    ext j
    change (stockMInvᵀ *ᵥ (stockMᵀ *ᵥ v.1)) j = v.1 j
    rw [Matrix.mulVec_mulVec, ← Matrix.transpose_mul, stockM_mul_inv,
      Matrix.transpose_one, Matrix.one_mulVec]
  right_inv w := by
    ext j
    change (stockMᵀ *ᵥ (stockMInvᵀ *ᵥ w.1)) j = w.1 j
    rw [Matrix.mulVec_mulVec, ← Matrix.transpose_mul, stockMInv_mul,
      Matrix.transpose_one, Matrix.one_mulVec]
  map_add' _ _ := by ext; simp [Matrix.mulVec_add]
  map_smul' _ _ := by ext; simp [Matrix.mulVec_smul]

@[simp]
theorem stock_tilde_ker_equiv_apply (v : LinearMap.ker stockC.mulVecLin) :
    (stock_tilde_ker_equiv v : Fin 8 → ℝ) = stockMᵀ *ᵥ (v : Fin 8 → ℝ) := by
  delta stock_tilde_ker_equiv
  rfl

@[simp]
theorem stock_tilde_ker_equiv_symm_apply (w : LinearMap.ker stockCTilde.mulVecLin) :
    (stock_tilde_ker_equiv.symm w : Fin 8 → ℝ) = stockMInvᵀ *ᵥ (w : Fin 8 → ℝ) := by
  delta stock_tilde_ker_equiv
  rfl

/-! ### Unconditional non-degenerate firm-state witness -/

/-- Non-degenerate Appendix B.2 witness on the constrained firm vector
`x₀ = ![100, 5, 50, 2, 20, 2, 1/20, 1/10, 1/50, 2/5]` verifying nontriviality of `M`, `Ẽ`, `C̃`,
invariance of `rank C̃ = 6` and `d_eff = 2`, and the explicit Eq. (85) transformations at `x₀`. -/
theorem stock_basisTransformation_witness :
    let x₀ : Fin 10 → ℝ := ![100, 5, 50, 2, 20, 2, 1 / 20, 1 / 10, 1 / 50, 2 / 5]
    IsPosVec x₀ ∧ stockPhi x₀ = 0 ∧
    stockM ≠ 1 ∧ IsUnit stockM ∧ stockETilde ≠ stockE ∧ stockCTilde ≠ stockC ∧
    stockCTilde.rank = 6 ∧ effectiveDimlessCount stockJ stockETilde = 2 ∧
    piVec stockE x₀ = ![5 / 2, 5 / 2, 5 / 4, 1, 2, 2 / 5, 2, 2 / 5] ∧
    piVec stockETilde x₀ = ![5 / 8, 2 / 5, 5 / 4, 1 / 4, 5, 5 / 2, 5 / 2, 2 / 5] ∧
    (piVec stockETilde x₀ 0 = piVec stockE x₀ 0 * piVec stockE x₀ 6 ^ (-2 : ℝ) ∧
     piVec stockETilde x₀ 1 = piVec stockE x₀ 0 ^ (-2 : ℝ) * piVec stockE x₀ 1 ∧
     piVec stockETilde x₀ 2 = piVec stockE x₀ 2 ∧
     piVec stockETilde x₀ 3 = piVec stockE x₀ 3 * piVec stockE x₀ 6 ^ (-2 : ℝ) ∧
     piVec stockETilde x₀ 4 = piVec stockE x₀ 4 / piVec stockE x₀ 5 ∧
     piVec stockETilde x₀ 5 =
       piVec stockE x₀ 1 ^ (2 : ℝ) * piVec stockE x₀ 3 ^ (-2 : ℝ) * piVec stockE x₀ 5 ∧
     piVec stockETilde x₀ 6 = piVec stockE x₀ 2 * piVec stockE x₀ 6 ∧
     piVec stockETilde x₀ 7 = piVec stockE x₀ 3 ^ (3 : ℝ) * piVec stockE x₀ 7) := by
  intro x₀
  have hx₀ : IsPosVec x₀ := fun j ↦ by fin_cases j <;> norm_num [x₀]
  have hphi₀ : stockPhi x₀ = 0 :=
    (stockPhi_eq_zero_iff hx₀).2 (by refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num [x₀])
  have hpi₀ : piVec stockE x₀ = ![5 / 2, 5 / 2, 5 / 4, 1, 2, 2 / 5, 2, 2 / 5] := by
    ext k
    fin_cases k
    · exact (piVec_stockE_0 hx₀).trans (by norm_num [x₀])
    · exact (piVec_stockE_1 hx₀).trans (by norm_num [x₀])
    · exact (piVec_stockE_2 hx₀).trans (by norm_num [x₀])
    · exact (piVec_stockE_3 x₀).trans (by norm_num [x₀])
    · exact (piVec_stockE_4 x₀).trans (by norm_num [x₀])
    · exact (piVec_stockE_5 x₀).trans (by norm_num [x₀])
    · exact (piVec_stockE_6 x₀).trans (by norm_num [x₀])
    · exact (piVec_stockE_7 x₀).trans (by norm_num [x₀])
  have hrpow2 (a : ℝ) : a ^ (2 : ℝ) = a ^ (2 : ℕ) := by norm_cast
  have hrpow3 (a : ℝ) : a ^ (3 : ℝ) = a ^ (3 : ℕ) := by norm_cast
  have hrpowm2 (a : ℝ) : a ^ (-2 : ℝ) = a ^ (-2 : ℤ) := by norm_cast
  have hpitilde₀ :
      piVec stockETilde x₀ = ![5 / 8, 2 / 5, 5 / 4, 1 / 4, 5, 5 / 2, 5 / 2, 2 / 5] := by
    ext k
    fin_cases k
    · exact (piVec_stockETilde_0 hx₀).trans (by rw [hpi₀]; simp only [hrpowm2]; norm_num)
    · exact (piVec_stockETilde_1 hx₀).trans (by rw [hpi₀]; simp only [hrpowm2]; norm_num)
    · exact (piVec_stockETilde_2 hx₀).trans (by rw [hpi₀]; norm_num)
    · exact (piVec_stockETilde_3 hx₀).trans (by rw [hpi₀]; simp only [hrpowm2]; norm_num)
    · exact (piVec_stockETilde_4 hx₀).trans (by rw [hpi₀]; norm_num)
    · exact (piVec_stockETilde_5 hx₀).trans (by rw [hpi₀]; simp only [hrpow2, hrpowm2]; norm_num)
    · exact (piVec_stockETilde_6 hx₀).trans (by rw [hpi₀]; norm_num)
    · exact (piVec_stockETilde_7 hx₀).trans (by rw [hpi₀]; simp only [hrpow3]; norm_num)
  exact ⟨hx₀, hphi₀, stockM_ne_one, stockM_isUnit, stockETilde_ne_stockE, stockCTilde_ne_stockC,
    stockCTilde_rank, stock_tilde_effectiveDimlessCount, hpi₀, hpitilde₀,
    piVec_stockETilde_0 hx₀, piVec_stockETilde_1 hx₀, piVec_stockETilde_2 hx₀,
    piVec_stockETilde_3 hx₀, piVec_stockETilde_4 hx₀, piVec_stockETilde_5 hx₀,
    piVec_stockETilde_6 hx₀, piVec_stockETilde_7 hx₀⟩

end Papers.arxiv_2603_21527
