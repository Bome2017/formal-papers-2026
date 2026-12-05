module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ohad Sheelo, Tal Golan, Ari Pakman,
   "Gaussian BROJA Partial Information Decomposition in Closed Form", arXiv:2610.13464 (v1),
   https://arxiv.org/abs/2610.13464. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.HadamardProduct
public import PaperLib.Analysis.Matrix.Loewner.Basic
public import PaperLib.LinearAlgebra.Matrix.Woodbury
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.LinearAlgebra.Matrix.IsDiag
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import TauCeti.Analysis.Matrix.Sqrt
public import TauCeti.Analysis.Matrix.PosSemidef.Determinant
public import TauCeti.Analysis.Matrix.SchurComplement
public import TauCeti.Probability.Distributions.Gaussian.Conditional.Basic

import Mathlib.Analysis.MeanInequalities
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import TauCeti.Analysis.Matrix.HermitianSignature.Basic

/-!
# Gaussian and Matrix Analysis Tools for BROJA PID

This module develops the real matrix analysis and Gaussian conditional-covariance identities
underlying the closed-form solution to the Gaussian BROJA partial information decomposition,
building directly on `Mathlib`, `TauCeti`, and `PaperLib` matrix APIs
(`Matrix.PosDef.inv_le_inv`, `Matrix.PosSemidef.det_le_prod_diag`,
`Matrix.woodbury_inv_eq_sub_of_isUnit`, `Matrix.PosDef.fromBlocks₁₁`/`fromBlocks₂₂`, and
`Matrix.gaussianCondCov`).

## Main declarations

* Loewner order and congruence invariance:
  `strictLoewner`, `strictLoewner_def`, `strictLoewner.le`, `strictLoewner.posDef_of_zero`,
  `posSemidef_sub_of_le`, `strictLoewner.trans_le`, `le.trans_strictLoewner`,
  `strictLoewner.trans`, `congruence_posSemidef_iff`, `congruence_posDef_iff`,
  `congruence_le_iff`, `congruence_strictLoewner_iff`.
* Matrix square roots, inverse square roots, and diagonal matrices:
  `invSqrt`, `invSqrt_def`, `invSqrt_isHermitian`, `invSqrt_transpose`,
  `invSqrt_posDef`, `isUnit_invSqrt`, `invSqrt_mul_invSqrt`, `invSqrt_mul_self_mul_invSqrt`,
  `sqrt_mul_inv_mul_sqrt`, `invSqrt_inv`, `diagonal_posSemidef_iff`, `diagonal_posDef_iff`,
  `inv_diagonal_eq`, `sqrt_diagonal_eq`, `invSqrt_diagonal_eq`.
* Strict Loewner inversion reversal, determinant monotonicity, and Hadamard equality case:
  `inv_strictLoewner_inv_of_posDef`, `det_le_det_of_posSemidef_of_le`,
  `log_det_le_log_det_of_posDef_of_le`, `det_eq_prod_diag_iff`.
* Generalized eigenvalues and simultaneous diagonalization by congruence:
  `whitenedTarget`, `whitenedTarget_def`, `isHermitian_whitenedTarget`, `posDef_whitenedTarget`,
  `genEigenvalues`, `genEigenvalues_def`, `genEigenbasisMatrix`, `genEigenbasisMatrix_def`,
  `simDiagTransform`, `simDiagTransform_def`, `genEigenvalues_pos`, `isUnit_simDiagTransform`,
  `simDiagTransform_mul_left`, `simDiagTransform_mul_right`, `genEigenvalues_mulVec`,
  `mem_range_genEigenvalues_of_mulVec`, `sum_comp_genEigenvalues_symm`,
  `det_inv_simDiagTransform_sq`.
* Gaussian conditional covariances and posterior precision:
  `gaussianCondCov_le_submatrix`, `posDef_schurComplement₁₁`, `channelMatrix_mul_cov`,
  `cov_eq_schurComplement₁₁_add`, `inv_gaussianCondCov_fromBlocks_eq_posteriorPrecision`.

## Source correspondence

Formalizes Section 3.1 (`subsec:broja-gaussian-setup`, Assumption 1 `ass:gaussian-marginals`,
Equations (21)–(24)), Section 3.2 (`subsec:gaussian-matrix-tools`, generalized eigenvalues,
simultaneous diagonalization, congruence lemma, Loewner inversion reversal, Hadamard's determinant
inequality and equality case, Equations (25)–(38)), and Appendix A (`sec:supp-identities`,
Woodbury identity `eq:woodbury`, posterior-precision identity, and Schur complement criteria
`eq:schur-criterion`–`eq:schur-criterion-R`, Equations (83)–(88)) of Ohad Sheelo, Tal Golan,
and Ari Pakman, "Gaussian BROJA Partial Information Decomposition in Closed Form"
(`arXiv:2610.13464v1`).
-/

public section

noncomputable section

open Matrix
open scoped MatrixOrder

namespace Papers.arxiv_2610_13464

/-! ### Loewner Order and Congruence Invariance -/

section LoewnerOrder

/-- The strict Loewner order `A ≺ B` on real square matrices, defined as positive definiteness
of `B - A`. -/
def strictLoewner {ι : Type*} (A B : Matrix ι ι ℝ) : Prop :=
  (B - A).PosDef

/-- Unfolding lemma for `strictLoewner`. -/
theorem strictLoewner_def {ι : Type*} (A B : Matrix ι ι ℝ) :
    strictLoewner A B ↔ (B - A).PosDef :=
  Iff.rfl

/-- Strict Loewner order implies non-strict Loewner order. -/
theorem strictLoewner.le {ι : Type*} {A B : Matrix ι ι ℝ}
    (h : strictLoewner A B) : A ≤ B :=
  h.posSemidef

/-- Strict Loewner comparison against zero is positive definiteness. -/
theorem strictLoewner.posDef_of_zero {ι : Type*} {A : Matrix ι ι ℝ} :
    strictLoewner 0 A ↔ A.PosDef := by
  rw [strictLoewner_def, sub_zero]

/-- Non-strict Loewner order `A ≤ B` means `B - A` is positive semidefinite. -/
theorem posSemidef_sub_of_le {ι : Type*} {A B : Matrix ι ι ℝ} (h : A ≤ B) :
    (B - A).PosSemidef :=
  h

/-- Transitivity of strict and non-strict Loewner order (`A ≺ B ≤ C → A ≺ C`). -/
theorem strictLoewner.trans_le {ι : Type*} {A B C : Matrix ι ι ℝ}
    (hAB : strictLoewner A B) (hBC : B ≤ C) : strictLoewner A C := by
  rw [strictLoewner_def, ← sub_add_sub_cancel C B A]
  exact hAB.posSemidef_add (posSemidef_sub_of_le hBC)

/-- Transitivity of non-strict and strict Loewner order (`A ≤ B ≺ C → A ≺ C`). -/
theorem le.trans_strictLoewner {ι : Type*} {A B C : Matrix ι ι ℝ}
    (hAB : A ≤ B) (hBC : strictLoewner B C) : strictLoewner A C := by
  rw [strictLoewner_def, ← sub_add_sub_cancel C B A]
  exact hBC.add_posSemidef (posSemidef_sub_of_le hAB)

/-- Transitivity of the strict Loewner order (`A ≺ B ≺ C → A ≺ C`). -/
theorem strictLoewner.trans {ι : Type*} {A B C : Matrix ι ι ℝ}
    (hAB : strictLoewner A B) (hBC : strictLoewner B C) : strictLoewner A C :=
  hAB.trans_le hBC.le

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Congruence by an invertible real matrix preserves and reflects positive semidefiniteness. -/
theorem congruence_posSemidef_iff {T A : Matrix ι ι ℝ} (hT : IsUnit T) :
    (T * A * Tᵀ).PosSemidef ↔ A.PosSemidef := by
  rw [← Matrix.conjTranspose_eq_transpose_of_trivial, ← Matrix.star_eq_conjTranspose]
  exact hT.posSemidef_star_right_conjugate_iff

/-- Congruence by an invertible real matrix preserves and reflects positive definiteness. -/
theorem congruence_posDef_iff {T A : Matrix ι ι ℝ} (hT : IsUnit T) :
    (T * A * Tᵀ).PosDef ↔ A.PosDef := by
  rw [← Matrix.conjTranspose_eq_transpose_of_trivial, ← Matrix.star_eq_conjTranspose]
  exact hT.posDef_star_right_conjugate_iff

/-- Congruence by an invertible real matrix preserves and reflects the non-strict Loewner order. -/
theorem congruence_le_iff {T A B : Matrix ι ι ℝ} (hT : IsUnit T) :
    T * A * Tᵀ ≤ T * B * Tᵀ ↔ A ≤ B := by
  rw [Matrix.le_iff, Matrix.le_iff, ← Matrix.sub_mul, ← Matrix.mul_sub]
  exact congruence_posSemidef_iff hT

/-- Congruence by an invertible real matrix preserves and reflects the strict Loewner order. -/
theorem congruence_strictLoewner_iff {T A B : Matrix ι ι ℝ} (hT : IsUnit T) :
    strictLoewner (T * A * Tᵀ) (T * B * Tᵀ) ↔ strictLoewner A B := by
  rw [strictLoewner_def, strictLoewner_def, ← Matrix.sub_mul, ← Matrix.mul_sub]
  exact congruence_posDef_iff hT

end LoewnerOrder

/-! ### Matrix Square Root, Inverse Square Root, and Diagonal Matrices -/

section SqrtAndDiagonal

private theorem nonsing_inv_mul_of_isUnit {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℝ} (hM : IsUnit M) : M⁻¹ * M = 1 :=
  Matrix.nonsing_inv_mul M ((Matrix.isUnit_iff_isUnit_det M).mp hM)

private theorem mul_nonsing_inv_of_isUnit {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℝ} (hM : IsUnit M) : M * M⁻¹ = 1 :=
  Matrix.mul_nonsing_inv M ((Matrix.isUnit_iff_isUnit_det M).mp hM)

private theorem sqrt_posDef {ι : Type*} [Fintype ι]
    [NonUnitalContinuousFunctionalCalculus ℝ (Matrix ι ι ℝ) IsSelfAdjoint]
    {A : Matrix ι ι ℝ} (hA : A.PosDef) :
    (CFC.sqrt A).PosDef := by
  classical
  exact (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg A)).posDef_iff_isUnit.mpr
    (hA.isStrictlyPositive.isUnit_cfcSqrt A)

/-- A real diagonal matrix is positive semidefinite iff all diagonal entries are nonnegative. -/
theorem diagonal_posSemidef_iff {ι : Type*} [DecidableEq ι] {d : ι → ℝ} :
    (Matrix.diagonal d).PosSemidef ↔ ∀ i, 0 ≤ d i :=
  Matrix.posSemidef_diagonal_iff

/-- A real diagonal matrix is positive definite iff all diagonal entries are positive. -/
theorem diagonal_posDef_iff {ι : Type*} [DecidableEq ι] {d : ι → ℝ} :
    (Matrix.diagonal d).PosDef ↔ ∀ i, 0 < d i :=
  Matrix.posDef_diagonal_iff

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The inverse square root `(CFC.sqrt A)⁻¹` of a real square matrix. -/
def invSqrt (A : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  (CFC.sqrt A)⁻¹

/-- Unfolding lemma for `invSqrt`. -/
theorem invSqrt_def (A : Matrix ι ι ℝ) :
    invSqrt A = (CFC.sqrt A)⁻¹ := by
  rfl

/-- The inverse square root of any real matrix is Hermitian. -/
theorem invSqrt_isHermitian (A : Matrix ι ι ℝ) :
    (invSqrt A).IsHermitian :=
  (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg A)).inv.isHermitian

/-- The inverse square root of any real matrix is symmetric. -/
theorem invSqrt_transpose (A : Matrix ι ι ℝ) :
    (invSqrt A)ᵀ = invSqrt A := by
  rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
  exact (invSqrt_isHermitian A).eq

/-- The inverse square root of a positive-definite real matrix is positive definite. -/
theorem invSqrt_posDef {A : Matrix ι ι ℝ} (hA : A.PosDef) :
    (invSqrt A).PosDef :=
  (sqrt_posDef hA).inv

/-- The inverse square root of a positive-definite real matrix is invertible. -/
theorem isUnit_invSqrt {A : Matrix ι ι ℝ} (hA : A.PosDef) :
    IsUnit (invSqrt A) :=
  (invSqrt_posDef hA).isUnit

/-- Squaring `invSqrt A` recovers `A⁻¹` for positive-definite `A`. -/
theorem invSqrt_mul_invSqrt {A : Matrix ι ι ℝ} (hA : A.PosDef) :
    invSqrt A * invSqrt A = A⁻¹ := by
  rw [invSqrt_def, ← Matrix.mul_inv_rev, CFC.sqrt_mul_sqrt_self A hA.posSemidef.nonneg]

/-- Conjugating `A` by `invSqrt A` yields the identity matrix for positive-definite `A`. -/
theorem invSqrt_mul_self_mul_invSqrt {A : Matrix ι ι ℝ} (hA : A.PosDef) :
    invSqrt A * A * invSqrt A = 1 := by
  have hunit : IsUnit (CFC.sqrt A) := (sqrt_posDef hA).isUnit
  calc
    invSqrt A * A * invSqrt A
        = (CFC.sqrt A)⁻¹ * (CFC.sqrt A * CFC.sqrt A) * (CFC.sqrt A)⁻¹ := by
          rw [invSqrt_def, CFC.sqrt_mul_sqrt_self A hA.posSemidef.nonneg]
    _ = ((CFC.sqrt A)⁻¹ * CFC.sqrt A) * (CFC.sqrt A * (CFC.sqrt A)⁻¹) := by
          simp only [Matrix.mul_assoc]
    _ = 1 := by
          rw [nonsing_inv_mul_of_isUnit hunit, mul_nonsing_inv_of_isUnit hunit, Matrix.mul_one]

/-- Conjugating `A⁻¹` by `CFC.sqrt A` yields the identity matrix for positive-definite `A`. -/
theorem sqrt_mul_inv_mul_sqrt {A : Matrix ι ι ℝ} (hA : A.PosDef) :
    CFC.sqrt A * A⁻¹ * CFC.sqrt A = 1 := by
  have hunit : IsUnit (CFC.sqrt A) := (sqrt_posDef hA).isUnit
  calc
    CFC.sqrt A * A⁻¹ * CFC.sqrt A
        = CFC.sqrt A * (invSqrt A * invSqrt A) * CFC.sqrt A := by
          rw [invSqrt_mul_invSqrt hA]
    _ = (CFC.sqrt A * (CFC.sqrt A)⁻¹) * ((CFC.sqrt A)⁻¹ * CFC.sqrt A) := by
          rw [invSqrt_def]
          simp only [Matrix.mul_assoc]
    _ = 1 := by
          rw [mul_nonsing_inv_of_isUnit hunit, nonsing_inv_mul_of_isUnit hunit, Matrix.mul_one]

/-- The inverse of `invSqrt A` is `CFC.sqrt A` for positive-definite `A`. -/
theorem invSqrt_inv {A : Matrix ι ι ℝ} (hA : A.PosDef) :
    (invSqrt A)⁻¹ = CFC.sqrt A := by
  rw [invSqrt_def]
  exact Matrix.nonsing_inv_nonsing_inv (CFC.sqrt A)
    ((Matrix.isUnit_iff_isUnit_det _).mp (sqrt_posDef hA).isUnit)

/-- Entrywise formula for the inverse of an invertible real diagonal matrix. -/
theorem inv_diagonal_eq {d : ι → ℝ} (hd : ∀ i, d i ≠ 0) :
    (Matrix.diagonal d)⁻¹ = Matrix.diagonal (fun i ↦ (d i)⁻¹) := by
  refine Matrix.inv_eq_right_inv ?_
  rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1
  ext i
  exact mul_inv_cancel₀ (hd i)

/-- Entrywise formula for the square root of a positive-semidefinite real diagonal matrix. -/
theorem sqrt_diagonal_eq {d : ι → ℝ} (hd : ∀ i, 0 ≤ d i) :
    CFC.sqrt (Matrix.diagonal d) = Matrix.diagonal (fun i ↦ Real.sqrt (d i)) := by
  refine (CFC.sqrt_eq_iff (Matrix.diagonal d) (Matrix.diagonal (fun i ↦ Real.sqrt (d i)))
    (diagonal_posSemidef_iff.mpr hd).nonneg
    (diagonal_posSemidef_iff.mpr fun i ↦ Real.sqrt_nonneg (d i)).nonneg).mpr ?_
  rw [Matrix.diagonal_mul_diagonal]
  congr 1
  ext i
  exact Real.mul_self_sqrt (hd i)

/-- Entrywise formula for the inverse square root of a positive-definite real diagonal matrix. -/
theorem invSqrt_diagonal_eq {d : ι → ℝ} (hd : ∀ i, 0 < d i) :
    invSqrt (Matrix.diagonal d) = Matrix.diagonal (fun i ↦ (Real.sqrt (d i))⁻¹) := by
  rw [invSqrt_def, sqrt_diagonal_eq fun i ↦ (hd i).le]
  exact inv_diagonal_eq fun i ↦ (Real.sqrt_pos.mpr (hd i)).ne'

end SqrtAndDiagonal

/-! ### Loewner Inversion Reversal and Determinant Monotonicity -/

section LoewnerInversion

private theorem diagonal_sub_diagonal {ι : Type*} [DecidableEq ι] (f g : ι → ℝ) :
    Matrix.diagonal f - Matrix.diagonal g = Matrix.diagonal (fun i ↦ f i - g i) := by
  ext i j
  simp only [Matrix.sub_apply, Matrix.diagonal_apply]
  split_ifs <;> ring

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private theorem isUnit_eigenvectorUnitary {M : Matrix ι ι ℝ} (hM : M.IsHermitian) :
    IsUnit (hM.eigenvectorUnitary : Matrix ι ι ℝ) :=
  Unitary.isUnit_coe

private theorem spectral_eq_mul_diagonal_mul_transpose {M : Matrix ι ι ℝ} (hM : M.IsHermitian) :
    M = (hM.eigenvectorUnitary : Matrix ι ι ℝ) * Matrix.diagonal hM.eigenvalues *
      (hM.eigenvectorUnitary : Matrix ι ι ℝ)ᵀ := by
  conv_lhs => rw [hM.spectral_theorem]
  rw [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
    Matrix.conjTranspose_eq_transpose_of_trivial]
  rfl

private theorem spectral_inv_eq_mul_diagonal_mul_transpose {M : Matrix ι ι ℝ}
    (hM : M.PosDef) :
    M⁻¹ = (hM.isHermitian.eigenvectorUnitary : Matrix ι ι ℝ) *
      Matrix.diagonal (fun i ↦ (hM.isHermitian.eigenvalues i)⁻¹) *
      (hM.isHermitian.eigenvectorUnitary : Matrix ι ι ℝ)ᵀ := by
  set U := (hM.isHermitian.eigenvectorUnitary : Matrix ι ι ℝ)
  set c := hM.isHermitian.eigenvalues
  have hU_mul : U * Uᵀ = 1 := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial, ← Matrix.star_eq_conjTranspose]
    exact Unitary.coe_mul_star_self hM.isHermitian.eigenvectorUnitary
  have hmul_U : Uᵀ * U = 1 := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial, ← Matrix.star_eq_conjTranspose]
    exact Unitary.coe_star_mul_self hM.isHermitian.eigenvectorUnitary
  refine Matrix.inv_eq_right_inv ?_
  conv_lhs => rw [spectral_eq_mul_diagonal_mul_transpose hM.isHermitian]
  calc
    (U * Matrix.diagonal c * Uᵀ) * (U * Matrix.diagonal (fun i ↦ (c i)⁻¹) * Uᵀ)
        = U * (Matrix.diagonal c * ((Uᵀ * U) * (Matrix.diagonal (fun i ↦ (c i)⁻¹) * Uᵀ))) := by
          simp only [Matrix.mul_assoc]
    _ = U * (Matrix.diagonal c * Matrix.diagonal (fun i ↦ (c i)⁻¹)) * Uᵀ := by
          rw [hmul_U, Matrix.one_mul]
          simp only [Matrix.mul_assoc]
    _ = U * 1 * Uᵀ := by
          rw [Matrix.diagonal_mul_diagonal]
          have hdiag : Matrix.diagonal (fun i ↦ c i * (c i)⁻¹) = (1 : Matrix ι ι ℝ) := by
            rw [← Matrix.diagonal_one]
            congr 1
            ext i
            exact mul_inv_cancel₀ (hM.eigenvalues_pos i).ne'
          rw [hdiag]
    _ = 1 := by rw [Matrix.mul_one, hU_mul]

/-- Inversion reverses the strict Loewner order on positive-definite real matrices. -/
theorem inv_strictLoewner_inv_of_posDef {A B : Matrix ι ι ℝ}
    (hA : A.PosDef) (hAB : strictLoewner A B) : strictLoewner B⁻¹ A⁻¹ := by
  have hB : B.PosDef := by
    rw [← add_sub_cancel A B]
    exact hA.add hAB
  set T := invSqrt B
  have hT : IsUnit T := isUnit_invSqrt hB
  have hTT : Tᵀ = T := invSqrt_transpose B
  set C := T * A * Tᵀ
  have hC : C.PosDef := (congruence_posDef_iff hT).mpr hA
  have hC_lt : strictLoewner C 1 := by
    have h1 : (1 : Matrix ι ι ℝ) = T * B * Tᵀ := by
      rw [hTT]
      exact (invSqrt_mul_self_mul_invSqrt hB).symm
    rw [h1]
    exact (congruence_strictLoewner_iff hT).mpr hAB
  set U := (hC.isHermitian.eigenvectorUnitary : Matrix ι ι ℝ)
  have hU : IsUnit U := isUnit_eigenvectorUnitary hC.isHermitian
  have hU_mul : U * Uᵀ = 1 := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial, ← Matrix.star_eq_conjTranspose]
    exact Unitary.coe_mul_star_self hC.isHermitian.eigenvectorUnitary
  have hc_lt : ∀ i, hC.isHermitian.eigenvalues i < 1 := by
    have hdiag_lt : strictLoewner (Matrix.diagonal hC.isHermitian.eigenvalues)
        (Matrix.diagonal (fun _ : ι ↦ (1 : ℝ))) := by
      rw [← congruence_strictLoewner_iff hU, Matrix.diagonal_one, Matrix.mul_one, hU_mul,
        ← spectral_eq_mul_diagonal_mul_transpose hC.isHermitian]
      exact hC_lt
    rw [strictLoewner_def, diagonal_sub_diagonal, diagonal_posDef_iff] at hdiag_lt
    intro i
    linarith [hdiag_lt i]
  have hone_lt_Cinv : strictLoewner 1 C⁻¹ := by
    rw [spectral_inv_eq_mul_diagonal_mul_transpose hC]
    nth_rewrite 1 [← hU_mul, ← Matrix.mul_one U]
    rw [congruence_strictLoewner_iff hU, ← Matrix.diagonal_one, strictLoewner_def,
      diagonal_sub_diagonal, diagonal_posDef_iff]
    intro i
    have hinv : 1 < (hC.isHermitian.eigenvalues i)⁻¹ :=
      (one_lt_inv₀ (hC.eigenvalues_pos i)).mpr (hc_lt i)
    linarith
  have hCinv_eq : C⁻¹ = CFC.sqrt B * A⁻¹ * CFC.sqrt B := by
    have hC_def : C = invSqrt B * A * invSqrt B := by simp only [C, T, hTT]
    calc
      C⁻¹ = (invSqrt B * A * invSqrt B)⁻¹ := by rw [hC_def]
      _ = (invSqrt B)⁻¹ * A⁻¹ * (invSqrt B)⁻¹ := by
            rw [Matrix.mul_assoc, Matrix.mul_inv_rev, Matrix.mul_inv_rev, Matrix.mul_assoc]
      _ = CFC.sqrt B * A⁻¹ * CFC.sqrt B := by rw [invSqrt_inv hB]
  have hgoal : strictLoewner (T * 1 * Tᵀ) (T * C⁻¹ * Tᵀ) :=
    (congruence_strictLoewner_iff hT).mpr hone_lt_Cinv
  have hleft : T * 1 * Tᵀ = B⁻¹ := by
    rw [Matrix.mul_one, hTT]
    exact invSqrt_mul_invSqrt hB
  have hright : T * C⁻¹ * Tᵀ = A⁻¹ := by
    have hunit_s : IsUnit (CFC.sqrt B) := (sqrt_posDef hB).isUnit
    calc
      T * C⁻¹ * Tᵀ
          = (CFC.sqrt B)⁻¹ * (CFC.sqrt B * (A⁻¹ * (CFC.sqrt B * (CFC.sqrt B)⁻¹))) := by
            rw [hCinv_eq, hTT]
            simp only [T, invSqrt_def, Matrix.mul_assoc]
      _ = A⁻¹ := by
            rw [mul_nonsing_inv_of_isUnit hunit_s, Matrix.mul_one, ← Matrix.mul_assoc,
              nonsing_inv_mul_of_isUnit hunit_s, Matrix.one_mul]
  rwa [hleft, hright] at hgoal

/-- Determinant is monotone with respect to the Loewner order on positive-semidefinite
matrices. -/
theorem det_le_det_of_posSemidef_of_le {A B : Matrix ι ι ℝ}
    (hA : A.PosSemidef) (hAB : A ≤ B) : A.det ≤ B.det :=
  hA.det_le_det hAB

/-- Log-determinant is monotone with respect to the Loewner order on positive-definite
matrices. -/
theorem log_det_le_log_det_of_posDef_of_le {A B : Matrix ι ι ℝ}
    (hA : A.PosDef) (hAB : A ≤ B) : Real.log A.det ≤ Real.log B.det :=
  Real.log_le_log hA.det_pos (det_le_det_of_posSemidef_of_le hA.posSemidef hAB)

end LoewnerInversion

/-! ### Hadamard Equality Characterization -/

section HadamardInequality

/-- **Equality case of Hadamard's determinant inequality**: for a positive-definite real matrix,
the determinant equals the product of the diagonal entries iff the matrix is diagonal. -/
theorem det_eq_prod_diag_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    {C : Matrix ι ι ℝ} (hC : C.PosDef) :
    C.det = ∏ i, C i i ↔ C.IsDiag := by
  constructor
  · intro hdet
    rcases isEmpty_or_nonempty ι with hEmpty | hNonempty
    · intro i j _
      exact isEmptyElim i
    obtain ⟨r, hr_pos, hr_sq⟩ : ∃ r : ι → ℝ, (∀ i, 0 < r i) ∧ (∀ i, r i * r i = C i i) :=
      ⟨fun i ↦ Real.sqrt (C i i), fun i ↦ Real.sqrt_pos.mpr hC.diag_pos,
        fun i ↦ Real.mul_self_sqrt hC.diag_pos.le⟩
    obtain ⟨D, hD⟩ : ∃ D : Matrix ι ι ℝ, D = Matrix.diagonal (fun i ↦ (r i)⁻¹) := ⟨_, rfl⟩
    obtain ⟨Dinv, hDinv⟩ : ∃ Dinv : Matrix ι ι ℝ, Dinv = Matrix.diagonal r := ⟨_, rfl⟩
    obtain ⟨N, hN⟩ : ∃ N : Matrix ι ι ℝ, N = D * C * D := ⟨_, rfl⟩
    have hD_unit : IsUnit D := by
      rw [hD, Matrix.isUnit_iff_isUnit_det, Matrix.det_diagonal, isUnit_iff_ne_zero]
      exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ inv_ne_zero (hr_pos i).ne'
    have hDT : Dᵀ = D := by rw [hD, Matrix.diagonal_transpose]
    have hN_posDef : N.PosDef := by
      have hN' : (D * C * Dᵀ).PosDef := (congruence_posDef_iff hD_unit).mpr hC
      rwa [hDT, ← hN] at hN'
    have hN_diag : ∀ i, N i i = 1 := by
      intro i
      rw [hN, hD, Matrix.mul_diagonal, Matrix.diagonal_mul]
      rw [← hr_sq i]
      field_simp [(hr_pos i).ne']
    have hN_trace : N.trace = (Fintype.card ι : ℝ) := by
      simp [Matrix.trace, hN_diag]
    have hN_det : N.det = 1 := by
      rw [hN, hD, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, hdet]
      rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
      refine Finset.prod_eq_one fun i _ ↦ ?_
      rw [← hr_sq i]
      field_simp [(hr_pos i).ne']
    set μ := hN_posDef.isHermitian.eigenvalues
    have hn_pos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
    let w : ι → ℝ := fun _ ↦ (Fintype.card ι : ℝ)⁻¹
    have hw_pos : ∀ i ∈ Finset.univ, 0 < w i := fun _ _ ↦ inv_pos.mpr hn_pos
    have hw_sum : ∑ i ∈ Finset.univ, w i = 1 := by
      simp [w, hn_pos.ne']
    have hμ_nonneg : ∀ i ∈ Finset.univ, 0 ≤ μ i := fun i _ ↦ (hN_posDef.eigenvalues_pos i).le
    have harith : ∑ i ∈ Finset.univ, w i * μ i = 1 := by
      rw [← Finset.mul_sum]
      have hsum_μ : ∑ i, μ i = (Fintype.card ι : ℝ) := by
        simpa [μ] using hN_posDef.isHermitian.trace_eq_sum_eigenvalues.symm.trans hN_trace
      rw [hsum_μ]
      exact inv_mul_cancel₀ hn_pos.ne'
    have hgeom : ∏ i ∈ Finset.univ, μ i ^ w i = 1 := by
      rw [Real.finsetProd_rpow Finset.univ μ hμ_nonneg (Fintype.card ι : ℝ)⁻¹]
      have hprod : ∏ i, μ i = 1 := by
        simpa [μ] using hN_posDef.isHermitian.det_eq_prod_eigenvalues.symm.trans hN_det
      rw [hprod, Real.one_rpow]
    have hμ_eq_one : ∀ j, μ j = 1 := by
      have hiff := (Real.geom_mean_eq_arith_mean_weighted_iff_of_pos' Finset.univ w μ hw_pos
        hw_sum hμ_nonneg).mp (hgeom.trans harith.symm)
      intro j
      exact (hiff j (Finset.mem_univ j)).trans harith
    have hN_eq_one : N = 1 := by
      have hspec := spectral_eq_mul_diagonal_mul_transpose hN_posDef.isHermitian
      have hdiag_one : Matrix.diagonal μ = (1 : Matrix ι ι ℝ) := by
        rw [← Matrix.diagonal_one]
        congr 1
        ext i
        exact hμ_eq_one i
      have hU_mul : (hN_posDef.isHermitian.eigenvectorUnitary : Matrix ι ι ℝ) *
          (hN_posDef.isHermitian.eigenvectorUnitary : Matrix ι ι ℝ)ᵀ = 1 := by
        rw [← Matrix.conjTranspose_eq_transpose_of_trivial, ← Matrix.star_eq_conjTranspose]
        exact Unitary.coe_mul_star_self hN_posDef.isHermitian.eigenvectorUnitary
      rw [hdiag_one, Matrix.mul_one, hU_mul] at hspec
      exact hspec
    have hDinv_D : Dinv * D = 1 := by
      rw [hDinv, hD, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
      congr 1
      ext i
      exact mul_inv_cancel₀ (hr_pos i).ne'
    have hD_Dinv : D * Dinv = 1 := by
      rw [hD, hDinv, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
      congr 1
      ext i
      exact inv_mul_cancel₀ (hr_pos i).ne'
    have hC_eq : C = Matrix.diagonal (fun i ↦ C i i) := by
      calc
        C = (Dinv * D) * C * (D * Dinv) := by rw [hDinv_D, hD_Dinv, Matrix.one_mul, Matrix.mul_one]
        _ = Dinv * (D * C * D) * Dinv := by simp only [Matrix.mul_assoc]
        _ = Dinv * N * Dinv := by rw [← hN]
        _ = Dinv * Dinv := by rw [hN_eq_one, Matrix.mul_one]
        _ = Matrix.diagonal (fun i ↦ C i i) := by
          rw [hDinv, Matrix.diagonal_mul_diagonal]
          congr 1
          ext i
          exact hr_sq i
    rw [hC_eq]
    exact Matrix.isDiag_diagonal _
  · intro hdiag
    conv_lhs => rw [← hdiag.diagonal_diag]
    exact Matrix.det_diagonal

end HadamardInequality

/-! ### Generalized Eigenvalues and Simultaneous Diagonalization -/

section GeneralizedEigenvalues

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private theorem isUnit_transpose_of_isUnit {M : Matrix ι ι ℝ} (hM : IsUnit M) : IsUnit Mᵀ := by
  rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_transpose, ← Matrix.isUnit_iff_isUnit_det]
  exact hM

/-- The whitened target matrix `Γ_X^{-1/2} Γ_Y Γ_X^{-1/2}`. -/
def whitenedTarget (Γ_X Γ_Y : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  invSqrt Γ_X * Γ_Y * invSqrt Γ_X

/-- Unfolding lemma for `whitenedTarget`. -/
theorem whitenedTarget_def (Γ_X Γ_Y : Matrix ι ι ℝ) :
    whitenedTarget Γ_X Γ_Y = invSqrt Γ_X * Γ_Y * invSqrt Γ_X := by
  rfl

/-- The whitened target matrix `Γ_X^{-1/2} Γ_Y Γ_X^{-1/2}` is Hermitian whenever `Γ_Y` is
Hermitian. -/
theorem isHermitian_whitenedTarget (Γ_X Γ_Y : Matrix ι ι ℝ) (hY : Γ_Y.IsHermitian) :
    (whitenedTarget Γ_X Γ_Y).IsHermitian := by
  rw [whitenedTarget_def]
  nth_rewrite 2 [← invSqrt_transpose Γ_X]
  rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
  exact Matrix.isHermitian_mul_mul_conjTranspose (invSqrt Γ_X) hY

/-- The whitened target matrix `Γ_X^{-1/2} Γ_Y Γ_X^{-1/2}` is positive definite whenever both
`Γ_X` and `Γ_Y` are positive definite. -/
theorem posDef_whitenedTarget {Γ_X Γ_Y : Matrix ι ι ℝ}
    (hX : Γ_X.PosDef) (hY : Γ_Y.PosDef) :
    (whitenedTarget Γ_X Γ_Y).PosDef := by
  rw [whitenedTarget_def]
  nth_rewrite 2 [← invSqrt_transpose Γ_X]
  exact (congruence_posDef_iff (isUnit_invSqrt hX)).mpr hY

/-- The generalized eigenvalues of `(Γ_Y, Γ_X)`, defined as the eigenvalues of the whitened
matrix `Γ_X^{-1/2} Γ_Y Γ_X^{-1/2}`. -/
def genEigenvalues (Γ_X Γ_Y : Matrix ι ι ℝ) (hY : Γ_Y.IsHermitian) : ι → ℝ :=
  (isHermitian_whitenedTarget Γ_X Γ_Y hY).eigenvalues

/-- Unfolding lemma for `genEigenvalues`. -/
theorem genEigenvalues_def (Γ_X Γ_Y : Matrix ι ι ℝ) (hY : Γ_Y.IsHermitian) :
    genEigenvalues Γ_X Γ_Y hY = (isHermitian_whitenedTarget Γ_X Γ_Y hY).eigenvalues := by
  rfl

/-- The orthogonal matrix `U` of eigenvectors of `Γ_X^{-1/2} Γ_Y Γ_X^{-1/2}`. -/
def genEigenbasisMatrix (Γ_X Γ_Y : Matrix ι ι ℝ) (hY : Γ_Y.IsHermitian) : Matrix ι ι ℝ :=
  ((isHermitian_whitenedTarget Γ_X Γ_Y hY).eigenvectorUnitary : Matrix ι ι ℝ)

/-- Unfolding lemma for `genEigenbasisMatrix`. -/
theorem genEigenbasisMatrix_def (Γ_X Γ_Y : Matrix ι ι ℝ) (hY : Γ_Y.IsHermitian) :
    genEigenbasisMatrix Γ_X Γ_Y hY =
      ((isHermitian_whitenedTarget Γ_X Γ_Y hY).eigenvectorUnitary : Matrix ι ι ℝ) := by
  rfl

private theorem genEigenbasisMatrix_transpose_mul_self
    (Γ_X Γ_Y : Matrix ι ι ℝ) (hY : Γ_Y.IsHermitian) :
    (genEigenbasisMatrix Γ_X Γ_Y hY)ᵀ * genEigenbasisMatrix Γ_X Γ_Y hY = 1 := by
  rw [genEigenbasisMatrix_def, ← Matrix.conjTranspose_eq_transpose_of_trivial,
    ← Matrix.star_eq_conjTranspose]
  exact Unitary.coe_star_mul_self (isHermitian_whitenedTarget Γ_X Γ_Y hY).eigenvectorUnitary

private theorem genEigenbasisMatrix_diag (Γ_X Γ_Y : Matrix ι ι ℝ) (hY : Γ_Y.IsHermitian) :
    (genEigenbasisMatrix Γ_X Γ_Y hY)ᵀ * whitenedTarget Γ_X Γ_Y *
      genEigenbasisMatrix Γ_X Γ_Y hY =
      Matrix.diagonal (genEigenvalues Γ_X Γ_Y hY) := by
  have hconj := (isHermitian_whitenedTarget Γ_X Γ_Y hY).conjStarAlgAut_star_eigenvectorUnitary
  rw [Unitary.conjStarAlgAut_star_apply, Matrix.star_eq_conjTranspose,
    Matrix.conjTranspose_eq_transpose_of_trivial] at hconj
  exact hconj

/-- The simultaneous congruence diagonalizer `T := Uᵀ Γ_X^{-1/2}`. -/
def simDiagTransform (Γ_X Γ_Y : Matrix ι ι ℝ) (hY : Γ_Y.IsHermitian) : Matrix ι ι ℝ :=
  (genEigenbasisMatrix Γ_X Γ_Y hY)ᵀ * invSqrt Γ_X

/-- Unfolding lemma for `simDiagTransform`. -/
theorem simDiagTransform_def (Γ_X Γ_Y : Matrix ι ι ℝ) (hY : Γ_Y.IsHermitian) :
    simDiagTransform Γ_X Γ_Y hY = (genEigenbasisMatrix Γ_X Γ_Y hY)ᵀ * invSqrt Γ_X := by
  rfl

/-- All generalized eigenvalues of positive-definite matrices `(Γ_Y, Γ_X)` are strictly
positive. -/
theorem genEigenvalues_pos {Γ_X Γ_Y : Matrix ι ι ℝ}
    (hX : Γ_X.PosDef) (hY : Γ_Y.PosDef) (i : ι) :
    0 < genEigenvalues Γ_X Γ_Y hY.isHermitian i :=
  (posDef_whitenedTarget hX hY).eigenvalues_pos i

/-- The simultaneous diagonalization matrix `T = Uᵀ Γ_X^{-1/2}` is invertible when `Γ_X` is
positive definite. -/
theorem isUnit_simDiagTransform {Γ_X Γ_Y : Matrix ι ι ℝ}
    (hX : Γ_X.PosDef) (hY : Γ_Y.IsHermitian) :
    IsUnit (simDiagTransform Γ_X Γ_Y hY) := by
  rw [simDiagTransform_def]
  have hU : IsUnit (genEigenbasisMatrix Γ_X Γ_Y hY)ᵀ := by
    rw [genEigenbasisMatrix_def]
    exact isUnit_transpose_of_isUnit Unitary.isUnit_coe
  exact hU.mul (isUnit_invSqrt hX)

/-- The simultaneous diagonalizer `T` transforms `Γ_X` to the identity matrix (`T Γ_X Tᵀ = I`). -/
theorem simDiagTransform_mul_left {Γ_X Γ_Y : Matrix ι ι ℝ}
    (hX : Γ_X.PosDef) (hY : Γ_Y.IsHermitian) :
    simDiagTransform Γ_X Γ_Y hY * Γ_X * (simDiagTransform Γ_X Γ_Y hY)ᵀ = 1 := by
  set U := genEigenbasisMatrix Γ_X Γ_Y hY
  calc
    simDiagTransform Γ_X Γ_Y hY * Γ_X * (simDiagTransform Γ_X Γ_Y hY)ᵀ
        = (Uᵀ * invSqrt Γ_X) * Γ_X * (Uᵀ * invSqrt Γ_X)ᵀ := by
          rw [simDiagTransform_def]
    _ = Uᵀ * (invSqrt Γ_X * Γ_X * invSqrt Γ_X) * U := by
          rw [Matrix.transpose_mul, Matrix.transpose_transpose, invSqrt_transpose Γ_X]
          simp only [Matrix.mul_assoc]
    _ = Uᵀ * 1 * U := by rw [invSqrt_mul_self_mul_invSqrt hX]
    _ = 1 := by
          rw [Matrix.mul_one]
          exact genEigenbasisMatrix_transpose_mul_self Γ_X Γ_Y hY

/-- The simultaneous diagonalizer `T` transforms `Γ_Y` to `diag (genEigenvalues Γ_X Γ_Y)`
(`T Γ_Y Tᵀ = Λ`). -/
theorem simDiagTransform_mul_right (Γ_X Γ_Y : Matrix ι ι ℝ) (hY : Γ_Y.IsHermitian) :
    simDiagTransform Γ_X Γ_Y hY * Γ_Y * (simDiagTransform Γ_X Γ_Y hY)ᵀ =
      Matrix.diagonal (genEigenvalues Γ_X Γ_Y hY) := by
  set U := genEigenbasisMatrix Γ_X Γ_Y hY
  calc
    simDiagTransform Γ_X Γ_Y hY * Γ_Y * (simDiagTransform Γ_X Γ_Y hY)ᵀ
        = (Uᵀ * invSqrt Γ_X) * Γ_Y * (Uᵀ * invSqrt Γ_X)ᵀ := by
          rw [simDiagTransform_def]
    _ = Uᵀ * whitenedTarget Γ_X Γ_Y * U := by
          rw [Matrix.transpose_mul, Matrix.transpose_transpose, invSqrt_transpose Γ_X,
            whitenedTarget_def]
          simp only [Matrix.mul_assoc]
    _ = Matrix.diagonal (genEigenvalues Γ_X Γ_Y hY) :=
          genEigenbasisMatrix_diag Γ_X Γ_Y hY

/-- Every generalized eigenvalue `λᵢ` has a nonzero generalized eigenvector `v` satisfying
`Γ_Y *ᵥ v = λᵢ • (Γ_X *ᵥ v)`. -/
theorem genEigenvalues_mulVec {Γ_X Γ_Y : Matrix ι ι ℝ}
    (hX : Γ_X.PosDef) (hY : Γ_Y.IsHermitian) (i : ι) :
    ∃ v : ι → ℝ, v ≠ 0 ∧ Γ_Y *ᵥ v = genEigenvalues Γ_X Γ_Y hY i • (Γ_X *ᵥ v) := by
  set T := simDiagTransform Γ_X Γ_Y hY
  have hT : IsUnit T := isUnit_simDiagTransform hX hY
  have hTT : IsUnit Tᵀ := isUnit_transpose_of_isUnit hT
  refine ⟨Tᵀ *ᵥ Pi.single i (1 : ℝ), ?_, ?_⟩
  · intro hv
    have hzero : Pi.single i (1 : ℝ) = 0 :=
      Matrix.mulVec_injective_of_isUnit hTT (hv.trans (Matrix.mulVec_zero Tᵀ).symm)
    have h1 : (Pi.single i (1 : ℝ) : ι → ℝ) i = 0 := by rw [hzero, Pi.zero_apply]
    simp at h1
  · apply Matrix.mulVec_injective_of_isUnit hT
    have hdiag_single :
        Matrix.diagonal (genEigenvalues Γ_X Γ_Y hY) *ᵥ Pi.single i (1 : ℝ) =
          genEigenvalues Γ_X Γ_Y hY i • Pi.single i (1 : ℝ) := by
      ext j
      simp [Pi.single_apply, smul_eq_mul]
    have hleft : T *ᵥ (Γ_Y *ᵥ (Tᵀ *ᵥ Pi.single i (1 : ℝ))) =
        genEigenvalues Γ_X Γ_Y hY i • Pi.single i (1 : ℝ) := by
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, simDiagTransform_mul_right Γ_X Γ_Y hY,
        hdiag_single]
    have hright : T *ᵥ (genEigenvalues Γ_X Γ_Y hY i • (Γ_X *ᵥ (Tᵀ *ᵥ Pi.single i (1 : ℝ)))) =
        genEigenvalues Γ_X Γ_Y hY i • Pi.single i (1 : ℝ) := by
      rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
        simDiagTransform_mul_left hX hY, Matrix.one_mulVec]
    exact hleft.trans hright.symm

/-- Every generalized eigenvalue scalar `μ` with a nonzero vector `v` satisfying
`Γ_Y *ᵥ v = μ • (Γ_X *ᵥ v)` lies in `Set.range (genEigenvalues Γ_X Γ_Y)`. -/
theorem mem_range_genEigenvalues_of_mulVec {Γ_X Γ_Y : Matrix ι ι ℝ}
    (hX : Γ_X.PosDef) (hY : Γ_Y.IsHermitian) {μ : ℝ} {v : ι → ℝ}
    (hv : v ≠ 0) (heig : Γ_Y *ᵥ v = μ • (Γ_X *ᵥ v)) :
    μ ∈ Set.range (genEigenvalues Γ_X Γ_Y hY) := by
  set W := whitenedTarget Γ_X Γ_Y
  have hW : W.IsHermitian := isHermitian_whitenedTarget Γ_X Γ_Y hY
  rw [genEigenvalues_def, ← hW.spectrum_real_eq_range_eigenvalues, spectrum.mem_iff]
  set w := CFC.sqrt Γ_X *ᵥ v
  have hw : w ≠ 0 := by
    intro h0
    exact hv (Matrix.mulVec_injective_of_isUnit (sqrt_posDef hX).isUnit
      (h0.trans (Matrix.mulVec_zero _).symm))
  have hWw : W *ᵥ w = μ • w := by
    have hinv_s : invSqrt Γ_X * CFC.sqrt Γ_X = 1 :=
      nonsing_inv_mul_of_isUnit (sqrt_posDef hX).isUnit
    have hinv_X : invSqrt Γ_X * Γ_X = CFC.sqrt Γ_X := by
      calc
        invSqrt Γ_X * Γ_X
            = invSqrt Γ_X * (CFC.sqrt Γ_X * CFC.sqrt Γ_X) := by
              rw [CFC.sqrt_mul_sqrt_self Γ_X hX.posSemidef.nonneg]
        _ = (invSqrt Γ_X * CFC.sqrt Γ_X) * CFC.sqrt Γ_X := (Matrix.mul_assoc _ _ _).symm
        _ = CFC.sqrt Γ_X := by rw [hinv_s, Matrix.one_mul]
    calc
      W *ᵥ w = (invSqrt Γ_X * Γ_Y * invSqrt Γ_X) *ᵥ (CFC.sqrt Γ_X *ᵥ v) := rfl
      _ = invSqrt Γ_X *ᵥ (Γ_Y *ᵥ ((invSqrt Γ_X * CFC.sqrt Γ_X) *ᵥ v)) := by
            simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
      _ = invSqrt Γ_X *ᵥ (Γ_Y *ᵥ v) := by rw [hinv_s, Matrix.one_mulVec]
      _ = invSqrt Γ_X *ᵥ (μ • (Γ_X *ᵥ v)) := by rw [heig]
      _ = μ • ((invSqrt Γ_X * Γ_X) *ᵥ v) := by rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec]
      _ = μ • w := by rw [hinv_X]
  intro hunit
  have hsub : (algebraMap ℝ (Matrix ι ι ℝ) μ - W) *ᵥ w = 0 := by
    ext i
    simp [Matrix.sub_mulVec, Matrix.algebraMap_eq_diagonal, Matrix.mulVec_diagonal, hWw]
  exact hw (Matrix.mulVec_injective_of_isUnit hunit (hsub.trans (Matrix.mulVec_zero _).symm))

/-- Symmetry of generalized eigenvalues under swapping `Γ_X` and `Γ_Y`: the multiset of
generalized eigenvalues of `(Γ_X, Γ_Y)` is the multiset of reciprocals of the generalized
eigenvalues of `(Γ_Y, Γ_X)`. -/
theorem sum_comp_genEigenvalues_symm {Γ_X Γ_Y : Matrix ι ι ℝ}
    (hX : Γ_X.PosDef) (hY : Γ_Y.PosDef) (f : ℝ → ℝ) :
    ∑ i, f (genEigenvalues Γ_Y Γ_X hX.isHermitian i) =
      ∑ i, f ((genEigenvalues Γ_X Γ_Y hY.isHermitian i)⁻¹) := by
  have hW_XY : (whitenedTarget Γ_X Γ_Y).PosDef := posDef_whitenedTarget hX hY
  have hW_YX : (whitenedTarget Γ_Y Γ_X).PosDef := posDef_whitenedTarget hY hX
  let P : Matrix ι ι ℝ := invSqrt Γ_X * CFC.sqrt Γ_Y
  let Pinv : Matrix ι ι ℝ := invSqrt Γ_Y * CFC.sqrt Γ_X
  have huY : IsUnit (CFC.sqrt Γ_Y) := (sqrt_posDef hY).isUnit
  have huX : IsUnit (CFC.sqrt Γ_X) := (sqrt_posDef hX).isUnit
  have hY_right : CFC.sqrt Γ_Y * invSqrt Γ_Y = 1 := mul_nonsing_inv_of_isUnit huY
  have hX_right : CFC.sqrt Γ_X * invSqrt Γ_X = 1 := mul_nonsing_inv_of_isUnit huX
  have hP_mul : P * Pinv = 1 := by
    calc
      P * Pinv = invSqrt Γ_X * (CFC.sqrt Γ_Y * invSqrt Γ_Y) * CFC.sqrt Γ_X := by
        simp only [P, Pinv, Matrix.mul_assoc]
      _ = invSqrt Γ_X * CFC.sqrt Γ_X := by rw [hY_right, Matrix.mul_one]
      _ = 1 := nonsing_inv_mul_of_isUnit huX
  have hsim : (whitenedTarget Γ_Y Γ_X)⁻¹ = Pinv * whitenedTarget Γ_X Γ_Y * P := by
    have hW_YX_inv : (whitenedTarget Γ_Y Γ_X)⁻¹ = CFC.sqrt Γ_Y * Γ_X⁻¹ * CFC.sqrt Γ_Y := by
      rw [whitenedTarget_def, Matrix.mul_assoc, Matrix.mul_inv_rev, Matrix.mul_inv_rev,
        invSqrt_inv hY]
    have hY_left : invSqrt Γ_Y * Γ_Y = CFC.sqrt Γ_Y := by
      calc
        invSqrt Γ_Y * Γ_Y = invSqrt Γ_Y * (CFC.sqrt Γ_Y * CFC.sqrt Γ_Y) := by
          rw [CFC.sqrt_mul_sqrt_self Γ_Y hY.posSemidef.nonneg]
        _ = (invSqrt Γ_Y * CFC.sqrt Γ_Y) * CFC.sqrt Γ_Y := (Matrix.mul_assoc _ _ _).symm
        _ = CFC.sqrt Γ_Y := by
          rw [invSqrt_def, nonsing_inv_mul_of_isUnit huY, Matrix.one_mul]
    rw [hW_YX_inv]
    calc
      CFC.sqrt Γ_Y * Γ_X⁻¹ * CFC.sqrt Γ_Y
          = invSqrt Γ_Y * Γ_Y * (invSqrt Γ_X * invSqrt Γ_X) * CFC.sqrt Γ_Y := by
            rw [hY_left, invSqrt_mul_invSqrt hX]
      _ = invSqrt Γ_Y * (CFC.sqrt Γ_X * invSqrt Γ_X) * Γ_Y *
            (invSqrt Γ_X * invSqrt Γ_X) * CFC.sqrt Γ_Y := by
            rw [hX_right, Matrix.mul_one]
      _ = Pinv * whitenedTarget Γ_X Γ_Y * P := by
            simp only [P, Pinv, whitenedTarget_def, Matrix.mul_assoc]
  have hchar : (whitenedTarget Γ_Y Γ_X)⁻¹.charpoly = (whitenedTarget Γ_X Γ_Y).charpoly := by
    rw [hsim, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, hP_mul, Matrix.one_mul]
  set U := (hW_YX.isHermitian.eigenvectorUnitary : Matrix ι ι ℝ)
  have hU_mul : Uᵀ * U = 1 := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial, ← Matrix.star_eq_conjTranspose]
    exact Unitary.coe_star_mul_self hW_YX.isHermitian.eigenvectorUnitary
  have hchar_inv : (whitenedTarget Γ_Y Γ_X)⁻¹.charpoly =
      ∏ i, (Polynomial.X - Polynomial.C ((hW_YX.isHermitian.eigenvalues i)⁻¹)) := by
    rw [spectral_inv_eq_mul_diagonal_mul_transpose hW_YX, Matrix.charpoly_mul_comm,
      ← Matrix.mul_assoc, hU_mul, Matrix.one_mul, Matrix.charpoly_diagonal]
  have hroots : Multiset.map (fun i ↦ (hW_YX.isHermitian.eigenvalues i)⁻¹) Finset.univ.val =
      Multiset.map hW_XY.isHermitian.eigenvalues Finset.univ.val := by
    have hr1 : (whitenedTarget Γ_Y Γ_X)⁻¹.charpoly.roots =
        Multiset.map (fun i ↦ (hW_YX.isHermitian.eigenvalues i)⁻¹) Finset.univ.val := by
      rw [hchar_inv, Polynomial.roots_prod]
      · simp
      · simp [Finset.prod_ne_zero_iff, Polynomial.X_sub_C_ne_zero]
    have hr2 : (whitenedTarget Γ_X Γ_Y).charpoly.roots =
        Multiset.map hW_XY.isHermitian.eigenvalues Finset.univ.val := by
      simpa [Function.comp_def] using hW_XY.isHermitian.roots_charpoly_eq_eigenvalues
    rw [← hr1, ← hr2, hchar]
  have hsum := congrArg (fun m : Multiset ℝ ↦ (Multiset.map (fun x ↦ f x⁻¹) m).sum) hroots
  simp only [Multiset.map_map, Function.comp_def, inv_inv] at hsum
  rw [Subsingleton.elim hW_YX.isHermitian (isHermitian_whitenedTarget Γ_Y Γ_X hX.isHermitian),
    Subsingleton.elim hW_XY.isHermitian (isHermitian_whitenedTarget Γ_X Γ_Y hY.isHermitian)]
    at hsum
  rw [← Finset.sum_eq_multiset_sum, ← Finset.sum_eq_multiset_sum] at hsum
  rw [← genEigenvalues_def Γ_Y Γ_X hX.isHermitian, ← genEigenvalues_def Γ_X Γ_Y hY.isHermitian]
    at hsum
  exact hsum

/-- The squared determinant of `(simDiagTransform Γ_X Γ_Y)⁻¹` equals `Γ_X.det`. -/
theorem det_inv_simDiagTransform_sq {Γ_X Γ_Y : Matrix ι ι ℝ}
    (hX : Γ_X.PosDef) (hY : Γ_Y.IsHermitian) :
    ((simDiagTransform Γ_X Γ_Y hY)⁻¹).det ^ 2 = Γ_X.det := by
  set T := simDiagTransform Γ_X Γ_Y hY
  have hT : IsUnit T := isUnit_simDiagTransform hX hY
  have hleft : T.det * Γ_X.det * T.det = 1 := by
    have hmul := congrArg Matrix.det (simDiagTransform_mul_left hX hY)
    simpa [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] using hmul
  have hinv_det : (T⁻¹).det * T.det = 1 := by
    rw [← Matrix.det_mul, nonsing_inv_mul_of_isUnit hT, Matrix.det_one]
  calc
    ((T⁻¹).det) ^ 2 = ((T⁻¹).det) ^ 2 * 1 := (mul_one _).symm
    _ = ((T⁻¹).det) ^ 2 * (T.det * Γ_X.det * T.det) := by rw [← hleft]
    _ = ((T⁻¹).det * T.det) ^ 2 * Γ_X.det := by ring
    _ = Γ_X.det := by rw [hinv_det, one_pow, one_mul]

end GeneralizedEigenvalues

/-! ### Conditional Covariances, Woodbury Identity, and Posterior Precision -/

section SchurAndWoodbury

/-- Conditioning reduces covariance in the Loewner order:
`S.gaussianCondCov ≤ S.submatrix Sum.inl Sum.inl` whenever `S.submatrix Sum.inr Sum.inr` is positive
definite. -/
theorem gaussianCondCov_le_submatrix {ιM ιA : Type*} [Finite ιM] [Fintype ιA] [DecidableEq ιA]
    {S : Matrix (ιM ⊕ ιA) (ιM ⊕ ιA) ℝ} (hS : S.IsHermitian)
    (hA : (S.submatrix Sum.inr Sum.inr).PosDef) :
    S.gaussianCondCov ≤ S.submatrix Sum.inl Sum.inl := by
  rw [Matrix.gaussianCondCov_of_posDef hA, Matrix.le_iff, sub_sub_cancel]
  have h21 : S.submatrix Sum.inr Sum.inl = (S.submatrix Sum.inl Sum.inr)ᴴ := by
    ext i j
    exact (hS.apply (Sum.inr i) (Sum.inl j)).symm
  rw [h21]
  exact hA.inv.posSemidef.mul_mul_conjTranspose_same (S.submatrix Sum.inl Sum.inr)

/-- The residual covariance `R_A := Sigma_A - Sigma_MAᵀ Sigma_M⁻¹ Sigma_MA` of a positive-definite
`2 × 2` block matrix is positive definite. -/
theorem posDef_schurComplement₁₁ {ιM ιA : Type*}
    [Fintype ιM] [DecidableEq ιM] [Finite ιA]
    {Sigma_M : Matrix ιM ιM ℝ} {Sigma_MA : Matrix ιM ιA ℝ} {Sigma_A : Matrix ιA ιA ℝ}
    (hSigma : (Matrix.fromBlocks Sigma_M Sigma_MA Sigma_MAᵀ Sigma_A).PosDef) :
    (Sigma_A - Sigma_MAᵀ * Sigma_M⁻¹ * Sigma_MA).PosDef := by
  have hswap : (Matrix.fromBlocks Sigma_A Sigma_MAᵀ (Sigma_MAᵀ)ᵀ Sigma_M).PosDef := by
    have hsub := hSigma.submatrix (Equiv.sumComm ιA ιM).injective
    have heq : (Matrix.fromBlocks Sigma_M Sigma_MA Sigma_MAᵀ Sigma_A).submatrix
        (Equiv.sumComm ιA ιM) (Equiv.sumComm ιA ιM) =
        Matrix.fromBlocks Sigma_A Sigma_MAᵀ (Sigma_MAᵀ)ᵀ Sigma_M := by
      ext (i | i) (j | j) <;> rfl
    rwa [heq] at hsub
  have hM : Sigma_M.PosDef := hSigma.submatrix Sum.inl_injective
  have hcond := hswap.gaussianCondCov
  have hsub₂₂ :
      ((Matrix.fromBlocks Sigma_A Sigma_MAᵀ (Sigma_MAᵀ)ᵀ Sigma_M).submatrix Sum.inr
        Sum.inr).PosDef := hM
  rw [Matrix.gaussianCondCov_of_posDef hsub₂₂] at hcond
  have h11 :
      (Matrix.fromBlocks Sigma_A Sigma_MAᵀ (Sigma_MAᵀ)ᵀ Sigma_M).submatrix Sum.inl Sum.inl =
        Sigma_A := rfl
  have h12 :
      (Matrix.fromBlocks Sigma_A Sigma_MAᵀ (Sigma_MAᵀ)ᵀ Sigma_M).submatrix Sum.inl Sum.inr =
        Sigma_MAᵀ := rfl
  have h21 :
      (Matrix.fromBlocks Sigma_A Sigma_MAᵀ (Sigma_MAᵀ)ᵀ Sigma_M).submatrix Sum.inr Sum.inl =
        Sigma_MA := by ext i j; rfl
  have h22 :
      (Matrix.fromBlocks Sigma_A Sigma_MAᵀ (Sigma_MAᵀ)ᵀ Sigma_M).submatrix Sum.inr Sum.inr =
        Sigma_M := rfl
  rwa [h11, h12, h21, h22] at hcond

/-- The Gaussian-channel regression matrix `H_A := Sigma_MAᵀ Sigma_M⁻¹` satisfies
`H_A Sigma_M = Sigma_MAᵀ`. -/
theorem channelMatrix_mul_cov {ιM ιA : Type*} [Fintype ιM] [DecidableEq ιM]
    {Sigma_M : Matrix ιM ιM ℝ} (Sigma_MA : Matrix ιM ιA ℝ) (hM : Sigma_M.PosDef) :
    (Sigma_MAᵀ * Sigma_M⁻¹) * Sigma_M = Sigma_MAᵀ := by
  rw [Matrix.mul_assoc, nonsing_inv_mul_of_isUnit hM.isUnit, Matrix.mul_one]

/-- The marginal covariance `Sigma_A` decomposes as `R_A + H_A Sigma_M H_Aᵀ`. -/
theorem cov_eq_schurComplement₁₁_add {ιM ιA : Type*} [Fintype ιM] [DecidableEq ιM]
    {Sigma_M : Matrix ιM ιM ℝ} (Sigma_MA : Matrix ιM ιA ℝ) (Sigma_A : Matrix ιA ιA ℝ)
    (hM : Sigma_M.PosDef) :
    Sigma_A = (Sigma_A - Sigma_MAᵀ * Sigma_M⁻¹ * Sigma_MA) +
      (Sigma_MAᵀ * Sigma_M⁻¹) * Sigma_M * (Sigma_MAᵀ * Sigma_M⁻¹)ᵀ := by
  have hMinvT : (Sigma_M⁻¹)ᵀ = Sigma_M⁻¹ := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact hM.inv.isHermitian.eq
  have hquad :
      (Sigma_MAᵀ * Sigma_M⁻¹) * Sigma_M * (Sigma_MAᵀ * Sigma_M⁻¹)ᵀ =
        Sigma_MAᵀ * Sigma_M⁻¹ * Sigma_MA := by
    rw [Matrix.transpose_mul, Matrix.transpose_transpose, hMinvT, ← Matrix.mul_assoc,
      channelMatrix_mul_cov Sigma_MA hM]
  rw [hquad, sub_add_cancel]

/-- **Posterior-precision identity** (via Woodbury `Matrix.woodbury_inv_eq_sub_of_isUnit`):
for a positive-definite `2 × 2` block covariance matrix,
`(fromBlocks Sigma_M Sigma_MA Sigma_MAᵀ Sigma_A).gaussianCondCov⁻¹ = Sigma_M⁻¹ + H_Aᵀ R_A⁻¹ H_A`
where `H_A = Sigma_MAᵀ Sigma_M⁻¹` and `R_A = Sigma_A - Sigma_MAᵀ Sigma_M⁻¹ Sigma_MA`. -/
theorem inv_gaussianCondCov_fromBlocks_eq_posteriorPrecision {ιM ιA : Type*}
    [Fintype ιM] [DecidableEq ιM] [Fintype ιA] [DecidableEq ιA]
    {Sigma_M : Matrix ιM ιM ℝ} {Sigma_MA : Matrix ιM ιA ℝ} {Sigma_A : Matrix ιA ιA ℝ}
    (hSigma : (Matrix.fromBlocks Sigma_M Sigma_MA Sigma_MAᵀ Sigma_A).PosDef) :
    let H_A := Sigma_MAᵀ * Sigma_M⁻¹
    let R_A := Sigma_A - Sigma_MAᵀ * Sigma_M⁻¹ * Sigma_MA
    (Matrix.fromBlocks Sigma_M Sigma_MA Sigma_MAᵀ Sigma_A).gaussianCondCov⁻¹ =
      Sigma_M⁻¹ + H_Aᵀ * R_A⁻¹ * H_A := by
  intro H_A R_A
  have hM : Sigma_M.PosDef := hSigma.submatrix Sum.inl_injective
  have hA : Sigma_A.PosDef := hSigma.submatrix Sum.inr_injective
  have hR : R_A.PosDef := posDef_schurComplement₁₁ hSigma
  have hS : (Matrix.fromBlocks Sigma_M Sigma_MA Sigma_MAᵀ Sigma_A).gaussianCondCov.PosDef :=
    hSigma.gaussianCondCov
  have hS_eq : (Matrix.fromBlocks Sigma_M Sigma_MA Sigma_MAᵀ Sigma_A).gaussianCondCov =
      Sigma_M - Sigma_MA * Sigma_A⁻¹ * Sigma_MAᵀ := by
    have h22 : ((Matrix.fromBlocks Sigma_M Sigma_MA Sigma_MAᵀ Sigma_A).submatrix
        Sum.inr Sum.inr).PosDef := hA
    rw [Matrix.gaussianCondCov_of_posDef h22]
    rfl
  have hAinv_inv : (Sigma_A⁻¹)⁻¹ = Sigma_A :=
    Matrix.nonsing_inv_nonsing_inv Sigma_A ((Matrix.isUnit_iff_isUnit_det _).mp hA.isUnit)
  have hMinvT : (Sigma_M⁻¹)ᵀ = Sigma_M⁻¹ := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact hM.inv.isHermitian.eq
  have hinner_eq : (Sigma_A⁻¹)⁻¹ + Sigma_MAᵀ * Sigma_M⁻¹ * (-Sigma_MA) = R_A := by
    rw [hAinv_inv, Matrix.mul_neg, ← sub_eq_add_neg]
  have hschur_eq : Sigma_M + (-Sigma_MA) * Sigma_A⁻¹ * Sigma_MAᵀ =
      (Matrix.fromBlocks Sigma_M Sigma_MA Sigma_MAᵀ Sigma_A).gaussianCondCov := by
    rw [hS_eq, Matrix.neg_mul, Matrix.neg_mul, ← sub_eq_add_neg]
  have hwood := Matrix.woodbury_inv_eq_sub_of_isUnit hM.isUnit hA.inv.isUnit
    (hschur_eq.symm ▸ hS.isUnit)
  rw [hschur_eq, hinner_eq] at hwood
  rw [hwood, Matrix.mul_neg, Matrix.neg_mul, Matrix.neg_mul, Matrix.neg_mul, sub_neg_eq_add]
  have hHT : H_Aᵀ = Sigma_M⁻¹ * Sigma_MA := by
    simp only [H_A, Matrix.transpose_mul, Matrix.transpose_transpose, hMinvT]
  rw [hHT]
  simp only [H_A, Matrix.mul_assoc]

end SchurAndWoodbury

end Papers.arxiv_2610_13464
