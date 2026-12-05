module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: James M. Hyman, "Sylvester's Theorem and
   Reduced Linear Systems: From Three-Factor Products to Small Dynamical Models",
   arXiv:2608.00367 (v1), https://arxiv.org/abs/2608.00367v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.TransientGrowth.Basic
public import PaperLib.NumericalAnalysis.LinearAlgebra.Conditioning
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.SingularValues
public import Mathlib.Analysis.Normed.Algebra.Spectrum
public import Papers.arxiv_2608_00367.ThreeFactors

import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Papers.arxiv_2608_00367.AlgebraicSystems
import TauCeti.Analysis.InnerProductSpace.SingularValues

/-!
# Singular Values, Operator Norms, and Conditioning of Three-Factor Products

This module formalizes Section 6, the error-amplification bounds from Section 13.4, and
Exercise 14.14 of `arXiv:2608.00367v1` for a three-factor matrix product `A = T * S * W` and its
reduced `n × n` operators `B = (W * T) * S` and `C = S * (W * T)`:

* The Gram expansion `Aᴴ * A = Wᴴ * Sᴴ * (Tᴴ * T) * S * W` (`eq:AstarA`).
* Exact singular-value invariance when `T` has orthonormal columns (`Tᴴ * T = 1`) and `W = Tᴴ`
  (`prop:orthonormal-singular-values`), together with the necessity of both hypotheses via explicit
  `2 × 1` counterexamples (Remark 6.3).
* The one-parameter family with fixed reduced operators `B = C = 1` and fixed eigenvalues `{1, 0}`
  whose Euclidean 2-norm `√(1 + κ²)` grows without bound (`ex:unbounded-norm`).
* The spectral-radius lower bound on `‖A‖₂` (§6.2, building on `threeFactor_spectralRadius_eq` from
  `AlgebraicSystems`), together with the lifting and extraction error-amplification inequalities
  (§13.4).
* Exact Gram characteristic polynomials, closed-form singular values, determinant–product
  identities, numerical enclosures, strict pairwise distinctness, and condition-number comparison
  for the worked `3 × 3` example (`tab:singular-values`).
* The determinant–singular-value product identity `∏ σᵢ(M) = ‖det M‖` and an explicit invertible
  `2 × 2` pair `(X, Y)` whose products `X * Y` and `Y * X` share characteristic polynomials and
  determinants while their 2-norm condition numbers differ by a factor exceeding 10
  (`ex:singular-values`).

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `threeFactor_conjTranspose_mul`, `orthonormal_gram_eq`, `orthonormal_gram_charpoly_eq`,
  `orthonormal_threeFactor_singularValues`, `orthonormal_singular_values`.
* `unboundedT`, `unboundedW`, `unboundedS`, `unboundedA`, `unbounded_products`,
  `unboundedA_charpoly`, `unboundedA_mul_conjTranspose`, `unboundedA_singularValues`,
  `unboundedA_singularValues_zero_one`, `unboundedA_l2_opNorm`, `unboundedA_l2_opNorm_unbounded`.
* `biorthogonal_not_enough_drop_pairing`, `biorthogonal_not_enough_drop_orthonormal`.
* `threeFactor_spectralRadius_le_l2_opNorm`, `lifting_error_amplification`,
  `extraction_error_amplification`.
* `workedA_gram_charpoly`, `workedB_gram_charpoly`, `workedC_gram_charpoly`,
  `workedA_singularValues`, `workedB_singularValues`, `workedC_singularValues`,
  `worked_singularValues_prod_eq_det`, `worked_singularValues_bounds`,
  `worked_singularValues_distinct_and_cond_lt`.
* `prod_singularValues_eq_norm_det`, `mul_comm_det_and_prod_singularValues`,
  `condSepX`, `condSepY`, `condNumber_separation_mul_comm`,
  `exists_mul_comm_condNumber_ratio_ge_ten`.

## Source correspondence

- `hyman2026sylvester.tex` (`arXiv:2608.00367v1`):
  - `\label{eq:AstarA}`: `threeFactor_conjTranspose_mul`.
  - `\label{prop:orthonormal-singular-values}`: `orthonormal_threeFactor_singularValues`,
    `orthonormal_singular_values`.
  - Remark 6.3 (Biorthogonality is not enough): `orthonormal_gram_eq`,
    `orthonormal_gram_charpoly_eq`, `biorthogonal_not_enough_drop_pairing`,
    `biorthogonal_not_enough_drop_orthonormal`.
  - `\label{ex:unbounded-norm}`: `unboundedT`, `unboundedW`, `unboundedS`, `unboundedA`,
    `unbounded_products`, `unboundedA_charpoly`, `unboundedA_mul_conjTranspose`,
    `unboundedA_singularValues`, `unboundedA_singularValues_zero_one`, `unboundedA_l2_opNorm`,
    `unboundedA_l2_opNorm_unbounded`.
  - Section 6.2 spectral-radius lower bound: `threeFactor_spectralRadius_le_l2_opNorm`.
  - Section 13.4 error amplification: `lifting_error_amplification`,
    `extraction_error_amplification`.
  - `\label{tab:singular-values}`: `workedA_gram_charpoly`, `workedB_gram_charpoly`,
    `workedC_gram_charpoly`, `workedA_singularValues`, `workedB_singularValues`,
    `workedC_singularValues`, `worked_singularValues_prod_eq_det`,
    `worked_singularValues_bounds`, `worked_singularValues_distinct_and_cond_lt`.
  - `\label{ex:singular-values}`: `prod_singularValues_eq_norm_det`,
    `mul_comm_det_and_prod_singularValues`, `condSepX`, `condSepY`,
    `condNumber_separation_mul_comm`, `exists_mul_comm_condNumber_ratio_ge_ten`.

## Formalization Notes

None.
-/

public section

open Matrix Polynomial
open scoped InnerProductSpace Matrix.Norms.L2Operator

namespace Papers.arxiv_2608_00367

private lemma toEuclideanLin_mul {l m n 𝕜 : Type*} [RCLike 𝕜] [Fintype l] [Fintype n]
    [DecidableEq l] [DecidableEq n] (A : Matrix m n 𝕜) (B : Matrix n l 𝕜) :
    (A * B).toEuclideanLin = A.toEuclideanLin ∘ₗ B.toEuclideanLin := by
  ext x i
  simp [Matrix.toLpLin_apply, Matrix.mulVec_mulVec]

/-! ### Gram Expansion and Orthonormal Singular-Value Invariance -/

section GramAndOrthonormal

variable {m n 𝕜 : Type*} [RCLike 𝕜] [Fintype m] [Fintype n]

/-- Gram expansion of a three-factor matrix product:
`(T * S * W)ᴴ * (T * S * W) = Wᴴ * Sᴴ * (Tᴴ * T) * S * W`. -/
theorem threeFactor_conjTranspose_mul
    (T : Matrix m n 𝕜) (S : Matrix n n 𝕜) (W : Matrix n m 𝕜) :
    (T * S * W)ᴴ * (T * S * W) = Wᴴ * Sᴴ * (Tᴴ * T) * S * W := by
  simp [Matrix.conjTranspose_mul, Matrix.mul_assoc]

/-- When `T` has orthonormal columns (`Tᴴ * T = 1`), the inner factor in the Gram expansion
cancels, leaving `(T * S * W)ᴴ * (T * S * W) = Wᴴ * (Sᴴ * S) * W`. -/
theorem orthonormal_gram_eq [DecidableEq n]
    (T : Matrix m n 𝕜) (S : Matrix n n 𝕜) (W : Matrix n m 𝕜) (hT : Tᴴ * T = 1) :
    (T * S * W)ᴴ * (T * S * W) = Wᴴ * (Sᴴ * S) * W := by
  rw [threeFactor_conjTranspose_mul, hT, Matrix.mul_one]
  simp [Matrix.mul_assoc]

/-- When `T` has orthonormal columns (`Tᴴ * T = 1`) and `card n ≤ card m`, the Gram matrix
`(T * S * W)ᴴ * (T * S * W)` has the same nonzero characteristic factor as
`(Sᴴ * S) * (W * Wᴴ)`. -/
theorem orthonormal_gram_charpoly_eq [DecidableEq m] [DecidableEq n]
    (T : Matrix m n 𝕜) (S : Matrix n n 𝕜) (W : Matrix n m 𝕜)
    (hT : Tᴴ * T = 1) (hle : Fintype.card n ≤ Fintype.card m) :
    ((T * S * W)ᴴ * (T * S * W)).charpoly =
      Polynomial.X ^ (Fintype.card m - Fintype.card n) * ((Sᴴ * S) * (W * Wᴴ)).charpoly := by
  rw [orthonormal_gram_eq T S W hT, rectangular_charpoly (Wᴴ * (Sᴴ * S)) W hle,
    ← Matrix.mul_assoc, Matrix.charpoly_mul_comm (W * Wᴴ) (Sᴴ * S)]

private lemma toEuclideanLin_isometry_of_conjTranspose_mul_eq_one [DecidableEq n]
    (T : Matrix m n 𝕜) (hT : Tᴴ * T = 1) :
    ∀ x : EuclideanSpace 𝕜 n, ‖T.toEuclideanLin x‖ = ‖x‖ := by
  classical
  intro x
  have hsq : ‖T.toEuclideanLin x‖ ^ 2 = ‖x‖ ^ 2 := by
    have hK : ⟪T.toEuclideanLin x, T.toEuclideanLin x⟫_𝕜 = ⟪x, x⟫_𝕜 := by
      rw [← LinearMap.adjoint_inner_right, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
      have hcomp : Tᴴ.toEuclideanLin (T.toEuclideanLin x) = x := by
        ext j
        simp [Matrix.toLpLin_apply, Matrix.mulVec_mulVec, hT]
      rw [hcomp]
    have hre := congrArg RCLike.re hK
    simpa [inner_self_eq_norm_sq] using hre
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- When `T` has orthonormal columns (`Tᴴ * T = 1`), the three-factor operator `T * S * Tᴴ` has the
exact same singular values as `S`. -/
theorem orthonormal_threeFactor_singularValues [DecidableEq m] [DecidableEq n]
    (T : Matrix m n 𝕜) (S : Matrix n n 𝕜) (hT : Tᴴ * T = 1) :
    (T * S * Tᴴ).toEuclideanLin.singularValues = S.toEuclideanLin.singularValues := by
  let Tiso : EuclideanSpace 𝕜 n →ₗᵢ[𝕜] EuclideanSpace 𝕜 m :=
    ⟨T.toEuclideanLin, toEuclideanLin_isometry_of_conjTranspose_mul_eq_one T hT⟩
  have hcomp : (T * S * Tᴴ).toEuclideanLin =
      Tiso.toLinearMap ∘ₗ (S.toEuclideanLin ∘ₗ LinearMap.adjoint Tiso.toLinearMap) := by
    rw [toEuclideanLin_mul, toEuclideanLin_mul, Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
    rfl
  rw [hcomp, LinearMap.singularValues_linearIsometry_comp,
    LinearMap.singularValues_comp_adjoint_linearIsometry]

/-- **Orthonormal bases preserve singular values**: if `T` has orthonormal columns (`Tᴴ * T = 1`)
and `W = Tᴴ`, then `W * T = 1`, both reduced operators `B = (W * T) * S` and `C = S * (W * T)`
equal `S`, the Gram matrix simplifies to `T * (Sᴴ * S) * Tᴴ`, all singular values of `A = T * S * W`
agree with those of `S`, and every positive singular value occurs with the same multiplicity. -/
theorem orthonormal_singular_values [DecidableEq m] [DecidableEq n]
    (T : Matrix m n 𝕜) (S : Matrix n n 𝕜) (W : Matrix n m 𝕜)
    (hT : Tᴴ * T = 1) (hW : W = Tᴴ) :
    W * T = 1 ∧
    (W * T) * S = S ∧
    S * (W * T) = S ∧
    (T * S * W)ᴴ * (T * S * W) = T * (Sᴴ * S) * Tᴴ ∧
    (T * S * W).toEuclideanLin.singularValues = S.toEuclideanLin.singularValues ∧
    (∀ s : ℝ, 0 < s →
      {i | (T * S * W).toEuclideanLin.singularValues i = s}.ncard =
        {i | S.toEuclideanLin.singularValues i = s}.ncard) ∧
    (∀ lam : 𝕜, lam ≠ 0 →
      ((T * S * W)ᴴ * (T * S * W)).charpoly.rootMultiplicity lam =
        (Sᴴ * S).charpoly.rootMultiplicity lam) := by
  subst hW
  have hgram : (T * S * Tᴴ)ᴴ * (T * S * Tᴴ) = T * (Sᴴ * S) * Tᴴ := by
    simpa [Matrix.conjTranspose_conjTranspose] using orthonormal_gram_eq T S Tᴴ hT
  have hsv := orthonormal_threeFactor_singularValues T S hT
  refine ⟨hT, by simp [hT], by simp [hT], hgram, hsv, fun s _ ↦ by rw [hsv], fun lam hlam ↦ ?_⟩
  rw [hgram]
  have hmul := rootMultiplicity_mul_comm_of_ne_zero (T * (Sᴴ * S)) Tᴴ hlam
  have hred : Tᴴ * (T * (Sᴴ * S)) = Sᴴ * S := by
    rw [← Matrix.mul_assoc, hT, Matrix.one_mul]
  rwa [hred] at hmul

end GramAndOrthonormal

/-! ### Unbounded Norm with Fixed Reduced Operators and Counterexamples to Dropping Hypotheses -/

section UnboundedNormExample

/-- Lifting matrix `T = (1, 0)ᵀ` of the fixed-spectrum unbounded-norm family. -/
def unboundedT : Matrix (Fin 2) (Fin 1) ℝ :=
  Matrix.of ![![1], ![0]]

/-- Definitional matrix entries of `unboundedT`. -/
theorem unboundedT_def : unboundedT = Matrix.of ![![1], ![0]] := by rfl

/-- Parameterized extraction matrix `W(κ) = (1, κ)` of the fixed-spectrum unbounded-norm family. -/
def unboundedW (κ : ℝ) : Matrix (Fin 1) (Fin 2) ℝ :=
  Matrix.of ![![1, κ]]

/-- Definitional matrix entries of `unboundedW`. -/
theorem unboundedW_def (κ : ℝ) : unboundedW κ = Matrix.of ![![1, κ]] := by rfl

/-- Reduced `1 × 1` operator `S = (1)` of the fixed-spectrum unbounded-norm family. -/
def unboundedS : Matrix (Fin 1) (Fin 1) ℝ :=
  Matrix.of ![![1]]

/-- Definitional matrix entries of `unboundedS`. -/
theorem unboundedS_def : unboundedS = Matrix.of ![![1]] := by rfl

/-- Full `2 × 2` operator `A(κ) = [[1, κ], [0, 0]]` of the fixed-spectrum unbounded-norm family. -/
def unboundedA (κ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![1, κ], ![0, 0]]

/-- Definitional matrix entries of `unboundedA`. -/
theorem unboundedA_def (κ : ℝ) : unboundedA κ = Matrix.of ![![1, κ], ![0, 0]] := by rfl

/-- Exact algebraic identities for the unbounded-norm family: `T` has orthonormal columns,
`W(κ) * T = 1`, both reduced operators equal `S = 1` independently of `κ`, and
`T * S * W(κ) = A(κ)`. -/
theorem unbounded_products (κ : ℝ) :
    unboundedTᴴ * unboundedT = 1 ∧
    unboundedW κ * unboundedT = 1 ∧
    (unboundedW κ * unboundedT) * unboundedS = unboundedS ∧
    unboundedS * (unboundedW κ * unboundedT) = unboundedS ∧
    unboundedS = 1 ∧
    unboundedT * unboundedS * unboundedW κ = unboundedA κ := by
  have hT : unboundedTᴴ * unboundedT = 1 := by
    ext i j
    fin_cases i; fin_cases j
    simp [unboundedT, Matrix.mul_apply, Fin.sum_univ_two]
  have hWT : unboundedW κ * unboundedT = 1 := by
    ext i j
    fin_cases i; fin_cases j
    simp [unboundedW, unboundedT, Matrix.mul_apply, Fin.sum_univ_two]
  have hS : unboundedS = 1 := by
    ext i j
    fin_cases i; fin_cases j
    simp [unboundedS]
  have hA : unboundedT * unboundedS * unboundedW κ = unboundedA κ := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [unboundedT, unboundedS, unboundedW, unboundedA, Matrix.mul_apply]
  exact ⟨hT, hWT, by simp [hWT], by simp [hWT], hS, hA⟩

/-- For every real `κ`, the characteristic polynomial of `A(κ)` is `X * (X - 1)`. -/
theorem unboundedA_charpoly (κ : ℝ) :
    (unboundedA κ).charpoly = Polynomial.X * (Polynomial.X - 1) := by
  rw [Matrix.charpoly_fin_two]
  simp [unboundedA, Matrix.trace, Matrix.det_fin_two, Fin.sum_univ_two]
  ring

/-- The reversed Gram product `A(κ) * A(κ)ᴴ` is diagonal with entries `1 + κ²` and `0`. -/
theorem unboundedA_mul_conjTranspose (κ : ℝ) :
    unboundedA κ * (unboundedA κ)ᴴ = Matrix.of ![![1 + κ ^ 2, 0], ![0, 0]] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [unboundedA, Matrix.mul_apply, Fin.sum_univ_two, sq]

/-- Exact singular values of `A(κ)`: a single nonzero value `√(1 + κ²)` at index `0`, vanishing at
every higher index. -/
theorem unboundedA_singularValues (κ : ℝ) :
    (unboundedA κ).toEuclideanLin.singularValues = Finsupp.single 0 (Real.sqrt (1 + κ ^ 2)) := by
  obtain ⟨hT, _, _, _, hS, hA⟩ := unbounded_products κ
  have hfact : unboundedA κ = unboundedT * unboundedW κ := by
    rw [← hA, hS, Matrix.mul_one]
  let Tiso : EuclideanSpace ℝ (Fin 1) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    ⟨unboundedT.toEuclideanLin, toEuclideanLin_isometry_of_conjTranspose_mul_eq_one unboundedT hT⟩
  have hstep : (unboundedA κ).toEuclideanLin.singularValues =
      (unboundedW κ)ᴴ.toEuclideanLin.singularValues := by
    rw [hfact, toEuclideanLin_mul]
    change (Tiso.toLinearMap ∘ₗ (unboundedW κ).toEuclideanLin).singularValues = _
    rw [LinearMap.singularValues_linearIsometry_comp, ← LinearMap.singularValues_adjoint,
      ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
  rw [hstep]
  let e0 : EuclideanSpace ℝ (Fin 1) := PiLp.single 2 0 1
  have he0 : ‖e0‖ = 1 := by simp [e0, PiLp.norm_single]
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin 1)) = 1 := finrank_euclideanSpace_fin
  rw [((unboundedW κ)ᴴ.toEuclideanLin).singularValues_eq_single_of_finrank_eq_one hfin he0]
  congr 1
  have hsq : ‖(unboundedW κ)ᴴ.toEuclideanLin e0‖ ^ 2 = 1 + κ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp [e0, unboundedW, Matrix.toLpLin_apply, Real.norm_eq_abs, sq_abs]
  rw [← Real.sqrt_sq (norm_nonneg _), hsq]

/-- Explicit values of the two singular values of `A(κ)`: `σ₀(A(κ)) = √(1 + κ²)` and
`σ₁(A(κ)) = 0`. -/
theorem unboundedA_singularValues_zero_one (κ : ℝ) :
    (unboundedA κ).toEuclideanLin.singularValues 0 = Real.sqrt (1 + κ ^ 2) ∧
    (unboundedA κ).toEuclideanLin.singularValues 1 = 0 := by
  rw [unboundedA_singularValues κ]
  simp

/-- The Euclidean 2-norm of `A(κ)` equals `√(1 + κ²)`. -/
theorem unboundedA_l2_opNorm (κ : ℝ) :
    ‖unboundedA κ‖ = Real.sqrt (1 + κ ^ 2) := by
  rw [Matrix.l2_opNorm_eq_singularValues_zero, (unboundedA_singularValues_zero_one κ).1]

/-- While both reduced matrices remain fixed at `1`, the Euclidean 2-norm `‖A(κ)‖` exceeds every
real threshold `M`. -/
theorem unboundedA_l2_opNorm_unbounded :
    ∀ M : ℝ, ∃ κ : ℝ, M < ‖unboundedA κ‖ := by
  intro M
  refine ⟨max M 0, ?_⟩
  rw [unboundedA_l2_opNorm]
  have hM : M ≤ max M 0 := le_max_left M 0
  have h0 : 0 ≤ max M 0 := le_max_right M 0
  have hlt : max M 0 < Real.sqrt (1 + (max M 0) ^ 2) := calc
    max M 0 = Real.sqrt ((max M 0) ^ 2) := (Real.sqrt_sq h0).symm
    _ < Real.sqrt (1 + (max M 0) ^ 2) := Real.sqrt_lt_sqrt (sq_nonneg _) (by linarith)
  exact lt_of_le_of_lt hM hlt

private lemma singularValues_one_fin_one :
    (1 : Matrix (Fin 1) (Fin 1) ℝ).toEuclideanLin.singularValues 0 = 1 := by
  let e0 : EuclideanSpace ℝ (Fin 1) := PiLp.single 2 0 1
  have he0 : ‖e0‖ = 1 := by simp [e0, PiLp.norm_single]
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin 1)) = 1 := finrank_euclideanSpace_fin
  rw [((1 : Matrix (Fin 1) (Fin 1) ℝ).toEuclideanLin).singularValues_eq_single_of_finrank_eq_one
    hfin he0]
  simp [he0]

/-- Necessity of the pairing `W = Tᴴ` in orthonormal singular-value transfer: taking
`T = (1, 0)ᵀ`, `W = (1, 3)`, and `S = (1)` satisfies both `Tᴴ * T = 1` and `W * T = 1`, yet
`W * Wᴴ = (10)` and `σ₀(T * S * W) = √10 ≠ 1 = σ₀(S)`. -/
theorem biorthogonal_not_enough_drop_pairing :
    let T : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![1], ![0]]
    let W : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of ![![1, 3]]
    let S : Matrix (Fin 1) (Fin 1) ℝ := 1
    Tᴴ * T = 1 ∧
    W * T = 1 ∧
    W * Wᴴ = Matrix.of ![![10]] ∧
    (T * S * W).toEuclideanLin.singularValues 0 = Real.sqrt 10 ∧
    S.toEuclideanLin.singularValues 0 = 1 ∧
    (T * S * W).toEuclideanLin.singularValues 0 ≠ S.toEuclideanLin.singularValues 0 := by
  dsimp only
  change unboundedTᴴ * unboundedT = 1 ∧
    unboundedW 3 * unboundedT = 1 ∧
    unboundedW 3 * (unboundedW 3)ᴴ = Matrix.of ![![10]] ∧
    (unboundedT * (1 : Matrix (Fin 1) (Fin 1) ℝ) * unboundedW 3).toEuclideanLin.singularValues 0 =
      Real.sqrt 10 ∧
    (1 : Matrix (Fin 1) (Fin 1) ℝ).toEuclideanLin.singularValues 0 = 1 ∧
    (unboundedT * (1 : Matrix (Fin 1) (Fin 1) ℝ) * unboundedW 3).toEuclideanLin.singularValues 0 ≠
      (1 : Matrix (Fin 1) (Fin 1) ℝ).toEuclideanLin.singularValues 0
  obtain ⟨hT, hWT, _, _, hS, hA⟩ := unbounded_products 3
  have hWW : unboundedW 3 * (unboundedW 3)ᴴ = Matrix.of ![![10]] := by
    ext i j
    fin_cases i; fin_cases j
    simp [unboundedW, Matrix.mul_apply, Fin.sum_univ_two]
    norm_num
  have hprod : unboundedT * (1 : Matrix (Fin 1) (Fin 1) ℝ) * unboundedW 3 = unboundedA 3 := by
    simpa [hS] using hA
  have hσA :
      (unboundedT * (1 : Matrix (Fin 1) (Fin 1) ℝ) * unboundedW 3).toEuclideanLin.singularValues 0 =
        Real.sqrt 10 := by
    rw [hprod, (unboundedA_singularValues_zero_one 3).1]
    norm_num
  have hσS : (1 : Matrix (Fin 1) (Fin 1) ℝ).toEuclideanLin.singularValues 0 = 1 :=
    singularValues_one_fin_one
  have hne : Real.sqrt 10 ≠ 1 := by
    intro h
    have hsq := congrArg (fun t : ℝ ↦ t ^ 2) h
    norm_num at hsq
  exact ⟨hT, hWT, hWW, hσA, hσS, by rw [hσA, hσS]; exact hne⟩

/-- Necessity of orthonormal columns `Tᴴ * T = 1` in orthonormal singular-value transfer: taking
`T = (2, 0)ᵀ`, `W = Tᴴ`, and `S = (1)` satisfies `W = Tᴴ` with `Tᴴ * T ≠ 1`, yielding
`σ₀(T * S * W) = 4 ≠ 1 = σ₀(S)`. -/
theorem biorthogonal_not_enough_drop_orthonormal :
    let T : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![2], ![0]]
    let W : Matrix (Fin 1) (Fin 2) ℝ := Tᴴ
    let S : Matrix (Fin 1) (Fin 1) ℝ := 1
    W = Tᴴ ∧
    Tᴴ * T ≠ 1 ∧
    (T * S * W).toEuclideanLin.singularValues 0 = 4 ∧
    S.toEuclideanLin.singularValues 0 = 1 ∧
    (T * S * W).toEuclideanLin.singularValues 0 ≠ S.toEuclideanLin.singularValues 0 := by
  dsimp only
  let T : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![2], ![0]]
  have hTT : Tᴴ * T ≠ 1 := by
    intro h
    have h00 := congrFun (congrFun h 0) 0
    simp [T, Matrix.mul_apply, Fin.sum_univ_two] at h00
    norm_num at h00
  have hTscale : T * (1 : Matrix (Fin 1) (Fin 1) ℝ) * Tᴴ = (4 : ℝ) • unboundedA 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [T, unboundedA, Matrix.mul_apply]; norm_num
  have hσA : (T * (1 : Matrix (Fin 1) (Fin 1) ℝ) * Tᴴ).toEuclideanLin.singularValues 0 = 4 := by
    rw [hTscale, map_smul, LinearMap.singularValues_smul, Finsupp.smul_apply, smul_eq_mul,
      (unboundedA_singularValues_zero_one 0).1]
    norm_num
  have hσS : (1 : Matrix (Fin 1) (Fin 1) ℝ).toEuclideanLin.singularValues 0 = 1 :=
    singularValues_one_fin_one
  refine ⟨rfl, hTT, hσA, hσS, ?_⟩
  rw [hσA, hσS]
  norm_num

end UnboundedNormExample

/-! ### Spectral Radius Lower Bound and Lifting/Extraction Error Amplification -/

section SpectralRadiusAndErrors

variable {m n 𝕜 : Type*} [RCLike 𝕜] [Fintype m] [Fintype n]

/-- The shared spectral radius of `A = T * S * W` and `B = (W * T) * S` bounds the Euclidean 2-norm
`‖T * S * W‖` from below. -/
theorem threeFactor_spectralRadius_le_l2_opNorm [DecidableEq m]
    (T : Matrix m n 𝕜) (S : Matrix n n 𝕜) (W : Matrix n m 𝕜) :
    spectralRadius ℂ (T * S * W).toComplex ≤ ‖T * S * W‖₊ ∧
    spectralRadius ℂ ((W * T) * S).toComplex ≤ ‖T * S * W‖₊ := by
  have hle : spectralRadius ℂ (T * S * W).toComplex ≤ ‖T * S * W‖₊ := by
    have h1 : spectralRadius ℂ (T * S * W).toComplex ≤ ‖(T * S * W).toComplex‖₊ :=
      spectralRadius_le_nnNorm (T * S * W).toComplex
    have hnorm : ‖(T * S * W).toComplex‖₊ = ‖T * S * W‖₊ :=
      Subtype.ext (Matrix.l2_opNorm_toComplex (T * S * W))
    rwa [hnorm] at h1
  exact ⟨hle, by rwa [← (threeFactor_spectralRadius_eq T S W).1]⟩

/-- Lifting error amplification bound: lifting an approximate reduced vector `v_hat` via `T`
amplifies the Euclidean error by at most `‖T‖`. -/
theorem lifting_error_amplification [DecidableEq n]
    (T : Matrix m n 𝕜) (v_hat v : EuclideanSpace 𝕜 n) :
    ‖T.toEuclideanLin (v_hat - v)‖ ≤ ‖T‖ * ‖v_hat - v‖ ∧
    ‖T.toEuclideanLin v_hat - T.toEuclideanLin v‖ ≤ ‖T‖ * ‖v_hat - v‖ := by
  have h : ‖T.toEuclideanLin (v_hat - v)‖ ≤ ‖T‖ * ‖v_hat - v‖ :=
    Matrix.l2_opNorm_mulVec T (v_hat - v)
  exact ⟨h, by simpa [map_sub] using h⟩

/-- Extraction error amplification bound: applying an extraction map `W` to an approximate full
state `x_hat` amplifies the Euclidean error by at most `‖W‖`. -/
theorem extraction_error_amplification [DecidableEq m]
    (W : Matrix n m 𝕜) (x_hat x : EuclideanSpace 𝕜 m) :
    ‖W.toEuclideanLin (x_hat - x)‖ ≤ ‖W‖ * ‖x_hat - x‖ ∧
    ‖W.toEuclideanLin x_hat - W.toEuclideanLin x‖ ≤ ‖W‖ * ‖x_hat - x‖ := by
  have h : ‖W.toEuclideanLin (x_hat - x)‖ ≤ ‖W‖ * ‖x_hat - x‖ :=
    Matrix.l2_opNorm_mulVec W (x_hat - x)
  exact ⟨h, by simpa [map_sub] using h⟩

end SpectralRadiusAndErrors

/-! ### Worked Example Singular Values and Condition Numbers -/

section WorkedExampleSingularValues

private lemma charpoly_eq_prod_eigenvalues {d : ℕ} {G : Matrix (Fin d) (Fin d) ℝ}
    (hT : G.toEuclideanLin.IsSymmetric) :
    G.charpoly =
      ∏ i : Fin d, (Polynomial.X - Polynomial.C (hT.eigenvalues finrank_euclideanSpace_fin i)) := by
  let e := EuclideanSpace.basisFun (Fin d) ℝ
  let b := (hT.eigenvectorBasis finrank_euclideanSpace_fin).toBasis
  have h1 : G.charpoly = G.toEuclideanLin.charpoly := by
    rw [Matrix.toEuclideanLin_eq_toLin_orthonormal]
    exact (Matrix.charpoly_toLin G e.toBasis).symm
  have hdiag : LinearMap.toMatrix b b G.toEuclideanLin =
      Matrix.diagonal (hT.eigenvalues finrank_euclideanSpace_fin) := by
    ext i j
    rw [LinearMap.toMatrix_apply, Matrix.diagonal_apply]
    have happ : G.toEuclideanLin (b j) =
        (hT.eigenvalues finrank_euclideanSpace_fin j) • b j := by
      simp [b]
    rw [happ, map_smul, Finsupp.smul_apply, smul_eq_mul, Module.Basis.repr_self]
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij]
  rw [h1, ← LinearMap.charpoly_toMatrix G.toEuclideanLin b, hdiag, Matrix.charpoly_diagonal]

private lemma gram_charpoly_fin_two (M : Matrix (Fin 2) (Fin 2) ℝ) :
    (Mᴴ * M).charpoly =
      (Polynomial.X - Polynomial.C (M.toEuclideanLin.singularValues 0 ^ 2)) *
        (Polynomial.X - Polynomial.C (M.toEuclideanLin.singularValues 1 ^ 2)) := by
  have hG : (Mᴴ * M).toEuclideanLin =
      LinearMap.adjoint M.toEuclideanLin ∘ₗ M.toEuclideanLin := by
    rw [toEuclideanLin_mul, Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
  have hSym : (Mᴴ * M).toEuclideanLin.IsSymmetric :=
    hG ▸ M.toEuclideanLin.isSymmetric_adjoint_comp_self
  have hcp := charpoly_eq_prod_eigenvalues hSym
  rw [Fin.prod_univ_two] at hcp
  have heig (k : Fin 2) :
      hSym.eigenvalues finrank_euclideanSpace_fin k = M.toEuclideanLin.singularValues k ^ 2 :=
    (by congr 1 : hSym.eigenvalues finrank_euclideanSpace_fin k =
      M.toEuclideanLin.isSymmetric_adjoint_comp_self.eigenvalues
        finrank_euclideanSpace_fin k).trans
      (M.toEuclideanLin.sq_singularValues_fin finrank_euclideanSpace_fin k).symm
  rw [heig 0, heig 1] at hcp
  exact hcp

private lemma mul_two_sub_eq_zero {x a b : ℝ} (h : (x - a) * (x - b) = 0) :
    x = a ∨ x = b := by
  rcases mul_eq_zero.mp h with h1 | h2 <;> [left; right] <;> linarith

private lemma mul_three_sub_eq_zero {x a b c : ℝ} (h : (x - a) * (x - b) * (x - c) = 0) :
    x = a ∨ x = b ∨ x = c := by
  rcases mul_eq_zero.mp h with h12 | h3
  · rcases mul_two_sub_eq_zero h12 with h1 | h2
    · exact Or.inl h1
    · exact Or.inr (Or.inl h2)
  · exact Or.inr (Or.inr (sub_eq_zero.mp h3))

private lemma singularValues_fin_two_of_gram_charpoly (M : Matrix (Fin 2) (Fin 2) ℝ)
    {r₀ r₁ : ℝ} (hr : r₁ ≤ r₀)
    (hcp : (Mᴴ * M).charpoly =
      (Polynomial.X - Polynomial.C r₀) * (Polynomial.X - Polynomial.C r₁)) :
    M.toEuclideanLin.singularValues 0 = Real.sqrt r₀ ∧
    M.toEuclideanLin.singularValues 1 = Real.sqrt r₁ := by
  set s₀ := M.toEuclideanLin.singularValues 0
  set s₁ := M.toEuclideanLin.singularValues 1
  have hs₀ : 0 ≤ s₀ := M.toEuclideanLin.singularValues_nonneg 0
  have hs₁ : 0 ≤ s₁ := M.toEuclideanLin.singularValues_nonneg 1
  have hanti : s₁ ^ 2 ≤ s₀ ^ 2 :=
    pow_le_pow_left₀ hs₁ (M.toEuclideanLin.singularValues_antitone (by decide : (0 : ℕ) ≤ 1)) 2
  have ev (x : ℝ) : (x - s₀ ^ 2) * (x - s₁ ^ 2) = (x - r₀) * (x - r₁) := by
    simpa [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C] using
      congrArg (Polynomial.eval x) ((gram_charpoly_fin_two M).symm.trans hcp)
  have h_s0 := mul_two_sub_eq_zero (by rw [← ev]; ring : (s₀ ^ 2 - r₀) * (s₀ ^ 2 - r₁) = 0)
  have h_s1 := mul_two_sub_eq_zero (by rw [← ev]; ring : (s₁ ^ 2 - r₀) * (s₁ ^ 2 - r₁) = 0)
  have h_r0 := mul_two_sub_eq_zero (by rw [ev]; ring : (r₀ - s₀ ^ 2) * (r₀ - s₁ ^ 2) = 0)
  have h_r1 := mul_two_sub_eq_zero (by rw [ev]; ring : (r₁ - s₀ ^ 2) * (r₁ - s₁ ^ 2) = 0)
  have hsq0 : s₀ ^ 2 = r₀ := by rcases h_s0 with h | h <;> rcases h_r0 with h' | h' <;> linarith
  have hsq1 : s₁ ^ 2 = r₁ := by rcases h_s1 with h | h <;> rcases h_r1 with h' | h' <;> linarith
  exact ⟨by rw [← hsq0, Real.sqrt_sq hs₀], by rw [← hsq1, Real.sqrt_sq hs₁]⟩

private lemma singularValues_fin_three_of_self_gram_charpoly (M : Matrix (Fin 3) (Fin 3) ℝ)
    {r₀ r₁ r₂ : ℝ} (h12 : r₂ < r₁) (h01 : r₁ < r₀)
    (hcp : (M * Mᴴ).charpoly =
      (Polynomial.X - Polynomial.C r₀) * (Polynomial.X - Polynomial.C r₁) *
        (Polynomial.X - Polynomial.C r₂)) :
    M.toEuclideanLin.singularValues 0 = Real.sqrt r₀ ∧
    M.toEuclideanLin.singularValues 1 = Real.sqrt r₁ ∧
    M.toEuclideanLin.singularValues 2 = Real.sqrt r₂ := by
  have hG : (M * Mᴴ).toEuclideanLin =
      M.toEuclideanLin ∘ₗ LinearMap.adjoint M.toEuclideanLin := by
    rw [toEuclideanLin_mul, Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
  have hSym : (M * Mᴴ).toEuclideanLin.IsSymmetric :=
    hG ▸ M.toEuclideanLin.isSymmetric_self_comp_adjoint
  have hcpSym := charpoly_eq_prod_eigenvalues hSym
  rw [Fin.prod_univ_three] at hcpSym
  have heig (k : Fin 3) :
      hSym.eigenvalues finrank_euclideanSpace_fin k = M.toEuclideanLin.singularValues k ^ 2 :=
    (by congr 1 : hSym.eigenvalues finrank_euclideanSpace_fin k =
      M.toEuclideanLin.isSymmetric_self_comp_adjoint.eigenvalues
        finrank_euclideanSpace_fin k).trans
      (M.toEuclideanLin.sq_singularValues_eq_eigenvalues_self_comp_adjoint
        finrank_euclideanSpace_fin k.isLt).symm
  set s₀ := M.toEuclideanLin.singularValues 0
  set s₁ := M.toEuclideanLin.singularValues 1
  set s₂ := M.toEuclideanLin.singularValues 2
  have hs₀ : 0 ≤ s₀ := M.toEuclideanLin.singularValues_nonneg 0
  have hs₁ : 0 ≤ s₁ := M.toEuclideanLin.singularValues_nonneg 1
  have hs₂ : 0 ≤ s₂ := M.toEuclideanLin.singularValues_nonneg 2
  have hle01 : s₁ ^ 2 ≤ s₀ ^ 2 :=
    pow_le_pow_left₀ hs₁ (M.toEuclideanLin.singularValues_antitone (by decide : (0 : ℕ) ≤ 1)) 2
  have hle12 : s₂ ^ 2 ≤ s₁ ^ 2 :=
    pow_le_pow_left₀ hs₂ (M.toEuclideanLin.singularValues_antitone (by decide : (1 : ℕ) ≤ 2)) 2
  rw [heig 0, heig 1, heig 2] at hcpSym
  have ev (x : ℝ) : (x - s₀ ^ 2) * (x - s₁ ^ 2) * (x - s₂ ^ 2) =
      (x - r₀) * (x - r₁) * (x - r₂) := by
    simpa [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C] using
      congrArg (Polynomial.eval x) (hcpSym.symm.trans hcp)
  have hs0_mem := mul_three_sub_eq_zero (by rw [← ev]; ring :
    (s₀ ^ 2 - r₀) * (s₀ ^ 2 - r₁) * (s₀ ^ 2 - r₂) = 0)
  have hs2_mem := mul_three_sub_eq_zero (by rw [← ev]; ring :
    (s₂ ^ 2 - r₀) * (s₂ ^ 2 - r₁) * (s₂ ^ 2 - r₂) = 0)
  have hr0_mem := mul_three_sub_eq_zero (by rw [ev]; ring :
    (r₀ - s₀ ^ 2) * (r₀ - s₁ ^ 2) * (r₀ - s₂ ^ 2) = 0)
  have hr1_mem := mul_three_sub_eq_zero (by rw [ev]; ring :
    (r₁ - s₀ ^ 2) * (r₁ - s₁ ^ 2) * (r₁ - s₂ ^ 2) = 0)
  have hr2_mem := mul_three_sub_eq_zero (by rw [ev]; ring :
    (r₂ - s₀ ^ 2) * (r₂ - s₁ ^ 2) * (r₂ - s₂ ^ 2) = 0)
  have hsq0 : s₀ ^ 2 = r₀ := by
    have hle : s₀ ^ 2 ≤ r₀ := by rcases hs0_mem with h | h | h <;> linarith
    have hge : r₀ ≤ s₀ ^ 2 := by rcases hr0_mem with h | h | h <;> linarith
    linarith
  have hsq2 : s₂ ^ 2 = r₂ := by
    have hge : r₂ ≤ s₂ ^ 2 := by rcases hs2_mem with h | h | h <;> linarith
    have hle : s₂ ^ 2 ≤ r₂ := by rcases hr2_mem with h | h | h <;> linarith
    linarith
  have hsq1 : s₁ ^ 2 = r₁ := by rcases hr1_mem with h | h | h <;> linarith
  exact ⟨by rw [← hsq0, Real.sqrt_sq hs₀], by rw [← hsq1, Real.sqrt_sq hs₁],
    by rw [← hsq2, Real.sqrt_sq hs₂]⟩

private lemma quad_factor_eq (a b : ℝ) :
    Polynomial.X ^ 2 - Polynomial.C (a + b) * Polynomial.X + Polynomial.C (a * b) =
      (Polynomial.X - Polynomial.C a) * (Polynomial.X - Polynomial.C b) := by
  simp only [map_add, map_mul]; ring

/-- Characteristic polynomial of the reversed Gram matrix `workedA ℝ * (workedA ℝ)ᴴ`:
`X * (X² - 44 X + 216)`. -/
theorem workedA_gram_charpoly :
    (workedA ℝ * (workedA ℝ)ᴴ).charpoly =
      Polynomial.X * (Polynomial.X ^ 2 - Polynomial.C 44 * Polynomial.X + Polynomial.C 216) := by
  have hG : workedA ℝ * (workedA ℝ)ᴴ = Matrix.of ![![4, 0, 4], ![0, 18, 18], ![4, 18, 22]] := by
    rw [workedA_def]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num
  rw [hG, Matrix.charpoly, Matrix.det_fin_three]
  simp [Matrix.charmatrix, map_ofNat]
  ring

/-- Characteristic polynomial of the Gram matrix `(workedB ℝ)ᴴ * workedB ℝ`:
`X² - 44 X + 144`. -/
theorem workedB_gram_charpoly :
    ((workedB ℝ)ᴴ * workedB ℝ).charpoly =
      Polynomial.X ^ 2 - Polynomial.C 44 * Polynomial.X + Polynomial.C 144 := by
  have hG : (workedB ℝ)ᴴ * workedB ℝ = Matrix.of ![![8, 12], ![12, 36]] := by
    rw [workedB_def]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  rw [hG, Matrix.charpoly_fin_two]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.det_fin_two, Fin.sum_univ_two,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, map_add, map_sub, map_mul,
    map_ofNat]
  ring

/-- Characteristic polynomial of the Gram matrix `(workedC ℝ)ᴴ * workedC ℝ`:
`X² - 49 X + 144`. -/
theorem workedC_gram_charpoly :
    ((workedC ℝ)ᴴ * workedC ℝ).charpoly =
      Polynomial.X ^ 2 - Polynomial.C 49 * Polynomial.X + Polynomial.C 144 := by
  have hG : (workedC ℝ)ᴴ * workedC ℝ = Matrix.of ![![13, 18], ![18, 36]] := by
    rw [workedC_def]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  rw [hG, Matrix.charpoly_fin_two]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.det_fin_two, Fin.sum_univ_two,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, map_add, map_sub, map_mul,
    map_ofNat]
  ring

/-- Exact closed-form singular values of `workedA ℝ`: `√(22 + 2√67)`, `√(22 - 2√67)`, and `0`. -/
theorem workedA_singularValues :
    (workedA ℝ).toEuclideanLin.singularValues 0 = Real.sqrt (22 + 2 * Real.sqrt 67) ∧
    (workedA ℝ).toEuclideanLin.singularValues 1 = Real.sqrt (22 - 2 * Real.sqrt 67) ∧
    (workedA ℝ).toEuclideanLin.singularValues 2 = 0 := by
  have h67 : Real.sqrt 67 ^ 2 = 67 := Real.sq_sqrt (by norm_num)
  have hpos67 : 0 < Real.sqrt 67 := Real.sqrt_pos.mpr (by norm_num)
  have hlt67 : Real.sqrt 67 < 11 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have hfac : (workedA ℝ * (workedA ℝ)ᴴ).charpoly =
      (Polynomial.X - Polynomial.C (22 + 2 * Real.sqrt 67)) *
        (Polynomial.X - Polynomial.C (22 - 2 * Real.sqrt 67)) *
        (Polynomial.X - Polynomial.C 0) := by
    rw [workedA_gram_charpoly, map_zero, sub_zero, mul_comm Polynomial.X]
    congr 1
    rw [← quad_factor_eq]
    have h1 : (22 + 2 * Real.sqrt 67) + (22 - 2 * Real.sqrt 67) = 44 := by ring
    have h2 : (22 + 2 * Real.sqrt 67) * (22 - 2 * Real.sqrt 67) = 216 := by nlinarith
    rw [h1, h2]
  simpa using singularValues_fin_three_of_self_gram_charpoly (workedA ℝ)
    (by linarith) (by linarith) hfac

/-- Exact closed-form singular values of `workedB ℝ`: `√(22 + 2√85)` and `√(22 - 2√85)`. -/
theorem workedB_singularValues :
    (workedB ℝ).toEuclideanLin.singularValues 0 = Real.sqrt (22 + 2 * Real.sqrt 85) ∧
    (workedB ℝ).toEuclideanLin.singularValues 1 = Real.sqrt (22 - 2 * Real.sqrt 85) := by
  have h85 : Real.sqrt 85 ^ 2 = 85 := Real.sq_sqrt (by norm_num)
  have hpos85 : 0 ≤ Real.sqrt 85 := Real.sqrt_nonneg 85
  have hfac : ((workedB ℝ)ᴴ * workedB ℝ).charpoly =
      (Polynomial.X - Polynomial.C (22 + 2 * Real.sqrt 85)) *
        (Polynomial.X - Polynomial.C (22 - 2 * Real.sqrt 85)) := by
    rw [workedB_gram_charpoly, ← quad_factor_eq]
    have h1 : (22 + 2 * Real.sqrt 85) + (22 - 2 * Real.sqrt 85) = 44 := by ring
    have h2 : (22 + 2 * Real.sqrt 85) * (22 - 2 * Real.sqrt 85) = 144 := by nlinarith
    rw [h1, h2]
  exact singularValues_fin_two_of_gram_charpoly (workedB ℝ) (by linarith) hfac

/-- Exact closed-form singular values of `workedC ℝ`: `√((49 + 5√73)/2)` and
`√((49 - 5√73)/2)`. -/
theorem workedC_singularValues :
    (workedC ℝ).toEuclideanLin.singularValues 0 = Real.sqrt ((49 + 5 * Real.sqrt 73) / 2) ∧
    (workedC ℝ).toEuclideanLin.singularValues 1 = Real.sqrt ((49 - 5 * Real.sqrt 73) / 2) := by
  have h73 : Real.sqrt 73 ^ 2 = 73 := Real.sq_sqrt (by norm_num)
  have hpos73 : 0 ≤ Real.sqrt 73 := Real.sqrt_nonneg 73
  have hfac : ((workedC ℝ)ᴴ * workedC ℝ).charpoly =
      (Polynomial.X - Polynomial.C ((49 + 5 * Real.sqrt 73) / 2)) *
        (Polynomial.X - Polynomial.C ((49 - 5 * Real.sqrt 73) / 2)) := by
    rw [workedC_gram_charpoly, ← quad_factor_eq]
    have h1 : (49 + 5 * Real.sqrt 73) / 2 + (49 - 5 * Real.sqrt 73) / 2 = 49 := by ring
    have h2 : ((49 + 5 * Real.sqrt 73) / 2) * ((49 - 5 * Real.sqrt 73) / 2) = 144 := by nlinarith
    rw [h1, h2]
  exact singularValues_fin_two_of_gram_charpoly (workedC ℝ) (by linarith) hfac

/-- The singular-value products of both reduced matrices `workedB ℝ` and `workedC ℝ` equal their
common absolute determinant `12`. -/
theorem worked_singularValues_prod_eq_det :
    (workedB ℝ).toEuclideanLin.singularValues 0 *
      (workedB ℝ).toEuclideanLin.singularValues 1 = 12 ∧
    (workedC ℝ).toEuclideanLin.singularValues 0 *
      (workedC ℝ).toEuclideanLin.singularValues 1 = 12 ∧
    |(workedB ℝ).det| = 12 ∧
    |(workedC ℝ).det| = 12 := by
  obtain ⟨hB0, hB1⟩ := workedB_singularValues
  obtain ⟨hC0, hC1⟩ := workedC_singularValues
  have h85 : Real.sqrt 85 ^ 2 = 85 := Real.sq_sqrt (by norm_num)
  have h73 : Real.sqrt 73 ^ 2 = 73 := Real.sq_sqrt (by norm_num)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hB0, hB1, ← Real.sqrt_mul (by positivity)]
    have h : (22 + 2 * Real.sqrt 85) * (22 - 2 * Real.sqrt 85) = 12 ^ 2 := by nlinarith
    rw [h, Real.sqrt_sq (by norm_num)]
  · rw [hC0, hC1, ← Real.sqrt_mul (by positivity)]
    have h : (49 + 5 * Real.sqrt 73) / 2 * ((49 - 5 * Real.sqrt 73) / 2) = 12 ^ 2 := by nlinarith
    rw [h, Real.sqrt_sq (by norm_num)]
  · rw [workedB_def, Matrix.det_fin_two]; norm_num
  · rw [workedC_def, Matrix.det_fin_two]; norm_num

private lemma lt_sqrt_of_sq_lt {a b : ℝ} (ha : 0 ≤ a) (hab : a ^ 2 < b) : a < Real.sqrt b := by
  rw [← Real.sqrt_sq ha]
  exact Real.sqrt_lt_sqrt (sq_nonneg a) hab

/-- Numerical enclosures matching the reported singular values and condition numbers of the worked
example (`A`: `6.194, 2.373, 0`; `B`: `6.359, 1.887`, `κ(B) ≈ 3.370`; `C`: `6.772, 1.772`,
`κ(C) ≈ 3.822`). -/
theorem worked_singularValues_bounds :
    6.194 < (workedA ℝ).toEuclideanLin.singularValues 0 ∧
    (workedA ℝ).toEuclideanLin.singularValues 0 < 6.1945 ∧
    2.3725 < (workedA ℝ).toEuclideanLin.singularValues 1 ∧
    (workedA ℝ).toEuclideanLin.singularValues 1 < 2.373 ∧
    6.359 < (workedB ℝ).toEuclideanLin.singularValues 0 ∧
    (workedB ℝ).toEuclideanLin.singularValues 0 < 6.3595 ∧
    1.887 < (workedB ℝ).toEuclideanLin.singularValues 1 ∧
    (workedB ℝ).toEuclideanLin.singularValues 1 < 1.8875 ∧
    3.369 < (workedB ℝ).toEuclideanLin.singularValues 0 /
      (workedB ℝ).toEuclideanLin.singularValues 1 ∧
    (workedB ℝ).toEuclideanLin.singularValues 0 /
      (workedB ℝ).toEuclideanLin.singularValues 1 < 3.371 ∧
    3.369 < (workedB ℝ).l2CondNumber ∧
    (workedB ℝ).l2CondNumber < 3.371 ∧
    6.772 < (workedC ℝ).toEuclideanLin.singularValues 0 ∧
    (workedC ℝ).toEuclideanLin.singularValues 0 < 6.7725 ∧
    1.772 < (workedC ℝ).toEuclideanLin.singularValues 1 ∧
    (workedC ℝ).toEuclideanLin.singularValues 1 < 1.7725 ∧
    3.821 < (workedC ℝ).toEuclideanLin.singularValues 0 /
      (workedC ℝ).toEuclideanLin.singularValues 1 ∧
    (workedC ℝ).toEuclideanLin.singularValues 0 /
      (workedC ℝ).toEuclideanLin.singularValues 1 < 3.823 ∧
    3.821 < (workedC ℝ).l2CondNumber ∧
    (workedC ℝ).l2CondNumber < 3.823 := by
  obtain ⟨hA0, hA1, _⟩ := workedA_singularValues
  obtain ⟨hB0, hB1⟩ := workedB_singularValues
  obtain ⟨hC0, hC1⟩ := workedC_singularValues
  obtain ⟨hBprod, hCprod, hBdet, hCdet⟩ := worked_singularValues_prod_eq_det
  have hBunit : IsUnit (workedB ℝ) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr fun h ↦ by simp [h] at hBdet)
  have hCunit : IsUnit (workedC ℝ) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr fun h ↦ by simp [h] at hCdet)
  have hBcond : (workedB ℝ).l2CondNumber =
      (workedB ℝ).toEuclideanLin.singularValues 0 / (workedB ℝ).toEuclideanLin.singularValues 1 :=
    Matrix.l2CondNumber_eq_div_singularValues hBunit
  have hCcond : (workedC ℝ).l2CondNumber =
      (workedC ℝ).toEuclideanLin.singularValues 0 / (workedC ℝ).toEuclideanLin.singularValues 1 :=
    Matrix.l2CondNumber_eq_div_singularValues hCunit
  have h73sq : Real.sqrt 73 ^ 2 = 73 := Real.sq_sqrt (by norm_num)
  have h67lo : (8.1853 : ℝ) < Real.sqrt 67 := lt_sqrt_of_sq_lt (by norm_num) (by norm_num)
  have h67hi : Real.sqrt 67 < 8.1854 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have h85lo : (9.2195 : ℝ) < Real.sqrt 85 := lt_sqrt_of_sq_lt (by norm_num) (by norm_num)
  have h85hi : Real.sqrt 85 < 9.2196 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have h73lo : (8.544 : ℝ) < Real.sqrt 73 := lt_sqrt_of_sq_lt (by norm_num) (by norm_num)
  have h73hi : Real.sqrt 73 < 8.545 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have hC0' : (workedC ℝ).toEuclideanLin.singularValues 0 = (Real.sqrt 73 + 5) / 2 := by
    rw [hC0, ← (by nlinarith : ((Real.sqrt 73 + 5) / 2) ^ 2 = (49 + 5 * Real.sqrt 73) / 2),
      Real.sqrt_sq (by linarith)]
  have hC1' : (workedC ℝ).toEuclideanLin.singularValues 1 = (Real.sqrt 73 - 5) / 2 := by
    rw [hC1, ← (by nlinarith : ((Real.sqrt 73 - 5) / 2) ^ 2 = (49 - 5 * Real.sqrt 73) / 2),
      Real.sqrt_sq (by linarith)]
  have hBdiv : (workedB ℝ).toEuclideanLin.singularValues 0 /
      (workedB ℝ).toEuclideanLin.singularValues 1 = (11 + Real.sqrt 85) / 6 := by
    have h0 : 0 < (workedB ℝ).toEuclideanLin.singularValues 0 :=
      hB0 ▸ Real.sqrt_pos.mpr (by linarith)
    have h1 : 0 < (workedB ℝ).toEuclideanLin.singularValues 1 :=
      hB1 ▸ Real.sqrt_pos.mpr (by linarith)
    have hsq : (workedB ℝ).toEuclideanLin.singularValues 0 ^ 2 = 22 + 2 * Real.sqrt 85 := by
      rw [hB0, Real.sq_sqrt (by linarith)]
    rw [div_eq_iff h1.ne']
    exact mul_left_cancel₀ h0.ne' (by linear_combination hsq - (11 + Real.sqrt 85) / 6 * hBprod)
  have hCdiv : (workedC ℝ).toEuclideanLin.singularValues 0 /
      (workedC ℝ).toEuclideanLin.singularValues 1 = (49 + 5 * Real.sqrt 73) / 24 := by
    have h0 : 0 < (workedC ℝ).toEuclideanLin.singularValues 0 := by rw [hC0']; linarith
    have h1 : 0 < (workedC ℝ).toEuclideanLin.singularValues 1 := by rw [hC1']; linarith
    have hsq : (workedC ℝ).toEuclideanLin.singularValues 0 ^ 2 = (49 + 5 * Real.sqrt 73) / 2 := by
      rw [hC0, Real.sq_sqrt (by linarith)]
    rw [div_eq_iff h1.ne']
    exact mul_left_cancel₀ h0.ne'
      (by linear_combination hsq - (49 + 5 * Real.sqrt 73) / 24 * hCprod)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hA0]; exact lt_sqrt_of_sq_lt (by norm_num) (by linarith)
  · rw [hA0]; exact (Real.sqrt_lt' (by norm_num)).mpr (by linarith)
  · rw [hA1]; exact lt_sqrt_of_sq_lt (by norm_num) (by linarith)
  · rw [hA1]; exact (Real.sqrt_lt' (by norm_num)).mpr (by linarith)
  · rw [hB0]; exact lt_sqrt_of_sq_lt (by norm_num) (by linarith)
  · rw [hB0]; exact (Real.sqrt_lt' (by norm_num)).mpr (by linarith)
  · rw [hB1]; exact lt_sqrt_of_sq_lt (by norm_num) (by linarith)
  · rw [hB1]; exact (Real.sqrt_lt' (by norm_num)).mpr (by linarith)
  · rw [hBdiv]; linarith
  · rw [hBdiv]; linarith
  · rw [hBcond, hBdiv]; linarith
  · rw [hBcond, hBdiv]; linarith
  · rw [hC0']; linarith
  · rw [hC0']; linarith
  · rw [hC1']; linarith
  · rw [hC1']; linarith
  · rw [hCdiv]; linarith
  · rw [hCdiv]; linarith
  · rw [hCcond, hCdiv]; linarith
  · rw [hCcond, hCdiv]; linarith

/-- Although `workedA ℝ`, `workedB ℝ`, and `workedC ℝ` share the nonzero eigenvalues `-2` and `-6`,
their top singular values and second singular values are pairwise distinct
(`σ₀(A) < σ₀(B) < σ₀(C)` and `σ₁(C) < σ₁(B) < σ₁(A)`), and `workedC ℝ` is strictly worse
conditioned than `workedB ℝ` (`κ₂(B) < κ₂(C)`). -/
theorem worked_singularValues_distinct_and_cond_lt :
    (workedA ℝ).toEuclideanLin.singularValues 0 < (workedB ℝ).toEuclideanLin.singularValues 0 ∧
    (workedB ℝ).toEuclideanLin.singularValues 0 < (workedC ℝ).toEuclideanLin.singularValues 0 ∧
    (workedC ℝ).toEuclideanLin.singularValues 1 < (workedB ℝ).toEuclideanLin.singularValues 1 ∧
    (workedB ℝ).toEuclideanLin.singularValues 1 < (workedA ℝ).toEuclideanLin.singularValues 1 ∧
    (workedB ℝ).toEuclideanLin.singularValues 0 / (workedB ℝ).toEuclideanLin.singularValues 1 <
      (workedC ℝ).toEuclideanLin.singularValues 0 /
        (workedC ℝ).toEuclideanLin.singularValues 1 ∧
    (workedB ℝ).l2CondNumber < (workedC ℝ).l2CondNumber := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10,
      hb1, hb2, h11, h12, h13, h14, h15, h16, hc1, hc2⟩ :=
    worked_singularValues_bounds
  exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩

end WorkedExampleSingularValues

/-! ### Determinant–Singular-Value Product and Condition-Number Separation -/

section DeterminantAndConditioning

/-- For every square matrix `M : Matrix n n 𝕜` over `[RCLike 𝕜]`, the product of its singular values
equals the modulus `‖M.det‖` of its determinant. -/
theorem prod_singularValues_eq_norm_det {n 𝕜 : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    (M : Matrix n n 𝕜) :
    ∏ i : Fin (Fintype.card n), M.toEuclideanLin.singularValues i = ‖M.det‖ := by
  let T := M.toEuclideanLin
  have hn : Module.finrank 𝕜 (EuclideanSpace 𝕜 n) = Fintype.card n := finrank_euclideanSpace
  have hdet_sym := T.isSymmetric_adjoint_comp_self.det_eq_prod_eigenvalues hn
  have hcomp : LinearMap.adjoint T ∘ₗ T = (Mᴴ * M).toEuclideanLin := by
    rw [toEuclideanLin_mul, Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
  have hdet_lhs : (LinearMap.adjoint T ∘ₗ T).det = star M.det * M.det := by
    rw [hcomp, Matrix.toEuclideanLin_eq_toLin_orthonormal, LinearMap.det_toLin, Matrix.det_mul,
      Matrix.det_conjTranspose]
  have hprod_eig :
      ∏ i : Fin (Fintype.card n),
        (T.isSymmetric_adjoint_comp_self.eigenvalues hn i : 𝕜) =
      (((∏ i : Fin (Fintype.card n), T.singularValues i) ^ 2 : ℝ) : 𝕜) := by
    have heach (i : Fin (Fintype.card n)) :
        (T.isSymmetric_adjoint_comp_self.eigenvalues hn i : 𝕜) =
          ((T.singularValues i ^ 2 : ℝ) : 𝕜) := by
      congr 1
      exact (T.sq_singularValues_fin hn i).symm
    simp_rw [heach, ← RCLike.ofReal_prod, Finset.prod_pow]
  have hK : star M.det * M.det =
      (((∏ i : Fin (Fintype.card n), T.singularValues i) ^ 2 : ℝ) : 𝕜) := by
    rw [← hdet_lhs, hdet_sym, hprod_eig]
  have hnorm_eq := congrArg norm hK
  have hprod_nn : 0 ≤ ∏ i : Fin (Fintype.card n), T.singularValues i :=
    Finset.prod_nonneg fun i _ ↦ T.singularValues_nonneg i
  have hsq : (∏ i : Fin (Fintype.card n), T.singularValues i) ^ 2 = ‖M.det‖ ^ 2 := by
    have hL : ‖star M.det * M.det‖ = ‖M.det‖ ^ 2 := by
      rw [norm_mul, norm_star, sq]
    have hR : ‖(((∏ i : Fin (Fintype.card n), T.singularValues i) ^ 2 : ℝ) : 𝕜)‖ =
        (∏ i : Fin (Fintype.card n), T.singularValues i) ^ 2 := by
      rw [RCLike.norm_ofReal, abs_of_nonneg (sq_nonneg _)]
    rw [hL, hR] at hnorm_eq
    exact hnorm_eq.symm
  exact (sq_eq_sq₀ hprod_nn (norm_nonneg _)).mp hsq

/-- Square products `X * Y` and `Y * X` always have the same determinant and therefore the same
product of singular values, equal to `‖(X * Y).det‖`. -/
theorem mul_comm_det_and_prod_singularValues {n 𝕜 : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    (X Y : Matrix n n 𝕜) :
    (X * Y).det = (Y * X).det ∧
    (∏ i : Fin (Fintype.card n), (X * Y).toEuclideanLin.singularValues i) =
      (∏ i : Fin (Fintype.card n), (Y * X).toEuclideanLin.singularValues i) ∧
    (∏ i : Fin (Fintype.card n), (X * Y).toEuclideanLin.singularValues i) = ‖(X * Y).det‖ := by
  have hdet : (X * Y).det = (Y * X).det := Matrix.det_mul_comm X Y
  have hXY := prod_singularValues_eq_norm_det (X * Y)
  have hYX := prod_singularValues_eq_norm_det (Y * X)
  exact ⟨hdet, by rw [hXY, hYX, hdet], hXY⟩

/-- First `2 × 2` shear factor used to separate the condition numbers of `X * Y` and `Y * X`. -/
def condSepX : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![1, 10], ![0, 1]]

/-- Definitional matrix entries of `condSepX`. -/
theorem condSepX_def : condSepX = Matrix.of ![![1, 10], ![0, 1]] := by rfl

/-- Second `2 × 2` scaling factor used to separate the condition numbers of `X * Y` and `Y * X`. -/
def condSepY : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![1, 0], ![0, 10]]

/-- Definitional matrix entries of `condSepY`. -/
theorem condSepY_def : condSepY = Matrix.of ![![1, 0], ![0, 10]] := by rfl

private lemma condNumber_bounds_fin_two (M : Matrix (Fin 2) (Fin 2) ℝ) (hdet : M.det ≠ 0) :
    0 < M.toEuclideanLin.singularValues 1 ∧
    (Mᴴ * M).trace / |M.det| - 1 ≤
      M.toEuclideanLin.singularValues 0 / M.toEuclideanLin.singularValues 1 ∧
    M.toEuclideanLin.singularValues 0 / M.toEuclideanLin.singularValues 1 ≤
      (Mᴴ * M).trace / |M.det| := by
  set s₀ := M.toEuclideanLin.singularValues 0
  set s₁ := M.toEuclideanLin.singularValues 1
  have hprod : s₀ * s₁ = |M.det| := by
    have h : ∏ i : Fin 2, M.toEuclideanLin.singularValues i = ‖M.det‖ :=
      prod_singularValues_eq_norm_det M
    rw [Fin.prod_univ_two, Real.norm_eq_abs] at h
    exact h
  have hdet_pos : 0 < |M.det| := abs_pos.mpr hdet
  have hs₁_nn : 0 ≤ s₁ := M.toEuclideanLin.singularValues_nonneg 1
  have hs₁_pos : 0 < s₁ := by
    by_contra hle
    have hs₁_zero : s₁ = 0 := le_antisymm (not_lt.mp hle) hs₁_nn
    rw [hs₁_zero, mul_zero] at hprod
    linarith
  have hs₀_pos : 0 < s₀ := lt_of_lt_of_le hs₁_pos
    (M.toEuclideanLin.singularValues_antitone (by decide : (0 : ℕ) ≤ 1))
  have htr : s₀ ^ 2 + s₁ ^ 2 = (Mᴴ * M).trace := by
    have h1 := gram_charpoly_fin_two M
    have h2 := Matrix.charpoly_fin_two (Mᴴ * M)
    have heq := h1.symm.trans h2
    have hcoeff := congrArg (fun p : ℝ[X] ↦ p.coeff 1) heq
    have hL : ((Polynomial.X - Polynomial.C (s₀ ^ 2)) *
        (Polynomial.X - Polynomial.C (s₁ ^ 2))).coeff 1 = -(s₀ ^ 2 + s₁ ^ 2) := by
      have hexp : (Polynomial.X - Polynomial.C (s₀ ^ 2)) *
          (Polynomial.X - Polynomial.C (s₁ ^ 2)) =
          Polynomial.X ^ 2 + Polynomial.C (-(s₀ ^ 2 + s₁ ^ 2)) * Polynomial.X +
            Polynomial.C (s₀ ^ 2 * s₁ ^ 2) := by
        simp only [map_neg, map_add, map_mul]; ring
      rw [hexp, Polynomial.coeff_add, Polynomial.coeff_add, Polynomial.coeff_X_pow,
        Polynomial.coeff_C_mul_X, Polynomial.coeff_C]
      norm_num
    have hR : (Polynomial.X ^ 2 - Polynomial.C (Mᴴ * M).trace * Polynomial.X +
        Polynomial.C (Mᴴ * M).det).coeff 1 = -(Mᴴ * M).trace := by
      rw [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_X_pow,
        Polynomial.coeff_C_mul_X, Polynomial.coeff_C]
      norm_num
    change ((Polynomial.X - Polynomial.C (s₀ ^ 2)) *
      (Polynomial.X - Polynomial.C (s₁ ^ 2))).coeff 1 =
      (Polynomial.X ^ 2 - Polynomial.C (Mᴴ * M).trace * Polynomial.X +
        Polynomial.C (Mᴴ * M).det).coeff 1 at hcoeff
    rw [hL, hR] at hcoeff
    linarith
  have hsum_ratio : s₀ / s₁ + s₁ / s₀ = (Mᴴ * M).trace / |M.det| := by
    rw [← htr, ← hprod]
    field_simp [hs₀_pos.ne', hs₁_pos.ne']
  have hsmall_pos : 0 < s₁ / s₀ := div_pos hs₁_pos hs₀_pos
  have hsmall_le : s₁ / s₀ ≤ 1 := (div_le_one hs₀_pos).mpr
    (M.toEuclideanLin.singularValues_antitone (by decide : (0 : ℕ) ≤ 1))
  exact ⟨hs₁_pos, by linarith, by linarith⟩

/-- Explicit `2 × 2` pair `(condSepX, condSepY)` whose products `X * Y` and `Y * X` are both
invertible and share the exact same characteristic polynomial `(X - 1)(X - 10)` and determinant
`10`, while the 2-norm condition number `Matrix.l2CondNumber` of `X * Y` is at least `10` times
that of `Y * X`. -/
theorem condNumber_separation_mul_comm :
    (condSepX * condSepY).charpoly = (condSepY * condSepX).charpoly ∧
    IsUnit (condSepX * condSepY) ∧
    IsUnit (condSepY * condSepX) ∧
    0 < (condSepX * condSepY).toEuclideanLin.singularValues 1 ∧
    0 < (condSepY * condSepX).toEuclideanLin.singularValues 1 ∧
    (condSepX * condSepY).toEuclideanLin.singularValues 0 /
        (condSepX * condSepY).toEuclideanLin.singularValues 1 ≥
      10 * ((condSepY * condSepX).toEuclideanLin.singularValues 0 /
        (condSepY * condSepX).toEuclideanLin.singularValues 1) ∧
    (condSepX * condSepY).l2CondNumber ≥ 10 * (condSepY * condSepX).l2CondNumber := by
  have hXY : condSepX * condSepY = Matrix.of ![![1, 100], ![0, 10]] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [condSepX, condSepY, Matrix.mul_apply, Fin.sum_univ_two]; norm_num
  have hYX : condSepY * condSepX = Matrix.of ![![1, 10], ![0, 10]] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [condSepX, condSepY, Matrix.mul_apply, Fin.sum_univ_two]
  have hdetXY : (condSepX * condSepY).det = 10 := by
    rw [hXY, Matrix.det_fin_two]; norm_num
  have hdetYX : (condSepY * condSepX).det = 10 := by
    rw [hYX, Matrix.det_fin_two]; norm_num
  have htrXY : ((condSepX * condSepY)ᴴ * (condSepX * condSepY)).trace = 10101 := by
    rw [hXY]
    simp [Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two]
    norm_num
  have htrYX : ((condSepY * condSepX)ᴴ * (condSepY * condSepX)).trace = 201 := by
    rw [hYX]
    simp [Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two]
    norm_num
  have huXY : IsUnit (condSepX * condSepY) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr
      (by rw [hdetXY]; exact isUnit_iff_ne_zero.mpr (by norm_num))
  have huYX : IsUnit (condSepY * condSepX) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr
      (by rw [hdetYX]; exact isUnit_iff_ne_zero.mpr (by norm_num))
  obtain ⟨hposXY, hloXY, _⟩ :=
    condNumber_bounds_fin_two (condSepX * condSepY) (by rw [hdetXY]; norm_num)
  obtain ⟨hposYX, _, hhiYX⟩ :=
    condNumber_bounds_fin_two (condSepY * condSepX) (by rw [hdetYX]; norm_num)
  rw [htrXY, hdetXY, abs_of_pos (by norm_num : (0 : ℝ) < 10)] at hloXY
  rw [htrYX, hdetYX, abs_of_pos (by norm_num : (0 : ℝ) < 10)] at hhiYX
  have hratio : (condSepX * condSepY).toEuclideanLin.singularValues 0 /
      (condSepX * condSepY).toEuclideanLin.singularValues 1 ≥
      10 * ((condSepY * condSepX).toEuclideanLin.singularValues 0 /
        (condSepY * condSepX).toEuclideanLin.singularValues 1) := by linarith
  have hcond : (condSepX * condSepY).l2CondNumber ≥ 10 * (condSepY * condSepX).l2CondNumber := by
    rw [Matrix.l2CondNumber_eq_div_singularValues huXY,
      Matrix.l2CondNumber_eq_div_singularValues huYX]
    exact hratio
  exact ⟨Matrix.charpoly_mul_comm condSepX condSepY, huXY, huYX, hposXY, hposYX, hratio, hcond⟩

/-- Existence of invertible `2 × 2` real matrices `X` and `Y` whose products `X * Y` and `Y * X`
have the same characteristic polynomial (hence identical eigenvalues) while their 2-norm condition
numbers (`Matrix.l2CondNumber`) differ by a factor of at least `10`. -/
theorem exists_mul_comm_condNumber_ratio_ge_ten :
    ∃ X Y : Matrix (Fin 2) (Fin 2) ℝ,
      (X * Y).charpoly = (Y * X).charpoly ∧
      IsUnit (X * Y) ∧
      IsUnit (Y * X) ∧
      (X * Y).toEuclideanLin.singularValues 0 / (X * Y).toEuclideanLin.singularValues 1 ≥
        10 * ((Y * X).toEuclideanLin.singularValues 0 /
          (Y * X).toEuclideanLin.singularValues 1) ∧
      (X * Y).l2CondNumber ≥ 10 * (Y * X).l2CondNumber := by
  obtain ⟨hcp, hu1, hu2, _, _, hratio, hcond⟩ := condNumber_separation_mul_comm
  exact ⟨condSepX, condSepY, hcp, hu1, hu2, hratio, hcond⟩

end DeterminantAndConditioning

end Papers.arxiv_2608_00367
