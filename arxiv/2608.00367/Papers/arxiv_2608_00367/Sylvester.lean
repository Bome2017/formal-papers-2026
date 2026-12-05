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

public import PaperLib.LinearAlgebra.JordanNormalForm.Basic
public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.SchurComplement

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Preliminaries and Sylvester's Theorem for Rectangular Products

This module formalizes the linear-algebra preliminaries and Sylvester's determinant and spectral
theorems for rectangular matrix products from `arXiv:2608.00367v1`:

* Basic rank bounds and range / null-space inclusions for products and three-factor products
  `A = T * S * W`.
* Both Schur-complement block determinant formulas.
* Sylvester's determinant identity `det (1 + X * Y) = det (1 + Y * X)` proved both via the
  Schur-complement block matrix `K = fromBlocks 1 X (-Y) 1` and directly via unit-determinant
  block-triangular elimination.
* The rectangular characteristic-polynomial relation
  `det (λ • 1 - X * Y) = λ ^ (m - n) * det (λ • 1 - Y * X)` (for `m ≥ n`) and the exact
  agreement of nonzero eigenvalues with algebraic multiplicities.
* Eigenvector transfer and explicit inverse linear isomorphisms between nonzero eigenspaces
  (and generalized eigenspaces of every order) of `Y * X` and `X * Y`.
* The `2 × 2` nilpotent counterexample demonstrating that `X * Y` and `Y * X` can have different
  zero-eigenvalue Jordan structure and fail to be similar.

## Main declarations

* `rank_mul_le_min`, `rank_threeFactor_le_card`, `rank_threeFactor_le_min`,
  `range_threeFactor_le`, `ker_le_ker_threeFactor`.
* `det_fromBlocks_of_isUnit_topLeft`, `det_fromBlocks_of_isUnit_bottomRight`.
* `sylvester_determinant_identity`, `sylvester_determinant_identity_via_block_elim`.
* `rectangular_charpoly`, `rectangular_det_sub_eq`, `rootMultiplicity_mul_comm_of_ne_zero`,
  `rootMultiplicity_mul_comm_zero`.
* `eigenvector_transfer_right`, `eigenvector_transfer_left`, `eigenspaceMulEquiv`,
  `genEigenspaceMulEquiv`.
* `nilpotentExX`, `nilpotentExY`, `nilpotentEx_mul_eq`, `nilpotentEx_rev_eq_zero`,
  `nilpotentEx_not_similar`.

## Source correspondence

- `hyman2026sylvester.tex` (`arXiv:2608.00367v1`):
  - `\label{eq:rank-product}`, `\label{ex:dimensions-rank}`:
    `rank_mul_le_min`, `rank_threeFactor_le_card`, `rank_threeFactor_le_min`,
    `range_threeFactor_le`, `ker_le_ker_threeFactor`.
  - `\label{eq:schur-P}`, `\label{eq:schur-S}`:
    `det_fromBlocks_of_isUnit_topLeft`, `det_fromBlocks_of_isUnit_bottomRight`.
  - `\label{thm:sylvester-determinant}`, `\label{ex:block-proof}`:
    `sylvesterBlock`, `sylvester_determinant_identity`,
    `sylvester_determinant_identity_via_block_elim`.
  - `\label{cor:rectangular-characteristic}`, `\label{eq:rectangular-characteristic}`:
    `rectangular_charpoly`, `rectangular_det_sub_eq`, `rootMultiplicity_mul_comm_of_ne_zero`,
    `rootMultiplicity_mul_comm_zero`.
  - `\label{prop:eigenvector-transfer}`, §13.1:
    `eigenvector_transfer_right`, `eigenvector_transfer_left`, `eigenspaceMulEquiv`,
    `genEigenspaceMulEquiv`.
  - Example 3.5 (Different null structures):
    `nilpotentExX`, `nilpotentExY`, `nilpotentEx_mul_eq`, `nilpotentEx_rev_eq_zero`,
    `nilpotentEx_nonzero_nilpotent`, `nilpotentEx_charpoly`, `nilpotentEx_not_similar`.

## Formalization Notes

None.
-/

public section

open Matrix Polynomial

namespace Papers.arxiv_2608_00367

/-! ### Range, Null Space, and Rank Preliminaries -/

section RankAndSubspaces

variable {l m n 𝕜 : Type*}

/-- The rank of a matrix product is bounded by the minimum of the ranks of its factors. -/
theorem rank_mul_le_min [Field 𝕜] [Fintype m] [Fintype n]
    (X : Matrix l m 𝕜) (Y : Matrix m n 𝕜) :
    (X * Y).rank ≤ min X.rank Y.rank :=
  le_min (Matrix.rank_mul_le_left X Y) (Matrix.rank_mul_le_right X Y)

/-- Any three-factor product `T * S * W` passing through an `n`-dimensional intermediate space
has rank at most the intermediate dimension `Fintype.card n`. -/
theorem rank_threeFactor_le_card [Field 𝕜] [Fintype m] [Fintype n]
    (T : Matrix m n 𝕜) (S : Matrix n n 𝕜) (W : Matrix n m 𝕜) :
    (T * S * W).rank ≤ Fintype.card n := by
  calc
    (T * S * W).rank ≤ (T * S).rank := Matrix.rank_mul_le_left (T * S) W
    _ ≤ T.rank := Matrix.rank_mul_le_left T S
    _ ≤ Fintype.card n := Matrix.rank_le_card_width T

/-- Refined rank bound: the rank of `T * S * W` cannot exceed the rank of any of its three
factors. -/
theorem rank_threeFactor_le_min [Field 𝕜] [Fintype m] [Fintype n]
    (T : Matrix m n 𝕜) (S : Matrix n n 𝕜) (W : Matrix n m 𝕜) :
    (T * S * W).rank ≤ min T.rank (min S.rank W.rank) := by
  refine le_min ?_ (le_min ?_ ?_)
  · exact (Matrix.rank_mul_le_left (T * S) W).trans (Matrix.rank_mul_le_left T S)
  · exact (Matrix.rank_mul_le_left (T * S) W).trans (Matrix.rank_mul_le_right T S)
  · exact Matrix.rank_mul_le_right (T * S) W

/-- Every output of `T * S * W` lies in the column space `range (T.mulVecLin)`. -/
theorem range_threeFactor_le [CommRing 𝕜] [Fintype m] [Fintype n]
    (T : Matrix m n 𝕜) (S : Matrix n n 𝕜) (W : Matrix n m 𝕜) :
    LinearMap.range (T * S * W).mulVecLin ≤ LinearMap.range T.mulVecLin := by
  rintro _ ⟨x, rfl⟩
  refine ⟨S *ᵥ (W *ᵥ x), ?_⟩
  simp [Matrix.mulVec_mulVec]

/-- Every vector in the null space of `W` is annihilated by `T * S * W`. -/
theorem ker_le_ker_threeFactor [CommRing 𝕜] [Fintype m] [Fintype n]
    (T : Matrix m n 𝕜) (S : Matrix n n 𝕜) (W : Matrix n m 𝕜) :
    LinearMap.ker W.mulVecLin ≤ LinearMap.ker (T * S * W).mulVecLin := by
  intro x hx
  rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hx ⊢
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hx, Matrix.mulVec_zero, Matrix.mulVec_zero]

end RankAndSubspaces

/-! ### Schur Complements -/

section SchurComplements

variable {m n R : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n] [CommRing R]

/-- Block determinant formula via the Schur complement of an invertible upper-left block `P`. -/
theorem det_fromBlocks_of_isUnit_topLeft (P : Matrix m m R) (Q : Matrix m n R)
    (Rm : Matrix n m R) (S : Matrix n n R) (hP : IsUnit P) :
    (Matrix.fromBlocks P Q Rm S).det = P.det * (S - Rm * P⁻¹ * Q).det := by
  have hPdet : IsUnit P.det := (Matrix.isUnit_iff_isUnit_det P).mp hP
  let : Invertible P := Matrix.invertibleOfIsUnitDet P hPdet
  simpa [Matrix.invOf_eq_nonsing_inv] using Matrix.det_fromBlocks₁₁ P Q Rm S

/-- Block determinant formula via the Schur complement of an invertible lower-right block `S`. -/
theorem det_fromBlocks_of_isUnit_bottomRight (P : Matrix m m R) (Q : Matrix m n R)
    (Rm : Matrix n m R) (S : Matrix n n R) (hS : IsUnit S) :
    (Matrix.fromBlocks P Q Rm S).det = S.det * (P - Q * S⁻¹ * Rm).det := by
  have hSdet : IsUnit S.det := (Matrix.isUnit_iff_isUnit_det S).mp hS
  let : Invertible S := Matrix.invertibleOfIsUnitDet S hSdet
  simpa [Matrix.invOf_eq_nonsing_inv] using Matrix.det_fromBlocks₂₂ P Q Rm S

end SchurComplements

/-! ### Sylvester's Determinant Identity and Block Elimination -/

section SylvesterBlockDef

variable {m n R : Type*} [DecidableEq m] [DecidableEq n] [CommRing R]

/-- The block matrix `K = [[I_m, X], [-Y, I_n]]` used in the Schur-complement and block-elimination
proofs of Sylvester's determinant identity. -/
def sylvesterBlock (X : Matrix m n R) (Y : Matrix n m R) :
    Matrix (m ⊕ n) (m ⊕ n) R :=
  Matrix.fromBlocks (1 : Matrix m m R) X (-Y) (1 : Matrix n n R)

/-- Definitional unfolding of `sylvesterBlock`. -/
theorem sylvesterBlock_def (X : Matrix m n R) (Y : Matrix n m R) :
    sylvesterBlock X Y = Matrix.fromBlocks (1 : Matrix m m R) X (-Y) (1 : Matrix n n R) := by
  rfl

end SylvesterBlockDef

section SylvesterDeterminant

variable {m n R : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n] [CommRing R]

/-- Evaluating `det (sylvesterBlock X Y)` using the upper-left identity block yields
`det (1 + Y * X)`. -/
theorem det_sylvesterBlock_topLeft (X : Matrix m n R) (Y : Matrix n m R) :
    (sylvesterBlock X Y).det = (1 + Y * X).det := by
  rw [sylvesterBlock_def, det_fromBlocks_of_isUnit_topLeft _ _ _ _ isUnit_one]
  simp [sub_eq_add_neg]

/-- Evaluating `det (sylvesterBlock X Y)` using the lower-right identity block yields
`det (1 + X * Y)`. -/
theorem det_sylvesterBlock_bottomRight (X : Matrix m n R) (Y : Matrix n m R) :
    (sylvesterBlock X Y).det = (1 + X * Y).det := by
  rw [sylvesterBlock_def, det_fromBlocks_of_isUnit_bottomRight _ _ _ _ isUnit_one]
  simp [sub_eq_add_neg]

/-- **Sylvester's determinant identity**: for rectangular matrices `X : Matrix m n R` and
`Y : Matrix n m R` over a commutative ring `R`, `det (1 + X * Y) = det (1 + Y * X)`.
Proved via the two Schur-complement evaluations of `sylvesterBlock X Y`. -/
theorem sylvester_determinant_identity (X : Matrix m n R) (Y : Matrix n m R) :
    (1 + X * Y).det = (1 + Y * X).det := by
  rw [← det_sylvesterBlock_bottomRight X Y, det_sylvesterBlock_topLeft X Y]

/-- Direct proof of Sylvester's determinant identity by multiplying `sylvesterBlock X Y` on the
right by unit-determinant block-triangular matrices, without invoking Schur-complement formulas. -/
theorem sylvester_determinant_identity_via_block_elim (X : Matrix m n R) (Y : Matrix n m R) :
    (1 + X * Y).det = (1 + Y * X).det := by
  let U : Matrix (m ⊕ n) (m ⊕ n) R :=
    Matrix.fromBlocks (1 : Matrix m m R) (-X) 0 (1 : Matrix n n R)
  let L : Matrix (m ⊕ n) (m ⊕ n) R :=
    Matrix.fromBlocks (1 : Matrix m m R) 0 Y (1 : Matrix n n R)
  have hU : U.det = 1 := by simp [U]
  have hL : L.det = 1 := by simp [L]
  have hKU : sylvesterBlock X Y * U =
      Matrix.fromBlocks (1 : Matrix m m R) 0 (-Y) (1 + Y * X) := by
    simp [sylvesterBlock_def, U, Matrix.fromBlocks_multiply, add_comm]
  have hKL : sylvesterBlock X Y * L =
      Matrix.fromBlocks (1 + X * Y) X 0 (1 : Matrix n n R) := by
    simp [sylvesterBlock_def, L, Matrix.fromBlocks_multiply]
  have hdet1 : (sylvesterBlock X Y).det = (1 + Y * X).det := by
    rw [← mul_one (sylvesterBlock X Y).det, ← hU, ← Matrix.det_mul, hKU,
      Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, one_mul]
  have hdet2 : (sylvesterBlock X Y).det = (1 + X * Y).det := by
    rw [← mul_one (sylvesterBlock X Y).det, ← hL, ← Matrix.det_mul, hKL,
      Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, mul_one]
  exact hdet2.symm.trans hdet1

end SylvesterDeterminant

/-! ### Characteristic Polynomials and Algebraic Multiplicities -/

section RectangularCharpoly

variable {m n R : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

/-- **Rectangular product characteristic-polynomial identity**: for
`Fintype.card n ≤ Fintype.card m`, the characteristic polynomials of `X * Y` and `Y * X` satisfy
`(X * Y).charpoly = X ^ (card m - card n) * (Y * X).charpoly`. -/
theorem rectangular_charpoly [CommRing R] (X : Matrix m n R) (Y : Matrix n m R)
    (hle : Fintype.card n ≤ Fintype.card m) :
    (X * Y).charpoly = Polynomial.X ^ (Fintype.card m - Fintype.card n) * (Y * X).charpoly :=
  Matrix.charpoly_mul_comm_of_le X Y hle

/-- Scalar determinant form of the rectangular product identity: for every `lam : R` and
`Fintype.card n ≤ Fintype.card m`,
`det (lam • 1 - X * Y) = lam ^ (card m - card n) * det (lam • 1 - Y * X)`. -/
theorem rectangular_det_sub_eq [CommRing R] (X : Matrix m n R) (Y : Matrix n m R)
    (hle : Fintype.card n ≤ Fintype.card m) (lam : R) :
    (lam • (1 : Matrix m m R) - X * Y).det =
      lam ^ (Fintype.card m - Fintype.card n) * (lam • (1 : Matrix n n R) - Y * X).det := by
  have heval := congrArg (Polynomial.eval lam) (rectangular_charpoly X Y hle)
  simpa [Matrix.eval_charpoly, Matrix.scalar_apply, smul_one_eq_diagonal] using heval

/-- For a field `R` and nonzero scalar `lam`, Sylvester's determinant identity directly gives the
scalar characteristic-determinant relation via factoring `lam` out of both determinants. -/
theorem rectangular_det_sub_eq_of_ne_zero [Field R] (X : Matrix m n R) (Y : Matrix n m R)
    (hle : Fintype.card n ≤ Fintype.card m) {lam : R} (hlam : lam ≠ 0) :
    (lam • (1 : Matrix m m R) - X * Y).det =
      lam ^ (Fintype.card m - Fintype.card n) * (lam • (1 : Matrix n n R) - Y * X).det := by
  have h1 : lam • (1 : Matrix m m R) - X * Y = lam • (1 + (-lam⁻¹ • X) * Y) := by
    rw [smul_add, Matrix.smul_mul, smul_smul, mul_neg, mul_inv_cancel₀ hlam,
      neg_one_smul, sub_eq_add_neg]
  have h2 : lam • (1 : Matrix n n R) - Y * X = lam • (1 + Y * (-lam⁻¹ • X)) := by
    rw [smul_add, Matrix.mul_smul, smul_smul, mul_neg, mul_inv_cancel₀ hlam,
      neg_one_smul, sub_eq_add_neg]
  rw [h1, h2, Matrix.det_smul, Matrix.det_smul,
    sylvester_determinant_identity (-lam⁻¹ • X) Y, ← mul_assoc, ← pow_add,
    Nat.sub_add_cancel hle]

private lemma rootMultiplicity_X_pow_eq_zero_of_ne_zero [CommRing R] [IsDomain R]
    (k : ℕ) {lam : R} (hlam : lam ≠ 0) :
    (Polynomial.X ^ k : R[X]).rootMultiplicity lam = 0 := by
  rw [Polynomial.rootMultiplicity_eq_zero_iff]
  intro h
  simp [Polynomial.IsRoot, pow_ne_zero k hlam] at h

private lemma rootMultiplicity_X_pow_zero [CommRing R] [IsDomain R] (k : ℕ) :
    (Polynomial.X ^ k : R[X]).rootMultiplicity 0 = k := by
  have h : (Polynomial.X : R[X]) = Polynomial.X - Polynomial.C 0 := by simp
  rw [h, Polynomial.rootMultiplicity_X_sub_C_pow]

/-- Over an integral domain `R`, `X * Y` and `Y * X` have the exact same algebraic multiplicity at
every nonzero scalar `lam`. -/
theorem rootMultiplicity_mul_comm_of_ne_zero [CommRing R] [IsDomain R]
    (X : Matrix m n R) (Y : Matrix n m R) {lam : R} (hlam : lam ≠ 0) :
    (X * Y).charpoly.rootMultiplicity lam = (Y * X).charpoly.rootMultiplicity lam := by
  have hcomm := Matrix.charpoly_mul_comm' X Y
  have hne₁ : Polynomial.X ^ Fintype.card n * (X * Y).charpoly ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ Polynomial.X_ne_zero) (Matrix.charpoly_monic _).ne_zero
  have hne₂ : Polynomial.X ^ Fintype.card m * (Y * X).charpoly ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ Polynomial.X_ne_zero) (Matrix.charpoly_monic _).ne_zero
  have hrm := congrArg (Polynomial.rootMultiplicity lam) hcomm
  rw [Polynomial.rootMultiplicity_mul hne₁, Polynomial.rootMultiplicity_mul hne₂,
    rootMultiplicity_X_pow_eq_zero_of_ne_zero _ hlam,
    rootMultiplicity_X_pow_eq_zero_of_ne_zero _ hlam, zero_add, zero_add] at hrm
  exact hrm

/-- Over an integral domain `R` with `Fintype.card n ≤ Fintype.card m`, the algebraic multiplicity
of `0` in `(X * Y).charpoly` equals `(Fintype.card m - Fintype.card n)` plus its algebraic
multiplicity in `(Y * X).charpoly`. -/
theorem rootMultiplicity_mul_comm_zero [CommRing R] [IsDomain R]
    (X : Matrix m n R) (Y : Matrix n m R) (hle : Fintype.card n ≤ Fintype.card m) :
    (X * Y).charpoly.rootMultiplicity 0 =
      (Fintype.card m - Fintype.card n) + (Y * X).charpoly.rootMultiplicity 0 := by
  rw [rectangular_charpoly X Y hle, Polynomial.rootMultiplicity_mul
    (mul_ne_zero (pow_ne_zero _ Polynomial.X_ne_zero) (Matrix.charpoly_monic _).ne_zero),
    rootMultiplicity_X_pow_zero]

/-- Over an integral domain `R`, a nonzero scalar `lam` is a root of `(X * Y).charpoly` if and only
if it is a root of `(Y * X).charpoly`. -/
theorem isRoot_charpoly_mul_comm_iff [CommRing R] [IsDomain R]
    (X : Matrix m n R) (Y : Matrix n m R) {lam : R} (hlam : lam ≠ 0) :
    (X * Y).charpoly.IsRoot lam ↔ (Y * X).charpoly.IsRoot lam := by
  have hm₁ : (X * Y).charpoly ≠ 0 := (Matrix.charpoly_monic _).ne_zero
  have hm₂ : (Y * X).charpoly ≠ 0 := (Matrix.charpoly_monic _).ne_zero
  rw [← Polynomial.rootMultiplicity_pos hm₁, ← Polynomial.rootMultiplicity_pos hm₂,
    rootMultiplicity_mul_comm_of_ne_zero X Y hlam]

end RectangularCharpoly

/-! ### Eigenvector Transfer and Eigenspace Isomorphisms -/

section EigenvectorTransfer

variable {m n 𝕜 : Type*} [Fintype m] [Fintype n] [Field 𝕜]

/-- **Eigenvector transfer (part (a))**: if `lam ≠ 0` and `(Y * X) *ᵥ v = lam • v` with `v ≠ 0`,
then `X *ᵥ v ≠ 0` and `(X * Y) *ᵥ (X *ᵥ v) = lam • (X *ᵥ v)`. -/
theorem eigenvector_transfer_right (X : Matrix m n 𝕜) (Y : Matrix n m 𝕜)
    {lam : 𝕜} (hlam : lam ≠ 0) {v : n → 𝕜} (hv : v ≠ 0) (heig : (Y * X) *ᵥ v = lam • v) :
    X *ᵥ v ≠ 0 ∧ (X * Y) *ᵥ (X *ᵥ v) = lam • (X *ᵥ v) := by
  refine ⟨?_, ?_⟩
  · intro hXv
    have hzero : lam • v = 0 := by
      calc
        lam • v = (Y * X) *ᵥ v := heig.symm
        _ = Y *ᵥ (X *ᵥ v) := (Matrix.mulVec_mulVec v Y X).symm
        _ = 0 := by rw [hXv, Matrix.mulVec_zero]
    exact hv ((smul_eq_zero.mp hzero).resolve_left hlam)
  · calc
      (X * Y) *ᵥ (X *ᵥ v) = X *ᵥ ((Y * X) *ᵥ v) := by
        simp [Matrix.mulVec_mulVec, Matrix.mul_assoc]
      _ = X *ᵥ (lam • v) := by rw [heig]
      _ = lam • (X *ᵥ v) := Matrix.mulVec_smul X lam v

/-- **Eigenvector transfer (part (b))**: if `lam ≠ 0` and `(X * Y) *ᵥ u = lam • u` with `u ≠ 0`,
then `Y *ᵥ u ≠ 0` and `(Y * X) *ᵥ (Y *ᵥ u) = lam • (Y *ᵥ u)`. -/
theorem eigenvector_transfer_left (X : Matrix m n 𝕜) (Y : Matrix n m 𝕜)
    {lam : 𝕜} (hlam : lam ≠ 0) {u : m → 𝕜} (hu : u ≠ 0) (heig : (X * Y) *ᵥ u = lam • u) :
    Y *ᵥ u ≠ 0 ∧ (Y * X) *ᵥ (Y *ᵥ u) = lam • (Y *ᵥ u) :=
  eigenvector_transfer_right Y X hlam hu heig

/-- For every nonzero scalar `lam`, the maps `v ↦ X *ᵥ v` and `u ↦ lam⁻¹ • (Y *ᵥ u)` are inverse
linear isomorphisms between the `lam`-eigenspaces of `Y * X` and `X * Y`. -/
noncomputable def eigenspaceMulEquiv (X : Matrix m n 𝕜) (Y : Matrix n m 𝕜)
    {lam : 𝕜} (hlam : lam ≠ 0) :
    Module.End.eigenspace (Y * X).mulVecLin lam ≃ₗ[𝕜]
      Module.End.eigenspace (X * Y).mulVecLin lam :=
  LinearEquiv.ofLinearMap
    (X.mulVecLin.restrict fun v hv ↦ by
      rw [Module.End.mem_eigenspace_iff, Matrix.mulVecLin_apply] at hv ⊢
      calc
        (X * Y) *ᵥ (X *ᵥ v) = X *ᵥ ((Y * X) *ᵥ v) := by
          simp [Matrix.mulVec_mulVec, Matrix.mul_assoc]
        _ = X *ᵥ (lam • v) := by rw [hv]
        _ = lam • (X *ᵥ v) := Matrix.mulVec_smul X lam v)
    ((lam⁻¹ • Y.mulVecLin).restrict fun u hu ↦ by
      rw [Module.End.mem_eigenspace_iff, Matrix.mulVecLin_apply] at hu ⊢
      simp only [LinearMap.smul_apply, Matrix.mulVecLin_apply, Matrix.mulVec_smul]
      calc
        lam⁻¹ • ((Y * X) *ᵥ (Y *ᵥ u)) = lam⁻¹ • (Y *ᵥ ((X * Y) *ᵥ u)) := by
          simp [Matrix.mulVec_mulVec, Matrix.mul_assoc]
        _ = lam⁻¹ • (Y *ᵥ (lam • u)) := by rw [hu]
        _ = lam • (lam⁻¹ • (Y *ᵥ u)) := by
          rw [Matrix.mulVec_smul, smul_comm])
    (by
      ext ⟨u, hu⟩ i
      rw [Module.End.mem_eigenspace_iff, Matrix.mulVecLin_apply] at hu
      simp only [LinearMap.comp_apply, LinearMap.restrict_apply, LinearMap.smul_apply,
        Matrix.mulVecLin_apply, Matrix.mulVec_smul, LinearMap.id_apply]
      rw [Matrix.mulVec_mulVec, hu, smul_smul, inv_mul_cancel₀ hlam, one_smul])
    (by
      ext ⟨v, hv⟩ i
      rw [Module.End.mem_eigenspace_iff, Matrix.mulVecLin_apply] at hv
      simp only [LinearMap.comp_apply, LinearMap.restrict_apply, LinearMap.smul_apply,
        Matrix.mulVecLin_apply, LinearMap.id_apply]
      rw [Matrix.mulVec_mulVec, hv, smul_smul, inv_mul_cancel₀ hlam, one_smul])

@[simp]
theorem coe_eigenspaceMulEquiv_apply (X : Matrix m n 𝕜) (Y : Matrix n m 𝕜)
    {lam : 𝕜} (hlam : lam ≠ 0) (v : Module.End.eigenspace (Y * X).mulVecLin lam) :
    (eigenspaceMulEquiv X Y hlam v : m → 𝕜) = X *ᵥ (v : n → 𝕜) := by
  rfl

@[simp]
theorem coe_eigenspaceMulEquiv_symm_apply (X : Matrix m n 𝕜) (Y : Matrix n m 𝕜)
    {lam : 𝕜} (hlam : lam ≠ 0) (u : Module.End.eigenspace (X * Y).mulVecLin lam) :
    ((eigenspaceMulEquiv X Y hlam).symm u : n → 𝕜) = lam⁻¹ • (Y *ᵥ (u : m → 𝕜)) := by
  rfl

private lemma mulVecLin_pow_sub_smul_comp (X : Matrix m n 𝕜) (Y : Matrix n m 𝕜) (lam : 𝕜) (k : ℕ) :
    ((Matrix.mulVecLin (X * Y) - lam • (1 : Module.End 𝕜 (m → 𝕜))) ^ k) ∘ₗ X.mulVecLin =
      X.mulVecLin ∘ₗ ((Matrix.mulVecLin (Y * X) - lam • (1 : Module.End 𝕜 (n → 𝕜))) ^ k) := by
  induction k with
  | zero => ext v i; rfl
  | succ k ih =>
    have h1 : (Matrix.mulVecLin (X * Y) - lam • (1 : Module.End 𝕜 (m → 𝕜))) ∘ₗ X.mulVecLin =
        X.mulVecLin ∘ₗ (Matrix.mulVecLin (Y * X) - lam • (1 : Module.End 𝕜 (n → 𝕜))) := by
      ext v i
      simp only [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.smul_apply,
        Matrix.mulVecLin_apply, one_apply_eq_self, Matrix.mulVec_sub, Matrix.mulVec_smul,
        Matrix.mulVec_mulVec, Matrix.mul_assoc]
    rw [pow_succ, pow_succ, Module.End.mul_eq_comp, Module.End.mul_eq_comp,
      LinearMap.comp_assoc, h1, ← LinearMap.comp_assoc, ih, LinearMap.comp_assoc]

private lemma ker_inter_genEigenspace_eq_bot (X : Matrix m n 𝕜) (Y : Matrix n m 𝕜)
    {lam : 𝕜} (hlam : lam ≠ 0) (k : ℕ) {v : n → 𝕜}
    (hv : v ∈ Module.End.genEigenspace (Y * X).mulVecLin lam k) (hXv : X *ᵥ v = 0) :
    v = 0 := by
  rw [Module.End.mem_genEigenspace_nat, LinearMap.mem_ker] at hv
  have hYXv : Matrix.mulVecLin (Y * X) v = 0 := by
    rw [Matrix.mulVecLin_apply, ← Matrix.mulVec_mulVec, hXv, Matrix.mulVec_zero]
  have hpow : ∀ j : ℕ,
      ((Matrix.mulVecLin (Y * X) - lam • (1 : Module.End 𝕜 (n → 𝕜))) ^ j) v =
        (-lam) ^ j • v := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ', mul_apply_eq_comp, ih, LinearMap.map_smul, LinearMap.sub_apply,
        hYXv, LinearMap.smul_apply, one_apply_eq_self, zero_sub, smul_neg, ← neg_smul,
        smul_smul]
      congr 1
      ring
  rw [hpow k] at hv
  exact (smul_eq_zero.mp hv).resolve_left (pow_ne_zero k (neg_ne_zero.mpr hlam))

private lemma mapsTo_genEigenspace_mul (X : Matrix m n 𝕜) (Y : Matrix n m 𝕜)
    (lam : 𝕜) (k : ℕ) :
    ∀ v ∈ Module.End.genEigenspace (Y * X).mulVecLin lam k,
      X.mulVecLin v ∈ Module.End.genEigenspace (X * Y).mulVecLin lam k := by
  intro v hv
  rw [Module.End.mem_genEigenspace_nat, LinearMap.mem_ker] at hv ⊢
  have hc := LinearMap.congr_fun (mulVecLin_pow_sub_smul_comp X Y lam k) v
  rw [LinearMap.comp_apply, LinearMap.comp_apply] at hc
  rw [hc, hv, map_zero]

private lemma bijective_genEigenspace_restrict (X : Matrix m n 𝕜) (Y : Matrix n m 𝕜)
    {lam : 𝕜} (hlam : lam ≠ 0) (k : ℕ) :
    Function.Bijective
      (X.mulVecLin.restrict (mapsTo_genEigenspace_mul X Y lam k)) := by
  let f := X.mulVecLin.restrict (mapsTo_genEigenspace_mul X Y lam k)
  let g := Y.mulVecLin.restrict (mapsTo_genEigenspace_mul Y X lam k)
  have hf_inj : Function.Injective f := by
    intro ⟨v₁, hv₁⟩ ⟨v₂, hv₂⟩ h
    apply Subtype.ext
    have hsub : X *ᵥ (v₁ - v₂) = 0 := by
      have hval := congrArg Subtype.val h
      simp only [f, LinearMap.restrict_apply, Matrix.mulVecLin_apply] at hval
      rw [Matrix.mulVec_sub, hval, sub_self]
    exact sub_eq_zero.mp
      (ker_inter_genEigenspace_eq_bot X Y hlam k (Submodule.sub_mem _ hv₁ hv₂) hsub)
  have hg_inj : Function.Injective g := by
    intro ⟨u₁, hu₁⟩ ⟨u₂, hu₂⟩ h
    apply Subtype.ext
    have hsub : Y *ᵥ (u₁ - u₂) = 0 := by
      have hval := congrArg Subtype.val h
      simp only [g, LinearMap.restrict_apply, Matrix.mulVecLin_apply] at hval
      rw [Matrix.mulVec_sub, hval, sub_self]
    exact sub_eq_zero.mp
      (ker_inter_genEigenspace_eq_bot Y X hlam k (Submodule.sub_mem _ hu₁ hu₂) hsub)
  have hfin_eq : Module.finrank 𝕜 (Module.End.genEigenspace (Y * X).mulVecLin lam k) =
      Module.finrank 𝕜 (Module.End.genEigenspace (X * Y).mulVecLin lam k) :=
    le_antisymm (LinearMap.finrank_le_finrank_of_injective hf_inj)
      (LinearMap.finrank_le_finrank_of_injective hg_inj)
  refine ⟨hf_inj, ?_⟩
  rw [← LinearMap.range_eq_top]
  exact Submodule.eq_top_of_finrank_eq
    ((LinearEquiv.ofInjective f hf_inj).finrank_eq.symm.trans hfin_eq)

/-- For every nonzero scalar `lam` and order `k`, `X` restricts to a linear isomorphism between
the generalized `lam`-eigenspaces of order `k` of `Y * X` and `X * Y`. In particular, `X * Y` and
`Y * X` have the exact same generalized eigenspace dimensions (and hence the same Jordan block
structure) at every nonzero eigenvalue. -/
noncomputable def genEigenspaceMulEquiv (X : Matrix m n 𝕜) (Y : Matrix n m 𝕜)
    {lam : 𝕜} (hlam : lam ≠ 0) (k : ℕ) :
    Module.End.genEigenspace (Y * X).mulVecLin lam k ≃ₗ[𝕜]
      Module.End.genEigenspace (X * Y).mulVecLin lam k :=
  LinearEquiv.ofBijective
    (X.mulVecLin.restrict (mapsTo_genEigenspace_mul X Y lam k))
    (bijective_genEigenspace_restrict X Y hlam k)

@[simp]
theorem coe_genEigenspaceMulEquiv_apply (X : Matrix m n 𝕜) (Y : Matrix n m 𝕜)
    {lam : 𝕜} (hlam : lam ≠ 0) (k : ℕ)
    (v : Module.End.genEigenspace (Y * X).mulVecLin lam k) :
    (genEigenspaceMulEquiv X Y hlam k v : m → 𝕜) = X *ᵥ (v : n → 𝕜) := by
  simp [genEigenspaceMulEquiv]

end EigenvectorTransfer

/-! ### Different Null Structures at Zero (Example) -/

section DifferentNullStructures

/-- First `2 × 2` matrix in the different-null-structures example: `diag(1, 0)`. -/
def nilpotentExX (R : Type*) [Zero R] [One R] : Matrix (Fin 2) (Fin 2) R :=
  Matrix.of ![![1, 0], ![0, 0]]

/-- Definitional matrix entries of `nilpotentExX`. -/
theorem nilpotentExX_def (R : Type*) [Zero R] [One R] :
    nilpotentExX R = Matrix.of ![![1, 0], ![0, 0]] := by rfl

/-- Second `2 × 2` matrix in the different-null-structures example: the strictly upper-triangular
nilpotent Jordan block `[[0, 1], [0, 0]]`. -/
def nilpotentExY (R : Type*) [Zero R] [One R] : Matrix (Fin 2) (Fin 2) R :=
  Matrix.of ![![0, 1], ![0, 0]]

/-- Definitional matrix entries of `nilpotentExY`. -/
theorem nilpotentExY_def (R : Type*) [Zero R] [One R] :
    nilpotentExY R = Matrix.of ![![0, 1], ![0, 0]] := by rfl

/-- `X * Y = Y` is a nonzero nilpotent Jordan block of size two. -/
theorem nilpotentEx_mul_eq (R : Type*) [CommRing R] :
    nilpotentExX R * nilpotentExY R = nilpotentExY R := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [nilpotentExX, nilpotentExY, Matrix.mul_apply, Fin.sum_univ_two]

/-- `Y * X = 0`, even though `X * Y` is nonzero. -/
theorem nilpotentEx_rev_eq_zero (R : Type*) [CommRing R] :
    nilpotentExY R * nilpotentExX R = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [nilpotentExX, nilpotentExY, Matrix.mul_apply, Fin.sum_univ_two]

/-- Over any nontrivial commutative ring, `X * Y ≠ 0` while `(X * Y) ^ 2 = 0`. -/
theorem nilpotentEx_nonzero_nilpotent (R : Type*) [CommRing R] [Nontrivial R] :
    nilpotentExX R * nilpotentExY R ≠ 0 ∧ (nilpotentExX R * nilpotentExY R) ^ 2 = 0 := by
  rw [nilpotentEx_mul_eq]
  refine ⟨?_, ?_⟩
  · intro h
    have h01 := congrFun (congrFun h 0) 1
    simp [nilpotentExY] at h01
  · rw [sq]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [nilpotentExY, Matrix.mul_apply, Fin.sum_univ_two]

/-- Both `X * Y` and `Y * X` have characteristic polynomial `X ^ 2`. -/
theorem nilpotentEx_charpoly (R : Type*) [CommRing R] :
    (nilpotentExX R * nilpotentExY R).charpoly = Polynomial.X ^ 2 ∧
      (nilpotentExY R * nilpotentExX R).charpoly = Polynomial.X ^ 2 := by
  have hYX : (nilpotentExY R * nilpotentExX R).charpoly = Polynomial.X ^ 2 := by
    rw [nilpotentEx_rev_eq_zero, Matrix.charpoly_zero]
    simp
  exact ⟨(Matrix.charpoly_mul_comm _ _).trans hYX, hYX⟩

/-- Over any nontrivial commutative ring, `X * Y` and `Y * X` are not similar (`Matrix.IsSimilar`),
demonstrating that Sylvester's theorem does not determine the Jordan structure at zero. -/
theorem nilpotentEx_not_similar (R : Type*) [CommRing R] [Nontrivial R] :
    ¬ Matrix.IsSimilar (nilpotentExX R * nilpotentExY R) (nilpotentExY R * nilpotentExX R) := by
  rw [Matrix.isSimilar_iff]
  rintro ⟨P, hP⟩
  rw [nilpotentEx_rev_eq_zero] at hP
  have h0 : nilpotentExX R * nilpotentExY R = 0 := by
    have h := congrArg (fun M ↦ P.inv * M * P.val) hP
    simpa [Matrix.mul_assoc] using h
  exact (nilpotentEx_nonzero_nilpotent R).1 h0

end DifferentNullStructures

end Papers.arxiv_2608_00367
