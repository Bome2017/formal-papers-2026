module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leonel Bixano, Guillermo López-Alvarez,
   Victor Alberto Cruz-Barriguete, V. G. Ibarra-Sierra, José Luis Cardoso, Juan Carlos
   Sandoval-Santana, Alejandro Kunold, "Algebraic structures of the Lindblad equation",
   arXiv:2606.26477 (v1), https://arxiv.org/abs/2606.26477v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_26477.LindbladSpace

/-!
# Lie, Jordan, and Combined Structure-Constant Superoperators

This module defines the Lie structure constants `cConst`, Jordan structure constants `bConst`,
combined triple-trace coefficients `zConst`, and the associated matrix superoperators `CMat`,
`BMat`, `ZMat`, and `XMat` from `arXiv:2606.26477v1` (Sections 4--6). It proves their index
symmetries, four-trace factorization identities, Hermiticity, and general Hilbert--Schmidt
orthonormality of the `XMat` family for any `HermitianBasis`.

## Main declarations

* `Papers.arxiv_2606_26477.cConst`, `Papers.arxiv_2606_26477.bConst`,
  `Papers.arxiv_2606_26477.zConst`: real Lie, real symmetric Jordan, and complex unified
  structure constants of an orthonormal Hermitian basis `b`.
* `Papers.arxiv_2606_26477.CMat`, `Papers.arxiv_2606_26477.BMat`,
  `Papers.arxiv_2606_26477.ZMat`, `Papers.arxiv_2606_26477.XMat`: the structure-constant
  superoperator matrices `C_k`, `B_k`, `Z_k = B_k + i C_k`, and `X_{k,l} = (1/4) Z_k Z_l^*`.
* `Papers.arxiv_2606_26477.trace_four_basis_eq_ZMat_mul`: the four-trace identity
  `tr(h_i h_l h_j h_k) = (1/4) (Z_k Z_l^*)_{i,j}`.
* `Papers.arxiv_2606_26477.trace_XMat_mul_XMat`, `Papers.arxiv_2606_26477.XMatBasis`:
  general Hilbert--Schmidt orthonormality and `HermitianBasis` structure for `{X_{k,l}}`.

## Source correspondence

* Section 4 (`sec:vectorization`): `eq:struconst00`, `eq:struconst01`, `eq:struconsc00`,
  `eq:trfourh00`, `eq:tr3h00`, `eq:trfourh01`, `eq:zdef00`, `eq:zdef`, `eq:trfourh02`, `eq:xdef`.
* Section 6 (`sec:innerproductspaceX`): general-basis orthonormality remark (`eq:orthoXX00`).

## Formalization Notes

* None in this module; sign and factor discrepancies in the Liouvillian projection equations using
  these operators are formalized in `LiouvillianAlgebra.lean` and `AlgebraicStructure.lean`.
-/

public section
noncomputable section

namespace Papers.arxiv_2606_26477

open Complex Matrix

section StructureScalars

variable {κ ι : Type*} [Fintype κ] [Fintype ι] (b : HermitianBasis κ ι)

/-- Lie structure constants `c_{i,j,k} = ((1/i) tr(b i * [b j, b k])).re` (Paper Eq.
`eq:struconst01`). -/
def cConst (i j k : ι) : ℝ :=
  ((-Complex.I) * (b i * (b j * b k - b k * b j)).trace).re

/-- Definitional formula for `cConst`. -/
theorem cConst_def (i j k : ι) :
    cConst b i j k = ((-Complex.I) * (b i * (b j * b k - b k * b j)).trace).re := by
  rfl

private lemma star_trace_basis_comm (i j k : ι) :
    star (b i * (b j * b k - b k * b j)).trace = -(b i * (b j * b k - b k * b j)).trace := by
  rw [← Matrix.trace_conjTranspose, conjTranspose_mul, conjTranspose_sub, conjTranspose_mul,
    conjTranspose_mul, b.conjTranspose_eq, b.conjTranspose_eq, b.conjTranspose_eq]
  have h1 : ((b k * b j - b j * b k) * b i).trace =
      (b i * (b k * b j - b j * b k)).trace :=
    Matrix.trace_mul_comm _ _
  rw [h1]
  have h2 : b k * b j - b j * b k = -(b j * b k - b k * b j) := by abel
  rw [h2, Matrix.mul_neg, Matrix.trace_neg]

private lemma cConst_im_eq_zero (i j k : ι) :
    ((-Complex.I) * (b i * (b j * b k - b k * b j)).trace).im = 0 := by
  have hstar : star ((-Complex.I) * (b i * (b j * b k - b k * b j)).trace) =
      (-Complex.I) * (b i * (b j * b k - b k * b j)).trace := by
    rw [star_mul, star_trace_basis_comm, star_def, map_neg, conj_I, neg_neg]
    ring
  have him := congrArg Complex.im hstar
  simp only [star_def, conj_im] at him
  linarith

/-- Coercion of `cConst` to `ℂ` equals `-i * tr(b i * [b j, b k])`. -/
theorem ofReal_cConst (i j k : ι) :
    (cConst b i j k : ℂ) = (-Complex.I) * (b i * (b j * b k - b k * b j)).trace := by
  apply Complex.ext
  · rfl
  · simp only [Complex.ofReal_im, cConst_im_eq_zero]

/-- Coercion of `cConst` to `ℂ` equals `tr(b i * [b j, b k]) / i` (Paper Eq. `eq:struconst01`). -/
theorem ofReal_cConst_eq_div_I (i j k : ι) :
    (cConst b i j k : ℂ) = (b i * (b j * b k - b k * b j)).trace / Complex.I := by
  rw [ofReal_cConst, div_eq_mul_inv, inv_I, mul_comm]

/-- Antisymmetry of `cConst` in the last two indices: `c_{i,k,j} = -c_{i,j,k}`. -/
theorem cConst_swap23 (i j k : ι) : cConst b i k j = -cConst b i j k := by
  apply Complex.ofReal_injective
  simp only [ofReal_cConst, Complex.ofReal_neg]
  have hsub : b k * b j - b j * b k = -(b j * b k - b k * b j) := by abel
  rw [hsub, Matrix.mul_neg, Matrix.trace_neg, mul_neg]

/-- Cyclic invariance of `cConst`: `c_{k,i,j} = c_{i,j,k}`. -/
theorem cConst_cycle1 (i j k : ι) : cConst b k i j = cConst b i j k := by
  apply Complex.ofReal_injective
  simp only [ofReal_cConst, mul_sub, Matrix.trace_sub]
  congr 2
  · rw [Matrix.trace_mul_comm (b k) (b i * b j), Matrix.mul_assoc]
  · rw [← Matrix.mul_assoc, Matrix.trace_mul_comm (b k * b j) (b i)]

/-- Cyclic invariance of `cConst`: `c_{j,k,i} = c_{i,j,k}`. -/
theorem cConst_cycle2 (i j k : ι) : cConst b j k i = cConst b i j k := by
  rw [cConst_cycle1 b k i j, cConst_cycle1 b i j k]

/-- Antisymmetry of `cConst` in the first two indices: `c_{j,i,k} = -c_{i,j,k}`. -/
theorem cConst_swap12 (i j k : ι) : cConst b j i k = -cConst b i j k := by
  rw [cConst_cycle1 b i k j, cConst_swap23]

/-- Antisymmetry of `cConst` in the outer indices: `c_{k,j,i} = -c_{i,j,k}`. -/
theorem cConst_swap13 (i j k : ι) : cConst b k j i = -cConst b i j k := by
  rw [cConst_swap23 b k i j, cConst_cycle1 b i j k]

/-- `cConst` vanishes when the last two indices coincide. -/
@[simp]
theorem cConst_self_right (i j : ι) : cConst b i j j = 0 := by
  simp [cConst]

/-- `cConst` vanishes when the first two indices coincide. -/
@[simp]
theorem cConst_self_left (i k : ι) : cConst b i i k = 0 := by
  have h := cConst_swap12 b i i k
  linarith

/-- `cConst` vanishes when the outer indices coincide. -/
@[simp]
theorem cConst_self_outer (i j : ι) : cConst b i j i = 0 := by
  rw [cConst_cycle1, cConst_self_right]

/-- Commutator expansion in the Hermitian basis: `[b j, b k] = i ∑ i, c_{j,k,i} b i` (Paper Eq.
`eq:struconst00`). -/
theorem commutator_basis_eq_sum (j k : ι) :
    b j * b k - b k * b j = Complex.I • ∑ i, (cConst b j k i : ℂ) • b i := by
  conv_lhs => rw [← b.expansion (b j * b k - b k * b j)]
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [smul_smul, cConst_cycle2 b i j k, ofReal_cConst]
  have hI : Complex.I * -Complex.I = 1 := by simp
  rw [← mul_assoc, hI, one_mul, Matrix.trace_mul_comm _ (b i)]

/-- Jordan structure constants `b_{i,j,k} = tr(b i * {b j, b k}).re`. -/
def bConst (i j k : ι) : ℝ :=
  (b i * (b j * b k + b k * b j)).trace.re

/-- Definitional formula for `bConst`. -/
theorem bConst_def (i j k : ι) :
    bConst b i j k = (b i * (b j * b k + b k * b j)).trace.re := by
  rfl

private lemma bConst_im_eq_zero (i j k : ι) :
    (b i * (b j * b k + b k * b j)).trace.im = 0 := by
  have hstar : star (b i * (b j * b k + b k * b j)).trace =
      (b i * (b j * b k + b k * b j)).trace := by
    rw [← Matrix.trace_conjTranspose, conjTranspose_mul, conjTranspose_add, conjTranspose_mul,
      conjTranspose_mul, b.conjTranspose_eq, b.conjTranspose_eq, b.conjTranspose_eq,
      Matrix.trace_mul_comm _ (b i), add_comm (b k * b j)]
  have him := congrArg Complex.im hstar
  simp only [star_def, conj_im] at him
  linarith

/-- Coercion of `bConst` to `ℂ` equals `tr(b i * {b j, b k})`. -/
theorem ofReal_bConst (i j k : ι) :
    (bConst b i j k : ℂ) = (b i * (b j * b k + b k * b j)).trace := by
  apply Complex.ext
  · rfl
  · simp only [Complex.ofReal_im, bConst_im_eq_zero]

/-- Symmetry of `bConst` in the last two indices: `b_{i,k,j} = b_{i,j,k}`. -/
theorem bConst_swap23 (i j k : ι) : bConst b i k j = bConst b i j k := by
  simp only [bConst, add_comm (b k * b j)]

/-- Cyclic invariance of `bConst`: `b_{k,i,j} = b_{i,j,k}`. -/
theorem bConst_cycle1 (i j k : ι) : bConst b k i j = bConst b i j k := by
  apply Complex.ofReal_injective
  simp only [ofReal_bConst, mul_add, Matrix.trace_add]
  have h1 : (b k * (b i * b j)).trace = (b i * (b j * b k)).trace := by
    rw [Matrix.trace_mul_comm (b k) (b i * b j), Matrix.mul_assoc]
  have h2 : (b k * (b j * b i)).trace = (b i * (b k * b j)).trace := by
    rw [← Matrix.mul_assoc, Matrix.trace_mul_comm (b k * b j) (b i)]
  rw [h1, h2]

/-- Cyclic invariance of `bConst`: `b_{j,k,i} = b_{i,j,k}`. -/
theorem bConst_cycle2 (i j k : ι) : bConst b j k i = bConst b i j k := by
  rw [bConst_cycle1 b k i j, bConst_cycle1 b i j k]

/-- Symmetry of `bConst` in the first two indices: `b_{j,i,k} = b_{i,j,k}`. -/
theorem bConst_swap12 (i j k : ι) : bConst b j i k = bConst b i j k := by
  rw [bConst_cycle1 b i k j, bConst_swap23]

/-- Symmetry of `bConst` in the outer indices: `b_{k,j,i} = b_{i,j,k}`. -/
theorem bConst_swap13 (i j k : ι) : bConst b k j i = bConst b i j k := by
  rw [bConst_swap23 b k i j, bConst_cycle1 b i j k]

/-- Anticommutator expansion in the Hermitian basis: `{b i, b j} = ∑ k, b_{i,j,k} b k`. -/
theorem anticommutator_basis_eq_sum (i j : ι) :
    b i * b j + b j * b i = ∑ k, (bConst b i j k : ℂ) • b k := by
  conv_lhs => rw [← b.expansion (b i * b j + b j * b i)]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← bConst_cycle1 b i j k, ofReal_bConst, Matrix.trace_mul_comm _ (b k)]

/-- Combined structure constants `z_{i,j,k} = 2 tr(b i * b j * b k)` (Paper Eq. `eq:zdef00`). -/
def zConst (i j k : ι) : ℂ :=
  2 * (b i * b j * b k).trace

/-- Definitional formula for `zConst`. -/
theorem zConst_def (i j k : ι) : zConst b i j k = 2 * (b i * b j * b k).trace := by
  rfl

/-- Decomposition `z_{i,j,k} = b_{i,j,k} + i c_{i,j,k}` (Paper Eqs. `eq:tr3h00`, `eq:zdef00`). -/
theorem zConst_eq_bConst_add_I_mul_cConst (i j k : ι) :
    zConst b i j k = (bConst b i j k : ℂ) + Complex.I * (cConst b i j k : ℂ) := by
  rw [zConst_def, ofReal_bConst, ofReal_cConst]
  have hI : Complex.I * (-Complex.I) = 1 := by simp
  rw [← mul_assoc, hI, one_mul, ← Matrix.trace_add, ← mul_add]
  have hsum : b j * b k + b k * b j + (b j * b k - b k * b j) = (2 : ℂ) • (b j * b k) := by
    rw [two_smul]
    abel
  rw [hsum, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Matrix.mul_assoc]

/-- Conjugate decomposition `z_{i,j,k}^* = b_{i,j,k} - i c_{i,j,k}`. -/
theorem star_zConst (i j k : ι) :
    star (zConst b i j k) = (bConst b i j k : ℂ) - Complex.I * (cConst b i j k : ℂ) := by
  rw [zConst_eq_bConst_add_I_mul_cConst]
  simp [sub_eq_add_neg]

/-- Conjugating `z_{i,j,k}` swaps its first two indices: `z_{i,j,k}^* = z_{j,i,k}`. -/
theorem star_zConst_eq_swap12 (i j k : ι) : star (zConst b i j k) = zConst b j i k := by
  rw [star_zConst, zConst_eq_bConst_add_I_mul_cConst, bConst_swap12, cConst_swap12]
  push_cast
  ring

/-- Conjugating `z_{i,j,k}` swaps its last two indices: `z_{i,j,k}^* = z_{i,k,j}`. -/
theorem star_zConst_eq_swap23 (i j k : ι) : star (zConst b i j k) = zConst b i k j := by
  rw [star_zConst, zConst_eq_bConst_add_I_mul_cConst, bConst_swap23, cConst_swap23]
  push_cast
  ring

/-- Cyclic invariance of `zConst`: `z_{k,i,j} = z_{i,j,k}`. -/
theorem zConst_cycle1 (i j k : ι) : zConst b k i j = zConst b i j k := by
  simp only [zConst_eq_bConst_add_I_mul_cConst, bConst_cycle1, cConst_cycle1]

/-- Cyclic invariance of `zConst`: `z_{j,k,i} = z_{i,j,k}`. -/
theorem zConst_cycle2 (i j k : ι) : zConst b j k i = zConst b i j k := by
  simp only [zConst_eq_bConst_add_I_mul_cConst, bConst_cycle2, cConst_cycle2]

/-- Basis product expansion `b i * b j = ∑ k, tr(b i * b j * b k) b k`. -/
theorem basis_mul_eq_sum_trace (i j : ι) :
    b i * b j = ∑ k, (b i * b j * b k).trace • b k :=
  (b.expansion (b i * b j)).symm

/-- Basis product expansion in terms of `zConst`:
`b i * b j = (1/2) ∑ k, z_{i,j,k} b k`. -/
theorem basis_mul_eq_half_sum_zConst (i j : ι) :
    b i * b j = (1 / 2 : ℂ) • ∑ k, zConst b i j k • b k := by
  conv_lhs => rw [basis_mul_eq_sum_trace b i j]
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [zConst_def, smul_smul]
  congr 1
  ring

end StructureScalars

section StructureMatrices

variable {κ ι : Type*} [Fintype κ] [Fintype ι] (b : HermitianBasis κ ι)

/-- Lie structure-constant matrix `(C_k)_{i,j} = c_{k,i,j}` (Paper Eq. `eq:struconsc00`). -/
def CMat (k : ι) : Matrix ι ι ℂ :=
  Matrix.of fun i j ↦ (cConst b k i j : ℂ)

/-- Entrywise formula for `CMat`. -/
@[simp]
theorem CMat_apply (k i j : ι) : CMat b k i j = (cConst b k i j : ℂ) := by
  rfl

/-- Definitional formula for `CMat`. -/
theorem CMat_def (k : ι) : CMat b k = Matrix.of fun i j ↦ (cConst b k i j : ℂ) := by
  rfl

/-- Every entry of `CMat` is purely real. -/
theorem CMat_im_eq_zero (k i j : ι) : (CMat b k i j).im = 0 := by
  simp

/-- `CMat` is invariant under entrywise complex conjugation. -/
theorem CMat_map_star (k : ι) : (CMat b k).map star = CMat b k := by
  ext i j
  simp

/-- `CMat` is skew-symmetric: `(C_k)ᵀ = -C_k`. -/
theorem CMat_transpose (k : ι) : (CMat b k)ᵀ = -CMat b k := by
  ext i j
  simp only [Matrix.transpose_apply, Matrix.neg_apply, CMat_apply]
  rw [cConst_swap23, Complex.ofReal_neg]

/-- `CMat` is skew-Hermitian: `(C_k)ᴴ = -C_k`. -/
theorem CMat_conjTranspose (k : ι) : (CMat b k)ᴴ = -CMat b k := by
  ext i j
  simp only [Matrix.conjTranspose_apply, Matrix.neg_apply, CMat_apply, Complex.star_def,
    Complex.conj_ofReal]
  rw [cConst_swap23, Complex.ofReal_neg]

/-- Jordan structure-constant matrix `(B_k)_{i,j} = b_{k,i,j}`. -/
def BMat (k : ι) : Matrix ι ι ℂ :=
  Matrix.of fun i j ↦ (bConst b k i j : ℂ)

/-- Entrywise formula for `BMat`. -/
@[simp]
theorem BMat_apply (k i j : ι) : BMat b k i j = (bConst b k i j : ℂ) := by
  rfl

/-- Definitional formula for `BMat`. -/
theorem BMat_def (k : ι) : BMat b k = Matrix.of fun i j ↦ (bConst b k i j : ℂ) := by
  rfl

/-- Every entry of `BMat` is purely real. -/
theorem BMat_im_eq_zero (k i j : ι) : (BMat b k i j).im = 0 := by
  simp

/-- `BMat` is invariant under entrywise complex conjugation. -/
theorem BMat_map_star (k : ι) : (BMat b k).map star = BMat b k := by
  ext i j
  simp

/-- `BMat` is symmetric: `(B_k)ᵀ = B_k`. -/
theorem BMat_transpose (k : ι) : (BMat b k)ᵀ = BMat b k := by
  ext i j
  simp only [Matrix.transpose_apply, BMat_apply]
  rw [bConst_swap23]

/-- `BMat` is Hermitian: `(B_k)ᴴ = B_k`. -/
theorem BMat_isHermitian (k : ι) : (BMat b k).IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply, BMat_apply, Complex.star_def, Complex.conj_ofReal]
  rw [bConst_swap23]

/-- Combined Hermitian structure-constant matrix `Z_k = B_k + i C_k` (Paper Eq. `eq:zdef`). -/
def ZMat (k : ι) : Matrix ι ι ℂ :=
  BMat b k + Complex.I • CMat b k

/-- Definitional formula for `ZMat`. -/
theorem ZMat_def (k : ι) : ZMat b k = BMat b k + Complex.I • CMat b k := by
  rfl

/-- Entrywise formula `(Z_k)_{i,j} = z_{k,i,j}` (Paper Eq. `eq:zdef00`). -/
@[simp]
theorem ZMat_apply (k i j : ι) : ZMat b k i j = zConst b k i j := by
  simp [ZMat_def, zConst_eq_bConst_add_I_mul_cConst]

/-- Entrywise complex conjugate `Z_k^* = B_k - i C_k`. -/
theorem ZMat_map_star (k : ι) : (ZMat b k).map star = BMat b k - Complex.I • CMat b k := by
  ext i j
  simp [ZMat_def, sub_eq_add_neg]

/-- Entrywise formula `(Z_k^*)_{i,j} = z_{k,i,j}^*`. -/
theorem ZMat_map_star_apply (k i j : ι) :
    (ZMat b k).map star i j = star (zConst b k i j) := by
  simp

/-- The transpose of `Z_k` equals its entrywise conjugate `Z_k^*`. -/
theorem ZMat_transpose (k : ι) : (ZMat b k)ᵀ = (ZMat b k).map star := by
  ext i j
  simp only [Matrix.transpose_apply, ZMat_apply, ZMat_map_star_apply]
  rw [star_zConst_eq_swap23]

/-- `Z_k` is Hermitian: `Z_kᴴ = Z_k`. -/
theorem ZMat_isHermitian (k : ι) : (ZMat b k).IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply, ZMat_apply]
  rw [star_zConst_eq_swap23]

/-- `Z_k^*` is Hermitian: `(Z_k^*)ᴴ = Z_k^*`. -/
theorem ZMat_map_star_isHermitian (k : ι) : ((ZMat b k).map star).IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply, ZMat_map_star_apply, star_star]
  rw [star_zConst_eq_swap23]

/-- Four-trace completeness identity:
`tr(h_i h_l h_j h_k) = ∑ p, tr(h_k h_i h_p) tr(h_l h_j h_p)` (Paper Eq. `eq:trfourh00`). -/
theorem trace_four_basis_eq_sum (i l j k : ι) :
    (b i * b l * b j * b k).trace =
      ∑ p, (b k * b i * b p).trace * (b l * b j * b p).trace := by
  have hcyc : (b i * b l * b j * b k).trace = ((b k * b i) * (b l * b j)).trace := by
    rw [Matrix.trace_mul_comm (b i * b l * b j) (b k)]
    simp only [Matrix.mul_assoc]
  rw [hcyc, b.trace_mul_eq_sum_trace (b k * b i) (b l * b j)]

/-- Four-trace factorization in terms of `ZMat`:
`tr(h_i h_l h_j h_k) = (1/4) (Z_k Z_l^*)_{i,j}` (Paper Eqs. `eq:trfourh01`, `eq:trfourh02`). -/
theorem trace_four_basis_eq_ZMat_mul (i l j k : ι) :
    (b i * b l * b j * b k).trace = (1 / 4 : ℂ) * (ZMat b k * (ZMat b l).map star) i j := by
  rw [trace_four_basis_eq_sum, Matrix.mul_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [ZMat_apply, ZMat_map_star_apply, star_zConst_eq_swap23, zConst_def, zConst_def]
  ring

/-- The algebraic generator basis elements `X_{k,l} = (1/4) Z_k Z_l^*` (Paper Eq. `eq:xdef`). -/
def XMat (k l : ι) : Matrix ι ι ℂ :=
  (1 / 4 : ℂ) • (ZMat b k * (ZMat b l).map star)

/-- Definitional formula for `XMat`. -/
theorem XMat_def (k l : ι) :
    XMat b k l = (1 / 4 : ℂ) • (ZMat b k * (ZMat b l).map star) := by
  rfl

/-- Entrywise four-trace formula `(X_{k,l})_{i,j} = tr(b i * b l * b j * b k)`. -/
@[simp]
theorem XMat_apply (k l i j : ι) :
    XMat b k l i j = (b i * b l * b j * b k).trace := by
  rw [XMat_def, Matrix.smul_apply, smul_eq_mul, ← trace_four_basis_eq_ZMat_mul]

/-- Cyclic entrywise variant `(X_{k,l})_{i,j} = tr(b k * b i * b l * b j)`. -/
theorem XMat_apply_cycle (k l i j : ι) :
    XMat b k l i j = (b k * b i * b l * b j).trace := by
  rw [XMat_apply, Matrix.trace_mul_comm (b i * b l * b j) (b k)]
  simp only [Matrix.mul_assoc]

/-- Each `X_{k,l}` is Hermitian: `(X_{k,l})ᴴ = X_{k,l}`. -/
theorem XMat_isHermitian (k l : ι) : (XMat b k l).IsHermitian := by
  ext i j
  rw [Matrix.conjTranspose_apply, XMat_apply_cycle, ← Matrix.trace_conjTranspose]
  simp only [conjTranspose_mul, b.conjTranspose_eq, Matrix.mul_assoc, XMat_apply]

end StructureMatrices

section XMatBasisSec

variable {κ ι : Type*} [Fintype κ] [Fintype ι] (b : HermitianBasis κ ι)

/-- Completeness sum `∑ α, b α * B * b α = tr(B) • 1` for any orthonormal Hermitian basis `b`
and any `B : Matrix κ κ ℂ`. -/
theorem sum_basis_mul_matrix_mul_basis [DecidableEq κ] (B : Matrix κ κ ℂ) :
    ∑ α, b α * B * b α = B.trace • (1 : Matrix κ κ ℂ) := by
  have hunit : ∀ u r v s : κ,
      (∑ α, b α r u * b α v s) = if u = v ∧ r = s then (1 : ℂ) else 0 := by
    intro u r v s
    have hexp := congrArg (fun M : Matrix κ κ ℂ ↦ M v s) (b.expansion (matrixUnit u r))
    have htr : ∀ α, (matrixUnit u r * b α).trace = b α r u := by
      intro α
      have hconj : (matrixUnit r u)ᴴ = matrixUnit u r := by
        ext x y
        simp only [Matrix.conjTranspose_apply, matrixUnit_apply]
        split_ifs with h1 h2 h2 <;> simp_all
      rw [← hconj, trace_conjTranspose_matrixUnit_mul_eq_vec, Matrix.vec]
    simpa [htr, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, matrixUnit_apply] using hexp
  ext r s
  simp only [Matrix.sum_apply, Matrix.mul_apply, Finset.sum_mul, Matrix.smul_apply,
    Matrix.one_apply, smul_eq_mul]
  calc
    ∑ α, ∑ v, ∑ u, b α r u * B u v * b α v s
      = ∑ u, ∑ v, B u v * ∑ α, b α r u * b α v s := by
          simp_rw [Finset.mul_sum]
          conv_lhs =>
            arg 2; ext α
            rw [Finset.sum_comm]
          rw [Finset.sum_comm]
          conv_lhs =>
            arg 2; ext u
            rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
          refine Finset.sum_congr rfl fun α _ ↦ ?_
          ring
    _ = ∑ u, ∑ v, B u v * (if u = v ∧ r = s then (1 : ℂ) else 0) := by
          refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
          rw [hunit u r v s]
    _ = B.trace * if r = s then 1 else 0 := by
          by_cases hrs : r = s
          · simp [hrs, Matrix.trace, Matrix.diag]
          · simp [hrs]

/-- General Hilbert--Schmidt orthonormality of `X_{k,l}` for an arbitrary `HermitianBasis`:
`tr(X_{k,l} * X_{k',l'}) = δ_{k,k'} δ_{l,l'}` (generalizing Paper Eq. `eq:orthoXX00`). -/
theorem trace_XMat_mul_XMat [DecidableEq ι] (k l k' l' : ι) :
    (XMat b k l * XMat b k' l').trace = if k = k' ∧ l = l' then 1 else 0 := by
  classical
  dsimp only [Matrix.trace, Matrix.diag]
  simp_rw [Matrix.mul_apply, XMat_apply_cycle]
  have hβ : ∀ α, (∑ β, (b k * b α * b l * b β).trace * (b k' * b β * b l' * b α).trace) =
      ((b k' * b k) * b α * (b l * b l') * b α).trace := by
    intro α
    have hcomp := b.trace_mul_eq_sum_trace (b k * b α * b l) (b l' * b α * b k')
    have heq : (∑ β, (b k * b α * b l * b β).trace * (b l' * b α * b k' * b β).trace) =
        ∑ β, (b k * b α * b l * b β).trace * (b k' * b β * b l' * b α).trace := by
      refine Finset.sum_congr rfl fun β _ ↦ ?_
      congr 1
      have hc1 : (b l' * b α * b k' * b β).trace = (b k' * b β * (b l' * b α)).trace := by
        rw [Matrix.mul_assoc (b l' * b α) (b k') (b β), Matrix.trace_mul_comm]
      simpa [Matrix.mul_assoc] using hc1
    rw [← heq, ← hcomp]
    have hcyc : ((b k * b α * b l) * (b l' * b α * b k')).trace =
        ((b k' * b k) * b α * (b l * b l') * b α).trace := by
      calc
        ((b k * b α * b l) * (b l' * b α * b k')).trace
            = (((b k * b α * b l * b l' * b α) * b k')).trace := by
                simp only [Matrix.mul_assoc]
        _ = (b k' * (b k * b α * b l * b l' * b α)).trace := Matrix.trace_mul_comm _ _
        _ = ((b k' * b k) * b α * (b l * b l') * b α).trace := by
                simp only [Matrix.mul_assoc]
    exact hcyc
  simp_rw [hβ]
  rw [← Matrix.trace_sum]
  have hsum : ∑ α, (b k' * b k) * b α * (b l * b l') * b α =
      (b k' * b k) * ∑ α, b α * (b l * b l') * b α := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    simp only [Matrix.mul_assoc]
  rw [hsum, sum_basis_mul_matrix_mul_basis, Matrix.mul_smul, Matrix.mul_one, Matrix.trace_smul,
    smul_eq_mul, b.trace_mul, b.trace_mul]
  by_cases hkk : k = k' <;> by_cases hll : l = l'
  · subst hkk hll; simp
  · simp [hkk, hll]
  · have hk' : k' ≠ k := fun h ↦ hkk h.symm
    simp [hkk, hk']
  · have hk' : k' ≠ k := fun h ↦ hkk h.symm
    simp [hkk, hk']

/-- The family `{X_{k,l}}` indexed by `ι × ι` forms a `HermitianBasis` on `Matrix ι ι ℂ`. -/
def XMatBasis : HermitianBasis ι (ι × ι) where
  op p := XMat b p.1 p.2
  isHermitian p := XMat_isHermitian b p.1 p.2
  trace_mul_self p := by
    classical
    simpa using trace_XMat_mul_XMat b p.1 p.2 p.1 p.2
  trace_mul_ne {p q} hpq := by
    classical
    rw [trace_XMat_mul_XMat]
    have hnot : ¬(p.1 = q.1 ∧ p.2 = q.2) := fun ⟨h1, h2⟩ ↦ hpq (Prod.ext h1 h2)
    simp [hnot]
  card_eq := by
    rw [Fintype.card_prod, sq]

/-- Pointwise evaluation of `XMatBasis`. -/
@[simp]
theorem XMatBasis_apply (p : ι × ι) : XMatBasis b p = XMat b p.1 p.2 := by
  rfl

end XMatBasisSec

end Papers.arxiv_2606_26477
