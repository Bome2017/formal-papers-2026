module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jielin Yang, "A High-Order
   Geometric-Compatible DGSEM with Subcell Limiting for the GPR System", arXiv:2610.34755,
   https://arxiv.org/abs/2610.34755. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Elasticity.WalpoleProjector
public import PaperLib.LinearAlgebra.Matrix.CofactorMinor
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Matrix.Normed
public import TauCeti.Analysis.Matrix.Frobenius

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Frobenius Matrix Algebra, Determinant Polarization, and Minimum-Change Projections

This module develops the foundational Frobenius matrix algebra, cofactor contraction identities,
Jacobi's determinant derivative formula (`HasDerivAt` and `HasFDerivAt`), the minimum-change
Frobenius projection onto a single affine constraint, and the three-dimensional tensor cross product
and polynomial two-state determinant polarization algebra for `arXiv:2610.34755` in Lean under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2610_34755.frobeniusInner`, `Papers.arxiv_2610_34755.frobeniusInner_eq_inner`,
  `Papers.arxiv_2610_34755.frobeniusNormSq`, `Papers.arxiv_2610_34755.vecOuter`,
  `Papers.arxiv_2610_34755.frobeniusInner_deviatoric_self`: Frobenius inner product and squared
  norm (bridged to `Matrix.Norms.Frobenius` and canonical `Elasticity.deviatoric`), and vector
  outer product.
* `Papers.arxiv_2610_34755.frobeniusInner_cofactor_mul`,
  `Papers.arxiv_2610_34755.frobeniusInner_cofactor_self`,
  `Papers.arxiv_2610_34755.cofactor_ne_zero_of_det_ne_zero`,
  `Papers.arxiv_2610_34755.frobeniusNormSq_cofactor_pos_of_det_pos`,
  `Papers.arxiv_2610_34755.frobeniusInner_cofactor_mulVec_vecOuter`,
  `Papers.arxiv_2610_34755.hasDerivAt_det`, `Papers.arxiv_2610_34755.hasFDerivAt_det3`:
  cofactor contraction identities and Jacobi's determinant derivative formula.
* `Papers.arxiv_2610_34755.frobeniusMinProj`,
  `Papers.arxiv_2610_34755.frobeniusInner_frobeniusMinProj`,
  `Papers.arxiv_2610_34755.frobeniusMinProj_pythagoras`,
  `Papers.arxiv_2610_34755.frobeniusMinProj_unique_minimizer`,
  `Papers.arxiv_2610_34755.cofactorProjector`,
  `Papers.arxiv_2610_34755.frobeniusInner_cofactor_cofactorProjector`: minimum-change Frobenius
  projection onto a single linear matrix constraint and endpoint cofactor projector.
* `Papers.arxiv_2610_34755.leviCivita3`, `Papers.arxiv_2610_34755.tensorCross`,
  `Papers.arxiv_2610_34755.cofactor_eq_half_tensorCross`,
  `Papers.arxiv_2610_34755.det_eq_one_sixth_tensorCross`,
  `Papers.arxiv_2610_34755.normalDistortionFlux`, `Papers.arxiv_2610_34755.physDetFlux`,
  `Papers.arxiv_2610_34755.normalNonconsOp`, `Papers.arxiv_2610_34755.quadJumpPoly`,
  `Papers.arxiv_2610_34755.cubicJumpPoly`,
  `Papers.arxiv_2610_34755.cofactor_sub_eq_tensorCross`,
  `Papers.arxiv_2610_34755.avg_cofactor_eq`,
  `Papers.arxiv_2610_34755.det_sub_eq_polarization`,
  `Papers.arxiv_2610_34755.frobeniusInner_cofactor_left_sub`,
  `Papers.arxiv_2610_34755.frobeniusInner_cofactor_right_sub`: `3 × 3` tensor cross product,
  normal operators, and polynomial two-state polarization identities.

## Source correspondence

* Section 3.1.2–3.1.3 (`\label{sec:G-algebra-tools}`–`\label{sec:G-polarization-algebra}`),
  Section 3.2, and Appendix B.1
  (`\label{app:Frobenius-projection}`, Lemma `\label{lem:app-single-projection}`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2610_34755

open Matrix

/-! ### 1. Frobenius Inner Product, Outer Product, Deviatoric Tensor, Cofactor & Jacobi Formula -/

section FrobeniusAlgebra

/-- Frobenius inner product `X : Y = ∑ i, ∑ j, X i j * Y i j` of two real matrices of the same
dimensions. -/
def frobeniusInner {m n : Type*} [Fintype m] [Fintype n] (X Y : Matrix m n ℝ) : ℝ :=
  ∑ i, ∑ j, X i j * Y i j

/-- Definitional expansion of `frobeniusInner`. -/
theorem frobeniusInner_def {m n : Type*} [Fintype m] [Fintype n] (X Y : Matrix m n ℝ) :
    frobeniusInner X Y = ∑ i, ∑ j, X i j * Y i j := rfl

/-- Trace characterization `X : Y = \mathrm{tr}(X^T Y)` of the Frobenius inner product. -/
theorem frobeniusInner_eq_trace_transpose_mul {m n : Type*} [Fintype m] [Fintype n]
    (X Y : Matrix m n ℝ) : frobeniusInner X Y = (Xᵀ * Y).trace := by
  rw [frobeniusInner_def, Matrix.trace, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp [Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply]

/-- Symmetry of the Frobenius inner product. -/
theorem frobeniusInner_comm {m n : Type*} [Fintype m] [Fintype n] (X Y : Matrix m n ℝ) :
    frobeniusInner X Y = frobeniusInner Y X := by
  simp only [frobeniusInner_def, mul_comm]

/-- Left additivity of `frobeniusInner`. -/
@[simp]
theorem frobeniusInner_add_left {m n : Type*} [Fintype m] [Fintype n] (X₁ X₂ Y : Matrix m n ℝ) :
    frobeniusInner (X₁ + X₂) Y = frobeniusInner X₁ Y + frobeniusInner X₂ Y := by
  simp only [frobeniusInner_def, Matrix.add_apply, add_mul, Finset.sum_add_distrib]

/-- Right additivity of `frobeniusInner`. -/
@[simp]
theorem frobeniusInner_add_right {m n : Type*} [Fintype m] [Fintype n] (X Y₁ Y₂ : Matrix m n ℝ) :
    frobeniusInner X (Y₁ + Y₂) = frobeniusInner X Y₁ + frobeniusInner X Y₂ := by
  simp only [frobeniusInner_def, Matrix.add_apply, mul_add, Finset.sum_add_distrib]

/-- Left scalar homogeneity of `frobeniusInner`. -/
@[simp]
theorem frobeniusInner_smul_left {m n : Type*} [Fintype m] [Fintype n] (c : ℝ)
    (X Y : Matrix m n ℝ) : frobeniusInner (c • X) Y = c * frobeniusInner X Y := by
  simp only [frobeniusInner_def, Matrix.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]

/-- Right scalar homogeneity of `frobeniusInner`. -/
@[simp]
theorem frobeniusInner_smul_right {m n : Type*} [Fintype m] [Fintype n] (c : ℝ)
    (X Y : Matrix m n ℝ) : frobeniusInner X (c • Y) = c * frobeniusInner X Y := by
  rw [frobeniusInner_comm, frobeniusInner_smul_left, frobeniusInner_comm]

/-- Left zero law for `frobeniusInner`. -/
@[simp]
theorem frobeniusInner_zero_left {m n : Type*} [Fintype m] [Fintype n] (Y : Matrix m n ℝ) :
    frobeniusInner 0 Y = 0 := by
  simp [frobeniusInner_def]

/-- Right zero law for `frobeniusInner`. -/
@[simp]
theorem frobeniusInner_zero_right {m n : Type*} [Fintype m] [Fintype n] (X : Matrix m n ℝ) :
    frobeniusInner X 0 = 0 := by
  simp [frobeniusInner_def]

/-- Left negation law for `frobeniusInner`. -/
@[simp]
theorem frobeniusInner_neg_left {m n : Type*} [Fintype m] [Fintype n] (X Y : Matrix m n ℝ) :
    frobeniusInner (-X) Y = -frobeniusInner X Y := by
  simp only [frobeniusInner_def, Matrix.neg_apply, neg_mul, Finset.sum_neg_distrib]

/-- Right negation law for `frobeniusInner`. -/
@[simp]
theorem frobeniusInner_neg_right {m n : Type*} [Fintype m] [Fintype n] (X Y : Matrix m n ℝ) :
    frobeniusInner X (-Y) = -frobeniusInner X Y := by
  simp only [frobeniusInner_def, Matrix.neg_apply, mul_neg, Finset.sum_neg_distrib]

/-- Left subtraction law for `frobeniusInner`. -/
@[simp]
theorem frobeniusInner_sub_left {m n : Type*} [Fintype m] [Fintype n] (X₁ X₂ Y : Matrix m n ℝ) :
    frobeniusInner (X₁ - X₂) Y = frobeniusInner X₁ Y - frobeniusInner X₂ Y := by
  rw [sub_eq_add_neg, frobeniusInner_add_left, frobeniusInner_neg_left, sub_eq_add_neg]

/-- Right subtraction law for `frobeniusInner`. -/
@[simp]
theorem frobeniusInner_sub_right {m n : Type*} [Fintype m] [Fintype n] (X Y₁ Y₂ : Matrix m n ℝ) :
    frobeniusInner X (Y₁ - Y₂) = frobeniusInner X Y₁ - frobeniusInner X Y₂ := by
  rw [sub_eq_add_neg, frobeniusInner_add_right, frobeniusInner_neg_right, sub_eq_add_neg]

/-- Transpose invariance `X^T : Y^T = X : Y` of the Frobenius inner product. -/
@[simp]
theorem frobeniusInner_transpose {m n : Type*} [Fintype m] [Fintype n] (X Y : Matrix m n ℝ) :
    frobeniusInner Xᵀ Yᵀ = frobeniusInner X Y := by
  rw [frobeniusInner_def, frobeniusInner_def, Finset.sum_comm]
  rfl

/-- Squared Frobenius norm `‖X‖_F^2 = X : X` of a real matrix. -/
def frobeniusNormSq {m n : Type*} [Fintype m] [Fintype n] (X : Matrix m n ℝ) : ℝ :=
  frobeniusInner X X

/-- Definitional equation `frobeniusNormSq X = frobeniusInner X X`. -/
theorem frobeniusNormSq_def {m n : Type*} [Fintype m] [Fintype n] (X : Matrix m n ℝ) :
    frobeniusNormSq X = frobeniusInner X X := rfl

/-- Squared Frobenius norm of the zero matrix is zero. -/
@[simp]
theorem frobeniusNormSq_zero {m n : Type*} [Fintype m] [Fintype n] :
    frobeniusNormSq (0 : Matrix m n ℝ) = 0 :=
  frobeniusInner_zero_left 0

/-- Squared Frobenius norm is invariant under negation. -/
@[simp]
theorem frobeniusNormSq_neg {m n : Type*} [Fintype m] [Fintype n] (X : Matrix m n ℝ) :
    frobeniusNormSq (-X) = frobeniusNormSq X := by
  simp [frobeniusNormSq_def]

/-- Squared Frobenius norm scales quadratically under scalar multiplication. -/
theorem frobeniusNormSq_smul {m n : Type*} [Fintype m] [Fintype n] (c : ℝ) (X : Matrix m n ℝ) :
    frobeniusNormSq (c • X) = c ^ 2 * frobeniusNormSq X := by
  rw [frobeniusNormSq_def, frobeniusInner_smul_left, frobeniusInner_smul_right, frobeniusNormSq_def]
  ring

/-- Nonnegativity `0 ≤ ‖X‖_F^2` of the squared Frobenius norm. -/
theorem frobeniusNormSq_nonneg {m n : Type*} [Fintype m] [Fintype n] (X : Matrix m n ℝ) :
    0 ≤ frobeniusNormSq X := by
  rw [frobeniusNormSq_def, frobeniusInner_def]
  exact Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ mul_self_nonneg (X i j)

/-- Definite vanishing characterization `‖X‖_F^2 = 0 ↔ X = 0`. -/
@[simp]
theorem frobeniusNormSq_eq_zero_iff {m n : Type*} [Fintype m] [Fintype n] (X : Matrix m n ℝ) :
    frobeniusNormSq X = 0 ↔ X = 0 := by
  constructor
  · intro h
    rw [frobeniusNormSq_def, frobeniusInner_def] at h
    have hrow : ∀ i ∈ (Finset.univ : Finset m), ∑ j : n, X i j * X i j = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦
        Finset.sum_nonneg fun j _ ↦ mul_self_nonneg (X i j)).mp h
    ext i j
    have hij : X i j * X i j = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ mul_self_nonneg (X i k)).mp
        (hrow i (Finset.mem_univ i)) j (Finset.mem_univ j)
    exact mul_self_eq_zero.mp hij
  · rintro rfl
    exact frobeniusNormSq_zero

/-- Strict positivity characterization `0 < ‖X‖_F^2 ↔ X ≠ 0`. -/
theorem frobeniusNormSq_pos_iff {m n : Type*} [Fintype m] [Fintype n] (X : Matrix m n ℝ) :
    0 < frobeniusNormSq X ↔ X ≠ 0 := by
  rw [lt_iff_le_and_ne, and_iff_right (frobeniusNormSq_nonneg X), ne_comm, Ne,
    frobeniusNormSq_eq_zero_iff]

section FrobeniusNormBridge

open scoped InnerProductSpace Matrix.Norms.Frobenius

/-- Bridge showing that `frobeniusInner X Y` equals the real Frobenius inner product
`⟪X, Y⟫_ℝ` from `TauCeti.Analysis.Matrix.Frobenius` under `Matrix.Norms.Frobenius`. -/
theorem frobeniusInner_eq_inner {m n : Type*} [Fintype m] [Fintype n] (X Y : Matrix m n ℝ) :
    frobeniusInner X Y = ⟪X, Y⟫_ℝ := by
  rw [frobeniusInner_def, Matrix.frobenius_real_inner_eq_sum_mul]

/-- Bridge showing that `frobeniusNormSq X` equals the square `‖X‖ ^ 2` of Mathlib's scoped
Frobenius norm `Matrix.Norms.Frobenius`. -/
theorem frobeniusNormSq_eq_norm_sq {m n : Type*} [Fintype m] [Fintype n] (X : Matrix m n ℝ) :
    frobeniusNormSq X = ‖X‖ ^ 2 := by
  rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow, Real.sq_sqrt]
  · rw [frobeniusNormSq_def, frobeniusInner_def]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Real.rpow_two, Real.norm_eq_abs, sq_abs, sq]
  · exact Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ by positivity

end FrobeniusNormBridge

/-- Vector outer product `(u ⊗ v)_{ik} = u_i v_k`, defined via `Matrix.vecMulVec`. -/
def vecOuter {m n : Type*} (u : m → ℝ) (v : n → ℝ) : Matrix m n ℝ :=
  Matrix.vecMulVec u v

/-- Definitional equation for `vecOuter`. -/
theorem vecOuter_def {m n : Type*} (u : m → ℝ) (v : n → ℝ) :
    vecOuter u v = Matrix.vecMulVec u v := rfl

/-- Entrywise evaluation `(u ⊗ v) i k = u i * v k`. -/
@[simp, grind =]
theorem vecOuter_apply {m n : Type*} (u : m → ℝ) (v : n → ℝ) (i : m) (k : n) :
    vecOuter u v i k = u i * v k :=
  Matrix.vecMulVec_apply u v i k

/-- Frobenius contraction `M : (u ⊗ v) = ∑ i, ∑ k, M i k * u i * v k` with an outer product. -/
theorem frobeniusInner_vecOuter {m n : Type*} [Fintype m] [Fintype n] (M : Matrix m n ℝ)
    (u : m → ℝ) (v : n → ℝ) :
    frobeniusInner M (vecOuter u v) = ∑ i, ∑ k, M i k * u i * v k := by
  simp only [frobeniusInner_def, vecOuter_apply, mul_assoc]

/-- Left matrix-vector product rule `(A u) ⊗ v = A * (u ⊗ v)`. -/
theorem vecOuter_mulVec_left {l m n : Type*} [Fintype m] (A : Matrix l m ℝ) (u : m → ℝ)
    (v : n → ℝ) : vecOuter (A *ᵥ u) v = A * vecOuter u v := by
  ext i k
  simp only [vecOuter_apply, Matrix.mulVec, dotProduct, Finset.sum_mul, Matrix.mul_apply,
    mul_assoc]

/-- Trace of a square outer product `u ⊗ v` equals the dot product `u ⬝ᵥ v`. -/
@[simp]
theorem trace_vecOuter {n : Type*} [Fintype n] (u v : n → ℝ) :
    (vecOuter u v).trace = u ⬝ᵥ v := by
  simp [Matrix.trace, dotProduct]

/-- Exact norm decomposition `‖\mathrm{dev}(G)‖_F^2 = ‖G‖_F^2 - \frac{1}{3} (\mathrm{tr}\, G)^2`
for any `3 × 3` real matrix `G`, expressed with `frobeniusNormSq` and canonical
`Elasticity.deviatoric`. -/
theorem frobeniusInner_deviatoric_self (G : Matrix (Fin 3) (Fin 3) ℝ) :
    frobeniusNormSq (Elasticity.deviatoric G) = frobeniusNormSq G - (1 / 3 : ℝ) * G.trace ^ 2 := by
  have h := Elasticity.frobenius_norm_sq_eq_trace_add_deviatoric G
  rw [Fintype.card_fin] at h
  rw [frobeniusNormSq_eq_norm_sq, frobeniusNormSq_eq_norm_sq]
  linarith

/-- Cofactor-product contraction identity `\mathrm{cof}(A) : (A B) = (\det A) \mathrm{tr}(B)` on
`3 × 3` real matrices. -/
theorem frobeniusInner_cofactor_mul (A B : Matrix (Fin 3) (Fin 3) ℝ) :
    frobeniusInner A.cofactor (A * B) = A.det * B.trace := by
  rw [frobeniusInner_eq_trace_transpose_mul, ← Matrix.mul_assoc, Matrix.cofactor_transpose_mul,
    Matrix.smul_mul, Matrix.one_mul, Matrix.trace_smul, smul_eq_mul]

/-- Euler homogeneous contraction identity `\mathrm{cof}(A) : A = 3 \det A` on `3 × 3` real
matrices. -/
theorem frobeniusInner_cofactor_self (A : Matrix (Fin 3) (Fin 3) ℝ) :
    frobeniusInner A.cofactor A = 3 * A.det := by
  have h := frobeniusInner_cofactor_mul A 1
  rw [Matrix.mul_one, Matrix.trace_one, Fintype.card_fin] at h
  norm_num at h
  linarith

/-- Nonvanishing of the cofactor matrix whenever `\det A ≠ 0`. -/
theorem cofactor_ne_zero_of_det_ne_zero {A : Matrix (Fin 3) (Fin 3) ℝ} (hA : A.det ≠ 0) :
    A.cofactor ≠ 0 := by
  intro hc
  have h := frobeniusInner_cofactor_self A
  rw [hc, frobeniusInner_zero_left] at h
  exact hA (by linarith)

/-- Strict positivity of `‖\mathrm{cof}(A)‖_F^2` whenever `\det A > 0`. -/
theorem frobeniusNormSq_cofactor_pos_of_det_pos {A : Matrix (Fin 3) (Fin 3) ℝ} (hA : 0 < A.det) :
    0 < frobeniusNormSq A.cofactor :=
  (frobeniusNormSq_pos_iff A.cofactor).mpr (cofactor_ne_zero_of_det_ne_zero hA.ne')

/-- Cofactor contraction with a rank-one normal flux `(A w) ⊗ n` yields `(\det A) (w ⬝ᵥ n)`. -/
theorem frobeniusInner_cofactor_mulVec_vecOuter (A : Matrix (Fin 3) (Fin 3) ℝ)
    (w n : Fin 3 → ℝ) :
    frobeniusInner A.cofactor (vecOuter (A *ᵥ w) n) = A.det * (w ⬝ᵥ n) := by
  rw [vecOuter_mulVec_left, frobeniusInner_cofactor_mul, trace_vecOuter]

/-- **Jacobi's determinant derivative formula (`HasDerivAt` form).** If every entry of a square
matrix curve `t ↦ A t` has derivative `A' i j` at `t₀`, then `t ↦ (A t).det` has derivative
`\mathrm{cof}(A(t₀)) : A'` at `t₀`. -/
theorem hasDerivAt_det {n : Type*} [Fintype n] [DecidableEq n] {A : ℝ → Matrix n n ℝ}
    {A' : Matrix n n ℝ} {t₀ : ℝ} (hA : ∀ i j, HasDerivAt (fun t ↦ A t i j) (A' i j) t₀) :
    HasDerivAt (fun t ↦ (A t).det) (frobeniusInner (A t₀).cofactor A') t₀ := by
  have hfn : (fun t ↦ (A t).det) =
      fun t ↦ ∑ σ : Equiv.Perm n, (Equiv.Perm.sign σ : ℝ) * ∏ k : n, A t (σ k) k := by
    ext t
    rw [Matrix.det_apply']
  rw [hfn]
  have hterm : ∀ σ : Equiv.Perm n,
      HasDerivAt (fun t ↦ (Equiv.Perm.sign σ : ℝ) * ∏ k : n, A t (σ k) k)
        ((Equiv.Perm.sign σ : ℝ) *
          ∑ k : n, (∏ j ∈ Finset.univ.erase k, A t₀ (σ j) j) • A' (σ k) k) t₀ :=
    fun σ ↦ (HasDerivAt.fun_finsetProd fun k _ ↦ hA (σ k) k).const_mul _
  refine (HasDerivAt.fun_sum fun σ _ ↦ hterm σ).congr_deriv ?_
  calc
    (∑ σ : Equiv.Perm n, (Equiv.Perm.sign σ : ℝ) *
        ∑ k : n, (∏ j ∈ Finset.univ.erase k, A t₀ (σ j) j) • A' (σ k) k)
      = ∑ k : n, ∑ σ : Equiv.Perm n, (Equiv.Perm.sign σ : ℝ) *
          ∏ j : n, (A t₀).updateCol k (fun i ↦ A' i k) (σ j) j := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun σ _ ↦ ?_
        congr 1
        rw [← Finset.mul_prod_erase Finset.univ
          (fun j ↦ (A t₀).updateCol k (fun i ↦ A' i k) (σ j) j) (Finset.mem_univ k),
          Matrix.updateCol_self, smul_eq_mul, mul_comm (A' (σ k) k)]
        congr 1
        refine Finset.prod_congr rfl fun j hj ↦ ?_
        rw [Matrix.updateCol_ne (Finset.ne_of_mem_erase hj)]
    _ = ∑ k : n, (A t₀).cramer (fun i ↦ A' i k) k := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Matrix.cramer_apply, Matrix.det_apply']
    _ = frobeniusInner (A t₀).cofactor A' := by
        simp_rw [Matrix.cramer_eq_adjugate_mulVec, Matrix.mulVec, dotProduct]
        rw [Finset.sum_comm, frobeniusInner_def]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Matrix.cofactor_apply]

section FDerivDet3

open scoped Matrix.Norms.Frobenius

/-- Continuous linear functional `H ↦ M : H` induced by the Frobenius inner product on `3 × 3`
real matrices. -/
noncomputable def frobeniusInnerCLM3 (M : Matrix (Fin 3) (Fin 3) ℝ) :
    Matrix (Fin 3) (Fin 3) ℝ →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun H ↦ frobeniusInner M H
      map_add' := fun H₁ H₂ ↦ frobeniusInner_add_right M H₁ H₂
      map_smul' := fun c H ↦ by simp [frobeniusInner_smul_right] }
    (∑ i : Fin 3, ∑ j : Fin 3, ‖M i j‖)
    (fun H ↦ by
      change |frobeniusInner M H| ≤ (∑ i : Fin 3, ∑ j : Fin 3, ‖M i j‖) * ‖H‖
      rw [frobeniusInner_def]
      calc
        |∑ i : Fin 3, ∑ j : Fin 3, M i j * H i j|
          ≤ ∑ i : Fin 3, ∑ j : Fin 3, |M i j * H i j| :=
            (Finset.abs_sum_le_sum_abs _ _).trans
              (Finset.sum_le_sum fun i _ ↦ Finset.abs_sum_le_sum_abs _ _)
        _ = ∑ i : Fin 3, ∑ j : Fin 3, ‖M i j‖ * ‖H i j‖ := by
            simp_rw [abs_mul, Real.norm_eq_abs]
        _ ≤ ∑ i : Fin 3, ∑ j : Fin 3, ‖M i j‖ * ‖H‖ :=
            Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
              mul_le_mul_of_nonneg_left (Matrix.norm_apply_le_frobenius_norm H i j)
                (norm_nonneg _)
        _ = (∑ i : Fin 3, ∑ j : Fin 3, ‖M i j‖) * ‖H‖ := by
            simp_rw [← Finset.sum_mul])

/-- Evaluation rule for `frobeniusInnerCLM3`. -/
@[simp, grind =]
theorem frobeniusInnerCLM3_apply (M H : Matrix (Fin 3) (Fin 3) ℝ) :
    frobeniusInnerCLM3 M H = frobeniusInner M H := rfl

private noncomputable def entryCLM3 (i j : Fin 3) : Matrix (Fin 3) (Fin 3) ℝ →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun H ↦ H i j
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    1
    (fun H ↦ by
      change ‖H i j‖ ≤ 1 * ‖H‖
      simpa only [one_mul] using Matrix.norm_apply_le_frobenius_norm H i j)

private theorem entryCLM3_apply (i j : Fin 3) (H : Matrix (Fin 3) (Fin 3) ℝ) :
    entryCLM3 i j H = H i j := rfl

/-- **Jacobi's determinant derivative formula (`HasFDerivAt` form on `3 × 3` matrices).** With the
Frobenius norm on `Matrix (Fin 3) (Fin 3) ℝ`, the Fréchet derivative of `Matrix.det` at `A₀` is
`frobeniusInnerCLM3 A₀.cofactor`. -/
theorem hasFDerivAt_det3 (A₀ : Matrix (Fin 3) (Fin 3) ℝ) :
    HasFDerivAt (Matrix.det : Matrix (Fin 3) (Fin 3) ℝ → ℝ)
      (frobeniusInnerCLM3 A₀.cofactor) A₀ := by
  have hfn : (Matrix.det : Matrix (Fin 3) (Fin 3) ℝ → ℝ) =
      fun A ↦ ∑ σ : Equiv.Perm (Fin 3),
        (Equiv.Perm.sign σ : ℝ) * ∏ k : Fin 3, entryCLM3 (σ k) k A := by
    ext A
    rw [Matrix.det_apply']
    simp [entryCLM3_apply]
  rw [hfn]
  have hterm : ∀ σ : Equiv.Perm (Fin 3),
      HasFDerivAt (fun A ↦ (Equiv.Perm.sign σ : ℝ) * ∏ k : Fin 3, entryCLM3 (σ k) k A)
        ((Equiv.Perm.sign σ : ℝ) •
          ∑ k : Fin 3, (∏ j ∈ Finset.univ.erase k, A₀ (σ j) j) • entryCLM3 (σ k) k) A₀ :=
    fun σ ↦ (HasFDerivAt.finsetProd fun k _ ↦ (entryCLM3 (σ k) k).hasFDerivAt).const_mul _
  refine (HasFDerivAt.fun_sum fun σ _ ↦ hterm σ).congr_fderiv ?_
  ext H
  have hL : (∑ σ : Equiv.Perm (Fin 3), (Equiv.Perm.sign σ : ℝ) •
      ∑ k : Fin 3, (∏ j ∈ Finset.univ.erase k, A₀ (σ j) j) • entryCLM3 (σ k) k) H =
      ∑ σ : Equiv.Perm (Fin 3), (Equiv.Perm.sign σ : ℝ) *
        ∑ k : Fin 3, (∏ j ∈ Finset.univ.erase k, A₀ (σ j) j) * H (σ k) k := by
    simp [entryCLM3_apply]
  refine hL.trans ?_
  change _ = frobeniusInner A₀.cofactor H
  calc
    (∑ σ : Equiv.Perm (Fin 3), (Equiv.Perm.sign σ : ℝ) *
        ∑ k : Fin 3, (∏ j ∈ Finset.univ.erase k, A₀ (σ j) j) * H (σ k) k)
      = ∑ k : Fin 3, ∑ σ : Equiv.Perm (Fin 3), (Equiv.Perm.sign σ : ℝ) *
          ∏ j : Fin 3, A₀.updateCol k (fun i ↦ H i k) (σ j) j := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun σ _ ↦ ?_
        congr 1
        rw [← Finset.mul_prod_erase Finset.univ
          (fun j ↦ A₀.updateCol k (fun i ↦ H i k) (σ j) j) (Finset.mem_univ k),
          Matrix.updateCol_self, mul_comm (H (σ k) k)]
        congr 1
        refine Finset.prod_congr rfl fun j hj ↦ ?_
        rw [Matrix.updateCol_ne (Finset.ne_of_mem_erase hj)]
    _ = ∑ k : Fin 3, A₀.cramer (fun i ↦ H i k) k := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Matrix.cramer_apply, Matrix.det_apply']
    _ = frobeniusInner A₀.cofactor H := by
        simp_rw [Matrix.cramer_eq_adjugate_mulVec, Matrix.mulVec, dotProduct]
        rw [Finset.sum_comm, frobeniusInner_def]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Matrix.cofactor_apply]

end FDerivDet3

end FrobeniusAlgebra

/-! ### 2. Minimum-Change Frobenius Projection -/

section FrobeniusProjection

/-- Minimum-change Frobenius projection `X^\star = X₀ + ((b - C : X₀) / (C : C)) • C` of a baseline
matrix `X₀` onto the affine hyperplane `{X | C : X = b}`. -/
noncomputable def frobeniusMinProj {m n : Type*} [Fintype m] [Fintype n] (C X₀ : Matrix m n ℝ)
    (b : ℝ) : Matrix m n ℝ :=
  X₀ + ((b - frobeniusInner C X₀) / frobeniusInner C C) • C

/-- Definitional formula for `frobeniusMinProj`. -/
theorem frobeniusMinProj_def {m n : Type*} [Fintype m] [Fintype n] (C X₀ : Matrix m n ℝ)
    (b : ℝ) :
    frobeniusMinProj C X₀ b = X₀ + ((b - frobeniusInner C X₀) / frobeniusInner C C) • C := rfl

/-- Feasibility of `frobeniusMinProj`: whenever `C ≠ 0`, `C : frobeniusMinProj C X₀ b = b`. -/
@[simp]
theorem frobeniusInner_frobeniusMinProj {m n : Type*} [Fintype m] [Fintype n]
    {C : Matrix m n ℝ} (hC : C ≠ 0) (X₀ : Matrix m n ℝ) (b : ℝ) :
    frobeniusInner C (frobeniusMinProj C X₀ b) = b := by
  have hCC : frobeniusInner C C ≠ 0 :=
    ((frobeniusNormSq_pos_iff C).mpr hC).ne'
  rw [frobeniusMinProj_def, frobeniusInner_add_right, frobeniusInner_smul_right,
    div_mul_cancel₀ _ hCC]
  ring

/-- Exact Pythagorean identity for `frobeniusMinProj`: for `C ≠ 0` and any feasible matrix `X`
satisfying `C : X = b`, `‖X - X₀‖_F^2 = ‖X^\star - X₀‖_F^2 + ‖X - X^\star‖_F^2`. -/
theorem frobeniusMinProj_pythagoras {m n : Type*} [Fintype m] [Fintype n]
    {C X₀ X : Matrix m n ℝ} {b : ℝ} (hC : C ≠ 0) (hX : frobeniusInner C X = b) :
    frobeniusNormSq (X - X₀) =
      frobeniusNormSq (frobeniusMinProj C X₀ b - X₀) +
        frobeniusNormSq (X - frobeniusMinProj C X₀ b) := by
  let Xstar := frobeniusMinProj C X₀ b
  have hZ : frobeniusInner C (X - Xstar) = 0 := by
    rw [frobeniusInner_sub_right, hX, frobeniusInner_frobeniusMinProj hC, sub_self]
  have hdiff : Xstar - X₀ = ((b - frobeniusInner C X₀) / frobeniusInner C C) • C := by
    simp [Xstar, frobeniusMinProj_def]
  have horth : frobeniusInner (Xstar - X₀) (X - Xstar) = 0 := by
    rw [hdiff, frobeniusInner_smul_left, hZ, mul_zero]
  have hsplit : X - X₀ = (Xstar - X₀) + (X - Xstar) := by abel
  calc
    frobeniusNormSq (X - X₀)
      = frobeniusInner ((Xstar - X₀) + (X - Xstar)) ((Xstar - X₀) + (X - Xstar)) := by
          rw [frobeniusNormSq_def, hsplit]
    _ = frobeniusNormSq (Xstar - X₀) + frobeniusNormSq (X - Xstar) := by
          rw [frobeniusInner_add_left, frobeniusInner_add_right, frobeniusInner_add_right,
            frobeniusInner_comm (X - Xstar) (Xstar - X₀), horth, frobeniusNormSq_def,
            frobeniusNormSq_def]
          ring

/-- Unique constrained optimality of `frobeniusMinProj`: for `C ≠ 0`, `X^\star` satisfies
`C : X^\star = b` and uniquely minimizes `(1 / 2) * ‖X - X₀‖_F^2` over all matrices `X` with
`C : X = b`. -/
theorem frobeniusMinProj_unique_minimizer {m n : Type*} [Fintype m] [Fintype n]
    {C : Matrix m n ℝ} (hC : C ≠ 0) (X₀ : Matrix m n ℝ) (b : ℝ) :
    frobeniusInner C (frobeniusMinProj C X₀ b) = b ∧
      ∀ X : Matrix m n ℝ, frobeniusInner C X = b →
        (1 / 2 : ℝ) * frobeniusNormSq (frobeniusMinProj C X₀ b - X₀) ≤
            (1 / 2 : ℝ) * frobeniusNormSq (X - X₀) ∧
          ((1 / 2 : ℝ) * frobeniusNormSq (X - X₀) =
              (1 / 2 : ℝ) * frobeniusNormSq (frobeniusMinProj C X₀ b - X₀) ↔
            X = frobeniusMinProj C X₀ b) := by
  refine ⟨frobeniusInner_frobeniusMinProj hC X₀ b, fun X hX ↦ ?_⟩
  have hpyth := frobeniusMinProj_pythagoras (X₀ := X₀) hC hX
  have hnn := frobeniusNormSq_nonneg (X - frobeniusMinProj C X₀ b)
  refine ⟨by linarith, ?_⟩
  constructor
  · intro heq
    have hzero : frobeniusNormSq (X - frobeniusMinProj C X₀ b) = 0 := by linarith
    exact sub_eq_zero.mp ((frobeniusNormSq_eq_zero_iff _).mp hzero)
  · rintro rfl
    rfl

/-- Endpoint cofactor projector `P(A) = \mathrm{cof}(A) / (\mathrm{cof}(A) : \mathrm{cof}(A))`
associated with a `3 × 3` distortion matrix `A`. -/
noncomputable def cofactorProjector (A : Matrix (Fin 3) (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  (frobeniusNormSq A.cofactor)⁻¹ • A.cofactor

/-- Definitional equation for `cofactorProjector`. -/
theorem cofactorProjector_def (A : Matrix (Fin 3) (Fin 3) ℝ) :
    cofactorProjector A = (frobeniusNormSq A.cofactor)⁻¹ • A.cofactor := rfl

/-- Unit normalization `\mathrm{cof}(A) : P(A) = 1` whenever `\det A ≠ 0`. -/
@[simp]
theorem frobeniusInner_cofactor_cofactorProjector {A : Matrix (Fin 3) (Fin 3) ℝ}
    (hA : A.det ≠ 0) : frobeniusInner A.cofactor (cofactorProjector A) = 1 := by
  have hpos : frobeniusNormSq A.cofactor ≠ 0 :=
    ((frobeniusNormSq_pos_iff A.cofactor).mpr (cofactor_ne_zero_of_det_ne_zero hA)).ne'
  rw [cofactorProjector_def, frobeniusInner_smul_right, ← frobeniusNormSq_def,
    inv_mul_cancel₀ hpos]

/-- Rewriting `frobeniusMinProj` on `C = A.cofactor` in terms of `cofactorProjector A`. -/
theorem frobeniusMinProj_cofactor_eq (A X₀ : Matrix (Fin 3) (Fin 3) ℝ) (b : ℝ) :
    frobeniusMinProj A.cofactor X₀ b =
      X₀ + (b - frobeniusInner A.cofactor X₀) • cofactorProjector A := by
  rw [frobeniusMinProj_def, cofactorProjector_def, smul_smul, div_eq_mul_inv, frobeniusNormSq_def]

end FrobeniusProjection

/-! ### 3. Tensor Cross Product & Polynomial Two-State Determinant Algebra -/

section TensorCrossAndPolarization

/-- Three-dimensional alternating Levi-Civita symbol `ε_{ijk} ∈ {-1, 0, 1}` on `Fin 3`. -/
def leviCivita3 (i j k : Fin 3) : ℝ :=
  match i.1, j.1, k.1 with
  | 0, 1, 2 => 1
  | 1, 2, 0 => 1
  | 2, 0, 1 => 1
  | 0, 2, 1 => -1
  | 2, 1, 0 => -1
  | 1, 0, 2 => -1
  | _, _, _ => 0

/-- Definitional equation for `leviCivita3`. -/
theorem leviCivita3_def (i j k : Fin 3) :
    leviCivita3 i j k =
      match i.1, j.1, k.1 with
      | 0, 1, 2 => 1
      | 1, 2, 0 => 1
      | 2, 0, 1 => 1
      | 0, 2, 1 => -1
      | 2, 1, 0 => -1
      | 1, 0, 2 => -1
      | _, _, _ => 0 := rfl

/-- Cyclic invariance `ε_{ijk} = ε_{jki}` of `leviCivita3`. -/
theorem leviCivita3_cyclic (i j k : Fin 3) : leviCivita3 i j k = leviCivita3 j k i := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;> rfl

/-- Antisymmetry `ε_{jik} = -ε_{ijk}` in the first two indices of `leviCivita3`. -/
theorem leviCivita3_swap_first_two (i j k : Fin 3) : leviCivita3 j i k = -leviCivita3 i j k := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;> norm_num [leviCivita3]

/-- Antisymmetry `ε_{ikj} = -ε_{ijk}` in the last two indices of `leviCivita3`. -/
theorem leviCivita3_swap_last_two (i j k : Fin 3) : leviCivita3 i k j = -leviCivita3 i j k := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;> norm_num [leviCivita3]

/-- Bilinear symmetric tensor cross product
`(X ×_T Y)_{ij} = ∑_{p,q,r,s} ε_{ipq} ε_{jrs} X_{pr} Y_{qs}` on `3 × 3` real matrices. -/
def tensorCross (X Y : Matrix (Fin 3) (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    ∑ p : Fin 3, ∑ q : Fin 3, ∑ r : Fin 3, ∑ s : Fin 3,
      leviCivita3 i p q * leviCivita3 j r s * X p r * Y q s

/-- Entrywise expansion of `tensorCross`. -/
@[simp, grind =]
theorem tensorCross_apply (X Y : Matrix (Fin 3) (Fin 3) ℝ) (i j : Fin 3) :
    tensorCross X Y i j =
      ∑ p : Fin 3, ∑ q : Fin 3, ∑ r : Fin 3, ∑ s : Fin 3,
        leviCivita3 i p q * leviCivita3 j r s * X p r * Y q s := rfl

@[simp] private theorem leviCivita3_000 : leviCivita3 0 0 0 = 0 := rfl
@[simp] private theorem leviCivita3_001 : leviCivita3 0 0 1 = 0 := rfl
@[simp] private theorem leviCivita3_002 : leviCivita3 0 0 2 = 0 := rfl
@[simp] private theorem leviCivita3_010 : leviCivita3 0 1 0 = 0 := rfl
@[simp] private theorem leviCivita3_011 : leviCivita3 0 1 1 = 0 := rfl
@[simp] private theorem leviCivita3_012 : leviCivita3 0 1 2 = 1 := rfl
@[simp] private theorem leviCivita3_020 : leviCivita3 0 2 0 = 0 := rfl
@[simp] private theorem leviCivita3_021 : leviCivita3 0 2 1 = -1 := rfl
@[simp] private theorem leviCivita3_022 : leviCivita3 0 2 2 = 0 := rfl
@[simp] private theorem leviCivita3_100 : leviCivita3 1 0 0 = 0 := rfl
@[simp] private theorem leviCivita3_101 : leviCivita3 1 0 1 = 0 := rfl
@[simp] private theorem leviCivita3_102 : leviCivita3 1 0 2 = -1 := rfl
@[simp] private theorem leviCivita3_110 : leviCivita3 1 1 0 = 0 := rfl
@[simp] private theorem leviCivita3_111 : leviCivita3 1 1 1 = 0 := rfl
@[simp] private theorem leviCivita3_112 : leviCivita3 1 1 2 = 0 := rfl
@[simp] private theorem leviCivita3_120 : leviCivita3 1 2 0 = 1 := rfl
@[simp] private theorem leviCivita3_121 : leviCivita3 1 2 1 = 0 := rfl
@[simp] private theorem leviCivita3_122 : leviCivita3 1 2 2 = 0 := rfl
@[simp] private theorem leviCivita3_200 : leviCivita3 2 0 0 = 0 := rfl
@[simp] private theorem leviCivita3_201 : leviCivita3 2 0 1 = 1 := rfl
@[simp] private theorem leviCivita3_202 : leviCivita3 2 0 2 = 0 := rfl
@[simp] private theorem leviCivita3_210 : leviCivita3 2 1 0 = -1 := rfl
@[simp] private theorem leviCivita3_211 : leviCivita3 2 1 1 = 0 := rfl
@[simp] private theorem leviCivita3_212 : leviCivita3 2 1 2 = 0 := rfl
@[simp] private theorem leviCivita3_220 : leviCivita3 2 2 0 = 0 := rfl
@[simp] private theorem leviCivita3_221 : leviCivita3 2 2 1 = 0 := rfl
@[simp] private theorem leviCivita3_222 : leviCivita3 2 2 2 = 0 := rfl

private theorem tensorCross_apply_00 (X Y : Matrix (Fin 3) (Fin 3) ℝ) :
    tensorCross X Y 0 0 =
      X 1 1 * Y 2 2 - X 1 2 * Y 2 1 - X 2 1 * Y 1 2 + X 2 2 * Y 1 1 := by
  simp only [tensorCross_apply, Fin.sum_univ_three, leviCivita3_000, leviCivita3_001,
    leviCivita3_002, leviCivita3_010, leviCivita3_011, leviCivita3_012, leviCivita3_020,
    leviCivita3_021, leviCivita3_022]
  ring

private theorem tensorCross_apply_01 (X Y : Matrix (Fin 3) (Fin 3) ℝ) :
    tensorCross X Y 0 1 =
      X 1 2 * Y 2 0 - X 1 0 * Y 2 2 - X 2 2 * Y 1 0 + X 2 0 * Y 1 2 := by
  simp only [tensorCross_apply, Fin.sum_univ_three, leviCivita3_000, leviCivita3_001,
    leviCivita3_002, leviCivita3_010, leviCivita3_011, leviCivita3_012, leviCivita3_020,
    leviCivita3_021, leviCivita3_022, leviCivita3_100, leviCivita3_101, leviCivita3_102,
    leviCivita3_110, leviCivita3_111, leviCivita3_112, leviCivita3_120, leviCivita3_121,
    leviCivita3_122]
  ring

private theorem tensorCross_apply_02 (X Y : Matrix (Fin 3) (Fin 3) ℝ) :
    tensorCross X Y 0 2 =
      X 1 0 * Y 2 1 - X 1 1 * Y 2 0 - X 2 0 * Y 1 1 + X 2 1 * Y 1 0 := by
  simp only [tensorCross_apply, Fin.sum_univ_three, leviCivita3_000, leviCivita3_001,
    leviCivita3_002, leviCivita3_010, leviCivita3_011, leviCivita3_012, leviCivita3_020,
    leviCivita3_021, leviCivita3_022, leviCivita3_200, leviCivita3_201, leviCivita3_202,
    leviCivita3_210, leviCivita3_211, leviCivita3_212, leviCivita3_220, leviCivita3_221,
    leviCivita3_222]
  ring

private theorem tensorCross_apply_10 (X Y : Matrix (Fin 3) (Fin 3) ℝ) :
    tensorCross X Y 1 0 =
      X 2 1 * Y 0 2 - X 2 2 * Y 0 1 - X 0 1 * Y 2 2 + X 0 2 * Y 2 1 := by
  simp only [tensorCross_apply, Fin.sum_univ_three, leviCivita3_100, leviCivita3_101,
    leviCivita3_102, leviCivita3_110, leviCivita3_111, leviCivita3_112, leviCivita3_120,
    leviCivita3_121, leviCivita3_122, leviCivita3_000, leviCivita3_001, leviCivita3_002,
    leviCivita3_010, leviCivita3_011, leviCivita3_012, leviCivita3_020, leviCivita3_021,
    leviCivita3_022]
  ring

private theorem tensorCross_apply_11 (X Y : Matrix (Fin 3) (Fin 3) ℝ) :
    tensorCross X Y 1 1 =
      X 2 2 * Y 0 0 - X 2 0 * Y 0 2 - X 0 2 * Y 2 0 + X 0 0 * Y 2 2 := by
  simp only [tensorCross_apply, Fin.sum_univ_three, leviCivita3_100, leviCivita3_101,
    leviCivita3_102, leviCivita3_110, leviCivita3_111, leviCivita3_112, leviCivita3_120,
    leviCivita3_121, leviCivita3_122]
  ring

private theorem tensorCross_apply_12 (X Y : Matrix (Fin 3) (Fin 3) ℝ) :
    tensorCross X Y 1 2 =
      X 2 0 * Y 0 1 - X 2 1 * Y 0 0 - X 0 0 * Y 2 1 + X 0 1 * Y 2 0 := by
  simp only [tensorCross_apply, Fin.sum_univ_three, leviCivita3_100, leviCivita3_101,
    leviCivita3_102, leviCivita3_110, leviCivita3_111, leviCivita3_112, leviCivita3_120,
    leviCivita3_121, leviCivita3_122, leviCivita3_200, leviCivita3_201, leviCivita3_202,
    leviCivita3_210, leviCivita3_211, leviCivita3_212, leviCivita3_220, leviCivita3_221,
    leviCivita3_222]
  ring

private theorem tensorCross_apply_20 (X Y : Matrix (Fin 3) (Fin 3) ℝ) :
    tensorCross X Y 2 0 =
      X 0 1 * Y 1 2 - X 0 2 * Y 1 1 - X 1 1 * Y 0 2 + X 1 2 * Y 0 1 := by
  simp only [tensorCross_apply, Fin.sum_univ_three, leviCivita3_200, leviCivita3_201,
    leviCivita3_202, leviCivita3_210, leviCivita3_211, leviCivita3_212, leviCivita3_220,
    leviCivita3_221, leviCivita3_222, leviCivita3_000, leviCivita3_001, leviCivita3_002,
    leviCivita3_010, leviCivita3_011, leviCivita3_012, leviCivita3_020, leviCivita3_021,
    leviCivita3_022]
  ring

private theorem tensorCross_apply_21 (X Y : Matrix (Fin 3) (Fin 3) ℝ) :
    tensorCross X Y 2 1 =
      X 0 2 * Y 1 0 - X 0 0 * Y 1 2 - X 1 2 * Y 0 0 + X 1 0 * Y 0 2 := by
  simp only [tensorCross_apply, Fin.sum_univ_three, leviCivita3_200, leviCivita3_201,
    leviCivita3_202, leviCivita3_210, leviCivita3_211, leviCivita3_212, leviCivita3_220,
    leviCivita3_221, leviCivita3_222, leviCivita3_100, leviCivita3_101, leviCivita3_102,
    leviCivita3_110, leviCivita3_111, leviCivita3_112, leviCivita3_120, leviCivita3_121,
    leviCivita3_122]
  ring

private theorem tensorCross_apply_22 (X Y : Matrix (Fin 3) (Fin 3) ℝ) :
    tensorCross X Y 2 2 =
      X 0 0 * Y 1 1 - X 0 1 * Y 1 0 - X 1 0 * Y 0 1 + X 1 1 * Y 0 0 := by
  simp only [tensorCross_apply, Fin.sum_univ_three, leviCivita3_200, leviCivita3_201,
    leviCivita3_202, leviCivita3_210, leviCivita3_211, leviCivita3_212, leviCivita3_220,
    leviCivita3_221, leviCivita3_222]
  ring

/-- Left additivity of `tensorCross`. -/
@[simp]
theorem tensorCross_add_left (X₁ X₂ Y : Matrix (Fin 3) (Fin 3) ℝ) :
    tensorCross (X₁ + X₂) Y = tensorCross X₁ Y + tensorCross X₂ Y := by
  ext i j
  simp only [tensorCross_apply, Matrix.add_apply]
  have h1 : ∀ p q r s : Fin 3,
      leviCivita3 i p q * leviCivita3 j r s * (X₁ p r + X₂ p r) * Y q s =
        leviCivita3 i p q * leviCivita3 j r s * X₁ p r * Y q s +
          leviCivita3 i p q * leviCivita3 j r s * X₂ p r * Y q s := fun _ _ _ _ ↦ by ring
  simp_rw [h1, Finset.sum_add_distrib]

/-- Right additivity of `tensorCross`. -/
@[simp]
theorem tensorCross_add_right (X Y₁ Y₂ : Matrix (Fin 3) (Fin 3) ℝ) :
    tensorCross X (Y₁ + Y₂) = tensorCross X Y₁ + tensorCross X Y₂ := by
  ext i j
  simp only [tensorCross_apply, Matrix.add_apply]
  simp_rw [mul_add, Finset.sum_add_distrib]

/-- Left scalar homogeneity of `tensorCross`. -/
@[simp]
theorem tensorCross_smul_left (c : ℝ) (X Y : Matrix (Fin 3) (Fin 3) ℝ) :
    tensorCross (c • X) Y = c • tensorCross X Y := by
  ext i j
  simp only [tensorCross_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
    Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Right scalar homogeneity of `tensorCross`. -/
@[simp]
theorem tensorCross_smul_right (c : ℝ) (X Y : Matrix (Fin 3) (Fin 3) ℝ) :
    tensorCross X (c • Y) = c • tensorCross X Y := by
  ext i j
  simp only [tensorCross_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
    Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Left zero law for `tensorCross`. -/
@[simp]
theorem tensorCross_zero_left (Y : Matrix (Fin 3) (Fin 3) ℝ) : tensorCross 0 Y = 0 := by
  simpa using tensorCross_smul_left 0 0 Y

/-- Right zero law for `tensorCross`. -/
@[simp]
theorem tensorCross_zero_right (X : Matrix (Fin 3) (Fin 3) ℝ) : tensorCross X 0 = 0 := by
  simpa using tensorCross_smul_right 0 X 0

/-- Left negation law for `tensorCross`. -/
@[simp]
theorem tensorCross_neg_left (X Y : Matrix (Fin 3) (Fin 3) ℝ) :
    tensorCross (-X) Y = -tensorCross X Y := by
  simpa using tensorCross_smul_left (-1) X Y

/-- Right negation law for `tensorCross`. -/
@[simp]
theorem tensorCross_neg_right (X Y : Matrix (Fin 3) (Fin 3) ℝ) :
    tensorCross X (-Y) = -tensorCross X Y := by
  simpa using tensorCross_smul_right (-1) X Y

/-- Left subtraction law for `tensorCross`. -/
@[simp]
theorem tensorCross_sub_left (X₁ X₂ Y : Matrix (Fin 3) (Fin 3) ℝ) :
    tensorCross (X₁ - X₂) Y = tensorCross X₁ Y - tensorCross X₂ Y := by
  rw [sub_eq_add_neg, tensorCross_add_left, tensorCross_neg_left, sub_eq_add_neg]

/-- Right subtraction law for `tensorCross`. -/
@[simp]
theorem tensorCross_sub_right (X Y₁ Y₂ : Matrix (Fin 3) (Fin 3) ℝ) :
    tensorCross X (Y₁ - Y₂) = tensorCross X Y₁ - tensorCross X Y₂ := by
  rw [sub_eq_add_neg, tensorCross_add_right, tensorCross_neg_right, sub_eq_add_neg]

/-- Symmetry `X ×_T Y = Y ×_T X` of the tensor cross product. -/
theorem tensorCross_comm (X Y : Matrix (Fin 3) (Fin 3) ℝ) :
    tensorCross X Y = tensorCross Y X := by
  ext i j
  fin_cases i <;> fin_cases j
  · change tensorCross X Y 0 0 = tensorCross Y X 0 0
    rw [tensorCross_apply_00, tensorCross_apply_00]; ring
  · change tensorCross X Y 0 1 = tensorCross Y X 0 1
    rw [tensorCross_apply_01, tensorCross_apply_01]; ring
  · change tensorCross X Y 0 2 = tensorCross Y X 0 2
    rw [tensorCross_apply_02, tensorCross_apply_02]; ring
  · change tensorCross X Y 1 0 = tensorCross Y X 1 0
    rw [tensorCross_apply_10, tensorCross_apply_10]; ring
  · change tensorCross X Y 1 1 = tensorCross Y X 1 1
    rw [tensorCross_apply_11, tensorCross_apply_11]; ring
  · change tensorCross X Y 1 2 = tensorCross Y X 1 2
    rw [tensorCross_apply_12, tensorCross_apply_12]; ring
  · change tensorCross X Y 2 0 = tensorCross Y X 2 0
    rw [tensorCross_apply_20, tensorCross_apply_20]; ring
  · change tensorCross X Y 2 1 = tensorCross Y X 2 1
    rw [tensorCross_apply_21, tensorCross_apply_21]; ring
  · change tensorCross X Y 2 2 = tensorCross Y X 2 2
    rw [tensorCross_apply_22, tensorCross_apply_22]; ring

/-- Trilinear symmetry `(X ×_T Y) : Z = (X ×_T Z) : Y` of the tensor cross product with respect to
the Frobenius inner product. -/
theorem frobeniusInner_tensorCross_swap_right (X Y Z : Matrix (Fin 3) (Fin 3) ℝ) :
    frobeniusInner (tensorCross X Y) Z = frobeniusInner (tensorCross X Z) Y := by
  simp only [frobeniusInner_def, Fin.sum_univ_three, tensorCross_apply_00, tensorCross_apply_01,
    tensorCross_apply_02, tensorCross_apply_10, tensorCross_apply_11, tensorCross_apply_12,
    tensorCross_apply_20, tensorCross_apply_21, tensorCross_apply_22]
  ring

/-- Trilinear symmetry `(X ×_T Y) : Z = (Y ×_T Z) : X` of the tensor cross product with respect to
the Frobenius inner product. -/
theorem frobeniusInner_tensorCross_swap_left (X Y Z : Matrix (Fin 3) (Fin 3) ℝ) :
    frobeniusInner (tensorCross X Y) Z = frobeniusInner (tensorCross Y Z) X := by
  rw [tensorCross_comm X Y, frobeniusInner_tensorCross_swap_right]

/-- Polynomial cofactor representation `\mathrm{cof}(X) = \frac{1}{2} (X ×_T X)` on `3 × 3` real
matrices. -/
theorem cofactor_eq_half_tensorCross (X : Matrix (Fin 3) (Fin 3) ℝ) :
    X.cofactor = (1 / 2 : ℝ) • tensorCross X X := by
  ext i j
  rw [Matrix.cofactor_apply, Matrix.adjugate_fin_three, Matrix.smul_apply, smul_eq_mul]
  fin_cases i <;> fin_cases j
  · change X 1 1 * X 2 2 - X 1 2 * X 2 1 = 1 / 2 * tensorCross X X 0 0
    rw [tensorCross_apply_00]; ring
  · change -(X 1 0 * X 2 2) + X 1 2 * X 2 0 = 1 / 2 * tensorCross X X 0 1
    rw [tensorCross_apply_01]; ring
  · change X 1 0 * X 2 1 - X 1 1 * X 2 0 = 1 / 2 * tensorCross X X 0 2
    rw [tensorCross_apply_02]; ring
  · change -(X 0 1 * X 2 2) + X 0 2 * X 2 1 = 1 / 2 * tensorCross X X 1 0
    rw [tensorCross_apply_10]; ring
  · change X 0 0 * X 2 2 - X 0 2 * X 2 0 = 1 / 2 * tensorCross X X 1 1
    rw [tensorCross_apply_11]; ring
  · change -(X 0 0 * X 2 1) + X 0 1 * X 2 0 = 1 / 2 * tensorCross X X 1 2
    rw [tensorCross_apply_12]; ring
  · change X 0 1 * X 1 2 - X 0 2 * X 1 1 = 1 / 2 * tensorCross X X 2 0
    rw [tensorCross_apply_20]; ring
  · change -(X 0 0 * X 1 2) + X 0 2 * X 1 0 = 1 / 2 * tensorCross X X 2 1
    rw [tensorCross_apply_21]; ring
  · change X 0 0 * X 1 1 - X 0 1 * X 1 0 = 1 / 2 * tensorCross X X 2 2
    rw [tensorCross_apply_22]; ring

/-- Polynomial determinant representation `\det X = \frac{1}{6} (X ×_T X) : X` on `3 × 3` real
matrices. -/
theorem det_eq_one_sixth_tensorCross (X : Matrix (Fin 3) (Fin 3) ℝ) :
    X.det = (1 / 6 : ℝ) * frobeniusInner (tensorCross X X) X := by
  have hcof : tensorCross X X = (2 : ℝ) • X.cofactor := by
    rw [cofactor_eq_half_tensorCross]
    ext i j
    simp
  rw [hcof, frobeniusInner_smul_left, frobeniusInner_cofactor_self]
  ring

/-- Conservative normal distortion flux `f_A(A, v; n) = (A v) ⊗ n`. -/
def normalDistortionFlux (A : Matrix (Fin 3) (Fin 3) ℝ) (v n : Fin 3 → ℝ) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  vecOuter (A *ᵥ v) n

/-- Definitional equation for `normalDistortionFlux`. -/
theorem normalDistortionFlux_def (A : Matrix (Fin 3) (Fin 3) ℝ) (v n : Fin 3 → ℝ) :
    normalDistortionFlux A v n = vecOuter (A *ᵥ v) n := rfl

/-- Entrywise evaluation of `normalDistortionFlux`. -/
@[simp, grind =]
theorem normalDistortionFlux_apply (A : Matrix (Fin 3) (Fin 3) ℝ) (v n : Fin 3 → ℝ)
    (i k : Fin 3) : normalDistortionFlux A v n i k = (A *ᵥ v) i * n k := rfl

/-- Physical normal determinant flux `h(A, v; n) = (\det A) (v ⬝ᵥ n)`. -/
def physDetFlux (A : Matrix (Fin 3) (Fin 3) ℝ) (v n : Fin 3 → ℝ) : ℝ :=
  A.det * (v ⬝ᵥ n)

/-- Definitional equation for `physDetFlux`. -/
@[simp, grind =]
theorem physDetFlux_def (A : Matrix (Fin 3) (Fin 3) ℝ) (v n : Fin 3 → ℝ) :
    physDetFlux A v n = A.det * (v ⬝ᵥ n) := rfl

/-- Cofactor contraction of `normalDistortionFlux` equals `physDetFlux`. -/
theorem frobeniusInner_cofactor_normalDistortionFlux (A : Matrix (Fin 3) (Fin 3) ℝ)
    (v n : Fin 3 → ℝ) :
    frobeniusInner A.cofactor (normalDistortionFlux A v n) = physDetFlux A v n :=
  frobeniusInner_cofactor_mulVec_vecOuter A v n

/-- Normal nonconservative distortion operator `B_n(v) X = (v ⬝ᵥ n) • X - (X v) ⊗ n`. -/
def normalNonconsOp (v n : Fin 3 → ℝ) (X : Matrix (Fin 3) (Fin 3) ℝ) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  (v ⬝ᵥ n) • X - vecOuter (X *ᵥ v) n

/-- Entrywise evaluation of `normalNonconsOp`. -/
@[simp, grind =]
theorem normalNonconsOp_apply (v n : Fin 3 → ℝ) (X : Matrix (Fin 3) (Fin 3) ℝ) (i k : Fin 3) :
    normalNonconsOp v n X i k = (v ⬝ᵥ n) * X i k - (X *ᵥ v) i * n k := rfl

/-- Additivity of `normalNonconsOp` in the matrix increment `X`. -/
@[simp]
theorem normalNonconsOp_add (v n : Fin 3 → ℝ) (X Y : Matrix (Fin 3) (Fin 3) ℝ) :
    normalNonconsOp v n (X + Y) = normalNonconsOp v n X + normalNonconsOp v n Y := by
  ext i k
  simp only [normalNonconsOp_apply, Matrix.add_apply, Matrix.add_mulVec, Pi.add_apply]
  ring

/-- Scalar homogeneity of `normalNonconsOp` in the matrix increment `X`. -/
@[simp]
theorem normalNonconsOp_smul (v n : Fin 3 → ℝ) (c : ℝ) (X : Matrix (Fin 3) (Fin 3) ℝ) :
    normalNonconsOp v n (c • X) = c • normalNonconsOp v n X := by
  ext i k
  simp only [normalNonconsOp_apply, Matrix.smul_apply, Matrix.smul_mulVec, Pi.smul_apply,
    smul_eq_mul]
  ring

/-- Quadratic jump polynomial `a_{ΔA} = (\mathrm{cof}(A_R) - \mathrm{cof}(A_L)) : (A_R - A_L)`. -/
def quadJumpPoly (AL AR : Matrix (Fin 3) (Fin 3) ℝ) : ℝ :=
  frobeniusInner (AR.cofactor - AL.cofactor) (AR - AL)

/-- Definitional equation for `quadJumpPoly`. -/
theorem quadJumpPoly_def (AL AR : Matrix (Fin 3) (Fin 3) ℝ) :
    quadJumpPoly AL AR = frobeniusInner (AR.cofactor - AL.cofactor) (AR - AL) := rfl

/-- Cubic jump polynomial `d_{ΔA} = \det(A_R - A_L)`. -/
def cubicJumpPoly (AL AR : Matrix (Fin 3) (Fin 3) ℝ) : ℝ :=
  (AR - AL).det

/-- Definitional equation for `cubicJumpPoly`. -/
theorem cubicJumpPoly_def (AL AR : Matrix (Fin 3) (Fin 3) ℝ) :
    cubicJumpPoly AL AR = (AR - AL).det := rfl

/-- Symmetry `quadJumpPoly AR AL = quadJumpPoly AL AR` under endpoint exchange. -/
theorem quadJumpPoly_swap (AL AR : Matrix (Fin 3) (Fin 3) ℝ) :
    quadJumpPoly AR AL = quadJumpPoly AL AR := by
  rw [quadJumpPoly_def, quadJumpPoly_def, ← neg_sub AR.cofactor AL.cofactor,
    ← neg_sub AR AL, frobeniusInner_neg_left, frobeniusInner_neg_right, neg_neg]

/-- Antisymmetry `cubicJumpPoly AR AL = -cubicJumpPoly AL AR` on `3 × 3` matrices. -/
theorem cubicJumpPoly_swap (AL AR : Matrix (Fin 3) (Fin 3) ℝ) :
    cubicJumpPoly AR AL = -cubicJumpPoly AL AR := by
  rw [cubicJumpPoly_def, cubicJumpPoly_def, ← neg_sub AR AL, Matrix.det_neg, Fintype.card_fin]
  norm_num

/-- Exact cofactor-jump polarization `\mathrm{cof}(A_R) - \mathrm{cof}(A_L) = A_c ×_T ΔA`, where
`A_c = \frac{1}{2} (A_L + A_R)` and `ΔA = A_R - A_L`. -/
theorem cofactor_sub_eq_tensorCross (AL AR : Matrix (Fin 3) (Fin 3) ℝ) :
    AR.cofactor - AL.cofactor = tensorCross ((1 / 2 : ℝ) • (AL + AR)) (AR - AL) := by
  rw [cofactor_eq_half_tensorCross AR, cofactor_eq_half_tensorCross AL, tensorCross_smul_left,
    tensorCross_add_left, tensorCross_sub_right, tensorCross_sub_right, tensorCross_comm AR AL]
  ext i j
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  ring

/-- Exact cofactor-average polarization
`\frac{1}{2}(\mathrm{cof}(A_L)+\mathrm{cof}(A_R)) = \mathrm{cof}(A_c)+\frac{1}{4}\mathrm{cof}(ΔA)`.
-/
theorem avg_cofactor_eq (AL AR : Matrix (Fin 3) (Fin 3) ℝ) :
    (1 / 2 : ℝ) • (AL.cofactor + AR.cofactor) =
      ((1 / 2 : ℝ) • (AL + AR)).cofactor + (1 / 4 : ℝ) • (AR - AL).cofactor := by
  rw [cofactor_eq_half_tensorCross AL, cofactor_eq_half_tensorCross AR,
    cofactor_eq_half_tensorCross ((1 / 2 : ℝ) • (AL + AR)),
    cofactor_eq_half_tensorCross (AR - AL), tensorCross_smul_left, tensorCross_smul_right,
    tensorCross_add_left, tensorCross_add_right, tensorCross_add_right, tensorCross_sub_left,
    tensorCross_sub_right, tensorCross_sub_right, tensorCross_comm AR AL]
  ext i j
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  ring

/-- Tensor-cross representation `a_{ΔA} = (A_c ×_T ΔA) : ΔA` of `quadJumpPoly`. -/
theorem quadJumpPoly_eq_tensorCross (AL AR : Matrix (Fin 3) (Fin 3) ℝ) :
    quadJumpPoly AL AR =
      frobeniusInner (tensorCross ((1 / 2 : ℝ) • (AL + AR)) (AR - AL)) (AR - AL) := by
  rw [quadJumpPoly_def, cofactor_sub_eq_tensorCross]

/-- Tensor-cross representation `d_{ΔA} = \frac{1}{6} (ΔA ×_T ΔA) : ΔA` of `cubicJumpPoly`. -/
theorem cubicJumpPoly_eq_tensorCross (AL AR : Matrix (Fin 3) (Fin 3) ℝ) :
    cubicJumpPoly AL AR =
      (1 / 6 : ℝ) * frobeniusInner (tensorCross (AR - AL) (AR - AL)) (AR - AL) :=
  det_eq_one_sixth_tensorCross (AR - AL)

/-- Exact two-state determinant polarization
`\det A_R - \det A_L = \mathrm{cof}(A_c) : ΔA + \frac{1}{4} \det(ΔA)`. -/
theorem det_sub_eq_polarization (AL AR : Matrix (Fin 3) (Fin 3) ℝ) :
    AR.det - AL.det =
      frobeniusInner ((1 / 2 : ℝ) • (AL + AR)).cofactor (AR - AL) +
        (1 / 4 : ℝ) * cubicJumpPoly AL AR := by
  let Ac := (1 / 2 : ℝ) • (AL + AR)
  let dA := AR - AL
  have hAR : AR = Ac + (1 / 2 : ℝ) • dA := by
    ext i j; simp only [Ac, dA, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  have hAL : AL = Ac - (1 / 2 : ℝ) • dA := by
    ext i j; simp only [Ac, dA, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  have hswap1 : frobeniusInner (tensorCross Ac dA) Ac = frobeniusInner (tensorCross Ac Ac) dA :=
    frobeniusInner_tensorCross_swap_right Ac dA Ac
  have hswap2 : frobeniusInner (tensorCross dA dA) Ac = frobeniusInner (tensorCross Ac dA) dA := by
    rw [frobeniusInner_tensorCross_swap_left dA dA Ac, tensorCross_comm dA Ac]
  change AR.det - AL.det = frobeniusInner Ac.cofactor dA + (1 / 4 : ℝ) * cubicJumpPoly AL AR
  rw [hAR, hAL, det_eq_one_sixth_tensorCross (Ac + (1 / 2 : ℝ) • dA),
    det_eq_one_sixth_tensorCross (Ac - (1 / 2 : ℝ) • dA),
    cofactor_eq_half_tensorCross Ac, cubicJumpPoly_def]
  have hdA : Ac + (1 / 2 : ℝ) • dA - (Ac - (1 / 2 : ℝ) • dA) = dA := by
    ext i j; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring
  rw [hdA, det_eq_one_sixth_tensorCross dA]
  simp only [tensorCross_add_left, tensorCross_add_right, tensorCross_sub_left,
    tensorCross_sub_right, tensorCross_smul_left, tensorCross_smul_right,
    frobeniusInner_add_left, frobeniusInner_add_right, frobeniusInner_sub_left,
    frobeniusInner_sub_right, frobeniusInner_smul_left, frobeniusInner_smul_right,
    tensorCross_comm dA Ac, hswap1, hswap2]
  ring

/-- Left-endpoint determinant linearization error:
`\mathrm{cof}(A_L) : ΔA = (\det A_R - \det A_L) - \frac{1}{2} (a_{ΔA} - d_{ΔA})`. -/
theorem frobeniusInner_cofactor_left_sub (AL AR : Matrix (Fin 3) (Fin 3) ℝ) :
    frobeniusInner AL.cofactor (AR - AL) =
      (AR.det - AL.det) - (1 / 2 : ℝ) * (quadJumpPoly AL AR - cubicJumpPoly AL AR) := by
  have hL : AL.cofactor =
      (1 / 2 : ℝ) • (AL.cofactor + AR.cofactor) - (1 / 2 : ℝ) • (AR.cofactor - AL.cofactor) := by
    ext i j
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  have hd : frobeniusInner (AR - AL).cofactor (AR - AL) = 3 * cubicJumpPoly AL AR :=
    frobeniusInner_cofactor_self (AR - AL)
  rw [hL, avg_cofactor_eq, frobeniusInner_sub_left, frobeniusInner_add_left,
    frobeniusInner_smul_left, frobeniusInner_smul_left, hd, det_sub_eq_polarization,
    quadJumpPoly_def]
  ring

/-- Right-endpoint determinant linearization error:
`\mathrm{cof}(A_R) : ΔA = (\det A_R - \det A_L) + \frac{1}{2} (a_{ΔA} + d_{ΔA})`. -/
theorem frobeniusInner_cofactor_right_sub (AL AR : Matrix (Fin 3) (Fin 3) ℝ) :
    frobeniusInner AR.cofactor (AR - AL) =
      (AR.det - AL.det) + (1 / 2 : ℝ) * (quadJumpPoly AL AR + cubicJumpPoly AL AR) := by
  have hdiff : frobeniusInner AR.cofactor (AR - AL) =
      frobeniusInner AL.cofactor (AR - AL) + quadJumpPoly AL AR := by
    rw [quadJumpPoly_def, frobeniusInner_sub_left]
    ring
  rw [hdiff, frobeniusInner_cofactor_left_sub]
  ring

end TensorCrossAndPolarization

end Papers.arxiv_2610_34755
