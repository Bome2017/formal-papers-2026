module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Davide Palitta, Mirjeta Pasha, "A Sketched
   Generalized Krylov Subspace Method for Large-Scale Regularization", arXiv:2606.18073 (v1),
   https://arxiv.org/abs/2606.18073. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.LinearAlgebra.SubspaceEmbedding

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Subspace Embeddings, Sketched Inner Products, and SRTT Operators

Deterministic subspace embedding calculus and subsampled randomized trigonometric transform (SRTT)
operators for sketched generalized Krylov subspace regularization:

1. **Subspace embeddings and inner-product distortion**: bridges between
   `Matrix.IsSubspaceEmbedding` (`PaperLib.NumericalAnalysis.LinearAlgebra.SubspaceEmbedding`),
   two-sided norm distortion `(1 - ε) ‖x‖₂² ≤ ‖S x‖₂² ≤ (1 + ε) ‖x‖₂²`, inner-product distortion
   `|⟪x, y⟫ - ⟪S x, S y⟫| ≤ ε ‖x‖₂ ‖y‖₂`, and the `Sᵀ S`-induced inner product and seminorm
   `‖x‖_{Sᵀ S}² = xᵀ Sᵀ S x`.
2. **Subsampled Randomized Trigonometric Transform (SRTT)**: matrix operator
   `srttMatrix s n D F signs = √(n / s) • (D * F * diag(signs))`, factorization into Rademacher
   diagonal, orthogonal transform, and row subsampling matrices, and tight-frame row orthonormality
   `S * Sᵀ = (n / s) • I_s`.

## Main declarations

- `Papers.«arxiv-2606.18073».sketchedInner`, `Papers.«arxiv-2606.18073».sketchedNormSq`,
  `Papers.«arxiv-2606.18073».sketchedNormSq_eq_dotProduct`,
  `Papers.«arxiv-2606.18073».subspaceEmbedding_norm_sq_bounds`,
  `Papers.«arxiv-2606.18073».subspaceEmbedding_inner_distortion`,
  `Papers.«arxiv-2606.18073».sketchedInner_posDef_on_subspace`.
- `Papers.«arxiv-2606.18073».srttMatrix`, `Papers.«arxiv-2606.18073».srttMatrix_mul_transpose`.

## Source correspondence

- `Current_GKSpreprint.tex` (`arXiv:2606.18073v1`), Section 2.2
  (Definition 1, Eqs. (11)–(13)).
-/

@[expose] public section

open scoped Matrix InnerProductSpace

namespace Papers.arxiv_2606_18073

/-! ### 1. Subspace Embeddings, Inner-Product Distortion, and `Sᵀ S`-Inner Product -/

section SubspaceEmbeddingBridge

variable {s n : Type*} [Fintype s] [Fintype n] [DecidableEq n]

/-- Sketched Euclidean inner product `⟪S x, S y⟫_ℝ = xᵀ Sᵀ S y` induced by `S : Matrix s n ℝ`. -/
noncomputable def sketchedInner (S : Matrix s n ℝ) (x y : EuclideanSpace ℝ n) : ℝ :=
  ⟪S.toEuclideanLin x, S.toEuclideanLin y⟫_ℝ

/-- Definitional expansion of `sketchedInner`. -/
theorem sketchedInner_def (S : Matrix s n ℝ) (x y : EuclideanSpace ℝ n) :
    sketchedInner S x y = ⟪S.toEuclideanLin x, S.toEuclideanLin y⟫_ℝ := rfl

/-- Symmetry of `sketchedInner`. -/
theorem sketchedInner_comm (S : Matrix s n ℝ) (x y : EuclideanSpace ℝ n) :
    sketchedInner S x y = sketchedInner S y x :=
  real_inner_comm _ _

/-- Squared sketched Euclidean norm `‖x‖_{Sᵀ S}² = ‖S x‖₂²`. -/
noncomputable def sketchedNormSq (S : Matrix s n ℝ) (x : EuclideanSpace ℝ n) : ℝ :=
  ‖S.toEuclideanLin x‖ ^ 2

/-- Definitional expansion of `sketchedNormSq`. -/
theorem sketchedNormSq_def (S : Matrix s n ℝ) (x : EuclideanSpace ℝ n) :
    sketchedNormSq S x = ‖S.toEuclideanLin x‖ ^ 2 := rfl

/-- `sketchedNormSq S x` equals `sketchedInner S x x`. -/
theorem sketchedNormSq_eq_sketchedInner (S : Matrix s n ℝ) (x : EuclideanSpace ℝ n) :
    sketchedNormSq S x = sketchedInner S x x :=
  (real_inner_self_eq_norm_sq _).symm

/-- Quadratic-form identity `‖x‖_{Sᵀ S}² = xᵀ (Sᵀ S) x`. -/
theorem sketchedNormSq_eq_dotProduct (S : Matrix s n ℝ) (x : EuclideanSpace ℝ n) :
    sketchedNormSq S x = x.ofLp ⬝ᵥ ((Sᵀ * S) *ᵥ x.ofLp) := by
  rw [sketchedNormSq_def, EuclideanSpace.norm_sq_eq, ← Matrix.mulVec_mulVec,
    Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, dotProduct]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [Real.norm_eq_abs, sq_abs, sq]
    rfl

/-- Two-sided squared-norm equivalence `(1 - ε) ‖x‖₂² ≤ ‖S x‖₂² ≤ (1 + ε) ‖x‖₂²` on `V` from
`Matrix.IsSubspaceEmbedding`. -/
theorem subspaceEmbedding_norm_sq_bounds {S : Matrix s n ℝ}
    {V : Submodule ℝ (EuclideanSpace ℝ n)} {ε : ℝ}
    (hS : S.IsSubspaceEmbedding V ε) {x : EuclideanSpace ℝ n} (hx : x ∈ V) :
    (1 - ε) * ‖x‖ ^ 2 ≤ sketchedNormSq S x ∧ sketchedNormSq S x ≤ (1 + ε) * ‖x‖ ^ 2 :=
  ⟨hS.le_norm_sq hx, hS.norm_sq_le hx⟩

/-- Inner-product distortion bound `|⟪x, y⟫ - ⟪S x, S y⟫| ≤ ε ‖x‖₂ ‖y‖₂` for all `x, y ∈ V`. -/
theorem subspaceEmbedding_inner_distortion {S : Matrix s n ℝ}
    {V : Submodule ℝ (EuclideanSpace ℝ n)} {ε : ℝ}
    (hS : S.IsSubspaceEmbedding V ε) {x y : EuclideanSpace ℝ n} (hx : x ∈ V) (hy : y ∈ V) :
    |⟪x, y⟫_ℝ - sketchedInner S x y| ≤ ε * ‖x‖ * ‖y‖ :=
  hS.abs_inner_sub_le hx hy

/-- Positive definiteness of `sketchedInner S` on `V` whenever `S.IsSubspaceEmbedding V ε`:
for `x ∈ V`, `0 ≤ sketchedNormSq S x` and `sketchedNormSq S x = 0 ↔ x = 0`. -/
theorem sketchedInner_posDef_on_subspace {S : Matrix s n ℝ}
    {V : Submodule ℝ (EuclideanSpace ℝ n)} {ε : ℝ}
    (hS : S.IsSubspaceEmbedding V ε) {x : EuclideanSpace ℝ n} (hx : x ∈ V) :
    0 ≤ sketchedNormSq S x ∧ (sketchedNormSq S x = 0 ↔ x = 0) := by
  refine ⟨sq_nonneg _, ⟨fun h0 ↦ ?_, fun hx0 ↦ by simp [sketchedNormSq_def, hx0]⟩⟩
  have hS0 : S.toEuclideanLin x = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp h0)
  exact hS.eq_zero_of_apply_eq_zero hx hS0

end SubspaceEmbeddingBridge

/-! ### 2. Subsampled Randomized Trigonometric Transform (SRTT) -/

section SRTT

/-- Subsampled Randomized Trigonometric Transform (SRTT) operator
`S = √(n / s) • (D * F * diag(signs)) ∈ ℝ^{s × n}` with row-subsampling matrix `D`, orthogonal
trigonometric transform `F`, and diagonal Rademacher sign vector `signs`. -/
noncomputable def srttMatrix (s n : ℕ) (D : Matrix (Fin s) (Fin n) ℝ)
    (F : Matrix (Fin n) (Fin n) ℝ) (signs : Fin n → ℝ) : Matrix (Fin s) (Fin n) ℝ :=
  Real.sqrt ((n : ℝ) / (s : ℝ)) • (D * F * Matrix.diagonal signs)

/-- Definitional expansion of `srttMatrix`. -/
theorem srttMatrix_def (s n : ℕ) (D : Matrix (Fin s) (Fin n) ℝ)
    (F : Matrix (Fin n) (Fin n) ℝ) (signs : Fin n → ℝ) :
    srttMatrix s n D F signs = Real.sqrt ((n : ℝ) / (s : ℝ)) • (D * F * Matrix.diagonal signs) :=
  rfl

/-- Tight-frame row-orthonormality of an SRTT matrix: if `F * Fᵀ = 1` (orthogonal transform),
`signs i ^ 2 = 1` (Rademacher signs `±1`), and `D * Dᵀ = 1` (distinct row selection), then
`S * Sᵀ = (n / s) • 1`. -/
theorem srttMatrix_mul_transpose (s n : ℕ) (D : Matrix (Fin s) (Fin n) ℝ)
    (F : Matrix (Fin n) (Fin n) ℝ) (signs : Fin n → ℝ)
    (hF : F * Fᵀ = 1) (hsigns : ∀ i : Fin n, signs i ^ 2 = 1) (hD : D * Dᵀ = 1) :
    srttMatrix s n D F signs * (srttMatrix s n D F signs)ᵀ =
      ((n : ℝ) / (s : ℝ)) • (1 : Matrix (Fin s) (Fin s) ℝ) := by
  have hE : Matrix.diagonal signs * (Matrix.diagonal signs)ᵀ = 1 := by
    rw [Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal]
    ext i j
    simp only [Matrix.diagonal_apply, Matrix.one_apply]
    split_ifs with hij
    · subst hij; simpa [sq] using hsigns i
    · rfl
  have hnonneg : 0 ≤ (n : ℝ) / (s : ℝ) := by positivity
  rw [srttMatrix_def, Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    ← sq, Real.sq_sqrt hnonneg]
  congr 1
  calc (D * F * Matrix.diagonal signs) * (D * F * Matrix.diagonal signs)ᵀ
      = D * F * (Matrix.diagonal signs * (Matrix.diagonal signs)ᵀ) * Fᵀ * Dᵀ := by
          simp only [Matrix.transpose_mul, Matrix.mul_assoc]
    _ = D * (F * Fᵀ) * Dᵀ := by rw [hE, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = D * Dᵀ := by rw [hF, Matrix.mul_one]
    _ = 1 := hD

end SRTT

end Papers.arxiv_2606_18073
