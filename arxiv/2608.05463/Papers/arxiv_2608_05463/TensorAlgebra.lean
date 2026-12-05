module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jeongmin Chae, Usama Saleem, Selin Bac,
   Shaama Mallikarjun Sharada, Urbashi Mitra, "Structured Tensor Approximation from Lateral
   Slice Sampling via Basis and Manifold Priors", arXiv:2608.05463,
   https://arxiv.org/abs/2608.05463. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import «Papers».arxiv_2608_05463.Defs

import PaperLib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Multilinear Tensor Algebra, Kronecker Unfoldings, and Symmetry Equivariance

Proves the fundamental multilinear identities used throughout the BMTA analysis:
* Mode-`k` unfolding formulas for mode-`k` products and three-mode Tucker products
  (`\eqref{eq:Kronecker_unfolding}`).
* Transpose, mixed-product, orthonormal-column, and spectral-norm properties of `kronMat`.
* Frobenius norm invariance across mode unfoldings and under orthonormal-column factor matrices,
  together with the multilinear Frobenius-spectral submultiplicative bound
  (`Sections/10-Appendix3.tex:49-55`).
* Exact `GL(r₁) × GL(r₂)` invariance of the reconstructed tensor `(groupActFactor Q R F).tensor =
  F.tensor` and orthogonal-group equivariance of the BMTA alternating gradient descent iterates
  (`Sections/05-Analysis.tex:5-25`).
* Preliminary bounds and bridges (`toTuckerDecomp_eval`, `rbfBandwidth_nonneg`,
  `multilinearRank_tuckerProd3_le`, `tensorSpectralNorm_le_tensorFrobNorm`) and directional
  Fréchet gradient identities for `bmtaObjective` (`hasDerivAt_bmtaObjective_G`,
  `hasDerivAt_bmtaObjective_mode1`, `hasDerivAt_bmtaObjective_X1`,
  `hasDerivAt_bmtaObjective_X1_of_sym`, `hasDerivAt_bmtaObjective_X2`).

## Main declarations

* `Papers.arxiv_2608_05463.tuckerProd3_tuckerProd3`, `tuckerProd3_one`: composition and identity
  laws for three-mode Tucker products.
* `Papers.arxiv_2608_05463.unfold1_tuckerProd3`, `unfold2_tuckerProd3`, `unfold3_tuckerProd3`,
  `unfold1_mode1Prod`, `unfold2_mode2Prod`, `unfold3_mode3Prod`: Kronecker unfolding identities.
* `Papers.arxiv_2608_05463.kronMat_transpose`, `kronMat_mul`, `kronMat_isOrthonormalCols`,
  `spectralNorm_kronMat`: flat-indexed Kronecker matrix identities.
* `Papers.arxiv_2608_05463.tensorFrobNorm_eq_frobeniusNorm_unfold1`,
  `tensorFrobNorm_eq_frobeniusNorm_unfold2`, `tensorFrobNorm_eq_frobeniusNorm_unfold3`,
  `tensorFrobNorm_nonneg`, `tensorFrobNorm_tuckerProd3_le`,
  `tensorFrobNorm_tuckerProd3_of_isOrthonormalCols`: Frobenius norm nonnegativity, unfolding
  invariance, and spectral submultiplicativity.
* `Papers.arxiv_2608_05463.tensor_groupActFactor`, `gradG_orthogonalAct`: group invariance
  and orthogonal gradient equivariance.
* `Papers.arxiv_2608_05463.toTuckerDecomp_eval`, `rbfBandwidth_nonneg`,
  `multilinearRank_tuckerProd3_le`, `tensorSpectralNorm_le_tensorFrobNorm`: Tucker evaluation
  bridge, bandwidth nonnegativity, multilinear rank bounds, and spectral-to-Frobenius bound.
* `Papers.arxiv_2608_05463.hasDerivAt_bmtaObjective_G`, `hasDerivAt_bmtaObjective_mode1`,
  `hasDerivAt_bmtaObjective_X1`, `hasDerivAt_bmtaObjective_X1_of_sym`,
  `hasDerivAt_bmtaObjective_X2`: directional derivatives of the BMTA objective.

## Source correspondence

* `Sections/03-Preliminary.tex`:
  - Tensor spectral vs. Frobenius bound (`L14-L23`) -> `tensorSpectralNorm_le_tensorFrobNorm`.
  - Definition 2 & Definition 3 (`L40-L59`) -> `toTuckerDecomp_eval`,
    `multilinearRank_tuckerProd3_le`.
  - Equation `\eqref{eq:Kronecker_unfolding}` (`L92-L104`) -> `unfold1_tuckerProd3`,
    `unfold2_tuckerProd3`, `unfold3_tuckerProd3`.
* `Sections/04-Problem_Formulation.tex`:
  - RBF bandwidth (`L107`) -> `rbfBandwidth_nonneg`.
  - Equations `\eqref{eq:optimization}`, `\eqref{eq:grad_G}`, `\eqref{eq:grad_X}` (`L137-L165`)
    -> `hasDerivAt_bmtaObjective_G`, `hasDerivAt_bmtaObjective_mode1`,
    `hasDerivAt_bmtaObjective_X1`, `hasDerivAt_bmtaObjective_X2`.
* `Sections/05-Analysis.tex`:
  - Factor transformation invariance (`L5-L25`) -> `tensor_groupActFactor`,
    `gradG_orthogonalAct`.
* `Sections/10-Appendix3.tex`:
  - Multilinear Tucker product identities (`L48-L55`) -> `tuckerProd3_tuckerProd3`,
    `tensorFrobNorm_tuckerProd3_le`.
-/

public section

namespace Papers.arxiv_2608_05463

open Matrix
open scoped Kronecker

section TuckerAlgebra

/-- Composition of two three-mode Tucker products (`Sections/10-Appendix3.tex:49-51`). -/
theorem tuckerProd3_tuckerProd3 {I₁ I₂ I₃ M₁ M₂ M₃ R₁ R₂ R₃ : ℕ}
    (S : Tensor3 R₁ R₂ R₃)
    (A₁ : Matrix (Fin M₁) (Fin R₁) ℝ)
    (A₂ : Matrix (Fin M₂) (Fin R₂) ℝ)
    (A₃ : Matrix (Fin M₃) (Fin R₃) ℝ)
    (X₁ : Matrix (Fin I₁) (Fin M₁) ℝ)
    (X₂ : Matrix (Fin I₂) (Fin M₂) ℝ)
    (X₃ : Matrix (Fin I₃) (Fin M₃) ℝ) :
    tuckerProd3 (tuckerProd3 S A₁ A₂ A₃) X₁ X₂ X₃ =
      tuckerProd3 S (X₁ * A₁) (X₂ * A₂) (X₃ * A₃) := by
  ext i₁ i₂ i₃
  simp only [tuckerProd3_apply, Matrix.mul_apply]
  have hL :
      (∑ k₁ : Fin M₁, ∑ k₂ : Fin M₂, ∑ k₃ : Fin M₃,
        X₁ i₁ k₁ * X₂ i₂ k₂ * X₃ i₃ k₃ *
          ∑ j₁ : Fin R₁, ∑ j₂ : Fin R₂, ∑ j₃ : Fin R₃,
            A₁ k₁ j₁ * A₂ k₂ j₂ * A₃ k₃ j₃ * S j₁ j₂ j₃) =
      ∑ p : (Fin M₁ × Fin M₂ × Fin M₃) × (Fin R₁ × Fin R₂ × Fin R₃),
        X₁ i₁ p.1.1 * X₂ i₂ p.1.2.1 * X₃ i₃ p.1.2.2 *
          (A₁ p.1.1 p.2.1 * A₂ p.1.2.1 p.2.2.1 * A₃ p.1.2.2 p.2.2.2 * S p.2.1 p.2.2.1 p.2.2.2) := by
    simp only [Fintype.sum_prod_type, Finset.mul_sum]
  have hR :
      (∑ j₁ : Fin R₁, ∑ j₂ : Fin R₂, ∑ j₃ : Fin R₃,
        (∑ k₁ : Fin M₁, X₁ i₁ k₁ * A₁ k₁ j₁) *
          (∑ k₂ : Fin M₂, X₂ i₂ k₂ * A₂ k₂ j₂) *
          (∑ k₃ : Fin M₃, X₃ i₃ k₃ * A₃ k₃ j₃) * S j₁ j₂ j₃) =
      ∑ p : (Fin R₁ × Fin R₂ × Fin R₃) × (Fin M₁ × Fin M₂ × Fin M₃),
        X₁ i₁ p.2.1 * X₂ i₂ p.2.2.1 * X₃ i₃ p.2.2.2 *
          (A₁ p.2.1 p.1.1 * A₂ p.2.2.1 p.1.2.1 * A₃ p.2.2.2 p.1.2.2 * S p.1.1 p.1.2.1 p.1.2.2) := by
    simp only [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun j₁ _ ↦ Finset.sum_congr rfl fun j₂ _ ↦
      Finset.sum_congr rfl fun j₃ _ ↦ ?_
    simp only [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin M₃)))]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k₁ _ ↦ Finset.sum_congr rfl fun k₂ _ ↦
      Finset.sum_congr rfl fun k₃ _ ↦ by ring
  rw [hL, hR]
  exact (Equiv.prodComm (Fin M₁ × Fin M₂ × Fin M₃) (Fin R₁ × Fin R₂ × Fin R₃)).sum_comp
    (fun p : (Fin R₁ × Fin R₂ × Fin R₃) × (Fin M₁ × Fin M₂ × Fin M₃) ↦
      X₁ i₁ p.2.1 * X₂ i₂ p.2.2.1 * X₃ i₃ p.2.2.2 *
        (A₁ p.2.1 p.1.1 * A₂ p.2.2.1 p.1.2.1 * A₃ p.2.2.2 p.1.2.2 * S p.1.1 p.1.2.1 p.1.2.2))

/-- Three-mode Tucker product with identity factor matrices is the identity. -/
@[simp] theorem tuckerProd3_one {I₁ I₂ I₃ : ℕ} (S : Tensor3 I₁ I₂ I₃) :
    tuckerProd3 S 1 1 1 = S := by
  ext i₁ i₂ i₃; simp [tuckerProd3_apply, Matrix.one_apply]

/-- Additivity of `tuckerProd3` in the core tensor. -/
theorem tuckerProd3_add_core {I₁ I₂ I₃ R₁ R₂ R₃ : ℕ}
    (S₁ S₂ : Tensor3 R₁ R₂ R₃) (A₁ : Matrix (Fin I₁) (Fin R₁) ℝ)
    (A₂ : Matrix (Fin I₂) (Fin R₂) ℝ) (A₃ : Matrix (Fin I₃) (Fin R₃) ℝ) :
    tuckerProd3 (S₁ + S₂) A₁ A₂ A₃ = tuckerProd3 S₁ A₁ A₂ A₃ + tuckerProd3 S₂ A₁ A₂ A₃ := by
  ext i₁ i₂ i₃; simp only [tuckerProd3_apply, Pi.add_apply, mul_add, Finset.sum_add_distrib]

/-- Subtraction of `tuckerProd3` in the core tensor. -/
theorem tuckerProd3_sub_core {I₁ I₂ I₃ R₁ R₂ R₃ : ℕ}
    (S₁ S₂ : Tensor3 R₁ R₂ R₃) (A₁ : Matrix (Fin I₁) (Fin R₁) ℝ)
    (A₂ : Matrix (Fin I₂) (Fin R₂) ℝ) (A₃ : Matrix (Fin I₃) (Fin R₃) ℝ) :
    tuckerProd3 (S₁ - S₂) A₁ A₂ A₃ = tuckerProd3 S₁ A₁ A₂ A₃ - tuckerProd3 S₂ A₁ A₂ A₃ := by
  ext i₁ i₂ i₃; simp only [tuckerProd3_apply, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]

/-- Scalar multiplication of `tuckerProd3` in the core tensor. -/
theorem tuckerProd3_smul_core {I₁ I₂ I₃ R₁ R₂ R₃ : ℕ}
    (c : ℝ) (S : Tensor3 R₁ R₂ R₃) (A₁ : Matrix (Fin I₁) (Fin R₁) ℝ)
    (A₂ : Matrix (Fin I₂) (Fin R₂) ℝ) (A₃ : Matrix (Fin I₃) (Fin R₃) ℝ) :
    tuckerProd3 (c • S) A₁ A₂ A₃ = c • tuckerProd3 S A₁ A₂ A₃ := by
  ext i₁ i₂ i₃
  simp only [tuckerProd3_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
    Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Subtraction of `tuckerProd3` in the first factor matrix. -/
theorem tuckerProd3_sub_left {I₁ I₂ I₃ R₁ R₂ R₃ : ℕ}
    (S : Tensor3 R₁ R₂ R₃) (A₁ B₁ : Matrix (Fin I₁) (Fin R₁) ℝ)
    (A₂ : Matrix (Fin I₂) (Fin R₂) ℝ) (A₃ : Matrix (Fin I₃) (Fin R₃) ℝ) :
    tuckerProd3 S (A₁ - B₁) A₂ A₃ = tuckerProd3 S A₁ A₂ A₃ - tuckerProd3 S B₁ A₂ A₃ := by
  ext i₁ i₂ i₃
  simp only [tuckerProd3_apply, Matrix.sub_apply, sub_mul, Finset.sum_sub_distrib, Pi.sub_apply]

/-- Subtraction of `tuckerProd3` in the second factor matrix. -/
theorem tuckerProd3_sub_mid {I₁ I₂ I₃ R₁ R₂ R₃ : ℕ}
    (S : Tensor3 R₁ R₂ R₃) (A₁ : Matrix (Fin I₁) (Fin R₁) ℝ)
    (A₂ B₂ : Matrix (Fin I₂) (Fin R₂) ℝ) (A₃ : Matrix (Fin I₃) (Fin R₃) ℝ) :
    tuckerProd3 S A₁ (A₂ - B₂) A₃ = tuckerProd3 S A₁ A₂ A₃ - tuckerProd3 S A₁ B₂ A₃ := by
  ext i₁ i₂ i₃
  simp only [tuckerProd3_apply, Matrix.sub_apply, Pi.sub_apply, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
    Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Subtraction of `tuckerProd3` in the third factor matrix. -/
theorem tuckerProd3_sub_right {I₁ I₂ I₃ R₁ R₂ R₃ : ℕ}
    (S : Tensor3 R₁ R₂ R₃) (A₁ : Matrix (Fin I₁) (Fin R₁) ℝ)
    (A₂ : Matrix (Fin I₂) (Fin R₂) ℝ) (A₃ B₃ : Matrix (Fin I₃) (Fin R₃) ℝ) :
    tuckerProd3 S A₁ A₂ (A₃ - B₃) = tuckerProd3 S A₁ A₂ A₃ - tuckerProd3 S A₁ A₂ B₃ := by
  ext i₁ i₂ i₃
  simp only [tuckerProd3_apply, Matrix.sub_apply, Pi.sub_apply, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
    Finset.sum_congr rfl fun _ _ ↦ by ring

end TuckerAlgebra

section KroneckerAndUnfoldings

/-- Transpose of `kronMat`. -/
@[simp] theorem kronMat_transpose {l m n p : ℕ}
    (A : Matrix (Fin l) (Fin m) ℝ) (B : Matrix (Fin n) (Fin p) ℝ) :
    (kronMat A B)ᵀ = kronMat Aᵀ Bᵀ := by
  ext row col; simp [kronMat_apply]

/-- Mixed-product property `(A ⊗ B) * (C ⊗ D) = (A * C) ⊗ (B * D)` for `kronMat`. -/
theorem kronMat_mul {l m k n p q : ℕ}
    (A : Matrix (Fin l) (Fin m) ℝ) (B : Matrix (Fin n) (Fin p) ℝ)
    (C : Matrix (Fin m) (Fin k) ℝ) (D : Matrix (Fin p) (Fin q) ℝ) :
    kronMat A B * kronMat C D = kronMat (A * C) (B * D) := by
  ext row col
  simp only [Matrix.mul_apply, kronMat_apply]
  rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
  simp only [finProdFinEquiv.symm_apply_apply, Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Kronecker product of identity matrices is the identity matrix. -/
@[simp] theorem kronMat_one {m n : ℕ} :
    kronMat (1 : Matrix (Fin m) (Fin m) ℝ) (1 : Matrix (Fin n) (Fin n) ℝ) = 1 := by
  ext row col
  simp only [kronMat_apply, Matrix.one_apply]
  by_cases h : row = col
  · subst h; simp
  · have hpair : finProdFinEquiv.symm row ≠ finProdFinEquiv.symm col :=
      fun heq ↦ h (finProdFinEquiv.symm.injective heq)
    simp only [h, ↓reduceIte, mul_eq_zero, ite_eq_right_iff, one_ne_zero, imp_false]
    by_cases h2 : (finProdFinEquiv.symm row).2 = (finProdFinEquiv.symm col).2
    · right; intro h1; exact hpair (Prod.ext h1 h2)
    · left; exact h2

/-- `kronMat A B` is a row/column permutation of `A ⊗ₖ B`. -/
theorem kronMat_eq_submatrix_kronecker {l m n p : ℕ}
    (A : Matrix (Fin l) (Fin m) ℝ) (B : Matrix (Fin n) (Fin p) ℝ) :
    kronMat A B =
      (A ⊗ₖ B).submatrix
        (fun row ↦ (Equiv.prodComm (Fin n) (Fin l)) (finProdFinEquiv.symm row))
        (fun col ↦ (Equiv.prodComm (Fin p) (Fin m)) (finProdFinEquiv.symm col)) := by
  ext row col; simp [kronMat_apply]

/-- `kronMat` preserves `IsOrthonormalCols`. -/
theorem kronMat_isOrthonormalCols {l m n p : ℕ}
    {A : Matrix (Fin l) (Fin m) ℝ} {B : Matrix (Fin n) (Fin p) ℝ}
    (hA : A.IsOrthonormalCols) (hB : B.IsOrthonormalCols) :
    (kronMat A B).IsOrthonormalCols := by
  rw [Matrix.isOrthonormalCols_iff, kronMat_transpose, kronMat_mul,
    Matrix.isOrthonormalCols_iff.mp hA, Matrix.isOrthonormalCols_iff.mp hB, kronMat_one]

private lemma spectralNorm_kronecker_one {l m n : ℕ} (A : Matrix (Fin l) (Fin m) ℝ) :
    Matrix.spectralNorm (A ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℝ)) ≤ Matrix.spectralNorm A := by
  rw [Matrix.spectralNorm_le_iff (Matrix.spectralNorm_nonneg A)]
  intro v
  have hsq : ‖(A ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℝ)).toEuclideanLin v‖ ^ 2 ≤
      (Matrix.spectralNorm A * ‖v‖) ^ 2 := by
    simp only [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs]
    rw [Fintype.sum_prod_type_right]
    have hslice : ∀ j : Fin n,
        ∑ i : Fin l,
          ((A ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℝ)).toEuclideanLin v).ofLp (i, j) ^ 2 ≤
          Matrix.spectralNorm A ^ 2 * ∑ k : Fin m, (v.ofLp (k, j)) ^ 2 := by
      intro j
      let vj : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 (fun k ↦ v.ofLp (k, j))
      have hrow : ∀ i : Fin l,
          ((A ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℝ)).toEuclideanLin v).ofLp (i, j) =
            (A.toEuclideanLin vj).ofLp i := by
        intro i
        simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, WithLp.ofLp_toLp,
          Matrix.mulVec, dotProduct, vj]
        rw [Fintype.sum_prod_type]
        exact Finset.sum_congr rfl fun k _ ↦ by simp [Matrix.one_apply]
      simp_rw [hrow]
      have hsq' : ‖A.toEuclideanLin vj‖ ^ 2 ≤ (Matrix.spectralNorm A * ‖vj‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (Matrix.norm_toEuclideanLin_le_spectralNorm A vj) 2
      simpa [EuclideanSpace.norm_sq_eq, mul_pow, vj] using hsq'
    calc ∑ j : Fin n, ∑ i : Fin l,
          ((A ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℝ)).toEuclideanLin v).ofLp (i, j) ^ 2
        ≤ ∑ j : Fin n, Matrix.spectralNorm A ^ 2 * ∑ k : Fin m, (v.ofLp (k, j)) ^ 2 :=
          Finset.sum_le_sum fun j _ ↦ hslice j
      _ = (Matrix.spectralNorm A * ‖v‖) ^ 2 := by
          rw [← Finset.mul_sum, mul_pow, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type_right]
          simp
  nlinarith [norm_nonneg ((A ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℝ)).toEuclideanLin v),
    mul_nonneg (Matrix.spectralNorm_nonneg A) (norm_nonneg v)]

private lemma spectralNorm_one_kronecker {m n p : ℕ} (B : Matrix (Fin n) (Fin p) ℝ) :
    Matrix.spectralNorm ((1 : Matrix (Fin m) (Fin m) ℝ) ⊗ₖ B) ≤ Matrix.spectralNorm B := by
  rw [Matrix.spectralNorm_le_iff (Matrix.spectralNorm_nonneg B)]
  intro v
  have hsq : ‖((1 : Matrix (Fin m) (Fin m) ℝ) ⊗ₖ B).toEuclideanLin v‖ ^ 2 ≤
      (Matrix.spectralNorm B * ‖v‖) ^ 2 := by
    simp only [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs]
    rw [Fintype.sum_prod_type]
    have hslice : ∀ i : Fin m,
        ∑ j : Fin n,
          (((1 : Matrix (Fin m) (Fin m) ℝ) ⊗ₖ B).toEuclideanLin v).ofLp (i, j) ^ 2 ≤
          Matrix.spectralNorm B ^ 2 * ∑ k : Fin p, (v.ofLp (i, k)) ^ 2 := by
      intro i
      let vi : EuclideanSpace ℝ (Fin p) := WithLp.toLp 2 (fun k ↦ v.ofLp (i, k))
      have hrow : ∀ j : Fin n,
          (((1 : Matrix (Fin m) (Fin m) ℝ) ⊗ₖ B).toEuclideanLin v).ofLp (i, j) =
            (B.toEuclideanLin vi).ofLp j := by
        intro j
        simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, WithLp.ofLp_toLp,
          Matrix.mulVec, dotProduct, vi]
        rw [Fintype.sum_prod_type]
        simp [Matrix.one_apply]
      simp_rw [hrow]
      have hsq' : ‖B.toEuclideanLin vi‖ ^ 2 ≤ (Matrix.spectralNorm B * ‖vi‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (Matrix.norm_toEuclideanLin_le_spectralNorm B vi) 2
      simpa [EuclideanSpace.norm_sq_eq, mul_pow, vi] using hsq'
    calc ∑ i : Fin m, ∑ j : Fin n,
          (((1 : Matrix (Fin m) (Fin m) ℝ) ⊗ₖ B).toEuclideanLin v).ofLp (i, j) ^ 2
        ≤ ∑ i : Fin m, Matrix.spectralNorm B ^ 2 * ∑ k : Fin p, (v.ofLp (i, k)) ^ 2 :=
          Finset.sum_le_sum fun i _ ↦ hslice i
      _ = (Matrix.spectralNorm B * ‖v‖) ^ 2 := by
          rw [← Finset.mul_sum, mul_pow, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
          simp
  nlinarith [norm_nonneg (((1 : Matrix (Fin m) (Fin m) ℝ) ⊗ₖ B).toEuclideanLin v),
    mul_nonneg (Matrix.spectralNorm_nonneg B) (norm_nonneg v)]

private lemma spectralNorm_submatrix_equiv {α β γ δ : Type*}
    [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
    [DecidableEq β] [DecidableEq δ]
    (M : Matrix γ δ ℝ) (e₁ : α ≃ γ) (e₂ : β ≃ δ) :
    Matrix.spectralNorm (M.submatrix e₁ e₂) ≤ Matrix.spectralNorm M := by
  rw [Matrix.spectralNorm_le_iff (Matrix.spectralNorm_nonneg M)]
  intro x
  let y : EuclideanSpace ℝ δ := WithLp.toLp 2 (fun j ↦ x.ofLp (e₂.symm j))
  have hy : ‖y‖ = ‖x‖ := by
    simp only [EuclideanSpace.norm_eq]
    exact congrArg Real.sqrt (Equiv.sum_comp e₂.symm (fun k ↦ ‖x.ofLp k‖ ^ 2))
  have hvec : ‖(M.submatrix e₁ e₂).toEuclideanLin x‖ = ‖M.toEuclideanLin y‖ := by
    simp only [EuclideanSpace.norm_eq]
    congr 1
    rw [← e₁.sum_comp]
    refine Finset.sum_congr rfl fun r _ ↦ congrArg (· ^ 2) ?_
    simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, WithLp.ofLp_toLp,
      Matrix.mulVec, dotProduct, Matrix.submatrix_apply, y]
    rw [← e₂.sum_comp]
    simp only [Equiv.symm_apply_apply]
  rw [hvec, ← hy]
  exact Matrix.norm_toEuclideanLin_le_spectralNorm M y

/-- Spectral norm of `kronMat A B` equals `‖A‖₂ * ‖B‖₂`. -/
theorem spectralNorm_kronMat {l m n p : ℕ}
    (A : Matrix (Fin l) (Fin m) ℝ) (B : Matrix (Fin n) (Fin p) ℝ) :
    Matrix.spectralNorm (kronMat A B) = Matrix.spectralNorm A * Matrix.spectralNorm B := by
  let e₁ : Fin (n * l) ≃ Fin l × Fin n :=
    finProdFinEquiv.symm.trans (Equiv.prodComm (Fin n) (Fin l))
  let e₂ : Fin (p * m) ≃ Fin m × Fin p :=
    finProdFinEquiv.symm.trans (Equiv.prodComm (Fin p) (Fin m))
  have h1 : Matrix.spectralNorm (kronMat A B) = Matrix.spectralNorm (A ⊗ₖ B) := by
    rw [kronMat_eq_submatrix_kronecker A B]
    refine le_antisymm (spectralNorm_submatrix_equiv (A ⊗ₖ B) e₁ e₂) ?_
    have hsub : ((A ⊗ₖ B).submatrix e₁ e₂).submatrix e₁.symm e₂.symm = A ⊗ₖ B := by
      ext r c; simp
    conv_lhs => rw [← hsub]
    exact spectralNorm_submatrix_equiv ((A ⊗ₖ B).submatrix e₁ e₂) e₁.symm e₂.symm
  rw [h1]
  refine le_antisymm ?_ ?_
  · have hfactor : A ⊗ₖ B = (A ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℝ)) *
        ((1 : Matrix (Fin m) (Fin m) ℝ) ⊗ₖ B) := by
      rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
    rw [hfactor]
    exact (Matrix.spectralNorm_mul_le _ _).trans (mul_le_mul (spectralNorm_kronecker_one A)
      (spectralNorm_one_kronecker B) (Matrix.spectralNorm_nonneg _) (Matrix.spectralNorm_nonneg _))
  · by_cases hB0 : Matrix.spectralNorm B = 0
    · simp [hB0, Matrix.spectralNorm_nonneg]
    · by_cases hA0 : Matrix.spectralNorm A = 0
      · simp [hA0, Matrix.spectralNorm_nonneg]
      · have hle : ∀ u : EuclideanSpace ℝ (Fin m), ∀ v : EuclideanSpace ℝ (Fin p),
            ‖A.toEuclideanLin u‖ * ‖B.toEuclideanLin v‖ ≤
              Matrix.spectralNorm (A ⊗ₖ B) * (‖u‖ * ‖v‖) := by
          intro u v
          let uv : EuclideanSpace ℝ (Fin m × Fin p) :=
            WithLp.toLp 2 (fun ij ↦ u.ofLp ij.1 * v.ofLp ij.2)
          have huv_norm : ‖uv‖ = ‖u‖ * ‖v‖ := by
            have hsq : ‖uv‖ ^ 2 = (‖u‖ * ‖v‖) ^ 2 := by
              simp only [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs, mul_pow, uv]
              rw [Fintype.sum_prod_type, Finset.sum_mul]
              exact Finset.sum_congr rfl fun i _ ↦ by rw [Finset.mul_sum]
            nlinarith [norm_nonneg uv, norm_nonneg u, norm_nonneg v,
              mul_nonneg (norm_nonneg u) (norm_nonneg v)]
          have hout_norm : ‖(A ⊗ₖ B).toEuclideanLin uv‖ =
              ‖A.toEuclideanLin u‖ * ‖B.toEuclideanLin v‖ := by
            have hsq : ‖(A ⊗ₖ B).toEuclideanLin uv‖ ^ 2 =
                (‖A.toEuclideanLin u‖ * ‖B.toEuclideanLin v‖) ^ 2 := by
              simp only [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs, mul_pow,
                Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, uv]
              rw [Fintype.sum_prod_type, Finset.sum_mul]
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              have hprod : ∑ x : Fin m × Fin p,
                  (A ⊗ₖ B) (i, j) x * (u.ofLp x.1 * v.ofLp x.2) =
                  (∑ a : Fin m, A i a * u.ofLp a) * (∑ b : Fin p, B j b * v.ofLp b) := by
                rw [Fintype.sum_prod_type, Finset.sum_mul]
                refine Finset.sum_congr rfl fun a _ ↦ ?_
                rw [Finset.mul_sum]
                exact Finset.sum_congr rfl fun b _ ↦ by simp only [Matrix.kronecker_apply]; ring
              rw [hprod]; ring
            nlinarith [norm_nonneg ((A ⊗ₖ B).toEuclideanLin uv), norm_nonneg (A.toEuclideanLin u),
              norm_nonneg (B.toEuclideanLin v),
              mul_nonneg (norm_nonneg (A.toEuclideanLin u)) (norm_nonneg (B.toEuclideanLin v))]
          calc ‖A.toEuclideanLin u‖ * ‖B.toEuclideanLin v‖
              = ‖(A ⊗ₖ B).toEuclideanLin uv‖ := hout_norm.symm
            _ ≤ Matrix.spectralNorm (A ⊗ₖ B) * ‖uv‖ :=
                Matrix.norm_toEuclideanLin_le_spectralNorm (A ⊗ₖ B) uv
            _ = Matrix.spectralNorm (A ⊗ₖ B) * (‖u‖ * ‖v‖) := by rw [huv_norm]
        have hBbound : ∀ v : EuclideanSpace ℝ (Fin p),
            Matrix.spectralNorm A * ‖B.toEuclideanLin v‖ ≤
              Matrix.spectralNorm (A ⊗ₖ B) * ‖v‖ := by
          intro v
          by_cases hv : ‖B.toEuclideanLin v‖ = 0
          · simp [hv, mul_nonneg (Matrix.spectralNorm_nonneg _) (norm_nonneg _)]
          · have hvpos : 0 < ‖B.toEuclideanLin v‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hv)
            have hc : 0 ≤ Matrix.spectralNorm (A ⊗ₖ B) * ‖v‖ / ‖B.toEuclideanLin v‖ :=
              div_nonneg (mul_nonneg (Matrix.spectralNorm_nonneg _) (norm_nonneg v)) (norm_nonneg _)
            have hA : Matrix.spectralNorm A ≤
                Matrix.spectralNorm (A ⊗ₖ B) * ‖v‖ / ‖B.toEuclideanLin v‖ := by
              rw [Matrix.spectralNorm_le_iff hc]
              intro u
              rw [div_mul_eq_mul_div, le_div_iff₀ hvpos]
              linarith [hle u v]
            exact (le_div_iff₀ hvpos).mp hA
        have hApos : 0 < Matrix.spectralNorm A :=
          lt_of_le_of_ne (Matrix.spectralNorm_nonneg A) (Ne.symm hA0)
        have hc2 : 0 ≤ Matrix.spectralNorm (A ⊗ₖ B) / Matrix.spectralNorm A :=
          div_nonneg (Matrix.spectralNorm_nonneg _) (Matrix.spectralNorm_nonneg A)
        have hB : Matrix.spectralNorm B ≤ Matrix.spectralNorm (A ⊗ₖ B) / Matrix.spectralNorm A := by
          rw [Matrix.spectralNorm_le_iff hc2]
          intro v
          rw [div_mul_eq_mul_div, le_div_iff₀ hApos]
          linarith [hBbound v]
        rw [mul_comm]
        exact (le_div_iff₀ hApos).mp hB

/-- Mode-1 unfolding of `mode1Prod B X` equals `B * unfold1 X`. -/
@[simp] theorem unfold1_mode1Prod {I₁ I₂ I₃ J : ℕ}
    (B : Matrix (Fin J) (Fin I₁) ℝ) (X : Tensor3 I₁ I₂ I₃) :
    unfold1 (mode1Prod B X) = B * unfold1 X := by
  ext j col; simp [unfold1_apply, mode1Prod_apply, Matrix.mul_apply]

/-- Mode-2 unfolding of `mode2Prod B X` equals `B * unfold2 X`. -/
@[simp] theorem unfold2_mode2Prod {I₁ I₂ I₃ J : ℕ}
    (B : Matrix (Fin J) (Fin I₂) ℝ) (X : Tensor3 I₁ I₂ I₃) :
    unfold2 (mode2Prod B X) = B * unfold2 X := by
  ext j col; simp [unfold2_apply, mode2Prod_apply, Matrix.mul_apply]

/-- Mode-3 unfolding of `mode3Prod B X` equals `B * unfold3 X`. -/
@[simp] theorem unfold3_mode3Prod {I₁ I₂ I₃ J : ℕ}
    (B : Matrix (Fin J) (Fin I₃) ℝ) (X : Tensor3 I₁ I₂ I₃) :
    unfold3 (mode3Prod B X) = B * unfold3 X := by
  ext j col; simp [unfold3_apply, mode3Prod_apply, Matrix.mul_apply]

/-- Mode-1 Kronecker unfolding identity (`\eqref{eq:Kronecker_unfolding}`):
`((A₁, A₂, A₃) · S)_(1) = A₁ S_(1) (A₃ ⊗ A₂)ᵀ`. -/
theorem unfold1_tuckerProd3 {I₁ I₂ I₃ R₁ R₂ R₃ : ℕ}
    (S : Tensor3 R₁ R₂ R₃) (A₁ : Matrix (Fin I₁) (Fin R₁) ℝ)
    (A₂ : Matrix (Fin I₂) (Fin R₂) ℝ) (A₃ : Matrix (Fin I₃) (Fin R₃) ℝ) :
    unfold1 (tuckerProd3 S A₁ A₂ A₃) = A₁ * unfold1 S * (kronMat A₃ A₂)ᵀ := by
  ext i₁ col
  simp only [unfold1_apply, tuckerProd3_apply, Matrix.mul_apply, Matrix.transpose_apply,
    kronMat_apply]
  rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
  simp only [finProdFinEquiv.symm_apply_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun _ _ ↦ ?_
  rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin R₃)))]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Mode-2 Kronecker unfolding identity (`\eqref{eq:Kronecker_unfolding}`):
`((A₁, A₂, A₃) · S)_(2) = A₂ S_(2) (A₃ ⊗ A₁)ᵀ`. -/
theorem unfold2_tuckerProd3 {I₁ I₂ I₃ R₁ R₂ R₃ : ℕ}
    (S : Tensor3 R₁ R₂ R₃) (A₁ : Matrix (Fin I₁) (Fin R₁) ℝ)
    (A₂ : Matrix (Fin I₂) (Fin R₂) ℝ) (A₃ : Matrix (Fin I₃) (Fin R₃) ℝ) :
    unfold2 (tuckerProd3 S A₁ A₂ A₃) = A₂ * unfold2 S * (kronMat A₃ A₁)ᵀ := by
  ext i₂ col
  simp only [unfold2_apply, tuckerProd3_apply, Matrix.mul_apply, Matrix.transpose_apply,
    kronMat_apply]
  rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
  simp only [finProdFinEquiv.symm_apply_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun _ _ ↦ ?_
  rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin R₃)))]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Mode-3 Kronecker unfolding identity (`\eqref{eq:Kronecker_unfolding}`):
`((A₁, A₂, A₃) · S)_(3) = A₃ S_(3) (A₂ ⊗ A₁)ᵀ`. -/
theorem unfold3_tuckerProd3 {I₁ I₂ I₃ R₁ R₂ R₃ : ℕ}
    (S : Tensor3 R₁ R₂ R₃) (A₁ : Matrix (Fin I₁) (Fin R₁) ℝ)
    (A₂ : Matrix (Fin I₂) (Fin R₂) ℝ) (A₃ : Matrix (Fin I₃) (Fin R₃) ℝ) :
    unfold3 (tuckerProd3 S A₁ A₂ A₃) = A₃ * unfold3 S * (kronMat A₂ A₁)ᵀ := by
  ext i₃ col
  simp only [unfold3_apply, tuckerProd3_apply, Matrix.mul_apply, Matrix.transpose_apply,
    kronMat_apply]
  rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
  simp only [finProdFinEquiv.symm_apply_apply, Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
    Finset.sum_congr rfl fun _ _ ↦ by ring

end KroneckerAndUnfoldings

section FrobeniusInvariance

open scoped Matrix.Norms.Frobenius

/-- Frobenius inner product equals entrywise inner product of mode-1 unfoldings. -/
theorem tensorFrobInner_eq_unfold1 {I₁ I₂ I₃ : ℕ} (X Y : Tensor3 I₁ I₂ I₃) :
    tensorFrobInner X Y =
      ∑ i₁ : Fin I₁, ∑ col : Fin (I₂ * I₃), unfold1 X i₁ col * unfold1 Y i₁ col := by
  simp only [tensorFrobInner_def, unfold1_apply]
  refine Finset.sum_congr rfl fun _ _ ↦ ?_
  rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]; simp

/-- Frobenius inner product equals entrywise inner product of mode-2 unfoldings. -/
theorem tensorFrobInner_eq_unfold2 {I₁ I₂ I₃ : ℕ} (X Y : Tensor3 I₁ I₂ I₃) :
    tensorFrobInner X Y =
      ∑ i₂ : Fin I₂, ∑ col : Fin (I₁ * I₃), unfold2 X i₂ col * unfold2 Y i₂ col := by
  simp only [tensorFrobInner_def, unfold2_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun _ _ ↦ ?_
  rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]; simp

/-- Frobenius inner product equals entrywise inner product of mode-3 unfoldings. -/
theorem tensorFrobInner_eq_unfold3 {I₁ I₂ I₃ : ℕ} (X Y : Tensor3 I₁ I₂ I₃) :
    tensorFrobInner X Y =
      ∑ i₃ : Fin I₃, ∑ col : Fin (I₁ * I₂), unfold3 X i₃ col * unfold3 Y i₃ col := by
  have hL :
      tensorFrobInner X Y =
        ∑ p : (Fin I₁ × Fin I₂) × Fin I₃, X p.1.1 p.1.2 p.2 * Y p.1.1 p.1.2 p.2 := by
    simp only [tensorFrobInner_def, Fintype.sum_prod_type]
  have hR :
      (∑ i₃ : Fin I₃, ∑ col : Fin (I₁ * I₂), unfold3 X i₃ col * unfold3 Y i₃ col) =
        ∑ p : Fin I₃ × (Fin I₁ × Fin I₂), X p.2.1 p.2.2 p.1 * Y p.2.1 p.2.2 p.1 := by
    simp only [unfold3_apply, Fintype.sum_prod_type]
    congr 1; ext i₃
    rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]; simp
  rw [hL, hR]
  exact (Equiv.prodComm (Fin I₁ × Fin I₂) (Fin I₃)).sum_comp
    (fun p : Fin I₃ × (Fin I₁ × Fin I₂) ↦ X p.2.1 p.2.2 p.1 * Y p.2.1 p.2.2 p.1)

/-- Frobenius norm invariance under mode-1 unfolding: `‖X‖_F = ‖X_(1)‖_F`. -/
theorem tensorFrobNorm_eq_frobeniusNorm_unfold1 {I₁ I₂ I₃ : ℕ} (X : Tensor3 I₁ I₂ I₃) :
    tensorFrobNorm X = ‖unfold1 X‖ := by
  rw [tensorFrobNorm_def, tensorFrobInner_eq_unfold1, Matrix.frobenius_norm_def]
  simp [sq, Real.sqrt_eq_rpow]

/-- Frobenius norm invariance under mode-2 unfolding: `‖X‖_F = ‖X_(2)‖_F`. -/
theorem tensorFrobNorm_eq_frobeniusNorm_unfold2 {I₁ I₂ I₃ : ℕ} (X : Tensor3 I₁ I₂ I₃) :
    tensorFrobNorm X = ‖unfold2 X‖ := by
  rw [tensorFrobNorm_def, tensorFrobInner_eq_unfold2, Matrix.frobenius_norm_def]
  simp [sq, Real.sqrt_eq_rpow]

/-- Frobenius norm invariance under mode-3 unfolding: `‖X‖_F = ‖X_(3)‖_F`. -/
theorem tensorFrobNorm_eq_frobeniusNorm_unfold3 {I₁ I₂ I₃ : ℕ} (X : Tensor3 I₁ I₂ I₃) :
    tensorFrobNorm X = ‖unfold3 X‖ := by
  rw [tensorFrobNorm_def, tensorFrobInner_eq_unfold3, Matrix.frobenius_norm_def]
  simp [sq, Real.sqrt_eq_rpow]

/-- Nonnegativity of `tensorFrobNorm`. -/
theorem tensorFrobNorm_nonneg {I₁ I₂ I₃ : ℕ} (X : Tensor3 I₁ I₂ I₃) :
    0 ≤ tensorFrobNorm X := by
  rw [tensorFrobNorm_def]; exact Real.sqrt_nonneg _

/-- Submultiplicativity of Tucker products (`Sections/10-Appendix3.tex:52-55`):
`‖(A₁, A₂, A₃) · S‖_F ≤ ‖A₁‖₂ ‖A₂‖₂ ‖A₃‖₂ ‖S‖_F`. -/
theorem tensorFrobNorm_tuckerProd3_le {I₁ I₂ I₃ R₁ R₂ R₃ : ℕ}
    (S : Tensor3 R₁ R₂ R₃)
    (A₁ : Matrix (Fin I₁) (Fin R₁) ℝ)
    (A₂ : Matrix (Fin I₂) (Fin R₂) ℝ)
    (A₃ : Matrix (Fin I₃) (Fin R₃) ℝ) :
    tensorFrobNorm (tuckerProd3 S A₁ A₂ A₃) ≤
      Matrix.spectralNorm A₁ * Matrix.spectralNorm A₂ * Matrix.spectralNorm A₃ *
        tensorFrobNorm S := by
  rw [tensorFrobNorm_eq_frobeniusNorm_unfold1, unfold1_tuckerProd3,
    tensorFrobNorm_eq_frobeniusNorm_unfold1]
  have h1 : ‖A₁ * unfold1 S * (kronMat A₃ A₂)ᵀ‖ ≤
      ‖A₁ * unfold1 S‖ * Matrix.spectralNorm (kronMat A₃ A₂)ᵀ :=
    Matrix.frobenius_norm_mul_le_mul_spectralNorm (A₁ * unfold1 S) (kronMat A₃ A₂)ᵀ
  have h2 : ‖A₁ * unfold1 S‖ ≤ Matrix.spectralNorm A₁ * ‖unfold1 S‖ :=
    Matrix.frobenius_norm_mul_le_spectralNorm_mul A₁ (unfold1 S)
  calc ‖A₁ * unfold1 S * (kronMat A₃ A₂)ᵀ‖
      ≤ ‖A₁ * unfold1 S‖ * Matrix.spectralNorm (kronMat A₃ A₂)ᵀ := h1
    _ ≤ (Matrix.spectralNorm A₁ * ‖unfold1 S‖) * Matrix.spectralNorm (kronMat A₃ A₂) := by
        rw [Matrix.spectralNorm_transpose]
        exact mul_le_mul_of_nonneg_right h2 (Matrix.spectralNorm_nonneg _)
    _ = Matrix.spectralNorm A₁ * Matrix.spectralNorm A₂ * Matrix.spectralNorm A₃ * ‖unfold1 S‖ := by
        rw [spectralNorm_kronMat]
        ring

/-- Frobenius norm invariance of Tucker products under matrices with orthonormal columns. -/
theorem tensorFrobNorm_tuckerProd3_of_isOrthonormalCols {I₁ I₂ I₃ R₁ R₂ R₃ : ℕ}
    (S : Tensor3 R₁ R₂ R₃)
    {A₁ : Matrix (Fin I₁) (Fin R₁) ℝ}
    {A₂ : Matrix (Fin I₂) (Fin R₂) ℝ}
    {A₃ : Matrix (Fin I₃) (Fin R₃) ℝ}
    (h₁ : A₁.IsOrthonormalCols) (h₂ : A₂.IsOrthonormalCols) (h₃ : A₃.IsOrthonormalCols) :
    tensorFrobNorm (tuckerProd3 S A₁ A₂ A₃) = tensorFrobNorm S := by
  rw [tensorFrobNorm_eq_frobeniusNorm_unfold1, unfold1_tuckerProd3,
    tensorFrobNorm_eq_frobeniusNorm_unfold1]
  have hkron : (kronMat A₃ A₂).IsOrthonormalCols := kronMat_isOrthonormalCols h₃ h₂
  rw [Matrix.IsOrthonormalCols.frobenius_norm_mul_transpose_right hkron,
    Matrix.IsOrthonormalCols.frobenius_norm_mul_left_eq h₁]

end FrobeniusInvariance

section SymmetryEquivariance

private lemma gl_coe_mul_inv {r : ℕ} (Q : Matrix.GeneralLinearGroup (Fin r) ℝ) :
    (Q : Matrix (Fin r) (Fin r) ℝ) *
      ((Q⁻¹ : Matrix.GeneralLinearGroup (Fin r) ℝ) : Matrix (Fin r) (Fin r) ℝ) = 1 := by
  have h : (↑(Q * Q⁻¹) : Matrix (Fin r) (Fin r) ℝ) = 1 := by rw [mul_inv_cancel, Units.val_one]
  simpa only [Units.val_mul] using h

private lemma gl_inv_coe_mul {r : ℕ} (Q : Matrix.GeneralLinearGroup (Fin r) ℝ) :
    ((Q⁻¹ : Matrix.GeneralLinearGroup (Fin r) ℝ) : Matrix (Fin r) (Fin r) ℝ) *
      (Q : Matrix (Fin r) (Fin r) ℝ) = 1 := by
  have h : (↑(Q⁻¹ * Q) : Matrix (Fin r) (Fin r) ℝ) = 1 := by rw [inv_mul_cancel, Units.val_one]
  simpa only [Units.val_mul] using h

private lemma gl_inv_coe_eq_transpose_of_orth {r : ℕ}
    (Q : Matrix.GeneralLinearGroup (Fin r) ℝ)
    (hQ : (Q : Matrix (Fin r) (Fin r) ℝ) ∈ Matrix.orthogonalGroup (Fin r) ℝ) :
    ((Q⁻¹ : Matrix.GeneralLinearGroup (Fin r) ℝ) : Matrix (Fin r) (Fin r) ℝ) =
      (Q : Matrix (Fin r) (Fin r) ℝ)ᵀ := by
  have horth : (Q : Matrix (Fin r) (Fin r) ℝ) * (Q : Matrix (Fin r) (Fin r) ℝ)ᵀ = 1 :=
    (Matrix.mem_orthogonalGroup_iff (Fin r) ℝ).mp hQ
  calc ((Q⁻¹ : Matrix.GeneralLinearGroup (Fin r) ℝ) : Matrix (Fin r) (Fin r) ℝ)
      = ((Q⁻¹ : Matrix.GeneralLinearGroup (Fin r) ℝ) : Matrix (Fin r) (Fin r) ℝ) * 1 := by
        rw [Matrix.mul_one]
    _ = ((Q⁻¹ : Matrix.GeneralLinearGroup (Fin r) ℝ) : Matrix (Fin r) (Fin r) ℝ) *
          ((Q : Matrix (Fin r) (Fin r) ℝ) * (Q : Matrix (Fin r) (Fin r) ℝ)ᵀ) := by
        rw [horth]
    _ = (((Q⁻¹ : Matrix.GeneralLinearGroup (Fin r) ℝ) : Matrix (Fin r) (Fin r) ℝ) *
          (Q : Matrix (Fin r) (Fin r) ℝ)) * (Q : Matrix (Fin r) (Fin r) ℝ)ᵀ := by
        rw [Matrix.mul_assoc]
    _ = (Q : Matrix (Fin r) (Fin r) ℝ)ᵀ := by rw [gl_inv_coe_mul Q, Matrix.one_mul]

/-- Exact `GL(r₁) × GL(r₂)` invariance of the reconstructed symmetric-mode Tucker tensor
(`Sections/05-Analysis.tex:23-25`):
`((X₁ Q, X₂ R, (Q⁻¹, R⁻¹, Q⁻¹) · G)).tensor = (X₁, X₂, G).tensor`. -/
@[simp] theorem tensor_groupActFactor {m n r₁ r₂ : ℕ}
    (Q : Matrix.GeneralLinearGroup (Fin r₁) ℝ)
    (R : Matrix.GeneralLinearGroup (Fin r₂) ℝ)
    (F : FactorTriple m n r₁ r₂) :
    (groupActFactor Q R F).tensor = F.tensor := by
  rw [FactorTriple.tensor_def, FactorTriple.tensor_def, symTuckerProd_def, symTuckerProd_def,
    groupActFactor_def]
  dsimp only
  rw [tuckerProd3_tuckerProd3, Matrix.mul_assoc, Matrix.mul_assoc,
    gl_coe_mul_inv Q, gl_coe_mul_inv R, Matrix.mul_one, Matrix.mul_one]

/-- Orthogonal-group equivariance of `gradG` under `(Q, R) ∈ O(r₁) × O(r₂)`. -/
theorem gradG_orthogonalAct {m n d l r₁ r₂ : ℕ}
    (Qhat : Tensor3 m l m) (S : Matrix (Fin n) (Fin l) ℝ)
    (C : Tensor3 m d m) (Lambda : Matrix (Fin n) (Fin d) ℝ)
    (alpha : ℝ)
    (Q : Matrix.GeneralLinearGroup (Fin r₁) ℝ)
    (R : Matrix.GeneralLinearGroup (Fin r₂) ℝ)
    (hQ : (Q : Matrix (Fin r₁) (Fin r₁) ℝ) ∈ Matrix.orthogonalGroup (Fin r₁) ℝ)
    (hR : (R : Matrix (Fin r₂) (Fin r₂) ℝ) ∈ Matrix.orthogonalGroup (Fin r₂) ℝ)
    (F : FactorTriple m n r₁ r₂) :
    let Fact := groupActFactor Q R F
    gradG Qhat S C Lambda alpha Fact.G Fact.X₁ Fact.X₂ =
      tuckerProd3 (gradG Qhat S C Lambda alpha F.G F.X₁ F.X₂)
        ((Q⁻¹ : Matrix.GeneralLinearGroup (Fin r₁) ℝ) : Matrix (Fin r₁) (Fin r₁) ℝ)
        ((R⁻¹ : Matrix.GeneralLinearGroup (Fin r₂) ℝ) : Matrix (Fin r₂) (Fin r₂) ℝ)
        ((Q⁻¹ : Matrix.GeneralLinearGroup (Fin r₁) ℝ) : Matrix (Fin r₁) (Fin r₁) ℝ) := by
  dsimp only
  have hQinv := gl_inv_coe_eq_transpose_of_orth Q hQ
  have hRinv := gl_inv_coe_eq_transpose_of_orth R hR
  rw [gradG_def, gradG_def, groupActFactor_def]
  dsimp only
  rw [hQinv, hRinv]
  rw [tuckerProd3_add_core, tuckerProd3_add_core, tuckerProd3_smul_core, tuckerProd3_smul_core,
    tuckerProd3_smul_core]
  rw [tuckerProd3_tuckerProd3, tuckerProd3_tuckerProd3, tuckerProd3_tuckerProd3,
    tuckerProd3_tuckerProd3]
  have hQorth : (Q : Matrix (Fin r₁) (Fin r₁) ℝ) * (Q : Matrix (Fin r₁) (Fin r₁) ℝ)ᵀ = 1 :=
    (Matrix.mem_orthogonalGroup_iff (Fin r₁) ℝ).mp hQ
  have hRorth : (R : Matrix (Fin r₂) (Fin r₂) ℝ) * (R : Matrix (Fin r₂) (Fin r₂) ℝ)ᵀ = 1 :=
    (Matrix.mem_orthogonalGroup_iff (Fin r₂) ℝ).mp hR
  simp only [Matrix.transpose_mul, Matrix.mul_assoc, hQorth, hRorth, Matrix.mul_one]

/-- Exact `GL(r₁) × GL(r₂)` invariance of the BMTA objective `bmtaObjective`. -/
theorem bmtaObjective_groupActFactor {m n d l r₁ r₂ : ℕ}
    (Qhat : Tensor3 m l m) (S : Matrix (Fin n) (Fin l) ℝ)
    (C : Tensor3 m d m) (Lambda : Matrix (Fin n) (Fin d) ℝ)
    (alpha : ℝ)
    (Q : Matrix.GeneralLinearGroup (Fin r₁) ℝ)
    (R : Matrix.GeneralLinearGroup (Fin r₂) ℝ)
    (F : FactorTriple m n r₁ r₂) :
    let Fact := groupActFactor Q R F
    bmtaObjective Qhat S C Lambda alpha Fact.G Fact.X₁ Fact.X₂ =
      bmtaObjective Qhat S C Lambda alpha F.G F.X₁ F.X₂ := by
  dsimp only
  rw [bmtaObjective_def, bmtaObjective_def]
  have hten : symTuckerProd (groupActFactor Q R F).X₁ (groupActFactor Q R F).X₂
      (groupActFactor Q R F).G = symTuckerProd F.X₁ F.X₂ F.G := by
    simpa only [← FactorTriple.tensor_def] using tensor_groupActFactor Q R F
  rw [hten]

/-- Orthogonal-group equivariance of `gradX1` under `(Q, R) ∈ O(r₁) × O(r₂)`. -/
theorem gradX1_orthogonalAct {m n d l r₁ r₂ : ℕ}
    (Qhat : Tensor3 m l m) (S : Matrix (Fin n) (Fin l) ℝ)
    (C : Tensor3 m d m) (Lambda : Matrix (Fin n) (Fin d) ℝ)
    (alpha : ℝ)
    (Q : Matrix.GeneralLinearGroup (Fin r₁) ℝ)
    (R : Matrix.GeneralLinearGroup (Fin r₂) ℝ)
    (hQ : (Q : Matrix (Fin r₁) (Fin r₁) ℝ) ∈ Matrix.orthogonalGroup (Fin r₁) ℝ)
    (hR : (R : Matrix (Fin r₂) (Fin r₂) ℝ) ∈ Matrix.orthogonalGroup (Fin r₂) ℝ)
    (F : FactorTriple m n r₁ r₂) :
    let Fact := groupActFactor Q R F
    gradX1 Qhat S C Lambda alpha Fact.G Fact.X₁ Fact.X₂ =
      gradX1 Qhat S C Lambda alpha F.G F.X₁ F.X₂ * (Q : Matrix (Fin r₁) (Fin r₁) ℝ) := by
  dsimp only
  have hQinv := gl_inv_coe_eq_transpose_of_orth Q hQ
  have hRinv := gl_inv_coe_eq_transpose_of_orth R hR
  have hQorth : (Q : Matrix (Fin r₁) (Fin r₁) ℝ) * (Q : Matrix (Fin r₁) (Fin r₁) ℝ)ᵀ = 1 :=
    (Matrix.mem_orthogonalGroup_iff (Fin r₁) ℝ).mp hQ
  have hRorth : (R : Matrix (Fin r₂) (Fin r₂) ℝ) * (R : Matrix (Fin r₂) (Fin r₂) ℝ)ᵀ = 1 :=
    (Matrix.mem_orthogonalGroup_iff (Fin r₂) ℝ).mp hR
  rw [gradX1_def, gradX1_def, groupActFactor_def]
  dsimp only
  have hB : unfold1 (tuckerProd3 F.G
      ((Q⁻¹ : Matrix.GeneralLinearGroup (Fin r₁) ℝ) : Matrix (Fin r₁) (Fin r₁) ℝ)
      ((R⁻¹ : Matrix.GeneralLinearGroup (Fin r₂) ℝ) : Matrix (Fin r₂) (Fin r₂) ℝ)
      ((Q⁻¹ : Matrix.GeneralLinearGroup (Fin r₁) ℝ) : Matrix (Fin r₁) (Fin r₁) ℝ)) *
      (kronMat (F.X₁ * (Q : Matrix (Fin r₁) (Fin r₁) ℝ))
        (F.X₂ * (R : Matrix (Fin r₂) (Fin r₂) ℝ)))ᵀ =
      (Q : Matrix (Fin r₁) (Fin r₁) ℝ)ᵀ * (unfold1 F.G * (kronMat F.X₁ F.X₂)ᵀ) := by
    rw [hQinv, hRinv, unfold1_tuckerProd3, kronMat_transpose]
    simp only [Matrix.transpose_transpose]
    rw [← kronMat_mul, Matrix.transpose_mul, kronMat_transpose,
      Matrix.mul_assoc ((Q : Matrix (Fin r₁) (Fin r₁) ℝ)ᵀ * unfold1 F.G),
      ← Matrix.mul_assoc (kronMat (Q : Matrix (Fin r₁) (Fin r₁) ℝ)
        (R : Matrix (Fin r₂) (Fin r₂) ℝ)),
      kronMat_mul, hQorth, hRorth, kronMat_one, Matrix.one_mul, Matrix.mul_assoc]
  rw [hB, Matrix.transpose_mul, Matrix.transpose_transpose]
  set B₁ := unfold1 F.G * (kronMat F.X₁ F.X₂)ᵀ
  have hmid : (F.X₁ * (Q : Matrix (Fin r₁) (Fin r₁) ℝ)) *
      (((Q : Matrix (Fin r₁) (Fin r₁) ℝ)ᵀ * B₁) *
        (B₁ᵀ * (Q : Matrix (Fin r₁) (Fin r₁) ℝ))) =
      (F.X₁ * (B₁ * B₁ᵀ)) * (Q : Matrix (Fin r₁) (Fin r₁) ℝ) := by
    calc F.X₁ * (Q : Matrix (Fin r₁) (Fin r₁) ℝ) *
          ((Q : Matrix (Fin r₁) (Fin r₁) ℝ)ᵀ * B₁ * (B₁ᵀ * (Q : Matrix (Fin r₁) (Fin r₁) ℝ)))
        = F.X₁ * ((Q : Matrix (Fin r₁) (Fin r₁) ℝ) * (Q : Matrix (Fin r₁) (Fin r₁) ℝ)ᵀ) *
            (B₁ * B₁ᵀ) * (Q : Matrix (Fin r₁) (Fin r₁) ℝ) := by simp only [Matrix.mul_assoc]
      _ = (F.X₁ * (B₁ * B₁ᵀ)) * (Q : Matrix (Fin r₁) (Fin r₁) ℝ) := by
          rw [hQorth, Matrix.mul_one, Matrix.mul_assoc]
  rw [hmid]
  simp only [Matrix.add_mul, Matrix.smul_mul, Matrix.mul_assoc]

/-- Orthogonal-group equivariance of `gradX2` under `(Q, R) ∈ O(r₁) × O(r₂)`. -/
theorem gradX2_orthogonalAct {m n d l r₁ r₂ : ℕ}
    (Qhat : Tensor3 m l m) (S : Matrix (Fin n) (Fin l) ℝ)
    (C : Tensor3 m d m) (Lambda : Matrix (Fin n) (Fin d) ℝ)
    (alpha : ℝ)
    (Q : Matrix.GeneralLinearGroup (Fin r₁) ℝ)
    (R : Matrix.GeneralLinearGroup (Fin r₂) ℝ)
    (hQ : (Q : Matrix (Fin r₁) (Fin r₁) ℝ) ∈ Matrix.orthogonalGroup (Fin r₁) ℝ)
    (hR : (R : Matrix (Fin r₂) (Fin r₂) ℝ) ∈ Matrix.orthogonalGroup (Fin r₂) ℝ)
    (F : FactorTriple m n r₁ r₂) :
    let Fact := groupActFactor Q R F
    gradX2 Qhat S C Lambda alpha Fact.G Fact.X₁ Fact.X₂ =
      gradX2 Qhat S C Lambda alpha F.G F.X₁ F.X₂ * (R : Matrix (Fin r₂) (Fin r₂) ℝ) := by
  dsimp only
  have hQinv := gl_inv_coe_eq_transpose_of_orth Q hQ
  have hRinv := gl_inv_coe_eq_transpose_of_orth R hR
  have hQorth : (Q : Matrix (Fin r₁) (Fin r₁) ℝ) * (Q : Matrix (Fin r₁) (Fin r₁) ℝ)ᵀ = 1 :=
    (Matrix.mem_orthogonalGroup_iff (Fin r₁) ℝ).mp hQ
  have hRorth : (R : Matrix (Fin r₂) (Fin r₂) ℝ) * (R : Matrix (Fin r₂) (Fin r₂) ℝ)ᵀ = 1 :=
    (Matrix.mem_orthogonalGroup_iff (Fin r₂) ℝ).mp hR
  rw [gradX2_def, gradX2_def, groupActFactor_def]
  dsimp only
  have hB : unfold2 (tuckerProd3 F.G
      ((Q⁻¹ : Matrix.GeneralLinearGroup (Fin r₁) ℝ) : Matrix (Fin r₁) (Fin r₁) ℝ)
      ((R⁻¹ : Matrix.GeneralLinearGroup (Fin r₂) ℝ) : Matrix (Fin r₂) (Fin r₂) ℝ)
      ((Q⁻¹ : Matrix.GeneralLinearGroup (Fin r₁) ℝ) : Matrix (Fin r₁) (Fin r₁) ℝ)) *
      (kronMat (F.X₁ * (Q : Matrix (Fin r₁) (Fin r₁) ℝ))
        (F.X₁ * (Q : Matrix (Fin r₁) (Fin r₁) ℝ)))ᵀ =
      (R : Matrix (Fin r₂) (Fin r₂) ℝ)ᵀ * (unfold2 F.G * (kronMat F.X₁ F.X₁)ᵀ) := by
    rw [hQinv, hRinv, unfold2_tuckerProd3, kronMat_transpose]
    simp only [Matrix.transpose_transpose]
    rw [← kronMat_mul, Matrix.transpose_mul, kronMat_transpose,
      Matrix.mul_assoc ((R : Matrix (Fin r₂) (Fin r₂) ℝ)ᵀ * unfold2 F.G),
      ← Matrix.mul_assoc (kronMat (Q : Matrix (Fin r₁) (Fin r₁) ℝ)
        (Q : Matrix (Fin r₁) (Fin r₁) ℝ)),
      kronMat_mul, hQorth, kronMat_one, Matrix.one_mul, Matrix.mul_assoc]
  rw [hB, Matrix.transpose_mul, Matrix.transpose_transpose]
  set B₂ := unfold2 F.G * (kronMat F.X₁ F.X₁)ᵀ
  have hmid : (F.X₂ * (R : Matrix (Fin r₂) (Fin r₂) ℝ)) *
      (((R : Matrix (Fin r₂) (Fin r₂) ℝ)ᵀ * B₂) *
        (B₂ᵀ * (R : Matrix (Fin r₂) (Fin r₂) ℝ))) =
      (F.X₂ * (B₂ * B₂ᵀ)) * (R : Matrix (Fin r₂) (Fin r₂) ℝ) := by
    calc F.X₂ * (R : Matrix (Fin r₂) (Fin r₂) ℝ) *
          ((R : Matrix (Fin r₂) (Fin r₂) ℝ)ᵀ * B₂ * (B₂ᵀ * (R : Matrix (Fin r₂) (Fin r₂) ℝ)))
        = F.X₂ * ((R : Matrix (Fin r₂) (Fin r₂) ℝ) * (R : Matrix (Fin r₂) (Fin r₂) ℝ)ᵀ) *
            (B₂ * B₂ᵀ) * (R : Matrix (Fin r₂) (Fin r₂) ℝ) := by simp only [Matrix.mul_assoc]
      _ = (F.X₂ * (B₂ * B₂ᵀ)) * (R : Matrix (Fin r₂) (Fin r₂) ℝ) := by
          rw [hRorth, Matrix.mul_one, Matrix.mul_assoc]
  rw [hmid]
  simp only [Matrix.add_mul, Matrix.smul_mul, Matrix.mul_assoc]

/-- Orthogonal-group equivariance of one BMTA alternating gradient descent step
under `(Q, R) ∈ O(r₁) × O(r₂)` (`Sections/05-Analysis.tex:5-25`). -/
theorem bmtaStep_orthogonalAct {m n d l r₁ r₂ : ℕ}
    (Qhat : Tensor3 m l m) (S : Matrix (Fin n) (Fin l) ℝ)
    (C : Tensor3 m d m) (Lambda : Matrix (Fin n) (Fin d) ℝ)
    (alpha eta : ℝ)
    (Q : Matrix.GeneralLinearGroup (Fin r₁) ℝ)
    (R : Matrix.GeneralLinearGroup (Fin r₂) ℝ)
    (hQ : (Q : Matrix (Fin r₁) (Fin r₁) ℝ) ∈ Matrix.orthogonalGroup (Fin r₁) ℝ)
    (hR : (R : Matrix (Fin r₂) (Fin r₂) ℝ) ∈ Matrix.orthogonalGroup (Fin r₂) ℝ)
    (F : FactorTriple m n r₁ r₂) :
    bmtaStep Qhat S C Lambda alpha eta (groupActFactor Q R F) =
      groupActFactor Q R (bmtaStep Qhat S C Lambda alpha eta F) := by
  set Gnext := F.G - eta • gradG Qhat S C Lambda alpha F.G F.X₁ F.X₂
  set Gnext' := (groupActFactor Q R F).G - eta • gradG Qhat S C Lambda alpha
    (groupActFactor Q R F).G (groupActFactor Q R F).X₁ (groupActFactor Q R F).X₂
  have hG : Gnext' = tuckerProd3 Gnext
      ((Q⁻¹ : Matrix.GeneralLinearGroup (Fin r₁) ℝ) : Matrix (Fin r₁) (Fin r₁) ℝ)
      ((R⁻¹ : Matrix.GeneralLinearGroup (Fin r₂) ℝ) : Matrix (Fin r₂) (Fin r₂) ℝ)
      ((Q⁻¹ : Matrix.GeneralLinearGroup (Fin r₁) ℝ) : Matrix (Fin r₁) (Fin r₁) ℝ) := by
    dsimp only [Gnext', Gnext]
    rw [gradG_orthogonalAct Qhat S C Lambda alpha Q R hQ hR F, ← tuckerProd3_smul_core]
    conv_lhs => rw [groupActFactor_def]
    rw [← tuckerProd3_sub_core]
  have hFG : groupActFactor Q R ⟨F.X₁, F.X₂, Gnext⟩ =
      ⟨(groupActFactor Q R F).X₁, (groupActFactor Q R F).X₂, Gnext'⟩ := by
    rw [groupActFactor_def, groupActFactor_def, ← hG]
  set X₁next := F.X₁ - eta • gradX1 Qhat S C Lambda alpha Gnext F.X₁ F.X₂
  set X₁next' := (groupActFactor Q R F).X₁ - eta • gradX1 Qhat S C Lambda alpha
    Gnext' (groupActFactor Q R F).X₁ (groupActFactor Q R F).X₂
  have hX₁ : X₁next' = X₁next * (Q : Matrix (Fin r₁) (Fin r₁) ℝ) := by
    have hx := gradX1_orthogonalAct Qhat S C Lambda alpha Q R hQ hR ⟨F.X₁, F.X₂, Gnext⟩
    dsimp only at hx
    rw [hFG] at hx
    dsimp only [X₁next', X₁next]
    rw [hx]
    conv_lhs => rw [groupActFactor_def]
    dsimp only
    rw [← Matrix.smul_mul, ← Matrix.sub_mul]
  have hFX₁ : groupActFactor Q R ⟨X₁next, F.X₂, Gnext⟩ =
      ⟨X₁next', (groupActFactor Q R F).X₂, Gnext'⟩ := by
    rw [groupActFactor_def, groupActFactor_def, ← hX₁, ← hG]
  set X₂next := F.X₂ - eta • gradX2 Qhat S C Lambda alpha Gnext X₁next F.X₂
  set X₂next' := (groupActFactor Q R F).X₂ - eta • gradX2 Qhat S C Lambda alpha
    Gnext' X₁next' (groupActFactor Q R F).X₂
  have hX₂ : X₂next' = X₂next * (R : Matrix (Fin r₂) (Fin r₂) ℝ) := by
    have hy := gradX2_orthogonalAct Qhat S C Lambda alpha Q R hQ hR ⟨X₁next, F.X₂, Gnext⟩
    dsimp only at hy
    rw [hFX₁] at hy
    dsimp only [X₂next', X₂next]
    rw [hy]
    conv_lhs => rw [groupActFactor_def]
    dsimp only
    rw [← Matrix.smul_mul, ← Matrix.sub_mul]
  rw [bmtaStep_def, bmtaStep_def]
  dsimp only
  conv_rhs => rw [groupActFactor_def]
  dsimp only
  change FactorTriple.mk X₁next' X₂next' Gnext' = _
  rw [hX₁, hX₂, hG]

/-- Orthogonal-group equivariance of `bmtaIterate` for all `t : ℕ` under
`(Q, R) ∈ O(r₁) × O(r₂)`. -/
theorem bmtaIterate_orthogonalAct {m n d l r₁ r₂ : ℕ}
    (Qhat : Tensor3 m l m) (S : Matrix (Fin n) (Fin l) ℝ)
    (C : Tensor3 m d m) (Lambda : Matrix (Fin n) (Fin d) ℝ)
    (alpha eta : ℝ)
    (Q : Matrix.GeneralLinearGroup (Fin r₁) ℝ)
    (R : Matrix.GeneralLinearGroup (Fin r₂) ℝ)
    (hQ : (Q : Matrix (Fin r₁) (Fin r₁) ℝ) ∈ Matrix.orthogonalGroup (Fin r₁) ℝ)
    (hR : (R : Matrix (Fin r₂) (Fin r₂) ℝ) ∈ Matrix.orthogonalGroup (Fin r₂) ℝ)
    (F₀ : FactorTriple m n r₁ r₂) (t : ℕ) :
    bmtaIterate Qhat S C Lambda alpha eta (groupActFactor Q R F₀) t =
      groupActFactor Q R (bmtaIterate Qhat S C Lambda alpha eta F₀ t) := by
  induction t with
  | zero => simp
  | succ k ih =>
    rw [bmtaIterate_succ, bmtaIterate_succ, ih,
      bmtaStep_orthogonalAct Qhat S C Lambda alpha eta Q R hQ hR]

end SymmetryEquivariance

section PreliminaryBoundsAndBridges

/-- Evaluation of the canonical `Matrix.TuckerDecomp` bridge matches `tuckerProd3`
(`Definition 3`). -/
theorem toTuckerDecomp_eval {I₁ I₂ I₃ R₁ R₂ R₃ : ℕ}
    (G : Tensor3 R₁ R₂ R₃)
    (A₁ : Matrix (Fin I₁) (Fin R₁) ℝ)
    (A₂ : Matrix (Fin I₂) (Fin R₂) ℝ)
    (A₃ : Matrix (Fin I₃) (Fin R₃) ℝ) :
    (toTuckerDecomp G A₁ A₂ A₃).eval = toMultiway (tuckerProd3 G A₁ A₂ A₃) := by
  ext i
  rw [toMultiway_apply, Matrix.TuckerDecomp.eval_apply]
  refine Eq.trans ?_ (tuckerProd3_apply G A₁ A₂ A₃ (i 0) (i 1) (i 2)).symm
  let e : (Fin R₁ × Fin R₂ × Fin R₃) ≃ ((k : Fin 3) → Fin (![R₁, R₂, R₃] k)) :=
    { toFun := fun j ↦ fun
        | 0 => j.1
        | 1 => j.2.1
        | 2 => j.2.2
      invFun := fun idx ↦ (idx 0, idx 1, idx 2)
      left_inv := fun ⟨_, _, _⟩ ↦ rfl
      right_inv := fun idx ↦ by ext k; fin_cases k <;> rfl }
  rw [← e.sum_comp]
  simp_rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j₁ _ ↦ Finset.sum_congr rfl fun j₂ _ ↦
    Finset.sum_congr rfl fun j₃ _ ↦ ?_
  rw [Fin.prod_univ_three]
  simp only [toTuckerDecomp_core, toTuckerDecomp_factors_zero, toTuckerDecomp_factors_one,
    toTuckerDecomp_factors_two, toMultiway_apply, e, Equiv.coe_fn_mk]

/-- Nonnegativity of the average-spacing RBF kernel bandwidth
(`Sections/04-Problem_Formulation.tex:107`). -/
theorem rbfBandwidth_nonneg {n d : ℕ} (s : Fin n → ℝ) (idx : Fin d → Fin n) :
    0 ≤ rbfBandwidth s idx := by
  rw [rbfBandwidth_def]
  split_ifs with hd
  · refine mul_nonneg ?_ (Finset.sum_nonneg fun p _ ↦ abs_nonneg _)
    have hd2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    exact one_div_nonneg.mpr (by linarith)
  · exact le_rfl

/-- Multilinear rank of a three-mode Tucker product `(A₁, A₂, A₃) · S` is bounded entrywise by
`(R₁, R₂, R₃)` (`Definition 2` and `Definition 3`). -/
theorem multilinearRank_tuckerProd3_le {I₁ I₂ I₃ R₁ R₂ R₃ : ℕ}
    (S : Tensor3 R₁ R₂ R₃)
    (A₁ : Matrix (Fin I₁) (Fin R₁) ℝ)
    (A₂ : Matrix (Fin I₂) (Fin R₂) ℝ)
    (A₃ : Matrix (Fin I₃) (Fin R₃) ℝ) :
    (multilinearRank (tuckerProd3 S A₁ A₂ A₃)).1 ≤ R₁ ∧
      (multilinearRank (tuckerProd3 S A₁ A₂ A₃)).2.1 ≤ R₂ ∧
      (multilinearRank (tuckerProd3 S A₁ A₂ A₃)).2.2 ≤ R₃ := by
  rw [multilinearRank_def]
  refine ⟨?_, ?_, ?_⟩
  · rw [unfold1_tuckerProd3]
    exact (Matrix.rank_mul_le_left _ _).trans
      ((Matrix.rank_mul_le_left _ _).trans (Matrix.rank_le_width A₁))
  · rw [unfold2_tuckerProd3]
    exact (Matrix.rank_mul_le_left _ _).trans
      ((Matrix.rank_mul_le_left _ _).trans (Matrix.rank_le_width A₂))
  · rw [unfold3_tuckerProd3]
    exact (Matrix.rank_mul_le_left _ _).trans
      ((Matrix.rank_mul_le_left _ _).trans (Matrix.rank_le_width A₃))

private lemma sum_sq_le_one_of_vecTwoNorm_le_one {k : ℕ} {u : Fin k → ℝ}
    (hu : vecTwoNorm u ≤ 1) : (∑ i : Fin k, u i ^ 2) ≤ 1 := by
  have hnonneg : 0 ≤ ∑ i : Fin k, u i ^ 2 := Finset.sum_nonneg fun i _ ↦ sq_nonneg (u i)
  rw [vecTwoNorm_def] at hu
  simpa using (Real.sqrt_le_iff.mp hu).2

/-- Tensor spectral norm is bounded above by the tensor Frobenius norm: `‖X‖ ≤ ‖X‖_F`
(`Sections/03-Preliminary.tex:14-23`). -/
theorem tensorSpectralNorm_le_tensorFrobNorm {I₁ I₂ I₃ : ℕ} (X : Tensor3 I₁ I₂ I₃) :
    tensorSpectralNorm X ≤ tensorFrobNorm X := by
  rw [tensorSpectralNorm_def]
  refine csSup_le ⟨0, 0, 0, 0, by simp [vecTwoNorm_def], by simp [vecTwoNorm_def],
    by simp [vecTwoNorm_def], by simp⟩ ?_
  rintro r ⟨u₁, u₂, u₃, hu₁, hu₂, hu₃, rfl⟩
  have hsq1 := sum_sq_le_one_of_vecTwoNorm_le_one hu₁
  have hsq2 := sum_sq_le_one_of_vecTwoNorm_le_one hu₂
  have hsq3 := sum_sq_le_one_of_vecTwoNorm_le_one hu₃
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun p : Fin I₁ × Fin I₂ × Fin I₃ ↦ X p.1 p.2.1 p.2.2)
    (fun p : Fin I₁ × Fin I₂ × Fin I₃ ↦ u₁ p.1 * u₂ p.2.1 * u₃ p.2.2)
  have hsumX : (∑ p : Fin I₁ × Fin I₂ × Fin I₃, X p.1 p.2.1 p.2.2 ^ 2) = tensorFrobInner X X := by
    simp only [Fintype.sum_prod_type, tensorFrobInner_def, sq]
  have hsumU :
      (∑ p : Fin I₁ × Fin I₂ × Fin I₃, (u₁ p.1 * u₂ p.2.1 * u₃ p.2.2) ^ 2) =
      (∑ i₁ : Fin I₁, u₁ i₁ ^ 2) * (∑ i₂ : Fin I₂, u₂ i₂ ^ 2) *
        (∑ i₃ : Fin I₃, u₃ i₃ ^ 2) := by
    simp only [Fintype.sum_prod_type, mul_pow, ← Finset.mul_sum, ← Finset.sum_mul]
  have hu_prod : (∑ p : Fin I₁ × Fin I₂ × Fin I₃, (u₁ p.1 * u₂ p.2.1 * u₃ p.2.2) ^ 2) ≤ 1 := by
    rw [hsumU]
    have h12 : (∑ i₁ : Fin I₁, u₁ i₁ ^ 2) * (∑ i₂ : Fin I₂, u₂ i₂ ^ 2) ≤ 1 := by
      simpa using mul_le_mul hsq1 hsq2 (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) zero_le_one
    simpa using mul_le_mul h12 hsq3 (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) zero_le_one
  have hrew :
      (∑ i₁ : Fin I₁, ∑ i₂ : Fin I₂, ∑ i₃ : Fin I₃,
        X i₁ i₂ i₃ * (u₁ i₁ * u₂ i₂ * u₃ i₃)) =
      ∑ p : Fin I₁ × Fin I₂ × Fin I₃,
        X p.1 p.2.1 p.2.2 * (u₁ p.1 * u₂ p.2.1 * u₃ p.2.2) := by
    simp only [Fintype.sum_prod_type]
  have hsq_le :
      (∑ i₁ : Fin I₁, ∑ i₂ : Fin I₂, ∑ i₃ : Fin I₃,
        X i₁ i₂ i₃ * (u₁ i₁ * u₂ i₂ * u₃ i₃)) ^ 2 ≤ tensorFrobInner X X := by
    rw [hrew]
    calc (∑ p : Fin I₁ × Fin I₂ × Fin I₃,
            X p.1 p.2.1 p.2.2 * (u₁ p.1 * u₂ p.2.1 * u₃ p.2.2)) ^ 2
        ≤ (∑ p : Fin I₁ × Fin I₂ × Fin I₃, X p.1 p.2.1 p.2.2 ^ 2) *
            ∑ p : Fin I₁ × Fin I₂ × Fin I₃, (u₁ p.1 * u₂ p.2.1 * u₃ p.2.2) ^ 2 := hcs
      _ ≤ tensorFrobInner X X * 1 := by
          rw [hsumX]
          exact mul_le_mul_of_nonneg_left hu_prod
            (by rw [← hsumX]; exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      _ = tensorFrobInner X X := mul_one _
  rw [tensorFrobNorm_def, ← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt hsq_le

end PreliminaryBoundsAndBridges

section ObjectiveGradients

private lemma hasDerivAt_quad_zero (c₀ c₁ c₂ : ℝ) :
    HasDerivAt (fun t : ℝ ↦ c₀ + c₁ * t + c₂ * t ^ 2) c₁ 0 := by
  have h0 : HasDerivAt (fun _ : ℝ ↦ c₀) 0 0 := hasDerivAt_const 0 c₀
  have h1 : HasDerivAt (fun t : ℝ ↦ c₁ * t) (c₁ * 1) 0 := (hasDerivAt_id (0 : ℝ)).const_mul c₁
  have h2 : HasDerivAt (fun t : ℝ ↦ c₂ * t ^ 2) (c₂ * (↑(2 : ℕ) * (0 : ℝ) ^ (2 - 1) * 1)) 0 :=
    ((hasDerivAt_id (0 : ℝ)).fun_pow 2).const_mul c₂
  convert (h0.fun_add h1).fun_add h2 using 1; ring

private lemma hasDerivAt_poly4_zero (c₀ c₁ c₂ c₃ c₄ : ℝ) :
    HasDerivAt (fun t : ℝ ↦ c₀ + c₁ * t + c₂ * t ^ 2 + c₃ * t ^ 3 + c₄ * t ^ 4) c₁ 0 := by
  have hq := hasDerivAt_quad_zero c₀ c₁ c₂
  have h3 : HasDerivAt (fun t : ℝ ↦ c₃ * t ^ 3) (c₃ * (↑(3 : ℕ) * (0 : ℝ) ^ (3 - 1) * 1)) 0 :=
    ((hasDerivAt_id (0 : ℝ)).fun_pow 3).const_mul c₃
  have h4 : HasDerivAt (fun t : ℝ ↦ c₄ * t ^ 4) (c₄ * (↑(4 : ℕ) * (0 : ℝ) ^ (4 - 1) * 1)) 0 :=
    ((hasDerivAt_id (0 : ℝ)).fun_pow 4).const_mul c₄
  convert (hq.fun_add h3).fun_add h4 using 1; ring

private lemma tensorFrobInner_comm {I₁ I₂ I₃ : ℕ} (X Y : Tensor3 I₁ I₂ I₃) :
    tensorFrobInner X Y = tensorFrobInner Y X := by
  simp only [tensorFrobInner_def, mul_comm]

private lemma tensorFrobInner_add_left {I₁ I₂ I₃ : ℕ} (X₁ X₂ Y : Tensor3 I₁ I₂ I₃) :
    tensorFrobInner (X₁ + X₂) Y = tensorFrobInner X₁ Y + tensorFrobInner X₂ Y := by
  simp only [tensorFrobInner_def, Pi.add_apply, add_mul, Finset.sum_add_distrib]

private lemma tensorFrobInner_add_right {I₁ I₂ I₃ : ℕ} (X Y₁ Y₂ : Tensor3 I₁ I₂ I₃) :
    tensorFrobInner X (Y₁ + Y₂) = tensorFrobInner X Y₁ + tensorFrobInner X Y₂ := by
  rw [tensorFrobInner_comm, tensorFrobInner_add_left, tensorFrobInner_comm Y₁,
    tensorFrobInner_comm Y₂]

private lemma tensorFrobInner_smul_left {I₁ I₂ I₃ : ℕ} (c : ℝ) (X Y : Tensor3 I₁ I₂ I₃) :
    tensorFrobInner (c • X) Y = c * tensorFrobInner X Y := by
  simp only [tensorFrobInner_def, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
    Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma tensorFrobInner_smul_right {I₁ I₂ I₃ : ℕ} (c : ℝ) (X Y : Tensor3 I₁ I₂ I₃) :
    tensorFrobInner X (c • Y) = c * tensorFrobInner X Y := by
  rw [tensorFrobInner_comm, tensorFrobInner_smul_left, tensorFrobInner_comm]

private lemma tensorFrobInner_self_nonneg {I₁ I₂ I₃ : ℕ} (X : Tensor3 I₁ I₂ I₃) :
    0 ≤ tensorFrobInner X X := by
  simp only [tensorFrobInner_def]
  exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
    Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _

private lemma tensorFrobNorm_sub_sq {I₁ I₂ I₃ : ℕ} (Y Z : Tensor3 I₁ I₂ I₃) :
    tensorFrobNorm (Y - Z) ^ 2 =
      tensorFrobInner Y Y - 2 * tensorFrobInner Y Z + tensorFrobInner Z Z := by
  rw [tensorFrobNorm_def, Real.sq_sqrt (tensorFrobInner_self_nonneg _)]
  have hexp : tensorFrobInner (Y - Z) (Y - Z) =
      tensorFrobInner Y Y - tensorFrobInner Y Z - tensorFrobInner Z Y + tensorFrobInner Z Z := by
    simp only [tensorFrobInner_def, Pi.sub_apply, sub_mul, mul_sub, Finset.sum_sub_distrib]; ring
  rw [hexp, tensorFrobInner_comm Z Y]; ring

private lemma bmtaObjective_eq_inner {m n d l r₁ r₂ : ℕ}
    (Qhat : Tensor3 m l m) (S : Matrix (Fin n) (Fin l) ℝ)
    (C : Tensor3 m d m) (Lambda : Matrix (Fin n) (Fin d) ℝ)
    (alpha : ℝ) (G : Tensor3 r₁ r₂ r₁)
    (X₁ : Matrix (Fin m) (Fin r₁) ℝ) (X₂ : Matrix (Fin n) (Fin r₂) ℝ) :
    bmtaObjective Qhat S C Lambda alpha G X₁ X₂ =
      (alpha * tensorFrobInner (mode2Prod S Qhat) (mode2Prod S Qhat) +
        (1 - alpha) * tensorFrobInner (mode2Prod Lambda C) (mode2Prod Lambda C)) +
      ((-2 * alpha) * tensorFrobInner (mode2Prod S Qhat) (symTuckerProd X₁ X₂ G) +
        (-2 * (1 - alpha)) * tensorFrobInner (mode2Prod Lambda C) (symTuckerProd X₁ X₂ G) +
        tensorFrobInner (symTuckerProd X₁ X₂ G) (symTuckerProd X₁ X₂ G)) := by
  rw [bmtaObjective_def, tensorFrobNorm_sub_sq, tensorFrobNorm_sub_sq]; ring

private lemma tuckerProd3_add_left {I₁ I₂ I₃ R₁ R₂ R₃ : ℕ}
    (S : Tensor3 R₁ R₂ R₃) (A₁ B₁ : Matrix (Fin I₁) (Fin R₁) ℝ)
    (A₂ : Matrix (Fin I₂) (Fin R₂) ℝ) (A₃ : Matrix (Fin I₃) (Fin R₃) ℝ) :
    tuckerProd3 S (A₁ + B₁) A₂ A₃ = tuckerProd3 S A₁ A₂ A₃ + tuckerProd3 S B₁ A₂ A₃ := by
  ext i₁ i₂ i₃
  simp only [tuckerProd3_apply, Matrix.add_apply, add_mul, Finset.sum_add_distrib, Pi.add_apply]

private lemma tuckerProd3_add_mid {I₁ I₂ I₃ R₁ R₂ R₃ : ℕ}
    (S : Tensor3 R₁ R₂ R₃) (A₁ : Matrix (Fin I₁) (Fin R₁) ℝ)
    (A₂ B₂ : Matrix (Fin I₂) (Fin R₂) ℝ) (A₃ : Matrix (Fin I₃) (Fin R₃) ℝ) :
    tuckerProd3 S A₁ (A₂ + B₂) A₃ = tuckerProd3 S A₁ A₂ A₃ + tuckerProd3 S A₁ B₂ A₃ := by
  ext i₁ i₂ i₃
  simp only [tuckerProd3_apply, Matrix.add_apply, Pi.add_apply, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
    Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma tuckerProd3_add_right {I₁ I₂ I₃ R₁ R₂ R₃ : ℕ}
    (S : Tensor3 R₁ R₂ R₃) (A₁ : Matrix (Fin I₁) (Fin R₁) ℝ)
    (A₂ : Matrix (Fin I₂) (Fin R₂) ℝ) (A₃ B₃ : Matrix (Fin I₃) (Fin R₃) ℝ) :
    tuckerProd3 S A₁ A₂ (A₃ + B₃) = tuckerProd3 S A₁ A₂ A₃ + tuckerProd3 S A₁ A₂ B₃ := by
  ext i₁ i₂ i₃
  simp only [tuckerProd3_apply, Matrix.add_apply, Pi.add_apply, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
    Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma tuckerProd3_smul_left {I₁ I₂ I₃ R₁ R₂ R₃ : ℕ}
    (S : Tensor3 R₁ R₂ R₃) (c : ℝ) (A₁ : Matrix (Fin I₁) (Fin R₁) ℝ)
    (A₂ : Matrix (Fin I₂) (Fin R₂) ℝ) (A₃ : Matrix (Fin I₃) (Fin R₃) ℝ) :
    tuckerProd3 S (c • A₁) A₂ A₃ = c • tuckerProd3 S A₁ A₂ A₃ := by
  ext i₁ i₂ i₃
  simp only [tuckerProd3_apply, Matrix.smul_apply, smul_eq_mul, Pi.smul_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
    Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma tuckerProd3_smul_mid {I₁ I₂ I₃ R₁ R₂ R₃ : ℕ}
    (S : Tensor3 R₁ R₂ R₃) (A₁ : Matrix (Fin I₁) (Fin R₁) ℝ)
    (c : ℝ) (A₂ : Matrix (Fin I₂) (Fin R₂) ℝ) (A₃ : Matrix (Fin I₃) (Fin R₃) ℝ) :
    tuckerProd3 S A₁ (c • A₂) A₃ = c • tuckerProd3 S A₁ A₂ A₃ := by
  ext i₁ i₂ i₃
  simp only [tuckerProd3_apply, Matrix.smul_apply, smul_eq_mul, Pi.smul_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
    Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma tuckerProd3_smul_right {I₁ I₂ I₃ R₁ R₂ R₃ : ℕ}
    (S : Tensor3 R₁ R₂ R₃) (A₁ : Matrix (Fin I₁) (Fin R₁) ℝ)
    (A₂ : Matrix (Fin I₂) (Fin R₂) ℝ) (c : ℝ) (A₃ : Matrix (Fin I₃) (Fin R₃) ℝ) :
    tuckerProd3 S A₁ A₂ (c • A₃) = c • tuckerProd3 S A₁ A₂ A₃ := by
  ext i₁ i₂ i₃
  simp only [tuckerProd3_apply, Matrix.smul_apply, smul_eq_mul, Pi.smul_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
    Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma tensorFrobInner_tuckerProd3_right {I₁ I₂ I₃ R₁ R₂ R₃ : ℕ}
    (W : Tensor3 I₁ I₂ I₃) (G : Tensor3 R₁ R₂ R₃)
    (A₁ : Matrix (Fin I₁) (Fin R₁) ℝ) (A₂ : Matrix (Fin I₂) (Fin R₂) ℝ)
    (A₃ : Matrix (Fin I₃) (Fin R₃) ℝ) :
    tensorFrobInner W (tuckerProd3 G A₁ A₂ A₃) =
      tensorFrobInner (tuckerProd3 W A₁ᵀ A₂ᵀ A₃ᵀ) G := by
  simp only [tensorFrobInner_def, tuckerProd3_apply, Matrix.transpose_apply]
  have hL :
      (∑ i₁ : Fin I₁, ∑ i₂ : Fin I₂, ∑ i₃ : Fin I₃,
        W i₁ i₂ i₃ * ∑ j₁ : Fin R₁, ∑ j₂ : Fin R₂, ∑ j₃ : Fin R₃,
          A₁ i₁ j₁ * A₂ i₂ j₂ * A₃ i₃ j₃ * G j₁ j₂ j₃) =
      ∑ p : (Fin I₁ × Fin I₂ × Fin I₃) × (Fin R₁ × Fin R₂ × Fin R₃),
        W p.1.1 p.1.2.1 p.1.2.2 *
          (A₁ p.1.1 p.2.1 * A₂ p.1.2.1 p.2.2.1 * A₃ p.1.2.2 p.2.2.2 * G p.2.1 p.2.2.1 p.2.2.2) := by
    simp only [Fintype.sum_prod_type, Finset.mul_sum]
  have hR :
      (∑ j₁ : Fin R₁, ∑ j₂ : Fin R₂, ∑ j₃ : Fin R₃,
        (∑ i₁ : Fin I₁, ∑ i₂ : Fin I₂, ∑ i₃ : Fin I₃,
          A₁ i₁ j₁ * A₂ i₂ j₂ * A₃ i₃ j₃ * W i₁ i₂ i₃) * G j₁ j₂ j₃) =
      ∑ p : (Fin R₁ × Fin R₂ × Fin R₃) × (Fin I₁ × Fin I₂ × Fin I₃),
        W p.2.1 p.2.2.1 p.2.2.2 *
          (A₁ p.2.1 p.1.1 * A₂ p.2.2.1 p.1.2.1 * A₃ p.2.2.2 p.1.2.2 * G p.1.1 p.1.2.1 p.1.2.2) := by
    simp only [Fintype.sum_prod_type, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j₁ _ ↦ Finset.sum_congr rfl fun j₂ _ ↦
      Finset.sum_congr rfl fun j₃ _ ↦ Finset.sum_congr rfl fun i₁ _ ↦
        Finset.sum_congr rfl fun i₂ _ ↦ Finset.sum_congr rfl fun i₃ _ ↦ by ring
  rw [hL, hR]
  exact (Equiv.prodComm (Fin I₁ × Fin I₂ × Fin I₃) (Fin R₁ × Fin R₂ × Fin R₃)).sum_comp
    (fun p : (Fin R₁ × Fin R₂ × Fin R₃) × (Fin I₁ × Fin I₂ × Fin I₃) ↦
      W p.2.1 p.2.2.1 p.2.2.2 *
        (A₁ p.2.1 p.1.1 * A₂ p.2.2.1 p.1.2.1 * A₃ p.2.2.2 p.1.2.2 * G p.1.1 p.1.2.1 p.1.2.2))

private lemma sum_mul_matrix_mul {a b c : ℕ}
    (U : Matrix (Fin a) (Fin c) ℝ) (dX : Matrix (Fin a) (Fin b) ℝ)
    (B : Matrix (Fin b) (Fin c) ℝ) :
    (∑ i : Fin a, ∑ col : Fin c, U i col * (dX * B) i col) =
      ∑ i : Fin a, ∑ j : Fin b, (U * Bᵀ) i j * dX i j := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun col _ ↦ by ring

private def transpose13 {a b : ℕ} (T : Tensor3 a b a) : Tensor3 a b a :=
  fun i₁ i₂ i₃ ↦ T i₃ i₂ i₁

private lemma transpose13_mode2Prod {m n l : ℕ}
    (M : Matrix (Fin n) (Fin l) ℝ) (T : Tensor3 m l m) :
    transpose13 (mode2Prod M T) = mode2Prod M (transpose13 T) := by
  ext i₁ i₂ i₃
  simp [transpose13, mode2Prod_apply]

private lemma transpose13_tuckerProd3 {m n r₁ r₂ : ℕ}
    (G : Tensor3 r₁ r₂ r₁) (X₁ : Matrix (Fin m) (Fin r₁) ℝ) (X₂ : Matrix (Fin n) (Fin r₂) ℝ) :
    transpose13 (tuckerProd3 G X₁ X₂ X₁) = tuckerProd3 (transpose13 G) X₁ X₂ X₁ := by
  ext i₁ i₂ i₃
  simp only [transpose13, tuckerProd3_apply]
  rw [Finset.sum_comm]
  conv_lhs =>
    arg 2; ext j₂
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j₃ _ ↦ Finset.sum_congr rfl fun j₂ _ ↦
    Finset.sum_congr rfl fun j₁ _ ↦ by ring

private lemma tensorFrobInner_tuckerProd3_mode1 {m n r₁ r₂ : ℕ}
    (W : Tensor3 m n m) (G : Tensor3 r₁ r₂ r₁)
    (dX₁ X₁ : Matrix (Fin m) (Fin r₁) ℝ) (X₂ : Matrix (Fin n) (Fin r₂) ℝ) :
    tensorFrobInner W (tuckerProd3 G dX₁ X₂ X₁) =
      ∑ i : Fin m, ∑ j : Fin r₁,
        (unfold1 W * (unfold1 G * (kronMat X₁ X₂)ᵀ)ᵀ) i j * dX₁ i j := by
  rw [tensorFrobInner_eq_unfold1, unfold1_tuckerProd3, Matrix.mul_assoc]
  exact sum_mul_matrix_mul _ _ _

private lemma tensorFrobInner_tuckerProd3_mode3 {m n r₁ r₂ : ℕ}
    (W : Tensor3 m n m) (G : Tensor3 r₁ r₂ r₁)
    (X₁ dX₁ : Matrix (Fin m) (Fin r₁) ℝ) (X₂ : Matrix (Fin n) (Fin r₂) ℝ) :
    tensorFrobInner W (tuckerProd3 G X₁ X₂ dX₁) =
      ∑ i : Fin m, ∑ j : Fin r₁,
        (unfold1 (transpose13 W) *
          (unfold1 (transpose13 G) * (kronMat X₁ X₂)ᵀ)ᵀ) i j * dX₁ i j := by
  have hswap : tensorFrobInner W (tuckerProd3 G X₁ X₂ dX₁) =
      tensorFrobInner (transpose13 W) (tuckerProd3 (transpose13 G) dX₁ X₂ X₁) := by
    simp only [tensorFrobInner_def, transpose13, tuckerProd3_apply]
    have hL :
        (∑ i₁ : Fin m, ∑ i₂ : Fin n, ∑ i₃ : Fin m,
          W i₁ i₂ i₃ * ∑ j₁ : Fin r₁, ∑ j₂ : Fin r₂, ∑ j₃ : Fin r₁,
            X₁ i₁ j₁ * X₂ i₂ j₂ * dX₁ i₃ j₃ * G j₁ j₂ j₃) =
        ∑ p : (Fin m × Fin n × Fin m) × (Fin r₁ × Fin r₂ × Fin r₁),
          W p.1.1 p.1.2.1 p.1.2.2 *
            (X₁ p.1.1 p.2.1 * X₂ p.1.2.1 p.2.2.1 * dX₁ p.1.2.2 p.2.2.2 *
              G p.2.1 p.2.2.1 p.2.2.2) := by
      simp only [Fintype.sum_prod_type, Finset.mul_sum]
    have hR :
        (∑ i₁ : Fin m, ∑ i₂ : Fin n, ∑ i₃ : Fin m,
          W i₃ i₂ i₁ * ∑ j₁ : Fin r₁, ∑ j₂ : Fin r₂, ∑ j₃ : Fin r₁,
            dX₁ i₁ j₁ * X₂ i₂ j₂ * X₁ i₃ j₃ * G j₃ j₂ j₁) =
        ∑ p : (Fin m × Fin n × Fin m) × (Fin r₁ × Fin r₂ × Fin r₁),
          W p.1.2.2 p.1.2.1 p.1.1 *
            (dX₁ p.1.1 p.2.1 * X₂ p.1.2.1 p.2.2.1 * X₁ p.1.2.2 p.2.2.2 *
              G p.2.2.2 p.2.2.1 p.2.1) := by
      simp only [Fintype.sum_prod_type, Finset.mul_sum]
    rw [hL, hR]
    let e : (Fin m × Fin n × Fin m) × (Fin r₁ × Fin r₂ × Fin r₁) ≃
        (Fin m × Fin n × Fin m) × (Fin r₁ × Fin r₂ × Fin r₁) :=
      { toFun := fun p ↦ ((p.1.2.2, p.1.2.1, p.1.1), (p.2.2.2, p.2.2.1, p.2.1))
        invFun := fun p ↦ ((p.1.2.2, p.1.2.1, p.1.1), (p.2.2.2, p.2.2.1, p.2.1))
        left_inv := fun p ↦ by rcases p with ⟨⟨a, b, c⟩, ⟨x, y, z⟩⟩; rfl
        right_inv := fun p ↦ by rcases p with ⟨⟨a, b, c⟩, ⟨x, y, z⟩⟩; rfl }
    have hcomp := e.sum_comp
      (fun p : (Fin m × Fin n × Fin m) × (Fin r₁ × Fin r₂ × Fin r₁) ↦
        W p.1.2.2 p.1.2.1 p.1.1 *
          (dX₁ p.1.1 p.2.1 * X₂ p.1.2.1 p.2.2.1 * X₁ p.1.2.2 p.2.2.2 *
            G p.2.2.2 p.2.2.1 p.2.1))
    rw [← hcomp]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    dsimp [e]
    ring
  rw [hswap]
  exact tensorFrobInner_tuckerProd3_mode1 _ _ _ _ _

private lemma tensorFrobInner_tuckerProd3_mode2 {m n r₁ r₂ : ℕ}
    (W : Tensor3 m n m) (G : Tensor3 r₁ r₂ r₁)
    (X₁ : Matrix (Fin m) (Fin r₁) ℝ) (dX₂ : Matrix (Fin n) (Fin r₂) ℝ) :
    tensorFrobInner W (tuckerProd3 G X₁ dX₂ X₁) =
      ∑ i : Fin n, ∑ j : Fin r₂,
        (unfold2 W * (unfold2 G * (kronMat X₁ X₁)ᵀ)ᵀ) i j * dX₂ i j := by
  rw [tensorFrobInner_eq_unfold2, unfold2_tuckerProd3, Matrix.mul_assoc]
  exact sum_mul_matrix_mul _ _ _

private lemma hasDerivAt_weighted_frobNorm_sq_linear {I₁ I₂ I₃ : ℕ}
    (alpha : ℝ) (Y₁ Y₂ Z₀ dZ : Tensor3 I₁ I₂ I₃) :
    HasDerivAt
      (fun t : ℝ ↦
        alpha * tensorFrobNorm (Y₁ - (Z₀ + t • dZ)) ^ 2 +
          (1 - alpha) * tensorFrobNorm (Y₂ - (Z₀ + t • dZ)) ^ 2)
      ((-2 * alpha) * tensorFrobInner Y₁ dZ +
        (-2 * (1 - alpha)) * tensorFrobInner Y₂ dZ + 2 * tensorFrobInner Z₀ dZ) 0 := by
  have hpoly :
      (fun t : ℝ ↦
        alpha * tensorFrobNorm (Y₁ - (Z₀ + t • dZ)) ^ 2 +
          (1 - alpha) * tensorFrobNorm (Y₂ - (Z₀ + t • dZ)) ^ 2) =
      fun t : ℝ ↦
        (alpha * tensorFrobInner Y₁ Y₁ + (1 - alpha) * tensorFrobInner Y₂ Y₂ +
          ((-2 * alpha) * tensorFrobInner Y₁ Z₀ +
            (-2 * (1 - alpha)) * tensorFrobInner Y₂ Z₀ + tensorFrobInner Z₀ Z₀)) +
        ((-2 * alpha) * tensorFrobInner Y₁ dZ +
          (-2 * (1 - alpha)) * tensorFrobInner Y₂ dZ + 2 * tensorFrobInner Z₀ dZ) * t +
        tensorFrobInner dZ dZ * t ^ 2 := by
    ext t
    rw [tensorFrobNorm_sub_sq, tensorFrobNorm_sub_sq]
    simp only [tensorFrobInner_add_left, tensorFrobInner_add_right,
      tensorFrobInner_smul_left, tensorFrobInner_smul_right]
    rw [tensorFrobInner_comm dZ Z₀]
    ring
  rw [hpoly]
  exact hasDerivAt_quad_zero _ _ _

/-- Directional derivative of `bmtaObjective` with respect to the core tensor `G`
(`Sections/04-Problem_Formulation.tex:148-150`, Equation 9). -/
theorem hasDerivAt_bmtaObjective_G {m n d l r₁ r₂ : ℕ}
    (Qhat : Tensor3 m l m) (S : Matrix (Fin n) (Fin l) ℝ)
    (C : Tensor3 m d m) (Lambda : Matrix (Fin n) (Fin d) ℝ)
    (alpha : ℝ) (G dG : Tensor3 r₁ r₂ r₁)
    (X₁ : Matrix (Fin m) (Fin r₁) ℝ) (X₂ : Matrix (Fin n) (Fin r₂) ℝ) :
    HasDerivAt (fun t : ℝ ↦ bmtaObjective Qhat S C Lambda alpha (G + t • dG) X₁ X₂)
      (tensorFrobInner (gradG Qhat S C Lambda alpha G X₁ X₂) dG) 0 := by
  set Y₁ := mode2Prod S Qhat
  set Y₂ := mode2Prod Lambda C
  set Z₀ := symTuckerProd X₁ X₂ G
  set dZ := symTuckerProd X₁ X₂ dG
  have hlin : ∀ t : ℝ, symTuckerProd X₁ X₂ (G + t • dG) = Z₀ + t • dZ := fun t ↦ by
    simp only [Z₀, dZ, symTuckerProd_def, tuckerProd3_add_core, tuckerProd3_smul_core]
  have hgrad :
      (-2 * alpha) * tensorFrobInner Y₁ dZ +
        (-2 * (1 - alpha)) * tensorFrobInner Y₂ dZ + 2 * tensorFrobInner Z₀ dZ =
      tensorFrobInner (gradG Qhat S C Lambda alpha G X₁ X₂) dG := by
    rw [gradG_def]
    simp only [Y₁, Y₂, Z₀, dZ, symTuckerProd_def,
      tensorFrobInner_tuckerProd3_right _ dG X₁ X₂ X₁, tuckerProd3_tuckerProd3,
      tensorFrobInner_add_left, tensorFrobInner_smul_left]
  have hderiv := hasDerivAt_weighted_frobNorm_sq_linear alpha Y₁ Y₂ Z₀ dZ
  simp only [bmtaObjective_def, hlin, ← hgrad]
  exact hderiv

/-- Directional derivative of `bmtaObjective` with respect to the mode-1 occurrence of `X₁`
while holding the mode-3 factor `X₁` inside `B₁ = G_(1) (X₁ ⊗ X₂)ᵀ` fixed
(`Sections/04-Problem_Formulation.tex:160-164`, Equation 12 and sign repair in Eq. (12)). -/
theorem hasDerivAt_bmtaObjective_mode1 {m n d l r₁ r₂ : ℕ}
    (Qhat : Tensor3 m l m) (S : Matrix (Fin n) (Fin l) ℝ)
    (C : Tensor3 m d m) (Lambda : Matrix (Fin n) (Fin d) ℝ)
    (alpha : ℝ) (G : Tensor3 r₁ r₂ r₁)
    (X₁ dX₁ : Matrix (Fin m) (Fin r₁) ℝ) (X₂ : Matrix (Fin n) (Fin r₂) ℝ) :
    HasDerivAt (fun t : ℝ ↦
      alpha * tensorFrobNorm (mode2Prod S Qhat - tuckerProd3 G (X₁ + t • dX₁) X₂ X₁) ^ 2 +
        (1 - alpha) *
          tensorFrobNorm (mode2Prod Lambda C - tuckerProd3 G (X₁ + t • dX₁) X₂ X₁) ^ 2)
      (∑ i : Fin m, ∑ j : Fin r₁, gradX1 Qhat S C Lambda alpha G X₁ X₂ i j * dX₁ i j) 0 := by
  set Y₁ := mode2Prod S Qhat
  set Y₂ := mode2Prod Lambda C
  set Z₀ := tuckerProd3 G X₁ X₂ X₁
  set dZ := tuckerProd3 G dX₁ X₂ X₁
  have hlin : ∀ t : ℝ, tuckerProd3 G (X₁ + t • dX₁) X₂ X₁ = Z₀ + t • dZ := fun t ↦ by
    simp only [Z₀, dZ, tuckerProd3_add_left, tuckerProd3_smul_left]
  have hgrad :
      (-2 * alpha) * tensorFrobInner Y₁ dZ +
        (-2 * (1 - alpha)) * tensorFrobInner Y₂ dZ + 2 * tensorFrobInner Z₀ dZ =
      ∑ i : Fin m, ∑ j : Fin r₁, gradX1 Qhat S C Lambda alpha G X₁ X₂ i j * dX₁ i j := by
    simp only [dZ, tensorFrobInner_tuckerProd3_mode1]
    have hZ₀ : unfold1 Z₀ = X₁ * (unfold1 G * (kronMat X₁ X₂)ᵀ) := by
      simp only [Z₀, unfold1_tuckerProd3, Matrix.mul_assoc]
    rw [hZ₀, gradX1_def]
    dsimp only
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, add_mul,
      Finset.sum_add_distrib, Finset.mul_sum]
    refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_
    · refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    · refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    · refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
        rw [Matrix.mul_assoc]; ring
  have hderiv := hasDerivAt_weighted_frobNorm_sq_linear alpha Y₁ Y₂ Z₀ dZ
  simp only [hlin, ← hgrad]
  exact hderiv

/-- Full directional derivative of `bmtaObjective` with respect to `X₁` across both symmetric
modes 1 and 3 (`Sections/04-Problem_Formulation.tex:144, 160-164`). -/
theorem hasDerivAt_bmtaObjective_X1 {m n d l r₁ r₂ : ℕ}
    (Qhat : Tensor3 m l m) (S : Matrix (Fin n) (Fin l) ℝ)
    (C : Tensor3 m d m) (Lambda : Matrix (Fin n) (Fin d) ℝ)
    (alpha : ℝ) (G : Tensor3 r₁ r₂ r₁)
    (X₁ dX₁ : Matrix (Fin m) (Fin r₁) ℝ) (X₂ : Matrix (Fin n) (Fin r₂) ℝ) :
    HasDerivAt (fun t : ℝ ↦ bmtaObjective Qhat S C Lambda alpha G (X₁ + t • dX₁) X₂)
      (∑ i : Fin m, ∑ j : Fin r₁,
        (gradX1 Qhat S C Lambda alpha G X₁ X₂ i j +
          gradX1 (fun a b c ↦ Qhat c b a) S (fun a b c ↦ C c b a) Lambda alpha
            (fun a b c ↦ G c b a) X₁ X₂ i j) * dX₁ i j) 0 := by
  set Y₁ := mode2Prod S Qhat
  set Y₂ := mode2Prod Lambda C
  set Z₀ := tuckerProd3 G X₁ X₂ X₁
  set Z₁ := tuckerProd3 G dX₁ X₂ X₁ + tuckerProd3 G X₁ X₂ dX₁
  set Z₂ := tuckerProd3 G dX₁ X₂ dX₁
  have hquad : ∀ t : ℝ, symTuckerProd (X₁ + t • dX₁) X₂ G = Z₀ + t • Z₁ + t ^ 2 • Z₂ := fun t ↦ by
    simp only [Z₀, Z₁, Z₂, symTuckerProd_def, tuckerProd3_add_left, tuckerProd3_add_right,
      tuckerProd3_smul_left, tuckerProd3_smul_right]
    ext i₁ i₂ i₃
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hpoly : (fun t : ℝ ↦ bmtaObjective Qhat S C Lambda alpha G (X₁ + t • dX₁) X₂) =
      fun t : ℝ ↦
        (alpha * tensorFrobInner Y₁ Y₁ + (1 - alpha) * tensorFrobInner Y₂ Y₂ +
          ((-2 * alpha) * tensorFrobInner Y₁ Z₀ +
            (-2 * (1 - alpha)) * tensorFrobInner Y₂ Z₀ + tensorFrobInner Z₀ Z₀)) +
        ((-2 * alpha) * tensorFrobInner Y₁ Z₁ +
          (-2 * (1 - alpha)) * tensorFrobInner Y₂ Z₁ + 2 * tensorFrobInner Z₀ Z₁) * t +
        ((-2 * alpha) * tensorFrobInner Y₁ Z₂ +
          (-2 * (1 - alpha)) * tensorFrobInner Y₂ Z₂ +
          2 * tensorFrobInner Z₀ Z₂ + tensorFrobInner Z₁ Z₁) * t ^ 2 +
        (2 * tensorFrobInner Z₁ Z₂) * t ^ 3 +
        tensorFrobInner Z₂ Z₂ * t ^ 4 := by
    ext t
    rw [bmtaObjective_eq_inner, hquad t]
    simp only [tensorFrobInner_add_left, tensorFrobInner_add_right,
      tensorFrobInner_smul_left, tensorFrobInner_smul_right]
    rw [tensorFrobInner_comm Z₁ Z₀, tensorFrobInner_comm Z₂ Z₀, tensorFrobInner_comm Z₂ Z₁]
    ring
  have hterm1 : ∀ W : Tensor3 m n m,
      tensorFrobInner W Z₁ =
        ∑ i : Fin m, ∑ j : Fin r₁,
          (unfold1 W * (unfold1 G * (kronMat X₁ X₂)ᵀ)ᵀ +
            unfold1 (transpose13 W) * (unfold1 (transpose13 G) * (kronMat X₁ X₂)ᵀ)ᵀ) i j *
            dX₁ i j := fun W ↦ by
    rw [tensorFrobInner_add_right, tensorFrobInner_tuckerProd3_mode1,
      tensorFrobInner_tuckerProd3_mode3]
    simp only [Matrix.add_apply, add_mul, Finset.sum_add_distrib]
  have hZ₀ : unfold1 Z₀ = X₁ * (unfold1 G * (kronMat X₁ X₂)ᵀ) := by
    simp only [Z₀, unfold1_tuckerProd3, Matrix.mul_assoc]
  have hZ₀t : unfold1 (transpose13 Z₀) = X₁ * (unfold1 (transpose13 G) * (kronMat X₁ X₂)ᵀ) := by
    simp only [Z₀, transpose13_tuckerProd3, unfold1_tuckerProd3, Matrix.mul_assoc]
  have hgrad :
      (-2 * alpha) * tensorFrobInner Y₁ Z₁ +
        (-2 * (1 - alpha)) * tensorFrobInner Y₂ Z₁ + 2 * tensorFrobInner Z₀ Z₁ =
      ∑ i : Fin m, ∑ j : Fin r₁,
        (gradX1 Qhat S C Lambda alpha G X₁ X₂ i j +
          gradX1 (fun a b c ↦ Qhat c b a) S (fun a b c ↦ C c b a) Lambda alpha
            (fun a b c ↦ G c b a) X₁ X₂ i j) * dX₁ i j := by
    rw [hterm1 Y₁, hterm1 Y₂, hterm1 Z₀, hZ₀, hZ₀t]
    change _ = ∑ i : Fin m, ∑ j : Fin r₁,
      (gradX1 Qhat S C Lambda alpha G X₁ X₂ i j +
        gradX1 (transpose13 Qhat) S (transpose13 C) Lambda alpha
          (transpose13 G) X₁ X₂ i j) * dX₁ i j
    rw [gradX1_def, gradX1_def]
    dsimp only
    simp only [Y₁, Y₂, transpose13_mode2Prod, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      Finset.mul_sum]
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ by simp only [Matrix.mul_assoc]; ring
  rw [hpoly, ← hgrad]
  exact hasDerivAt_poly4_zero _ _ _ _ _

/-- When `Qhat`, `C`, and `G` are symmetric across modes 1 and 3, the full directional derivative
of `bmtaObjective` with respect to `X₁` equals `2 * ⟨gradX1, dX₁⟩`. -/
theorem hasDerivAt_bmtaObjective_X1_of_sym {m n d l r₁ r₂ : ℕ}
    (Qhat : Tensor3 m l m) (S : Matrix (Fin n) (Fin l) ℝ)
    (C : Tensor3 m d m) (Lambda : Matrix (Fin n) (Fin d) ℝ)
    (alpha : ℝ) (G : Tensor3 r₁ r₂ r₁)
    (hQhat : ∀ i₁ i₂ i₃, Qhat i₁ i₂ i₃ = Qhat i₃ i₂ i₁)
    (hC : ∀ i₁ i₂ i₃, C i₁ i₂ i₃ = C i₃ i₂ i₁)
    (hG : ∀ j₁ j₂ j₃, G j₁ j₂ j₃ = G j₃ j₂ j₁)
    (X₁ dX₁ : Matrix (Fin m) (Fin r₁) ℝ) (X₂ : Matrix (Fin n) (Fin r₂) ℝ) :
    HasDerivAt (fun t : ℝ ↦ bmtaObjective Qhat S C Lambda alpha G (X₁ + t • dX₁) X₂)
      (2 * ∑ i : Fin m, ∑ j : Fin r₁, gradX1 Qhat S C Lambda alpha G X₁ X₂ i j * dX₁ i j) 0 := by
  have hQ' : (fun a b c ↦ Qhat c b a) = Qhat := by ext a b c; exact hQhat c b a
  have hC' : (fun a b c ↦ C c b a) = C := by ext a b c; exact hC c b a
  have hG' : (fun a b c ↦ G c b a) = G := by ext a b c; exact hG c b a
  have h := hasDerivAt_bmtaObjective_X1 Qhat S C Lambda alpha G X₁ dX₁ X₂
  rw [hQ', hC', hG'] at h
  convert h using 1
  simp only [two_mul, add_mul, Finset.sum_add_distrib]

/-- Directional derivative of `bmtaObjective` with respect to `X₂`
(`Sections/04-Problem_Formulation.tex:160-164`, Equation 12 and sign repair in Eq. (12)). -/
theorem hasDerivAt_bmtaObjective_X2 {m n d l r₁ r₂ : ℕ}
    (Qhat : Tensor3 m l m) (S : Matrix (Fin n) (Fin l) ℝ)
    (C : Tensor3 m d m) (Lambda : Matrix (Fin n) (Fin d) ℝ)
    (alpha : ℝ) (G : Tensor3 r₁ r₂ r₁)
    (X₁ : Matrix (Fin m) (Fin r₁) ℝ) (X₂ dX₂ : Matrix (Fin n) (Fin r₂) ℝ) :
    HasDerivAt (fun t : ℝ ↦ bmtaObjective Qhat S C Lambda alpha G X₁ (X₂ + t • dX₂))
      (∑ i : Fin n, ∑ j : Fin r₂, gradX2 Qhat S C Lambda alpha G X₁ X₂ i j * dX₂ i j) 0 := by
  set Y₁ := mode2Prod S Qhat
  set Y₂ := mode2Prod Lambda C
  set Z₀ := symTuckerProd X₁ X₂ G
  set dZ := symTuckerProd X₁ dX₂ G
  have hlin : ∀ t : ℝ, symTuckerProd X₁ (X₂ + t • dX₂) G = Z₀ + t • dZ := fun t ↦ by
    simp only [Z₀, dZ, symTuckerProd_def, tuckerProd3_add_mid, tuckerProd3_smul_mid]
  have hgrad :
      (-2 * alpha) * tensorFrobInner Y₁ dZ +
        (-2 * (1 - alpha)) * tensorFrobInner Y₂ dZ + 2 * tensorFrobInner Z₀ dZ =
      ∑ i : Fin n, ∑ j : Fin r₂, gradX2 Qhat S C Lambda alpha G X₁ X₂ i j * dX₂ i j := by
    simp only [dZ, symTuckerProd_def, tensorFrobInner_tuckerProd3_mode2]
    have hZ₀ : unfold2 Z₀ = X₂ * (unfold2 G * (kronMat X₁ X₁)ᵀ) := by
      simp only [Z₀, symTuckerProd_def, unfold2_tuckerProd3, Matrix.mul_assoc]
    rw [hZ₀, gradX2_def]
    dsimp only
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, add_mul,
      Finset.sum_add_distrib, Finset.mul_sum]
    refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_
    · refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    · refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    · refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
        rw [Matrix.mul_assoc]; ring
  have hderiv := hasDerivAt_weighted_frobNorm_sq_linear alpha Y₁ Y₂ Z₀ dZ
  simp only [bmtaObjective_def, hlin, ← hgrad]
  exact hderiv

end ObjectiveGradients

end Papers.arxiv_2608_05463

end
