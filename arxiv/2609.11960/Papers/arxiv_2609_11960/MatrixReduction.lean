module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. Thamban Nair, "A Finite Data Based
   Regularization in a Normed Linear Space Setting", arXiv:2609.11960,
   https://arxiv.org/abs/2609.11960. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Papers.arxiv_2609_11960.SubspaceDecomposition

/-!
# Matrix Reduction, Positive Definiteness, and Exact Coefficient System

Formalizes the finite-dimensional matrix reduction of the normal equation onto the biorthogonal
subspace `X₀ = Submodule.span ℝ (Set.range h)` from Section 5 (`lines 491–552`) and the design
matrix factorization from Section 6.2 (`lines 615–630`) of M. Thamban Nair,
*A Finite Data Based Regularization in a Normed Linear Space Setting*
(`FDR.tex`, `arXiv:2609.11960`):

1. **Design matrix, Gram matrix, and RHS vector**: defines `Papers.arxiv_2609_11960.designMatrix`
   (`B`), `Papers.arxiv_2609_11960.gramMatrix` (`A`), and `Papers.arxiv_2609_11960.rhsVec` (`v`),
   proves the factorizations `gramMatrix_eq_transpose_mul_diagonal_mul` (`A = Bᵀ diag(w) B`) and
   `rhsVec_eq_transpose_mulVec` (`v = Bᵀ (w ⊙ ξ)`), and derives the weighted adjoint pairing
   `weightedInner_toCore_designMatrix_mulVec` (`⟪B x, y⟫_w = x ⬝ᵥ B^* y`) and
   `rhsVec_designMatrix_mulVec` (`B^* (B x) = A x`).
2. **Matrix reduction equivalence**: shows that for `f₀ = ∑ j, α j • h j ∈ X₀`, the normal
   equation `normalDualOp φ (weightedInnerCore hw) f₀ = phiAdjoint φ (weightedInnerCore hw) ξ`
   (and equivalently `f₀ = generalizedSol ... ξ`) holds if and only if
   `gramMatrix φ h w *ᵥ α = rhsVec φ h w ξ`.
3. **Symmetry, positive definiteness, and invertibility**: establishes symmetry and Hermitianness
   of `gramMatrix`, the quadratic form identity
   `u ⬝ᵥ (gramMatrix φ h w *ᵥ u) = ∑ i, w i * (∑ j, φ i (h j) * u j) ^ 2`, positive
   semidefiniteness for nonnegative weights, injectivity of `(designMatrix φ h).mulVec`, positive
   definiteness for positive weights under `hbiorth` and `span ψ ≤ span φ`, trivial kernel
   `ker (gramMatrix φ h w).mulVecLin = ⊥`, injectivity of `mulVec`, and `IsUnit`.
4. **Exact and source-condition coefficient vectors**: proves unique solvability of
   `gramMatrix φ h w *ᵥ u = rhsVec φ h w ξ` and `gramMatrix φ h w *ᵥ w_vec = exactCoeff φ h w ξ`,
   defines `Papers.arxiv_2609_11960.exactCoeff` (`u† = A⁻¹ v`) and
   `Papers.arxiv_2609_11960.sourceCoeff` (`w = A⁻¹ u†`), and identifies
   `∑ j, exactCoeff φ h w ξ j • h j` with `generalizedSol`.

## Main declarations

* `Papers.arxiv_2609_11960.designMatrix`, `Papers.arxiv_2609_11960.designMatrix_def`,
  `Papers.arxiv_2609_11960.designMatrix_apply`,
  `Papers.arxiv_2609_11960.phi_sum_smul_eq_designMatrix_mulVec`,
  `Papers.arxiv_2609_11960.phiOp_sum_smul_eq_toCore`,
  `Papers.arxiv_2609_11960.weightedInner_toCore_designMatrix_mulVec`,
  `Papers.arxiv_2609_11960.rhsVec_designMatrix_mulVec`.
* `Papers.arxiv_2609_11960.gramMatrix`, `Papers.arxiv_2609_11960.gramMatrix_def`,
  `Papers.arxiv_2609_11960.gramMatrix_apply`,
  `Papers.arxiv_2609_11960.gramMatrix_eq_transpose_mul_diagonal_mul`.
* `Papers.arxiv_2609_11960.rhsVec`, `Papers.arxiv_2609_11960.rhsVec_def`,
  `Papers.arxiv_2609_11960.rhsVec_apply`,
  `Papers.arxiv_2609_11960.rhsVec_eq_transpose_mulVec`.
* `Papers.arxiv_2609_11960.normalDualOp_sum_smul_apply`,
  `Papers.arxiv_2609_11960.phiAdjoint_toCore_apply`,
  `Papers.arxiv_2609_11960.normalDualOp_sum_smul_eq_iff_gramMatrix_mulVec`,
  `Papers.arxiv_2609_11960.sum_smul_eq_generalizedSol_iff_gramMatrix_mulVec`.
* `Papers.arxiv_2609_11960.gramMatrix_transpose`, `Papers.arxiv_2609_11960.gramMatrix_isHermitian`,
  `Papers.arxiv_2609_11960.dotProduct_gramMatrix_mulVec`,
  `Papers.arxiv_2609_11960.gramMatrix_posSemidef`,
  `Papers.arxiv_2609_11960.designMatrix_mulVec_injective`,
  `Papers.arxiv_2609_11960.gramMatrix_posDef`,
  `Papers.arxiv_2609_11960.gramMatrix_mulVec_injective`,
  `Papers.arxiv_2609_11960.ker_gramMatrix_eq_bot`,
  `Papers.arxiv_2609_11960.isUnit_gramMatrix`.
* `Papers.arxiv_2609_11960.exactCoeff`, `Papers.arxiv_2609_11960.exactCoeff_def`,
  `Papers.arxiv_2609_11960.gramMatrix_mulVec_exactCoeff`,
  `Papers.arxiv_2609_11960.eq_exactCoeff_iff_gramMatrix_mulVec_eq`,
  `Papers.arxiv_2609_11960.existsUnique_gramMatrix_mulVec_eq`,
  `Papers.arxiv_2609_11960.sum_exactCoeff_smul_eq_generalizedSol`.
* `Papers.arxiv_2609_11960.sourceCoeff`, `Papers.arxiv_2609_11960.sourceCoeff_def`,
  `Papers.arxiv_2609_11960.gramMatrix_mulVec_sourceCoeff`,
  `Papers.arxiv_2609_11960.eq_sourceCoeff_iff_gramMatrix_mulVec_eq`,
  `Papers.arxiv_2609_11960.existsUnique_sourceCoeff`.
* `Papers.arxiv_2609_11960.exists_matrixReduction_witness_finTwo`: non-vacuity witness on
  `EuclideanSpace ℝ (Fin 2)` with non-unit weights and non-surjective evaluation operator.

## Source correspondence

* `FDR.tex`, Section 5 (`\label{matrix-0}`, `lines 506–507`) and
  Section 6.2 (`lines 615–630`):
  `Papers.arxiv_2609_11960.designMatrix`, `Papers.arxiv_2609_11960.gramMatrix`,
  `Papers.arxiv_2609_11960.rhsVec`,
  `Papers.arxiv_2609_11960.gramMatrix_eq_transpose_mul_diagonal_mul`,
  `Papers.arxiv_2609_11960.rhsVec_eq_transpose_mulVec`,
  `Papers.arxiv_2609_11960.weightedInner_toCore_designMatrix_mulVec`,
  `Papers.arxiv_2609_11960.rhsVec_designMatrix_mulVec`.
* `FDR.tex`, Section 5 (`\label{matrix-1}`, `lines 494–516`):
  `Papers.arxiv_2609_11960.normalDualOp_sum_smul_apply`,
  `Papers.arxiv_2609_11960.phiAdjoint_toCore_apply`,
  `Papers.arxiv_2609_11960.normalDualOp_sum_smul_eq_iff_gramMatrix_mulVec`,
  `Papers.arxiv_2609_11960.sum_smul_eq_generalizedSol_iff_gramMatrix_mulVec`.
* `FDR.tex`, Section 5, Theorem `\label{Th-matrix-pos-self}` and
  Equation `\label{pos-def}` (`lines 520–544`):
  `Papers.arxiv_2609_11960.gramMatrix_transpose`, `Papers.arxiv_2609_11960.gramMatrix_isHermitian`,
  `Papers.arxiv_2609_11960.dotProduct_gramMatrix_mulVec`,
  `Papers.arxiv_2609_11960.gramMatrix_posSemidef`,
  `Papers.arxiv_2609_11960.designMatrix_mulVec_injective`,
  `Papers.arxiv_2609_11960.gramMatrix_posDef`,
  `Papers.arxiv_2609_11960.gramMatrix_mulVec_injective`,
  `Papers.arxiv_2609_11960.ker_gramMatrix_eq_bot`,
  `Papers.arxiv_2609_11960.isUnit_gramMatrix`.
* `FDR.tex`, Section 5, Corollary `\label{cor-matrix-pos-self}`
  (`lines 547–552`):
  `Papers.arxiv_2609_11960.exactCoeff`, `Papers.arxiv_2609_11960.gramMatrix_mulVec_exactCoeff`,
  `Papers.arxiv_2609_11960.eq_exactCoeff_iff_gramMatrix_mulVec_eq`,
  `Papers.arxiv_2609_11960.existsUnique_gramMatrix_mulVec_eq`,
  `Papers.arxiv_2609_11960.sum_exactCoeff_smul_eq_generalizedSol`,
  `Papers.arxiv_2609_11960.sourceCoeff`, `Papers.arxiv_2609_11960.gramMatrix_mulVec_sourceCoeff`,
  `Papers.arxiv_2609_11960.eq_sourceCoeff_iff_gramMatrix_mulVec_eq`,
  `Papers.arxiv_2609_11960.existsUnique_sourceCoeff`.

## Formalization Notes

None. (`gramMatrix_posSemidef` relaxes positivity to `0 ≤ w i`, `gramMatrix_posDef` requires only
the subspace inclusion `Submodule.span ℝ (Set.range ψ) ≤ Submodule.span ℝ (Set.range φ)`, and
`lines 504, 510` of the source print `\R^n` in prose for `k`-tuples in `\R^k`.)
-/

@[expose] public section

noncomputable section

open scoped InnerProductSpace Matrix

namespace Papers.arxiv_2609_11960

section Matrices

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- The `n × k` design matrix `B` with entries `B i j = φ i (h j)`, representing the evaluation
of functionals `φ : Fin n → StrongDual ℝ X` on vectors `h : Fin k → X`. -/
def designMatrix {n k : ℕ} (φ : Fin n → StrongDual ℝ X) (h : Fin k → X) :
    Matrix (Fin n) (Fin k) ℝ :=
  Matrix.of fun i j ↦ φ i (h j)

/-- Definitional unfolding lemma for `Papers.arxiv_2609_11960.designMatrix`. -/
lemma designMatrix_def {n k : ℕ} (φ : Fin n → StrongDual ℝ X) (h : Fin k → X) :
    designMatrix φ h = Matrix.of fun i j ↦ φ i (h j) :=
  rfl

/-- Entrywise evaluation formula for `Papers.arxiv_2609_11960.designMatrix`. -/
@[simp, grind =]
lemma designMatrix_apply {n k : ℕ} (φ : Fin n → StrongDual ℝ X) (h : Fin k → X)
    (i : Fin n) (j : Fin k) :
    designMatrix φ h i j = φ i (h j) :=
  rfl

/-- The `k × k` weighted Gram matrix `A` with entries
`A ℓ j = ∑ i : Fin n, w i * φ i (h j) * φ i (h ℓ)`. -/
def gramMatrix {n k : ℕ} (φ : Fin n → StrongDual ℝ X) (h : Fin k → X) (w : Fin n → ℝ) :
    Matrix (Fin k) (Fin k) ℝ :=
  Matrix.of fun ℓ j ↦ ∑ i : Fin n, w i * φ i (h j) * φ i (h ℓ)

/-- Definitional unfolding lemma for `Papers.arxiv_2609_11960.gramMatrix`. -/
lemma gramMatrix_def {n k : ℕ} (φ : Fin n → StrongDual ℝ X) (h : Fin k → X) (w : Fin n → ℝ) :
    gramMatrix φ h w = Matrix.of fun ℓ j ↦ ∑ i : Fin n, w i * φ i (h j) * φ i (h ℓ) :=
  rfl

/-- Entrywise evaluation formula for `Papers.arxiv_2609_11960.gramMatrix`. -/
@[simp, grind =]
lemma gramMatrix_apply {n k : ℕ} (φ : Fin n → StrongDual ℝ X) (h : Fin k → X) (w : Fin n → ℝ)
    (ℓ j : Fin k) :
    gramMatrix φ h w ℓ j = ∑ i : Fin n, w i * φ i (h j) * φ i (h ℓ) :=
  rfl

/-- The right-hand side vector `v : Fin k → ℝ` with coordinates
`v ℓ = ∑ i : Fin n, w i * ξ i * φ i (h ℓ)`. -/
def rhsVec {n k : ℕ} (φ : Fin n → StrongDual ℝ X) (h : Fin k → X)
    (w : Fin n → ℝ) (ξ : Fin n → ℝ) : Fin k → ℝ :=
  fun ℓ ↦ ∑ i : Fin n, w i * ξ i * φ i (h ℓ)

/-- Definitional unfolding lemma for `Papers.arxiv_2609_11960.rhsVec`. -/
lemma rhsVec_def {n k : ℕ} (φ : Fin n → StrongDual ℝ X) (h : Fin k → X)
    (w : Fin n → ℝ) (ξ : Fin n → ℝ) :
    rhsVec φ h w ξ = fun ℓ ↦ ∑ i : Fin n, w i * ξ i * φ i (h ℓ) :=
  rfl

/-- Coordinatewise evaluation formula for `Papers.arxiv_2609_11960.rhsVec`. -/
@[simp, grind =]
lemma rhsVec_apply {n k : ℕ} (φ : Fin n → StrongDual ℝ X) (h : Fin k → X)
    (w : Fin n → ℝ) (ξ : Fin n → ℝ) (ℓ : Fin k) :
    rhsVec φ h w ξ ℓ = ∑ i : Fin n, w i * ξ i * φ i (h ℓ) :=
  rfl

/-- Matrix factorization
`gramMatrix φ h w = (designMatrix φ h)ᵀ * Matrix.diagonal w * designMatrix φ h`. -/
theorem gramMatrix_eq_transpose_mul_diagonal_mul {n k : ℕ} (φ : Fin n → StrongDual ℝ X)
    (h : Fin k → X) (w : Fin n → ℝ) :
    gramMatrix φ h w = (designMatrix φ h)ᵀ * Matrix.diagonal w * designMatrix φ h := by
  ext ℓ j
  simp only [gramMatrix_apply, Matrix.mul_apply, Matrix.transpose_apply, designMatrix_apply,
    Matrix.diagonal_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_eq_single i (fun x _ hx ↦ by simp [hx]) (fun hi ↦ absurd (Finset.mem_univ i) hi)]
  simp only [↓reduceIte]
  ring

/-- Matrix-vector factorization `rhsVec φ h w ξ = (designMatrix φ h)ᵀ *ᵥ (fun i ↦ w i * ξ i)`. -/
theorem rhsVec_eq_transpose_mulVec {n k : ℕ} (φ : Fin n → StrongDual ℝ X)
    (h : Fin k → X) (w : Fin n → ℝ) (ξ : Fin n → ℝ) :
    rhsVec φ h w ξ = (designMatrix φ h)ᵀ *ᵥ (fun i ↦ w i * ξ i) := by
  ext ℓ
  simp only [rhsVec_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply, designMatrix_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- Evaluating `φ i` on `∑ j, α j • h j` agrees with coordinate `i` of
`designMatrix φ h *ᵥ α`. -/
theorem phi_sum_smul_eq_designMatrix_mulVec {n k : ℕ} (φ : Fin n → StrongDual ℝ X)
    (h : Fin k → X) (α : Fin k → ℝ) (i : Fin n) :
    φ i (∑ j : Fin k, α j • h j) = (designMatrix φ h *ᵥ α) i := by
  simp only [map_sum, map_smul, smul_eq_mul, Matrix.mulVec, dotProduct, designMatrix_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- Evaluating `phiOp φ c` on `∑ j, α j • h j` agrees with `InnerEuclideanSpace.toCore c`
applied to `designMatrix φ h *ᵥ α`. -/
theorem phiOp_sum_smul_eq_toCore {n k : ℕ} (φ : Fin n → StrongDual ℝ X)
    (c : InnerProductSpace.Core ℝ (Fin n → ℝ)) (h : Fin k → X) (α : Fin k → ℝ) :
    phiOp φ c (∑ j : Fin k, α j • h j) =
      InnerEuclideanSpace.toCore c (designMatrix φ h *ᵥ α) := by
  ext i
  rw [ofCore_phiOp_apply, InnerEuclideanSpace.ofCore_toCore, phi_sum_smul_eq_designMatrix_mulVec]

/-- Weighted adjoint identity for the design matrix:
`⟪toCore (weightedInnerCore hw) (designMatrix φ h *ᵥ u), y⟫_ℝ = u ⬝ᵥ rhsVec φ h w y.ofCore`. -/
theorem weightedInner_toCore_designMatrix_mulVec {n k : ℕ} (φ : Fin n → StrongDual ℝ X)
    (h : Fin k → X) {w : Fin n → ℝ} (hw : ∀ i, 0 < w i) (u : Fin k → ℝ)
    (y : WeightedEuclideanSpace hw) :
    ⟪InnerEuclideanSpace.toCore (weightedInnerCore hw) (designMatrix φ h *ᵥ u), y⟫_ℝ =
      u ⬝ᵥ rhsVec φ h w y.ofCore := by
  rw [weightedInner_apply hw, rhsVec_eq_transpose_mulVec, Matrix.dotProduct_mulVec,
    Matrix.vecMul_transpose]
  simp only [InnerEuclideanSpace.ofCore_toCore, dotProduct]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- Applying `rhsVec φ h w` to `designMatrix φ h *ᵥ u` yields `gramMatrix φ h w *ᵥ u`. -/
theorem rhsVec_designMatrix_mulVec {n k : ℕ} (φ : Fin n → StrongDual ℝ X) (h : Fin k → X)
    (w : Fin n → ℝ) (u : Fin k → ℝ) :
    rhsVec φ h w (designMatrix φ h *ᵥ u) = gramMatrix φ h w *ᵥ u := by
  have hdiag : (fun i ↦ w i * (designMatrix φ h *ᵥ u) i) =
      Matrix.diagonal w *ᵥ (designMatrix φ h *ᵥ u) := by
    ext i
    rw [Matrix.mulVec_diagonal]
  rw [rhsVec_eq_transpose_mulVec, hdiag, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
    ← gramMatrix_eq_transpose_mul_diagonal_mul]

end Matrices

section MatrixReduction

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Evaluating `normalDualOp φ (weightedInnerCore hw) (∑ j, α j • h j)` at `h ℓ` gives
`(gramMatrix φ h w *ᵥ α) ℓ`. -/
theorem normalDualOp_sum_smul_apply {n k : ℕ} (φ : Fin n → StrongDual ℝ X)
    {w : Fin n → ℝ} (hw : ∀ i, 0 < w i) (h : Fin k → X) (α : Fin k → ℝ) (ℓ : Fin k) :
    normalDualOp φ (weightedInnerCore hw) (∑ j : Fin k, α j • h j) (h ℓ) =
      (gramMatrix φ h w *ᵥ α) ℓ := by
  rw [normalDualOp_weighted_eq]
  simp only [FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
    map_sum, map_smul, Matrix.mulVec, dotProduct, gramMatrix_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- Evaluating `phiAdjoint φ (weightedInnerCore hw) (toCore (weightedInnerCore hw) ξ)` at `h ℓ`
gives `rhsVec φ h w ξ ℓ`. -/
theorem phiAdjoint_toCore_apply {n k : ℕ} (φ : Fin n → StrongDual ℝ X)
    {w : Fin n → ℝ} (hw : ∀ i, 0 < w i) (h : Fin k → X) (ξ : Fin n → ℝ) (ℓ : Fin k) :
    phiAdjoint φ (weightedInnerCore hw)
      (InnerEuclideanSpace.toCore (weightedInnerCore hw) ξ) (h ℓ) =
      rhsVec φ h w ξ ℓ := by
  rw [phiAdjoint_weighted_eq]
  simp only [FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
    InnerEuclideanSpace.ofCore_toCore, rhsVec_apply]

/-- For a biorthogonal pair `(ψ, h)` with
`Submodule.span ℝ (Set.range ψ) = Submodule.span ℝ (Set.range φ)`, `∑ j, α j • h j` solves the
normal equation `normalDualOp φ (weightedInnerCore hw) f = phiAdjoint φ (weightedInnerCore hw) ξ`
if and only if `α` solves `gramMatrix φ h w *ᵥ α = rhsVec φ h w ξ`. -/
theorem normalDualOp_sum_smul_eq_iff_gramMatrix_mulVec {n k : ℕ}
    (φ : Fin n → StrongDual ℝ X) {w : Fin n → ℝ} (hw : ∀ i, 0 < w i)
    (ψ : Fin k → StrongDual ℝ X) (h : Fin k → X)
    (hbiorth : ∀ i j, ψ i (h j) = if i = j then 1 else 0)
    (hspan : Submodule.span ℝ (Set.range ψ) = Submodule.span ℝ (Set.range φ))
    (α : Fin k → ℝ) (ξ : Fin n → ℝ) :
    normalDualOp φ (weightedInnerCore hw) (∑ j : Fin k, α j • h j) =
        phiAdjoint φ (weightedInnerCore hw)
          (InnerEuclideanSpace.toCore (weightedInnerCore hw) ξ) ↔
      gramMatrix φ h w *ᵥ α = rhsVec φ h w ξ := by
  constructor
  · intro heq
    ext ℓ
    rw [← normalDualOp_sum_smul_apply φ hw h α ℓ, ← phiAdjoint_toCore_apply φ hw h ξ ℓ, heq]
  · intro heq
    ext f
    calc
      normalDualOp φ (weightedInnerCore hw) (∑ j : Fin k, α j • h j) f
          = ⟪phiOp φ (weightedInnerCore hw) f,
              phiOp φ (weightedInnerCore hw) (∑ j : Fin k, α j • h j)⟫_ℝ :=
            normalDualOp_apply_apply _ _ _ _
      _ = ⟪phiOp φ (weightedInnerCore hw) (projQ ψ h f),
              phiOp φ (weightedInnerCore hw) (∑ j : Fin k, α j • h j)⟫_ℝ := by
            rw [phiOp_projQ φ (weightedInnerCore hw) ψ h hbiorth hspan f]
      _ = normalDualOp φ (weightedInnerCore hw) (∑ j : Fin k, α j • h j) (projQ ψ h f) :=
            (normalDualOp_apply_apply _ _ _ _).symm
      _ = ∑ ℓ : Fin k, ψ ℓ f *
            normalDualOp φ (weightedInnerCore hw) (∑ j : Fin k, α j • h j) (h ℓ) := by
            simp only [projQ_apply, map_sum, map_smul, smul_eq_mul]
      _ = ∑ ℓ : Fin k, ψ ℓ f *
            phiAdjoint φ (weightedInnerCore hw)
              (InnerEuclideanSpace.toCore (weightedInnerCore hw) ξ) (h ℓ) := by
            refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
            rw [normalDualOp_sum_smul_apply, phiAdjoint_toCore_apply, heq]
      _ = phiAdjoint φ (weightedInnerCore hw)
            (InnerEuclideanSpace.toCore (weightedInnerCore hw) ξ) (projQ ψ h f) := by
            simp only [projQ_apply, map_sum, map_smul, smul_eq_mul]
      _ = ⟪phiOp φ (weightedInnerCore hw) (projQ ψ h f),
              InnerEuclideanSpace.toCore (weightedInnerCore hw) ξ⟫_ℝ :=
            phiAdjoint_apply_apply _ _ _ _
      _ = ⟪phiOp φ (weightedInnerCore hw) f,
              InnerEuclideanSpace.toCore (weightedInnerCore hw) ξ⟫_ℝ := by
            rw [phiOp_projQ φ (weightedInnerCore hw) ψ h hbiorth hspan f]
      _ = phiAdjoint φ (weightedInnerCore hw)
            (InnerEuclideanSpace.toCore (weightedInnerCore hw) ξ) f :=
            (phiAdjoint_apply_apply _ _ _ _).symm

/-- `∑ j, α j • h j` equals the unique generalized solution `generalizedSol` for `ξ` if and
only if `gramMatrix φ h w *ᵥ α = rhsVec φ h w ξ`. -/
theorem sum_smul_eq_generalizedSol_iff_gramMatrix_mulVec {n k : ℕ}
    (φ : Fin n → StrongDual ℝ X) {w : Fin n → ℝ} (hw : ∀ i, 0 < w i)
    (ψ : Fin k → StrongDual ℝ X) (h : Fin k → X)
    (hbiorth : ∀ i j, ψ i (h j) = if i = j then 1 else 0)
    (hspan : Submodule.span ℝ (Set.range ψ) = Submodule.span ℝ (Set.range φ))
    (α : Fin k → ℝ) (ξ : Fin n → ℝ) :
    ∑ j : Fin k, α j • h j =
        generalizedSol φ (weightedInnerCore hw) ψ h hbiorth hspan
          (InnerEuclideanSpace.toCore (weightedInnerCore hw) ξ) ↔
      gramMatrix φ h w *ᵥ α = rhsVec φ h w ξ := by
  rw [← normalDualOp_sum_smul_eq_iff_gramMatrix_mulVec φ hw ψ h hbiorth hspan α ξ]
  constructor
  · intro heq
    rw [heq]
    exact generalizedSol_normal_eq φ (weightedInnerCore hw) ψ h hbiorth hspan _
  · intro hnorm
    have hmem : ∑ j : Fin k, α j • h j ∈ Submodule.span ℝ (Set.range h) :=
      Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ (α j) (Submodule.subset_span ⟨j, rfl⟩)
    exact eq_generalizedSol_of_mem_span_of_normal_eq φ (weightedInnerCore hw) ψ h hbiorth hspan
      hmem hnorm

end MatrixReduction

section GramProperties

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Symmetry of the weighted Gram matrix: `(gramMatrix φ h w)ᵀ = gramMatrix φ h w`. -/
theorem gramMatrix_transpose {n k : ℕ} (φ : Fin n → StrongDual ℝ X) (h : Fin k → X)
    (w : Fin n → ℝ) :
    (gramMatrix φ h w)ᵀ = gramMatrix φ h w := by
  ext ℓ j
  simp only [Matrix.transpose_apply, gramMatrix_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- Hermiticity of the real weighted Gram matrix `gramMatrix φ h w`. -/
theorem gramMatrix_isHermitian {n k : ℕ} (φ : Fin n → StrongDual ℝ X) (h : Fin k → X)
    (w : Fin n → ℝ) :
    (gramMatrix φ h w).IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr (gramMatrix_transpose φ h w)

/-- Quadratic form identity
`u ⬝ᵥ (gramMatrix φ h w *ᵥ u) = ∑ i, w i * (∑ j, φ i (h j) * u j) ^ 2`. -/
theorem dotProduct_gramMatrix_mulVec {n k : ℕ} (φ : Fin n → StrongDual ℝ X) (h : Fin k → X)
    (w : Fin n → ℝ) (u : Fin k → ℝ) :
    u ⬝ᵥ (gramMatrix φ h w *ᵥ u) = ∑ i : Fin n, w i * (∑ j : Fin k, φ i (h j) * u j) ^ 2 := by
  rw [gramMatrix_eq_transpose_mul_diagonal_mul, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, dotProduct]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.mulVec_diagonal]
  simp only [Matrix.mulVec, dotProduct, designMatrix_apply]
  ring

/-- For nonnegative weights `w : Fin n → ℝ`, `gramMatrix φ h w` is positive semidefinite. -/
theorem gramMatrix_posSemidef {n k : ℕ} (φ : Fin n → StrongDual ℝ X) (h : Fin k → X)
    {w : Fin n → ℝ} (hw : ∀ i, 0 ≤ w i) :
    (gramMatrix φ h w).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (gramMatrix_isHermitian φ h w) fun u ↦ ?_
  rw [star_trivial, dotProduct_gramMatrix_mulVec]
  exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (hw i) (sq_nonneg _)

/-- Under biorthogonality of `(ψ, h)` and
`Submodule.span ℝ (Set.range ψ) ≤ Submodule.span ℝ (Set.range φ)`, the linear map
`(designMatrix φ h).mulVec` is injective. -/
theorem designMatrix_mulVec_injective {n k : ℕ} (φ : Fin n → StrongDual ℝ X)
    {ψ : Fin k → StrongDual ℝ X} (h : Fin k → X)
    (hbiorth : ∀ i j, ψ i (h j) = if i = j then 1 else 0)
    (hsub : Submodule.span ℝ (Set.range ψ) ≤ Submodule.span ℝ (Set.range φ)) :
    Function.Injective (designMatrix φ h).mulVec := by
  intro u₁ u₂ hu
  have hzero : (designMatrix φ h).mulVec (u₁ - u₂) = 0 := by
    rw [Matrix.mulVec_sub, hu, sub_self]
  let v : X := ∑ j : Fin k, (u₁ j - u₂ j) • h j
  have hφv : ∀ i : Fin n, φ i v = 0 := fun i ↦ by
    change φ i (∑ j : Fin k, (u₁ - u₂) j • h j) = 0
    rw [phi_sum_smul_eq_designMatrix_mulVec, hzero, Pi.zero_apply]
  have hψv : ∀ ℓ : Fin k, ψ ℓ v = 0 := fun ℓ ↦ by
    have hmem : ψ ℓ ∈ Submodule.span ℝ (Set.range φ) := hsub (Submodule.subset_span ⟨ℓ, rfl⟩)
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hmem
    have heval := DFunLike.congr_fun hc v
    simp only [FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply,
      smul_eq_mul] at heval
    rw [← heval]
    simp only [hφv, mul_zero, Finset.sum_const_zero]
  ext ℓ
  have hcoord : ψ ℓ v = u₁ ℓ - u₂ ℓ := by
    simp only [v, map_sum, map_smul, smul_eq_mul, hbiorth, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  exact sub_eq_zero.mp (hcoord.symm.trans (hψv ℓ))

/-- For strictly positive weights `w : Fin n → ℝ`, biorthogonal `(ψ, h)`, and
`Submodule.span ℝ (Set.range ψ) ≤ Submodule.span ℝ (Set.range φ)`, `gramMatrix φ h w` is
positive definite. -/
theorem gramMatrix_posDef {n k : ℕ} (φ : Fin n → StrongDual ℝ X)
    {ψ : Fin k → StrongDual ℝ X} (h : Fin k → X) {w : Fin n → ℝ} (hw : ∀ i, 0 < w i)
    (hbiorth : ∀ i j, ψ i (h j) = if i = j then 1 else 0)
    (hsub : Submodule.span ℝ (Set.range ψ) ≤ Submodule.span ℝ (Set.range φ)) :
    (gramMatrix φ h w).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (gramMatrix_isHermitian φ h w) fun u hu ↦ ?_
  rw [star_trivial, dotProduct_gramMatrix_mulVec]
  refine lt_of_le_of_ne ?_ ?_
  · exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (hw i).le (sq_nonneg _)
  · intro hsum
    have hnonneg : ∀ i ∈ (Finset.univ : Finset (Fin n)),
        0 ≤ w i * (∑ j : Fin k, φ i (h j) * u j) ^ 2 := fun i _ ↦
      mul_nonneg (hw i).le (sq_nonneg _)
    have heach := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hsum.symm
    have hB : designMatrix φ h *ᵥ u = designMatrix φ h *ᵥ 0 := by
      ext i
      have hi := heach i (Finset.mem_univ i)
      have hsq : (∑ j : Fin k, φ i (h j) * u j) ^ 2 = 0 :=
        (mul_eq_zero.mp hi).resolve_left (hw i).ne'
      rw [Matrix.mulVec_zero, Pi.zero_apply, Matrix.mulVec, dotProduct]
      simpa only [designMatrix_apply] using sq_eq_zero_iff.mp hsq
    exact hu (designMatrix_mulVec_injective φ h hbiorth hsub hB)

/-- Injectivity of `(gramMatrix φ h w).mulVec` under positive weights, biorthogonality, and
`Submodule.span ℝ (Set.range ψ) ≤ Submodule.span ℝ (Set.range φ)`. -/
theorem gramMatrix_mulVec_injective {n k : ℕ} (φ : Fin n → StrongDual ℝ X)
    {ψ : Fin k → StrongDual ℝ X} (h : Fin k → X) {w : Fin n → ℝ} (hw : ∀ i, 0 < w i)
    (hbiorth : ∀ i j, ψ i (h j) = if i = j then 1 else 0)
    (hsub : Submodule.span ℝ (Set.range ψ) ≤ Submodule.span ℝ (Set.range φ)) :
    Function.Injective (gramMatrix φ h w).mulVec :=
  (gramMatrix_posDef φ h hw hbiorth hsub).mulVec_injective

/-- Trivial kernel `LinearMap.ker (gramMatrix φ h w).mulVecLin = ⊥` under positive weights,
biorthogonality, and `Submodule.span ℝ (Set.range ψ) ≤ Submodule.span ℝ (Set.range φ)`. -/
theorem ker_gramMatrix_eq_bot {n k : ℕ} (φ : Fin n → StrongDual ℝ X)
    {ψ : Fin k → StrongDual ℝ X} (h : Fin k → X) {w : Fin n → ℝ} (hw : ∀ i, 0 < w i)
    (hbiorth : ∀ i j, ψ i (h j) = if i = j then 1 else 0)
    (hsub : Submodule.span ℝ (Set.range ψ) ≤ Submodule.span ℝ (Set.range φ)) :
    LinearMap.ker (gramMatrix φ h w).mulVecLin = ⊥ :=
  LinearMap.ker_eq_bot.mpr (gramMatrix_mulVec_injective φ h hw hbiorth hsub)

/-- Invertibility (`IsUnit`) of `gramMatrix φ h w` under positive weights, biorthogonality, and
`Submodule.span ℝ (Set.range ψ) ≤ Submodule.span ℝ (Set.range φ)`. -/
theorem isUnit_gramMatrix {n k : ℕ} (φ : Fin n → StrongDual ℝ X)
    {ψ : Fin k → StrongDual ℝ X} (h : Fin k → X) {w : Fin n → ℝ} (hw : ∀ i, 0 < w i)
    (hbiorth : ∀ i j, ψ i (h j) = if i = j then 1 else 0)
    (hsub : Submodule.span ℝ (Set.range ψ) ≤ Submodule.span ℝ (Set.range φ)) :
    IsUnit (gramMatrix φ h w) :=
  (gramMatrix_posDef φ h hw hbiorth hsub).isUnit

end GramProperties

section ExactAndSourceCoefficients

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

private lemma gramMatrix_mulVec_inv_mulVec {n k : ℕ} (φ : Fin n → StrongDual ℝ X)
    {ψ : Fin k → StrongDual ℝ X} (h : Fin k → X) {w : Fin n → ℝ} (hw : ∀ i, 0 < w i)
    (hbiorth : ∀ i j, ψ i (h j) = if i = j then 1 else 0)
    (hsub : Submodule.span ℝ (Set.range ψ) ≤ Submodule.span ℝ (Set.range φ))
    (b : Fin k → ℝ) :
    gramMatrix φ h w *ᵥ ((gramMatrix φ h w)⁻¹ *ᵥ b) = b := by
  have hdet : IsUnit (gramMatrix φ h w).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_gramMatrix φ h hw hbiorth hsub)
  rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]

private lemma eq_inv_mulVec_iff_gramMatrix_mulVec_eq {n k : ℕ} (φ : Fin n → StrongDual ℝ X)
    {ψ : Fin k → StrongDual ℝ X} (h : Fin k → X) {w : Fin n → ℝ} (hw : ∀ i, 0 < w i)
    (hbiorth : ∀ i j, ψ i (h j) = if i = j then 1 else 0)
    (hsub : Submodule.span ℝ (Set.range ψ) ≤ Submodule.span ℝ (Set.range φ))
    (u b : Fin k → ℝ) :
    u = (gramMatrix φ h w)⁻¹ *ᵥ b ↔ gramMatrix φ h w *ᵥ u = b := by
  constructor
  · rintro rfl
    exact gramMatrix_mulVec_inv_mulVec φ h hw hbiorth hsub b
  · intro heq
    have hdet : IsUnit (gramMatrix φ h w).det :=
      (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_gramMatrix φ h hw hbiorth hsub)
    rw [← heq, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]

/-- Exact coefficient vector `u† = (gramMatrix φ h w)⁻¹ *ᵥ rhsVec φ h w ξ` solving the reduced
matrix equation `gramMatrix φ h w *ᵥ u = rhsVec φ h w ξ` when `gramMatrix φ h w` is invertible. -/
def exactCoeff {n k : ℕ} (φ : Fin n → StrongDual ℝ X) (h : Fin k → X)
    (w : Fin n → ℝ) (ξ : Fin n → ℝ) : Fin k → ℝ :=
  (gramMatrix φ h w)⁻¹ *ᵥ rhsVec φ h w ξ

/-- Definitional unfolding lemma for `Papers.arxiv_2609_11960.exactCoeff`. -/
lemma exactCoeff_def {n k : ℕ} (φ : Fin n → StrongDual ℝ X) (h : Fin k → X)
    (w : Fin n → ℝ) (ξ : Fin n → ℝ) :
    exactCoeff φ h w ξ = (gramMatrix φ h w)⁻¹ *ᵥ rhsVec φ h w ξ :=
  rfl

/-- `exactCoeff φ h w ξ` satisfies `gramMatrix φ h w *ᵥ exactCoeff φ h w ξ = rhsVec φ h w ξ`. -/
theorem gramMatrix_mulVec_exactCoeff {n k : ℕ} (φ : Fin n → StrongDual ℝ X)
    {ψ : Fin k → StrongDual ℝ X} (h : Fin k → X) {w : Fin n → ℝ} (hw : ∀ i, 0 < w i)
    (hbiorth : ∀ i j, ψ i (h j) = if i = j then 1 else 0)
    (hsub : Submodule.span ℝ (Set.range ψ) ≤ Submodule.span ℝ (Set.range φ))
    (ξ : Fin n → ℝ) :
    gramMatrix φ h w *ᵥ exactCoeff φ h w ξ = rhsVec φ h w ξ :=
  gramMatrix_mulVec_inv_mulVec φ h hw hbiorth hsub (rhsVec φ h w ξ)

/-- Characterization `u = exactCoeff φ h w ξ ↔ gramMatrix φ h w *ᵥ u = rhsVec φ h w ξ`. -/
theorem eq_exactCoeff_iff_gramMatrix_mulVec_eq {n k : ℕ} (φ : Fin n → StrongDual ℝ X)
    {ψ : Fin k → StrongDual ℝ X} (h : Fin k → X) {w : Fin n → ℝ} (hw : ∀ i, 0 < w i)
    (hbiorth : ∀ i j, ψ i (h j) = if i = j then 1 else 0)
    (hsub : Submodule.span ℝ (Set.range ψ) ≤ Submodule.span ℝ (Set.range φ))
    (u : Fin k → ℝ) (ξ : Fin n → ℝ) :
    u = exactCoeff φ h w ξ ↔ gramMatrix φ h w *ᵥ u = rhsVec φ h w ξ :=
  eq_inv_mulVec_iff_gramMatrix_mulVec_eq φ h hw hbiorth hsub u (rhsVec φ h w ξ)

/-- Existence and uniqueness of a solution `u : Fin k → ℝ` to
`gramMatrix φ h w *ᵥ u = rhsVec φ h w ξ`. -/
theorem existsUnique_gramMatrix_mulVec_eq {n k : ℕ} (φ : Fin n → StrongDual ℝ X)
    {ψ : Fin k → StrongDual ℝ X} (h : Fin k → X) {w : Fin n → ℝ} (hw : ∀ i, 0 < w i)
    (hbiorth : ∀ i j, ψ i (h j) = if i = j then 1 else 0)
    (hsub : Submodule.span ℝ (Set.range ψ) ≤ Submodule.span ℝ (Set.range φ))
    (ξ : Fin n → ℝ) :
    ∃! u : Fin k → ℝ, gramMatrix φ h w *ᵥ u = rhsVec φ h w ξ :=
  ⟨exactCoeff φ h w ξ, gramMatrix_mulVec_exactCoeff φ h hw hbiorth hsub ξ, fun u hu ↦
    (eq_exactCoeff_iff_gramMatrix_mulVec_eq φ h hw hbiorth hsub u ξ).mpr hu⟩

/-- Linear combination of `h` with coefficients `exactCoeff φ h w ξ` recovers `generalizedSol`. -/
theorem sum_exactCoeff_smul_eq_generalizedSol {n k : ℕ} (φ : Fin n → StrongDual ℝ X)
    {w : Fin n → ℝ} (hw : ∀ i, 0 < w i) (ψ : Fin k → StrongDual ℝ X) (h : Fin k → X)
    (hbiorth : ∀ i j, ψ i (h j) = if i = j then 1 else 0)
    (hspan : Submodule.span ℝ (Set.range ψ) = Submodule.span ℝ (Set.range φ))
    (ξ : Fin n → ℝ) :
    ∑ j : Fin k, exactCoeff φ h w ξ j • h j =
      generalizedSol φ (weightedInnerCore hw) ψ h hbiorth hspan
        (InnerEuclideanSpace.toCore (weightedInnerCore hw) ξ) :=
  (sum_smul_eq_generalizedSol_iff_gramMatrix_mulVec φ hw ψ h hbiorth hspan
    (exactCoeff φ h w ξ) ξ).mpr (gramMatrix_mulVec_exactCoeff φ h hw hbiorth hspan.le ξ)

/-- Source-condition vector `w_vec = (gramMatrix φ h w)⁻¹ *ᵥ exactCoeff φ h w ξ` satisfying
`gramMatrix φ h w *ᵥ w_vec = exactCoeff φ h w ξ` when `gramMatrix φ h w` is invertible. -/
def sourceCoeff {n k : ℕ} (φ : Fin n → StrongDual ℝ X) (h : Fin k → X)
    (w : Fin n → ℝ) (ξ : Fin n → ℝ) : Fin k → ℝ :=
  (gramMatrix φ h w)⁻¹ *ᵥ exactCoeff φ h w ξ

/-- Definitional unfolding lemma for `Papers.arxiv_2609_11960.sourceCoeff`. -/
lemma sourceCoeff_def {n k : ℕ} (φ : Fin n → StrongDual ℝ X) (h : Fin k → X)
    (w : Fin n → ℝ) (ξ : Fin n → ℝ) :
    sourceCoeff φ h w ξ = (gramMatrix φ h w)⁻¹ *ᵥ exactCoeff φ h w ξ :=
  rfl

/-- `sourceCoeff φ h w ξ` satisfies
`gramMatrix φ h w *ᵥ sourceCoeff φ h w ξ = exactCoeff φ h w ξ`. -/
theorem gramMatrix_mulVec_sourceCoeff {n k : ℕ} (φ : Fin n → StrongDual ℝ X)
    {ψ : Fin k → StrongDual ℝ X} (h : Fin k → X) {w : Fin n → ℝ} (hw : ∀ i, 0 < w i)
    (hbiorth : ∀ i j, ψ i (h j) = if i = j then 1 else 0)
    (hsub : Submodule.span ℝ (Set.range ψ) ≤ Submodule.span ℝ (Set.range φ))
    (ξ : Fin n → ℝ) :
    gramMatrix φ h w *ᵥ sourceCoeff φ h w ξ = exactCoeff φ h w ξ :=
  gramMatrix_mulVec_inv_mulVec φ h hw hbiorth hsub (exactCoeff φ h w ξ)

/-- Characterization `w_vec = sourceCoeff φ h w ξ ↔ gramMatrix φ h w *ᵥ w_vec = exactCoeff φ h w ξ`.
-/
theorem eq_sourceCoeff_iff_gramMatrix_mulVec_eq {n k : ℕ} (φ : Fin n → StrongDual ℝ X)
    {ψ : Fin k → StrongDual ℝ X} (h : Fin k → X) {w : Fin n → ℝ} (hw : ∀ i, 0 < w i)
    (hbiorth : ∀ i j, ψ i (h j) = if i = j then 1 else 0)
    (hsub : Submodule.span ℝ (Set.range ψ) ≤ Submodule.span ℝ (Set.range φ))
    (w_vec : Fin k → ℝ) (ξ : Fin n → ℝ) :
    w_vec = sourceCoeff φ h w ξ ↔ gramMatrix φ h w *ᵥ w_vec = exactCoeff φ h w ξ :=
  eq_inv_mulVec_iff_gramMatrix_mulVec_eq φ h hw hbiorth hsub w_vec (exactCoeff φ h w ξ)

/-- Existence and uniqueness of a source vector `w_vec : Fin k → ℝ` such that
`gramMatrix φ h w *ᵥ w_vec = exactCoeff φ h w ξ`. -/
theorem existsUnique_sourceCoeff {n k : ℕ} (φ : Fin n → StrongDual ℝ X)
    {ψ : Fin k → StrongDual ℝ X} (h : Fin k → X) {w : Fin n → ℝ} (hw : ∀ i, 0 < w i)
    (hbiorth : ∀ i j, ψ i (h j) = if i = j then 1 else 0)
    (hsub : Submodule.span ℝ (Set.range ψ) ≤ Submodule.span ℝ (Set.range φ))
    (ξ : Fin n → ℝ) :
    ∃! w_vec : Fin k → ℝ, gramMatrix φ h w *ᵥ w_vec = exactCoeff φ h w ξ :=
  ⟨sourceCoeff φ h w ξ, gramMatrix_mulVec_sourceCoeff φ h hw hbiorth hsub ξ, fun w_vec hwv ↦
    (eq_sourceCoeff_iff_gramMatrix_mulVec_eq φ h hw hbiorth hsub w_vec ξ).mpr hwv⟩

end ExactAndSourceCoefficients

section Witness

/-- Non-degenerate witness on `EuclideanSpace ℝ (Fin 2)` (`n = 2`, `k = 1`) with distinct
positive weights `w = ![2, 3]` and non-surjective evaluation `φ 0 = φ 1`, exhibiting joint
consistency of the hypotheses and explicit values of `gramMatrix`, `rhsVec`, `exactCoeff`,
`sourceCoeff`, and `generalizedSol`. -/
theorem exists_matrixReduction_witness_finTwo :
    ∃ (φ : Fin 2 → StrongDual ℝ (EuclideanSpace ℝ (Fin 2)))
      (ψ : Fin 1 → StrongDual ℝ (EuclideanSpace ℝ (Fin 2)))
      (h : Fin 1 → EuclideanSpace ℝ (Fin 2))
      (w : Fin 2 → ℝ) (hw : ∀ i, 0 < w i)
      (hbiorth : ∀ i j, ψ i (h j) = if i = j then 1 else 0)
      (hspan : Submodule.span ℝ (Set.range ψ) = Submodule.span ℝ (Set.range φ))
      (ξ : Fin 2 → ℝ),
      (gramMatrix φ h w).PosDef ∧
      gramMatrix φ h w 0 0 = 5 ∧
      rhsVec φ h w ξ 0 = 14 ∧
      exactCoeff φ h w ξ 0 = 14 / 5 ∧
      sourceCoeff φ h w ξ 0 = 14 / 25 ∧
      generalizedSol φ (weightedInnerCore hw) ψ h hbiorth hspan
          (InnerEuclideanSpace.toCore (weightedInnerCore hw) ξ) =
        (14 / 5 : ℝ) • h 0 := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
  let f₀ : StrongDual ℝ (EuclideanSpace ℝ (Fin 2)) := InnerProductSpace.toDual ℝ _ e₀
  let φ : Fin 2 → StrongDual ℝ (EuclideanSpace ℝ (Fin 2)) := fun _ ↦ f₀
  let ψ : Fin 1 → StrongDual ℝ (EuclideanSpace ℝ (Fin 2)) := fun _ ↦ f₀
  let h : Fin 1 → EuclideanSpace ℝ (Fin 2) := fun _ ↦ e₀
  let w : Fin 2 → ℝ := fun i ↦ if i = 0 then 2 else 3
  let ξ : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 else 4
  have he₀_apply : ∀ x : EuclideanSpace ℝ (Fin 2), f₀ x = x 0 := fun x ↦ by
    simp [f₀, e₀, InnerProductSpace.toDual_apply_apply, EuclideanSpace.inner_single_left]
  have hw : ∀ i, 0 < w i := fun i ↦ by
    fin_cases i <;> norm_num [w]
  have hbiorth : ∀ i j : Fin 1, ψ i (h j) = if i = j then 1 else 0 := fun i j ↦ by
    have hij : i = j := Subsingleton.elim i j
    subst hij
    simp [ψ, h, he₀_apply, e₀]
  have hspan : Submodule.span ℝ (Set.range ψ) = Submodule.span ℝ (Set.range φ) := by
    have hr : Set.range ψ = Set.range φ := by
      ext g
      simp [ψ, φ]
    rw [hr]
  have hgram : gramMatrix φ h w 0 0 = 5 := by
    simp only [gramMatrix_apply, φ, h, he₀_apply, e₀, Fin.sum_univ_two, w]
    norm_num
  have hrhs : rhsVec φ h w ξ 0 = 14 := by
    simp only [rhsVec_apply, φ, h, he₀_apply, e₀, Fin.sum_univ_two, w, ξ]
    norm_num
  have hexact : exactCoeff φ h w ξ = fun _ ↦ (14 / 5 : ℝ) := by
    symm
    refine (eq_exactCoeff_iff_gramMatrix_mulVec_eq φ h hw hbiorth hspan.le _ ξ).mpr ?_
    ext ℓ
    have hℓ : ℓ = 0 := Subsingleton.elim ℓ 0
    subst hℓ
    simp only [Matrix.mulVec, dotProduct, Finset.univ_unique, Fin.default_eq_zero,
      Finset.sum_singleton, hgram, hrhs]
    norm_num
  have hsource : sourceCoeff φ h w ξ = fun _ ↦ (14 / 25 : ℝ) := by
    symm
    refine (eq_sourceCoeff_iff_gramMatrix_mulVec_eq φ h hw hbiorth hspan.le _ ξ).mpr ?_
    ext ℓ
    have hℓ : ℓ = 0 := Subsingleton.elim ℓ 0
    subst hℓ
    simp only [Matrix.mulVec, dotProduct, Finset.univ_unique, Fin.default_eq_zero,
      Finset.sum_singleton, hgram, hexact]
    norm_num
  have hsol :
      generalizedSol φ (weightedInnerCore hw) ψ h hbiorth hspan
          (InnerEuclideanSpace.toCore (weightedInnerCore hw) ξ) =
        (14 / 5 : ℝ) • h 0 := by
    have hsum := sum_exactCoeff_smul_eq_generalizedSol φ hw ψ h hbiorth hspan ξ
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, hexact] at hsum
    exact hsum.symm
  exact ⟨φ, ψ, h, w, hw, hbiorth, hspan, ξ,
    gramMatrix_posDef φ h hw hbiorth hspan.le, hgram, hrhs,
    congrFun hexact 0, congrFun hsource 0, hsol⟩

end Witness

end Papers.arxiv_2609_11960
