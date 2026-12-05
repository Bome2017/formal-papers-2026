module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Ba Khiet Le, Zakaria Mazgouri,
and Michel Théra, "Monotonicity of Pairs of Operators and Generalized Inertial
Proximal Method", arXiv:2601.12738 (v1), https://arxiv.org/abs/2601.12738.
Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See
Papers/arxiv_2601_12738/README.md. -/

public import PaperLib.Optimization.MonotoneOperator.LinearRelation
public import Papers.arxiv_2601_12738.WarpedResolvent

import Mathlib.Analysis.Matrix.Spectrum

/-!
# Global Monotonicity Constructions for Pairs of Linear Operators and Matrices

This module formalizes Section 3.1 ("Global Monotonicity") of `arXiv:2601.12738v1`, studying
constructions of associated linear operators and matrices $B$ so that $(A, B)$ forms a monotone
pair (`IsMonotonePair`) and $B$ (or $\gamma A + B$) is invertible:

1. **Matrix pair monotonicity via transpose products**:
   `(ofFun A.toEuclideanLin, ofFun B.toEuclideanLin)` is a monotone pair if and only if $A^\top B$
   (equivalently, $B^\top A$) is a monotone matrix (`MonotoneOperator.IsMonotoneMatrix`).
2. **Additive perturbation constructions**: if $A_1^\top A$ is a monotone matrix (or in a real
   Hilbert space, $\langle A_1^* A x, x \rangle \ge 0$ for all $x$), then $(A, A + A_1)$ is a
   monotone pair.
3. **Concrete $3 \times 3$ matrix analysis and rank-$1$ kernel repair**: the singular non-monotone
   matrix $A = \begin{bmatrix} 1 & 2 & 3 \\ 4 & 5 & 6 \\ 7 & 8 & 9 \end{bmatrix}$, its additive
   perturbation $B_1 = E_{11}$ and $B_2 = A + B_1$ (for which $\det B_2 = -3$ and
   $\det(\gamma A + B_1) = -3 \gamma^2$, while $B_1^\top A$ fails monotonicity at
   $x = (100, -201, 100)^\top$), together with the rank-$1$ kernel perturbation
   $A_1 = u u^\top$ for $u = (1, -2, 1)^\top \in \ker A \cap \ker A^\top$ satisfying
   $A_1^\top A = 0$, pair monotonicity of $(A, A_1)$ and $(A, A + A_1)$,
   $\det(A + A_1) = -108$, and $\det(\gamma A + A_1) = -108 \gamma^2$.
4. **Diagonal zero-replacement, flexible diagonal companions, and spectral / equivalence
   decompositions**: replacing zero diagonal entries of $D = \mathrm{diag}(d)$ by $1$ via
   `replaceZeroDiag` produces an invertible diagonal matrix $D'$, yielding invertible monotone-pair
   companions $B = O D' O^\top$ for symmetric singular matrices $A = O D O^\top$ and
   $B = (C^{-1})^\top D' E$ for general factorizations $A = C D E$ with invertible $C, E$, while any
   diagonal profile $d'$ satisfying $d_i d'_i \ge 0$ (including singular choices such as $d' = d$)
   likewise produces a monotone pair.

## Main declarations

All declarations in this module live in namespace `Papers.arxiv_2601_12738`:

- Matrix pair monotonicity characterizations:
  `isMonotonePair_toEuclideanLin_iff_isMonotoneMatrix_transpose_mul`,
  `isMonotonePair_toEuclideanLin_iff_isMonotoneMatrix_transpose_mul_left`.
- Additive perturbation constructions:
  `isMonotonePair_add_of_isMonotoneMatrix_transpose_mul`,
  `isMonotonePair_of_eq_add_of_isMonotoneMatrix_transpose_mul`,
  `isMonotonePair_add_of_inner_adjoint_nonneg`.
- Concrete $3 \times 3$ example and rank-$1$ kernel repair:
  `remark32A`, `remark32B1`, `remark32B2`, `remark32B2_eq_add`,
  `det_remark32A`, `not_isUnit_remark32A`, `not_isMonotoneMatrix_remark32A`,
  `det_remark32B2`, `isUnit_remark32B2`,
  `not_isMonotoneMatrix_transpose_remark32B1_mul`,
  `not_isMonotonePair_remark32_B1`, `not_isMonotonePair_remark32_B2`,
  `det_smul_remark32A_add_remark32B1`,
  `remark32RepairA1`, `remark32RepairB2`, `remark32RepairB2_def`,
  `transpose_remark32RepairA1_mul_eq_zero`,
  `isMonotoneMatrix_transpose_remark32RepairA1_mul`,
  `isMonotonePair_remark32_repairA1`, `isMonotonePair_remark32_repairB2`,
  `det_remark32RepairB2`, `isUnit_remark32RepairB2`,
  `det_smul_remark32A_add_remark32RepairA1`.
- Diagonal zero-replacement, flexible diagonal companions, orthogonal spectral decomposition, and
  $C D E$ factorization:
  `replaceZeroDiag`, `replaceZeroDiag_def`, `replaceZeroDiag_apply`,
  `replaceZeroDiag_ne_zero`, `mul_replaceZeroDiag_eq_sq`, `isUnit_diagonal_replaceZeroDiag`,
  `exists_orthogonal_diagonal_of_isSymm_not_isUnit`,
  `isUnit_and_isMonotonePair_orthogonal_replaceZeroDiag`,
  `exists_isUnit_and_isMonotonePair_of_isSymm`,
  `isMonotonePair_orthogonal_diagonal_of_mul_nonneg`,
  `not_isUnit_and_isMonotonePair_orthogonal_self_of_exists_zero`,
  `isMonotonePair_inv_transpose_diagonal_of_mul_nonneg`,
  `isUnit_and_isMonotonePair_inv_transpose_replaceZeroDiag`.

## Source correspondence

Anchored to `LMT_2026.tex` (`arXiv:2601.12738v1`, Section 3.1,
lines 518–618):
- Introductory transpose-product equivalence (line 537):
  `isMonotonePair_toEuclideanLin_iff_isMonotoneMatrix_transpose_mul`,
  `isMonotonePair_toEuclideanLin_iff_isMonotoneMatrix_transpose_mul_left`.
- Additive perturbation construction (`\label{thm:3.6}`, lines 542–558):
  `isMonotonePair_add_of_isMonotoneMatrix_transpose_mul`,
  `isMonotonePair_of_eq_add_of_isMonotoneMatrix_transpose_mul`,
  `isMonotonePair_add_of_inner_adjoint_nonneg` (dropping the unused non-invertibility hypothesis on
  $A$, which strictly generalizes the statement).
- Concrete $3 \times 3$ matrix example (lines 559–565): `remark32A`, `remark32B1`, `remark32B2`,
  `det_remark32A`, `not_isUnit_remark32A`, `not_isMonotoneMatrix_remark32A`, `det_remark32B2`,
  `isUnit_remark32B2`, disproofs `not_isMonotoneMatrix_transpose_remark32B1_mul`,
  `not_isMonotonePair_remark32_B1`, `not_isMonotonePair_remark32_B2`, and rank-$1$ kernel repair
  `remark32RepairA1`, `remark32RepairB2`, `transpose_remark32RepairA1_mul_eq_zero`,
  `isMonotonePair_remark32_repairA1`, `isMonotonePair_remark32_repairB2`,
  `det_remark32RepairB2`, `isUnit_remark32RepairB2`, `det_smul_remark32A_add_remark32B1`,
  `det_smul_remark32A_add_remark32RepairA1`.
- Symmetric orthogonal diagonalization construction (`\label{prop:3.1}`, lines 569–590):
  `replaceZeroDiag`, `exists_orthogonal_diagonal_of_isSymm_not_isUnit`,
  `isUnit_and_isMonotonePair_orthogonal_replaceZeroDiag`,
  `exists_isUnit_and_isMonotonePair_of_isSymm`.
- Flexible and non-invertible diagonal companion remark (`\label{rem:3.2}`, lines 591–594):
  `isMonotonePair_orthogonal_diagonal_of_mul_nonneg`,
  `not_isUnit_and_isMonotonePair_orthogonal_self_of_exists_zero`,
  `isMonotonePair_inv_transpose_diagonal_of_mul_nonneg`.
- Invertible equivalence factorization construction (`\label{thm:3.3}`, lines 596–617):
  `isUnit_and_isMonotonePair_inv_transpose_replaceZeroDiag`.

## Formalization Notes

In the $3 \times 3$ example on lines 559–565, for
$A = \begin{bmatrix} 1 & 2 & 3 \\ 4 & 5 & 6 \\ 7 & 8 & 9 \end{bmatrix}$,
$B_1 = E_{11}$, and $B_2 = A + B_1$, the matrix $B_2$ is indeed invertible ($\det B_2 = -3$, and
more generally $\det(\gamma A + B_1) = -3 \gamma^2$), so the warped resolvents are well-defined for
$\gamma \neq 0$. However, the pairs $(A, B_1)$ and $(A, B_2)$ are not globally monotone on
$\mathbb{R}^3$: at $x = (100, -201, 100)^\top$ one has $A x = (-2, -5, -8)^\top$,
$B_1 x = (100, 0, 0)^\top$, and $B_2 x = (98, -5, -8)^\top$, giving
$\langle A x, B_1 x \rangle = -200 < 0$ and $\langle A x, B_2 x \rangle = -107 < 0$ (formalized in
`not_isMonotonePair_remark32_B1` and `not_isMonotonePair_remark32_B2`). Choosing instead the
rank-$1$ perturbation $A_1 = u u^\top$ with $u = (1, -2, 1)^\top \in \ker A \cap \ker A^\top$
satisfies $A_1^\top A = 0$ identically, so both $(A, A_1)$ and $(A, A + A_1)$ are globally monotone
pairs while $A + A_1$ is invertible with $\det(A + A_1) = -108$ (formalized in
`isMonotonePair_remark32_repairA1`, `isMonotonePair_remark32_repairB2`, and
`isUnit_remark32RepairB2`).
-/

@[expose] public section

namespace Papers.arxiv_2601_12738

open MonotoneOperator
open scoped InnerProductSpace Matrix

/-! ### Matrix Pair Monotonicity and Transpose Products -/

section MatrixPairMonotonicity

variable {n : Type*} [Fintype n] [DecidableEq n]

private lemma inner_toEuclideanLin_left_right (A B : Matrix n n ℝ) (x : EuclideanSpace ℝ n) :
    ⟪A.toEuclideanLin x, B.toEuclideanLin x⟫_ℝ = ⟪x, (Aᵀ * B).toEuclideanLin x⟫_ℝ := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, Matrix.toLpLin_apply]
  rw [← Matrix.dotProduct_transpose_mulVec, Matrix.mulVec_mulVec, dotProduct_comm]

/-- Two square matrices $A, B \in \mathbb{R}^{n \times n}$ form a monotone pair of Euclidean linear
operators if and only if $A^\top B$ is a monotone matrix. -/
theorem isMonotonePair_toEuclideanLin_iff_isMonotoneMatrix_transpose_mul
    {A B : Matrix n n ℝ} :
    IsMonotonePair (ofFun A.toEuclideanLin) (ofFun B.toEuclideanLin) ↔
      IsMonotoneMatrix (Aᵀ * B) := by
  rw [isMonotonePair_ofFun_iff, isMonotoneMatrix_iff_inner_toEuclideanLin]
  refine ⟨fun h x ↦ ?_, fun h x y ↦ ?_⟩
  · have hx := h x 0
    simpa [inner_toEuclideanLin_left_right] using hx
  · rw [← map_sub, ← map_sub, inner_toEuclideanLin_left_right]
    exact h (x - y)

/-- Two square matrices $A, B \in \mathbb{R}^{n \times n}$ form a monotone pair of Euclidean linear
operators if and only if $B^\top A$ is a monotone matrix. -/
theorem isMonotonePair_toEuclideanLin_iff_isMonotoneMatrix_transpose_mul_left
    {A B : Matrix n n ℝ} :
    IsMonotonePair (ofFun A.toEuclideanLin) (ofFun B.toEuclideanLin) ↔
      IsMonotoneMatrix (Bᵀ * A) := by
  rw [isMonotonePair_comm, isMonotonePair_toEuclideanLin_iff_isMonotoneMatrix_transpose_mul]

/-- If $A, A_1 \in \mathbb{R}^{n \times n}$ satisfy `IsMonotoneMatrix (A₁ᵀ * A)`, then
$(A, A + A_1)$ is a monotone pair of Euclidean linear operators. -/
theorem isMonotonePair_add_of_isMonotoneMatrix_transpose_mul
    {A A₁ : Matrix n n ℝ} (h : IsMonotoneMatrix (A₁ᵀ * A)) :
    IsMonotonePair (ofFun A.toEuclideanLin) (ofFun (A + A₁).toEuclideanLin) := by
  rw [isMonotonePair_toEuclideanLin_iff_isMonotoneMatrix_transpose_mul_left]
  rw [isMonotoneMatrix_iff_inner_toEuclideanLin] at h ⊢
  intro x
  have hexp : ((A + A₁)ᵀ * A).toEuclideanLin x =
      (Aᵀ * A).toEuclideanLin x + (A₁ᵀ * A).toEuclideanLin x := by
    rw [Matrix.transpose_add, add_mul, map_add, LinearMap.add_apply]
  rw [hexp, inner_add_right, ← inner_toEuclideanLin_left_right A A x,
    real_inner_self_eq_norm_sq]
  exact add_nonneg (sq_nonneg _) (h x)

/-- If $B = A + A_1$ in $\mathbb{R}^{n \times n}$ and $A_1^\top A$ is a monotone matrix, then
$(A, B)$ is a monotone pair of Euclidean linear operators. -/
theorem isMonotonePair_of_eq_add_of_isMonotoneMatrix_transpose_mul
    {A A₁ B : Matrix n n ℝ} (hB : B = A + A₁) (h : IsMonotoneMatrix (A₁ᵀ * A)) :
    IsMonotonePair (ofFun A.toEuclideanLin) (ofFun B.toEuclideanLin) := by
  subst hB
  exact isMonotonePair_add_of_isMonotoneMatrix_transpose_mul h

end MatrixPairMonotonicity

/-! ### Continuous Linear Perturbation in Real Hilbert Spaces -/

section HilbertPerturbation

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- For continuous linear operators $A, A_1 : H \to_L H$ on a real Hilbert space $H$, if
$\langle A_1^* A x, x \rangle \ge 0$ for all $x \in H$, then $(A, A + A_1)$ is a monotone pair. -/
theorem isMonotonePair_add_of_inner_adjoint_nonneg
    {A A₁ : H →L[ℝ] H} (h : ∀ x : H, 0 ≤ ⟪(A₁.adjoint.comp A) x, x⟫_ℝ) :
    IsMonotonePair (ofFun A) (ofFun (A + A₁)) := by
  rw [isMonotonePair_ofFun_iff]
  intro x y
  set z := x - y
  have hsubA : A x - A y = A z := (map_sub A x y).symm
  have hsubB : (⇑A + ⇑A₁) x - (⇑A + ⇑A₁) y = A z + A₁ z := by
    simp only [Pi.add_apply]
    calc A x + A₁ x - (A y + A₁ y) = (A x - A y) + (A₁ x - A₁ y) := by abel
      _ = A z + A₁ z := by rw [← map_sub A x y, ← map_sub A₁ x y]
  have hadj : ⟪A z, A₁ z⟫_ℝ = ⟪(A₁.adjoint.comp A) z, z⟫_ℝ := by
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_left, real_inner_comm]
  rw [hsubA, hsubB, inner_add_right, real_inner_self_eq_norm_sq, hadj]
  exact add_nonneg (sq_nonneg _) (h z)

end HilbertPerturbation

/-! ### Concrete $3 \times 3$ Matrix Analysis and Rank-$1$ Kernel Repair -/

section ConcreteMatrixExample

/-- The singular $3 \times 3$ matrix
$A = \begin{bmatrix} 1 & 2 & 3 \\ 4 & 5 & 6 \\ 7 & 8 & 9 \end{bmatrix}$. -/
def remark32A : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![1, 2, 3], ![4, 5, 6], ![7, 8, 9]]

/-- The rank-$1$ coordinate matrix
$B_1 = E_{11} = \begin{bmatrix} 1 & 0 & 0 \\ 0 & 0 & 0 \\ 0 & 0 & 0 \end{bmatrix}$. -/
def remark32B1 : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![1, 0, 0], ![0, 0, 0], ![0, 0, 0]]

/-- The perturbed $3 \times 3$ matrix
$B_2 = \begin{bmatrix} 2 & 2 & 3 \\ 4 & 5 & 6 \\ 7 & 8 & 9 \end{bmatrix}$. -/
def remark32B2 : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![2, 2, 3], ![4, 5, 6], ![7, 8, 9]]

/-- `remark32B2` decomposes as the sum `remark32A + remark32B1`. -/
theorem remark32B2_eq_add : remark32B2 = remark32A + remark32B1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [remark32B2, remark32A, remark32B1]
  norm_num

/-- The matrix `remark32A` has determinant $0$. -/
theorem det_remark32A : remark32A.det = 0 := by
  rw [Matrix.det_fin_three]
  simp [remark32A]
  norm_num

/-- The matrix `remark32A` is not invertible. -/
theorem not_isUnit_remark32A : ¬ IsUnit remark32A := by
  rw [Matrix.isUnit_iff_isUnit_det, det_remark32A]
  exact not_isUnit_zero

/-- The matrix `remark32A` is not monotone (witnessed at $x = (2, 0, -1)^\top$, where
$x^\top A x = -4 < 0$). -/
theorem not_isMonotoneMatrix_remark32A : ¬ IsMonotoneMatrix remark32A := by
  intro h
  have hx := h ![2, 0, -1]
  simp [remark32A, dotProduct, Matrix.mulVec, Fin.sum_univ_three] at hx
  norm_num at hx

/-- The perturbed matrix `remark32B2` has determinant $-3$. -/
theorem det_remark32B2 : remark32B2.det = -3 := by
  rw [Matrix.det_fin_three]
  simp [remark32B2]
  norm_num

/-- The perturbed matrix `remark32B2` is invertible. -/
theorem isUnit_remark32B2 : IsUnit remark32B2 := by
  rw [Matrix.isUnit_iff_isUnit_det, det_remark32B2]
  exact isUnit_iff_ne_zero.mpr (by norm_num)

/-- The product `remark32B1ᵀ * remark32A` is not a monotone matrix (witnessed at
$x = (100, -201, 100)^\top$, where $x^\top (B_1^\top A) x = -200 < 0$). -/
theorem not_isMonotoneMatrix_transpose_remark32B1_mul :
    ¬ IsMonotoneMatrix (remark32B1ᵀ * remark32A) := by
  intro h
  have hx := h ![100, -201, 100]
  rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_transpose_mulVec] at hx
  simp [remark32A, remark32B1, dotProduct, Matrix.mulVec, Fin.sum_univ_three] at hx
  norm_num at hx

/-- The pair `(ofFun remark32A.toEuclideanLin, ofFun remark32B1.toEuclideanLin)` is not globally
monotone on $\mathbb{R}^3$. -/
theorem not_isMonotonePair_remark32_B1 :
    ¬ IsMonotonePair (ofFun remark32A.toEuclideanLin) (ofFun remark32B1.toEuclideanLin) := by
  rw [isMonotonePair_toEuclideanLin_iff_isMonotoneMatrix_transpose_mul_left]
  exact not_isMonotoneMatrix_transpose_remark32B1_mul

/-- The pair `(ofFun remark32A.toEuclideanLin, ofFun remark32B2.toEuclideanLin)` is not globally
monotone on $\mathbb{R}^3$ (at $x = (100, -201, 100)^\top$,
$\langle A x, B_2 x \rangle = -107 < 0$). -/
theorem not_isMonotonePair_remark32_B2 :
    ¬ IsMonotonePair (ofFun remark32A.toEuclideanLin) (ofFun remark32B2.toEuclideanLin) := by
  rw [isMonotonePair_toEuclideanLin_iff_isMonotoneMatrix_transpose_mul_left]
  intro h
  have hx := h ![100, -201, 100]
  rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_transpose_mulVec] at hx
  simp [remark32A, remark32B2, dotProduct, Matrix.mulVec, Fin.sum_univ_three] at hx
  norm_num at hx

/-- For every $\gamma \in \mathbb{R}$, $\det(\gamma A + B_1) = -3 \gamma^2$. -/
theorem det_smul_remark32A_add_remark32B1 (γ : ℝ) :
    (γ • remark32A + remark32B1).det = -3 * γ ^ 2 := by
  rw [Matrix.det_fin_three]
  simp [remark32A, remark32B1]
  ring

/-- Repaired rank-$1$ perturbation $A_1 = u u^\top$ with
$u = (1, -2, 1)^\top \in \ker A \cap \ker A^\top$ for `remark32A`:
$A_1 = \begin{bmatrix} 1 & -2 & 1 \\ -2 & 4 & -2 \\ 1 & -2 & 1 \end{bmatrix}$. -/
def remark32RepairA1 : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![1, -2, 1], ![-2, 4, -2], ![1, -2, 1]]

/-- Repaired companion matrix $B_2^{\mathrm{rep}} = A + A_1$ for `remark32A`. -/
def remark32RepairB2 : Matrix (Fin 3) (Fin 3) ℝ :=
  remark32A + remark32RepairA1

/-- Definitional unfolding of `remark32RepairB2`. -/
theorem remark32RepairB2_def : remark32RepairB2 = remark32A + remark32RepairA1 := rfl

/-- Because columns of `remark32RepairA1` lie in $\ker(A^\top)$, the product
`remark32RepairA1ᵀ * remark32A` vanishes identically. -/
theorem transpose_remark32RepairA1_mul_eq_zero : remark32RepairA1ᵀ * remark32A = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [remark32RepairA1, remark32A, Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num

/-- The product `remark32RepairA1ᵀ * remark32A` is a monotone matrix. -/
theorem isMonotoneMatrix_transpose_remark32RepairA1_mul :
    IsMonotoneMatrix (remark32RepairA1ᵀ * remark32A) := by
  rw [transpose_remark32RepairA1_mul_eq_zero]
  exact isMonotoneMatrix_zero

/-- The pair `(ofFun remark32A.toEuclideanLin, ofFun remark32RepairA1.toEuclideanLin)` is globally
monotone on $\mathbb{R}^3$. -/
theorem isMonotonePair_remark32_repairA1 :
    IsMonotonePair (ofFun remark32A.toEuclideanLin) (ofFun remark32RepairA1.toEuclideanLin) :=
  isMonotonePair_toEuclideanLin_iff_isMonotoneMatrix_transpose_mul_left.mpr
    isMonotoneMatrix_transpose_remark32RepairA1_mul

/-- The pair `(ofFun remark32A.toEuclideanLin, ofFun remark32RepairB2.toEuclideanLin)` is globally
monotone on $\mathbb{R}^3$. -/
theorem isMonotonePair_remark32_repairB2 :
    IsMonotonePair (ofFun remark32A.toEuclideanLin) (ofFun remark32RepairB2.toEuclideanLin) :=
  isMonotonePair_of_eq_add_of_isMonotoneMatrix_transpose_mul remark32RepairB2_def
    isMonotoneMatrix_transpose_remark32RepairA1_mul

/-- The repaired companion matrix `remark32RepairB2` has determinant $-108$. -/
theorem det_remark32RepairB2 : remark32RepairB2.det = -108 := by
  rw [remark32RepairB2_def, Matrix.det_fin_three]
  simp [remark32A, remark32RepairA1]
  norm_num

/-- The repaired companion matrix `remark32RepairB2` is invertible. -/
theorem isUnit_remark32RepairB2 : IsUnit remark32RepairB2 := by
  rw [Matrix.isUnit_iff_isUnit_det, det_remark32RepairB2]
  exact isUnit_iff_ne_zero.mpr (by norm_num)

/-- For every $\gamma \in \mathbb{R}$, $\det(\gamma A + A_1) = -108 \gamma^2$ where $A$ is
`remark32A` and $A_1$ is `remark32RepairA1`. -/
theorem det_smul_remark32A_add_remark32RepairA1 (γ : ℝ) :
    (γ • remark32A + remark32RepairA1).det = -108 * γ ^ 2 := by
  rw [Matrix.det_fin_three]
  simp [remark32A, remark32RepairA1]
  ring

end ConcreteMatrixExample

/-! ### Diagonal Zero-Replacement and Spectral / Equivalence Decompositions -/

section ReplaceZeroDiag

variable {n : Type*}

/-- Replaces zero entries of a diagonal profile $d : n \to \mathbb{R}$ by $1$, keeping nonzero
entries unchanged. -/
noncomputable def replaceZeroDiag (d : n → ℝ) (i : n) : ℝ :=
  if d i = 0 then 1 else d i

/-- Definitional unfolding of `replaceZeroDiag`. -/
theorem replaceZeroDiag_def (d : n → ℝ) (i : n) :
    replaceZeroDiag d i = if d i = 0 then 1 else d i := rfl

@[simp, grind =]
theorem replaceZeroDiag_apply (d : n → ℝ) (i : n) :
    replaceZeroDiag d i = if d i = 0 then 1 else d i := rfl

/-- Every entry of `replaceZeroDiag d` is nonzero. -/
theorem replaceZeroDiag_ne_zero (d : n → ℝ) (i : n) : replaceZeroDiag d i ≠ 0 := by
  rw [replaceZeroDiag_apply]
  split_ifs with h
  · exact one_ne_zero
  · exact h

/-- Multiplying $d_i$ by its zero-replaced value yields $d_i^2$. -/
theorem mul_replaceZeroDiag_eq_sq (d : n → ℝ) (i : n) :
    d i * replaceZeroDiag d i = d i ^ 2 := by
  rw [replaceZeroDiag_apply]
  split_ifs with h
  · rw [h, zero_mul, sq, zero_mul]
  · rw [sq]

/-- For finite index type $n$, the diagonal matrix `Matrix.diagonal (replaceZeroDiag d)` is
invertible. -/
theorem isUnit_diagonal_replaceZeroDiag [Fintype n] [DecidableEq n] (d : n → ℝ) :
    IsUnit (Matrix.diagonal (replaceZeroDiag d)) := by
  rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_diagonal, isUnit_iff_ne_zero]
  exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ replaceZeroDiag_ne_zero d i

end ReplaceZeroDiag

section Decompositions

variable {n : Type*} [Fintype n] [DecidableEq n]

private lemma isMonotoneMatrix_transpose_conj_diagonal_of_mul_nonneg
    (E : Matrix n n ℝ) {d d' : n → ℝ} (hdd' : ∀ i, 0 ≤ d i * d' i) :
    IsMonotoneMatrix (Eᵀ * (Matrix.diagonal d * Matrix.diagonal d') * E) := by
  rw [isMonotoneMatrix_iff]
  intro x
  rw [Matrix.diagonal_mul_diagonal, Matrix.mul_assoc, ← Matrix.mulVec_mulVec,
    Matrix.dotProduct_transpose_mulVec, ← Matrix.mulVec_mulVec]
  set y := E *ᵥ x
  simp only [dotProduct, Matrix.mulVec_diagonal]
  refine Finset.sum_nonneg fun i _ ↦ ?_
  have hterm : d i * d' i * y i * y i = (d i * d' i) * y i ^ 2 := by ring
  rw [hterm]
  exact mul_nonneg (hdd' i) (sq_nonneg _)

private lemma isMonotoneMatrix_transpose_conj_diagonal_replaceZeroDiag
    (E : Matrix n n ℝ) (d : n → ℝ) :
    IsMonotoneMatrix (Eᵀ * (Matrix.diagonal d * Matrix.diagonal (replaceZeroDiag d)) * E) :=
  isMonotoneMatrix_transpose_conj_diagonal_of_mul_nonneg E fun i ↦ by
    rw [mul_replaceZeroDiag_eq_sq]
    exact sq_nonneg _

/-- Every symmetric non-invertible real square matrix $A \in \mathbb{R}^{n \times n}$ admits an
orthogonal diagonalization $A = O \mathrm{diag}(d) O^\top$ with $O \in O(n)$ and at least one zero
entry on the diagonal $d$. -/
theorem exists_orthogonal_diagonal_of_isSymm_not_isUnit
    {A : Matrix n n ℝ} (hSymm : A.IsSymm) (hNotUnit : ¬ IsUnit A) :
    ∃ (O : Matrix.orthogonalGroup n ℝ) (d : n → ℝ),
      (∃ i, d i = 0) ∧ A = O.1 * Matrix.diagonal d * O.1ᵀ := by
  have hHerm : A.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hSymm
  let U : Matrix.unitaryGroup n ℝ := hHerm.eigenvectorUnitary
  have hO_mem : U.1 ∈ Matrix.orthogonalGroup n ℝ := by
    rw [Matrix.mem_orthogonalGroup_iff]
    simpa [Matrix.star_eq_conjTranspose] using Unitary.coe_mul_star_self U
  let O : Matrix.orthogonalGroup n ℝ := ⟨U.1, hO_mem⟩
  let d : n → ℝ := hHerm.eigenvalues
  have hspec : A = O.1 * Matrix.diagonal d * O.1ᵀ := by
    simpa [O, U, d, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using
      hHerm.spectral_theorem
  have hzero : ∃ i, d i = 0 := by
    by_contra hno
    push Not at hno
    have hdet : A.det ≠ 0 := by
      have hdet_eq : A.det = ∏ i, d i := by simpa [d] using hHerm.det_eq_prod_eigenvalues
      rw [hdet_eq]
      exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ hno i
    exact hNotUnit ((Matrix.isUnit_iff_isUnit_det A).mpr (isUnit_iff_ne_zero.mpr hdet))
  exact ⟨O, d, hzero, hspec⟩

/-- For any diagonal companion $d' : n \to \mathbb{R}$ satisfying $d_i d'_i \ge 0$ for all $i$,
an orthogonal factorization $A = O \mathrm{diag}(d) O^\top$ and $B = O \mathrm{diag}(d') O^\top$
produces a monotone pair $(A, B)$ of Euclidean linear operators. -/
theorem isMonotonePair_orthogonal_diagonal_of_mul_nonneg
    {A B : Matrix n n ℝ} (O : Matrix.orthogonalGroup n ℝ) {d d' : n → ℝ}
    (hdd' : ∀ i, 0 ≤ d i * d' i)
    (hA : A = O.1 * Matrix.diagonal d * O.1ᵀ)
    (hB : B = O.1 * Matrix.diagonal d' * O.1ᵀ) :
    IsMonotonePair (ofFun A.toEuclideanLin) (ofFun B.toEuclideanLin) := by
  have hOtO : O.1ᵀ * O.1 = 1 := (Matrix.mem_orthogonalGroup_iff' n ℝ).mp O.2
  rw [isMonotonePair_toEuclideanLin_iff_isMonotoneMatrix_transpose_mul]
  have hprod : Aᵀ * B = O.1ᵀᵀ * (Matrix.diagonal d * Matrix.diagonal d') * O.1ᵀ := by
    rw [hA, hB]
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.diagonal_transpose]
    calc O.1 * (Matrix.diagonal d * O.1ᵀ) * (O.1 * Matrix.diagonal d' * O.1ᵀ)
        = O.1 * (Matrix.diagonal d * (O.1ᵀ * O.1) * Matrix.diagonal d') * O.1ᵀ := by
          simp only [Matrix.mul_assoc]
      _ = O.1 * (Matrix.diagonal d * Matrix.diagonal d') * O.1ᵀ := by
          rw [hOtO, Matrix.mul_one]
  rw [Matrix.transpose_transpose] at hprod
  rw [hprod]
  simpa [Matrix.transpose_transpose] using
    isMonotoneMatrix_transpose_conj_diagonal_of_mul_nonneg O.1ᵀ hdd'

/-- Non-invertible diagonal companion construction: when $A = O \mathrm{diag}(d) O^\top$ has a zero
diagonal entry $d_{i_0} = 0$, choosing $d' = d$ (so $B = A$) yields a non-invertible matrix $B$
such that $(A, B)$ is a monotone pair. -/
theorem not_isUnit_and_isMonotonePair_orthogonal_self_of_exists_zero
    {A : Matrix n n ℝ} (O : Matrix.orthogonalGroup n ℝ) {d : n → ℝ}
    (hzero : ∃ i, d i = 0) (hA : A = O.1 * Matrix.diagonal d * O.1ᵀ) :
    ¬ IsUnit A ∧ IsMonotonePair (ofFun A.toEuclideanLin) (ofFun A.toEuclideanLin) := by
  refine ⟨?_, isMonotonePair_orthogonal_diagonal_of_mul_nonneg O
    (fun i ↦ mul_self_nonneg (d i)) hA hA⟩
  obtain ⟨i₀, hi₀⟩ := hzero
  rw [Matrix.isUnit_iff_isUnit_det, hA, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal,
    Finset.prod_eq_zero (Finset.mem_univ i₀) hi₀, mul_zero, zero_mul]
  exact not_isUnit_zero

/-- Given an orthogonal factorization $A = O \mathrm{diag}(d) O^\top$ with $O \in O(n)$ and
$B = O \mathrm{diag}(\mathrm{replaceZeroDiag}(d)) O^\top$, the matrix $B$ is invertible and
$(A, B)$ is a monotone pair of Euclidean linear operators. -/
theorem isUnit_and_isMonotonePair_orthogonal_replaceZeroDiag
    {A B : Matrix n n ℝ} (O : Matrix.orthogonalGroup n ℝ) (d : n → ℝ)
    (hA : A = O.1 * Matrix.diagonal d * O.1ᵀ)
    (hB : B = O.1 * Matrix.diagonal (replaceZeroDiag d) * O.1ᵀ) :
    IsUnit B ∧ IsMonotonePair (ofFun A.toEuclideanLin) (ofFun B.toEuclideanLin) := by
  have hOOt : O.1 * O.1ᵀ = 1 := (Matrix.mem_orthogonalGroup_iff n ℝ).mp O.2
  have hOtO : O.1ᵀ * O.1 = 1 := (Matrix.mem_orthogonalGroup_iff' n ℝ).mp O.2
  have hO_unit : IsUnit O.1 := isUnit_iff_exists_inv.mpr ⟨O.1ᵀ, hOOt⟩
  have hOt_unit : IsUnit O.1ᵀ := isUnit_iff_exists_inv.mpr ⟨O.1, hOtO⟩
  have hB_unit : IsUnit B := by
    rw [hB]
    exact (hO_unit.mul (isUnit_diagonal_replaceZeroDiag d)).mul hOt_unit
  exact ⟨hB_unit, isMonotonePair_orthogonal_diagonal_of_mul_nonneg O
    (fun i ↦ by rw [mul_replaceZeroDiag_eq_sq]; exact sq_nonneg _) hA hB⟩

/-- Every real symmetric matrix $A \in \mathbb{R}^{n \times n}$ admits an invertible matrix
$B \in \mathbb{R}^{n \times n}$ such that $(A, B)$ is a monotone pair of Euclidean linear
operators. -/
theorem exists_isUnit_and_isMonotonePair_of_isSymm
    {A : Matrix n n ℝ} (hSymm : A.IsSymm) :
    ∃ B : Matrix n n ℝ,
      IsUnit B ∧ IsMonotonePair (ofFun A.toEuclideanLin) (ofFun B.toEuclideanLin) := by
  have hHerm : A.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hSymm
  let U : Matrix.unitaryGroup n ℝ := hHerm.eigenvectorUnitary
  have hO_mem : U.1 ∈ Matrix.orthogonalGroup n ℝ := by
    rw [Matrix.mem_orthogonalGroup_iff]
    simpa [Matrix.star_eq_conjTranspose] using Unitary.coe_mul_star_self U
  let O : Matrix.orthogonalGroup n ℝ := ⟨U.1, hO_mem⟩
  let d : n → ℝ := hHerm.eigenvalues
  have hspec : A = O.1 * Matrix.diagonal d * O.1ᵀ := by
    simpa [O, U, d, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using
      hHerm.spectral_theorem
  exact ⟨O.1 * Matrix.diagonal (replaceZeroDiag d) * O.1ᵀ,
    isUnit_and_isMonotonePair_orthogonal_replaceZeroDiag O d hspec rfl⟩

/-- For any diagonal companion $d' : n \to \mathbb{R}$ satisfying $d_i d'_i \ge 0$ for all $i$,
if $A = C \mathrm{diag}(d) E$ with invertible $C$ and $B = (C^{-1})^\top \mathrm{diag}(d') E$, then
$(A, B)$ is a monotone pair of Euclidean linear operators. -/
theorem isMonotonePair_inv_transpose_diagonal_of_mul_nonneg
    {A B C E : Matrix n n ℝ} {d d' : n → ℝ} (hdd' : ∀ i, 0 ≤ d i * d' i) (hC : IsUnit C)
    (hA : A = C * Matrix.diagonal d * E)
    (hB : B = (C⁻¹)ᵀ * Matrix.diagonal d' * E) :
    IsMonotonePair (ofFun A.toEuclideanLin) (ofFun B.toEuclideanLin) := by
  have hC_det : IsUnit C.det := (Matrix.isUnit_iff_isUnit_det C).mp hC
  rw [isMonotonePair_toEuclideanLin_iff_isMonotoneMatrix_transpose_mul]
  have hCt_cancel : Cᵀ * (C⁻¹)ᵀ = 1 := by
    rw [← Matrix.transpose_mul, Matrix.nonsing_inv_mul C hC_det, Matrix.transpose_one]
  have hprod : Aᵀ * B = Eᵀ * (Matrix.diagonal d * Matrix.diagonal d') * E := by
    rw [hA, hB]
    simp only [Matrix.transpose_mul, Matrix.diagonal_transpose]
    calc Eᵀ * (Matrix.diagonal d * Cᵀ) * ((C⁻¹)ᵀ * Matrix.diagonal d' * E)
        = Eᵀ * (Matrix.diagonal d * (Cᵀ * (C⁻¹)ᵀ) * Matrix.diagonal d') * E := by
          simp only [Matrix.mul_assoc]
      _ = Eᵀ * (Matrix.diagonal d * Matrix.diagonal d') * E := by
          rw [hCt_cancel, Matrix.mul_one]
  rw [hprod]
  exact isMonotoneMatrix_transpose_conj_diagonal_of_mul_nonneg E hdd'

/-- If $A = C \mathrm{diag}(d) E$ where $C, E \in \mathbb{R}^{n \times n}$ are invertible and
$B = (C^{-1})^\top \mathrm{diag}(\mathrm{replaceZeroDiag}(d)) E$, then $B$ is invertible and
$(A, B)$ is a monotone pair of Euclidean linear operators. -/
theorem isUnit_and_isMonotonePair_inv_transpose_replaceZeroDiag
    {A B C E : Matrix n n ℝ} (d : n → ℝ) (hC : IsUnit C) (hE : IsUnit E)
    (hA : A = C * Matrix.diagonal d * E)
    (hB : B = (C⁻¹)ᵀ * Matrix.diagonal (replaceZeroDiag d) * E) :
    IsUnit B ∧ IsMonotonePair (ofFun A.toEuclideanLin) (ofFun B.toEuclideanLin) := by
  have hCinv : IsUnit C⁻¹ := Matrix.isUnit_nonsing_inv_iff.mpr hC
  have hCinvT : IsUnit (C⁻¹)ᵀ := by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_transpose, ← Matrix.isUnit_iff_isUnit_det]
    exact hCinv
  have hB_unit : IsUnit B := by
    rw [hB]
    exact (hCinvT.mul (isUnit_diagonal_replaceZeroDiag d)).mul hE
  exact ⟨hB_unit, isMonotonePair_inv_transpose_diagonal_of_mul_nonneg
    (fun i ↦ by rw [mul_replaceZeroDiag_eq_sq]; exact sq_nonneg _) hC hA hB⟩

end Decompositions

end Papers.arxiv_2601_12738
