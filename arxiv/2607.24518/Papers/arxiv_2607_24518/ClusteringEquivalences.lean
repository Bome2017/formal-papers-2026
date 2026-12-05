module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lavinia Ghita, Dhruv Desai, Jake Goldberg,
   Roman Yokunda Enzmann, "Low-Rank Dependence Decomposition via Accelerated Symmetric
   Non-negative Matrix Factorization", arXiv:2607.24518 (v1), https://arxiv.org/abs/2607.24518.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import PaperLib.Statistics.Clustering.KMeans
public import Papers.arxiv_2607_24518.SymNMF

/-!
# Theoretical Equivalences: Euclidean and Spherical K-Means as Constrained SymNMF

Formalizes Section 6.1 (`\label{clustering:theory}`, Theorems `\label{thm:snmf_kmeans}` and
`\label{thm:snmf_spkmeans}`) and Appendix A (L1117–1162) of Ghita, Desai, Goldberg, and Enzmann,
*"Low-Rank Dependence Decomposition via Accelerated Symmetric Non-negative Matrix Factorization"*
(`arXiv:2607.24518v1`), under standard Lean axioms, on canonical `EuclideanSpace ℝ m`,
`Matrix.Norms.Frobenius`, `Matrix.IsEntrywiseNonneg`, and
`PaperLib.Statistics.Clustering.KMeans`.

## Main declarations
* `colLp`, `IsBinaryAssignmentMatrix`, `IsBinaryAssignmentMatrix.isEntrywiseNonneg`,
  `assignmentMatrix`, `clusterCard`, `assignmentFactor`, `isEntrywiseNonneg_assignmentFactor`,
  `disjoint_row_support_of_nonneg_orthonormal`: assignments, Voronoi bridge, $L = B D^{-1/2}$.
* `kmeansSumObj`, `optimalCentroidMatrix`, `kmeansObj`, `thm_snmf_kmeans_iff`,
  `thm_snmf_kmeans_joint_argmin_iff`: Euclidean K-means / SymNMF equivalence (Theorem 6.1).
* `clusterSumLp`, `sphericalKmeansJointObj`, `sphericalCentroid`,
  `clusterSumLp_ne_zero_of_isEntrywiseNonneg_of_unit_cols`, `sphericalKmeansObj`,
  `thm_snmf_spkmeans_part1_joint_iff`, `thm_snmf_spkmeans_part2_iff`,
  `sq_sum_clusterSumLp_norm_div_le`, `sq_sum_clusterSumLp_norm_div_eq_iff`: Theorem 6.2 & gap.

## Source correspondence
* Section 6.1 (`\label{thm:snmf_kmeans}`, `\label{thm:snmf_spkmeans}`) & Appendix A (L1117–1162).
-/

public section

namespace Papers.arxiv_2607_24518

open Matrix ProbabilityTheory
open scoped Matrix.Norms.Frobenius InnerProductSpace

variable {m n K : Type*}

/-! ## 1. Euclidean Columns, Binary Assignment Matrices, and Orthonormal Factors -/

/-- Column $i$ of $X \in \mathbb{R}^{m \times n}$ as a vector in `EuclideanSpace ℝ m`. -/
def colLp (X : Matrix m n ℝ) (i : n) : EuclideanSpace ℝ m := WithLp.toLp 2 (fun r ↦ X r i)
theorem colLp_def (X : Matrix m n ℝ) (i : n) : colLp X i = WithLp.toLp 2 (fun r ↦ X r i) := by rfl
@[simp, grind =] theorem colLp_apply (X : Matrix m n ℝ) (i : n) (r : m) :
    colLp X i r = X r i := by rfl
/-- Squared Euclidean norm $\|\mathrm{colLp}(X, i)\|_2^2 = \sum_{r : m} X_{ri}^2$. -/
theorem norm_colLp_sq [Fintype m] (X : Matrix m n ℝ) (i : n) :
    ‖colLp X i‖ ^ 2 = ∑ r : m, (X r i) ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ by positivity)]
  exact Finset.sum_congr rfl fun r _ ↦ by rw [Real.norm_eq_abs, sq_abs, colLp_apply]
/-- Squared Euclidean distance between column $i$ of $X$ and column $k$ of $M$. -/
theorem norm_colLp_sub_colLp_sq [Fintype m] (X : Matrix m n ℝ) (M : Matrix m K ℝ) (i : n) (k : K) :
    ‖colLp X i - colLp M k‖ ^ 2 = ∑ r : m, (X r i - M r k) ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ by positivity)]
  exact Finset.sum_congr rfl fun _ _ ↦ by simp [Real.norm_eq_abs, sq_abs]
/-- Entry $(i, j)$ of $X^\top Y$ equals the Euclidean inner product of columns $i$ and $j$. -/
theorem transpose_mul_apply_eq_inner_colLp {n₁ n₂ : Type*} [Fintype m]
    (X : Matrix m n₁ ℝ) (Y : Matrix m n₂ ℝ) (i : n₁) (j : n₂) :
    (Xᵀ * Y) i j = ⟪colLp X i, colLp Y j⟫_ℝ := by
  rw [Matrix.mul_apply, PiLp.inner_apply]; exact Finset.sum_congr rfl fun _ _ ↦ by simp [mul_comm]
/-- Unit-norm columns imply unit diagonal of the Gram matrix $X^\top X$. -/
theorem gram_diag_eq_one_of_unit_cols [Fintype m] {X : Matrix m n ℝ}
    (hX_unit : ∀ i : n, ‖colLp X i‖ = 1) (i : n) : (Xᵀ * X) i i = 1 := by
  rw [transpose_mul_apply_eq_inner_colLp, real_inner_self_eq_norm_sq, hX_unit i, one_pow]
/-- Unit-norm columns imply $\mathrm{tr}(X^\top X) = n$. -/
theorem trace_gram_eq_card_of_unit_cols [Fintype m] [Fintype n] {X : Matrix m n ℝ}
    (hX_unit : ∀ i : n, ‖colLp X i‖ = 1) : (Xᵀ * X).trace = (Fintype.card n : ℝ) :=
  trace_eq_card_of_unit_diag (Xᵀ * X) (gram_diag_eq_one_of_unit_cols hX_unit)

/-- Binary cluster assignment matrix $B \in \{0, 1\}^{n \times K}$ with one $1$ per row. -/
def IsBinaryAssignmentMatrix (B : Matrix n K ℝ) : Prop :=
  (∀ i k, B i k = 0 ∨ B i k = 1) ∧ ∀ i, ∃! k, B i k = 1
theorem isBinaryAssignmentMatrix_def (B : Matrix n K ℝ) :
    IsBinaryAssignmentMatrix B = ((∀ i k, B i k = 0 ∨ B i k = 1) ∧ ∀ i, ∃! k, B i k = 1) := by rfl
@[simp, grind =] theorem isBinaryAssignmentMatrix_iff (B : Matrix n K ℝ) :
    IsBinaryAssignmentMatrix B ↔ (∀ i k, B i k = 0 ∨ B i k = 1) ∧ ∀ i, ∃! k, B i k = 1 := by rfl
private theorem IsBinaryAssignmentMatrix.nonneg {B : Matrix n K ℝ} (hB : IsBinaryAssignmentMatrix B)
    (i : n) (k : K) : 0 ≤ B i k := by rcases hB.1 i k with h0 | h1 <;> linarith
private theorem IsBinaryAssignmentMatrix.mul_self_eq_self {B : Matrix n K ℝ}
    (hB : IsBinaryAssignmentMatrix B) (i : n) (k : K) : B i k * B i k = B i k := by
  rcases hB.1 i k with h0 | h1 <;> [simp [h0]; simp [h1]]
private theorem IsBinaryAssignmentMatrix.mul_eq_zero_of_ne {B : Matrix n K ℝ}
    (hB : IsBinaryAssignmentMatrix B) (i : n) {k₁ k₂ : K} (hne : k₁ ≠ k₂) :
    B i k₁ * B i k₂ = 0 := by
  rcases hB.1 i k₁ with h1 | h1; · simp [h1]
  rcases hB.1 i k₂ with h2 | h2; · simp [h2]
  obtain ⟨_, _, hu⟩ := hB.2 i; exact False.elim (hne ((hu k₁ h1).trans (hu k₂ h2).symm))
private theorem IsBinaryAssignmentMatrix.eq_zero_of_ne {B : Matrix n K ℝ}
    (hB : IsBinaryAssignmentMatrix B) {i : n} {k₀ k : K} (hk₀ : B i k₀ = 1) (hne : k ≠ k₀) :
    B i k = 0 := by simpa [hk₀] using hB.mul_eq_zero_of_ne i hne
private theorem IsBinaryAssignmentMatrix.row_sum_mul_eq [Fintype K] {B : Matrix n K ℝ}
    (hB : IsBinaryAssignmentMatrix B) (f : K → ℝ) {i : n} {k₀ : K} (hk₀ : B i k₀ = 1) :
    ∑ k : K, B i k * f k = f k₀ := by
  rw [Finset.sum_eq_single k₀ (fun k _ hne ↦ by rw [hB.eq_zero_of_ne hk₀ hne, zero_mul])
    (fun hm ↦ False.elim (hm (Finset.mem_univ k₀))), hk₀, one_mul]
private theorem IsBinaryAssignmentMatrix.sub_row_sum_mul_sq [Fintype K] {B : Matrix n K ℝ}
    (hB : IsBinaryAssignmentMatrix B) (x : ℝ) (f : K → ℝ) (i : n) :
    (x - ∑ k : K, B i k * f k) ^ 2 = ∑ k : K, B i k * (x - f k) ^ 2 := by
  obtain ⟨k₀, hk₀, _⟩ := hB.2 i
  rw [hB.row_sum_mul_eq f hk₀, hB.row_sum_mul_eq (fun k ↦ (x - f k) ^ 2) hk₀]
/-- Every binary assignment matrix is entrywise non-negative ($B \ge 0$). -/
theorem IsBinaryAssignmentMatrix.isEntrywiseNonneg {B : Matrix n K ℝ}
    (hB : IsBinaryAssignmentMatrix B) : B.IsEntrywiseNonneg :=
  Matrix.isEntrywiseNonneg_iff.mpr fun i k ↦ hB.nonneg i k
/-- Each row of a binary assignment matrix sums to $1$. -/
theorem IsBinaryAssignmentMatrix.row_sum_eq_one [Fintype K] {B : Matrix n K ℝ}
    (hB : IsBinaryAssignmentMatrix B) (i : n) : ∑ k : K, B i k = 1 := by
  obtain ⟨k₀, hk₀, _⟩ := hB.2 i; simpa using hB.row_sum_mul_eq (fun _ ↦ (1 : ℝ)) hk₀

/-- Binary assignment matrix $B \in \{0, 1\}^{n \times K}$ for a map $\mathrm{assign} : n \to K$. -/
def assignmentMatrix [DecidableEq K] (assign : n → K) : Matrix n K ℝ :=
  Matrix.of fun i k ↦ if assign i = k then 1 else 0
theorem assignmentMatrix_def [DecidableEq K] (assign : n → K) :
    assignmentMatrix assign = Matrix.of fun i k ↦ if assign i = k then 1 else 0 := by rfl
@[simp, grind =] theorem assignmentMatrix_apply [DecidableEq K] (assign : n → K) (i : n) (k : K) :
    assignmentMatrix assign i k = if assign i = k then 1 else 0 := by rfl
/-- Every hard assignment map $\mathrm{assign} : n \to K$ defines a binary assignment matrix. -/
theorem isBinaryAssignmentMatrix_assignmentMatrix [DecidableEq K] (assign : n → K) :
    IsBinaryAssignmentMatrix (assignmentMatrix assign) := by
  refine ⟨fun i k ↦ ?_, fun i ↦ ⟨assign i, by simp, fun k hk ↦ ?_⟩⟩
  · simp only [assignmentMatrix_apply]; split_ifs <;> [exact Or.inr rfl; exact Or.inl rfl]
  · simp only [assignmentMatrix_apply] at hk
    split_ifs at hk with h <;> [exact h.symm; norm_num at hk]
/-- Every binary assignment matrix arises from a unique map $\mathrm{assign} : n \to K$. -/
theorem IsBinaryAssignmentMatrix.existsUnique_assign [DecidableEq K] {B : Matrix n K ℝ}
    (hB : IsBinaryAssignmentMatrix B) : ∃! assign : n → K, B = assignmentMatrix assign := by
  choose assign hassign huniq using hB.2
  refine ⟨assign, ?_, fun assign' hB' ↦ funext fun i ↦ huniq i (assign' i)
    (by simp [hB', assignmentMatrix_apply])⟩
  ext i k; rw [assignmentMatrix_apply]
  split_ifs with h <;> [exact h ▸ hassign i; exact hB.eq_zero_of_ne (hassign i) (Ne.symm h)]
/-- Every hard assignment map induces a canonical `ProbabilityTheory.IsClusterPartition`. -/
theorem isClusterPartition_voronoiCluster_univ [Fintype n] [Fintype K] [DecidableEq n]
    [DecidableEq K] (assign : n → K) :
    IsClusterPartition (Finset.univ : Finset n) Finset.univ (voronoiCluster Finset.univ assign) :=
  isClusterPartition_voronoiCluster fun _ _ ↦ Finset.mem_univ _

/-- Cardinality $n_k = \sum_{i : n} B_{ik}$ of cluster $k$ under assignment matrix $B$. -/
def clusterCard [Fintype n] (B : Matrix n K ℝ) (k : K) : ℝ := ∑ i : n, B i k
theorem clusterCard_def [Fintype n] (B : Matrix n K ℝ) (k : K) :
    clusterCard B k = ∑ i : n, B i k := by rfl
/-- On `assignmentMatrix assign`, `clusterCard` equals the Voronoi cluster cardinality. -/
theorem clusterCard_assignmentMatrix [Fintype n] [DecidableEq K] (assign : n → K) (k : K) :
    clusterCard (assignmentMatrix assign) k = ((voronoiCluster Finset.univ assign k).card : ℝ) := by
  rw [clusterCard_def, voronoiCluster_apply]; simp [assignmentMatrix_apply]
/-- Positivity of `clusterCard (assignmentMatrix assign) k` iff the Voronoi cluster is nonempty. -/
theorem clusterCard_assignmentMatrix_pos_iff [Fintype n] [DecidableEq K] (assign : n → K) (k : K) :
    0 < clusterCard (assignmentMatrix assign) k ↔
      (voronoiCluster Finset.univ assign k).Nonempty := by
  rw [clusterCard_assignmentMatrix, Nat.cast_pos, Finset.card_pos]
/-- Cluster cardinalities of a binary assignment matrix are non-negative. -/
theorem IsBinaryAssignmentMatrix.clusterCard_nonneg [Fintype n] {B : Matrix n K ℝ}
    (hB : IsBinaryAssignmentMatrix B) (k : K) : 0 ≤ clusterCard B k :=
  Finset.sum_nonneg fun i _ ↦ hB.nonneg i k
/-- Cluster cardinalities of a binary assignment matrix sum to $n$: $\sum_{k : K} n_k = n$. -/
theorem IsBinaryAssignmentMatrix.sum_clusterCard_eq_card [Fintype n] [Fintype K] {B : Matrix n K ℝ}
    (hB : IsBinaryAssignmentMatrix B) : ∑ k : K, clusterCard B k = (Fintype.card n : ℝ) := by
  unfold clusterCard; rw [Finset.sum_comm]; simp [hB.row_sum_eq_one]

/-- Diagonal cluster cardinality matrix $D = \mathrm{diag}(n_1, \dots, n_K)$. -/
def clusterDiagMatrix [Fintype n] [DecidableEq K] (B : Matrix n K ℝ) : Matrix K K ℝ :=
  diagonal (clusterCard B)
theorem clusterDiagMatrix_def [Fintype n] [DecidableEq K] (B : Matrix n K ℝ) :
    clusterDiagMatrix B = diagonal (clusterCard B) := by rfl
@[simp, grind =] theorem clusterDiagMatrix_apply [Fintype n] [DecidableEq K] (B : Matrix n K ℝ)
    (k₁ k₂ : K) : clusterDiagMatrix B k₁ k₂ = if k₁ = k₂ then clusterCard B k₁ else 0 := by rfl
/-- Inverse diagonal cardinality matrix $D^{-1} = \mathrm{diag}(n_1^{-1}, \dots, n_K^{-1})$. -/
noncomputable def clusterInvDiag [Fintype n] [DecidableEq K] (B : Matrix n K ℝ) : Matrix K K ℝ :=
  diagonal fun k ↦ (clusterCard B k)⁻¹
theorem clusterInvDiag_def [Fintype n] [DecidableEq K] (B : Matrix n K ℝ) :
    clusterInvDiag B = diagonal fun k ↦ (clusterCard B k)⁻¹ := by rfl
@[simp, grind =] theorem clusterInvDiag_apply [Fintype n] [DecidableEq K] (B : Matrix n K ℝ)
    (k₁ k₂ : K) : clusterInvDiag B k₁ k₂ = if k₁ = k₂ then (clusterCard B k₁)⁻¹ else 0 := by rfl
/-- Inverse square-root diagonal cluster cardinality matrix $D^{-1/2}$. -/
noncomputable def clusterInvSqrtDiag [Fintype n] [DecidableEq K] (B : Matrix n K ℝ) :
    Matrix K K ℝ := diagonal fun k ↦ (Real.sqrt (clusterCard B k))⁻¹
theorem clusterInvSqrtDiag_def [Fintype n] [DecidableEq K] (B : Matrix n K ℝ) :
    clusterInvSqrtDiag B = diagonal fun k ↦ (Real.sqrt (clusterCard B k))⁻¹ := by rfl
@[simp, grind =] theorem clusterInvSqrtDiag_apply [Fintype n] [DecidableEq K] (B : Matrix n K ℝ)
    (k₁ k₂ : K) : clusterInvSqrtDiag B k₁ k₂ =
      if k₁ = k₂ then (Real.sqrt (clusterCard B k₁))⁻¹ else 0 := by rfl
/-- For any binary assignment matrix $B$, $B^\top B = D = \mathrm{diag}(n_1, \dots, n_K)$. -/
theorem IsBinaryAssignmentMatrix.transpose_mul_self_eq_clusterDiagMatrix [Fintype n] [DecidableEq K]
    {B : Matrix n K ℝ} (hB : IsBinaryAssignmentMatrix B) : Bᵀ * B = clusterDiagMatrix B := by
  ext k₁ k₂; simp only [Matrix.mul_apply, Matrix.transpose_apply, clusterDiagMatrix_apply]
  split_ifs with h
  · subst h; rw [clusterCard_def]; exact Finset.sum_congr rfl fun i _ ↦ hB.mul_self_eq_self i k₁
  · exact Finset.sum_eq_zero fun i _ ↦ hB.mul_eq_zero_of_ne i h

/-- Scaled assignment factor $L = B D^{-1/2} \in \mathbb{R}_+^{n \times K}$. -/
noncomputable def assignmentFactor [Fintype n] [Fintype K] [DecidableEq K]
    (B : Matrix n K ℝ) : Matrix n K ℝ := B * clusterInvSqrtDiag B
theorem assignmentFactor_def [Fintype n] [Fintype K] [DecidableEq K] (B : Matrix n K ℝ) :
    assignmentFactor B = B * clusterInvSqrtDiag B := by rfl
@[simp, grind =] theorem assignmentFactor_apply [Fintype n] [Fintype K] [DecidableEq K]
    (B : Matrix n K ℝ) (i : n) (k : K) :
    assignmentFactor B i k = B i k / Real.sqrt (clusterCard B k) := by
  unfold assignmentFactor clusterInvSqrtDiag; rw [mul_diagonal, div_eq_mul_inv]
/-- Entrywise non-negativity of $L = B D^{-1/2}$ whenever $B \ge 0$. -/
theorem isEntrywiseNonneg_assignmentFactor [Fintype n] [Fintype K] [DecidableEq K]
    {B : Matrix n K ℝ} (hB : B.IsEntrywiseNonneg) :
    (assignmentFactor B).IsEntrywiseNonneg := by
  rw [assignmentFactor_def, clusterInvSqrtDiag_def]
  exact hB.mul (Matrix.IsEntrywiseNonneg.diagonal fun _ ↦ inv_nonneg.mpr (Real.sqrt_nonneg _))
/-- For a binary assignment matrix $B$, $L = B D^{-1/2}$ is entrywise non-negative. -/
theorem IsBinaryAssignmentMatrix.isEntrywiseNonneg_assignmentFactor [Fintype n] [Fintype K]
    [DecidableEq K] {B : Matrix n K ℝ} (hB : IsBinaryAssignmentMatrix B) :
    (assignmentFactor B).IsEntrywiseNonneg :=
  Papers.arxiv_2607_24518.isEntrywiseNonneg_assignmentFactor hB.isEntrywiseNonneg
/-- Single-nonzero-per-row structure of $L = B D^{-1/2}$ when $n_k > 0$ (`L925`). -/
theorem IsBinaryAssignmentMatrix.assignmentFactor_row_unique_pos_and_ne_zero [Fintype n] [Fintype K]
    [DecidableEq K] {B : Matrix n K ℝ} (hB : IsBinaryAssignmentMatrix B)
    (hpos : ∀ k, 0 < clusterCard B k) (i : n) :
    (∃! k : K, 0 < assignmentFactor B i k) ∧ (∃! k : K, assignmentFactor B i k ≠ 0) := by
  obtain ⟨k₀, hk₀, hk₀_uniq⟩ := hB.2 i
  have hp : 0 < assignmentFactor B i k₀ := by
    rw [assignmentFactor_apply, hk₀]; exact div_pos zero_lt_one (Real.sqrt_pos.mpr (hpos k₀))
  have hu : ∀ k, 0 < assignmentFactor B i k → k = k₀ := fun k hk ↦ by
    rw [assignmentFactor_apply] at hk; rcases hB.1 i k with h0 | h1
    · rw [h0, zero_div] at hk; exact False.elim (lt_irrefl 0 hk)
    · exact hk₀_uniq k h1
  have hnn := Matrix.isEntrywiseNonneg_iff.mp hB.isEntrywiseNonneg_assignmentFactor
  exact ⟨⟨k₀, hp, hu⟩, ⟨k₀, ne_of_gt hp, fun k hk ↦ hu k (lt_of_le_of_ne (hnn i k) (Ne.symm hk))⟩⟩
/-- Orthonormality $L^\top L = I_K$ when $B$ is binary with non-empty clusters ($n_k > 0$). -/
theorem IsBinaryAssignmentMatrix.assignmentFactor_transpose_mul_self [Fintype n] [Fintype K]
    [DecidableEq K] {B : Matrix n K ℝ} (hB : IsBinaryAssignmentMatrix B)
    (hpos : ∀ k, 0 < clusterCard B k) : (assignmentFactor B)ᵀ * assignmentFactor B = 1 := by
  unfold assignmentFactor clusterInvSqrtDiag
  rw [transpose_mul, diagonal_transpose, Matrix.mul_assoc, ← Matrix.mul_assoc Bᵀ B,
    hB.transpose_mul_self_eq_clusterDiagMatrix, clusterDiagMatrix_def, diagonal_mul_diagonal,
    diagonal_mul_diagonal, ← diagonal_one]
  congr 1; funext k; rw [← mul_assoc, mul_right_comm, ← mul_inv,
    Real.mul_self_sqrt (le_of_lt (hpos k)), inv_mul_cancel₀ (ne_of_gt (hpos k))]
/-- Outer product identity $L L^\top = B D^{-1} B^\top$. -/
theorem IsBinaryAssignmentMatrix.assignmentFactor_mul_transpose_eq [Fintype n] [Fintype K]
    [DecidableEq K] {B : Matrix n K ℝ} (hB : IsBinaryAssignmentMatrix B) :
    assignmentFactor B * (assignmentFactor B)ᵀ = B * clusterInvDiag B * Bᵀ := by
  unfold assignmentFactor clusterInvSqrtDiag clusterInvDiag
  rw [transpose_mul, diagonal_transpose, Matrix.mul_assoc B, ← Matrix.mul_assoc (diagonal _),
    diagonal_mul_diagonal, ← Matrix.mul_assoc B]
  congr 3; funext k; rw [← mul_inv, Real.mul_self_sqrt (hB.clusterCard_nonneg k)]
/-- Symmetry and idempotency of the cluster projection $P = B D^{-1} B^\top = L L^\top$. -/
theorem IsBinaryAssignmentMatrix.clusterProj_symm_and_idempotent [Fintype n] [Fintype K]
    [DecidableEq K] {B : Matrix n K ℝ} (hB : IsBinaryAssignmentMatrix B)
    (hpos : ∀ k, 0 < clusterCard B k) : (B * clusterInvDiag B * Bᵀ).IsSymm ∧
      (B * clusterInvDiag B * Bᵀ) * (B * clusterInvDiag B * Bᵀ) = B * clusterInvDiag B * Bᵀ := by
  refine ⟨by rw [IsSymm, transpose_mul, transpose_mul, transpose_transpose, clusterInvDiag_def,
    diagonal_transpose, Matrix.mul_assoc], ?_⟩
  rw [← hB.assignmentFactor_mul_transpose_eq, Matrix.mul_assoc,
    ← Matrix.mul_assoc (assignmentFactor B)ᵀ, hB.assignmentFactor_transpose_mul_self hpos,
    Matrix.one_mul]
/-- Continuous-relaxation structural theorem (`L928`): disjoint row supports & unit columns. -/
theorem disjoint_row_support_of_nonneg_orthonormal [Fintype n] [DecidableEq K] {L : Matrix n K ℝ}
    (hL_nn : L.IsEntrywiseNonneg) (hL_orth : Lᵀ * L = 1) :
    (∀ (i : n) {k₁ k₂ : K}, k₁ ≠ k₂ → L i k₁ * L i k₂ = 0) ∧
      (∀ (i : n) {k₁ k₂ : K}, 0 < L i k₁ → 0 < L i k₂ → k₁ = k₂) ∧ ∀ k : K, ‖colLp L k‖ = 1 := by
  have hnn := Matrix.isEntrywiseNonneg_iff.mp hL_nn
  have hdisj : ∀ (i : n) {k₁ k₂ : K}, k₁ ≠ k₂ → L i k₁ * L i k₂ = 0 := fun i {k₁ k₂} hne ↦ by
    have h0 : ∑ r : n, L r k₁ * L r k₂ = 0 := by
      simpa [Matrix.mul_apply, hne] using congrFun (congrFun hL_orth k₁) k₂
    exact (Finset.sum_eq_zero_iff_of_nonneg fun r _ ↦ mul_nonneg (hnn r k₁) (hnn r k₂)).mp
      h0 i (Finset.mem_univ i)
  refine ⟨hdisj, fun i {_ _} hk₁ hk₂ ↦ by by_contra hne; linarith [hdisj i hne, mul_pos hk₁ hk₂],
    fun k ↦ ?_⟩
  have hsq : ‖colLp L k‖ ^ 2 = 1 := by
    rw [norm_colLp_sq]; simpa [Matrix.mul_apply, sq] using congrFun (congrFun hL_orth k) k
  nlinarith [norm_nonneg (colLp L k)]
/-- Continuous relaxation $\{L \mid L \ge 0 \wedge L^\top L = I_K\}$ contains $L = B D^{-1/2}$. -/
theorem assignmentFactor_family_subset_nonneg_orthonormal [Fintype n] [Fintype K] [DecidableEq K] :
    {L : Matrix n K ℝ |
      ∃ B, IsBinaryAssignmentMatrix B ∧ (∀ k, 0 < clusterCard B k) ∧ L = assignmentFactor B} ⊆
      {L : Matrix n K ℝ | L.IsEntrywiseNonneg ∧ Lᵀ * L = 1} := fun _ ⟨_, hB, hpos, hL⟩ ↦
  hL ▸ ⟨hB.isEntrywiseNonneg_assignmentFactor, hB.assignmentFactor_transpose_mul_self hpos⟩

/-! ## 2. Theorem 6.1: Euclidean K-Means as Orthogonality-Constrained SymNMF -/

/-- Euclidean K-means objective $J_K(X, M, B) = \sum_k \sum_i B_{ik} \|x_i - m_k\|_2^2$. -/
noncomputable def kmeansSumObj [Fintype m] [Fintype n] [Fintype K]
    (X : Matrix m n ℝ) (M : Matrix m K ℝ) (B : Matrix n K ℝ) : ℝ :=
  ∑ k : K, ∑ i : n, B i k * ‖colLp X i - colLp M k‖ ^ 2
theorem kmeansSumObj_def [Fintype m] [Fintype n] [Fintype K]
    (X : Matrix m n ℝ) (M : Matrix m K ℝ) (B : Matrix n K ℝ) :
    kmeansSumObj X M B = ∑ k : K, ∑ i : n, B i k * ‖colLp X i - colLp M k‖ ^ 2 := by rfl
/-- Exact bridge to `PaperLib.Statistics.Clustering.KMeans` (`partitionWCSS`). -/
theorem kmeansSumObj_assignmentMatrix_eq_partitionWCSS [Fintype m] [Fintype n] [Fintype K]
    [DecidableEq K] (X : Matrix m n ℝ) (M : Matrix m K ℝ) (assign : n → K) :
    kmeansSumObj X M (assignmentMatrix assign) =
      partitionWCSS Finset.univ (voronoiCluster Finset.univ assign) (colLp X) (colLp M) := by
  rw [kmeansSumObj_def, partitionWCSS_apply]; refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [clusterWCSS_apply, voronoiCluster_apply, Finset.sum_filter]
  exact Finset.sum_congr rfl fun i _ ↦ by simp [assignmentMatrix_apply]
/-- Appendix A (`L1120–1121`): $J_K(X, M, B) = \|X - M B^\top\|_F^2$ for binary $B$. -/
theorem IsBinaryAssignmentMatrix.kmeansSumObj_eq_norm_sub_sq [Fintype m] [Fintype n] [Fintype K]
    (X : Matrix m n ℝ) (M : Matrix m K ℝ) {B : Matrix n K ℝ}
    (hB : IsBinaryAssignmentMatrix B) : kmeansSumObj X M B = ‖X - M * Bᵀ‖ ^ 2 := by
  rw [kmeansSumObj_def, frobeniusNormSq_eq_sum_sq]
  simp_rw [norm_colLp_sub_colLp_sq, Finset.mul_sum]
  have hrow : ∀ (r : m) (i : n),
      ((X - M * Bᵀ) r i) ^ 2 = ∑ k : K, B i k * (X r i - M r k) ^ 2 := fun r i ↦ by
    have hmul : (M * Bᵀ) r i = ∑ k : K, B i k * M r k := by
      simp only [Matrix.mul_apply, Matrix.transpose_apply]
      exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    rw [Matrix.sub_apply, hmul]; exact hB.sub_row_sum_mul_sq (X r i) (fun k ↦ M r k) i
  simp_rw [hrow]
  rw [Finset.sum_comm, Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm, Finset.sum_comm]

/-- Optimal cluster centroid matrix $M^*(B) = X B D^{-1} \in \mathbb{R}^{m \times K}$. -/
noncomputable def optimalCentroidMatrix [Fintype n] [Fintype K] [DecidableEq K]
    (X : Matrix m n ℝ) (B : Matrix n K ℝ) : Matrix m K ℝ := X * B * clusterInvDiag B
theorem optimalCentroidMatrix_def [Fintype n] [Fintype K] [DecidableEq K]
    (X : Matrix m n ℝ) (B : Matrix n K ℝ) :
    optimalCentroidMatrix X B = X * B * clusterInvDiag B := by rfl
@[simp, grind =] theorem optimalCentroidMatrix_apply [Fintype n] [Fintype K] [DecidableEq K]
    (X : Matrix m n ℝ) (B : Matrix n K ℝ) (r : m) (k : K) :
    optimalCentroidMatrix X B r k = (∑ i : n, X r i * B i k) / clusterCard B k := by
  unfold optimalCentroidMatrix clusterInvDiag; rw [mul_diagonal, Matrix.mul_apply, div_eq_mul_inv]
/-- On nonempty Voronoi clusters, column $k$ of `optimalCentroidMatrix` equals `Finset.centroid`. -/
theorem colLp_optimalCentroidMatrix_assignmentMatrix_eq_centroid [Fintype n] [Fintype K]
    [DecidableEq K] (X : Matrix m n ℝ) (assign : n → K) {k : K}
    (hk : (voronoiCluster Finset.univ assign k).Nonempty) :
    colLp (optimalCentroidMatrix X (assignmentMatrix assign)) k =
      (voronoiCluster Finset.univ assign k).centroid ℝ (colLp X) := by
  let s := voronoiCluster Finset.univ assign k
  have hc := s.centroid_vsub_eq_smul_sum_vsub ℝ (p := colLp X) hk (0 : EuclideanSpace ℝ m)
  simp only [vsub_eq_sub, sub_zero] at hc; rw [hc]; ext r
  let ev : EuclideanSpace ℝ m →+ ℝ :=
    { toFun := fun v ↦ v r, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
  rw [colLp_apply, optimalCentroidMatrix_apply, clusterCard_assignmentMatrix, PiLp.smul_apply,
    smul_eq_mul, show (∑ i ∈ s, colLp X i) r = ∑ i ∈ s, X r i from map_sum ev (colLp X) s,
    div_eq_inv_mul]
  congr 1; simp [s, voronoiCluster_apply, assignmentMatrix_apply, Finset.sum_filter]

/-- Profile Euclidean K-means objective $J_K(X, B) = \|X - M^*(B) B^\top\|_F^2$. -/
noncomputable def kmeansObj [Fintype m] [Fintype n] [Fintype K] [DecidableEq K]
    (X : Matrix m n ℝ) (B : Matrix n K ℝ) : ℝ := ‖X - optimalCentroidMatrix X B * Bᵀ‖ ^ 2
theorem kmeansObj_def [Fintype m] [Fintype n] [Fintype K] [DecidableEq K]
    (X : Matrix m n ℝ) (B : Matrix n K ℝ) :
    kmeansObj X B = ‖X - optimalCentroidMatrix X B * Bᵀ‖ ^ 2 := by rfl
/-- Non-negativity of the Euclidean K-means objective $J_K(X, B)$. -/
theorem kmeansObj_nonneg [Fintype m] [Fintype n] [Fintype K] [DecidableEq K]
    (X : Matrix m n ℝ) (B : Matrix n K ℝ) : 0 ≤ kmeansObj X B := sq_nonneg _
/-- Orthogonal centroid decomposition (`n_k > 0`) around $M^*(B) = X B D^{-1}$. -/
theorem IsBinaryAssignmentMatrix.norm_sub_mul_transpose_sq_eq_kmeansObj_add [Fintype m] [Fintype n]
    [Fintype K] [DecidableEq K] (X : Matrix m n ℝ) (M : Matrix m K ℝ) {B : Matrix n K ℝ}
    (hB : IsBinaryAssignmentMatrix B) (hpos : ∀ k, 0 < clusterCard B k) :
    ‖X - M * Bᵀ‖ ^ 2 = kmeansObj X B + ‖(M - optimalCentroidMatrix X B) * Bᵀ‖ ^ 2 := by
  let M_star := optimalCentroidMatrix X B; let R := X - M_star * Bᵀ
  have hsplit : X - M * Bᵀ = R - (M - M_star) * Bᵀ := by dsimp [R]; rw [Matrix.sub_mul]; abel
  have hID : clusterInvDiag B * clusterDiagMatrix B = 1 := by
    unfold clusterInvDiag clusterDiagMatrix; rw [diagonal_mul_diagonal, ← diagonal_one]
    congr 1; funext k; exact inv_mul_cancel₀ (ne_of_gt (hpos k))
  have hRB : R * B = 0 := by
    dsimp [R, M_star, optimalCentroidMatrix]
    rw [Matrix.sub_mul, Matrix.mul_assoc (X * B * clusterInvDiag B) Bᵀ B,
      hB.transpose_mul_self_eq_clusterDiagMatrix, Matrix.mul_assoc (X * B), hID, Matrix.mul_one,
      sub_self]
  rw [kmeansObj_def, hsplit, frobeniusNormSq_sub, ← Matrix.mul_assoc Rᵀ,
    trace_mul_cycle Rᵀ (M - M_star) Bᵀ, ← transpose_mul, hRB, transpose_zero, Matrix.zero_mul,
    trace_zero]; ring
/-- Unique global optimality of $M = M^*(B)$ for fixed $B$ with non-empty clusters ($n_k > 0$). -/
theorem IsBinaryAssignmentMatrix.kmeansObj_le_kmeansSumObj_and_eq_iff [Fintype m] [Fintype n]
    [Fintype K] [DecidableEq K] (X : Matrix m n ℝ) (M : Matrix m K ℝ) {B : Matrix n K ℝ}
    (hB : IsBinaryAssignmentMatrix B) (hpos : ∀ k, 0 < clusterCard B k) :
    (‖(M - optimalCentroidMatrix X B) * Bᵀ‖ = 0 ↔ M = optimalCentroidMatrix X B) ∧
      kmeansObj X B ≤ kmeansSumObj X M B ∧
      (kmeansSumObj X M B = kmeansObj X B ↔ M = optimalCentroidMatrix X B) := by
  have hDI : clusterDiagMatrix B * clusterInvDiag B = 1 := by
    unfold clusterDiagMatrix clusterInvDiag; rw [diagonal_mul_diagonal, ← diagonal_one]
    congr 1; funext k; exact mul_inv_cancel₀ (ne_of_gt (hpos k))
  have h0 : ‖(M - optimalCentroidMatrix X B) * Bᵀ‖ = 0 ↔ M = optimalCentroidMatrix X B := by
    rw [norm_eq_zero]
    refine ⟨fun hz ↦ sub_eq_zero.mp ?_, fun hz ↦ by rw [hz, sub_self, Matrix.zero_mul]⟩
    calc M - optimalCentroidMatrix X B
        = (M - optimalCentroidMatrix X B) * (clusterDiagMatrix B * clusterInvDiag B) := by
          rw [hDI, Matrix.mul_one]
      _ = (((M - optimalCentroidMatrix X B) * Bᵀ) * B) * clusterInvDiag B := by
          rw [← hB.transpose_mul_self_eq_clusterDiagMatrix]; simp [Matrix.mul_assoc]
      _ = 0 := by rw [hz, Matrix.zero_mul, Matrix.zero_mul]
  rw [hB.kmeansSumObj_eq_norm_sub_sq, hB.norm_sub_mul_transpose_sq_eq_kmeansObj_add X M hpos]
  exact ⟨h0, by linarith [sq_nonneg ‖(M - optimalCentroidMatrix X B) * Bᵀ‖],
    by rw [add_eq_left, sq_eq_zero_iff, h0]⟩

/-- Appendix A (`L1122–1125`): projection and trace reductions of $J_K(X, B)$. -/
theorem IsBinaryAssignmentMatrix.kmeansObj_projection_trace_chain [Fintype m] [Fintype n]
    [Fintype K] [DecidableEq n] [DecidableEq K] (X : Matrix m n ℝ) {B : Matrix n K ℝ}
    (hB : IsBinaryAssignmentMatrix B) (hpos : ∀ k, 0 < clusterCard B k) :
    kmeansObj X B = ‖X * (1 - B * clusterInvDiag B * Bᵀ)‖ ^ 2 ∧
      ‖X * (1 - B * clusterInvDiag B * Bᵀ)‖ ^ 2 =
        ((1 - B * clusterInvDiag B * Bᵀ)ᵀ * (Xᵀ * X) * (1 - B * clusterInvDiag B * Bᵀ)).trace ∧
      ((1 - B * clusterInvDiag B * Bᵀ)ᵀ * (Xᵀ * X) * (1 - B * clusterInvDiag B * Bᵀ)).trace =
        ((1 - B * clusterInvDiag B * Bᵀ) * (Xᵀ * X)).trace := by
  let P : Matrix n n ℝ := B * clusterInvDiag B * Bᵀ
  obtain ⟨hPs, hPi⟩ := hB.clusterProj_symm_and_idempotent hpos
  have hQs : (1 - P)ᵀ = 1 - P := by rw [transpose_sub, transpose_one, hPs.eq]
  have hQi : (1 - P) * (1 - P) = 1 - P := by
    rw [sub_mul, one_mul, mul_sub, mul_one]
    change (1 - P) - (P - P * P) = 1 - P; rw [hPi, sub_self, sub_zero]
  refine ⟨by rw [kmeansObj_def, optimalCentroidMatrix_def]; congr 1
             rw [Matrix.mul_sub, Matrix.mul_one]; simp [Matrix.mul_assoc],
    by rw [frobeniusNormSq_eq_trace_transpose_mul (X * (1 - P)), transpose_mul]
       simp only [P, Matrix.mul_assoc],
    by rw [hQs, trace_mul_comm ((1 - P) * (Xᵀ * X)) (1 - P),
         ← Matrix.mul_assoc (1 - P) (1 - P) (Xᵀ * X), hQi]⟩
/-- Trace form (`L1126–1131`): $J_K = \mathrm{tr}(X^\top X) - \mathrm{tr}(L^\top X^\top X L)$. -/
theorem IsBinaryAssignmentMatrix.kmeansObj_eq_trace_sub [Fintype m] [Fintype n] [Fintype K]
    [DecidableEq K] (X : Matrix m n ℝ) {B : Matrix n K ℝ}
    (hB : IsBinaryAssignmentMatrix B) (hpos : ∀ k, 0 < clusterCard B k) :
    kmeansObj X B =
      (Xᵀ * X).trace - ((assignmentFactor B)ᵀ * (Xᵀ * X) * assignmentFactor B).trace := by
  classical
  obtain ⟨h1, h2, h3⟩ := hB.kmeansObj_projection_trace_chain X hpos
  rw [h1, h2, h3, sub_mul, one_mul, trace_sub, ← hB.assignmentFactor_mul_transpose_eq]; congr 1
  rw [Matrix.mul_assoc (assignmentFactor B) (assignmentFactor B)ᵀ (Xᵀ * X),
    trace_mul_comm (assignmentFactor B), ← Matrix.mul_assoc]
/-- Orthonormal-column SymNMF identity (`L1135–1136`). -/
theorem symnmfLoss_of_orthonormal_cols [Fintype n] [Fintype K] [DecidableEq K]
    (S : Matrix n n ℝ) {L : Matrix n K ℝ} (hL : Lᵀ * L = 1) :
    symnmfLoss S L = ‖S‖ ^ 2 - 2 * (Lᵀ * S * L).trace + (Fintype.card K : ℝ) := by
  rw [symnmfLoss_eq_trace_identity, hL, frobeniusNormSq_eq_trace_transpose_mul (1 : Matrix K K ℝ),
    Matrix.transpose_one, Matrix.mul_one, Matrix.trace_one]
/-- Exact affine link (`L1131–1136`) between SymNMF on $X^\top X$ and $J_K(X, B)$. -/
theorem IsBinaryAssignmentMatrix.symnmfLoss_gram_assignmentFactor [Fintype m] [Fintype n]
    [Fintype K] [DecidableEq K] (X : Matrix m n ℝ) {B : Matrix n K ℝ}
    (hB : IsBinaryAssignmentMatrix B) (hpos : ∀ k, 0 < clusterCard B k) :
    symnmfLoss (Xᵀ * X) (assignmentFactor B) =
      ‖Xᵀ * X‖ ^ 2 + (Fintype.card K : ℝ) - 2 * (Xᵀ * X).trace + 2 * kmeansObj X B := by
  rw [symnmfLoss_of_orthonormal_cols (Xᵀ * X) (hB.assignmentFactor_transpose_mul_self hpos),
    hB.kmeansObj_eq_trace_sub X hpos]; ring
/-- Theorem 6.1 (`\label{thm:snmf_kmeans}`, pairwise comparison). -/
theorem thm_snmf_kmeans_iff [Fintype m] [Fintype n] [Fintype K] [DecidableEq K] (X : Matrix m n ℝ)
    {B₁ B₂ : Matrix n K ℝ} (hB₁ : IsBinaryAssignmentMatrix B₁) (hpos₁ : ∀ k, 0 < clusterCard B₁ k)
    (hB₂ : IsBinaryAssignmentMatrix B₂) (hpos₂ : ∀ k, 0 < clusterCard B₂ k) :
    kmeansObj X B₁ ≤ kmeansObj X B₂ ↔
      symnmfLoss (Xᵀ * X) (assignmentFactor B₁) ≤ symnmfLoss (Xᵀ * X) (assignmentFactor B₂) := by
  rw [hB₁.symnmfLoss_gram_assignmentFactor X hpos₁, hB₂.symnmfLoss_gram_assignmentFactor X hpos₂]
  constructor <;> intro h <;> linarith
/-- Theorem 6.1 (`\label{thm:snmf_kmeans}`, joint $(B, M)$ global-argmin equivalence). -/
theorem thm_snmf_kmeans_joint_argmin_iff [Fintype m] [Fintype n] [Fintype K] [DecidableEq K]
    (X : Matrix m n ℝ) {B_star : Matrix n K ℝ} (M_star : Matrix m K ℝ)
    (hB_star : IsBinaryAssignmentMatrix B_star) (hpos_star : ∀ k, 0 < clusterCard B_star k) :
    (∀ (B : Matrix n K ℝ) (M : Matrix m K ℝ),
      IsBinaryAssignmentMatrix B → (∀ k, 0 < clusterCard B k) →
        kmeansSumObj X M_star B_star ≤ kmeansSumObj X M B) ↔
      M_star = optimalCentroidMatrix X B_star ∧
        ∀ L ∈ {L : Matrix n K ℝ |
          ∃ B, IsBinaryAssignmentMatrix B ∧ (∀ k, 0 < clusterCard B k) ∧ L = assignmentFactor B},
          symnmfLoss (Xᵀ * X) (assignmentFactor B_star) ≤ symnmfLoss (Xᵀ * X) L := by
  have hopt : ∀ {B : Matrix n K ℝ}, IsBinaryAssignmentMatrix B →
      kmeansSumObj X (optimalCentroidMatrix X B) B = kmeansObj X B :=
    fun {B} hB ↦ hB.kmeansSumObj_eq_norm_sub_sq X (optimalCentroidMatrix X B)
  constructor
  · intro hmin
    obtain ⟨_, hle_s, heq_iff⟩ := hB_star.kmeansObj_le_kmeansSumObj_and_eq_iff X M_star hpos_star
    have hM : M_star = optimalCentroidMatrix X B_star := heq_iff.mp (le_antisymm
      (by rw [← hopt hB_star]; exact hmin B_star _ hB_star hpos_star) hle_s)
    refine ⟨hM, fun L ⟨B, hB, hpos, hL⟩ ↦
      hL ▸ (thm_snmf_kmeans_iff X hB_star hpos_star hB hpos).mp ?_⟩
    rw [← hopt hB_star, ← hM, ← hopt hB]; exact hmin B _ hB hpos
  · rintro ⟨rfl, hLmin⟩ B M hB hpos; rw [hopt hB_star]
    exact ((thm_snmf_kmeans_iff X hB_star hpos_star hB hpos).mpr
      (hLmin (assignmentFactor B) ⟨B, hB, hpos, rfl⟩)).trans
      (hB.kmeansObj_le_kmeansSumObj_and_eq_iff X M hpos).2.1

/-! ## 3. Theorem 6.2: Spherical K-Means vs. Orthogonally-Constrained SymNMF -/

/-- Unnormalized cluster sum vector $s_k = \sum_{i=1}^n B_{ik} \tilde{x}_i$. -/
noncomputable def clusterSumLp [Fintype n] (X : Matrix m n ℝ) (B : Matrix n K ℝ) (k : K) :
    EuclideanSpace ℝ m := ∑ i : n, B i k • colLp X i
theorem clusterSumLp_def [Fintype n] (X : Matrix m n ℝ) (B : Matrix n K ℝ) (k : K) :
    clusterSumLp X B k = ∑ i : n, B i k • colLp X i := by rfl
@[simp, grind =] theorem clusterSumLp_apply [Fintype n] (X : Matrix m n ℝ) (B : Matrix n K ℝ)
    (k : K) (r : m) : clusterSumLp X B k r = ∑ i : n, B i k * X r i := by
  let ev : EuclideanSpace ℝ m →+ ℝ :=
    { toFun := fun v ↦ v r, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
  rw [clusterSumLp_def]
  exact (map_sum ev (fun i : n ↦ B i k • colLp X i) Finset.univ).trans
    (Finset.sum_congr rfl fun i _ ↦ by change (B i k • colLp X i) r = B i k * X r i; simp)
/-- Entry $(r, k)$ of $X B$ coincides with coordinate $r$ of `clusterSumLp X B k`. -/
theorem mul_apply_eq_clusterSumLp [Fintype n] (X : Matrix m n ℝ) (B : Matrix n K ℝ)
    (r : m) (k : K) : (X * B) r k = clusterSumLp X B k r := by
  simp only [Matrix.mul_apply, clusterSumLp_apply]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

/-- Joint spherical K-means angular dissimilarity (`L934`). -/
noncomputable def sphericalKmeansJointObj [Fintype m] [Fintype n] [Fintype K]
    (X : Matrix m n ℝ) (B : Matrix n K ℝ) (c : K → EuclideanSpace ℝ m) : ℝ :=
  ∑ k : K, ∑ i : n, B i k * (1 - ⟪colLp X i, c k⟫_ℝ)
theorem sphericalKmeansJointObj_def [Fintype m] [Fintype n] [Fintype K]
    (X : Matrix m n ℝ) (B : Matrix n K ℝ) (c : K → EuclideanSpace ℝ m) :
    sphericalKmeansJointObj X B c = ∑ k : K, ∑ i : n, B i k * (1 - ⟪colLp X i, c k⟫_ℝ) := by rfl
/-- Linear reduction and Cauchy–Schwarz lower bound for `sphericalKmeansJointObj`. -/
theorem IsBinaryAssignmentMatrix.sphericalKmeansJointObj_eq_and_le [Fintype m] [Fintype n]
    [Fintype K] (X : Matrix m n ℝ) {B : Matrix n K ℝ} (hB : IsBinaryAssignmentMatrix B)
    (c : K → EuclideanSpace ℝ m) : sphericalKmeansJointObj X B c =
        (Fintype.card n : ℝ) - ∑ k : K, ⟪clusterSumLp X B k, c k⟫_ℝ ∧
      ((∀ k : K, ‖c k‖ = 1) →
        (Fintype.card n : ℝ) - ∑ k : K, ‖clusterSumLp X B k‖ ≤ sphericalKmeansJointObj X B c) := by
  have heq : sphericalKmeansJointObj X B c =
      (Fintype.card n : ℝ) - ∑ k : K, ⟪clusterSumLp X B k, c k⟫_ℝ := by
    rw [sphericalKmeansJointObj_def, ← (show (∑ k : K, ∑ i : n, B i k) = (Fintype.card n : ℝ) from
      hB.sum_clusterCard_eq_card), ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [clusterSumLp_def, sum_inner, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by rw [real_inner_smul_left]; ring
  refine ⟨heq, fun hc ↦ ?_⟩; rw [heq]
  linarith [show ∑ k : K, ⟪clusterSumLp X B k, c k⟫_ℝ ≤ ∑ k : K, ‖clusterSumLp X B k‖ from
    Finset.sum_le_sum fun k _ ↦ by simpa [hc k] using real_inner_le_norm (clusterSumLp X B k) (c k)]

/-- Unit-sphere centroid family replacing zero cluster sums $s_k = 0$ by a unit vector $u_0$. -/
noncomputable def unitSphericalCentroid [Fintype m] [Fintype n]
    (X : Matrix m n ℝ) (B : Matrix n K ℝ) (u₀ : EuclideanSpace ℝ m) (k : K) : EuclideanSpace ℝ m :=
  if clusterSumLp X B k = 0 then u₀ else ‖clusterSumLp X B k‖⁻¹ • clusterSumLp X B k
theorem unitSphericalCentroid_def [Fintype m] [Fintype n]
    (X : Matrix m n ℝ) (B : Matrix n K ℝ) (u₀ : EuclideanSpace ℝ m) (k : K) :
    unitSphericalCentroid X B u₀ k =
      if clusterSumLp X B k = 0 then u₀ else ‖clusterSumLp X B k‖⁻¹ • clusterSumLp X B k := by rfl
private theorem norm_inv_smul_eq_one [Fintype m] {v : EuclideanSpace ℝ m} (hv : v ≠ 0) :
    ‖‖v‖⁻¹ • v‖ = 1 := by
  rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]
private theorem inner_inv_norm_smul_self [Fintype m] (v : EuclideanSpace ℝ m) :
    ⟪v, ‖v‖⁻¹ • v⟫_ℝ = ‖v‖ := by
  rw [real_inner_smul_right, real_inner_self_eq_norm_sq]
  by_cases h : ‖v‖ = 0 <;> [simp [h]; rw [sq, inv_mul_cancel_left₀ h]]
/-- Whenever $\|u_0\|_2 = 1$, `unitSphericalCentroid X B u₀` attains $n - \sum_k \|s_k\|_2$. -/
theorem IsBinaryAssignmentMatrix.unitSphericalCentroid_unit_and_attains [Fintype m] [Fintype n]
    [Fintype K] (X : Matrix m n ℝ) {B : Matrix n K ℝ} (hB : IsBinaryAssignmentMatrix B)
    {u₀ : EuclideanSpace ℝ m} (hu₀ : ‖u₀‖ = 1) :
    (∀ k : K, ‖unitSphericalCentroid X B u₀ k‖ = 1) ∧
      sphericalKmeansJointObj X B (unitSphericalCentroid X B u₀) =
        (Fintype.card n : ℝ) - ∑ k : K, ‖clusterSumLp X B k‖ := by
  refine ⟨fun k ↦ by rw [unitSphericalCentroid_def]; split_ifs with hs <;>
    [exact hu₀; exact norm_inv_smul_eq_one hs], ?_⟩
  rw [(hB.sphericalKmeansJointObj_eq_and_le X _).1]; congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_; rw [unitSphericalCentroid_def]
  split_ifs with hs <;> [simp [hs]; exact inner_inv_norm_smul_self _]
/-- Whenever `m` is nonempty, unit centroids exist attaining $n - \sum_{k=1}^K \|s_k\|_2$. -/
theorem IsBinaryAssignmentMatrix.exists_unit_centroids_attaining_sphericalKmeansJointObj
    [Fintype m] [Nonempty m] [Fintype n] [Fintype K] (X : Matrix m n ℝ) {B : Matrix n K ℝ}
    (hB : IsBinaryAssignmentMatrix B) : ∃ c : K → EuclideanSpace ℝ m, (∀ k : K, ‖c k‖ = 1) ∧
      sphericalKmeansJointObj X B c = (Fintype.card n : ℝ) - ∑ k : K, ‖clusterSumLp X B k‖ := by
  classical
  obtain ⟨r₀⟩ := ‹Nonempty m›
  let u₀ : EuclideanSpace ℝ m := WithLp.toLp 2 (fun r ↦ if r = r₀ then 1 else 0)
  have hu₀ : ‖u₀‖ = 1 := by
    have hsq : ‖u₀‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ by positivity),
        Finset.sum_eq_single r₀] <;> simp [u₀]
    nlinarith [norm_nonneg u₀]
  exact ⟨unitSphericalCentroid X B u₀, hB.unitSphericalCentroid_unit_and_attains X hu₀⟩

/-- Spherical centroid $\tilde{c}_k = s_k / \|s_k\|_2$ on `EuclideanSpace ℝ m`. -/
noncomputable def sphericalCentroid [Fintype m] [Fintype n] (X : Matrix m n ℝ) (B : Matrix n K ℝ)
    (k : K) : EuclideanSpace ℝ m := ‖clusterSumLp X B k‖⁻¹ • clusterSumLp X B k
theorem sphericalCentroid_def [Fintype m] [Fintype n] (X : Matrix m n ℝ) (B : Matrix n K ℝ)
    (k : K) : sphericalCentroid X B k = ‖clusterSumLp X B k‖⁻¹ • clusterSumLp X B k := by rfl
@[simp, grind =] theorem sphericalCentroid_apply [Fintype m] [Fintype n] (X : Matrix m n ℝ)
    (B : Matrix n K ℝ) (k : K) (r : m) :
    sphericalCentroid X B k r = clusterSumLp X B k r / ‖clusterSumLp X B k‖ := by
  rw [sphericalCentroid_def, PiLp.smul_apply, smul_eq_mul, div_eq_inv_mul]
/-- Whenever $s_k \ne 0$, the spherical centroid $\tilde{c}_k$ has unit Euclidean norm. -/
theorem norm_sphericalCentroid_eq_one [Fintype m] [Fintype n] {X : Matrix m n ℝ}
    {B : Matrix n K ℝ} {k : K} (hs : clusterSumLp X B k ≠ 0) :
    ‖sphericalCentroid X B k‖ = 1 := by rw [sphericalCentroid_def]; exact norm_inv_smul_eq_one hs
/-- Non-vanishing cluster sums ($s_k \ne 0$) on entrywise non-negative unit-column data. -/
theorem clusterSumLp_ne_zero_of_isEntrywiseNonneg_of_unit_cols [Fintype m] [Fintype n]
    {X : Matrix m n ℝ} (hX_nn : X.IsEntrywiseNonneg) (hX_unit : ∀ i : n, ‖colLp X i‖ = 1)
    {B : Matrix n K ℝ} (hB_nn : B.IsEntrywiseNonneg) {k : K} (hpos : 0 < clusterCard B k) :
    clusterSumLp X B k ≠ 0 := by
  have hX := Matrix.isEntrywiseNonneg_iff.mp hX_nn
  have hB := Matrix.isEntrywiseNonneg_iff.mp hB_nn
  obtain ⟨i₀, hi₀⟩ : ∃ i₀ : n, 0 < B i₀ k := by
    by_contra h; push Not at h
    linarith [show clusterCard B k ≤ 0 from Finset.sum_nonpos fun i _ ↦ h i]
  obtain ⟨r₀, hr₀⟩ : ∃ r₀ : m, 0 < X r₀ i₀ := by
    by_contra h; push Not at h
    have h0 : ∀ r : m, X r i₀ = 0 := fun r ↦ le_antisymm (h r) (hX r i₀)
    have h1 : ‖colLp X i₀‖ ^ 2 = 1 := by rw [hX_unit i₀, one_pow]
    rw [norm_colLp_sq] at h1; simp [h0] at h1
  intro hzero; have hcoord : clusterSumLp X B k r₀ = 0 := by rw [hzero]; rfl
  rw [clusterSumLp_apply] at hcoord
  have hle := Finset.single_le_sum (f := fun i : n ↦ B i k * X r₀ i)
    (fun i _ ↦ mul_nonneg (hB i k) (hX r₀ i)) (Finset.mem_univ i₀)
  linarith [hle, mul_pos hi₀ hr₀]

/-- Profile spherical K-means objective $S_K(\tilde{X}, B) = S_K(\tilde{X}, B, \tilde{c}(B))$. -/
noncomputable def sphericalKmeansObj [Fintype m] [Fintype n] [Fintype K]
    (X : Matrix m n ℝ) (B : Matrix n K ℝ) : ℝ := sphericalKmeansJointObj X B (sphericalCentroid X B)
theorem sphericalKmeansObj_def [Fintype m] [Fintype n] [Fintype K]
    (X : Matrix m n ℝ) (B : Matrix n K ℝ) :
    sphericalKmeansObj X B = sphericalKmeansJointObj X B (sphericalCentroid X B) := by rfl
/-- Appendix A (`L1144–1146`): $S_K(\tilde{X}, B) = n - \sum_{k=1}^K \|s_k\|_2$ for binary $B$. -/
theorem IsBinaryAssignmentMatrix.sphericalKmeansObj_eq_card_sub_sum_norm [Fintype m] [Fintype n]
    [Fintype K] (X : Matrix m n ℝ) {B : Matrix n K ℝ} (hB : IsBinaryAssignmentMatrix B) :
    sphericalKmeansObj X B = (Fintype.card n : ℝ) - ∑ k : K, ‖clusterSumLp X B k‖ := by
  rw [sphericalKmeansObj_def, (hB.sphericalKmeansJointObj_eq_and_le X _).1]; congr 1
  exact Finset.sum_congr rfl fun k _ ↦ by
    rw [sphericalCentroid_def]; exact inner_inv_norm_smul_self (clusterSumLp X B k)
private theorem inner_eq_norm_iff_of_unit [Fintype m] (s c : EuclideanSpace ℝ m) (hc : ‖c‖ = 1) :
    ⟪s, c⟫_ℝ = ‖s‖ ↔ (s ≠ 0 → c = ‖s‖⁻¹ • s) := by
  refine ⟨fun heq hs ↦ ?_, fun h ↦ ?_⟩
  · have hdiff : ‖s - ‖s‖ • c‖ ^ 2 = 0 := by
      rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, abs_norm, hc, mul_one,
        real_inner_smul_right, heq]; ring
    have h := congrArg (fun v : EuclideanSpace ℝ m ↦ ‖s‖⁻¹ • v)
      (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hdiff)))
    rwa [smul_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hs), one_smul, eq_comm] at h
  · by_cases hs : s = 0 <;> [simp [hs]; (rw [h hs]; exact inner_inv_norm_smul_self s)]
/-- Theorem 6.2 Part (1) (`\label{thm:snmf_spkmeans}`, joint $(B, c)$ global-argmin equivalence). -/
theorem thm_snmf_spkmeans_part1_joint_iff [Fintype m] [Nonempty m] [Fintype n] [Fintype K]
    (X : Matrix m n ℝ) {B_star : Matrix n K ℝ} {c_star : K → EuclideanSpace ℝ m}
    (hB_star : IsBinaryAssignmentMatrix B_star) (hc_star : ∀ k : K, ‖c_star k‖ = 1) :
    (∀ (B : Matrix n K ℝ) (c : K → EuclideanSpace ℝ m),
      IsBinaryAssignmentMatrix B → (∀ k : K, ‖c k‖ = 1) →
        sphericalKmeansJointObj X B_star c_star ≤ sphericalKmeansJointObj X B c) ↔
      (∀ k : K, clusterSumLp X B_star k ≠ 0 → c_star k = sphericalCentroid X B_star k) ∧
        ∀ B : Matrix n K ℝ, IsBinaryAssignmentMatrix B →
          ∑ k : K, ‖clusterSumLp X B k‖ ≤ ∑ k : K, ‖clusterSumLp X B_star k‖ := by
  constructor
  · intro hmin
    obtain ⟨c₀, hc₀_u, hc₀_eq⟩ :=
      hB_star.exists_unit_centroids_attaining_sphericalKmeansJointObj X
    obtain ⟨hexp, hge_fn⟩ := hB_star.sphericalKmeansJointObj_eq_and_le X c_star
    have hsum_eq : ∑ k : K, (‖clusterSumLp X B_star k‖ - ⟪clusterSumLp X B_star k, c_star k⟫_ℝ) =
        0 := by rw [Finset.sum_sub_distrib]; linarith [hmin B_star c₀ hB_star hc₀_u, hge_fn hc_star]
    have hnn : ∀ k : K, 0 ≤ ‖clusterSumLp X B_star k‖ - ⟪clusterSumLp X B_star k, c_star k⟫_ℝ :=
      fun k ↦ by
        have hcs := real_inner_le_norm (clusterSumLp X B_star k) (c_star k)
        rw [hc_star k, mul_one] at hcs; linarith
    refine ⟨fun k hs ↦ ?_, fun B hB ↦ ?_⟩
    · have hk := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ hnn j).mp hsum_eq k (Finset.mem_univ _)
      rw [sphericalCentroid_def]
      exact (inner_eq_norm_iff_of_unit _ _ (hc_star k)).mp (by linarith) hs
    · obtain ⟨cB, hcB_u, hcB_eq⟩ := hB.exists_unit_centroids_attaining_sphericalKmeansJointObj X
      linarith [hmin B cB hB hcB_u, hge_fn hc_star]
  · rintro ⟨hc_opt, hBmax⟩ B c hB hc
    have hatt : sphericalKmeansJointObj X B_star c_star =
        (Fintype.card n : ℝ) - ∑ k : K, ‖clusterSumLp X B_star k‖ := by
      rw [(hB_star.sphericalKmeansJointObj_eq_and_le X c_star).1]; congr 1
      exact Finset.sum_congr rfl fun k _ ↦ (inner_eq_norm_iff_of_unit _ _ (hc_star k)).mpr
        fun hs ↦ by rw [← sphericalCentroid_def]; exact hc_opt k hs
    linarith [(hB.sphericalKmeansJointObj_eq_and_le X c).2 hc, hBmax B hB]
/-- Theorem 6.2 Part (1) (`\label{thm:snmf_spkmeans}`, profile comparison). -/
theorem thm_snmf_spkmeans_part1_iff [Fintype m] [Fintype n] [Fintype K] (X : Matrix m n ℝ)
    {B₁ B₂ : Matrix n K ℝ} (hB₁ : IsBinaryAssignmentMatrix B₁) (hB₂ : IsBinaryAssignmentMatrix B₂) :
    sphericalKmeansObj X B₁ ≤ sphericalKmeansObj X B₂ ↔
      ∑ k : K, ‖clusterSumLp X B₂ k‖ ≤ ∑ k : K, ‖clusterSumLp X B₁ k‖ := by
  rw [hB₁.sphericalKmeansObj_eq_card_sub_sum_norm X, hB₂.sphericalKmeansObj_eq_card_sub_sum_norm X]
  constructor <;> intro h <;> linarith

/-- Appendix A (`L1153–1155`): trace of $\tilde{L}^\top \tilde{X}^\top \tilde{X} \tilde{L}$. -/
theorem IsBinaryAssignmentMatrix.trace_assignmentFactor_gram_eq_sum_norm_sq_div [Fintype m]
    [Fintype n] [Fintype K] [DecidableEq K] (X : Matrix m n ℝ) {B : Matrix n K ℝ}
    (hB : IsBinaryAssignmentMatrix B) :
    ((assignmentFactor B)ᵀ * (Xᵀ * X) * assignmentFactor B).trace =
      ∑ k : K, ‖clusterSumLp X B k‖ ^ 2 / clusterCard B k := by
  have htr : ((assignmentFactor B)ᵀ * (Xᵀ * X) * assignmentFactor B).trace =
      ‖X * assignmentFactor B‖ ^ 2 := by
    rw [frobeniusNormSq_eq_trace_transpose_mul]; simp [transpose_mul, Matrix.mul_assoc]
  rw [htr, frobeniusNormSq_eq_sum_sq, Finset.sum_comm]; refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hentry : ∀ r : m, ((X * assignmentFactor B) r k) ^ 2 =
      (clusterSumLp X B k r) ^ 2 / clusterCard B k := fun r ↦ by
    unfold assignmentFactor clusterInvSqrtDiag
    rw [← Matrix.mul_assoc, mul_diagonal, mul_apply_eq_clusterSumLp, mul_pow, inv_pow,
      Real.sq_sqrt (hB.clusterCard_nonneg k), div_eq_mul_inv]
  have hnorm : ‖clusterSumLp X B k‖ ^ 2 = ∑ r : m, (clusterSumLp X B k r) ^ 2 := by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ by positivity)]
    exact Finset.sum_congr rfl fun _ _ ↦ by rw [Real.norm_eq_abs, sq_abs]
  simp_rw [hentry, ← Finset.sum_div, hnorm]
/-- On unit-column data, $J_K(\tilde{X}, B) = n - \sum_k \|s_k\|_2^2 / n_k$ (`L1151–1155`). -/
theorem IsBinaryAssignmentMatrix.kmeansObj_eq_card_sub_sum_norm_sq_div_of_unit_cols [Fintype m]
    [Fintype n] [Fintype K] [DecidableEq K] {X : Matrix m n ℝ} (hX_unit : ∀ i : n, ‖colLp X i‖ = 1)
    {B : Matrix n K ℝ} (hB : IsBinaryAssignmentMatrix B) (hpos : ∀ k, 0 < clusterCard B k) :
    kmeansObj X B = (Fintype.card n : ℝ) - ∑ k : K, ‖clusterSumLp X B k‖ ^ 2 / clusterCard B k := by
  rw [hB.kmeansObj_eq_trace_sub X hpos, trace_gram_eq_card_of_unit_cols hX_unit,
    hB.trace_assignmentFactor_gram_eq_sum_norm_sq_div X]
/-- SymNMF loss on $\tilde{X}^\top \tilde{X}$ at $\tilde{L} = B D^{-1/2}$ via cluster-sum norms. -/
theorem IsBinaryAssignmentMatrix.symnmfLoss_gram_assignmentFactor_eq_sum_norm_sq_div [Fintype m]
    [Fintype n] [Fintype K] [DecidableEq K] (X : Matrix m n ℝ) {B : Matrix n K ℝ}
    (hB : IsBinaryAssignmentMatrix B) (hpos : ∀ k, 0 < clusterCard B k) :
    symnmfLoss (Xᵀ * X) (assignmentFactor B) = ‖Xᵀ * X‖ ^ 2 + (Fintype.card K : ℝ) -
      2 * ∑ k : K, ‖clusterSumLp X B k‖ ^ 2 / clusterCard B k := by
  rw [symnmfLoss_of_orthonormal_cols (Xᵀ * X) (hB.assignmentFactor_transpose_mul_self hpos),
    hB.trace_assignmentFactor_gram_eq_sum_norm_sq_div X]; ring
/-- Theorem 6.2 Part (2) (`\label{thm:snmf_spkmeans}`). -/
theorem thm_snmf_spkmeans_part2_iff [Fintype m] [Fintype n] [Fintype K] [DecidableEq K]
    (X : Matrix m n ℝ) {B₁ B₂ : Matrix n K ℝ}
    (hB₁ : IsBinaryAssignmentMatrix B₁) (hpos₁ : ∀ k, 0 < clusterCard B₁ k)
    (hB₂ : IsBinaryAssignmentMatrix B₂) (hpos₂ : ∀ k, 0 < clusterCard B₂ k) :
    symnmfLoss (Xᵀ * X) (assignmentFactor B₁) ≤ symnmfLoss (Xᵀ * X) (assignmentFactor B₂) ↔
      ∑ k : K, ‖clusterSumLp X B₂ k‖ ^ 2 / clusterCard B₂ k ≤
        ∑ k : K, ‖clusterSumLp X B₁ k‖ ^ 2 / clusterCard B₁ k := by
  rw [hB₁.symnmfLoss_gram_assignmentFactor_eq_sum_norm_sq_div X hpos₁,
    hB₂.symnmfLoss_gram_assignmentFactor_eq_sum_norm_sq_div X hpos₂]
  constructor <;> intro h <;> linarith

private theorem sum_clusterCard_mul_div_sub_sq [Fintype m] [Fintype n] [Nonempty n] [Fintype K]
    (X : Matrix m n ℝ) {B : Matrix n K ℝ} (hB : IsBinaryAssignmentMatrix B)
    (hpos : ∀ k, 0 < clusterCard B k) :
    (∑ k : K, ‖clusterSumLp X B k‖ ^ 2 / clusterCard B k) -
        (∑ k : K, ‖clusterSumLp X B k‖) ^ 2 / (Fintype.card n : ℝ) =
      ∑ k : K, clusterCard B k * (‖clusterSumLp X B k‖ / clusterCard B k -
        (∑ j : K, ‖clusterSumLp X B j‖) / (Fintype.card n : ℝ)) ^ 2 := by
  let S : ℝ := ∑ j : K, ‖clusterSumLp X B j‖; let N : ℝ := (Fintype.card n : ℝ)
  have hN : N ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hterm : ∀ k : K, clusterCard B k * (‖clusterSumLp X B k‖ / clusterCard B k - S / N) ^ 2 =
      ‖clusterSumLp X B k‖ ^ 2 / clusterCard B k -
        2 * (S / N) * ‖clusterSumLp X B k‖ + (S / N) ^ 2 * clusterCard B k := fun k ↦ by
    have hk : clusterCard B k ≠ 0 := ne_of_gt (hpos k); field_simp [hk]; ring
  change (∑ k : K, ‖clusterSumLp X B k‖ ^ 2 / clusterCard B k) - S ^ 2 / N =
    ∑ k : K, clusterCard B k * (‖clusterSumLp X B k‖ / clusterCard B k - S / N) ^ 2
  simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    hB.sum_clusterCard_eq_card]
  change _ = _ - 2 * (S / N) * S + (S / N) ^ 2 * N; field_simp [hN]; ring
/-- Cauchy–Schwarz cardinality-weighting gap (`L1160`). -/
theorem sq_sum_clusterSumLp_norm_div_le [Fintype m] [Fintype n] [Nonempty n] [Fintype K]
    (X : Matrix m n ℝ) {B : Matrix n K ℝ} (hB : IsBinaryAssignmentMatrix B)
    (hpos : ∀ k, 0 < clusterCard B k) :
    (∑ k : K, ‖clusterSumLp X B k‖) ^ 2 / (Fintype.card n : ℝ) ≤
      ∑ k : K, ‖clusterSumLp X B k‖ ^ 2 / clusterCard B k := by
  linarith [sum_clusterCard_mul_div_sub_sq X hB hpos, Finset.sum_nonneg fun k (_ : k ∈ Finset.univ)
    ↦ mul_nonneg (le_of_lt (hpos k)) (sq_nonneg (‖clusterSumLp X B k‖ / clusterCard B k -
      (∑ j : K, ‖clusterSumLp X B j‖) / (Fintype.card n : ℝ)))]
/-- Exact `↔` equality in the Cauchy–Schwarz cardinality-weighting gap (`L1160`). -/
theorem sq_sum_clusterSumLp_norm_div_eq_iff [Fintype m] [Fintype n] [Nonempty n] [Fintype K]
    (X : Matrix m n ℝ) {B : Matrix n K ℝ} (hB : IsBinaryAssignmentMatrix B)
    (hpos : ∀ k, 0 < clusterCard B k) :
    (∑ k : K, ‖clusterSumLp X B k‖) ^ 2 / (Fintype.card n : ℝ) =
        ∑ k : K, ‖clusterSumLp X B k‖ ^ 2 / clusterCard B k ↔
      ∃ α : ℝ, ∀ k : K, ‖clusterSumLp X B k‖ = α * clusterCard B k := by
  have hdiff := sum_clusterCard_mul_div_sub_sq X hB hpos
  let α₀ : ℝ := (∑ j : K, ‖clusterSumLp X B j‖) / (Fintype.card n : ℝ); constructor
  · intro heq; refine ⟨α₀, fun k ↦ ?_⟩
    have hsum0 : ∑ k : K, clusterCard B k * (‖clusterSumLp X B k‖ / clusterCard B k - α₀) ^ 2 =
        0 := by dsimp [α₀]; linarith
    have hk0 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦
      mul_nonneg (le_of_lt (hpos j)) (sq_nonneg _)).mp hsum0 k (Finset.mem_univ k)
    rcases mul_eq_zero.mp hk0 with h0 | hsq0; · exact absurd h0 (ne_of_gt (hpos k))
    exact (div_eq_iff (ne_of_gt (hpos k))).mp (sub_eq_zero.mp (sq_eq_zero_iff.mp hsq0))
  · rintro ⟨α, hα⟩
    have hN : (Fintype.card n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    have hα_eq : α₀ = α := by
      dsimp [α₀]; simp_rw [hα, ← Finset.mul_sum, hB.sum_clusterCard_eq_card,
        mul_div_cancel_right₀ _ hN]
    have hsum0 : ∑ k : K, clusterCard B k * (‖clusterSumLp X B k‖ / clusterCard B k - α₀) ^ 2 = 0 :=
      Finset.sum_eq_zero fun k _ ↦ by
        rw [hα_eq, hα k, mul_div_cancel_right₀ _ (ne_of_gt (hpos k)), sub_self]; ring
    dsimp [α₀] at hsum0; linarith
/-- Balanced-partition alignment (`L946`, `L1161`). -/
theorem sum_clusterSumLp_norm_sq_div_of_balanced [Fintype m] [Fintype n] [Fintype K]
    (X : Matrix m n ℝ) {B : Matrix n K ℝ}
    (hbal : ∀ k : K, clusterCard B k = (Fintype.card n : ℝ) / (Fintype.card K : ℝ)) :
    ∑ k : K, ‖clusterSumLp X B k‖ ^ 2 / clusterCard B k =
      ((Fintype.card K : ℝ) / (Fintype.card n : ℝ)) * ∑ k : K, ‖clusterSumLp X B k‖ ^ 2 := by
  simp_rw [hbal, div_div_eq_mul_div]; rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Joint non-vacuity and strict Cauchy–Schwarz gap witness on `Fin 2 × Fin 3` (`K = Fin 2`). -/
theorem exists_nonneg_unit_cols_strict_spkmeans_gap :
    ∃ (X : Matrix (Fin 2) (Fin 3) ℝ) (B : Matrix (Fin 3) (Fin 2) ℝ),
      X.IsEntrywiseNonneg ∧ (∀ i, ‖colLp X i‖ = 1) ∧ IsBinaryAssignmentMatrix B ∧
      (∀ k, 0 < clusterCard B k) ∧ (∀ k, clusterSumLp X B k ≠ 0) ∧
      (∑ k : Fin 2, ‖clusterSumLp X B k‖) ^ 2 / (Fintype.card (Fin 3) : ℝ) <
        ∑ k : Fin 2, ‖clusterSumLp X B k‖ ^ 2 / clusterCard B k := by
  let X : Matrix (Fin 2) (Fin 3) ℝ := Matrix.of fun r i ↦
    if r.val = 0 then (if i.val = 0 then 1 else 0) else (if i.val = 0 then 0 else 1)
  let B : Matrix (Fin 3) (Fin 2) ℝ :=
    assignmentMatrix fun i : Fin 3 ↦ if i.val < 2 then 0 else 1
  have hX_nn : X.IsEntrywiseNonneg := by
    rw [Matrix.isEntrywiseNonneg_iff]
    intro r i; fin_cases r <;> fin_cases i <;> norm_num [X]
  have hX_unit : ∀ i : Fin 3, ‖colLp X i‖ = 1 := fun i ↦ by
    have hsq : ‖colLp X i‖ ^ 2 = 1 := by
      rw [norm_colLp_sq, Fin.sum_univ_two]; fin_cases i <;> norm_num [X]
    nlinarith [norm_nonneg (colLp X i)]
  have hB : IsBinaryAssignmentMatrix B := isBinaryAssignmentMatrix_assignmentMatrix _
  have hc : clusterCard B 0 = 2 ∧ clusterCard B 1 = 1 := by
    rw [clusterCard_def, clusterCard_def, Fin.sum_univ_three, Fin.sum_univ_three]; norm_num [B]
  have hpos : ∀ k : Fin 2, 0 < clusterCard B k := by rw [Fin.forall_fin_two, hc.1, hc.2]; norm_num
  refine ⟨X, B, hX_nn, hX_unit, hB, hpos, fun k ↦
    clusterSumLp_ne_zero_of_isEntrywiseNonneg_of_unit_cols
      hX_nn hX_unit hB.isEntrywiseNonneg (hpos k),
    lt_of_le_of_ne (sq_sum_clusterSumLp_norm_div_le X hB hpos) fun heq ↦ ?_⟩
  obtain ⟨α, hα⟩ := (sq_sum_clusterSumLp_norm_div_eq_iff X hB hpos).mp heq
  have hs0 : ‖clusterSumLp X B 0‖ ^ 2 = 2 := by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ by positivity),
      Fin.sum_univ_two]; simp [clusterSumLp_apply, Fin.sum_univ_three, X, B]; norm_num
  have hs1 : ‖clusterSumLp X B 1‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ by positivity),
      Fin.sum_univ_two]; simp [clusterSumLp_apply, Fin.sum_univ_three, X, B]
  have h0 := hα 0; have h1 := hα 1; rw [hc.1] at h0; rw [h0] at hs0; rw [hc.2] at h1; rw [h1] at hs1
  nlinarith

end Papers.arxiv_2607_24518
