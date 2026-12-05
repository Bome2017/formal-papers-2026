module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Udit Raj, Sudeepto Bhattacharya, Prince
   Kanhya, "Nearest Graph Laplacians with Prescribed Connected Components: A Convex Framework
   for Network Reconstruction", arXiv:2608.18128, https://arxiv.org/abs/2608.18128v1. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.ElectricalNetwork.MatrixResistance
public import PaperLib.LinearAlgebra.Matrix.ConsensusProjection
public import Mathlib.Combinatorics.SimpleGraph.LapMatrix

import TauCeti.Analysis.Matrix.Eigenvalues.Basic

/-!
# Weighted Graph Laplacians, Ascending Spectra, and Component Nullspace

Foundational definitions, spectral-nullspace characterizations, and graph-Laplacian bridges for
`arXiv:2608.18128` (`arXiv:2608.18128v1`):

1. **Weighted undirected graph Laplacians and support graphs**:
   structural Laplacian predicate `IsWeightedGraphLaplacian`, off-diagonal weight extraction
   `laplacianWeightMatrix`, synthesis `graphLaplacianOfWeights`, unweighted
   `SimpleGraph.lapMatrix` bridge, positive-affection symmetrization `posSymmWeights`,
   `ElectricalNetwork.ResistorNetwork` bridge, and support graph `laplacianGraph`.
2. **Ascending eigenvalue enumeration (`ascEigenvalues`)**:
   nondecreasing real eigenvalues $\lambda_1(M) \le \dots \le \lambda_n(M)$, permutation
   invariance, characteristic-polynomial roots, positive-semidefinite nullity equivalences, and
   compatibility with `Matrix.secondSmallestEigenvalue`.
3. **Weighted Laplacian quadratic form, positive semidefiniteness, and component nullspace**:
   Dirichlet quadratic-form identity, diagonal dominance, positive semidefiniteness,
   component-constancy and indicator-span kernel characterizations, nullity equal to connected
   component count, and connectedness criteria via kernel and algebraic connectivity.

## Main declarations

* **Weighted Laplacians & support graphs**: `IsWeightedGraphLaplacian`,
  `laplacianWeightMatrix`, `graphLaplacianOfWeights`, `posSymmWeights`,
  `IsWeightedGraphLaplacian.toResistorNetwork`, `laplacianGraph`,
  `lapMatrix_eq_graphLaplacianOfWeights`, `isWeightedGraphLaplacian_lapMatrix`,
  `laplacianGraph_lapMatrix`, `isWeightedGraphLaplacian_graphLaplacianOfWeights_posSymm`.
* **Ascending eigenvalues**: `ascEigenvalues`, `ascEigenvalues_mono`, `ascEigenvalues_nonneg`,
  `ascEigenvalues_submatrix_equiv`, `map_ascEigenvalues_eq_roots_charpoly`,
  `ascEigenvalues_one_eq_secondSmallestEigenvalue`,
  `finrank_ker_toLin'_eq_card_ascEigenvalues_eq_zero`,
  `finrank_ker_toLin'_le_iff_ascEigenvalues_pos`, `finrank_ker_toLin'_eq_iff_ascEigenvalues`.
* **Laplacian nullspace & connectedness**: `blockIndicatorVec`,
  `indexedPartitionConnectedComponent`, `IsWeightedGraphLaplacian.dotProduct_mulVec_eq_half_sum`,
  `IsWeightedGraphLaplacian.sum_abs_offDiag_le_diag`, `IsWeightedGraphLaplacian.posSemidef`,
  `IsWeightedGraphLaplacian.dotProduct_mulVec_eq_zero_iff_forall_adj`,
  `IsWeightedGraphLaplacian.mulVec_eq_zero_iff_forall_reachable`,
  `IsWeightedGraphLaplacian.ker_toLin'_eq_span_connectedComponent_indicator`,
  `IsWeightedGraphLaplacian.finrank_ker_toLin'_eq_ncard_connectedComponent`,
  `IsWeightedGraphLaplacian.finrank_ker_toLin'_eq_card_connectedComponent`,
  `IsWeightedGraphLaplacian.connected_laplacianGraph_iff_ker_eq_span_one`,
  `IsWeightedGraphLaplacian.ascEigenvalues_zero_eq_zero`,
  `IsWeightedGraphLaplacian.connected_laplacianGraph_iff_ascEigenvalues_one_pos`.

## Source correspondence

Corresponds to `arXiv:2608.18128v1` (`latest_main_file.tex`):
* `latest_main_file.tex` Section 2 (lines 177–207) and Section 8 (lines 1039–1050):
  `IsWeightedGraphLaplacian`, `laplacianWeightMatrix`, `graphLaplacianOfWeights`,
  `posSymmWeights`, `IsWeightedGraphLaplacian.toResistorNetwork`, `laplacianGraph`,
  `lapMatrix_eq_graphLaplacianOfWeights`, `isWeightedGraphLaplacian_lapMatrix`,
  `laplacianGraph_lapMatrix`, `isWeightedGraphLaplacian_graphLaplacianOfWeights_posSymm`.
* `latest_main_file.tex` Section 2 (lines 225–232, 288–291): `blockIndicatorVec`,
  `ascEigenvalues`, `ascEigenvalues_mono`, `ascEigenvalues_one_eq_secondSmallestEigenvalue`.
* `latest_main_file.tex` Section 3 Lemma 3.1 (lines 297–373):
  `IsWeightedGraphLaplacian.dotProduct_mulVec_eq_half_sum`,
  `IsWeightedGraphLaplacian.sum_abs_offDiag_le_diag`,
  `IsWeightedGraphLaplacian.posSemidef`,
  `IsWeightedGraphLaplacian.dotProduct_mulVec_eq_zero_iff_forall_adj`,
  `IsWeightedGraphLaplacian.mulVec_eq_zero_iff_forall_reachable`,
  `IsWeightedGraphLaplacian.ker_toLin'_eq_span_connectedComponent_indicator`,
  `IsWeightedGraphLaplacian.finrank_ker_toLin'_eq_ncard_connectedComponent`,
  `IsWeightedGraphLaplacian.finrank_ker_toLin'_eq_card_connectedComponent`,
  `IsWeightedGraphLaplacian.connected_laplacianGraph_iff_ker_eq_span_one`,
  `IsWeightedGraphLaplacian.connected_laplacianGraph_iff_ascEigenvalues_one_pos`.

## Formalization Notes

None. For the connectedness characterizations in Section 3, the implicit nonemptiness hypothesis
`Nonempty V` for $\ker(H) = \mathrm{span}\{\mathbf{1}\}$ and cardinality bound
`2 ≤ Fintype.card V` for $\lambda_2(H) > 0$ are stated explicitly.
-/

public section

namespace Papers.arxiv_2608_18128

open scoped Matrix

/-! ### 1. Weighted Undirected Graph Laplacians, Weight Matrices, and Support Graphs -/

section WeightedGraphLaplacian

variable {V W : Type*}

/-- A square real matrix `M` on a finite vertex type `V` is a weighted undirected graph Laplacian
if it is symmetric (`M.IsSymm`), annihilates the all-ones vector (`M *ᵥ 1 = 0`), and has
nonpositive off-diagonal entries (`∀ i j, i ≠ j → M i j ≤ 0`). -/
def IsWeightedGraphLaplacian [Fintype V] (M : Matrix V V ℝ) : Prop :=
  M.IsSymm ∧ M *ᵥ 1 = 0 ∧ ∀ i j : V, i ≠ j → M i j ≤ 0

theorem isWeightedGraphLaplacian_def [Fintype V] (M : Matrix V V ℝ) :
    IsWeightedGraphLaplacian M ↔ M.IsSymm ∧ M *ᵥ 1 = 0 ∧ ∀ i j : V, i ≠ j → M i j ≤ 0 := by rfl

@[simp, grind =] theorem isWeightedGraphLaplacian_iff [Fintype V] (M : Matrix V V ℝ) :
    IsWeightedGraphLaplacian M ↔ M.IsSymm ∧ M *ᵥ 1 = 0 ∧ ∀ i j : V, i ≠ j → M i j ≤ 0 := by rfl

namespace IsWeightedGraphLaplacian

section Basic

variable [Fintype V] {M M₁ M₂ : Matrix V V ℝ}

/-- Symmetry projection of a weighted graph Laplacian. -/
theorem isSymm (hM : IsWeightedGraphLaplacian M) : M.IsSymm := hM.1

/-- Hermitian projection of a weighted graph Laplacian. -/
theorem isHermitian (hM : IsWeightedGraphLaplacian M) : M.IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr hM.1

/-- Zero row-sum identity `M *ᵥ 1 = 0` of a weighted graph Laplacian. -/
theorem mulVec_one (hM : IsWeightedGraphLaplacian M) : M *ᵥ 1 = 0 := hM.2.1

/-- Every constant vector lies in the kernel of a weighted graph Laplacian. -/
theorem mulVec_const (hM : IsWeightedGraphLaplacian M) (c : ℝ) :
    M *ᵥ Function.const V c = 0 := by
  have hc : Function.const V c = c • (1 : V → ℝ) := by ext; simp
  rw [hc, Matrix.mulVec_smul, hM.mulVec_one, smul_zero]

/-- Each row of a weighted graph Laplacian sums to `0`. -/
theorem sum_row_eq_zero (hM : IsWeightedGraphLaplacian M) (i : V) : ∑ j : V, M i j = 0 := by
  simpa [Matrix.mulVec, dotProduct] using congr_fun hM.mulVec_one i

/-- Each column of a weighted graph Laplacian sums to `0`. -/
theorem sum_col_eq_zero (hM : IsWeightedGraphLaplacian M) (j : V) : ∑ i : V, M i j = 0 := by
  rw [← hM.sum_row_eq_zero j]; exact Finset.sum_congr rfl fun i _ ↦ hM.isSymm.apply j i

/-- Off-diagonal entries of a weighted graph Laplacian are nonpositive. -/
theorem apply_nonpos_of_ne (hM : IsWeightedGraphLaplacian M) {i j : V} (hij : i ≠ j) :
    M i j ≤ 0 := hM.2.2 i j hij

/-- Diagonal entries equal the negated sum of off-diagonal entries in the same row. -/
theorem diag_eq_neg_sum_offDiag [DecidableEq V] (hM : IsWeightedGraphLaplacian M) (i : V) :
    M i i = -∑ j ∈ Finset.univ.erase i, M i j := by
  have h := hM.sum_row_eq_zero i; rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at h
  linarith

/-- Diagonal entries of a weighted graph Laplacian are nonnegative. -/
theorem diag_nonneg (hM : IsWeightedGraphLaplacian M) (i : V) : 0 ≤ M i i := by
  classical
  rw [hM.diag_eq_neg_sum_offDiag i, neg_nonneg]
  exact Finset.sum_nonpos fun j hj ↦ hM.apply_nonpos_of_ne (Finset.ne_of_mem_erase hj).symm

/-- The zero matrix is a weighted graph Laplacian. -/
theorem zero : IsWeightedGraphLaplacian (0 : Matrix V V ℝ) :=
  ⟨Matrix.isSymm_zero, Matrix.zero_mulVec 1, fun _ _ _ ↦ le_rfl⟩

/-- Weighted graph Laplacians are closed under matrix addition. -/
theorem add (h₁ : IsWeightedGraphLaplacian M₁) (h₂ : IsWeightedGraphLaplacian M₂) :
    IsWeightedGraphLaplacian (M₁ + M₂) :=
  ⟨h₁.isSymm.add h₂.isSymm, by rw [Matrix.add_mulVec, h₁.mulVec_one, h₂.mulVec_one, add_zero],
    fun _ _ hij ↦ add_nonpos (h₁.apply_nonpos_of_ne hij) (h₂.apply_nonpos_of_ne hij)⟩

/-- Weighted graph Laplacians are closed under nonnegative scalar multiplication. -/
theorem smul (hM : IsWeightedGraphLaplacian M) {c : ℝ} (hc : 0 ≤ c) :
    IsWeightedGraphLaplacian (c • M) :=
  ⟨hM.isSymm.smul c, by rw [Matrix.smul_mulVec, hM.mulVec_one, smul_zero],
    fun _ _ hij ↦ mul_nonpos_of_nonneg_of_nonpos hc (hM.apply_nonpos_of_ne hij)⟩

end Basic

private lemma submatrix_equiv_aux {A B : Type*} [Fintype A] [Fintype B] {N : Matrix A A ℝ}
    (f : B ≃ A) (hN : IsWeightedGraphLaplacian N) :
    IsWeightedGraphLaplacian (N.submatrix f f) := by
  refine ⟨hN.isSymm.submatrix f, ?_, fun i j hij ↦ hN.apply_nonpos_of_ne (f.injective.ne hij)⟩
  ext i; simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, Pi.one_apply, mul_one,
    Pi.zero_apply]
  exact (f.sum_comp (fun k ↦ N (f i) k)).trans (hN.sum_row_eq_zero (f i))

/-- Reindexing a matrix along an equivalence `e : W ≃ V` preserves `IsWeightedGraphLaplacian`. -/
theorem submatrix_equiv [Fintype V] [Fintype W] {M : Matrix V V ℝ} (e : W ≃ V) :
    IsWeightedGraphLaplacian (M.submatrix e e) ↔ IsWeightedGraphLaplacian M :=
  ⟨fun h ↦ by simpa using submatrix_equiv_aux e.symm h, submatrix_equiv_aux e⟩

end IsWeightedGraphLaplacian

/-- Off-diagonal weight matrix `W` extracted from `M`, with `W i i = 0` and `W i j = -M i j` for
`i ≠ j`. -/
noncomputable def laplacianWeightMatrix (M : Matrix V V ℝ) : Matrix V V ℝ :=
  Matrix.of fun i j ↦ @ite _ (i = j) (Classical.propDecidable _) 0 (-M i j)

theorem laplacianWeightMatrix_def (M : Matrix V V ℝ) :
    laplacianWeightMatrix M =
      Matrix.of fun i j ↦ @ite _ (i = j) (Classical.propDecidable _) 0 (-M i j) := by rfl

theorem laplacianWeightMatrix_apply [DecidableEq V] (M : Matrix V V ℝ) (i j : V) :
    laplacianWeightMatrix M i j = if i = j then 0 else -M i j := by
  simp only [laplacianWeightMatrix, Matrix.of_apply]; split_ifs <;> rfl

@[simp, grind =] theorem laplacianWeightMatrix_diag (M : Matrix V V ℝ) (i : V) :
    laplacianWeightMatrix M i i = 0 := by
  classical simp [laplacianWeightMatrix_apply]

@[grind =] theorem laplacianWeightMatrix_apply_of_ne (M : Matrix V V ℝ) {i j : V} (hij : i ≠ j) :
    laplacianWeightMatrix M i j = -M i j := by
  classical simp [laplacianWeightMatrix_apply, hij]

namespace IsWeightedGraphLaplacian

section Weights

variable [Fintype V] {M : Matrix V V ℝ}

/-- The extracted weight matrix of a weighted graph Laplacian is symmetric. -/
theorem isSymm_laplacianWeightMatrix (hM : IsWeightedGraphLaplacian M) :
    (laplacianWeightMatrix M).IsSymm := by
  classical
  ext i j; simp only [Matrix.transpose_apply, laplacianWeightMatrix_apply]
  by_cases hij : j = i
  · subst hij; simp
  · simp [hij, Ne.symm hij, hM.isSymm.apply j i]

/-- Every entry of the extracted weight matrix of a weighted graph Laplacian is nonnegative. -/
theorem laplacianWeightMatrix_nonneg (hM : IsWeightedGraphLaplacian M) (i j : V) :
    0 ≤ laplacianWeightMatrix M i j := by
  by_cases hij : i = j
  · subst hij; simp
  · rw [laplacianWeightMatrix_apply_of_ne M hij, neg_nonneg]; exact hM.apply_nonpos_of_ne hij

/-- The `i`-th row sum of `laplacianWeightMatrix M` equals the diagonal entry `M i i`. -/
theorem sum_laplacianWeightMatrix_eq_diag (hM : IsWeightedGraphLaplacian M) (i : V) :
    ∑ j : V, laplacianWeightMatrix M i j = M i i := by
  classical
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), laplacianWeightMatrix_diag, zero_add,
    hM.diag_eq_neg_sum_offDiag i, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun j hj ↦
    laplacianWeightMatrix_apply_of_ne M (Finset.ne_of_mem_erase hj).symm

/-- Decomposition `M = D - W` of any weighted graph Laplacian into its weighted degree matrix minus
its extracted weight matrix. -/
theorem eq_diagonal_sub_laplacianWeightMatrix [DecidableEq V] (hM : IsWeightedGraphLaplacian M) :
    M = Matrix.diagonal (fun i ↦ ∑ j : V, laplacianWeightMatrix M i j) -
      laplacianWeightMatrix M := by
  ext i j; by_cases hij : i = j
  · subst hij
    rw [Matrix.sub_apply, Matrix.diagonal_apply_eq, hM.sum_laplacianWeightMatrix_eq_diag i,
      laplacianWeightMatrix_diag, sub_zero]
  · rw [Matrix.sub_apply, Matrix.diagonal_apply_ne _ hij, laplacianWeightMatrix_apply_of_ne M hij,
      zero_sub, neg_neg]

/-- Canonical `ElectricalNetwork.ResistorNetwork` associated with a weighted graph Laplacian `M`,
with conductance kernel `laplacianWeightMatrix M`. -/
noncomputable def toResistorNetwork (hM : IsWeightedGraphLaplacian M) :
    ElectricalNetwork.ResistorNetwork V where
  conductance := laplacianWeightMatrix M
  conductance_nonneg := hM.laplacianWeightMatrix_nonneg
  conductance_symm i j := hM.isSymm_laplacianWeightMatrix.apply j i
  conductance_self := laplacianWeightMatrix_diag M

theorem toResistorNetwork_def (hM : IsWeightedGraphLaplacian M) :
    hM.toResistorNetwork =
      { conductance := laplacianWeightMatrix M
        conductance_nonneg := hM.laplacianWeightMatrix_nonneg
        conductance_symm := fun i j ↦ hM.isSymm_laplacianWeightMatrix.apply j i
        conductance_self := laplacianWeightMatrix_diag M } := by rfl

@[simp, grind =] theorem toResistorNetwork_conductance (hM : IsWeightedGraphLaplacian M)
    (i j : V) : hM.toResistorNetwork.conductance i j = laplacianWeightMatrix M i j := by rfl

/-- The resistor-network Laplacian of `hM.toResistorNetwork` recovers `M` identically. -/
@[simp] theorem toResistorNetwork_laplacianMatrix [DecidableEq V]
    (hM : IsWeightedGraphLaplacian M) : hM.toResistorNetwork.laplacianMatrix = M := by
  ext i j; by_cases hij : i = j
  · subst hij; rw [ElectricalNetwork.ResistorNetwork.laplacianMatrix_apply_diag]
    exact hM.sum_laplacianWeightMatrix_eq_diag i
  · simp [ElectricalNetwork.ResistorNetwork.laplacianMatrix_apply, hij,
      laplacianWeightMatrix_apply_of_ne M hij]

end Weights

end IsWeightedGraphLaplacian

/-- Weighted graph Laplacian `L = D - W` constructed from an edge-weight matrix `W`, where
`D = diagonal (fun i ↦ ∑ j, W i j)`. -/
def graphLaplacianOfWeights [Fintype V] [DecidableEq V] (W : Matrix V V ℝ) : Matrix V V ℝ :=
  Matrix.diagonal (fun i ↦ ∑ j : V, W i j) - W

theorem graphLaplacianOfWeights_def [Fintype V] [DecidableEq V] (W : Matrix V V ℝ) :
    graphLaplacianOfWeights W = Matrix.diagonal (fun i ↦ ∑ j : V, W i j) - W := by rfl

@[simp, grind =] theorem graphLaplacianOfWeights_apply [Fintype V] [DecidableEq V]
    (W : Matrix V V ℝ) (i j : V) :
    graphLaplacianOfWeights W i j = (if i = j then ∑ k : V, W i k else 0) - W i j := by
  simp [graphLaplacianOfWeights, Matrix.diagonal_apply]

/-- For any symmetric matrix `W` with nonnegative off-diagonal entries, `graphLaplacianOfWeights W`
is a weighted graph Laplacian. -/
theorem isWeightedGraphLaplacian_graphLaplacianOfWeights [Fintype V] [DecidableEq V]
    {W : Matrix V V ℝ} (hSymm : W.IsSymm) (hNonneg : ∀ i j : V, i ≠ j → 0 ≤ W i j) :
    IsWeightedGraphLaplacian (graphLaplacianOfWeights W) := by
  refine ⟨(Matrix.isSymm_diagonal _).sub hSymm, ?_, fun i j hij ↦ ?_⟩
  · ext i
    rw [graphLaplacianOfWeights_def, Matrix.sub_mulVec, Pi.sub_apply, Matrix.mulVec_diagonal,
      Pi.one_apply, mul_one, Pi.zero_apply]; simp [Matrix.mulVec, dotProduct]
  · simp [graphLaplacianOfWeights_apply, hij, hNonneg i j hij]

/-- When `W` has zero diagonal, `laplacianWeightMatrix (graphLaplacianOfWeights W)` recovers `W`. -/
@[simp] theorem laplacianWeightMatrix_graphLaplacianOfWeights [Fintype V] [DecidableEq V]
    {W : Matrix V V ℝ} (hDiag : ∀ i : V, W i i = 0) :
    laplacianWeightMatrix (graphLaplacianOfWeights W) = W := by
  ext i j; by_cases hij : i = j
  · subst hij; simp [hDiag i]
  · simp [laplacianWeightMatrix_apply_of_ne _ hij, hij]

/-- Positive-part symmetrized weight matrix $W = \frac{1}{2}(A^+ + (A^+)^\top)$ extracted from a
directed signed interaction matrix $S$, with $A^+_{ij} = \max(S_{ij}, 0)$ for $i \ne j$ and zero
diagonal. -/
noncomputable def posSymmWeights (S : Matrix V V ℝ) : Matrix V V ℝ :=
  Matrix.of fun i j ↦
    @ite _ (i = j) (Classical.propDecidable _) 0 ((max (S i j) 0 + max (S j i) 0) / 2)

theorem posSymmWeights_def (S : Matrix V V ℝ) :
    posSymmWeights S = Matrix.of fun i j ↦
      @ite _ (i = j) (Classical.propDecidable _) 0 ((max (S i j) 0 + max (S j i) 0) / 2) := by rfl

@[simp] theorem posSymmWeights_diag (S : Matrix V V ℝ) (i : V) : posSymmWeights S i i = 0 := by
  classical simp [posSymmWeights]

theorem posSymmWeights_apply_of_ne (S : Matrix V V ℝ) {i j : V} (hij : i ≠ j) :
    posSymmWeights S i j = (max (S i j) 0 + max (S j i) 0) / 2 := by
  classical simp [posSymmWeights, hij]

/-- For any directed signed matrix `S`, `posSymmWeights S` is symmetric and nonnegative, so
`graphLaplacianOfWeights (posSymmWeights S)` is a weighted graph Laplacian. -/
theorem isWeightedGraphLaplacian_graphLaplacianOfWeights_posSymm [Fintype V] [DecidableEq V]
    (S : Matrix V V ℝ) : IsWeightedGraphLaplacian (graphLaplacianOfWeights (posSymmWeights S)) := by
  refine isWeightedGraphLaplacian_graphLaplacianOfWeights (funext fun i ↦ funext fun j ↦ ?_)
    fun i j hij ↦ ?_
  · by_cases hij : i = j
    · subst hij; simp
    · simp only [Matrix.transpose_apply, posSymmWeights_apply_of_ne S hij,
        posSymmWeights_apply_of_ne S (Ne.symm hij)]; ring
  · rw [posSymmWeights_apply_of_ne S hij]; positivity

/-- Unweighted support simple graph associated with a real square matrix `M`, with an edge between
distinct vertices `i ≠ j` whenever `M i j < 0` or `M j i < 0`. -/
def laplacianGraph (M : Matrix V V ℝ) : SimpleGraph V where
  Adj i j := i ≠ j ∧ (M i j < 0 ∨ M j i < 0)
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

theorem laplacianGraph_def (M : Matrix V V ℝ) :
    laplacianGraph M =
      { Adj := fun i j ↦ i ≠ j ∧ (M i j < 0 ∨ M j i < 0)
        symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
        loopless := ⟨fun _ h ↦ h.1 rfl⟩ } := by rfl

@[simp, grind =] theorem laplacianGraph_adj (M : Matrix V V ℝ) (i j : V) :
    (laplacianGraph M).Adj i j ↔ i ≠ j ∧ (M i j < 0 ∨ M j i < 0) := by rfl

/-- Adjacency in `laplacianGraph M` is decidable when vertex equality is decidable. -/
noncomputable instance instDecidableRelLaplacianGraphAdj [DecidableEq V] (M : Matrix V V ℝ) :
    DecidableRel (laplacianGraph M).Adj :=
  fun i j ↦ inferInstanceAs (Decidable (i ≠ j ∧ (M i j < 0 ∨ M j i < 0)))

/-- For a symmetric matrix `M`, `i` and `j` are adjacent in `laplacianGraph M` iff `i ≠ j` and
`M i j < 0`. -/
theorem laplacianGraph_adj_of_isSymm {M : Matrix V V ℝ} (hM : M.IsSymm) (i j : V) :
    (laplacianGraph M).Adj i j ↔ i ≠ j ∧ M i j < 0 := by
  rw [laplacianGraph_adj, hM.apply j i, or_self]

/-- For a weighted graph Laplacian `M`, `i` and `j` are adjacent in `laplacianGraph M` iff the
extracted edge weight `laplacianWeightMatrix M i j` is strictly positive. -/
theorem IsWeightedGraphLaplacian.laplacianGraph_adj_iff_weight_pos [Fintype V]
    {M : Matrix V V ℝ} (hM : IsWeightedGraphLaplacian M) (i j : V) :
    (laplacianGraph M).Adj i j ↔ 0 < laplacianWeightMatrix M i j := by
  rw [laplacianGraph_adj_of_isSymm hM.isSymm]; by_cases hij : i = j
  · subst hij; simp
  · simp [hij, laplacianWeightMatrix_apply_of_ne M hij]

/-- `laplacianGraph M` coincides with the support graph of `hM.toResistorNetwork`. -/
theorem IsWeightedGraphLaplacian.laplacianGraph_eq_supportGraph [Fintype V]
    {M : Matrix V V ℝ} (hM : IsWeightedGraphLaplacian M) :
    laplacianGraph M = hM.toResistorNetwork.supportGraph := by
  ext i j; exact hM.laplacianGraph_adj_iff_weight_pos i j

/-- The combinatorial Laplacian `G.lapMatrix ℝ` equals `graphLaplacianOfWeights` applied to the
real adjacency matrix `G.adjMatrix ℝ`. -/
theorem lapMatrix_eq_graphLaplacianOfWeights [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.lapMatrix ℝ = graphLaplacianOfWeights (G.adjMatrix ℝ) := by
  ext i j
  simp [SimpleGraph.lapMatrix, SimpleGraph.degMatrix, graphLaplacianOfWeights,
    Matrix.diagonal_apply, G.degree_eq_sum_if_adj (R := ℝ)]

/-- Every unweighted simple-graph Laplacian `G.lapMatrix ℝ` satisfies `IsWeightedGraphLaplacian`. -/
theorem isWeightedGraphLaplacian_lapMatrix [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    IsWeightedGraphLaplacian (G.lapMatrix ℝ) := by
  rw [lapMatrix_eq_graphLaplacianOfWeights G]
  exact isWeightedGraphLaplacian_graphLaplacianOfWeights G.isSymm_adjMatrix
    fun i j _ ↦ by simp only [SimpleGraph.adjMatrix_apply]; split_ifs <;> positivity

/-- The unweighted support graph of `G.lapMatrix ℝ` recovers `G` identically. -/
@[simp] theorem laplacianGraph_lapMatrix [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    laplacianGraph (G.lapMatrix ℝ) = G := by
  ext i j; rw [laplacianGraph_adj_of_isSymm (G.isSymm_lapMatrix ℝ)]; by_cases hij : i = j
  · subst hij; simp
  · simp only [lapMatrix_eq_graphLaplacianOfWeights G, graphLaplacianOfWeights_apply, hij,
      ↓reduceIte, SimpleGraph.adjMatrix_apply, zero_sub]
    by_cases hadj : G.Adj i j <;> simp [hij, hadj]

end WeightedGraphLaplacian

/-! ### 2. Ascending Eigenvalues of Real Symmetric / Hermitian Matrices -/

section AscEigenvalues

private lemma ofFn_eq_imp_apply {α : Type*} {a b : ℕ} {f : Fin a → α} {g : Fin b → α}
    (hab : a = b) (hl : List.ofFn f = List.ofFn g) (j : Fin a) : f j = g (finCongr hab j) := by
  subst hab; simpa using congrArg (·[j.val]?) hl

variable {V W : Type*} [Fintype V] [DecidableEq V]

/-- Eigenvalues of a real Hermitian (equivalently, symmetric) matrix `M` ordered in nondecreasing
(ascending) order $\lambda_1(M) \le \lambda_2(M) \le \dots \le \lambda_n(M)$, indexed by
`Fin (Fintype.card V)`. -/
noncomputable def ascEigenvalues {M : Matrix V V ℝ} (hM : M.IsHermitian)
    (i : Fin (Fintype.card V)) : ℝ := hM.eigenvalues₀ i.rev

theorem ascEigenvalues_def {M : Matrix V V ℝ} (hM : M.IsHermitian) :
    ascEigenvalues hM = fun i ↦ hM.eigenvalues₀ i.rev := by rfl

@[simp, grind =] theorem ascEigenvalues_apply {M : Matrix V V ℝ} (hM : M.IsHermitian)
    (i : Fin (Fintype.card V)) : ascEigenvalues hM i = hM.eigenvalues₀ i.rev := by rfl

/-- Compatibility with `Matrix.secondSmallestEigenvalue`: for `2 ≤ Fintype.card V`, index `1` of
`ascEigenvalues` coincides with `Matrix.secondSmallestEigenvalue`. -/
theorem ascEigenvalues_one_eq_secondSmallestEigenvalue {M : Matrix V V ℝ} (hM : M.IsHermitian)
    (hcard : 2 ≤ Fintype.card V) :
    ascEigenvalues hM ⟨1, hcard⟩ = Matrix.secondSmallestEigenvalue hM hcard := by
  rw [ascEigenvalues_apply, Matrix.secondSmallestEigenvalue_def]; congr 1

/-- `ascEigenvalues` is monotone (nondecreasing). -/
theorem ascEigenvalues_mono {M : Matrix V V ℝ} (hM : M.IsHermitian) :
    Monotone (ascEigenvalues hM) := fun _ _ hij ↦ hM.eigenvalues₀_antitone (Fin.rev_le_rev.mpr hij)

/-- Every ascending eigenvalue of a positive semidefinite real matrix is nonnegative. -/
theorem ascEigenvalues_nonneg {M : Matrix V V ℝ} (hM : M.PosSemidef)
    (i : Fin (Fintype.card V)) : 0 ≤ ascEigenvalues hM.isHermitian i := hM.eigenvalues₀_nonneg i.rev

/-- Multiset equality between `ascEigenvalues hM` and the roots of `M.charpoly`. -/
theorem map_ascEigenvalues_eq_roots_charpoly {M : Matrix V V ℝ} (hM : M.IsHermitian) :
    Multiset.map (ascEigenvalues hM) Finset.univ.val = M.charpoly.roots := by
  let σ : Equiv.Perm (Fin (Fintype.card V)) := Fin.revPerm
  have hrev : Multiset.map Fin.rev (Finset.univ : Finset (Fin (Fintype.card V))).val =
      (Finset.univ : Finset (Fin (Fintype.card V))).val := by
    have hm := congrArg Finset.val (Finset.map_univ_equiv σ); rw [Finset.map_val] at hm; exact hm
  rw [ascEigenvalues_def, ← Function.comp_def, ← Multiset.map_map, hrev,
    hM.roots_charpoly_eq_eigenvalues₀]; simp

/-- Reindexing a Hermitian matrix along `e : W ≃ V` preserves its ascending eigenvalues. -/
theorem ascEigenvalues_submatrix_equiv [Fintype W] [DecidableEq W]
    {M : Matrix V V ℝ} (hM : M.IsHermitian) (e : W ≃ V) (i : Fin (Fintype.card W)) :
    ascEigenvalues (hM.submatrix e) i = ascEigenvalues hM (finCongr (Fintype.card_congr e) i) := by
  let hSub : (M.submatrix e e).IsHermitian := hM.submatrix e
  have hsub_eq : M.submatrix e e = M.reindex e.symm e.symm := rfl
  have hchar : (M.submatrix e e).charpoly = M.charpoly := by rw [hsub_eq, Matrix.charpoly_reindex]
  have hlist : List.ofFn hSub.eigenvalues₀ = List.ofFn hM.eigenvalues₀ := by
    rw [← hSub.sort_roots_charpoly_eq_eigenvalues₀, ← hM.sort_roots_charpoly_eq_eigenvalues₀, hchar]
  have heq := ofFn_eq_imp_apply (Fintype.card_congr e) hlist i.rev
  have hrev : finCongr (Fintype.card_congr e) i.rev = (finCongr (Fintype.card_congr e) i).rev := by
    ext; simp only [finCongr_apply, Fin.val_rev, Fin.val_cast, Fintype.card_congr e]
  change hSub.eigenvalues₀ i.rev = hM.eigenvalues₀ (finCongr (Fintype.card_congr e) i).rev
  rw [heq, hrev]

/-- The nullity of a positive semidefinite matrix equals the multiplicity of `0` among its
ascending eigenvalues. -/
theorem finrank_ker_toLin'_eq_card_ascEigenvalues_eq_zero {M : Matrix V V ℝ} (hM : M.PosSemidef) :
    Module.finrank ℝ (LinearMap.ker M.toLin') =
      Fintype.card {i : Fin (Fintype.card V) // ascEigenvalues hM.isHermitian i = 0} := by
  have hrk_null := LinearMap.finrank_range_add_finrank_ker M.toLin'
  rw [Module.finrank_pi ℝ] at hrk_null
  have hrk : Module.finrank ℝ (LinearMap.range M.toLin') =
      Fintype.card {i : Fin (Fintype.card V) // ascEigenvalues hM.isHermitian i ≠ 0} := by
    change M.rank = _; rw [hM.isHermitian.rank_eq_card_non_zero_eigenvalues₀]
    exact Fintype.card_congr (Fin.revPerm.subtypeEquiv fun i ↦ by simp)
  have hcompl := Fintype.card_subtype_compl
    (fun i : Fin (Fintype.card V) ↦ ascEigenvalues hM.isHermitian i = 0)
  have hle : Fintype.card {i : Fin (Fintype.card V) // ascEigenvalues hM.isHermitian i = 0} ≤
      Fintype.card V := by
    simpa only [Fintype.card_fin] using
      Fintype.card_subtype_le (fun i : Fin (Fintype.card V) ↦ ascEigenvalues hM.isHermitian i = 0)
  simp only [Fintype.card_fin] at hcompl
  have hne_eq : Fintype.card {i : Fin (Fintype.card V) // ascEigenvalues hM.isHermitian i ≠ 0} =
      Fintype.card {i : Fin (Fintype.card V) // ¬ ascEigenvalues hM.isHermitian i = 0} := rfl
  omega

/-- For a positive semidefinite matrix `M` and `k < Fintype.card V`, the nullity of `M` is at most
`k` if and only if `ascEigenvalues hM.isHermitian ⟨k, hk⟩` is strictly positive. -/
theorem finrank_ker_toLin'_le_iff_ascEigenvalues_pos {M : Matrix V V ℝ}
    (hM : M.PosSemidef) {k : ℕ} (hk : k < Fintype.card V) :
    Module.finrank ℝ (LinearMap.ker M.toLin') ≤ k ↔
      0 < ascEigenvalues hM.isHermitian ⟨k, hk⟩ := by
  rw [finrank_ker_toLin'_eq_card_ascEigenvalues_eq_zero hM]
  refine ⟨fun hle ↦ ?_, fun hpos ↦ ?_⟩
  · by_contra hnp
    have hk0 : ascEigenvalues hM.isHermitian ⟨k, hk⟩ = 0 :=
      le_antisymm (le_of_not_gt hnp) (ascEigenvalues_nonneg hM ⟨k, hk⟩)
    let emb : Fin (k + 1) → {i : Fin (Fintype.card V) // ascEigenvalues hM.isHermitian i = 0} :=
      fun j ↦ ⟨⟨j.val, by omega⟩, le_antisymm
        ((ascEigenvalues_mono hM.isHermitian
          (Fin.le_def.mpr (Nat.lt_succ_iff.mp j.isLt))).trans_eq hk0)
        (ascEigenvalues_nonneg hM _)⟩
    have hinj : Function.Injective emb := fun a b hab ↦ Fin.ext (congrArg (fun x ↦ x.1.val) hab)
    have hcard := Fintype.card_le_of_injective emb hinj
    simp only [Fintype.card_fin] at hcard; omega
  · let proj : {i : Fin (Fintype.card V) // ascEigenvalues hM.isHermitian i = 0} → Fin k :=
      fun i ↦ ⟨i.1.val, by
        by_contra hge
        have hle_eig := ascEigenvalues_mono hM.isHermitian
          (show (⟨k, hk⟩ : Fin (Fintype.card V)) ≤ i.1 from
            Fin.le_def.mpr (show k ≤ i.1.val by omega))
        linarith [i.2]⟩
    have hinj : Function.Injective proj := fun a b hab ↦
      Subtype.ext (Fin.ext (congrArg (fun x : Fin k ↦ x.val) hab))
    simpa only [Fintype.card_fin] using Fintype.card_le_of_injective proj hinj

/-- For a positive semidefinite matrix `M` and `k ≤ Fintype.card V`, the nullity of `M` equals `k`
if and only if the first `k` ascending eigenvalues vanish and (when `k < Fintype.card V`) the
`(k + 1)`-st ascending eigenvalue is strictly positive. -/
theorem finrank_ker_toLin'_eq_iff_ascEigenvalues {M : Matrix V V ℝ}
    (hM : M.PosSemidef) {k : ℕ} (hk : k ≤ Fintype.card V) :
    Module.finrank ℝ (LinearMap.ker M.toLin') = k ↔
      (∀ i : Fin (Fintype.card V), i.val < k → ascEigenvalues hM.isHermitian i = 0) ∧
        (∀ hlt : k < Fintype.card V, 0 < ascEigenvalues hM.isHermitian ⟨k, hlt⟩) := by
  refine ⟨fun heq ↦ ⟨fun i hi ↦ ?_, fun hlt ↦ (finrank_ker_toLin'_le_iff_ascEigenvalues_pos hM
      hlt).mp heq.le⟩, fun ⟨hzero, hpos⟩ ↦ le_antisymm ?_ ?_⟩
  · by_contra hne
    have hipos : 0 < ascEigenvalues hM.isHermitian i :=
      lt_of_le_of_ne (ascEigenvalues_nonneg hM i) (Ne.symm hne)
    have hle := (finrank_ker_toLin'_le_iff_ascEigenvalues_pos hM i.isLt).mpr hipos; omega
  · by_cases hlt : k < Fintype.card V
    · exact (finrank_ker_toLin'_le_iff_ascEigenvalues_pos hM hlt).mpr (hpos hlt)
    · rw [finrank_ker_toLin'_eq_card_ascEigenvalues_eq_zero hM]
      have hcard := Fintype.card_subtype_le
        (fun i : Fin (Fintype.card V) ↦ ascEigenvalues hM.isHermitian i = 0)
      simp only [Fintype.card_fin] at hcard; omega
  · rw [finrank_ker_toLin'_eq_card_ascEigenvalues_eq_zero hM]
    let emb : Fin k → {i : Fin (Fintype.card V) // ascEigenvalues hM.isHermitian i = 0} :=
      fun j ↦ ⟨⟨j.val, lt_of_lt_of_le j.isLt hk⟩, hzero ⟨j.val, lt_of_lt_of_le j.isLt hk⟩ j.isLt⟩
    have hinj : Function.Injective emb := fun a b hab ↦ Fin.ext (congrArg (fun x ↦ x.1.val) hab)
    simpa only [Fintype.card_fin] using Fintype.card_le_of_injective emb hinj

end AscEigenvalues

/-! ### 3. Block Indicator Vectors, Connected Components, and Weighted Laplacian Nullspace -/

section IndicatorAndNullspace

/-- Indicator vector `u_S : V → ℝ` of a vertex subset `S ⊆ V`, equal to `1` on `S` and `0` outside
`S`. -/
noncomputable def blockIndicatorVec {V : Type*} (S : Set V) : V → ℝ := Set.indicator S 1

theorem blockIndicatorVec_def {V : Type*} (S : Set V) : blockIndicatorVec S = Set.indicator S 1 :=
  by rfl

theorem blockIndicatorVec_apply {V : Type*} (S : Set V) [DecidablePred (· ∈ S)] (i : V) :
    blockIndicatorVec S i = if i ∈ S then 1 else 0 := by
  simp [blockIndicatorVec, Set.indicator_apply]

@[simp] theorem blockIndicatorVec_of_mem {V : Type*} {S : Set V} {i : V} (hi : i ∈ S) :
    blockIndicatorVec S i = 1 := Set.indicator_of_mem hi 1

@[simp] theorem blockIndicatorVec_of_notMem {V : Type*} {S : Set V} {i : V} (hi : i ∉ S) :
    blockIndicatorVec S i = 0 := Set.indicator_of_notMem hi 1

@[simp] theorem blockIndicatorVec_univ {V : Type*} : blockIndicatorVec (Set.univ : Set V) = 1 :=
  Set.indicator_univ 1

@[simp] theorem blockIndicatorVec_empty {V : Type*} : blockIndicatorVec (∅ : Set V) = 0 :=
  Set.indicator_empty 1

/-- The connected-component vertex supports `SimpleGraph.ConnectedComponent.supp` of `G` form an
`IndexedPartition` of `V`. -/
noncomputable def indexedPartitionConnectedComponent {V : Type*} (G : SimpleGraph V) :
    IndexedPartition (SimpleGraph.ConnectedComponent.supp : G.ConnectedComponent → Set V) where
  eq_of_mem hc hc' := SimpleGraph.ConnectedComponent.eq_of_common_vertex hc hc'
  some c := c.nonempty_supp.some
  some_mem c := c.nonempty_supp.choose_spec
  index := G.connectedComponentMk
  mem_index _ := rfl

@[simp] theorem indexedPartitionConnectedComponent_index {V : Type*} (G : SimpleGraph V) :
    (indexedPartitionConnectedComponent G).index = G.connectedComponentMk := by rfl

namespace IsWeightedGraphLaplacian

variable {V : Type*} [Fintype V] {M : Matrix V V ℝ}

/-- Dirichlet quadratic-form identity:
$x^\top M x = \frac{1}{2} \sum_{p, q} W_{pq} (x_p - x_q)^2$. -/
theorem dotProduct_mulVec_eq_half_sum (hM : IsWeightedGraphLaplacian M) (x : V → ℝ) :
    x ⬝ᵥ (M *ᵥ x) =
      (1 / 2 : ℝ) * ∑ p : V, ∑ q : V, laplacianWeightMatrix M p q * (x p - x q) ^ 2 := by
  classical
  conv_lhs => rw [← hM.toResistorNetwork_laplacianMatrix]
  exact hM.toResistorNetwork.dotProduct_laplacianMatrix_mulVec_eq_half_sum_sq x

/-- Exact diagonal-dominance identity $\sum_{j \ne i} |M_{ij}| = M_{ii}$ for a weighted graph
Laplacian. -/
theorem sum_abs_offDiag_eq_diag [DecidableEq V] (hM : IsWeightedGraphLaplacian M) (i : V) :
    ∑ j ∈ Finset.univ.erase i, |M i j| = M i i := by
  rw [hM.diag_eq_neg_sum_offDiag i, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun j hj ↦
    abs_of_nonpos (hM.apply_nonpos_of_ne (Finset.ne_of_mem_erase hj).symm)

/-- Diagonal dominance $\sum_{j \ne i} |M_{ij}| \le M_{ii}$ for a weighted graph Laplacian. -/
theorem sum_abs_offDiag_le_diag [DecidableEq V] (hM : IsWeightedGraphLaplacian M) (i : V) :
    ∑ j ∈ Finset.univ.erase i, |M i j| ≤ M i i := (hM.sum_abs_offDiag_eq_diag i).le

/-- Every weighted graph Laplacian is positive semidefinite. -/
theorem posSemidef (hM : IsWeightedGraphLaplacian M) : M.PosSemidef := by
  classical
  rw [← hM.toResistorNetwork_laplacianMatrix]; exact hM.toResistorNetwork.posSemidef_laplacianMatrix

/-- `x ⬝ᵥ (M *ᵥ x) = 0` iff `x` takes equal values across every edge of `laplacianGraph M`. -/
theorem dotProduct_mulVec_eq_zero_iff_forall_adj (hM : IsWeightedGraphLaplacian M) (x : V → ℝ) :
    x ⬝ᵥ (M *ᵥ x) = 0 ↔ ∀ p q : V, (laplacianGraph M).Adj p q → x p = x q := by
  rw [hM.dotProduct_mulVec_eq_half_sum x, mul_eq_zero]
  simp only [one_div, inv_eq_zero, OfNat.ofNat_ne_zero, false_or]
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun p _ ↦ Finset.sum_nonneg fun q _ ↦
    mul_nonneg (hM.laplacianWeightMatrix_nonneg p q) (sq_nonneg _))]
  refine ⟨fun h p q hadj ↦ ?_, fun h p _ ↦ Finset.sum_eq_zero fun q _ ↦ ?_⟩
  · have hpq := (Finset.sum_eq_zero_iff_of_nonneg fun r _ ↦
      mul_nonneg (hM.laplacianWeightMatrix_nonneg p r) (sq_nonneg _)).mp
      (h p (Finset.mem_univ p)) q (Finset.mem_univ q)
    have hw : 0 < laplacianWeightMatrix M p q := (hM.laplacianGraph_adj_iff_weight_pos p q).mp hadj
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp hpq).resolve_left hw.ne'))
  · by_cases hw : laplacianWeightMatrix M p q = 0
    · rw [hw, zero_mul]
    · have hpos : 0 < laplacianWeightMatrix M p q :=
        lt_of_le_of_ne (hM.laplacianWeightMatrix_nonneg p q) (Ne.symm hw)
      simp [h p q ((hM.laplacianGraph_adj_iff_weight_pos p q).mpr hpos)]

/-- `M *ᵥ x = 0` iff `x` is equal across every edge of `laplacianGraph M`. -/
theorem mulVec_eq_zero_iff_forall_adj (hM : IsWeightedGraphLaplacian M) (x : V → ℝ) :
    M *ᵥ x = 0 ↔ ∀ p q : V, (laplacianGraph M).Adj p q → x p = x q := by
  rw [← hM.posSemidef.dotProduct_mulVec_zero_iff, star_trivial,
    hM.dotProduct_mulVec_eq_zero_iff_forall_adj]

/-- `M *ᵥ x = 0` iff `x` is constant on every connected component of `laplacianGraph M`. -/
theorem mulVec_eq_zero_iff_forall_reachable (hM : IsWeightedGraphLaplacian M) (x : V → ℝ) :
    M *ᵥ x = 0 ↔ ∀ p q : V, (laplacianGraph M).Reachable p q → x p = x q := by
  classical
  conv_lhs => rw [← hM.toResistorNetwork_laplacianMatrix]
  rw [hM.laplacianGraph_eq_supportGraph]
  exact hM.toResistorNetwork.laplacianMatrix_mulVec_eq_zero_iff x

/-- The kernel of `M.toLin'` equals the span of the connected-component indicator vectors of
`laplacianGraph M`. -/
theorem ker_toLin'_eq_span_connectedComponent_indicator [DecidableEq V]
    (hM : IsWeightedGraphLaplacian M) :
    LinearMap.ker M.toLin' =
      Submodule.span ℝ
        (Set.range fun c : (laplacianGraph M).ConnectedComponent ↦ blockIndicatorVec c.supp) := by
  apply le_antisymm
  · intro x hx
    rw [LinearMap.mem_ker, Matrix.toLin'_apply, hM.mulVec_eq_zero_iff_forall_reachable] at hx
    let g : (laplacianGraph M).ConnectedComponent → ℝ := Quot.lift x hx
    have hxg : x = ∑ c : (laplacianGraph M).ConnectedComponent, g c • blockIndicatorVec c.supp := by
      classical
      ext v
      rw [Finset.sum_apply, Finset.sum_eq_single ((laplacianGraph M).connectedComponentMk v)]
      · have hmem : v ∈ ((laplacianGraph M).connectedComponentMk v).supp :=
          SimpleGraph.ConnectedComponent.connectedComponentMk_mem
        rw [Pi.smul_apply, blockIndicatorVec_of_mem hmem, smul_eq_mul, mul_one]; rfl
      · exact fun c _ hc ↦ by simp [blockIndicatorVec_of_notMem (show v ∉ c.supp by simp [hc.symm])]
      · exact fun habs ↦ absurd (Finset.mem_univ _) habs
    classical
    rw [hxg]; exact sum_mem fun c _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨c, rfl⟩)
  · rw [Submodule.span_le]; rintro _ ⟨c, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, Matrix.toLin'_apply,
      hM.mulVec_eq_zero_iff_forall_reachable]
    intro p q hpq; have hmk := SimpleGraph.ConnectedComponent.eq.mpr hpq
    by_cases hp : p ∈ c.supp
    · have hq : q ∈ c.supp := by simpa [SimpleGraph.ConnectedComponent.mem_supp_iff, ← hmk] using hp
      simp [hp, hq]
    · have hq : q ∉ c.supp := by simpa [SimpleGraph.ConnectedComponent.mem_supp_iff, ← hmk] using hp
      simp [hp, hq]

/-- The nullity of `M` equals `Nat.card (laplacianGraph M).ConnectedComponent`. -/
theorem finrank_ker_toLin'_eq_ncard_connectedComponent [DecidableEq V]
    (hM : IsWeightedGraphLaplacian M) :
    Module.finrank ℝ (LinearMap.ker M.toLin') =
      Nat.card (laplacianGraph M).ConnectedComponent := by
  classical
  let hP := indexedPartitionConnectedComponent (laplacianGraph M)
  have hli : LinearIndependent ℝ
      (fun c : (laplacianGraph M).ConnectedComponent ↦ blockIndicatorVec c.supp) := by
    rw [linearIndependent_iff']; intro s g hg c hc
    have eval_at := congr_fun hg (hP.some c)
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at eval_at
    rw [Finset.sum_eq_single c] at eval_at
    · simpa [blockIndicatorVec_of_mem (hP.some_mem c)] using eval_at
    · intro d _ hdc
      have hnot : hP.some c ∉ d.supp := by
        rw [hP.mem_iff_index_eq, hP.index_some]; exact hdc.symm
      simp [blockIndicatorVec_of_notMem hnot]
    · exact fun habs ↦ absurd hc habs
  rw [hM.ker_toLin'_eq_span_connectedComponent_indicator, finrank_span_eq_card hli,
    Nat.card_eq_fintype_card]

/-- The nullity of `M` equals `Fintype.card (laplacianGraph M).ConnectedComponent`. -/
theorem finrank_ker_toLin'_eq_card_connectedComponent [DecidableEq V]
    (hM : IsWeightedGraphLaplacian M) :
    Module.finrank ℝ (LinearMap.ker M.toLin') =
      Fintype.card (laplacianGraph M).ConnectedComponent := by
  rw [hM.finrank_ker_toLin'_eq_ncard_connectedComponent, Nat.card_eq_fintype_card]

/-- On a nonempty finite vertex set, `laplacianGraph M` is connected iff
`LinearMap.ker M.toLin' = ℝ ∙ 1`. -/
theorem connected_laplacianGraph_iff_ker_eq_span_one [Nonempty V] [DecidableEq V]
    (hM : IsWeightedGraphLaplacian M) :
    (laplacianGraph M).Connected ↔ LinearMap.ker M.toLin' = ℝ ∙ (1 : V → ℝ) := by
  refine ⟨fun hconn ↦ le_antisymm ?_ ?_, fun hker ↦ SimpleGraph.Connected.mk fun u v ↦ ?_⟩
  · intro x hx
    rw [LinearMap.mem_ker, Matrix.toLin'_apply, hM.mulVec_eq_zero_iff_forall_reachable] at hx
    obtain ⟨v₀⟩ := ‹Nonempty V›
    exact Submodule.mem_span_singleton.mpr ⟨x v₀, funext fun v ↦ by
      simpa using (hx v v₀ (hconn v v₀)).symm⟩
  · rw [Submodule.span_singleton_le_iff_mem, LinearMap.mem_ker, Matrix.toLin'_apply]
    exact hM.mulVec_one
  · let c := (laplacianGraph M).connectedComponentMk u
    have hmem : blockIndicatorVec c.supp ∈ LinearMap.ker M.toLin' := by
      rw [hM.ker_toLin'_eq_span_connectedComponent_indicator]; exact Submodule.subset_span ⟨c, rfl⟩
    rw [hker, Submodule.mem_span_singleton] at hmem; obtain ⟨α, hα⟩ := hmem
    have hu : α = 1 := by
      simpa [c, SimpleGraph.ConnectedComponent.connectedComponentMk_mem] using congr_fun hα u
    have hv : blockIndicatorVec c.supp v = 1 := by simpa [hu] using (congr_fun hα v).symm
    by_contra hnr
    have hv_not : v ∉ c.supp := by
      simpa [c, SimpleGraph.ConnectedComponent.mem_supp_iff, SimpleGraph.ConnectedComponent.eq,
        SimpleGraph.reachable_comm] using hnr
    rw [blockIndicatorVec_of_notMem hv_not] at hv; norm_num at hv

/-- On a nonempty finite vertex set, the smallest ascending eigenvalue of `M` is `0`. -/
theorem ascEigenvalues_zero_eq_zero [Nonempty V] [DecidableEq V]
    (hM : IsWeightedGraphLaplacian M) :
    ascEigenvalues hM.posSemidef.isHermitian ⟨0, Fintype.card_pos⟩ = 0 := by
  by_contra hne
  have hpos := lt_of_le_of_ne (ascEigenvalues_nonneg hM.posSemidef _) (Ne.symm hne)
  have h0 := (finrank_ker_toLin'_le_iff_ascEigenvalues_pos hM.posSemidef Fintype.card_pos).mpr hpos
  rw [hM.finrank_ker_toLin'_eq_card_connectedComponent] at h0
  have hcpos : 0 < Fintype.card (laplacianGraph M).ConnectedComponent := Fintype.card_pos; omega

/-- For `2 ≤ Fintype.card V`, `laplacianGraph M` is connected iff $\lambda_2(M) > 0$. -/
theorem connected_laplacianGraph_iff_ascEigenvalues_one_pos [DecidableEq V]
    (hM : IsWeightedGraphLaplacian M) (hcard : 2 ≤ Fintype.card V) :
    (laplacianGraph M).Connected ↔ 0 < ascEigenvalues hM.posSemidef.isHermitian ⟨1, hcard⟩ := by
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  rw [← finrank_ker_toLin'_le_iff_ascEigenvalues_pos hM.posSemidef hcard,
    hM.finrank_ker_toLin'_eq_card_connectedComponent]
  refine ⟨fun hconn ↦ ?_, fun hle ↦ SimpleGraph.Connected.mk fun u v ↦ ?_⟩
  · have : Subsingleton (laplacianGraph M).ConnectedComponent :=
      ⟨SimpleGraph.ConnectedComponent.ind₂ fun a b ↦
        SimpleGraph.ConnectedComponent.eq.mpr (hconn a b)⟩
    exact Fintype.card_le_one_iff_subsingleton.mpr inferInstance
  · have hsub : Subsingleton (laplacianGraph M).ConnectedComponent :=
      Fintype.card_le_one_iff_subsingleton.mp hle
    exact SimpleGraph.ConnectedComponent.eq.mp (Subsingleton.elim _ _)

end IsWeightedGraphLaplacian

end IndicatorAndNullspace

end Papers.arxiv_2608_18128
