module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gabriel Samberg, YoonHaeng Hur, Yuehaw
   Khoo, Nir Sharon, "Cluster-Aware Matching via Laplacian Optimal Transport", arXiv:2607.16178
   (v1), https://arxiv.org/abs/2607.16178. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.Rank
public import Papers.arxiv_2607_16178.Defs

/-!
# Graph Partitions, Ratio Cut, Block Averaging, and Refined Simultaneous Clustering

This module formalizes index and connected-component partitions, the graph ratio-cut trace
identity, row and column block-averaging operators, nonnegative matrix rank, spectral projection
definitions, and the Refined Simultaneous Clustering (RSC) switch-matrix and degree-marginal
constructions of Sections 2.1, 2.3, 3, and 4 of Samberg, Hur, Khoo, and Sharon,
`arXiv:2607.16178v1`, under standard Lean axioms.

## Main declarations

- **Partitions and similarity graphs**:
  `IsIndexPartition`, `similarityGraph`, `IsComponentPartition`, `IsBlockConstant`.
- **Ratio cut and block averaging**:
  `partitionIndicatorMatrix`, `transpose_mul_partitionIndicatorMatrix`, `ratioCut`,
  `ratioCut_eq_inner_outLaplacian`, `blockAvgMatrix`, `rowBlockAvg`, `colBlockAvg`.
- **Nonnegative rank and spectral projections**:
  `nonnegRank`, `nonnegRank_zero`, `nonnegRank_eq_zero_iff`, `nonnegRank_pos_of_ne_zero`,
  `IsAscendingEigenDecomp`, `spectralSubmatrix`, `spectralProj`.
- **Refined Simultaneous Clustering (RSC)**:
  `switchMatrix`, `refinedSimilarity`, `isSymm_refinedSimilarity`,
  `isNonnegWeightMatrix_refinedSimilarity`, `posSemidef_outLaplacian_refinedSimilarity`,
  `degreeMarginal`, `degreeMarginal_mem_probSimplex`.

## Source correspondence

- Section `\ref{sec:preliminaries}` (`main.tex` L190–207):
  `partitionIndicatorMatrix`, `transpose_mul_partitionIndicatorMatrix`, `ratioCut`,
  `ratioCut_eq_inner_outLaplacian`.
- Section `\ref{sec:low_rank_LapOT}` (`main.tex` L247–250, `\eqref{eq:non_negative_rank}`):
  `nonnegRank`.
- Section `\ref{sec:theory}` (`main.tex` L295–305):
  `IsComponentPartition`, `IsBlockConstant`, `rowBlockAvg`, `colBlockAvg`,
  `IsAscendingEigenDecomp`, `spectralSubmatrix`, `spectralProj`.
- Section `\ref{sec:rsc}` (`main.tex` L534–585, `\eqref{eq:switch_X}`, `\eqref{eq:switch_Y}`):
  `switchMatrix`, `refinedSimilarity`, `degreeMarginal`, `degreeMarginal_mem_probSimplex`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2607_16178

open Matrix
open scoped Matrix.Norms.Frobenius RealInnerProductSpace

/-! ### 1. Index Partitions, Similarity Graphs, and Connected-Component Partitions -/

/-- A family `A : Fin r → Finset ι` is a partition of an index type `ι` into `r` nonempty,
pairwise disjoint blocks covering `ι`. -/
def IsIndexPartition {ι : Type*} {r : ℕ} (A : Fin r → Finset ι) : Prop :=
  (∀ α, (A α).Nonempty) ∧ Pairwise (fun α β ↦ Disjoint (A α) (A β)) ∧ ∀ i : ι, ∃ α, i ∈ A α

theorem isIndexPartition_iff {ι : Type*} {r : ℕ} {A : Fin r → Finset ι} :
    IsIndexPartition A ↔
      (∀ α, (A α).Nonempty) ∧ Pairwise (fun α β ↦ Disjoint (A α) (A β)) ∧
        ∀ i : ι, ∃ α, i ∈ A α := by
  rfl

/-- Every element of `ι` belongs to a unique block of an `IsIndexPartition`. -/
theorem IsIndexPartition.existsUnique_mem {ι : Type*} {r : ℕ}
    {A : Fin r → Finset ι} (hA : IsIndexPartition A) (i : ι) :
    ∃! α : Fin r, i ∈ A α := by
  rcases hA.2.2 i with ⟨α, hiα⟩
  refine ⟨α, hiα, fun β hiβ ↦ ?_⟩
  by_contra hne
  exact Finset.disjoint_left.mp (hA.2.1 (Ne.symm hne)) hiα hiβ

/-- Two block indices of an `IsIndexPartition` coincide whenever they share an element. -/
theorem IsIndexPartition.eq_of_mem_of_mem {ι : Type*} {r : ℕ}
    {A : Fin r → Finset ι} (hA : IsIndexPartition A) {α β : Fin r} {i : ι}
    (hα : i ∈ A α) (hβ : i ∈ A β) : α = β := by
  by_contra hne
  exact Finset.disjoint_left.mp (hA.2.1 hne) hα hβ

/-- Decompose a sum over `Finset.univ` into sums over the blocks of an `IsIndexPartition`. -/
theorem IsIndexPartition.sum_blocks {ι M : Type*} [Fintype ι] [AddCommMonoid M] {r : ℕ}
    {A : Fin r → Finset ι} (hA : IsIndexPartition A) (f : ι → M) :
    ∑ α : Fin r, ∑ i ∈ A α, f i = ∑ i : ι, f i := by
  classical
  rw [← Finset.sum_biUnion (fun α _ β _ hne ↦ hA.2.1 hne)]
  have huniv : Finset.univ.biUnion A = Finset.univ := by
    ext i
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true]
    exact hA.2.2 i
  rw [huniv]

/-- The undirected similarity graph induced by a similarity matrix `K : Matrix ι ι ℝ`, with an
edge between distinct vertices `i ≠ i'` whenever `0 < K i i'` or `0 < K i' i`. -/
def similarityGraph {ι : Type*} (K : Matrix ι ι ℝ) : SimpleGraph ι :=
  K.supportDigraph.toSimpleGraphInclusive

/-- For a symmetric similarity matrix `K`, distinct vertices `i` and `i'` are adjacent in
`similarityGraph K` if and only if `0 < K i i'`. -/
@[simp]
theorem similarityGraph_adj_of_isSymm {ι : Type*} {K : Matrix ι ι ℝ} (hK : K.IsSymm)
    (i i' : ι) :
    (similarityGraph K).Adj i i' ↔ i ≠ i' ∧ 0 < K i i' := by
  change (SimpleGraph.fromRel K.supportDigraph.Adj).Adj i i' ↔ i ≠ i' ∧ 0 < K i i'
  rw [SimpleGraph.fromRel_adj, Matrix.supportDigraph_adj, Matrix.supportDigraph_adj,
    hK.apply i' i, or_self]

/-- `A : Fin r → Finset ι` is the connected-component partition of `G : SimpleGraph ι` if `A`
enumerates the supports of the `r` connected components of `G` bijectively. -/
def IsComponentPartition {ι : Type*} (G : SimpleGraph ι) {r : ℕ}
    (A : Fin r → Finset ι) : Prop :=
  ∃ e : Fin r ≃ G.ConnectedComponent, ∀ α, (A α : Set ι) = (e α).supp

theorem isComponentPartition_iff {ι : Type*} {G : SimpleGraph ι} {r : ℕ}
    {A : Fin r → Finset ι} :
    IsComponentPartition G A ↔
      ∃ e : Fin r ≃ G.ConnectedComponent, ∀ α, (A α : Set ι) = (e α).supp := by
  rfl

/-- Every connected-component partition is an `IsIndexPartition`. -/
theorem IsComponentPartition.isIndexPartition {ι : Type*} {G : SimpleGraph ι}
    {r : ℕ} {A : Fin r → Finset ι} (hA : IsComponentPartition G A) :
    IsIndexPartition A := by
  rcases hA with ⟨e, he⟩
  refine ⟨fun α ↦ ?_, fun α β hne ↦ ?_, fun i ↦ ?_⟩
  · rw [← Finset.coe_nonempty, he α]
    exact (e α).nonempty_supp
  · change Disjoint (A α) (A β)
    rw [← Finset.disjoint_coe, he α, he β, Set.disjoint_left]
    intro i hiα hiβ
    rw [SimpleGraph.ConnectedComponent.mem_supp_iff] at hiα hiβ
    exact hne (e.injective (hiα.symm.trans hiβ))
  · refine ⟨e.symm (G.connectedComponentMk i), ?_⟩
    rw [← Finset.mem_coe, he, SimpleGraph.ConnectedComponent.mem_supp_iff,
      Equiv.apply_symm_apply]

/-- If `IsComponentPartition G A` holds for `A : Fin r → Finset ι`, then `G` has `r` connected
components. -/
theorem IsComponentPartition.card_connectedComponent_eq {ι : Type*}
    {G : SimpleGraph ι} [Fintype G.ConnectedComponent] {r : ℕ} {A : Fin r → Finset ι}
    (hA : IsComponentPartition G A) :
    Fintype.card G.ConnectedComponent = r := by
  rcases hA with ⟨e, _⟩
  simpa using (Fintype.card_congr e).symm

/-- Two vertices lie in the same block of `A` under `IsComponentPartition G A` iff they are
reachable in `G`. -/
theorem IsComponentPartition.same_block_iff_reachable {ι : Type*}
    {G : SimpleGraph ι} {r : ℕ} {A : Fin r → Finset ι} (hA : IsComponentPartition G A)
    (i i' : ι) :
    (∃ α : Fin r, i ∈ A α ∧ i' ∈ A α) ↔ G.Reachable i i' := by
  rcases hA with ⟨e, he⟩
  constructor
  · rintro ⟨α, hi, hi'⟩
    rw [← Finset.mem_coe, he α, SimpleGraph.ConnectedComponent.mem_supp_iff] at hi hi'
    exact SimpleGraph.ConnectedComponent.exact (hi.trans hi'.symm)
  · intro hreach
    refine ⟨e.symm (G.connectedComponentMk i), ?_, ?_⟩
    · rw [← Finset.mem_coe, he, SimpleGraph.ConnectedComponent.mem_supp_iff,
        Equiv.apply_symm_apply]
    · rw [← Finset.mem_coe, he, SimpleGraph.ConnectedComponent.mem_supp_iff,
        Equiv.apply_symm_apply, SimpleGraph.ConnectedComponent.eq]
      exact hreach.symm

/-- A vector `v : ι → α` is block-constant with respect to a family `A : Fin r → Finset ι` if `v`
takes equal values on any two indices in the same block `A γ`. -/
def IsBlockConstant {ι α : Type*} {r : ℕ} (A : Fin r → Finset ι) (v : ι → α) : Prop :=
  ∀ γ : Fin r, ∀ i ∈ A γ, ∀ i' ∈ A γ, v i = v i'

@[simp]
theorem isBlockConstant_iff {ι α : Type*} {r : ℕ} {A : Fin r → Finset ι} {v : ι → α} :
    IsBlockConstant A v ↔ ∀ γ : Fin r, ∀ i ∈ A γ, ∀ i' ∈ A γ, v i = v i' := by
  rfl

/-- Under `IsComponentPartition G A`, `IsBlockConstant A v` is equivalent to constancy along
`G.Reachable`. -/
theorem IsComponentPartition.isBlockConstant_iff_reachable {ι α : Type*}
    {G : SimpleGraph ι} {r : ℕ} {A : Fin r → Finset ι} (hA : IsComponentPartition G A)
    (v : ι → α) :
    IsBlockConstant A v ↔ ∀ i i' : ι, G.Reachable i i' → v i = v i' := by
  constructor
  · intro hbc i i' hreach
    rcases (hA.same_block_iff_reachable i i').mpr hreach with ⟨γ, hi, hi'⟩
    exact hbc γ i hi i' hi'
  · intro hreach γ i hi i' hi'
    exact hreach i i' ((hA.same_block_iff_reachable i i').mp ⟨γ, hi, hi'⟩)

/-! ### 2. Ratio Cut and Block-Averaging Operators -/

/-- The scaled partition indicator matrix $P \in \mathbb{R}^{\iota \times k}$ with
$P_{ij} = 1/\sqrt{|\mathcal{I}_j|}$ if $i \in \mathcal{I}_j$ and $0$ otherwise. -/
noncomputable def partitionIndicatorMatrix {ι : Type*} {k : ℕ}
    (I : Fin k → Finset ι) : Matrix ι (Fin k) ℝ :=
  Matrix.of fun i j ↦ by
    classical exact if i ∈ I j then (Real.sqrt ((I j).card : ℝ))⁻¹ else 0

theorem partitionIndicatorMatrix_def {ι : Type*} [DecidableEq ι] {k : ℕ}
    (I : Fin k → Finset ι) (i : ι) (j : Fin k) :
    partitionIndicatorMatrix I i j =
      if i ∈ I j then (Real.sqrt ((I j).card : ℝ))⁻¹ else 0 := by
  unfold partitionIndicatorMatrix
  simp only [Matrix.of_apply]
  congr!

@[simp]
theorem partitionIndicatorMatrix_apply_of_mem {ι : Type*} {k : ℕ}
    {I : Fin k → Finset ι} {i : ι} {j : Fin k} (hi : i ∈ I j) :
    partitionIndicatorMatrix I i j = (Real.sqrt ((I j).card : ℝ))⁻¹ := by
  classical simp [partitionIndicatorMatrix_def, hi]

@[simp]
theorem partitionIndicatorMatrix_apply_of_notMem {ι : Type*} {k : ℕ}
    {I : Fin k → Finset ι} {i : ι} {j : Fin k} (hi : i ∉ I j) :
    partitionIndicatorMatrix I i j = 0 := by
  classical simp [partitionIndicatorMatrix_def, hi]

/-- For any partition `I` into nonempty disjoint blocks, the columns of
`partitionIndicatorMatrix I` are orthonormal: $P^\top P = I_k$. -/
theorem transpose_mul_partitionIndicatorMatrix {ι : Type*} [Fintype ι] {k : ℕ}
    {I : Fin k → Finset ι} (hI : IsIndexPartition I) :
    (partitionIndicatorMatrix I)ᵀ * partitionIndicatorMatrix I = 1 := by
  classical
  ext j j'
  rw [Matrix.mul_apply]
  by_cases hjj' : j = j'
  · subst hjj'
    simp only [Matrix.transpose_apply, Matrix.one_apply_eq, partitionIndicatorMatrix_def]
    have hcard_pos : (0 : ℝ) < ((I j).card : ℝ) := Nat.cast_pos.mpr (hI.1 j).card_pos
    have hite : ∀ i : ι,
        (if i ∈ I j then (Real.sqrt ((I j).card : ℝ))⁻¹ else 0) *
          (if i ∈ I j then (Real.sqrt ((I j).card : ℝ))⁻¹ else 0) =
        if i ∈ I j then
          (Real.sqrt ((I j).card : ℝ))⁻¹ * (Real.sqrt ((I j).card : ℝ))⁻¹
        else 0 := fun i ↦ by split_ifs <;> ring
    simp_rw [hite]
    rw [← Finset.sum_filter]
    have hfilt : Finset.univ.filter (· ∈ I j) = I j := by ext i; simp
    rw [hfilt, Finset.sum_const, nsmul_eq_mul, ← mul_inv, Real.mul_self_sqrt hcard_pos.le,
      mul_inv_cancel₀ hcard_pos.ne']
  · simp only [Matrix.transpose_apply, Matrix.one_apply_ne hjj']
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    by_cases hij : i ∈ I j
    · have hij' : i ∉ I j' := Finset.disjoint_left.mp (hI.2.1 hjj') hij
      rw [partitionIndicatorMatrix_apply_of_notMem hij', mul_zero]
    · rw [partitionIndicatorMatrix_apply_of_notMem hij, zero_mul]

/-- The graph ratio cut
$\sum_{j=1}^k \frac{\sum_{i \in \mathcal{I}_j, i' \notin \mathcal{I}_j} K_{ii'}}{|\mathcal{I}_j|}$
of a partition `I : Fin k → Finset ι` with respect to similarity matrix `K`. -/
noncomputable def ratioCut {ι : Type*} [Fintype ι] {k : ℕ}
    (K : Matrix ι ι ℝ) (I : Fin k → Finset ι) : ℝ := by
  classical exact ∑ j : Fin k, (∑ i ∈ I j, ∑ i' ∈ (I j)ᶜ, K i i') / ((I j).card : ℝ)

theorem ratioCut_def {ι : Type*} [Fintype ι] [DecidableEq ι] {k : ℕ}
    (K : Matrix ι ι ℝ) (I : Fin k → Finset ι) :
    ratioCut K I = ∑ j : Fin k, (∑ i ∈ I j, ∑ i' ∈ (I j)ᶜ, K i i') / ((I j).card : ℝ) := by
  unfold ratioCut
  congr!

/-- Ratio-cut trace identity from Section 2.1: for any symmetric similarity matrix `K` and
partition `I` into nonempty blocks, `ratioCut K I = ⟪P, K.outLaplacian * P⟫`, where
`P = partitionIndicatorMatrix I` and `K.outLaplacian = diag(K 1) - K`. -/
theorem ratioCut_eq_inner_outLaplacian {ι : Type*} [Fintype ι] [DecidableEq ι] {k : ℕ}
    {K : Matrix ι ι ℝ} (hK : K.IsSymm) {I : Fin k → Finset ι} (hI : IsIndexPartition I) :
    ratioCut K I =
      ⟪partitionIndicatorMatrix I, K.outLaplacian * partitionIndicatorMatrix I⟫ := by
  let P := partitionIndicatorMatrix I
  have hcol : ∀ j : Fin k, (Pᵀ * K.outLaplacian * P) j j =
      (∑ i ∈ I j, ∑ i' ∈ (I j)ᶜ, K i i') / ((I j).card : ℝ) := by
    intro j
    have hquad : (Pᵀ * K.outLaplacian * P) j j =
        (fun i ↦ P i j) ⬝ᵥ (K.outLaplacian *ᵥ fun i ↦ P i j) := by
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.mulVec, dotProduct,
        Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun i' _ ↦ by ring
    rw [hquad, Matrix.dotProduct_outLaplacian_mulVec_eq_dirichlet hK.isWeightBalanced]
    have hcard_pos : (0 : ℝ) < ((I j).card : ℝ) := Nat.cast_pos.mpr (hI.1 j).card_pos
    have hsq : ((Real.sqrt ((I j).card : ℝ))⁻¹) ^ 2 = ((I j).card : ℝ)⁻¹ := by
      rw [inv_pow, Real.sq_sqrt hcard_pos.le]
    have hsplit : ∑ i : ι, ∑ i' : ι, K i i' * (P i j - P i' j) ^ 2 =
        2 * (((I j).card : ℝ)⁻¹ * ∑ i ∈ I j, ∑ i' ∈ (I j)ᶜ, K i i') := by
      rw [← Finset.sum_add_sum_compl (I j)]
      have h1 : ∑ i ∈ I j, ∑ i' : ι, K i i' * (P i j - P i' j) ^ 2 =
          ((I j).card : ℝ)⁻¹ * ∑ i ∈ I j, ∑ i' ∈ (I j)ᶜ, K i i' := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        rw [← Finset.sum_add_sum_compl (I j), Finset.mul_sum]
        have hin : ∑ i' ∈ I j, K i i' * (P i j - P i' j) ^ 2 = 0 :=
          Finset.sum_eq_zero fun i' hi' ↦ by
            simp [P, partitionIndicatorMatrix_apply_of_mem hi,
              partitionIndicatorMatrix_apply_of_mem hi']
        have hout : ∑ i' ∈ (I j)ᶜ, K i i' * (P i j - P i' j) ^ 2 =
            ∑ i' ∈ (I j)ᶜ, ((I j).card : ℝ)⁻¹ * K i i' :=
          Finset.sum_congr rfl fun i' hi' ↦ by
            rw [Finset.mem_compl] at hi'
            simp [P, partitionIndicatorMatrix_apply_of_mem hi,
              partitionIndicatorMatrix_apply_of_notMem hi', hsq, mul_comm]
        rw [hin, zero_add, hout]
      have h2 : ∑ i ∈ (I j)ᶜ, ∑ i' : ι, K i i' * (P i j - P i' j) ^ 2 =
          ((I j).card : ℝ)⁻¹ * ∑ i ∈ I j, ∑ i' ∈ (I j)ᶜ, K i i' := by
        have h2a : ∑ i ∈ (I j)ᶜ, ∑ i' : ι, K i i' * (P i j - P i' j) ^ 2 =
            ∑ i ∈ (I j)ᶜ, ∑ i' ∈ I j, K i i' * ((I j).card : ℝ)⁻¹ := by
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          rw [Finset.mem_compl] at hi
          rw [← Finset.sum_add_sum_compl (I j)]
          have hin : ∑ i' ∈ I j, K i i' * (P i j - P i' j) ^ 2 =
              ∑ i' ∈ I j, K i i' * ((I j).card : ℝ)⁻¹ :=
            Finset.sum_congr rfl fun i' hi' ↦ by
              simp [P, partitionIndicatorMatrix_apply_of_notMem hi,
                partitionIndicatorMatrix_apply_of_mem hi', hsq]
          have hout : ∑ i' ∈ (I j)ᶜ, K i i' * (P i j - P i' j) ^ 2 = 0 :=
            Finset.sum_eq_zero fun i' hi' ↦ by
              rw [Finset.mem_compl] at hi'
              simp [P, partitionIndicatorMatrix_apply_of_notMem hi,
                partitionIndicatorMatrix_apply_of_notMem hi']
          rw [hin, hout, add_zero]
        rw [h2a, Finset.sum_comm, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i' _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [hK.apply i i', mul_comm]
      rw [h1, h2]
      ring
    rw [hsplit]
    ring
  have htr : ⟪P, K.outLaplacian * P⟫ = ∑ j : Fin k, (Pᵀ * K.outLaplacian * P) j j := by
    rw [Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
      Matrix.conjTranspose_eq_transpose_of_trivial, ← Matrix.mul_assoc]
    rfl
  rw [ratioCut_def, htr]
  exact Finset.sum_congr rfl fun j _ ↦ (hcol j).symm

/-- The symmetric block-averaging matrix $B \in \mathbb{R}^{\iota \times \iota}$ associated with a
family `A : Fin r → Finset ι`, with entry $1/|A_\alpha|$ when `i, i' ∈ A α` and `0` otherwise. -/
noncomputable def blockAvgMatrix {ι : Type*} {r : ℕ}
    (A : Fin r → Finset ι) : Matrix ι ι ℝ :=
  Matrix.of fun i i' ↦ by
    classical exact ∑ α : Fin r, if i ∈ A α ∧ i' ∈ A α then (((A α).card : ℝ))⁻¹ else 0

theorem blockAvgMatrix_def {ι : Type*} [DecidableEq ι] {r : ℕ}
    (A : Fin r → Finset ι) (i i' : ι) :
    blockAvgMatrix A i i' =
      ∑ α : Fin r, if i ∈ A α ∧ i' ∈ A α then (((A α).card : ℝ))⁻¹ else 0 := by
  unfold blockAvgMatrix
  simp only [Matrix.of_apply]
  congr!

/-- `blockAvgMatrix A` is symmetric for any block family `A`. -/
theorem isSymm_blockAvgMatrix {ι : Type*} {r : ℕ} (A : Fin r → Finset ι) :
    (blockAvgMatrix A).IsSymm := by
  classical
  ext i i'
  simp only [Matrix.transpose_apply, blockAvgMatrix_def]
  exact Finset.sum_congr rfl fun α _ ↦ by simp [and_comm]

/-- Every entry of `blockAvgMatrix A` is nonnegative. -/
theorem blockAvgMatrix_nonneg {ι : Type*} {r : ℕ} (A : Fin r → Finset ι) (i i' : ι) :
    0 ≤ blockAvgMatrix A i i' := by
  classical
  rw [blockAvgMatrix_def]
  exact Finset.sum_nonneg fun α _ ↦ by split_ifs <;> positivity

/-- Evaluation of `blockAvgMatrix A i i'` when `i ∈ A α` for an `IsIndexPartition A`. -/
theorem blockAvgMatrix_apply_of_mem {ι : Type*} [DecidableEq ι] {r : ℕ}
    {A : Fin r → Finset ι} (hA : IsIndexPartition A) {α : Fin r} {i : ι} (hi : i ∈ A α)
    (i' : ι) :
    blockAvgMatrix A i i' = if i' ∈ A α then (((A α).card : ℝ))⁻¹ else 0 := by
  rw [blockAvgMatrix_def, Finset.sum_eq_single α]
  · simp [hi]
  · intro β _ hβ
    have hni : i ∉ A β := Finset.disjoint_left.mp (hA.2.1 hβ.symm) hi
    simp [hni]
  · intro habs
    exact absurd (Finset.mem_univ α) habs

/-- Row-wise block averaging of `M : Matrix ι κ ℝ` with respect to `A : Fin r → Finset ι`. -/
noncomputable def rowBlockAvg {ι κ : Type*} [Fintype ι] {r : ℕ}
    (A : Fin r → Finset ι) (M : Matrix ι κ ℝ) : Matrix ι κ ℝ :=
  blockAvgMatrix A * M

theorem rowBlockAvg_def {ι κ : Type*} [Fintype ι] {r : ℕ}
    (A : Fin r → Finset ι) (M : Matrix ι κ ℝ) :
    rowBlockAvg A M = blockAvgMatrix A * M := by
  rfl

/-- Column-wise block averaging of `M : Matrix ι κ ℝ` with respect to `B : Fin s → Finset κ`. -/
noncomputable def colBlockAvg {ι κ : Type*} [Fintype κ] {s : ℕ}
    (B : Fin s → Finset κ) (M : Matrix ι κ ℝ) : Matrix ι κ ℝ :=
  M * blockAvgMatrix B

theorem colBlockAvg_def {ι κ : Type*} [Fintype κ] {s : ℕ}
    (B : Fin s → Finset κ) (M : Matrix ι κ ℝ) :
    colBlockAvg B M = M * blockAvgMatrix B := by
  rfl

/-- Explicit block-mean formula for `rowBlockAvg A M i j` when `i ∈ A α`. -/
theorem rowBlockAvg_apply_of_mem {ι κ : Type*} [Fintype ι] {r : ℕ}
    {A : Fin r → Finset ι} (hA : IsIndexPartition A) {α : Fin r} {i : ι} (hi : i ∈ A α)
    (M : Matrix ι κ ℝ) (j : κ) :
    rowBlockAvg A M i j = (∑ i' ∈ A α, M i' j) / ((A α).card : ℝ) := by
  classical
  rw [rowBlockAvg_def, Matrix.mul_apply]
  have hrew : ∀ i' : ι, blockAvgMatrix A i i' * M i' j =
      if i' ∈ A α then (((A α).card : ℝ))⁻¹ * M i' j else 0 := fun i' ↦ by
    rw [blockAvgMatrix_apply_of_mem hA hi i']
    split_ifs <;> ring
  simp_rw [hrew]
  rw [← Finset.sum_filter]
  have hfilt : Finset.univ.filter (· ∈ A α) = A α := by ext x; simp
  rw [hfilt, ← Finset.mul_sum, div_eq_inv_mul]

/-- Explicit block-mean formula for `colBlockAvg B M i j` when `j ∈ B β`. -/
theorem colBlockAvg_apply_of_mem {ι κ : Type*} [Fintype κ] {s : ℕ}
    {B : Fin s → Finset κ} (hB : IsIndexPartition B) {β : Fin s} {j : κ} (hj : j ∈ B β)
    (M : Matrix ι κ ℝ) (i : ι) :
    colBlockAvg B M i j = (∑ j' ∈ B β, M i j') / ((B β).card : ℝ) := by
  classical
  rw [colBlockAvg_def, Matrix.mul_apply]
  have hrew : ∀ j' : κ, M i j' * blockAvgMatrix B j' j =
      if j' ∈ B β then M i j' * (((B β).card : ℝ))⁻¹ else 0 := fun j' ↦ by
    have hsym : blockAvgMatrix B j' j = blockAvgMatrix B j j' :=
      (isSymm_blockAvgMatrix B).apply j j'
    rw [hsym, blockAvgMatrix_apply_of_mem hB hj j']
    split_ifs <;> ring
  simp_rw [hrew]
  rw [← Finset.sum_filter]
  have hfilt : Finset.univ.filter (· ∈ B β) = B β := by ext x; simp
  rw [hfilt, ← Finset.sum_mul, div_eq_mul_inv]

/-! ### 3. Nonnegative Rank, Spectral Decomposition, and Refined Simultaneous Clustering -/

/-- The nonnegative matrix rank $\mathrm{rk}_+(M)$ from equation `(8)`: the minimum `r : ℕ` such
that `M` decomposes as a sum of `r` entrywise nonnegative rank-one matrices. For matrices with any
strictly negative entry, the defining set is empty and `Nat.sInf ∅ = 0` by totalization;
characterization theorems assume entrywise nonnegativity `∀ i j, 0 ≤ M i j`. -/
noncomputable def nonnegRank {ι κ : Type*} [Fintype κ]
    (M : Matrix ι κ ℝ) : ℕ :=
  sInf {r : ℕ | ∃ R : Fin r → Matrix ι κ ℝ,
    (∀ k i j, 0 ≤ R k i j) ∧ (∀ k, (R k).rank = 1) ∧ M = ∑ k, R k}

theorem nonnegRank_def {ι κ : Type*} [Fintype κ] (M : Matrix ι κ ℝ) :
    nonnegRank M = sInf {r : ℕ | ∃ R : Fin r → Matrix ι κ ℝ,
      (∀ k i j, 0 ≤ R k i j) ∧ (∀ k, (R k).rank = 1) ∧ M = ∑ k, R k} := by
  rfl

/-- Every matrix admitting a nonnegative rank-one decomposition is entrywise nonnegative. -/
theorem nonneg_of_eq_sum_nonneg_rank_one {ι κ : Type*} {r : ℕ} {M : Matrix ι κ ℝ}
    {R : Fin r → Matrix ι κ ℝ} (hR : ∀ k i j, 0 ≤ R k i j) (hM : M = ∑ k, R k)
    (i : ι) (j : κ) : 0 ≤ M i j := by
  rw [hM, Matrix.sum_apply]
  exact Finset.sum_nonneg fun k _ ↦ hR k i j

/-- The zero matrix has `nonnegRank 0 = 0`. -/
@[simp]
theorem nonnegRank_zero {ι κ : Type*} [Fintype κ] :
    nonnegRank (0 : Matrix ι κ ℝ) = 0 := by
  rw [nonnegRank_def]
  exact Nat.sInf_eq_zero.mpr (Or.inl ⟨Fin.elim0, fun k ↦ Fin.elim0 k, fun k ↦ Fin.elim0 k, by simp⟩)

private lemma rank_ne_zero_of_ne_zero_entry {ι κ : Type*} [Fintype κ] {R : Matrix ι κ ℝ}
    (hR : R ≠ 0) : R.rank ≠ 0 := by
  classical
  rcases (by by_contra hall; push Not at hall; exact hR (Matrix.ext hall) :
      ∃ i₀ : ι, ∃ j₀ : κ, R i₀ j₀ ≠ 0) with ⟨i₀, j₀, hij⟩
  have hmul : R.mulVecLin (Pi.single j₀ (1 : ℝ)) ≠ 0 := fun hz ↦ by
    have h0 := congrFun hz i₀
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Pi.zero_apply] at h0
    rw [Finset.sum_eq_single j₀ (fun _ _ hj ↦ by simp [hj]) (by simp)] at h0
    exact hij (by simpa using h0)
  exact (Module.finrank_pos_iff_exists_ne_zero.mpr
    ⟨⟨R.mulVecLin (Pi.single j₀ (1 : ℝ)), ⟨Pi.single j₀ (1 : ℝ), rfl⟩⟩,
      by simpa [Subtype.ext_iff] using hmul⟩).ne'

/-- For an entrywise nonnegative matrix `M`, `nonnegRank M = 0` if and only if `M = 0`. -/
theorem nonnegRank_eq_zero_iff {ι κ : Type*} [Finite ι] [Fintype κ] {M : Matrix ι κ ℝ}
    (hM : ∀ i j, 0 ≤ M i j) : nonnegRank M = 0 ↔ M = 0 := by
  classical
  have := Fintype.ofFinite ι
  refine ⟨fun h0 ↦ ?_, fun h0 ↦ h0 ▸ nonnegRank_zero⟩
  let S : Finset (ι × κ) := Finset.univ.filter fun p ↦ M p.1 p.2 ≠ 0
  let e : Fin S.card ≃ S := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
  let R₀ : Fin S.card → Matrix ι κ ℝ := fun k ↦
    Matrix.vecMulVec (Pi.single (e k).1.1 (1 : ℝ)) (Pi.single (e k).1.2 (M (e k).1.1 (e k).1.2))
  have hmem : S.card ∈ {r : ℕ | ∃ R : Fin r → Matrix ι κ ℝ,
      (∀ k i j, 0 ≤ R k i j) ∧ (∀ k, (R k).rank = 1) ∧ M = ∑ k, R k} := by
    refine ⟨R₀, fun k i j ↦ mul_nonneg ?_ ?_, fun k ↦ ?_, ?_⟩
    · by_cases hi : i = (e k).1.1 <;> simp [hi]
    · by_cases hj : j = (e k).1.2 <;> simp [hj, hM]
    · refine le_antisymm (Matrix.rank_vecMulVec_le _ _) (Nat.pos_of_ne_zero ?_)
      refine rank_ne_zero_of_ne_zero_entry fun h0R ↦ (Finset.mem_filter.mp (e k).2).2 ?_
      have hval := congrFun (congrFun h0R (e k).1.1) (e k).1.2
      simpa [R₀, Matrix.vecMulVec_apply] using hval
    · ext i j
      rw [Matrix.sum_apply, Equiv.sum_comp e (fun p : S ↦
        Matrix.vecMulVec (Pi.single p.1.1 (1 : ℝ)) (Pi.single p.1.2 (M p.1.1 p.1.2)) i j)]
      rw [Finset.sum_coe_sort S (fun p ↦
        Matrix.vecMulVec (Pi.single p.1 (1 : ℝ)) (Pi.single p.2 (M p.1 p.2)) i j)]
      simp only [Matrix.vecMulVec_apply, Pi.single_apply]
      by_cases hMij : M i j = 0
      · rw [hMij]; symm
        refine Finset.sum_eq_zero fun p hp ↦ ?_
        have hp' : M p.1 p.2 ≠ 0 := (Finset.mem_filter.mp hp).2
        split_ifs with hi hj
        · exact absurd (hi ▸ hj ▸ hMij) hp'
        · simp
        · simp
        · simp
      · have hp : (i, j) ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hMij⟩
        symm; rw [Finset.sum_eq_single (i, j) (fun p _ hne ↦ ?_) (fun hnot ↦ absurd hp hnot)]
        · simp
        · split_ifs with hi hj
          · exact absurd (Prod.ext hi.symm hj.symm) hne
          · simp
          · simp
          · simp
  rw [nonnegRank_def] at h0
  have h0mem := h0 ▸ Nat.sInf_mem (s := {r : ℕ | ∃ R : Fin r → Matrix ι κ ℝ,
      (∀ k i j, 0 ≤ R k i j) ∧ (∀ k, (R k).rank = 1) ∧ M = ∑ k, R k}) ⟨S.card, hmem⟩
  rcases h0mem with ⟨R, _, _, hMR⟩
  simpa using hMR

/-- Any nonzero entrywise nonnegative matrix has strictly positive nonnegative rank. -/
theorem nonnegRank_pos_of_ne_zero {ι κ : Type*} [Finite ι] [Fintype κ] {M : Matrix ι κ ℝ}
    (hM : ∀ i j, 0 ≤ M i j) (hMne : M ≠ 0) : 0 < nonnegRank M :=
  Nat.pos_of_ne_zero (mt (nonnegRank_eq_zero_iff hM).mp hMne)

/-- `IsAscendingEigenDecomp L Φ μ` states that $L = \Phi \mathrm{diag}(\mu) \Phi^\top$ is an
orthogonal eigendecomposition of `L : Matrix (Fin n) (Fin n) ℝ` with ascending eigenvalues
$\mu_0 \le \cdots \le \mu_{n-1}$. -/
structure IsAscendingEigenDecomp {n : ℕ} (L Φ : Matrix (Fin n) (Fin n) ℝ)
    (μ : Fin n → ℝ) : Prop where
  /-- Orthogonality of the eigenvector matrix `Φ`. -/
  orth : Φ ∈ Matrix.orthogonalGroup (Fin n) ℝ
  /-- Ascending order of the eigenvalues `μ`. -/
  mono : Monotone μ
  /-- Spectral factorization $L = \Phi \mathrm{diag}(\mu) \Phi^\top$. -/
  eq_mul_diagonal : L = Φ * Matrix.diagonal μ * Φᵀ

/-- The submatrix $\Phi_\ell \in \mathbb{R}^{n \times \ell}$ consisting of the first `ℓ` columns
of `Φ : Matrix (Fin n) (Fin n) ℝ`. -/
def spectralSubmatrix {n ℓ : ℕ} (Φ : Matrix (Fin n) (Fin n) ℝ) (hℓ : ℓ ≤ n) :
    Matrix (Fin n) (Fin ℓ) ℝ :=
  Φ.submatrix id (Fin.castLE hℓ)

@[simp]
theorem spectralSubmatrix_apply {n ℓ : ℕ} (Φ : Matrix (Fin n) (Fin n) ℝ) (hℓ : ℓ ≤ n)
    (i : Fin n) (k : Fin ℓ) :
    spectralSubmatrix Φ hℓ i k = Φ i (Fin.castLE hℓ k) := by
  rfl

/-- The spectral projection matrix $P_\ell = \Phi_\ell \Phi_\ell^\top \in \mathbb{R}^{n \times n}$
onto the span of the first `ℓ` columns of `Φ`. -/
def spectralProj {n ℓ : ℕ} (Φ : Matrix (Fin n) (Fin n) ℝ) (hℓ : ℓ ≤ n) :
    Matrix (Fin n) (Fin n) ℝ :=
  spectralSubmatrix Φ hℓ * (spectralSubmatrix Φ hℓ)ᵀ

theorem spectralProj_def {n ℓ : ℕ} (Φ : Matrix (Fin n) (Fin n) ℝ) (hℓ : ℓ ≤ n) :
    spectralProj Φ hℓ = spectralSubmatrix Φ hℓ * (spectralSubmatrix Φ hℓ)ᵀ := by
  rfl

/-- The binary switch matrix $\pi_{\mathsf{switch}} \in \{0, 1\}^{\iota \times \iota}$ induced by a
cluster assignment `c : ι → α`, with entry `1` when `c i = c j` and `0` otherwise
(equations `(14)` and `(15)`). -/
noncomputable def switchMatrix {ι α : Type*} (c : ι → α) : Matrix ι ι ℝ :=
  Matrix.of fun i j ↦ by classical exact if c i = c j then 1 else 0

theorem switchMatrix_def {ι α : Type*} [DecidableEq α] (c : ι → α) (i j : ι) :
    switchMatrix c i j = if c i = c j then 1 else 0 := by
  unfold switchMatrix
  simp only [Matrix.of_apply]
  congr!

/-- `switchMatrix c` is symmetric and entrywise nonnegative. -/
theorem isSymm_switchMatrix {ι α : Type*} (c : ι → α) :
    (switchMatrix c).IsSymm := by
  classical
  ext i j
  simp [switchMatrix_def, eq_comm]

/-- Every entry of `switchMatrix c` is nonnegative. -/
theorem switchMatrix_nonneg {ι α : Type*} (c : ι → α) (i j : ι) :
    0 ≤ switchMatrix c i j := by
  classical
  rw [switchMatrix_def]
  split_ifs <;> norm_num

/-- The refined similarity matrix $\tilde{K} = K \odot \pi_{\mathsf{switch}}$ from Step 4 of
Algorithm 1 (Refined Simultaneous Clustering). -/
noncomputable def refinedSimilarity {ι α : Type*} (K : Matrix ι ι ℝ) (c : ι → α) :
    Matrix ι ι ℝ :=
  Matrix.hadamard K (switchMatrix c)

theorem refinedSimilarity_def {ι α : Type*} (K : Matrix ι ι ℝ) (c : ι → α) :
    refinedSimilarity K c = Matrix.hadamard K (switchMatrix c) := by
  rfl

@[simp]
theorem refinedSimilarity_apply {ι α : Type*} [DecidableEq α] (K : Matrix ι ι ℝ) (c : ι → α)
    (i j : ι) :
    refinedSimilarity K c i j = K i j * (if c i = c j then 1 else 0) := by
  rw [refinedSimilarity_def, Matrix.hadamard_apply, switchMatrix_def]

/-- `refinedSimilarity K c` preserves symmetry of `K`. -/
theorem isSymm_refinedSimilarity {ι α : Type*} {K : Matrix ι ι ℝ} (hK : K.IsSymm) (c : ι → α) :
    (refinedSimilarity K c).IsSymm := by
  ext i j
  rw [Matrix.transpose_apply, refinedSimilarity_def, Matrix.hadamard_apply, Matrix.hadamard_apply,
    hK.apply j i, (isSymm_switchMatrix c).apply j i]

/-- `refinedSimilarity K c` preserves entrywise nonnegativity of `K`. -/
theorem isNonnegWeightMatrix_refinedSimilarity {ι α : Type*} {K : Matrix ι ι ℝ}
    (hK : K.IsNonnegWeightMatrix) (c : ι → α) :
    (refinedSimilarity K c).IsNonnegWeightMatrix := by
  intro i j
  rw [refinedSimilarity_def, Matrix.hadamard_apply]
  exact mul_nonneg (hK i j) (switchMatrix_nonneg c i j)

/-- The refined graph Laplacian $\tilde{L} = \mathrm{diag}(\tilde{K} 1) - \tilde{K}$ in Step 5 of
Algorithm 1 is positive semidefinite whenever `K` is symmetric and nonnegative. -/
theorem posSemidef_outLaplacian_refinedSimilarity {ι α : Type*} [Fintype ι] [DecidableEq ι]
    {K : Matrix ι ι ℝ} (hKsym : K.IsSymm) (hKnn : K.IsNonnegWeightMatrix) (c : ι → α) :
    (refinedSimilarity K c).outLaplacian.PosSemidef :=
  posSemidef_outLaplacian (isSymm_refinedSimilarity hKsym c)
    (isNonnegWeightMatrix_refinedSimilarity hKnn c)

/-- The degree-based marginal $a_i = \mathrm{deg}(X_i) / \sum_{i'} \mathrm{deg}(X_{i'})$ induced by
a similarity matrix `K : Matrix ι ι ℝ` from Section 4. -/
noncomputable def degreeMarginal {ι : Type*} [Fintype ι] (K : Matrix ι ι ℝ) : ι → ℝ :=
  fun i ↦ K.outWeight i / ∑ i', K.outWeight i'

theorem degreeMarginal_def {ι : Type*} [Fintype ι] (K : Matrix ι ι ℝ) (i : ι) :
    degreeMarginal K i = K.outWeight i / ∑ i', K.outWeight i' := by
  rfl

/-- When `K` has nonnegative weights and positive total degree sum, `degreeMarginal K` lies in the
probability simplex `probSimplex ι`. -/
theorem degreeMarginal_mem_probSimplex {ι : Type*} [Fintype ι] {K : Matrix ι ι ℝ}
    (hKnn : K.IsNonnegWeightMatrix) (hpos : 0 < ∑ i, K.outWeight i) :
    degreeMarginal K ∈ probSimplex ι := by
  rw [mem_probSimplex_iff]
  refine ⟨fun i ↦ div_nonneg (Matrix.outWeight_nonneg hKnn i) hpos.le, ?_⟩
  simp_rw [degreeMarginal_def]
  rw [← Finset.sum_div, div_self hpos.ne']

end Papers.arxiv_2607_16178
