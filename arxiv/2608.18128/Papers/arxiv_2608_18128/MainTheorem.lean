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

public import Papers.arxiv_2608_18128.Optimization

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

/-!
# Exact Prescribed Connected Components, Nullspace, and Spectral Gap

Main connected-component, nullspace, and spectral-gap theorems for the strengthened convex
semidefinite program $(P)$ in `arXiv:2608.18128` (`arXiv:2608.18128v1`):

1. **Blockwise reachability and exact-$k$ component criteria under $M U = 0$**:
   induced adjacency and reachability equivalences on `principalBlock C M j`, containment of
   every connected component of `laplacianGraph M` inside a unique prescribed block `C j` via
   `weakComponentBlockIndex`, and equivalences between having `Fintype.card ι` connected
   components, nullity `Fintype.card ι`, connectedness of every principal block, equality of
   component supports with `Set.range C`, and vanishing of the first `k` ascending eigenvalues
   with $\lambda_{k+1}(M) > 0$ when $k < n$.
2. **Exact components, nullspace, and block-diagonal spectrum for feasible matrices (`0 < ε`)**:
   internal kernel $\ker(M_j) = \mathrm{span}\{\mathbf{1}\}$, algebraic connectivity bound
   $\lambda_2(M_j) \ge \varepsilon$ for non-singleton blocks, internal connectedness of all
   prescribed blocks (singleton and non-singleton), component bijection
   `IsFeasibleProblemP.connectedComponentEquiv`, support equality with `Set.range C`, exact
   nullspace $\ker(M) = \mathrm{span}\{u_1, \dots, u_k\}$, `charpoly_blockDiagonal'`, multiset
   union of block eigenvalues, non-singleton block existence
   `exists_two_le_card_block_of_card_lt` (`univ_nonSingletonBlock_nonempty`), and exact
   spectral-gap identity $\lambda_{k+1}(M) = \min_{\{j : n_j \ge 2\}} \lambda_2(M_j) \ge
   \varepsilon > 0$.
3. **Nearest graph Laplacian with prescribed components (`nearestComponentLaplacian`)**:
   specialization of all topological, algebraic, and spectral conclusions to the unique global
   minimizer $M^\star$ of Problem $(P)$, plus the fixed-point criterion for weighted graph
   Laplacians.

## Source correspondence

Corresponds to `arXiv:2608.18128v1` (`latest_main_file.tex`):
* Section 5 Remark 5.3 (lines 684–697): `weakComponentBlockIndex`,
  `supp_subset_block_of_mul_blockIndicatorMatrix_eq_zero`,
  `weakFeasibleSet_card_connectedComponent_eq_iff_finrank_ker`,
  `weakFeasibleSet_card_connectedComponent_eq_iff_forall_connected`,
  `weakFeasibleSet_range_supp_eq_iff_forall_connected`,
  `weakFeasibleSet_range_supp_eq_iff_card_connectedComponent_eq`,
  `weakFeasibleSet_range_supp_eq_iff_ascEigenvalues`.
* Section 6 Theorem 6.1 (lines 709–886) and Corollary 6.2 (lines 888–897):
  `charpoly_blockDiagonal'`, `charpoly_eq_prod_principalBlock`,
  `map_ascEigenvalues_eq_sum_principalBlock`, `exists_two_le_card_block_of_card_lt`,
  `univ_nonSingletonBlock_nonempty`, `IsFeasibleProblemP.ker_principalBlock_eq_span_one`,
  `IsFeasibleProblemP.le_ascEigenvalues_one_principalBlock`,
  `IsFeasibleProblemP.connected_laplacianGraph_principalBlock`,
  `IsFeasibleProblemP.reachable_iff_same_block`, `IsFeasibleProblemP.connectedComponentEquiv`,
  `IsFeasibleProblemP.range_connectedComponent_supp_eq_range`,
  `IsFeasibleProblemP.ker_toLin'_eq_span_blockIndicatorVec`,
  `IsFeasibleProblemP.ascEigenvalues_card_eq_inf'`, `IsFeasibleProblemP.le_ascEigenvalues_card`,
  `connectedComponentEquiv_nearestComponentLaplacian`,
  `range_connectedComponent_supp_nearestComponentLaplacian`,
  `ker_nearestComponentLaplacian_eq_span_blockIndicatorVec`,
  `ascEigenvalues_card_nearestComponentLaplacian_eq_inf'`,
  `le_ascEigenvalues_card_nearestComponentLaplacian`,
  `nearestComponentLaplacian_exact_components_and_spectrum`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_18128

open scoped Matrix MatrixOrder

/-! ### 1. Blockwise Reachability and Exact-Component Criteria under Zero Cross-Block Edges -/

section BlockwiseReachability

variable {V ι : Type*}

/-- Adjacency in `laplacianGraph (principalBlock C M j)` coincides with adjacency in
`laplacianGraph M` between the underlying vertices in `V`. -/
theorem laplacianGraph_principalBlock_adj_iff (C : ι → Set V) (M : Matrix V V ℝ) (j : ι)
    (u v : C j) :
    (laplacianGraph (principalBlock C M j)).Adj u v ↔ (laplacianGraph M).Adj u.1 v.1 := by
  simp [laplacianGraph_adj, Subtype.ext_iff]

/-- Under `M * blockIndicatorMatrix C = 0` with symmetric `M` and nonpositive off-diagonals, any
two vertices reachable in `laplacianGraph M` belong to the same block of `C`. -/
theorem reachable_imp_index_eq [Fintype V] {C : ι → Set V} (hC : IndexedPartition C)
    {M : Matrix V V ℝ} (hMU : M * blockIndicatorMatrix C = 0) (hSymm : M.IsSymm)
    (hOff : ∀ a b : V, a ≠ b → M a b ≤ 0) {u v : V} (hr : (laplacianGraph M).Reachable u v) :
    hC.index u = hC.index v := by
  obtain ⟨w⟩ := hr
  induction w with
  | nil => rfl
  | @cons a b _ hab _ ih =>
    have hb : b ∈ C (hC.index a) := by
      by_contra hb_not
      exact not_laplacianGraph_adj_of_mem_of_notMem hC hMU hSymm hOff (hC.mem_index a) hb_not hab
    exact (hC.mem_iff_index_eq.mp hb).symm.trans ih

/-- Reachability in `laplacianGraph M` preserves membership in every block `C j` when
`M * blockIndicatorMatrix C = 0`, `M.IsSymm`, and off-diagonals are nonpositive. -/
theorem reachable_mem_iff [Fintype V] {C : ι → Set V} (hC : IndexedPartition C)
    {M : Matrix V V ℝ} (hMU : M * blockIndicatorMatrix C = 0) (hSymm : M.IsSymm)
    (hOff : ∀ a b : V, a ≠ b → M a b ≤ 0) {u v : V} (hr : (laplacianGraph M).Reachable u v)
    (j : ι) : u ∈ C j ↔ v ∈ C j := by
  rw [hC.mem_iff_index_eq, hC.mem_iff_index_eq, reachable_imp_index_eq hC hMU hSymm hOff hr]

private lemma reachable_of_principalBlock_walk {C : ι → Set V} {M : Matrix V V ℝ} {j : ι}
    {u v : C j} (w : (laplacianGraph (principalBlock C M j)).Walk u v) :
    (laplacianGraph M).Reachable u.1 v.1 := by
  induction w with
  | nil => exact SimpleGraph.Reachable.refl _
  | @cons a b _ hab _ ih =>
    exact ((laplacianGraph_principalBlock_adj_iff C M j a b).mp hab).reachable.trans ih

private lemma reachable_principalBlock_of_walk [Fintype V] {C : ι → Set V}
    (hC : IndexedPartition C) {M : Matrix V V ℝ} (hMU : M * blockIndicatorMatrix C = 0)
    (hSymm : M.IsSymm) (hOff : ∀ a b : V, a ≠ b → M a b ≤ 0) {j : ι} {x y : V}
    (w : (laplacianGraph M).Walk x y) (hx : x ∈ C j) (hy : y ∈ C j) :
    (laplacianGraph (principalBlock C M j)).Reachable ⟨x, hx⟩ ⟨y, hy⟩ := by
  induction w with
  | nil => exact SimpleGraph.Reachable.refl _
  | @cons a b _ hab _ ih =>
    have hb : b ∈ C j := by
      by_contra hb_not
      exact not_laplacianGraph_adj_of_mem_of_notMem hC hMU hSymm hOff hx hb_not hab
    exact ((laplacianGraph_principalBlock_adj_iff C M j ⟨a, hx⟩ ⟨b, hb⟩).mpr hab).reachable.trans
      (ih hb hy)

/-- Under zero cross-block edges, `u v : C j` are reachable in
`laplacianGraph (principalBlock C M j)` iff they are reachable in `laplacianGraph M`. -/
theorem reachable_principalBlock_iff [Fintype V] {C : ι → Set V} (hC : IndexedPartition C)
    {M : Matrix V V ℝ} (hMU : M * blockIndicatorMatrix C = 0) (hSymm : M.IsSymm)
    (hOff : ∀ a b : V, a ≠ b → M a b ≤ 0) {j : ι} (u v : C j) :
    (laplacianGraph (principalBlock C M j)).Reachable u v ↔
      (laplacianGraph M).Reachable u.1 v.1 :=
  ⟨fun ⟨w⟩ ↦ reachable_of_principalBlock_walk w,
    fun ⟨w⟩ ↦ reachable_principalBlock_of_walk hC hMU hSymm hOff w u.2 v.2⟩

/-- Map assigning each connected component of `laplacianGraph M` to the unique block index `j : ι`
containing its vertices under `M * blockIndicatorMatrix C = 0`. -/
def weakComponentBlockIndex [Fintype V] {C : ι → Set V} (hC : IndexedPartition C)
    {M : Matrix V V ℝ} (hMU : M * blockIndicatorMatrix C = 0) (hSymm : M.IsSymm)
    (hOff : ∀ a b : V, a ≠ b → M a b ≤ 0) (c : (laplacianGraph M).ConnectedComponent) : ι :=
  Quot.lift hC.index (fun _ _ hr ↦ reachable_imp_index_eq hC hMU hSymm hOff hr) c

theorem weakComponentBlockIndex_def [Fintype V] {C : ι → Set V} (hC : IndexedPartition C)
    {M : Matrix V V ℝ} (hMU : M * blockIndicatorMatrix C = 0) (hSymm : M.IsSymm)
    (hOff : ∀ a b : V, a ≠ b → M a b ≤ 0) (c : (laplacianGraph M).ConnectedComponent) :
    weakComponentBlockIndex hC hMU hSymm hOff c =
      Quot.lift hC.index (fun _ _ hr ↦ reachable_imp_index_eq hC hMU hSymm hOff hr) c := by rfl

@[simp] theorem weakComponentBlockIndex_mk [Fintype V] {C : ι → Set V} (hC : IndexedPartition C)
    {M : Matrix V V ℝ} (hMU : M * blockIndicatorMatrix C = 0) (hSymm : M.IsSymm)
    (hOff : ∀ a b : V, a ≠ b → M a b ≤ 0) (v : V) :
    weakComponentBlockIndex hC hMU hSymm hOff ((laplacianGraph M).connectedComponentMk v) =
      hC.index v := by rfl

/-- `weakComponentBlockIndex` is surjective onto `ι`. -/
theorem surjective_weakComponentBlockIndex [Fintype V] {C : ι → Set V} (hC : IndexedPartition C)
    {M : Matrix V V ℝ} (hMU : M * blockIndicatorMatrix C = 0) (hSymm : M.IsSymm)
    (hOff : ∀ a b : V, a ≠ b → M a b ≤ 0) :
    Function.Surjective (weakComponentBlockIndex hC hMU hSymm hOff) :=
  fun j ↦ ⟨(laplacianGraph M).connectedComponentMk (hC.some j), hC.index_some j⟩

/-- Every connected-component support `c.supp` of `laplacianGraph M` is contained in
`C (weakComponentBlockIndex hC hMU hSymm hOff c)`. -/
theorem supp_subset_block_of_mul_blockIndicatorMatrix_eq_zero [Fintype V] {C : ι → Set V}
    (hC : IndexedPartition C) {M : Matrix V V ℝ} (hMU : M * blockIndicatorMatrix C = 0)
    (hSymm : M.IsSymm) (hOff : ∀ a b : V, a ≠ b → M a b ≤ 0)
    (c : (laplacianGraph M).ConnectedComponent) :
    c.supp ⊆ C (weakComponentBlockIndex hC hMU hSymm hOff c) := by
  refine c.ind fun v u hu ↦ ?_
  rw [SimpleGraph.ConnectedComponent.mem_supp_iff, SimpleGraph.ConnectedComponent.eq] at hu
  rw [weakComponentBlockIndex_mk, hC.mem_iff_index_eq]
  exact reachable_imp_index_eq hC hMU hSymm hOff hu

/-- Uniqueness of the containing block: `c.supp ⊆ C j` iff
`j = weakComponentBlockIndex hC hMU hSymm hOff c`. -/
theorem supp_subset_block_iff_eq_weakComponentBlockIndex [Fintype V] {C : ι → Set V}
    (hC : IndexedPartition C) {M : Matrix V V ℝ} (hMU : M * blockIndicatorMatrix C = 0)
    (hSymm : M.IsSymm) (hOff : ∀ a b : V, a ≠ b → M a b ≤ 0)
    (c : (laplacianGraph M).ConnectedComponent) (j : ι) :
    c.supp ⊆ C j ↔ j = weakComponentBlockIndex hC hMU hSymm hOff c := by
  refine ⟨fun hsub ↦ ?_, fun hj ↦ hj ▸ supp_subset_block_of_mul_blockIndicatorMatrix_eq_zero
      hC hMU hSymm hOff c⟩
  obtain ⟨v, hv⟩ := c.nonempty_supp
  exact hC.eq_of_mem (hsub hv)
    (supp_subset_block_of_mul_blockIndicatorMatrix_eq_zero hC hMU hSymm hOff c hv)

/-- Under zero cross-block edges, `laplacianGraph (principalBlock C M j)` is connected iff the
ambient connected component of `hC.some j` has support `C j`. -/
theorem connected_laplacianGraph_principalBlock_iff_supp_eq [Fintype V] {C : ι → Set V}
    (hC : IndexedPartition C) {M : Matrix V V ℝ} (hMU : M * blockIndicatorMatrix C = 0)
    (hSymm : M.IsSymm) (hOff : ∀ a b : V, a ≠ b → M a b ≤ 0) (j : ι) :
    (laplacianGraph (principalBlock C M j)).Connected ↔
      ((laplacianGraph M).connectedComponentMk (hC.some j)).supp = C j := by
  have : Nonempty (C j) := nonempty_block_of_indexedPartition hC j
  refine ⟨fun hconn ↦ Set.Subset.antisymm ?_ fun v hv ↦ ?_,
    fun hsupp ↦ SimpleGraph.Connected.mk fun u v ↦ ?_⟩
  · simpa [hC.index_some j] using
      supp_subset_block_of_mul_blockIndicatorMatrix_eq_zero hC hMU hSymm hOff
        ((laplacianGraph M).connectedComponentMk (hC.some j))
  · rw [SimpleGraph.ConnectedComponent.mem_supp_iff, SimpleGraph.ConnectedComponent.eq]
    exact (reachable_principalBlock_iff hC hMU hSymm hOff ⟨v, hv⟩
      ⟨hC.some j, hC.some_mem j⟩).mp (hconn ⟨v, hv⟩ ⟨hC.some j, hC.some_mem j⟩)
  · have hu : u.1 ∈ ((laplacianGraph M).connectedComponentMk (hC.some j)).supp := by
      rw [hsupp]; exact u.2
    have hv : v.1 ∈ ((laplacianGraph M).connectedComponentMk (hC.some j)).supp := by
      rw [hsupp]; exact v.2
    rw [SimpleGraph.ConnectedComponent.mem_supp_iff, SimpleGraph.ConnectedComponent.eq] at hu hv
    exact (reachable_principalBlock_iff hC hMU hSymm hOff u v).mpr (hu.trans hv.symm)

private lemma card_eq_sum_card_blocks [Fintype V] [Fintype ι] {C : ι → Set V}
    [∀ j, Fintype (C j)] (hC : IndexedPartition C) :
    Fintype.card V = ∑ j : ι, Fintype.card (C j) := by
  rw [← Fintype.card_congr (partitionSigmaEquiv hC), Fintype.card_sigma]

private lemma card_le_card_of_indexedPartition [Fintype V] [Fintype ι] {C : ι → Set V}
    (hC : IndexedPartition C) : Fintype.card ι ≤ Fintype.card V :=
  Fintype.card_le_of_injective hC.some fun a b hab ↦
    hC.eq_of_mem (hC.some_mem a) (hab ▸ hC.some_mem b)

/-- If `Fintype.card ι < Fintype.card V`, at least one block `C j` has cardinality at least `2`. -/
theorem exists_two_le_card_block_of_card_lt [Fintype V] [Fintype ι] {C : ι → Set V}
    [∀ j, Fintype (C j)] (hC : IndexedPartition C) (hlt : Fintype.card ι < Fintype.card V) :
    ∃ j : ι, 2 ≤ Fintype.card (C j) := by
  by_contra hall; push Not at hall
  have hle : ∑ j : ι, Fintype.card (C j) ≤ ∑ _ : ι, 1 :=
    Finset.sum_le_sum fun j _ ↦ Nat.lt_succ_iff.mp (hall j)
  have hsum : Fintype.card V ≤ Fintype.card ι := by simpa [card_eq_sum_card_blocks hC] using hle
  omega

/-- When `Fintype.card ι < Fintype.card V`, the finite set of non-singleton block indices is
nonempty. -/
theorem univ_nonSingletonBlock_nonempty [Fintype V] [Fintype ι] {C : ι → Set V}
    [∀ j, Fintype (C j)] (hC : IndexedPartition C) (hlt : Fintype.card ι < Fintype.card V) :
    (Finset.univ : Finset {j : ι // 2 ≤ Fintype.card (C j)}).Nonempty :=
  let ⟨j, hj⟩ := exists_two_le_card_block_of_card_lt hC hlt
  ⟨⟨j, hj⟩, Finset.mem_univ _⟩

/-- Every matrix in `weakFeasibleSet C` is a weighted graph Laplacian. -/
theorem isWeightedGraphLaplacian_of_mem_weakFeasibleSet [Fintype V] {C : ι → Set V}
    (hC : IndexedPartition C) {M : Matrix V V ℝ} (hM : M ∈ weakFeasibleSet C) :
    IsWeightedGraphLaplacian M :=
  let ⟨hMU, hSymm, hOff⟩ := mem_weakFeasibleSet_iff.mp hM
  isWeightedGraphLaplacian_of_mul_blockIndicatorMatrix_eq_zero hC hMU hSymm hOff

/-- For `M ∈ weakFeasibleSet C`, `laplacianGraph M` has `Fintype.card ι` connected components iff
`M` has nullity `Fintype.card ι`. -/
theorem weakFeasibleSet_card_connectedComponent_eq_iff_finrank_ker [Fintype V] [DecidableEq V]
    [Fintype ι] {C : ι → Set V} (hC : IndexedPartition C) {M : Matrix V V ℝ}
    (hM : M ∈ weakFeasibleSet C) :
    Fintype.card (laplacianGraph M).ConnectedComponent = Fintype.card ι ↔
      Module.finrank ℝ (LinearMap.ker M.toLin') = Fintype.card ι := by
  rw [(isWeightedGraphLaplacian_of_mem_weakFeasibleSet hC
    hM).finrank_ker_toLin'_eq_card_connectedComponent]

/-- For `M ∈ weakFeasibleSet C`, `laplacianGraph M` has `Fintype.card ι` connected components iff
every principal block graph `laplacianGraph (principalBlock C M j)` is connected. -/
theorem weakFeasibleSet_card_connectedComponent_eq_iff_forall_connected [Fintype V]
    [DecidableEq V] [Fintype ι] {C : ι → Set V} (hC : IndexedPartition C) {M : Matrix V V ℝ}
    (hM : M ∈ weakFeasibleSet C) :
    Fintype.card (laplacianGraph M).ConnectedComponent = Fintype.card ι ↔
      ∀ j : ι, (laplacianGraph (principalBlock C M j)).Connected := by
  obtain ⟨hMU, hSymm, hOff⟩ := mem_weakFeasibleSet_iff.mp hM
  let f := weakComponentBlockIndex hC hMU hSymm hOff
  have hsurj : Function.Surjective f := surjective_weakComponentBlockIndex hC hMU hSymm hOff
  refine ⟨fun hcard j ↦ ?_, fun hall ↦ ?_⟩
  · have hbij := (Fintype.bijective_iff_surjective_and_card f).mpr ⟨hsurj, hcard⟩
    have : Nonempty (C j) := nonempty_block_of_indexedPartition hC j
    refine SimpleGraph.Connected.mk fun u v ↦ ?_
    have heq : (laplacianGraph M).connectedComponentMk u.1 =
        (laplacianGraph M).connectedComponentMk v.1 :=
      hbij.injective (by simp [f, hC.mem_iff_index_eq.mp u.2, hC.mem_iff_index_eq.mp v.2])
    exact (reachable_principalBlock_iff hC hMU hSymm hOff u v).mpr
      (SimpleGraph.ConnectedComponent.eq.mp heq)
  · refine Fintype.card_of_bijective ⟨SimpleGraph.ConnectedComponent.ind₂ fun u v huv ↦ ?_, hsurj⟩
    simp only [f, weakComponentBlockIndex_mk] at huv
    have hv : v ∈ C (hC.index u) := hC.mem_iff_index_eq.mpr huv.symm
    exact SimpleGraph.ConnectedComponent.eq.mpr
      ((reachable_principalBlock_iff hC hMU hSymm hOff ⟨u, hC.mem_index u⟩ ⟨v, hv⟩).mp
        (hall (hC.index u) ⟨u, hC.mem_index u⟩ ⟨v, hv⟩))

/-- For `M ∈ weakFeasibleSet C`, the connected-component supports of `laplacianGraph M` equal
`Set.range C` iff every principal block graph is connected. -/
theorem weakFeasibleSet_range_supp_eq_iff_forall_connected [Fintype V] {C : ι → Set V}
    (hC : IndexedPartition C) {M : Matrix V V ℝ} (hM : M ∈ weakFeasibleSet C) :
    Set.range (SimpleGraph.ConnectedComponent.supp :
        (laplacianGraph M).ConnectedComponent → Set V) = Set.range C ↔
      ∀ j : ι, (laplacianGraph (principalBlock C M j)).Connected := by
  obtain ⟨hMU, hSymm, hOff⟩ := mem_weakFeasibleSet_iff.mp hM
  refine ⟨fun hrange j ↦ ?_, fun hall ↦ ?_⟩
  · rw [connected_laplacianGraph_principalBlock_iff_supp_eq hC hMU hSymm hOff j]
    obtain ⟨c, hc⟩ : C j ∈ Set.range (SimpleGraph.ConnectedComponent.supp :
        (laplacianGraph M).ConnectedComponent → Set V) := hrange.symm ▸ ⟨j, rfl⟩
    have hsome : hC.some j ∈ c.supp := hc ▸ hC.some_mem j
    rw [SimpleGraph.ConnectedComponent.mem_supp_iff] at hsome
    exact hsome ▸ hc
  · ext S; refine ⟨fun ⟨c, hc⟩ ↦ c.ind (fun v hv ↦ ?_) hc, fun ⟨j, hj⟩ ↦ ?_⟩
    · let j := hC.index v
      have hr : (laplacianGraph M).Reachable v (hC.some j) :=
        (reachable_principalBlock_iff hC hMU hSymm hOff ⟨v, hC.mem_index v⟩
          ⟨hC.some j, hC.some_mem j⟩).mp (hall j ⟨v, hC.mem_index v⟩ ⟨hC.some j, hC.some_mem j⟩)
      exact ⟨j, by rw [← hv, SimpleGraph.ConnectedComponent.eq.mpr hr,
        (connected_laplacianGraph_principalBlock_iff_supp_eq hC hMU hSymm hOff j).mp (hall j)]⟩
    · exact ⟨(laplacianGraph M).connectedComponentMk (hC.some j), hj ▸
        (connected_laplacianGraph_principalBlock_iff_supp_eq hC hMU hSymm hOff j).mp (hall j)⟩

/-- For `M ∈ weakFeasibleSet C`, the connected-component supports of `laplacianGraph M` equal
`Set.range C` iff `laplacianGraph M` has `Fintype.card ι` connected components. -/
theorem weakFeasibleSet_range_supp_eq_iff_card_connectedComponent_eq [Fintype V] [DecidableEq V]
    [Fintype ι] {C : ι → Set V} (hC : IndexedPartition C) {M : Matrix V V ℝ}
    (hM : M ∈ weakFeasibleSet C) :
    Set.range (SimpleGraph.ConnectedComponent.supp :
        (laplacianGraph M).ConnectedComponent → Set V) = Set.range C ↔
      Fintype.card (laplacianGraph M).ConnectedComponent = Fintype.card ι :=
  (weakFeasibleSet_range_supp_eq_iff_forall_connected hC hM).trans
    (weakFeasibleSet_card_connectedComponent_eq_iff_forall_connected hC hM).symm

/-- Spectral characterization of exact prescribed components under `M ∈ weakFeasibleSet C`:
the connected-component supports equal `Set.range C` iff the first `Fintype.card ι` ascending
eigenvalues vanish and, when `Fintype.card ι < Fintype.card V`, the next eigenvalue is positive. -/
theorem weakFeasibleSet_range_supp_eq_iff_ascEigenvalues [Fintype V] [DecidableEq V] [Fintype ι]
    {C : ι → Set V} (hC : IndexedPartition C) {M : Matrix V V ℝ} (hM : M ∈ weakFeasibleSet C) :
    Set.range (SimpleGraph.ConnectedComponent.supp :
        (laplacianGraph M).ConnectedComponent → Set V) = Set.range C ↔
      (∀ i : Fin (Fintype.card V), i.val < Fintype.card ι →
        ascEigenvalues (isWeightedGraphLaplacian_of_mem_weakFeasibleSet hC hM).isHermitian i = 0) ∧
      (∀ hlt : Fintype.card ι < Fintype.card V,
        0 < ascEigenvalues (isWeightedGraphLaplacian_of_mem_weakFeasibleSet hC hM).isHermitian
          ⟨Fintype.card ι, hlt⟩) := by
  rw [weakFeasibleSet_range_supp_eq_iff_card_connectedComponent_eq hC hM,
    weakFeasibleSet_card_connectedComponent_eq_iff_finrank_ker hC hM]
  exact finrank_ker_toLin'_eq_iff_ascEigenvalues
    (isWeightedGraphLaplacian_of_mem_weakFeasibleSet hC hM).posSemidef
    (card_le_card_of_indexedPartition hC)

end BlockwiseReachability

/-! ### 2. Block-Diagonal Spectrum and Exact Structure for Any Feasible Matrix (`0 < ε`) -/

section BlockDiagonalSpectrum

private lemma multiset_bind_eq_sum_map {α β : Type*} (s : Multiset α) (f : α → Multiset β) :
    s.bind f = (s.map f).sum := by
  induction s using Multiset.induction with
  | empty => rfl
  | cons _ _ ih => simp [ih]

/-- Characteristic-polynomial factorization for heterogeneous block-diagonal matrices
`Matrix.blockDiagonal' B`. -/
theorem charpoly_blockDiagonal' {R ι : Type*} [CommRing R] [Fintype ι] [DecidableEq ι]
    {m : ι → Type*} [∀ j, Fintype (m j)] [∀ j, DecidableEq (m j)]
    (B : ∀ j : ι, Matrix (m j) (m j) R) :
    (Matrix.blockDiagonal' B).charpoly = ∏ j : ι, (B j).charpoly := by
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  let b : (Σ j : ι, m j) → Fin (Fintype.card ι) := fun p ↦ e p.1
  have hbt : (Matrix.blockDiagonal' B).BlockTriangular b := fun ⟨_, u₁⟩ ⟨_, u₂⟩ hlt ↦
    Matrix.blockDiagonal'_apply_ne B u₁ u₂ fun heq ↦ (ne_of_lt hlt) (congrArg e heq.symm)
  have hchar : (Matrix.blockDiagonal' B).charpoly =
      ∏ k : Fin (Fintype.card ι), ((Matrix.blockDiagonal' B).toSquareBlock b k).charpoly := by
    rw [Matrix.charpoly, (Matrix.charmatrix_blockTriangular_iff.mpr hbt).det_fintype]
    exact Finset.prod_congr rfl fun k _ ↦ by rw [Matrix.charpoly, Matrix.charmatrix_toSquareBlock]
  rw [hchar, ← e.prod_comp]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  let g : m j ≃ {p : Σ i : ι, m i // b p = e j} :=
    { toFun := fun u ↦ ⟨⟨j, u⟩, rfl⟩
      invFun := fun ⟨⟨i, u⟩, hi⟩ ↦ Equiv.cast (congrArg m (e.injective hi)) u
      left_inv := fun _ ↦ rfl
      right_inv := fun ⟨⟨i, u⟩, hi⟩ ↦ by cases e.injective hi; rfl }
  have hblk : Matrix.reindex g.symm g.symm ((Matrix.blockDiagonal' B).toSquareBlock b (e j)) =
      B j := by ext u v; simp [g, Matrix.toSquareBlock_def]
  rw [← hblk, Matrix.charpoly_reindex]

/-- Under nonpositive off-diagonals and `M * blockIndicatorMatrix C = 0`, `M.charpoly` factors as
the product of `(principalBlock C M j).charpoly`. -/
theorem charpoly_eq_prod_principalBlock {V ι : Type*} [Fintype V] [DecidableEq V] [Fintype ι]
    {C : ι → Set V} [∀ j, Fintype (C j)] (hC : IndexedPartition C) {M : Matrix V V ℝ}
    (hMU : M * blockIndicatorMatrix C = 0) (hOff : ∀ a b : V, a ≠ b → M a b ≤ 0) :
    M.charpoly = ∏ j : ι, (principalBlock C M j).charpoly := by
  classical
  rw [← Matrix.charpoly_reindex (partitionSigmaEquiv hC).symm M]
  change (M.submatrix (partitionSigmaEquiv hC) (partitionSigmaEquiv hC)).charpoly = _
  rw [submatrix_partitionSigmaEquiv_eq_blockDiagonal' hC hMU hOff, charpoly_blockDiagonal']

/-- Under symmetry, nonpositive off-diagonals, and `M * blockIndicatorMatrix C = 0`, the multiset
of ascending eigenvalues of `M` equals the sum of those of its principal blocks. -/
theorem map_ascEigenvalues_eq_sum_principalBlock {V ι : Type*} [Fintype V] [DecidableEq V]
    [Fintype ι] {C : ι → Set V} [∀ j, Fintype (C j)] (hC : IndexedPartition C) {M : Matrix V V ℝ}
    (hMU : M * blockIndicatorMatrix C = 0) (hSymm : M.IsSymm)
    (hOff : ∀ a b : V, a ≠ b → M a b ≤ 0) :
    Multiset.map
        (ascEigenvalues
          (isWeightedGraphLaplacian_of_mul_blockIndicatorMatrix_eq_zero
            hC hMU hSymm hOff).isHermitian)
        Finset.univ.val =
      ∑ j : ι, Multiset.map
        (ascEigenvalues (isWeightedGraphLaplacian_principalBlock hC hMU hSymm hOff j).isHermitian)
        Finset.univ.val := by
  rw [map_ascEigenvalues_eq_roots_charpoly, charpoly_eq_prod_principalBlock hC hMU hOff]
  have hne : (∏ j : ι, (principalBlock C M j).charpoly) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ ↦ (Matrix.charpoly_monic _).ne_zero
  rw [Polynomial.roots_prod _ _ hne, multiset_bind_eq_sum_map]
  exact congrArg Multiset.sum
    (Multiset.map_congr rfl fun j _ ↦ (map_ascEigenvalues_eq_roots_charpoly _).symm)

end BlockDiagonalSpectrum

namespace IsFeasibleProblemP

variable {V ι : Type*} [Fintype V] [DecidableEq V] {C : ι → Set V} [∀ j, Fintype (C j)]
  {ε : ℝ} {M : Matrix V V ℝ}

private lemma mul_ind (hM : IsFeasibleProblemP C ε M) : M * blockIndicatorMatrix C = 0 :=
  ((isFeasibleProblemP_iff C ε M).mp hM).1

private lemma symm (hM : IsFeasibleProblemP C ε M) : M.IsSymm :=
  ((isFeasibleProblemP_iff C ε M).mp hM).2.1

private lemma off_nonpos (hM : IsFeasibleProblemP C ε M) : ∀ i l : V, i ≠ l → M i l ≤ 0 :=
  ((isFeasibleProblemP_iff C ε M).mp hM).2.2.1

private lemma loewner_blk (hM : IsFeasibleProblemP C ε M) (j : ι) :
    ε • Matrix.consensusProjMatrix (C j) ≤ principalBlock C M j :=
  ((isFeasibleProblemP_iff C ε M).mp hM).2.2.2 j

/-- Each principal block `principalBlock C M j` of a feasible matrix `M` is a weighted graph
Laplacian. -/
theorem isWeightedGraphLaplacian_principalBlock (hC : IndexedPartition C)
    (hM : IsFeasibleProblemP C ε M) (j : ι) : IsWeightedGraphLaplacian (principalBlock C M j) :=
  Papers.arxiv_2608_18128.isWeightedGraphLaplacian_principalBlock hC
    hM.mul_ind hM.symm hM.off_nonpos j

/-- The all-ones vector on `C j` lies in the kernel of `principalBlock C M j`. -/
theorem principalBlock_mulVec_one (hC : IndexedPartition C) (hM : IsFeasibleProblemP C ε M)
    (j : ι) : principalBlock C M j *ᵥ (1 : C j → ℝ) = 0 :=
  (hM.isWeightedGraphLaplacian_principalBlock hC j).mulVec_one

/-- Orthogonal-complement coercivity on block `C j`: for `x ⬝ᵥ 1 = 0`,
`ε * (x ⬝ᵥ x) ≤ x ⬝ᵥ (principalBlock C M j *ᵥ x)`. -/
theorem dotProduct_principalBlock_ge_smul (hM : IsFeasibleProblemP C ε M) (j : ι) {x : C j → ℝ}
    (hx : x ⬝ᵥ (1 : C j → ℝ) = 0) : ε * (x ⬝ᵥ x) ≤ x ⬝ᵥ (principalBlock C M j *ᵥ x) :=
  dotProduct_ge_smul_of_loewner_smul_consensusProjMatrix (hM.loewner_blk j) hx

/-- For `0 < ε`, the kernel of each principal block `principalBlock C M j` is `ℝ ∙ 1`. -/
theorem ker_principalBlock_eq_span_one (hC : IndexedPartition C) (hε : 0 < ε)
    (hM : IsFeasibleProblemP C ε M) (j : ι) :
    LinearMap.ker (principalBlock C M j).toLin' = ℝ ∙ (1 : C j → ℝ) :=
  ker_toLin'_eq_span_one_of_loewner_smul_consensusProjMatrix hε
    (hM.principalBlock_mulVec_one hC j) (hM.loewner_blk j)

/-- For `0 ≤ ε` and `2 ≤ Fintype.card (C j)`, $\lambda_2(M_j) \ge \varepsilon$. -/
theorem le_ascEigenvalues_one_principalBlock (hC : IndexedPartition C) (hε : 0 ≤ ε)
    (hM : IsFeasibleProblemP C ε M) (j : ι) (hcard : 2 ≤ Fintype.card (C j)) :
    ε ≤ ascEigenvalues (hM.isWeightedGraphLaplacian_principalBlock hC j).isHermitian ⟨1, hcard⟩ :=
  le_ascEigenvalues_one_of_loewner_smul_consensusProjMatrix _ hε
    (hM.principalBlock_mulVec_one hC j) (hM.loewner_blk j) hcard

/-- For `0 < ε`, every prescribed block `C j` (singleton or non-singleton) induces a connected
subgraph `laplacianGraph (principalBlock C M j)`. -/
theorem connected_laplacianGraph_principalBlock (hC : IndexedPartition C) (hε : 0 < ε)
    (hM : IsFeasibleProblemP C ε M) (j : ι) :
    (laplacianGraph (principalBlock C M j)).Connected := by
  have : Nonempty (C j) := nonempty_block_of_indexedPartition hC j
  exact (hM.isWeightedGraphLaplacian_principalBlock hC
    j).connected_laplacianGraph_iff_ker_eq_span_one.mpr (hM.ker_principalBlock_eq_span_one hC hε j)

/-- For `0 < ε` and feasible `M`, two vertices are reachable in `laplacianGraph M` iff they belong
to the same prescribed block (`hC.index u = hC.index v`). -/
theorem reachable_iff_same_block (hC : IndexedPartition C) (hε : 0 < ε)
    (hM : IsFeasibleProblemP C ε M) (u v : V) :
    (laplacianGraph M).Reachable u v ↔ hC.index u = hC.index v := by
  refine ⟨reachable_imp_index_eq hC hM.mul_ind hM.symm hM.off_nonpos, fun heq ↦ ?_⟩
  have hv : v ∈ C (hC.index u) := hC.mem_iff_index_eq.mpr heq.symm
  exact (reachable_principalBlock_iff hC hM.mul_ind hM.symm hM.off_nonpos
    ⟨u, hC.mem_index u⟩ ⟨v, hv⟩).mp
    (hM.connected_laplacianGraph_principalBlock hC hε (hC.index u) ⟨u, hC.mem_index u⟩ ⟨v, hv⟩)

/-- For `0 < ε` and feasible `M`, two vertices are reachable in `laplacianGraph M` iff some block
`C j` contains both. -/
theorem reachable_iff_exists_mem (hC : IndexedPartition C) (hε : 0 < ε)
    (hM : IsFeasibleProblemP C ε M) (u v : V) :
    (laplacianGraph M).Reachable u v ↔ ∃ j : ι, u ∈ C j ∧ v ∈ C j := by
  rw [hM.reachable_iff_same_block hC hε]
  exact ⟨fun heq ↦ ⟨hC.index u, hC.mem_index u, hC.mem_iff_index_eq.mpr heq.symm⟩,
    fun ⟨j, hu, hv⟩ ↦ (hC.mem_iff_index_eq.mp hu).trans (hC.mem_iff_index_eq.mp hv).symm⟩

/-- Bijection between `(laplacianGraph M).ConnectedComponent` and `ι` for feasible `M` (`0 < ε`). -/
def connectedComponentEquiv (hC : IndexedPartition C) (hε : 0 < ε)
    (hM : IsFeasibleProblemP C ε M) : (laplacianGraph M).ConnectedComponent ≃ ι where
  toFun := weakComponentBlockIndex hC hM.mul_ind hM.symm hM.off_nonpos
  invFun j := (laplacianGraph M).connectedComponentMk (hC.some j)
  left_inv := SimpleGraph.ConnectedComponent.ind fun v ↦ by
    rw [weakComponentBlockIndex_mk]
    exact SimpleGraph.ConnectedComponent.eq.mpr
      ((hM.reachable_iff_same_block hC hε _ v).mpr (hC.index_some (hC.index v)))
  right_inv j := by rw [weakComponentBlockIndex_mk]; exact hC.index_some j

@[simp] theorem connectedComponentEquiv_mk (hC : IndexedPartition C) (hε : 0 < ε)
    (hM : IsFeasibleProblemP C ε M) (v : V) :
    hM.connectedComponentEquiv hC hε ((laplacianGraph M).connectedComponentMk v) =
      hC.index v := by simp [connectedComponentEquiv]

@[simp] theorem connectedComponentEquiv_symm_apply (hC : IndexedPartition C) (hε : 0 < ε)
    (hM : IsFeasibleProblemP C ε M) (j : ι) :
    (hM.connectedComponentEquiv hC hε).symm j =
      (laplacianGraph M).connectedComponentMk (hC.some j) := by rfl

/-- The support of the connected component corresponding to index `j : ι` is `C j`. -/
theorem supp_connectedComponentEquiv_symm (hC : IndexedPartition C) (hε : 0 < ε)
    (hM : IsFeasibleProblemP C ε M) (j : ι) :
    ((hM.connectedComponentEquiv hC hε).symm j).supp = C j := by
  rw [connectedComponentEquiv_symm_apply]
  exact (connected_laplacianGraph_principalBlock_iff_supp_eq hC hM.mul_ind hM.symm hM.off_nonpos
    j).mp (hM.connected_laplacianGraph_principalBlock hC hε j)

/-- Every connected component `c` of `laplacianGraph M` has support
`C (hM.connectedComponentEquiv hC hε c)`. -/
theorem supp_eq_block (hC : IndexedPartition C) (hε : 0 < ε) (hM : IsFeasibleProblemP C ε M)
    (c : (laplacianGraph M).ConnectedComponent) :
    c.supp = C (hM.connectedComponentEquiv hC hε c) := by
  conv_lhs => rw [← (hM.connectedComponentEquiv hC hε).symm_apply_apply c]
  exact hM.supp_connectedComponentEquiv_symm hC hε _

/-- The family of connected-component supports of `laplacianGraph M` is precisely `Set.range C`. -/
theorem range_connectedComponent_supp_eq_range (hC : IndexedPartition C) (hε : 0 < ε)
    (hM : IsFeasibleProblemP C ε M) :
    Set.range (SimpleGraph.ConnectedComponent.supp :
      (laplacianGraph M).ConnectedComponent → Set V) = Set.range C := by
  ext S
  exact ⟨fun ⟨c, hc⟩ ↦ ⟨hM.connectedComponentEquiv hC hε c, hc ▸ (hM.supp_eq_block hC hε c).symm⟩,
    fun ⟨j, hj⟩ ↦ ⟨(hM.connectedComponentEquiv hC hε).symm j,
      hj ▸ hM.supp_connectedComponentEquiv_symm hC hε j⟩⟩

/-- For `0 < ε` and feasible `M`, `laplacianGraph M` has `Fintype.card ι` connected components
(`Fintype.card`). -/
theorem card_connectedComponent_eq_card [Fintype ι] (hC : IndexedPartition C) (hε : 0 < ε)
    (hM : IsFeasibleProblemP C ε M) :
    Fintype.card (laplacianGraph M).ConnectedComponent = Fintype.card ι :=
  Fintype.card_congr (hM.connectedComponentEquiv hC hε)

/-- For `0 < ε` and feasible `M`, `laplacianGraph M` has `Fintype.card ι` connected components
(`Nat.card`). -/
theorem ncard_connectedComponent_eq_card [Fintype ι] (hC : IndexedPartition C) (hε : 0 < ε)
    (hM : IsFeasibleProblemP C ε M) :
    Nat.card (laplacianGraph M).ConnectedComponent = Fintype.card ι := by
  rw [Nat.card_eq_fintype_card, hM.card_connectedComponent_eq_card hC hε]

/-- For `0 < ε` and feasible `M`, the nullity of `M` equals `Fintype.card ι`. -/
theorem finrank_ker_toLin'_eq_card [Fintype ι] (hC : IndexedPartition C) (hε : 0 < ε)
    (hM : IsFeasibleProblemP C ε M) :
    Module.finrank ℝ (LinearMap.ker M.toLin') = Fintype.card ι := by
  rw [(hM.isWeightedGraphLaplacian hC).finrank_ker_toLin'_eq_card_connectedComponent,
    hM.card_connectedComponent_eq_card hC hε]

/-- For `0 < ε` and feasible `M`, `LinearMap.ker M.toLin'` is the span of the prescribed
block-indicator vectors `blockIndicatorVec (C j)`. -/
theorem ker_toLin'_eq_span_blockIndicatorVec (hC : IndexedPartition C) (hε : 0 < ε)
    (hM : IsFeasibleProblemP C ε M) :
    LinearMap.ker M.toLin' =
      Submodule.span ℝ (Set.range fun j : ι ↦ blockIndicatorVec (C j)) := by
  have : Finite ι := Finite.of_injective hC.some fun a b hab ↦
    hC.eq_of_mem (hC.some_mem a) (hab ▸ hC.some_mem b)
  let _ : Fintype ι := Fintype.ofFinite ι
  exact (Submodule.eq_of_le_of_finrank_eq (span_blockIndicatorVec_le_ker hM.mul_ind)
    ((finrank_span_blockIndicatorVec hC).trans (hM.finrank_ker_toLin'_eq_card hC hε).symm)).symm

/-- For `0 < ε` and feasible `M`, the first `Fintype.card ι` ascending eigenvalues of `M` vanish. -/
theorem ascEigenvalues_eq_zero_of_lt_card [Fintype ι] (hC : IndexedPartition C) (hε : 0 < ε)
    (hM : IsFeasibleProblemP C ε M) (i : Fin (Fintype.card V)) (hi : i.val < Fintype.card ι) :
    ascEigenvalues (hM.isWeightedGraphLaplacian hC).isHermitian i = 0 :=
  ((finrank_ker_toLin'_eq_iff_ascEigenvalues (hM.isWeightedGraphLaplacian hC).posSemidef
    (card_le_card_of_indexedPartition hC)).mp (hM.finrank_ker_toLin'_eq_card hC hε)).1 i hi

/-- When `Fintype.card ι < Fintype.card V`, the `(k + 1)`-st ascending eigenvalue of a feasible
matrix `M` (`0 < ε`) equals $\min_{\{j : n_j \ge 2\}} \lambda_2(M_j)$. -/
theorem ascEigenvalues_card_eq_inf' [Fintype ι] (hC : IndexedPartition C) (hε : 0 < ε)
    (hM : IsFeasibleProblemP C ε M) (hlt : Fintype.card ι < Fintype.card V) :
    ascEigenvalues (hM.isWeightedGraphLaplacian hC).isHermitian ⟨Fintype.card ι, hlt⟩ =
      Finset.univ.inf' (univ_nonSingletonBlock_nonempty hC hlt)
        (fun p : {j : ι // 2 ≤ Fintype.card (C j)} ↦
          ascEigenvalues (hM.isWeightedGraphLaplacian_principalBlock hC p.1).isHermitian
            ⟨1, p.2⟩) := by
  let hS := univ_nonSingletonBlock_nonempty hC hlt
  let hLap := hM.isWeightedGraphLaplacian hC
  let lam := ascEigenvalues hLap.isHermitian ⟨Fintype.card ι, hlt⟩
  have hlam_pos : 0 < lam :=
    ((finrank_ker_toLin'_eq_iff_ascEigenvalues hLap.posSemidef
      (card_le_card_of_indexedPartition hC)).mp (hM.finrank_ker_toLin'_eq_card hC hε)).2 hlt
  have hmult := map_ascEigenvalues_eq_sum_principalBlock hC hM.mul_ind hM.symm hM.off_nonpos
  apply le_antisymm
  · refine Finset.le_inf' hS _ fun p _ ↦ ?_
    let mu := ascEigenvalues (hM.isWeightedGraphLaplacian_principalBlock hC p.1).isHermitian
      ⟨1, p.2⟩
    have hmu_pos : 0 < mu := hε.trans_le
      (hM.le_ascEigenvalues_one_principalBlock hC hε.le p.1 p.2)
    have hmem_rhs : mu ∈ ∑ j : ι, Multiset.map
        (ascEigenvalues (hM.isWeightedGraphLaplacian_principalBlock hC j).isHermitian)
        Finset.univ.val :=
      Multiset.mem_sum.mpr ⟨p.1, Finset.mem_univ p.1,
        Multiset.mem_map.mpr ⟨⟨1, p.2⟩, Finset.mem_univ_val _, rfl⟩⟩
    rw [← hmult, Multiset.mem_map] at hmem_rhs
    obtain ⟨r, _, hr⟩ := hmem_rhs
    have hr_ge : Fintype.card ι ≤ r.val := by
      by_contra hr_lt
      have hr0 := hM.ascEigenvalues_eq_zero_of_lt_card hC hε r (Nat.lt_of_not_ge hr_lt)
      linarith [hr, hr0, hmu_pos]
    exact (ascEigenvalues_mono hLap.isHermitian (Fin.le_def.mpr hr_ge)).trans_eq hr
  · have hmem_lhs : lam ∈ Multiset.map (ascEigenvalues hLap.isHermitian) Finset.univ.val :=
      Multiset.mem_map.mpr ⟨⟨Fintype.card ι, hlt⟩, Finset.mem_univ_val _, rfl⟩
    rw [hmult, Multiset.mem_sum] at hmem_lhs
    obtain ⟨j, _, hj_mem⟩ := hmem_lhs
    obtain ⟨m, _, hm⟩ := Multiset.mem_map.mp hj_mem
    have : Nonempty (C j) := nonempty_block_of_indexedPartition hC j
    have hm_ne_zero : m.val ≠ 0 := fun hm0 ↦ by
      have hz := (hM.isWeightedGraphLaplacian_principalBlock hC j).ascEigenvalues_zero_eq_zero
      have hlam0 : lam = 0 := hm.symm.trans ((Fin.ext hm0 : m = ⟨0, Fintype.card_pos⟩) ▸ hz)
      linarith [hlam_pos, hlam0]
    have hm_ge : 1 ≤ m.val := Nat.one_le_iff_ne_zero.mpr hm_ne_zero
    have hj_card : 2 ≤ Fintype.card (C j) := lt_of_le_of_lt hm_ge m.isLt
    exact (Finset.inf'_le _ (Finset.mem_univ ⟨j, hj_card⟩)).trans
      ((ascEigenvalues_mono _ (Fin.le_def.mpr hm_ge)).trans_eq hm)

/-- Global spectral-gap lower bound for feasible `M` (`0 < ε`): when
`Fintype.card ι < Fintype.card V`, $\lambda_{k+1}(M) \ge \varepsilon$. -/
theorem le_ascEigenvalues_card [Fintype ι] (hC : IndexedPartition C) (hε : 0 < ε)
    (hM : IsFeasibleProblemP C ε M) (hlt : Fintype.card ι < Fintype.card V) :
    ε ≤ ascEigenvalues (hM.isWeightedGraphLaplacian hC).isHermitian ⟨Fintype.card ι, hlt⟩ := by
  rw [hM.ascEigenvalues_card_eq_inf' hC hε hlt]
  exact Finset.le_inf' _ _ fun p _ ↦ hM.le_ascEigenvalues_one_principalBlock hC hε.le p.1 p.2

end IsFeasibleProblemP

/-! ### 3. Nearest Graph Laplacian with Exactly Prescribed Connected Components -/

section NearestComponentLaplacian

variable {V ι : Type*} [Fintype V] [DecidableEq V] {C : ι → Set V} [∀ j, Fintype (C j)]

/-- For `0 < ε`, every principal block of `nearestComponentLaplacian hC L hε.le` induces a
connected subgraph. -/
theorem connected_laplacianGraph_principalBlock_nearestComponentLaplacian (hC : IndexedPartition C)
    (L : Matrix V V ℝ) {ε : ℝ} (hε : 0 < ε) (j : ι) :
    (laplacianGraph (principalBlock C (nearestComponentLaplacian hC L hε.le) j)).Connected :=
  (isFeasibleProblemP_nearestComponentLaplacian hC L hε.le).connected_laplacianGraph_principalBlock
    hC hε j

/-- Two vertices are reachable in `laplacianGraph (nearestComponentLaplacian hC L hε.le)` (`0 < ε`)
iff they belong to the same prescribed block of `C`. -/
theorem laplacianGraph_nearestComponentLaplacian_reachable_iff (hC : IndexedPartition C)
    (L : Matrix V V ℝ) {ε : ℝ} (hε : 0 < ε) (u v : V) :
    (laplacianGraph (nearestComponentLaplacian hC L hε.le)).Reachable u v ↔
      hC.index u = hC.index v :=
  (isFeasibleProblemP_nearestComponentLaplacian hC L hε.le).reachable_iff_same_block hC hε u v

/-- Bijection between `(laplacianGraph (nearestComponentLaplacian hC L hε.le)).ConnectedComponent`
and `ι` when `0 < ε`. -/
noncomputable def connectedComponentEquiv_nearestComponentLaplacian (hC : IndexedPartition C)
    (L : Matrix V V ℝ) {ε : ℝ} (hε : 0 < ε) :
    (laplacianGraph (nearestComponentLaplacian hC L hε.le)).ConnectedComponent ≃ ι :=
  (isFeasibleProblemP_nearestComponentLaplacian hC L hε.le).connectedComponentEquiv hC hε

@[simp] theorem connectedComponentEquiv_nearestComponentLaplacian_mk (hC : IndexedPartition C)
    (L : Matrix V V ℝ) {ε : ℝ} (hε : 0 < ε) (v : V) :
    connectedComponentEquiv_nearestComponentLaplacian hC L hε
      ((laplacianGraph (nearestComponentLaplacian hC L hε.le)).connectedComponentMk v) =
      hC.index v := by simp [connectedComponentEquiv_nearestComponentLaplacian]

@[simp] theorem connectedComponentEquiv_nearestComponentLaplacian_symm_apply
    (hC : IndexedPartition C) (L : Matrix V V ℝ) {ε : ℝ} (hε : 0 < ε) (j : ι) :
    (connectedComponentEquiv_nearestComponentLaplacian hC L hε).symm j =
      (laplacianGraph (nearestComponentLaplacian hC L hε.le)).connectedComponentMk (hC.some j) :=
  by rfl

/-- The `j`-th component of the optimized graph has vertex support equal to `C j`. -/
theorem supp_connectedComponentEquiv_nearestComponentLaplacian_symm
    (hC : IndexedPartition C) (L : Matrix V V ℝ) {ε : ℝ} (hε : 0 < ε) (j : ι) :
    ((connectedComponentEquiv_nearestComponentLaplacian hC L hε).symm j).supp = C j :=
  (isFeasibleProblemP_nearestComponentLaplacian hC L hε.le).supp_connectedComponentEquiv_symm
    hC hε j

/-- Every connected component `c` of the optimized graph has vertex support
`C (connectedComponentEquiv_nearestComponentLaplacian hC L hε c)`. -/
theorem supp_eq_block_nearestComponentLaplacian (hC : IndexedPartition C) (L : Matrix V V ℝ)
    {ε : ℝ} (hε : 0 < ε)
    (c : (laplacianGraph (nearestComponentLaplacian hC L hε.le)).ConnectedComponent) :
    c.supp = C (connectedComponentEquiv_nearestComponentLaplacian hC L hε c) :=
  (isFeasibleProblemP_nearestComponentLaplacian hC L hε.le).supp_eq_block hC hε c

/-- **Exact prescribed connected components of the optimized graph**: for `0 < ε`, the connected
component vertex sets of `laplacianGraph (nearestComponentLaplacian hC L hε.le)` equal
`Set.range C`. -/
theorem range_connectedComponent_supp_nearestComponentLaplacian (hC : IndexedPartition C)
    (L : Matrix V V ℝ) {ε : ℝ} (hε : 0 < ε) :
    Set.range (SimpleGraph.ConnectedComponent.supp :
      (laplacianGraph (nearestComponentLaplacian hC L hε.le)).ConnectedComponent → Set V) =
      Set.range C :=
  (isFeasibleProblemP_nearestComponentLaplacian hC L hε.le).range_connectedComponent_supp_eq_range
    hC hε

/-- For `0 < ε`, `laplacianGraph (nearestComponentLaplacian hC L hε.le)` has `Fintype.card ι`
connected components. -/
theorem card_connectedComponent_nearestComponentLaplacian [Fintype ι] (hC : IndexedPartition C)
    (L : Matrix V V ℝ) {ε : ℝ} (hε : 0 < ε) :
    Fintype.card (laplacianGraph (nearestComponentLaplacian hC L hε.le)).ConnectedComponent =
      Fintype.card ι :=
  (isFeasibleProblemP_nearestComponentLaplacian hC L hε.le).card_connectedComponent_eq_card hC hε

/-- For `0 < ε`, the nullity of `nearestComponentLaplacian hC L hε.le` equals `Fintype.card ι`. -/
theorem finrank_ker_nearestComponentLaplacian [Fintype ι] (hC : IndexedPartition C)
    (L : Matrix V V ℝ) {ε : ℝ} (hε : 0 < ε) :
    Module.finrank ℝ (LinearMap.ker (nearestComponentLaplacian hC L hε.le).toLin') =
      Fintype.card ι :=
  (isFeasibleProblemP_nearestComponentLaplacian hC L hε.le).finrank_ker_toLin'_eq_card hC hε

/-- **Exact nullspace of the optimized Laplacian**: for `0 < ε`, the kernel of
`nearestComponentLaplacian hC L hε.le` is spanned by the prescribed block-indicator vectors. -/
theorem ker_nearestComponentLaplacian_eq_span_blockIndicatorVec (hC : IndexedPartition C)
    (L : Matrix V V ℝ) {ε : ℝ} (hε : 0 < ε) :
    LinearMap.ker (nearestComponentLaplacian hC L hε.le).toLin' =
      Submodule.span ℝ (Set.range fun j : ι ↦ blockIndicatorVec (C j)) :=
  (isFeasibleProblemP_nearestComponentLaplacian hC L hε.le).ker_toLin'_eq_span_blockIndicatorVec
    hC hε

/-- Characteristic-polynomial factorization of `nearestComponentLaplacian hC L hε` (`0 ≤ ε`). -/
theorem charpoly_nearestComponentLaplacian [Fintype ι] (hC : IndexedPartition C)
    (L : Matrix V V ℝ) {ε : ℝ} (hε : 0 ≤ ε) :
    (nearestComponentLaplacian hC L hε).charpoly =
      ∏ j : ι, (principalBlock C (nearestComponentLaplacian hC L hε) j).charpoly := by
  have hfeas := (isFeasibleProblemP_iff C ε _).mp
    (isFeasibleProblemP_nearestComponentLaplacian hC L hε)
  exact charpoly_eq_prod_principalBlock hC hfeas.1 hfeas.2.2.1

/-- For `0 < ε`, the first `Fintype.card ι` ascending eigenvalues of
`nearestComponentLaplacian hC L hε.le` vanish. -/
theorem ascEigenvalues_nearestComponentLaplacian_eq_zero_of_lt [Fintype ι]
    (hC : IndexedPartition C) (L : Matrix V V ℝ) {ε : ℝ} (hε : 0 < ε)
    (i : Fin (Fintype.card V)) (hi : i.val < Fintype.card ι) :
    ascEigenvalues (isWeightedGraphLaplacian_nearestComponentLaplacian hC L hε.le).isHermitian i =
      0 :=
  (isFeasibleProblemP_nearestComponentLaplacian hC L hε.le).ascEigenvalues_eq_zero_of_lt_card
    hC hε i hi

/-- Exact minimum formula $\lambda_{k+1}(M^\star) = \min_{\{j : n_j \ge 2\}} \lambda_2(M^\star_j)$
for `nearestComponentLaplacian hC L hε.le` when `Fintype.card ι < Fintype.card V` and `0 < ε`. -/
theorem ascEigenvalues_card_nearestComponentLaplacian_eq_inf' [Fintype ι]
    (hC : IndexedPartition C) (L : Matrix V V ℝ) {ε : ℝ} (hε : 0 < ε)
    (hlt : Fintype.card ι < Fintype.card V) :
    ascEigenvalues (isWeightedGraphLaplacian_nearestComponentLaplacian hC L hε.le).isHermitian
        ⟨Fintype.card ι, hlt⟩ =
      Finset.univ.inf' (univ_nonSingletonBlock_nonempty hC hlt)
        (fun p : {j : ι // 2 ≤ Fintype.card (C j)} ↦
          ascEigenvalues
            ((isFeasibleProblemP_nearestComponentLaplacian
              hC L hε.le).isWeightedGraphLaplacian_principalBlock hC p.1).isHermitian
            ⟨1, p.2⟩) :=
  (isFeasibleProblemP_nearestComponentLaplacian hC L hε.le).ascEigenvalues_card_eq_inf' hC hε hlt

/-- **Spectral-gap lower bound for the optimized Laplacian**: when `0 < ε` and
`Fintype.card ι < Fintype.card V`, $\lambda_{k+1}(M^\star) \ge \varepsilon$. -/
theorem le_ascEigenvalues_card_nearestComponentLaplacian [Fintype ι] (hC : IndexedPartition C)
    (L : Matrix V V ℝ) {ε : ℝ} (hε : 0 < ε) (hlt : Fintype.card ι < Fintype.card V) :
    ε ≤ ascEigenvalues (isWeightedGraphLaplacian_nearestComponentLaplacian hC L hε.le).isHermitian
      ⟨Fintype.card ι, hlt⟩ :=
  (isFeasibleProblemP_nearestComponentLaplacian hC L hε.le).le_ascEigenvalues_card hC hε hlt

/-- **Nearest graph Laplacian with exactly prescribed connected components**: for any target matrix
`L : Matrix V V ℝ`, any partition `C` of `V` into nonempty disjoint blocks, and any connectivity
margin `0 < ε`, the unique minimizer `M^\star = nearestComponentLaplacian hC L hε.le` of Problem
$(P)$ is a weighted graph Laplacian whose support graph has connected components equal to
`Set.range C` (hence `Fintype.card ι` components), nullspace equal to `Submodule.span ℝ {u_j}`,
vanishing first `Fintype.card ι` ascending eigenvalues, and spectral gap
$\lambda_{k+1}(M^\star) \ge \varepsilon > 0$ whenever `Fintype.card ι < Fintype.card V`. -/
theorem nearestComponentLaplacian_exact_components_and_spectrum [Fintype ι]
    (hC : IndexedPartition C) (L : Matrix V V ℝ) {ε : ℝ} (hε : 0 < ε) :
    IsWeightedGraphLaplacian (nearestComponentLaplacian hC L hε.le) ∧
      Set.range (SimpleGraph.ConnectedComponent.supp :
        (laplacianGraph (nearestComponentLaplacian hC L hε.le)).ConnectedComponent → Set V) =
        Set.range C ∧
      Fintype.card (laplacianGraph (nearestComponentLaplacian hC L hε.le)).ConnectedComponent =
        Fintype.card ι ∧
      LinearMap.ker (nearestComponentLaplacian hC L hε.le).toLin' =
        Submodule.span ℝ (Set.range fun j : ι ↦ blockIndicatorVec (C j)) ∧
      (∀ i : Fin (Fintype.card V), i.val < Fintype.card ι →
        ascEigenvalues (isWeightedGraphLaplacian_nearestComponentLaplacian hC L hε.le).isHermitian
          i = 0) ∧
      (∀ hlt : Fintype.card ι < Fintype.card V,
        ε ≤ ascEigenvalues
          (isWeightedGraphLaplacian_nearestComponentLaplacian hC L hε.le).isHermitian
          ⟨Fintype.card ι, hlt⟩) :=
  ⟨isWeightedGraphLaplacian_nearestComponentLaplacian hC L hε.le,
    range_connectedComponent_supp_nearestComponentLaplacian hC L hε,
    card_connectedComponent_nearestComponentLaplacian hC L hε,
    ker_nearestComponentLaplacian_eq_span_blockIndicatorVec hC L hε,
    ascEigenvalues_nearestComponentLaplacian_eq_zero_of_lt hC L hε,
    le_ascEigenvalues_card_nearestComponentLaplacian hC L hε⟩

/-- For an input weighted graph Laplacian `L`, `nearestComponentLaplacian hC L hε = L` iff
`L * blockIndicatorMatrix C = 0` and every principal block satisfies
`ε • Matrix.consensusProjMatrix (C j) ≤ principalBlock C L j`. -/
theorem IsWeightedGraphLaplacian.nearestComponentLaplacian_eq_self_iff
    (hC : IndexedPartition C) {L : Matrix V V ℝ} (hL : IsWeightedGraphLaplacian L) {ε : ℝ}
    (hε : 0 ≤ ε) :
    nearestComponentLaplacian hC L hε = L ↔
      L * blockIndicatorMatrix C = 0 ∧
        ∀ j : ι, ε • Matrix.consensusProjMatrix (C j) ≤ principalBlock C L j := by
  rw [nearestComponentLaplacian_eq_self_iff_mem_feasibleSet hC L hε, mem_feasibleSet_iff,
    isFeasibleProblemP_iff]
  exact ⟨fun h ↦ ⟨h.1, h.2.2.2⟩,
    fun h ↦ ⟨h.1, hL.isSymm, fun _ _ hil ↦ hL.apply_nonpos_of_ne hil, h.2⟩⟩

end NearestComponentLaplacian

end Papers.arxiv_2608_18128
