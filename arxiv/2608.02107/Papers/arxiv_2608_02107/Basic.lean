module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: G. Arunkumar, U. S. Jerisha, "The P-vertex
   problem for graphs with perfect matchings", arXiv:2608.02107,
   https://arxiv.org/abs/2608.02107v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.Data.ENat.Lattice

import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import TauCeti.Analysis.Matrix.Eigenvalues.Interlacing

/-!
# Support Graphs, P-Vertices, and the P-Vertex Covering Number

This module develops the foundational spectral graph theory for the $P$-vertex problem on finite
simple graphs, formalizing Section 1 and the first half of Section 2 (through Lemma 1) of
G. Arunkumar and U. S. Jerisha, *"The P-vertex problem for graphs with perfect matchings"*
(`arXiv:2608.02107v1`), under standard Lean axioms.

For an arbitrary vertex type `V`, we associate to any real matrix `A : Matrix V V ℝ` its support
graph `supportGraph A` and to any graph `G : SimpleGraph V` the class `symmMatrixSet G` of real
symmetric matrices with support graph `G`. On finite vertex types, we define principal submatrices
`deleteVertex A i` and `deleteTwoVertices A i j`, the algebraic multiplicity `algMult A μ` of a
real scalar `μ` in the characteristic polynomial of `A`, the $P$-vertex predicate `IsPVertex A i`,
the full $P$-vertex property `HasPropertyP G`, finite $P$-vertex coverings `IsPVertexCover G 𝒜`,
and the $P$-vertex covering number `pVertexCoverNumber G : ℕ∞`.

## Main declarations

* `Papers.arxiv_2608_02107.supportGraph`: support graph $G(A)$ of a real square matrix $A$.
* `Papers.arxiv_2608_02107.symmMatrixSet`: set $S(G)$ of real symmetric matrices with support
  graph $G$.
* `Papers.arxiv_2608_02107.deleteVertex`, `Papers.arxiv_2608_02107.deleteTwoVertices`:
  principal submatrices $A(i)$ and $A(i, j)$ obtained by deleting one or two vertices.
* `Papers.arxiv_2608_02107.algMult`: algebraic multiplicity $m_A(\mu)$ of $\mu \in \mathbb{R}$.
* `Papers.arxiv_2608_02107.algMult_deleteVertex_sub_mem`: Cauchy interlacing bound
  $m_{A(i)}(\mu) - m_A(\mu) \in \{-1, 0, 1\}$ for real symmetric matrices.
* `Papers.arxiv_2608_02107.IsPVertex`, `Papers.arxiv_2608_02107.HasPropertyP`: $P$-vertices
  ($m_{A(i)}(0) - m_A(0) = 1$) and property $(P)$ for graphs.
* `Papers.arxiv_2608_02107.inv_apply_self_eq_det_deleteVertex_div_det`: diagonal cofactor
  identity $(A^{-1})_{ii} = \det A(i) / \det A$ for non-singular matrices.
* `Papers.arxiv_2608_02107.card_isPVertex_le_pred_of_det_eq_zero`,
  `Papers.arxiv_2608_02107.det_ne_zero_of_forall_isPVertex`,
  `Papers.arxiv_2608_02107.hasPropertyP_iff_exists_hollow_inv`: singular symmetric matrices of
  order $n$ have at most $n - 1$ $P$-vertices, so property $(P)$ is witnessed precisely by
  non-singular matrices in $S(G)$ with hollow inverse.
* `Papers.arxiv_2608_02107.AdmitsPVertexCover`, `Papers.arxiv_2608_02107.IsPVertexCover`,
  `Papers.arxiv_2608_02107.pVertexCoverNumber`: $P$-vertex coverings and the covering number
  $p(G) \in \mathbb{N} \cup \{\infty\}$, together with $p(G) \le |V(G)|$ and the characterization
  $p(G) = 1 \iff G \text{ has property } (P)$ on nonempty graphs.
* `Papers.arxiv_2608_02107.algMult_deleteVertex_sub_of_isIsolated`,
  `Papers.arxiv_2608_02107.pVertexCoverNumber_eq_top_of_exists_isIsolated`: any graph with an
  isolated vertex satisfies $p(G) = \infty$.

## Source correspondence

* Section 1 (`final.tex`, lines 126–231) and Section 2, Definitions 1–3 (`final.tex`,
  lines 309–352): `supportGraph`, `symmMatrixSet`, `deleteVertex`, `algMult`,
  `algMult_deleteVertex_sub_mem`, `IsPVertex`, `inv_apply_self_eq_det_deleteVertex_div_det`,
  `HasPropertyP`, `hasPropertyP_iff_exists_hollow_inv`.
* Section 2, Remark 1 (`final.tex`, lines 412–420):
  `exists_algMult_deleteVertex_add_one_eq_of_det_eq_zero`, `exists_not_isPVertex_of_det_eq_zero`,
  `card_isPVertex_le_pred_of_det_eq_zero`, `det_ne_zero_of_forall_isPVertex`,
  `hasPropertyP_iff_exists_nonsingular`.
* Section 2, Definitions 4–5 and Note (`final.tex`, lines 425–456): `AdmitsPVertexCover`,
  `IsPVertexCover`, `pVertexCoverNumber`, `pVertexCoverNumber_le_card_verts`,
  `pVertexCoverNumber_eq_one_iff_hasPropertyP`.
* Section 2, Lemma 1 (`\label{isolated}`, `final.tex`, lines 459–509): `IsIsolated`,
  `algMult_deleteVertex_sub_of_isIsolated`, `not_isPVertex_of_isIsolated`,
  `not_admitsPVertexCover_of_exists_isIsolated`, `pVertexCoverNumber_eq_top_of_exists_isIsolated`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_02107

open scoped Matrix

/-! ### 1. Support graphs, symmetric matrix realizations, and vertex deletion -/

/-- The support graph $G(A)$ of a real square matrix $A$, having an edge between distinct vertices
$i$ and $j$ whenever $A_{ij} \neq 0$ or $A_{ji} \neq 0$ (which reduces to $A_{ij} \neq 0$ when $A$
is symmetric). -/
def supportGraph {V : Type*} (A : Matrix V V ℝ) : SimpleGraph V where
  Adj i j := i ≠ j ∧ (A i j ≠ 0 ∨ A j i ≠ 0)
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Explicit constructor characterization of `supportGraph`. -/
theorem supportGraph_def {V : Type*} (A : Matrix V V ℝ) :
    supportGraph A =
      { Adj := fun i j ↦ i ≠ j ∧ (A i j ≠ 0 ∨ A j i ≠ 0)
        symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
        loopless := ⟨fun _ h ↦ h.1 rfl⟩ } := by
  rfl

/-- Two vertices are adjacent in `supportGraph A` if and only if they are distinct and at least one
of the two corresponding off-diagonal entries of `A` is nonzero. -/
@[simp, grind =]
theorem supportGraph_adj {V : Type*} (A : Matrix V V ℝ) (i j : V) :
    (supportGraph A).Adj i j ↔ i ≠ j ∧ (A i j ≠ 0 ∨ A j i ≠ 0) :=
  Iff.rfl

/-- For a real symmetric matrix $A$, two vertices $i$ and $j$ are adjacent in `supportGraph A` if
and only if $i \neq j$ and $A_{ij} \neq 0$. -/
theorem supportGraph_adj_of_isSymm {V : Type*} {A : Matrix V V ℝ} (hA : A.IsSymm) (i j : V) :
    (supportGraph A).Adj i j ↔ i ≠ j ∧ A i j ≠ 0 := by
  rw [supportGraph_adj, hA.apply i j, or_self]

/-- Adding a diagonal matrix does not alter the support graph. -/
@[simp]
theorem supportGraph_add_diagonal {V : Type*} [DecidableEq V] (A : Matrix V V ℝ) (d : V → ℝ) :
    supportGraph (A + Matrix.diagonal d) = supportGraph A := by
  ext i j
  by_cases hij : i = j
  · simp [hij]
  · simp [hij, Ne.symm hij]

/-- Reindexing the rows and columns of `A` by an equivalence `e` pulls back its support graph
along `e.symm`. -/
theorem supportGraph_reindex {V W : Type*} (e : V ≃ W) (A : Matrix V V ℝ) :
    supportGraph (A.reindex e e) = (supportGraph A).comap e.symm := by
  ext i j
  simp [supportGraph_adj]

/-- The set $S(G)$ of real symmetric matrices on vertex set `V` whose support graph is `G`. -/
def symmMatrixSet {V : Type*} (G : SimpleGraph V) : Set (Matrix V V ℝ) :=
  {A | A.IsSymm ∧ supportGraph A = G}

/-- Unfolding identity for `symmMatrixSet`. -/
theorem symmMatrixSet_def {V : Type*} (G : SimpleGraph V) :
    symmMatrixSet G = {A | A.IsSymm ∧ supportGraph A = G} := by
  rfl

/-- Membership in `symmMatrixSet G` means `A` is symmetric and `supportGraph A = G`. -/
@[simp, grind =]
theorem mem_symmMatrixSet_iff {V : Type*} {G : SimpleGraph V} {A : Matrix V V ℝ} :
    A ∈ symmMatrixSet G ↔ A.IsSymm ∧ supportGraph A = G :=
  Iff.rfl

/-- Off-diagonal entry characterization of membership in $S(G)$: a real matrix $A$ belongs to
`symmMatrixSet G` if and only if $A$ is symmetric and its nonzero off-diagonal entries match
adjacencies in $G$. -/
theorem mem_symmMatrixSet_iff_forall_offDiag {V : Type*} {G : SimpleGraph V}
    {A : Matrix V V ℝ} :
    A ∈ symmMatrixSet G ↔ A.IsSymm ∧ ∀ i j, i ≠ j → (A i j ≠ 0 ↔ G.Adj i j) := by
  rw [mem_symmMatrixSet_iff]
  refine and_congr_right fun hA ↦ ?_
  rw [SimpleGraph.ext_iff, funext_iff]
  simp only [funext_iff, supportGraph_adj_of_isSymm hA]
  refine ⟨fun h i j hij ↦ ?_, fun h i j ↦ ?_⟩
  · simpa [hij] using h i j
  · by_cases hij : i = j
    · subst hij
      simp
    · simp [hij, h i j hij]

/-- Reindexing along a graph isomorphism `e : G ≃g G'` preserves membership in `symmMatrixSet`. -/
theorem reindex_mem_symmMatrixSet_iff {V W : Type*} {G : SimpleGraph V} {G' : SimpleGraph W}
    (e : G ≃g G') {A : Matrix V V ℝ} :
    A.reindex e.toEquiv e.toEquiv ∈ symmMatrixSet G' ↔ A ∈ symmMatrixSet G := by
  rw [mem_symmMatrixSet_iff, mem_symmMatrixSet_iff, ← Matrix.isHermitian_iff_isSymm,
    ← Matrix.isHermitian_iff_isSymm, Matrix.isHermitian_reindex_iff, supportGraph_reindex]
  refine and_congr_right fun _ ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · ext i j
    have hi : e.toEquiv.symm (e i) = i := e.symm_apply_apply i
    have hj : e.toEquiv.symm (e j) = j := e.symm_apply_apply j
    have hadj : ((supportGraph A).comap e.toEquiv.symm).Adj (e i) (e j) ↔ G'.Adj (e i) (e j) :=
      iff_of_eq (congrArg (fun H ↦ H.Adj (e i) (e j)) h)
    rw [← e.map_adj_iff, ← hadj, SimpleGraph.comap_adj, hi, hj]
  · rw [h]
    ext i j
    exact e.symm.map_adj_iff

/-- Forward transport of `symmMatrixSet` membership along a graph isomorphism `e : G ≃g G'`. -/
theorem reindex_mem_symmMatrixSet {V W : Type*} {G : SimpleGraph V} {G' : SimpleGraph W}
    (e : G ≃g G') {A : Matrix V V ℝ} (hA : A ∈ symmMatrixSet G) :
    A.reindex e.toEquiv e.toEquiv ∈ symmMatrixSet G' :=
  (reindex_mem_symmMatrixSet_iff e).mpr hA

/-- The principal submatrix $A(i)$ obtained from $A$ by deleting the row and column indexed by
vertex `i`. -/
def deleteVertex {V R : Type*} (A : Matrix V V R) (i : V) :
    Matrix {j : V // j ≠ i} {j : V // j ≠ i} R :=
  A.submatrix Subtype.val Subtype.val

/-- Unfolding identity for `deleteVertex`. -/
theorem deleteVertex_def {V R : Type*} (A : Matrix V V R) (i : V) :
    deleteVertex A i = A.submatrix Subtype.val Subtype.val := by
  rfl

/-- Entrywise evaluation of `deleteVertex A i`. -/
@[simp, grind =]
theorem deleteVertex_apply {V R : Type*} (A : Matrix V V R) (i : V)
    (j k : {x : V // x ≠ i}) :
    deleteVertex A i j k = A j.1 k.1 := by
  rfl

/-- Deleting a vertex from a symmetric matrix yields a symmetric matrix. -/
theorem IsSymm.deleteVertex {V R : Type*} {A : Matrix V V R} (hA : A.IsSymm) (i : V) :
    (deleteVertex A i).IsSymm :=
  hA.submatrix Subtype.val

/-- Deleting a vertex from a Hermitian matrix yields a Hermitian matrix. -/
theorem IsHermitian.deleteVertex {V R : Type*} [Star R] {A : Matrix V V R}
    (hA : A.IsHermitian) (i : V) :
    (deleteVertex A i).IsHermitian :=
  hA.submatrix Subtype.val

/-- The principal submatrix $A(i, j)$ obtained from $A$ by deleting the rows and columns indexed by
vertices `i` and `j`. -/
def deleteTwoVertices {V R : Type*} (A : Matrix V V R) (i j : V) :
    Matrix {k : V // k ≠ i ∧ k ≠ j} {k : V // k ≠ i ∧ k ≠ j} R :=
  A.submatrix Subtype.val Subtype.val

/-- Unfolding identity for `deleteTwoVertices`. -/
theorem deleteTwoVertices_def {V R : Type*} (A : Matrix V V R) (i j : V) :
    deleteTwoVertices A i j = A.submatrix Subtype.val Subtype.val := by
  rfl

/-- Entrywise evaluation of `deleteTwoVertices A i j`. -/
@[simp, grind =]
theorem deleteTwoVertices_apply {V R : Type*} (A : Matrix V V R) (i j : V)
    (u v : {k : V // k ≠ i ∧ k ≠ j}) :
    deleteTwoVertices A i j u v = A u.1 v.1 := by
  rfl

/-- Deleting two vertices from a symmetric matrix yields a symmetric matrix. -/
theorem IsSymm.deleteTwoVertices {V R : Type*} {A : Matrix V V R} (hA : A.IsSymm) (i j : V) :
    (deleteTwoVertices A i j).IsSymm :=
  hA.submatrix Subtype.val

/-- The determinant of `deleteTwoVertices A i j` does not depend on the order of `i` and `j`. -/
theorem deleteTwoVertices_comm_det {V R : Type*} [Fintype V] [DecidableEq V] [CommRing R]
    (A : Matrix V V R) (i j : V) :
    (deleteTwoVertices A i j).det = (deleteTwoVertices A j i).det :=
  Matrix.det_submatrix_equiv_self (Equiv.subtypeEquivRight fun _ ↦ and_comm)
    (deleteTwoVertices A j i)

/-! ### 2. Algebraic multiplicity and Cauchy interlacing -/

/-- The algebraic multiplicity $m_A(\mu)$ of a scalar $\mu \in \mathbb{R}$ as a root of the
characteristic polynomial of a real square matrix $A$. -/
noncomputable def algMult {V : Type*} [Fintype V] (A : Matrix V V ℝ) (μ : ℝ) : ℕ :=
  let _ : DecidableEq V := Classical.decEq V
  A.charpoly.rootMultiplicity μ

/-- Unfolding identity for `algMult`. -/
theorem algMult_def {V : Type*} [Fintype V] (A : Matrix V V ℝ) (μ : ℝ) :
    algMult A μ =
      (let _ : DecidableEq V := Classical.decEq V; A.charpoly.rootMultiplicity μ) := by
  rfl

/-- When `DecidableEq V` is available, `algMult A μ` coincides with the root multiplicity of `μ`
in `A.charpoly`. -/
@[simp]
theorem algMult_eq_rootMultiplicity {V : Type*} [Fintype V] [DecidableEq V]
    (A : Matrix V V ℝ) (μ : ℝ) :
    algMult A μ = A.charpoly.rootMultiplicity μ := by
  obtain rfl := Subsingleton.elim (Classical.decEq V) ‹DecidableEq V›
  rfl

/-- Reindexing rows and columns simultaneously by an equivalence preserves algebraic
multiplicities. -/
theorem algMult_reindex {V W : Type*} [Fintype V] [Fintype W] (e : V ≃ W)
    (A : Matrix V V ℝ) (μ : ℝ) :
    algMult (A.reindex e e) μ = algMult A μ := by
  classical
  rw [algMult_eq_rootMultiplicity, algMult_eq_rootMultiplicity, Matrix.charpoly_reindex]

/-- The algebraic multiplicity of $0$ is positive if and only if $\det A = 0$. -/
theorem algMult_zero_pos_iff_det_eq_zero {V : Type*} [Fintype V] [DecidableEq V]
    (A : Matrix V V ℝ) :
    0 < algMult A 0 ↔ A.det = 0 := by
  rw [algMult_eq_rootMultiplicity, Polynomial.rootMultiplicity_pos A.charpoly_monic.ne_zero,
    Polynomial.IsRoot, ← Polynomial.coeff_zero_eq_eval_zero, A.det_eq_sign_charpoly_coeff,
    mul_eq_zero, or_iff_right (pow_ne_zero _ (by norm_num))]

/-- The algebraic multiplicity of $0$ vanishes if and only if $A$ is non-singular
($\det A \neq 0$). -/
theorem algMult_zero_eq_zero_iff_det_ne_zero {V : Type*} [Fintype V] [DecidableEq V]
    (A : Matrix V V ℝ) :
    algMult A 0 = 0 ↔ A.det ≠ 0 := by
  rw [← not_iff_not, not_not, ← ne_eq, ← Nat.pos_iff_ne_zero]
  exact algMult_zero_pos_iff_det_eq_zero A

/-- Helper connecting root multiplicity of `A.charpoly` to the count of a family whose multiset
image equals `A.charpoly.roots`. -/
private theorem count_map_univ_eq_card_subtype {ι : Type*} [Fintype ι] (f : ι → ℝ) (μ : ℝ) :
    (Multiset.map f Finset.univ.val).count μ = Fintype.card {i : ι // f i = μ} := by
  rw [Multiset.count_map, ← Finset.filter_val, ← Finset.card_def, Fintype.card_subtype]
  congr 1
  ext i
  simp [eq_comm]

/-- For a real symmetric matrix $A$, the algebraic multiplicity $m_A(\mu)$ equals the number of
sorted eigenvalues in `eigenvalues₀` equal to $\mu$. -/
theorem algMult_eq_card_eigenvalues₀ {V : Type*} [Fintype V] [DecidableEq V]
    {A : Matrix V V ℝ} (hA : A.IsSymm) (μ : ℝ) :
    algMult A μ =
      Fintype.card {i : Fin (Fintype.card V) //
        (Matrix.isHermitian_iff_isSymm.mpr hA).eigenvalues₀ i = μ} := by
  let hH : A.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hA
  rw [algMult_eq_rootMultiplicity, ← Polynomial.count_roots, hH.roots_charpoly_eq_eigenvalues₀]
  simpa [Function.comp_def] using count_map_univ_eq_card_subtype hH.eigenvalues₀ μ

/-- For a real symmetric matrix $A$, the algebraic multiplicity of $0$ plus the rank of $A$ equals
$|V|$. -/
theorem algMult_zero_add_rank {V : Type*} [Fintype V]
    {A : Matrix V V ℝ} (hA : A.IsSymm) :
    algMult A 0 + A.rank = Fintype.card V := by
  classical
  let hH : A.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hA
  have hcount : algMult A 0 = Fintype.card {i : V // hH.eigenvalues i = 0} := by
    rw [algMult_eq_rootMultiplicity, ← Polynomial.count_roots, hH.roots_charpoly_eq_eigenvalues]
    simpa [Function.comp_def] using count_map_univ_eq_card_subtype hH.eigenvalues 0
  rw [hcount, hH.rank_eq_card_non_zero_eigs]
  have hc := Fintype.card_subtype_compl (fun i : V ↦ hH.eigenvalues i = 0)
  have hle : Fintype.card {i : V // hH.eigenvalues i = 0} ≤ Fintype.card V :=
    Fintype.card_subtype_le _
  lia

/-- For a real symmetric matrix $A$, the algebraic multiplicity of $0$ equals
$|V| - \mathrm{rank}(A)$. -/
theorem algMult_zero_eq_card_sub_rank {V : Type*} [Fintype V]
    {A : Matrix V V ℝ} (hA : A.IsSymm) :
    algMult A 0 = Fintype.card V - A.rank := by
  have h := algMult_zero_add_rank hA
  lia

/-- For a real symmetric matrix $A$, the algebraic multiplicity of $0$ equals the nullity
$\dim_{\mathbb{R}} \ker A$. -/
theorem algMult_zero_eq_finrank_ker {V : Type*} [Fintype V]
    {A : Matrix V V ℝ} (hA : A.IsSymm) :
    algMult A 0 = Module.finrank ℝ (LinearMap.ker A.mulVecLin) := by
  have hsum := algMult_zero_add_rank hA
  have hrn := LinearMap.finrank_range_add_finrank_ker A.mulVecLin
  rw [Module.finrank_fintype_fun_eq_card, ← Matrix.rank] at hrn
  lia

/-- Combinatorial multiplicity bound for interlacing antitone sequences: if $\alpha$ of length
$m + 1$ and $\beta$ of length $m$ are antitone with $\alpha_{j+1} \le \beta_j \le \alpha_j$, then
$\beta$ hits $\mu$ at most once more than $\alpha$. -/
private theorem card_interlacing_le_succ_left {m : ℕ} {α : Fin (m + 1) → ℝ} {β : Fin m → ℝ}
    (hβ : Antitone β) (hle₁ : ∀ j : Fin m, α j.succ ≤ β j)
    (hle₂ : ∀ j : Fin m, β j ≤ α j.castSucc) (μ : ℝ) :
    Fintype.card {j : Fin m // β j = μ} ≤ Fintype.card {r : Fin (m + 1) // α r = μ} + 1 := by
  let S : Finset (Fin m) := Finset.univ.filter fun j ↦ β j = μ
  let T : Finset (Fin (m + 1)) := Finset.univ.filter fun r ↦ α r = μ
  rw [Fintype.card_subtype, Fintype.card_subtype]
  change S.card ≤ T.card + 1
  rcases S.eq_empty_or_nonempty with hS | hS
  · simp [hS]
  let j₀ : Fin m := S.min' hS
  have hj₀_mem : j₀ ∈ S := S.min'_mem hS
  have hj₀_eq : β j₀ = μ := (Finset.mem_filter.mp hj₀_mem).2
  rw [← Finset.card_erase_add_one hj₀_mem]
  gcongr
  refine Finset.card_le_card_of_injOn Fin.castSucc (fun j hj ↦ ?_)
    (Fin.castSucc_injective m).injOn
  have hj_mem : j ∈ S := Finset.mem_of_mem_erase hj
  have hj_ne : j ≠ j₀ := Finset.ne_of_mem_erase hj
  have hj_eq : β j = μ := (Finset.mem_filter.mp hj_mem).2
  have hj₀_lt : j₀ < j := lt_of_le_of_ne (S.min'_le j hj_mem) hj_ne.symm
  let jPrev : Fin m := ⟨j.val - 1, by lia⟩
  have hj₀_le_prev : j₀ ≤ jPrev := Fin.le_def.mpr (by dsimp [jPrev]; lia)
  have hprev_le_j : jPrev ≤ j := Fin.le_def.mpr (by dsimp [jPrev]; lia)
  have hprev_eq : β jPrev = μ :=
    le_antisymm (hj₀_eq ▸ hβ hj₀_le_prev) (hj_eq ▸ hβ hprev_le_j)
  have hsucc_eq : jPrev.succ = j.castSucc := by
    ext
    dsimp [jPrev]
    lia
  have hα_le : α j.castSucc ≤ μ := by
    rw [← hsucc_eq, ← hprev_eq]
    exact hle₁ jPrev
  have hμ_le : μ ≤ α j.castSucc := hj_eq ▸ hle₂ j
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_antisymm hα_le hμ_le⟩

/-- Combinatorial multiplicity bound for interlacing antitone sequences: if $\alpha$ of length
$m + 1$ and $\beta$ of length $m$ are antitone with $\alpha_{j+1} \le \beta_j \le \alpha_j$, then
$\alpha$ hits $\mu$ at most once more than $\beta$. -/
private theorem card_interlacing_le_succ_right {m : ℕ} {α : Fin (m + 1) → ℝ} {β : Fin m → ℝ}
    (hα : Antitone α) (hle₁ : ∀ j : Fin m, α j.succ ≤ β j)
    (hle₂ : ∀ j : Fin m, β j ≤ α j.castSucc) (μ : ℝ) :
    Fintype.card {r : Fin (m + 1) // α r = μ} ≤ Fintype.card {j : Fin m // β j = μ} + 1 := by
  let S : Finset (Fin m) := Finset.univ.filter fun j ↦ β j = μ
  let T : Finset (Fin (m + 1)) := Finset.univ.filter fun r ↦ α r = μ
  rw [Fintype.card_subtype, Fintype.card_subtype]
  change T.card ≤ S.card + 1
  rcases T.eq_empty_or_nonempty with hT | hT
  · simp [hT]
  let r₀ : Fin (m + 1) := T.min' hT
  have hr₀_mem : r₀ ∈ T := T.min'_mem hT
  have hr₀_eq : α r₀ = μ := (Finset.mem_filter.mp hr₀_mem).2
  rcases Nat.eq_zero_or_pos m with rfl | hm_pos
  · have hcard : T.card ≤ Fintype.card (Fin 1) := Finset.card_le_univ T
    have hfin1 : Fintype.card (Fin 1) = 1 := Fintype.card_fin 1
    lia
  rw [← Finset.card_erase_add_one hr₀_mem]
  gcongr
  let predMap : Fin (m + 1) → Fin m := fun r ↦
    if hr : r.val - 1 < m then ⟨r.val - 1, hr⟩ else ⟨0, hm_pos⟩
  refine Finset.card_le_card_of_injOn predMap (fun r hr ↦ ?_) (fun r₁ hr₁ r₂ hr₂ heq ↦ ?_)
  · have hr_mem : r ∈ T := Finset.mem_of_mem_erase hr
    have hr_ne : r ≠ r₀ := Finset.ne_of_mem_erase hr
    have hr_eq : α r = μ := (Finset.mem_filter.mp hr_mem).2
    have hr₀_lt : r₀ < r := lt_of_le_of_ne (T.min'_le r hr_mem) hr_ne.symm
    have hr_sub_lt : r.val - 1 < m := by lia
    let j : Fin m := ⟨r.val - 1, hr_sub_lt⟩
    have hpj : predMap r = j := dite_eq_left hr_sub_lt
    rw [hpj]
    have hsucc : j.succ = r := by ext; dsimp [j]; lia
    have hr₀_le_cast : r₀ ≤ j.castSucc :=
      Fin.le_def.mpr (by rw [Fin.val_castSucc]; dsimp [j]; lia)
    have hcast_le_r : j.castSucc ≤ r :=
      Fin.le_def.mpr (by rw [Fin.val_castSucc]; dsimp [j]; lia)
    have hα_cast : α j.castSucc = μ :=
      le_antisymm (hr₀_eq ▸ hα hr₀_le_cast) (hr_eq ▸ hα hcast_le_r)
    have hμ_le_β : μ ≤ β j := by rw [← hr_eq, ← hsucc]; exact hle₁ j
    have hβ_le_μ : β j ≤ μ := hα_cast ▸ hle₂ j
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_antisymm hβ_le_μ hμ_le_β⟩
  · have hr₁_lt : r₀ < r₁ :=
      lt_of_le_of_ne (T.min'_le r₁ (Finset.mem_of_mem_erase hr₁))
        (Finset.ne_of_mem_erase hr₁).symm
    have hr₂_lt : r₀ < r₂ :=
      lt_of_le_of_ne (T.min'_le r₂ (Finset.mem_of_mem_erase hr₂))
        (Finset.ne_of_mem_erase hr₂).symm
    have h₁ : r₁.val - 1 < m := by lia
    have h₂ : r₂.val - 1 < m := by lia
    have hval : (predMap r₁).val = (predMap r₂).val := congrArg Fin.val heq
    dsimp only [predMap] at hval
    rw [dite_eq_left h₁, dite_eq_left h₂] at hval
    ext
    dsimp at hval
    lia

/-- Equivalence splitting off a distinguished vertex `i : V` as `Unit ⊕ {j : V // j ≠ i}`. -/
private def equivUnitSumNe {V : Type*} [DecidableEq V] (i : V) :
    Unit ⊕ {j : V // j ≠ i} ≃ V where
  toFun := Sum.elim (fun _ ↦ i) Subtype.val
  invFun v := if hv : v = i then Sum.inl () else Sum.inr ⟨v, hv⟩
  left_inv x := by
    rcases x with ⟨⟩ | ⟨j, hj⟩
    · simp
    · simp [hj]
  right_inv v := by
    by_cases hv : v = i <;> simp [hv]

/-- **Cauchy interlacing for algebraic multiplicities**: deleting any vertex `i` from a real
symmetric matrix `A` changes the algebraic multiplicity of any scalar `μ` by `-1`, `0`, or `1`. -/
theorem algMult_deleteVertex_sub_mem {V : Type*} [Fintype V] [DecidableEq V]
    {A : Matrix V V ℝ} (hA : A.IsSymm) (i : V) (μ : ℝ) :
    ((algMult (deleteVertex A i) μ : ℤ) - (algMult A μ : ℤ)) ∈ ({-1, 0, 1} : Set ℤ) := by
  let f : {j : V // j ≠ i} ↪ V := Function.Embedding.subtype (· ≠ i)
  let m : ℕ := Fintype.card {j : V // j ≠ i}
  have hm_eq : Fintype.card V = m + 1 := by
    have hcard := (Fintype.card_congr (equivUnitSumNe i)).symm
    simp only [Fintype.card_sum, Fintype.card_unique] at hcard
    dsimp [m]
    lia
  let hH : A.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hA
  let α : Fin (m + 1) → ℝ := fun r ↦ hH.eigenvalues₀ (Fin.cast hm_eq.symm r)
  let β : Fin m → ℝ := (hH.submatrix f).eigenvalues₀
  have hα_anti : Antitone α :=
    hH.eigenvalues₀_antitone.comp_monotone (Fin.castOrderIso hm_eq.symm).monotone
  have hβ_anti : Antitone β := (hH.submatrix f).eigenvalues₀_antitone
  have hle₂ : ∀ j : Fin m, β j ≤ α j.castSucc := by
    intro j
    have h := hH.eigenvalues₀_submatrix_le f j
    convert h using 2
    ext
    simp [Fin.val_castSucc]
  have hle₁ : ∀ j : Fin m, α j.succ ≤ β j := by
    intro j
    have h := hH.eigenvalues₀_le_eigenvalues₀_submatrix f j
    convert h using 2
    ext
    dsimp
    lia
  have hcardA : algMult A μ = Fintype.card {r : Fin (m + 1) // α r = μ} := by
    rw [algMult_eq_card_eigenvalues₀ hA μ]
    exact Fintype.card_congr
      { toFun := fun x ↦ ⟨Fin.cast hm_eq x.1, by simpa [α] using x.2⟩
        invFun := fun y ↦ ⟨Fin.cast hm_eq.symm y.1, y.2⟩
        left_inv := fun x ↦ by ext; simp
        right_inv := fun y ↦ by ext; simp }
  have hcardB : algMult (deleteVertex A i) μ = Fintype.card {j : Fin m // β j = μ} :=
    algMult_eq_card_eigenvalues₀ (IsSymm.deleteVertex hA i) μ
  have hb₁ := card_interlacing_le_succ_left hβ_anti hle₁ hle₂ μ
  have hb₂ := card_interlacing_le_succ_right hα_anti hle₁ hle₂ μ
  rw [← hcardB, ← hcardA] at hb₁ hb₂
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  lia

/-! ### 3. $P$-vertices, property $(P)$, cofactor identity, and singular matrices -/

/-- A vertex `i` is a $P$-vertex of a real square matrix `A` if deleting row and column `i`
increases the algebraic multiplicity of $0$ by exactly $1$, i.e., $m_{A(i)}(0) - m_A(0) = 1$. -/
def IsPVertex {V : Type*} [Fintype V] (A : Matrix V V ℝ) (i : V) : Prop :=
  let _ : DecidableEq V := Classical.decEq V
  (algMult (deleteVertex A i) 0 : ℤ) - (algMult A 0 : ℤ) = 1

/-- Decidability of `IsPVertex A i` via classical proposition decidability. -/
noncomputable instance instDecidableIsPVertex {V : Type*} [Fintype V]
    (A : Matrix V V ℝ) (i : V) : Decidable (IsPVertex A i) :=
  Classical.propDecidable _

/-- Unfolding identity for `IsPVertex`. -/
theorem isPVertex_def {V : Type*} [Fintype V] (A : Matrix V V ℝ) (i : V) :
    IsPVertex A i ↔
      (let _ : DecidableEq V := Classical.decEq V
       (algMult (deleteVertex A i) 0 : ℤ) - (algMult A 0 : ℤ) = 1) :=
  Iff.rfl

/-- Difference-of-multiplicities characterization of `IsPVertex` when `DecidableEq V` is
available. -/
theorem isPVertex_iff {V : Type*} [Fintype V] [DecidableEq V] {A : Matrix V V ℝ} {i : V} :
    IsPVertex A i ↔ (algMult (deleteVertex A i) 0 : ℤ) - (algMult A 0 : ℤ) = 1 := by
  obtain rfl := Subsingleton.elim (Classical.decEq V) ‹DecidableEq V›
  rfl

/-- Natural-number multiplicity characterization of `IsPVertex`: $m_{A(i)}(0) = m_A(0) + 1$. -/
@[simp, grind =]
theorem isPVertex_iff_algMult_eq_succ {V : Type*} [Fintype V] [DecidableEq V]
    {A : Matrix V V ℝ} {i : V} :
    IsPVertex A i ↔ algMult (deleteVertex A i) 0 = algMult A 0 + 1 := by
  rw [isPVertex_iff]
  lia

/-- Nullity characterization of $P$-vertices for real symmetric matrices: `i` is a $P$-vertex of
`A` if and only if deleting row and column `i` increases $\dim_{\mathbb{R}} \ker A$ by $1$. -/
theorem isPVertex_iff_finrank_ker_eq_succ {V : Type*} [Fintype V] [DecidableEq V]
    {A : Matrix V V ℝ} (hA : A.IsSymm) (i : V) :
    IsPVertex A i ↔
      Module.finrank ℝ (LinearMap.ker (deleteVertex A i).mulVecLin) =
        Module.finrank ℝ (LinearMap.ker A.mulVecLin) + 1 := by
  rw [isPVertex_iff_algMult_eq_succ, algMult_zero_eq_finrank_ker hA,
    algMult_zero_eq_finrank_ker (IsSymm.deleteVertex hA i)]

/-- Reindexing rows and columns by `e : V ≃ W` transports $P$-vertices along `e`. -/
theorem isPVertex_reindex {V W : Type*} [Fintype V] [Fintype W] (e : V ≃ W)
    (A : Matrix V V ℝ) (i : V) :
    IsPVertex (A.reindex e e) (e i) ↔ IsPVertex A i := by
  classical
  let eSub : {j : V // j ≠ i} ≃ {k : W // k ≠ e i} :=
    { toFun := fun j ↦ ⟨e j.1, e.injective.ne j.2⟩
      invFun := fun k ↦ ⟨e.symm k.1, fun h ↦ k.2 (by simpa using congrArg e h)⟩
      left_inv := fun j ↦ by ext; simp
      right_inv := fun k ↦ by ext; simp }
  have hdel : deleteVertex (A.reindex e e) (e i) = (deleteVertex A i).reindex eSub eSub := by
    ext k₁ k₂
    simp [eSub]
  rw [isPVertex_iff_algMult_eq_succ, isPVertex_iff_algMult_eq_succ, hdel,
    algMult_reindex eSub, algMult_reindex e]

/-- For a non-singular real symmetric matrix $A$, vertex `i` is a $P$-vertex of $A$ if and only if
the principal minor $\det A(i)$ vanishes. -/
theorem isPVertex_iff_det_deleteVertex_eq_zero {V : Type*} [Fintype V] [DecidableEq V]
    {A : Matrix V V ℝ} (hA : A.IsSymm) (hdet : A.det ≠ 0) (i : V) :
    IsPVertex A i ↔ (deleteVertex A i).det = 0 := by
  have hmA : algMult A 0 = 0 := (algMult_zero_eq_zero_iff_det_ne_zero A).mpr hdet
  have hint := algMult_deleteVertex_sub_mem hA i 0
  rw [isPVertex_iff_algMult_eq_succ, ← algMult_zero_pos_iff_det_eq_zero, hmA]
  simp only [hmA, Nat.cast_zero, sub_zero, Set.mem_insert_iff, Set.mem_singleton_iff] at hint
  lia

/-- Diagonal cofactor identity: the `(i, i)`-entry of the adjugate of `A` equals the principal
minor `(deleteVertex A i).det`. -/
private theorem adjugate_apply_self_eq_det_deleteVertex {V R : Type*} [Fintype V] [DecidableEq V]
    [CommRing R] (A : Matrix V V R) (i : V) :
    A.adjugate i i = (deleteVertex A i).det := by
  rw [Matrix.adjugate_apply]
  let e := equivUnitSumNe i
  rw [← Matrix.det_submatrix_equiv_self e (A.updateRow i (Pi.single i 1))]
  have hblock :
      (A.updateRow i (Pi.single i 1)).submatrix e e =
        Matrix.fromBlocks (1 : Matrix Unit Unit R) 0
          (Matrix.of fun (j : {x : V // x ≠ i}) (_ : Unit) ↦ A j.1 i)
          (deleteVertex A i) := by
    ext (⟨⟩ | j) (⟨⟩ | k)
    · simp [e, equivUnitSumNe]
    · simp [e, equivUnitSumNe, Pi.single_eq_of_ne k.2]
    · simp [e, equivUnitSumNe, Matrix.updateRow_ne j.2]
    · simp [e, equivUnitSumNe, Matrix.updateRow_ne j.2]
  rw [hblock, Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, one_mul]

/-- Diagonal inverse-cofactor identity: for any non-singular real matrix $A$ and vertex `i`,
$(A^{-1})_{ii} = \det A(i) / \det A$. -/
theorem inv_apply_self_eq_det_deleteVertex_div_det {V : Type*} [Fintype V] [DecidableEq V]
    {A : Matrix V V ℝ} (hdet : A.det ≠ 0) (i : V) :
    A⁻¹ i i = (deleteVertex A i).det / A.det := by
  have hu : IsUnit A.det := hdet.isUnit
  rw [Matrix.nonsing_inv_apply A hu, Matrix.smul_apply, smul_eq_mul,
    adjugate_apply_self_eq_det_deleteVertex, eq_div_iff hdet]
  have hmul : (↑hu.unit⁻¹ : ℝ) * A.det = 1 := by
    simpa [IsUnit.unit_spec] using Units.inv_mul hu.unit
  calc
    (↑hu.unit⁻¹ : ℝ) * (deleteVertex A i).det * A.det
        = (deleteVertex A i).det * ((↑hu.unit⁻¹ : ℝ) * A.det) := by ring
    _ = (deleteVertex A i).det := by rw [hmul, mul_one]

/-- For a non-singular real symmetric matrix $A$, vertex `i` is a $P$-vertex if and only if the
$i$-th diagonal entry of $A^{-1}$ is zero. -/
theorem isPVertex_iff_inv_apply_self_eq_zero {V : Type*} [Fintype V] [DecidableEq V]
    {A : Matrix V V ℝ} (hA : A.IsSymm) (hdet : A.det ≠ 0) (i : V) :
    IsPVertex A i ↔ A⁻¹ i i = 0 := by
  rw [isPVertex_iff_det_deleteVertex_eq_zero hA hdet,
    inv_apply_self_eq_det_deleteVertex_div_det hdet, div_eq_zero_iff, or_iff_left hdet]

/-- For a non-singular real symmetric matrix $A$, every vertex is a $P$-vertex of $A$ if and only
if $A^{-1}$ is hollow ($\mathrm{diag}(A^{-1}) = 0$). -/
theorem forall_isPVertex_iff_diag_inv_eq_zero {V : Type*} [Fintype V] [DecidableEq V]
    {A : Matrix V V ℝ} (hA : A.IsSymm) (hdet : A.det ≠ 0) :
    (∀ i : V, IsPVertex A i) ↔ Matrix.diag A⁻¹ = 0 := by
  simp_rw [isPVertex_iff_inv_apply_self_eq_zero hA hdet, funext_iff, Matrix.diag_apply,
    Pi.zero_apply]

/-- A finite simple graph `G` has the full $P$-vertex property, or property $(P)$, if there exists
a real symmetric matrix $A \in S(G)$ for which every vertex of `G` is a $P$-vertex. -/
def HasPropertyP {V : Type*} [Fintype V] (G : SimpleGraph V) : Prop :=
  ∃ A ∈ symmMatrixSet G, ∀ i : V, IsPVertex A i

/-- Unfolding identity for `HasPropertyP`. -/
theorem hasPropertyP_def {V : Type*} [Fintype V] (G : SimpleGraph V) :
    HasPropertyP G ↔ ∃ A ∈ symmMatrixSet G, ∀ i : V, IsPVertex A i :=
  Iff.rfl

/-- Graph isomorphism invariance of `HasPropertyP`. -/
theorem hasPropertyP_congr {V W : Type*} [Fintype V] [Fintype W] {G : SimpleGraph V}
    {G' : SimpleGraph W} (e : G ≃g G') :
    HasPropertyP G ↔ HasPropertyP G' := by
  constructor
  · rintro ⟨A, hAG, hP⟩
    refine ⟨A.reindex e.toEquiv e.toEquiv, reindex_mem_symmMatrixSet e hAG, fun w ↦ ?_⟩
    have hw : e (e.symm w) = w := e.apply_symm_apply w
    rw [← hw]
    exact (isPVertex_reindex e.toEquiv A (e.symm w)).mpr (hP (e.symm w))
  · rintro ⟨B, hBG, hP⟩
    refine ⟨B.reindex e.symm.toEquiv e.symm.toEquiv, reindex_mem_symmMatrixSet e.symm hBG,
      fun v ↦ ?_⟩
    have hv : e.symm (e v) = v := e.symm_apply_apply v
    rw [← hv]
    exact (isPVertex_reindex e.symm.toEquiv B (e v)).mpr (hP (e v))

/-- Any singular square matrix has at least one vertex (`1 ≤ Fintype.card V`), since the empty
matrix has determinant `1`. -/
theorem one_le_card_of_det_eq_zero {V : Type*} [Fintype V] [DecidableEq V]
    {A : Matrix V V ℝ} (hdet : A.det = 0) :
    1 ≤ Fintype.card V := by
  by_contra! hlt
  have hempty : IsEmpty V := Fintype.card_eq_zero_iff.mp (by lia)
  rw [Matrix.det_isEmpty] at hdet
  exact one_ne_zero hdet

/-- For any singular real symmetric matrix $A$, there exists a vertex `i` whose deletion decreases
the nullity of $A$ by $1$, i.e., $m_{A(i)}(0) + 1 = m_A(0)$. -/
theorem exists_algMult_deleteVertex_add_one_eq_of_det_eq_zero {V : Type*} [Fintype V]
    [DecidableEq V] {A : Matrix V V ℝ} (hA : A.IsSymm) (hdet : A.det = 0) :
    ∃ i : V, algMult (deleteVertex A i) 0 + 1 = algMult A 0 := by
  have hpos : 0 < Module.finrank ℝ (LinearMap.ker A.mulVecLin) := by
    rw [← algMult_zero_eq_finrank_ker hA, algMult_zero_pos_iff_det_eq_zero]
    exact hdet
  have hne_bot : LinearMap.ker A.mulVecLin ≠ ⊥ := by
    intro hbot
    rw [hbot, finrank_bot] at hpos
    exact lt_irrefl 0 hpos
  obtain ⟨v, hv_ker, hv_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne_bot
  obtain ⟨i, hvi⟩ := Function.ne_iff.mp hv_ne
  refine ⟨i, ?_⟩
  let K := LinearMap.ker A.mulVecLin
  let K' := LinearMap.ker (deleteVertex A i).mulVecLin
  let φ : K →ₗ[ℝ] ℝ := (LinearMap.proj i).comp K.subtype
  have hφ_surj : Function.Surjective φ := fun c ↦
    ⟨(c / v i) • ⟨v, hv_ker⟩, by simp [φ, div_mul_cancel₀ c hvi]⟩
  have hφ_rn := LinearMap.finrank_range_add_finrank_ker φ
  rw [LinearMap.range_eq_top.mpr hφ_surj, finrank_top, Module.finrank_self] at hφ_rn
  let extZero : ({j : V // j ≠ i} → ℝ) →ₗ[ℝ] (V → ℝ) :=
    { toFun := fun w k ↦ if hk : k = i then 0 else w ⟨k, hk⟩
      map_add' := fun w₁ w₂ ↦ by ext k; by_cases hk : k = i <;> simp [hk]
      map_smul' := fun c w ↦ by ext k; by_cases hk : k = i <;> simp [hk] }
  have hext_inj : Function.Injective extZero := by
    intro w₁ w₂ hw
    ext ⟨j, hj⟩
    simpa [extZero, hj] using congrFun hw j
  have hext_ker : ∀ w ∈ K', A *ᵥ extZero w = 0 := by
    intro w hw
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hw
    have hoff : ∀ k : V, k ≠ i → (A *ᵥ extZero w) k = 0 := by
      intro k hk
      have hsum : (A *ᵥ extZero w) k = ((deleteVertex A i) *ᵥ w) ⟨k, hk⟩ := by
        let e := equivUnitSumNe i
        simp only [Matrix.mulVec, dotProduct, deleteVertex_apply]
        rw [← Equiv.sum_comp e, Fintype.sum_sum_type, Fintype.sum_unique]
        have hleft : A k (e (Sum.inl ())) * extZero w (e (Sum.inl ())) = 0 := by
          simp [e, equivUnitSumNe, extZero]
        rw [hleft, zero_add]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp [e, equivUnitSumNe, extZero, j.2]
      rw [hsum, hw, Pi.zero_apply]
    have hdot_zero : v ⬝ᵥ (A *ᵥ extZero w) = 0 := by
      have hv0 : A *ᵥ v = 0 := LinearMap.mem_ker.mp hv_ker
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hA.eq, hv0, zero_dotProduct]
    have hdot_single : v ⬝ᵥ (A *ᵥ extZero w) = v i * (A *ᵥ extZero w) i := by
      simp only [dotProduct]
      exact Fintype.sum_eq_single i fun k hki ↦ by rw [hoff k hki, mul_zero]
    have hi_zero : (A *ᵥ extZero w) i = 0 := by
      rw [hdot_single, mul_eq_zero] at hdot_zero
      exact hdot_zero.resolve_left hvi
    ext k
    by_cases hk : k = i
    · simp [hk, hi_zero]
    · simp [hoff k hk]
  let ψ : K' →ₗ[ℝ] LinearMap.ker φ :=
    { toFun := fun w ↦
        ⟨⟨extZero w.1, LinearMap.mem_ker.mpr (hext_ker w.1 w.2)⟩,
          LinearMap.mem_ker.mpr (by simp [φ, extZero])⟩
      map_add' := fun w₁ w₂ ↦ by ext k; simp
      map_smul' := fun c w ↦ by ext k; simp }
  have hψ_inj : Function.Injective ψ := by
    intro w₁ w₂ hw
    apply Subtype.ext
    apply hext_inj
    ext k
    exact congrFun (congrArg (fun z : LinearMap.ker φ ↦ z.1.1) hw) k
  have hle_ker : Module.finrank ℝ K' ≤ Module.finrank ℝ (LinearMap.ker φ) :=
    LinearMap.finrank_le_finrank_of_injective hψ_inj
  have hle_alg : algMult (deleteVertex A i) 0 + 1 ≤ algMult A 0 := by
    rw [algMult_zero_eq_finrank_ker hA, algMult_zero_eq_finrank_ker (IsSymm.deleteVertex hA i)]
    calc
      Module.finrank ℝ K' + 1 ≤ Module.finrank ℝ (LinearMap.ker φ) + 1 :=
        Nat.add_le_add_right hle_ker 1
      _ = Module.finrank ℝ K := by
        rw [add_comm]
        exact hφ_rn
  have hint := algMult_deleteVertex_sub_mem hA i 0
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hint
  lia

/-- Every singular real symmetric matrix has at least one vertex that is not a $P$-vertex. -/
theorem exists_not_isPVertex_of_det_eq_zero {V : Type*} [Fintype V] [DecidableEq V]
    {A : Matrix V V ℝ} (hA : A.IsSymm) (hdet : A.det = 0) :
    ∃ i : V, ¬ IsPVertex A i := by
  obtain ⟨i, hi⟩ := exists_algMult_deleteVertex_add_one_eq_of_det_eq_zero hA hdet
  refine ⟨i, ?_⟩
  rw [isPVertex_iff_algMult_eq_succ]
  lia

/-- A singular real symmetric matrix of order $n = |V|$ has at most $n - 1$ $P$-vertices
(with $1 \le n$ guaranteed by `one_le_card_of_det_eq_zero`). -/
theorem card_isPVertex_le_pred_of_det_eq_zero {V : Type*} [Fintype V] [DecidableEq V]
    {A : Matrix V V ℝ} (hA : A.IsSymm) (hdet : A.det = 0) :
    Fintype.card {i : V // IsPVertex A i} ≤ Fintype.card V - 1 := by
  obtain ⟨i₀, hi₀⟩ := exists_not_isPVertex_of_det_eq_zero hA hdet
  have hcompl := Fintype.card_subtype_compl (IsPVertex A)
  have hpos : 0 < Fintype.card {i : V // ¬ IsPVertex A i} :=
    Fintype.card_pos_iff.mpr ⟨⟨i₀, hi₀⟩⟩
  lia

/-- Any real symmetric matrix for which every vertex is a $P$-vertex must be non-singular. -/
theorem det_ne_zero_of_forall_isPVertex {V : Type*} [Fintype V] [DecidableEq V]
    {A : Matrix V V ℝ} (hA : A.IsSymm) (hP : ∀ i : V, IsPVertex A i) :
    A.det ≠ 0 := by
  intro hdet
  obtain ⟨i, hi⟩ := exists_not_isPVertex_of_det_eq_zero hA hdet
  exact hi (hP i)

/-- Property $(P)$ is equivalently witnessed by a non-singular matrix in $S(G)$ for which every
vertex is a $P$-vertex. -/
theorem hasPropertyP_iff_exists_nonsingular {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) :
    HasPropertyP G ↔ ∃ A ∈ symmMatrixSet G, A.det ≠ 0 ∧ ∀ i : V, IsPVertex A i := by
  refine ⟨?_, ?_⟩
  · rintro ⟨A, hAG, hP⟩
    exact ⟨A, hAG, det_ne_zero_of_forall_isPVertex hAG.1 hP, hP⟩
  · rintro ⟨A, hAG, -, hP⟩
    exact ⟨A, hAG, hP⟩

/-- Hollow-inverse characterization of property $(P)$: a finite simple graph `G` has property $(P)$
if and only if there exists a non-singular matrix $A \in S(G)$ whose inverse has zero diagonal. -/
theorem hasPropertyP_iff_exists_hollow_inv {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) :
    HasPropertyP G ↔ ∃ A ∈ symmMatrixSet G, A.det ≠ 0 ∧ Matrix.diag A⁻¹ = 0 := by
  rw [hasPropertyP_iff_exists_nonsingular]
  refine exists_congr fun A ↦ and_congr_right fun hAG ↦ and_congr_right fun hdet ↦ ?_
  exact forall_isPVertex_iff_diag_inv_eq_zero hAG.1 hdet

/-! ### 4. $P$-vertex coverings, covering number $p(G)$, and isolated vertices -/

/-- A finite simple graph `G` admits a $P$-vertex covering if for every vertex `i` of `G` there
exists a non-singular matrix $A \in S(G)$ such that `i` is a $P$-vertex of $A$. -/
def AdmitsPVertexCover {V : Type*} [Fintype V] (G : SimpleGraph V) : Prop :=
  ∀ i : V, ∃ A ∈ symmMatrixSet G,
    (let _ : DecidableEq V := Classical.decEq V; A.det ≠ 0) ∧ IsPVertex A i

/-- Unfolding identity for `AdmitsPVertexCover`. -/
theorem admitsPVertexCover_def {V : Type*} [Fintype V] (G : SimpleGraph V) :
    AdmitsPVertexCover G ↔
      ∀ i : V, ∃ A ∈ symmMatrixSet G,
        (let _ : DecidableEq V := Classical.decEq V; A.det ≠ 0) ∧ IsPVertex A i :=
  Iff.rfl

/-- Characterization of `AdmitsPVertexCover G` when `DecidableEq V` is available. -/
@[simp]
theorem admitsPVertexCover_iff {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) :
    AdmitsPVertexCover G ↔
      ∀ i : V, ∃ A ∈ symmMatrixSet G, A.det ≠ 0 ∧ IsPVertex A i := by
  obtain rfl := Subsingleton.elim (Classical.decEq V) ‹DecidableEq V›
  rfl

/-- A finite collection `𝒜` of real matrices is a $P$-vertex covering of `G` if every matrix in
`𝒜` is a non-singular element of $S(G)$ and every vertex of `G` is a $P$-vertex of at least one
matrix in `𝒜`. -/
def IsPVertexCover {V : Type*} [Fintype V] (G : SimpleGraph V)
    (𝒜 : Finset (Matrix V V ℝ)) : Prop :=
  (∀ A ∈ 𝒜, A ∈ symmMatrixSet G ∧
    (let _ : DecidableEq V := Classical.decEq V; A.det ≠ 0)) ∧
    ∀ i : V, ∃ A ∈ 𝒜, IsPVertex A i

/-- Unfolding identity for `IsPVertexCover`. -/
theorem isPVertexCover_def {V : Type*} [Fintype V] (G : SimpleGraph V)
    (𝒜 : Finset (Matrix V V ℝ)) :
    IsPVertexCover G 𝒜 ↔
      (∀ A ∈ 𝒜, A ∈ symmMatrixSet G ∧
        (let _ : DecidableEq V := Classical.decEq V; A.det ≠ 0)) ∧
        ∀ i : V, ∃ A ∈ 𝒜, IsPVertex A i :=
  Iff.rfl

/-- Characterization of `IsPVertexCover G 𝒜` when `DecidableEq V` is available. -/
@[simp]
theorem isPVertexCover_iff {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (𝒜 : Finset (Matrix V V ℝ)) :
    IsPVertexCover G 𝒜 ↔
      (∀ A ∈ 𝒜, A ∈ symmMatrixSet G ∧ A.det ≠ 0) ∧ ∀ i : V, ∃ A ∈ 𝒜, IsPVertex A i := by
  obtain rfl := Subsingleton.elim (Classical.decEq V) ‹DecidableEq V›
  rfl

/-- A finite graph `G` admits a $P$-vertex covering vertexwise if and only if there exists a finite
family `𝒜` forming a $P$-vertex covering of `G`. -/
theorem admitsPVertexCover_iff_exists_isPVertexCover {V : Type*} [Fintype V]
    (G : SimpleGraph V) :
    AdmitsPVertexCover G ↔ ∃ 𝒜 : Finset (Matrix V V ℝ), IsPVertexCover G 𝒜 := by
  classical
  simp only [admitsPVertexCover_iff, isPVertexCover_iff]
  constructor
  · intro h
    choose f hf_mem hf_det hf_P using h
    refine ⟨Finset.univ.image f, ⟨?_, fun i ↦ ⟨f i, Finset.mem_image_of_mem f (Finset.mem_univ i),
      hf_P i⟩⟩⟩
    rintro A hA
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hA
    exact ⟨hf_mem i, hf_det i⟩
  · rintro ⟨𝒜, h𝒜₁, h𝒜₂⟩ i
    obtain ⟨A, hA_mem, hAi⟩ := h𝒜₂ i
    exact ⟨A, (h𝒜₁ A hA_mem).1, (h𝒜₁ A hA_mem).2, hAi⟩

/-- The $P$-vertex covering number $p(G) \in \mathbb{N} \cup \{\infty\}$ of a finite simple graph
`G`, defined as the minimum cardinality of a $P$-vertex covering of `G`, or `⊤` when no such
covering exists. -/
noncomputable def pVertexCoverNumber {V : Type*} [Fintype V] (G : SimpleGraph V) : ℕ∞ :=
  sInf {(𝒜.card : ℕ∞) | (𝒜 : Finset (Matrix V V ℝ)) (_ : IsPVertexCover G 𝒜)}

/-- Unfolding identity for `pVertexCoverNumber`. -/
theorem pVertexCoverNumber_def {V : Type*} [Fintype V] (G : SimpleGraph V) :
    pVertexCoverNumber G =
      sInf {(𝒜.card : ℕ∞) | (𝒜 : Finset (Matrix V V ℝ)) (_ : IsPVertexCover G 𝒜)} := by
  rfl

/-- Any $P$-vertex covering `𝒜` of `G` bounds `pVertexCoverNumber G` from above by `𝒜.card`. -/
theorem pVertexCoverNumber_le_card_of_isPVertexCover {V : Type*} [Fintype V]
    {G : SimpleGraph V} {𝒜 : Finset (Matrix V V ℝ)} (h : IsPVertexCover G 𝒜) :
    pVertexCoverNumber G ≤ 𝒜.card :=
  sInf_le ⟨𝒜, h, rfl⟩

/-- For any natural number `k`, $p(G) \le k$ if and only if `G` has a $P$-vertex covering of
cardinality at most `k`. -/
theorem pVertexCoverNumber_le_nat_iff {V : Type*} [Fintype V] {G : SimpleGraph V} {k : ℕ} :
    pVertexCoverNumber G ≤ k ↔
      ∃ 𝒜 : Finset (Matrix V V ℝ), IsPVertexCover G 𝒜 ∧ 𝒜.card ≤ k := by
  constructor
  · intro hle
    let S : Set ℕ∞ := {(𝒜.card : ℕ∞) | (𝒜 : Finset (Matrix V V ℝ)) (_ : IsPVertexCover G 𝒜)}
    have hne : S.Nonempty := by
      rw [Set.nonempty_iff_ne_empty]
      intro hS
      have htop : pVertexCoverNumber G = ⊤ := by
        rw [pVertexCoverNumber_def]
        change sInf S = ⊤
        rw [hS, sInf_empty]
      rw [htop, top_le_iff] at hle
      exact (ENat.natCast_lt_top k).ne hle
    obtain ⟨𝒜, h𝒜, hcard⟩ := csInf_mem hne
    refine ⟨𝒜, h𝒜, ?_⟩
    exact Nat.cast_le.mp (hcard.trans_le hle)
  · rintro ⟨𝒜, h𝒜, hk⟩
    exact (pVertexCoverNumber_le_card_of_isPVertexCover h𝒜).trans (Nat.cast_le.mpr hk)

/-- The $P$-vertex covering number of `G` is finite (`< ⊤`) if and only if `G` admits a $P$-vertex
covering. -/
theorem pVertexCoverNumber_lt_top_iff_admitsPVertexCover {V : Type*} [Fintype V]
    (G : SimpleGraph V) :
    pVertexCoverNumber G < ⊤ ↔ AdmitsPVertexCover G := by
  rw [admitsPVertexCover_iff_exists_isPVertexCover]
  constructor
  · intro hlt
    obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.mp hlt.ne
    obtain ⟨𝒜, h𝒜, -⟩ := pVertexCoverNumber_le_nat_iff.mp hk.symm.le
    exact ⟨𝒜, h𝒜⟩
  · rintro ⟨𝒜, h𝒜⟩
    exact (pVertexCoverNumber_le_card_of_isPVertexCover h𝒜).trans_lt (ENat.natCast_lt_top 𝒜.card)

/-- The $P$-vertex covering number of `G` equals `⊤` if and only if `G` does not admit a $P$-vertex
covering. -/
theorem pVertexCoverNumber_eq_top_iff {V : Type*} [Fintype V] (G : SimpleGraph V) :
    pVertexCoverNumber G = ⊤ ↔ ¬ AdmitsPVertexCover G := by
  rw [← pVertexCoverNumber_lt_top_iff_admitsPVertexCover, not_lt, top_le_iff]

/-- One-sided inequality for `pVertexCoverNumber` along a graph isomorphism. -/
private theorem pVertexCoverNumber_le_of_iso {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {G' : SimpleGraph W} (φ : G ≃g G') :
    pVertexCoverNumber G' ≤ pVertexCoverNumber G := by
  classical
  refine le_sInf ?_
  rintro _ ⟨𝒜, h𝒜, rfl⟩
  rw [isPVertexCover_iff] at h𝒜
  let fMat : Matrix V V ℝ → Matrix W W ℝ := fun A ↦ A.reindex φ.toEquiv φ.toEquiv
  have hcov : IsPVertexCover G' (𝒜.image fMat) := by
    rw [isPVertexCover_iff]
    refine ⟨?_, fun y ↦ ?_⟩
    · rintro B hB
      obtain ⟨A, hA_mem, rfl⟩ := Finset.mem_image.mp hB
      refine ⟨reindex_mem_symmMatrixSet φ (h𝒜.1 A hA_mem).1, ?_⟩
      simpa [fMat, Matrix.det_reindex_self] using (h𝒜.1 A hA_mem).2
    · obtain ⟨A, hA_mem, hAx⟩ := h𝒜.2 (φ.symm y)
      refine ⟨fMat A, Finset.mem_image_of_mem fMat hA_mem, ?_⟩
      have hy : φ (φ.symm y) = y := φ.apply_symm_apply y
      rw [← hy]
      exact (isPVertex_reindex φ.toEquiv A (φ.symm y)).mpr hAx
  exact (pVertexCoverNumber_le_card_of_isPVertexCover hcov).trans
    (Nat.cast_le.mpr Finset.card_image_le)

/-- Graph isomorphism invariance of `pVertexCoverNumber`. -/
theorem pVertexCoverNumber_congr {V W : Type*} [Fintype V] [Fintype W] {G : SimpleGraph V}
    {G' : SimpleGraph W} (e : G ≃g G') :
    pVertexCoverNumber G = pVertexCoverNumber G' :=
  le_antisymm (pVertexCoverNumber_le_of_iso e.symm) (pVertexCoverNumber_le_of_iso e)

/-- If `G` admits a $P$-vertex covering, then $p(G) \le |V(G)|$. -/
theorem pVertexCoverNumber_le_card_verts {V : Type*} [Fintype V] {G : SimpleGraph V}
    (h : AdmitsPVertexCover G) :
    pVertexCoverNumber G ≤ Fintype.card V := by
  classical
  rw [admitsPVertexCover_iff] at h
  choose f hf_mem hf_det hf_P using h
  refine pVertexCoverNumber_le_nat_iff.mpr ⟨Finset.univ.image f, ?_, ?_⟩
  · rw [isPVertexCover_iff]
    refine ⟨?_, fun i ↦ ⟨f i, Finset.mem_image_of_mem f (Finset.mem_univ i), hf_P i⟩⟩
    rintro A hA
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hA
    exact ⟨hf_mem i, hf_det i⟩
  · exact Finset.card_image_le.trans_eq Finset.card_univ

/-- On any nonempty vertex set, $1 \le p(G)$. -/
theorem one_le_pVertexCoverNumber {V : Type*} [Fintype V] [Nonempty V] (G : SimpleGraph V) :
    1 ≤ pVertexCoverNumber G := by
  refine le_sInf ?_
  rintro _ ⟨𝒜, h𝒜, rfl⟩
  obtain ⟨i₀⟩ := ‹Nonempty V›
  obtain ⟨A, hA_mem, -⟩ := h𝒜.2 i₀
  have hpos : 1 ≤ 𝒜.card := Finset.one_le_card.mpr ⟨A, hA_mem⟩
  exact_mod_cast hpos

/-- If `G` has property $(P)$, then $p(G) \le 1$ (with equality when `V` is nonempty). -/
theorem pVertexCoverNumber_le_one_of_hasPropertyP {V : Type*} [Fintype V]
    {G : SimpleGraph V} (h : HasPropertyP G) :
    pVertexCoverNumber G ≤ 1 := by
  classical
  obtain ⟨A, hAG, hdet, hP⟩ := (hasPropertyP_iff_exists_nonsingular G).mp h
  refine (pVertexCoverNumber_le_nat_iff (k := 1)).mpr ⟨{A}, ?_, by simp⟩
  rw [isPVertexCover_iff]
  exact ⟨fun B hB ↦ by simp only [Finset.mem_singleton] at hB; subst hB; exact ⟨hAG, hdet⟩,
    fun i ↦ ⟨A, Finset.mem_singleton_self A, hP i⟩⟩

/-- On a nonempty vertex set, $p(G) = 1$ if and only if `G` has property $(P)$. -/
theorem pVertexCoverNumber_eq_one_iff_hasPropertyP {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) :
    pVertexCoverNumber G = 1 ↔ HasPropertyP G := by
  constructor
  · intro hp
    have hle : pVertexCoverNumber G ≤ (1 : ℕ) := by simp [hp]
    obtain ⟨𝒜, h𝒜, hcard⟩ := pVertexCoverNumber_le_nat_iff.mp hle
    obtain ⟨i₀⟩ := ‹Nonempty V›
    obtain ⟨A, hA_mem, -⟩ := h𝒜.2 i₀
    have hcard_eq : 𝒜.card = 1 :=
      le_antisymm hcard (Finset.one_le_card.mpr ⟨A, hA_mem⟩)
    obtain ⟨B, hB⟩ := Finset.card_eq_one.mp hcard_eq
    subst hB
    rw [Finset.mem_singleton] at hA_mem
    subst hA_mem
    refine ⟨A, (h𝒜.1 A (Finset.mem_singleton_self A)).1, fun i ↦ ?_⟩
    obtain ⟨C, hC_mem, hCi⟩ := h𝒜.2 i
    rw [Finset.mem_singleton] at hC_mem
    rwa [← hC_mem]
  · intro h
    exact le_antisymm (pVertexCoverNumber_le_one_of_hasPropertyP h) (one_le_pVertexCoverNumber G)

/-- A vertex `i` of a simple graph `G` is isolated if no vertex of `G` is adjacent to `i`. -/
def IsIsolated {V : Type*} (G : SimpleGraph V) (i : V) : Prop :=
  ∀ j : V, ¬ G.Adj i j

/-- Unfolding equivalence for `IsIsolated`. -/
@[simp, grind =]
theorem isIsolated_iff {V : Type*} {G : SimpleGraph V} {i : V} :
    IsIsolated G i ↔ ∀ j : V, ¬ G.Adj i j :=
  Iff.rfl

/-- Exact multiplicity shift at $0$ upon deleting an isolated vertex `i` of `G` from any matrix
$A \in S(G)$: $m_{A(i)}(0) - m_A(0) = 0$ if $A_{ii} \neq 0$, and $-1$ if $A_{ii} = 0$. -/
theorem algMult_deleteVertex_sub_of_isIsolated {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {A : Matrix V V ℝ} (hA : A ∈ symmMatrixSet G)
    {i : V} (hi : IsIsolated G i) :
    (algMult (deleteVertex A i) 0 : ℤ) - (algMult A 0 : ℤ) =
      if A i i ≠ 0 then 0 else -1 := by
  obtain ⟨hSymm, hSupp⟩ := mem_symmMatrixSet_iff.mp hA
  have hoff : ∀ j : {x : V // x ≠ i}, A i j.1 = 0 ∧ A j.1 i = 0 := by
    intro j
    have hadj : ¬ (supportGraph A).Adj i j.1 := by
      rw [hSupp]
      exact hi j.1
    rw [supportGraph_adj_of_isSymm hSymm, not_and_or, not_not, not_not] at hadj
    have hij0 : A i j.1 = 0 := hadj.resolve_left j.2.symm
    exact ⟨hij0, (hSymm.apply i j.1).trans hij0⟩
  let e := equivUnitSumNe i
  have hblock :
      A.submatrix e e =
        Matrix.fromBlocks (Matrix.diagonal fun _ : Unit ↦ A i i) 0 0 (deleteVertex A i) := by
    ext (⟨⟩ | j) (⟨⟩ | k)
    · simp [e, equivUnitSumNe]
    · simp [e, equivUnitSumNe, (hoff k).1]
    · simp [e, equivUnitSumNe, (hoff j).2]
    · simp [e, equivUnitSumNe]
  have hchar :
      A.charpoly =
        (Polynomial.X - Polynomial.C (A i i)) * (deleteVertex A i).charpoly := by
    rw [← Matrix.charpoly_reindex e.symm A]
    change (A.submatrix e e).charpoly = _
    rw [hblock, Matrix.charpoly_fromBlocks_zero₁₂, Matrix.charpoly_diagonal]
    simp
  have hmul_ne :
      (Polynomial.X - Polynomial.C (A i i)) * (deleteVertex A i).charpoly ≠ 0 :=
    mul_ne_zero (Polynomial.X_sub_C_ne_zero (A i i)) (deleteVertex A i).charpoly_monic.ne_zero
  have hmult :
      algMult A 0 =
        (if (0 : ℝ) = A i i then 1 else 0) + algMult (deleteVertex A i) 0 := by
    classical
    rw [algMult_eq_rootMultiplicity, algMult_eq_rootMultiplicity, hchar,
      Polynomial.rootMultiplicity_mul hmul_ne, Polynomial.rootMultiplicity_X_sub_C]
  rw [hmult]
  by_cases haii : A i i = 0
  · simp [haii]
  · have h0ne : (0 : ℝ) ≠ A i i := Ne.symm haii
    simp [haii, h0ne]

/-- An isolated vertex `i` of `G` cannot be a $P$-vertex of any matrix $A \in S(G)$. -/
theorem not_isPVertex_of_isIsolated {V : Type*} [Fintype V]
    {G : SimpleGraph V} {A : Matrix V V ℝ} (hA : A ∈ symmMatrixSet G)
    {i : V} (hi : IsIsolated G i) :
    ¬ IsPVertex A i := by
  classical
  rw [isPVertex_iff, algMult_deleteVertex_sub_of_isIsolated hA hi]
  split_ifs <;> norm_num

/-- A graph possessing an isolated vertex does not admit a $P$-vertex covering. -/
theorem not_admitsPVertexCover_of_exists_isIsolated {V : Type*} [Fintype V]
    {G : SimpleGraph V} (h : ∃ i : V, IsIsolated G i) :
    ¬ AdmitsPVertexCover G := by
  intro hcov
  obtain ⟨i, hi⟩ := h
  obtain ⟨A, hA, -, hAi⟩ := hcov i
  exact not_isPVertex_of_isIsolated hA hi hAi

/-- Any graph `G` possessing an isolated vertex has infinite $P$-vertex covering number
($p(G) = \infty$). -/
theorem pVertexCoverNumber_eq_top_of_exists_isIsolated {V : Type*} [Fintype V]
    {G : SimpleGraph V} (h : ∃ i : V, IsIsolated G i) :
    pVertexCoverNumber G = ⊤ :=
  (pVertexCoverNumber_eq_top_iff G).mpr (not_admitsPVertexCover_of_exists_isIsolated h)

end Papers.arxiv_2608_02107
