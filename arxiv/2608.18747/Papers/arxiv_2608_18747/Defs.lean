module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alain Bretto, Alain Faisant,
   "Characteristic adjacency matrix associated with a hypergraph", arXiv:2608.18747,
   https://arxiv.org/abs/2608.18747. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Hypergraph.MultiHypergraph
public import PaperLib.Combinatorics.MixedGraph.HermitianSpectrum
public import Mathlib.Data.Finset.Sort
public import Mathlib.NumberTheory.Zsqrtd.GaussianInt

/-!
# Characteristic Adjacency Matrix of a Hypergraph: Core Definitions and Block Structure

This module formalizes the foundational hypergraph parameters, flag orderings, associated mixed
graph, Hermitian adjacency matrix $A_H$, flag-space endomorphism $\mathfrak{A}_H$, diagonal block
decompositions, basis-order similarity, and transpose-duality transformation from Alain Bretto and
Alain Faisant, *Characteristic adjacency matrix associated with a hypergraph* (`arXiv:2608.18747`),
under standard Lean axioms.

## Main declarations

- **Hypergraph incidence, standing assumptions, degrees, subhypergraphs, and derived graphs**:
  `IsEmptyEdge`, `IsIsolatedVert`, `hypergraphOfIncidence`, `IsWellFormed`, `maxDegree`,
  `minDegree`, `rank`, `edgeDegree`, `IsLoopless`, `IsSimple`, `IsLinear`,
  `traceSubhypergraph`, `partialSubhypergraph`, `lineGraph`, `twoSection`, `maxDegreeTwoSection`.
- **Flag orders, associated mixed graph, adjacency matrix, and endomorphism**:
  `FlagRevLex`, `FlagLex`, `toFlagRevLex`, `toFlagLex`, `flagRevLexOrderIsoFin`,
  `flagLexOrderIsoFin`, `associatedMixedGraph`, `adjMatrix`, `adjMatrixGaussian`, `adjEndo`,
  `adjMatrixRevLex`, `adjMatrixLex`, `onesBlock`, `tournamentHermitian`, `figureOneHypergraph`.
- **Hermiticity, maximal diagonal blocks, row/column entry counts, similarity, and dual rule**:
  `isHermitian_adjMatrix`, `isHermitian_adjMatrixRevLex`, `isHermitian_adjMatrixLex`,
  `isSymmetric_adjEndo`, `exists_orthonormal_eigenbasis_adjMatrix`,
  `ordConnected_edgeFiberRevLex`, `submatrix_adjMatrix_edgeFiberEmb`,
  `submatrix_adjMatrixRevLex_edgeFiber`, `eq_edgeFiber_of_forall_adjMatrix_eq_one`,
  `ncard_row_eq_one`, `ncard_col_eq_one`, `ncard_row_eq_I`, `ncard_row_eq_neg_I`,
  `ncard_row_eq_I_or_neg_I`, `ncard_col_eq_I_or_neg_I`,
  `exists_row_count_pos_I_ne_degree_sub_one`, `ordConnected_vertFiberLex`,
  `submatrix_adjMatrix_vertFiberEmb`, `submatrix_adjMatrixLex_vertFiber`,
  `eq_vertFiber_of_forall_adjMatrix_I_block`,
  `exists_perm_adjMatrixLex_eq_submatrix_adjMatrixRevLex`,
  `exists_perm_adjMatrixRevLex_of_linearOrder_verts`,
  `dualMatrixTransform`, `dualMatrixTransform_adjMatrixLex`,
  `dualMatrixTransform_adjMatrixRevLex`,
  `dualMatrixTransform_adjMatrixRevLex_ne_dual_revLex_figureOne`.

## Source correspondence

- `articleJLAAA2026.tex`:
  - Section 2 (lines 202–235), Section 4 Corollary 4.4 (lines 583–610), Section 6.1 (lines
    1112–1176): `IsEmptyEdge`, `IsIsolatedVert`, `hypergraphOfIncidence`, `IsWellFormed`,
    `maxDegree`, `minDegree`, `rank`, `edgeDegree`, `IsLoopless`, `IsSimple`, `IsLinear`,
    `traceSubhypergraph`, `partialSubhypergraph`, `lineGraph`, `twoSection`,
    `maxDegreeTwoSection`.
  - Section 3 (lines 239–350, Figure 1 `\label{matriceHypergarph}`): `FlagRevLex`, `FlagLex`,
    `flagRevLexOrderIsoFin`, `flagLexOrderIsoFin`, `associatedMixedGraph`, `adjMatrix`,
    `adjMatrixGaussian`, `adjEndo`, `adjMatrixRevLex`, `adjMatrixLex`, `onesBlock`,
    `tournamentHermitian`, `figureOneHypergraph`.
  - Section 4 Proposition 4.1 (`\label{resultgeneral}`, lines 356–377):
    `isHermitian_adjMatrix`, `isHermitian_adjMatrixRevLex`, `isHermitian_adjMatrixLex`,
    `isSymmetric_adjEndo`, `exists_orthonormal_eigenbasis_adjMatrix`,
    `ordConnected_edgeFiberRevLex`, `submatrix_adjMatrix_edgeFiberEmb`,
    `eq_edgeFiber_of_forall_adjMatrix_eq_one`, `ncard_row_eq_one`, `ncard_col_eq_one`,
    `ncard_row_eq_I_or_neg_I`, `ncard_col_eq_I_or_neg_I`, `ordConnected_vertFiberLex`,
    `submatrix_adjMatrix_vertFiberEmb`, `eq_vertFiber_of_forall_adjMatrix_I_block`.
  - Section 4 Remark 3 (`\label{remSimilar}`, lines 379–401):
    `exists_perm_adjMatrixLex_eq_submatrix_adjMatrixRevLex`,
    `exists_perm_adjMatrixRevLex_of_linearOrder_verts`.
  - Section 4 Proposition 4.2 (`\label{constructionMatriceChap7}`, lines 406–458):
    `dualMatrixTransform`, `dualMatrixTransform_adjMatrixLex`,
    `dualMatrixTransform_adjMatrixRevLex`.
-/

@[expose] public section

open scoped Finset Matrix

namespace Papers.arxiv_2608_18747

/-! ### 1. Hypergraph Incidence, Standing Assumptions, Degrees, Subhypergraphs & Derived Graphs -/

section Combinatorics

variable {V E : Type*}
/-- A hyperedge index `e` of `H` is *empty* if no vertex `x ∈ H.verts` forms a flag `(x, e)`. -/
def IsEmptyEdge (H : MultiHypergraph V E) (e : E) : Prop := ∀ x ∈ H.verts, (x, e) ∉ H.flags
/-- Definitional unfolding of `IsEmptyEdge`. -/
lemma isEmptyEdge_def (H : MultiHypergraph V E) (e : E) :
    IsEmptyEdge H e = ∀ x ∈ H.verts, (x, e) ∉ H.flags := rfl
/-- No ambient vertex forms a flag with `e` if and only if `H.inc e = ∅`. -/
theorem forall_notMem_flags_right_iff {H : MultiHypergraph V E} {e : E} :
    (∀ x : V, (x, e) ∉ H.flags) ↔ H.inc e = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  exact ⟨fun h x hx ↦ h x (MultiHypergraph.mem_flags_iff.mpr ⟨H.mem_edges_of_mem_inc hx, hx⟩),
    fun h x hx ↦ h x (MultiHypergraph.mem_flags_iff.mp hx).2⟩
/-- `IsEmptyEdge H e` holds if and only if `H.inc e = ∅`. -/
@[simp, grind =] theorem isEmptyEdge_iff {H : MultiHypergraph V E} {e : E} :
    IsEmptyEdge H e ↔ H.inc e = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  exact ⟨fun h x hx ↦ h x (H.mem_verts_of_mem_inc hx)
      (MultiHypergraph.mem_flags_iff.mpr ⟨H.mem_edges_of_mem_inc hx, hx⟩),
    fun h x _ hx ↦ h x (MultiHypergraph.mem_flags_iff.mp hx).2⟩
/-- A vertex `x` is *isolated* in `H` if no hyperedge `e ∈ H.edges` forms a flag `(x, e)`. -/
def IsIsolatedVert (H : MultiHypergraph V E) (x : V) : Prop := ∀ e ∈ H.edges, (x, e) ∉ H.flags
/-- Definitional unfolding of `IsIsolatedVert`. -/
lemma isIsolatedVert_def (H : MultiHypergraph V E) (x : V) :
    IsIsolatedVert H x = ∀ e ∈ H.edges, (x, e) ∉ H.flags := rfl
/-- `IsIsolatedVert H x` holds if and only if `H.incEdges x = ∅`. -/
theorem isIsolatedVert_iff_incEdges_eq_empty {H : MultiHypergraph V E} {x : V} :
    IsIsolatedVert H x ↔ H.incEdges x = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  refine ⟨fun h e he ↦ ?_, fun h e he hflag ↦
    h e (MultiHypergraph.mem_incEdges_iff.mpr ⟨he, (MultiHypergraph.mem_flags_iff.mp hflag).2⟩)⟩
  obtain ⟨he', hx'⟩ := MultiHypergraph.mem_incEdges_iff.mp he
  exact h e he' (MultiHypergraph.mem_flags_iff.mpr ⟨he', hx'⟩)
/-- `IsIsolatedVert H x` holds if and only if `H.degree x = 0`. -/
@[simp, grind =] theorem isIsolatedVert_iff {H : MultiHypergraph V E} {x : V} :
    IsIsolatedVert H x ↔ H.degree x = 0 := by
  rw [isIsolatedVert_iff_incEdges_eq_empty, MultiHypergraph.degree_def, Finset.card_eq_zero]
/-- Duality exchanges empty hyperedges of `H.dual` with isolated vertices of `H`. -/
theorem isEmptyEdge_dual_iff {H : MultiHypergraph V E} {x : V} :
    IsEmptyEdge H.dual x ↔ IsIsolatedVert H x := by
  rw [isEmptyEdge_iff, MultiHypergraph.dual_inc, isIsolatedVert_iff_incEdges_eq_empty]
/-- Duality exchanges isolated vertices of `H.dual` with empty hyperedges of `H`. -/
theorem isIsolatedVert_dual_iff {H : MultiHypergraph V E} {e : E} :
    IsIsolatedVert H.dual e ↔ IsEmptyEdge H e := by
  rw [isIsolatedVert_iff, MultiHypergraph.degree_dual, Finset.card_eq_zero, isEmptyEdge_iff]
/-- Every flag of `H` lies in the Cartesian product `H.verts ×ˢ H.edges`. -/
theorem flags_subset_product (H : MultiHypergraph V E) : H.flags ⊆ H.verts ×ˢ H.edges :=
  @Finset.filter_subset (V × E) _ (Classical.decPred _) (H.verts ×ˢ H.edges)
/-- Construct an edge-indexed finite multi-hypergraph from finite vertex and edge sets `verts`,
`edges` and an incidence subset `A ⊆ verts ×ˢ edges`. -/
noncomputable def hypergraphOfIncidence (verts : Finset V) (edges : Finset E)
    (A : Finset (V × E)) (hA : A ⊆ verts ×ˢ edges) : MultiHypergraph V E where
  verts := verts
  edges := edges
  inc e := @Finset.filter V (fun x ↦ (x, e) ∈ A) (Classical.decPred _) verts
  inc_subset_verts _ _ := @Finset.filter_subset V _ (Classical.decPred _) verts
  inc_eq_empty_of_notMem _ he := Finset.eq_empty_iff_forall_notMem.mpr fun x hx ↦
    let hmem := ((@Finset.mem_filter V _ (Classical.decPred _) verts x).mp hx).2
    he (Finset.mem_product.mp (hA hmem)).2
/-- Definitional unfolding of `hypergraphOfIncidence`. -/
lemma hypergraphOfIncidence_def (verts : Finset V) (edges : Finset E)
    (A : Finset (V × E)) (hA : A ⊆ verts ×ˢ edges) :
    (hypergraphOfIncidence verts edges A hA).verts = verts ∧
      (hypergraphOfIncidence verts edges A hA).edges = edges ∧
      ∀ e : E, (hypergraphOfIncidence verts edges A hA).inc e =
        @Finset.filter V (fun x ↦ (x, e) ∈ A) (Classical.decPred _) verts :=
  ⟨rfl, rfl, fun _ ↦ rfl⟩
/-- The flag set of `hypergraphOfIncidence verts edges A hA` recovers `A`. -/
@[simp, grind =] theorem flags_hypergraphOfIncidence (verts : Finset V) (edges : Finset E)
    (A : Finset (V × E)) (hA : A ⊆ verts ×ˢ edges) :
    (hypergraphOfIncidence verts edges A hA).flags = A := by
  ext ⟨x, e⟩
  rw [MultiHypergraph.mem_flags_iff]
  change (e ∈ edges ∧ x ∈ @Finset.filter V (fun y ↦ (y, e) ∈ A) (Classical.decPred _) verts) ↔
    (x, e) ∈ A
  rw [@Finset.mem_filter V _ (Classical.decPred _) verts x]
  exact ⟨fun ⟨_, _, h⟩ ↦ h, fun h ↦ ⟨(Finset.mem_product.mp (hA h)).2,
    (Finset.mem_product.mp (hA h)).1, h⟩⟩
/-- Reconstructing a multi-hypergraph from `H.verts`, `H.edges`, and `H.flags` recovers `H`. -/
@[simp, grind =] theorem hypergraphOfIncidence_flags (H : MultiHypergraph V E) :
    hypergraphOfIncidence H.verts H.edges H.flags (flags_subset_product H) = H := by
  refine MultiHypergraph.ext rfl rfl ?_
  ext e x
  change x ∈ @Finset.filter V (fun y ↦ (y, e) ∈ H.flags) (Classical.decPred _) H.verts ↔
    x ∈ H.inc e
  rw [@Finset.mem_filter V _ (Classical.decPred _) H.verts x, MultiHypergraph.mem_flags_iff]
  exact ⟨fun ⟨_, _, hx⟩ ↦ hx, fun hx ↦ ⟨H.mem_verts_of_mem_inc hx, H.mem_edges_of_mem_inc hx, hx⟩⟩
/-- Standing well-formedness condition on a hypergraph: no isolated vertices in `H.verts` and no
empty hyperedges in `H.edges`. -/
def IsWellFormed (H : MultiHypergraph V E) : Prop :=
  (∀ x ∈ H.verts, ¬ IsIsolatedVert H x) ∧ (∀ e ∈ H.edges, ¬ IsEmptyEdge H e)
/-- Definitional unfolding of `IsWellFormed`. -/
lemma isWellFormed_def (H : MultiHypergraph V E) :
    IsWellFormed H =
      ((∀ x ∈ H.verts, ¬ IsIsolatedVert H x) ∧ (∀ e ∈ H.edges, ¬ IsEmptyEdge H e)) := rfl
/-- Degree and nonemptiness characterization of `IsWellFormed`. -/
theorem isWellFormed_iff {H : MultiHypergraph V E} :
    IsWellFormed H ↔
      (∀ x ∈ H.verts, H.degree x ≠ 0) ∧ (∀ e ∈ H.edges, (H.inc e).Nonempty) := by
  simp_rw [IsWellFormed, isIsolatedVert_iff, isEmptyEdge_iff, Finset.nonempty_iff_ne_empty]
/-- Every hyperedge of a well-formed hypergraph is nonempty. -/
theorem IsWellFormed.inc_nonempty {H : MultiHypergraph V E} (hH : IsWellFormed H)
    {e : E} (he : e ∈ H.edges) : (H.inc e).Nonempty := (isWellFormed_iff.mp hH).2 e he
/-- Every vertex of a well-formed hypergraph has a nonempty incident-edge star. -/
theorem IsWellFormed.incEdges_nonempty {H : MultiHypergraph V E} (hH : IsWellFormed H)
    {x : V} (hx : x ∈ H.verts) : (H.incEdges x).Nonempty :=
  Finset.nonempty_iff_ne_empty.mpr fun h ↦ hH.1 x hx (isIsolatedVert_iff_incEdges_eq_empty.mpr h)
/-- Every vertex of a well-formed hypergraph has positive degree. -/
theorem IsWellFormed.pos_degree {H : MultiHypergraph V E} (hH : IsWellFormed H)
    {x : V} (hx : x ∈ H.verts) : 0 < H.degree x :=
  Nat.pos_of_ne_zero ((isWellFormed_iff.mp hH).1 x hx)
/-- Every hyperedge of a well-formed hypergraph has positive cardinality. -/
theorem IsWellFormed.pos_card_inc {H : MultiHypergraph V E} (hH : IsWellFormed H)
    {e : E} (he : e ∈ H.edges) : 0 < #(H.inc e) := (hH.inc_nonempty he).card_pos
/-- Transpose duality preserves `IsWellFormed`. -/
theorem IsWellFormed.dual {H : MultiHypergraph V E} (hH : IsWellFormed H) :
    IsWellFormed H.dual :=
  ⟨fun e he ↦ isIsolatedVert_dual_iff.not.mpr (hH.2 e he),
   fun x hx ↦ isEmptyEdge_dual_iff.not.mpr (hH.1 x hx)⟩
/-- `H.dual` is well-formed if and only if `H` is well-formed. -/
@[simp] theorem isWellFormed_dual_iff {H : MultiHypergraph V E} :
    IsWellFormed H.dual ↔ IsWellFormed H := ⟨fun h ↦ H.dual_dual ▸ h.dual, IsWellFormed.dual⟩
/-- In a well-formed hypergraph, `H.flags` is nonempty if and only if `H.edges` is nonempty. -/
theorem IsWellFormed.flags_nonempty_iff_edges_nonempty {H : MultiHypergraph V E}
    (hH : IsWellFormed H) : H.flags.Nonempty ↔ H.edges.Nonempty := by
  refine ⟨fun ⟨p, hp⟩ ↦ ⟨p.2, (MultiHypergraph.mem_flags_iff.mp hp).1⟩, fun ⟨e, he⟩ ↦ ?_⟩
  obtain ⟨x, hx⟩ := hH.inc_nonempty he
  exact ⟨(x, e), MultiHypergraph.mem_flags_iff.mpr ⟨he, hx⟩⟩
/-- In a well-formed hypergraph, `H.flags` is nonempty if and only if `H.verts` is nonempty. -/
theorem IsWellFormed.flags_nonempty_iff_verts_nonempty {H : MultiHypergraph V E}
    (hH : IsWellFormed H) : H.flags.Nonempty ↔ H.verts.Nonempty := by
  refine ⟨fun ⟨p, hp⟩ ↦ ⟨p.1, (MultiHypergraph.mem_flags_iff_mem_verts_and_edges.mp hp).1⟩,
    fun ⟨x, hx⟩ ↦ ?_⟩
  obtain ⟨e, he⟩ := hH.incEdges_nonempty hx
  exact ⟨(x, e), MultiHypergraph.mem_flags_iff.mpr (MultiHypergraph.mem_incEdges_iff.mp he)⟩
/-- Maximum vertex degree $\Delta(H) = \sup_{x \in V} d_H(x)$ of `H`. -/
noncomputable def maxDegree (H : MultiHypergraph V E) : ℕ := H.verts.sup H.degree
/-- Definitional unfolding of `maxDegree`. -/
lemma maxDegree_def (H : MultiHypergraph V E) : maxDegree H = H.verts.sup H.degree := rfl
/-- Minimum vertex degree $\delta(H) = \inf_{x \in V} d_H(x)$ of `H` (`0` when `H.verts = ∅`). -/
noncomputable def minDegree (H : MultiHypergraph V E) : ℕ :=
  if h : H.verts.Nonempty then H.verts.inf' h H.degree else 0
/-- Definitional unfolding of `minDegree`. -/
lemma minDegree_def (H : MultiHypergraph V E) :
    minDegree H = if h : H.verts.Nonempty then H.verts.inf' h H.degree else 0 := rfl
/-- Rank $r(H) = \sup_{e \in E} |\varepsilon(e)|$ of `H`. -/
def rank (H : MultiHypergraph V E) : ℕ := H.edges.sup fun e ↦ #(H.inc e)
/-- Definitional unfolding of `rank`. -/
lemma rank_def (H : MultiHypergraph V E) : rank H = H.edges.sup fun e ↦ #(H.inc e) := rfl
/-- Degree $d(e) = \sum_{x \in \varepsilon(e)} (d_H(x) - 1)$ of a hyperedge `e` in `H`. -/
noncomputable def edgeDegree (H : MultiHypergraph V E) (e : E) : ℕ :=
  ∑ x ∈ H.inc e, (H.degree x - 1)
/-- Definitional unfolding of `edgeDegree`. -/
lemma edgeDegree_def (H : MultiHypergraph V E) (e : E) :
    edgeDegree H e = ∑ x ∈ H.inc e, (H.degree x - 1) := rfl
/-- Every vertex degree is bounded above by `maxDegree H`. -/
theorem degree_le_maxDegree (H : MultiHypergraph V E) (x : V) : H.degree x ≤ maxDegree H := by
  by_cases hx : x ∈ H.verts
  · exact Finset.le_sup hx
  · rw [H.degree_eq_zero_of_notMem hx]; exact Nat.zero_le _
/-- Every active vertex `x ∈ H.verts` has degree at least `minDegree H`. -/
theorem minDegree_le_degree {H : MultiHypergraph V E} {x : V} (hx : x ∈ H.verts) :
    minDegree H ≤ H.degree x := by
  rw [minDegree_def]
  split_ifs with hne
  · exact Finset.inf'_le H.degree hx
  · exact False.elim (hne ⟨x, hx⟩)
/-- `minDegree H` never exceeds `maxDegree H`. -/
theorem minDegree_le_maxDegree (H : MultiHypergraph V E) : minDegree H ≤ maxDegree H := by
  rw [minDegree_def]
  split_ifs with hne
  · obtain ⟨x, hx⟩ := hne
    exact (Finset.inf'_le H.degree hx).trans (degree_le_maxDegree H x)
  · exact Nat.zero_le _
/-- Every hyperedge cardinality `#(H.inc e)` is bounded above by `rank H`. -/
theorem card_inc_le_rank (H : MultiHypergraph V E) (e : E) : #(H.inc e) ≤ rank H := by
  by_cases he : e ∈ H.edges
  · exact Finset.le_sup (f := fun a ↦ #(H.inc a)) he
  · rw [H.inc_eq_empty_of_notMem he, Finset.card_empty]; exact Nat.zero_le _
/-- A hypergraph with nonempty vertex set attains `maxDegree H` at some `x ∈ H.verts`. -/
theorem exists_eq_maxDegree {H : MultiHypergraph V E} (h : H.verts.Nonempty) :
    ∃ x ∈ H.verts, H.degree x = maxDegree H := by
  obtain ⟨x, hx, hsup⟩ := Finset.exists_mem_eq_sup H.verts h H.degree
  exact ⟨x, hx, hsup.symm⟩
/-- A hypergraph with nonempty vertex set attains `minDegree H` at some `x ∈ H.verts`. -/
theorem exists_eq_minDegree {H : MultiHypergraph V E} (h : H.verts.Nonempty) :
    ∃ x ∈ H.verts, H.degree x = minDegree H := by
  rw [minDegree_def]
  split_ifs
  obtain ⟨x, hx, hinf⟩ := Finset.exists_mem_eq_inf' h H.degree
  exact ⟨x, hx, hinf.symm⟩
/-- A hypergraph with nonempty edge set attains `rank H` at some `e ∈ H.edges`. -/
theorem exists_eq_rank {H : MultiHypergraph V E} (h : H.edges.Nonempty) :
    ∃ e ∈ H.edges, #(H.inc e) = rank H := by
  obtain ⟨e, he, hsup⟩ := Finset.exists_mem_eq_sup H.edges h (fun a ↦ #(H.inc a))
  exact ⟨e, he, hsup.symm⟩
/-- The maximum degree of the dual hypergraph `H.dual` equals `rank H`. -/
@[simp, grind =] theorem maxDegree_dual (H : MultiHypergraph V E) : maxDegree H.dual = rank H :=
  Finset.sup_congr rfl fun e _ ↦ H.degree_dual e
/-- The rank of the dual hypergraph `H.dual` equals `maxDegree H`. -/
@[simp, grind =] theorem rank_dual (H : MultiHypergraph V E) : rank H.dual = maxDegree H := by
  rw [← maxDegree_dual, H.dual_dual]
/-- `H` is *loopless* if every hyperedge `e ∈ H.edges` contains at least `2` vertices. -/
def IsLoopless (H : MultiHypergraph V E) : Prop := ∀ e ∈ H.edges, 2 ≤ #(H.inc e)
/-- Definitional unfolding of `IsLoopless`. -/
lemma isLoopless_def (H : MultiHypergraph V E) :
    IsLoopless H = ∀ e ∈ H.edges, 2 ≤ #(H.inc e) := rfl
/-- `H` is *simple* if `H.inc` is injective on `H.edges` and `H` is loopless. -/
def IsSimple (H : MultiHypergraph V E) : Prop :=
  Set.InjOn H.inc (H.edges : Set E) ∧ IsLoopless H
/-- Definitional unfolding of `IsSimple`. -/
lemma isSimple_def (H : MultiHypergraph V E) :
    IsSimple H = (Set.InjOn H.inc (H.edges : Set E) ∧ IsLoopless H) := rfl
/-- `H` is *linear* if any two distinct hyperedges in `H.edges` share at most one vertex. -/
def IsLinear (H : MultiHypergraph V E) : Prop :=
  let _ := Classical.decEq V
  (H.edges : Set E).Pairwise fun e₁ e₂ ↦ #(H.inc e₁ ∩ H.inc e₂) ≤ 1
/-- Definitional unfolding of `IsLinear`. -/
lemma isLinear_def (H : MultiHypergraph V E) :
    IsLinear H = (let _ := Classical.decEq V
      (H.edges : Set E).Pairwise fun e₁ e₂ ↦ #(H.inc e₁ ∩ H.inc e₂) ≤ 1) := rfl
/-- Under `[DecidableEq V]`, `IsLinear H` means `#(H.inc e₁ ∩ H.inc e₂) ≤ 1` pairwise. -/
lemma isLinear_iff_card_inter_le_one [DecidableEq V] {H : MultiHypergraph V E} :
    IsLinear H ↔ (H.edges : Set E).Pairwise fun e₁ e₂ ↦ #(H.inc e₁ ∩ H.inc e₂) ≤ 1 := by
  unfold IsLinear; rw [Subsingleton.elim (Classical.decEq V) inferInstance]
/-- Set-level characterization of `IsLinear H`: distinct hyperedges meet in at most one vertex. -/
theorem isLinear_iff_forall {H : MultiHypergraph V E} :
    IsLinear H ↔ ∀ ⦃e₁⦄, e₁ ∈ H.edges → ∀ ⦃e₂⦄, e₂ ∈ H.edges → e₁ ≠ e₂ →
      ∀ ⦃x y⦄, x ∈ H.inc e₁ → x ∈ H.inc e₂ → y ∈ H.inc e₁ → y ∈ H.inc e₂ → x = y := by
  classical
  rw [isLinear_iff_card_inter_le_one]
  exact ⟨fun h e₁ he₁ e₂ he₂ hne x y hx₁ hx₂ hy₁ hy₂ ↦
      Finset.card_le_one.mp (h he₁ he₂ hne) x (Finset.mem_inter.mpr ⟨hx₁, hx₂⟩)
        y (Finset.mem_inter.mpr ⟨hy₁, hy₂⟩),
    fun h e₁ he₁ e₂ he₂ hne ↦ Finset.card_le_one.mpr fun x hx y hy ↦
      h he₁ he₂ hne (Finset.mem_inter.mp hx).1 (Finset.mem_inter.mp hx).2
        (Finset.mem_inter.mp hy).1 (Finset.mem_inter.mp hy).2⟩
/-- Transpose duality preserves linearity of a hypergraph. -/
theorem IsLinear.dual {H : MultiHypergraph V E} (h : IsLinear H) : IsLinear H.dual := by
  rw [isLinear_iff_forall] at h ⊢
  intro x₁ _ x₂ _ hne e₁ e₂ he₁₁ he₁₂ he₂₁ he₂₂
  by_contra he_ne
  exact hne (h (MultiHypergraph.mem_incEdges_iff.mp he₁₁).1
    (MultiHypergraph.mem_incEdges_iff.mp he₂₁).1 he_ne
    (MultiHypergraph.mem_incEdges_iff.mp he₁₁).2 (MultiHypergraph.mem_incEdges_iff.mp he₂₁).2
    (MultiHypergraph.mem_incEdges_iff.mp he₁₂).2 (MultiHypergraph.mem_incEdges_iff.mp he₂₂).2)
/-- `H.dual` is linear if and only if `H` is linear. -/
@[simp] theorem isLinear_dual_iff {H : MultiHypergraph V E} : IsLinear H.dual ↔ IsLinear H :=
  ⟨fun h ↦ H.dual_dual ▸ h.dual, IsLinear.dual⟩
/-- The *trace subhypergraph* of `H` on `V' : Finset V`, restricting vertices to `V'`,
intersecting each hyperedge with `V'`, and discarding empty hyperedges. -/
noncomputable def traceSubhypergraph (H : MultiHypergraph V E) (V' : Finset V) :
    MultiHypergraph V E where
  verts := @Finset.filter V (· ∈ V') (Classical.decPred _) H.verts
  edges := @Finset.filter E
    (fun e ↦ (@Finset.filter V (· ∈ V') (Classical.decPred _) (H.inc e)).Nonempty)
    (Classical.decPred _) H.edges
  inc e := @Finset.filter V (· ∈ V') (Classical.decPred _) (H.inc e)
  inc_subset_verts e he x hx := by
    have he' := ((@Finset.mem_filter E _ (Classical.decPred _) H.edges e).mp he).1
    obtain ⟨hxe, hxV'⟩ := (@Finset.mem_filter V _ (Classical.decPred _) (H.inc e) x).mp hx
    exact (@Finset.mem_filter V _ (Classical.decPred _) H.verts x).mpr
      ⟨H.inc_subset_verts he' hxe, hxV'⟩
  inc_eq_empty_of_notMem e he := Finset.eq_empty_iff_forall_notMem.mpr fun x hx ↦
    let ⟨hxe, _⟩ := (@Finset.mem_filter V _ (Classical.decPred _) (H.inc e) x).mp hx
    he ((@Finset.mem_filter E _ (Classical.decPred _) H.edges e).mpr
      ⟨H.mem_edges_of_mem_inc hxe, ⟨x, hx⟩⟩)
/-- Definitional unfolding of `traceSubhypergraph`. -/
lemma traceSubhypergraph_def (H : MultiHypergraph V E) (V' : Finset V) :
    (traceSubhypergraph H V').verts =
        @Finset.filter V (· ∈ V') (Classical.decPred _) H.verts ∧
      (traceSubhypergraph H V').edges = @Finset.filter E
        (fun e ↦ (@Finset.filter V (· ∈ V') (Classical.decPred _) (H.inc e)).Nonempty)
        (Classical.decPred _) H.edges ∧
      ∀ e : E, (traceSubhypergraph H V').inc e =
        @Finset.filter V (· ∈ V') (Classical.decPred _) (H.inc e) := ⟨rfl, rfl, fun _ ↦ rfl⟩
/-- The flags of `traceSubhypergraph H V'` are the flags of `H` with vertex in `V'`. -/
@[simp] theorem flags_traceSubhypergraph (H : MultiHypergraph V E) (V' : Finset V) :
    (traceSubhypergraph H V').flags =
      @Finset.filter (V × E) (fun p ↦ p.1 ∈ V') (Classical.decPred _) H.flags := by
  ext ⟨x, e⟩
  rw [MultiHypergraph.mem_flags_iff, @Finset.mem_filter (V × E) _ (Classical.decPred _) H.flags,
    MultiHypergraph.mem_flags_iff]
  change (e ∈ @Finset.filter E
      (fun a ↦ (@Finset.filter V (· ∈ V') (Classical.decPred _) (H.inc a)).Nonempty)
      (Classical.decPred _) H.edges ∧
    x ∈ @Finset.filter V (· ∈ V') (Classical.decPred _) (H.inc e)) ↔
    (e ∈ H.edges ∧ x ∈ H.inc e) ∧ x ∈ V'
  rw [@Finset.mem_filter E _ (Classical.decPred _) H.edges e,
    @Finset.mem_filter V _ (Classical.decPred _) (H.inc e) x]
  exact ⟨fun ⟨⟨he, _⟩, hx, hxV'⟩ ↦ ⟨⟨he, hx⟩, hxV'⟩,
    fun ⟨⟨he, hx⟩, hxV'⟩ ↦ ⟨⟨he, ⟨x,
      (@Finset.mem_filter V _ (Classical.decPred _) (H.inc e) x).mpr ⟨hx, hxV'⟩⟩⟩, hx, hxV'⟩⟩
/-- Well-formedness is preserved by `traceSubhypergraph`. -/
theorem IsWellFormed.traceSubhypergraph {H : MultiHypergraph V E} (hH : IsWellFormed H)
    (V' : Finset V) : IsWellFormed (traceSubhypergraph H V') := by
  refine ⟨fun x hx h_iso ↦ ?_, fun e he hemp ↦
    Finset.nonempty_iff_ne_empty.mp
      ((@Finset.mem_filter E _ (Classical.decPred _) H.edges e).mp he).2
      (isEmptyEdge_iff.mp hemp)⟩
  obtain ⟨hxH, hxV'⟩ := (@Finset.mem_filter V _ (Classical.decPred _) H.verts x).mp hx
  obtain ⟨e, he⟩ := hH.incEdges_nonempty hxH
  obtain ⟨heH, hxe⟩ := MultiHypergraph.mem_incEdges_iff.mp he
  have hx_inc : x ∈ (Papers.arxiv_2608_18747.traceSubhypergraph H V').inc e :=
    (@Finset.mem_filter V _ (Classical.decPred _) (H.inc e) x).mpr ⟨hxe, hxV'⟩
  have he' : e ∈ (Papers.arxiv_2608_18747.traceSubhypergraph H V').edges :=
    (@Finset.mem_filter E _ (Classical.decPred _) H.edges e).mpr ⟨heH, ⟨x, hx_inc⟩⟩
  exact h_iso e he' (MultiHypergraph.mem_flags_iff.mpr ⟨he', hx_inc⟩)
/-- The *partial subhypergraph* of `H` generated by `E' : Finset E`, with edge set `H.edges ∩ E'`
and vertex set $\bigcup_{e \in H.\mathrm{edges} \cap E'} \varepsilon(e)$. -/
noncomputable def partialSubhypergraph (H : MultiHypergraph V E) (E' : Finset E) :
    MultiHypergraph V E where
  verts :=
    let _ := Classical.decEq V
    (@Finset.filter E (· ∈ E') (Classical.decPred _) H.edges).biUnion H.inc
  edges := @Finset.filter E (· ∈ E') (Classical.decPred _) H.edges
  inc e := @Finset.filter V (fun _ ↦ e ∈ E') (Classical.decPred _) (H.inc e)
  inc_subset_verts e he x hx := by
    let _ := Classical.decEq V
    exact Finset.mem_biUnion.mpr
      ⟨e, he, ((@Finset.mem_filter V _ (Classical.decPred _) (H.inc e) x).mp hx).1⟩
  inc_eq_empty_of_notMem e he := Finset.eq_empty_iff_forall_notMem.mpr fun x hx ↦
    let ⟨hxe, heE'⟩ := (@Finset.mem_filter V _ (Classical.decPred _) (H.inc e) x).mp hx
    he ((@Finset.mem_filter E _ (Classical.decPred _) H.edges e).mpr
      ⟨H.mem_edges_of_mem_inc hxe, heE'⟩)
/-- Definitional unfolding of `partialSubhypergraph`. -/
lemma partialSubhypergraph_def (H : MultiHypergraph V E) (E' : Finset E) :
    (partialSubhypergraph H E').verts = (let _ := Classical.decEq V
        (@Finset.filter E (· ∈ E') (Classical.decPred _) H.edges).biUnion H.inc) ∧
      (partialSubhypergraph H E').edges =
        @Finset.filter E (· ∈ E') (Classical.decPred _) H.edges ∧
      ∀ e : E, (partialSubhypergraph H E').inc e =
        @Finset.filter V (fun _ ↦ e ∈ E') (Classical.decPred _) (H.inc e) :=
  ⟨rfl, rfl, fun _ ↦ rfl⟩
/-- On retained hyperedges `e ∈ E'`, `(partialSubhypergraph H E').inc e` equals `H.inc e`. -/
@[simp] lemma partialSubhypergraph_inc_of_mem {H : MultiHypergraph V E} {E' : Finset E} {e : E}
    (he : e ∈ E') : (partialSubhypergraph H E').inc e = H.inc e := by
  ext x
  change x ∈ @Finset.filter V (fun _ ↦ e ∈ E') (Classical.decPred _) (H.inc e) ↔ x ∈ H.inc e
  rw [@Finset.mem_filter V _ (Classical.decPred _) (H.inc e) x]
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, he⟩⟩
/-- Outside `E'`, `(partialSubhypergraph H E').inc e` is empty. -/
@[simp] lemma partialSubhypergraph_inc_of_notMem {H : MultiHypergraph V E} {E' : Finset E} {e : E}
    (he : e ∉ E') : (partialSubhypergraph H E').inc e = ∅ := by
  ext x
  change x ∈ @Finset.filter V (fun _ ↦ e ∈ E') (Classical.decPred _) (H.inc e) ↔ x ∈ ∅
  rw [@Finset.mem_filter V _ (Classical.decPred _) (H.inc e) x]; simp [he]
/-- The flags of `partialSubhypergraph H E'` are the flags of `H` with edge in `E'`. -/
@[simp] theorem flags_partialSubhypergraph (H : MultiHypergraph V E) (E' : Finset E) :
    (partialSubhypergraph H E').flags =
      @Finset.filter (V × E) (fun p ↦ p.2 ∈ E') (Classical.decPred _) H.flags := by
  ext ⟨x, e⟩
  rw [MultiHypergraph.mem_flags_iff, @Finset.mem_filter (V × E) _ (Classical.decPred _) H.flags,
    MultiHypergraph.mem_flags_iff]
  change (e ∈ @Finset.filter E (· ∈ E') (Classical.decPred _) H.edges ∧
      x ∈ @Finset.filter V (fun _ ↦ e ∈ E') (Classical.decPred _) (H.inc e)) ↔
    (e ∈ H.edges ∧ x ∈ H.inc e) ∧ e ∈ E'
  rw [@Finset.mem_filter E _ (Classical.decPred _) H.edges e,
    @Finset.mem_filter V _ (Classical.decPred _) (H.inc e) x]
  tauto
/-- Well-formedness is preserved by `partialSubhypergraph`. -/
theorem IsWellFormed.partialSubhypergraph {H : MultiHypergraph V E} (hH : IsWellFormed H)
    (E' : Finset E) : IsWellFormed (partialSubhypergraph H E') := by
  refine ⟨fun x hx h_iso ↦ ?_, fun e he hemp ↦ ?_⟩
  · let _ := Classical.decEq V
    obtain ⟨e, he, hxe⟩ : ∃ e ∈ @Finset.filter E (· ∈ E') (Classical.decPred _) H.edges,
        x ∈ H.inc e := Finset.mem_biUnion.mp hx
    have heE' := ((@Finset.mem_filter E _ (Classical.decPred _) H.edges e).mp he).2
    have hx_inc : x ∈ (Papers.arxiv_2608_18747.partialSubhypergraph H E').inc e := by
      rwa [partialSubhypergraph_inc_of_mem heE']
    exact h_iso e he (MultiHypergraph.mem_flags_iff.mpr ⟨he, hx_inc⟩)
  · obtain ⟨heH, heE'⟩ := (@Finset.mem_filter E _ (Classical.decPred _) H.edges e).mp he
    have h_eq := isEmptyEdge_iff.mp hemp
    rw [partialSubhypergraph_inc_of_mem heE'] at h_eq
    exact Finset.nonempty_iff_ne_empty.mp (hH.inc_nonempty heH) h_eq
/-- The *line graph* $L(H)$ on `H.edges`, with distinct hyperedges adjacent when they intersect. -/
def lineGraph (H : MultiHypergraph V E) : SimpleGraph H.edges where
  Adj e₁ e₂ := e₁ ≠ e₂ ∧ ∃ x : V, x ∈ H.inc e₁.1 ∧ x ∈ H.inc e₂.1
  symm := ⟨fun _ _ ⟨hne, x, hx₁, hx₂⟩ ↦ ⟨hne.symm, x, hx₂, hx₁⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩
/-- Definitional unfolding of `(lineGraph H).Adj`. -/
lemma lineGraph_def (H : MultiHypergraph V E) (e₁ e₂ : H.edges) :
    (lineGraph H).Adj e₁ e₂ = (e₁ ≠ e₂ ∧ ∃ x : V, x ∈ H.inc e₁.1 ∧ x ∈ H.inc e₂.1) := rfl
/-- Adjacency characterization in `lineGraph H`. -/
@[simp, grind =] theorem lineGraph_adj {H : MultiHypergraph V E} {e₁ e₂ : H.edges} :
    (lineGraph H).Adj e₁ e₂ ↔ e₁ ≠ e₂ ∧ ∃ x : V, x ∈ H.inc e₁.1 ∧ x ∈ H.inc e₂.1 := Iff.rfl
/-- Under `[DecidableEq V]`, adjacency in `lineGraph H` is `(H.inc e₁ ∩ H.inc e₂).Nonempty`. -/
theorem lineGraph_adj_iff_inter_nonempty [DecidableEq V] {H : MultiHypergraph V E}
    {e₁ e₂ : H.edges} :
    (lineGraph H).Adj e₁ e₂ ↔ e₁ ≠ e₂ ∧ (H.inc e₁.1 ∩ H.inc e₂.1).Nonempty := by
  simp [Finset.Nonempty]
/-- The *`2`-section* $[H]_2$ on `H.verts`, with distinct vertices adjacent when they lie in a
common hyperedge of `H`. -/
def twoSection (H : MultiHypergraph V E) : SimpleGraph H.verts where
  Adj x y := x ≠ y ∧ ∃ e ∈ H.edges, x.1 ∈ H.inc e ∧ y.1 ∈ H.inc e
  symm := ⟨fun _ _ ⟨hne, e, he, hx, hy⟩ ↦ ⟨hne.symm, e, he, hy, hx⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩
/-- Definitional unfolding of `(twoSection H).Adj`. -/
lemma twoSection_def (H : MultiHypergraph V E) (x y : H.verts) :
    (twoSection H).Adj x y = (x ≠ y ∧ ∃ e ∈ H.edges, x.1 ∈ H.inc e ∧ y.1 ∈ H.inc e) := rfl
/-- Adjacency characterization in `twoSection H`. -/
@[simp, grind =] theorem twoSection_adj {H : MultiHypergraph V E} {x y : H.verts} :
    (twoSection H).Adj x y ↔ x ≠ y ∧ ∃ e ∈ H.edges, x.1 ∈ H.inc e ∧ y.1 ∈ H.inc e := Iff.rfl
/-- Maximum vertex degree $\Delta([H]_2)$ of the `2`-section `twoSection H`. -/
noncomputable def maxDegreeTwoSection (H : MultiHypergraph V E) : ℕ :=
  let _ : DecidableRel (twoSection H).Adj := Classical.decRel _
  (Finset.univ : Finset H.verts).sup fun x ↦ (twoSection H).degree x
/-- Definitional unfolding of `maxDegreeTwoSection`. -/
lemma maxDegreeTwoSection_def (H : MultiHypergraph V E) :
    maxDegreeTwoSection H = (let _ : DecidableRel (twoSection H).Adj := Classical.decRel _
      (Finset.univ : Finset H.verts).sup fun x ↦ (twoSection H).degree x) := rfl
/-- Under decidable adjacency on `twoSection H`, every degree is bounded by
`maxDegreeTwoSection H`. -/
theorem degree_twoSection_le_maxDegreeTwoSection (H : MultiHypergraph V E)
    [DecidableRel (twoSection H).Adj] (x : H.verts) :
    (twoSection H).degree x ≤ maxDegreeTwoSection H := by
  unfold maxDegreeTwoSection
  rw [Subsingleton.elim (Classical.decRel (twoSection H).Adj) inferInstance]
  exact Finset.le_sup (f := fun v ↦ (twoSection H).degree v) (Finset.mem_univ x)
/-- Neighbor-set cardinality bound in `twoSection H` without decidable adjacency hypotheses. -/
theorem ncard_neighborSet_twoSection_le_maxDegreeTwoSection (H : MultiHypergraph V E)
    (x : H.verts) : ((twoSection H).neighborSet x).ncard ≤ maxDegreeTwoSection H := by
  let _ : DecidableRel (twoSection H).Adj := Classical.decRel _
  rw [SimpleGraph.ncard_neighborSet]; exact degree_twoSection_le_maxDegreeTwoSection H x

end Combinatorics

/-! ### 2. Flag Orders, Associated Mixed Graph, Adjacency Matrix, and Endomorphism -/

section OrdersAndMatrix

variable {V E : Type*}
/-- Wrapper around `H.flags` carrying the reverse-lexicographic order $VE^{rl}$ (edge then vert). -/
@[ext]
structure FlagRevLex (H : MultiHypergraph V E) where
  /-- Wrap a flag of `H` in `FlagRevLex H`. -/
  ofFlag ::
  /-- Underlying flag in `H.flags`. -/
  toFlag : H.flags
/-- Wrapper around `H.flags` carrying the lexicographic order $VE^l$ (vertex then edge). -/
@[ext]
structure FlagLex (H : MultiHypergraph V E) where
  /-- Wrap a flag of `H` in `FlagLex H`. -/
  ofFlag ::
  /-- Underlying flag in `H.flags`. -/
  toFlag : H.flags
/-- Canonical equivalence `H.flags ≃ FlagRevLex H`. -/
def toFlagRevLex (H : MultiHypergraph V E) : H.flags ≃ FlagRevLex H :=
  ⟨FlagRevLex.ofFlag, FlagRevLex.toFlag, fun _ ↦ rfl, fun _ ↦ rfl⟩
/-- Canonical equivalence `H.flags ≃ FlagLex H`. -/
def toFlagLex (H : MultiHypergraph V E) : H.flags ≃ FlagLex H :=
  ⟨FlagLex.ofFlag, FlagLex.toFlag, fun _ ↦ rfl, fun _ ↦ rfl⟩
/-- Unwrapping `toFlagRevLex H p` recovers `p`. -/
@[simp] lemma toFlag_toFlagRevLex (H : MultiHypergraph V E) (p : H.flags) :
    (toFlagRevLex H p).toFlag = p := rfl
/-- Inverse evaluation of `toFlagRevLex H`. -/
@[simp] lemma toFlagRevLex_symm_apply (H : MultiHypergraph V E) (p : FlagRevLex H) :
    (toFlagRevLex H).symm p = p.toFlag := rfl
/-- Rewrapping `p.toFlag` in `FlagRevLex H` recovers `p`. -/
@[simp] lemma toFlagRevLex_toFlag (H : MultiHypergraph V E) (p : FlagRevLex H) :
    toFlagRevLex H p.toFlag = p := rfl
/-- Unwrapping `toFlagLex H p` recovers `p`. -/
@[simp] lemma toFlag_toFlagLex (H : MultiHypergraph V E) (p : H.flags) :
    (toFlagLex H p).toFlag = p := rfl
/-- Inverse evaluation of `toFlagLex H`. -/
@[simp] lemma toFlagLex_symm_apply (H : MultiHypergraph V E) (p : FlagLex H) :
    (toFlagLex H).symm p = p.toFlag := rfl
/-- Rewrapping `p.toFlag` in `FlagLex H` recovers `p`. -/
@[simp] lemma toFlagLex_toFlag (H : MultiHypergraph V E) (p : FlagLex H) :
    toFlagLex H p.toFlag = p := rfl
/-- `Fintype` instance on `FlagRevLex H` induced by `toFlagRevLex H`. -/
noncomputable instance instFintypeFlagRevLex (H : MultiHypergraph V E) :
    Fintype (FlagRevLex H) := Fintype.ofEquiv H.flags (toFlagRevLex H)
/-- `Fintype` instance on `FlagLex H` induced by `toFlagLex H`. -/
noncomputable instance instFintypeFlagLex (H : MultiHypergraph V E) :
    Fintype (FlagLex H) := Fintype.ofEquiv H.flags (toFlagLex H)
/-- `FlagRevLex H` has cardinality `#H.flags`. -/
@[simp] theorem card_flagRevLex (H : MultiHypergraph V E) :
    Fintype.card (FlagRevLex H) = #H.flags := by
  rw [Fintype.card_congr (toFlagRevLex H).symm, Fintype.card_coe]
/-- `FlagLex H` has cardinality `#H.flags`. -/
@[simp] theorem card_flagLex (H : MultiHypergraph V E) :
    Fintype.card (FlagLex H) = #H.flags := by
  rw [Fintype.card_congr (toFlagLex H).symm, Fintype.card_coe]
/-- Reverse-lexicographic linear order $VE^{rl}$ on `FlagRevLex H` (edge index, then vertex). -/
instance instLinearOrderFlagRevLex (H : MultiHypergraph V E) [LinearOrder V] [LinearOrder E] :
    LinearOrder (FlagRevLex H) :=
  LinearOrder.lift' (fun p : FlagRevLex H ↦ toLex (p.toFlag.1.2, p.toFlag.1.1)) fun p q h ↦ by
    have hpq : (p.toFlag.1.2, p.toFlag.1.1) = (q.toFlag.1.2, q.toFlag.1.1) := congrArg ofLex h
    ext : 2; exact Prod.ext (Prod.mk.inj hpq).2 (Prod.mk.inj hpq).1
/-- Lexicographic linear order $VE^l$ on `FlagLex H` (vertex, then edge index). -/
instance instLinearOrderFlagLex (H : MultiHypergraph V E) [LinearOrder V] [LinearOrder E] :
    LinearOrder (FlagLex H) :=
  LinearOrder.lift' (fun p : FlagLex H ↦ toLex p.toFlag.1) fun _ _ h ↦ by
    ext : 1; exact Subtype.ext (congrArg ofLex h)
/-- Characterization of `≤` in `FlagRevLex H` ($VE^{rl}$). -/
@[simp] theorem flagRevLex_le_iff {H : MultiHypergraph V E} [LinearOrder V] [LinearOrder E]
    {p q : FlagRevLex H} :
    p ≤ q ↔ p.toFlag.1.2 < q.toFlag.1.2 ∨
      (p.toFlag.1.2 = q.toFlag.1.2 ∧ p.toFlag.1.1 ≤ q.toFlag.1.1) := Prod.Lex.toLex_le_toLex
/-- Characterization of `<` in `FlagRevLex H` ($VE^{rl}$). -/
@[simp] theorem flagRevLex_lt_iff {H : MultiHypergraph V E} [LinearOrder V] [LinearOrder E]
    {p q : FlagRevLex H} :
    p < q ↔ p.toFlag.1.2 < q.toFlag.1.2 ∨
      (p.toFlag.1.2 = q.toFlag.1.2 ∧ p.toFlag.1.1 < q.toFlag.1.1) := Prod.Lex.toLex_lt_toLex
/-- Characterization of `≤` in `FlagLex H` ($VE^l$). -/
@[simp] theorem flagLex_le_iff {H : MultiHypergraph V E} [LinearOrder V] [LinearOrder E]
    {p q : FlagLex H} :
    p ≤ q ↔ p.toFlag.1.1 < q.toFlag.1.1 ∨
      (p.toFlag.1.1 = q.toFlag.1.1 ∧ p.toFlag.1.2 ≤ q.toFlag.1.2) := Prod.Lex.toLex_le_toLex
/-- Characterization of `<` in `FlagLex H` ($VE^l$). -/
@[simp] theorem flagLex_lt_iff {H : MultiHypergraph V E} [LinearOrder V] [LinearOrder E]
    {p q : FlagLex H} :
    p < q ↔ p.toFlag.1.1 < q.toFlag.1.1 ∨
      (p.toFlag.1.1 = q.toFlag.1.1 ∧ p.toFlag.1.2 < q.toFlag.1.2) := Prod.Lex.toLex_lt_toLex
/-- Canonical order isomorphism `FlagRevLex H ≃o Fin #H.flags` in $VE^{rl}$ order. -/
noncomputable def flagRevLexOrderIsoFin (H : MultiHypergraph V E)
    [LinearOrder V] [LinearOrder E] : FlagRevLex H ≃o Fin #H.flags :=
  (Fintype.orderIsoFinOfCardEq (FlagRevLex H) (card_flagRevLex H)).symm
/-- Canonical order isomorphism `FlagLex H ≃o Fin #H.flags` in $VE^l$ order. -/
noncomputable def flagLexOrderIsoFin (H : MultiHypergraph V E)
    [LinearOrder V] [LinearOrder E] : FlagLex H ≃o Fin #H.flags :=
  (Fintype.orderIsoFinOfCardEq (FlagLex H) (card_flagLex H)).symm
/-- The *associated mixed graph* $G_H$ on `H.flags`, with digons on shared hyperedges
(`p.1.1 ≠ q.1.1 ∧ p.1.2 = q.1.2`) and oriented arcs on shared vertices with `p.1.2 < q.1.2`. -/
def associatedMixedGraph (H : MultiHypergraph V E) [LinearOrder E] : MixedGraph H.flags :=
  ⟨⟨fun p q ↦ p.1.1 ≠ q.1.1 ∧ p.1.2 = q.1.2,
    ⟨fun _ _ ⟨hne, heq⟩ ↦ ⟨hne.symm, heq.symm⟩⟩, ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩⟩,
   fun p q ↦ p.1.1 = q.1.1 ∧ p.1.2 < q.1.2,
   fun _ _ ⟨_, hlt⟩ ⟨_, hgt⟩ ↦ lt_asymm hlt hgt,
   fun _ _ ⟨hne, _⟩ ⟨heq, _⟩ ↦ hne heq⟩
/-- Digon adjacency characterization in `associatedMixedGraph H`. -/
@[simp, grind =] theorem associatedMixedGraph_digon_adj {H : MultiHypergraph V E} [LinearOrder E]
    {p q : H.flags} :
    (associatedMixedGraph H).digon.Adj p q ↔ p.1.1 ≠ q.1.1 ∧ p.1.2 = q.1.2 := Iff.rfl
/-- Oriented arc characterization in `associatedMixedGraph H`. -/
@[simp, grind =] theorem associatedMixedGraph_arc {H : MultiHypergraph V E} [LinearOrder E]
    {p q : H.flags} :
    (associatedMixedGraph H).arc p q ↔ p.1.1 = q.1.1 ∧ p.1.2 < q.1.2 := Iff.rfl
/-- Underlying-graph adjacency in `associatedMixedGraph H`. -/
theorem associatedMixedGraph_underlyingGraph_adj {H : MultiHypergraph V E} [LinearOrder E]
    {p q : H.flags} :
    (associatedMixedGraph H).underlyingGraph.Adj p q ↔
      (p.1.1 ≠ q.1.1 ∧ p.1.2 = q.1.2) ∨ (p.1.1 = q.1.1 ∧ p.1.2 ≠ q.1.2) := by
  rw [MixedGraph.underlyingGraph_adj, associatedMixedGraph_digon_adj, associatedMixedGraph_arc,
    associatedMixedGraph_arc]
  refine ⟨?_, ?_⟩
  · rintro (hd | ⟨hx, hlt⟩ | ⟨hx, hgt⟩)
    · exact .inl hd
    · exact .inr ⟨hx, ne_of_lt hlt⟩
    · exact .inr ⟨hx.symm, ne_of_gt hgt⟩
  · rintro (hd | ⟨hx, hne⟩)
    · exact .inl hd
    · exact (lt_or_gt_of_ne hne).elim (fun h ↦ .inr (.inl ⟨hx, h⟩))
        (fun h ↦ .inr (.inr ⟨hx.symm, h⟩))
/-- The *characteristic adjacency matrix* $A_H \in M_{VE}(\mathbb{C})$ of `H` in the flag basis,
defined by the five-branch rule (`1`, `0`, `+i`, `-i`, `0`). -/
noncomputable def adjMatrix (H : MultiHypergraph V E) [LinearOrder E] :
    Matrix H.flags H.flags ℂ :=
  let _ := Classical.decEq V
  Matrix.of fun p q ↦
    if p.1.1 ≠ q.1.1 ∧ p.1.2 = q.1.2 then 1
    else if p.1.1 = q.1.1 ∧ p.1.2 = q.1.2 then 0
    else if p.1.1 = q.1.1 ∧ p.1.2 < q.1.2 then Complex.I
    else if p.1.1 = q.1.1 ∧ q.1.2 < p.1.2 then -Complex.I else 0
/-- Definitional unfolding of `adjMatrix`. -/
lemma adjMatrix_def (H : MultiHypergraph V E) [LinearOrder E] :
    adjMatrix H = (let _ := Classical.decEq V
      Matrix.of fun p q ↦
        if p.1.1 ≠ q.1.1 ∧ p.1.2 = q.1.2 then 1
        else if p.1.1 = q.1.1 ∧ p.1.2 = q.1.2 then 0
        else if p.1.1 = q.1.1 ∧ p.1.2 < q.1.2 then Complex.I
        else if p.1.1 = q.1.1 ∧ q.1.2 < p.1.2 then -Complex.I else 0) := rfl
/-- Entrywise expansion of `adjMatrix H p q` under any `[DecidableEq V]` instance. -/
theorem adjMatrix_apply_of_decidableEq (H : MultiHypergraph V E) [LinearOrder E] [DecidableEq V]
    (p q : H.flags) :
    adjMatrix H p q =
      if p.1.1 ≠ q.1.1 ∧ p.1.2 = q.1.2 then 1
      else if p.1.1 = q.1.1 ∧ p.1.2 = q.1.2 then 0
      else if p.1.1 = q.1.1 ∧ p.1.2 < q.1.2 then Complex.I
      else if p.1.1 = q.1.1 ∧ q.1.2 < p.1.2 then -Complex.I else 0 := by
  unfold adjMatrix; rw [Subsingleton.elim (Classical.decEq V) inferInstance]; rfl
/-- Branch 1 of `adjMatrix`: distinct vertices in the same hyperedge give entry `1`. -/
@[simp] theorem adjMatrix_apply_same_edge {H : MultiHypergraph V E} [LinearOrder E]
    {p q : H.flags} (hx : p.1.1 ≠ q.1.1) (he : p.1.2 = q.1.2) : adjMatrix H p q = 1 := by
  classical rw [adjMatrix_apply_of_decidableEq]; simp [hx, he]
/-- Branch 2 of `adjMatrix`: every diagonal entry `(p, p)` equals `0`. -/
@[simp] theorem adjMatrix_apply_self (H : MultiHypergraph V E) [LinearOrder E] (p : H.flags) :
    adjMatrix H p p = 0 := by
  classical rw [adjMatrix_apply_of_decidableEq]; simp
/-- Branch 2' of `adjMatrix`: equal vertices and equal hyperedges give entry `0`. -/
theorem adjMatrix_apply_eq_vert_eq_edge {H : MultiHypergraph V E} [LinearOrder E]
    {p q : H.flags} (hx : p.1.1 = q.1.1) (he : p.1.2 = q.1.2) : adjMatrix H p q = 0 := by
  obtain rfl : p = q := Subtype.ext (Prod.ext hx he); exact adjMatrix_apply_self H p
/-- Branch 3 of `adjMatrix`: equal vertices with `p.1.2 < q.1.2` give entry `Complex.I`. -/
@[simp] theorem adjMatrix_apply_lt_edge {H : MultiHypergraph V E} [LinearOrder E]
    {p q : H.flags} (hx : p.1.1 = q.1.1) (he : p.1.2 < q.1.2) :
    adjMatrix H p q = Complex.I := by
  classical rw [adjMatrix_apply_of_decidableEq]; simp [hx, ne_of_lt he, he]
/-- Branch 4 of `adjMatrix`: equal vertices with `q.1.2 < p.1.2` give entry `-Complex.I`. -/
@[simp] theorem adjMatrix_apply_gt_edge {H : MultiHypergraph V E} [LinearOrder E]
    {p q : H.flags} (hx : p.1.1 = q.1.1) (he : q.1.2 < p.1.2) :
    adjMatrix H p q = -Complex.I := by
  classical rw [adjMatrix_apply_of_decidableEq]; simp [hx, ne_of_gt he, not_lt_of_gt he, he]
/-- Branch 5 of `adjMatrix`: distinct vertices in distinct hyperedges give entry `0`. -/
@[simp] theorem adjMatrix_apply_diff_vert_diff_edge {H : MultiHypergraph V E} [LinearOrder E]
    {p q : H.flags} (hx : p.1.1 ≠ q.1.1) (he : p.1.2 ≠ q.1.2) : adjMatrix H p q = 0 := by
  classical rw [adjMatrix_apply_of_decidableEq]; simp [hx, he]
private lemma complex_I_ne_one : (Complex.I : ℂ) ≠ 1 :=
  fun h ↦ by have := congrArg Complex.re h; norm_num at this
private lemma neg_complex_I_ne_one : (-Complex.I : ℂ) ≠ 1 :=
  fun h ↦ by have := congrArg Complex.re h; norm_num at this
private lemma neg_complex_I_ne_I : (-Complex.I : ℂ) ≠ Complex.I :=
  fun h ↦ by have := congrArg Complex.im h; norm_num at this
/-- Entry `1` in `adjMatrix H` characterizes distinct vertices in the same hyperedge. -/
theorem adjMatrix_eq_one_iff {H : MultiHypergraph V E} [LinearOrder E] {p q : H.flags} :
    adjMatrix H p q = 1 ↔ p.1.1 ≠ q.1.1 ∧ p.1.2 = q.1.2 := by
  classical rw [adjMatrix_apply_of_decidableEq]
  by_cases h1 : p.1.1 ≠ q.1.1 ∧ p.1.2 = q.1.2
  · simp [h1]
  · simp only [h1, ↓reduceIte, iff_false]
    split_ifs <;> simp [complex_I_ne_one, neg_complex_I_ne_one]
/-- Entry `Complex.I` in `adjMatrix H` characterizes equal vertices with `p.1.2 < q.1.2`. -/
theorem adjMatrix_eq_I_iff {H : MultiHypergraph V E} [LinearOrder E] {p q : H.flags} :
    adjMatrix H p q = Complex.I ↔ p.1.1 = q.1.1 ∧ p.1.2 < q.1.2 := by
  classical rw [adjMatrix_apply_of_decidableEq]
  by_cases hx : p.1.1 = q.1.1
  · rcases lt_trichotomy p.1.2 q.1.2 with hlt | heq | hgt
    · simp [hx, ne_of_lt hlt, hlt]
    · simp [hx, heq, Complex.I_ne_zero.symm]
    · simp [hx, ne_of_gt hgt, not_lt_of_gt hgt, hgt, neg_complex_I_ne_I]
  · by_cases he : p.1.2 = q.1.2 <;> simp [hx, he, complex_I_ne_one.symm, Complex.I_ne_zero.symm]
/-- Entry `-Complex.I` in `adjMatrix H` characterizes equal vertices with `q.1.2 < p.1.2`. -/
theorem adjMatrix_eq_neg_I_iff {H : MultiHypergraph V E} [LinearOrder E] {p q : H.flags} :
    adjMatrix H p q = -Complex.I ↔ p.1.1 = q.1.1 ∧ q.1.2 < p.1.2 := by
  classical rw [adjMatrix_apply_of_decidableEq]
  by_cases hx : p.1.1 = q.1.1
  · rcases lt_trichotomy p.1.2 q.1.2 with hlt | heq | hgt
    · simp [hx, ne_of_lt hlt, hlt, le_of_lt hlt, neg_complex_I_ne_I.symm]
    · simp [hx, heq, (neg_ne_zero.mpr Complex.I_ne_zero).symm]
    · simp [hx, ne_of_gt hgt, not_lt_of_gt hgt, hgt]
  · by_cases he : p.1.2 = q.1.2 <;>
      simp [hx, he, neg_complex_I_ne_one.symm, (neg_ne_zero.mpr Complex.I_ne_zero).symm]
/-- Entry `±Complex.I` in `adjMatrix H` characterizes distinct flags sharing the same vertex. -/
theorem adjMatrix_eq_I_or_neg_I_iff {H : MultiHypergraph V E} [LinearOrder E] {p q : H.flags} :
    (adjMatrix H p q = Complex.I ∨ adjMatrix H p q = -Complex.I) ↔
      p.1.1 = q.1.1 ∧ p.1.2 ≠ q.1.2 := by
  rw [adjMatrix_eq_I_iff, adjMatrix_eq_neg_I_iff]
  exact ⟨fun h ↦ h.elim (fun ⟨hx, hlt⟩ ↦ ⟨hx, ne_of_lt hlt⟩)
      (fun ⟨hx, hgt⟩ ↦ ⟨hx, ne_of_gt hgt⟩),
    fun ⟨hx, hne⟩ ↦ (lt_or_gt_of_ne hne).imp (fun h ↦ ⟨hx, h⟩) (fun h ↦ ⟨hx, h⟩)⟩
/-- Nonzero entries of `adjMatrix H` coincide with edges of
`(associatedMixedGraph H).underlyingGraph`. -/
theorem adjMatrix_ne_zero_iff {H : MultiHypergraph V E} [LinearOrder E] {p q : H.flags} :
    adjMatrix H p q ≠ 0 ↔ (associatedMixedGraph H).underlyingGraph.Adj p q := by
  rw [associatedMixedGraph_underlyingGraph_adj]
  classical
  rw [adjMatrix_apply_of_decidableEq]
  by_cases hx : p.1.1 = q.1.1
  · rcases lt_trichotomy p.1.2 q.1.2 with hlt | heq | hgt <;>
      simp [*, ne_of_lt, ne_of_gt, not_lt_of_gt, Complex.I_ne_zero]
  · by_cases he : p.1.2 = q.1.2 <;> simp [hx, he]
/-- `adjMatrix H` equals `(associatedMixedGraph H).hermitianAdjMatrix Complex.I`. -/
theorem adjMatrix_eq_hermitianAdjMatrix (H : MultiHypergraph V E) [LinearOrder E] :
    adjMatrix H = @MixedGraph.hermitianAdjMatrix _ (associatedMixedGraph H) Complex.I
      (Classical.decRel _) (Classical.decRel _) := by
  classical
  ext p q
  rw [adjMatrix_apply_of_decidableEq,
    @MixedGraph.hermitianAdjMatrix_apply _ (associatedMixedGraph H) Complex.I
      (Classical.decRel _) (Classical.decRel _) p q]
  simp only [associatedMixedGraph_digon_adj, associatedMixedGraph_arc, Complex.star_def,
    Complex.conj_I]
  by_cases hx : p.1.1 = q.1.1
  · rcases lt_trichotomy p.1.2 q.1.2 with hlt | heq | hgt <;>
      simp [*, ne_of_lt, ne_of_gt, not_lt_of_gt]
  · by_cases he : p.1.2 = q.1.2 <;> simp [hx, he, Ne.symm hx]
/-- Gaussian-integer lift $A_H^{\mathbb{Z}[i]} \in M_{VE}(\mathbb{Z}[i])$ of `adjMatrix H`. -/
noncomputable def adjMatrixGaussian (H : MultiHypergraph V E) [LinearOrder E] :
    Matrix H.flags H.flags GaussianInt :=
  let _ := Classical.decEq V
  Matrix.of fun p q ↦
    if p.1.1 ≠ q.1.1 ∧ p.1.2 = q.1.2 then 1
    else if p.1.1 = q.1.1 ∧ p.1.2 = q.1.2 then 0
    else if p.1.1 = q.1.1 ∧ p.1.2 < q.1.2 then ⟨0, 1⟩
    else if p.1.1 = q.1.1 ∧ q.1.2 < p.1.2 then ⟨0, -1⟩ else 0
/-- Definitional unfolding of `adjMatrixGaussian`. -/
lemma adjMatrixGaussian_def (H : MultiHypergraph V E) [LinearOrder E] :
    adjMatrixGaussian H = (let _ := Classical.decEq V
      Matrix.of fun p q ↦
        if p.1.1 ≠ q.1.1 ∧ p.1.2 = q.1.2 then 1
        else if p.1.1 = q.1.1 ∧ p.1.2 = q.1.2 then 0
        else if p.1.1 = q.1.1 ∧ p.1.2 < q.1.2 then ⟨0, 1⟩
        else if p.1.1 = q.1.1 ∧ q.1.2 < p.1.2 then ⟨0, -1⟩ else 0) := rfl
/-- Mapping `adjMatrixGaussian H` along `GaussianInt.toComplex` recovers `adjMatrix H`. -/
@[simp] theorem map_toComplex_adjMatrixGaussian (H : MultiHypergraph V E) [LinearOrder E] :
    (adjMatrixGaussian H).map GaussianInt.toComplex = adjMatrix H := by
  classical
  ext p q; unfold adjMatrixGaussian
  rw [adjMatrix_apply_of_decidableEq, Subsingleton.elim (Classical.decEq V) inferInstance]
  simp only [Matrix.map_apply, Matrix.of_apply]; split_ifs <;> simp [GaussianInt.toComplex_def]
/-- Every entry of `adjMatrix H` lies in the range of `GaussianInt.toComplex` ($\mathbb{Z}[i]$). -/
theorem adjMatrix_apply_mem_gaussianInt (H : MultiHypergraph V E) [LinearOrder E]
    (p q : H.flags) : adjMatrix H p q ∈ Set.range GaussianInt.toComplex :=
  ⟨adjMatrixGaussian H p q, by rw [← map_toComplex_adjMatrixGaussian H, Matrix.map_apply]⟩
/-- The *characteristic endomorphism* $\mathfrak{A}_H$ on `EuclideanSpace ℂ H.flags`. -/
noncomputable def adjEndo (H : MultiHypergraph V E) [LinearOrder E] :
    Module.End ℂ (EuclideanSpace ℂ H.flags) :=
  let _ := Classical.decEq H.flags; (adjMatrix H).toEuclideanLin
/-- Definitional unfolding of `adjEndo`. -/
lemma adjEndo_def (H : MultiHypergraph V E) [LinearOrder E] :
    adjEndo H = (let _ := Classical.decEq H.flags; (adjMatrix H).toEuclideanLin) := rfl
/-- Under `[DecidableEq V]`, `adjEndo H` equals `(adjMatrix H).toEuclideanLin`. -/
theorem adjEndo_eq_toEuclideanLin (H : MultiHypergraph V E) [LinearOrder E] [DecidableEq V] :
    adjEndo H = (adjMatrix H).toEuclideanLin := by
  unfold adjEndo; rw [Subsingleton.elim (Classical.decEq H.flags) inferInstance]
/-- Coordinate evaluation of `adjEndo H` on a flag-space vector `ξ`. -/
@[simp] theorem adjEndo_apply (H : MultiHypergraph V E) [LinearOrder E]
    (ξ : EuclideanSpace ℂ H.flags) (p : H.flags) :
    adjEndo H ξ p = ∑ q : H.flags, adjMatrix H p q * ξ q := rfl
/-- Orthonormal flag basis of `EuclideanSpace ℂ H.flags`. -/
noncomputable def flagBasis (H : MultiHypergraph V E) :
    OrthonormalBasis H.flags ℂ (EuclideanSpace ℂ H.flags) := EuclideanSpace.basisFun H.flags ℂ
/-- Definitional unfolding of `flagBasis`. -/
lemma flagBasis_def (H : MultiHypergraph V E) :
    flagBasis H = EuclideanSpace.basisFun H.flags ℂ := rfl
/-- Row-sum expansion of row `p` of `adjMatrix H` in `flagBasis H`, matching
$\sum_{y \neq x} ye + \sum_{a > e} i\,xa - \sum_{a < e} i\,xa$. -/
theorem row_sum_adjMatrix_flagBasis (H : MultiHypergraph V E) [LinearOrder E] (p : H.flags) :
    ∑ q : H.flags, adjMatrix H p q • flagBasis H q =
      (∑ q ∈ @Finset.filter H.flags (fun q ↦ q.1.1 ≠ p.1.1 ∧ q.1.2 = p.1.2)
          (Classical.decPred _) Finset.univ, flagBasis H q) +
      (∑ q ∈ @Finset.filter H.flags (fun q ↦ q.1.1 = p.1.1 ∧ p.1.2 < q.1.2)
          (Classical.decPred _) Finset.univ, Complex.I • flagBasis H q) -
      (∑ q ∈ @Finset.filter H.flags (fun q ↦ q.1.1 = p.1.1 ∧ q.1.2 < p.1.2)
          (Classical.decPred _) Finset.univ, Complex.I • flagBasis H q) := by
  classical
  rw [Subsingleton.elim (Classical.decPred (fun q : H.flags ↦ q.1.1 ≠ p.1.1 ∧ q.1.2 = p.1.2))
      inferInstance,
    Subsingleton.elim (Classical.decPred (fun q : H.flags ↦ q.1.1 = p.1.1 ∧ p.1.2 < q.1.2))
      inferInstance,
    Subsingleton.elim (Classical.decPred (fun q : H.flags ↦ q.1.1 = p.1.1 ∧ q.1.2 < p.1.2))
      inferInstance,
    Finset.sum_filter, Finset.sum_filter, Finset.sum_filter,
    ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  by_cases hx : q.1.1 = p.1.1
  · rcases lt_trichotomy p.1.2 q.1.2 with hlt | heq | hgt
    · rw [adjMatrix_apply_lt_edge hx.symm hlt]; simp [hx, hlt, not_lt_of_gt hlt]
    · rw [adjMatrix_apply_eq_vert_eq_edge hx.symm heq]; simp [hx, heq]
    · rw [adjMatrix_apply_gt_edge hx.symm hgt]; simp [hx, hgt, not_lt_of_gt hgt, neg_smul]
  · by_cases he : q.1.2 = p.1.2
    · rw [adjMatrix_apply_same_edge (Ne.symm hx) he.symm]; simp [hx, he]
    · rw [adjMatrix_apply_diff_vert_diff_edge (Ne.symm hx) (Ne.symm he)]; simp [hx, he]
/-- Under `[DecidableEq V]`, action of `adjEndo H` on `EuclideanSpace.single p 1`. -/
theorem adjEndo_single_one (H : MultiHypergraph V E) [LinearOrder E] [DecidableEq V]
    (p : H.flags) :
    adjEndo H (EuclideanSpace.single p 1) =
      ∑ r : H.flags, adjMatrix H r p • EuclideanSpace.single r (1 : ℂ) := by
  refine (EuclideanSpace.basisFun H.flags ℂ).repr.injective ?_
  ext q
  simp [adjEndo_apply, PiLp.single_apply]
/-- Reverse-lexicographically ordered matrix $A_H \in M_{|VE|}(\mathbb{C})$ ($VE^{rl}$). -/
noncomputable def adjMatrixRevLex (H : MultiHypergraph V E) [LinearOrder V] [LinearOrder E] :
    Matrix (Fin #H.flags) (Fin #H.flags) ℂ :=
  (adjMatrix H).submatrix
    ((toFlagRevLex H).symm ∘ (flagRevLexOrderIsoFin H).symm)
    ((toFlagRevLex H).symm ∘ (flagRevLexOrderIsoFin H).symm)
/-- Definitional unfolding of `adjMatrixRevLex`. -/
lemma adjMatrixRevLex_def (H : MultiHypergraph V E) [LinearOrder V] [LinearOrder E] :
    adjMatrixRevLex H = (adjMatrix H).submatrix
      ((toFlagRevLex H).symm ∘ (flagRevLexOrderIsoFin H).symm)
      ((toFlagRevLex H).symm ∘ (flagRevLexOrderIsoFin H).symm) := rfl
/-- Entrywise evaluation of `adjMatrixRevLex H`. -/
@[simp] theorem adjMatrixRevLex_apply (H : MultiHypergraph V E) [LinearOrder V] [LinearOrder E]
    (i j : Fin #H.flags) :
    adjMatrixRevLex H i j = adjMatrix H (((flagRevLexOrderIsoFin H).symm i).toFlag)
      (((flagRevLexOrderIsoFin H).symm j).toFlag) := rfl
/-- Lexicographically ordered adjacency matrix $A_H^l \in M_{|VE|}(\mathbb{C})$ ($VE^l$). -/
noncomputable def adjMatrixLex (H : MultiHypergraph V E) [LinearOrder V] [LinearOrder E] :
    Matrix (Fin #H.flags) (Fin #H.flags) ℂ :=
  (adjMatrix H).submatrix
    ((toFlagLex H).symm ∘ (flagLexOrderIsoFin H).symm)
    ((toFlagLex H).symm ∘ (flagLexOrderIsoFin H).symm)
/-- Definitional unfolding of `adjMatrixLex`. -/
lemma adjMatrixLex_def (H : MultiHypergraph V E) [LinearOrder V] [LinearOrder E] :
    adjMatrixLex H = (adjMatrix H).submatrix
      ((toFlagLex H).symm ∘ (flagLexOrderIsoFin H).symm)
      ((toFlagLex H).symm ∘ (flagLexOrderIsoFin H).symm) := rfl
/-- Entrywise evaluation of `adjMatrixLex H`. -/
@[simp] theorem adjMatrixLex_apply (H : MultiHypergraph V E) [LinearOrder V] [LinearOrder E]
    (i j : Fin #H.flags) :
    adjMatrixLex H i j = adjMatrix H (((flagLexOrderIsoFin H).symm i).toFlag)
      (((flagLexOrderIsoFin H).symm j).toFlag) := rfl
/-- The $r \times r$ all-ones-off-diagonal Hermitian block $M_r$. -/
def onesBlock (r : ℕ) : Matrix (Fin r) (Fin r) ℂ := Matrix.of fun i j ↦ if i = j then 0 else 1
/-- Definitional unfolding of `onesBlock`. -/
lemma onesBlock_def (r : ℕ) : onesBlock r = Matrix.of fun i j ↦ if i = j then 0 else 1 := rfl
/-- Entrywise evaluation of `onesBlock r`. -/
@[simp] theorem onesBlock_apply (r : ℕ) (i j : Fin r) :
    onesBlock r i j = if i = j then 0 else 1 := rfl
/-- `onesBlock r` is Hermitian for every `r : ℕ`. -/
theorem isHermitian_onesBlock (r : ℕ) : (onesBlock r).IsHermitian := by
  ext i j; simp only [Matrix.conjTranspose_apply, onesBlock_apply]
  by_cases h : i = j <;> simp [h, eq_comm]
/-- The $n \times n$ tournament Hermitian block $N_n$ (`+i` above diagonal, `-i` below). -/
def tournamentHermitian (n : ℕ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i j ↦ if i < j then Complex.I else if j < i then -Complex.I else 0
/-- Definitional unfolding of `tournamentHermitian`. -/
lemma tournamentHermitian_def (n : ℕ) : tournamentHermitian n =
    Matrix.of fun i j ↦ if i < j then Complex.I else if j < i then -Complex.I else 0 := rfl
/-- Entrywise evaluation of `tournamentHermitian n`. -/
@[simp] theorem tournamentHermitian_apply (n : ℕ) (i j : Fin n) :
    tournamentHermitian n i j =
      if i < j then Complex.I else if j < i then -Complex.I else 0 := rfl
/-- `tournamentHermitian n` is Hermitian for every `n : ℕ`. -/
theorem isHermitian_tournamentHermitian (n : ℕ) : (tournamentHermitian n).IsHermitian := by
  ext i j; simp only [Matrix.conjTranspose_apply, tournamentHermitian_apply, Complex.star_def]
  rcases lt_trichotomy i j with hlt | rfl | hgt <;> simp [*, not_lt_of_gt]
/-- Running benchmark hypergraph on `Fin 4` vertices and `Fin 3` hyperedges with
$e_0 = \{0, 1, 2\}$, $e_1 = \{0, 3\}$, and $e_2 = \{2, 3\}$ (`7` flags). -/
def figureOneHypergraph : MultiHypergraph (Fin 4) (Fin 3) where
  verts := Finset.univ
  edges := Finset.univ
  inc | 0 => {0, 1, 2} | 1 => {0, 3} | 2 => {2, 3}
  inc_subset_verts e _ := by fin_cases e <;> decide
  inc_eq_empty_of_notMem e he := False.elim (he (Finset.mem_univ e))
/-- `figureOneHypergraph` has `7` flags. -/
@[simp] theorem card_flags_figureOneHypergraph : #figureOneHypergraph.flags = 7 := by
  rw [← MultiHypergraph.sum_card_inc_eq_card_flags]; decide
private lemma degree_figureOne_eq {v : Fin 4} {S : Finset (Fin 3)}
    (hS : ∀ e : Fin 3, (e ∈ figureOneHypergraph.edges ∧ v ∈ figureOneHypergraph.inc e) ↔ e ∈ S) :
    figureOneHypergraph.degree v = #S := by
  rw [MultiHypergraph.degree_def]; congr 1; ext e; rw [MultiHypergraph.mem_incEdges_iff, hS]
/-- Vertex degrees of `figureOneHypergraph`: `(2, 1, 2, 2)`. -/
theorem degree_figureOneHypergraph :
    figureOneHypergraph.degree 0 = 2 ∧ figureOneHypergraph.degree 1 = 1 ∧
      figureOneHypergraph.degree 2 = 2 ∧ figureOneHypergraph.degree 3 = 2 :=
  ⟨degree_figureOne_eq (S := {0, 1}) (fun e ↦ by fin_cases e <;> decide),
   degree_figureOne_eq (S := {0}) (fun e ↦ by fin_cases e <;> decide),
   degree_figureOne_eq (S := {0, 2}) (fun e ↦ by fin_cases e <;> decide),
   degree_figureOne_eq (S := {1, 2}) (fun e ↦ by fin_cases e <;> decide)⟩
/-- `figureOneHypergraph` is well-formed (no isolated vertices and no empty hyperedges). -/
theorem isWellFormed_figureOneHypergraph : IsWellFormed figureOneHypergraph := by
  rw [isWellFormed_iff]
  obtain ⟨h0, h1, h2, h3⟩ := degree_figureOneHypergraph
  refine ⟨fun x _ ↦ ?_, fun e _ ↦ by fin_cases e <;> decide⟩
  fin_cases x
  · change figureOneHypergraph.degree 0 ≠ 0; omega
  · change figureOneHypergraph.degree 1 ≠ 0; omega
  · change figureOneHypergraph.degree 2 ≠ 0; omega
  · change figureOneHypergraph.degree 3 ≠ 0; omega
/-- `figureOneHypergraph` is simple and linear. -/
theorem isSimple_and_isLinear_figureOneHypergraph :
    IsSimple figureOneHypergraph ∧ IsLinear figureOneHypergraph := by
  refine ⟨⟨fun e₁ _ e₂ _ h ↦ ?_, fun e _ ↦ by fin_cases e <;> decide⟩, ?_⟩
  · fin_cases e₁ <;> fin_cases e₂ <;> revert h <;> decide
  · rw [isLinear_iff_card_inter_le_one]
    intro e₁ _ e₂ _ hne; fin_cases e₁ <;> fin_cases e₂ <;> revert hne <;> decide

end OrdersAndMatrix

/-! ### 3. Hermiticity, Maximal Diagonal Blocks, Entry Counts, Similarity & Dual Rule -/

section BasicProperties

variable {V E : Type*}
/-- **Hermiticity of $A_H$.** The characteristic adjacency matrix `adjMatrix H` is Hermitian. -/
theorem isHermitian_adjMatrix (H : MultiHypergraph V E) [LinearOrder E] :
    (adjMatrix H).IsHermitian := by
  rw [adjMatrix_eq_hermitianAdjMatrix]
  exact @MixedGraph.isHermitian_hermitianAdjMatrix _ (associatedMixedGraph H) Complex.I
    (Classical.decRel _) (Classical.decRel _)
/-- **Hermiticity of $A_H$ in $VE^{rl}$.** `adjMatrixRevLex H` is Hermitian. -/
theorem isHermitian_adjMatrixRevLex (H : MultiHypergraph V E) [LinearOrder V] [LinearOrder E] :
    (adjMatrixRevLex H).IsHermitian := (isHermitian_adjMatrix H).submatrix _
/-- **Hermiticity of $A_H^l$ in $VE^l$.** `adjMatrixLex H` is Hermitian. -/
theorem isHermitian_adjMatrixLex (H : MultiHypergraph V E) [LinearOrder V] [LinearOrder E] :
    (adjMatrixLex H).IsHermitian := (isHermitian_adjMatrix H).submatrix _
/-- **Symmetry of $\mathfrak{A}_H$.** `adjEndo H` is symmetric on `EuclideanSpace ℂ H.flags`. -/
theorem isSymmetric_adjEndo (H : MultiHypergraph V E) [LinearOrder E] :
    (adjEndo H).IsSymmetric := by
  let _ := Classical.decEq H.flags
  exact Matrix.isSymmetric_toEuclideanLin_iff.mpr (isHermitian_adjMatrix H)
/-- **Orthonormal diagonalizability of $\mathfrak{A}_H$ with real eigenvalues.** -/
theorem exists_orthonormal_eigenbasis_adjMatrix (H : MultiHypergraph V E) [LinearOrder E] :
    ∃ (b : OrthonormalBasis H.flags ℂ (EuclideanSpace ℂ H.flags)) (μ : H.flags → ℝ),
      ∀ p : H.flags, adjEndo H (b p) = (μ p : ℂ) • b p := by
  let _ := Classical.decEq H.flags
  have hA := isHermitian_adjMatrix H
  refine ⟨hA.eigenvectorBasis, hA.eigenvalues, fun p ↦ ?_⟩
  ext q
  simpa [adjEndo_apply, Matrix.mulVec, dotProduct, Complex.real_smul] using
    congrFun (hA.mulVec_eigenvectorBasis p) q
/-- Set of flags in `FlagRevLex H` belonging to a fixed hyperedge `e : E`. -/
def edgeFiberRevLex (H : MultiHypergraph V E) (e : E) : Set (FlagRevLex H) :=
  {p : FlagRevLex H | p.toFlag.1.2 = e}
/-- Every edge fiber `edgeFiberRevLex H e` is `Set.OrdConnected` in `FlagRevLex H`. -/
theorem ordConnected_edgeFiberRevLex (H : MultiHypergraph V E) [LinearOrder V] [LinearOrder E]
    (e : E) : (edgeFiberRevLex H e).OrdConnected := by
  refine ⟨fun p hp q hq r ⟨hpr, hrq⟩ ↦ le_antisymm ?_ ?_⟩
  · rw [← show q.toFlag.1.2 = e from hq]
    exact (flagRevLex_le_iff.mp hrq).elim le_of_lt (fun h ↦ le_of_eq h.1)
  · rw [← show p.toFlag.1.2 = e from hp]
    exact (flagRevLex_le_iff.mp hpr).elim le_of_lt (fun h ↦ le_of_eq h.1)
/-- Vertex-ordered flag enumeration `Fin #(H.inc e) ↪ H.flags` of the fiber over `e ∈ H.edges`. -/
noncomputable def edgeFiberEmb (H : MultiHypergraph V E) [LinearOrder V]
    {e : E} (he : e ∈ H.edges) : Fin #(H.inc e) ↪ H.flags where
  toFun i := ⟨((H.inc e).orderEmbOfFin rfl i, e),
    MultiHypergraph.mem_flags_iff.mpr ⟨he, (H.inc e).orderEmbOfFin_mem rfl i⟩⟩
  inj' _ _ h := ((H.inc e).orderEmbOfFin rfl).injective (congrArg (fun p : H.flags ↦ p.1.1) h)
/-- Order embedding `Fin #(H.inc e) ↪o Fin #H.flags` of the edge fiber of `e` into $VE^{rl}$. -/
noncomputable def edgeFiberRevLexOrderEmb (H : MultiHypergraph V E) [LinearOrder V]
    [LinearOrder E] {e : E} (he : e ∈ H.edges) : Fin #(H.inc e) ↪o Fin #H.flags :=
  OrderEmbedding.ofMapLEIff
    (fun i ↦ flagRevLexOrderIsoFin H (toFlagRevLex H (edgeFiberEmb H he i))) fun i j ↦ by
      rw [OrderIso.le_iff_le, flagRevLex_le_iff]
      change (e < e ∨ e = e ∧ (H.inc e).orderEmbOfFin rfl i ≤ (H.inc e).orderEmbOfFin rfl j) ↔
        i ≤ j
      simp
/-- **Principal `1`-block for each hyperedge.** Restricting `adjMatrix H` to `edgeFiberEmb H he`
yields `onesBlock #(H.inc e)`. -/
@[simp] theorem submatrix_adjMatrix_edgeFiberEmb (H : MultiHypergraph V E) [LinearOrder V]
    [LinearOrder E] {e : E} (he : e ∈ H.edges) :
    (adjMatrix H).submatrix (edgeFiberEmb H he) (edgeFiberEmb H he) = onesBlock #(H.inc e) := by
  ext i j; simp only [Matrix.submatrix_apply, onesBlock_apply]
  split_ifs with hij
  · subst hij; exact adjMatrix_apply_self H _
  · exact adjMatrix_apply_same_edge
      (fun hv ↦ hij (((H.inc e).orderEmbOfFin rfl).injective hv)) rfl
/-- **Principal `1`-block in $A_H$ ($VE^{rl}$).** Restricting `adjMatrixRevLex H` along
`edgeFiberRevLexOrderEmb H he` yields `onesBlock #(H.inc e)`. -/
@[simp] theorem submatrix_adjMatrixRevLex_edgeFiber (H : MultiHypergraph V E) [LinearOrder V]
    [LinearOrder E] {e : E} (he : e ∈ H.edges) :
    (adjMatrixRevLex H).submatrix (edgeFiberRevLexOrderEmb H he)
      (edgeFiberRevLexOrderEmb H he) = onesBlock #(H.inc e) := by
  rw [← submatrix_adjMatrix_edgeFiberEmb H he]
  ext i j; simp [adjMatrixRevLex_apply, edgeFiberRevLexOrderEmb]
/-- **Maximality of each hyperedge `1`-block.** Any `S ⊇ {p | p.1.2 = e}` (for nonempty `e`) with
pairwise `adjMatrix H p q = 1` equals `{p | p.1.2 = e}`. -/
theorem eq_edgeFiber_of_forall_adjMatrix_eq_one {H : MultiHypergraph V E} [LinearOrder E]
    {e : E} (he : e ∈ H.edges) (hne : (H.inc e).Nonempty) {S : Set H.flags}
    (hsub : {p : H.flags | p.1.2 = e} ⊆ S)
    (hone : S.Pairwise fun p q ↦ adjMatrix H p q = 1) :
    S = {p : H.flags | p.1.2 = e} := by
  refine Set.Subset.antisymm (fun q hq ↦ ?_) hsub
  obtain ⟨x, hx⟩ := hne
  let p₀ : H.flags := ⟨(x, e), MultiHypergraph.mem_flags_iff.mpr ⟨he, hx⟩⟩
  by_cases hqp : q = p₀
  · subst hqp; rfl
  · exact (adjMatrix_eq_one_iff.mp (hone hq (hsub rfl) hqp)).2
/-- **Row count of `1`s in $A_H$.** `#{q | adjMatrix H p q = 1} = #(H.inc p.1.2) - 1`. -/
theorem ncard_row_eq_one (H : MultiHypergraph V E) [LinearOrder E] (p : H.flags) :
    {q : H.flags | adjMatrix H p q = 1}.ncard = #(H.inc p.1.2) - 1 := by
  classical
  have hp := MultiHypergraph.mem_flags_iff.mp p.2
  have hbij : {q : H.flags | adjMatrix H p q = 1} ≃ ((H.inc p.1.2).erase p.1.1) :=
    { toFun := fun q ↦ ⟨q.1.1.1, Finset.mem_erase.mpr
        ⟨(adjMatrix_eq_one_iff.mp q.2).1.symm,
         (adjMatrix_eq_one_iff.mp q.2).2 ▸ (MultiHypergraph.mem_flags_iff.mp q.1.2).2⟩⟩
      invFun := fun y ↦ ⟨⟨(y.1, p.1.2),
        MultiHypergraph.mem_flags_iff.mpr ⟨hp.1, Finset.mem_of_mem_erase y.2⟩⟩,
        adjMatrix_eq_one_iff.mpr ⟨(Finset.ne_of_mem_erase y.2).symm, rfl⟩⟩
      left_inv := fun ⟨⟨⟨_, _⟩, _⟩, hq⟩ ↦ by
        ext : 2; exact Prod.ext rfl (adjMatrix_eq_one_iff.mp hq).2
      right_inv := fun _ ↦ rfl }
  rw [← Nat.card_coe_set_eq, Nat.card_congr hbij, Nat.card_eq_fintype_card, Fintype.card_coe,
    Finset.card_erase_of_mem hp.2]
private lemma adjMatrix_symm_eq_iff {H : MultiHypergraph V E} [LinearOrder E]
    (p q : H.flags) (z : ℂ) : adjMatrix H q p = z ↔ adjMatrix H p q = star z := by
  rw [← (isHermitian_adjMatrix H).apply p q]
  exact ⟨fun h ↦ by rw [h], fun h ↦ by simpa using congrArg star h⟩
/-- **Column count of `1`s in $A_H$.** `#{q | adjMatrix H q p = 1} = #(H.inc p.1.2) - 1`. -/
theorem ncard_col_eq_one (H : MultiHypergraph V E) [LinearOrder E] (p : H.flags) :
    {q : H.flags | adjMatrix H q p = 1}.ncard = #(H.inc p.1.2) - 1 := by
  have heq : {q : H.flags | adjMatrix H q p = 1} = {q : H.flags | adjMatrix H p q = 1} := by
    ext q; change adjMatrix H q p = 1 ↔ adjMatrix H p q = 1
    rw [adjMatrix_symm_eq_iff, star_one]
  rw [heq, ncard_row_eq_one]
private lemma ncard_vert_edges_filter (H : MultiHypergraph V E) (p : H.flags)
    (P : E → Prop) [DecidablePred P] :
    {q : H.flags | p.1.1 = q.1.1 ∧ P q.1.2}.ncard = #((H.incEdges p.1.1).filter P) := by
  have hbij : {q : H.flags | p.1.1 = q.1.1 ∧ P q.1.2} ≃ ((H.incEdges p.1.1).filter P) :=
    { toFun := fun ⟨⟨⟨y, a⟩, hya⟩, hy, hP⟩ ↦ ⟨a, by
        have hfl := MultiHypergraph.mem_flags_iff.mp hya
        have hp_mem : p.1.1 ∈ H.inc a := hy.symm ▸ hfl.2
        exact Finset.mem_filter.mpr ⟨MultiHypergraph.mem_incEdges_iff.mpr ⟨hfl.1, hp_mem⟩, hP⟩⟩
      invFun := fun a ↦
        let ha := Finset.mem_filter.mp a.2
        let hinc := MultiHypergraph.mem_incEdges_iff.mp ha.1
        ⟨⟨(p.1.1, a.1), MultiHypergraph.mem_flags_iff.mpr ⟨hinc.1, hinc.2⟩⟩, rfl, ha.2⟩
      left_inv := fun ⟨⟨⟨_, _⟩, _⟩, hq⟩ ↦ by ext : 2; exact Prod.ext hq.1 rfl
      right_inv := fun _ ↦ rfl }
  rw [← Nat.card_coe_set_eq, Nat.card_congr hbij, Nat.card_eq_fintype_card, Fintype.card_coe]
/-- **Row count of `+I` in $A_H$.** -/
theorem ncard_row_eq_I (H : MultiHypergraph V E) [LinearOrder E] (p : H.flags) :
    {q : H.flags | adjMatrix H p q = Complex.I}.ncard =
      #((H.incEdges p.1.1).filter fun a ↦ p.1.2 < a) := by
  simp_rw [adjMatrix_eq_I_iff]; exact ncard_vert_edges_filter H p (fun a ↦ p.1.2 < a)
/-- **Row count of `-I` in $A_H$.** -/
theorem ncard_row_eq_neg_I (H : MultiHypergraph V E) [LinearOrder E] (p : H.flags) :
    {q : H.flags | adjMatrix H p q = -Complex.I}.ncard =
      #((H.incEdges p.1.1).filter fun a ↦ a < p.1.2) := by
  simp_rw [adjMatrix_eq_neg_I_iff]; exact ncard_vert_edges_filter H p (fun a ↦ a < p.1.2)
/-- **Column count of `+I` in $A_H$.** -/
theorem ncard_col_eq_I (H : MultiHypergraph V E) [LinearOrder E] (p : H.flags) :
    {q : H.flags | adjMatrix H q p = Complex.I}.ncard =
      #((H.incEdges p.1.1).filter fun a ↦ a < p.1.2) := by
  have heq : {q : H.flags | adjMatrix H q p = Complex.I} =
      {q : H.flags | adjMatrix H p q = -Complex.I} := by
    ext q; change adjMatrix H q p = Complex.I ↔ adjMatrix H p q = -Complex.I
    rw [adjMatrix_symm_eq_iff, Complex.star_def, Complex.conj_I]
  rw [heq, ncard_row_eq_neg_I]
/-- **Column count of `-I` in $A_H$.** -/
theorem ncard_col_eq_neg_I (H : MultiHypergraph V E) [LinearOrder E] (p : H.flags) :
    {q : H.flags | adjMatrix H q p = -Complex.I}.ncard =
      #((H.incEdges p.1.1).filter fun a ↦ p.1.2 < a) := by
  have heq : {q : H.flags | adjMatrix H q p = -Complex.I} =
      {q : H.flags | adjMatrix H p q = Complex.I} := by
    ext q; change adjMatrix H q p = -Complex.I ↔ adjMatrix H p q = Complex.I
    rw [adjMatrix_symm_eq_iff, star_neg, Complex.star_def, Complex.conj_I, neg_neg]
  rw [heq, ncard_row_eq_I]
/-- **Row count of `±I` in $A_H$.** Total count of `±I` in row `p` equals `H.degree p.1.1 - 1`. -/
theorem ncard_row_eq_I_or_neg_I (H : MultiHypergraph V E) [LinearOrder E] (p : H.flags) :
    {q : H.flags | adjMatrix H p q = Complex.I ∨ adjMatrix H p q = -Complex.I}.ncard =
      H.degree p.1.1 - 1 := by
  have hp_inc := MultiHypergraph.mem_incEdges_iff.mpr (MultiHypergraph.mem_flags_iff.mp p.2)
  simp_rw [adjMatrix_eq_I_or_neg_I_iff]
  rw [ncard_vert_edges_filter H p (fun a ↦ p.1.2 ≠ a)]
  have hflt : (H.incEdges p.1.1).filter (fun a ↦ p.1.2 ≠ a) = (H.incEdges p.1.1).erase p.1.2 := by
    ext a; rw [Finset.mem_filter, Finset.mem_erase, ne_comm, and_comm]
  rw [hflt, Finset.card_erase_of_mem hp_inc, MultiHypergraph.degree_def]
/-- **Column count of `±I` in $A_H$.** Total count of `±I` in column `p` is `H.degree p.1.1 - 1`. -/
theorem ncard_col_eq_I_or_neg_I (H : MultiHypergraph V E) [LinearOrder E] (p : H.flags) :
    {q : H.flags | adjMatrix H q p = Complex.I ∨ adjMatrix H q p = -Complex.I}.ncard =
      H.degree p.1.1 - 1 := by
  have heq : {q : H.flags | adjMatrix H q p = Complex.I ∨ adjMatrix H q p = -Complex.I} =
      {q : H.flags | adjMatrix H p q = Complex.I ∨ adjMatrix H p q = -Complex.I} := by
    ext q
    change (adjMatrix H q p = Complex.I ∨ adjMatrix H q p = -Complex.I) ↔
      (adjMatrix H p q = Complex.I ∨ adjMatrix H p q = -Complex.I)
    rw [adjMatrix_symm_eq_iff q p Complex.I, adjMatrix_symm_eq_iff q p (-Complex.I),
      star_neg, Complex.star_def, Complex.conj_I, neg_neg, or_comm]
  rw [heq, ncard_row_eq_I_or_neg_I]
/-- **Counterexample for literal `+I`-only reading.** On `figureOneHypergraph` (`IsWellFormed`,
`IsSimple`, `#flags = 7`), flag `(0, 1)` has `degree = 2` but zero `+I` entries in its row. -/
theorem exists_row_count_pos_I_ne_degree_sub_one :
    IsWellFormed figureOneHypergraph ∧ IsSimple figureOneHypergraph ∧
      #figureOneHypergraph.flags = 7 ∧
      ∃ p : figureOneHypergraph.flags,
        2 ≤ figureOneHypergraph.degree p.1.1 ∧
        {q : figureOneHypergraph.flags | adjMatrix figureOneHypergraph p q = Complex.I}.ncard ≠
          figureOneHypergraph.degree p.1.1 - 1 := by
  refine ⟨isWellFormed_figureOneHypergraph, isSimple_and_isLinear_figureOneHypergraph.1,
    card_flags_figureOneHypergraph, ?_⟩
  let p : figureOneHypergraph.flags :=
    ⟨(0, 1), MultiHypergraph.mem_flags_iff.mpr ⟨Finset.mem_univ 1, by decide⟩⟩
  have hdeg : figureOneHypergraph.degree p.1.1 = 2 := degree_figureOneHypergraph.1
  refine ⟨p, by omega, ?_⟩
  rw [ncard_row_eq_I, hdeg]
  have hemp : (figureOneHypergraph.incEdges p.1.1).filter (fun a ↦ p.1.2 < a) = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]; intro a ha
    obtain ⟨hinc, hlt⟩ := Finset.mem_filter.mp ha
    have hmem : (0 : Fin 4) ∈ figureOneHypergraph.inc a :=
      (MultiHypergraph.mem_incEdges_iff.mp hinc).2
    change (1 : Fin 3) < a at hlt
    revert hmem hlt; fin_cases a <;> decide
  rw [hemp, Finset.card_empty]; decide
/-- Set of flags in `FlagLex H` belonging to a fixed vertex `x : V`. -/
def vertFiberLex (H : MultiHypergraph V E) (x : V) : Set (FlagLex H) :=
  {p : FlagLex H | p.toFlag.1.1 = x}
/-- Every vertex fiber `vertFiberLex H x` is `Set.OrdConnected` in `FlagLex H`. -/
theorem ordConnected_vertFiberLex (H : MultiHypergraph V E) [LinearOrder V] [LinearOrder E]
    (x : V) : (vertFiberLex H x).OrdConnected := by
  refine ⟨fun p hp q hq r ⟨hpr, hrq⟩ ↦ le_antisymm ?_ ?_⟩
  · rw [← show q.toFlag.1.1 = x from hq]
    exact (flagLex_le_iff.mp hrq).elim le_of_lt (fun h ↦ le_of_eq h.1)
  · rw [← show p.toFlag.1.1 = x from hp]
    exact (flagLex_le_iff.mp hpr).elim le_of_lt (fun h ↦ le_of_eq h.1)
/-- Edge-ordered flag enumeration `Fin (H.degree x) ↪ H.flags` of the fiber over `x : V`. -/
noncomputable def vertFiberEmb (H : MultiHypergraph V E) [LinearOrder E]
    (x : V) : Fin (H.degree x) ↪ H.flags where
  toFun i :=
    let e := (H.incEdges x).orderEmbOfFin (H.degree_def x).symm i
    ⟨(x, e), MultiHypergraph.mem_flags_iff.mpr (MultiHypergraph.mem_incEdges_iff.mp
      ((H.incEdges x).orderEmbOfFin_mem (H.degree_def x).symm i))⟩
  inj' _ _ h := ((H.incEdges x).orderEmbOfFin (H.degree_def x).symm).injective
    (congrArg (fun p : H.flags ↦ p.1.2) h)
/-- Order embedding `Fin (H.degree x) ↪o Fin #H.flags` of the vertex fiber of `x` into $VE^l$. -/
noncomputable def vertFiberLexOrderEmb (H : MultiHypergraph V E) [LinearOrder V] [LinearOrder E]
    (x : V) : Fin (H.degree x) ↪o Fin #H.flags :=
  OrderEmbedding.ofMapLEIff (fun i ↦ flagLexOrderIsoFin H (toFlagLex H (vertFiberEmb H x i)))
    fun i j ↦ by
      rw [OrderIso.le_iff_le, flagLex_le_iff]
      change (x < x ∨ x = x ∧
        (H.incEdges x).orderEmbOfFin (H.degree_def x).symm i ≤
          (H.incEdges x).orderEmbOfFin (H.degree_def x).symm j) ↔ i ≤ j
      simp
/-- **Principal `I`-block for each vertex.** Restricting `adjMatrix H` to `vertFiberEmb H x`
yields `tournamentHermitian (H.degree x)`. -/
@[simp] theorem submatrix_adjMatrix_vertFiberEmb (H : MultiHypergraph V E) [LinearOrder E]
    (x : V) :
    (adjMatrix H).submatrix (vertFiberEmb H x) (vertFiberEmb H x) =
      tournamentHermitian (H.degree x) := by
  ext i j; simp only [Matrix.submatrix_apply, tournamentHermitian_apply]
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · simp only [hlt, ↓reduceIte]
    exact adjMatrix_apply_lt_edge rfl
      (((H.incEdges x).orderEmbOfFin (H.degree_def x).symm).strictMono hlt)
  · simp [adjMatrix_apply_self]
  · simp only [not_lt_of_gt hgt, hgt, ↓reduceIte]
    exact adjMatrix_apply_gt_edge rfl
      (((H.incEdges x).orderEmbOfFin (H.degree_def x).symm).strictMono hgt)
/-- **Principal `I`-block in $A_H^l$ ($VE^l$).** Restricting `adjMatrixLex H` along
`vertFiberLexOrderEmb H x` yields `tournamentHermitian (H.degree x)`. -/
@[simp] theorem submatrix_adjMatrixLex_vertFiber (H : MultiHypergraph V E) [LinearOrder V]
    [LinearOrder E] (x : V) :
    (adjMatrixLex H).submatrix (vertFiberLexOrderEmb H x) (vertFiberLexOrderEmb H x) =
      tournamentHermitian (H.degree x) := by
  rw [← submatrix_adjMatrix_vertFiberEmb H x]
  ext i j; simp [adjMatrixLex_apply, vertFiberLexOrderEmb]
/-- **Maximality of each vertex `I`-block.** Any `S ⊇ {p | p.1.1 = x}` (with `H.incEdges x`
nonempty) having `adjMatrix H p q = Complex.I` whenever `toFlagLex H p < toFlagLex H q` equals
`{p | p.1.1 = x}`. -/
theorem eq_vertFiber_of_forall_adjMatrix_I_block {H : MultiHypergraph V E} [LinearOrder V]
    [LinearOrder E] {x : V} (hx : (H.incEdges x).Nonempty) {S : Set H.flags}
    (hsub : {p : H.flags | p.1.1 = x} ⊆ S)
    (hI : ∀ ⦃p⦄, p ∈ S → ∀ ⦃q⦄, q ∈ S → toFlagLex H p < toFlagLex H q →
      adjMatrix H p q = Complex.I) :
    S = {p : H.flags | p.1.1 = x} := by
  refine Set.Subset.antisymm (fun q hq ↦ ?_) hsub
  obtain ⟨e, he⟩ := hx
  let p₀ : H.flags := ⟨(x, e), MultiHypergraph.mem_flags_iff.mpr
    (MultiHypergraph.mem_incEdges_iff.mp he)⟩
  have hp₀ : p₀ ∈ S := hsub rfl
  rcases lt_trichotomy (toFlagLex H p₀) (toFlagLex H q) with hlt | heq | hgt
  · exact (adjMatrix_eq_I_iff.mp (hI hp₀ hq hlt)).1.symm
  · exact ((toFlagLex H).injective heq) ▸ rfl
  · exact (adjMatrix_eq_I_iff.mp (hI hq hp₀ hgt)).1
/-- **Permutation similarity between $A_H^l$ ($VE^l$) and $A_H$ ($VE^{rl}$).** -/
theorem exists_perm_adjMatrixLex_eq_submatrix_adjMatrixRevLex (H : MultiHypergraph V E)
    [LinearOrder V] [LinearOrder E] :
    ∃ P : Equiv.Perm (Fin #H.flags), adjMatrixLex H = (adjMatrixRevLex H).submatrix P P := by
  refine ⟨(flagLexOrderIsoFin H).symm.toEquiv.trans
    ((toFlagLex H).symm.trans ((toFlagRevLex H).trans (flagRevLexOrderIsoFin H).toEquiv)), ?_⟩
  ext i j; simp [adjMatrixLex_apply, adjMatrixRevLex_apply]
/-- `adjMatrixLex H` and `adjMatrixRevLex H` share the exact same characteristic polynomial. -/
theorem charpoly_adjMatrixLex_eq_charpoly_adjMatrixRevLex (H : MultiHypergraph V E)
    [LinearOrder V] [LinearOrder E] :
    (adjMatrixLex H).charpoly = (adjMatrixRevLex H).charpoly := by
  obtain ⟨P, hP⟩ := exists_perm_adjMatrixLex_eq_submatrix_adjMatrixRevLex H
  rw [hP]; exact Matrix.charpoly_reindex P.symm (adjMatrixRevLex H)
/-- Under `[DecidableEq V]`, `adjMatrixRevLex H` and `adjMatrix H` share the same `charpoly`. -/
theorem charpoly_adjMatrixRevLex_eq_charpoly_adjMatrix (H : MultiHypergraph V E)
    [LinearOrder V] [LinearOrder E] :
    (adjMatrixRevLex H).charpoly = (adjMatrix H).charpoly :=
  Matrix.charpoly_reindex ((toFlagRevLex H).trans (flagRevLexOrderIsoFin H).toEquiv) (adjMatrix H)
/-- **Invariance under vertex re-ordering.** Any two linear orders `lo₁` and `lo₂` on `V` yield
permutation-similar reverse-lexicographic matrices `adjMatrixRevLex`. -/
theorem exists_perm_adjMatrixRevLex_of_linearOrder_verts (H : MultiHypergraph V E)
    [LinearOrder E] (lo₁ lo₂ : LinearOrder V) :
    ∃ P : Equiv.Perm (Fin #H.flags),
      @adjMatrixRevLex V E H lo₂ _ = (@adjMatrixRevLex V E H lo₁ _).submatrix P P := by
  let e₁ : H.flags ≃ Fin #H.flags :=
    (toFlagRevLex H).trans (@flagRevLexOrderIsoFin V E H lo₁ _).toEquiv
  let e₂ : H.flags ≃ Fin #H.flags :=
    (toFlagRevLex H).trans (@flagRevLexOrderIsoFin V E H lo₂ _).toEquiv
  refine ⟨e₂.symm.trans e₁, ?_⟩
  ext i j
  change adjMatrix H (e₂.symm i) (e₂.symm j) =
    adjMatrix H (e₁.symm (e₁ (e₂.symm i))) (e₁.symm (e₁ (e₂.symm j)))
  simp
/-- Entrywise transpose-duality transformation on an $n \times n$ complex matrix:
`±I ↦ 1`, `1` with `i < j` $\mapsto +i$, `1` with `j < i` $\mapsto -i$, and `0` otherwise. -/
noncomputable def dualMatrixTransform {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) :
    Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i j ↦
    let _ := Classical.decEq ℂ
    if M i j = Complex.I ∨ M i j = -Complex.I then 1
    else if M i j = 1 ∧ i < j then Complex.I
    else if M i j = 1 ∧ j < i then -Complex.I else 0
/-- Definitional unfolding of `dualMatrixTransform`. -/
lemma dualMatrixTransform_def {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) :
    dualMatrixTransform M = Matrix.of fun i j ↦
      let _ := Classical.decEq ℂ
      if M i j = Complex.I ∨ M i j = -Complex.I then 1
      else if M i j = 1 ∧ i < j then Complex.I
      else if M i j = 1 ∧ j < i then -Complex.I else 0 := rfl
private lemma dualMatrixTransform_apply_of_decidableEq {n : ℕ} [DecidableEq ℂ]
    (M : Matrix (Fin n) (Fin n) ℂ) (i j : Fin n) :
    dualMatrixTransform M i j =
      if M i j = Complex.I ∨ M i j = -Complex.I then 1
      else if M i j = 1 ∧ i < j then Complex.I
      else if M i j = 1 ∧ j < i then -Complex.I else 0 := by
  unfold dualMatrixTransform; simp only [Matrix.of_apply]
  rw [Subsingleton.elim (Classical.decEq ℂ) inferInstance]
private lemma orderIso_fin_eq_refl {n : ℕ} (φ : Fin n ≃o Fin n) (i : Fin n) : φ i = i := by
  have hmono : ∀ f : Fin n ≃o Fin n, ∀ k : ℕ, (hk : k < n) → k ≤ (f ⟨k, hk⟩).1 := fun f k ↦ by
    induction k with
    | zero => exact fun _ ↦ Nat.zero_le _
    | succ k ih =>
      intro hk
      exact Nat.succ_le_of_lt (Nat.lt_of_le_of_lt (ih (Nat.lt_of_succ_lt hk))
        (f.strictMono (Nat.lt_succ_self k)))
  have h1 := hmono φ i.1 i.2
  have h2 := hmono φ.symm (φ i).1 (φ i).2
  rw [φ.symm_apply_apply] at h2
  exact Fin.ext (le_antisymm h2 h1)
private def finOrderIsoOfEq {m n : ℕ} (h : m = n) : Fin m ≃o Fin n :=
  ⟨finCongr h, fun {_ _} ↦ Fin.le_iff_val_le_val⟩
private lemma dualMatrixTransform_entry {H : MultiHypergraph V E} [LinearOrder V] [LinearOrder E]
    {n : ℕ} {M : Matrix (Fin n) (Fin n) ℂ} {i j : Fin n} {p q : H.flags}
    (hMp : M i j = adjMatrix H p q)
    (hlt_edge : p.1.2 = q.1.2 → p.1.1 < q.1.1 → i < j)
    (hgt_edge : p.1.2 = q.1.2 → q.1.1 < p.1.1 → j < i) :
    dualMatrixTransform M i j = adjMatrix H.dual (H.flagsDualEquiv p) (H.flagsDualEquiv q) := by
  classical
  rw [dualMatrixTransform_apply_of_decidableEq, hMp]
  have hnotI : (0 : ℂ) ≠ Complex.I ∧ (0 : ℂ) ≠ -Complex.I :=
    ⟨Complex.I_ne_zero.symm, (neg_ne_zero.mpr Complex.I_ne_zero).symm⟩
  by_cases hx : p.1.1 = q.1.1
  · rcases lt_trichotomy p.1.2 q.1.2 with hlt | heq | hgt
    · rw [adjMatrix_apply_lt_edge hx hlt, adjMatrix_apply_same_edge (ne_of_lt hlt) hx]; simp
    · rw [adjMatrix_apply_eq_vert_eq_edge hx heq, adjMatrix_apply_eq_vert_eq_edge heq hx]
      simp [hnotI.1, hnotI.2]
    · rw [adjMatrix_apply_gt_edge hx hgt, adjMatrix_apply_same_edge (ne_of_gt hgt) hx]; simp
  · by_cases he : p.1.2 = q.1.2
    · rw [adjMatrix_apply_same_edge hx he]
      rcases lt_or_gt_of_ne hx with hlt_v | hgt_v
      · have hij := hlt_edge he hlt_v
        rw [adjMatrix_apply_lt_edge he hlt_v]
        simp [hij, complex_I_ne_one.symm, neg_complex_I_ne_one.symm]
      · have hji := hgt_edge he hgt_v
        rw [adjMatrix_apply_gt_edge he hgt_v]
        simp [hji, not_lt_of_gt hji, complex_I_ne_one.symm, neg_complex_I_ne_one.symm]
    · rw [adjMatrix_apply_diff_vert_diff_edge hx he, adjMatrix_apply_diff_vert_diff_edge he hx]
      simp [hnotI.1, hnotI.2]
/-- Canonical order isomorphism `FlagLex H ≃o FlagRevLex H.dual` induced by `H.flagsDualEquiv`. -/
noncomputable def flagLexDualOrderIso (H : MultiHypergraph V E) [LinearOrder V] [LinearOrder E] :
    FlagLex H ≃o FlagRevLex H.dual where
  toEquiv := (toFlagLex H).symm.trans (H.flagsDualEquiv.trans (toFlagRevLex H.dual))
  map_rel_iff' {p q} := by rw [flagRevLex_le_iff, flagLex_le_iff]; rfl
/-- **Transpose-duality matrix rule ($VE^l \to V^*E^*$).** Applying `dualMatrixTransform` to
`adjMatrixLex H` produces `adjMatrixRevLex H.dual` (up to `finCongr`). -/
theorem dualMatrixTransform_adjMatrixLex (H : MultiHypergraph V E) [LinearOrder V]
    [LinearOrder E] :
    dualMatrixTransform (adjMatrixLex H) =
      (adjMatrixRevLex H.dual).submatrix
        (finCongr (MultiHypergraph.card_flags_dual H).symm)
        (finCongr (MultiHypergraph.card_flags_dual H).symm) := by
  have hcomm : ∀ k : Fin #H.flags,
      FlagRevLex.toFlag
        ((flagRevLexOrderIsoFin H.dual).symm (finCongr (MultiHypergraph.card_flags_dual H).symm k))
        = H.flagsDualEquiv (((flagLexOrderIsoFin H).symm k).toFlag) := fun k ↦ by
    let hc := finOrderIsoOfEq (MultiHypergraph.card_flags_dual H)
    let ψ : Fin #H.flags ≃o Fin #H.flags := (flagLexOrderIsoFin H).symm.trans
      ((flagLexDualOrderIso H).trans ((flagRevLexOrderIsoFin H.dual).trans hc))
    have hstep : flagRevLexOrderIsoFin H.dual
        (flagLexDualOrderIso H ((flagLexOrderIsoFin H).symm k)) = hc.symm k :=
      hc.injective (by simpa [ψ] using orderIso_fin_eq_refl ψ k)
    exact congrArg FlagRevLex.toFlag
      ((OrderIso.symm_apply_apply (flagRevLexOrderIsoFin H.dual) _).symm.trans
        (congrArg (flagRevLexOrderIsoFin H.dual).symm hstep)).symm
  ext i j
  rw [Matrix.submatrix_apply, adjMatrixRevLex_apply, hcomm, hcomm]
  exact dualMatrixTransform_entry rfl
    (fun _ hv ↦ (flagLexOrderIsoFin H).symm.lt_iff_lt.mp (flagLex_lt_iff.mpr (.inl hv)))
    (fun _ hv ↦ (flagLexOrderIsoFin H).symm.lt_iff_lt.mp (flagLex_lt_iff.mpr (.inl hv)))
/-- **Transpose-duality matrix rule ($VE^{rl} \to (V^*E^*)^l$).** Applying `dualMatrixTransform` to
`adjMatrixRevLex H` produces `adjMatrixLex H.dual` (up to `finCongr`). -/
theorem dualMatrixTransform_adjMatrixRevLex (H : MultiHypergraph V E) [LinearOrder V]
    [LinearOrder E] :
    dualMatrixTransform (adjMatrixRevLex H) =
      (adjMatrixLex H.dual).submatrix
        (finCongr (MultiHypergraph.card_flags_dual H).symm)
        (finCongr (MultiHypergraph.card_flags_dual H).symm) := by
  let φ : FlagRevLex H ≃o FlagLex H.dual :=
    ⟨(toFlagRevLex H).symm.trans (H.flagsDualEquiv.trans (toFlagLex H.dual)),
     fun {p q} ↦ by rw [flagLex_le_iff, flagRevLex_le_iff]; rfl⟩
  have hcomm : ∀ k : Fin #H.flags,
      FlagLex.toFlag
        ((flagLexOrderIsoFin H.dual).symm (finCongr (MultiHypergraph.card_flags_dual H).symm k))
        = H.flagsDualEquiv (((flagRevLexOrderIsoFin H).symm k).toFlag) := fun k ↦ by
    let hc := finOrderIsoOfEq (MultiHypergraph.card_flags_dual H)
    let ψ : Fin #H.flags ≃o Fin #H.flags := (flagRevLexOrderIsoFin H).symm.trans
      (φ.trans ((flagLexOrderIsoFin H.dual).trans hc))
    have hstep : flagLexOrderIsoFin H.dual (φ ((flagRevLexOrderIsoFin H).symm k)) = hc.symm k :=
      hc.injective (by simpa [ψ] using orderIso_fin_eq_refl ψ k)
    exact congrArg FlagLex.toFlag
      ((OrderIso.symm_apply_apply (flagLexOrderIsoFin H.dual) _).symm.trans
        (congrArg (flagLexOrderIsoFin H.dual).symm hstep)).symm
  ext i j
  rw [Matrix.submatrix_apply, adjMatrixLex_apply, hcomm, hcomm]
  exact dualMatrixTransform_entry rfl
    (fun he hv ↦ (flagRevLexOrderIsoFin H).symm.lt_iff_lt.mp
      (flagRevLex_lt_iff.mpr (.inr ⟨he, hv⟩)))
    (fun he hv ↦ (flagRevLexOrderIsoFin H).symm.lt_iff_lt.mp
      (flagRevLex_lt_iff.mpr (.inr ⟨he.symm, hv⟩)))
private lemma orderIso_symm_zero_one {α : Type*} [LinearOrder α] {n : ℕ}
    (φ : α ≃o Fin n) (a₀ a₁ : α) (ha₀ : ∀ x : α, a₀ ≤ x) (hlt : a₀ < a₁)
    (ha₁ : ∀ x : α, a₀ < x → a₁ ≤ x) (i₀ i₁ : Fin n) (hi₀ : i₀.1 = 0) (hi₁ : i₁.1 = 1) :
    φ.symm i₀ = a₀ ∧ φ.symm i₁ = a₁ := by
  have h0_le : φ a₀ ≤ i₀ := by rw [← φ.apply_symm_apply i₀]; exact φ.monotone (ha₀ _)
  have hi0_le : i₀ ≤ φ a₀ := Fin.le_iff_val_le_val.mpr (by omega)
  have h0 : φ a₀ = i₀ := le_antisymm h0_le hi0_le
  have h0_symm : φ.symm i₀ = a₀ := φ.symm_apply_eq.mpr h0.symm
  have h_gt : a₀ < φ.symm i₁ := by
    rw [← h0_symm, OrderIso.lt_iff_lt]; exact Fin.lt_def.mpr (by omega)
  have h1 : φ a₁ ≤ i₁ := by rw [← φ.apply_symm_apply i₁]; exact φ.monotone (ha₁ _ h_gt)
  have h1' : i₀ < φ a₁ := by rw [← h0]; exact φ.strictMono hlt
  have h1_eq : φ a₁ = i₁ := Fin.ext (by
    have := Fin.lt_def.mp h1'; have := Fin.le_iff_val_le_val.mp h1; omega)
  exact ⟨h0_symm, φ.symm_apply_eq.mpr h1_eq.symm⟩
/-- **Counterexample when omitting the $VE^{rl} \leftrightarrow VE^l$ basis permutation.** On
`figureOneHypergraph`, `dualMatrixTransform (adjMatrixRevLex figureOneHypergraph)` differs from
`(adjMatrixRevLex figureOneHypergraph.dual).submatrix ...` at entry `(0, 1)` (`Complex.I ≠ 1`). -/
theorem dualMatrixTransform_adjMatrixRevLex_ne_dual_revLex_figureOne :
    dualMatrixTransform (adjMatrixRevLex figureOneHypergraph) ≠
      (adjMatrixRevLex figureOneHypergraph.dual).submatrix
        (finCongr (MultiHypergraph.card_flags_dual figureOneHypergraph).symm)
        (finCongr (MultiHypergraph.card_flags_dual figureOneHypergraph).symm) := by
  classical
  intro hEq
  have hc : 2 ≤ #figureOneHypergraph.flags := by rw [card_flags_figureOneHypergraph]; decide
  let i₀ : Fin #figureOneHypergraph.flags := ⟨0, by omega⟩
  let i₁ : Fin #figureOneHypergraph.flags := ⟨1, by omega⟩
  have hij : i₀ < i₁ := Fin.lt_def.mpr Nat.zero_lt_one
  let p₀ : FlagRevLex figureOneHypergraph :=
    ⟨⟨(0, 0), MultiHypergraph.mem_flags_iff.mpr ⟨Finset.mem_univ 0, by decide⟩⟩⟩
  let p₁ : FlagRevLex figureOneHypergraph :=
    ⟨⟨(1, 0), MultiHypergraph.mem_flags_iff.mpr ⟨Finset.mem_univ 0, by decide⟩⟩⟩
  have hp01 : (flagRevLexOrderIsoFin figureOneHypergraph).symm i₀ = p₀ ∧
      (flagRevLexOrderIsoFin figureOneHypergraph).symm i₁ = p₁ := by
    refine orderIso_symm_zero_one (flagRevLexOrderIsoFin figureOneHypergraph) p₀ p₁
      (fun x ↦ ?_) (by rw [flagRevLex_lt_iff]; decide) (fun x hx ↦ ?_) i₀ i₁ rfl rfl
    · rw [flagRevLex_le_iff]; rcases x with ⟨⟨⟨vx, ex⟩, _⟩⟩
      dsimp only; fin_cases ex <;> fin_cases vx <;> decide
    · rw [flagRevLex_lt_iff] at hx; rw [flagRevLex_le_iff]
      rcases x with ⟨⟨⟨vx, ex⟩, _⟩⟩
      dsimp only at hx ⊢; revert hx; fin_cases ex <;> fin_cases vx <;> decide
  let q₀ : FlagRevLex figureOneHypergraph.dual :=
    ⟨⟨(0, 0), MultiHypergraph.mem_flags_iff.mpr ⟨Finset.mem_univ 0,
      MultiHypergraph.mem_incEdges_iff.mpr ⟨Finset.mem_univ 0, by decide⟩⟩⟩⟩
  let q₁ : FlagRevLex figureOneHypergraph.dual :=
    ⟨⟨(1, 0), MultiHypergraph.mem_flags_iff.mpr ⟨Finset.mem_univ 0,
      MultiHypergraph.mem_incEdges_iff.mpr ⟨Finset.mem_univ 1, by decide⟩⟩⟩⟩
  let j₀ := finCongr (MultiHypergraph.card_flags_dual figureOneHypergraph).symm i₀
  let j₁ := finCongr (MultiHypergraph.card_flags_dual figureOneHypergraph).symm i₁
  have hq01 : (flagRevLexOrderIsoFin figureOneHypergraph.dual).symm j₀ = q₀ ∧
      (flagRevLexOrderIsoFin figureOneHypergraph.dual).symm j₁ = q₁ := by
    refine orderIso_symm_zero_one (flagRevLexOrderIsoFin figureOneHypergraph.dual) q₀ q₁
      (fun x ↦ ?_) (by rw [flagRevLex_lt_iff]; decide) (fun x hx ↦ ?_) j₀ j₁ rfl rfl
    · rw [flagRevLex_le_iff]; rcases x with ⟨⟨⟨ex, vx⟩, _⟩⟩
      dsimp only; fin_cases vx <;> fin_cases ex <;> decide
    · rw [flagRevLex_lt_iff] at hx; rw [flagRevLex_le_iff]
      rcases x with ⟨⟨⟨ex, vx⟩, hxmem⟩⟩
      have hinc : vx ∈ figureOneHypergraph.inc ex :=
        (MultiHypergraph.mem_incEdges_iff.mp (MultiHypergraph.mem_flags_iff.mp hxmem).2).2
      dsimp only at hx ⊢; revert hx hinc; fin_cases vx <;> fin_cases ex <;> decide
  have hentry : adjMatrixRevLex figureOneHypergraph i₀ i₁ = 1 := by
    rw [adjMatrixRevLex_apply, hp01.1, hp01.2]
    exact adjMatrix_apply_same_edge (by decide) rfl
  have hlhs : dualMatrixTransform (adjMatrixRevLex figureOneHypergraph) i₀ i₁ = Complex.I := by
    rw [dualMatrixTransform_apply_of_decidableEq, hentry]
    simp [hij, complex_I_ne_one.symm, neg_complex_I_ne_one.symm]
  have hrhs : ((adjMatrixRevLex figureOneHypergraph.dual).submatrix
      (finCongr (MultiHypergraph.card_flags_dual figureOneHypergraph).symm)
      (finCongr (MultiHypergraph.card_flags_dual figureOneHypergraph).symm)) i₀ i₁ = 1 := by
    rw [Matrix.submatrix_apply, adjMatrixRevLex_apply, hq01.1, hq01.2]
    exact adjMatrix_apply_same_edge (by decide) rfl
  have hval := congrFun (congrFun hEq i₀) i₁
  rw [hlhs, hrhs] at hval
  exact complex_I_ne_one hval

end BasicProperties

end Papers.arxiv_2608_18747
