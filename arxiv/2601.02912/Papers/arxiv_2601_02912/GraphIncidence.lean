module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ying Cao, Houshan Fu, "Characteristic
   quasi-polynomials of truncated arrangements", arXiv:2601.02912,
   https://arxiv.org/abs/2601.02912v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Graph.CycleMatroid
public import PaperLib.Combinatorics.NowhereZeroFlow.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.TotallyUnimodular

/-!
# Multigraph Spanning Subgraphs, Rank, Nullity, Signed Incidence Matrices, and Total Unimodularity

This module formalizes the finite multigraph foundations, spanning subgraphs, graphic rank and
nullity functions, signed vertex--edge incidence matrices, and total unimodularity properties from
Section 4 of Ying Cao and Houshan Fu, *Characteristic quasi-polynomials of truncated arrangements*
(`arXiv:2601.02912v1`).

All constructions are developed on canonical multigraphs `G : Graph α β` allowing parallel edges
and loops, together with orientations `o : G.Orientation`, in `Papers.arxiv_2601_02912`.

## Main declarations

* `spanningSubgraph`, `deleteEdgeFinset`: the spanning subgraphs `G|S` and `G - S` associated to a
  finite edge subset `S : Finset E(G)`, with complement duality
  `spanningSubgraph G S = deleteEdgeFinset G (Finset.univ \ S)`.
* `rankSubgraph`, `nullitySubgraph`, `nullityDelete`: the graphic rank `r(G|S) = |V(G)| - c(G|S)`,
  nullity `m(G|S) = |S| - r(G|S)`, and deletion nullity `m(G - S)`, with exact `ℕ` subtraction
  bounds and `ℤ` Euler--Poincaré identities.
* `signedIncidenceMatrix`: the `V(G) × E(G)` signed incidence matrix `M_G` with `+1` at the head of
  a nonloop link, `-1` at the tail of a nonloop link, and `0` otherwise (including on all loops),
  together with coboundary `(M_G^T x)_e = x(head e) - x(tail e)` and boundary
  `(M_G f)_v = o.boundary f v` evaluations.
* `signedIncidenceMatrix_isTotallyUnimodular`,
  `signedIncidenceMatrix_transpose_isTotallyUnimodular`, `incidenceTransposeSubmatrix`,
  `incidenceTransposeSubmatrix_isTotallyUnimodular`, `flowTruncMatrix`,
  `flowTruncMatrix_isTotallyUnimodular`: total unimodularity of `M_G`, `M_G^T`, `[M_G^T]_S`, and
  `M_S = [M_G; I_S]`.

## Source correspondence

Section 4 of Ying Cao and Houshan Fu, *Characteristic quasi-polynomials of
truncated arrangements* (`arXiv:2601.02912v1`):

* Lines 1008--1015 (spanning subgraphs `G|S`, `G - S`, rank `r(G|S)`, nullity `m(G|S)`):
  `spanningSubgraph`, `deleteEdgeFinset`, `spanningSubgraph_eq_deleteEdgeFinset_sdiff`,
  `deleteEdgeFinset_eq_spanningSubgraph_sdiff`, `rankSubgraph`, `nullitySubgraph`,
  `componentCount_spanningSubgraph_le_card`, `rankSubgraph_le_card`,
  `rankSubgraph_add_nullitySubgraph`, `coe_nullitySubgraph_eq`, `nullityDelete`,
  `nullityDelete_le_card_edgeSet`, `nullityDelete_eq_nullitySubgraph_sdiff`.
* Lines 1028--1042 (incidence matrix `M_G` and boundary/coboundary actions):
  `signedIncidenceMatrix`, `signedIncidenceMatrix_apply_of_tail_eq_head`,
  `signedIncidenceMatrix_apply_of_isLoopAt`, `signedIncidenceMatrix_apply_of_head`,
  `signedIncidenceMatrix_apply_of_tail`, `signedIncidenceMatrix_apply_of_ne`,
  `signedIncidenceMatrix_transpose_mulVec_apply`, `signedIncidenceMatrix_mulVec_apply`.
* Lines 1057--1060 and 1113--1117 (total unimodularity of `M_G`, `[M_G^T]_S`, and
  `M_S = [M_G; I_S]`):
  `signedIncidenceMatrix_isTotallyUnimodular`,
  `signedIncidenceMatrix_transpose_isTotallyUnimodular`, `incidenceTransposeSubmatrix`,
  `incidenceTransposeSubmatrix_isTotallyUnimodular`, `flowTruncMatrix`,
  `flowTruncMatrix_isTotallyUnimodular`.

## Formalization Notes

None.
-/

public section

open Finset Set Matrix
open scoped Graph Matrix

universe u v

namespace Papers.arxiv_2601_02912

/-! ### 1. Spanning Subgraphs, Rank, and Nullity Functions -/

section SpanningSubgraphs

variable {α : Type u} {β : Type v}

/-- The spanning subgraph `G|S` of a multigraph `G` with vertex set `V(G)` and edge set given by
the finite subset `S : Finset E(G)`. -/
def spanningSubgraph (G : Graph α β) (S : Finset E(G)) : Graph α β :=
  G.restrict (Subtype.val '' (S : Set E(G)))

theorem spanningSubgraph_def (G : Graph α β) (S : Finset E(G)) :
    spanningSubgraph G S = G.restrict (Subtype.val '' (S : Set E(G))) := by rw [spanningSubgraph]

@[simp, grind =] theorem vertexSet_spanningSubgraph (G : Graph α β) (S : Finset E(G)) :
    V(spanningSubgraph G S) = V(G) := by rw [spanningSubgraph_def]; rfl

/-- `V(spanningSubgraph G S)` inherits finiteness from `V(G)`. -/
scoped instance instFiniteVertexSetSpanningSubgraph (G : Graph α β) [Finite V(G)]
    (S : Finset E(G)) : Finite V(spanningSubgraph G S) := by
  rw [vertexSet_spanningSubgraph]; infer_instance

/-- `V(spanningSubgraph G S)` inherits `Fintype` from `V(G)`. -/
scoped instance instFintypeVertexSetSpanningSubgraph (G : Graph α β) [Fintype V(G)]
    (S : Finset E(G)) : Fintype V(spanningSubgraph G S) :=
  Fintype.ofEquiv V(G) (Equiv.cast (by rw [vertexSet_spanningSubgraph]))

@[simp, grind =] theorem edgeSet_spanningSubgraph (G : Graph α β) (S : Finset E(G)) :
    E(spanningSubgraph G S) = Subtype.val '' (S : Set E(G)) := by
  rw [spanningSubgraph_def, Graph.edgeSet_restrict, inter_eq_right]
  rintro _ ⟨e, -, rfl⟩
  exact e.2

@[simp, grind =] theorem spanningSubgraph_isLink (G : Graph α β) (S : Finset E(G)) (e : β)
    (x y : α) :
    (spanningSubgraph G S).IsLink e x y ↔ (∃ e' ∈ S, e'.1 = e) ∧ G.IsLink e x y := by
  simp [spanningSubgraph_def]

theorem spanningSubgraph_isLink_coe (G : Graph α β) (S : Finset E(G)) (e : E(G))
    (x y : α) :
    (spanningSubgraph G S).IsLink e.1 x y ↔ e ∈ S ∧ G.IsLink e.1 x y := by
  simp [spanningSubgraph_def]

@[simp] theorem spanningSubgraph_le (G : Graph α β) (S : Finset E(G)) :
    spanningSubgraph G S ≤ G := by rw [spanningSubgraph_def]; exact Graph.restrict_le

/-- The edge set of `spanningSubgraph G S` has cardinality `S.card`. -/
theorem ncard_edgeSet_spanningSubgraph (G : Graph α β) (S : Finset E(G)) :
    E(spanningSubgraph G S).ncard = S.card := by
  rw [edgeSet_spanningSubgraph, Set.ncard_image_of_injective _ Subtype.val_injective,
    Set.ncard_coe_finset]

/-- The spanning subgraph `G - S` obtained from `G` by deleting the edges in `S : Finset E(G)`. -/
def deleteEdgeFinset (G : Graph α β) (S : Finset E(G)) : Graph α β :=
  G.deleteEdges (Subtype.val '' (S : Set E(G)))

theorem deleteEdgeFinset_def (G : Graph α β) (S : Finset E(G)) :
    deleteEdgeFinset G S = G.deleteEdges (Subtype.val '' (S : Set E(G))) := by
  rw [deleteEdgeFinset]

@[simp, grind =] theorem vertexSet_deleteEdgeFinset (G : Graph α β) (S : Finset E(G)) :
    V(deleteEdgeFinset G S) = V(G) := by rw [deleteEdgeFinset_def]; rfl

/-- `V(deleteEdgeFinset G S)` inherits finiteness from `V(G)`. -/
scoped instance instFiniteVertexSetDeleteEdgeFinset (G : Graph α β) [Finite V(G)]
    (S : Finset E(G)) : Finite V(deleteEdgeFinset G S) := by
  rw [vertexSet_deleteEdgeFinset]; infer_instance

/-- `V(deleteEdgeFinset G S)` inherits `Fintype` from `V(G)`. -/
scoped instance instFintypeVertexSetDeleteEdgeFinset (G : Graph α β) [Fintype V(G)]
    (S : Finset E(G)) : Fintype V(deleteEdgeFinset G S) :=
  Fintype.ofEquiv V(G) (Equiv.cast (by rw [vertexSet_deleteEdgeFinset]))

@[simp, grind =] theorem edgeSet_deleteEdgeFinset (G : Graph α β) (S : Finset E(G)) :
    E(deleteEdgeFinset G S) = E(G) \ (Subtype.val '' (S : Set E(G))) := by
  simp [deleteEdgeFinset_def]

@[simp, grind =] theorem deleteEdgeFinset_isLink (G : Graph α β) (S : Finset E(G)) (e : β)
    (x y : α) :
    (deleteEdgeFinset G S).IsLink e x y ↔ G.IsLink e x y ∧ ∀ e' ∈ S, e'.1 ≠ e := by
  simp only [deleteEdgeFinset_def, Graph.deleteEdges_isLink, Set.mem_image, Finset.mem_coe,
    not_exists, not_and]

theorem deleteEdgeFinset_isLink_coe (G : Graph α β) (S : Finset E(G)) (e : E(G))
    (x y : α) :
    (deleteEdgeFinset G S).IsLink e.1 x y ↔ G.IsLink e.1 x y ∧ e ∉ S := by
  simp [deleteEdgeFinset_def]

@[simp] theorem deleteEdgeFinset_le (G : Graph α β) (S : Finset E(G)) :
    deleteEdgeFinset G S ≤ G := by rw [deleteEdgeFinset_def]; exact Graph.deleteEdges_le

@[simp] theorem deleteEdgeFinset_empty (G : Graph α β) : deleteEdgeFinset G ∅ = G := by
  simp [deleteEdgeFinset_def]

/-- Complement duality `G|S = G - (E(G) \ S)` on a finite-edge multigraph. -/
theorem spanningSubgraph_eq_deleteEdgeFinset_sdiff (G : Graph α β) [Fintype E(G)]
    [DecidableEq E(G)] (S : Finset E(G)) :
    spanningSubgraph G S = deleteEdgeFinset G (Finset.univ \ S) := by
  refine (Graph.Compatible.of_le_le (spanningSubgraph_le G S)
    (deleteEdgeFinset_le G (Finset.univ \ S))).ext (by simp) ?_
  ext b
  simp only [edgeSet_spanningSubgraph, edgeSet_deleteEdgeFinset, Set.mem_image, Finset.mem_coe,
    Set.mem_sdiff, Finset.mem_sdiff, Finset.mem_univ, true_and, not_exists, not_and]
  constructor
  · rintro ⟨e, heS, rfl⟩
    exact ⟨e.2, fun e' he' hval ↦ he' (Subtype.ext hval ▸ heS)⟩
  · rintro ⟨hbE, hnot⟩
    refine ⟨⟨b, hbE⟩, ?_, rfl⟩
    by_contra hns
    exact hnot ⟨b, hbE⟩ hns rfl

/-- Complement duality `G - S = G|(E(G) \ S)` on a finite-edge multigraph. -/
theorem deleteEdgeFinset_eq_spanningSubgraph_sdiff (G : Graph α β) [Fintype E(G)]
    [DecidableEq E(G)] (S : Finset E(G)) :
    deleteEdgeFinset G S = spanningSubgraph G (Finset.univ \ S) := by
  rw [spanningSubgraph_eq_deleteEdgeFinset_sdiff G (Finset.univ \ S),
    Finset.sdiff_sdiff_eq_self (Finset.subset_univ S)]

end SpanningSubgraphs

section RankAndNullity

variable {α : Type u} {β : Type v}

/-- The graphic rank `r(G|S) = |V(G)| - c(G|S)` of the spanning subgraph `G|S`. -/
noncomputable def rankSubgraph (G : Graph α β) [Fintype V(G)] (S : Finset E(G)) : ℕ :=
  Fintype.card V(G) - (spanningSubgraph G S).componentCount

theorem rankSubgraph_def (G : Graph α β) [Fintype V(G)] (S : Finset E(G)) :
    rankSubgraph G S = Fintype.card V(G) - (spanningSubgraph G S).componentCount := by
  rw [rankSubgraph]

/-- The number of connected components of `G|S` never exceeds `|V(G)|`. -/
theorem componentCount_spanningSubgraph_le_card (G : Graph α β) [Fintype V(G)]
    (S : Finset E(G)) :
    (spanningSubgraph G S).componentCount ≤ Fintype.card V(G) := by
  have hle := (spanningSubgraph G S).componentCount_le_ncard_vertexSet
  rwa [vertexSet_spanningSubgraph, ← Nat.card_coe_set_eq, Nat.card_eq_fintype_card] at hle

/-- Exact additive form `r(G|S) + c(G|S) = |V(G)|`. -/
theorem rankSubgraph_add_componentCount (G : Graph α β) [Fintype V(G)] (S : Finset E(G)) :
    rankSubgraph G S + (spanningSubgraph G S).componentCount = Fintype.card V(G) :=
  Nat.sub_add_cancel (componentCount_spanningSubgraph_le_card G S)

/-- `rankSubgraph G S` agrees with the rank of the graphic cycle matroid of `spanningSubgraph G S`.
-/
theorem rankSubgraph_eq_cycleMatroid_rank (G : Graph α β) [Fintype V(G)] (S : Finset E(G)) :
    rankSubgraph G S = (spanningSubgraph G S).cycleMatroid.rank := by
  rw [(spanningSubgraph G S).cycleMatroid_rank_eq, vertexSet_spanningSubgraph,
    ← Nat.card_coe_set_eq, Nat.card_eq_fintype_card, rankSubgraph_def]

/-- The rank `r(G|S)` never exceeds `|S|`. -/
theorem rankSubgraph_le_card (G : Graph α β) [Fintype V(G)] (S : Finset E(G)) :
    rankSubgraph G S ≤ S.card := by
  rw [rankSubgraph_eq_cycleMatroid_rank G S]
  obtain ⟨B, hB⟩ := (spanningSubgraph G S).cycleMatroid.exists_isBase
  rw [← hB.ncard_eq_rank, ← ncard_edgeSet_spanningSubgraph G S]
  have hfin : E(spanningSubgraph G S).Finite := by
    rw [edgeSet_spanningSubgraph]
    exact (S.finite_toSet).image Subtype.val
  have hsub : B ⊆ E(spanningSubgraph G S) := by
    simpa only [Graph.cycleMatroid_ground] using hB.subset_ground
  exact Set.ncard_le_ncard hsub hfin

/-- The nullity (cyclomatic number) `m(G|S) = |S| - r(G|S)` of the spanning subgraph `G|S`. -/
noncomputable def nullitySubgraph (G : Graph α β) [Fintype V(G)] (S : Finset E(G)) : ℕ :=
  S.card - rankSubgraph G S

theorem nullitySubgraph_def (G : Graph α β) [Fintype V(G)] (S : Finset E(G)) :
    nullitySubgraph G S = S.card - rankSubgraph G S := by rw [nullitySubgraph]

/-- The nullity `m(G|S)` never exceeds `|S|`. -/
theorem nullitySubgraph_le_card (G : Graph α β) [Fintype V(G)] (S : Finset E(G)) :
    nullitySubgraph G S ≤ S.card := Nat.sub_le _ _

/-- Rank-nullity partition `r(G|S) + m(G|S) = |S|` for the spanning subgraph `G|S`. -/
theorem rankSubgraph_add_nullitySubgraph (G : Graph α β) [Fintype V(G)] (S : Finset E(G)) :
    rankSubgraph G S + nullitySubgraph G S = S.card :=
  Nat.add_sub_of_le (rankSubgraph_le_card G S)

/-- Integer Euler--Poincaré formula `m(G|S) = |S| - |V(G)| + c(G|S)`. -/
theorem coe_nullitySubgraph_eq (G : Graph α β) [Fintype V(G)] (S : Finset E(G)) :
    (nullitySubgraph G S : ℤ) =
      (S.card : ℤ) - (Fintype.card V(G) : ℤ) + ((spanningSubgraph G S).componentCount : ℤ) := by
  have h1 := rankSubgraph_add_nullitySubgraph G S
  have h2 := rankSubgraph_add_componentCount G S
  omega

/-- The nullity `m(G - S) = (|E(G)| - |S|) - (|V(G)| - c(G - S))` of the edge-deleted spanning
subgraph `G - S`, defined without requiring `[DecidableEq E(G)]`. -/
noncomputable def nullityDelete (G : Graph α β) [Fintype V(G)] [Fintype E(G)]
    (S : Finset E(G)) : ℕ :=
  (Fintype.card E(G) - S.card) - (Fintype.card V(G) - (deleteEdgeFinset G S).componentCount)

theorem nullityDelete_def (G : Graph α β) [Fintype V(G)] [Fintype E(G)] (S : Finset E(G)) :
    nullityDelete G S =
      (Fintype.card E(G) - S.card) -
        (Fintype.card V(G) - (deleteEdgeFinset G S).componentCount) := by rw [nullityDelete]

/-- The number of connected components of `G - S` never exceeds `|V(G)|`. -/
theorem componentCount_deleteEdgeFinset_le_card (G : Graph α β) [Fintype V(G)]
    (S : Finset E(G)) :
    (deleteEdgeFinset G S).componentCount ≤ Fintype.card V(G) := by
  have hle := (deleteEdgeFinset G S).componentCount_le_ncard_vertexSet
  rwa [vertexSet_deleteEdgeFinset, ← Nat.card_coe_set_eq, Nat.card_eq_fintype_card] at hle

/-- When `[DecidableEq E(G)]`, `m(G - S)` coincides with `m(G|(E(G) \ S))`. -/
theorem nullityDelete_eq_nullitySubgraph_sdiff (G : Graph α β) [Fintype V(G)] [Fintype E(G)]
    [DecidableEq E(G)] (S : Finset E(G)) :
    nullityDelete G S = nullitySubgraph G (Finset.univ \ S) := by
  rw [nullityDelete_def, nullitySubgraph_def, rankSubgraph_def,
    ← deleteEdgeFinset_eq_spanningSubgraph_sdiff G S,
    Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ]

/-- The rank `|V(G)| - c(G - S)` of `G - S` never exceeds `|E(G)| - |S|`. -/
theorem card_sub_componentCount_deleteEdgeFinset_le (G : Graph α β) [Fintype V(G)] [Fintype E(G)]
    (S : Finset E(G)) :
    Fintype.card V(G) - (deleteEdgeFinset G S).componentCount ≤
      Fintype.card E(G) - S.card := by
  classical
  rw [deleteEdgeFinset_eq_spanningSubgraph_sdiff G S, ← rankSubgraph_def G (Finset.univ \ S),
    ← Finset.card_univ, ← Finset.card_sdiff_of_subset (Finset.subset_univ S)]
  exact rankSubgraph_le_card G (Finset.univ \ S)

/-- The deletion nullity `m(G - S)` never exceeds `|E(G)| - |S|`. -/
theorem nullityDelete_le_card_sub (G : Graph α β) [Fintype V(G)] [Fintype E(G)]
    (S : Finset E(G)) :
    nullityDelete G S ≤ Fintype.card E(G) - S.card :=
  Nat.sub_le _ _

/-- The deletion nullity `m(G - S)` never exceeds `|E(G)|`. -/
theorem nullityDelete_le_card_edgeSet (G : Graph α β) [Fintype V(G)] [Fintype E(G)]
    (S : Finset E(G)) :
    nullityDelete G S ≤ Fintype.card E(G) :=
  (nullityDelete_le_card_sub G S).trans (Nat.sub_le _ _)

/-- Integer Euler--Poincaré formula `m(G - S) = |E(G)| - |S| - |V(G)| + c(G - S)`. -/
theorem coe_nullityDelete_eq (G : Graph α β) [Fintype V(G)] [Fintype E(G)] (S : Finset E(G)) :
    (nullityDelete G S : ℤ) =
      (Fintype.card E(G) : ℤ) - (S.card : ℤ) - (Fintype.card V(G) : ℤ) +
        ((deleteEdgeFinset G S).componentCount : ℤ) := by
  have hS : S.card ≤ Fintype.card E(G) := Finset.card_le_univ S
  have hc := componentCount_deleteEdgeFinset_le_card G S
  have hr := card_sub_componentCount_deleteEdgeFinset_le G S
  have hd := nullityDelete_def G S
  omega

end RankAndNullity

/-! ### 2. Signed Vertex--Edge Incidence Matrix -/

section SignedIncidenceMatrix

variable {α : Type u} {β : Type v} {G : Graph α β}

/-- The signed vertex--edge incidence matrix `M_G : Matrix V(G) E(G) ℤ` associated to an
orientation `o : G.Orientation`: entry `(v, e)` is `+1` when `e` is a nonloop link with head `v`,
`-1` when `e` is a nonloop link with tail `v`, and `0` otherwise (in particular, `0` on loops). -/
noncomputable def signedIncidenceMatrix (o : G.Orientation) : Matrix V(G) E(G) ℤ := by
  classical
  exact Matrix.of fun v e ↦
    (if v = o.head e then (1 : ℤ) else 0) - (if v = o.tail e then 1 else 0)

theorem signedIncidenceMatrix_def [DecidableEq V(G)] (o : G.Orientation) :
    signedIncidenceMatrix o =
      Matrix.of fun v e ↦
        (if v = o.head e then (1 : ℤ) else 0) - (if v = o.tail e then 1 else 0) := by
  classical
  simp only [signedIncidenceMatrix]
  ext v e; simp only [Matrix.of_apply]; congr 1 <;> split_ifs <;> rfl

@[simp, grind =] theorem signedIncidenceMatrix_apply [DecidableEq V(G)] (o : G.Orientation)
    (v : V(G)) (e : E(G)) :
    signedIncidenceMatrix o v e =
      (if v = o.head e then (1 : ℤ) else 0) - (if v = o.tail e then 1 else 0) := by
  rw [signedIncidenceMatrix_def, Matrix.of_apply]

/-- If `o.tail e = o.head e` (`e` is a loop), then every entry in column `e` of `M_G` is `0`. -/
theorem signedIncidenceMatrix_apply_of_tail_eq_head (o : G.Orientation) {e : E(G)}
    (h : o.tail e = o.head e) (v : V(G)) : signedIncidenceMatrix o v e = 0 := by
  classical rw [signedIncidenceMatrix_apply, h, sub_self]

/-- If `e` is a loop of `G` at `u`, then every entry in column `e` of `M_G` is `0`. -/
theorem signedIncidenceMatrix_apply_of_isLoopAt (o : G.Orientation) {e : E(G)} {u : α}
    (hl : G.IsLoopAt e.1 u) (v : V(G)) : signedIncidenceMatrix o v e = 0 := by
  have hu : (o.tail e).1 = u := (o.tail_inc e).eq_or_eq_of_isLink hl |>.elim id id
  exact signedIncidenceMatrix_apply_of_tail_eq_head o
    ((o.tail_eq_head_iff_isLoopAt e).mpr (hu.symm ▸ hl)) v

/-- If `e` is a nonloop link (`o.tail e ≠ o.head e`) and `v = o.head e`, then `(M_G)_{v, e} = 1`. -/
theorem signedIncidenceMatrix_apply_of_head (o : G.Orientation) {v : V(G)} {e : E(G)}
    (hne : o.tail e ≠ o.head e) (hv : v = o.head e) : signedIncidenceMatrix o v e = 1 := by
  classical subst hv; simp [hne.symm]

/-- If `e` is a nonloop link (`o.tail e ≠ o.head e`) and `v = o.tail e`, then
`(M_G)_{v, e} = -1`. -/
theorem signedIncidenceMatrix_apply_of_tail (o : G.Orientation) {v : V(G)} {e : E(G)}
    (hne : o.tail e ≠ o.head e) (hv : v = o.tail e) : signedIncidenceMatrix o v e = -1 := by
  classical subst hv; simp [hne]

/-- If `v` is neither the head nor the tail of `e`, then `(M_G)_{v, e} = 0`. -/
theorem signedIncidenceMatrix_apply_of_ne (o : G.Orientation) {v : V(G)} {e : E(G)}
    (hh : v ≠ o.head e) (ht : v ≠ o.tail e) : signedIncidenceMatrix o v e = 0 := by
  classical simp [hh, ht]

/-- Reversing the orientation negates `signedIncidenceMatrix`. -/
@[simp] theorem signedIncidenceMatrix_reverse (o : G.Orientation) :
    signedIncidenceMatrix o.reverse = -signedIncidenceMatrix o := by
  classical ext v e; simp [neg_sub]

/-- Coboundary action of `M_G^T`: for any ring `R` and vertex assignment `x : V(G) → R`,
`((M_G.map Int.cast)ᵀ *ᵥ x) e = x (o.head e) - x (o.tail e)`. -/
@[simp] theorem signedIncidenceMatrix_transpose_mulVec_apply [Fintype V(G)] {R : Type*} [Ring R]
    (o : G.Orientation) (x : V(G) → R) (e : E(G)) :
    (((signedIncidenceMatrix o).map (Int.cast : ℤ → R))ᵀ *ᵥ x) e =
      x (o.head e) - x (o.tail e) := by
  classical
  simp only [mulVec, dotProduct, transpose_apply, Matrix.map_apply, signedIncidenceMatrix_apply,
    Int.cast_sub, Int.cast_ite, Int.cast_one, Int.cast_zero, sub_mul, one_mul, zero_mul, ite_mul,
    Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-- Integer coboundary action `(M_Gᵀ *ᵥ x) e = x (o.head e) - x (o.tail e)`. -/
@[simp] theorem signedIncidenceMatrix_int_transpose_mulVec_apply [Fintype V(G)]
    (o : G.Orientation) (x : V(G) → ℤ) (e : E(G)) :
    ((signedIncidenceMatrix o)ᵀ *ᵥ x) e = x (o.head e) - x (o.tail e) := by
  have h := signedIncidenceMatrix_transpose_mulVec_apply (R := ℤ) o x e
  rwa [show (Int.cast : ℤ → ℤ) = id from funext fun _ ↦ rfl, Matrix.map_id] at h

/-- Additive-group boundary evaluation of `M_G`: for any abelian group `A` and `f : E(G) → A`,
summing `signedIncidenceMatrix o v e • f e` over `e : E(G)` yields `o.boundary f v`. -/
theorem sum_signedIncidenceMatrix_zsmul_eq_boundary [Fintype E(G)] {A : Type*} [AddCommGroup A]
    (o : G.Orientation) (f : E(G) → A) (v : V(G)) :
    ∑ e : E(G), signedIncidenceMatrix o v e • f e = o.boundary f v := by
  classical
  rw [o.boundary_eq_sum, Finset.sum_filter, Finset.sum_filter, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [signedIncidenceMatrix_apply, sub_zsmul]
  by_cases hh : o.head e = v <;> by_cases ht : o.tail e = v
  · simp [hh, ht]
  · simp [hh, ht, Ne.symm ht]
  · simp [hh, ht, Ne.symm hh]
  · simp [hh, ht, Ne.symm hh, Ne.symm ht]

/-- Boundary matrix-vector action of `M_G`: for any ring `R` and edge assignment `f : E(G) → R`,
`((M_G.map Int.cast) *ᵥ f) v = o.boundary f v`. -/
@[simp] theorem signedIncidenceMatrix_mulVec_apply [Fintype E(G)] {R : Type*} [Ring R]
    (o : G.Orientation) (f : E(G) → R) (v : V(G)) :
    ((signedIncidenceMatrix o).map (Int.cast : ℤ → R) *ᵥ f) v = o.boundary f v := by
  rw [← sum_signedIncidenceMatrix_zsmul_eq_boundary o f v]
  simp [mulVec, dotProduct, zsmul_eq_mul]

/-- Integer boundary matrix-vector action `(M_G *ᵥ f) v = o.boundary f v`. -/
@[simp] theorem signedIncidenceMatrix_int_mulVec_apply [Fintype E(G)] (o : G.Orientation)
    (f : E(G) → ℤ) (v : V(G)) :
    (signedIncidenceMatrix o *ᵥ f) v = o.boundary f v := by
  have h := signedIncidenceMatrix_mulVec_apply (R := ℤ) o f v
  rwa [show (Int.cast : ℤ → ℤ) = id from funext fun _ ↦ rfl, Matrix.map_id] at h

end SignedIncidenceMatrix

/-! ### 3. Total Unimodularity of Incidence Matrices and Submatrices -/

section TotalUnimodularity

variable {α : Type u} {β : Type v} {G : Graph α β}

private lemma neg_one_pow_mem_signType_range (n : ℕ) :
    ((-1 : ℤ) ^ n) ∈ Set.range (SignType.cast : SignType → ℤ) :=
  (Nat.even_or_odd n).elim (fun h ↦ ⟨1, by simp [h.neg_one_pow]⟩)
    (fun h ↦ ⟨-1, by simp [h.neg_one_pow]⟩)

private lemma det_eq_zero_of_col_sum_eq_zero {k : ℕ} (hk : 0 < k) (B : Matrix (Fin k) (Fin k) ℤ)
    (hsum : ∀ j : Fin k, ∑ i : Fin k, B i j = 0) : B.det = 0 := by
  apply Int.cast_injective (α := ℚ)
  change (Int.castRingHom ℚ) B.det = 0
  rw [RingHom.map_det]
  refine Matrix.det_eq_zero_of_not_linearIndependent_rows fun hli ↦ ?_
  have h0 : ∑ i : Fin k, (1 : ℚ) • (B.map (Int.cast : ℤ → ℚ)).row i = 0 := by
    ext j
    simp only [Finset.sum_apply, one_smul, Pi.zero_apply, Matrix.row_apply, Matrix.map_apply]
    simpa using congr_arg (Int.cast : ℤ → ℚ) (hsum j)
  exact one_ne_zero
    (linearIndependent_iff'.mp hli Finset.univ (fun _ ↦ 1) h0 ⟨0, hk⟩ (Finset.mem_univ _))

private lemma isTotallyUnimodular_of_col_zero_or_diff {m n : Type*} [DecidableEq m]
    (A : Matrix m n ℤ)
    (hcol : ∀ j : n, (∀ i, A i j = 0) ∨
      ∃ u v : m, u ≠ v ∧ ∀ i, A i j = (if i = u then 1 else 0) - (if i = v then 1 else 0)) :
    A.IsTotallyUnimodular := by
  intro k
  induction k with
  | zero => intro _ _ _ _; exact ⟨1, by simp⟩
  | succ k ih =>
    intro f g hf hg
    let B : Matrix (Fin (k + 1)) (Fin (k + 1)) ℤ := A.submatrix f g
    by_cases hzero : ∃ j : Fin (k + 1), ∀ i : Fin (k + 1), B i j = 0
    · obtain ⟨j, hj⟩ := hzero
      exact ⟨0, by simpa using (Matrix.det_eq_zero_of_column_eq_zero j hj).symm⟩
    · by_cases hone : ∃ j i : Fin (k + 1),
          (B i j = 1 ∨ B i j = -1) ∧ ∀ i' : Fin (k + 1), i' ≠ i → B i' j = 0
      · obtain ⟨j, i, hBij, hrest⟩ := hone
        rw [Matrix.det_succ_column B j, Finset.sum_eq_single i
          (fun i' _ hi' ↦ by simp [hrest i' hi']) (fun hi ↦ (hi (Finset.mem_univ i)).elim)]
        have hih := ih (f ∘ i.succAbove) (g ∘ j.succAbove)
          (hf.comp i.succAbove_right_injective) (hg.comp j.succAbove_right_injective)
        have hsign : B i j ∈ Set.range (SignType.cast : SignType → ℤ) :=
          hBij.elim (fun h ↦ ⟨1, by simp [h]⟩) (fun h ↦ ⟨-1, by simp [h]⟩)
        change _ ∈ MonoidHom.mrange SignType.castHom.toMonoidHom
        exact mul_mem (mul_mem (neg_one_pow_mem_signType_range ((i : ℕ) + (j : ℕ))) hsign) hih
      · refine ⟨0, ?_⟩
        rw [SignType.coe_zero, eq_comm]
        refine det_eq_zero_of_col_sum_eq_zero (Nat.succ_pos k) B fun j ↦ ?_
        rcases hcol (g j) with hall0 | ⟨u, v, huv, hgj⟩
        · exact (hzero ⟨j, fun i ↦ hall0 (f i)⟩).elim
        · have hfind : ∀ (w w' : m) (s : ℤ), (s = 1 ∨ s = -1) → w ≠ w' →
              (∀ i, B i j = s * ((if f i = w then 1 else 0) - (if f i = w' then 1 else 0))) →
              ∃ i, f i = w := fun w w' s hs hww hB ↦ by
            by_contra hnw
            push Not at hnw
            by_cases hw' : ∃ i, f i = w'
            · obtain ⟨iw, hiw⟩ := hw'
              exact hone ⟨j, iw, hs.elim (fun h ↦ Or.inr (by simp [hB, hiw, hww.symm, h]))
                (fun h ↦ Or.inl (by simp [hB, hiw, hww.symm, h])), fun i' hi' ↦ by
                  simp [hB, hnw i', show f i' ≠ w' from fun h ↦ hi' (hf (h.trans hiw.symm))]⟩
            · push Not at hw'
              exact hzero ⟨j, fun i ↦ by simp [hB, hnw i, hw' i]⟩
          obtain ⟨iu, hiu⟩ := hfind u v 1 (Or.inl rfl) huv (fun i ↦ by simp [B, hgj])
          obtain ⟨iv, hiv⟩ := hfind v u (-1) (Or.inr rfl) huv.symm
            (fun i ↦ by change A (f i) (g j) = _; rw [hgj]; ring)
          have hterm : ∀ i, B i j =
              (if i = iu then (1 : ℤ) else 0) - (if i = iv then 1 else 0) := fun i ↦ by
            have h1 : f i = u ↔ i = iu := ⟨fun h ↦ hf (h.trans hiu.symm), (· ▸ hiu)⟩
            have h2 : f i = v ↔ i = iv := ⟨fun h ↦ hf (h.trans hiv.symm), (· ▸ hiv)⟩
            change A (f i) (g j) = _
            rw [hgj, if_congr h1 rfl rfl, if_congr h2 rfl rfl]
          simp [hterm]

/-- The signed incidence matrix `M_G` of any multigraph orientation is totally unimodular. -/
theorem signedIncidenceMatrix_isTotallyUnimodular (o : G.Orientation) :
    (signedIncidenceMatrix o).IsTotallyUnimodular := by
  classical
  refine isTotallyUnimodular_of_col_zero_or_diff (signedIncidenceMatrix o) fun e ↦ ?_
  by_cases hloop : o.tail e = o.head e
  · exact Or.inl (signedIncidenceMatrix_apply_of_tail_eq_head o hloop)
  · exact Or.inr ⟨o.head e, o.tail e, Ne.symm hloop, fun v ↦ signedIncidenceMatrix_apply o v e⟩

/-- The transpose `M_Gᵀ` of the signed incidence matrix is totally unimodular. -/
theorem signedIncidenceMatrix_transpose_isTotallyUnimodular (o : G.Orientation) :
    (signedIncidenceMatrix o)ᵀ.IsTotallyUnimodular :=
  (signedIncidenceMatrix_isTotallyUnimodular o).transpose

/-- The row submatrix `[M_Gᵀ]_S : Matrix S V(G) ℤ` of `M_Gᵀ` indexed by an edge subset
`S : Finset E(G)`. -/
noncomputable def incidenceTransposeSubmatrix (o : G.Orientation) (S : Finset E(G)) :
    Matrix S V(G) ℤ := (signedIncidenceMatrix o)ᵀ.submatrix (fun e : S ↦ e.1) id

theorem incidenceTransposeSubmatrix_def (o : G.Orientation) (S : Finset E(G)) :
    incidenceTransposeSubmatrix o S =
      (signedIncidenceMatrix o)ᵀ.submatrix (fun e : S ↦ e.1) id := by
  rw [incidenceTransposeSubmatrix]

@[simp, grind =] theorem incidenceTransposeSubmatrix_apply (o : G.Orientation) (S : Finset E(G))
    (e : S) (v : V(G)) :
    incidenceTransposeSubmatrix o S e v = signedIncidenceMatrix o v e.1 := by
  rw [incidenceTransposeSubmatrix_def]; rfl

/-- For every edge subset `S : Finset E(G)`, the submatrix `[M_Gᵀ]_S` is totally unimodular. -/
theorem incidenceTransposeSubmatrix_isTotallyUnimodular (o : G.Orientation) (S : Finset E(G)) :
    (incidenceTransposeSubmatrix o S).IsTotallyUnimodular :=
  (signedIncidenceMatrix_transpose_isTotallyUnimodular o).submatrix _ _

/-- Coboundary action of `[M_Gᵀ]_S` on a vertex assignment `x : V(G) → R`. -/
@[simp] theorem incidenceTransposeSubmatrix_mulVec_apply [Fintype V(G)] {R : Type*} [Ring R]
    (o : G.Orientation) (S : Finset E(G)) (x : V(G) → R) (e : S) :
    (((incidenceTransposeSubmatrix o S).map (Int.cast : ℤ → R)) *ᵥ x) e =
      x (o.head e.1) - x (o.tail e.1) := by
  rw [← signedIncidenceMatrix_transpose_mulVec_apply o x e.1]
  simp [incidenceTransposeSubmatrix_def, mulVec, dotProduct]

/-- The stacked flow-truncation matrix `M_S = [M_G; I_S] : Matrix (V(G) ⊕ S) E(G) ℤ` associated
to an edge subset `S : Finset E(G)`, defined without requiring `[DecidableEq E(G)]`. -/
noncomputable def flowTruncMatrix (o : G.Orientation) (S : Finset E(G)) :
    Matrix (V(G) ⊕ S) E(G) ℤ := by
  classical
  exact Matrix.fromRows (signedIncidenceMatrix o)
    (Matrix.of fun (e : S) (e' : E(G)) ↦ if e.1 = e' then 1 else 0)

theorem flowTruncMatrix_def [DecidableEq E(G)] (o : G.Orientation) (S : Finset E(G)) :
    flowTruncMatrix o S =
      Matrix.fromRows (signedIncidenceMatrix o)
        (Matrix.of fun (e : S) (e' : E(G)) ↦ if e.1 = e' then 1 else 0) := by
  classical
  simp only [flowTruncMatrix]; ext i e'
  cases i <;> simp [fromRows_apply_inl, fromRows_apply_inr]

@[simp, grind =] theorem flowTruncMatrix_inl (o : G.Orientation) (S : Finset E(G)) (v : V(G))
    (e' : E(G)) :
    flowTruncMatrix o S (Sum.inl v) e' = signedIncidenceMatrix o v e' := by
  classical simp [flowTruncMatrix]

@[simp, grind =] theorem flowTruncMatrix_inr [DecidableEq E(G)] (o : G.Orientation)
    (S : Finset E(G)) (e : S) (e' : E(G)) :
    flowTruncMatrix o S (Sum.inr e) e' = if e.1 = e' then 1 else 0 := by
  rw [flowTruncMatrix_def, fromRows_apply_inr, Matrix.of_apply]

/-- For every edge subset `S : Finset E(G)`, the stacked matrix `M_S = [M_G; I_S]` is totally
unimodular. -/
theorem flowTruncMatrix_isTotallyUnimodular (o : G.Orientation) (S : Finset E(G)) :
    (flowTruncMatrix o S).IsTotallyUnimodular := by
  classical
  rw [flowTruncMatrix_def]
  exact (signedIncidenceMatrix_isTotallyUnimodular o).fromRows_unitlike fun _ e ↦
    ⟨e.1, 1, funext fun _ ↦ by simp [Pi.single_apply, eq_comm]⟩

end TotalUnimodularity

end Papers.arxiv_2601_02912
