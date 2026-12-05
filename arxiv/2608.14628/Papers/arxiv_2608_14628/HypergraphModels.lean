module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Khallil Berrekkal, Joanna A.
   Ellis-Monaghan, Merijn Moody, Clélia de Mulatier, "A formal framework for higher-order spin
   models via hypergraphs, polymatroids, and the Tutte polynomial", arXiv:2608.14628,
   https://arxiv.org/abs/2608.14628v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Hypergraph.MultiHypergraph
public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.Basic.Complex.BigOperators

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.List.Perm.Basic
import Mathlib.Data.Multiset.Fintype

/-!
# Hypergraphs, Hypergraphical Models, Partition Functions, and Model Isomorphisms

This module formalizes Sections 2.1 and 2.2 of Berrekkal, Ellis-Monaghan, Moody, and de Mulatier,
*A formal framework for higher-order spin models via hypergraphs, polymatroids, and the Tutte
polynomial* (`arXiv:2608.14628v1`).

## Main declarations

- `MultisetHypergraph`, `MultisetHypergraph.IsLoop`, `MultisetHypergraph.IsBlister`,
  `MultisetHypergraph.IsLoopless`, `MultisetHypergraph.IsSimple`: edge-indexed finite hypergraphs
  allowing multiset hyperedges (loops) and duplicate hyperedges, together with lossless bridges
  `MultisetHypergraph.ofMultiHypergraph` and `MultisetHypergraph.toMultiHypergraph` to canonical
  `MultiHypergraph V E`, plus `simpleGraphToMultiHypergraph` for finite `SimpleGraph V`.
- `MultisetHypergraph.edgeVerts`, `MultisetHypergraph.edgesVerts`,
  `MultisetHypergraph.inducedSub`, `MultisetHypergraph.spanningSub`, `MultisetHypergraph.eraseEdge`,
  `HypergraphIso`, `MultiHypergraphIso`: subhypergraphs, edge deletion, and isomorphisms.
- `HypergraphicalModel`, `isSymmetric_iff_multiset_eq`: hypergraphical models with locality and
  duplicate-edge conditions, and the multiset characterization of symmetric functions.
- `HypergraphicalModel.partitionFunction`, `HypergraphicalModel.maxEntDist`, `ModelIso`:
  partition functions, maximum-entropy Boltzmann distributions, and model isomorphisms.
- `ModelIso.partitionFunction_eq`, `HypergraphicalModel.maxEntDist_duplicate_edge`,
  `HypergraphicalModel.maxEntDist_empty_edge`: partition-function transformation under isomorphism
  and redundancy of duplicate and empty hyperedges.

## Source correspondence

In `mainaxv.tex` (`arXiv:2608.14628v1`):
- `\label{simplehypergraph}`, Definitions 2.3–2.5: `MultisetHypergraph`,
  `MultisetHypergraph.IsLoop`, `MultisetHypergraph.IsBlister`, `MultisetHypergraph.IsLoopless`,
  `MultisetHypergraph.IsSimple`, `MultisetHypergraph.ofMultiHypergraph`,
  `MultisetHypergraph.toMultiHypergraph`.
- `\label{def:graphmod}`:
  `HypergraphicalModel`.
- `\label{rem:symmetry}`: `isSymmetric_iff_multiset_eq`.
- `\label{def:maxent}`: `HypergraphicalModel.partitionFunction`, `HypergraphicalModel.maxEntDist`.
- Definition (Hypergraphical Model Isomorphism): `HypergraphIso`, `ModelIso`.
- `\label{prop:equivmodpart}`: `ModelIso.partitionFunction_eq`.
- `\label{prop:edge_redundancy}`: `HypergraphicalModel.maxEntDist_duplicate_edge`,
  `HypergraphicalModel.maxEntDist_empty_edge`.

## Formalization Notes

None in this module.
-/

public section

open scoped Finset

namespace Papers.arxiv_2608_14628

/-! ### 1. Hypergraphs with Multiset Edges and Bridge to `MultiHypergraph` -/

/-- An edge-indexed finite hypergraph allowing multiset hyperedges (loops) and duplicate
hyperedges: a finite vertex set `verts : Finset V`, a finite edge-index set `edges : Finset E`,
and a multiset incidence map `inc : E → Multiset V` supported on `edges` and valued inside
`verts`. -/
@[ext]
structure MultisetHypergraph (V E : Type*) where
  /-- The finite vertex set `V(H)`. -/
  verts : Finset V
  /-- The finite edge-index set `E(H)`. -/
  edges : Finset E
  /-- The vertex-multiset incidence map assigning to each edge index its multiset of vertices. -/
  inc : E → Multiset V
  /-- Every vertex occurring in an active hyperedge lies in `verts`. -/
  inc_subset_verts : ∀ ⦃e⦄, e ∈ edges → ∀ ⦃v⦄, v ∈ inc e → v ∈ verts
  /-- Inactive edge indices carry the empty multiset. -/
  inc_eq_zero_of_notMem : ∀ ⦃e⦄, e ∉ edges → inc e = 0

namespace MultisetHypergraph

section Basic

variable {V E V' E' : Type*}

/-- An active edge `e ∈ H.edges` is a *loop* if some vertex appears with multiplicity at least two
in `H.inc e`. -/
def IsLoop (H : MultisetHypergraph V E) (e : E) : Prop :=
  e ∈ H.edges ∧ ¬ (H.inc e).Nodup

/-- Characterization of `MultisetHypergraph.IsLoop`. -/
@[simp] lemma isLoop_iff (H : MultisetHypergraph V E) (e : E) :
    H.IsLoop e ↔ e ∈ H.edges ∧ ¬ (H.inc e).Nodup := by rfl

/-- An active edge `e ∈ H.edges` is a *blister* if it consists of precisely one vertex. -/
def IsBlister (H : MultisetHypergraph V E) (e : E) : Prop :=
  e ∈ H.edges ∧ (H.inc e).card = 1

/-- Characterization of `MultisetHypergraph.IsBlister`. -/
@[simp] lemma isBlister_iff (H : MultisetHypergraph V E) (e : E) :
    H.IsBlister e ↔ e ∈ H.edges ∧ (H.inc e).card = 1 := by rfl

/-- A hypergraph is *loopless* if it contains no loops (every active edge is duplicate-free). -/
def IsLoopless (H : MultisetHypergraph V E) : Prop :=
  ∀ e ∈ H.edges, (H.inc e).Nodup

/-- Characterization of `MultisetHypergraph.IsLoopless`. -/
@[simp] lemma isLoopless_iff (H : MultisetHypergraph V E) :
    H.IsLoopless ↔ ∀ e ∈ H.edges, (H.inc e).Nodup := by rfl

/-- Equivalence between `IsLoopless` and having no loop edge. -/
lemma isLoopless_iff_not_exists_isLoop (H : MultisetHypergraph V E) :
    H.IsLoopless ↔ ¬ ∃ e, H.IsLoop e := by
  simp [isLoopless_iff, isLoop_iff]

/-- A hypergraph is *simple* if it is loopless and has no duplicate hyperedges. -/
def IsSimple (H : MultisetHypergraph V E) : Prop :=
  H.IsLoopless ∧ Set.InjOn H.inc (H.edges : Set E)

/-- Characterization of `MultisetHypergraph.IsSimple`. -/
@[simp] lemma isSimple_iff (H : MultisetHypergraph V E) :
    H.IsSimple ↔ H.IsLoopless ∧ Set.InjOn H.inc (H.edges : Set E) := by rfl

/-- `H₁` is a *subhypergraph* of `H₂` if `H₁.verts ⊆ H₂.verts`, `H₁.edges ⊆ H₂.edges`, and active
edges agree on their vertex multisets. -/
def IsSubhypergraph (H₁ H₂ : MultisetHypergraph V E) : Prop :=
  H₁.verts ⊆ H₂.verts ∧ H₁.edges ⊆ H₂.edges ∧ ∀ e ∈ H₁.edges, H₁.inc e = H₂.inc e

/-- Characterization of `MultisetHypergraph.IsSubhypergraph`. -/
@[simp] lemma isSubhypergraph_iff (H₁ H₂ : MultisetHypergraph V E) :
    H₁.IsSubhypergraph H₂ ↔
      H₁.verts ⊆ H₂.verts ∧ H₁.edges ⊆ H₂.edges ∧ ∀ e ∈ H₁.edges, H₁.inc e = H₂.inc e := by rfl

/-- The set `ē` of distinct vertices incident to a hyperedge `e` in `H`. -/
def edgeVerts [DecidableEq V] (H : MultisetHypergraph V E) (e : E) : Finset V :=
  (H.inc e).toFinset

/-- Definitional unfolding of `edgeVerts`. -/
lemma edgeVerts_def [DecidableEq V] (H : MultisetHypergraph V E) (e : E) :
    H.edgeVerts e = (H.inc e).toFinset := by rfl

/-- Membership in `H.edgeVerts e`. -/
@[simp] lemma mem_edgeVerts [DecidableEq V] (H : MultisetHypergraph V E) (e : E) (v : V) :
    v ∈ H.edgeVerts e ↔ v ∈ H.inc e := by
  rw [edgeVerts_def, Multiset.mem_toFinset]

/-- The set `Ā` of distinct vertices incident to some edge in `A ⊆ H.edges`. -/
def edgesVerts [DecidableEq V] (H : MultisetHypergraph V E) (A : Finset E) : Finset V :=
  A.biUnion H.edgeVerts

/-- Definitional unfolding of `edgesVerts`. -/
lemma edgesVerts_def [DecidableEq V] (H : MultisetHypergraph V E) (A : Finset E) :
    H.edgesVerts A = A.biUnion H.edgeVerts := by rfl

/-- Membership in `H.edgesVerts A`. -/
@[simp] lemma mem_edgesVerts [DecidableEq V] (H : MultisetHypergraph V E) (A : Finset E) (v : V) :
    v ∈ H.edgesVerts A ↔ ∃ e ∈ A, v ∈ H.inc e := by
  simp [edgesVerts_def]

/-- The subhypergraph `H[A]` induced by `A ⊆ H.edges`, with vertex set `Ā` and edge set
`A ∩ H.edges`. -/
@[expose] def inducedSub [DecidableEq V] [DecidableEq E] (H : MultisetHypergraph V E)
    (A : Finset E) : MultisetHypergraph V E where
  verts := H.edgesVerts (A ∩ H.edges)
  edges := A ∩ H.edges
  inc e := if e ∈ A ∩ H.edges then H.inc e else 0
  inc_subset_verts e he v hv := by
    rw [ite_eq_left_iff.mpr fun h ↦ (h he).elim] at hv
    exact (mem_edgesVerts H (A ∩ H.edges) v).mpr ⟨e, he, hv⟩
  inc_eq_zero_of_notMem e he := ite_eq_right_iff.mpr fun h ↦ (he h).elim

/-- The spanning subhypergraph `H_A` induced by `A`, retaining all vertices `H.verts` and edges
`A ∩ H.edges`. -/
@[expose] def spanningSub [DecidableEq E] (H : MultisetHypergraph V E) (A : Finset E) :
    MultisetHypergraph V E where
  verts := H.verts
  edges := A ∩ H.edges
  inc e := if e ∈ A ∩ H.edges then H.inc e else 0
  inc_subset_verts e he v hv := by
    rw [ite_eq_left_iff.mpr fun h ↦ (h he).elim] at hv
    exact H.inc_subset_verts (Finset.mem_inter.mp he).2 hv
  inc_eq_zero_of_notMem e he := ite_eq_right_iff.mpr fun h ↦ (he h).elim

/-- Vertex set of `H.spanningSub A`. -/
@[simp] lemma spanningSub_verts [DecidableEq E] (H : MultisetHypergraph V E) (A : Finset E) :
    (H.spanningSub A).verts = H.verts := rfl

/-- Edge set of `H.spanningSub A`. -/
@[simp] lemma spanningSub_edges [DecidableEq E] (H : MultisetHypergraph V E) (A : Finset E) :
    (H.spanningSub A).edges = A ∩ H.edges := rfl

/-- Single-edge deletion `H \ e₀` on `MultisetHypergraph V E`, retaining `H.verts` and removing
`e₀` from `H.edges`. -/
@[expose] def eraseEdge [DecidableEq E] (H : MultisetHypergraph V E) (e₀ : E) :
    MultisetHypergraph V E where
  verts := H.verts
  edges := H.edges.erase e₀
  inc e := if e = e₀ then 0 else H.inc e
  inc_subset_verts e he v hv := by
    have hne : e ≠ e₀ := (Finset.mem_erase.mp he).1
    rw [ite_eq_right_iff.mpr fun h ↦ (hne h).elim] at hv
    exact H.inc_subset_verts (Finset.mem_erase.mp he).2 hv
  inc_eq_zero_of_notMem e he := by
    by_cases h : e = e₀
    · exact ite_eq_left_iff.mpr fun h' ↦ (h' h).elim
    · rw [ite_eq_right_iff.mpr fun h' ↦ (h h').elim]
      exact H.inc_eq_zero_of_notMem (fun hm ↦ he (Finset.mem_erase.mpr ⟨h, hm⟩))

/-- Vertex set of `H.eraseEdge e₀`. -/
@[simp] lemma eraseEdge_verts [DecidableEq E] (H : MultisetHypergraph V E) (e₀ : E) :
    (H.eraseEdge e₀).verts = H.verts := rfl

/-- Edge set of `H.eraseEdge e₀`. -/
@[simp] lemma eraseEdge_edges [DecidableEq E] (H : MultisetHypergraph V E) (e₀ : E) :
    (H.eraseEdge e₀).edges = H.edges.erase e₀ := rfl

/-- Incidence multiset of `H.eraseEdge e₀` at `e ≠ e₀`. -/
@[simp] lemma eraseEdge_inc_of_ne [DecidableEq E] (H : MultisetHypergraph V E) {e₀ e : E}
    (hne : e ≠ e₀) : (H.eraseEdge e₀).inc e = H.inc e := by
  simp [eraseEdge, hne]

/-- Incidence multiset of `H.eraseEdge e₀` at `e₀`. -/
@[simp] lemma eraseEdge_inc_self [DecidableEq E] (H : MultisetHypergraph V E) (e₀ : E) :
    (H.eraseEdge e₀).inc e₀ = 0 := by
  simp [eraseEdge]

/-- Canonical embedding of a loopless `MultiHypergraph V E` into `MultisetHypergraph V E`. -/
@[expose] def ofMultiHypergraph (H : MultiHypergraph V E) : MultisetHypergraph V E where
  verts := H.verts
  edges := H.edges
  inc e := (H.inc e).val
  inc_subset_verts e he v hv := H.inc_subset_verts he hv
  inc_eq_zero_of_notMem e he := by rw [H.inc_eq_empty_of_notMem he]; rfl

/-- Vertex set of `ofMultiHypergraph H`. -/
@[simp] lemma ofMultiHypergraph_verts (H : MultiHypergraph V E) :
    (ofMultiHypergraph H).verts = H.verts := rfl

/-- Edge set of `ofMultiHypergraph H`. -/
@[simp] lemma ofMultiHypergraph_edges (H : MultiHypergraph V E) :
    (ofMultiHypergraph H).edges = H.edges := rfl

/-- Incidence multiset of `ofMultiHypergraph H`. -/
@[simp] lemma ofMultiHypergraph_inc (H : MultiHypergraph V E) (e : E) :
    (ofMultiHypergraph H).inc e = (H.inc e).val := rfl

/-- Every embedded `MultiHypergraph` is loopless. -/
lemma ofMultiHypergraph_isLoopless (H : MultiHypergraph V E) :
    (ofMultiHypergraph H).IsLoopless := fun e _ ↦ (H.inc e).nodup

/-- Forgetful conversion from `MultisetHypergraph V E` to canonical `MultiHypergraph V E` by taking
the underlying vertex set of each hyperedge. -/
@[expose] def toMultiHypergraph [DecidableEq V] (H : MultisetHypergraph V E) :
    MultiHypergraph V E where
  verts := H.verts
  edges := H.edges
  inc e := (H.inc e).toFinset
  inc_subset_verts e he v hv := H.inc_subset_verts he (Multiset.mem_toFinset.mp hv)
  inc_eq_empty_of_notMem e he := by rw [H.inc_eq_zero_of_notMem he]; rfl

/-- Vertex set of `H.toMultiHypergraph`. -/
@[simp] lemma toMultiHypergraph_verts [DecidableEq V] (H : MultisetHypergraph V E) :
    H.toMultiHypergraph.verts = H.verts := rfl

/-- Edge set of `H.toMultiHypergraph`. -/
@[simp] lemma toMultiHypergraph_edges [DecidableEq V] (H : MultisetHypergraph V E) :
    H.toMultiHypergraph.edges = H.edges := rfl

/-- Incidence finset of `H.toMultiHypergraph`. -/
@[simp] lemma toMultiHypergraph_inc [DecidableEq V] (H : MultisetHypergraph V E) (e : E) :
    H.toMultiHypergraph.inc e = (H.inc e).toFinset := rfl

/-- Round-trip identity: `toMultiHypergraph ∘ ofMultiHypergraph = id`. -/
@[simp] lemma toMultiHypergraph_ofMultiHypergraph [DecidableEq V] (H : MultiHypergraph V E) :
    (ofMultiHypergraph H).toMultiHypergraph = H := by
  ext e v <;> simp

/-- Round-trip identity on loopless hypergraphs: `ofMultiHypergraph ∘ toMultiHypergraph = id`. -/
lemma ofMultiHypergraph_toMultiHypergraph [DecidableEq V] {H : MultisetHypergraph V E}
    (hH : H.IsLoopless) : ofMultiHypergraph H.toMultiHypergraph = H := by
  ext e
  · rfl
  · rfl
  · by_cases he : e ∈ H.edges
    · rw [ofMultiHypergraph_inc, toMultiHypergraph_inc, Multiset.toFinset_val,
        Multiset.dedup_eq_self.mpr (hH e he)]
    · rw [ofMultiHypergraph_inc, toMultiHypergraph_inc, H.inc_eq_zero_of_notMem he]; rfl

/-- Restriction of a configuration `s : H.verts → S` to the vertex multiset of an active hyperedge
`e ∈ H.edges`, producing the multiset `{s_i}_{i ∈ e}`. -/
def restrictState {S : Type*} (H : MultisetHypergraph V E) {e : E} (he : e ∈ H.edges)
    (s : H.verts → S) : Multiset S :=
  (H.inc e).pmap (fun v hv ↦ s ⟨v, hv⟩) (H.inc_subset_verts he)

/-- Definitional unfolding of `MultisetHypergraph.restrictState`. -/
lemma restrictState_def {S : Type*} (H : MultisetHypergraph V E) {e : E} (he : e ∈ H.edges)
    (s : H.verts → S) :
    H.restrictState he s = (H.inc e).pmap (fun v hv ↦ s ⟨v, hv⟩) (H.inc_subset_verts he) := by rfl

/-- The cardinality of `H.restrictState he s` equals `(H.inc e).card`. -/
@[simp] lemma card_restrictState {S : Type*} (H : MultisetHypergraph V E) {e : E}
    (he : e ∈ H.edges) (s : H.verts → S) :
    (H.restrictState he s).card = (H.inc e).card := by
  rw [restrictState_def, Multiset.card_pmap]

/-- Restricting a state to an empty hyperedge yields the empty multiset. -/
@[simp] lemma restrictState_of_inc_zero {S : Type*} (H : MultisetHypergraph V E) {e : E}
    (he : e ∈ H.edges) (h0 : H.inc e = 0) (s : H.verts → S) :
    H.restrictState he s = 0 := by
  simp [restrictState_def, h0]

/-- Duplicate hyperedges yield identical restricted spin multisets. -/
lemma restrictState_congr_inc {S : Type*} (H : MultisetHypergraph V E) {e₁ e₂ : E}
    (he₁ : e₁ ∈ H.edges) (he₂ : e₂ ∈ H.edges) (hinc : H.inc e₁ = H.inc e₂)
    (s : H.verts → S) : H.restrictState he₁ s = H.restrictState he₂ s := by
  simp only [restrictState_def]
  congr 1

/-- Restriction to a surviving edge in `H.eraseEdge e₀` agrees with restriction in `H`. -/
lemma eraseEdge_restrictState {S : Type*} [DecidableEq E] (H : MultisetHypergraph V E)
    {e₀ e : E} (he : e ∈ (H.eraseEdge e₀).edges) (s : H.verts → S) :
    (H.eraseEdge e₀).restrictState he s = H.restrictState (Finset.mem_erase.mp he).2 s := by
  have hne : e ≠ e₀ := (Finset.mem_erase.mp he).1
  rw [restrictState_def (H.eraseEdge e₀) he s, restrictState_def H _ s]
  congr 1
  exact H.eraseEdge_inc_of_ne hne

end Basic

end MultisetHypergraph

/-- Convert a finite `SimpleGraph V` into a canonical loopless `MultiHypergraph V (Sym2 V)` whose
vertex set is `Finset.univ` and whose hyperedges are the 2-element edge sets of `G`. -/
@[expose] def simpleGraphToMultiHypergraph {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : MultiHypergraph V (Sym2 V) where
  verts := Finset.univ
  edges := G.edgeFinset
  inc e := if e ∈ G.edgeFinset then e.toFinset else ∅
  inc_subset_verts _ _ _ _ := Finset.mem_univ _
  inc_eq_empty_of_notMem _ he := ite_eq_right_iff.mpr fun h ↦ (he h).elim

/-- Vertex set of `simpleGraphToMultiHypergraph G`. -/
@[simp] lemma simpleGraphToMultiHypergraph_verts {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    (simpleGraphToMultiHypergraph G).verts = Finset.univ := rfl

/-- Edge set of `simpleGraphToMultiHypergraph G`. -/
@[simp] lemma simpleGraphToMultiHypergraph_edges {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    (simpleGraphToMultiHypergraph G).edges = G.edgeFinset := rfl

/-- Incidence finset of an active edge `e ∈ G.edgeFinset` in `simpleGraphToMultiHypergraph G`. -/
@[simp] lemma simpleGraphToMultiHypergraph_inc_of_mem {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {e : Sym2 V} (he : e ∈ G.edgeFinset) :
    (simpleGraphToMultiHypergraph G).inc e = e.toFinset :=
  ite_eq_left_iff.mpr fun h ↦ (h he).elim

/-- Every edge of `simpleGraphToMultiHypergraph G` has cardinality `2`. -/
lemma simpleGraphToMultiHypergraph_card_inc {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {e : Sym2 V} (he : e ∈ G.edgeFinset) :
    #((simpleGraphToMultiHypergraph G).inc e) = 2 := by
  rw [simpleGraphToMultiHypergraph_inc_of_mem G he]
  have hnd : ¬ e.IsDiag := G.not_isDiag_of_mem_edgeSet (SimpleGraph.mem_edgeFinset.mp he)
  exact Sym2.card_toFinset_of_not_isDiag e hnd

/-- An isomorphism between two hypergraphs `H` and `H'`, consisting of a vertex bijection
`vertEquiv : H.verts ≃ H'.verts` and a compatible edge-index bijection
`edgeEquiv : H.edges ≃ H'.edges` mapping vertex multisets via `vertEquiv`. -/
structure HypergraphIso {V E V' E' : Type*}
    (H : MultisetHypergraph V E) (H' : MultisetHypergraph V' E') where
  /-- Bijection between vertex sets. -/
  vertEquiv : H.verts ≃ H'.verts
  /-- Bijection between edge-index sets. -/
  edgeEquiv : H.edges ≃ H'.edges
  /-- Compatibility of `edgeEquiv` with the vertex-multiset incidence maps. -/
  map_inc : ∀ e : H.edges,
    (H.inc e.1).pmap (fun v hv ↦ (vertEquiv ⟨v, hv⟩).1) (H.inc_subset_verts e.2) =
      H'.inc (edgeEquiv e).1

/-- The identity hypergraph isomorphism on `H`. -/
def HypergraphIso.refl {V E : Type*} (H : MultisetHypergraph V E) : HypergraphIso H H where
  vertEquiv := Equiv.refl _
  edgeEquiv := Equiv.refl _
  map_inc e := by
    simp only [Equiv.refl_apply, Multiset.pmap_eq_map, Multiset.map_id']

/-- Vertex bijection of `HypergraphIso.refl H` is `Equiv.refl`. -/
@[simp] lemma HypergraphIso.refl_vertEquiv {V E : Type*} (H : MultisetHypergraph V E) :
    (HypergraphIso.refl H).vertEquiv = Equiv.refl H.verts := by rfl

/-- Edge bijection of `HypergraphIso.refl H` is `Equiv.refl`. -/
@[simp] lemma HypergraphIso.refl_edgeEquiv {V E : Type*} (H : MultisetHypergraph V E) :
    (HypergraphIso.refl H).edgeEquiv = Equiv.refl H.edges := by rfl

private lemma multiset_pmap_pmap {α β γ : Type*} {p : α → Prop} {q : β → Prop}
    (f : ∀ a, p a → β) (g : ∀ b, q b → γ) (m : Multiset α) (hp : ∀ a ∈ m, p a)
    (hq : ∀ b ∈ m.pmap f hp, q b) :
    (m.pmap f hp).pmap g hq =
      m.pmap (fun a ha ↦ g (f a (hp a ha)) (hq _ (Multiset.mem_pmap.mpr ⟨a, ha, rfl⟩)))
        (fun _ ha ↦ ha) := by
  induction m using Multiset.induction_on with
  | empty => simp
  | @cons a m ih =>
    simp only [Multiset.pmap_cons]
    congr 1
    exact (ih _ _).trans (Multiset.pmap_congr m fun _ _ _ _ ↦ rfl)

/-- Inverse of a hypergraph isomorphism. -/
noncomputable def HypergraphIso.symm {V E V' E' : Type*}
    {H : MultisetHypergraph V E} {H' : MultisetHypergraph V' E'}
    (iso : HypergraphIso H H') : HypergraphIso H' H where
  vertEquiv := iso.vertEquiv.symm
  edgeEquiv := iso.edgeEquiv.symm
  map_inc e' := by
    let e : H.edges := iso.edgeEquiv.symm e'
    have hmap := iso.map_inc e
    rw [iso.edgeEquiv.apply_symm_apply] at hmap
    have hgen : ∀ (m : Multiset V') (hm : ∀ v' ∈ m, v' ∈ H'.verts),
        m = (H.inc e.1).pmap (fun v hv ↦ (iso.vertEquiv ⟨v, hv⟩).1)
          (H.inc_subset_verts e.2) →
        m.pmap (fun v' hv' ↦ (iso.vertEquiv.symm ⟨v', hv'⟩).1) hm = H.inc e.1 := by
      intro m hm heq
      subst heq
      rw [multiset_pmap_pmap]
      have h1 : (H.inc e.1).pmap
            (fun v ha ↦ (iso.vertEquiv.symm
              (iso.vertEquiv ⟨v, H.inc_subset_verts e.2 ha⟩)).1)
            (fun v hv ↦ hv) =
          (H.inc e.1).pmap (fun v _ ↦ v) (fun v hv ↦ hv) :=
        Multiset.pmap_congr (H.inc e.1) fun v _ _ _ ↦ by simp
      rw [h1, Multiset.pmap_eq_map, Multiset.map_id']
    exact hgen (H'.inc e'.1) (H'.inc_subset_verts e'.2) hmap.symm

/-- Composition of hypergraph isomorphisms. -/
def HypergraphIso.trans {V₁ E₁ V₂ E₂ V₃ E₃ : Type*}
    {H₁ : MultisetHypergraph V₁ E₁} {H₂ : MultisetHypergraph V₂ E₂}
    {H₃ : MultisetHypergraph V₃ E₃}
    (iso₁ : HypergraphIso H₁ H₂) (iso₂ : HypergraphIso H₂ H₃) : HypergraphIso H₁ H₃ where
  vertEquiv := iso₁.vertEquiv.trans iso₂.vertEquiv
  edgeEquiv := iso₁.edgeEquiv.trans iso₂.edgeEquiv
  map_inc e := by
    have h1 := iso₁.map_inc e
    have h2 := iso₂.map_inc (iso₁.edgeEquiv e)
    have hcomp :
        (H₁.inc e.1).pmap
            (fun v hv ↦ ((iso₁.vertEquiv.trans iso₂.vertEquiv) ⟨v, hv⟩).1)
            (H₁.inc_subset_verts e.2) =
          ((H₁.inc e.1).pmap (fun v hv ↦ (iso₁.vertEquiv ⟨v, hv⟩).1)
              (H₁.inc_subset_verts e.2)).pmap
            (fun v₂ hv₂ ↦ (iso₂.vertEquiv ⟨v₂, hv₂⟩).1)
            (fun v₂ hv₂ ↦ H₂.inc_subset_verts (iso₁.edgeEquiv e).2 (h1 ▸ hv₂)) := by
      rw [multiset_pmap_pmap]
      exact Multiset.pmap_congr (H₁.inc e.1) fun _ _ _ _ ↦ rfl
    have hgen : ∀ (m : Multiset V₂) (hm : ∀ v₂ ∈ m, v₂ ∈ H₂.verts),
        m = (H₁.inc e.1).pmap (fun v hv ↦ (iso₁.vertEquiv ⟨v, hv⟩).1)
          (H₁.inc_subset_verts e.2) →
        ((H₁.inc e.1).pmap (fun v hv ↦ (iso₁.vertEquiv ⟨v, hv⟩).1)
            (H₁.inc_subset_verts e.2)).pmap
          (fun v₂ hv₂ ↦ (iso₂.vertEquiv ⟨v₂, hv₂⟩).1)
          (fun v₂ hv₂ ↦ H₂.inc_subset_verts (iso₁.edgeEquiv e).2 (h1 ▸ hv₂)) =
          m.pmap (fun v₂ hv₂ ↦ (iso₂.vertEquiv ⟨v₂, hv₂⟩).1) hm := by
      intro m hm heq
      subst heq
      exact Multiset.pmap_congr _ fun _ _ _ _ ↦ rfl
    exact hcomp.trans ((hgen (H₂.inc (iso₁.edgeEquiv e).1)
      (H₂.inc_subset_verts (iso₁.edgeEquiv e).2) h1.symm).trans h2)

/-- An isomorphism between two loopless canonical `MultiHypergraph`s `H` and `H'`. -/
structure MultiHypergraphIso {V E V' E' : Type*}
    (H : MultiHypergraph V E) (H' : MultiHypergraph V' E') where
  /-- Bijection between vertex sets. -/
  vertEquiv : H.verts ≃ H'.verts
  /-- Bijection between edge-index sets. -/
  edgeEquiv : H.edges ≃ H'.edges
  /-- Compatibility of `edgeEquiv` with incidence finsets: `v ∈ H.inc e ↔ vertEquiv v ∈ H'.inc e'`.
  -/
  mem_inc_iff : ∀ (e : H.edges) (v : H.verts),
    v.1 ∈ H.inc e.1 ↔ (vertEquiv v).1 ∈ H'.inc (edgeEquiv e).1

/-- Reflexivity of `MultiHypergraphIso`. -/
def MultiHypergraphIso.refl {V E : Type*} (H : MultiHypergraph V E) :
    MultiHypergraphIso H H where
  vertEquiv := Equiv.refl _
  edgeEquiv := Equiv.refl _
  mem_inc_iff _ _ := Iff.rfl

/-- Convert a `MultiHypergraphIso` into a `HypergraphIso` between embedded multiset hypergraphs. -/
def MultiHypergraphIso.toHypergraphIso {V E V' E' : Type*}
    {H : MultiHypergraph V E} {H' : MultiHypergraph V' E'}
    (iso : MultiHypergraphIso H H') :
    HypergraphIso (MultisetHypergraph.ofMultiHypergraph H)
      (MultisetHypergraph.ofMultiHypergraph H') where
  vertEquiv := iso.vertEquiv
  edgeEquiv := iso.edgeEquiv
  map_inc e := by
    have hnd1 : ((H.inc e.1).val.pmap (fun v hv ↦ (iso.vertEquiv ⟨v, hv⟩).1)
        (H.inc_subset_verts e.2)).Nodup := by
      refine Multiset.Nodup.pmap ?_ (H.inc e.1).nodup
      intro a ha b hb hab
      have hsub : iso.vertEquiv ⟨a, ha⟩ = iso.vertEquiv ⟨b, hb⟩ := Subtype.ext hab
      exact congrArg Subtype.val (iso.vertEquiv.injective hsub)
    have hnd2 : (H'.inc (iso.edgeEquiv e).1).val.Nodup := (H'.inc _).nodup
    refine (Multiset.Nodup.ext hnd1 hnd2).mpr fun v' ↦ ?_
    simp only [Multiset.mem_pmap, Finset.mem_val]
    constructor
    · rintro ⟨v, hv, rfl⟩
      exact (iso.mem_inc_iff e ⟨v, H.inc_subset_verts e.2 hv⟩).mp hv
    · intro hv'
      have hv'V : v' ∈ H'.verts := H'.inc_subset_verts (iso.edgeEquiv e).2 hv'
      refine ⟨(iso.vertEquiv.symm ⟨v', hv'V⟩).1, ?_, ?_⟩
      · exact (iso.mem_inc_iff e (iso.vertEquiv.symm ⟨v', hv'V⟩)).mpr (by simpa using hv')
      · simp

/-! ### 2. Symmetry Characterization (Remark 2.7) -/

private lemma exists_perm_of_list_perm {S : Type*} {l₁ l₂ : List S} (h : l₁.Perm l₂) :
    ∃ σ : Fin l₁.length ≃ Fin l₂.length, ∀ i : Fin l₁.length, l₁[i] = l₂[σ i] := by
  induction h with
  | nil => exact ⟨Equiv.refl _, fun i ↦ Fin.elim0 i⟩
  | @cons x l₁ l₂ _ ih =>
    obtain ⟨σ, hσ⟩ := ih
    refine ⟨(finSuccEquiv _).trans ((Equiv.optionCongr σ).trans (finSuccEquiv _).symm), fun i ↦ ?_⟩
    cases i using Fin.cases with
    | zero => simp
    | succ j => simpa using hσ j
  | @swap x y l =>
    refine ⟨Equiv.swap ⟨0, by simp⟩ ⟨1, by simp⟩, fun i ↦ ?_⟩
    rcases i with ⟨n, hn⟩
    match n with
    | 0 => simp [Equiv.swap_apply_left]
    | 1 => simp [Equiv.swap_apply_right]
    | k + 2 =>
      have h0 : (⟨k + 2, hn⟩ : Fin (y :: x :: l).length) ≠ ⟨0, by simp⟩ := by simp [Fin.ext_iff]
      have h1 : (⟨k + 2, hn⟩ : Fin (y :: x :: l).length) ≠ ⟨1, by simp⟩ := by simp [Fin.ext_iff]
      have hsw : (Equiv.swap (⟨0, by simp⟩ : Fin (y :: x :: l).length) ⟨1, by simp⟩) ⟨k + 2, hn⟩ =
          ⟨k + 2, hn⟩ := Equiv.swap_apply_of_ne_of_ne h0 h1
      simp only [hsw]
      rfl
  | trans _ _ ih₁ ih₂ =>
    obtain ⟨σ₁, hσ₁⟩ := ih₁
    obtain ⟨σ₂, hσ₂⟩ := ih₂
    exact ⟨σ₁.trans σ₂, fun i ↦ (hσ₁ i).trans (hσ₂ (σ₁ i))⟩

private lemma list_ofFn_perm_comp {S : Type*} {k : ℕ} (s : Fin k → S) (σ : Equiv.Perm (Fin k)) :
    (List.ofFn (s ∘ σ)).Perm (List.ofFn s) := by
  classical
  rw [List.perm_iff_count]
  intro a
  rw [List.count_ofFn, List.count_ofFn]
  refine Finset.card_bij (fun i _ ↦ σ i) ?_ ?_ ?_
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply] at hi ⊢
    exact hi
  · intro i₁ _ i₂ _ h
    exact σ.injective h
  · intro j hj
    refine ⟨σ.symm j, ?_, by simp⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply,
      Equiv.apply_symm_apply] at hj ⊢
    exact hj

/-- Remark 2.7 (`rem:symmetry`): A function `f : (Fin k → S) → ℂ` is invariant under all
permutations of its `k` arguments if and only if it depends only on the multiset of its argument
values. -/
theorem isSymmetric_iff_multiset_eq {S : Type*} {k : ℕ} (f : (Fin k → S) → ℂ) :
    (∀ (σ : Equiv.Perm (Fin k)) (s : Fin k → S), f (s ∘ σ) = f s) ↔
      ∀ s s' : Fin k → S,
        (List.ofFn s : Multiset S) = (List.ofFn s' : Multiset S) → f s = f s' := by
  constructor
  · intro hsym s s' hm
    have hperm : (List.ofFn s).Perm (List.ofFn s') := Multiset.coe_eq_coe.mp hm
    obtain ⟨e, he⟩ := exists_perm_of_list_perm hperm
    let σ : Equiv.Perm (Fin k) :=
      (finCongr (List.length_ofFn (f := s)).symm).trans
        (e.trans (finCongr (List.length_ofFn (f := s'))))
    have hcomp : s = s' ∘ σ := by
      funext i
      have hi := he (finCongr (List.length_ofFn (f := s)).symm i)
      simpa [σ, Fin.getElem_fin, List.getElem_ofFn, Fin.cast] using hi
    rw [hcomp]
    exact hsym σ s'
  · intro hmult σ s
    exact hmult (s ∘ σ) s (Multiset.coe_eq_coe.mpr (list_ofFn_perm_comp s σ))

/-! ### 3. Hypergraphical Models, Partition Functions, and Maximum-Entropy Distributions -/

/-- A *hypergraphical model* `M = (H, {φ^e}_{e ∈ E})` over spin value set `S` on a hypergraph `H`
consists of interaction functions `phi e : (H.verts → S) → ℂ` satisfying locality
(`cond:graphmod:locality`) and duplicate-edge consistency (`cond:graphmod:duplicates`). -/
structure HypergraphicalModel {V E : Type*} (H : MultisetHypergraph V E) (S : Type*) where
  /-- The local interaction function `φ^e : Ω → ℂ` associated to each edge index `e`. -/
  phi : E → (H.verts → S) → ℂ
  /-- Locality and symmetry (`cond:graphmod:locality`): `φ^e(s)` depends only on the multiset
  `{s_i}_{i ∈ e}`. -/
  locality : ∀ ⦃e⦄ (he : e ∈ H.edges) (s s' : H.verts → S),
    H.restrictState he s = H.restrictState he s' → phi e s = phi e s'
  /-- Duplicate-edge condition (`cond:graphmod:duplicates`): parallel edges carry equal interaction
  functions. -/
  duplicate_eq : ∀ ⦃e₁ e₂⦄, e₁ ∈ H.edges → e₂ ∈ H.edges →
    H.inc e₁ = H.inc e₂ → ∀ s, phi e₁ s = phi e₂ s

namespace HypergraphicalModel

section Defs

variable {V E S : Type*} {H : MultisetHypergraph V E}

/-- The unnormalized Boltzmann weight `∏_{e ∈ E} exp(g_e φ^e(s))` of configuration `s`. -/
noncomputable def weight (M : HypergraphicalModel H S) (g : E → ℂ) (s : H.verts → S) : ℂ :=
  ∏ e ∈ H.edges, Complex.exp (g e * M.phi e s)

/-- Definitional unfolding of `HypergraphicalModel.weight`. -/
lemma weight_def (M : HypergraphicalModel H S) (g : E → ℂ) (s : H.verts → S) :
    M.weight g s = ∏ e ∈ H.edges, Complex.exp (g e * M.phi e s) := by rfl

/-- The *model partition function* `Z(M; g) = ∑_{s ∈ Ω} ∏_{e ∈ E} exp(g_e φ^e(s))`, using `finsum`
to avoid unnecessary decidability binders on the vertex type. -/
noncomputable def partitionFunction (M : HypergraphicalModel H S) (g : E → ℂ) : ℂ :=
  ∑ᶠ s : H.verts → S, M.weight g s

/-- Definitional unfolding of `HypergraphicalModel.partitionFunction`. -/
lemma partitionFunction_def (M : HypergraphicalModel H S) (g : E → ℂ) :
    M.partitionFunction g = ∑ᶠ s : H.verts → S, M.weight g s := by rfl

/-- `Fintype`-sum formula for `partitionFunction` whenever `[Fintype (H.verts → S)]` is available.
-/
lemma partitionFunction_eq_sum [Fintype (H.verts → S)] (M : HypergraphicalModel H S) (g : E → ℂ) :
    M.partitionFunction g = ∑ s : H.verts → S, ∏ e ∈ H.edges, Complex.exp (g e * M.phi e s) := by
  rw [partitionFunction_def, finsum_eq_sum_of_fintype]
  rfl

/-- The *maximum-entropy distribution* `p(s | M, g) = Z(M; g)⁻¹ ∏_{e ∈ E} exp(g_e φ^e(s))`. -/
noncomputable def maxEntDist (M : HypergraphicalModel H S) (g : E → ℂ) (s : H.verts → S) : ℂ :=
  M.weight g s / M.partitionFunction g

/-- Definitional unfolding of `HypergraphicalModel.maxEntDist`. -/
lemma maxEntDist_def (M : HypergraphicalModel H S) (g : E → ℂ) (s : H.verts → S) :
    M.maxEntDist g s =
      (∏ e ∈ H.edges, Complex.exp (g e * M.phi e s)) / M.partitionFunction g := by rfl

/-- When all local energy terms `g_e φ^e(s)` are real, `S` is finite, and the configuration space
is nonempty, the partition function is nonzero. -/
theorem partitionFunction_ne_zero_of_real [Finite S] [Nonempty (H.verts → S)]
    (M : HypergraphicalModel H S) (g : E → ℂ)
    (hreal : ∀ e ∈ H.edges, ∀ s, (g e * M.phi e s).im = 0) :
    M.partitionFunction g ≠ 0 := by
  classical
  have : Fintype S := Fintype.ofFinite S
  have hre : (M.partitionFunction g).re =
      ∑ s : H.verts → S, ∏ e ∈ H.edges, Real.exp (g e * M.phi e s).re := by
    rw [partitionFunction_eq_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    have hprod : ∏ e ∈ H.edges, Complex.exp (g e * M.phi e s) =
        ((∏ e ∈ H.edges, Real.exp (g e * M.phi e s).re : ℝ) : ℂ) := by
      rw [Complex.ofReal_prod]
      refine Finset.prod_congr rfl fun e he ↦ ?_
      have harg : g e * M.phi e s = ((g e * M.phi e s).re : ℂ) :=
        Complex.ext rfl (by simp [hreal e he s])
      rw [Complex.ofReal_exp, ← harg]
    rw [hprod, Complex.ofReal_re]
  intro h0
  have hre0 : (M.partitionFunction g).re = 0 := by rw [h0]; rfl
  rw [hre] at hre0
  have hpos : 0 < ∑ s : H.verts → S, ∏ e ∈ H.edges, Real.exp (g e * M.phi e s).re :=
    Finset.sum_pos (fun s _ ↦ Finset.prod_pos fun e _ ↦ Real.exp_pos _) Finset.univ_nonempty
  linarith

/-- Whenever `S` is finite and `M.partitionFunction g ≠ 0`, the maximum-entropy distribution sums
to `1`. -/
theorem sum_maxEntDist_eq_one [Finite S] (M : HypergraphicalModel H S) (g : E → ℂ)
    (hZ : M.partitionFunction g ≠ 0) :
    ∑ᶠ s : H.verts → S, M.maxEntDist g s = 1 := by
  classical
  have : Fintype S := Fintype.ofFinite S
  rw [finsum_eq_sum_of_fintype]
  simp only [maxEntDist_def, ← Finset.sum_div, ← weight_def, ← finsum_eq_sum_of_fintype,
    ← partitionFunction_def]
  exact div_self hZ

/-- Restrict a hypergraphical model by erasing a single edge `e₀` from `H`. -/
def eraseEdge [DecidableEq E] (M : HypergraphicalModel H S) (e₀ : E) :
    HypergraphicalModel (H.eraseEdge e₀) S where
  phi := M.phi
  locality e he s s' hres := by
    rw [H.eraseEdge_restrictState he s, H.eraseEdge_restrictState he s'] at hres
    exact M.locality (Finset.mem_erase.mp he).2 s s' hres
  duplicate_eq e₁ e₂ he₁ he₂ hinc s := by
    have hne₁ : e₁ ≠ e₀ := (Finset.mem_erase.mp he₁).1
    have hne₂ : e₂ ≠ e₀ := (Finset.mem_erase.mp he₂).1
    rw [H.eraseEdge_inc_of_ne hne₁, H.eraseEdge_inc_of_ne hne₂] at hinc
    exact M.duplicate_eq (Finset.mem_erase.mp he₁).2 (Finset.mem_erase.mp he₂).2 hinc s

/-- Interaction functions of `M.eraseEdge e₀`. -/
@[simp] lemma eraseEdge_phi [DecidableEq E] (M : HypergraphicalModel H S) (e₀ e : E) :
    (M.eraseEdge e₀).phi e = M.phi e := by rfl

/-- On an empty hyperedge `e₁`, the interaction function `M.phi e₁` is constant across all
configurations. -/
lemma phi_empty_edge_const (M : HypergraphicalModel H S) {e₁ : E} (he₁ : e₁ ∈ H.edges)
    (hempty : H.inc e₁ = 0) (s s' : H.verts → S) : M.phi e₁ s = M.phi e₁ s' :=
  M.locality he₁ s s' (by simp [hempty])

end Defs

/-! ### 4. Edge Redundancy (Proposition 2.13) -/

section EdgeRedundancy

variable {V E S : Type*} [DecidableEq E] {H : MultisetHypergraph V E}

/-- Proposition 2.13(i) (`prop:edge_redundancy`, weight form): If `e₁ ≠ e₂` are duplicate
hyperedges in `H`, removing `e₁` and replacing `g e₂` by `g e₁ + g e₂` leaves the Boltzmann
weights unchanged. -/
theorem weight_duplicate_edge (M : HypergraphicalModel H S) (g : E → ℂ)
    {e₁ e₂ : E} (he₁ : e₁ ∈ H.edges) (he₂ : e₂ ∈ H.edges) (hne : e₁ ≠ e₂)
    (hdup : H.inc e₁ = H.inc e₂) (s : H.verts → S) :
    M.weight g s = (M.eraseEdge e₁).weight (Function.update g e₂ (g e₁ + g e₂)) s := by
  have he₂' : e₂ ∈ H.edges.erase e₁ := Finset.mem_erase.mpr ⟨hne.symm, he₂⟩
  rw [weight_def M g s, weight_def (M.eraseEdge e₁) _ s, MultisetHypergraph.eraseEdge_edges,
    ← Finset.mul_prod_erase H.edges _ he₁,
    ← Finset.mul_prod_erase (H.edges.erase e₁) _ he₂',
    ← Finset.mul_prod_erase (H.edges.erase e₁) _ he₂']
  have hphi : M.phi e₁ s = M.phi e₂ s := M.duplicate_eq he₁ he₂ hdup s
  have hrest :
      ∏ e ∈ (H.edges.erase e₁).erase e₂, Complex.exp (g e * M.phi e s) =
        ∏ e ∈ (H.edges.erase e₁).erase e₂,
          Complex.exp (Function.update g e₂ (g e₁ + g e₂) e * (M.eraseEdge e₁).phi e s) := by
    refine Finset.prod_congr rfl fun e he ↦ ?_
    have hne₂ : e ≠ e₂ := (Finset.mem_erase.mp he).1
    simp [Function.update_of_ne hne₂]
  rw [← mul_assoc, hrest, eraseEdge_phi, Function.update_self, hphi, add_mul, Complex.exp_add]

/-- Proposition 2.13(i) (`prop:edge_redundancy`, partition function form): Duplicate edges can be
absorbed by summing their parameters without changing `Z(M; g)`. -/
theorem partitionFunction_duplicate_edge (M : HypergraphicalModel H S) (g : E → ℂ)
    {e₁ e₂ : E} (he₁ : e₁ ∈ H.edges) (he₂ : e₂ ∈ H.edges) (hne : e₁ ≠ e₂)
    (hdup : H.inc e₁ = H.inc e₂) :
    M.partitionFunction g =
      (M.eraseEdge e₁).partitionFunction (Function.update g e₂ (g e₁ + g e₂)) := by
  simp only [partitionFunction_def]
  exact finsum_congr fun s ↦ M.weight_duplicate_edge g he₁ he₂ hne hdup s

/-- Proposition 2.13(i) (`prop:edge_redundancy`): Absorbing a
duplicate edge into its partner preserves the maximum-entropy distribution. -/
theorem maxEntDist_duplicate_edge (M : HypergraphicalModel H S) (g : E → ℂ)
    {e₁ e₂ : E} (he₁ : e₁ ∈ H.edges) (he₂ : e₂ ∈ H.edges) (hne : e₁ ≠ e₂)
    (hdup : H.inc e₁ = H.inc e₂) (s : H.verts → S) :
    M.maxEntDist g s =
      (M.eraseEdge e₁).maxEntDist (Function.update g e₂ (g e₁ + g e₂)) s := by
  rw [maxEntDist_def M g s, maxEntDist_def (M.eraseEdge e₁) _ s, ← weight_def M g s,
    ← weight_def (M.eraseEdge e₁) _ s,
    M.weight_duplicate_edge g he₁ he₂ hne hdup s,
    M.partitionFunction_duplicate_edge g he₁ he₂ hne hdup]

/-- Proposition 2.13(ii) (`prop:edge_redundancy`): Removing an
empty hyperedge `e₁` (with `H.inc e₁ = 0`) leaves the maximum-entropy distribution unchanged. -/
theorem maxEntDist_empty_edge [Finite S] (M : HypergraphicalModel H S) (g : E → ℂ)
    {e₁ : E} (he₁ : e₁ ∈ H.edges) (hempty : H.inc e₁ = 0) (s : H.verts → S) :
    M.maxEntDist g s = (M.eraseEdge e₁).maxEntDist g s := by
  classical
  have : Fintype S := Fintype.ofFinite S
  let c : ℂ := Complex.exp (g e₁ * M.phi e₁ s)
  have hc : c ≠ 0 := Complex.exp_ne_zero _
  have hw : ∀ t : H.verts → S, M.weight g t = c * (M.eraseEdge e₁).weight g t := fun t ↦ by
    rw [weight_def M g t, weight_def (M.eraseEdge e₁) g t, MultisetHypergraph.eraseEdge_edges,
      ← Finset.mul_prod_erase H.edges _ he₁]
    simp only [c, eraseEdge_phi, M.phi_empty_edge_const he₁ hempty t s]
  have hZ : M.partitionFunction g = c * (M.eraseEdge e₁).partitionFunction g := by
    rw [partitionFunction_def, partitionFunction_def, finsum_eq_sum_of_fintype,
      finsum_eq_sum_of_fintype, Finset.mul_sum]
    exact Finset.sum_congr rfl fun t _ ↦ hw t
  rw [maxEntDist_def M g s, maxEntDist_def (M.eraseEdge e₁) g s, ← weight_def M g s,
    ← weight_def (M.eraseEdge e₁) g s, hw s, hZ, mul_div_mul_left _ _ hc]

end EdgeRedundancy

end HypergraphicalModel

/-! ### 5. Hypergraphical Model Isomorphism (Definition 2.10 & Proposition 2.11) -/

/-- Definition 2.10 (Hypergraphical Model Isomorphism): Two hypergraphical models `M` and `M'` are
isomorphic if there exist a hypergraph isomorphism `(π, π̂)`, a spin bijection `τ : S ≃ S'`, and
real constants `α_e ≠ 0`, `β_e` relating the interaction functions linearly. -/
structure ModelIso {V E V' E' S S' : Type*}
    {H : MultisetHypergraph V E} {H' : MultisetHypergraph V' E'}
    (M : HypergraphicalModel H S) (M' : HypergraphicalModel H' S') where
  /-- Underlying hypergraph isomorphism `(π, π̂)`. -/
  graphIso : HypergraphIso H H'
  /-- Bijection `τ : S ≃ S'` between spin value sets. -/
  spinEquiv : S ≃ S'
  /-- Nonzero real scaling constants `α_e`. -/
  alpha : E → ℝ
  /-- Real shift constants `β_e`. -/
  beta : E → ℝ
  /-- Non-vanishing of `α_e` on active edges. -/
  alpha_ne_zero : ∀ e ∈ H.edges, alpha e ≠ 0
  /-- Linear relation `φ^e(s) = α_e ψ^{π̂(e)}(τ̂(s)) + β_e`. -/
  linear_rel : ∀ (e : H.edges) (s : H.verts → S),
    M.phi e.1 s =
      (alpha e.1 : ℂ) * M'.phi (graphIso.edgeEquiv e).1
        (fun v' ↦ spinEquiv (s (graphIso.vertEquiv.symm v'))) + (beta e.1 : ℂ)

namespace ModelIso

section Partition

variable {V E V' E' S S' : Type*}
variable {H : MultisetHypergraph V E} {H' : MultisetHypergraph V' E'}
variable {M : HypergraphicalModel H S} {M' : HypergraphicalModel H' S'}

/-- The induced configuration-space bijection `τ̂ : (H.verts → S) ≃ (H'.verts → S')`. -/
def stateEquiv (iso : ModelIso M M') : (H.verts → S) ≃ (H'.verts → S') :=
  Equiv.arrowCongr iso.graphIso.vertEquiv iso.spinEquiv

/-- Action of `stateEquiv` on a configuration `s`. -/
@[simp] lemma stateEquiv_apply (iso : ModelIso M M') (s : H.verts → S) (v' : H'.verts) :
    iso.stateEquiv s v' = iso.spinEquiv (s (iso.graphIso.vertEquiv.symm v')) := by rfl

/-- Action of `stateEquiv.symm` on a configuration `s'`. -/
@[simp] lemma stateEquiv_symm_apply (iso : ModelIso M M') (s' : H'.verts → S') (v : H.verts) :
    iso.stateEquiv.symm s' v = iso.spinEquiv.symm (s' (iso.graphIso.vertEquiv v)) := by rfl

/-- Proposition 2.11 (`prop:equivmodpart`): Under a hypergraphical model isomorphism `iso`, if the
parameter vectors satisfy `g'_{π̂(e)} = α_e g_e` for all `e ∈ E`, then
`Z(M; g) = exp(∑_{e ∈ E} β_e g_e) Z(M'; g')`. -/
theorem partitionFunction_eq [Finite S] [Finite S'] (iso : ModelIso M M')
    (g : E → ℂ) (g' : E' → ℂ)
    (hg : ∀ e : H.edges, g' (iso.graphIso.edgeEquiv e).1 = (iso.alpha e.1 : ℂ) * g e.1) :
    M.partitionFunction g =
      Complex.exp (∑ e ∈ H.edges, (iso.beta e : ℂ) * g e) * M'.partitionFunction g' := by
  classical
  have : Fintype S := Fintype.ofFinite S
  have : Fintype S' := Fintype.ofFinite S'
  rw [HypergraphicalModel.partitionFunction_eq_sum, HypergraphicalModel.partitionFunction_eq_sum,
    Finset.mul_sum]
  refine Fintype.sum_equiv iso.stateEquiv _ _ fun s ↦ ?_
  have hpre : Complex.exp (∑ e ∈ H.edges, (iso.beta e : ℂ) * g e) =
      ∏ e ∈ H.edges, Complex.exp ((iso.beta e : ℂ) * g e) := Complex.exp_sum _ _
  rw [hpre, ← Finset.prod_coe_sort H.edges, ← Finset.prod_coe_sort H.edges,
    ← Finset.prod_coe_sort H'.edges]
  have hreidx :
      ∏ e' : H'.edges, Complex.exp (g' e'.1 * M'.phi e'.1 (iso.stateEquiv s)) =
        ∏ e : H.edges, Complex.exp (((iso.alpha e.1 : ℂ) * g e.1) *
          M'.phi (iso.graphIso.edgeEquiv e).1 (iso.stateEquiv s)) := by
    symm
    exact Fintype.prod_equiv iso.graphIso.edgeEquiv _ _ fun e ↦ by rw [hg e]
  rw [hreidx, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun e _ ↦ ?_
  rw [iso.linear_rel e s, ← Complex.exp_add]
  congr 1
  have hst : (fun v' ↦ iso.spinEquiv (s (iso.graphIso.vertEquiv.symm v'))) = iso.stateEquiv s :=
    funext fun v' ↦ (iso.stateEquiv_apply s v').symm
  rw [hst]
  ring

end Partition

/-- The identity isomorphism on a hypergraphical model `M`. -/
def refl {V E S : Type*} {H : MultisetHypergraph V E} (M : HypergraphicalModel H S) :
    ModelIso M M where
  graphIso := HypergraphIso.refl H
  spinEquiv := Equiv.refl S
  alpha _ := 1
  beta _ := 0
  alpha_ne_zero _ _ := one_ne_zero
  linear_rel _ s := by
    simp only [HypergraphIso.refl_edgeEquiv, HypergraphIso.refl_vertEquiv, Equiv.refl_apply,
      Equiv.refl_symm, Complex.ofReal_one, one_mul, Complex.ofReal_zero, add_zero]

/-- Inverse of a hypergraphical model isomorphism. -/
noncomputable def symm {V E V' E' S S' : Type*}
    {H : MultisetHypergraph V E} {H' : MultisetHypergraph V' E'}
    {M : HypergraphicalModel H S} {M' : HypergraphicalModel H' S'}
    (iso : ModelIso M M') : ModelIso M' M where
  graphIso := iso.graphIso.symm
  spinEquiv := iso.spinEquiv.symm
  alpha e' := by
    classical
    exact if he' : e' ∈ H'.edges then (iso.alpha (iso.graphIso.edgeEquiv.symm ⟨e', he'⟩).1)⁻¹
      else 1
  beta e' := by
    classical
    exact if he' : e' ∈ H'.edges then
      -iso.beta (iso.graphIso.edgeEquiv.symm ⟨e', he'⟩).1 /
        iso.alpha (iso.graphIso.edgeEquiv.symm ⟨e', he'⟩).1
      else 0
  alpha_ne_zero e' he' := by
    classical
    simp only [he', ↓reduceDIte]
    exact inv_ne_zero (iso.alpha_ne_zero _ (iso.graphIso.edgeEquiv.symm ⟨e', he'⟩).2)
  linear_rel e' s' := by
    classical
    let e : H.edges := iso.graphIso.edgeEquiv.symm e'
    have he' : e'.1 ∈ H'.edges := e'.2
    have hα : iso.alpha e.1 ≠ 0 := iso.alpha_ne_zero e.1 e.2
    have hαC : (iso.alpha e.1 : ℂ) ≠ 0 := by exact_mod_cast hα
    let s : H.verts → S := fun v ↦ iso.spinEquiv.symm (s' (iso.graphIso.vertEquiv v))
    have hlin := iso.linear_rel e s
    have hact : iso.graphIso.edgeEquiv e = e' := iso.graphIso.edgeEquiv.apply_symm_apply e'
    have hst : (fun v' ↦ iso.spinEquiv (s (iso.graphIso.vertEquiv.symm v'))) = s' := by
      funext v'; simp [s]
    rw [hact, hst] at hlin
    have hsolve : M'.phi e'.1 s' =
        ((iso.alpha e.1)⁻¹ : ℂ) * M.phi e.1 s +
          (((-iso.beta e.1 / iso.alpha e.1 : ℝ) : ℂ)) := by
      push_cast
      rw [hlin]
      field_simp [hαC]
      ring
    simp only [he', ↓reduceDIte, Complex.ofReal_inv]
    have hsymm : iso.graphIso.symm.vertEquiv = iso.graphIso.vertEquiv.symm := rfl
    change M'.phi e'.1 s' = ((iso.alpha e.1 : ℂ)⁻¹) * M.phi (iso.graphIso.edgeEquiv.symm e').1
      (fun v ↦ iso.spinEquiv.symm (s' ((iso.graphIso.symm.vertEquiv).symm v))) +
      (((-iso.beta e.1 / iso.alpha e.1 : ℝ) : ℂ))
    rw [hsymm, Equiv.symm_symm]
    exact hsolve

/-- Composition of hypergraphical model isomorphisms. -/
noncomputable def trans {V₁ E₁ V₂ E₂ V₃ E₃ S₁ S₂ S₃ : Type*}
    {H₁ : MultisetHypergraph V₁ E₁} {H₂ : MultisetHypergraph V₂ E₂}
    {H₃ : MultisetHypergraph V₃ E₃}
    {M₁ : HypergraphicalModel H₁ S₁} {M₂ : HypergraphicalModel H₂ S₂}
    {M₃ : HypergraphicalModel H₃ S₃}
    (iso₁ : ModelIso M₁ M₂) (iso₂ : ModelIso M₂ M₃) : ModelIso M₁ M₃ where
  graphIso := iso₁.graphIso.trans iso₂.graphIso
  spinEquiv := iso₁.spinEquiv.trans iso₂.spinEquiv
  alpha e := by
    classical
    exact if he : e ∈ H₁.edges then
      iso₁.alpha e * iso₂.alpha (iso₁.graphIso.edgeEquiv ⟨e, he⟩).1
      else 1
  beta e := by
    classical
    exact if he : e ∈ H₁.edges then
      iso₁.alpha e * iso₂.beta (iso₁.graphIso.edgeEquiv ⟨e, he⟩).1 + iso₁.beta e
      else 0
  alpha_ne_zero e he := by
    classical
    simp only [he, ↓reduceDIte]
    exact mul_ne_zero (iso₁.alpha_ne_zero e he)
      (iso₂.alpha_ne_zero _ (iso₁.graphIso.edgeEquiv ⟨e, he⟩).2)
  linear_rel e s := by
    classical
    let s₂ : H₂.verts → S₂ := fun v₂ ↦ iso₁.spinEquiv (s (iso₁.graphIso.vertEquiv.symm v₂))
    have h1 := iso₁.linear_rel e s
    have h2 := iso₂.linear_rel (iso₁.graphIso.edgeEquiv e) s₂
    have hcomp :
        (fun v₃ ↦ iso₂.spinEquiv (s₂ (iso₂.graphIso.vertEquiv.symm v₃))) =
          fun v₃ ↦ (iso₁.spinEquiv.trans iso₂.spinEquiv)
            (s ((iso₁.graphIso.trans iso₂.graphIso).vertEquiv.symm v₃)) := by
      funext v₃; rfl
    rw [hcomp] at h2
    rw [h1, h2]
    have hed : (iso₁.graphIso.trans iso₂.graphIso).edgeEquiv e =
        iso₂.graphIso.edgeEquiv (iso₁.graphIso.edgeEquiv e) := rfl
    simp only [e.2, ↓reduceDIte, hed]
    push_cast
    ring

end ModelIso

end Papers.arxiv_2608_14628
