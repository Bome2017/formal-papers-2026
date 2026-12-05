module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Khallil Berrekkal, Joanna A.
   Ellis-Monaghan, Merijn Moody, "A Hypergraph Tutte Polynomial", arXiv:2607.16334,
   https://arxiv.org/abs/2607.16334. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Hypergraph.Component
public import PaperLib.Combinatorics.Hypergraph.MultiHypergraph
public import PaperLib.Combinatorics.Polymatroid.Hypergraphical
public import Mathlib.Data.Multiset.Basic

/-!
# Multiset Hypergraphs and Minor Operations

This module formalizes finite multiset hypergraphs (`Hypergraph V E`) from Section 2
(`def: Hypergraph`, `def: del/con`) of Berrekkal, Ellis-Monaghan, and Moody (`arXiv:2607.16334v1`)
under standard Lean axioms, together with canonical bridges to `MultiHypergraph`.

## Main declarations
- `Hypergraph`, `Hypergraph.order`, `Hypergraph.size`, `Hypergraph.edgeDeg`, `Hypergraph.support`,
  `Hypergraph.distinctDeg`, `Hypergraph.IsUniform`, `Hypergraph.HasDegGtOne`,
  `Hypergraph.HasNonemptyEdges`, `Hypergraph.subDeg`, `Hypergraph.multiplicity`: finite multiset
  hypergraphs and basic degree/uniformity parameters.
- `Hypergraph.toMultiHypergraph`, `Hypergraph.bipSubGraph`, `Hypergraph.bipGraph`,
  `Hypergraph.compCount`, `Hypergraph.totalCompCount`: canonical projection to `MultiHypergraph`,
  bipartite incidence graph `Bip(H)`, and connected component count `κ_H(A)`.
- `Hypergraph.deleteEdge`, `Hypergraph.delta`, `Hypergraph.contractEdge`,
  `Hypergraph.disjointUnion`, `Hypergraph.vertexJoin`: hypergraph deletion `H \ e`, contraction
  defect `δ(H, e)`, contraction `H / e`, disjoint union `H₁ ∪ H₂`, and vertex join `H₁ * H₂`.

## Source correspondence
- `def: Hypergraph` (`paper_axv.tex`, Section 2): `Hypergraph`, `Hypergraph.order`,
  `Hypergraph.size`, `Hypergraph.edgeDeg`, `Hypergraph.distinctDeg`, `Hypergraph.IsUniform`,
  `Hypergraph.HasDegGtOne`, `Hypergraph.HasNonemptyEdges`, `Hypergraph.bipGraph`,
  `Hypergraph.compCount`, `Hypergraph.subDeg`, `Hypergraph.multiplicity`.
- `def: del/con` (`paper_axv.tex`, Section 2): `Hypergraph.deleteEdge`, `Hypergraph.delta`,
  `Hypergraph.contractEdge`, `Hypergraph.disjointUnion`, `Hypergraph.vertexJoin`.

## Formalization Notes
None.
-/

@[expose] public section

namespace Papers.arxiv_2607_16334

open scoped BigOperators Finset

/-! ### 1. Hypergraph Carrier and Canonical Bridge to `MultiHypergraph` -/

/-- A finite multiset hypergraph `H = (V, E)` over vertex ambient type `V` and edge-index
ambient type `E`: a finite vertex set `verts : Finset V`, a finite edge-index set
`edges : Finset E`, and a multiset vertex-incidence map `inc : E → Multiset V` allowing repeated
vertices inside a hyperedge and parallel hyperedges across distinct indices. -/
@[ext]
structure Hypergraph (V E : Type*) where
  /-- The finite vertex set `V(H)`. -/
  verts : Finset V
  /-- The finite edge-index set `E(H)`. -/
  edges : Finset E
  /-- The multiset incidence map assigning to each hyperedge its multiset of incident vertices. -/
  inc : E → Multiset V
  /-- Every active hyperedge `e ∈ edges` has support inside `verts`. -/
  inc_subset_verts : ∀ ⦃e⦄, e ∈ edges → ∀ ⦃v⦄, v ∈ inc e → v ∈ verts
  /-- Every inactive index `e ∉ edges` has empty incidence multiset. -/
  inc_eq_zero_of_notMem : ∀ ⦃e⦄, e ∉ edges → inc e = 0

namespace Hypergraph

section Basic

variable {V E W : Type*}

/-- The number of vertices `v(H) = |V|`. -/
def order (H : Hypergraph V E) : ℕ := #H.verts

lemma order_def (H : Hypergraph V E) : H.order = #H.verts := rfl

/-- The number of hyperedges `e(H) = |E|` counting parallel hyperedges. -/
def size (H : Hypergraph V E) : ℕ := #H.edges

lemma size_def (H : Hypergraph V E) : H.size = #H.edges := rfl

/-- The degree `d(e)` of a hyperedge `e` (its size counting vertex multiplicity). -/
def edgeDeg (H : Hypergraph V E) (e : E) : ℕ := Multiset.card (H.inc e)

lemma edgeDeg_def (H : Hypergraph V E) (e : E) : H.edgeDeg e = Multiset.card (H.inc e) := rfl

/-- The support finset of distinct vertices in hyperedge `e`. -/
noncomputable def support (H : Hypergraph V E) (e : E) : Finset V :=
  @Multiset.toFinset V (Classical.decEq V) (H.inc e)

@[simp] lemma mem_support_iff (H : Hypergraph V E) (e : E) (v : V) :
    v ∈ H.support e ↔ v ∈ H.inc e := by
  classical
  change v ∈ @Multiset.toFinset V (Classical.decEq V) (H.inc e) ↔ _
  rw [Subsingleton.elim (Classical.decEq V) inferInstance, Multiset.mem_toFinset]

lemma support_subset_verts {H : Hypergraph V E} {e : E} (he : e ∈ H.edges) :
    H.support e ⊆ H.verts := fun v hv ↦ H.inc_subset_verts he ((H.mem_support_iff e v).mp hv)

lemma support_eq_empty_of_notMem {H : Hypergraph V E} {e : E} (he : e ∉ H.edges) :
    H.support e = ∅ := by
  ext v; simp [H.inc_eq_zero_of_notMem he]

/-- The number `v(e)` of distinct vertices in hyperedge `e`. -/
noncomputable def distinctDeg (H : Hypergraph V E) (e : E) : ℕ := #(H.support e)

lemma distinctDeg_def (H : Hypergraph V E) (e : E) : H.distinctDeg e = #(H.support e) := rfl

lemma distinctDeg_le_edgeDeg (H : Hypergraph V E) (e : E) : H.distinctDeg e ≤ H.edgeDeg e := by
  classical
  change #(@Multiset.toFinset V (Classical.decEq V) (H.inc e)) ≤ Multiset.card (H.inc e)
  rw [Subsingleton.elim (Classical.decEq V) inferInstance]
  exact Multiset.toFinset_card_le (H.inc e)

lemma one_le_distinctDeg_of_one_le_edgeDeg {H : Hypergraph V E} {e : E} (h : 1 ≤ H.edgeDeg e) :
    1 ≤ H.distinctDeg e := by
  classical
  rw [edgeDeg_def, Nat.one_le_iff_ne_zero, ne_eq, Multiset.card_eq_zero] at h
  obtain ⟨v, hv⟩ := Multiset.exists_mem_of_ne_zero h
  exact Finset.card_pos.mpr ⟨v, (H.mem_support_iff e v).mpr hv⟩

/-- A hypergraph is `k`-uniform if `d(e) = k` for every `e ∈ E(H)`. -/
def IsUniform (H : Hypergraph V E) (k : ℕ) : Prop := ∀ e ∈ H.edges, H.edgeDeg e = k

lemma isUniform_iff (H : Hypergraph V E) (k : ℕ) :
    H.IsUniform k ↔ ∀ e ∈ H.edges, H.edgeDeg e = k := Iff.rfl

/-- Standing edge-size condition from Section 2: every hyperedge has `d(e) > 1`. -/
def HasDegGtOne (H : Hypergraph V E) : Prop := ∀ e ∈ H.edges, 1 < H.edgeDeg e

lemma hasDegGtOne_iff (H : Hypergraph V E) :
    H.HasDegGtOne ↔ ∀ e ∈ H.edges, 1 < H.edgeDeg e := Iff.rfl

/-- Every hyperedge has `d(e) ≥ 1` (weakened form ensuring nonnegative `(y-1)`-exponents). -/
def HasNonemptyEdges (H : Hypergraph V E) : Prop := ∀ e ∈ H.edges, 1 ≤ H.edgeDeg e

lemma HasDegGtOne.hasNonemptyEdges {H : Hypergraph V E} (h : H.HasDegGtOne) :
    H.HasNonemptyEdges := fun e he ↦ Nat.le_of_lt (h e he)

/-- Edge degree sum `d(A) = ∑ e ∈ A, d(e)` for `A : Finset E`. -/
def subDeg (H : Hypergraph V E) (A : Finset E) : ℕ := ∑ e ∈ A, H.edgeDeg e

lemma subDeg_def (H : Hypergraph V E) (A : Finset E) :
    H.subDeg A = ∑ e ∈ A, H.edgeDeg e := rfl

@[simp] lemma subDeg_empty (H : Hypergraph V E) : H.subDeg ∅ = 0 := by simp [subDeg]

lemma subDeg_insert [DecidableEq E] {H : Hypergraph V E} {A : Finset E} {e : E} (he : e ∉ A) :
    H.subDeg (insert e A) = H.edgeDeg e + H.subDeg A :=
  Finset.sum_insert he

/-- Hyperedge vertex multiplicity excess `m(e) = d(e) - v(e)`. -/
noncomputable def multiplicity (H : Hypergraph V E) (e : E) : ℕ :=
  H.edgeDeg e - H.distinctDeg e

lemma multiplicity_def (H : Hypergraph V E) (e : E) :
    H.multiplicity e = H.edgeDeg e - H.distinctDeg e := rfl

lemma multiplicity_add_distinctDeg (H : Hypergraph V E) (e : E) :
    H.multiplicity e + H.distinctDeg e = H.edgeDeg e :=
  Nat.sub_add_cancel (H.distinctDeg_le_edgeDeg e)

/-- Canonical underlying `MultiHypergraph V E` obtained by collapsing vertex multiplicities inside
each hyperedge while preserving parallel edge indices. -/
noncomputable def toMultiHypergraph (H : Hypergraph V E) : MultiHypergraph V E where
  verts := H.verts
  edges := H.edges
  inc := H.support
  inc_subset_verts _ he := H.support_subset_verts he
  inc_eq_empty_of_notMem _ he := H.support_eq_empty_of_notMem he

@[simp] lemma toMultiHypergraph_verts (H : Hypergraph V E) :
    H.toMultiHypergraph.verts = H.verts := rfl

@[simp] lemma toMultiHypergraph_edges (H : Hypergraph V E) :
    H.toMultiHypergraph.edges = H.edges := rfl

@[simp] lemma toMultiHypergraph_inc (H : Hypergraph V E) (e : E) :
    H.toMultiHypergraph.inc e = H.support e := rfl

/-- The underlying `SimpleGraph` of the bipartite incidence multigraph `Bip(H)` on `H.verts ⊕ A`. -/
def bipSubGraph (H : Hypergraph V E) (A : Finset E) : SimpleGraph (H.verts ⊕ A) where
  Adj | Sum.inl v, Sum.inr e | Sum.inr e, Sum.inl v => (v : V) ∈ H.inc (e : E) | _, _ => False
  symm := ⟨fun u w ↦ by cases u <;> cases w <;> exact id⟩
  loopless := ⟨fun u ↦ by cases u <;> exact id⟩

/-- The associated bipartite incidence graph `Bip(H)` of `H`. -/
def bipGraph (H : Hypergraph V E) : SimpleGraph (H.verts ⊕ H.edges) :=
  H.bipSubGraph H.edges

/-- Connected component count `κ_H(A)` of the spanning subhypergraph `(V, A)`, realized via
`MultiHypergraph.edgeCompCount`. -/
noncomputable def compCount (H : Hypergraph V E) (A : Finset E) : ℕ :=
  H.toMultiHypergraph.edgeCompCount (A : Set E)

lemma compCount_def (H : Hypergraph V E) (A : Finset E) :
    H.compCount A = H.toMultiHypergraph.edgeCompCount (A : Set E) := rfl

@[simp] lemma compCount_empty (H : Hypergraph V E) : H.compCount ∅ = H.order := by
  rw [compCount_def, Finset.coe_empty, MultiHypergraph.edgeCompCount_empty, toMultiHypergraph_verts,
    order_def]

lemma compCount_antitone (H : Hypergraph V E) {A B : Finset E} (hAB : A ⊆ B) :
    H.compCount B ≤ H.compCount A :=
  H.toMultiHypergraph.edgeCompCount_antitone (Finset.coe_subset.mpr hAB)

lemma compCount_le_order (H : Hypergraph V E) (A : Finset E) : H.compCount A ≤ H.order :=
  H.toMultiHypergraph.edgeCompCount_le_card_verts (A : Set E)

/-- Total connected component count `κ(H) = κ_H(E)`. -/
noncomputable def totalCompCount (H : Hypergraph V E) : ℕ := H.compCount H.edges

lemma totalCompCount_def (H : Hypergraph V E) :
    H.totalCompCount = H.compCount H.edges := rfl

lemma totalCompCount_le_compCount {H : Hypergraph V E} {A : Finset E} (hA : A ⊆ H.edges) :
    H.totalCompCount ≤ H.compCount A :=
  H.compCount_antitone hA

lemma bipGraph_adj_iff_leviGraph (H : Hypergraph V E) (u w : H.verts ⊕ H.edges) :
    H.bipGraph.Adj u w ↔ H.toMultiHypergraph.leviGraph.Adj u w := by
  cases u with
  | inl v =>
    cases w with
    | inl v' =>
      change False ↔ H.toMultiHypergraph.leviGraph.Adj (Sum.inl v) (Sum.inl v')
      exact (iff_false_intro (H.toMultiHypergraph.not_leviGraph_adj_inl_inl v v')).symm
    | inr e =>
      exact (MultiHypergraph.leviGraph_adj_inl_inr (H := H.toMultiHypergraph) v e).trans
        (H.mem_support_iff e.1 v.1) |>.symm
  | inr e =>
    cases w with
    | inl v =>
      exact (MultiHypergraph.leviGraph_adj_inr_inl (H := H.toMultiHypergraph) e v).trans
        (H.mem_support_iff e.1 v.1) |>.symm
    | inr e' =>
      change False ↔ H.toMultiHypergraph.leviGraph.Adj (Sum.inr e) (Sum.inr e')
      exact (iff_false_intro (H.toMultiHypergraph.not_leviGraph_adj_inr_inr e e')).symm

/-- If every hyperedge `e ∈ A` is nonempty (`1 ≤ d(e)`), the connected components of the
bipartite incidence graph `bipSubGraph H A` correspond bijectively to the connected components of
`(H.toMultiHypergraph.edgeSub (A : Set E))`, so `κ(Bip(H|_A)) = κ_H(A)`. -/
theorem card_connectedComponent_bipSubGraph_eq_compCount {H : Hypergraph V E} {A : Finset E}
    (hA : A ⊆ H.edges) (hne : ∀ e ∈ A, 1 ≤ H.edgeDeg e) :
    Nat.card (H.bipSubGraph A).ConnectedComponent = H.compCount A := by
  classical
  let G := H.toMultiHypergraph.edgeSub (A : Set E)
  have hV_eq : G.vertexSet = (H.verts : Set V) := rfl
  have hE_eq : G.edgeSet = (fun e : E ↦ (H.support e : Set V)) '' (A : Set E) := by
    rw [MultiHypergraph.edgeSub_edgeSet, toMultiHypergraph_edges,
      Set.inter_eq_left.mpr (Finset.coe_subset.mpr hA)]
    rfl
  let repVert : A → H.verts := fun e ↦
    let hv := H.one_le_distinctDeg_of_one_le_edgeDeg (hne e.1 e.2)
    ⟨(Finset.card_pos.mp hv).choose,
      H.support_subset_verts (hA e.2) (Finset.card_pos.mp hv).choose_spec⟩
  have hrep_mem : ∀ e : A, (repVert e : V) ∈ H.support e.1 := fun e ↦
    (Finset.card_pos.mp (H.one_le_distinctDeg_of_one_le_edgeDeg (hne e.1 e.2))).choose_spec
  let rep : H.verts ⊕ A → H.verts := fun | Sum.inl v => v | Sum.inr e => repVert e
  have hadj_reach : ∀ {x y : H.verts ⊕ A}, (H.bipSubGraph A).Adj x y →
      G.VertReachable (rep x).1 (rep y).1 := by
    intro x y hadj
    cases x with
    | inl v =>
      cases y with
      | inl _ => exact False.elim hadj
      | inr e =>
        have heG : (H.support e.1 : Set V) ∈ G.edgeSet := by rw [hE_eq]; exact ⟨e.1, e.2, rfl⟩
        exact _root_.Hypergraph.VertReachable.of_mem_edgeSet heG
          ((H.mem_support_iff e.1 v.1).mpr hadj) (hrep_mem e)
    | inr e =>
      cases y with
      | inl v =>
        have heG : (H.support e.1 : Set V) ∈ G.edgeSet := by rw [hE_eq]; exact ⟨e.1, e.2, rfl⟩
        exact _root_.Hypergraph.VertReachable.of_mem_edgeSet heG
          (hrep_mem e) ((H.mem_support_iff e.1 v.1).mpr hadj)
      | inr _ => exact False.elim hadj
  have hwalk_reach : ∀ {x y : H.verts ⊕ A}, (H.bipSubGraph A).Reachable x y →
      G.VertReachable (rep x).1 (rep y).1 := by
    rintro x y ⟨w⟩
    induction w with
    | nil => exact _root_.Hypergraph.VertReachable.refl (by simp [G])
    | cons h _ ih => exact (hadj_reach h).trans ih
  have hstep : ∀ u v : H.verts, (H.bipSubGraph A).Reachable (Sum.inl u) (Sum.inl v) ↔
      G.VertReachable u.1 v.1 := by
    intro u v
    constructor
    · intro hr; exact hwalk_reach hr
    · rintro ⟨-, -, hrel⟩
      have hgen : ∀ z w : V, Relation.ReflTransGen G.Adj z w →
          ∀ hz : z ∈ H.verts, ∀ hw : w ∈ H.verts,
          (H.bipSubGraph A).Reachable (Sum.inl ⟨z, hz⟩) (Sum.inl ⟨w, hw⟩) := by
        intro z w hr
        induction hr with
        | refl => intro hz hw; exact SimpleGraph.Reachable.refl _
        | @tail a b _ hadj ih =>
          intro hz hb
          rw [_root_.Hypergraph.Adj, hE_eq] at hadj
          obtain ⟨_, ⟨e, heA, rfl⟩, ha, hb'⟩ := hadj
          have haV : a ∈ H.verts := H.support_subset_verts (hA heA) ha
          have hadj1 : (H.bipSubGraph A).Adj (Sum.inl ⟨a, haV⟩) (Sum.inr ⟨e, heA⟩) :=
            (H.mem_support_iff e a).mp ha
          have hadj2 : (H.bipSubGraph A).Adj (Sum.inr ⟨e, heA⟩) (Sum.inl ⟨b, hb⟩) :=
            (H.mem_support_iff e b).mp hb'
          exact (ih hz haV).trans ⟨SimpleGraph.Walk.cons hadj1
            (SimpleGraph.Walk.cons hadj2 SimpleGraph.Walk.nil)⟩
      exact hgen u.1 v.1 hrel u.2 v.2
  let repComp : H.verts ⊕ A → G.components := fun x ↦
    ⟨G.componentOf (rep x).1, G.componentOf_mem_components (by simp [G])⟩
  have hlink : ∀ x : H.verts ⊕ A,
      (H.bipSubGraph A).Reachable x (Sum.inl (rep x)) := fun x ↦ by
    cases x with
    | inl v => exact SimpleGraph.Reachable.refl _
    | inr e =>
      have hadj : (H.bipSubGraph A).Adj (Sum.inr e) (Sum.inl (repVert e)) :=
        (H.mem_support_iff e.1 (repVert e).1).mp (hrep_mem e)
      exact ⟨SimpleGraph.Walk.cons hadj SimpleGraph.Walk.nil⟩
  let φ : (H.bipSubGraph A).ConnectedComponent → G.components :=
    SimpleGraph.ConnectedComponent.lift repComp (by
      intro x y p _
      apply Subtype.ext
      have hxy : (H.bipSubGraph A).Reachable x y := ⟨p⟩
      have hru : (H.bipSubGraph A).Reachable (Sum.inl (rep x)) (Sum.inl (rep y)) :=
        (hlink x).symm.trans (hxy.trans (hlink y))
      exact (G.componentOf_eq_componentOf_iff (by simp [G])).mpr ((hstep (rep x) (rep y)).mp hru))
  have hinj : Function.Injective φ := by
    intro c₁ c₂ h
    induction c₁ using SimpleGraph.ConnectedComponent.ind with | _ x =>
    induction c₂ using SimpleGraph.ConnectedComponent.ind with | _ y =>
    have hcomp : G.componentOf (rep x).1 = G.componentOf (rep y).1 := congrArg Subtype.val h
    have hbip := (hstep (rep x) (rep y)).mpr
      ((G.componentOf_eq_componentOf_iff (by simp [G])).mp hcomp)
    exact SimpleGraph.ConnectedComponent.sound ((hlink x).trans (hbip.trans (hlink y).symm))
  have hsurj : Function.Surjective φ := by
    rintro ⟨C, hC⟩
    obtain ⟨u, hu, rfl⟩ := G.mem_components_iff.mp hC
    rw [hV_eq] at hu
    exact ⟨(H.bipSubGraph A).connectedComponentMk (Sum.inl ⟨u, hu⟩), rfl⟩
  rw [compCount_def, MultiHypergraph.edgeCompCount_def, _root_.Hypergraph.componentCount_def,
    ← Nat.card_coe_set_eq]
  exact Nat.card_congr (Equiv.ofBijective φ ⟨hinj, hsurj⟩)

/-- For a hypergraph whose hyperedges all have `d(e) ≥ 1`, `κ(Bip(H)) = κ(H)`. -/
theorem card_connectedComponent_bipGraph_eq_totalCompCount {H : Hypergraph V E}
    (h : H.HasNonemptyEdges) :
    Nat.card H.bipGraph.ConnectedComponent = H.totalCompCount :=
  H.card_connectedComponent_bipSubGraph_eq_compCount Finset.Subset.rfl h

/-- Hyperedge deletion `H \ e` keeping the vertex set unchanged and removing edge index `e`. -/
noncomputable def deleteEdge (H : Hypergraph V E) (e : E) : Hypergraph V E where
  verts := H.verts
  edges := @Finset.erase E (Classical.decEq E) H.edges e
  inc f := @ite _ (f = e) (Classical.dec _) 0 (H.inc f)
  inc_subset_verts f hf v hv := by
    classical
    change f ∈ H.edges.erase e at hf
    have hne : f ≠ e := (Finset.mem_erase.mp hf).1
    have hfE : f ∈ H.edges := (Finset.mem_erase.mp hf).2
    rw [Subsingleton.elim (Classical.dec (f = e)) inferInstance, ite_eq_right_iff.mpr fun h ↦
      (hne h).elim] at hv
    exact H.inc_subset_verts hfE hv
  inc_eq_zero_of_notMem f hf := by
    classical
    rw [Subsingleton.elim (Classical.dec (f = e)) inferInstance]
    split_ifs with hfe
    · rfl
    · exact H.inc_eq_zero_of_notMem fun h ↦ hf (by
        change f ∈ H.edges.erase e
        exact Finset.mem_erase.mpr ⟨hfe, h⟩)

@[simp] lemma deleteEdge_verts (H : Hypergraph V E) (e : E) :
    (H.deleteEdge e).verts = H.verts := rfl

lemma deleteEdge_edges (H : Hypergraph V E) (e : E) :
    (H.deleteEdge e).edges = @Finset.erase E (Classical.decEq E) H.edges e := rfl

@[simp] lemma mem_deleteEdge_edges_iff {H : Hypergraph V E} {e f : E} :
    f ∈ (H.deleteEdge e).edges ↔ f ≠ e ∧ f ∈ H.edges := by
  classical
  change f ∈ H.edges.erase e ↔ _
  exact Finset.mem_erase

@[simp] lemma deleteEdge_inc_of_ne {H : Hypergraph V E} {e f : E} (hne : f ≠ e) :
    (H.deleteEdge e).inc f = H.inc f := by
  classical
  change @ite _ (f = e) (Classical.dec _) 0 (H.inc f) = H.inc f
  rw [Subsingleton.elim (Classical.dec (f = e)) inferInstance, ite_eq_right_iff.mpr fun h ↦
    (hne h).elim]

@[simp] lemma deleteEdge_edgeDeg_of_ne {H : Hypergraph V E} {e f : E} (hne : f ≠ e) :
    (H.deleteEdge e).edgeDeg f = H.edgeDeg f := by
  simp [edgeDeg, hne]

lemma deleteEdge_order (H : Hypergraph V E) (e : E) :
    (H.deleteEdge e).order = H.order := rfl

lemma deleteEdge_size {H : Hypergraph V E} {e : E} (he : e ∈ H.edges) :
    (H.deleteEdge e).size + 1 = H.size := by
  classical
  rw [size_def, size_def, deleteEdge_edges]
  change (H.edges.erase e).card + 1 = H.edges.card
  exact Finset.card_erase_add_one he

lemma deleteEdge_isUniform {H : Hypergraph V E} {k : ℕ} (h : H.IsUniform k) (e : E) :
    (H.deleteEdge e).IsUniform k := fun f hf ↦ by
  obtain ⟨hne, hfE⟩ := mem_deleteEdge_edges_iff.mp hf
  rw [deleteEdge_edgeDeg_of_ne hne]
  exact h f hfE

lemma deleteEdge_hasDegGtOne {H : Hypergraph V E} (h : H.HasDegGtOne) (e : E) :
    (H.deleteEdge e).HasDegGtOne := fun f hf ↦ by
  obtain ⟨hne, hfE⟩ := mem_deleteEdge_edges_iff.mp hf
  rw [deleteEdge_edgeDeg_of_ne hne]
  exact h f hfE

lemma deleteEdge_hasNonemptyEdges {H : Hypergraph V E} (h : H.HasNonemptyEdges) (e : E) :
    (H.deleteEdge e).HasNonemptyEdges := fun f hf ↦ by
  obtain ⟨hne, hfE⟩ := mem_deleteEdge_edges_iff.mp hf
  rw [deleteEdge_edgeDeg_of_ne hne]
  exact h f hfE

lemma deleteEdge_toMultiHypergraph (H : Hypergraph V E) (e : E) :
    (H.deleteEdge e).toMultiHypergraph = H.toMultiHypergraph.deleteEdge e := by
  apply MultiHypergraph.ext
  · rfl
  · ext f
    simp only [toMultiHypergraph_edges, mem_deleteEdge_edges_iff, MultiHypergraph.deleteEdge_def,
      MultiHypergraph.mem_deleteEdges_edges_iff, Set.mem_singleton_iff]
    tauto
  · ext f v
    by_cases hfe : f = e
    · subst hfe
      have hn : f ∉ (H.deleteEdge f).edges := by simp
      rw [toMultiHypergraph_inc, support_eq_empty_of_notMem hn, MultiHypergraph.deleteEdge_def,
        MultiHypergraph.deleteEdges_inc_of_mem (Set.mem_singleton f)]
    · rw [toMultiHypergraph_inc, MultiHypergraph.deleteEdge_def,
        MultiHypergraph.deleteEdges_inc_of_notMem (Set.mem_singleton_iff.not.mpr hfe)]
      simp [support, hfe]

lemma deleteEdge_compCount {H : Hypergraph V E} {e : E} {A : Finset E} (he : e ∉ A) :
    (H.deleteEdge e).compCount A = H.compCount A := by
  have hsub : (H.toMultiHypergraph.deleteEdge e).edgeSub (A : Set E) =
      H.toMultiHypergraph.edgeSub (A : Set E) := by
    apply _root_.Hypergraph.ext
    · rfl
    · simp only [MultiHypergraph.edgeSub_edgeSet, MultiHypergraph.coe_deleteEdge_edges,
        toMultiHypergraph_edges]
      ext s
      simp only [Set.mem_image, Set.mem_inter_iff, Finset.mem_coe, Set.mem_sdiff,
        Set.mem_singleton_iff]
      refine exists_congr fun f ↦ ?_
      constructor
      · rintro ⟨⟨hfA, hfE, hne⟩, rfl⟩
        refine ⟨⟨hfA, hfE⟩, ?_⟩
        rw [MultiHypergraph.deleteEdge_def,
          MultiHypergraph.deleteEdges_inc_of_notMem (Set.mem_singleton_iff.not.mpr hne)]
      · rintro ⟨⟨hfA, hfE⟩, rfl⟩
        have hne : f ≠ e := fun h ↦ he (h ▸ hfA)
        refine ⟨⟨hfA, hfE, hne⟩, ?_⟩
        rw [MultiHypergraph.deleteEdge_def,
          MultiHypergraph.deleteEdges_inc_of_notMem (Set.mem_singleton_iff.not.mpr hne)]
  simp only [compCount_def, MultiHypergraph.edgeCompCount_def, deleteEdge_toMultiHypergraph, hsub]

/-- Component difference `Δ(e) = κ(H \ e) - κ(H)`. -/
noncomputable def delta (H : Hypergraph V E) (e : E) : ℕ :=
  (H.deleteEdge e).totalCompCount - H.totalCompCount

lemma delta_def (H : Hypergraph V E) (e : E) :
    H.delta e = (H.deleteEdge e).totalCompCount - H.totalCompCount := rfl

lemma totalCompCount_le_deleteEdge_totalCompCount (H : Hypergraph V E) (e : E) :
    H.totalCompCount ≤ (H.deleteEdge e).totalCompCount := by
  have he_not : e ∉ (H.deleteEdge e).edges := by simp
  rw [totalCompCount_def, totalCompCount_def, deleteEdge_compCount he_not]
  exact H.compCount_antitone (fun _ h ↦ (mem_deleteEdge_edges_iff.mp h).2)

lemma delta_add_totalCompCount (H : Hypergraph V E) (e : E) :
    H.delta e + H.totalCompCount = (H.deleteEdge e).totalCompCount :=
  Nat.sub_add_cancel (H.totalCompCount_le_deleteEdge_totalCompCount e)

/-- Vertex-identification quotient relation for contracting hyperedge `e`: identify all vertices
with positive multiplicity in `e`. -/
def contractRel (H : Hypergraph V E) (e : E) (u v : V) : Prop :=
  u = v ∨ (u ∈ H.inc e ∧ v ∈ H.inc e)

lemma contractRel_def (H : Hypergraph V E) (e : E) (u v : V) :
    H.contractRel e u v ↔ u = v ∨ (u ∈ H.inc e ∧ v ∈ H.inc e) := Iff.rfl

private lemma quot_mk_contractRel_eq_iff {H : Hypergraph V E} {e : E} {u v : V} :
    Quot.mk (H.contractRel e) u = Quot.mk (H.contractRel e) v ↔ H.contractRel e u v := by
  constructor
  · intro h
    have heqv := Quot.eq.mp h
    clear h
    induction heqv with
    | rel _ _ hrel => exact hrel
    | refl => exact Or.inl rfl
    | symm _ _ _ ih => rcases ih with rfl | ⟨hu, hv⟩ <;> [exact Or.inl rfl; exact Or.inr ⟨hv, hu⟩]
    | trans _ _ _ _ _ ih₁ ih₂ =>
      rcases ih₁ with rfl | ⟨hu, hv⟩
      · exact ih₂
      · rcases ih₂ with rfl | ⟨_, hw⟩
        · exact Or.inr ⟨hu, hv⟩
        · exact Or.inr ⟨hu, hw⟩
  · exact Quot.sound

/-- Hyperedge contraction `H / e` (`def: del/con`): collapses all vertices in `e` into a single
vertex in `Quot (H.contractRel e)`, removes edge `e`, and maps remaining hyperedges forward via
`Multiset.map` so that every remaining hyperedge keeps its degree `d(f') = d(f)`. -/
noncomputable def contractEdge (H : Hypergraph V E) (e : E) :
    Hypergraph (Quot (H.contractRel e)) E where
  verts := @Finset.image V (Quot (H.contractRel e)) (Classical.decEq _)
    (Quot.mk (H.contractRel e)) H.verts
  edges := @Finset.erase E (Classical.decEq E) H.edges e
  inc f := @ite _ (f = e) (Classical.dec _) 0 ((H.inc f).map (Quot.mk (H.contractRel e)))
  inc_subset_verts f hf z hz := by
    classical
    change f ∈ H.edges.erase e at hf
    have hne : f ≠ e := (Finset.mem_erase.mp hf).1
    have hfE : f ∈ H.edges := (Finset.mem_erase.mp hf).2
    rw [Subsingleton.elim (Classical.dec (f = e)) inferInstance,
      ite_eq_right_iff.mpr fun h ↦ (hne h).elim, Multiset.mem_map] at hz
    obtain ⟨v, hv, rfl⟩ := hz
    change Quot.mk (H.contractRel e) v ∈ @Finset.image V _ (Classical.decEq _) _ H.verts
    rw [Subsingleton.elim (Classical.decEq _) inferInstance]
    exact Finset.mem_image_of_mem _ (H.inc_subset_verts hfE hv)
  inc_eq_zero_of_notMem f hf := by
    classical
    rw [Subsingleton.elim (Classical.dec (f = e)) inferInstance]
    split_ifs with hfe
    · rfl
    · have hfE : f ∉ H.edges := fun h ↦ hf (by
        change f ∈ H.edges.erase e
        exact Finset.mem_erase.mpr ⟨hfe, h⟩)
      rw [H.inc_eq_zero_of_notMem hfE, Multiset.map_zero]

lemma contractEdge_verts (H : Hypergraph V E) (e : E) :
    (H.contractEdge e).verts = @Finset.image V (Quot (H.contractRel e)) (Classical.decEq _)
      (Quot.mk (H.contractRel e)) H.verts := rfl

@[simp] lemma mem_contractEdge_edges_iff {H : Hypergraph V E} {e f : E} :
    f ∈ (H.contractEdge e).edges ↔ f ≠ e ∧ f ∈ H.edges := by
  classical
  change f ∈ H.edges.erase e ↔ _
  exact Finset.mem_erase

@[simp] lemma contractEdge_inc_of_ne {H : Hypergraph V E} {e f : E} (hne : f ≠ e) :
    (H.contractEdge e).inc f = (H.inc f).map (Quot.mk (H.contractRel e)) := by
  classical
  change @ite _ (f = e) (Classical.dec _) 0 _ = _
  rw [Subsingleton.elim (Classical.dec (f = e)) inferInstance,
    ite_eq_right_iff.mpr fun h ↦ (hne h).elim]

@[simp] lemma contractEdge_edgeDeg_of_ne {H : Hypergraph V E} {e f : E} (hne : f ≠ e) :
    (H.contractEdge e).edgeDeg f = H.edgeDeg f := by
  rw [edgeDeg_def, contractEdge_inc_of_ne hne, Multiset.card_map, edgeDeg_def]

lemma contractEdge_size {H : Hypergraph V E} {e : E} (he : e ∈ H.edges) :
    (H.contractEdge e).size + 1 = H.size := by
  classical
  change (H.edges.erase e).card + 1 = H.edges.card
  exact Finset.card_erase_add_one he

lemma contractEdge_isUniform {H : Hypergraph V E} {k : ℕ} (h : H.IsUniform k) (e : E) :
    (H.contractEdge e).IsUniform k := fun f hf ↦ by
  obtain ⟨hne, hfE⟩ := mem_contractEdge_edges_iff.mp hf
  rw [contractEdge_edgeDeg_of_ne hne]
  exact h f hfE

lemma contractEdge_hasDegGtOne {H : Hypergraph V E} (h : H.HasDegGtOne) (e : E) :
    (H.contractEdge e).HasDegGtOne := fun f hf ↦ by
  obtain ⟨hne, hfE⟩ := mem_contractEdge_edges_iff.mp hf
  rw [contractEdge_edgeDeg_of_ne hne]
  exact h f hfE

lemma contractEdge_hasNonemptyEdges {H : Hypergraph V E} (h : H.HasNonemptyEdges) (e : E) :
    (H.contractEdge e).HasNonemptyEdges := fun f hf ↦ by
  obtain ⟨hne, hfE⟩ := mem_contractEdge_edges_iff.mp hf
  rw [contractEdge_edgeDeg_of_ne hne]
  exact h f hfE

lemma contractEdge_toMultiHypergraph (H : Hypergraph V E) (e : E) :
    (H.contractEdge e).toMultiHypergraph =
      ((H.toMultiHypergraph.contract (Quot.mk (H.contractRel e))).deleteEdge e) := by
  classical
  apply MultiHypergraph.ext
  · ext q
    simp only [toMultiHypergraph_verts, contractEdge_verts, MultiHypergraph.deleteEdge_verts,
      MultiHypergraph.contract_verts]
  · ext f
    simp only [toMultiHypergraph_edges, mem_contractEdge_edges_iff, MultiHypergraph.deleteEdge_def,
      MultiHypergraph.mem_deleteEdges_edges_iff, MultiHypergraph.contract_edges,
      Set.mem_singleton_iff, and_comm]
  · ext f q
    by_cases hfe : f = e
    · subst hfe
      have hn : f ∉ (H.contractEdge f).edges := by simp
      rw [toMultiHypergraph_inc, support_eq_empty_of_notMem hn, MultiHypergraph.deleteEdge_def,
        MultiHypergraph.deleteEdges_inc_of_mem (Set.mem_singleton f)]
    · rw [toMultiHypergraph_inc, MultiHypergraph.deleteEdge_def,
        MultiHypergraph.deleteEdges_inc_of_notMem (Set.mem_singleton_iff.not.mpr hfe),
        MultiHypergraph.contract_inc]
      rw [Subsingleton.elim (Classical.decEq (Quot (H.contractRel e))) inferInstance]
      simp only [mem_support_iff, contractEdge_inc_of_ne hfe, Multiset.mem_map, Finset.mem_image]
      constructor <;> rintro ⟨v, hv, rfl⟩
      · exact ⟨v, (H.mem_support_iff f v).mpr hv, rfl⟩
      · exact ⟨v, (H.mem_support_iff f v).mp hv, rfl⟩

/-- Order formula under contraction: `v(H/e) + v(e) = v(H) + 1` whenever `1 ≤ v(e)`. -/
lemma contractEdge_order_add_distinctDeg {H : Hypergraph V E} {e : E} (he : e ∈ H.edges)
    (hne : 1 ≤ H.distinctDeg e) :
    (H.contractEdge e).order + H.distinctDeg e = H.order + 1 := by
  classical
  have himg_vert : ((H.contractEdge e).verts : Set (Quot (H.contractRel e))) =
      Quot.mk (H.contractRel e) '' (H.verts : Set V) := by
    ext q
    simp only [contractEdge_verts, Finset.coe_image, Set.mem_image, Finset.mem_coe]
  let π := Quot.mk (H.contractRel e)
  have hsupp_ne : (H.support e).Nonempty := Finset.card_pos.mp hne
  obtain ⟨v₀, hv₀⟩ := hsupp_ne
  have hv₀_inc : v₀ ∈ H.inc e := (H.mem_support_iff e v₀).mp hv₀
  have himg : π '' (H.verts : Set V) =
      insert (π v₀) (π '' ((H.verts : Set V) \ (H.support e : Set V))) := by
    ext z
    simp only [Set.mem_image, Set.mem_insert_iff, Set.mem_sdiff, Finset.mem_coe]
    constructor
    · rintro ⟨v, hv, rfl⟩
      by_cases hve : v ∈ H.support e
      · exact Or.inl (Quot.sound (Or.inr ⟨(H.mem_support_iff e v).mp hve, hv₀_inc⟩))
      · exact Or.inr ⟨v, ⟨hv, hve⟩, rfl⟩
    · rintro (rfl | ⟨v, ⟨hv, _⟩, rfl⟩)
      · exact ⟨v₀, H.support_subset_verts he hv₀, rfl⟩
      · exact ⟨v, hv, rfl⟩
  have hnotMem : π v₀ ∉ π '' ((H.verts : Set V) \ (H.support e : Set V)) := by
    rintro ⟨v, ⟨_, hve⟩, h⟩
    rcases quot_mk_contractRel_eq_iff.mp h with rfl | ⟨hve', _⟩
    · exact hve hv₀
    · exact hve ((H.mem_support_iff e v).mpr hve')
  have hinj : Set.InjOn π ((H.verts : Set V) \ (H.support e : Set V)) := by
    rintro u ⟨_, hu⟩ v _ h
    rcases quot_mk_contractRel_eq_iff.mp h with rfl | ⟨hu', _⟩
    · rfl
    · exact (hu ((H.mem_support_iff e u).mpr hu')).elim
  have hsub : (H.support e : Set V) ⊆ (H.verts : Set V) :=
    Finset.coe_subset.mpr (H.support_subset_verts he)
  have hcard_diff :
      ((H.verts : Set V) \ (H.support e : Set V)).ncard + (H.support e : Set V).ncard =
        (H.verts : Set V).ncard := by
    rw [Set.ncard_sdiff hsub, Nat.sub_add_cancel (Set.ncard_le_ncard hsub H.verts.finite_toSet)]
  rw [order_def, order_def, distinctDeg_def, ← Set.ncard_coe_finset, ← Set.ncard_coe_finset,
    ← Set.ncard_coe_finset, himg_vert, himg, Set.ncard_insert_of_notMem hnotMem
      ((H.verts.finite_toSet.subset Set.sdiff_subset).image π), hinj.ncard_image]
  omega

/-- Component count under contraction: `κ((H/e)|_A) = κ_H(A ∪ {e})` for `e ∉ A`. -/
lemma contractEdge_compCount {H : Hypergraph V E} {e : E} {A : Finset E} (he : e ∉ A) :
    (H.contractEdge e).compCount A =
      H.toMultiHypergraph.edgeCompCount (insert e (A : Set E)) := by
  classical
  let φ : Quot (H.contractRel e) → Quot (H.toMultiHypergraph.contractRel e) :=
    Quot.lift (Quot.mk _) fun a b hab ↦
      Quot.sound (by
        rcases hab with rfl | ⟨ha, hb⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨(H.mem_support_iff e a).mpr ha, (H.mem_support_iff e b).mpr hb⟩)
  let ψ : Quot (H.toMultiHypergraph.contractRel e) → Quot (H.contractRel e) :=
    Quot.lift (Quot.mk _) fun a b hab ↦
      Quot.sound (by
        rcases hab with rfl | ⟨ha, hb⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨(H.mem_support_iff e a).mp ha, (H.mem_support_iff e b).mp hb⟩)
  have hφ_inj : Function.Injective φ := fun x y hxy ↦ by
    induction x using Quot.inductionOn with | _ a =>
    induction y using Quot.inductionOn with | _ b =>
    simpa [φ, ψ] using congrArg ψ hxy
  have himg_eq : (H.contractEdge e).toMultiHypergraph.contract φ =
      H.toMultiHypergraph.contractEdge e := by
    apply MultiHypergraph.ext
    · ext q
      simp only [MultiHypergraph.contract_verts, MultiHypergraph.contractEdge_verts,
        contractEdge_toMultiHypergraph, MultiHypergraph.deleteEdge_verts]
      rw [Subsingleton.elim
        (Classical.decEq (Quot (H.toMultiHypergraph.contractRel e))) inferInstance]
      simp only [Finset.mem_image]
      constructor
      · rintro ⟨_, ⟨v, hv, rfl⟩, rfl⟩; exact ⟨v, hv, rfl⟩
      · rintro ⟨v, hv, rfl⟩; exact ⟨Quot.mk _ v, ⟨v, hv, rfl⟩, rfl⟩
    · ext f
      simp only [MultiHypergraph.contract_edges, MultiHypergraph.contractEdge_def,
        MultiHypergraph.deleteEdge_def, MultiHypergraph.mem_deleteEdges_edges_iff,
        Set.mem_singleton_iff, contractEdge_toMultiHypergraph, toMultiHypergraph_edges]
    · ext f q
      by_cases hfe : f = e
      · subst hfe
        have hn : f ∉ (H.contractEdge f).edges := by simp
        rw [MultiHypergraph.contract_inc, MultiHypergraph.contractEdge_def,
          MultiHypergraph.deleteEdge_def,
          MultiHypergraph.deleteEdges_inc_of_mem (Set.mem_singleton f),
          toMultiHypergraph_inc, support_eq_empty_of_notMem hn, Finset.image_empty]
      · rw [MultiHypergraph.contract_inc, MultiHypergraph.contractEdge_def,
          MultiHypergraph.deleteEdge_def,
          MultiHypergraph.deleteEdges_inc_of_notMem (Set.mem_singleton_iff.not.mpr hfe),
          MultiHypergraph.contract_inc]
        rw [Subsingleton.elim
          (Classical.decEq (Quot (H.toMultiHypergraph.contractRel e))) inferInstance]
        simp only [Finset.mem_image, toMultiHypergraph_inc, mem_support_iff,
          contractEdge_inc_of_ne hfe, Multiset.mem_map]
        constructor
        · rintro ⟨_, ⟨v, hv, rfl⟩, rfl⟩; exact ⟨v, hv, rfl⟩
        · rintro ⟨v, hv, rfl⟩; exact ⟨Quot.mk _ v, ⟨v, hv, rfl⟩, rfl⟩
  have hpoly_iso : (H.contractEdge e).toMultiHypergraph.toPolymatroid =
      (H.toMultiHypergraph.contractEdge e).toPolymatroid := by
    rw [← himg_eq, MultiHypergraph.contract_toPolymatroid_of_injOn hφ_inj.injOn]
  have hpoly : (H.contractEdge e).toMultiHypergraph.toPolymatroid =
      H.toMultiHypergraph.toPolymatroid.contract {e} := by
    rw [hpoly_iso, MultiHypergraph.contractEdge_toPolymatroid]
  have hrk := congrArg (fun P : Polymatroid E ↦ P.rk (A : Set E)) hpoly
  rw [MultiHypergraph.toPolymatroid_rk, Polymatroid.contract_rk,
    MultiHypergraph.toPolymatroid_rk, MultiHypergraph.toPolymatroid_rk,
    toMultiHypergraph_verts] at hrk
  have hcard_c : (H.contractEdge e).order + H.toMultiHypergraph.toPolymatroid.rk {e} =
      H.order := by
    by_cases heE : e ∈ H.edges
    · rcases (H.support e).eq_empty_or_nonempty with h0 | hne
      · have hrk0 : H.toMultiHypergraph.toPolymatroid.rk {e} = 0 := by
          rw [MultiHypergraph.toPolymatroid_rk_singleton_of_mem (by simpa using heE),
            toMultiHypergraph_inc, h0, Finset.card_empty]
        have hinj : Function.Injective (Quot.mk (H.contractRel e)) := by
          intro u v huv
          rcases quot_mk_contractRel_eq_iff.mp huv with rfl | ⟨ha, _⟩
          · rfl
          · have : u ∈ H.support e := (H.mem_support_iff e u).mpr ha
            rw [h0] at this
            exact (Finset.notMem_empty _ this).elim
        have hverts_eq : (H.contractEdge e).order = H.order := by
          rw [order_def, order_def, contractEdge_verts,
            Subsingleton.elim (Classical.decEq _) inferInstance,
            Finset.card_image_of_injective _ hinj]
        omega
      · have hpos : 1 ≤ H.distinctDeg e := Finset.card_pos.mpr hne
        have hcardH := contractEdge_order_add_distinctDeg heE hpos
        have hrk_e : H.toMultiHypergraph.toPolymatroid.rk {e} + 1 = H.distinctDeg e :=
          MultiHypergraph.toPolymatroid_rk_singleton_add_one (by simpa using heE) hne
        omega
    · have h0 : H.inc e = 0 := H.inc_eq_zero_of_notMem heE
      have hrk0 : H.toMultiHypergraph.toPolymatroid.rk {e} = 0 :=
        H.toMultiHypergraph.toPolymatroid.rk_singleton_eq_zero_of_notMem (by simpa using heE)
      have hinj : Function.Injective (Quot.mk (H.contractRel e)) := by
        intro u v huv
        rcases quot_mk_contractRel_eq_iff.mp huv with rfl | ⟨ha, _⟩
        · rfl
        · rw [h0] at ha; exact (Multiset.notMem_zero _ ha).elim
      have hverts_eq : (H.contractEdge e).order = H.order := by
        rw [order_def, order_def, contractEdge_verts,
          Subsingleton.elim (Classical.decEq _) inferInstance,
          Finset.card_image_of_injective _ hinj]
      omega
  have hl1 : (H.contractEdge e).compCount A ≤ (H.contractEdge e).order :=
    (H.contractEdge e).compCount_le_order A
  have hl2 : H.toMultiHypergraph.edgeCompCount (insert e (A : Set E)) ≤ H.order :=
    H.toMultiHypergraph.edgeCompCount_le_card_verts (insert e (A : Set E))
  have hmono : H.toMultiHypergraph.toPolymatroid.rk {e} ≤
      H.toMultiHypergraph.toPolymatroid.rk ((A : Set E) ∪ {e}) :=
    H.toMultiHypergraph.toPolymatroid.rk_mono Set.subset_union_right
  rw [MultiHypergraph.toPolymatroid_rk, toMultiHypergraph_verts, ← order_def] at hmono
  have hrk_e_eq : H.toMultiHypergraph.toPolymatroid.rk {e} =
      H.order - H.toMultiHypergraph.edgeCompCount {e} := by
    rw [MultiHypergraph.toPolymatroid_rk, toMultiHypergraph_verts, order_def]
  have h_e_le : H.toMultiHypergraph.edgeCompCount {e} ≤ H.order :=
    H.toMultiHypergraph.edgeCompCount_le_card_verts {e}
  have h_anti : H.toMultiHypergraph.edgeCompCount (insert e (A : Set E)) ≤
      H.toMultiHypergraph.edgeCompCount {e} :=
    H.toMultiHypergraph.edgeCompCount_antitone (Set.singleton_subset_iff.mpr (Set.mem_insert _ _))
  rw [toMultiHypergraph_verts, ← order_def, ← order_def, ← compCount_def] at hrk
  rw [Set.union_comm, ← Set.insert_eq] at hrk hmono
  rw [hrk_e_eq] at hcard_c
  omega

/-- Contracting an active hyperedge `e ∈ E(H)` preserves total component count:
`κ(H / e) = κ(H)`. -/
lemma contractEdge_totalCompCount {H : Hypergraph V E} {e : E} (he : e ∈ H.edges) :
    (H.contractEdge e).totalCompCount = H.totalCompCount := by
  classical
  rw [totalCompCount_def, totalCompCount_def,
    contractEdge_compCount (A := (H.contractEdge e).edges), compCount_def]
  · congr 1
    ext f
    simp only [Set.mem_insert_iff, Finset.mem_coe, mem_contractEdge_edges_iff]
    constructor
    · rintro (rfl | ⟨_, hf⟩) <;> [exact he; exact hf]
    · intro hf
      by_cases hfe : f = e
      · exact Or.inl hfe
      · exact Or.inr ⟨hfe, hf⟩
  · simp

end Basic

/-! ### 2. Disjoint Union and One-Vertex Join -/

section SumAndJoin

variable {V₁ E₁ V₂ E₂ : Type*}

/-- Disjoint union `H₁ ⊔ H₂` of two hypergraphs `H₁ : Hypergraph V₁ E₁` and
`H₂ : Hypergraph V₂ E₂` on sum ambient types `V₁ ⊕ V₂` and `E₁ ⊕ E₂`. -/
def disjointUnion (H₁ : Hypergraph V₁ E₁) (H₂ : Hypergraph V₂ E₂) :
    Hypergraph (V₁ ⊕ V₂) (E₁ ⊕ E₂) where
  verts := H₁.verts.disjSum H₂.verts
  edges := H₁.edges.disjSum H₂.edges
  inc
    | Sum.inl e => H₁.inc e |>.map Sum.inl
    | Sum.inr e => H₂.inc e |>.map Sum.inr
  inc_subset_verts e he v hv := by
    cases e with
    | inl e₁ =>
      simp only [Finset.mem_disjSum, Multiset.mem_map] at he hv ⊢
      rcases hv with ⟨v₁, hv₁, rfl⟩
      exact Or.inl ⟨v₁, H₁.inc_subset_verts (by simpa using he) hv₁, rfl⟩
    | inr e₂ =>
      simp only [Finset.mem_disjSum, Multiset.mem_map] at he hv ⊢
      rcases hv with ⟨v₂, hv₂, rfl⟩
      exact Or.inr ⟨v₂, H₂.inc_subset_verts (by simpa using he) hv₂, rfl⟩
  inc_eq_zero_of_notMem e he := by
    cases e with
    | inl e₁ =>
      have hn : e₁ ∉ H₁.edges := fun h ↦ he (Finset.mem_disjSum.mpr (Or.inl ⟨e₁, h, rfl⟩))
      simp [H₁.inc_eq_zero_of_notMem hn]
    | inr e₂ =>
      have hn : e₂ ∉ H₂.edges := fun h ↦ he (Finset.mem_disjSum.mpr (Or.inr ⟨e₂, h, rfl⟩))
      simp [H₂.inc_eq_zero_of_notMem hn]

@[simp] lemma disjointUnion_verts (H₁ : Hypergraph V₁ E₁) (H₂ : Hypergraph V₂ E₂) :
    (H₁.disjointUnion H₂).verts = H₁.verts.disjSum H₂.verts := rfl

@[simp] lemma disjointUnion_edges (H₁ : Hypergraph V₁ E₁) (H₂ : Hypergraph V₂ E₂) :
    (H₁.disjointUnion H₂).edges = H₁.edges.disjSum H₂.edges := rfl

@[simp] lemma disjointUnion_order (H₁ : Hypergraph V₁ E₁) (H₂ : Hypergraph V₂ E₂) :
    (H₁.disjointUnion H₂).order = H₁.order + H₂.order := by
  simp [order, Finset.card_disjSum]

@[simp] lemma disjointUnion_size (H₁ : Hypergraph V₁ E₁) (H₂ : Hypergraph V₂ E₂) :
    (H₁.disjointUnion H₂).size = H₁.size + H₂.size := by
  simp [size, Finset.card_disjSum]

@[simp] lemma disjointUnion_edgeDeg_inl (H₁ : Hypergraph V₁ E₁) (H₂ : Hypergraph V₂ E₂) (e : E₁) :
    (H₁.disjointUnion H₂).edgeDeg (Sum.inl e) = H₁.edgeDeg e := by
  simp [edgeDeg, disjointUnion]

@[simp] lemma disjointUnion_edgeDeg_inr (H₁ : Hypergraph V₁ E₁) (H₂ : Hypergraph V₂ E₂) (e : E₂) :
    (H₁.disjointUnion H₂).edgeDeg (Sum.inr e) = H₂.edgeDeg e := by
  simp [edgeDeg, disjointUnion]

lemma disjointUnion_hasNonemptyEdges {H₁ : Hypergraph V₁ E₁} {H₂ : Hypergraph V₂ E₂}
    (h₁ : H₁.HasNonemptyEdges) (h₂ : H₂.HasNonemptyEdges) :
    (H₁.disjointUnion H₂).HasNonemptyEdges := fun e he ↦ by
  cases e with
  | inl e₁ => simpa using h₁ e₁ (by simpa using he)
  | inr e₂ => simpa using h₂ e₂ (by simpa using he)

lemma disjointUnion_isUniform {H₁ : Hypergraph V₁ E₁} {H₂ : Hypergraph V₂ E₂} {k : ℕ}
    (h₁ : H₁.IsUniform k) (h₂ : H₂.IsUniform k) :
    (H₁.disjointUnion H₂).IsUniform k := fun e he ↦ by
  cases e with
  | inl e₁ => simpa using h₁ e₁ (by simpa using he)
  | inr e₂ => simpa using h₂ e₂ (by simpa using he)

/-- Splitting a subset `A ⊆ (H₁.disjointUnion H₂).edges` into its left and right pieces. -/
noncomputable def splitEdges (A : Finset (E₁ ⊕ E₂)) : Finset E₁ × Finset E₂ :=
  (A.preimage Sum.inl Sum.inl_injective.injOn, A.preimage Sum.inr Sum.inr_injective.injOn)

lemma disjSum_splitEdges (A : Finset (E₁ ⊕ E₂)) :
    (splitEdges A).1.disjSum (splitEdges A).2 = A := by
  ext e; cases e with | inl e₁ => simp [splitEdges] | inr e₂ => simp [splitEdges]

lemma splitEdges_disjSum (A₁ : Finset E₁) (A₂ : Finset E₂) :
    splitEdges (A₁.disjSum A₂) = (A₁, A₂) := by
  ext e <;> simp [splitEdges]

lemma disjointUnion_subDeg (H₁ : Hypergraph V₁ E₁) (H₂ : Hypergraph V₂ E₂)
    (A₁ : Finset E₁) (A₂ : Finset E₂) :
    (H₁.disjointUnion H₂).subDeg (A₁.disjSum A₂) = H₁.subDeg A₁ + H₂.subDeg A₂ := by
  simp [subDeg, Finset.sum_disjSum]

private lemma vertReachable_disjointUnion_inl_iff (H₁ : Hypergraph V₁ E₁) (H₂ : Hypergraph V₂ E₂)
    (A₁ : Finset E₁) (A₂ : Finset E₂) {u v : V₁} :
    ((H₁.disjointUnion H₂).toMultiHypergraph.edgeSub
        (A₁.disjSum A₂ : Set (E₁ ⊕ E₂))).VertReachable (Sum.inl u) (Sum.inl v) ↔
      (H₁.toMultiHypergraph.edgeSub (A₁ : Set E₁)).VertReachable u v := by
  let G := (H₁.disjointUnion H₂).toMultiHypergraph.edgeSub (A₁.disjSum A₂ : Set (E₁ ⊕ E₂))
  let G₁ := H₁.toMultiHypergraph.edgeSub (A₁ : Set E₁)
  have hE_G : G.edgeSet =
      (fun e : E₁ ⊕ E₂ ↦ (((H₁.disjointUnion H₂).support e : Set (V₁ ⊕ V₂)))) ''
        ((A₁.disjSum A₂ : Set (E₁ ⊕ E₂)) ∩ ((H₁.disjointUnion H₂).edges : Set (E₁ ⊕ E₂))) := by
    rw [MultiHypergraph.edgeSub_edgeSet]; rfl
  have hE_G₁ : G₁.edgeSet =
      (fun e : E₁ ↦ (H₁.support e : Set V₁)) '' ((A₁ : Set E₁) ∩ (H₁.edges : Set E₁)) := by
    rw [MultiHypergraph.edgeSub_edgeSet]; rfl
  constructor
  · rintro ⟨hu, hv, hrel⟩
    have hback : ∀ {a b : V₁ ⊕ V₂}, Relation.ReflTransGen G.Adj a b →
        ∀ u₀ : V₁, a = Sum.inl u₀ → u₀ ∈ G₁.vertexSet →
        ∃ v₀ : V₁, b = Sum.inl v₀ ∧ G₁.VertReachable u₀ v₀ := by
      intro a b hrel
      induction hrel with
      | refl => exact fun u₀ ha hu₀ ↦ ⟨u₀, ha, _root_.Hypergraph.VertReachable.refl hu₀⟩
      | @tail x y _ hadj ih =>
        intro u₀ ha hu₀
        obtain ⟨x₀, rfl, hux⟩ := ih u₀ ha hu₀
        rw [_root_.Hypergraph.Adj, hE_G] at hadj
        obtain ⟨_, ⟨e, he, rfl⟩, hx, hy⟩ := hadj
        cases e with
        | inr e₂ =>
          simp only [Finset.mem_coe, mem_support_iff, disjointUnion, Multiset.mem_map] at hx
          rcases hx with ⟨_, _, hcon⟩; cases hcon
        | inl e₁ =>
          rcases he with ⟨heA, heE⟩
          rw [Finset.mem_coe, Finset.mem_disjSum] at heA
          rw [Finset.mem_coe, disjointUnion_edges, Finset.mem_disjSum] at heE
          rcases heA with ⟨a₁, ha₁, ha₁eq⟩ | ⟨_, _, hcon⟩
          · injection ha₁eq with h_e1; subst h_e1
            rcases heE with ⟨b₁, hb₁, hb₁eq⟩ | ⟨_, _, hcon⟩
            · injection hb₁eq with h_b1; subst h_b1
              simp only [Finset.mem_coe, mem_support_iff, disjointUnion, Multiset.mem_map,
                Sum.inl.injEq, exists_eq_right] at hx hy
              obtain ⟨y₀, hy₀, rfl⟩ := hy
              have he₁G : (H₁.support b₁ : Set V₁) ∈ G₁.edgeSet := by
                rw [hE_G₁]; exact ⟨b₁, ⟨ha₁, hb₁⟩, rfl⟩
              refine ⟨y₀, rfl, hux.trans (_root_.Hypergraph.VertReachable.of_mem_edgeSet he₁G
                ((H₁.mem_support_iff b₁ x₀).mpr hx) ((H₁.mem_support_iff b₁ y₀).mpr hy₀))⟩
            · cases hcon
          · cases hcon
    obtain ⟨v₀, hv₀, hr⟩ := hback hrel u rfl (by simpa [G, G₁] using hu)
    injection hv₀ with hvv; exact hvv ▸ hr
  · rintro ⟨hu, hv, hrel⟩
    refine ⟨by simpa [G, G₁] using hu, by simpa [G, G₁] using hv, ?_⟩
    clear hv
    induction hrel with
    | refl => exact .refl
    | @tail x y _ hadj ih =>
      rw [_root_.Hypergraph.Adj, hE_G₁] at hadj
      obtain ⟨_, ⟨e₁, ⟨he₁A, he₁E⟩, rfl⟩, hx, hy⟩ := hadj
      have heG : ((H₁.disjointUnion H₂).support (Sum.inl e₁) : Set (V₁ ⊕ V₂)) ∈ G.edgeSet := by
        rw [hE_G]; exact ⟨Sum.inl e₁, ⟨by simpa using he₁A, by simpa using he₁E⟩, rfl⟩
      have hx' :
          Sum.inl x ∈ ((H₁.disjointUnion H₂).support (Sum.inl e₁) : Set (V₁ ⊕ V₂)) := by
        simpa [disjointUnion] using (H₁.mem_support_iff e₁ x).mp hx
      have hy' :
          Sum.inl y ∈ ((H₁.disjointUnion H₂).support (Sum.inl e₁) : Set (V₁ ⊕ V₂)) := by
        simpa [disjointUnion] using (H₁.mem_support_iff e₁ y).mp hy
      exact ih.tail ⟨_, heG, hx', hy'⟩

private lemma vertReachable_disjointUnion_inr_iff (H₁ : Hypergraph V₁ E₁) (H₂ : Hypergraph V₂ E₂)
    (A₁ : Finset E₁) (A₂ : Finset E₂) {u v : V₂} :
    ((H₁.disjointUnion H₂).toMultiHypergraph.edgeSub
        (A₁.disjSum A₂ : Set (E₁ ⊕ E₂))).VertReachable (Sum.inr u) (Sum.inr v) ↔
      (H₂.toMultiHypergraph.edgeSub (A₂ : Set E₂)).VertReachable u v := by
  let G := (H₁.disjointUnion H₂).toMultiHypergraph.edgeSub (A₁.disjSum A₂ : Set (E₁ ⊕ E₂))
  let G₂ := H₂.toMultiHypergraph.edgeSub (A₂ : Set E₂)
  have hE_G : G.edgeSet =
      (fun e : E₁ ⊕ E₂ ↦ (((H₁.disjointUnion H₂).support e : Set (V₁ ⊕ V₂)))) ''
        ((A₁.disjSum A₂ : Set (E₁ ⊕ E₂)) ∩ ((H₁.disjointUnion H₂).edges : Set (E₁ ⊕ E₂))) := by
    rw [MultiHypergraph.edgeSub_edgeSet]; rfl
  have hE_G₂ : G₂.edgeSet =
      (fun e : E₂ ↦ (H₂.support e : Set V₂)) '' ((A₂ : Set E₂) ∩ (H₂.edges : Set E₂)) := by
    rw [MultiHypergraph.edgeSub_edgeSet]; rfl
  constructor
  · rintro ⟨hu, hv, hrel⟩
    have hback : ∀ {a b : V₁ ⊕ V₂}, Relation.ReflTransGen G.Adj a b →
        ∀ u₀ : V₂, a = Sum.inr u₀ → u₀ ∈ G₂.vertexSet →
        ∃ v₀ : V₂, b = Sum.inr v₀ ∧ G₂.VertReachable u₀ v₀ := by
      intro a b hrel
      induction hrel with
      | refl => exact fun u₀ ha hu₀ ↦ ⟨u₀, ha, _root_.Hypergraph.VertReachable.refl hu₀⟩
      | @tail x y _ hadj ih =>
        intro u₀ ha hu₀
        obtain ⟨x₀, rfl, hux⟩ := ih u₀ ha hu₀
        rw [_root_.Hypergraph.Adj, hE_G] at hadj
        obtain ⟨_, ⟨e, he, rfl⟩, hx, hy⟩ := hadj
        cases e with
        | inl e₁ =>
          simp only [Finset.mem_coe, mem_support_iff, disjointUnion, Multiset.mem_map] at hx
          rcases hx with ⟨_, _, hcon⟩; cases hcon
        | inr e₂ =>
          rcases he with ⟨heA, heE⟩
          rw [Finset.mem_coe, Finset.mem_disjSum] at heA
          rw [Finset.mem_coe, disjointUnion_edges, Finset.mem_disjSum] at heE
          rcases heA with ⟨_, _, hcon⟩ | ⟨a₂, ha₂, ha₂eq⟩
          · cases hcon
          · injection ha₂eq with h_e2; subst h_e2
            rcases heE with ⟨_, _, hcon⟩ | ⟨b₂, hb₂, hb₂eq⟩
            · cases hcon
            · injection hb₂eq with h_b2; subst h_b2
              simp only [Finset.mem_coe, mem_support_iff, disjointUnion, Multiset.mem_map,
                Sum.inr.injEq, exists_eq_right] at hx hy
              obtain ⟨y₀, hy₀, rfl⟩ := hy
              have he₂G : (H₂.support b₂ : Set V₂) ∈ G₂.edgeSet := by
                rw [hE_G₂]; exact ⟨b₂, ⟨ha₂, hb₂⟩, rfl⟩
              refine ⟨y₀, rfl, hux.trans (_root_.Hypergraph.VertReachable.of_mem_edgeSet he₂G
                ((H₂.mem_support_iff b₂ x₀).mpr hx) ((H₂.mem_support_iff b₂ y₀).mpr hy₀))⟩
    obtain ⟨v₀, hv₀, hr⟩ := hback hrel u rfl (by simpa [G, G₂] using hu)
    injection hv₀ with hvv; exact hvv ▸ hr
  · rintro ⟨hu, hv, hrel⟩
    refine ⟨by simpa [G, G₂] using hu, by simpa [G, G₂] using hv, ?_⟩
    clear hv
    induction hrel with
    | refl => exact .refl
    | @tail x y _ hadj ih =>
      rw [_root_.Hypergraph.Adj, hE_G₂] at hadj
      obtain ⟨_, ⟨e₂, ⟨he₂A, he₂E⟩, rfl⟩, hx, hy⟩ := hadj
      have heG : ((H₁.disjointUnion H₂).support (Sum.inr e₂) : Set (V₁ ⊕ V₂)) ∈ G.edgeSet := by
        rw [hE_G]; exact ⟨Sum.inr e₂, ⟨by simpa using he₂A, by simpa using he₂E⟩, rfl⟩
      have hx' :
          Sum.inr x ∈ ((H₁.disjointUnion H₂).support (Sum.inr e₂) : Set (V₁ ⊕ V₂)) := by
        simpa [disjointUnion] using (H₂.mem_support_iff e₂ x).mp hx
      have hy' :
          Sum.inr y ∈ ((H₁.disjointUnion H₂).support (Sum.inr e₂) : Set (V₁ ⊕ V₂)) := by
        simpa [disjointUnion] using (H₂.mem_support_iff e₂ y).mp hy
      exact ih.tail ⟨_, heG, hx', hy'⟩

private lemma not_vertReachable_disjointUnion_inl_inr (H₁ : Hypergraph V₁ E₁)
    (H₂ : Hypergraph V₂ E₂) (A₁ : Finset E₁) (A₂ : Finset E₂) (u : V₁) (v : V₂) :
    ¬ ((H₁.disjointUnion H₂).toMultiHypergraph.edgeSub
        (A₁.disjSum A₂ : Set (E₁ ⊕ E₂))).VertReachable (Sum.inl u) (Sum.inr v) := by
  let G := (H₁.disjointUnion H₂).toMultiHypergraph.edgeSub (A₁.disjSum A₂ : Set (E₁ ⊕ E₂))
  have hE_G : G.edgeSet =
      (fun e : E₁ ⊕ E₂ ↦ (((H₁.disjointUnion H₂).support e : Set (V₁ ⊕ V₂)))) ''
        ((A₁.disjSum A₂ : Set (E₁ ⊕ E₂)) ∩ ((H₁.disjointUnion H₂).edges : Set (E₁ ⊕ E₂))) := by
    rw [MultiHypergraph.edgeSub_edgeSet]; rfl
  rintro ⟨-, -, hrel⟩
  have hsame : ∀ {a b : V₁ ⊕ V₂}, Relation.ReflTransGen G.Adj a b →
      (∃ u₀, a = Sum.inl u₀) → ∃ w₀, b = Sum.inl w₀ := by
    intro a b hrel
    induction hrel with
    | refl => exact id
    | @tail x y _ hadj ih =>
      intro ha; obtain ⟨x₀, rfl⟩ := ih ha
      rw [_root_.Hypergraph.Adj, hE_G] at hadj
      obtain ⟨_, ⟨e, _, rfl⟩, hx, hy⟩ := hadj
      cases e with
      | inl e₁ =>
        simp only [Finset.mem_coe, mem_support_iff, disjointUnion, Multiset.mem_map] at hy
        obtain ⟨y₀, _, rfl⟩ := hy; exact ⟨y₀, rfl⟩
      | inr e₂ =>
        simp only [Finset.mem_coe, mem_support_iff, disjointUnion, Multiset.mem_map] at hx
        rcases hx with ⟨_, _, hcon⟩; cases hcon
  obtain ⟨w₀, hw₀⟩ := hsame hrel ⟨u, rfl⟩; cases hw₀

lemma disjointUnion_compCount (H₁ : Hypergraph V₁ E₁) (H₂ : Hypergraph V₂ E₂)
    (A₁ : Finset E₁) (A₂ : Finset E₂) :
    (H₁.disjointUnion H₂).compCount (A₁.disjSum A₂) = H₁.compCount A₁ + H₂.compCount A₂ := by
  classical
  let G := (H₁.disjointUnion H₂).toMultiHypergraph.edgeSub (A₁.disjSum A₂ : Set (E₁ ⊕ E₂))
  let G₁ := H₁.toMultiHypergraph.edgeSub (A₁ : Set E₁)
  let G₂ := H₂.toMultiHypergraph.edgeSub (A₂ : Set E₂)
  let mapL : Set V₁ → Set (V₁ ⊕ V₂) := fun C ↦ Sum.inl '' C
  let mapR : Set V₂ → Set (V₁ ⊕ V₂) := fun C ↦ Sum.inr '' C
  have hL : ∀ u : V₁, mapL (G₁.componentOf u) = G.componentOf (Sum.inl u) := fun u ↦ by
    ext y; cases y with
    | inl v =>
      simp only [mapL, Set.mem_image, Sum.inl.injEq, exists_eq_right,
        _root_.Hypergraph.mem_componentOf_iff]
      exact (vertReachable_disjointUnion_inl_iff H₁ H₂ A₁ A₂).symm
    | inr v =>
      simp only [mapL, Set.mem_image, reduceCtorEq, and_false, exists_false,
        _root_.Hypergraph.mem_componentOf_iff]
      exact ⟨False.elim, fun h ↦ not_vertReachable_disjointUnion_inl_inr H₁ H₂ A₁ A₂ u v h⟩
  have hR : ∀ u : V₂, mapR (G₂.componentOf u) = G.componentOf (Sum.inr u) := fun u ↦ by
    ext y; cases y with
    | inl v =>
      simp only [mapR, Set.mem_image, reduceCtorEq, and_false, exists_false,
        _root_.Hypergraph.mem_componentOf_iff]
      exact ⟨False.elim, fun h ↦ not_vertReachable_disjointUnion_inl_inr H₁ H₂ A₁ A₂ v u h.symm⟩
    | inr v =>
      simp only [mapR, Set.mem_image, Sum.inr.injEq, exists_eq_right,
        _root_.Hypergraph.mem_componentOf_iff]
      exact (vertReachable_disjointUnion_inr_iff H₁ H₂ A₁ A₂).symm
  have hcomp_eq : G.components = (mapL '' G₁.components) ∪ (mapR '' G₂.components) := by
    ext D
    simp only [_root_.Hypergraph.mem_components_iff, Set.mem_union, Set.mem_image]
    constructor
    · rintro ⟨x, hx, rfl⟩
      cases x with
      | inl u => exact Or.inl ⟨G₁.componentOf u, ⟨u, by simpa [G, G₁] using hx, rfl⟩, hL u⟩
      | inr u => exact Or.inr ⟨G₂.componentOf u, ⟨u, by simpa [G, G₂] using hx, rfl⟩, hR u⟩
    · rintro (⟨_, ⟨u, hu, rfl⟩, rfl⟩ | ⟨_, ⟨u, hu, rfl⟩, rfl⟩)
      · exact ⟨Sum.inl u, by simpa [G, G₁] using hu, (hL u).symm⟩
      · exact ⟨Sum.inr u, by simpa [G, G₂] using hu, (hR u).symm⟩
  have hfin1 : G₁.components.Finite := G₁.finite_components (by simp [G₁])
  have hfin2 : G₂.components.Finite := G₂.finite_components (by simp [G₂])
  have hdisj : Disjoint (mapL '' G₁.components) (mapR '' G₂.components) := by
    rw [Set.disjoint_left]
    rintro D ⟨C₁, hC₁, rfl⟩ ⟨C₂, _, hEq⟩
    obtain ⟨u, hu, rfl⟩ := G₁.mem_components_iff.mp hC₁
    have hmem : Sum.inl u ∈ mapR C₂ := hEq ▸ ⟨u, G₁.mem_componentOf_self hu, rfl⟩
    rcases hmem with ⟨_, _, hcon⟩; cases hcon
  have hinjL : Set.InjOn mapL G₁.components := fun C₁ _ C₂ _ h ↦ by
    ext x; simpa [mapL] using congrArg (fun S : Set (V₁ ⊕ V₂) ↦ Sum.inl x ∈ S) h
  have hinjR : Set.InjOn mapR G₂.components := fun C₁ _ C₂ _ h ↦ by
    ext x; simpa [mapR] using congrArg (fun S : Set (V₁ ⊕ V₂) ↦ Sum.inr x ∈ S) h
  rw [compCount_def, MultiHypergraph.edgeCompCount_def, _root_.Hypergraph.componentCount_def,
    hcomp_eq, Set.ncard_union_eq hdisj (hfin1.image mapL) (hfin2.image mapR),
    hinjL.ncard_image, hinjR.ncard_image]
  rfl

lemma disjointUnion_totalCompCount (H₁ : Hypergraph V₁ E₁) (H₂ : Hypergraph V₂ E₂) :
    (H₁.disjointUnion H₂).totalCompCount = H₁.totalCompCount + H₂.totalCompCount := by
  rw [totalCompCount_def, disjointUnion_edges, disjointUnion_compCount]; rfl

/-- Identification relation for the one-vertex join `H₁ * H₂` identifying `v₁ ∈ V(H₁)` with
`v₂ ∈ V(H₂)`. -/
def joinRel (v₁ : V₁) (v₂ : V₂) : V₁ ⊕ V₂ → V₁ ⊕ V₂ → Prop
  | Sum.inl x, Sum.inr y => x = v₁ ∧ y = v₂
  | Sum.inr y, Sum.inl x => x = v₁ ∧ y = v₂
  | x, y => x = y

private lemma quot_mk_joinRel_eq_iff {v₁ : V₁} {v₂ : V₂} {a b : V₁ ⊕ V₂} :
    Quot.mk (joinRel v₁ v₂) a = Quot.mk (joinRel v₁ v₂) b ↔
      a = b ∨ (a = Sum.inl v₁ ∧ b = Sum.inr v₂) ∨ (a = Sum.inr v₂ ∧ b = Sum.inl v₁) := by
  constructor
  · intro h
    have heqv := Quot.eq.mp h; clear h
    induction heqv with
    | rel x y hrel =>
      cases x <;> cases y <;> simp only [joinRel] at hrel
      · exact Or.inl hrel
      · exact Or.inr (Or.inl ⟨congrArg Sum.inl hrel.1, congrArg Sum.inr hrel.2⟩)
      · exact Or.inr (Or.inr ⟨congrArg Sum.inr hrel.2, congrArg Sum.inl hrel.1⟩)
      · exact Or.inl hrel
    | refl => exact Or.inl rfl
    | symm _ _ _ ih => rcases ih with rfl | h | h <;> tauto
    | trans _ _ _ _ _ ih₁ ih₂ =>
      rcases ih₁ with rfl | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ih₂
      · rcases ih₂ with rfl | ⟨h3, h4⟩ | ⟨h3, h4⟩
        · exact Or.inr (Or.inl ⟨h1, h2⟩)
        · cases h2.symm.trans h3
        · exact Or.inl (h1.trans h4.symm)
      · rcases ih₂ with rfl | ⟨h3, h4⟩ | ⟨h3, h4⟩
        · exact Or.inr (Or.inr ⟨h1, h2⟩)
        · exact Or.inl (h1.trans h4.symm)
        · cases h2.symm.trans h3
  · rintro (rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · rfl
    · exact Quot.sound ⟨rfl, rfl⟩
    · exact (Quot.sound ⟨rfl, rfl⟩).symm

/-- One-vertex join `H₁ * H₂` obtained from `H₁.disjointUnion H₂` by identifying `v₁ ∈ V(H₁)` with
`v₂ ∈ V(H₂)` (`Prop` part (ii) in Section 2). -/
noncomputable def vertexJoin (H₁ : Hypergraph V₁ E₁) (H₂ : Hypergraph V₂ E₂)
    (v₁ : V₁) (v₂ : V₂) : Hypergraph (Quot (joinRel v₁ v₂)) (E₁ ⊕ E₂) where
  verts := @Finset.image (V₁ ⊕ V₂) (Quot (joinRel v₁ v₂)) (Classical.decEq _)
    (Quot.mk (joinRel v₁ v₂)) (H₁.disjointUnion H₂).verts
  edges := (H₁.disjointUnion H₂).edges
  inc e := ((H₁.disjointUnion H₂).inc e).map (Quot.mk (joinRel v₁ v₂))
  inc_subset_verts e he z hz := by
    classical
    rw [Multiset.mem_map] at hz; obtain ⟨v, hv, rfl⟩ := hz
    change Quot.mk (joinRel v₁ v₂) v ∈ @Finset.image _ _ (Classical.decEq _) _ _
    rw [Subsingleton.elim (Classical.decEq _) inferInstance]
    exact Finset.mem_image_of_mem _ ((H₁.disjointUnion H₂).inc_subset_verts he hv)
  inc_eq_zero_of_notMem e he := by
    rw [(H₁.disjointUnion H₂).inc_eq_zero_of_notMem he, Multiset.map_zero]

@[simp] lemma vertexJoin_edges (H₁ : Hypergraph V₁ E₁) (H₂ : Hypergraph V₂ E₂)
    (v₁ : V₁) (v₂ : V₂) :
    (H₁.vertexJoin H₂ v₁ v₂).edges = H₁.edges.disjSum H₂.edges := rfl

@[simp] lemma vertexJoin_edgeDeg_inl (H₁ : Hypergraph V₁ E₁) (H₂ : Hypergraph V₂ E₂)
    (v₁ : V₁) (v₂ : V₂) (e : E₁) :
    (H₁.vertexJoin H₂ v₁ v₂).edgeDeg (Sum.inl e) = H₁.edgeDeg e := by
  simp [edgeDeg, vertexJoin, disjointUnion]

@[simp] lemma vertexJoin_edgeDeg_inr (H₁ : Hypergraph V₁ E₁) (H₂ : Hypergraph V₂ E₂)
    (v₁ : V₁) (v₂ : V₂) (e : E₂) :
    (H₁.vertexJoin H₂ v₁ v₂).edgeDeg (Sum.inr e) = H₂.edgeDeg e := by
  simp [edgeDeg, vertexJoin, disjointUnion]

lemma vertexJoin_subDeg (H₁ : Hypergraph V₁ E₁) (H₂ : Hypergraph V₂ E₂) (v₁ : V₁) (v₂ : V₂)
    (A₁ : Finset E₁) (A₂ : Finset E₂) :
    (H₁.vertexJoin H₂ v₁ v₂).subDeg (A₁.disjSum A₂) = H₁.subDeg A₁ + H₂.subDeg A₂ := by
  simp [subDeg, Finset.sum_disjSum]

lemma vertexJoin_hasNonemptyEdges {H₁ : Hypergraph V₁ E₁} {H₂ : Hypergraph V₂ E₂}
    {v₁ : V₁} {v₂ : V₂} (h₁ : H₁.HasNonemptyEdges) (h₂ : H₂.HasNonemptyEdges) :
    (H₁.vertexJoin H₂ v₁ v₂).HasNonemptyEdges := fun e he ↦ by
  cases e with
  | inl e₁ => simpa using h₁ e₁ (by simpa using he)
  | inr e₂ => simpa using h₂ e₂ (by simpa using he)

lemma vertexJoin_isUniform {H₁ : Hypergraph V₁ E₁} {H₂ : Hypergraph V₂ E₂}
    {v₁ : V₁} {v₂ : V₂} {k : ℕ} (h₁ : H₁.IsUniform k) (h₂ : H₂.IsUniform k) :
    (H₁.vertexJoin H₂ v₁ v₂).IsUniform k := fun e he ↦ by
  cases e with
  | inl e₁ => simpa using h₁ e₁ (by simpa using he)
  | inr e₂ => simpa using h₂ e₂ (by simpa using he)

/-- Vertex count of `H₁ * H₂`: `v(H₁ * H₂) + 1 = v(H₁) + v(H₂)` whenever `v₁ ∈ V(H₁)` and
`v₂ ∈ V(H₂)`. -/
lemma vertexJoin_order_add_one {H₁ : Hypergraph V₁ E₁} {H₂ : Hypergraph V₂ E₂}
    {v₁ : V₁} {v₂ : V₂} (hv₁ : v₁ ∈ H₁.verts) (hv₂ : v₂ ∈ H₂.verts) :
    (H₁.vertexJoin H₂ v₁ v₂).order + 1 = H₁.order + H₂.order := by
  classical
  let π := Quot.mk (joinRel v₁ v₂)
  have himg : ((H₁.vertexJoin H₂ v₁ v₂).verts : Set (Quot (joinRel v₁ v₂))) =
      π '' ((H₁.disjointUnion H₂).verts : Set (V₁ ⊕ V₂)) := by
    ext q; simp only [vertexJoin, Finset.coe_image, Set.mem_image, Finset.mem_coe]
    constructor <;> rintro ⟨x, hx, rfl⟩ <;> exact ⟨x, hx, rfl⟩
  let S₀ := ((H₁.disjointUnion H₂).verts : Set (V₁ ⊕ V₂)) \ {Sum.inr v₂}
  have hinj : Set.InjOn π S₀ := by
    rintro a ⟨_, ha⟩ b ⟨_, hb⟩ h
    rcases quot_mk_joinRel_eq_iff.mp h with rfl | ⟨_, hbr⟩ | ⟨har, _⟩
    · rfl
    · exact (hb hbr).elim
    · exact (ha har).elim
  have heq_im : π '' ((H₁.disjointUnion H₂).verts : Set (V₁ ⊕ V₂)) = π '' S₀ := by
    apply Set.Subset.antisymm _ (Set.image_mono Set.sdiff_subset)
    rintro _ ⟨x, hx, rfl⟩
    by_cases hxr : x = Sum.inr v₂
    · subst hxr; refine ⟨Sum.inl v₁, ⟨?_, fun h ↦ by cases h⟩, Quot.sound ⟨rfl, rfl⟩⟩
      simpa using hv₁
    · exact ⟨x, ⟨hx, hxr⟩, rfl⟩
  have hr_mem : Sum.inr v₂ ∈ ((H₁.disjointUnion H₂).verts : Set (V₁ ⊕ V₂)) := by simpa using hv₂
  rw [order_def, ← Set.ncard_coe_finset, himg, heq_im, hinj.ncard_image,
    Set.ncard_sdiff (Set.singleton_subset_iff.mpr hr_mem),
    Set.ncard_singleton, Set.ncard_coe_finset, ← order_def, disjointUnion_order]
  have hp : 1 ≤ H₂.order := Finset.card_pos.mpr ⟨v₂, hv₂⟩
  omega

/-- Component count of `H₁ * H₂`: `κ((H₁ * H₂)|_{A₁ ∪ A₂}) + 1 = κ(H₁|_{A₁}) + κ(H₂|_{A₂})`. -/
lemma vertexJoin_compCount {H₁ : Hypergraph V₁ E₁} {H₂ : Hypergraph V₂ E₂}
    {v₁ : V₁} {v₂ : V₂} (hv₁ : v₁ ∈ H₁.verts) (hv₂ : v₂ ∈ H₂.verts)
    {A₁ : Finset E₁} {A₂ : Finset E₂} (hA₁ : A₁ ⊆ H₁.edges) (hA₂ : A₂ ⊆ H₂.edges) :
    (H₁.vertexJoin H₂ v₁ v₂).compCount (A₁.disjSum A₂) + 1 =
      H₁.compCount A₁ + H₂.compCount A₂ := by
  classical
  let π := Quot.mk (joinRel v₁ v₂)
  let G := (H₁.disjointUnion H₂).toMultiHypergraph.edgeSub (A₁.disjSum A₂ : Set (E₁ ⊕ E₂))
  let G' := (H₁.vertexJoin H₂ v₁ v₂).toMultiHypergraph.edgeSub (A₁.disjSum A₂ : Set (E₁ ⊕ E₂))
  have hv₁G : Sum.inl v₁ ∈ G.vertexSet := by simpa [G] using hv₁
  have hv₂G : Sum.inr v₂ ∈ G.vertexSet := by simpa [G] using hv₂
  have hG'_eq : G' = G.image π := by
    apply _root_.Hypergraph.ext
    · ext q
      simp only [G', G, MultiHypergraph.edgeSub_vertexSet, toMultiHypergraph_verts,
        _root_.Hypergraph.image_vertexSet, Finset.coe_image, Set.mem_image, Finset.mem_coe,
        vertexJoin]
      constructor <;> rintro ⟨x, hx, rfl⟩ <;> exact ⟨x, hx, rfl⟩
    · simp only [G', G, MultiHypergraph.edgeSub_edgeSet, _root_.Hypergraph.image_edgeSet,
        toMultiHypergraph_edges, vertexJoin_edges]
      rw [Set.inter_eq_left.mpr (by simpa using Finset.disjSum_mono hA₁ hA₂),
        Set.inter_eq_left.mpr (by simpa using Finset.disjSum_mono hA₁ hA₂)]
      ext s
      simp only [Set.mem_image, Finset.mem_coe]
      constructor
      · rintro ⟨e, he, rfl⟩
        refine ⟨((H₁.disjointUnion H₂).support e : Set (V₁ ⊕ V₂)), ⟨e, he, rfl⟩, ?_⟩
        ext q
        rw [Set.mem_image]
        simp only [Finset.mem_coe, toMultiHypergraph_inc, mem_support_iff, vertexJoin,
          Multiset.mem_map]
        constructor <;> rintro ⟨x, hx, rfl⟩ <;> exact ⟨x, hx, rfl⟩
      · rintro ⟨_, ⟨e, he, rfl⟩, rfl⟩
        refine ⟨e, he, ?_⟩
        ext q
        rw [Set.mem_image]
        simp only [Finset.mem_coe, toMultiHypergraph_inc, mem_support_iff, vertexJoin,
          Multiset.mem_map]
        constructor <;> rintro ⟨x, hx, rfl⟩ <;> exact ⟨x, hx, rfl⟩
  have hmerge : ∀ a b : V₁ ⊕ V₂, a ∈ G.vertexSet → b ∈ G.vertexSet →
      (G'.VertReachable (π a) (π b) ↔
        G.VertReachable a b ∨
        (G.VertReachable a (Sum.inl v₁) ∧ G.VertReachable (Sum.inr v₂) b) ∨
        (G.VertReachable a (Sum.inr v₂) ∧ G.VertReachable (Sum.inl v₁) b)) := by
    intro a b ha hb
    have hπ_eq : ∀ {x y : V₁ ⊕ V₂}, x ∈ G.vertexSet → y ∈ G.vertexSet → π x = π y →
        G.VertReachable x y ∨
        (G.VertReachable x (Sum.inl v₁) ∧ G.VertReachable (Sum.inr v₂) y) ∨
        (G.VertReachable x (Sum.inr v₂) ∧ G.VertReachable (Sum.inl v₁) y) := by
      intro x y hx hy hxy
      rcases quot_mk_joinRel_eq_iff.mp hxy with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inl (_root_.Hypergraph.VertReachable.refl hx)
      · exact Or.inr (Or.inl ⟨_root_.Hypergraph.VertReachable.refl hx,
          _root_.Hypergraph.VertReachable.refl hy⟩)
      · exact Or.inr (Or.inr ⟨_root_.Hypergraph.VertReachable.refl hx,
          _root_.Hypergraph.VertReachable.refl hy⟩)
    let Reach := fun x y : V₁ ⊕ V₂ ↦ G.VertReachable x y ∨
      (G.VertReachable x (Sum.inl v₁) ∧ G.VertReachable (Sum.inr v₂) y) ∨
      (G.VertReachable x (Sum.inr v₂) ∧ G.VertReachable (Sum.inl v₁) y)
    have hReach_trans : ∀ {x y z}, Reach x y → Reach y z → Reach x z := by
      intro x y z hxy hyz
      rcases hxy with hxy | ⟨hx1, h2y⟩ | ⟨hx2, h1y⟩ <;>
        rcases hyz with hyz | ⟨hy1, h2z⟩ | ⟨hy2, h1z⟩
      · exact Or.inl (hxy.trans hyz)
      · exact Or.inr (Or.inl ⟨hxy.trans hy1, h2z⟩)
      · exact Or.inr (Or.inr ⟨hxy.trans hy2, h1z⟩)
      · exact Or.inr (Or.inl ⟨hx1, h2y.trans hyz⟩)
      · exact False.elim (not_vertReachable_disjointUnion_inl_inr H₁ H₂ A₁ A₂ v₁ v₂
          (h2y.trans hy1).symm)
      · exact Or.inl (hx1.trans h1z)
      · exact Or.inr (Or.inr ⟨hx2, h1y.trans hyz⟩)
      · exact Or.inl (hx2.trans h2z)
      · exact False.elim (not_vertReachable_disjointUnion_inl_inr H₁ H₂ A₁ A₂ v₁ v₂
          (h1y.trans hy2))
    constructor
    · rw [hG'_eq]; rintro ⟨-, -, hrel⟩
      have hback : ∀ {p q : Quot (joinRel v₁ v₂)}, Relation.ReflTransGen (G.image π).Adj p q →
          ∀ x ∈ G.vertexSet, π x = p → ∀ y ∈ G.vertexSet, π y = q → Reach x y := by
        intro p q hrel
        induction hrel with
        | refl => exact fun x hx hxp y hy hyq ↦ hπ_eq hx hy (hxp.trans hyq.symm)
        | @tail r s _ hadj ih =>
          intro x hx hxp y hy hyq
          obtain ⟨_, ⟨e, he, rfl⟩, ⟨z₀, hz₀e, rfl⟩, ⟨w₀, hw₀e, hws⟩⟩ := hadj
          exact hReach_trans
            (hReach_trans (ih x hx hxp z₀ (G.mem_vertexSet_of_mem_edgeSet he hz₀e) rfl)
              (Or.inl (_root_.Hypergraph.VertReachable.of_mem_edgeSet he hz₀e hw₀e)))
            (hπ_eq (G.mem_vertexSet_of_mem_edgeSet he hw₀e) hy (hws.trans hyq.symm))
      exact hback hrel a ha rfl b hb rfl
    · intro h
      have hfwd_G : ∀ {x y : V₁ ⊕ V₂}, G.VertReachable x y → G'.VertReachable (π x) (π y) := by
        intro x y ⟨hx, hy, hrel⟩; rw [hG'_eq]
        refine ⟨Set.mem_image_of_mem π hx, Set.mem_image_of_mem π hy, ?_⟩
        clear hy
        induction hrel with
        | refl => exact .refl
        | @tail z w _ hadj ih =>
          obtain ⟨e, he, hze, hwe⟩ := hadj
          exact ih.tail ⟨π '' e, G.image_mem_edgeSet_image he,
            Set.mem_image_of_mem π hze, Set.mem_image_of_mem π hwe⟩
      rcases h with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact hfwd_G h
      · have heq : π (Sum.inl v₁) = π (Sum.inr v₂) := Quot.sound ⟨rfl, rfl⟩
        exact (hfwd_G h1).trans (heq ▸ hfwd_G h2)
      · have heq : π (Sum.inr v₂) = π (Sum.inl v₁) := (Quot.sound ⟨rfl, rfl⟩).symm
        exact (hfwd_G h1).trans (heq ▸ hfwd_G h2)
  let Cstar : Set (Quot (joinRel v₁ v₂)) := G'.componentOf (π (Sum.inl v₁))
  have hcomp'_eq : G'.components =
      insert Cstar ((fun C : Set (V₁ ⊕ V₂) ↦ π '' C) ''
        (G.components \ {G.componentOf (Sum.inl v₁), G.componentOf (Sum.inr v₂)})) := by
    have hπ_img : ∀ x ∈ G.vertexSet, x ∉ G.componentOf (Sum.inl v₁) →
        x ∉ G.componentOf (Sum.inr v₂) → π '' G.componentOf x = G'.componentOf (π x) := by
      intro x hx hx1 hx2; ext q
      simp only [Set.mem_image, _root_.Hypergraph.mem_componentOf_iff]
      constructor
      · rintro ⟨y, hy, rfl⟩; exact (hmerge x y hx hy.mem_right).mpr (Or.inl hy)
      · intro hreach
        have hq : q ∈ G'.vertexSet := hreach.mem_right
        rw [hG'_eq, _root_.Hypergraph.image_vertexSet] at hq
        obtain ⟨y, hy, rfl⟩ := hq
        rcases (hmerge x y hx hy).mp hreach with hxy | ⟨hx1', _⟩ | ⟨hx2', _⟩
        · exact ⟨y, hxy, rfl⟩
        · exact (hx1 ((_root_.Hypergraph.mem_componentOf_iff).mpr hx1'.symm)).elim
        · exact (hx2 ((_root_.Hypergraph.mem_componentOf_iff).mpr hx2'.symm)).elim
    ext D
    simp only [Set.mem_insert_iff, Set.mem_image, Set.mem_sdiff, Set.mem_singleton_iff]
    constructor
    · intro hD
      obtain ⟨q, hq, rfl⟩ := G'.mem_components_iff.mp hD
      rw [hG'_eq, _root_.Hypergraph.image_vertexSet] at hq
      obtain ⟨x, hx, rfl⟩ := hq
      by_cases hx1 : x ∈ G.componentOf (Sum.inl v₁)
      · left
        have hr1 : G'.VertReachable (π x) (π (Sum.inl v₁)) :=
          (hmerge x (Sum.inl v₁) hx hv₁G).mpr
            (Or.inl ((_root_.Hypergraph.mem_componentOf_iff).mp hx1).symm)
        exact (G'.componentOf_eq_componentOf_iff
          (by simpa [G', hG'_eq] using Set.mem_image_of_mem π hx)).mpr hr1
      · by_cases hx2 : x ∈ G.componentOf (Sum.inr v₂)
        · left
          have hr2 : G'.VertReachable (π x) (π (Sum.inl v₁)) :=
            (hmerge x (Sum.inl v₁) hx hv₁G).mpr
              (Or.inr (Or.inr ⟨((_root_.Hypergraph.mem_componentOf_iff).mp hx2).symm,
                _root_.Hypergraph.VertReachable.refl hv₁G⟩))
          exact (G'.componentOf_eq_componentOf_iff
            (by simpa [G', hG'_eq] using Set.mem_image_of_mem π hx)).mpr hr2
        · right
          refine ⟨G.componentOf x, ⟨G.componentOf_mem_components hx, ?_⟩, hπ_img x hx hx1 hx2⟩
          rintro (h1 | h2)
          · exact hx1 (h1 ▸ G.mem_componentOf_self hx)
          · exact hx2 (h2 ▸ G.mem_componentOf_self hx)
    · rintro (rfl | ⟨C, ⟨hC, hne⟩, rfl⟩)
      · exact G'.componentOf_mem_components
          (by simpa [G', hG'_eq] using Set.mem_image_of_mem π hv₁G)
      · obtain ⟨x, hx, rfl⟩ := G.mem_components_iff.mp hC
        have hx1 : x ∉ G.componentOf (Sum.inl v₁) := fun h ↦ hne <| Or.inl <|
          (G.componentOf_eq_componentOf_iff hx).mpr
            ((_root_.Hypergraph.mem_componentOf_iff).mp h).symm
        have hx2 : x ∉ G.componentOf (Sum.inr v₂) := fun h ↦ hne <| Or.inr <|
          (G.componentOf_eq_componentOf_iff hx).mpr
            ((_root_.Hypergraph.mem_componentOf_iff).mp h).symm
        rw [hπ_img x hx hx1 hx2]
        exact G'.componentOf_mem_components
          (by simpa [G', hG'_eq] using Set.mem_image_of_mem π hx)
  have hCstar_notMem : Cstar ∉ (fun C : Set (V₁ ⊕ V₂) ↦ π '' C) ''
      (G.components \ {G.componentOf (Sum.inl v₁), G.componentOf (Sum.inr v₂)}) := by
    rintro ⟨C, ⟨hC, hne⟩, hEq⟩
    obtain ⟨x, hx, rfl⟩ := G.mem_components_iff.mp hC
    have hmem : π (Sum.inl v₁) ∈ π '' G.componentOf x := by
      have : π (Sum.inl v₁) ∈ Cstar :=
        G'.mem_componentOf_self (by simpa [G', hG'_eq] using Set.mem_image_of_mem π hv₁G)
      rwa [← hEq] at this
    obtain ⟨y, hy, hyEq⟩ := hmem
    have hy' : G.VertReachable x y := (_root_.Hypergraph.mem_componentOf_iff).mp hy
    have hyG : y ∈ G.vertexSet := hy'.mem_right
    rcases (hmerge y (Sum.inl v₁) hyG hv₁G).mp
        ((G'.componentOf_eq_componentOf_iff
          (by simpa [G', hG'_eq] using Set.mem_image_of_mem π hyG)).mp
          (by rw [hyEq])) with h | ⟨h1, _⟩ | ⟨h2, _⟩
    · exact hne (Or.inl ((G.componentOf_eq_componentOf_iff hx).mpr (hy'.trans h)))
    · exact hne (Or.inl ((G.componentOf_eq_componentOf_iff hx).mpr (hy'.trans h1)))
    · exact hne (Or.inr ((G.componentOf_eq_componentOf_iff hx).mpr (hy'.trans h2)))
  have hinj_rest : Set.InjOn (fun C : Set (V₁ ⊕ V₂) ↦ π '' C)
      (G.components \ {G.componentOf (Sum.inl v₁), G.componentOf (Sum.inr v₂)}) := by
    rintro C₁ ⟨hC₁, hne₁⟩ C₂ ⟨hC₂, hne₂⟩ hEq
    obtain ⟨x₁, hx₁, rfl⟩ := G.mem_components_iff.mp hC₁
    obtain ⟨x₂, hx₂, rfl⟩ := G.mem_components_iff.mp hC₂
    have hx₁_mem : π x₁ ∈ π '' G.componentOf x₂ := by
      have : π x₁ ∈ (fun C : Set (V₁ ⊕ V₂) ↦ π '' C) (G.componentOf x₁) :=
        ⟨x₁, G.mem_componentOf_self hx₁, rfl⟩
      rwa [hEq] at this
    obtain ⟨y, hy, hyEq⟩ := hx₁_mem
    have hy' : G.VertReachable x₂ y := (_root_.Hypergraph.mem_componentOf_iff).mp hy
    rcases quot_mk_joinRel_eq_iff.mp hyEq with rfl | ⟨hy1, hx2⟩ | ⟨hy2, hx1⟩
    · exact (G.componentOf_eq_componentOf_iff hx₁).mpr hy'.symm
    · have h2 : G.componentOf x₁ = G.componentOf (Sum.inr v₂) :=
        (G.componentOf_eq_componentOf_iff hx₁).mpr
          (by rw [hx2]; exact _root_.Hypergraph.VertReachable.refl hv₂G)
      exact (hne₁ (Or.inr h2)).elim
    · have h1 : G.componentOf x₁ = G.componentOf (Sum.inl v₁) :=
        (G.componentOf_eq_componentOf_iff hx₁).mpr
          (by rw [hx1]; exact _root_.Hypergraph.VertReachable.refl hv₁G)
      exact (hne₁ (Or.inl h1)).elim
  have hfinG : G.components.Finite := G.finite_components (by simp [G])
  have hsub2 : ({G.componentOf (Sum.inl v₁), G.componentOf (Sum.inr v₂)} : Set (Set (V₁ ⊕ V₂))) ⊆
      G.components := by
    rintro C (rfl | rfl)
    · exact G.componentOf_mem_components hv₁G
    · exact G.componentOf_mem_components hv₂G
  have hne_12 : G.componentOf (Sum.inl v₁) ≠ G.componentOf (Sum.inr v₂) := fun h ↦
    not_vertReachable_disjointUnion_inl_inr H₁ H₂ A₁ A₂ v₁ v₂
      ((G.componentOf_eq_componentOf_iff hv₁G).mp h)
  have hcard_rest :
      (G.components \ {G.componentOf (Sum.inl v₁), G.componentOf (Sum.inr v₂)}).ncard + 2 =
        G.components.ncard := by
    rw [Set.ncard_sdiff hsub2, Set.ncard_pair hne_12]
    have hge2 : 2 ≤ G.components.ncard :=
      (Set.ncard_pair hne_12).symm ▸ Set.ncard_le_ncard hsub2 hfinG
    omega
  have hfin_rest : ((fun C : Set (V₁ ⊕ V₂) ↦ π '' C) ''
      (G.components \ {G.componentOf (Sum.inl v₁), G.componentOf (Sum.inr v₂)})).Finite :=
    (hfinG.sdiff).image _
  have hcomp_union : (H₁.vertexJoin H₂ v₁ v₂).compCount (A₁.disjSum A₂) = G'.componentCount := rfl
  have hcomp_G : (H₁.disjointUnion H₂).compCount (A₁.disjSum A₂) = G.componentCount := rfl
  rw [hcomp_union, _root_.Hypergraph.componentCount_def, hcomp'_eq,
    Set.ncard_insert_of_notMem hCstar_notMem hfin_rest, hinj_rest.ncard_image]
  change (G.components \ {G.componentOf (Sum.inl v₁), G.componentOf (Sum.inr v₂)}).ncard + 1 + 1 =
    H₁.compCount A₁ + H₂.compCount A₂
  rw [add_assoc, hcard_rest, ← _root_.Hypergraph.componentCount_def, ← hcomp_G,
    disjointUnion_compCount]

lemma vertexJoin_totalCompCount {H₁ : Hypergraph V₁ E₁} {H₂ : Hypergraph V₂ E₂}
    {v₁ : V₁} {v₂ : V₂} (hv₁ : v₁ ∈ H₁.verts) (hv₂ : v₂ ∈ H₂.verts) :
    (H₁.vertexJoin H₂ v₁ v₂).totalCompCount + 1 = H₁.totalCompCount + H₂.totalCompCount := by
  simpa [totalCompCount_def] using vertexJoin_compCount hv₁ hv₂ Finset.Subset.rfl Finset.Subset.rfl

end SumAndJoin

end Hypergraph

end Papers.arxiv_2607_16334

