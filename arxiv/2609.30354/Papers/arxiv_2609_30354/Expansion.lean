module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sogol Jahanbekam, "Spanning Trees with Many
   Leaves in Graphs of Minimum Degree at Least 7", arXiv:2609.30354 (v1),
   https://arxiv.org/abs/2609.30354. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_30354.Defs

/-!
# Pendant Attachment, Vertex Expansion, Initial Star, and the Non-Leaf Invariant

This module formalizes pendant-vertex attachment, the vertex-expansion operation (`expandVertex`),
the initial star subtree rooted at a vertex of maximum degree (`initialStar`, `maxDegreeVertex`),
and the non-leaf neighborhood invariant (`NoNonLeafExtNeighbor`, Observation 2) from Section 2 of
Sogol Jahanbekam, *Spanning Trees with Many Leaves in Graphs of Minimum Degree at Least 7*
(`arXiv:2609.30354v1`).

## Main declarations

- **Pendant attachment**:
  `Papers.«arxiv-2609.30354».attachPendant`,
  `Papers.«arxiv-2609.30354».isSubtree_attachPendant`,
  `Papers.«arxiv-2609.30354».treeLeaves_attachPendant`,
  `Papers.«arxiv-2609.30354».nonLeaves_attachPendant`.
- **Vertex expansion and initial star**:
  `Papers.«arxiv-2609.30354».expandVertex`,
  `Papers.«arxiv-2609.30354».isSubtree_expandVertex`,
  `Papers.«arxiv-2609.30354».initialStar`,
  `Papers.«arxiv-2609.30354».isSubtree_initialStar`,
  `Papers.«arxiv-2609.30354».xCount_initialStar`,
  `Papers.«arxiv-2609.30354».yCount_initialStar`,
  `Papers.«arxiv-2609.30354».maxDegreeVertex`.
- **Non-leaf invariant (`\label{obs:inv}`)**:
  `Papers.«arxiv-2609.30354».NoNonLeafExtNeighbor`,
  `Papers.«arxiv-2609.30354».obs_inv_neighbor_is_leaf`,
  `Papers.«arxiv-2609.30354».noNonLeafExtNeighbor_initialStar`,
  `Papers.«arxiv-2609.30354».noNonLeafExtNeighbor_expandVertex`.

## Source correspondence

- `jahanbekam-delta7-general.tex`, Section 2 (`\label{sec:alg}`,
  lines 75–78): `attachPendant`, `expandVertex`, `initialStar`, `maxDegreeVertex`.
- `jahanbekam-delta7-general.tex`, Observation 2 (`\label{obs:inv}`,
  lines 79–85): `NoNonLeafExtNeighbor`, `obs_inv_neighbor_is_leaf`,
  `noNonLeafExtNeighbor_initialStar`, `noNonLeafExtNeighbor_expandVertex`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2609_30354

open SimpleGraph

/-! ### Pendant Attachment, Vertex Expansion, Initial Star, and Observation 2 (`obs:inv`) -/

section ExpansionAndInvariant

variable {V : Type*} {G : SimpleGraph V}

/-- Attach a finite set `S` of exterior vertices to a subgraph `T : G.Subgraph` by joining each
`w ∈ S` (with `w ∉ T.verts`, `f w ∈ T.verts`, and `G.Adj (f w) w`) to its parent `f w ∈ T.verts`. -/
def attachPendant (T : G.Subgraph) (S : Finset V) (f : V → V) : G.Subgraph where
  verts := T.verts ∪ {w : V | w ∈ S ∧ w ∉ T.verts ∧ f w ∈ T.verts ∧ G.Adj (f w) w}
  Adj a b :=
    T.Adj a b ∨
      (b ∈ S ∧ b ∉ T.verts ∧ f b ∈ T.verts ∧ G.Adj (f b) b ∧ a = f b) ∨
      (a ∈ S ∧ a ∉ T.verts ∧ f a ∈ T.verts ∧ G.Adj (f a) a ∧ b = f a)
  adj_sub := by
    rintro a b (h | ⟨_, _, _, hadj, rfl⟩ | ⟨_, _, _, hadj, rfl⟩)
    · exact T.adj_sub h
    · exact hadj
    · exact hadj.symm
  edge_vert := by
    rintro a b (h | ⟨_, _, hfb, _, rfl⟩ | ⟨haS, haT, hfa, hadj, _⟩)
    · exact Or.inl (T.edge_vert h)
    · exact Or.inl hfb
    · exact Or.inr ⟨haS, haT, hfa, hadj⟩
  symm := by
    refine ⟨fun a b h ↦ ?_⟩
    rcases h with h | h | h
    · exact Or.inl h.symm
    · exact Or.inr (Or.inr h)
    · exact Or.inr (Or.inl h)

theorem le_attachPendant (T : G.Subgraph) (S : Finset V) (f : V → V) :
    T ≤ attachPendant T S f :=
  ⟨Set.subset_union_left, fun _ _ h ↦ Or.inl h⟩

theorem mem_verts_attachPendant_of_valid {T : G.Subgraph} {S : Finset V} {f : V → V}
    (hS : ∀ w ∈ S, w ∉ T.verts ∧ f w ∈ T.verts ∧ G.Adj (f w) w) {u : V} :
    u ∈ (attachPendant T S f).verts ↔ u ∈ T.verts ∨ u ∈ S := by
  change u ∈ T.verts ∪ {w : V | w ∈ S ∧ w ∉ T.verts ∧ f w ∈ T.verts ∧ G.Adj (f w) w} ↔
    u ∈ T.verts ∨ u ∈ S
  rw [Set.mem_union]
  refine ⟨fun h ↦ h.imp_right fun h ↦ h.1, fun h ↦ h.imp_right fun huS ↦ ?_⟩
  exact ⟨huS, (hS u huS).1, (hS u huS).2.1, (hS u huS).2.2⟩

theorem attachPendant_adj_of_valid {T : G.Subgraph} {S : Finset V} {f : V → V}
    (hS : ∀ w ∈ S, w ∉ T.verts ∧ f w ∈ T.verts ∧ G.Adj (f w) w) {a b : V} :
    (attachPendant T S f).Adj a b ↔
      T.Adj a b ∨ (b ∈ S ∧ a = f b) ∨ (a ∈ S ∧ b = f a) := by
  change (T.Adj a b ∨
      (b ∈ S ∧ b ∉ T.verts ∧ f b ∈ T.verts ∧ G.Adj (f b) b ∧ a = f b) ∨
      (a ∈ S ∧ a ∉ T.verts ∧ f a ∈ T.verts ∧ G.Adj (f a) a ∧ b = f a)) ↔
    T.Adj a b ∨ (b ∈ S ∧ a = f b) ∨ (a ∈ S ∧ b = f a)
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rcases h with h | ⟨hb, _, _, _, rfl⟩ | ⟨ha, _, _, _, rfl⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl ⟨hb, rfl⟩)
    · exact Or.inr (Or.inr ⟨ha, rfl⟩)
  · rcases h with h | ⟨hb, rfl⟩ | ⟨ha, rfl⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl ⟨hb, (hS b hb).1, (hS b hb).2.1, (hS b hb).2.2, rfl⟩)
    · exact Or.inr (Or.inr ⟨ha, (hS a ha).1, (hS a ha).2.1, (hS a ha).2.2, rfl⟩)

/-- Attaching pendant exterior vertices to a subtree preserves `Subgraph.IsSubtree`. -/
theorem isSubtree_attachPendant {T : G.Subgraph} (hT : T.IsSubtree)
    (S : Finset V) (f : V → V) : (attachPendant T S f).IsSubtree := by
  classical
  let T' : G.Subgraph := attachPendant T S f
  have hle : T ≤ T' := le_attachPendant T S f
  have hgood : ∀ x : T'.verts, x.1 ∉ T.verts →
      x.1 ∈ S ∧ x.1 ∉ T.verts ∧ f x.1 ∈ T.verts ∧ G.Adj (f x.1) x.1 := by
    intro x hx
    rcases x.2 with h1 | h2
    · exact (hx h1).elim
    · exact h2
  let ret : T'.verts → T.verts := fun x ↦
    if hx : x.1 ∈ T.verts then ⟨x.1, hx⟩ else ⟨f x.1, (hgood x hx).2.2.1⟩
  have hret_mem : ∀ {u : V} (hu : u ∈ T.verts), ret ⟨u, hle.1 hu⟩ = ⟨u, hu⟩ := by
    intro u hu
    simp only [ret, hu, ↓reduceDIte]
  have hconn' : T'.coe.Connected := by
    obtain ⟨r⟩ := hT.isTree.connected.nonempty
    let r' : T'.verts := ⟨r.1, hle.1 r.2⟩
    have : Nonempty T'.verts := ⟨r'⟩
    have hreach : ∀ x : T'.verts, T'.coe.Reachable r' x := by
      intro x
      by_cases hx : x.1 ∈ T.verts
      · exact (hT.isTree.connected r ⟨x.1, hx⟩).map (Subgraph.inclusion hle)
      · have hg := hgood x hx
        have hfr : T'.coe.Reachable r' ⟨f x.1, hle.1 hg.2.2.1⟩ :=
          (hT.isTree.connected r ⟨f x.1, hg.2.2.1⟩).map (Subgraph.inclusion hle)
        have hadj : T'.coe.Adj ⟨f x.1, hle.1 hg.2.2.1⟩ x :=
          Or.inr (Or.inl ⟨hg.1, hg.2.1, hg.2.2.1, hg.2.2.2, rfl⟩)
        exact hfr.trans hadj.reachable
    exact ⟨fun x y ↦ (hreach x).symm.trans (hreach y)⟩
  refine ⟨hconn', isAcyclic_iff_forall_adj_isBridge.mpr fun x y hxy ↦ ?_⟩
  have hbr_pendant : ∀ (u w : T'.verts) (hw : w.1 ∉ T.verts) (huw : u.1 = f w.1),
      T'.coe.IsBridge s(u, w) := by
    intro u w hw huw
    have hu : u.1 ∈ T.verts := huw ▸ (hgood w hw).2.2.1
    have huniq : ∀ z : T'.verts, T'.coe.Adj w z → z = u := by
      intro z hwz
      rcases hwz with h | ⟨_, hzt, _, _, hfz⟩ | ⟨_, _, _, _, hfz⟩
      · exact (hw (T.edge_vert h)).elim
      · exact (hw (hfz ▸ (hgood z hzt).2.2.1)).elim
      · exact Subtype.ext (hfz.trans huw.symm)
    rw [isBridge_iff]
    rintro ⟨p⟩
    have hne : u ≠ w := fun h ↦ hw (h ▸ hu)
    have hrev := p.reverse
    have hnotnil : ¬hrev.Nil := Walk.not_nil_of_ne hne.symm
    have hsnd := deleteEdges_adj.mp (hrev.adj_snd hnotnil)
    have heq : hrev.snd = u := huniq hrev.snd hsnd.1
    exact hsnd.2 (by simp [heq, Sym2.eq_swap])
  rcases hxy with h | ⟨hbS, hbT, hfb, hadj, hax⟩ | ⟨haS, haT, hfa, hadj, hby⟩
  · have hx : x.1 ∈ T.verts := T.edge_vert h
    have hy : y.1 ∈ T.verts := T.edge_vert h.symm
    rw [isBridge_iff]
    rintro ⟨p⟩
    have hproj : ∀ {a b : T'.verts}
        (q : (T'.coe.deleteEdges {s(x, y)}).Walk a b),
        (T.coe.deleteEdges {s(⟨x.1, hx⟩, ⟨y.1, hy⟩)}).Reachable (ret a) (ret b) := by
      intro a b q
      induction q with
      | nil => exact Reachable.rfl
      | @cons a b c hab _ ih =>
        refine Reachable.trans ?_ ih
        rw [deleteEdges_adj] at hab
        rcases hab.1 with hT_adj | ⟨_, hbT, hfb, _, hax⟩ | ⟨_, haT, hfa, _, hby⟩
        · have ha : a.1 ∈ T.verts := T.edge_vert hT_adj
          have hb : b.1 ∈ T.verts := T.edge_vert hT_adj.symm
          have hret_a : ret a = ⟨a.1, ha⟩ := by simp only [ret, ha, ↓reduceDIte]
          have hret_b : ret b = ⟨b.1, hb⟩ := by simp only [ret, hb, ↓reduceDIte]
          rw [hret_a, hret_b]
          refine Adj.reachable (deleteEdges_adj.mpr ⟨hT_adj, ?_⟩)
          intro hsym
          apply hab.2
          simp only [Set.mem_singleton_iff, Sym2.eq_iff, Subtype.ext_iff] at hsym ⊢
          exact hsym
        · have ha : a.1 ∈ T.verts := hax ▸ hfb
          have hret_eq : ret a = ret b := by
            simp only [ret, ha, hbT, ↓reduceDIte]
            exact Subtype.ext hax
          rw [hret_eq]
        · have hb : b.1 ∈ T.verts := hby ▸ hfa
          have hret_eq : ret a = ret b := by
            simp only [ret, haT, hb, ↓reduceDIte]
            exact Subtype.ext hby.symm
          rw [hret_eq]
    have hreach := hproj p
    rw [hret_mem hx, hret_mem hy] at hreach
    have hcoe : T.coe.Adj ⟨x.1, hx⟩ ⟨y.1, hy⟩ := h
    exact isBridge_iff.mp
      (isAcyclic_iff_forall_adj_isBridge.mp hT.isTree.isAcyclic hcoe) hreach
  · exact hbr_pendant x y hbT hax
  · rw [Sym2.eq_swap]
    exact hbr_pendant y x haT hby

variable [Fintype V]

theorem vertFinset_attachPendant [DecidableEq V] {T : G.Subgraph} {S : Finset V} {f : V → V}
    (hS : ∀ w ∈ S, w ∉ T.verts ∧ f w ∈ T.verts ∧ G.Adj (f w) w) :
    vertFinset (attachPendant T S f) = vertFinset T ∪ S := by
  ext u
  rw [mem_vertFinset_iff, mem_verts_attachPendant_of_valid hS, Finset.mem_union,
    mem_vertFinset_iff]

theorem extVerts_attachPendant [DecidableEq V] {T : G.Subgraph} {S : Finset V} {f : V → V}
    (hS : ∀ w ∈ S, w ∉ T.verts ∧ f w ∈ T.verts ∧ G.Adj (f w) w) :
    extVerts (attachPendant T S f) = extVerts T \ S := by
  ext u
  rw [mem_extVerts_iff, Finset.mem_sdiff, mem_extVerts_iff,
    mem_verts_attachPendant_of_valid hS, not_or]

theorem subNeighborFinset_attachPendant_of_mem_S {T : G.Subgraph} {S : Finset V} {f : V → V}
    (hS : ∀ w ∈ S, w ∉ T.verts ∧ f w ∈ T.verts ∧ G.Adj (f w) w) {w : V} (hw : w ∈ S) :
    subNeighborFinset (attachPendant T S f) w = {f w} := by
  ext u
  rw [mem_subNeighborFinset_iff, attachPendant_adj_of_valid hS, Finset.mem_singleton]
  refine ⟨fun h ↦ ?_, fun h ↦ Or.inr (Or.inr ⟨hw, h⟩)⟩
  rcases h with h | ⟨huS, hfw⟩ | ⟨_, hfu⟩
  · exact ((hS w hw).1 (T.edge_vert h)).elim
  · exact ((hS w hw).1 (hfw.symm ▸ (hS u huS).2.1)).elim
  · exact hfu

theorem subDegree_attachPendant_of_mem_S {T : G.Subgraph} {S : Finset V} {f : V → V}
    (hS : ∀ w ∈ S, w ∉ T.verts ∧ f w ∈ T.verts ∧ G.Adj (f w) w) {w : V} (hw : w ∈ S) :
    subDegree (attachPendant T S f) w = 1 := by
  rw [subDegree_def, subNeighborFinset_attachPendant_of_mem_S hS hw, Finset.card_singleton]

theorem subNeighborFinset_attachPendant_of_mem_verts [DecidableEq V] {T : G.Subgraph} {S : Finset V}
    {f : V → V} (hS : ∀ w ∈ S, w ∉ T.verts ∧ f w ∈ T.verts ∧ G.Adj (f w) w) {u : V}
    (hu : u ∈ T.verts) :
    subNeighborFinset (attachPendant T S f) u =
      subNeighborFinset T u ∪ S.filter (fun w ↦ f w = u) := by
  ext w
  rw [mem_subNeighborFinset_iff, attachPendant_adj_of_valid hS, Finset.mem_union,
    mem_subNeighborFinset_iff, Finset.mem_filter]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rcases h with h | ⟨hwS, hfw⟩ | ⟨huS, _⟩
    · exact Or.inl h
    · exact Or.inr ⟨hwS, hfw.symm⟩
    · exact ((hS u huS).1 hu).elim
  · rcases h with h | ⟨hwS, hfw⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl ⟨hwS, hfw.symm⟩)

theorem disjoint_subNeighborFinset_filter_attachPendant [DecidableEq V] {T : G.Subgraph}
    {S : Finset V} {f : V → V} (hS : ∀ w ∈ S, w ∉ T.verts ∧ f w ∈ T.verts ∧ G.Adj (f w) w)
    (u : V) : Disjoint (subNeighborFinset T u) (S.filter (fun w ↦ f w = u)) := by
  rw [Finset.disjoint_left]
  intro w hw1 hw2
  rw [Finset.mem_filter] at hw2
  exact (hS w hw2.1).1 (T.edge_vert (mem_subNeighborFinset_iff.mp hw1).symm)

theorem subDegree_attachPendant_of_mem_verts [DecidableEq V] {T : G.Subgraph} {S : Finset V}
    {f : V → V} (hS : ∀ w ∈ S, w ∉ T.verts ∧ f w ∈ T.verts ∧ G.Adj (f w) w) {u : V}
    (hu : u ∈ T.verts) :
    subDegree (attachPendant T S f) u =
      subDegree T u + (S.filter (fun w ↦ f w = u)).card := by
  rw [subDegree_def, subNeighborFinset_attachPendant_of_mem_verts hS hu,
    Finset.card_union_of_disjoint (disjoint_subNeighborFinset_filter_attachPendant hS u),
    subDegree_def]

/-- Exact leaf update formula under pendant attachment:
`Y(attachPendant T S f) = (Y(T) \ f(S)) ∪ S`. -/
theorem treeLeaves_attachPendant [DecidableEq V] {T : G.Subgraph} (hconn : T.Connected)
    (hcard : 2 ≤ (vertFinset T).card) {S : Finset V} {f : V → V}
    (hS : ∀ w ∈ S, w ∉ T.verts ∧ f w ∈ T.verts ∧ G.Adj (f w) w) :
    treeLeaves (attachPendant T S f) = (treeLeaves T \ S.image f) ∪ S := by
  ext u
  rw [mem_treeLeaves_iff, mem_verts_attachPendant_of_valid hS, Finset.mem_union,
    Finset.mem_sdiff, mem_treeLeaves_iff, Finset.mem_image]
  by_cases huT : u ∈ T.verts
  · have huS : u ∉ S := fun h ↦ (hS u h).1 huT
    have hdeg1 : 1 ≤ subDegree T u := one_le_subDegree_of_connected hconn hcard huT
    rw [subDegree_attachPendant_of_mem_verts hS huT]
    simp only [huT, huS, or_false, true_and]
    rw [show subDegree T u + (S.filter (fun w ↦ f w = u)).card = 1 ↔
      subDegree T u = 1 ∧ (S.filter (fun w ↦ f w = u)).card = 0 by omega,
      Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    refine ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, fun ⟨w, hw, hfw⟩ ↦ h2 hw hfw⟩,
      fun ⟨h1, h2⟩ ↦ ⟨h1, fun _ hw hfw ↦ h2 ⟨_, hw, hfw⟩⟩⟩
  · simp only [huT, false_or, false_and]
    refine ⟨fun ⟨huS, _⟩ ↦ huS, fun huS ↦ ⟨huS, subDegree_attachPendant_of_mem_S hS huS⟩⟩

/-- Exact non-leaf update formula under pendant attachment:
`X(attachPendant T S f) = X(T) ∪ f(S)`. -/
theorem nonLeaves_attachPendant [DecidableEq V] {T : G.Subgraph} (hconn : T.Connected)
    (hcard : 2 ≤ (vertFinset T).card) {S : Finset V} {f : V → V}
    (hS : ∀ w ∈ S, w ∉ T.verts ∧ f w ∈ T.verts ∧ G.Adj (f w) w) :
    nonLeaves (attachPendant T S f) = nonLeaves T ∪ S.image f := by
  ext u
  rw [mem_nonLeaves_iff, mem_verts_attachPendant_of_valid hS, Finset.mem_union,
    mem_nonLeaves_iff, Finset.mem_image]
  by_cases huT : u ∈ T.verts
  · have hdeg1 : 1 ≤ subDegree T u := one_le_subDegree_of_connected hconn hcard huT
    rw [subDegree_attachPendant_of_mem_verts hS huT]
    simp only [huT, true_or, true_and]
    rw [show subDegree T u + (S.filter (fun w ↦ f w = u)).card ≠ 1 ↔
      subDegree T u ≠ 1 ∨ 0 < (S.filter (fun w ↦ f w = u)).card by omega,
      Finset.card_pos, Finset.Nonempty]
    simp only [Finset.mem_filter]
  · refine ⟨fun ⟨h, hne⟩ ↦ ?_, fun h ↦ ?_⟩
    · rcases h with h1 | huS
      · exact (huT h1).elim
      · exact (hne (subDegree_attachPendant_of_mem_S hS huS)).elim
    · rcases h with ⟨h1, _⟩ | ⟨w, hwS, hfw⟩
      · exact (huT h1).elim
      · exact (huT (hfw ▸ (hS w hwS).2.1)).elim

/-- Expanding a vertex `v` of `T`: adding every vertex of `N_Z(v)` to `T` as a child of `v`. -/
noncomputable def expandVertex (T : G.Subgraph) (v : V) : G.Subgraph :=
  attachPendant T (nzNeighbors T v) (fun _ ↦ v)

theorem expandVertex_def (T : G.Subgraph) (v : V) :
    expandVertex T v = attachPendant T (nzNeighbors T v) (fun _ ↦ v) := rfl

theorem le_expandVertex (T : G.Subgraph) (v : V) : T ≤ expandVertex T v :=
  le_attachPendant T (nzNeighbors T v) (fun _ ↦ v)

theorem valid_nzNeighbors {T : G.Subgraph} {v : V} (hv : v ∈ T.verts) :
    ∀ w ∈ nzNeighbors T v, w ∉ T.verts ∧ v ∈ T.verts ∧ G.Adj v w := by
  intro w hw
  rw [mem_nzNeighbors_iff] at hw
  exact ⟨hw.2, hv, hw.1⟩

/-- Expanding any vertex `v ∈ V(T)` of a subtree `T` yields a subtree of `G`. -/
theorem isSubtree_expandVertex {T : G.Subgraph} (hT : T.IsSubtree) (v : V) :
    (expandVertex T v).IsSubtree :=
  isSubtree_attachPendant hT (nzNeighbors T v) (fun _ ↦ v)

theorem vertFinset_expandVertex [DecidableEq V] {T : G.Subgraph} {v : V} (hv : v ∈ T.verts) :
    vertFinset (expandVertex T v) = vertFinset T ∪ nzNeighbors T v :=
  vertFinset_attachPendant (valid_nzNeighbors hv)

theorem card_vertFinset_expandVertex {T : G.Subgraph} {v : V} (hv : v ∈ T.verts) :
    (vertFinset (expandVertex T v)).card = (vertFinset T).card + (nzNeighbors T v).card := by
  classical
  rw [vertFinset_expandVertex hv, Finset.card_union_of_disjoint]
  rw [Finset.disjoint_left]
  intro w hwT hwZ
  exact (mem_nzNeighbors_iff.mp hwZ).2 (mem_vertFinset_iff.mp hwT)

theorem two_le_card_vertFinset_expandVertex {T : G.Subgraph}
    (hcard : 2 ≤ (vertFinset T).card) {v : V} (hv : v ∈ T.verts) :
    2 ≤ (vertFinset (expandVertex T v)).card := by
  rw [card_vertFinset_expandVertex hv]
  omega

theorem extVerts_expandVertex [DecidableEq V] {T : G.Subgraph} {v : V} (hv : v ∈ T.verts) :
    extVerts (expandVertex T v) = extVerts T \ nzNeighbors T v :=
  extVerts_attachPendant (valid_nzNeighbors hv)

theorem nzNeighbors_expandVertex [DecidableEq V] {T : G.Subgraph} {v : V} (hv : v ∈ T.verts)
    (u : V) :
    nzNeighbors (expandVertex T v) u = nzNeighbors T u \ nzNeighbors T v := by
  ext w
  rw [mem_nzNeighbors_iff, Finset.mem_sdiff, mem_nzNeighbors_iff, mem_nzNeighbors_iff,
    expandVertex, mem_verts_attachPendant_of_valid (valid_nzNeighbors hv),
    mem_nzNeighbors_iff]
  tauto

@[simp]
theorem nzNeighbors_expandVertex_self {T : G.Subgraph} {v : V} (hv : v ∈ T.verts) :
    nzNeighbors (expandVertex T v) v = ∅ := by
  classical
  rw [nzNeighbors_expandVertex hv v, Finset.sdiff_self]

theorem nonLeaves_subset_nonLeaves_expandVertex {T : G.Subgraph} (hconn : T.Connected)
    (hcard : 2 ≤ (vertFinset T).card) {v : V} (hv : v ∈ T.verts) :
    nonLeaves T ⊆ nonLeaves (expandVertex T v) := by
  classical
  rw [expandVertex, nonLeaves_attachPendant hconn hcard (valid_nzNeighbors hv)]
  exact Finset.subset_union_left

theorem nonLeaves_expandVertex_subset_insert [DecidableEq V] {T : G.Subgraph} (hconn : T.Connected)
    (hcard : 2 ≤ (vertFinset T).card) {v : V} (hv : v ∈ T.verts) :
    nonLeaves (expandVertex T v) ⊆ insert v (nonLeaves T) := by
  rw [expandVertex, nonLeaves_attachPendant hconn hcard (valid_nzNeighbors hv)]
  intro u hu
  rw [Finset.mem_insert]
  rcases Finset.mem_union.mp hu with h1 | h2
  · exact Or.inr h1
  · rcases Finset.mem_image.mp h2 with ⟨w, _, rfl⟩
    exact Or.inl rfl

theorem nonLeaves_expandVertex_of_nonempty [DecidableEq V] {T : G.Subgraph} (hconn : T.Connected)
    (hcard : 2 ≤ (vertFinset T).card) {v : V} (hv : v ∈ T.verts)
    (hnz : (nzNeighbors T v).Nonempty) :
    nonLeaves (expandVertex T v) = insert v (nonLeaves T) := by
  rw [expandVertex, nonLeaves_attachPendant hconn hcard (valid_nzNeighbors hv)]
  ext u
  rw [Finset.mem_union, Finset.mem_insert, Finset.mem_image]
  obtain ⟨w₀, hw₀⟩ := hnz
  refine ⟨fun h ↦ h.elim Or.inr fun ⟨_, _, hvu⟩ ↦ Or.inl hvu.symm,
    fun h ↦ h.elim (fun huv ↦ Or.inr ⟨w₀, hw₀, huv.symm⟩) Or.inl⟩

theorem subset_treeLeaves_expandVertex [DecidableEq V] {T : G.Subgraph} (hconn : T.Connected)
    (hcard : 2 ≤ (vertFinset T).card) {v : V} (hv : v ∈ T.verts) :
    (treeLeaves T \ {v}) ∪ nzNeighbors T v ⊆ treeLeaves (expandVertex T v) := by
  rw [expandVertex, treeLeaves_attachPendant hconn hcard (valid_nzNeighbors hv)]
  refine Finset.union_subset_union_left (Finset.sdiff_subset_sdiff Finset.Subset.rfl ?_)
  intro u hu
  rcases Finset.mem_image.mp hu with ⟨_, _, rfl⟩
  exact Finset.mem_singleton_self v

theorem treeLeaves_expandVertex_of_nonempty [DecidableEq V] {T : G.Subgraph} (hconn : T.Connected)
    (hcard : 2 ≤ (vertFinset T).card) {v : V} (hv : v ∈ T.verts)
    (hnz : (nzNeighbors T v).Nonempty) :
    treeLeaves (expandVertex T v) = (treeLeaves T \ {v}) ∪ nzNeighbors T v := by
  rw [expandVertex, treeLeaves_attachPendant hconn hcard (valid_nzNeighbors hv)]
  congr 2
  ext u
  rw [Finset.mem_image, Finset.mem_singleton]
  obtain ⟨w₀, hw₀⟩ := hnz
  exact ⟨fun ⟨_, _, h⟩ ↦ h.symm, fun h ↦ ⟨w₀, hw₀, h.symm⟩⟩

/-- The initial star subtree rooted at `r`: formed by starting at `{r}` and expanding `r`. -/
noncomputable def initialStar (G : SimpleGraph V) (r : V) : G.Subgraph :=
  expandVertex (G.singletonSubgraph r) r

theorem initialStar_def (G : SimpleGraph V) (r : V) :
    initialStar G r = expandVertex (G.singletonSubgraph r) r := rfl

theorem mem_verts_initialStar_self (G : SimpleGraph V) (r : V) :
    r ∈ (initialStar G r).verts :=
  (le_expandVertex (G.singletonSubgraph r) r).1 (Set.mem_singleton r)

/-- The initial star at `r` is a subtree of `G`. -/
theorem isSubtree_initialStar (G : SimpleGraph V) (r : V) :
    (initialStar G r).IsSubtree :=
  isSubtree_expandVertex (Subgraph.isSubtree_singletonSubgraph G r) r

theorem nzNeighbors_singletonSubgraph (G : SimpleGraph V) [DecidableRel G.Adj] (r : V) :
    nzNeighbors (G.singletonSubgraph r) r = G.neighborFinset r := by
  ext w
  rw [mem_nzNeighbors_iff, mem_neighborFinset]
  refine ⟨fun h ↦ h.1, fun hadj ↦ ⟨hadj, fun hw ↦ hadj.ne ?_⟩⟩
  exact (Set.mem_singleton_iff.mp hw).symm

theorem vertFinset_initialStar [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (r : V) :
    vertFinset (initialStar G r) = insert r (G.neighborFinset r) := by
  rw [initialStar, vertFinset_expandVertex (Set.mem_singleton r),
    nzNeighbors_singletonSubgraph]
  ext u
  rw [Finset.mem_union, Finset.mem_insert, mem_vertFinset_iff]
  rfl

theorem card_vertFinset_initialStar (G : SimpleGraph V) [DecidableRel G.Adj] (r : V) :
    (vertFinset (initialStar G r)).card = G.degree r + 1 := by
  classical
  rw [vertFinset_initialStar, Finset.card_insert_of_notMem (notMem_neighborFinset_self G r),
    card_neighborFinset_eq_degree]

theorem subDegree_initialStar_root (G : SimpleGraph V) [DecidableRel G.Adj] (r : V) :
    subDegree (initialStar G r) r = G.degree r := by
  classical
  have hr : r ∈ (G.singletonSubgraph r).verts := Set.mem_singleton r
  rw [initialStar, expandVertex, subDegree_attachPendant_of_mem_verts (valid_nzNeighbors hr) hr,
    Finset.filter_true_of_mem (fun _ _ ↦ rfl), nzNeighbors_singletonSubgraph,
    card_neighborFinset_eq_degree]
  have hzero : subDegree (G.singletonSubgraph r) r = 0 := by
    rw [subDegree_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro w hw
    exact (mem_subNeighborFinset_iff.mp hw)
  rw [hzero, zero_add]

theorem subDegree_initialStar_neighbor (G : SimpleGraph V) {r w : V}
    (hadj : G.Adj r w) : subDegree (initialStar G r) w = 1 := by
  classical
  have hr : r ∈ (G.singletonSubgraph r).verts := Set.mem_singleton r
  have hw : w ∈ nzNeighbors (G.singletonSubgraph r) r := by
    rwa [nzNeighbors_singletonSubgraph, mem_neighborFinset]
  exact subDegree_attachPendant_of_mem_S (valid_nzNeighbors hr) hw

/-- When `2 ≤ deg_G(r)`, the non-leaf set of `initialStar G r` is `{r}`. -/
theorem nonLeaves_initialStar (G : SimpleGraph V) [DecidableRel G.Adj] {r : V}
    (hdeg : 2 ≤ G.degree r) : nonLeaves (initialStar G r) = {r} := by
  classical
  ext u
  rw [mem_nonLeaves_iff, Finset.mem_singleton, ← mem_vertFinset_iff, vertFinset_initialStar,
    Finset.mem_insert, mem_neighborFinset]
  refine ⟨fun ⟨hu, hne⟩ ↦ ?_, fun hur ↦ ?_⟩
  · rcases hu with rfl | hadj
    · rfl
    · exact (hne (subDegree_initialStar_neighbor G hadj)).elim
  · subst hur
    exact ⟨Or.inl rfl, by rw [subDegree_initialStar_root]; omega⟩

/-- When `2 ≤ deg_G(r)`, the leaf set of `initialStar G r` is `N_G(r)`. -/
theorem treeLeaves_initialStar (G : SimpleGraph V) [DecidableRel G.Adj] {r : V}
    (hdeg : 2 ≤ G.degree r) : treeLeaves (initialStar G r) = G.neighborFinset r := by
  classical
  ext u
  rw [mem_treeLeaves_iff, ← mem_vertFinset_iff, vertFinset_initialStar, Finset.mem_insert,
    mem_neighborFinset]
  refine ⟨fun ⟨hu, heq⟩ ↦ ?_, fun hadj ↦ ⟨Or.inr hadj, subDegree_initialStar_neighbor G hadj⟩⟩
  rcases hu with rfl | hadj
  · rw [subDegree_initialStar_root] at heq
    omega
  · exact hadj

/-- When `2 ≤ deg_G(r)`, `x(initialStar G r) = 1`. -/
theorem xCount_initialStar (G : SimpleGraph V) [DecidableRel G.Adj] {r : V}
    (hdeg : 2 ≤ G.degree r) : xCount (initialStar G r) = 1 := by
  classical
  rw [xCount_def, nonLeaves_initialStar G hdeg, Finset.card_singleton]

/-- When `2 ≤ deg_G(r)`, `y(initialStar G r) = deg_G(r)`. -/
theorem yCount_initialStar (G : SimpleGraph V) [DecidableRel G.Adj] {r : V}
    (hdeg : 2 ≤ G.degree r) : yCount (initialStar G r) = G.degree r := by
  rw [yCount_def, treeLeaves_initialStar G hdeg, card_neighborFinset_eq_degree]

/-- A chosen vertex `r` of maximum degree in a nonempty finite simple graph `G`. -/
noncomputable def maxDegreeVertex [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj] : V :=
  Classical.choose G.exists_maximal_degree_vertex

theorem degree_maxDegreeVertex [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.degree (maxDegreeVertex G) = G.maxDegree :=
  (Classical.choose_spec G.exists_maximal_degree_vertex).symm

theorem minDegree_le_degree_maxDegreeVertex [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.minDegree ≤ G.degree (maxDegreeVertex G) :=
  G.minDegree_le_degree (maxDegreeVertex G)

/-- Observation 2 (`\label{obs:inv}`): invariant stating that no non-leaf of `T` has a neighbor in
`Z(T)`. -/
def NoNonLeafExtNeighbor (T : G.Subgraph) : Prop :=
  ∀ v ∈ nonLeaves T, nzNeighbors T v = ∅

theorem noNonLeafExtNeighbor_def (T : G.Subgraph) :
    NoNonLeafExtNeighbor T ↔ ∀ v ∈ nonLeaves T, nzNeighbors T v = ∅ := Iff.rfl

/-- Second sentence of Observation 2 (`\label{obs:inv}`): under `NoNonLeafExtNeighbor T`, every
neighbor in `T` of a vertex of `Z(T)` is a leaf of `T`. -/
theorem obs_inv_neighbor_is_leaf {T : G.Subgraph} (hinv : NoNonLeafExtNeighbor T)
    {w v : V} (hw : w ∈ extVerts T) (hv : v ∈ T.verts) (hadj : G.Adj w v) :
    v ∈ treeLeaves T := by
  classical
  have hv_mem : v ∈ vertFinset T := mem_vertFinset_iff.mpr hv
  rw [← nonLeaves_union_treeLeaves T, Finset.mem_union] at hv_mem
  rcases hv_mem with hnon | hleaf
  · have hnz : w ∈ nzNeighbors T v :=
      mem_nzNeighbors_iff.mpr ⟨hadj.symm, mem_extVerts_iff.mp hw⟩
    rw [hinv v hnon] at hnz
    exact (Finset.notMem_empty w hnz).elim
  · exact hleaf

/-- Observation 2 holds for the initial star rooted at `r`. -/
theorem noNonLeafExtNeighbor_initialStar (G : SimpleGraph V) (r : V) :
    NoNonLeafExtNeighbor (initialStar G r) := by
  classical
  intro v hv
  by_cases hdeg : 2 ≤ G.degree r
  · rw [nonLeaves_initialStar G hdeg, Finset.mem_singleton] at hv
    subst hv
    exact nzNeighbors_expandVertex_self (Set.mem_singleton v)
  · rcases mem_nonLeaves_iff.mp hv with ⟨hvT, hne⟩
    rw [← mem_vertFinset_iff, vertFinset_initialStar, Finset.mem_insert,
      mem_neighborFinset] at hvT
    rcases hvT with rfl | hadj
    · exact nzNeighbors_expandVertex_self (Set.mem_singleton v)
    · exact (hne (subDegree_initialStar_neighbor G hadj)).elim

/-- Observation 2 is preserved by expanding any vertex `v ∈ V(T)` of a connected subtree `T` on at
least `2` vertices. -/
theorem noNonLeafExtNeighbor_expandVertex {T : G.Subgraph} (hinv : NoNonLeafExtNeighbor T)
    (hconn : T.Connected) (hcard : 2 ≤ (vertFinset T).card) {v : V} (hv : v ∈ T.verts) :
    NoNonLeafExtNeighbor (expandVertex T v) := by
  classical
  intro u hu
  have hu' := nonLeaves_expandVertex_subset_insert hconn hcard hv hu
  rcases Finset.mem_insert.mp hu' with rfl | huX
  · exact nzNeighbors_expandVertex_self hv
  · rw [nzNeighbors_expandVertex hv u, hinv u huX, Finset.empty_sdiff]

/-- Reflexive-transitive closure of vertex expansion: `ExpandReachable G r T` holds when `T` is
obtained from the initial star rooted at `r` by any finite sequence of vertex expansions
(capturing "at every moment" of the algorithm in Section 2). -/
inductive ExpandReachable (G : SimpleGraph V) (r : V) : G.Subgraph → Prop
  | init : ExpandReachable G r (initialStar G r)
  | expand {T : G.Subgraph} {v : V} :
      ExpandReachable G r T → v ∈ T.verts → ExpandReachable G r (expandVertex T v)

/-- Every subtree reachable by a sequence of vertex expansions from `initialStar G r` (when
`1 ≤ deg_G(r)`) is a subtree of `G` with at least `2` vertices and satisfies Observation 2
(`\label{obs:inv}`): no non-leaf has a neighbor in `Z`, and hence every neighbor in `T` of a
vertex of `Z` is a leaf of `T`. -/
theorem obs_inv_at_every_moment [DecidableRel G.Adj] {r : V} (hdeg : 1 ≤ G.degree r)
    {T : G.Subgraph} (hreach : ExpandReachable G r T) :
    T.IsSubtree ∧
      2 ≤ (vertFinset T).card ∧
      NoNonLeafExtNeighbor T ∧
      ∀ {w v : V}, w ∈ extVerts T → v ∈ T.verts → G.Adj w v → v ∈ treeLeaves T := by
  induction hreach with
  | init =>
    have hT := isSubtree_initialStar G r
    have hcard : 2 ≤ (vertFinset (initialStar G r)).card := by
      rw [card_vertFinset_initialStar]; omega
    have hinv := noNonLeafExtNeighbor_initialStar G r
    exact ⟨hT, hcard, hinv, fun hw hv hadj ↦ obs_inv_neighbor_is_leaf hinv hw hv hadj⟩
  | @expand T v _ hv ih =>
    rcases ih with ⟨hT, hcard, hinv, _⟩
    have hT' := isSubtree_expandVertex hT v
    have hcard' := two_le_card_vertFinset_expandVertex hcard hv
    have hinv' := noNonLeafExtNeighbor_expandVertex hinv hT.connected hcard hv
    exact ⟨hT', hcard', hinv', fun hw hv' hadj ↦ obs_inv_neighbor_is_leaf hinv' hw hv' hadj⟩

end ExpansionAndInvariant

end Papers.arxiv_2609_30354
