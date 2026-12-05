module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Weichan Liu, Bjarne Schülke, Xin Zhang,
   "Bootstrap percolation of extension hypergraphs", arXiv:2604.04607 (v1),
   https://arxiv.org/abs/2604.04607v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_04607.Defs

/-!
# Bootstrap Percolation of Extension Hypergraphs: Centers and Marked Copies

Graph centers `C(F)` of copies `F` of `F^{(k)}(G)`, vertex replacement `C[x → y]`, marked copies
preserving the fixed isomorphism `φ_F`, center edge collections `E(𝒞(H))`, pair matching degrees
`d^{\mathrm{match}}_H(e)`, `m`-good vertices, canonical reconstruction `markedCopyOfCenter`,
and a non-degenerate `K_3^{(3)}` intended-domain witness.

## Main declarations

* `Papers.arxiv_2604_04607.CenterGraph`, `replaceCenter`: finite center graphs on `V` and
  vertex replacement `C[x → y]`.
* `Papers.arxiv_2604_04607.MarkedCopy`: copies of `F^{(k)}(G)` in `H` equipped with a fixed
  isomorphism to `kExtension G k hk`, together with `centerVertex`, `extVertex`, `edgeImage`, and
  `centerGraph`.
* `Papers.arxiv_2604_04607.centerFamily`, `centerEdges`, `IsPairMatching`, `pairMatchDegree`,
  `IsGoodVertex`, `goodVertices`: center collections `𝒞(H)` and `E(𝒞(H))`, matching codegrees,
  and good vertices.
* `Papers.arxiv_2604_04607.markedCopyOfCenter`, `replaceCenter_centerGraph_of_swap`:
  canonical construction of a copy of `F^{(k)}(G)` from a center injection and disjoint
  `(k - 2)`-extensions.
* `Papers.arxiv_2604_04607.exists_kExtension_K3_witness`: intended-domain non-vacuity witness
  for `k = 3`, `G = K_3`.

## Source correspondence

- `main.tex` (`arXiv:2604.04607v1`):
  - Section 2 (`C(F)`, same role, `C[x → y]`): `MarkedCopy`, `CenterGraph`, `playsSameRole`,
    `replaceCenter`.
  - Section 3 (`𝒞(H_m)`, `E(𝒞(H_m))`, `V_m^{\mathrm{good}}`, `d^{\mathrm{match}}`):
    `centerFamily`, `centerEdges`, `IsGoodVertex`, `goodVertices`, `pairMatchDegree`.

## Formalization Notes

None.
-/

@[expose] public section

open TauCeti Finset

namespace Papers.arxiv_2604_04607

/-! ### Center graphs and vertex replacement `C[x → y]` -/

section CenterGraphs

variable {V : Type*}

/-- A finite simple graph supported on a subset `verts ⊆ V`, representing centers `C(F)` of
copies of `F^{(k)}(G)` and their single-vertex replacements `C[x → y]`. -/
@[ext]
structure CenterGraph (V : Type*) where
  /-- The vertex subset `V(C) ⊆ V`. -/
  verts : Finset V
  /-- The symmetric irreflexive adjacency relation of `C`. -/
  adj : V → V → Prop
  /-- Adjacency is symmetric. -/
  symm : Std.Symm adj
  /-- Adjacency is irreflexive. -/
  loopless : Std.Irrefl adj
  /-- Every edge has both endpoints in `verts`. -/
  adj_verts : ∀ ⦃u v : V⦄, adj u v → u ∈ verts ∧ v ∈ verts

/-- The finset of undirected `2`-element edges of a `CenterGraph V`. -/
noncomputable def CenterGraph.edgeFinset [Fintype V] (C : CenterGraph V) : Finset (Finset V) := by
  classical
  exact (Finset.univ.powersetCard 2).filter fun e ↦ ∃ u ∈ e, ∃ v ∈ e, C.adj u v

/-- Definitional unfolding of `CenterGraph.edgeFinset`. -/
lemma CenterGraph.edgeFinset_def [Fintype V] (C : CenterGraph V) :
    C.edgeFinset = by
      classical
      exact (Finset.univ.powersetCard 2).filter fun e ↦ ∃ u ∈ e, ∃ v ∈ e, C.adj u v := rfl

lemma CenterGraph.mem_edgeFinset_iff [DecidableEq V] [Fintype V] (C : CenterGraph V)
    {e : Finset V} :
    e ∈ C.edgeFinset ↔ ∃ u v : V, C.adj u v ∧ e = {u, v} := by
  classical
  rw [CenterGraph.edgeFinset_def, Finset.mem_filter, Finset.mem_powersetCard]
  constructor
  · rintro ⟨⟨_, he2⟩, u, hu, v, hv, huv⟩
    have hne : u ≠ v := fun h ↦ C.loopless.irrefl v (h ▸ huv)
    refine ⟨u, v, huv, (Finset.eq_of_subset_of_card_le ?_ ?_).symm⟩
    · exact Finset.insert_subset_iff.mpr ⟨hu, Finset.singleton_subset_iff.mpr hv⟩
    · rw [he2, Finset.card_pair hne]
  · rintro ⟨u, v, huv, rfl⟩
    have hne : u ≠ v := fun h ↦ C.loopless.irrefl v (h ▸ huv)
    refine ⟨⟨Finset.subset_univ _, Finset.card_pair hne⟩,
      u, Finset.mem_insert_self _ _, v, Finset.mem_insert_of_mem (Finset.mem_singleton_self _), huv⟩

@[simp]
lemma CenterGraph.mem_edgeFinset_pair [DecidableEq V] [Fintype V] (C : CenterGraph V)
    {u v : V} : {u, v} ∈ C.edgeFinset ↔ C.adj u v := by
  rw [CenterGraph.mem_edgeFinset_iff]
  constructor
  · rintro ⟨u', v', huv', hpair⟩
    have hu : u ∈ ({u', v'} : Finset V) := by
      rw [← hpair]; exact Finset.mem_insert_self _ _
    have hv : v ∈ ({u', v'} : Finset V) := by
      rw [← hpair]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    have hu' : u' ∈ ({u, v} : Finset V) := by
      rw [hpair]; exact Finset.mem_insert_self _ _
    have hv' : v' ∈ ({u, v} : Finset V) := by
      rw [hpair]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    have hne : u' ≠ v' := fun h ↦ C.loopless.irrefl v' (h ▸ huv')
    rcases Finset.mem_insert.mp hu with rfl | hu_eq
    · rcases Finset.mem_insert.mp hv with hvu | hv_eq
      · rw [hvu] at hv'
        rcases Finset.mem_insert.mp hv' with heq | heq
        · exact absurd heq.symm hne
        · exact absurd (Finset.mem_singleton.mp heq).symm hne
      · rw [Finset.mem_singleton.mp hv_eq]
        exact huv'
    · rw [Finset.mem_singleton.mp hu_eq] at hu' ⊢
      rcases Finset.mem_insert.mp hv with rfl | hv_eq
      · exact C.symm.symm _ _ huv'
      · exfalso
        have hvv : v = v' := Finset.mem_singleton.mp hv_eq
        subst hvv
        rcases Finset.mem_insert.mp hu' with heq | heq
        · exact hne heq
        · exact hne (Finset.mem_singleton.mp heq)
  · intro huv
    exact ⟨u, v, huv, rfl⟩

/-- The neighbor finset `N_C(x)` of a vertex `x` in a `CenterGraph V`. -/
noncomputable def CenterGraph.neighbors [Fintype V] (C : CenterGraph V) (x : V) : Finset V := by
  classical
  exact Finset.univ.filter (C.adj x)

lemma CenterGraph.neighbors_def [Fintype V] (C : CenterGraph V) (x : V) :
    C.neighbors x = by classical exact Finset.univ.filter (C.adj x) := rfl

@[simp]
lemma CenterGraph.mem_neighbors_iff [Fintype V] (C : CenterGraph V) {x w : V} :
    w ∈ C.neighbors x ↔ C.adj x w := by
  classical simp [CenterGraph.neighbors_def]

lemma CenterGraph.neighbors_subset_verts [Fintype V] (C : CenterGraph V) (x : V) :
    C.neighbors x ⊆ C.verts := fun _ hw ↦
  (C.adj_verts (C.mem_neighbors_iff.mp hw)).2

lemma CenterGraph.notMem_neighbors_self [Fintype V] (C : CenterGraph V) (x : V) :
    x ∉ C.neighbors x := fun hx ↦ C.loopless.irrefl x (C.mem_neighbors_iff.mp hx)

lemma CenterGraph.edgeFinset_subset [Fintype V] (C : CenterGraph V) :
    C.edgeFinset ⊆ Finset.univ.powersetCard 2 := by
  classical
  rw [CenterGraph.edgeFinset_def]
  exact Finset.filter_subset _ _

/-- Single-vertex replacement `C[x → y]` of `x ∈ V(C)` by `y ∈ V \ V(C)`. -/
def replaceCenter [DecidableEq V] (C : CenterGraph V) (x y : V) (hy : y ∉ C.verts) :
    CenterGraph V where
  verts := insert y (C.verts.erase x)
  adj u v := (u ≠ x ∧ v ≠ x ∧ C.adj u v) ∨ (u = y ∧ C.adj x v) ∨ (v = y ∧ C.adj x u)
  symm := ⟨fun _ _ h ↦ by
    rcases h with ⟨hux, hvx, huv⟩ | ⟨rfl, hxv⟩ | ⟨rfl, hxu⟩
    · exact Or.inl ⟨hvx, hux, C.symm.symm _ _ huv⟩
    · exact Or.inr (Or.inr ⟨rfl, hxv⟩)
    · exact Or.inr (Or.inl ⟨rfl, hxu⟩)⟩
  loopless := ⟨fun u h ↦ by
    rcases h with ⟨_, _, huu⟩ | ⟨rfl, hxu⟩ | ⟨rfl, hxu⟩
    · exact C.loopless.irrefl u huu
    · exact hy (C.adj_verts hxu).2
    · exact hy (C.adj_verts hxu).2⟩
  adj_verts _ _ h := by
    rcases h with ⟨hux, hvx, huv⟩ | ⟨rfl, hxv⟩ | ⟨rfl, hxu⟩
    · exact ⟨Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hux, (C.adj_verts huv).1⟩),
        Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hvx, (C.adj_verts huv).2⟩)⟩
    · exact ⟨Finset.mem_insert_self _ _, Finset.mem_insert_of_mem (Finset.mem_erase.mpr
        ⟨fun h ↦ C.loopless.irrefl x (h ▸ hxv), (C.adj_verts hxv).2⟩)⟩
    · exact ⟨Finset.mem_insert_of_mem (Finset.mem_erase.mpr
        ⟨fun h ↦ C.loopless.irrefl x (h ▸ hxu), (C.adj_verts hxu).2⟩), Finset.mem_insert_self _ _⟩

lemma replaceCenter_def [DecidableEq V] (C : CenterGraph V) (x y : V) (hy : y ∉ C.verts) :
    replaceCenter C x y hy =
      ⟨insert y (C.verts.erase x),
        fun u v ↦ (u ≠ x ∧ v ≠ x ∧ C.adj u v) ∨ (u = y ∧ C.adj x v) ∨ (v = y ∧ C.adj x u),
        (replaceCenter C x y hy).symm, (replaceCenter C x y hy).loopless,
        (replaceCenter C x y hy).adj_verts⟩ := rfl

@[simp]
lemma replaceCenter_verts [DecidableEq V] (C : CenterGraph V) (x y : V) (hy : y ∉ C.verts) :
    (replaceCenter C x y hy).verts = insert y (C.verts.erase x) := rfl

lemma replaceCenter_mem_verts_iff [DecidableEq V] (C : CenterGraph V) (x y w : V)
    (hy : y ∉ C.verts) :
    w ∈ (replaceCenter C x y hy).verts ↔ w = y ∨ (w ≠ x ∧ w ∈ C.verts) := by
  simp [Finset.mem_insert, Finset.mem_erase]

@[simp]
lemma replaceCenter_self [DecidableEq V] (C : CenterGraph V) (x y w : V) (hy : y ∉ C.verts) :
    (replaceCenter C x y hy).adj y w ↔ C.adj x w := by
  change (y ≠ x ∧ w ≠ x ∧ C.adj y w) ∨ (y = y ∧ C.adj x w) ∨ (w = y ∧ C.adj x y) ↔ C.adj x w
  constructor
  · rintro (⟨_, _, hyw⟩ | ⟨_, hxw⟩ | ⟨_, hxy⟩)
    · exact absurd (C.adj_verts hyw).1 hy
    · exact hxw
    · exact absurd (C.adj_verts hxy).2 hy
  · intro hxw
    exact Or.inr (Or.inl ⟨rfl, hxw⟩)

lemma replaceCenter_adj_of_notMem [DecidableEq V] (C : CenterGraph V) (x y u v : V)
    (hy : y ∉ C.verts) (huy : u ≠ y) (hvy : v ≠ y) :
    (replaceCenter C x y hy).adj u v ↔ u ≠ x ∧ v ≠ x ∧ C.adj u v := by
  change (u ≠ x ∧ v ≠ x ∧ C.adj u v) ∨ (u = y ∧ C.adj x v) ∨ (v = y ∧ C.adj x u) ↔ _
  constructor
  · rintro (h | ⟨hu, _⟩ | ⟨hv, _⟩)
    · exact h
    · exact (huy hu).elim
    · exact (hvy hv).elim
  · exact Or.inl

lemma replaceCenter_adj_left_iff [DecidableEq V] (C : CenterGraph V) (x y u v : V)
    (hy : y ∉ C.verts) (huy : u ≠ y) :
    (replaceCenter C x y hy).adj u v ↔
      (u ≠ x ∧ v ≠ x ∧ C.adj u v) ∨ (v = y ∧ C.adj x u) := by
  change (u ≠ x ∧ v ≠ x ∧ C.adj u v) ∨ (u = y ∧ C.adj x v) ∨ (v = y ∧ C.adj x u) ↔ _
  constructor
  · rintro (h | ⟨hu, _⟩ | h)
    · exact Or.inl h
    · exact (huy hu).elim
    · exact Or.inr h
  · rintro (h | h)
    · exact Or.inl h
    · exact Or.inr (Or.inr h)

lemma replaceCenter_adj_of_ne [DecidableEq V] (C : CenterGraph V) (x y u v : V)
    (hy : y ∉ C.verts) (hux : u ≠ x) (hvx : v ≠ x) (huy : u ≠ y) (hvy : v ≠ y) :
    (replaceCenter C x y hy).adj u v ↔ C.adj u v := by
  rw [replaceCenter_adj_of_notMem C x y u v hy huy hvy]
  exact ⟨fun h ↦ h.2.2, fun h ↦ ⟨hux, hvx, h⟩⟩

end CenterGraphs

/-! ### Marked copies of `F^{(k)}(G)` and their graph centers -/

section MarkedCopies

variable {U V : Type*}

/-- A copy of `F^{(k)}(G)` inside `H : UniformHypergraph k V`, bundled with a fixed isomorphism
`iso : (kExtension G k hk).Iso sub.toUniform` (so `iso.symm` is `φ_F`). -/
@[ext]
structure MarkedCopy [DecidableEq U] (G : SimpleGraph U) [Fintype G.edgeSet] (k : ℕ)
    (hk : 2 ≤ k) (H : UniformHypergraph k V) where
  /-- The underlying subhypergraph of `H`. -/
  sub : Subhypergraph k H
  /-- The fixed isomorphism from `F^{(k)}(G)` to `sub.toUniform`. -/
  iso : (kExtension G k hk).Iso sub.toUniform

/-- The vertex of `H` in `F` corresponding to graph vertex `u : U` (a center vertex). -/
def MarkedCopy.centerVertex [DecidableEq U] {G : SimpleGraph U} [Fintype G.edgeSet] {k : ℕ}
    {hk : 2 ≤ k} {H : UniformHypergraph k V} (F : MarkedCopy G k hk H) (u : U) : V :=
  (F.iso (Sum.inl u)).1

/-- The extension vertex of `H` in `F` corresponding to `(e, i)`. -/
def MarkedCopy.extVertex [DecidableEq U] {G : SimpleGraph U} [Fintype G.edgeSet] {k : ℕ}
    {hk : 2 ≤ k} {H : UniformHypergraph k V} (F : MarkedCopy G k hk H)
    (e : ↥G.edgeFinset) (i : Fin (k - 2)) : V :=
  (F.iso (Sum.inr (e, i))).1

lemma MarkedCopy.centerVertex_injective [DecidableEq U] {G : SimpleGraph U} [Fintype G.edgeSet]
    {k : ℕ} {hk : 2 ≤ k} {H : UniformHypergraph k V} (F : MarkedCopy G k hk H) :
    Function.Injective F.centerVertex := fun _ _ h ↦
  Sum.inl.inj (F.iso.injective (Subtype.ext h))

lemma MarkedCopy.centerVertex_mem_verts [DecidableEq U] {G : SimpleGraph U} [Fintype G.edgeSet]
    {k : ℕ} {hk : 2 ≤ k} {H : UniformHypergraph k V} (F : MarkedCopy G k hk H) (u : U) :
    F.centerVertex u ∈ F.sub.verts :=
  (F.iso (Sum.inl u)).2

lemma MarkedCopy.extVertex_mem_verts [DecidableEq U] {G : SimpleGraph U} [Fintype G.edgeSet]
    {k : ℕ} {hk : 2 ≤ k} {H : UniformHypergraph k V} (F : MarkedCopy G k hk H)
    (e : ↥G.edgeFinset) (i : Fin (k - 2)) : F.extVertex e i ∈ F.sub.verts :=
  (F.iso (Sum.inr (e, i))).2

lemma MarkedCopy.centerVertex_ne_extVertex [DecidableEq U] {G : SimpleGraph U} [Fintype G.edgeSet]
    {k : ℕ} {hk : 2 ≤ k} {H : UniformHypergraph k V} (F : MarkedCopy G k hk H)
    (u : U) (e : ↥G.edgeFinset) (i : Fin (k - 2)) :
    F.centerVertex u ≠ F.extVertex e i := fun h ↦ by
  have heq := F.iso.injective (Subtype.ext h)
  cases heq

lemma MarkedCopy.extVertex_injective [DecidableEq U] {G : SimpleGraph U} [Fintype G.edgeSet]
    {k : ℕ} {hk : 2 ≤ k} {H : UniformHypergraph k V} (F : MarkedCopy G k hk H) :
    Function.Injective (fun p : ↥G.edgeFinset × Fin (k - 2) ↦ F.extVertex p.1 p.2) :=
  fun _ _ h ↦ Sum.inr.inj (F.iso.injective (Subtype.ext h))

lemma MarkedCopy.mem_sub_verts_iff [DecidableEq U] {G : SimpleGraph U} [Fintype G.edgeSet]
    {k : ℕ} {hk : 2 ≤ k} {H : UniformHypergraph k V} (F : MarkedCopy G k hk H) {v : V} :
    v ∈ F.sub.verts ↔
      (∃ u : U, F.centerVertex u = v) ∨
        (∃ e : ↥G.edgeFinset, ∃ i : Fin (k - 2), F.extVertex e i = v) := by
  constructor
  · intro hv
    obtain ⟨z, hz⟩ := F.iso.surjective ⟨v, hv⟩
    rcases z with u | ⟨e, i⟩
    · exact Or.inl ⟨u, congrArg Subtype.val hz⟩
    · exact Or.inr ⟨e, i, congrArg Subtype.val hz⟩
  · rintro (⟨u, rfl⟩ | ⟨e, i, rfl⟩)
    · exact F.centerVertex_mem_verts u
    · exact F.extVertex_mem_verts e i

/-- The image hyperedge in `H` of an edge `e` of `G` under `F`. -/
def MarkedCopy.edgeImage [DecidableEq U] {G : SimpleGraph U} [Fintype G.edgeSet] {k : ℕ}
    {hk : 2 ≤ k} {H : UniformHypergraph k V} (F : MarkedCopy G k hk H)
    (e : ↥G.edgeFinset) : Finset V :=
  (extEdge G k e).map ⟨fun z ↦ (F.iso z).1, fun _ _ h ↦ F.iso.injective (Subtype.ext h)⟩

lemma MarkedCopy.edgeImage_eq_map [DecidableEq U] {G : SimpleGraph U} [Fintype G.edgeSet]
    {k : ℕ} {hk : 2 ≤ k} {H : UniformHypergraph k V} (F : MarkedCopy G k hk H)
    (e : ↥G.edgeFinset) :
    F.edgeImage e =
      (extEdge G k e |>.map F.iso.toEquiv.toEmbedding).map
        ⟨Subtype.val, Subtype.val_injective⟩ := by
  ext v
  simp only [MarkedCopy.edgeImage, Finset.mem_map, Function.Embedding.coeFn_mk]
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact ⟨F.iso z, ⟨z, hz, rfl⟩, rfl⟩
  · rintro ⟨y, ⟨z, hz, rfl⟩, rfl⟩
    exact ⟨z, hz, rfl⟩

lemma MarkedCopy.edgeImage_mem_sub_edges [DecidableEq U] {G : SimpleGraph U} [Fintype G.edgeSet]
    {k : ℕ} {hk : 2 ≤ k} {H : UniformHypergraph k V} (F : MarkedCopy G k hk H)
    (e : ↥G.edgeFinset) : F.edgeImage e ∈ F.sub.edges := by
  rw [MarkedCopy.edgeImage_eq_map, ← Subhypergraph.mem_toUniform_edges_iff]
  exact F.iso.map_mem_edges_iff.mpr ((mem_kExtension_edges_iff G hk).mpr ⟨e, rfl⟩)

lemma MarkedCopy.edgeImage_mem_edges [DecidableEq U] {G : SimpleGraph U} [Fintype G.edgeSet]
    {k : ℕ} {hk : 2 ≤ k} {H : UniformHypergraph k V} (F : MarkedCopy G k hk H)
    (e : ↥G.edgeFinset) : F.edgeImage e ∈ H.edges :=
  F.sub.edges_subset (F.edgeImage_mem_sub_edges e)

lemma MarkedCopy.card_edgeImage [DecidableEq U] {G : SimpleGraph U} [Fintype G.edgeSet]
    {k : ℕ} {hk : 2 ≤ k} {H : UniformHypergraph k V} (F : MarkedCopy G k hk H)
    (e : ↥G.edgeFinset) : #(F.edgeImage e) = k :=
  H.edge_card _ (F.edgeImage_mem_edges e)

lemma MarkedCopy.edgeImage_subset_verts [DecidableEq U] {G : SimpleGraph U} [Fintype G.edgeSet]
    {k : ℕ} {hk : 2 ≤ k} {H : UniformHypergraph k V} (F : MarkedCopy G k hk H)
    (e : ↥G.edgeFinset) : F.edgeImage e ⊆ F.sub.verts :=
  F.sub.edge_subset_verts _ (F.edgeImage_mem_sub_edges e)

lemma MarkedCopy.mem_edgeImage_iff [DecidableEq U] {G : SimpleGraph U} [Fintype G.edgeSet]
    {k : ℕ} {hk : 2 ≤ k} {H : UniformHypergraph k V} (F : MarkedCopy G k hk H)
    (e : ↥G.edgeFinset) {v : V} :
    v ∈ F.edgeImage e ↔ ∃ z ∈ extEdge G k e, (F.iso z).1 = v := by
  rw [MarkedCopy.edgeImage, Finset.mem_map]
  rfl

@[simp]
lemma MarkedCopy.centerVertex_mem_edgeImage_iff [DecidableEq U] {G : SimpleGraph U}
    [Fintype G.edgeSet] {k : ℕ} {hk : 2 ≤ k} {H : UniformHypergraph k V}
    (F : MarkedCopy G k hk H) {u : U} {e : ↥G.edgeFinset} :
    F.centerVertex u ∈ F.edgeImage e ↔ u ∈ e.1 := by
  rw [MarkedCopy.mem_edgeImage_iff]
  constructor
  · rintro ⟨z, hz, hzv⟩
    have hzu : z = Sum.inl u := F.iso.injective (Subtype.ext hzv)
    subst hzu
    exact (mem_extEdge_left_iff G k).mp hz
  · intro hu
    exact ⟨Sum.inl u, (mem_extEdge_left_iff G k).mpr hu, rfl⟩

@[simp]
lemma MarkedCopy.extVertex_mem_edgeImage_iff [DecidableEq U] {G : SimpleGraph U}
    [Fintype G.edgeSet] {k : ℕ} {hk : 2 ≤ k} {H : UniformHypergraph k V}
    (F : MarkedCopy G k hk H) {e' e : ↥G.edgeFinset} {i : Fin (k - 2)} :
    F.extVertex e' i ∈ F.edgeImage e ↔ e' = e := by
  rw [MarkedCopy.mem_edgeImage_iff]
  constructor
  · rintro ⟨z, hz, hzv⟩
    have hze : z = Sum.inr (e', i) := F.iso.injective (Subtype.ext hzv)
    subst hze
    exact (mem_extEdge_right_iff G k).mp hz
  · intro heq
    subst heq
    exact ⟨Sum.inr (e', i), (mem_extEdge_right_iff G k).mpr rfl, rfl⟩

lemma MarkedCopy.exists_edgeImage_eq_of_mem_sub_edges [DecidableEq U] {G : SimpleGraph U}
    [Fintype G.edgeSet] {k : ℕ} {hk : 2 ≤ k} {H : UniformHypergraph k V}
    (F : MarkedCopy G k hk H) {f : Finset V} (hf : f ∈ F.sub.edges) :
    ∃ e : ↥G.edgeFinset, F.edgeImage e = f := by
  classical
  have hsub : f ⊆ F.sub.verts := F.sub.edge_subset_verts f hf
  let f₀ : Finset ↥F.sub.verts := f.subtype (· ∈ F.sub.verts)
  have hf₀_map : f₀.map ⟨Subtype.val, Subtype.val_injective⟩ = f := by
    ext v
    simp only [f₀, Finset.mem_map, Function.Embedding.coeFn_mk]
    exact ⟨fun ⟨x, hx, hxv⟩ ↦ hxv ▸ (Finset.mem_subtype.mp hx),
      fun hv ↦ ⟨⟨v, hsub hv⟩, Finset.mem_subtype.mpr hv, rfl⟩⟩
  have hf₀_edge : f₀ ∈ F.sub.toUniform.edges :=
    (F.sub.mem_toUniform_edges_iff).mpr (hf₀_map ▸ hf)
  have hpre : f₀.map F.iso.symm.toEquiv.toEmbedding ∈ (kExtension G k hk).edges := by
    rw [F.iso.symm.map_mem_edges_iff]
    exact hf₀_edge
  rcases (mem_kExtension_edges_iff G hk).mp hpre with ⟨e, he⟩
  refine ⟨e, ?_⟩
  rw [MarkedCopy.edgeImage_eq_map, he, TauCeti.UniformHypergraph.Iso.symm_toEquiv]
  have hcancel : (f₀.map F.iso.toEquiv.symm.toEmbedding).map F.iso.toEquiv.toEmbedding = f₀ := by
    ext x; simp
  rw [hcancel, hf₀_map]

/-- The **center** `C(F)` of a marked copy `F` of `F^{(k)}(G)` in `H`. -/
def MarkedCopy.centerGraph [DecidableEq U] [Fintype U] {G : SimpleGraph U} [Fintype G.edgeSet]
    {k : ℕ} {hk : 2 ≤ k} {H : UniformHypergraph k V} (F : MarkedCopy G k hk H) :
    CenterGraph V where
  verts := Finset.univ.map ⟨F.centerVertex, F.centerVertex_injective⟩
  adj x y := ∃ u v : U, G.Adj u v ∧ F.centerVertex u = x ∧ F.centerVertex v = y
  symm := ⟨fun _ _ ⟨u, v, huv, hu, hv⟩ ↦ ⟨v, u, huv.symm, hv, hu⟩⟩
  loopless := ⟨fun _ ⟨_, _, huv, hu, hv⟩ ↦
    huv.ne (F.centerVertex_injective (hu.trans hv.symm))⟩
  adj_verts _ _ := fun ⟨u, v, _, hu, hv⟩ ↦
    ⟨hu ▸ Finset.mem_map_of_mem _ (Finset.mem_univ u),
     hv ▸ Finset.mem_map_of_mem _ (Finset.mem_univ v)⟩

@[simp]
lemma MarkedCopy.mem_centerGraph_verts_iff [DecidableEq U] [Fintype U] {G : SimpleGraph U}
    [Fintype G.edgeSet] {k : ℕ} {hk : 2 ≤ k} {H : UniformHypergraph k V}
    (F : MarkedCopy G k hk H) {x : V} :
    x ∈ F.centerGraph.verts ↔ ∃ u : U, F.centerVertex u = x := by
  simp [MarkedCopy.centerGraph]

lemma MarkedCopy.centerGraph_verts_subset_sub_verts [DecidableEq U] [Fintype U]
    {G : SimpleGraph U} [Fintype G.edgeSet] {k : ℕ} {hk : 2 ≤ k} {H : UniformHypergraph k V}
    (F : MarkedCopy G k hk H) : F.centerGraph.verts ⊆ F.sub.verts := fun _ hx ↦ by
  rcases F.mem_centerGraph_verts_iff.mp hx with ⟨u, rfl⟩
  exact F.centerVertex_mem_verts u

lemma MarkedCopy.centerGraph_adj_iff [DecidableEq U] [Fintype U] {G : SimpleGraph U}
    [Fintype G.edgeSet] {k : ℕ} {hk : 2 ≤ k} {H : UniformHypergraph k V}
    (F : MarkedCopy G k hk H) {x y : V} :
    F.centerGraph.adj x y ↔ ∃ u v : U, G.Adj u v ∧ F.centerVertex u = x ∧ F.centerVertex v = y :=
  Iff.rfl

@[simp]
lemma MarkedCopy.centerGraph_adj_centerVertex [DecidableEq U] [Fintype U] {G : SimpleGraph U}
    [Fintype G.edgeSet] {k : ℕ} {hk : 2 ≤ k} {H : UniformHypergraph k V}
    (F : MarkedCopy G k hk H) {u v : U} :
    F.centerGraph.adj (F.centerVertex u) (F.centerVertex v) ↔ G.Adj u v :=
  ⟨fun ⟨_, _, huv', hu', hv'⟩ ↦
    (F.centerVertex_injective hu') ▸ (F.centerVertex_injective hv') ▸ huv',
   fun huv ↦ ⟨u, v, huv, rfl, rfl⟩⟩

lemma MarkedCopy.mem_centerGraph_neighbors_iff [DecidableEq U] [Fintype U] [Fintype V]
    {G : SimpleGraph U} [Fintype G.edgeSet] {k : ℕ} {hk : 2 ≤ k} {H : UniformHypergraph k V}
    (F : MarkedCopy G k hk H) {u : U} {w : V} :
    w ∈ F.centerGraph.neighbors (F.centerVertex u) ↔ ∃ v : U, G.Adj u v ∧ F.centerVertex v = w := by
  rw [CenterGraph.mem_neighbors_iff, MarkedCopy.centerGraph_adj_iff]
  constructor
  · rintro ⟨u', v', huv', hu', hv'⟩
    exact ⟨v', F.centerVertex_injective hu' ▸ huv', hv'⟩
  · rintro ⟨v, huv, hv⟩
    exact ⟨u, v, huv, rfl, hv⟩

lemma MarkedCopy.mem_centerGraph_edgeFinset_iff [DecidableEq U] [Fintype U]
    [Fintype V] {G : SimpleGraph U} [Fintype G.edgeSet] {k : ℕ} {hk : 2 ≤ k}
    {H : UniformHypergraph k V} (F : MarkedCopy G k hk H) {p : Finset V} :
    p ∈ F.centerGraph.edgeFinset ↔
      ∃ e : ↥G.edgeFinset, e.1.toFinset.map ⟨F.centerVertex, F.centerVertex_injective⟩ = p := by
  classical
  rw [CenterGraph.mem_edgeFinset_iff]
  constructor
  · rintro ⟨x, y, hxy, rfl⟩
    rcases F.centerGraph_adj_iff.mp hxy with ⟨u, v, huv, rfl, rfl⟩
    refine ⟨⟨s(u, v), G.mem_edgeFinset.mpr huv⟩, ?_⟩
    ext w
    simp [Sym2.mem_toFinset]
    tauto
  · rintro ⟨⟨e, he⟩, rfl⟩
    induction e using Sym2.ind with | _ u v
    have huv : G.Adj u v := G.mem_edgeFinset.mp he
    refine ⟨F.centerVertex u, F.centerVertex v, F.centerGraph_adj_centerVertex.mpr huv, ?_⟩
    ext w
    simp [Sym2.mem_toFinset]
    tauto

lemma MarkedCopy.card_centerGraph_verts [DecidableEq U] [Fintype U] {G : SimpleGraph U}
    [Fintype G.edgeSet] {k : ℕ} {hk : 2 ≤ k} {H : UniformHypergraph k V}
    (F : MarkedCopy G k hk H) : #F.centerGraph.verts = Fintype.card U := by
  rw [MarkedCopy.centerGraph, Finset.card_map, Finset.card_univ]

lemma MarkedCopy.card_sub_verts [DecidableEq U] [Fintype U] {G : SimpleGraph U}
    [Fintype G.edgeSet] {k : ℕ} {hk : 2 ≤ k} {H : UniformHypergraph k V}
    (F : MarkedCopy G k hk H) :
    #F.sub.verts = Fintype.card U + #G.edgeFinset * (k - 2) := by
  rw [← card_extVertex G k, ← Fintype.card_coe]
  exact Fintype.card_congr F.iso.toEquiv.symm

lemma MarkedCopy.card_sub_verts_le [DecidableEq U] [Fintype U] {G : SimpleGraph U}
    [Fintype G.edgeSet] {k : ℕ} {hk : 2 ≤ k} {H : UniformHypergraph k V}
    (F : MarkedCopy G k hk H) :
    #F.sub.verts ≤ Fintype.card U + (Fintype.card U).choose 2 * (k - 2) := by
  rw [F.card_sub_verts]
  refine Nat.add_le_add_left (Nat.mul_le_mul_right _ ?_) _
  calc #G.edgeFinset
      ≤ #(⊤ : SimpleGraph U).edgeFinset := by
        classical
        exact Finset.card_le_card fun e he ↦ by
          induction e using Sym2.ind with | _ u v
          simpa using (G.mem_edgeFinset.mp he).ne
    _ = (Fintype.card U).choose 2 := SimpleGraph.card_edgeFinset_top_eq_card_choose_two

/-- Push a `MarkedCopy` forward along an edge inclusion `H.edges ⊆ H'.edges`. -/
def MarkedCopy.mono [DecidableEq U] {G : SimpleGraph U} [Fintype G.edgeSet] {k : ℕ}
    {hk : 2 ≤ k} {H H' : UniformHypergraph k V} (F : MarkedCopy G k hk H)
    (h : H.edges ⊆ H'.edges) : MarkedCopy G k hk H' where
  sub := F.sub.mono h
  iso := F.iso.trans ⟨Equiv.refl _, fun e _ ↦ by
    rw [Subhypergraph.mem_toUniform_edges_iff, Subhypergraph.mem_toUniform_edges_iff,
      Subhypergraph.mono_edges]
    simp⟩

@[simp]
lemma MarkedCopy.mono_sub_verts [DecidableEq U] {G : SimpleGraph U} [Fintype G.edgeSet]
    {k : ℕ} {hk : 2 ≤ k} {H H' : UniformHypergraph k V} (F : MarkedCopy G k hk H)
    (h : H.edges ⊆ H'.edges) : (F.mono h).sub.verts = F.sub.verts := rfl

@[simp]
lemma MarkedCopy.mono_centerVertex [DecidableEq U] {G : SimpleGraph U} [Fintype G.edgeSet]
    {k : ℕ} {hk : 2 ≤ k} {H H' : UniformHypergraph k V} (F : MarkedCopy G k hk H)
    (h : H.edges ⊆ H'.edges) (u : U) : (F.mono h).centerVertex u = F.centerVertex u := by
  dsimp only [MarkedCopy.centerVertex, MarkedCopy.mono]
  rw [TauCeti.UniformHypergraph.Iso.trans_apply]
  rfl

@[simp]
lemma MarkedCopy.mono_extVertex [DecidableEq U] {G : SimpleGraph U} [Fintype G.edgeSet]
    {k : ℕ} {hk : 2 ≤ k} {H H' : UniformHypergraph k V} (F : MarkedCopy G k hk H)
    (h : H.edges ⊆ H'.edges) (e : ↥G.edgeFinset) (i : Fin (k - 2)) :
    (F.mono h).extVertex e i = F.extVertex e i := by
  dsimp only [MarkedCopy.extVertex, MarkedCopy.mono]
  rw [TauCeti.UniformHypergraph.Iso.trans_apply]
  rfl

@[simp]
lemma MarkedCopy.mono_centerGraph [DecidableEq U] [Fintype U] {G : SimpleGraph U}
    [Fintype G.edgeSet] {k : ℕ} {hk : 2 ≤ k} {H H' : UniformHypergraph k V}
    (F : MarkedCopy G k hk H) (h : H.edges ⊆ H'.edges) :
    (F.mono h).centerGraph = F.centerGraph := by
  ext x y <;> simp [MarkedCopy.centerGraph]

/-- Pull a `MarkedCopy` in `H'` back into `H` when all its edges already belong to `H`. -/
def MarkedCopy.pullback [DecidableEq U] {G : SimpleGraph U} [Fintype G.edgeSet] {k : ℕ}
    {hk : 2 ≤ k} {H H' : UniformHypergraph k V} (F : MarkedCopy G k hk H')
    (h : F.sub.edges ⊆ H.edges) : MarkedCopy G k hk H where
  sub := ⟨F.sub.verts, F.sub.edges, h, F.sub.edge_subset_verts⟩
  iso := F.iso.trans ⟨Equiv.refl _, fun e _ ↦ by
    rw [Subhypergraph.mem_toUniform_edges_iff, Subhypergraph.mem_toUniform_edges_iff]
    simp⟩

@[simp]
lemma MarkedCopy.pullback_centerVertex [DecidableEq U] {G : SimpleGraph U} [Fintype G.edgeSet]
    {k : ℕ} {hk : 2 ≤ k} {H H' : UniformHypergraph k V} (F : MarkedCopy G k hk H')
    (h : F.sub.edges ⊆ H.edges) (u : U) :
    (F.pullback h).centerVertex u = F.centerVertex u := by
  dsimp only [MarkedCopy.centerVertex, MarkedCopy.pullback]
  rw [TauCeti.UniformHypergraph.Iso.trans_apply]
  rfl

@[simp]
lemma MarkedCopy.pullback_centerGraph [DecidableEq U] [Fintype U] {G : SimpleGraph U}
    [Fintype G.edgeSet] {k : ℕ} {hk : 2 ≤ k} {H H' : UniformHypergraph k V}
    (F : MarkedCopy G k hk H') (h : F.sub.edges ⊆ H.edges) :
    (F.pullback h).centerGraph = F.centerGraph := by
  ext x y <;> simp [MarkedCopy.centerGraph]

/-- Two vertices `v ∈ V(F)` and `v' ∈ V(F')` play the same role if they share the same position
in `F^{(k)}(G)`. -/
def playsSameRole [DecidableEq U] {G : SimpleGraph U} [Fintype G.edgeSet] {k : ℕ}
    {hk : 2 ≤ k} {H H' : UniformHypergraph k V} (F : MarkedCopy G k hk H)
    (F' : MarkedCopy G k hk H') (v v' : V) : Prop :=
  ∃ z : ExtVertex G k, (F.iso z).1 = v ∧ (F'.iso z).1 = v'

/-- Two center pairs `p ∈ E(C(F))` and `p' ∈ E(C(F'))` play the same role if they are the images
of the same edge `e ∈ E(G)`. -/
def playsSamePairRole [DecidableEq U] {G : SimpleGraph U} [Fintype G.edgeSet] {k : ℕ}
    {hk : 2 ≤ k} {H H' : UniformHypergraph k V} (F : MarkedCopy G k hk H)
    (F' : MarkedCopy G k hk H') (p p' : Finset V) : Prop :=
  ∃ e : ↥G.edgeFinset,
    p = e.1.toFinset.map ⟨F.centerVertex, F.centerVertex_injective⟩ ∧
    p' = e.1.toFinset.map ⟨F'.centerVertex, F'.centerVertex_injective⟩

end MarkedCopies

/-! ### Center families `𝒞(H)`, center edges `E(𝒞(H))`, matchings, and good vertices -/

section CenterFamilies

variable {U V : Type*} [DecidableEq U] [Fintype U]

/-- The family `𝒞(H)` of center graphs of all copies of `F^{(k)}(G)` in `H`. -/
def centerFamily (G : SimpleGraph U) [Fintype G.edgeSet] (k : ℕ) (hk : 2 ≤ k)
    (H : UniformHypergraph k V) : Set (CenterGraph V) :=
  { C : CenterGraph V | ∃ F : MarkedCopy G k hk H, F.centerGraph = C }

@[simp]
lemma mem_centerFamily_iff {G : SimpleGraph U} [Fintype G.edgeSet] {k : ℕ} {hk : 2 ≤ k}
    {H : UniformHypergraph k V} {C : CenterGraph V} :
    C ∈ centerFamily G k hk H ↔ ∃ F : MarkedCopy G k hk H, F.centerGraph = C := Iff.rfl

lemma centerFamily_mono {G : SimpleGraph U} [Fintype G.edgeSet] {k : ℕ} {hk : 2 ≤ k}
    {H H' : UniformHypergraph k V} (h : H.edges ⊆ H'.edges) :
    centerFamily G k hk H ⊆ centerFamily G k hk H' := fun _ ⟨F, hF⟩ ↦
  ⟨F.mono h, by simpa using hF⟩

/-- The collection `E(𝒞(H)) ⊆ V^{(2)}` of all pairs appearing as an edge in some center
`C ∈ 𝒞(H)`. -/
noncomputable def centerEdges [Fintype V] (G : SimpleGraph U) [Fintype G.edgeSet] (k : ℕ)
    (hk : 2 ≤ k) (H : UniformHypergraph k V) : Finset (Finset V) := by
  classical
  exact (Finset.univ.powersetCard 2).filter fun p ↦
    ∃ C ∈ centerFamily G k hk H, p ∈ C.edgeFinset

lemma centerEdges_def [Fintype V] (G : SimpleGraph U) [Fintype G.edgeSet] (k : ℕ) (hk : 2 ≤ k)
    (H : UniformHypergraph k V) :
    centerEdges G k hk H = by
      classical
      exact (Finset.univ.powersetCard 2).filter fun p ↦
        ∃ C ∈ centerFamily G k hk H, p ∈ C.edgeFinset := rfl

lemma mem_centerEdges_iff [Fintype V] {G : SimpleGraph U} [Fintype G.edgeSet] {k : ℕ}
    {hk : 2 ≤ k} {H : UniformHypergraph k V} {p : Finset V} :
    p ∈ centerEdges G k hk H ↔ ∃ C ∈ centerFamily G k hk H, p ∈ C.edgeFinset := by
  classical
  rw [centerEdges_def, Finset.mem_filter, Finset.mem_powersetCard]
  refine ⟨fun h ↦ h.2, fun ⟨C, hCF, hpC⟩ ↦ ?_⟩
  exact ⟨⟨Finset.subset_univ _, (C.edgeFinset_subset hpC |> Finset.mem_powersetCard.mp).2⟩,
    C, hCF, hpC⟩

lemma mem_centerEdges_iff_markedCopy [Fintype V] {G : SimpleGraph U} [Fintype G.edgeSet] {k : ℕ}
    {hk : 2 ≤ k} {H : UniformHypergraph k V} {p : Finset V} :
    p ∈ centerEdges G k hk H ↔ ∃ F : MarkedCopy G k hk H, p ∈ F.centerGraph.edgeFinset := by
  rw [mem_centerEdges_iff]
  exact ⟨fun ⟨_, ⟨F, rfl⟩, hp⟩ ↦ ⟨F, hp⟩, fun ⟨F, hp⟩ ↦ ⟨F.centerGraph, ⟨F, rfl⟩, hp⟩⟩

lemma card_eq_two_of_mem_centerEdges [Fintype V] {G : SimpleGraph U} [Fintype G.edgeSet] {k : ℕ}
    {hk : 2 ≤ k} {H : UniformHypergraph k V} {p : Finset V} (hp : p ∈ centerEdges G k hk H) :
    #p = 2 := by
  classical
  rw [centerEdges_def, Finset.mem_filter, Finset.mem_powersetCard] at hp
  exact hp.1.2

lemma pair_mem_centerEdges_iff [Fintype V] [DecidableEq V] {G : SimpleGraph U} [Fintype G.edgeSet]
    {k : ℕ} {hk : 2 ≤ k} {H : UniformHypergraph k V} {x y : V} :
    {x, y} ∈ centerEdges G k hk H ↔ ∃ C ∈ centerFamily G k hk H, C.adj x y := by
  rw [mem_centerEdges_iff]
  simp only [CenterGraph.mem_edgeFinset_pair]

lemma centerEdges_mono [Fintype V] {G : SimpleGraph U} [Fintype G.edgeSet] {k : ℕ}
    {hk : 2 ≤ k} {H H' : UniformHypergraph k V} (h : H.edges ⊆ H'.edges) :
    centerEdges G k hk H ⊆ centerEdges G k hk H' := fun _ hp ↦ by
  rcases mem_centerEdges_iff.mp hp with ⟨C, hCF, hpC⟩
  exact mem_centerEdges_iff.mpr ⟨C, centerFamily_mono h hCF, hpC⟩

/-- A family `M` of pairwise disjoint `(k - 2)`-sets forming a matching in the link of `p` in `H`.
-/
def IsPairMatching {k : ℕ} [DecidableEq V] (H : UniformHypergraph k V) (p : Finset V)
    (M : Finset (Finset V)) : Prop :=
  (∀ u ∈ M, #u = k - 2 ∧ Disjoint u p ∧ u ∪ p ∈ H.edges) ∧
    (M : Set (Finset V)).PairwiseDisjoint id

lemma isPairMatching_empty {k : ℕ} [DecidableEq V] (H : UniformHypergraph k V) (p : Finset V) :
    IsPairMatching H p ∅ :=
  ⟨fun _ h ↦ (Finset.notMem_empty _ h).elim, by simp⟩

omit [DecidableEq U] [Fintype U] in
lemma isPairMatching_iff {k : ℕ} [DecidableEq V] {H : UniformHypergraph k V} {p : Finset V}
    {M : Finset (Finset V)} :
    IsPairMatching H p M ↔
      (∀ u ∈ M, #u = k - 2 ∧ Disjoint u p ∧ u ∪ p ∈ H.edges) ∧
        (M : Set (Finset V)).PairwiseDisjoint id := Iff.rfl

/-- The matching degree `d^{\mathrm{match}}_H(p)` of a pair `p`: the maximum size of a matching
of `(k - 2)`-sets `u` disjoint from `p` with `u ∪ p ∈ E(H)`. -/
noncomputable def pairMatchDegree {k : ℕ} [Fintype V] [DecidableEq V]
    (H : UniformHypergraph k V) (p : Finset V) : ℕ := by
  classical
  have hne : (Finset.univ.filter (IsPairMatching H p)).Nonempty :=
    ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_univ _, isPairMatching_empty H p⟩⟩
  exact ((Finset.univ.filter (IsPairMatching H p)).image Finset.card).max' (hne.image _)

lemma pairMatchDegree_def {k : ℕ} [Fintype V] [DecidableEq V]
    (H : UniformHypergraph k V) (p : Finset V) :
    pairMatchDegree H p = by
      classical
      have hne : (Finset.univ.filter (IsPairMatching H p)).Nonempty :=
        ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_univ _, isPairMatching_empty H p⟩⟩
      exact ((Finset.univ.filter (IsPairMatching H p)).image Finset.card).max'
        (hne.image _) := rfl

lemma le_pairMatchDegree_of_isPairMatching {k : ℕ} [Fintype V] [DecidableEq V]
    {H : UniformHypergraph k V} {p : Finset V} {M : Finset (Finset V)}
    (hM : IsPairMatching H p M) : #M ≤ pairMatchDegree H p := by
  classical
  rw [pairMatchDegree_def]
  exact Finset.le_max' _ _
    (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hM⟩))

lemma exists_isPairMatching_card_eq_pairMatchDegree {k : ℕ} [Fintype V] [DecidableEq V]
    (H : UniformHypergraph k V) (p : Finset V) :
    ∃ M : Finset (Finset V), IsPairMatching H p M ∧ #M = pairMatchDegree H p := by
  classical
  have hne : (Finset.univ.filter (IsPairMatching H p)).Nonempty :=
    ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_univ _, isPairMatching_empty H p⟩⟩
  have hmax : pairMatchDegree H p ∈
      (Finset.univ.filter (IsPairMatching H p)).image Finset.card :=
    Finset.max'_mem _ (hne.image _)
  rcases Finset.mem_image.mp hmax with ⟨M, hMf, hMc⟩
  exact ⟨M, (Finset.mem_filter.mp hMf).2, hMc⟩

lemma pairMatchDegree_mono {k : ℕ} [Fintype V] [DecidableEq V]
    {H H' : UniformHypergraph k V} (h : H.edges ⊆ H'.edges) (p : Finset V) :
    pairMatchDegree H p ≤ pairMatchDegree H' p := by
  obtain ⟨M, ⟨hM_mem, hM_disj⟩, hM_card⟩ := exists_isPairMatching_card_eq_pairMatchDegree H p
  rw [← hM_card]
  exact le_pairMatchDegree_of_isPairMatching
    ⟨fun u hu ↦ ⟨(hM_mem u hu).1, (hM_mem u hu).2.1, h (hM_mem u hu).2.2⟩, hM_disj⟩

lemma pairMatchDegree_ge_of_subset {k : ℕ} {α : Type*} (hk : 3 ≤ k) [Fintype V] [DecidableEq V]
    {H : UniformHypergraph k V} {p : Finset V} {I : Finset α}
    {f : α → Finset V} (hf_inj : Set.InjOn f I)
    (hf : ∀ i ∈ I, #(f i) = k - 2 ∧ Disjoint (f i) p ∧ f i ∪ p ∈ H.edges)
    (hdisj : (I : Set α).PairwiseDisjoint f) :
    #I ≤ pairMatchDegree H p := by
  classical
  have hf_match : IsPairMatching H p (I.image f) := by
    refine ⟨fun u hu ↦ ?_, fun u hu v hv huv ↦ ?_⟩
    · rcases Finset.mem_image.mp hu with ⟨i, hi, rfl⟩
      exact hf i hi
    · rcases Finset.mem_image.mp hu with ⟨i, hi, rfl⟩
      rcases Finset.mem_image.mp hv with ⟨j, hj, rfl⟩
      have hij : i ≠ j := fun heq ↦ huv (heq ▸ rfl)
      exact hdisj hi hj hij
  have hcard : #(I.image f) = #I := Finset.card_image_of_injOn hf_inj
  have hk_sub : 0 < k - 2 := by omega
  exact hcard ▸ le_pairMatchDegree_of_isPairMatching hf_match

/-- A vertex `v ∈ V` is `(c, H)`-good if there are at least `c` distinct vertices `w ∈ V` such
that `{v, w} ∈ E(𝒞(H))`. -/
def IsGoodVertex [Fintype V] (G : SimpleGraph U) [Fintype G.edgeSet] (k : ℕ) (hk : 2 ≤ k)
    (c : ℕ) (H : UniformHypergraph k V) (v : V) : Prop := by
  classical
  exact c ≤ #(Finset.univ.filter fun w : V ↦ ({v, w} : Finset V) ∈ centerEdges G k hk H)

lemma isGoodVertex_iff [Fintype V] [DecidableEq V] {G : SimpleGraph U} [Fintype G.edgeSet]
    {k : ℕ} {hk : 2 ≤ k} {c : ℕ} {H : UniformHypergraph k V} {v : V} :
    IsGoodVertex G k hk c H v ↔
      c ≤ #(Finset.univ.filter fun w : V ↦ ({v, w} : Finset V) ∈ centerEdges G k hk H) := by
  dsimp only [IsGoodVertex]
  convert Iff.rfl

/-- The set `V_H^{\mathrm{good}}` of good vertices. -/
noncomputable def goodVertices [Fintype V] (G : SimpleGraph U) [Fintype G.edgeSet] (k : ℕ)
    (hk : 2 ≤ k) (c : ℕ) (H : UniformHypergraph k V) : Finset V := by
  classical
  exact Finset.univ.filter fun v ↦ IsGoodVertex G k hk c H v

omit [DecidableEq U] [Fintype U] in
@[simp]
lemma mem_goodVertices_iff [Fintype V] [DecidableEq U] [Fintype U] {G : SimpleGraph U}
    [Fintype G.edgeSet] {k : ℕ} {hk : 2 ≤ k} {c : ℕ} {H : UniformHypergraph k V} {v : V} :
    v ∈ goodVertices G k hk c H ↔ IsGoodVertex G k hk c H v := by
  classical simp [goodVertices]

omit [DecidableEq U] [Fintype U] in
lemma IsGoodVertex.mono [Fintype V] [DecidableEq U] [Fintype U] {G : SimpleGraph U}
    [Fintype G.edgeSet] {k : ℕ} {hk : 2 ≤ k} {c : ℕ} {H H' : UniformHypergraph k V}
    (h : H.edges ⊆ H'.edges) {v : V} (hv : IsGoodVertex G k hk c H v) :
    IsGoodVertex G k hk c H' v := by
  classical
  refine hv.trans (Finset.card_le_card fun w hw ↦ ?_)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
  exact centerEdges_mono h hw

end CenterFamilies

/-! ### Canonical copy reconstruction `markedCopyOfCenter` and swap-compatibility -/

section CanonicalConstruction

variable {U V : Type*} [DecidableEq U] [Fintype U] [DecidableEq V]

/-- Construct a `MarkedCopy G k hk H` from an injective center map `π : U → V` and pairwise
disjoint `(k - 2)`-sets `y e` disjoint from `Finset.univ.image π` such that
`(e.1.toFinset.image π) ∪ y e ∈ H.edges` for every `e : ↥G.edgeFinset`. -/
noncomputable def markedCopyOfCenter {G : SimpleGraph U} [Fintype G.edgeSet] {k : ℕ} (hk : 2 ≤ k)
    {H : UniformHypergraph k V} (π : U → V) (hπ : Function.Injective π)
    (y : ↥G.edgeFinset → Finset V)
    (hy_card : ∀ e : ↥G.edgeFinset, #(y e) = k - 2)
    (hy_disj_center : ∀ e : ↥G.edgeFinset, Disjoint (y e) (Finset.univ.image π))
    (hy_disj : (Set.univ : Set ↥G.edgeFinset).PairwiseDisjoint y)
    (hy_edges : ∀ e : ↥G.edgeFinset, e.1.toFinset.image π ∪ y e ∈ H.edges) :
    MarkedCopy G k hk H := by
  classical
  have hy_fintype : ∀ e : ↥G.edgeFinset, Fintype.card ↥(y e) = k - 2 := fun e ↦ by
    simpa [Fintype.card_coe] using hy_card e
  let extEquiv : ∀ e : ↥G.edgeFinset, Fin (k - 2) ≃ ↥(y e) :=
    fun e ↦ (Fintype.equivFinOfCardEq (hy_fintype e)).symm
  let verts : Finset V := Finset.univ.image π ∪ Finset.univ.biUnion y
  let edges : Finset (Finset V) :=
    Finset.univ.image fun e : ↥G.edgeFinset ↦ e.1.toFinset.image π ∪ y e
  have hedges_sub : edges ⊆ H.edges := fun f hf ↦ by
    rcases Finset.mem_image.mp hf with ⟨e, _, rfl⟩
    exact hy_edges e
  have hedge_verts : ∀ f ∈ edges, f ⊆ verts := fun f hf v hv ↦ by
    rcases Finset.mem_image.mp hf with ⟨e, _, rfl⟩
    rcases Finset.mem_union.mp hv with hv_c | hv_y
    · rcases Finset.mem_image.mp hv_c with ⟨u, _, rfl⟩
      exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ u))
    · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨e, Finset.mem_univ e, hv_y⟩)
  let S : Subhypergraph k H := ⟨verts, edges, hedges_sub, hedge_verts⟩
  let toV : ExtVertex G k → V := fun z ↦ match z with
    | Sum.inl u => π u
    | Sum.inr (e, i) => (extEquiv e i).1
  have htoV_mem : ∀ z : ExtVertex G k, toV z ∈ S.verts := fun z ↦ by
    rcases z with u | ⟨e, i⟩
    · exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ u))
    · exact Finset.mem_union_right _
        (Finset.mem_biUnion.mpr ⟨e, Finset.mem_univ e, (extEquiv e i).2⟩)
  have htoV_inj : Function.Injective toV := fun z₁ z₂ h ↦ by
    rcases z₁ with u₁ | ⟨e₁, i₁⟩ <;> rcases z₂ with u₂ | ⟨e₂, i₂⟩
    · exact congrArg Sum.inl (hπ h)
    · exfalso
      dsimp only [toV] at h
      have hmem : π u₁ ∈ y e₂ := h ▸ (extEquiv e₂ i₂).2
      exact Finset.disjoint_left.mp (hy_disj_center e₂) hmem
        (Finset.mem_image_of_mem _ (Finset.mem_univ u₁))
    · exfalso
      dsimp only [toV] at h
      have hmem : π u₂ ∈ y e₁ := h.symm ▸ (extEquiv e₁ i₁).2
      exact Finset.disjoint_left.mp (hy_disj_center e₁) hmem
        (Finset.mem_image_of_mem _ (Finset.mem_univ u₂))
    · dsimp only [toV] at h
      have he : e₁ = e₂ := by
        by_contra hne
        have hmem₁ : (extEquiv e₁ i₁).1 ∈ y e₁ := (extEquiv e₁ i₁).2
        have hmem₂ : (extEquiv e₁ i₁).1 ∈ y e₂ := h ▸ (extEquiv e₂ i₂).2
        exact Finset.disjoint_left.mp (hy_disj (Set.mem_univ e₁) (Set.mem_univ e₂) hne) hmem₁ hmem₂
      subst he
      have hi : i₁ = i₂ := (extEquiv e₁).injective (Subtype.ext h)
      exact congrArg (fun j ↦ Sum.inr (e₁, j)) hi
  let toSub : ExtVertex G k → ↥S.verts := fun z ↦ ⟨toV z, htoV_mem z⟩
  have htoSub_inj : Function.Injective toSub := fun _ _ h ↦ htoV_inj (congrArg Subtype.val h)
  have htoSub_surj : Function.Surjective toSub := fun ⟨v, hv⟩ ↦ by
    rcases Finset.mem_union.mp hv with hv_c | hv_y
    · rcases Finset.mem_image.mp hv_c with ⟨u, _, rfl⟩
      exact ⟨Sum.inl u, rfl⟩
    · rcases Finset.mem_biUnion.mp hv_y with ⟨e, _, hve⟩
      obtain ⟨i, hi⟩ := (extEquiv e).surjective ⟨v, hve⟩
      exact ⟨Sum.inr (e, i), Subtype.ext
        (by dsimp only [toSub, toV]; exact congrArg Subtype.val hi)⟩
  have htoSub_bij : Function.Bijective toSub := ⟨htoSub_inj, htoSub_surj⟩
  let φ : ExtVertex G k ≃ ↥S.verts := Equiv.ofBijective toSub htoSub_bij
  have hφ_val : ∀ z : ExtVertex G k, (φ z).1 = toV z := fun _ ↦ rfl
  have hext_image : ∀ e : ↥G.edgeFinset,
      ((extEdge G k e).map φ.toEmbedding).map ⟨Subtype.val, Subtype.val_injective⟩ =
        e.1.toFinset.image π ∪ y e := fun e ↦ by
    ext v
    simp only [Finset.mem_map, Function.Embedding.coeFn_mk, Finset.mem_union,
      Finset.mem_image, Sym2.mem_toFinset]
    constructor
    · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
      rw [hφ_val]
      rcases z with u | ⟨e', i⟩
      · exact Or.inl ⟨u, (mem_extEdge_left_iff G k).mp hz, rfl⟩
      · have hee' : e' = e := (mem_extEdge_right_iff G k).mp hz
        subst hee'
        exact Or.inr (extEquiv e' i).2
    · rintro (⟨u, hu, rfl⟩ | hvy)
      · exact ⟨φ (Sum.inl u), ⟨Sum.inl u, (mem_extEdge_left_iff G k).mpr hu, rfl⟩, rfl⟩
      · obtain ⟨i, hi⟩ := (extEquiv e).surjective ⟨v, hvy⟩
        refine ⟨φ (Sum.inr (e, i)), ⟨Sum.inr (e, i), (mem_extEdge_right_iff G k).mpr rfl, rfl⟩, ?_⟩
        rw [hφ_val]
        exact congrArg Subtype.val hi
  let iso : (kExtension G k hk).Iso S.toUniform :=
    { toEquiv := φ
      mem_edges_iff := fun f _ ↦ by
        rw [mem_kExtension_edges_iff, Subhypergraph.mem_toUniform_edges_iff]
        constructor
        · rintro ⟨e, rfl⟩
          rw [hext_image e]
          exact Finset.mem_image_of_mem _ (Finset.mem_univ e)
        · intro hf
          rcases Finset.mem_image.mp hf with ⟨e, _, hfe⟩
          refine ⟨e, ?_⟩
          apply Finset.map_injective φ.toEmbedding
          apply Finset.map_injective ⟨Subtype.val, Subtype.val_injective⟩
          rw [hext_image e, hfe] }
  exact ⟨S, iso⟩

@[simp]
lemma markedCopyOfCenter_centerVertex {G : SimpleGraph U} [Fintype G.edgeSet] {k : ℕ}
    (hk : 2 ≤ k) {H : UniformHypergraph k V} (π : U → V) (hπ : Function.Injective π)
    (y : ↥G.edgeFinset → Finset V) (hy_card : ∀ e, #(y e) = k - 2)
    (hy_disj_center : ∀ e, Disjoint (y e) (Finset.univ.image π))
    (hy_disj : (Set.univ : Set ↥G.edgeFinset).PairwiseDisjoint y)
    (hy_edges : ∀ e, e.1.toFinset.image π ∪ y e ∈ H.edges) (u : U) :
    (markedCopyOfCenter hk π hπ y hy_card hy_disj_center hy_disj hy_edges).centerVertex u = π u :=
  rfl

@[simp]
lemma markedCopyOfCenter_centerGraph_verts {G : SimpleGraph U} [Fintype G.edgeSet] {k : ℕ}
    (hk : 2 ≤ k) {H : UniformHypergraph k V} (π : U → V) (hπ : Function.Injective π)
    (y : ↥G.edgeFinset → Finset V) (hy_card : ∀ e, #(y e) = k - 2)
    (hy_disj_center : ∀ e, Disjoint (y e) (Finset.univ.image π))
    (hy_disj : (Set.univ : Set ↥G.edgeFinset).PairwiseDisjoint y)
    (hy_edges : ∀ e, e.1.toFinset.image π ∪ y e ∈ H.edges) :
    (markedCopyOfCenter hk π hπ y hy_card hy_disj_center hy_disj hy_edges).centerGraph.verts =
      Finset.univ.image π := by
  ext v; simp [MarkedCopy.centerGraph]

lemma markedCopyOfCenter_centerGraph_adj_iff {G : SimpleGraph U} [Fintype G.edgeSet] {k : ℕ}
    (hk : 2 ≤ k) {H : UniformHypergraph k V} (π : U → V) (hπ : Function.Injective π)
    (y : ↥G.edgeFinset → Finset V) (hy_card : ∀ e, #(y e) = k - 2)
    (hy_disj_center : ∀ e, Disjoint (y e) (Finset.univ.image π))
    (hy_disj : (Set.univ : Set ↥G.edgeFinset).PairwiseDisjoint y)
    (hy_edges : ∀ e, e.1.toFinset.image π ∪ y e ∈ H.edges) {v₁ v₂ : V} :
    (markedCopyOfCenter hk π hπ y hy_card hy_disj_center hy_disj hy_edges).centerGraph.adj
      v₁ v₂ ↔ ∃ u₁ u₂ : U, G.Adj u₁ u₂ ∧ π u₁ = v₁ ∧ π u₂ = v₂ := by
  simp [MarkedCopy.centerGraph]

lemma markedCopyOfCenter_extVertex_mem {G : SimpleGraph U} [Fintype G.edgeSet] {k : ℕ}
    (hk : 2 ≤ k) {H : UniformHypergraph k V} (π : U → V) (hπ : Function.Injective π)
    (y : ↥G.edgeFinset → Finset V) (hy_card : ∀ e, #(y e) = k - 2)
    (hy_disj_center : ∀ e, Disjoint (y e) (Finset.univ.image π))
    (hy_disj : (Set.univ : Set ↥G.edgeFinset).PairwiseDisjoint y)
    (hy_edges : ∀ e, e.1.toFinset.image π ∪ y e ∈ H.edges)
    (e : ↥G.edgeFinset) (i : Fin (k - 2)) :
    (markedCopyOfCenter hk π hπ y hy_card hy_disj_center hy_disj hy_edges).extVertex e i ∈ y e := by
  let F := markedCopyOfCenter hk π hπ y hy_card hy_disj_center hy_disj hy_edges
  have hmem_edge : F.extVertex e i ∈ F.edgeImage e :=
    (MarkedCopy.extVertex_mem_edgeImage_iff F).mpr rfl
  have hmem_sub : F.edgeImage e ∈ F.sub.edges := F.edgeImage_mem_sub_edges e
  change F.edgeImage e ∈ Finset.univ.image (fun e' : ↥G.edgeFinset ↦ e'.1.toFinset.image π ∪ y e')
    at hmem_sub
  rcases Finset.mem_image.mp hmem_sub with ⟨e', _, he'⟩
  have hee' : e' = e := by
    apply Subtype.ext
    ext u
    have hu : π u ∈ F.edgeImage e ↔ u ∈ e.1 := by
      rw [← markedCopyOfCenter_centerVertex hk π hπ y hy_card hy_disj_center hy_disj hy_edges u]
      exact F.centerVertex_mem_edgeImage_iff
    rw [← he', Finset.mem_union] at hu
    constructor
    · intro hu'
      exact hu.mp (Or.inl (Finset.mem_image_of_mem _ (Sym2.mem_toFinset.mpr hu')))
    · intro hu_e
      rcases hu.mpr hu_e with h_img | h_y
      · rcases Finset.mem_image.mp h_img with ⟨u', hu', hπeq⟩
        exact (hπ hπeq) ▸ Sym2.mem_toFinset.mp hu'
      · exact False.elim (Finset.disjoint_left.mp (hy_disj_center e') h_y
          (Finset.mem_image_of_mem _ (Finset.mem_univ u)))
  rw [hee'] at he'
  rw [← he', Finset.mem_union] at hmem_edge
  rcases hmem_edge with h_img | h_y
  · rcases Finset.mem_image.mp h_img with ⟨u, _, hu⟩
    exact False.elim (F.centerVertex_ne_extVertex u e i hu)
  · exact h_y

lemma markedCopyOfCenter_sub_verts {G : SimpleGraph U} [Fintype G.edgeSet] {k : ℕ}
    (hk : 2 ≤ k) {H : UniformHypergraph k V} (π : U → V) (hπ : Function.Injective π)
    (y : ↥G.edgeFinset → Finset V) (hy_card : ∀ e, #(y e) = k - 2)
    (hy_disj_center : ∀ e, Disjoint (y e) (Finset.univ.image π))
    (hy_disj : (Set.univ : Set ↥G.edgeFinset).PairwiseDisjoint y)
    (hy_edges : ∀ e, e.1.toFinset.image π ∪ y e ∈ H.edges) {v : V} :
    v ∈ (markedCopyOfCenter hk π hπ y hy_card hy_disj_center hy_disj hy_edges).sub.verts ↔
      (∃ u : U, π u = v) ∨ (∃ e : ↥G.edgeFinset, v ∈ y e) := by
  rw [MarkedCopy.mem_sub_verts_iff]
  simp only [markedCopyOfCenter_centerVertex]
  refine or_congr_right ⟨?_, ?_⟩
  · rintro ⟨e, i, rfl⟩
    exact ⟨e, markedCopyOfCenter_extVertex_mem hk π hπ y hy_card hy_disj_center
      hy_disj hy_edges e i⟩
  · rintro ⟨e, hvy⟩
    have hmem : v ∈
        (markedCopyOfCenter hk π hπ y hy_card hy_disj_center hy_disj hy_edges).sub.verts := by
      dsimp only [markedCopyOfCenter]
      exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨e, Finset.mem_univ e, hvy⟩)
    rcases (markedCopyOfCenter hk π hπ y hy_card hy_disj_center hy_disj
      hy_edges).mem_sub_verts_iff.mp hmem with ⟨u, hu⟩ | ⟨e', i, he'⟩
    · exfalso
      rw [markedCopyOfCenter_centerVertex] at hu
      exact Finset.disjoint_left.mp (hy_disj_center e) hvy
        (hu ▸ Finset.mem_image_of_mem _ (Finset.mem_univ u))
    · exact ⟨e', i, he'⟩

/-- If `F'` has center map `Equiv.swap x y ∘ F.centerVertex` for `x ∈ V(C(F))` and
`y ∉ V(C(F))`, then `C(F') = C(F)[x → y]`. -/
lemma replaceCenter_centerGraph_of_swap {G : SimpleGraph U} [Fintype G.edgeSet] {k : ℕ}
    {hk : 2 ≤ k} {H H' : UniformHypergraph k V} (F : MarkedCopy G k hk H)
    (F' : MarkedCopy G k hk H') {x y : V} (hx : x ∈ F.centerGraph.verts)
    (hy : y ∉ F.centerGraph.verts)
    (hmap : ∀ u : U, F'.centerVertex u = Equiv.swap x y (F.centerVertex u)) :
    F'.centerGraph = replaceCenter F.centerGraph x y hy := by
  classical
  have hy_not_center : ∀ u : U, F.centerVertex u ≠ y := fun u h ↦
    hy (F.mem_centerGraph_verts_iff.mpr ⟨u, h⟩)
  obtain ⟨ux, hux⟩ := F.mem_centerGraph_verts_iff.mp hx
  refine CenterGraph.ext ?_ (funext fun v ↦ funext fun w ↦ propext ?_)
  · ext z
    rw [MarkedCopy.mem_centerGraph_verts_iff, replaceCenter_mem_verts_iff,
      F.mem_centerGraph_verts_iff]
    constructor
    · rintro ⟨u, hzu⟩
      rw [hmap u] at hzu
      by_cases hux' : F.centerVertex u = x
      · left; exact hzu.symm.trans (by rw [hux', Equiv.swap_apply_left])
      · have hnez : z ≠ x := by
          rw [← hzu, Equiv.swap_apply_of_ne_of_ne hux' (hy_not_center u)]
          exact hux'
        right
        exact ⟨hnez, u, by rw [← hzu, Equiv.swap_apply_of_ne_of_ne hux' (hy_not_center u)]⟩
    · rintro (rfl | ⟨hzx, u, hzu⟩)
      · exact ⟨ux, by rw [hmap ux, hux, Equiv.swap_apply_left]⟩
      · have hne_y : F.centerVertex u ≠ y := hy_not_center u
        have hne_x : F.centerVertex u ≠ x := fun h ↦ hzx (hzu.symm.trans h)
        exact ⟨u, by rw [hmap u, Equiv.swap_apply_of_ne_of_ne hne_x hne_y, hzu]⟩
  · rw [MarkedCopy.centerGraph_adj_iff]
    change (∃ u₁ u₂, G.Adj u₁ u₂ ∧ F'.centerVertex u₁ = v ∧ F'.centerVertex u₂ = w) ↔
      (v ≠ x ∧ w ≠ x ∧ F.centerGraph.adj v w) ∨ (v = y ∧ F.centerGraph.adj x w) ∨
        (w = y ∧ F.centerGraph.adj x v)
    simp only [MarkedCopy.centerGraph_adj_iff]
    constructor
    · rintro ⟨u₁, u₂, hadj, hv, hw⟩
      rw [hmap u₁] at hv
      rw [hmap u₂] at hw
      have hne₁ : F.centerVertex u₁ ≠ y := hy_not_center u₁
      have hne₂ : F.centerVertex u₂ ≠ y := hy_not_center u₂
      by_cases hx₁ : F.centerVertex u₁ = x
      · have hx₂ : F.centerVertex u₂ ≠ x := fun h ↦
          hadj.ne (F.centerVertex_injective (hx₁.trans h.symm))
        have hvy : v = y := by rw [← hv, hx₁, Equiv.swap_apply_left]
        have hwu : F.centerVertex u₂ = w := by
          rw [← hw, Equiv.swap_apply_of_ne_of_ne hx₂ hne₂]
        exact Or.inr (Or.inl ⟨hvy, u₁, u₂, hadj, hx₁, hwu⟩)
      · by_cases hx₂ : F.centerVertex u₂ = x
        · have hwy : w = y := by rw [← hw, hx₂, Equiv.swap_apply_left]
          have hvu : F.centerVertex u₁ = v := by
            rw [← hv, Equiv.swap_apply_of_ne_of_ne hx₁ hne₁]
          exact Or.inr (Or.inr ⟨hwy, u₂, u₁, hadj.symm, hx₂, hvu⟩)
        · have hvu : F.centerVertex u₁ = v := by
            rw [← hv, Equiv.swap_apply_of_ne_of_ne hx₁ hne₁]
          have hwu : F.centerVertex u₂ = w := by
            rw [← hw, Equiv.swap_apply_of_ne_of_ne hx₂ hne₂]
          exact Or.inl ⟨hvu ▸ hx₁, hwu ▸ hx₂, u₁, u₂, hadj, hvu, hwu⟩
    · rintro (⟨hvx, hwx, u₁, u₂, hadj, rfl, rfl⟩ | ⟨rfl, u₁, u₂, hadj, hx₁, rfl⟩ |
        ⟨rfl, u₁, u₂, hadj, hx₁, rfl⟩)
      · exact ⟨u₁, u₂, hadj,
          by rw [hmap u₁, Equiv.swap_apply_of_ne_of_ne hvx (hy_not_center u₁)],
          by rw [hmap u₂, Equiv.swap_apply_of_ne_of_ne hwx (hy_not_center u₂)]⟩
      · have hx₂ : F.centerVertex u₂ ≠ x := fun h ↦
          hadj.ne (F.centerVertex_injective (hx₁.trans h.symm))
        exact ⟨u₁, u₂, hadj,
          by rw [hmap u₁, hx₁, Equiv.swap_apply_left],
          by rw [hmap u₂, Equiv.swap_apply_of_ne_of_ne hx₂ (hy_not_center u₂)]⟩
      · have hx₂ : F.centerVertex u₂ ≠ x := fun h ↦
          hadj.ne (F.centerVertex_injective (hx₁.trans h.symm))
        exact ⟨u₂, u₁, hadj.symm,
          by rw [hmap u₂, Equiv.swap_apply_of_ne_of_ne hx₂ (hy_not_center u₂)],
          by rw [hmap u₁, hx₁, Equiv.swap_apply_left]⟩

end CanonicalConstruction

/-! ### Non-degenerate intended-domain witness for `k = 3`, `G = K_3` -/

section Witness

private lemma k3_edge_trichotomy (e : ↥(⊤ : SimpleGraph (Fin 3)).edgeFinset) :
    ((0 : Fin 3) ∈ e.1 ∧ (1 : Fin 3) ∈ e.1 ∧ (2 : Fin 3) ∉ e.1) ∨
      ((0 : Fin 3) ∈ e.1 ∧ (2 : Fin 3) ∈ e.1 ∧ (1 : Fin 3) ∉ e.1) ∨
      ((1 : Fin 3) ∈ e.1 ∧ (2 : Fin 3) ∈ e.1 ∧ (0 : Fin 3) ∉ e.1) := by
  obtain ⟨e', he'⟩ := e
  induction e' using Sym2.ind with | _ a b
  have hne : a ≠ b := (⊤ : SimpleGraph (Fin 3)).not_isDiag_of_mem_edgeSet
    ((⊤ : SimpleGraph (Fin 3)).mem_edgeFinset.mp he')
  rcases a with ⟨a, ha⟩; rcases b with ⟨b, hb⟩
  match a, b with
  | 0, 0 => exact absurd rfl hne
  | 0, 1 => exact Or.inl ⟨by simp, by simp, by simp⟩
  | 0, 2 => exact Or.inr (Or.inl ⟨by simp, by simp, by simp⟩)
  | 1, 0 => exact Or.inl ⟨by simp, by simp, by simp⟩
  | 1, 1 => exact absurd rfl hne
  | 1, 2 => exact Or.inr (Or.inr ⟨by simp, by simp, by simp⟩)
  | 2, 0 => exact Or.inr (Or.inl ⟨by simp, by simp, by simp⟩)
  | 2, 1 => exact Or.inr (Or.inr ⟨by simp, by simp, by simp⟩)
  | 2, 2 => exact absurd rfl hne

private def k3CenterMap : Fin 3 → Fin 6 := Fin.castAdd 3

private lemma k3CenterMap_injective : Function.Injective k3CenterMap :=
  Fin.castAdd_injective 3 3

private def k3ExtMap (e : ↥(⊤ : SimpleGraph (Fin 3)).edgeFinset) : Finset (Fin 6) :=
  if (0 : Fin 3) ∈ e.1 ∧ (1 : Fin 3) ∈ e.1 then {3}
  else if (0 : Fin 3) ∈ e.1 ∧ (2 : Fin 3) ∈ e.1 then {4}
  else {5}

private lemma copyCount_pos_of_markedCopy {U V : Type*} [DecidableEq U] [Fintype V]
    {G : SimpleGraph U} [Fintype G.edgeSet] {k : ℕ} {hk : 2 ≤ k} {H : UniformHypergraph k V}
    (F : MarkedCopy G k hk H) :
    0 < copyCount (kExtension G k hk) H := by
  classical
  rw [copyCount_def, Finset.card_pos]
  exact ⟨F.sub, Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, UniformHypergraph.isIso_iff.mpr ⟨F.iso⟩⟩⟩

private lemma runningTime_complete_eq_zero {k : ℕ} {U V : Type*} [Fintype V]
    (F : UniformHypergraph k U) :
    runningTime F (UniformHypergraph.complete k V) = 0 := by
  refine Nat.le_zero.mp (runningTime_le_of_eq F (UniformHypergraph.complete k V) ?_)
  ext f
  simp only [bootstrapProcess_zero, bootstrapProcess_succ]
  constructor
  · intro hf; exact edges_subset_bootstrapStep F _ hf
  · intro hf
    rw [mem_bootstrapStep_edges_iff] at hf
    rcases hf with hfH | ⟨hf3, _⟩
    · exact hfH
    · exact UniformHypergraph.mem_edges_complete.mpr hf3

/-- Non-degenerate intended-domain witness: the complete `3`-uniform hypergraph on `6` vertices
contains a `MarkedCopy` of `F^{(3)}(K_3)`, and its `F^{(3)}(K_3)`-bootstrap percolation process
stabilizes immediately at `runningTime = 0`. -/
theorem exists_kExtension_K3_witness :
    let F := kExtension (⊤ : SimpleGraph (Fin 3)) 3 (by decide)
    let H := UniformHypergraph.complete 3 (Fin 6)
    Nonempty (MarkedCopy (⊤ : SimpleGraph (Fin 3)) 3 (by decide) H) ∧
      0 < copyCount F H ∧ runningTime F H = 0 := by
  intro F H
  have hmc : MarkedCopy (⊤ : SimpleGraph (Fin 3)) 3 (by decide) H := by
    refine markedCopyOfCenter (by decide) k3CenterMap k3CenterMap_injective k3ExtMap
      ?_ ?_ ?_ ?_
    · intro e
      rcases k3_edge_trichotomy e with ⟨h0, h1, h2⟩ | ⟨h0, h2, h1⟩ | ⟨h1, h2, h0⟩ <;>
        simp [k3ExtMap, h0, h1, h2]
    · intro e
      rw [Finset.disjoint_left]
      intro x hx hx_img
      rcases Finset.mem_image.mp hx_img with ⟨u, _, rfl⟩
      dsimp only [k3CenterMap] at hx
      rcases k3_edge_trichotomy e with ⟨h0, h1, h2⟩ | ⟨h0, h2, h1⟩ | ⟨h1, h2, h0⟩ <;>
        simp only [k3ExtMap, h0, h1, h2, and_self, and_false, false_and, ↓reduceIte,
          Finset.mem_singleton] at hx
      all_goals
        have hlt := Fin.castAdd_lt 3 u
        have hval := congrArg Fin.val hx
        simp only [Fin.val_castAdd] at hval
        change (u : ℕ) = _ at hval
        omega
    · intro e₁ _ e₂ _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro x hx₁ hx₂
      rcases k3_edge_trichotomy e₁ with ⟨h10, h11, h12⟩ | ⟨h10, h12, h11⟩ | ⟨h11, h12, h10⟩ <;>
        rcases k3_edge_trichotomy e₂ with ⟨h20, h21, h22⟩ | ⟨h20, h22, h21⟩ | ⟨h21, h22, h20⟩ <;>
        simp only [k3ExtMap, h10, h11, h12, h20, h21, h22, and_self, and_false, false_and,
          ↓reduceIte, Finset.mem_singleton] at hx₁ hx₂
      all_goals
        try (rw [hx₁] at hx₂; exact (by decide : (3 : Fin 6) ≠ 4) hx₂)
        try (rw [hx₁] at hx₂; exact (by decide : (3 : Fin 6) ≠ 5) hx₂)
        try (rw [hx₁] at hx₂; exact (by decide : (4 : Fin 6) ≠ 3) hx₂)
        try (rw [hx₁] at hx₂; exact (by decide : (4 : Fin 6) ≠ 5) hx₂)
        try (rw [hx₁] at hx₂; exact (by decide : (5 : Fin 6) ≠ 3) hx₂)
        try (rw [hx₁] at hx₂; exact (by decide : (5 : Fin 6) ≠ 4) hx₂)
      all_goals
        apply hne
        apply Subtype.ext
        ext a
        match a with
        | 0 => simp [h10, h20]
        | 1 => simp [h11, h21]
        | 2 => simp [h12, h22]
    · intro e
      rw [UniformHypergraph.mem_edges_complete]
      have hdisj : Disjoint (e.1.toFinset.image k3CenterMap) (k3ExtMap e) := by
        rw [Finset.disjoint_left]
        intro x hx₁ hx₂
        rcases Finset.mem_image.mp hx₁ with ⟨u, _, rfl⟩
        rcases k3_edge_trichotomy e with ⟨h0, h1, h2⟩ | ⟨h0, h2, h1⟩ | ⟨h1, h2, h0⟩ <;>
          simp only [k3ExtMap, h0, h1, h2, and_self, and_false, false_and, ↓reduceIte,
            Finset.mem_singleton] at hx₂
        all_goals
          have hlt := Fin.castAdd_lt 3 u
          have hval := congrArg Fin.val hx₂
          simp only [k3CenterMap, Fin.val_castAdd] at hval
          change (u : ℕ) = _ at hval
          omega
      rw [Finset.card_union_of_disjoint hdisj,
        Finset.card_image_of_injective _ k3CenterMap_injective,
        Sym2.card_toFinset_of_not_isDiag e.1
          ((⊤ : SimpleGraph (Fin 3)).not_isDiag_of_mem_edgeSet
            ((⊤ : SimpleGraph (Fin 3)).mem_edgeFinset.mp e.2))]
      rcases k3_edge_trichotomy e with ⟨h0, h1, h2⟩ | ⟨h0, h2, h1⟩ | ⟨h1, h2, h0⟩ <;>
        simp [k3ExtMap, h0, h1, h2]
  exact ⟨⟨hmc⟩, copyCount_pos_of_markedCopy hmc, runningTime_complete_eq_zero F⟩

end Witness

end Papers.arxiv_2604_04607

