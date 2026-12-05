module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kauê Cardoso, "Line Multigraphs of
   Hypergraphs" ("Line Multigraphs of General Hypergraphs"), arXiv:2601.09174v2 (2026-07-27),
   https://arxiv.org/abs/2601.09174. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_09174.MultigraphAdj
public import Papers.arxiv_2601_09174.Preliminaries

/-!
# Hypergraph Representations of Multigraphs, Reduction, and Uniformization

This module formalizes the hypergraph representation, reduction, and uniformization results from
Section 3 of Kauê Cardoso, "Line Multigraphs of General Hypergraphs" (`arXiv:2601.09174v2`,
`Line_Arxiv.tex`, lines 310–345): the unpadded incidence dual
(`dualHypergraph`) for multigraphs in which every vertex has at least two distinct neighbors, the
padded uniform incidence dual (`paddedDualHypergraph`) for connected loopless multigraphs of order
at least `3` (plus the empty multigraph), invariance of line multigraphs under degree-one vertex
removal (`removeVertex`), `k`-uniformization for all `k ≥ H.maxRank` (`uniformizeTo`) and
rank-preserving canonical uniformization (`uniformize`), and infinite non-isomorphic families
sharing a line multigraph (`padSingleEdge`), strictly inside `namespace Papers.arxiv_2601_09174`
under standard Lean axioms.

## Main declarations

- `dualHypergraph`, `HasAtLeastTwoDistinctNeighbors`, `dualHypergraph_isSimpleHypergraph`,
  `dualHypergraph_maxRank`, `dualHypergraph_isConnected`, `dualHypergraph_lineMultigraphIso`,
  `prop_all_multigraphs`: unpadded incidence-dual realization of finite loopless multigraphs in
  which every vertex has at least two distinct neighbors (, lines
  310–317).
- `paddedDualEdge`, `paddedDualHypergraph`, `paddedDualHypergraph_lineMultigraphIso`,
  `exists_simple_uniform_hypergraph_lineMultigraph_iso_of_connected`,
  `exists_simple_uniform_hypergraph_lineMultigraph_iso_of_empty`: padded uniform incidence-dual
  realization of connected loopless multigraphs with `3 ≤ (Graph.vertexSet G).ncard` (and `∅`).
- `removeVertex`, `removeVertex_edgeSet_eq_of_degree_one`, `removeVertex_isSimpleHypergraph`,
  `removeVertex_isConnected`, `lineMultigraphRemoveVertexIso`,
  `nonempty_iso_lineMultigraph_removeVertex`, `lem_remove_vertex`: degree-one vertex removal
  (, lines 324–334).
- `uniformizeToEdge`, `uniformizeTo`, `uniformizeTo_isUniform`, `uniformizeTo_maxRank`,
  `uniformizeTo_isSimpleHypergraph`, `uniformizeTo_isConnected`, `lineMultigraphUniformizeToIso`,
  `exists_k_uniform_hypergraph_lineMultigraph_iso`,
  `exists_connected_k_uniform_hypergraph_lineMultigraph_iso`, `uniformize`,
  `uniformize_isUniform`, `uniformize_isSimpleHypergraph`, `uniformize_isConnected`,
  `lineMultigraphUniformizeIso`, `exists_uniform_hypergraph_lineMultigraph_iso`,
  `exists_connected_uniform_hypergraph_lineMultigraph_iso`: `k`-uniform representation for all
  `k ≥ H.maxRank` (, lines 336–341).
- `padSingleEdge`, `padSingleEdge_order`, `padSingleEdge_isSimpleHypergraph`,
  `padSingleEdge_isConnected`, `lineMultigraphPadSingleEdgeIso`,
  `exists_infinite_nonIso_hypergraphs_same_lineMultigraph`,
  `exists_infinite_hypergraphs_same_lineMultigraph`: infinite non-isomorphic families sharing a
  line multigraph (, lines 343–345).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2601_09174

open scoped Finset Hypergraph Sym2

/-! ### 1. Generic Line-Multigraph Edge-Map Isomorphism -/

section EdgeMapLineMultigraphIso

variable {U W : Type*}

private noncomputable def setImageEquiv {X Y : Type*} {S : Set X} {T : Set Y} (f : X → Y)
    (hT : T = f '' S) (hinj : Set.InjOn f S) : S ≃ T :=
  Equiv.ofBijective (fun x ↦ ⟨f x.1, hT ▸ Set.mem_image_of_mem f x.2⟩)
    ⟨fun x y h ↦ Subtype.ext (hinj x.2 y.2 (Subtype.ext_iff.mp h)), fun y ↦ by
      have hy : y.1 ∈ f '' S := hT ▸ y.2
      obtain ⟨x, hx, hfx⟩ := hy
      exact ⟨⟨x, hx⟩, Subtype.ext hfx⟩⟩

private lemma setImageEquiv_coe {X Y : Type*} {S : Set X} {T : Set Y} (f : X → Y)
    (hT : T = f '' S) (hinj : Set.InjOn f S) (x : S) :
    (setImageEquiv f hT hinj x : Y) = f x.1 := (rfl)

private noncomputable def lineMultigraphEdgeMapIso {G : Hypergraph U} {H : Hypergraph W}
    (f : Set U → Set W) (ι : U → W) (hE : E(H) = f '' E(G))
    (hinj : Set.InjOn f E(G)) (hι : Function.Injective ι)
    (hinter : ∀ {e₁ e₂ : Set U}, e₁ ∈ E(G) → e₂ ∈ E(G) → e₁ ≠ e₂ →
      f e₁ ∩ f e₂ = ι '' (e₁ ∩ e₂)) :
    (lineMultigraph G).Iso (lineMultigraph H) := by
  have hvE : Graph.vertexSet (lineMultigraph H) = f '' Graph.vertexSet (lineMultigraph G) := by
    rw [lineMultigraph_vertexSet, lineMultigraph_vertexSet, hE]
  have hvinj : Set.InjOn f (Graph.vertexSet (lineMultigraph G)) :=
    (lineMultigraph_vertexSet G).symm ▸ hinj
  let toEdge : Graph.edgeSet (lineMultigraph G) → Graph.edgeSet (lineMultigraph H) := fun p ↦
    ⟨(p.1.1.map f, ι p.1.2), by
      obtain ⟨e₁, he₁, e₂, he₂, hne, hmem, hp1⟩ := (mem_lineMultigraph_edgeSet_iff G p.1).mp p.2
      refine (mem_lineMultigraph_edgeSet_iff H _).mpr
        ⟨f e₁, hE ▸ Set.mem_image_of_mem f he₁, f e₂, hE ▸ Set.mem_image_of_mem f he₂,
          fun h ↦ hne (hinj he₁ he₂ h), ?_, by simp [hp1, Sym2.map_mk]⟩
      rw [hinter he₁ he₂ hne]; exact ⟨p.1.2, hmem, rfl⟩⟩
  have hbij : Function.Bijective toEdge := by
    refine ⟨fun p₁ p₂ h ↦ ?_, fun q ↦ ?_⟩
    · obtain ⟨h1, h2⟩ := Prod.mk.inj (Subtype.ext_iff.mp h)
      obtain ⟨e₁, he₁, e₂, he₂, -, -, hp1⟩ := (mem_lineMultigraph_edgeSet_iff G p₁.1).mp p₁.2
      obtain ⟨d₁, hd₁, d₂, hd₂, -, -, hp2⟩ := (mem_lineMultigraph_edgeSet_iff G p₂.1).mp p₂.2
      change p₁.1.1.map f = p₂.1.1.map f at h1
      rw [hp1, hp2, Sym2.map_mk, Sym2.map_mk] at h1
      apply Subtype.ext; refine Prod.ext ?_ (hι h2)
      rcases Sym2.eq_iff.mp h1 with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · rw [hp1, hp2, hinj he₁ hd₁ ha, hinj he₂ hd₂ hb]
      · rw [hp1, hp2, hinj he₁ hd₂ ha, hinj he₂ hd₁ hb, Sym2.eq_swap]
    · obtain ⟨g₁, hg₁, g₂, hg₂, hne, hmem, hq1⟩ := (mem_lineMultigraph_edgeSet_iff H q.1).mp q.2
      rw [hE] at hg₁ hg₂
      obtain ⟨e₁, he₁, rfl⟩ := hg₁; obtain ⟨e₂, he₂, rfl⟩ := hg₂
      have he_ne : e₁ ≠ e₂ := fun h ↦ hne (congrArg f h)
      rw [hinter he₁ he₂ he_ne] at hmem
      obtain ⟨u, hu, heq⟩ := hmem
      refine ⟨⟨(s(e₁, e₂), u),
        (mem_lineMultigraph_edgeSet_iff G _).mpr ⟨e₁, he₁, e₂, he₂, he_ne, hu, rfl⟩⟩, ?_⟩
      apply Subtype.ext; refine Prod.ext ?_ heq
      change (s(e₁, e₂)).map f = q.1.1
      rw [Sym2.map_mk]; exact hq1.symm
  refine ⟨setImageEquiv f hvE hvinj, Equiv.ofBijective toEdge hbij, fun p x y ↦ ?_⟩
  rw [lineMultigraph_isLink_iff, lineMultigraph_isLink_iff, Equiv.ofBijective_apply,
    setImageEquiv_coe, setImageEquiv_coe]
  change (f x.1 ∈ E(H) ∧ f y.1 ∈ E(H) ∧ f x.1 ≠ f y.1 ∧
      ι p.1.2 ∈ f x.1 ∩ f y.1 ∧ p.1.1.map f = s(f x.1, f y.1)) ↔ _
  constructor
  · rintro ⟨-, -, hne', hmem', hp1'⟩
    have hxy_ne : x.1 ≠ y.1 := fun h ↦ hne' (congrArg f h)
    rw [hinter x.2 y.2 hxy_ne] at hmem'
    obtain ⟨w, hw, hw_eq⟩ := hmem'
    cases hι hw_eq
    refine ⟨x.2, y.2, hxy_ne, hw, ?_⟩
    obtain ⟨e₁, he₁, e₂, he₂, -, -, hp1⟩ := (mem_lineMultigraph_edgeSet_iff G p.1).mp p.2
    rw [hp1, Sym2.map_mk] at hp1'
    rcases Sym2.eq_iff.mp hp1' with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [hp1, hinj he₁ x.2 h1, hinj he₂ y.2 h2]
    · rw [hp1, hinj he₁ y.2 h1, hinj he₂ x.2 h2, Sym2.eq_swap]
  · rintro ⟨hx, hy, hne, hmem, hp1⟩
    refine ⟨hE ▸ Set.mem_image_of_mem f hx, hE ▸ Set.mem_image_of_mem f hy,
      fun h ↦ hne (hinj hx hy h), ?_, by rw [hp1, Sym2.map_mk]⟩
    rw [hinter hx hy hne]; exact ⟨p.1.2, hmem, rfl⟩

private lemma isConnected_of_padded_edges {H : Hypergraph U} (hconn : H.IsConnected)
    (hne : H.HasNonemptyEdges) {K : Hypergraph W} (f : Set U → Set W) (ι : U → W)
    (hV : ∀ x ∈ V(K), (∃ u ∈ V(H), ι u = x) ∨ ∃ e ∈ E(H), x ∈ f e)
    (hVi : ∀ u ∈ V(H), ι u ∈ V(K)) (hE : ∀ e ∈ E(H), f e ∈ E(K))
    (hmem : ∀ e ∈ E(H), ∀ u ∈ e, ι u ∈ f e) : K.IsConnected := by
  obtain ⟨⟨v₀, hv₀⟩, hreach⟩ := (Hypergraph.isConnected_def H).mp hconn
  have hwalk : ∀ ⦃u v : U⦄, H.VertReachable u v → K.VertReachable (ι u) (ι v) := by
    intro u v hr
    have hu : u ∈ V(H) := hr.mem_left
    have hrel : Relation.ReflTransGen H.Adj u v :=
      ((Hypergraph.vertReachable_def H u v).mp hr).2.2
    clear hr
    induction hrel with
    | refl => exact Hypergraph.VertReachable.refl (hVi u hu)
    | @tail a b _ hadj ih =>
      obtain ⟨e, he, ha, hb⟩ := hadj
      exact ih.trans (Hypergraph.VertReachable.of_mem_edgeSet (hE e he)
        (hmem e he a ha) (hmem e he b hb))
  have hto0 : ∀ x ∈ V(K), K.VertReachable (ι v₀) x := fun x hx ↦ by
    rcases hV x hx with ⟨u, hu, rfl⟩ | ⟨e, he, hxe⟩
    · exact hwalk (hreach hv₀ hu)
    · obtain ⟨w, hw⟩ := hne e he
      exact (hwalk (hreach hv₀ (H.mem_vertexSet_of_mem_edgeSet he hw))).trans
        (Hypergraph.VertReachable.of_mem_edgeSet (hE e he) (hmem e he w hw) hxe)
  exact (Hypergraph.isConnected_def K).mpr
    ⟨⟨ι v₀, hVi v₀ hv₀⟩, fun x hx y hy ↦ (hto0 x hx).symm.trans (hto0 y hy)⟩

private lemma isUniform_and_simple_of_ncard_eq {H : Hypergraph U} {r : ℕ} (hr : 2 ≤ r)
    (hfin : ∀ e ∈ E(H), e.Finite ∧ e.ncard = r) :
    H.IsUniform r ∧ IsSimpleHypergraph H := by
  have hu : H.IsUniform r := (Hypergraph.isUniform_def H r).mpr hfin
  refine ⟨hu, (isSimpleHypergraph_def H).mpr ⟨hu.hasNonemptyEdges (by omega),
    fun f hf ↦ ⟨hu.finite_of_mem hf, (hu.ncard_eq hf).symm ▸ hr⟩,
    fun f₁ hf₁ f₂ hf₂ hsub ↦ Set.eq_of_subset_of_ncard_le hsub
      (by rw [hu.ncard_eq hf₁, hu.ncard_eq hf₂]) (hu.finite_of_mem hf₂)⟩⟩

end EdgeMapLineMultigraphIso

/-! ### 2. Incidence-Dual Representations of Loopless Multigraphs -/

section IncidenceDualRepresentation

variable {α β : Type*}

private lemma ncard_Iio_eq (k : ℕ) : {j : ℕ | j < k}.ncard = k := by
  rw [show {j : ℕ | j < k} = (Finset.range k : Set ℕ) by ext; simp,
    Set.ncard_coe_finset, Finset.card_range]

private lemma finite_Iio_nat (k : ℕ) : {j : ℕ | j < k}.Finite :=
  (show {j : ℕ | j < k} = (Finset.range k : Set ℕ) by ext; simp) ▸ Finset.finite_toSet _

private noncomputable def incidenceDualLineMultigraphIso {G : Graph α β} [G.Loopless]
    {W : Type*} {H : Hypergraph W} (F : α → Set W) (ι : β → W)
    (hE : E(H) = F '' Graph.vertexSet G) (hinj : Set.InjOn F (Graph.vertexSet G))
    (hι : Function.Injective ι)
    (hinter : ∀ {u v : α}, u ≠ v → F u ∩ F v = ι '' graphLinkEdgeSet G u v) :
    (lineMultigraph H).Iso G := by
  have hvE : Graph.vertexSet (lineMultigraph H) = F '' Graph.vertexSet G :=
    (lineMultigraph_vertexSet _).trans hE
  let vEquiv := setImageEquiv F hvE hinj
  let invEdge : Graph.edgeSet G → Graph.edgeSet (lineMultigraph H) := fun e ↦
    have hex := (G.edge_mem_iff_exists_isLink e.1).mp e.2
    let u := Classical.choose hex
    let v := Classical.choose (Classical.choose_spec hex)
    have hl : G.IsLink e.1 u v := Classical.choose_spec (Classical.choose_spec hex)
    ⟨(s(F u, F v), ι e.1), by
      rw [mem_lineMultigraph_edgeSet_iff, hE]
      refine ⟨_, ⟨u, hl.left_mem, rfl⟩, _, ⟨v, hl.right_mem, rfl⟩,
        fun h ↦ hl.ne (hinj hl.left_mem hl.right_mem h), ?_, rfl⟩
      rw [hinter hl.ne]
      exact ⟨e.1, mem_graphLinkEdgeSet_iff.mpr hl, rfl⟩⟩
  have hbij : Function.Bijective invEdge := by
    refine ⟨fun e₁ e₂ h ↦ Subtype.ext <| hι (Prod.mk.inj (Subtype.ext_iff.mp h)).2, fun p ↦ ?_⟩
    obtain ⟨f₁, hf₁, f₂, hf₂, hne, hmem, hp1⟩ := (mem_lineMultigraph_edgeSet_iff _ p.1).mp p.2
    rw [hE] at hf₁ hf₂
    obtain ⟨u, _, rfl⟩ := hf₁; obtain ⟨v, _, rfl⟩ := hf₂
    have huv : u ≠ v := fun h ↦ hne (congrArg F h)
    rw [hinter huv] at hmem
    obtain ⟨e, hl, heq⟩ := hmem
    rw [mem_graphLinkEdgeSet_iff] at hl
    refine ⟨⟨e, hl.edge_mem⟩, ?_⟩
    have hex := (G.edge_mem_iff_exists_isLink e).mp hl.edge_mem
    set x₀ := Classical.choose hex
    set y₀ := Classical.choose (Classical.choose_spec hex)
    have hl_ch : G.IsLink e x₀ y₀ := Classical.choose_spec (Classical.choose_spec hex)
    apply Subtype.ext; refine Prod.ext ?_ heq
    change s(F x₀, F y₀) = p.1.1
    rcases hl_ch.eq_and_eq_or_eq_and_eq hl with ⟨hx, hy⟩ | ⟨hx, hy⟩
    · rw [hx, hy, hp1]
    · rw [hx, hy, Sym2.eq_swap, hp1]
  refine (@Graph.Iso.mk _ _ _ _ G (lineMultigraph H)
    vEquiv (Equiv.ofBijective invEdge hbij) fun e u v ↦ ?_).symm
  rw [lineMultigraph_isLink_iff, Equiv.ofBijective_apply, setImageEquiv_coe, setImageEquiv_coe, hE]
  have hex := (G.edge_mem_iff_exists_isLink e.1).mp e.2
  set x₀ := Classical.choose hex
  set y₀ := Classical.choose (Classical.choose_spec hex)
  have hl_ch : G.IsLink e.1 x₀ y₀ := Classical.choose_spec (Classical.choose_spec hex)
  change (_ ∧ _ ∧ F u.1 ≠ F v.1 ∧ ι e.1 ∈ F u.1 ∩ F v.1 ∧ s(F x₀, F y₀) = s(F u.1, F v.1)) ↔ _
  constructor
  · rintro ⟨-, -, _, _, hsym⟩
    rcases Sym2.eq_iff.mp hsym with ⟨hx, hy⟩ | ⟨hx, hy⟩
    · exact hinj hl_ch.left_mem u.2 hx ▸ hinj hl_ch.right_mem v.2 hy ▸ hl_ch
    · exact (hinj hl_ch.left_mem v.2 hx ▸ hinj hl_ch.right_mem u.2 hy ▸ hl_ch).symm
  · intro hl
    refine ⟨⟨u.1, u.2, rfl⟩, ⟨v.1, v.2, rfl⟩, fun h ↦ hl.ne (hinj u.2 v.2 h), ?_, ?_⟩
    · rw [hinter hl.ne]
      exact ⟨e.1, mem_graphLinkEdgeSet_iff.mpr hl, rfl⟩
    · rcases hl_ch.eq_and_eq_or_eq_and_eq hl with ⟨hx, hy⟩ | ⟨hx, hy⟩
      · rw [hx, hy]
      · rw [hx, hy, Sym2.eq_swap]

/-! #### 2a. Unpadded Incidence Dual -/

/-- The unpadded incidence-dual hypergraph of a multigraph `G`, with vertex set `Graph.edgeSet G`
and hyperedge set `{G.incidenceSet u | u ∈ Graph.vertexSet G}`. -/
def dualHypergraph (G : Graph α β) : Hypergraph β where
  vertexSet := Graph.edgeSet G
  edgeSet := G.incidenceSet '' Graph.vertexSet G
  subset_vertexSet_of_mem_edgeSet' := by
    rintro _ ⟨u, _, rfl⟩; exact G.incidenceSet_subset_edgeSet u

/-- Definitional unfolding of `dualHypergraph`. -/
lemma dualHypergraph_def (G : Graph α β) :
    dualHypergraph G =
      { vertexSet := Graph.edgeSet G
        edgeSet := G.incidenceSet '' Graph.vertexSet G
        subset_vertexSet_of_mem_edgeSet' := fun _ ⟨u, _, h⟩ ↦
          h ▸ G.incidenceSet_subset_edgeSet u } := (rfl)

/-- The vertex set of `dualHypergraph G` is `Graph.edgeSet G`. -/
@[simp] theorem dualHypergraph_vertexSet (G : Graph α β) :
    V(dualHypergraph G) = Graph.edgeSet G := (rfl)

/-- The hyperedge set of `dualHypergraph G` is `G.incidenceSet '' Graph.vertexSet G`. -/
theorem dualHypergraph_edgeSet (G : Graph α β) :
    E(dualHypergraph G) = G.incidenceSet '' Graph.vertexSet G := (rfl)

/-- A multigraph `G` satisfies `HasAtLeastTwoDistinctNeighbors G` if every vertex `u ∈ V(G)`
is adjacent to at least two distinct vertices. -/
def HasAtLeastTwoDistinctNeighbors (G : Graph α β) : Prop :=
  ∀ u ∈ Graph.vertexSet G, ∃ v w : α, v ≠ w ∧ G.Adj u v ∧ G.Adj u w

/-- Definitional unfolding of `HasAtLeastTwoDistinctNeighbors`. -/
lemma hasAtLeastTwoDistinctNeighbors_def (G : Graph α β) :
    HasAtLeastTwoDistinctNeighbors G ↔
      ∀ u ∈ Graph.vertexSet G, ∃ v w : α, v ≠ w ∧ G.Adj u v ∧ G.Adj u w := Iff.rfl

/-- Characterization of `HasAtLeastTwoDistinctNeighbors`. -/
theorem hasAtLeastTwoDistinctNeighbors_iff (G : Graph α β) :
    HasAtLeastTwoDistinctNeighbors G ↔
      ∀ u ∈ Graph.vertexSet G, ∃ v w : α, v ≠ w ∧ G.Adj u v ∧ G.Adj u w := Iff.rfl

private lemma incidenceSet_two_edges_of_hasAtLeastTwoDistinctNeighbors {G : Graph α β}
    (htwo : HasAtLeastTwoDistinctNeighbors G) {u : α} (hu : u ∈ Graph.vertexSet G) :
    ∃ v w : α, ∃ e₁ e₂ : β, v ≠ w ∧ e₁ ≠ e₂ ∧ G.IsLink e₁ u v ∧ G.IsLink e₂ u w := by
  obtain ⟨v, w, hvw, ⟨e₁, he₁⟩, ⟨e₂, he₂⟩⟩ := htwo u hu
  exact ⟨v, w, e₁, e₂, hvw, fun h ↦ hvw (he₁.right_unique (h ▸ he₂)), he₁, he₂⟩

private lemma eq_of_incidenceSet_subset_of_hasAtLeastTwoDistinctNeighbors {G : Graph α β}
    (htwo : HasAtLeastTwoDistinctNeighbors G) {u z : α} (hu : u ∈ Graph.vertexSet G)
    (hsub : G.incidenceSet u ⊆ G.incidenceSet z) : u = z := by
  by_contra huz
  obtain ⟨v, w, e₁, e₂, hvw, -, he₁, he₂⟩ :=
    incidenceSet_two_edges_of_hasAtLeastTwoDistinctNeighbors htwo hu
  have hz₁ : z = u ∨ z = v :=
    ((G.mem_incidenceSet z e₁).mp
      (hsub ((G.mem_incidenceSet u e₁).mpr he₁.inc_left))).eq_or_eq_of_isLink he₁
  have hz₂ : z = u ∨ z = w :=
    ((G.mem_incidenceSet z e₂).mp
      (hsub ((G.mem_incidenceSet u e₂).mpr he₂.inc_left))).eq_or_eq_of_isLink he₂
  rcases hz₁ with rfl | rfl
  · exact huz rfl
  · rcases hz₂ with rfl | hzw
    · exact huz rfl
    · exact hvw hzw

private lemma incidenceSet_injOn_of_hasAtLeastTwoDistinctNeighbors {G : Graph α β}
    (htwo : HasAtLeastTwoDistinctNeighbors G) :
    Set.InjOn G.incidenceSet (Graph.vertexSet G) := fun _ hu _ _ heq ↦
  eq_of_incidenceSet_subset_of_hasAtLeastTwoDistinctNeighbors htwo hu heq.subset

private lemma incidenceSet_inter_of_ne {G : Graph α β} {u v : α} (huv : u ≠ v) :
    G.incidenceSet u ∩ G.incidenceSet v = id '' graphLinkEdgeSet G u v := by
  ext e
  simp only [Set.mem_inter_iff, Graph.mem_incidenceSet, Set.image_id, mem_graphLinkEdgeSet_iff]
  constructor
  · rintro ⟨hu, hv⟩
    exact (hv.eq_or_eq_of_isLink hu.isLink_other).elim
      (fun hvu ↦ absurd hvu.symm huv) (fun h ↦ h ▸ hu.isLink_other)
  · intro hl
    exact ⟨hl.inc_left, hl.inc_right⟩

/-- If `Graph.edgeSet G` is finite and every vertex of `G` has at least two distinct neighbors,
then `dualHypergraph G` is a simple hypergraph. -/
theorem dualHypergraph_isSimpleHypergraph {G : Graph α β}
    (hE : (Graph.edgeSet G).Finite) (htwo : HasAtLeastTwoDistinctNeighbors G) :
    IsSimpleHypergraph (dualHypergraph G) := by
  rw [isSimpleHypergraph_def, dualHypergraph_edgeSet]
  refine ⟨?_, ?_, ?_⟩
  · rintro _ ⟨u, hu, rfl⟩
    obtain ⟨_, _, e₁, _, -, -, he₁, -⟩ :=
      incidenceSet_two_edges_of_hasAtLeastTwoDistinctNeighbors htwo hu
    exact ⟨e₁, (G.mem_incidenceSet u e₁).mpr he₁.inc_left⟩
  · rintro _ ⟨u, hu, rfl⟩
    have hfin : (G.incidenceSet u).Finite := hE.subset (G.incidenceSet_subset_edgeSet u)
    obtain ⟨_, _, e₁, e₂, -, he_ne, he₁, he₂⟩ :=
      incidenceSet_two_edges_of_hasAtLeastTwoDistinctNeighbors htwo hu
    have hsub : ({e₁, e₂} : Set β) ⊆ G.incidenceSet u := by
      rintro e (rfl | rfl)
      · exact (G.mem_incidenceSet u _).mpr he₁.inc_left
      · exact (G.mem_incidenceSet u _).mpr he₂.inc_left
    exact ⟨hfin, (Set.ncard_pair he_ne).symm.trans_le (Set.ncard_le_ncard hsub hfin)⟩
  · rintro _ ⟨u, hu, rfl⟩ _ ⟨w, _, rfl⟩ hsub
    rw [eq_of_incidenceSet_subset_of_hasAtLeastTwoDistinctNeighbors htwo hu hsub]

/-- For every loopless multigraph `G`, `(dualHypergraph G).maxRank = graphMaxDegree G`. -/
theorem dualHypergraph_maxRank {G : Graph α β} [G.Loopless] :
    (dualHypergraph G).maxRank = graphMaxDegree G := by
  rw [Hypergraph.maxRank_def, graphMaxDegree_def, dualHypergraph_edgeSet]
  congr 1; ext d
  simp only [Set.mem_image]
  constructor
  · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩
    refine ⟨u, hu, ?_⟩
    rw [graphDegree_eq_incidenceCount, Graph.incidenceCount_def]
  · rintro ⟨u, hu, rfl⟩
    refine ⟨G.incidenceSet u, ⟨u, hu, rfl⟩, ?_⟩
    rw [graphDegree_eq_incidenceCount, Graph.incidenceCount_def]

private lemma dualHypergraph_vertReachable_of_walk {G : Graph α β} {a b : α}
    (p : G.Walk a b) {e₁ e₂ : β} (he₁ : G.Inc e₁ a) (he₂ : G.Inc e₂ b) :
    (dualHypergraph G).VertReachable e₁ e₂ := by
  induction p generalizing e₁ with
  | nil =>
    obtain ⟨_, hw⟩ := he₁
    exact Hypergraph.VertReachable.of_mem_edgeSet
      (show G.incidenceSet _ ∈ E(dualHypergraph G) from ⟨_, hw.left_mem, rfl⟩)
      ((G.mem_incidenceSet _ _).mpr hw.inc_left) ((G.mem_incidenceSet _ _).mpr he₂)
  | @cons x _ _ e hlink _ ih =>
    exact (Hypergraph.VertReachable.of_mem_edgeSet
      (show G.incidenceSet x ∈ E(dualHypergraph G) from ⟨x, hlink.left_mem, rfl⟩)
      ((G.mem_incidenceSet x e₁).mpr he₁)
      ((G.mem_incidenceSet x e).mpr hlink.inc_left)).trans (ih hlink.inc_right he₂)

/-- If `G` is connected and has at least one edge, then `dualHypergraph G` is connected. -/
theorem dualHypergraph_isConnected {G : Graph α β} (hG : G.Connected)
    (hneE : (Graph.edgeSet G).Nonempty) : (dualHypergraph G).IsConnected := by
  rw [Hypergraph.isConnected_def, dualHypergraph_vertexSet]
  refine ⟨hneE, fun e₁ he₁ e₂ he₂ ↦ ?_⟩
  obtain ⟨_, _, h₁⟩ := (G.edge_mem_iff_exists_isLink e₁).mp he₁
  obtain ⟨_, _, h₂⟩ := (G.edge_mem_iff_exists_isLink e₂).mp he₂
  obtain ⟨-, ⟨p⟩⟩ := Graph.reachable_def.mp (hG.reachable h₁.left_mem h₂.left_mem)
  exact dualHypergraph_vertReachable_of_walk p h₁.inc_left h₂.inc_left

/-- Canonical multigraph isomorphism between `lineMultigraph (dualHypergraph G)` and a loopless
multigraph `G` satisfying `HasAtLeastTwoDistinctNeighbors G`. -/
noncomputable def dualHypergraph_lineMultigraphIso {G : Graph α β} [G.Loopless]
    (htwo : HasAtLeastTwoDistinctNeighbors G) :
    (lineMultigraph (dualHypergraph G)).Iso G :=
  incidenceDualLineMultigraphIso G.incidenceSet id (dualHypergraph_edgeSet G)
    (incidenceSet_injOn_of_hasAtLeastTwoDistinctNeighbors htwo) Function.injective_id
    (fun hne ↦ incidenceSet_inter_of_ne hne)

/-- **Hypergraph representation of multigraphs**: for every finite loopless multigraph `G` in which
every vertex has at least two distinct neighbors, the incidence dual `dualHypergraph G` is finite,
simple, has `maxRank = graphMaxDegree G`, is connected whenever `G` is connected, and has line
multigraph isomorphic to `G`. -/
theorem prop_all_multigraphs {G : Graph α β} [G.Loopless]
    (hE : (Graph.edgeSet G).Finite) (htwo : HasAtLeastTwoDistinctNeighbors G) :
    V(dualHypergraph G).Finite ∧
      IsSimpleHypergraph (dualHypergraph G) ∧
      (dualHypergraph G).maxRank = graphMaxDegree G ∧
      (G.Connected → (dualHypergraph G).IsConnected) ∧
      Nonempty ((lineMultigraph (dualHypergraph G)).Iso G) := by
  refine ⟨hE, dualHypergraph_isSimpleHypergraph hE htwo, dualHypergraph_maxRank,
    fun hG ↦ ?_, ⟨dualHypergraph_lineMultigraphIso htwo⟩⟩
  obtain ⟨u, hu⟩ := hG.nonempty
  obtain ⟨_, _, _, ⟨e, he⟩, -⟩ := htwo u hu
  exact dualHypergraph_isConnected hG ⟨e, he.edge_mem⟩

/-! #### 2b. Padded Uniform Incidence-Dual Realization -/

private lemma walk_mem_pair_of_closed {G : Graph α β} {u v x y : α}
    (hclosed : ∀ z, z = u ∨ z = v → ∀ w, G.Adj z w → w = u ∨ w = v)
    (p : G.Walk x y) (hx : x = u ∨ x = v) : y = u ∨ y = v := by
  induction p with
  | nil => exact hx
  | cons _ hlink _ ih => exact ih (hclosed _ hx _ hlink.adj)

private lemma not_closed_pair_of_connected {G : Graph α β} (hG : G.Connected)
    (h3 : 3 ≤ (Graph.vertexSet G).ncard) {u v : α} (hu : u ∈ Graph.vertexSet G) (huv : u ≠ v)
    (hclosed : ∀ x, x = u ∨ x = v → ∀ y, G.Adj x y → y = u ∨ y = v) : False := by
  have hlt : ({u, v} : Set α).ncard < (Graph.vertexSet G).ncard := by
    rw [Set.ncard_pair huv]; omega
  obtain ⟨w, hwV, hw_not⟩ := Set.exists_mem_notMem_of_ncard_lt_ncard hlt
  obtain ⟨-, ⟨q⟩⟩ := Graph.reachable_def.mp (hG.reachable hu hwV)
  rcases walk_mem_pair_of_closed hclosed q (Or.inl rfl) with rfl | rfl <;> exact hw_not (by simp)

/-- In a finite connected loopless multigraph on at least `3` vertices, the maximum vertex degree
is at least `2`. -/
theorem two_le_graphMaxDegree_of_connected {G : Graph α β} [G.Loopless]
    (hV : (Graph.vertexSet G).Finite) (hE : (Graph.edgeSet G).Finite) (hG : G.Connected)
    (h3 : 3 ≤ (Graph.vertexSet G).ncard) : 2 ≤ graphMaxDegree G := by
  by_contra hlt
  have hle1 : ∀ z ∈ Graph.vertexSet G, graphDegree G z ≤ 1 := fun z hz ↦
    (degree_le_graphMaxDegree hV hz).trans (by omega)
  obtain ⟨u, z₀, hu, hz₀, huz₀⟩ := (Set.one_lt_ncard_iff hV).mp (by omega)
  obtain ⟨-, ⟨p⟩⟩ := Graph.reachable_def.mp (hG.reachable hu hz₀)
  cases p with
  | nil => exact huz₀ rfl
  | @cons _ v _ e₀ hlink _ =>
    have hinc_eq : ∀ a ∈ Graph.vertexSet G, ∀ b e, G.IsLink e a b → G.incidenceSet a = {e} := by
      intro a ha _ e hl
      refine (Set.eq_of_subset_of_ncard_le
        (Set.singleton_subset_iff.mpr ((G.mem_incidenceSet a e).mpr hl.inc_left)) ?_
        (hE.subset (G.incidenceSet_subset_edgeSet a))).symm
      rw [Set.ncard_singleton, ← Graph.incidenceCount_def, ← graphDegree_eq_incidenceCount]
      exact hle1 a ha
    refine not_closed_pair_of_connected hG h3 hu hlink.ne ?_
    rintro x (rfl | rfl) y ⟨e, hl⟩
    · cases Set.mem_singleton_iff.mp
        (hinc_eq x hu v e₀ hlink ▸ (G.mem_incidenceSet x e).mpr hl.inc_left)
      exact (hl.eq_and_eq_or_eq_and_eq hlink).elim
        (fun h ↦ Or.inr h.2) (fun h ↦ absurd h.1 hlink.ne)
    · cases Set.mem_singleton_iff.mp
        (hinc_eq x hlink.right_mem u e₀ hlink.symm ▸ (G.mem_incidenceSet x e).mpr hl.inc_left)
      exact (hl.eq_and_eq_or_eq_and_eq hlink.symm).elim
        (fun h ↦ Or.inl h.2) (fun h ↦ absurd h.1 hlink.ne.symm)

/-- In a connected multigraph on at least `3` vertices, distinct vertices have distinct incidence
edge sets. -/
theorem incidenceSet_ne_of_connected {G : Graph α β} (hG : G.Connected)
    (h3 : 3 ≤ (Graph.vertexSet G).ncard) {u v : α} (hu : u ∈ Graph.vertexSet G) (huv : u ≠ v) :
    G.incidenceSet u ≠ G.incidenceSet v := fun heq ↦
  not_closed_pair_of_connected hG h3 hu huv <| by
    rintro x (rfl | rfl) y ⟨e, hl⟩
    · have hinc : G.Inc e v := (G.mem_incidenceSet v e).mp
        (heq ▸ (G.mem_incidenceSet x e).mpr hl.inc_left)
      exact (hinc.eq_or_eq_of_isLink hl).elim (fun h ↦ absurd h.symm huv) (Or.inr ∘ Eq.symm)
    · have hinc : G.Inc e u := (G.mem_incidenceSet u e).mp
        (heq.symm ▸ (G.mem_incidenceSet x e).mpr hl.inc_left)
      exact (hinc.eq_or_eq_of_isLink hl).elim (fun h ↦ absurd h huv) (Or.inl ∘ Eq.symm)

/-- The padded dual hyperedge associated to a vertex `u` of `G`: its incident multigraph edges
`Sum.inl '' G.incidenceSet u` together with `graphMaxDegree G - graphDegree G u` private padding
vertices `Sum.inr (u, j)`. -/
noncomputable def paddedDualEdge (G : Graph α β) (u : α) : Set (β ⊕ (α × ℕ)) :=
  Sum.inl '' G.incidenceSet u ∪
    (fun j : ℕ ↦ Sum.inr (u, j)) '' {j : ℕ | j < graphMaxDegree G - graphDegree G u}

/-- Definitional unfolding of `paddedDualEdge`. -/
lemma paddedDualEdge_def (G : Graph α β) (u : α) :
    paddedDualEdge G u =
      Sum.inl '' G.incidenceSet u ∪
        (fun j : ℕ ↦ Sum.inr (u, j)) '' {j : ℕ | j < graphMaxDegree G - graphDegree G u} :=
  (rfl)

/-- Membership characterization for `paddedDualEdge G u`. -/
@[simp, grind =]
theorem mem_paddedDualEdge_iff (G : Graph α β) (u : α) (x : β ⊕ (α × ℕ)) :
    x ∈ paddedDualEdge G u ↔
      (∃ e ∈ G.incidenceSet u, Sum.inl e = x) ∨
        ∃ j < graphMaxDegree G - graphDegree G u, Sum.inr (u, j) = x := by
  simp [paddedDualEdge_def]

/-- The padded incidence-dual hypergraph of a multigraph `G`, with vertices given by the edges of
`G` together with the private degree-one padding vertices of each vertex `u ∈ V(G)`. -/
noncomputable def paddedDualHypergraph (G : Graph α β) : Hypergraph (β ⊕ (α × ℕ)) where
  vertexSet := Sum.inl '' Graph.edgeSet G ∪
    ⋃ u ∈ Graph.vertexSet G,
      (fun j : ℕ ↦ Sum.inr (u, j)) '' {j : ℕ | j < graphMaxDegree G - graphDegree G u}
  edgeSet := paddedDualEdge G '' Graph.vertexSet G
  subset_vertexSet_of_mem_edgeSet' := by
    rintro _ ⟨u, hu, rfl⟩ x hx
    rcases (mem_paddedDualEdge_iff G u x).mp hx with ⟨e, he, rfl⟩ | ⟨j, hj, rfl⟩
    · exact Or.inl ⟨e, G.incidenceSet_subset_edgeSet u he, rfl⟩
    · exact Or.inr (Set.mem_biUnion hu ⟨j, hj, rfl⟩)

/-- Vertex set of `paddedDualHypergraph G`. -/
theorem paddedDualHypergraph_vertexSet (G : Graph α β) :
    V(paddedDualHypergraph G) =
      Sum.inl '' Graph.edgeSet G ∪
        ⋃ u ∈ Graph.vertexSet G,
          (fun j : ℕ ↦ Sum.inr (u, j)) ''
            {j : ℕ | j < graphMaxDegree G - graphDegree G u} := (rfl)

/-- Hyperedge set of `paddedDualHypergraph G`. -/
theorem paddedDualHypergraph_edgeSet (G : Graph α β) :
    E(paddedDualHypergraph G) = paddedDualEdge G '' Graph.vertexSet G := (rfl)

private lemma paddedDualEdge_finite {G : Graph α β} (hE : (Graph.edgeSet G).Finite) (u : α) :
    (paddedDualEdge G u).Finite :=
  ((hE.subset (G.incidenceSet_subset_edgeSet u)).image _).union ((finite_Iio_nat _).image _)

private lemma paddedDualEdge_ncard {G : Graph α β} [G.Loopless]
    (hV : (Graph.vertexSet G).Finite) (hE : (Graph.edgeSet G).Finite) {u : α}
    (hu : u ∈ Graph.vertexSet G) :
    (paddedDualEdge G u).ncard = graphMaxDegree G := by
  have hfin1 : (G.incidenceSet u).Finite := hE.subset (G.incidenceSet_subset_edgeSet u)
  have hdisj : Disjoint (Sum.inl '' G.incidenceSet u)
      ((fun j : ℕ ↦ Sum.inr (u, j)) '' {j : ℕ | j < graphMaxDegree G - graphDegree G u}) := by
    rw [Set.disjoint_left]; rintro _ ⟨_, _, rfl⟩ ⟨_, _, h⟩; cases h
  have hinj2 : Function.Injective (fun j : ℕ ↦ (Sum.inr (u, j) : β ⊕ (α × ℕ))) :=
    fun _ _ h ↦ (Prod.mk.inj (Sum.inr.inj h)).2
  rw [paddedDualEdge_def, Set.ncard_union_eq hdisj (hfin1.image _) ((finite_Iio_nat _).image _),
    Set.ncard_image_of_injective _ Sum.inl_injective, Set.ncard_image_of_injective _ hinj2,
    ncard_Iio_eq, ← Graph.incidenceCount_def, ← graphDegree_eq_incidenceCount]
  have := degree_le_graphMaxDegree hV hu; omega

private lemma paddedDualEdge_injOn {G : Graph α β} (hG : G.Connected)
    (h3 : 3 ≤ (Graph.vertexSet G).ncard) :
    Set.InjOn (paddedDualEdge G) (Graph.vertexSet G) := fun u hu v _ heq ↦
  by_contra fun huv ↦ incidenceSet_ne_of_connected hG h3 hu huv <| Set.ext fun e ↦ by
    simpa [mem_paddedDualEdge_iff] using Set.ext_iff.mp heq (Sum.inl e)

private lemma paddedDualEdge_inter_of_ne {G : Graph α β} {u v : α} (huv : u ≠ v) :
    paddedDualEdge G u ∩ paddedDualEdge G v = Sum.inl '' graphLinkEdgeSet G u v := by
  ext x
  simp only [Set.mem_inter_iff, mem_paddedDualEdge_iff, Set.mem_image, mem_graphLinkEdgeSet_iff]
  constructor
  · rintro ⟨⟨e₁, he₁, rfl⟩ | ⟨_, -, rfl⟩, ⟨e₂, he₂, heq⟩ | ⟨_, -, heq⟩⟩
    · cases heq; rw [Graph.mem_incidenceSet] at he₁ he₂
      exact (he₂.eq_or_eq_of_isLink he₁.isLink_other).elim
        (fun hvu ↦ absurd hvu.symm huv) (fun hv ↦ ⟨e₁, hv ▸ he₁.isLink_other, rfl⟩)
    · cases heq
    · cases heq
    · exact absurd (Prod.mk.inj (Sum.inr.inj heq)).1.symm huv
  · rintro ⟨e, hl, rfl⟩
    exact ⟨Or.inl ⟨e, (G.mem_incidenceSet u e).mpr hl.inc_left, rfl⟩,
      Or.inl ⟨e, (G.mem_incidenceSet v e).mpr hl.inc_right, rfl⟩⟩

/-- Canonical multigraph isomorphism between `lineMultigraph (paddedDualHypergraph G)` and a
connected loopless multigraph `G` on at least `3` vertices. -/
noncomputable def paddedDualHypergraph_lineMultigraphIso {G : Graph α β} [G.Loopless]
    (hG : G.Connected) (h3 : 3 ≤ (Graph.vertexSet G).ncard) :
    (lineMultigraph (paddedDualHypergraph G)).Iso G :=
  incidenceDualLineMultigraphIso (paddedDualEdge G) Sum.inl (paddedDualHypergraph_edgeSet G)
    (paddedDualEdge_injOn hG h3) Sum.inl_injective (fun hne ↦ paddedDualEdge_inter_of_ne hne)

/-- Padded uniform hypergraph realization of connected loopless multigraphs: for every finite
connected loopless multigraph `G` with at least `3` vertices, `paddedDualHypergraph G` is a finite,
simple, connected, `graphMaxDegree G`-uniform hypergraph of rank `graphMaxDegree G` whose line
multigraph is isomorphic to `G`. -/
theorem exists_simple_uniform_hypergraph_lineMultigraph_iso_of_connected {G : Graph α β}
    [G.Loopless] (hV : (Graph.vertexSet G).Finite) (hE : (Graph.edgeSet G).Finite)
    (hG : G.Connected) (h3 : 3 ≤ (Graph.vertexSet G).ncard) :
    ∃ H : Hypergraph (β ⊕ (α × ℕ)),
      V(H).Finite ∧ IsSimpleHypergraph H ∧ H.IsConnected ∧
      H.IsUniform (graphMaxDegree G) ∧ H.maxRank = graphMaxDegree G ∧
      Nonempty ((lineMultigraph H).Iso G) := by
  let H := paddedDualHypergraph G
  obtain ⟨huH, hsimp⟩ := isUniform_and_simple_of_ncard_eq (H := H)
    (two_le_graphMaxDegree_of_connected hV hE hG h3) fun _ hf ↦ by
      rw [paddedDualHypergraph_edgeSet] at hf; obtain ⟨u, hu, rfl⟩ := hf
      exact ⟨paddedDualEdge_finite hE u, paddedDualEdge_ncard hV hE hu⟩
  obtain ⟨u₀, hu₀⟩ := hG.nonempty
  have hneEH : E(H).Nonempty := ⟨paddedDualEdge G u₀, by
    rw [paddedDualHypergraph_edgeSet]; exact ⟨u₀, hu₀, rfl⟩⟩
  have Φ : (lineMultigraph H).Iso G := paddedDualHypergraph_lineMultigraphIso hG h3
  have hiso_no : ∀ z ∈ V(H), ¬ H.IsIsolated z := by
    rintro z (⟨e, heE, rfl⟩ | hz) hiso
    · obtain ⟨u, _, hl⟩ := (G.edge_mem_iff_exists_isLink e).mp heE
      exact hiso (paddedDualEdge G u)
        (by rw [paddedDualHypergraph_edgeSet]; exact ⟨u, hl.left_mem, rfl⟩)
        (Or.inl ⟨e, (G.mem_incidenceSet u e).mpr hl.inc_left, rfl⟩)
    · obtain ⟨u, hu, j, hj, rfl⟩ := Set.mem_iUnion₂.mp hz
      exact hiso (paddedDualEdge G u)
        (by rw [paddedDualHypergraph_edgeSet]; exact ⟨u, hu, rfl⟩) (Or.inr ⟨j, hj, rfl⟩)
  have hLconn : (lineMultigraph H).Connected :=
    Graph.connected_iff_toSimpleGraph_connected.mpr
      (Φ.toSimpleGraphIso.connected_iff.mpr (Graph.connected_iff_toSimpleGraph_connected.mp hG))
  exact ⟨H, (hE.image _).union (hV.biUnion fun _ _ ↦ (finite_Iio_nat _).image _), hsimp,
    (isConnected_lineMultigraph_iff H hsimp.hasNonemptyEdges hiso_no).mp hLconn,
    huH, huH.maxRank_eq hneEH, ⟨Φ⟩⟩

/-- Empty-vertex hypergraph representation: when `Graph.vertexSet G = ∅`, the empty hypergraph
`⊥` is finite, simple, and `graphMaxDegree G`-uniform of rank `graphMaxDegree G = 0`, with line
multigraph isomorphic to `G`. -/
theorem exists_simple_uniform_hypergraph_lineMultigraph_iso_of_empty {G : Graph α β}
    (hemp : Graph.vertexSet G = ∅) :
    ∃ H : Hypergraph (β ⊕ (α × ℕ)),
      V(H).Finite ∧ IsSimpleHypergraph H ∧ H.IsUniform (graphMaxDegree G) ∧
      H.maxRank = graphMaxDegree G ∧ Nonempty ((lineMultigraph H).Iso G) := by
  have hempE : Graph.edgeSet G = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun e he ↦ by
    obtain ⟨u, _, hl⟩ := (G.edge_mem_iff_exists_isLink e).mp he
    exact Set.notMem_empty u (hemp ▸ hl.left_mem)
  have hbotE : Graph.edgeSet (lineMultigraph (⊥ : Hypergraph (β ⊕ (α × ℕ)))) = ∅ :=
    Set.eq_empty_iff_forall_notMem.mpr fun p hp ↦ by
      obtain ⟨e₁, he₁, -⟩ := (mem_lineMultigraph_edgeSet_iff _ p).mp hp; exact he₁
  refine ⟨⊥, Set.finite_empty, bot_isSimpleHypergraph, Hypergraph.bot_isUniform _,
    by simp [graphMaxDegree_def, hemp], ⟨⟨
      Equiv.ofBijective (fun x ↦ False.elim x.2)
        ⟨fun x ↦ False.elim x.2, fun y ↦ False.elim (Set.notMem_empty y.1 (hemp ▸ y.2))⟩,
      Equiv.ofBijective (fun p ↦ False.elim (Set.notMem_empty p.1 (hbotE ▸ p.2)))
        ⟨fun p ↦ False.elim (Set.notMem_empty p.1 (hbotE ▸ p.2)),
          fun e ↦ False.elim (Set.notMem_empty e.1 (hempE ▸ e.2))⟩,
      fun p _ _ ↦ False.elim (Set.notMem_empty p.1 (hbotE ▸ p.2))⟩⟩⟩

end IncidenceDualRepresentation

/-! ### 3. Degree-One Vertex Removal (Core Reduction) -/

section RemoveVertex

variable {V : Type*}

/-- Remove a vertex `v` from `V(H)` and from every hyperedge of `H`. -/
def removeVertex (H : Hypergraph V) (v : V) : Hypergraph V where
  vertexSet := V(H) \ {v}
  edgeSet := (fun f : Set V ↦ f \ {v}) '' E(H)
  subset_vertexSet_of_mem_edgeSet' := by
    rintro _ ⟨f, hf, rfl⟩ x ⟨hxf, hxv⟩; exact ⟨H.mem_vertexSet_of_mem_edgeSet hf hxf, hxv⟩

/-- The vertex set of `removeVertex H v` is `V(H) \ {v}`. -/
@[simp]
theorem removeVertex_vertexSet (H : Hypergraph V) (v : V) :
    V(removeVertex H v) = V(H) \ {v} := (rfl)

/-- The hyperedge set of `removeVertex H v` is `(fun f ↦ f \ {v}) '' E(H)`. -/
theorem removeVertex_edgeSet (H : Hypergraph V) (v : V) :
    E(removeVertex H v) = (fun f : Set V ↦ f \ {v}) '' E(H) := (rfl)

/-- Vertex-set and hyperedge-set specification of `removeVertex`. -/
lemma removeVertex_def (H : Hypergraph V) (v : V) :
    V(removeVertex H v) = V(H) \ {v} ∧
      E(removeVertex H v) = (fun f : Set V ↦ f \ {v}) '' E(H) := ⟨rfl, rfl⟩

private lemma notMem_of_degree_one_of_ne {H : Hypergraph V} {e f : Set V} {v : V}
    (he : e ∈ E(H)) (hv : v ∈ e) (hdeg : H.degree v = 1) (hf : f ∈ E(H)) (hne : f ≠ e) :
    v ∉ f := fun hvf ↦ by
  obtain ⟨g, hg⟩ := Set.ncard_eq_one.mp ((Hypergraph.degree_def H v).symm.trans hdeg)
  have h1 : e ∈ ({g} : Set (Set V)) := hg ▸ Hypergraph.mem_incEdges_iff.mpr ⟨he, hv⟩
  have h2 : f ∈ ({g} : Set (Set V)) := hg ▸ Hypergraph.mem_incEdges_iff.mpr ⟨hf, hvf⟩
  exact hne (h2.trans h1.symm)

/-- When `v ∈ e`, `e ∈ E(H)`, and `H.degree v = 1`, the hyperedge set of `removeVertex H v` equals
`(E(H) \ {e}) ∪ {e \ {v}}`. -/
theorem removeVertex_edgeSet_eq_of_degree_one {H : Hypergraph V} {e : Set V} {v : V}
    (he : e ∈ E(H)) (hv : v ∈ e) (hdeg : H.degree v = 1) :
    E(removeVertex H v) = (E(H) \ {e}) ∪ {e \ {v}} := by
  ext g; rw [removeVertex_edgeSet]
  simp only [Set.mem_image, Set.mem_union, Set.mem_sdiff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨f, hf, rfl⟩
    by_cases hfe : f = e
    · exact Or.inr (congrArg (· \ {v}) hfe)
    · rw [Set.sdiff_singleton_eq_self (notMem_of_degree_one_of_ne he hv hdeg hf hfe)]
      exact Or.inl ⟨hf, hfe⟩
  · rintro (⟨hg, hge⟩ | rfl)
    · exact ⟨g, hg, Set.sdiff_singleton_eq_self (notMem_of_degree_one_of_ne he hv hdeg hg hge)⟩
    · exact ⟨e, he, rfl⟩

/-- In a simple hypergraph `H`, removing a member `v ∈ e` from `e ∈ E(H)` yields a set `e \ {v}`
that is not already in `E(H)`. -/
theorem sdiff_singleton_notMem_edgeSet {H : Hypergraph V} (hsimp : IsSimpleHypergraph H)
    {e : Set V} {v : V} (he : e ∈ E(H)) (hv : v ∈ e) : e \ {v} ∉ E(H) := fun hmem ↦
  ((Set.ext_iff.mp (hsimp.eq_of_subset hmem he Set.sdiff_subset) v).mpr hv).2 rfl

private lemma sdiff_singleton_injOn_edgeSet {H : Hypergraph V} (hsimp : IsSimpleHypergraph H)
    {e : Set V} {v : V} (he : e ∈ E(H)) (hv : v ∈ e) (hdeg : H.degree v = 1) :
    Set.InjOn (fun f : Set V ↦ f \ {v}) E(H) := by
  intro f₁ hf₁ f₂ hf₂ heq; dsimp only at heq
  by_cases h1 : f₁ = e <;> by_cases h2 : f₂ = e
  · exact h1.trans h2.symm
  · subst h1
    rw [Set.sdiff_singleton_eq_self (notMem_of_degree_one_of_ne he hv hdeg hf₂ h2)] at heq
    exact absurd (heq ▸ hf₂) (sdiff_singleton_notMem_edgeSet hsimp he hv)
  · subst h2
    rw [Set.sdiff_singleton_eq_self (notMem_of_degree_one_of_ne he hv hdeg hf₁ h1)] at heq
    exact absurd (heq.symm ▸ hf₁) (sdiff_singleton_notMem_edgeSet hsimp he hv)
  · rwa [Set.sdiff_singleton_eq_self (notMem_of_degree_one_of_ne he hv hdeg hf₁ h1),
      Set.sdiff_singleton_eq_self (notMem_of_degree_one_of_ne he hv hdeg hf₂ h2)] at heq

private lemma inter_sdiff_singleton_eq_of_degree_one {H : Hypergraph V} {e f₁ f₂ : Set V} {v : V}
    (he : e ∈ E(H)) (hv : v ∈ e) (hdeg : H.degree v = 1) (hf₁ : f₁ ∈ E(H)) (hf₂ : f₂ ∈ E(H))
    (hne : f₁ ≠ f₂) : (f₁ \ {v}) ∩ (f₂ \ {v}) = f₁ ∩ f₂ := by
  ext x; simp only [Set.mem_inter_iff, Set.mem_sdiff, Set.mem_singleton_iff]
  refine ⟨fun ⟨⟨hx1, _⟩, ⟨hx2, _⟩⟩ ↦ ⟨hx1, hx2⟩, fun ⟨hx1, hx2⟩ ↦ ?_⟩
  have hxv : x ≠ v := fun h ↦ hne <|
    (by_contra fun h1 ↦ notMem_of_degree_one_of_ne he hv hdeg hf₁ h1 (h ▸ hx1)).trans
    (by_contra fun h2 ↦ notMem_of_degree_one_of_ne he hv hdeg hf₂ h2 (h ▸ hx2)).symm
  exact ⟨⟨hx1, hxv⟩, ⟨hx2, hxv⟩⟩

/-- Explicit multigraph isomorphism between `lineMultigraph H` and
`lineMultigraph (removeVertex H v)` when `H` is simple, `e ∈ E(H)`, `v ∈ e`, and `H.degree v = 1`.
-/
noncomputable def lineMultigraphRemoveVertexIso {H : Hypergraph V} (hsimp : IsSimpleHypergraph H)
    {e : Set V} {v : V} (he : e ∈ E(H)) (hv : v ∈ e) (hdeg : H.degree v = 1) :
    (lineMultigraph H).Iso (lineMultigraph (removeVertex H v)) :=
  lineMultigraphEdgeMapIso (fun f : Set V ↦ f \ {v}) id
    (removeVertex_edgeSet H v) (sdiff_singleton_injOn_edgeSet hsimp he hv hdeg)
    Function.injective_id (fun hf₁ hf₂ hne ↦ by
      rw [Set.image_id, inter_sdiff_singleton_eq_of_degree_one he hv hdeg hf₁ hf₂ hne])

/-- When `H` is simple, `e ∈ E(H)` has cardinality `3 ≤ e.ncard`, `v ∈ e`, and `H.degree v = 1`,
removing `v` preserves nonempty finite hyperedges of cardinality at least `2` and yields
`lineMultigraph H ≅ lineMultigraph (removeVertex H v)`. -/
theorem nonempty_iso_lineMultigraph_removeVertex {H : Hypergraph V} (hsimp : IsSimpleHypergraph H)
    {e : Set V} {v : V} (he : e ∈ E(H)) (hv : v ∈ e) (hdeg : H.degree v = 1)
    (hcard : 3 ≤ e.ncard) :
    (removeVertex H v).HasNonemptyEdges ∧
      (∀ g ∈ E(removeVertex H v), g.Finite ∧ 2 ≤ g.ncard) ∧
      Nonempty ((lineMultigraph H).Iso (lineMultigraph (removeVertex H v))) := by
  have h2 : ∀ g ∈ E(removeVertex H v), g.Finite ∧ 2 ≤ g.ncard := by
    rintro _ ⟨f, hf, rfl⟩
    dsimp only
    by_cases hfe : f = e
    · subst hfe
      refine ⟨(hsimp.finite_of_mem_edgeSet he).sdiff, ?_⟩
      rw [Set.ncard_sdiff_singleton_of_mem hv]
      omega
    · rw [Set.sdiff_singleton_eq_self (notMem_of_degree_one_of_ne he hv hdeg hf hfe)]
      exact ⟨hsimp.finite_of_mem_edgeSet hf, hsimp.two_le_ncard hf⟩
  exact ⟨fun g hg ↦ (Set.ncard_pos (h2 g hg).1).mp (by have := (h2 g hg).2; omega), h2,
    ⟨lineMultigraphRemoveVertexIso hsimp he hv hdeg⟩⟩

/-- Removing a degree-one vertex `v ∈ e` from a simple hypergraph `H` (when `3 ≤ e.ncard` and
`e \ {v}` is not contained in any other hyperedge of `H`) yields a simple hypergraph. -/
theorem removeVertex_isSimpleHypergraph {H : Hypergraph V} (hsimp : IsSimpleHypergraph H)
    {e : Set V} {v : V} (he : e ∈ E(H)) (hv : v ∈ e) (hdeg : H.degree v = 1)
    (hcard : 3 ≤ e.ncard) (hnot_sub : ∀ f ∈ E(H), f ≠ e → ¬ (e \ {v} ⊆ f)) :
    IsSimpleHypergraph (removeVertex H v) := by
  obtain ⟨hne, hfin2, -⟩ := nonempty_iso_lineMultigraph_removeVertex hsimp he hv hdeg hcard
  rw [isSimpleHypergraph_def]
  refine ⟨hne, hfin2, ?_⟩
  rintro _ ⟨f₁, hf₁, rfl⟩ _ ⟨f₂, hf₂, rfl⟩ hsub
  dsimp only at hsub ⊢
  by_cases h1 : f₁ = e <;> by_cases h2 : f₂ = e
  · subst h1; subst h2; rfl
  · subst h1
    rw [Set.sdiff_singleton_eq_self (notMem_of_degree_one_of_ne he hv hdeg hf₂ h2)] at hsub
    exact absurd hsub (hnot_sub f₂ hf₂ h2)
  · subst h2
    rw [Set.sdiff_singleton_eq_self (notMem_of_degree_one_of_ne he hv hdeg hf₁ h1)] at hsub
    exact absurd (hsimp.eq_of_subset hf₁ he (hsub.trans Set.sdiff_subset)) h1
  · rw [Set.sdiff_singleton_eq_self (notMem_of_degree_one_of_ne he hv hdeg hf₁ h1),
      Set.sdiff_singleton_eq_self (notMem_of_degree_one_of_ne he hv hdeg hf₂ h2)] at hsub ⊢
    exact hsimp.eq_of_subset hf₁ hf₂ hsub

private lemma notMem_vertices_of_edges_nodup {H : Hypergraph V} {e : Set V} {v : V}
    (he : e ∈ E(H)) (hv : v ∈ e) (hdeg : H.degree v = 1) :
    ∀ {x y : V} (w : H.Walk x y), w.edges.Nodup → x ≠ v → y ≠ v → v ∉ w.vertices := by
  intro x y w
  induction w with
  | nil _ =>
    intro _ hxv _ hmem
    simp only [Hypergraph.Walk.vertices_nil, List.mem_singleton] at hmem
    exact hxv hmem.symm
  | @cons a b _ f hf _ hb _ p ih =>
    intro hnd hav hcv hmem
    simp only [Hypergraph.Walk.vertices_cons, List.mem_cons] at hmem
    rcases hmem with rfl | hmem_p
    · exact hav rfl
    · rw [Hypergraph.Walk.edges_cons, List.nodup_cons] at hnd
      by_cases hbv : b = v
      · subst hbv
        have hfe : f = e :=
          by_contra fun hne' ↦ notMem_of_degree_one_of_ne he hv hdeg hf hne' hb
        cases p with
        | nil _ => exact hcv rfl
        | cons f' hf' ha' _ _ _ =>
          have hf'e : f' = e :=
            by_contra fun hne' ↦ notMem_of_degree_one_of_ne he hv hdeg hf' hne' ha'
          exact hnd.1 (hfe ▸ hf'e ▸ List.mem_cons_self)
      · exact ih hnd.2 hbv hcv hmem_p

private lemma removeVertex_vertReachable_of_notMem_vertices {H : Hypergraph V} {v : V} :
    ∀ {x y : V} (w : H.Walk x y), v ∉ w.vertices → (removeVertex H v).VertReachable x y := by
  intro x y w
  induction w with
  | nil hu =>
    intro hmem
    exact Hypergraph.VertReachable.refl ⟨hu, fun h ↦ hmem (h ▸ List.mem_cons_self)⟩
  | @cons a b _ f hf ha hb _ p ih =>
    intro hmem
    have hav : a ≠ v := fun h ↦ hmem (h ▸ List.mem_cons_self)
    have hbv : b ≠ v := fun h ↦ hmem (h ▸ List.mem_cons_of_mem _ p.start_mem_vertices)
    have hp : v ∉ p.vertices := fun h ↦ hmem (List.mem_cons_of_mem _ h)
    exact (Hypergraph.VertReachable.of_mem_edgeSet
      (show f \ {v} ∈ E(removeVertex H v) from ⟨f, hf, rfl⟩)
      ⟨ha, hav⟩ ⟨hb, hbv⟩).trans (ih hp)

/-- Removing a degree-one vertex `v ∈ e` from a connected hypergraph `H` (when `e \ {v}` is
nonempty) preserves connectedness. -/
theorem removeVertex_isConnected {H : Hypergraph V} (hconn : H.IsConnected)
    {e : Set V} {v : V} (he : e ∈ E(H)) (hv : v ∈ e) (hdeg : H.degree v = 1)
    (hne : (e \ {v}).Nonempty) : (removeVertex H v).IsConnected := by
  rw [Hypergraph.isConnected_def]
  obtain ⟨z, hz, hzv⟩ := hne
  refine ⟨⟨z, H.mem_vertexSet_of_mem_edgeSet he hz, hzv⟩, fun x hx y hy ↦ ?_⟩
  have hreach := ((Hypergraph.isConnected_def H).mp hconn).2 hx.1 hy.1
  obtain ⟨w, hw⟩ := Hypergraph.vertReachable_iff_exists_isPath.mp hreach
  exact removeVertex_vertReachable_of_notMem_vertices w
    (notMem_vertices_of_edges_nodup he hv hdeg w hw.2 hx.2 hy.2)

/-- Reduction by degree-one vertex removal: for a simple hypergraph `H`, `e ∈ E(H)` with
`3 ≤ e.ncard`, and `v ∈ e` with `H.degree v = 1` such that `e \ {v}` is not contained in any
other hyperedge of `H`, `removeVertex H v` has vertex set `V(H) \ {v}` and hyperedge set
`(E(H) \ {e}) ∪ {e \ {v}}`, is simple, preserves connectedness, and has line multigraph isomorphic
to `lineMultigraph H`. -/
theorem lem_remove_vertex {H : Hypergraph V} (hsimp : IsSimpleHypergraph H)
    {e : Set V} {v : V} (he : e ∈ E(H)) (hv : v ∈ e) (hdeg : H.degree v = 1)
    (hcard : 3 ≤ e.ncard) (hnot_sub : ∀ f ∈ E(H), f ≠ e → ¬ (e \ {v} ⊆ f)) :
    V(removeVertex H v) = V(H) \ {v} ∧
      E(removeVertex H v) = (E(H) \ {e}) ∪ {e \ {v}} ∧
      IsSimpleHypergraph (removeVertex H v) ∧
      (H.IsConnected → (removeVertex H v).IsConnected) ∧
      Nonempty ((lineMultigraph H).Iso (lineMultigraph (removeVertex H v))) := by
  have hne_sdiff : (e \ {v}).Nonempty := by
    refine (Set.ncard_pos (hsimp.finite_of_mem_edgeSet he).sdiff).mp ?_
    rw [Set.ncard_sdiff_singleton_of_mem hv]
    omega
  exact ⟨removeVertex_vertexSet H v, removeVertex_edgeSet_eq_of_degree_one he hv hdeg,
    removeVertex_isSimpleHypergraph hsimp he hv hdeg hcard hnot_sub,
    fun hconn ↦ removeVertex_isConnected hconn he hv hdeg hne_sdiff,
    ⟨lineMultigraphRemoveVertexIso hsimp he hv hdeg⟩⟩

end RemoveVertex

/-! ### 4. Uniformization of General Hypergraphs -/

section Uniformization

variable {V : Type*}

/-- Padded hyperedge of `H` obtained by adding `H.maxRank - e.ncard` fresh degree-one vertices
`Sum.inr (e, j)` to `e`. -/
noncomputable def uniformizeEdge (H : Hypergraph V) (e : Set V) : Set (V ⊕ (Set V × ℕ)) :=
  Sum.inl '' e ∪ (fun j : ℕ ↦ Sum.inr (e, j)) '' {j : ℕ | j < H.maxRank - e.ncard}

/-- Definitional unfolding of `uniformizeEdge`. -/
lemma uniformizeEdge_def (H : Hypergraph V) (e : Set V) :
    uniformizeEdge H e =
      Sum.inl '' e ∪ (fun j : ℕ ↦ Sum.inr (e, j)) '' {j : ℕ | j < H.maxRank - e.ncard} := (rfl)

/-- Membership characterization for `uniformizeEdge H e`. -/
@[simp, grind =]
theorem mem_uniformizeEdge_iff (H : Hypergraph V) (e : Set V) (x : V ⊕ (Set V × ℕ)) :
    x ∈ uniformizeEdge H e ↔
      (∃ v ∈ e, Sum.inl v = x) ∨ ∃ j < H.maxRank - e.ncard, Sum.inr (e, j) = x := by
  simp [uniformizeEdge_def]

/-- Canonical rank-preserving uniformization of a hypergraph `H`: each hyperedge `e ∈ E(H)` is
expanded to cardinality `H.maxRank` by adjoining `H.maxRank - e.ncard` private degree-one
vertices. -/
noncomputable def uniformize (H : Hypergraph V) : Hypergraph (V ⊕ (Set V × ℕ)) where
  vertexSet := Sum.inl '' V(H) ∪
    ⋃ e ∈ E(H), (fun j : ℕ ↦ Sum.inr (e, j)) '' {j : ℕ | j < H.maxRank - e.ncard}
  edgeSet := uniformizeEdge H '' E(H)
  subset_vertexSet_of_mem_edgeSet' := by
    rintro _ ⟨e, he, rfl⟩ x hx
    rcases (mem_uniformizeEdge_iff H e x).mp hx with ⟨v, hv, rfl⟩ | ⟨j, hj, rfl⟩
    · exact Or.inl ⟨v, H.mem_vertexSet_of_mem_edgeSet he hv, rfl⟩
    · exact Or.inr (Set.mem_biUnion he ⟨j, hj, rfl⟩)

/-- Vertex set of `uniformize H`. -/
theorem uniformize_vertexSet (H : Hypergraph V) :
    V(uniformize H) =
      Sum.inl '' V(H) ∪
        ⋃ e ∈ E(H), (fun j : ℕ ↦ Sum.inr (e, j)) '' {j : ℕ | j < H.maxRank - e.ncard} := (rfl)

/-- Hyperedge set of `uniformize H`. -/
theorem uniformize_edgeSet (H : Hypergraph V) :
    E(uniformize H) = uniformizeEdge H '' E(H) := (rfl)

/-- Vertex-set and hyperedge-set specification of `uniformize`. -/
lemma uniformize_def (H : Hypergraph V) :
    V(uniformize H) =
        Sum.inl '' V(H) ∪
          ⋃ e ∈ E(H), (fun j : ℕ ↦ Sum.inr (e, j)) '' {j : ℕ | j < H.maxRank - e.ncard} ∧
      E(uniformize H) = uniformizeEdge H '' E(H) := ⟨rfl, rfl⟩

private lemma uniformizeEdge_injective (H : Hypergraph V) :
    Function.Injective (uniformizeEdge H) := fun _ _ heq ↦ Set.ext fun v ↦ by
  simpa [mem_uniformizeEdge_iff] using Set.ext_iff.mp heq (Sum.inl v)

private lemma uniformizeEdge_inter_of_ne (H : Hypergraph V) {e₁ e₂ : Set V} (hne : e₁ ≠ e₂) :
    uniformizeEdge H e₁ ∩ uniformizeEdge H e₂ = Sum.inl '' (e₁ ∩ e₂) := by
  ext x; simp only [Set.mem_inter_iff, mem_uniformizeEdge_iff, Set.mem_image]
  constructor
  · rintro ⟨⟨v₁, hv₁, rfl⟩ | ⟨_, -, rfl⟩, ⟨v₂, hv₂, heq⟩ | ⟨_, -, heq⟩⟩
    · cases heq; exact ⟨v₁, ⟨hv₁, hv₂⟩, rfl⟩
    · cases heq
    · cases heq
    · exact absurd (Prod.mk.inj (Sum.inr.inj heq)).1.symm hne
  · rintro ⟨v, ⟨hv₁, hv₂⟩, rfl⟩; exact ⟨Or.inl ⟨v, hv₁, rfl⟩, Or.inl ⟨v, hv₂, rfl⟩⟩

/-- If `V(H)` is finite, then `V(uniformize H)` is finite. -/
theorem uniformize_finite_vertexSet {H : Hypergraph V} (hV : V(H).Finite) :
    V(uniformize H).Finite :=
  (hV.image _).union
    ((H.finite_edgeSet_of_finite_vertexSet hV).biUnion fun _ _ ↦ (finite_Iio_nat _).image _)

/-- If `V(H)` is finite, then `uniformize H` is `H.maxRank`-uniform. -/
theorem uniformize_isUniform {H : Hypergraph V} (hV : V(H).Finite) :
    (uniformize H).IsUniform H.maxRank := by
  have hE : E(H).Finite := H.finite_edgeSet_of_finite_vertexSet hV
  rw [Hypergraph.isUniform_def, uniformize_edgeSet]; rintro _ ⟨e, he, rfl⟩
  have hfe : e.Finite := H.finite_of_mem_edgeSet hV he
  have hdisj : Disjoint (Sum.inl '' e)
      ((fun j : ℕ ↦ Sum.inr (e, j)) '' {j : ℕ | j < H.maxRank - e.ncard}) := by
    rw [Set.disjoint_left]; rintro _ ⟨_, _, rfl⟩ ⟨_, _, h⟩; cases h
  have hinj2 : Function.Injective (fun j : ℕ ↦ (Sum.inr (e, j) : V ⊕ (Set V × ℕ))) :=
    fun _ _ h ↦ (Prod.mk.inj (Sum.inr.inj h)).2
  refine ⟨(hfe.image _).union ((finite_Iio_nat _).image _), ?_⟩
  rw [uniformizeEdge_def, Set.ncard_union_eq hdisj (hfe.image _) ((finite_Iio_nat _).image _),
    Set.ncard_image_of_injective _ Sum.inl_injective, Set.ncard_image_of_injective _ hinj2,
    ncard_Iio_eq]
  have := H.le_maxRank_of_mem hE he; omega

/-- If `V(H)` is finite and `H` is simple, then `uniformize H` is simple. -/
theorem uniformize_isSimpleHypergraph {H : Hypergraph V} (hV : V(H).Finite)
    (hsimp : IsSimpleHypergraph H) : IsSimpleHypergraph (uniformize H) := by
  rcases E(H).eq_empty_or_nonempty with hemp | ⟨e₀, he₀⟩
  · rw [isSimpleHypergraph_def, Hypergraph.hasNonemptyEdges_def]; simp [uniformize_edgeSet, hemp]
  · exact (isUniform_and_simple_of_ncard_eq
      ((hsimp.two_le_ncard he₀).trans
        (H.le_maxRank_of_mem (H.finite_edgeSet_of_finite_vertexSet hV) he₀))
      ((Hypergraph.isUniform_def _ _).mp (uniformize_isUniform hV))).2

/-- Uniformization preserves `maxRank` for every finite-vertex hypergraph. -/
theorem uniformize_maxRank {H : Hypergraph V} (hV : V(H).Finite) :
    (uniformize H).maxRank = H.maxRank := by
  rcases E(H).eq_empty_or_nonempty with hemp | ⟨e₀, he₀⟩
  · simp [Hypergraph.maxRank_def, uniformize_edgeSet, hemp]
  · exact (uniformize_isUniform hV).maxRank_eq ⟨uniformizeEdge H e₀, by
      rw [uniformize_edgeSet]; exact ⟨e₀, he₀, rfl⟩⟩

/-- If `H` is connected and has nonempty hyperedges, then `uniformize H` is connected. -/
theorem uniformize_isConnected {H : Hypergraph V} (hconn : H.IsConnected)
    (hne : H.HasNonemptyEdges) : (uniformize H).IsConnected :=
  isConnected_of_padded_edges hconn hne (uniformizeEdge H) Sum.inl
    (fun x hx ↦ by
      rw [uniformize_vertexSet] at hx; rcases hx with ⟨u, hu, rfl⟩ | hx
      · exact Or.inl ⟨u, hu, rfl⟩
      · obtain ⟨e, he, j, hj, rfl⟩ := Set.mem_iUnion₂.mp hx
        exact Or.inr ⟨e, he, (mem_uniformizeEdge_iff H e _).mpr (Or.inr ⟨j, hj, rfl⟩)⟩)
    (fun u hu ↦ by rw [uniformize_vertexSet]; exact Or.inl ⟨u, hu, rfl⟩)
    (fun e he ↦ by rw [uniformize_edgeSet]; exact ⟨e, he, rfl⟩)
    (fun e _ u hu ↦ (mem_uniformizeEdge_iff H e _).mpr (Or.inl ⟨u, hu, rfl⟩))

/-- Canonical multigraph isomorphism between `lineMultigraph (uniformize H)` and
`lineMultigraph H` (without any finiteness or simplicity requirement). -/
noncomputable def lineMultigraphUniformizeIso (H : Hypergraph V) :
    (lineMultigraph (uniformize H)).Iso (lineMultigraph H) :=
  (lineMultigraphEdgeMapIso (uniformizeEdge H) Sum.inl (uniformize_edgeSet H)
    (uniformizeEdge_injective H).injOn Sum.inl_injective
    (fun _ _ hne ↦ uniformizeEdge_inter_of_ne H hne)).symm

/-- For any finite-vertex hypergraph `H` of rank `r = H.maxRank`, there exists a finite
`r`-uniform hypergraph `H'` of rank `r` with isomorphic line multigraph, preserving simplicity and
connectedness (when `H` has nonempty hyperedges). -/
theorem exists_uniform_hypergraph_lineMultigraph_iso {H : Hypergraph V} (hV : V(H).Finite) :
    ∃ H' : Hypergraph (V ⊕ (Set V × ℕ)),
      V(H').Finite ∧ H'.IsUniform H.maxRank ∧ H'.maxRank = H.maxRank ∧
      (IsSimpleHypergraph H → IsSimpleHypergraph H') ∧
      (H.IsConnected → H.HasNonemptyEdges → H'.IsConnected) ∧
      Nonempty ((lineMultigraph H').Iso (lineMultigraph H)) :=
  ⟨uniformize H, uniformize_finite_vertexSet hV, uniformize_isUniform hV, uniformize_maxRank hV,
    uniformize_isSimpleHypergraph hV, uniformize_isConnected, ⟨lineMultigraphUniformizeIso H⟩⟩

/-- Connected simple uniformization: for any finite, simple, connected hypergraph `H` of rank
`r = H.maxRank`, there exists a finite, simple, connected, `r`-uniform hypergraph `H'` of rank `r`
whose line multigraph is isomorphic to `lineMultigraph H`. -/
theorem exists_connected_uniform_hypergraph_lineMultigraph_iso {H : Hypergraph V}
    (hV : V(H).Finite) (hsimp : IsSimpleHypergraph H) (hconn : H.IsConnected) :
    ∃ H' : Hypergraph (V ⊕ (Set V × ℕ)),
      V(H').Finite ∧ IsSimpleHypergraph H' ∧ H'.IsConnected ∧
      H'.IsUniform H.maxRank ∧ H'.maxRank = H.maxRank ∧
      Nonempty ((lineMultigraph H').Iso (lineMultigraph H)) :=
  ⟨uniformize H, uniformize_finite_vertexSet hV, uniformize_isSimpleHypergraph hV hsimp,
    uniformize_isConnected hconn hsimp.hasNonemptyEdges, uniformize_isUniform hV,
    uniformize_maxRank hV, ⟨lineMultigraphUniformizeIso H⟩⟩

/-- Padded hyperedge of `H` obtained by adding `k - e.ncard` fresh degree-one vertices
`Sum.inr (e, j)` to `e`. -/
noncomputable def uniformizeToEdge (_H : Hypergraph V) (k : ℕ) (e : Set V) :
    Set (V ⊕ (Set V × ℕ)) :=
  Sum.inl '' e ∪ (fun j : ℕ ↦ Sum.inr (e, j)) '' {j : ℕ | j < k - e.ncard}

/-- Definitional unfolding of `uniformizeToEdge`. -/
lemma uniformizeToEdge_def (H : Hypergraph V) (k : ℕ) (e : Set V) :
    uniformizeToEdge H k e =
      Sum.inl '' e ∪ (fun j : ℕ ↦ Sum.inr (e, j)) '' {j : ℕ | j < k - e.ncard} := (rfl)

/-- Membership characterization for `uniformizeToEdge H k e`. -/
@[simp, grind =]
theorem mem_uniformizeToEdge_iff (H : Hypergraph V) (k : ℕ) (e : Set V)
    (x : V ⊕ (Set V × ℕ)) :
    x ∈ uniformizeToEdge H k e ↔
      (∃ v ∈ e, Sum.inl v = x) ∨ ∃ j < k - e.ncard, Sum.inr (e, j) = x := by
  simp [uniformizeToEdge_def]

/-- Target-rank `k`-uniformization of a hypergraph `H`: each hyperedge `e ∈ E(H)` is expanded to
cardinality `k` (when `H.maxRank ≤ k`) by adjoining `k - e.ncard` private degree-one vertices
`Sum.inr (e, j)`. -/
noncomputable def uniformizeTo (H : Hypergraph V) (k : ℕ) : Hypergraph (V ⊕ (Set V × ℕ)) where
  vertexSet := Sum.inl '' V(H) ∪
    ⋃ e ∈ E(H), (fun j : ℕ ↦ Sum.inr (e, j)) '' {j : ℕ | j < k - e.ncard}
  edgeSet := uniformizeToEdge H k '' E(H)
  subset_vertexSet_of_mem_edgeSet' := by
    rintro _ ⟨e, he, rfl⟩ x hx
    rcases (mem_uniformizeToEdge_iff H k e x).mp hx with ⟨v, hv, rfl⟩ | ⟨j, hj, rfl⟩
    · exact Or.inl ⟨v, H.mem_vertexSet_of_mem_edgeSet he hv, rfl⟩
    · exact Or.inr (Set.mem_biUnion he ⟨j, hj, rfl⟩)

/-- Vertex set of `uniformizeTo H k`. -/
theorem uniformizeTo_vertexSet (H : Hypergraph V) (k : ℕ) :
    V(uniformizeTo H k) =
      Sum.inl '' V(H) ∪
        ⋃ e ∈ E(H), (fun j : ℕ ↦ Sum.inr (e, j)) '' {j : ℕ | j < k - e.ncard} := (rfl)

/-- Hyperedge set of `uniformizeTo H k`. -/
theorem uniformizeTo_edgeSet (H : Hypergraph V) (k : ℕ) :
    E(uniformizeTo H k) = uniformizeToEdge H k '' E(H) := (rfl)

/-- Vertex-set and hyperedge-set specification of `uniformizeTo`. -/
lemma uniformizeTo_def (H : Hypergraph V) (k : ℕ) :
    V(uniformizeTo H k) =
        Sum.inl '' V(H) ∪
          ⋃ e ∈ E(H), (fun j : ℕ ↦ Sum.inr (e, j)) '' {j : ℕ | j < k - e.ncard} ∧
      E(uniformizeTo H k) = uniformizeToEdge H k '' E(H) := ⟨rfl, rfl⟩

private lemma uniformizeToEdge_injective (H : Hypergraph V) (k : ℕ) :
    Function.Injective (uniformizeToEdge H k) := fun _ _ heq ↦ Set.ext fun v ↦ by
  simpa [mem_uniformizeToEdge_iff] using Set.ext_iff.mp heq (Sum.inl v)

private lemma uniformizeToEdge_inter_of_ne (H : Hypergraph V) (k : ℕ) {e₁ e₂ : Set V}
    (hne : e₁ ≠ e₂) :
    uniformizeToEdge H k e₁ ∩ uniformizeToEdge H k e₂ = Sum.inl '' (e₁ ∩ e₂) := by
  ext x; simp only [Set.mem_inter_iff, mem_uniformizeToEdge_iff, Set.mem_image]
  constructor
  · rintro ⟨⟨v₁, hv₁, rfl⟩ | ⟨_, -, rfl⟩, ⟨v₂, hv₂, heq⟩ | ⟨_, -, heq⟩⟩
    · cases heq; exact ⟨v₁, ⟨hv₁, hv₂⟩, rfl⟩
    · cases heq
    · cases heq
    · exact absurd (Prod.mk.inj (Sum.inr.inj heq)).1.symm hne
  · rintro ⟨v, ⟨hv₁, hv₂⟩, rfl⟩; exact ⟨Or.inl ⟨v, hv₁, rfl⟩, Or.inl ⟨v, hv₂, rfl⟩⟩

/-- If `V(H)` is finite, then `V(uniformizeTo H k)` is finite for every `k : ℕ`. -/
theorem uniformizeTo_finite_vertexSet {H : Hypergraph V} (hV : V(H).Finite) (k : ℕ) :
    V(uniformizeTo H k).Finite :=
  (hV.image _).union
    ((H.finite_edgeSet_of_finite_vertexSet hV).biUnion fun _ _ ↦ (finite_Iio_nat _).image _)

/-- If `V(H)` is finite and `H.maxRank ≤ k`, then `uniformizeTo H k` is `k`-uniform. -/
theorem uniformizeTo_isUniform {H : Hypergraph V} (hV : V(H).Finite) {k : ℕ}
    (hk : H.maxRank ≤ k) : (uniformizeTo H k).IsUniform k := by
  have hE : E(H).Finite := H.finite_edgeSet_of_finite_vertexSet hV
  rw [Hypergraph.isUniform_def, uniformizeTo_edgeSet]; rintro _ ⟨e, he, rfl⟩
  have hfe : e.Finite := H.finite_of_mem_edgeSet hV he
  have hdisj : Disjoint (Sum.inl '' e)
      ((fun j : ℕ ↦ Sum.inr (e, j)) '' {j : ℕ | j < k - e.ncard}) := by
    rw [Set.disjoint_left]; rintro _ ⟨_, _, rfl⟩ ⟨_, _, h⟩; cases h
  have hinj2 : Function.Injective (fun j : ℕ ↦ (Sum.inr (e, j) : V ⊕ (Set V × ℕ))) :=
    fun _ _ h ↦ (Prod.mk.inj (Sum.inr.inj h)).2
  refine ⟨(hfe.image _).union ((finite_Iio_nat _).image _), ?_⟩
  rw [uniformizeToEdge_def, Set.ncard_union_eq hdisj (hfe.image _) ((finite_Iio_nat _).image _),
    Set.ncard_image_of_injective _ Sum.inl_injective, Set.ncard_image_of_injective _ hinj2,
    ncard_Iio_eq]
  have := (H.le_maxRank_of_mem hE he).trans hk; omega

/-- If `V(H)` is finite, `E(H)` is nonempty, and `H.maxRank ≤ k`, then
`(uniformizeTo H k).maxRank = k`. -/
theorem uniformizeTo_maxRank {H : Hypergraph V} (hV : V(H).Finite) (hne : E(H).Nonempty)
    {k : ℕ} (hk : H.maxRank ≤ k) : (uniformizeTo H k).maxRank = k := by
  obtain ⟨e₀, he₀⟩ := hne
  exact (uniformizeTo_isUniform hV hk).maxRank_eq ⟨uniformizeToEdge H k e₀, by
    rw [uniformizeTo_edgeSet]; exact ⟨e₀, he₀, rfl⟩⟩

/-- If `V(H)` is finite, `H` is simple, and `H.maxRank ≤ k`, then `uniformizeTo H k` is simple. -/
theorem uniformizeTo_isSimpleHypergraph {H : Hypergraph V} (hV : V(H).Finite)
    (hsimp : IsSimpleHypergraph H) {k : ℕ} (hk : H.maxRank ≤ k) :
    IsSimpleHypergraph (uniformizeTo H k) := by
  rcases E(H).eq_empty_or_nonempty with hemp | ⟨e₀, he₀⟩
  · rw [isSimpleHypergraph_def, Hypergraph.hasNonemptyEdges_def]
    simp [uniformizeTo_edgeSet, hemp]
  · exact (isUniform_and_simple_of_ncard_eq
      (((hsimp.two_le_ncard he₀).trans
        (H.le_maxRank_of_mem (H.finite_edgeSet_of_finite_vertexSet hV) he₀)).trans hk)
      ((Hypergraph.isUniform_def _ _).mp (uniformizeTo_isUniform hV hk))).2

/-- If `H` is connected and has nonempty hyperedges, then `uniformizeTo H k` is connected for
every `k : ℕ`. -/
theorem uniformizeTo_isConnected {H : Hypergraph V} (hconn : H.IsConnected)
    (hne : H.HasNonemptyEdges) (k : ℕ) : (uniformizeTo H k).IsConnected :=
  isConnected_of_padded_edges hconn hne (uniformizeToEdge H k) Sum.inl
    (fun x hx ↦ by
      rw [uniformizeTo_vertexSet] at hx; rcases hx with ⟨u, hu, rfl⟩ | hx
      · exact Or.inl ⟨u, hu, rfl⟩
      · obtain ⟨e, he, j, hj, rfl⟩ := Set.mem_iUnion₂.mp hx
        exact Or.inr ⟨e, he, (mem_uniformizeToEdge_iff H k e _).mpr (Or.inr ⟨j, hj, rfl⟩)⟩)
    (fun u hu ↦ by rw [uniformizeTo_vertexSet]; exact Or.inl ⟨u, hu, rfl⟩)
    (fun e he ↦ by rw [uniformizeTo_edgeSet]; exact ⟨e, he, rfl⟩)
    (fun e _ u hu ↦ (mem_uniformizeToEdge_iff H k e _).mpr (Or.inl ⟨u, hu, rfl⟩))

/-- Canonical multigraph isomorphism between `lineMultigraph (uniformizeTo H k)` and
`lineMultigraph H` for any `H : Hypergraph V` and `k : ℕ`. -/
noncomputable def lineMultigraphUniformizeToIso (H : Hypergraph V) (k : ℕ) :
    (lineMultigraph (uniformizeTo H k)).Iso (lineMultigraph H) :=
  (lineMultigraphEdgeMapIso (uniformizeToEdge H k) Sum.inl (uniformizeTo_edgeSet H k)
    (uniformizeToEdge_injective H k).injOn Sum.inl_injective
    (fun _ _ hne ↦ uniformizeToEdge_inter_of_ne H k hne)).symm

/-- For every finite-vertex hypergraph `H` and every `k ≥ H.maxRank`, there exists a finite
`k`-uniform hypergraph `H'` (of rank `k` whenever `E(H).Nonempty`) with isomorphic line multigraph,
preserving simplicity and connectedness (when `H` has nonempty hyperedges). -/
theorem exists_k_uniform_hypergraph_lineMultigraph_iso {H : Hypergraph V} (hV : V(H).Finite) :
    ∀ k : ℕ, H.maxRank ≤ k →
      ∃ H' : Hypergraph (V ⊕ (Set V × ℕ)),
        V(H').Finite ∧ H'.IsUniform k ∧ (E(H).Nonempty → H'.maxRank = k) ∧
        (IsSimpleHypergraph H → IsSimpleHypergraph H') ∧
        (H.IsConnected → H.HasNonemptyEdges → H'.IsConnected) ∧
        Nonempty ((lineMultigraph H').Iso (lineMultigraph H)) := fun k hk ↦
  ⟨uniformizeTo H k, uniformizeTo_finite_vertexSet hV k, uniformizeTo_isUniform hV hk,
    fun hne ↦ uniformizeTo_maxRank hV hne hk,
      fun hsimp ↦ uniformizeTo_isSimpleHypergraph hV hsimp hk,
    fun hconn hne ↦ uniformizeTo_isConnected hconn hne k,
    ⟨lineMultigraphUniformizeToIso H k⟩⟩

/-- Connected simple `k`-uniformization: for every finite, simple, connected hypergraph `H` and
every `k ≥ H.maxRank`, there exists a finite, simple, connected, `k`-uniform hypergraph `H'` (of
rank `k` whenever `E(H).Nonempty`) whose line multigraph is isomorphic to `lineMultigraph H`. -/
theorem exists_connected_k_uniform_hypergraph_lineMultigraph_iso {H : Hypergraph V}
    (hV : V(H).Finite) (hsimp : IsSimpleHypergraph H) (hconn : H.IsConnected) :
    ∀ k : ℕ, H.maxRank ≤ k →
      ∃ H' : Hypergraph (V ⊕ (Set V × ℕ)),
        V(H').Finite ∧ IsSimpleHypergraph H' ∧ H'.IsConnected ∧
        H'.IsUniform k ∧ (E(H).Nonempty → H'.maxRank = k) ∧
        Nonempty ((lineMultigraph H').Iso (lineMultigraph H)) := fun k hk ↦
  ⟨uniformizeTo H k, uniformizeTo_finite_vertexSet hV k,
    uniformizeTo_isSimpleHypergraph hV hsimp hk,
    uniformizeTo_isConnected hconn hsimp.hasNonemptyEdges k, uniformizeTo_isUniform hV hk,
    fun hne ↦ uniformizeTo_maxRank hV hne hk, ⟨lineMultigraphUniformizeToIso H k⟩⟩

end Uniformization

/-! ### 5. Infinitely Many Hypergraphs Sharing a Line Multigraph -/

section InfinitelyManyRepresentations

variable {V : Type*}

/-- Expand a hyperedge `f` by adding `p` fresh vertices `Sum.inr j` (`j < p`) when `f = e`, and
leaving `Sum.inl '' f` unchanged otherwise. -/
noncomputable def padSingleEdgeMap (e : Set V) (p : ℕ) (f : Set V) : Set (V ⊕ ℕ) :=
  @ite (Set (V ⊕ ℕ)) (f = e) (Classical.propDecidable _)
    (Sum.inl '' f ∪ Sum.inr '' {j : ℕ | j < p}) (Sum.inl '' f)

/-- Obtain `H(e, p) : Hypergraph (V ⊕ ℕ)` from `H` by adding `p` fresh vertices `Sum.inr j`
(`j < p`), adjoining them to `e` when `e ∈ E(H)` (and as isolated vertices when `e ∉ E(H)`). -/
noncomputable def padSingleEdge (H : Hypergraph V) (e : Set V) (p : ℕ) : Hypergraph (V ⊕ ℕ) where
  vertexSet := Sum.inl '' V(H) ∪ Sum.inr '' {j : ℕ | j < p}
  edgeSet := padSingleEdgeMap e p '' E(H)
  subset_vertexSet_of_mem_edgeSet' := by
    rintro _ ⟨f, hf, rfl⟩ x hx; dsimp only [padSingleEdgeMap] at hx
    split_ifs at hx
    · rcases hx with ⟨v, hv, rfl⟩ | ⟨j, hj, rfl⟩
      · exact Or.inl ⟨v, H.mem_vertexSet_of_mem_edgeSet hf hv, rfl⟩
      · exact Or.inr ⟨j, hj, rfl⟩
    · obtain ⟨v, hv, rfl⟩ := hx; exact Or.inl ⟨v, H.mem_vertexSet_of_mem_edgeSet hf hv, rfl⟩

/-- Vertex set of `padSingleEdge H e p`. -/
theorem padSingleEdge_vertexSet (H : Hypergraph V) (e : Set V) (p : ℕ) :
    V(padSingleEdge H e p) = Sum.inl '' V(H) ∪ Sum.inr '' {j : ℕ | j < p} := (rfl)

/-- Hyperedge set of `padSingleEdge H e p`. -/
theorem padSingleEdge_edgeSet (H : Hypergraph V) (e : Set V) (p : ℕ) :
    E(padSingleEdge H e p) = padSingleEdgeMap e p '' E(H) := (rfl)

/-- Vertex-set and hyperedge-set specification of `padSingleEdge`. -/
lemma padSingleEdge_def (H : Hypergraph V) (e : Set V) (p : ℕ) :
    V(padSingleEdge H e p) = Sum.inl '' V(H) ∪ Sum.inr '' {j : ℕ | j < p} ∧
      E(padSingleEdge H e p) = padSingleEdgeMap e p '' E(H) := ⟨rfl, rfl⟩

private lemma mem_padSingleEdgeMap_inl_iff (e : Set V) (p : ℕ) (f : Set V) (v : V) :
    Sum.inl v ∈ padSingleEdgeMap e p f ↔ v ∈ f := by
  dsimp only [padSingleEdgeMap]; split_ifs <;> simp

private lemma padSingleEdgeMap_injective (e : Set V) (p : ℕ) :
    Function.Injective (padSingleEdgeMap e p) := fun _ _ heq ↦ Set.ext fun v ↦ by
  simpa [mem_padSingleEdgeMap_inl_iff] using Set.ext_iff.mp heq (Sum.inl v)

private lemma padSingleEdgeMap_inter_of_ne (e : Set V) (p : ℕ) {f₁ f₂ : Set V} (hne : f₁ ≠ f₂) :
    padSingleEdgeMap e p f₁ ∩ padSingleEdgeMap e p f₂ = Sum.inl '' (f₁ ∩ f₂) := by
  ext (v | j)
  · simp [mem_padSingleEdgeMap_inl_iff]
  · simp only [Set.mem_inter_iff, Set.mem_image, reduceCtorEq, and_false, exists_false, iff_false,
      not_and]
    intro h1 h2; dsimp only [padSingleEdgeMap] at h1 h2
    split_ifs at h1 with hf1 <;> split_ifs at h2 with hf2
    · exact hne (hf1.trans hf2.symm)
    all_goals simp at h1 h2

/-- If `V(H)` is finite, then `V(padSingleEdge H e p)` is finite. -/
theorem padSingleEdge_finite_vertexSet {H : Hypergraph V} (hV : V(H).Finite) (e : Set V) (p : ℕ) :
    V(padSingleEdge H e p).Finite :=
  (hV.image _).union ((finite_Iio_nat p).image _)

/-- If `V(H)` is finite, the order of `padSingleEdge H e p` equals `H.order + p`. -/
theorem padSingleEdge_order {H : Hypergraph V} (hV : V(H).Finite) (e : Set V) (p : ℕ) :
    (padSingleEdge H e p).order = H.order + p := by
  have hdisj : Disjoint (Sum.inl '' V(H)) (Sum.inr '' {j : ℕ | j < p}) := by
    rw [Set.disjoint_left]; rintro _ ⟨_, _, rfl⟩ ⟨_, _, h⟩; cases h
  rw [Hypergraph.order_def, Hypergraph.order_def, padSingleEdge_vertexSet,
    Set.ncard_union_eq hdisj (hV.image _) ((finite_Iio_nat p).image _),
    Set.ncard_image_of_injective _ Sum.inl_injective,
    Set.ncard_image_of_injective _ Sum.inr_injective, ncard_Iio_eq]

/-- Padding a single hyperedge preserves `IsSimpleHypergraph`. -/
theorem padSingleEdge_isSimpleHypergraph {H : Hypergraph V} (hsimp : IsSimpleHypergraph H)
    (e : Set V) (p : ℕ) : IsSimpleHypergraph (padSingleEdge H e p) := by
  rw [isSimpleHypergraph_def]; refine ⟨?_, ?_, ?_⟩
  · rintro _ ⟨f, hf, rfl⟩; obtain ⟨v, hv⟩ := hsimp.hasNonemptyEdges f hf
    exact ⟨Sum.inl v, (mem_padSingleEdgeMap_inl_iff e p f v).mpr hv⟩
  · rintro _ ⟨f, hf, rfl⟩
    have hff : f.Finite := hsimp.finite_of_mem_edgeSet hf
    have hsub : Sum.inl '' f ⊆ padSingleEdgeMap e p f := fun x ⟨v, hv, hx⟩ ↦
      hx ▸ (mem_padSingleEdgeMap_inl_iff e p f v).mpr hv
    have hfin_map : (padSingleEdgeMap e p f).Finite := by
      dsimp only [padSingleEdgeMap]; split_ifs
      · exact (hff.image _).union ((finite_Iio_nat p).image _)
      · exact hff.image _
    exact ⟨hfin_map, (Set.ncard_image_of_injective f Sum.inl_injective ▸
      hsimp.two_le_ncard hf).trans (Set.ncard_le_ncard hsub hfin_map)⟩
  · rintro _ ⟨f₁, hf₁, rfl⟩ _ ⟨f₂, hf₂, rfl⟩ hsub
    rw [hsimp.eq_of_subset hf₁ hf₂ fun v hv ↦
      (mem_padSingleEdgeMap_inl_iff e p f₂ v).mp
        (hsub ((mem_padSingleEdgeMap_inl_iff e p f₁ v).mpr hv))]

/-- When `H` is connected with nonempty hyperedges and `e ∈ E(H)`, `padSingleEdge H e p` is
connected. -/
theorem padSingleEdge_isConnected {H : Hypergraph V} (hconn : H.IsConnected)
    (hne : H.HasNonemptyEdges) {e : Set V} (he : e ∈ E(H)) (p : ℕ) :
    (padSingleEdge H e p).IsConnected :=
  isConnected_of_padded_edges hconn hne (padSingleEdgeMap e p) Sum.inl
    (fun x hx ↦ by
      rw [padSingleEdge_vertexSet] at hx; rcases hx with ⟨u, hu, rfl⟩ | ⟨j, hj, rfl⟩
      · exact Or.inl ⟨u, hu, rfl⟩
      · refine Or.inr ⟨e, he, ?_⟩; dsimp only [padSingleEdgeMap]
        rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h]; exact Or.inr ⟨j, hj, rfl⟩)
    (fun u hu ↦ by rw [padSingleEdge_vertexSet]; exact Or.inl ⟨u, hu, rfl⟩)
    (fun f hf ↦ by rw [padSingleEdge_edgeSet]; exact ⟨f, hf, rfl⟩)
    (fun f _ u hu ↦ (mem_padSingleEdgeMap_inl_iff e p f u).mpr hu)

/-- Canonical multigraph isomorphism between `lineMultigraph (padSingleEdge H e p)` and
`lineMultigraph H` for any `H : Hypergraph V`, `e : Set V`, and `p : ℕ`. -/
noncomputable def lineMultigraphPadSingleEdgeIso (H : Hypergraph V) (e : Set V) (p : ℕ) :
    (lineMultigraph (padSingleEdge H e p)).Iso (lineMultigraph H) :=
  (lineMultigraphEdgeMapIso (padSingleEdgeMap e p) Sum.inl (padSingleEdge_edgeSet H e p)
    (padSingleEdgeMap_injective e p).injOn Sum.inl_injective
    (fun _ _ hne ↦ padSingleEdgeMap_inter_of_ne e p hne)).symm

/-- For every finite simple hypergraph `H` with `E(H).Nonempty`, padding a single hyperedge
`e ∈ E(H)` with `p` degree-one vertices yields a countable family `f : ℕ → Hypergraph (V ⊕ ℕ)` of
finite simple pairwise non-isomorphic hypergraphs (connected whenever `H` is connected) all having
line multigraph isomorphic to `lineMultigraph H`. -/
theorem exists_infinite_nonIso_hypergraphs_same_lineMultigraph {H : Hypergraph V}
    (hV : V(H).Finite) (hsimp : IsSimpleHypergraph H) (heE : E(H).Nonempty) :
    ∃ f : ℕ → Hypergraph (V ⊕ ℕ),
      (∀ p, V(f p).Finite ∧ IsSimpleHypergraph (f p) ∧ (f p).order = H.order + p) ∧
      (∀ p, Nonempty ((lineMultigraph (f p)).Iso (lineMultigraph H))) ∧
      (∀ p₁ p₂, p₁ ≠ p₂ → ¬ Nonempty ((f p₁).Iso (f p₂))) ∧
      (H.IsConnected → ∀ p, (f p).IsConnected) := by
  obtain ⟨e, he⟩ := heE
  exact ⟨fun p ↦ padSingleEdge H e p,
    fun p ↦ ⟨padSingleEdge_finite_vertexSet hV e p, padSingleEdge_isSimpleHypergraph hsimp e p,
      padSingleEdge_order hV e p⟩,
    fun p ↦ ⟨lineMultigraphPadSingleEdgeIso H e p⟩,
    fun p₁ p₂ hne ⟨φ⟩ ↦ hne (Nat.add_left_cancel ((padSingleEdge_order hV e p₁).symm.trans
      (φ.order_eq.trans (padSingleEdge_order hV e p₂)))),
    fun hconn p ↦ padSingleEdge_isConnected hconn hsimp.hasNonemptyEdges he p⟩

/-- For any finite-vertex hypergraph `H` (including `E(H) = ∅`), there exist infinitely many
pairwise non-isomorphic finite-vertex hypergraphs sharing the same line multigraph up to
isomorphism (and preserving simplicity when `H` is simple). -/
theorem exists_infinite_hypergraphs_same_lineMultigraph {H : Hypergraph V} (hV : V(H).Finite) :
    ∃ f : ℕ → Hypergraph (V ⊕ ℕ),
      (∀ p, V(f p).Finite ∧ (f p).order = H.order + p) ∧
      (IsSimpleHypergraph H → ∀ p, IsSimpleHypergraph (f p)) ∧
      (∀ p, Nonempty ((lineMultigraph (f p)).Iso (lineMultigraph H))) ∧
      (∀ p₁ p₂, p₁ ≠ p₂ → ¬ Nonempty ((f p₁).Iso (f p₂))) :=
  ⟨fun p ↦ padSingleEdge H ∅ p,
    fun p ↦ ⟨padSingleEdge_finite_vertexSet hV ∅ p, padSingleEdge_order hV ∅ p⟩,
    fun hsimp p ↦ padSingleEdge_isSimpleHypergraph hsimp ∅ p,
    fun p ↦ ⟨lineMultigraphPadSingleEdgeIso H ∅ p⟩,
    fun p₁ p₂ hne ⟨φ⟩ ↦ hne (Nat.add_left_cancel ((padSingleEdge_order hV ∅ p₁).symm.trans
      (φ.order_eq.trans (padSingleEdge_order hV ∅ p₂))))⟩

end InfinitelyManyRepresentations

end Papers.arxiv_2601_09174
