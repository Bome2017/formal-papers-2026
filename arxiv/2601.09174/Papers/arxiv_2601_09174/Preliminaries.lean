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

public import PaperLib.Combinatorics.Hypergraph.BergePath
public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_2601_09174.GraphMatrixSupport
public import TauCeti.Combinatorics.Graph.Connectivity.Component

/-!
# Preliminaries on Hypergraphs and Line Multigraphs

This module formalizes the foundational definitions and preliminary structural lemmas for
hypergraphs and their line multigraphs from Section 2 of Kauê Cardoso, "Line Multigraphs of
General Hypergraphs" (`arXiv:2601.09174v2`). It reuses the canonical `Hypergraph V` and
`Graph α β` carriers together with their invariant, walk, component, and multiplicity APIs, and
introduces hypergraph co-rank (`coRank`), simple hypergraphs (`IsSimpleHypergraph`), the line
multigraph `lineMultigraph`, the running five-vertex example (`exampleFigureOne`), average
hypergraph vertex degree (`hypergraphAvgDegree`), and the connectivity and linearity
characterizations of line multigraphs, all under standard Lean axioms inside
`namespace Papers.arxiv_2601_09174`.

## Main declarations

- `coRank`, `IsSimpleHypergraph`: co-rank (`sInf (Set.ncard '' E(H))`), simple hypergraphs
  (nonempty hyperedges of cardinality at least `2` with no inclusion between hyperedges), and
  their invariance under `Hypergraph.Iso`.
- `lineMultigraph`, `lineMultigraphVertexEquiv`: the loopless multigraph on `E(H)` whose edges
  between distinct hyperedges `e₁` and `e₂` are indexed by shared vertices `v ∈ e₁ ∩ e₂`, with
  multiplicity `(e₁ ∩ e₂).ncard`, underlying simple graph isomorphic to `H.lineGraph`, and
  functoriality under `Hypergraph.Iso`.
- `exampleFigureOne`, `exampleFigureOne_spec`: the `3`-uniform `5`-vertex hypergraph
  `{{0, 1, 2}, {0, 3, 4}, {2, 3, 4}}` and verification of its order, size, rank, co-rank,
  connectedness, simplicity, and line multigraph multiplicities.
- `hypergraphAvgDegree`, `not_isIsolated_of_isConnected_nonempty`: real-valued average vertex
  degree and absence of isolated vertices in connected hypergraphs with nonempty hyperedge sets.
- `graph_connected_iff_forall_isPath`, `isConnected_lineMultigraph_iff`,
  `isConnected_lineMultigraph_of_isConnected`: path characterization of multigraph connectedness
  and equivalence between connectedness of `H` and `lineMultigraph H`.
- `simple_lineMultigraph_iff_isLinear`: `lineMultigraph H` is a simple graph if and only if `H` is
  linear.

## Source correspondence

Source file: `Line_Arxiv.tex` (, lines 105–188):

- Definition (lines 102–104): `coRank`, `coRank_def`, `bot_coRank`, `trivialOn_coRank`,
  `coRank_le_ncard`, `le_coRank_of_forall`, `coRank_le_maxRank`, `coRank_eq_of_isUniform`,
  `one_le_coRank`, `IsSimpleHypergraph`, `isSimpleHypergraph_def`,
  `IsSimpleHypergraph.hasNonemptyEdges`, `IsSimpleHypergraph.finite_of_mem_edgeSet`,
  `IsSimpleHypergraph.two_le_ncard`, `IsSimpleHypergraph.eq_of_subset`,
  `IsSimpleHypergraph.two_le_coRank`, `isSimpleHypergraph_iff_of_iso` (alongside canonical
  `Hypergraph.order`, `Hypergraph.size`, `Hypergraph.HasNonemptyEdges`, `Hypergraph.IsUniform`,
  and `Hypergraph.maxRank`).
- Definition (lines 107–109): `lineMultigraph`, `lineMultigraph_def`, `lineMultigraph_vertexSet`,
  `lineMultigraphVertexEquiv`, `coe_lineMultigraphVertexEquiv`,
  `coe_lineMultigraphVertexEquiv_symm`, `mem_lineMultigraph_edgeSet_iff`,
  `lineMultigraph_isLink_iff`, `lineMultigraph_adj_iff`, `instLooplessLineMultigraph`,
  `lineMultigraph_linkEdgeSet_eq`, `lineMultigraph_edgeMultiplicity_eq`,
  `lineMultigraph_edgeMultiplicity_self`, `lineMultigraph_edgeMultiplicity_eq_zero_of_notMem`,
  `finite_vertexSet_lineMultigraph`, `finite_edgeSet_lineMultigraph`,
  `lineMultigraphToSimpleGraphIsoLineGraph`, `lineMultigraphToSimpleGraphIsoLineGraph_apply`,
  `isoLineMultigraphIso`, `isoLineMultigraphIso_vertexEquiv_apply`,
  `isoLineMultigraphIso_edgeEquiv_fst`.
- Example (lines 112–144, ): `exampleFigureOne`, `exampleFigureOne_def`,
  `exampleFigureOne_vertexSet`, `exampleFigureOne_edgeSet`, `exampleFigureOne_spec`.
- Definition (lines 146–149): `hypergraphAvgDegree`, `hypergraphAvgDegree_def`,
  `hypergraphAvgDegree_eq_sum_div`, `order_mul_hypergraphAvgDegree_eq_sum`,
  `hypergraphAvgDegree_nonneg`, `not_isIsolated_of_isConnected_nonempty` (alongside canonical
  `Hypergraph.incEdges`, `Hypergraph.degree`, `Hypergraph.IsIsolated`, `Hypergraph.maxDegree`,
  and `Hypergraph.minDegree`).
- Definition & Lemma (, lines 151–163): `graph_connected_iff_forall_isPath`,
  `isConnected_lineMultigraph_iff`, `isConnected_lineMultigraph_of_isConnected`.
- Definition & Lemma (lines 167–178): `simple_lineMultigraph_iff_isLinear` (alongside canonical
  `Hypergraph.IsLinear`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2601_09174

open scoped Finset Hypergraph Sym2

/-! ### Co-rank and Simple Hypergraphs -/

section CoRankAndSimple

variable {V α β : Type*}

/-- The *co-rank* of a hypergraph `H`: the infimum `sInf (Set.ncard '' E(H))` of the natural
cardinalities of its hyperedges (`0` when `E(H) = ∅`). -/
noncomputable def coRank (H : Hypergraph V) : ℕ :=
  sInf (Set.ncard '' E(H))

/-- Definitional unfolding of `coRank`. -/
lemma coRank_def (H : Hypergraph V) : coRank H = sInf (Set.ncard '' E(H)) := (rfl)

/-- The empty hypergraph `⊥` has co-rank `0`. -/
@[simp]
theorem bot_coRank : coRank (⊥ : Hypergraph V) = 0 := by
  simp [coRank_def]

/-- The edgeless hypergraph `Hypergraph.trivialOn s` has co-rank `0`. -/
@[simp]
theorem trivialOn_coRank (s : Set V) : coRank (Hypergraph.trivialOn s) = 0 := by
  simp [coRank_def]

/-- The co-rank `coRank H` is at most `e.ncard` for every hyperedge `e ∈ E(H)`. -/
theorem coRank_le_ncard {H : Hypergraph V} {e : Set V} (he : e ∈ E(H)) :
    coRank H ≤ e.ncard :=
  Nat.sInf_le (Set.mem_image_of_mem Set.ncard he)

/-- If `E(H)` is nonempty and every hyperedge has `ncard` at least `k`, then `k ≤ coRank H`. -/
theorem le_coRank_of_forall {H : Hypergraph V} {k : ℕ} (hne : E(H).Nonempty)
    (h : ∀ e ∈ E(H), k ≤ e.ncard) : k ≤ coRank H :=
  le_csInf (hne.image Set.ncard) fun _ ⟨e, he, hke⟩ ↦ hke ▸ h e he

/-- In a hypergraph with finite vertex set and nonempty hyperedge set, `coRank H ≤ H.maxRank`. -/
theorem coRank_le_maxRank {H : Hypergraph V} (hV : V(H).Finite) (hne : E(H).Nonempty) :
    coRank H ≤ H.maxRank := by
  obtain ⟨e, he⟩ := hne
  exact (coRank_le_ncard he).trans
    (H.le_maxRank_of_mem (H.finite_edgeSet_of_finite_vertexSet hV) he)

/-- Every nonempty `r`-uniform hypergraph has co-rank `r`. -/
theorem coRank_eq_of_isUniform {H : Hypergraph V} {r : ℕ} (hu : H.IsUniform r)
    (hne : E(H).Nonempty) : coRank H = r := by
  obtain ⟨e, he⟩ := hne
  exact le_antisymm ((coRank_le_ncard he).trans_eq (hu.ncard_eq he))
    (le_coRank_of_forall ⟨e, he⟩ fun _ hf ↦ (hu.ncard_eq hf).ge)

/-- In a hypergraph with finite vertex set, nonempty hyperedge set, and nonempty hyperedges,
`1 ≤ coRank H`. -/
theorem one_le_coRank {H : Hypergraph V} (hV : V(H).Finite) (hne : E(H).Nonempty)
    (hneE : H.HasNonemptyEdges) : 1 ≤ coRank H :=
  le_coRank_of_forall hne fun e he ↦
    (Set.ncard_pos (H.finite_of_mem_edgeSet hV he)).mpr (hneE e he)

/-- A hypergraph `H` is a *simple hypergraph* if every hyperedge is nonempty, finite of
cardinality at least `2`, and no hyperedge is contained in another. -/
def IsSimpleHypergraph (H : Hypergraph V) : Prop :=
  H.HasNonemptyEdges ∧ (∀ e ∈ E(H), e.Finite ∧ 2 ≤ e.ncard) ∧
    ∀ e₁ ∈ E(H), ∀ e₂ ∈ E(H), e₁ ⊆ e₂ → e₁ = e₂

/-- Definitional unfolding of `IsSimpleHypergraph`. -/
lemma isSimpleHypergraph_def (H : Hypergraph V) :
    IsSimpleHypergraph H ↔
      H.HasNonemptyEdges ∧ (∀ e ∈ E(H), e.Finite ∧ 2 ≤ e.ncard) ∧
        ∀ e₁ ∈ E(H), ∀ e₂ ∈ E(H), e₁ ⊆ e₂ → e₁ = e₂ := Iff.rfl

/-- A simple hypergraph has nonempty hyperedges. -/
theorem IsSimpleHypergraph.hasNonemptyEdges {H : Hypergraph V} (h : IsSimpleHypergraph H) :
    H.HasNonemptyEdges :=
  h.1

/-- Every hyperedge of a simple hypergraph is finite. -/
theorem IsSimpleHypergraph.finite_of_mem_edgeSet {H : Hypergraph V} (h : IsSimpleHypergraph H)
    {e : Set V} (he : e ∈ E(H)) : e.Finite :=
  (h.2.1 e he).1

/-- Every hyperedge of a simple hypergraph has natural cardinality at least `2`. -/
theorem IsSimpleHypergraph.two_le_ncard {H : Hypergraph V} (h : IsSimpleHypergraph H)
    {e : Set V} (he : e ∈ E(H)) : 2 ≤ e.ncard :=
  (h.2.1 e he).2

/-- No hyperedge of a simple hypergraph is a proper subset of another hyperedge. -/
theorem IsSimpleHypergraph.eq_of_subset {H : Hypergraph V} (h : IsSimpleHypergraph H)
    {e₁ e₂ : Set V} (he₁ : e₁ ∈ E(H)) (he₂ : e₂ ∈ E(H)) (hsub : e₁ ⊆ e₂) : e₁ = e₂ :=
  h.2.2 e₁ he₁ e₂ he₂ hsub

/-- Every simple hypergraph with nonempty hyperedge set has co-rank at least `2`. -/
theorem IsSimpleHypergraph.two_le_coRank {H : Hypergraph V} (h : IsSimpleHypergraph H)
    (hne : E(H).Nonempty) : 2 ≤ coRank H :=
  le_coRank_of_forall hne fun _ he ↦ h.two_le_ncard he

/-- The empty hypergraph `⊥` is vacuously a simple hypergraph. -/
@[simp]
theorem bot_isSimpleHypergraph : IsSimpleHypergraph (⊥ : Hypergraph V) := by
  simp [isSimpleHypergraph_def]

/-- Every edgeless hypergraph `Hypergraph.trivialOn s` is vacuously a simple hypergraph. -/
@[simp]
theorem trivialOn_isSimpleHypergraph (s : Set V) :
    IsSimpleHypergraph (Hypergraph.trivialOn s) := by
  simp [isSimpleHypergraph_def]

private lemma mapSet_mono {G : Hypergraph α} {H : Hypergraph β} (e : V(G) ≃ V(H))
    {s₁ s₂ : Set α} (hsub : s₁ ⊆ s₂) : Hypergraph.mapSet e s₁ ⊆ Hypergraph.mapSet e s₂ := by
  intro y hy
  obtain ⟨x, hx, rfl⟩ := (Hypergraph.mem_mapSet_iff e).mp hy
  exact (Hypergraph.mem_mapSet_iff e).mpr ⟨x, hsub hx, rfl⟩

private lemma isSimpleHypergraph_of_iso {G : Hypergraph α} {H : Hypergraph β} (φ : G.Iso H)
    (hG : IsSimpleHypergraph G) : IsSimpleHypergraph H := by
  rw [isSimpleHypergraph_def]
  refine ⟨?_, ?_, ?_⟩
  · intro f hf
    rw [← φ.map_edgeSet] at hf
    obtain ⟨e, he, rfl⟩ := hf
    obtain ⟨u, hu⟩ := hG.hasNonemptyEdges e he
    exact ⟨(φ.toEquiv ⟨u, G.mem_vertexSet_of_mem_edgeSet he hu⟩).1,
      (Hypergraph.val_mem_mapSet_iff φ.toEquiv _).mpr hu⟩
  · intro f hf
    rw [← φ.map_edgeSet] at hf
    obtain ⟨e, he, rfl⟩ := hf
    have hsub := G.subset_vertexSet_of_mem_edgeSet he
    rw [Hypergraph.finite_mapSet_iff φ.toEquiv hsub, Hypergraph.ncard_mapSet φ.toEquiv hsub]
    exact ⟨hG.finite_of_mem_edgeSet he, hG.two_le_ncard he⟩
  · intro f₁ hf₁ f₂ hf₂ hsub
    rw [← φ.map_edgeSet] at hf₁ hf₂
    obtain ⟨e₁, he₁, rfl⟩ := hf₁
    obtain ⟨e₂, he₂, rfl⟩ := hf₂
    have hsub' : e₁ ⊆ e₂ := by
      have hm := mapSet_mono φ.toEquiv.symm hsub
      rwa [Hypergraph.mapSet_symm_mapSet φ.toEquiv (G.subset_vertexSet_of_mem_edgeSet he₁),
        Hypergraph.mapSet_symm_mapSet φ.toEquiv (G.subset_vertexSet_of_mem_edgeSet he₂)] at hm
    rw [hG.eq_of_subset he₁ he₂ hsub']

/-- Hypergraph isomorphisms preserve `IsSimpleHypergraph`. -/
theorem isSimpleHypergraph_iff_of_iso {G : Hypergraph α} {H : Hypergraph β} (φ : G.Iso H) :
    IsSimpleHypergraph G ↔ IsSimpleHypergraph H :=
  ⟨isSimpleHypergraph_of_iso φ, isSimpleHypergraph_of_iso φ.symm⟩

end CoRankAndSimple

/-! ### Line Multigraphs -/

section LineMultigraph

variable {V α β : Type*}

/-- The *line multigraph* of a hypergraph `H`: the multigraph whose vertices are the hyperedges
`E(H)` and whose edges between distinct hyperedges `e₁ ≠ e₂` are pairs `(s(e₁, e₂), v)` indexed
by shared vertices `v ∈ e₁ ∩ e₂`. -/
@[expose] def lineMultigraph (H : Hypergraph V) : Graph (Set V) (Sym2 (Set V) × V) where
  vertexSet := E(H)
  edgeSet := {p | ∃ e₁ ∈ E(H), ∃ e₂ ∈ E(H), e₁ ≠ e₂ ∧ p.2 ∈ e₁ ∩ e₂ ∧ p.1 = s(e₁, e₂)}
  IsLink p e₁ e₂ := e₁ ∈ E(H) ∧ e₂ ∈ E(H) ∧ e₁ ≠ e₂ ∧ p.2 ∈ e₁ ∩ e₂ ∧ p.1 = s(e₁, e₂)
  isLink_symm _ _ := ⟨fun _ _ ⟨he₁, he₂, hne, hv, hp⟩ ↦
    ⟨he₂, he₁, hne.symm, Set.inter_comm _ _ ▸ hv, hp.trans Sym2.eq_swap⟩⟩
  eq_or_eq_of_isLink_of_isLink _ e₁ e₂ f₁ f₂ h₁ h₂ := by
    rcases Sym2.eq_iff.mp (h₁.2.2.2.2.symm.trans h₂.2.2.2.2) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr rfl
  edge_mem_iff_exists_isLink p := by
    simp only [Set.mem_ofPred_eq]
    exact ⟨fun ⟨e₁, he₁, e₂, he₂, h⟩ ↦ ⟨e₁, e₂, he₁, he₂, h⟩,
      fun ⟨e₁, e₂, he₁, he₂, h⟩ ↦ ⟨e₁, he₁, e₂, he₂, h⟩⟩
  left_mem_of_isLink _ _ _ h := h.1

/-- Definitional unfolding of `lineMultigraph`. -/
lemma lineMultigraph_def (H : Hypergraph V) :
    lineMultigraph H =
      { vertexSet := E(H)
        edgeSet := {p | ∃ e₁ ∈ E(H), ∃ e₂ ∈ E(H), e₁ ≠ e₂ ∧ p.2 ∈ e₁ ∩ e₂ ∧ p.1 = s(e₁, e₂)}
        IsLink := fun p e₁ e₂ ↦
          e₁ ∈ E(H) ∧ e₂ ∈ E(H) ∧ e₁ ≠ e₂ ∧ p.2 ∈ e₁ ∩ e₂ ∧ p.1 = s(e₁, e₂)
        isLink_symm := (lineMultigraph H).isLink_symm
        eq_or_eq_of_isLink_of_isLink := (lineMultigraph H).eq_or_eq_of_isLink_of_isLink
        edge_mem_iff_exists_isLink := (lineMultigraph H).edge_mem_iff_exists_isLink
        left_mem_of_isLink := (lineMultigraph H).left_mem_of_isLink } := (rfl)

/-- The vertex set of `lineMultigraph H` is `E(H)`. -/
theorem lineMultigraph_vertexSet (H : Hypergraph V) :
    Graph.vertexSet (lineMultigraph H) = E(H) := (rfl)

/-- Canonical equivalence between `Graph.vertexSet (lineMultigraph H)` and `E(H)`. -/
def lineMultigraphVertexEquiv (H : Hypergraph V) :
    Graph.vertexSet (lineMultigraph H) ≃ E(H) where
  toFun e := ⟨e.1, (lineMultigraph_vertexSet H) ▸ e.2⟩
  invFun e := ⟨e.1, (lineMultigraph_vertexSet H).symm ▸ e.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Underlying set equality for `lineMultigraphVertexEquiv`. -/
@[simp]
theorem coe_lineMultigraphVertexEquiv (H : Hypergraph V)
    (e : Graph.vertexSet (lineMultigraph H)) :
    (lineMultigraphVertexEquiv H e : Set V) = e.1 := (rfl)

/-- Underlying set equality for `(lineMultigraphVertexEquiv H).symm`. -/
@[simp]
theorem coe_lineMultigraphVertexEquiv_symm (H : Hypergraph V) (e : E(H)) :
    ((lineMultigraphVertexEquiv H).symm e : Set V) = e.1 := (rfl)

/-- Characterization of edge-set membership in `lineMultigraph H`. -/
@[simp, grind =]
theorem mem_lineMultigraph_edgeSet_iff (H : Hypergraph V) (p : Sym2 (Set V) × V) :
    p ∈ Graph.edgeSet (lineMultigraph H) ↔
      ∃ e₁ ∈ E(H), ∃ e₂ ∈ E(H), e₁ ≠ e₂ ∧ p.2 ∈ e₁ ∩ e₂ ∧ p.1 = s(e₁, e₂) := Iff.rfl

/-- Characterization of the binary link relation in `lineMultigraph H`. -/
@[simp, grind =]
theorem lineMultigraph_isLink_iff (H : Hypergraph V) (p : Sym2 (Set V) × V) (e₁ e₂ : Set V) :
    (lineMultigraph H).IsLink p e₁ e₂ ↔
      e₁ ∈ E(H) ∧ e₂ ∈ E(H) ∧ e₁ ≠ e₂ ∧ p.2 ∈ e₁ ∩ e₂ ∧ p.1 = s(e₁, e₂) := Iff.rfl

/-- Two hyperedges are adjacent in `lineMultigraph H` iff they belong to `E(H)`, are distinct,
and have nonempty intersection. -/
@[simp, grind =]
theorem lineMultigraph_adj_iff (H : Hypergraph V) (e₁ e₂ : Set V) :
    (lineMultigraph H).Adj e₁ e₂ ↔
      e₁ ∈ E(H) ∧ e₂ ∈ E(H) ∧ e₁ ≠ e₂ ∧ (e₁ ∩ e₂).Nonempty := by
  constructor
  · rintro ⟨p, hp⟩
    rw [lineMultigraph_isLink_iff] at hp
    exact ⟨hp.1, hp.2.1, hp.2.2.1, ⟨p.2, hp.2.2.2.1⟩⟩
  · rintro ⟨he₁, he₂, hne, v, hv⟩
    exact ⟨(s(e₁, e₂), v), (lineMultigraph_isLink_iff H _ _ _).mpr ⟨he₁, he₂, hne, hv, rfl⟩⟩

/-- The line multigraph `lineMultigraph H` is always loopless. -/
instance instLooplessLineMultigraph (H : Hypergraph V) : (lineMultigraph H).Loopless where
  not_isLoopAt p e h := by
    rw [← Graph.isLink_self_iff, lineMultigraph_isLink_iff] at h
    exact h.2.2.1 rfl

/-- The link edge set between distinct hyperedges `e₁ ≠ e₂` in `lineMultigraph H` is the image
of `e₁ ∩ e₂` under `fun v ↦ (s(e₁, e₂), v)`. -/
theorem lineMultigraph_linkEdgeSet_eq (H : Hypergraph V) {e₁ e₂ : Set V}
    (he₁ : e₁ ∈ E(H)) (he₂ : e₂ ∈ E(H)) (hne : e₁ ≠ e₂) :
    graphLinkEdgeSet (lineMultigraph H) e₁ e₂ = (fun v ↦ (s(e₁, e₂), v)) '' (e₁ ∩ e₂) := by
  ext ⟨q, v⟩
  simp only [mem_graphLinkEdgeSet_iff, lineMultigraph_isLink_iff, Set.mem_image, Prod.mk.injEq]
  constructor
  · rintro ⟨-, -, -, hv, hq⟩
    exact ⟨v, hv, hq.symm, rfl⟩
  · rintro ⟨w, hw, hq, rfl⟩
    exact ⟨he₁, he₂, hne, hw, hq.symm⟩

/-- The edge multiplicity between distinct hyperedges `e₁ ≠ e₂` in `lineMultigraph H` equals
`(e₁ ∩ e₂).ncard`. -/
theorem lineMultigraph_edgeMultiplicity_eq (H : Hypergraph V) {e₁ e₂ : Set V}
    (he₁ : e₁ ∈ E(H)) (he₂ : e₂ ∈ E(H)) (hne : e₁ ≠ e₂) :
    graphEdgeMultiplicity (lineMultigraph H) e₁ e₂ = (e₁ ∩ e₂).ncard := by
  rw [graphEdgeMultiplicity_def, lineMultigraph_linkEdgeSet_eq H he₁ he₂ hne,
    Set.ncard_image_of_injective _ fun _ _ h ↦ (Prod.mk.inj h).2]

/-- Every vertex in `lineMultigraph H` has edge multiplicity `0` with itself. -/
@[simp]
theorem lineMultigraph_edgeMultiplicity_self (H : Hypergraph V) (e : Set V) :
    graphEdgeMultiplicity (lineMultigraph H) e e = 0 := by
  have hemp : graphLinkEdgeSet (lineMultigraph H) e e = ∅ := by
    ext p
    simp [mem_graphLinkEdgeSet_iff]
  rw [graphEdgeMultiplicity_def, hemp, Set.ncard_empty]

/-- If either `e₁ ∉ E(H)` or `e₂ ∉ E(H)`, the edge multiplicity between `e₁` and `e₂` in
`lineMultigraph H` is `0`. -/
theorem lineMultigraph_edgeMultiplicity_eq_zero_of_notMem (H : Hypergraph V) {e₁ e₂ : Set V}
    (h : e₁ ∉ E(H) ∨ e₂ ∉ E(H)) : graphEdgeMultiplicity (lineMultigraph H) e₁ e₂ = 0 := by
  have hemp : graphLinkEdgeSet (lineMultigraph H) e₁ e₂ = ∅ := by
    ext p
    simp only [mem_graphLinkEdgeSet_iff, lineMultigraph_isLink_iff, Set.mem_empty_iff_false,
      iff_false]
    rintro ⟨he₁, he₂, -⟩
    exact h.elim (· he₁) (· he₂)
  rw [graphEdgeMultiplicity_def, hemp, Set.ncard_empty]

/-- If `V(H)` is finite, then the vertex set `V(lineMultigraph H)` is finite. -/
theorem finite_vertexSet_lineMultigraph {H : Hypergraph V} (hV : V(H).Finite) :
    (Graph.vertexSet (lineMultigraph H)).Finite := by
  rw [lineMultigraph_vertexSet]
  exact H.finite_edgeSet_of_finite_vertexSet hV

/-- If `V(H)` is finite, then the edge set `E(lineMultigraph H)` is finite. -/
theorem finite_edgeSet_lineMultigraph {H : Hypergraph V} (hV : V(H).Finite) :
    (Graph.edgeSet (lineMultigraph H)).Finite := by
  have hE : E(H).Finite := H.finite_edgeSet_of_finite_vertexSet hV
  have hprod : ((fun q : Set V × Set V ↦ s(q.1, q.2)) '' (E(H) ×ˢ E(H))).Finite :=
    (hE.prod hE).image _
  refine (hprod.prod hV).subset fun p hp ↦ ?_
  obtain ⟨e₁, he₁, e₂, he₂, -, hv, hp1⟩ := (mem_lineMultigraph_edgeSet_iff H p).mp hp
  exact ⟨⟨(e₁, e₂), ⟨he₁, he₂⟩, hp1.symm⟩, H.mem_vertexSet_of_mem_edgeSet he₁ hv.1⟩

/-- The underlying simple graph of `lineMultigraph H` is canonically isomorphic to
`H.lineGraph`. -/
def lineMultigraphToSimpleGraphIsoLineGraph (H : Hypergraph V) :
    (lineMultigraph H).toSimpleGraph ≃g H.lineGraph where
  toEquiv := ⟨fun e ↦ ⟨e.1, e.2⟩, fun e ↦ ⟨e.1, e.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  map_rel_iff' {e₁ e₂} := by
    rw [Graph.toSimpleGraph_adj_iff, lineMultigraph_adj_iff, Hypergraph.lineGraph_adj]
    exact ⟨fun ⟨hne, hinter⟩ ↦ ⟨e₁.2, e₂.2, Subtype.coe_ne_coe.mpr hne, hinter⟩,
      fun ⟨_, _, hne, hinter⟩ ↦ ⟨Subtype.coe_ne_coe.mp hne, hinter⟩⟩

/-- `lineMultigraphToSimpleGraphIsoLineGraph` acts as the identity on underlying hyperedges. -/
@[simp]
theorem lineMultigraphToSimpleGraphIsoLineGraph_apply (H : Hypergraph V)
    (e : Graph.vertexSet (lineMultigraph H)) :
    (lineMultigraphToSimpleGraphIsoLineGraph H e : Set V) = e.1 := (rfl)

/-- A hypergraph isomorphism `φ : G.Iso H` induces a multigraph isomorphism between
`lineMultigraph G` and `lineMultigraph H`. -/
def isoLineMultigraphIso {G : Hypergraph α} {H : Hypergraph β} (φ : G.Iso H) :
    (lineMultigraph G).Iso (lineMultigraph H) where
  vertexEquiv :=
    { toFun := fun e ↦ ⟨Hypergraph.mapSet φ.toEquiv e.1, by
        rw [lineMultigraph_vertexSet, ← φ.map_edgeSet]
        exact Set.mem_image_of_mem _ e.2⟩
      invFun := fun f ↦ ⟨Hypergraph.mapSet φ.symm.toEquiv f.1, by
        rw [lineMultigraph_vertexSet, ← φ.symm.map_edgeSet]
        exact Set.mem_image_of_mem _ f.2⟩
      left_inv := fun e ↦ Subtype.ext <|
        Hypergraph.mapSet_symm_mapSet φ.toEquiv (G.subset_vertexSet_of_mem_edgeSet e.2)
      right_inv := fun f ↦ Subtype.ext <|
        Hypergraph.mapSet_mapSet_symm φ.toEquiv (H.subset_vertexSet_of_mem_edgeSet f.2) }
  edgeEquiv :=
    { toFun := fun p ↦
        ⟨(p.1.1.map (Hypergraph.mapSet φ.toEquiv),
          (φ.toEquiv ⟨p.1.2, by
            obtain ⟨e₁, he₁, _, _, _, hv, _⟩ := (mem_lineMultigraph_edgeSet_iff G p.1).mp p.2
            exact G.mem_vertexSet_of_mem_edgeSet he₁ hv.1⟩).1), by
          obtain ⟨e₁, he₁, e₂, he₂, hne, hv, hp1⟩ :=
            (mem_lineMultigraph_edgeSet_iff G p.1).mp p.2
          refine (mem_lineMultigraph_edgeSet_iff H _).mpr
            ⟨Hypergraph.mapSet φ.toEquiv e₁, φ.map_edgeSet ▸ Set.mem_image_of_mem _ he₁,
             Hypergraph.mapSet φ.toEquiv e₂, φ.map_edgeSet ▸ Set.mem_image_of_mem _ he₂,
             fun heq ↦ hne ?_, ?_, by simp [hp1, Sym2.map_mk]⟩
          · rw [← Hypergraph.mapSet_symm_mapSet φ.toEquiv (G.subset_vertexSet_of_mem_edgeSet he₁),
              ← Hypergraph.mapSet_symm_mapSet φ.toEquiv (G.subset_vertexSet_of_mem_edgeSet he₂),
              heq]
          · exact ⟨(Hypergraph.val_mem_mapSet_iff φ.toEquiv _).mpr hv.1,
              (Hypergraph.val_mem_mapSet_iff φ.toEquiv _).mpr hv.2⟩⟩
      invFun := fun q ↦
        ⟨(q.1.1.map (Hypergraph.mapSet φ.symm.toEquiv),
          (φ.symm.toEquiv ⟨q.1.2, by
            obtain ⟨f₁, hf₁, _, _, _, hv, _⟩ := (mem_lineMultigraph_edgeSet_iff H q.1).mp q.2
            exact H.mem_vertexSet_of_mem_edgeSet hf₁ hv.1⟩).1), by
          obtain ⟨f₁, hf₁, f₂, hf₂, hne, hv, hq1⟩ :=
            (mem_lineMultigraph_edgeSet_iff H q.1).mp q.2
          refine (mem_lineMultigraph_edgeSet_iff G _).mpr
            ⟨Hypergraph.mapSet φ.symm.toEquiv f₁, φ.symm.map_edgeSet ▸ Set.mem_image_of_mem _ hf₁,
             Hypergraph.mapSet φ.symm.toEquiv f₂, φ.symm.map_edgeSet ▸ Set.mem_image_of_mem _ hf₂,
             fun heq ↦ hne ?_, ?_, by simp [hq1, Sym2.map_mk]⟩
          · rw [← Hypergraph.mapSet_mapSet_symm φ.toEquiv (H.subset_vertexSet_of_mem_edgeSet hf₁),
              ← Hypergraph.mapSet_mapSet_symm φ.toEquiv (H.subset_vertexSet_of_mem_edgeSet hf₂),
              ← φ.symm_toEquiv, heq]
          · exact ⟨(Hypergraph.val_mem_mapSet_iff φ.symm.toEquiv _).mpr hv.1,
              (Hypergraph.val_mem_mapSet_iff φ.symm.toEquiv _).mpr hv.2⟩⟩
      left_inv := fun p ↦ by
        obtain ⟨e₁, he₁, e₂, he₂, -, -, hp1⟩ := (mem_lineMultigraph_edgeSet_iff G p.1).mp p.2
        apply Subtype.ext
        apply Prod.ext
        · change (p.1.1.map (Hypergraph.mapSet φ.toEquiv)).map
              (Hypergraph.mapSet φ.symm.toEquiv) = p.1.1
          rw [hp1, Sym2.map_mk, Sym2.map_mk, φ.symm_toEquiv,
            Hypergraph.mapSet_symm_mapSet φ.toEquiv (G.subset_vertexSet_of_mem_edgeSet he₁),
            Hypergraph.mapSet_symm_mapSet φ.toEquiv (G.subset_vertexSet_of_mem_edgeSet he₂)]
        · exact congrArg Subtype.val (φ.toEquiv.symm_apply_apply _)
      right_inv := fun q ↦ by
        obtain ⟨f₁, hf₁, f₂, hf₂, -, -, hq1⟩ := (mem_lineMultigraph_edgeSet_iff H q.1).mp q.2
        apply Subtype.ext
        apply Prod.ext
        · change (q.1.1.map (Hypergraph.mapSet φ.symm.toEquiv)).map
              (Hypergraph.mapSet φ.toEquiv) = q.1.1
          rw [hq1, Sym2.map_mk, Sym2.map_mk, φ.symm_toEquiv,
            Hypergraph.mapSet_mapSet_symm φ.toEquiv (H.subset_vertexSet_of_mem_edgeSet hf₁),
            Hypergraph.mapSet_mapSet_symm φ.toEquiv (H.subset_vertexSet_of_mem_edgeSet hf₂)]
        · exact congrArg Subtype.val (φ.toEquiv.apply_symm_apply _) }
  map_isLink_iff p e₁ e₂ := by
    simp only [Equiv.coe_fn_mk, lineMultigraph_isLink_iff]
    constructor
    · rintro ⟨-, -, hne', hv', hp1'⟩
      refine ⟨e₁.2, e₂.2, fun heq ↦ hne' (congrArg (Hypergraph.mapSet φ.toEquiv) heq), ?_, ?_⟩
      · exact ⟨(Hypergraph.val_mem_mapSet_iff φ.toEquiv ⟨p.1.2, _⟩).mp hv'.1,
          (Hypergraph.val_mem_mapSet_iff φ.toEquiv ⟨p.1.2, _⟩).mp hv'.2⟩
      · obtain ⟨f₁, hf₁, f₂, hf₂, -, -, hp1⟩ := (mem_lineMultigraph_edgeSet_iff G p.1).mp p.2
        have hp_map : (p.1.1.map (Hypergraph.mapSet φ.toEquiv)).map
              (Hypergraph.mapSet φ.toEquiv.symm) =
            s(Hypergraph.mapSet φ.toEquiv e₁.1, Hypergraph.mapSet φ.toEquiv e₂.1).map
              (Hypergraph.mapSet φ.toEquiv.symm) :=
          congrArg (Sym2.map (Hypergraph.mapSet φ.toEquiv.symm)) hp1'
        rw [hp1, Sym2.map_mk, Sym2.map_mk, Sym2.map_mk,
          Hypergraph.mapSet_symm_mapSet φ.toEquiv (G.subset_vertexSet_of_mem_edgeSet hf₁),
          Hypergraph.mapSet_symm_mapSet φ.toEquiv (G.subset_vertexSet_of_mem_edgeSet hf₂),
          Hypergraph.mapSet_symm_mapSet φ.toEquiv (G.subset_vertexSet_of_mem_edgeSet e₁.2),
          Hypergraph.mapSet_symm_mapSet φ.toEquiv (G.subset_vertexSet_of_mem_edgeSet e₂.2)]
          at hp_map
        exact hp1.trans hp_map
    · rintro ⟨he₁, he₂, hne, hv, hp1⟩
      refine ⟨φ.map_edgeSet ▸ Set.mem_image_of_mem _ he₁,
        φ.map_edgeSet ▸ Set.mem_image_of_mem _ he₂, fun heq ↦ hne ?_, ?_, ?_⟩
      · rw [← Hypergraph.mapSet_symm_mapSet φ.toEquiv (G.subset_vertexSet_of_mem_edgeSet he₁),
          ← Hypergraph.mapSet_symm_mapSet φ.toEquiv (G.subset_vertexSet_of_mem_edgeSet he₂), heq]
      · exact ⟨(Hypergraph.val_mem_mapSet_iff φ.toEquiv ⟨p.1.2, _⟩).mpr hv.1,
          (Hypergraph.val_mem_mapSet_iff φ.toEquiv ⟨p.1.2, _⟩).mpr hv.2⟩
      · rw [hp1, Sym2.map_mk]

/-- The vertex equivalence of `isoLineMultigraphIso φ` sends each hyperedge to its `mapSet` image.
-/
@[simp]
theorem isoLineMultigraphIso_vertexEquiv_apply {G : Hypergraph α} {H : Hypergraph β}
    (φ : G.Iso H) (e : E(G)) :
    ((isoLineMultigraphIso φ).vertexEquiv e : Set β) = Hypergraph.mapSet φ.toEquiv e.1 := (rfl)

/-- The first coordinate of `(isoLineMultigraphIso φ).edgeEquiv p` is
`p.1.1.map (Hypergraph.mapSet φ.toEquiv)`. -/
@[simp]
theorem isoLineMultigraphIso_edgeEquiv_fst {G : Hypergraph α} {H : Hypergraph β}
    (φ : G.Iso H) (p : Graph.edgeSet (lineMultigraph G)) :
    (((isoLineMultigraphIso φ).edgeEquiv p : Sym2 (Set β) × β)).1 =
      p.1.1.map (Hypergraph.mapSet φ.toEquiv) := (rfl)

end LineMultigraph

/-! ### Five-Vertex Running Example -/

section ExampleFigureOne

/-- The `3`-uniform hypergraph on `Fin 5` with hyperedges `{0, 1, 2}`, `{0, 3, 4}`, and
`{2, 3, 4}`, whose line multigraph has edge multiplicities `2`, `1`, and `1`. -/
def exampleFigureOne : Hypergraph (Fin 5) where
  vertexSet := Set.univ
  edgeSet := {{0, 1, 2}, {0, 3, 4}, {2, 3, 4}}
  subset_vertexSet_of_mem_edgeSet' := fun _ _ ↦ Set.subset_univ _

/-- Definitional unfolding of `exampleFigureOne`. -/
lemma exampleFigureOne_def :
    exampleFigureOne =
      { vertexSet := Set.univ
        edgeSet := {{0, 1, 2}, {0, 3, 4}, {2, 3, 4}}
        subset_vertexSet_of_mem_edgeSet' := fun _ _ ↦ Set.subset_univ _ } := (rfl)

/-- The vertex set of `exampleFigureOne` is `Set.univ`. -/
@[simp]
theorem exampleFigureOne_vertexSet : V(exampleFigureOne) = Set.univ := (rfl)

/-- The hyperedge set of `exampleFigureOne` is `{{0, 1, 2}, {0, 3, 4}, {2, 3, 4}}`. -/
theorem exampleFigureOne_edgeSet :
    E(exampleFigureOne) = {{0, 1, 2}, {0, 3, 4}, {2, 3, 4}} := (rfl)

private lemma ncard_triple {γ : Type*} {a b c : γ} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ({a, b, c} : Set γ).ncard = 3 := by
  rw [Set.ncard_insert_of_notMem (by simp [hab, hac]), Set.ncard_pair hbc]

private lemma isUniform_exampleFigureOne : exampleFigureOne.IsUniform 3 := by
  rw [Hypergraph.isUniform_def, exampleFigureOne_def]
  rintro e (rfl | rfl | rfl)
  · exact ⟨Set.toFinite _, ncard_triple (by decide) (by decide) (by decide)⟩
  · exact ⟨Set.toFinite _, ncard_triple (by decide) (by decide) (by decide)⟩
  · exact ⟨Set.toFinite _, ncard_triple (by decide) (by decide) (by decide)⟩

/-- Verification that `exampleFigureOne` is a simple, connected, `3`-uniform hypergraph of order
`5` and size `3` whose line multigraph has multiplicities `2`, `1`, and `1`. -/
theorem exampleFigureOne_spec :
    IsSimpleHypergraph exampleFigureOne ∧
      exampleFigureOne.IsConnected ∧
      exampleFigureOne.order = 5 ∧
      exampleFigureOne.size = 3 ∧
      exampleFigureOne.maxRank = 3 ∧
      coRank exampleFigureOne = 3 ∧
      graphEdgeMultiplicity (lineMultigraph exampleFigureOne) {0, 3, 4} {2, 3, 4} = 2 ∧
      graphEdgeMultiplicity (lineMultigraph exampleFigureOne) {0, 1, 2} {0, 3, 4} = 1 ∧
      graphEdgeMultiplicity (lineMultigraph exampleFigureOne) {0, 1, 2} {2, 3, 4} = 1 := by
  have he₁ : ({0, 1, 2} : Set (Fin 5)) ∈ E(exampleFigureOne) := by
    rw [exampleFigureOne_edgeSet]; exact Or.inl rfl
  have he₂ : ({0, 3, 4} : Set (Fin 5)) ∈ E(exampleFigureOne) := by
    rw [exampleFigureOne_edgeSet]; exact Or.inr (Or.inl rfl)
  have he₃ : ({2, 3, 4} : Set (Fin 5)) ∈ E(exampleFigureOne) := by
    rw [exampleFigureOne_edgeSet]; exact Or.inr (Or.inr rfl)
  have hu : exampleFigureOne.IsUniform 3 := isUniform_exampleFigureOne
  have hne : E(exampleFigureOne).Nonempty := ⟨{0, 1, 2}, he₁⟩
  have h12 : ({0, 1, 2} : Set (Fin 5)) ≠ {0, 3, 4} := fun h ↦ by
    have hmem := Set.ext_iff.mp h 1
    simp at hmem
  have h13 : ({0, 1, 2} : Set (Fin 5)) ≠ {2, 3, 4} := fun h ↦ by
    have hmem := Set.ext_iff.mp h 0
    simp at hmem
  have h23 : ({0, 3, 4} : Set (Fin 5)) ≠ {2, 3, 4} := fun h ↦ by
    have hmem := Set.ext_iff.mp h 0
    simp at hmem
  refine ⟨?_, ?_, ?_, ?_, hu.maxRank_eq hne, coRank_eq_of_isUniform hu hne, ?_, ?_, ?_⟩
  · rw [isSimpleHypergraph_def]
    refine ⟨hu.hasNonemptyEdges (by omega),
      fun e he ↦ ⟨hu.finite_of_mem he, by rw [hu.ncard_eq he]; omega⟩,
      fun f₁ hf₁ f₂ hf₂ hsub ↦ Set.eq_of_subset_of_ncard_le hsub ?_ (hu.finite_of_mem hf₂)⟩
    rw [hu.ncard_eq hf₁, hu.ncard_eq hf₂]
  · rw [Hypergraph.isConnected_def]
    refine ⟨⟨0, by simp⟩, fun u _ v _ ↦ ?_⟩
    have h0 : ∀ x : Fin 5, Hypergraph.VertReachable exampleFigureOne 0 x := fun x ↦ by
      fin_cases x
      · exact Hypergraph.VertReachable.refl (by simp)
      · exact Hypergraph.VertReachable.of_mem_edgeSet he₁ (by simp) (by simp)
      · exact Hypergraph.VertReachable.of_mem_edgeSet he₁ (by simp) (by simp)
      · exact Hypergraph.VertReachable.of_mem_edgeSet he₂ (by simp) (by simp)
      · exact Hypergraph.VertReachable.of_mem_edgeSet he₂ (by simp) (by simp)
    exact (h0 u).symm.trans (h0 v)
  · rw [Hypergraph.order_def, exampleFigureOne_def]
    simp
  · rw [Hypergraph.size_def, exampleFigureOne_def]
    exact ncard_triple h12 h13 h23
  · rw [lineMultigraph_edgeMultiplicity_eq _ he₂ he₃ h23]
    have hinter : ({0, 3, 4} : Set (Fin 5)) ∩ {2, 3, 4} = {3, 4} := by
      ext x; fin_cases x <;> simp
    rw [hinter, Set.ncard_pair (by decide)]
  · rw [lineMultigraph_edgeMultiplicity_eq _ he₁ he₂ h12]
    have hinter : ({0, 1, 2} : Set (Fin 5)) ∩ {0, 3, 4} = {0} := by
      ext x; fin_cases x <;> simp
    rw [hinter, Set.ncard_singleton]
  · rw [lineMultigraph_edgeMultiplicity_eq _ he₁ he₃ h13]
    have hinter : ({0, 1, 2} : Set (Fin 5)) ∩ {2, 3, 4} = {2} := by
      ext x; fin_cases x <;> simp
    rw [hinter, Set.ncard_singleton]

end ExampleFigureOne

/-! ### Average Degree and Isolated Vertices -/

section AverageDegreeAndIsolated

variable {V : Type*}

/-- The *average degree* of a hypergraph `H`: `(∑ᶠ v ∈ V(H), (H.degree v : ℝ)) / (H.order : ℝ)`
(`0` when `V(H)` is empty or infinite). -/
noncomputable def hypergraphAvgDegree (H : Hypergraph V) : ℝ :=
  (∑ᶠ v ∈ V(H), (H.degree v : ℝ)) / (H.order : ℝ)

/-- Definitional unfolding of `hypergraphAvgDegree`. -/
lemma hypergraphAvgDegree_def (H : Hypergraph V) :
    hypergraphAvgDegree H = (∑ᶠ v ∈ V(H), (H.degree v : ℝ)) / (H.order : ℝ) := (rfl)

/-- When `V(H)` is finite, `hypergraphAvgDegree H` equals
`(∑ v ∈ hV.toFinset, (H.degree v : ℝ)) / H.order`. -/
theorem hypergraphAvgDegree_eq_sum_div {H : Hypergraph V} (hV : V(H).Finite) :
    hypergraphAvgDegree H = (∑ v ∈ hV.toFinset, (H.degree v : ℝ)) / (H.order : ℝ) := by
  rw [hypergraphAvgDegree_def, finsum_mem_eq_finite_toFinset_sum _ hV]

/-- When `V(H)` is finite, `H.order * hypergraphAvgDegree H = ∑ v ∈ hV.toFinset, (H.degree v : ℝ)`.
-/
theorem order_mul_hypergraphAvgDegree_eq_sum {H : Hypergraph V} (hV : V(H).Finite) :
    (H.order : ℝ) * hypergraphAvgDegree H = ∑ v ∈ hV.toFinset, (H.degree v : ℝ) := by
  rw [hypergraphAvgDegree_eq_sum_div hV]
  rcases V(H).eq_empty_or_nonempty with hemp | hne
  · simp [Hypergraph.order_def, hemp]
  · have hne0 : (H.order : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr ((Set.ncard_pos hV).mpr hne).ne'
    exact mul_div_cancel₀ _ hne0

/-- The average degree of any hypergraph is nonnegative. -/
theorem hypergraphAvgDegree_nonneg (H : Hypergraph V) : 0 ≤ hypergraphAvgDegree H := by
  rw [hypergraphAvgDegree_def]
  exact div_nonneg (finsum_nonneg fun _ ↦ finsum_nonneg fun _ ↦ Nat.cast_nonneg _)
    (Nat.cast_nonneg _)

/-- Every connected hypergraph with nonempty hyperedge set and nonempty hyperedges has no
isolated vertices. -/
theorem not_isIsolated_of_isConnected_nonempty {H : Hypergraph V} (hconn : H.IsConnected)
    (heE : E(H).Nonempty) (hne : H.HasNonemptyEdges) : ∀ v ∈ V(H), ¬ H.IsIsolated v := by
  intro v hv hiso
  obtain ⟨e, he⟩ := heE
  obtain ⟨u, hu⟩ := hne e he
  have hreach : H.VertReachable v u :=
    ((Hypergraph.isConnected_def H).mp hconn).2 hv (H.mem_vertexSet_of_mem_edgeSet he hu)
  rcases Relation.ReflTransGen.cases_head hreach.2.2 with rfl | ⟨w, ⟨f, hf, hvf, -⟩, -⟩
  · exact hiso e he hu
  · exact hiso f hf hvf

end AverageDegreeAndIsolated

/-! ### Connectivity and Linearity of Line Multigraphs -/

section ConnectivityAndLinearity

variable {V α β : Type*}

/-- A multigraph `G` is connected if and only if `Graph.vertexSet G` is nonempty and every pair of
actual vertices is joined by a path. -/
theorem graph_connected_iff_forall_isPath (G : Graph α β) :
    G.Connected ↔
      (Graph.vertexSet G).Nonempty ∧
        ∀ x ∈ Graph.vertexSet G, ∀ y ∈ Graph.vertexSet G, ∃ w : G.Walk x y, w.IsPath := by
  rw [Graph.connected_iff_forall_reachable]
  refine and_congr_right fun _ ↦ ?_
  constructor
  · intro h x hx y hy
    exact (h hx hy).exists_isPath
  · intro h x y hx hy
    obtain ⟨w, _⟩ := h x hx y hy
    exact w.reachable hx

private lemma lineMultigraph_reachable_of_mem_inter {H : Hypergraph V} {e₁ e₂ : Set V}
    (he₁ : e₁ ∈ E(H)) (he₂ : e₂ ∈ E(H)) {v : V} (hv₁ : v ∈ e₁) (hv₂ : v ∈ e₂) :
    (lineMultigraph H).Reachable e₁ e₂ := by
  by_cases heq : e₁ = e₂
  · subst heq
    exact Graph.Reachable.refl he₁
  · exact ((lineMultigraph_isLink_iff H (s(e₁, e₂), v) e₁ e₂).mpr
      ⟨he₁, he₂, heq, ⟨hv₁, hv₂⟩, rfl⟩).reachable

private lemma lineMultigraph_reachable_of_walk {H : Hypergraph V} {u v : V} (w : H.Walk u v)
    {e₁ e₂ : Set V} (he₁ : e₁ ∈ E(H)) (he₂ : e₂ ∈ E(H)) (hu : u ∈ e₁) (hv : v ∈ e₂) :
    (lineMultigraph H).Reachable e₁ e₂ := by
  induction w generalizing e₁ with
  | nil _ => exact lineMultigraph_reachable_of_mem_inter he₁ he₂ hu hv
  | cons f hf hu_f hw_f _ p ih =>
    exact (lineMultigraph_reachable_of_mem_inter he₁ hf hu hu_f).trans
      (ih hf hw_f hv)

private lemma vertReachable_of_lineMultigraph_walk {H : Hypergraph V} {e₁ e₂ : Set V}
    (w : (lineMultigraph H).Walk e₁ e₂) (he₁ : e₁ ∈ E(H)) {u v : V} (hu : u ∈ e₁) (hv : v ∈ e₂) :
    H.VertReachable u v := by
  induction w generalizing u with
  | nil => exact Hypergraph.VertReachable.of_mem_edgeSet he₁ hu hv
  | @cons e e' _ p hlink q ih =>
    rw [lineMultigraph_isLink_iff] at hlink
    exact (Hypergraph.VertReachable.of_mem_edgeSet hlink.1 hu hlink.2.2.2.1.1).trans
      (ih hlink.2.1 hlink.2.2.2.1.2 hv)

/-- For a hypergraph `H` with nonempty hyperedges and no isolated vertices, `lineMultigraph H` is
connected if and only if `H` is connected. -/
theorem isConnected_lineMultigraph_iff (H : Hypergraph V) (hne : H.HasNonemptyEdges)
    (hiso : ∀ v ∈ V(H), ¬ H.IsIsolated v) : (lineMultigraph H).Connected ↔ H.IsConnected := by
  rw [Graph.connected_iff_forall_reachable, Hypergraph.isConnected_def]
  constructor
  · rintro ⟨⟨e₀, he₀⟩, hreach⟩
    obtain ⟨v₀, hv₀⟩ := hne e₀ he₀
    refine ⟨⟨v₀, H.mem_vertexSet_of_mem_edgeSet he₀ hv₀⟩, fun u hu v hv ↦ ?_⟩
    have hu' : ∃ e ∈ E(H), u ∈ e := by
      by_contra hnot
      push Not at hnot
      exact hiso u hu hnot
    have hv' : ∃ f ∈ E(H), v ∈ f := by
      by_contra hnot
      push Not at hnot
      exact hiso v hv hnot
    obtain ⟨e, he, hue⟩ := hu'
    obtain ⟨f, hf, hvf⟩ := hv'
    obtain ⟨-, ⟨w⟩⟩ := Graph.reachable_def.mp (hreach he hf)
    exact vertReachable_of_lineMultigraph_walk w he hue hvf
  · rintro ⟨⟨v₀, hv₀⟩, hreach⟩
    have hv₀' : ∃ e₀ ∈ E(H), v₀ ∈ e₀ := by
      by_contra hnot
      push Not at hnot
      exact hiso v₀ hv₀ hnot
    obtain ⟨e₀, he₀, -⟩ := hv₀'
    refine ⟨⟨e₀, he₀⟩, fun e₁ e₂ he₁ he₂ ↦ ?_⟩
    obtain ⟨u, hu⟩ := hne e₁ he₁
    obtain ⟨v, hv⟩ := hne e₂ he₂
    obtain ⟨w⟩ := Hypergraph.vertReachable_iff_exists_walk.mp
      (hreach (H.mem_vertexSet_of_mem_edgeSet he₁ hu) (H.mem_vertexSet_of_mem_edgeSet he₂ hv))
    exact lineMultigraph_reachable_of_walk w he₁ he₂ hu hv

/-- If `H` is connected with nonempty hyperedge set and nonempty hyperedges, then
`lineMultigraph H` is connected. -/
theorem isConnected_lineMultigraph_of_isConnected {H : Hypergraph V} (hconn : H.IsConnected)
    (heE : E(H).Nonempty) (hne : H.HasNonemptyEdges) : (lineMultigraph H).Connected :=
  (isConnected_lineMultigraph_iff H hne
    (not_isIsolated_of_isConnected_nonempty hconn heE hne)).mpr hconn

/-- The line multigraph `lineMultigraph H` is a simple graph if and only if `H` is linear. -/
theorem simple_lineMultigraph_iff_isLinear (H : Hypergraph V) :
    (lineMultigraph H).Simple ↔ H.IsLinear := by
  rw [Graph.simple_iff]
  constructor
  · rw [Hypergraph.isLinear_def]
    rintro ⟨-, heq⟩ e₁ he₁ e₂ he₂ hne u hu v hv
    have hp := (lineMultigraph_isLink_iff H (s(e₁, e₂), u) e₁ e₂).mpr ⟨he₁, he₂, hne, hu, rfl⟩
    have hq := (lineMultigraph_isLink_iff H (s(e₁, e₂), v) e₁ e₂).mpr ⟨he₁, he₂, hne, hv, rfl⟩
    exact congrArg Prod.snd (heq hp hq)
  · intro hlin
    refine ⟨instLooplessLineMultigraph H, fun p q e₁ e₂ hp hq ↦ ?_⟩
    rw [lineMultigraph_isLink_iff] at hp hq
    exact Prod.ext (hp.2.2.2.2.trans hq.2.2.2.2.symm)
      (hlin.inter_subsingleton hp.1 hp.2.1 hp.2.2.1 hp.2.2.2.1 hq.2.2.2.1)

end ConnectivityAndLinearity

end Papers.arxiv_2601_09174
