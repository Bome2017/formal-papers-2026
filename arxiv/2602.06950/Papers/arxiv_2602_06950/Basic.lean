module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sam Spiro, "Metric Dimensions of March
   Madness Brackets", arXiv:2602.06950, https://arxiv.org/abs/2602.06950. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Digraph.RootedForest

/-!
# Single-Elimination Tournaments, Directed Walks, and Player Sets

Formalization of Definition 1, Definition 2 (players and matches), Definition 5 (`P(u)`), the
anti-arborescence characterization, Lemma 3.1, Lemma 3.2, and Proposition 3.3 from Sam Spiro,
*Metric Dimensions of March Madness Brackets* (`arXiv:2602.06950`).

## Main declarations

- **Finite neighborhoods, players, and matches**: `inNeighbors`, `outNeighbors`, `players`,
  `matchVertices`
- **Directed walks and acyclicity (Lemma 3.1)**: `IsDirectedWalk`, `IsDirectedWalkFromTo`,
  `not_exists_closed_directedWalk`, `exists_directedWalk_to_sink`,
  `exists_directedWalk_from_source`
- **Single-elimination tournaments (Definition 1, Anti-Arborescence Remark, Lemma 3.2)**:
  `IsSingleEliminationTournament`, `IsSingleEliminationTournament.sink`,
  `IsSingleEliminationTournament.outNeighbor`, `isSingleEliminationTournament_antiArborescence_iff`,
  `IsSingleEliminationTournament.isDirectedWalk_prefix_or_prefix`
- **Player sets `P(u)` (Definition 5 & Proposition 3.3)**: `reachingPlayers`,
  `IsSingleEliminationTournament.reachingPlayers_nonempty`,
  `IsSingleEliminationTournament.reachingPlayers_eq_iff`,
  `IsSingleEliminationTournament.reachingPlayers_subset_iff`,
  `IsSingleEliminationTournament.disjoint_or_ssubset_or_ssubset_of_ne`,
  `IsSingleEliminationTournament.sum_card_reachingPlayers_inNeighbors`

## Source correspondence

- `Brackets.tex` (`arXiv:2602.06950`): Def. 1 & Anti-arborescence remark (`lines 151–201`),
  Def. 2 (`lines 205–212`), Def. 5,
  Lemma 3.1, Lemma 3.2,
  Prop. 3.3.

## Formalization Notes

None.
-/

@[expose] public section

open Digraph Finset Function Relation

namespace Papers.arxiv_2602_06950

/-! ## Section 1: Finite Neighborhoods, Players, and Match Vertices -/

section NeighborhoodsPlayersMatches
variable {V : Type*} [Fintype V]

/-- The finite set `N⁻(v) = {u | D.Adj u v}` of in-neighbors of a vertex `v` in `D`. -/
noncomputable def inNeighbors (D : Digraph V) (v : V) : Finset V :=
  @Finset.filter V (fun u ↦ D.Adj u v) (Classical.decPred _) Finset.univ

lemma inNeighbors_def (D : Digraph V) (v : V) :
    inNeighbors D v = @Finset.filter V (fun u ↦ D.Adj u v) (Classical.decPred _) Finset.univ :=
  rfl

@[simp, grind =] theorem mem_inNeighbors_iff {D : Digraph V} {u v : V} :
    u ∈ inNeighbors D v ↔ D.Adj u v := by simp [inNeighbors_def]

@[simp] theorem coe_inNeighbors (D : Digraph V) (v : V) :
    (inNeighbors D v : Set V) = D.inNeighborSet v := by ext u; simp

@[simp] theorem card_inNeighbors (D : Digraph V) (v : V) :
    (inNeighbors D v).card = D.inDegree v := by
  classical
  rw [inNeighbors_def, inDegree_eq_card_filter]

/-- The finite set `N⁺(v) = {w | D.Adj v w}` of out-neighbors of a vertex `v` in `D`. -/
noncomputable def outNeighbors (D : Digraph V) (v : V) : Finset V :=
  @Finset.filter V (fun w ↦ D.Adj v w) (Classical.decPred _) Finset.univ

lemma outNeighbors_def (D : Digraph V) (v : V) :
    outNeighbors D v = @Finset.filter V (fun w ↦ D.Adj v w) (Classical.decPred _) Finset.univ :=
  rfl

@[simp, grind =] theorem mem_outNeighbors_iff {D : Digraph V} {v w : V} :
    w ∈ outNeighbors D v ↔ D.Adj v w := by simp [outNeighbors_def]

@[simp] theorem coe_outNeighbors (D : Digraph V) (v : V) :
    (outNeighbors D v : Set V) = D.outNeighborSet v := by ext w; simp

@[simp] theorem card_outNeighbors (D : Digraph V) (v : V) :
    (outNeighbors D v).card = D.outDegree v := by
  classical
  rw [outNeighbors_def, outDegree_eq_card_filter]

/-- **Definition 2**: The finite set `P(D)` of players (source vertices) of a digraph `D`. -/
noncomputable def players (D : Digraph V) : Finset V :=
  @Finset.filter V (fun v ↦ D.IsSource v) (Classical.decPred _) Finset.univ

lemma players_def (D : Digraph V) :
    players D = @Finset.filter V (fun v ↦ D.IsSource v) (Classical.decPred _) Finset.univ := rfl

@[simp, grind =] theorem mem_players_iff {D : Digraph V} {v : V} :
    v ∈ players D ↔ D.IsSource v := by simp [players_def]

/-- **Definition 2**: The finite set `M(D)` of match vertices (non-source vertices) of `D`. -/
noncomputable def matchVertices (D : Digraph V) : Finset V :=
  @Finset.filter V (fun v ↦ ¬ D.IsSource v) (Classical.decPred _) Finset.univ

lemma matchVertices_def (D : Digraph V) :
    matchVertices D =
      @Finset.filter V (fun v ↦ ¬ D.IsSource v) (Classical.decPred _) Finset.univ := rfl

@[simp, grind =] theorem mem_matchVertices_iff {D : Digraph V} {v : V} :
    v ∈ matchVertices D ↔ ¬ D.IsSource v := by simp [matchVertices_def]

theorem not_mem_players_iff_mem_matchVertices {D : Digraph V} {v : V} :
    v ∉ players D ↔ v ∈ matchVertices D := by simp

theorem not_mem_matchVertices_iff_mem_players {D : Digraph V} {v : V} :
    v ∉ matchVertices D ↔ v ∈ players D := by simp

theorem disjoint_players_matchVertices (D : Digraph V) :
    Disjoint (players D) (matchVertices D) := by
  rw [Finset.disjoint_left]; intro v hv
  simp only [mem_players_iff, mem_matchVertices_iff, not_not] at hv ⊢; exact hv

theorem players_union_matchVertices [DecidableEq V] (D : Digraph V) :
    players D ∪ matchVertices D = Finset.univ := by ext v; simp [em (D.IsSource v)]

theorem matchVertices_eq_univ_sdiff_players [DecidableEq V] (D : Digraph V) :
    matchVertices D = Finset.univ \ players D := by ext v; simp

theorem card_players_add_card_matchVertices (D : Digraph V) :
    (players D).card + (matchVertices D).card = Fintype.card V := by
  classical
  rw [← Finset.card_union_of_disjoint (disjoint_players_matchVertices D),
    players_union_matchVertices, Finset.card_univ]

theorem mem_matchVertices_iff_inNeighbors_nonempty {D : Digraph V} {v : V} :
    v ∈ matchVertices D ↔ (inNeighbors D v).Nonempty := by
  rw [mem_matchVertices_iff, isSource_iff]; push Not; simp [Finset.Nonempty]

theorem mem_matchVertices_iff_inDegree_pos {D : Digraph V} {v : V} :
    v ∈ matchVertices D ↔ 0 < D.inDegree v := by
  rw [← card_inNeighbors, Finset.card_pos, mem_matchVertices_iff_inNeighbors_nonempty]

section IsoTransport
variable {W : Type*} [Fintype W] {D : Digraph V} {E : Digraph W}

omit [Fintype V] [Fintype W] in
private lemma map_finset_of_iso (φ : D.Iso E) {s : Finset V} {t : Finset W}
    (h : ∀ v : V, φ v ∈ t ↔ v ∈ s) : s.map φ.toEquiv.toEmbedding = t := by
  ext w; simp only [Finset.mem_map, Equiv.toEmbedding_apply]
  refine ⟨fun ⟨u, hu, he⟩ ↦ he ▸ (h u).mpr hu, fun hw ↦ ?_⟩
  obtain ⟨u, hu⟩ := φ.surjective w; exact ⟨u, (h u).mp (hu ▸ hw), hu⟩

theorem iso_mem_inNeighbors_iff (φ : D.Iso E) {u v : V} :
    φ u ∈ inNeighbors E (φ v) ↔ u ∈ inNeighbors D v := by simp [φ.map_rel_iff]

theorem iso_mem_outNeighbors_iff (φ : D.Iso E) {v w : V} :
    φ w ∈ outNeighbors E (φ v) ↔ w ∈ outNeighbors D v := by simp [φ.map_rel_iff]

theorem iso_mem_players_iff (φ : D.Iso E) {v : V} :
    φ v ∈ players E ↔ v ∈ players D := by simp [Digraph.Iso.isSource_iff φ]

theorem iso_mem_matchVertices_iff (φ : D.Iso E) {v : V} :
    φ v ∈ matchVertices E ↔ v ∈ matchVertices D := by simp [Digraph.Iso.isSource_iff φ]

theorem iso_map_inNeighbors (φ : D.Iso E) (v : V) :
    (inNeighbors D v).map φ.toEquiv.toEmbedding = inNeighbors E (φ v) :=
  map_finset_of_iso φ fun _ ↦ iso_mem_inNeighbors_iff φ

theorem iso_map_outNeighbors (φ : D.Iso E) (v : V) :
    (outNeighbors D v).map φ.toEquiv.toEmbedding = outNeighbors E (φ v) :=
  map_finset_of_iso φ fun _ ↦ iso_mem_outNeighbors_iff φ

theorem iso_map_players (φ : D.Iso E) :
    (players D).map φ.toEquiv.toEmbedding = players E :=
  map_finset_of_iso φ fun _ ↦ iso_mem_players_iff φ

theorem iso_map_matchVertices (φ : D.Iso E) :
    (matchVertices D).map φ.toEquiv.toEmbedding = matchVertices E :=
  map_finset_of_iso φ fun _ ↦ iso_mem_matchVertices_iff φ

theorem iso_card_players_eq (φ : D.Iso E) : (players E).card = (players D).card := by
  rw [← iso_map_players φ, Finset.card_map]

theorem iso_card_matchVertices_eq (φ : D.Iso E) :
    (matchVertices E).card = (matchVertices D).card := by
  rw [← iso_map_matchVertices φ, Finset.card_map]

end IsoTransport
end NeighborhoodsPlayersMatches

/-! ## Section 2: Directed Walks and Lemma 3.1 -/

section DirectedWalks
variable {V : Type*}

/-- **Definition 5 (Directed walk)**: A list `W : List V` is a directed walk in `D` if it is
nonempty and consecutive vertices are adjacent in `D`. -/
def IsDirectedWalk (D : Digraph V) (W : List V) : Prop := W ≠ [] ∧ W.IsChain D.Adj

lemma isDirectedWalk_def (D : Digraph V) (W : List V) :
    IsDirectedWalk D W = (W ≠ [] ∧ W.IsChain D.Adj) := rfl

@[simp, grind =] theorem isDirectedWalk_iff {D : Digraph V} {W : List V} :
    IsDirectedWalk D W ↔ W ≠ [] ∧ W.IsChain D.Adj := .rfl

theorem IsDirectedWalk.ne_nil {D : Digraph V} {W : List V} (hW : IsDirectedWalk D W) :
    W ≠ [] := hW.1

theorem IsDirectedWalk.isChain {D : Digraph V} {W : List V} (hW : IsDirectedWalk D W) :
    W.IsChain D.Adj := hW.2

theorem IsDirectedWalk.length_pos {D : Digraph V} {W : List V} (hW : IsDirectedWalk D W) :
    0 < W.length := List.length_pos_iff.mpr hW.1

theorem IsDirectedWalk.drop {D : Digraph V} {W : List V} (hW : IsDirectedWalk D W) {k : ℕ}
    (hk : k < W.length) : IsDirectedWalk D (W.drop k) :=
  ⟨fun hnil ↦ by
    have hlen := congrArg List.length hnil
    rw [List.length_drop, List.length_nil] at hlen; omega, hW.isChain.drop k⟩

theorem IsDirectedWalk.dropLast {D : Digraph V} {W : List V} (hW : IsDirectedWalk D W)
    (hlen : 2 ≤ W.length) : IsDirectedWalk D W.dropLast :=
  ⟨fun hnil ↦ by
    have h := congrArg List.length hnil
    rw [List.length_dropLast, List.length_nil] at h; omega, hW.isChain.dropLast⟩

/-- A list `W : List V` is a directed walk from `u` to `v` in `D` if it is a directed walk whose
head is `u` and whose last element is `v`. -/
def IsDirectedWalkFromTo (D : Digraph V) (W : List V) (u v : V) : Prop :=
  IsDirectedWalk D W ∧ W.head? = some u ∧ W.getLast? = some v

lemma isDirectedWalkFromTo_def (D : Digraph V) (W : List V) (u v : V) :
    IsDirectedWalkFromTo D W u v =
      (IsDirectedWalk D W ∧ W.head? = some u ∧ W.getLast? = some v) := rfl

@[simp, grind =] theorem isDirectedWalkFromTo_iff {D : Digraph V} {W : List V} {u v : V} :
    IsDirectedWalkFromTo D W u v ↔
      IsDirectedWalk D W ∧ W.head? = some u ∧ W.getLast? = some v := .rfl

theorem isDirectedWalkFromTo_singleton (D : Digraph V) (u : V) :
    IsDirectedWalkFromTo D [u] u u := ⟨⟨List.cons_ne_nil _ _, List.isChain_singleton u⟩, rfl, rfl⟩

theorem IsDirectedWalkFromTo.cons {D : Digraph V} {W : List V} {u v w : V}
    (huv : D.Adj u v) (hW : IsDirectedWalkFromTo D W v w) : IsDirectedWalkFromTo D (u :: W) u w :=
  ⟨⟨List.cons_ne_nil _ _, hW.1.isChain.cons fun _ hy ↦
    (Option.some.inj (hy.symm.trans hW.2.1)) ▸ huv⟩, rfl,
    by rw [List.getLast?_cons_of_ne_nil hW.1.ne_nil, hW.2.2]⟩

theorem IsDirectedWalkFromTo.concat {D : Digraph V} {W : List V} {u v w : V}
    (hW : IsDirectedWalkFromTo D W u v) (hvw : D.Adj v w) :
    IsDirectedWalkFromTo D (W ++ [w]) u w :=
  ⟨⟨by simp, hW.1.isChain.append (List.isChain_singleton w) fun _ hx _ hy ↦
    (Option.some.inj (hx.symm.trans hW.2.2)) ▸ (Option.some.inj (hy.symm.trans rfl)) ▸ hvw⟩,
    by rw [List.head?_append_of_ne_nil _ hW.1.ne_nil, hW.2.1], by simp⟩

theorem IsDirectedWalkFromTo.map {V' : Type*} {D : Digraph V} {E : Digraph V'}
    (φ : D.Hom E) {W : List V} {u v : V} (hW : IsDirectedWalkFromTo D W u v) :
    IsDirectedWalkFromTo E (W.map φ) (φ u) (φ v) := by
  refine ⟨⟨fun h ↦ hW.1.ne_nil (List.map_eq_nil_iff.mp h), ?_⟩,
    by rw [List.head?_map, hW.2.1]; rfl, by rw [List.getLast?_map, hW.2.2]; rfl⟩
  rw [List.isChain_map]; exact hW.1.isChain.imp fun _ _ h ↦ φ.map_rel h

theorem IsDirectedWalkFromTo.exists_dropLast_adj {D : Digraph V} {W : List V} {u v : V}
    (hW : IsDirectedWalkFromTo D W u v) (hlen : 2 ≤ W.length) :
    ∃ x : V, D.Adj x v ∧ IsDirectedWalkFromTo D W.dropLast u x := by
  have hdl_ne : W.dropLast ≠ [] := fun h ↦ by
    have h0 := congrArg List.length h; rw [List.length_dropLast, List.length_nil] at h0; omega
  let x := W.dropLast.getLast hdl_ne
  have hlast : W.getLast hW.1.ne_nil = v := by
    simpa [List.getLast?_eq_some_getLast hW.1.ne_nil] using hW.2.2
  refine ⟨x, by simpa [x, hlast] using hW.1.isChain.rel_getLast_dropLast hdl_ne,
    hW.1.dropLast hlen, ?_, List.getLast?_eq_some_getLast hdl_ne⟩
  have hh := congrArg List.head? (List.dropLast_append_getLast hW.1.ne_nil)
  rw [List.head?_append_of_ne_nil _ hdl_ne] at hh; exact hh.trans hW.2.1

theorem IsDirectedWalk.drop_fromTo {D : Digraph V} {W : List V} (hW : IsDirectedWalk D W)
    {k : ℕ} (hk : k < W.length) {v : V} (hv : W.getLast? = some v) :
    IsDirectedWalkFromTo D (W.drop k) W[k] v :=
  ⟨hW.drop hk, by rw [List.head?_drop]; simp [hk],
    by rw [List.getLast?_drop, hv]; simp [not_le.mpr hk]⟩

theorem exists_directedWalkFromTo_iff_reflTransGen {D : Digraph V} {u v : V} :
    (∃ W, IsDirectedWalkFromTo D W u v) ↔ ReflTransGen D.Adj u v := by
  constructor
  · rintro ⟨W, hW, hu, hv⟩
    have h1 := List.relationReflTransGen_of_exists_isChain W hW.isChain hW.ne_nil
    have hhead : W.head hW.ne_nil = u := by simpa [List.head?_eq_some_head hW.ne_nil] using hu
    have hlast : W.getLast hW.ne_nil = v := by
      simpa [List.getLast?_eq_some_getLast hW.ne_nil] using hv
    simpa [hhead, hlast] using h1
  · intro h; obtain ⟨l, hl₁, hl₂⟩ := List.exists_isChain_cons_of_relationReflTransGen h
    exact ⟨u :: l, ⟨List.cons_ne_nil _ _, hl₁⟩, rfl,
      by rw [List.getLast?_eq_some_getLast (List.cons_ne_nil _ _), hl₂]⟩

theorem exists_directedWalkFromTo_two_le_iff_transGen {D : Digraph V} {u v : V} :
    (∃ W, 2 ≤ W.length ∧ IsDirectedWalkFromTo D W u v) ↔ TransGen D.Adj u v := by
  constructor
  · rintro ⟨W, hlen, hW⟩; obtain ⟨x, hxv, hWx⟩ := hW.exists_dropLast_adj hlen
    exact TransGen.tail' (exists_directedWalkFromTo_iff_reflTransGen.mp ⟨_, hWx⟩) hxv
  · intro h; obtain ⟨x, hux, hxv⟩ := TransGen.tail'_iff.mp h
    obtain ⟨W, hW⟩ := exists_directedWalkFromTo_iff_reflTransGen.mpr hux
    have := hW.1.length_pos
    exact ⟨W ++ [v], by simp only [List.length_append, List.length_singleton]; omega, hW.concat hxv⟩

theorem IsDirectedWalkFromTo.reflTransGen {D : Digraph V} {W : List V} {u v : V}
    (hW : IsDirectedWalkFromTo D W u v) : ReflTransGen D.Adj u v :=
  exists_directedWalkFromTo_iff_reflTransGen.mp ⟨W, hW⟩

theorem IsDirectedWalkFromTo.transGen {D : Digraph V} {W : List V} {u v : V}
    (hW : IsDirectedWalkFromTo D W u v) (hlen : 2 ≤ W.length) : TransGen D.Adj u v :=
  exists_directedWalkFromTo_two_le_iff_transGen.mp ⟨W, hlen, hW⟩

/-- **Lemma 3.1(i)**: an acyclic digraph contains no closed directed
walk of length at least `2`. -/
theorem not_exists_closed_directedWalk {D : Digraph V} (hD : D.IsAcyclic) :
    ¬ ∃ (W : List V) (u : V), 2 ≤ W.length ∧ IsDirectedWalkFromTo D W u u := by
  rintro ⟨W, u, hlen, hW⟩; exact hD u (hW.transGen hlen)

/-- In a finite acyclic digraph, every vertex reaches some sink in zero or more steps. -/
theorem exists_isSink_reflTransGen [Finite V] {D : Digraph V} (hD : D.IsAcyclic) (u : V) :
    ∃ z : V, D.IsSink z ∧ ReflTransGen D.Adj u z := by
  have : IsTrans V (flip (TransGen D.Adj)) := ⟨fun _ _ _ h₁ h₂ ↦ h₂.trans h₁⟩
  have : Std.Irrefl (flip (TransGen D.Adj)) := ⟨hD⟩
  obtain ⟨z, hz_reach, hz_min⟩ :=
    (Finite.wellFounded_of_trans_of_irrefl (flip (TransGen D.Adj))).has_min
      {w : V | ReflTransGen D.Adj u w} ⟨u, ReflTransGen.refl⟩
  exact ⟨z, fun w hzw ↦ hz_min w (hz_reach.tail hzw) (.single hzw), hz_reach⟩

/-- **Lemma 3.1(ii)**: in a finite acyclic digraph, every vertex has
a directed walk to a sink. -/
theorem exists_directedWalk_to_sink [Finite V] {D : Digraph V} (hD : D.IsAcyclic) (u : V) :
    ∃ z : V, D.IsSink z ∧ ∃ W, IsDirectedWalkFromTo D W u z := by
  obtain ⟨z, hz, huz⟩ := exists_isSink_reflTransGen hD u
  exact ⟨z, hz, exists_directedWalkFromTo_iff_reflTransGen.mpr huz⟩

/-- In a finite acyclic digraph, every vertex is reachable from some source in zero or more steps.
-/
theorem exists_isSource_reflTransGen [Finite V] {D : Digraph V} (hD : D.IsAcyclic) (u : V) :
    ∃ a : V, D.IsSource a ∧ ReflTransGen D.Adj a u := by
  obtain ⟨a, ha, hua⟩ := exists_isSink_reflTransGen hD.reverse u
  exact ⟨a, isSink_reverse_iff.mp ha, reflTransGen_reverse_iff.mp hua⟩

/-- **Lemma 3.1(iii)**: in a finite acyclic digraph, every vertex has
a directed walk from a source. -/
theorem exists_directedWalk_from_source [Finite V] {D : Digraph V} (hD : D.IsAcyclic) (u : V) :
    ∃ a : V, D.IsSource a ∧ ∃ W, IsDirectedWalkFromTo D W a u := by
  obtain ⟨a, ha, hau⟩ := exists_isSource_reflTransGen hD u
  exact ⟨a, ha, exists_directedWalkFromTo_iff_reflTransGen.mpr hau⟩

end DirectedWalks

/-! ## Section 3: Single-Elimination Tournaments, Anti-Arborescences, and Lemma 3.2 -/

section SingleEliminationTournament
variable {V : Type*}

/-- **Definition 1**: A *single-elimination tournament* on a finite vertex type `V` is an acyclic
digraph with a unique sink, outdegree `1` at every non-sink, and no vertex of indegree `1`. -/
structure IsSingleEliminationTournament [Fintype V] (S : Digraph V) : Prop where
  /-- There is a unique sink vertex. -/
  existsUnique_sink : ∃! z : V, S.IsSink z
  /-- Every non-sink vertex has outdegree `1`. -/
  outDegree_eq_one_of_not_isSink : ∀ v : V, ¬ S.IsSink v → S.outDegree v = 1
  /-- The digraph contains no directed cycles. -/
  isAcyclic : S.IsAcyclic
  /-- No vertex has indegree `1`. -/
  inDegree_ne_one : ∀ v : V, S.inDegree v ≠ 1

lemma isSingleEliminationTournament_def [Fintype V] (S : Digraph V) :
    IsSingleEliminationTournament S ↔
      (∃! z : V, S.IsSink z) ∧ (∀ v : V, ¬ S.IsSink v → S.outDegree v = 1) ∧
        S.IsAcyclic ∧ (∀ v : V, S.inDegree v ≠ 1) :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3, h.4⟩, fun ⟨h1, h2, h3, h4⟩ ↦ ⟨h1, h2, h3, h4⟩⟩

theorem isSingleEliminationTournament_iff [Fintype V] (S : Digraph V) :
    IsSingleEliminationTournament S ↔
      (∃! z : V, S.IsSink z) ∧ (∀ v : V, ¬ S.IsSink v → S.outDegree v = 1) ∧
        S.IsAcyclic ∧ (∀ v : V, S.inDegree v ≠ 1) := isSingleEliminationTournament_def S

namespace IsSingleEliminationTournament
variable [Fintype V] {S : Digraph V}

theorem wf_transGen (hS : IsSingleEliminationTournament S) : WellFounded (TransGen S.Adj) := by
  have : IsTrans V (TransGen S.Adj) := ⟨fun _ _ _ ↦ TransGen.trans⟩
  have : Std.Irrefl (TransGen S.Adj) := ⟨hS.isAcyclic⟩
  exact Finite.wellFounded_of_trans_of_irrefl (TransGen S.Adj)

/-- The unique sink (championship match) of a single-elimination tournament `S`. -/
noncomputable def sink (hS : IsSingleEliminationTournament S) : V :=
  Classical.choose hS.existsUnique_sink

lemma sink_def (hS : IsSingleEliminationTournament S) :
    hS.sink = Classical.choose hS.existsUnique_sink := rfl

theorem isSink_sink (hS : IsSingleEliminationTournament S) : S.IsSink hS.sink :=
  (Classical.choose_spec hS.existsUnique_sink).1

theorem eq_sink_of_isSink (hS : IsSingleEliminationTournament S) {z : V} (hz : S.IsSink z) :
    z = hS.sink := (Classical.choose_spec hS.existsUnique_sink).2 z hz

theorem isSink_iff_eq_sink (hS : IsSingleEliminationTournament S) {v : V} :
    S.IsSink v ↔ v = hS.sink :=
  ⟨fun hv ↦ hS.eq_sink_of_isSink hv, fun hv ↦ hv ▸ hS.isSink_sink⟩

theorem nonempty (hS : IsSingleEliminationTournament S) : Nonempty V := ⟨hS.sink⟩

theorem existsUnique_adj_of_not_isSink (hS : IsSingleEliminationTournament S)
    {v : V} (hv : ¬ S.IsSink v) : ∃! w : V, S.Adj v w := by
  have hcard : (outNeighbors S v).card = 1 := by
    rw [card_outNeighbors]; exact hS.outDegree_eq_one_of_not_isSink v hv
  obtain ⟨w, hw⟩ := Finset.card_eq_one.mp hcard
  exact ⟨w, mem_outNeighbors_iff.mp (hw ▸ Finset.mem_singleton_self w),
    fun w' hw' ↦ by simpa [hw] using mem_outNeighbors_iff.mpr hw'⟩

/-- The unique out-neighbor of a non-sink vertex `v` in `S`. -/
noncomputable def outNeighbor (hS : IsSingleEliminationTournament S)
    {v : V} (hv : ¬ S.IsSink v) : V :=
  Classical.choose (hS.existsUnique_adj_of_not_isSink hv)

theorem adj_outNeighbor (hS : IsSingleEliminationTournament S)
    {v : V} (hv : ¬ S.IsSink v) : S.Adj v (hS.outNeighbor hv) :=
  (Classical.choose_spec (hS.existsUnique_adj_of_not_isSink hv)).1

theorem eq_outNeighbor_of_adj (hS : IsSingleEliminationTournament S)
    {v w : V} (hv : ¬ S.IsSink v) (hvw : S.Adj v w) : w = hS.outNeighbor hv :=
  (Classical.choose_spec (hS.existsUnique_adj_of_not_isSink hv)).2 w hvw

theorem adj_eq_outNeighbor_iff (hS : IsSingleEliminationTournament S)
    {v w : V} (hv : ¬ S.IsSink v) : S.Adj v w ↔ w = hS.outNeighbor hv :=
  ⟨fun hvw ↦ hS.eq_outNeighbor_of_adj hv hvw, fun hw ↦ hw ▸ hS.adj_outNeighbor hv⟩

theorem eq_of_adj_left (hS : IsSingleEliminationTournament S) {v w₁ w₂ : V}
    (h₁ : S.Adj v w₁) (h₂ : S.Adj v w₂) : w₁ = w₂ := by
  have hv : ¬ S.IsSink v := fun hs ↦ hs w₁ h₁
  exact (hS.eq_outNeighbor_of_adj hv h₁).trans (hS.eq_outNeighbor_of_adj hv h₂).symm

theorem two_le_inDegree_of_mem_matchVertices (hS : IsSingleEliminationTournament S)
    {x : V} (hx : x ∈ matchVertices S) : 2 ≤ S.inDegree x := by
  have hpos := mem_matchVertices_iff_inDegree_pos.mp hx; have hne := hS.inDegree_ne_one x; omega

theorem two_le_card_inNeighbors_of_mem_matchVertices (hS : IsSingleEliminationTournament S)
    {x : V} (hx : x ∈ matchVertices S) : 2 ≤ (inNeighbors S x).card := by
  rw [card_inNeighbors]; exact hS.two_le_inDegree_of_mem_matchVertices hx

theorem players_nonempty (hS : IsSingleEliminationTournament S) : (players S).Nonempty := by
  have : Nonempty V := hS.nonempty
  obtain ⟨a, ha⟩ := hS.isAcyclic.exists_isSource; exact ⟨a, mem_players_iff.mpr ha⟩

theorem one_le_card_players (hS : IsSingleEliminationTournament S) : 1 ≤ (players S).card :=
  Finset.card_pos.mpr hS.players_nonempty

/-- Every vertex of a single-elimination tournament `S` reaches the unique sink `hS.sink`. -/
theorem reflTransGen_sink (hS : IsSingleEliminationTournament S) (v : V) :
    ReflTransGen S.Adj v hS.sink := by
  obtain ⟨z, hz, hvz⟩ := exists_isSink_reflTransGen hS.isAcyclic v
  rwa [hS.eq_sink_of_isSink hz] at hvz

/-- Transport `IsSingleEliminationTournament` along a digraph isomorphism `φ : S.Iso E`. -/
theorem iso {W : Type*} [Fintype W] {E : Digraph W} (hS : IsSingleEliminationTournament S)
    (φ : S.Iso E) : IsSingleEliminationTournament E where
  existsUnique_sink := by
    refine ⟨φ hS.sink, (Digraph.Iso.isSink_iff φ).mpr hS.isSink_sink, fun z hz ↦ ?_⟩
    obtain ⟨v, rfl⟩ := φ.surjective z
    exact congrArg φ (hS.eq_sink_of_isSink ((Digraph.Iso.isSink_iff φ).mp hz))
  outDegree_eq_one_of_not_isSink w hw := by
    obtain ⟨v, rfl⟩ := φ.surjective w
    rw [Digraph.Iso.outDegree_eq φ v]
    exact hS.outDegree_eq_one_of_not_isSink v (mt (Digraph.Iso.isSink_iff φ).mpr hw)
  isAcyclic w h := by
    obtain ⟨v, rfl⟩ := φ.surjective w
    have h' : TransGen S.Adj (φ.symm (φ v)) (φ.symm (φ v)) :=
      h.lift φ.symm fun _ _ hab ↦ φ.symm.map_rel_iff.mpr hab
    rw [φ.symm_apply_apply] at h'; exact hS.isAcyclic v h'
  inDegree_ne_one w := by
    obtain ⟨v, rfl⟩ := φ.surjective w
    rw [Digraph.Iso.inDegree_eq φ v]; exact hS.inDegree_ne_one v

/-- **Lemma 3.2**: In a single-elimination tournament, if `W₁` and `W₂`
are directed walks starting at the same vertex `u`, then one is a prefix of the other. -/
theorem isDirectedWalk_prefix_or_prefix (hS : IsSingleEliminationTournament S)
    {W₁ W₂ : List V} {u v₁ v₂ : V}
    (h₁ : IsDirectedWalkFromTo S W₁ u v₁) (h₂ : IsDirectedWalkFromTo S W₂ u v₂) :
    W₁ <+: W₂ ∨ W₂ <+: W₁ := by
  induction W₁ generalizing u W₂ with
  | nil => exact .inl List.nil_prefix
  | cons a₁ t₁ ih =>
    cases W₂ with
    | nil => exact .inr List.nil_prefix
    | cons a₂ t₂ =>
      have ha₁ : u = a₁ := Option.some.inj (h₁.2.1.symm.trans (by simp))
      have ha₂ : u = a₂ := Option.some.inj (h₂.2.1.symm.trans (by simp))
      subst ha₁ ha₂
      cases t₁ with
      | nil => exact .inl (List.cons_prefix_cons.mpr ⟨rfl, List.nil_prefix⟩)
      | cons b₁ s₁ =>
        cases t₂ with
        | nil => exact .inr (List.cons_prefix_cons.mpr ⟨rfl, List.nil_prefix⟩)
        | cons b₂ s₂ =>
          have hc₁ : S.Adj u b₁ ∧ (b₁ :: s₁).IsChain S.Adj := by
            simpa [List.isChain_cons_cons] using h₁.1.isChain
          have hc₂ : S.Adj u b₂ ∧ (b₂ :: s₂).IsChain S.Adj := by
            simpa [List.isChain_cons_cons] using h₂.1.isChain
          have hb : b₁ = b₂ := hS.eq_of_adj_left hc₁.1 hc₂.1; subst hb
          rcases ih ⟨⟨List.cons_ne_nil _ _, hc₁.2⟩, rfl,
            by simpa [List.getLast?_cons_cons] using h₁.2.2⟩
            ⟨⟨List.cons_ne_nil _ _, hc₂.2⟩, rfl,
            by simpa [List.getLast?_cons_cons] using h₂.2.2⟩ with hp | hp
          · exact .inl (List.cons_prefix_cons.mpr ⟨rfl, hp⟩)
          · exact .inr (List.cons_prefix_cons.mpr ⟨rfl, hp⟩)

end IsSingleEliminationTournament

/-- **Anti-Arborescence Remark**: `S` is a single-elimination tournament iff `S.reverse` is a
rooted tree (arborescence) with no vertex of outdegree `1` (i.e., `S` has no vertex of indegree
`1`). -/
theorem isSingleEliminationTournament_antiArborescence_iff [Fintype V] {S : Digraph V} :
    IsSingleEliminationTournament S ↔
      Nonempty V ∧ S.reverse.IsRootedTree ∧ ∀ v : V, S.reverse.outDegree v ≠ 1 := by
  classical
  constructor
  · intro hS
    have hne : Nonempty V := hS.nonempty
    have hlor : S.IsLoopless := hS.isAcyclic.isLoopless
    have hor_rev : S.reverse.IsOriented := isOriented_reverse_iff.mpr hS.isAcyclic.isOriented
    have hconn : S.reverse.toSimpleGraphInclusive.Connected := ⟨fun u v ↦ by
      have hreach : ∀ x : V, S.reverse.toSimpleGraphInclusive.Reachable hS.sink x := fun x ↦ by
        have hx := reflTransGen_reverse_iff.mpr (hS.reflTransGen_sink x)
        induction hx with
        | refl => exact SimpleGraph.Reachable.refl _
        | tail _ hxy ih =>
          exact ih.trans (SimpleGraph.Adj.reachable ⟨(hlor.ne_of_adj hxy).symm, .inl hxy⟩)
      exact (hreach u).symm.trans (hreach v)⟩
    have harc_rev : S.reverse.arcCount + 1 = Fintype.card V := by
      rw [← sum_outDegree_eq_arcCount]
      have hsum : ∑ v : V, S.reverse.outDegree v = ∑ v : V, S.outDegree v := by
        simp_rw [outDegree_reverse, sum_inDegree_eq_arcCount, sum_outDegree_eq_arcCount]
      rw [hsum, ← Finset.add_sum_erase Finset.univ S.outDegree (Finset.mem_univ hS.sink),
        isSink_iff_outDegree_eq_zero.mp hS.isSink_sink, zero_add]
      have hones : ∑ v ∈ Finset.univ.erase hS.sink, S.outDegree v =
          (Finset.univ.erase hS.sink).card := by
        rw [Finset.card_eq_sum_ones]
        refine Finset.sum_congr rfl fun v hv ↦ hS.outDegree_eq_one_of_not_isSink v
          (mt hS.isSink_iff_eq_sink.mp (Finset.mem_erase.mp hv).1)
      rw [hones, Finset.card_erase_of_mem (Finset.mem_univ hS.sink), Finset.card_univ]
      have hpos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr hne; omega
    have horient : S.reverse.IsOrientationOf S.reverse.toSimpleGraphInclusive := ⟨hor_rev, rfl⟩
    have hcard : Nat.card S.reverse.toSimpleGraphInclusive.edgeSet + 1 = Nat.card V := by
      rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← SimpleGraph.edgeFinset_card,
        ← horient.arcCount_eq_card_edgeFinset, harc_rev]
    refine ⟨hne, ⟨⟨hor_rev, SimpleGraph.isTree_iff_connected_and_card.mpr ⟨hconn, hcard⟩⟩,
      fun v w₁ hw₁ w₂ hw₂ ↦ hS.eq_of_adj_left hw₁ hw₂⟩, fun v ↦ ?_⟩
    rw [outDegree_reverse]; exact hS.inDegree_ne_one v
  · rintro ⟨hne, hrt, hout⟩
    obtain ⟨r, ⟨hr_src, hr_reach⟩, _⟩ := hrt.existsUnique_root
    have eq_root : ∀ z : V, S.reverse.IsSource z → z = r := fun z hz ↦ by
      rcases Relation.reflTransGen_iff_eq_or_transGen.mp (hr_reach z) with rfl | htr
      · rfl
      · obtain ⟨y, _, hyz⟩ := TransGen.tail'_iff.mp htr; exact (hz y hyz).elim
    refine ⟨⟨r, isSink_iff.mpr hr_src, fun z hz ↦ eq_root z (isSink_iff.mp hz)⟩,
      fun v hv ↦ ?_, hrt.isAcyclic.reverse, fun v ↦ by rw [← outDegree_reverse]; exact hout v⟩
    rw [← inDegree_reverse]
    exact hrt.isRootedForest.inDegree_eq_one_of_not_isSource
      fun hvs ↦ hv ((eq_root v hvs) ▸ isSink_iff.mp hr_src)

end SingleEliminationTournament

/-! ## Section 4: Reaching Players `P(u)` and Proposition 3.3 -/

section ReachingPlayers
variable {V : Type*} [Fintype V]

/-- **Definition 5**: For a vertex `u` in `D`, `reachingPlayers D u` is
the finite set `P(u)` of player (source) vertices `a` from which there is a directed walk to `u`.
-/
noncomputable def reachingPlayers (D : Digraph V) (u : V) : Finset V :=
  @Finset.filter V
    (fun a ↦ D.IsSource a ∧ ∃ W : List V, IsDirectedWalkFromTo D W a u)
    (Classical.decPred _) Finset.univ

lemma reachingPlayers_def (D : Digraph V) (u : V) :
    reachingPlayers D u =
      @Finset.filter V
        (fun a ↦ D.IsSource a ∧ ∃ W : List V, IsDirectedWalkFromTo D W a u)
        (Classical.decPred _) Finset.univ := rfl

@[simp, grind =] theorem mem_reachingPlayers_iff {D : Digraph V} {a u : V} :
    a ∈ reachingPlayers D u ↔ D.IsSource a ∧ ∃ W : List V, IsDirectedWalkFromTo D W a u := by
  simp [reachingPlayers_def]

theorem mem_reachingPlayers_iff_reflTransGen {D : Digraph V} {a u : V} :
    a ∈ reachingPlayers D u ↔ D.IsSource a ∧ ReflTransGen D.Adj a u := by
  rw [mem_reachingPlayers_iff, exists_directedWalkFromTo_iff_reflTransGen]

theorem reachingPlayers_subset_players (D : Digraph V) (u : V) :
    reachingPlayers D u ⊆ players D := fun _ ha ↦
  mem_players_iff.mpr (mem_reachingPlayers_iff.mp ha).1

theorem reachingPlayers_of_isSource {D : Digraph V} {a : V} (ha : D.IsSource a) :
    reachingPlayers D a = {a} := by
  ext x; simp only [mem_reachingPlayers_iff_reflTransGen, Finset.mem_singleton]
  refine ⟨fun ⟨_, hxa⟩ ↦ ?_, fun h ↦ by subst h; exact ⟨ha, .refl⟩⟩
  rcases Relation.reflTransGen_iff_eq_or_transGen.mp hxa with rfl | htr
  · rfl
  · obtain ⟨y, _, hya⟩ := TransGen.tail'_iff.mp htr; exact (ha y hya).elim

theorem reachingPlayers_mono_of_adj {D : Digraph V} {u v : V} (huv : D.Adj u v) :
    reachingPlayers D u ⊆ reachingPlayers D v := fun _ ha ↦ by
  rw [mem_reachingPlayers_iff_reflTransGen] at ha ⊢; exact ⟨ha.1, ha.2.tail huv⟩

theorem reachingPlayers_mono_of_reflTransGen {D : Digraph V} {u v : V}
    (huv : ReflTransGen D.Adj u v) : reachingPlayers D u ⊆ reachingPlayers D v := fun _ ha ↦ by
  rw [mem_reachingPlayers_iff_reflTransGen] at ha ⊢; exact ⟨ha.1, ha.2.trans huv⟩

theorem iso_map_reachingPlayers {W : Type*} [Fintype W] {D : Digraph V} {E : Digraph W}
    (φ : D.Iso E) (u : V) :
    (reachingPlayers D u).map φ.toEquiv.toEmbedding = reachingPlayers E (φ u) := by
  refine map_finset_of_iso φ fun a ↦ ?_
  simp only [mem_reachingPlayers_iff_reflTransGen, Digraph.Iso.isSource_iff φ]
  refine and_congr_right fun _ ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have h' : ∀ x y : W, ReflTransGen E.Adj x y →
        ReflTransGen D.Adj (φ.symm x) (φ.symm y) := fun x y hxy ↦ by
      induction hxy with
      | refl => exact .refl
      | tail _ hzw ih => exact ih.tail (φ.symm.map_rel_iff.mpr hzw)
    have := h' (φ a) (φ u) h; rwa [φ.symm_apply_apply, φ.symm_apply_apply] at this
  · have h' : ∀ x y : V, ReflTransGen D.Adj x y →
        ReflTransGen E.Adj (φ x) (φ y) := fun x y hxy ↦ by
      induction hxy with
      | refl => exact .refl
      | tail _ hxz ih => exact ih.tail (φ.map_rel_iff.mpr hxz)
    exact h' a u h

/-- `P(u)` equals the union of `P(v)` over all in-neighbors `v` of `u` when `u` is not a
source. -/
theorem reachingPlayers_eq_biUnion_inNeighbors [DecidableEq V] {D : Digraph V} {u : V}
    (hu : ¬ D.IsSource u) :
    reachingPlayers D u = (inNeighbors D u).biUnion (reachingPlayers D) := by
  ext a; simp only [mem_reachingPlayers_iff_reflTransGen]
  refine ⟨fun ⟨ha, hau⟩ ↦ ?_, fun hmem ↦ ?_⟩
  · rcases Relation.reflTransGen_iff_eq_or_transGen.mp hau with rfl | htr
    · exact absurd ha hu
    · obtain ⟨v, hav, hvu⟩ := TransGen.tail'_iff.mp htr
      exact Finset.mem_biUnion.mpr ⟨v, mem_inNeighbors_iff.mpr hvu,
        mem_reachingPlayers_iff_reflTransGen.mpr ⟨ha, hav⟩⟩
  · obtain ⟨v, hv, hav⟩ := Finset.mem_biUnion.mp hmem
    obtain ⟨ha, hav'⟩ := mem_reachingPlayers_iff_reflTransGen.mp hav
    exact ⟨ha, hav'.tail (mem_inNeighbors_iff.mp hv)⟩

namespace IsSingleEliminationTournament
variable {S : Digraph V} (hS : IsSingleEliminationTournament S)

omit [Fintype V] in
private lemma drop_fromTo_of_strict_prefix {W₁ W₂ : List V} {a u v : V} {d : V} {ds : List V}
    (h₁ : IsDirectedWalkFromTo S W₁ a u) (h₂ : IsDirectedWalkFromTo S W₂ a v)
    (ht : W₁ ++ (d :: ds) = W₂) :
    2 ≤ (W₂.drop (W₁.length - 1)).length ∧
      IsDirectedWalkFromTo S (W₂.drop (W₁.length - 1)) u v := by
  have hpos := h₁.1.length_pos
  have hlen_w : W₁.length < W₂.length := by
    have := congrArg List.length ht; rw [List.length_append, List.length_cons] at this; omega
  have hu_mem : W₂[W₁.length - 1] = u := by
    have h1 : (W₁ ++ (d :: ds))[W₁.length - 1] = W₁[W₁.length - 1] :=
      List.getElem_append_left (by omega)
    simp_rw [ht] at h1
    have hlast : W₁.getLast h₁.1.ne_nil = u := by
      simpa [List.getLast?_eq_some_getLast h₁.1.ne_nil] using h₁.2.2
    rw [h1, ← hlast, List.getLast_eq_getElem]
  have hdrop := h₂.1.drop_fromTo (k := W₁.length - 1) (by omega) h₂.2.2
  rw [hu_mem] at hdrop; exact ⟨by rw [List.length_drop]; omega, hdrop⟩

include hS in
private lemma eq_of_isDirectedWalkFromTo_same_end {W₁ W₂ : List V} {a u : V}
    (h₁ : IsDirectedWalkFromTo S W₁ a u) (h₂ : IsDirectedWalkFromTo S W₂ a u) : W₁ = W₂ := by
  rcases hS.isDirectedWalk_prefix_or_prefix h₁ h₂ with ⟨t, ht⟩ | ⟨t, ht⟩
  · cases t with
    | nil => simpa using ht
    | cons d ds =>
      obtain ⟨hlen, hdrop⟩ := drop_fromTo_of_strict_prefix h₁ h₂ ht
      exact absurd ⟨_, u, hlen, hdrop⟩ (not_exists_closed_directedWalk hS.isAcyclic)
  · cases t with
    | nil => simpa using ht.symm
    | cons d ds =>
      obtain ⟨hlen, hdrop⟩ := drop_fromTo_of_strict_prefix h₂ h₁ ht
      exact absurd ⟨_, u, hlen, hdrop⟩ (not_exists_closed_directedWalk hS.isAcyclic)

include hS in
/-- **Proposition 3.3(i)**: `P(u)` is nonempty for every vertex `u` in `S`. -/
theorem reachingPlayers_nonempty (u : V) : (reachingPlayers S u).Nonempty := by
  obtain ⟨a, ha, W, hW⟩ := exists_directedWalk_from_source hS.isAcyclic u
  exact ⟨a, mem_reachingPlayers_iff.mpr ⟨ha, W, hW⟩⟩

include hS in
/-- **Proposition 3.3(v)** (disjointness): if `v₁ ≠ v₂` are in-neighbors of `u`, then `P(v₁)`
and `P(v₂)` are disjoint. -/
theorem pairwiseDisjoint_reachingPlayers_inNeighbors (u : V) :
    Set.PairwiseDisjoint (inNeighbors S u : Set V) (reachingPlayers S) := by
  intro v₁ hv₁ v₂ hv₂ hne; change Disjoint (reachingPlayers S v₁) (reachingPlayers S v₂)
  rw [Finset.disjoint_left]; intro a ha₁ ha₂
  obtain ⟨_, W₁, hW₁⟩ := mem_reachingPlayers_iff.mp ha₁
  obtain ⟨_, W₂, hW₂⟩ := mem_reachingPlayers_iff.mp ha₂
  have heq := hS.eq_of_isDirectedWalkFromTo_same_end
    (hW₁.concat (mem_inNeighbors_iff.mp hv₁)) (hW₂.concat (mem_inNeighbors_iff.mp hv₂))
  have hlast := congrArg List.getLast? (List.append_cancel_right heq)
  rw [hW₁.2.2, hW₂.2.2] at hlast; exact hne (Option.some.inj hlast)

include hS in
theorem matchVertices_nonempty_iff_two_le_card_players :
    (matchVertices S).Nonempty ↔ 2 ≤ (players S).card := by
  constructor
  · rintro ⟨x, hx⟩
    have hcard := hS.two_le_card_inNeighbors_of_mem_matchVertices hx
    obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp (by omega : 1 < (inNeighbors S x).card)
    obtain ⟨a, ha⟩ := hS.reachingPlayers_nonempty u
    obtain ⟨b, hb⟩ := hS.reachingPlayers_nonempty v
    have hne : a ≠ b := fun heq ↦ Finset.disjoint_left.mp
      (hS.pairwiseDisjoint_reachingPlayers_inNeighbors x hu hv huv) ha (heq ▸ hb)
    exact Finset.one_lt_card.mpr ⟨a, mem_players_iff.mpr (mem_reachingPlayers_iff.mp ha).1,
      b, mem_players_iff.mpr (mem_reachingPlayers_iff.mp hb).1, hne⟩
  · intro hcard
    obtain ⟨a, _, b, _, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < (players S).card)
    by_cases hsa : S.IsSink a
    · have hsb : ¬ S.IsSink b := fun hbs ↦
        hab ((hS.eq_sink_of_isSink hsa).trans (hS.eq_sink_of_isSink hbs).symm)
      rw [isSink_iff] at hsb; push Not at hsb
      obtain ⟨w, hbw⟩ := hsb; exact ⟨w, mem_matchVertices_iff.mpr fun hw ↦ hw b hbw⟩
    · rw [isSink_iff] at hsa; push Not at hsa
      obtain ⟨w, haw⟩ := hsa; exact ⟨w, mem_matchVertices_iff.mpr fun hw ↦ hw a haw⟩

include hS in
/-- **Proposition 3.3(v)** (cardinality): `|P(u)| = ∑_{v ∈ N⁻(u)} |P(v)|` for every non-source
`u`. -/
theorem sum_card_reachingPlayers_inNeighbors {u : V} (hu : ¬ S.IsSource u) :
    ∑ v ∈ inNeighbors S u, (reachingPlayers S v).card = (reachingPlayers S u).card := by
  classical
  rw [reachingPlayers_eq_biUnion_inNeighbors hu,
    Finset.card_biUnion (hS.pairwiseDisjoint_reachingPlayers_inNeighbors u)]

include hS in
/-- **Proposition 3.3(iii)**: `P(u) ⊆ P(v)` iff there is a directed walk
from `u` to `v`. -/
theorem reachingPlayers_subset_iff {u v : V} :
    reachingPlayers S u ⊆ reachingPlayers S v ↔ ReflTransGen S.Adj u v := by
  classical
  refine ⟨fun hsub ↦ ?_, fun huv ↦ reachingPlayers_mono_of_reflTransGen huv⟩
  obtain ⟨a, ha⟩ := hS.reachingPlayers_nonempty u
  obtain ⟨_, W₁, hW₁⟩ := mem_reachingPlayers_iff.mp ha
  obtain ⟨_, W₂, hW₂⟩ := mem_reachingPlayers_iff.mp (hsub ha)
  rcases hS.isDirectedWalk_prefix_or_prefix hW₁ hW₂ with ⟨t, ht⟩ | ⟨t, ht⟩
  · cases t with
    | nil =>
      simp only [List.append_nil] at ht; have hlast := congrArg List.getLast? ht
      rw [hW₁.2.2, hW₂.2.2] at hlast; rw [Option.some.inj hlast]
    | cons d ds => exact (drop_fromTo_of_strict_prefix hW₁ hW₂ ht).2.reflTransGen
  · cases t with
    | nil =>
      simp only [List.append_nil] at ht; have hlast := congrArg List.getLast? ht
      rw [hW₁.2.2, hW₂.2.2] at hlast; rw [Option.some.inj hlast]
    | cons d ds =>
      exfalso
      obtain ⟨hlen, hdrop⟩ := drop_fromTo_of_strict_prefix hW₂ hW₁ ht
      obtain ⟨w, hvw, hwu⟩ := TransGen.head'_iff.mp (hdrop.transGen hlen)
      have hcard_in := hS.two_le_card_inNeighbors_of_mem_matchVertices
        (mem_matchVertices_iff.mpr fun h ↦ h v hvw)
      obtain ⟨z₁, hz₁, z₂, hz₂, hz₁₂⟩ :=
        Finset.one_lt_card.mp (by omega : 1 < (inNeighbors S w).card)
      have ⟨z, hz, hzv⟩ : ∃ z ∈ inNeighbors S w, z ≠ v :=
        if h : z₁ = v then ⟨z₂, hz₂, h ▸ hz₁₂.symm⟩ else ⟨z₁, hz₁, h⟩
      obtain ⟨b, hb⟩ := hS.reachingPlayers_nonempty z
      have hbu : b ∈ reachingPlayers S u := reachingPlayers_mono_of_reflTransGen hwu
        (reachingPlayers_mono_of_adj (mem_inNeighbors_iff.mp hz) hb)
      exact Finset.disjoint_left.mp (hS.pairwiseDisjoint_reachingPlayers_inNeighbors w
        (mem_inNeighbors_iff.mpr hvw) hz hzv.symm) (hsub hbu) hb

include hS in
/-- Strict inclusion `P(u) ⊂ P(v)` iff there is a directed walk of length `≥ 2` from `u` to `v`.
-/
theorem reachingPlayers_ssubset_iff {u v : V} :
    reachingPlayers S u ⊂ reachingPlayers S v ↔ TransGen S.Adj u v := by
  rw [Finset.ssubset_iff_subset_ne, hS.reachingPlayers_subset_iff]
  refine ⟨fun ⟨huv, hne⟩ ↦ ?_, fun htr ↦ ⟨htr.to_reflTransGen, fun heq ↦ ?_⟩⟩
  · rcases Relation.reflTransGen_iff_eq_or_transGen.mp huv with rfl | htr
    · exact absurd rfl hne
    · exact htr
  · have hvu : ReflTransGen S.Adj v u := hS.reachingPlayers_subset_iff.mp (by rw [heq])
    obtain ⟨x, hux, hxv⟩ := TransGen.head'_iff.mp htr
    exact hS.isAcyclic x (TransGen.tail' (hxv.trans hvu) hux)

include hS in
/-- **Proposition 3.3(v)** (strict containment): `P(u) ⊂ P(x)` for every `u ∈ N⁻(x)`. -/
theorem reachingPlayers_ssubset_of_adj {u x : V} (hux : S.Adj u x) :
    reachingPlayers S u ⊂ reachingPlayers S x :=
  hS.reachingPlayers_ssubset_iff.mpr (.single hux)

include hS in
/-- **Proposition 3.3(ii)**: `P(u) = P(v)` iff `u = v`. -/
theorem reachingPlayers_eq_iff {u v : V} :
    reachingPlayers S u = reachingPlayers S v ↔ u = v := by
  refine ⟨fun heq ↦ ?_, fun h ↦ h ▸ rfl⟩
  have h1 : ReflTransGen S.Adj u v := hS.reachingPlayers_subset_iff.mp (by rw [heq])
  have h2 : ReflTransGen S.Adj v u := hS.reachingPlayers_subset_iff.mp (by rw [heq])
  rcases Relation.reflTransGen_iff_eq_or_transGen.mp h1 with rfl | htr
  · rfl
  · obtain ⟨x, hux, hxv⟩ := TransGen.head'_iff.mp htr
    exact absurd (TransGen.tail' (hxv.trans h2) hux) (hS.isAcyclic x)

include hS in
/-- **Proposition 3.3(iv)**: For any `u ≠ v`, either `P(u)` and `P(v)` are
disjoint, or one is a proper subset of the other. -/
theorem disjoint_or_ssubset_or_ssubset_of_ne {u v : V} (huv : u ≠ v) :
    Disjoint (reachingPlayers S u) (reachingPlayers S v) ∨
      reachingPlayers S u ⊂ reachingPlayers S v ∨ reachingPlayers S v ⊂ reachingPlayers S u := by
  by_cases hdisj : Disjoint (reachingPlayers S u) (reachingPlayers S v)
  · exact .inl hdisj
  · right; rw [Finset.not_disjoint_iff] at hdisj; obtain ⟨a, hau, hav⟩ := hdisj
    obtain ⟨_, W₁, hW₁⟩ := mem_reachingPlayers_iff.mp hau
    obtain ⟨_, W₂, hW₂⟩ := mem_reachingPlayers_iff.mp hav
    rcases hS.isDirectedWalk_prefix_or_prefix hW₁ hW₂ with ⟨t, ht⟩ | ⟨t, ht⟩
    · cases t with
      | nil =>
        exfalso; simp only [List.append_nil] at ht; have hlast := congrArg List.getLast? ht
        rw [hW₁.2.2, hW₂.2.2] at hlast; exact huv (Option.some.inj hlast)
      | cons d ds =>
        obtain ⟨hlen, hdrop⟩ := drop_fromTo_of_strict_prefix hW₁ hW₂ ht
        exact .inl (hS.reachingPlayers_ssubset_iff.mpr (hdrop.transGen hlen))
    · cases t with
      | nil =>
        exfalso; simp only [List.append_nil] at ht; have hlast := congrArg List.getLast? ht
        rw [hW₁.2.2, hW₂.2.2] at hlast; exact huv (Option.some.inj hlast).symm
      | cons d ds =>
        obtain ⟨hlen, hdrop⟩ := drop_fromTo_of_strict_prefix hW₂ hW₁ ht
        exact .inr (hS.reachingPlayers_ssubset_iff.mpr (hdrop.transGen hlen))

include hS in
/-- `P(sink) = P(S)` for any single-elimination tournament `S`. -/
theorem reachingPlayers_sink : reachingPlayers S hS.sink = players S := by
  refine Finset.Subset.antisymm (reachingPlayers_subset_players S hS.sink) fun a ha ↦ ?_
  exact mem_reachingPlayers_iff_reflTransGen.mpr ⟨mem_players_iff.mp ha, hS.reflTransGen_sink a⟩

include hS in
/-- For every match vertex `u ∈ M(S)`, `|P(u)| ≥ 2`. -/
theorem two_le_card_reachingPlayers_of_mem_matchVertices {u : V} (hu : u ∈ matchVertices S) :
    2 ≤ (reachingPlayers S u).card := by
  rw [← hS.sum_card_reachingPlayers_inNeighbors (mem_matchVertices_iff.mp hu)]
  have hcard := hS.two_le_card_inNeighbors_of_mem_matchVertices hu
  have hsum : ∑ v ∈ inNeighbors S u, 1 ≤ ∑ v ∈ inNeighbors S u, (reachingPlayers S v).card :=
    Finset.sum_le_sum fun v _ ↦ Finset.card_pos.mpr (hS.reachingPlayers_nonempty v)
  rw [Finset.sum_const, smul_eq_mul, mul_one] at hsum; omega

end IsSingleEliminationTournament
end ReachingPlayers
end Papers.arxiv_2602_06950
