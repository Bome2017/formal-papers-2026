module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ketan M. Patel, "Graph-theoretic
   determination of massless modes in latticized theory-space models", arXiv:2604.20138 (v2),
   https://arxiv.org/abs/2604.20138, DOI: https://doi.org/10.1007/JHEP10(2026)201. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.GallaiEdmonds
public import PaperLib.Combinatorics.SimpleGraph.MatchingNumber
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.Matching
public import Mathlib.Combinatorics.SimpleGraph.VertexCover
import Mathlib.Basic.Finite.Sum

/-!
# Bipartite Theory-Space Graphs, Matchings, Vertex Covers, and König's Theorem

This module formalizes the bipartite graph, matching, exposed-vertex, and vertex-cover
foundations together with König's theorem in Section 2 (`\label{sec:graph}`) and Eq. `(3)`
(`\label{cond1}`) of Ketan M. Patel, *Graph-theoretic determination of massless modes in
latticized theory-space models* (`arXiv:2604.20138v2`), under standard Lean axioms:

1. **Balanced bipartite graphs and isolated-vertex padding** (`IsBalancedBipartite`,
   `padBipartiteGraph`, `matchingNumber_padBipartiteGraph`): balanced bipartite graphs on
   `ι ⊕ ι` with left chiral vertices `Set.range Sum.inl` and right chiral vertices
   `Set.range Sum.inr`, together with isolated-vertex padding of unbalanced bipartite graphs
   preserving the matching number.
2. **Matchings, exposed vertices, and perfect matchings** (`IsExposed`, `IsExposedOn`,
   `IsMaxMatching`, `subgraphOfMatchOn`, `matchOnOfSubgraph`,
   `maxMatchedOn_univ_eq_two_mul_matchingNumber`, `isPerfectMatching_iff_matchingNumber_eq`):
   equivalence between `SimpleGraph.Subgraph.IsMatching` and partial-involution matchings
   `SimpleGraph.IsMatchOn`, matching-number bounds `ν(G) ≤ n(G)`, and the characterization of
   perfect matchings by `ν(G) = n(G)`.
3. **Vertex covers and König's theorem** (`konig_theorem`, `konig_theorem_toNat`,
   `exists_minVertexCover_parts`): equality `ν(G) = τ(G)` for finite bipartite simple graphs
   and decomposition `τ(G) = |C_L| + |C_R| ≤ n(G)` on balanced bipartite graphs.

## Main declarations

- `IsBalancedBipartite`, `isBalancedBipartite_def`, `isBalancedBipartite_iff`: balanced
  bipartite graph predicate on `ι ⊕ ι`.
- `padBipartiteGraph`, `isBalancedBipartite_padBipartiteGraph`,
  `matchingNumber_padBipartiteGraph`: padding an unbalanced bipartite graph `ιL ⊕ ιR` into a
  balanced bipartite graph `κ ⊕ κ` by adding isolated vertices without changing `ν(G)`.
- `IsExposed`, `IsExposedOn`, `IsMaxMatching`: exposed vertices and maximum matchings.
- `subgraphOfMatchOn`, `matchOnOfSubgraph`, `maxMatchedOn_univ_eq_two_mul_matchingNumber`,
  `isPerfectMatching_iff_matchingNumber_eq`: bridges between subgraph matchings and
  partial-involution matchings.
- `konig_theorem`, `konig_theorem_toNat`, `exists_minVertexCover_parts`: König's theorem and
  bipartite minimum vertex-cover decomposition.

## Source correspondence

Corresponds to `matching_v2.tex`, Section 2 (`\label{sec:graph}`)
and Section 3 (`\label{cond1}`), formalized under standard Lean axioms:
- Section 2, balanced bipartite setup and isolated-vertex padding: `IsBalancedBipartite`,
  `padBipartiteGraph`, `matchingNumber_padBipartiteGraph`.
- `\label{th:Konig}`: `konig_theorem`, `konig_theorem_toNat`.
- `\label{cond1}`: `exists_minVertexCover_parts`.
-/

public section

namespace Papers.arxiv_2604_20138

open Finset SimpleGraph

section BalancedBipartite

variable {ι ιL ιR κ : Type*}

/-- A simple graph on `ι ⊕ ι` is a **balanced bipartite graph** with left vertex set
`Set.range Sum.inl` and right vertex set `Set.range Sum.inr` if every edge joins a left vertex
`Sum.inl i` to a right vertex `Sum.inr j`. -/
def IsBalancedBipartite (G : SimpleGraph (ι ⊕ ι)) : Prop :=
  G.IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr)

lemma isBalancedBipartite_def (G : SimpleGraph (ι ⊕ ι)) :
    IsBalancedBipartite G ↔ G.IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr) := by
  rfl

/-- Logical characterization of `IsBalancedBipartite`: no edges within `Sum.inl` and no edges
within `Sum.inr`. -/
@[simp, grind =]
theorem isBalancedBipartite_iff {G : SimpleGraph (ι ⊕ ι)} :
    IsBalancedBipartite G ↔
      (∀ i j, ¬ G.Adj (Sum.inl i) (Sum.inl j)) ∧
        (∀ i j, ¬ G.Adj (Sum.inr i) (Sum.inr j)) := by
  rw [isBalancedBipartite_def]
  constructor
  · intro hG
    refine ⟨fun i j hadj ↦ ?_, fun i j hadj ↦ ?_⟩
    · rcases hG.mem_of_adj hadj with ⟨_, ⟨k, hk⟩⟩ | ⟨⟨k, hk⟩, _⟩ <;> cases hk
    · rcases hG.mem_of_adj hadj with ⟨⟨k, hk⟩, _⟩ | ⟨_, ⟨k, hk⟩⟩ <;> cases hk
  · rintro ⟨hL, hR⟩
    refine ⟨Set.disjoint_left.mpr (by rintro _ ⟨i, rfl⟩ ⟨j, h⟩; cases h), fun {u v} hadj ↦ ?_⟩
    cases u with
    | inl i =>
      cases v with
      | inl j => exact False.elim (hL i j hadj)
      | inr j => exact Or.inl ⟨⟨i, rfl⟩, ⟨j, rfl⟩⟩
    | inr i =>
      cases v with
      | inl j => exact Or.inr ⟨⟨i, rfl⟩, ⟨j, rfl⟩⟩
      | inr j => exact False.elim (hR i j hadj)

/-- Every balanced bipartite graph on `ι ⊕ ι` is bipartite (`G.IsBipartite`). -/
theorem IsBalancedBipartite.isBipartite {G : SimpleGraph (ι ⊕ ι)} (hG : IsBalancedBipartite G) :
    G.IsBipartite :=
  isBipartite_iff_exists_isBipartiteWith.mpr ⟨_, _, isBalancedBipartite_def G |>.mp hG⟩

/-- In a balanced bipartite graph on finite `ι`, the matching number satisfies
`G.matchingNumber ≤ Nat.card ι`. -/
theorem IsBalancedBipartite.matchingNumber_le [Finite ι] {G : SimpleGraph (ι ⊕ ι)}
    (_hG : IsBalancedBipartite G) : G.matchingNumber ≤ Nat.card ι := by
  have hle := G.matchingNumber_le_card_div_two
  rw [Nat.card_sum] at hle
  omega

/-- Balanced bipartite graph on `κ ⊕ κ` obtained from a bipartite graph `G` on `ιL ⊕ ιR` by
embedding `ιL ↪ κ` and `ιR ↪ κ` and adding isolated vertices for all remaining elements of
`κ`. -/
def padBipartiteGraph (G : SimpleGraph (ιL ⊕ ιR)) (embL : ιL ↪ κ) (embR : ιR ↪ κ) :
    SimpleGraph (κ ⊕ κ) where
  Adj u v :=
    match u, v with
    | Sum.inl x, Sum.inr y => ∃ i j, embL i = x ∧ embR j = y ∧ G.Adj (Sum.inl i) (Sum.inr j)
    | Sum.inr y, Sum.inl x => ∃ i j, embL i = x ∧ embR j = y ∧ G.Adj (Sum.inl i) (Sum.inr j)
    | Sum.inl _, Sum.inl _ => False
    | Sum.inr _, Sum.inr _ => False
  symm := ⟨fun u v h ↦ by cases u <;> cases v <;> exact h⟩
  loopless := ⟨fun u h ↦ by cases u <;> exact h⟩

@[simp, grind =]
lemma padBipartiteGraph_adj_inl_inr (G : SimpleGraph (ιL ⊕ ιR)) (embL : ιL ↪ κ)
    (embR : ιR ↪ κ) (x y : κ) :
    (padBipartiteGraph G embL embR).Adj (Sum.inl x) (Sum.inr y) ↔
      ∃ i j, embL i = x ∧ embR j = y ∧ G.Adj (Sum.inl i) (Sum.inr j) := by
  rfl

@[simp, grind =]
lemma padBipartiteGraph_adj_inr_inl (G : SimpleGraph (ιL ⊕ ιR)) (embL : ιL ↪ κ)
    (embR : ιR ↪ κ) (y x : κ) :
    (padBipartiteGraph G embL embR).Adj (Sum.inr y) (Sum.inl x) ↔
      ∃ i j, embL i = x ∧ embR j = y ∧ G.Adj (Sum.inl i) (Sum.inr j) := by
  rfl

@[simp]
lemma padBipartiteGraph_not_adj_inl_inl (G : SimpleGraph (ιL ⊕ ιR)) (embL : ιL ↪ κ)
    (embR : ιR ↪ κ) (x y : κ) :
    ¬ (padBipartiteGraph G embL embR).Adj (Sum.inl x) (Sum.inl y) := by
  exact id

@[simp]
lemma padBipartiteGraph_not_adj_inr_inr (G : SimpleGraph (ιL ⊕ ιR)) (embL : ιL ↪ κ)
    (embR : ιR ↪ κ) (x y : κ) :
    ¬ (padBipartiteGraph G embL embR).Adj (Sum.inr x) (Sum.inr y) := by
  exact id

/-- Padding any bipartite graph `G` with isolated vertices produces a balanced bipartite graph. -/
theorem isBalancedBipartite_padBipartiteGraph (G : SimpleGraph (ιL ⊕ ιR)) (embL : ιL ↪ κ)
    (embR : ιR ↪ κ) : IsBalancedBipartite (padBipartiteGraph G embL embR) :=
  isBalancedBipartite_iff.mpr ⟨fun _ _ ↦ padBipartiteGraph_not_adj_inl_inl G embL embR _ _,
    fun _ _ ↦ padBipartiteGraph_not_adj_inr_inr G embL embR _ _⟩

/-- Adding isolated vertices to balance a finite bipartite graph `G` on `ιL ⊕ ιR` into `κ ⊕ κ`
preserves the matching number `G.matchingNumber`. -/
theorem matchingNumber_padBipartiteGraph [Finite ιL] [Finite ιR] [Finite κ]
    {G : SimpleGraph (ιL ⊕ ιR)}
    (hG : G.IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr))
    (embL : ιL ↪ κ) (embR : ιR ↪ κ) :
    (padBipartiteGraph G embL embR).matchingNumber = G.matchingNumber := by
  let P := padBipartiteGraph G embL embR
  apply le_antisymm
  · have hsupp : P.induce P.support ⊑ G := by
      have hmem : ∀ w : P.support, ∃ v : ιL ⊕ ιR, Sum.map embL embR v = w.1 := by
        rintro ⟨w, u, hadj⟩
        cases w with
        | inl x =>
          cases u with
          | inl _ => exact False.elim hadj
          | inr y =>
            obtain ⟨i, _, rfl, _, _⟩ := hadj
            exact ⟨Sum.inl i, rfl⟩
        | inr y =>
          cases u with
          | inl x =>
            obtain ⟨_, j, _, rfl, _⟩ := hadj
            exact ⟨Sum.inr j, rfl⟩
          | inr _ => exact False.elim hadj
      refine ⟨⟨⟨fun w ↦ (hmem w).choose, fun {w₁ w₂} hadj ↦ ?_⟩, fun w₁ w₂ heq ↦ ?_⟩⟩
      · have h1 := (hmem w₁).choose_spec
        have h2 := (hmem w₂).choose_spec
        change P.Adj w₁.1 w₂.1 at hadj
        rw [← h1, ← h2] at hadj
        cases hv₁ : (hmem w₁).choose <;> cases hv₂ : (hmem w₂).choose
        · rw [hv₁, hv₂] at hadj; exact False.elim hadj
        · rw [hv₁, hv₂] at hadj
          obtain ⟨i, j, hi, hj, hadjG⟩ := hadj
          cases embL.injective hi; cases embR.injective hj
          exact hadjG
        · rw [hv₁, hv₂] at hadj
          obtain ⟨i, j, hi, hj, hadjG⟩ := hadj
          cases embL.injective hi; cases embR.injective hj
          exact hadjG.symm
        · rw [hv₁, hv₂] at hadj; exact False.elim hadj
      · apply Subtype.ext
        change (hmem w₁).choose = (hmem w₂).choose at heq
        have h1 := (hmem w₁).choose_spec
        have h2 := (hmem w₂).choose_spec
        rw [← h1, ← h2, heq]
    rw [← P.matchingNumber_induce_support]
    exact matchingNumber_isContained hsupp
  · have hcont : G ⊑ P := by
      refine ⟨⟨⟨Sum.map embL embR, fun {u v} hadj ↦ ?_⟩, embL.injective.sumMap embR.injective⟩⟩
      rcases hG.mem_of_adj hadj with ⟨⟨i, hi⟩, ⟨j, hj⟩⟩ | ⟨⟨j, hj⟩, ⟨i, hi⟩⟩
      · subst hi; subst hj; exact ⟨i, j, rfl, rfl, hadj⟩
      · subst hj; subst hi; exact ⟨i, j, rfl, rfl, hadj.symm⟩
    exact matchingNumber_isContained hcont

end BalancedBipartite

section MatchingsAndSubgraphs

variable {V : Type*}

/-- A vertex `v` is **exposed** (unmatched) with respect to a subgraph `M` if no edge of `M` is
incident to `v`. -/
def IsExposed {G : SimpleGraph V} (M : G.Subgraph) (v : V) : Prop :=
  v ∉ M.support

@[simp, grind =]
lemma isExposed_iff {G : SimpleGraph V} {M : G.Subgraph} {v : V} :
    IsExposed M v ↔ v ∉ M.support := by
  rfl

/-- For any matching subgraph `M`, its vertex set equals its edge support (`M.support = M.verts`),
so `IsExposed M v ↔ v ∉ M.verts`. -/
theorem isExposed_iff_notMem_verts {G : SimpleGraph V} {M : G.Subgraph} (hM : M.IsMatching)
    {v : V} : IsExposed M v ↔ v ∉ M.verts := by
  rw [isExposed_iff, Subgraph.mem_support]
  refine not_congr ⟨fun ⟨w, hw⟩ ↦ M.edge_vert hw, fun hv ↦ ?_⟩
  obtain ⟨w, hw, _⟩ := hM hv
  exact ⟨w, hw⟩

/-- A vertex `v` is **exposed** with respect to a partial-involution matching `m : V → Option V`
if `m v = none`. -/
def IsExposedOn (m : V → Option V) (v : V) : Prop :=
  m v = none

@[simp, grind =]
lemma isExposedOn_iff {m : V → Option V} {v : V} :
    IsExposedOn m v ↔ m v = none := by
  rfl

/-- A matching subgraph `M` of a finite simple graph `G` is a **maximum matching** if
`M.IsMatching` and its edge count attains `G.matchingNumber`. -/
def IsMaxMatching (G : SimpleGraph V) (M : G.Subgraph) : Prop :=
  M.IsMatching ∧ M.coe.edgeSet.ncard = G.matchingNumber

@[simp, grind =]
lemma isMaxMatching_iff {G : SimpleGraph V} {M : G.Subgraph} :
    IsMaxMatching G M ↔ M.IsMatching ∧ M.coe.edgeSet.ncard = G.matchingNumber := by
  rfl

/-- Subgraph induced by a partial-involution matching `m : V → Option V`. -/
def subgraphOfMatchOn {G : SimpleGraph V} (m : V → Option V)
    (hm : ∀ u v, m u = some v → G.Adj u v) (hsym : ∀ u v, m u = some v → m v = some u) :
    G.Subgraph where
  verts := {v | (m v).isSome}
  Adj u v := m u = some v
  adj_sub hadj := hm _ _ hadj
  edge_vert hadj := by simp [hadj]
  symm := ⟨fun _ _ hadj ↦ hsym _ _ hadj⟩

@[simp]
lemma mem_verts_subgraphOfMatchOn {G : SimpleGraph V} (m : V → Option V)
    (hm : ∀ u v, m u = some v → G.Adj u v) (hsym : ∀ u v, m u = some v → m v = some u) (v : V) :
    v ∈ (subgraphOfMatchOn m hm hsym).verts ↔ (m v).isSome := by
  rfl

@[simp]
lemma adj_subgraphOfMatchOn {G : SimpleGraph V} (m : V → Option V)
    (hm : ∀ u v, m u = some v → G.Adj u v) (hsym : ∀ u v, m u = some v → m v = some u) (u v : V) :
    (subgraphOfMatchOn m hm hsym).Adj u v ↔ m u = some v := by
  rfl

/-- `subgraphOfMatchOn` is always a matching in the sense of `SimpleGraph.Subgraph.IsMatching`. -/
theorem isMatching_subgraphOfMatchOn {G : SimpleGraph V} (m : V → Option V)
    (hm : ∀ u v, m u = some v → G.Adj u v) (hsym : ∀ u v, m u = some v → m v = some u) :
    (subgraphOfMatchOn m hm hsym).IsMatching := by
  intro v hv
  rw [mem_verts_subgraphOfMatchOn] at hv
  obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp hv
  exact ⟨w, hw, fun w' hw' ↦ Option.some.inj ((Eq.symm hw').trans hw)⟩

/-- Partial-involution matching extracted from any `SimpleGraph.Subgraph.IsMatching`. -/
noncomputable def matchOnOfSubgraph {G : SimpleGraph V} {M : G.Subgraph} (hM : M.IsMatching) :
    V → Option V := by
  classical
  exact fun v ↦ if hv : v ∈ M.verts then some (hM hv).choose else none

@[simp]
lemma matchOnOfSubgraph_eq_none_iff {G : SimpleGraph V} {M : G.Subgraph} (hM : M.IsMatching)
    {v : V} : matchOnOfSubgraph hM v = none ↔ v ∉ M.verts := by
  classical
  simp only [matchOnOfSubgraph]
  split_ifs with hv <;> simp [hv]

@[simp]
lemma matchOnOfSubgraph_eq_some_iff {G : SimpleGraph V} {M : G.Subgraph} (hM : M.IsMatching)
    {u v : V} : matchOnOfSubgraph hM u = some v ↔ M.Adj u v := by
  classical
  simp only [matchOnOfSubgraph]
  split_ifs with hu
  · simp only [Option.some.injEq]
    exact ⟨fun h ↦ h ▸ (hM hu).choose_spec.1, fun hadj ↦ ((hM hu).choose_spec.2 v hadj).symm⟩
  · simp only [false_iff]
    exact fun hadj ↦ hu (M.edge_vert hadj)

/-- For any `M.IsMatching`, `matchOnOfSubgraph hM` satisfies `G.IsMatchOn Finset.univ`. -/
theorem isMatchOn_matchOnOfSubgraph [Fintype V] {G : SimpleGraph V} {M : G.Subgraph}
    (hM : M.IsMatching) :
    G.IsMatchOn Finset.univ (matchOnOfSubgraph hM) := by
  rw [isMatchOn_def]
  refine ⟨fun u v huv ↦ ?_, fun u v huv ↦ ?_⟩
  · rw [matchOnOfSubgraph_eq_some_iff] at huv
    exact ⟨Finset.mem_univ _, Finset.mem_univ _, huv.adj_sub⟩
  · rw [matchOnOfSubgraph_eq_some_iff] at huv ⊢
    exact huv.symm

/-- The number of vertices matched by `matchOnOfSubgraph hM` equals `2 * M.coe.edgeSet.ncard`. -/
theorem matchedOn_matchOnOfSubgraph [Fintype V] {G : SimpleGraph V} {M : G.Subgraph}
    (hM : M.IsMatching) :
    matchedOn Finset.univ (matchOnOfSubgraph hM) = 2 * M.coe.edgeSet.ncard := by
  classical
  have hfilter : (Finset.univ.filter fun v ↦ (matchOnOfSubgraph hM v).isSome) =
      M.verts.toFinset := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_toFinset,
      Option.isSome_iff_ne_none, ne_eq, matchOnOfSubgraph_eq_none_iff, Classical.not_not]
  rw [matchedOn_def, hfilter, ← Set.ncard_coe_finset, Set.coe_toFinset]
  have hedges : M.coe.edgeSet.ncard = M.coe.edgeFinset.card := by
    rw [← Set.ncard_coe_finset]
    congr 1
    ext e
    simp
  rw [hedges]
  have hsum : ∑ _v : M.verts, 1 = 2 * M.coe.edgeFinset.card := by
    rw [← M.coe.sum_degrees_eq_twice_card_edges]
    refine Finset.sum_congr rfl fun v _ ↦ Eq.symm ?_
    have hdeg1 : @SimpleGraph.degree _ M.coe v (Subgraph.coeFiniteAt v) = 1 := by
      rw [SimpleGraph.degree_eq_one_iff_existsUnique_adj]
      obtain ⟨w, hw, huniq⟩ := hM v.2
      exact ⟨⟨w, M.edge_vert hw.symm⟩, hw, fun y hy ↦ Subtype.ext (huniq y.1 hy)⟩
    convert hdeg1
  simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one] at hsum
  rw [Set.ncard_eq_toFinset_card', Set.toFinset_card]
  exact hsum

/-- Twice the matching number `G.matchingNumber` equals `G.maxMatchedOn Finset.univ`. -/
theorem maxMatchedOn_univ_eq_two_mul_matchingNumber [Fintype V] (G : SimpleGraph V) :
    G.maxMatchedOn Finset.univ = 2 * G.matchingNumber := by
  classical
  apply le_antisymm
  · obtain ⟨m, hm, hmax⟩ := G.exists_isMatchOn_maxMatchedOn Finset.univ
    rw [← hmax]
    rw [isMatchOn_def] at hm
    let M := subgraphOfMatchOn m (fun u v h ↦ (hm.1 u v h).2.2) hm.2
    have hM : M.IsMatching := isMatching_subgraphOfMatchOn m _ hm.2
    have hle := hM.ncard_coe_edgeSet_le_matchingNumber
    have hverts : M.verts.ncard = matchedOn Finset.univ m := by
      have h1 : M.verts.ncard = M.verts.toFinset.card := by
        rw [← Set.ncard_coe_finset, Set.coe_toFinset]
      rw [h1, matchedOn_def]
      congr 1
      ext v
      simp [M, Set.mem_toFinset, mem_verts_subgraphOfMatchOn]
    have hverts2 : M.verts.ncard = 2 * M.coe.edgeSet.ncard := by
      have hcard := matchedOn_matchOnOfSubgraph hM
      have hsame : matchedOn Finset.univ (matchOnOfSubgraph hM) = M.verts.ncard := by
        have h1 : M.verts.ncard = M.verts.toFinset.card := by
          rw [← Set.ncard_coe_finset, Set.coe_toFinset]
        rw [h1, matchedOn_def]
        congr 1
        ext v
        simp [Option.isSome_iff_ne_none]
      omega
    omega
  · obtain ⟨M, hM, _, hcard⟩ :=
      cliqueUnion_two_isContained_iff_exists_isMatching.mp
        (cliqueUnion_two_isContained_matchingNumber G)
    have hm := isMatchOn_matchOnOfSubgraph hM
    have hle := matchedOn_le_maxMatchedOn hm
    rw [matchedOn_matchOnOfSubgraph hM, hcard] at hle
    exact hle

/-- On a bipartite vertex sum `ι ⊕ ι` over finite `ι`, `G.matchingNumber = Fintype.card ι` if and
only if `G` admits a perfect matching. -/
theorem isPerfectMatching_iff_matchingNumber_eq {ι : Type*} [Fintype ι]
    {G : SimpleGraph (ι ⊕ ι)} :
    (∃ M : G.Subgraph, M.IsPerfectMatching) ↔ G.matchingNumber = Fintype.card ι := by
  classical
  constructor
  · rintro ⟨M, hM, hspan⟩
    have hm := matchedOn_matchOnOfSubgraph hM
    have huniv : matchedOn Finset.univ (matchOnOfSubgraph hM) = 2 * Fintype.card ι := by
      have hfilt :
          (Finset.univ.filter fun v ↦ (matchOnOfSubgraph hM v).isSome) = Finset.univ := by
        ext v
        simp [Option.isSome_iff_ne_none, hspan v]
      rw [matchedOn_def, hfilt, Finset.card_univ, Fintype.card_sum]
      omega
    have hle : M.coe.edgeSet.ncard ≤ G.matchingNumber :=
      Subgraph.IsMatching.ncard_coe_edgeSet_le_matchingNumber hM
    have hle2 := G.matchingNumber_le_card_div_two
    rw [Nat.card_eq_fintype_card, Fintype.card_sum] at hle2
    omega
  · intro hnu
    obtain ⟨M, hM, _, hcard⟩ :=
      cliqueUnion_two_isContained_iff_exists_isMatching.mp
        (cliqueUnion_two_isContained_matchingNumber G)
    rw [hnu] at hcard
    refine ⟨M, hM, fun v ↦ ?_⟩
    by_contra hv
    have hm := matchedOn_matchOnOfSubgraph hM
    rw [hcard] at hm
    have hsub : (Finset.univ.filter fun x ↦ (matchOnOfSubgraph hM x).isSome) ⊆
        Finset.univ.erase v := by
      intro x hx
      rw [Finset.mem_erase]
      refine ⟨?_, Finset.mem_univ _⟩
      rintro rfl
      simp [Option.isSome_iff_ne_none, hv] at hx
    have hle := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, Fintype.card_sum] at hle
    rw [matchedOn_def] at hm
    have hpos : 0 < Fintype.card ι := Fintype.card_pos_iff.mpr
      ⟨by cases v with | inl i => exact i | inr i => exact i⟩
    omega

end MatchingsAndSubgraphs

section KonigSection

variable {V : Type*}

/-- **König's theorem**: For any finite bipartite simple graph `G`, the maximum matching
cardinality `(G.matchingNumber : ℕ∞)` equals the minimum vertex cover cardinality
`G.vertexCoverNum`. -/
theorem konig_theorem [Finite V] {G : SimpleGraph V} (hG : G.IsBipartite) :
    (G.matchingNumber : ℕ∞) = G.vertexCoverNum :=
  hG.matchingNumber_eq_vertexCoverNum

/-- Natural-number formulation of König's theorem: for any finite bipartite simple graph `G`,
`G.matchingNumber = G.vertexCoverNum.toNat`. -/
theorem konig_theorem_toNat [Finite V] {G : SimpleGraph V} (hG : G.IsBipartite) :
    G.matchingNumber = G.vertexCoverNum.toNat := by
  have h := congrArg ENat.toNat (konig_theorem hG)
  simpa using h

/-- **Bipartite minimum vertex cover decomposition**: in a balanced bipartite graph on finite
`ι`, there exist subsets `C_L ⊆ L` and `C_R ⊆ R` forming a minimum vertex cover with
`C_L.card + C_R.card = G.matchingNumber` and `C_L.card + C_R.card ≤ Fintype.card ι`. -/
theorem exists_minVertexCover_parts {ι : Type*} [Fintype ι] [DecidableEq ι]
    {G : SimpleGraph (ι ⊕ ι)} (hG : IsBalancedBipartite G) :
    ∃ (C_L C_R : Finset ι),
      G.IsVertexCover (((C_L.image Sum.inl ∪ C_R.image Sum.inr : Finset (ι ⊕ ι)) :
        Set (ι ⊕ ι))) ∧
      C_L.card + C_R.card = G.matchingNumber ∧
      C_L.card + C_R.card ≤ Fintype.card ι := by
  obtain ⟨C, hCenc, hCcov⟩ := G.vertexCoverNum_exists
  let C_L : Finset ι :=
    @Finset.filter ι (fun i ↦ Sum.inl i ∈ C) (Classical.decPred _) Finset.univ
  let C_R : Finset ι :=
    @Finset.filter ι (fun j ↦ Sum.inr j ∈ C) (Classical.decPred _) Finset.univ
  have hC_eq : ((C_L.image Sum.inl ∪ C_R.image Sum.inr : Finset (ι ⊕ ι)) : Set (ι ⊕ ι)) = C := by
    ext v
    cases v with
    | inl i => simp [C_L]
    | inr j => simp [C_R]
  have hdisj : Disjoint (C_L.image Sum.inl) (C_R.image Sum.inr) := by
    rw [Finset.disjoint_left]
    intro x hxL hxR
    rcases Finset.mem_image.mp hxL with ⟨i, _, rfl⟩
    rcases Finset.mem_image.mp hxR with ⟨j, _, h⟩
    cases h
  have hcard : C_L.card + C_R.card = G.matchingNumber := by
    have hinjL : Function.Injective (Sum.inl : ι → ι ⊕ ι) := Sum.inl_injective
    have hinjR : Function.Injective (Sum.inr : ι → ι ⊕ ι) := Sum.inr_injective
    have h1 : (C_L.image Sum.inl ∪ C_R.image Sum.inr).card = C_L.card + C_R.card := by
      rw [Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective _ hinjL,
        Finset.card_image_of_injective _ hinjR]
    have h2 : (((C_L.image Sum.inl ∪ C_R.image Sum.inr).card : ℕ) : ℕ∞) =
        (G.matchingNumber : ℕ∞) := by
      rw [← Set.encard_coe_eq_coe_finsetCard, hC_eq, hCenc, konig_theorem hG.isBipartite]
    rw [Nat.cast_inj] at h2
    omega
  refine ⟨C_L, C_R, hC_eq.symm ▸ hCcov, hcard, ?_⟩
  have hle := G.maxMatchedOn_le_card (Finset.univ : Finset (ι ⊕ ι))
  rw [maxMatchedOn_univ_eq_two_mul_matchingNumber, Finset.card_univ, Fintype.card_sum] at hle
  omega

end KonigSection

end Papers.arxiv_2604_20138
