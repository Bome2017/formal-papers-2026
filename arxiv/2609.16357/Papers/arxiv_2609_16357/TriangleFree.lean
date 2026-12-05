module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Abel Cabrera-Martínez, José Luis
López-Carmona, Ismael Rios-Villamar, and Alejandro Serrano-Díaz, "Independent domination in
central graphs", arXiv:2609.16357 (v1), https://arxiv.org/abs/2609.16357v1. Original paper
copyright (c) 2026 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Papers.arxiv_2609_16357.CliqueFormula

import PaperLib.Combinatorics.ExtremalGraphTheory.MaximalIndepCount

/-!
# Triangle-Free Formula and Order-Size Extremals for Central Graphs

Closed formulas and tight extremal characterizations for the independent domination number
$i(\mathtt{C}(G))$ of central graphs, formalizing the triangle-free formula, special-family
evaluations, and order-size bounds and equality characterizations of Abel Cabrera-Martínez,
José Luis López-Carmona, Ismael Rios-Villamar, and Alejandro Serrano-Díaz, *Independent domination
in central graphs* (`arXiv:2609.16357v1`).

Specifically, this module establishes:
* the exact triangle-free formula
  $i(\mathtt{C}(G)) = |E(G)| + 3 - \max \{|N_G(u)| + |N_G(v)| : uv \in E(G)\}$ for every finite
  connected triangle-free graph $G$ of size at least $2$, in both neighborhood-cardinality and
  vertex-degree forms;
* closed-form evaluations of $i(\mathtt{C}(G))$ for stars $K_{1, n - 1}$, paths $P_n$ ($n \ge 4$),
  cycles $C_n$ ($n \ge 3$), and complete bipartite graphs $K_{r, n - r}$ ($n \ge 4$,
  $1 \le r \le n - 1$);
* the order-size sandwich $1 + \lceil |E(G)| / |V(G)| \rceil \le i(\mathtt{C}(G)) \le |E(G)|$ for
  every finite connected graph $G$ of order at least $3$;
* the characterization $i(\mathtt{C}(G)) = 2$ if and only if $G$ is isomorphic to $C_3$, equal to a
  star graph (equivalently isomorphic to $K_{1, n - 1}$), or a double star;
* the characterization $i(\mathtt{C}(G)) = |E(G)|$ if and only if $G$ is isomorphic to $P_3$.

## Main declarations

* **Order-size bounds**: `SimpleGraph.one_add_ceil_div_le_indepDominationNumber_centralGraph`,
  `SimpleGraph.indepDominationNumber_centralGraph_order_size_bounds`,
  `SimpleGraph.indepDominationNumber_centralGraph_order_size_bounds_real`.
* **Star evaluation and bipartite equivalence**:
  `SimpleGraph.indepDominationNumber_centralGraph_starGraph`,
  `SimpleGraph.exists_eq_starGraph_iff_nonempty_iso_completeBipartiteGraph`.
* **Triangle-free formula**: `SimpleGraph.indepDominationNumber_centralGraph_of_cliqueFree_three`,
  `SimpleGraph.indepDominationNumber_centralGraph_of_cliqueFree_three_degree`.
* **Paths, cycles, and complete bipartite graphs**:
  `SimpleGraph.indepDominationNumber_centralGraph_pathGraph`,
  `SimpleGraph.indepDominationNumber_centralGraph_cycleGraph_three`,
  `SimpleGraph.indepDominationNumber_centralGraph_cycleGraph`,
  `SimpleGraph.indepDominationNumber_centralGraph_cycleGraph_eq_pathGraph_add_one`,
  `SimpleGraph.indepDominationNumber_centralGraph_completeBipartiteGraph`,
  `SimpleGraph.indepDominationNumber_centralGraph_completeBipartiteGraph_int`.
* **Extremal characterizations**:
  `SimpleGraph.indepDominationNumber_centralGraph_eq_two_iff`,
  `SimpleGraph.indepDominationNumber_centralGraph_eq_ncard_edgeSet_iff`.

## Source correspondence

Anchored to `IndDomCentral_Article_.tex`:
* `\label{theo-triangle-free}`:
  `SimpleGraph.indepDominationNumber_centralGraph_starGraph`,
  `SimpleGraph.indepDominationNumber_centralGraph_of_cliqueFree_three`,
  `SimpleGraph.indepDominationNumber_centralGraph_of_cliqueFree_three_degree`.
* `\label{cor-Cn}`, `\label{cor-2}`:
  `SimpleGraph.indepDominationNumber_centralGraph_pathGraph`,
  `SimpleGraph.indepDominationNumber_centralGraph_cycleGraph_three`,
  `SimpleGraph.indepDominationNumber_centralGraph_cycleGraph`,
  `SimpleGraph.indepDominationNumber_centralGraph_cycleGraph_eq_pathGraph_add_one`.
* `\label{cor-Cn}`, `\label{cor-3}`:
  `SimpleGraph.indepDominationNumber_centralGraph_completeBipartiteGraph`,
  `SimpleGraph.indepDominationNumber_centralGraph_completeBipartiteGraph_int`.
* `\label{theo-1}`:
  `SimpleGraph.one_add_ceil_div_le_indepDominationNumber_centralGraph`,
  `SimpleGraph.indepDominationNumber_centralGraph_order_size_bounds`,
  `SimpleGraph.indepDominationNumber_centralGraph_order_size_bounds_real`.
* `\label{theo-2}`:
  `SimpleGraph.exists_eq_starGraph_iff_nonempty_iso_completeBipartiteGraph`,
  `SimpleGraph.indepDominationNumber_centralGraph_eq_two_iff`.
* `\label{theo-3}`:
  `SimpleGraph.indepDominationNumber_centralGraph_eq_ncard_edgeSet_iff`.
-/

@[expose] public section

open Finset SimpleGraph

namespace Papers.arxiv_2609_16357

/-! ### 1. Order-Size Bounds on $i(\mathtt{C}(G))$ -/

section OrderSizeBounds

variable {V : Type*}

private lemma ncard_edgeSet_le_sub_one_mul [Fintype V] (G : SimpleGraph V)
    (hconn : G.Connected) (hn : 3 ≤ Fintype.card V) :
    G.edgeSet.ncard ≤ ((centralGraph G).indepDominationNumber - 1) * Fintype.card V ∧
      1 ≤ (centralGraph G).indepDominationNumber := by
  classical
  let _ : Nonempty (V ⊕ G.edgeSet) := (Connected.centralGraph hconn).nonempty
  have hi : 1 ≤ (centralGraph G).indepDominationNumber :=
    (centralGraph G).one_le_indepDominationNumber_of_nonempty
  have hberge := (centralGraph G).card_le_indepDominationNumber_mul_one_add_maxDegree
  rw [card_centralGraph_verts G, maxDegree_centralGraph G hn] at hberge
  have hedge : G.edgeSet.ncard = #G.edgeFinset := by
    rw [← G.coe_edgeFinset, Set.ncard_coe_finset]
  have h1 : 1 + (Fintype.card V - 1) = Fintype.card V := by omega
  rw [h1, ← hedge] at hberge
  have hmul : ((centralGraph G).indepDominationNumber - 1 + 1) * Fintype.card V =
      (centralGraph G).indepDominationNumber * Fintype.card V := by
    rw [Nat.sub_add_cancel hi]
  rw [Nat.add_one_mul] at hmul
  exact ⟨by omega, hi⟩

/-- For every finite connected graph `G` of order at least `3`, the independent domination number
of `centralGraph G` is at least `1 + ⌈|E(G)| / |V(G)|⌉₊`. -/
theorem one_add_ceil_div_le_indepDominationNumber_centralGraph [Fintype V]
    (G : SimpleGraph V) (hconn : G.Connected) (hn : 3 ≤ Fintype.card V) :
    1 + ⌈(G.edgeSet.ncard : ℚ) / (Fintype.card V : ℚ)⌉₊ ≤
      (centralGraph G).indepDominationNumber := by
  obtain ⟨hm, hi⟩ := ncard_edgeSet_le_sub_one_mul G hconn hn
  have hpos : (0 : ℚ) < Fintype.card V := by positivity
  have hceil : ⌈(G.edgeSet.ncard : ℚ) / (Fintype.card V : ℚ)⌉₊ ≤
      (centralGraph G).indepDominationNumber - 1 := by
    rw [Nat.ceil_le, div_le_iff₀ hpos]
    exact_mod_cast hm
  omega

/-- Tight order-size bounds on the independent domination number of `centralGraph G` (`ℚ` ceiling
form): for every finite connected graph `G` of order at least `3`,
`1 + ⌈|E(G)| / |V(G)|⌉₊ ≤ i(C(G)) ≤ |E(G)|`. -/
theorem indepDominationNumber_centralGraph_order_size_bounds [Fintype V]
    (G : SimpleGraph V) (hconn : G.Connected) (hn : 3 ≤ Fintype.card V) :
    1 + ⌈(G.edgeSet.ncard : ℚ) / (Fintype.card V : ℚ)⌉₊ ≤
        (centralGraph G).indepDominationNumber ∧
      (centralGraph G).indepDominationNumber ≤ G.edgeSet.ncard :=
  ⟨one_add_ceil_div_le_indepDominationNumber_centralGraph G hconn hn,
    indepDominationNumber_centralGraph_le_ncard_edgeSet hconn (by omega)⟩

/-- Tight order-size bounds on the independent domination number of `centralGraph G` (`ℝ` ceiling
form): for every finite connected graph `G` of order at least `3`,
`1 + ⌈|E(G)| / |V(G)|⌉₊ ≤ i(C(G)) ≤ |E(G)|`. -/
theorem indepDominationNumber_centralGraph_order_size_bounds_real [Fintype V]
    (G : SimpleGraph V) (hconn : G.Connected) (hn : 3 ≤ Fintype.card V) :
    1 + ⌈(G.edgeSet.ncard : ℝ) / (Fintype.card V : ℝ)⌉₊ ≤
        (centralGraph G).indepDominationNumber ∧
      (centralGraph G).indepDominationNumber ≤ G.edgeSet.ncard := by
  refine ⟨?_, indepDominationNumber_centralGraph_le_ncard_edgeSet hconn (by omega)⟩
  obtain ⟨hm, hi⟩ := ncard_edgeSet_le_sub_one_mul G hconn hn
  have hpos : (0 : ℝ) < Fintype.card V := by positivity
  have hceil : ⌈(G.edgeSet.ncard : ℝ) / (Fintype.card V : ℝ)⌉₊ ≤
      (centralGraph G).indepDominationNumber - 1 := by
    rw [Nat.ceil_le, div_le_iff₀ hpos]
    exact_mod_cast hm
  omega

private lemma two_le_indepDominationNumber_centralGraph [Fintype V]
    {G : SimpleGraph V} (hconn : G.Connected) (hn : 3 ≤ Fintype.card V) :
    2 ≤ (centralGraph G).indepDominationNumber := by
  have hcard_le := hconn.card_vert_le_card_edgeSet_add_one
  rw [Nat.card_eq_fintype_card, Nat.card_coe_set_eq] at hcard_le
  have hm_pos : 0 < G.edgeSet.ncard := by omega
  have hdiv_pos : (0 : ℚ) < (G.edgeSet.ncard : ℚ) / (Fintype.card V : ℚ) := by positivity
  have hceil_pos : 1 ≤ ⌈(G.edgeSet.ncard : ℚ) / (Fintype.card V : ℚ)⌉₊ :=
    Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr hdiv_pos).ne'
  have hlb := one_add_ceil_div_le_indepDominationNumber_centralGraph G hconn hn
  omega

end OrderSizeBounds

/-! ### 2. Star Graph Evaluation and Complete Bipartite Characterization -/

section StarGraph

variable {V : Type*}

/-- For every finite vertex type `V` with `3 ≤ Fintype.card V` and center `r : V`, the central
graph of `starGraph r` has independent domination number `2`. -/
theorem indepDominationNumber_centralGraph_starGraph [Fintype V]
    (hn : 3 ≤ Fintype.card V) (r : V) :
    (centralGraph (starGraph r)).indepDominationNumber = 2 := by
  classical
  apply le_antisymm
  · have hcl : (starGraph r).IsClique (({r} : Finset V) : Set V) := by
      rw [coe_singleton]
      exact Set.pairwise_singleton r _
    have hle :=
      indepDominationNumber_centralGraph_le_of_nonempty_isClique (singleton_nonempty r) hcl
    have hind : (((starGraph r).induce (({r} : Finset V) : Set V)ᶜ).edgeSet) = ∅ := by
      rw [Set.eq_empty_iff_forall_notMem]
      intro e he
      induction e using Sym2.ind with | _ a b =>
        have hab : (starGraph r).Adj a.1 b.1 := he
        have ha : a.1 ≠ r := by simpa using a.2
        have hb : b.1 ≠ r := by simpa using b.2
        rcases (starGraph_adj.mp hab).2 with har | hbr
        · exact ha har
        · exact hb hbr
    have hpriv := privateNeighborIndicator_le_one (starGraph r) ({r} : Finset V)
    rw [card_singleton, hind, Set.ncard_empty] at hle
    omega
  · exact two_le_indepDominationNumber_centralGraph (connected_starGraph r) hn

/-- On any finite vertex type `V`, `G` is equal to `starGraph r` for some center `r : V`
if and only if `G` is isomorphic to the complete bipartite graph
`completeBipartiteGraph (Fin 1) (Fin (Fintype.card V - 1))`. -/
theorem exists_eq_starGraph_iff_nonempty_iso_completeBipartiteGraph [Fintype V]
    (G : SimpleGraph V) :
    (∃ r : V, G = starGraph r) ↔
      Nonempty (G ≃g completeBipartiteGraph (Fin 1) (Fin (Fintype.card V - 1))) := by
  classical
  constructor
  · rintro ⟨r, rfl⟩
    let U : Set V := ({r} : Set V)ᶜ
    have hcardU : Fintype.card U = Fintype.card V - 1 := by
      rw [Fintype.card_of_subtype ({r} : Finset V)ᶜ (fun x ↦ by simp [U]),
        card_compl, card_singleton]
    let eU : U ≃ Fin (Fintype.card V - 1) :=
      (Fintype.equivFin U).trans (finCongr hcardU)
    refine ⟨{
      toFun := fun v ↦ if hv : v = r then Sum.inl 0 else Sum.inr (eU ⟨v, hv⟩)
      invFun := fun s ↦ match s with
        | Sum.inl _ => r
        | Sum.inr j => (eU.symm j).1
      left_inv := fun v ↦ by
        by_cases hv : v = r <;> simp [hv]
      right_inv := fun s ↦ by
        rcases s with i | j
        · simp [Subsingleton.elim i 0]
        · have hw : (eU.symm j).1 ≠ r := (eU.symm j).2
          simp only [hw, ↓reduceDIte, Sum.inr.injEq]
          exact eU.apply_symm_apply j
      map_rel_iff' := fun {x y} ↦ by
        by_cases hx : x = r <;> by_cases hy : y = r <;>
          simp [hx, hy, Ne.symm, starGraph_adj]
    }⟩
  · rintro ⟨e⟩
    let c : V := e.symm (Sum.inl 0)
    refine ⟨c, ?_⟩
    have hleft : ∀ v : V, (e v).isLeft = true ↔ v = c := fun v ↦ by
      rcases h : e v with i | j
      · have hi : i = 0 := Subsingleton.elim i 0
        rw [hi] at h
        exact iff_of_true rfl (e.toEquiv.eq_symm_apply.mpr h)
      · refine iff_of_false (by simp) fun hv ↦ ?_
        rw [hv, e.apply_symm_apply] at h
        exact Sum.inl_ne_inr h
    have hright : ∀ v : V, (e v).isRight = true ↔ v ≠ c := fun v ↦ by
      rcases h : e v with i | j
      · have hi : i = 0 := Subsingleton.elim i 0
        rw [hi] at h
        exact iff_of_false (by simp) (not_not.mpr (e.toEquiv.eq_symm_apply.mpr h))
      · refine iff_of_true rfl fun hv ↦ ?_
        rw [hv, e.apply_symm_apply] at h
        exact Sum.inl_ne_inr h
    ext x y
    rw [← e.map_adj_iff, completeBipartiteGraph_adj, starGraph_adj, hleft, hleft, hright, hright]
    by_cases hx : x = c <;> by_cases hy : y = c <;> simp [hx, hy, Ne.symm]

end StarGraph

/-! ### 3. Closed Formula for Triangle-Free Graphs -/

section TriangleFreeFormula

variable {V : Type*}

private lemma three_le_card_of_two_le_ncard_edgeSet [Fintype V] {G : SimpleGraph V}
    (hm : 2 ≤ G.edgeSet.ncard) : 3 ≤ Fintype.card V := by
  classical
  have hedge : G.edgeSet.ncard = #G.edgeFinset := by
    rw [← G.coe_edgeFinset, Set.ncard_coe_finset]
  have hsum := G.sum_degrees_eq_twice_card_edges
  have hdeg_le : ∀ v : V, G.degree v ≤ Fintype.card V - 1 := fun v ↦
    Nat.le_sub_one_of_lt (G.degree_lt_card_verts v)
  have htot : ∑ v : V, G.degree v ≤ Fintype.card V * (Fintype.card V - 1) := by
    calc
      ∑ v : V, G.degree v ≤ ∑ _v : V, (Fintype.card V - 1) := sum_le_sum fun v _ ↦ hdeg_le v
      _ = Fintype.card V * (Fintype.card V - 1) := by rw [sum_const, card_univ, smul_eq_mul]
  have h4 : 4 ≤ Fintype.card V * (Fintype.card V - 1) := by omega
  by_contra! hlt
  rcases (by omega : Fintype.card V = 0 ∨ Fintype.card V = 1 ∨ Fintype.card V = 2) with
    h | h | h <;> simp [h] at h4

private lemma card_le_two_of_cliqueFree_three {G : SimpleGraph V}
    (htf : G.CliqueFree 3) {S : Finset V} (hS : G.IsClique (S : Set V)) :
    S.card ≤ 2 := by
  by_contra! h3
  obtain ⟨T, hTS, hTcard⟩ := exists_subset_card_eq h3
  exact htf T ⟨hS.subset (coe_subset.mpr hTS), hTcard⟩

private lemma exists_adj_attaining_sSup_degree_sum [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hm : 2 ≤ #G.edgeFinset) :
    ∃ u₀ v₀ : V, G.Adj u₀ v₀ ∧
      G.degree u₀ + G.degree v₀ =
        sSup ((fun p : V × V ↦ G.degree p.1 + G.degree p.2) '' {p : V × V | G.Adj p.1 p.2}) ∧
      ∀ u v : V, G.Adj u v →
        G.degree u + G.degree v ≤
          sSup ((fun p : V × V ↦ G.degree p.1 + G.degree p.2) ''
            {p : V × V | G.Adj p.1 p.2}) := by
  classical
  let P : Finset (V × V) := Finset.univ.filter fun p : V × V ↦ G.Adj p.1 p.2
  have hP_ne : P.Nonempty := by
    obtain ⟨e, he⟩ := card_pos.mp (by omega : 0 < #G.edgeFinset)
    rw [mem_edgeFinset] at he
    induction e using Sym2.ind with | _ a b =>
      exact ⟨(a, b), mem_filter.mpr ⟨mem_univ _, he⟩⟩
  let f : V × V → ℕ := fun p ↦ G.degree p.1 + G.degree p.2
  obtain ⟨p₀, hp₀, hp₀_max⟩ := exists_max_image P f hP_ne
  have hp₀_adj : G.Adj p₀.1 p₀.2 := (mem_filter.mp hp₀).2
  let imgSet : Set ℕ := f '' {p : V × V | G.Adj p.1 p.2}
  have hbdd : BddAbove imgSet := ⟨f p₀, by
    rintro _ ⟨p, hp, rfl⟩
    exact hp₀_max p (mem_filter.mpr ⟨mem_univ _, hp⟩)⟩
  have hsup : sSup imgSet = f p₀ := by
    apply le_antisymm
    · refine csSup_le ⟨f p₀, p₀, hp₀_adj, rfl⟩ ?_
      rintro _ ⟨p, hp, rfl⟩
      exact hp₀_max p (mem_filter.mpr ⟨mem_univ _, hp⟩)
    · exact le_csSup hbdd ⟨p₀, hp₀_adj, rfl⟩
  refine ⟨p₀.1, p₀.2, hp₀_adj, hsup.symm, fun u v huv ↦ ?_⟩
  exact le_csSup hbdd ⟨(u, v), huv, rfl⟩

/-- Degree-sum form of the closed formula for the independent domination number of the central
graph of a finite connected triangle-free graph `G` with at least `2` edges:
`i(C(G)) = #G.edgeFinset + 3 - max {deg(u) + deg(v) : G.Adj u v}`. -/
theorem indepDominationNumber_centralGraph_of_cliqueFree_three_degree [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hconn : G.Connected) (htf : G.CliqueFree 3)
    (hm : 2 ≤ #G.edgeFinset) :
    (centralGraph G).indepDominationNumber =
      #G.edgeFinset + 3 -
        sSup ((fun p : V × V ↦ G.degree p.1 + G.degree p.2) ''
          {p : V × V | G.Adj p.1 p.2}) := by
  classical
  have hm_ncard : 2 ≤ G.edgeSet.ncard := by
    rwa [← G.coe_edgeFinset, Set.ncard_coe_finset]
  have hn : 3 ≤ Fintype.card V := three_le_card_of_two_le_ncard_edgeSet hm_ncard
  obtain ⟨u₀, v₀, hadj₀, heq_sup, hle_sup⟩ := exists_adj_attaining_sSup_degree_sum G hm
  set M := sSup ((fun p : V × V ↦ G.degree p.1 + G.degree p.2) '' {p : V × V | G.Adj p.1 p.2})
  have huv₀_ne : u₀ ≠ v₀ := G.ne_of_adj hadj₀
  have hcl₀ : G.IsClique (({u₀, v₀} : Finset V) : Set V) := by
    rw [coe_insert, coe_singleton, isClique_pair]
    exact fun _ ↦ hadj₀
  have hdel₀ := IsClique.ncard_edgeSet_induce_compl_add_sum_degree hcl₀
  rw [card_pair huv₀_ne, sum_pair huv₀_ne, heq_sup] at hdel₀
  have hc2 : (2 : ℕ).choose 2 = 1 := by decide
  rw [hc2] at hdel₀
  apply le_antisymm
  · have hpriv₀ : privateNeighborIndicator G (({u₀, v₀} : Finset V) : Set V) = 0 := by
      simpa using CliqueFree.privateNeighborIndicator_pair_eq_zero htf hadj₀
    have hub := indepDominationNumber_centralGraph_le_of_nonempty_isClique
      (insert_nonempty u₀ {v₀}) hcl₀
    rw [card_pair huv₀_ne, hpriv₀, Nat.add_zero] at hub
    omega
  · obtain ⟨D', hD'_ne, hD'_cl, hD'_priv, hD'_eq⟩ :=
      exists_nonempty_isClique_indepDominationNumber_centralGraph G hconn hn
    have hD'_le2 : D'.card ≤ 2 := card_le_two_of_cliqueFree_three htf hD'_cl
    have hD'_pos : 1 ≤ D'.card := card_pos.mpr hD'_ne
    rcases (by omega : D'.card = 1 ∨ D'.card = 2) with h1 | h2
    · obtain ⟨v, rfl⟩ := card_eq_one.mp h1
      have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
      obtain ⟨w, hvw⟩ :=
        exists_adj_iff_not_isIsolated.mpr (hconn.preconnected.not_isIsolated v)
      have hpriv_empty : privateNeighborSet G (({v} : Finset V) : Set V) = ∅ :=
        privateNeighborIndicator_eq_zero_iff.mp hD'_priv
      have hw_not_priv : w ∉ privateNeighborSet G (({v} : Finset V) : Set V) := by
        rw [hpriv_empty]; exact Set.notMem_empty w
      have hw_ne_v : w ∉ (({v} : Finset V) : Set V) := by
        simpa using (G.ne_of_adj hvw).symm
      have hN_ne : G.neighborSet w ≠ ({v} : Set V) := fun hN ↦
        hw_not_priv ⟨hw_ne_v, by simpa using hN⟩
      have hv_sub : ({v} : Set V) ⊆ G.neighborSet w := by
        rw [Set.singleton_subset_iff]; exact hvw.symm
      obtain ⟨z, hzN, hzv⟩ := Set.not_subset.mp fun hsub ↦ hN_ne (Set.Subset.antisymm hsub hv_sub)
      have hzv' : v ≠ z := fun h ↦ hzv (h ▸ Set.mem_singleton v)
      have h2w : 2 ≤ G.degree w := by
        rw [← G.card_neighborFinset_eq_degree w, ← card_pair hzv']
        refine card_le_card fun x hx ↦ ?_
        rw [mem_neighborFinset]
        rcases mem_insert.mp hx with rfl | hxz
        · exact hvw.symm
        · exact mem_singleton.mp hxz ▸ hzN
      have hdeg_le_M : G.degree v + G.degree w ≤ M := hle_sup v w hvw
      have hdel_v := IsClique.ncard_edgeSet_induce_compl_add_sum_degree hD'_cl
      have hc1 : (1 : ℕ).choose 2 = 0 := by decide
      rw [card_singleton, sum_singleton, hc1] at hdel_v
      rw [card_singleton] at hD'_eq
      omega
    · obtain ⟨a, b, hab_ne, rfl⟩ := card_eq_two.mp h2
      have hab_adj : G.Adj a b := hD'_cl (by simp) (by simp) hab_ne
      have hdeg_le_M : G.degree a + G.degree b ≤ M := hle_sup a b hab_adj
      have hdel_ab := IsClique.ncard_edgeSet_induce_compl_add_sum_degree hD'_cl
      rw [card_pair hab_ne, sum_pair hab_ne, hc2] at hdel_ab
      rw [card_pair hab_ne] at hD'_eq
      omega

/-- Closed formula for the independent domination number of the central graph of a finite connected
triangle-free graph `G` with `2 ≤ G.edgeSet.ncard`:
`i(C(G)) = |E(G)| + 3 - max {|N_G(u)| + |N_G(v)| : G.Adj u v}`. -/
theorem indepDominationNumber_centralGraph_of_cliqueFree_three [Finite V]
    (G : SimpleGraph V) (hconn : G.Connected) (htf : G.CliqueFree 3)
    (hm : 2 ≤ G.edgeSet.ncard) :
    (centralGraph G).indepDominationNumber =
      G.edgeSet.ncard + 3 -
        sSup ((fun p : V × V ↦ (G.neighborSet p.1).ncard + (G.neighborSet p.2).ncard) ''
          {p : V × V | G.Adj p.1 p.2}) := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  have hedge : G.edgeSet.ncard = #G.edgeFinset := by
    rw [← G.coe_edgeFinset, Set.ncard_coe_finset]
  have hm' : 2 ≤ #G.edgeFinset := hedge ▸ hm
  have hfun : (fun p : V × V ↦ (G.neighborSet p.1).ncard + (G.neighborSet p.2).ncard) =
      (fun p : V × V ↦ G.degree p.1 + G.degree p.2) := by
    ext p
    rw [G.ncard_neighborSet, G.ncard_neighborSet]
  rw [hedge, hfun]
  exact indepDominationNumber_centralGraph_of_cliqueFree_three_degree G hconn htf hm'

end TriangleFreeFormula

/-! ### 4. Special Families: Paths, Cycles, and Complete Bipartite Graphs -/

section SpecialFamilies

private lemma card_edgeFinset_pathGraph {n : ℕ} (hn : 1 ≤ n) :
    #(pathGraph n).edgeFinset = n - 1 := by
  have htree : (pathGraph n).IsTree := isTree_pathGraph.mpr (by omega)
  have hcard := htree.card_edgeFinset
  rw [Fintype.card_fin] at hcard
  omega

private lemma degree_pathGraph_le_two {n : ℕ} (v : Fin n) :
    (pathGraph n).degree v ≤ 2 := by
  have hsub : ((pathGraph n).neighborFinset v).map ⟨Fin.val, Fin.val_injective⟩ ⊆
      {v.val - 1, v.val + 1} := by
    intro k hk
    simp only [mem_map, Function.Embedding.coeFn_mk, mem_neighborFinset, pathGraph_adj,
      mem_insert, mem_singleton] at hk ⊢
    rcases hk with ⟨w, hw, rfl⟩
    omega
  rw [← (pathGraph n).card_neighborFinset_eq_degree v,
    ← card_map ⟨Fin.val, Fin.val_injective⟩]
  exact (card_le_card hsub).trans ((card_insert_le _ _).trans (by simp))

private lemma degree_pathGraph_eq_two_of_internal {n : ℕ} {v : Fin n}
    (hv0 : 1 ≤ v.val) (hvn : v.val + 1 < n) :
    (pathGraph n).degree v = 2 := by
  apply le_antisymm (degree_pathGraph_le_two v)
  let a : Fin n := ⟨v.val - 1, by omega⟩
  let b : Fin n := ⟨v.val + 1, hvn⟩
  have hab : a ≠ b := by
    intro h
    have hv : a.val = b.val := congrArg Fin.val h
    dsimp [a, b] at hv
    omega
  rw [← (pathGraph n).card_neighborFinset_eq_degree v, ← card_pair hab]
  refine card_le_card fun x hx ↦ ?_
  rw [mem_neighborFinset, pathGraph_adj]
  rcases mem_insert.mp hx with rfl | hxb
  · dsimp [a]; omega
  · rw [mem_singleton.mp hxb]; dsimp [b]; omega

private lemma sSup_image_adj_eq {W : Type*} {H : SimpleGraph W} (f : W → W → ℕ) (c : ℕ)
    {u₀ v₀ : W} (hadj₀ : H.Adj u₀ v₀) (hf₀ : f u₀ v₀ = c)
    (hle : ∀ u v, H.Adj u v → f u v ≤ c) :
    sSup ((fun p : W × W ↦ f p.1 p.2) '' {p : W × W | H.Adj p.1 p.2}) = c :=
  le_antisymm
    (csSup_le ⟨c, (u₀, v₀), hadj₀, hf₀⟩ (by rintro _ ⟨p, hp, rfl⟩; exact hle p.1 p.2 hp))
    (le_csSup ⟨c, by rintro _ ⟨p, hp, rfl⟩; exact hle p.1 p.2 hp⟩ ⟨(u₀, v₀), hadj₀, hf₀⟩)

/-- For every `n ≥ 4`, the central graph of the path graph `pathGraph n` has independent domination
number `n - 2`. -/
theorem indepDominationNumber_centralGraph_pathGraph {n : ℕ} (hn : 4 ≤ n) :
    (centralGraph (pathGraph n)).indepDominationNumber = n - 2 := by
  have hconn : (pathGraph n).Connected := connected_pathGraph.mpr (by omega)
  have htf : (pathGraph n).CliqueFree 3 := (isAcyclic_pathGraph n).cliqueFree_three
  have hm_eq : #(pathGraph n).edgeFinset = n - 1 := card_edgeFinset_pathGraph (by omega)
  have hm : 2 ≤ #(pathGraph n).edgeFinset := by omega
  rw [indepDominationNumber_centralGraph_of_cliqueFree_three_degree (pathGraph n) hconn htf hm,
    hm_eq]
  let u₁ : Fin n := ⟨1, by omega⟩
  let u₂ : Fin n := ⟨2, by omega⟩
  have hadj₁₂ : (pathGraph n).Adj u₁ u₂ := by rw [pathGraph_adj]; dsimp [u₁, u₂]; omega
  have hd₁ : (pathGraph n).degree u₁ = 2 :=
    degree_pathGraph_eq_two_of_internal (by dsimp [u₁]; omega) (by dsimp [u₁]; omega)
  have hd₂ : (pathGraph n).degree u₂ = 2 :=
    degree_pathGraph_eq_two_of_internal (by dsimp [u₂]; omega) (by dsimp [u₂]; omega)
  have hsup := sSup_image_adj_eq (H := pathGraph n)
    (fun u v ↦ (pathGraph n).degree u + (pathGraph n).degree v) 4 hadj₁₂ (by omega)
    fun u v _ ↦ by have := degree_pathGraph_le_two u; have := degree_pathGraph_le_two v; omega
  rw [hsup]; omega

/-- The central graph of the triangle `cycleGraph 3` has independent domination number `2`. -/
theorem indepDominationNumber_centralGraph_cycleGraph_three :
    (centralGraph (cycleGraph 3)).indepDominationNumber = 2 := by
  have hconn : (cycleGraph 3).Connected := connected_cycleGraph_add_one (n := 2)
  apply le_antisymm
  · have hcl : (cycleGraph 3).IsClique (({0} : Finset (Fin 3)) : Set (Fin 3)) := by
      rw [coe_singleton]
      exact Set.pairwise_singleton 0 _
    have hle :=
      indepDominationNumber_centralGraph_le_of_nonempty_isClique (singleton_nonempty (0 : Fin 3))
        hcl
    have hdel := IsClique.ncard_edgeSet_induce_compl_add_sum_degree hcl
    have hm3 : #(cycleGraph 3).edgeFinset = 3 := by decide
    have hd0 : (cycleGraph 3).degree 0 = 2 := cycleGraph_degree_three_le (n := 0) (v := 0)
    have hc0 : (1 : ℕ).choose 2 = 0 := by decide
    rw [card_singleton, sum_singleton, hm3, hd0, hc0] at hdel
    have hpriv : privateNeighborIndicator (cycleGraph 3) (({0} : Finset (Fin 3)) : Set (Fin 3)) =
        0 := by
      rw [privateNeighborIndicator_eq_zero_iff, Set.eq_empty_iff_forall_notMem]
      rintro v ⟨hv0, hvN⟩
      fin_cases v
      · exact hv0 (by simp)
      · change (cycleGraph 3).neighborSet 1 = _ at hvN
        have h12 : (2 : Fin 3) ∈ (cycleGraph 3).neighborSet 1 := by decide
        rw [hvN] at h12
        simp at h12
      · change (cycleGraph 3).neighborSet 2 = _ at hvN
        have h21 : (1 : Fin 3) ∈ (cycleGraph 3).neighborSet 2 := by decide
        rw [hvN] at h21
        simp at h21
    rw [card_singleton, hpriv, Nat.add_zero] at hle
    omega
  · exact two_le_indepDominationNumber_centralGraph hconn (by simp)

private lemma card_edgeFinset_cycleGraph {n : ℕ} (hn : 3 ≤ n) :
    #(cycleGraph n).edgeFinset = n := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 3 := ⟨n - 3, by omega⟩
  have hsum := (cycleGraph (k + 3)).sum_degrees_eq_twice_card_edges
  simp only [cycleGraph_degree_three_le, sum_const, card_univ, Fintype.card_fin,
    smul_eq_mul] at hsum
  omega

private lemma cliqueFree_cycleGraph_three_of_four_le {n : ℕ} (hn : 4 ≤ n) :
    (cycleGraph n).CliqueFree 3 := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 4 := ⟨n - 4, by omega⟩
  intro s hs
  obtain ⟨a, b, c, hab_ne, hac_ne, hbc_ne, rfl⟩ := card_eq_three.mp hs.card_eq
  have hab : b ∈ (cycleGraph ((k + 2) + 2)).neighborSet a := hs.isClique (by simp) (by simp) hab_ne
  have hac : c ∈ (cycleGraph ((k + 2) + 2)).neighborSet a := hs.isClique (by simp) (by simp) hac_ne
  have hbc : (cycleGraph ((k + 2) + 2)).Adj b c := hs.isClique (by simp) (by simp) hbc_ne
  rw [cycleGraph_neighborSet] at hab hac
  have hnadj : ¬ (cycleGraph ((k + 2) + 2)).Adj (a - 1) (a + 1) := by
    rw [cycleGraph_adj]
    rintro (h | h)
    · have hsum : (a - 1 - (a + 1) + (1 + 1) : Fin (k + 4)) = 0 := by abel
      rw [h] at hsum
      have hval := congrArg Fin.val hsum
      simp only [Fin.val_add, Fin.val_one, Fin.val_zero,
        Nat.mod_eq_of_lt (by omega : 2 < k + 4),
        Nat.mod_eq_of_lt (by omega : 3 < k + 4)] at hval
      omega
    · have hdiff : (a + 1 - (a - 1) - 1 : Fin (k + 4)) = 1 := by abel
      rw [h, sub_self] at hdiff
      have hval := congrArg Fin.val hdiff
      simp only [Fin.val_zero, Fin.val_one] at hval
      omega
  rcases hab with rfl | rfl <;> rcases hac with rfl | rfl
  · exact hbc_ne rfl
  · exact hnadj hbc
  · exact hnadj hbc.symm
  · exact hbc_ne rfl

/-- For every `n ≥ 3`, the central graph of the cycle graph `cycleGraph n` has independent
domination number `n - 1`. -/
theorem indepDominationNumber_centralGraph_cycleGraph {n : ℕ} (hn : 3 ≤ n) :
    (centralGraph (cycleGraph n)).indepDominationNumber = n - 1 := by
  rcases eq_or_lt_of_le hn with rfl | hn4
  · exact indepDominationNumber_centralGraph_cycleGraph_three
  · obtain ⟨k, rfl⟩ : ∃ k, n = k + 4 := ⟨n - 4, by omega⟩
    have hconn : (cycleGraph (k + 4)).Connected := connected_cycleGraph_add_one (n := k + 3)
    have htf : (cycleGraph (k + 4)).CliqueFree 3 :=
      cliqueFree_cycleGraph_three_of_four_le (by omega)
    have hm_eq : #(cycleGraph (k + 4)).edgeFinset = k + 4 := card_edgeFinset_cycleGraph (by omega)
    have hm : 2 ≤ #(cycleGraph (k + 4)).edgeFinset := by omega
    rw [indepDominationNumber_centralGraph_of_cliqueFree_three_degree _ hconn htf hm, hm_eq]
    have hadj01 : (cycleGraph ((k + 2) + 2)).Adj 0 1 := by
      rw [cycleGraph_adj]; exact Or.inr (sub_zero 1)
    have hdeg_all : ∀ v : Fin (k + 4), (cycleGraph (k + 4)).degree v = 2 := fun v ↦
      cycleGraph_degree_three_le (n := k + 1) (v := v)
    have hsup := sSup_image_adj_eq (H := cycleGraph (k + 4))
      (fun u v ↦ (cycleGraph (k + 4)).degree u + (cycleGraph (k + 4)).degree v) 4
      hadj01 (by simp [hdeg_all]) fun u v _ ↦ by simp [hdeg_all]
    rw [hsup]; omega

/-- For every `n ≥ 4`, the central graph of `cycleGraph n` has independent domination number equal
to `(centralGraph (pathGraph n)).indepDominationNumber + 1 = n - 1`. -/
theorem indepDominationNumber_centralGraph_cycleGraph_eq_pathGraph_add_one {n : ℕ}
    (hn : 4 ≤ n) :
    (centralGraph (cycleGraph n)).indepDominationNumber =
        (centralGraph (pathGraph n)).indepDominationNumber + 1 ∧
      (centralGraph (cycleGraph n)).indepDominationNumber = n - 1 := by
  have hc := indepDominationNumber_centralGraph_cycleGraph (by omega : 3 ≤ n)
  have hp := indepDominationNumber_centralGraph_pathGraph hn
  exact ⟨by omega, hc⟩

private lemma connected_completeBipartiteGraph_fin {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q) :
    (completeBipartiteGraph (Fin p) (Fin q)).Connected := by
  let a₀ : Fin p := ⟨0, hp⟩
  let b₀ : Fin q := ⟨0, hq⟩
  have : Nonempty (Fin p ⊕ Fin q) := ⟨Sum.inl a₀⟩
  have hadj₀ : (completeBipartiteGraph (Fin p) (Fin q)).Adj (Sum.inl a₀) (Sum.inr b₀) := by simp
  have hreach : ∀ x : Fin p ⊕ Fin q,
      (completeBipartiteGraph (Fin p) (Fin q)).Reachable (Sum.inl a₀) x := fun x ↦ by
    rcases x with a | b
    · have hadj_a : (completeBipartiteGraph (Fin p) (Fin q)).Adj (Sum.inr b₀) (Sum.inl a) := by
        simp
      exact hadj₀.reachable.trans hadj_a.reachable
    · have hadj_b : (completeBipartiteGraph (Fin p) (Fin q)).Adj (Sum.inl a₀) (Sum.inr b) := by
        simp
      exact hadj_b.reachable
  exact ⟨fun x y ↦ (hreach x).symm.trans (hreach y)⟩

private lemma cliqueFree_completeBipartiteGraph_three (α β : Type*) :
    (completeBipartiteGraph α β).CliqueFree 3 := by
  classical
  intro s hs
  obtain ⟨x, y, z, hxy_ne, hxz_ne, hyz_ne, rfl⟩ := card_eq_three.mp hs.card_eq
  have hxy := hs.isClique (by simp) (by simp) hxy_ne
  have hxz := hs.isClique (by simp) (by simp) hxz_ne
  have hyz := hs.isClique (by simp) (by simp) hyz_ne
  rcases x with _ | _ <;> rcases y with _ | _ <;> rcases z with _ | _ <;>
    simp [completeBipartiteGraph_adj] at hxy hxz hyz

private lemma ncard_neighborSet_completeBipartiteGraph_inl (p q : ℕ) (a : Fin p) :
    ((completeBipartiteGraph (Fin p) (Fin q)).neighborSet (Sum.inl a)).ncard = q := by
  have hset : (completeBipartiteGraph (Fin p) (Fin q)).neighborSet (Sum.inl a) =
      Set.range Sum.inr := by
    ext x; rcases x with _ | _ <;> simp
  rw [hset, Set.ncard_range_of_injective Sum.inr_injective, Nat.card_eq_fintype_card,
    Fintype.card_fin]

private lemma ncard_neighborSet_completeBipartiteGraph_inr (p q : ℕ) (b : Fin q) :
    ((completeBipartiteGraph (Fin p) (Fin q)).neighborSet (Sum.inr b)).ncard = p := by
  have hset : (completeBipartiteGraph (Fin p) (Fin q)).neighborSet (Sum.inr b) =
      Set.range Sum.inl := by
    ext x; rcases x with _ | _ <;> simp
  rw [hset, Set.ncard_range_of_injective Sum.inl_injective, Nat.card_eq_fintype_card,
    Fintype.card_fin]

private lemma ncard_edgeSet_completeBipartiteGraph (p q : ℕ) :
    (completeBipartiteGraph (Fin p) (Fin q)).edgeSet.ncard = p * q := by
  classical
  let G := completeBipartiteGraph (Fin p) (Fin q)
  have hedge : G.edgeSet.ncard = #G.edgeFinset := by
    rw [← G.coe_edgeFinset, Set.ncard_coe_finset]
  have hsum := G.sum_degrees_eq_twice_card_edges
  rw [Fintype.sum_sum_type] at hsum
  have hdeg_l : ∀ a : Fin p, G.degree (Sum.inl a) = q := fun a ↦ by
    rw [← G.ncard_neighborSet, ncard_neighborSet_completeBipartiteGraph_inl]
  have hdeg_r : ∀ b : Fin q, G.degree (Sum.inr b) = p := fun b ↦ by
    rw [← G.ncard_neighborSet, ncard_neighborSet_completeBipartiteGraph_inr]
  have hl : ∑ a : Fin p, G.degree (Sum.inl a) = p * q := by
    simp [hdeg_l]
  have hr : ∑ b : Fin q, G.degree (Sum.inr b) = q * p := by
    simp [hdeg_r]
  rw [hl, hr] at hsum; rw [hedge]; linarith [Nat.mul_comm q p]

private lemma add_sub_one_le_mul {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q) :
    p + q - 1 ≤ p * q := by
  obtain ⟨p', rfl⟩ : ∃ p', p = p' + 1 := ⟨p - 1, by omega⟩
  obtain ⟨q', rfl⟩ : ∃ q', q = q' + 1 := ⟨q - 1, by omega⟩
  have hnonneg : 0 ≤ p' * q' := Nat.zero_le _
  have hexpand : (p' + 1) * (q' + 1) = p' * q' + p' + q' + 1 := by ring
  omega

/-- For every `n ≥ 4` and `1 ≤ r ≤ n - 1`, the central graph of the complete bipartite graph
`completeBipartiteGraph (Fin r) (Fin (n - r))` has independent domination number
`r * (n - r) + 3 - n`. -/
theorem indepDominationNumber_centralGraph_completeBipartiteGraph {n r : ℕ}
    (hn : 4 ≤ n) (hr1 : 1 ≤ r) (hr2 : r ≤ n - 1) :
    (centralGraph (completeBipartiteGraph (Fin r) (Fin (n - r)))).indepDominationNumber =
      r * (n - r) + 3 - n := by
  let q := n - r
  have hq1 : 1 ≤ q := by omega
  have hpq : r + q = n := by omega
  let G := completeBipartiteGraph (Fin r) (Fin q)
  have hconn : G.Connected := connected_completeBipartiteGraph_fin hr1 hq1
  have htf : G.CliqueFree 3 := cliqueFree_completeBipartiteGraph_three (Fin r) (Fin q)
  have hm_eq : G.edgeSet.ncard = r * q := ncard_edgeSet_completeBipartiteGraph r q
  have hprod_ge : r + q - 1 ≤ r * q := add_sub_one_le_mul hr1 hq1
  have hm : 2 ≤ G.edgeSet.ncard := by omega
  rw [indepDominationNumber_centralGraph_of_cliqueFree_three G hconn htf hm, hm_eq]
  let a₀ : Fin r := ⟨0, hr1⟩
  let b₀ : Fin q := ⟨0, hq1⟩
  have hadj₀ : G.Adj (Sum.inl a₀) (Sum.inr b₀) := by simp [G]
  have hpair_sum : ∀ x y : Fin r ⊕ Fin q, G.Adj x y →
      (G.neighborSet x).ncard + (G.neighborSet y).ncard = n := by
    rintro (a | b) (a' | b') hadj
    · simp [G] at hadj
    · rw [ncard_neighborSet_completeBipartiteGraph_inl,
        ncard_neighborSet_completeBipartiteGraph_inr]
      omega
    · rw [ncard_neighborSet_completeBipartiteGraph_inr,
        ncard_neighborSet_completeBipartiteGraph_inl]
      omega
    · simp [G] at hadj
  have hsup := sSup_image_adj_eq (H := G)
    (fun u v ↦ (G.neighborSet u).ncard + (G.neighborSet v).ncard) n
    hadj₀ (hpair_sum _ _ hadj₀) fun u v huv ↦ (hpair_sum u v huv).le
  rw [hsup]

/-- Integer-cast form of the complete bipartite graph formula, avoiding `ℕ` truncated subtraction:
for `n ≥ 4` and `1 ≤ r ≤ n - 1`,
`(i(C(K_{r, n - r})) : ℤ) = r * (n - r) - n + 3`. -/
theorem indepDominationNumber_centralGraph_completeBipartiteGraph_int {n r : ℕ}
    (hn : 4 ≤ n) (hr1 : 1 ≤ r) (hr2 : r ≤ n - 1) :
    ((centralGraph (completeBipartiteGraph (Fin r) (Fin (n - r)))).indepDominationNumber : ℤ) =
      (r : ℤ) * ((n : ℤ) - (r : ℤ)) - (n : ℤ) + 3 := by
  rw [indepDominationNumber_centralGraph_completeBipartiteGraph hn hr1 hr2]
  have hprod_ge : r + (n - r) - 1 ≤ r * (n - r) := add_sub_one_le_mul hr1 (by omega)
  have hle : n ≤ r * (n - r) + 3 := by omega
  have hr_le : r ≤ n := by omega
  rw [Nat.cast_sub hle, Nat.cast_add, Nat.cast_mul, Nat.cast_sub hr_le]
  ring

end SpecialFamilies

/-! ### 5. Extremal Characterizations: $i(\mathtt{C}(G)) = 2$ and $i(\mathtt{C}(G)) = |E(G)|$ -/

section ExtremalCharacterizations

variable {V : Type*}

private lemma Iso.ncard_edgeSet_eq {W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : G.edgeSet.ncard = H.edgeSet.ncard := by
  rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
  exact Nat.card_congr e.mapEdgeSet

private lemma indepDominationNumber_centralGraph_of_isDoubleStar [Fintype V]
    {G : SimpleGraph V} (hn : 3 ≤ Fintype.card V) (hds : IsDoubleStar G) :
    (centralGraph G).indepDominationNumber = 2 := by
  classical
  obtain ⟨u, v, huv, hind, -, -, -⟩ := (isDoubleStar_iff_exists_adj_centers G).mp hds
  apply le_antisymm
  · have huv_ne : u ≠ v := G.ne_of_adj huv
    have hcl : G.IsClique (({u, v} : Finset V) : Set V) := by
      rw [coe_insert, coe_singleton, isClique_pair]
      exact fun _ ↦ huv
    have htf : G.CliqueFree 3 := hds.1.isAcyclic.cliqueFree_three
    have hpriv : privateNeighborIndicator G (({u, v} : Finset V) : Set V) = 0 := by
      simpa using CliqueFree.privateNeighborIndicator_pair_eq_zero htf huv
    have hle := indepDominationNumber_centralGraph_le_of_nonempty_isClique
      (insert_nonempty u {v}) hcl
    have hind' : (G.induce (({u, v} : Finset V) : Set V)ᶜ).edgeSet.ncard = 0 := by
      have hset : (({u, v} : Finset V) : Set V) = {u, v} := by simp
      rw [hset, hind, Set.ncard_empty]
    rw [card_pair huv_ne, hind', hpriv] at hle
    omega
  · exact two_le_indepDominationNumber_centralGraph hds.1.connected hn

private lemma eq_starGraph_of_triple {G : SimpleGraph V} {c x₁ x₂ : V}
    (hc1 : G.Adj c x₁) (hc2 : G.Adj c x₂) (h12_ne : x₁ ≠ x₂) (hno : ¬ G.Adj x₁ x₂)
    (huniv : ∀ z : V, z = x₁ ∨ z = c ∨ z = x₂) : G = starGraph c := by
  have hc1_ne : c ≠ x₁ := G.ne_of_adj hc1
  have hc2_ne : c ≠ x₂ := G.ne_of_adj hc2
  have hno' : ¬ G.Adj x₂ x₁ := fun h ↦ hno h.symm
  ext x y
  rcases huniv x with hx | hx | hx <;> rcases huniv y with hy | hy | hy <;> subst hx hy <;>
    simp [starGraph_adj, hc1, hc1.symm, hc2, hc2.symm, hno, hno',
      hc1_ne, hc1_ne.symm, hc2_ne, hc2_ne.symm, h12_ne, h12_ne.symm]

private lemma eq_two_case_card_one {G : SimpleGraph V}
    (hconn : G.Connected) {v : V}
    (hpriv : privateNeighborIndicator G ({v} : Set V) = 0)
    (he_one : (G.induce ({v} : Set V)ᶜ).edgeSet.ncard = 1) :
    Nonempty (G ≃g cycleGraph 3) ∨ (∃ r : V, G = starGraph r) := by
  classical
  let U : Set V := ({v} : Set V)ᶜ
  obtain ⟨e, he_eq⟩ := Set.ncard_eq_one.mp he_one
  have he_mem : e ∈ (G.induce U).edgeSet := he_eq ▸ Set.mem_singleton e
  induction e using Sym2.ind with | _ a b =>
    have hab : G.Adj a.1 b.1 := he_mem
    have ha_ne_v : a.1 ≠ v := Set.mem_compl_singleton_iff.mp a.2
    have hb_ne_v : b.1 ≠ v := Set.mem_compl_singleton_iff.mp b.2
    have hab_ne : a.1 ≠ b.1 := G.ne_of_adj hab
    have hpriv_empty : privateNeighborSet G ({v} : Set V) = ∅ :=
      privateNeighborIndicator_eq_zero_iff.mp hpriv
    have huniv : ∀ c : V, c = v ∨ c = a.1 ∨ c = b.1 := fun c ↦ by
      by_contra! hc
      obtain ⟨hcv, hca, hcb⟩ := hc
      have : Nontrivial V := ⟨a.1, v, ha_ne_v⟩
      obtain ⟨w, hcw⟩ :=
        exists_adj_iff_not_isIsolated.mpr (hconn.preconnected.not_isIsolated c)
      have hw_eq_v : ∀ z : V, G.Adj c z → z = v := fun z hcz ↦ by
        by_contra hzv
        let c' : U := ⟨c, by simp [U, hcv]⟩
        let z' : U := ⟨z, by simp [U, hzv]⟩
        have hmem_cz : s(c', z') ∈ (G.induce U).edgeSet := hcz
        rw [he_eq, Set.mem_singleton_iff, Sym2.eq_iff] at hmem_cz
        rcases hmem_cz with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact hca (congrArg Subtype.val h1)
        · exact hcb (congrArg Subtype.val h1)
      have hNc : G.neighborSet c = ({v} : Set V) := by
        ext z
        simp only [mem_neighborSet, Set.mem_singleton_iff]
        exact ⟨hw_eq_v z, fun h ↦ h ▸ (hw_eq_v w hcw ▸ hcw)⟩
      have hc_priv : c ∈ privateNeighborSet G ({v} : Set V) := ⟨by simp [hcv], hNc⟩
      rw [hpriv_empty] at hc_priv
      exact hc_priv
    by_cases hva : G.Adj v a.1 <;> by_cases hvb : G.Adj v b.1
    · left
      let f : Fin 3 → V := ![v, a.1, b.1]
      have hinj : Function.Injective f := fun i j hij ↦ by
        fin_cases i <;> fin_cases j <;> simp [f, ha_ne_v, ha_ne_v.symm, hb_ne_v, hb_ne_v.symm,
          hab_ne, hab_ne.symm] at hij ⊢
      have hsurj : Function.Surjective f := fun c ↦ by
        rcases huniv c with rfl | rfl | rfl
        · exact ⟨0, rfl⟩
        · exact ⟨1, rfl⟩
        · exact ⟨2, rfl⟩
      have htopG : G = ⊤ := by
        ext x y
        rcases huniv x with hx | hx | hx <;> rcases huniv y with hy | hy | hy <;> subst hx hy <;>
          simp [hva, hva.symm, hvb, hvb.symm, hab, hab.symm, ha_ne_v, ha_ne_v.symm,
            hb_ne_v, hb_ne_v.symm, hab_ne, hab_ne.symm]
      refine ⟨({
        toEquiv := Equiv.ofBijective f ⟨hinj, hsurj⟩
        map_rel_iff' := fun {i j} ↦ by
          rw [htopG, cycleGraph_three_eq_top, top_adj, top_adj]
          exact (Equiv.ofBijective f ⟨hinj, hsurj⟩).injective.ne_iff
      } : cycleGraph 3 ≃g G).symm⟩
    · exact Or.inr ⟨a.1, eq_starGraph_of_triple hva.symm hab hb_ne_v.symm hvb huniv⟩
    · exact Or.inr ⟨b.1, eq_starGraph_of_triple hvb.symm hab.symm ha_ne_v.symm hva fun z ↦ by
        rcases huniv z with h | h | h <;> tauto⟩
    · have : Nontrivial V := ⟨a.1, v, ha_ne_v⟩
      obtain ⟨w, hvw⟩ :=
        exists_adj_iff_not_isIsolated.mpr (hconn.preconnected.not_isIsolated v)
      rcases huniv w with hw | hw | hw <;> subst hw
      · exact (G.irrefl hvw).elim
      · exact (hva hvw).elim
      · exact (hvb hvw).elim

private lemma eq_starGraph_of_center_cover {G : SimpleGraph V} {u v : V}
    (huv : G.Adj u v)
    (hno_compl : ∀ {x y : V}, x ≠ u → x ≠ v → y ≠ u → y ≠ v → ¬ G.Adj x y)
    (hu_adj : ∀ w : V, w ≠ u → w ≠ v → G.Adj w u)
    (hv_no : ∀ w : V, w ≠ u → ¬ G.Adj v w) : G = starGraph u := by
  ext x y
  rw [starGraph_adj]
  by_cases hxu : x = u <;> by_cases hyu : y = u
  · subst hxu hyu; simp
  · subst hxu
    refine ⟨fun _ ↦ ⟨Ne.symm hyu, Or.inl rfl⟩, fun _ ↦ ?_⟩
    by_cases hyv : y = v
    · exact hyv ▸ huv
    · exact (hu_adj y hyu hyv).symm
  · subst hyu
    refine ⟨fun _ ↦ ⟨hxu, Or.inr rfl⟩, fun _ ↦ ?_⟩
    by_cases hxv : x = v
    · exact hxv ▸ huv.symm
    · exact hu_adj x hxu hxv
  · refine ⟨fun hxy ↦ False.elim ?_,
      fun ⟨_, h⟩ ↦ h.elim (fun h1 ↦ (hxu h1).elim) (fun h2 ↦ (hyu h2).elim)⟩
    by_cases hxv : x = v
    · exact hv_no y hyu (hxv ▸ hxy)
    · by_cases hyv : y = v
      · exact hv_no x hxu (hyv ▸ hxy).symm
      · exact hno_compl hxu hxv hyu hyv hxy

private lemma eq_two_case_card_two [Finite V] {G : SimpleGraph V}
    (hconn : G.Connected) {u v : V} (huv_ne : u ≠ v) (huv : G.Adj u v)
    (hpriv : privateNeighborIndicator G ({u, v} : Set V) = 0)
    (he_zero : (G.induce ({u, v} : Set V)ᶜ).edgeSet.ncard = 0) :
    (∃ r : V, G = starGraph r) ∨ IsDoubleStar G := by
  have hind : (G.induce ({u, v} : Set V)ᶜ).edgeSet = ∅ :=
    (Set.ncard_eq_zero (s := (G.induce ({u, v} : Set V)ᶜ).edgeSet)).mp he_zero
  have hpriv_empty : privateNeighborSet G ({u, v} : Set V) = ∅ :=
    privateNeighborIndicator_eq_zero_iff.mp hpriv
  have hno_compl : ∀ {x y : V}, x ≠ u → x ≠ v → y ≠ u → y ≠ v → ¬ G.Adj x y := by
    intro x y hxu hxv hyu hyv hxy
    let U : Set V := ({u, v} : Set V)ᶜ
    have hmem : s((⟨x, by simp [U, hxu, hxv]⟩ : U), (⟨y, by simp [U, hyu, hyv]⟩ : U)) ∈
        (G.induce U).edgeSet := hxy
    rw [hind] at hmem
    exact hmem
  have hxor : ∀ w : V, w ≠ u → w ≠ v → (G.Adj w u ↔ ¬ G.Adj w v) := fun w hwu hwv ↦ by
    have : Nontrivial V := ⟨u, v, huv_ne⟩
    refine ⟨fun hadju hadjv ↦ ?_, fun hnotv ↦ ?_⟩
    · have hNw : G.neighborSet w = ({u, v} : Set V) := by
        ext z
        simp only [mem_neighborSet, Set.mem_insert_iff, Set.mem_singleton_iff]
        refine ⟨fun hwz ↦ ?_, ?_⟩
        · by_contra! hz
          exact hno_compl hwu hwv hz.1 hz.2 hwz
        · rintro (rfl | rfl) <;> assumption
      have hw_priv : w ∈ privateNeighborSet G ({u, v} : Set V) := ⟨by simp [hwu, hwv], hNw⟩
      rw [hpriv_empty] at hw_priv
      exact hw_priv
    · obtain ⟨z, hwz⟩ :=
        exists_adj_iff_not_isIsolated.mpr (hconn.preconnected.not_isIsolated w)
      by_cases hzu : z = u
      · exact hzu ▸ hwz
      · by_cases hzv : z = v
        · exact absurd (hzv ▸ hwz) hnotv
        · exact False.elim (hno_compl hwu hwv hzu hzv hwz)
  by_cases hau : ∃ a : V, a ≠ v ∧ G.Adj u a
  · by_cases hbv : ∃ b : V, b ≠ u ∧ G.Adj v b
    · exact Or.inr ((isDoubleStar_iff_exists_adj_centers G).mpr ⟨u, v, huv, hind, hau, hbv, hxor⟩)
    · push Not at hbv
      exact Or.inl ⟨u, eq_starGraph_of_center_cover huv hno_compl
        (fun w hwu hwv ↦ (hxor w hwu hwv).mpr fun h ↦ hbv w hwu h.symm) hbv⟩
  · push Not at hau
    exact Or.inl ⟨v, eq_starGraph_of_center_cover huv.symm
      (fun hxv hxu hyv hyu ↦ hno_compl hxu hxv hyu hyv)
      (fun w hwv hwu ↦ (hxor w hwu hwv).not_left.mp fun h ↦ hau w hwv h.symm) hau⟩

/-- Extremal lower characterization: for a finite connected graph `G` of order at least `3`,
`(centralGraph G).indepDominationNumber = 2` holds if and only if `G` is isomorphic to
`cycleGraph 3`, equal to `starGraph r` for some center `r : V`, or a double star
(`IsDoubleStar G`). -/
theorem indepDominationNumber_centralGraph_eq_two_iff [Fintype V]
    (G : SimpleGraph V) (hconn : G.Connected) (hn : 3 ≤ Fintype.card V) :
    (centralGraph G).indepDominationNumber = 2 ↔
      Nonempty (G ≃g cycleGraph 3) ∨ (∃ r : V, G = starGraph r) ∨ IsDoubleStar G := by
  classical
  constructor
  · intro hi
    obtain ⟨D', hD'_ne, hD'_cl, hD'_priv, hD'_eq⟩ :=
      exists_nonempty_isClique_indepDominationNumber_centralGraph G hconn hn
    rw [hi] at hD'_eq
    have hpos : 1 ≤ D'.card := card_pos.mpr hD'_ne
    rcases (by omega : D'.card = 1 ∨ D'.card = 2) with h1 | h2
    · obtain ⟨v, rfl⟩ := card_eq_one.mp h1
      rw [card_singleton] at hD'_eq; rw [coe_singleton] at hD'_priv hD'_eq
      exact (eq_two_case_card_one hconn hD'_priv (by omega)).imp id Or.inl
    · obtain ⟨u, v, huv_ne, rfl⟩ := card_eq_two.mp h2
      rw [card_pair huv_ne] at hD'_eq
      have huv : G.Adj u v := hD'_cl (by simp) (by simp) huv_ne
      have hset : (({u, v} : Finset V) : Set V) = {u, v} := by simp
      rw [hset] at hD'_priv hD'_eq
      exact Or.inr (eq_two_case_card_two hconn huv_ne huv hD'_priv (by omega))
  · rintro (hc3 | ⟨r, rfl⟩ | hds)
    · obtain ⟨e⟩ := hc3
      exact (Iso.centralGraph e).indepDominationNumber_eq.trans
        indepDominationNumber_centralGraph_cycleGraph_three
    · exact indepDominationNumber_centralGraph_starGraph hn r
    · exact indepDominationNumber_centralGraph_of_isDoubleStar hn hds

/-- Extremal upper characterization: for a finite connected graph `G` of order at least `3`,
`(centralGraph G).indepDominationNumber = G.edgeSet.ncard` holds if and only if `G` is isomorphic
to `pathGraph 3`. -/
theorem indepDominationNumber_centralGraph_eq_ncard_edgeSet_iff [Fintype V]
    (G : SimpleGraph V) (hconn : G.Connected) (hn : 3 ≤ Fintype.card V) :
    (centralGraph G).indepDominationNumber = G.edgeSet.ncard ↔ Nonempty (G ≃g pathGraph 3) := by
  classical
  constructor
  · intro hm_eq
    have hedge : G.edgeSet.ncard = #G.edgeFinset := by
      rw [← G.coe_edgeFinset, Set.ncard_coe_finset]
    have hdeg : ∀ v : V, G.degree v ≤ 2 := fun v ↦ by
      have hcl : G.IsClique (({v} : Finset V) : Set V) := by
        rw [coe_singleton]; exact Set.pairwise_singleton v _
      have hle :=
        indepDominationNumber_centralGraph_le_of_nonempty_isClique (singleton_nonempty v) hcl
      have hdel := IsClique.ncard_edgeSet_induce_compl_add_sum_degree hcl
      rw [card_singleton, sum_singleton, (by decide : (1 : ℕ).choose 2 = 0), ← hedge] at hdel
      have hpriv := privateNeighborIndicator_le_one G ({v} : Finset V)
      rw [card_singleton, hm_eq] at hle; omega
    rcases hconn.nonempty_iso_pathGraph_or_cycleGraph_of_degree_le_two hdeg with
      hpath | ⟨_, hcyc⟩
    · obtain ⟨e⟩ := hpath
      rcases eq_or_lt_of_le hn with hn3 | hn4
      · exact ⟨hn3 ▸ e⟩
      · have hi : (centralGraph G).indepDominationNumber = Fintype.card V - 2 :=
          (Iso.centralGraph e).indepDominationNumber_eq.trans
            (indepDominationNumber_centralGraph_pathGraph hn4)
        have hm_val : G.edgeSet.ncard = Fintype.card V - 1 := by
          rw [Iso.ncard_edgeSet_eq e, ← (pathGraph (Fintype.card V)).coe_edgeFinset,
            Set.ncard_coe_finset, card_edgeFinset_pathGraph (by omega)]
        omega
    · obtain ⟨e⟩ := hcyc
      have hi : (centralGraph G).indepDominationNumber = Fintype.card V - 1 :=
        (Iso.centralGraph e).indepDominationNumber_eq.trans
          (indepDominationNumber_centralGraph_cycleGraph hn)
      have hm_val : G.edgeSet.ncard = Fintype.card V := by
        rw [Iso.ncard_edgeSet_eq e, ← (cycleGraph (Fintype.card V)).coe_edgeFinset,
          Set.ncard_coe_finset, card_edgeFinset_cycleGraph hn]
      omega
  · rintro ⟨e⟩
    have hp3_star : pathGraph 3 = starGraph (1 : Fin 3) := by
      ext x y; fin_cases x <;> fin_cases y <;> decide
    have hi_p3 : (centralGraph (pathGraph 3)).indepDominationNumber = 2 :=
      hp3_star ▸ indepDominationNumber_centralGraph_starGraph (by simp) (1 : Fin 3)
    have hm_p3 : (pathGraph 3).edgeSet.ncard = 2 := by
      rw [← (pathGraph 3).coe_edgeFinset, Set.ncard_coe_finset,
        card_edgeFinset_pathGraph (by decide)]
    rw [(Iso.centralGraph e).indepDominationNumber_eq, Iso.ncard_edgeSet_eq e, hi_p3, hm_p3]

end ExtremalCharacterizations

end Papers.arxiv_2609_16357
