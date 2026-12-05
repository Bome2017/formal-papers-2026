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

public import Papers.arxiv_2601_09174.EssentialCore
public import Mathlib.Combinatorics.SimpleGraph.Acyclic

import PaperLib.Combinatorics.ExtremalGraphTheory.MaximalIndepCount
import Mathlib.Combinatorics.SimpleGraph.Bipartite
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.Eigenspace.Matrix
import TauCeti.Combinatorics.SimpleGraph.CycleGraph

/-!
# Essential Core Specialization to Simple Graphs

Formalizes the `2`-uniform simple-graph specialization of the essential core and Remark
 from Section 4 of Kauê Cardoso, "Line Multigraphs of General Hypergraphs"
(`arXiv:2601.09174v2`, `Line_Arxiv.tex` lines 520–522), strictly inside
`namespace Papers.arxiv_2601_09174` under standard Lean axioms.

## Main declarations

* `essentialCoreGraph`, `essentialCoreInducedSimpleGraph`,
  `essentialCoreInducedSimpleGraph_degree_eq`, `two_le_degree_essentialCoreInducedSimpleGraph`,
  `card_vertexSet_le_card_edgeSet_essentialCore`, `connected_essentialCoreInducedSimpleGraph`:
  simple graph induced by `essentialCore G.toHypergraph`.
* `essentialCore_toHypergraph_eq_bot_of_isTree`, `isTree_rootMultiplicity_neg_two_eq_zero`,
  `essentialCore_toHypergraph_eq_bot_iff_isTree`: finite trees collapse to `⊥` with `-2`
  multiplicity `0`.
* `not_isBipartite_cycleGraph_of_odd`, `odd_cycleGraph_rootMultiplicity_neg_two_eq_zero`,
  `odd_cycleGraph_linearIndependent_cols`: odd cycles are non-bipartite with `-2` multiplicity `0`.
* `rootMultiplicity_neg_two_toHypergraph_eq_zero_iff`, `two_neg_lt_eigenvalues_toHypergraph_iff`,
  `rootMultiplicity_neg_two_toHypergraph_eq_zero_iff_isTree_or_unicyclic_odd`,
  `two_neg_lt_eigenvalues_toHypergraph_iff_isTree_or_unicyclic_odd`: Remark
  characterizations of `-2` multiplicity `0` and `∀ u, -2 < λ_u` via `essentialCore = ⊥` or odd
  cycles, and directly via `G.IsTree ∨ (G.Connected ∧ G.edgeFinset.card = Fintype.card V ∧
  ¬ G.IsBipartite)`.

## Source correspondence

Source file: `Line_Arxiv.tex` (Section 4, ,
lines 520–522): `essentialCore_toHypergraph_eq_bot_iff_isTree`,
`rootMultiplicity_neg_two_toHypergraph_eq_zero_iff`, `two_neg_lt_eigenvalues_toHypergraph_iff`,
`rootMultiplicity_neg_two_toHypergraph_eq_zero_iff_isTree_or_unicyclic_odd`, and
`two_neg_lt_eigenvalues_toHypergraph_iff_isTree_or_unicyclic_odd`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2601_09174

open scoped Finset Hypergraph Matrix Polynomial

/-! ### Graph (`2`-Uniform) Essential Core Characterization (Remark ) -/

section GraphEssentialCore

variable {V : Type*}

/-- The simple graph on `V` with edges `{u, v} ∈ E(essentialCore G.toHypergraph)`. -/
noncomputable def essentialCoreGraph (G : SimpleGraph V) : SimpleGraph V where
  Adj u v := ({u, v} : Set V) ∈ E(essentialCore G.toHypergraph)
  symm := ⟨fun _ _ h ↦ by rwa [Set.pair_comm]⟩
  loopless := ⟨fun v h ↦ by
    obtain ⟨a, b, hab, heq⟩ := (essentialCore_isSubhypergraph G.toHypergraph).2 h
    have ha : a ∈ ({v, v} : Set V) := heq ▸ Set.mem_insert a {b}
    have hb : b ∈ ({v, v} : Set V) := heq ▸ Set.mem_insert_of_mem a (Set.mem_singleton b)
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, or_self] at ha hb
    exact hab.ne (ha.trans hb.symm)⟩

/-- Adjacency characterization for `essentialCoreGraph`. -/
@[simp, grind =] theorem essentialCoreGraph_adj (G : SimpleGraph V) (u v : V) :
    (essentialCoreGraph G).Adj u v ↔ ({u, v} : Set V) ∈ E(essentialCore G.toHypergraph) :=
  Iff.rfl

/-- `essentialCoreGraph G` equals `SimpleGraph.fromEdgeSet` of the pairs in
`E(essentialCore G.toHypergraph)`. -/
theorem essentialCoreGraph_eq_fromEdgeSet (G : SimpleGraph V) :
    essentialCoreGraph G = SimpleGraph.fromEdgeSet
      {s : Sym2 V | ∃ u v, s = s(u, v) ∧ ({u, v} : Set V) ∈ E(essentialCore G.toHypergraph)} := by
  ext u v; simp only [essentialCoreGraph_adj, SimpleGraph.fromEdgeSet_adj, Set.mem_ofPred_eq, ne_eq]
  refine ⟨fun huv ↦ ⟨⟨u, v, rfl, huv⟩, (essentialCoreGraph G).ne_of_adj huv⟩,
    fun ⟨⟨a, b, hab, ha⟩, _⟩ ↦ ?_⟩
  rcases Sym2.eq_iff.mp hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  exacts [ha, by rwa [Set.pair_comm]]

/-- `essentialCoreGraph G` is a spanning subgraph of `G`. -/
theorem essentialCoreGraph_le (G : SimpleGraph V) : essentialCoreGraph G ≤ G := fun _ _ huv ↦
  SimpleGraph.pair_mem_toHypergraph_edgeSet_iff.mp
    ((essentialCore_isSubhypergraph G.toHypergraph).2 huv)

/-- The simple graph induced by `essentialCoreGraph G` on `V(essentialCore G.toHypergraph)`. -/
noncomputable def essentialCoreInducedSimpleGraph (G : SimpleGraph V) :
    SimpleGraph V(essentialCore G.toHypergraph) :=
  (essentialCoreGraph G).induce V(essentialCore G.toHypergraph)

/-- Adjacency characterization for `essentialCoreInducedSimpleGraph G`. -/
@[simp, grind =] theorem essentialCoreInducedSimpleGraph_adj (G : SimpleGraph V)
    (u v : V(essentialCore G.toHypergraph)) :
    (essentialCoreInducedSimpleGraph G).Adj u v ↔
      ({u.1, v.1} : Set V) ∈ E(essentialCore G.toHypergraph) := Iff.rfl

private lemma pair_inj_left {α : Type*} {v w₁ w₂ : α} (h : ({v, w₁} : Set α) = {v, w₂}) :
    w₁ = w₂ := by
  have h1 : w₁ ∈ ({v, w₂} : Set α) := by rw [← h]; exact Set.mem_insert_of_mem v rfl
  have h2 : w₂ ∈ ({v, w₁} : Set α) := by rw [h]; exact Set.mem_insert_of_mem v rfl
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h1 h2
  rcases h1 with rfl | rfl <;> rcases h2 with h2 | h2 <;> simp [h2]

/-- Vertex degrees in `essentialCoreInducedSimpleGraph G` equal hypergraph degrees in
`essentialCore G.toHypergraph`. -/
theorem essentialCoreInducedSimpleGraph_degree_eq (G : SimpleGraph V)
    [Fintype V(essentialCore G.toHypergraph)] [DecidableRel (essentialCoreInducedSimpleGraph G).Adj]
    (v : V(essentialCore G.toHypergraph)) :
    (essentialCoreInducedSimpleGraph G).degree v = (essentialCore G.toHypergraph).degree v.1 := by
  rw [← (essentialCoreInducedSimpleGraph G).card_neighborFinset_eq_degree,
    ← Set.ncard_coe_finset, SimpleGraph.coe_neighborFinset, Hypergraph.degree_def]
  refine Set.ncard_congr (fun w _ ↦ ({v.1, w.1} : Set V))
    (fun w hw ↦ ⟨hw, Set.mem_insert v.1 {w.1}⟩) (fun _ _ _ _ h ↦ Subtype.ext (pair_inj_left h))
    fun e ⟨he, hv⟩ ↦ ?_
  obtain ⟨a, b, -, rfl⟩ := (essentialCore_isSubhypergraph G.toHypergraph).2 he
  rcases hv with hva | hvb
  · have ha : a = v.1 := hva.symm; subst ha
    exact ⟨⟨b, (essentialCore G.toHypergraph).mem_vertexSet_of_mem_edgeSet he (by simp)⟩, he, rfl⟩
  · have hb : b = v.1 := (Set.mem_singleton_iff.mp hvb).symm; subst hb
    have he' : {v.1, a} ∈ E(essentialCore G.toHypergraph) := by rwa [Set.pair_comm]
    exact ⟨⟨a, (essentialCore G.toHypergraph).mem_vertexSet_of_mem_edgeSet he' (by simp)⟩,
      he', Set.pair_comm _ _⟩

/-- Every vertex in `essentialCoreInducedSimpleGraph G` has degree at least `2`. -/
theorem two_le_degree_essentialCoreInducedSimpleGraph [Finite V] (G : SimpleGraph V)
    [Fintype V(essentialCore G.toHypergraph)] [DecidableRel (essentialCoreInducedSimpleGraph G).Adj]
    (v : V(essentialCore G.toHypergraph)) : 2 ≤ (essentialCoreInducedSimpleGraph G).degree v := by
  rw [essentialCoreInducedSimpleGraph_degree_eq]
  exact two_le_degree_essentialCore_of_finite_vertexSet (Set.toFinite _) v.2

private lemma card_edgeFinset_essentialCoreInducedSimpleGraph_eq
    (G : SimpleGraph V) [Fintype V(essentialCore G.toHypergraph)]
    [DecidableRel (essentialCoreInducedSimpleGraph G).Adj]
    [Fintype E(essentialCore G.toHypergraph)] :
    #(essentialCoreInducedSimpleGraph G).edgeFinset =
      Fintype.card E(essentialCore G.toHypergraph) := by
  let f : Sym2 V(essentialCore G.toHypergraph) → Set V := fun s ↦ {x | ∃ u ∈ s, u.1 = x}
  have hf_pair : ∀ u v : V(essentialCore G.toHypergraph), f s(u, v) = {u.1, v.1} := fun u v ↦ by
    ext x; simp only [f, Set.mem_ofPred_eq, Sym2.mem_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
    exact ⟨fun ⟨w, hw, hx⟩ ↦ hw.imp (fun h ↦ hx ▸ congrArg Subtype.val h)
      (fun h ↦ hx ▸ congrArg Subtype.val h),
      fun hx ↦ hx.elim (fun h ↦ ⟨u, Or.inl rfl, h.symm⟩) (fun h ↦ ⟨v, Or.inr rfl, h.symm⟩)⟩
  have hf_inj : Function.Injective f := fun s₁ s₂ heq ↦ Sym2.ext fun u ↦ by
    have h := Set.ext_iff.mp heq u.1; simp only [f, Set.mem_ofPred_eq] at h
    exact ⟨fun hu ↦ by obtain ⟨w, hw, hw1⟩ := h.mp ⟨u, hu, rfl⟩; exact (Subtype.ext hw1) ▸ hw,
      fun hu ↦ by obtain ⟨w, hw, hw1⟩ := h.mpr ⟨u, hu, rfl⟩; exact (Subtype.ext hw1) ▸ hw⟩
  refine Finset.card_bij (fun s hs ↦ ⟨f s, by
      induction s using Sym2.ind with
      | _ u v => rw [hf_pair u v]; exact SimpleGraph.mem_edgeFinset.mp hs⟩)
    (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ hf_inj (Subtype.mk.inj h)) fun e _ ↦ ?_
  obtain ⟨a, b, -, heq⟩ := (essentialCore_isSubhypergraph G.toHypergraph).2 e.2
  have ha : a ∈ V(essentialCore G.toHypergraph) :=
    (essentialCore G.toHypergraph).mem_vertexSet_of_mem_edgeSet e.2 (heq ▸ by simp)
  have hb : b ∈ V(essentialCore G.toHypergraph) :=
    (essentialCore G.toHypergraph).mem_vertexSet_of_mem_edgeSet e.2 (heq ▸ by simp)
  exact ⟨s(⟨a, ha⟩, ⟨b, hb⟩), SimpleGraph.mem_edgeFinset.mpr
    (show ({a, b} : Set V) ∈ E(essentialCore G.toHypergraph) from heq ▸ e.2),
    Subtype.ext ((hf_pair ⟨a, ha⟩ ⟨b, hb⟩).trans heq.symm)⟩

/-- In a finite simple graph `G`, `|V*| ≤ |E*|`. -/
theorem card_vertexSet_le_card_edgeSet_essentialCore [Finite V] (G : SimpleGraph V)
    [Fintype V(essentialCore G.toHypergraph)] [Fintype E(essentialCore G.toHypergraph)] :
    Fintype.card V(essentialCore G.toHypergraph) ≤
      Fintype.card E(essentialCore G.toHypergraph) := by
  classical
  have hhand := (essentialCoreInducedSimpleGraph G).sum_degrees_eq_twice_card_edges
  have hle : 2 * Fintype.card V(essentialCore G.toHypergraph) ≤
      ∑ v : V(essentialCore G.toHypergraph), (essentialCoreInducedSimpleGraph G).degree v := by
    rw [← Finset.card_univ, mul_comm, ← smul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_le_sum fun v _ ↦ two_le_degree_essentialCoreInducedSimpleGraph G v
  rw [hhand, card_edgeFinset_essentialCoreInducedSimpleGraph_eq] at hle; omega

private lemma isPath_exists_other_edge_of_mem {G : SimpleGraph V} {a b : V}
    {p : G.Walk a b} (hp : p.IsPath) {s : Sym2 V} (hs : s ∈ p.edges)
    {w : V} (hw : w ∈ s) (hwa : w ≠ a) (hwb : w ≠ b) : ∃ s' ∈ p.edges, s' ≠ s ∧ w ∈ s' := by
  induction p with
  | nil => simp at hs
  | @cons a c b hq q ih =>
    simp only [SimpleGraph.Walk.edges_cons, List.mem_cons] at hs ⊢
    have ha_nmem : a ∉ q.support := by
      have hnd := hp.support_nodup; rw [SimpleGraph.Walk.support_cons, List.nodup_cons] at hnd
      exact hnd.1
    rcases hs with rfl | hs_q
    · have hwc : w = c := (Sym2.mem_iff.mp hw).elim (fun h ↦ absurd h hwa) id
      cases q with
      | nil => exact absurd hwc hwb
      | @cons c d b hr r =>
        refine ⟨s(c, d), Or.inr List.mem_cons_self, fun heq ↦ ?_, hwc ▸ Sym2.mem_mk_left c d⟩
        rcases Sym2.mem_iff.mp (heq ▸ Sym2.mem_mk_left a c : a ∈ s(c, d)) with hca | hda
        · exact ha_nmem (hca ▸ (SimpleGraph.Walk.cons hr r).start_mem_support)
        · exact ha_nmem (List.mem_cons_of_mem _ (hda ▸ r.start_mem_support))
    · by_cases hwc : w = c
      · refine ⟨s(a, c), Or.inl rfl, fun heq ↦ ?_, hwc ▸ Sym2.mem_mk_right a c⟩
        exact ha_nmem (q.mem_support_of_mem_edges hs_q (heq ▸ Sym2.mem_mk_left a c))
      · obtain ⟨s', hs'_q, hne, hws'⟩ := ih hp.of_cons hs_q hwc hwb
        exact ⟨s', Or.inr hs'_q, hne, hws'⟩

private lemma toHypergraph_maxRank_eq_two {G : SimpleGraph V} (hE : G.edgeSet.Nonempty) :
    G.toHypergraph.maxRank = 2 := by
  obtain ⟨s, hs⟩ := hE
  induction s using Sym2.ind with
  | _ u v =>
    exact G.toHypergraph_isUniform.maxRank_eq
      ⟨{u, v}, SimpleGraph.pair_mem_toHypergraph_edgeSet_iff.mpr hs⟩

/-- When `G` is connected with nonempty edge set and nonempty essential core,
`essentialCoreInducedSimpleGraph G` is connected. -/
theorem connected_essentialCoreInducedSimpleGraph {G : SimpleGraph V} (hconn : G.Connected)
    (hE : G.edgeSet.Nonempty) (hne : E(essentialCore G.toHypergraph).Nonempty) :
    (essentialCoreInducedSimpleGraph G).Connected := by
  have hneV : Nonempty V(essentialCore G.toHypergraph) := by
    obtain ⟨e, he⟩ := hne
    obtain ⟨a, b, -, rfl⟩ := (essentialCore_isSubhypergraph G.toHypergraph).2 he
    exact ⟨⟨a, (essentialCore G.toHypergraph).mem_vertexSet_of_mem_edgeSet he (by simp)⟩⟩
  refine ⟨fun x y ↦ ?_⟩
  obtain ⟨p, hp⟩ := hconn.exists_isPath x.1 y.1
  let P : Set (Set V) := {e : Set V | ∃ u v, s(u, v) ∈ p.edges ∧ e = {u, v}}
  have hP_unif : essentialCoreEdges G.toHypergraph ∪ P ⊆ E(uniformCore G.toHypergraph) := by
    rintro e (he | ⟨u, v, huv, rfl⟩)
    · exact essentialCoreEdges_subset_uniformCore G.toHypergraph he
    · rw [mem_uniformCore_edgeSet_iff, toHypergraph_maxRank_eq_two hE]
      have hadj : G.Adj u v := p.edges_subset_edgeSet huv
      exact ⟨SimpleGraph.pair_mem_toHypergraph_edgeSet_iff.mpr hadj, Set.ncard_pair hadj.ne⟩
  have hP_dc : IsDoublyCovering (essentialCoreEdges G.toHypergraph ∪ P) := by
    rw [isDoublyCovering_iff]
    intro e he w hwe
    by_cases hw_core : w ∈ V(essentialCore G.toHypergraph)
    · rw [essentialCore_vertexSet] at hw_core; obtain ⟨e₀, he₀, hwe₀⟩ := hw_core
      obtain ⟨f, hf, hfe, hwf⟩ :=
        (isDoublyCovering_iff _).mp (isDoublyCovering_essentialCoreEdges G.toHypergraph)
          e₀ he₀ w hwe₀
      by_cases he₀e : e₀ = e
      · exact ⟨f, Or.inl hf, he₀e ▸ hfe, hwf⟩
      · exact ⟨e₀, Or.inl he₀, he₀e, hwe₀⟩
    · have he_nmem : e ∉ essentialCoreEdges G.toHypergraph :=
        fun hc ↦ hw_core ((essentialCore_vertexSet G.toHypergraph) ▸ Set.mem_sUnion_of_mem hwe hc)
      obtain ⟨u, v, huv, rfl⟩ := he.resolve_left he_nmem
      have hws : w ∈ s(u, v) := by rcases hwe with rfl | rfl <;> simp
      obtain ⟨s', hs', hne_s, hws'⟩ := isPath_exists_other_edge_of_mem hp huv hws
        (fun h ↦ hw_core (h ▸ x.2)) (fun h ↦ hw_core (h ▸ y.2))
      induction s' using Sym2.ind with
      | _ u' v' =>
        refine ⟨{u', v'}, Or.inr ⟨u', v', hs', rfl⟩,
          fun hpair ↦ hne_s (Sym2.ext fun z ↦ by simpa using Set.ext_iff.mp hpair z), ?_⟩
        rcases Sym2.mem_iff.mp hws' with rfl | rfl <;> simp
  have hP_sub : P ⊆ E(essentialCore G.toHypergraph) := by
    rw [essentialCore_edgeSet]; exact fun e he ↦ subset_essentialCoreEdges hP_unif hP_dc (Or.inr he)
  have hwalk : ∀ {a b : V} (q : G.Walk a b),
      (∀ u v, s(u, v) ∈ q.edges → ({u, v} : Set V) ∈ E(essentialCore G.toHypergraph)) →
      ∀ (ha : a ∈ V(essentialCore G.toHypergraph)) (hb : b ∈ V(essentialCore G.toHypergraph)),
        (essentialCoreInducedSimpleGraph G).Reachable ⟨a, ha⟩ ⟨b, hb⟩ := by
    intro a b q hq ha hb; induction q with
    | nil => cases Subsingleton.elim ha hb; exact SimpleGraph.Reachable.refl _
    | @cons a c b _ _ ih =>
      have hac := hq a c List.mem_cons_self
      have hc : c ∈ V(essentialCore G.toHypergraph) :=
        (essentialCore G.toHypergraph).mem_vertexSet_of_mem_edgeSet hac (by simp)
      exact (show (essentialCoreInducedSimpleGraph G).Adj ⟨a, ha⟩ ⟨c, hc⟩ from hac).reachable
        |>.trans (ih (fun u v huv ↦ hq u v (List.mem_cons_of_mem _ huv)) hc hb)
  exact hwalk p (fun u v huv ↦ hP_sub ⟨u, v, huv, rfl⟩) x.2 y.2

private lemma exists_edge_end_of_ne {G : SimpleGraph V} {y w : V} (r : G.Walk y w)
    (hne : y ≠ w) : ∃ z : V, s(z, w) ∈ r.edges := by
  induction r with
  | nil => exact absurd rfl hne
  | @cons y u w _ r' ih =>
    by_cases huw : u = w
    · subst huw; exact ⟨y, List.mem_cons_self⟩
    · obtain ⟨z, hz⟩ := ih huw; exact ⟨z, List.mem_cons_of_mem _ hz⟩

private lemma walk_isCycle_edges_doublyCovering {G : SimpleGraph V} {v₀ : V}
    {c : G.Walk v₀ v₀} (hc : c.IsCycle) :
    IsDoublyCovering {e : Set V | ∃ u v, s(u, v) ∈ c.edges ∧ e = {u, v}} := by
  classical
  rw [isDoublyCovering_iff]
  rintro e ⟨u, v, huv, rfl⟩ w hw
  have hw_supp : w ∈ c.support :=
    c.mem_support_of_mem_edges huv (by rcases hw with rfl | rfl <;> simp)
  let c' := c.rotate w hw_supp
  have hc' : c'.IsCycle := (SimpleGraph.Walk.isCycle_rotate hw_supp).mpr hc
  have hmem_perm := (SimpleGraph.Walk.rotate_edges c w hw_supp).perm
  cases hc_match : c' with
  | nil => exact absurd hc_match hc'.ne_nil
  | @cons _ b _ hab q =>
    have hnd : (SimpleGraph.Walk.cons hab q).edges.Nodup := hc_match ▸ hc'.isTrail.edges_nodup
    rw [SimpleGraph.Walk.edges_cons, List.nodup_cons] at hnd
    obtain ⟨z, hz⟩ := exists_edge_end_of_ne q hab.ne.symm
    have hne : s(w, b) ≠ s(z, w) := fun h ↦ hnd.1 (h ▸ hz)
    have he₁ : s(w, b) ∈ c.edges := hmem_perm.subset (by
      change s(w, b) ∈ c'.edges; rw [hc_match]; exact List.mem_cons_self)
    have he₂ : s(z, w) ∈ c.edges := hmem_perm.subset (by
      change s(z, w) ∈ c'.edges; rw [hc_match]; exact List.mem_cons_of_mem _ hz)
    by_cases h1 : ({w, b} : Set V) = {u, v}
    · exact ⟨{z, w}, ⟨z, w, he₂, rfl⟩, fun h2 ↦ hne
        (Sym2.ext fun x ↦ by simpa using Set.ext_iff.mp (h1.trans h2.symm) x), by simp⟩
    · exact ⟨{w, b}, ⟨w, b, he₁, rfl⟩, h1, by simp⟩

/-- If `G` is a finite tree, then `essentialCore G.toHypergraph = ⊥`. -/
theorem essentialCore_toHypergraph_eq_bot_of_isTree [Finite V] {G : SimpleGraph V}
    (hT : G.IsTree) : essentialCore G.toHypergraph = ⊥ := by
  rw [essentialCore_eq_bot_iff, ← essentialCore_edgeSet]; by_contra hne
  obtain ⟨e, he⟩ := Set.nonempty_iff_ne_empty.mpr hne
  obtain ⟨a, b, -, rfl⟩ := (essentialCore_isSubhypergraph G.toHypergraph).2 he
  have _ : Nonempty V(essentialCore G.toHypergraph) :=
    ⟨⟨a, (essentialCore G.toHypergraph).mem_vertexSet_of_mem_edgeSet he (Set.mem_insert a {b})⟩⟩
  have _ : Fintype V(essentialCore G.toHypergraph) := Fintype.ofFinite _
  have _ : Fintype E(essentialCore G.toHypergraph) := Fintype.ofFinite _
  have hcard : Nat.card V(essentialCore G.toHypergraph) ≤
      (essentialCoreInducedSimpleGraph G).edgeSet.ncard := by
    classical
    rw [Nat.card_eq_fintype_card, ← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset,
      card_edgeFinset_essentialCoreInducedSimpleGraph_eq]
    exact card_vertexSet_le_card_edgeSet_essentialCore G
  obtain ⟨_, c, hc⟩ := SimpleGraph.exists_isCycle_of_card_le hcard
  exact hT.isAcyclic (c.map ⟨Subtype.val, fun huv ↦ (essentialCoreGraph_le G) huv⟩)
    (hc.map Subtype.val_injective)

private lemma isEmpty_lineMultigraph_of_edgeSet_empty {G : SimpleGraph V} (h0 : G.edgeSet = ∅) :
    IsEmpty (Graph.vertexSet (lineMultigraph G.toHypergraph)) := by
  have _ : IsEmpty E(G.toHypergraph) := Set.isEmpty_coe_sort.mpr
    (Set.eq_empty_iff_forall_notMem.mpr fun e ⟨u, v, huv, _⟩ ↦
      Set.eq_empty_iff_forall_notMem.mp h0 s(u, v) huv)
  exact (lineMultigraphVertexEquiv G.toHypergraph).isEmpty

/-- For any finite tree `G`, `-2` has root multiplicity `0` in
`A(lineMultigraph G.toHypergraph)`. -/
theorem isTree_rootMultiplicity_neg_two_eq_zero [Finite V] {G : SimpleGraph V}
    [Fintype (Graph.vertexSet (lineMultigraph G.toHypergraph))]
    [DecidableEq (Graph.vertexSet (lineMultigraph G.toHypergraph))] (hT : G.IsTree) :
    (graphAdjMatrix (lineMultigraph G.toHypergraph) ℝ).charpoly.rootMultiplicity (-2) = 0 := by
  classical
  have _ : Fintype E(essentialCore G.toHypergraph) := Fintype.ofFinite _
  have _ : Finite V(G.toHypergraph) := Set.toFinite _
  have _ : IsEmpty E(essentialCore G.toHypergraph) := by
    rw [essentialCore_toHypergraph_eq_bot_of_isTree hT]; exact Set.isEmpty_coe_sort.mpr rfl
  rcases G.edgeSet.eq_empty_or_nonempty with hG0 | hGne
  · have _ := isEmpty_lineMultigraph_of_edgeSet_empty hG0
    rw [Polynomial.eq_one_of_monic_natDegree_zero (Matrix.charpoly_monic _)
      (by rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_eq_zero]),
      ← Polynomial.C_1, Polynomial.rootMultiplicity_C]
  · have hrank : -(G.toHypergraph.maxRank : ℝ) = -2 := by
      rw [toHypergraph_maxRank_eq_two hGne]; norm_num
    rw [← hrank, rootMultiplicity_neg_maxRank_eq, Fintype.card_eq_zero, Nat.zero_sub]

/-- A finite connected simple graph `G` is a tree iff `essentialCore G.toHypergraph = ⊥`. -/
theorem essentialCore_toHypergraph_eq_bot_iff_isTree [Finite V] {G : SimpleGraph V}
    (hconn : G.Connected) : essentialCore G.toHypergraph = ⊥ ↔ G.IsTree := by
  refine ⟨fun hbot ↦ ⟨hconn, fun _ c hc ↦ ?_⟩, essentialCore_toHypergraph_eq_bot_of_isTree⟩
  obtain ⟨e, he⟩ := c.edges.exists_mem_of_ne_nil (by simp [hc.not_nil])
  have hE : G.edgeSet.Nonempty := ⟨e, c.edges_subset_edgeSet he⟩
  have hF_core := subset_essentialCoreEdges (H := G.toHypergraph) (by
    rintro _ ⟨u, v, huv, rfl⟩
    rw [mem_uniformCore_edgeSet_iff, toHypergraph_maxRank_eq_two hE]
    have hadj : G.Adj u v := c.edges_subset_edgeSet huv
    exact ⟨SimpleGraph.pair_mem_toHypergraph_edgeSet_iff.mpr hadj, Set.ncard_pair hadj.ne⟩)
    (walk_isCycle_edges_doublyCovering hc)
  induction e using Sym2.ind with
  | _ a b =>
    have hmem := hF_core ⟨a, b, he, rfl⟩
    rwa [(essentialCore_eq_bot_iff G.toHypergraph).mp hbot] at hmem

private lemma walk_alternating_sign_of_adj_add_eq_zero {W : Type*} {G : SimpleGraph W}
    {z : W → ℝ} (hz : ∀ u v : W, G.Adj u v → z u + z v = 0)
    {a b : W} (q : G.Walk a b) : z b = (-1 : ℝ) ^ q.length * z a := by
  induction q with
  | nil => simp
  | @cons a c b hq _ ih =>
    have hzc : z c = -z a := by linarith [hz a c hq]
    rw [ih, hzc, SimpleGraph.Walk.length_cons, pow_succ]; ring

private lemma exists_odd_closed_walk_of_connected_not_isBipartite {W : Type*} {G : SimpleGraph W}
    (hconn : G.Connected) (hnb : ¬ G.IsBipartite) :
    ∃ (v₀ : W) (w : G.Walk v₀ v₀), Odd w.length := by
  obtain ⟨v₀⟩ := hconn.nonempty; by_contra! hall
  let p : ∀ v : W, G.Walk v₀ v := fun v ↦ (hconn v₀ v).some
  refine hnb ⟨SimpleGraph.Coloring.mk (fun v ↦ if (p v).length % 2 = 0 then (0 : Fin 2) else 1)
    fun {u v} huv ↦ ?_⟩
  have hw := hall v₀ ((p u).append (.cons huv (p v).reverse))
  rw [SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_cons,
    SimpleGraph.Walk.length_reverse] at hw
  obtain ⟨k, hk⟩ := even_iff_two_dvd.mp hw
  split_ifs with h1 h2 <;> first | decide | omega

/-- `SimpleGraph.cycleGraph m` is not bipartite when `3 ≤ m` and `Odd m`. -/
theorem not_isBipartite_cycleGraph_of_odd {m : ℕ} (hm3 : 3 ≤ m) (hodd : Odd m) :
    ¬ (SimpleGraph.cycleGraph m).IsBipartite := by
  rintro ⟨col⟩; obtain ⟨k, rfl⟩ : ∃ k : ℕ, m = k + 3 := ⟨m - 3, by omega⟩
  have hstep : ∀ {a b : Fin (k + 3)} (q : (SimpleGraph.cycleGraph (k + 3)).Walk a b),
      (col a = col b ↔ Even q.length) := by
    intro a b q; induction q with
    | nil => simp
    | @cons x y z hxy _ ih =>
      have hfin : ∀ c₁ c₂ c₃ : Fin 2, c₁ ≠ c₂ → ((c₁ = c₃) ↔ ¬ (c₂ = c₃)) := by decide
      rw [SimpleGraph.Walk.length_cons, Nat.even_add_one, hfin _ _ (col z) (col.valid hxy), ih]
  have hev := (hstep (SimpleGraph.cycleGraph.cycle k)).mp rfl
  rw [SimpleGraph.cycleGraph.length_cycle] at hev; exact (Nat.not_even_iff_odd.mpr hodd) hev

private lemma transpose_incidenceMatrix_mulVec_eq_zero_iff_of_adj
    (H : Hypergraph V) [Fintype V(H)] {K : SimpleGraph V(H)}
    (h_edge : ∀ e : E(H), ∃ u v : V(H), u ≠ v ∧ (e : Set V) = {u.1, v.1} ∧ K.Adj u v)
    (h_mem : ∀ u v : V(H), K.Adj u v → ({u.1, v.1} : Set V) ∈ E(H)) (z : V(H) → ℝ) :
    (hypergraphIncidenceMatrix H ℝ)ᵀ *ᵥ z = 0 ↔ ∀ u v : V(H), K.Adj u v → z u + z v = 0 := by
  have hsum : ∀ (e : E(H)) (u v : V(H)), u ≠ v → (e : Set V) = {u.1, v.1} →
      ((hypergraphIncidenceMatrix H ℝ)ᵀ *ᵥ z) e = z u + z v := by
    classical
    intro e u v huv he; simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
    have hsub : ∑ w : V(H), hypergraphIncidenceMatrix H ℝ w e * z w =
        ∑ w ∈ ({u, v} : Finset V(H)), hypergraphIncidenceMatrix H ℝ w e * z w := by
      refine (Finset.sum_subset (Finset.subset_univ _) fun w _ hnot ↦ ?_).symm
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
      rw [hypergraphIncidenceMatrix_apply_of_notMem H ℝ (by
        rw [he]; rintro (h1 | h2); exacts [hnot.1 (Subtype.ext h1), hnot.2 (Subtype.ext h2)]),
        zero_mul]
    rw [hsub, Finset.sum_pair huv,
      hypergraphIncidenceMatrix_apply_of_mem H ℝ (he ▸ Set.mem_insert u.1 {v.1}),
      hypergraphIncidenceMatrix_apply_of_mem H ℝ (he ▸ Set.mem_insert_of_mem u.1 rfl),
      one_mul, one_mul]
  refine ⟨fun hz u v huv ↦ ?_, fun hz ↦ funext fun e ↦ ?_⟩
  · have h0 := congrFun hz ⟨{u.1, v.1}, h_mem u v huv⟩
    rwa [hsum ⟨{u.1, v.1}, h_mem u v huv⟩ u v (K.ne_of_adj huv) rfl] at h0
  · obtain ⟨u, v, huv, he, hadj⟩ := h_edge e; rw [hsum e u v huv he]; exact hz u v hadj

private lemma transpose_incidenceMatrix_essentialCore_mulVec_eq_zero_iff
    (G : SimpleGraph V) [Fintype V(essentialCore G.toHypergraph)]
    (z : V(essentialCore G.toHypergraph) → ℝ) :
    (hypergraphIncidenceMatrix (essentialCore G.toHypergraph) ℝ)ᵀ *ᵥ z = 0 ↔
      ∀ u v : V(essentialCore G.toHypergraph),
        (essentialCoreInducedSimpleGraph G).Adj u v → z u + z v = 0 :=
  transpose_incidenceMatrix_mulVec_eq_zero_iff_of_adj (essentialCore G.toHypergraph)
    (fun e ↦ by
      obtain ⟨a, b, hab, he⟩ := (essentialCore_isSubhypergraph G.toHypergraph).2 e.2
      have ha : a ∈ V(essentialCore G.toHypergraph) :=
        (essentialCore G.toHypergraph).mem_vertexSet_of_mem_edgeSet e.2 (he ▸ by simp)
      have hb : b ∈ V(essentialCore G.toHypergraph) :=
        (essentialCore G.toHypergraph).mem_vertexSet_of_mem_edgeSet e.2 (he ▸ by simp)
      exact ⟨⟨a, ha⟩, ⟨b, hb⟩, fun h ↦ hab.ne (congrArg Subtype.val h), he,
        show ({a, b} : Set V) ∈ E(essentialCore G.toHypergraph) from he ▸ e.2⟩)
    (fun _ _ h ↦ h) z

private lemma finrank_ker_transpose_eq_one_of_adj_isBipartite {H : Hypergraph V}
    [Fintype V(H)] {K : SimpleGraph V(H)} (hK : K.Connected) (hbip : K.IsBipartite)
    (hker : ∀ z : V(H) → ℝ,
      (hypergraphIncidenceMatrix H ℝ)ᵀ *ᵥ z = 0 ↔ ∀ u v : V(H), K.Adj u v → z u + z v = 0) :
    Module.finrank ℝ (LinearMap.ker (hypergraphIncidenceMatrix H ℝ)ᵀ.mulVecLin) = 1 := by
  obtain ⟨col⟩ := hbip; obtain ⟨v₀⟩ := hK.nonempty
  let z₀ : V(H) → ℝ := fun v ↦ if col v = 0 then 1 else -1
  have hz₀_ne : z₀ ≠ 0 := fun hz ↦ by
    have h := congrFun hz v₀; dsimp [z₀] at h; split_ifs at h <;> norm_num at h
  have hz₀_ker : z₀ ∈ LinearMap.ker (hypergraphIncidenceMatrix H ℝ)ᵀ.mulVecLin := by
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, hker]
    intro u v huv
    have h01 : ∀ a b : Fin 2, a ≠ b → (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) := by decide
    rcases h01 (col u) (col v) (col.valid huv) with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [z₀, h1, h2]
  have hpos : 0 < Module.finrank ℝ (LinearMap.ker (hypergraphIncidenceMatrix H ℝ)ᵀ.mulVecLin) :=
    Module.finrank_pos_iff_exists_ne_zero.mpr
      ⟨⟨z₀, hz₀_ker⟩, fun h ↦ hz₀_ne (congrArg Subtype.val h)⟩
  have hle : Module.finrank ℝ (LinearMap.ker (hypergraphIncidenceMatrix H ℝ)ᵀ.mulVecLin) ≤ 1 := by
    refine finrank_le_one ⟨z₀, hz₀_ker⟩ fun w ↦ ?_
    have hz₀_v₀ : z₀ v₀ ≠ 0 := by dsimp [z₀]; split_ifs <;> norm_num
    let c : ℝ := w.1 v₀ / z₀ v₀
    refine ⟨c, Subtype.ext ?_⟩
    have hd_ker := (w - c • ⟨z₀, hz₀_ker⟩).2
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, hker] at hd_ker
    have hd_v₀ : (w - c • ⟨z₀, hz₀_ker⟩).1 v₀ = 0 := by
      simp only [Submodule.coe_sub, Submodule.coe_smul, Pi.sub_apply, Pi.smul_apply,
        smul_eq_mul, c, div_mul_cancel₀ _ hz₀_v₀, sub_self]
    ext x; obtain ⟨q⟩ := hK v₀ x
    have hdx := walk_alternating_sign_of_adj_add_eq_zero hd_ker q
    rw [hd_v₀, mul_zero] at hdx
    simp only [Submodule.coe_sub, Submodule.coe_smul, Pi.sub_apply, Pi.smul_apply,
      smul_eq_mul] at hdx ⊢
    exact (sub_eq_zero.mp hdx).symm
  omega

private lemma ker_transpose_eq_bot_of_adj_not_isBipartite {H : Hypergraph V}
    [Fintype V(H)] {K : SimpleGraph V(H)} (hK : K.Connected)
    (hnb : ¬ K.IsBipartite) (hker : ∀ z : V(H) → ℝ,
      (hypergraphIncidenceMatrix H ℝ)ᵀ *ᵥ z = 0 ↔ ∀ u v : V(H), K.Adj u v → z u + z v = 0) :
    LinearMap.ker (hypergraphIncidenceMatrix H ℝ)ᵀ.mulVecLin = ⊥ := by
  rw [Submodule.eq_bot_iff]; intro z hz
  rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, hker] at hz
  obtain ⟨v₀, w, hodd⟩ := exists_odd_closed_walk_of_connected_not_isBipartite hK hnb
  have hw_eq := walk_alternating_sign_of_adj_add_eq_zero hz w; rw [Odd.neg_one_pow hodd] at hw_eq
  have hz₀ : z v₀ = 0 := by linarith
  ext u; obtain ⟨q⟩ := hK v₀ u
  rw [walk_alternating_sign_of_adj_add_eq_zero hz q, hz₀, mul_zero]; rfl

private lemma cycleGraph_toHypergraph_maxRank_eq_two {m : ℕ} (hm3 : 3 ≤ m) :
    (SimpleGraph.cycleGraph m).toHypergraph.maxRank = 2 := by
  let _ : NeZero m := ⟨by omega⟩
  exact (SimpleGraph.cycleGraph m).toHypergraph_isUniform.maxRank_eq
    ⟨{0, 1}, SimpleGraph.pair_mem_toHypergraph_edgeSet_iff.mpr
      (by simpa using TauCeti.cycleGraph_adj_add_one hm3 0)⟩

private lemma essentialCore_cycleGraph_eq {m : ℕ} (hm3 : 3 ≤ m) :
    essentialCore (SimpleGraph.cycleGraph m).toHypergraph =
      (SimpleGraph.cycleGraph m).toHypergraph := by
  let _ : NeZero m := ⟨by omega⟩
  have hne : E((SimpleGraph.cycleGraph m).toHypergraph).Nonempty :=
    ⟨{0, 1}, SimpleGraph.pair_mem_toHypergraph_edgeSet_iff.mpr
      (by simpa using TauCeti.cycleGraph_adj_add_one hm3 0)⟩
  have hself_V : ⋃₀ E((SimpleGraph.cycleGraph m).toHypergraph) = Set.univ := by
    ext v; simp only [Set.mem_sUnion, Set.mem_univ, iff_true]
    exact ⟨{v, v + 1}, SimpleGraph.pair_mem_toHypergraph_edgeSet_iff.mpr
      (TauCeti.cycleGraph_adj_add_one hm3 v), Set.mem_insert v _⟩
  have hdc : IsDoublyCovering E((SimpleGraph.cycleGraph m).toHypergraph) := by
    rw [isDoublyCovering_iff_forall_two_le_degree
      ((SimpleGraph.cycleGraph m).toHypergraph.finite_edgeSet_of_finite_vertexSet Set.finite_univ)
      Set.Subset.rfl]
    intro v _
    rw [(SimpleGraph.cycleGraph m).toHypergraph.edgeInduce_edgeSet_self hself_V,
      toHypergraph_degree_eq]
    obtain ⟨k, rfl⟩ : ∃ k : ℕ, m = k + 3 := ⟨m - 3, by omega⟩
    rw [SimpleGraph.cycleGraph_degree_three_le]
  have hcore_eq : essentialCoreEdges (SimpleGraph.cycleGraph m).toHypergraph =
      E((SimpleGraph.cycleGraph m).toHypergraph) :=
    Set.Subset.antisymm (essentialCoreEdges_subset_edgeSet _)
      (subset_essentialCoreEdges (by rw [uniformCore_edgeSet_eq_of_isUniform
        (SimpleGraph.cycleGraph m).toHypergraph_isUniform hne]) hdc)
  ext x
  · rw [essentialCore_vertexSet, hcore_eq, hself_V, SimpleGraph.toHypergraph_vertexSet]
  · rw [essentialCore_edgeSet, hcore_eq]

private noncomputable def essentialCoreCycleIso {m : ℕ} (hm3 : 3 ≤ m) :
    essentialCoreInducedSimpleGraph (SimpleGraph.cycleGraph m) ≃g SimpleGraph.cycleGraph m :=
  { toFun := Subtype.val
    invFun := fun v ↦ ⟨v, (essentialCore_cycleGraph_eq hm3).symm ▸ Set.mem_univ v⟩
    left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
    map_rel_iff' := fun {u v} ↦ by
      change (SimpleGraph.cycleGraph m).Adj u.1 v.1 ↔
        ({u.1, v.1} : Set (Fin m)) ∈ E(essentialCore (SimpleGraph.cycleGraph m).toHypergraph)
      have hedge : E(essentialCore (SimpleGraph.cycleGraph m).toHypergraph) =
          E((SimpleGraph.cycleGraph m).toHypergraph) :=
        congrArg Hypergraph.edgeSet (essentialCore_cycleGraph_eq hm3)
      rw [hedge, SimpleGraph.pair_mem_toHypergraph_edgeSet_iff] }

private lemma essentialCore_card_eq_rank_of_iso_odd_cycle [Finite V] {G : SimpleGraph V}
    [Fintype E(essentialCore G.toHypergraph)] {m : ℕ} (hm3 : 3 ≤ m) (hodd : Odd m)
    (φ : essentialCoreInducedSimpleGraph G ≃g SimpleGraph.cycleGraph m) :
    Fintype.card E(essentialCore G.toHypergraph) =
      (hypergraphIncidenceMatrix (essentialCore G.toHypergraph) ℝ).rank := by
  classical
  have _ : Fintype V(essentialCore G.toHypergraph) := Fintype.ofFinite _
  have hconn_core : (essentialCoreInducedSimpleGraph G).Connected := by
    obtain ⟨k, rfl⟩ : ∃ k : ℕ, m = k + 1 := ⟨m - 1, by omega⟩
    exact φ.symm.connected_iff.mp SimpleGraph.connected_cycleGraph_add_one
  have hnb_core : ¬ (essentialCoreInducedSimpleGraph G).IsBipartite := fun ⟨col⟩ ↦
    not_isBipartite_cycleGraph_of_odd hm3 hodd ⟨col.comp φ.symm.toHom⟩
  have hkerT := ker_transpose_eq_bot_of_adj_not_isBipartite hconn_core hnb_core
    (transpose_incidenceMatrix_essentialCore_mulVec_eq_zero_iff G)
  have hrnT := (hypergraphIncidenceMatrix (essentialCore G.toHypergraph) ℝ)ᵀ.mulVecLin
    |>.finrank_range_add_finrank_ker
  rw [hkerT, finrank_bot, add_zero, Module.finrank_fintype_fun_eq_card, ← Matrix.rank,
    Matrix.rank_transpose] at hrnT
  have hdeg : ∀ v : V(essentialCore G.toHypergraph),
      (essentialCoreInducedSimpleGraph G).degree v = 2 := fun v ↦ by
    rw [← φ.degree_eq v]; obtain ⟨k, rfl⟩ : ∃ k : ℕ, m = k + 3 := ⟨m - 3, by omega⟩
    exact SimpleGraph.cycleGraph_degree_three_le
  have hhand := (essentialCoreInducedSimpleGraph G).sum_degrees_eq_twice_card_edges
  simp_rw [hdeg, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm] at hhand
  rw [card_edgeFinset_essentialCoreInducedSimpleGraph_eq] at hhand; omega

private lemma linearIndependent_cols_of_eq {H₁ H₂ : Hypergraph V} (h : H₁ = H₂) :
    (LinearIndependent ℝ fun e : E(H₁) ↦ fun v : V(H₁) ↦ hypergraphIncidenceMatrix H₁ ℝ v e) ↔
      LinearIndependent ℝ fun e : E(H₂) ↦ fun v : V(H₂) ↦ hypergraphIncidenceMatrix H₂ ℝ v e := by
  subst h; rfl

/-- On an odd cycle `cycleGraph m` (`3 ≤ m`, `Odd m`), `-2` has multiplicity `0` in
`A(lineMultigraph (cycleGraph m).toHypergraph).charpoly`. -/
theorem odd_cycleGraph_rootMultiplicity_neg_two_eq_zero {m : ℕ} (hm3 : 3 ≤ m) (hodd : Odd m)
    [Fintype (Graph.vertexSet (lineMultigraph (SimpleGraph.cycleGraph m).toHypergraph))]
    [DecidableEq (Graph.vertexSet (lineMultigraph (SimpleGraph.cycleGraph m).toHypergraph))] :
    (graphAdjMatrix
      (lineMultigraph (SimpleGraph.cycleGraph m).toHypergraph) ℝ).charpoly.rootMultiplicity (-2) =
      0 := by
  classical
  let _ : Fintype E(essentialCore (SimpleGraph.cycleGraph m).toHypergraph) := Fintype.ofFinite _
  have hrank : -((SimpleGraph.cycleGraph m).toHypergraph.maxRank : ℝ) = -2 := by
    rw [cycleGraph_toHypergraph_maxRank_eq_two hm3]; norm_num
  rw [← hrank, rootMultiplicity_neg_maxRank_eq,
    essentialCore_card_eq_rank_of_iso_odd_cycle hm3 hodd (essentialCoreCycleIso hm3), Nat.sub_self]

/-- On an odd cycle `cycleGraph m` (`3 ≤ m`, `Odd m`), `B((cycleGraph m).toHypergraph)` has
linearly independent columns over `ℝ`. -/
theorem odd_cycleGraph_linearIndependent_cols {m : ℕ} (hm3 : 3 ≤ m) (hodd : Odd m) :
    LinearIndependent ℝ fun e : E((SimpleGraph.cycleGraph m).toHypergraph) ↦
      fun v : V((SimpleGraph.cycleGraph m).toHypergraph) ↦
        hypergraphIncidenceMatrix (SimpleGraph.cycleGraph m).toHypergraph ℝ v e := by
  classical
  have hrank : -((SimpleGraph.cycleGraph m).toHypergraph.maxRank : ℝ) = -2 := by
    rw [cycleGraph_toHypergraph_maxRank_eq_two hm3]; norm_num
  have hnr : ¬ ((graphAdjMatrix (lineMultigraph (SimpleGraph.cycleGraph m).toHypergraph) ℝ).charpoly
      |>.IsRoot (-((SimpleGraph.cycleGraph m).toHypergraph.maxRank : ℝ))) := by
    rw [hrank, ← Polynomial.rootMultiplicity_pos (Matrix.charpoly_monic _).ne_zero,
      odd_cycleGraph_rootMultiplicity_neg_two_eq_zero hm3 hodd]; exact Nat.not_lt_zero 0
  exact (linearIndependent_cols_of_eq (essentialCore_cycleGraph_eq hm3)).mp
    (not_not.mp ((neg_maxRank_isRoot_charpoly_iff_not_linearIndependent_cols _).not.mp hnr))

private lemma not_pathGraph_all_degree_two {n : ℕ}
    (hdeg : ∀ v : Fin n, (SimpleGraph.pathGraph n).degree v = 2) : n = 0 := by
  by_contra hn; let v₀ : Fin n := ⟨0, Nat.pos_of_ne_zero hn⟩
  have hle : (SimpleGraph.pathGraph n).degree v₀ ≤ 1 := by
    rw [← (SimpleGraph.pathGraph n).card_neighborFinset_eq_degree]
    by_cases h2 : 2 ≤ n
    · refine Finset.card_le_one.mpr fun a ha b hb ↦ ?_
      rw [SimpleGraph.mem_neighborFinset, SimpleGraph.pathGraph_adj] at ha hb
      ext; simp [v₀] at ha hb; omega
    · have hn1 : n = 1 := by omega
      subst hn1; exact Finset.card_le_one.mpr fun a _ b _ ↦ Subsingleton.elim a b
  have h2 := hdeg v₀; omega

/-- **Remark  characterization**: for a finite connected simple graph `G` with
nonempty edge set, `-2` has root multiplicity `0` in `A(lineMultigraph G.toHypergraph).charpoly` iff
`essentialCore G.toHypergraph = ⊥` or `essentialCoreInducedSimpleGraph G` is isomorphic to an odd
cycle `cycleGraph m` (`3 ≤ m`, `Odd m`). -/
theorem rootMultiplicity_neg_two_toHypergraph_eq_zero_iff [Finite V] {G : SimpleGraph V}
    [Fintype (Graph.vertexSet (lineMultigraph G.toHypergraph))]
    [DecidableEq (Graph.vertexSet (lineMultigraph G.toHypergraph))]
    (hconn : G.Connected) (hE : G.edgeSet.Nonempty) :
    (graphAdjMatrix (lineMultigraph G.toHypergraph) ℝ).charpoly.rootMultiplicity (-2) = 0 ↔
      essentialCore G.toHypergraph = ⊥ ∨
        ∃ m : ℕ, 3 ≤ m ∧ Odd m ∧
          Nonempty (essentialCoreInducedSimpleGraph G ≃g SimpleGraph.cycleGraph m) := by
  classical
  have _ : Fintype V(essentialCore G.toHypergraph) := Fintype.ofFinite _
  have _ : Fintype E(essentialCore G.toHypergraph) := Fintype.ofFinite _
  have hrank : -(G.toHypergraph.maxRank : ℝ) = -2 := by
    rw [toHypergraph_maxRank_eq_two hE]; norm_num
  rw [← hrank, rootMultiplicity_neg_maxRank_eq]
  constructor
  · intro hzero
    rcases E(essentialCore G.toHypergraph).eq_empty_or_nonempty with hemp | hneE
    · exact Or.inl
        ((essentialCore_eq_bot_iff G.toHypergraph).mpr (by rwa [← essentialCore_edgeSet]))
    · right
      have hconn_core := connected_essentialCoreInducedSimpleGraph hconn hE hneE
      have hrnT := (hypergraphIncidenceMatrix (essentialCore G.toHypergraph) ℝ)ᵀ.mulVecLin
        |>.finrank_range_add_finrank_ker
      rw [Module.finrank_fintype_fun_eq_card, ← Matrix.rank, Matrix.rank_transpose] at hrnT
      have hle := card_vertexSet_le_card_edgeSet_essentialCore G
      have hnb_core : ¬ (essentialCoreInducedSimpleGraph G).IsBipartite := fun hbip ↦ by
        have hker1 := finrank_ker_transpose_eq_one_of_adj_isBipartite hconn_core hbip
          (transpose_incidenceMatrix_essentialCore_mulVec_eq_zero_iff G)
        omega
      rw [ker_transpose_eq_bot_of_adj_not_isBipartite hconn_core hnb_core
          (transpose_incidenceMatrix_essentialCore_mulVec_eq_zero_iff G), finrank_bot, add_zero]
        at hrnT
      have hcard_eq : Fintype.card E(essentialCore G.toHypergraph) =
          Fintype.card V(essentialCore G.toHypergraph) := by omega
      have hhand := (essentialCoreInducedSimpleGraph G).sum_degrees_eq_twice_card_edges
      rw [card_edgeFinset_essentialCoreInducedSimpleGraph_eq, hcard_eq] at hhand
      have hdeg2 : ∀ v : V(essentialCore G.toHypergraph),
          (essentialCoreInducedSimpleGraph G).degree v = 2 := fun v ↦ by
        have hge := two_le_degree_essentialCoreInducedSimpleGraph G
        have hsplit := Finset.add_sum_erase Finset.univ
          (fun w ↦ (essentialCoreInducedSimpleGraph G).degree w) (Finset.mem_univ v)
        have hrest : 2 * (Fintype.card V(essentialCore G.toHypergraph) - 1) ≤
            ∑ w ∈ Finset.univ.erase v, (essentialCoreInducedSimpleGraph G).degree w := by
          have h := Finset.sum_le_sum fun w (_ : w ∈ Finset.univ.erase v) ↦ hge w
          rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ v),
            Finset.card_univ, smul_eq_mul, mul_comm] at h; exact h
        have hv := hge v; omega
      rcases SimpleGraph.Connected.nonempty_iso_pathGraph_or_cycleGraph_of_degree_le_two
          hconn_core (fun v ↦ (hdeg2 v).le) with ⟨⟨φ⟩⟩ | ⟨hm3, ⟨φ⟩⟩
      · exfalso
        have hn0 := not_pathGraph_all_degree_two fun v ↦ by rw [← φ.symm.degree_eq v, hdeg2]
        have hpos := @Fintype.card_pos _ _ hconn_core.nonempty
        omega
      · have hodd : Odd (Fintype.card V(essentialCore G.toHypergraph)) := by
          rw [← Nat.not_even_iff_odd]; intro hev
          let m := Fintype.card V(essentialCore G.toHypergraph)
          have hm1 : 1 < m := lt_of_lt_of_le (by decide) hm3
          let _ : NeZero m := ⟨Nat.ne_of_gt (lt_trans Nat.zero_lt_one hm1)⟩
          have hstep : ∀ x : Fin m, (x + 1).val % 2 ≠ x.val % 2 := fun x ↦ by
            rw [Fin.val_add, show (1 : Fin m).val = 1 from Nat.mod_eq_of_lt hm1,
              Nat.mod_mod_of_dvd _ (even_iff_two_dvd.mp hev)]; omega
          refine hnb_core ⟨SimpleGraph.Coloring.mk (fun v ↦ if (φ v).val % 2 = 0 then 0 else 1)
            fun {u v} huv ↦ ?_⟩
          have hne : (φ u).val % 2 ≠ (φ v).val % 2 := by
            rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj (φ.map_rel_iff.mpr huv)
              with h | h
            · rw [h]; exact (hstep (φ u)).symm
            · rw [h]; exact hstep (φ v)
          split_ifs <;> simp_all
        exact ⟨Fintype.card V(essentialCore G.toHypergraph), hm3, hodd, ⟨φ⟩⟩
  · rintro (hbot | ⟨m, hm3, hodd, ⟨φ⟩⟩)
    · have _ : IsEmpty E(essentialCore G.toHypergraph) := by
        rw [hbot]; exact Set.isEmpty_coe_sort.mpr rfl
      rw [Fintype.card_eq_zero, Nat.zero_sub]
    · rw [essentialCore_card_eq_rank_of_iso_odd_cycle hm3 hodd φ, Nat.sub_self]

private lemma two_neg_lt_eigenvalues_iff_rootMultiplicity_eq_zero [Finite V]
    {G : SimpleGraph V} [Fintype (Graph.vertexSet (lineMultigraph G.toHypergraph))]
    [DecidableEq (Graph.vertexSet (lineMultigraph G.toHypergraph))] (hE : G.edgeSet.Nonempty) :
    (∀ u : Graph.vertexSet (lineMultigraph G.toHypergraph),
        -2 < (isHermitian_graphAdjMatrix (lineMultigraph G.toHypergraph) ℝ).eigenvalues u) ↔
      (graphAdjMatrix (lineMultigraph G.toHypergraph) ℝ).charpoly.rootMultiplicity (-2) = 0 := by
  have hrank : -(G.toHypergraph.maxRank : ℝ) = -2 := by
    rw [toHypergraph_maxRank_eq_two hE]; norm_num
  have hiff : (∀ u,
      -2 < (isHermitian_graphAdjMatrix (lineMultigraph G.toHypergraph) ℝ).eigenvalues u) ↔
      ¬ (graphAdjMatrix (lineMultigraph G.toHypergraph) ℝ).charpoly.IsRoot (-2) := by
    rw [isHermitian_charpoly_isRoot_iff_exists_eigenvalue
      (isHermitian_graphAdjMatrix (lineMultigraph G.toHypergraph) ℝ) (-2)]
    push Not; exact forall_congr' fun u ↦ ⟨fun hlt heq ↦ hlt.ne' heq,
      fun hne ↦ lt_of_le_of_ne (hrank ▸ maxRank_neg_le_eigenvalues (Set.toFinite _) u) hne.symm⟩
  rw [hiff, ← Polynomial.rootMultiplicity_pos (Matrix.charpoly_monic _).ne_zero,
    Nat.not_lt, Nat.le_zero]

/-- Strict lower-bound characterization: all eigenvalues of `lineMultigraph G.toHypergraph` exceed
`-2` iff `essentialCore G.toHypergraph = ⊥` or `essentialCoreInducedSimpleGraph G` is an odd
cycle. -/
theorem two_neg_lt_eigenvalues_toHypergraph_iff [Finite V] {G : SimpleGraph V}
    [Fintype (Graph.vertexSet (lineMultigraph G.toHypergraph))]
    [DecidableEq (Graph.vertexSet (lineMultigraph G.toHypergraph))]
    (hconn : G.Connected) (hE : G.edgeSet.Nonempty) :
    (∀ u : Graph.vertexSet (lineMultigraph G.toHypergraph),
        -2 < (isHermitian_graphAdjMatrix (lineMultigraph G.toHypergraph) ℝ).eigenvalues u) ↔
      essentialCore G.toHypergraph = ⊥ ∨
        ∃ m : ℕ, 3 ≤ m ∧ Odd m ∧
          Nonempty (essentialCoreInducedSimpleGraph G ≃g SimpleGraph.cycleGraph m) :=
  (two_neg_lt_eigenvalues_iff_rootMultiplicity_eq_zero hE).trans
    (rootMultiplicity_neg_two_toHypergraph_eq_zero_iff hconn hE)

private lemma card_edgeSet_toHypergraph_eq_card_edgeFinset (G : SimpleGraph V)
    [Fintype G.edgeSet] [Fintype E(G.toHypergraph)] :
    Fintype.card E(G.toHypergraph) = G.edgeFinset.card := by
  let f : G.edgeSet → E(G.toHypergraph) := fun s ↦ ⟨{x : V | x ∈ s.1}, by
    rcases s with ⟨q, hq⟩; induction q using Sym2.ind with
    | _ u v => rw [SimpleGraph.toHypergraph_edgeSet]
               exact ⟨u, v, G.mem_edgeSet.mp hq, by ext x; simp [Sym2.mem_iff]⟩⟩
  have hbij : Function.Bijective f :=
    ⟨fun _ _ h ↦ Subtype.ext (Sym2.ext fun x ↦ by simpa using Set.ext_iff.mp (Subtype.mk.inj h) x),
      fun ⟨e, he⟩ ↦ by
        rw [SimpleGraph.toHypergraph_edgeSet] at he; obtain ⟨u, v, huv, rfl⟩ := he
        exact ⟨⟨s(u, v), G.mem_edgeSet.mpr huv⟩, Subtype.ext (by ext x; simp [f, Sym2.mem_iff])⟩⟩
  rw [SimpleGraph.edgeFinset_card]; exact (Fintype.card_of_bijective hbij).symm

private lemma card_vertexSet_toHypergraph_eq [Fintype V] (G : SimpleGraph V)
    [Fintype V(G.toHypergraph)] : Fintype.card V(G.toHypergraph) = Fintype.card V :=
  Fintype.card_congr
    (Equiv.subtypeUnivEquiv fun v ↦ SimpleGraph.toHypergraph_vertexSet G ▸ Set.mem_univ v)

private lemma connected_empty_edgeSet_isTree {G : SimpleGraph V} (hconn : G.Connected)
    (h0 : G.edgeSet = ∅) : G.IsTree :=
  let _ : Subsingleton V := ⟨fun a b ↦ by
    obtain ⟨w⟩ := hconn a b; cases w with
    | nil => rfl
    | cons hac _ =>
      exact False.elim (Set.eq_empty_iff_forall_notMem.mp h0 _ (G.mem_edgeSet.mpr hac))⟩
  ⟨hconn, SimpleGraph.IsAcyclic.of_subsingleton⟩

private lemma graph_reindex_mulVec_comp {α β : Type*} [Fintype α] [Fintype β]
    (A : Matrix β β ℝ) (e : β ≃ α) (x : α → ℝ) :
    A *ᵥ (x ∘ e) = (A.reindex e e *ᵥ x) ∘ e := by
  ext u; simp only [Matrix.mulVec, dotProduct, Matrix.reindex_apply, Matrix.submatrix_apply,
    Function.comp_apply, Equiv.symm_apply_apply]
  exact Fintype.sum_equiv e _ _ fun w ↦ by rw [Equiv.symm_apply_apply]

private lemma rootMultiplicity_neg_two_toHypergraph_eq_finrank_ker [Finite V]
    {G : SimpleGraph V} [Fintype (Graph.vertexSet (lineMultigraph G.toHypergraph))]
    [DecidableEq (Graph.vertexSet (lineMultigraph G.toHypergraph))]
    [Fintype E(G.toHypergraph)] (hE : G.edgeSet.Nonempty) :
    (graphAdjMatrix (lineMultigraph G.toHypergraph) ℝ).charpoly.rootMultiplicity (-2) =
      Module.finrank ℝ (LinearMap.ker (hypergraphIncidenceMatrix G.toHypergraph ℝ).mulVecLin) := by
  have _ : Finite V(G.toHypergraph) := Set.toFinite _
  have hmax : -(G.toHypergraph.maxRank : ℝ) = (-2 : ℝ) := by
    rw [toHypergraph_maxRank_eq_two hE]; norm_num
  let ev := lineMultigraphVertexEquiv G.toHypergraph
  let e : LinearMap.ker (hypergraphIncidenceMatrix G.toHypergraph ℝ).mulVecLin ≃ₗ[ℝ]
      Module.End.eigenspace (graphAdjMatrix (lineMultigraph G.toHypergraph) ℝ).mulVecLin (-2) :=
    { toFun := fun y ↦ ⟨y.1 ∘ ev, by
        rw [Module.End.mem_eigenspace_iff, Matrix.mulVecLin_apply, graph_reindex_mulVec_comp]
        have hAy := (neg_maxRank_mulVec_lineMultigraph_iff G.toHypergraph y.1).mpr
          ⟨LinearMap.mem_ker.mp y.2, fun e hlt ↦ by
            have h2 := G.toHypergraph_isUniform.ncard_eq e.2
            have hmr := toHypergraph_maxRank_eq_two hE; omega⟩
        rw [hmax] at hAy; ext u; exact congrFun hAy (ev u)⟩
      invFun := fun z ↦ ⟨z.1 ∘ ev.symm, by
        have hz := Module.End.mem_eigenspace_iff.mp z.2; rw [Matrix.mulVecLin_apply] at hz
        have hcomp : z.1 = (z.1 ∘ ev.symm) ∘ ev := by ext u; simp
        rw [hcomp, graph_reindex_mulVec_comp] at hz
        have hAz : (graphAdjMatrix (lineMultigraph G.toHypergraph) ℝ).reindex ev ev *ᵥ
              (z.1 ∘ ev.symm) = -(G.toHypergraph.maxRank : ℝ) • (z.1 ∘ ev.symm) := by
          rw [hmax]; ext e; simpa using congrFun hz (ev.symm e)
        exact LinearMap.mem_ker.mpr
          ((neg_maxRank_mulVec_lineMultigraph_iff G.toHypergraph _).mp hAz).1⟩
      map_add' := fun _ _ ↦ Subtype.ext (by ext _; rfl)
      map_smul' := fun _ _ ↦ Subtype.ext (by ext _; rfl)
      left_inv := fun _ ↦ Subtype.ext (by ext _; simp)
      right_inv := fun _ ↦ Subtype.ext (by ext _; simp) }
  rw [isHermitian_rootMultiplicity_eq_finrank_eigenspace
    (isHermitian_graphAdjMatrix (lineMultigraph G.toHypergraph) ℝ) (-2), e.finrank_eq]

private def toHypergraphInduceIso (G : SimpleGraph V) : G.induce V(G.toHypergraph) ≃g G where
  toEquiv := Equiv.subtypeUnivEquiv fun v ↦ SimpleGraph.toHypergraph_vertexSet G ▸ Set.mem_univ v
  map_rel_iff' := Iff.rfl

private lemma transpose_incidenceMatrix_toHypergraph_mulVec_eq_zero_iff
    (G : SimpleGraph V) [Fintype V(G.toHypergraph)]
    (z : V(G.toHypergraph) → ℝ) :
    (hypergraphIncidenceMatrix G.toHypergraph ℝ)ᵀ *ᵥ z = 0 ↔
      ∀ u v : V(G.toHypergraph), (G.induce V(G.toHypergraph)).Adj u v → z u + z v = 0 :=
  transpose_incidenceMatrix_mulVec_eq_zero_iff_of_adj G.toHypergraph
    (K := G.induce V(G.toHypergraph)) (fun ⟨e, he⟩ ↦ by
      rw [SimpleGraph.toHypergraph_edgeSet] at he; obtain ⟨u, v, huv, rfl⟩ := he
      exact ⟨⟨u, SimpleGraph.toHypergraph_vertexSet G ▸ Set.mem_univ u⟩,
        ⟨v, SimpleGraph.toHypergraph_vertexSet G ▸ Set.mem_univ v⟩,
        fun h ↦ huv.ne (congrArg Subtype.val h), rfl, huv⟩)
    (fun _ _ huv ↦ SimpleGraph.pair_mem_toHypergraph_edgeSet_iff.mpr huv) z

/-- **Remark  direct graph characterization**: for any finite connected simple
graph `G`, `-2` has root multiplicity `0` in `A(lineMultigraph G.toHypergraph).charpoly` iff `G`
is a tree or an odd-unicyclic graph (`G.Connected ∧ G.edgeFinset.card = Fintype.card V ∧
¬ G.IsBipartite`). -/
theorem rootMultiplicity_neg_two_toHypergraph_eq_zero_iff_isTree_or_unicyclic_odd
    [Fintype V] {G : SimpleGraph V} [Fintype G.edgeSet]
    [Fintype (Graph.vertexSet (lineMultigraph G.toHypergraph))]
    [DecidableEq (Graph.vertexSet (lineMultigraph G.toHypergraph))] (hconn : G.Connected) :
    (graphAdjMatrix (lineMultigraph G.toHypergraph) ℝ).charpoly.rootMultiplicity (-2) = 0 ↔
      G.IsTree ∨ (G.Connected ∧ G.edgeFinset.card = Fintype.card V ∧ ¬ G.IsBipartite) := by
  classical
  have _ : Fintype V(G.toHypergraph) := Fintype.ofFinite _
  have _ : Fintype E(G.toHypergraph) := Fintype.ofFinite _
  rcases G.edgeSet.eq_empty_or_nonempty with hG0 | hGne
  · have hT := connected_empty_edgeSet_isTree hconn hG0
    exact ⟨fun _ ↦ Or.inl hT, fun _ ↦ isTree_rootMultiplicity_neg_two_eq_zero hT⟩
  · let B := hypergraphIncidenceMatrix G.toHypergraph ℝ
    have hmult := rootMultiplicity_neg_two_toHypergraph_eq_finrank_ker hGne
    have hrnB := B.mulVecLin.finrank_range_add_finrank_ker
    have hrnBT := Bᵀ.mulVecLin.finrank_range_add_finrank_ker
    rw [Module.finrank_fintype_fun_eq_card, ← Matrix.rank,
      card_edgeSet_toHypergraph_eq_card_edgeFinset] at hrnB
    rw [Module.finrank_fintype_fun_eq_card, ← Matrix.rank, Matrix.rank_transpose,
      card_vertexSet_toHypergraph_eq] at hrnBT
    have htree_iff : G.IsTree ↔ G.Connected ∧ G.edgeFinset.card + 1 = Fintype.card V := by
      rw [SimpleGraph.isTree_iff_connected_and_card, Nat.card_eq_fintype_card,
        Nat.card_eq_fintype_card, SimpleGraph.card_edgeSet]
    have hle_vert := hconn.card_vert_le_card_edgeSet_add_one
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, SimpleGraph.card_edgeSet] at hle_vert
    let iso := toHypergraphInduceIso G
    have hconnK : (G.induce V(G.toHypergraph)).Connected := iso.connected_iff.mpr hconn
    have hkerK := transpose_incidenceMatrix_toHypergraph_mulVec_eq_zero_iff G
    rw [hmult]; by_cases hbip : G.IsBipartite
    · obtain ⟨col⟩ := hbip
      have hkerT := finrank_ker_transpose_eq_one_of_adj_isBipartite hconnK
        ⟨col.comp iso.toHom⟩ hkerK
      rw [hkerT] at hrnBT
      have hiff_eq : Module.finrank ℝ (LinearMap.ker B.mulVecLin) = 0 ↔ G.IsTree := by
        rw [htree_iff, and_iff_right hconn]; exact ⟨fun _ ↦ by omega, fun _ ↦ by omega⟩
      exact hiff_eq.trans ⟨Or.inl, fun h ↦ h.elim id fun ⟨_, _, hnb⟩ ↦ absurd ⟨col⟩ hnb⟩
    · have hnbK : ¬ (G.induce V(G.toHypergraph)).IsBipartite :=
        fun ⟨c⟩ ↦ hbip ⟨c.comp iso.symm.toHom⟩
      have hkerT := ker_transpose_eq_bot_of_adj_not_isBipartite hconnK hnbK hkerK
      rw [hkerT, finrank_bot, add_zero] at hrnBT
      have hnot_tree : ¬ G.IsTree := fun hT ↦ hbip hT.isBipartite
      have hiff_eq : Module.finrank ℝ (LinearMap.ker B.mulVecLin) = 0 ↔
          G.edgeFinset.card = Fintype.card V := ⟨fun _ ↦ by omega, fun _ ↦ by omega⟩
      rw [hiff_eq]
      exact ⟨fun h ↦ Or.inr ⟨hconn, h, hbip⟩,
        fun h ↦ h.elim (fun hT ↦ absurd hT hnot_tree) fun ⟨_, hcard, _⟩ ↦ hcard⟩

/-- Strict lower-bound Remark  characterization: all eigenvalues of
`lineMultigraph G.toHypergraph` exceed `-2` iff `G` is a tree or an odd-unicyclic graph. -/
theorem two_neg_lt_eigenvalues_toHypergraph_iff_isTree_or_unicyclic_odd
    [Fintype V] {G : SimpleGraph V} [Fintype G.edgeSet]
    [Fintype (Graph.vertexSet (lineMultigraph G.toHypergraph))]
    [DecidableEq (Graph.vertexSet (lineMultigraph G.toHypergraph))] (hconn : G.Connected) :
    (∀ u : Graph.vertexSet (lineMultigraph G.toHypergraph),
        -2 < (isHermitian_graphAdjMatrix (lineMultigraph G.toHypergraph) ℝ).eigenvalues u) ↔
      G.IsTree ∨ (G.Connected ∧ G.edgeFinset.card = Fintype.card V ∧ ¬ G.IsBipartite) := by
  rcases G.edgeSet.eq_empty_or_nonempty with hG0 | hGne
  · have hempL := isEmpty_lineMultigraph_of_edgeSet_empty hG0
    exact ⟨fun _ ↦ Or.inl (connected_empty_edgeSet_isTree hconn hG0), fun _ u ↦ hempL.elim u⟩
  · exact (two_neg_lt_eigenvalues_iff_rootMultiplicity_eq_zero hGne).trans
      (rootMultiplicity_neg_two_toHypergraph_eq_zero_iff_isTree_or_unicyclic_odd hconn)

end GraphEssentialCore

end Papers.arxiv_2601_09174
