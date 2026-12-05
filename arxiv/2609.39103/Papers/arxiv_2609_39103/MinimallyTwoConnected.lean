module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rajat Adak, Saraswati Girish Nanoti, "On
   Eternal Connected Vertex Cover", arXiv:2609.39103, https://arxiv.org/abs/2609.39103. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
public import Mathlib.Data.Set.Card
public import TauCeti.Combinatorics.SimpleGraph.Connectivity.VertexConnectivity

import Mathlib.SetTheory.Cardinal.NatCard
import TauCeti.Combinatorics.SimpleGraph.Connectivity.Block
import TauCeti.Combinatorics.SimpleGraph.Connectivity.CommonCycle
import TauCeti.Combinatorics.SimpleGraph.Connectivity.Preservation

/-!
# Minimally 2-Connected Graphs and Plummer's Theorem

This module formalizes minimally 2-vertex-connected graphs and proves the Dirac–Plummer
chordless-cycle characterization together with Plummer's theorem on degree-two vertices on cycles,
completely under standard Lean axioms.

A simple graph `G` is *minimally 2-connected* (`IsMinimallyTwoConnected G`) if `G` is
2-vertex-connected and deleting any edge destroys 2-vertex-connectivity. Following Dirac (1967)
and Plummer (1968), we first show that a 2-vertex-connected finite graph is minimally 2-connected
if and only if every cycle of `G` is chordless. Using block-cut structure in edge-deleted graphs
and strong induction on vertex count via the vertex-expansion construction, we then prove that
every cycle in a minimally 2-connected graph with at least four vertices contains two nonadjacent
vertices of degree two, and hence every cycle in any minimally 2-connected finite graph contains
at least two vertices of degree two. As an immediate consequence, the subgraph induced by the
vertices of degree at least three is acyclic (a forest).

## Main declarations

* `Papers.arxiv_2609_39103.IsMinimallyTwoConnected`: predicate asserting that `G` is
  2-vertex-connected and `G.deleteEdges {e}` is not 2-vertex-connected for every `e ∈ G.edgeSet`.
* `Papers.arxiv_2609_39103.isMinimallyTwoConnected_iff_chordless_cycles`: the Dirac–Plummer
  characterization of minimally 2-connected finite graphs by chordless cycles.
* `Papers.arxiv_2609_39103.IsMinimallyTwoConnected.induce`: every 2-vertex-connected induced
  subgraph of a minimally 2-connected finite graph is minimally 2-connected.
* `Papers.arxiv_2609_39103.IsMinimallyTwoConnected.exists_nonadj_degree_two_mem_isCycle`:
  Plummer's theorem — on at least four vertices, every cycle of a minimally 2-connected graph
  contains two nonadjacent vertices of degree two.
* `Papers.arxiv_2609_39103.IsMinimallyTwoConnected.exists_pair_degree_two_mem_isCycle` and
  `Papers.arxiv_2609_39103.IsMinimallyTwoConnected.two_le_ncard_degree_two_mem_isCycle`:
  every cycle in a minimally 2-connected finite graph contains at least two vertices of degree two.
* `Papers.arxiv_2609_39103.IsMinimallyTwoConnected.induce_three_le_degree_isAcyclic`:
  the induced subgraph on vertices of degree at least three in a minimally 2-connected finite
  graph is acyclic.
* `Papers.arxiv_2609_39103.isMinimallyTwoConnected_completeBipartiteGraph_two_three` and
  `Papers.arxiv_2609_39103.not_isMinimallyTwoConnected_completeGraph_fin_four`: concrete
  benchmark witnesses on $K_{2,3}$ and $K_4$.

## Source correspondence

* `main.tex`, Subsection `minimally-2-connected` (lines 1458–1488),
  together with M. D. Plummer, *On minimal blocks*, Trans. Amer. Math. Soc. 134 (1968), 85–94,
  Corollary 2a, and G. A. Dirac, *Minimally 2-connected graphs*, J. Reine Angew. Math. 228 (1967),
  204–216.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2609_39103

open SimpleGraph

/-! ### Definition and basic properties -/

/-- A simple graph is minimally 2-connected if it is 2-vertex-connected and deleting any edge
destroys 2-vertex-connectivity. -/
def IsMinimallyTwoConnected {V : Type*} (G : SimpleGraph V) : Prop :=
  G.IsVertexConnected 2 ∧ ∀ e ∈ G.edgeSet, ¬(G.deleteEdges {e}).IsVertexConnected 2

/-- Definitional unfolding of `IsMinimallyTwoConnected`. -/
theorem isMinimallyTwoConnected_def {V : Type*} {G : SimpleGraph V} :
    IsMinimallyTwoConnected G ↔
      G.IsVertexConnected 2 ∧ ∀ e ∈ G.edgeSet, ¬(G.deleteEdges {e}).IsVertexConnected 2 :=
  Iff.rfl

/-- Characterization of `IsMinimallyTwoConnected`. -/
@[simp, grind =]
theorem isMinimallyTwoConnected_iff {V : Type*} {G : SimpleGraph V} :
    IsMinimallyTwoConnected G ↔
      G.IsVertexConnected 2 ∧ ∀ e ∈ G.edgeSet, ¬(G.deleteEdges {e}).IsVertexConnected 2 :=
  Iff.rfl

/-- A minimally 2-connected graph is 2-vertex-connected. -/
theorem IsMinimallyTwoConnected.isVertexConnected {V : Type*} {G : SimpleGraph V}
    (hG : IsMinimallyTwoConnected G) : G.IsVertexConnected 2 :=
  hG.1

/-- A minimally 2-connected graph is connected. -/
theorem IsMinimallyTwoConnected.connected {V : Type*} {G : SimpleGraph V}
    (hG : IsMinimallyTwoConnected G) : G.Connected :=
  hG.1.connected (by simp)

/-- A minimally 2-connected finite graph has at least three vertices. -/
theorem IsMinimallyTwoConnected.three_le_natCard {V : Type*} [Finite V] {G : SimpleGraph V}
    (hG : IsMinimallyTwoConnected G) : 3 ≤ Nat.card V :=
  hG.1.add_one_le_natCard

/-- Helper: every vertex in a 2-vertex-connected finite graph has at least two neighbors. -/
private theorem two_le_ncard_neighborSet_of_isVertexConnected {V : Type*} [Finite V]
    {G : SimpleGraph V} (hG : G.IsVertexConnected 2) (v : V) :
    2 ≤ (G.neighborSet v).ncard := by
  classical
  have := Fintype.ofFinite V
  have hcard : 3 ≤ Fintype.card V := by
    simpa [Nat.card_eq_fintype_card] using hG.add_one_le_natCard
  have hnt : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have hle : (2 : ℕ∞) ≤ G.degree v :=
    (isEdgeConnected_iff_le_edgeConnectivity.mp hG.isEdgeConnected).trans
      (G.edgeConnectivity_le_degree v)
  have hdeg : 2 ≤ G.degree v := by exact_mod_cast hle
  rw [← G.card_neighborSet_eq_degree v] at hdeg
  rwa [Set.ncard_eq_toFinset_card', Set.toFinset_card]

/-- Every vertex of a minimally 2-connected finite graph has degree at least two. -/
theorem IsMinimallyTwoConnected.two_le_ncard_neighborSet {V : Type*} [Finite V]
    {G : SimpleGraph V} (hG : IsMinimallyTwoConnected G) (v : V) :
    2 ≤ (G.neighborSet v).ncard :=
  two_le_ncard_neighborSet_of_isVertexConnected hG.1 v

/-- Helper: minimal 2-connectivity transfers along a graph isomorphism. -/
private theorem Iso.isMinimallyTwoConnected_imp {V W : Type*} {G : SimpleGraph V}
    {H : SimpleGraph W} (g : G ≃g H) (hG : IsMinimallyTwoConnected G) :
    IsMinimallyTwoConnected H := by
  obtain ⟨h2, hmin⟩ := hG
  refine ⟨(g.isVertexConnected_iff (k := 2)).mpr h2, fun e he hdel ↦ ?_⟩
  induction e using Sym2.ind with
  | _ u v =>
    have hadj : H.Adj u v := H.mem_edgeSet.mp he
    have hadj' : G.Adj (g.symm u) (g.symm v) := g.symm.map_adj_iff.mpr hadj
    let g' : G.deleteEdges {s(g.symm u, g.symm v)} ≃g H.deleteEdges {s(u, v)} :=
      { toEquiv := g.toEquiv
        map_rel_iff' := fun {a b} ↦ by
          simp only [RelIso.coe_fn_toEquiv, deleteEdges_adj, g.map_adj_iff,
            Set.mem_singleton_iff]
          refine and_congr_right fun _ ↦ not_congr ?_
          constructor
          · intro hs
            simpa using congrArg (Sym2.map g.symm) hs
          · intro hs
            simpa using congrArg (Sym2.map g) hs }
    exact hmin _ (G.mem_edgeSet.mpr hadj') ((g'.isVertexConnected_iff (k := 2)).mp hdel)

/-- Minimal 2-connectivity is invariant under graph isomorphism. -/
theorem Iso.isMinimallyTwoConnected_iff {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (f : G ≃g H) : IsMinimallyTwoConnected H ↔ IsMinimallyTwoConnected G :=
  ⟨Iso.isMinimallyTwoConnected_imp f.symm, Iso.isMinimallyTwoConnected_imp f⟩

/-! ### Dirac–Plummer chordless-cycles characterization -/

/-- Helper: if `x` and `y` remain reachable in `(G.deleteEdges {s(x, y)}).induce sᶜ` whenever
`x, y ∉ s`, then any walk in `G.induce sᶜ` yields reachability in
`(G.deleteEdges {s(x, y)}).induce sᶜ`. -/
private theorem reachable_deleteEdge_induce_of_walk {V : Type*} {G : SimpleGraph V}
    {x y : V} {s : Set V}
    (hxy : ∀ (hx : x ∉ s) (hy : y ∉ s),
      ((G.deleteEdges {s(x, y)}).induce sᶜ).Reachable ⟨x, hx⟩ ⟨y, hy⟩)
    {a b : ↥sᶜ} (p : (G.induce sᶜ).Walk a b) :
    ((G.deleteEdges {s(x, y)}).induce sᶜ).Reachable a b := by
  induction p with
  | nil => exact .rfl
  | @cons u v w huv rest ih =>
    refine (?_ : ((G.deleteEdges {s(x, y)}).induce sᶜ).Reachable u v).trans ih
    have huvG : G.Adj u.1 v.1 := induce_adj.mp huv
    by_cases he : s(u.1, v.1) = s(x, y)
    · rw [Sym2.eq, Sym2.rel_iff'] at he
      rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hxy u.2 v.2
      · exact (hxy v.2 u.2).symm
    · exact Adj.reachable (induce_adj.mpr (deleteEdges_adj.mpr ⟨huvG, by simpa using he⟩))

/-- **Dirac–Plummer chordless-cycles theorem**: a finite simple graph is minimally 2-connected if
and only if it is 2-vertex-connected and every cycle has no chords (every edge of `G` between two
vertices of a cycle already belongs to that cycle). -/
theorem isMinimallyTwoConnected_iff_chordless_cycles {V : Type*} [Finite V] {G : SimpleGraph V} :
    IsMinimallyTwoConnected G ↔
      G.IsVertexConnected 2 ∧
        ∀ (u₀ : V) (c : G.Walk u₀ u₀), c.IsCycle →
          ∀ x ∈ c.support, ∀ y ∈ c.support, G.Adj x y → s(x, y) ∈ c.edges := by
  classical
  constructor
  · rintro ⟨hG2, hmin⟩
    refine ⟨hG2, fun u₀ c hc x hx y hy hadj ↦ ?_⟩
    by_contra hnotmem
    refine hmin s(x, y) (G.mem_edgeSet.mpr hadj) ?_
    rw [isVertexConnected_iff]
    refine ⟨hG2.add_one_le_card, fun s hs a b ↦ ?_⟩
    obtain ⟨wG⟩ := (isVertexConnected_iff.mp hG2).2 hs a b
    refine reachable_deleteEdge_induce_of_walk (fun hxs hys ↦ ?_) wG
    let c' := c.rotate x hx
    have hc' : c'.IsCycle := hc.rotate hx
    have hy' : y ∈ c'.support := (c.mem_support_rotate_iff x hx).mpr hy
    have he' : s(x, y) ∉ c'.edges := fun hm ↦ hnotmem ((c.rotate_edges x hx).mem_iff.mp hm)
    let p := c'.takeUntil y hy'
    let q := (c'.dropUntil y hy').reverse
    have hp_edges : ∀ e ∈ p.edges, e ≠ s(x, y) := fun e he heq ↦
      he' (heq ▸ c'.edges_takeUntil_subset_edges hy' he)
    have hq_edges : ∀ e ∈ q.edges, e ≠ s(x, y) := by
      intro e he heq
      rw [Walk.edges_reverse, List.mem_reverse] at he
      exact he' (heq ▸ c'.edges_dropUntil_subset_edges hy' he)
    let pH : (G.deleteEdges {s(x, y)}).Walk x y :=
      p.toDeleteEdges {s(x, y)} fun e he ↦ by simpa using hp_edges e he
    let qH : (G.deleteEdges {s(x, y)}).Walk x y :=
      q.toDeleteEdges {s(x, y)} fun e he ↦ by simpa using hq_edges e he
    have hpq : pH.InternallyDisjoint qH := by
      rw [Walk.internallyDisjoint_def]
      intro z hzp hzq
      rw [Walk.support_transfer] at hzp hzq
      exact Walk.internallyDisjoint_def.mp
        (hc'.takeUntil_internallyDisjoint_dropUntil_reverse hy') z hzp hzq
    let P : Fin 2 → (G.deleteEdges {s(x, y)}).Walk x y := fun i ↦ if i = 0 then pH else qH
    have hreach2 : (G.deleteEdges {s(x, y)}).IsVertexReachable 2 x y := by
      apply isVertexReachable_of_pairwise_internallyDisjoint (P := P)
      intro i j hij
      by_cases hi : i = 0
      · have hj : j ≠ 0 := fun hj ↦ hij (hi.trans hj.symm)
        simpa [P, hi, hj] using hpq
      · have hj : j = 0 := by omega
        simpa [P, hi, hj] using hpq.symm
    exact isVertexReachable_def.mp hreach2 hs hxs hys
  · rintro ⟨hG2, hchord⟩
    refine ⟨hG2, fun e he hdel ↦ ?_⟩
    induction e using Sym2.ind with
    | _ x y =>
      have hadj : G.Adj x y := G.mem_edgeSet.mp he
      obtain ⟨c, hc, hyc⟩ := hdel.exists_isCycle_mem_support hadj.ne
      let cG : G.Walk x x := c.mapLe (G.deleteEdges_le {s(x, y)})
      have hcG : cG.IsCycle := hc.mapLe _
      have hxcG : x ∈ cG.support := cG.start_mem_support
      have hycG : y ∈ cG.support := by simpa [cG] using hyc
      have he_mem : s(x, y) ∈ cG.edges := hchord x cG hcG x hxcG y hycG hadj
      rw [Walk.edges_mapLe_eq_edges] at he_mem
      have hadjH : (G.deleteEdges {s(x, y)}).Adj x y := c.adj_of_mem_edges he_mem
      exact (deleteEdges_adj.mp hadjH).2 rfl

/-- Every 2-vertex-connected induced subgraph of a minimally 2-connected finite graph is
minimally 2-connected. -/
theorem IsMinimallyTwoConnected.induce {V : Type*} [Finite V] {G : SimpleGraph V}
    (hG : IsMinimallyTwoConnected G) {S : Set V} (hS : (G.induce S).IsVertexConnected 2) :
    IsMinimallyTwoConnected (G.induce S) := by
  rw [isMinimallyTwoConnected_iff_chordless_cycles] at hG ⊢
  refine ⟨hS, fun u₀ c hc x hx y hy hadj ↦ ?_⟩
  let f := (Embedding.induce (G := G) S).toHom
  have hinj : Function.Injective f := Subtype.val_injective
  let cG := c.map f
  have hcG : cG.IsCycle := hc.map hinj
  have hxG : (x : V) ∈ cG.support := by
    rw [Walk.support_map]
    exact List.mem_map_of_mem hx
  have hyG : (y : V) ∈ cG.support := by
    rw [Walk.support_map]
    exact List.mem_map_of_mem hy
  have hadjG : G.Adj x.1 y.1 := induce_adj.mp hadj
  have heG : s(x.1, y.1) ∈ cG.edges := hG.2 u₀.1 cG hcG x.1 hxG y.1 hyG hadjG
  rw [Walk.edges_map, List.mem_map] at heG
  obtain ⟨e, he, heq⟩ := heG
  have hmap_eq : Sym2.map f s(x, y) = Sym2.map f e := heq.symm
  rwa [Sym2.map.injective hinj hmap_eq]

/-! ### Block-cut structure along cycles in edge-deleted graphs -/

/-- Rotating a cycle containing edge `s(x, y)` produces a simple path in
`G.deleteEdges {s(x, y)}` from `x` to `y` with the exact same vertex set as `c`. -/
private theorem exists_path_deleteEdge_of_mem_edges_isCycle {V : Type*} {G : SimpleGraph V}
    {u₀ x y : V} {c : G.Walk u₀ u₀} (hc : c.IsCycle) (he : s(x, y) ∈ c.edges) :
    ∃ P : (G.deleteEdges {s(x, y)}).Walk x y,
      P.IsPath ∧ (∀ v, v ∈ P.support ↔ v ∈ c.support) ∧
        ∀ e ∈ P.edges, e ∈ c.edges ∧ e ≠ s(x, y) := by
  classical
  have hy_mem : y ∈ c.support := c.snd_mem_support_of_mem_edges he
  let d := c.rotate y hy_mem
  have hd : d.IsCycle := hc.rotate hy_mem
  have hed : s(x, y) ∈ d.edges := (c.rotate_edges y hy_mem).mem_iff.mpr he
  cases hd_eq : d with
  | nil => exact (hd.not_nil (hd_eq ▸ Walk.Nil.nil)).elim
  | @cons _ w _ hyw rest =>
    have hcons_cyc : (Walk.cons hyw rest).IsCycle := hd_eq ▸ hd
    obtain ⟨hrest_path, he_not_mem⟩ := (Walk.cons_isCycle_iff rest hyw).mp hcons_cyc
    have hrest_not_nil : ¬rest.Nil := Walk.not_nil_of_isCycle_cons hcons_cyc
    rw [hd_eq, Walk.edges_cons, List.mem_cons] at hed
    rcases hed with hhead | htail
    · have hx_eq : x = w := by
        have hxy : G.Adj x y := c.adj_of_mem_edges he
        have hxmem : x ∈ s(y, w) := hhead ▸ Sym2.mem_mk_left x y
        exact (Sym2.mem_iff.mp hxmem).resolve_left hxy.ne
      subst hx_eq
      have hrest_edges : ∀ e ∈ rest.edges, e ∈ c.edges ∧ e ≠ s(x, y) := by
        intro e her
        refine ⟨(c.rotate_edges y hy_mem).mem_iff.mp ?_, fun heq ↦ he_not_mem ?_⟩
        · change e ∈ d.edges
          rw [hd_eq, Walk.edges_cons, List.mem_cons]
          exact .inr her
        · rwa [Sym2.eq_swap, ← heq]
      let P := rest.toDeleteEdges {s(x, y)} fun e her ↦ by simpa using (hrest_edges e her).2
      refine ⟨P, hrest_path.transfer _, fun v ↦ ?_, fun e heP ↦ ?_⟩
      · rw [Walk.support_transfer, ← c.mem_support_rotate_iff y hy_mem]
        change v ∈ rest.support ↔ v ∈ d.support
        rw [hd_eq, Walk.support_cons, List.mem_cons]
        exact ⟨fun hv ↦ .inr hv, fun hv ↦ hv.elim (fun hvy ↦ hvy ▸ rest.end_mem_support) id⟩
      · rw [Walk.edges_transfer] at heP
        exact hrest_edges e heP
    · have hpen : x = rest.penultimate := by
        rw [Sym2.eq_swap] at htail
        exact hrest_path.eq_penultimate_of_mem_edges htail
      cases hrev_eq : rest.reverse with
      | nil => exact (hrest_not_nil (Walk.nil_reverse.mp (hrev_eq ▸ Walk.Nil.nil))).elim
      | @cons _ z _ hyz q =>
        have hx_eq : x = z := by
          have hsnd : rest.reverse.snd = z := by simp [hrev_eq]
          rw [Walk.snd_reverse] at hsnd
          exact hpen.trans hsnd
        subst hx_eq
        have hrev_cyc : (Walk.cons hyw rest).reverse.IsCycle := hcons_cyc.reverse
        have hrev_walk : (Walk.cons hyw rest).reverse = Walk.cons hyz (q.concat hyw.symm) := by
          rw [Walk.reverse_cons, hrev_eq, Walk.cons_append]
          rfl
        have hq_cyc : (Walk.cons hyz (q.concat hyw.symm)).IsCycle := hrev_walk ▸ hrev_cyc
        obtain ⟨hq_path, hxy_not_mem⟩ := (Walk.cons_isCycle_iff _ hyz).mp hq_cyc
        let R : G.Walk x y := q.concat hyw.symm
        have hR_edges : ∀ e ∈ R.edges, e ∈ c.edges ∧ e ≠ s(x, y) := by
          intro e heR
          refine ⟨(c.rotate_edges y hy_mem).mem_iff.mp ?_, fun heq ↦ hxy_not_mem ?_⟩
          · have he_rev : e ∈ d.reverse.edges := by
              rw [hd_eq, hrev_walk, Walk.edges_cons, List.mem_cons]
              exact .inr heR
            rwa [Walk.edges_reverse, List.mem_reverse] at he_rev
          · rwa [Sym2.eq_swap, ← heq]
        let P := R.toDeleteEdges {s(x, y)} fun e heR ↦ by simpa using (hR_edges e heR).2
        refine ⟨P, hq_path.transfer _, fun v ↦ ?_, fun e heP ↦ ?_⟩
        · rw [Walk.support_transfer, ← c.mem_support_rotate_iff y hy_mem]
          have hsupp_d : v ∈ (c.rotate y hy_mem).support ↔ v ∈ (Walk.cons hyz R).support := by
            change v ∈ d.support ↔ v ∈ (Walk.cons hyz R).support
            rw [← List.mem_reverse, ← Walk.support_reverse, hd_eq, hrev_walk]
          rw [hsupp_d, Walk.support_cons, List.mem_cons]
          exact ⟨fun hv ↦ .inr hv, fun hv ↦ hv.elim (fun hvy ↦ hvy ▸ R.end_mem_support) id⟩
        · rw [Walk.edges_transfer] at heP
          exact hR_edges e heP

/-- Every cut vertex `z` of `G.deleteEdges {s(x, y)}` (where `G` is 2-vertex-connected) is
distinct from `x` and `y` and lies on every walk from `x` to `y` in `G.deleteEdges {s(x, y)}`. -/
private theorem cutVertex_deleteEdge_mem_walk {V : Type*} {G : SimpleGraph V}
    (hG : G.IsVertexConnected 2) {x y z : V}
    (hcut : (G.deleteEdges {s(x, y)}).IsCutVertex z) :
    z ≠ x ∧ z ≠ y ∧ ∀ q : (G.deleteEdges {s(x, y)}).Walk x y, z ∈ q.support := by
  have hpreG : (G.induce ({z}ᶜ : Set V)).Preconnected :=
    (isVertexConnected_iff.mp hG).2 (s := {z}) (by simp)
  rw [isCutVertex_iff_exists_forall_walk_mem_support] at hcut
  obtain ⟨u, w, huz, hwz, -, hall⟩ := hcut
  have hz_ne_x : z ≠ x := by
    rintro rfl
    obtain ⟨p⟩ := hpreG ⟨u, by simpa using huz⟩ ⟨w, by simpa using hwz⟩
    have hpH := reachable_deleteEdge_induce_of_walk (x := z) (y := y)
      (fun hxz _ ↦ (hxz (Set.mem_singleton z)).elim) p
    obtain ⟨p', hp'⟩ := reachable_induce_iff.mp hpH
    exact hp' z (hall p') (Set.mem_singleton z)
  have hz_ne_y : z ≠ y := by
    rintro rfl
    obtain ⟨p⟩ := hpreG ⟨u, by simpa using huz⟩ ⟨w, by simpa using hwz⟩
    have hpH := reachable_deleteEdge_induce_of_walk (x := x) (y := z)
      (fun _ hyz ↦ (hyz (Set.mem_singleton z)).elim) p
    obtain ⟨p', hp'⟩ := reachable_induce_iff.mp hpH
    exact hp' z (hall p') (Set.mem_singleton z)
  refine ⟨hz_ne_x, hz_ne_y, fun q ↦ ?_⟩
  by_contra hzq
  obtain ⟨p⟩ := hpreG ⟨u, by simpa using huz⟩ ⟨w, by simpa using hwz⟩
  have hxy_reach : ∀ (hx : x ∉ ({z} : Set V)) (hy : y ∉ ({z} : Set V)),
      (((G.deleteEdges {s(x, y)}).induce ({z} : Set V)ᶜ).Reachable ⟨x, hx⟩ ⟨y, hy⟩) := by
    intro hx hy
    exact (q.induce ({z} : Set V)ᶜ fun v hv hvz ↦
      hzq (Set.mem_singleton_iff.mp hvz ▸ hv)).reachable
  obtain ⟨p', hp'⟩ := reachable_induce_iff.mp (reachable_deleteEdge_induce_of_walk hxy_reach p)
  exact hp' z (hall p') (Set.mem_singleton z)

/-- A nontrivial path in a finite graph whose internal vertices are not cut vertices is contained
in a single block. -/
private theorem exists_isBlock_support_subset_of_not_isCutVertex {V : Type*} [Finite V]
    {H : SimpleGraph V} {a b : V} (p : H.Walk a b) (hpath : p.IsPath) (hp : ¬p.Nil)
    (hcut : ∀ w ∈ p.support, w ≠ a → w ≠ b → ¬H.IsCutVertex w) :
    ∃ B : Set V, H.IsBlock B ∧ ∀ v ∈ p.support, v ∈ B := by
  induction p with
  | nil => exact (hp Walk.Nil.nil).elim
  | @cons u v w huv rest ih =>
    obtain ⟨hrest_path, hu_not_mem⟩ := (Walk.cons_isPath_iff huv rest).mp hpath
    cases rest with
    | nil =>
      obtain ⟨B, hB, huvB⟩ := huv.exists_isBlock_superset_pair
      refine ⟨B, hB, fun z hz ↦ ?_⟩
      simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
        or_false] at hz
      rcases hz with rfl | rfl <;> exact huvB (by simp)
    | @cons _ t _ hvt tail =>
      obtain ⟨B, hB, hmemB⟩ := ih hrest_path Walk.not_nil_cons fun z hz _ hzw ↦
        hcut z (List.mem_cons_of_mem u hz) (fun hzu ↦ hu_not_mem (hzu ▸ hz)) hzw
      obtain ⟨B', hB', huvB'⟩ := huv.exists_isBlock_superset_pair
      have hvB : v ∈ B := hmemB v (Walk.start_mem_support _)
      have hvB' : v ∈ B' := huvB' (by simp)
      have hvw : v ≠ w := fun h ↦ Walk.not_nil_cons (hrest_path.nil_iff_eq.mpr h)
      have hnot_cut_v : ¬H.IsCutVertex v := hcut v (by simp) huv.ne' hvw
      have hBB' : B = B' := by
        by_contra hne
        exact hnot_cut_v (hB.isCutVertex_of_ne hB' hne hvB hvB')
      subst hBB'
      refine ⟨B, hB, fun z hz ↦ ?_⟩
      rw [Walk.support_cons, List.mem_cons] at hz
      exact hz.elim (fun hzu ↦ huvB' (by simp [hzu])) (hmemB z)

/-- **End-Block Structural Sublemma**: given an edge `s(x, y)` on a cycle `c` of a minimally
2-connected finite graph `G` and the complementary path `P : H.Walk x y` in
`H := G.deleteEdges {s(x, y)}`, there exist a cut vertex `z₁` of `H`, a decomposition
`P = P₁.append P_rest`, and an end-block `B₁` of `H` containing `P₁.support` such that `z₁` is the
unique cut vertex of `H` in `B₁`, `P_rest` meets `B₁` only at `z₁` (so `y ∉ B₁`), every
`v ∈ B₁ \ {x, z₁}` has `G.neighborSet v ⊆ B₁`, and when `B₁.ncard = 2` we have
`(G.neighborSet x).ncard = 2`. -/
private theorem exists_endBlock_of_path_deleteEdge {V : Type*} [Finite V] {G : SimpleGraph V}
    (hG : IsMinimallyTwoConnected G) {x y : V} (hadj : G.Adj x y)
    (P : (G.deleteEdges {s(x, y)}).Walk x y) (hP : P.IsPath) :
    ∃ (z₁ : V) (P₁ : (G.deleteEdges {s(x, y)}).Walk x z₁)
      (P_rest : (G.deleteEdges {s(x, y)}).Walk z₁ y) (B₁ : Set V),
      let H := G.deleteEdges {s(x, y)}
      P = P₁.append P_rest ∧ P₁.IsPath ∧ P_rest.IsPath ∧
      H.IsCutVertex z₁ ∧ z₁ ≠ x ∧ z₁ ≠ y ∧
      H.IsBlock B₁ ∧ x ∈ B₁ ∧ z₁ ∈ B₁ ∧ y ∉ B₁ ∧
      (∀ v ∈ P₁.support, v ∈ B₁) ∧
      (∀ w ∈ P_rest.support, w ∈ B₁ → w = z₁) ∧
      (∀ z ∈ B₁, H.IsCutVertex z → z = z₁) ∧
      (∀ v ∈ B₁, v ≠ x → v ≠ z₁ → G.neighborSet v ⊆ B₁) ∧
      (B₁.ncard = 2 → (G.neighborSet x).ncard = 2) := by
  classical
  let H := G.deleteEdges {s(x, y)}
  have hH_conn : H.Connected := by
    refine (connected_iff H).mpr ⟨fun a b ↦ ?_, ⟨x⟩⟩
    obtain ⟨wG⟩ := hG.connected.preconnected a b
    have hxy_H : H.Reachable x y := P.reachable
    have walk_H : ∀ {u v : V}, G.Walk u v → H.Reachable u v := by
      intro u v w
      induction w with
      | nil => exact .rfl
      | @cons u₁ u₂ u₃ hu₁₂ rest ih =>
        refine (?_ : H.Reachable u₁ u₂).trans ih
        by_cases he : s(u₁, u₂) = s(x, y)
        · rw [Sym2.eq, Sym2.rel_iff'] at he
          rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hxy_H
          · exact hxy_H.symm
        · exact Adj.reachable (deleteEdges_adj.mpr ⟨hu₁₂, by simpa using he⟩)
    exact walk_H wG
  have hnot_H2 : ¬H.IsVertexConnected 2 := hG.2 s(x, y) (G.mem_edgeSet.mpr hadj)
  have hcardEN : (3 : ℕ∞) ≤ ENat.card V := hG.1.add_one_le_card
  have hex_cut : ∃ z, H.IsCutVertex z := by
    by_contra! hno
    exact hnot_H2 (isVertexConnected_two_iff.mpr ⟨hcardEN, hH_conn, hno⟩)
  obtain ⟨z₀, hz₀_cut⟩ := hex_cut
  have hz₀_mem : z₀ ∈ P.support := (cutVertex_deleteEdge_mem_walk hG.1 hz₀_cut).2.2 P
  have := Fintype.ofFinite V
  let F : Finset V := Finset.univ.filter fun z ↦ H.IsCutVertex z
  obtain ⟨z₁, P₁, P_rest, hP_split, hz₁F, hP₁_no_F, -⟩ :=
    Walk.exists_eq_append_of_exists_mem_support F P ⟨z₀, hz₀_mem, by simp [F, hz₀_cut]⟩
  have hz₁_cut : H.IsCutVertex z₁ := by simpa [F] using hz₁F
  obtain ⟨hz₁_ne_x, hz₁_ne_y, _⟩ := cutVertex_deleteEdge_mem_walk hG.1 hz₁_cut
  have hP₁_path : P₁.IsPath := (hP_split ▸ hP).of_append_left
  have hP_rest_path : P_rest.IsPath := (hP_split ▸ hP).of_append_right
  have hP₁_not_nil : ¬P₁.Nil := Walk.not_nil_of_ne hz₁_ne_x.symm
  have hP₁_no_cut : ∀ w ∈ P₁.support, w ≠ x → w ≠ z₁ → ¬H.IsCutVertex w :=
    fun w hw _ hwz₁ hcut_w ↦ hP₁_no_F w hw hwz₁ (by simp [F, hcut_w])
  obtain ⟨B₁, hB₁, hP₁_sub⟩ :=
    exists_isBlock_support_subset_of_not_isCutVertex P₁ hP₁_path hP₁_not_nil hP₁_no_cut
  have hxB₁ : x ∈ B₁ := hP₁_sub x P₁.start_mem_support
  have hz₁B₁ : z₁ ∈ B₁ := hP₁_sub z₁ P₁.end_mem_support
  have hP_rest_inter : ∀ w ∈ P_rest.support, w ∈ B₁ → w = z₁ := by
    intro w hwP hwB
    by_contra hw_ne
    obtain ⟨r₁, hr₁⟩ := exists_walk_forall_mem_support_mem_and_ne hB₁.connected
      hB₁.not_isCutVertex hxB₁ hwB hz₁_ne_x.symm hw_ne
    let r₂ := P_rest.dropUntil w hwP
    have hz₁_not_r₂ : z₁ ∉ r₂.support := by
      intro hz₁_mem
      have hpath_split : ((P_rest.takeUntil w hwP).append r₂).IsPath := by
        simpa [r₂, P_rest.take_spec hwP] using hP_rest_path
      exact hpath_split.ne_of_mem_support_of_append (Ne.symm hw_ne)
        (Walk.start_mem_support _) hz₁_mem rfl
    have hz₁_in_cat : z₁ ∈ (r₁.append r₂).support :=
      (cutVertex_deleteEdge_mem_walk hG.1 hz₁_cut).2.2 (r₁.append r₂)
    rw [Walk.mem_support_append_iff] at hz₁_in_cat
    rcases hz₁_in_cat with hz₁_r₁ | hz₁_r₂
    · exact (hr₁ z₁ hz₁_r₁).2 rfl
    · exact hz₁_not_r₂ hz₁_r₂
  have hy_not_B₁ : y ∉ B₁ := fun hyB₁ ↦
    hz₁_ne_y (hP_rest_inter y P_rest.end_mem_support hyB₁).symm
  have huniq_cut : ∀ z ∈ B₁, H.IsCutVertex z → z = z₁ := by
    intro z hzB₁ hz_cut
    have hzP : z ∈ P.support := (cutVertex_deleteEdge_mem_walk hG.1 hz_cut).2.2 P
    rw [hP_split, Walk.mem_support_append_iff] at hzP
    rcases hzP with hzP₁ | hzP_rest
    · by_contra hzz₁
      have hzx : z ≠ x := (cutVertex_deleteEdge_mem_walk hG.1 hz_cut).1
      exact hP₁_no_cut z hzP₁ hzx hzz₁ hz_cut
    · exact hP_rest_inter z hzP_rest hzB₁
  have hdeg_in_B₁ : ∀ v ∈ B₁, v ≠ x → v ≠ z₁ → G.neighborSet v ⊆ B₁ := by
    intro v hvB₁ hvx hvz₁ w hvw
    have hvw_H : H.Adj v w := by
      refine deleteEdges_adj.mpr ⟨hvw, ?_⟩
      simp only [Set.mem_singleton_iff]
      intro heq
      have hmem : v ∈ s(x, y) := heq ▸ Sym2.mem_mk_left v w
      rcases Sym2.mem_iff.mp hmem with rfl | rfl
      · exact hvx rfl
      · exact hy_not_B₁ hvB₁
    obtain ⟨B', hB', hvwB'⟩ := hvw_H.exists_isBlock_superset_pair
    have hBB' : B₁ = B' := by
      by_contra hne
      have hcut_v : H.IsCutVertex v :=
        hB₁.isCutVertex_of_ne hB' hne hvB₁ (hvwB' (by simp))
      exact hvz₁ (huniq_cut v hvB₁ hcut_v)
    subst hBB'
    exact hvwB' (by simp)
  have hcase_two : B₁.ncard = 2 → (G.neighborSet x).ncard = 2 := by
    intro hB₁_two
    have hpair_sub : ({x, z₁} : Set V) ⊆ B₁ := by
      rintro w (rfl | rfl) <;> assumption
    have hpair_ncard : ({x, z₁} : Set V).ncard = 2 := Set.ncard_pair hz₁_ne_x.symm
    have hB₁_eq : B₁ = {x, z₁} :=
      (Set.eq_of_subset_of_ncard_le hpair_sub (by omega)).symm
    have hxz₁_H : H.Adj x z₁ := by
      obtain ⟨w, hwB₁, hxw⟩ := hB₁.exists_adj_of_mem_of_ne hxB₁ hz₁B₁ hz₁_ne_x.symm
      rw [hB₁_eq] at hwB₁
      rcases hwB₁ with rfl | rfl
      · exact (H.irrefl hxw).elim
      · exact hxw
    have hxz₁_G : G.Adj x z₁ := (deleteEdges_adj.mp hxz₁_H).1
    have hN_eq : G.neighborSet x = {y, z₁} := by
      ext w
      simp only [mem_neighborSet, Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · intro hxw
        by_cases hwy : w = y
        · exact .inl hwy
        · have hxw_H : H.Adj x w := deleteEdges_adj.mpr ⟨hxw, by
            simp only [Set.mem_singleton_iff]
            intro heq
            have hmem : w ∈ s(x, y) := heq ▸ Sym2.mem_mk_right x w
            rcases Sym2.mem_iff.mp hmem with rfl | rfl
            · exact G.irrefl hxw
            · exact hwy rfl⟩
          obtain ⟨B', hB', hxwB'⟩ := hxw_H.exists_isBlock_superset_pair
          have hnot_cut_x : ¬H.IsCutVertex x := fun hc ↦
            (cutVertex_deleteEdge_mem_walk hG.1 hc).1 rfl
          have hBB' : B₁ = B' := by
            by_contra hne
            exact hnot_cut_x (hB₁.isCutVertex_of_ne hB' hne hxB₁ (hxwB' (by simp)))
          have hwB₁ : w ∈ B₁ := hBB' ▸ hxwB' (by simp)
          rw [hB₁_eq] at hwB₁
          rcases hwB₁ with rfl | rfl
          · exact (G.irrefl hxw).elim
          · exact .inr rfl
      · rintro (rfl | rfl)
        · exact hadj
        · exact hxz₁_G
    rw [hN_eq]
    exact Set.ncard_pair hz₁_ne_y.symm
  exact ⟨z₁, P₁, P_rest, B₁, hP_split, hP₁_path, hP_rest_path, hz₁_cut, hz₁_ne_x, hz₁_ne_y,
    hB₁, hxB₁, hz₁B₁, hy_not_B₁, hP₁_sub, hP_rest_inter, huniq_cut, hdeg_in_B₁, hcase_two⟩

/-- Adjacency relation for the end-block expansion graph on `Option ↥B₁`, adjoining a virtual
vertex `none` adjacent exclusively to `some ⟨x, hxB₁⟩` and `some ⟨z₁, hz₁B₁⟩`. -/
private def endBlockAuxGraph {V : Type*} (G : SimpleGraph V) (B₁ : Set V)
    (x z₁ : V) (hxB₁ : x ∈ B₁) (hz₁B₁ : z₁ ∈ B₁) : SimpleGraph (Option ↥B₁) where
  Adj u v :=
    match u, v with
    | some a, some b => G.Adj a.1 b.1
    | none, some b => b = ⟨x, hxB₁⟩ ∨ b = ⟨z₁, hz₁B₁⟩
    | some a, none => a = ⟨x, hxB₁⟩ ∨ a = ⟨z₁, hz₁B₁⟩
    | none, none => False
  symm := ⟨fun u v h ↦ by cases u <;> cases v <;> simp_all [adj_comm]⟩
  loopless := ⟨fun u h ↦ by cases u <;> simp_all⟩

/-- Embedding homomorphism from `G.induce B₁` into `endBlockAuxGraph G B₁ x z₁ hxB₁ hz₁B₁`. -/
@[simps]
private def endBlockSomeHom {V : Type*} (G : SimpleGraph V) (B₁ : Set V)
    (x z₁ : V) (hxB₁ : x ∈ B₁) (hz₁B₁ : z₁ ∈ B₁) :
    G.induce B₁ →g endBlockAuxGraph G B₁ x z₁ hxB₁ hz₁B₁ where
  toFun := some
  map_rel' h := induce_adj.mp h

/-- Any walk in `endBlockAuxGraph` between `some`-vertices that avoids `none` lifts to a walk in
`G.induce B₁` with matching support and edges. -/
private theorem exists_map_endBlockSomeHom {V : Type*} {G : SimpleGraph V} {B₁ : Set V}
    {x z₁ : V} {hxB₁ : x ∈ B₁} {hz₁B₁ : z₁ ∈ B₁}
    {u v : Option ↥B₁} (W : (endBlockAuxGraph G B₁ x z₁ hxB₁ hz₁B₁).Walk u v) :
    ∀ (p₁ p₂ : ↥B₁) (hu : u = some p₁) (hv : v = some p₂),
      (∀ z ∈ W.support, z ≠ none) →
      ∃ WB : (G.induce B₁).Walk p₁ p₂,
        W = (WB.map (endBlockSomeHom G B₁ x z₁ hxB₁ hz₁B₁)).copy hu.symm hv.symm ∧
          W.support = WB.support.map some ∧
          W.edges = WB.edges.map (Sym2.map some) := by
  induction W with
  | nil =>
    intro p₁ p₂ hu hv _
    subst hu
    have hp : p₁ = p₂ := Option.some.inj hv
    subst hp
    exact ⟨.nil, rfl, rfl, rfl⟩
  | @cons s₁ s₂ s₃ hs₁₂ W' ih =>
    intro p₁ p₂ hu hv hW
    subst hu
    cases s₂ with
    | none =>
      exact (hW none (List.mem_cons_of_mem _ W'.start_mem_support) rfl).elim
    | some q₂ =>
      obtain ⟨WB', hWB', hsupp', hedges'⟩ :=
        ih q₂ p₂ rfl hv (fun z hz ↦ hW z (List.mem_cons_of_mem _ hz))
      subst hv
      refine ⟨Walk.cons (induce_adj.mpr hs₁₂) WB', ?_, ?_, ?_⟩
      · rw [hWB']
        rfl
      · simp [hsupp']
      · simp [hedges']

/-- Closing up a simple path `Q : (G.induce B₁).Walk ⟨x, hxB₁⟩ ⟨z₁, hz₁B₁⟩` with a path
`P_rest : (G.deleteEdges {s(x, y)}).Walk z₁ y` meeting `B₁` only at `z₁` and the edge `y → x`
produces a cycle in `G`. -/
private theorem isCycle_append_endBlock_path {V : Type*} {G : SimpleGraph V} {B₁ : Set V}
    {x y z₁ : V} (hadj : G.Adj x y) (hxB₁ : x ∈ B₁) (hz₁B₁ : z₁ ∈ B₁) (hy_not_B₁ : y ∉ B₁)
    {P_rest : (G.deleteEdges {s(x, y)}).Walk z₁ y} (hP_rest : P_rest.IsPath)
    (hP_rest_inter : ∀ w ∈ P_rest.support, w ∈ B₁ → w = z₁)
    {Q : (G.induce B₁).Walk ⟨x, hxB₁⟩ ⟨z₁, hz₁B₁⟩} (hQ : Q.IsPath) :
    (Walk.cons hadj.symm ((Q.map (Embedding.induce B₁).toHom).append
      (P_rest.mapLe (G.deleteEdges_le {s(x, y)})))).IsCycle := by
  let QG : G.Walk x z₁ := Q.map (Embedding.induce B₁).toHom
  let RG : G.Walk z₁ y := P_rest.mapLe (G.deleteEdges_le {s(x, y)})
  have hQG_path : QG.IsPath := hQ.map Subtype.val_injective
  have hRG_path : RG.IsPath := hP_rest.mapLe _
  have hQG_sub : ∀ v ∈ QG.support, v ∈ B₁ := by
    intro v hv
    change v ∈ (Q.map (Embedding.induce B₁).toHom).support at hv
    rw [Walk.support_map, List.mem_map] at hv
    obtain ⟨a, _, rfl⟩ := hv
    exact a.2
  have hQR_path : (QG.append RG).IsPath := by
    refine (Walk.isPath_append QG RG).mpr ⟨hQG_path, hRG_path.tail, fun v hvQ hvR ↦ ?_⟩
    have hvRG : v ∈ P_rest.support := by
      have hv1 : v ∈ RG.support := List.mem_of_mem_tail hvR
      simpa [RG] using hv1
    have hv_eq : v = z₁ := hP_rest_inter v hvRG (hQG_sub v hvQ)
    exact hRG_path.start_notMem_tail_support (hv_eq ▸ hvR)
  refine (Walk.cons_isCycle_iff (QG.append RG) hadj.symm).mpr ⟨hQR_path, fun he ↦ ?_⟩
  rw [Walk.edges_append, List.mem_append] at he
  rcases he with heQ | heR
  · exact hy_not_B₁ (hQG_sub y (QG.fst_mem_support_of_mem_edges heQ))
  · have heR' : s(y, x) ∈ P_rest.edges := by simpa [RG] using heR
    have hadj_yx : (G.deleteEdges {s(x, y)}).Adj y x := P_rest.adj_of_mem_edges heR'
    exact (deleteEdges_adj.mp hadj_yx.symm).2 rfl

/-- **Large End-Block Reduction Lemma**: under the inductive hypothesis that every minimally
2-connected graph on `4 ≤ m < Nat.card V` vertices has two nonadjacent degree-two vertices on
every cycle, if an end-block `B₁` satisfies `3 ≤ B₁.ncard` and `2 ≤ B₁ᶜ.ncard`, then `P₁.support`
contains an internal vertex `v ∈ B₁ \ {x, z₁}` with `(G.neighborSet v).ncard = 2`. -/
private theorem exists_internal_degree_two_of_large_endBlock {V : Type*} [Finite V]
    {G : SimpleGraph V} (hG : IsMinimallyTwoConnected G)
    (ih : ∀ (W : Type) [Finite W] (K : SimpleGraph W),
      IsMinimallyTwoConnected K → 4 ≤ Nat.card W → Nat.card W < Nat.card V →
      ∀ (w₀ : W) (d : K.Walk w₀ w₀), d.IsCycle →
        ∃ a b : W, a ∈ d.support ∧ b ∈ d.support ∧ a ≠ b ∧ ¬K.Adj a b ∧
          (K.neighborSet a).ncard = 2 ∧ (K.neighborSet b).ncard = 2)
    {x y z₁ : V} (hadj : G.Adj x y)
    {P₁ : (G.deleteEdges {s(x, y)}).Walk x z₁}
    {P_rest : (G.deleteEdges {s(x, y)}).Walk z₁ y}
    {B₁ : Set V}
    (hP₁_path : P₁.IsPath) (hP_rest_path : P_rest.IsPath)
    (hz₁_ne_x : z₁ ≠ x)
    (hB₁ : (G.deleteEdges {s(x, y)}).IsBlock B₁)
    (hxB₁ : x ∈ B₁) (hz₁B₁ : z₁ ∈ B₁) (hy_not_B₁ : y ∉ B₁)
    (hP₁_sub : ∀ v ∈ P₁.support, v ∈ B₁)
    (hP_rest_inter : ∀ w ∈ P_rest.support, w ∈ B₁ → w = z₁)
    (hdeg_in_B₁ : ∀ v ∈ B₁, v ≠ x → v ≠ z₁ → G.neighborSet v ⊆ B₁)
    (hB₁_three : 3 ≤ B₁.ncard) (hB₁c_two : 2 ≤ B₁ᶜ.ncard) :
    ∃ v ∈ P₁.support, v ≠ x ∧ v ≠ z₁ ∧ (G.neighborSet v).ncard = 2 := by
  classical
  let H := G.deleteEdges {s(x, y)}
  have hind_eq : G.induce B₁ = H.induce B₁ := by
    ext ⟨a, ha⟩ ⟨b, hb⟩
    simp only [induce_adj, H, deleteEdges_adj, Set.mem_singleton_iff, iff_self_and]
    intro _ heq
    have hy_mem : y ∈ s(a, b) := heq ▸ Sym2.mem_mk_right x y
    rcases Sym2.mem_iff.mp hy_mem with rfl | rfl <;> exact hy_not_B₁ ‹_›
  have hB₁_encard : (3 : ℕ∞) ≤ B₁.encard := by
    rw [← B₁.toFinite.cast_ncard_eq]
    exact_mod_cast hB₁_three
  have hind_2conn : (G.induce B₁).IsVertexConnected 2 := by
    rw [hind_eq]
    exact hB₁.isVertexConnected_two hB₁_encard
  have hchordless_G := (isMinimallyTwoConnected_iff_chordless_cycles.mp hG).2
  have chord_on_endBlock_path :
      ∀ (QB : (G.induce B₁).Walk ⟨x, hxB₁⟩ ⟨z₁, hz₁B₁⟩), QB.IsPath →
        ∀ bu ∈ QB.support, ∀ bv ∈ QB.support, G.Adj bu.1 bv.1 → s(bu, bv) ∈ QB.edges := by
    intro QB hQB bu hbuQ bv hbvQ hbuv
    have hc_big := isCycle_append_endBlock_path hadj hxB₁ hz₁B₁ hy_not_B₁ hP_rest_path
      hP_rest_inter hQB
    let QG : G.Walk x z₁ := QB.map (Embedding.induce B₁).toHom
    let RG : G.Walk z₁ y := P_rest.mapLe (G.deleteEdges_le {s(x, y)})
    let C_big : G.Walk y y := Walk.cons hadj.symm (QG.append RG)
    have hbuC : bu.1 ∈ C_big.support := by
      change bu.1 ∈ (Walk.cons hadj.symm (QG.append RG)).support
      rw [Walk.support_cons, List.mem_cons, Walk.mem_support_append_iff]
      exact .inr (.inl (by change bu.1 ∈ (QB.map _).support; rw [Walk.support_map]
                           exact List.mem_map_of_mem hbuQ))
    have hbvC : bv.1 ∈ C_big.support := by
      change bv.1 ∈ (Walk.cons hadj.symm (QG.append RG)).support
      rw [Walk.support_cons, List.mem_cons, Walk.mem_support_append_iff]
      exact .inr (.inl (by change bv.1 ∈ (QB.map _).support; rw [Walk.support_map]
                           exact List.mem_map_of_mem hbvQ))
    have heC : s(bu.1, bv.1) ∈ C_big.edges :=
      hchordless_G y C_big hc_big bu.1 hbuC bv.1 hbvC hbuv
    change s(bu.1, bv.1) ∈ (Walk.cons hadj.symm (QG.append RG)).edges at heC
    rw [Walk.edges_cons, List.mem_cons, Walk.edges_append, List.mem_append] at heC
    rcases heC with h1 | h2 | h3
    · have hy_in : y ∈ s(bu.1, bv.1) := h1 ▸ Sym2.mem_mk_left y x
      rcases Sym2.mem_iff.mp hy_in with hy1 | hy2
      · exact (hy_not_B₁ (hy1 ▸ bu.2)).elim
      · exact (hy_not_B₁ (hy2 ▸ bv.2)).elim
    · change s(bu.1, bv.1) ∈ (QB.map _).edges at h2
      rw [Walk.edges_map, List.mem_map] at h2
      obtain ⟨eB, heB, heB_eq⟩ := h2
      have hmap_eq : Sym2.map (Subtype.val : ↥B₁ → V) eB =
          Sym2.map (Subtype.val : ↥B₁ → V) s(bu, bv) := heB_eq
      exact Sym2.map.injective Subtype.val_injective hmap_eq ▸ heB
    · have h3' : s(bu.1, bv.1) ∈ P_rest.edges := by simpa [RG] using h3
      have hbu_z₁ : bu.1 = z₁ :=
        hP_rest_inter bu.1 (P_rest.fst_mem_support_of_mem_edges h3') bu.2
      have hbv_z₁ : bv.1 = z₁ :=
        hP_rest_inter bv.1 (P_rest.snd_mem_support_of_mem_edges h3') bv.2
      exact (G.ne_of_adj hbuv (hbu_z₁.trans hbv_z₁.symm)).elim
  have hnot_adj_xz₁ : ¬G.Adj x z₁ := by
    intro hxz₁_adj
    let xB : ↥B₁ := ⟨x, hxB₁⟩
    let zB : ↥B₁ := ⟨z₁, hz₁B₁⟩
    have hxzB_adj : (G.induce B₁).Adj xB zB := induce_adj.mpr hxz₁_adj
    obtain ⟨cB, hcB, heB⟩ :=
      hind_2conn.exists_isCycle_mem_edges xB ((G.induce B₁).mem_edgeSet.mpr hxzB_adj)
    obtain ⟨QB_del, hQB_del_path, -, hQB_del_edges⟩ :=
      exists_path_deleteEdge_of_mem_edges_isCycle hcB heB
    let QB : (G.induce B₁).Walk xB zB :=
      QB_del.mapLe ((G.induce B₁).deleteEdges_le {s(xB, zB)})
    have hQB_path : QB.IsPath := hQB_del_path.mapLe _
    have he_in : s(xB, zB) ∈ QB.edges :=
      chord_on_endBlock_path QB hQB_path xB QB.start_mem_support zB QB.end_mem_support hxz₁_adj
    have he_in' : s(xB, zB) ∈ QB_del.edges := by simpa [QB] using he_in
    exact (hQB_del_edges _ he_in').2 rfl
  have := Fintype.ofFinite V
  have := Fintype.ofFinite ↥B₁
  let G₁ : SimpleGraph (Option ↥B₁) := endBlockAuxGraph G B₁ x z₁ hxB₁ hz₁B₁
  let someHom : G.induce B₁ →g G₁ := endBlockSomeHom G B₁ x z₁ hxB₁ hz₁B₁
  have hsome_inj : Function.Injective someHom := Option.some_injective ↥B₁
  let xOpt : Option ↥B₁ := some ⟨x, hxB₁⟩
  let zOpt : Option ↥B₁ := some ⟨z₁, hz₁B₁⟩
  have hx_ne_zOpt : xOpt ≠ zOpt := fun h ↦ hz₁_ne_x.symm (Subtype.mk.inj (Option.some.inj h))
  have hB₁_four : 4 ≤ B₁.ncard := by
    have hdeg_xB : 2 ≤ ((G.induce B₁).neighborSet ⟨x, hxB₁⟩).ncard :=
      two_le_ncard_neighborSet_of_isVertexConnected hind_2conn ⟨x, hxB₁⟩
    have hfin_N : ((G.induce B₁).neighborSet ⟨x, hxB₁⟩).Finite := Set.toFinite _
    obtain ⟨a, b, ha, hb, hab⟩ :=
      (Set.one_lt_ncard_iff hfin_N).mp (by omega : 1 < ((G.induce B₁).neighborSet ⟨x, hxB₁⟩).ncard)
    have haG : G.Adj x a.1 := induce_adj.mp ha
    have hbG : G.Adj x b.1 := induce_adj.mp hb
    have haz : a.1 ≠ z₁ := fun h ↦ hnot_adj_xz₁ (h ▸ haG)
    have hbz : b.1 ≠ z₁ := fun h ↦ hnot_adj_xz₁ (h ▸ hbG)
    have hsub4 : ({x, z₁, a.1, b.1} : Set V) ⊆ B₁ := by
      rintro w (rfl | rfl | rfl | rfl); exacts [hxB₁, hz₁B₁, a.2, b.2]
    have hcard4 : ({x, z₁, a.1, b.1} : Set V).ncard = 4 := by
      rw [Set.ncard_insert_of_notMem (by simp [hz₁_ne_x.symm, haG.ne, hbG.ne]),
        Set.ncard_insert_of_notMem (by simp [haz.symm, hbz.symm]),
        Set.ncard_pair (fun h ↦ hab (Subtype.ext h))]
    exact hcard4 ▸ Set.ncard_le_ncard hsub4
  have hG₁_2conn : G₁.IsVertexConnected 2 := by
    have hind_iso : G.induce B₁ ≃g G₁.induce ({none}ᶜ : Set (Option ↥B₁)) :=
      { toEquiv :=
          { toFun a := ⟨some a, by simp⟩
            invFun u := u.1.get (Option.isSome_iff_ne_none.mpr u.2)
            left_inv _ := rfl
            right_inv u := by rcases u with ⟨_ | _, hu⟩; exacts [(hu rfl).elim, rfl] }
        map_rel_iff' := by intro _ _; simp [G₁, endBlockAuxGraph] }
    have hcompl : (G₁.induce ({none}ᶜ : Set (Option ↥B₁))).IsVertexConnected 2 :=
      (hind_iso.isVertexConnected_iff (k := 2)).mpr hind_2conn
    apply isVertexConnected_of_induce_compl_singleton hcompl
    have hsub_none : ({xOpt, zOpt} : Set (Option ↥B₁)) ⊆ G₁.neighborSet none := by
      rintro u (rfl | rfl) <;> simp [G₁, endBlockAuxGraph, xOpt, zOpt]
    rw [← Set.encard_pair hx_ne_zOpt]
    exact Set.encard_le_encard hsub_none
  have hG₁_min : IsMinimallyTwoConnected G₁ := by
    rw [isMinimallyTwoConnected_iff_chordless_cycles]
    refine ⟨hG₁_2conn, fun u₀ c₁ hc₁ u hu v hv huv ↦ ?_⟩
    by_cases hnone : (none : Option ↥B₁) ∈ c₁.support
    · let d₁ := c₁.rotate none hnone
      have hd₁ : d₁.IsCycle := hc₁.rotate hnone
      cases hd₁_eq : d₁ with
      | nil => exact (hd₁.not_nil (hd₁_eq ▸ Walk.Nil.nil)).elim
      | @cons _ w₁ _ hnw₁ rest₁ =>
        have hcons₁ : (Walk.cons hnw₁ rest₁).IsCycle := hd₁_eq ▸ hd₁
        obtain ⟨hrest₁_path, he₁_not_mem⟩ := (Walk.cons_isCycle_iff rest₁ hnw₁).mp hcons₁
        have hrest₁_not_nil : ¬rest₁.Nil := Walk.not_nil_of_isCycle_cons hcons₁
        cases hrev₁_eq : rest₁.reverse with
        | nil => exact (hrest₁_not_nil (Walk.nil_reverse.mp (hrev₁_eq ▸ Walk.Nil.nil))).elim
        | @cons _ w₂ _ hnw₂ mid_rev =>
          have hmid_eq : rest₁ = mid_rev.reverse.concat hnw₂.symm := by
            have h := congrArg Walk.reverse hrev₁_eq
            rwa [Walk.reverse_reverse, Walk.reverse_cons] at h
          have hw₁_ne_w₂ : w₁ ≠ w₂ := fun h ↦ by
            subst h
            rw [hmid_eq, Walk.edges_concat, List.concat_eq_append, Sym2.eq_swap] at he₁_not_mem
            exact he₁_not_mem (List.mem_append_right _ (by simp))
          cases w₁ with
          | none => exact (G₁.irrefl hnw₁).elim
          | some a₁ =>
            cases w₂ with
            | none => exact (G₁.irrefl hnw₂).elim
            | some a₂ =>
              have ha₁_or : a₁ = ⟨x, hxB₁⟩ ∨ a₁ = ⟨z₁, hz₁B₁⟩ := hnw₁
              have ha₂_or : a₂ = ⟨x, hxB₁⟩ ∨ a₂ = ⟨z₁, hz₁B₁⟩ := hnw₂
              have ha₁₂ : a₁ ≠ a₂ := fun h ↦ hw₁_ne_w₂ (congrArg some h)
              have hset_eq : ({a₁, a₂} : Set ↥B₁) = {⟨x, hxB₁⟩, ⟨z₁, hz₁B₁⟩} :=
                Set.eq_of_subset_of_ncard_le (ht := Set.toFinite _)
                  (by rintro t (rfl | rfl); exacts [ha₁_or, ha₂_or])
                  (by rw [Set.ncard_pair ha₁₂]; exact (Set.ncard_insert_le _ _).trans (by simp))
              let mid := mid_rev.reverse
              have hmid_path : mid.IsPath :=
                ((Walk.isPath_concat hnw₂.symm).mp (hmid_eq ▸ hrest₁_path)).1
              have hall_some : ∀ z ∈ mid.support, z ≠ none := fun z hz hzn ↦ by
                have hnd := hrest₁_path.support_nodup
                rw [hmid_eq, Walk.support_concat, ← List.concat_eq_append, List.nodup_concat] at hnd
                exact hnd.1 (hzn ▸ hz)
              obtain ⟨QB₀, -, hQB₀_supp, hQB₀_edges⟩ :=
                exists_map_endBlockSomeHom mid a₁ a₂ rfl rfl hall_some
              have hQB₀_path : QB₀.IsPath := Walk.IsPath.mk'
                ((List.nodup_map_iff (Option.some_injective ↥B₁)).mp
                  (hQB₀_supp ▸ hmid_path.support_nodup))
              have none_edge_mem :
                  ∀ b : ↥B₁, G₁.Adj none (some b) → s(none, some b) ∈ d₁.edges := by
                intro b hb
                have hb_mem : b ∈ ({a₁, a₂} : Set ↥B₁) := hset_eq.symm ▸ hb
                rcases hb_mem with rfl | rfl
                · rw [hd₁_eq, Walk.edges_cons]; exact List.mem_cons_self
                · rw [hd₁_eq, hmid_eq, Walk.edges_cons, Walk.edges_concat, List.concat_eq_append]
                  exact List.mem_cons_of_mem _ (List.mem_append_right _ (by simp))
              have hchord_d₁ : s(u, v) ∈ d₁.edges := by
                have hu_d₁ : u ∈ d₁.support := (c₁.mem_support_rotate_iff none hnone).mpr hu
                have hv_d₁ : v ∈ d₁.support := (c₁.mem_support_rotate_iff none hnone).mpr hv
                cases u with
                | none =>
                  cases v with
                  | none => exact (G₁.irrefl huv).elim
                  | some b => exact none_edge_mem b huv
                | some bu =>
                  cases v with
                  | none => rw [Sym2.eq_swap]; exact none_edge_mem bu huv.symm
                  | some bv =>
                    have mem_QB₀ : ∀ {bw : ↥B₁}, some bw ∈ d₁.support → bw ∈ QB₀.support := by
                      intro bw hbw
                      rw [hd₁_eq, hmid_eq, Walk.support_cons, Walk.support_concat,
                        List.mem_cons, List.mem_append] at hbw
                      rcases hbw with h1 | h2 | h3
                      · exact (Option.some_ne_none _ h1).elim
                      · change some bw ∈ mid.support at h2
                        rw [hQB₀_supp, List.mem_map] at h2
                        obtain ⟨q, hq, hq_eq⟩ := h2
                        exact Option.some.inj hq_eq ▸ hq
                      · simp at h3
                    have he_QB₀ : s(bu, bv) ∈ QB₀.edges := by
                      rcases ha₁_or with rfl | rfl <;> rcases ha₂_or with rfl | rfl
                      · exact (ha₁₂ rfl).elim
                      · exact chord_on_endBlock_path QB₀ hQB₀_path bu (mem_QB₀ hu_d₁)
                          bv (mem_QB₀ hv_d₁) huv
                      · simpa using chord_on_endBlock_path QB₀.reverse hQB₀_path.reverse
                          bu (by simpa using mem_QB₀ hu_d₁) bv (by simpa using mem_QB₀ hv_d₁) huv
                      · exact (ha₁₂ rfl).elim
                    rw [hd₁_eq, hmid_eq, Walk.edges_cons, Walk.edges_concat, List.concat_eq_append]
                    refine List.mem_cons_of_mem _ (List.mem_append_left _ ?_)
                    change s(some bu, some bv) ∈ mid.edges
                    rw [hQB₀_edges, List.mem_map]
                    exact ⟨s(bu, bv), he_QB₀, rfl⟩
              exact (c₁.rotate_edges none hnone).mem_iff.mp hchord_d₁
    · cases u₀ with
      | none => exact (hnone c₁.start_mem_support).elim
      | some a₀ =>
        obtain ⟨cB, hcB_eq, hcB_supp, hcB_edges⟩ :=
          exists_map_endBlockSomeHom c₁ a₀ a₀ rfl rfl (fun z hz hzn ↦ hnone (hzn ▸ hz))
        have hcB : cB.IsCycle := by
          have hc₁' : ((cB.map (endBlockSomeHom G B₁ x z₁ hxB₁ hz₁B₁)).copy rfl rfl).IsCycle :=
            hcB_eq ▸ hc₁
          exact ((Walk.isCycle_copy _ rfl).mp hc₁').of_map
        have hchord_B₁ := (isMinimallyTwoConnected_iff_chordless_cycles.mp (hG.induce hind_2conn)).2
        cases u with
        | none => exact (hnone hu).elim
        | some bu =>
          cases v with
          | none => exact (hnone hv).elim
          | some bv =>
            rw [hcB_supp, List.mem_map] at hu hv
            obtain ⟨qu, hqu, hqu_eq⟩ := hu
            obtain ⟨qv, hqv, hqv_eq⟩ := hv
            rw [hcB_edges, List.mem_map]
            exact ⟨s(bu, bv), hchord_B₁ a₀ cB hcB bu (Option.some.inj hqu_eq ▸ hqu) bv
              (Option.some.inj hqv_eq ▸ hqv) (induce_adj.mpr huv), rfl⟩
  let mOpt := Fintype.card (Option ↥B₁)
  have hmOpt_eq : mOpt = B₁.ncard + 1 := by
    simp only [mOpt, Fintype.card_option, Set.ncard_eq_toFinset_card', Set.toFinset_card]
  let hisoK : G₁ ≃g G₁.map (Fintype.equivFin (Option ↥B₁)).toEmbedding :=
    Iso.map (Fintype.equivFin (Option ↥B₁)) G₁
  have hK_min : IsMinimallyTwoConnected (G₁.map (Fintype.equivFin (Option ↥B₁)).toEmbedding) :=
    (Iso.isMinimallyTwoConnected_iff hisoK).mpr hG₁_min
  have hK_four : 4 ≤ Nat.card (Fin mOpt) := by rw [Nat.card_fin]; omega
  have hK_lt : Nat.card (Fin mOpt) < Nat.card V := by
    have := Set.ncard_add_ncard_compl B₁; rw [Nat.card_fin]; omega
  let P₁G : G.Walk x z₁ := P₁.mapLe (G.deleteEdges_le {s(x, y)})
  let P₁B : (G.induce B₁).Walk ⟨x, hxB₁⟩ ⟨z₁, hz₁B₁⟩ :=
    P₁G.induce B₁ fun v hv ↦ hP₁_sub v (by simpa [P₁G] using hv)
  have hP₁B_path : P₁B.IsPath := by
    have hp : (P₁B.map (Embedding.induce B₁).toHom).IsPath := by
      rw [Walk.map_induce]; exact hP₁_path.mapLe _
    exact hp.of_map
  let P₁_opt : G₁.Walk xOpt zOpt := P₁B.map someHom
  have hnx : G₁.Adj none xOpt := Or.inl rfl
  have hzn : G₁.Adj zOpt none := Or.inr rfl
  have hnone_not_P₁ : (none : Option ↥B₁) ∉ P₁_opt.support := by
    change none ∉ (P₁B.map someHom).support
    rw [Walk.support_map, List.mem_map]
    rintro ⟨_, _, h⟩; exact Option.some_ne_none _ h
  have hnx_not_edges : s(none, xOpt) ∉ (P₁_opt.concat hzn).edges := by
    rw [Walk.edges_concat, List.concat_eq_append, List.mem_append, List.mem_singleton]
    rintro (he | heq)
    · change s(none, xOpt) ∈ (P₁B.map someHom).edges at he
      rw [Walk.edges_map, List.mem_map] at he
      obtain ⟨eB, -, heB_eq⟩ := he
      induction eB using Sym2.ind with
      | _ q₁ q₂ =>
        change s(some q₁, some q₂) = s(none, xOpt) at heB_eq
        rcases Sym2.mem_iff.mp (heB_eq.symm ▸ Sym2.mem_mk_left none xOpt) with h | h <;>
          exact Option.some_ne_none _ h.symm
    · rcases Sym2.mem_iff.mp (heq ▸ Sym2.mem_mk_right none xOpt) with h | h
      · exact hx_ne_zOpt h
      · exact Option.some_ne_none _ h
  let C₁ : G₁.Walk none none := Walk.cons hnx (P₁_opt.concat hzn)
  have hC₁_cyc : C₁.IsCycle :=
    (Walk.cons_isCycle_iff _ hnx).mpr ⟨(hP₁B_path.map hsome_inj).concat hnone_not_P₁ hzn,
      hnx_not_edges⟩
  let CK := C₁.map hisoK.toHom
  obtain ⟨aK, bK, haK_supp, hbK_supp, habK_ne, -, haK_deg, hbK_deg⟩ :=
    ih (Fin mOpt) _ hK_min hK_four hK_lt (hisoK none) CK (hC₁_cyc.map hisoK.injective)
  have mem_C₁_of_CK : ∀ {wK : Fin mOpt}, wK ∈ CK.support → hisoK.symm wK ∈ C₁.support := by
    intro wK hwK
    change wK ∈ (C₁.map hisoK.toHom).support at hwK
    rw [Walk.support_map, List.mem_map] at hwK
    obtain ⟨w₁, hw₁, rfl⟩ := hwK; simpa using hw₁
  have deg_G₁_of_K : ∀ (wK : Fin mOpt),
      (G₁.neighborSet (hisoK.symm wK)).ncard =
        ((G₁.map (Fintype.equivFin (Option ↥B₁)).toEmbedding).neighborSet wK).ncard := by
    intro wK
    have himg : hisoK '' G₁.neighborSet (hisoK.symm wK) =
        (G₁.map (Fintype.equivFin (Option ↥B₁)).toEmbedding).neighborSet wK := by
      ext t; simp only [Set.mem_image, mem_neighborSet]
      refine ⟨?_, fun ht ↦ ⟨hisoK.symm t, hisoK.symm.map_adj_iff.mpr ht, hisoK.apply_symm_apply t⟩⟩
      rintro ⟨s, hs, rfl⟩; simpa using hisoK.map_adj_iff.mpr hs
    rw [← himg, Set.ncard_image_of_injective _ hisoK.injective]
  obtain ⟨u₁, hu₁_supp, hu₁_deg, hu₁_ne_none⟩ :
      ∃ u₁ ∈ C₁.support, (G₁.neighborSet u₁).ncard = 2 ∧ u₁ ≠ none := by
    by_cases ha_none : hisoK.symm aK = none
    · exact ⟨hisoK.symm bK, mem_C₁_of_CK hbK_supp, (deg_G₁_of_K bK).trans hbK_deg,
        fun hb_none ↦ hisoK.symm.injective.ne habK_ne (ha_none.trans hb_none.symm)⟩
    · exact ⟨hisoK.symm aK, mem_C₁_of_CK haK_supp, (deg_G₁_of_K aK).trans haK_deg, ha_none⟩
  cases u₁ with
  | none => exact (hu₁_ne_none rfl).elim
  | some vB =>
    have hvB_mem_P₁ : vB.1 ∈ P₁.support := by
      change some vB ∈ (Walk.cons hnx (P₁_opt.concat hzn)).support at hu₁_supp
      rw [Walk.support_cons, Walk.support_concat, List.mem_cons, List.mem_append] at hu₁_supp
      rcases hu₁_supp with h1 | h2 | h3
      · exact (Option.some_ne_none _ h1).elim
      · change some vB ∈ (P₁B.map someHom).support at h2
        rw [Walk.support_map, List.mem_map] at h2
        obtain ⟨q, hq, hq_eq⟩ := h2
        have hqv : q = vB := Option.some.inj hq_eq
        subst hqv
        rw [Walk.support_induce, List.mem_attachWith] at hq
        simpa [P₁G] using hq
      · simp at h3
    have deg_three_endpoint : ∀ (eB : ↥B₁),
        eB = ⟨x, hxB₁⟩ ∨ eB = ⟨z₁, hz₁B₁⟩ → 3 ≤ (G₁.neighborSet (some eB)).ncard := by
      intro eB heB
      have hdegB := two_le_ncard_neighborSet_of_isVertexConnected hind_2conn eB
      have hsub : insert (none : Option ↥B₁)
          ((some : ↥B₁ → Option ↥B₁) '' (G.induce B₁).neighborSet eB) ⊆
            G₁.neighborSet (some eB) := by
        rintro t (rfl | ⟨q, hq, rfl⟩); exacts [heB, induce_adj.mp hq]
      have hnone_not :
          (none : Option ↥B₁) ∉ (some : ↥B₁ → Option ↥B₁) '' (G.induce B₁).neighborSet eB := by
        rintro ⟨_, _, h⟩; exact Option.some_ne_none _ h
      have hle := Set.ncard_le_ncard hsub
      rw [Set.ncard_insert_of_notMem hnone_not,
        Set.ncard_image_of_injective _ (Option.some_injective ↥B₁)] at hle
      omega
    have hv_ne_x : vB.1 ≠ x := fun hvx ↦ by
      have := deg_three_endpoint vB (.inl (Subtype.ext hvx)); omega
    have hv_ne_z₁ : vB.1 ≠ z₁ := fun hvz ↦ by
      have := deg_three_endpoint vB (.inr (Subtype.ext hvz)); omega
    have hN_G₁ :
        G₁.neighborSet (some vB) = (some : ↥B₁ → Option ↥B₁) '' (G.induce B₁).neighborSet vB := by
      ext (_ | q)
      · simp [mem_neighborSet, G₁, endBlockAuxGraph, Subtype.ext_iff, hv_ne_x, hv_ne_z₁]
      · simp [mem_neighborSet, G₁, endBlockAuxGraph]
    rw [hN_G₁, Set.ncard_image_of_injective _ (Option.some_injective ↥B₁)] at hu₁_deg
    have hN_G_eq : G.neighborSet vB.1 = Subtype.val '' (G.induce B₁).neighborSet vB := by
      ext w
      simp only [mem_neighborSet, Set.mem_image, Subtype.exists, exists_and_right, exists_eq_right]
      exact ⟨fun hvw ↦ ⟨hdeg_in_B₁ vB.1 vB.2 hv_ne_x hv_ne_z₁ hvw, hvw⟩, fun ⟨_, hvw⟩ ↦ hvw⟩
    exact ⟨vB.1, hvB_mem_P₁, hv_ne_x, hv_ne_z₁, by
      rw [hN_G_eq, Set.ncard_image_of_injective _ Subtype.val_injective]; exact hu₁_deg⟩

/-! ### Plummer's theorem and corollaries -/

/-- Helper extracting an internal degree-two vertex inside an end-block `B₁` from an endpoint `x`
with `(G.neighborSet x).ncard ≠ 2` and opposite endpoint `y` with `(G.neighborSet y).ncard ≠ 2`. -/
private theorem exists_internal_degree_two_of_heavy_edge {V : Type*} [Finite V]
    {G : SimpleGraph V} (hG : IsMinimallyTwoConnected G)
    (ih : ∀ (W : Type) [Finite W] (K : SimpleGraph W),
      IsMinimallyTwoConnected K → 4 ≤ Nat.card W → Nat.card W < Nat.card V →
      ∀ (w₀ : W) (d : K.Walk w₀ w₀), d.IsCycle →
        ∃ a b : W, a ∈ d.support ∧ b ∈ d.support ∧ a ≠ b ∧ ¬K.Adj a b ∧
          (K.neighborSet a).ncard = 2 ∧ (K.neighborSet b).ncard = 2)
    {x y : V} (hadj : G.Adj x y)
    (hx_ne2 : (G.neighborSet x).ncard ≠ 2) (hy_ne2 : (G.neighborSet y).ncard ≠ 2)
    (P : (G.deleteEdges {s(x, y)}).Walk x y) (hP : P.IsPath) :
    ∃ (z₁ : V) (B₁ : Set V) (u : V),
      let H := G.deleteEdges {s(x, y)}
      H.IsBlock B₁ ∧ x ∈ B₁ ∧ y ∉ B₁ ∧
      (∀ z ∈ B₁, H.IsCutVertex z → z = z₁) ∧
      u ∈ P.support ∧ u ∈ B₁ ∧ u ≠ x ∧ u ≠ z₁ ∧
      G.neighborSet u ⊆ B₁ ∧ (G.neighborSet u).ncard = 2 := by
  obtain ⟨z₁, P₁, P_rest, B₁, hP_split, hP₁_path, hP_rest_path, hz₁_cut, hz₁_ne_x, hz₁_ne_y,
      hB₁, hxB₁, hz₁B₁, hy_not_B₁, hP₁_sub, hP_rest_inter, huniq_cut, hdeg_in_B₁, hcase_two⟩ :=
    exists_endBlock_of_path_deleteEdge hG hadj P hP
  have hpair_sub : ({x, z₁} : Set V) ⊆ B₁ := by rintro w (rfl | rfl) <;> assumption
  have hB₁_ge_two : 2 ≤ B₁.ncard := by
    rw [← Set.ncard_pair hz₁_ne_x.symm]
    exact Set.ncard_le_ncard hpair_sub
  have hB₁_ne_two : B₁.ncard ≠ 2 := fun h2 ↦ hx_ne2 (hcase_two h2)
  have hB₁_three : 3 ≤ B₁.ncard := by omega
  have hy_sub_compl : ({y} : Set V) ⊆ B₁ᶜ := Set.singleton_subset_iff.mpr hy_not_B₁
  have hB₁c_ge_one : 1 ≤ B₁ᶜ.ncard := by simpa using Set.ncard_le_ncard hy_sub_compl
  have hB₁c_ne_one : B₁ᶜ.ncard ≠ 1 := by
    intro h1
    have hB₁c_eq : B₁ᶜ = {y} :=
      (Set.eq_of_subset_of_ncard_le hy_sub_compl (by simp [h1])).symm
    have hsub_y : G.neighborSet y ⊆ {x, z₁} := by
      intro w hyw
      by_cases hwx : w = x
      · exact .inl hwx
      · have hyw_H : (G.deleteEdges {s(x, y)}).Adj y w := by
          refine deleteEdges_adj.mpr ⟨hyw, ?_⟩
          simp only [Set.mem_singleton_iff]
          intro heq
          have hm : w ∈ s(x, y) := heq ▸ Sym2.mem_mk_right y w
          rcases Sym2.mem_iff.mp hm with rfl | rfl
          · exact hwx rfl
          · exact G.irrefl hyw
        have hw_in_B₁ : w ∈ B₁ := by
          by_contra hw_not_B₁
          have hwc : w ∈ B₁ᶜ := hw_not_B₁
          exact G.irrefl ((by rwa [hB₁c_eq, Set.mem_singleton_iff] at hwc : w = y) ▸ hyw)
        by_contra hw_not_pair
        have hw_ne_z₁ : w ≠ z₁ := fun h ↦ hw_not_pair (.inr h)
        obtain ⟨rB, hrB⟩ := exists_walk_forall_mem_support_mem_and_ne hB₁.connected
          hB₁.not_isCutVertex hxB₁ hw_in_B₁ hz₁_ne_x.symm hw_ne_z₁
        have hz₁_in_qH : z₁ ∈ (rB.concat hyw_H.symm).support :=
          (cutVertex_deleteEdge_mem_walk hG.1 hz₁_cut).2.2 (rB.concat hyw_H.symm)
        rw [Walk.support_concat, List.mem_append, List.mem_singleton] at hz₁_in_qH
        rcases hz₁_in_qH with hz₁_rB | rfl
        · exact (hrB z₁ hz₁_rB).2 rfl
        · exact hz₁_ne_y rfl
    have hle2 : (G.neighborSet y).ncard ≤ 2 :=
      (Set.ncard_le_ncard hsub_y).trans ((Set.ncard_insert_le _ _).trans (by simp))
    have hge2 : 2 ≤ (G.neighborSet y).ncard := hG.two_le_ncard_neighborSet y
    exact hy_ne2 (by omega)
  have hB₁c_two : 2 ≤ B₁ᶜ.ncard := by omega
  obtain ⟨u, huP₁, hux, huz₁, hu_deg⟩ := exists_internal_degree_two_of_large_endBlock
    hG ih hadj hP₁_path hP_rest_path hz₁_ne_x hB₁ hxB₁ hz₁B₁ hy_not_B₁
    hP₁_sub hP_rest_inter hdeg_in_B₁ hB₁_three hB₁c_two
  have huP : u ∈ P.support := by
    rw [hP_split, Walk.mem_support_append_iff]
    exact .inl huP₁
  have huB₁ : u ∈ B₁ := hP₁_sub u huP₁
  exact ⟨z₁, B₁, u, hB₁, hxB₁, hy_not_B₁, huniq_cut, huP, huB₁, hux, huz₁,
    hdeg_in_B₁ u huB₁ hux huz₁, hu_deg⟩

/-- Core strong-induction step for Plummer's theorem on types in `Type`: every cycle in a
minimally 2-connected graph on `n ≥ 4` vertices contains two nonadjacent vertices of degree two. -/
private theorem plummer_nonadj_type0 :
    ∀ (n : ℕ) (V : Type) [Finite V] (G : SimpleGraph V),
      Nat.card V = n → IsMinimallyTwoConnected G → 4 ≤ n →
      ∀ (u₀ : V) (c : G.Walk u₀ u₀), c.IsCycle →
        ∃ u v : V, u ∈ c.support ∧ v ∈ c.support ∧ u ≠ v ∧ ¬G.Adj u v ∧
          (G.neighborSet u).ncard = 2 ∧ (G.neighborSet v).ncard = 2 := by
  intro n
  induction n using Nat.strongRec with
  | ind n ih_n =>
    intro V _ G hn hG hn4 u₀ c hc
    classical
    have ih : ∀ (W : Type) [Finite W] (K : SimpleGraph W),
        IsMinimallyTwoConnected K → 4 ≤ Nat.card W → Nat.card W < Nat.card V →
        ∀ (w₀ : W) (d : K.Walk w₀ w₀), d.IsCycle →
          ∃ a b : W, a ∈ d.support ∧ b ∈ d.support ∧ a ≠ b ∧ ¬K.Adj a b ∧
            (K.neighborSet a).ncard = 2 ∧ (K.neighborSet b).ncard = 2 := by
      intro W _ K hK hK4 hKlt w₀ d hd
      exact ih_n (Nat.card W) (hn ▸ hKlt) W K rfl hK hK4 w₀ d hd
    have hchord := (isMinimallyTwoConnected_iff_chordless_cycles.mp hG).2
    by_cases hex_heavy_edge :
        ∃ x y : V, s(x, y) ∈ c.edges ∧
          (G.neighborSet x).ncard ≠ 2 ∧ (G.neighborSet y).ncard ≠ 2
    · obtain ⟨x, y, he_c, hx_ne2, hy_ne2⟩ := hex_heavy_edge
      have hadj : G.Adj x y := c.adj_of_mem_edges he_c
      obtain ⟨P, hP_path, hP_supp, hP_edges⟩ :=
        exists_path_deleteEdge_of_mem_edges_isCycle hc he_c
      obtain ⟨z₁, B₁, u, hB₁, _, hy_not_B₁, _, huP, huB₁, _, _, hu_nb, hu_deg2⟩ :=
        exists_internal_degree_two_of_heavy_edge hG ih hadj hx_ne2 hy_ne2 P hP_path
      let Prev : (G.deleteEdges {s(y, x)}).Walk y x :=
        P.reverse.transfer (G.deleteEdges {s(y, x)}) (by
          intro e he
          rw [Walk.edges_reverse, List.mem_reverse] at he
          obtain ⟨hec, hne⟩ := hP_edges e he
          rw [edgeSet_deleteEdges, Set.mem_sdiff]
          exact ⟨c.edges_subset_edgeSet hec, by simpa [Sym2.eq_swap] using hne⟩)
      have hPrev_path : Prev.IsPath := by
        rw [Walk.isPath_transfer, Walk.isPath_reverse_iff]
        exact hP_path
      obtain ⟨z₂, B₂, v, hB₂, hyB₂, _, huniq₂, hvPrev, hvB₂, _, hv_ne_z₂, _, hv_deg2⟩ :=
        exists_internal_degree_two_of_heavy_edge hG ih hadj.symm hy_ne2 hx_ne2 Prev hPrev_path
      have hH_eq : G.deleteEdges {s(y, x)} = G.deleteEdges {s(x, y)} := by rw [Sym2.eq_swap]
      have hB₂' : (G.deleteEdges {s(x, y)}).IsBlock B₂ := hH_eq ▸ hB₂
      have hB₁_ne_B₂ : B₁ ≠ B₂ := fun hBB ↦ hy_not_B₁ (hBB ▸ hyB₂)
      have hv_not_B₁ : v ∉ B₁ := fun hvB₁ ↦
        hv_ne_z₂ (huniq₂ v hvB₂ (hH_eq.symm ▸ hB₁.isCutVertex_of_ne hB₂' hB₁_ne_B₂ hvB₁ hvB₂))
      have hu_c : u ∈ c.support := (hP_supp u).mp huP
      have hv_c : v ∈ c.support := by
        rw [Walk.support_transfer, Walk.support_reverse, List.mem_reverse] at hvPrev
        exact (hP_supp v).mp hvPrev
      exact ⟨u, v, hu_c, hv_c, fun huv ↦ hv_not_B₁ (huv ▸ huB₁),
        fun hadj_uv ↦ hv_not_B₁ (hu_nb hadj_uv), hu_deg2, hv_deg2⟩
    · push Not at hex_heavy_edge
      have hlen4 : 4 ≤ c.length := by
        have hlen3 : 3 ≤ c.length := hc.three_le_length
        by_contra hlt4
        have hlen_eq3 : c.length = 3 := by omega
        cases hc_eq1 : c with
        | nil => simp [hc_eq1] at hlen_eq3
        | @cons _ w₁ _ h01 r₁ =>
          cases hr₁_eq : r₁ with
          | nil => simp [hc_eq1, hr₁_eq] at hlen_eq3
          | @cons _ w₂ _ h12 r₂ =>
            cases hr₂_eq : r₂ with
            | nil => simp [hc_eq1, hr₁_eq, hr₂_eq] at hlen_eq3
            | @cons _ w₃ _ h23 r₃ =>
              cases hr₃_eq : r₃ with
              | @cons _ _ _ _ _ => simp [hc_eq1, hr₁_eq, hr₂_eq, hr₃_eq] at hlen_eq3
              | nil =>
                have he01 : s(u₀, w₁) ∈ c.edges := by simp [hc_eq1]
                have he12 : s(w₁, w₂) ∈ c.edges := by simp [hc_eq1, hr₁_eq]
                have he20 : s(w₂, u₀) ∈ c.edges := by simp [hc_eq1, hr₁_eq, hr₂_eq, hr₃_eq]
                have triangle_absurd : ∀ (p₁ p₂ p₃ : V),
                    G.Adj p₁ p₂ → G.Adj p₂ p₃ → G.Adj p₃ p₁ →
                    (G.neighborSet p₁).ncard = 2 → (G.neighborSet p₂).ncard = 2 → False := by
                  intro p₁ p₂ p₃ hp12 hp23 hp31 hd1 hd2
                  have hNp₁ : G.neighborSet p₁ = {p₂, p₃} :=
                    (Set.eq_of_subset_of_ncard_le
                      (by rintro z (rfl | rfl); exacts [hp12, hp31.symm])
                      (by rw [hd1, Set.ncard_pair hp23.ne])).symm
                  have hNp₂ : G.neighborSet p₂ = {p₁, p₃} :=
                    (Set.eq_of_subset_of_ncard_le
                      (by rintro z (rfl | rfl); exacts [hp12.symm, hp23])
                      (by rw [hd2, Set.ncard_pair hp31.ne.symm])).symm
                  let T : Set V := {p₁, p₂, p₃}
                  have hT_le : T.ncard ≤ 3 :=
                    (Set.ncard_insert_le _ _).trans
                      (Nat.add_le_add_right ((Set.ncard_insert_le _ _).trans (by simp)) 1)
                  have hTc_ne0 : Tᶜ.ncard ≠ 0 := by
                    have hsum := Set.ncard_add_ncard_compl T; omega
                  obtain ⟨q, hqTc⟩ := Set.nonempty_of_ncard_ne_zero hTc_ne0
                  have hpre := (isVertexConnected_iff.mp hG.1).2 (s := {p₃}) (by simp)
                  obtain ⟨w_ind⟩ := hpre ⟨p₁, by simp [hp31.ne.symm]⟩
                    ⟨q, fun hq3 ↦ hqTc (.inr (.inr hq3))⟩
                  have walk_escape : ∀ {a b : ↥({p₃} : Set V)ᶜ}
                      (W : (G.induce ({p₃} : Set V)ᶜ).Walk a b),
                      (a.1 = p₁ ∨ a.1 = p₂) → b.1 ∉ T → False := by
                    intro a b W ha hb
                    induction W with
                    | nil => exact ha.elim (fun h ↦ hb (.inl h)) (fun h ↦ hb (.inr (.inl h)))
                    | @cons a₁ a₂ _ ha₁₂ W' ihW =>
                      have hadjG : G.Adj a₁.1 a₂.1 := induce_adj.mp ha₁₂
                      by_cases ha₂_12 : a₂.1 = p₁ ∨ a₂.1 = p₂
                      · exact ihW ha₂_12 hb
                      · rcases ha with ha1 | ha2
                        · have hm : a₂.1 ∈ G.neighborSet p₁ := ha1 ▸ hadjG
                          rw [hNp₁] at hm
                          exact hm.elim (fun h ↦ ha₂_12 (.inr h)) a₂.2
                        · have hm : a₂.1 ∈ G.neighborSet p₂ := ha2 ▸ hadjG
                          rw [hNp₂] at hm
                          exact hm.elim (fun h ↦ ha₂_12 (.inl h)) a₂.2
                  exact walk_escape w_ind (.inl rfl) hqTc
                by_cases hd0 : (G.neighborSet u₀).ncard = 2
                · by_cases hd1 : (G.neighborSet w₁).ncard = 2
                  · exact triangle_absurd u₀ w₁ w₂ h01 h12 h23 hd0 hd1
                  · exact triangle_absurd w₂ u₀ w₁ h23 h01 h12
                      (hex_heavy_edge w₁ w₂ he12 hd1) hd0
                · have hd1 : (G.neighborSet w₁).ncard = 2 := hex_heavy_edge u₀ w₁ he01 hd0
                  have hd2 : (G.neighborSet w₂).ncard = 2 := by
                    by_contra hd2_ne
                    exact hd0 (hex_heavy_edge w₂ u₀ he20 hd2_ne)
                  exact triangle_absurd w₁ w₂ u₀ h12 h23 h01 hd1 hd2
      have nonadj_snd_penultimate :
          ∀ {w₀ : V} (d : G.Walk w₀ w₀), d.IsCycle → 4 ≤ d.length →
            d.snd ≠ d.penultimate ∧ ¬G.Adj d.snd d.penultimate := by
        intro w₀ d hd hd4
        refine ⟨hd.snd_ne_penultimate, fun hadj_sp ↦ ?_⟩
        have he_mem : s(d.snd, d.penultimate) ∈ d.edges := hchord w₀ d hd
          d.snd (d.getVert_mem_support 1) d.penultimate (d.getVert_mem_support (d.length - 1))
          hadj_sp
        cases hd_eq : d with
        | nil => simp [hd_eq] at hd4
        | @cons _ a₁ _ hwa rest_d =>
          have hcons_d : (Walk.cons hwa rest_d).IsCycle := hd_eq ▸ hd
          obtain ⟨hrest_p, -⟩ := (Walk.cons_isCycle_iff rest_d hwa).mp hcons_d
          have hnn : ¬rest_d.Nil := Walk.not_nil_of_isCycle_cons hcons_d
          have hlen_pos : 1 ≤ rest_d.length := Walk.not_nil_iff_lt_length.mp hnn
          have hsnd_eq : d.snd = a₁ := by simp [hd_eq]
          have hpen_eq : d.penultimate = rest_d.penultimate := by
            rw [hd_eq, Walk.penultimate, Walk.length_cons, Nat.add_sub_cancel,
              Walk.getVert_cons _ _ (by omega : rest_d.length ≠ 0)]
          rw [hsnd_eq, hpen_eq, hd_eq, Walk.edges_cons, List.mem_cons] at he_mem
          rcases he_mem with hhead | htail
          · have hpen_w₀ : rest_d.penultimate = w₀ := by
              have hm : rest_d.penultimate ∈ s(w₀, a₁) := hhead ▸ Sym2.mem_mk_right a₁ _
              rcases Sym2.mem_iff.mp hm with h1 | h2
              · exact h1
              · exact (hd.snd_ne_penultimate (hsnd_eq.trans (h2.symm.trans hpen_eq.symm))).elim
            have hpen_d : d.getVert (d.length - 1) = w₀ := hpen_eq.trans hpen_w₀
            rcases (hd.getVert_endpoint_iff (by omega : d.length - 1 ≤ d.length)).mp hpen_d
              with h0 | hl <;> omega
          · have hpen_snd : rest_d.penultimate = rest_d.snd := hrest_p.eq_snd_of_mem_edges htail
            have hd2_eq : d.getVert (d.length - 1) = d.getVert 2 := by
              rw [← Walk.penultimate, hpen_eq, hpen_snd, hd_eq]
              rfl
            have hinj :=
              hd.getVert_injOn (by simp; omega : d.length - 1 ∈ {i | 1 ≤ i ∧ i ≤ d.length})
                (by simp; omega : 2 ∈ {i | 1 ≤ i ∧ i ≤ d.length}) hd2_eq
            omega
      by_cases hall_deg2 : ∀ w ∈ c.support, (G.neighborSet w).ncard = 2
      · obtain ⟨hne, hnadj⟩ := nonadj_snd_penultimate c hc hlen4
        have hsnd_c : c.snd ∈ c.support := c.getVert_mem_support 1
        have hpen_c : c.penultimate ∈ c.support := c.getVert_mem_support (c.length - 1)
        exact ⟨c.snd, c.penultimate, hsnd_c, hpen_c, hne, hnadj,
          hall_deg2 _ hsnd_c, hall_deg2 _ hpen_c⟩
      · push Not at hall_deg2
        obtain ⟨y, hy_c, hy_ne2⟩ := hall_deg2
        let cy := c.rotate y hy_c
        have hcy : cy.IsCycle := hc.rotate hy_c
        obtain ⟨hne, hnadj⟩ := nonadj_snd_penultimate cy hcy (by simpa [cy] using hlen4)
        have hsnd_c : cy.snd ∈ c.support :=
          (c.mem_support_rotate_iff y hy_c).mp (cy.getVert_mem_support 1)
        have hpen_c : cy.penultimate ∈ c.support :=
          (c.mem_support_rotate_iff y hy_c).mp (cy.getVert_mem_support (cy.length - 1))
        have he1 : s(y, cy.snd) ∈ c.edges :=
          (c.rotate_edges y hy_c).mem_iff.mp (Walk.mk_start_snd_mem_edges hcy.not_nil)
        have he2 : s(cy.penultimate, y) ∈ c.edges :=
          (c.rotate_edges y hy_c).mem_iff.mp (Walk.mk_penultimate_end_mem_edges hcy.not_nil)
        have hd_snd : (G.neighborSet cy.snd).ncard = 2 := hex_heavy_edge y cy.snd he1 hy_ne2
        have hd_pen : (G.neighborSet cy.penultimate).ncard = 2 := by
          by_contra hpen_ne2
          exact hy_ne2 (hex_heavy_edge cy.penultimate y he2 hpen_ne2)
        exact ⟨cy.snd, cy.penultimate, hsnd_c, hpen_c, hne, hnadj, hd_snd, hd_pen⟩

/-- **Plummer's theorem (nonadjacent pair version)**: in any minimally 2-connected finite graph
with at least four vertices, every cycle contains two distinct nonadjacent vertices of degree two
in `G`. -/
theorem IsMinimallyTwoConnected.exists_nonadj_degree_two_mem_isCycle {V : Type*} [Finite V]
    {G : SimpleGraph V} (hG : IsMinimallyTwoConnected G) (hcard : 4 ≤ Nat.card V)
    {u₀ : V} {c : G.Walk u₀ u₀} (hc : c.IsCycle) :
    ∃ u v : V, u ∈ c.support ∧ v ∈ c.support ∧ u ≠ v ∧ ¬G.Adj u v ∧
      (G.neighborSet u).ncard = 2 ∧ (G.neighborSet v).ncard = 2 := by
  classical
  have := Fintype.ofFinite V
  let n := Fintype.card V
  let hiso : G ≃g G.map (Fintype.equivFin V).toEmbedding := Iso.map (Fintype.equivFin V) G
  have hK_min : IsMinimallyTwoConnected (G.map (Fintype.equivFin V).toEmbedding) :=
    (Iso.isMinimallyTwoConnected_iff hiso).mpr hG
  have hn4 : 4 ≤ n := by simpa [n, Nat.card_eq_fintype_card] using hcard
  let cK := c.map hiso.toHom
  obtain ⟨a, b, ha_supp, hb_supp, hab_ne, hnadj_ab, ha_deg, hb_deg⟩ :=
    plummer_nonadj_type0 n (Fin n) _ (Nat.card_fin n) hK_min hn4 (hiso u₀) cK
      (hc.map hiso.injective)
  have mem_c_of_cK : ∀ {w : Fin n}, w ∈ cK.support → hiso.symm w ∈ c.support := by
    intro w hw
    change w ∈ (c.map hiso.toHom).support at hw
    rw [Walk.support_map, List.mem_map] at hw
    obtain ⟨z, hz, rfl⟩ := hw; simpa using hz
  have deg_G_of_K : ∀ (w : Fin n),
      (G.neighborSet (hiso.symm w)).ncard =
        ((G.map (Fintype.equivFin V).toEmbedding).neighborSet w).ncard := by
    intro w
    have himg : hiso '' G.neighborSet (hiso.symm w) =
        (G.map (Fintype.equivFin V).toEmbedding).neighborSet w := by
      ext t; simp only [Set.mem_image, mem_neighborSet]
      refine ⟨?_, fun ht ↦ ⟨hiso.symm t, hiso.symm.map_adj_iff.mpr ht, hiso.apply_symm_apply t⟩⟩
      rintro ⟨s, hs, rfl⟩; simpa using hiso.map_adj_iff.mpr hs
    rw [← himg, Set.ncard_image_of_injective _ hiso.injective]
  exact ⟨hiso.symm a, hiso.symm b, mem_c_of_cK ha_supp, mem_c_of_cK hb_supp,
    hiso.symm.injective.ne hab_ne, fun huv ↦ hnadj_ab (by simpa using hiso.map_adj_iff.mpr huv),
    (deg_G_of_K a).trans ha_deg, (deg_G_of_K b).trans hb_deg⟩

/-- **Plummer's theorem**: in any minimally 2-connected finite graph, every cycle contains at least
two distinct vertices of degree two in `G`. -/
theorem IsMinimallyTwoConnected.exists_pair_degree_two_mem_isCycle {V : Type*} [Finite V]
    {G : SimpleGraph V} (hG : IsMinimallyTwoConnected G)
    {u₀ : V} {c : G.Walk u₀ u₀} (hc : c.IsCycle) :
    ∃ u v : V, u ∈ c.support ∧ v ∈ c.support ∧ u ≠ v ∧
      (G.neighborSet u).ncard = 2 ∧ (G.neighborSet v).ncard = 2 := by
  have h3 : 3 ≤ Nat.card V := hG.three_le_natCard
  by_cases h4 : 4 ≤ Nat.card V
  · obtain ⟨u, v, hu, hv, hne, -, hdu, hdv⟩ := hG.exists_nonadj_degree_two_mem_isCycle h4 hc
    exact ⟨u, v, hu, hv, hne, hdu, hdv⟩
  · have deg2_all : ∀ w : V, (G.neighborSet w).ncard = 2 := by
      intro w
      have hge := hG.two_le_ncard_neighborSet w
      have hsub : G.neighborSet w ⊆ ({w} : Set V)ᶜ := fun z hzw hzw_eq ↦
        G.irrefl (Set.mem_singleton_iff.mp hzw_eq ▸ hzw)
      have hsum := Set.ncard_add_ncard_compl ({w} : Set V)
      simp only [Set.ncard_singleton] at hsum
      have hle := Set.ncard_le_ncard hsub
      omega
    exact ⟨u₀, c.snd, c.start_mem_support, c.getVert_mem_support 1,
      (c.adj_snd hc.not_nil).ne, deg2_all u₀, deg2_all c.snd⟩

/-- Cardinality form of Plummer's theorem: for any cycle `c` in a minimally 2-connected finite
graph, at least two vertices in `c.support` have degree two in `G`. -/
theorem IsMinimallyTwoConnected.two_le_ncard_degree_two_mem_isCycle {V : Type*} [Finite V]
    {G : SimpleGraph V} (hG : IsMinimallyTwoConnected G)
    {u₀ : V} {c : G.Walk u₀ u₀} (hc : c.IsCycle) :
    2 ≤ {v : V | v ∈ c.support ∧ (G.neighborSet v).ncard = 2}.ncard := by
  obtain ⟨u, v, hu, hv, hne, hdu, hdv⟩ := hG.exists_pair_degree_two_mem_isCycle hc
  have hsub : ({u, v} : Set V) ⊆ {w : V | w ∈ c.support ∧ (G.neighborSet w).ncard = 2} := by
    rintro w (rfl | rfl); exacts [⟨hu, hdu⟩, ⟨hv, hdv⟩]
  calc 2 = ({u, v} : Set V).ncard := (Set.ncard_pair hne).symm
    _ ≤ {w : V | w ∈ c.support ∧ (G.neighborSet w).ncard = 2}.ncard := Set.ncard_le_ncard hsub

/-- `Fintype` degree version of Plummer's theorem: for any cycle `c` in a minimally 2-connected
finite graph, there exist two distinct vertices on `c` with `G.degree = 2`. -/
theorem IsMinimallyTwoConnected.exists_pair_degree_eq_two_mem_isCycle {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : IsMinimallyTwoConnected G) {u₀ : V} {c : G.Walk u₀ u₀} (hc : c.IsCycle) :
    ∃ u v : V, u ∈ c.support ∧ v ∈ c.support ∧ u ≠ v ∧ G.degree u = 2 ∧ G.degree v = 2 := by
  classical
  obtain ⟨u, v, hu, hv, hne, hdu, hdv⟩ := hG.exists_pair_degree_two_mem_isCycle hc
  have ncard_eq_deg : ∀ w : V, (G.neighborSet w).ncard = G.degree w := fun w ↦ by
    rw [Set.ncard_eq_toFinset_card', Set.toFinset_card, G.card_neighborSet_eq_degree]
  exact ⟨u, v, hu, hv, hne, (ncard_eq_deg u).symm.trans hdu, (ncard_eq_deg v).symm.trans hdv⟩

/-- **Plummer's forest theorem**: in any minimally 2-connected finite graph, the subgraph induced
by the vertices of degree at least three is acyclic (a forest). -/
theorem IsMinimallyTwoConnected.induce_three_le_degree_isAcyclic {V : Type*} [Finite V]
    {G : SimpleGraph V} (hG : IsMinimallyTwoConnected G) :
    (G.induce {v : V | 3 ≤ (G.neighborSet v).ncard}).IsAcyclic := by
  intro u₀ c hc
  let cG := c.map (Embedding.induce {v : V | 3 ≤ (G.neighborSet v).ncard}).toHom
  obtain ⟨u, _, hu_supp, -, -, hdu, -⟩ :=
    hG.exists_pair_degree_two_mem_isCycle (hc.map Subtype.val_injective : cG.IsCycle)
  change u ∈ (c.map _).support at hu_supp
  rw [Walk.support_map, List.mem_map] at hu_supp
  obtain ⟨a, _, rfl⟩ := hu_supp
  exact absurd (hdu ▸ a.2 : 3 ≤ 2) (by decide)

/-! ### Concrete benchmark witnesses -/

/-- The complete graph $K_4$ is 2-vertex-connected but **not** minimally 2-connected (every
4-cycle has two diagonal chords). -/
theorem not_isMinimallyTwoConnected_completeGraph_fin_four :
    ¬IsMinimallyTwoConnected (⊤ : SimpleGraph (Fin 4)) := by
  rw [isMinimallyTwoConnected_iff_chordless_cycles]
  rintro ⟨_, hchord⟩
  let h01 : (⊤ : SimpleGraph (Fin 4)).Adj 0 1 := by decide
  let h12 : (⊤ : SimpleGraph (Fin 4)).Adj 1 2 := by decide
  let h23 : (⊤ : SimpleGraph (Fin 4)).Adj 2 3 := by decide
  let h30 : (⊤ : SimpleGraph (Fin 4)).Adj 3 0 := by decide
  let c : (⊤ : SimpleGraph (Fin 4)).Walk 0 0 :=
    Walk.cons h01 (Walk.cons h12 (Walk.cons h23 (Walk.cons h30 Walk.nil)))
  have hc : c.IsCycle := by
    rw [Walk.isCycle_def]
    exact ⟨⟨by decide⟩, by decide, by decide⟩
  have hmem : s((0 : Fin 4), 2) ∈ c.edges :=
    hchord 0 c hc 0 (by simp [c]) 2 (by simp [c]) (by decide)
  revert hmem; decide

/-- The complete bipartite graph $K_{2,3}$ (`completeBipartiteGraph (Fin 2) (Fin 3)`) is
minimally 2-connected, providing a non-degenerate intended-domain witness with both degree-two
and degree-three vertices (`Nat.card = 5 ≥ 4`). -/
theorem isMinimallyTwoConnected_completeBipartiteGraph_two_three :
    IsMinimallyTwoConnected (completeBipartiteGraph (Fin 2) (Fin 3)) := by
  let G := completeBipartiteGraph (Fin 2) (Fin 3)
  rw [isMinimallyTwoConnected_iff_chordless_cycles]
  refine ⟨?_, ?_⟩
  · rw [isVertexConnected_iff]
    have hcard5 : (3 : ℕ∞) ≤ ENat.card (Fin 2 ⊕ Fin 3) := by
      have h5 : (Set.univ : Set (Fin 2 ⊕ Fin 3)).ncard = 5 := by simp
      rw [← Set.encard_univ, ← (Set.univ : Set (Fin 2 ⊕ Fin 3)).toFinite.cast_ncard_eq, h5]
      decide
    refine ⟨hcard5, fun s hs ↦ ?_⟩
    have hs_lt2 : s.ncard < 2 := by
      rw [← s.toFinite.cast_ncard_eq] at hs; exact_mod_cast hs
    have hex_inr : ∃ j : Fin 3, Sum.inr j ∉ s := by
      by_contra! hall
      have hsub : Set.range (Sum.inr : Fin 3 → Fin 2 ⊕ Fin 3) ⊆ s := by
        rintro _ ⟨j, rfl⟩; exact hall j
      have h3 : (Set.range (Sum.inr : Fin 3 → Fin 2 ⊕ Fin 3)).ncard = 3 := by
        rw [← Set.image_univ, Set.ncard_image_of_injective _ Sum.inr_injective,
          Set.ncard_univ, Nat.card_fin]
      have hle := h3 ▸ Set.ncard_le_ncard hsub; omega
    have hex_inl : ∃ i : Fin 2, Sum.inl i ∉ s := by
      by_contra! hall
      have hsub : Set.range (Sum.inl : Fin 2 → Fin 2 ⊕ Fin 3) ⊆ s := by
        rintro _ ⟨i, rfl⟩; exact hall i
      have h2 : (Set.range (Sum.inl : Fin 2 → Fin 2 ⊕ Fin 3)).ncard = 2 := by
        rw [← Set.image_univ, Set.ncard_image_of_injective _ Sum.inl_injective,
          Set.ncard_univ, Nat.card_fin]
      have hle := h2 ▸ Set.ncard_le_ncard hsub; omega
    obtain ⟨j₀, hj₀⟩ := hex_inr
    obtain ⟨i₀, hi₀⟩ := hex_inl
    have reach_base : ∀ a : ↥sᶜ, (G.induce sᶜ).Reachable a ⟨Sum.inr j₀, hj₀⟩ := by
      intro ⟨w, ha⟩
      cases w with
      | inl i => exact Adj.reachable (induce_adj.mpr (by simp [G]))
      | inr j =>
        have h1 : (G.induce sᶜ).Adj ⟨Sum.inr j, ha⟩ ⟨Sum.inl i₀, hi₀⟩ :=
          induce_adj.mpr (by simp [G])
        have h2 : (G.induce sᶜ).Adj ⟨Sum.inl i₀, hi₀⟩ ⟨Sum.inr j₀, hj₀⟩ :=
          induce_adj.mpr (by simp [G])
        exact h1.reachable.trans h2.reachable
    exact fun a b ↦ (reach_base a).trans (reach_base b).symm
  · intro u₀ c hc x hx y hy hadj
    have inr_all_edges : ∀ (i : Fin 2) (j : Fin 3),
        Sum.inr j ∈ c.support → s(Sum.inl i, Sum.inr j) ∈ c.edges := by
      intro i j hj
      let cj := c.rotate (Sum.inr j) hj
      have hcj : cj.IsCycle := hc.rotate hj
      have hadj_s : G.Adj (Sum.inr j) cj.snd := cj.adj_snd hcj.not_nil
      have hadj_p : G.Adj (Sum.inr j) cj.penultimate := (cj.adj_penultimate hcj.not_nil).symm
      rcases hx1 : cj.snd with i₁ | j₁
      · rcases hx2 : cj.penultimate with i₂ | j₂
        · have hi12 : i₁ ≠ i₂ := fun h ↦ hcj.snd_ne_penultimate (by rw [hx1, hx2, h])
          have hi_eq : i = i₁ ∨ i = i₂ := by omega
          rcases hi_eq with rfl | rfl
          · have hm : s(Sum.inr j, cj.snd) ∈ c.edges :=
              (c.rotate_edges _ hj).mem_iff.mp (Walk.mk_start_snd_mem_edges hcj.not_nil)
            rwa [hx1, Sym2.eq_swap] at hm
          · have hm : s(cj.penultimate, Sum.inr j) ∈ c.edges :=
              (c.rotate_edges _ hj).mem_iff.mp (Walk.mk_penultimate_end_mem_edges hcj.not_nil)
            rwa [hx2] at hm
        · rw [hx2] at hadj_p; simp [G] at hadj_p
      · rw [hx1] at hadj_s; simp [G] at hadj_s
    rcases x with i | j <;> rcases y with i' | j'
    · simp at hadj
    · exact inr_all_edges i j' hy
    · rw [Sym2.eq_swap]; exact inr_all_edges i' j hx
    · simp at hadj

end Papers.arxiv_2609_39103
