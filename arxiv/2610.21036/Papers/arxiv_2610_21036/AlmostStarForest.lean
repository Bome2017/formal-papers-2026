module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiangxu Kong, "Linear bounds for
   rich-neighbor edge-colorings", arXiv:2610.21036, https://arxiv.org/abs/2610.21036. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_21036.Defs
public import Mathlib.Combinatorics.SimpleGraph.Acyclic

import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Combinatorics.SimpleGraph.Hasse
import Mathlib.Data.Set.Card
import TauCeti.Combinatorics.Graph.Connectivity.Bridge.Basic
import TauCeti.Combinatorics.Graph.Connectivity.Bridge.OfSimpleGraph
import TauCeti.Combinatorics.Graph.Connectivity.Component
import TauCeti.Combinatorics.Graph.Connectivity.Isomorphism
import TauCeti.Combinatorics.Graph.Delete
import TauCeti.Combinatorics.Graph.Simple

/-!
# Total Edge-Dominating Almost-Star Forests for `arXiv:2610.21036`

Formalizes Lemma `a-lem-star-removal` (`\label{a-lem-star-removal}`) and Theorem
`a-thm-almost-star` (`\label{a-thm-almost-star}`) from Section 2.1 of Jiangxu Kong,
"Linear bounds for rich-neighbor edge-colorings" (`arXiv:2610.21036`), on canonical `Mathlib`
and `TauCeti` carriers under standard Lean axioms:

1. **`Graph` star-removal bridge (`\label{a-lem-star-removal}`)**:
   `exists_largeStar_delete_at_most_one_nontrivial_component_graph` transfers
   `SimpleGraph.Connected.exists_largeStar_delete_at_most_one_nontrivial_component` from
   `G.toSimpleGraph` to simple connected finite multigraphs `G`.
2. **Simple-graph almost-star forest decomposition**:
   `exists_almostStarForest_simple` proves by strong induction on `Nat.card V` that every
   connected finite simple graph on at least `3` vertices contains a simple almost-star forest
   whose uncovered vertices form an independent set.
3. **Multigraph Theorem `a-thm-almost-star` (`\label{a-thm-almost-star}`)**:
   `exists_almostStarForest_totalEdgeDominating` realizes the simple-graph almost-star forest in
   any connected finite loopless multigraph `G` with `3 ≤ V(G).ncard` by choosing one edge from
   each parallel class, and deduces total edge-domination via
   `isTotalEdgeDominating_iff_isIndepSet_compl`.
-/

public section

namespace Papers.arxiv_2610_21036

open Set
open scoped Graph

/-! ### 1. Lifting Simple Subgraphs to Loopless Multigraphs -/

section MultigraphLift

private noncomputable def chosenEdge {α β : Type*} {G : Graph α β} [G.Loopless]
    {S : Set V(G)} {F₀ : SimpleGraph S}
    (hle : ∀ ⦃u v : S⦄, F₀.Adj u v → G.toSimpleGraph.Adj u.1 v.1)
    (p : F₀.edgeSet) : β :=
  Classical.choose ((G.toSimpleGraph_adj_iff p.1.out.1.1 p.1.out.2.1).mp
    (hle (by rw [← SimpleGraph.mem_edgeSet, Sym2.mk_fst_out_snd_out]; exact p.2)))

private lemma chosenEdge_isLink_out {α β : Type*} {G : Graph α β} [G.Loopless]
    {S : Set V(G)} {F₀ : SimpleGraph S}
    (hle : ∀ ⦃u v : S⦄, F₀.Adj u v → G.toSimpleGraph.Adj u.1 v.1)
    (p : F₀.edgeSet) :
    G.IsLink (chosenEdge hle p) p.1.out.1.1.1 p.1.out.2.1.1 :=
  Classical.choose_spec ((G.toSimpleGraph_adj_iff p.1.out.1.1 p.1.out.2.1).mp
    (hle (by rw [← SimpleGraph.mem_edgeSet, Sym2.mk_fst_out_snd_out]; exact p.2)))

private lemma chosenEdge_isLink {α β : Type*} {G : Graph α β} [G.Loopless]
    {S : Set V(G)} {F₀ : SimpleGraph S}
    (hle : ∀ ⦃u v : S⦄, F₀.Adj u v → G.toSimpleGraph.Adj u.1 v.1)
    {u v : S} (huv : F₀.Adj u v) :
    G.IsLink (chosenEdge hle ⟨s(u, v), huv⟩) u.1.1 v.1.1 := by
  have hspec := chosenEdge_isLink_out hle ⟨s(u, v), huv⟩
  have hpair : s((⟨s(u, v), huv⟩ : F₀.edgeSet).1.out.1,
      (⟨s(u, v), huv⟩ : F₀.edgeSet).1.out.2) = s(u, v) :=
    Sym2.mk_fst_out_snd_out _
  rcases Sym2.eq_iff.mp hpair with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h1, h2] at hspec; exact hspec
  · rw [h1, h2] at hspec; exact hspec.symm

private noncomputable def liftSimpleSubgraph {α β : Type*} {G : Graph α β} [G.Loopless]
    {S : Set V(G)} {F₀ : SimpleGraph S}
    (hle : ∀ ⦃u v : S⦄, F₀.Adj u v → G.toSimpleGraph.Adj u.1 v.1) : Graph α β :=
  (G.induce {x : α | ∃ hx : x ∈ V(G), (⟨x, hx⟩ : V(G)) ∈ S}).restrict
    (Set.range (chosenEdge hle))

private lemma liftSimpleSubgraph_le {α β : Type*} {G : Graph α β} [G.Loopless]
    {S : Set V(G)} {F₀ : SimpleGraph S}
    (hle : ∀ ⦃u v : S⦄, F₀.Adj u v → G.toSimpleGraph.Adj u.1 v.1) :
    liftSimpleSubgraph hle ≤ G :=
  Graph.restrict_le.trans (Graph.induce_le fun _ ⟨hx, _⟩ ↦ hx)

private lemma vertexSet_liftSimpleSubgraph {α β : Type*} {G : Graph α β} [G.Loopless]
    {S : Set V(G)} {F₀ : SimpleGraph S}
    (hle : ∀ ⦃u v : S⦄, F₀.Adj u v → G.toSimpleGraph.Adj u.1 v.1) :
    V(liftSimpleSubgraph hle) = {x : α | ∃ hx : x ∈ V(G), (⟨x, hx⟩ : V(G)) ∈ S} :=
  rfl

private lemma liftSimpleSubgraph_isLink_iff {α β : Type*} {G : Graph α β} [G.Loopless]
    {S : Set V(G)} {F₀ : SimpleGraph S}
    (hle : ∀ ⦃u v : S⦄, F₀.Adj u v → G.toSimpleGraph.Adj u.1 v.1)
    {e : β} {x y : α} :
    (liftSimpleSubgraph hle).IsLink e x y ↔
      ∃ (hx : x ∈ V(G)) (hxS : (⟨x, hx⟩ : V(G)) ∈ S)
        (hy : y ∈ V(G)) (hyS : (⟨y, hy⟩ : V(G)) ∈ S)
        (huv : F₀.Adj ⟨⟨x, hx⟩, hxS⟩ ⟨⟨y, hy⟩, hyS⟩),
        chosenEdge hle ⟨s(⟨⟨x, hx⟩, hxS⟩, ⟨⟨y, hy⟩, hyS⟩), huv⟩ = e := by
  constructor
  · rintro ⟨⟨p, rfl⟩, hlink, ⟨hx, hxS⟩, ⟨hy, hyS⟩⟩
    have hp := chosenEdge_isLink_out hle p
    have hinj : ∀ a b : S, a.1.1 = b.1.1 → a = b := fun a b h ↦ Subtype.ext (Subtype.ext h)
    let x' : S := ⟨⟨x, hx⟩, hxS⟩
    let y' : S := ⟨⟨y, hy⟩, hyS⟩
    have hpair : s(x', y') = p.1 := by
      rw [← Sym2.mk_fst_out_snd_out p.1, Sym2.eq_iff]
      rcases hlink.eq_and_eq_or_eq_and_eq hp with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨hinj _ _ h1, hinj _ _ h2⟩
      · exact Or.inr ⟨hinj _ _ h1, hinj _ _ h2⟩
    have hadj : F₀.Adj x' y' := by rw [← SimpleGraph.mem_edgeSet, hpair]; exact p.2
    refine ⟨hx, hxS, hy, hyS, hadj, ?_⟩
    congr 1; exact Subtype.ext hpair
  · rintro ⟨hx, hxS, hy, hyS, huv, rfl⟩
    exact ⟨⟨⟨s(⟨⟨x, hx⟩, hxS⟩, ⟨⟨y, hy⟩, hyS⟩), huv⟩, rfl⟩,
      chosenEdge_isLink hle huv, ⟨hx, hxS⟩, ⟨hy, hyS⟩⟩

private lemma liftSimpleSubgraph_adj_iff {α β : Type*} {G : Graph α β} [G.Loopless]
    {S : Set V(G)} {F₀ : SimpleGraph S}
    (hle : ∀ ⦃u v : S⦄, F₀.Adj u v → G.toSimpleGraph.Adj u.1 v.1) {x y : α} :
    (liftSimpleSubgraph hle).Adj x y ↔
      ∃ (hx : x ∈ V(G)) (hxS : (⟨x, hx⟩ : V(G)) ∈ S)
        (hy : y ∈ V(G)) (hyS : (⟨y, hy⟩ : V(G)) ∈ S),
        F₀.Adj ⟨⟨x, hx⟩, hxS⟩ ⟨⟨y, hy⟩, hyS⟩ :=
  ⟨fun ⟨_, he⟩ ↦ let ⟨hx, hxS, hy, hyS, huv, _⟩ := (liftSimpleSubgraph_isLink_iff hle).mp he
    ⟨hx, hxS, hy, hyS, huv⟩,
   fun ⟨hx, hxS, hy, hyS, huv⟩ ↦
    ⟨_, (liftSimpleSubgraph_isLink_iff hle).mpr ⟨hx, hxS, hy, hyS, huv, rfl⟩⟩⟩

private lemma liftSimpleSubgraph_simple {α β : Type*} {G : Graph α β} [G.Loopless]
    {S : Set V(G)} {F₀ : SimpleGraph S}
    (hle : ∀ ⦃u v : S⦄, F₀.Adj u v → G.toSimpleGraph.Adj u.1 v.1) :
    (liftSimpleSubgraph hle).Simple where
  toLoopless := ‹G.Loopless›.anti (liftSimpleSubgraph_le hle)
  eq_of_isLink _ _ _ _ h₁ h₂ := by
    obtain ⟨_, _, _, _, _, rfl⟩ := (liftSimpleSubgraph_isLink_iff hle).mp h₁
    obtain ⟨_, _, _, _, _, rfl⟩ := (liftSimpleSubgraph_isLink_iff hle).mp h₂
    rfl

private def liftSimpleSubgraphToSimpleIso {α β : Type*} {G : Graph α β} [G.Loopless]
    {S : Set V(G)} {F₀ : SimpleGraph S}
    (hle : ∀ ⦃u v : S⦄, F₀.Adj u v → G.toSimpleGraph.Adj u.1 v.1) :
    (liftSimpleSubgraph hle).toSimpleGraph ≃g F₀ where
  toFun u := ⟨⟨u.1, u.2.1⟩, u.2.2⟩
  invFun v := ⟨v.1.1, v.1.2, v.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' {u v} := by
    change F₀.Adj ⟨⟨u.1, u.2.1⟩, u.2.2⟩ ⟨⟨v.1, v.2.1⟩, v.2.2⟩ ↔
      (liftSimpleSubgraph hle).toSimpleGraph.Adj u v
    have : (liftSimpleSubgraph hle).Simple := liftSimpleSubgraph_simple hle
    rw [Graph.toSimpleGraph_adj_iff, liftSimpleSubgraph_adj_iff hle]
    exact ⟨fun h ↦ ⟨u.2.1, u.2.2, v.2.1, v.2.2, h⟩, fun ⟨_, _, _, _, h⟩ ↦ h⟩

private def ofSimpleGraphIsoOfIso {V₁ V₂ : Type*} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    (ψ : G₁ ≃g G₂) : (Graph.ofSimpleGraph G₁).Iso (Graph.ofSimpleGraph G₂) where
  vertexEquiv :=
    (Equiv.Set.univ V₁).trans ψ.toEquiv |>.trans (Equiv.Set.univ V₂).symm
  edgeEquiv :=
    { toFun := fun ⟨s, hs⟩ ↦ ⟨Sym2.map ψ s, by
        induction s using Sym2.inductionOn with | hf u v =>
        rw [Graph.edgeSet_ofSimpleGraph, SimpleGraph.mem_edgeSet] at hs
        simp only [Sym2.map_mk, Graph.edgeSet_ofSimpleGraph, SimpleGraph.mem_edgeSet]
        exact ψ.map_rel_iff.mpr hs⟩
      invFun := fun ⟨s, hs⟩ ↦ ⟨Sym2.map ψ.symm s, by
        induction s using Sym2.inductionOn with | hf u v =>
        rw [Graph.edgeSet_ofSimpleGraph, SimpleGraph.mem_edgeSet] at hs
        simp only [Sym2.map_mk, Graph.edgeSet_ofSimpleGraph, SimpleGraph.mem_edgeSet]
        exact ψ.symm.map_rel_iff.mpr hs⟩
      left_inv := fun ⟨s, _⟩ ↦ Subtype.ext (by
        induction s using Sym2.inductionOn with | hf u v => simp)
      right_inv := fun ⟨s, _⟩ ↦ Subtype.ext (by
        induction s using Sym2.inductionOn with | hf u v => simp) }
  map_isLink_iff e x y := by
    rcases e with ⟨s, hs⟩
    induction s using Sym2.inductionOn with | hf u v =>
    change (Graph.ofSimpleGraph G₂).IsLink s(ψ u, ψ v) (ψ x.1) (ψ y.1) ↔
      (Graph.ofSimpleGraph G₁).IsLink s(u, v) x.1 y.1
    simp only [Graph.ofSimpleGraph_isLink, SimpleGraph.mem_edgeSet, ψ.map_rel_iff]
    refine and_congr ?_ Iff.rfl
    constructor <;> intro h <;> rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · simp [ψ.injective h1, ψ.injective h2]
    · simp [ψ.injective h1, ψ.injective h2, Sym2.eq_swap]
    · simp [h1, h2]
    · simp [h1, h2, Sym2.eq_swap]

private noncomputable def liftSimpleSubgraphIso {α β : Type*} {G : Graph α β} [G.Loopless]
    {S : Set V(G)} {F₀ : SimpleGraph S}
    (hle : ∀ ⦃u v : S⦄, F₀.Adj u v → G.toSimpleGraph.Adj u.1 v.1) :
    (liftSimpleSubgraph hle).Iso (Graph.ofSimpleGraph F₀) :=
  let _ : (liftSimpleSubgraph hle).Simple := liftSimpleSubgraph_simple hle
  (liftSimpleSubgraph hle).ofSimpleGraphToSimpleGraphIso.symm.trans
    (ofSimpleGraphIsoOfIso (liftSimpleSubgraphToSimpleIso hle))

private lemma liftSimpleSubgraph_isForest {α β : Type*} {G : Graph α β} [G.Loopless]
    {S : Set V(G)} {F₀ : SimpleGraph S}
    (hle : ∀ ⦃u v : S⦄, F₀.Adj u v → G.toSimpleGraph.Adj u.1 v.1) :
    (liftSimpleSubgraph hle).IsForest ↔ F₀.IsAcyclic := by
  rw [(liftSimpleSubgraphIso hle).isForest_iff.symm, Graph.isForest_ofSimpleGraph_iff]

private lemma liftSimpleSubgraph_connected {α β : Type*} {G : Graph α β} [G.Loopless]
    {S : Set V(G)} {F₀ : SimpleGraph S}
    (hle : ∀ ⦃u v : S⦄, F₀.Adj u v → G.toSimpleGraph.Adj u.1 v.1)
    (hF₀ : F₀.Connected) : (liftSimpleSubgraph hle).Connected := by
  rw [Graph.connected_iff_toSimpleGraph_connected]
  exact (liftSimpleSubgraphToSimpleIso hle).connected_iff.mpr hF₀

end MultigraphLift

/-! ### 2. Star Removal Lemma on Multigraphs (`\label{a-lem-star-removal}`) -/

section StarRemovalBridge

private def starGraphOn {V : Type*} (c : V) (L : Finset V) (hc : c ∉ L) :
    SimpleGraph ↥(insert c (L : Set V)) where
  Adj u v := (u.1 = c ∧ v.1 ∈ L) ∨ (v.1 = c ∧ u.1 ∈ L)
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun _ h ↦ by rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact hc (h1 ▸ h2)⟩

private lemma starGraphOn_le {V : Type*} {H : SimpleGraph V} {c : V} {L : Finset V}
    (hcL : ∀ x ∈ L, H.Adj c x) (hc : c ∉ L)
    ⦃u v : ↥(insert c (L : Set V))⦄ (h : (starGraphOn c L hc).Adj u v) :
    H.Adj u.1 v.1 := by
  rcases h with ⟨huc, hvL⟩ | ⟨hvc, huL⟩
  · rw [huc]; exact hcL v.1 hvL
  · rw [hvc]; exact (hcL u.1 huL).symm

private lemma starGraphOn_connected {V : Type*} (c : V) (L : Finset V) (hc : c ∉ L) :
    (starGraphOn c L hc).Connected := by
  refine (SimpleGraph.connected_iff _).mpr ⟨fun u v ↦ ?_, ⟨⟨c, Set.mem_insert c _⟩⟩⟩
  let c' : ↥(insert c (L : Set V)) := ⟨c, Set.mem_insert c _⟩
  have hreach : ∀ w : ↥(insert c (L : Set V)), (starGraphOn c L hc).Reachable c' w := fun w ↦ by
    rcases w.2 with hwc | hwL
    · rw [show w = c' from Subtype.ext hwc]
    · exact SimpleGraph.Adj.reachable (Or.inl ⟨rfl, hwL⟩)
  exact (hreach u).symm.trans (hreach v)

/-- **Star removal lemma on multigraphs** (`\label{a-lem-star-removal}`): every connected
finite simple multigraph `G` on at least `3` vertices contains a large star subgraph `S ≤ G`
such that `G.deleteVerts V(S)` has at most one nontrivial connected component. -/
theorem exists_largeStar_delete_at_most_one_nontrivial_component_graph
    {α β : Type*} {G : Graph α β} [G.Simple] [Finite V(G)]
    (hconn : G.Connected) (hcard : 3 ≤ V(G).ncard) :
    ∃ S ≤ G, IsLargeStarGraph S ∧
      ∀ C₁ C₂ : (G.deleteVerts V(S)).toSimpleGraph.ConnectedComponent,
        C₁.IsNontrivial → C₂.IsNontrivial → C₁ = C₂ := by
  classical
  have hHconn : G.toSimpleGraph.Connected :=
    Graph.connected_iff_toSimpleGraph_connected.mp hconn
  have hHcard : 3 ≤ Nat.card V(G) := by rwa [Nat.card_coe_set_eq]
  obtain ⟨c, L, hcL, hLcard, huniq⟩ :=
    hHconn.exists_largeStar_delete_at_most_one_nontrivial_component hHcard
  have hc_not_L : c ∉ L := fun hc ↦ G.toSimpleGraph.ne_of_adj (hcL c hc) rfl
  let F₀ := starGraphOn c L hc_not_L
  have hle : ∀ ⦃u v : ↥(insert c (L : Set V(G)))⦄, F₀.Adj u v → G.toSimpleGraph.Adj u.1 v.1 :=
    starGraphOn_le hcL hc_not_L
  let S := liftSimpleSubgraph hle
  have hS_star : IsLargeStarGraph S := by
    rw [isLargeStarGraph_iff]
    refine ⟨liftSimpleSubgraph_simple hle,
      liftSimpleSubgraph_connected hle (starGraphOn_connected c L hc_not_L), ?_, ?_⟩
    · have hEeq : E(S).ncard = F₀.edgeSet.ncard := by
        rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
        exact Nat.card_congr
          ((liftSimpleSubgraphIso hle).edgeEquiv.trans (Graph.ofSimpleGraphEdgeSetEquiv F₀))
      let f : ↥(L : Set V(G)) → F₀.edgeSet := fun x ↦
        ⟨s(⟨c, Set.mem_insert c _⟩, ⟨x.1, Set.mem_insert_of_mem c x.2⟩), Or.inl ⟨rfl, x.2⟩⟩
      have hinj : Function.Injective f := fun x y hxy ↦ by
        rcases Sym2.eq_iff.mp (congrArg Subtype.val hxy) with ⟨_, h2⟩ | ⟨_, h2⟩
        · exact Subtype.ext (congrArg (fun z : ↥(insert c (L : Set V(G))) ↦ z.1) h2)
        · have hx_eq : x.1 = c := congrArg (fun z : ↥(insert c (L : Set V(G))) ↦ z.1) h2
          exact (hc_not_L (by rw [← hx_eq]; exact x.2)).elim
      have hle_card : L.card ≤ F₀.edgeSet.ncard := by
        rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card, ← Nat.card_coe_set_eq]
        exact Nat.card_le_card_of_injective f hinj
      omega
    · refine ⟨c.1, ⟨c.2, Set.mem_insert c _⟩, fun e he ↦ ?_⟩
      obtain ⟨x, y, hxy⟩ := S.exists_isLink_of_mem_edgeSet he
      obtain ⟨_, _, _, _, huv, _⟩ := (liftSimpleSubgraph_isLink_iff hle).mp hxy
      rcases huv with ⟨huc, _⟩ | ⟨hvc, _⟩
      · exact huc ▸ hxy.inc_left
      · exact hvc ▸ hxy.inc_right
  refine ⟨S, liftSimpleSubgraph_le hle, hS_star, ?_⟩
  have hset : {v : V(G) | (v : α) ∉ V(S)} = (insert c (L : Set V(G)))ᶜ := by
    ext v
    rw [Set.mem_ofPred_eq, Set.mem_compl_iff, vertexSet_liftSimpleSubgraph]
    exact ⟨fun hv h ↦ hv ⟨v.2, h⟩, fun hv ⟨_, h⟩ ↦ hv h⟩
  let e : (G.deleteVerts V(S)).toSimpleGraph ≃g
      G.toSimpleGraph.induce (insert c (L : Set V(G)))ᶜ :=
    (G.toSimpleGraphDeleteVertsIso V(S)).trans
      { toFun := fun v ↦ ⟨v.1, hset ▸ v.2⟩
        invFun := fun v ↦ ⟨v.1, hset.symm ▸ v.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_rel_iff' := Iff.rfl }
  intro C₁ C₂ hC₁ hC₂
  exact e.connectedComponentEquiv.injective
    (huniq _ _ ((SimpleGraph.Iso.isNontrivial_iff e C₁).mpr hC₁)
      ((SimpleGraph.Iso.isNontrivial_iff e C₂).mpr hC₂))

end StarRemovalBridge

/-! ### 3. Simple-Graph Almost-Star Forest Decomposition -/

section SimpleAlmostStar

private def IsStarComp {V : Type*} (F : SimpleGraph V) (C : F.ConnectedComponent) : Prop :=
  ∃ c ∈ C.supp, 2 ≤ {x ∈ C.supp | F.Adj c x}.ncard ∧
    ∀ x ∈ C.supp, ∀ y ∈ C.supp, F.Adj x y → x = c ∨ y = c

private def IsPathFourComp {V : Type*} (F : SimpleGraph V) (C : F.ConnectedComponent) : Prop :=
  Nonempty ((F.induce C.supp) ≃g SimpleGraph.pathGraph 4)

private def IsAlmostStarComponents {V : Type*} (F : SimpleGraph V) : Prop :=
  (∀ C : F.ConnectedComponent, IsStarComp F C ∨ IsPathFourComp F C) ∧
    (∀ C₁ C₂ : F.ConnectedComponent, IsPathFourComp F C₁ → IsPathFourComp F C₂ → C₁ = C₂)

private lemma isStarComp_of_iso {V₁ V₂ : Type*} {F₁ : SimpleGraph V₁} {F₂ : SimpleGraph V₂}
    {C₁ : F₁.ConnectedComponent} {C₂ : F₂.ConnectedComponent}
    (ψ : (F₁.induce C₁.supp) ≃g (F₂.induce C₂.supp)) (h : IsStarComp F₁ C₁) :
    IsStarComp F₂ C₂ := by
  obtain ⟨c, hc, hcard, hstar⟩ := h
  let c' := ψ ⟨c, hc⟩
  refine ⟨c'.1, c'.2, ?_, ?_⟩
  · have hbij : {x ∈ C₁.supp | F₁.Adj c x}.ncard = {y ∈ C₂.supp | F₂.Adj c'.1 y}.ncard := by
      refine Set.ncard_congr (fun x hx ↦ (ψ ⟨x, hx.1⟩).1)
        (fun x hx ↦ ⟨(ψ ⟨x, hx.1⟩).2, ψ.map_rel_iff.mpr hx.2⟩)
        (fun _ _ _ _ heq ↦ congrArg Subtype.val (ψ.injective (Subtype.ext heq))) ?_
      intro y ⟨hyC, hyadj⟩
      refine ⟨(ψ.symm ⟨y, hyC⟩).1, ⟨(ψ.symm ⟨y, hyC⟩).2, ?_⟩, ?_⟩
      · change (F₁.induce C₁.supp).Adj ⟨c, hc⟩ (ψ.symm ⟨y, hyC⟩)
        rw [← ψ.map_rel_iff]
        simpa [c'] using hyadj
      · simp
    omega
  · intro x hx y hy hxy
    have hadj₁ : F₁.Adj (ψ.symm ⟨x, hx⟩).1 (ψ.symm ⟨y, hy⟩).1 := ψ.symm.map_rel_iff.mpr hxy
    rcases hstar _ (ψ.symm ⟨x, hx⟩).2 _ (ψ.symm ⟨y, hy⟩).2 hadj₁ with hxc | hyc
    · left
      have h1 : ψ.symm ⟨x, hx⟩ = ⟨c, hc⟩ := Subtype.ext hxc
      simpa [c'] using congrArg (fun z : C₂.supp ↦ z.1) (congrArg ψ h1)
    · right
      have h2 : ψ.symm ⟨y, hy⟩ = ⟨c, hc⟩ := Subtype.ext hyc
      simpa [c'] using congrArg (fun z : C₂.supp ↦ z.1) (congrArg ψ h2)

private lemma isPathFourComp_of_iso {V₁ V₂ : Type*} {F₁ : SimpleGraph V₁} {F₂ : SimpleGraph V₂}
    {C₁ : F₁.ConnectedComponent} {C₂ : F₂.ConnectedComponent}
    (ψ : (F₁.induce C₁.supp) ≃g (F₂.induce C₂.supp)) (h : IsPathFourComp F₁ C₁) :
    IsPathFourComp F₂ C₂ :=
  let ⟨e⟩ := h; ⟨ψ.symm.trans e⟩

private lemma not_isStarComp_and_isPathFourComp {V : Type*} {F : SimpleGraph V}
    {C : F.ConnectedComponent} (hS : IsStarComp F C) (hP : IsPathFourComp F C) : False := by
  obtain ⟨c, hc, _, hstar⟩ := hS
  obtain ⟨e⟩ := hP
  generalize hk : e ⟨c, hc⟩ = k
  have hedge : ∀ i j : Fin 4, (SimpleGraph.pathGraph 4).Adj i j → i = k ∨ j = k := by
    intro i j hij
    rcases hstar _ (e.symm i).2 _ (e.symm j).2 (e.symm.map_rel_iff.mpr hij) with h1 | h2
    · left; simpa [hk] using congrArg e (Subtype.ext h1 : e.symm i = ⟨c, hc⟩)
    · right; simpa [hk] using congrArg e (Subtype.ext h2 : e.symm j = ⟨c, hc⟩)
  have h01 := hedge 0 1 (by simp [SimpleGraph.pathGraph_adj])
  have h23 := hedge 2 3 (by simp [SimpleGraph.pathGraph_adj])
  fin_cases k <;> simp at h01 h23

private lemma walk_mem_supp {V : Type*} {F : SimpleGraph V} {C : F.ConnectedComponent}
    {a b : V} (q : F.Walk a b) (ha : a ∈ C.supp) : b ∈ C.supp :=
  (C.mem_supp_iff b).mpr (((C.mem_supp_iff a).mp ha).symm.trans
    (SimpleGraph.ConnectedComponent.eq.mpr q.reachable)).symm

private def liftWalkToComp {V : Type*} {F : SimpleGraph V} (C : F.ConnectedComponent) :
    ∀ {a b : V} (q : F.Walk a b) (ha : a ∈ C.supp),
      (F.induce C.supp).Walk ⟨a, ha⟩ ⟨b, walk_mem_supp q ha⟩
  | _, _, .nil, _ => .nil
  | _, _, @SimpleGraph.Walk.cons _ _ _ m _ hxy q, ha =>
    let hm : m ∈ C.supp := C.mem_supp_of_adj_mem_supp ha hxy
    @SimpleGraph.Walk.cons _ (F.induce C.supp) ⟨_, ha⟩ ⟨m, hm⟩ _ hxy
      (liftWalkToComp C q hm)

private lemma liftWalkToComp_map {V : Type*} {F : SimpleGraph V} (C : F.ConnectedComponent) :
    ∀ {a b : V} (q : F.Walk a b) (ha : a ∈ C.supp),
      (liftWalkToComp C q ha).map C.toSimpleGraph_hom = q
  | _, _, .nil, _ => rfl
  | _, _, .cons _ q, _ => congrArg (SimpleGraph.Walk.cons _) (liftWalkToComp_map C q _)

private lemma isAcyclic_of_isAlmostStarComponents {V : Type*} {F : SimpleGraph V}
    (h : ∀ C : F.ConnectedComponent, IsStarComp F C ∨ IsPathFourComp F C) : F.IsAcyclic := by
  intro u p hp
  let C := F.connectedComponentMk u
  have hu : u ∈ C.supp := SimpleGraph.ConnectedComponent.connectedComponentMk_mem
  rcases h C with ⟨c, hc, _, hstar⟩ | hP4
  · cases p with
    | nil => exact hp.not_nil .nil
    | @cons _ v₁ _ h₁ q =>
      cases q with
      | nil => exact F.ne_of_adj h₁ rfl
      | @cons _ v₂ _ h₂ r =>
        cases r with
        | nil => have h3 := hp.three_le_length; simp at h3
        | @cons _ v₃ _ h₃ s =>
          have hnodup : (v₁ :: v₂ :: s.support).Nodup := by
            simpa [SimpleGraph.Walk.support_cons] using hp.isPath_tail.support_nodup
          have huv₁ : u ≠ v₁ := fun heq ↦ (List.nodup_cons.mp hnodup).1
            (by rw [← heq]; exact List.mem_cons_of_mem v₂ s.end_mem_support)
          have huv₂ : u ≠ v₂ := fun heq ↦ (List.nodup_cons.mp (List.nodup_cons.mp hnodup).2).1
            (by rw [← heq]; exact s.end_mem_support)
          have hv₁₂ : v₁ ≠ v₂ := fun heq ↦
            (List.nodup_cons.mp hnodup).1 (heq ▸ List.mem_cons_self)
          have hv₁₃ : v₁ ≠ v₃ := fun heq ↦ (List.nodup_cons.mp hnodup).1
            ((congrArg (· ∈ v₂ :: s.support) heq).mpr
              (List.mem_cons_of_mem v₂ s.start_mem_support))
          have hv₁ : v₁ ∈ C.supp := C.mem_supp_of_adj_mem_supp hu h₁
          have hv₂ : v₂ ∈ C.supp := C.mem_supp_of_adj_mem_supp hv₁ h₂
          have hv₃ : v₃ ∈ C.supp := C.mem_supp_of_adj_mem_supp hv₂ h₃
          rcases hstar u hu v₁ hv₁ h₁ with rfl | rfl
          · exact (hstar v₁ hv₁ v₂ hv₂ h₂).elim (fun e ↦ huv₁ e.symm) (fun e ↦ huv₂ e.symm)
          · exact (hstar v₂ hv₂ v₃ hv₃ h₃).elim (fun e ↦ hv₁₂ e.symm) (fun e ↦ hv₁₃ e.symm)
  · obtain ⟨e⟩ := hP4
    let q := liftWalkToComp C p hu
    have hq_cyc : q.IsCycle := by
      refine (SimpleGraph.Walk.isCycle_map_iff_of_injective
        (f := C.toSimpleGraph_hom) Subtype.val_injective).mp ?_
      change ((liftWalkToComp C p hu).map C.toSimpleGraph_hom).IsCycle
      rwa [liftWalkToComp_map]
    exact (e.isAcyclic_iff).mpr (SimpleGraph.isAcyclic_pathGraph 4) q hq_cyc

private lemma starGraphOn_isAlmostStarComponents {V : Type*} (c : V) (L : Finset V)
    (hc : c ∉ L) (hL : 2 ≤ L.card) :
    (∀ C : (starGraphOn c L hc).ConnectedComponent, IsStarComp (starGraphOn c L hc) C) ∧
      IsAlmostStarComponents (starGraphOn c L hc) := by
  have hconn := starGraphOn_connected c L hc
  have hstar : ∀ C : (starGraphOn c L hc).ConnectedComponent,
      IsStarComp (starGraphOn c L hc) C := by
    intro C
    let c' : ↥(insert c (L : Set V)) := ⟨c, Set.mem_insert c _⟩
    have hsupp : C.supp = Set.univ := by
      obtain ⟨w, hw⟩ := C.nonempty_supp
      ext x
      simp only [SimpleGraph.ConnectedComponent.mem_supp_iff, Set.mem_univ, iff_true]
      rw [← (C.mem_supp_iff w).mp hw]
      exact SimpleGraph.ConnectedComponent.eq.mpr (hconn.preconnected x w)
    refine ⟨c', by rw [hsupp]; exact Set.mem_univ _, ?_, ?_⟩
    · have hbij : {x ∈ C.supp | (starGraphOn c L hc).Adj c' x}.ncard = L.card := by
        rw [← Set.ncard_coe_finset]
        refine Set.ncard_congr (fun x _ ↦ x.1) ?_ (fun _ _ _ _ h ↦ Subtype.ext h) ?_
        · intro _ hx
          rcases hx.2 with ⟨_, hxL⟩ | ⟨_, hcL'⟩
          · exact hxL
          · exact (hc hcL').elim
        · intro y hy
          exact ⟨⟨y, Set.mem_insert_of_mem c hy⟩,
            ⟨by rw [hsupp]; exact Set.mem_univ _, Or.inl ⟨rfl, hy⟩⟩, rfl⟩
      omega
    · intro x _ y _ hxy
      rcases hxy with ⟨hxc, _⟩ | ⟨hyc, _⟩
      · exact Or.inl (Subtype.ext hxc)
      · exact Or.inr (Subtype.ext hyc)
  exact ⟨hstar, fun C ↦ Or.inl (hstar C), fun C₁ _ h₁ _ ↦
    (not_isStarComp_and_isPathFourComp (hstar C₁) h₁).elim⟩

private noncomputable def pathFourEquiv {V : Type*} (a b c d : V)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    ↥({a, b, c, d} : Set V) ≃ Fin 4 where
  toFun x := by
    classical
    exact if x.1 = a then 0 else if x.1 = b then 1 else if x.1 = c then 2 else 3
  invFun
    | 0 => ⟨a, by simp⟩
    | 1 => ⟨b, by simp⟩
    | 2 => ⟨c, by simp⟩
    | 3 => ⟨d, by simp⟩
  left_inv x := by
    classical
    rcases x with ⟨x, hx⟩
    rcases hx with rfl | rfl | rfl | rfl
    · simp
    · simp [hab.symm]
    · simp [hac.symm, hbc.symm]
    · simp [had.symm, hbd.symm, hcd.symm]
  right_inv i := by
    classical
    fin_cases i <;> simp [hab.symm, hac.symm, had.symm, hbc.symm, hbd.symm, hcd.symm]

private noncomputable def pathFourGraphOn {V : Type*} (a b c d : V)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    SimpleGraph ↥({a, b, c, d} : Set V) :=
  (SimpleGraph.pathGraph 4).comap (pathFourEquiv a b c d hab hac had hbc hbd hcd)

private lemma pathFourGraphOn_le {V : Type*} {H : SimpleGraph V} {a b c d : V}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (hab_adj : H.Adj a b) (hbc_adj : H.Adj b c) (hcd_adj : H.Adj c d)
    ⦃u v : ↥({a, b, c, d} : Set V)⦄ :
    (pathFourGraphOn a b c d hab hac had hbc hbd hcd).Adj u v → H.Adj u.1 v.1 := by
  intro huv
  let e := pathFourEquiv a b c d hab hac had hbc hbd hcd
  have h1 : (SimpleGraph.pathGraph 4).Adj (e u) (e v) := huv
  rw [← e.symm_apply_apply u, ← e.symm_apply_apply v]
  generalize e u = i at h1 ⊢
  generalize e v = j at h1 ⊢
  fin_cases i <;> fin_cases j <;> simp [SimpleGraph.pathGraph_adj] at h1
  exacts [hab_adj, hab_adj.symm, hbc_adj, hbc_adj.symm, hcd_adj, hcd_adj.symm]

private lemma pathFourGraphOn_isAlmostStarComponents {V : Type*} (a b c d : V)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    IsAlmostStarComponents (pathFourGraphOn a b c d hab hac had hbc hbd hcd) := by
  let F := pathFourGraphOn a b c d hab hac had hbc hbd hcd
  let iso : F ≃g SimpleGraph.pathGraph 4 :=
    { toEquiv := pathFourEquiv a b c d hab hac had hbc hbd hcd, map_rel_iff' := Iff.rfl }
  have hconn : F.Connected :=
    iso.connected_iff.mpr (SimpleGraph.connected_pathGraph.mpr (by decide))
  refine ⟨fun C ↦ Or.inr ?_, fun C₁ C₂ _ _ ↦ ?_⟩
  · have hsupp : C.supp = Set.univ := by
      obtain ⟨w, hw⟩ := C.nonempty_supp
      ext x
      simp only [SimpleGraph.ConnectedComponent.mem_supp_iff, Set.mem_univ, iff_true]
      rw [← (C.mem_supp_iff w).mp hw]
      exact SimpleGraph.ConnectedComponent.eq.mpr (hconn.preconnected x w)
    exact ⟨{ toFun := fun x ↦ iso x.1
             invFun := fun y ↦ ⟨iso.symm y, by rw [hsupp]; exact Set.mem_univ _⟩
             left_inv := fun x ↦ Subtype.ext (iso.symm_apply_apply x.1)
             right_inv := fun y ↦ iso.apply_symm_apply y
             map_rel_iff' := iso.map_rel_iff }⟩
  · obtain ⟨x₁, hx₁⟩ := C₁.nonempty_supp
    obtain ⟨x₂, hx₂⟩ := C₂.nonempty_supp
    exact ((C₁.mem_supp_iff x₁).mp hx₁).symm.trans
      ((SimpleGraph.ConnectedComponent.eq.mpr (hconn.preconnected x₁ x₂)).trans
        ((C₂.mem_supp_iff x₂).mp hx₂))

private def disjointUnionGraph {V : Type*} {S₁ S₂ : Set V} (_hdisj : Disjoint S₁ S₂)
    (F₁ : SimpleGraph S₁) (F₂ : SimpleGraph S₂) : SimpleGraph ↥(S₁ ∪ S₂) where
  Adj x y :=
    (∃ (hx : x.1 ∈ S₁) (hy : y.1 ∈ S₁), F₁.Adj ⟨x.1, hx⟩ ⟨y.1, hy⟩) ∨
      (∃ (hx : x.1 ∈ S₂) (hy : y.1 ∈ S₂), F₂.Adj ⟨x.1, hx⟩ ⟨y.1, hy⟩)
  symm := ⟨fun _ _ h ↦ by
    rcases h with ⟨hx, hy, h⟩ | ⟨hx, hy, h⟩
    · exact Or.inl ⟨hy, hx, h.symm⟩
    · exact Or.inr ⟨hy, hx, h.symm⟩⟩
  loopless := ⟨fun _ h ↦ by
    rcases h with ⟨_, _, h⟩ | ⟨_, _, h⟩
    · exact F₁.loopless.irrefl _ h
    · exact F₂.loopless.irrefl _ h⟩

private lemma disjointUnionGraph_le {V : Type*} {H : SimpleGraph V} {S₁ S₂ : Set V}
    (hdisj : Disjoint S₁ S₂) {F₁ : SimpleGraph S₁} {F₂ : SimpleGraph S₂}
    (hF₁ : ∀ ⦃u v : S₁⦄, F₁.Adj u v → H.Adj u.1 v.1)
    (hF₂ : ∀ ⦃u v : S₂⦄, F₂.Adj u v → H.Adj u.1 v.1)
    ⦃u v : ↥(S₁ ∪ S₂)⦄ :
    (disjointUnionGraph hdisj F₁ F₂).Adj u v → H.Adj u.1 v.1 := by
  rintro (⟨_, _, h⟩ | ⟨_, _, h⟩)
  · exact hF₁ h
  · exact hF₂ h

private lemma disjointUnionGraph_reach_fst {V : Type*} {S₁ S₂ : Set V} (hdisj : Disjoint S₁ S₂)
    {F₁ : SimpleGraph S₁} {F₂ : SimpleGraph S₂} {x y : ↥(S₁ ∪ S₂)}
    (hreach : (disjointUnionGraph hdisj F₁ F₂).Reachable x y)
    (hx : x.1 ∈ S₁) : ∃ hy : y.1 ∈ S₁, F₁.Reachable ⟨x.1, hx⟩ ⟨y.1, hy⟩ := by
  obtain ⟨p⟩ := hreach
  induction p with
  | nil => exact ⟨hx, SimpleGraph.Reachable.rfl⟩
  | @cons a b c hab _ ih =>
    rcases hab with ⟨_, hb1, h1⟩ | ⟨ha2, _, _⟩
    · obtain ⟨hc1, hbc⟩ := ih hb1
      exact ⟨hc1, (SimpleGraph.Adj.reachable h1).trans hbc⟩
    · exact ((Set.disjoint_left.mp hdisj) hx ha2).elim

private lemma disjointUnionGraph_lift_reach_fst {V : Type*} {S₁ S₂ : Set V}
    (hdisj : Disjoint S₁ S₂) {F₁ : SimpleGraph S₁} {F₂ : SimpleGraph S₂}
    {x y : S₁} (hreach : F₁.Reachable x y) :
    (disjointUnionGraph hdisj F₁ F₂).Reachable
      ⟨x.1, Set.mem_union_left S₂ x.2⟩ ⟨y.1, Set.mem_union_left S₂ y.2⟩ := by
  obtain ⟨p⟩ := hreach
  induction p with
  | nil => exact SimpleGraph.Reachable.rfl
  | @cons a b c hab _ ih =>
    exact (SimpleGraph.Adj.reachable (Or.inl ⟨a.2, b.2, hab⟩)).trans ih

private def disjointUnionGraphSwap {V : Type*} {S₁ S₂ : Set V} (hdisj : Disjoint S₁ S₂)
    (F₁ : SimpleGraph S₁) (F₂ : SimpleGraph S₂) :
    disjointUnionGraph hdisj F₁ F₂ ≃g disjointUnionGraph hdisj.symm F₂ F₁ where
  toFun x := ⟨x.1, Set.union_comm S₁ S₂ ▸ x.2⟩
  invFun x := ⟨x.1, Set.union_comm S₂ S₁ ▸ x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := by
    intro a b
    change (disjointUnionGraph hdisj.symm F₂ F₁).Adj ⟨a.1, _⟩ ⟨b.1, _⟩ ↔
      (disjointUnionGraph hdisj F₁ F₂).Adj a b
    constructor <;> rintro (⟨hx, hy, h⟩ | ⟨hx, hy, h⟩)
    exacts [Or.inr ⟨hx, hy, h⟩, Or.inl ⟨hx, hy, h⟩, Or.inr ⟨hx, hy, h⟩, Or.inl ⟨hx, hy, h⟩]

private lemma disjointUnionGraph_comp_fst {V : Type*} {S₁ S₂ : Set V}
    (hdisj : Disjoint S₁ S₂) {F₁ : SimpleGraph S₁} {F₂ : SimpleGraph S₂}
    (C : (disjointUnionGraph hdisj F₁ F₂).ConnectedComponent)
    {x₀ : ↥(S₁ ∪ S₂)} (hx₀ : x₀ ∈ C.supp) (hx₀1 : x₀.1 ∈ S₁) :
    ∃ C₁ : F₁.ConnectedComponent,
      (Subtype.val '' C.supp : Set V) = (Subtype.val '' C₁.supp : Set V) ∧
        Nonempty (((disjointUnionGraph hdisj F₁ F₂).induce C.supp) ≃g (F₁.induce C₁.supp)) := by
  let C₁ := F₁.connectedComponentMk ⟨x₀.1, hx₀1⟩
  have hmem₁ : ∀ {y : ↥(S₁ ∪ S₂)}, y ∈ C.supp →
      ∃ hy1 : y.1 ∈ S₁, ⟨y.1, hy1⟩ ∈ C₁.supp := fun {y} hy ↦ by
    obtain ⟨hy1, hry⟩ := disjointUnionGraph_reach_fst hdisj (C.reachable_of_mem_supp hx₀ hy) hx₀1
    exact ⟨hy1, SimpleGraph.ConnectedComponent.eq.mpr hry.symm⟩
  have hmemC : ∀ {y : S₁}, y ∈ C₁.supp →
      ⟨y.1, Set.mem_union_left S₂ y.2⟩ ∈ C.supp := fun {y} hy ↦ by
    have hry : F₁.Reachable ⟨x₀.1, hx₀1⟩ y := SimpleGraph.ConnectedComponent.eq.mp hy.symm
    exact (C.mem_supp_iff _).mpr
      ((SimpleGraph.ConnectedComponent.eq.mpr
        (disjointUnionGraph_lift_reach_fst hdisj hry).symm).trans
        ((C.mem_supp_iff x₀).mp hx₀))
  refine ⟨C₁, ?_, ⟨?_⟩⟩
  · ext v
    simp only [Set.mem_image, Subtype.exists, exists_and_right, exists_eq_right]
    exact ⟨fun ⟨_, hCv⟩ ↦ let ⟨hv1, hC₁v⟩ := hmem₁ hCv; ⟨hv1, hC₁v⟩,
      fun ⟨hv1, hC₁v⟩ ↦ ⟨Set.mem_union_left S₂ hv1, hmemC hC₁v⟩⟩
  · refine
      { toFun := fun y ↦ ⟨⟨y.1.1, (hmem₁ y.2).1⟩, (hmem₁ y.2).2⟩
        invFun := fun y ↦ ⟨⟨y.1.1, Set.mem_union_left S₂ y.1.2⟩, hmemC y.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_rel_iff' := fun {a b} ↦ ?_ }
    simp only [SimpleGraph.induce_adj]
    refine ⟨fun h ↦ Or.inl ⟨(hmem₁ a.2).1, (hmem₁ b.2).1, h⟩, ?_⟩
    rintro (⟨_, _, h⟩ | ⟨ha2, _, _⟩)
    · exact h
    · exact ((Set.disjoint_left.mp hdisj) (hmem₁ a.2).1 ha2).elim

private lemma disjointUnionGraph_component_cases {V : Type*} {S₁ S₂ : Set V}
    (hdisj : Disjoint S₁ S₂) {F₁ : SimpleGraph S₁} {F₂ : SimpleGraph S₂}
    (C : (disjointUnionGraph hdisj F₁ F₂).ConnectedComponent) :
    (∃ C₁ : F₁.ConnectedComponent,
      (Subtype.val '' C.supp : Set V) = (Subtype.val '' C₁.supp : Set V) ∧
        Nonempty (((disjointUnionGraph hdisj F₁ F₂).induce C.supp) ≃g (F₁.induce C₁.supp))) ∨
      (∃ C₂ : F₂.ConnectedComponent,
        (Subtype.val '' C.supp : Set V) = (Subtype.val '' C₂.supp : Set V) ∧
          Nonempty (((disjointUnionGraph hdisj F₁ F₂).induce C.supp) ≃g
            (F₂.induce C₂.supp))) := by
  obtain ⟨x₀, hx₀⟩ := C.nonempty_supp
  rcases x₀.2 with hx₀1 | hx₀2
  · exact Or.inl (disjointUnionGraph_comp_fst hdisj C hx₀ hx₀1)
  · right
    let swap := disjointUnionGraphSwap hdisj F₁ F₂
    let C' := swap.connectedComponentEquiv C
    have hx₀' : swap x₀ ∈ C'.supp :=
      SimpleGraph.ConnectedComponent.iso_image_comp_eq_map_iff_eq_comp.mpr hx₀
    obtain ⟨C₂, heq, ⟨ψ⟩⟩ := disjointUnionGraph_comp_fst hdisj.symm C' hx₀' hx₀2
    let eC : ((disjointUnionGraph hdisj F₁ F₂).induce C.supp) ≃g
        ((disjointUnionGraph hdisj.symm F₂ F₁).induce C'.supp) :=
      { toFun := fun y ↦ ⟨swap y.1,
          SimpleGraph.ConnectedComponent.iso_image_comp_eq_map_iff_eq_comp.mpr y.2⟩
        invFun := fun y ↦ ⟨swap.symm y.1,
          SimpleGraph.ConnectedComponent.iso_inv_image_comp_eq_iff_eq_map.mpr y.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_rel_iff' := swap.map_rel_iff }
    have hCeq : (Subtype.val '' C.supp : Set V) = (Subtype.val '' C'.supp : Set V) := by
      ext v
      simp only [Set.mem_image, Subtype.exists, exists_and_right, exists_eq_right]
      refine ⟨fun ⟨hv, hCv⟩ ↦ ⟨Set.union_comm S₁ S₂ ▸ hv, ?_⟩,
        fun ⟨hv, hC'v⟩ ↦ ⟨Set.union_comm S₂ S₁ ▸ hv, ?_⟩⟩
      · exact (SimpleGraph.ConnectedComponent.iso_image_comp_eq_map_iff_eq_comp.mpr hCv :
          swap ⟨v, hv⟩ ∈ C'.supp)
      · exact (SimpleGraph.ConnectedComponent.iso_inv_image_comp_eq_iff_eq_map.mpr hC'v :
          swap.symm ⟨v, hv⟩ ∈ C.supp)
    exact ⟨C₂, hCeq.trans heq, ⟨eC.trans ψ⟩⟩

private lemma disjointUnionGraph_isAlmostStarComponents {V : Type*} {S₁ S₂ : Set V}
    (hdisj : Disjoint S₁ S₂) {F₁ : SimpleGraph S₁} {F₂ : SimpleGraph S₂}
    (hF₁ : ∀ C₁ : F₁.ConnectedComponent, IsStarComp F₁ C₁)
    (hF₂ : IsAlmostStarComponents F₂) :
    IsAlmostStarComponents (disjointUnionGraph hdisj F₁ F₂) := by
  refine ⟨fun C ↦ ?_, fun C₁ C₂ hP₁ hP₂ ↦ ?_⟩
  · rcases disjointUnionGraph_component_cases hdisj C with ⟨C₁, _, ⟨ψ⟩⟩ | ⟨C₂, _, ⟨ψ⟩⟩
    · exact Or.inl (isStarComp_of_iso ψ.symm (hF₁ C₁))
    · rcases hF₂.1 C₂ with hS | hP
      · exact Or.inl (isStarComp_of_iso ψ.symm hS)
      · exact Or.inr (isPathFourComp_of_iso ψ.symm hP)
  · have hfrom₂ : ∀ C : (disjointUnionGraph hdisj F₁ F₂).ConnectedComponent,
        IsPathFourComp (disjointUnionGraph hdisj F₁ F₂) C →
        ∃ K : F₂.ConnectedComponent,
          (Subtype.val '' C.supp : Set V) = (Subtype.val '' K.supp : Set V) ∧
            IsPathFourComp F₂ K := by
      intro C hPC
      rcases disjointUnionGraph_component_cases hdisj C with ⟨K₁, _, ⟨ψ⟩⟩ | ⟨K₂, heq, ⟨ψ⟩⟩
      · exact (not_isStarComp_and_isPathFourComp (hF₁ K₁) (isPathFourComp_of_iso ψ hPC)).elim
      · exact ⟨K₂, heq, isPathFourComp_of_iso ψ hPC⟩
    obtain ⟨K₁, heq₁, hPK₁⟩ := hfrom₂ C₁ hP₁
    obtain ⟨K₂, heq₂, hPK₂⟩ := hfrom₂ C₂ hP₂
    have himg : (Subtype.val '' C₁.supp : Set V) = (Subtype.val '' C₂.supp : Set V) := by
      rw [heq₁, heq₂, hF₂.2 K₁ K₂ hPK₁ hPK₂]
    obtain ⟨x₁, hx₁⟩ := C₁.nonempty_supp
    have hx₁_mem : x₁.1 ∈ (Subtype.val '' C₂.supp : Set V) := by
      rw [← himg]; exact ⟨x₁, hx₁, rfl⟩
    obtain ⟨x₂, hx₂, h1⟩ := hx₁_mem
    exact SimpleGraph.ConnectedComponent.eq_of_common_vertex hx₁ (Subtype.ext h1 ▸ hx₂)

private lemma exists_adj_across_set {V : Type*} {H : SimpleGraph V} (hH : H.Connected)
    {T : Set V} (hT : T.Nonempty) (hTc : ∃ w : V, w ∉ T) :
    ∃ x ∈ T, ∃ z ∉ T, H.Adj x z := by
  obtain ⟨y₀, hy₀⟩ := hT
  obtain ⟨w₀, hw₀⟩ := hTc
  obtain ⟨p⟩ := hH.preconnected w₀ y₀
  have aux : ∀ {a b : V} (q : H.Walk a b), a ∉ T → b ∈ T → ∃ x ∈ T, ∃ z ∉ T, H.Adj x z := by
    intro a b q ha hb
    induction q with
    | nil => exact (ha hb).elim
    | @cons a m b hadj _ ih =>
      by_cases hm : m ∈ T
      · exact ⟨m, hm, a, ha, hadj.symm⟩
      · exact ih hm hb
  exact aux p hw₀ hy₀

private lemma exists_almostStarForest_simple_aux :
    ∀ (n : ℕ) {V : Type*} [Finite V] (H : SimpleGraph V),
      Nat.card V = n → H.Connected → 3 ≤ n →
      ∃ (S : Set V) (F₀ : SimpleGraph S),
        (∀ ⦃u v : S⦄, F₀.Adj u v → H.Adj u.1 v.1) ∧
        F₀.IsAcyclic ∧
        IsAlmostStarComponents F₀ ∧
        H.IsIndepSet Sᶜ := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro V _ H hcard hH hn
    classical
    by_cases hn3 : n = 3
    · subst hn3
      obtain ⟨c, L, hcL, hL⟩ := hH.exists_largeStar (hcard ▸ le_rfl)
      have hc_not_L : c ∉ L := fun hc ↦ H.ne_of_adj (hcL c hc) rfl
      let S : Set V := insert c (L : Set V)
      have hcomp := (starGraphOn_isAlmostStarComponents c L hc_not_L hL).2
      have hind : H.IsIndepSet Sᶜ := by
        have := Fintype.ofFinite V
        rw [Nat.card_eq_fintype_card] at hcard
        have hScard : (insert c L).card = Fintype.card V := by
          have := Finset.card_insert_of_notMem hc_not_L
          have := Finset.card_le_univ (insert c L)
          omega
        have hSset : S = Set.univ := by
          ext x
          have hx := (Finset.eq_univ_of_card _ hScard) ▸ Finset.mem_univ x
          simpa [S] using hx
        rw [hSset, Set.compl_univ]
        simp [SimpleGraph.IsIndepSet]
      exact ⟨S, starGraphOn c L hc_not_L, starGraphOn_le hcL hc_not_L,
        isAcyclic_of_isAlmostStarComponents hcomp.1, hcomp, hind⟩
    · have hn4 : 4 ≤ n := by omega
      obtain ⟨c, L, hcL, hL, huniq⟩ :=
        hH.exists_largeStar_delete_at_most_one_nontrivial_component (hcard ▸ hn)
      have hc_not_L : c ∉ L := fun hc ↦ H.ne_of_adj (hcL c hc) rfl
      let R : Set V := (insert c (L : Set V))ᶜ
      by_cases hexK : ∃ K : (H.induce R).ConnectedComponent, K.IsNontrivial
      · obtain ⟨K, hKnontriv⟩ := hexK
        let KV : Set V := Subtype.val '' K.supp
        let I : Set V := R \ KV
        have hKV_sub : KV ⊆ R := by rintro x ⟨⟨_, hx'⟩, _, rfl⟩; exact hx'
        have hI_no_adj : ∀ x ∈ I, ∀ y ∈ R, ¬ H.Adj x y := by
          intro x ⟨hxR, hxKV⟩ y hyR hxy
          let Cx := (H.induce R).connectedComponentMk ⟨x, hxR⟩
          have hCx_nontriv : Cx.IsNontrivial := by
            rw [SimpleGraph.ConnectedComponent.isNontrivial_iff_exists_adj]
            refine ⟨⟨x, hxR⟩, ⟨y, hyR⟩, rfl, ?_, hxy⟩
            exact SimpleGraph.ConnectedComponent.eq.mpr
              (SimpleGraph.Adj.reachable (show (H.induce R).Adj ⟨y, hyR⟩ ⟨x, hxR⟩ from hxy.symm))
          have hxK : ⟨x, hxR⟩ ∈ K.supp := by
            rw [← huniq Cx K hCx_nontriv hKnontriv]
            exact SimpleGraph.ConnectedComponent.connectedComponentMk_mem
          exact hxKV ⟨⟨x, hxR⟩, hxK, rfl⟩
        have hI_indep : H.IsIndepSet I := fun _ hx _ hy _ hxy ↦ hI_no_adj _ hx _ hy.1 hxy
        have hK_card_lt : Nat.card K.supp < n := by
          rw [← hcard]
          let f : K.supp → V := fun x ↦ x.1.1
          have hinj : Function.Injective f := fun _ _ h ↦ Subtype.ext (Subtype.ext h)
          have hmiss : c ∉ Set.range f := by
            rintro ⟨⟨⟨x, hxR⟩, _⟩, hx_eq⟩
            exact hxR (by rw [show x = c from hx_eq]; exact Set.mem_insert c _)
          have hne : Set.range f ≠ Set.univ := fun heq ↦
            hmiss (by rw [heq]; exact Set.mem_univ c)
          have hlt := Set.ncard_lt_ncard (Set.ssubset_univ_iff.mpr hne) Set.finite_univ
          rwa [Set.ncard_range_of_injective hinj, Set.ncard_univ] at hlt
        have hK_two : 2 ≤ Nat.card K.supp :=
          (SimpleGraph.ConnectedComponent.isNontrivial_iff_two_le_ncard K).mp hKnontriv
        by_cases hK_three : 3 ≤ Nat.card K.supp
        · obtain ⟨S_K, F_K, hF_K_le, _, hF_K_comp, hF_K_ind⟩ :=
            ih (Nat.card K.supp) hK_card_lt ((H.induce R).induce K.supp)
              rfl K.connected_toSimpleGraph hK_three
          let S₁ : Set V := insert c (L : Set V)
          let S₂ : Set V := {x : V | ∃ (hx : x ∈ R) (hxK : ⟨x, hx⟩ ∈ K.supp),
            ⟨⟨x, hx⟩, hxK⟩ ∈ S_K}
          let e₂ : S₂ ≃ S_K :=
            { toFun := fun x ↦ ⟨⟨⟨x.1, x.2.1⟩, x.2.2.1⟩, x.2.2.2⟩
              invFun := fun y ↦ ⟨y.1.1.1, y.1.1.2, y.1.2, y.2⟩
              left_inv := fun _ ↦ rfl
              right_inv := fun _ ↦ rfl }
          let F₁ := starGraphOn c L hc_not_L
          let F₂ := F_K.comap e₂
          have hdisj : Disjoint S₁ S₂ := Set.disjoint_left.mpr fun _ hx₁ hx₂ ↦ hx₂.1 hx₁
          let hiso₂ : F₂ ≃g F_K := { toEquiv := e₂, map_rel_iff' := Iff.rfl }
          have hF₂_comp : IsAlmostStarComponents F₂ := by
            have hcompC : ∀ C : F₂.ConnectedComponent,
                Nonempty ((F₂.induce C.supp) ≃g
                  (F_K.induce (hiso₂.connectedComponentEquiv C).supp)) := fun C ↦
              ⟨{ toFun := fun x ↦ ⟨hiso₂ x.1,
                    SimpleGraph.ConnectedComponent.iso_image_comp_eq_map_iff_eq_comp.mpr x.2⟩
                 invFun := fun y ↦ ⟨hiso₂.symm y.1,
                    SimpleGraph.ConnectedComponent.iso_inv_image_comp_eq_iff_eq_map.mpr y.2⟩
                 left_inv := fun x ↦ Subtype.ext (hiso₂.symm_apply_apply x.1)
                 right_inv := fun y ↦ Subtype.ext (hiso₂.apply_symm_apply y.1)
                 map_rel_iff' := hiso₂.map_rel_iff }⟩
            refine ⟨fun C ↦ ?_, fun C₁ C₂ h₁ h₂ ↦ ?_⟩
            · obtain ⟨ψ⟩ := hcompC C
              rcases hF_K_comp.1 (hiso₂.connectedComponentEquiv C) with hS | hP
              · exact Or.inl (isStarComp_of_iso ψ.symm hS)
              · exact Or.inr (isPathFourComp_of_iso ψ.symm hP)
            · obtain ⟨ψ₁⟩ := hcompC C₁
              obtain ⟨ψ₂⟩ := hcompC C₂
              exact hiso₂.connectedComponentEquiv.injective
                (hF_K_comp.2 _ _ (isPathFourComp_of_iso ψ₁ h₁) (isPathFourComp_of_iso ψ₂ h₂))
          have hcomp₀ := disjointUnionGraph_isAlmostStarComponents hdisj
            (starGraphOn_isAlmostStarComponents c L hc_not_L hL).1 hF₂_comp
          have hind₀ : H.IsIndepSet (S₁ ∪ S₂)ᶜ := by
            intro x hx y hy _ hxy
            have hxR : x ∈ R := fun h ↦ hx (Set.mem_union_left S₂ h)
            have hyR : y ∈ R := fun h ↦ hy (Set.mem_union_left S₂ h)
            by_cases hxK : ⟨x, hxR⟩ ∈ K.supp
            · by_cases hyK : ⟨y, hyR⟩ ∈ K.supp
              · exact hF_K_ind (fun h ↦ hx (Set.mem_union_right S₁ ⟨hxR, hxK, h⟩))
                  (fun h ↦ hy (Set.mem_union_right S₁ ⟨hyR, hyK, h⟩))
                  (fun h ↦ H.ne_of_adj hxy (congrArg (fun z : K.supp ↦ z.1.1) h)) hxy
              · exact hI_no_adj y ⟨hyR, fun ⟨y', hy'K, heq⟩ ↦
                  hyK ((Subtype.ext heq : y' = ⟨y, hyR⟩) ▸ hy'K)⟩ x hxR hxy.symm
            · exact hI_no_adj x ⟨hxR, fun ⟨x', hx'K, heq⟩ ↦
                hxK ((Subtype.ext heq : x' = ⟨x, hxR⟩) ▸ hx'K)⟩ y hyR hxy
          exact ⟨S₁ ∪ S₂, disjointUnionGraph hdisj F₁ F₂,
            disjointUnionGraph_le hdisj (starGraphOn_le hcL hc_not_L) (fun _ _ h ↦ hF_K_le h),
            isAcyclic_of_isAlmostStarComponents hcomp₀.1, hcomp₀, hind₀⟩
        · have hK_eq_two : Nat.card K.supp = 2 := by omega
          have := Fintype.ofFinite K.supp
          rw [Nat.card_eq_fintype_card] at hK_eq_two
          obtain ⟨a₀, ha₀⟩ := K.nonempty_supp
          obtain ⟨b₀, hb₀, hab₀⟩ := hKnontriv.exists_adj_of_mem ha₀
          have hab₀_ne : (⟨a₀, ha₀⟩ : K.supp) ≠ ⟨b₀, hb₀⟩ := fun heq ↦
            (H.induce R).ne_of_adj hab₀ (congrArg Subtype.val heq)
          have hK_pair : ∀ x : K.supp, x = ⟨a₀, ha₀⟩ ∨ x = ⟨b₀, hb₀⟩ := by
            have hsub := Finset.eq_univ_of_card ({⟨a₀, ha₀⟩, ⟨b₀, hb₀⟩} : Finset K.supp)
              (by rw [Finset.card_pair hab₀_ne, hK_eq_two])
            intro x
            have hx := Finset.mem_univ x
            rw [← hsub] at hx
            simpa using hx
          have hKV_pair : KV = {a₀.1, b₀.1} := by
            ext x
            refine ⟨?_, fun hx ↦ hx.elim (fun h ↦ h ▸ ⟨a₀, ha₀, rfl⟩) (fun h ↦ h ▸ ⟨b₀, hb₀, rfl⟩)⟩
            rintro ⟨⟨x', hx'⟩, hx'K, rfl⟩
            rcases hK_pair ⟨⟨x', hx'⟩, hx'K⟩ with h | h
            · exact Or.inl (congrArg (fun z : K.supp ↦ z.1.1) h)
            · exact Or.inr (congrArg (fun z : K.supp ↦ z.1.1) h)
          obtain ⟨u', hu'KV, z, hz_notKV, hu'z⟩ :=
            exists_adj_across_set hH (T := KV) ⟨a₀.1, ⟨a₀, ha₀, rfl⟩⟩
              ⟨c, fun ⟨⟨x, hxR⟩, _, heq⟩ ↦
                hxR (by rw [show x = c from heq]; exact Set.mem_insert c _)⟩
          have hz_star : z ∈ insert c (L : Set V) := by
            by_contra hzR
            exact hI_no_adj z ⟨hzR, hz_notKV⟩ u' (hKV_sub hu'KV) hu'z.symm
          have huv_cases : ∃ u v : V, KV = {u, v} ∧ u ∈ R ∧ v ∈ R ∧ u ≠ v ∧
              H.Adj u v ∧ H.Adj u z := by
            rw [hKV_pair] at hu'KV
            rcases hu'KV with rfl | rfl
            · exact ⟨a₀.1, b₀.1, hKV_pair, a₀.2, b₀.2,
                fun h ↦ hab₀_ne (Subtype.ext (Subtype.ext h)), hab₀, hu'z⟩
            · exact ⟨b₀.1, a₀.1, hKV_pair.trans (Set.pair_comm _ _), b₀.2, a₀.2,
                fun h ↦ hab₀_ne (Subtype.ext (Subtype.ext h.symm)), hab₀.symm, hu'z⟩
          obtain ⟨u, v, hKV_uv, huR, hvR, huv_ne, huv_adj, huz_adj⟩ := huv_cases
          have hI_mem : ∀ x ∈ R, x ≠ u → x ≠ v → x ∈ I := fun x hxR hxu hxv ↦
            ⟨hxR, fun hxKV ↦ by rw [hKV_uv] at hxKV; exact hxKV.elim hxu hxv⟩
          by_cases huc : H.Adj u c
          · let L' := insert u L
            have hcL' : ∀ x ∈ L', H.Adj c x := fun x hx ↦
              (Finset.mem_insert.mp hx).elim (fun h ↦ h ▸ huc.symm) (hcL x)
            have hL' : 2 ≤ L'.card := le_trans hL (Finset.card_le_card (Finset.subset_insert u L))
            have hc_not_L' : c ∉ L' := fun hc ↦ H.ne_of_adj (hcL' c hc) rfl
            let S : Set V := insert c (L' : Set V)
            have hcomp₀ := (starGraphOn_isAlmostStarComponents c L' hc_not_L' hL').2
            have hind₀ : H.IsIndepSet Sᶜ := by
              have hsub : Sᶜ ⊆ insert v I := fun x hx ↦ by
                by_cases hxv : x = v
                · exact Or.inl hxv
                · right
                  have hxR : x ∈ R := fun hm ↦ (Set.mem_insert_iff.mp hm).elim
                    (fun h ↦ hx (by rw [h]; exact Set.mem_insert c _))
                    (fun h ↦ hx (Set.mem_insert_of_mem c (Finset.mem_insert_of_mem h)))
                  exact hI_mem x hxR (fun h ↦ hx (by
                    rw [h]; exact Set.mem_insert_of_mem c (Finset.mem_insert_self u L))) hxv
              intro x hx y hy hne hxy
              rcases hsub hx with rfl | hxI <;> rcases hsub hy with rfl | hyI
              · exact hne rfl
              · exact hI_no_adj y hyI x hvR hxy.symm
              · exact hI_no_adj x hxI y hvR hxy
              · exact hI_no_adj x hxI y hyI.1 hxy
            exact ⟨S, starGraphOn c L' hc_not_L', starGraphOn_le hcL' hc_not_L',
              isAcyclic_of_isAlmostStarComponents hcomp₀.1, hcomp₀, hind₀⟩
          · have hzc : z ≠ c := fun h ↦ huc (h ▸ huz_adj)
            have hzL : z ∈ L := (Set.mem_insert_iff.mp hz_star).resolve_left hzc
            let x₁ := z
            by_cases hL3 : 3 ≤ L.card
            · let L₁ : Finset V := {v, x₁}
              let L₂ : Finset V := L.erase x₁
              have hvx₁ : v ≠ x₁ := fun h ↦ hvR (h ▸ Set.mem_insert_of_mem c hzL)
              have hL₁_card : 2 ≤ L₁.card := by rw [Finset.card_pair hvx₁]
              have hL₂_card : 2 ≤ L₂.card := by
                have : L₂.card = L.card - 1 := Finset.card_erase_of_mem hzL
                omega
              have huL₁ : ∀ w ∈ L₁, H.Adj u w := fun w hw ↦ by
                simp only [L₁, Finset.mem_insert, Finset.mem_singleton] at hw
                exact hw.elim (fun h ↦ h ▸ huv_adj) (fun h ↦ h ▸ huz_adj)
              have hcL₂ : ∀ w ∈ L₂, H.Adj c w := fun w hw ↦ hcL w (Finset.erase_subset x₁ L hw)
              have hu_not_L₁ : u ∉ L₁ := fun hu ↦ H.ne_of_adj (huL₁ u hu) rfl
              have hc_not_L₂ : c ∉ L₂ := fun hc ↦ H.ne_of_adj (hcL₂ c hc) rfl
              let S₁ : Set V := insert u (L₁ : Set V)
              let S₂ : Set V := insert c (L₂ : Set V)
              have hdisj : Disjoint S₁ S₂ := Set.disjoint_left.mpr fun w hw₁ hw₂ ↦ by
                have hw₂_star : w ∈ insert c (L : Set V) := hw₂.elim
                  (fun h ↦ by rw [h]; exact Set.mem_insert c _)
                  (fun h ↦ Set.mem_insert_of_mem c (Finset.erase_subset x₁ L h))
                rcases hw₁ with rfl | hwL₁
                · exact huR hw₂_star
                · simp only [L₁, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hwL₁
                  rcases hwL₁ with rfl | rfl
                  · exact hvR hw₂_star
                  · exact hw₂.elim hzc (Finset.notMem_erase x₁ L)
              have hcomp₀ := disjointUnionGraph_isAlmostStarComponents hdisj
                (starGraphOn_isAlmostStarComponents u L₁ hu_not_L₁ hL₁_card).1
                (starGraphOn_isAlmostStarComponents c L₂ hc_not_L₂ hL₂_card).2
              have hind₀ : H.IsIndepSet (S₁ ∪ S₂)ᶜ := hI_indep.mono fun w hw ↦ by
                have hwR : w ∈ R := fun hmem ↦ (Set.mem_insert_iff.mp hmem).elim
                  (fun h ↦ hw (Set.mem_union_right S₁ (by rw [h]; exact Set.mem_insert c _)))
                  (fun hwL ↦ by
                    by_cases hwx : w = x₁
                    · exact hw (Set.mem_union_left S₂
                        (Set.mem_insert_of_mem u (by simp [L₁, hwx])))
                    · exact hw (Set.mem_union_right S₁
                        (Set.mem_insert_of_mem c (Finset.mem_erase.mpr ⟨hwx, hwL⟩))))
                exact hI_mem w hwR
                  (fun h ↦ hw (Set.mem_union_left S₂ (by rw [h]; exact Set.mem_insert u _)))
                  (fun h ↦ hw (Set.mem_union_left S₂ (Set.mem_insert_of_mem u (by simp [L₁, h]))))
              exact ⟨S₁ ∪ S₂, disjointUnionGraph hdisj (starGraphOn u L₁ hu_not_L₁)
                (starGraphOn c L₂ hc_not_L₂),
                disjointUnionGraph_le hdisj (starGraphOn_le huL₁ hu_not_L₁)
                  (starGraphOn_le hcL₂ hc_not_L₂),
                isAcyclic_of_isAlmostStarComponents hcomp₀.1, hcomp₀, hind₀⟩
            · have hL_eq_two : L.card = 2 := by omega
              obtain ⟨y, hy_erase⟩ := Finset.card_eq_one.mp
                (by rw [Finset.card_erase_of_mem hzL, hL_eq_two])
              have hyL : y ∈ L := Finset.erase_subset x₁ L (hy_erase ▸ Finset.mem_singleton_self y)
              have hyx₁ : y ≠ x₁ := (Finset.mem_erase.mp (hy_erase ▸ Finset.mem_singleton_self y)).1
              have hL_pair : ∀ w ∈ L, w = x₁ ∨ w = y := fun w hw ↦ by
                by_cases hwx : w = x₁
                · exact Or.inl hwx
                · exact Or.inr (Finset.mem_singleton.mp (hy_erase ▸ Finset.mem_erase.mpr ⟨hwx, hw⟩))
              by_cases hw_ex : ∃ w ∈ I, H.Adj y w
              · obtain ⟨w, hwI, hyw⟩ := hw_ex
                let L₁ : Finset V := {v, x₁}
                let L₂ : Finset V := {c, w}
                have hvx₁ : v ≠ x₁ := fun h ↦ hvR (h ▸ Set.mem_insert_of_mem c hzL)
                have hcw : c ≠ w := fun h ↦ hwI.1 (by rw [← h]; exact Set.mem_insert c _)
                have huL₁ : ∀ a ∈ L₁, H.Adj u a := fun a ha ↦ by
                  simp only [L₁, Finset.mem_insert, Finset.mem_singleton] at ha
                  exact ha.elim (fun h ↦ h ▸ huv_adj) (fun h ↦ h ▸ huz_adj)
                have hyL₂ : ∀ a ∈ L₂, H.Adj y a := fun a ha ↦ by
                  simp only [L₂, Finset.mem_insert, Finset.mem_singleton] at ha
                  exact ha.elim (fun h ↦ h ▸ (hcL y hyL).symm) (fun h ↦ h ▸ hyw)
                have hu_not_L₁ : u ∉ L₁ := fun hu ↦ H.ne_of_adj (huL₁ u hu) rfl
                have hy_not_L₂ : y ∉ L₂ := fun hy ↦ H.ne_of_adj (hyL₂ y hy) rfl
                let S₁ : Set V := insert u (L₁ : Set V)
                let S₂ : Set V := insert y (L₂ : Set V)
                have hdisj : Disjoint S₁ S₂ := Set.disjoint_left.mpr fun a ha₁ ha₂ ↦ by
                  have hKV_not_S₂ : ∀ k ∈ KV, k ∉ S₂ := fun k hk hkS₂ ↦ by
                    rcases hkS₂ with hky | hkL₂
                    · exact hKV_sub hk (by rw [hky]; exact Set.mem_insert_of_mem c hyL)
                    · simp only [L₂, Finset.mem_coe, Finset.mem_insert,
                        Finset.mem_singleton] at hkL₂
                      rcases hkL₂ with hkc | hkw
                      · exact hKV_sub hk (by rw [hkc]; exact Set.mem_insert c _)
                      · exact hwI.2 (hkw ▸ hk)
                  rcases ha₁ with hau | haL₁
                  · exact hKV_not_S₂ u (by rw [hKV_uv]; exact Set.mem_insert u _) (hau ▸ ha₂)
                  · simp only [L₁, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at haL₁
                    rcases haL₁ with hav | hax₁
                    · exact hKV_not_S₂ v (by rw [hKV_uv]; exact Set.mem_insert_of_mem u rfl)
                        (hav ▸ ha₂)
                    · simp only [S₂, Set.mem_insert_iff, Finset.mem_coe, L₂, Finset.mem_insert,
                        Finset.mem_singleton] at ha₂
                      rcases ha₂ with hay | hac | haw
                      · exact hyx₁ (hay.symm.trans hax₁)
                      · exact hzc (hac.symm.trans hax₁).symm
                      · exact hwI.1 (by rw [← haw, hax₁]; exact Set.mem_insert_of_mem c hzL)
                have hcomp₀ := disjointUnionGraph_isAlmostStarComponents hdisj
                  (starGraphOn_isAlmostStarComponents u L₁ hu_not_L₁
                    (by rw [Finset.card_pair hvx₁])).1
                  (starGraphOn_isAlmostStarComponents y L₂ hy_not_L₂
                    (by rw [Finset.card_pair hcw])).2
                have hind₀ : H.IsIndepSet (S₁ ∪ S₂)ᶜ := hI_indep.mono fun a ha ↦ by
                  have haR : a ∈ R := fun hm ↦ (Set.mem_insert_iff.mp hm).elim
                    (fun h ↦ ha (Set.mem_union_right S₁ (by simp [S₂, L₂, h])))
                    (fun haL ↦ (hL_pair a haL).elim
                      (fun h ↦ ha (Set.mem_union_left S₂ (by simp [S₁, L₁, h])))
                      (fun h ↦ ha (Set.mem_union_right S₁ (by rw [h]; exact Set.mem_insert y _))))
                  exact hI_mem a haR
                    (fun h ↦ ha (Set.mem_union_left S₂ (by rw [h]; exact Set.mem_insert u _)))
                    (fun h ↦ ha (Set.mem_union_left S₂ (by simp [S₁, L₁, h])))
                exact ⟨S₁ ∪ S₂, disjointUnionGraph hdisj (starGraphOn u L₁ hu_not_L₁)
                  (starGraphOn y L₂ hy_not_L₂),
                  disjointUnionGraph_le hdisj (starGraphOn_le huL₁ hu_not_L₁)
                    (starGraphOn_le hyL₂ hy_not_L₂),
                  isAcyclic_of_isAlmostStarComponents hcomp₀.1, hcomp₀, hind₀⟩
              · push Not at hw_ex
                have hvx₁ : v ≠ x₁ := fun h ↦ hvR (by rw [h]; exact Set.mem_insert_of_mem c hzL)
                have hvc : v ≠ c := fun h ↦ hvR (by rw [h]; exact Set.mem_insert c _)
                have hux₁ : u ≠ x₁ := fun h ↦ huR (by rw [h]; exact Set.mem_insert_of_mem c hzL)
                have huc' : u ≠ c := fun h ↦ huR (by rw [h]; exact Set.mem_insert c _)
                let S : Set V := {v, u, x₁, c}
                have hcomp₀ := pathFourGraphOn_isAlmostStarComponents
                  v u x₁ c huv_ne.symm hvx₁ hvc hux₁ huc' hzc
                have hind₀ : H.IsIndepSet Sᶜ := by
                  have hsub : Sᶜ ⊆ insert y I := fun a ha ↦ by
                    by_cases hay : a = y
                    · exact Or.inl hay
                    · right
                      have haR : a ∈ R := fun hm ↦ (Set.mem_insert_iff.mp hm).elim
                        (fun h ↦ ha (by simp [S, h]))
                        (fun haL ↦ (hL_pair a haL).elim (fun h ↦ ha (by simp [S, h])) hay)
                      exact hI_mem a haR (fun h ↦ ha (by simp [S, h])) (fun h ↦ ha (by simp [S, h]))
                  intro a ha b hb hab_ne hab
                  rcases hsub ha with rfl | haI <;> rcases hsub hb with rfl | hbI
                  · exact hab_ne rfl
                  · exact hw_ex b hbI hab
                  · exact hw_ex a haI hab.symm
                  · exact hI_no_adj a haI b hbI.1 hab
                exact ⟨S, pathFourGraphOn v u x₁ c huv_ne.symm hvx₁ hvc hux₁ huc' hzc,
                  pathFourGraphOn_le huv_ne.symm hvx₁ hvc hux₁ huc' hzc
                    huv_adj.symm huz_adj (hcL x₁ hzL).symm,
                  isAcyclic_of_isAlmostStarComponents hcomp₀.1, hcomp₀, hind₀⟩
      · push Not at hexK
        let S : Set V := insert c (L : Set V)
        have hcomp₀ := (starGraphOn_isAlmostStarComponents c L hc_not_L hL).2
        have hind₀ : H.IsIndepSet Sᶜ := fun x hx y hy _ hxy ↦ by
          refine hexK ((H.induce R).connectedComponentMk ⟨x, hx⟩) ?_
          rw [SimpleGraph.ConnectedComponent.isNontrivial_iff_exists_adj]
          exact ⟨⟨x, hx⟩, ⟨y, hy⟩, rfl, SimpleGraph.ConnectedComponent.eq.mpr
            (SimpleGraph.Adj.reachable (show (H.induce R).Adj ⟨y, hy⟩ ⟨x, hx⟩ from hxy.symm)), hxy⟩
        exact ⟨S, starGraphOn c L hc_not_L, starGraphOn_le hcL hc_not_L,
          isAcyclic_of_isAlmostStarComponents hcomp₀.1, hcomp₀, hind₀⟩

/-- Every connected finite simple graph on at least `3` vertices admits an acyclic subgraph on
some vertex subset `S` whose connected components are large stars (`≥ 2` leaves) or at most
one copy of `P_4`, and whose uncovered vertex set `Sᶜ` is independent. -/
theorem exists_almostStarForest_simple {V : Type*} [Finite V] {H : SimpleGraph V}
    (hH : H.Connected) (hcard : 3 ≤ Nat.card V) :
    ∃ (S : Set V) (F₀ : SimpleGraph S),
      (∀ ⦃u v : S⦄, F₀.Adj u v → H.Adj u.1 v.1) ∧
      F₀.IsAcyclic ∧
      (∀ C : F₀.ConnectedComponent,
        (∃ c ∈ C.supp, 2 ≤ {x ∈ C.supp | F₀.Adj c x}.ncard ∧
          ∀ x ∈ C.supp, ∀ y ∈ C.supp, F₀.Adj x y → x = c ∨ y = c) ∨
        Nonempty ((F₀.induce C.supp) ≃g SimpleGraph.pathGraph 4)) ∧
      (∀ C₁ C₂ : F₀.ConnectedComponent,
        Nonempty ((F₀.induce C₁.supp) ≃g SimpleGraph.pathGraph 4) →
        Nonempty ((F₀.induce C₂.supp) ≃g SimpleGraph.pathGraph 4) → C₁ = C₂) ∧
      H.IsIndepSet Sᶜ := by
  obtain ⟨S, F₀, hle, hacyc, hcomp, hind⟩ :=
    exists_almostStarForest_simple_aux (Nat.card V) H rfl hH hcard
  exact ⟨S, F₀, hle, hacyc, hcomp.1, hcomp.2, hind⟩

end SimpleAlmostStar

/-! ### 4. Multigraph Almost-Star Forest Theorem (`\label{a-thm-almost-star}`) -/

section AlmostStarMultigraph

private noncomputable def compToSimpleIso {α β : Type*} {G : Graph α β} [G.Loopless]
    {S : Set V(G)} {F₀ : SimpleGraph S}
    (hle : ∀ ⦃u v : S⦄, F₀.Adj u v → G.toSimpleGraph.Adj u.1 v.1)
    (C : (liftSimpleSubgraph hle).ConnectedComponent) :
    C.1.toSimpleGraph ≃g
      F₀.induce ((liftSimpleSubgraphToSimpleIso hle).connectedComponentEquiv C.toSimple).supp := by
  let F := liftSimpleSubgraph hle
  let ψ := liftSimpleSubgraphToSimpleIso hle
  let eqSupp := SimpleGraph.ConnectedComponent.isoEquivSupp ψ C.toSimple
  have hFsim : F.Simple := liftSimpleSubgraph_simple hle
  have hCsim : C.1.Simple := hFsim.anti C.property.le
  refine
    { toFun := fun u ↦
        eqSupp ⟨⟨u.1, C.property.le.vertexSet_mono u.2⟩, (C.mem_supp_toSimple_iff _).mpr u.2⟩
      invFun := fun w ↦ ⟨(eqSupp.symm w).1.1, (C.mem_supp_toSimple_iff _).mp (eqSupp.symm w).2⟩
      left_inv := fun u ↦ Subtype.ext (congrArg (fun z : V(F) ↦ z.1)
        (congrArg Subtype.val (eqSupp.symm_apply_apply
          ⟨⟨u.1, C.property.le.vertexSet_mono u.2⟩, (C.mem_supp_toSimple_iff _).mpr u.2⟩) :
            (eqSupp.symm (eqSupp ⟨⟨u.1, C.property.le.vertexSet_mono u.2⟩,
              (C.mem_supp_toSimple_iff _).mpr u.2⟩)).1 =
            ⟨u.1, C.property.le.vertexSet_mono u.2⟩))
      right_inv := fun w ↦ eqSupp.apply_symm_apply w
      map_rel_iff' := fun {u v} ↦ ?_ }
  change F₀.Adj (ψ ⟨u.1, C.property.le.vertexSet_mono u.2⟩)
    (ψ ⟨v.1, C.property.le.vertexSet_mono v.2⟩) ↔ C.1.toSimpleGraph.Adj u v
  rw [ψ.map_rel_iff, Graph.toSimpleGraph_adj_iff (G := F), Graph.toSimpleGraph_adj_iff (G := C.1),
    C.property.isInducedSubgraph.adj_congr u.2 v.2]

private noncomputable def compGraphIso {α β : Type*} {G : Graph α β} [G.Loopless]
    {S : Set V(G)} {F₀ : SimpleGraph S}
    (hle : ∀ ⦃u v : S⦄, F₀.Adj u v → G.toSimpleGraph.Adj u.1 v.1)
    (C : (liftSimpleSubgraph hle).ConnectedComponent) :
    C.1.Iso (Graph.ofSimpleGraph (F₀.induce
      ((liftSimpleSubgraphToSimpleIso hle).connectedComponentEquiv C.toSimple).supp)) :=
  let _ : (liftSimpleSubgraph hle).Simple := liftSimpleSubgraph_simple hle
  let _ : C.1.Simple := ‹(liftSimpleSubgraph hle).Simple›.anti C.property.le
  C.1.ofSimpleGraphToSimpleGraphIso.symm.trans (ofSimpleGraphIsoOfIso (compToSimpleIso hle C))

private lemma isLargeStarGraph_of_starComp {α β : Type*} {G : Graph α β} [G.Loopless]
    {S : Set V(G)} [Finite S] {F₀ : SimpleGraph S}
    (hle : ∀ ⦃u v : S⦄, F₀.Adj u v → G.toSimpleGraph.Adj u.1 v.1)
    (C : (liftSimpleSubgraph hle).ConnectedComponent) {c : S}
    (hcK : c ∈ ((liftSimpleSubgraphToSimpleIso hle).connectedComponentEquiv C.toSimple).supp)
    (hdeg : 2 ≤ {x ∈ ((liftSimpleSubgraphToSimpleIso hle).connectedComponentEquiv C.toSimple).supp |
      F₀.Adj c x}.ncard)
    (hstar : ∀ x ∈ ((liftSimpleSubgraphToSimpleIso hle).connectedComponentEquiv C.toSimple).supp,
      ∀ y ∈ ((liftSimpleSubgraphToSimpleIso hle).connectedComponentEquiv C.toSimple).supp,
      F₀.Adj x y → x = c ∨ y = c) :
    IsLargeStarGraph C.1 := by
  let F := liftSimpleSubgraph hle
  let ψ := liftSimpleSubgraphToSimpleIso hle
  let eqSupp := SimpleGraph.ConnectedComponent.isoEquivSupp ψ C.toSimple
  let K := ψ.connectedComponentEquiv C.toSimple
  let isoC := compGraphIso hle C
  have hFsim : F.Simple := liftSimpleSubgraph_simple hle
  rw [isLargeStarGraph_iff]
  refine ⟨hFsim.anti C.property.le, C.property.connected, ?_, ?_⟩
  · let c' : K.supp := ⟨c, hcK⟩
    let f : K.supp → Sym2 K.supp := fun x ↦ s(c', x)
    have hinj : Set.InjOn f {x : K.supp | (F₀.induce K.supp).Adj c' x} := by
      intro x₁ hx₁ x₂ _ heq
      rcases Sym2.eq_iff.mp heq with ⟨_, h⟩ | ⟨_, h2⟩
      · exact h
      · exact ((F₀.induce K.supp).ne_of_adj hx₁ h2.symm).elim
    have hsub : f '' {x : K.supp | (F₀.induce K.supp).Adj c' x} ⊆
        (F₀.induce K.supp).edgeSet := by rintro _ ⟨x, hx, rfl⟩; exact hx
    have hcard_le : {x : K.supp | (F₀.induce K.supp).Adj c' x}.ncard ≤
        (F₀.induce K.supp).edgeSet.ncard := by
      rw [← hinj.ncard_image]
      exact Set.ncard_le_ncard hsub (Set.toFinite _)
    have hdeg' : {x ∈ K.supp | F₀.Adj c x}.ncard =
        {x : K.supp | (F₀.induce K.supp).Adj c' x}.ncard := by
      refine Set.ncard_congr (fun x hx ↦ ⟨x, hx.1⟩) (fun _ hx ↦ hx.2)
        (fun _ _ _ _ h ↦ congrArg Subtype.val h) ?_
      intro x hx; exact ⟨x.1, ⟨x.2, hx⟩, rfl⟩
    have hEeq : E(C.1).ncard = (F₀.induce K.supp).edgeSet.ncard := by
      rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
      exact Nat.card_congr (isoC.edgeEquiv.trans (Graph.ofSimpleGraphEdgeSetEquiv _))
    change 2 ≤ {x ∈ K.supp | F₀.Adj c x}.ncard at hdeg
    omega
  · have hcV : c.1.1 ∈ V(C.1) := by
      have hc' : (eqSupp.symm ⟨c, hcK⟩).1.1 = c.1.1 :=
        congrArg (fun z : S ↦ z.1.1) (congrArg Subtype.val (eqSupp.apply_symm_apply ⟨c, hcK⟩))
      rw [← hc']
      exact (C.mem_supp_toSimple_iff _).mp (eqSupp.symm ⟨c, hcK⟩).2
    refine ⟨c.1.1, hcV, fun e he ↦ ?_⟩
    obtain ⟨x, y, hxy⟩ := C.1.exists_isLink_of_mem_edgeSet he
    obtain ⟨hxG, hxS, hyG, hyS, hadj₀⟩ :=
      (liftSimpleSubgraph_adj_iff hle).mp (hxy.adj.mono C.property.le)
    let x' : S := ⟨⟨x, hxG⟩, hxS⟩
    let y' : S := ⟨⟨y, hyG⟩, hyS⟩
    have hx'K : x' ∈ K.supp :=
      (eqSupp ⟨⟨x, C.property.le.vertexSet_mono hxy.left_mem⟩,
        (C.mem_supp_toSimple_iff _).mpr hxy.left_mem⟩).2
    have hy'K : y' ∈ K.supp :=
      (eqSupp ⟨⟨y, C.property.le.vertexSet_mono hxy.right_mem⟩,
        (C.mem_supp_toSimple_iff _).mpr hxy.right_mem⟩).2
    rcases hstar x' hx'K y' hy'K hadj₀ with hxc | hyc
    · exact (congrArg (fun z : S ↦ z.1.1) hxc) ▸ hxy.inc_left
    · exact (congrArg (fun z : S ↦ z.1.1) hyc) ▸ hxy.inc_right

/-- **Theorem `a-thm-almost-star`** (`\label{a-thm-almost-star}`): every connected finite
loopless multigraph `G` on at least `3` vertices contains a simple almost-star forest `F ≤ G`
whose uncovered vertex set `V(G) \ V(F)` is independent in `G`; consequently `F` is total
edge-dominating in `G`. -/
theorem exists_almostStarForest_totalEdgeDominating {α β : Type*} {G : Graph α β}
    [G.Loopless] [Finite V(G)] (hconn : G.Connected) (hcard : 3 ≤ V(G).ncard) :
    ∃ F : Graph α β, IsAlmostStarForest G F ∧ G.IsIndepSet (V(G) \ V(F)) ∧
      IsTotalEdgeDominating G F := by
  have hHconn : G.toSimpleGraph.Connected :=
    Graph.connected_iff_toSimpleGraph_connected.mp hconn
  have hHcard : 3 ≤ Nat.card V(G) := by rwa [Nat.card_coe_set_eq]
  obtain ⟨S, F₀, hle0, hacyc, hcomp, huniq, hind⟩ :=
    exists_almostStarForest_simple hHconn hHcard
  have hle : ∀ ⦃u v : S⦄, F₀.Adj u v → G.toSimpleGraph.Adj u.1 v.1 := hle0
  let F := liftSimpleSubgraph hle
  let ψ := liftSimpleSubgraphToSimpleIso hle
  let eComp : F.ConnectedComponent ≃ F₀.ConnectedComponent :=
    F.connectedComponentEquiv.trans ψ.connectedComponentEquiv
  have heComp : ∀ C : F.ConnectedComponent, eComp C = ψ.connectedComponentEquiv C.toSimple :=
    fun C ↦ by simp [eComp]
  have hcompF : ∀ C : F.ConnectedComponent, IsLargeStarGraph C.1 ∨ IsPathFourGraph C.1 := by
    intro C
    have hK := hcomp (ψ.connectedComponentEquiv C.toSimple)
    rcases hK with ⟨_, hcK, hdeg, hstar⟩ | hP4
    · exact Or.inl (isLargeStarGraph_of_starComp hle C hcK hdeg hstar)
    · obtain ⟨eP4⟩ := hP4
      rw [isPathFourGraph_iff]
      exact Or.inr ⟨(compGraphIso hle C).trans (ofSimpleGraphIsoOfIso eP4)⟩
  have huniqF : ∀ C₁ C₂ : F.ConnectedComponent,
      IsPathFourGraph C₁.1 → IsPathFourGraph C₂.1 → C₁ = C₂ := by
    intro C₁ C₂ hP₁ hP₂
    have hP₀ : ∀ C : F.ConnectedComponent, IsPathFourGraph C.1 →
        Nonempty ((F₀.induce (eComp C).supp) ≃g SimpleGraph.pathGraph 4) := fun C hP ↦ by
      rw [heComp C]
      rcases hcomp (ψ.connectedComponentEquiv C.toSimple) with ⟨_, hcK, hdeg, hstar⟩ | hP4
      · exact ((isLargeStarGraph_of_starComp hle C hcK hdeg hstar).not_isPathFourGraph hP).elim
      · exact hP4
    exact eComp.injective (huniq _ _ (hP₀ C₁ hP₁) (hP₀ C₂ hP₂))
  have hASF : IsAlmostStarForest G F :=
    isAlmostStarForest_iff.mpr ⟨liftSimpleSubgraph_le hle, liftSimpleSubgraph_simple hle,
      (liftSimpleSubgraph_isForest hle).mpr hacyc, hcompF, huniqF⟩
  have hIndep : G.IsIndepSet (V(G) \ V(F)) := by
    refine Graph.isIndepSet_iff.mpr ⟨Set.sdiff_subset, fun x hx y hy hadj ↦ ?_⟩
    have hne : x ≠ y := hadj.ne
    have hadj' : G.toSimpleGraph.Adj ⟨x, hx.1⟩ ⟨y, hy.1⟩ :=
      (G.toSimpleGraph_adj_iff _ _).mpr hadj
    exact hind (fun h ↦ hx.2 ⟨hx.1, h⟩) (fun h ↦ hy.2 ⟨hy.1, h⟩)
      (fun h ↦ hne (congrArg Subtype.val h)) hadj'
  exact ⟨F, hASF, hIndep, hASF.isTotalEdgeDominating_iff.mpr hIndep⟩

end AlmostStarMultigraph

end Papers.arxiv_2610_21036
