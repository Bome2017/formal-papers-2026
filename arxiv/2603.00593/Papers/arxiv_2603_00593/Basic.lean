module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: András London, "Edge partitions into
   induced-$2K_2$-free bipartite graphs", arXiv:2603.00593 (v1),
   https://arxiv.org/abs/2603.00593v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.ChainGraph
public import PaperLib.Combinatorics.SimpleGraph.InducedMatching
public import PaperLib.Combinatorics.SimpleGraph.InducedMatchingNumber
public import Mathlib.Combinatorics.SimpleGraph.Bipartite

import Mathlib.Combinatorics.SimpleGraph.Subgraph

/-!
# Core Definitions for Ferrers Partitions and Induced Matchings

Formalizes Section 3 and Section 9.2 of András London,
*Edge partitions into induced-$2K_2$-free bipartite graphs* (`arXiv:2603.00593v1`), strictly inside
`namespace Papers.arxiv_2603_00593` and strictly under standard Lean axioms.

## Main declarations

- **Chain/Ferrers graphs & component structure**:
  `isChainGraph_iff_isNestedBipartition_of_isBipartiteWith`,
  `isChainGraph_edge_components_subsingleton`,
  `exists_twoK2Graph_of_edges_distinct_components`.
- **Ferrers partitions and $\mathrm{fp}(G)$**: `subgraphOfEdges`, `HasFerrersPartition`,
  `HasFerrersBipartitionPartition`, `ferrersPartitionNum`, `hasFerrersPartition_iff_bipartition`,
  `hasFerrersPartition_ferrersPartitionNum`, `ferrersPartitionNum_pos`,
  `ferrersPartitionNum_le_iff`, `ferrersPartitionNum_eq_one_iff`,
  `ferrersPartitionNum_congr`.
- **Induced matching number $\nu_{\mathrm{ind}}(G)$**: `SimpleGraph.inducedMatchingNumber`,
  `exists_finset_isInducedMatching_card_eq_inducedMatchingNumber`,
  `inducedMatchingNumber_le_iff_finset`, `isInducedMatching_iff_of_isBipartiteWith`.
- **Template-partition equivalence ($\chi'_{2K_2}(G) = \mathrm{fp}(G)$)**:
  `HasTemplatePartition`, `templateChromaticIndex`, `HasNonemptyTemplatePartition`,
  `nonemptyTemplateChromaticIndex`, `ferrersPartitionNum_eq_templateChromaticIndex`,
  `ferrersPartitionNum_eq_nonemptyTemplateChromaticIndex`.

## Source correspondence

- `2K2free_LA_ars_revised_v2__1_.tex`:
  Section 3 (Definition 1, Proposition 1 `prop:one-component`, Definition 2, Remark 3 on
  $\chi'_{2K_2}$, Definitions 4--5) and Section 9.2 (`fp(G) = \chi'_{2K_2}(G)`).

## Formalization notes

None for the declarations in this module.
-/

@[expose] public section

namespace Papers.arxiv_2603_00593

open SimpleGraph

/-! ### 1. Chain Graphs on a Fixed Bipartition and Single-Component Property -/

section ChainGraphAPI

variable {V : Type*} {G : SimpleGraph V}

/-- On a graph `G` with a fixed bipartition `(U, W)` covering `Set.univ`, `G.IsChainGraph` holds
if and only if `(U, W)` is a nested bipartition of `G`. -/
theorem isChainGraph_iff_isNestedBipartition_of_isBipartiteWith {U W : Set V}
    (hbip : G.IsBipartiteWith U W) (huniv : U ∪ W = Set.univ) :
    G.IsChainGraph ↔ G.IsNestedBipartition U W := by
  refine ⟨fun hG ↦ ?_, fun hnb ↦ isChainGraph_iff_exists_isNestedBipartition.mpr ⟨U, W, hnb⟩⟩
  refine isNestedBipartition_of_left hbip huniv fun u₁ hu₁ u₂ hu₂ ↦ ?_
  by_contra hncmp
  push Not at hncmp
  obtain ⟨w₁, hw₁₁, hw₁₂⟩ := Set.not_subset.mp hncmp.1
  obtain ⟨w₂, hw₂₂, hw₂₁⟩ := Set.not_subset.mp hncmp.2
  have hw₁W : w₁ ∈ W := hbip.mem_of_mem_adj hu₁ hw₁₁
  have hw₂W : w₂ ∈ W := hbip.mem_of_mem_adj hu₂ hw₂₂
  have hdisj := hbip.disjoint
  have hu₁₂ : ¬ G.Adj u₁ u₂ := fun h ↦
    Set.disjoint_left.mp hdisj hu₂ (hbip.mem_of_mem_adj hu₁ h)
  have hw₁₂' : ¬ G.Adj w₁ w₂ := fun h ↦
    Set.disjoint_right.mp hdisj hw₂W (hbip.mem_of_mem_adj' hw₁W h.symm)
  exact hG.isEmpty_twoK2Graph_embedding.false
    (twoK2GraphEmbedding hw₁₁ hw₂₂ hu₁₂ hw₂₁ (fun h ↦ hw₁₂ h.symm) hw₁₂')

/-- On a spanning bipartite graph `(U, W)`, `G.IsChainGraph` is equivalent to one-sided
neighborhood comparability on `U`. -/
theorem isChainGraph_iff_nested_left_of_isBipartiteWith {U W : Set V}
    (hbip : G.IsBipartiteWith U W) (huniv : U ∪ W = Set.univ) :
    G.IsChainGraph ↔
      ∀ ⦃u₁⦄, u₁ ∈ U → ∀ ⦃u₂⦄, u₂ ∈ U →
        G.neighborSet u₁ ⊆ G.neighborSet u₂ ∨ G.neighborSet u₂ ⊆ G.neighborSet u₁ := by
  rw [isChainGraph_iff_isNestedBipartition_of_isBipartiteWith hbip huniv]
  exact ⟨fun h ↦ h.2.2.1, fun hU ↦ isNestedBipartition_of_left hbip huniv hU⟩

/-- On a spanning bipartite graph `(U, W)`, `G.IsChainGraph` is equivalent to one-sided
neighborhood comparability on `W`. -/
theorem isChainGraph_iff_nested_right_of_isBipartiteWith {U W : Set V}
    (hbip : G.IsBipartiteWith U W) (huniv : U ∪ W = Set.univ) :
    G.IsChainGraph ↔
      ∀ ⦃w₁⦄, w₁ ∈ W → ∀ ⦃w₂⦄, w₂ ∈ W →
        G.neighborSet w₁ ⊆ G.neighborSet w₂ ∨ G.neighborSet w₂ ⊆ G.neighborSet w₁ := by
  rw [isChainGraph_iff_nested_left_of_isBipartiteWith hbip.symm (Set.union_comm U W ▸ huniv)]

/-- Any two edges of a chain (Ferrers) graph `G` lie in the same connected component of `G`. -/
theorem isChainGraph_edge_components_subsingleton (hG : G.IsChainGraph)
    {e₁ e₂ : Sym2 V} (he₁ : e₁ ∈ G.edgeSet) (he₂ : e₂ ∈ G.edgeSet) :
    ∀ ⦃u₁⦄, u₁ ∈ e₁ → ∀ ⦃u₂⦄, u₂ ∈ e₂ → G.connectedComponentMk u₁ = G.connectedComponentMk u₂ := by
  induction e₁ using Sym2.ind with
  | _ a₁ b₁ =>
    induction e₂ using Sym2.ind with
    | _ a₂ b₂ =>
      intro u₁ hu₁ u₂ hu₂
      have hab₁ : G.Adj a₁ b₁ := he₁
      have hab₂ : G.Adj a₂ b₂ := he₂
      have hreach : G.Reachable a₁ a₂ := hG.reachable_of_adj_of_adj hab₁ hab₂
      have hcomp₁ : G.connectedComponentMk u₁ = G.connectedComponentMk a₁ := by
        rcases Sym2.mem_iff.mp hu₁ with rfl | rfl
        · rfl
        · exact ConnectedComponent.eq.mpr hab₁.symm.reachable
      have hcomp₂ : G.connectedComponentMk u₂ = G.connectedComponentMk a₂ := by
        rcases Sym2.mem_iff.mp hu₂ with rfl | rfl
        · rfl
        · exact ConnectedComponent.eq.mpr hab₂.symm.reachable
      exact hcomp₁.trans ((ConnectedComponent.eq.mpr hreach).trans hcomp₂.symm)

/-- If a graph `G` contains two edges in distinct connected components, then `G` contains an
induced copy of `2K₂` (and hence is not a Ferrers/chain graph). -/
theorem exists_twoK2Graph_of_edges_distinct_components {u₁ v₁ u₂ v₂ : V}
    (h₁ : G.Adj u₁ v₁) (h₂ : G.Adj u₂ v₂)
    (hdiff : G.connectedComponentMk u₁ ≠ G.connectedComponentMk u₂) :
    Nonempty (twoK2Graph ↪g G) := by
  have hnr : ¬ G.Reachable u₁ u₂ := fun hr ↦ hdiff (ConnectedComponent.eq.mpr hr)
  refine ⟨twoK2GraphEmbedding h₁ h₂
    (fun h ↦ hnr h.reachable)
    (fun h ↦ hnr (h.reachable.trans h₂.symm.reachable))
    (fun h ↦ hnr (h₁.reachable.trans h.reachable))
    (fun h ↦ hnr (h₁.reachable.trans (h.reachable.trans h₂.symm.reachable)))⟩

/-- An edge-induced spanning subgraph of `G` keeping only edges in `E`. -/
def subgraphOfEdges (G : SimpleGraph V) (E : Set (Sym2 V)) : SimpleGraph V where
  Adj u v := G.Adj u v ∧ s(u, v) ∈ E
  symm := ⟨fun _ _ ⟨hadj, he⟩ ↦ ⟨hadj.symm, by simpa [Sym2.eq_swap] using he⟩⟩
  loopless := ⟨fun _ ⟨hadj, _⟩ ↦ G.loopless.irrefl _ hadj⟩

@[simp, grind =]
lemma subgraphOfEdges_adj {E : Set (Sym2 V)} {u v : V} :
    (subgraphOfEdges G E).Adj u v ↔ G.Adj u v ∧ s(u, v) ∈ E := Iff.rfl

lemma subgraphOfEdges_le (G : SimpleGraph V) (E : Set (Sym2 V)) :
    subgraphOfEdges G E ≤ G := fun _ _ h ↦ h.1

end ChainGraphAPI

/-! ### 2. Ferrers Partitions and Ferrers Partition Number `fp(G)` -/

section FerrersPartition

variable {V W : Type*}

/-- A graph `G` admits a **Ferrers `k`-partition** (`1 ≤ k`) if `G` is the edge-disjoint supremum
of `k` spanning subgraphs `H : Fin k → SimpleGraph V`, each of which is a chain (Ferrers)
graph. -/
def HasFerrersPartition (G : SimpleGraph V) (k : ℕ) : Prop :=
  1 ≤ k ∧ ∃ H : Fin k → SimpleGraph V,
    (∀ i, H i ≤ G) ∧ (∀ i, (H i).IsChainGraph) ∧
      Pairwise (fun i j ↦ Disjoint (H i).edgeSet (H j).edgeSet) ∧ (⨆ i, H i) = G

lemma hasFerrersPartition_def (G : SimpleGraph V) (k : ℕ) :
    HasFerrersPartition G k =
      (1 ≤ k ∧ ∃ H : Fin k → SimpleGraph V,
        (∀ i, H i ≤ G) ∧ (∀ i, (H i).IsChainGraph) ∧
          Pairwise (fun i j ↦ Disjoint (H i).edgeSet (H j).edgeSet) ∧ (⨆ i, H i) = G) :=
  rfl

/-- Equivalent bipartition-explicit formulation: on a graph `G` with fixed bipartition `(U, W)`
covering `Set.univ`, `HasFerrersBipartitionPartition G U W k` requires `1 ≤ k` and `k` edge-disjoint
spanning subgraphs `H i ≤ G` satisfying `IsNestedBipartition U W` whose union is `G`. -/
def HasFerrersBipartitionPartition (G : SimpleGraph V) (U W : Set V) (k : ℕ) : Prop :=
  1 ≤ k ∧ ∃ H : Fin k → SimpleGraph V,
    (∀ i, H i ≤ G) ∧ (∀ i, (H i).IsNestedBipartition U W) ∧
      Pairwise (fun i j ↦ Disjoint (H i).edgeSet (H j).edgeSet) ∧ (⨆ i, H i) = G

/-- On a bipartite graph `(U, W)` with `U ∪ W = Set.univ`, `HasFerrersPartition G k` is
equivalent to `HasFerrersBipartitionPartition G U W k`. -/
theorem hasFerrersPartition_iff_bipartition {G : SimpleGraph V} {U W : Set V}
    (hbip : G.IsBipartiteWith U W) (huniv : U ∪ W = Set.univ) (k : ℕ) :
    HasFerrersPartition G k ↔ HasFerrersBipartitionPartition G U W k := by
  refine and_congr_right fun _ ↦ exists_congr fun H ↦ ?_
  refine and_congr_right fun hle ↦ and_congr_left fun _ ↦ ?_
  refine forall_congr' fun i ↦ ?_
  have hbip_i : (H i).IsBipartiteWith U W :=
    ⟨hbip.disjoint, fun _ _ hxy ↦ hbip.mem_of_adj (hle i hxy)⟩
  exact isChainGraph_iff_isNestedBipartition_of_isBipartiteWith hbip_i huniv

/-- Constructing `HasFerrersPartition G k` from a family of `k ≥ 1` chain subgraphs `H i ≤ G`
whose edge sets partition `G.edgeSet`. -/
theorem hasFerrersPartition_of_edgePartition {G : SimpleGraph V} {k : ℕ} (hk : 1 ≤ k)
    (H : Fin k → SimpleGraph V) (hle : ∀ i, H i ≤ G) (hchain : ∀ i, (H i).IsChainGraph)
    (hdisj : Pairwise fun i j ↦ ∀ u v, ¬ ((H i).Adj u v ∧ (H j).Adj u v))
    (hcov : ∀ u v, G.Adj u v → ∃ i, (H i).Adj u v) :
    HasFerrersPartition G k := by
  refine ⟨hk, H, hle, hchain, fun i j hij ↦ Set.disjoint_left.mpr fun e hei hej ↦ ?_, ?_⟩
  · induction e using Sym2.ind with
    | _ u v => exact hdisj hij u v ⟨hei, hej⟩
  · ext u v
    simp only [iSup_adj]
    exact ⟨fun ⟨i, hi⟩ ↦ hle i hi, fun huv ↦ hcov u v huv⟩

/-- Dropping empty parts from a Ferrers partition of a nonempty-edge graph `G ≠ ⊥` yields a
Ferrers partition of size at most `k` with no edgeless parts. -/
theorem exists_nonempty_parts_of_hasFerrersPartition {G : SimpleGraph V} (hne : G ≠ ⊥) {k : ℕ}
    (hpart : HasFerrersPartition G k) :
    ∃ (k' : ℕ) (_ : k' ≤ k), 1 ≤ k' ∧ ∃ H' : Fin k' → SimpleGraph V,
      (∀ i, H' i ≤ G) ∧ (∀ i, (H' i).IsChainGraph) ∧ (∀ i, H' i ≠ ⊥) ∧
        Pairwise (fun i j ↦ Disjoint (H' i).edgeSet (H' j).edgeSet) ∧ (⨆ i, H' i) = G := by
  classical
  obtain ⟨_, H, hle, hchain, hdisj, hsup⟩ := hpart
  let act : Finset (Fin k) := Finset.univ.filter fun i ↦ H i ≠ ⊥
  have hact_ne : act.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    apply hne
    rw [← hsup]
    ext u v
    simp only [iSup_adj, bot_adj, iff_false, not_exists]
    intro i hi
    have hi_bot : H i = ⊥ := by
      by_contra hnb
      have : i ∈ act := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hnb⟩
      simp [hemp] at this
    simp [hi_bot] at hi
  let k' := act.card
  have hk'_pos : 1 ≤ k' := Finset.card_pos.mpr hact_ne
  have hk'_le : k' ≤ k := (Finset.card_le_univ act).trans_eq (Fintype.card_fin k)
  let e : Fin k' ≃ act := (Fintype.equivFinOfCardEq (Fintype.card_coe act)).symm
  let H' : Fin k' → SimpleGraph V := fun j ↦ H (e j).1
  refine ⟨k', hk'_le, hk'_pos, H', fun j ↦ hle (e j).1, fun j ↦ hchain (e j).1,
    fun j ↦ (Finset.mem_filter.mp (e j).2).2, ?_, ?_⟩
  · intro j₁ j₂ hne'
    exact hdisj fun heq ↦ hne' (e.injective (Subtype.ext heq))
  · ext u v
    simp only [iSup_adj]
    constructor
    · rintro ⟨j, hj⟩
      exact hle (e j).1 hj
    · intro huv
      rw [← hsup, iSup_adj] at huv
      obtain ⟨i, hi⟩ := huv
      have hi_act : i ∈ act := Finset.mem_filter.mpr ⟨Finset.mem_univ i, fun hbot ↦ by
        simp [hbot] at hi⟩
      refine ⟨e.symm ⟨i, hi_act⟩, ?_⟩
      simpa [H'] using hi

/-- Monotonicity: adding empty parts preserves `HasFerrersPartition`. -/
theorem HasFerrersPartition.mono {G : SimpleGraph V} {k m : ℕ}
    (hk : HasFerrersPartition G k) (hkm : k ≤ m) :
    HasFerrersPartition G m := by
  obtain ⟨hk_pos, H, hle, hchain, hdisj, hsup⟩ := hk
  refine ⟨hk_pos.trans hkm, fun i ↦ if hi : i.1 < k then H ⟨i.1, hi⟩ else ⊥, ?_, ?_, ?_, ?_⟩
  · intro i
    dsimp only
    split_ifs with hi
    · exact hle ⟨i.1, hi⟩
    · exact bot_le
  · intro i
    dsimp only
    split_ifs with hi
    · exact hchain ⟨i.1, hi⟩
    · exact isChainGraph_bot
  · intro i j hij
    dsimp only
    split_ifs with hi hj hj
    · exact hdisj fun heq ↦ hij (Fin.ext (Fin.mk.inj heq))
    · simp [edgeSet_bot]
    · simp [edgeSet_bot]
    · simp [edgeSet_bot]
  · ext u v
    simp only [iSup_adj]
    constructor
    · rintro ⟨i, hi⟩
      split_ifs at hi with hik
      · exact hle ⟨i.1, hik⟩ hi
      · simp at hi
    · intro huv
      rw [← hsup, iSup_adj] at huv
      obtain ⟨i, hi⟩ := huv
      refine ⟨⟨i.1, i.2.trans_le hkm⟩, ?_⟩
      simp [i.2, hi]

private lemma hasFerrersPartition_of_iso {A B : Type*} {GA : SimpleGraph A} {GB : SimpleGraph B}
    {k : ℕ} (iso : GA ≃g GB) (hpart : HasFerrersPartition GA k) :
    HasFerrersPartition GB k := by
  obtain ⟨hk, H, hle, hchain, hdisj, hsup⟩ := hpart
  refine ⟨hk, fun i ↦ (H i).comap iso.symm, ?_, ?_, ?_, ?_⟩
  · intro i x y hxy
    exact iso.symm.map_rel_iff.mp (hle i hxy)
  · intro i
    have hcomap : H i ≃g (H i).comap iso.symm :=
      { toEquiv := iso.toEquiv
        map_rel_iff' := fun {a b} ↦ by simp [comap_adj] }
    exact hcomap.isChainGraph_iff.mp (hchain i)
  · intro i j hij
    refine Set.disjoint_left.mpr fun e he₁ he₂ ↦ ?_
    induction e using Sym2.ind with
    | _ x y =>
      rw [mem_edgeSet, comap_adj] at he₁ he₂
      have hd := Set.disjoint_left.mp (hdisj hij)
      exact hd (a := s(iso.symm x, iso.symm y)) he₁ he₂
  · ext x y
    simp only [iSup_adj, comap_adj]
    constructor
    · rintro ⟨i, hi⟩
      exact iso.symm.map_rel_iff.mp (hle i hi)
    · intro hxy
      have h' : (⨆ i, H i).Adj (iso.symm x) (iso.symm y) :=
        hsup ▸ (iso.symm.map_rel_iff.mpr hxy)
      exact iSup_adj.mp h'

/-- Graph isomorphisms preserve `HasFerrersPartition`. -/
theorem hasFerrersPartition_congr {G : SimpleGraph V} {G' : SimpleGraph W} (e : G ≃g G')
    (k : ℕ) : HasFerrersPartition G k ↔ HasFerrersPartition G' k :=
  ⟨hasFerrersPartition_of_iso e, hasFerrersPartition_of_iso e.symm⟩

/-- Every finite graph admits a trivial Ferrers partition using at most `max 1 |E(G)|` single-edge
(or empty) parts. -/
theorem hasFerrersPartition_max_one_card_edgeFinset [Finite V] (G : SimpleGraph V) :
    HasFerrersPartition G (max 1 (Nat.card G.edgeSet)) := by
  classical
  have : Fintype V := Fintype.ofFinite V
  let E := G.edgeFinset
  have hcard : E.card = Nat.card G.edgeSet := by
    rw [← Set.ncard_coe_finset, coe_edgeFinset, Set.ncard_eq_toFinset_card']
    simp [Set.toFinset_card]
  rcases Nat.eq_zero_or_pos E.card with h0 | hpos
  · have hGbot : G = ⊥ := by
      rw [← edgeFinset_eq_empty]
      exact Finset.card_eq_zero.mp h0
    subst hGbot
    have hmax : max 1 (Nat.card (⊥ : SimpleGraph V).edgeSet) = 1 := by
      have : Nat.card (⊥ : SimpleGraph V).edgeSet = 0 := by simp [edgeSet_bot]
      omega
    rw [hmax]
    exact ⟨le_rfl, fun _ ↦ ⊥, fun _ ↦ le_rfl, fun _ ↦ isChainGraph_bot,
      fun i j h ↦ absurd (Fin.fin_one_eq_zero i |>.trans (Fin.fin_one_eq_zero j).symm) h,
      by simp⟩
  · have hmax : max 1 (Nat.card G.edgeSet) = E.card := by omega
    rw [hmax]
    let eFin : Fin E.card ≃ E := (Fintype.equivFinOfCardEq (Fintype.card_coe E)).symm
    let H : Fin E.card → SimpleGraph V := fun i ↦ subgraphOfEdges G {(eFin i).1}
    refine hasFerrersPartition_of_edgePartition hpos H
      (fun i ↦ subgraphOfEdges_le G _) (fun i ↦ ?_) ?_ ?_
    · induction he : (eFin i).1 using Sym2.ind with
      | _ a b =>
        have hadj : G.Adj a b := mem_edgeFinset.mp (he ▸ (eFin i).2)
        have hiso : H i ≃g (⊥ : SimpleGraph {x : V // x ≠ a ∧ x ≠ b}) ⊕g
            completeBipartiteGraph Unit Unit := by
          refine
            { toEquiv :=
                { toFun := fun x ↦
                    if hx : x = a then .inr (.inl ())
                    else if hxb : x = b then .inr (.inr ())
                    else .inl ⟨x, hx, hxb⟩
                  invFun := fun
                    | .inl x => x.1
                    | .inr (.inl ()) => a
                    | .inr (.inr ()) => b
                  left_inv := fun x ↦ by
                    by_cases hxa : x = a
                    · simp [hxa]
                    · by_cases hxb : x = b
                      · simp [hxb, hadj.ne.symm]
                      · simp [hxa, hxb]
                  right_inv := by
                    rintro (⟨x, hx, hxb⟩ | (_ | _))
                    · simp [hx, hxb]
                    · simp
                    · simp [hadj.ne.symm] }
              map_rel_iff' := fun {x y} ↦ ?_ }
          dsimp only [Equiv.coe_fn_mk]
          have hHi_adj : (H i).Adj x y ↔ s(x, y) = s(a, b) := by
            simp only [H, subgraphOfEdges_adj, Set.mem_singleton_iff, he, and_iff_right_iff_imp]
            intro hxy
            rcases Sym2.eq_iff.mp hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact hadj
            · exact hadj.symm
          rw [hHi_adj, Sym2.eq_iff]
          by_cases hxa : x = a <;> by_cases hxb : x = b <;>
            by_cases hya : y = a <;> by_cases hyb : y = b <;>
            simp [hxa, hxb, hya, hyb, hadj.ne, hadj.ne.symm]
        exact hiso.isChainGraph_iff.mpr
          ((isChainGraph_bot_sum_iff _).mpr (isChainGraph_completeBipartiteGraph Unit Unit))
    · intro i j hij u v ⟨h1, h2⟩
      simp only [H, subgraphOfEdges_adj, Set.mem_singleton_iff] at h1 h2
      exact hij (eFin.injective (Subtype.ext (h1.2.symm.trans h2.2)))
    · intro u v huv
      have he : s(u, v) ∈ E := mem_edgeFinset.mpr huv
      refine ⟨eFin.symm ⟨s(u, v), he⟩, ?_⟩
      simp [H, subgraphOfEdges_adj, huv]

/-- The **Ferrers partition number** `fp(G)`: the minimum `k ≥ 1` such that `E(G)` admits a
partition into `k` edge-disjoint Ferrers (chain) spanning subgraphs of `G`. -/
noncomputable def ferrersPartitionNum (G : SimpleGraph V) : ℕ :=
  sInf {k : ℕ | HasFerrersPartition G k}

lemma ferrersPartitionNum_def (G : SimpleGraph V) :
    ferrersPartitionNum G = sInf {k : ℕ | HasFerrersPartition G k} := rfl

/-- On every finite graph `G`, `ferrersPartitionNum G` is achieved by an actual Ferrers
partition. -/
theorem hasFerrersPartition_ferrersPartitionNum [Finite V] (G : SimpleGraph V) :
    HasFerrersPartition G (ferrersPartitionNum G) :=
  Nat.sInf_mem (s := {k : ℕ | HasFerrersPartition G k})
    ⟨_, hasFerrersPartition_max_one_card_edgeFinset G⟩

/-- For every finite graph `G`, `1 ≤ ferrersPartitionNum G`. -/
theorem ferrersPartitionNum_pos [Finite V] (G : SimpleGraph V) :
    1 ≤ ferrersPartitionNum G :=
  (hasFerrersPartition_ferrersPartitionNum G).1

/-- For `k : ℕ`, `ferrersPartitionNum G ≤ k` iff `G` admits a Ferrers `k`-partition (on finite
`V`). -/
@[simp, grind =]
theorem ferrersPartitionNum_le_iff [Finite V] {G : SimpleGraph V} {k : ℕ} :
    ferrersPartitionNum G ≤ k ↔ HasFerrersPartition G k :=
  ⟨fun hle ↦ (hasFerrersPartition_ferrersPartitionNum G).mono hle, fun hk ↦ Nat.sInf_le hk⟩

/-- Lower bound form: `k ≤ ferrersPartitionNum G` iff every Ferrers partition of `G` has size at
least `k`. -/
theorem le_ferrersPartitionNum_iff [Finite V] {G : SimpleGraph V} {k : ℕ} :
    k ≤ ferrersPartitionNum G ↔ ∀ m, HasFerrersPartition G m → k ≤ m :=
  ⟨fun h _ hm ↦ h.trans (Nat.sInf_le hm),
   fun h ↦ h _ (hasFerrersPartition_ferrersPartitionNum G)⟩

/-- `ferrersPartitionNum G = 1` if and only if `G` is a chain (Ferrers) graph. -/
theorem ferrersPartitionNum_eq_one_iff [Finite V] {G : SimpleGraph V} :
    ferrersPartitionNum G = 1 ↔ G.IsChainGraph := by
  constructor
  · intro h
    obtain ⟨_, H, -, hchain, -, hsup⟩ := h ▸ hasFerrersPartition_ferrersPartitionNum G
    have hG : G = H 0 := by
      rw [← hsup]
      ext u v
      simp only [iSup_adj]
      exact ⟨fun ⟨i, hi⟩ ↦ by obtain rfl := Fin.fin_one_eq_zero i; exact hi, fun h0 ↦ ⟨0, h0⟩⟩
    exact hG ▸ hchain 0
  · intro hG
    refine le_antisymm ?_ (ferrersPartitionNum_pos G)
    rw [ferrersPartitionNum_le_iff]
    refine ⟨le_rfl, fun _ ↦ G, fun _ ↦ le_rfl, fun _ ↦ hG,
      fun i j hij ↦ absurd (Fin.fin_one_eq_zero i |>.trans (Fin.fin_one_eq_zero j).symm) hij, ?_⟩
    ext u v
    simp

/-- The edgeless graph `⊥` has `ferrersPartitionNum ⊥ = 1`. -/
@[simp]
theorem ferrersPartitionNum_bot [Finite V] :
    ferrersPartitionNum (⊥ : SimpleGraph V) = 1 :=
  ferrersPartitionNum_eq_one_iff.mpr isChainGraph_bot

/-- Graph isomorphisms preserve `ferrersPartitionNum`. -/
theorem ferrersPartitionNum_congr {G : SimpleGraph V} {G' : SimpleGraph W} (e : G ≃g G') :
    ferrersPartitionNum G = ferrersPartitionNum G' := by
  simp only [ferrersPartitionNum_def]
  congr 1
  ext k
  exact hasFerrersPartition_congr e k

end FerrersPartition

/-! ### 3. Induced Matching Number `ν_ind(G)` -/

section InducedMatchingNum

variable {V : Type*}

/-- Every finite graph admits a `Finset` induced matching attaining `G.inducedMatchingNumber`. -/
theorem exists_finset_isInducedMatching_card_eq_inducedMatchingNumber [Finite V]
    (G : SimpleGraph V) :
    ∃ M : Finset (Sym2 V),
      G.IsInducedMatching (M : Set (Sym2 V)) ∧ M.card = G.inducedMatchingNumber := by
  obtain ⟨M, hcard, hM⟩ := exists_isInducedMatching_ncard_eq_inducedMatchingNumber G
  refine ⟨(Set.toFinite M).toFinset, ?_, ?_⟩
  · rw [Set.Finite.coe_toFinset]
    exact hM
  · rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset, hcard]

/-- `Finset` upper bound criterion: `G.inducedMatchingNumber ≤ k` iff every `Finset` induced
matching of `G` has cardinality at most `k`. -/
theorem inducedMatchingNumber_le_iff_finset [Finite V] {G : SimpleGraph V} {k : ℕ} :
    G.inducedMatchingNumber ≤ k ↔
      ∀ M : Finset (Sym2 V), G.IsInducedMatching (M : Set (Sym2 V)) → M.card ≤ k := by
  constructor
  · intro hk M hM
    exact hM.card_le_inducedMatchingNumber.trans hk
  · intro hall
    rw [SimpleGraph.inducedMatchingNumber_le_iff]
    intro M hM
    have hM' : G.IsInducedMatching
        (((Set.toFinite M).toFinset : Finset (Sym2 V)) : Set (Sym2 V)) := by
      rw [Set.Finite.coe_toFinset]
      exact hM
    rw [← (Set.toFinite M).coe_toFinset, Set.ncard_coe_finset]
    exact hall (Set.toFinite M).toFinset hM'

/-- Bipartite characterization of induced matchings: on a bipartite graph `G.IsBipartiteWith U W`,
a subset `M ⊆ G.edgeSet` is an induced matching iff its edges are pairwise vertex-disjoint and for
any two edges `s(u, w)` and `s(u', w')` in `M` with `u, u' ∈ U` and `w, w' ∈ W`, there are no
cross-edges `¬ G.Adj u w'` and `¬ G.Adj u' w`. -/
theorem isInducedMatching_iff_of_isBipartiteWith {G : SimpleGraph V} {U W : Set V}
    (hbip : G.IsBipartiteWith U W) (M : Set (Sym2 V)) :
    G.IsInducedMatching M ↔
      (∀ e ∈ M, e ∈ G.edgeSet) ∧
      (∀ ⦃e₁⦄, e₁ ∈ M → ∀ ⦃e₂⦄, e₂ ∈ M → e₁ ≠ e₂ → Disjoint (e₁ : Set V) (e₂ : Set V)) ∧
      (∀ ⦃u w u' w'⦄, u ∈ U → w ∈ W → u' ∈ U → w' ∈ W →
        s(u, w) ∈ M → s(u', w') ∈ M → s(u, w) ≠ s(u', w') →
          ¬ G.Adj u w' ∧ ¬ G.Adj u' w) := by
  constructor
  · intro hM
    refine ⟨hM.subset_edgeSet, fun e₁ he₁ e₂ he₂ hne ↦ Set.disjoint_left.mpr fun x hx₁ hx₂ ↦
      hM.not_mem_of_ne he₁ he₂ hne hx₁ hx₂, fun u w u' w' _ _ _ _ h1 h2 hne ↦ ?_⟩
    exact ⟨hM.not_adj h1 h2 hne (Sym2.mem_mk_left u w) (Sym2.mem_mk_right u' w'),
      hM.not_adj h2 h1 hne.symm (Sym2.mem_mk_left u' w') (Sym2.mem_mk_right u w)⟩
  · rintro ⟨hsub, hdisj, hcross⟩
    refine ⟨hsub, fun e₁ he₁ e₂ he₂ hne x hx y hy ↦ ?_⟩
    refine ⟨fun heq ↦ Set.disjoint_left.mp (hdisj he₁ he₂ hne) hx (heq ▸ hy), ?_⟩
    induction e₁ using Sym2.ind with
    | _ a b =>
      induction e₂ using Sym2.ind with
      | _ c d =>
        have hab : G.Adj a b := hsub s(a, b) he₁
        have hcd : G.Adj c d := hsub s(c, d) he₂
        have orient : ∀ {p q : V}, G.Adj p q → s(p, q) ∈ M →
            ∃ u w, u ∈ U ∧ w ∈ W ∧ s(p, q) = s(u, w) := by
          intro p q hpq _
          rcases hbip.mem_of_adj hpq with ⟨hp, hq⟩ | ⟨hp, hq⟩
          · exact ⟨p, q, hp, hq, rfl⟩
          · exact ⟨q, p, hq, hp, Sym2.eq_swap⟩
        obtain ⟨u₁, w₁, hu₁, hw₁, heq₁⟩ := orient hab he₁
        obtain ⟨u₂, w₂, hu₂, hw₂, heq₂⟩ := orient hcd he₂
        have hu₁M : s(u₁, w₁) ∈ M := heq₁ ▸ he₁
        have hu₂M : s(u₂, w₂) ∈ M := heq₂ ▸ he₂
        have hne' : s(u₁, w₁) ≠ s(u₂, w₂) := by rw [← heq₁, ← heq₂]; exact hne
        obtain ⟨hnc₁, hnc₂⟩ := hcross hu₁ hw₁ hu₂ hw₂ hu₁M hu₂M hne'
        rw [heq₁] at hx
        rw [heq₂] at hy
        rcases Sym2.mem_iff.mp hx with rfl | rfl <;> rcases Sym2.mem_iff.mp hy with rfl | rfl
        · exact fun h ↦ Set.disjoint_left.mp hbip.disjoint hu₂ (hbip.mem_of_mem_adj hu₁ h)
        · exact hnc₁
        · exact fun h ↦ hnc₂ h.symm
        · exact fun h ↦ Set.disjoint_right.mp hbip.disjoint hw₂ (hbip.mem_of_mem_adj' hw₁ h.symm)

end InducedMatchingNum

/-! ### 4. Template-Partition Equivalence `fp(G) = χ'_{2K₂}(G)` (Section 9.2) -/

section TemplatePartition

variable {V : Type*}

/-- Predicate representing a `k`-part **template partition** into bipartite induced-`H`-free
spanning subgraphs (`χ'_H(G) ≤ k`, allowing isolated vertices and empty parts). -/
def HasTemplatePartition {U : Type*} (G : SimpleGraph V) (H : SimpleGraph U) (k : ℕ) : Prop :=
  1 ≤ k ∧ ∃ P : Fin k → SimpleGraph V,
    (∀ i, P i ≤ G) ∧ (∀ i, (P i).IsBipartite ∧ (P i).IsInducedSubgraphFree H) ∧
      Pairwise (fun i j ↦ Disjoint (P i).edgeSet (P j).edgeSet) ∧ (⨆ i, P i) = G

/-- The **template chromatic index** `χ'_H(G)`: minimum `k ≥ 1` partitioning `E(G)` into `k`
bipartite induced-`H`-free subgraphs. -/
noncomputable def templateChromaticIndex {U : Type*} (G : SimpleGraph V) (H : SimpleGraph U) : ℕ :=
  sInf {k : ℕ | HasTemplatePartition G H k}

/-- Győrffy et al. standing convention excluding empty parts and isolated vertices inside each
template part: each part `P i ≠ ⊥` has `(P i).induce (P i).support` bipartite and induced-`H`-free.
-/
def HasNonemptyTemplatePartition {U : Type*} (G : SimpleGraph V) (H : SimpleGraph U) (k : ℕ) :
    Prop :=
  ∃ P : Fin k → SimpleGraph V,
    (∀ i, P i ≤ G) ∧ (∀ i, P i ≠ ⊥) ∧
      (∀ i, ((P i).induce (P i).support).IsBipartite ∧
        ((P i).induce (P i).support).IsInducedSubgraphFree H) ∧
      Pairwise (fun i j ↦ Disjoint (P i).edgeSet (P j).edgeSet) ∧ (⨆ i, P i) = G

/-- Minimum size of a nonempty isolate-free template partition (`χ'_H(G)` under Győrffy et al.'s
standing convention). -/
noncomputable def nonemptyTemplateChromaticIndex {U : Type*} (G : SimpleGraph V)
    (H : SimpleGraph U) : ℕ :=
  sInf {k : ℕ | HasNonemptyTemplatePartition G H k}

private lemma isInducedSubgraphFree_twoK2Graph_iff_isEmpty (P : SimpleGraph V) :
    P.IsInducedSubgraphFree twoK2Graph ↔ IsEmpty (twoK2Graph ↪g P) :=
  ⟨fun h ↦ ⟨fun f ↦ h ⟨f⟩⟩, fun h ⟨f⟩ ↦ h.false f⟩

private lemma isChainGraph_induce_support_iff (P : SimpleGraph V) :
    (P.induce P.support).IsChainGraph ↔ P.IsChainGraph := by
  have heq : P.IsChainGraph ↔
      ((P.induce P.support) ⊕g (⊥ : SimpleGraph {v : V // P.IsIsolated v})).IsChainGraph :=
    (isoSupportSumBot P).isChainGraph_iff
  rw [heq, isChainGraph_sum_bot_iff]

/-- Equality `fp(G) = χ'_{2K₂}(G)` between Ferrers partition number and template chromatic
index: for every graph `G`, a spanning subgraph partition into chain graphs is identical to a
template partition into induced-`2K₂`-free bipartite subgraphs. -/
theorem ferrersPartitionNum_eq_templateChromaticIndex (G : SimpleGraph V) :
    ferrersPartitionNum G = templateChromaticIndex G twoK2Graph := by
  simp only [ferrersPartitionNum_def, templateChromaticIndex]
  congr 1
  ext k
  refine and_congr_right fun _ ↦ exists_congr fun P ↦ and_congr_right fun _ ↦
    and_congr_left fun _ ↦ forall_congr' fun i ↦ ?_
  rw [isChainGraph_iff_isBipartite_and_isEmpty_twoK2Graph,
    isInducedSubgraphFree_twoK2Graph_iff_isEmpty]

/-- When `G ≠ ⊥`, dropping empty parts and removing isolated vertices inside template graphs
does not change the optimum value:
`ferrersPartitionNum G = nonemptyTemplateChromaticIndex G twoK2Graph`. -/
theorem ferrersPartitionNum_eq_nonemptyTemplateChromaticIndex {G : SimpleGraph V} (hne : G ≠ ⊥) :
    ferrersPartitionNum G = nonemptyTemplateChromaticIndex G twoK2Graph := by
  have h1 : ∀ k, HasNonemptyTemplatePartition G twoK2Graph k → HasFerrersPartition G k := by
    rintro k ⟨P, hle, _, hsupp, hdisj, hsup⟩
    have hk : 1 ≤ k := by
      by_contra h0
      have hk0 : k = 0 := by omega
      subst hk0
      apply hne
      rw [← hsup]
      ext u v
      simp
    refine ⟨hk, P, hle, fun i ↦ ?_, hdisj, hsup⟩
    rw [← isChainGraph_induce_support_iff, isChainGraph_iff_isBipartite_and_isEmpty_twoK2Graph,
      ← isInducedSubgraphFree_twoK2Graph_iff_isEmpty]
    exact hsupp i
  have h2 : ∀ k, HasFerrersPartition G k →
      ∃ k' ≤ k, HasNonemptyTemplatePartition G twoK2Graph k' := by
    intro k hk
    obtain ⟨k', hk'_le, _, H', hle, hchain, hneH', hdisj, hsup⟩ :=
      exists_nonempty_parts_of_hasFerrersPartition hne hk
    refine ⟨k', hk'_le, H', hle, hneH', fun i ↦ ?_, hdisj, hsup⟩
    have hch : (H' i).induce (H' i).support |>.IsChainGraph :=
      (isChainGraph_induce_support_iff (H' i)).mpr (hchain i)
    rw [isChainGraph_iff_isBipartite_and_isEmpty_twoK2Graph,
      ← isInducedSubgraphFree_twoK2Graph_iff_isEmpty] at hch
    exact hch
  by_cases hne1 : {k : ℕ | HasFerrersPartition G k}.Nonempty
  · have ⟨k₀, hk₀⟩ := hne1
    obtain ⟨k'₀, -, hk'₀⟩ := h2 k₀ hk₀
    have hne2 : {k : ℕ | HasNonemptyTemplatePartition G twoK2Graph k}.Nonempty := ⟨k'₀, hk'₀⟩
    refine le_antisymm ?_ ?_
    · exact Nat.sInf_le (h1 _ (Nat.sInf_mem hne2))
    · obtain ⟨k', hk'_le, hk'⟩ := h2 _ (Nat.sInf_mem hne1)
      exact (Nat.sInf_le hk').trans hk'_le
  · have hne2 : ¬ {k : ℕ | HasNonemptyTemplatePartition G twoK2Graph k}.Nonempty := by
      rintro ⟨k, hk⟩
      exact hne1 ⟨k, h1 k hk⟩
    have he1 : {k : ℕ | HasFerrersPartition G k} = ∅ := Set.not_nonempty_iff_eq_empty.mp hne1
    have he2 : {k : ℕ | HasNonemptyTemplatePartition G twoK2Graph k} = ∅ :=
      Set.not_nonempty_iff_eq_empty.mp hne2
    rw [ferrersPartitionNum_def, nonemptyTemplateChromaticIndex, he1, he2]

end TemplatePartition

/-! ### 5. Non-Vacuity Witnesses -/

section NonVacuity

/-- Positive non-vacuity witness: the 4-vertex path `P₄ ≃ doubleStar 1 1` is a nontrivial chain
graph with `ferrersPartitionNum (doubleStar 1 1) = 1` and
`(doubleStar 1 1).inducedMatchingNumber = 1`. -/
theorem nonvacuity_doubleStar_one_one :
    (doubleStar 1 1).IsChainGraph ∧
      ferrersPartitionNum (doubleStar 1 1) = 1 ∧
      (doubleStar 1 1).inducedMatchingNumber = 1 := by
  have hch : (doubleStar 1 1).IsChainGraph := isChainGraph_doubleStar 1 1
  have hfp : ferrersPartitionNum (doubleStar 1 1) = 1 :=
    ferrersPartitionNum_eq_one_iff.mpr hch
  have hnu : (doubleStar 1 1).inducedMatchingNumber = 1 := by
    refine le_antisymm ?_ ?_
    · rw [inducedMatchingNumber_le_iff_finset]
      intro M hM
      by_contra hgt
      have h2 : 2 ≤ M.card := by omega
      obtain ⟨T, hTM, hTcard⟩ := Finset.exists_subset_card_eq h2
      have hT : (doubleStar 1 1).IsInducedMatching (T : Set (Sym2 _)) :=
        hM.mono_subset (Finset.coe_subset.mpr hTM)
      obtain ⟨e₁, e₂, hne, hpair⟩ :=
        exists_finset_isInducedMatching_card_two_iff.mp ⟨T, hTcard, hT⟩
      exact hch.isEmpty_twoK2Graph_embedding.false
        (exists_isInducedMatching_card_two_iff_nonempty_twoK2Graph_embedding.mp
          ⟨e₁, e₂, hne, hpair⟩).some
    · have hadj : (doubleStar 1 1).Adj (.inl none) (.inr none) := by simp
      have h1 : (doubleStar 1 1).IsInducedMatching
          (({s(Sum.inl none, Sum.inr none)} : Finset (Sym2 (Option (Fin 1) ⊕ Option (Fin 1)))) :
            Set (Sym2 (Option (Fin 1) ⊕ Option (Fin 1)))) := by
        rw [Finset.coe_singleton]
        exact isInducedMatching_singleton_iff.mpr hadj
      simpa using h1.card_le_inducedMatchingNumber
  exact ⟨hch, hfp, hnu⟩

end NonVacuity

end Papers.arxiv_2603_00593
