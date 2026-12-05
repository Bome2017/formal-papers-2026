module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stacie Baumann, Mika Olufemi, Stafford
   Yerger, "Embedding equitable (s,p)-edge-colorings of $K_n$", arXiv:2610.07546,
   https://arxiv.org/abs/2610.07546. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_07546.Defs
public import PaperLib.Combinatorics.SimpleGraph.AmalgamationDetachment

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Papers.arxiv_2610_07546.NewColorBipartite
import Papers.arxiv_2610_07546.NewColorParity
import Papers.arxiv_2610_07546.NewColorBlocks

/-!
# New-Color Amalgamation Method for `2t₁ < t₂ < 4t₁`

This module completes the new-color amalgamation construction for `2t₁ < t₂ < 4t₁` and odd
`b ≥ 3`, proving under standard Lean axioms (invoking the Bahmanian–Rodger detachment theorem via
`Graph.exists_topEdgeLabeling_of_amalgamation`) that every equitable `(2t₁ + 1, 2t₁)`-edge-coloring
of `K_{2t₁b + 1}` embeds into an equitable `(2t₂ + 1, 2t₂)`-edge-coloring of `K_{2t₂b + 1}`.

Combining the colored blocks `G₂`, `G₃`, `G₄`, and `G₅` on `Fin n₁ ⊕ ZMod m` with the `G₁` block
on `Fin n₁` and the complementary regular multigraph `G₆` on `ZMod m` (decomposed into `2`-factors
via Petersen's theorem and colored with old colors `Fin (2t₁ + 1)`) yields the full amalgamation
multigraph `G'`, whose balanced detachment produces the required extension.

## Main declarations

* `Papers.«arxiv-2610.07546».canEmbed_of_two_mul_lt_lt_four_mul_ge_three`: embedding theorem for
  equitable `(2t₁ + 1, 2t₁)`-edge-colorings of `K_{2t₁b + 1}` into equitable
  `(2t₂ + 1, 2t₂)`-edge-colorings of `K_{2t₂b + 1}` whenever `1 ≤ t₁`, `2t₁ < t₂ < 4t₁`, and
  `b ≥ 3` is odd.

## Source correspondence

Corresponds to `Paper-Arxiv.tex` Subsection 3.3, specifically
Lemma `\label{obs:New-color-method-theorem}`, step (vi), and the detachment verification in both
parity cases (`L1100–1133`, `L1463–1524`, `L1543–1609`).
-/

public section

open Set Function
open scoped Graph Sym2

namespace Papers.arxiv_2610_07546

/-! ### Multigraph Disjoint-Edge Sums, Right-Summand Lifts, and Finite Degree Sum -/

private def sumGraph {α β₁ β₂ : Type*} (G₁ : Graph α β₁) (G₂ : Graph α β₂) :
    Graph α (β₁ ⊕ β₂) where
  vertexSet := V(G₁) ∪ V(G₂)
  edgeSet := Sum.inl '' E(G₁) ∪ Sum.inr '' E(G₂)
  IsLink e u v := match e with | .inl e₁ => G₁.IsLink e₁ u v | .inr e₂ => G₂.IsLink e₂ u v
  isLink_symm e _ := ⟨fun _ _ h ↦ by cases e with | inl _ => exact h.symm | inr _ => exact h.symm⟩
  eq_or_eq_of_isLink_of_isLink e _ _ _ _ h₁ h₂ := by
    cases e with | inl _ => exact h₁.left_eq_or_eq h₂ | inr _ => exact h₁.left_eq_or_eq h₂
  edge_mem_iff_exists_isLink e := by
    cases e with
    | inl e₁ => simp [G₁.edge_mem_iff_exists_isLink e₁]
    | inr e₂ => simp [G₂.edge_mem_iff_exists_isLink e₂]
  left_mem_of_isLink e _ _ h := by
    cases e with | inl _ => exact Or.inl h.left_mem | inr _ => exact Or.inr h.left_mem

@[simp]
private theorem sumGraph_isLink_inl {α β₁ β₂ : Type*} (G₁ : Graph α β₁) (G₂ : Graph α β₂)
    (e₁ : β₁) (u v : α) : (sumGraph G₁ G₂).IsLink (.inl e₁) u v ↔ G₁.IsLink e₁ u v := Iff.rfl

@[simp]
private theorem sumGraph_isLink_inr {α β₁ β₂ : Type*} (G₁ : Graph α β₁) (G₂ : Graph α β₂)
    (e₂ : β₂) (u v : α) : (sumGraph G₁ G₂).IsLink (.inr e₂) u v ↔ G₂.IsLink e₂ u v := Iff.rfl

private instance instFiniteEdgeSetSumGraph {α β₁ β₂ : Type*} (G₁ : Graph α β₁)
    (G₂ : Graph α β₂) [Finite E(G₁)] [Finite E(G₂)] : Finite E(sumGraph G₁ G₂) :=
  (((Set.toFinite E(G₁)).image Sum.inl).union ((Set.toFinite E(G₂)).image Sum.inr)).to_subtype

private theorem disjoint_inl_inr_image {β₁ β₂ : Type*} (A : Set β₁) (B : Set β₂) :
    Disjoint (Sum.inl '' A) (Sum.inr '' B) := by
  refine Set.disjoint_left.mpr ?_; rintro _ ⟨_, _, rfl⟩ ⟨_, _, ⟨⟩⟩

private theorem sumGraph_ncard_loopSet {α β₁ β₂ : Type*} (G₁ : Graph α β₁) (G₂ : Graph α β₂)
    [Finite E(G₁)] [Finite E(G₂)] (x : α) :
    ((sumGraph G₁ G₂).loopSet x).ncard = (G₁.loopSet x).ncard + (G₂.loopSet x).ncard := by
  have hloop : (sumGraph G₁ G₂).loopSet x = Sum.inl '' G₁.loopSet x ∪ Sum.inr '' G₂.loopSet x := by
    ext e; cases e <;> simp [← Graph.isLink_self_iff]
  have hf₁ := (G₁.finite_incidenceSet x).subset (G₁.loopSet_subset_incidenceSet x)
  have hf₂ := (G₂.finite_incidenceSet x).subset (G₂.loopSet_subset_incidenceSet x)
  rw [hloop, Set.ncard_union_eq (disjoint_inl_inr_image _ _) (hf₁.image _) (hf₂.image _),
    Set.ncard_image_of_injective _ Sum.inl_injective,
    Set.ncard_image_of_injective _ Sum.inr_injective]

private theorem sumGraph_edgeMultiplicity {α β₁ β₂ : Type*} (G₁ : Graph α β₁) (G₂ : Graph α β₂)
    [Finite E(G₁)] [Finite E(G₂)] (x y : α) :
    (sumGraph G₁ G₂).edgeMultiplicity x y = G₁.edgeMultiplicity x y + G₂.edgeMultiplicity x y := by
  have hlink : (sumGraph G₁ G₂).linkEdgeSet x y =
      Sum.inl '' G₁.linkEdgeSet x y ∪ Sum.inr '' G₂.linkEdgeSet x y := by
    ext e; cases e <;> simp [Graph.mem_linkEdgeSet_iff]
  have hf₁ := G₁.finite_linkEdgeSet (Set.toFinite E(G₁)) x y
  have hf₂ := G₂.finite_linkEdgeSet (Set.toFinite E(G₂)) x y
  rw [Graph.edgeMultiplicity_def, Graph.edgeMultiplicity_def, Graph.edgeMultiplicity_def,
    hlink, Set.ncard_union_eq (disjoint_inl_inr_image _ _) (hf₁.image _) (hf₂.image _),
    Set.ncard_image_of_injective _ Sum.inl_injective,
    Set.ncard_image_of_injective _ Sum.inr_injective]

private theorem sumGraph_degree {α β₁ β₂ : Type*} (G₁ : Graph α β₁) (G₂ : Graph α β₂)
    [Finite E(G₁)] [Finite E(G₂)] (x : α) :
    (sumGraph G₁ G₂).degree x = G₁.degree x + G₂.degree x := by
  have hinc : (sumGraph G₁ G₂).incidenceSet x =
      Sum.inl '' G₁.incidenceSet x ∪ Sum.inr '' G₂.incidenceSet x := by
    ext e; cases e <;> simp [Graph.mem_incidenceSet] <;> rfl
  rw [(sumGraph G₁ G₂).degree_eq_ncard_add_ncard_of_finite x,
    G₁.degree_eq_ncard_add_ncard_of_finite x, G₂.degree_eq_ncard_add_ncard_of_finite x,
    hinc, Set.ncard_union_eq (disjoint_inl_inr_image _ _) ((G₁.finite_incidenceSet x).image _)
      ((G₂.finite_incidenceSet x).image _),
    Set.ncard_image_of_injective _ Sum.inl_injective,
    Set.ncard_image_of_injective _ Sum.inr_injective, sumGraph_ncard_loopSet]
  omega

private theorem sumGraph_degree_edgeColorSubgraph {α β₁ β₂ γ : Type*} (G₁ : Graph α β₁)
    (G₂ : Graph α β₂) [Finite E(G₁)] [Finite E(G₂)] (c₁ : β₁ → γ) (c₂ : β₂ → γ) (k : γ)
    (x : α) :
    ((sumGraph G₁ G₂).edgeColorSubgraph (Sum.elim c₁ c₂) k).degree x =
      (G₁.edgeColorSubgraph c₁ k).degree x + (G₂.edgeColorSubgraph c₂ k).degree x := by
  have hsub : (sumGraph G₁ G₂).edgeColorSubgraph (Sum.elim c₁ c₂) k =
      sumGraph (G₁.edgeColorSubgraph c₁ k) (G₂.edgeColorSubgraph c₂ k) := by
    apply Graph.ext (by simp [sumGraph])
    intro e u v; cases e <;> simp
  rw [hsub, sumGraph_degree]

private def liftInrGraph {α₀ α₁ β : Type*} (G : Graph α₁ β) : Graph (α₀ ⊕ α₁) β where
  vertexSet := Set.univ
  edgeSet := E(G)
  IsLink e u v := ∃ x y : α₁, u = .inr x ∧ v = .inr y ∧ G.IsLink e x y
  isLink_symm _ _ := ⟨fun _ _ ⟨x, y, hx, hy, h⟩ ↦ ⟨y, x, hy, hx, h.symm⟩⟩
  eq_or_eq_of_isLink_of_isLink _ _ _ _ _ h₁ h₂ := by
    rcases h₁ with ⟨x₁, y₁, rfl, rfl, hl₁⟩; rcases h₂ with ⟨x₂, y₂, rfl, rfl, hl₂⟩
    rcases hl₁.left_eq_or_eq hl₂ with rfl | rfl <;> simp
  edge_mem_iff_exists_isLink e := by
    refine ⟨fun he ↦ ?_, fun ⟨_, _, _, _, _, _, h⟩ ↦ h.edge_mem⟩
    obtain ⟨x, y, hxy⟩ := G.exists_isLink_of_mem_edgeSet he
    exact ⟨.inr x, .inr y, x, y, rfl, rfl, hxy⟩
  left_mem_of_isLink _ _ _ _ := Set.mem_univ _

private instance instFiniteEdgeSetLiftInrGraph {α₀ α₁ β : Type*} (G : Graph α₁ β)
    [Finite E(G)] : Finite E(liftInrGraph (α₀ := α₀) G) :=
  (Set.toFinite E(G)).to_subtype

@[simp]
private theorem liftInrGraph_loopSet_inl {α₀ α₁ β : Type*} (G : Graph α₁ β) (x : α₀) :
    (liftInrGraph (α₀ := α₀) G).loopSet (.inl x) = ∅ := by
  ext e; simp [← Graph.isLink_self_iff, liftInrGraph]

@[simp]
private theorem liftInrGraph_loopSet_inr {α₀ α₁ β : Type*} (G : Graph α₁ β) (y : α₁) :
    (liftInrGraph (α₀ := α₀) G).loopSet (.inr y) = G.loopSet y := by
  ext e; simp only [Graph.mem_loopSet, ← Graph.isLink_self_iff]
  exact ⟨by rintro ⟨x', y', hx, hy, h⟩; cases hx; cases hy; exact h, fun h ↦ ⟨y, y, rfl, rfl, h⟩⟩

@[simp]
private theorem liftInrGraph_edgeMultiplicity_inr_inr {α₀ α₁ β : Type*} (G : Graph α₁ β)
    (y₁ y₂ : α₁) :
    (liftInrGraph (α₀ := α₀) G).edgeMultiplicity (.inr y₁) (.inr y₂) =
      G.edgeMultiplicity y₁ y₂ := by
  rw [Graph.edgeMultiplicity_def, Graph.edgeMultiplicity_def]; congr 1; ext e
  simp only [Graph.mem_linkEdgeSet_iff]
  exact ⟨by rintro ⟨x', y', hx, hy, h⟩; cases hx; cases hy; exact h, fun h ↦ ⟨y₁, y₂, rfl, rfl, h⟩⟩

@[simp]
private theorem liftInrGraph_edgeMultiplicity_inl_left {α₀ α₁ β : Type*} (G : Graph α₁ β)
    (x : α₀) (v : α₀ ⊕ α₁) : (liftInrGraph (α₀ := α₀) G).edgeMultiplicity (.inl x) v = 0 := by
  have hemp : (liftInrGraph (α₀ := α₀) G).linkEdgeSet (.inl x) v = ∅ := by
    ext e; simp [Graph.mem_linkEdgeSet_iff, liftInrGraph]
  rw [Graph.edgeMultiplicity_def, hemp, Set.ncard_empty]

@[simp]
private theorem liftInrGraph_edgeMultiplicity_inl_right {α₀ α₁ β : Type*} (G : Graph α₁ β)
    (u : α₀ ⊕ α₁) (x : α₀) : (liftInrGraph (α₀ := α₀) G).edgeMultiplicity u (.inl x) = 0 := by
  rw [Graph.edgeMultiplicity_symm, liftInrGraph_edgeMultiplicity_inl_left]

private theorem liftInrGraph_edgeColorSubgraph {α₀ α₁ β γ : Type*} (G : Graph α₁ β)
    (c : β → γ) (k : γ) :
    (liftInrGraph (α₀ := α₀) G).edgeColorSubgraph c k = liftInrGraph (G.edgeColorSubgraph c k) := by
  apply Graph.ext (by simp [liftInrGraph])
  intro e u v; simp only [Graph.edgeColorSubgraph_isLink, liftInrGraph]
  exact ⟨fun ⟨⟨x, y, hx, hy, h⟩, hc⟩ ↦ ⟨x, y, hx, hy, h, hc⟩,
    fun ⟨x, y, hx, hy, h, hc⟩ ↦ ⟨⟨x, y, hx, hy, h⟩, hc⟩⟩

@[simp]
private theorem liftInrGraph_degree_edgeColorSubgraph_inl {α₀ α₁ β γ : Type*} (G : Graph α₁ β)
    (c : β → γ) (k : γ) (x : α₀) :
    ((liftInrGraph (α₀ := α₀) G).edgeColorSubgraph c k).degree (.inl x) = 0 := by
  rw [liftInrGraph_edgeColorSubgraph]
  have hemp : (liftInrGraph (α₀ := α₀) (G.edgeColorSubgraph c k)).incidenceSet (.inl x) = ∅ := by
    ext e; simp only [Set.mem_empty_iff_false, iff_false, Graph.mem_incidenceSet]
    rintro ⟨v, x', y', hx, -⟩; cases hx
  rw [Graph.degree_eq_ncard_add_ncard (hemp ▸ Set.finite_empty), hemp, liftInrGraph_loopSet_inl,
    Set.ncard_empty]

@[simp]
private theorem liftInrGraph_degree_edgeColorSubgraph_inr {α₀ α₁ β γ : Type*} (G : Graph α₁ β)
    (c : β → γ) (k : γ) (y : α₁) :
    ((liftInrGraph (α₀ := α₀) G).edgeColorSubgraph c k).degree (.inr y) =
      (G.edgeColorSubgraph c k).degree y := by
  rw [liftInrGraph_edgeColorSubgraph]
  have hinc : (liftInrGraph (α₀ := α₀) (G.edgeColorSubgraph c k)).incidenceSet (.inr y) =
      (G.edgeColorSubgraph c k).incidenceSet y := by
    ext e; simp only [Graph.mem_incidenceSet]
    refine ⟨?_, fun ⟨z, hz⟩ ↦ ⟨.inr z, y, z, rfl, rfl, hz⟩⟩
    rintro ⟨v, y', z, hy, -, h⟩; cases hy; exact ⟨z, h⟩
  rw [Graph.degree_def, Graph.degree_def, Graph.eDegree_def, Graph.eDegree_def, hinc,
    liftInrGraph_loopSet_inr]

private theorem finite_graph_degree_eq_two_mul_loop_add_sum {α β : Type*} [Fintype α]
    [DecidableEq α] (G : Graph α β) [Finite E(G)] (q : α) :
    G.degree q = 2 * (G.loopSet q).ncard + ∑ q' ∈ Finset.univ.erase q, G.edgeMultiplicity q q' := by
  classical
  have hfin_inc : (G.incidenceSet q).Finite := G.finite_incidenceSet q
  have hfin_nl : (G.incidenceSet q \ G.loopSet q).Finite := hfin_inc.sdiff
  have hunion : (G.incidenceSet q \ G.loopSet q) =
      ⋃ q' ∈ Finset.univ.erase q, G.linkEdgeSet q q' := by
    ext e; simp only [Set.mem_sdiff, Graph.mem_incidenceSet, Graph.mem_loopSet,
      ← Graph.isLink_self_iff, Set.mem_iUnion, Finset.mem_erase, Finset.mem_univ, and_true,
      Graph.mem_linkEdgeSet_iff]
    exact ⟨fun ⟨⟨q', hq'⟩, hnloop⟩ ↦ ⟨q', fun h ↦ hnloop (h ▸ hq'), hq'⟩,
      fun ⟨q', hne, hq'⟩ ↦ ⟨⟨q', hq'⟩, fun hloop ↦ hne (hq'.right_unique hloop)⟩⟩
  have hdisj : ((Finset.univ.erase q : Finset α) : Set α).PairwiseDisjoint
      (fun q' ↦ (G.finite_linkEdgeSet (Set.toFinite E(G)) q q').toFinset) := by
    intro q₁ _ q₂ _ hne; refine Finset.disjoint_left.mpr fun e h₁ h₂ ↦ hne ?_
    rw [Set.Finite.mem_toFinset, Graph.mem_linkEdgeSet_iff] at h₁ h₂; exact h₁.right_unique h₂
  have htoFinset : hfin_nl.toFinset = (Finset.univ.erase q).biUnion
      (fun q' ↦ (G.finite_linkEdgeSet (Set.toFinite E(G)) q q').toFinset) := by
    ext e
    simp only [Set.Finite.mem_toFinset, Finset.mem_biUnion, Finset.mem_erase, Finset.mem_univ]
    simpa [Set.mem_iUnion] using congrArg (e ∈ ·) hunion
  have hnl_eq : G.nonloopIncidenceCount q =
      ∑ q' ∈ Finset.univ.erase q, G.edgeMultiplicity q q' := by
    rw [Graph.nonloopIncidenceCount_def, Set.ncard_eq_toFinset_card _ hfin_nl, htoFinset,
      Finset.card_biUnion hdisj]
    refine Finset.sum_congr rfl fun q' _ ↦ ?_
    rw [Graph.edgeMultiplicity_def,
      Set.ncard_eq_toFinset_card _ (G.finite_linkEdgeSet (Set.toFinite E(G)) q q')]
  rw [G.degree_eq_nonloopIncidenceCount_add_two_mul hfin_inc, hnl_eq, add_comm]

/-! ### Lifted Block `G₁` on `Fin n₁ ⊕ ZMod m` -/

private abbrev G1Edge (n₁ : ℕ) : Type := {s : Sym2 (Fin n₁) // ¬ s.IsDiag}

private def g1LiftedGraph (n₁ m : ℕ) : Graph (Fin n₁ ⊕ ZMod m) (G1Edge n₁) where
  vertexSet := Set.univ
  edgeSet := Set.univ
  IsLink e u v := ∃ x y : Fin n₁, u = .inl x ∧ v = .inl y ∧ e.1 = s(x, y)
  isLink_symm _ _ := ⟨fun _ _ ⟨x, y, hx, hy, h⟩ ↦ ⟨y, x, hy, hx, h.trans Sym2.eq_swap⟩⟩
  eq_or_eq_of_isLink_of_isLink _ _ _ _ _ h₁ h₂ := by
    rcases h₁ with ⟨x₁, y₁, rfl, rfl, he₁⟩; rcases h₂ with ⟨x₂, y₂, rfl, rfl, he₂⟩
    rcases Sym2.eq_iff.mp (he₁.symm.trans he₂) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [Or.inl rfl, Or.inr rfl]
  edge_mem_iff_exists_isLink e := by
    simp only [Set.mem_univ, true_iff]; obtain ⟨s, _⟩ := e
    induction s using Sym2.inductionOn with | hf u v => exact ⟨.inl u, .inl v, u, v, rfl, rfl, rfl⟩
  left_mem_of_isLink _ _ _ _ := Set.mem_univ _

private instance instFiniteEdgeSetG1LiftedGraph (n₁ m : ℕ) : Finite E(g1LiftedGraph n₁ m) := by
  change Finite (Set.univ : Set (G1Edge n₁)); infer_instance

@[simp]
private theorem g1LiftedGraph_loopSet (n₁ m : ℕ) (v : Fin n₁ ⊕ ZMod m) :
    (g1LiftedGraph n₁ m).loopSet v = ∅ := by
  ext e; simp only [Set.mem_empty_iff_false, iff_false, Graph.mem_loopSet,
    ← Graph.isLink_self_iff, g1LiftedGraph]
  rintro ⟨x, y, hx, hy, he⟩; have hxy : x = y := Sum.inl.inj (hx.symm.trans hy); subst hxy
  exact e.2 (he ▸ Sym2.mk_isDiag_iff.mpr rfl)

@[simp]
private theorem g1LiftedGraph_edgeMultiplicity_inr_left (n₁ m : ℕ) (q : ZMod m)
    (v : Fin n₁ ⊕ ZMod m) : (g1LiftedGraph n₁ m).edgeMultiplicity (.inr q) v = 0 := by
  have hemp : (g1LiftedGraph n₁ m).linkEdgeSet (.inr q) v = ∅ := by
    ext e; simp [Graph.mem_linkEdgeSet_iff, g1LiftedGraph]
  rw [Graph.edgeMultiplicity_def, hemp, Set.ncard_empty]

@[simp]
private theorem g1LiftedGraph_edgeMultiplicity_inr_right (n₁ m : ℕ) (u : Fin n₁ ⊕ ZMod m)
    (q : ZMod m) : (g1LiftedGraph n₁ m).edgeMultiplicity u (.inr q) = 0 := by
  rw [Graph.edgeMultiplicity_symm, g1LiftedGraph_edgeMultiplicity_inr_left]

private theorem g1LiftedGraph_edgeMultiplicity_inl_inl (n₁ m : ℕ) {i₁ i₂ : Fin n₁}
    (h : i₁ ≠ i₂) : (g1LiftedGraph n₁ m).edgeMultiplicity (.inl i₁) (.inl i₂) = 1 := by
  have hset : (g1LiftedGraph n₁ m).linkEdgeSet (.inl i₁) (.inl i₂) =
      {⟨s(i₁, i₂), Sym2.mk_isDiag_iff.not.mpr h⟩} := by
    ext e; simp only [Graph.mem_linkEdgeSet_iff, g1LiftedGraph, Set.mem_singleton_iff,
      Subtype.ext_iff]
    exact ⟨by rintro ⟨x, y, hx, hy, he⟩; cases hx; cases hy; exact he,
      fun he ↦ ⟨i₁, i₂, rfl, rfl, he⟩⟩
  rw [Graph.edgeMultiplicity_def, hset, Set.ncard_singleton]

private def g1Color {n₁ s₁ m : ℕ} (W₁ : SimpleGraph.TopEdgeLabeling (Fin n₁) (Fin s₁))
    (e : G1Edge n₁) : Fin s₁ ⊕ ZMod m :=
  .inl (W₁ ⟨e.1, by simpa using e.2⟩)

@[simp]
private theorem g1LiftedGraph_colorDegree_inr {n₁ s₁ m : ℕ}
    (W₁ : SimpleGraph.TopEdgeLabeling (Fin n₁) (Fin s₁)) (p : ZMod m)
    (v : Fin n₁ ⊕ ZMod m) :
    ((g1LiftedGraph n₁ m).edgeColorSubgraph (g1Color W₁) (.inr p)).degree v = 0 := by
  let H := (g1LiftedGraph n₁ m).edgeColorSubgraph (g1Color (m := m) W₁) (.inr p)
  have hemp : H.incidenceSet v = ∅ := by ext e; simp [H, g1Color]
  rw [H.degree_eq_ncard_add_ncard (hemp ▸ Set.finite_empty), hemp,
    Graph.loopSet_edgeColorSubgraph, g1LiftedGraph_loopSet, Set.empty_inter, Set.ncard_empty]

@[simp]
private theorem g1LiftedGraph_colorDegree_inl_inr {n₁ s₁ m : ℕ}
    (W₁ : SimpleGraph.TopEdgeLabeling (Fin n₁) (Fin s₁)) (c : Fin s₁) (q : ZMod m) :
    ((g1LiftedGraph n₁ m).edgeColorSubgraph
      (g1Color (m := m) W₁) (.inl c)).degree (.inr q) = 0 := by
  let H := (g1LiftedGraph n₁ m).edgeColorSubgraph (g1Color (m := m) W₁) (.inl c)
  have hemp : H.incidenceSet (.inr q) = ∅ := by
    ext e; simp only [Set.mem_empty_iff_false, iff_false, Graph.incidenceSet_edgeColorSubgraph,
      Set.mem_inter_iff, Graph.mem_incidenceSet, g1LiftedGraph]
    rintro ⟨⟨_, _, _, h, _⟩, _⟩; cases h
  rw [H.degree_eq_ncard_add_ncard (hemp ▸ Set.finite_empty), hemp,
    Graph.loopSet_edgeColorSubgraph, g1LiftedGraph_loopSet, Set.empty_inter, Set.ncard_empty]

private theorem g1LiftedGraph_colorDegree_inl_inl {n₁ s₁ m : ℕ}
    (W₁ : SimpleGraph.TopEdgeLabeling (Fin n₁) (Fin s₁)) (c : Fin s₁) (i : Fin n₁) :
    ((g1LiftedGraph n₁ m).edgeColorSubgraph (g1Color (m := m) W₁) (.inl c)).degree (.inl i) =
      colorIncidence W₁ i c := by
  let H := (g1LiftedGraph n₁ m).edgeColorSubgraph (g1Color (m := m) W₁) (.inl c)
  have hloop : H.loopSet (.inl i) = ∅ := by
    rw [Graph.loopSet_edgeColorSubgraph, g1LiftedGraph_loopSet, Set.empty_inter]
  rw [H.degree_eq_ncard_add_ncard_of_finite (.inl i), hloop, Set.ncard_empty, add_zero,
    colorIncidence_def]
  symm
  refine Set.ncard_congr (s := (W₁.labelGraph c).neighborSet i) (t := H.incidenceSet (.inl i))
    (fun j hj ↦ ⟨s(i, j), Sym2.mk_isDiag_iff.not.mpr
      ((SimpleGraph.TopEdgeLabeling.labelGraph_adj i j).mp hj).1⟩) ?_ ?_ ?_
  · intro j hj
    obtain ⟨hij, hcol⟩ := (SimpleGraph.TopEdgeLabeling.labelGraph_adj i j).mp hj
    rw [Graph.incidenceSet_edgeColorSubgraph, Set.mem_inter_iff, Graph.mem_incidenceSet,
      Set.mem_preimage, Set.mem_singleton_iff]
    refine ⟨⟨.inl j, i, j, rfl, rfl, rfl⟩, ?_⟩
    simp only [g1Color, Sum.inl.injEq]; rwa [← W₁.get_eq i j hij]
  · intro j₁ j₂ hj₁ _ heq
    obtain ⟨hij₁, _⟩ := (SimpleGraph.TopEdgeLabeling.labelGraph_adj i j₁).mp hj₁
    rcases Sym2.eq_iff.mp (congrArg Subtype.val heq) with ⟨_, rfl⟩ | ⟨_, hji⟩
    · rfl
    · exact (hij₁ hji.symm).elim
  · rintro ⟨s, hs⟩ he
    rw [Graph.incidenceSet_edgeColorSubgraph, Set.mem_inter_iff, Graph.mem_incidenceSet,
      Set.mem_preimage, Set.mem_singleton_iff] at he
    rcases he with ⟨⟨v, x, j, hx, _, hlink⟩, hcol⟩
    cases hx; have hseq : s = s(i, j) := hlink
    have hij : i ≠ j := fun h ↦ hs (by subst h; rw [hseq]; exact Sym2.mk_isDiag_iff.mpr rfl)
    refine ⟨j, (SimpleGraph.TopEdgeLabeling.labelGraph_adj i j).mpr ⟨hij, ?_⟩,
      Subtype.ext hseq.symm⟩
    simp only [g1Color, Sum.inl.injEq] at hcol
    rw [W₁.get_eq i j hij]; exact (congrArg W₁ (Subtype.ext hseq.symm)).trans hcol

/-! ### Complementary Block `G₆` and Petersen Two-Factor Coloring -/

private def g6LoopCount (t₁ t₂ b : ℕ) : ℕ :=
  b.choose 2 - (if Even (divQuotientA t₁ t₂ b) then 0 else 1)

private noncomputable def g6PairMul (t₁ t₂ b : ℕ) (q₁ q₂ : ZMod (2 * t₂ - 2 * t₁)) : ℕ :=
  b ^ 2 - ((g3Graph t₁ t₂ b).edgeMultiplicity q₁ q₂ +
    (g4Graph t₁ t₂ b).edgeMultiplicity q₁ q₂ + (g5Graph t₁ t₂).edgeMultiplicity q₁ q₂)

private theorem g6PairMul_symm (t₁ t₂ b : ℕ) (q₁ q₂ : ZMod (2 * t₂ - 2 * t₁)) :
    g6PairMul t₁ t₂ b q₂ q₁ = g6PairMul t₁ t₂ b q₁ q₂ := by
  simp only [g6PairMul]
  rw [Graph.edgeMultiplicity_symm (g3Graph t₁ t₂ b),
    Graph.edgeMultiplicity_symm (g4Graph t₁ t₂ b), Graph.edgeMultiplicity_symm (g5Graph t₁ t₂)]

private theorem g3_add_g4_add_g5_edgeMultiplicity_le {t₁ t₂ b : ℕ} (ht₁₂ : 2 * t₁ < t₂)
    (ht₂₁ : t₂ < 4 * t₁) (hb : 3 ≤ b) (hb_odd : Odd b) {q₁ q₂ : ZMod (2 * t₂ - 2 * t₁)}
    (hq : q₁ ≠ q₂) :
    (g3Graph t₁ t₂ b).edgeMultiplicity q₁ q₂ + (g4Graph t₁ t₂ b).edgeMultiplicity q₁ q₂ +
      (g5Graph t₁ t₂).edgeMultiplicity q₁ q₂ ≤ b ^ 2 := by
  have hm₃ := g3Graph_edgeMultiplicity_le ht₁₂ ht₂₁ hb hb_odd hq
  have hm₄ := g4Graph_edgeMultiplicity (b := b) ht₁₂ ht₂₁ hq
  have hm₅ := g5Graph_edgeMultiplicity_le ht₁₂ ht₂₁ q₁ q₂
  have h2lam := two_mul_g4CycleCopies ht₁₂ ht₂₁ hb hb_odd
  have ha3 := three_le_quotient_a ht₁₂ ht₂₁ hb
  by_cases ha : Even (divQuotientA t₁ t₂ b)
  · have hle := (even_case_arith ht₁₂ ht₂₁ hb hb_odd ha).2.2.1
    simp only [ha, ↓reduceIte] at hm₃ h2lam; omega
  · have ha_odd : Odd (divQuotientA t₁ t₂ b) := Nat.not_even_iff_odd.mp ha
    have hle := (odd_case_arith ht₁₂ ht₂₁ hb hb_odd ha_odd).2.2.1
    simp only [ha, ↓reduceIte] at hm₃ h2lam; omega

private theorem loopCount_g3_le_choose_two {b : ℕ} (hb : 3 ≤ b) (a : ℕ) :
    (if Even a then 0 else 1) ≤ b.choose 2 := by
  have h3 : 3 ≤ b.choose 2 := by simpa using Nat.choose_le_choose 2 hb
  split_ifs <;> omega

private theorem even_sq_sub_one {b : ℕ} (hb_odd : Odd b) : Even (b ^ 2 - 1) := by
  rcases hb_odd with ⟨kb, rfl⟩
  refine ⟨2 * kb ^ 2 + 2 * kb, ?_⟩
  rw [show (2 * kb + 1) ^ 2 = 4 * kb ^ 2 + 4 * kb + 1 by ring, Nat.add_sub_cancel]; ring

private abbrev G6Edge (t₁ t₂ b : ℕ) : Type :=
  (ZMod (2 * t₂ - 2 * t₁) × Fin (g6LoopCount t₁ t₂ b)) ⊕
    ((p : ZMod (2 * t₂ - 2 * t₁) × ZMod (2 * t₂ - 2 * t₁)) ×
      Fin (if p.1.val < p.2.val then g6PairMul t₁ t₂ b p.1 p.2 else 0))

private def g6Ends (t₁ t₂ b : ℕ) : G6Edge t₁ t₂ b → Sym2 (ZMod (2 * t₂ - 2 * t₁))
  | .inl (q, _) => s(q, q)
  | .inr ⟨p, _⟩ => s(p.1, p.2)

private def g6Graph (t₁ t₂ b : ℕ) : Graph (ZMod (2 * t₂ - 2 * t₁)) (G6Edge t₁ t₂ b) where
  vertexSet := Set.univ
  edgeSet := Set.univ
  IsLink e u v := g6Ends t₁ t₂ b e = s(u, v)
  isLink_symm _ _ := ⟨fun _ _ h ↦ h.trans Sym2.eq_swap⟩
  eq_or_eq_of_isLink_of_isLink _ _ _ _ _ h₁ h₂ := by
    rcases Sym2.eq_iff.mp (h₁.symm.trans h₂) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [Or.inl rfl, Or.inr rfl]
  edge_mem_iff_exists_isLink e := by
    simp only [Set.mem_univ, true_iff]
    exact Sym2.inductionOn (g6Ends t₁ t₂ b e) fun u v ↦ ⟨u, v, rfl⟩
  left_mem_of_isLink _ _ _ _ := Set.mem_univ _

private instance instFiniteEdgeSetG6Graph (t₁ t₂ b : ℕ) [NeZero (2 * t₂ - 2 * t₁)] :
    Finite E(g6Graph t₁ t₂ b) := by
  change Finite (Set.univ : Set (G6Edge t₁ t₂ b)); infer_instance

@[simp]
private theorem g6Graph_edgeSet (t₁ t₂ b : ℕ) : E(g6Graph t₁ t₂ b) = Set.univ := rfl

private theorem g6_inr_val_lt {t₁ t₂ b : ℕ} {p₁ p₂ : ZMod (2 * t₂ - 2 * t₁)}
    (i : Fin (if p₁.val < p₂.val then g6PairMul t₁ t₂ b p₁ p₂ else 0)) : p₁.val < p₂.val :=
  by_contra fun h ↦ Fin.elim0 (by rwa [ite_eq_right_iff.mpr fun hc ↦ (h hc).elim] at i)

private theorem g6Graph_ncard_loopSet (t₁ t₂ b : ℕ) (q : ZMod (2 * t₂ - 2 * t₁)) :
    ((g6Graph t₁ t₂ b).loopSet q).ncard = g6LoopCount t₁ t₂ b := by
  let f : Fin (g6LoopCount t₁ t₂ b) → G6Edge t₁ t₂ b := fun k ↦ .inl (q, k)
  have hf_inj : Function.Injective f := fun k₁ k₂ h ↦ (Prod.ext_iff.mp (Sum.inl.inj h)).2
  have hloop : (g6Graph t₁ t₂ b).loopSet q = Set.range f := by
    ext e; simp only [Graph.mem_loopSet, ← Graph.isLink_self_iff, Set.mem_range, f]
    cases e with
    | inl p =>
      change s(p.1, p.1) = s(q, q) ↔ _
      rw [Sym2.eq_iff]
      refine ⟨?_, fun ⟨k, hk⟩ ↦ by cases hk; exact Or.inl ⟨rfl, rfl⟩⟩
      rintro (⟨h1, _⟩ | ⟨h1, _⟩) <;> exact ⟨p.2, congrArg Sum.inl (Prod.ext h1.symm rfl)⟩
    | inr p =>
      rcases p with ⟨⟨p₁, p₂⟩, i⟩
      change s(p₁, p₂) = s(q, q) ↔ ∃ k, Sum.inl (q, k) = _
      simp only [reduceCtorEq, exists_false, iff_false, Sym2.eq_iff]
      have hlt : p₁.val < p₂.val := g6_inr_val_lt i
      rintro (⟨rfl, h2⟩ | ⟨rfl, h2⟩) <;> exact lt_irrefl p₁.val (h2 ▸ hlt)
  rw [hloop, Set.ncard_range_of_injective hf_inj, Nat.card_eq_fintype_card, Fintype.card_fin]

private theorem g6Graph_edgeMultiplicity_of_lt {t₁ t₂ b : ℕ}
    {q₁ q₂ : ZMod (2 * t₂ - 2 * t₁)} (hlt : q₁.val < q₂.val) :
    (g6Graph t₁ t₂ b).edgeMultiplicity q₁ q₂ = g6PairMul t₁ t₂ b q₁ q₂ := by
  let f : Fin (if q₁.val < q₂.val then g6PairMul t₁ t₂ b q₁ q₂ else 0) → G6Edge t₁ t₂ b :=
    fun i ↦ .inr ⟨(q₁, q₂), i⟩
  have hf_inj : Function.Injective f := fun _ _ h ↦ eq_of_heq (Sigma.mk.inj (Sum.inr.inj h)).2
  have hne : q₁ ≠ q₂ := fun h ↦ by subst h; exact lt_irrefl _ hlt
  have hlink : (g6Graph t₁ t₂ b).linkEdgeSet q₁ q₂ = Set.range f := by
    ext e; simp only [Graph.mem_linkEdgeSet_iff, Set.mem_range, f]
    cases e with
    | inl p =>
      change s(p.1, p.1) = s(q₁, q₂) ↔ ∃ i, _ = Sum.inl p
      simp only [Sym2.eq_iff, reduceCtorEq, exists_false, iff_false]
      rintro (⟨rfl, h2⟩ | ⟨rfl, h2⟩)
      · exact hne h2
      · exact hne h2.symm
    | inr p =>
      rcases p with ⟨⟨p₁, p₂⟩, i⟩
      change s(p₁, p₂) = s(q₁, q₂) ↔ _
      rw [Sym2.eq_iff]
      refine ⟨fun h ↦ ?_, fun ⟨j, hj⟩ ↦ ?_⟩
      · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨i, rfl⟩
        · exact (lt_asymm hlt (g6_inr_val_lt i)).elim
      · obtain ⟨hp, _⟩ := Sigma.mk.inj (Sum.inr.inj hj)
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj hp
        exact Or.inl ⟨rfl, rfl⟩
  rw [Graph.edgeMultiplicity_def, hlink, Set.ncard_range_of_injective hf_inj,
    Nat.card_eq_fintype_card, Fintype.card_fin, ite_eq_left_iff.mpr fun hc ↦ (hc hlt).elim]

private theorem g6Graph_edgeMultiplicity {t₁ t₂ b : ℕ} [NeZero (2 * t₂ - 2 * t₁)]
    {q₁ q₂ : ZMod (2 * t₂ - 2 * t₁)} (hq : q₁ ≠ q₂) :
    (g6Graph t₁ t₂ b).edgeMultiplicity q₁ q₂ = g6PairMul t₁ t₂ b q₁ q₂ := by
  rcases lt_or_gt_of_ne (fun h ↦ hq (ZMod.val_injective _ h)) with hlt | hgt
  · exact g6Graph_edgeMultiplicity_of_lt hlt
  · rw [Graph.edgeMultiplicity_symm, g6Graph_edgeMultiplicity_of_lt hgt, g6PairMul_symm]

private theorem g6Graph_degree {t₁ t₂ b : ℕ} (ht₁₂ : 2 * t₁ < t₂) (ht₂₁ : t₂ < 4 * t₁)
    (hb : 3 ≤ b) (hb_odd : Odd b) (q : ZMod (2 * t₂ - 2 * t₁)) :
    (g6Graph t₁ t₂ b).degree q = 2 * ((2 * t₁ + 1) * ((b ^ 2 - 1) / 2)) := by
  classical
  have hm : 4 ≤ 2 * t₂ - 2 * t₁ := (even_m_and_four_le ht₁₂ ht₂₁).2.1
  have : NeZero (2 * t₂ - 2 * t₁) := ⟨by omega⟩
  have hsum_deg : (g3Graph t₁ t₂ b).degree q + (g4Graph t₁ t₂ b).degree q +
      (g5Graph t₁ t₂).degree q + (g6Graph t₁ t₂ b).degree q =
      2 * b.choose 2 + (2 * t₂ - 2 * t₁ - 1) * b ^ 2 := by
    rw [finite_graph_degree_eq_two_mul_loop_add_sum (g3Graph t₁ t₂ b) q,
      finite_graph_degree_eq_two_mul_loop_add_sum (g4Graph t₁ t₂ b) q,
      finite_graph_degree_eq_two_mul_loop_add_sum (g5Graph t₁ t₂) q,
      finite_graph_degree_eq_two_mul_loop_add_sum (g6Graph t₁ t₂ b) q,
      g3Graph_ncard_loopSet ht₁₂ ht₂₁ hb hb_odd q, g4Graph_loopSet, g5Graph_loopSet,
      g6Graph_ncard_loopSet]
    have hloop_sum : (if Even (divQuotientA t₁ t₂ b) then 0 else 1) + g6LoopCount t₁ t₂ b =
        b.choose 2 := by
      have hle := loopCount_g3_le_choose_two hb (divQuotientA t₁ t₂ b)
      dsimp [g6LoopCount]; omega
    have hmult_sum : ∑ q' ∈ (Finset.univ : Finset (ZMod (2 * t₂ - 2 * t₁))).erase q,
        ((g3Graph t₁ t₂ b).edgeMultiplicity q q' + (g4Graph t₁ t₂ b).edgeMultiplicity q q' +
          (g5Graph t₁ t₂).edgeMultiplicity q q' + (g6Graph t₁ t₂ b).edgeMultiplicity q q') =
        (2 * t₂ - 2 * t₁ - 1) * b ^ 2 := by
      have hterm : ∀ q' ∈ (Finset.univ : Finset (ZMod (2 * t₂ - 2 * t₁))).erase q,
          (g3Graph t₁ t₂ b).edgeMultiplicity q q' + (g4Graph t₁ t₂ b).edgeMultiplicity q q' +
            (g5Graph t₁ t₂).edgeMultiplicity q q' + (g6Graph t₁ t₂ b).edgeMultiplicity q q' =
          b ^ 2 := by
        intro q' hq'
        have hne : q ≠ q' := (Finset.mem_erase.mp hq').1.symm
        have hle := g3_add_g4_add_g5_edgeMultiplicity_le ht₁₂ ht₂₁ hb hb_odd hne
        rw [g6Graph_edgeMultiplicity hne]; dsimp [g6PairMul]; omega
      rw [Finset.sum_congr rfl hterm, Finset.sum_const,
        Finset.card_erase_of_mem (Finset.mem_univ q), Finset.card_univ, ZMod.card, smul_eq_mul]
    simp only [Finset.sum_add_distrib] at hmult_sum
    simp only [Set.ncard_empty] at *
    omega
  have h2choose : 2 * b.choose 2 = b * (b - 1) := by
    rw [Nat.choose_two_right]
    rcases hb_odd with ⟨kb, rfl⟩
    have hev : Even ((2 * kb + 1) * (2 * kb + 1 - 1)) :=
      ⟨(2 * kb + 1) * kb, by rw [Nat.add_sub_cancel]; ring⟩
    exact Nat.mul_div_cancel' hev.two_dvd
  have hb2_ge : 1 ≤ b ^ 2 := by nlinarith
  have h2b2 : 2 * ((b ^ 2 - 1) / 2) = b ^ 2 - 1 :=
    Nat.mul_div_cancel' (even_sq_sub_one hb_odd).two_dvd
  rw [show 2 * ((2 * t₁ + 1) * ((b ^ 2 - 1) / 2)) = (2 * t₁ + 1) * (b ^ 2 - 1) by
    calc 2 * ((2 * t₁ + 1) * ((b ^ 2 - 1) / 2))
        = (2 * t₁ + 1) * (2 * ((b ^ 2 - 1) / 2)) := by ring
      _ = (2 * t₁ + 1) * (b ^ 2 - 1) := by rw [h2b2]]
  have hd3 := g3Graph_degree ht₁₂ ht₂₁ hb hb_odd q
  have hd4 := g4Graph_degree (b := b) ht₁₂ ht₂₁ q
  have hd5 := g5Graph_degree ht₁₂ ht₂₁ q
  have h2lam := two_mul_g4CycleCopies ht₁₂ ht₂₁ hb hb_odd
  obtain ⟨hdiv, hr_le⟩ := divalg_eq_and_lt (b := b) ht₁₂ ht₂₁
  have hm1 : 1 ≤ 2 * t₂ - 2 * t₁ := by omega
  have h2t : 2 * t₁ ≤ 2 * t₂ := by omega
  have hb1 : 1 ≤ b := by omega
  by_cases ha : Even (divQuotientA t₁ t₂ b)
  · have ha_le := (even_case_arith ht₁₂ ht₂₁ hb hb_odd ha).2.2.1
    simp only [ha, ↓reduceIte] at hd3 h2lam
    rw [hd3, hd4, hd5, h2choose, h2lam] at hsum_deg
    have hsub3 : 2 * t₂ - 2 * t₁ - divRemainderR t₁ t₂ b - 1 =
        (2 * t₂ - 2 * t₁ - 1) - divRemainderR t₁ t₂ b := by omega
    have hr1 : divRemainderR t₁ t₂ b ≤ 2 * t₂ - 2 * t₁ - 1 := by omega
    rw [hsub3] at hsum_deg
    zify [hm1, h2t, hr1, ha_le, hb1, hb2_ge] at hsum_deg hdiv ⊢
    linear_combination hsum_deg - hdiv
  · have ha_odd : Odd (divQuotientA t₁ t₂ b) := Nat.not_even_iff_odd.mp ha
    have ha_le := (odd_case_arith ht₁₂ ht₂₁ hb hb_odd ha_odd).2.2.1
    simp only [ha, ↓reduceIte] at hd3 h2lam
    rw [hd3, hd4, hd5, h2choose, h2lam] at hsum_deg
    have hsub3 : 2 * (2 * t₂ - 2 * t₁) - divRemainderR t₁ t₂ b - 2 =
        2 * (2 * t₂ - 2 * t₁ - 1) - divRemainderR t₁ t₂ b := by omega
    have hr2 : divRemainderR t₁ t₂ b ≤ 2 * (2 * t₂ - 2 * t₁ - 1) := by omega
    rw [hsub3] at hsum_deg
    zify [hm1, h2t, hr2, ha_le, hb1, hb2_ge] at hsum_deg hdiv ⊢
    linear_combination hsum_deg - hdiv

private theorem exists_g6Color {t₁ t₂ b : ℕ} (ht₁₂ : 2 * t₁ < t₂) (ht₂₁ : t₂ < 4 * t₁)
    (hb : 3 ≤ b) (hb_odd : Odd b) :
    ∃ c₆ : G6Edge t₁ t₂ b → Fin (2 * t₁ + 1) ⊕ ZMod (2 * t₂ - 2 * t₁),
      (∀ (k : Fin (2 * t₁ + 1)) (q : ZMod (2 * t₂ - 2 * t₁)),
        ((g6Graph t₁ t₂ b).edgeColorSubgraph c₆ (.inl k)).degree q = b ^ 2 - 1) ∧
      (∀ (p q : ZMod (2 * t₂ - 2 * t₁)),
        ((g6Graph t₁ t₂ b).edgeColorSubgraph c₆ (.inr p)).degree q = 0) := by
  classical
  have hm : 4 ≤ 2 * t₂ - 2 * t₁ := (even_m_and_four_le ht₁₂ ht₂₁).2.1
  have : NeZero (2 * t₂ - 2 * t₁) := ⟨by omega⟩
  let rhalf := (b ^ 2 - 1) / 2
  obtain ⟨E₀, _, hE₀_disj, hE₀_union, hE₀_fac⟩ := Graph.isKFactorable_iff.mp
    (exists_twoFactorization_regular (g6Graph t₁ t₂ b)
      (fun q _ ↦ g6Graph_degree ht₁₂ ht₂₁ hb hb_odd q))
  let Epart : Fin (2 * t₁ + 1) × Fin rhalf → Set (G6Edge t₁ t₂ b) := E₀ ∘ finProdFinEquiv
  have hE_disj : Pairwise (Disjoint on Epart) := fun _ _ hij ↦
    hE₀_disj (finProdFinEquiv.injective.ne hij)
  have hE_union : (⋃ idx, Epart idx) = E(g6Graph t₁ t₂ b) := by
    rw [← hE₀_union]; exact finProdFinEquiv.surjective.iUnion_comp E₀
  have hE_fac : ∀ idx, (g6Graph t₁ t₂ b).IsKFactor 2 ((g6Graph t₁ t₂ b).restrict (Epart idx)) :=
    fun idx ↦ hE₀_fac (finProdFinEquiv idx)
  have hex : ∀ e : G6Edge t₁ t₂ b, ∃ idx : Fin (2 * t₁ + 1) × Fin rhalf, e ∈ Epart idx :=
    fun e ↦ Set.mem_iUnion.mp (by rw [hE_union, g6Graph_edgeSet]; exact Set.mem_univ e)
  let idxOf : G6Edge t₁ t₂ b → Fin (2 * t₁ + 1) × Fin rhalf := fun e ↦ (hex e).choose
  have hidx_mem : ∀ e, e ∈ Epart (idxOf e) := fun e ↦ (hex e).choose_spec
  have hidx_eq : ∀ e idx, e ∈ Epart idx → idxOf e = idx := fun e idx he ↦ by_contra fun hne ↦
    Set.disjoint_left.mp (hE_disj hne) (hidx_mem e) he
  let c₆ : G6Edge t₁ t₂ b → Fin (2 * t₁ + 1) ⊕ ZMod (2 * t₂ - 2 * t₁) := fun e ↦ .inl (idxOf e).1
  refine ⟨c₆, fun k q ↦ ?_, fun p q ↦ ?_⟩
  · let Hk := (g6Graph t₁ t₂ b).edgeColorSubgraph c₆ (.inl k)
    let colR : G6Edge t₁ t₂ b → Fin rhalf := fun e ↦ (idxOf e).2
    rw [degree_eq_sum_edgeColorSubgraph Hk colR q]
    have hsub : ∀ r : Fin rhalf,
        Hk.edgeColorSubgraph colR r = (g6Graph t₁ t₂ b).restrict (Epart (k, r)) := by
      intro r
      have hsub_fac := hE_fac (k, r)
      have hspan : (g6Graph t₁ t₂ b).restrict (Epart (k, r)) ≤s g6Graph t₁ t₂ b :=
        (Graph.isKFactor_iff.mp hsub_fac).1
      apply Graph.ext (by simp [Hk])
      intro e u v
      have hEsub : E((g6Graph t₁ t₂ b).restrict (Epart (k, r))) = Epart (k, r) := by
        rw [Graph.edgeSet_restrict, g6Graph_edgeSet, Set.univ_inter]
      rw [Graph.edgeColorSubgraph_isLink, Graph.edgeColorSubgraph_isLink, hspan.le.isLink_iff',
        hEsub]
      refine ⟨fun ⟨⟨hlink, hc⟩, hr⟩ ↦ ⟨hlink, ?_⟩, fun ⟨hlink, heF⟩ ↦ ?_⟩
      · have hidx : idxOf e = (k, r) := Prod.ext (Sum.inl.inj hc) hr
        rw [← hidx]; exact hidx_mem e
      · have hidx := hidx_eq e (k, r) heF
        exact ⟨⟨hlink, by simp [c₆, hidx]⟩, by simp [colR, hidx]⟩
    simp_rw [hsub]
    have hdeg2 : ∀ r : Fin rhalf, ((g6Graph t₁ t₂ b).restrict (Epart (k, r))).degree q = 2 :=
      fun r ↦ (Graph.isKFactor_iff_degree.mp (hE_fac (k, r))).2 ⟨q, Set.mem_univ q⟩
    rw [Finset.sum_congr rfl fun r _ ↦ hdeg2 r, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul, mul_comm rhalf 2]
    exact Nat.mul_div_cancel' (even_sq_sub_one hb_odd).two_dvd
  · let Hp := (g6Graph t₁ t₂ b).edgeColorSubgraph c₆ (.inr p)
    have hemp : Hp.incidenceSet q = ∅ := by ext e; simp [Hp, c₆]
    have hloop : Hp.loopSet q = ∅ := by ext e; simp [Hp, c₆]
    rw [Hp.degree_eq_ncard_add_ncard (hemp ▸ Set.finite_empty), hemp, hloop, Set.ncard_empty]

/-! ### Full Amalgamation Multigraph `G'` and Detachment Embedding Theorem -/

private abbrev FullAmalgEdge (t₁ t₂ b : ℕ) : Type :=
  G1Edge (2 * t₁ * b + 1) ⊕
    (ZMod (2 * t₂ - 2 * t₁) × Fin (2 * t₁ * b + 1) × Fin b) ⊕
    G3Edge t₁ t₂ b ⊕ G4Edge t₁ t₂ b ⊕ G5Edge t₁ t₂ ⊕ G6Edge t₁ t₂ b

private noncomputable def fullAmalgGraph (t₁ t₂ b : ℕ) :
    Graph (Fin (2 * t₁ * b + 1) ⊕ ZMod (2 * t₂ - 2 * t₁)) (FullAmalgEdge t₁ t₂ b) :=
  sumGraph (g1LiftedGraph (2 * t₁ * b + 1) (2 * t₂ - 2 * t₁))
    (sumGraph (g2Graph (2 * t₁ * b + 1) (2 * t₂ - 2 * t₁) b)
      (sumGraph (liftInrGraph (g3Graph t₁ t₂ b))
        (sumGraph (liftInrGraph (g4Graph t₁ t₂ b))
          (sumGraph (liftInrGraph (g5Graph t₁ t₂)) (liftInrGraph (g6Graph t₁ t₂ b))))))

private instance instFiniteEdgeSetFullAmalgGraph (t₁ t₂ b : ℕ) [NeZero (2 * t₂ - 2 * t₁)] :
    Finite E(fullAmalgGraph t₁ t₂ b) := by
  dsimp [fullAmalgGraph]; infer_instance

private def fullAmalgColor {t₁ t₂ b : ℕ}
    (W₁ : SimpleGraph.TopEdgeLabeling (Fin (2 * t₁ * b + 1)) (Fin (2 * t₁ + 1)))
    (c₆ : G6Edge t₁ t₂ b → Fin (2 * t₁ + 1) ⊕ ZMod (2 * t₂ - 2 * t₁)) :
    FullAmalgEdge t₁ t₂ b → Fin (2 * t₁ + 1) ⊕ ZMod (2 * t₂ - 2 * t₁) :=
  Sum.elim (g1Color W₁)
    (Sum.elim (g2Color (2 * t₁ * b + 1) (2 * t₁ + 1) (2 * t₂ - 2 * t₁) b)
      (Sum.elim (g3Color t₁ t₂ b)
        (Sum.elim (g4Color t₁ t₂ b) (Sum.elim (g5Color t₁ t₂) c₆))))

private theorem fullAmalgGraph_vertexSet (t₁ t₂ b : ℕ) :
    V(fullAmalgGraph t₁ t₂ b) = Set.univ :=
  Set.univ_union _

private theorem fullAmalgGraph_loopSet_inl {t₁ t₂ b : ℕ} (ht₁₂ : 2 * t₁ < t₂)
    (ht₂₁ : t₂ < 4 * t₁) (i : Fin (2 * t₁ * b + 1)) :
    (fullAmalgGraph t₁ t₂ b).loopSet (.inl i) = ∅ := by
  have hm : 4 ≤ 2 * t₂ - 2 * t₁ := (even_m_and_four_le ht₁₂ ht₂₁).2.1
  have : NeZero (2 * t₂ - 2 * t₁) := ⟨by omega⟩
  rw [← Set.ncard_eq_zero (Set.toFinite _)]
  simp only [fullAmalgGraph, sumGraph_ncard_loopSet, g1LiftedGraph_loopSet,
    g2Graph_loopSet, liftInrGraph_loopSet_inl, Set.ncard_empty]

private theorem fullAmalgGraph_ncard_loopSet_inr {t₁ t₂ b : ℕ} (ht₁₂ : 2 * t₁ < t₂)
    (ht₂₁ : t₂ < 4 * t₁) (hb : 3 ≤ b) (hb_odd : Odd b) (q : ZMod (2 * t₂ - 2 * t₁)) :
    ((fullAmalgGraph t₁ t₂ b).loopSet (.inr q)).ncard = b.choose 2 := by
  have hm : 4 ≤ 2 * t₂ - 2 * t₁ := (even_m_and_four_le ht₁₂ ht₂₁).2.1
  have : NeZero (2 * t₂ - 2 * t₁) := ⟨by omega⟩
  simp only [fullAmalgGraph, sumGraph_ncard_loopSet, g1LiftedGraph_loopSet,
    g2Graph_loopSet, liftInrGraph_loopSet_inr, g4Graph_loopSet, g5Graph_loopSet, Set.ncard_empty,
    zero_add, g3Graph_ncard_loopSet ht₁₂ ht₂₁ hb hb_odd q, g6Graph_ncard_loopSet]
  have hle := loopCount_g3_le_choose_two hb (divQuotientA t₁ t₂ b)
  dsimp [g6LoopCount]; omega

private theorem fullAmalgGraph_edgeMultiplicity_diff {t₁ t₂ b : ℕ} (ht₁₂ : 2 * t₁ < t₂)
    (ht₂₁ : t₂ < 4 * t₁) (hb : 3 ≤ b) (hb_odd : Odd b)
    {w z : Fin (2 * t₁ * b + 1) ⊕ ZMod (2 * t₂ - 2 * t₁)} (hwz : w ≠ z) :
    (fullAmalgGraph t₁ t₂ b).edgeMultiplicity w z =
      Sum.elim (fun _ ↦ 1) (fun _ ↦ b) w * Sum.elim (fun _ ↦ 1) (fun _ ↦ b) z := by
  have hm : 4 ≤ 2 * t₂ - 2 * t₁ := (even_m_and_four_le ht₁₂ ht₂₁).2.1
  have : NeZero (2 * t₂ - 2 * t₁) := ⟨by omega⟩
  cases w with
  | inl i₁ => cases z with
    | inl i₂ =>
      simp [fullAmalgGraph, sumGraph_edgeMultiplicity,
        g1LiftedGraph_edgeMultiplicity_inl_inl _ _ (fun h ↦ hwz (congrArg Sum.inl h))]
    | inr q => simp [fullAmalgGraph, sumGraph_edgeMultiplicity]
  | inr q₁ => cases z with
    | inl i₂ => simp [fullAmalgGraph, sumGraph_edgeMultiplicity]
    | inr q₂ =>
      have hq : q₁ ≠ q₂ := fun h ↦ hwz (congrArg Sum.inr h)
      have hle := g3_add_g4_add_g5_edgeMultiplicity_le ht₁₂ ht₂₁ hb hb_odd hq
      simp only [fullAmalgGraph, sumGraph_edgeMultiplicity,
        g1LiftedGraph_edgeMultiplicity_inr_left, g2Graph_edgeMultiplicity_inr_inr,
        liftInrGraph_edgeMultiplicity_inr_inr, zero_add, Sum.elim_inr]
      rw [g6Graph_edgeMultiplicity hq]; dsimp [g6PairMul]
      have hsq : b * b = b ^ 2 := by ring
      omega

private theorem fullAmalgGraph_colorDegree_inl {t₁ t₂ b : ℕ} (ht₁₂ : 2 * t₁ < t₂)
    (ht₂₁ : t₂ < 4 * t₁)
    {W₁ : SimpleGraph.TopEdgeLabeling (Fin (2 * t₁ * b + 1)) (Fin (2 * t₁ + 1))}
    (hW₁ : IsEquitableSPEdgeColoring ⊤ (2 * t₁ + 1) (2 * t₁) W₁)
    (c₆ : G6Edge t₁ t₂ b → Fin (2 * t₁ + 1) ⊕ ZMod (2 * t₂ - 2 * t₁))
    (i : Fin (2 * t₁ * b + 1)) (k : Fin (2 * t₁ + 1) ⊕ ZMod (2 * t₂ - 2 * t₁)) :
    ((fullAmalgGraph t₁ t₂ b).edgeColorSubgraph (fullAmalgColor W₁ c₆) k).degree (.inl i) =
      if k = .inl (missingColorOf hW₁ i) then 0 else b := by
  have hm : 4 ≤ 2 * t₂ - 2 * t₁ := (even_m_and_four_le ht₁₂ ht₂₁).2.1
  have : NeZero (2 * t₂ - 2 * t₁) := ⟨by omega⟩
  simp only [fullAmalgGraph, fullAmalgColor, sumGraph_degree_edgeColorSubgraph,
    liftInrGraph_degree_edgeColorSubgraph_inl, add_zero]
  cases k with
  | inl c =>
    rw [g1LiftedGraph_colorDegree_inl_inl, g2Graph_colorDegree_inl, add_zero]
    by_cases hc : c = missingColorOf hW₁ i
    · subst hc; rw [ite_eq_left_iff.mpr fun h ↦ (h rfl).elim, colorIncidence_missingColorOf]
    · have hne : (.inl c : Fin (2 * t₁ + 1) ⊕ ZMod (2 * t₂ - 2 * t₁)) ≠
          .inl (missingColorOf hW₁ i) := fun h ↦ hc (Sum.inl.inj h)
      rw [ite_eq_right_iff.mpr fun h ↦ (hne h).elim]
      exact colorIncidence_eq_b_of_isEquitableSPEdgeColoring (by simp) hW₁ i
        ((mem_incidentColorSet_iff_ne_missingColorOf hW₁ i c).mpr hc)
  | inr p => rw [g1LiftedGraph_colorDegree_inr, g2Graph_colorDegree_inr_inl, zero_add]; rfl

private theorem fullAmalgGraph_colorDegree_inr {t₁ t₂ b : ℕ} (ht₁₂ : 2 * t₁ < t₂)
    (ht₂₁ : t₂ < 4 * t₁) (hb : 3 ≤ b) (hb_odd : Odd b)
    (W₁ : SimpleGraph.TopEdgeLabeling (Fin (2 * t₁ * b + 1)) (Fin (2 * t₁ + 1)))
    (c₆ : G6Edge t₁ t₂ b → Fin (2 * t₁ + 1) ⊕ ZMod (2 * t₂ - 2 * t₁))
    (hc₆_inl : ∀ (k : Fin (2 * t₁ + 1)) (q : ZMod (2 * t₂ - 2 * t₁)),
      ((g6Graph t₁ t₂ b).edgeColorSubgraph c₆ (.inl k)).degree q = b ^ 2 - 1)
    (hc₆_inr : ∀ (p q : ZMod (2 * t₂ - 2 * t₁)),
      ((g6Graph t₁ t₂ b).edgeColorSubgraph c₆ (.inr p)).degree q = 0)
    (q : ZMod (2 * t₂ - 2 * t₁)) (k : Fin (2 * t₁ + 1) ⊕ ZMod (2 * t₂ - 2 * t₁)) :
    ((fullAmalgGraph t₁ t₂ b).edgeColorSubgraph (fullAmalgColor W₁ c₆) k).degree (.inr q) =
      if k = .inr q then 0 else b ^ 2 := by
  have hm : 4 ≤ 2 * t₂ - 2 * t₁ := (even_m_and_four_le ht₁₂ ht₂₁).2.1
  have : NeZero (2 * t₂ - 2 * t₁) := ⟨by omega⟩
  simp only [fullAmalgGraph, fullAmalgColor, sumGraph_degree_edgeColorSubgraph,
    liftInrGraph_degree_edgeColorSubgraph_inr]
  cases k with
  | inl c =>
    rw [g1LiftedGraph_colorDegree_inl_inr, g2Graph_colorDegree_inl, g3Graph_colorDegree_inl,
      g4Graph_colorDegree_inl, g5Graph_colorDegree_inl ht₁₂ ht₂₁, hc₆_inl c q]
    have hb2 : 1 ≤ b ^ 2 := by nlinarith
    simp only [reduceCtorEq, ↓reduceIte]; omega
  | inr p =>
    rw [g1LiftedGraph_colorDegree_inr, g5Graph_colorDegree_inr, hc₆_inr p q, zero_add, add_zero,
      add_zero, ← add_assoc, g2_add_g3_add_g4_colorDegree_inr ht₁₂ ht₂₁ hb hb_odd p q]
    by_cases hqp : q = p
    · subst hqp; simp
    · have hne : (.inr p : Fin (2 * t₁ + 1) ⊕ ZMod (2 * t₂ - 2 * t₁)) ≠ .inr q :=
        fun h ↦ hqp (Sum.inr.inj h).symm
      rw [ite_eq_right_iff.mpr fun h ↦ (hqp h).elim, ite_eq_right_iff.mpr fun h ↦ (hne h).elim]

private def newColorPhi (n₁ m b n₂ : ℕ) (u : Fin n₂) : Fin n₁ ⊕ ZMod m :=
  if hu : u.1 < n₁ then .inl ⟨u.1, hu⟩ else .inr (((u.1 - n₁) / b : ℕ) : ZMod m)

private theorem newColorPhi_preimage_inl {n₁ m b n₂ : ℕ} (hn : n₁ ≤ n₂) (i : Fin n₁) :
    (newColorPhi n₁ m b n₂ ⁻¹' {.inl i}).ncard = 1 := by
  have hpre : newColorPhi n₁ m b n₂ ⁻¹' {.inl i} = {Fin.castLE hn i} := by
    ext u; simp only [Set.mem_preimage, Set.mem_singleton_iff, newColorPhi]
    split_ifs with hu
    · simp [Fin.ext_iff]
    · simp only [false_iff, Fin.ext_iff, Fin.val_castLE]; exact fun h ↦ hu (h ▸ i.2)
  rw [hpre, Set.ncard_singleton]

private theorem newColorPhi_preimage_inr {n₁ m b n₂ : ℕ} (hm : 0 < m) (hb : 0 < b)
    (hn : n₂ = n₁ + m * b) (q : ZMod m) :
    (newColorPhi n₁ m b n₂ ⁻¹' {.inr q}).ncard = b := by
  have : NeZero m := ⟨by omega⟩
  let f : Fin b → Fin n₂ := fun r ↦ ⟨n₁ + q.val * b + r.1, by
    have hmul : (q.val + 1) * b ≤ m * b := Nat.mul_le_mul_right b q.val_lt
    have hexp : (q.val + 1) * b = q.val * b + b := Nat.add_one_mul q.val b
    omega⟩
  have hpre : newColorPhi n₁ m b n₂ ⁻¹' {.inr q} = Set.range f := by
    ext u; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_range, newColorPhi]
    constructor
    · intro h
      by_cases hu : u.1 < n₁
      · simp [hu] at h
      · rw [dite_eq_right_iff.mpr fun hc ↦ (hu hc).elim] at h
        have hq_eq : (((u.1 - n₁) / b : ℕ) : ZMod m) = q := Sum.inr.inj h
        have hdiv_lt : (u.1 - n₁) / b < m := (Nat.div_lt_iff_lt_mul hb).mpr (by omega)
        have hq_val : (u.1 - n₁) / b = q.val :=
          natCast_zmod_inj_of_lt hdiv_lt q.val_lt (hq_eq.trans (ZMod.natCast_zmod_val q).symm)
        refine ⟨⟨(u.1 - n₁) % b, Nat.mod_lt _ hb⟩, Fin.ext ?_⟩
        change n₁ + q.val * b + (u.1 - n₁) % b = u.1
        have hdm := Nat.div_add_mod (u.1 - n₁) b
        have hcomm : b * ((u.1 - n₁) / b) = ((u.1 - n₁) / b) * b := mul_comm _ _
        have hmul : q.val * b = ((u.1 - n₁) / b) * b := congrArg (· * b) hq_val.symm
        omega
    · rintro ⟨r, hr⟩; rw [← hr]
      have hge : ¬ n₁ + q.val * b + r.1 < n₁ := by omega
      rw [dite_eq_right_iff.mpr fun h ↦ (hge h).elim]; congr 1
      have hsub : n₁ + q.val * b + r.1 - n₁ = r.1 + q.val * b := by omega
      rw [hsub, Nat.add_mul_div_right _ _ hb, Nat.div_eq_of_lt r.2, zero_add,
        ZMod.natCast_zmod_val]
  have hinj : Function.Injective f := fun r₁ r₂ h ↦ by
    have hv := congrArg Fin.val h; dsimp [f] at hv; exact Fin.ext (by omega)
  rw [hpre, Set.ncard_range_of_injective hinj, Nat.card_eq_fintype_card, Fintype.card_fin]

private def sumEquivFin (s₁ m s₂ : ℕ) [NeZero m] (hs : s₁ + m = s₂) :
    Fin s₁ ⊕ ZMod m ≃ Fin s₂ :=
  ((Equiv.sumCongr (Equiv.refl (Fin s₁)) (ZMod.finEquiv m).toEquiv.symm).trans
    finSumFinEquiv).trans (Fin.castOrderIso hs).toEquiv

private theorem sumEquivFin_inl (s₁ m s₂ : ℕ) [NeZero m] (hs : s₁ + m = s₂) (k : Fin s₁) :
    sumEquivFin s₁ m s₂ hs (.inl k) = Fin.castLE (by omega) k := by
  ext; simp [sumEquivFin]

/-- New-color amalgamation theorem (`2t₁ < t₂ < 4t₁`, odd `b ≥ 3`): every equitable
`(2t₁ + 1, 2t₁)`-edge-coloring of `K_{2t₁b + 1}` embeds into an equitable
`(2t₂ + 1, 2t₂)`-edge-coloring of `K_{2t₂b + 1}`. -/
theorem canEmbed_of_two_mul_lt_lt_four_mul_ge_three {t₁ t₂ b : ℕ}
    (ht₁ : 1 ≤ t₁) (ht₁₂ : 2 * t₁ < t₂) (ht₂₁ : t₂ < 4 * t₁)
    (hb : 3 ≤ b) (hb_odd : Odd b)
    {W₁ : SimpleGraph.TopEdgeLabeling (Fin (2 * t₁ * b + 1)) (Fin (2 * t₁ + 1))}
    (hW₁ : IsEquitableSPEdgeColoring ⊤ (2 * t₁ + 1) (2 * t₁) W₁) :
    CanEmbedTopEquitable (2 * t₂ * b + 1) (2 * t₂ + 1) (2 * t₂) W₁ := by
  classical
  let n₁ := 2 * t₁ * b + 1; let s₁ := 2 * t₁ + 1; let m := 2 * t₂ - 2 * t₁
  let n₂ := 2 * t₂ * b + 1; let s₂ := 2 * t₂ + 1
  have hm : 4 ≤ m := (even_m_and_four_le ht₁₂ ht₂₁).2.1
  have : NeZero m := ⟨by omega⟩
  have hn_eq : n₂ = n₁ + m * b := by
    dsimp [n₂, n₁, m]; zify [show 2 * t₁ ≤ 2 * t₂ by omega]; ring
  have hs_eq : s₁ + m = s₂ := by dsimp [s₁, m, s₂]; omega
  have hn_lt : n₁ < n₂ := by nlinarith
  have hs_le : s₁ ≤ s₂ := by omega
  have ht₂_pos : 1 ≤ t₂ := by have := ht₁; omega
  obtain ⟨c₆, hc₆_inl, hc₆_inr⟩ := exists_g6Color ht₁₂ ht₂₁ hb hb_odd
  let G' := fullAmalgGraph t₁ t₂ b; let c' := fullAmalgColor W₁ c₆
  let φ := newColorPhi n₁ m b n₂; let η : Fin n₁ ⊕ ZMod m → ℕ := Sum.elim (fun _ ↦ 1) (fun _ ↦ b)
  obtain ⟨W, hdeg, hlink⟩ := Graph.exists_topEdgeLabeling_of_amalgamation G' c' φ η
    (fun _ ↦ fullAmalgGraph_vertexSet t₁ t₂ b ▸ Set.mem_univ _)
    (fun w _ ↦ by cases w <;> simp [η]; omega)
    (fun w _ hη ↦ by
      cases w with
      | inl i => exact fullAmalgGraph_loopSet_inl ht₁₂ ht₂₁ i
      | inr q => simp [η] at hη; omega)
    (fun w _ ↦ by
      cases w with
      | inl i => exact newColorPhi_preimage_inl hn_lt.le i
      | inr q => exact newColorPhi_preimage_inr (by omega) (by omega) hn_eq q)
    (fun w _ hη ↦ by
      cases w with
      | inl i => simp [η] at hη
      | inr q => exact fullAmalgGraph_ncard_loopSet_inr ht₁₂ ht₂₁ hb hb_odd q)
    (fun w _ z _ hwz ↦ fullAmalgGraph_edgeMultiplicity_diff ht₁₂ ht₂₁ hb hb_odd hwz)
  have hW_eq : IsEquitableSPEdgeColoring (⊤ : SimpleGraph (Fin n₂)) s₂ (2 * t₂) W := by
    refine isEquitableSPEdgeColoring_top_of_missing_one_const (t := t₂) (b := b) ht₂_pos
      (by omega) hb_odd (by simp [n₂]) ?_ W fun u ↦ ?_
    · rw [Fintype.card_sum, Fintype.card_fin, ZMod.card]; exact hs_eq
    · cases hφ : φ u with
      | inl i =>
        refine ⟨.inl (missingColorOf hW₁ i), ?_, fun k hk ↦ ?_⟩
        · have happ := hdeg u (.inl (missingColorOf hW₁ i))
          rw [← colorIncidence_def, hφ, fullAmalgGraph_colorDegree_inl ht₁₂ ht₂₁ hW₁] at happ
          simp only [↓reduceIte, η, Sum.elim_inl] at happ
          exact (Graph.approxDiv_zero_left Nat.one_pos).mp happ
        · have happ := hdeg u k
          rw [← colorIncidence_def, hφ, fullAmalgGraph_colorDegree_inl ht₁₂ ht₂₁ hW₁,
            ite_eq_right_iff.mpr fun h ↦ (hk h).elim] at happ
          simp only [η, Sum.elim_inl] at happ
          exact (Graph.approxDiv_iff_eq_of_mul (q := b) Nat.one_pos).mp (by simpa using happ)
      | inr q =>
        refine ⟨.inr q, ?_, fun k hk ↦ ?_⟩
        · have happ := hdeg u (.inr q)
          rw [← colorIncidence_def, hφ,
            fullAmalgGraph_colorDegree_inr ht₁₂ ht₂₁ hb hb_odd W₁ c₆ hc₆_inl hc₆_inr] at happ
          simp only [↓reduceIte, η, Sum.elim_inr] at happ
          exact (Graph.approxDiv_zero_left (by omega)).mp happ
        · have happ := hdeg u k
          rw [← colorIncidence_def, hφ,
            fullAmalgGraph_colorDegree_inr ht₁₂ ht₂₁ hb hb_odd W₁ c₆ hc₆_inl hc₆_inr,
            ite_eq_right_iff.mpr fun h ↦ (hk h).elim] at happ
          have hsq : b ^ 2 = b * b := by ring
          simp only [η, Sum.elim_inr] at happ; rw [hsq] at happ
          exact (Graph.approxDiv_iff_eq_of_mul (q := b) (by omega)).mp happ
  let eCol := sumEquivFin s₁ m s₂ hs_eq
  refine (canEmbedTopEquitable_iff_exists_extending hn_lt hs_le W₁).mpr ⟨W.compRight eCol, ?_, ?_⟩
  · exact (isEquitableSPEdgeColoring_compRight_equiv_iff W eCol).mpr hW_eq
  · intro i j hij
    let u := Fin.castLE hn_lt.le i; let v := Fin.castLE hn_lt.le j
    have hφu : φ u = .inl i := by simp [φ, newColorPhi, u, i.2]
    have hφv : φ v = .inl j := by simp [φ, newColorPhi, v, j.2]
    let e₁ : G1Edge n₁ := ⟨s(i, j), Sym2.mk_isDiag_iff.not.mpr hij⟩
    have he : G'.IsLink (.inl e₁) (φ u) (φ v) := by
      rw [hφu, hφv]; exact ⟨i, j, rfl, rfl, rfl⟩
    have huv : u ≠ v := by simpa [u, v] using hij
    have hget := hlink u v huv (.inl e₁) (by rw [hφu]; rfl) (by rw [hφv]; rfl) he
    have hc_eq : c' (.inl e₁) = .inl (W₁.get i j hij) := by
      simp only [c', fullAmalgColor, Sum.elim_inl, g1Color, e₁]; rw [W₁.get_eq i j hij]
    rw [hc_eq] at hget
    change eCol (W.get u v huv) = Fin.castLE hs_le (W₁.get i j hij)
    rw [hget]
    exact sumEquivFin_inl s₁ m s₂ hs_eq _

end Papers.arxiv_2610_07546
