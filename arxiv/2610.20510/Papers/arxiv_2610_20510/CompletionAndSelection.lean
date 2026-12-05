/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rajat Adak, "Claw-Free and Line Graph Edge
   Deletion on Block Graphs", arXiv:2610.20510 (v1), https://arxiv.org/abs/2610.20510. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_20510.Defs
public import Papers.arxiv_2610_20510.BlockVertexForest
public import PaperLib.Combinatorics.FailedZeroForcing.Products

/-!
# Completion of Claw-Free and Star-Free Solutions, Root-Forest Construction, and Selection Duality
Formalizes Sections 3, 4, 7, and 8 of Rajat Adak, *"Claw-Free and Line Graph Edge Deletion on Block
Graphs"*, `arXiv:2610.20510v1`: edge counts and attainment of $\OPT_r(G)$, Lemma 2, Lemma 3,
Proposition 1, Corollary 1, Theorem 2, and the Section 7 wheel graph $W_6$ separation.
-/
@[expose] public section
namespace Papers.arxiv_2610_20510
open SimpleGraph Set Finset
open scoped BigOperators
universe u
variable {V : Type u}
/-! ### 1. Edge Count of the Completed Selection Graph $J_S$ and Attainment of $\OPT_r(G)$ -/
/-- Distinct vertices `u ≠ v` in `S B₁ ∩ S B₂` (`S B_i ⊆ B_i`) force `B₁ = B₂` (Section 4). -/
theorem eq_of_mem_selection_of_ne [Fintype V] {G : SimpleGraph V} {S : Finset V → Finset V}
    (hsub : ∀ B ∈ blocksFinset G, S B ⊆ B) {B₁ B₂ : Finset V} (hB₁ : B₁ ∈ blocksFinset G)
    (hB₂ : B₂ ∈ blocksFinset G) {u v : V} (hne : u ≠ v) (hu₁ : u ∈ S B₁) (hv₁ : v ∈ S B₁)
    (hu₂ : u ∈ S B₂) (hv₂ : v ∈ S B₂) : B₁ = B₂ := by
  classical
  by_contra hBC
  have hle := card_inter_le_one_of_mem_blocksFinset_of_ne hB₁ hB₂ hBC
  have huv : ({u, v} : Finset V) ⊆ B₁ ∩ B₂ := fun x hx ↦ by
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact Finset.mem_inter.mpr ⟨hsub B₁ hB₁ hu₁, hsub B₂ hB₂ hu₂⟩
    · rw [Finset.mem_singleton.mp hx]; exact Finset.mem_inter.mpr ⟨hsub B₁ hB₁ hv₁, hsub B₂ hB₂ hv₂⟩
  have hcard := Finset.card_le_card huv; rw [Finset.card_pair hne] at hcard; omega
private noncomputable def cliquePairs [Fintype V] (A : Finset V) : Finset (Sym2 V) := by
  classical exact Finset.univ.filter (fun e : Sym2 V ↦ ¬ e.IsDiag ∧ ∀ x ∈ e, x ∈ A)
private theorem mem_cliquePairs_iff [Fintype V] {A : Finset V} {e : Sym2 V} :
    e ∈ cliquePairs A ↔ ¬ e.IsDiag ∧ ∀ x ∈ e, x ∈ A := by classical simp [cliquePairs]
private theorem card_cliquePairs [Fintype V] (A : Finset V) :
    (cliquePairs A).card = A.card.choose 2 := by
  classical
  rw [← Finset.card_powersetCard 2 A]
  refine Finset.card_bij (fun e _ ↦ A.filter (fun x ↦ x ∈ e)) ?_ ?_ ?_
  · intro e he; rw [mem_cliquePairs_iff] at he
    induction e using Sym2.ind with | h u v =>
      have hne : u ≠ v := by simpa [Sym2.mk_isDiag_iff] using he.1
      have hu : u ∈ A := he.2 u (Sym2.mem_mk_left u v)
      have hv : v ∈ A := he.2 v (Sym2.mem_mk_right u v)
      have hfilter : A.filter (fun x ↦ x ∈ s(u, v)) = {u, v} := by
        ext x; simp only [Finset.mem_filter, Sym2.mem_iff, Finset.mem_insert, Finset.mem_singleton]
        exact ⟨fun h ↦ h.2, fun h ↦ by rcases h with rfl | rfl <;> exact ⟨by assumption, by simp⟩⟩
      rw [Finset.mem_powersetCard, hfilter, Finset.card_pair hne]
      refine ⟨fun x hx ↦ ?_, rfl⟩
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact hu
      · exact Finset.mem_singleton.mp hx ▸ hv
  · intro e₁ he₁ e₂ he₂ h_eq; rw [mem_cliquePairs_iff] at he₁ he₂; ext x
    have hx : x ∈ A.filter (fun y ↦ y ∈ e₁) ↔ x ∈ A.filter (fun y ↦ y ∈ e₂) := by rw [h_eq]
    simp only [Finset.mem_filter] at hx
    exact ⟨fun h1 ↦ (hx.mp ⟨he₁.2 x h1, h1⟩).2, fun h2 ↦ (hx.mpr ⟨he₂.2 x h2, h2⟩).2⟩
  · intro t ht; rw [Finset.mem_powersetCard] at ht
    obtain ⟨u, v, hne, rfl⟩ := Finset.card_eq_two.mp ht.2
    have hu : u ∈ A := ht.1 (by simp); have hv : v ∈ A := ht.1 (by simp)
    refine ⟨s(u, v), mem_cliquePairs_iff.mpr ⟨by simpa [Sym2.mk_isDiag_iff] using hne, ?_⟩, ?_⟩
    · intro x hx; rcases Sym2.mem_iff.mp hx with rfl | rfl <;> assumption
    · ext x; simp only [Finset.mem_filter, Sym2.mem_iff, Finset.mem_insert, Finset.mem_singleton]
      exact ⟨fun h ↦ h.2, fun h ↦ by rcases h with rfl | rfl <;> exact ⟨by assumption, by simp⟩⟩
/-- For any `S` with `S B ⊆ B` on `B ∈ blocksFinset G`, `|E(J_S)| = selectionEdges G S`. -/
theorem card_edgeFinset_selectionGraph [Fintype V] {G : SimpleGraph V} {S : Finset V → Finset V}
    (hsub : ∀ B ∈ blocksFinset G, S B ⊆ B) :
    (selectionGraph G S).edgeFinset.card = selectionEdges G S := by
  classical
  have hedge : (selectionGraph G S).edgeFinset =
      (blocksFinset G).biUnion (fun B ↦ cliquePairs (S B)) := by
    ext e; induction e using Sym2.ind with | h u v =>
      simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, selectionGraph_adj,
        Finset.mem_biUnion, mem_cliquePairs_iff, Sym2.mk_isDiag_iff]
      refine ⟨fun ⟨hne, B, hB, hu, hv⟩ ↦ ⟨B, hB, hne, fun x hx ↦ ?_⟩,
        fun ⟨B, hB, hne, hall⟩ ↦ ⟨hne, B, hB, hall u (Sym2.mem_mk_left u v),
          hall v (Sym2.mem_mk_right u v)⟩⟩
      rcases Sym2.mem_iff.mp hx with rfl | rfl <;> assumption
  rw [hedge, Finset.card_biUnion, selectionEdges_def]
  · exact Finset.sum_congr rfl (fun B _ ↦ card_cliquePairs (S B))
  · intro B₁ hB₁ B₂ hB₂ hne; rw [Function.onFun, Finset.disjoint_left]; intro e he₁ he₂
    rw [mem_cliquePairs_iff] at he₁ he₂
    induction e using Sym2.ind with | h u v =>
      have huv : u ≠ v := by simpa [Sym2.mk_isDiag_iff] using he₁.1
      exact hne (eq_of_mem_selection_of_ne hsub hB₁ hB₂ huv
        (he₁.2 u (Sym2.mem_mk_left u v)) (he₁.2 v (Sym2.mem_mk_right u v))
        (he₂.2 u (Sym2.mem_mk_left u v)) (he₂.2 v (Sym2.mem_mk_right u v)))
/-- On a block graph `G`, selecting every full block `B` recovers `G` itself. -/
theorem selectionGraph_id_eq_self [Fintype V] {G : SimpleGraph V} (hG : G.IsBlockGraph) :
    selectionGraph G id = G := by
  refine le_antisymm (selectionGraph_le hG (fun _ _ ↦ Finset.Subset.rfl)) fun u v hadj ↦ ?_
  obtain ⟨B, ⟨hB, hu, hv⟩, _⟩ := existsUnique_mem_blocksFinset_of_adj hadj
  exact ⟨hadj.ne, B, hB, hu, hv⟩
/-- For any block graph `G`, $|E(G)| = \sum_{B \in \blocks(G)} \binom{|B|}{2}$ (Section 2). -/
theorem card_edgeFinset_eq_sum_blocks_choose_two [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.IsBlockGraph) :
    G.edgeFinset.card = ∑ B ∈ blocksFinset G, B.card.choose 2 := by
  have h1 := card_edgeFinset_selectionGraph (G := G) (S := id) (fun _ _ ↦ Finset.Subset.rfl)
  have h2 : (selectionGraph G id).edgeFinset = G.edgeFinset := by
    ext e; simp [selectionGraph_id_eq_self hG]
  rwa [h2, selectionEdges_def] at h1
/-- Any `S` with `S B ⊆ B` has `selectionEdges G S ≤ ∑ B ∈ blocksFinset G, B.card.choose 2`. -/
theorem selectionEdges_le_sum_blocks_choose_two [Fintype V] {G : SimpleGraph V}
    {S : Finset V → Finset V} (hsub : ∀ B ∈ blocksFinset G, S B ⊆ B) :
    selectionEdges G S ≤ ∑ B ∈ blocksFinset G, B.card.choose 2 :=
  Finset.sum_le_sum fun B hB ↦ Nat.choose_le_choose 2 (Finset.card_le_card (hsub B hB))
private theorem bddAbove_selectionEdges [Fintype V] (r : ℕ) (G : SimpleGraph V) :
    BddAbove {k : ℕ | ∃ S : Finset V → Finset V, IsRSelection r G S ∧ selectionEdges G S = k} :=
  ⟨∑ B ∈ blocksFinset G, B.card.choose 2,
    by rintro k ⟨S, hS, rfl⟩; exact selectionEdges_le_sum_blocks_choose_two hS.1⟩
private theorem nonempty_selectionEdges [Fintype V] (r : ℕ) (G : SimpleGraph V) :
    {k : ℕ | ∃ S : Finset V → Finset V, IsRSelection r G S ∧ selectionEdges G S = k}.Nonempty :=
  ⟨selectionEdges G (fun _ ↦ ∅), fun _ ↦ ∅, isRSelection_empty r G, rfl⟩
/-- Every $r$-selection `S` satisfies `selectionEdges G S ≤ optR r G`. -/
theorem le_optR_of_isRSelection [Fintype V] {r : ℕ} {G : SimpleGraph V}
    {S : Finset V → Finset V} (hS : IsRSelection r G S) : selectionEdges G S ≤ optR r G :=
  le_csSup (bddAbove_selectionEdges r G) ⟨S, hS, rfl⟩
/-- `optR r G ≤ b` iff every $r$-selection has at most `b` kept edges. -/
theorem optR_le_iff [Fintype V] {r : ℕ} {G : SimpleGraph V} {b : ℕ} :
    optR r G ≤ b ↔ ∀ S : Finset V → Finset V, IsRSelection r G S → selectionEdges G S ≤ b := by
  rw [optR_def, csSup_le_iff (bddAbove_selectionEdges r G) (nonempty_selectionEdges r G)]
  exact ⟨fun h S hS ↦ h (selectionEdges G S) ⟨S, hS, rfl⟩,
    fun h k ⟨S, hS, hEq⟩ ↦ hEq ▸ h S hS⟩
/-- There exists an $r$-selection attaining `optR r G`. -/
theorem exists_isRSelection_selectionEdges_eq_optR [Fintype V] (r : ℕ) (G : SimpleGraph V) :
    ∃ S : Finset V → Finset V, IsRSelection r G S ∧ selectionEdges G S = optR r G :=
  Nat.sSup_mem (nonempty_selectionEdges r G) (bddAbove_selectionEdges r G)
/-- Every selection `S` satisfies `selectionEdges G S ≤ opt G` (Equation (4)). -/
theorem le_opt_of_isSelection [Fintype V] {G : SimpleGraph V} {S : Finset V → Finset V}
    (hS : IsSelection G S) : selectionEdges G S ≤ opt G := le_optR_of_isRSelection hS
/-- There exists an optimal selection `S` attaining `opt G` (Equation (4)). -/
theorem exists_isSelection_selectionEdges_eq_opt [Fintype V] (G : SimpleGraph V) :
    ∃ S : Finset V → Finset V, IsSelection G S ∧ selectionEdges G S = opt G :=
  exists_isRSelection_selectionEdges_eq_optR 2 G
/-! ### 2. Completing Claw-Free and $K_{1,r+1}$-Free Solutions (Lemma 2 & Section 8) -/
/-- Active vertex set $S_B = \{v \in B : \exists u \in B,\; vu \in E(H)\}$ (Section 3, line 195). -/
noncomputable def activeVerticesInBlock (H : SimpleGraph V) (B : Finset V) :
    Finset V := by classical exact B.filter (fun v ↦ ∃ u ∈ B, H.Adj v u)
@[simp]
theorem mem_activeVerticesInBlock_iff {H : SimpleGraph V} {B : Finset V} {v : V} :
    v ∈ activeVerticesInBlock H B ↔ v ∈ B ∧ ∃ u ∈ B, H.Adj v u := by
  classical simp [activeVerticesInBlock]
theorem activeVerticesInBlock_subset (H : SimpleGraph V) (B : Finset V) :
    activeVerticesInBlock H B ⊆ B := fun _ hv ↦ (mem_activeVerticesInBlock_iff.mp hv).1
/-- Completed graph $J$ obtained by completing `activeVerticesInBlock H B` in each block `B`. -/
noncomputable def completedSubgraph [Fintype V] (G H : SimpleGraph V) : SimpleGraph V :=
  selectionGraph G (activeVerticesInBlock H)
noncomputable instance instDecidableRelCompletedSubgraphAdj [Fintype V] (G H : SimpleGraph V) :
    DecidableRel (completedSubgraph G H).Adj :=
  instDecidableRelSelectionGraphAdj G (activeVerticesInBlock H)
/-- Every spanning subgraph `H ≤ G` satisfies `H ≤ completedSubgraph G H` (Lemma 2, line 202). -/
theorem le_completedSubgraph [Fintype V] {G H : SimpleGraph V} (hHG : H ≤ G) :
    H ≤ completedSubgraph G H := fun u v hadj ↦ by
  obtain ⟨B, ⟨hB, huB, hvB⟩, _⟩ := existsUnique_mem_blocksFinset_of_adj (hHG hadj)
  exact ⟨hadj.ne, B, hB, mem_activeVerticesInBlock_iff.mpr ⟨huB, v, hvB, hadj⟩,
    mem_activeVerticesInBlock_iff.mpr ⟨hvB, u, huB, hadj.symm⟩⟩
/-- On a block graph `G`, `completedSubgraph G H ≤ G` (Lemma 2, line 203). -/
theorem completedSubgraph_le [Fintype V] {G H : SimpleGraph V} (hG : G.IsBlockGraph) :
    completedSubgraph G H ≤ G :=
  selectionGraph_le hG (fun B _ ↦ activeVerticesInBlock_subset H B)
/-- For any $K_{1,r+1}$-free `H ≤ G`, `activeVerticesInBlock H` is an $r$-selection on `G`. -/
theorem isRSelection_activeVerticesInBlock [Fintype V] {G H : SimpleGraph V} {r : ℕ}
    (hHG : H ≤ G) (hH : IsStarFree r H) : IsRSelection r G (activeVerticesInBlock H) := by
  refine ⟨fun B _ ↦ activeVerticesInBlock_subset H B, fun v ↦ by_contra fun hlt ↦ ?_⟩
  have hle : r + 1 ≤ (activeBlocksOfVertex G (activeVerticesInBlock H) v).card := by omega
  obtain ⟨T, hT_sub, hT_card⟩ := Finset.exists_subset_card_eq hle
  have hT_mem : ∀ B : T, B.1 ∈ blocksFinset G ∧ v ∈ B.1 ∧ ∃ u ∈ B.1, H.Adj v u := fun B ↦ by
    have hB := mem_activeBlocksOfVertex_iff.mp (hT_sub B.2)
    have hv := mem_activeVerticesInBlock_iff.mp hB.2
    exact ⟨hB.1, hv.1, hv.2⟩
  choose u hu_mem hu_adj using fun B : T ↦ (hT_mem B).2.2
  have ⟨hu_inj, hu_nadj⟩ := pairwise_not_adj_of_mem_distinct_blocks
    (B := fun B : T ↦ B.1) (fun B ↦ (hT_mem B).1) Subtype.coe_injective
    (fun B ↦ (hT_mem B).2.1) hu_mem (fun B ↦ (hu_adj B).ne.symm)
  let t : Finset V := Finset.univ.map ⟨u, hu_inj⟩
  have ht_sub : (t : Set V) ⊆ H.neighborSet v := fun x hx ↦ by
    rcases Finset.mem_map.mp hx with ⟨B, _, rfl⟩; exact hu_adj B
  have ht_indep : H.IsNIndepSet (r + 1) t := by
    refine ⟨fun x hx y hy hxy hadj ↦ ?_, by simp [t, hT_card]⟩
    rcases Finset.mem_map.mp (Finset.mem_coe.mp hx) with ⟨B₁, _, rfl⟩
    rcases Finset.mem_map.mp (Finset.mem_coe.mp hy) with ⟨B₂, _, rfl⟩
    exact hu_nadj (fun h ↦ hxy (congrArg u h)) (hHG hadj)
  exact hH v ht_sub ht_indep
/-- For any $r$-selection `S` on `G`, `selectionGraph G S` is $K_{1,r+1}$-free. -/
theorem isStarFree_selectionGraph [Fintype V] {G : SimpleGraph V} {S : Finset V → Finset V}
    {r : ℕ} (hS : IsRSelection r G S) : IsStarFree r (selectionGraph G S) := by
  intro v t ht hnt
  let ι := {B : Finset V // B ∈ activeBlocksOfVertex G S v}
  let C : ι → Set V := fun B ↦ (S B.1 : Set V) \ {v}
  have hC : ∀ B : ι, (selectionGraph G S).IsClique (C B) :=
    fun B _ hx _ hy hxy ↦ ⟨hxy, B.1, (mem_activeBlocksOfVertex_iff.mp B.2).1, hx.1, hy.1⟩
  have hsub : (selectionGraph G S).neighborSet v ⊆ ⋃ B : ι, C B := by
    rintro w ⟨hvw, B, hB, hvB, hwB⟩
    exact Set.mem_iUnion.mpr ⟨⟨B, mem_activeBlocksOfVertex_iff.mpr ⟨hB, hvB⟩⟩, hwB, hvw.symm⟩
  have hle := hnt.1.ncard_neighborSet_inter_le_of_subset_iUnion_isClique hC hsub
  rw [Set.inter_eq_right.mpr ht, Set.ncard_coe_finset, hnt.2, Fintype.card_coe] at hle
  have hr := hS.2 v; omega
/-- **Lemma 2 (`\label{completion}`, Section 3, lines 191–199)**: claw-free completion `H ≤ J`. -/
theorem lemma2_completion [Fintype V] {G H : SimpleGraph V}
    (hG : G.IsBlockGraph) (hHG : H ≤ G) (hH : H.IsClawFree) :
    H ≤ completedSubgraph G H ∧ completedSubgraph G H ≤ G ∧
    (completedSubgraph G H).IsClawFree ∧ IsSelection G (activeVerticesInBlock H) := by
  have hsel : IsSelection G (activeVerticesInBlock H) := isRSelection_activeVerticesInBlock hHG hH
  exact ⟨le_completedSubgraph hHG, completedSubgraph_le hG, isStarFree_selectionGraph hsel, hsel⟩
/-! ### 3. Root-Forest Construction for Completed Selections (Lemma 3) -/
/-- For any $r$-selection `S` on `G`, $\sum_{B \in \blocks(G)} |S_B| \le r \cdot |V|$. -/
theorem sum_card_isRSelection_le_mul_card [Fintype V] {G : SimpleGraph V}
    {S : Finset V → Finset V} {r : ℕ} (hS : IsRSelection r G S) :
    ∑ B ∈ blocksFinset G, (S B).card ≤ r * Fintype.card V := by
  classical
  have h1 (B : Finset V) : (S B).card = ∑ v : V, if v ∈ S B then 1 else 0 := by
    simp [Finset.sum_ite_mem]
  have h2 (v : V) :
      (activeBlocksOfVertex G S v).card = ∑ B ∈ blocksFinset G, if v ∈ S B then 1 else 0 := by
    rw [Finset.sum_boole, Nat.cast_id]; congr 1
  calc ∑ B ∈ blocksFinset G, (S B).card
    _ = ∑ v : V, ∑ B ∈ blocksFinset G, (if v ∈ S B then 1 else 0) :=
        (Finset.sum_congr rfl (fun B _ ↦ h1 B)).trans Finset.sum_comm
    _ = ∑ v : V, (activeBlocksOfVertex G S v).card :=
        Finset.sum_congr rfl (fun v _ ↦ (h2 v).symm)
    _ ≤ ∑ _v : V, r := Finset.sum_le_sum (fun v _ ↦ hS.2 v)
    _ = r * Fintype.card V := by simp [Nat.mul_comm]
/-- Linear size bound for a selection (Section 3, line 247): $\sum_{B \in \blocks} |S_B| \le 2n$. -/
theorem sum_card_selection_le_two_mul_card [Fintype V] {G : SimpleGraph V}
    {S : Finset V → Finset V} (hS : IsSelection G S) :
    ∑ B ∈ blocksFinset G, (S B).card ≤ 2 * Fintype.card V :=
  sum_card_isRSelection_le_mul_card hS
/-- Retained blocks of a selection `S`: blocks `B ∈ blocksFinset G` with `2 ≤ (S B).card`. -/
abbrev RetainedBlock [Fintype V] (G : SimpleGraph V) (S : Finset V → Finset V) :=
  {B : Finset V // B ∈ blocksFinset G ∧ 2 ≤ (S B).card}
/-- Vertex type of `rootForest G S`: retained block vertices $r_B$ or private leaf endpoints. -/
abbrev RootVertex [Fintype V] (G : SimpleGraph V) (S : Finset V → Finset V) :=
  RetainedBlock G S ⊕ (V × Bool)
/-- Finite set of retained blocks `B` of `G` with `v ∈ S B.1`. -/
noncomputable def retainedOfVertex [Fintype V] (G : SimpleGraph V) (S : Finset V → Finset V)
    (v : V) : Finset (RetainedBlock G S) := by
  classical exact Finset.univ.filter (fun B : RetainedBlock G S ↦ v ∈ S B.1)
@[simp] theorem mem_retainedOfVertex_iff [Fintype V] {G : SimpleGraph V} {S : Finset V → Finset V}
    {v : V} {B : RetainedBlock G S} : B ∈ retainedOfVertex G S v ↔ v ∈ S B.1 := by
  classical simp [retainedOfVertex]
/-- For a selection `S`, every vertex `v` belongs to at most two retained blocks. -/
theorem card_retainedOfVertex_le_two [Fintype V] {G : SimpleGraph V} {S : Finset V → Finset V}
    (hS : IsSelection G S) (v : V) : (retainedOfVertex G S v).card ≤ 2 := by
  have hsub : (retainedOfVertex G S v).map ⟨Subtype.val, Subtype.coe_injective⟩ ⊆
      activeBlocksOfVertex G S v := fun B hB ↦ by
    rcases Finset.mem_map.mp hB with ⟨B', hB', rfl⟩
    exact mem_activeBlocksOfVertex_iff.mpr ⟨B'.2.1, mem_retainedOfVertex_iff.mp hB'⟩
  have hle := Finset.card_le_card hsub; rw [Finset.card_map] at hle; exact hle.trans (hS.2 v)
/-- Incidence predicate between `v : V` (edge $e_v$) and `w : RootVertex G S` (lines 227–230). -/
def isIncidentRootVertex [Fintype V] (G : SimpleGraph V) (S : Finset V → Finset V)
    (v : V) : RootVertex G S → Prop
  | .inl B => v ∈ S B.1
  | .inr (u, false) => u = v ∧ (retainedOfVertex G S v).card ≤ 1
  | .inr (u, true) => u = v ∧ (retainedOfVertex G S v).card = 0
/-- Private endpoints of the root forest are incident only to their own owner vertex `v`. -/
theorem eq_of_isIncidentRootVertex_inr [Fintype V] {G : SimpleGraph V} {S : Finset V → Finset V}
    {v u : V} {b : Bool} (h : isIncidentRootVertex G S v (.inr (u, b))) : u = v := by
  cases b <;> exact h.1
/-- Every vertex `v : V` is incident to two distinct root vertices `w₁ ≠ w₂` (lines 227–230). -/
theorem exists_pair_isIncidentRootVertex [Fintype V] {G : SimpleGraph V}
    {S : Finset V → Finset V} (hS : IsSelection G S) (v : V) : ∃ w₁ w₂ : RootVertex G S, w₁ ≠ w₂ ∧
      ∀ w : RootVertex G S, isIncidentRootVertex G S v w ↔ w = w₁ ∨ w = w₂ := by
  classical
  have hle := card_retainedOfVertex_le_two hS v
  by_cases h0 : (retainedOfVertex G S v).card = 0
  · refine ⟨.inr (v, false), .inr (v, true),
      fun h ↦ Bool.false_ne_true (Prod.mk.inj (Sum.inr.inj h)).2, fun w ↦ ?_⟩
    have hempty : retainedOfVertex G S v = ∅ := Finset.card_eq_zero.mp h0
    rcases w with B | ⟨u, false | true⟩
    · have hnot : v ∉ S B.1 := by
        rw [← mem_retainedOfVertex_iff, hempty]; exact Finset.notMem_empty B
      simp [isIncidentRootVertex, hnot]
    · simp [isIncidentRootVertex, h0]
    · simp [isIncidentRootVertex, h0]
  · by_cases h1 : (retainedOfVertex G S v).card = 1
    · obtain ⟨B, hB⟩ := Finset.card_eq_one.mp h1
      refine ⟨.inl B, .inr (v, false), Sum.inl_ne_inr, fun w ↦ ?_⟩
      rcases w with C | ⟨u, false | true⟩
      · have hC : v ∈ S C.1 ↔ C = B := by rw [← mem_retainedOfVertex_iff, hB, Finset.mem_singleton]
        simp [isIncidentRootVertex, hC]
      · simp [isIncidentRootVertex, h1]
      · simp [isIncidentRootVertex, h1]
    · have h2 : (retainedOfVertex G S v).card = 2 := by omega
      obtain ⟨B₁, B₂, hne, hB⟩ := Finset.card_eq_two.mp h2
      refine ⟨.inl B₁, .inl B₂, fun h ↦ hne (Sum.inl.inj h), fun w ↦ ?_⟩
      rcases w with C | ⟨u, false | true⟩
      · have hC : v ∈ S C.1 ↔ C = B₁ ∨ C = B₂ := by
          rw [← mem_retainedOfVertex_iff, hB, Finset.mem_insert, Finset.mem_singleton]
        simp [isIncidentRootVertex, hC]
      · simp [isIncidentRootVertex, h2]
      · simp [isIncidentRootVertex, h2]
/-- First endpoint of the root edge $e_v$ in `RootVertex G S`. -/
noncomputable def rootEndpoint1 [Fintype V] (G : SimpleGraph V) (S : Finset V → Finset V)
    (v : V) : RootVertex G S := by
  classical
  exact if h : ∃ w₁ w₂ : RootVertex G S, w₁ ≠ w₂ ∧
    ∀ w, isIncidentRootVertex G S v w ↔ w = w₁ ∨ w = w₂ then h.choose else .inr (v, false)
/-- Second endpoint of the root edge $e_v$ in `RootVertex G S`. -/
noncomputable def rootEndpoint2 [Fintype V] (G : SimpleGraph V) (S : Finset V → Finset V)
    (v : V) : RootVertex G S := by
  classical
  exact if h : ∃ w₁ w₂ : RootVertex G S, w₁ ≠ w₂ ∧
      ∀ w, isIncidentRootVertex G S v w ↔ w = w₁ ∨ w = w₂
    then h.choose_spec.choose else .inr (v, true)
/-- The root edge $e_v \in \mathrm{Sym2}(\mathrm{RootVertex}(G, S))$ associated to `v : V`. -/
noncomputable def rootEdge [Fintype V] (G : SimpleGraph V) (S : Finset V → Finset V)
    (v : V) : Sym2 (RootVertex G S) := s(rootEndpoint1 G S v, rootEndpoint2 G S v)
theorem rootEndpoint1_ne_rootEndpoint2 [Fintype V] {G : SimpleGraph V} {S : Finset V → Finset V}
    (hS : IsSelection G S) (v : V) : rootEndpoint1 G S v ≠ rootEndpoint2 G S v := by
  classical
  have h := exists_pair_isIncidentRootVertex hS v
  simp only [rootEndpoint1, rootEndpoint2, h, ↓reduceDIte]; exact h.choose_spec.choose_spec.1
theorem mem_rootEdge_iff [Fintype V] {G : SimpleGraph V} {S : Finset V → Finset V}
    (hS : IsSelection G S) (v : V) (w : RootVertex G S) :
    w ∈ rootEdge G S v ↔ isIncidentRootVertex G S v w := by
  classical
  have h := exists_pair_isIncidentRootVertex hS v
  rw [rootEdge, Sym2.mem_iff]; simp only [rootEndpoint1, rootEndpoint2, h, ↓reduceDIte]
  exact (h.choose_spec.choose_spec.2 w).symm
/-- If `w₁ ≠ w₂` are both incident to `v`, then `s(w₁, w₂) = rootEdge G S v`. -/
theorem eq_rootEdge_of_isIncidentRootVertex [Fintype V] {G : SimpleGraph V}
    {S : Finset V → Finset V} (hS : IsSelection G S) {v : V} {w₁ w₂ : RootVertex G S}
    (hne : w₁ ≠ w₂) (h1 : isIncidentRootVertex G S v w₁) (h2 : isIncidentRootVertex G S v w₂) :
    s(w₁, w₂) = rootEdge G S v := by
  have hw₁ : w₁ = rootEndpoint1 G S v ∨ w₁ = rootEndpoint2 G S v := by
    rw [← Sym2.mem_iff, ← rootEdge, mem_rootEdge_iff hS]; exact h1
  have hw₂ : w₂ = rootEndpoint1 G S v ∨ w₂ = rootEndpoint2 G S v := by
    rw [← Sym2.mem_iff, ← rootEdge, mem_rootEdge_iff hS]; exact h2
  rw [rootEdge]; rcases hw₁ with rfl | rfl <;> rcases hw₂ with rfl | rfl
  · exact (hne rfl).elim
  · rfl
  · exact Sym2.eq_swap
  · exact (hne rfl).elim
/-- The root forest $R$ constructed from a selection `S` on `G` (Lemma 3, lines 226–231). -/
def rootForest [Fintype V] (G : SimpleGraph V) (S : Finset V → Finset V) :
    SimpleGraph (RootVertex G S) where
  Adj w₁ w₂ := w₁ ≠ w₂ ∧ ∃ v : V, isIncidentRootVertex G S v w₁ ∧ isIncidentRootVertex G S v w₂
  symm := ⟨fun _ _ ⟨hne, v, h1, h2⟩ ↦ ⟨hne.symm, v, h2, h1⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩
/-- Two vertices of `rootForest G S` are adjacent iff they form `rootEdge G S v` for some `v`. -/
theorem rootForest_adj_iff_exists_rootEdge [Fintype V] {G : SimpleGraph V}
    {S : Finset V → Finset V} (hS : IsSelection G S) {w₁ w₂ : RootVertex G S} :
    (rootForest G S).Adj w₁ w₂ ↔ ∃ v : V, s(w₁, w₂) = rootEdge G S v := by
  constructor
  · rintro ⟨hne, v, h1, h2⟩; exact ⟨v, eq_rootEdge_of_isIncidentRootVertex hS hne h1 h2⟩
  · rintro ⟨v, hEq⟩
    have hw₁ : w₁ ∈ rootEdge G S v := hEq ▸ Sym2.mem_mk_left w₁ w₂
    have hw₂ : w₂ ∈ rootEdge G S v := hEq ▸ Sym2.mem_mk_right w₁ w₂
    have hne : w₁ ≠ w₂ := fun h_eq ↦ by
      subst h_eq
      have hdiag : (rootEdge G S v).IsDiag := by rw [← hEq]; exact Sym2.mk_isDiag_iff.mpr rfl
      exact rootEndpoint1_ne_rootEndpoint2 hS v (Sym2.mk_isDiag_iff.mp hdiag)
    exact ⟨hne, v, (mem_rootEdge_iff hS v w₁).mp hw₁, (mem_rootEdge_iff hS v w₂).mp hw₂⟩
/-- Every `rootEdge G S v` is an edge of `rootForest G S`. -/
theorem rootEdge_mem_edgeSet [Fintype V] {G : SimpleGraph V} {S : Finset V → Finset V}
    (hS : IsSelection G S) (v : V) : rootEdge G S v ∈ (rootForest G S).edgeSet := by
  rw [rootEdge, SimpleGraph.mem_edgeSet, rootForest_adj_iff_exists_rootEdge hS]; exact ⟨v, rfl⟩
/-- No two distinct vertices `u ≠ v` produce the same edge in `rootForest G S` (line 232). -/
theorem rootEdge_injective [Fintype V] {G : SimpleGraph V} {S : Finset V → Finset V}
    (hS : IsSelection G S) : Function.Injective (rootEdge G S) := fun u v huv ↦ by
  let w₁ := rootEndpoint1 G S u; let w₂ := rootEndpoint2 G S u
  have hne : w₁ ≠ w₂ := rootEndpoint1_ne_rootEndpoint2 hS u
  have hu₁ := (mem_rootEdge_iff hS u w₁).mp (Sym2.mem_mk_left w₁ w₂)
  have hu₂ := (mem_rootEdge_iff hS u w₂).mp (Sym2.mem_mk_right w₁ w₂)
  have hv₁ := (mem_rootEdge_iff hS v w₁).mp (huv ▸ Sym2.mem_mk_left w₁ w₂)
  have hv₂ := (mem_rootEdge_iff hS v w₂).mp (huv ▸ Sym2.mem_mk_right w₁ w₂)
  rcases w₁ with B | ⟨x, b⟩
  · rcases w₂ with C | ⟨y, c⟩
    · have hBC : B.1 ≠ C.1 := fun h ↦ hne (congrArg Sum.inl (Subtype.ext h))
      by_contra h_ne; exact hBC (eq_of_mem_selection_of_ne hS.1 B.2.1 C.2.1 h_ne hu₁ hv₁ hu₂ hv₂)
    · exact (eq_of_isIncidentRootVertex_inr hu₂).symm.trans (eq_of_isIncidentRootVertex_inr hv₂)
  · exact (eq_of_isIncidentRootVertex_inr hu₁).symm.trans (eq_of_isIncidentRootVertex_inr hv₁)
/-- Bijection $\phi : V \simeq E(R)$ sending `v` to $e_v = \mathrm{rootEdge}(G, S, v)$. -/
noncomputable def rootEdgeEquiv [Fintype V] {G : SimpleGraph V} {S : Finset V → Finset V}
    (hS : IsSelection G S) : V ≃ (rootForest G S).edgeSet :=
  Equiv.ofBijective (fun v ↦ ⟨rootEdge G S v, rootEdge_mem_edgeSet hS v⟩)
    ⟨fun _ _ h ↦ rootEdge_injective hS (Subtype.ext_iff.mp h), fun ⟨e, he⟩ ↦ by
      induction e using Sym2.ind with | h w₁ w₂ =>
        obtain ⟨v, hv⟩ := (rootForest_adj_iff_exists_rootEdge hS).mp he
        exact ⟨v, Subtype.ext hv.symm⟩⟩
@[simp] theorem rootEdgeEquiv_apply_coe [Fintype V] {G : SimpleGraph V} {S : Finset V → Finset V}
    (hS : IsSelection G S) (v : V) :
    ((rootEdgeEquiv hS v : (rootForest G S).edgeSet) : Sym2 (RootVertex G S)) =
      rootEdge G S v := rfl
/-- Graph isomorphism $J_S \simeq_g L(R)$ between `selectionGraph G S` and `L(rootForest G S)`. -/
noncomputable def selectionGraphIsoLineGraphRootForest [Fintype V] {G : SimpleGraph V}
    {S : Finset V → Finset V} (hS : IsSelection G S) :
    selectionGraph G S ≃g (rootForest G S).lineGraph where
  toEquiv := rootEdgeEquiv hS
  map_rel_iff' := by
    intro u v; classical
    rw [SimpleGraph.lineGraph_adj_iff_exists, (rootEdgeEquiv hS).injective.ne_iff,
      selectionGraph_adj]
    refine and_congr_right fun hne ↦ ⟨?_, ?_⟩
    · rintro ⟨B | ⟨x, b⟩, hu, hv⟩
      · rw [rootEdgeEquiv_apply_coe, mem_rootEdge_iff hS] at hu hv; exact ⟨B.1, B.2.1, hu, hv⟩
      · rw [rootEdgeEquiv_apply_coe, mem_rootEdge_iff hS] at hu hv
        exact (hne ((eq_of_isIncidentRootVertex_inr hu).symm.trans
          (eq_of_isIncidentRootVertex_inr hv))).elim
    · rintro ⟨B, hB, hu, hv⟩
      have hcard : 2 ≤ (S B).card := by
        have hsub : ({u, v} : Finset V) ⊆ S B := fun x hx ↦ by
          rcases Finset.mem_insert.mp hx with rfl | hx
          · exact hu
          · exact Finset.mem_singleton.mp hx ▸ hv
        have hle := Finset.card_le_card hsub; rwa [Finset.card_pair hne] at hle
      refine ⟨.inl ⟨B, hB, hcard⟩, ?_, ?_⟩ <;>
        rw [rootEdgeEquiv_apply_coe, mem_rootEdge_iff hS] <;> assumption
private theorem rootEdge_eq_of_adj_inr [Fintype V] {G : SimpleGraph V} {S : Finset V → Finset V}
    (hS : IsSelection G S) {u : V} {b : Bool} {w : RootVertex G S}
    (hadj : (rootForest G S).Adj (.inr (u, b)) w) : s(.inr (u, b), w) = rootEdge G S u := by
  rcases hadj with ⟨hne, v, hv1, hv2⟩
  cases eq_of_isIncidentRootVertex_inr hv1
  exact eq_rootEdge_of_isIncidentRootVertex hS hne hv1 hv2
private theorem not_adj_inr_of_isPath_to_inl [Fintype V] {G : SimpleGraph V}
    {S : Finset V → Finset V} (hS : IsSelection G S) {D : RetainedBlock G S}
    {w₂ : RootVertex G S} (hw₂ : ∀ u b, w₂ ≠ .inr (u, b)) {u : V} {b : Bool}
    (h1 : (rootForest G S).Adj (.inl D) (.inr (u, b)))
    (q : (rootForest G S).Walk (.inr (u, b)) w₂) (hp : (Walk.cons h1 q).IsPath) : False := by
  cases q with
  | nil => exact hw₂ u b rfl
  | cons h2 q' =>
    rename_i z
    have heq : s(.inr (u, b), .inl D) = s(.inr (u, b), z) :=
      (rootEdge_eq_of_adj_inr hS h1.symm).trans (rootEdge_eq_of_adj_inr hS h2).symm
    have hmem : z ∈ (s(.inr (u, b), .inl D) : Sym2 (RootVertex G S)) := by
      rw [heq]; exact Sym2.mem_mk_right _ _
    cases (Sym2.mem_iff.mp hmem).resolve_left h2.ne.symm
    exact ((Walk.cons_isPath_iff h1 (Walk.cons h2 q')).mp hp).2
      (List.mem_cons_of_mem _ q'.start_mem_support)
private def toBlockVertex [Fintype V] {G : SimpleGraph V} {S : Finset V → Finset V}
    (B : RetainedBlock G S) : G.BlockVertex := ⟨(B.1 : Set V), mem_blocksFinset_iff.mp B.2.1⟩
private theorem exists_blockCutGraph_walk_avoiding_of_isPath [Fintype V] {G : SimpleGraph V}
    {S : Finset V → Finset V} (hS : IsSelection G S) (c : G.CutVertex)
    {w₁ w₂ : RootVertex G S} (q : (rootForest G S).Walk w₁ w₂) :
    ∀ (D C : RetainedBlock G S), w₁ = .inl D → w₂ = .inl C → q.IsPath → rootEdge G S c.1 ∉ q.edges →
      ∃ p : G.blockCutGraph.Walk (.inl (toBlockVertex D)) (.inl (toBlockVertex C)),
        (.inr c : G.BlockCutVertex) ∉ p.support := by
  induction q with
  | nil =>
    intro D C hw₁ hw₂ _ _; cases Sum.inl.inj (hw₁.symm.trans hw₂); exact ⟨.nil, by simp⟩
  | @cons x y z h q ih =>
    intro D C hw₁ hw₂ hp hnot; subst hw₁
    rcases y with E | ⟨u, b⟩
    · obtain ⟨v', hv'⟩ := (rootForest_adj_iff_exists_rootEdge hS).mp h
      rw [Walk.edges_cons, List.mem_cons, not_or] at hnot
      have hne_v : v' ≠ c.1 := fun hEq ↦ hnot.1 (by rw [← hEq, ← hv'])
      have hDE : (toBlockVertex D : Set V) ≠ (toBlockVertex E : Set V) :=
        fun hEq ↦ h.ne (congrArg Sum.inl (Subtype.ext (Finset.coe_inj.mp hEq)))
      have hv'D : v' ∈ (toBlockVertex D : Set V) :=
        hS.1 D.1 D.2.1 ((mem_rootEdge_iff hS v' (.inl D)).mp (hv' ▸ Sym2.mem_mk_left _ _))
      have hv'E : v' ∈ (toBlockVertex E : Set V) :=
        hS.1 E.1 E.2.1 ((mem_rootEdge_iff hS v' (.inl E)).mp (hv' ▸ Sym2.mem_mk_right _ _))
      let c' : G.CutVertex :=
        ⟨v', (toBlockVertex D).2.isCutVertex_of_ne (toBlockVertex E).2 hDE hv'D hv'E⟩
      have hc' : c' ≠ c := fun hEq ↦ hne_v (congrArg Subtype.val hEq)
      have hadj1 : G.blockCutGraph.Adj (.inl (toBlockVertex D)) (.inr c') :=
        (G.blockCutGraph_adj_block_cutVertex (toBlockVertex D) c').mpr hv'D
      have hadj2 : G.blockCutGraph.Adj (.inr c') (.inl (toBlockVertex E)) :=
        (G.blockCutGraph_adj_cutVertex_block c' (toBlockVertex E)).mpr hv'E
      obtain ⟨p', hp'⟩ := ih E C rfl hw₂ ((Walk.cons_isPath_iff h q).mp hp).1 hnot.2
      refine ⟨Walk.cons hadj1 (Walk.cons hadj2 p'), ?_⟩; simp [hc'.symm, hp']
    · exact (not_adj_inr_of_isPath_to_inl hS (fun u' b' hEq ↦ by cases hw₂.symm.trans hEq)
        h q hp).elim
/-- The root graph `rootForest G S` of any selection `S` on `G` is acyclic (a forest, line 232). -/
theorem rootForest_isAcyclic [Fintype V] {G : SimpleGraph V} {S : Finset V → Finset V}
    (hS : IsSelection G S) : (rootForest G S).IsAcyclic := by
  classical
  have hbridge_inr {u : V} {b : Bool} {w : RootVertex G S}
      (hadj : (rootForest G S).Adj (.inr (u, b)) w) :
      (rootForest G S).IsBridge s(.inr (u, b), w) := by
    rw [isBridge_iff_forall_walk_mem_edges]; intro p
    cases p with
    | nil => exact (hadj.ne rfl).elim
    | cons h1 q =>
      rw [Walk.edges_cons, List.mem_cons]
      exact Or.inl ((rootEdge_eq_of_adj_inr hS hadj).trans (rootEdge_eq_of_adj_inr hS h1).symm)
  rw [isAcyclic_iff_forall_adj_isBridge]
  rintro (B | ⟨u, b⟩) (C | ⟨w, d⟩) hadj
  · rw [isBridge_iff_forall_walk_mem_edges]; intro p; by_contra hp
    have hp' : s(.inl B, .inl C) ∉ p.bypass.edges := fun h ↦ hp (p.edges_bypass_subset_edges h)
    obtain ⟨v, hv⟩ := (rootForest_adj_iff_exists_rootEdge hS).mp hadj
    have hBC : (toBlockVertex B : Set V) ≠ (toBlockVertex C : Set V) :=
      fun hEq ↦ hadj.ne (congrArg Sum.inl (Subtype.ext (Finset.coe_inj.mp hEq)))
    have hvB : v ∈ (toBlockVertex B : Set V) :=
      hS.1 B.1 B.2.1 ((mem_rootEdge_iff hS v (.inl B)).mp (hv ▸ Sym2.mem_mk_left _ _))
    have hvC : v ∈ (toBlockVertex C : Set V) :=
      hS.1 C.1 C.2.1 ((mem_rootEdge_iff hS v (.inl C)).mp (hv ▸ Sym2.mem_mk_right _ _))
    let c : G.CutVertex :=
      ⟨v, (toBlockVertex B).2.isCutVertex_of_ne (toBlockVertex C).2 hBC hvB hvC⟩
    obtain ⟨q_bc, hq_bc⟩ := exists_blockCutGraph_walk_avoiding_of_isPath hS c p.bypass B C
      rfl rfl p.bypass_isPath (hv ▸ hp')
    obtain ⟨a, haB, hva⟩ := (toBlockVertex B).2.exists_adj_of_ne (toBlockVertex C).2 hBC hvB hvC
    obtain ⟨b, hbC, hvb⟩ := (toBlockVertex C).2.exists_adj_of_ne (toBlockVertex B).2
      hBC.symm hvC hvB
    obtain ⟨r, hr⟩ := Walk.exists_walk_notMem_support_of_blockCutGraph q_bc hq_bc
      haB hbC hva.ne' hvb.ne'
    exact hr ((toBlockVertex B).2.mem_support_of_ne (toBlockVertex C).2 hBC hvB hvC haB hbC r)
  · rw [Sym2.eq_swap]; exact hbridge_inr hadj.symm
  · exact hbridge_inr hadj
  · exact hbridge_inr hadj
/-- **Lemma 3 (Root-Forest Edge Count, Section 3, line 248)**:
For any selection `S` on `G`, `rootForest G S` has exactly `|V|` edges. -/
theorem ncard_edgeSet_rootForest [Fintype V] {G : SimpleGraph V}
    {S : Finset V → Finset V} (hS : IsSelection G S) :
    (rootForest G S).edgeSet.ncard = Fintype.card V := by
  rw [← Nat.card_coe_set_eq, ← Nat.card_congr (rootEdgeEquiv hS), Nat.card_eq_fintype_card]

/-- **Lemma 3 (Root-Forest Vertex Count Bound, Section 3, line 248)**:
For any selection `S` on `G`, the number of retained blocks is at most `|V|` and the constructed
root forest `rootForest G S` has at most `3 * |V|` vertices (`O(n)`). -/
theorem card_rootVertex_le [Fintype V] {G : SimpleGraph V}
    {S : Finset V → Finset V} (hS : IsSelection G S) :
    Nat.card (RootVertex G S) ≤ 3 * Fintype.card V := by
  classical
  have hret_sum : 2 * Fintype.card (RetainedBlock G S) ≤ ∑ B ∈ blocksFinset G, (S B).card := by
    let Rfin : Finset (Finset V) := (blocksFinset G).filter (fun B ↦ 2 ≤ (S B).card)
    have hcard_eq : Fintype.card (RetainedBlock G S) = Rfin.card := by
      rw [← Fintype.card_coe]
      refine Fintype.card_congr
        ⟨fun B ↦ ⟨B.1, Finset.mem_filter.mpr B.2⟩, fun B ↦ ⟨B.1, Finset.mem_filter.mp B.2⟩,
          fun _ ↦ rfl, fun _ ↦ rfl⟩
    rw [hcard_eq]
    calc 2 * Rfin.card
      _ = ∑ _B ∈ Rfin, 2 := by simp [Nat.mul_comm]
      _ ≤ ∑ B ∈ Rfin, (S B).card :=
          Finset.sum_le_sum fun B hB ↦ (Finset.mem_filter.mp hB).2
      _ ≤ ∑ B ∈ blocksFinset G, (S B).card :=
          Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
  have hsum_le := sum_card_selection_le_two_mul_card hS
  rw [Nat.card_eq_fintype_card, Fintype.card_sum, Fintype.card_prod, Fintype.card_bool]
  omega

/-- **Lemma 3 (`\label{lem3}`, Section 3, lines 220–224)**: $J_S$ is the line graph of a forest. -/
theorem lemma3_isLineGraphOfForest_selectionGraph [Fintype V] {G : SimpleGraph V}
    {S : Finset V → Finset V} (hS : IsSelection G S) : IsLineGraphOfForest (selectionGraph G S) :=
  ⟨RootVertex G S, rootForest G S, rootForest_isAcyclic hS,
    ⟨selectionGraphIsoLineGraphRootForest hS⟩⟩
/-! ### 4. Proposition 1, Corollary 1, & Section 8 -/
/-- For every block graph `G`, $\LFD(G) \le |E(G)| - \OPT(G)$ (Proposition 1, lines 276–278). -/
theorem lfd_le_card_edgeFinset_sub_opt [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.IsBlockGraph) : lfd G ≤ G.edgeFinset.card - opt G := by
  obtain ⟨S, hS, hS_eq⟩ := exists_isSelection_selectionEdges_eq_opt G
  have hle := minEdgeDeletion_le_card_edgeFinset_sub (P := IsLineGraphOfForest)
    (selectionGraph_le hG hS.1) (lemma3_isLineGraphOfForest_selectionGraph hS)
  rwa [card_edgeFinset_selectionGraph hS.1, hS_eq] at hle
/-- For every block graph `G` and `r`, $|E(G)| - \OPT_r(G) \le \mathrm{SFD}_r(G)$. -/
theorem card_edgeFinset_sub_optR_le_sfd [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {r : ℕ} (hG : G.IsBlockGraph) :
    G.edgeFinset.card - optR r G ≤ sfd r G := by
  classical
  refine le_minEdgeDeletion (exists_deletionSet_of_bot G (isStarFree_bot r)) fun D hD hH ↦ ?_
  let H := G \ SimpleGraph.fromEdgeSet (D : Set (Sym2 V))
  have hHG : H ≤ G := sdiff_le
  have hHJ : H ≤ completedSubgraph G H := le_completedSubgraph hHG
  have hJG : completedSubgraph G H ≤ G := completedSubgraph_le hG
  have hsel : IsRSelection r G (activeVerticesInBlock H) :=
    isRSelection_activeVerticesInBlock hHG hH
  have hcard_H : H.edgeFinset.card ≤ optR r G :=
    (Finset.card_le_card (SimpleGraph.edgeFinset_mono hHJ)).trans
      ((card_edgeFinset_selectionGraph hsel.1).le.trans (le_optR_of_isRSelection hsel))
  have hcard_J : (completedSubgraph G H).edgeFinset.card ≤ G.edgeFinset.card :=
    Finset.card_le_card (SimpleGraph.edgeFinset_mono hJG)
  have hD_sub : D ⊆ G.edgeFinset := fun _ he ↦ SimpleGraph.mem_edgeFinset.mpr (hD he)
  have hH_edges : H.edgeFinset = G.edgeFinset \ D := by
    ext e; simp only [SimpleGraph.mem_edgeFinset, H, edgeSet_sdiff_fromEdgeSet,
      Finset.mem_sdiff, Set.mem_sdiff, Finset.mem_coe]
  have hcard_sdiff : H.edgeFinset.card = G.edgeFinset.card - D.card := by
    rw [hH_edges, Finset.card_sdiff_of_subset hD_sub]
  have hD_le : D.card ≤ G.edgeFinset.card := Finset.card_le_card hD_sub
  omega
/-- **Section 8 Star Equality (`\label{thm:stars}`, line 491)**: $\mathrm{SFD}_r = m - \OPT_r$. -/
theorem sfd_eq_card_edgeFinset_sub_optR [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {r : ℕ} (hG : G.IsBlockGraph) :
    sfd r G = G.edgeFinset.card - optR r G := by
  apply le_antisymm _ (card_edgeFinset_sub_optR_le_sfd hG)
  obtain ⟨S, hS, hS_eq⟩ := exists_isRSelection_selectionEdges_eq_optR r G
  have hle := minEdgeDeletion_le_card_edgeFinset_sub (P := IsStarFree r)
    (selectionGraph_le hG hS.1) (isStarFree_selectionGraph hS)
  rwa [card_edgeFinset_selectionGraph hS.1, hS_eq] at hle
/-- **Proposition 1 (`\label{same_ineq}`, Section 4)**: $\CFD = \LGD = \LFD = m - \OPT(G)$. -/
theorem prop1_same_ineq [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.IsBlockGraph) :
    cfd G = G.edgeFinset.card - opt G ∧ lgd G = G.edgeFinset.card - opt G ∧
    lfd G = G.edgeFinset.card - opt G ∧ cfd G = lgd G ∧ lgd G = lfd G := by
  have h1 : G.edgeFinset.card - opt G ≤ cfd G := card_edgeFinset_sub_optR_le_sfd (r := 2) hG
  have h2 : cfd G ≤ lgd G := cfd_le_lgd G
  have h3 : lgd G ≤ lfd G := lgd_le_lfd G
  have h4 : lfd G ≤ G.edgeFinset.card - opt G := lfd_le_card_edgeFinset_sub_opt hG
  omega
/-- **Corollary 1 (`\label{cor:diamond}`, Section 4)**: $\CDFD(G) = \CFD(G) = \LGD(G) = \LFD(G)$. -/
theorem cor1_diamond [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.IsBlockGraph) :
    cdfd G = cfd G ∧ cdfd G = lgd G ∧ cdfd G = lfd G ∧ cdfd G = G.edgeFinset.card - opt G := by
  have hp := prop1_same_ineq hG
  have h1 : cfd G ≤ cdfd G := cfd_le_cdfd G
  have h2 : cdfd G ≤ lfd G := cdfd_le_lfd G
  omega
/-- **$r = 1$ Cluster Deletion (Section 8, line 509)**: `IsStarFree 1 G` iff `Adj` is transitive. -/
theorem isStarFree_one_iff_adj_trans {G : SimpleGraph V} :
    IsStarFree 1 G ↔ ∀ u v w : V, G.Adj v u → G.Adj v w → u ≠ w → G.Adj u w := by
  classical
  constructor
  · intro h u v w hvu hvw hne; by_contra hnadj
    let t : Finset V := {u, w}
    have ht : (t : Set V) ⊆ G.neighborSet v := fun x hx ↦ by
      simp only [t, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl <;> assumption
    have hind : G.IsNIndepSet 2 t := by
      refine ⟨fun x hx y hy hxy hadj ↦ ?_, Finset.card_pair hne⟩
      simp only [t, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hx hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
      · exact hxy rfl
      · exact hnadj hadj
      · exact hnadj hadj.symm
      · exact hxy rfl
    exact h v ht hind
  · intro htrans v t ht hnt
    obtain ⟨u, w, hne, rfl⟩ := Finset.card_eq_two.mp hnt.2
    exact hnt.1 (by simp) (by simp) hne (htrans u v w (ht (by simp)) (ht (by simp)) hne)

/-- **$r = 1$ Cluster Graph Characterization (Section 8, line 509)**:
A graph is $K_{1,2} = P_3$-free if and only if every connected component is a clique
(i.e., `G` is a disjoint union of cliques). -/
theorem isStarFree_one_iff_connectedComponent_isClique {G : SimpleGraph V} :
    IsStarFree 1 G ↔ ∀ C : G.ConnectedComponent, G.IsClique C.supp := by
  rw [isStarFree_one_iff_adj_trans]
  constructor
  · intro htrans C u hu v hv huv
    have hreach : G.Reachable u v :=
      ConnectedComponent.exact ((ConnectedComponent.mem_supp_iff C u).mp hu |>.trans
        ((ConnectedComponent.mem_supp_iff C v).mp hv).symm)
    clear hu hv
    obtain ⟨p⟩ := hreach
    induction p with
    | nil => exact (huv rfl).elim
    | @cons a b c hab q ih =>
      by_cases hbc : b = c
      · exact hbc ▸ hab
      · exact htrans a b c hab.symm (ih hbc) huv
  · intro hcl u v w hvu hvw huv
    have hu : u ∈ (G.connectedComponentMk v).supp :=
      ConnectedComponent.sound hvu.symm.reachable
    have hw : w ∈ (G.connectedComponentMk v).supp :=
      ConnectedComponent.sound hvw.symm.reachable
    exact hcl (G.connectedComponentMk v) hu hw huv
/-! ### 5. Section 7: Wheel Graph $W_6$ (`SimpleGraph.wheelGraph 5`) -/
/-- The 6-vertex wheel graph $W_6 = K_1 \vee C_5$ (`SimpleGraph.wheelGraph 5`) is claw-free. -/
theorem isClawFree_wheelGraph_five : (SimpleGraph.wheelGraph 5).IsClawFree := by
  have hdec : ∀ v a b c : Option (Fin 5),
      (SimpleGraph.wheelGraph 5).Adj v a → (SimpleGraph.wheelGraph 5).Adj v b →
      (SimpleGraph.wheelGraph 5).Adj v c → a ≠ b → a ≠ c → b ≠ c →
      (SimpleGraph.wheelGraph 5).Adj a b ∨ (SimpleGraph.wheelGraph 5).Adj a c ∨
      (SimpleGraph.wheelGraph 5).Adj b c := by decide
  intro v t ht hnt
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp hnt.2
  rcases hdec v a b c (ht (by simp)) (ht (by simp)) (ht (by simp)) hab hac hbc with h | h | h
  · exact hnt.1 (by simp) (by simp) hab h
  · exact hnt.1 (by simp) (by simp) hac h
  · exact hnt.1 (by simp) (by simp) hbc h
/-- In any line graph `G`, the neighborhood of every vertex `v` is covered by two cliques. -/
theorem exists_two_isClique_neighborSet_subset_of_isLineGraph {G : SimpleGraph V}
    (hG : IsLineGraph G) (v : V) :
    ∃ C₁ C₂ : Set V, G.IsClique C₁ ∧ G.IsClique C₂ ∧ G.neighborSet v ⊆ C₁ ∪ C₂ := by
  rcases hG with ⟨W, R, ⟨e⟩⟩
  rcases hev : e v with ⟨e_val, he_mem⟩
  induction e_val using Sym2.ind with | h x y =>
    let C₁ : Set V := {u : V | x ∈ ((e u : R.edgeSet) : Sym2 W)}
    let C₂ : Set V := {u : V | y ∈ ((e u : R.edgeSet) : Sym2 W)}
    have hC₁ : G.IsClique C₁ := fun a ha b hb hab ↦
      e.map_adj_iff.mp (isClique_incidentEdges_lineGraph R x ha hb (e.injective.ne hab))
    have hC₂ : G.IsClique C₂ := fun a ha b hb hab ↦
      e.map_adj_iff.mp (isClique_incidentEdges_lineGraph R y ha hb (e.injective.ne hab))
    refine ⟨C₁, C₂, hC₁, hC₂, fun u hu ↦ ?_⟩
    have hadj : R.lineGraph.Adj (e v) (e u) := e.map_adj_iff.mpr hu
    rw [hev, SimpleGraph.lineGraph_adj_iff_exists] at hadj
    rcases hadj with ⟨_, z, hz1, hz2⟩
    rcases Sym2.mem_iff.mp hz1 with rfl | rfl
    · exact Or.inl hz2
    · exact Or.inr hz2
/-- The 6-vertex wheel graph $W_6$ (`SimpleGraph.wheelGraph 5`) is not a line graph (line 483). -/
theorem not_isLineGraph_wheelGraph_five : ¬ IsLineGraph (SimpleGraph.wheelGraph 5) := by
  intro hL; classical
  obtain ⟨C₁, C₂, hC₁, hC₂, hsub⟩ :=
    exists_two_isClique_neighborSet_subset_of_isLineGraph hL none
  have hcycle_clique : ∀ A : Finset (Fin 5),
      (∀ i ∈ A, ∀ j ∈ A, i ≠ j → (SimpleGraph.cycleGraph 5).Adj i j) → A.card ≤ 2 := by decide
  let A₁ : Finset (Fin 5) := Finset.univ.filter (fun i : Fin 5 ↦ some i ∈ C₁)
  let A₂ : Finset (Fin 5) := Finset.univ.filter (fun i : Fin 5 ↦ some i ∈ C₂)
  have hA₁ : A₁.card ≤ 2 := hcycle_clique A₁ (fun i hi j hj hij ↦
    hC₁ (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2 (fun h ↦ hij (Option.some.inj h)))
  have hA₂ : A₂.card ≤ 2 := hcycle_clique A₂ (fun i hi j hj hij ↦
    hC₂ (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2 (fun h ↦ hij (Option.some.inj h)))
  have hcov : (Finset.univ : Finset (Fin 5)) ⊆ A₁ ∪ A₂ := fun i _ ↦ by
    have hmem : some i ∈ C₁ ∪ C₂ := hsub (SimpleGraph.wheelGraph_adj_none_some 5 i)
    rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
    rcases hmem with h1 | h2
    · exact Or.inl ⟨Finset.mem_univ i, h1⟩
    · exact Or.inr ⟨Finset.mem_univ i, h2⟩
  have h5 : 5 ≤ A₁.card + A₂.card := by
    calc 5 = (Finset.univ : Finset (Fin 5)).card := by decide
      _ ≤ (A₁ ∪ A₂).card := Finset.card_le_card hcov
      _ ≤ A₁.card + A₂.card := Finset.card_union_le A₁ A₂
  omega
/-- $\CFD(W_6) = 0$ (Section 7, line 483). -/
theorem cfd_wheelGraph_five_eq_zero : cfd (SimpleGraph.wheelGraph 5) = 0 := by
  apply Nat.eq_zero_of_le_zero
  refine minEdgeDeletion_le_card (P := SimpleGraph.IsClawFree)
    (G := SimpleGraph.wheelGraph 5) (D := ∅) (by simp) ?_
  simpa using isClawFree_wheelGraph_five
/-- $0 < \LGD(W_6)$ (Section 7, line 483). -/
theorem zero_lt_lgd_wheelGraph_five : 0 < lgd (SimpleGraph.wheelGraph 5) := by
  refine le_minEdgeDeletion (exists_deletionSet_of_bot _ isLineGraph_bot) fun D _ hL ↦ ?_
  by_contra h0
  have hD : D = ∅ := Finset.card_eq_zero.mp (by omega)
  subst hD; simp only [Finset.coe_empty, SimpleGraph.fromEdgeSet_empty, sdiff_bot] at hL
  exact not_isLineGraph_wheelGraph_five hL
/-- $\CFD(W_6) < \LGD(W_6)$ (Section 7, line 483). -/
theorem cfd_lt_lgd_wheelGraph_five :
    cfd (SimpleGraph.wheelGraph 5) < lgd (SimpleGraph.wheelGraph 5) := by
  rw [cfd_wheelGraph_five_eq_zero]; exact zero_lt_lgd_wheelGraph_five

/-! ### 6. Section 1.1 Three-Triangles Example: $\OPT(G) = 7$, $\CFD(G) = \LGD(G) = \LFD(G) = 2$ -/

/-- For the three-triangles block graph (Section 1.1, line 83), $\OPT(G) = 7$: selecting two full
triangles $\{0, 1, 2\}$ and $\{0, 3, 4\}$ together with $\{5, 6\}$ in the third triangle keeps
$\binom{3}{2} + \binom{3}{2} + \binom{2}{2} = 7$ edges, while the central vertex `0` can belong to
at most two selected sets. -/
theorem opt_threeTrianglesGraph : opt threeTrianglesGraph = 7 := by
  apply le_antisymm
  · obtain ⟨S, hS, hS_eq⟩ := exists_isSelection_selectionEdges_eq_opt threeTrianglesGraph
    rw [← hS_eq, selectionEdges_def, blocksFinset_threeTrianglesGraph]
    have hsum : ∑ B ∈ ({{0, 1, 2}, {0, 3, 4}, {0, 5, 6}} : Finset (Finset (Fin 7))),
        (S B).card.choose 2 =
        (S {0, 1, 2}).card.choose 2 + (S {0, 3, 4}).card.choose 2 +
          (S {0, 5, 6}).card.choose 2 := by
      rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
        add_assoc]
    rw [hsum]
    have hB₁ : ({0, 1, 2} : Finset (Fin 7)) ∈ blocksFinset threeTrianglesGraph := by
      rw [blocksFinset_threeTrianglesGraph]; decide
    have hB₂ : ({0, 3, 4} : Finset (Fin 7)) ∈ blocksFinset threeTrianglesGraph := by
      rw [blocksFinset_threeTrianglesGraph]; decide
    have hB₃ : ({0, 5, 6} : Finset (Fin 7)) ∈ blocksFinset threeTrianglesGraph := by
      rw [blocksFinset_threeTrianglesGraph]; decide
    have hc₁ : (S {0, 1, 2}).card.choose 2 ≤ 3 :=
      Nat.choose_le_choose 2 (Finset.card_le_card (hS.1 _ hB₁))
    have hc₂ : (S {0, 3, 4}).card.choose 2 ≤ 3 :=
      Nat.choose_le_choose 2 (Finset.card_le_card (hS.1 _ hB₂))
    have hc₃ : (S {0, 5, 6}).card.choose 2 ≤ 3 :=
      Nat.choose_le_choose 2 (Finset.card_le_card (hS.1 _ hB₃))
    have h_erase : ∀ {B : Finset (Fin 7)}, B ∈ blocksFinset threeTrianglesGraph →
        B.card = 3 → (0 : Fin 7) ∈ B → (0 : Fin 7) ∉ S B → (S B).card.choose 2 ≤ 1 := by
      intro B hB hBcard h0B h0not
      have hsub : S B ⊆ B.erase 0 := fun x hx ↦
        Finset.mem_erase.mpr ⟨fun h0 ↦ h0not (h0 ▸ hx), hS.1 B hB hx⟩
      have hle : (S B).card ≤ 2 := by
        have := Finset.card_le_card hsub
        have := Finset.card_erase_of_mem h0B
        omega
      exact Nat.choose_le_choose 2 hle
    by_cases h1 : (0 : Fin 7) ∈ S {0, 1, 2}
    · by_cases h2 : (0 : Fin 7) ∈ S {0, 3, 4}
      · by_cases h3 : (0 : Fin 7) ∈ S {0, 5, 6}
        · exfalso
          have hsub_act : ({{0, 1, 2}, {0, 3, 4}, {0, 5, 6}} : Finset (Finset (Fin 7))) ⊆
              activeBlocksOfVertex threeTrianglesGraph S 0 := by
            intro B hB
            rw [mem_activeBlocksOfVertex_iff]
            rcases Finset.mem_insert.mp hB with rfl | hB
            · exact ⟨hB₁, h1⟩
            · rcases Finset.mem_insert.mp hB with rfl | hB
              · exact ⟨hB₂, h2⟩
              · rw [Finset.mem_singleton.mp hB]; exact ⟨hB₃, h3⟩
          have h3_le : 3 ≤ (activeBlocksOfVertex threeTrianglesGraph S 0).card :=
            Finset.card_le_card hsub_act
          have h_le2 := hS.2 0
          omega
        · have := h_erase hB₃ (by decide) (by decide) h3; omega
      · have := h_erase hB₂ (by decide) (by decide) h2; omega
    · have := h_erase hB₁ (by decide) (by decide) h1; omega
  · let S₀ : Finset (Fin 7) → Finset (Fin 7) :=
      fun B ↦ if B = {0, 5, 6} then {5, 6} else B
    have hS₀ : IsSelection threeTrianglesGraph S₀ := by
      rw [isSelection_iff]
      refine ⟨fun B _ ↦ ?_, fun v ↦ ?_⟩
      · dsimp only [S₀]
        split_ifs with h
        · subst h; decide
        · exact Finset.Subset.rfl
      · have hact : activeBlocksOfVertex threeTrianglesGraph S₀ v =
            (({{0, 1, 2}, {0, 3, 4}, {0, 5, 6}} : Finset (Finset (Fin 7)))).filter
              (fun B ↦ v ∈ S₀ B) := by
          ext B; simp [mem_activeBlocksOfVertex_iff, blocksFinset_threeTrianglesGraph]
        rw [hact]
        clear hact
        revert v; decide
    have hE₀ : selectionEdges threeTrianglesGraph S₀ = 7 := by
      rw [selectionEdges_def, blocksFinset_threeTrianglesGraph]
      decide
    have hle := le_opt_of_isSelection hS₀
    omega

/-- **Three-Triangles Example (`main.tex:83`, Section 1.1)**:
For the block graph `threeTrianglesGraph` consisting of three triangles sharing a single vertex,
$$\CFD(G) = \LGD(G) = \LFD(G) = 2.$$ -/
theorem cfd_threeTrianglesGraph :
    cfd threeTrianglesGraph = 2 ∧
    lgd threeTrianglesGraph = 2 ∧
    lfd threeTrianglesGraph = 2 := by
  have hp := prop1_same_ineq isBlockGraph_threeTrianglesGraph
  rw [threeTrianglesGraph_edgeFinset_card, opt_threeTrianglesGraph] at hp
  exact ⟨hp.1, hp.2.1, hp.2.2.1⟩

end Papers.arxiv_2610_20510
