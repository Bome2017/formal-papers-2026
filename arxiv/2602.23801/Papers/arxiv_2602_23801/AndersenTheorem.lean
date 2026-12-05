module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xinbu Cheng, Xinqi Huang, Hong Liu, Bin
   Wang, Zhifei Yan, "Colour diversity in spanning structures under Dirac-type conditions",
   arXiv:2602.23801 (v1), https://arxiv.org/abs/2602.23801v1. Original paper copyright (c) 2026 the
   authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (Section 5; see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Hamiltonian
public import Papers.arxiv_2602_23801.PathForestTheorem

import Mathlib.Data.Set.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Andersen's Theorem on Properly Edge-Coloured Complete Graphs

Formalization of Andersen's almost-rainbow Hamilton cycle theorem on properly edge-coloured
complete graphs `K_n` (guaranteeing at least `n - √(2 * n)` distinct colours for all `n ≥ 3`),
derived via rainbow-maximal path-forest rigidity and cut-edge forest surgery, from Section 1.1 of
`arXiv:2602.23801v1` (*Colour diversity in spanning structures under Dirac-type conditions* by
Xinbu Cheng, Xinqi Huang, Hong Liu, Bin Wang, and Zhifei Yan).

## Main declarations

- **Andersen's theorem (`3 ≤ Fintype.card V`)**:
  `Papers.arxiv_2602_23801.exists_isHamiltonianCycle_top_colorCount_ge`.
- **Asymptotic threshold wrapper**:
  `Papers.arxiv_2602_23801.exists_eventually_isHamiltonianCycle_top_colorCount_ge`.

## Source correspondence

- Section 1.1 (Andersen's theorem on `K_n`):
  `exists_isHamiltonianCycle_top_colorCount_ge`,
  `exists_eventually_isHamiltonianCycle_top_colorCount_ge`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2602_23801

open SimpleGraph

/-! ### 1. Andersen's Theorem on Properly Edge-Coloured Complete Graphs -/

section AndersensTheorem

private lemma isSpanningLinearForest_sup_subgraphOfAdj {V : Type*} [Finite V] {G : SimpleGraph V}
    {F₁ : G.Subgraph} (hF₁ : IsSpanningLinearForest F₁) {u v : V} (hadj : G.Adj u v)
    (hnreach : ¬ F₁.spanningCoe.Reachable u v)
    (hdu : (F₁.neighborSet u).ncard ≤ 1) (hdv : (F₁.neighborSet v).ncard ≤ 1) :
    IsSpanningLinearForest (F₁ ⊔ G.subgraphOfAdj hadj) ∧
      (F₁ ⊔ G.subgraphOfAdj hadj).edgeSet.ncard = F₁.edgeSet.ncard + 1 := by
  let F₂ := F₁ ⊔ G.subgraphOfAdj hadj
  have hverts : F₂.verts = Set.univ := by simp [F₂, hF₁.verts_eq_univ]
  have hnotMem : s(u, v) ∉ F₁.edgeSet := fun he ↦
    hnreach (Adj.reachable (by rwa [Subgraph.spanningCoe_adj]))
  have hEdgeEq : F₂.edgeSet = insert s(u, v) F₁.edgeSet := by
    ext e; induction e using Sym2.ind with | h a b =>
    simp only [F₂, Subgraph.mem_edgeSet, Subgraph.sup_adj, subgraphOfAdj_adj, Set.mem_insert_iff,
      or_comm, eq_comm (a := s(u, v))]
  have hSpanEq : F₂.spanningCoe = F₁.spanningCoe ⊔ edge u v := by
    ext a b
    simp only [F₂, Subgraph.spanningCoe_adj, Subgraph.sup_adj, subgraphOfAdj_adj, sup_adj,
      edge_adj]
    refine ⟨fun h ↦ h.imp_right fun heq ↦ ?_, fun h ↦ h.imp_right fun ⟨heq, _⟩ ↦ ?_⟩
    · rcases Sym2.eq_iff.mp heq.symm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨.inl ⟨rfl, rfl⟩, G.ne_of_adj hadj⟩
      · exact ⟨.inr ⟨rfl, rfl⟩, (G.ne_of_adj hadj).symm⟩
    · exact heq.elim (fun ⟨h1, h2⟩ ↦ h1 ▸ h2 ▸ rfl) (fun ⟨h1, h2⟩ ↦ h1 ▸ h2 ▸ Sym2.eq_swap)
  have hF₁_acyc : F₁.spanningCoe.IsAcyclic :=
    (PathForest.spanningCoeIsoUniv hF₁.verts_eq_univ).isAcyclic_iff.mp
      hF₁.isLinearForestSubgraph.isAcyclic
  have hF₂_acyc : F₂.coe.IsAcyclic := by
    rw [(PathForest.spanningCoeIsoUniv hverts).isAcyclic_iff, hSpanEq]
    exact hF₁_acyc.sup_edge_of_not_reachable hnreach
  refine ⟨isSpanningLinearForest_iff.mpr ⟨fun x ↦ hverts ▸ Set.mem_univ x,
    isLinearForestSubgraph_iff_isAcyclic_and_ncard.mpr ⟨hF₂_acyc, fun w ↦ ?_⟩⟩,
    by rw [hEdgeEq, Set.ncard_insert_of_notMem hnotMem (Set.toFinite _)]⟩
  have hSub : F₂.neighborSet w ⊆ F₁.neighborSet w ∪ (G.subgraphOfAdj hadj).neighborSet w :=
    fun _ hz ↦ hz
  rcases eq_or_ne u w with rfl | hwu
  · have hSubU : (G.subgraphOfAdj hadj).neighborSet u ⊆ {v} := fun z hz ↦ by
      rw [Subgraph.mem_neighborSet, subgraphOfAdj_adj, Sym2.eq_iff] at hz
      exact hz.elim (fun ⟨_, h2⟩ ↦ Set.mem_singleton_iff.mpr h2.symm)
        (fun ⟨_, h2⟩ ↦ False.elim (G.ne_of_adj hadj h2.symm))
    exact ((Set.ncard_le_ncard hSub (Set.toFinite _)).trans (Set.ncard_union_le _ _)).trans
      (Nat.add_le_add hdu ((Set.ncard_le_ncard hSubU (Set.toFinite _)).trans_eq
        (Set.ncard_singleton v)))
  · rcases eq_or_ne v w with rfl | hwv
    · have hSubV : (G.subgraphOfAdj hadj).neighborSet v ⊆ {u} := fun z hz ↦ by
        rw [Subgraph.mem_neighborSet, subgraphOfAdj_adj, Sym2.eq_iff] at hz
        exact hz.elim (fun ⟨h1, _⟩ ↦ False.elim (G.ne_of_adj hadj h1))
          (fun ⟨h1, _⟩ ↦ Set.mem_singleton_iff.mpr h1.symm)
      exact ((Set.ncard_le_ncard hSub (Set.toFinite _)).trans (Set.ncard_union_le _ _)).trans
        (Nat.add_le_add hdv ((Set.ncard_le_ncard hSubV (Set.toFinite _)).trans_eq
          (Set.ncard_singleton u)))
    · have hEqW : F₂.neighborSet w = F₁.neighborSet w := by
        ext z; simp only [F₂, Subgraph.mem_neighborSet, Subgraph.sup_adj, subgraphOfAdj_adj]
        exact ⟨fun h ↦ h.elim id fun heq ↦ (Sym2.eq_iff.mp heq).elim
          (fun ⟨h1, _⟩ ↦ False.elim (hwu h1)) (fun ⟨_, h2⟩ ↦ False.elim (hwv h2)), Or.inl⟩
      rw [hEqW]; exact hF₁.isLinearForestSubgraph.ncard_neighborSet_le_two w

private lemma startPt_notMem_coloredNeighbors_of_rainbow_max {V α : Type*} [Finite V]
    {G : SimpleGraph V} {χ : G.EdgeLabeling α} {t : ℕ} (P : PathForest G t)
    (hrain : IsRainbowSubgraph P.toSubgraph χ)
    (hmax : ∀ F : G.Subgraph, IsSpanningLinearForest F → IsRainbowSubgraph F χ →
      F.edgeSet.ncard ≤ P.toSubgraph.edgeSet.ncard)
    {i j : Fin t} (hij : i < j) :
    P.startPt j ∉ coloredNeighbors G χ (P.reachableColors χ i.val) (P.startPt i) := by
  intro hmem
  obtain ⟨hadj_ij, hc_ij⟩ := mem_coloredNeighbors_iff.mp hmem
  obtain ⟨L, hV, hP, hLt, hN⟩ := P.exists_isValidChain_nodup χ i.isLt.le hc_ij
  have hNS : ∀ ℓ : Fin L.length, (L.get ℓ).2 ∉ P.startSet := fun ℓ ↦
    (PathForest.isValidChain_notStart_and_adj hV _ (L.get_mem ℓ)).1
  have hAdj : ∀ ℓ : Fin L.length, G.Adj (P.startPt (L.get ℓ).1) (L.get ℓ).2 := fun ℓ ↦
    (PathForest.isValidChain_notStart_and_adj hV _ (L.get_mem ℓ)).2.1
  let F₁ := P.listSurgerySubgraph L hAdj
  have hF₁_eq : F₁ = P.surgerySubgraph (fun ℓ ↦ (L.get ℓ).1) (fun ℓ ↦ (L.get ℓ).2) hAdj :=
    P.listSurgerySubgraph_def L hAdj
  have hsInj := (PathForest.strictAnti_get_fst hP).injective
  have hxInj := PathForest.injective_get_snd hN
  have hF₁_slf : IsSpanningLinearForest F₁ := by
    rw [hF₁_eq]; exact P.isSpanningLinearForest_surgerySubgraph hsInj hxInj hNS hAdj
  have hF₁_card : F₁.edgeSet.ncard = P.toSubgraph.edgeSet.ncard := by
    rw [hF₁_eq]; exact P.ncard_edgeSet_surgerySubgraph hxInj hNS hAdj
  have hi_not : ∀ ℓ : Fin L.length, (L.get ℓ).1 ≠ i := fun ℓ hEq ↦
    ne_of_lt (hLt _ (L.get_mem ℓ)) (congrArg Fin.val hEq)
  have hj_not : ∀ ℓ : Fin L.length, (L.get ℓ).1 ≠ j := fun ℓ hEq ↦
    ne_of_lt ((hLt _ (L.get_mem ℓ)).trans hij) (congrArg Fin.val hEq)
  have hdi_nr := P.untouched_startPt_surgerySubgraph hNS hAdj hi_not
  have hdj_nr := P.untouched_startPt_surgerySubgraph hNS hAdj hj_not
  rw [← hF₁_eq] at hdi_nr hdj_nr
  obtain ⟨hdi, hnri⟩ := hdi_nr
  obtain ⟨hdj, _⟩ := hdj_nr
  have hnreach : ¬ F₁.spanningCoe.Reachable (P.startPt i) (P.startPt j) :=
    fun hr ↦ hnri j hij.ne' hr.symm
  let F₂ := F₁ ⊔ G.subgraphOfAdj hadj_ij
  obtain ⟨hF₂_slf, hF₂_card⟩ :=
    isSpanningLinearForest_sup_subgraphOfAdj hF₁_slf hadj_ij hnreach hdi hdj
  change IsSpanningLinearForest F₂ at hF₂_slf
  change F₂.edgeSet.ncard = F₁.edgeSet.ncard + 1 at hF₂_card
  rw [hF₁_card] at hF₂_card
  have hAddMem : ∀ p ∈ L, ∀ hadj : G.Adj (P.startPt p.1) p.2,
      χ ⟨s(P.startPt p.1, p.2), hadj⟩ ∈ subgraphColorSet F₂ χ := fun p hp hadj ↦ by
    obtain ⟨ℓ, rfl⟩ := List.get_of_mem hp
    exact subgraphColorSet_mono_le χ le_sup_left
      (mem_subgraphColorSet_iff.mpr ⟨⟨s(P.startPt (L.get ℓ).1, (L.get ℓ).2), hadj⟩,
        (P.mem_edgeSet_listSurgerySubgraph L hAdj _).mpr (.inr ⟨ℓ, rfl⟩), rfl⟩)
  have hijMem : χ ⟨s(P.startPt i, P.startPt j), hadj_ij⟩ ∈ subgraphColorSet F₂ χ := by
    rw [subgraphColorSet_sup, subgraphColorSet_subgraphOfAdj]; exact .inr (Set.mem_singleton _)
  have hSubColor : subgraphColorSet P.toSubgraph χ ⊆ subgraphColorSet F₂ χ := by
    classical
    intro c hc; obtain ⟨z, hz, rfl⟩ := (P.mem_subgraphColorSet_toSubgraph_iff χ).mp hc
    by_cases hzMem : z ∈ L.map Prod.snd
    · obtain ⟨p, hpL, hpEq⟩ := List.mem_map.mp hzMem
      have hpNS : p.2 ∉ P.startSet := hpEq.symm ▸ hz
      rw [P.predColor_congr χ hz hpNS hpEq.symm]
      rcases PathForest.isValidChain_cover_predColor hV p hpL hpNS with
        hHead | ⟨q, hq, hadjQ, hEqQ⟩
      · rw [hHead]; exact hijMem
      · rw [hEqQ]; exact hAddMem q hq hadjQ
    · exact subgraphColorSet_mono_le χ le_sup_left
        (mem_subgraphColorSet_iff.mpr ⟨⟨P.predEdge z, P.predEdge_mem_graph_edgeSet hz⟩,
          (P.mem_edgeSet_listSurgerySubgraph L hAdj _).mpr (.inl ⟨P.predEdge_mem_edgeSet hz,
            fun ℓ hpe ↦ hzMem (P.predEdge_eq_imp (hNS ℓ) hz hpe.symm ▸
              List.mem_map_of_mem (L.get_mem ℓ))⟩),
          (P.predColor_def χ z hz).symm⟩)
  obtain ⟨cNew, hcNewF₂, hcNewC0⟩ :
      ∃ cNew ∈ subgraphColorSet F₂ χ, cNew ∈ P.reachableColors χ 0 :=
    (PathForest.isValidChain_exists_c0 hV).elim (fun ⟨_, hc0⟩ ↦ ⟨_, hijMem, hc0⟩)
      (fun ⟨p, hp, hadjP, hc0⟩ ↦ ⟨_, hAddMem p hp hadjP, hc0⟩)
  rw [P.reachableColors_zero] at hcNewC0
  have hColGe : P.toSubgraph.edgeSet.ncard + 1 ≤ subgraphColorCount F₂ χ := by
    have h1 := Set.ncard_le_ncard (Set.insert_subset hcNewF₂ hSubColor)
      (finite_subgraphColorSet F₂ χ)
    rwa [Set.ncard_insert_of_notMem hcNewC0.2 (finite_subgraphColorSet P.toSubgraph χ),
      ← subgraphColorCount_def, ← subgraphColorCount_def F₂ χ, hrain.colorCount_eq] at h1
  have hColLe : subgraphColorCount F₂ χ ≤ P.toSubgraph.edgeSet.ncard + 1 :=
    (subgraphColorCount_le_edgeSet_ncard F₂ χ).trans_eq hF₂_card
  have hColEq : subgraphColorCount F₂ χ = F₂.edgeSet.ncard := by
    rw [hF₂_card]; exact le_antisymm hColLe hColGe
  have hMaxLe := hmax F₂ hF₂_slf ((isRainbowSubgraph_iff_colorCount_eq F₂ χ).mpr hColEq)
  omega

private def concatTopPaths {V : Type*} {t : ℕ} (P : PathForest (⊤ : SimpleGraph V) t)
    (ht : 1 ≤ t) : ∀ (k : ℕ) (hk : k < t),
      (⊤ : SimpleGraph V).Walk (P.startPt ⟨0, ht⟩) (P.endPt ⟨k, hk⟩)
  | 0, _ => P.path ⟨0, ht⟩
  | k + 1, hk =>
    have hk' : k < t := Nat.lt_of_succ_lt hk
    have hidx_ne : (⟨k, hk'⟩ : Fin t) ≠ ⟨k + 1, hk⟩ := fun h ↦ by
      have hval := congrArg Fin.val h; dsimp at hval; omega
    have hne : P.endPt ⟨k, hk'⟩ ≠ P.startPt ⟨k + 1, hk⟩ := fun heq ↦
      Set.disjoint_left.mp (P.disjoint_support hidx_ne) (P.path ⟨k, hk'⟩).end_mem_support
        (by rw [heq]; exact (P.path ⟨k + 1, hk⟩).start_mem_support)
    (concatTopPaths P ht k hk').append
      (Walk.cons ((top_adj _ _).mpr hne) (P.path ⟨k + 1, hk⟩))

private lemma concatTopPaths_spec {V : Type*} {t : ℕ} (P : PathForest (⊤ : SimpleGraph V) t)
    (ht : 1 ≤ t) : ∀ (k : ℕ) (hk : k < t),
      (concatTopPaths P ht k hk).IsPath ∧
      (∀ x : V, x ∈ (concatTopPaths P ht k hk).support ↔
        ∃ i : Fin t, i.val ≤ k ∧ x ∈ (P.path i).support) ∧
      (∀ i : Fin t, i.val ≤ k → ∀ e ∈ (P.path i).edges, e ∈ (concatTopPaths P ht k hk).edges)
  | 0, _ => by
    dsimp only [concatTopPaths]
    refine ⟨P.isPath ⟨0, ht⟩, fun x ↦ ⟨fun hx ↦ ⟨⟨0, ht⟩, le_rfl, hx⟩, fun ⟨i, hi, hx⟩ ↦ ?_⟩,
      fun i hi e he ↦ ?_⟩
    · obtain rfl : i = ⟨0, ht⟩ := Fin.ext (Nat.le_zero.mp hi); exact hx
    · obtain rfl : i = ⟨0, ht⟩ := Fin.ext (Nat.le_zero.mp hi); exact he
  | k + 1, hk => by
    obtain ⟨ihP, ihS, ihE⟩ := concatTopPaths_spec P ht k (Nat.lt_of_succ_lt hk)
    let pPrev := concatTopPaths P ht k (Nat.lt_of_succ_lt hk)
    let qNext := P.path ⟨k + 1, hk⟩
    have hSuppEq : (concatTopPaths P ht (k + 1) hk).support = pPrev.support ++ qNext.support := by
      dsimp only [concatTopPaths]; rw [Walk.support_append, Walk.support_cons, List.tail_cons]
    have hDisj : pPrev.support.Disjoint qNext.support := fun x hx1 hx2 ↦ by
      obtain ⟨i, hiLe, hxi⟩ := (ihS x).mp hx1
      have hne_i : i ≠ ⟨k + 1, hk⟩ := fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega
      exact Set.disjoint_left.mp (P.disjoint_support hne_i) hxi hx2
    refine ⟨Walk.IsPath.mk' (hSuppEq ▸ List.nodup_append'.mpr
      ⟨ihP.support_nodup, (P.isPath _).support_nodup, hDisj⟩), fun x ↦ ?_, fun i hi e he ↦ ?_⟩
    · rw [hSuppEq, List.mem_append, ihS]
      refine ⟨fun h ↦ h.elim (fun ⟨i, hi, hx⟩ ↦ ⟨i, hi.trans (Nat.le_succ k), hx⟩)
        (fun hx ↦ ⟨⟨k + 1, hk⟩, le_rfl, hx⟩), fun ⟨i, hi, hx⟩ ↦ ?_⟩
      rcases Nat.lt_or_eq_of_le hi with hlt | heq
      · exact .inl ⟨i, Nat.lt_succ_iff.mp hlt, hx⟩
      · obtain rfl : i = ⟨k + 1, hk⟩ := Fin.ext heq; exact .inr hx
    · dsimp only [concatTopPaths]
      rw [Walk.edges_append, Walk.edges_cons, List.mem_append, List.mem_cons]
      rcases Nat.lt_or_eq_of_le hi with hlt | heq
      · exact .inl (ihE i (Nat.lt_succ_iff.mp hlt) e he)
      · obtain rfl : i = ⟨k + 1, hk⟩ := Fin.ext heq; exact .inr (.inr he)

private lemma exists_isHamiltonianCycle_top_of_pathForest {V α : Type*} [Fintype V]
    [DecidableEq V] (hn : 3 ≤ Fintype.card V) {t : ℕ} (ht : 1 ≤ t)
    (P : PathForest (⊤ : SimpleGraph V) t) (χ : (⊤ : SimpleGraph V).EdgeLabeling α) :
    ∃ (u : V) (C : (⊤ : SimpleGraph V).Walk u u),
      C.IsHamiltonianCycle ∧ subgraphColorCount P.toSubgraph χ ≤ walkColorCount C χ := by
  have hkt : t - 1 < t := Nat.sub_lt ht Nat.zero_lt_one
  let H := concatTopPaths P ht (t - 1) hkt
  obtain ⟨hHP, hHS, hHE⟩ := concatTopPaths_spec P ht (t - 1) hkt
  change H.IsPath at hHP
  have hHam : H.IsHamiltonian := hHP.isHamiltonian_of_mem fun x ↦
    let ⟨i, hi⟩ := P.cover x; (hHS x).mpr ⟨i, Nat.le_sub_one_of_lt i.isLt, hi⟩
  have hLen : H.length = Fintype.card V - 1 := hHam.length_eq
  have hne_end : P.endPt ⟨t - 1, hkt⟩ ≠ P.startPt ⟨0, ht⟩ := fun heq ↦ by
    have h0 : H.getVert 0 = H.getVert H.length := by
      rw [Walk.getVert_zero, Walk.getVert_length, heq]
    have hEqLen := hHP.getVert_injOn (Nat.zero_le H.length) (le_rfl : H.length ≤ H.length) h0
    omega
  have hadj_close : (⊤ : SimpleGraph V).Adj (P.endPt ⟨t - 1, hkt⟩) (P.startPt ⟨0, ht⟩) :=
    (top_adj _ _).mpr hne_end
  have hnotMem : s(P.endPt ⟨t - 1, hkt⟩, P.startPt ⟨0, ht⟩) ∉ H.edges := fun he ↦ by
    obtain ⟨k, hk, heq⟩ := (walk_mem_edges_iff_exists_getVert H).mp he
    rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have e1 := hHP.getVert_injOn (le_rfl : H.length ≤ H.length) hk.le
        (H.getVert_length.trans h1)
      have e2 := hHP.getVert_injOn (Nat.zero_le H.length) hk (H.getVert_zero.trans h2); omega
    · have e1 := hHP.getVert_injOn (le_rfl : H.length ≤ H.length) hk (H.getVert_length.trans h1)
      have e2 := hHP.getVert_injOn (Nat.zero_le H.length) hk.le
        (H.getVert_zero.trans h2); omega
  let C := Walk.cons hadj_close H
  have hCyc : C.IsCycle := (Walk.cons_isCycle_iff H hadj_close).mpr ⟨hHP, hnotMem⟩
  have hCLen : C.length = Fintype.card V := by rw [Walk.length_cons, hLen]; omega
  refine ⟨P.endPt ⟨t - 1, hkt⟩, C,
    Walk.isHamiltonianCycle_iff_isCycle_and_length_eq.mpr ⟨hCyc, hCLen⟩,
    subgraphColorCount_le_walk P.toSubgraph C χ fun e he ↦ ?_⟩
  obtain ⟨i, hi⟩ := P.mem_edgeSet_toSubgraph.mp he
  exact List.mem_cons_of_mem _ (hHE i (Nat.le_sub_one_of_lt i.isLt) e hi)

/-- **Andersen's theorem**: on a finite vertex set `V` with `3 ≤ Fintype.card V`, every proper
edge coloring `χ` of the complete graph `⊤ : SimpleGraph V` admits a Hamiltonian cycle using at
least `Fintype.card V - √(2 * Fintype.card V)` distinct colors. -/
theorem exists_isHamiltonianCycle_top_colorCount_ge {V : Type*} [Fintype V] [DecidableEq V]
    (hn : 3 ≤ Fintype.card V) {α : Type*} (χ : (⊤ : SimpleGraph V).EdgeLabeling α)
    (hχ : (⊤ : SimpleGraph V).IsProperEdgeColoring χ) :
    ∃ (u : V) (p : (⊤ : SimpleGraph V).Walk u u),
      p.IsHamiltonianCycle ∧
        (Fintype.card V : ℝ) - Real.sqrt (2 * (Fintype.card V : ℝ)) ≤
          (walkColorCount p χ : ℝ) := by
  let G : SimpleGraph V := ⊤
  let n := Fintype.card V
  let F_empty : G.Subgraph :=
    { verts := Set.univ, Adj := fun _ _ ↦ False, adj_sub := False.elim, edge_vert := False.elim,
      symm := ⟨fun _ _ ↦ False.elim⟩ }
  have hFe_slf : IsSpanningLinearForest F_empty :=
    isSpanningLinearForest_iff.mpr ⟨Set.mem_univ, isLinearForestSubgraph_iff_isAcyclic_and_ncard.mpr
      ⟨fun _ c hc ↦ False.elim (c.adj_snd hc.not_nil), fun w ↦ by
        have hEmp : F_empty.neighborSet w = ∅ := by ext; simp [F_empty]
        rw [hEmp]; simp⟩⟩
  have hFe_rain : IsRainbowSubgraph F_empty χ := isRainbowSubgraph_iff.mpr fun ⟨e, _⟩ _ h ↦ by
    induction e using Sym2.ind; exact False.elim h
  let S : Set ℕ := {m : ℕ | ∃ F : G.Subgraph,
    IsSpanningLinearForest F ∧ IsRainbowSubgraph F χ ∧ F.edgeSet.ncard = m}
  have hS_ne : S.Nonempty := ⟨F_empty.edgeSet.ncard, F_empty, hFe_slf, hFe_rain, rfl⟩
  have hS_bdd : BddAbove S := ⟨G.edgeSet.ncard, fun _ ⟨F, _, _, hm⟩ ↦
    hm ▸ Set.ncard_le_ncard F.edgeSet_subset (Set.toFinite _)⟩
  obtain ⟨F₀, hF₀_slf, hF₀_rain, hF₀_eq⟩ := Nat.sSup_mem hS_ne hS_bdd
  let t := Nat.card F₀.coe.ConnectedComponent
  obtain ⟨P, hP_eq⟩ := exists_pathForest_of_subgraph hF₀_slf (t := t) rfl
  have hPrain : IsRainbowSubgraph P.toSubgraph χ := hP_eq.symm ▸ hF₀_rain
  have hmax : ∀ F : G.Subgraph, IsSpanningLinearForest F → IsRainbowSubgraph F χ →
      F.edgeSet.ncard ≤ P.toSubgraph.edgeSet.ncard := fun F hF hR ↦ by
    rw [hP_eq, hF₀_eq]; exact le_csSup hS_bdd ⟨F, hF, hR, rfl⟩
  let m := P.toSubgraph.edgeSet.ncard
  have hm_col : subgraphColorCount P.toSubgraph χ = m := hPrain.colorCount_eq
  have hmt : m + t = n := by
    have h := P.isSpanningLinearForest_toSubgraph.ncard_edgeSet_add_card_connectedComponent
    rwa [P.card_connectedComponent_toSubgraph, Nat.card_eq_fintype_card] at h
  have ht1 : 1 ≤ t := by
    obtain ⟨v₀⟩ : Nonempty V := Fintype.card_pos_iff.mp (by omega)
    exact Nat.one_le_of_lt (P.cover v₀).choose.isLt
  let d : ℕ → ℕ := fun k ↦ (P.reachableColors χ k \ P.reachableColors χ 0).ncard
  have hd0 : d 0 = 0 := by simp [d]
  have hstep : ∀ i : Fin t, d i.val + (t - 1 - i.val) ≤ d (i.val + 1) := fun i ↦ by
    let Ni := coloredNeighbors G χ (P.reachableColors χ i.val) (P.startPt i)
    have h1 := ncard_neighborSet_add_sdiff_le hχ (finite_subgraphColorSet P.toSubgraph χ)
      (P.reachableColors_zero χ ▸ P.reachableColors_zero_subset χ i.val)
      (P.reachableColors_subset_allColorSet χ i.val) (P.startPt i)
    rw [G.ncard_neighborSet, show G.degree (P.startPt i) = n - 1 by simp [G, n],
      ← P.reachableColors_zero χ, ← subgraphColorCount_def] at h1
    change (n - 1) + d i.val ≤ Ni.ncard + subgraphColorCount P.toSubgraph χ at h1
    rw [hm_col] at h1
    let InitStart : Set V :=
      Set.range fun k : Fin i.val ↦ P.startPt ⟨k.val, k.isLt.trans i.isLt⟩
    have hNi_sub : Ni ⊆ (Ni \ P.startSet) ∪ InitStart := fun u hu ↦ by
      by_cases hS : u ∈ P.startSet
      · obtain ⟨j, rfl⟩ := P.mem_startSet_iff.mp hS
        rcases lt_trichotomy j i with hlt | rfl | hgt
        · exact .inr ⟨⟨j.val, hlt⟩, rfl⟩
        · exact False.elim (G.ne_of_adj (mem_coloredNeighbors_iff.mp hu).1 rfl)
        · exact False.elim (startPt_notMem_coloredNeighbors_of_rainbow_max P hPrain hmax hgt hu)
      · exact .inl ⟨hu, hS⟩
    have hInit_le : InitStart.ncard ≤ i.val := by
      have hInj :
          Function.Injective (fun k : Fin i.val ↦ P.startPt ⟨k.val, k.isLt.trans i.isLt⟩) :=
        fun _ _ h ↦ Fin.ext (Fin.mk.inj (P.startPt_injective h))
      rw [Set.ncard_range_of_injective hInj, Nat.card_fin]
    have h2 : Ni.ncard ≤ (Ni \ P.startSet).ncard + i.val :=
      ((Set.ncard_le_ncard hNi_sub (Set.toFinite _)).trans (Set.ncard_union_le _ _)).trans
        (Nat.add_le_add_left hInit_le _)
    have h3 : (Ni \ P.startSet).ncard ≤ d (i.val + 1) :=
      P.ncard_sdiff_startSet_le_reachableColors_sdiff χ i fun _ _ hu₁ hu₂ hfeq ↦
        P.predColor_inj_of_isRainbowSubgraph hPrain hu₁.2 hu₂.2 hfeq
    have hiLt := i.isLt; omega
  have hrec : ∀ k ≤ t, k * (2 * t - 1 - k) ≤ 2 * d k := by
    intro k; induction k with
    | zero => intro _; simp [hd0]
    | succ k ih =>
      intro hk; have hki : k < t := Nat.lt_of_succ_le hk
      have hih := ih hki.le; have hst := hstep ⟨k, hki⟩; dsimp at hst
      have hId : (k + 1) * (2 * t - 1 - (k + 1)) = k * (2 * t - 1 - k) + 2 * (t - 1 - k) := by
        obtain ⟨r, _⟩ : ∃ r, t = k + 1 + r := ⟨t - (k + 1), by omega⟩
        rw [show 2 * t - 1 - (k + 1) = k + 2 * r by omega,
          show 2 * t - 1 - k = k + 2 * r + 1 by omega, show t - 1 - k = r by omega]; ring
      omega
  have hdt_ge : t * (t - 1) ≤ 2 * d t := by
    have h := hrec t le_rfl; rwa [show 2 * t - 1 - t = t - 1 by omega] at h
  have hdt_le : d t ≤ m := by
    rw [← hm_col, subgraphColorCount_def]
    exact Set.ncard_le_ncard (P.reachableColors_sdiff_zero_subset_colorSet χ t)
      (finite_subgraphColorSet P.toSubgraph χ)
  have ht_sq_le : t * t ≤ 2 * n := by
    have hmul : t * (t - 1) + t = t * t := by
      rw [Nat.mul_sub_one, Nat.sub_add_cancel (Nat.le_mul_self t)]
    omega
  have ht_le_sqrt : (t : ℝ) ≤ Real.sqrt (2 * (n : ℝ)) := by
    apply Real.le_sqrt_of_sq_le
    have hcast : (t : ℝ) * (t : ℝ) ≤ 2 * (n : ℝ) := by exact_mod_cast ht_sq_le
    linarith [sq (t : ℝ)]
  obtain ⟨u, C, hC_ham, hC_col⟩ := exists_isHamiltonianCycle_top_of_pathForest hn ht1 P χ
  refine ⟨u, C, hC_ham, ?_⟩
  have hcol_r : (m : ℝ) ≤ (walkColorCount C χ : ℝ) := by
    rw [← hm_col]; exact_mod_cast hC_col
  have hmt_r : (m : ℝ) + (t : ℝ) = (n : ℝ) := by exact_mod_cast hmt
  linarith

/-- Asymptotic-threshold wrapper for Andersen's theorem: there exists `n₀ : ℕ` (`n₀ = 3`) such
that every properly edge-colored complete graph on `n ≥ n₀` vertices contains a Hamiltonian cycle
with at least `n - √(2 * n)` distinct colors. -/
theorem exists_eventually_isHamiltonianCycle_top_colorCount_ge :
    ∃ n₀ : ℕ, ∀ {V : Type*} [Fintype V] [DecidableEq V], n₀ ≤ Fintype.card V →
      ∀ {α : Type*} (χ : (⊤ : SimpleGraph V).EdgeLabeling α),
        (⊤ : SimpleGraph V).IsProperEdgeColoring χ →
          ∃ (u : V) (p : (⊤ : SimpleGraph V).Walk u u),
            p.IsHamiltonianCycle ∧ (Fintype.card V : ℝ) -
              Real.sqrt (2 * (Fintype.card V : ℝ)) ≤ (walkColorCount p χ : ℝ) := by
  refine ⟨3, ?_⟩; intro V _ _ hn α χ hχ
  exact exists_isHamiltonianCycle_top_colorCount_ge hn χ hχ

end AndersensTheorem

end Papers.arxiv_2602_23801
