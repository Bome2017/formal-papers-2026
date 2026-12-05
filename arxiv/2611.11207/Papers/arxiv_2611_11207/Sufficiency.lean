module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pingshan Li, "On the K\H{o}nig-Egerv\'{a}ry
   theorem for $k$-trees", arXiv:2611.11207 (v1), https://arxiv.org/abs/2611.11207. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2611_11207.Defs
public import Papers.arxiv_2611_11207.StructureClass

import Mathlib.Data.Set.Card
import Papers.arxiv_2611_11207.BlockReductions
import Papers.arxiv_2611_11207.ForestAndTio
import Papers.arxiv_2611_11207.Hereditary
import Papers.arxiv_2611_11207.NecessityComplete

/-!
# Sufficiency and Main Structural Characterization ($\mathcal{J}_k = \mathcal{H}_k$)

This file completes the sufficiency direction $\mathcal{H}_k \subseteq \mathcal{J}_k$ and
combines it with necessity (`Papers.«arxiv-2611.11207».necessity_inClassH_of_inClassJ`) to
establish the main theorem $\mathcal{J}_k = \mathcal{H}_k$ for every integer $k \ge 3$
(Section 3, lines 353–366 of `K-E-theorem_for_trees.tex`).

## Main declarations

- `Papers.«arxiv-2611.11207».genKMatchingNum_eq_genKVertexCoverNum_of_inClassH`:
  $\nu_k(G) = \tau_k(G)$ for every finite graph $G \in \mathcal{H}_k$ ($k \ge 3$).
- `Papers.«arxiv-2611.11207».sufficiency_inClassJ_of_inClassH`:
  $\mathcal{H}_k \subseteq \mathcal{J}_k$ for $k \ge 3$.
- `Papers.«arxiv-2611.11207».konig_egervary_k_tree`:
  for every integer $k \ge 3$ and finite graph $G$, $G \in \mathcal{J}_k \iff G \in \mathcal{H}_k$.

## Source correspondence

- `K-E-theorem_for_trees.tex`, Section 3 (Theorem at
  lines 268–269, sufficiency proof at lines 353–366), `arXiv:2611.11207v1`.

-/

namespace Papers.arxiv_2611_11207

open SimpleGraph
open scoped Graph

public section

private lemma card_add_edgeSet_induce_lt {V : Type*} [Finite V] (G : SimpleGraph V)
    {S : Set V} (hne : Sᶜ.Nonempty) :
    Nat.card ↥S + (G.induce S).edgeSet.ncard < Nat.card V + G.edgeSet.ncard := by
  have hS_lt : Nat.card ↥S < Nat.card V := by
    rw [Nat.card_coe_set_eq, ← Set.ncard_univ (α := V)]
    refine Set.ncard_lt_ncard ?_ (Set.toFinite Set.univ)
    rw [Set.ssubset_univ_iff]
    intro h
    obtain ⟨v, hv⟩ := hne
    exact hv (h ▸ Set.mem_univ v)
  have hE_le : (G.induce S).edgeSet.ncard ≤ G.edgeSet.ncard := by
    let f : Sym2 ↥S → Sym2 V := Sym2.map Subtype.val
    have hinj : Function.Injective f := Sym2.map.injective Subtype.coe_injective
    have himg : f '' (G.induce S).edgeSet ⊆ G.edgeSet := by
      rintro _ ⟨e, he, rfl⟩
      induction e using Sym2.ind with
      | _ u v =>
        simpa [f, mem_edgeSet] using he
    have hle := Set.ncard_le_ncard himg (Set.toFinite G.edgeSet)
    rwa [Set.ncard_image_of_injective _ hinj] at hle
  omega

private lemma genKVertexCoverNum_eq_zero_of_card_lt {V : Type*} [Finite V] (G : SimpleGraph V)
    {k : ℕ} (hk : 1 ≤ k) (hcard : Nat.card V < k) : genKVertexCoverNum G k = 0 := by
  have hcov : IsGenKVertexCover G k (∅ : Set V) := by
    rw [isGenKVertexCover_iff_forall_component_ncard_lt G hk]
    intro C
    have himg : Subtype.val '' C.supp ⊆ (Set.univ : Set V) := Set.subset_univ _
    have hle := Set.ncard_le_ncard himg (Set.toFinite _)
    rw [Set.ncard_image_of_injective _ Subtype.coe_injective, Set.ncard_univ] at hle
    exact lt_of_le_of_lt hle hcard
  have h0 := genKVertexCoverNum_le_ncard (G := G) (k := k) Set.finite_empty hcov
  rw [Set.ncard_empty] at h0
  exact Nat.eq_zero_of_le_zero h0

private lemma exists_mem_vertexSet_of_isSub {V : Type*} {G : SimpleGraph V} {B : Set V}
    {k : ℕ} {H : Graph V V} (hB : IsNontrivialBlock G B) (hsub : IsSub G B k H) :
    V(H).Nonempty := by
  rcases (isSub_def G B k H).mp hsub with
    ⟨_, _, pieces, ep, _, _, _, _, _, hunion, hlink, _, _, _⟩
  by_contra hempty
  rw [Set.not_nonempty_iff_eq_empty] at hempty
  obtain ⟨b, hbB⟩ := hB.isBlock.nonempty
  have hb_union : b ∈ ⋃ e, pieces e := by
    rw [hunion, hempty, Set.sdiff_empty]
    exact hbB
  rw [Set.mem_iUnion] at hb_union
  obtain ⟨e, _⟩ := hb_union
  have hmem : (ep e).1 ∈ V(H) := (hlink e).left_mem
  rw [hempty] at hmem
  exact hmem

private theorem genKMatchingNum_eq_genKVertexCoverNum_of_inClassH_aux {k : ℕ} (hk : 3 ≤ k) :
    ∀ n : ℕ, ∀ {W : Type*} [Finite W] (G : SimpleGraph W),
      Nat.card W + G.edgeSet.ncard ≤ n → InClassH G k →
      genKMatchingNum G k = genKVertexCoverNum G k := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro W _ G hn hH
    by_cases hconn : G.Connected
    · by_cases hno : ∀ B : Set W, ¬ IsNontrivialBlock G B
      · have htree : G.IsTree := isTree_of_connected_forall_not_isNontrivialBlock hconn hno
        exact isTree_genKMatchingNum_eq G htree (by omega)
      · push Not at hno
        obtain ⟨B, hB⟩ := hno
        rcases (inClassH_def G k).mp hH B hB with h1 | h2 | h3
        · obtain ⟨hend, hcard⟩ := h1
          obtain ⟨hM, hV⟩ := endblock_order_k_reduction hk hconn hB hend hcard
          rw [hM, hV]
          have hne : (Bᶜ)ᶜ.Nonempty := by
            rw [compl_compl]
            exact hB.isBlock.nonempty
          have hlt := lt_of_lt_of_le (card_add_edgeSet_induce_lt G hne) hn
          have hH' : InClassH (G.induce Bᶜ) k := inClassH_induce hk hH Bᶜ
          rw [ih _ hlt (G.induce Bᶜ) le_rfl hH']
        · obtain ⟨hBk, hcut_le, hsmall⟩ := h2
          have hreg : ∃ r ∈ B,
              (B ∪ ⋃ x ∈ cutVerticesIn G B \ {r}, attachmentSet G B x).ncard ≤ k ∧
              (G.induce (B ∪ ⋃ x ∈ cutVerticesIn G B \ {r}, attachmentSet G B x)).Connected ∧
              ∀ u ∈ (B ∪ ⋃ x ∈ cutVerticesIn G B \ {r}, attachmentSet G B x) \ {r},
                ∀ v ∉ (B ∪ ⋃ x ∈ cutVerticesIn G B \ {r}, attachmentSet G B x), ¬ G.Adj u v :=
            (small_region_iff hB.isBlock k).mp (Or.inr ⟨hBk, hcut_le, hsmall⟩)
          obtain ⟨r, hrB, hU_card, hU_conn, hU_iso⟩ := hreg
          obtain ⟨G', hG'conn, hE_lt, hM_eq, hV_eq, hH'⟩ :=
            small_region_spanning_tree_reduction hk hconn hB hBk hH hrB hU_card hU_conn hU_iso
          have hlt : Nat.card W + G'.edgeSet.ncard < n := by omega
          rw [← hM_eq, ← hV_eq]
          exact ih _ hlt G' le_rfl hH'
        · obtain ⟨H, hsub, hcut⟩ := h3
          obtain ⟨hM, hV⟩ := subdivision_block_reduction hk hconn hB hsub hcut
          rw [hM, hV]
          have hne : ((V(H))ᶜ)ᶜ.Nonempty := by
            rw [compl_compl]
            exact exists_mem_vertexSet_of_isSub hB hsub
          have hlt := lt_of_lt_of_le (card_add_edgeSet_induce_lt G hne) hn
          have hH' : InClassH (G.induce (V(H))ᶜ) k := inClassH_induce hk hH (V(H))ᶜ
          rw [ih _ hlt (G.induce (V(H))ᶜ) le_rfl hH']
    · by_cases hempty : IsEmpty W
      · have hcard : Nat.card W < k := by simp only [Nat.card_of_isEmpty]; omega
        rw [genKMatchingNum_eq_zero_of_card_lt G (by omega) hcard,
          genKVertexCoverNum_eq_zero_of_card_lt G (by omega) hcard]
      · rw [not_isEmpty_iff] at hempty
        have hcomp_not_all : ∀ C : G.ConnectedComponent, (C.suppᶜ).Nonempty := by
          intro C
          by_contra hnone
          rw [Set.not_nonempty_iff_eq_empty, Set.compl_empty_iff] at hnone
          apply hconn
          rw [connected_iff]
          refine ⟨fun a b ↦ ?_, hempty⟩
          have ha : a ∈ C.supp := hnone ▸ Set.mem_univ a
          have hb : b ∈ C.supp := hnone ▸ Set.mem_univ b
          rw [ConnectedComponent.mem_supp_iff] at ha hb
          exact ConnectedComponent.eq.mp (ha.trans hb.symm)
        rw [genKMatchingNum_eq_sum_connectedComponent G (by omega),
          genKVertexCoverNum_eq_sum_connectedComponent G k]
        refine finsum_congr fun C ↦ ?_
        have hlt := lt_of_lt_of_le (card_add_edgeSet_induce_lt G (hcomp_not_all C)) hn
        have hHC : InClassH (G.induce C.supp) k := (inClassH_iff_forall_component G k).mp hH C
        exact ih _ hlt (G.induce C.supp) le_rfl hHC

/-- For every integer `k ≥ 3` and every finite graph `G ∈ \mathcal{H}_k`, the generalized
$k$-matching number equals the generalized $k$-vertex cover number: $\nu_k(G) = \tau_k(G)$. -/
theorem genKMatchingNum_eq_genKVertexCoverNum_of_inClassH {V : Type*} [Finite V]
    {G : SimpleGraph V} {k : ℕ} (hk : 3 ≤ k) (hH : InClassH G k) :
    genKMatchingNum G k = genKVertexCoverNum G k :=
  genKMatchingNum_eq_genKVertexCoverNum_of_inClassH_aux hk _ G le_rfl hH

/-- **Sufficiency direction of the König-Egerváry theorem for $k$-trees** (Section 3,
$\mathcal{H}_k \subseteq \mathcal{J}_k$): every finite graph `G` in $\mathcal{H}_k$ ($k \ge 3$)
belongs to $\mathcal{J}_k$. -/
theorem sufficiency_inClassJ_of_inClassH {V : Type*} [Finite V] {G : SimpleGraph V} {k : ℕ}
    (hk : 3 ≤ k) (hH : InClassH G k) : InClassJ G k := by
  rw [inClassJ_def]
  intro S
  exact genKMatchingNum_eq_genKVertexCoverNum_of_inClassH hk (inClassH_induce hk hH S)

/-- **Main Theorem (König-Egerváry theorem for $k$-trees)** (Section 3, lines 268–269): for
every integer $k \ge 3$ and every finite graph `G`, `G` belongs to $\mathcal{J}_k$ if and only if
`G` belongs to $\mathcal{H}_k$. -/
theorem konig_egervary_k_tree {V : Type*} [Finite V] (G : SimpleGraph V) {k : ℕ}
    (hk : 3 ≤ k) : InClassJ G k ↔ InClassH G k :=
  ⟨necessity_inClassH_of_inClassJ hk, sufficiency_inClassJ_of_inClassH hk⟩

end

end Papers.arxiv_2611_11207
