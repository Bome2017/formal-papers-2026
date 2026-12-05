module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Audace A. V. Dossou-Olory, Eric O. D.
   Andriantiana, Valisoa R. M. Rakotonarivo, Zekhaya B. Shozi, "Ratio of the number of
   $\mathbf{1}$-nearly independent vertex subsets and the Merrifield-Simmons index",
   arXiv:2604.11813 (v1), https://arxiv.org/abs/2604.11813v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Papers.arxiv_2604_11813.Preliminaries

/-!
# Upper Bounds for Trees and Forests

This module formalizes all upper bounds and extremal characterizations for trees and forests from
Section 4 of Audace A. V. Dossou-Olory, Eric O. D. Andriantiana, Valisoa R. M. Rakotonarivo, and
Zekhaya B. Shozi, *"Ratio of the number of $\mathbf{1}$-nearly independent vertex subsets and the
Merrifield-Simmons index"* (`arXiv:2604.11813v1`), under standard Lean axioms.

## Main declarations

- **Leaf deletion ratio and recursive bounds on trees**:
  `merrifieldSimmonsIndex_deleteVerts_closedNeighborSet_div_le_of_isTree`,
  `nearlyIndepRatio_le_of_isTree_of_degree_eq_one`.
- **Sharp $\frac{1}{3}(n - 1)$ forest upper bound and path evaluations**:
  `nearlyIndepRatio_le_one_third_mul_card_sub_one_of_isAcyclic`,
  `nearlyIndepRatio_pathGraph_one`, `nearlyIndepRatio_pathGraph_two`,
  `nearlyIndepRatio_eq_one_third_mul_card_sub_one_iff_of_isAcyclic`.
- **Weighted-average leaf decomposition for trees**:
  `merrifieldSimmonsIndex_eq_two_mul_add_of_isTree`,
  `nearlyIndepRatio_eq_weighted_avg_of_isTree`.
- **Improved $\frac{1}{4} n - \frac{1}{6}$ forest upper bound and equality characterization**:
  `nearlyIndepRatio_le_one_fourth_mul_card_sub_one_sixth_of_isAcyclic`,
  `nearlyIndepRatio_pathGraph_two_eq_one_fourth_sub_one_sixth`,
  `nearlyIndepRatio_eq_one_fourth_mul_card_sub_one_sixth_iff_of_isAcyclic`.
- **Non-degenerate intended-domain forest witness ($P_3 \oplus_g P_2$)**:
  `isAcyclic_pathGraph_three_sum_pathGraph_two`,
  `nearlyIndepRatio_pathGraph_three_sum_pathGraph_two`,
  `nearlyIndepRatio_pathGraph_three_sum_pathGraph_two_lt_bounds`.

## Source correspondence

- `Ratio.tex`, Section 4 (`\label{Sec:UPP}`, lines 441–633):
  - `\label{Lem:1}`: `merrifieldSimmonsIndex_deleteVerts_closedNeighborSet_div_le_of_isTree`.
  - `\label{Lem:2}`: `nearlyIndepRatio_le_of_isTree_of_degree_eq_one`.
  - `\label{MaxForest}`: `nearlyIndepRatio_le_one_third_mul_card_sub_one_of_isAcyclic`,
    `nearlyIndepRatio_pathGraph_one`, `nearlyIndepRatio_pathGraph_two`,
    `nearlyIndepRatio_eq_one_third_mul_card_sub_one_iff_of_isAcyclic`.
  - `\label{Lem:SimpleQ}`: `merrifieldSimmonsIndex_eq_two_mul_add_of_isTree`,
    `nearlyIndepRatio_eq_weighted_avg_of_isTree`.
  - Unlabeled final theorem (lines 595–632):
    `nearlyIndepRatio_le_one_fourth_mul_card_sub_one_sixth_of_isAcyclic`,
    `nearlyIndepRatio_pathGraph_two_eq_one_fourth_sub_one_sixth`,
    `nearlyIndepRatio_eq_one_fourth_mul_card_sub_one_sixth_iff_of_isAcyclic`,
    `isAcyclic_pathGraph_three_sum_pathGraph_two`,
    `nearlyIndepRatio_pathGraph_three_sum_pathGraph_two`,
    `nearlyIndepRatio_pathGraph_three_sum_pathGraph_two_lt_bounds`.

## Formalization Notes

None in Section 4.
-/

@[expose] public section

open scoped BigOperators SimpleGraph

namespace Papers.arxiv_2604_11813

/-! ### 1. Private Structural Helpers for Leaf Deletion and Forest Components -/

section PrivateHelpers

private theorem two_le_card_of_degree_eq_one {V : Type*} [Fintype V] {G : SimpleGraph V} {v : V}
    [Fintype (G.neighborSet v)] (hv : G.degree v = 1) : 2 ≤ Fintype.card V := by
  obtain ⟨u, hadj, _⟩ := SimpleGraph.degree_eq_one_iff_existsUnique_adj.mp hv
  have : Nontrivial V := ⟨⟨v, u, G.ne_of_adj hadj⟩⟩
  exact Fintype.one_lt_card

private theorem unique_adj_of_degree_eq_one {V : Type*} {G : SimpleGraph V} {v u : V}
    [Fintype (G.neighborSet v)] (hv : G.degree v = 1) (hadj : G.Adj v u) :
    ∀ w, G.Adj v w → w = u := by
  obtain ⟨u₀, _, hu₀⟩ := SimpleGraph.degree_eq_one_iff_existsUnique_adj.mp hv
  exact fun w hw ↦ (hu₀ w hw).trans (hu₀ u hadj).symm

private theorem isTree_deleteVerts_singleton_of_degree_eq_one {V : Type*} [Fintype V]
    {T : SimpleGraph V} {v : V} [Fintype (T.neighborSet v)] (hT : T.IsTree)
    (hv : T.degree v = 1) : (deleteVerts T {v}).IsTree :=
  ⟨(deleteVertsIsoInduceCompl T {v}).connected_iff.mpr
      (hT.connected.induce_compl_singleton_of_degree_eq_one hv),
    hT.isAcyclic.of_comap _⟩

private theorem cast_nearlyIndepCount_one_eq_mul_ratio {W : Type*} [Fintype W]
    (H : SimpleGraph W) :
    (nearlyIndepCount H 1 : ℝ) = (H.merrifieldSimmonsIndex : ℝ) * nearlyIndepRatio H := by
  have hpos : (H.merrifieldSimmonsIndex : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp H.one_le_merrifieldSimmonsIndex)
  rw [nearlyIndepRatio_def, mul_div_cancel₀ _ hpos]

/-- Second-level deletion recurrence $\sigma_0(G - v) = \sigma_0(G - N_G[v]) + \sigma_0(G - N_G[u])$
when `v` has unique neighbor `u` with `v ≠ u`. -/
private theorem merrifieldSimmonsIndex_deleteVerts_singleton_eq_add {V : Type*} [Fintype V]
    {G : SimpleGraph V} {v u : V} (hvu : v ≠ u) (hadj : G.Adj v u)
    (huniq : ∀ w, G.Adj v w → w = u) :
    (deleteVerts G {v}).merrifieldSimmonsIndex =
      (deleteVerts G (G.closedNeighborSet v)).merrifieldSimmonsIndex +
        (deleteVerts G (G.closedNeighborSet u)).merrifieldSimmonsIndex := by
  let u' : complFinset ({v} : Set V) :=
    ⟨u, mem_complFinset.mpr (by simpa using hvu.symm)⟩
  rw [merrifieldSimmonsIndex_eq_deleteVerts_add (deleteVerts G {v}) u']
  have hset₁ : ({u'} : Set (complFinset ({v} : Set V))) =
      {x : complFinset ({v} : Set V) | x.1 ∈ ({u} : Set V)} := by
    ext x
    dsimp only [u']
    simp only [Set.mem_singleton_iff, Set.mem_ofPred_eq, Subtype.ext_iff]
  have hunion₁ : ({v} : Set V) ∪ {u} = G.closedNeighborSet v := by
    rw [closedNeighborSet_eq_pair_of_unique_adj hadj huniq]
    ext x
    simp [or_comm]
  have hset₂ : (deleteVerts G {v}).closedNeighborSet u' =
      {x : complFinset ({v} : Set V) | x.1 ∈ G.closedNeighborSet u} := by
    ext x
    dsimp only [u']
    simp only [SimpleGraph.mem_closedNeighborSet, Set.mem_ofPred_eq, Subtype.ext_iff,
      deleteVerts_adj, @eq_comm _ x.1 u]
  have hunion₂ : ({v} : Set V) ∪ G.closedNeighborSet u = G.closedNeighborSet u :=
    Set.union_eq_self_of_subset_left (Set.singleton_subset_iff.mpr (Or.inr hadj.symm))
  have hiso₁ : deleteVerts (deleteVerts G {v}) {u'} ≃g deleteVerts G (G.closedNeighborSet v) :=
    (deleteVertsCongr (deleteVerts G {v}) hset₁).trans
      ((deleteVertsIterIso G {v} {u}).trans (deleteVertsCongr G hunion₁))
  have hiso₂ : deleteVerts (deleteVerts G {v}) ((deleteVerts G {v}).closedNeighborSet u') ≃g
      deleteVerts G (G.closedNeighborSet u) :=
    (deleteVertsCongr (deleteVerts G {v}) hset₂).trans
      ((deleteVertsIterIso G {v} (G.closedNeighborSet u)).trans (deleteVertsCongr G hunion₂))
  rw [hiso₁.merrifieldSimmonsIndex_eq, hiso₂.merrifieldSimmonsIndex_eq]

/-- Leaf specialization of the $\sigma_1$ recurrence:
$\sigma_1(G) = \sigma_1(G - v) + \sigma_1(G - N_G[v]) + \sigma_0(G - N_G[u])$. -/
private theorem nearlyIndepCount_one_eq_of_unique_adj {V : Type*} [Fintype V]
    {G : SimpleGraph V} {v u : V} (hadj : G.Adj v u) (huniq : ∀ w, G.Adj v w → w = u) :
    nearlyIndepCount G 1 =
      nearlyIndepCount (deleteVerts G {v}) 1 +
        nearlyIndepCount (deleteVerts G (G.closedNeighborSet v)) 1 +
        (deleteVerts G (G.closedNeighborSet u)).merrifieldSimmonsIndex := by
  rw [nearlyIndepCount_one_eq_deleteVerts_add G v,
    openNeighborFinset_eq_singleton_of_unique_adj hadj huniq, Finset.sum_singleton]
  have hunion : G.closedNeighborSet v ∪ G.closedNeighborSet u = G.closedNeighborSet u :=
    Set.union_eq_self_of_subset_left (closedNeighborSet_subset_of_unique_adj hadj huniq)
  rw [(deleteVertsCongr G hunion).merrifieldSimmonsIndex_eq]

/-- Every simple graph on `Fin 2` is either `⊥` or `⊤`. -/
private theorem eq_bot_or_eq_top_fin_two (G : SimpleGraph (Fin 2)) : G = ⊥ ∨ G = ⊤ := by
  classical
  by_cases h : G.Adj 0 1
  · have h' : G.Adj 1 0 := h.symm
    refine Or.inr ?_
    ext a b
    fin_cases a <;> fin_cases b <;> simp_all
  · have h' : ¬ G.Adj 1 0 := fun h10 ↦ h h10.symm
    refine Or.inl ?_
    ext a b
    fin_cases a <;> fin_cases b <;> simp_all

/-- Every simple graph on a `2`-element vertex set is either `⊥` or isomorphic to $P_2$. -/
private theorem eq_bot_or_iso_pathGraph_two_of_card_eq_two {W : Type*} [Fintype W]
    (F : SimpleGraph W) (hcard : Fintype.card W = 2) :
    F = ⊥ ∨ Nonempty (F ≃g SimpleGraph.pathGraph 2) := by
  let e : W ≃ Fin 2 := Fintype.equivFinOfCardEq hcard
  let F' : SimpleGraph (Fin 2) := F.comap e.symm.toEmbedding
  let iso : F ≃g F' := { toEquiv := e, map_rel_iff' := by simp [F'] }
  rcases eq_bot_or_eq_top_fin_two F' with hbot | htop
  · refine Or.inl (nearlyIndepRatio_eq_zero_iff.mp ?_)
    rw [nearlyIndepRatio_congr iso, hbot, nearlyIndepRatio_bot]
  · refine Or.inr ⟨iso.trans ?_⟩
    rw [htop, ← SimpleGraph.pathGraph_two_eq_top]

/-- A disconnected graph on a nonempty finite vertex set has at least `2` connected components. -/
private theorem two_le_card_connectedComponentsFinset_of_not_connected {W : Type*} [Fintype W]
    [Nonempty W] {G : SimpleGraph W} (hnc : ¬ G.Connected) :
    2 ≤ (connectedComponentsFinset G).card := by
  rw [card_connectedComponentsFinset]
  let _ : Fintype G.ConnectedComponent := Fintype.ofFinite G.ConnectedComponent
  rw [Nat.card_eq_fintype_card]
  have : Nonempty G.ConnectedComponent := ⟨G.connectedComponentMk (Classical.arbitrary W)⟩
  have hpos : 1 ≤ Fintype.card G.ConnectedComponent := Fintype.card_pos
  by_contra hlt
  have hle1 : Fintype.card G.ConnectedComponent ≤ 1 := by omega
  have hsub : Subsingleton G.ConnectedComponent := Fintype.card_le_one_iff_subsingleton.mp hle1
  exact hnc ⟨fun x y ↦ SimpleGraph.ConnectedComponent.exact (hsub.elim _ _)⟩

/-- In a disconnected graph on a nonempty finite vertex set, every connected component has strictly
fewer vertices than the whole graph. -/
private theorem card_compFinset_lt_of_not_connected {W : Type*} [Fintype W] [Nonempty W]
    {G : SimpleGraph W} (hnc : ¬ G.Connected) (C : G.ConnectedComponent) :
    Fintype.card (compFinset C) < Fintype.card W := by
  classical
  have h2 := two_le_card_connectedComponentsFinset_of_not_connected hnc
  have h1lt : 1 < (connectedComponentsFinset G).card := by omega
  obtain ⟨C₁, hC₁, C₂, hC₂, hne⟩ := Finset.one_lt_card.mp h1lt
  obtain ⟨C', _, hC'ne⟩ : ∃ C' ∈ connectedComponentsFinset G, C' ≠ C := by
    by_cases h : C₁ = C
    · exact ⟨C₂, hC₂, h ▸ hne.symm⟩
    · exact ⟨C₁, hC₁, h⟩
  have hpair : ({C, C'} : Finset G.ConnectedComponent) ⊆ connectedComponentsFinset G := by
    intro X _
    exact mem_connectedComponentsFinset G X
  have hle := Finset.sum_le_sum_of_subset (f := fun X ↦ Fintype.card (compFinset X)) hpair
  rw [Finset.sum_pair hC'ne.symm, sum_card_compFinset] at hle
  have hC'_pos : 1 ≤ Fintype.card (compFinset C') := by
    have : Nonempty (compFinset C') := (connected_compGraph C').nonempty
    exact Fintype.card_pos
  omega

private theorem div_one_add_le_of_le {A B c x : ℝ} (hAB : A ≤ B) (hc : 0 < 1 + c)
    (hx : 0 < 1 + x) (hcx : c ≤ x) :
    (x * A + B) / (1 + x) ≤ (c * A + B) / (1 + c) := by
  rw [div_le_div_iff₀ hx hc]
  have hprod : 0 ≤ (B - A) * (x - c) := mul_nonneg (sub_nonneg.mpr hAB) (sub_nonneg.mpr hcx)
  linarith

private theorem inv_ratio_ge_of_div_le {s₁ s₂ p : ℝ} (hs₁ : 0 < s₁) (hs₂ : 0 < s₂) (hp : 0 < p)
    (hle : s₂ / s₁ ≤ 1 - 1 / (p + 1)) :
    (p + 1) / p ≤ s₁ / s₂ := by
  have hp1 : 0 < p + 1 := by linarith
  have hmul₁ : (s₂ / s₁) * (p + 1) ≤ (1 - 1 / (p + 1)) * (p + 1) :=
    mul_le_mul_of_nonneg_right hle hp1.le
  have hrhs : (1 - 1 / (p + 1)) * (p + 1) = p := by
    rw [sub_mul, one_mul, one_div_mul_cancel hp1.ne']
    ring
  rw [hrhs] at hmul₁
  have hmul₂ : (s₂ / s₁) * (p + 1) * s₁ ≤ p * s₁ := mul_le_mul_of_nonneg_right hmul₁ hs₁.le
  have hlhs : (s₂ / s₁) * (p + 1) * s₁ = (p + 1) * s₂ := by
    calc
      (s₂ / s₁) * (p + 1) * s₁ = (s₂ / s₁ * s₁) * (p + 1) := by ring
      _ = s₂ * (p + 1) := by rw [div_mul_cancel₀ _ hs₁.ne']
      _ = (p + 1) * s₂ := by ring
  rw [hlhs] at hmul₂
  rw [div_le_div_iff₀ hp hs₂]
  linarith

/-- Extracts a leaf `v` and its unique neighbor `u` in a tree of order `n ≥ 3`, together with the
orders `n - 1` and `n - 2` and nonemptiness of `F - v` and `F - N_F[v]`. -/
private theorem exists_leaf_deleteVerts_cards {W : Type*} [Fintype W] {F : SimpleGraph W}
    [DecidableRel F.Adj] {n : ℕ} (hn3 : 3 ≤ n) (hcard : Fintype.card W = n)
    (hTree : F.IsTree) :
    ∃ v u : W, F.degree v = 1 ∧ F.Adj v u ∧ (∀ w, F.Adj v w → w = u) ∧
      F.closedNeighborSet v = {v, u} ∧
      Fintype.card (complFinset ({v} : Set W)) = n - 1 ∧
      Fintype.card (complFinset (F.closedNeighborSet v)) = n - 2 ∧
      Nonempty (complFinset ({v} : Set W)) ∧
      Nonempty (complFinset (F.closedNeighborSet v)) := by
  have : Nontrivial W := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨v, hv⟩ := hTree.exists_vert_degree_one_of_nontrivial
  obtain ⟨u, hadj, huniq⟩ := SimpleGraph.degree_eq_one_iff_existsUnique_adj.mp hv
  have huniq' : ∀ w, F.Adj v w → w = u := fun w hw ↦ huniq w hw
  have hclosed : F.closedNeighborSet v = {v, u} :=
    closedNeighborSet_eq_pair_of_unique_adj hadj huniq'
  have hcard₁ : Fintype.card (complFinset ({v} : Set W)) = n - 1 := by
    rw [card_complFinset_singleton, hcard]
  have hcard₂ : Fintype.card (complFinset (F.closedNeighborSet v)) = n - 2 := by
    rw [hclosed, card_complFinset_pair (F.ne_of_adj hadj), hcard]
  exact ⟨v, u, hv, hadj, huniq', hclosed, hcard₁, hcard₂,
    Fintype.card_pos_iff.mp (by omega), Fintype.card_pos_iff.mp (by omega)⟩

/-- Strict affine upper bound $Q(F) < a n - c$ for any disconnected graph `F` of order `n` whose
connected components each satisfy $Q(C) \le a |C| - c$ with `0 < c`. -/
private theorem nearlyIndepRatio_lt_linear_of_not_connected {W : Type*} [Fintype W] [Nonempty W]
    {F : SimpleGraph W} {n : ℕ} (hnc : ¬ F.Connected) (hcard : Fintype.card W = n) {a c : ℝ}
    (hc : 0 < c)
    (hcomp : ∀ C : F.ConnectedComponent,
      nearlyIndepRatio (compGraph C) ≤ a * (Fintype.card (compFinset C) : ℝ) - c) :
    nearlyIndepRatio F < a * (n : ℝ) - c := by
  have hm2 : 2 ≤ (connectedComponentsFinset F).card :=
    two_le_card_connectedComponentsFinset_of_not_connected hnc
  rw [nearlyIndepRatio_eq_sum_connectedComponentsFinset F]
  have hsum_le :
      (∑ C ∈ connectedComponentsFinset F, nearlyIndepRatio (compGraph C)) ≤
        ∑ C ∈ connectedComponentsFinset F, (a * (Fintype.card (compFinset C) : ℝ) - c) :=
    Finset.sum_le_sum fun C _ ↦ hcomp C
  have hsum_eq :
      (∑ C ∈ connectedComponentsFinset F, (a * (Fintype.card (compFinset C) : ℝ) - c)) =
        a * (n : ℝ) - ((connectedComponentsFinset F).card : ℝ) * c := by
    have hcard_sum :
        (∑ C ∈ connectedComponentsFinset F, (Fintype.card (compFinset C) : ℝ)) = (n : ℝ) := by
      rw [← Nat.cast_sum, sum_card_compFinset, hcard]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, hcard_sum]
  have hm2_real : (2 : ℝ) ≤ ((connectedComponentsFinset F).card : ℝ) := by exact_mod_cast hm2
  have hmc : 2 * c ≤ ((connectedComponentsFinset F).card : ℝ) * c :=
    mul_le_mul_of_nonneg_right hm2_real hc.le
  linarith

end PrivateHelpers

/-! ### 2. Leaf Ratio Bounds on Trees -/

/-- For a tree `T` of order $|V| \ge 2$ and a leaf `v` (`T.degree v = 1`),
$\sigma_0(T - N_T[v]) / \sigma_0(T - v) \le 1 - 1 / (2^{|V| - 2} + 1)$. -/
theorem merrifieldSimmonsIndex_deleteVerts_closedNeighborSet_div_le_of_isTree
    {V : Type*} [Fintype V] {T : SimpleGraph V} {v : V} [Fintype (T.neighborSet v)]
    (hT : T.IsTree) (hv : T.degree v = 1) :
    ((deleteVerts T (T.closedNeighborSet v)).merrifieldSimmonsIndex : ℝ) /
      ((deleteVerts T {v}).merrifieldSimmonsIndex : ℝ) ≤
      1 - 1 / ((2 : ℝ) ^ (Fintype.card V - 2) + 1) := by
  have hn : 2 ≤ Fintype.card V := two_le_card_of_degree_eq_one hv
  obtain ⟨u, hadj, huniq⟩ := SimpleGraph.degree_eq_one_iff_existsUnique_adj.mp hv
  have hvu : v ≠ u := T.ne_of_adj hadj
  have hrec := merrifieldSimmonsIndex_deleteVerts_singleton_eq_add hvu hadj fun w hw ↦ huniq w hw
  have hNu_pos : 1 ≤ (deleteVerts T (T.closedNeighborSet u)).merrifieldSimmonsIndex :=
    (deleteVerts T (T.closedNeighborSet u)).one_le_merrifieldSimmonsIndex
  have hdiff_nat :
      (deleteVerts T (T.closedNeighborSet v)).merrifieldSimmonsIndex + 1 ≤
        (deleteVerts T {v}).merrifieldSimmonsIndex := by omega
  have hT_del : (deleteVerts T {v}).IsTree := isTree_deleteVerts_singleton_of_degree_eq_one hT hv
  have hstar := merrifieldSimmonsIndex_le_finStarGraph_of_connected hT_del.connected
  rw [card_complFinset_singleton, merrifieldSimmonsIndex_finStarGraph (by omega)] at hstar
  have hsub_eq : Fintype.card V - 1 - 1 = Fintype.card V - 2 := by omega
  rw [hsub_eq] at hstar
  let sNv : ℝ := ((deleteVerts T (T.closedNeighborSet v)).merrifieldSimmonsIndex : ℝ)
  let sv : ℝ := ((deleteVerts T {v}).merrifieldSimmonsIndex : ℝ)
  let B : ℝ := (2 : ℝ) ^ (Fintype.card V - 2) + 1
  have hsv_pos : 0 < sv :=
    Nat.cast_pos.mpr (deleteVerts T {v}).one_le_merrifieldSimmonsIndex
  have hdiff : sNv ≤ sv - 1 := by
    have hcast : sNv + 1 ≤ sv := by
      dsimp only [sNv, sv]
      exact_mod_cast hdiff_nat
    linarith
  have hsv_le_B : sv ≤ B := by
    dsimp only [sv, B]
    exact_mod_cast hstar
  have h1 : sNv / sv ≤ 1 - 1 / sv := by
    have hstep : sNv / sv ≤ (sv - 1) / sv := div_le_div_of_nonneg_right hdiff hsv_pos.le
    rwa [sub_div, div_self hsv_pos.ne'] at hstep
  have h2 : 1 / B ≤ 1 / sv := one_div_le_one_div_of_le hsv_pos hsv_le_B
  linarith

/-- Recursive upper bound on $Q(T)$ for a tree `T` at a leaf `v` (`T.degree v = 1`). -/
theorem nearlyIndepRatio_le_of_isTree_of_degree_eq_one
    {V : Type*} [Fintype V] {T : SimpleGraph V} {v : V} [Fintype (T.neighborSet v)]
    (hT : T.IsTree) (hv : T.degree v = 1) :
    nearlyIndepRatio T ≤
      ((((deleteVerts T {v}).merrifieldSimmonsIndex : ℝ) /
          ((deleteVerts T (T.closedNeighborSet v)).merrifieldSimmonsIndex : ℝ)) *
        nearlyIndepRatio (deleteVerts T {v}) + 1 +
        nearlyIndepRatio (deleteVerts T (T.closedNeighborSet v))) /
      (1 + ((deleteVerts T {v}).merrifieldSimmonsIndex : ℝ) /
          ((deleteVerts T (T.closedNeighborSet v)).merrifieldSimmonsIndex : ℝ)) := by
  obtain ⟨u, hadj, huniq⟩ := SimpleGraph.degree_eq_one_iff_existsUnique_adj.mp hv
  have hvu : v ≠ u := fun h ↦ hT.dist_ne_of_adj v hadj (congrArg (T.dist v) h)
  have huniq' : ∀ w, T.Adj v w → w = u := fun w hw ↦ huniq w hw
  have hsub : T.closedNeighborSet v ⊆ T.closedNeighborSet u :=
    closedNeighborSet_subset_of_unique_adj hadj huniq'
  have hanti_nat :
      (deleteVerts T (T.closedNeighborSet u)).merrifieldSimmonsIndex ≤
        (deleteVerts T (T.closedNeighborSet v)).merrifieldSimmonsIndex :=
    merrifieldSimmonsIndex_deleteVerts_anti T hsub
  have hrec0 := merrifieldSimmonsIndex_eq_deleteVerts_add T v
  have hrec0' := merrifieldSimmonsIndex_deleteVerts_singleton_eq_add hvu hadj huniq'
  have hrec1 := nearlyIndepCount_one_eq_of_unique_adj hadj huniq'
  let sv : ℝ := ((deleteVerts T {v}).merrifieldSimmonsIndex : ℝ)
  let sNv : ℝ := ((deleteVerts T (T.closedNeighborSet v)).merrifieldSimmonsIndex : ℝ)
  let sNu : ℝ := ((deleteVerts T (T.closedNeighborSet u)).merrifieldSimmonsIndex : ℝ)
  have hsNv_pos : 0 < sNv :=
    Nat.cast_pos.mpr (deleteVerts T (T.closedNeighborSet v)).one_le_merrifieldSimmonsIndex
  have hsNu_pos : 0 < sNu :=
    Nat.cast_pos.mpr (deleteVerts T (T.closedNeighborSet u)).one_le_merrifieldSimmonsIndex
  have hsv_eq : sv = sNv + sNu := by
    dsimp only [sv, sNv, sNu]
    exact_mod_cast hrec0'
  have hsT_eq : (T.merrifieldSimmonsIndex : ℝ) = sv + sNv := by
    dsimp only [sv, sNv]
    exact_mod_cast hrec0
  have hanti : sNu ≤ sNv := by
    dsimp only [sNu, sNv]
    exact_mod_cast hanti_nat
  have hs1_eq : (nearlyIndepCount T 1 : ℝ) =
      sv * nearlyIndepRatio (deleteVerts T {v}) +
        sNv * nearlyIndepRatio (deleteVerts T (T.closedNeighborSet v)) + sNu := by
    have hcast : (nearlyIndepCount T 1 : ℝ) =
        (nearlyIndepCount (deleteVerts T {v}) 1 : ℝ) +
          (nearlyIndepCount (deleteVerts T (T.closedNeighborSet v)) 1 : ℝ) + sNu := by
      dsimp only [sNu]
      rw [hrec1]
      push_cast
      rfl
    rw [hcast, cast_nearlyIndepCount_one_eq_mul_ratio, cast_nearlyIndepCount_one_eq_mul_ratio]
  have hQ_le : nearlyIndepRatio T ≤
      (sv * nearlyIndepRatio (deleteVerts T {v}) +
        sNv * nearlyIndepRatio (deleteVerts T (T.closedNeighborSet v)) + sNv) / (sv + sNv) := by
    rw [nearlyIndepRatio_def, hs1_eq, hsT_eq]
    refine div_le_div_of_nonneg_right ?_ (by linarith)
    linarith
  have hrhs_eq :
      (sv * nearlyIndepRatio (deleteVerts T {v}) +
        sNv * nearlyIndepRatio (deleteVerts T (T.closedNeighborSet v)) + sNv) / (sv + sNv) =
      ((sv / sNv) * nearlyIndepRatio (deleteVerts T {v}) + 1 +
        nearlyIndepRatio (deleteVerts T (T.closedNeighborSet v))) / (1 + sv / sNv) := by
    have hden1 : sv + sNv ≠ 0 := by linarith
    have hden2 : 1 + sv / sNv ≠ 0 := by
      have hdiv_pos : 0 < sv / sNv := div_pos (by linarith) hsNv_pos
      linarith
    rw [div_eq_div_iff hden1 hden2]
    calc
      (sv * nearlyIndepRatio (deleteVerts T {v}) +
          sNv * nearlyIndepRatio (deleteVerts T (T.closedNeighborSet v)) + sNv) * (1 + sv / sNv)
        = (sv * nearlyIndepRatio (deleteVerts T {v}) +
            sNv * nearlyIndepRatio (deleteVerts T (T.closedNeighborSet v)) + sNv) *
            ((sNv + sv) / sNv) := by
            rw [add_div, div_self hsNv_pos.ne']
      _ = ((sv / sNv * sNv) * nearlyIndepRatio (deleteVerts T {v}) + sNv +
            sNv * nearlyIndepRatio (deleteVerts T (T.closedNeighborSet v))) *
            ((sv + sNv) / sNv) := by
            rw [div_mul_cancel₀ _ hsNv_pos.ne']
            ring
      _ = ((sv / sNv) * nearlyIndepRatio (deleteVerts T {v}) + 1 +
            nearlyIndepRatio (deleteVerts T (T.closedNeighborSet v))) *
            (sNv * ((sv + sNv) / sNv)) := by ring
      _ = ((sv / sNv) * nearlyIndepRatio (deleteVerts T {v}) + 1 +
            nearlyIndepRatio (deleteVerts T (T.closedNeighborSet v))) * (sv + sNv) := by
            rw [mul_div_cancel₀ _ hsNv_pos.ne']
  exact hQ_le.trans_eq hrhs_eq

/-! ### 3. Sharp $\frac{1}{3}(n - 1)$ Upper Bound for Forests -/

private theorem nearlyIndepRatio_forest_one_third_aux :
    ∀ (n : ℕ) {W : Type*} [Fintype W] [Nonempty W] (F : SimpleGraph W),
      Fintype.card W = n → F.IsAcyclic →
      nearlyIndepRatio F ≤ (1 : ℝ) / 3 * ((n : ℝ) - 1) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro W _ _ F hcard hF
    classical
    have hn_pos : 1 ≤ n := hcard ▸ Fintype.card_pos
    by_cases hn1 : n = 1
    · subst hn1
      have hsub : Subsingleton W := Fintype.card_le_one_iff_subsingleton.mp hcard.le
      rw [nearlyIndepRatio_subsingleton]
      norm_num
    · by_cases hn2 : n = 2
      · subst hn2
        rcases eq_bot_or_iso_pathGraph_two_of_card_eq_two F hcard with rfl | h2
        · rw [nearlyIndepRatio_bot]
          norm_num
        · cases h2 with | intro iso =>
          rw [nearlyIndepRatio_congr iso, SimpleGraph.pathGraph_two_eq_top,
            nearlyIndepRatio_top_fin_two]
          norm_num
      · have hn3 : 3 ≤ n := by omega
        by_cases hconn : F.Connected
        · obtain ⟨v, _, hv, _, _, _, hcard₁, hcard₂, hne₁, hne₂⟩ :=
            exists_leaf_deleteVerts_cards hn3 hcard ⟨hconn, hF⟩
          have hQ₁ := @ih (n - 1) (by omega) _ _ hne₁ (deleteVerts F {v}) hcard₁ (hF.of_comap _)
          have hQ₂ := @ih (n - 2) (by omega) _ _ hne₂
            (deleteVerts F (F.closedNeighborSet v)) hcard₂ (hF.of_comap _)
          rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one] at hQ₁
          rw [Nat.cast_sub (by omega : 2 ≤ n), Nat.cast_ofNat] at hQ₂
          let s₁ : ℝ := ((deleteVerts F {v}).merrifieldSimmonsIndex : ℝ)
          let s₂ : ℝ := ((deleteVerts F (F.closedNeighborSet v)).merrifieldSimmonsIndex : ℝ)
          let x : ℝ := s₁ / s₂
          let p : ℝ := (2 : ℝ) ^ (n - 2)
          let c : ℝ := (p + 1) / p
          have hs₁_pos : 0 < s₁ :=
            Nat.cast_pos.mpr (deleteVerts F {v}).one_le_merrifieldSimmonsIndex
          have hs₂_pos : 0 < s₂ :=
            Nat.cast_pos.mpr (deleteVerts F (F.closedNeighborSet v)).one_le_merrifieldSimmonsIndex
          have hx_pos : 0 < x := div_pos hs₁_pos hs₂_pos
          have hp_pos : 0 < p := by positivity
          have hlem7 :=
            merrifieldSimmonsIndex_deleteVerts_closedNeighborSet_div_le_of_isTree ⟨hconn, hF⟩ hv
          rw [hcard] at hlem7
          have hcx : c ≤ x := inv_ratio_ge_of_div_le hs₁_pos hs₂_pos hp_pos hlem7
          have hc_ge_one : 1 ≤ c := by
            dsimp only [c]
            rw [le_div_iff₀ hp_pos]
            linarith
          have hlem8 := nearlyIndepRatio_le_of_isTree_of_degree_eq_one ⟨hconn, hF⟩ hv
          let A : ℝ := (1 : ℝ) / 3 * ((n : ℝ) - 2)
          let B : ℝ := 1 + (1 : ℝ) / 3 * ((n : ℝ) - 3)
          have hstep1 : nearlyIndepRatio F ≤ (x * A + B) / (1 + x) := by
            have hmul : x * nearlyIndepRatio (deleteVerts F {v}) ≤ x * A := by
              refine mul_le_mul_of_nonneg_left ?_ hx_pos.le
              dsimp only [A]
              linarith
            have hden_nonneg : (0 : ℝ) ≤ 1 + x := by linarith
            refine hlem8.trans ?_
            dsimp only [x, s₁, s₂, A, B] at hden_nonneg hmul hQ₂ ⊢
            refine div_le_div_of_nonneg_right ?_ hden_nonneg
            linarith
          have hAB : A ≤ B := by
            dsimp only [A, B]
            linarith
          have hstep2 : (x * A + B) / (1 + x) ≤ (c * A + B) / (1 + c) :=
            div_one_add_le_of_le hAB (by linarith) (by linarith) hcx
          have hstep3 : (c * A + B) / (1 + c) ≤ (1 : ℝ) / 3 * ((n : ℝ) - 1) := by
            rw [div_le_iff₀ (by linarith : 0 < 1 + c)]
            dsimp only [A, B]
            linarith
          exact (hstep1.trans hstep2).trans hstep3
        · have hlt := nearlyIndepRatio_lt_linear_of_not_connected hconn hcard
            (a := (1 : ℝ) / 3) (c := (1 : ℝ) / 3) (by norm_num) fun C ↦ by
              have hltC : Fintype.card (compFinset C) < n :=
                hcard ▸ card_compFinset_lt_of_not_connected hconn C
              have : Nonempty (compFinset C) := (connected_compGraph C).nonempty
              have hC := ih (Fintype.card (compFinset C)) hltC (compGraph C) rfl
                (isTree_compGraph_of_isAcyclic hF C).isAcyclic
              linarith
          linarith

/-- Sharp upper bound $Q(F) \le \frac{1}{3}(|V| - 1)$ for every nonempty finite forest `F`. -/
theorem nearlyIndepRatio_le_one_third_mul_card_sub_one_of_isAcyclic
    {V : Type*} [Fintype V] [Nonempty V] {F : SimpleGraph V} (hF : F.IsAcyclic) :
    nearlyIndepRatio F ≤ (1 : ℝ) / 3 * ((Fintype.card V : ℝ) - 1) :=
  nearlyIndepRatio_forest_one_third_aux (Fintype.card V) F rfl hF

/-- Attainment of $\frac{1}{3}(n - 1)$ at the $1$-vertex path graph $P_1$. -/
theorem nearlyIndepRatio_pathGraph_one :
    nearlyIndepRatio (SimpleGraph.pathGraph 1) =
      (1 : ℝ) / 3 * ((Fintype.card (Fin 1) : ℝ) - 1) := by
  rw [nearlyIndepRatio_subsingleton, Fintype.card_fin]
  norm_num

/-- Attainment of $\frac{1}{3}(n - 1)$ at the $2$-vertex path graph $P_2$. -/
theorem nearlyIndepRatio_pathGraph_two :
    nearlyIndepRatio (SimpleGraph.pathGraph 2) =
      (1 : ℝ) / 3 * ((Fintype.card (Fin 2) : ℝ) - 1) := by
  rw [SimpleGraph.pathGraph_two_eq_top, nearlyIndepRatio_top_fin_two, Fintype.card_fin]
  norm_num

/-! ### 4. Weighted-Average Leaf Decomposition for Trees -/

/-- For a leaf `v` (`T.degree v = 1`) attached to `u` (`T.Adj v u`) in a tree `T`,
$\sigma_0(T) = 2 \sigma_0(T - N_T[v]) + \sigma_0(T - N_T[u])$. -/
theorem merrifieldSimmonsIndex_eq_two_mul_add_of_isTree
    {V : Type*} [Fintype V] {T : SimpleGraph V} {v u : V} [Fintype (T.neighborSet v)]
    (hT : T.IsTree) (hv : T.degree v = 1) (hadj : T.Adj v u) :
    T.merrifieldSimmonsIndex =
      2 * (deleteVerts T (T.closedNeighborSet v)).merrifieldSimmonsIndex +
        (deleteVerts T (T.closedNeighborSet u)).merrifieldSimmonsIndex := by
  have hvu : v ≠ u := fun h ↦ hT.dist_ne_of_adj v hadj (congrArg (T.dist v) h)
  have huniq : ∀ w, T.Adj v w → w = u := unique_adj_of_degree_eq_one hv hadj
  have hrec0 := merrifieldSimmonsIndex_eq_deleteVerts_add T v
  have hrec0' := merrifieldSimmonsIndex_deleteVerts_singleton_eq_add hvu hadj huniq
  omega

/-- Exact convex-combination decomposition of $Q(T)$ at a leaf `v` attached to `u` in a tree `T`. -/
theorem nearlyIndepRatio_eq_weighted_avg_of_isTree
    {V : Type*} [Fintype V] {T : SimpleGraph V} {v u : V} [Fintype (T.neighborSet v)]
    (hT : T.IsTree) (hv : T.degree v = 1) (hadj : T.Adj v u) :
    nearlyIndepRatio T =
      (2 * ((deleteVerts T (T.closedNeighborSet v)).merrifieldSimmonsIndex : ℝ) /
          (T.merrifieldSimmonsIndex : ℝ)) *
        ((1 : ℝ) / 2 * (nearlyIndepRatio (deleteVerts T {v}) +
          nearlyIndepRatio (deleteVerts T (T.closedNeighborSet v)))) +
      (((deleteVerts T (T.closedNeighborSet u)).merrifieldSimmonsIndex : ℝ) /
          (T.merrifieldSimmonsIndex : ℝ)) *
        (1 + nearlyIndepRatio (deleteVerts T {v})) := by
  have huniq : ∀ w, T.Adj v w → w = u := unique_adj_of_degree_eq_one hv hadj
  have h0 := merrifieldSimmonsIndex_eq_two_mul_add_of_isTree hT hv hadj
  have h0_del := merrifieldSimmonsIndex_eq_deleteVerts_add T v
  have hsv_nat :
      (deleteVerts T {v}).merrifieldSimmonsIndex =
        (deleteVerts T (T.closedNeighborSet v)).merrifieldSimmonsIndex +
          (deleteVerts T (T.closedNeighborSet u)).merrifieldSimmonsIndex := by omega
  have hsv :
      ((deleteVerts T {v}).merrifieldSimmonsIndex : ℝ) =
        ((deleteVerts T (T.closedNeighborSet v)).merrifieldSimmonsIndex : ℝ) +
          ((deleteVerts T (T.closedNeighborSet u)).merrifieldSimmonsIndex : ℝ) := by
    exact_mod_cast hsv_nat
  have hrec1 := nearlyIndepCount_one_eq_of_unique_adj hadj huniq
  have hs1 :
      (nearlyIndepCount T 1 : ℝ) =
        ((deleteVerts T {v}).merrifieldSimmonsIndex : ℝ) *
            nearlyIndepRatio (deleteVerts T {v}) +
          ((deleteVerts T (T.closedNeighborSet v)).merrifieldSimmonsIndex : ℝ) *
            nearlyIndepRatio (deleteVerts T (T.closedNeighborSet v)) +
          ((deleteVerts T (T.closedNeighborSet u)).merrifieldSimmonsIndex : ℝ) := by
    have hcast :
        (nearlyIndepCount T 1 : ℝ) =
          (nearlyIndepCount (deleteVerts T {v}) 1 : ℝ) +
            (nearlyIndepCount (deleteVerts T (T.closedNeighborSet v)) 1 : ℝ) +
            ((deleteVerts T (T.closedNeighborSet u)).merrifieldSimmonsIndex : ℝ) := by
      exact_mod_cast hrec1
    rw [hcast, cast_nearlyIndepCount_one_eq_mul_ratio, cast_nearlyIndepCount_one_eq_mul_ratio]
  rw [nearlyIndepRatio_def, hs1, hsv]
  ring

/-! ### 5. Improved $\frac{1}{4} n - \frac{1}{6}$ Upper Bound and Equality Characterizations -/

private theorem exists_weighted_avg_rho_of_isTree {W : Type*} [Fintype W] {F : SimpleGraph W}
    {v u : W} [Fintype (F.neighborSet v)] (hTree : F.IsTree) (hv : F.degree v = 1)
    (hadj : F.Adj v u) :
    ∃ ρ : ℝ, (2 : ℝ) / 3 ≤ ρ ∧ ρ < 1 ∧
      nearlyIndepRatio F =
        (1 - ρ / 2) * nearlyIndepRatio (deleteVerts F {v}) +
          (ρ / 2) * nearlyIndepRatio (deleteVerts F (F.closedNeighborSet v)) + (1 - ρ) := by
  have huniq : ∀ w, F.Adj v w → w = u := unique_adj_of_degree_eq_one hv hadj
  let sNv : ℝ := ((deleteVerts F (F.closedNeighborSet v)).merrifieldSimmonsIndex : ℝ)
  let sNu : ℝ := ((deleteVerts F (F.closedNeighborSet u)).merrifieldSimmonsIndex : ℝ)
  let sF : ℝ := (F.merrifieldSimmonsIndex : ℝ)
  have hsNv_pos : 0 < sNv :=
    Nat.cast_pos.mpr (deleteVerts F (F.closedNeighborSet v)).one_le_merrifieldSimmonsIndex
  have hsNu_pos : 0 < sNu :=
    Nat.cast_pos.mpr (deleteVerts F (F.closedNeighborSet u)).one_le_merrifieldSimmonsIndex
  have hsF_eq : sF = 2 * sNv + sNu := by
    dsimp only [sF, sNv, sNu]
    exact_mod_cast merrifieldSimmonsIndex_eq_two_mul_add_of_isTree hTree hv hadj
  have hsF_pos : 0 < sF := by linarith
  have hanti : sNu ≤ sNv := by
    dsimp only [sNu, sNv]
    exact_mod_cast merrifieldSimmonsIndex_deleteVerts_anti F
      (closedNeighborSet_subset_of_unique_adj hadj huniq)
  let ρ : ℝ := 2 * sNv / sF
  have h1_sub_ρ : 1 - ρ = sNu / sF := by
    dsimp only [ρ]
    rw [sub_div' hsF_pos.ne', hsF_eq]
    ring
  refine ⟨ρ, ?_, ?_, ?_⟩
  · dsimp only [ρ]
    rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 3) hsF_pos, hsF_eq]
    linarith
  · have hpos_diff : 0 < 1 - ρ := by
      rw [h1_sub_ρ]
      exact div_pos hsNu_pos hsF_pos
    linarith
  · have hw := nearlyIndepRatio_eq_weighted_avg_of_isTree hTree hv hadj
    change nearlyIndepRatio F =
      ρ * ((1 : ℝ) / 2 * (nearlyIndepRatio (deleteVerts F {v}) +
        nearlyIndepRatio (deleteVerts F (F.closedNeighborSet v)))) +
      (sNu / sF) * (1 + nearlyIndepRatio (deleteVerts F {v})) at hw
    rw [← h1_sub_ρ] at hw
    rw [hw]
    ring

private theorem nearlyIndepRatio_forest_one_fourth_aux :
    ∀ (n : ℕ) {W : Type*} [Fintype W] [Nonempty W] (F : SimpleGraph W),
      Fintype.card W = n → F.IsAcyclic →
      nearlyIndepRatio F ≤ (1 : ℝ) / 4 * (n : ℝ) - (1 : ℝ) / 6 := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro W _ _ F hcard hF
    classical
    have hn_pos : 1 ≤ n := hcard ▸ Fintype.card_pos
    by_cases hn1 : n = 1
    · subst hn1
      have hsub : Subsingleton W := Fintype.card_le_one_iff_subsingleton.mp hcard.le
      rw [nearlyIndepRatio_subsingleton]
      norm_num
    · by_cases hn2 : n = 2
      · subst hn2
        rcases eq_bot_or_iso_pathGraph_two_of_card_eq_two F hcard with rfl | h2
        · rw [nearlyIndepRatio_bot]
          norm_num
        · cases h2 with | intro iso =>
          rw [nearlyIndepRatio_congr iso, nearlyIndepRatio_pathGraph_two, Fintype.card_fin]
          norm_num
      · have hn3 : 3 ≤ n := by omega
        by_cases hconn : F.Connected
        · obtain ⟨v, u, hv, hadj, _, _, hcard₁, hcard₂, hne₁, hne₂⟩ :=
            exists_leaf_deleteVerts_cards hn3 hcard ⟨hconn, hF⟩
          have hQ₁ := @ih (n - 1) (by omega) _ _ hne₁ (deleteVerts F {v}) hcard₁ (hF.of_comap _)
          have hQ₂ := @ih (n - 2) (by omega) _ _ hne₂
            (deleteVerts F (F.closedNeighborSet v)) hcard₂ (hF.of_comap _)
          rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one] at hQ₁
          rw [Nat.cast_sub (by omega : 2 ≤ n), Nat.cast_ofNat] at hQ₂
          obtain ⟨ρ, hρ_ge, hρ_lt, hw⟩ := exists_weighted_avg_rho_of_isTree ⟨hconn, hF⟩ hv hadj
          have hle₁ := mul_le_mul_of_nonneg_left hQ₁ (by linarith : (0 : ℝ) ≤ 1 - ρ / 2)
          have hle₂ := mul_le_mul_of_nonneg_left hQ₂ (by linarith : (0 : ℝ) ≤ ρ / 2)
          linarith
        · exact (nearlyIndepRatio_lt_linear_of_not_connected hconn hcard
            (a := (1 : ℝ) / 4) (c := (1 : ℝ) / 6) (by norm_num) fun C ↦ by
              have hltC : Fintype.card (compFinset C) < n :=
                hcard ▸ card_compFinset_lt_of_not_connected hconn C
              have : Nonempty (compFinset C) := (connected_compGraph C).nonempty
              exact ih (Fintype.card (compFinset C)) hltC (compGraph C) rfl
                (isTree_compGraph_of_isAcyclic hF C).isAcyclic).le

/-- Improved upper bound $Q(F) \le \frac{1}{4} |V| - \frac{1}{6}$ for every nonempty finite forest
`F`. -/
theorem nearlyIndepRatio_le_one_fourth_mul_card_sub_one_sixth_of_isAcyclic
    {V : Type*} [Fintype V] [Nonempty V] {F : SimpleGraph V} (hF : F.IsAcyclic) :
    nearlyIndepRatio F ≤ (1 : ℝ) / 4 * (Fintype.card V : ℝ) - (1 : ℝ) / 6 :=
  nearlyIndepRatio_forest_one_fourth_aux (Fintype.card V) F rfl hF

/-- Attainment of $\frac{1}{4} n - \frac{1}{6}$ at the $2$-vertex path graph $P_2$. -/
theorem nearlyIndepRatio_pathGraph_two_eq_one_fourth_sub_one_sixth :
    nearlyIndepRatio (SimpleGraph.pathGraph 2) =
      (1 : ℝ) / 4 * (Fintype.card (Fin 2) : ℝ) - (1 : ℝ) / 6 := by
  rw [SimpleGraph.pathGraph_two_eq_top, nearlyIndepRatio_top_fin_two, Fintype.card_fin]
  norm_num

/-- Strict upper bound $Q(F) < \frac{1}{4} |V| - \frac{1}{6}$ for every finite forest `F` of order
$|V| \ge 3$. -/
private theorem nearlyIndepRatio_lt_one_fourth_of_three_le :
    ∀ (n : ℕ) {W : Type*} [Fintype W] (F : SimpleGraph W),
      3 ≤ n → Fintype.card W = n → F.IsAcyclic →
      nearlyIndepRatio F < (1 : ℝ) / 4 * (n : ℝ) - (1 : ℝ) / 6 := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro W _ F hn3 hcard hF
    classical
    have : Nonempty W := Fintype.card_pos_iff.mp (by omega)
    by_cases hconn : F.Connected
    · obtain ⟨v, u, hv, hadj, huniq', hclosed, hcard₁, hcard₂, hne₁, hne₂⟩ :=
        exists_leaf_deleteVerts_cards hn3 hcard ⟨hconn, hF⟩
      let T₁ := deleteVerts F {v}
      let T₂ := deleteVerts F (F.closedNeighborSet v)
      by_cases hn3_eq : n = 3
      · subst hn3_eq
        have hsub₂ : Subsingleton (complFinset (F.closedNeighborSet v)) :=
          Fintype.card_le_one_iff_subsingleton.mp (by omega)
        have hT₂_bot : T₂ = ⊥ := by
          ext x y
          simp [hsub₂.elim x y]
        have hsNv_nat : T₂.merrifieldSimmonsIndex = 2 := by
          rw [hT₂_bot, PaperLib.SimpleGraph.merrifieldSimmonsIndex_bot, hcard₂]
          norm_num
        have hNu_empty : IsEmpty (complFinset (F.closedNeighborSet u)) := by
          refine ⟨fun ⟨w, hw⟩ ↦ ?_⟩
          have hwnot : w ∉ F.closedNeighborSet u := mem_complFinset.mp hw
          have hwu : w ≠ u := fun h ↦ hwnot (Or.inl h)
          have hnuw : ¬ F.Adj u w := fun h ↦ hwnot (Or.inr h)
          have hwv : w ≠ v := fun h ↦ hwnot (Or.inr (h ▸ hadj.symm))
          obtain ⟨p⟩ := hconn w u
          let z := p.snd
          have hwz : F.Adj w z := p.adj_snd (SimpleGraph.Walk.not_nil_of_ne hwu)
          have hzu : z ≠ u := fun h ↦ hnuw (h ▸ hwz).symm
          have hzv : z ≠ v := fun h ↦ hwu (huniq' w (h ▸ hwz).symm)
          have hw_Nv : w ∈ complFinset (F.closedNeighborSet v) := by
            rw [mem_complFinset, hclosed]
            simp [hwv, hwu]
          have hz_Nv : z ∈ complFinset (F.closedNeighborSet v) := by
            rw [mem_complFinset, hclosed]
            simp [hzv, hzu]
          have heq_wz : (⟨w, hw_Nv⟩ : complFinset (F.closedNeighborSet v)) = ⟨z, hz_Nv⟩ :=
            hsub₂.elim _ _
          exact F.ne_of_adj hwz (congrArg Subtype.val heq_wz)
        have hsNu_nat : (deleteVerts F (F.closedNeighborSet u)).merrifieldSimmonsIndex = 1 :=
          PaperLib.SimpleGraph.merrifieldSimmonsIndex_isEmpty _
        have hsF_nat : F.merrifieldSimmonsIndex = 5 := by
          rw [merrifieldSimmonsIndex_eq_two_mul_add_of_isTree ⟨hconn, hF⟩ hv hadj]
          change 2 * T₂.merrifieldSimmonsIndex +
            (deleteVerts F (F.closedNeighborSet u)).merrifieldSimmonsIndex = 5
          omega
        have hQ₁ : nearlyIndepRatio T₁ ≤ 1 / 3 := by
          have hle := @nearlyIndepRatio_le_one_fourth_mul_card_sub_one_sixth_of_isAcyclic
            _ _ hne₁ T₁ (hF.of_comap _)
          rw [hcard₁] at hle
          norm_num at hle
          exact hle
        have hQ₂ : nearlyIndepRatio T₂ = 0 := nearlyIndepRatio_subsingleton T₂
        have hw := nearlyIndepRatio_eq_weighted_avg_of_isTree ⟨hconn, hF⟩ hv hadj
        change nearlyIndepRatio F =
          (2 * (T₂.merrifieldSimmonsIndex : ℝ) / (F.merrifieldSimmonsIndex : ℝ)) *
            ((1 : ℝ) / 2 * (nearlyIndepRatio T₁ + nearlyIndepRatio T₂)) +
          (((deleteVerts F (F.closedNeighborSet u)).merrifieldSimmonsIndex : ℝ) /
            (F.merrifieldSimmonsIndex : ℝ)) * (1 + nearlyIndepRatio T₁) at hw
        rw [hsNv_nat, hsNu_nat, hsF_nat, hQ₂] at hw
        push_cast at hw ⊢
        linarith
      · have hQ₁_lt := ih (n - 1) (by omega) T₁ (by omega) hcard₁ (hF.of_comap _)
        have hQ₂_le := @nearlyIndepRatio_le_one_fourth_mul_card_sub_one_sixth_of_isAcyclic
          _ _ hne₂ T₂ (hF.of_comap _)
        rw [hcard₂] at hQ₂_le
        rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one] at hQ₁_lt
        rw [Nat.cast_sub (by omega : 2 ≤ n), Nat.cast_ofNat] at hQ₂_le
        obtain ⟨ρ, hρ_ge, hρ_lt, hw⟩ := exists_weighted_avg_rho_of_isTree ⟨hconn, hF⟩ hv hadj
        dsimp only [T₁, T₂] at hQ₁_lt hQ₂_le
        have hlt₁ := mul_lt_mul_of_pos_left hQ₁_lt (by linarith : (0 : ℝ) < 1 - ρ / 2)
        have hle₂ := mul_le_mul_of_nonneg_left hQ₂_le (by linarith : (0 : ℝ) ≤ ρ / 2)
        linarith
    · exact nearlyIndepRatio_lt_linear_of_not_connected hconn hcard
        (a := (1 : ℝ) / 4) (c := (1 : ℝ) / 6) (by norm_num) fun C ↦ by
          have : Nonempty (compFinset C) := (connected_compGraph C).nonempty
          exact nearlyIndepRatio_le_one_fourth_mul_card_sub_one_sixth_of_isAcyclic
            (isTree_compGraph_of_isAcyclic hF C).isAcyclic

/-- Complete equality characterization for the improved forest bound:
$Q(F) = \frac{1}{4} |V| - \frac{1}{6}$ holds for a nonempty finite forest `F` if and only if
$F \simeq_g P_2$. -/
theorem nearlyIndepRatio_eq_one_fourth_mul_card_sub_one_sixth_iff_of_isAcyclic
    {V : Type*} [Fintype V] [Nonempty V] {F : SimpleGraph V} (hF : F.IsAcyclic) :
    nearlyIndepRatio F = (1 : ℝ) / 4 * (Fintype.card V : ℝ) - (1 : ℝ) / 6 ↔
      Nonempty (F ≃g SimpleGraph.pathGraph 2) := by
  refine ⟨fun heq ↦ ?_, ?_⟩
  · have hn_pos : 1 ≤ Fintype.card V := Fintype.card_pos
    by_cases hn1 : Fintype.card V = 1
    · have hsub : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp hn1.le
      rw [nearlyIndepRatio_subsingleton, hn1] at heq
      norm_num at heq
    · by_cases hn2 : Fintype.card V = 2
      · rcases eq_bot_or_iso_pathGraph_two_of_card_eq_two F hn2 with rfl | h2
        · rw [nearlyIndepRatio_bot, hn2] at heq
          norm_num at heq
        · exact h2
      · have hn3 : 3 ≤ Fintype.card V := by omega
        have hlt := nearlyIndepRatio_lt_one_fourth_of_three_le (Fintype.card V) F hn3 rfl hF
        linarith
  · rintro ⟨e⟩
    have hcard : Fintype.card V = 2 := by
      rw [Fintype.card_congr e.toEquiv, Fintype.card_fin]
    rw [nearlyIndepRatio_congr e, nearlyIndepRatio_pathGraph_two_eq_one_fourth_sub_one_sixth,
      hcard, Fintype.card_fin]

/-- Complete equality characterization for the $\frac{1}{3}(|V| - 1)$ forest bound:
$Q(F) = \frac{1}{3}(|V| - 1)$ holds for a nonempty finite forest `F` if and only if
$F \simeq_g P_1$ or $F \simeq_g P_2$. -/
theorem nearlyIndepRatio_eq_one_third_mul_card_sub_one_iff_of_isAcyclic
    {V : Type*} [Fintype V] [Nonempty V] {F : SimpleGraph V} (hF : F.IsAcyclic) :
    nearlyIndepRatio F = (1 : ℝ) / 3 * ((Fintype.card V : ℝ) - 1) ↔
      Nonempty (F ≃g SimpleGraph.pathGraph 1) ∨
        Nonempty (F ≃g SimpleGraph.pathGraph 2) := by
  refine ⟨fun heq ↦ ?_, ?_⟩
  · have hn_pos : 1 ≤ Fintype.card V := Fintype.card_pos
    by_cases hn1 : Fintype.card V = 1
    · have hsub : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp hn1.le
      let e : V ≃ Fin 1 := Fintype.equivFinOfCardEq hn1
      refine Or.inl ⟨{ toEquiv := e, map_rel_iff' := fun {x y} ↦ ?_ }⟩
      simp [hsub.elim x y]
    · by_cases hn2 : Fintype.card V = 2
      · rcases eq_bot_or_iso_pathGraph_two_of_card_eq_two F hn2 with rfl | h2
        · rw [nearlyIndepRatio_bot, hn2] at heq
          norm_num at heq
        · exact Or.inr h2
      · have hn3 : 3 ≤ Fintype.card V := by omega
        have hn3_real : (3 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast hn3
        have hle4 := nearlyIndepRatio_le_one_fourth_mul_card_sub_one_sixth_of_isAcyclic hF
        linarith
  · intro hor
    rcases hor with h1 | h2
    · cases h1 with | intro e =>
      have hcard : Fintype.card V = 1 := by
        rw [Fintype.card_congr e.toEquiv, Fintype.card_fin]
      rw [nearlyIndepRatio_congr e, nearlyIndepRatio_pathGraph_one, hcard, Fintype.card_fin]
    · cases h2 with | intro e =>
      have hcard : Fintype.card V = 2 := by
        rw [Fintype.card_congr e.toEquiv, Fintype.card_fin]
      rw [nearlyIndepRatio_congr e, nearlyIndepRatio_pathGraph_two, hcard, Fintype.card_fin]

/-! ### 6. Non-Degenerate Intended-Domain Forest Witness ($P_3 \oplus_g P_2$) -/

section ForestWitness

private theorem reachable_of_sum_inl {U W : Type*} {G₁ : SimpleGraph U} {G₂ : SimpleGraph W}
    {x y : U ⊕ W} (p : (G₁ ⊕g G₂).Walk x y) :
    ∀ {u v : U}, x = .inl u → y = .inl v → G₁.Reachable u v := by
  induction p with
  | nil =>
    intro u v hx hy
    cases Sum.inl.inj (hx.symm.trans hy)
    exact .rfl
  | @cons a b c hadj q ih =>
    intro u v ha hc
    subst ha
    rcases b with u' | w'
    · exact (SimpleGraph.Adj.reachable (SimpleGraph.sum_adj_inl.mp hadj)).trans (ih rfl hc)
    · exact False.elim (SimpleGraph.not_adj_sum_inl_inr u w' hadj)

private theorem sum_inl_isBridge {U W : Type*} {G₁ : SimpleGraph U} {G₂ : SimpleGraph W}
    (h₁ : G₁.IsAcyclic) {u v : U} (huv : G₁.Adj u v) :
    (G₁ ⊕g G₂).IsBridge s(.inl u, .inl v) := by
  have hb₁ : G₁.IsBridge s(u, v) := SimpleGraph.isAcyclic_iff_forall_adj_isBridge.mp h₁ huv
  rw [SimpleGraph.isBridge_iff] at hb₁ ⊢
  rintro ⟨p⟩
  have hdel : (G₁ ⊕g G₂).deleteEdges {s(.inl u, .inl v)} =
      G₁.deleteEdges {s(u, v)} ⊕g G₂ := by
    ext a b
    rcases a with a₁ | a₂ <;> rcases b with b₁ | b₂ <;>
      simp [SimpleGraph.deleteEdges_adj]
  exact hb₁ (reachable_of_sum_inl (hdel ▸ p) rfl rfl)

private theorem isAcyclic_sum {U W : Type*} {G₁ : SimpleGraph U} {G₂ : SimpleGraph W}
    (h₁ : G₁.IsAcyclic) (h₂ : G₂.IsAcyclic) : (G₁ ⊕g G₂).IsAcyclic := by
  rw [SimpleGraph.isAcyclic_iff_forall_adj_isBridge]
  rintro (u₁ | w₁) (u₂ | w₂) hadj
  · exact sum_inl_isBridge h₁ (SimpleGraph.sum_adj_inl.mp hadj)
  · exact False.elim (SimpleGraph.not_adj_sum_inl_inr u₁ w₂ hadj)
  · exact False.elim (SimpleGraph.not_adj_sum_inl_inr u₂ w₁ hadj.symm)
  · have hb_swap : (G₂ ⊕g G₁).IsBridge s(.inl w₁, .inl w₂) :=
      sum_inl_isBridge h₂ (SimpleGraph.sum_adj_inr.mp hadj)
    rw [SimpleGraph.isBridge_iff] at hb_swap ⊢
    rintro ⟨p⟩
    let homSwap : (G₁ ⊕g G₂).deleteEdges {s(.inr w₁, .inr w₂)} →g
        (G₂ ⊕g G₁).deleteEdges {s(.inl w₁, .inl w₂)} :=
      { toFun := Sum.swap
        map_rel' := fun {a b} hab ↦ by
          rcases a with a₁ | a₂ <;> rcases b with b₁ | b₂ <;>
            simp_all [SimpleGraph.deleteEdges_adj] }
    exact hb_swap ⟨p.map homSwap⟩

private theorem pathGraph_three_eq_starGraph_one :
    SimpleGraph.pathGraph 3 = SimpleGraph.starGraph (1 : Fin 3) := by
  ext x y
  fin_cases x <;> fin_cases y <;> simp [SimpleGraph.pathGraph_adj, SimpleGraph.starGraph_adj]

private theorem nearlyIndepRatio_pathGraph_three_aux :
    nearlyIndepRatio (SimpleGraph.pathGraph 3) = 2 / 5 := by
  rw [pathGraph_three_eq_starGraph_one, nearlyIndepRatio_starGraph, Fintype.card_fin]
  norm_num

/-- The $5$-vertex disconnected forest $P_3 \oplus_g P_2$ is acyclic. -/
theorem isAcyclic_pathGraph_three_sum_pathGraph_two :
    (SimpleGraph.pathGraph 3 ⊕g SimpleGraph.pathGraph 2).IsAcyclic :=
  isAcyclic_sum (SimpleGraph.isAcyclic_pathGraph 3) (SimpleGraph.isAcyclic_pathGraph 2)

/-- Exact evaluation $Q(P_3 \oplus_g P_2) = \frac{2}{5} + \frac{1}{3} = \frac{11}{15}$ on the
$5$-vertex two-component forest $P_3 \oplus_g P_2$. -/
theorem nearlyIndepRatio_pathGraph_three_sum_pathGraph_two :
    nearlyIndepRatio (SimpleGraph.pathGraph 3 ⊕g SimpleGraph.pathGraph 2) = 11 / 15 := by
  rw [nearlyIndepRatio_sum, nearlyIndepRatio_pathGraph_three_aux,
    SimpleGraph.pathGraph_two_eq_top, nearlyIndepRatio_top_fin_two]
  norm_num

/-- Non-degenerate intended-domain verification on $P_3 \oplus_g P_2$ (order `5`):
$Q(P_3 \oplus_g P_2) = \frac{11}{15} < \frac{13}{12} = \frac{1}{4} \cdot 5 - \frac{1}{6} <
\frac{4}{3} = \frac{1}{3}(5 - 1)$. -/
theorem nearlyIndepRatio_pathGraph_three_sum_pathGraph_two_lt_bounds :
    nearlyIndepRatio (SimpleGraph.pathGraph 3 ⊕g SimpleGraph.pathGraph 2) <
        (1 : ℝ) / 4 * (Fintype.card (Fin 3 ⊕ Fin 2) : ℝ) - (1 : ℝ) / 6 ∧
      (1 : ℝ) / 4 * (Fintype.card (Fin 3 ⊕ Fin 2) : ℝ) - (1 : ℝ) / 6 <
        (1 : ℝ) / 3 * ((Fintype.card (Fin 3 ⊕ Fin 2) : ℝ) - 1) := by
  rw [nearlyIndepRatio_pathGraph_three_sum_pathGraph_two, Fintype.card_sum, Fintype.card_fin,
    Fintype.card_fin]
  norm_num

end ForestWitness

end Papers.arxiv_2604_11813
