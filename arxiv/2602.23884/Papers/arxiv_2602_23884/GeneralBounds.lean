module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sandor E. Tuñón-Andrés,
   Alejandro Estrada-Moreno, and Juan A. Rodríguez-Velázquez, "The Equidistant Dimension of
   Corona Product Graphs", arXiv:2602.23884 (v1), https://arxiv.org/abs/2602.23884. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2602_23884.CoronaSets

import Mathlib.Tactic.FinCases

/-!
# Bounds, Extremal Characterizations, and Bipartite Formulas for Corona Products

Lean 4 formalization of the general lower and upper bounds, attainment criteria, extremal
characterization $\xi(G \odot H) = \mathrm{n}(G)$, join-base formula, and bipartite-base formulas
for the equidistant dimension of Frucht--Harary corona products from `arXiv:2602.23884`
(`arXiv:2602.23884`
`Results_on_the_equidistant_dimention_of_corona_product_graphs_v5.6.tex`,
Section `\label{Sec:MainResults}`, lines 472--750).

## Main declarations

- **Intersection parameter $\beta^*(G)$**: `betaStar`, `betaStar_def`,
  `exists_forwardEqualizedPair_ncard_inter_eq_betaStar`, `betaStar_le_ncard_inter`,
  `Iso.betaStar_eq`.
- **General lower bounds**: `improved_lower_bound`, `toNat_improved_lower_bound`,
  `lower_bound_without_betaStar`, `toNat_lower_bound_without_betaStar`.
- **Lower-bound attainment & non-bipartite witness**:
  `equidistantDim_corona_eq_lower_bound_of_exists`, `fig3Graph`, `fig3Graph_adj`,
  `instDecidableRelFig3GraphAdj`, `connected_fig3Graph`, `not_isBipartite_fig3Graph`,
  `vertexCoverNum_emptyBisectorGraph_fig3Graph`, `indepNum_emptyBisectorGraph_fig3Graph`,
  `betaStar_fig3Graph`, `equidistantDim_fig3Graph_corona`.
- **Upper bounds**: `betaStar_le_vertexCoverNum`, `betaStar_le_toNat_vertexCoverNum`,
  `equidistantDim_corona_le_upper_bound`, `toNat_equidistantDim_corona_le_upper_bound`.
- **Characterization of $\xi(G \odot H) = \mathrm{n}(G)$ and $K_5 \odot N_1$ witness**:
  `equidistantDim_corona_eq_card_iff`, `betaStar_k5CoronaN1_eq_zero_and_vertexCoverNum_eq_five`.
- **Join-base formula**: `equidistantDim_join_corona`.
- **Complete-bipartite empty bisector graph & bipartite base**:
  `equidistantDim_corona_of_emptyBisectorGraph_completeBipartite`,
  `emptyBisectorGraph_isCompleteBipartite_of_bipartite`,
  `equidistantDim_corona_of_isBipartiteWith`.

## Source correspondence

`arXiv:2602.23884`
`Results_on_the_equidistant_dimention_of_corona_product_graphs_v5.6.tex`:
- `\label{intersectminEq}`: `betaStar`, `betaStar_def`,
  `exists_forwardEqualizedPair_ncard_inter_eq_betaStar`, `betaStar_le_ncard_inter`,
  `Iso.betaStar_eq`.
- `\label{improvedlbound}`: `improved_lower_bound`, `toNat_improved_lower_bound`.
- `\label{lowerbipartite}`: `lower_bound_without_betaStar`, `toNat_lower_bound_without_betaStar`.
- `\label{lowerbound_eq_condition}` & `\label{fig:Fig2}`:
  `equidistantDim_corona_eq_lower_bound_of_exists`, `fig3Graph`, `connected_fig3Graph`,
  `not_isBipartite_fig3Graph`, `vertexCoverNum_emptyBisectorGraph_fig3Graph`,
  `indepNum_emptyBisectorGraph_fig3Graph`, `betaStar_fig3Graph`,
  `equidistantDim_fig3Graph_corona`.
- `\label{b_aster_bound}`: `betaStar_le_vertexCoverNum`, `betaStar_le_toNat_vertexCoverNum`.
- `\label{UpperBound1}`: `equidistantDim_corona_le_upper_bound`,
  `toNat_equidistantDim_corona_le_upper_bound`.
- `\label{totalEq}` & Remark on $K_5 \odot N_1$ (lines 654--657):
  `equidistantDim_corona_eq_card_iff`, `betaStar_k5CoronaN1_eq_zero_and_vertexCoverNum_eq_five`.
- `\label{eqdim_sumgraphs}`: `equidistantDim_join_corona`.
- `\label{form_coroncg}`: `equidistantDim_corona_of_emptyBisectorGraph_completeBipartite`.
- `\label{complete_bipart}`: `emptyBisectorGraph_isCompleteBipartite_of_bipartite`.
- `\label{eqdimbipartG}`: `equidistantDim_corona_of_isBipartiteWith`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2602_23884

open SimpleGraph

/-! ### 1. Minimum Forward-Equalized Intersection Parameter `betaStar` -/

section BetaStar

variable {V V' : Type*}

/-- The parameter `betaStar G` ($\beta^*(G)$): the minimum intersection cardinality `(X ∩ Y).ncard`
over all pairs `(X, Y)` of vertex covers of `G.emptyBisectorGraph` forming a forward-equalized
pair of `G`. -/
noncomputable def betaStar (G : SimpleGraph V) : ℕ :=
  sInf {k : ℕ | ∃ X Y : Set V,
    G.emptyBisectorGraph.IsVertexCover X ∧
    G.emptyBisectorGraph.IsVertexCover Y ∧
    IsForwardEqualizedPair G X Y ∧
    (X ∩ Y).ncard = k}

/-- Definitional expansion of `betaStar`. -/
lemma betaStar_def (G : SimpleGraph V) :
    betaStar G = sInf {k : ℕ | ∃ X Y : Set V,
      G.emptyBisectorGraph.IsVertexCover X ∧
      G.emptyBisectorGraph.IsVertexCover Y ∧
      IsForwardEqualizedPair G X Y ∧
      (X ∩ Y).ncard = k} := rfl

/-- Every graph `G` admits a forward-equalized pair `(X, Y)` of vertex covers of
`G.emptyBisectorGraph` achieving `(X ∩ Y).ncard = betaStar G`. -/
theorem exists_forwardEqualizedPair_ncard_inter_eq_betaStar (G : SimpleGraph V) :
    ∃ X Y : Set V,
      G.emptyBisectorGraph.IsVertexCover X ∧
      G.emptyBisectorGraph.IsVertexCover Y ∧
      IsForwardEqualizedPair G X Y ∧
      (X ∩ Y).ncard = betaStar G := by
  have hne : {k : ℕ | ∃ X Y : Set V,
      G.emptyBisectorGraph.IsVertexCover X ∧
      G.emptyBisectorGraph.IsVertexCover Y ∧
      IsForwardEqualizedPair G X Y ∧
      (X ∩ Y).ncard = k}.Nonempty :=
    ⟨(Set.univ ∩ Set.univ : Set V).ncard, Set.univ, Set.univ, isVertexCover_univ,
      isVertexCover_univ, isForwardEqualizedPair_univ_right G Set.univ, rfl⟩
  exact Nat.sInf_mem hne

/-- Any forward-equalized pair `(X, Y)` of vertex covers of `G.emptyBisectorGraph` satisfies
`betaStar G ≤ (X ∩ Y).ncard`. -/
theorem betaStar_le_ncard_inter {G : SimpleGraph V} {X Y : Set V}
    (hX : G.emptyBisectorGraph.IsVertexCover X)
    (hY : G.emptyBisectorGraph.IsVertexCover Y)
    (hfwd : IsForwardEqualizedPair G X Y) :
    betaStar G ≤ (X ∩ Y).ncard :=
  Nat.sInf_le ⟨X, Y, hX, hY, hfwd, rfl⟩

private lemma isForwardEqualizedPair_image_iso {G : SimpleGraph V} {G' : SimpleGraph V'}
    (e : G ≃g G') {X Y : Set V} (hfwd : IsForwardEqualizedPair G X Y) :
    IsForwardEqualizedPair G' (e '' X) (e '' Y) := by
  obtain ⟨hXY, hdist⟩ := isForwardEqualizedPair_iff.mp hfwd
  refine isForwardEqualizedPair_iff.mpr ⟨?_, fun u' v' hu' hv' ↦ ?_⟩
  · rw [← Set.image_union, hXY, Set.image_univ_of_surjective e.surjective]
  · obtain ⟨⟨u, huX, rfl⟩, huY⟩ := hu'
    obtain ⟨⟨v, hvY, rfl⟩, hvX⟩ := hv'
    have hu_not : u ∉ Y := fun h ↦ huY ⟨u, h, rfl⟩
    have hv_not : v ∉ X := fun h ↦ hvX ⟨v, h, rfl⟩
    obtain ⟨w, hw⟩ := hdist ⟨huX, hu_not⟩ ⟨hvY, hv_not⟩
    refine ⟨e w, ?_⟩
    rw [e.edist_eq w u, e.edist_eq w v, hw]

private lemma betaStar_le_of_iso {G : SimpleGraph V} {G' : SimpleGraph V'} (e : G ≃g G') :
    betaStar G' ≤ betaStar G := by
  obtain ⟨X, Y, hX, hY, hfwd, hinter⟩ := exists_forwardEqualizedPair_ncard_inter_eq_betaStar G
  have hX' : G'.emptyBisectorGraph.IsVertexCover (e '' X) :=
    (isVertexCover_image_iso e.emptyBisectorGraphCongr).mpr hX
  have hY' : G'.emptyBisectorGraph.IsVertexCover (e '' Y) :=
    (isVertexCover_image_iso e.emptyBisectorGraphCongr).mpr hY
  have hfwd' : IsForwardEqualizedPair G' (e '' X) (e '' Y) :=
    isForwardEqualizedPair_image_iso e hfwd
  calc betaStar G'
      ≤ ((e '' X) ∩ (e '' Y)).ncard := betaStar_le_ncard_inter hX' hY' hfwd'
    _ = (e '' (X ∩ Y)).ncard := by rw [← Set.image_inter e.injective]
    _ = (X ∩ Y).ncard := Set.ncard_image_of_injective _ e.injective
    _ = betaStar G := hinter

/-- Graph isomorphisms preserve `betaStar`. -/
theorem Iso.betaStar_eq {G : SimpleGraph V} {G' : SimpleGraph V'} (e : G ≃g G') :
    betaStar G = betaStar G' :=
  le_antisymm (betaStar_le_of_iso e.symm) (betaStar_le_of_iso e)

end BetaStar

/-! ### 2. Sharp General Lower Bound and `betaStar`-Free Corollary -/

section LowerBounds

variable {V W : Type*}

/-- Sharp general lower bound in `ℕ` for the equidistant dimension of `G.corona H` when `G` is
connected and `W` is nonempty. -/
theorem toNat_improved_lower_bound [Finite V] [Finite W] [Nonempty W] {G : SimpleGraph V}
    (hG : G.Connected) (H : SimpleGraph W) :
    G.emptyBisectorGraph.vertexCoverNum.toNat * Nat.card W +
      G.emptyBisectorGraph.indepNum + betaStar G ≤
      (G.corona H).equidistantDim.toNat := by
  obtain ⟨S, hS_deq, hS_card, hS_unif⟩ :=
    exists_optimal_fiber_uniform_distanceEqualizerSet hG H
  let U : Set V := fiberSupport W (S : Set (V ⊕ (V × W)))
  let L : Set V := baseSlice W (S : Set (V ⊕ (V × W)))
  have hU : G.emptyBisectorGraph.IsVertexCover U :=
    isVertexCover_fiberSupport_of_isDistanceEqualizerSet hG hS_deq
  have hL : G.emptyBisectorGraph.IsVertexCover L :=
    isVertexCover_baseSlice_of_isDistanceEqualizerSet hG hS_deq
  have hSeq : (S : Set (V ⊕ (V × W))) = coronaLiftPair W U L :=
    eq_coronaLiftPair_of_fiber_uniform hS_unif
  have hfwd : IsForwardEqualizedPair G U L :=
    (isDistanceEqualizerSet_coronaLiftPair_iff hG hU hL).mp (hSeq ▸ hS_deq)
  have hUL : U ∪ L = Set.univ := (isForwardEqualizedPair_iff.mp hfwd).1
  have hb_le : betaStar G ≤ (U ∩ L).ncard := betaStar_le_ncard_inter hU hL hfwd
  have hvc_le : G.emptyBisectorGraph.vertexCoverNum.toNat ≤ U.ncard := by
    refine ENat.toNat_le_of_le_natCast ?_
    rw [(Set.toFinite U).cast_ncard_eq]
    exact hU.vertexCoverNum_le
  have hgallai := toNat_vertexCoverNum_add_indepNum_eq_card G.emptyBisectorGraph
  have hie : (U ∪ L).ncard + (U ∩ L).ncard = U.ncard + L.ncard :=
    Set.ncard_union_add_ncard_inter U L (Set.toFinite U) (Set.toFinite L)
  rw [hUL, Set.ncard_univ] at hie
  have hScard_nat : S.card = (G.corona H).equidistantDim.toNat := by
    simpa using congrArg ENat.toNat hS_card
  have hS_ncard : S.card = U.ncard * Nat.card W + L.ncard := by
    rw [← Set.ncard_coe_finset S]
    exact ncard_eq_of_fiber_uniform hS_unif
  set β := G.emptyBisectorGraph.vertexCoverNum.toNat
  set d := U.ncard - β
  have hd : U.ncard = β + d := by omega
  have hdh : d ≤ d * Nat.card W := Nat.le_mul_of_pos_right d Nat.card_pos
  have hmul : U.ncard * Nat.card W = β * Nat.card W + d * Nat.card W := by
    rw [hd, add_mul]
  omega

/-- Sharp general lower bound in `ℕ∞` for the equidistant dimension of `G.corona H` when `G` is
connected and `W` is nonempty. -/
theorem improved_lower_bound [Finite V] [Finite W] [Nonempty W] {G : SimpleGraph V}
    (hG : G.Connected) (H : SimpleGraph W) :
    G.emptyBisectorGraph.vertexCoverNum * (Nat.card W : ℕ∞) +
      (G.emptyBisectorGraph.indepNum : ℕ∞) + (betaStar G : ℕ∞) ≤
      (G.corona H).equidistantDim := by
  have hvc_ne : G.emptyBisectorGraph.vertexCoverNum ≠ ⊤ := vertexCoverNum_ne_top_of_finite
  have hdim_ne : (G.corona H).equidistantDim ≠ ⊤ := equidistantDim_ne_top_of_finite (G.corona H)
  rw [← ENat.natCast_toNat hvc_ne, ← ENat.natCast_toNat hdim_ne]
  exact_mod_cast toNat_improved_lower_bound hG H

/-- Corollary lower bound in `ℕ∞` omitting `betaStar G`. -/
theorem lower_bound_without_betaStar [Finite V] [Finite W] [Nonempty W] {G : SimpleGraph V}
    (hG : G.Connected) (H : SimpleGraph W) :
    G.emptyBisectorGraph.vertexCoverNum * (Nat.card W : ℕ∞) +
      (G.emptyBisectorGraph.indepNum : ℕ∞) ≤
      (G.corona H).equidistantDim :=
  le_self_add.trans (improved_lower_bound hG H)

/-- Corollary lower bound in `ℕ` omitting `betaStar G`. -/
theorem toNat_lower_bound_without_betaStar [Finite V] [Finite W] [Nonempty W]
    {G : SimpleGraph V} (hG : G.Connected) (H : SimpleGraph W) :
    G.emptyBisectorGraph.vertexCoverNum.toNat * Nat.card W +
      G.emptyBisectorGraph.indepNum ≤
      (G.corona H).equidistantDim.toNat :=
  Nat.le_add_right _ (betaStar G) |>.trans (toNat_improved_lower_bound hG H)

end LowerBounds

/-! ### 3. Lower-Bound Attainment Criterion and Non-Bipartite Witness `fig3Graph` -/

section LowerBoundAttainment

variable {V W : Type*}

/-- Sufficient condition for `(G.corona H).equidistantDim` to attain the sharp lower bound:
existence of a forward-equalized pair `(U, L)` of vertex covers of `G.emptyBisectorGraph` with
`(U ∩ L).ncard = betaStar G` and `(U.ncard : ℕ∞) = G.emptyBisectorGraph.vertexCoverNum`. -/
theorem equidistantDim_corona_eq_lower_bound_of_exists [Finite V] [Finite W] [Nonempty W]
    {G : SimpleGraph V} (hG : G.Connected) (H : SimpleGraph W) {U L : Set V}
    (hU : G.emptyBisectorGraph.IsVertexCover U) (hL : G.emptyBisectorGraph.IsVertexCover L)
    (hfwd : IsForwardEqualizedPair G U L) (hinter : (U ∩ L).ncard = betaStar G)
    (hUcard : (U.ncard : ℕ∞) = G.emptyBisectorGraph.vertexCoverNum) :
    (G.corona H).equidistantDim =
      G.emptyBisectorGraph.vertexCoverNum * (Nat.card W : ℕ∞) +
        (G.emptyBisectorGraph.indepNum : ℕ∞) + (betaStar G : ℕ∞) := by
  refine le_antisymm ?_ (improved_lower_bound hG H)
  have hdeq : (G.corona H).IsDistanceEqualizerSet (coronaLiftPair W U L) :=
    (isDistanceEqualizerSet_coronaLiftPair_iff hG hU hL).mpr hfwd
  have hUL : U ∪ L = Set.univ := (isForwardEqualizedPair_iff.mp hfwd).1
  have hie : (U ∪ L).ncard + (U ∩ L).ncard = U.ncard + L.ncard :=
    Set.ncard_union_add_ncard_inter U L (Set.toFinite U) (Set.toFinite L)
  rw [hUL, Set.ncard_univ, hinter] at hie
  have hUnat : U.ncard = G.emptyBisectorGraph.vertexCoverNum.toNat := by
    have h := congrArg ENat.toNat hUcard
    rwa [ENat.toNat_natCast] at h
  have hgallai := toNat_vertexCoverNum_add_indepNum_eq_card G.emptyBisectorGraph
  have hLnat : L.ncard = G.emptyBisectorGraph.indepNum + betaStar G := by omega
  calc (G.corona H).equidistantDim
      ≤ (coronaLiftPair W U L).encard := hdeq.equidistantDim_le
    _ = U.encard * (Nat.card W : ℕ∞) + L.encard := encard_coronaLiftPair U L
    _ = G.emptyBisectorGraph.vertexCoverNum * (Nat.card W : ℕ∞) +
          ((G.emptyBisectorGraph.indepNum : ℕ∞) + (betaStar G : ℕ∞)) := by
      rw [← (Set.toFinite U).cast_ncard_eq, ← (Set.toFinite L).cast_ncard_eq, hUcard, hLnat,
        Nat.cast_add]
    _ = G.emptyBisectorGraph.vertexCoverNum * (Nat.card W : ℕ∞) +
          (G.emptyBisectorGraph.indepNum : ℕ∞) + (betaStar G : ℕ∞) := (add_assoc _ _ _).symm

/-- The 7-vertex non-bipartite graph (vertices `1..7` shifted to `0..6`) consisting of the path
`0-1-2-3-4-5-6` together with the chord `2-4`. -/
def fig3Graph : SimpleGraph (Fin 7) where
  Adj u v := (pathGraph 7).Adj u v ∨ (min u v = 2 ∧ max u v = 4)
  symm := ⟨fun u v h ↦ h.imp (pathGraph 7).adj_symm (by simp [min_comm, max_comm])⟩
  loopless := ⟨fun u h ↦ h.elim ((pathGraph 7).loopless.irrefl u) (by fin_cases u <;> simp)⟩

/-- Adjacency characterization of `fig3Graph`. -/
lemma fig3Graph_adj (u v : Fin 7) :
    fig3Graph.Adj u v ↔ (pathGraph 7).Adj u v ∨ (min u v = 2 ∧ max u v = 4) := Iff.rfl

/-- Adjacency in `fig3Graph` is decidable. -/
instance instDecidableRelFig3GraphAdj : DecidableRel fig3Graph.Adj := fun u v ↦
  decidable_of_iff' _ (fig3Graph_adj u v)

/-- `fig3Graph` is connected (containing `pathGraph 7` as a spanning subgraph). -/
theorem connected_fig3Graph : fig3Graph.Connected :=
  (connected_pathGraph_add_one 6).mono fun _ _ ↦ Or.inl

/-- `fig3Graph` is not bipartite (vertices `2, 3, 4` form a triangle). -/
theorem not_isBipartite_fig3Graph : ¬ fig3Graph.IsBipartite := by
  rintro ⟨c, hc⟩
  have h23 : c 2 ≠ c 3 := hc (by decide : fig3Graph.Adj 2 3)
  have h34 : c 3 ≠ c 4 := hc (by decide : fig3Graph.Adj 3 4)
  have h24 : c 2 ≠ c 4 := hc (by decide : fig3Graph.Adj 2 4)
  have hc2 := (c 2).isLt
  have hc3 := (c 3).isLt
  have hc4 := (c 4).isLt
  omega

private def fig3Pos : Fin 7 → ℕ
  | 0 => 0
  | 1 => 1
  | 2 => 2
  | 3 => 3
  | 4 => 3
  | 5 => 4
  | 6 => 5

private def fig3Dist (u v : Fin 7) : ℕ :=
  if u = v then 0
  else if (u = 3 ∧ 4 ≤ v.val) ∨ (v = 3 ∧ 4 ≤ u.val) then
    max (fig3Pos u) (fig3Pos v) - min (fig3Pos u) (fig3Pos v) + 1
  else
    max (fig3Pos u) (fig3Pos v) - min (fig3Pos u) (fig3Pos v)

private def fig3Pred (u v : Fin 7) : Fin 7 :=
  match v with
  | 0 => 1
  | 1 => if u = 0 then 0 else 2
  | 2 => if u.val ≤ 1 then 1 else if u = 3 then 3 else 4
  | 3 => if u.val ≤ 2 then 2 else 4
  | 4 => if u.val ≤ 2 then 2 else if u = 3 then 3 else 5
  | 5 => if u = 6 then 6 else 4
  | 6 => 5

private lemma fig3Dist_self (u : Fin 7) : fig3Dist u u = 0 := by
  simp [fig3Dist]

private lemma fig3Graph_adj_edges {x y : Fin 7} (h : fig3Graph.Adj x y) :
    (x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 0) ∨ (x = 1 ∧ y = 2) ∨ (x = 2 ∧ y = 1) ∨
    (x = 2 ∧ y = 3) ∨ (x = 3 ∧ y = 2) ∨ (x = 3 ∧ y = 4) ∨ (x = 4 ∧ y = 3) ∨
    (x = 4 ∧ y = 5) ∨ (x = 5 ∧ y = 4) ∨ (x = 5 ∧ y = 6) ∨ (x = 6 ∧ y = 5) ∨
    (x = 2 ∧ y = 4) ∨ (x = 4 ∧ y = 2) := by
  revert h; fin_cases x <;> fin_cases y <;> decide

private lemma fig3Dist_adj_le (u : Fin 7) {x y : Fin 7} (h : fig3Graph.Adj x y) :
    fig3Dist u y ≤ fig3Dist u x + 1 := by
  rcases fig3Graph_adj_edges h with
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> (fin_cases u <;> decide)

private lemma fig3Dist_le_walk_length {u v : Fin 7} (p : fig3Graph.Walk u v) :
    fig3Dist u v ≤ p.length := by
  induction p with
  | nil => simp [fig3Dist_self]
  | @cons a b c hab q ih =>
    have hcomm : ∀ x y : Fin 7, fig3Dist x y = fig3Dist y x := by
      intro x y; fin_cases x <;> fin_cases y <;> decide
    have hstep : fig3Dist a c ≤ fig3Dist b c + 1 := by
      rw [hcomm a c, hcomm b c]
      exact fig3Dist_adj_le c hab.symm
    rw [Walk.length_cons]
    omega

private lemma fig3Pred_spec (u v : Fin 7) :
    u = v ∨ (fig3Graph.Adj (fig3Pred u v) v ∧ fig3Dist u (fig3Pred u v) + 1 = fig3Dist u v) := by
  fin_cases u <;> fin_cases v <;> decide

private lemma dist_fig3Graph_le_aux :
    ∀ n : ℕ, ∀ u v : Fin 7, fig3Dist u v = n → fig3Graph.dist u v ≤ n
  | 0, u, v, hn => by
    rcases fig3Pred_spec u v with rfl | ⟨_, hstep⟩
    · simp
    · omega
  | n + 1, u, v, hn => by
    rcases fig3Pred_spec u v with rfl | ⟨hadj, hstep⟩
    · simp
    · have hw : fig3Graph.dist u (fig3Pred u v) ≤ n :=
        dist_fig3Graph_le_aux n u (fig3Pred u v) (by omega)
      calc fig3Graph.dist u v
          ≤ fig3Graph.dist u (fig3Pred u v) + fig3Graph.dist (fig3Pred u v) v :=
            connected_fig3Graph.dist_triangle
        _ ≤ n + 1 := Nat.add_le_add hw (dist_eq_one_iff_adj.mpr hadj).le

private lemma dist_fig3Graph (u v : Fin 7) : fig3Graph.dist u v = fig3Dist u v := by
  refine le_antisymm (dist_fig3Graph_le_aux (fig3Dist u v) u v rfl) ?_
  obtain ⟨p, hp⟩ := connected_fig3Graph.exists_walk_length_eq_dist u v
  exact hp ▸ fig3Dist_le_walk_length p

private lemma fig3Graph_emptyBisector_adj_of_decide {u v : Fin 7} (hne : u ≠ v)
    (hnone : ∀ w : Fin 7, fig3Dist w u ≠ fig3Dist w v) :
    fig3Graph.emptyBisectorGraph.Adj u v := by
  refine emptyBisectorGraph_adj.mpr ⟨hne, Set.eq_empty_iff_forall_notMem.mpr fun w hw ↦ ?_⟩
  rw [connected_fig3Graph.mem_bisector_iff_dist, dist_fig3Graph, dist_fig3Graph] at hw
  exact hnone w hw

private lemma fig3Graph_not_emptyBisector_adj_of_witness {u v : Fin 7} (w : Fin 7)
    (heq : fig3Dist w u = fig3Dist w v) :
    ¬ fig3Graph.emptyBisectorGraph.Adj u v := by
  intro hadj
  have hmem : w ∈ fig3Graph.bisector u v := by
    rw [connected_fig3Graph.mem_bisector_iff_dist, dist_fig3Graph, dist_fig3Graph]
    exact heq
  rw [(emptyBisectorGraph_adj.mp hadj).2] at hmem
  exact Set.notMem_empty w hmem

private lemma fig3Graph_isVertexCover_U :
    fig3Graph.emptyBisectorGraph.IsVertexCover ({1, 3, 4, 6} : Set (Fin 7)) := by
  intro u v hadj
  by_contra hnot
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hnot
  have hu : u = 0 ∨ u = 2 ∨ u = 5 := by fin_cases u <;> simp_all
  have hv : v = 0 ∨ v = 2 ∨ v = 5 := by fin_cases v <;> simp_all
  rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl
  · exact fig3Graph.emptyBisectorGraph.loopless.irrefl 0 hadj
  · exact fig3Graph_not_emptyBisector_adj_of_witness 1 (by decide) hadj
  · exact fig3Graph_not_emptyBisector_adj_of_witness 2 (by decide) hadj
  · exact fig3Graph_not_emptyBisector_adj_of_witness 1 (by decide) hadj.symm
  · exact fig3Graph.emptyBisectorGraph.loopless.irrefl 2 hadj
  · exact fig3Graph_not_emptyBisector_adj_of_witness 4 (by decide) hadj
  · exact fig3Graph_not_emptyBisector_adj_of_witness 2 (by decide) hadj.symm
  · exact fig3Graph_not_emptyBisector_adj_of_witness 4 (by decide) hadj.symm
  · exact fig3Graph.emptyBisectorGraph.loopless.irrefl 5 hadj

private lemma fig3Graph_isVertexCover_L :
    fig3Graph.emptyBisectorGraph.IsVertexCover ({0, 2, 3, 5} : Set (Fin 7)) := by
  intro u v hadj
  by_contra hnot
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hnot
  have hu : u = 1 ∨ u = 4 ∨ u = 6 := by fin_cases u <;> simp_all
  have hv : v = 1 ∨ v = 4 ∨ v = 6 := by fin_cases v <;> simp_all
  rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl
  · exact fig3Graph.emptyBisectorGraph.loopless.irrefl 1 hadj
  · exact fig3Graph_not_emptyBisector_adj_of_witness 2 (by decide) hadj
  · exact fig3Graph_not_emptyBisector_adj_of_witness 4 (by decide) hadj
  · exact fig3Graph_not_emptyBisector_adj_of_witness 2 (by decide) hadj.symm
  · exact fig3Graph.emptyBisectorGraph.loopless.irrefl 4 hadj
  · exact fig3Graph_not_emptyBisector_adj_of_witness 5 (by decide) hadj
  · exact fig3Graph_not_emptyBisector_adj_of_witness 4 (by decide) hadj.symm
  · exact fig3Graph_not_emptyBisector_adj_of_witness 5 (by decide) hadj.symm
  · exact fig3Graph.emptyBisectorGraph.loopless.irrefl 6 hadj

private lemma fig3Graph_forwardEqualizedPair_UL :
    IsForwardEqualizedPair fig3Graph ({1, 3, 4, 6} : Set (Fin 7)) {0, 2, 3, 5} := by
  refine (Connected.isForwardEqualizedPair_iff_dist connected_fig3Graph _ _).mpr
    ⟨?_, fun u v hu hv ↦ ?_⟩
  · ext x; fin_cases x <;> simp
  · have hu' : u = 1 ∨ u = 4 ∨ u = 6 := by
      revert hu; simp only [Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff]
      fin_cases u <;> simp
    have hv' : v = 0 ∨ v = 2 ∨ v = 5 := by
      revert hv; simp only [Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff]
      fin_cases v <;> simp
    have hwit : ∀ a b : Fin 7,
        (a = 1 ∨ a = 4 ∨ a = 6) → (b = 0 ∨ b = 2 ∨ b = 5) →
        ∃ w : Fin 7, fig3Dist w a = fig3Dist w b + 1 := by
      rintro a b (rfl | rfl | rfl) (rfl | rfl | rfl)
      · exact ⟨0, by decide⟩
      · exact ⟨2, by decide⟩
      · exact ⟨4, by decide⟩
      · exact ⟨1, by decide⟩
      · exact ⟨2, by decide⟩
      · exact ⟨5, by decide⟩
      · exact ⟨2, by decide⟩
      · exact ⟨4, by decide⟩
      · exact ⟨5, by decide⟩
    obtain ⟨w, hw⟩ := hwit u v hu' hv'
    exact ⟨w, by rw [dist_fig3Graph, dist_fig3Graph, hw]⟩

/-- The empty bisector graph of `fig3Graph` has vertex cover number `4`. -/
theorem vertexCoverNum_emptyBisectorGraph_fig3Graph :
    fig3Graph.emptyBisectorGraph.vertexCoverNum = 4 := by
  refine le_antisymm ?_ (le_iInf₂ fun C hC ↦ ?_)
  · have hcoe : ({1, 3, 4, 6} : Set (Fin 7)) = (({1, 3, 4, 6} : Finset (Fin 7)) : Set (Fin 7)) := by
      simp
    have hcard : ({1, 3, 4, 6} : Set (Fin 7)).encard = 4 := by
      rw [hcoe, Set.encard_coe_eq_coe_finsetCard]; decide
    exact fig3Graph_isVertexCover_U.vertexCoverNum_le.trans_eq hcard
  · have hadj03 : fig3Graph.emptyBisectorGraph.Adj 0 3 :=
      fig3Graph_emptyBisector_adj_of_decide (by decide) (fun w ↦ by fin_cases w <;> decide)
    have hadj12 : fig3Graph.emptyBisectorGraph.Adj 1 2 :=
      fig3Graph_emptyBisector_adj_of_decide (by decide) (fun w ↦ by fin_cases w <;> decide)
    have hadj45 : fig3Graph.emptyBisectorGraph.Adj 4 5 :=
      fig3Graph_emptyBisector_adj_of_decide (by decide) (fun w ↦ by fin_cases w <;> decide)
    have hadj26 : fig3Graph.emptyBisectorGraph.Adj 2 6 :=
      fig3Graph_emptyBisector_adj_of_decide (by decide) (fun w ↦ by fin_cases w <;> decide)
    have hadj36 : fig3Graph.emptyBisectorGraph.Adj 3 6 :=
      fig3Graph_emptyBisector_adj_of_decide (by decide) (fun w ↦ by fin_cases w <;> decide)
    have hadj56 : fig3Graph.emptyBisectorGraph.Adj 5 6 :=
      fig3Graph_emptyBisector_adj_of_decide (by decide) (fun w ↦ by fin_cases w <;> decide)
    have hadj04 : fig3Graph.emptyBisectorGraph.Adj 0 4 :=
      fig3Graph_emptyBisector_adj_of_decide (by decide) (fun w ↦ by fin_cases w <;> decide)
    classical
    let F : Finset (Fin 7) := C.toFinset
    have hF_le : 4 ≤ F.card := by
      by_cases h6 : (6 : Fin 7) ∈ C
      · obtain ⟨a, haC, ha⟩ : ∃ a ∈ C, a = 0 ∨ a = 3 :=
          (hC hadj03).elim (fun h ↦ ⟨0, h, Or.inl rfl⟩) (fun h ↦ ⟨3, h, Or.inr rfl⟩)
        obtain ⟨b, hbC, hb⟩ : ∃ b ∈ C, b = 1 ∨ b = 2 :=
          (hC hadj12).elim (fun h ↦ ⟨1, h, Or.inl rfl⟩) (fun h ↦ ⟨2, h, Or.inr rfl⟩)
        obtain ⟨c, hcC, hc⟩ : ∃ c ∈ C, c = 4 ∨ c = 5 :=
          (hC hadj45).elim (fun h ↦ ⟨4, h, Or.inl rfl⟩) (fun h ↦ ⟨5, h, Or.inr rfl⟩)
        have hsub : ({a, b, c, 6} : Finset (Fin 7)) ⊆ F := by
          intro x hx; rw [Set.mem_toFinset]
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl | rfl <;> assumption
        have hcard4 : ({a, b, c, 6} : Finset (Fin 7)).card = 4 := by
          rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
            rcases hc with rfl | rfl <;> decide
        exact hcard4 ▸ Finset.card_le_card hsub
      · have h2 : (2 : Fin 7) ∈ C := (hC hadj26).resolve_right h6
        have h3 : (3 : Fin 7) ∈ C := (hC hadj36).resolve_right h6
        have h5 : (5 : Fin 7) ∈ C := (hC hadj56).resolve_right h6
        obtain ⟨d, hdC, hd⟩ : ∃ d ∈ C, d = 0 ∨ d = 4 :=
          (hC hadj04).elim (fun h ↦ ⟨0, h, Or.inl rfl⟩) (fun h ↦ ⟨4, h, Or.inr rfl⟩)
        have hsub : ({d, 2, 3, 5} : Finset (Fin 7)) ⊆ F := by
          intro x hx; rw [Set.mem_toFinset]
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl | rfl <;> assumption
        have hcard4 : ({d, 2, 3, 5} : Finset (Fin 7)).card = 4 := by
          rcases hd with rfl | rfl <;> decide
        exact hcard4 ▸ Finset.card_le_card hsub
    have henc : (F.card : ℕ∞) = C.encard := by
      rw [← Set.encard_coe_eq_coe_finsetCard, Set.coe_toFinset]
    exact henc ▸ (by exact_mod_cast hF_le : (4 : ℕ∞) ≤ F.card)

/-- The empty bisector graph of `fig3Graph` has independence number `3`. -/
theorem indepNum_emptyBisectorGraph_fig3Graph :
    fig3Graph.emptyBisectorGraph.indepNum = 3 := by
  have hgallai := toNat_vertexCoverNum_add_indepNum_eq_card fig3Graph.emptyBisectorGraph
  rw [vertexCoverNum_emptyBisectorGraph_fig3Graph, Nat.card_fin] at hgallai
  dsimp at hgallai
  omega

/-- The forward-equalized intersection parameter `betaStar fig3Graph` equals `1`. -/
theorem betaStar_fig3Graph : betaStar fig3Graph = 1 := by
  refine le_antisymm ?_ ?_
  · have hinter : (({1, 3, 4, 6} : Set (Fin 7)) ∩ {0, 2, 3, 5}).ncard = 1 := by
      have heq : (({1, 3, 4, 6} : Set (Fin 7)) ∩ {0, 2, 3, 5}) = {3} := by
        ext x; fin_cases x <;> simp
      rw [heq, Set.ncard_singleton]
    exact hinter ▸ betaStar_le_ncard_inter fig3Graph_isVertexCover_U
      fig3Graph_isVertexCover_L fig3Graph_forwardEqualizedPair_UL
  · obtain ⟨X, Y, hX, hY, hfwd, hinter⟩ :=
      exists_forwardEqualizedPair_ncard_inter_eq_betaStar fig3Graph
    have hX4 : 4 ≤ X.ncard := by
      have h := hX.vertexCoverNum_le
      rw [vertexCoverNum_emptyBisectorGraph_fig3Graph, ← (Set.toFinite X).cast_ncard_eq] at h
      exact_mod_cast h
    have hY4 : 4 ≤ Y.ncard := by
      have h := hY.vertexCoverNum_le
      rw [vertexCoverNum_emptyBisectorGraph_fig3Graph, ← (Set.toFinite Y).cast_ncard_eq] at h
      exact_mod_cast h
    have hie : (X ∪ Y).ncard + (X ∩ Y).ncard = X.ncard + Y.ncard :=
      Set.ncard_union_add_ncard_inter X Y (Set.toFinite X) (Set.toFinite Y)
    rw [(isForwardEqualizedPair_iff.mp hfwd).1, Set.ncard_univ, Nat.card_fin, hinter] at hie
    omega

/-- Exact corona equidistant dimension for `fig3Graph`: for every finite nonempty `W` and graph
`H : SimpleGraph W`, `(fig3Graph.corona H).equidistantDim = 4 * Nat.card W + 4`. -/
theorem equidistantDim_fig3Graph_corona [Finite W] [Nonempty W] (H : SimpleGraph W) :
    (fig3Graph.corona H).equidistantDim = 4 * (Nat.card W : ℕ∞) + 4 := by
  have hinter : (({1, 3, 4, 6} : Set (Fin 7)) ∩ {0, 2, 3, 5}).ncard = betaStar fig3Graph := by
    have heq : (({1, 3, 4, 6} : Set (Fin 7)) ∩ {0, 2, 3, 5}) = {3} := by
      ext x; fin_cases x <;> simp
    rw [heq, Set.ncard_singleton, betaStar_fig3Graph]
  have hUcard : (({1, 3, 4, 6} : Set (Fin 7)).ncard : ℕ∞) =
      fig3Graph.emptyBisectorGraph.vertexCoverNum := by
    have hcoe : ({1, 3, 4, 6} : Set (Fin 7)) = (({1, 3, 4, 6} : Finset (Fin 7)) : Set (Fin 7)) := by
      simp
    have hfin : ({1, 3, 4, 6} : Set (Fin 7)).ncard = 4 := by
      rw [hcoe, Set.ncard_coe_finset]; decide
    rw [hfin, vertexCoverNum_emptyBisectorGraph_fig3Graph]
    rfl
  rw [equidistantDim_corona_eq_lower_bound_of_exists connected_fig3Graph H
    fig3Graph_isVertexCover_U fig3Graph_isVertexCover_L fig3Graph_forwardEqualizedPair_UL
    hinter hUcard, vertexCoverNum_emptyBisectorGraph_fig3Graph,
    indepNum_emptyBisectorGraph_fig3Graph, betaStar_fig3Graph, add_assoc]
  norm_num

end LowerBoundAttainment

/-! ### 4. Upper Bound on `betaStar` and General Corona Upper Bound -/

section UpperBounds

variable {V W : Type*}

/-- For any graph `G` on a finite vertex type, `betaStar G` is at most
`G.emptyBisectorGraph.vertexCoverNum.toNat`. -/
theorem betaStar_le_toNat_vertexCoverNum [Finite V] (G : SimpleGraph V) :
    betaStar G ≤ G.emptyBisectorGraph.vertexCoverNum.toNat := by
  obtain ⟨C, hC_vc, hC_card⟩ := exists_finset_isVertexCover_card_eq G.emptyBisectorGraph
  have hle := betaStar_le_ncard_inter hC_vc isVertexCover_univ
    (isForwardEqualizedPair_univ_right G (C : Set V))
  rwa [Set.inter_univ, Set.ncard_coe_finset, hC_card] at hle

/-- For any graph `G` on a finite vertex type, `(betaStar G : ℕ∞)` is at most
`G.emptyBisectorGraph.vertexCoverNum`. -/
theorem betaStar_le_vertexCoverNum [Finite V] (G : SimpleGraph V) :
    (betaStar G : ℕ∞) ≤ G.emptyBisectorGraph.vertexCoverNum := by
  rw [← ENat.natCast_toNat vertexCoverNum_ne_top_of_finite]
  exact_mod_cast betaStar_le_toNat_vertexCoverNum G

/-- General upper bound in `ℕ∞` on `(G.corona H).equidistantDim` for finite `V, W` and connected
`G`. -/
theorem equidistantDim_corona_le_upper_bound [Finite V] [Finite W] {G : SimpleGraph V}
    (hG : G.Connected) (H : SimpleGraph W) :
    (G.corona H).equidistantDim ≤
      G.emptyBisectorGraph.vertexCoverNum * (Nat.card W : ℕ∞) + (Nat.card V : ℕ∞) := by
  rcases isEmpty_or_nonempty W with hE | hN
  · have : Fintype V := Fintype.ofFinite V
    have : Fintype W := Fintype.ofIsEmpty
    have hcard : Fintype.card (V ⊕ (V × W)) = Nat.card V := by
      simp [Nat.card_eq_fintype_card]
    calc (G.corona H).equidistantDim
        ≤ (Fintype.card (V ⊕ (V × W)) : ℕ∞) := (G.corona H).equidistantDim_le_card
      _ = (Nat.card V : ℕ∞) := by rw [hcard]
      _ ≤ G.emptyBisectorGraph.vertexCoverNum * (Nat.card W : ℕ∞) + (Nat.card V : ℕ∞) :=
        le_add_self
  · obtain ⟨C, hC_vc, hC_card⟩ := exists_finset_isVertexCover_card_eq G.emptyBisectorGraph
    have hdeq : (G.corona H).IsDistanceEqualizerSet (coronaLiftPair W (C : Set V) Set.univ) :=
      (isDistanceEqualizerSet_coronaLiftPair_iff hG hC_vc isVertexCover_univ).mpr
        (isForwardEqualizedPair_univ_right G (C : Set V))
    have hC_enc : ((C : Set V).encard : ℕ∞) = G.emptyBisectorGraph.vertexCoverNum := by
      rw [Set.encard_coe_eq_coe_finsetCard, hC_card,
        ENat.natCast_toNat vertexCoverNum_ne_top_of_finite]
    calc (G.corona H).equidistantDim
        ≤ (coronaLiftPair W (C : Set V) Set.univ).encard := hdeq.equidistantDim_le
      _ = (C : Set V).encard * (Nat.card W : ℕ∞) + (Set.univ : Set V).encard :=
        encard_coronaLiftPair (C : Set V) Set.univ
      _ = G.emptyBisectorGraph.vertexCoverNum * (Nat.card W : ℕ∞) + (Nat.card V : ℕ∞) := by
        rw [hC_enc, ← (Set.toFinite (Set.univ : Set V)).cast_ncard_eq, Set.ncard_univ]

/-- General upper bound in `ℕ` on `(G.corona H).equidistantDim.toNat` for finite `V, W` and
connected `G`. -/
theorem toNat_equidistantDim_corona_le_upper_bound [Finite V] [Finite W] {G : SimpleGraph V}
    (hG : G.Connected) (H : SimpleGraph W) :
    (G.corona H).equidistantDim.toNat ≤
      G.emptyBisectorGraph.vertexCoverNum.toNat * Nat.card W + Nat.card V := by
  have h := equidistantDim_corona_le_upper_bound hG H
  rw [← ENat.natCast_toNat (equidistantDim_ne_top_of_finite (G.corona H)),
    ← ENat.natCast_toNat vertexCoverNum_ne_top_of_finite] at h
  exact_mod_cast h

end UpperBounds

/-! ### 5. Characterization of `(G.corona H).equidistantDim = Nat.card V` and `K_5 ⊙ N_1` -/

section ExtremalCardCharacterization

variable {V W : Type*}

/-- Characterization of when `(G.corona H).equidistantDim` attains its minimum possible value
`Nat.card V`: either `G.emptyBisectorGraph.vertexCoverNum = 0`, or `Nat.card W = 1` and
`betaStar G = 0`. -/
theorem equidistantDim_corona_eq_card_iff [Finite V] [Finite W] [Nonempty W]
    {G : SimpleGraph V} (hG : G.Connected) {H : SimpleGraph W} :
    (G.corona H).equidistantDim = (Nat.card V : ℕ∞) ↔
      G.emptyBisectorGraph.vertexCoverNum = 0 ∨ (Nat.card W = 1 ∧ betaStar G = 0) := by
  refine ⟨fun heq ↦ ?_, fun hcond ↦ ?_⟩
  · have hlb := toNat_improved_lower_bound hG H
    have hdim : (G.corona H).equidistantDim.toNat = Nat.card V := by
      rw [heq, ENat.toNat_natCast]
    have hgallai := toNat_vertexCoverNum_add_indepNum_eq_card G.emptyBisectorGraph
    set β := G.emptyBisectorGraph.vertexCoverNum.toNat
    have hw_pos : 1 ≤ Nat.card W := Nat.card_pos
    have hβ_le : β ≤ β * Nat.card W := Nat.le_mul_of_pos_right β hw_pos
    have hsum : β * Nat.card W + betaStar G ≤ β := by omega
    have hb0 : betaStar G = 0 := by omega
    by_cases hβ0 : β = 0
    · refine Or.inl ?_
      rw [← ENat.natCast_toNat vertexCoverNum_ne_top_of_finite]
      exact_mod_cast hβ0
    · refine Or.inr ⟨?_, hb0⟩
      have hmul_eq : β * Nat.card W = β * 1 := by rw [mul_one]; omega
      exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hβ0) hmul_eq
  · have : Fintype V := Fintype.ofFinite V
    have hge : (Nat.card V : ℕ∞) ≤ (G.corona H).equidistantDim := by
      rw [Nat.card_eq_fintype_card]
      exact card_le_equidistantDim_corona hG H
    refine le_antisymm ?_ hge
    rcases hcond with hvc0 | ⟨hw1, hb0⟩
    · have hub := equidistantDim_corona_le_upper_bound hG H
      simpa [hvc0] using hub
    · obtain ⟨U, L, hU, hL, hfwd, hinter⟩ :=
        exists_forwardEqualizedPair_ncard_inter_eq_betaStar G
      have hdeq : (G.corona H).IsDistanceEqualizerSet (coronaLiftPair W U L) :=
        (isDistanceEqualizerSet_coronaLiftPair_iff hG hU hL).mpr hfwd
      have hie : (U ∪ L).ncard + (U ∩ L).ncard = U.ncard + L.ncard :=
        Set.ncard_union_add_ncard_inter U L (Set.toFinite U) (Set.toFinite L)
      rw [(isForwardEqualizedPair_iff.mp hfwd).1, Set.ncard_univ, hinter, hb0, add_zero] at hie
      have hncard : (coronaLiftPair W U L).ncard = Nat.card V := by
        rw [ncard_coronaLiftPair, hw1, mul_one, ← hie]
      calc (G.corona H).equidistantDim
          ≤ (coronaLiftPair W U L).encard := hdeq.equidistantDim_le
        _ = ((coronaLiftPair W U L).ncard : ℕ∞) :=
          (Set.toFinite (coronaLiftPair W U L)).cast_ncard_eq.symm
        _ = (Nat.card V : ℕ∞) := by rw [hncard]

private lemma exists_fin5_ne_pair (i j : Fin 5) : ∃ k : Fin 5, k ≠ i ∧ k ≠ j := by
  fin_cases i <;> fin_cases j <;>
    first
    | exact ⟨0, by decide, by decide⟩
    | exact ⟨1, by decide, by decide⟩
    | exact ⟨2, by decide, by decide⟩

/-- On $G = K_5 \odot N_1$, formalized as `(⊤ : SimpleGraph (Fin 5)).corona (⊥ : SimpleGraph Unit)`,
`betaStar G = 0` whereas `G.emptyBisectorGraph.vertexCoverNum = 5`, demonstrating that
`betaStar G = 0` does not imply `G.emptyBisectorGraph.vertexCoverNum = 0`. -/
theorem betaStar_k5CoronaN1_eq_zero_and_vertexCoverNum_eq_five :
    let G := (⊤ : SimpleGraph (Fin 5)).corona (⊥ : SimpleGraph Unit)
    betaStar G = 0 ∧ G.emptyBisectorGraph.vertexCoverNum = 5 := by
  intro G
  let U : Set (Fin 5 ⊕ (Fin 5 × Unit)) := Set.range Sum.inr
  let L : Set (Fin 5 ⊕ (Fin 5 × Unit)) := Set.range Sum.inl
  have hU_vc : G.emptyBisectorGraph.IsVertexCover U := by
    intro x y hadj
    by_contra hnot
    push Not at hnot
    rcases x with i | p
    · rcases y with j | q
      · obtain ⟨hne, hbis⟩ := emptyBisectorGraph_adj.mp hadj
        have hij : i ≠ j := fun h ↦ hne (congrArg Sum.inl h)
        obtain ⟨k, hki, hkj⟩ := exists_fin5_ne_pair i j
        have hmem : (Sum.inl k : Fin 5 ⊕ (Fin 5 × Unit)) ∈ G.bisector (Sum.inl i) (Sum.inl j) := by
          rw [mem_bisector_iff, edist_corona_inl_inl, edist_corona_inl_inl,
            edist_top_of_ne hki, edist_top_of_ne hkj]
        rw [hbis] at hmem
        exact Set.notMem_empty _ hmem
      · exact hnot.2 ⟨q, rfl⟩
    · exact hnot.1 ⟨p, rfl⟩
  have hL_vc : G.emptyBisectorGraph.IsVertexCover L := by
    intro x y hadj
    by_contra hnot
    push Not at hnot
    rcases x with i | ⟨i, ⟨⟩⟩
    · exact hnot.1 ⟨i, rfl⟩
    · rcases y with j | ⟨j, ⟨⟩⟩
      · exact hnot.2 ⟨j, rfl⟩
      · obtain ⟨hne, hbis⟩ := emptyBisectorGraph_adj.mp hadj
        have hij : i ≠ j := fun h ↦ hne (by subst h; rfl)
        obtain ⟨k, hki, hkj⟩ := exists_fin5_ne_pair i j
        have hmem : (Sum.inl k : Fin 5 ⊕ (Fin 5 × Unit)) ∈
            G.bisector (Sum.inr (i, ())) (Sum.inr (j, ())) := by
          rw [mem_bisector_iff, edist_corona_inl_inr, edist_corona_inl_inr,
            edist_top_of_ne hki, edist_top_of_ne hkj]
        rw [hbis] at hmem
        exact Set.notMem_empty _ hmem
  have hfwd : IsForwardEqualizedPair G U L := by
    refine isForwardEqualizedPair_iff.mpr ⟨?_, fun u v hu hv ↦ ?_⟩
    · ext (i | p)
      · exact iff_of_true (Or.inr ⟨i, rfl⟩) trivial
      · exact iff_of_true (Or.inl ⟨p, rfl⟩) trivial
    · rcases u with i | ⟨i, ⟨⟩⟩
      · exact (hu.2 ⟨i, rfl⟩).elim
      · rcases v with j | p
        · obtain ⟨k, hki, hkj⟩ := exists_fin5_ne_pair i j
          refine ⟨Sum.inl k, ?_⟩
          rw [edist_corona_inl_inr, edist_corona_inl_inl, edist_top_of_ne hki,
            edist_top_of_ne hkj]
        · exact (hv.2 ⟨p, rfl⟩).elim
  have hinter_empty : U ∩ L = ∅ := by
    ext (i | p) <;> simp [U, L]
  have hb0 : betaStar G = 0 := by
    have hle := betaStar_le_ncard_inter hU_vc hL_vc hfwd
    rw [hinter_empty, Set.ncard_empty] at hle
    exact Nat.eq_zero_of_le_zero hle
  have hadj_match : ∀ i : Fin 5, G.emptyBisectorGraph.Adj (Sum.inl i) (Sum.inr (i, ())) := by
    intro i
    refine emptyBisectorGraph_adj.mpr ⟨Sum.inl_ne_inr,
      Set.eq_empty_iff_forall_notMem.mpr fun z hz ↦ ?_⟩
    rw [mem_bisector_iff] at hz
    rcases z with a | ⟨a, ⟨⟩⟩
    · rw [edist_corona_inl_inl, edist_corona_inl_inr, edist_top] at hz
      split_ifs at hz <;> norm_num at hz
    · by_cases hai : a = i
      · subst hai
        rw [edist_corona_inr_inl, edist_self, edist_self] at hz
        norm_num at hz
      · rw [edist_corona_inr_inl, edist_corona_inr_inr_of_ne _ _ hai, edist_top_of_ne hai] at hz
        norm_num at hz
  have hvc_eq : G.emptyBisectorGraph.vertexCoverNum = 5 := by
    refine le_antisymm ?_ (le_iInf₂ fun C hC ↦ ?_)
    · have hL_enc : L.encard = 5 := by
        dsimp [L]
        rw [← Set.image_univ, Sum.inl_injective.encard_image, Set.encard_univ,
          ENat.card_eq_coe_fintype_card, Fintype.card_fin]
        rfl
      exact hL_vc.vertexCoverNum_le.trans_eq hL_enc
    · classical
      let f : Fin 5 → Fin 5 ⊕ (Fin 5 × Unit) := fun i ↦
        if Sum.inl i ∈ C then Sum.inl i else Sum.inr (i, ())
      have hf_mem : ∀ i : Fin 5, f i ∈ C := fun i ↦ by
        dsimp [f]
        split_ifs with hi
        · exact hi
        · exact (hC (hadj_match i)).resolve_left hi
      have hf_inj : Function.Injective f := by
        intro i j hij
        have proj : ∀ k : Fin 5, (match f k with | .inl a => a | .inr p => p.1) = k := fun k ↦ by
          dsimp [f]; split_ifs <;> rfl
        have h := congrArg (fun x : Fin 5 ⊕ (Fin 5 × Unit) ↦ match x with
          | .inl a => a | .inr p => p.1) hij
        rwa [proj i, proj j] at h
      have hsub : f '' Set.univ ⊆ C := by
        rintro _ ⟨i, -, rfl⟩; exact hf_mem i
      calc (5 : ℕ∞)
          = (Set.univ : Set (Fin 5)).encard := by
            rw [Set.encard_univ, ENat.card_eq_coe_fintype_card, Fintype.card_fin]; rfl
        _ = (f '' Set.univ).encard := (hf_inj.encard_image Set.univ).symm
        _ ≤ C.encard := Set.encard_le_encard hsub
  exact ⟨hb0, hvc_eq⟩

end ExtremalCardCharacterization

/-! ### 6. Corona Products over Complete Joins -/

section JoinCorona

variable {V₁ V₂ W : Type*}

private lemma connected_join_of_nonempty [Nonempty V₁] [Nonempty V₂]
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) : (G₁.join G₂).Connected := by
  obtain ⟨u₀⟩ := ‹Nonempty V₁›
  obtain ⟨v₀⟩ := ‹Nonempty V₂›
  have : Nonempty (V₁ ⊕ V₂) := ⟨Sum.inl u₀⟩
  refine ⟨fun x y ↦ ?_⟩
  rcases x with u₁ | w₁ <;> rcases y with u₂ | w₂
  · exact (Adj.reachable (join_adj_inl_inr u₁ v₀)).trans (Adj.reachable (join_adj_inr_inl v₀ u₂))
  · exact Adj.reachable (join_adj_inl_inr u₁ w₂)
  · exact Adj.reachable (join_adj_inr_inl w₁ u₂)
  · exact (Adj.reachable (join_adj_inr_inl w₁ u₀)).trans (Adj.reachable (join_adj_inl_inr u₀ w₂))

/-- When `V₁, V₂, W` are finite and nonempty and at least one of `G₁` or `G₂` has no isolated
vertices, the equidistant dimension of `(G₁.join G₂).corona H` is `Nat.card V₁ + Nat.card V₂`. -/
theorem equidistantDim_join_corona [Finite V₁] [Finite V₂] [Nonempty V₁] [Nonempty V₂]
    [Finite W] [Nonempty W] {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    (hiso : (∀ u : V₁, ¬ G₁.IsIsolated u) ∨ (∀ v : V₂, ¬ G₂.IsIsolated v))
    (H : SimpleGraph W) :
    ((G₁.join G₂).corona H).equidistantDim = (Nat.card V₁ : ℕ∞) + (Nat.card V₂ : ℕ∞) := by
  have hconn : (G₁.join G₂).Connected := connected_join_of_nonempty G₁ G₂
  have hvc0 : (G₁.join G₂).emptyBisectorGraph.vertexCoverNum = 0 :=
    vertexCoverNum_eq_zero.mpr (emptyBisectorGraph_join_eq_bot hiso)
  have heq := (equidistantDim_corona_eq_card_iff hconn (H := H)).mpr (Or.inl hvc0)
  rwa [Nat.card_sum, Nat.cast_add] at heq

end JoinCorona

/-! ### 7. Complete-Bipartite Empty Bisector Graphs and Bipartite Base Graphs -/

section BipartiteBase

variable {V W : Type*}

private lemma vertexCoverNum_eq_min_of_completeBipartite [Finite V] {K : SimpleGraph V}
    {A B : Set V}
    (hadj : ∀ u v : V, K.Adj u v ↔ (u ∈ A ∧ v ∈ B) ∨ (v ∈ A ∧ u ∈ B)) :
    K.vertexCoverNum = min (A.ncard : ℕ∞) (B.ncard : ℕ∞) := by
  have hA_vc : K.IsVertexCover A := fun u v huv ↦
    ((hadj u v).mp huv).elim (fun h ↦ Or.inl h.1) (fun h ↦ Or.inr h.1)
  have hB_vc : K.IsVertexCover B := fun u v huv ↦
    ((hadj u v).mp huv).elim (fun h ↦ Or.inr h.2) (fun h ↦ Or.inl h.2)
  refine le_antisymm ?_ (le_iInf₂ fun C hC ↦ ?_)
  · exact le_min
      (hA_vc.vertexCoverNum_le.trans_eq (Set.toFinite A).cast_ncard_eq.symm)
      (hB_vc.vertexCoverNum_le.trans_eq (Set.toFinite B).cast_ncard_eq.symm)
  · by_cases hAC : A ⊆ C
    · exact (min_le_left _ _).trans
        ((Set.toFinite A).cast_ncard_eq ▸ Set.encard_le_encard hAC)
    · have hBC : B ⊆ C := by
        obtain ⟨a, haA, haC⟩ := Set.not_subset.mp hAC
        intro b hbB
        have hab : K.Adj a b := (hadj a b).mpr (Or.inl ⟨haA, hbB⟩)
        exact (hC hab).resolve_left haC
      exact (min_le_right _ _).trans
        ((Set.toFinite B).cast_ncard_eq ▸ Set.encard_le_encard hBC)

private lemma indepNum_eq_max_of_completeBipartite [Finite V] {K : SimpleGraph V}
    {A B : Set V} (hdisj : Disjoint A B) (hAB : A ∪ B = Set.univ)
    (hadj : ∀ u v : V, K.Adj u v ↔ (u ∈ A ∧ v ∈ B) ∨ (v ∈ A ∧ u ∈ B)) :
    K.indepNum = max A.ncard B.ncard := by
  have hvc : K.vertexCoverNum.toNat = min A.ncard B.ncard := by
    have h := congrArg ENat.toNat (vertexCoverNum_eq_min_of_completeBipartite hadj)
    rcases le_total A.ncard B.ncard with hle | hle
    · rw [min_eq_left hle]
      rwa [min_eq_left (by exact_mod_cast hle), ENat.toNat_natCast] at h
    · rw [min_eq_right hle]
      rwa [min_eq_right (by exact_mod_cast hle), ENat.toNat_natCast] at h
  have hgallai := toNat_vertexCoverNum_add_indepNum_eq_card K
  have hpart : A.ncard + B.ncard = Nat.card V := by
    rw [← Set.ncard_union_eq hdisj (Set.toFinite A) (Set.toFinite B), hAB, Set.ncard_univ]
  have hminmax : min A.ncard B.ncard + max A.ncard B.ncard = A.ncard + B.ncard :=
    min_add_max A.ncard B.ncard
  omega

private lemma equidistantDim_corona_le_of_completeBipartite_ordered [Finite V] [Finite W]
    [Nonempty W] {G : SimpleGraph V} (hG : G.Connected) {A B : Set V}
    (hAB : A ∪ B = Set.univ)
    (hadj : ∀ u v : V, G.emptyBisectorGraph.Adj u v ↔ (u ∈ A ∧ v ∈ B) ∨ (v ∈ A ∧ u ∈ B))
    (H : SimpleGraph W) :
    (G.corona H).equidistantDim ≤ (B.ncard : ℕ∞) * (Nat.card W : ℕ∞) + (A.ncard : ℕ∞) := by
  have hA_vc : G.emptyBisectorGraph.IsVertexCover A := fun u v huv ↦
    ((hadj u v).mp huv).elim (fun h ↦ Or.inl h.1) (fun h ↦ Or.inr h.1)
  have hB_vc : G.emptyBisectorGraph.IsVertexCover B := fun u v huv ↦
    ((hadj u v).mp huv).elim (fun h ↦ Or.inr h.2) (fun h ↦ Or.inl h.2)
  have hfwd : IsForwardEqualizedPair G B A := by
    refine (Connected.isForwardEqualizedPair_iff_dist hG B A).mpr
      ⟨by rwa [Set.union_comm], fun u v hu hv ↦ ?_⟩
    have huv : G.emptyBisectorGraph.Adj u v := (hadj u v).mpr (Or.inr ⟨hv.1, hu.1⟩)
    exact hG.exists_dist_eq_add_one_of_emptyBisectorGraph_adj huv
  have hdeq : (G.corona H).IsDistanceEqualizerSet (coronaLiftPair W B A) :=
    (isDistanceEqualizerSet_coronaLiftPair_iff hG hB_vc hA_vc).mpr hfwd
  calc (G.corona H).equidistantDim
      ≤ (coronaLiftPair W B A).encard := hdeq.equidistantDim_le
    _ = B.encard * (Nat.card W : ℕ∞) + A.encard := encard_coronaLiftPair B A
    _ = (B.ncard : ℕ∞) * (Nat.card W : ℕ∞) + (A.ncard : ℕ∞) := by
      rw [← (Set.toFinite B).cast_ncard_eq, ← (Set.toFinite A).cast_ncard_eq]

/-- When `G` is connected and `G.emptyBisectorGraph` is complete bipartite on a full partition
`A ∪ B = Set.univ`, the corona equidistant dimension equals
`G.emptyBisectorGraph.vertexCoverNum * Nat.card W + G.emptyBisectorGraph.indepNum`. -/
theorem equidistantDim_corona_of_emptyBisectorGraph_completeBipartite
    [Finite V] [Finite W] [Nonempty W] {G : SimpleGraph V} (hG : G.Connected)
    {A B : Set V} (hdisj : Disjoint A B) (hAB : A ∪ B = Set.univ)
    (hadj : ∀ u v : V, G.emptyBisectorGraph.Adj u v ↔ (u ∈ A ∧ v ∈ B) ∨ (v ∈ A ∧ u ∈ B))
    (H : SimpleGraph W) :
    (G.corona H).equidistantDim =
      G.emptyBisectorGraph.vertexCoverNum * (Nat.card W : ℕ∞) +
        (G.emptyBisectorGraph.indepNum : ℕ∞) := by
  refine le_antisymm ?_ (lower_bound_without_betaStar hG H)
  rw [vertexCoverNum_eq_min_of_completeBipartite hadj,
    indepNum_eq_max_of_completeBipartite hdisj hAB hadj]
  rcases le_total B.ncard A.ncard with hBA | hAB_le
  · have hBA_cast : (B.ncard : ℕ∞) ≤ (A.ncard : ℕ∞) := by exact_mod_cast hBA
    rw [min_eq_right hBA_cast, max_eq_left hBA]
    exact equidistantDim_corona_le_of_completeBipartite_ordered hG hAB hadj H
  · have hAB_cast : (A.ncard : ℕ∞) ≤ (B.ncard : ℕ∞) := by exact_mod_cast hAB_le
    rw [min_eq_left hAB_cast, max_eq_right hAB_le]
    have hBA_univ : B ∪ A = Set.univ := by rwa [Set.union_comm]
    have hadj_symm : ∀ u v : V,
        G.emptyBisectorGraph.Adj u v ↔ (u ∈ B ∧ v ∈ A) ∨ (v ∈ B ∧ u ∈ A) := fun u v ↦ by
      rw [hadj u v]; tauto
    exact equidistantDim_corona_le_of_completeBipartite_ordered hG hBA_univ hadj_symm H

/-- If `G` is connected and bipartite with full bipartition `A ∪ B = Set.univ`, then
`G.emptyBisectorGraph` is complete bipartite with parts `A` and `B`. -/
theorem emptyBisectorGraph_isCompleteBipartite_of_bipartite {G : SimpleGraph V}
    (hG : G.Connected) {A B : Set V} (hB : G.IsBipartiteWith A B) (hAB : A ∪ B = Set.univ) :
    G.emptyBisectorGraph.IsBipartiteWith A B ∧
      ∀ u ∈ A, ∀ v ∈ B, G.emptyBisectorGraph.Adj u v := by
  have hadj := emptyBisectorGraph_completeBipartite_of_isBipartiteWith hG hB hAB
  refine ⟨⟨hB.disjoint, fun u v huv ↦ ?_⟩, fun u hu v hv ↦ (hadj u v).mpr (Or.inl ⟨hu, hv⟩)⟩
  rcases (hadj u v).mp huv with h | ⟨hvA, huB⟩
  · exact Or.inl h
  · exact Or.inr ⟨huB, hvA⟩

/-- For a connected bipartite graph `G` with full bipartition `A ∪ B = Set.univ` satisfying
`B.ncard ≤ A.ncard`, the equidistant dimension of `G.corona H` is
`B.ncard * Nat.card W + A.ncard`. -/
theorem equidistantDim_corona_of_isBipartiteWith [Finite V] [Finite W] [Nonempty W]
    {G : SimpleGraph V} (hG : G.Connected) {A B : Set V} (hB : G.IsBipartiteWith A B)
    (hAB : A ∪ B = Set.univ) (hle : B.ncard ≤ A.ncard) (H : SimpleGraph W) :
    (G.corona H).equidistantDim = (B.ncard : ℕ∞) * (Nat.card W : ℕ∞) + (A.ncard : ℕ∞) := by
  have hadj := emptyBisectorGraph_completeBipartite_of_isBipartiteWith hG hB hAB
  rw [equidistantDim_corona_of_emptyBisectorGraph_completeBipartite hG hB.disjoint hAB hadj H,
    vertexCoverNum_eq_min_of_completeBipartite hadj,
    indepNum_eq_max_of_completeBipartite hB.disjoint hAB hadj,
    min_eq_right (by exact_mod_cast hle), max_eq_left hle]

end BipartiteBase

end Papers.arxiv_2602_23884
