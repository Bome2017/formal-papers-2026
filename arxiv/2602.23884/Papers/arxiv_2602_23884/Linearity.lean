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

public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import Papers.arxiv_2602_23884.GeneralBounds

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FinCases

/-!
# Threshold-Dependent Linearity of Corona Equidistant Dimension

Lean 4 formalization of Section 4 (`\label{Sec:linnh}`, lines 809--1242) of `arXiv:2602.23884`
(`arXiv:2602.23884`
`Results_on_the_equidistant_dimention_of_corona_product_graphs_v5.6.tex`), establishing the
asymptotic growth rate of $\xi(G \odot H) / \mathrm{n}(H)$, upper bounds on $|U(S)|$ for
fiber-uniform optimal distance-equalizer sets, exact threshold-dependent linearity of
$\xi(G \odot H)$ in $\mathrm{n}(H)$, and complete piecewise formulas for the 6-vertex and 8-vertex
examples.

## Main declarations

- **Asymptotic limit**: `tendsto_equidistantDim_corona_div`,
  `tendsto_equidistantDim_corona_seq_div`.
- **Fiber-support bounds & threshold**: `fiberSupport_ncard_le_min_div_of_optimal`,
  `fiberSupport_ncard_le_real_of_optimal_fiber_uniform`,
  `fiberSupport_ncard_eq_vertexCoverNum_of_gt_threshold`.
- **Corona residual $R_G(H)$**: `coronaResidual`, `coronaResidual_def`,
  `vertexCoverNum_mul_card_le_toNat_equidistantDim`,
  `toNat_equidistantDim_corona_eq_add_coronaResidual`, `coronaResidual_le_of_eq_threshold_succ`,
  `coronaResidual_eq_of_ge_threshold_succ`.
- **Threshold linearity**: `linearityIntercept`, `linearityIntercept_def`,
  `indepNum_add_betaStar_le_linearityIntercept`, `linearityIntercept_le_card`,
  `equidistantDim_corona_eq_of_gt_threshold`, `equidistantDim_corona_le_of_le_threshold`,
  `exists_linearity_intercept_corona`, `exists_toNat_linearity_intercept_corona`,
  `twoTrianglesBridgeGraph`, `not_linearity_nh_literal_emptyBisector_betaStar`.
- **Examples**: `fishGraph`, `fishGraph_adj`, `instDecidableRelFishGraphAdj`,
  `connected_fishGraph`, `emptyBisectorGraph_fishGraph_adj`,
  `vertexCoverNum_emptyBisectorGraph_fishGraph`, `indepNum_emptyBisectorGraph_fishGraph`,
  `betaStar_fishGraph`, `equidistantDim_fishGraph_corona`,
  `equidistantDim_fishGraph_corona_fin_one`, `equidistantDim_fishGraph_corona_fin_two`,
  `equidistantDim_fishGraph_corona_fin_three`, `nonlinGraph`, `nonlinGraph_adj`,
  `instDecidableRelNonlinGraphAdj`, `connected_nonlinGraph`, `emptyBisectorGraph_nonlinGraph_adj`,
  `vertexCoverNum_emptyBisectorGraph_nonlinGraph`, `indepNum_emptyBisectorGraph_nonlinGraph`,
  `betaStar_nonlinGraph`, `equidistantDim_nonlinGraph_corona`,
  `equidistantDim_nonlinGraph_corona_fin_one`, `equidistantDim_nonlinGraph_corona_fin_two`,
  `equidistantDim_nonlinGraph_corona_fin_three`, `equidistantDim_nonlinGraph_corona_fin_four`.

## Source correspondence

`arXiv:2602.23884`
`Results_on_the_equidistant_dimention_of_corona_product_graphs_v5.6.tex`:
- Asymptotic limit (lines 811--815): `tendsto_equidistantDim_corona_div`,
  `tendsto_equidistantDim_corona_seq_div`.
- `\label{Ubounds}`: `fiberSupport_ncard_le_min_div_of_optimal`,
  `fiberSupport_ncard_le_real_of_optimal_fiber_uniform`.
- `\label{u_betaset_condition}`: `fiberSupport_ncard_eq_vertexCoverNum_of_gt_threshold`.
- Residual $R_G(H)$ & `\label{lemma_linear_Rg}`: `coronaResidual`,
  `vertexCoverNum_mul_card_le_toNat_equidistantDim`,
  `toNat_equidistantDim_corona_eq_add_coronaResidual`, `coronaResidual_le_of_eq_threshold_succ`,
  `coronaResidual_eq_of_ge_threshold_succ`.
- `\label{linearity_nh}`: `linearityIntercept`, `indepNum_add_betaStar_le_linearityIntercept`,
  `linearityIntercept_le_card`, `equidistantDim_corona_eq_of_gt_threshold`,
  `equidistantDim_corona_le_of_le_threshold`, `exists_linearity_intercept_corona`,
  `exists_toNat_linearity_intercept_corona`, `twoTrianglesBridgeGraph`,
  `not_linearity_nh_literal_emptyBisector_betaStar`.
- `\label{fig:FigFish}`, `\label{formulaFish}` & `\label{tableFish}`: `fishGraph`,
  `connected_fishGraph`, `emptyBisectorGraph_fishGraph_adj`,
  `vertexCoverNum_emptyBisectorGraph_fishGraph`, `indepNum_emptyBisectorGraph_fishGraph`,
  `betaStar_fishGraph`, `equidistantDim_fishGraph_corona`,
  `equidistantDim_fishGraph_corona_fin_one`, `equidistantDim_fishGraph_corona_fin_two`,
  `equidistantDim_fishGraph_corona_fin_three`.
- `\label{fig:NonLinearity}` & `\label{graphic:noLinear}`: `nonlinGraph`, `connected_nonlinGraph`,
  `emptyBisectorGraph_nonlinGraph_adj`, `vertexCoverNum_emptyBisectorGraph_nonlinGraph`,
  `indepNum_emptyBisectorGraph_nonlinGraph`, `betaStar_nonlinGraph`,
  `equidistantDim_nonlinGraph_corona`, `equidistantDim_nonlinGraph_corona_fin_one`,
  `equidistantDim_nonlinGraph_corona_fin_two`, `equidistantDim_nonlinGraph_corona_fin_three`,
  `equidistantDim_nonlinGraph_corona_fin_four`.

## Formalization Notes

In `\label{linearity_nh}` (line 936), the theorem statement writes
$\alpha(\widehat{G}) + \beta^*(\widehat{G}) \le k(G) \le \mathrm{n}(G)$, whereas its proof on
line 944 derives $\alpha(\widehat{G}) + \beta^*(G) \le k(G) \le \mathrm{n}(G)$ from
`\label{improvedlbound}` (and `\label{intersectminEq}` defines $\beta^*$ only for connected graphs,
while $\widehat{G}$ may be disconnected). Under the natural extension of `betaStar` to arbitrary
graphs, `not_linearity_nh_literal_emptyBisector_betaStar` proves that the literal inequality
$\alpha(\widehat{G}) + \beta^*(\widehat{G}) \le k(G)$ fails on the 6-vertex connected graph
`twoTrianglesBridgeGraph` ($\alpha(\widehat{G}) = 3$, $\beta^*(\widehat{G}) = 2$, $k(G) = 3$),
while `exists_linearity_intercept_corona` proves the intended bound
`G.emptyBisectorGraph.indepNum + betaStar G ≤ k ∧ k ≤ Nat.card V`.
-/

@[expose] public section

namespace Papers.arxiv_2602_23884

open SimpleGraph

/-! ### 1. Asymptotic Linearity of `equidistantDim` -/

section AsymptoticLimit

universe u v

variable {V : Type u}

/-- For any finite connected graph `G`, the ratio
`((G.corona (⊥ : SimpleGraph (Fin m))).equidistantDim.toNat : ℝ) / m` converges as `m → ∞` to
`(G.emptyBisectorGraph.vertexCoverNum.toNat : ℝ)`. By order-invariance
(`equidistantDim_corona_eq_of_card_eq`), `(G.corona H).equidistantDim` agrees with
`(G.corona (⊥ : SimpleGraph (Fin m))).equidistantDim` for every graph `H` of order `m`. -/
theorem tendsto_equidistantDim_corona_div [Finite V] {G : SimpleGraph V} (hG : G.Connected) :
    Filter.Tendsto
      (fun m : ℕ ↦ (((G.corona (⊥ : SimpleGraph (Fin m))).equidistantDim.toNat : ℝ) / (m : ℝ)))
      Filter.atTop (nhds (G.emptyBisectorGraph.vertexCoverNum.toNat : ℝ)) := by
  let β := G.emptyBisectorGraph.vertexCoverNum.toNat
  have hup : Filter.Tendsto (fun m : ℕ ↦ (β : ℝ) + (Nat.card V : ℝ) / (m : ℝ))
      Filter.atTop (nhds (β : ℝ)) := by
    simpa only [add_zero] using
      tendsto_const_nhds.add (tendsto_const_div_atTop_nhds_zero_nat (Nat.card V : ℝ))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup
    (Filter.eventually_atTop.mpr ⟨1, fun m hm ↦ ?_⟩)
    (Filter.eventually_atTop.mpr ⟨1, fun m hm ↦ ?_⟩)
  · have : Nonempty (Fin m) := Fin.pos_iff_nonempty.mp hm
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
    have hlb := toNat_improved_lower_bound hG (⊥ : SimpleGraph (Fin m))
    rw [Nat.card_fin] at hlb
    have hmul : β * m ≤ (G.corona (⊥ : SimpleGraph (Fin m))).equidistantDim.toNat := by
      dsimp only [β]; omega
    exact (le_div_iff₀ hm_pos).mpr (by exact_mod_cast hmul)
  · have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
    have hub := toNat_equidistantDim_corona_le_upper_bound hG (⊥ : SimpleGraph (Fin m))
    rw [Nat.card_fin] at hub
    have hub_real : ((G.corona (⊥ : SimpleGraph (Fin m))).equidistantDim.toNat : ℝ) ≤
        (β : ℝ) * (m : ℝ) + (Nat.card V : ℝ) := by dsimp only [β]; exact_mod_cast hub
    calc (((G.corona (⊥ : SimpleGraph (Fin m))).equidistantDim.toNat : ℝ) / (m : ℝ))
        ≤ ((β : ℝ) * (m : ℝ) + (Nat.card V : ℝ)) / (m : ℝ) :=
          div_le_div_of_nonneg_right hub_real hm_pos.le
      _ = (β : ℝ) + (Nat.card V : ℝ) / (m : ℝ) := by
          rw [add_div, mul_div_cancel_right₀ _ hm_pos.ne']

/-- For any finite connected graph `G` and any sequence of finite graphs `H m` with
`Nat.card (W m) = m`, `((G.corona (H m)).equidistantDim.toNat : ℝ) / m` converges to
`(G.emptyBisectorGraph.vertexCoverNum.toNat : ℝ)` as `m → ∞`. -/
theorem tendsto_equidistantDim_corona_seq_div [Finite V] {G : SimpleGraph V} (hG : G.Connected)
    {W : ℕ → Type v} [∀ m, Finite (W m)] (H : ∀ m, SimpleGraph (W m))
    (hcard : ∀ m, Nat.card (W m) = m) :
    Filter.Tendsto
      (fun m : ℕ ↦ (((G.corona (H m)).equidistantDim.toNat : ℝ) / (m : ℝ)))
      Filter.atTop (nhds (G.emptyBisectorGraph.vertexCoverNum.toNat : ℝ)) := by
  have heq : (fun m : ℕ ↦ (((G.corona (H m)).equidistantDim.toNat : ℝ) / (m : ℝ))) =
      (fun m : ℕ ↦
        (((G.corona (⊥ : SimpleGraph (Fin m))).equidistantDim.toNat : ℝ) / (m : ℝ))) := by
    ext m
    rw [equidistantDim_corona_eq_of_card_eq hG (H m) (⊥ : SimpleGraph (Fin m))
      ((hcard m).trans (Nat.card_fin m).symm)]
  rw [heq]
  exact tendsto_equidistantDim_corona_div hG

end AsymptoticLimit

/-! ### 2. Fiber-Support Bounds and Threshold Criterion -/

section FiberSupportBounds

variable {V W : Type*}

private lemma nonempty_of_one_le_card (h : 1 ≤ Nat.card W) : Nonempty W := by
  by_contra hemp; rw [not_nonempty_iff] at hemp; simp [Nat.card_of_isEmpty] at h

private lemma vc_toNat_le_ncard [Finite V] {K : SimpleGraph V} {C : Set V}
    (hC : K.IsVertexCover C) : K.vertexCoverNum.toNat ≤ C.ncard :=
  ENat.toNat_le_of_le_natCast ((Set.toFinite C).cast_ncard_eq ▸ hC.vertexCoverNum_le)

private lemma one_le_indepNum_emptyBisectorGraph [Finite V] {G : SimpleGraph V}
    (hG : G.Connected) : 1 ≤ G.emptyBisectorGraph.indepNum := by
  have : Nonempty V := hG.nonempty
  obtain ⟨v₀⟩ := ‹Nonempty V›
  let C : Set V := Set.univ \ {v₀}
  have hvc : G.emptyBisectorGraph.IsVertexCover C := fun u v hadj ↦ by
    by_contra hnot
    simp only [C, Set.mem_sdiff, Set.mem_univ, Set.mem_singleton_iff, true_and, not_not,
      not_or] at hnot
    exact G.emptyBisectorGraph.ne_of_adj hadj (hnot.1.trans hnot.2.symm)
  have hle := vc_toNat_le_ncard hvc
  have hncard : C.ncard = Nat.card V - 1 := by
    rw [Set.ncard_sdiff (Set.subset_univ _) (Set.toFinite _), Set.ncard_univ, Set.ncard_singleton]
  have hpos : 1 ≤ Nat.card V := Nat.card_pos
  have hgallai := toNat_vertexCoverNum_add_indepNum_eq_card G.emptyBisectorGraph
  omega

private lemma fiberSupport_ncard_sub_mul_le_of_optimal [Finite V] [Finite W] [Nonempty W]
    {G : SimpleGraph V} (hG : G.Connected) {H : SimpleGraph W} {S : Finset (V ⊕ (V × W))}
    (hS_deq : (G.corona H).IsDistanceEqualizerSet (S : Set (V ⊕ (V × W))))
    (hS_opt : (S.card : ℕ∞) = (G.corona H).equidistantDim)
    (hunif : ∀ v : V, (∀ w : W, Sum.inr (v, w) ∉ S) ∨ (∀ w : W, Sum.inr (v, w) ∈ S)) :
    ((fiberSupport W (S : Set (V ⊕ (V × W)))).ncard -
        G.emptyBisectorGraph.vertexCoverNum.toNat) * Nat.card W ≤
      G.emptyBisectorGraph.indepNum ∧
    ((fiberSupport W (S : Set (V ⊕ (V × W)))).ncard -
        G.emptyBisectorGraph.vertexCoverNum.toNat) * (Nat.card W - 1) ≤
      G.emptyBisectorGraph.vertexCoverNum.toNat - betaStar G := by
  set U : Set V := fiberSupport W (S : Set (V ⊕ (V × W)))
  let L : Set V := baseSlice W (S : Set (V ⊕ (V × W)))
  have hU : G.emptyBisectorGraph.IsVertexCover U :=
    isVertexCover_fiberSupport_of_isDistanceEqualizerSet hG hS_deq
  have hL : G.emptyBisectorGraph.IsVertexCover L :=
    isVertexCover_baseSlice_of_isDistanceEqualizerSet hG hS_deq
  have hU_ge : G.emptyBisectorGraph.vertexCoverNum.toNat ≤ U.ncard := vc_toNat_le_ncard hU
  have hL_ge : G.emptyBisectorGraph.vertexCoverNum.toNat ≤ L.ncard := vc_toNat_le_ncard hL
  have hS_ncard : S.card = U.ncard * Nat.card W + L.ncard := by
    rw [← Set.ncard_coe_finset S]; exact ncard_eq_of_fiber_uniform hunif
  have hS_toNat : S.card = (G.corona H).equidistantDim.toNat := by
    simpa using congrArg ENat.toNat hS_opt
  have hub := toNat_equidistantDim_corona_le_upper_bound hG H
  have hgallai := toNat_vertexCoverNum_add_indepNum_eq_card G.emptyBisectorGraph
  set β := G.emptyBisectorGraph.vertexCoverNum.toNat
  set m := Nat.card W
  have hm_pos : 1 ≤ m := Nat.card_pos
  have hsub_mul : (U.ncard - β) * m + β * m = U.ncard * m := by
    rw [← add_mul, Nat.sub_add_cancel hU_ge]
  refine ⟨by omega, ?_⟩
  have hSeq : (S : Set (V ⊕ (V × W))) = coronaLiftPair W U L :=
    eq_coronaLiftPair_of_fiber_uniform hunif
  have hfwd := (isDistanceEqualizerSet_coronaLiftPair_iff hG hU hL).mp (hSeq ▸ hS_deq)
  have hb_le : betaStar G ≤ (U ∩ L).ncard := betaStar_le_ncard_inter hU hL hfwd
  have hb_vc := betaStar_le_toNat_vertexCoverNum G
  have hie := Set.ncard_union_add_ncard_inter U L (Set.toFinite U) (Set.toFinite L)
  rw [(isForwardEqualizedPair_iff.mp hfwd).1, Set.ncard_univ] at hie
  have hm_split : (U.ncard - β) * (m - 1) + (U.ncard - β) = (U.ncard - β) * m := by
    conv_rhs => rw [show m = (m - 1) + 1 by omega, mul_add, mul_one]
  omega

/-- Floor-division `ℕ` bound on `(fiberSupport W S).ncard` for an optimal fiber-uniform
distance-equalizer set `S` of `G.corona H` when `G` is connected and `2 ≤ Nat.card W`. -/
theorem fiberSupport_ncard_le_min_div_of_optimal [Finite V] [Finite W]
    {G : SimpleGraph V} (hG : G.Connected) {H : SimpleGraph W} (hW : 2 ≤ Nat.card W)
    {S : Finset (V ⊕ (V × W))}
    (hS_deq : (G.corona H).IsDistanceEqualizerSet (S : Set (V ⊕ (V × W))))
    (hS_opt : (S.card : ℕ∞) = (G.corona H).equidistantDim)
    (hunif : ∀ v : V, (∀ w : W, Sum.inr (v, w) ∉ S) ∨ (∀ w : W, Sum.inr (v, w) ∈ S)) :
    (fiberSupport W (S : Set (V ⊕ (V × W)))).ncard ≤
      G.emptyBisectorGraph.vertexCoverNum.toNat +
        min (G.emptyBisectorGraph.indepNum / Nat.card W)
          ((G.emptyBisectorGraph.vertexCoverNum.toNat - betaStar G) / (Nat.card W - 1)) := by
  have : Nonempty W := nonempty_of_one_le_card (by omega)
  obtain ⟨h1, h2⟩ := fiberSupport_ncard_sub_mul_le_of_optimal hG hS_deq hS_opt hunif
  have hU_ge := vc_toNat_le_ncard (isVertexCover_fiberSupport_of_isDistanceEqualizerSet hG hS_deq)
  have hd := le_min ((Nat.le_div_iff_mul_le (by omega)).mpr h1)
    ((Nat.le_div_iff_mul_le (by omega)).mpr h2)
  omega

/-- Exact-division `ℝ` upper bound on `(fiberSupport W S).ncard` for an optimal fiber-uniform
distance-equalizer set `S` of `G.corona H` when `G` is connected and `2 ≤ Nat.card W`. -/
theorem fiberSupport_ncard_le_real_of_optimal_fiber_uniform [Finite V] [Finite W]
    {G : SimpleGraph V} (hG : G.Connected) {H : SimpleGraph W} (hW : 2 ≤ Nat.card W)
    {S : Finset (V ⊕ (V × W))}
    (hS_deq : (G.corona H).IsDistanceEqualizerSet (S : Set (V ⊕ (V × W))))
    (hS_opt : (S.card : ℕ∞) = (G.corona H).equidistantDim)
    (hunif : ∀ v : V, (∀ w : W, Sum.inr (v, w) ∉ S) ∨ (∀ w : W, Sum.inr (v, w) ∈ S)) :
    ((fiberSupport W (S : Set (V ⊕ (V × W)))).ncard : ℝ) ≤
      (G.emptyBisectorGraph.vertexCoverNum.toNat : ℝ) +
        min ((G.emptyBisectorGraph.indepNum : ℝ) / (Nat.card W : ℝ))
          (((G.emptyBisectorGraph.vertexCoverNum.toNat - betaStar G : ℕ) : ℝ) /
            ((Nat.card W : ℝ) - 1)) := by
  have : Nonempty W := nonempty_of_one_le_card (by omega)
  obtain ⟨h1, h2⟩ := fiberSupport_ncard_sub_mul_le_of_optimal hG hS_deq hS_opt hunif
  let U : Set V := fiberSupport W (S : Set (V ⊕ (V × W)))
  let β := G.emptyBisectorGraph.vertexCoverNum.toNat
  have hU_ge : β ≤ U.ncard :=
    vc_toNat_le_ncard (isVertexCover_fiberSupport_of_isDistanceEqualizerSet hG hS_deq)
  have hm_pos : (0 : ℝ) < (Nat.card W : ℝ) := by exact_mod_cast (by omega : 0 < Nat.card W)
  have hm1_pos : (0 : ℝ) < (Nat.card W : ℝ) - 1 :=
    sub_pos.mpr (by exact_mod_cast (by omega : 1 < Nat.card W))
  have hr1 : (U.ncard : ℝ) - (β : ℝ) ≤ (G.emptyBisectorGraph.indepNum : ℝ) / (Nat.card W : ℝ) :=
    (le_div_iff₀ hm_pos).mpr <| by
      simpa [Nat.cast_mul, Nat.cast_sub hU_ge] using
        (by exact_mod_cast h1 :
          (((U.ncard - β) * Nat.card W : ℕ) : ℝ) ≤ G.emptyBisectorGraph.indepNum)
  have hr2 : (U.ncard : ℝ) - (β : ℝ) ≤ ((β - betaStar G : ℕ) : ℝ) / ((Nat.card W : ℝ) - 1) :=
    (le_div_iff₀ hm1_pos).mpr <| by
      simpa [Nat.cast_mul, Nat.cast_sub hU_ge, Nat.cast_sub (by omega : 1 ≤ Nat.card W)] using
        (by exact_mod_cast h2 : (((U.ncard - β) * (Nat.card W - 1) : ℕ) : ℝ) ≤ ↑(β - betaStar G))
  exact sub_le_iff_le_add'.mp (le_min hr1 hr2)

/-- When `Nat.card W` strictly exceeds
`min G.emptyBisectorGraph.indepNum (G.emptyBisectorGraph.vertexCoverNum.toNat - betaStar G + 1)`,
the fiber support `fiberSupport W S` of every optimal fiber-uniform distance-equalizer set `S` of
`G.corona H` is a minimum vertex cover of `G.emptyBisectorGraph`. -/
theorem fiberSupport_ncard_eq_vertexCoverNum_of_gt_threshold [Finite V] [Finite W]
    {G : SimpleGraph V} (hG : G.Connected) {H : SimpleGraph W}
    (hthresh : min G.emptyBisectorGraph.indepNum
      (G.emptyBisectorGraph.vertexCoverNum.toNat - betaStar G + 1) < Nat.card W)
    {S : Finset (V ⊕ (V × W))}
    (hS_deq : (G.corona H).IsDistanceEqualizerSet (S : Set (V ⊕ (V × W))))
    (hS_opt : (S.card : ℕ∞) = (G.corona H).equidistantDim)
    (hunif : ∀ v : V, (∀ w : W, Sum.inr (v, w) ∉ S) ∨ (∀ w : W, Sum.inr (v, w) ∈ S)) :
    ((fiberSupport W (S : Set (V ⊕ (V × W)))).ncard : ℕ∞) = G.emptyBisectorGraph.vertexCoverNum ∧
      G.emptyBisectorGraph.IsVertexCover (fiberSupport W (S : Set (V ⊕ (V × W)))) := by
  have hα_pos : 1 ≤ G.emptyBisectorGraph.indepNum := one_le_indepNum_emptyBisectorGraph hG
  have hmin_pos : 1 ≤ min G.emptyBisectorGraph.indepNum
      (G.emptyBisectorGraph.vertexCoverNum.toNat - betaStar G + 1) := le_min hα_pos (by omega)
  have : Nonempty W := nonempty_of_one_le_card (by omega)
  let U : Set V := fiberSupport W (S : Set (V ⊕ (V × W)))
  have hU_vc := isVertexCover_fiberSupport_of_isDistanceEqualizerSet hG hS_deq
  obtain ⟨h1, h2⟩ := fiberSupport_ncard_sub_mul_le_of_optimal hG hS_deq hS_opt hunif
  let β := G.emptyBisectorGraph.vertexCoverNum.toNat
  let d := U.ncard - β
  have hU_ge : β ≤ U.ncard := vc_toNat_le_ncard hU_vc
  have hd0 : d = 0 := by
    by_contra hd_ne
    have hd_pos : 1 ≤ d := Nat.pos_of_ne_zero hd_ne
    rcases min_lt_iff.mp hthresh with hlt_α | hlt_β
    · have hm_le := Nat.le_mul_of_pos_left (Nat.card W) hd_pos
      dsimp only [U, β, d] at hm_le h1; omega
    · have hm1_le := Nat.le_mul_of_pos_left (Nat.card W - 1) hd_pos
      dsimp only [U, β, d] at hm1_le h2; omega
  have hUnat : U.ncard = β := by dsimp only [d] at hd0; omega
  refine ⟨?_, hU_vc⟩
  change (U.ncard : ℕ∞) = G.emptyBisectorGraph.vertexCoverNum
  rw [hUnat, ENat.natCast_toNat vertexCoverNum_ne_top_of_finite]

end FiberSupportBounds

/-! ### 3. Corona Residual `coronaResidual` and Threshold Stabilization -/

section CoronaResidual

variable {V W W' : Type*}

/-- The auxiliary residual `coronaResidual G H` ($R_G(H)$), defined as
`(G.corona H).equidistantDim.toNat - G.emptyBisectorGraph.vertexCoverNum.toNat * Nat.card W`. -/
noncomputable def coronaResidual (G : SimpleGraph V) (H : SimpleGraph W) : ℕ :=
  (G.corona H).equidistantDim.toNat - G.emptyBisectorGraph.vertexCoverNum.toNat * Nat.card W

/-- Definitional expansion of `coronaResidual`. -/
lemma coronaResidual_def (G : SimpleGraph V) (H : SimpleGraph W) :
    coronaResidual G H =
      (G.corona H).equidistantDim.toNat -
        G.emptyBisectorGraph.vertexCoverNum.toNat * Nat.card W := rfl

/-- For any finite connected graph `G` and finite `W`, the linear slope term
`G.emptyBisectorGraph.vertexCoverNum.toNat * Nat.card W` is at most
`(G.corona H).equidistantDim.toNat`. -/
theorem vertexCoverNum_mul_card_le_toNat_equidistantDim [Finite V] [Finite W]
    {G : SimpleGraph V} (hG : G.Connected) (H : SimpleGraph W) :
    G.emptyBisectorGraph.vertexCoverNum.toNat * Nat.card W ≤
      (G.corona H).equidistantDim.toNat := by
  rcases isEmpty_or_nonempty W with hE | hN
  · simp [Nat.card_of_isEmpty]
  · exact Nat.le_add_right _ _ |>.trans (toNat_lower_bound_without_betaStar hG H)

/-- Exact additive decomposition
`(G.corona H).equidistantDim.toNat = β * Nat.card W + coronaResidual G H` with no `ℕ`-subtraction
truncation. -/
theorem toNat_equidistantDim_corona_eq_add_coronaResidual [Finite V] [Finite W]
    {G : SimpleGraph V} (hG : G.Connected) (H : SimpleGraph W) :
    (G.corona H).equidistantDim.toNat =
      G.emptyBisectorGraph.vertexCoverNum.toNat * Nat.card W + coronaResidual G H := by
  have hle := vertexCoverNum_mul_card_le_toNat_equidistantDim hG H
  rw [coronaResidual_def]; omega

private lemma coronaResidual_le_of_gt_threshold [Finite V] [Finite W] [Nonempty W] [Finite W']
    {G : SimpleGraph V} (hG : G.Connected) (H : SimpleGraph W) {H' : SimpleGraph W'}
    (hgt : min G.emptyBisectorGraph.indepNum
      (G.emptyBisectorGraph.vertexCoverNum.toNat - betaStar G + 1) < Nat.card W') :
    coronaResidual G H ≤ coronaResidual G H' := by
  have hα_pos := one_le_indepNum_emptyBisectorGraph hG
  have : Nonempty W' := nonempty_of_one_le_card (by
    have := le_min hα_pos (by omega :
      1 ≤ G.emptyBisectorGraph.vertexCoverNum.toNat - betaStar G + 1); omega)
  obtain ⟨S', hS'_deq, hS'_opt, hS'_unif⟩ :=
    exists_optimal_fiber_uniform_distanceEqualizerSet hG H'
  obtain ⟨hU'_card, hU'_vc⟩ :=
    fiberSupport_ncard_eq_vertexCoverNum_of_gt_threshold hG hgt hS'_deq hS'_opt hS'_unif
  let U' : Set V := fiberSupport W' (S' : Set (V ⊕ (V × W')))
  let L' : Set V := baseSlice W' (S' : Set (V ⊕ (V × W')))
  have hL'_vc := isVertexCover_baseSlice_of_isDistanceEqualizerSet hG hS'_deq
  have hSeq' : (S' : Set (V ⊕ (V × W'))) = coronaLiftPair W' U' L' :=
    eq_coronaLiftPair_of_fiber_uniform hS'_unif
  have hfwd' := (isDistanceEqualizerSet_coronaLiftPair_iff hG hU'_vc hL'_vc).mp (hSeq' ▸ hS'_deq)
  have hU'_nat : U'.ncard = G.emptyBisectorGraph.vertexCoverNum.toNat := by
    have h := congrArg ENat.toNat hU'_card; rwa [ENat.toNat_natCast] at h
  have hS'_nat : (G.corona H').equidistantDim.toNat =
      G.emptyBisectorGraph.vertexCoverNum.toNat * Nat.card W' + L'.ncard := by
    have htoNat : S'.card = (G.corona H').equidistantDim.toNat := by
      simpa using congrArg ENat.toNat hS'_opt
    rw [← htoNat, ← Set.ncard_coe_finset S', ncard_eq_of_fiber_uniform hS'_unif, hU'_nat]
  have hW_deq : (G.corona H).IsDistanceEqualizerSet (coronaLiftPair W U' L') :=
    (isDistanceEqualizerSet_coronaLiftPair_iff hG hU'_vc hL'_vc).mpr hfwd'
  have hH_le : (G.corona H).equidistantDim.toNat ≤
      G.emptyBisectorGraph.vertexCoverNum.toNat * Nat.card W + L'.ncard := by
    refine ENat.toNat_le_of_le_natCast ?_
    calc (G.corona H).equidistantDim
        ≤ (coronaLiftPair W U' L').encard := hW_deq.equidistantDim_le
      _ = ((G.emptyBisectorGraph.vertexCoverNum.toNat * Nat.card W + L'.ncard : ℕ) : ℕ∞) := by
        rw [← (Set.toFinite (coronaLiftPair W U' L')).cast_ncard_eq, ncard_coronaLiftPair, hU'_nat]
  rw [coronaResidual_def, coronaResidual_def, hS'_nat]; omega

/-- For any connected graph `G`, any nonempty finite graph `H`, and any graph `H'` of order
`min α(Ĝ) (β(Ĝ) - β*(G) + 1) + 1`, `coronaResidual G H ≤ coronaResidual G H'`. -/
theorem coronaResidual_le_of_eq_threshold_succ [Finite V] [Finite W] [Nonempty W] [Finite W']
    {G : SimpleGraph V} (hG : G.Connected) (H : SimpleGraph W) {H' : SimpleGraph W'}
    (hH' : Nat.card W' = min G.emptyBisectorGraph.indepNum
      (G.emptyBisectorGraph.vertexCoverNum.toNat - betaStar G + 1) + 1) :
    coronaResidual G H ≤ coronaResidual G H' :=
  coronaResidual_le_of_gt_threshold hG H (by omega)

/-- If `H'` has order `min α(Ĝ) (β(Ĝ) - β*(G) + 1) + 1` and `Nat.card W' ≤ Nat.card W`, then
`coronaResidual G H = coronaResidual G H'`. -/
theorem coronaResidual_eq_of_ge_threshold_succ [Finite V] [Finite W] [Finite W']
    {G : SimpleGraph V} (hG : G.Connected) (H : SimpleGraph W) {H' : SimpleGraph W'}
    (hH' : Nat.card W' = min G.emptyBisectorGraph.indepNum
      (G.emptyBisectorGraph.vertexCoverNum.toNat - betaStar G + 1) + 1)
    (hle : Nat.card W' ≤ Nat.card W) :
    coronaResidual G H = coronaResidual G H' := by
  have : Nonempty W' := nonempty_of_one_le_card (by omega)
  have : Nonempty W := nonempty_of_one_le_card (by omega)
  exact le_antisymm
    (coronaResidual_le_of_gt_threshold hG H (by omega))
    (coronaResidual_le_of_gt_threshold hG H' (by omega))

end CoronaResidual

/-! ### 4. Threshold-Dependent Linearity Theorem -/

section ThresholdLinearity

universe u v

variable {V : Type u} {W : Type v}

/-- The canonical intercept `linearityIntercept G` ($k(G)$) of the eventual linear formula for
`(G.corona H).equidistantDim`. -/
noncomputable def linearityIntercept (G : SimpleGraph V) : ℕ :=
  coronaResidual G (⊥ : SimpleGraph
    (Fin (min G.emptyBisectorGraph.indepNum
      (G.emptyBisectorGraph.vertexCoverNum.toNat - betaStar G + 1) + 1)))

/-- Definitional expansion of `linearityIntercept`. -/
lemma linearityIntercept_def (G : SimpleGraph V) :
    linearityIntercept G = coronaResidual G (⊥ : SimpleGraph
      (Fin (min G.emptyBisectorGraph.indepNum
        (G.emptyBisectorGraph.vertexCoverNum.toNat - betaStar G + 1) + 1))) := rfl

/-- Sharp lower bound `α(Ĝ) + β*(G) ≤ linearityIntercept G` for any finite connected graph `G`. -/
theorem indepNum_add_betaStar_le_linearityIntercept [Finite V] {G : SimpleGraph V}
    (hG : G.Connected) :
    G.emptyBisectorGraph.indepNum + betaStar G ≤ linearityIntercept G := by
  let m₀ := min G.emptyBisectorGraph.indepNum
    (G.emptyBisectorGraph.vertexCoverNum.toNat - betaStar G + 1) + 1
  have hlb := toNat_improved_lower_bound hG (⊥ : SimpleGraph (Fin m₀))
  rw [Nat.card_fin] at hlb; rw [linearityIntercept_def, coronaResidual_def, Nat.card_fin]
  dsimp only [m₀] at hlb; omega

/-- Upper bound `linearityIntercept G ≤ Nat.card V` for any finite connected graph `G`. -/
theorem linearityIntercept_le_card [Finite V] {G : SimpleGraph V} (hG : G.Connected) :
    linearityIntercept G ≤ Nat.card V := by
  let m₀ := min G.emptyBisectorGraph.indepNum
    (G.emptyBisectorGraph.vertexCoverNum.toNat - betaStar G + 1) + 1
  have hub := toNat_equidistantDim_corona_le_upper_bound hG (⊥ : SimpleGraph (Fin m₀))
  rw [Nat.card_fin] at hub; rw [linearityIntercept_def, coronaResidual_def, Nat.card_fin]
  dsimp only [m₀] at hub; omega

/-- Above the threshold `min α(Ĝ) (β(Ĝ) - β*(G) + 1)`, `(G.corona H).equidistantDim` is given
by `β(Ĝ) * Nat.card W + linearityIntercept G`. -/
theorem equidistantDim_corona_eq_of_gt_threshold [Finite V] [Finite W] {G : SimpleGraph V}
    (hG : G.Connected) (H : SimpleGraph W)
    (hthresh : min G.emptyBisectorGraph.indepNum
      (G.emptyBisectorGraph.vertexCoverNum.toNat - betaStar G + 1) < Nat.card W) :
    (G.corona H).equidistantDim =
      G.emptyBisectorGraph.vertexCoverNum * (Nat.card W : ℕ∞) + (linearityIntercept G : ℕ∞) := by
  let m₀ := min G.emptyBisectorGraph.indepNum
    (G.emptyBisectorGraph.vertexCoverNum.toNat - betaStar G + 1) + 1
  have hres : coronaResidual G H = linearityIntercept G :=
    linearityIntercept_def G ▸ coronaResidual_eq_of_ge_threshold_succ hG H (Nat.card_fin m₀)
      (by rw [Nat.card_fin]; omega)
  have hnat := hres ▸ toNat_equidistantDim_corona_eq_add_coronaResidual hG H
  rw [← ENat.natCast_toNat (equidistantDim_ne_top_of_finite (G.corona H)),
    ← ENat.natCast_toNat vertexCoverNum_ne_top_of_finite, hnat]
  push_cast; rfl

/-- For every nonempty finite graph `H`, `(G.corona H).equidistantDim` is bounded above by
`β(Ĝ) * Nat.card W + linearityIntercept G`. -/
theorem equidistantDim_corona_le_of_le_threshold [Finite V] [Finite W] [Nonempty W]
    {G : SimpleGraph V} (hG : G.Connected) (H : SimpleGraph W) :
    (G.corona H).equidistantDim ≤
      G.emptyBisectorGraph.vertexCoverNum * (Nat.card W : ℕ∞) + (linearityIntercept G : ℕ∞) := by
  let m₀ := min G.emptyBisectorGraph.indepNum
    (G.emptyBisectorGraph.vertexCoverNum.toNat - betaStar G + 1) + 1
  have hres : coronaResidual G H ≤ linearityIntercept G :=
    linearityIntercept_def G ▸ coronaResidual_le_of_eq_threshold_succ hG H (Nat.card_fin m₀)
  have hnat := toNat_equidistantDim_corona_eq_add_coronaResidual hG H
  rw [← ENat.natCast_toNat (equidistantDim_ne_top_of_finite (G.corona H)),
    ← ENat.natCast_toNat vertexCoverNum_ne_top_of_finite]
  exact_mod_cast (by omega : (G.corona H).equidistantDim.toNat ≤
    G.emptyBisectorGraph.vertexCoverNum.toNat * Nat.card W + linearityIntercept G)

/-- **Threshold-dependent linearity of corona equidistant dimension** (in `ℕ∞`): for every finite
connected graph `G`, there exists `k : ℕ` with `α(Ĝ) + β*(G) ≤ k ≤ Nat.card V` such that
`(G.corona H).equidistantDim = β(Ĝ) * Nat.card W + k` above the threshold and
`(G.corona H).equidistantDim ≤ β(Ĝ) * Nat.card W + k` at or below the threshold. -/
theorem exists_linearity_intercept_corona [Finite V] {G : SimpleGraph V} (hG : G.Connected) :
    ∃ k : ℕ,
      G.emptyBisectorGraph.indepNum + betaStar G ≤ k ∧ k ≤ Nat.card V ∧
      (∀ {W : Type v} [Finite W] (H : SimpleGraph W),
        min G.emptyBisectorGraph.indepNum
          (G.emptyBisectorGraph.vertexCoverNum.toNat - betaStar G + 1) < Nat.card W →
        (G.corona H).equidistantDim =
          G.emptyBisectorGraph.vertexCoverNum * (Nat.card W : ℕ∞) + (k : ℕ∞)) ∧
      (∀ {W : Type v} [Finite W] [Nonempty W] (H : SimpleGraph W),
        Nat.card W ≤ min G.emptyBisectorGraph.indepNum
          (G.emptyBisectorGraph.vertexCoverNum.toNat - betaStar G + 1) →
        (G.corona H).equidistantDim ≤
          G.emptyBisectorGraph.vertexCoverNum * (Nat.card W : ℕ∞) + (k : ℕ∞)) :=
  ⟨linearityIntercept G, indepNum_add_betaStar_le_linearityIntercept hG,
    linearityIntercept_le_card hG,
    fun H hgt ↦ equidistantDim_corona_eq_of_gt_threshold hG H hgt,
    fun H _ ↦ equidistantDim_corona_le_of_le_threshold hG H⟩

/-- **Threshold-dependent linearity of corona equidistant dimension** (in `ℕ`): `ℕ`-valued
formulation of `exists_linearity_intercept_corona`. -/
theorem exists_toNat_linearity_intercept_corona [Finite V] {G : SimpleGraph V}
    (hG : G.Connected) :
    ∃ k : ℕ,
      G.emptyBisectorGraph.indepNum + betaStar G ≤ k ∧ k ≤ Nat.card V ∧
      (∀ {W : Type v} [Finite W] (H : SimpleGraph W),
        min G.emptyBisectorGraph.indepNum
          (G.emptyBisectorGraph.vertexCoverNum.toNat - betaStar G + 1) < Nat.card W →
        (G.corona H).equidistantDim.toNat =
          G.emptyBisectorGraph.vertexCoverNum.toNat * Nat.card W + k) ∧
      (∀ {W : Type v} [Finite W] [Nonempty W] (H : SimpleGraph W),
        Nat.card W ≤ min G.emptyBisectorGraph.indepNum
          (G.emptyBisectorGraph.vertexCoverNum.toNat - betaStar G + 1) →
        (G.corona H).equidistantDim.toNat ≤
          G.emptyBisectorGraph.vertexCoverNum.toNat * Nat.card W + k) := by
  refine ⟨linearityIntercept G, indepNum_add_betaStar_le_linearityIntercept hG,
    linearityIntercept_le_card hG, fun H hgt ↦ ?_, fun H _ ↦ ?_⟩
  · have h := congrArg ENat.toNat (equidistantDim_corona_eq_of_gt_threshold hG H hgt)
    rwa [← ENat.natCast_toNat vertexCoverNum_ne_top_of_finite, ← Nat.cast_mul, ← Nat.cast_add,
      ENat.toNat_natCast] at h
  · have h := equidistantDim_corona_le_of_le_threshold hG H
    rw [← ENat.natCast_toNat (equidistantDim_ne_top_of_finite (G.corona H)),
      ← ENat.natCast_toNat vertexCoverNum_ne_top_of_finite] at h
    exact_mod_cast h

end ThresholdLinearity

/-! ### 5. Shared Helpers for Concrete Examples -/

section ConcreteHelpers

variable {V W : Type*}

private lemma exists_optimal_vc_forwardEqualizedPair [Finite V] [Finite W] [Nonempty W]
    {G : SimpleGraph V} (hG : G.Connected) (H : SimpleGraph W) :
    ∃ U L : Set V,
      G.emptyBisectorGraph.IsVertexCover U ∧ G.emptyBisectorGraph.IsVertexCover L ∧
      IsForwardEqualizedPair G U L ∧
      (G.corona H).equidistantDim = ((U.ncard * Nat.card W + L.ncard : ℕ) : ℕ∞) ∧
      Nat.card V + (U ∩ L).ncard = U.ncard + L.ncard := by
  obtain ⟨S, hS_deq, hS_opt, hunif⟩ := exists_optimal_fiber_uniform_distanceEqualizerSet hG H
  let U : Set V := fiberSupport W (S : Set (V ⊕ (V × W)))
  let L : Set V := baseSlice W (S : Set (V ⊕ (V × W)))
  have hU := isVertexCover_fiberSupport_of_isDistanceEqualizerSet hG hS_deq
  have hL := isVertexCover_baseSlice_of_isDistanceEqualizerSet hG hS_deq
  have hSeq : (S : Set (V ⊕ (V × W))) = coronaLiftPair W U L :=
    eq_coronaLiftPair_of_fiber_uniform hunif
  have hfwd := (isDistanceEqualizerSet_coronaLiftPair_iff hG hU hL).mp (hSeq ▸ hS_deq)
  have hie := Set.ncard_union_add_ncard_inter U L (Set.toFinite U) (Set.toFinite L)
  rw [(isForwardEqualizedPair_iff.mp hfwd).1, Set.ncard_univ] at hie
  refine ⟨U, L, hU, hL, hfwd, ?_, hie⟩
  rw [← hS_opt, ← Set.ncard_coe_finset S, ncard_eq_of_fiber_uniform hunif]

private lemma equidistantDim_corona_le_of_finset_vc_pair [Finite V] [Finite W] [Nonempty W]
    {G : SimpleGraph V} (hG : G.Connected) (H : SimpleGraph W) {U L : Finset V}
    (hU : G.emptyBisectorGraph.IsVertexCover (U : Set V))
    (hL : G.emptyBisectorGraph.IsVertexCover (L : Set V))
    (hfwd : IsForwardEqualizedPair G (U : Set V) (L : Set V)) :
    (G.corona H).equidistantDim ≤ (U.card : ℕ∞) * (Nat.card W : ℕ∞) + (L.card : ℕ∞) := by
  have hdeq : (G.corona H).IsDistanceEqualizerSet (coronaLiftPair W (U : Set V) (L : Set V)) :=
    (isDistanceEqualizerSet_coronaLiftPair_iff hG hU hL).mpr hfwd
  calc (G.corona H).equidistantDim
      ≤ (coronaLiftPair W (U : Set V) (L : Set V)).encard := hdeq.equidistantDim_le
    _ = (U.card : ℕ∞) * (Nat.card W : ℕ∞) + (L.card : ℕ∞) := by
      rw [encard_coronaLiftPair, Set.encard_coe_eq_coe_finsetCard, Set.encard_coe_eq_coe_finsetCard]

private lemma dist_eq_of_step {n : ℕ} {G : SimpleGraph (Fin n)} (hG : G.Connected)
    (d : Fin n → Fin n → ℕ) (hself : ∀ u, d u u = 0)
    (htri : ∀ c x y, G.Adj x y → d x c ≤ d y c + 1)
    (hnext : ∀ u v, u ≠ v → ∃ w, G.Adj u w ∧ d w v + 1 = d u v) (u v : Fin n) :
    G.dist u v = d u v := by
  have hle_walk : ∀ {a b : Fin n} (p : G.Walk a b), d a b ≤ p.length := by
    intro a b p; induction p with
    | nil => simp [hself]
    | @cons x y z hxy _ ih => have := htri z x y hxy; rw [Walk.length_cons]; omega
  have hup : ∀ k a b, d a b = k → G.dist a b ≤ k := by
    intro k; induction k with
    | zero =>
      intro a b hk; by_contra hne
      obtain ⟨w, _, hw⟩ := hnext a b (fun h ↦ hne (by simp [h])); omega
    | succ k ih =>
      intro a b hk
      by_cases hab : a = b
      · subst hab; simp
      · obtain ⟨w, haw, hw⟩ := hnext a b hab
        have h1 := dist_eq_one_iff_adj.mpr haw
        have h2 := ih w b (by omega)
        have h3 := hG.dist_triangle (u := a) (v := w) (w := b)
        omega
  obtain ⟨p, hp⟩ := hG.exists_walk_length_eq_dist u v
  exact le_antisymm (hup (d u v) u v rfl) (hp ▸ hle_walk p)

private lemma emptyBisectorGraph_adj_iff_forall_ne {n : ℕ} {G : SimpleGraph (Fin n)}
    (hG : G.Connected) {d : Fin n → Fin n → ℕ} (hd : ∀ u v, G.dist u v = d u v) (u v : Fin n) :
    G.emptyBisectorGraph.Adj u v ↔ u ≠ v ∧ ∀ w : Fin n, d w u ≠ d w v := by
  rw [emptyBisectorGraph_adj, Set.eq_empty_iff_forall_notMem]
  exact and_congr_right fun _ ↦ forall_congr' fun w ↦ by
    rw [hG.mem_bisector_iff_dist, hd, hd]

end ConcreteHelpers

/-! ### 6. Six-Vertex Example (`fishGraph`) -/

section FishGraph

variable {W : Type*}

/-- The 6-vertex "fish" graph (vertices `1..6` shifted to `0..5`) formed by triangles `{0, 1, 2}`,
`{0, 1, 3}`, and `{2, 4, 5}`, i.e. edges `{0-1, 0-2, 0-3, 1-2, 1-3, 2-4, 2-5, 4-5}`. -/
def fishGraph : SimpleGraph (Fin 6) where
  Adj u v :=
    (min u v = 0 ∧ (max u v = 1 ∨ max u v = 2 ∨ max u v = 3)) ∨
    (min u v = 1 ∧ (max u v = 2 ∨ max u v = 3)) ∨
    (min u v = 2 ∧ (max u v = 4 ∨ max u v = 5)) ∨ (min u v = 4 ∧ max u v = 5)
  symm := ⟨fun _ _ h ↦ by simpa [min_comm, max_comm] using h⟩
  loopless := ⟨fun u h ↦ by fin_cases u <;> simp at h⟩

/-- Adjacency characterization of `fishGraph`. -/
lemma fishGraph_adj (u v : Fin 6) :
    fishGraph.Adj u v ↔
      (min u v = 0 ∧ (max u v = 1 ∨ max u v = 2 ∨ max u v = 3)) ∨
      (min u v = 1 ∧ (max u v = 2 ∨ max u v = 3)) ∨
      (min u v = 2 ∧ (max u v = 4 ∨ max u v = 5)) ∨ (min u v = 4 ∧ max u v = 5) := Iff.rfl

/-- Adjacency in `fishGraph` is decidable. -/
instance instDecidableRelFishGraphAdj : DecidableRel fishGraph.Adj := fun u v ↦
  decidable_of_iff' _ (fishGraph_adj u v)

/-- `fishGraph` is connected. -/
theorem connected_fishGraph : fishGraph.Connected := by
  have hr : ∀ v : Fin 6, fishGraph.Reachable 2 v := fun v ↦ by
    fin_cases v <;> first
      | exact Reachable.refl 2 | exact Adj.reachable (by decide)
      | exact (Adj.reachable (by decide : fishGraph.Adj 2 0)).trans (Adj.reachable (by decide))
  exact ⟨fun u v ↦ (hr u).symm.trans (hr v)⟩

private def fishDist (u v : Fin 6) : ℕ :=
  if u = v then 0 else if fishGraph.Adj u v then 1
  else if (u = 3 ∧ (v = 4 ∨ v = 5)) ∨ (v = 3 ∧ (u = 4 ∨ u = 5)) then 3 else 2

private lemma dist_fishGraph (u v : Fin 6) : fishGraph.dist u v = fishDist u v :=
  dist_eq_of_step connected_fishGraph fishDist (fun x ↦ by simp [fishDist])
    (fun c ↦ by fin_cases c <;> decide) (fun a b ↦ by fin_cases a <;> fin_cases b <;> decide) u v

/-- The empty bisector graph of `fishGraph` has edges `3-4` and `3-5` (`4-5` and `4-6` in
1-indexed vertex numbering). -/
theorem emptyBisectorGraph_fishGraph_adj (u v : Fin 6) :
    fishGraph.emptyBisectorGraph.Adj u v ↔ min u v = 3 ∧ (max u v = 4 ∨ max u v = 5) := by
  rw [emptyBisectorGraph_adj_iff_forall_ne connected_fishGraph dist_fishGraph]
  fin_cases u <;> fin_cases v <;> decide

private instance instDecidableRelEmptyBisectorFish :
    DecidableRel fishGraph.emptyBisectorGraph.Adj :=
  fun u v ↦ decidable_of_iff' _ (emptyBisectorGraph_fishGraph_adj u v)

/-- The empty bisector graph of `fishGraph` has vertex cover number `1`. -/
theorem vertexCoverNum_emptyBisectorGraph_fishGraph :
    fishGraph.emptyBisectorGraph.vertexCoverNum = 1 := by
  refine le_antisymm ?_ (le_iInf₂ fun C hC ↦ ?_)
  · have hvc : fishGraph.emptyBisectorGraph.IsVertexCover ({3} : Set (Fin 6)) :=
      fun u v hadj ↦ by revert u v hadj; decide
    exact hvc.vertexCoverNum_le.trans_eq (Set.encard_singleton 3)
  · rcases hC (by decide : fishGraph.emptyBisectorGraph.Adj 3 4) with h3 | h4
    · exact Set.encard_singleton (3 : Fin 6) ▸
        Set.encard_le_encard (Set.singleton_subset_iff.mpr h3)
    · exact Set.encard_singleton (4 : Fin 6) ▸
        Set.encard_le_encard (Set.singleton_subset_iff.mpr h4)

/-- The empty bisector graph of `fishGraph` has independence number `5`. -/
theorem indepNum_emptyBisectorGraph_fishGraph :
    fishGraph.emptyBisectorGraph.indepNum = 5 := by
  have hgallai := toNat_vertexCoverNum_add_indepNum_eq_card fishGraph.emptyBisectorGraph
  rw [vertexCoverNum_emptyBisectorGraph_fishGraph, Nat.card_fin] at hgallai
  dsimp at hgallai; omega

/-- The forward-equalized intersection parameter `betaStar fishGraph` equals `0` (witnessed by the
disjoint forward-equalized pair `({2, 3}, {0, 1, 4, 5})`). -/
theorem betaStar_fishGraph : betaStar fishGraph = 0 := by
  let U₂ : Finset (Fin 6) := {2, 3}
  let L₂ : Finset (Fin 6) := {0, 1, 4, 5}
  have hU₂ : fishGraph.emptyBisectorGraph.IsVertexCover (U₂ : Set (Fin 6)) :=
    fun u v h ↦ by revert u v h; decide
  have hL₂ : fishGraph.emptyBisectorGraph.IsVertexCover (L₂ : Set (Fin 6)) :=
    fun u v h ↦ by revert u v h; decide
  have hfwd : IsForwardEqualizedPair fishGraph (U₂ : Set (Fin 6)) (L₂ : Set (Fin 6)) := by
    refine (Connected.isForwardEqualizedPair_iff_dist connected_fishGraph _ _).mpr
      ⟨by ext x; fin_cases x <;> decide, fun u v hu hv ↦ ?_⟩
    have hwit : ∀ a ∈ U₂, ∀ b ∈ L₂, ∃ w : Fin 6, fishDist w a = fishDist w b + 1 := by decide
    obtain ⟨w, hw⟩ := hwit u hu.1 v hv.1
    exact ⟨w, by rw [dist_fishGraph, dist_fishGraph, hw]⟩
  have hinter : (U₂ : Set (Fin 6)) ∩ (L₂ : Set (Fin 6)) = ∅ := by ext x; fin_cases x <;> decide
  have hle := betaStar_le_ncard_inter hU₂ hL₂ hfwd
  rw [hinter, Set.ncard_empty] at hle; exact Nat.eq_zero_of_le_zero hle

/-- Exact piecewise formula for `(fishGraph.corona H).equidistantDim`: `6` when `Nat.card W = 1`,
and `Nat.card W + 6` whenever `Nat.card W ≥ 2`. -/
theorem equidistantDim_fishGraph_corona [Finite W] [Nonempty W] (H : SimpleGraph W) :
    (fishGraph.corona H).equidistantDim =
      if Nat.card W = 1 then 6 else (Nat.card W : ℕ∞) + 6 := by
  split_ifs with hw1
  · have heq := (equidistantDim_corona_eq_card_iff connected_fishGraph (H := H)).mpr
      (Or.inr ⟨hw1, betaStar_fishGraph⟩)
    rwa [Nat.card_fin] at heq
  · have hm2 : 2 ≤ Nat.card W := by have := Nat.card_pos (α := W); omega
    refine le_antisymm ?_ ?_
    · have hub := equidistantDim_corona_le_upper_bound connected_fishGraph H
      rwa [vertexCoverNum_emptyBisectorGraph_fishGraph, one_mul, Nat.card_fin] at hub
    · obtain ⟨U, L, hU, _, hfwd, hdim, hie⟩ :=
        exists_optimal_vc_forwardEqualizedPair connected_fishGraph H
      rw [Nat.card_fin] at hie
      have hUL : U ∪ L = Set.univ := (isForwardEqualizedPair_iff.mp hfwd).1
      have hU_ge : 1 ≤ U.ncard := by
        have h := vc_toNat_le_ncard hU
        rwa [vertexCoverNum_emptyBisectorGraph_fishGraph] at h
      have hcard_ge : Nat.card W + 6 ≤ U.ncard * Nat.card W + L.ncard := by
        by_cases hU2 : 2 ≤ U.ncard
        · have hsplit : U.ncard * (Nat.card W - 1) + U.ncard = U.ncard * Nat.card W := by
            conv_rhs => rw [show Nat.card W = (Nat.card W - 1) + 1 by omega, mul_add, mul_one]
          have := Nat.mul_le_mul_right (Nat.card W - 1) hU2; omega
        · have hU1 : U.ncard = 1 := by omega
          have h3U : (3 : Fin 6) ∈ U := by
            by_contra h3not
            have h4 : (4 : Fin 6) ∈ U := (hU (by decide)).resolve_left h3not
            have h5 : (5 : Fin 6) ∈ U := (hU (by decide)).resolve_left h3not
            have hsub : ({4, 5} : Set (Fin 6)) ⊆ U := by
              intro x hx; rcases hx with rfl | rfl <;> assumption
            have h2le : 2 ≤ U.ncard :=
              (Set.ncard_pair (by decide : (4 : Fin 6) ≠ 5)).symm ▸
                Set.ncard_le_ncard hsub (Set.toFinite U)
            omega
          have hUeq : U = {3} := (Set.ncard_eq_one.mp hU1).elim fun a ha ↦ by
            have : (3 : Fin 6) = a := by simpa [ha] using h3U
            rw [ha, this]
          have h3L : (3 : Fin 6) ∈ L := by
            by_contra h3notL
            have h2L : (2 : Fin 6) ∈ L := by
              have : (2 : Fin 6) ∈ U ∪ L := hUL.symm ▸ Set.mem_univ 2
              simpa [hUeq] using this
            obtain ⟨w, hw⟩ :=
              ((Connected.isForwardEqualizedPair_iff_dist connected_fishGraph U L).mp hfwd).2
                ⟨h3U, h3notL⟩ ⟨h2L, by simp [hUeq]⟩
            rw [dist_fishGraph, dist_fishGraph] at hw; revert hw; fin_cases w <;> decide
          have hLunv : L = Set.univ := by
            rw [← hUL, hUeq, Set.singleton_union, Set.insert_eq_of_mem h3L]
          rw [hU1, one_mul, hLunv, Set.ncard_univ, Nat.card_fin]
      rw [hdim]; exact_mod_cast hcard_ge

/-- Value at `n(H) = 1`: `(fishGraph.corona (⊥ : SimpleGraph (Fin 1))).equidistantDim = 6`. -/
theorem equidistantDim_fishGraph_corona_fin_one :
    (fishGraph.corona (⊥ : SimpleGraph (Fin 1))).equidistantDim = 6 := by
  simp [equidistantDim_fishGraph_corona]

/-- Value at `n(H) = 2`: `(fishGraph.corona (⊥ : SimpleGraph (Fin 2))).equidistantDim = 8`. -/
theorem equidistantDim_fishGraph_corona_fin_two :
    (fishGraph.corona (⊥ : SimpleGraph (Fin 2))).equidistantDim = 8 := by
  rw [equidistantDim_fishGraph_corona]; norm_num

/-- Value at `n(H) = 3`: `(fishGraph.corona (⊥ : SimpleGraph (Fin 3))).equidistantDim = 9`. -/
theorem equidistantDim_fishGraph_corona_fin_three :
    (fishGraph.corona (⊥ : SimpleGraph (Fin 3))).equidistantDim = 9 := by
  rw [equidistantDim_fishGraph_corona]; norm_num

end FishGraph

/-! ### 7. Eight-Vertex Non-Linearity Example (`nonlinGraph`) -/

section NonlinGraph

variable {W : Type*}

/-- The 8-vertex graph (vertices `1..8` shifted to `0..7`) consisting of the triangle `{0, 1, 2}`
together with pendant edges `0-3`, `1-4`, `1-5`, `2-6`, `2-7`. -/
def nonlinGraph : SimpleGraph (Fin 8) where
  Adj u v :=
    (min u v = 0 ∧ (max u v = 1 ∨ max u v = 2 ∨ max u v = 3)) ∨
    (min u v = 1 ∧ (max u v = 2 ∨ max u v = 4 ∨ max u v = 5)) ∨
    (min u v = 2 ∧ (max u v = 6 ∨ max u v = 7))
  symm := ⟨fun _ _ h ↦ by simpa [min_comm, max_comm] using h⟩
  loopless := ⟨fun u h ↦ by fin_cases u <;> simp at h⟩

/-- Adjacency characterization of `nonlinGraph`. -/
lemma nonlinGraph_adj (u v : Fin 8) :
    nonlinGraph.Adj u v ↔
      (min u v = 0 ∧ (max u v = 1 ∨ max u v = 2 ∨ max u v = 3)) ∨
      (min u v = 1 ∧ (max u v = 2 ∨ max u v = 4 ∨ max u v = 5)) ∨
      (min u v = 2 ∧ (max u v = 6 ∨ max u v = 7)) := Iff.rfl

/-- Adjacency in `nonlinGraph` is decidable. -/
instance instDecidableRelNonlinGraphAdj : DecidableRel nonlinGraph.Adj := fun u v ↦
  decidable_of_iff' _ (nonlinGraph_adj u v)

private def nonlinRoot (u : Fin 8) : Fin 8 := ![0, 1, 2, 0, 1, 1, 2, 2] u

private def nonlinDepth (u : Fin 8) : ℕ := if u.val < 3 then 0 else 1

/-- `nonlinGraph` is connected. -/
theorem connected_nonlinGraph : nonlinGraph.Connected := by
  have hr0 : ∀ v : Fin 8, nonlinGraph.Reachable 0 v := fun v ↦ by
    fin_cases v <;> first
      | exact Reachable.refl 0 | exact Adj.reachable (by decide)
      | exact (Adj.reachable (by decide : nonlinGraph.Adj 0 1)).trans (Adj.reachable (by decide))
      | exact (Adj.reachable (by decide : nonlinGraph.Adj 0 2)).trans (Adj.reachable (by decide))
  exact ⟨fun u v ↦ (hr0 u).symm.trans (hr0 v)⟩

private def nonlinDist (u v : Fin 8) : ℕ :=
  if u = v then 0 else if nonlinRoot u = nonlinRoot v then nonlinDepth u + nonlinDepth v
  else nonlinDepth u + 1 + nonlinDepth v

private lemma dist_nonlinGraph (u v : Fin 8) : nonlinGraph.dist u v = nonlinDist u v :=
  dist_eq_of_step connected_nonlinGraph nonlinDist (fun x ↦ by simp [nonlinDist])
    (fun c ↦ by fin_cases c <;> decide) (fun a b ↦ by fin_cases a <;> fin_cases b <;> decide) u v

/-- The empty bisector graph of `nonlinGraph` consists solely of the five pendant edges
`{0-3, 1-4, 1-5, 2-6, 2-7}` (`K_{1,1} ⊔ K_{1,2} ⊔ K_{1,2}`). -/
theorem emptyBisectorGraph_nonlinGraph_adj (u v : Fin 8) :
    nonlinGraph.emptyBisectorGraph.Adj u v ↔
      (min u v = 0 ∧ max u v = 3) ∨
      (min u v = 1 ∧ (max u v = 4 ∨ max u v = 5)) ∨
      (min u v = 2 ∧ (max u v = 6 ∨ max u v = 7)) := by
  rw [emptyBisectorGraph_adj_iff_forall_ne connected_nonlinGraph dist_nonlinGraph]
  fin_cases u <;> fin_cases v <;> decide

private instance instDecidableRelEmptyBisectorNonlin :
    DecidableRel nonlinGraph.emptyBisectorGraph.Adj :=
  fun u v ↦ decidable_of_iff' _ (emptyBisectorGraph_nonlinGraph_adj u v)

private lemma finset_card_le_ncard {s : Finset (Fin 8)} {U : Set (Fin 8)}
    (hsub : ∀ x ∈ s, x ∈ U) : s.card ≤ U.ncard := by
  rw [← Set.ncard_coe_finset s]
  exact Set.ncard_le_ncard (fun x hx ↦ hsub x hx) (Set.toFinite U)

/-- The empty bisector graph of `nonlinGraph` has vertex cover number `3`. -/
theorem vertexCoverNum_emptyBisectorGraph_nonlinGraph :
    nonlinGraph.emptyBisectorGraph.vertexCoverNum = 3 := by
  refine le_antisymm ?_ (le_iInf₂ fun C hC ↦ ?_)
  · let F₀ : Finset (Fin 8) := {0, 1, 2}
    have hvc : nonlinGraph.emptyBisectorGraph.IsVertexCover (F₀ : Set (Fin 8)) :=
      fun u v hadj ↦ by revert u v hadj; decide
    exact hvc.vertexCoverNum_le.trans_eq ((Set.encard_coe_eq_coe_finsetCard F₀).trans (by decide))
  · obtain ⟨a, haC, ha⟩ : ∃ a ∈ C, a = 0 ∨ a = 3 :=
      (hC (by decide)).elim (fun h ↦ ⟨0, h, Or.inl rfl⟩) (fun h ↦ ⟨3, h, Or.inr rfl⟩)
    obtain ⟨b, hbC, hb⟩ : ∃ b ∈ C, b = 1 ∨ b = 4 :=
      (hC (by decide)).elim (fun h ↦ ⟨1, h, Or.inl rfl⟩) (fun h ↦ ⟨4, h, Or.inr rfl⟩)
    obtain ⟨c, hcC, hc⟩ : ∃ c ∈ C, c = 2 ∨ c = 6 :=
      (hC (by decide)).elim (fun h ↦ ⟨2, h, Or.inl rfl⟩) (fun h ↦ ⟨6, h, Or.inr rfl⟩)
    have hle := finset_card_le_ncard (s := {a, b, c}) (U := C) (by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> assumption)
    have h3 : ({a, b, c} : Finset (Fin 8)).card = 3 := by
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> rcases hc with rfl | rfl <;> decide
    rw [← (Set.toFinite C).cast_ncard_eq]; exact_mod_cast (h3 ▸ hle)

/-- The empty bisector graph of `nonlinGraph` has independence number `5`. -/
theorem indepNum_emptyBisectorGraph_nonlinGraph :
    nonlinGraph.emptyBisectorGraph.indepNum = 5 := by
  have hgallai := toNat_vertexCoverNum_add_indepNum_eq_card nonlinGraph.emptyBisectorGraph
  rw [vertexCoverNum_emptyBisectorGraph_nonlinGraph, Nat.card_fin] at hgallai
  dsimp at hgallai; omega

private lemma nonlinGraph_vc_pair_four :
    let U₃ : Finset (Fin 8) := {2, 3, 4, 5}; let L₃ : Finset (Fin 8) := {0, 1, 6, 7}
    nonlinGraph.emptyBisectorGraph.IsVertexCover (U₃ : Set (Fin 8)) ∧
      nonlinGraph.emptyBisectorGraph.IsVertexCover (L₃ : Set (Fin 8)) ∧
      IsForwardEqualizedPair nonlinGraph (U₃ : Set (Fin 8)) (L₃ : Set (Fin 8)) ∧
      (U₃ : Set (Fin 8)) ∩ (L₃ : Set (Fin 8)) = ∅ := by
  intro U₃ L₃
  refine ⟨fun u v h ↦ by revert u v h; decide, fun u v h ↦ by revert u v h; decide, ?_,
    by ext x; fin_cases x <;> decide⟩
  refine (Connected.isForwardEqualizedPair_iff_dist connected_nonlinGraph _ _).mpr
    ⟨by ext x; fin_cases x <;> decide, fun u v hu hv ↦ ?_⟩
  have hwit : ∀ a ∈ U₃, ∀ b ∈ L₃, ∃ w : Fin 8, nonlinDist w a = nonlinDist w b + 1 := by decide
  obtain ⟨w, hw⟩ := hwit u hu.1 v hv.1
  exact ⟨w, by rw [dist_nonlinGraph, dist_nonlinGraph, hw]⟩

private lemma nonlinGraph_vc_pair_three :
    let U₂ : Finset (Fin 8) := {1, 2, 3}; let L₂ : Finset (Fin 8) := {0, 1, 2, 4, 5, 6, 7}
    nonlinGraph.emptyBisectorGraph.IsVertexCover (U₂ : Set (Fin 8)) ∧
      nonlinGraph.emptyBisectorGraph.IsVertexCover (L₂ : Set (Fin 8)) ∧
      IsForwardEqualizedPair nonlinGraph (U₂ : Set (Fin 8)) (L₂ : Set (Fin 8)) := by
  intro U₂ L₂
  refine ⟨fun u v h ↦ by revert u v h; decide, fun u v h ↦ by revert u v h; decide, ?_⟩
  refine (Connected.isForwardEqualizedPair_iff_dist connected_nonlinGraph _ _).mpr
    ⟨by ext x; fin_cases x <;> decide, fun u v hu hv ↦ ?_⟩
  have hwit : ∀ a ∈ U₂ \ L₂, ∀ b ∈ L₂ \ U₂,
      ∃ w : Fin 8, nonlinDist w a = nonlinDist w b + 1 := by decide
  obtain ⟨w, hw⟩ := hwit u (Finset.mem_sdiff.mpr hu) v (Finset.mem_sdiff.mpr hv)
  exact ⟨w, by rw [dist_nonlinGraph, dist_nonlinGraph, hw]⟩

/-- The forward-equalized intersection parameter `betaStar nonlinGraph` equals `0` (witnessed by
the disjoint forward-equalized pair `({2, 3, 4, 5}, {0, 1, 6, 7})`). -/
theorem betaStar_nonlinGraph : betaStar nonlinGraph = 0 := by
  obtain ⟨hU₃, hL₃, hfwd, hinter⟩ := nonlinGraph_vc_pair_four
  have hle := betaStar_le_ncard_inter hU₃ hL₃ hfwd
  rw [hinter, Set.ncard_empty] at hle; exact Nat.eq_zero_of_le_zero hle

private lemma not_four_mem_of_ncard_three {U : Set (Fin 8)} (hU3 : U.ncard = 3)
    (a b c d : Fin 8) (hs : ({a, b, c, d} : Finset (Fin 8)).card = 4)
    (ha : a ∈ U) (hb : b ∈ U) (hc : c ∈ U) (hd : d ∈ U) : False := by
  have := finset_card_le_ncard (s := {a, b, c, d}) (U := U) (by
    intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> assumption)
  omega

private lemma seven_le_ncard_of_vc_ncard_eq_three {U L : Set (Fin 8)}
    (hU : nonlinGraph.emptyBisectorGraph.IsVertexCover U)
    (hfwd : IsForwardEqualizedPair nonlinGraph U L) (hU3 : U.ncard = 3) : 7 ≤ L.ncard := by
  obtain ⟨a, haU, ha⟩ : ∃ a ∈ U, a = 0 ∨ a = 3 :=
    (hU (by decide : nonlinGraph.emptyBisectorGraph.Adj 0 3)).elim
      (fun h ↦ ⟨0, h, Or.inl rfl⟩) (fun h ↦ ⟨3, h, Or.inr rfl⟩)
  have h1U : (1 : Fin 8) ∈ U := by
    by_contra h1not
    obtain ⟨c, hcU, hc⟩ : ∃ c ∈ U, c = 2 ∨ c = 6 :=
      (hU (by decide : nonlinGraph.emptyBisectorGraph.Adj 2 6)).elim
        (fun h ↦ ⟨2, h, Or.inl rfl⟩) (fun h ↦ ⟨6, h, Or.inr rfl⟩)
    exact not_four_mem_of_ncard_three hU3 a 4 5 c
      (by rcases ha with rfl | rfl <;> rcases hc with rfl | rfl <;> decide)
      haU ((hU (by decide)).resolve_left h1not) ((hU (by decide)).resolve_left h1not) hcU
  have h2U : (2 : Fin 8) ∈ U := by
    by_contra h2not
    exact not_four_mem_of_ncard_three hU3 a 1 6 7 (by rcases ha with rfl | rfl <;> decide)
      haU h1U ((hU (by decide)).resolve_left h2not) ((hU (by decide)).resolve_left h2not)
  have h4notU : (4 : Fin 8) ∉ U := fun h4 ↦
    not_four_mem_of_ncard_three hU3 a 1 2 4 (by rcases ha with rfl | rfl <;> decide) haU h1U h2U h4
  have h6notU : (6 : Fin 8) ∉ U := fun h6 ↦
    not_four_mem_of_ncard_three hU3 a 1 2 6 (by rcases ha with rfl | rfl <;> decide) haU h1U h2U h6
  obtain ⟨hUL, hdist⟩ :=
    (Connected.isForwardEqualizedPair_iff_dist connected_nonlinGraph U L).mp hfwd
  have h4L := ((Set.mem_union _ _ _).mp (hUL.symm ▸ Set.mem_univ 4)).resolve_left h4notU
  have h6L := ((Set.mem_union _ _ _).mp (hUL.symm ▸ Set.mem_univ 6)).resolve_left h6notU
  have h1L : (1 : Fin 8) ∈ L := by
    by_contra h1notL; obtain ⟨w, hw⟩ := hdist ⟨h1U, h1notL⟩ ⟨h6L, h6notU⟩
    rw [dist_nonlinGraph, dist_nonlinGraph] at hw; revert hw; fin_cases w <;> decide
  have h2L : (2 : Fin 8) ∈ L := by
    by_contra h2notL; obtain ⟨w, hw⟩ := hdist ⟨h2U, h2notL⟩ ⟨h4L, h4notU⟩
    rw [dist_nonlinGraph, dist_nonlinGraph] at hw; revert hw; fin_cases w <;> decide
  have h2inter : 2 ≤ (U ∩ L).ncard := finset_card_le_ncard (s := {1, 2}) (U := U ∩ L) (by
    intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    exact hx.elim (fun h ↦ h ▸ ⟨h1U, h1L⟩) (fun h ↦ h ▸ ⟨h2U, h2L⟩))
  have hie := Set.ncard_union_add_ncard_inter U L (Set.toFinite U) (Set.toFinite L)
  rw [hUL, Set.ncard_univ, Nat.card_fin, hU3] at hie; omega

/-- Exact piecewise formula for `(nonlinGraph.corona H).equidistantDim`:
`4 * Nat.card W + 4` when `Nat.card W ≤ 2`, and `3 * Nat.card W + 7` when `Nat.card W > 2`. -/
theorem equidistantDim_nonlinGraph_corona [Finite W] [Nonempty W] (H : SimpleGraph W) :
    (nonlinGraph.corona H).equidistantDim =
      if Nat.card W ≤ 2 then 4 * (Nat.card W : ℕ∞) + 4 else 3 * (Nat.card W : ℕ∞) + 7 := by
  obtain ⟨hU₃, hL₃, hfwd₃, -⟩ := nonlinGraph_vc_pair_four
  have hub4 := equidistantDim_corona_le_of_finset_vc_pair connected_nonlinGraph H hU₃ hL₃ hfwd₃
  obtain ⟨hU₂, hL₂, hfwd₂⟩ := nonlinGraph_vc_pair_three
  have hub3 := equidistantDim_corona_le_of_finset_vc_pair connected_nonlinGraph H hU₂ hL₂ hfwd₂
  obtain ⟨U, L, hU, hL, hfwd, hdim, hie⟩ :=
    exists_optimal_vc_forwardEqualizedPair connected_nonlinGraph H
  rw [Nat.card_fin] at hie
  have hU_ge3 : 3 ≤ U.ncard := by
    simpa [vertexCoverNum_emptyBisectorGraph_nonlinGraph] using vc_toNat_le_ncard hU
  have hL_ge3 : 3 ≤ L.ncard := by
    simpa [vertexCoverNum_emptyBisectorGraph_nonlinGraph] using vc_toNat_le_ncard hL
  have hlb : min (4 * Nat.card W + 4) (3 * Nat.card W + 7) ≤ U.ncard * Nat.card W + L.ncard := by
    have hm1 : 1 ≤ Nat.card W := Nat.card_pos
    by_cases hU3 : U.ncard = 3
    · have := seven_le_ncard_of_vc_ncard_eq_three hU hfwd hU3
      rw [hU3]; exact (min_le_right _ _).trans (by omega)
    · by_cases hU4 : U.ncard = 4
      · rw [hU4]; exact (min_le_left _ _).trans (by omega)
      · have := Nat.mul_le_mul_right (Nat.card W) (by omega : 5 ≤ U.ncard)
        exact (le_or_gt (Nat.card W) 2).elim (fun _ ↦ (min_le_left _ _).trans (by omega))
          (fun _ ↦ (min_le_right _ _).trans (by omega))
  split_ifs with hm2
  · refine le_antisymm hub4 (hdim ▸ ?_)
    exact_mod_cast (min_eq_left (by omega)).symm.trans_le hlb
  · refine le_antisymm hub3 (hdim ▸ ?_)
    exact_mod_cast (min_eq_right (by omega)).symm.trans_le hlb

/-- Value at `n(H) = 1`: `(nonlinGraph.corona (⊥ : SimpleGraph (Fin 1))).equidistantDim = 8`. -/
theorem equidistantDim_nonlinGraph_corona_fin_one :
    (nonlinGraph.corona (⊥ : SimpleGraph (Fin 1))).equidistantDim = 8 := by
  rw [equidistantDim_nonlinGraph_corona]; norm_num

/-- Value at `n(H) = 2`: `(nonlinGraph.corona (⊥ : SimpleGraph (Fin 2))).equidistantDim = 12`. -/
theorem equidistantDim_nonlinGraph_corona_fin_two :
    (nonlinGraph.corona (⊥ : SimpleGraph (Fin 2))).equidistantDim = 12 := by
  rw [equidistantDim_nonlinGraph_corona]; norm_num

/-- Value at `n(H) = 3`: `(nonlinGraph.corona (⊥ : SimpleGraph (Fin 3))).equidistantDim = 16`. -/
theorem equidistantDim_nonlinGraph_corona_fin_three :
    (nonlinGraph.corona (⊥ : SimpleGraph (Fin 3))).equidistantDim = 16 := by
  rw [equidistantDim_nonlinGraph_corona]; norm_num

/-- Value at `n(H) = 4`: `(nonlinGraph.corona (⊥ : SimpleGraph (Fin 4))).equidistantDim = 19`. -/
theorem equidistantDim_nonlinGraph_corona_fin_four :
    (nonlinGraph.corona (⊥ : SimpleGraph (Fin 4))).equidistantDim = 19 := by
  rw [equidistantDim_nonlinGraph_corona]; norm_num

end NonlinGraph

/-! ### 8. Counterexample to Literal `\beta^*(\widehat{G})` Misprint in `\label{linearity_nh}` -/

section LiteralLinearityCounterexample

/-- The 6-vertex connected graph formed by two triangles `{0, 1, 2}` and `{3, 4, 5}` joined
by the bridge edge `{0, 3}`. -/
def twoTrianglesBridgeGraph : SimpleGraph (Fin 6) where
  Adj u v :=
    (min u v = 0 ∧ (max u v = 1 ∨ max u v = 2 ∨ max u v = 3)) ∨
    (min u v = 1 ∧ max u v = 2) ∨
    (min u v = 3 ∧ (max u v = 4 ∨ max u v = 5)) ∨
    (min u v = 4 ∧ max u v = 5)
  symm := ⟨fun _ _ h ↦ by simpa [min_comm, max_comm] using h⟩
  loopless := ⟨fun u h ↦ by fin_cases u <;> simp at h⟩

private lemma twoTrianglesBridgeGraph_adj (u v : Fin 6) :
    twoTrianglesBridgeGraph.Adj u v ↔
      (min u v = 0 ∧ (max u v = 1 ∨ max u v = 2 ∨ max u v = 3)) ∨
      (min u v = 1 ∧ max u v = 2) ∨
      (min u v = 3 ∧ (max u v = 4 ∨ max u v = 5)) ∨
      (min u v = 4 ∧ max u v = 5) := Iff.rfl

private instance instDecidableRelTwoTrianglesBridgeGraphAdj :
    DecidableRel twoTrianglesBridgeGraph.Adj := fun u v ↦
  decidable_of_iff' _ (twoTrianglesBridgeGraph_adj u v)

private lemma connected_twoTrianglesBridgeGraph : twoTrianglesBridgeGraph.Connected := by
  have hr0 : ∀ v : Fin 6, twoTrianglesBridgeGraph.Reachable 0 v := fun v ↦ by
    fin_cases v <;> first
      | exact Reachable.refl 0
      | exact Adj.reachable (by decide)
      | exact (Adj.reachable (by decide : twoTrianglesBridgeGraph.Adj 0 3)).trans
          (Adj.reachable (by decide))
  exact ⟨fun u v ↦ (hr0 u).symm.trans (hr0 v)⟩

private def twoTrianglesBridgeDist (u v : Fin 6) : ℕ :=
  if u = v then 0 else if twoTrianglesBridgeGraph.Adj u v then 1
  else if (u = 0 ∧ (v = 4 ∨ v = 5)) ∨ (v = 0 ∧ (u = 4 ∨ u = 5)) ∨
      (u = 3 ∧ (v = 1 ∨ v = 2)) ∨ (v = 3 ∧ (u = 1 ∨ u = 2)) then 2 else 3

private lemma dist_twoTrianglesBridgeGraph (u v : Fin 6) :
    twoTrianglesBridgeGraph.dist u v = twoTrianglesBridgeDist u v :=
  dist_eq_of_step connected_twoTrianglesBridgeGraph twoTrianglesBridgeDist
    (fun x ↦ by simp [twoTrianglesBridgeDist])
    (fun c ↦ by fin_cases c <;> decide) (fun a b ↦ by fin_cases a <;> fin_cases b <;> decide) u v

private lemma emptyBisectorGraph_twoTrianglesBridgeGraph_adj (u v : Fin 6) :
    twoTrianglesBridgeGraph.emptyBisectorGraph.Adj u v ↔
      (min u v = 0 ∧ max u v = 3) ∨
      ((min u v = 1 ∨ min u v = 2) ∧ (max u v = 4 ∨ max u v = 5)) := by
  rw [emptyBisectorGraph_adj_iff_forall_ne connected_twoTrianglesBridgeGraph
    dist_twoTrianglesBridgeGraph]
  fin_cases u <;> fin_cases v <;> decide

private instance instDecidableRelEmptyBisectorTwoTrianglesBridge :
    DecidableRel twoTrianglesBridgeGraph.emptyBisectorGraph.Adj := fun u v ↦
  decidable_of_iff' _ (emptyBisectorGraph_twoTrianglesBridgeGraph_adj u v)

private def twoTrianglesHatAdj (u v : Fin 6) : Prop :=
  (min u v = 0 ∧ max u v = 3) ∨
  ((min u v = 1 ∨ min u v = 2) ∧ (max u v = 4 ∨ max u v = 5))

private instance instDecidableRelTwoTrianglesHatAdj : DecidableRel twoTrianglesHatAdj :=
  fun _ _ ↦ inferInstanceAs (Decidable (_ ∨ _))

private def twoTrianglesHatDist (u v : Fin 6) : ℕ∞ :=
  if u = v then 0
  else if twoTrianglesHatAdj u v then 1
  else if (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1) ∨ (u = 4 ∧ v = 5) ∨ (u = 5 ∧ v = 4) then 2
  else ⊤

private lemma edist_emptyBisector_twoTrianglesBridge_eq_top {u v : Fin 6}
    (hu : u = 0 ∨ u = 3) (hv : v ≠ 0 ∧ v ≠ 3) :
    twoTrianglesBridgeGraph.emptyBisectorGraph.edist u v = ⊤ := by
  refine edist_eq_top_of_not_reachable fun ⟨p⟩ ↦ ?_
  have hstep : ∀ x y : Fin 6, twoTrianglesBridgeGraph.emptyBisectorGraph.Adj x y →
      (x = 0 ∨ x = 3) → (y = 0 ∨ y = 3) := by decide
  have hcomp : ∀ {a b : Fin 6}, twoTrianglesBridgeGraph.emptyBisectorGraph.Walk a b →
      (a = 0 ∨ a = 3) → (b = 0 ∨ b = 3) := by
    intro a b q ha
    induction q with
    | nil => exact ha
    | @cons x y z hxy _ ih => exact ih (hstep x y hxy ha)
  rcases hcomp p hu with rfl | rfl <;> simp at hv

private lemma edist_emptyBisector_twoTrianglesBridge (u v : Fin 6) :
    twoTrianglesBridgeGraph.emptyBisectorGraph.edist u v = twoTrianglesHatDist u v := by
  refine le_antisymm ?_ ?_
  · have hadj_le : ∀ x y : Fin 6, twoTrianglesBridgeGraph.emptyBisectorGraph.Adj x y →
        twoTrianglesBridgeGraph.emptyBisectorGraph.edist x y ≤ twoTrianglesHatDist x y := by
      intro x y hxy
      have hne : x ≠ y := hxy.ne
      have hxy' : twoTrianglesHatAdj x y :=
        (emptyBisectorGraph_twoTrianglesBridgeGraph_adj x y).mp hxy
      simp only [twoTrianglesHatDist, hne, ↓reduceIte, hxy',
        (edist_eq_one_iff_adj.mpr hxy).le]
    have htri : ∀ x y z : Fin 6, twoTrianglesBridgeGraph.emptyBisectorGraph.Adj x y →
        twoTrianglesBridgeGraph.emptyBisectorGraph.Adj y z →
        twoTrianglesBridgeGraph.emptyBisectorGraph.edist x z ≤ 2 := fun x y z hxy hyz ↦
      SimpleGraph.edist_triangle.trans
        (by rw [edist_eq_one_iff_adj.mpr hxy, edist_eq_one_iff_adj.mpr hyz]; norm_num)
    rcases eq_or_ne u v with rfl | huv
    · simp [twoTrianglesHatDist]
    · by_cases hadj : twoTrianglesBridgeGraph.emptyBisectorGraph.Adj u v
      · exact hadj_le u v hadj
      · have hadj' : ¬ twoTrianglesHatAdj u v :=
          fun h ↦ hadj ((emptyBisectorGraph_twoTrianglesBridgeGraph_adj u v).mpr h)
        by_cases h12 : (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1)
        · rcases h12 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact (by decide : twoTrianglesHatDist 1 2 = 2) ▸ htri 1 4 2 (by decide) (by decide)
          · exact (by decide : twoTrianglesHatDist 2 1 = 2) ▸ htri 2 4 1 (by decide) (by decide)
        · by_cases h45 : (u = 4 ∧ v = 5) ∨ (u = 5 ∧ v = 4)
          · rcases h45 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact (by decide : twoTrianglesHatDist 4 5 = 2) ▸ htri 4 1 5 (by decide) (by decide)
            · exact (by decide : twoTrianglesHatDist 5 4 = 2) ▸ htri 5 1 4 (by decide) (by decide)
          · have htop : twoTrianglesHatDist u v = ⊤ := by
              simp [twoTrianglesHatDist, huv, hadj', h12, h45]
            rw [htop]; exact le_top
  · by_cases huv : u = v
    · subst huv; simp [twoTrianglesHatDist]
    · by_cases hadj : twoTrianglesBridgeGraph.emptyBisectorGraph.Adj u v
      · have hadj' : twoTrianglesHatAdj u v :=
          (emptyBisectorGraph_twoTrianglesBridgeGraph_adj u v).mp hadj
        simp only [twoTrianglesHatDist, huv, ↓reduceIte, hadj']
        exact (edist_eq_one_iff_adj.mpr hadj).ge
      · have hadj' : ¬ twoTrianglesHatAdj u v :=
          fun h ↦ hadj ((emptyBisectorGraph_twoTrianglesBridgeGraph_adj u v).mpr h)
        have h2 : (2 : ℕ∞) ≤ twoTrianglesBridgeGraph.emptyBisectorGraph.edist u v := by
          rcases eq_or_ne (twoTrianglesBridgeGraph.emptyBisectorGraph.edist u v) ⊤ with htop | hfin
          · exact htop ▸ le_top
          · obtain ⟨d, hd⟩ := ENat.ne_top_iff_exists.mp hfin
            have hd0 : d ≠ 0 := fun h0 ↦ huv (edist_eq_zero_iff.mp (by rw [← hd, h0]; rfl))
            have hd1 : d ≠ 1 := fun h1 ↦ hadj (edist_eq_one_iff_adj.mp (by rw [← hd, h1]; rfl))
            rw [← hd]; exact_mod_cast (by omega : 2 ≤ d)
        rcases (by revert huv hadj; fin_cases u <;> fin_cases v <;> decide :
            ((u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1) ∨ (u = 4 ∧ v = 5) ∨ (u = 5 ∧ v = 4)) ∨
            ((u = 0 ∨ u = 3) ∧ (v ≠ 0 ∧ v ≠ 3)) ∨ ((v = 0 ∨ v = 3) ∧ (u ≠ 0 ∧ u ≠ 3))) with
          hpair | ⟨hu03, hvnot⟩ | ⟨hv03, hunot⟩
        · simpa [twoTrianglesHatDist, huv, hadj', hpair] using h2
        · rw [edist_emptyBisector_twoTrianglesBridge_eq_top hu03 hvnot]; exact le_top
        · rw [SimpleGraph.edist_comm, edist_emptyBisector_twoTrianglesBridge_eq_top hv03 hunot]
          exact le_top

private lemma emptyBisectorGraph_emptyBisector_twoTrianglesBridge_adj (u v : Fin 6) :
    twoTrianglesBridgeGraph.emptyBisectorGraph.emptyBisectorGraph.Adj u v ↔
      ((u = 0 ∨ u = 3) ∧ (v ≠ 0 ∧ v ≠ 3)) ∨ ((v = 0 ∨ v = 3) ∧ (u ≠ 0 ∧ u ≠ 3)) := by
  simp only [emptyBisectorGraph_adj, Set.eq_empty_iff_forall_notMem, mem_bisector_iff,
    edist_emptyBisector_twoTrianglesBridge]
  fin_cases u <;> fin_cases v <;> decide

private instance instDecidableRelEmptyBisectorSquaredTwoTrianglesBridge :
    DecidableRel twoTrianglesBridgeGraph.emptyBisectorGraph.emptyBisectorGraph.Adj := fun u v ↦
  decidable_of_iff' _ (emptyBisectorGraph_emptyBisector_twoTrianglesBridge_adj u v)

private lemma twoTrianglesHatDist_ne_add_one {u v w : Fin 6}
    (hu : u = 0 ∨ u = 3) (hv : v ≠ 0 ∧ v ≠ 3) :
    twoTrianglesHatDist w u ≠ twoTrianglesHatDist w v + 1 := by
  revert u v w hu hv; decide

private lemma twoTrianglesHatDist_ne_add_one_symm {u v w : Fin 6}
    (hu : u ≠ 0 ∧ u ≠ 3) (hv : v = 0 ∨ v = 3) :
    twoTrianglesHatDist w u ≠ twoTrianglesHatDist w v + 1 := by
  revert u v w hu hv; decide

/-- Counterexample showing that the literal misprint $\alpha(\widehat{G}) + \beta^*(\widehat{G})
\le k(G)$ in Theorem `\label{linearity_nh}` (line 936 of `arXiv:2602.23884v1`, where the proof
on line 944 establishes $\alpha(\widehat{G}) + \beta^*(G) \le k(G)$) fails on
`twoTrianglesBridgeGraph` (`connected_twoTrianglesBridgeGraph`): here
`twoTrianglesBridgeGraph.emptyBisectorGraph.indepNum = 3`,
`betaStar twoTrianglesBridgeGraph.emptyBisectorGraph = 2`, and `linearityIntercept = 3`. -/
theorem not_linearity_nh_literal_emptyBisector_betaStar :
    twoTrianglesBridgeGraph.Connected ∧
      twoTrianglesBridgeGraph.emptyBisectorGraph.indepNum = 3 ∧
      betaStar twoTrianglesBridgeGraph.emptyBisectorGraph = 2 ∧
      ¬ ∃ k : ℕ,
        twoTrianglesBridgeGraph.emptyBisectorGraph.indepNum +
          betaStar twoTrianglesBridgeGraph.emptyBisectorGraph ≤ k ∧
        k ≤ Nat.card (Fin 6) ∧
        ∀ {W : Type} [Finite W] (H : SimpleGraph W),
          min twoTrianglesBridgeGraph.emptyBisectorGraph.indepNum
            (twoTrianglesBridgeGraph.emptyBisectorGraph.vertexCoverNum.toNat -
              betaStar twoTrianglesBridgeGraph + 1) < Nat.card W →
          (twoTrianglesBridgeGraph.corona H).equidistantDim =
            twoTrianglesBridgeGraph.emptyBisectorGraph.vertexCoverNum * (Nat.card W : ℕ∞) +
              (k : ℕ∞) := by
  classical
  have hpair_le : ∀ (A : Set (Fin 6)) (a b : Fin 6), a ≠ b → a ∈ A → b ∈ A → 2 ≤ A.ncard := by
    intro A a b hab ha hb
    have hsub : (({a, b} : Finset (Fin 6)) : Set (Fin 6)) ⊆ A := fun z hz ↦ by
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hz
      rcases hz with rfl | rfl <;> assumption
    have h2 : (({a, b} : Finset (Fin 6)) : Set (Fin 6)).ncard = 2 := by
      rw [Set.ncard_coe_finset, Finset.card_pair hab]
    exact h2 ▸ Set.ncard_le_ncard hsub (Set.toFinite A)
  have hvc_eq : twoTrianglesBridgeGraph.emptyBisectorGraph.vertexCoverNum = 3 := by
    refine le_antisymm ?_ (le_iInf₂ fun C hC ↦ ?_)
    · have hvc : twoTrianglesBridgeGraph.emptyBisectorGraph.IsVertexCover
          (({1, 2, 3} : Finset (Fin 6)) : Set (Fin 6)) := fun u v h ↦ by revert u v h; decide
      exact hvc.vertexCoverNum_le.trans_eq ((Set.encard_coe_eq_coe_finsetCard _).trans (by decide))
    · obtain ⟨a, haC, ha⟩ : ∃ a ∈ C, a = 0 ∨ a = 3 :=
        (hC (by decide)).elim (fun h ↦ ⟨0, h, Or.inl rfl⟩) (fun h ↦ ⟨3, h, Or.inr rfl⟩)
      obtain ⟨b, hbC, hb⟩ : ∃ b ∈ C, b = 1 ∨ b = 4 :=
        (hC (by decide)).elim (fun h ↦ ⟨1, h, Or.inl rfl⟩) (fun h ↦ ⟨4, h, Or.inr rfl⟩)
      obtain ⟨c, hcC, hc⟩ : ∃ c ∈ C, c = 2 ∨ c = 5 :=
        (hC (by decide)).elim (fun h ↦ ⟨2, h, Or.inl rfl⟩) (fun h ↦ ⟨5, h, Or.inr rfl⟩)
      have hsub : ({a, b, c} : Finset (Fin 6)) ⊆ C.toFinset := fun x hx ↦ by
        rw [Set.mem_toFinset]; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl <;> assumption
      have h3 : ({a, b, c} : Finset (Fin 6)).card = 3 := by
        rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
          rcases hc with rfl | rfl <;> decide
      calc (3 : ℕ∞) = (({a, b, c} : Finset (Fin 6)).card : ℕ∞) := by rw [h3]; rfl
        _ ≤ (C.toFinset.card : ℕ∞) := by exact_mod_cast Finset.card_le_card hsub
        _ = C.encard := by rw [← Set.encard_coe_eq_coe_finsetCard, Set.coe_toFinset]
  have hind_eq : twoTrianglesBridgeGraph.emptyBisectorGraph.indepNum = 3 := by
    have hgallai := toNat_vertexCoverNum_add_indepNum_eq_card
      twoTrianglesBridgeGraph.emptyBisectorGraph
    rw [hvc_eq, Nat.card_fin] at hgallai; dsimp at hgallai; omega
  have hbs_hat_eq : betaStar twoTrianglesBridgeGraph.emptyBisectorGraph = 2 := by
    refine le_antisymm ?_ ?_
    · let X : Finset (Fin 6) := {0, 1, 2, 3}
      let Y : Finset (Fin 6) := {0, 3, 4, 5}
      have hX : twoTrianglesBridgeGraph.emptyBisectorGraph.emptyBisectorGraph.IsVertexCover
          (X : Set (Fin 6)) := fun u v h ↦ by revert u v h; decide
      have hY : twoTrianglesBridgeGraph.emptyBisectorGraph.emptyBisectorGraph.IsVertexCover
          (Y : Set (Fin 6)) := fun u v h ↦ by revert u v h; decide
      have hfwd : IsForwardEqualizedPair twoTrianglesBridgeGraph.emptyBisectorGraph
          (X : Set (Fin 6)) (Y : Set (Fin 6)) := by
        refine isForwardEqualizedPair_iff.mpr ⟨by ext x; fin_cases x <;> decide, fun u v hu hv ↦ ?_⟩
        simp only [edist_emptyBisector_twoTrianglesBridge]
        have hu1 : u = 1 ∨ u = 2 := by
          rcases hu with ⟨huX, huY⟩
          fin_cases u <;> simp_all [X, Y]
        have hv4 : v = 4 ∨ v = 5 := by
          rcases hv with ⟨hvY, hvX⟩
          fin_cases v <;> simp_all [X, Y]
        rcases hu1 with rfl | rfl <;> rcases hv4 with rfl | rfl
        · exact ⟨4, by decide⟩
        · exact ⟨5, by decide⟩
        · exact ⟨4, by decide⟩
        · exact ⟨5, by decide⟩
      have hinter : ((X : Set (Fin 6)) ∩ (Y : Set (Fin 6))).ncard = 2 := by
        have heq : ((X : Set (Fin 6)) ∩ (Y : Set (Fin 6))) = ({0, 3} : Finset (Fin 6)) := by
          ext x; fin_cases x <;> decide
        rw [heq, Set.ncard_coe_finset]; decide
      exact hinter ▸ betaStar_le_ncard_inter hX hY hfwd
    · obtain ⟨X, Y, hX, hY, hfwd, hinter⟩ :=
        exists_forwardEqualizedPair_ncard_inter_eq_betaStar
          twoTrianglesBridgeGraph.emptyBisectorGraph
      obtain ⟨hXY, hdist⟩ := isForwardEqualizedPair_iff.mp hfwd
      simp only [edist_emptyBisector_twoTrianglesBridge] at hdist
      by_contra hlt
      have hvc_dich : ∀ C : Set (Fin 6),
          twoTrianglesBridgeGraph.emptyBisectorGraph.emptyBisectorGraph.IsVertexCover C →
          ((0 : Fin 6) ∈ C ∧ (3 : Fin 6) ∈ C) ∨
          ((1 : Fin 6) ∈ C ∧ (2 : Fin 6) ∈ C ∧ (4 : Fin 6) ∈ C ∧ (5 : Fin 6) ∈ C) := by
        intro C hC
        by_cases h0 : (0 : Fin 6) ∈ C
        · by_cases h3 : (3 : Fin 6) ∈ C
          · exact Or.inl ⟨h0, h3⟩
          · exact Or.inr ⟨(hC (by decide)).resolve_right h3, (hC (by decide)).resolve_right h3,
              (hC (by decide)).resolve_left h3, (hC (by decide)).resolve_left h3⟩
        · exact Or.inr ⟨(hC (by decide)).resolve_left h0, (hC (by decide)).resolve_left h0,
            (hC (by decide)).resolve_left h0, (hC (by decide)).resolve_left h0⟩
      rcases hvc_dich X hX with ⟨h0X, h3X⟩ | ⟨h1X, h2X, h4X, h5X⟩ <;>
        rcases hvc_dich Y hY with ⟨h0Y, h3Y⟩ | ⟨h1Y, h2Y, h4Y, h5Y⟩
      · have h2 := hpair_le (X ∩ Y) 0 3 (by decide) ⟨h0X, h0Y⟩ ⟨h3X, h3Y⟩; omega
      · obtain ⟨a, ha, haY⟩ : ∃ a : Fin 6, (a = 0 ∨ a = 3) ∧ a ∉ Y := by
          by_contra hall; push Not at hall
          have h2 := hpair_le (X ∩ Y) 0 3 (by decide)
            ⟨h0X, hall 0 (Or.inl rfl)⟩ ⟨h3X, hall 3 (Or.inr rfl)⟩
          omega
        obtain ⟨b, hb, hbX⟩ : ∃ b : Fin 6, (b = 1 ∨ b = 2) ∧ b ∉ X := by
          by_contra hall; push Not at hall
          have h2 := hpair_le (X ∩ Y) 1 2 (by decide)
            ⟨hall 1 (Or.inl rfl), h1Y⟩ ⟨hall 2 (Or.inr rfl), h2Y⟩
          omega
        have haX : a ∈ X := ha.elim (fun h ↦ h ▸ h0X) (fun h ↦ h ▸ h3X)
        have hbY : b ∈ Y := hb.elim (fun h ↦ h ▸ h1Y) (fun h ↦ h ▸ h2Y)
        have hbnot : b ≠ 0 ∧ b ≠ 3 := by rcases hb with rfl | rfl <;> decide
        obtain ⟨w, hw⟩ := hdist (show a ∈ X \ Y from ⟨haX, haY⟩)
          (show b ∈ Y \ X from ⟨hbY, hbX⟩)
        exact twoTrianglesHatDist_ne_add_one ha hbnot hw
      · obtain ⟨a, ha, haX⟩ : ∃ a : Fin 6, (a = 0 ∨ a = 3) ∧ a ∉ X := by
          by_contra hall; push Not at hall
          have h2 := hpair_le (X ∩ Y) 0 3 (by decide)
            ⟨hall 0 (Or.inl rfl), h0Y⟩ ⟨hall 3 (Or.inr rfl), h3Y⟩
          omega
        obtain ⟨b, hb, hbY⟩ : ∃ b : Fin 6, (b = 1 ∨ b = 2) ∧ b ∉ Y := by
          by_contra hall; push Not at hall
          have h2 := hpair_le (X ∩ Y) 1 2 (by decide)
            ⟨h1X, hall 1 (Or.inl rfl)⟩ ⟨h2X, hall 2 (Or.inr rfl)⟩
          omega
        have hbX : b ∈ X := hb.elim (fun h ↦ h ▸ h1X) (fun h ↦ h ▸ h2X)
        have haY : a ∈ Y := ha.elim (fun h ↦ h ▸ h0Y) (fun h ↦ h ▸ h3Y)
        have hbnot : b ≠ 0 ∧ b ≠ 3 := by rcases hb with rfl | rfl <;> decide
        obtain ⟨w, hw⟩ := hdist (show b ∈ X \ Y from ⟨hbX, hbY⟩)
          (show a ∈ Y \ X from ⟨haY, haX⟩)
        exact twoTrianglesHatDist_ne_add_one_symm hbnot ha hw
      · have hsub : (({1, 2, 4, 5} : Finset (Fin 6)) : Set (Fin 6)) ⊆ X ∩ Y := by
          intro z hz
          simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
            Set.mem_singleton_iff] at hz
          rcases hz with rfl | rfl | rfl | rfl
          · exact ⟨h1X, h1Y⟩
          · exact ⟨h2X, h2Y⟩
          · exact ⟨h4X, h4Y⟩
          · exact ⟨h5X, h5Y⟩
        have h4 : (({1, 2, 4, 5} : Finset (Fin 6)) : Set (Fin 6)).ncard = 4 := by
          rw [Set.ncard_coe_finset]; decide
        have hle := h4 ▸ Set.ncard_le_ncard hsub (Set.toFinite (X ∩ Y))
        omega
  refine ⟨connected_twoTrianglesBridgeGraph, hind_eq, hbs_hat_eq, ?_⟩
  rintro ⟨k, hk_low, _, hk_eq⟩
  let U : Finset (Fin 6) := {1, 2, 3}
  let L : Finset (Fin 6) := {0, 4, 5}
  have hU_vc : twoTrianglesBridgeGraph.emptyBisectorGraph.IsVertexCover (U : Set (Fin 6)) :=
    fun u v h ↦ by revert u v h; decide
  have hL_vc : twoTrianglesBridgeGraph.emptyBisectorGraph.IsVertexCover (L : Set (Fin 6)) :=
    fun u v h ↦ by revert u v h; decide
  have hfwd : IsForwardEqualizedPair twoTrianglesBridgeGraph
      (U : Set (Fin 6)) (L : Set (Fin 6)) := by
    refine (Connected.isForwardEqualizedPair_iff_dist connected_twoTrianglesBridgeGraph _ _).mpr
      ⟨by ext x; fin_cases x <;> decide, fun u v hu hv ↦ ?_⟩
    have hwit : ∀ a ∈ U, ∀ b ∈ L,
        ∃ w : Fin 6, twoTrianglesBridgeDist w a = twoTrianglesBridgeDist w b + 1 := by decide
    obtain ⟨w, hw⟩ := hwit u hu.1 v hv.1
    exact ⟨w, by rw [dist_twoTrianglesBridgeGraph, dist_twoTrianglesBridgeGraph, hw]⟩
  have hdim_le : (twoTrianglesBridgeGraph.corona (⊥ : SimpleGraph (Fin 4))).equidistantDim ≤
      (3 : ℕ∞) * (Nat.card (Fin 4) : ℕ∞) + 3 := by
    have hub := equidistantDim_corona_le_of_finset_vc_pair connected_twoTrianglesBridgeGraph
      (⊥ : SimpleGraph (Fin 4)) hU_vc hL_vc hfwd
    have hU3 : (U.card : ℕ∞) = 3 := by decide
    have hL3 : (L.card : ℕ∞) = 3 := by decide
    rwa [hU3, hL3] at hub
  have hthresh : min twoTrianglesBridgeGraph.emptyBisectorGraph.indepNum
      (twoTrianglesBridgeGraph.emptyBisectorGraph.vertexCoverNum.toNat -
        betaStar twoTrianglesBridgeGraph + 1) < Nat.card (Fin 4) := by
    rw [hind_eq, Nat.card_fin]
    exact (min_le_left _ _).trans_lt (by decide)
  have hdim_eq := hk_eq (⊥ : SimpleGraph (Fin 4)) hthresh
  rw [hvc_eq, Nat.card_fin] at hdim_eq
  rw [hdim_eq, Nat.card_fin] at hdim_le
  have hk_le : k ≤ 3 := by
    have hnat : 3 * 4 + k ≤ 3 * 4 + 3 := by exact_mod_cast hdim_le
    omega
  omega

end LiteralLinearityCounterexample

end Papers.arxiv_2602_23884
