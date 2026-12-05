module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhongyi Zhang, Yixin Cao, "Minimum Sum Set
   Cover: Structures and Algorithm", arXiv:2605.21920, https://arxiv.org/abs/2605.21920.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_21920.GraphLowerBound.Structure

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 4 (Part 4): Dynamic Programming and Monotonicity of `tauPlus(G_{p, q})`

This module derives the exact one-layer dynamic programming recurrence for the bipartite graph
family `G_{p, q} = p B_q` from `disjointCopies_opt_prefix_blocks` and
`deleteCopiesPrefixEmbedding`, proves the base cases `p = 0` and `q = 0`, establishes strict
submodularity of the one-layer DP cost in `(p, a)`, and proves monotonicity of `tauPlus(G_{p, q})`
in the copy count `p` for Section 4 of Zhongyi Zhang and Yixin Cao, *"Minimum Sum Set Cover:
Structures and Algorithm"* (`arXiv:2605.21920`).

## Main definitions

- `Papers.«arxiv-2605.21920».prefixBlockCost`: exact prefix cost of placing `a` copies of `R_{q+1}`
  followed by `p - a` copies of `L` in `G_{p, q + 1}`.
- `Papers.«arxiv-2605.21920».blockChoiceCost`: exact total cost of an optimal-tail block ordering
  of `G_{p, q + 1}` with `a` top-layer copies.

## Main results

- `Papers.«arxiv-2605.21920».disjointCopies_zero_minSumCost_and_tauPlus`: exact values of
  `minSumCost` and `tauPlus` at `q = 0`.
- `Papers.«arxiv-2605.21920».disjointCopies_succ_dp`: exact one-layer DP characterization of
  `G_{p, q + 1}`.
- `Papers.«arxiv-2605.21920».blockChoiceCost_strict_submodular`: strict submodularity of
  `blockChoiceCost` in `(p, a)`.
- `Papers.«arxiv-2605.21920».disjointCopies_tauPlus_mono_p`: monotonicity of `tauPlus(G_{p, q})`
  in `p`.
-/

public section

namespace Papers.arxiv_2605_21920

open Finset
open scoped Hypergraph

section SumIdentities

private lemma two_mul_sum_range_succ (m : ℕ) :
    2 * ∑ j ∈ Finset.range m, (j + 1) = m * (m + 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    ring

private lemma sum_range_succ_two_mul (k : ℕ) :
    ∑ j ∈ Finset.range (2 * k), (j + 1) = k * (2 * k + 1) := by
  have h := two_mul_sum_range_succ (2 * k)
  have h2 : 2 * (k * (2 * k + 1)) = 2 * k * (2 * k + 1) := by ring
  omega

/-- Weighted sum of a constant even value `2 * C` over positions `0 .. M - 1` inside `Fin N`. -/
theorem sum_fin_lt_const {N M C : ℕ} (hM : M ≤ N) :
    ∑ i ∈ Finset.univ.filter (fun i : Fin N => i.1 < M), (i.1 + 1) * (2 * C) =
      M * (M + 1) * C := by
  have hbij : ∑ i ∈ Finset.univ.filter (fun i : Fin N => i.1 < M), (i.1 + 1) * (2 * C) =
      ∑ j ∈ Finset.range M, (j + 1) * (2 * C) := by
    refine Finset.sum_bij (fun i _ => i.1) ?_ ?_ ?_ ?_
    · intro i hi; exact Finset.mem_range.mpr (Finset.mem_filter.mp hi).2
    · intro _ _ _ _ h; exact Fin.ext h
    · intro j hj
      have hjM : j < M := Finset.mem_range.mp hj
      exact ⟨⟨j, lt_of_lt_of_le hjM hM⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjM⟩, rfl⟩
    · intro _ _; rfl
  rw [hbij, ← Finset.sum_mul]
  have h := two_mul_sum_range_succ M
  calc (∑ j ∈ Finset.range M, (j + 1)) * (2 * C)
      = (2 * ∑ j ∈ Finset.range M, (j + 1)) * C := by ring
    _ = M * (M + 1) * C := by rw [h]

private lemma sum_fin_Ico_const {N M K D : ℕ} (hMK : M + 2 * K ≤ N) :
    ∑ i ∈ Finset.univ.filter (fun i : Fin N => M ≤ i.1 ∧ i.1 < M + 2 * K), (i.1 + 1) * D =
      K * (2 * M + 2 * K + 1) * D := by
  have hbij : ∑ i ∈ Finset.univ.filter (fun i : Fin N => M ≤ i.1 ∧ i.1 < M + 2 * K), (i.1 + 1) * D =
      ∑ j ∈ Finset.range (2 * K), (M + j + 1) * D := by
    refine Finset.sum_bij (fun i _ => i.1 - M) ?_ ?_ ?_ ?_
    · intro i hi
      have := (Finset.mem_filter.mp hi).2
      exact Finset.mem_range.mpr (by omega)
    · intro a ha b hb h
      have ha' := (Finset.mem_filter.mp ha).2
      have hb' := (Finset.mem_filter.mp hb).2
      exact Fin.ext (by omega)
    · intro j hj
      have hj' : j < 2 * K := Finset.mem_range.mp hj
      refine ⟨⟨M + j, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩, ?_⟩
      dsimp; omega
    · intro i hi
      have := (Finset.mem_filter.mp hi).2
      have h1 : i.1 + 1 = M + (i.1 - M) + 1 := by omega
      rw [h1]
  rw [hbij, ← Finset.sum_mul]
  have hsum : ∑ j ∈ Finset.range (2 * K), (M + j + 1) = K * (2 * M + 2 * K + 1) := by
    have hsplit : ∑ j ∈ Finset.range (2 * K), (M + j + 1) =
        ∑ _j ∈ Finset.range (2 * K), M + ∑ j ∈ Finset.range (2 * K), (j + 1) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [hsplit, Finset.sum_const, Finset.card_range, smul_eq_mul, sum_range_succ_two_mul]
    ring
  rw [hsum]

private lemma BGraph_not_adj_left_left_aux {n q : ℕ} {u v : BVertex n q}
    (hu : u.isLeft) (hv : v.isLeft) : ¬ (BGraph n q).Adj u v :=
  BGraph_not_adj_of_isLeft hu hv

private lemma BVertex_not_isLeft_of_isRightTop {n q : ℕ} {v : BVertex n q}
    (h : v.isRightTop) : ¬ v.isLeft :=
  BVertex.not_isLeft_of_isRightTop h

private lemma exists_edge_of_effCov_pos {V : Type*} {H : Hypergraph V}
    (hV : V(H).Finite) (hne : H.HasNonemptyEdges) (σ : VertexOrdering H) (i : Fin H.order)
    (hpos : 0 < effCov H σ i) : ∃ e ∈ E(H), edgeCoverPos H σ e = i.1 + 1 := by
  rw [effCov_eq_ncard_coveredAt] at hpos
  obtain ⟨e, he⟩ := (Set.ncard_pos
    ((H.finite_edgeSet_of_finite_vertexSet hV).subset (coveredAt_subset_edgeSet _ _ _))).mp hpos
  have ⟨heE, h1, h2⟩ := (mem_coveredAt_iff hne σ).mp he
  exact ⟨e, heE, (edgeCoverPos_eq_iff hne σ heE i).mpr ⟨h1, h2⟩⟩

private lemma effCov_pos_of_edgeCoverPos {V : Type*} {H : Hypergraph V}
    (hV : V(H).Finite) (hne : H.HasNonemptyEdges) (σ : VertexOrdering H) {e : Set V}
    (he : e ∈ E(H)) (i : Fin H.order) (hpos : edgeCoverPos H σ e = i.1 + 1) :
    0 < effCov H σ i := by
  rw [effCov_eq_ncard_coveredAt]
  refine (Set.ncard_pos
    ((H.finite_edgeSet_of_finite_vertexSet hV).subset (coveredAt_subset_edgeSet _ _ _))).mpr ⟨e, ?_⟩
  exact (mem_coveredAt_iff hne σ).mpr ⟨he, (edgeCoverPos_eq_iff hne σ he i).mp hpos⟩

end SumIdentities

section BaseCases

/-- When `p = 0`, `G_{0, q}` has no vertices or edges, so its minimum sum cost is `0`. -/
theorem disjointCopies_p_zero_minSumCost (n q : ℕ) :
    minSumCost (disjointCopies n 0 q).toHypergraph = 0 := by
  have hV := toHypergraph_finite_vertexSet (disjointCopies n 0 q)
  obtain ⟨σ, hσ⟩ := exists_isMinSumSetCover hV
  rw [← isMinSumSetCover_iff_eq_minSumCost.mp hσ, sumCoverCost_eq_sum_effCov]
  have hord : (disjointCopies n 0 q).toHypergraph.order = 0 := by
    rw [toHypergraph_order, disjointCopies_card]; simp
  refine Finset.sum_eq_zero fun i _ => ?_
  exact absurd i.2 (by omega)

/-- When `p = 0`, `G_{0, q}` has no edges, so `tauPlus(G_{0, q}) = 0`. -/
theorem disjointCopies_p_zero_tauPlus (n q : ℕ) :
    tauPlus (disjointCopies n 0 q).toHypergraph = 0 := by
  have hV := toHypergraph_finite_vertexSet (disjointCopies n 0 q)
  have hne := toHypergraph_hasNonemptyEdges (disjointCopies n 0 q)
  obtain ⟨σ, -, hcs⟩ := exists_isMinSumSetCover_coverSize_eq_tauPlus hV hne
  rw [← hcs]
  apply Nat.eq_zero_of_le_zero
  exact coverSize_le_of_forall σ fun e he => by
    rcases he with ⟨u, -, -, -⟩
    exact Fin.elim0 u.1

/-- Base case `q = 0`: `G_{m, 0}` consists of `2 m` disjoint matching edges, so its minimum sum
cost is `m (2 m + 1)` and `tauPlus(G_{m, 0}) = 2 m`. -/
theorem disjointCopies_zero_minSumCost_and_tauPlus (n m : ℕ) :
    minSumCost (disjointCopies n m 0).toHypergraph = m * (2 * m + 1) ∧
    tauPlus (disjointCopies n m 0).toHypergraph = 2 * m := by
  classical
  let G := disjointCopies n m 0
  have hV := toHypergraph_finite_vertexSet G
  have hne := toHypergraph_hasNonemptyEdges G
  have hord : G.toHypergraph.order = 4 * m := by
    rw [toHypergraph_order, disjointCopies_card]; simp; ring
  have hdeg_one : ∀ v : Fin m × BVertex n 0, G.degree v = 1 := by
    rintro ⟨c, v⟩
    dsimp only [G]
    rw [disjointCopies_degree]
    cases v with
    | left x b => rw [BGraph_degree_left, geomSum_zero]
    | right0 x b => exact BGraph_degree_right0 n 0 x b
    | rightPos i _ => exact Fin.elim0 i
  let Lfin : Finset (Fin m × BVertex n 0) := Finset.univ.filter (fun u => u.2.isLeft)
  let Rfin : Finset (Fin m × BVertex n 0) := Finset.univ.filter (fun u => ¬ u.2.isLeft)
  have hL_card : Lfin.card = 2 * m := by
    have hbij : Lfin = (Finset.univ : Finset (Fin m)) ×ˢ
        (Finset.univ.filter (fun v : BVertex n 0 => v.isLeft)) := by
      ext ⟨c, v⟩; simp [Lfin]
    rw [hbij, Finset.card_product, Finset.card_univ, Fintype.card_fin]
    have hL0 : (Finset.univ.filter (fun v : BVertex n 0 => v.isLeft)).card = 2 := by
      rw [← Set.ncard_coe_finset]
      have h := leftSet_ncard n 0
      simp only [pow_zero, mul_one] at h
      convert h
      ext v; simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
        mem_leftSet_iff]
    rw [hL0]; ring
  have hR_card : Rfin.card = 2 * m := by
    have htot := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset _))
      (p := fun u : Fin m × BVertex n 0 => u.2.isLeft)
    have huniv : (Finset.univ : Finset (Fin m × BVertex n 0)).card = 4 * m := by
      rw [Finset.card_univ, disjointCopies_card]; simp; ring
    change Lfin.card + Rfin.card = (Finset.univ : Finset (Fin m × BVertex n 0)).card at htot
    omega
  let eL : { u : Fin m × BVertex n 0 // u ∈ Lfin } ≃ Fin (2 * m) :=
    Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hL_card])
  let eR : { u : Fin m × BVertex n 0 // u ∈ Rfin } ≃ Fin (2 * m) :=
    Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hR_card])
  let σ₀ : VertexOrdering G.toHypergraph :=
    { toFun := fun v =>
        if hv : v.1.2.isLeft then
          ⟨(eL ⟨v.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩⟩).1, by
            have := (eL ⟨v.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩⟩).2; omega⟩
        else
          ⟨2 * m + (eR ⟨v.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩⟩).1, by
            have := (eR ⟨v.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩⟩).2; omega⟩
      invFun := fun i =>
        if hi : i.1 < 2 * m then ⟨(eL.symm ⟨i.1, hi⟩).1, trivial⟩
        else ⟨(eR.symm ⟨i.1 - 2 * m, by have := i.2; omega⟩).1, trivial⟩
      left_inv := fun v => by
        by_cases hv : v.1.2.isLeft
        · simp only [hv, ↓reduceDIte]
          have hlt : (eL ⟨v.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩⟩).1 < 2 * m :=
            (eL _).2
          simp only [hlt, ↓reduceDIte]
          apply Subtype.ext
          change (eL.symm (eL ⟨v.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩⟩)).1 = v.1
          rw [Equiv.symm_apply_apply]
        · simp only [hv, ↓reduceDIte]
          have hnotlt : ¬ 2 * m +
              (eR ⟨v.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩⟩).1 < 2 * m := by omega
          simp only [hnotlt, ↓reduceDIte]
          apply Subtype.ext
          have hfin : (⟨2 * m + (eR ⟨v.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩⟩).1 -
              2 * m, by
                have := (eR ⟨v.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩⟩).2
                omega⟩ :
              Fin (2 * m)) = eR ⟨v.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩⟩ :=
            Fin.ext (by dsimp; omega)
          change (eR.symm _).1 = v.1
          rw [hfin, Equiv.symm_apply_apply]
      right_inv := fun i => by
        by_cases hi : i.1 < 2 * m
        · simp only [hi, ↓reduceDIte]
          have hL : ((eL.symm ⟨i.1, hi⟩).1).2.isLeft :=
            (Finset.mem_filter.mp (eL.symm ⟨i.1, hi⟩).2).2
          simp only [hL, ↓reduceDIte]
          apply Fin.ext
          dsimp only
          have hsub : (⟨(eL.symm ⟨i.1, hi⟩).1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hL⟩⟩ :
              { u // u ∈ Lfin }) = eL.symm ⟨i.1, hi⟩ := Subtype.ext rfl
          rw [hsub, Equiv.apply_symm_apply]
        · simp only [hi, ↓reduceDIte]
          have hR : ¬ ((eR.symm ⟨i.1 - 2 * m, by have := i.2; omega⟩).1).2.isLeft :=
            (Finset.mem_filter.mp (eR.symm ⟨i.1 - 2 * m, by have := i.2; omega⟩).2).2
          simp only [hR, ↓reduceDIte]
          apply Fin.ext
          dsimp only
          have hsub : (⟨(eR.symm ⟨i.1 - 2 * m, by have := i.2; omega⟩).1,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, hR⟩⟩ : { u // u ∈ Rfin }) =
              eR.symm ⟨i.1 - 2 * m, by have := i.2; omega⟩ := Subtype.ext rfl
          rw [hsub, Equiv.apply_symm_apply]
          dsimp; omega }
  have hσ₀_lt : ∀ v : Fin m × BVertex n 0, (σ₀ ⟨v, trivial⟩).1 < 2 * m ↔ v.2.isLeft := by
    intro v
    dsimp only [σ₀, Equiv.coe_fn_mk]
    by_cases hv : v.2.isLeft
    · simp only [hv, ↓reduceDIte, iff_true]; exact (eL _).2
    · simp only [hv, ↓reduceDIte, iff_false]; omega
  have hcov₀ : ∀ i : Fin G.toHypergraph.order,
      effCov G.toHypergraph σ₀ i = if i.1 < 2 * m then 1 else 0 := by
    intro i
    rw [effCov_toHypergraph_eq_card_laterNeighbors]
    have hsub : (⟨(σ₀.symm i : Fin m × BVertex n 0), trivial⟩ : ↥V(G.toHypergraph)) = σ₀.symm i :=
      Subtype.ext rfl
    have hi_left : (σ₀.symm i : Fin m × BVertex n 0).2.isLeft ↔ i.1 < 2 * m := by
      rw [← hσ₀_lt, hsub, Equiv.apply_symm_apply]
    by_cases hi : i.1 < 2 * m
    · simp only [hi, ↓reduceIte]
      have hL : (σ₀.symm i : Fin m × BVertex n 0).2.isLeft := hi_left.mpr hi
      have hall : (G.neighborFinset (σ₀.symm i : Fin m × BVertex n 0)).filter
          (fun w => i.1 < (σ₀ ⟨w, trivial⟩).1) =
          G.neighborFinset (σ₀.symm i : Fin m × BVertex n 0) := by
        rw [Finset.filter_eq_self]
        intro w hw
        rw [SimpleGraph.mem_neighborFinset] at hw
        dsimp only [G] at hw; rw [disjointCopies_adj_iff] at hw
        have hwNotL : ¬ w.2.isLeft := fun hwL => BGraph_not_adj_left_left_aux hL hwL hw.2
        have hw_ge : 2 * m ≤ (σ₀ ⟨w, trivial⟩).1 := not_lt.mp (fun h => hwNotL ((hσ₀_lt w).mp h))
        omega
      rw [hall]
      exact hdeg_one _
    · simp only [hi, ↓reduceIte]
      have hNotL : ¬ (σ₀.symm i : Fin m × BVertex n 0).2.isLeft := fun h => hi (hi_left.mp h)
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro w hw
      rw [SimpleGraph.mem_neighborFinset] at hw
      dsimp only [G] at hw; rw [disjointCopies_adj_iff] at hw
      have hwL : w.2.isLeft := by
        by_contra hwNotL; exact BGraph_not_adj_right_right hNotL hwNotL hw.2
      have hw_lt : (σ₀ ⟨w, trivial⟩).1 < 2 * m := (hσ₀_lt w).mpr hwL
      omega
  have hcost₀ : sumCoverCost G.toHypergraph σ₀ = m * (2 * m + 1) := by
    rw [sumCoverCost_eq_sum_effCov]
    have hsplit := (Finset.sum_filter_add_sum_filter_not (s := Finset.univ)
      (p := fun i : Fin G.toHypergraph.order => i.1 < 2 * m)
      (f := fun i => (i.1 + 1) * effCov G.toHypergraph σ₀ i)).symm
    rw [hsplit]
    have h1 : ∑ i ∈ Finset.univ.filter (fun i : Fin G.toHypergraph.order => i.1 < 2 * m),
        (i.1 + 1) * effCov G.toHypergraph σ₀ i = m * (2 * m + 1) := by
      have hcongr : ∑ i ∈ Finset.univ.filter (fun i : Fin G.toHypergraph.order => i.1 < 2 * m),
          (i.1 + 1) * effCov G.toHypergraph σ₀ i =
          ∑ j ∈ Finset.range (2 * m), (j + 1) := by
        refine Finset.sum_bij (fun i _ => i.1) ?_ ?_ ?_ ?_
        · intro i hi; exact Finset.mem_range.mpr (Finset.mem_filter.mp hi).2
        · intro _ _ _ _ h; exact Fin.ext h
        · intro j hj
          have hj' : j < 2 * m := Finset.mem_range.mp hj
          exact ⟨⟨j, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj'⟩, rfl⟩
        · intro i hi
          have hlt : i.1 < 2 * m := (Finset.mem_filter.mp hi).2
          rw [hcov₀ i]
          simp only [hlt, ↓reduceIte, mul_one]
      rw [hcongr, sum_range_succ_two_mul]
    have h2 : ∑ i ∈ Finset.univ.filter (fun i : Fin G.toHypergraph.order => ¬ i.1 < 2 * m),
        (i.1 + 1) * effCov G.toHypergraph σ₀ i = 0 := by
      refine Finset.sum_eq_zero fun i hi => ?_
      have hnot : ¬ i.1 < 2 * m := (Finset.mem_filter.mp hi).2
      rw [hcov₀ i]
      simp only [hnot, ↓reduceIte, mul_zero]
    rw [h1, h2, add_zero]
  have hge_all : ∀ σ : VertexOrdering G.toHypergraph,
      sumCoverCost G.toHypergraph σ₀ ≤ sumCoverCost G.toHypergraph σ ∧
      (sumCoverCost G.toHypergraph σ₀ = sumCoverCost G.toHypergraph σ →
        ∀ i : Fin G.toHypergraph.order,
          effCov G.toHypergraph σ i = effCov G.toHypergraph σ₀ i) := by
    intro σ
    have hpair := weighted_sum_ge_of_prefix_le_suffix_ge
      (effCov G.toHypergraph σ) (effCov G.toHypergraph σ₀)
      (by rw [sum_effCov_eq_size hV hne σ, sum_effCov_eq_size hV hne σ₀])
      (2 * m)
      (fun i hi => by
        rw [hcov₀ i]
        simp only [hi, ↓reduceIte]
        have hle := effCov_le_degree hV hne σ i
        rw [toHypergraph_degree_eq, hdeg_one] at hle
        exact hle)
      (fun i hi => by
        have hnot : ¬ i.1 < 2 * m := not_lt.mpr hi
        rw [hcov₀ i]
        simp only [hnot, ↓reduceIte]
        exact Nat.zero_le _)
    rw [← sumCoverCost_eq_sum_effCov, ← sumCoverCost_eq_sum_effCov] at hpair
    exact ⟨hpair.1, fun heq => hpair.2.mp heq⟩
  have hσ₀_opt : IsMinSumSetCover G.toHypergraph σ₀ :=
    isMinSumSetCover_iff_le.mpr fun σ => (hge_all σ).1
  have hmin : minSumCost G.toHypergraph = m * (2 * m + 1) := by
    rw [← isMinSumSetCover_iff_eq_minSumCost.mp hσ₀_opt, hcost₀]
  have hcs₀ : coverSize G.toHypergraph σ₀ = 2 * m := by
    apply le_antisymm
    · refine coverSize_le_of_forall σ₀ fun e he => ?_
      by_contra hgt; push Not at hgt
      have hle := edgeCoverPos_le_order hne σ₀ he
      have h1 := edgeCoverPos_pos hne σ₀ he
      let i : Fin G.toHypergraph.order := ⟨edgeCoverPos G.toHypergraph σ₀ e - 1, by omega⟩
      have hpos := effCov_pos_of_edgeCoverPos hV hne σ₀ he i (by dsimp only [i]; omega)
      have hnot : ¬ i.1 < 2 * m := by dsimp only [i]; omega
      rw [hcov₀ i] at hpos
      simp only [hnot, ↓reduceIte] at hpos
      omega
    · by_cases hm : m = 0
      · subst hm; exact Nat.zero_le _
      · let i_last : Fin G.toHypergraph.order := ⟨2 * m - 1, by omega⟩
        have hlt : i_last.1 < 2 * m := by dsimp only [i_last]; omega
        have hpos : 0 < effCov G.toHypergraph σ₀ i_last := by
          rw [hcov₀ i_last]; simp only [hlt, ↓reduceIte]; omega
        obtain ⟨e, he, hpos_e⟩ := exists_edge_of_effCov_pos hV hne σ₀ i_last hpos
        have hle := edgeCoverPos_le_coverSize hV σ₀ he
        dsimp only [i_last] at hpos_e
        omega
  have htauP : tauPlus G.toHypergraph = 2 * m := by
    apply le_antisymm
    · obtain ⟨σ, hσ, hσ_cs⟩ := exists_isMinSumSetCover_coverSize_eq_tauPlus hV hne
      rw [← hσ_cs]
      have heq_cost : sumCoverCost G.toHypergraph σ₀ = sumCoverCost G.toHypergraph σ := by
        rw [isMinSumSetCover_iff_eq_minSumCost.mp hσ₀_opt,
          isMinSumSetCover_iff_eq_minSumCost.mp hσ]
      have heq_cov := (hge_all σ).2 heq_cost
      refine coverSize_le_of_forall σ fun e he => ?_
      by_contra hgt; push Not at hgt
      have hle := edgeCoverPos_le_order hne σ he
      have h1 := edgeCoverPos_pos hne σ he
      let i : Fin G.toHypergraph.order := ⟨edgeCoverPos G.toHypergraph σ e - 1, by omega⟩
      have hpos := effCov_pos_of_edgeCoverPos hV hne σ he i (by dsimp only [i]; omega)
      have hnot : ¬ i.1 < 2 * m := by dsimp only [i]; omega
      rw [heq_cov i, hcov₀ i] at hpos
      simp only [hnot, ↓reduceIte] at hpos
      omega
    · rw [← hcs₀]
      exact coverSize_le_tauPlus hne hσ₀_opt
  exact ⟨hmin, htauP⟩

end BaseCases

section DynamicProgramming

/-- Prefix cost contributed by placing `a` full copies of `R_{q + 1}` (`a * n^{q + 1}` vertices of
effective coverage `2 * n^{q + 1}`) followed by `p - a` full copies of `L` (`2 * (p - a) * n^{q+1}`
vertices of effective coverage `geomSum n (q + 1)`) in `G_{p, q + 1}`. -/
def prefixBlockCost (n p q a : ℕ) : ℕ :=
  a * n ^ (q + 1) * (a * n ^ (q + 1) + 1) * n ^ (q + 1) +
  (p - a) * n ^ (q + 1) * (2 * p * n ^ (q + 1) + 1) * geomSum n (q + 1)

/-- Exact total cost of an ordering of `G_{p, q + 1}` that begins with `a` full copies of
`R_{q + 1}` and `p - a` full copies of `L`, followed by an optimal ordering of the remaining
subhypergraph `G_{a * n, q}`. -/
noncomputable def blockChoiceCost (n p q a : ℕ) : ℕ :=
  prefixBlockCost n p q a +
  (2 * p - a) * n ^ (q + 1) * (2 * a * n ^ (q + 1) * geomSum n q) +
  minSumCost (disjointCopies n (a * n) q).toHypergraph

/-- Explicit expanded formula for `blockChoiceCost n p q a`. -/
theorem blockChoiceCost_eq_formula (n p q a : ℕ) :
    blockChoiceCost n p q a =
      a * n ^ (q + 1) * (a * n ^ (q + 1) + 1) * n ^ (q + 1) +
      (p - a) * n ^ (q + 1) * (2 * p * n ^ (q + 1) + 1) * geomSum n (q + 1) +
      (2 * p - a) * n ^ (q + 1) * (2 * a * n ^ (q + 1) * geomSum n q) +
      minSumCost (disjointCopies n (a * n) q).toHypergraph := by
  rfl

/-- Helper: constructing an explicit ordering of `G_{p, q + 1}` that places `R_{q + 1}^A` first
(`|A| = a`), then `L^{Aᶜ}`, and then follows an optimal ordering of the remaining subhypergraph
achieving `tauPlus(G_{a * n, q})`. -/
private lemma exists_block_ordering {n p q a : ℕ} (hn : 2 ≤ n) (ha : a ≤ p) :
    ∃ σ : VertexOrdering (disjointCopies n p (q + 1)).toHypergraph,
      sumCoverCost (disjointCopies n p (q + 1)).toHypergraph σ = blockChoiceCost n p q a ∧
      coverSize (disjointCopies n p (q + 1)).toHypergraph σ =
        (2 * p - a) * n ^ (q + 1) + tauPlus (disjointCopies n (a * n) q).toHypergraph := by
  classical
  let G := disjointCopies n p (q + 1)
  have hV := toHypergraph_finite_vertexSet G
  have hne := toHypergraph_hasNonemptyEdges G
  have hord : G.toHypergraph.order = p * ((q + 1 + 4) * n ^ (q + 1)) := by
    rw [toHypergraph_order, disjointCopies_card]
  let A : Finset (Fin p) := Finset.univ.filter (fun c : Fin p => c.1 < a)
  have hA_card : A.card = a := by
    have hbij : A = (Finset.range a).attach.image
        (fun x => ⟨x.1, lt_of_lt_of_le (Finset.mem_range.mp x.2) ha⟩) := by
      ext c
      simp only [A, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
        Finset.mem_attach, Subtype.exists, Finset.mem_range]
      constructor
      · intro hc; exact ⟨c.1, hc, rfl⟩
      · rintro ⟨x, hx, hxc⟩; have := congrArg Fin.val hxc; dsimp at this; omega
    rw [hbij, Finset.card_image_of_injective]
    · simp
    · intro x y h; exact Subtype.ext (congrArg Fin.val h)
  let B1 : Finset (Fin p × BVertex n (q + 1)) :=
    Finset.univ.filter (fun u => u.1 ∈ A ∧ u.2.isRightTop)
  let B2 : Finset (Fin p × BVertex n (q + 1)) :=
    Finset.univ.filter (fun u => u.1 ∉ A ∧ u.2.isLeft)
  let Rest : Finset (Fin p × BVertex n (q + 1)) := Finset.univ \ (B1 ∪ B2)
  have hB1_card : B1.card = a * n ^ (q + 1) := by
    have hbij : B1 = A ×ˢ (Finset.univ.filter (fun v : BVertex n (q + 1) => v.isRightTop)) := by
      ext ⟨c, v⟩; simp [B1]
    rw [hbij, Finset.card_product, hA_card]
    congr 1
    rw [← Set.ncard_coe_finset]
    convert topSet_ncard n (q + 1) (Nat.succ_pos q)
    ext v; simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, mem_topSet_iff]
  have hB2_card : B2.card = 2 * (p - a) * n ^ (q + 1) := by
    have hbij : B2 = (Finset.univ \ A) ×ˢ
        (Finset.univ.filter (fun v : BVertex n (q + 1) => v.isLeft)) := by
      ext ⟨c, v⟩; simp [B2]
    rw [hbij, Finset.card_product, Finset.card_sdiff_of_subset (Finset.subset_univ A),
      Finset.card_univ, Fintype.card_fin, hA_card]
    have hL : (Finset.univ.filter (fun v : BVertex n (q + 1) => v.isLeft)).card =
        2 * n ^ (q + 1) := by
      rw [← Set.ncard_coe_finset]
      convert leftSet_ncard n (q + 1)
      ext v; simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
        mem_leftSet_iff]
    rw [hL]; ring
  have hB12_disj : Disjoint B1 B2 := by
    rw [Finset.disjoint_left]
    intro u h1 h2
    exact (Finset.mem_filter.mp h2).2.1 (Finset.mem_filter.mp h1).2.1
  have hB12_card : (B1 ∪ B2).card = (2 * p - a) * n ^ (q + 1) := by
    rw [Finset.card_union_of_disjoint hB12_disj, hB1_card, hB2_card]
    have h1 : 2 * (p - a) + a = 2 * p - a := by omega
    calc a * n ^ (q + 1) + 2 * (p - a) * n ^ (q + 1)
        = (2 * (p - a) + a) * n ^ (q + 1) := by ring
      _ = (2 * p - a) * n ^ (q + 1) := by rw [h1]
  have hk_le : (2 * p - a) * n ^ (q + 1) ≤ G.toHypergraph.order := by
    rw [← hB12_card, toHypergraph_order]
    exact Finset.card_le_univ _
  have hRest_card : Rest.card = G.toHypergraph.order - (2 * p - a) * n ^ (q + 1) := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, hB12_card,
      toHypergraph_order]
  let e1 : { u // u ∈ B1 } ≃ Fin (a * n ^ (q + 1)) :=
    Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hB1_card])
  let e2 : { u // u ∈ B2 } ≃ Fin (2 * (p - a) * n ^ (q + 1)) :=
    Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hB2_card])
  let e3 : { u // u ∈ Rest } ≃ Fin (G.toHypergraph.order - (2 * p - a) * n ^ (q + 1)) :=
    Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hRest_card])
  let k := (2 * p - a) * n ^ (q + 1)
  have hk_sum : a * n ^ (q + 1) + 2 * (p - a) * n ^ (q + 1) = k := by
    rw [← hB1_card, ← hB2_card, ← Finset.card_union_of_disjoint hB12_disj, hB12_card]
  have hk_sum2 : a * n ^ (q + 1) + 2 * ((p - a) * n ^ (q + 1)) = k := by
    calc a * n ^ (q + 1) + 2 * ((p - a) * n ^ (q + 1))
        = a * n ^ (q + 1) + 2 * (p - a) * n ^ (q + 1) := by ring
      _ = k := hk_sum
  let σ₀ : VertexOrdering G.toHypergraph :=
    { toFun := fun v =>
        if h1 : v.1 ∈ B1 then
          ⟨(e1 ⟨v.1, h1⟩).1, by have := (e1 ⟨v.1, h1⟩).2; omega⟩
        else if h2 : v.1 ∈ B2 then
          ⟨a * n ^ (q + 1) + (e2 ⟨v.1, h2⟩).1, by have := (e2 ⟨v.1, h2⟩).2; omega⟩
        else
          have h3 : v.1 ∈ Rest := Finset.mem_sdiff.mpr
            ⟨Finset.mem_univ _, fun hu => (Finset.mem_union.mp hu).elim h1 h2⟩
          ⟨k + (e3 ⟨v.1, h3⟩).1, by have := (e3 ⟨v.1, h3⟩).2; omega⟩
      invFun := fun i =>
        if h1 : i.1 < a * n ^ (q + 1) then ⟨(e1.symm ⟨i.1, h1⟩).1, trivial⟩
        else if h2 : i.1 < k then ⟨(e2.symm ⟨i.1 - a * n ^ (q + 1), by omega⟩).1, trivial⟩
        else ⟨(e3.symm ⟨i.1 - k, by have := i.2; omega⟩).1, trivial⟩
      left_inv := fun v => by
        by_cases h1 : v.1 ∈ B1
        · simp only [h1, ↓reduceDIte]
          have hlt : (e1 ⟨v.1, h1⟩).1 < a * n ^ (q + 1) := (e1 _).2
          simp only [hlt, ↓reduceDIte]
          apply Subtype.ext
          change (e1.symm (e1 ⟨v.1, h1⟩)).1 = v.1
          rw [Equiv.symm_apply_apply]
        · by_cases h2 : v.1 ∈ B2
          · simp only [h1, h2, ↓reduceDIte]
            have hnot1 : ¬ a * n ^ (q + 1) + (e2 ⟨v.1, h2⟩).1 < a * n ^ (q + 1) := by omega
            have hlt2 : a * n ^ (q + 1) + (e2 ⟨v.1, h2⟩).1 < k := by
              have := (e2 ⟨v.1, h2⟩).2; omega
            simp only [hnot1, hlt2, ↓reduceDIte]
            apply Subtype.ext
            have hfin : (⟨a * n ^ (q + 1) + (e2 ⟨v.1, h2⟩).1 - a * n ^ (q + 1), by
                have := (e2 ⟨v.1, h2⟩).2; omega⟩ : Fin (2 * (p - a) * n ^ (q + 1))) =
                e2 ⟨v.1, h2⟩ := Fin.ext (by dsimp; omega)
            change (e2.symm _).1 = v.1
            rw [hfin, Equiv.symm_apply_apply]
          · simp only [h1, h2, ↓reduceDIte]
            have h3 : v.1 ∈ Rest := Finset.mem_sdiff.mpr
              ⟨Finset.mem_univ _, fun hu => (Finset.mem_union.mp hu).elim h1 h2⟩
            have hnot1 : ¬ k + (e3 ⟨v.1, h3⟩).1 < a * n ^ (q + 1) := by omega
            have hnot2 : ¬ k + (e3 ⟨v.1, h3⟩).1 < k := by omega
            simp only [hnot1, hnot2, ↓reduceDIte]
            apply Subtype.ext
            have hfin : (⟨k + (e3 ⟨v.1, h3⟩).1 - k, by
                have := (e3 ⟨v.1, h3⟩).2; omega⟩ : Fin (G.toHypergraph.order - k)) =
                e3 ⟨v.1, h3⟩ := Fin.ext (by dsimp; omega)
            change (e3.symm _).1 = v.1
            rw [hfin, Equiv.symm_apply_apply]
      right_inv := fun i => by
        by_cases h1 : i.1 < a * n ^ (q + 1)
        · simp only [h1, ↓reduceDIte]
          have hmem : (e1.symm ⟨i.1, h1⟩).1 ∈ B1 := (e1.symm _).2
          simp only [hmem, ↓reduceDIte]
          apply Fin.ext; dsimp only
          have hsub : (⟨(e1.symm ⟨i.1, h1⟩).1, hmem⟩ : { u // u ∈ B1 }) = e1.symm ⟨i.1, h1⟩ :=
            Subtype.ext rfl
          rw [hsub, Equiv.apply_symm_apply]
        · by_cases h2 : i.1 < k
          · simp only [h1, h2, ↓reduceDIte]
            have hmem2 : (e2.symm ⟨i.1 - a * n ^ (q + 1), by omega⟩).1 ∈ B2 := (e2.symm _).2
            have hnot1 : (e2.symm ⟨i.1 - a * n ^ (q + 1), by omega⟩).1 ∉ B1 :=
              Finset.disjoint_right.mp hB12_disj hmem2
            simp only [hnot1, hmem2, ↓reduceDIte]
            apply Fin.ext; dsimp only
            have hsub : (⟨(e2.symm ⟨i.1 - a * n ^ (q + 1), by omega⟩).1, hmem2⟩ :
                { u // u ∈ B2 }) = e2.symm ⟨i.1 - a * n ^ (q + 1), by omega⟩ := Subtype.ext rfl
            rw [hsub, Equiv.apply_symm_apply]; dsimp; omega
          · simp only [h1, h2, ↓reduceDIte]
            have hmem3 : (e3.symm ⟨i.1 - k, by have := i.2; omega⟩).1 ∈ Rest := (e3.symm _).2
            have hnot12 := (Finset.mem_sdiff.mp hmem3).2
            have hnot1 : (e3.symm ⟨i.1 - k, by have := i.2; omega⟩).1 ∉ B1 := fun h =>
              hnot12 (Finset.mem_union_left B2 h)
            have hnot2 : (e3.symm ⟨i.1 - k, by have := i.2; omega⟩).1 ∉ B2 := fun h =>
              hnot12 (Finset.mem_union_right B1 h)
            simp only [hnot1, hnot2, ↓reduceDIte]
            apply Fin.ext; dsimp only
            have hsub : (⟨(e3.symm ⟨i.1 - k, by have := i.2; omega⟩).1, hmem3⟩ :
                { u // u ∈ Rest }) = e3.symm ⟨i.1 - k, by have := i.2; omega⟩ := Subtype.ext rfl
            rw [hsub, Equiv.apply_symm_apply]; dsimp; omega }
  have hσ₀_B1 : ∀ u, (σ₀ ⟨u, trivial⟩).1 < a * n ^ (q + 1) ↔ u ∈ B1 := by
    intro u; dsimp only [σ₀, Equiv.coe_fn_mk]
    by_cases h1 : u ∈ B1
    · simp only [h1, ↓reduceDIte, iff_true]; exact (e1 _).2
    · by_cases h2 : u ∈ B2
      · simp only [h1, h2, ↓reduceDIte, iff_false]; omega
      · simp only [h1, h2, ↓reduceDIte, iff_false]; omega
  have hσ₀_B12 : ∀ u, (σ₀ ⟨u, trivial⟩).1 < k ↔ u ∈ B1 ∪ B2 := by
    intro u; dsimp only [σ₀, Equiv.coe_fn_mk]
    by_cases h1 : u ∈ B1
    · simp only [h1, ↓reduceDIte, Finset.mem_union, true_or, iff_true]
      have := (e1 ⟨u, h1⟩).2; omega
    · by_cases h2 : u ∈ B2
      · simp only [h1, h2, ↓reduceDIte, Finset.mem_union, or_true, iff_true]
        have := (e2 ⟨u, h2⟩).2; omega
      · simp only [h1, h2, ↓reduceDIte, Finset.mem_union, or_self, iff_false]; omega
  let S : Set (Fin p × BVertex n (q + 1)) :=
    { u | (u.1 ∈ A ∧ u.2.isRightTop) ∨ (u.1 ∉ A ∧ u.2.isLeft) }
  have hpref_eq : prefixSet G.toHypergraph σ₀ k = S := by
    ext u
    rw [mem_prefixSet_iff (H := G.toHypergraph) (σ := σ₀) (k := k) (v := ⟨u, trivial⟩),
      hσ₀_B12 u]
    simp [B1, B2, S]
  have hcov_B1 : ∀ i : Fin G.toHypergraph.order, i.1 < a * n ^ (q + 1) →
      effCov G.toHypergraph σ₀ i = 2 * n ^ (q + 1) := by
    intro i hi
    have hsub : (⟨(σ₀.symm i : Fin p × BVertex n (q + 1)), trivial⟩ : ↥V(G.toHypergraph)) =
        σ₀.symm i := Subtype.ext rfl
    have hu1 : (σ₀.symm i : Fin p × BVertex n (q + 1)) ∈ B1 := by
      rw [← hσ₀_B1, hsub, Equiv.apply_symm_apply]; exact hi
    have ⟨hcA, hwTop⟩ := (Finset.mem_filter.mp hu1).2
    rw [effCov_toHypergraph_eq_card_laterNeighbors]
    have hall : (G.neighborFinset (σ₀.symm i : Fin p × BVertex n (q + 1))).filter
        (fun w => i.1 < (σ₀ ⟨w, trivial⟩).1) =
        G.neighborFinset (σ₀.symm i : Fin p × BVertex n (q + 1)) := by
      rw [Finset.filter_eq_self]
      intro w hw
      rw [SimpleGraph.mem_neighborFinset] at hw
      dsimp only [G] at hw; rw [disjointCopies_adj_iff] at hw
      have hwNot12 : w ∉ B1 ∪ B2 := by
        rw [Finset.mem_union]; rintro (h1 | h2)
        · exact BGraph_not_adj_right_right
            (BVertex_not_isLeft_of_isRightTop hwTop)
            (BVertex_not_isLeft_of_isRightTop (Finset.mem_filter.mp h1).2.2) hw.2
        · exact (Finset.mem_filter.mp h2).2.1 (hw.1 ▸ hcA)
      have hw_ge : k ≤ (σ₀ ⟨w, trivial⟩).1 := not_lt.mp (fun h => hwNot12 ((hσ₀_B12 w).mp h))
      omega
    rw [hall]
    change G.degree (σ₀.symm i : Fin p × BVertex n (q + 1)) = 2 * n ^ (q + 1)
    dsimp only [G]; rw [disjointCopies_degree]
    cases h : (σ₀.symm i : Fin p × BVertex n (q + 1)).2 with
    | left _ _ => rw [h] at hwTop; cases hwTop
    | right0 _ _ => rw [h] at hwTop; cases hwTop
    | rightPos idx y =>
      rw [h] at hwTop
      have hidx : idx = ⟨q, by omega⟩ := Fin.ext (by
        have : idx.1 + 1 = q + 1 := hwTop; dsimp; omega)
      rw [hidx]
      exact BGraph_degree_top n (q + 1) (Nat.succ_pos q) y
  have hcov_B2 : ∀ i : Fin G.toHypergraph.order, a * n ^ (q + 1) ≤ i.1 → i.1 < k →
      effCov G.toHypergraph σ₀ i = geomSum n (q + 1) := by
    intro i hi1 hi2
    have hsub : (⟨(σ₀.symm i : Fin p × BVertex n (q + 1)), trivial⟩ : ↥V(G.toHypergraph)) =
        σ₀.symm i := Subtype.ext rfl
    have hu12 : (σ₀.symm i : Fin p × BVertex n (q + 1)) ∈ B1 ∪ B2 := by
      rw [← hσ₀_B12, hsub, Equiv.apply_symm_apply]; exact hi2
    have huNot1 : (σ₀.symm i : Fin p × BVertex n (q + 1)) ∉ B1 := by
      rw [← hσ₀_B1, hsub, Equiv.apply_symm_apply]; omega
    have hu2 : (σ₀.symm i : Fin p × BVertex n (q + 1)) ∈ B2 :=
      (Finset.mem_union.mp hu12).resolve_left huNot1
    have ⟨hcNotA, huL⟩ := (Finset.mem_filter.mp hu2).2
    rw [effCov_toHypergraph_eq_card_laterNeighbors]
    have hall : (G.neighborFinset (σ₀.symm i : Fin p × BVertex n (q + 1))).filter
        (fun w => i.1 < (σ₀ ⟨w, trivial⟩).1) =
        G.neighborFinset (σ₀.symm i : Fin p × BVertex n (q + 1)) := by
      rw [Finset.filter_eq_self]
      intro w hw
      rw [SimpleGraph.mem_neighborFinset] at hw
      dsimp only [G] at hw; rw [disjointCopies_adj_iff] at hw
      have hwNot12 : w ∉ B1 ∪ B2 := by
        rw [Finset.mem_union]; rintro (h1 | h2)
        · exact hcNotA (hw.1.symm ▸ (Finset.mem_filter.mp h1).2.1)
        · exact BGraph_not_adj_left_left_aux huL (Finset.mem_filter.mp h2).2.2 hw.2
      have hw_ge : k ≤ (σ₀ ⟨w, trivial⟩).1 := not_lt.mp (fun h => hwNot12 ((hσ₀_B12 w).mp h))
      omega
    rw [hall]
    change G.degree (σ₀.symm i : Fin p × BVertex n (q + 1)) = geomSum n (q + 1)
    dsimp only [G]; rw [disjointCopies_degree]
    cases h : (σ₀.symm i : Fin p × BVertex n (q + 1)).2 with
    | left x b => exact BGraph_degree_left n (q + 1) x b
    | right0 _ _ => rw [h] at huL; cases huL
    | rightPos _ _ => rw [h] at huL; cases huL
  have hprefix_sum :
      ∑ i ∈ Finset.univ.filter (fun i : Fin G.toHypergraph.order => i.1 < k),
        (i.1 + 1) * effCov G.toHypergraph σ₀ i = prefixBlockCost n p q a := by
    have hsplit : Finset.univ.filter (fun i : Fin G.toHypergraph.order => i.1 < k) =
        Finset.univ.filter (fun i : Fin G.toHypergraph.order => i.1 < a * n ^ (q + 1)) ∪
        Finset.univ.filter (fun i : Fin G.toHypergraph.order =>
          a * n ^ (q + 1) ≤ i.1 ∧ i.1 < k) := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]; omega
    have hdisj : Disjoint
        (Finset.univ.filter (fun i : Fin G.toHypergraph.order => i.1 < a * n ^ (q + 1)))
        (Finset.univ.filter (fun i : Fin G.toHypergraph.order =>
          a * n ^ (q + 1) ≤ i.1 ∧ i.1 < k)) := by
      rw [Finset.disjoint_left]; intro i h1 h2
      have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
    rw [hsplit, Finset.sum_union hdisj]
    have hsum1 : ∑ i ∈ Finset.univ.filter (fun i : Fin G.toHypergraph.order => i.1 < a * n ^ (q+1)),
        (i.1 + 1) * effCov G.toHypergraph σ₀ i =
        a * n ^ (q + 1) * (a * n ^ (q + 1) + 1) * n ^ (q + 1) := by
      rw [Finset.sum_congr rfl fun i hi => by rw [hcov_B1 i (Finset.mem_filter.mp hi).2]]
      exact sum_fin_lt_const (by omega)
    have hsum2 : ∑ i ∈ Finset.univ.filter (fun i : Fin G.toHypergraph.order =>
          a * n ^ (q + 1) ≤ i.1 ∧ i.1 < k), (i.1 + 1) * effCov G.toHypergraph σ₀ i =
        (p - a) * n ^ (q + 1) * (2 * p * n ^ (q + 1) + 1) * geomSum n (q + 1) := by
      rw [Finset.sum_congr rfl fun i hi => by
        have := (Finset.mem_filter.mp hi).2; rw [hcov_B2 i this.1 this.2]]
      have hflt : Finset.univ.filter (fun i : Fin G.toHypergraph.order =>
            a * n ^ (q + 1) ≤ i.1 ∧ i.1 < k) =
          Finset.univ.filter (fun i : Fin G.toHypergraph.order =>
            a * n ^ (q + 1) ≤ i.1 ∧ i.1 < a * n ^ (q + 1) + 2 * ((p - a) * n ^ (q + 1))) := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hk_sum2]
      rw [hflt, sum_fin_Ico_const (by omega)]
      have h2p : 2 * (a * n ^ (q + 1)) + 2 * ((p - a) * n ^ (q + 1)) + 1 =
          2 * p * n ^ (q + 1) + 1 := by
        have : a + (p - a) = p := by omega
        calc 2 * (a * n ^ (q + 1)) + 2 * ((p - a) * n ^ (q + 1)) + 1
            = 2 * (a + (p - a)) * n ^ (q + 1) + 1 := by ring
          _ = 2 * p * n ^ (q + 1) + 1 := by rw [this]
      rw [h2p]
    rw [hsum1, hsum2, prefixBlockCost]
  have hV_del := deleteVertices_finite_vertexSet hV (prefixSet G.toHypergraph σ₀ k)
  have hne_del := deleteVertices_hasNonemptyEdges hne (prefixSet G.toHypergraph σ₀ k)
  obtain ⟨τ, hτ_opt, hτ_cs⟩ := exists_isMinSumSetCover_coverSize_eq_tauPlus hV_del hne_del
  let σ := concatTailOrdering hV σ₀ hk_le τ
  let emb0 := deleteCopiesPrefixEmbedding n p q A
  have hdel_eq : deleteVertices G.toHypergraph (prefixSet G.toHypergraph σ₀ k) =
      deleteVertices (disjointCopies n p (q + 1)).toHypergraph S := by
    dsimp only [G]; rw [hpref_eq]
  have hV_S := deleteVertices_finite_vertexSet
    (toHypergraph_finite_vertexSet (disjointCopies n p (q + 1))) S
  have hne_an := toHypergraph_hasNonemptyEdges (disjointCopies n (A.card * n) q)
  have hdel_size : (deleteVertices G.toHypergraph (prefixSet G.toHypergraph σ₀ k)).size =
      2 * a * n ^ (q + 1) * geomSum n q := by
    rw [hdel_eq, ← emb0.size_eq, toHypergraph_size_eq,
      disjointCopies_edgeFinset_card, hA_card, pow_succ]
    ring
  have hdel_min : minSumCost (deleteVertices G.toHypergraph (prefixSet G.toHypergraph σ₀ k)) =
      minSumCost (disjointCopies n (a * n) q).toHypergraph := by
    rw [hdel_eq, ← emb0.minSumCost_eq hV_S hne_an, hA_card]
  have hdel_tauP : tauPlus (deleteVertices G.toHypergraph (prefixSet G.toHypergraph σ₀ k)) =
      tauPlus (disjointCopies n (a * n) q).toHypergraph := by
    rw [hdel_eq, ← emb0.tauPlus_eq hV_S hne_an, hA_card]
  refine ⟨σ, ?_, ?_⟩
  · dsimp only [σ]
    rw [sumCoverCost_concatTailOrdering hV hne σ₀ hk_le τ, hprefix_sum, hdel_size,
      isMinSumSetCover_iff_eq_minSumCost.mp hτ_opt, hdel_min, blockChoiceCost]
  · by_cases ha0 : a = 0
    · subst ha0
      have h0n : 0 * n = 0 := zero_mul n
      have htau0 : tauPlus (disjointCopies n (0 * n) q).toHypergraph = 0 := by
        rw [h0n]; exact disjointCopies_p_zero_tauPlus n q
      rw [htau0, add_zero]
      have hE_empty : E(deleteVertices G.toHypergraph (prefixSet G.toHypergraph σ₀ k)) = ∅ := by
        let H_del := deleteVertices G.toHypergraph (prefixSet G.toHypergraph σ₀ k)
        have hsz : H_del.size = 0 := by rw [hdel_size]; simp
        exact (Set.ncard_eq_zero (H_del.finite_edgeSet_of_finite_vertexSet hV_del)).mp hsz
      apply le_antisymm
      · refine coverSize_le_of_forall σ fun e he => ?_
        have hnot_disj : ¬ Disjoint e (prefixSet G.toHypergraph σ₀ k) := fun hdisj => by
          have : e ∈ E(deleteVertices G.toHypergraph (prefixSet G.toHypergraph σ₀ k)) :=
            mem_deleteVertices_edgeSet_iff.mpr ⟨he, hdisj⟩
          rw [hE_empty] at this; exact this
        rw [Set.not_disjoint_iff] at hnot_disj
        rcases hnot_disj with ⟨x, hxe, hxpref⟩
        have hx_lt : (σ₀ ⟨x, trivial⟩).1 < k :=
          (mem_prefixSet_iff (H := G.toHypergraph) (σ := σ₀) (k := k)
            (v := ⟨x, trivial⟩)).mp hxpref
        let j : Fin G.toHypergraph.order := σ₀ ⟨x, trivial⟩
        have hsymm : (σ.symm j : Fin p × BVertex n (q + 1)) = x := by
          have h1 := concatTailOrdering_symm_lt hV σ₀ hk_le τ hx_lt
          change (σ.symm j : Fin p × BVertex n (q + 1)) =
            (σ₀.symm j : Fin p × BVertex n (q + 1)) at h1
          rw [h1]
          dsimp only [j]
          rw [Equiv.symm_apply_apply]
        have hle := edgeCoverPos_le_of_mem σ (e := e) (v := σ.symm j) (by rw [hsymm]; exact hxe)
        rw [Equiv.apply_symm_apply] at hle
        exact le_trans hle hx_lt
      · by_cases hp0 : p = 0
        · subst hp0; simp
        · have hk_pos : 0 < k := by
            have hp1 : 1 ≤ p := Nat.pos_of_ne_zero hp0
            have hpow : 1 ≤ n ^ (q + 1) := Nat.one_le_pow (q + 1) n (by omega)
            have h2p : 2 * p - 0 = 2 * p := by omega
            dsimp only [k]; rw [h2p]; nlinarith
          let i_last : Fin G.toHypergraph.order := ⟨k - 1, by omega⟩
          have hpos : 0 < effCov G.toHypergraph σ i_last := by
            rw [effCov_concatTailOrdering_lt hV hne σ₀ hk_le τ (by dsimp only [i_last]; omega),
              hcov_B2 i_last (by dsimp only [i_last]; omega) (by dsimp only [i_last]; omega)]
            exact geomSum_pos n (q + 1)
          obtain ⟨e, he, hpos_e⟩ := exists_edge_of_effCov_pos hV hne σ i_last hpos
          have hle := edgeCoverPos_le_coverSize hV σ he
          dsimp only [G] at hle hpos_e
          dsimp only [i_last] at hpos_e
          omega
    · have hE_ne : E(deleteVertices G.toHypergraph (prefixSet G.toHypergraph σ₀ k)).Nonempty := by
        let H_del := deleteVertices G.toHypergraph (prefixSet G.toHypergraph σ₀ k)
        refine (Set.ncard_pos (H_del.finite_edgeSet_of_finite_vertexSet hV_del)).mp ?_
        change 0 < H_del.size
        rw [hdel_size]
        have h1 : 0 < n ^ (q + 1) := Nat.pow_pos (by omega)
        have h2 := geomSum_pos n q
        positivity
      dsimp only [σ]
      rw [coverSize_concatTailOrdering hV hne σ₀ hk_le τ hE_ne, hτ_cs, hdel_tauP]

/-- **One-layer DP characterization of `G_{p, q + 1}`** (`2 ≤ n`):
1. `minSumCost(G_{p, q + 1}) ≤ blockChoiceCost n p q a` for every `a ≤ p`;
2. Every optimal ordering `σ` of `G_{p, q + 1}` yields some `a ≤ p` with
   `minSumCost(G_{p, q + 1}) = blockChoiceCost n p q a` and
   `coverSize(σ) ≤ (2 p - a) n^{q + 1} + tauPlus(G_{a n, q})`;
3. Conversely, for any `a ≤ p` achieving `blockChoiceCost n p q a = minSumCost(G_{p, q + 1})`,
   `(2 p - a) n^{q + 1} + tauPlus(G_{a n, q}) ≤ tauPlus(G_{p, q + 1})`. -/
theorem disjointCopies_succ_dp {n p q : ℕ} (hn : 2 ≤ n) :
    (∀ a ≤ p, minSumCost (disjointCopies n p (q + 1)).toHypergraph ≤ blockChoiceCost n p q a) ∧
    (∀ σ : VertexOrdering (disjointCopies n p (q + 1)).toHypergraph,
      IsMinSumSetCover (disjointCopies n p (q + 1)).toHypergraph σ →
      ∃ a ≤ p,
        minSumCost (disjointCopies n p (q + 1)).toHypergraph = blockChoiceCost n p q a ∧
        coverSize (disjointCopies n p (q + 1)).toHypergraph σ ≤
          (2 * p - a) * n ^ (q + 1) + tauPlus (disjointCopies n (a * n) q).toHypergraph) ∧
    (∀ a ≤ p,
      blockChoiceCost n p q a = minSumCost (disjointCopies n p (q + 1)).toHypergraph →
      (2 * p - a) * n ^ (q + 1) + tauPlus (disjointCopies n (a * n) q).toHypergraph ≤
        tauPlus (disjointCopies n p (q + 1)).toHypergraph) := by
  classical
  let G := disjointCopies n p (q + 1)
  have hV := toHypergraph_finite_vertexSet G
  have hne := toHypergraph_hasNonemptyEdges G
  refine ⟨?_, ?_, ?_⟩
  · intro a ha
    obtain ⟨σ, hcost, -⟩ := exists_block_ordering (n := n) (p := p) (q := q) (a := a) hn ha
    rw [← hcost]
    exact minSumCost_le _ σ
  · intro σ hσ
    obtain ⟨A, hcov1, hcov2, hpref⟩ :=
      disjointCopies_opt_prefix_blocks hn (Nat.succ_pos q) hσ
    set a := A.card
    have ha : a ≤ p := by
      calc a ≤ (Finset.univ : Finset (Fin p)).card := Finset.card_le_univ A
        _ = p := Fintype.card_fin p
    let k := (2 * p - a) * n ^ (q + 1)
    have hord : G.toHypergraph.order = p * ((q + 1 + 4) * n ^ (q + 1)) := by
      rw [toHypergraph_order, disjointCopies_card]
    have ha_le_k : a * n ^ (q + 1) ≤ k :=
      Nat.mul_le_mul_right _ (by omega)
    have hk_le : k ≤ G.toHypergraph.order := by
      rw [hord]
      have h2p : 2 * p - a ≤ p * (q + 1 + 4) := by
        have : 2 * p ≤ p * (q + 1 + 4) := by nlinarith
        omega
      calc (2 * p - a) * n ^ (q + 1)
          ≤ (p * (q + 1 + 4)) * n ^ (q + 1) := Nat.mul_le_mul_right _ h2p
        _ = p * ((q + 1 + 4) * n ^ (q + 1)) := by ring
    have hkeq : a * n ^ (q + 1) + 2 * ((p - a) * n ^ (q + 1)) = k := by
      dsimp only [k]
      have : a + 2 * (p - a) = 2 * p - a := by omega
      calc a * n ^ (q + 1) + 2 * ((p - a) * n ^ (q + 1))
          = (a + 2 * (p - a)) * n ^ (q + 1) := by ring
        _ = (2 * p - a) * n ^ (q + 1) := by rw [this]
    have hprefix_sum :
        ∑ i ∈ Finset.univ.filter (fun i : Fin G.toHypergraph.order => i.1 < k),
          (i.1 + 1) * effCov G.toHypergraph σ i = prefixBlockCost n p q a := by
      have hsplit : Finset.univ.filter (fun i : Fin G.toHypergraph.order => i.1 < k) =
          Finset.univ.filter (fun i : Fin G.toHypergraph.order => i.1 < a * n ^ (q + 1)) ∪
          Finset.univ.filter (fun i : Fin G.toHypergraph.order =>
            a * n ^ (q + 1) ≤ i.1 ∧ i.1 < k) := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]; omega
      have hdisj : Disjoint
          (Finset.univ.filter (fun i : Fin G.toHypergraph.order => i.1 < a * n ^ (q + 1)))
          (Finset.univ.filter (fun i : Fin G.toHypergraph.order =>
            a * n ^ (q + 1) ≤ i.1 ∧ i.1 < k)) := by
        rw [Finset.disjoint_left]; intro i h1 h2
        have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
      rw [hsplit, Finset.sum_union hdisj]
      have hsum1 : ∑ i ∈ Finset.univ.filter (fun i : Fin G.toHypergraph.order =>
            i.1 < a * n ^ (q + 1)), (i.1 + 1) * effCov G.toHypergraph σ i =
          a * n ^ (q + 1) * (a * n ^ (q + 1) + 1) * n ^ (q + 1) := by
        rw [Finset.sum_congr rfl fun i hi => by rw [hcov1 i (Finset.mem_filter.mp hi).2]]
        exact sum_fin_lt_const (ha_le_k.trans hk_le)
      have hsum2 : ∑ i ∈ Finset.univ.filter (fun i : Fin G.toHypergraph.order =>
            a * n ^ (q + 1) ≤ i.1 ∧ i.1 < k), (i.1 + 1) * effCov G.toHypergraph σ i =
          (p - a) * n ^ (q + 1) * (2 * p * n ^ (q + 1) + 1) * geomSum n (q + 1) := by
        rw [Finset.sum_congr rfl fun i hi => by
          have := (Finset.mem_filter.mp hi).2; rw [hcov2 i this.1 this.2]]
        have hflt : Finset.univ.filter (fun i : Fin G.toHypergraph.order =>
              a * n ^ (q + 1) ≤ i.1 ∧ i.1 < k) =
            Finset.univ.filter (fun i : Fin G.toHypergraph.order =>
              a * n ^ (q + 1) ≤ i.1 ∧ i.1 < a * n ^ (q + 1) + 2 * ((p - a) * n ^ (q + 1))) := by
          ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hkeq]
        rw [hflt, sum_fin_Ico_const (by omega)]
        have h2p : 2 * (a * n ^ (q + 1)) + 2 * ((p - a) * n ^ (q + 1)) + 1 =
            2 * p * n ^ (q + 1) + 1 := by
          have : a + (p - a) = p := by omega
          calc 2 * (a * n ^ (q + 1)) + 2 * ((p - a) * n ^ (q + 1)) + 1
              = 2 * (a + (p - a)) * n ^ (q + 1) + 1 := by ring
            _ = 2 * p * n ^ (q + 1) + 1 := by rw [this]
        rw [h2p]
      rw [hsum1, hsum2, prefixBlockCost]
    let S : Set (Fin p × BVertex n (q + 1)) :=
      { u | (u.1 ∈ A ∧ u.2.isRightTop) ∨ (u.1 ∉ A ∧ u.2.isLeft) }
    have hdel_eq : deleteVertices G.toHypergraph (prefixSet G.toHypergraph σ k) =
        deleteVertices (disjointCopies n p (q + 1)).toHypergraph S := by
      dsimp only [G]; rw [hpref]
    let emb0 := deleteCopiesPrefixEmbedding n p q A
    have hV_S := deleteVertices_finite_vertexSet
      (toHypergraph_finite_vertexSet (disjointCopies n p (q + 1))) S
    have hne_an := toHypergraph_hasNonemptyEdges (disjointCopies n (A.card * n) q)
    have hdel_size : (deleteVertices G.toHypergraph (prefixSet G.toHypergraph σ k)).size =
        2 * a * n ^ (q + 1) * geomSum n q := by
      rw [hdel_eq, ← emb0.size_eq, toHypergraph_size_eq,
        disjointCopies_edgeFinset_card, pow_succ]
      ring
    have hdel_min : minSumCost (deleteVertices G.toHypergraph (prefixSet G.toHypergraph σ k)) =
        minSumCost (disjointCopies n (a * n) q).toHypergraph := by
      rw [hdel_eq, ← emb0.minSumCost_eq hV_S hne_an]
    have hdel_tauP : tauPlus (deleteVertices G.toHypergraph (prefixSet G.toHypergraph σ k)) =
        tauPlus (disjointCopies n (a * n) q).toHypergraph := by
      rw [hdel_eq, ← emb0.tauPlus_eq hV_S hne_an]
    have htail_opt : IsMinSumSetCover (deleteVertices G.toHypergraph (prefixSet G.toHypergraph σ k))
        (tailOrdering hV σ hk_le) := isMinSumSetCover_tailOrdering hV hne hσ hk_le
    refine ⟨a, ha, ?_, ?_⟩
    · rw [← isMinSumSetCover_iff_eq_minSumCost.mp hσ, sumCoverCost_split hV hne σ hk_le,
        hprefix_sum, hdel_size, isMinSumSetCover_iff_eq_minSumCost.mp htail_opt, hdel_min,
        blockChoiceCost]
    · by_cases hE_ne : E(deleteVertices G.toHypergraph (prefixSet G.toHypergraph σ k)).Nonempty
      · rw [coverSize_tailOrdering hV hne σ hk_le hE_ne]
        have hle := coverSize_le_tauPlus (deleteVertices_hasNonemptyEdges hne _) htail_opt
        rw [hdel_tauP] at hle
        exact Nat.add_le_add_left hle k
      · have hE_empty : E(deleteVertices G.toHypergraph (prefixSet G.toHypergraph σ k)) = ∅ :=
          Set.not_nonempty_iff_eq_empty.mp hE_ne
        have hcs_le : coverSize G.toHypergraph σ ≤ k := by
          refine coverSize_le_of_forall σ fun e he => ?_
          have hnot_disj : ¬ Disjoint e (prefixSet G.toHypergraph σ k) := fun hdisj => by
            have : e ∈ E(deleteVertices G.toHypergraph (prefixSet G.toHypergraph σ k)) :=
              mem_deleteVertices_edgeSet_iff.mpr ⟨he, hdisj⟩
            rw [hE_empty] at this; exact this
          rw [Set.not_disjoint_iff] at hnot_disj
          rcases hnot_disj with ⟨x, hxe, hxpref⟩
          have hx_lt : (σ ⟨x, trivial⟩).1 < k :=
            (mem_prefixSet_iff (H := G.toHypergraph) (σ := σ) (k := k)
              (v := ⟨x, trivial⟩)).mp hxpref
          have hle := edgeCoverPos_le_of_mem σ (v := ⟨x, trivial⟩) hxe
          omega
        exact hcs_le.trans (Nat.le_add_right k _)
  · intro a ha hmin
    obtain ⟨σ, hcost, hcs⟩ := exists_block_ordering (n := n) (p := p) (q := q) (a := a) hn ha
    have hσ_opt : IsMinSumSetCover (disjointCopies n p (q + 1)).toHypergraph σ := by
      rw [isMinSumSetCover_iff_eq_minSumCost, hcost, hmin]
    rw [← hcs]
    exact coverSize_le_tauPlus hne hσ_opt

/-- **Strict submodularity of `blockChoiceCost` in `(p, a)`** (`2 ≤ n`):
for `p₁ < p₂` and `a₂ < a₁ ≤ p₁`,
`blockChoiceCost n p₁ q a₂ + blockChoiceCost n p₂ q a₁ <
 blockChoiceCost n p₁ q a₁ + blockChoiceCost n p₂ q a₂`. -/
theorem blockChoiceCost_strict_submodular {n p₁ p₂ q a₁ a₂ : ℕ} (hn : 2 ≤ n)
    (hp : p₁ < p₂) (ha : a₂ < a₁) (ha₁ : a₁ ≤ p₁) :
    blockChoiceCost n p₁ q a₂ + blockChoiceCost n p₂ q a₁ <
      blockChoiceCost n p₁ q a₁ + blockChoiceCost n p₂ q a₂ := by
  unfold blockChoiceCost prefixBlockCost
  have hgeom : geomSum n (q + 1) = 1 + n * geomSum n q := geomSum_succ_shift n q
  have hpow : 0 < n ^ (q + 1) := Nat.pow_pos (by omega)
  have hgs : 0 < geomSum n q := geomSum_pos n q
  zify [ha₁, show a₂ ≤ p₁ by omega, show a₁ ≤ p₂ by omega, show a₂ ≤ p₂ by omega,
    show a₁ ≤ 2 * p₁ by omega, show a₂ ≤ 2 * p₁ by omega,
    show a₁ ≤ 2 * p₂ by omega, show a₂ ≤ 2 * p₂ by omega]
  rw [hgeom]
  push_cast
  have hdiff :
      ((a₁ : ℤ) * (n : ℤ) ^ (q + 1) * ((a₁ : ℤ) * (n : ℤ) ^ (q + 1) + 1) * (n : ℤ) ^ (q + 1) +
        ((p₁ : ℤ) - a₁) * (n : ℤ) ^ (q + 1) * (2 * (p₁ : ℤ) * (n : ℤ) ^ (q + 1) + 1) *
          (1 + (n : ℤ) * (geomSum n q : ℤ)) +
        (2 * (p₁ : ℤ) - a₁) * (n : ℤ) ^ (q + 1) *
          (2 * (a₁ : ℤ) * (n : ℤ) ^ (q + 1) * (geomSum n q : ℤ)) +
        (minSumCost (disjointCopies n (a₁ * n) q).toHypergraph : ℤ) +
      ((a₂ : ℤ) * (n : ℤ) ^ (q + 1) * ((a₂ : ℤ) * (n : ℤ) ^ (q + 1) + 1) * (n : ℤ) ^ (q + 1) +
        ((p₂ : ℤ) - a₂) * (n : ℤ) ^ (q + 1) * (2 * (p₂ : ℤ) * (n : ℤ) ^ (q + 1) + 1) *
          (1 + (n : ℤ) * (geomSum n q : ℤ)) +
        (2 * (p₂ : ℤ) - a₂) * (n : ℤ) ^ (q + 1) *
          (2 * (a₂ : ℤ) * (n : ℤ) ^ (q + 1) * (geomSum n q : ℤ)) +
        (minSumCost (disjointCopies n (a₂ * n) q).toHypergraph : ℤ))) -
      ((a₂ : ℤ) * (n : ℤ) ^ (q + 1) * ((a₂ : ℤ) * (n : ℤ) ^ (q + 1) + 1) * (n : ℤ) ^ (q + 1) +
        ((p₁ : ℤ) - a₂) * (n : ℤ) ^ (q + 1) * (2 * (p₁ : ℤ) * (n : ℤ) ^ (q + 1) + 1) *
          (1 + (n : ℤ) * (geomSum n q : ℤ)) +
        (2 * (p₁ : ℤ) - a₂) * (n : ℤ) ^ (q + 1) *
          (2 * (a₂ : ℤ) * (n : ℤ) ^ (q + 1) * (geomSum n q : ℤ)) +
        (minSumCost (disjointCopies n (a₂ * n) q).toHypergraph : ℤ) +
      ((a₁ : ℤ) * (n : ℤ) ^ (q + 1) * ((a₁ : ℤ) * (n : ℤ) ^ (q + 1) + 1) * (n : ℤ) ^ (q + 1) +
        ((p₂ : ℤ) - a₁) * (n : ℤ) ^ (q + 1) * (2 * (p₂ : ℤ) * (n : ℤ) ^ (q + 1) + 1) *
          (1 + (n : ℤ) * (geomSum n q : ℤ)) +
        (2 * (p₂ : ℤ) - a₁) * (n : ℤ) ^ (q + 1) *
          (2 * (a₁ : ℤ) * (n : ℤ) ^ (q + 1) * (geomSum n q : ℤ)) +
        (minSumCost (disjointCopies n (a₁ * n) q).toHypergraph : ℤ))) =
      2 * ((p₂ : ℤ) - p₁) * ((a₁ : ℤ) - a₂) * ((n : ℤ) ^ (q + 1)) ^ 2 *
        (((n : ℤ) - 2) * (geomSum n q : ℤ) + 1) := by ring
  have hpos1 : (0 : ℤ) < (p₂ : ℤ) - p₁ := by omega
  have hpos2 : (0 : ℤ) < (a₁ : ℤ) - a₂ := by omega
  have hpos3 : (0 : ℤ) < ((n : ℤ) ^ (q + 1)) ^ 2 := by positivity
  have hpos4 : (0 : ℤ) < ((n : ℤ) - 2) * (geomSum n q : ℤ) + 1 := by
    have : (0 : ℤ) ≤ ((n : ℤ) - 2) * (geomSum n q : ℤ) :=
      mul_nonneg (by omega) (by positivity)
    linarith
  have hprod : (0 : ℤ) < 2 * ((p₂ : ℤ) - p₁) * ((a₁ : ℤ) - a₂) * ((n : ℤ) ^ (q + 1)) ^ 2 *
      (((n : ℤ) - 2) * (geomSum n q : ℤ) + 1) := by positivity
  linarith

/-- **Monotonicity of `tauPlus(G_{p, q})` in `p`** (`2 ≤ n`): whenever `p₁ ≤ p₂`,
`tauPlus(G_{p₁, q}) + 2 * (p₂ - p₁) * n ^ q ≤ tauPlus(G_{p₂, q})`. -/
theorem disjointCopies_tauPlus_mono_p {n : ℕ} (hn : 2 ≤ n) :
    ∀ (q p₁ p₂ : ℕ), p₁ ≤ p₂ →
      tauPlus (disjointCopies n p₁ q).toHypergraph + 2 * (p₂ - p₁) * n ^ q ≤
        tauPlus (disjointCopies n p₂ q).toHypergraph := by
  intro q
  induction q with
  | zero =>
    intro p₁ p₂ hp
    rw [(disjointCopies_zero_minSumCost_and_tauPlus n p₁).2,
      (disjointCopies_zero_minSumCost_and_tauPlus n p₂).2, pow_zero, mul_one]
    omega
  | succ q ih =>
    intro p₁ p₂ hp
    rcases eq_or_lt_of_le hp with rfl | hlt
    · simp
    · have hV₁ := toHypergraph_finite_vertexSet (disjointCopies n p₁ (q + 1))
      have hne₁ := toHypergraph_hasNonemptyEdges (disjointCopies n p₁ (q + 1))
      have hV₂ := toHypergraph_finite_vertexSet (disjointCopies n p₂ (q + 1))
      obtain ⟨σ₁, hσ₁_opt, hσ₁_cs⟩ := exists_isMinSumSetCover_coverSize_eq_tauPlus hV₁ hne₁
      obtain ⟨σ₂, hσ₂_opt⟩ := exists_isMinSumSetCover hV₂
      have hdp₁ := disjointCopies_succ_dp (n := n) (p := p₁) (q := q) hn
      have hdp₂ := disjointCopies_succ_dp (n := n) (p := p₂) (q := q) hn
      obtain ⟨a₁, ha₁_le, hmin₁, hcs₁_le⟩ := hdp₁.2.1 σ₁ hσ₁_opt
      obtain ⟨a₂, ha₂_le, hmin₂, -⟩ := hdp₂.2.1 σ₂ hσ₂_opt
      have ha_le : a₁ ≤ a₂ := by
        by_contra hgt; push Not at hgt
        have hsub := blockChoiceCost_strict_submodular (n := n) (q := q) hn hlt hgt ha₁_le
        have h1 : blockChoiceCost n p₁ q a₁ ≤ blockChoiceCost n p₁ q a₂ := by
          rw [← hmin₁]; exact hdp₁.1 a₂ (by omega)
        have h2 : blockChoiceCost n p₂ q a₂ ≤ blockChoiceCost n p₂ q a₁ := by
          rw [← hmin₂]; exact hdp₂.1 a₁ (by omega)
        omega
      have htau₂_ge := hdp₂.2.2 a₂ ha₂_le hmin₂.symm
      have hih := ih (a₁ * n) (a₂ * n) (Nat.mul_le_mul_right n ha_le)
      have hsub_n : (a₂ * n - a₁ * n) * n ^ q = (a₂ - a₁) * n ^ (q + 1) := by
        rw [← Nat.sub_mul, pow_succ]
        ring
      have hsub_coeff : (2 * p₁ - a₁) + 2 * (p₂ - p₁) ≤ (2 * p₂ - a₂) + 2 * (a₂ - a₁) := by
        omega
      have hstep : (2 * p₁ - a₁) * n ^ (q + 1) + 2 * (p₂ - p₁) * n ^ (q + 1) ≤
          (2 * p₂ - a₂) * n ^ (q + 1) + 2 * (a₂ - a₁) * n ^ (q + 1) := by
        calc (2 * p₁ - a₁) * n ^ (q + 1) + 2 * (p₂ - p₁) * n ^ (q + 1)
            = ((2 * p₁ - a₁) + 2 * (p₂ - p₁)) * n ^ (q + 1) := by ring
          _ ≤ ((2 * p₂ - a₂) + 2 * (a₂ - a₁)) * n ^ (q + 1) :=
              Nat.mul_le_mul_right _ hsub_coeff
          _ = (2 * p₂ - a₂) * n ^ (q + 1) + 2 * (a₂ - a₁) * n ^ (q + 1) := by ring
      have hih' : tauPlus (disjointCopies n (a₁ * n) q).toHypergraph +
            2 * (a₂ - a₁) * n ^ (q + 1) ≤
          tauPlus (disjointCopies n (a₂ * n) q).toHypergraph := by
        calc tauPlus (disjointCopies n (a₁ * n) q).toHypergraph + 2 * (a₂ - a₁) * n ^ (q + 1)
            = tauPlus (disjointCopies n (a₁ * n) q).toHypergraph +
                2 * ((a₂ - a₁) * n ^ (q + 1)) := by ring
          _ = tauPlus (disjointCopies n (a₁ * n) q).toHypergraph +
                2 * ((a₂ * n - a₁ * n) * n ^ q) := by rw [hsub_n]
          _ = tauPlus (disjointCopies n (a₁ * n) q).toHypergraph +
                2 * (a₂ * n - a₁ * n) * n ^ q := by ring
          _ ≤ tauPlus (disjointCopies n (a₂ * n) q).toHypergraph := hih
      omega

end DynamicProgramming

end Papers.arxiv_2605_21920
