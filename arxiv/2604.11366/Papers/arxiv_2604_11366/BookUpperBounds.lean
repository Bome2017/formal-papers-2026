/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiamiao Zhao, Xin Cheng, Cheng Chi, Ervin
   Győri, Casey Tompkins, Yichen Wang, "The Turán number of the Cartesian product of a star and an
   edge", arXiv:2604.11366v1, https://arxiv.org/abs/2604.11366. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.ExtremalGraphTheory.FourCycleExtremal
public import PaperLib.Combinatorics.ExtremalGraphTheory.SpiderTuran
public import PaperLib.Combinatorics.SimpleGraph.MatchingNumber
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Papers.arxiv_2604_11366.Defs

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Combinatorial Upper Bounds on $C_4$ Counts in $B_t$-Free Graphs (`arXiv:2604.11366v1`, §3)

This module formalizes the combinatorial parts of Section 3 of
*The Turán number of the Cartesian product of a star and an edge* (`arXiv:2604.11366v1`):

1. **Auxiliary pair graph matching bound and general $C_4$ upper bound**:
   - `matchingNumber_auxPairGraph_le`: $\nu(G_{uv}) \le t - 1$ for every edge $uv$ of a $B_t$-free
     graph $G$ ($t \ge 1$).
   - `four_mul_card_fourCycles_le`, `four_mul_goodFourCycleCount_le`:
     $4 N(C_4, G) \le 4 |C_4(G)| \le (t - 1) \sum_{u} d(u)^2$.
2. **Refined structure of $G_{uv}$ for $B_2$-free graphs**:
   - `matchingNumber_auxPairGraph_le_one` and the star-or-$K_3$ structure of graphs with matching
     number at most $1$.
   - Neighborhood partition $N(u) = N_1(u) \sqcup N_2(u)$ via $L'_{u \setminus v}$
     (`leftOnlySupport`), `leftOnlySupport_subset_N₁`, `disjoint_leftOnlySupport`, and
     `eight_mul_goodFourCycleCount_le`.

The asymptotic and greedy-deletion theorems (`eventually_extremalNumber_bookCycleGraph_le_...`,
`eventually_card_edgeFinset_le_of_minDegree_ge_...`, and Theorem 1.2) live in
`Papers/arxiv_2604_11366/BookTwoMinDegree.lean`.

## Source correspondence

* `cla: 315`: `matchingNumber_auxPairGraph_le`, `four_mul_card_fourCycles_le`,
  `four_mul_goodFourCycleCount_le`
* `twoind`: `matchingNumber_auxPairGraph_le_one`
* `cla: 322`: `leftOnlySupport_subset_N₁`
* `cla: 323`: `disjoint_leftOnlySupport`
* `lem: with large min degree` (combinatorial part): `eight_mul_goodFourCycleCount_le`
-/

public section

open Finset
open scoped SimpleGraph

namespace Papers.arxiv_2604_11366

/-! ### General $B_t$-Free Auxiliary Pair Graph and $4 N(C_4, G)$ Upper Bound -/

section GeneralFourCycleUpper

/-- For any $t \in \mathbb{N}$, if $G$ is $B_t$-free and $uv \in E(G)$, then the auxiliary pair
graph $G_{uv}$ has matching number at most $t - 1$. -/
theorem matchingNumber_auxPairGraph_le {V : Type*} [Finite V] {G : SimpleGraph V} {t : ℕ}
    (hfree : (bookCycleGraph t).Free G) {u v : V} (huv : G.Adj u v) :
    (auxPairGraph G u v).matchingNumber ≤ t - 1 := by
  classical
  suffices hlt : (auxPairGraph G u v).matchingNumber < t by omega
  rw [SimpleGraph.matchingNumber_lt_iff, SimpleGraph.cliqueUnion_two_isContained_iff]
  rintro ⟨f, g, hf, hg, hfg, hadj⟩
  let cond : Fin t → Prop := fun i ↦ G.Adj u (f i) ∧ f i ≠ v ∧ G.Adj v (g i) ∧ g i ≠ u
  let x : Fin t → V := fun i ↦ if cond i then f i else g i
  let y : Fin t → V := fun i ↦ if cond i then g i else f i
  have hxy_prop : ∀ i : Fin t,
      G.Adj (x i) (y i) ∧ G.Adj u (x i) ∧ x i ≠ v ∧ G.Adj v (y i) ∧ y i ≠ u := fun i ↦ by
    obtain ⟨hadj_i, h1 | h2⟩ := auxPairGraph_adj.mp (hadj i)
    · have hc : cond i := h1
      simpa [x, y, hc] using ⟨hadj_i, hc.1, hc.2.1, hc.2.2.1, hc.2.2.2⟩
    · by_cases hc : cond i
      · simpa [x, y, hc] using ⟨hadj_i, hc.1, hc.2.1, hc.2.2.1, hc.2.2.2⟩
      · simpa [x, y, hc] using ⟨hadj_i.symm, h2.2.2.1, h2.2.2.2, h2.1, h2.2.1⟩
  have hmem_pair : ∀ i : Fin t, (x i = f i ∧ y i = g i) ∨ (x i = g i ∧ y i = f i) := fun i ↦ by
    by_cases hc : cond i <;> simp [x, y, hc]
  have hdisj_idx : ∀ {i j : Fin t}, i ≠ j →
      f i ≠ f j ∧ f i ≠ g j ∧ g i ≠ f j ∧ g i ≠ g j := fun {i j} hne ↦
    ⟨hf.ne hne, hfg i j, (hfg j i).symm, hg.ne hne⟩
  have hx_inj : Function.Injective x := fun i j hij ↦ by
    by_contra hne
    obtain ⟨h1, h2, h3, h4⟩ := hdisj_idx hne
    rcases hmem_pair i with ⟨hx1, -⟩ | ⟨hx1, -⟩ <;>
      rcases hmem_pair j with ⟨hx2, -⟩ | ⟨hx2, -⟩ <;> simp_all
  have hy_inj : Function.Injective y := fun i j hij ↦ by
    by_contra hne
    obtain ⟨h1, h2, h3, h4⟩ := hdisj_idx hne
    rcases hmem_pair i with ⟨-, hy1⟩ | ⟨-, hy1⟩ <;>
      rcases hmem_pair j with ⟨-, hy2⟩ | ⟨-, hy2⟩ <;> simp_all
  have hxy_disj : ∀ j k : Fin t, x j ≠ y k := fun j k hjk ↦ by
    by_cases heq : j = k
    · subst heq; exact (hxy_prop j).1.ne hjk
    · obtain ⟨h1, h2, h3, h4⟩ := hdisj_idx heq
      rcases hmem_pair j with ⟨hx1, -⟩ | ⟨hx1, -⟩ <;>
        rcases hmem_pair k with ⟨-, hy2⟩ | ⟨-, hy2⟩ <;> simp_all
  exact hfree ⟨copyBookCycleGraph u v x y huv hx_inj hy_inj
    (fun k ↦ (hxy_prop k).2.1.ne) (fun k ↦ (hxy_prop k).2.2.1.symm)
    (fun k ↦ (hxy_prop k).2.2.2.2.symm) (fun k ↦ (hxy_prop k).2.2.2.1.ne)
    hxy_disj (fun k ↦ (hxy_prop k).2.1) (fun k ↦ (hxy_prop k).1)
    (fun k ↦ (hxy_prop k).2.2.2.1.symm)⟩

/-- Every $C_4$ containing the edge $uv$ arises as `fourCycleSubgraph` from an ordered pair
$(x, y)$ with $x \in N(u) \setminus \{v\}$, $y \in N(v) \setminus \{u\}$, and $xy \in E(G)$. -/
private lemma card_fourCycles_adj_le_orderedPairs {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {u v : V} (huv : G.Adj u v)
    [DecidablePred fun C : G.Subgraph ↦ C.Adj u v] :
    #((fourCycles G).filter fun C ↦ C.Adj u v) ≤
      #((((G.neighborFinset u).erase v) ×ˢ ((G.neighborFinset v).erase u)).filter
        fun p ↦ G.Adj p.1 p.2) := by
  classical
  let P := (((G.neighborFinset u).erase v) ×ˢ ((G.neighborFinset v).erase u)).filter
    fun p ↦ G.Adj p.1 p.2
  have hsurj : ∀ C ∈ (fourCycles G).filter (fun C ↦ C.Adj u v),
      ∃ p ∈ P, ∃ (hux : G.Adj u p.1) (hyx : G.Adj p.2 p.1) (hyv : G.Adj p.2 v),
        C = fourCycleSubgraph G hux huv hyx hyv := by
    intro C hC
    obtain ⟨hC4, hCuv⟩ := Finset.mem_filter.mp hC
    obtain ⟨a₁, a₂, b₁, b₂, ha, hb, ha11, ha12, ha21, ha22,
      ha₁b₁, ha₁b₂, ha₂b₁, ha₂b₂, rfl⟩ := exists_of_mem_fourCycles hC4
    rw [adj_fourCycleSubgraph] at hCuv
    have mkPair : ∀ {x y : V} (hux : G.Adj u x) (hyx : G.Adj y x) (hyv : G.Adj y v)
        (hxv : x ≠ v) (hyu : y ≠ u),
        ({u, y} : Finset V) = {a₁, a₂} ∧ ({x, v} : Finset V) = {b₁, b₂} ∨
          ({u, y} : Finset V) = {b₁, b₂} ∧ ({x, v} : Finset V) = {a₁, a₂} →
        ∃ p ∈ P, ∃ (hux' : G.Adj u p.1) (hyx' : G.Adj p.2 p.1) (hyv' : G.Adj p.2 v),
          fourCycleSubgraph G ha₁b₁ ha₁b₂ ha₂b₁ ha₂b₂ =
            fourCycleSubgraph G hux' huv hyx' hyv' := by
      intro x y hux hyx hyv hxv hyu hsets
      refine ⟨(x, y), ?_, hux, hyx, hyv, ?_⟩
      · simp only [P, Finset.mem_filter, Finset.mem_product, Finset.mem_erase,
          SimpleGraph.mem_neighborFinset]
        exact ⟨⟨⟨hxv, hux⟩, ⟨hyu, hyv.symm⟩⟩, hyx.symm⟩
      · exact (fourCycleSubgraph_eq_iff ha hb ha11 ha12 ha21 ha22
          hux.ne huv.ne hyx.ne hyv.ne
          ha₁b₁ ha₁b₂ ha₂b₁ ha₂b₂ hux huv hyx hyv).mpr
          (hsets.imp (fun h ↦ ⟨h.1.symm, h.2.symm⟩) (fun h ↦ ⟨h.2.symm, h.1.symm⟩))
    rcases hCuv with ⟨hu_eq, hv_eq⟩ | ⟨hv_eq, hu_eq⟩
    · rcases hu_eq with rfl | rfl <;> rcases hv_eq with rfl | rfl
      · exact mkPair ha₁b₂ ha₂b₂ ha₂b₁ hb.symm ha.symm (Or.inl ⟨rfl, Finset.pair_comm _ _⟩)
      · exact mkPair ha₁b₁ ha₂b₁ ha₂b₂ hb ha.symm (Or.inl ⟨rfl, rfl⟩)
      · exact mkPair ha₂b₂ ha₁b₂ ha₁b₁ hb.symm ha
          (Or.inl ⟨Finset.pair_comm _ _, Finset.pair_comm _ _⟩)
      · exact mkPair ha₂b₁ ha₁b₁ ha₁b₂ hb ha (Or.inl ⟨Finset.pair_comm _ _, rfl⟩)
    · rcases hu_eq with rfl | rfl <;> rcases hv_eq with rfl | rfl
      · exact mkPair ha₂b₁.symm ha₂b₂.symm ha₁b₂.symm ha.symm hb.symm
          (Or.inr ⟨rfl, Finset.pair_comm _ _⟩)
      · exact mkPair ha₁b₁.symm ha₁b₂.symm ha₂b₂.symm ha hb.symm (Or.inr ⟨rfl, rfl⟩)
      · exact mkPair ha₂b₂.symm ha₂b₁.symm ha₁b₁.symm ha.symm hb
          (Or.inr ⟨Finset.pair_comm _ _, Finset.pair_comm _ _⟩)
      · exact mkPair ha₁b₂.symm ha₁b₁.symm ha₂b₁.symm ha hb
          (Or.inr ⟨Finset.pair_comm _ _, rfl⟩)
  let φ : {p // p ∈ P} → G.Subgraph := fun p ↦
    have hp := Finset.mem_filter.mp p.2
    have hp1 := Finset.mem_erase.mp (Finset.mem_product.mp hp.1).1
    have hp2 := Finset.mem_erase.mp (Finset.mem_product.mp hp.1).2
    fourCycleSubgraph G ((G.mem_neighborFinset u p.1.1).mp hp1.2) huv
      hp.2.symm ((G.mem_neighborFinset v p.1.2).mp hp2.2).symm
  have hsub : (fourCycles G).filter (fun C ↦ C.Adj u v) ⊆ Finset.univ.image φ := fun C hC ↦ by
    obtain ⟨p, hp, _, _, _, rfl⟩ := hsurj C hC
    exact Finset.mem_image.mpr ⟨⟨p, hp⟩, Finset.mem_univ _, rfl⟩
  exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans_eq
    (by rw [Finset.card_univ, Fintype.card_coe]))

private lemma degree_induce_eq_card_filter {V : Type*}
    (G : SimpleGraph V) [DecidableRel G.Adj] {S : Finset V} (x : ↑(S : Set V)) :
    (G.induce (S : Set V)).degree x = #(S.filter (G.Adj x.1 ·)) := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  refine Finset.card_bij (fun (y : ↑(S : Set V)) _ ↦ y.1)
    (fun y hy ↦ Finset.mem_filter.mpr
      ⟨Finset.mem_coe.mp y.2, ((G.induce (S : Set V)).mem_neighborFinset x y).mp hy⟩)
    (fun _ _ _ _ h ↦ Subtype.ext h)
    (fun b hb ↦ ⟨⟨b, Finset.mem_coe.mpr (Finset.mem_filter.mp hb).1⟩,
      ((G.induce (S : Set V)).mem_neighborFinset x _).mpr (Finset.mem_filter.mp hb).2, rfl⟩)

private lemma two_mul_card_edgeFinset_induce {V : Type*}
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    2 * #(G.induce (S : Set V)).edgeFinset = ∑ a ∈ S, #(S.filter (G.Adj a ·)) := by
  rw [← SimpleGraph.sum_degrees_eq_twice_card_edges (G.induce (S : Set V))]
  refine Finset.sum_bij (fun (x : ↑(S : Set V)) _ ↦ x.1)
    (fun x _ ↦ Finset.mem_coe.mp x.2) (fun _ _ _ _ h ↦ Subtype.ext h)
    (fun a ha ↦ ⟨⟨a, Finset.mem_coe.mpr ha⟩, Finset.mem_univ _, rfl⟩)
    (fun x _ ↦ degree_induce_eq_card_filter G x)

/-- Exact count of ordered edges between $N(u) \setminus \{v\}$ and $N(v) \setminus \{u\}$ in
terms of $G_{uv}$ and $G_{uv}[N(u) \cap N(v)]$. -/
private lemma card_orderedPairs_eq_edgeFinset_add {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V) :
    #((((G.neighborFinset u).erase v) ×ˢ ((G.neighborFinset v).erase u)).filter
        fun p ↦ G.Adj p.1 p.2) =
      #(auxPairGraph G u v).edgeFinset +
        #((auxPairGraph G u v).induce
          ((G.neighborFinset u ∩ G.neighborFinset v : Finset V) : Set V)).edgeFinset := by
  classical
  let P := (((G.neighborFinset u).erase v) ×ˢ ((G.neighborFinset v).erase u)).filter
    fun p ↦ G.Adj p.1 p.2
  let Pswap := P.image Prod.swap
  let H := auxPairGraph G u v
  let L := G.neighborFinset u ∩ G.neighborFinset v
  have hPswap : #Pswap = #P := Finset.card_image_of_injective P Prod.swap_injective
  have hunion_eq : P ∪ Pswap = (Finset.univ : Finset (V × V)).filter fun p ↦ H.Adj p.1 p.2 := by
    ext ⟨x, y⟩
    simp only [P, Pswap, H, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
      Finset.mem_product, Finset.mem_erase, SimpleGraph.mem_neighborFinset, Finset.mem_univ,
      true_and, Prod.exists, Prod.swap_prod_mk, Prod.mk.injEq, auxPairGraph_adj]
    refine ⟨?_, ?_⟩
    · rintro (⟨⟨⟨hxv, hux⟩, ⟨hyu, hyv⟩⟩, hxy⟩ |
        ⟨_, _, ⟨⟨⟨hau, hux'⟩, ⟨hbv, hyv'⟩⟩, hab⟩, rfl, rfl⟩)
      · exact ⟨hxy, Or.inl ⟨hux, hxv, hyv, hyu⟩⟩
      · exact ⟨hab.symm, Or.inr ⟨hyv', hbv, hux', hau⟩⟩
    · rintro ⟨hxy, ⟨hux, hxv, hyv, hyu⟩ | ⟨hvx, hxu, huy, hyv⟩⟩
      · exact Or.inl ⟨⟨⟨hxv, hux⟩, ⟨hyu, hyv⟩⟩, hxy⟩
      · exact Or.inr ⟨y, x, ⟨⟨⟨hyv, huy⟩, ⟨hxu, hvx⟩⟩, hxy.symm⟩, rfl, rfl⟩
  have hinter_eq : P ∩ Pswap = (Finset.univ : Finset (V × V)).filter
      fun p ↦ p.1 ∈ L ∧ p.2 ∈ L ∧ H.Adj p.1 p.2 := by
    ext ⟨x, y⟩
    simp only [P, Pswap, H, L, Finset.mem_inter, Finset.mem_image, Finset.mem_filter,
      Finset.mem_product, Finset.mem_erase, SimpleGraph.mem_neighborFinset, Finset.mem_univ,
      true_and, Prod.exists, Prod.swap_prod_mk, Prod.mk.injEq, auxPairGraph_adj]
    refine ⟨?_, ?_⟩
    · rintro ⟨⟨⟨⟨hxv, hux⟩, ⟨hyu, hyv⟩⟩, hxy⟩, ⟨_, _, ⟨⟨⟨_, hua⟩, ⟨_, hvb⟩⟩, _⟩, rfl, rfl⟩⟩
      exact ⟨⟨hux, hvb⟩, ⟨hua, hyv⟩, ⟨hxy, Or.inl ⟨hux, hxv, hyv, hyu⟩⟩⟩
    · rintro ⟨⟨hux, hvx⟩, ⟨huy, hvy⟩, ⟨hxy, _⟩⟩
      exact ⟨⟨⟨⟨fun h ↦ G.loopless.irrefl v (h ▸ hvx), hux⟩,
          ⟨fun h ↦ G.loopless.irrefl u (h ▸ huy), hvy⟩⟩, hxy⟩,
        ⟨y, x, ⟨⟨⟨fun h ↦ G.loopless.irrefl v (h ▸ hvy), huy⟩,
          ⟨fun h ↦ G.loopless.irrefl u (h ▸ hux), hvx⟩⟩, hxy.symm⟩, rfl, rfl⟩⟩
  have hcard_union : #((Finset.univ : Finset (V × V)).filter fun p ↦ H.Adj p.1 p.2) =
      2 * #H.edgeFinset := by
    rw [← SimpleGraph.sum_degrees_eq_twice_card_edges H]
    have hbij : #((Finset.univ : Finset (V × V)).filter fun p ↦ H.Adj p.1 p.2) =
        #((Finset.univ : Finset V).sigma fun a ↦ H.neighborFinset a) := by
      refine Finset.card_bij (fun p _ ↦ ⟨p.1, p.2⟩)
        (fun ⟨a, b⟩ hab ↦ Finset.mem_sigma.mpr ⟨Finset.mem_univ _,
          (H.mem_neighborFinset a b).mpr (Finset.mem_filter.mp hab).2⟩)
        (fun ⟨_, _⟩ _ ⟨_, _⟩ _ h ↦ by cases h; rfl)
        (fun ⟨a, b⟩ hab ↦ ⟨(a, b), by
          simp [(H.mem_neighborFinset a b).mp (Finset.mem_sigma.mp hab).2], rfl⟩)
    rw [hbij, Finset.card_sigma]
    exact Finset.sum_congr rfl fun a _ ↦ SimpleGraph.card_neighborFinset_eq_degree H a
  have hcard_inter : #((Finset.univ : Finset (V × V)).filter
        fun p ↦ p.1 ∈ L ∧ p.2 ∈ L ∧ H.Adj p.1 p.2) =
      2 * #(H.induce (L : Set V)).edgeFinset := by
    rw [two_mul_card_edgeFinset_induce H L, ← Finset.card_sigma]
    refine Finset.card_bij (fun p _ ↦ ⟨p.1, p.2⟩)
      (fun ⟨_, _⟩ hab ↦
        have h := (Finset.mem_filter.mp hab).2
        Finset.mem_sigma.mpr ⟨h.1, Finset.mem_filter.mpr ⟨h.2.1, h.2.2⟩⟩)
      (fun ⟨_, _⟩ _ ⟨_, _⟩ _ h ↦ by cases h; rfl)
      (fun ⟨a, b⟩ hab ↦
        have ha := (Finset.mem_sigma.mp hab).1
        have hb := Finset.mem_filter.mp (Finset.mem_sigma.mp hab).2
        ⟨(a, b), by simp [ha, hb.1, hb.2], rfl⟩)
  have hie := Finset.card_union_add_card_inter P Pswap
  rw [hPswap, hunion_eq, hinter_eq, hcard_union, hcard_inter] at hie
  change #P = #H.edgeFinset + #(H.induce (L : Set V)).edgeFinset
  omega

private lemma card_edgeFinset_auxPairGraph_eq_induce {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V) :
    #(auxPairGraph G u v).edgeFinset =
      #((auxPairGraph G u v).induce
        (((G.neighborFinset u).erase v ∪
          (G.neighborFinset v).erase u : Finset V) : Set V)).edgeFinset := by
  classical
  let H := auxPairGraph G u v
  let U := (G.neighborFinset u).erase v ∪ (G.neighborFinset v).erase u
  have h1 := (SimpleGraph.sum_degrees_eq_twice_card_edges H).symm
  have h2 := two_mul_card_edgeFinset_induce H U
  have hsupp : ∀ a : V, H.degree a = if a ∈ U then #(U.filter (H.Adj a ·)) else 0 := fun a ↦ by
    by_cases ha : a ∈ U
    · rw [ite_eq_left_iff.mpr (fun hna ↦ absurd ha hna),
        ← SimpleGraph.card_neighborFinset_eq_degree]
      congr 1; ext b
      simp only [SimpleGraph.mem_neighborFinset, Finset.mem_filter]
      exact ⟨fun hab ↦ ⟨Finset.mem_coe.mp (support_auxPairGraph_subset G u v ⟨a, hab.symm⟩), hab⟩,
        fun h ↦ h.2⟩
    · rw [ite_eq_right_iff.mpr (fun ha' ↦ absurd ha' ha),
        ← SimpleGraph.card_neighborFinset_eq_degree, Finset.card_eq_zero,
        Finset.eq_empty_iff_forall_notMem]
      intro b hb
      exact ha (Finset.mem_coe.mp (support_auxPairGraph_subset G u v
        ⟨b, (H.mem_neighborFinset a b).mp hb⟩))
  have hsum : ∑ a : V, H.degree a = ∑ a ∈ U, #(U.filter (H.Adj a ·)) := by
    simp_rw [hsupp, ← Finset.sum_filter]
    refine Finset.sum_bij (fun a _ ↦ a) (fun _ ha ↦ (Finset.mem_filter.mp ha).2)
      (fun _ _ _ _ h ↦ h) (fun a ha ↦ ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩, rfl⟩)
      (fun _ _ ↦ rfl)
  rw [hsum] at h1
  change #H.edgeFinset = #(H.induce (U : Set V)).edgeFinset
  omega

private lemma card_auxUnion_add_common_eq {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {u v : V} (huv : G.Adj u v) :
    #((G.neighborFinset u).erase v ∪ (G.neighborFinset v).erase u) +
        #(G.neighborFinset u ∩ G.neighborFinset v) =
      G.degree u + G.degree v - 2 := by
  classical
  have hinter : (G.neighborFinset u).erase v ∩ (G.neighborFinset v).erase u =
      G.neighborFinset u ∩ G.neighborFinset v := by
    ext x; simp only [Finset.mem_inter, Finset.mem_erase, SimpleGraph.mem_neighborFinset]
    exact ⟨fun h ↦ ⟨h.1.2, h.2.2⟩, fun h ↦ ⟨⟨fun hx ↦ G.loopless.irrefl v (hx ▸ h.2), h.1⟩,
      ⟨fun hx ↦ G.loopless.irrefl u (hx ▸ h.1), h.2⟩⟩⟩
  have hie := Finset.card_union_add_card_inter
    ((G.neighborFinset u).erase v) ((G.neighborFinset v).erase u)
  rw [hinter, Finset.card_erase_of_mem ((G.mem_neighborFinset u v).mpr huv),
    Finset.card_erase_of_mem ((G.mem_neighborFinset v u).mpr huv.symm),
    SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.card_neighborFinset_eq_degree] at hie
  have hdu : 1 ≤ G.degree u := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    exact Finset.card_pos.mpr ⟨v, (G.mem_neighborFinset u v).mpr huv⟩
  have hdv : 1 ≤ G.degree v := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    exact Finset.card_pos.mpr ⟨u, (G.mem_neighborFinset v u).mpr huv.symm⟩
  omega

/-- For any edge $uv$ of a $B_t$-free graph, the number of $4$-cycles containing $uv$
is at most $(t - 1) (d(u) + d(v))$. -/
private lemma card_fourCycles_adj_le_mul_add {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {t : ℕ}
    (hfree : (bookCycleGraph t).Free G) {u v : V} (huv : G.Adj u v)
    [DecidablePred fun C : G.Subgraph ↦ C.Adj u v] :
    #((fourCycles G).filter fun C ↦ C.Adj u v) ≤ (t - 1) * (G.degree u + G.degree v) := by
  classical
  let U := (G.neighborFinset u).erase v ∪ (G.neighborFinset v).erase u
  let L := G.neighborFinset u ∩ G.neighborFinset v
  let H := auxPairGraph G u v
  have hmatch : H.matchingNumber ≤ t - 1 := matchingNumber_auxPairGraph_le hfree huv
  have hH_le : #H.edgeFinset ≤ #U * (t - 1) := by
    rw [card_edgeFinset_auxPairGraph_eq_induce G u v]
    have h1 := SimpleGraph.card_edgeFinset_le_card_mul_matchingNumber (H.induce (U : Set V))
    rw [show Fintype.card ↑(U : Set V) = #U from Fintype.card_coe U] at h1
    exact h1.trans (Nat.mul_le_mul_left #U
      ((SimpleGraph.matchingNumber_isContained ⟨SimpleGraph.Copy.induce H (U : Set V)⟩).trans
        hmatch))
  have hL_le : #(H.induce (L : Set V)).edgeFinset ≤ #L * (t - 1) := by
    have h1 := SimpleGraph.card_edgeFinset_le_card_mul_matchingNumber (H.induce (L : Set V))
    rw [show Fintype.card ↑(L : Set V) = #L from Fintype.card_coe L] at h1
    exact h1.trans (Nat.mul_le_mul_left #L
      ((SimpleGraph.matchingNumber_isContained ⟨SimpleGraph.Copy.induce H (L : Set V)⟩).trans
        hmatch))
  have hcard_sum : #U + #L = G.degree u + G.degree v - 2 := card_auxUnion_add_common_eq G huv
  calc #((fourCycles G).filter fun C ↦ C.Adj u v)
      ≤ #((((G.neighborFinset u).erase v) ×ˢ ((G.neighborFinset v).erase u)).filter
          fun p ↦ G.Adj p.1 p.2) := card_fourCycles_adj_le_orderedPairs G huv
    _ = #H.edgeFinset + #(H.induce (L : Set V)).edgeFinset :=
          card_orderedPairs_eq_edgeFinset_add G u v
    _ ≤ #U * (t - 1) + #L * (t - 1) := Nat.add_le_add hH_le hL_le
    _ = (#U + #L) * (t - 1) := by ring
    _ = (G.degree u + G.degree v - 2) * (t - 1) := by rw [hcard_sum]
    _ ≤ (G.degree u + G.degree v) * (t - 1) := Nat.mul_le_mul_right _ (Nat.sub_le _ _)
    _ = (t - 1) * (G.degree u + G.degree v) := mul_comm _ _

private lemma eight_mul_card_fourCycles_eq_sum {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    8 * #(fourCycles G) =
      ∑ u : V, ∑ v ∈ G.neighborFinset u,
        #(let _ := Classical.propDecidable; (fourCycles G).filter fun C ↦ C.Adj u v) := by
  classical
  have hswap : ∀ u : V,
      ∑ v ∈ G.neighborFinset u,
          #(let _ := Classical.propDecidable; (fourCycles G).filter fun C ↦ C.Adj u v) =
        ∑ C ∈ fourCycles G, #((G.neighborFinset u).filter fun v ↦ C.Adj u v) := fun u ↦ by
    have h1 : ∀ v ∈ G.neighborFinset u,
        #(let _ := Classical.propDecidable; (fourCycles G).filter fun C ↦ C.Adj u v) =
          ∑ C ∈ fourCycles G, if C.Adj u v then 1 else 0 := fun _ _ ↦ Finset.card_filter _ _
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ (Finset.card_filter _ _).symm
  simp_rw [hswap]
  rw [Finset.sum_comm]
  have hC4 : ∀ C ∈ fourCycles G,
      ∑ u : V, #((G.neighborFinset u).filter fun v ↦ C.Adj u v) = 8 := fun C hC ↦ by
    obtain ⟨u₁, u₂, v₁, v₂, hu, hv, h11, h12, h21, h22, hu₁v₁, hu₁v₂, hu₂v₁, hu₂v₂, rfl⟩ :=
      exists_of_mem_fourCycles hC
    let L : Finset (V × V) := ({u₁, u₂} ×ˢ {v₁, v₂}) ∪ ({v₁, v₂} ×ˢ {u₁, u₂})
    have hdisj : Disjoint ({u₁, u₂} ×ˢ {v₁, v₂} : Finset (V × V)) ({v₁, v₂} ×ˢ {u₁, u₂}) := by
      rw [Finset.disjoint_left]
      rintro ⟨a, b⟩ hab1 hab2
      simp only [Finset.mem_product, Finset.mem_insert, Finset.mem_singleton] at hab1 hab2
      rcases hab1.1 with rfl | rfl <;> rcases hab2.1 with h | h <;>
        first | exact h11 h | exact h12 h | exact h21 h | exact h22 h
    have hcardL : #L = 8 := by
      rw [Finset.card_union_of_disjoint hdisj, Finset.card_product, Finset.card_product,
        Finset.card_pair hu, Finset.card_pair hv]
    rw [← hcardL, ← Finset.card_sigma]
    refine Finset.card_bij (fun p _ ↦ (p.1, p.2)) ?_ ?_ ?_
    · rintro ⟨a, b⟩ hab
      have hCadj := (Finset.mem_filter.mp (Finset.mem_sigma.mp hab).2).2
      rw [adj_fourCycleSubgraph] at hCadj
      rcases hCadj with ⟨haU, hbV⟩ | ⟨hbU, haV⟩
      · exact Finset.mem_union_left _ (Finset.mem_product.mpr ⟨by simp [haU], by simp [hbV]⟩)
      · exact Finset.mem_union_right _ (Finset.mem_product.mpr ⟨by simp [haV], by simp [hbU]⟩)
    · rintro ⟨_, _⟩ _ ⟨_, _⟩ _ h; obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp h; rfl
    · rintro ⟨a, b⟩ hab
      have hCadj : (fourCycleSubgraph G hu₁v₁ hu₁v₂ hu₂v₁ hu₂v₂).Adj a b := by
        rw [adj_fourCycleSubgraph]
        simp only [L, Finset.mem_union, Finset.mem_product, Finset.mem_insert,
          Finset.mem_singleton] at hab
        exact hab.imp (fun h ↦ ⟨h.1, h.2⟩) (fun h ↦ ⟨h.2, h.1⟩)
      exact ⟨⟨a, b⟩, Finset.mem_sigma.mpr ⟨Finset.mem_univ _, Finset.mem_filter.mpr
        ⟨(G.mem_neighborFinset a b).mpr ((fourCycleSubgraph G _ _ _ _).adj_sub hCadj),
          hCadj⟩⟩, rfl⟩
  rw [Finset.sum_congr rfl hC4, Finset.sum_const, smul_eq_mul, mul_comm]

private lemma sum_neighbor_add_degree_eq {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∑ u : V, ∑ v ∈ G.neighborFinset u, (G.degree u + G.degree v) =
      2 * ∑ u : V, G.degree u ^ 2 := by
  have h1 : ∀ u : V, ∑ v ∈ G.neighborFinset u, (G.degree u + G.degree v) =
      G.degree u ^ 2 + ∑ v ∈ G.neighborFinset u, G.degree v := fun u ↦ by
    rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul,
      SimpleGraph.card_neighborFinset_eq_degree, sq]
  simp_rw [h1, Finset.sum_add_distrib]
  have h2 : ∑ u : V, ∑ v ∈ G.neighborFinset u, G.degree v = ∑ v : V, G.degree v ^ 2 := by
    have hfilt : ∀ u : V, ∑ v ∈ G.neighborFinset u, G.degree v =
        ∑ v : V, if G.Adj u v then G.degree v else 0 := fun u ↦ by
      rw [← Finset.sum_filter]
      exact Finset.sum_congr (by ext v; simp [SimpleGraph.mem_neighborFinset]) (fun _ _ ↦ rfl)
    simp_rw [hfilt]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    simp_rw [show ∀ u : V, (if G.Adj u v then G.degree v else 0) =
        if G.Adj v u then G.degree v else 0 from fun u ↦ by simp [G.adj_comm],
      ← Finset.sum_filter]
    rw [show Finset.univ.filter (fun u ↦ G.Adj v u) = G.neighborFinset v from by
        ext u; simp [SimpleGraph.mem_neighborFinset],
      Finset.sum_const, smul_eq_mul, SimpleGraph.card_neighborFinset_eq_degree, sq]
  rw [h2, two_mul]

/-- For any $B_t$-free finite graph $G$, $4 |C_4(G)| \le (t - 1) \sum_{u} d(u)^2$. -/
theorem four_mul_card_fourCycles_le {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {t : ℕ}
    (hfree : (bookCycleGraph t).Free G) :
    4 * #(fourCycles G) ≤ (t - 1) * ∑ u : V, G.degree u ^ 2 := by
  classical
  have h8 : 8 * #(fourCycles G) ≤
      ∑ u : V, ∑ v ∈ G.neighborFinset u, (t - 1) * (G.degree u + G.degree v) := by
    rw [eight_mul_card_fourCycles_eq_sum G]
    exact Finset.sum_le_sum fun u _ ↦ Finset.sum_le_sum fun v hv ↦
      card_fourCycles_adj_le_mul_add hfree ((G.mem_neighborFinset u v).mp hv)
  simp_rw [← Finset.mul_sum] at h8
  rw [sum_neighbor_add_degree_eq G] at h8
  have hgoal : 8 * #(fourCycles G) ≤ 2 * ((t - 1) * ∑ u : V, G.degree u ^ 2) :=
    h8.trans_eq (by ring)
  omega

/-- For any $B_t$-free finite graph $G$, $4 N(C_4, G) \le (t - 1) \sum_{u} d(u)^2$. -/
theorem four_mul_goodFourCycleCount_le {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {t : ℕ}
    (hfree : (bookCycleGraph t).Free G) :
    4 * goodFourCycleCount G t ≤ (t - 1) * ∑ u : V, G.degree u ^ 2 :=
  (Nat.mul_le_mul_left 4 (goodFourCycleCount_le_card_fourCycles G t)).trans
    (four_mul_card_fourCycles_le hfree)

end GeneralFourCycleUpper

/-! ### Refined $B_2$-Free Structure of $G_{uv}$, Neighborhood Partition, and $8 N(C_4, G)$ Bound -/

section BookTwoCombinatorial

/-- For a $B_2$-free graph $G$ and an edge $uv \in E(G)$, the auxiliary pair graph $G_{uv}$ has
matching number at most $1$. -/
theorem matchingNumber_auxPairGraph_le_one {V : Type*} [Finite V] {G : SimpleGraph V}
    (hfree : (bookCycleGraph 2).Free G) {u v : V} (huv : G.Adj u v) :
    (auxPairGraph G u v).matchingNumber ≤ 1 :=
  matchingNumber_auxPairGraph_le hfree huv

/-- Every nonempty finite graph $H$ with matching number at most $1$ is either a star (all edges
incident to a single center $z$) or a triangle (supported on three pairwise distinct vertices with
at most $3$ edges). -/
private lemma star_or_triangle_of_matchingNumber_le_one {V : Type*} [Fintype V] [Nonempty V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (hmatch : H.matchingNumber ≤ 1) :
    (∃ z : V, ∀ x y : V, H.Adj x y → x = z ∨ y = z) ∨
      (∃ a b c : V, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ H.Adj a b ∧ H.Adj b c ∧ H.Adj a c ∧
        (∀ x : V, x ∈ H.support ↔ x = a ∨ x = b ∨ x = c) ∧ #H.edgeFinset ≤ 3) := by
  classical
  by_cases hstar : ∃ z : V, ∀ x y : V, H.Adj x y → x = z ∨ y = z
  · exact Or.inl hstar
  · right
    push Not at hstar
    have hno2 : ∀ {x₁ y₁ x₂ y₂ : V}, H.Adj x₁ y₁ → H.Adj x₂ y₂ →
        x₁ = x₂ ∨ x₁ = y₂ ∨ y₁ = x₂ ∨ y₁ = y₂ := by
      intro x₁ y₁ x₂ y₂ h1 h2
      by_contra hdisj
      push Not at hdisj
      obtain ⟨hx₁₂, hx₁y₂, hy₁x₂, hy₁₂⟩ := hdisj
      have hlt : 2 ≤ H.matchingNumber := by
        rw [SimpleGraph.le_matchingNumber_iff, SimpleGraph.cliqueUnion_two_isContained_iff]
        refine ⟨![x₁, x₂], ![y₁, y₂], ?_, ?_, ?_, ?_⟩
        · intro i j hij; fin_cases i <;> fin_cases j <;> simp_all
        · intro i j hij; fin_cases i <;> fin_cases j <;> simp_all
        · intro i j _; fin_cases i <;> fin_cases j <;> simp_all
        · intro i; fin_cases i <;> assumption
      omega
    obtain ⟨a, b, hab, _, _⟩ := hstar (Classical.arbitrary V)
    obtain ⟨c, d, hcd, hca, hda⟩ := hstar a
    have hbp : ∃ p : V, H.Adj b p ∧ a ≠ p ∧ b ≠ p := by
      rcases hno2 hab hcd with rfl | rfl | rfl | rfl
      · exact absurd rfl hca
      · exact absurd rfl hda
      · exact ⟨d, hcd, hda.symm, hcd.ne⟩
      · exact ⟨c, hcd.symm, hca.symm, hcd.ne.symm⟩
    obtain ⟨p, hbp, hap, _⟩ := hbp
    obtain ⟨x, y, hxy, hxb, hyb⟩ := hstar b
    have hax : a = x ∨ a = y := by
      rcases hno2 hab hxy with rfl | rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exact absurd rfl hxb
      · exact absurd rfl hyb
    have hpx : p = x ∨ p = y := by
      rcases hno2 hbp hxy with rfl | rfl | rfl | rfl
      · exact absurd rfl hxb
      · exact absurd rfl hyb
      · exact Or.inl rfl
      · exact Or.inr rfl
    have hap_adj : H.Adj a p := by
      rcases hax with rfl | rfl <;> rcases hpx with rfl | rfl
      · exact absurd rfl hap
      · exact hxy
      · exact hxy.symm
      · exact absurd rfl hap
    obtain ⟨c', hab', hbc', hac', hne_ab, hne_ac, hne_bc⟩ :
        ∃ p' : V, H.Adj a b ∧ H.Adj b p' ∧ H.Adj a p' ∧ a ≠ b ∧ a ≠ p' ∧ b ≠ p' :=
      ⟨p, hab, hbp, hap_adj, hab.ne, hap, hbp.ne⟩
    have hsupp_iff : ∀ x : V, x ∈ H.support ↔ x = a ∨ x = b ∨ x = c' := fun x ↦ by
      refine ⟨fun ⟨y, hxy⟩ ↦ ?_, ?_⟩
      · by_contra hx; push Not at hx
        obtain ⟨hxa, hxb, hxc⟩ := hx
        have h1 : y = a ∨ y = b := by
          rcases hno2 hxy hab' with rfl | rfl | rfl | rfl <;> tauto
        have h2 : y = b ∨ y = c' := by
          rcases hno2 hxy hbc' with rfl | rfl | rfl | rfl <;> tauto
        have h3 : y = a ∨ y = c' := by
          rcases hno2 hxy hac' with rfl | rfl | rfl | rfl <;> tauto
        rcases h1 with rfl | rfl <;> [exact h2.elim hne_ab hne_ac; exact h3.elim hne_ab.symm hne_bc]
      · rintro (rfl | rfl | rfl)
        · exact ⟨b, hab'⟩
        · exact ⟨a, hab'.symm⟩
        · exact ⟨a, hac'.symm⟩
    have hedge_sub : H.edgeFinset ⊆ ({s(a, b), s(a, c'), s(b, c')} : Finset (Sym2 V)) := by
      intro e he
      induction e using Sym2.ind with
      | _ x y =>
        have hxy : H.Adj x y := H.mem_edgeSet.mp (SimpleGraph.mem_edgeFinset.mp he)
        rcases (hsupp_iff x).mp ⟨y, hxy⟩ with rfl | rfl | rfl <;>
          rcases (hsupp_iff y).mp ⟨x, hxy.symm⟩ with rfl | rfl | rfl <;>
          first | exact absurd rfl hxy.ne | simp [Sym2.eq_swap]
    have hcard3 : #({s(a, b), s(a, c'), s(b, c')} : Finset (Sym2 V)) ≤ 3 :=
      (Finset.card_insert_le _ _).trans (Nat.add_le_add_right Finset.card_le_two 1)
    exact ⟨a, b, c', hne_ab, hne_ac, hne_bc, hab', hbc', hac', hsupp_iff,
      (Finset.card_le_card hedge_sub).trans hcard3⟩

/-- Set $L'_{u \setminus v}$ of neighbors $x \in N(u) \setminus N[v]$ having at least one neighbor
in $N(v) \setminus \{u\}$. -/
def leftOnlySupport {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (u v : V) : Finset V :=
  (G.neighborFinset u \ insert v (G.neighborFinset v)).filter fun x ↦
    ∃ y ∈ (G.neighborFinset v).erase u, G.Adj x y

lemma leftOnlySupport_def {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (u v : V) :
    leftOnlySupport G u v =
      (G.neighborFinset u \ insert v (G.neighborFinset v)).filter fun x ↦
        ∃ y ∈ (G.neighborFinset v).erase u, G.Adj x y := by
  rfl

@[simp]
lemma mem_leftOnlySupport_iff {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {u v x : V} :
    x ∈ leftOnlySupport G u v ↔
      G.Adj u x ∧ x ≠ v ∧ ¬ G.Adj v x ∧ ∃ y : V, G.Adj v y ∧ y ≠ u ∧ G.Adj x y := by
  simp only [leftOnlySupport_def, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_insert,
    SimpleGraph.mem_neighborFinset, Finset.mem_erase]
  tauto

/-- First neighborhood part $N_1(u)$ consisting of neighbors $w \in N(u)$ for which either
$|L'_{w \setminus u}| \le \sqrt{n} / \log n$ or $|L'_{u \setminus w}| \le \sqrt{n} / \log n$. -/
noncomputable def firstNeighborPart {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (u : V) : Finset V :=
  @Finset.filter V (fun w ↦
    (#(leftOnlySupport G w u) : ℝ) ≤
        Real.sqrt (Fintype.card V : ℝ) / Real.log (Fintype.card V : ℝ) ∨
      (#(leftOnlySupport G u w) : ℝ) ≤
        Real.sqrt (Fintype.card V : ℝ) / Real.log (Fintype.card V : ℝ))
    (Classical.decPred _) (G.neighborFinset u)

lemma firstNeighborPart_def {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (u : V) :
    firstNeighborPart G u =
      @Finset.filter V (fun w ↦
        (#(leftOnlySupport G w u) : ℝ) ≤
            Real.sqrt (Fintype.card V : ℝ) / Real.log (Fintype.card V : ℝ) ∨
          (#(leftOnlySupport G u w) : ℝ) ≤
            Real.sqrt (Fintype.card V : ℝ) / Real.log (Fintype.card V : ℝ))
        (Classical.decPred _) (G.neighborFinset u) := by
  rfl

@[simp]
lemma mem_firstNeighborPart_iff {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {u w : V} :
    w ∈ firstNeighborPart G u ↔
      G.Adj u w ∧
        ((#(leftOnlySupport G w u) : ℝ) ≤
            Real.sqrt (Fintype.card V : ℝ) / Real.log (Fintype.card V : ℝ) ∨
          (#(leftOnlySupport G u w) : ℝ) ≤
            Real.sqrt (Fintype.card V : ℝ) / Real.log (Fintype.card V : ℝ)) := by
  classical
  simp only [firstNeighborPart_def, Finset.mem_filter, SimpleGraph.mem_neighborFinset]

/-- Second neighborhood part $N_2(u) = N(u) \setminus N_1(u)$. -/
noncomputable def secondNeighborPart {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (u : V) : Finset V :=
  G.neighborFinset u \ firstNeighborPart G u

lemma secondNeighborPart_def {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (u : V) :
    secondNeighborPart G u = G.neighborFinset u \ firstNeighborPart G u := by
  rfl

@[simp]
lemma mem_secondNeighborPart_iff {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {u w : V} :
    w ∈ secondNeighborPart G u ↔
      G.Adj u w ∧
        Real.sqrt (Fintype.card V : ℝ) / Real.log (Fintype.card V : ℝ) <
          (#(leftOnlySupport G w u) : ℝ) ∧
        Real.sqrt (Fintype.card V : ℝ) / Real.log (Fintype.card V : ℝ) <
          (#(leftOnlySupport G u w) : ℝ) := by
  simp only [secondNeighborPart_def, Finset.mem_sdiff, mem_firstNeighborPart_iff,
    SimpleGraph.mem_neighborFinset]
  refine ⟨fun ⟨huw, hnot⟩ ↦ ⟨huw, lt_of_not_ge fun h ↦ hnot ⟨huw, Or.inl h⟩,
      lt_of_not_ge fun h ↦ hnot ⟨huw, Or.inr h⟩⟩,
    fun ⟨huw, h1, h2⟩ ↦ ⟨huw, fun ⟨_, h⟩ ↦ h.elim (fun hle ↦ by linarith) (fun hle ↦ by linarith)⟩⟩

private lemma one_lt_sqrt_div_log_of_two_le {n : ℕ} (hn : 2 ≤ n) :
    1 < Real.sqrt (n : ℝ) / Real.log (n : ℝ) := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hn)
  rw [one_lt_div hlog_pos]
  have hlog2 : Real.log 2 < 1 := by
    rw [Real.log_lt_iff_lt_exp (by norm_num)]
    linarith [Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)]
  have hlog_s := Real.log_le_sub_one_of_pos (by positivity : 0 < Real.sqrt (n : ℝ) / 2)
  have hlog_eq : Real.log (n : ℝ) = 2 * Real.log (Real.sqrt (n : ℝ) / 2) + 2 * Real.log 2 := by
    conv_lhs =>
      rw [← Real.sq_sqrt hn_pos.le, Real.log_pow,
        show Real.sqrt (n : ℝ) = (Real.sqrt (n : ℝ) / 2) * 2 by ring,
        Real.log_mul (by positivity) (by norm_num)]
    push_cast; ring
  linarith

private lemma two_le_sqrt_div_log_of_256_le {n : ℕ} (hn : 256 ≤ n) :
    2 ≤ Real.sqrt (n : ℝ) / Real.log (n : ℝ) := by
  have hn_real : (256 : ℝ) ≤ n := by exact_mod_cast hn
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by linarith)
  rw [le_div_iff₀ hlog_pos]
  let t : ℝ := Real.sqrt (Real.sqrt (n : ℝ)) / 2
  have ht_pos : 0 < t := by dsimp [t]; positivity
  have hlog_t := Real.log_le_sub_one_of_pos ht_pos
  have hlog2 : Real.log 2 < 1 := by
    rw [Real.log_lt_iff_lt_exp (by norm_num)]
    linarith [Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)]
  have h_st : Real.sqrt (n : ℝ) = (2 * t) ^ 2 := by
    dsimp [t]
    rw [show 2 * (Real.sqrt (Real.sqrt (n : ℝ)) / 2) = Real.sqrt (Real.sqrt (n : ℝ)) by ring,
      Real.sq_sqrt (Real.sqrt_nonneg _)]
  have hlog_n : Real.log (n : ℝ) = 4 * Real.log t + 4 * Real.log 2 := by
    conv_lhs =>
      rw [← Real.sq_sqrt (by linarith : (0 : ℝ) ≤ n), Real.log_pow, h_st, Real.log_pow,
        Real.log_mul (by norm_num) ht_pos.ne']
    push_cast; ring
  have ht_ge : 2 ≤ t := by
    have hs1 : 16 ≤ Real.sqrt (n : ℝ) := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 16)]
      exact Real.sqrt_le_sqrt (by linarith)
    have hs2 : 4 ≤ Real.sqrt (Real.sqrt (n : ℝ)) := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4)]
      exact Real.sqrt_le_sqrt (by linarith)
    dsimp [t]; linarith
  have h4t : 8 * t ≤ Real.sqrt (n : ℝ) := by rw [h_st]; nlinarith
  linarith

private lemma star_center_of_two_le_leftOnlySupport {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hfree : (bookCycleGraph 2).Free G)
    {u v : V} (huv : G.Adj u v)
    (hl1 : 2 ≤ #(leftOnlySupport G u v)) (hl2 : 2 ≤ #(leftOnlySupport G v u)) :
    ∃ z : V, G.Adj u z ∧ G.Adj v z ∧
      (∀ x y : V, (auxPairGraph G u v).Adj x y → x = z ∨ y = z) ∧
      (∀ x ∈ leftOnlySupport G u v, G.Adj x z) ∧
      (∀ y ∈ leftOnlySupport G v u, G.Adj y z) := by
  have : Nonempty V := ⟨u⟩
  rcases star_or_triangle_of_matchingNumber_le_one (auxPairGraph G u v)
      (matchingNumber_auxPairGraph_le_one hfree huv) with
    ⟨z, hz⟩ | ⟨a, b, c, _, _, _, _, _, _, hsupp, _⟩
  · have hnot_x : ∀ x ∈ leftOnlySupport G u v, x ≠ z := fun x hx hxz ↦ by
      subst hxz
      obtain ⟨x', hx'⟩ := Finset.exists_mem_ne (by omega : 1 < #(leftOnlySupport G u v)) x
      obtain ⟨hux', hx'v, _, y', hvy', hy'u, hx'y'⟩ := mem_leftOnlySupport_iff.mp hx'.1
      rcases hz x' y' (auxPairGraph_adj.mpr ⟨hx'y', Or.inl ⟨hux', hx'v, hvy', hy'u⟩⟩) with
        rfl | rfl
      · exact hx'.2 rfl
      · exact (mem_leftOnlySupport_iff.mp hx).2.2.1 hvy'
    have hnot_y : ∀ y ∈ leftOnlySupport G v u, y ≠ z := fun y hy hyz ↦ by
      subst hyz
      obtain ⟨y', hy'⟩ := Finset.exists_mem_ne (by omega : 1 < #(leftOnlySupport G v u)) y
      obtain ⟨hvy', hy'u, _, x', hux', hx'v, hy'x'⟩ := mem_leftOnlySupport_iff.mp hy'.1
      rcases hz x' y' (auxPairGraph_adj.mpr ⟨hy'x'.symm, Or.inl ⟨hux', hx'v, hvy', hy'u⟩⟩) with
        rfl | rfl
      · exact (mem_leftOnlySupport_iff.mp hy).2.2.1 hux'
      · exact hy'.2 rfl
    obtain ⟨x₀, hx₀⟩ := Finset.card_pos.mp (by omega : 0 < #(leftOnlySupport G u v))
    obtain ⟨y₀, hy₀⟩ := Finset.card_pos.mp (by omega : 0 < #(leftOnlySupport G v u))
    obtain ⟨hux₀, hx₀v, _, y₁, hvy₁, hy₁u, hx₀y₁⟩ := mem_leftOnlySupport_iff.mp hx₀
    have hy₁z : y₁ = z := (hz x₀ y₁ (auxPairGraph_adj.mpr
      ⟨hx₀y₁, Or.inl ⟨hux₀, hx₀v, hvy₁, hy₁u⟩⟩)).elim (fun h ↦ absurd h (hnot_x x₀ hx₀)) id
    obtain ⟨hvy₀, hy₀u, _, x₁, hux₁, hx₁v, hy₀x₁⟩ := mem_leftOnlySupport_iff.mp hy₀
    have hx₁z : x₁ = z := (hz x₁ y₀ (auxPairGraph_adj.mpr
      ⟨hy₀x₁.symm, Or.inl ⟨hux₁, hx₁v, hvy₀, hy₀u⟩⟩)).elim id (fun h ↦ absurd h (hnot_y y₀ hy₀))
    refine ⟨z, hx₁z ▸ hux₁, hy₁z ▸ hvy₁, hz, fun x hx ↦ ?_, fun y hy ↦ ?_⟩
    · obtain ⟨hux, hxv, _, y, hvy, hyu, hxy⟩ := mem_leftOnlySupport_iff.mp hx
      exact (hz x y (auxPairGraph_adj.mpr ⟨hxy, Or.inl ⟨hux, hxv, hvy, hyu⟩⟩)).elim
        (fun h ↦ absurd h (hnot_x x hx)) (fun h ↦ h ▸ hxy)
    · obtain ⟨hvy, hyu, _, x, hux, hxv, hyx⟩ := mem_leftOnlySupport_iff.mp hy
      exact (hz x y (auxPairGraph_adj.mpr ⟨hyx.symm, Or.inl ⟨hux, hxv, hvy, hyu⟩⟩)).elim
        (fun h ↦ h ▸ hyx) (fun h ↦ absurd h (hnot_y y hy))
  · exfalso
    have hdisj_v : Disjoint (leftOnlySupport G u v) (leftOnlySupport G v u) :=
      Finset.disjoint_left.mpr fun _ hx1 hx2 ↦
        (mem_leftOnlySupport_iff.mp hx1).2.2.1 (mem_leftOnlySupport_iff.mp hx2).1
    have hle : #(leftOnlySupport G u v ∪ leftOnlySupport G v u) ≤ 3 :=
      (Finset.card_le_card fun x hx ↦ by
        rcases Finset.mem_union.mp hx with hx1 | hx2
        · obtain ⟨hux, hxv, _, y, hvy, hyu, hxy⟩ := mem_leftOnlySupport_iff.mp hx1
          have hx_sup := (hsupp x).mp ⟨y, auxPairGraph_adj.mpr
            ⟨hxy, Or.inl ⟨hux, hxv, hvy, hyu⟩⟩⟩
          simp only [Finset.mem_insert, Finset.mem_singleton]
          exact hx_sup
        · obtain ⟨hvy, hyu, _, x', hux', hx'v, hyx'⟩ := mem_leftOnlySupport_iff.mp hx2
          have hx_sup := (hsupp x).mp ⟨x', auxPairGraph_adj.mpr
            ⟨hyx', Or.inr ⟨hvy, hyu, hux', hx'v⟩⟩⟩
          simp only [Finset.mem_insert, Finset.mem_singleton]
          exact hx_sup).trans
        ((Finset.card_insert_le _ _).trans (Nat.add_le_add_right Finset.card_le_two 1))
    rw [Finset.card_union_of_disjoint hdisj_v] at hle
    omega

private lemma two_le_leftOnlySupport_of_mem_secondNeighborPart {V : Type*} [Fintype V]
    [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {u v : V}
    (hv : v ∈ secondNeighborPart G u) :
    2 ≤ #(leftOnlySupport G u v) ∧ 2 ≤ #(leftOnlySupport G v u) := by
  obtain ⟨huv, h1, h2⟩ := mem_secondNeighborPart_iff.mp hv
  have h2n : 2 ≤ Fintype.card V := by
    have hc := Finset.card_le_card (Finset.subset_univ ({u, v} : Finset V))
    rwa [Finset.card_pair huv.ne, Finset.card_univ] at hc
  have hsqrt_gt := one_lt_sqrt_div_log_of_two_le h2n
  exact ⟨by exact_mod_cast hsqrt_gt.trans h2, by exact_mod_cast hsqrt_gt.trans h1⟩

private lemma copy_book_two_of_disjoint_four_cycles {V : Type*} {G : SimpleGraph V}
    {u v x₁ x₂ y₁ y₂ : V} (huv : G.Adj u v) (hx₁₂ : x₁ ≠ x₂) (hy₁₂ : y₁ ≠ y₂)
    (hux₁ : u ≠ x₁) (hux₂ : u ≠ x₂) (hvx₁ : v ≠ x₁) (hvx₂ : v ≠ x₂)
    (huy₁ : u ≠ y₁) (huy₂ : u ≠ y₂) (hvy₁ : v ≠ y₁) (hvy₂ : v ≠ y₂)
    (hx₁y₁ : x₁ ≠ y₁) (hx₁y₂ : x₁ ≠ y₂) (hx₂y₁ : x₂ ≠ y₁) (hx₂y₂ : x₂ ≠ y₂)
    (h1 : G.Adj u x₁) (h2 : G.Adj x₁ y₁) (h3 : G.Adj y₁ v)
    (h4 : G.Adj u x₂) (h5 : G.Adj x₂ y₂) (h6 : G.Adj y₂ v) :
    ¬ (bookCycleGraph 2).Free G := fun hfree ↦
  hfree ⟨copyBookCycleGraph u v ![x₁, x₂] ![y₁, y₂] huv
    (fun i j hij ↦ by fin_cases i <;> fin_cases j <;> first | rfl | exact absurd hij hx₁₂ |
      exact absurd hij.symm hx₁₂)
    (fun i j hij ↦ by fin_cases i <;> fin_cases j <;> first | rfl | exact absurd hij hy₁₂ |
      exact absurd hij.symm hy₁₂)
    (fun k ↦ by fin_cases k <;> assumption) (fun k ↦ by fin_cases k <;> assumption)
    (fun k ↦ by fin_cases k <;> assumption) (fun k ↦ by fin_cases k <;> assumption)
    (fun j k ↦ by fin_cases j <;> fin_cases k <;> assumption)
    (fun k ↦ by fin_cases k <;> assumption) (fun k ↦ by fin_cases k <;> assumption)
    (fun k ↦ by fin_cases k <;> assumption)⟩

/-- For any vertex $v \in N_2(u)$ in a $B_2$-free graph, $L'_{u \setminus v} \subseteq N_1(u)$. -/
theorem leftOnlySupport_subset_N₁ {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hfree : (bookCycleGraph 2).Free G) {u v : V}
    (hv : v ∈ secondNeighborPart G u) :
    leftOnlySupport G u v ⊆ firstNeighborPart G u := by
  intro w hw
  have huv : G.Adj u v := (mem_secondNeighborPart_iff.mp hv).1
  obtain ⟨hwu, hwv, hnvw, _⟩ := mem_leftOnlySupport_iff.mp hw
  by_contra hnw1
  have hw2 : w ∈ secondNeighborPart G u :=
    Finset.mem_sdiff.mpr ⟨(G.mem_neighborFinset u w).mpr hwu, hnw1⟩
  obtain ⟨hlv1, hlv2⟩ := two_le_leftOnlySupport_of_mem_secondNeighborPart hv
  obtain ⟨hlw1, hlw2⟩ := two_le_leftOnlySupport_of_mem_secondNeighborPart hw2
  obtain ⟨z, huz, hvz, _, hwz_adj, hvz_adj⟩ :=
    star_center_of_two_le_leftOnlySupport hfree huv hlv1 hlv2
  obtain ⟨y, huy, hwy, _, _, hwy_adj⟩ :=
    star_center_of_two_le_leftOnlySupport hfree hwu hlw1 hlw2
  have hwz : G.Adj w z := hwz_adj w hw
  have hvy_ne : y ≠ v := fun heq ↦ hnvw (heq ▸ hwy.symm)
  by_cases hyz : y = z
  · subst hyz
    obtain ⟨x₁, hx₁, hx₁_ne_v⟩ := Finset.exists_mem_ne (by omega : 1 < #(leftOnlySupport G w u)) v
    obtain ⟨hx₁w, hx₁u, _, _⟩ := mem_leftOnlySupport_iff.mp hx₁
    have hx₁y : G.Adj x₁ y := hwy_adj x₁ hx₁
    obtain ⟨x₂, hx₂, hx₂_ne_x₁⟩ := Finset.exists_mem_ne (by omega : 1 < #(leftOnlySupport G v u)) x₁
    obtain ⟨hx₂v, hx₂u, hnu_x₂, _⟩ := mem_leftOnlySupport_iff.mp hx₂
    have hx₂y : G.Adj x₂ y := hvz_adj x₂ hx₂
    have hx₂w : x₂ ≠ w := fun heq ↦ hnu_x₂ (heq ▸ hwu)
    exact copy_book_two_of_disjoint_four_cycles huy.symm hx₂_ne_x₁.symm hwv
      hx₁y.ne.symm hx₂y.ne.symm hx₁u.symm hx₂u.symm hwy.ne.symm hvz.ne.symm hwu.ne huv.ne
      hx₁w.ne.symm hx₁_ne_v hx₂w hx₂v.ne.symm
      hx₁y.symm hx₁w.symm hwu.symm hx₂y.symm hx₂v.symm huv.symm hfree
  · obtain ⟨x₁, hx₁⟩ := Finset.card_pos.mp (by omega : 0 < #(leftOnlySupport G w u))
    obtain ⟨hx₁w, hx₁u, hnu_x₁, _⟩ := mem_leftOnlySupport_iff.mp hx₁
    have hx₁y : G.Adj x₁ y := hwy_adj x₁ hx₁
    have hx₁v : x₁ ≠ v := fun heq ↦ hnu_x₁ (heq ▸ huv)
    have hx₁z : x₁ ≠ z := fun heq ↦ hnu_x₁ (heq ▸ huz)
    exact copy_book_two_of_disjoint_four_cycles (u := u) (v := w)
      (x₁ := y) (x₂ := v) (y₁ := x₁) (y₂ := z)
      hwu hvy_ne hx₁z huy.ne huv.ne hwy.ne hwv hx₁u.symm huz.ne hx₁w.ne hwz.ne
      hx₁y.ne.symm hyz hx₁v.symm hvz.ne
      huy hx₁y.symm hx₁w.symm huv hvz hwz.symm hfree

/-- For distinct $v_1, v_2 \in N_2(u)$ in a $B_2$-free graph, the sets $L'_{u \setminus v_1}$
and $L'_{u \setminus v_2}$ are disjoint. -/
theorem disjoint_leftOnlySupport {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hfree : (bookCycleGraph 2).Free G) {u v₁ v₂ : V}
    (hv₁ : v₁ ∈ secondNeighborPart G u) (hv₂ : v₂ ∈ secondNeighborPart G u) (hne : v₁ ≠ v₂) :
    Disjoint (leftOnlySupport G u v₁) (leftOnlySupport G u v₂) := by
  rw [Finset.disjoint_left]
  intro w hw₁ hw₂
  have huv₁ : G.Adj u v₁ := (mem_secondNeighborPart_iff.mp hv₁).1
  have huv₂ : G.Adj u v₂ := (mem_secondNeighborPart_iff.mp hv₂).1
  obtain ⟨hwu, hwv₁, hnv₁w, _⟩ := mem_leftOnlySupport_iff.mp hw₁
  obtain ⟨_, hwv₂, hnv₂w, _⟩ := mem_leftOnlySupport_iff.mp hw₂
  obtain ⟨hlv₁1, hlv₁2⟩ := two_le_leftOnlySupport_of_mem_secondNeighborPart hv₁
  obtain ⟨hlv₂1, hlv₂2⟩ := two_le_leftOnlySupport_of_mem_secondNeighborPart hv₂
  obtain ⟨y, huy, hv₁y, _, hwy_adj, hv₁y_adj⟩ :=
    star_center_of_two_le_leftOnlySupport hfree huv₁ hlv₁1 hlv₁2
  obtain ⟨z, huz, hv₂z, _, hwz_adj, hv₂z_adj⟩ :=
    star_center_of_two_le_leftOnlySupport hfree huv₂ hlv₂1 hlv₂2
  have hwy : G.Adj w y := hwy_adj w hw₁
  have hwz : G.Adj w z := hwz_adj w hw₂
  have hv₂y_ne : v₂ ≠ y := fun heq ↦ hnv₂w (heq ▸ hwy.symm)
  have hv₁z_ne : v₁ ≠ z := fun heq ↦ hnv₁w (heq ▸ hwz.symm)
  by_cases hyz : y = z
  · subst hyz
    obtain ⟨x₁, hx₁, hx₁_ne_v₂⟩ :=
      Finset.exists_mem_ne (by omega : 1 < #(leftOnlySupport G v₁ u)) v₂
    obtain ⟨hx₁v₁, hx₁u, _, _⟩ := mem_leftOnlySupport_iff.mp hx₁
    have hx₁y : G.Adj x₁ y := hv₁y_adj x₁ hx₁
    obtain ⟨x₂, hx₂, hx₂_ne_x₁⟩ :=
      Finset.exists_mem_ne (by omega : 1 < #(leftOnlySupport G v₂ u)) x₁
    obtain ⟨hx₂v₂, hx₂u, hnu_x₂, _⟩ := mem_leftOnlySupport_iff.mp hx₂
    have hx₂y : G.Adj x₂ y := hv₂z_adj x₂ hx₂
    have hx₂v₁ : x₂ ≠ v₁ := fun heq ↦ hnu_x₂ (heq ▸ huv₁)
    exact copy_book_two_of_disjoint_four_cycles huy.symm hx₂_ne_x₁.symm hne
      hx₁y.ne.symm hx₂y.ne.symm hx₁u.symm hx₂u.symm hv₁y.ne.symm hv₂y_ne.symm huv₁.ne huv₂.ne
      hx₁v₁.ne.symm hx₁_ne_v₂ hx₂v₁ hx₂v₂.ne.symm
      hx₁y.symm hx₁v₁.symm huv₁.symm hx₂y.symm hx₂v₂.symm huv₂.symm hfree
  · exact copy_book_two_of_disjoint_four_cycles hwu hne hyz
      huv₁.ne huv₂.ne hwv₁ hwv₂ huy.ne huz.ne hwy.ne hwz.ne
      hv₁y.ne hv₁z_ne hv₂y_ne hv₂z.ne
      huv₁ hv₁y hwy.symm huv₂ hv₂z hwz.symm hfree

private lemma card_secondNeighborPart_mul_le {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hfree : (bookCycleGraph 2).Free G) (u : V)
    (hn : 2 ≤ Fintype.card V) :
    (#(secondNeighborPart G u) : ℝ) * Real.sqrt (Fintype.card V : ℝ) ≤
      (G.degree u : ℝ) * Real.log (Fintype.card V : ℝ) := by
  have hlog_pos : 0 < Real.log (Fintype.card V : ℝ) := Real.log_pos (by exact_mod_cast hn)
  have hdisj : (secondNeighborPart G u : Set V).PairwiseDisjoint (leftOnlySupport G u) :=
    fun _ hv₁ _ hv₂ hne ↦
      disjoint_leftOnlySupport hfree (Finset.mem_coe.mp hv₁) (Finset.mem_coe.mp hv₂) hne
  have hbi_sub : (secondNeighborPart G u).biUnion (leftOnlySupport G u) ⊆ G.neighborFinset u :=
    Finset.biUnion_subset.mpr fun _ _ x hx ↦
      (G.mem_neighborFinset u x).mpr (mem_leftOnlySupport_iff.mp hx).1
  have hsum_le : ∑ v ∈ secondNeighborPart G u, (#(leftOnlySupport G u v) : ℝ) ≤
      (G.degree u : ℝ) := by
    have hnat : ∑ v ∈ secondNeighborPart G u, #(leftOnlySupport G u v) ≤ G.degree u := by
      rw [← Finset.card_biUnion hdisj, ← SimpleGraph.card_neighborFinset_eq_degree]
      exact Finset.card_le_card hbi_sub
    exact_mod_cast hnat
  have hlow : (#(secondNeighborPart G u) : ℝ) *
      (Real.sqrt (Fintype.card V : ℝ) / Real.log (Fintype.card V : ℝ)) ≤
      ∑ v ∈ secondNeighborPart G u, (#(leftOnlySupport G u v) : ℝ) := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_le_sum fun v hv ↦ (mem_secondNeighborPart_iff.mp hv).2.2.le
  rw [mul_div_assoc'] at hlow
  exact (div_le_iff₀ hlog_pos).mp (hlow.trans hsum_le)

private lemma card_orderedPairs_le_add_degrees {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hfree : (bookCycleGraph 2).Free G) {u v : V}
    (huv : G.Adj u v) :
    #((((G.neighborFinset u).erase v) ×ˢ ((G.neighborFinset v).erase u)).filter
        fun p ↦ G.Adj p.1 p.2) ≤ G.degree u + G.degree v := by
  classical
  let U := (G.neighborFinset u).erase v ∪ (G.neighborFinset v).erase u
  let L := G.neighborFinset u ∩ G.neighborFinset v
  let H := auxPairGraph G u v
  have hmatch : H.matchingNumber ≤ 1 := matchingNumber_auxPairGraph_le_one hfree huv
  have hH_le : #H.edgeFinset ≤ #U := by
    rw [card_edgeFinset_auxPairGraph_eq_induce G u v]
    have h1 := SimpleGraph.card_edgeFinset_le_card_mul_matchingNumber (H.induce (U : Set V))
    rw [show Fintype.card ↑(U : Set V) = #U from Fintype.card_coe U] at h1
    exact h1.trans (by
      simpa using Nat.mul_le_mul_left #U
        ((SimpleGraph.matchingNumber_isContained ⟨SimpleGraph.Copy.induce H (U : Set V)⟩).trans
          hmatch))
  have hL_le : #(H.induce (L : Set V)).edgeFinset ≤ #L := by
    have h1 := SimpleGraph.card_edgeFinset_le_card_mul_matchingNumber (H.induce (L : Set V))
    rw [show Fintype.card ↑(L : Set V) = #L from Fintype.card_coe L] at h1
    exact h1.trans (by
      simpa using Nat.mul_le_mul_left #L
        ((SimpleGraph.matchingNumber_isContained ⟨SimpleGraph.Copy.induce H (L : Set V)⟩).trans
          hmatch))
  have hcard_sum : #U + #L = G.degree u + G.degree v - 2 := card_auxUnion_add_common_eq G huv
  rw [card_orderedPairs_eq_edgeFinset_add G u v]
  change #H.edgeFinset + #(H.induce (L : Set V)).edgeFinset ≤ G.degree u + G.degree v
  omega

private lemma star_card_edgeFinset_eq_degree {V : Type*} [Fintype V]
    (H : SimpleGraph V) [DecidableRel H.Adj] {z : V}
    (hz : ∀ x y : V, H.Adj x y → x = z ∨ y = z) :
    #H.edgeFinset = H.degree z := by
  classical
  have hsum := (SimpleGraph.sum_degrees_eq_twice_card_edges H).symm
  have hsplit := Finset.sum_erase_add (Finset.univ : Finset V) (fun a ↦ H.degree a)
    (Finset.mem_univ z)
  have hother : ∑ a ∈ (Finset.univ : Finset V).erase z, H.degree a = H.degree z := by
    have hz_eq : H.degree z =
        ∑ a ∈ (Finset.univ : Finset V).erase z, if H.Adj z a then 1 else 0 := by
      rw [← Finset.card_filter, ← SimpleGraph.card_neighborFinset_eq_degree]
      congr 1; ext a
      simp only [SimpleGraph.mem_neighborFinset, Finset.mem_filter, Finset.mem_erase,
        Finset.mem_univ, and_true]
      exact ⟨fun h ↦ ⟨h.ne.symm, h⟩, fun h ↦ h.2⟩
    rw [hz_eq]
    refine Finset.sum_congr rfl fun a ha ↦ ?_
    have haz : a ≠ z := (Finset.mem_erase.mp ha).1
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    split_ifs with hadj
    · have heq : H.neighborFinset a = {z} := by
        ext b; simp only [SimpleGraph.mem_neighborFinset, Finset.mem_singleton]
        exact ⟨fun hb ↦ (hz a b hb).resolve_left haz, fun hb ↦ hb ▸ hadj.symm⟩
      rw [heq, Finset.card_singleton]
    · rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro b hb
      rcases hz a b ((H.mem_neighborFinset a b).mp hb) with rfl | rfl
      · exact haz rfl
      · exact hadj ((H.mem_neighborFinset a b).mp hb).symm
  omega

private lemma star_induce_common_le {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hfree : (bookCycleGraph 2).Free G)
    {u v z : V} (huv : G.Adj u v)
    (hz : ∀ x y : V, (auxPairGraph G u v).Adj x y → x = z ∨ y = z) :
    let L := G.neighborFinset u ∩ G.neighborFinset v
    (z ∈ L → #((auxPairGraph G u v).induce (L : Set V)).edgeFinset ≤ 2) ∧
      (z ∉ L → #((auxPairGraph G u v).induce (L : Set V)).edgeFinset = 0) := by
  classical
  let H := auxPairGraph G u v
  let L := G.neighborFinset u ∩ G.neighborFinset v
  refine ⟨fun hzL ↦ ?_, fun hnzL ↦ ?_⟩
  · have hdeg : #((H.induce (L : Set V)).edgeFinset) = (H.induce (L : Set V)).degree ⟨z, hzL⟩ :=
      star_card_edgeFinset_eq_degree _ fun a b hab ↦ (hz a.1 b.1 hab).imp Subtype.ext Subtype.ext
    rw [hdeg, degree_induce_eq_card_filter H ⟨z, hzL⟩]
    by_cases hL3 : #L ≤ 3
    · have hsub : L.filter (H.Adj z ·) ⊆ L.erase z := fun a ha ↦
        Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp ha).2.ne.symm, (Finset.mem_filter.mp ha).1⟩
      have hcard := (Finset.card_le_card hsub).trans_eq (Finset.card_erase_of_mem hzL)
      change #(L.filter (H.Adj z ·)) ≤ 2
      omega
    · by_contra hgt
      have hgt1 : 1 < #(L.filter (H.Adj z ·)) := by
        change ¬ (#(L.filter (H.Adj z ·)) ≤ 2) at hgt
        omega
      obtain ⟨w₁, hw₁, w₂, hw₂, hw₁₂⟩ := Finset.one_lt_card.mp hgt1
      obtain ⟨hw₁L, hzw₁⟩ := Finset.mem_filter.mp hw₁
      obtain ⟨hw₂L, hzw₂⟩ := Finset.mem_filter.mp hw₂
      have hrem : (L \ {z, w₁, w₂}).Nonempty := by
        rw [← Finset.card_pos]
        have hs : #({z, w₁, w₂} : Finset V) ≤ 3 :=
          (Finset.card_insert_le _ _).trans (Nat.add_le_add_right Finset.card_le_two 1)
        have := Finset.card_sdiff_add_card_inter L {z, w₁, w₂}
        have := Finset.card_le_card (Finset.inter_subset_right : L ∩ {z, w₁, w₂} ⊆ {z, w₁, w₂})
        omega
      obtain ⟨w₃, hw₃⟩ := hrem
      obtain ⟨hw₃L, hw₃n⟩ := Finset.mem_sdiff.mp hw₃
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hw₃n
      obtain ⟨hw₃z, hw₃w₁, hw₃w₂⟩ := hw₃n
      have huz : G.Adj u z := (G.mem_neighborFinset u z).mp (Finset.mem_inter.mp hzL).1
      have hvz : G.Adj v z := (G.mem_neighborFinset v z).mp (Finset.mem_inter.mp hzL).2
      have huw₁ : G.Adj u w₁ := (G.mem_neighborFinset u w₁).mp (Finset.mem_inter.mp hw₁L).1
      have hvw₁ : G.Adj v w₁ := (G.mem_neighborFinset v w₁).mp (Finset.mem_inter.mp hw₁L).2
      have huw₂ : G.Adj u w₂ := (G.mem_neighborFinset u w₂).mp (Finset.mem_inter.mp hw₂L).1
      have hvw₂ : G.Adj v w₂ := (G.mem_neighborFinset v w₂).mp (Finset.mem_inter.mp hw₂L).2
      have huw₃ : G.Adj u w₃ := (G.mem_neighborFinset u w₃).mp (Finset.mem_inter.mp hw₃L).1
      have hvw₃ : G.Adj v w₃ := (G.mem_neighborFinset v w₃).mp (Finset.mem_inter.mp hw₃L).2
      have hzw₁G : G.Adj z w₁ := (auxPairGraph_adj.mp hzw₁).1
      have hzw₂G : G.Adj z w₂ := (auxPairGraph_adj.mp hzw₂).1
      exact copy_book_two_of_disjoint_four_cycles huw₁ hw₃w₂ hvz.ne
        huw₃.ne huw₂.ne (Ne.symm hw₃w₁) hw₁₂ huv.ne huz.ne
        hvw₁.ne.symm hzw₁G.ne.symm hvw₃.ne.symm hw₃z hvw₂.ne.symm hzw₂G.ne.symm
        huw₃ hvw₃.symm hvw₁ huw₂ hzw₂G.symm hzw₁G hfree
  · have h2 := two_mul_card_edgeFinset_induce H L
    have hzero : ∑ a ∈ L, #(L.filter (H.Adj a ·)) = 0 := Finset.sum_eq_zero fun a ha ↦ by
      rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro b hb
      rcases hz a b (Finset.mem_filter.mp hb).2 with rfl | rfl
      · exact hnzL ha
      · exact hnzL (Finset.mem_filter.mp hb).1
    rw [hzero] at h2
    change #(H.induce (L : Set V)).edgeFinset = 0
    omega

private lemma star_deg_le_add_leftOnlySupport {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {u v z : V} (huv : G.Adj u v) :
    (auxPairGraph G u v).degree z ≤
      G.degree u - (if z ∈ G.neighborFinset u ∩ G.neighborFinset v then 2 else 0) +
        #(leftOnlySupport G v u) := by
  classical
  let H := auxPairGraph G u v
  let L := G.neighborFinset u ∩ G.neighborFinset v
  have hsub_u : ∀ x : V, H.Adj z x → x ∈ G.neighborFinset u ∪ leftOnlySupport G v u :=
    fun x hzx ↦ by
    obtain ⟨hxG, ⟨huz, hzv, hvx, hxu⟩ | ⟨_, _, hux, _⟩⟩ := auxPairGraph_adj.mp hzx
    · by_cases hux' : G.Adj u x
      · exact Finset.mem_union_left _ ((G.mem_neighborFinset u x).mpr hux')
      · exact Finset.mem_union_right _
          (mem_leftOnlySupport_iff.mpr ⟨hvx, hxu, hux', z, huz, hzv, hxG.symm⟩)
    · exact Finset.mem_union_left _ ((G.mem_neighborFinset u x).mpr hux)
  by_cases hzL : z ∈ L
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hzL h)]
    have hz_adj_u : G.Adj u z := (G.mem_neighborFinset u z).mp (Finset.mem_inter.mp hzL).1
    have hz_adj_v : G.Adj v z := (G.mem_neighborFinset v z).mp (Finset.mem_inter.mp hzL).2
    have hnot_v : ¬ H.Adj z v := fun h ↦ by
      rcases (auxPairGraph_adj.mp h).2 with ⟨_, _, hvv, _⟩ | ⟨_, _, _, hvv⟩
      · exact G.loopless.irrefl v hvv
      · exact hvv rfl
    have hsub : H.neighborFinset z ⊆
        (((G.neighborFinset u).erase v).erase z) ∪ leftOnlySupport G v u := fun x hx ↦ by
      have hzx := (H.mem_neighborFinset z x).mp hx
      rcases Finset.mem_union.mp (hsub_u x hzx) with hxN | hxL
      · exact Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hzx.ne.symm,
          Finset.mem_erase.mpr ⟨fun h ↦ hnot_v (h ▸ hzx), hxN⟩⟩)
      · exact Finset.mem_union_right _ hxL
    have hz_er : z ∈ (G.neighborFinset u).erase v :=
      Finset.mem_erase.mpr ⟨hz_adj_v.ne.symm, (G.mem_neighborFinset u z).mpr hz_adj_u⟩
    have hcard_er : #(((G.neighborFinset u).erase v).erase z) = G.degree u - 2 := by
      rw [Finset.card_erase_of_mem hz_er,
        Finset.card_erase_of_mem ((G.mem_neighborFinset u v).mpr huv),
        SimpleGraph.card_neighborFinset_eq_degree]
      omega
    have hcard_sub := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    rwa [SimpleGraph.card_neighborFinset_eq_degree, hcard_er] at hcard_sub
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hzL)]
    have hsub : H.neighborFinset z ⊆ G.neighborFinset u ∪ leftOnlySupport G v u :=
      fun x hx ↦ hsub_u x ((H.mem_neighborFinset z x).mp hx)
    have hcard_sub := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    rwa [SimpleGraph.card_neighborFinset_eq_degree,
      SimpleGraph.card_neighborFinset_eq_degree] at hcard_sub

private lemma card_orderedPairs_le_of_mem_firstNeighborPart {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hfree : (bookCycleGraph 2).Free G)
    (hn : 256 ≤ Fintype.card V) {δ : ℝ} (hδ : ∀ w : V, δ ≤ (G.degree w : ℝ))
    {u v : V} (huv : G.Adj u v) (hv : v ∈ firstNeighborPart G u) :
    (#((((G.neighborFinset u).erase v) ×ˢ ((G.neighborFinset v).erase u)).filter
        fun p ↦ G.Adj p.1 p.2) : ℝ) ≤
      (G.degree u : ℝ) + (G.degree v : ℝ) - δ +
        Real.sqrt (Fintype.card V : ℝ) / Real.log (Fintype.card V : ℝ) := by
  classical
  have : Nonempty V := ⟨u⟩
  let H := auxPairGraph G u v
  let L := G.neighborFinset u ∩ G.neighborFinset v
  have hord := card_orderedPairs_eq_edgeFinset_add G u v
  rcases star_or_triangle_of_matchingNumber_le_one H (matchingNumber_auxPairGraph_le_one hfree huv)
      with ⟨z, hz⟩ | ⟨a, b, c, hab, hac, hbc, hadj_ab, hadj_bc, hadj_ac, hsupp, hedge3⟩
  · have hdeg_z_eq : #H.edgeFinset = H.degree z := star_card_edgeFinset_eq_degree H hz
    have hz_deg_u := star_deg_le_add_leftOnlySupport (z := z) huv
    have hz_deg_v := star_deg_le_add_leftOnlySupport (z := z) huv.symm
    rw [Finset.inter_comm] at hz_deg_v
    have hH_sym : (auxPairGraph G v u).degree z = H.degree z := by
      simp_rw [← SimpleGraph.card_neighborFinset_eq_degree]
      congr 1; ext x; dsimp only [H]
      simp only [SimpleGraph.mem_neighborFinset, auxPairGraph_adj]
      exact ⟨fun ⟨hx, h⟩ ↦ ⟨hx, h.symm⟩, fun ⟨hx, h⟩ ↦ ⟨hx, h.symm⟩⟩
    rw [hH_sym] at hz_deg_v
    change H.degree z ≤ (G.degree u - if z ∈ L then 2 else 0) + #(leftOnlySupport G v u)
      at hz_deg_u
    change H.degree z ≤ (G.degree v - if z ∈ L then 2 else 0) + #(leftOnlySupport G u v)
      at hz_deg_v
    obtain ⟨hL_in, hL_out⟩ := star_induce_common_le hfree huv hz
    change (z ∈ L → #(H.induce (L : Set V)).edgeFinset ≤ 2) at hL_in
    change (z ∉ L → #(H.induce (L : Set V)).edgeFinset = 0) at hL_out
    have hmin : (#H.edgeFinset + #(H.induce (L : Set V)).edgeFinset : ℕ) ≤
        min (G.degree u + #(leftOnlySupport G v u))
            (G.degree v + #(leftOnlySupport G u v)) := by
      by_cases hzL : z ∈ L
      · have hz_adj_u : G.Adj u z := (G.mem_neighborFinset u z).mp (Finset.mem_inter.mp hzL).1
        have hz_adj_v : G.Adj v z := (G.mem_neighborFinset v z).mp (Finset.mem_inter.mp hzL).2
        have hdu_ge2 : 2 ≤ G.degree u := by
          have hsub : ({v, z} : Finset V) ⊆ G.neighborFinset u := fun x hx ↦ by
            rcases Finset.mem_insert.mp hx with hxv | hx'
            · rw [hxv]; exact (G.mem_neighborFinset u v).mpr huv
            · rw [Finset.mem_singleton.mp hx']; exact (G.mem_neighborFinset u z).mpr hz_adj_u
          have hc := Finset.card_le_card hsub
          rwa [Finset.card_pair hz_adj_v.ne, SimpleGraph.card_neighborFinset_eq_degree] at hc
        have hdv_ge2 : 2 ≤ G.degree v := by
          have hsub : ({u, z} : Finset V) ⊆ G.neighborFinset v := fun x hx ↦ by
            rcases Finset.mem_insert.mp hx with hxu | hx'
            · rw [hxu]; exact (G.mem_neighborFinset v u).mpr huv.symm
            · rw [Finset.mem_singleton.mp hx']; exact (G.mem_neighborFinset v z).mpr hz_adj_v
          have hc := Finset.card_le_card hsub
          rwa [Finset.card_pair hz_adj_u.ne, SimpleGraph.card_neighborFinset_eq_degree] at hc
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd hzL h)] at hz_deg_u hz_deg_v
        have hL_le2 := hL_in hzL
        exact le_min (by omega) (by omega)
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hzL)] at hz_deg_u hz_deg_v
        have hL_eq0 := hL_out hzL
        exact le_min (by omega) (by omega)
    have hdu := hδ u
    have hdv := hδ v
    have h1 : (#H.edgeFinset : ℝ) + (#(H.induce (L : Set V)).edgeFinset : ℝ) ≤
        (G.degree u : ℝ) + (#(leftOnlySupport G v u) : ℝ) := by
      exact_mod_cast hmin.trans (min_le_left _ _)
    have h2 : (#H.edgeFinset : ℝ) + (#(H.induce (L : Set V)).edgeFinset : ℝ) ≤
        (G.degree v : ℝ) + (#(leftOnlySupport G u v) : ℝ) := by
      exact_mod_cast hmin.trans (min_le_right _ _)
    rw [hord]
    change ((#H.edgeFinset + #(H.induce (L : Set V)).edgeFinset : ℕ) : ℝ) ≤ _
    push_cast
    rcases (mem_firstNeighborPart_iff.mp hv).2 with hvu_small | huv_small <;> linarith
  · have hsub_abc : ∀ x ∈ ({a, b, c} : Finset V), x ≠ v := fun x hx ↦ by
      obtain ⟨y, hxy⟩ := (hsupp x).mpr (by simpa using hx)
      rcases (auxPairGraph_adj.mp hxy).2 with ⟨_, hxv, _, _⟩ | ⟨hvx, _, _, _⟩
      · exact hxv
      · exact hvx.ne.symm
    have hdu3 : 3 ≤ G.degree u := by
      have hedge_u : ∀ {x y : V}, H.Adj x y → (G.Adj u x ∧ x ≠ v) ∨ (G.Adj u y ∧ y ≠ v) :=
        fun {x y} hxy ↦ by
          rcases (auxPairGraph_adj.mp hxy).2 with ⟨hux, hxv, _, _⟩ | ⟨_, _, huy, hyv⟩
          · exact Or.inl ⟨hux, hxv⟩
          · exact Or.inr ⟨huy, hyv⟩
      let S := ({a, b, c} : Finset V).filter fun x ↦ G.Adj u x ∧ x ≠ v
      have h2_in : 2 ≤ #S := by
        have hpair : ∀ x y : V, x ≠ y → (G.Adj u x ∧ x ≠ v) → (G.Adj u y ∧ y ≠ v) →
            x ∈ ({a, b, c} : Finset V) → y ∈ ({a, b, c} : Finset V) → 2 ≤ #S :=
          fun x y hxy hx' hy' hx hy ↦ by
            have hsub : ({x, y} : Finset V) ⊆ S := fun z hz ↦ Finset.mem_filter.mpr (by
              rcases Finset.mem_insert.mp hz with rfl | hz'
              · exact ⟨hx, hx'⟩
              · rw [Finset.mem_singleton.mp hz']; exact ⟨hy, hy'⟩)
            simpa [Finset.card_pair hxy] using Finset.card_le_card hsub
        rcases hedge_u hadj_ab with ha' | hb'
        · rcases hedge_u hadj_bc with hb'' | hc'
          · exact hpair a b hab ha' hb'' (by simp) (by simp)
          · exact hpair a c hac ha' hc' (by simp) (by simp)
        · rcases hedge_u hadj_ac with ha'' | hc'
          · exact hpair a b hab ha'' hb' (by simp) (by simp)
          · exact hpair b c hbc hb' hc' (by simp) (by simp)
      have hsub : insert v S ⊆ G.neighborFinset u := fun x hx ↦ by
        rcases Finset.mem_insert.mp hx with hxv | hx'
        · rw [hxv]; exact (G.mem_neighborFinset u v).mpr huv
        · exact (G.mem_neighborFinset u x).mpr (Finset.mem_filter.mp hx').2.1
      have hvn : v ∉ S := fun h ↦ (Finset.mem_filter.mp h).2.2 rfl
      have hc := Finset.card_le_card hsub
      rw [Finset.card_insert_of_notMem hvn, SimpleGraph.card_neighborFinset_eq_degree] at hc
      omega
    have hsqrt_ge2 := two_le_sqrt_div_log_of_256_le hn
    have hdu := hδ u
    have hdv := hδ v
    rw [hord]
    change ((#H.edgeFinset + #(H.induce (L : Set V)).edgeFinset : ℕ) : ℝ) ≤ _
    push_cast
    by_cases hall_L : a ∈ L ∧ b ∈ L ∧ c ∈ L
    · obtain ⟨haL, hbL, hcL⟩ := hall_L
      have hsub_L : #(H.induce (L : Set V)).edgeFinset ≤ #H.edgeFinset :=
        Finset.card_le_card_of_injOn (Sym2.map Subtype.val)
          (fun e he ↦ by
            induction e using Sym2.ind with
            | _ x y => exact Finset.mem_coe.mpr (SimpleGraph.mem_edgeFinset.mpr
                ((H.induce (L : Set V)).mem_edgeSet.mp (SimpleGraph.mem_edgeFinset.mp he))))
          (fun _ _ _ _ heq ↦ Sym2.map.injective Subtype.val_injective heq)
      have hle6_real : (#H.edgeFinset : ℝ) + (#(H.induce (L : Set V)).edgeFinset : ℝ) ≤ 6 := by
        exact_mod_cast (by omega : #H.edgeFinset + #(H.induce (L : Set V)).edgeFinset ≤ 6)
      have hdu4 : 4 ≤ G.degree u := by
        have hsub : ({v, a, b, c} : Finset V) ⊆ G.neighborFinset u := fun x hx ↦ by
          rcases Finset.mem_insert.mp hx with hxv | hx1
          · rw [hxv]; exact (G.mem_neighborFinset u v).mpr huv
          · rcases Finset.mem_insert.mp hx1 with hxa | hx2
            · rw [hxa]; exact (Finset.mem_inter.mp haL).1
            · rcases Finset.mem_insert.mp hx2 with hxb | hx3
              · rw [hxb]; exact (Finset.mem_inter.mp hbL).1
              · rw [Finset.mem_singleton.mp hx3]; exact (Finset.mem_inter.mp hcL).1
        have hv_n : v ∉ ({a, b, c} : Finset V) := fun h ↦ (hsub_abc v h) rfl
        have hc := Finset.card_le_card hsub
        rwa [Finset.card_insert_of_notMem hv_n, Finset.card_insert_of_notMem (by simp [hab, hac]),
          Finset.card_pair hbc, SimpleGraph.card_neighborFinset_eq_degree] at hc
      have hdu4_real : (4 : ℝ) ≤ G.degree u := by exact_mod_cast hdu4
      linarith
    · have hL_le1 : #(H.induce (L : Set V)).edgeFinset ≤ 1 := by
        let S := ({a, b, c} : Finset V) ∩ L
        have hS_lt3 : S ≠ {a, b, c} := fun heq ↦ hall_L
          ⟨(Finset.mem_inter.mp (heq ▸ (by simp : a ∈ ({a, b, c} : Finset V)))).2,
           (Finset.mem_inter.mp (heq ▸ (by simp : b ∈ ({a, b, c} : Finset V)))).2,
           (Finset.mem_inter.mp (heq ▸ (by simp : c ∈ ({a, b, c} : Finset V)))).2⟩
        have hcard3 : #({a, b, c} : Finset V) = 3 := by
          rw [Finset.card_insert_of_notMem (by simp [hab, hac]), Finset.card_pair hbc]
        have hS_lt : #S < 3 := hcard3 ▸ Finset.card_lt_card
          (_root_.ssubset_iff_subset_ne.mpr ⟨Finset.inter_subset_left, hS_lt3⟩)
        have h2 := two_mul_card_edgeFinset_induce H L
        have hsum_S : ∑ x ∈ L, #(L.filter (H.Adj x ·)) ≤ ∑ _x ∈ S, (#S - 1) := by
          rw [← Finset.sum_subset (Finset.inter_subset_right : S ⊆ L) (fun x hxL hxS ↦ by
            rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
            intro y hy
            exact hxS (Finset.mem_inter.mpr
              ⟨by simp [(hsupp x).mp ⟨y, (Finset.mem_filter.mp hy).2⟩], hxL⟩))]
          refine Finset.sum_le_sum fun x hxS ↦ ?_
          have hfilt_sub : L.filter (H.Adj x ·) ⊆ S.erase x := fun y hy ↦ by
            obtain ⟨hyL, hxy⟩ := Finset.mem_filter.mp hy
            exact Finset.mem_erase.mpr ⟨hxy.ne.symm,
              Finset.mem_inter.mpr ⟨by simp [(hsupp y).mp ⟨x, hxy.symm⟩], hyL⟩⟩
          exact (Finset.card_le_card hfilt_sub).trans_eq (Finset.card_erase_of_mem hxS)
        have hbound : ∑ _x ∈ S, (#S - 1) ≤ 2 := by
          rw [Finset.sum_const, smul_eq_mul]
          rcases le_or_gt #S 1 with h01 | h2
          · have h0_1 : #S = 0 ∨ #S = 1 := by omega
            rcases h0_1 with hc0 | hc0 <;> simp [hc0]
          · have : #S = 2 := by omega
            simp [this]
        omega
      have hle4_real :
          (#H.edgeFinset : ℝ) + (#(H.induce (L : Set V)).edgeFinset : ℝ) ≤ 4 := by
        exact_mod_cast (by omega : #H.edgeFinset + #(H.induce (L : Set V)).edgeFinset ≤ 4)
      have hdu_real : (3 : ℝ) ≤ G.degree u := by exact_mod_cast hdu3
      linarith

/-- For any $B_2$-free graph $G$ on $n \ge 256$ vertices with minimum degree at least
$\delta \ge 0$,
$8 N(C_4, G) \le 2 \sum_{u} d(u)^2 - 2 e(G)(1 - \frac{\log n}{\sqrt{n}})\delta +
2 e(G)\frac{\sqrt{n}}{\log n}$. -/
theorem eight_mul_goodFourCycleCount_le {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hfree : (bookCycleGraph 2).Free G) (hn : 256 ≤ Fintype.card V)
    {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ : ∀ u : V, δ ≤ (G.degree u : ℝ)) :
    8 * (goodFourCycleCount G 2 : ℝ) ≤
      2 * ∑ u : V, (G.degree u : ℝ) ^ 2 -
        2 * (#G.edgeFinset : ℝ) *
          (1 - Real.log (Fintype.card V : ℝ) / Real.sqrt (Fintype.card V : ℝ)) * δ +
        2 * (#G.edgeFinset : ℝ) *
          (Real.sqrt (Fintype.card V : ℝ) / Real.log (Fintype.card V : ℝ)) := by
  classical
  have h2n : 2 ≤ Fintype.card V := by omega
  have hn_pos : 0 < (Fintype.card V : ℝ) := by exact_mod_cast (by omega : 0 < Fintype.card V)
  have hsqrt_pos : 0 < Real.sqrt (Fintype.card V : ℝ) := Real.sqrt_pos.mpr hn_pos
  have hlog_pos : 0 < Real.log (Fintype.card V : ℝ) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < Fintype.card V))
  have hsum_deg_eq : (∑ u : V, (G.degree u : ℝ)) = 2 * (#G.edgeFinset : ℝ) := by
    exact_mod_cast SimpleGraph.sum_degrees_eq_twice_card_edges G
  have h8 : 8 * (goodFourCycleCount G 2 : ℝ) ≤
      ∑ u : V, ∑ v ∈ G.neighborFinset u,
        if v ∈ firstNeighborPart G u then
          (G.degree u : ℝ) + (G.degree v : ℝ) - δ +
            Real.sqrt (Fintype.card V : ℝ) / Real.log (Fintype.card V : ℝ)
        else (G.degree u : ℝ) + (G.degree v : ℝ) := by
    have hle_nat : 8 * goodFourCycleCount G 2 ≤
        ∑ u : V, ∑ v ∈ G.neighborFinset u,
          #((((G.neighborFinset u).erase v) ×ˢ ((G.neighborFinset v).erase u)).filter
            fun p ↦ G.Adj p.1 p.2) := by
      calc 8 * goodFourCycleCount G 2
          ≤ 8 * #(fourCycles G) := Nat.mul_le_mul_left 8 (goodFourCycleCount_le_card_fourCycles G 2)
        _ = ∑ u : V, ∑ v ∈ G.neighborFinset u,
              #(let _ := Classical.propDecidable; (fourCycles G).filter fun C ↦ C.Adj u v) :=
            eight_mul_card_fourCycles_eq_sum G
        _ ≤ _ := Finset.sum_le_sum fun u _ ↦ Finset.sum_le_sum fun v hv ↦
            card_fourCycles_adj_le_orderedPairs G ((G.mem_neighborFinset u v).mp hv)
    have hle_real : 8 * (goodFourCycleCount G 2 : ℝ) ≤
        ∑ u : V, ∑ v ∈ G.neighborFinset u,
          (#((((G.neighborFinset u).erase v) ×ˢ ((G.neighborFinset v).erase u)).filter
            fun p ↦ G.Adj p.1 p.2) : ℝ) := by exact_mod_cast hle_nat
    refine hle_real.trans (Finset.sum_le_sum fun u _ ↦ Finset.sum_le_sum fun v hv ↦ ?_)
    have huv : G.Adj u v := (G.mem_neighborFinset u v).mp hv
    split_ifs with hv1
    · exact card_orderedPairs_le_of_mem_firstNeighborPart hfree hn hδ huv hv1
    · exact_mod_cast card_orderedPairs_le_add_degrees hfree huv
  have hsplit_sum :
      (∑ u : V, ∑ v ∈ G.neighborFinset u,
        if v ∈ firstNeighborPart G u then
          (G.degree u : ℝ) + (G.degree v : ℝ) - δ +
            Real.sqrt (Fintype.card V : ℝ) / Real.log (Fintype.card V : ℝ)
        else (G.degree u : ℝ) + (G.degree v : ℝ)) =
      (∑ u : V, ∑ v ∈ G.neighborFinset u, ((G.degree u : ℝ) + (G.degree v : ℝ))) +
        ∑ u : V, (#(firstNeighborPart G u) : ℝ) *
          (-δ + Real.sqrt (Fintype.card V : ℝ) / Real.log (Fintype.card V : ℝ)) := by
    have hinner : ∀ u : V,
        ∑ v ∈ G.neighborFinset u,
          (if v ∈ firstNeighborPart G u then
            (G.degree u : ℝ) + (G.degree v : ℝ) - δ +
              Real.sqrt (Fintype.card V : ℝ) / Real.log (Fintype.card V : ℝ)
          else (G.degree u : ℝ) + (G.degree v : ℝ)) =
        ∑ v ∈ G.neighborFinset u, ((G.degree u : ℝ) + (G.degree v : ℝ)) +
          #(firstNeighborPart G u) *
            (-δ + Real.sqrt (Fintype.card V : ℝ) / Real.log (Fintype.card V : ℝ)) := fun u ↦ by
      have hite : ∀ v ∈ G.neighborFinset u,
          (if v ∈ firstNeighborPart G u then
            (G.degree u : ℝ) + (G.degree v : ℝ) - δ +
              Real.sqrt (Fintype.card V : ℝ) / Real.log (Fintype.card V : ℝ)
          else (G.degree u : ℝ) + (G.degree v : ℝ)) =
          ((G.degree u : ℝ) + (G.degree v : ℝ)) +
            if v ∈ firstNeighborPart G u then
              -δ + Real.sqrt (Fintype.card V : ℝ) / Real.log (Fintype.card V : ℝ)
            else 0 := fun _ _ ↦ by split_ifs <;> ring
      rw [Finset.sum_congr rfl hite, Finset.sum_add_distrib, ← Finset.sum_filter]
      congr 1
      have hfilt : (G.neighborFinset u).filter (· ∈ firstNeighborPart G u) =
          firstNeighborPart G u := by
        ext v
        simp only [Finset.mem_filter, mem_firstNeighborPart_iff, SimpleGraph.mem_neighborFinset]
        tauto
      rw [hfilt, Finset.sum_const, nsmul_eq_mul]
    simp_rw [hinner, Finset.sum_add_distrib]
  have hbase_sum : (∑ u : V, ∑ v ∈ G.neighborFinset u, ((G.degree u : ℝ) + (G.degree v : ℝ))) =
      2 * ∑ u : V, (G.degree u : ℝ) ^ 2 := by
    exact_mod_cast sum_neighbor_add_degree_eq G
  have hN1_card : ∀ u : V,
      (#(firstNeighborPart G u) : ℝ) + (#(secondNeighborPart G u) : ℝ) = (G.degree u : ℝ) := by
    intro u
    have hsub : firstNeighborPart G u ⊆ G.neighborFinset u := fun v hv ↦
      (G.mem_neighborFinset u v).mpr (mem_firstNeighborPart_iff.mp hv).1
    have hc := Finset.card_sdiff_add_card_eq_card hsub
    rw [SimpleGraph.card_neighborFinset_eq_degree, ← secondNeighborPart_def] at hc
    have hcr : ((#(secondNeighborPart G u) + #(firstNeighborPart G u) : ℕ) : ℝ) =
        ((G.degree u : ℕ) : ℝ) := by exact_mod_cast hc
    push_cast at hcr; linarith
  have hN1_ge : ∑ u : V, (#(firstNeighborPart G u) : ℝ) ≥
      2 * (#G.edgeFinset : ℝ) *
        (1 - Real.log (Fintype.card V : ℝ) / Real.sqrt (Fintype.card V : ℝ)) := by
    have hterm : ∀ u : V, (G.degree u : ℝ) *
          (1 - Real.log (Fintype.card V : ℝ) / Real.sqrt (Fintype.card V : ℝ)) ≤
        (#(firstNeighborPart G u) : ℝ) := fun u ↦ by
      have h2_div : (#(secondNeighborPart G u) : ℝ) ≤
          (G.degree u : ℝ) * Real.log (Fintype.card V : ℝ) / Real.sqrt (Fintype.card V : ℝ) :=
        (le_div_iff₀ hsqrt_pos).mpr (card_secondNeighborPart_mul_le hfree u h2n)
      have hu_eq := hN1_card u
      linarith [show (G.degree u : ℝ) * (1 - Real.log (Fintype.card V : ℝ) /
          Real.sqrt (Fintype.card V : ℝ)) = (G.degree u : ℝ) -
          (G.degree u : ℝ) * Real.log (Fintype.card V : ℝ) /
          Real.sqrt (Fintype.card V : ℝ) by ring]
    calc 2 * (#G.edgeFinset : ℝ) *
            (1 - Real.log (Fintype.card V : ℝ) / Real.sqrt (Fintype.card V : ℝ))
        = ∑ u : V, (G.degree u : ℝ) *
            (1 - Real.log (Fintype.card V : ℝ) / Real.sqrt (Fintype.card V : ℝ)) := by
          rw [← Finset.sum_mul, hsum_deg_eq]
      _ ≤ ∑ u : V, (#(firstNeighborPart G u) : ℝ) := Finset.sum_le_sum fun u _ ↦ hterm u
  have hN1_le_deg : ∑ u : V, (#(firstNeighborPart G u) : ℝ) ≤ 2 * (#G.edgeFinset : ℝ) := by
    rw [← hsum_deg_eq]
    refine Finset.sum_le_sum fun u _ ↦ ?_
    have := hN1_card u
    have : 0 ≤ (#(secondNeighborPart G u) : ℝ) := Nat.cast_nonneg _
    linarith
  have hterm_split :
      (∑ u : V, (#(firstNeighborPart G u) : ℝ) *
          (-δ + Real.sqrt (Fintype.card V : ℝ) / Real.log (Fintype.card V : ℝ))) =
      (-δ) * ∑ u : V, (#(firstNeighborPart G u) : ℝ) +
        (Real.sqrt (Fintype.card V : ℝ) / Real.log (Fintype.card V : ℝ)) *
          ∑ u : V, (#(firstNeighborPart G u) : ℝ) := by
    have hcon : ∀ u : V, (#(firstNeighborPart G u) : ℝ) *
          (-δ + Real.sqrt (Fintype.card V : ℝ) / Real.log (Fintype.card V : ℝ)) =
        (-δ) * (#(firstNeighborPart G u) : ℝ) +
          (Real.sqrt (Fintype.card V : ℝ) / Real.log (Fintype.card V : ℝ)) *
            (#(firstNeighborPart G u) : ℝ) := fun _ ↦ by ring
    simp_rw [hcon, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hterm1 : (-δ) * ∑ u : V, (#(firstNeighborPart G u) : ℝ) ≤
      -2 * (#G.edgeFinset : ℝ) *
        (1 - Real.log (Fintype.card V : ℝ) / Real.sqrt (Fintype.card V : ℝ)) * δ := by
    have hmul := mul_le_mul_of_nonneg_left hN1_ge hδ0
    linarith
  have hterm2 : (Real.sqrt (Fintype.card V : ℝ) / Real.log (Fintype.card V : ℝ)) *
        ∑ u : V, (#(firstNeighborPart G u) : ℝ) ≤
      2 * (#G.edgeFinset : ℝ) *
        (Real.sqrt (Fintype.card V : ℝ) / Real.log (Fintype.card V : ℝ)) := by
    have hmul := mul_le_mul_of_nonneg_right hN1_le_deg (div_nonneg hsqrt_pos.le hlog_pos.le)
    linarith
  linarith

end BookTwoCombinatorial

end Papers.arxiv_2604_11366
