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

public import PaperLib.Combinatorics.ExtremalGraphTheory.BipartiteTuran
public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_2604_11366.Defs

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2604_11366.CodegreeHypergraph

/-!
# Improved Bipartite Turán Bound for $B_2 = K_2 \mathbin{\square} S_2$

Formalization of Section 5 (`sec: Bt bipartite`) of `arXiv:2604.11366v1`, establishing the
structural good-pair blocking bound on $N_2(C_4, G)$, the minimum-degree bound for $B_2$-free
bipartite graphs, and the improved upper bound
$\mathrm{ex}_{\mathrm{bip}}(n, B_2) \le 0.468(1 + o(1)) n^{3/2}$.

## Main declarations

* `commonNeighborsFinset_pair_eq_of_isGoodSet`, `codegree_mul_sub_two_le_card_part_of_isGoodSet`:
  for a good $2$-subset $S \subseteq V_1$ in a $B_2$-free bipartite graph, distinct common
  neighbors $v_1, v_2 \in N(S)$ satisfy $N(v_1) \cap N(v_2) = S$, whence
  $d(S)(\delta - 2) \le |V_1| - 2$.
* `four_mul_bipGoodFourCycleCount_two_le`: refined upper bound
  $4 N_2(C_4, G) \le \sum_{v \in V_2} d(v)^2 - 2\delta \sum_{S \subseteq V_1\text{ good}} d(S)$.
* `eventually_card_edgeFinset_le_of_isBipartite_free_bookCycleGraph_two`: asymptotic edge bound for
  $B_2$-free bipartite graphs of minimum degree $\delta(G) \ge c \sqrt{n}$.
* `eventually_bipartiteExtremalNumber_bookCycleGraph_two_le`: upper bound
  $\mathrm{ex}_{\mathrm{bip}}(n, B_2) \le 0.468 (1 + \varepsilon) n^{3/2}$ for large $n$.

## Source correspondence

* `eq: bip new uppwer bound of Q2` (`main.tex:1867`): `four_mul_bipGoodFourCycleCount_two_le`
* `eq: bio lower bound of good pairs` (`main.tex:1877–1885`):
  `commonNeighborsFinset_pair_eq_of_isGoodSet`, `codegree_mul_sub_two_le_card_part_of_isGoodSet`
* `lem: B2 free bipartite` (`main.tex:1835–1901`):
  `max_sqrt_bipartiteBookTwo_eq`,
  `eventually_card_edgeFinset_le_of_isBipartite_free_bookCycleGraph_two`
* `thm: bipartite upper and lower bound of B2` (`main.tex:480–485`, `main.tex:1903–1919`):
  `eventually_bipartiteExtremalNumber_bookCycleGraph_two_le`

## Formalization Notes

None.
-/

public section

open Finset
open scoped SimpleGraph

namespace Papers.arxiv_2604_11366

/-! ### Good $2$-Set Blocking and Refined Upper Bound on $4 N_2(C_4, G)$ -/

section BipartiteGoodPairs

/-- In a $B_2$-free bipartite graph with bipartition $(X, Y)$, an edge $uv$ ($u \in X$, $v \in Y$)
can extend to at most one good $2$-subset $\{v, w\} \subseteq Y$ having $u$ as a common neighbor. -/
private lemma eq_of_isGoodSet_pair_of_adj {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {X Y : Set V}
    (hbip : G.IsBipartiteWith X Y) (hfree : (bookCycleGraph 2).Free G)
    {u v w₁ w₂ : V} (huX : u ∈ X) (hvY : v ∈ Y) (hw₁Y : w₁ ∈ Y) (hw₂Y : w₂ ∈ Y)
    (hw₁v : w₁ ≠ v) (hw₂v : w₂ ≠ v)
    (hg₁ : IsGoodSet G {v, w₁}) (hg₂ : IsGoodSet G {v, w₂})
    (hu₁ : u ∈ commonNeighborsFinset G {v, w₁}) (hu₂ : u ∈ commonNeighborsFinset G {v, w₂}) :
    w₁ = w₂ := by
  by_contra hne
  have hc₁ : 3 ≤ #(commonNeighborsFinset G {v, w₁}) := by
    have hg := isGoodSet_iff.mp hg₁
    rwa [Finset.card_pair hw₁v.symm, codegree_def] at hg
  have hc₂ : 3 ≤ #(commonNeighborsFinset G {v, w₂}) := by
    have hg := isGoodSet_iff.mp hg₂
    rwa [Finset.card_pair hw₂v.symm, codegree_def] at hg
  have her₁ : 0 < #((commonNeighborsFinset G {v, w₁}).erase u) := by
    rw [Finset.card_erase_of_mem hu₁]; omega
  obtain ⟨u₁, hu₁_mem⟩ := Finset.card_pos.mp her₁
  obtain ⟨hu₁u, hu₁_cn⟩ := Finset.mem_erase.mp hu₁_mem
  have her₂ : 0 < #(((commonNeighborsFinset G {v, w₂}).erase u).erase u₁) := by
    have h1 : #(commonNeighborsFinset G {v, w₂}) - 1 ≤
        #((commonNeighborsFinset G {v, w₂}).erase u) := Finset.pred_card_le_card_erase
    have h2 : #((commonNeighborsFinset G {v, w₂}).erase u) - 1 ≤
        #(((commonNeighborsFinset G {v, w₂}).erase u).erase u₁) := Finset.pred_card_le_card_erase
    omega
  obtain ⟨u₂, hu₂_mem⟩ := Finset.card_pos.mp her₂
  obtain ⟨hu₂u₁, hu₂_er⟩ := Finset.mem_erase.mp hu₂_mem
  obtain ⟨hu₂u, hu₂_cn⟩ := Finset.mem_erase.mp hu₂_er
  have huv : G.Adj u v := (mem_commonNeighborsFinset.mp hu₁ v (by simp)).symm
  have hu₁v : G.Adj v u₁ := mem_commonNeighborsFinset.mp hu₁_cn v (by simp)
  have hu₁w₁ : G.Adj w₁ u₁ := mem_commonNeighborsFinset.mp hu₁_cn w₁ (by simp)
  have hu₂v : G.Adj v u₂ := mem_commonNeighborsFinset.mp hu₂_cn v (by simp)
  have hu₂w₂ : G.Adj w₂ u₂ := mem_commonNeighborsFinset.mp hu₂_cn w₂ (by simp)
  have hu₁X : u₁ ∈ X := hbip.symm.mem_of_mem_adj hvY hu₁v
  have hu₂X : u₂ ∈ X := hbip.symm.mem_of_mem_adj hvY hu₂v
  let x : Fin 2 → V := ![w₁, w₂]
  let y : Fin 2 → V := ![u₁, u₂]
  have hxY : ∀ k, x k ∈ Y := fun k ↦ by fin_cases k <;> assumption
  have hyX : ∀ k, y k ∈ X := fun k ↦ by fin_cases k <;> assumption
  have hx_inj : Function.Injective x := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all [x]
  have hy_inj : Function.Injective y := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all [y, eq_comm]
  exact hfree ⟨copyBookCycleGraph u v x y huv hx_inj hy_inj
    (fun k heq ↦ Set.disjoint_left.mp hbip.disjoint huX (heq ▸ hxY k))
    (fun k ↦ by fin_cases k <;> simp [x, hw₁v.symm, hw₂v.symm])
    (fun k ↦ by fin_cases k <;> simp [y, hu₁u.symm, hu₂u.symm])
    (fun k heq ↦ Set.disjoint_left.mp hbip.disjoint (hyX k) (heq ▸ hvY))
    (fun j k heq ↦ Set.disjoint_left.mp hbip.disjoint (hyX k) (heq ▸ hxY j))
    (fun k ↦ by
      fin_cases k
      · exact (mem_commonNeighborsFinset.mp hu₁ w₁ (by simp)).symm
      · exact (mem_commonNeighborsFinset.mp hu₂ w₂ (by simp)).symm)
    (fun k ↦ by fin_cases k <;> simp [x, y, hu₁w₁, hu₂w₂])
    (fun k ↦ by fin_cases k <;> simp [y, hu₁v.symm, hu₂v.symm])⟩

/-- In a $B_2$-free bipartite graph with bipartition $(X, Y)$, if $\{u_1, u_2\} \subseteq X$ and
$\{v_1, v_2\} \subseteq Y$ are good $2$-subsets with $v_1 \in N(u_1, u_2)$ and
$u_1 \in N(v_1, v_2)$, a copy of $B_2$ arises, yielding a contradiction. -/
private lemma not_both_sides_good_of_adj {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {X Y : Set V}
    (hbip : G.IsBipartiteWith X Y) (hfree : (bookCycleGraph 2).Free G)
    {u₁ u₂ v₁ v₂ : V} (hu₁X : u₁ ∈ X) (hu₂X : u₂ ∈ X) (hu : u₁ ≠ u₂)
    (hv₁Y : v₁ ∈ Y) (hv₂Y : v₂ ∈ Y) (hv : v₁ ≠ v₂)
    (hgU : IsGoodSet G {u₁, u₂}) (hgV : IsGoodSet G {v₁, v₂})
    (hv₁_cn : v₁ ∈ commonNeighborsFinset G {u₁, u₂})
    (hu₁_cn : u₁ ∈ commonNeighborsFinset G {v₁, v₂}) : False := by
  have hcU : 3 ≤ #(commonNeighborsFinset G {u₁, u₂}) := by
    have hg := isGoodSet_iff.mp hgU
    rwa [Finset.card_pair hu, codegree_def] at hg
  have hcV : 3 ≤ #(commonNeighborsFinset G {v₁, v₂}) := by
    have hg := isGoodSet_iff.mp hgV
    rwa [Finset.card_pair hv, codegree_def] at hg
  have herU : 0 < #(((commonNeighborsFinset G {u₁, u₂}).erase v₁).erase v₂) := by
    have h1 : #(commonNeighborsFinset G {u₁, u₂}) - 1 ≤
        #((commonNeighborsFinset G {u₁, u₂}).erase v₁) := Finset.pred_card_le_card_erase
    have h2 : #((commonNeighborsFinset G {u₁, u₂}).erase v₁) - 1 ≤
        #(((commonNeighborsFinset G {u₁, u₂}).erase v₁).erase v₂) := Finset.pred_card_le_card_erase
    omega
  obtain ⟨v₃, hv₃_mem⟩ := Finset.card_pos.mp herU
  obtain ⟨hv₃v₂, hv₃_er⟩ := Finset.mem_erase.mp hv₃_mem
  obtain ⟨hv₃v₁, hv₃_cn⟩ := Finset.mem_erase.mp hv₃_er
  have herV : 0 < #(((commonNeighborsFinset G {v₁, v₂}).erase u₁).erase u₂) := by
    have h1 : #(commonNeighborsFinset G {v₁, v₂}) - 1 ≤
        #((commonNeighborsFinset G {v₁, v₂}).erase u₁) := Finset.pred_card_le_card_erase
    have h2 : #((commonNeighborsFinset G {v₁, v₂}).erase u₁) - 1 ≤
        #(((commonNeighborsFinset G {v₁, v₂}).erase u₁).erase u₂) := Finset.pred_card_le_card_erase
    omega
  obtain ⟨u₃, hu₃_mem⟩ := Finset.card_pos.mp herV
  obtain ⟨hu₃u₂, hu₃_er⟩ := Finset.mem_erase.mp hu₃_mem
  obtain ⟨hu₃u₁, hu₃_cn⟩ := Finset.mem_erase.mp hu₃_er
  have hu₁v₃ : G.Adj u₁ v₃ := mem_commonNeighborsFinset.mp hv₃_cn u₁ (by simp)
  have hu₂v₃ : G.Adj u₂ v₃ := mem_commonNeighborsFinset.mp hv₃_cn u₂ (by simp)
  have hv₁u₃ : G.Adj v₁ u₃ := mem_commonNeighborsFinset.mp hu₃_cn v₁ (by simp)
  have hv₂u₃ : G.Adj v₂ u₃ := mem_commonNeighborsFinset.mp hu₃_cn v₂ (by simp)
  have hv₃Y : v₃ ∈ Y := hbip.mem_of_mem_adj hu₁X hu₁v₃
  have hu₃X : u₃ ∈ X := hbip.symm.mem_of_mem_adj hv₁Y hv₁u₃
  let x : Fin 2 → V := ![v₃, v₂]
  let y : Fin 2 → V := ![u₂, u₃]
  have hxY : ∀ k, x k ∈ Y := fun k ↦ by fin_cases k <;> assumption
  have hyX : ∀ k, y k ∈ X := fun k ↦ by fin_cases k <;> assumption
  have hx_inj : Function.Injective x := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all [x]
  have hy_inj : Function.Injective y := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all [y, eq_comm]
  exact hfree ⟨copyBookCycleGraph u₁ v₁ x y
    (mem_commonNeighborsFinset.mp hv₁_cn u₁ (by simp)) hx_inj hy_inj
    (fun k heq ↦ Set.disjoint_left.mp hbip.disjoint hu₁X (heq ▸ hxY k))
    (fun k ↦ by fin_cases k <;> simp [x, hv₃v₁.symm, hv])
    (fun k ↦ by fin_cases k <;> simp [y, hu, hu₃u₁.symm])
    (fun k heq ↦ Set.disjoint_left.mp hbip.disjoint (hyX k) (heq ▸ hv₁Y))
    (fun j k heq ↦ Set.disjoint_left.mp hbip.disjoint (hyX k) (heq ▸ hxY j))
    (fun k ↦ by
      fin_cases k
      · exact hu₁v₃
      · exact (mem_commonNeighborsFinset.mp hu₁_cn v₂ (by simp)).symm)
    (fun k ↦ by fin_cases k <;> simp [x, y, hu₂v₃.symm, hv₂u₃])
    (fun k ↦ by
      fin_cases k
      · exact mem_commonNeighborsFinset.mp hv₁_cn u₂ (by simp)
      · exact hv₁u₃.symm)⟩

/-- If $S \subseteq X$ is a good $2$-subset in a $B_2$-free bipartite graph $G$ with bipartition
$(X, Y)$, then any two distinct common neighbors $v_1, v_2 \in N_G(S)$ satisfy
$N_G(\{v_1, v_2\}) = S$. -/
theorem commonNeighborsFinset_pair_eq_of_isGoodSet {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {X Y : Set V}
    (hbip : G.IsBipartiteWith X Y) (hfree : (bookCycleGraph 2).Free G)
    {S : Finset V} (hSX : ∀ u ∈ S, u ∈ X) (hScard : #S = 2) (hSgood : IsGoodSet G S)
    {v₁ v₂ : V} (hv₁ : v₁ ∈ commonNeighborsFinset G S) (hv₂ : v₂ ∈ commonNeighborsFinset G S)
    (hv : v₁ ≠ v₂) :
    commonNeighborsFinset G {v₁, v₂} = S := by
  obtain ⟨u₁, u₂, hu, rfl⟩ := Finset.card_eq_two.mp hScard
  have hu₁X : u₁ ∈ X := hSX u₁ (by simp)
  have hu₂X : u₂ ∈ X := hSX u₂ (by simp)
  have hsub : ({u₁, u₂} : Finset V) ⊆ commonNeighborsFinset G {v₁, v₂} := fun u hu' ↦ by
    refine mem_commonNeighborsFinset.mpr fun v hv' ↦ ?_
    rcases Finset.mem_insert.mp hv' with rfl | hv2
    · exact (mem_commonNeighborsFinset.mp hv₁ u hu').symm
    · rw [Finset.mem_singleton.mp hv2]
      exact (mem_commonNeighborsFinset.mp hv₂ u hu').symm
  refine Finset.Subset.antisymm (fun u₃ hu₃ ↦ ?_) hsub
  by_contra hu₃_not
  have hv₁Y : v₁ ∈ Y := hbip.mem_of_mem_adj hu₁X (mem_commonNeighborsFinset.mp hv₁ u₁ (by simp))
  have hv₂Y : v₂ ∈ Y := hbip.mem_of_mem_adj hu₁X (mem_commonNeighborsFinset.mp hv₂ u₁ (by simp))
  have hgV : IsGoodSet G {v₁, v₂} := by
    rw [isGoodSet_iff, Finset.card_pair hv, codegree_def]
    have hins : insert u₃ {u₁, u₂} ⊆ commonNeighborsFinset G {v₁, v₂} :=
      Finset.insert_subset hu₃ hsub
    have hcard := Finset.card_le_card hins
    rwa [Finset.card_insert_of_notMem hu₃_not, Finset.card_pair hu] at hcard
  exact not_both_sides_good_of_adj hbip hfree hu₁X hu₂X hu hv₁Y hv₂Y hv hSgood hgV hv₁
    (hsub (by simp))

/-- For any good $2$-subset $S \subseteq X$ in a $B_2$-free bipartite graph $G$ with bipartition
$(X, Y)$, if every $v \in N_G(S)$ has degree at least $\delta$, then
$d(S)(\delta - 2) \le |X| - 2$. -/
theorem codegree_mul_sub_two_le_card_part_of_isGoodSet {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {X Y : Set V} [DecidablePred (· ∈ X)]
    (hbip : G.IsBipartiteWith X Y) (hfree : (bookCycleGraph 2).Free G)
    {S : Finset V} (hSX : S ⊆ Finset.univ.filter (· ∈ X)) (hScard : #S = 2)
    (hSgood : IsGoodSet G S) {δ : ℝ}
    (hδ : ∀ v ∈ commonNeighborsFinset G S, δ ≤ (G.degree v : ℝ)) :
    (codegree G S : ℝ) * (δ - 2) ≤ (#(Finset.univ.filter (· ∈ X)) : ℝ) - 2 := by
  classical
  let Xf := Finset.univ.filter (· ∈ X)
  have hSX_mem : ∀ u ∈ S, u ∈ X := fun u hu ↦ (Finset.mem_filter.mp (hSX hu)).2
  obtain ⟨u₀, hu₀⟩ := Finset.card_pos.mp (by omega : 0 < #S)
  have hdisj : (commonNeighborsFinset G S : Set V).PairwiseDisjoint
      (fun v ↦ G.neighborFinset v \ S) := by
    intro v₁ hv₁ v₂ hv₂ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro u hu₁ hu₂
    obtain ⟨hu_nv₁, hu_nS⟩ := Finset.mem_sdiff.mp hu₁
    obtain ⟨hu_nv₂, _⟩ := Finset.mem_sdiff.mp hu₂
    have hu_cn : u ∈ commonNeighborsFinset G {v₁, v₂} := by
      rw [commonNeighborsFinset_pair]
      exact Finset.mem_inter.mpr ⟨hu_nv₁, hu_nv₂⟩
    rw [commonNeighborsFinset_pair_eq_of_isGoodSet hbip hfree hSX_mem hScard hSgood
      (Finset.mem_coe.mp hv₁) (Finset.mem_coe.mp hv₂) hne] at hu_cn
    exact hu_nS hu_cn
  have hbiU_sub : (commonNeighborsFinset G S).biUnion (fun v ↦ G.neighborFinset v \ S) ⊆ Xf \ S :=
    Finset.biUnion_subset.mpr fun v hv u hu ↦ by
      obtain ⟨hu_nv, hu_nS⟩ := Finset.mem_sdiff.mp hu
      have hvY : v ∈ Y :=
        hbip.mem_of_mem_adj (hSX_mem u₀ hu₀) (mem_commonNeighborsFinset.mp hv u₀ hu₀)
      have huX : u ∈ X := hbip.symm.mem_of_mem_adj hvY ((G.mem_neighborFinset v u).mp hu_nv)
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, huX⟩, hu_nS⟩
  have hsum_nat : ∑ v ∈ commonNeighborsFinset G S, #(G.neighborFinset v \ S) ≤ #(Xf \ S) := by
    rw [← Finset.card_biUnion hdisj]
    exact Finset.card_le_card hbiU_sub
  have hcard_Xf : 2 ≤ #Xf := hScard ▸ Finset.card_le_card hSX
  have hXf_sdiff : (#(Xf \ S) : ℝ) = (#Xf : ℝ) - 2 := by
    rw [Finset.card_sdiff_of_subset hSX, hScard, Nat.cast_sub hcard_Xf, Nat.cast_ofNat]
  have hterm : ∀ v ∈ commonNeighborsFinset G S,
      δ - 2 ≤ (#(G.neighborFinset v \ S) : ℝ) := fun v hv ↦ by
    have hS_sub_nv : S ⊆ G.neighborFinset v := fun u hu ↦
      (G.mem_neighborFinset v u).mpr (mem_commonNeighborsFinset.mp hv u hu).symm
    have hdv_ge : 2 ≤ G.degree v := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      exact hScard ▸ Finset.card_le_card hS_sub_nv
    rw [Finset.card_sdiff_of_subset hS_sub_nv, hScard, SimpleGraph.card_neighborFinset_eq_degree,
      Nat.cast_sub hdv_ge, Nat.cast_ofNat]
    linarith [hδ v hv]
  calc (codegree G S : ℝ) * (δ - 2)
      = ∑ _v ∈ commonNeighborsFinset G S, (δ - 2) := by
          rw [Finset.sum_const, nsmul_eq_mul, codegree_def]
    _ ≤ ∑ v ∈ commonNeighborsFinset G S, (#(G.neighborFinset v \ S) : ℝ) :=
          Finset.sum_le_sum hterm
    _ ≤ (#(Xf \ S) : ℝ) := by exact_mod_cast hsum_nat
    _ = (#Xf : ℝ) - 2 := hXf_sdiff

/-- Extract the opposite pairs of any $C \in \mathrm{bipGoodFourCycles}\,G\,Y\,2$ aligned with a
bipartition $(X, Y)$. -/
private lemma decompose_mem_bipGoodFourCycles_two {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {X Y : Set V}
    (hbip : G.IsBipartiteWith X Y) {C : G.Subgraph} (hC : C ∈ bipGoodFourCycles G Y 2) :
    ∃ u₁ u₂ v₁ v₂ : V,
      u₁ ∈ X ∧ u₂ ∈ X ∧ v₁ ∈ Y ∧ v₂ ∈ Y ∧ u₁ ≠ u₂ ∧ v₁ ≠ v₂ ∧
      IsGoodSet G {v₁, v₂} ∧
      ∃ (hu₁v₁ : G.Adj u₁ v₁) (hu₁v₂ : G.Adj u₁ v₂)
        (hu₂v₁ : G.Adj u₂ v₁) (hu₂v₂ : G.Adj u₂ v₂),
        C = fourCycleSubgraph G hu₁v₁ hu₁v₂ hu₂v₁ hu₂v₂ := by
  obtain ⟨hC4, S, hScard, hSgood, hCY⟩ := mem_bipGoodFourCycles_iff.mp hC
  obtain ⟨a₁, a₂, b₁, b₂, ha, hb, _, _, _, _, ha₁b₁, ha₁b₂, ha₂b₁, ha₂b₂, rfl⟩ :=
    exists_of_mem_fourCycles hC4
  rcases hbip.mem_of_adj ha₁b₁ with ⟨ha₁X, hb₁Y⟩ | ⟨ha₁Y, hb₁X⟩
  · have hb₂Y : b₂ ∈ Y := hbip.mem_of_mem_adj ha₁X ha₁b₂
    have ha₂X : a₂ ∈ X := hbip.symm.mem_of_mem_adj hb₁Y ha₂b₁.symm
    have hsub : ({b₁, b₂} : Finset V) ⊆ S :=
      Finset.insert_subset (hCY b₁ (by simp) hb₁Y)
        (Finset.singleton_subset_iff.mpr (hCY b₂ (by simp) hb₂Y))
    have heqS : ({b₁, b₂} : Finset V) = S :=
      Finset.eq_of_subset_of_card_le hsub (by rw [hScard, Finset.card_pair hb])
    exact ⟨a₁, a₂, b₁, b₂, ha₁X, ha₂X, hb₁Y, hb₂Y, ha, hb, heqS.symm ▸ hSgood,
      ha₁b₁, ha₁b₂, ha₂b₁, ha₂b₂, rfl⟩
  · have hb₂X : b₂ ∈ X := hbip.symm.mem_of_mem_adj ha₁Y ha₁b₂
    have ha₂Y : a₂ ∈ Y := hbip.mem_of_mem_adj hb₁X ha₂b₁.symm
    have heqC : fourCycleSubgraph G ha₁b₁ ha₁b₂ ha₂b₁ ha₂b₂ =
        fourCycleSubgraph G ha₁b₁.symm ha₂b₁.symm ha₁b₂.symm ha₂b₂.symm := by
      refine SimpleGraph.Subgraph.ext ?_ ?_
      · ext x; simp; tauto
      · ext x y; simp; tauto
    have hsub : ({a₁, a₂} : Finset V) ⊆ S :=
      Finset.insert_subset (hCY a₁ (by simp) ha₁Y)
        (Finset.singleton_subset_iff.mpr (hCY a₂ (by simp) ha₂Y))
    have heqS : ({a₁, a₂} : Finset V) = S :=
      Finset.eq_of_subset_of_card_le hsub (by rw [hScard, Finset.card_pair ha])
    exact ⟨b₁, b₂, a₁, a₂, hb₁X, hb₂X, ha₁Y, ha₂Y, hb, ha, heqS.symm ▸ hSgood,
      ha₁b₁.symm, ha₂b₁.symm, ha₁b₂.symm, ha₂b₂.symm, heqC⟩

/-- At any edge $uv$ ($u \in X$, $v \in Y$) of a $B_2$-free bipartite graph $G$, the number of
cycles in `bipGoodFourCycles G Y 2` containing $uv$ is at most $d(v)$, and vanishes if $u$ belongs
to a good $2$-subset $S \subseteq X$ with $v \in N_G(S)$. -/
private lemma card_bipGoodFourCycles_adj_le {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {X Y : Set V} [DecidablePred (· ∈ X)]
    (hbip : G.IsBipartiteWith X Y) (hfree : (bookCycleGraph 2).Free G)
    {u v : V} (huX : u ∈ X) (hvY : v ∈ Y) (huv : G.Adj u v)
    [DecidablePred fun C : G.Subgraph ↦ C.Adj u v] :
    (#((bipGoodFourCycles G Y 2).filter fun C ↦ C.Adj u v) ≤ G.degree v) ∧
      ((∃ S ∈ (Finset.univ.filter (· ∈ X)).powersetCard 2,
          IsGoodSet G S ∧ u ∈ S ∧ v ∈ commonNeighborsFinset G S) →
        #((bipGoodFourCycles G Y 2).filter fun C ↦ C.Adj u v) = 0) := by
  classical
  let Filt := (bipGoodFourCycles G Y 2).filter fun C ↦ C.Adj u v
  have hmem_prop : ∀ C ∈ Filt, ∃ u' w : V,
      u' ∈ (G.neighborFinset v).erase u ∧ w ∈ Y ∧ w ≠ v ∧
      IsGoodSet G {v, w} ∧ u ∈ commonNeighborsFinset G {v, w} ∧
      ∃ (huv' : G.Adj u v) (huw : G.Adj u w) (hu'v : G.Adj u' v) (hu'w : G.Adj u' w),
        C = fourCycleSubgraph G huv' huw hu'v hu'w := by
    intro C hC
    obtain ⟨hCgood, hCadj⟩ := Finset.mem_filter.mp hC
    obtain ⟨u₁, u₂, v₁, v₂, hu₁X, hu₂X, hv₁Y, hv₂Y, hu₁₂, hv₁₂, hgV,
      hu₁v₁, hu₁v₂, hu₂v₁, hu₂v₂, rfl⟩ := decompose_mem_bipGoodFourCycles_two hbip hCgood
    rw [adj_fourCycleSubgraph] at hCadj
    have hnot_swap : ¬ ((v = u₁ ∨ v = u₂) ∧ (u = v₁ ∨ u = v₂)) := by
      rintro ⟨rfl | rfl, _⟩
      · exact Set.disjoint_left.mp hbip.disjoint hu₁X hvY
      · exact Set.disjoint_left.mp hbip.disjoint hu₂X hvY
    have hdir : (u = u₁ ∨ u = u₂) ∧ (v = v₁ ∨ v = v₂) :=
      hCadj.elim id fun h ↦ False.elim (hnot_swap h)
    have mkWitness : ∀ {u' w : V} (hu'X : u' ∈ X) (hwY : w ∈ Y) (huu' : u ≠ u') (hvw : v ≠ w)
        (hg : IsGoodSet G {v, w})
        (h1 : G.Adj u v) (h2 : G.Adj u w) (h3 : G.Adj u' v) (h4 : G.Adj u' w),
        ({u, u'} : Finset V) = {u₁, u₂} → ({v, w} : Finset V) = {v₁, v₂} →
        ∃ u'₀ w₀ : V, u'₀ ∈ (G.neighborFinset v).erase u ∧ w₀ ∈ Y ∧ w₀ ≠ v ∧
          IsGoodSet G {v, w₀} ∧ u ∈ commonNeighborsFinset G {v, w₀} ∧
          ∃ (huv' : G.Adj u v) (huw' : G.Adj u w₀) (hu'v' : G.Adj u'₀ v) (hu'w' : G.Adj u'₀ w₀),
            fourCycleSubgraph G hu₁v₁ hu₁v₂ hu₂v₁ hu₂v₂ =
              fourCycleSubgraph G huv' huw' hu'v' hu'w' := by
      intro u' w _ hwY huu' hvw hg h1 h2 h3 h4 hU hV
      refine ⟨u', w, Finset.mem_erase.mpr ⟨huu'.symm, (G.mem_neighborFinset v u').mpr h3.symm⟩,
        hwY, hvw.symm, hg, ?_, h1, h2, h3, h4, ?_⟩
      · refine mem_commonNeighborsFinset.mpr fun z hz ↦ ?_
        rcases Finset.mem_insert.mp hz with rfl | hz2
        · exact h1.symm
        · rw [Finset.mem_singleton.mp hz2]; exact h2.symm
      · exact (fourCycleSubgraph_eq_iff hu₁₂ hv₁₂ hu₁v₁.ne hu₁v₂.ne hu₂v₁.ne hu₂v₂.ne
          h1.ne h2.ne h3.ne h4.ne hu₁v₁ hu₁v₂ hu₂v₁ hu₂v₂ h1 h2 h3 h4).mpr
          (Or.inl ⟨hU.symm, hV.symm⟩)
    rcases hdir with ⟨hu_eq | hu_eq, hv_eq | hv_eq⟩
    · subst hu_eq; subst hv_eq
      exact mkWitness hu₂X hv₂Y hu₁₂ hv₁₂ hgV hu₁v₁ hu₁v₂ hu₂v₁ hu₂v₂ rfl rfl
    · subst hu_eq; subst hv_eq
      exact mkWitness hu₂X hv₁Y hu₁₂ hv₁₂.symm (Finset.pair_comm v₁ v ▸ hgV)
        hu₁v₂ hu₁v₁ hu₂v₂ hu₂v₁ rfl (Finset.pair_comm v v₁)
    · subst hu_eq; subst hv_eq
      exact mkWitness hu₁X hv₂Y hu₁₂.symm hv₁₂ hgV hu₂v₁ hu₂v₂ hu₁v₁ hu₁v₂
        (Finset.pair_comm u u₁) rfl
    · subst hu_eq; subst hv_eq
      exact mkWitness hu₁X hv₁Y hu₁₂.symm hv₁₂.symm (Finset.pair_comm v₁ v ▸ hgV)
        hu₂v₂ hu₂v₁ hu₁v₂ hu₁v₁ (Finset.pair_comm u u₁) (Finset.pair_comm v v₁)
  constructor
  · change #Filt ≤ G.degree v
    rcases Filt.eq_empty_or_nonempty with hemp | ⟨C₀, hC₀⟩
    · rw [hemp]; simp
    · obtain ⟨_, w₀, _, hw₀Y, hw₀v, hgw₀, huw₀, _⟩ := hmem_prop C₀ hC₀
      have hsurj : ∀ C ∈ Filt, ∃ u' ∈ (G.neighborFinset v).erase u,
          ∃ (h1 : G.Adj u v) (h2 : G.Adj u w₀) (h3 : G.Adj u' v) (h4 : G.Adj u' w₀),
            C = fourCycleSubgraph G h1 h2 h3 h4 := by
        intro C hC
        obtain ⟨u', w, hu'mem, hwY, hwv, hgw, huw, h1, h2, h3, h4, rfl⟩ := hmem_prop C hC
        have hww₀ : w = w₀ :=
          eq_of_isGoodSet_pair_of_adj hbip hfree huX hvY hwY hw₀Y hwv hw₀v hgw hgw₀ huw huw₀
        subst hww₀
        exact ⟨u', hu'mem, h1, h2, h3, h4, rfl⟩
      choose f hf_mem hf1 hf2 hf3 hf4 hf_eq using hsurj
      let φ : {C // C ∈ Filt} → V := fun C ↦ f C.1 C.2
      have hφ_maps : Set.MapsTo φ ((Finset.univ : Finset {C // C ∈ Filt}) : Set _)
          (((G.neighborFinset v).erase u : Finset V) : Set V) :=
        fun C _ ↦ Finset.mem_coe.mpr (hf_mem C.1 C.2)
      have hφ_inj : Set.InjOn φ ((Finset.univ : Finset {C // C ∈ Filt}) : Set _) := by
        rintro ⟨C₁, hC₁⟩ _ ⟨C₂, hC₂⟩ _ (heq : f C₁ hC₁ = f C₂ hC₂)
        refine Subtype.ext ?_
        dsimp only
        rw [hf_eq C₁ hC₁, hf_eq C₂ hC₂]
        have huu' : u ≠ f C₁ hC₁ := (Finset.mem_erase.mp (hf_mem C₁ hC₁)).1.symm
        exact (fourCycleSubgraph_eq_iff huu' hw₀v.symm
          (hf1 C₁ hC₁).ne (hf2 C₁ hC₁).ne (hf3 C₁ hC₁).ne (hf4 C₁ hC₁).ne
          (hf1 C₂ hC₂).ne (hf2 C₂ hC₂).ne (hf3 C₂ hC₂).ne (hf4 C₂ hC₂).ne
          (hf1 C₁ hC₁) (hf2 C₁ hC₁) (hf3 C₁ hC₁) (hf4 C₁ hC₁)
          (hf1 C₂ hC₂) (hf2 C₂ hC₂) (hf3 C₂ hC₂) (hf4 C₂ hC₂)).mpr
          (Or.inl ⟨by rw [heq], rfl⟩)
      have hle := Finset.card_le_card_of_injOn φ hφ_maps hφ_inj
      rw [Finset.card_univ, Fintype.card_coe] at hle
      exact hle.trans ((Finset.card_le_card (Finset.erase_subset u _)).trans_eq
        (SimpleGraph.card_neighborFinset_eq_degree G v))
  · rintro ⟨S, hSpow, hSgood, huS, hvS⟩
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro C hC
    obtain ⟨_, w, _, hwY, hwv, hgw, huw, _⟩ := hmem_prop C hC
    obtain ⟨hS_sub, hS_card⟩ := Finset.mem_powersetCard.mp hSpow
    have herS : #(S.erase u) = 1 := by rw [Finset.card_erase_of_mem huS, hS_card]
    obtain ⟨u', hu'_eq⟩ := Finset.card_eq_one.mp herS
    have hu'_mem : u' ∈ S.erase u := hu'_eq ▸ Finset.mem_singleton_self u'
    obtain ⟨hu'u, hu'S⟩ := Finset.mem_erase.mp hu'_mem
    have hS_pair : S = {u, u'} := by
      ext z
      constructor
      · intro hz
        by_cases hzu : z = u
        · simp [hzu]
        · have hz_er : z ∈ S.erase u := Finset.mem_erase.mpr ⟨hzu, hz⟩
          rw [hu'_eq] at hz_er
          simp [Finset.mem_singleton.mp hz_er]
      · intro hz
        rcases Finset.mem_insert.mp hz with rfl | hz'
        · exact huS
        · rw [Finset.mem_singleton.mp hz']; exact hu'S
    subst hS_pair
    have hu'X : u' ∈ X := (Finset.mem_filter.mp (hS_sub (by simp))).2
    exact not_both_sides_good_of_adj hbip hfree huX hu'X hu'u.symm hvY hwY hwv.symm
      hSgood hgw hvS huw

/-- Refined upper bound on $4 N_Y(C_4, G)$ in a $B_2$-free bipartite graph $G$ with bipartition
$(X, Y)$: if every vertex $v \in Y$ has degree at least $\delta$, then
$4 N_Y(C_4, G) \le \sum_{v \in Y} d(v)^2 -
  2\delta \sum_{S \subseteq X,\, |S| = 2\text{ good}} d(S)$. -/
theorem four_mul_bipGoodFourCycleCount_two_le {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {X Y : Set V}
    [DecidablePred (· ∈ X)] [DecidablePred (· ∈ Y)]
    (hbip : G.IsBipartiteWith X Y) (hfree : (bookCycleGraph 2).Free G) {δ : ℝ}
    (hδ : ∀ v ∈ Finset.univ.filter (· ∈ Y), δ ≤ (G.degree v : ℝ)) :
    4 * (bipGoodFourCycleCount G Y 2 : ℝ) ≤
      (∑ v ∈ Finset.univ.filter (· ∈ Y), (G.degree v : ℝ) ^ 2) -
        2 * δ * ∑ S ∈ (Finset.univ.filter (· ∈ X)).powersetCard 2 with IsGoodSet G S,
          (codegree G S : ℝ) := by
  classical
  let Xf := Finset.univ.filter (· ∈ X)
  let Yf := Finset.univ.filter (· ∈ Y)
  let GoodX := {S ∈ Xf.powersetCard 2 | IsGoodSet G S}
  let GoodC := bipGoodFourCycles G Y 2
  have hdouble : 4 * bipGoodFourCycleCount G Y 2 =
      ∑ v ∈ Yf, ∑ u ∈ G.neighborFinset v, #(GoodC.filter fun C ↦ C.Adj u v) := by
    have hswap : ∀ v ∈ Yf,
        ∑ u ∈ G.neighborFinset v, #(GoodC.filter fun C ↦ C.Adj u v) =
          ∑ C ∈ GoodC, #((G.neighborFinset v).filter fun u ↦ C.Adj u v) := fun v _ ↦ by
      have h1 : ∀ u ∈ G.neighborFinset v,
          #(GoodC.filter fun C ↦ C.Adj u v) = ∑ C ∈ GoodC, if C.Adj u v then 1 else 0 :=
        fun _ _ ↦ Finset.card_filter _ _
      rw [Finset.sum_congr rfl h1, Finset.sum_comm]
      refine Finset.sum_congr rfl fun _ _ ↦ (Finset.card_filter _ _).symm
    rw [Finset.sum_congr rfl hswap, Finset.sum_comm, bipGoodFourCycleCount_def]
    have hC4 : ∀ C ∈ GoodC, ∑ v ∈ Yf, #((G.neighborFinset v).filter fun u ↦ C.Adj u v) = 4 := by
      intro C hC
      obtain ⟨u₁, u₂, v₁, v₂, hu₁X, hu₂X, hv₁Y, hv₂Y, hu₁₂, hv₁₂, _,
        hu₁v₁, hu₁v₂, hu₂v₁, hu₂v₂, rfl⟩ := decompose_mem_bipGoodFourCycles_two hbip hC
      have hcard_pairs : ∑ v ∈ Yf,
          #((G.neighborFinset v).filter fun u ↦
            (fourCycleSubgraph G hu₁v₁ hu₁v₂ hu₂v₁ hu₂v₂).Adj u v) =
          #(({u₁, u₂} : Finset V) ×ˢ ({v₁, v₂} : Finset V)) := by
        rw [← Finset.card_sigma]
        refine Finset.card_bij (fun ⟨v, u⟩ _ ↦ (u, v)) ?_ ?_ ?_
        · rintro ⟨v, u⟩ hvu
          obtain ⟨hvYf, hu_filt⟩ := Finset.mem_sigma.mp hvu
          have hvY : v ∈ Y := (Finset.mem_filter.mp hvYf).2
          have hCadj := (Finset.mem_filter.mp hu_filt).2
          rw [adj_fourCycleSubgraph] at hCadj
          rcases hCadj with ⟨hu_mem, hv_mem⟩ | ⟨hv_mem, _⟩
          · refine Finset.mem_product.mpr ⟨?_, ?_⟩
            · rcases hu_mem with rfl | rfl <;> simp
            · rcases hv_mem with rfl | rfl <;> simp
          · exfalso
            rcases hv_mem with rfl | rfl
            · exact Set.disjoint_left.mp hbip.disjoint hu₁X hvY
            · exact Set.disjoint_left.mp hbip.disjoint hu₂X hvY
        · rintro ⟨va, ua⟩ _ ⟨vb, ub⟩ _ heq
          obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp heq
          rfl
        · rintro ⟨u, v⟩ huv_prod
          obtain ⟨hu_p, hv_p⟩ := Finset.mem_product.mp huv_prod
          dsimp only at hu_p hv_p
          have hvY : v ∈ Y := by
            rcases Finset.mem_insert.mp hv_p with rfl | hv2
            · exact hv₁Y
            · rw [Finset.mem_singleton.mp hv2]; exact hv₂Y
          have hCadj : (fourCycleSubgraph G hu₁v₁ hu₁v₂ hu₂v₁ hu₂v₂).Adj u v := by
            rw [adj_fourCycleSubgraph]
            refine Or.inl ⟨?_, ?_⟩
            · rcases Finset.mem_insert.mp hu_p with rfl | hu2
              · exact Or.inl rfl
              · exact Or.inr (Finset.mem_singleton.mp hu2)
            · rcases Finset.mem_insert.mp hv_p with rfl | hv2
              · exact Or.inl rfl
              · exact Or.inr (Finset.mem_singleton.mp hv2)
          have huvG : G.Adj u v := (fourCycleSubgraph G hu₁v₁ hu₁v₂ hu₂v₁ hu₂v₂).adj_sub hCadj
          exact ⟨⟨v, u⟩, Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvY⟩,
            Finset.mem_filter.mpr ⟨(G.mem_neighborFinset v u).mpr huvG.symm, hCadj⟩⟩, rfl⟩
      rw [hcard_pairs, Finset.card_product, Finset.card_pair hu₁₂, Finset.card_pair hv₁₂]
    rw [Finset.sum_congr rfl hC4, Finset.sum_const, smul_eq_mul, mul_comm]
  have hper_v : ∀ v ∈ Yf,
      ∑ u ∈ G.neighborFinset v, #(GoodC.filter fun C ↦ C.Adj u v) +
        2 * #{S ∈ GoodX | v ∈ commonNeighborsFinset G S} * G.degree v ≤
      G.degree v ^ 2 := by
    intro v hvYf
    have hvY : v ∈ Y := (Finset.mem_filter.mp hvYf).2
    let GoodXv := {S ∈ GoodX | v ∈ commonNeighborsFinset G S}
    let Blocked := GoodXv.biUnion id
    have hBlocked_sub : Blocked ⊆ G.neighborFinset v :=
      Finset.biUnion_subset.mpr fun S hS u huS ↦ by
        have hvS := (Finset.mem_filter.mp hS).2
        exact (G.mem_neighborFinset v u).mpr (mem_commonNeighborsFinset.mp hvS u huS).symm
    have hdisj_GoodXv : (GoodXv : Set (Finset V)).PairwiseDisjoint id := by
      intro S₁ hS₁ S₂ hS₂ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro u hu₁ hu₂
      change u ∈ S₁ at hu₁
      change u ∈ S₂ at hu₂
      obtain ⟨hS₁G, hvS₁⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hS₁)
      obtain ⟨hS₂G, hvS₂⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hS₂)
      obtain ⟨hS₁pow, hg₁⟩ := Finset.mem_filter.mp hS₁G
      obtain ⟨hS₂pow, hg₂⟩ := Finset.mem_filter.mp hS₂G
      obtain ⟨hS₁sub, hS₁card⟩ := Finset.mem_powersetCard.mp hS₁pow
      obtain ⟨hS₂sub, hS₂card⟩ := Finset.mem_powersetCard.mp hS₂pow
      obtain ⟨u₁, hu₁_eq⟩ := Finset.card_eq_one.mp
        (by rw [Finset.card_erase_of_mem hu₁, hS₁card] : #(S₁.erase u) = 1)
      obtain ⟨u₂, hu₂_eq⟩ := Finset.card_eq_one.mp
        (by rw [Finset.card_erase_of_mem hu₂, hS₂card] : #(S₂.erase u) = 1)
      have hu₁_er : u₁ ∈ S₁.erase u := hu₁_eq ▸ Finset.mem_singleton_self u₁
      have hu₂_er : u₂ ∈ S₂.erase u := hu₂_eq ▸ Finset.mem_singleton_self u₂
      have hS₁_eq : S₁ = {u, u₁} := by
        ext z
        refine ⟨fun hz ↦ ?_, fun hz ↦ ?_⟩
        · by_cases hzu : z = u
          · simp [hzu]
          · have hze : z ∈ S₁.erase u := Finset.mem_erase.mpr ⟨hzu, hz⟩
            rw [hu₁_eq] at hze; simp [Finset.mem_singleton.mp hze]
        · rcases Finset.mem_insert.mp hz with rfl | hz'
          · exact hu₁
          · rw [Finset.mem_singleton.mp hz']; exact Finset.mem_of_mem_erase hu₁_er
      have hS₂_eq : S₂ = {u, u₂} := by
        ext z
        refine ⟨fun hz ↦ ?_, fun hz ↦ ?_⟩
        · by_cases hzu : z = u
          · simp [hzu]
          · have hze : z ∈ S₂.erase u := Finset.mem_erase.mpr ⟨hzu, hz⟩
            rw [hu₂_eq] at hze; simp [Finset.mem_singleton.mp hze]
        · rcases Finset.mem_insert.mp hz with rfl | hz'
          · exact hu₂
          · rw [Finset.mem_singleton.mp hz']; exact Finset.mem_of_mem_erase hu₂_er
      have huX : u ∈ X := (Finset.mem_filter.mp (hS₁sub hu₁)).2
      have hu₁X : u₁ ∈ X := (Finset.mem_filter.mp (hS₁sub (Finset.mem_of_mem_erase hu₁_er))).2
      have hu₂X : u₂ ∈ X := (Finset.mem_filter.mp (hS₂sub (Finset.mem_of_mem_erase hu₂_er))).2
      have hu₁₂_eq : u₁ = u₂ := eq_of_isGoodSet_pair_of_adj hbip.symm hfree hvY huX hu₁X hu₂X
        (Finset.mem_erase.mp hu₁_er).1 (Finset.mem_erase.mp hu₂_er).1
        (hS₁_eq ▸ hg₁) (hS₂_eq ▸ hg₂) (hS₁_eq ▸ hvS₁) (hS₂_eq ▸ hvS₂)
      exact hne (by rw [hS₁_eq, hS₂_eq, hu₁₂_eq])
    have hcard_Blocked : #Blocked = 2 * #GoodXv := by
      rw [Finset.card_biUnion hdisj_GoodXv]
      have h2 : ∀ S ∈ GoodXv, #(id S) = 2 := fun S hS ↦
        (Finset.mem_powersetCard.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hS).1).1).2
      rw [Finset.sum_congr rfl h2, Finset.sum_const, smul_eq_mul, mul_comm]
    have hzero_on_Blocked : ∑ u ∈ Blocked, #(GoodC.filter fun C ↦ C.Adj u v) = 0 := by
      refine Finset.sum_eq_zero fun u huB ↦ ?_
      obtain ⟨S, hSGv, huS⟩ := Finset.mem_biUnion.mp huB
      obtain ⟨hSG, hvS⟩ := Finset.mem_filter.mp hSGv
      obtain ⟨hSpow, hSgood⟩ := Finset.mem_filter.mp hSG
      have huX : u ∈ X :=
        (Finset.mem_filter.mp ((Finset.mem_powersetCard.mp hSpow).1 huS)).2
      have huv : G.Adj u v := ((G.mem_neighborFinset v u).mp (hBlocked_sub huB)).symm
      exact (card_bipGoodFourCycles_adj_le hbip hfree huX hvY huv).2
        ⟨S, hSpow, hSgood, huS, hvS⟩
    have hle_on_sdiff : ∑ u ∈ G.neighborFinset v \ Blocked,
        #(GoodC.filter fun C ↦ C.Adj u v) ≤ #(G.neighborFinset v \ Blocked) * G.degree v := by
      calc ∑ u ∈ G.neighborFinset v \ Blocked, #(GoodC.filter fun C ↦ C.Adj u v)
          ≤ ∑ _u ∈ G.neighborFinset v \ Blocked, G.degree v := by
            refine Finset.sum_le_sum fun u hu ↦ ?_
            have huv : G.Adj u v :=
              ((G.mem_neighborFinset v u).mp (Finset.mem_sdiff.mp hu).1).symm
            have huX : u ∈ X := hbip.symm.mem_of_mem_adj hvY huv.symm
            exact (card_bipGoodFourCycles_adj_le hbip hfree huX hvY huv).1
        _ = #(G.neighborFinset v \ Blocked) * G.degree v := by
            rw [Finset.sum_const, smul_eq_mul]
    have hsplit_sum : ∑ u ∈ G.neighborFinset v, #(GoodC.filter fun C ↦ C.Adj u v) =
        ∑ u ∈ G.neighborFinset v \ Blocked, #(GoodC.filter fun C ↦ C.Adj u v) +
          ∑ u ∈ Blocked, #(GoodC.filter fun C ↦ C.Adj u v) := by
      rw [← Finset.sum_sdiff hBlocked_sub]
    have hcard_add : #(G.neighborFinset v \ Blocked) + #Blocked = G.degree v := by
      rw [Finset.card_sdiff_add_card_eq_card hBlocked_sub,
        SimpleGraph.card_neighborFinset_eq_degree]
    calc ∑ u ∈ G.neighborFinset v, #(GoodC.filter fun C ↦ C.Adj u v) +
            2 * #GoodXv * G.degree v
        = ∑ u ∈ G.neighborFinset v \ Blocked, #(GoodC.filter fun C ↦ C.Adj u v) +
            #Blocked * G.degree v := by
          rw [hsplit_sum, hzero_on_Blocked, add_zero, hcard_Blocked]
      _ ≤ #(G.neighborFinset v \ Blocked) * G.degree v + #Blocked * G.degree v :=
          Nat.add_le_add_right hle_on_sdiff _
      _ = (#(G.neighborFinset v \ Blocked) + #Blocked) * G.degree v := by rw [← add_mul]
      _ = G.degree v ^ 2 := by rw [hcard_add, sq]
  have hsum_nat := Finset.sum_le_sum hper_v
  rw [Finset.sum_add_distrib, ← hdouble] at hsum_nat
  have hsum_real : 4 * (bipGoodFourCycleCount G Y 2 : ℝ) +
      ∑ v ∈ Yf, 2 * (#{S ∈ GoodX | v ∈ commonNeighborsFinset G S} : ℝ) * (G.degree v : ℝ) ≤
      ∑ v ∈ Yf, (G.degree v : ℝ) ^ 2 := by
    exact_mod_cast hsum_nat
  have hswap_good : ∑ v ∈ Yf, (#{S ∈ GoodX | v ∈ commonNeighborsFinset G S} : ℝ) =
      ∑ S ∈ GoodX, (codegree G S : ℝ) := by
    norm_cast
    have h1 : ∀ v ∈ Yf, #{S ∈ GoodX | v ∈ commonNeighborsFinset G S} =
        ∑ S ∈ GoodX, if v ∈ commonNeighborsFinset G S then 1 else 0 :=
      fun _ _ ↦ Finset.card_filter _ _
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun S hS ↦ ?_
    obtain ⟨hSpow, _⟩ := Finset.mem_filter.mp hS
    obtain ⟨hSsub, hScard⟩ := Finset.mem_powersetCard.mp hSpow
    obtain ⟨u₀, hu₀⟩ := Finset.card_pos.mp (by omega : 0 < #S)
    have hu₀X : u₀ ∈ X := (Finset.mem_filter.mp (hSsub hu₀)).2
    rw [← Finset.card_filter]
    have hcn_eq : {v ∈ Yf | v ∈ commonNeighborsFinset G S} = commonNeighborsFinset G S := by
      ext v
      simp only [Finset.mem_filter, Yf, Finset.mem_univ, true_and]
      exact ⟨fun h ↦ h.2, fun hv ↦
        ⟨hbip.mem_of_mem_adj hu₀X (mem_commonNeighborsFinset.mp hv u₀ hu₀), hv⟩⟩
    rw [hcn_eq, codegree_def]
  have hlow_δ : 2 * δ * ∑ S ∈ GoodX, (codegree G S : ℝ) ≤
      ∑ v ∈ Yf, 2 * (#{S ∈ GoodX | v ∈ commonNeighborsFinset G S} : ℝ) * (G.degree v : ℝ) := by
    rw [← hswap_good, Finset.mul_sum]
    refine Finset.sum_le_sum fun v hvYf ↦ ?_
    have hv_deg := hδ v hvYf
    have hnonneg_c : 0 ≤ (#{S ∈ GoodX | v ∈ commonNeighborsFinset G S} : ℝ) := Nat.cast_nonneg _
    nlinarith
  linarith

end BipartiteGoodPairs

/-! ### Minimum-Degree Asymptotic Bound and Upper Bound for $\mathrm{ex}_{\mathrm{bip}}(n, B_2)$ -/

section BipartiteAsymptoticBounds

private lemma rpow_three_halves_eq {x : ℝ} (hx : 0 ≤ x) :
    x ^ ((3 : ℝ) / 2) = x * Real.sqrt x := by
  rcases eq_or_lt_of_le hx with rfl | hpos
  · norm_num
  · rw [Real.sqrt_eq_rpow,
      show (3 : ℝ) / 2 = 1 + (1 : ℝ) / 2 by norm_num, Real.rpow_add hpos, Real.rpow_one]

private lemma sq_sum_le_card_mul_sum_sq {α : Type*} (s : Finset α) (f : α → ℝ) :
    (∑ i ∈ s, f i) ^ 2 ≤ (#s : ℝ) * ∑ i ∈ s, f i ^ 2 := by
  have h0 : 0 ≤ ∑ i ∈ s, ∑ j ∈ s, (f i - f j) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hexp : ∑ i ∈ s, ∑ j ∈ s, (f i - f j) ^ 2 =
      2 * ((#s : ℝ) * ∑ i ∈ s, f i ^ 2 - (∑ i ∈ s, f i) ^ 2) := by
    have hinner : ∀ i ∈ s, ∑ j ∈ s, (f i - f j) ^ 2 =
        (#s : ℝ) * f i ^ 2 - 2 * f i * (∑ j ∈ s, f j) + ∑ j ∈ s, f j ^ 2 := fun i _ ↦ by
      have h1 : ∀ j ∈ s, (f i - f j) ^ 2 = f i ^ 2 - 2 * f i * f j + f j ^ 2 :=
        fun _ _ ↦ by ring
      rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
    rw [Finset.sum_congr rfl hinner, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
    have hmid : (∑ x ∈ s, 2 * f x * ∑ j ∈ s, f j) = 2 * (∑ i ∈ s, f i) ^ 2 := by
      have h2 : ∀ x ∈ s, 2 * f x * ∑ j ∈ s, f j = f x * (2 * ∑ j ∈ s, f j) :=
        fun _ _ ↦ by ring
      rw [Finset.sum_congr rfl h2, ← Finset.sum_mul]
      ring
    rw [hmid]
    ring
  linarith

private lemma two_mul_choose_two_real (d : ℕ) :
    2 * (d.choose 2 : ℝ) = (d : ℝ) * ((d : ℝ) - 1) := by
  cases d with
  | zero => simp
  | succ k =>
    have h2 : 2 * (k + 1).choose 2 = (k + 1) * k := by
      have h1 := Nat.choose_two_right (k + 1)
      have hdvd : 2 ∣ (k + 1) * k := by
        simpa [Nat.add_sub_cancel] using (Nat.even_mul_pred_self (k + 1)).two_dvd
      rw [h1, Nat.add_sub_cancel, Nat.mul_div_cancel' hdvd]
    have hcast : ((2 * (k + 1).choose 2 : ℕ) : ℝ) = (((k + 1) * k : ℕ) : ℝ) := by
      exact_mod_cast h2
    push_cast at hcast ⊢
    linarith

/-- Finite-$n$ quadratic inequality for any $B_2$-free bipartite graph $G$ on $n$ vertices with
minimum degree at least $c \sqrt{n} \ge 2$. -/
private lemma card_edgeFinset_sq_le_of_isBipartite_free_two
    {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {n : ℕ} (hcard : Fintype.card V = n) (hbip : G.IsBipartite)
    (hfree : (bookCycleGraph 2).Free G)
    {c ε : ℝ} (hc : 0 < c) (hε : 0 < ε) (hcsqrt : 2 ≤ c * Real.sqrt (n : ℝ))
    (hdeg : ∀ v : V, c * Real.sqrt (n : ℝ) ≤ (G.degree v : ℝ)) :
    (#G.edgeFinset : ℝ) ^ 2 ≤
      max (4 / 27 + 2 * ε) (1 / 4 - 4 * c ^ 2 * ε) * (n : ℝ) ^ 3 +
        8 * c * ε * (n : ℝ) ^ 2 * Real.sqrt (n : ℝ) +
        6 * (n : ℝ) * (#G.edgeFinset : ℝ) := by
  classical
  obtain ⟨X₀, Y₀, hXY₀⟩ := hbip.exists_isBipartiteWith
  let U₀ : Finset V := Finset.univ.filter (· ∈ X₀)
  let W₀ : Finset V := Finset.univ \ U₀
  have hpart0 : G.IsBipartiteWith (U₀ : Set V) (W₀ : Set V) := by
    refine ⟨Finset.disjoint_coe.mpr disjoint_sdiff_self_right, fun u v hadj ↦ ?_⟩
    rcases hXY₀.mem_of_adj hadj with ⟨huX, hvY⟩ | ⟨huY, hvX⟩
    · refine Or.inl ⟨Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, huX⟩),
        Finset.mem_coe.mpr (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hm ↦ ?_⟩)⟩
      exact Set.disjoint_left.mp hXY₀.disjoint (Finset.mem_filter.mp hm).2 hvY
    · refine Or.inr ⟨Finset.mem_coe.mpr (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hm ↦ ?_⟩),
        Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvX⟩)⟩
      exact Set.disjoint_left.mp hXY₀.disjoint (Finset.mem_filter.mp hm).2 huY
  have hsum0 : #U₀ + #W₀ = n := by
    have hsub : U₀ ⊆ Finset.univ := Finset.subset_univ _
    have := Finset.card_sdiff_add_card_eq_card hsub
    rw [Finset.card_univ, hcard] at this
    dsimp [W₀]
    omega
  have hex_part : ∃ Xf Yf : Finset V,
      G.IsBipartiteWith (Xf : Set V) (Yf : Set V) ∧ #Xf ≤ #Yf ∧ #Xf + #Yf = n := by
    by_cases hle : #U₀ ≤ #W₀
    · exact ⟨U₀, W₀, hpart0, hle, hsum0⟩
    · exact ⟨W₀, U₀, hpart0.symm, by omega, by omega⟩
  obtain ⟨Xf, Yf, hbipXY, hXY_le, hXY_sum⟩ := hex_part
  have hXf_filt : Finset.univ.filter (· ∈ (Xf : Set V)) = Xf := by ext u; simp
  have hYf_filt : Finset.univ.filter (· ∈ (Yf : Set V)) = Yf := by ext u; simp
  have hn₁0 : 0 ≤ (#Xf : ℝ) := Nat.cast_nonneg _
  have hn₂0 : 0 ≤ (#Yf : ℝ) := Nat.cast_nonneg _
  have hn₁₂ : (#Xf : ℝ) ≤ (#Yf : ℝ) := Nat.cast_le.mpr hXY_le
  have hn₁₂_sum : (#Xf : ℝ) + (#Yf : ℝ) = (n : ℝ) := by exact_mod_cast hXY_sum
  have he_nonneg : 0 ≤ (#G.edgeFinset : ℝ) := Nat.cast_nonneg _
  have hcsX : (#G.edgeFinset : ℝ) ^ 2 ≤ (#Xf : ℝ) * ∑ u ∈ Xf, (G.degree u : ℝ) ^ 2 := by
    have hsum_deg : (#G.edgeFinset : ℝ) = ∑ u ∈ Xf, (G.degree u : ℝ) := by
      exact_mod_cast (SimpleGraph.isBipartiteWith_sum_degrees_eq_card_edges hbipXY).symm
    rw [hsum_deg]
    exact sq_sum_le_card_mul_sum_sq Xf (fun u ↦ (G.degree u : ℝ))
  have hcsY : (#G.edgeFinset : ℝ) ^ 2 ≤ (#Yf : ℝ) * ∑ v ∈ Yf, (G.degree v : ℝ) ^ 2 := by
    have hsum_deg : (#G.edgeFinset : ℝ) = ∑ v ∈ Yf, (G.degree v : ℝ) := by
      exact_mod_cast (SimpleGraph.isBipartiteWith_sum_degrees_eq_card_edges' hbipXY).symm
    rw [hsum_deg]
    exact sq_sum_le_card_mul_sum_sq Yf (fun v ↦ (G.degree v : ℝ))
  by_cases hcase : (bipGoodFourCycleCount G (Xf : Set V) 2 : ℝ) ≤ ε * (n : ℝ) ^ 2
  · have hlem22 := bipGoodFourCycleCount_ge (t := 2) (by decide) hbipXY hfree
    rw [show ((2 : ℕ).choose 2 : ℝ) = 1 by norm_num, hXf_filt, hYf_filt] at hlem22
    have hsumX_le : ∑ u ∈ Xf, (G.degree u : ℝ) ^ 2 ≤
        3 * (#G.edgeFinset : ℝ) + (#Yf : ℝ) ^ 2 + 2 * ε * (n : ℝ) ^ 2 := by
      linarith
    have hmul := mul_le_mul_of_nonneg_left hsumX_le hn₁0
    have hprod27 : (#Xf : ℝ) * (#Yf : ℝ) ^ 2 ≤ (4 / 27 : ℝ) * (n : ℝ) ^ 3 := by
      rw [← hn₁₂_sum]
      have hid : (4 / 27 : ℝ) * ((#Xf : ℝ) + (#Yf : ℝ)) ^ 3 - (#Xf : ℝ) * (#Yf : ℝ) ^ 2 =
          (1 / 27 : ℝ) * ((#Xf : ℝ) + 4 * (#Yf : ℝ)) * (2 * (#Xf : ℝ) - (#Yf : ℝ)) ^ 2 := by
        ring
      have hpos_f : 0 ≤ (1 / 27 : ℝ) * ((#Xf : ℝ) + 4 * (#Yf : ℝ)) *
          (2 * (#Xf : ℝ) - (#Yf : ℝ)) ^ 2 := mul_nonneg (by positivity) (sq_nonneg _)
      linarith
    have hn₁_le_n : (#Xf : ℝ) ≤ (n : ℝ) := by linarith
    have hA_term : (4 / 27 + 2 * ε) * (n : ℝ) ^ 3 ≤
        max (4 / 27 + 2 * ε) (1 / 4 - 4 * c ^ 2 * ε) * (n : ℝ) ^ 3 :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
    have hnonneg_extra : 0 ≤ 8 * c * ε * (n : ℝ) ^ 2 * Real.sqrt (n : ℝ) := by positivity
    have he_term : 3 * (#Xf : ℝ) * (#G.edgeFinset : ℝ) ≤ 6 * (n : ℝ) * (#G.edgeFinset : ℝ) := by
      nlinarith
    have h2ε_term : 2 * ε * (#Xf : ℝ) * (n : ℝ) ^ 2 ≤ 2 * ε * (n : ℝ) ^ 3 := by
      have hsq : 0 ≤ (n : ℝ) ^ 2 := sq_nonneg _
      nlinarith
    linarith
  · push Not at hcase
    let δ : ℝ := c * Real.sqrt (n : ℝ)
    have hδ_nonneg : 0 ≤ δ := by positivity
    have hδ_sub_nonneg : 0 ≤ δ - 2 := by dsimp [δ]; linarith
    have hcodeg_sum : 2 * (δ - 2) * (bipGoodFourCycleCount G (Xf : Set V) 2 : ℝ) ≤
        (#Yf : ℝ) * ∑ S ∈ Xf.powersetCard 2 with IsGoodSet G S, (codegree G S : ℝ) := by
      rw [bipGoodFourCycleCount_two_eq_sum hbipXY hfree, hXf_filt]
      push_cast
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_le_sum fun S hS ↦ ?_
      obtain ⟨hSpow, hSgood⟩ := Finset.mem_filter.mp hS
      obtain ⟨hSsub, hScard⟩ := Finset.mem_powersetCard.mp hSpow
      have hc_le : (codegree G S : ℝ) * (δ - 2) ≤ (#Yf : ℝ) := by
        have h1 := codegree_mul_sub_two_le_card_part_of_isGoodSet hbipXY hfree
          (by rwa [hXf_filt]) hScard hSgood (fun v _ ↦ hdeg v)
        rw [hXf_filt] at h1
        linarith
      have hch := two_mul_choose_two_real (codegree G S)
      have hcg_ge1 : 1 ≤ (codegree G S : ℝ) := by
        have hg := isGoodSet_iff.mp hSgood
        have : 1 ≤ codegree G S := by omega
        exact_mod_cast this
      calc 2 * (δ - 2) * ((codegree G S).choose 2 : ℝ)
          = ((codegree G S : ℝ) * (δ - 2)) * ((codegree G S : ℝ) - 1) := by
              linear_combination (δ - 2) * hch
        _ ≤ (#Yf : ℝ) * (codegree G S : ℝ) :=
              mul_le_mul hc_le (by linarith) (by linarith) hn₂0
    have hQ2 := four_mul_bipGoodFourCycleCount_two_le hbipXY hfree (fun v _ ↦ hdeg v)
    rw [hXf_filt, hYf_filt] at hQ2
    have hQ2_mul := mul_le_mul_of_nonneg_left hQ2 hn₂0
    have hlem22 := bipGoodFourCycleCount_ge (t := 2) (by decide) hbipXY.symm hfree
    rw [show ((2 : ℕ).choose 2 : ℝ) = 1 by norm_num, hYf_filt, hXf_filt] at hlem22
    have hlem22_mul := mul_le_mul_of_nonneg_left hlem22 (by positivity : 0 ≤ 4 * (#Yf : ℝ))
    have hcomb : (#Yf : ℝ) * (∑ v ∈ Yf, (G.degree v : ℝ) ^ 2) +
        4 * δ * (δ - 2) * (bipGoodFourCycleCount G (Xf : Set V) 2 : ℝ) ≤
        2 * (#Xf : ℝ) ^ 2 * (#Yf : ℝ) + 6 * (#Yf : ℝ) * (#G.edgeFinset : ℝ) := by
      have hδ_mul := mul_le_mul_of_nonneg_left hcodeg_sum (by positivity : 0 ≤ 2 * δ)
      linarith
    have hlower_N1 : 4 * c ^ 2 * ε * (n : ℝ) ^ 3 -
        8 * c * ε * (n : ℝ) ^ 2 * Real.sqrt (n : ℝ) ≤
        4 * δ * (δ - 2) * (bipGoodFourCycleCount G (Xf : Set V) 2 : ℝ) := by
      have hmul := mul_le_mul_of_nonneg_left hcase.le
        (mul_nonneg (by positivity : 0 ≤ 4 * δ) hδ_sub_nonneg)
      have hsqn : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) :=
        Real.mul_self_sqrt (Nat.cast_nonneg n)
      have hexp : 4 * δ * (δ - 2) * (ε * (n : ℝ) ^ 2) =
          4 * c ^ 2 * ε * (n : ℝ) ^ 3 - 8 * c * ε * (n : ℝ) ^ 2 * Real.sqrt (n : ℝ) := by
        dsimp [δ]
        calc 4 * (c * Real.sqrt (n : ℝ)) * (c * Real.sqrt (n : ℝ) - 2) * (ε * (n : ℝ) ^ 2)
            = 4 * c ^ 2 * ε * (n : ℝ) ^ 2 * (Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ)) -
                8 * c * ε * (n : ℝ) ^ 2 * Real.sqrt (n : ℝ) := by ring
          _ = 4 * c ^ 2 * ε * (n : ℝ) ^ 3 - 8 * c * ε * (n : ℝ) ^ 2 * Real.sqrt (n : ℝ) := by
                rw [hsqn]; ring
      linarith
    have hprod4 : 2 * (#Xf : ℝ) ^ 2 * (#Yf : ℝ) ≤ (1 / 4 : ℝ) * (n : ℝ) ^ 3 := by
      rw [← hn₁₂_sum]
      have hid : ((#Xf : ℝ) + (#Yf : ℝ)) ^ 3 - 8 * (#Xf : ℝ) ^ 2 * (#Yf : ℝ) =
          ((#Yf : ℝ) - (#Xf : ℝ)) *
            ((#Yf : ℝ) ^ 2 + 4 * (#Xf : ℝ) * (#Yf : ℝ) - (#Xf : ℝ) ^ 2) := by
        ring
      have hpos1 : 0 ≤ (#Yf : ℝ) - (#Xf : ℝ) := by linarith
      have hpos2 : 0 ≤ (#Yf : ℝ) ^ 2 + 4 * (#Xf : ℝ) * (#Yf : ℝ) - (#Xf : ℝ) ^ 2 := by
        nlinarith
      have hprod := mul_nonneg hpos1 hpos2
      linarith
    have hn₂_le_n : (#Yf : ℝ) ≤ (n : ℝ) := by linarith
    have he_term : 6 * (#Yf : ℝ) * (#G.edgeFinset : ℝ) ≤ 6 * (n : ℝ) * (#G.edgeFinset : ℝ) := by
      nlinarith
    have hA_term : (1 / 4 - 4 * c ^ 2 * ε) * (n : ℝ) ^ 3 ≤
        max (4 / 27 + 2 * ε) (1 / 4 - 4 * c ^ 2 * ε) * (n : ℝ) ^ 3 :=
      mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
    linarith

/-- For $\varepsilon \ge 0$, taking the maximum of the two square-root branches commutes with
`Real.sqrt` since $\frac{4}{27} + 2\varepsilon \ge 0$. -/
theorem max_sqrt_bipartiteBookTwo_eq (c : ℝ) {ε : ℝ} (hε : 0 ≤ ε) :
    max (Real.sqrt (4 / 27 + 2 * ε)) (Real.sqrt (1 / 4 - 4 * c ^ 2 * ε)) =
      Real.sqrt (max (4 / 27 + 2 * ε) (1 / 4 - 4 * c ^ 2 * ε)) := by
  have ha : 0 ≤ (4 / 27 : ℝ) + 2 * ε := by positivity
  by_cases hle : (4 / 27 : ℝ) + 2 * ε ≤ 1 / 4 - 4 * c ^ 2 * ε
  · rw [max_eq_right hle, max_eq_right (Real.sqrt_le_sqrt hle)]
  · push Not at hle
    rw [max_eq_left hle.le]
    by_cases hb : 0 ≤ (1 / 4 : ℝ) - 4 * c ^ 2 * ε
    · exact max_eq_left (Real.sqrt_le_sqrt hle.le)
    · push Not at hb
      rw [Real.sqrt_eq_zero_of_nonpos hb.le]
      exact max_eq_left (Real.sqrt_nonneg _)

/-- For any $c > 0$, $\varepsilon > 0$, and $\eta > 0$, every sufficiently large $n$-vertex
$B_2$-free bipartite graph $G$ with minimum degree $\delta(G) \ge c \sqrt{n}$ satisfies
$e(G) \le \left(\max\left\{\sqrt{\frac{4}{27} + 2\varepsilon},
  \sqrt{\frac{1}{4} - 4 c^2 \varepsilon}\right\} + \eta\right) n^{3/2}$. -/
theorem eventually_card_edgeFinset_le_of_isBipartite_free_bookCycleGraph_two
    {c ε η : ℝ} (hc : 0 < c) (hε : 0 < ε) (hη : 0 < η) :
    ∀ᶠ n : ℕ in Filter.atTop,
      ∀ {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
        Fintype.card V = n → G.IsBipartite → (bookCycleGraph 2).Free G →
          (∀ v : V, c * Real.sqrt (n : ℝ) ≤ (G.degree v : ℝ)) →
          (#G.edgeFinset : ℝ) ≤
            (max (Real.sqrt (4 / 27 + 2 * ε)) (Real.sqrt (1 / 4 - 4 * c ^ 2 * ε)) + η) *
              (n : ℝ) ^ ((3 : ℝ) / 2) := by
  obtain ⟨B₁, hB₁⟩ := exists_nat_ge ((2 / c) ^ 2)
  obtain ⟨B₂, hB₂⟩ := exists_nat_ge ((6 / η) ^ 2)
  obtain ⟨B₃, hB₃⟩ := exists_nat_ge ((64 * c * ε / η ^ 2) ^ 2)
  obtain ⟨B₄, hB₄⟩ := exists_nat_ge (72 / η ^ 2)
  rw [Filter.eventually_atTop]
  refine ⟨max (max B₁ B₂) (max B₃ B₄ + 1), fun n hn V _ G _ hcard hbip hfree hdeg ↦ ?_⟩
  have hn_pos : 0 < (n : ℝ) := by
    have : 1 ≤ n := le_trans (le_trans (Nat.le_add_left 1 _) (le_max_right _ _)) hn
    exact_mod_cast this
  have hn_B₁ : (2 / c) ^ 2 ≤ (n : ℝ) := hB₁.trans
    (Nat.cast_le.mpr ((le_trans (le_max_left _ _) (le_max_left _ _)).trans hn))
  have hn_B₂ : (6 / η) ^ 2 ≤ (n : ℝ) := hB₂.trans
    (Nat.cast_le.mpr ((le_trans (le_max_right _ _) (le_max_left _ _)).trans hn))
  have hn_B₃ : (64 * c * ε / η ^ 2) ^ 2 ≤ (n : ℝ) := hB₃.trans
    (Nat.cast_le.mpr ((le_trans (le_max_left _ _)
      ((Nat.le_succ _).trans (le_max_right _ _))).trans hn))
  have hn_B₄ : 72 / η ^ 2 ≤ (n : ℝ) := hB₄.trans
    (Nat.cast_le.mpr ((le_trans (le_max_right _ _)
      ((Nat.le_succ _).trans (le_max_right _ _))).trans hn))
  have hcsqrt_ge : 2 ≤ c * Real.sqrt (n : ℝ) := by
    have h1 : 2 / c ≤ Real.sqrt (n : ℝ) := by
      rw [← Real.sqrt_sq (by positivity : 0 ≤ 2 / c)]
      exact Real.sqrt_le_sqrt hn_B₁
    have h2 := (div_le_iff₀ hc).mp h1
    linarith
  have h3n_le : 3 * (n : ℝ) ≤ (η / 2) * (n : ℝ) * Real.sqrt (n : ℝ) := by
    have h1 : 6 / η ≤ Real.sqrt (n : ℝ) := by
      rw [← Real.sqrt_sq (by positivity : 0 ≤ 6 / η)]
      exact Real.sqrt_le_sqrt hn_B₂
    have h2 := (div_le_iff₀ hη).mp h1
    nlinarith
  have h8cε_le : 8 * c * ε * (n : ℝ) ^ 2 * Real.sqrt (n : ℝ) ≤ (η ^ 2 / 8) * (n : ℝ) ^ 3 := by
    have h1 : 64 * c * ε / η ^ 2 ≤ Real.sqrt (n : ℝ) := by
      rw [← Real.sqrt_sq (by positivity : 0 ≤ 64 * c * ε / η ^ 2)]
      exact Real.sqrt_le_sqrt hn_B₃
    have h2 : 64 * c * ε ≤ Real.sqrt (n : ℝ) * η ^ 2 := (div_le_iff₀ (by positivity)).mp h1
    have hsqn : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) := Real.mul_self_sqrt hn_pos.le
    have hmul := mul_le_mul_of_nonneg_right h2
      (by positivity : 0 ≤ (n : ℝ) ^ 2 * Real.sqrt (n : ℝ) / 8)
    calc 8 * c * ε * (n : ℝ) ^ 2 * Real.sqrt (n : ℝ)
        = (64 * c * ε) * ((n : ℝ) ^ 2 * Real.sqrt (n : ℝ) / 8) := by ring
      _ ≤ (Real.sqrt (n : ℝ) * η ^ 2) * ((n : ℝ) ^ 2 * Real.sqrt (n : ℝ) / 8) := hmul
      _ = (η ^ 2 / 8) * (n : ℝ) ^ 2 * (Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ)) := by ring
      _ = (η ^ 2 / 8) * (n : ℝ) ^ 3 := by rw [hsqn]; ring
  have h9n_le : 9 * (n : ℝ) ^ 2 ≤ (η ^ 2 / 8) * (n : ℝ) ^ 3 := by
    have h1 : 72 ≤ (n : ℝ) * η ^ 2 := (div_le_iff₀ (by positivity)).mp hn_B₄
    nlinarith [sq_nonneg (n : ℝ)]
  have hquad := card_edgeFinset_sq_le_of_isBipartite_free_two G hcard hbip hfree hc hε
    hcsqrt_ge hdeg
  let A : ℝ := max (4 / 27 + 2 * ε) (1 / 4 - 4 * c ^ 2 * ε)
  let M : ℝ := max (Real.sqrt (4 / 27 + 2 * ε)) (Real.sqrt (1 / 4 - 4 * c ^ 2 * ε))
  have hA_pos : 0 < A := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  have hM_eq : M = Real.sqrt A := max_sqrt_bipartiteBookTwo_eq c hε.le
  have hM_nonneg : 0 ≤ M := hM_eq ▸ Real.sqrt_nonneg A
  have hM_sq : M ^ 2 = A := by rw [hM_eq, Real.sq_sqrt hA_pos.le]
  rw [rpow_three_halves_eq hn_pos.le]
  change (#G.edgeFinset : ℝ) ≤ (M + η) * ((n : ℝ) * Real.sqrt (n : ℝ))
  change (#G.edgeFinset : ℝ) ^ 2 ≤
      A * (n : ℝ) ^ 3 + 8 * c * ε * (n : ℝ) ^ 2 * Real.sqrt (n : ℝ) +
        6 * (n : ℝ) * (#G.edgeFinset : ℝ) at hquad
  by_contra hgt
  push Not at hgt
  have he_sub : (M + η / 2) * (n : ℝ) * Real.sqrt (n : ℝ) < (#G.edgeFinset : ℝ) - 3 * (n : ℝ) := by
    linarith
  have hlhs_pos : 0 ≤ (M + η / 2) * (n : ℝ) * Real.sqrt (n : ℝ) := by positivity
  have hsq_lt :
      ((M + η / 2) * (n : ℝ) * Real.sqrt (n : ℝ)) ^ 2 < ((#G.edgeFinset : ℝ) - 3 * (n : ℝ)) ^ 2 :=
    sq_lt_sq' (by linarith) he_sub
  have hsqn : Real.sqrt (n : ℝ) ^ 2 = (n : ℝ) := Real.sq_sqrt hn_pos.le
  have hlhs_expand : ((M + η / 2) * (n : ℝ) * Real.sqrt (n : ℝ)) ^ 2 =
      (A + M * η + η ^ 2 / 4) * (n : ℝ) ^ 3 := by
    calc ((M + η / 2) * (n : ℝ) * Real.sqrt (n : ℝ)) ^ 2
        = (M + η / 2) ^ 2 * (n : ℝ) ^ 2 * Real.sqrt (n : ℝ) ^ 2 := by ring
      _ = (M ^ 2 + M * η + η ^ 2 / 4) * (n : ℝ) ^ 2 * (n : ℝ) := by rw [hsqn]; ring
      _ = (A + M * η + η ^ 2 / 4) * (n : ℝ) ^ 3 := by rw [hM_sq]; ring
  have hMη_nonneg : 0 ≤ M * η * (n : ℝ) ^ 3 := by positivity
  have hrhs_le : ((#G.edgeFinset : ℝ) - 3 * (n : ℝ)) ^ 2 ≤ (A + η ^ 2 / 4) * (n : ℝ) ^ 3 := by
    have h1 : ((#G.edgeFinset : ℝ) - 3 * (n : ℝ)) ^ 2 =
        (#G.edgeFinset : ℝ) ^ 2 - 6 * (n : ℝ) * (#G.edgeFinset : ℝ) + 9 * (n : ℝ) ^ 2 := by ring
    linarith
  linarith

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
    (fun x _ ↦ Finset.mem_coe.mp x.2)
    (fun _ _ _ _ h ↦ Subtype.ext h)
    (fun a ha ↦ ⟨⟨a, Finset.mem_coe.mpr ha⟩, Finset.mem_univ _, rfl⟩)
    (fun x _ ↦ degree_induce_eq_card_filter G x)

/-- Deleting a single vertex $v \in S$ from `G.induce S` removes exactly `degree v` edges. -/
private lemma card_edgeFinset_induce_eq_erase_add_degree {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {S : Finset V} (v : ↑(S : Set V)) :
    #(G.induce (S : Set V)).edgeFinset =
      #(G.induce ((S.erase v.1 : Finset V) : Set V)).edgeFinset +
        (G.induce (S : Set V)).degree v := by
  have hvS : v.1 ∈ S := Finset.mem_coe.mp v.2
  have h1 := two_mul_card_edgeFinset_induce G S
  have h2 := two_mul_card_edgeFinset_induce G (S.erase v.1)
  have hdeg := degree_induce_eq_card_filter G v
  have hins : S = insert v.1 (S.erase v.1) := (Finset.insert_erase hvS).symm
  have hnot : v.1 ∉ S.erase v.1 := Finset.notMem_erase v.1 S
  have hsum_split : ∑ a ∈ S, #(S.filter (G.Adj a ·)) =
      ∑ a ∈ S.erase v.1, #((S.erase v.1).filter (G.Adj a ·)) + 2 * #(S.filter (G.Adj v.1 ·)) := by
    conv_lhs => rw [hins, Finset.sum_insert hnot, ← hins]
    have hinner : ∀ a ∈ S.erase v.1,
        #(S.filter (G.Adj a ·)) =
          (if G.Adj a v.1 then 1 else 0) + #((S.erase v.1).filter (G.Adj a ·)) := fun a _ ↦ by
      conv_lhs => rw [hins, Finset.filter_insert]
      split_ifs with hav
      · rw [Finset.card_insert_of_notMem (fun hm ↦ hnot (Finset.mem_filter.mp hm).1)]
        omega
      · simp
    rw [Finset.sum_congr rfl hinner, Finset.sum_add_distrib, ← Finset.card_filter]
    have hfilt_eq : {a ∈ S.erase v.1 | G.Adj a v.1} = S.filter (G.Adj v.1 ·) := by
      ext a
      simp only [Finset.mem_filter, Finset.mem_erase, G.adj_comm a v.1]
      exact ⟨fun ⟨⟨_, haS⟩, hva⟩ ↦ ⟨haS, hva⟩,
        fun ⟨haS, hva⟩ ↦ ⟨⟨hva.ne.symm, haS⟩, hva⟩⟩
    rw [hfilt_eq]
    ring
  omega

/-- Iteratively delete vertices of degree strictly less than a fixed threshold $D$ until all
remaining vertices in `G.induce S` have degree at least $D$. -/
private lemma exists_induce_minDegree_ge_fixed {n : ℕ}
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (D : ℝ) :
    ∃ S : Finset (Fin n),
      (#G.edgeFinset : ℝ) ≤
        (#(G.induce (S : Set (Fin n))).edgeFinset : ℝ) + D * ((n - #S : ℕ) : ℝ) ∧
      ∀ v : ↑(S : Set (Fin n)), D ≤ ((G.induce (S : Set (Fin n))).degree v : ℝ) := by
  have step : ∀ k : ℕ, ∀ S : Finset (Fin n), #S = k →
      ∃ T : Finset (Fin n), T ⊆ S ∧
        (#(G.induce (S : Set (Fin n))).edgeFinset : ℝ) ≤
          (#(G.induce (T : Set (Fin n))).edgeFinset : ℝ) + D * ((#S - #T : ℕ) : ℝ) ∧
        ∀ v : ↑(T : Set (Fin n)), D ≤ ((G.induce (T : Set (Fin n))).degree v : ℝ) := by
    intro k
    induction k using Nat.strongRecOn with
    | ind k ih =>
      intro S hSk
      by_cases hall : ∀ v : ↑(S : Set (Fin n)), D ≤ ((G.induce (S : Set (Fin n))).degree v : ℝ)
      · refine ⟨S, subset_rfl, ?_, hall⟩
        simp
      · push Not at hall
        obtain ⟨v, hv_lt⟩ := hall
        have hvS : v.1 ∈ S := Finset.mem_coe.mp v.2
        have her_card : #(S.erase v.1) < k := by
          rw [Finset.card_erase_of_mem hvS, hSk]
          have : 1 ≤ #S := Finset.card_pos.mpr ⟨v.1, hvS⟩
          omega
        obtain ⟨T, hTS', hT_edge, hT_deg⟩ := ih #(S.erase v.1) her_card (S.erase v.1) rfl
        have hTS : T ⊆ S := hTS'.trans (Finset.erase_subset _ _)
        have hdel := card_edgeFinset_induce_eq_erase_add_degree G v
        have hdel_real : (#(G.induce (S : Set (Fin n))).edgeFinset : ℝ) ≤
            (#(G.induce ((S.erase v.1 : Finset (Fin n)) : Set (Fin n))).edgeFinset : ℝ) + D := by
          have hcast : (#(G.induce (S : Set (Fin n))).edgeFinset : ℝ) =
              (#(G.induce ((S.erase v.1 : Finset (Fin n)) : Set (Fin n))).edgeFinset : ℝ) +
                ((G.induce (S : Set (Fin n))).degree v : ℝ) := by exact_mod_cast hdel
          linarith
        have hcard_T_le : #T ≤ #(S.erase v.1) := Finset.card_le_card hTS'
        have hcard_er : #(S.erase v.1) + 1 = #S := by
          rw [Finset.card_erase_of_mem hvS]
          have : 1 ≤ #S := Finset.card_pos.mpr ⟨v.1, hvS⟩
          omega
        have hdiff_eq : ((#S - #T : ℕ) : ℝ) = ((#(S.erase v.1) - #T : ℕ) : ℝ) + 1 := by
          have : #S - #T = (#(S.erase v.1) - #T) + 1 := by omega
          exact_mod_cast this
        refine ⟨T, hTS, ?_, hT_deg⟩
        rw [hdiff_eq]
        linarith
  obtain ⟨S, _, hS_edge, hS_deg⟩ := step #(Finset.univ : Finset (Fin n)) Finset.univ rfl
  have e_univ : #G.edgeFinset =
      #(G.induce ((Finset.univ : Finset (Fin n)) : Set (Fin n))).edgeFinset := by
    have h2G := SimpleGraph.sum_degrees_eq_twice_card_edges G
    have h2U := two_mul_card_edgeFinset_induce G Finset.univ
    have hsum_deg : ∑ v : Fin n, G.degree v =
        ∑ a ∈ (Finset.univ : Finset (Fin n)), #(Finset.univ.filter (G.Adj a ·)) := by
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      congr 1; ext b; simp [SimpleGraph.mem_neighborFinset]
    omega
  refine ⟨S, ?_, hS_deg⟩
  rw [Nat.cast_inj.mpr e_univ]
  simpa [Finset.card_univ] using hS_edge

/-- Improved asymptotic upper bound for the bipartite Turán number of
$B_2 = K_2 \mathbin{\square} S_2$: for every $\varepsilon > 0$ and all sufficiently large $n$,
$\mathrm{ex}_{\mathrm{bip}}(n, B_2) \le 0.468 (1 + \varepsilon) n^{3/2}$. -/
theorem eventually_bipartiteExtremalNumber_bookCycleGraph_two_le {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in Filter.atTop,
      (SimpleGraph.bipartiteExtremalNumber n (bookCycleGraph 2) : ℝ) ≤
        (468 / 1000 : ℝ) * (1 + ε) * (n : ℝ) ^ ((3 : ℝ) / 2) := by
  let c : ℝ := 468 / 1000
  let ε₀ : ℝ := 354 / 10000
  have hc : 0 < c := by norm_num [c]
  have hε₀ : 0 < ε₀ := by norm_num [ε₀]
  let M : ℝ := max (Real.sqrt (4 / 27 + 2 * ε₀)) (Real.sqrt (1 / 4 - 4 * c ^ 2 * ε₀))
  have hM_lt_c : M < c := by
    have hb1 : (4 / 27 : ℝ) + 2 * ε₀ < c ^ 2 := by norm_num [c, ε₀]
    have hb2 : (1 / 4 : ℝ) - 4 * c ^ 2 * ε₀ < c ^ 2 := by norm_num [c, ε₀]
    have hs1 : Real.sqrt (4 / 27 + 2 * ε₀) < c := by
      have h0 : 0 ≤ (4 / 27 : ℝ) + 2 * ε₀ := by norm_num [ε₀]
      have hlt := (Real.sqrt_lt_sqrt_iff h0).mpr hb1
      rwa [Real.sqrt_sq hc.le] at hlt
    have hs2 : Real.sqrt (1 / 4 - 4 * c ^ 2 * ε₀) < c := by
      have h0 : 0 ≤ (1 / 4 : ℝ) - 4 * c ^ 2 * ε₀ := by norm_num [c, ε₀]
      have hlt := (Real.sqrt_lt_sqrt_iff h0).mpr hb2
      rwa [Real.sqrt_sq hc.le] at hlt
    exact max_lt hs1 hs2
  let η : ℝ := c - M
  have hη : 0 < η := sub_pos.mpr hM_lt_c
  obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp
    (eventually_card_edgeFinset_le_of_isBipartite_free_bookCycleGraph_two hc hε₀ hη)
  obtain ⟨B_small, hB_small⟩ := exists_nat_ge ((N₁ : ℝ) ^ 2 / (c * ε))
  rw [Filter.eventually_atTop]
  refine ⟨B_small + 1, fun n hn ↦ ?_⟩
  let R : ℝ := (468 / 1000 : ℝ) * (1 + ε) * (n : ℝ) ^ ((3 : ℝ) / 2)
  have hR_nonneg : 0 ≤ R := by positivity
  suffices hnat : SimpleGraph.bipartiteExtremalNumber n (bookCycleGraph 2) ≤ ⌊R⌋₊ by
    exact (Nat.cast_le.mpr hnat).trans (Nat.floor_le hR_nonneg)
  rw [SimpleGraph.bipartiteExtremalNumber_le_iff]
  intro G _ hbipG hfreeG
  refine Nat.le_floor ?_
  obtain ⟨S, hdel, hmin_deg⟩ := exists_induce_minDegree_ge_fixed G (c * Real.sqrt (n : ℝ))
  have hn'_le_n : #S ≤ n := by
    calc #S ≤ Fintype.card (Fin n) := Finset.card_le_univ S
      _ = n := Fintype.card_fin n
  have hn_pos : 0 < (n : ℝ) := by
    have : 1 ≤ n := le_trans (Nat.le_add_left 1 _) hn
    exact_mod_cast this
  by_cases hn'_lt : #S < N₁
  · have hS_edges_nat : #(G.induce (S : Set (Fin n))).edgeFinset ≤ N₁ ^ 2 := by
      have h2 := two_mul_card_edgeFinset_induce G S
      have hsum_le : ∑ a ∈ S, #(S.filter (G.Adj a ·)) ≤ #S * #S := by
        calc ∑ a ∈ S, #(S.filter (G.Adj a ·))
            ≤ ∑ _a ∈ S, #S := Finset.sum_le_sum fun _ _ ↦ Finset.card_filter_le _ _
          _ = #S * #S := by rw [Finset.sum_const, smul_eq_mul]
      have hsq : #S * #S ≤ N₁ ^ 2 := by rw [← sq]; exact Nat.pow_le_pow_left hn'_lt.le 2
      omega
    have hS_edges : (#(G.induce (S : Set (Fin n))).edgeFinset : ℝ) ≤ (N₁ : ℝ) ^ 2 := by
      exact_mod_cast hS_edges_nat
    have hn_ge_ratio : (N₁ : ℝ) ^ 2 / (c * ε) ≤ (n : ℝ) :=
      hB_small.trans (Nat.cast_le.mpr (le_trans (Nat.le_succ _) hn))
    have hN₁_bound : (N₁ : ℝ) ^ 2 ≤ c * ε * (n : ℝ) ^ ((3 : ℝ) / 2) := by
      have h1 : (N₁ : ℝ) ^ 2 ≤ (n : ℝ) * (c * ε) := (div_le_iff₀ (by positivity)).mp hn_ge_ratio
      have hsqrt_ge1 : 1 ≤ Real.sqrt (n : ℝ) := by
        rw [← Real.sqrt_one]
        exact Real.sqrt_le_sqrt (by
          have : 1 ≤ n := le_trans (Nat.le_add_left 1 _) hn
          exact_mod_cast this)
      rw [rpow_three_halves_eq hn_pos.le]
      have hmul := mul_le_mul_of_nonneg_left hsqrt_ge1 (by positivity : 0 ≤ c * ε * (n : ℝ))
      linarith
    have hdel_term : c * Real.sqrt (n : ℝ) * ((n - #S : ℕ) : ℝ) ≤
        c * (n : ℝ) ^ ((3 : ℝ) / 2) := by
      rw [rpow_three_halves_eq hn_pos.le]
      have hsub_le : ((n - #S : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n #S
      have hmul := mul_le_mul_of_nonneg_left hsub_le (by positivity : 0 ≤ c * Real.sqrt (n : ℝ))
      linarith
    calc (#G.edgeFinset : ℝ)
        ≤ (#(G.induce (S : Set (Fin n))).edgeFinset : ℝ) +
            c * Real.sqrt (n : ℝ) * ((n - #S : ℕ) : ℝ) := hdel
      _ ≤ (N₁ : ℝ) ^ 2 + c * (n : ℝ) ^ ((3 : ℝ) / 2) := add_le_add hS_edges hdel_term
      _ ≤ c * ε * (n : ℝ) ^ ((3 : ℝ) / 2) + c * (n : ℝ) ^ ((3 : ℝ) / 2) :=
            add_le_add hN₁_bound le_rfl
      _ = R := by dsimp [R, c]; ring
  · push Not at hn'_lt
    let H := G.induce (S : Set (Fin n))
    have hcardH : Fintype.card ↑(S : Set (Fin n)) = #S := Fintype.card_coe S
    have hbipH : H.IsBipartite := by
      obtain ⟨X, Y, hXY⟩ := hbipG.exists_isBipartiteWith
      have hXY' : H.IsBipartiteWith {x : ↑(S : Set (Fin n)) | x.1 ∈ X}
          {x : ↑(S : Set (Fin n)) | x.1 ∈ Y} :=
        ⟨Set.disjoint_iff.mpr fun x ⟨hxX, hxY⟩ ↦ Set.disjoint_left.mp hXY.disjoint hxX hxY,
          fun _ _ hab ↦ hXY.mem_of_adj hab⟩
      exact hXY'.isBipartite
    have hfreeH : (bookCycleGraph 2).Free H := by
      rintro ⟨f⟩
      exact hfreeG ⟨SimpleGraph.Copy.induce G (S : Set (Fin n)) |>.comp f⟩
    have hsqrt_le : Real.sqrt (#S : ℝ) ≤ Real.sqrt (n : ℝ) :=
      Real.sqrt_le_sqrt (Nat.cast_le.mpr hn'_le_n)
    have hdegH : ∀ v : ↑(S : Set (Fin n)), c * Real.sqrt (#S : ℝ) ≤ (H.degree v : ℝ) := fun v ↦
      le_trans (mul_le_mul_of_nonneg_left hsqrt_le hc.le) (hmin_deg v)
    have hlem := hN₁ #S hn'_lt H hcardH hbipH hfreeH hdegH
    have hMη : M + η = c := add_sub_cancel M c
    rw [hMη] at hlem
    have hcomb_rpow : c * (#S : ℝ) ^ ((3 : ℝ) / 2) + c * Real.sqrt (n : ℝ) * ((n - #S : ℕ) : ℝ) ≤
        c * (n : ℝ) ^ ((3 : ℝ) / 2) := by
      rw [rpow_three_halves_eq (Nat.cast_nonneg #S), rpow_three_halves_eq hn_pos.le,
        Nat.cast_sub hn'_le_n]
      have h1 : (#S : ℝ) * Real.sqrt (#S : ℝ) ≤ (#S : ℝ) * Real.sqrt (n : ℝ) :=
        mul_le_mul_of_nonneg_left hsqrt_le (Nat.cast_nonneg #S)
      have hmul_c := mul_le_mul_of_nonneg_left h1 hc.le
      linarith
    have hcn_nonneg : 0 ≤ c * ε * (n : ℝ) ^ ((3 : ℝ) / 2) := by positivity
    calc (#G.edgeFinset : ℝ)
        ≤ (#H.edgeFinset : ℝ) + c * Real.sqrt (n : ℝ) * ((n - #S : ℕ) : ℝ) := hdel
      _ ≤ c * (#S : ℝ) ^ ((3 : ℝ) / 2) + c * Real.sqrt (n : ℝ) * ((n - #S : ℕ) : ℝ) :=
            add_le_add hlem le_rfl
      _ ≤ c * (n : ℝ) ^ ((3 : ℝ) / 2) := hcomb_rpow
      _ ≤ c * (n : ℝ) ^ ((3 : ℝ) / 2) + c * ε * (n : ℝ) ^ ((3 : ℝ) / 2) :=
            le_add_of_nonneg_right hcn_nonneg
      _ = R := by dsimp [R, c]; ring

end BipartiteAsymptoticBounds

end Papers.arxiv_2604_11366
