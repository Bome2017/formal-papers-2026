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

public import PaperLib.Combinatorics.ErdosHajnal.Closures
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Nat.Choose.Basic
public import Papers.arxiv_2604_11366.Defs

import PaperLib.Combinatorics.ExtremalGraphTheory.SpiderTuran
import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Auxiliary Codegree Hypergraph and Lower Bounds for Good $4$-Cycles

Formalization of Claims 2.2–2.5 (`cla: 211`–`cla: 214`), Lemma 2.1
(`lem: lower bound of number of C4 for Bt`), and Lemma 2.2
(`lem: lower bound of number of C4 for Bt on bip`) from `arXiv:2604.11366v1` (`main.tex:730–996`).

## Main declarations

* `free_spiderGraph_two_induce_neighborSet`, `card_edgeFinset_induce_neighborSet_le`: Claim 2.2
  (`cla: 211`) and the spider Turán bound $e(G[N(v)]) \le t \, d(v)$.
* `card_outside_large_inter_le`: Claim 2.3 (`cla: 212`), bounding hyperedges of size $\ge t + 2$.
* `eq_of_many_exact_inter`: Claim 2.4 (`cla: 213`), uniqueness of $t$-element traces of
  multiplicity $\ge t$.
* `card_exact_inter_le_of_few`: Claim 2.5 (`cla: 214`), Hall-matching bound on $t$-element traces
  of multiplicity $\le t - 1$.
* `sum_codegree_mul_sub_one_ge`: Lemma 2.1, lower bound on $\sum_{S\text{ good}} d(S)(d(S) - 1)$.
* `sum_goodSet_choose_two_le_bipGoodFourCycleCount`, `bipGoodFourCycleCount_two_eq_sum`,
  `bipGoodFourCycleCount_ge`: bipartite $C_4$ bound (`eq: sum of dv 2`), exact $t = 2$ equality,
  and Lemma 2.2 lower bound on $N_i(C_4, G)$.

## Source correspondence

* `cla: 211` (`main.tex:754–763`): `free_spiderGraph_two_induce_neighborSet`,
  `card_edgeFinset_induce_neighborSet_le`
* `cla: 212` (`main.tex:795–807`): `card_outside_large_inter_le`
* `cla: 213` (`main.tex:811–820`): `eq_of_many_exact_inter`
* `cla: 214` (`main.tex:822–840`): `card_exact_inter_le_of_few`
* `lem: lower bound of number of C4 for Bt` (`main.tex:739–878`): `sum_codegree_mul_sub_one_ge`
* `lem: lower bound of number of C4 for Bt on bip` (`main.tex:883–995`):
  `sum_goodSet_choose_two_le_bipGoodFourCycleCount`, `bipGoodFourCycleCount_two_eq_sum`,
  `bipGoodFourCycleCount_ge`

## Formalization Notes

* `eq: sum of dv 2` (`main.tex:985`): equality holds for $t \le 2$
  (`bipGoodFourCycleCount_two_eq_sum`), whereas for $t \ge 3$ only `≤` holds
  (`sum_goodSet_choose_two_le_bipGoodFourCycleCount`); Lemma 2.2 (`bipGoodFourCycleCount_ge`) needs
  only `≤` and holds unconditionally (see `README.md#formalization-notes`).
-/

public section

open Finset
open scoped SimpleGraph

namespace Papers.arxiv_2604_11366

/-! ### Claim 2.2: Spider-Freeness of Neighborhoods -/

section SpiderNeighborhood

/-- **Claim 2.2 (`cla: 211`)**: In any $B_t$-free graph $G$, the neighborhood $G[N(v)]$ of any
vertex $v$ contains no spider with $t$ legs of length $2$. -/
theorem free_spiderGraph_two_induce_neighborSet {V : Type*} {G : SimpleGraph V} {t : ℕ}
    (hfree : (bookCycleGraph t).Free G) (v : V) :
    (SimpleGraph.spiderGraph (fun _ : Fin t ↦ 2)).Free (G.induce (G.neighborSet v)) := by
  rintro ⟨c⟩
  let u : V := (c none).1
  let x : Fin t → V := fun k ↦ (c (some ⟨k, 0⟩)).1
  let y : Fin t → V := fun k ↦ (c (some ⟨k, 1⟩)).1
  have huv : G.Adj u v := ((c none).2).symm
  have hx_inj : Function.Injective x := fun j k hjk ↦ by
    have hc := c.injective (Subtype.ext hjk)
    exact congrArg Sigma.fst (Option.some.inj hc)
  have hy_inj : Function.Injective y := fun j k hjk ↦ by
    have hc := c.injective (Subtype.ext hjk)
    exact congrArg Sigma.fst (Option.some.inj hc)
  have hux : ∀ k, u ≠ x k := fun k h ↦ by nomatch c.injective (Subtype.ext h)
  have hvx : ∀ k, v ≠ x k := fun k ↦ G.ne_of_adj (c (some ⟨k, 0⟩)).2
  have huy : ∀ k, u ≠ y k := fun k h ↦ by nomatch c.injective (Subtype.ext h)
  have hvy : ∀ k, v ≠ y k := fun k ↦ G.ne_of_adj (c (some ⟨k, 1⟩)).2
  have hxy : ∀ j k, x j ≠ y k := fun j k h ↦ by
    have hc := Option.some.inj (c.injective (Subtype.ext h))
    have h01 : (0 : Fin 2) = 1 := eq_of_heq (Sigma.ext_iff.mp hc).2
    exact absurd h01 (by decide)
  have hadj_ux : ∀ k, G.Adj u (x k) := fun k ↦
    c.toHom.map_adj (SimpleGraph.spiderGraph_adj_none_some _ ⟨k, 0⟩ |>.mpr rfl)
  have hadj_xy : ∀ k, G.Adj (x k) (y k) := fun k ↦
    c.toHom.map_adj
      (SimpleGraph.spiderGraph_adj_some_some _ ⟨k, 0⟩ ⟨k, 1⟩ |>.mpr ⟨rfl, Or.inl rfl⟩)
  have hadj_yv : ∀ k, G.Adj (y k) v := fun k ↦ ((c (some ⟨k, 1⟩)).2).symm
  exact hfree ⟨copyBookCycleGraph u v x y huv hx_inj hy_inj hux hvx huy hvy hxy
    hadj_ux hadj_xy hadj_yv⟩

/-- Consequence of Claim 2.2 and the spider Turán bound: for every vertex $v$ of a $B_t$-free
graph $G$, $e(G[N(v)]) \le t \, d(v)$. -/
theorem card_edgeFinset_induce_neighborSet_le {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {t : ℕ}
    (hfree : (bookCycleGraph t).Free G) (v : V) :
    #(G.induce (G.neighborSet v)).edgeFinset ≤ t * G.degree v := by
  classical
  have hsp := SimpleGraph.card_edgeFinset_le_mul_card_of_free_spiderGraph_two
    (G.induce (G.neighborSet v)) t (free_spiderGraph_two_induce_neighborSet hfree v)
  rwa [SimpleGraph.card_neighborSet_eq_degree] at hsp

end SpiderNeighborhood

/-! ### Claims 2.3–2.5: Auxiliary Neighborhood Hypergraph Degree Bounds -/

section HypergraphClaims

/-- Shared Hall-matching $B_t$ constructor: if $W \subseteq V \setminus N[v]$ has size $t$, all
vertices of $W$ are adjacent to $u \in N(v)$, and the family $w \mapsto (N(v) \cap N(w)) \setminus
\{u\}$ satisfies Hall's condition on $W$, then $G$ contains a copy of $B_t$ on root edge $uv$. -/
private lemma not_free_of_outside_hall {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {t : ℕ} {v u : V}
    (hu : u ∈ G.neighborFinset v) {W : Finset V} (hW_card : #W = t)
    (hW_out : ∀ w ∈ W, w ∈ Finset.univ \ insert v (G.neighborFinset v))
    (hW_u : ∀ w ∈ W, u ∈ G.neighborFinset w)
    (hhall : ∀ s : Finset W,
      #s ≤ #(s.biUnion fun w ↦ (G.neighborFinset v ∩ G.neighborFinset w.1).erase u)) :
    ¬ (bookCycleGraph t).Free G := by
  obtain ⟨g, hg_inj, hg_mem⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective'
    (fun w : W ↦ (G.neighborFinset v ∩ G.neighborFinset w.1).erase u)).mp hhall
  let e : Fin t ≃ W := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hW_card])).symm
  let w : Fin t → V := fun k ↦ (e k).1
  let x : Fin t → V := fun k ↦ g (e k)
  have hw_inj : Function.Injective w := Subtype.val_injective.comp e.injective
  have hx_inj : Function.Injective x := hg_inj.comp e.injective
  have huv : G.Adj u v := ((G.mem_neighborFinset v u).mp hu).symm
  have hwu_adj : ∀ k, G.Adj u (w k) := fun k ↦
    ((G.mem_neighborFinset (w k) u).mp (hW_u (w k) (e k).2)).symm
  have hxk_props : ∀ k, x k ≠ u ∧ G.Adj v (x k) ∧ G.Adj (w k) (x k) := fun k ↦ by
    have hm := hg_mem (e k)
    obtain ⟨hne, hinter⟩ := Finset.mem_erase.mp hm
    obtain ⟨hmv, hmw⟩ := Finset.mem_inter.mp hinter
    exact ⟨hne, (G.mem_neighborFinset v (x k)).mp hmv, (G.mem_neighborFinset (w k) (x k)).mp hmw⟩
  have huw : ∀ k, u ≠ w k := fun k ↦ (hwu_adj k).ne
  have hvw : ∀ k, v ≠ w k := fun k heq ↦ by
    have hout := (Finset.mem_sdiff.mp (hW_out (w k) (e k).2)).2
    exact hout (heq ▸ Finset.mem_insert_self v _)
  have hux : ∀ k, u ≠ x k := fun k ↦ (hxk_props k).1.symm
  have hvx : ∀ k, v ≠ x k := fun k ↦ (hxk_props k).2.1.ne
  have hwx : ∀ j k, w j ≠ x k := fun j k heq ↦ by
    have hout := (Finset.mem_sdiff.mp (hW_out (w j) (e j).2)).2
    have hxv : x k ∈ G.neighborFinset v := (G.mem_neighborFinset v (x k)).mpr (hxk_props k).2.1
    exact hout (heq ▸ Finset.mem_insert_of_mem hxv)
  intro hfree
  exact hfree ⟨copyBookCycleGraph u v w x huv hw_inj hx_inj huw hvw hux hvx hwx
    hwu_adj (fun k ↦ (hxk_props k).2.2) (fun k ↦ (hxk_props k).2.1.symm)⟩

/-- **Claim 2.3 (`cla: 212`)**: For $t \ge 1$ and $u \in N(v)$, at most $t - 1$ vertices
$w \in V \setminus N[v]$ adjacent to $u$ satisfy $|N(v) \cap N(w)| \ge t + 1$. -/
theorem card_outside_large_inter_le {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {t : ℕ} (ht : 1 ≤ t)
    (hfree : (bookCycleGraph t).Free G) (v : V) {u : V} (hu : u ∈ G.neighborFinset v) :
    #{w ∈ Finset.univ \ insert v (G.neighborFinset v) |
      t + 1 ≤ #(G.neighborFinset v ∩ G.neighborFinset w) ∧ u ∈ G.neighborFinset w} ≤ t - 1 := by
  by_contra hlt
  push Not at hlt
  have hge : t ≤ #{w ∈ Finset.univ \ insert v (G.neighborFinset v) |
      t + 1 ≤ #(G.neighborFinset v ∩ G.neighborFinset w) ∧ u ∈ G.neighborFinset w} := by omega
  obtain ⟨W, hW_sub, hW_card⟩ := Finset.exists_subset_card_eq hge
  have hW_mem : ∀ w ∈ W, w ∈ Finset.univ \ insert v (G.neighborFinset v) ∧
      t + 1 ≤ #(G.neighborFinset v ∩ G.neighborFinset w) ∧ u ∈ G.neighborFinset w :=
    fun w hw ↦ by simpa only [Finset.mem_filter] using hW_sub hw
  refine not_free_of_outside_hall hu hW_card (fun w hw ↦ (hW_mem w hw).1)
    (fun w hw ↦ (hW_mem w hw).2.2) (fun s ↦ ?_) hfree
  rcases s.eq_empty_or_nonempty with rfl | ⟨w₀, hw₀⟩
  · simp
  · have hle_t : #s ≤ t := by
      calc #s ≤ Fintype.card W := Finset.card_le_univ s
        _ = t := by rw [Fintype.card_coe, hW_card]
    have hu_in : u ∈ G.neighborFinset v ∩ G.neighborFinset w₀.1 :=
      Finset.mem_inter.mpr ⟨hu, (hW_mem w₀.1 w₀.2).2.2⟩
    have hcard_f : t ≤ #((G.neighborFinset v ∩ G.neighborFinset w₀.1).erase u) := by
      rw [Finset.card_erase_of_mem hu_in]
      have := (hW_mem w₀.1 w₀.2).2.1
      omega
    have hsub_u : (G.neighborFinset v ∩ G.neighborFinset w₀.1).erase u ⊆
        s.biUnion fun w ↦ (G.neighborFinset v ∩ G.neighborFinset w.1).erase u :=
      fun x hx ↦ Finset.mem_biUnion.mpr ⟨w₀, hw₀, hx⟩
    exact hle_t.trans (hcard_f.trans (Finset.card_le_card hsub_u))

/-- Shared helper for Claims 2.4 and 2.5: if $W \subseteq V \setminus N[v]$ has size $t$, all
$w \in W$ have $|N(v) \cap N(w)| = t$ and $u_1 \in N(w)$, and $W$ contains both a witness with
trace equal to $S$ and a witness with trace distinct from $S$, then $G$ contains $B_t$. -/
private lemma not_free_of_mixed_exact_inter {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {t : ℕ} {v u₁ : V}
    {S : Finset V} (hS_sub : S ⊆ G.neighborFinset v) (hS_card : #S = t) (hu₁S : u₁ ∈ S)
    {W : Finset V} (hW_card : #W = t)
    (hW_props : ∀ w ∈ W, w ∈ Finset.univ \ insert v (G.neighborFinset v) ∧
      #(G.neighborFinset v ∩ G.neighborFinset w) = t ∧ u₁ ∈ G.neighborFinset w)
    (hw₁ : ∃ w₁ ∈ W, G.neighborFinset v ∩ G.neighborFinset w₁ = S)
    (hw₂ : ∃ w₂ ∈ W, G.neighborFinset v ∩ G.neighborFinset w₂ ≠ S) :
    ¬ (bookCycleGraph t).Free G := by
  have hu₁v : u₁ ∈ G.neighborFinset v := hS_sub hu₁S
  refine not_free_of_outside_hall hu₁v hW_card (fun w hw ↦ (hW_props w hw).1)
    (fun w hw ↦ (hW_props w hw).2.2) (fun s ↦ ?_)
  have hs_le : #s ≤ t := by
    calc #s ≤ Fintype.card W := Finset.card_le_univ s
      _ = t := by rw [Fintype.card_coe, hW_card]
  rcases eq_or_lt_of_le hs_le with hs_eq | hs_lt
  · have hs_univ : s = Finset.univ :=
      Finset.eq_univ_of_card s (by rw [Fintype.card_coe, hW_card, hs_eq])
    subst hs_univ
    obtain ⟨w₁, hw₁W, hw₁_eq⟩ := hw₁
    obtain ⟨w₂, hw₂W, hw₂_ne⟩ := hw₂
    let T₂ := G.neighborFinset v ∩ G.neighborFinset w₂
    have hnot_sub : ¬ T₂ ⊆ S := fun hsub ↦ hw₂_ne
      (Finset.eq_of_subset_of_card_le hsub (by rw [hS_card, (hW_props w₂ hw₂W).2.1]))
    obtain ⟨x', hx'T₂, hx'nS⟩ := Finset.not_subset.mp hnot_sub
    have hx'ne : x' ≠ u₁ := fun heq ↦ hx'nS (heq ▸ hu₁S)
    have hx'_mem : x' ∈ (Finset.univ : Finset W).biUnion
        (fun w ↦ (G.neighborFinset v ∩ G.neighborFinset w.1).erase u₁) :=
      Finset.mem_biUnion.mpr ⟨⟨w₂, hw₂W⟩, Finset.mem_univ _, Finset.mem_erase.mpr ⟨hx'ne, hx'T₂⟩⟩
    have hSerase_sub : S.erase u₁ ⊆ (Finset.univ : Finset W).biUnion
        (fun w ↦ (G.neighborFinset v ∩ G.neighborFinset w.1).erase u₁) := by
      rw [← hw₁_eq]
      exact fun x hx ↦ Finset.mem_biUnion.mpr ⟨⟨w₁, hw₁W⟩, Finset.mem_univ _, hx⟩
    have hins_sub : insert x' (S.erase u₁) ⊆ (Finset.univ : Finset W).biUnion
        (fun w ↦ (G.neighborFinset v ∩ G.neighborFinset w.1).erase u₁) :=
      Finset.insert_subset hx'_mem hSerase_sub
    have hx'_not_erase : x' ∉ S.erase u₁ := fun hm ↦ hx'nS (Finset.mem_of_mem_erase hm)
    have hcard_ins : #(insert x' (S.erase u₁)) = t := by
      have ht : 1 ≤ t := hS_card ▸ Finset.card_pos.mpr ⟨u₁, hu₁S⟩
      rw [Finset.card_insert_of_notMem hx'_not_erase, Finset.card_erase_of_mem hu₁S, hS_card]
      omega
    rw [hs_eq, ← hcard_ins]
    exact Finset.card_le_card hins_sub
  · rcases s.eq_empty_or_nonempty with rfl | ⟨w₀, hw₀⟩
    · simp
    · have hu₁_in : u₁ ∈ G.neighborFinset v ∩ G.neighborFinset w₀.1 :=
        Finset.mem_inter.mpr ⟨hu₁v, (hW_props w₀.1 w₀.2).2.2⟩
      have hcard_f : #((G.neighborFinset v ∩ G.neighborFinset w₀.1).erase u₁) = t - 1 := by
        rw [Finset.card_erase_of_mem hu₁_in, (hW_props w₀.1 w₀.2).2.1]
      have hs_le' : #s ≤ t - 1 := by omega
      have hsub_u₁ : (G.neighborFinset v ∩ G.neighborFinset w₀.1).erase u₁ ⊆
          s.biUnion fun w ↦ (G.neighborFinset v ∩ G.neighborFinset w.1).erase u₁ :=
        fun x hx ↦ Finset.mem_biUnion.mpr ⟨w₀, hw₀, hx⟩
      exact (hs_le'.trans_eq hcard_f.symm).trans (Finset.card_le_card hsub_u₁)

/-- **Claim 2.4 (`cla: 213`)**: If a $t$-subset $S \subseteq N(v)$ occurs as $N(v) \cap N(w)$ for
at least $t$ vertices $w \in V \setminus N[v]$, then every $w' \in V \setminus N[v]$ with
$|N(v) \cap N(w')| = t$ that is adjacent to some $u_1 \in S$ also satisfies
$N(v) \cap N(w') = S$. -/
theorem eq_of_many_exact_inter {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {t : ℕ} (ht : 1 ≤ t)
    (hfree : (bookCycleGraph t).Free G) (v : V) {S : Finset V}
    (hS_sub : S ⊆ G.neighborFinset v) (hS_card : #S = t)
    (hmany : t ≤ #{w ∈ Finset.univ \ insert v (G.neighborFinset v) |
      G.neighborFinset v ∩ G.neighborFinset w = S})
    {u₁ : V} (hu₁S : u₁ ∈ S) {w' : V}
    (hw'_out : w' ∈ Finset.univ \ insert v (G.neighborFinset v))
    (hw'_card : #(G.neighborFinset v ∩ G.neighborFinset w') = t)
    (hw'_u₁ : u₁ ∈ G.neighborFinset w') :
    G.neighborFinset v ∩ G.neighborFinset w' = S := by
  rcases eq_or_lt_of_le ht with rfl | ht2
  · obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp hS_card
    obtain rfl := Finset.mem_singleton.mp hu₁S
    have hu₁_in : u₁ ∈ G.neighborFinset v ∩ G.neighborFinset w' :=
      Finset.mem_inter.mpr ⟨hS_sub (Finset.mem_singleton_self u₁), hw'_u₁⟩
    obtain ⟨b, hb⟩ := Finset.card_eq_one.mp hw'_card
    rw [hb] at hu₁_in ⊢
    rw [Finset.mem_singleton.mp hu₁_in]
  · by_contra hne
    let M := {w ∈ Finset.univ \ insert v (G.neighborFinset v) |
      G.neighborFinset v ∩ G.neighborFinset w = S}
    obtain ⟨M₀, hM₀_sub, hM₀_card⟩ := Finset.exists_subset_card_eq (s := M) (n := t - 1)
      (by dsimp [M]; omega)
    have hw'_not_M₀ : w' ∉ M₀ := fun hm ↦ hne (Finset.mem_filter.mp (hM₀_sub hm)).2
    let W := insert w' M₀
    have hW_card : #W = t := by
      rw [Finset.card_insert_of_notMem hw'_not_M₀, hM₀_card]
      omega
    obtain ⟨w₁, hw₁M₀⟩ := Finset.card_pos.mp (by omega : 0 < #M₀)
    have hw₁M := Finset.mem_filter.mp (hM₀_sub hw₁M₀)
    refine not_free_of_mixed_exact_inter hS_sub hS_card hu₁S hW_card (fun w hw ↦ ?_)
      ⟨w₁, Finset.mem_insert_of_mem hw₁M₀, hw₁M.2⟩ ⟨w', Finset.mem_insert_self _ _, hne⟩ hfree
    rcases Finset.mem_insert.mp hw with rfl | hwM₀
    · exact ⟨hw'_out, hw'_card, hw'_u₁⟩
    · have hm := Finset.mem_filter.mp (hM₀_sub hwM₀)
      refine ⟨hm.1, by rw [hm.2, hS_card], ?_⟩
      have hu₁_inter : u₁ ∈ G.neighborFinset v ∩ G.neighborFinset w := hm.2.symm ▸ hu₁S
      exact (Finset.mem_inter.mp hu₁_inter).2

/-- **Claim 2.5 (`cla: 214`)**: If $S \subseteq N(v)$ has size $t$ and occurs as
$N(v) \cap N(w)$ for between $1$ and $t - 1$ vertices $w \in V \setminus N[v]$, then every
$u_1 \in S$ belongs to at most $t - 1$ hyperedges of size $t + 1$ in $\mathcal{H}_v$. -/
theorem card_exact_inter_le_of_few {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {t : ℕ} (ht : 1 ≤ t)
    (hfree : (bookCycleGraph t).Free G) (v : V) {S : Finset V}
    (hS_sub : S ⊆ G.neighborFinset v) (hS_card : #S = t)
    (hpos : 1 ≤ #{w ∈ Finset.univ \ insert v (G.neighborFinset v) |
      G.neighborFinset v ∩ G.neighborFinset w = S})
    (hfew : #{w ∈ Finset.univ \ insert v (G.neighborFinset v) |
      G.neighborFinset v ∩ G.neighborFinset w = S} ≤ t - 1)
    {u₁ : V} (hu₁S : u₁ ∈ S) :
    #{w ∈ Finset.univ \ insert v (G.neighborFinset v) |
      #(G.neighborFinset v ∩ G.neighborFinset w) = t ∧ u₁ ∈ G.neighborFinset w} ≤ t - 1 := by
  by_contra hlt
  push Not at hlt
  let M := {w ∈ Finset.univ \ insert v (G.neighborFinset v) |
    G.neighborFinset v ∩ G.neighborFinset w = S}
  let A := {w ∈ Finset.univ \ insert v (G.neighborFinset v) |
    #(G.neighborFinset v ∩ G.neighborFinset w) = t ∧ u₁ ∈ G.neighborFinset w}
  have hMA : M ⊆ A := fun w hw ↦ by
    obtain ⟨hout, heq⟩ := Finset.mem_filter.mp hw
    have hu₁_in : u₁ ∈ G.neighborFinset v ∩ G.neighborFinset w := heq.symm ▸ hu₁S
    exact Finset.mem_filter.mpr ⟨hout, by rw [heq, hS_card], (Finset.mem_inter.mp hu₁_in).2⟩
  have hA_ge : t ≤ #A := by dsimp [A]; omega
  have ht2 : 2 ≤ t := by omega
  obtain ⟨w₁, hw₁M⟩ := Finset.card_pos.mp hpos
  have hw₁A : w₁ ∈ A := hMA hw₁M
  have hsdiff_pos : 0 < #(A \ M) := by
    rw [Finset.card_sdiff_of_subset hMA]
    have : #M ≤ t - 1 := hfew
    omega
  obtain ⟨w₂, hw₂_sdiff⟩ := Finset.card_pos.mp hsdiff_pos
  obtain ⟨hw₂A, hw₂nM⟩ := Finset.mem_sdiff.mp hw₂_sdiff
  have hw₁₂_ne : w₁ ≠ w₂ := fun heq ↦ hw₂nM (heq ▸ hw₁M)
  have hpair_sub : ({w₁, w₂} : Finset V) ⊆ A :=
    Finset.insert_subset hw₁A (Finset.singleton_subset_iff.mpr hw₂A)
  have hrem_ge : t - 2 ≤ #(A \ {w₁, w₂}) := by
    rw [Finset.card_sdiff_of_subset hpair_sub, Finset.card_pair hw₁₂_ne]
    omega
  obtain ⟨R, hR_sub, hR_card⟩ := Finset.exists_subset_card_eq hrem_ge
  let W := insert w₁ (insert w₂ R)
  have hw₁nR : w₁ ∉ R := fun hm ↦
    (Finset.mem_sdiff.mp (hR_sub hm)).2 (Finset.mem_insert_self _ _)
  have hw₂nR : w₂ ∉ R := fun hm ↦
    (Finset.mem_sdiff.mp (hR_sub hm)).2 (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  have hW_card : #W = t := by
    dsimp [W]
    rw [Finset.card_insert_of_notMem (by simp [hw₁₂_ne, hw₁nR]),
      Finset.card_insert_of_notMem hw₂nR, hR_card]
    omega
  have hW_sub : W ⊆ A := Finset.insert_subset hw₁A
    (Finset.insert_subset hw₂A (hR_sub.trans sdiff_subset))
  have hw₂_ne : G.neighborFinset v ∩ G.neighborFinset w₂ ≠ S := fun heq ↦
    hw₂nM (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hw₂A).1, heq⟩)
  exact not_free_of_mixed_exact_inter hS_sub hS_card hu₁S hW_card
    (fun w hw ↦ by
      have hm := Finset.mem_filter.mp (hW_sub hw)
      exact ⟨hm.1, hm.2.1, hm.2.2⟩)
    ⟨w₁, Finset.mem_insert_self _ _, (Finset.mem_filter.mp hw₁M).2⟩
    ⟨w₂, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _), hw₂_ne⟩ hfree

end HypergraphClaims

/-! ### Lemma 2.1: General Codegree Lower Bound -/

section CodegreeLowerBound

/-- Exact neighborhood degree-sum decomposition (`eq: sum of dv`):
$\sum_{u \in N(v)} d(u) = d(v) + 2 e(G[N(v)]) + \sum_{w \in V \setminus N[v]} |N(v) \cap N(w)|$. -/
private lemma sum_degree_neighborFinset_eq {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    ∑ u ∈ G.neighborFinset v, G.degree u =
      G.degree v + 2 * #(G.induce (G.neighborSet v)).edgeFinset +
        ∑ w ∈ Finset.univ \ insert v (G.neighborFinset v),
          #(G.neighborFinset v ∩ G.neighborFinset w) := by
  let Out := Finset.univ \ insert v (G.neighborFinset v)
  have hsplit_u : ∀ u ∈ G.neighborFinset v,
      G.degree u = 1 + #(G.neighborFinset u ∩ G.neighborFinset v) +
        #(G.neighborFinset u ∩ Out) := by
    intro u huv
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    have hvu : v ∈ G.neighborFinset u :=
      (G.mem_neighborFinset u v).mpr ((G.mem_neighborFinset v u).mp huv).symm
    have hpart : G.neighborFinset u =
        insert v (G.neighborFinset u ∩ G.neighborFinset v) ∪ (G.neighborFinset u ∩ Out) := by
      ext z
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_inter, Out, Finset.mem_sdiff,
        Finset.mem_univ, true_and]
      constructor
      · intro hzu
        by_cases hzv : z = v
        · exact Or.inl (Or.inl hzv)
        · by_cases hzn : z ∈ G.neighborFinset v
          · exact Or.inl (Or.inr ⟨hzu, hzn⟩)
          · exact Or.inr ⟨hzu, fun h ↦ by rcases h with rfl | h <;> contradiction⟩
      · rintro ((rfl | ⟨hzu, _⟩) | ⟨hzu, _⟩)
        · exact hvu
        · exact hzu
        · exact hzu
    have hdisj1 : Disjoint (insert v (G.neighborFinset u ∩ G.neighborFinset v))
        (G.neighborFinset u ∩ Out) := by
      rw [Finset.disjoint_left]
      intro z hz1 hz2
      have hz_not := (Finset.mem_sdiff.mp (Finset.mem_inter.mp hz2).2).2
      rcases Finset.mem_insert.mp hz1 with rfl | hzi
      · exact hz_not (Finset.mem_insert_self _ _)
      · exact hz_not (Finset.mem_insert_of_mem (Finset.mem_inter.mp hzi).2)
    have hv_not : v ∉ G.neighborFinset u ∩ G.neighborFinset v := fun hm ↦
      G.loopless.irrefl v ((G.mem_neighborFinset v v).mp (Finset.mem_inter.mp hm).2)
    conv_lhs => rw [hpart]
    rw [Finset.card_union_of_disjoint hdisj1, Finset.card_insert_of_notMem hv_not]
    omega
  rw [Finset.sum_congr rfl hsplit_u, Finset.sum_add_distrib, Finset.sum_add_distrib,
    Finset.sum_const, smul_eq_mul, mul_one, SimpleGraph.card_neighborFinset_eq_degree]
  have hs1 : ∑ u ∈ G.neighborFinset v, #(G.neighborFinset u ∩ G.neighborFinset v) =
      2 * #(G.induce (G.neighborSet v)).edgeFinset := by
    rw [← SimpleGraph.sum_degrees_eq_twice_card_edges (G.induce (G.neighborSet v))]
    refine Finset.sum_bij (fun u hu ↦ ⟨u, (G.mem_neighborFinset v u).mp hu⟩)
      (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ Subtype.ext_iff.mp h)
      (fun ⟨u, hu⟩ _ ↦ ⟨u, (G.mem_neighborFinset v u).mpr hu, rfl⟩) (fun u hu ↦ ?_)
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    refine Finset.card_bij
      (fun z hz ↦ ⟨z, (G.mem_neighborFinset v z).mp (Finset.mem_inter.mp hz).2⟩)
      (fun z hz ↦ ?_) (fun _ _ _ _ h ↦ Subtype.ext_iff.mp h) (fun ⟨z, hz⟩ hzu ↦ ?_)
    · rw [SimpleGraph.mem_neighborFinset]
      exact (G.mem_neighborFinset u z).mp (Finset.mem_inter.mp hz).1
    · refine ⟨z, Finset.mem_inter.mpr ⟨?_, (G.mem_neighborFinset v z).mpr hz⟩, rfl⟩
      have hadj : (G.induce (G.neighborSet v)).Adj ⟨u, (G.mem_neighborFinset v u).mp hu⟩ ⟨z, hz⟩ :=
        ((G.induce (G.neighborSet v)).mem_neighborFinset _ _).mp hzu
      exact (G.mem_neighborFinset u z).mpr hadj
  have hs2 : ∑ u ∈ G.neighborFinset v, #(G.neighborFinset u ∩ Out) =
      ∑ w ∈ Out, #(G.neighborFinset v ∩ G.neighborFinset w) := by
    have hl : ∀ u ∈ G.neighborFinset v, #(G.neighborFinset u ∩ Out) =
        ∑ w ∈ Out, if G.Adj u w then 1 else 0 := fun u _ ↦ by
      rw [← Finset.card_filter]
      congr 1; ext w
      simp [Finset.mem_inter, SimpleGraph.mem_neighborFinset, and_comm]
    rw [Finset.sum_congr rfl hl, Finset.sum_comm]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    rw [← Finset.card_filter]
    congr 1; ext u
    simp [Finset.mem_inter, SimpleGraph.mem_neighborFinset, G.adj_comm u w]
  rw [hs1, hs2]

/-- Unified hypergraph sum bound over any subset $U \subseteq V \setminus N[v]$: combines
Claims 2.3 and 2.5 with fiber counting on high-multiplicity $t$-traces. -/
private lemma sum_trace_card_le_of_subset_outside {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {t : ℕ} (ht : 1 ≤ t)
    (hfree : (bookCycleGraph t).Free G) (v : V) (U : Finset V)
    (hU : U ⊆ Finset.univ \ insert v (G.neighborFinset v)) :
    ∑ w ∈ U, #(G.neighborFinset v ∩ G.neighborFinset w) ≤
      2 * (t - 1) * G.degree v + (t - 1) * #U +
        ∑ S ∈ (G.neighborFinset v).powersetCard t with IsGoodSet G S, (codegree G S - 1) := by
  let Out := Finset.univ \ insert v (G.neighborFinset v)
  let tr : V → Finset V := fun w ↦ G.neighborFinset v ∩ G.neighborFinset w
  let mult : Finset V → ℕ := fun S ↦ #{w' ∈ Out | tr w' = S}
  let U₃ := {w ∈ U | t + 1 ≤ #(tr w)}
  let U₂a := {w ∈ U | #(tr w) = t ∧ mult (tr w) ≤ t - 1}
  let U₂b := {w ∈ U | #(tr w) = t ∧ t ≤ mult (tr w)}
  let U₁ := {w ∈ U | #(tr w) ≤ t - 1}
  have hsum_inter_swap (A : Finset V) :
      ∑ w ∈ A, #(tr w) = ∑ u ∈ G.neighborFinset v, #{w ∈ A | u ∈ G.neighborFinset w} := by
    have h1 : ∀ w ∈ A, #(tr w) =
        ∑ u ∈ G.neighborFinset v, if u ∈ G.neighborFinset w then 1 else 0 := fun w _ ↦ by
      rw [← Finset.card_filter]
      rfl
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [← Finset.card_filter]
  have hU₃_le : ∑ w ∈ U₃, #(tr w) ≤ (t - 1) * G.degree v := by
    rw [hsum_inter_swap U₃, ← SimpleGraph.card_neighborFinset_eq_degree, mul_comm,
      ← smul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum fun u hu ↦ ?_
    have hsub : {w ∈ U₃ | u ∈ G.neighborFinset w} ⊆
        {w ∈ Out | t + 1 ≤ #(tr w) ∧ u ∈ G.neighborFinset w} := fun w hw ↦ by
      obtain ⟨hwU₃, hwu⟩ := Finset.mem_filter.mp hw
      obtain ⟨hwU, hcard⟩ := Finset.mem_filter.mp hwU₃
      exact Finset.mem_filter.mpr ⟨hU hwU, hcard, hwu⟩
    exact (Finset.card_le_card hsub).trans (card_outside_large_inter_le ht hfree v hu)
  have hU₂a_le : ∑ w ∈ U₂a, #(tr w) ≤ (t - 1) * G.degree v := by
    rw [hsum_inter_swap U₂a, ← SimpleGraph.card_neighborFinset_eq_degree, mul_comm,
      ← smul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum fun u _ ↦ ?_
    rcases ({w ∈ U₂a | u ∈ G.neighborFinset w}).eq_empty_or_nonempty with hemp | ⟨w₀, hw₀⟩
    · rw [hemp]; simp
    · obtain ⟨hw₀U₂a, hw₀u⟩ := Finset.mem_filter.mp hw₀
      obtain ⟨hw₀U, hw₀_card, hw₀_few⟩ := Finset.mem_filter.mp hw₀U₂a
      have hS₀_sub : tr w₀ ⊆ G.neighborFinset v := Finset.inter_subset_left
      have hu_S₀ : u ∈ tr w₀ := Finset.mem_inter.mpr ⟨‹u ∈ G.neighborFinset v›, hw₀u⟩
      have hpos : 1 ≤ mult (tr w₀) := Finset.card_pos.mpr
        ⟨w₀, Finset.mem_filter.mpr ⟨hU hw₀U, rfl⟩⟩
      have hsub : {w ∈ U₂a | u ∈ G.neighborFinset w} ⊆
          {w ∈ Out | #(tr w) = t ∧ u ∈ G.neighborFinset w} := fun w hw ↦ by
        obtain ⟨hwU₂a, hwu⟩ := Finset.mem_filter.mp hw
        obtain ⟨hwU, hw_card, _⟩ := Finset.mem_filter.mp hwU₂a
        exact Finset.mem_filter.mpr ⟨hU hwU, hw_card, hwu⟩
      exact (Finset.card_le_card hsub).trans
        (card_exact_inter_le_of_few ht hfree v hS₀_sub hw₀_card hpos hw₀_few hu_S₀)
  have hU₁_le : ∑ w ∈ U₁, #(tr w) ≤ (t - 1) * #U₁ := by
    calc ∑ w ∈ U₁, #(tr w) ≤ ∑ _w ∈ U₁, (t - 1) :=
          Finset.sum_le_sum fun w hw ↦ (Finset.mem_filter.mp hw).2
      _ = (t - 1) * #U₁ := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  have hU₂b_eq : ∑ w ∈ U₂b, #(tr w) = (t - 1) * #U₂b + #U₂b := by
    have hcon : ∀ w ∈ U₂b, #(tr w) = t := fun w hw ↦ (Finset.mem_filter.mp hw).2.1
    rw [Finset.sum_congr rfl hcon, Finset.sum_const, smul_eq_mul]
    have ht_eq : t = (t - 1) + 1 := by omega
    conv_lhs => rw [ht_eq]
    ring
  let GoodNv := {S ∈ (G.neighborFinset v).powersetCard t | IsGoodSet G S}
  have hU₂b_fib : #U₂b ≤ ∑ S ∈ GoodNv, (codegree G S - 1) := by
    have hmaps : ∀ w ∈ U₂b, tr w ∈ GoodNv := fun w hw ↦ by
      obtain ⟨_, hw_card, hw_many⟩ := Finset.mem_filter.mp hw
      refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.inter_subset_left, hw_card⟩,
        ?_⟩
      rw [isGoodSet_iff, hw_card, codegree_def]
      have hv_cn : v ∈ commonNeighborsFinset G (tr w) := mem_commonNeighborsFinset.mpr
        fun u hu ↦ ((G.mem_neighborFinset v u).mp (Finset.mem_inter.mp hu).1).symm
      have hsub_cn : insert v {w' ∈ Out | tr w' = tr w} ⊆ commonNeighborsFinset G (tr w) :=
        Finset.insert_subset hv_cn fun w' hw' ↦ by
          have heq := (Finset.mem_filter.mp hw').2
          refine mem_commonNeighborsFinset.mpr fun u hu ↦ ?_
          have hu' : u ∈ tr w' := heq ▸ hu
          exact ((G.mem_neighborFinset w' u).mp (Finset.mem_inter.mp hu').2).symm
      have hv_not : v ∉ {w' ∈ Out | tr w' = tr w} := fun hm ↦
        (Finset.mem_sdiff.mp (Finset.mem_filter.mp hm).1).2 (Finset.mem_insert_self _ _)
      have hcard_ins := Finset.card_le_card hsub_cn
      rw [Finset.card_insert_of_notMem hv_not] at hcard_ins
      change t + 1 ≤ _
      dsimp [mult] at hw_many
      omega
    rw [Finset.card_eq_sum_card_fiberwise hmaps]
    refine Finset.sum_le_sum fun S hS ↦ ?_
    have hS_sub : S ⊆ G.neighborFinset v :=
      (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hS).1).1
    have hv_cn : v ∈ commonNeighborsFinset G S := mem_commonNeighborsFinset.mpr
      fun u hu ↦ ((G.mem_neighborFinset v u).mp (hS_sub hu)).symm
    have hfib_sub : {w ∈ U₂b | tr w = S} ⊆ (commonNeighborsFinset G S).erase v := fun w hw ↦ by
      obtain ⟨hwU₂b, hw_eq⟩ := Finset.mem_filter.mp hw
      have hwOut := hU (Finset.mem_filter.mp hwU₂b).1
      have hwv : w ≠ v := fun heq ↦
        (Finset.mem_sdiff.mp hwOut).2 (heq ▸ Finset.mem_insert_self _ _)
      refine Finset.mem_erase.mpr ⟨hwv, mem_commonNeighborsFinset.mpr fun u hu ↦ ?_⟩
      have hu' : u ∈ tr w := hw_eq.symm ▸ hu
      exact ((G.mem_neighborFinset w u).mp (Finset.mem_inter.mp hu').2).symm
    rw [codegree_def, ← Finset.card_erase_of_mem hv_cn]
    exact Finset.card_le_card hfib_sub
  have hU₁₂b_card : #U₁ + #U₂b ≤ #U := by
    have hdisj : Disjoint U₁ U₂b := Finset.disjoint_left.mpr fun w hw1 hw2 ↦ by
      have h1 := (Finset.mem_filter.mp hw1).2
      have h2 := (Finset.mem_filter.mp hw2).2.1
      omega
    rw [← Finset.card_union_of_disjoint hdisj]
    exact Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ _)
      (Finset.filter_subset _ _))
  have hpart_sum : ∑ w ∈ U, #(tr w) =
      ∑ w ∈ U₁, #(tr w) + ∑ w ∈ U₂a, #(tr w) + ∑ w ∈ U₂b, #(tr w) + ∑ w ∈ U₃, #(tr w) := by
    have hunion : U = ((U₁ ∪ U₂a) ∪ U₂b) ∪ U₃ := by
      ext w
      simp only [Finset.mem_union, Finset.mem_filter, U₁, U₂a, U₂b, U₃]
      constructor
      · intro hwU
        rcases lt_trichotomy #(tr w) t with hlt | heq | hgt
        · exact Or.inl (Or.inl (Or.inl ⟨hwU, by omega⟩))
        · by_cases hm : mult (tr w) ≤ t - 1
          · exact Or.inl (Or.inl (Or.inr ⟨hwU, heq, hm⟩))
          · exact Or.inl (Or.inr ⟨hwU, heq, by omega⟩)
        · exact Or.inr ⟨hwU, by omega⟩
      · rintro (((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h
    have hd12a : Disjoint U₁ U₂a := Finset.disjoint_left.mpr fun w h1 h2 ↦ by
      have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2.1; omega
    have hd12b : Disjoint (U₁ ∪ U₂a) U₂b := Finset.disjoint_left.mpr fun w h12 h2b ↦ by
      have hb := (Finset.mem_filter.mp h2b).2
      rcases Finset.mem_union.mp h12 with h1 | h2a
      · have := (Finset.mem_filter.mp h1).2; omega
      · have := (Finset.mem_filter.mp h2a).2.2; omega
    have hd3 : Disjoint ((U₁ ∪ U₂a) ∪ U₂b) U₃ := Finset.disjoint_left.mpr fun w h12 h3 ↦ by
      have hc3 := (Finset.mem_filter.mp h3).2
      rcases Finset.mem_union.mp h12 with (h12' | h2b)
      · rcases Finset.mem_union.mp h12' with h1 | h2a
        · have := (Finset.mem_filter.mp h1).2; omega
        · have := (Finset.mem_filter.mp h2a).2.1; omega
      · have := (Finset.mem_filter.mp h2b).2.1; omega
    conv_lhs => rw [hunion]
    rw [Finset.sum_union hd3, Finset.sum_union hd12b, Finset.sum_union hd12a]
  have hmul_le : (t - 1) * #U₁ + (t - 1) * #U₂b ≤ (t - 1) * #U := by
    rw [← mul_add]
    exact Nat.mul_le_mul_left _ hU₁₂b_card
  have htwo_deg : (t - 1) * G.degree v + (t - 1) * G.degree v = 2 * (t - 1) * G.degree v := by
    ring
  change ∑ w ∈ U, #(tr w) ≤ 2 * (t - 1) * G.degree v + (t - 1) * #U +
    ∑ S ∈ GoodNv, (codegree G S - 1)
  omega

/-- **Lemma 2.1 (`lem: lower bound of number of C4 for Bt`)**: For every $t \ge 1$ and every
$B_t$-free graph $G$ on $V$,
$\sum_{S \in \binom{V}{t}\text{ good}} d(S)(d(S) - 1) \ge
  \sum_{u \in V} d(u)^2 - 2(4t - 1)e(G) - (t - 1)|V|^2$. -/
theorem sum_codegree_mul_sub_one_ge {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {t : ℕ} (ht : 1 ≤ t)
    (hfree : (bookCycleGraph t).Free G) :
    (∑ u : V, (G.degree u : ℝ) ^ 2) -
        2 * (4 * (t : ℝ) - 1) * (#G.edgeFinset : ℝ) -
        ((t : ℝ) - 1) * (Fintype.card V : ℝ) ^ 2 ≤
      ∑ S ∈ (Finset.univ : Finset V).powersetCard t with IsGoodSet G S,
        (codegree G S : ℝ) * ((codegree G S : ℝ) - 1) := by
  classical
  have hper_v : ∀ v : V, ∑ u ∈ G.neighborFinset v, G.degree u ≤
      (4 * t - 1) * G.degree v + (t - 1) * Fintype.card V +
        ∑ S ∈ (G.neighborFinset v).powersetCard t with IsGoodSet G S, (codegree G S - 1) := by
    intro v
    have heq := sum_degree_neighborFinset_eq G v
    have hsp := card_edgeFinset_induce_neighborSet_le hfree v
    have htr := sum_trace_card_le_of_subset_outside ht hfree v
      (Finset.univ \ insert v (G.neighborFinset v)) subset_rfl
    have hcard_le : #(Finset.univ \ insert v (G.neighborFinset v)) ≤ Fintype.card V :=
      Finset.card_le_univ _
    have hmul_card : (t - 1) * #(Finset.univ \ insert v (G.neighborFinset v)) ≤
        (t - 1) * Fintype.card V := Nat.mul_le_mul_left _ hcard_le
    have hcoef : G.degree v + 2 * (t * G.degree v) + 2 * (t - 1) * G.degree v =
        (4 * t - 1) * G.degree v := by
      have ht' : 4 * t - 1 = 1 + 2 * t + 2 * (t - 1) := by omega
      rw [ht']
      ring
    omega
  have hsum_v := Finset.sum_le_sum (s := (Finset.univ : Finset V)) fun v _ ↦ hper_v v
  have hlhs : (∑ v : V, ∑ u ∈ G.neighborFinset v, G.degree u) = ∑ u : V, G.degree u ^ 2 := by
    have h1 : ∀ v : V, ∑ u ∈ G.neighborFinset v, G.degree u =
        ∑ u : V, if G.Adj v u then G.degree u else 0 := fun v ↦ by
      rw [← Finset.sum_filter]
      congr 1; ext u; simp [SimpleGraph.mem_neighborFinset]
    simp_rw [h1]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    simp_rw [G.adj_comm _ u]
    rw [← Finset.sum_filter]
    have h2 : (Finset.univ.filter fun v : V ↦ G.Adj u v) = G.neighborFinset u := by
      ext v; simp [SimpleGraph.mem_neighborFinset]
    rw [h2, Finset.sum_const, smul_eq_mul, SimpleGraph.card_neighborFinset_eq_degree, sq]
  have hrhs_deg : (∑ v : V, (4 * t - 1) * G.degree v) = 2 * (4 * t - 1) * #G.edgeFinset := by
    rw [← Finset.mul_sum, SimpleGraph.sum_degrees_eq_twice_card_edges]
    ring
  have hrhs_n : (∑ _v : V, (t - 1) * Fintype.card V) = (t - 1) * Fintype.card V ^ 2 := by
    rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
    ring
  have hrhs_good : (∑ v : V,
      ∑ S ∈ (G.neighborFinset v).powersetCard t with IsGoodSet G S, (codegree G S - 1)) =
      ∑ S ∈ (Finset.univ : Finset V).powersetCard t with IsGoodSet G S,
        codegree G S * (codegree G S - 1) := by
    have h1 : ∀ v : V,
        (∑ S ∈ (G.neighborFinset v).powersetCard t with IsGoodSet G S, (codegree G S - 1)) =
        ∑ S ∈ (Finset.univ : Finset V).powersetCard t with IsGoodSet G S,
          if v ∈ commonNeighborsFinset G S then codegree G S - 1 else 0 := fun v ↦ by
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext S
      simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and,
        mem_commonNeighborsFinset]
      refine ⟨fun ⟨⟨hsub, hc⟩, hg⟩ ↦ ⟨⟨hc, hg⟩, fun u hu ↦
          ((G.mem_neighborFinset v u).mp (hsub hu)).symm⟩,
        fun ⟨⟨hc, hg⟩, hadj⟩ ↦ ⟨⟨fun u hu ↦ (G.mem_neighborFinset v u).mpr (hadj u hu).symm,
          hc⟩, hg⟩⟩
    simp_rw [h1]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.sum_const,
      smul_eq_mul, codegree_def]
  rw [hlhs, Finset.sum_add_distrib, Finset.sum_add_distrib, hrhs_deg, hrhs_n, hrhs_good] at hsum_v
  have hreal : (∑ u : V, (G.degree u : ℝ) ^ 2) ≤
      2 * (4 * (t : ℝ) - 1) * (#G.edgeFinset : ℝ) +
        ((t : ℝ) - 1) * (Fintype.card V : ℝ) ^ 2 +
        ∑ S ∈ (Finset.univ : Finset V).powersetCard t with IsGoodSet G S,
          (codegree G S : ℝ) * ((codegree G S : ℝ) - 1) := by
    have hcast : ((∑ u : V, G.degree u ^ 2 : ℕ) : ℝ) ≤
        ((2 * (4 * t - 1) * #G.edgeFinset + (t - 1) * Fintype.card V ^ 2 +
          ∑ S ∈ (Finset.univ : Finset V).powersetCard t with IsGoodSet G S,
            codegree G S * (codegree G S - 1) : ℕ) : ℝ) := by exact_mod_cast hsum_v
    have h4t : ((4 * t - 1 : ℕ) : ℝ) = 4 * (t : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_mul]; norm_num
    have ht1 : ((t - 1 : ℕ) : ℝ) = (t : ℝ) - 1 := by
      rw [Nat.cast_sub ht, Nat.cast_one]
    have hterm : ∀ S ∈ {S ∈ (Finset.univ : Finset V).powersetCard t | IsGoodSet G S},
        (codegree G S : ℝ) * ((codegree G S - 1 : ℕ) : ℝ) =
          (codegree G S : ℝ) * ((codegree G S : ℝ) - 1) := fun S hS ↦ by
      have hgood : 1 ≤ codegree G S := by
        have hg := isGoodSet_iff.mp (Finset.mem_filter.mp hS).2
        omega
      rw [Nat.cast_sub hgood, Nat.cast_one]
    push_cast at hcast
    rw [h4t, ht1, Finset.sum_congr rfl hterm] at hcast
    linarith
  linarith

end CodegreeLowerBound

/-! ### Lemma 2.2: Bipartite Good $4$-Cycle Count and Lower Bound -/

section BipartiteGoodFourCycles

/-- Canonical 4-cycle subgraph built directly from disjoint 2-element vertex sets $P$ and $Q$
that are complete to one another in $G$. -/
private def bipCycleOfPairs {V : Type*} [DecidableEq V] (G : SimpleGraph V) {P Q : Finset V}
    (hadj : ∀ u ∈ P, ∀ w ∈ Q, G.Adj u w) : G.Subgraph where
  verts := (P ∪ Q : Finset V)
  Adj x y := (x ∈ P ∧ y ∈ Q) ∨ (y ∈ P ∧ x ∈ Q)
  adj_sub := by
    rintro x y (⟨hx, hy⟩ | ⟨hy, hx⟩)
    · exact hadj x hx y hy
    · exact (hadj y hy x hx).symm
  edge_vert := by
    rintro x y (⟨hx, _⟩ | ⟨_, hx⟩)
    · exact Finset.mem_coe.mpr (Finset.mem_union_left _ hx)
    · exact Finset.mem_coe.mpr (Finset.mem_union_right _ hx)
  symm := ⟨fun _ _ h ↦ h.symm⟩

private lemma bipCycleOfPairs_eq_fourCycleSubgraph {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} {u₁ u₂ w₁ w₂ : V}
    (hu₁w₁ : G.Adj u₁ w₁) (hu₁w₂ : G.Adj u₁ w₂)
    (hu₂w₁ : G.Adj u₂ w₁) (hu₂w₂ : G.Adj u₂ w₂)
    (hadj : ∀ u ∈ ({u₁, u₂} : Finset V), ∀ w ∈ ({w₁, w₂} : Finset V), G.Adj u w) :
    bipCycleOfPairs G hadj = fourCycleSubgraph G hu₁w₁ hu₁w₂ hu₂w₁ hu₂w₂ := by
  refine SimpleGraph.Subgraph.ext ?_ ?_
  · ext x
    simp [bipCycleOfPairs]
    tauto
  · ext x y
    simp [bipCycleOfPairs]

/-- Lower bound (`eq: sum of dv 2`, `main.tex:985`) on $N_X(C_4, G)$ in a $B_t$-free bipartite
graph via injectivity of good $C_4$ triples:
$\sum_{S \subseteq X,\, |S| = t,\, S\text{ good}} \binom{d(S)}{2} \binom{t}{2} \le
  N_X(C_4, G)$. -/
theorem sum_goodSet_choose_two_le_bipGoodFourCycleCount {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {X Y : Set V}
    [DecidablePred (· ∈ X)] {t : ℕ} (ht : 1 ≤ t)
    (hbip : G.IsBipartiteWith X Y) (hfree : (bookCycleGraph t).Free G) :
    ∑ S ∈ (Finset.univ.filter (· ∈ X)).powersetCard t with IsGoodSet G S,
        (codegree G S).choose 2 * t.choose 2 ≤
      bipGoodFourCycleCount G X t := by
  classical
  rcases eq_or_lt_of_le ht with rfl | ht2
  · simp
  · let Xf : Finset V := Finset.univ.filter (· ∈ X)
    let GoodX := {S ∈ Xf.powersetCard t | IsGoodSet G S}
    let Triples := GoodX.sigma fun S ↦
      S.powersetCard 2 ×ˢ (commonNeighborsFinset G S).powersetCard 2
    have hS_X : ∀ {S : Finset V}, S ∈ GoodX → ∀ u ∈ S, u ∈ X := fun hS u hu ↦ by
      have hsub := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hS).1).1
      exact (Finset.mem_filter.mp (hsub hu)).2
    have hCN_Y : ∀ {S : Finset V}, S ∈ GoodX → ∀ w ∈ commonNeighborsFinset G S, w ∈ Y :=
      fun {S} hS w hw ↦ by
        have hS_card := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hS).1).2
        obtain ⟨u₀, hu₀⟩ := Finset.card_pos.mp (by omega : 0 < #S)
        exact hbip.mem_of_mem_adj (hS_X hS u₀ hu₀) (mem_commonNeighborsFinset.mp hw u₀ hu₀)
    have hhadj : ∀ p : Σ _ : Finset V, Finset V × Finset V,
        ∀ u ∈ p.2.1, ∀ w ∈ p.2.2, p ∈ Triples → G.Adj u w := fun p u hu w hw hp ↦ by
      obtain ⟨_, hp2⟩ := Finset.mem_sigma.mp hp
      obtain ⟨hP, hQ⟩ := Finset.mem_product.mp hp2
      exact mem_commonNeighborsFinset.mp
        ((Finset.mem_powersetCard.mp hQ).1 hw) u ((Finset.mem_powersetCard.mp hP).1 hu)
    let φ : (Σ _ : Finset V, Finset V × Finset V) → G.Subgraph := fun p ↦
      if hp : p ∈ Triples then bipCycleOfPairs G (fun u hu w hw ↦ hhadj p u hu w hw hp) else ⊥
    have hφ_maps : Set.MapsTo φ (Triples : Set _) (bipGoodFourCycles G X t : Set _) := by
      rintro ⟨S, P, Q⟩ hp
      have hp' : ⟨S, P, Q⟩ ∈ Triples := Finset.mem_coe.mp hp
      rw [Finset.mem_coe]
      dsimp only [φ]
      simp only [hp', ↓reduceDIte]
      obtain ⟨hS, hp2⟩ := Finset.mem_sigma.mp hp'
      dsimp only at hS hp2
      obtain ⟨hP, hQ⟩ := Finset.mem_product.mp hp2
      dsimp only at hP hQ
      obtain ⟨hP_sub, hP_card⟩ := Finset.mem_powersetCard.mp hP
      obtain ⟨hQ_sub, hQ_card⟩ := Finset.mem_powersetCard.mp hQ
      obtain ⟨u₁, u₂, hu, rfl⟩ := Finset.card_eq_two.mp hP_card
      obtain ⟨w₁, w₂, hw, rfl⟩ := Finset.card_eq_two.mp hQ_card
      have ha : ∀ u ∈ ({u₁, u₂} : Finset V), ∀ w ∈ ({w₁, w₂} : Finset V), G.Adj u w :=
        fun u hu' w hw' ↦ hhadj ⟨S, {u₁, u₂}, {w₁, w₂}⟩ u hu' w hw' hp'
      have hu₁w₁ := ha u₁ (by simp) w₁ (by simp)
      have hu₁w₂ := ha u₁ (by simp) w₂ (by simp)
      have hu₂w₁ := ha u₂ (by simp) w₁ (by simp)
      have hu₂w₂ := ha u₂ (by simp) w₂ (by simp)
      have hdisj_uw : ∀ {a b : V},
          a ∈ ({u₁, u₂} : Finset V) → b ∈ ({w₁, w₂} : Finset V) → a ≠ b :=
        fun ha' hb' heq ↦ Set.disjoint_left.mp hbip.disjoint (hS_X hS _ (hP_sub ha'))
          (heq ▸ hCN_Y hS _ (hQ_sub hb'))
      have h4c : bipCycleOfPairs G ha ∈ fourCycles G := by
        rw [bipCycleOfPairs_eq_fourCycleSubgraph hu₁w₁ hu₁w₂ hu₂w₁ hu₂w₂ ha]
        exact fourCycleSubgraph_mem_fourCycles G hu hw
          (hdisj_uw (by simp) (by simp)) (hdisj_uw (by simp) (by simp))
          (hdisj_uw (by simp) (by simp)) (hdisj_uw (by simp) (by simp))
          hu₁w₁ hu₁w₂ hu₂w₁ hu₂w₂
      refine mem_bipGoodFourCycles_iff.mpr ⟨h4c, S,
        (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hS).1).2,
        (Finset.mem_filter.mp hS).2, fun v hv hvX ↦ ?_⟩
      have hv_union : v ∈ ({u₁, u₂} : Finset V) ∪ {w₁, w₂} := Finset.mem_coe.mp hv
      rcases Finset.mem_union.mp hv_union with hvP | hvQ
      · exact hP_sub hvP
      · exact False.elim (Set.disjoint_left.mp hbip.disjoint hvX (hCN_Y hS v (hQ_sub hvQ)))
    have hφ_inj : Set.InjOn φ (Triples : Set _) := by
      rintro ⟨S, P, Q⟩ hp₁ ⟨S', P', Q'⟩ hp₂ heq
      have hp₁' : ⟨S, P, Q⟩ ∈ Triples := Finset.mem_coe.mp hp₁
      have hp₂' : ⟨S', P', Q'⟩ ∈ Triples := Finset.mem_coe.mp hp₂
      dsimp only [φ] at heq
      simp only [hp₁', hp₂', ↓reduceDIte] at heq
      obtain ⟨hS, hp₁2⟩ := Finset.mem_sigma.mp hp₁'
      dsimp only at hS hp₁2
      obtain ⟨hP, hQ⟩ := Finset.mem_product.mp hp₁2
      dsimp only at hP hQ
      obtain ⟨hS', hp₂2⟩ := Finset.mem_sigma.mp hp₂'
      dsimp only at hS' hp₂2
      obtain ⟨hP', hQ'⟩ := Finset.mem_product.mp hp₂2
      dsimp only at hP' hQ'
      have hverts : (P ∪ Q : Finset V) = P' ∪ Q' :=
        Finset.coe_injective (congrArg SimpleGraph.Subgraph.verts heq)
      have hfilterX : ∀ {S₀ P₀ Q₀ : Finset V}, S₀ ∈ GoodX → P₀ ⊆ S₀ →
          Q₀ ⊆ commonNeighborsFinset G S₀ → (P₀ ∪ Q₀).filter (· ∈ X) = P₀ :=
        fun {S₀ P₀ Q₀} hS₀ hP₀ hQ₀ ↦ by
          ext x
          simp only [Finset.mem_filter, Finset.mem_union]
          refine ⟨fun ⟨h, hxX⟩ ↦ h.elim id fun hxQ ↦
              False.elim (Set.disjoint_left.mp hbip.disjoint hxX (hCN_Y hS₀ x (hQ₀ hxQ))),
            fun hxP ↦ ⟨Or.inl hxP, hS_X hS₀ x (hP₀ hxP)⟩⟩
      have hPP' : P = P' := by
        rw [← hfilterX hS (Finset.mem_powersetCard.mp hP).1 (Finset.mem_powersetCard.mp hQ).1,
          ← hfilterX hS' (Finset.mem_powersetCard.mp hP').1 (Finset.mem_powersetCard.mp hQ').1,
          hverts]
      have hfilterNX : ∀ {S₀ P₀ Q₀ : Finset V}, S₀ ∈ GoodX → P₀ ⊆ S₀ →
          Q₀ ⊆ commonNeighborsFinset G S₀ → (P₀ ∪ Q₀).filter (· ∉ X) = Q₀ :=
        fun {S₀ P₀ Q₀} hS₀ hP₀ hQ₀ ↦ by
          ext x
          simp only [Finset.mem_filter, Finset.mem_union]
          refine ⟨fun ⟨h, hxNX⟩ ↦ h.elim (fun hxP ↦ False.elim (hxNX (hS_X hS₀ x (hP₀ hxP)))) id,
            fun hxQ ↦ ⟨Or.inr hxQ, fun hxX ↦
              Set.disjoint_left.mp hbip.disjoint hxX (hCN_Y hS₀ x (hQ₀ hxQ))⟩⟩
      have hQQ' : Q = Q' := by
        rw [← hfilterNX hS (Finset.mem_powersetCard.mp hP).1 (Finset.mem_powersetCard.mp hQ).1,
          ← hfilterNX hS' (Finset.mem_powersetCard.mp hP').1 (Finset.mem_powersetCard.mp hQ').1,
          hverts]
      subst hPP'; subst hQQ'
      suffices hSS' : S = S' by subst hSS'; rfl
      by_contra hne
      have hS_card := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hS).1).2
      have hS'_card := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hS').1).2
      have hnot_sub : ¬ S' ⊆ S := fun hsub ↦
        hne (Finset.eq_of_subset_of_card_le hsub (by rw [hS_card, hS'_card])).symm
      obtain ⟨x', hx'S', hx'nS⟩ := Finset.not_subset.mp hnot_sub
      obtain ⟨u₁, hu₁P⟩ := Finset.card_pos.mp
        (by rw [(Finset.mem_powersetCard.mp hP).2]; decide : 0 < #P)
      obtain ⟨w₁, hw₁Q⟩ := Finset.card_pos.mp
        (by rw [(Finset.mem_powersetCard.mp hQ).2]; decide : 0 < #Q)
      have hu₁S : u₁ ∈ S := (Finset.mem_powersetCard.mp hP).1 hu₁P
      have hu₁S' : u₁ ∈ S' := (Finset.mem_powersetCard.mp hP').1 hu₁P
      have hw₁N : w₁ ∈ commonNeighborsFinset G S := (Finset.mem_powersetCard.mp hQ).1 hw₁Q
      have hw₁N' : w₁ ∈ commonNeighborsFinset G S' := (Finset.mem_powersetCard.mp hQ').1 hw₁Q
      have hNS'_ge : t + 1 ≤ #(commonNeighborsFinset G S') := by
        have hg := isGoodSet_iff.mp (Finset.mem_filter.mp hS').2
        rwa [hS'_card, codegree_def] at hg
      have herase_pos : 0 < #((commonNeighborsFinset G S').erase w₁) := by
        rw [Finset.card_erase_of_mem hw₁N']; omega
      obtain ⟨z, hz_er⟩ := Finset.card_pos.mp herase_pos
      obtain ⟨hzw₁, hzN'⟩ := Finset.mem_erase.mp hz_er
      have hNS_ge : t + 1 ≤ #(commonNeighborsFinset G S) := by
        have hg := isGoodSet_iff.mp (Finset.mem_filter.mp hS).2
        rwa [hS_card, codegree_def] at hg
      have hsdiff_ge : t - 1 ≤ #(((commonNeighborsFinset G S).erase w₁).erase z) := by
        have h1 : #(commonNeighborsFinset G S) - 1 ≤ #((commonNeighborsFinset G S).erase w₁) :=
          Finset.pred_card_le_card_erase
        have h2 : #((commonNeighborsFinset G S).erase w₁) - 1 ≤
            #(((commonNeighborsFinset G S).erase w₁).erase z) :=
          Finset.pred_card_le_card_erase
        omega
      obtain ⟨Z₀, hZ₀_sub, hZ₀_card⟩ := Finset.exists_subset_card_eq hsdiff_ge
      have hZ₀_cn : ∀ y ∈ Z₀, y ∈ commonNeighborsFinset G S := fun y hy ↦
        Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (hZ₀_sub hy))
      have hz_not_Z₀ : z ∉ Z₀ := fun hm ↦ (Finset.mem_erase.mp (hZ₀_sub hm)).1 rfl
      have hw₁_not_Z₀ : w₁ ∉ Z₀ := fun hm ↦
        (Finset.mem_erase.mp (Finset.mem_of_mem_erase (hZ₀_sub hm))).1 rfl
      have hSe_card : #(S.erase u₁) = t - 1 := by
        rw [Finset.card_erase_of_mem hu₁S, hS_card]
      let eZ : Fin (t - 1) ≃ Z₀ :=
        (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hZ₀_card])).symm
      let eS : Fin (t - 1) ≃ S.erase u₁ :=
        (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hSe_card])).symm
      let pY : Fin t → V := fun k ↦ if hk : k.1 = 0 then z else (eZ ⟨k.1 - 1, by omega⟩).1
      let qX : Fin t → V := fun k ↦ if hk : k.1 = 0 then x' else (eS ⟨k.1 - 1, by omega⟩).1
      have hpY_inY : ∀ k, pY k ∈ Y := fun k ↦ by
        by_cases hk : k.1 = 0 <;> simp only [pY, hk, ↓reduceDIte]
        · exact hCN_Y hS' z hzN'
        · exact hCN_Y hS _ (hZ₀_cn _ (eZ _).2)
      have hqX_inX : ∀ k, qX k ∈ X := fun k ↦ by
        by_cases hk : k.1 = 0 <;> simp only [qX, hk, ↓reduceDIte]
        · exact hS_X hS' x' hx'S'
        · exact hS_X hS _ (Finset.mem_of_mem_erase (eS _).2)
      have hpY_inj : Function.Injective pY := fun i j hij ↦ by
        by_cases hi : i.1 = 0 <;> by_cases hj : j.1 = 0 <;>
          simp only [pY, hi, hj, ↓reduceDIte] at hij
        · exact Fin.ext (by omega)
        · exact False.elim (hz_not_Z₀ (hij ▸ (eZ _).2))
        · exact False.elim (hz_not_Z₀ (hij.symm ▸ (eZ _).2))
        · have he := Fin.ext_iff.mp (eZ.injective (Subtype.ext hij))
          exact Fin.ext (by dsimp at he; omega)
      have hqX_inj : Function.Injective qX := fun i j hij ↦ by
        by_cases hi : i.1 = 0 <;> by_cases hj : j.1 = 0 <;>
          simp only [qX, hi, hj, ↓reduceDIte] at hij
        · exact Fin.ext (by omega)
        · exact False.elim (hx'nS (hij ▸ Finset.mem_of_mem_erase (eS _).2))
        · exact False.elim (hx'nS (hij.symm ▸ Finset.mem_of_mem_erase (eS _).2))
        · have he := Fin.ext_iff.mp (eS.injective (Subtype.ext hij))
          exact Fin.ext (by dsimp at he; omega)
      exact hfree ⟨copyBookCycleGraph u₁ w₁ pY qX
        (mem_commonNeighborsFinset.mp hw₁N u₁ hu₁S) hpY_inj hqX_inj
        (fun k heq ↦ Set.disjoint_left.mp hbip.disjoint (hS_X hS u₁ hu₁S) (heq ▸ hpY_inY k))
        (fun k heq ↦ by
          by_cases hk : k.1 = 0 <;> simp only [pY, hk, ↓reduceDIte] at heq
          · exact hzw₁ heq.symm
          · exact hw₁_not_Z₀ (heq ▸ (eZ _).2))
        (fun k heq ↦ by
          by_cases hk : k.1 = 0 <;> simp only [qX, hk, ↓reduceDIte] at heq
          · exact hx'nS (heq ▸ hu₁S)
          · exact (Finset.mem_erase.mp (eS _).2).1 heq.symm)
        (fun k heq ↦ Set.disjoint_left.mp hbip.disjoint (hqX_inX k) (heq ▸ hCN_Y hS w₁ hw₁N))
        (fun j k heq ↦ Set.disjoint_left.mp hbip.disjoint (hqX_inX k) (heq ▸ hpY_inY j))
        (fun k ↦ by
          by_cases hk : k.1 = 0 <;> simp only [pY, hk, ↓reduceDIte]
          · exact mem_commonNeighborsFinset.mp hzN' u₁ hu₁S'
          · exact mem_commonNeighborsFinset.mp (hZ₀_cn _ (eZ _).2) u₁ hu₁S)
        (fun k ↦ by
          by_cases hk : k.1 = 0 <;> simp only [pY, qX, hk, ↓reduceDIte]
          · exact (mem_commonNeighborsFinset.mp hzN' x' hx'S').symm
          · exact (mem_commonNeighborsFinset.mp (hZ₀_cn _ (eZ _).2) _
              (Finset.mem_of_mem_erase (eS _).2)).symm)
        (fun k ↦ by
          by_cases hk : k.1 = 0 <;> simp only [qX, hk, ↓reduceDIte]
          · exact mem_commonNeighborsFinset.mp hw₁N' x' hx'S'
          · exact mem_commonNeighborsFinset.mp hw₁N _ (Finset.mem_of_mem_erase (eS _).2))⟩
    have hcard_le := Finset.card_le_card_of_injOn φ hφ_maps hφ_inj
    rw [bipGoodFourCycleCount_def]
    refine le_trans ?_ hcard_le
    rw [Finset.card_sigma]
    refine le_of_eq (Finset.sum_congr rfl fun S hS ↦ ?_)
    have hS_card := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hS).1).2
    rw [Finset.card_product, Finset.card_powersetCard, Finset.card_powersetCard, hS_card,
      codegree_def, mul_comm]

/-- For $t = 2$ (`main.tex:985`, `main.tex:1881`), in any $B_2$-free bipartite graph $G$ with
bipartition $(X, Y)$,
$N_X(C_4, G) = \sum_{S \subseteq X,\, |S| = 2,\, S\text{ good}} \binom{d(S)}{2}$. -/
theorem bipGoodFourCycleCount_two_eq_sum {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {X Y : Set V}
    [DecidablePred (· ∈ X)]
    (hbip : G.IsBipartiteWith X Y) (hfree : (bookCycleGraph 2).Free G) :
    bipGoodFourCycleCount G X 2 =
      ∑ S ∈ (Finset.univ.filter (· ∈ X)).powersetCard 2 with IsGoodSet G S,
        (codegree G S).choose 2 := by
  classical
  have hge : ∑ S ∈ (Finset.univ.filter (· ∈ X)).powersetCard 2 with IsGoodSet G S,
      (codegree G S).choose 2 ≤ bipGoodFourCycleCount G X 2 := by
    simpa using sum_goodSet_choose_two_le_bipGoodFourCycleCount (by decide : 1 ≤ 2) hbip hfree
  refine le_antisymm ?_ hge
  let Xf : Finset V := Finset.univ.filter (· ∈ X)
  let GoodX := {S ∈ Xf.powersetCard 2 | IsGoodSet G S}
  let Pairs := GoodX.sigma fun S ↦ (commonNeighborsFinset G S).powersetCard 2
  have hhadj : ∀ p : Σ _ : Finset V, Finset V,
      ∀ u ∈ p.1, ∀ w ∈ p.2, p ∈ Pairs → G.Adj u w := fun p u hu w hw hp ↦ by
    obtain ⟨_, hQ⟩ := Finset.mem_sigma.mp hp
    exact mem_commonNeighborsFinset.mp ((Finset.mem_powersetCard.mp hQ).1 hw) u hu
  let ψ : (Σ _ : Finset V, Finset V) → G.Subgraph := fun p ↦
    if hp : p ∈ Pairs then bipCycleOfPairs G (fun u hu w hw ↦ hhadj p u hu w hw hp) else ⊥
  have hsub : bipGoodFourCycles G X 2 ⊆ Pairs.image ψ := by
    intro C hC
    obtain ⟨hC4, S, hScard, hSgood, hCX⟩ := mem_bipGoodFourCycles_iff.mp hC
    obtain ⟨a₁, a₂, b₁, b₂, ha, hb, _, _, _, _, ha₁b₁, ha₁b₂, ha₂b₁, ha₂b₂, rfl⟩ :=
      exists_of_mem_fourCycles hC4
    have mkImg : ∀ {u₁ u₂ w₁ w₂ : V} (hu : u₁ ≠ u₂) (hw : w₁ ≠ w₂)
        (hu₁w₁ : G.Adj u₁ w₁) (hu₁w₂ : G.Adj u₁ w₂)
        (hu₂w₁ : G.Adj u₂ w₁) (hu₂w₂ : G.Adj u₂ w₂),
        u₁ ∈ X → u₂ ∈ X → w₁ ∈ Y → w₂ ∈ Y →
        (∀ v ∈ (fourCycleSubgraph G hu₁w₁ hu₁w₂ hu₂w₁ hu₂w₂).verts, v ∈ X → v ∈ S) →
        fourCycleSubgraph G hu₁w₁ hu₁w₂ hu₂w₁ hu₂w₂ ∈ Pairs.image ψ := by
      intro u₁ u₂ w₁ w₂ hu hw hu₁w₁ hu₁w₂ hu₂w₁ hu₂w₂ hu₁X hu₂X _ _ hsubS
      have hP_sub : ({u₁, u₂} : Finset V) ⊆ S :=
        Finset.insert_subset (hsubS u₁ (by simp) hu₁X)
          (Finset.singleton_subset_iff.mpr (hsubS u₂ (by simp) hu₂X))
      have hP_eq : ({u₁, u₂} : Finset V) = S :=
        Finset.eq_of_subset_of_card_le hP_sub (by rw [hScard, Finset.card_pair hu])
      subst hP_eq
      have hS_GoodX : ({u₁, u₂} : Finset V) ∈ GoodX :=
        Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr
          ⟨Finset.insert_subset (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu₁X⟩)
            (Finset.singleton_subset_iff.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu₂X⟩)),
            Finset.card_pair hu⟩, hSgood⟩
      have hQ_sub : ({w₁, w₂} : Finset V) ⊆ commonNeighborsFinset G {u₁, u₂} := by
        intro w hw'
        refine mem_commonNeighborsFinset.mpr fun u hu' ↦ ?_
        rcases Finset.mem_insert.mp hu' with rfl | hu2 <;>
          rcases Finset.mem_insert.mp hw' with rfl | hw2
        · exact hu₁w₁
        · rw [Finset.mem_singleton.mp hw2]; exact hu₁w₂
        · rw [Finset.mem_singleton.mp hu2]; exact hu₂w₁
        · rw [Finset.mem_singleton.mp hu2, Finset.mem_singleton.mp hw2]; exact hu₂w₂
      have hp_mem : (⟨{u₁, u₂}, {w₁, w₂}⟩ : Σ _ : Finset V, Finset V) ∈ Pairs :=
        Finset.mem_sigma.mpr ⟨hS_GoodX, Finset.mem_powersetCard.mpr ⟨hQ_sub, Finset.card_pair hw⟩⟩
      refine Finset.mem_image.mpr ⟨⟨{u₁, u₂}, {w₁, w₂}⟩, hp_mem, ?_⟩
      dsimp only [ψ]
      simp only [hp_mem, ↓reduceDIte]
      exact bipCycleOfPairs_eq_fourCycleSubgraph hu₁w₁ hu₁w₂ hu₂w₁ hu₂w₂ _
    rcases hbip.mem_of_adj ha₁b₁ with ⟨ha₁X, hb₁Y⟩ | ⟨ha₁Y, hb₁X⟩
    · have hb₂Y : b₂ ∈ Y := hbip.mem_of_mem_adj ha₁X ha₁b₂
      have ha₂X : a₂ ∈ X := hbip.symm.mem_of_mem_adj hb₁Y ha₂b₁.symm
      exact mkImg ha hb ha₁b₁ ha₁b₂ ha₂b₁ ha₂b₂ ha₁X ha₂X hb₁Y hb₂Y hCX
    · have hb₂X : b₂ ∈ X := hbip.symm.mem_of_mem_adj ha₁Y ha₁b₂
      have ha₂Y : a₂ ∈ Y := hbip.mem_of_mem_adj hb₁X ha₂b₁.symm
      have heqC : fourCycleSubgraph G ha₁b₁ ha₁b₂ ha₂b₁ ha₂b₂ =
          fourCycleSubgraph G ha₁b₁.symm ha₂b₁.symm ha₁b₂.symm ha₂b₂.symm := by
        refine SimpleGraph.Subgraph.ext ?_ ?_
        · ext x; simp; tauto
        · ext x y; simp; tauto
      rw [heqC]
      exact mkImg hb ha ha₁b₁.symm ha₂b₁.symm ha₁b₂.symm ha₂b₂.symm hb₁X hb₂X ha₁Y ha₂Y
        (heqC ▸ hCX)
  rw [bipGoodFourCycleCount_def]
  calc #(bipGoodFourCycles G X 2)
      ≤ #(Pairs.image ψ) := Finset.card_le_card hsub
    _ ≤ #Pairs := Finset.card_image_le
    _ = ∑ S ∈ GoodX, (codegree G S).choose 2 := by
        rw [Finset.card_sigma]
        refine Finset.sum_congr rfl fun S _ ↦ ?_
        rw [Finset.card_powersetCard, codegree_def]

private lemma two_mul_choose_two_cast (d : ℕ) :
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

/-- **Lemma 2.2 (`lem: lower bound of number of C4 for Bt on bip`)**: In a $B_t$-free bipartite
graph $G$ with bipartition $(X, Y)$ ($t \ge 1$),
$N_X(C_4, G) \ge \frac{1}{2} \binom{t}{2}
  \left(\sum_{u \in X} d(u)^2 - (2t - 1)e(G) - (t - 1)|Y|^2\right)$. -/
theorem bipGoodFourCycleCount_ge {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {X Y : Set V}
    [DecidablePred (· ∈ X)] [DecidablePred (· ∈ Y)] {t : ℕ} (ht : 1 ≤ t)
    (hbip : G.IsBipartiteWith X Y) (hfree : (bookCycleGraph t).Free G) :
    ((t.choose 2 : ℝ) / 2) *
        ((∑ u ∈ Finset.univ.filter (· ∈ X), (G.degree u : ℝ) ^ 2) -
          (2 * (t : ℝ) - 1) * (#G.edgeFinset : ℝ) -
          ((t : ℝ) - 1) * (#(Finset.univ.filter (· ∈ Y)) : ℝ) ^ 2) ≤
      (bipGoodFourCycleCount G X t : ℝ) := by
  classical
  let Xf : Finset V := Finset.univ.filter (· ∈ X)
  let Yf : Finset V := Finset.univ.filter (· ∈ Y)
  have hXf_coe : (Xf : Set V) = X := by ext u; simp [Xf]
  have hYf_coe : (Yf : Set V) = Y := by ext u; simp [Yf]
  have hbip_fin : G.IsBipartiteWith (Xf : Set V) (Yf : Set V) := by rwa [hXf_coe, hYf_coe]
  have hper_v : ∀ v ∈ Yf, ∑ u ∈ G.neighborFinset v, G.degree u ≤
      (2 * t - 1) * G.degree v + (t - 1) * #Yf +
        ∑ S ∈ (G.neighborFinset v).powersetCard t with IsGoodSet G S, (codegree G S - 1) := by
    intro v hvYf
    have hvY : v ∈ Y := (Finset.mem_filter.mp hvYf).2
    have heq := sum_degree_neighborFinset_eq G v
    have hedge_zero : #(G.induce (G.neighborSet v)).edgeFinset = 0 := by
      rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro e he
      induction e using Sym2.ind with
      | _ a b =>
        have hab : G.Adj a.1 b.1 := (SimpleGraph.mem_edgeFinset.mp he)
        have haX : a.1 ∈ X := hbip.symm.mem_of_mem_adj hvY a.2
        have hbX : b.1 ∈ X := hbip.symm.mem_of_mem_adj hvY b.2
        exact Set.disjoint_left.mp hbip.disjoint hbX (hbip.mem_of_mem_adj haX hab)
    let Out := Finset.univ \ insert v (G.neighborFinset v)
    let U := Out.filter (· ∈ Y)
    have htr_eq : ∑ w ∈ Out, #(G.neighborFinset v ∩ G.neighborFinset w) =
        ∑ w ∈ U, #(G.neighborFinset v ∩ G.neighborFinset w) := by
      symm
      refine Finset.sum_subset_zero_on_sdiff (Finset.filter_subset _ Out) (fun w hw ↦ ?_)
        (fun _ _ ↦ rfl)
      obtain ⟨hwOut, hwNU⟩ := Finset.mem_sdiff.mp hw
      have hwNY : w ∉ Y := fun hwY ↦ hwNU (Finset.mem_filter.mpr ⟨hwOut, hwY⟩)
      rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro u hu
      obtain ⟨huv, hwu⟩ := Finset.mem_inter.mp hu
      have huX : u ∈ X := hbip.symm.mem_of_mem_adj hvY ((G.mem_neighborFinset v u).mp huv)
      exact hwNY (hbip.mem_of_mem_adj huX ((G.mem_neighborFinset w u).mp hwu).symm)
    have htr_le := sum_trace_card_le_of_subset_outside ht hfree v U (Finset.filter_subset _ Out)
    have hU_card : #U ≤ #Yf := Finset.card_le_card fun w hw ↦
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hw).2⟩
    have hmul_U : (t - 1) * #U ≤ (t - 1) * #Yf := Nat.mul_le_mul_left _ hU_card
    have hcoef : G.degree v + 2 * (t - 1) * G.degree v = (2 * t - 1) * G.degree v := by
      have ht' : 2 * t - 1 = 1 + 2 * (t - 1) := by omega
      rw [ht']
      ring
    rw [hedge_zero, htr_eq] at heq
    omega
  have hsum_v := Finset.sum_le_sum hper_v
  have hlhs : (∑ v ∈ Yf, ∑ u ∈ G.neighborFinset v, G.degree u) = ∑ u ∈ Xf, G.degree u ^ 2 := by
    have h1 : ∀ v ∈ Yf, ∑ u ∈ G.neighborFinset v, G.degree u =
        ∑ u ∈ Xf, if G.Adj v u then G.degree u else 0 := fun v hvYf ↦ by
      have hvY : v ∈ Y := (Finset.mem_filter.mp hvYf).2
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext u
      simp only [SimpleGraph.mem_neighborFinset, Finset.mem_filter, Xf, Finset.mem_univ, true_and]
      exact ⟨fun huv ↦ ⟨hbip.symm.mem_of_mem_adj hvY huv, huv⟩, fun ⟨_, huv⟩ ↦ huv⟩
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun u huXf ↦ ?_
    have huX : u ∈ X := (Finset.mem_filter.mp huXf).2
    rw [← Finset.sum_filter]
    have h2 : {v ∈ Yf | G.Adj v u} = G.neighborFinset u := by
      ext v
      simp only [Finset.mem_filter, Yf, Finset.mem_univ, true_and, SimpleGraph.mem_neighborFinset]
      exact ⟨fun ⟨_, hvu⟩ ↦ hvu.symm, fun huv ↦ ⟨hbip.mem_of_mem_adj huX huv, huv.symm⟩⟩
    rw [h2, Finset.sum_const, smul_eq_mul, SimpleGraph.card_neighborFinset_eq_degree, sq]
  have hrhs_deg : (∑ v ∈ Yf, (2 * t - 1) * G.degree v) = (2 * t - 1) * #G.edgeFinset := by
    rw [← Finset.mul_sum, SimpleGraph.isBipartiteWith_sum_degrees_eq_card_edges' hbip_fin]
  have hrhs_Y : (∑ _v ∈ Yf, (t - 1) * #Yf) = (t - 1) * #Yf ^ 2 := by
    rw [Finset.sum_const, smul_eq_mul]
    ring
  have hrhs_good : (∑ v ∈ Yf,
      ∑ S ∈ (G.neighborFinset v).powersetCard t with IsGoodSet G S, (codegree G S - 1)) =
      ∑ S ∈ Xf.powersetCard t with IsGoodSet G S, codegree G S * (codegree G S - 1) := by
    have h1 : ∀ v ∈ Yf,
        (∑ S ∈ (G.neighborFinset v).powersetCard t with IsGoodSet G S, (codegree G S - 1)) =
        ∑ S ∈ Xf.powersetCard t with IsGoodSet G S,
          if v ∈ commonNeighborsFinset G S then codegree G S - 1 else 0 := fun v hvYf ↦ by
      have hvY : v ∈ Y := (Finset.mem_filter.mp hvYf).2
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext S
      simp only [Finset.mem_filter, Finset.mem_powersetCard, mem_commonNeighborsFinset]
      refine ⟨fun ⟨⟨hsub, hc⟩, hg⟩ ↦ ⟨⟨⟨fun u hu ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          hbip.symm.mem_of_mem_adj hvY ((G.mem_neighborFinset v u).mp (hsub hu))⟩, hc⟩, hg⟩,
        fun u hu ↦ ((G.mem_neighborFinset v u).mp (hsub hu)).symm⟩,
        fun ⟨⟨⟨_, hc⟩, hg⟩, hadj⟩ ↦ ⟨⟨fun u hu ↦
          (G.mem_neighborFinset v u).mpr (hadj u hu).symm, hc⟩, hg⟩⟩
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun S hS ↦ ?_
    have hS_sub : S ⊆ Xf := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hS).1).1
    have hS_card : #S = t := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hS).1).2
    obtain ⟨u₀, hu₀⟩ := Finset.card_pos.mp (by omega : 0 < #S)
    have hu₀X : u₀ ∈ X := (Finset.mem_filter.mp (hS_sub hu₀)).2
    rw [← Finset.sum_filter]
    have hcn_eq : {v ∈ Yf | v ∈ commonNeighborsFinset G S} = commonNeighborsFinset G S := by
      ext v
      simp only [Finset.mem_filter, Yf, Finset.mem_univ, true_and]
      exact ⟨fun h ↦ h.2, fun hv ↦ ⟨hbip.mem_of_mem_adj hu₀X
        (mem_commonNeighborsFinset.mp hv u₀ hu₀), hv⟩⟩
    rw [hcn_eq, Finset.sum_const, smul_eq_mul, codegree_def]
  rw [hlhs, Finset.sum_add_distrib, Finset.sum_add_distrib, hrhs_deg, hrhs_Y, hrhs_good] at hsum_v
  have hcodeg_real : (∑ u ∈ Xf, (G.degree u : ℝ) ^ 2) -
      (2 * (t : ℝ) - 1) * (#G.edgeFinset : ℝ) - ((t : ℝ) - 1) * (#Yf : ℝ) ^ 2 ≤
      ∑ S ∈ Xf.powersetCard t with IsGoodSet G S,
        2 * ((codegree G S).choose 2 : ℝ) := by
    have hcast : ((∑ u ∈ Xf, G.degree u ^ 2 : ℕ) : ℝ) ≤
        (((2 * t - 1) * #G.edgeFinset + (t - 1) * #Yf ^ 2 +
          ∑ S ∈ Xf.powersetCard t with IsGoodSet G S,
            codegree G S * (codegree G S - 1) : ℕ) : ℝ) := by exact_mod_cast hsum_v
    have h2t : ((2 * t - 1 : ℕ) : ℝ) = 2 * (t : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_mul]; norm_num
    have ht1 : ((t - 1 : ℕ) : ℝ) = (t : ℝ) - 1 := by
      rw [Nat.cast_sub ht, Nat.cast_one]
    have hterm : ∀ S ∈ {S ∈ Xf.powersetCard t | IsGoodSet G S},
        (codegree G S : ℝ) * ((codegree G S - 1 : ℕ) : ℝ) =
          2 * ((codegree G S).choose 2 : ℝ) := fun S hS ↦ by
      have hgood : 1 ≤ codegree G S := by
        have hg := isGoodSet_iff.mp (Finset.mem_filter.mp hS).2
        omega
      rw [Nat.cast_sub hgood, Nat.cast_one, two_mul_choose_two_cast]
    push_cast at hcast
    rw [h2t, ht1, Finset.sum_congr rfl hterm] at hcast
    linarith
  have hcount_le : ((∑ S ∈ Xf.powersetCard t with IsGoodSet G S,
      (codegree G S).choose 2 * t.choose 2 : ℕ) : ℝ) ≤
      (bipGoodFourCycleCount G X t : ℝ) :=
    Nat.cast_le.mpr (sum_goodSet_choose_two_le_bipGoodFourCycleCount ht hbip hfree)
  push_cast at hcount_le
  have hmul := mul_le_mul_of_nonneg_left hcodeg_real
    (by positivity : 0 ≤ (t.choose 2 : ℝ) / 2)
  have hrhs_eq : ((t.choose 2 : ℝ) / 2) *
      (∑ S ∈ Xf.powersetCard t with IsGoodSet G S, 2 * ((codegree G S).choose 2 : ℝ)) =
      ∑ S ∈ Xf.powersetCard t with IsGoodSet G S,
        ((codegree G S).choose 2 : ℝ) * (t.choose 2 : ℝ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    ring
  rw [hrhs_eq] at hmul
  exact hmul.trans hcount_le

end BipartiteGoodFourCycles

end Papers.arxiv_2604_11366

