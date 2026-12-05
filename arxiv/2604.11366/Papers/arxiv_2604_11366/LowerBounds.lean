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
public import Mathlib.Combinatorics.SimpleGraph.Extremal.Basic
public import Papers.arxiv_2604_11366.Defs

import PaperLib.Combinatorics.ExtremalGraphTheory.FourCycleExtremal
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Blow-Up Constructions and Asymptotic Lower Bounds for $B_t$-Free Graphs

This module formalizes the blow-up freeness claims, random-matching subset averaging, parameter
optimization, and asymptotic lower bounds for $\mathrm{ex}(n, B_t)$ and
$\mathrm{ex}_{\mathrm{bip}}(n, B_t)$ under standard Lean axioms.

## Main declarations

* `free_bookCycleGraph_blowUp`: uniform $s$-blow-ups of $C_4$-free graphs are $B_t$-free whenever
  $2s \le t + 1$.
* `free_bookCycleGraph_bipBlowUp`: unbalanced $(a, b)$-blow-ups of bipartite $C_4$-free graphs are
  $B_t$-free whenever $a + b \le t + 1$.
* `free_bookCycleGraph_two_mul_randMatchBlowUp`: random-matching $(s, s+1)$-blow-ups of $C_4$-free
  graphs are $B_{2s}$-free.
* `exists_subset_card_edgeFinset_randMatchBlowUp_ge`: subset-averaging existence of a $k$-subset
  achieving at least the expected edge count in `randMatchBlowUp`.
* `evenBookLowerCoeff`, `evenBookOptParam_mem_Ioo`, `evenBookObj_at_optParam`,
  `evenBookObj_le_evenBookLowerCoeff`: explicit optimal coefficient for the even-$t$ lower bound
  and global maximization of $\frac{s^2 + s(2p - p^2)}{2(s + p)^{3/2}}$ on $[0, 1]$.
* `eventually_extremalNumber_bookCycleGraph_ge_blowUp`,
  `eventually_extremalNumber_bookCycleGraph_ge_odd`,
  `eventually_extremalNumber_bookCycleGraph_ge_even`: asymptotic lower bounds on
  $\mathrm{ex}(n, B_t)$ for general, odd, and even $t$.
* `eventually_bipartiteExtremalNumber_bookCycleGraph_ge_odd`,
  `eventually_bipartiteExtremalNumber_bookCycleGraph_ge_even`,
  `eventually_bipartiteExtremalNumber_bookCycleGraph_two_ge`: asymptotic lower bounds on
  $\mathrm{ex}_{\mathrm{bip}}(n, B_t)$ for odd $t$, even $t$, and $t = 2$.

## Source correspondence

* `cla: 201` (`subsec: lower bound`): `free_bookCycleGraph_blowUp`
* `subsec: lower bound` (bipartite blow-up): `free_bookCycleGraph_bipBlowUp`
* `subsec: lower bound` (modified blow-up & averaging):
  `free_bookCycleGraph_two_mul_randMatchBlowUp`,
  `exists_subset_card_edgeFinset_randMatchBlowUp_ge`,
  `evenBookLowerCoeff`, `evenBookObj_le_evenBookLowerCoeff`
* `upper bound of Bt` (lower-bound part): `eventually_extremalNumber_bookCycleGraph_ge_odd`,
  `eventually_extremalNumber_bookCycleGraph_ge_even`
* `bipartite upper bound of Bt`: `eventually_bipartiteExtremalNumber_bookCycleGraph_ge_odd`,
  `eventually_bipartiteExtremalNumber_bookCycleGraph_ge_even`
* `thm: bipartite upper and lower bound of B2` (lower-bound part):
  `eventually_bipartiteExtremalNumber_bookCycleGraph_two_ge`
-/

public section

open Filter Finset
open scoped SimpleGraph Topology

namespace Papers.arxiv_2604_11366

/-! ### Blow-Up $B_t$-Freeness -/

section BlowUpFree

/-- In a $C_4$-free graph $G$, any closed $4$-walk $a - c - d - b - a$ must collapse along one of
the two diagonals $c = b$ or $d = a$. -/
private lemma eq_or_eq_of_free_cycleGraph_four {V : Type*} {G : SimpleGraph V}
    (hfree : (SimpleGraph.cycleGraph 4).Free G) {a b c d : V}
    (hab : G.Adj a b) (hac : G.Adj a c) (hcd : G.Adj c d) (hdb : G.Adj d b) :
    c = b ∨ d = a := by
  by_contra h
  push Not at h
  rcases h with ⟨hcb, hda⟩
  have hab_ne : a ≠ b := hab.ne
  have hac_ne : a ≠ c := hac.ne
  have hcd_ne : c ≠ d := hcd.ne
  have hdb_ne : d ≠ b := hdb.ne
  let g : Fin 4 → V
    | 0 => a
    | 1 => c
    | 2 => d
    | 3 => b
  refine hfree ⟨{
    toHom := {
      toFun := g
      map_rel' := by
        intro i j hij
        rw [SimpleGraph.cycleGraph_adj] at hij
        fin_cases i <;> fin_cases j <;> dsimp [g]
        all_goals first
          | exact absurd hij (by decide)
          | exact hac
          | exact hac.symm
          | exact hcd
          | exact hcd.symm
          | exact hdb
          | exact hdb.symm
          | exact hab
          | exact hab.symm }
    injective' := by
      intro i j hij
      fin_cases i <;> fin_cases j <;> dsimp [g] at hij
      all_goals first
        | rfl
        | exact absurd hij hac_ne
        | exact absurd hij.symm hac_ne
        | exact absurd hij hda.symm
        | exact absurd hij.symm hda.symm
        | exact absurd hij hab_ne
        | exact absurd hij.symm hab_ne
        | exact absurd hij hcd_ne
        | exact absurd hij.symm hcd_ne
        | exact absurd hij hcb
        | exact absurd hij.symm hcb
        | exact absurd hij hdb_ne
        | exact absurd hij.symm hdb_ne }⟩

private lemma card_sigma_fiber_le {V : Type*} {w : V → ℕ} {S : Finset (Σ z : V, Fin (w z))}
    (z : V) (hS : ∀ p ∈ S, p.1 = z) :
    S.card ≤ w z := by
  have hinj : Set.InjOn (fun p : Σ u : V, Fin (w u) ↦ p.2.val) (S : Set (Σ u : V, Fin (w u))) := by
    intro p hp q hq hval
    have hpz : p.1 = z := hS p (Finset.mem_coe.mp hp)
    have hqz : q.1 = z := hS q (Finset.mem_coe.mp hq)
    rcases p with ⟨p₁, p₂⟩
    rcases q with ⟨q₁, q₂⟩
    dsimp only at hpz hqz hval
    subst hpz
    subst hqz
    exact Sigma.ext rfl (heq_of_eq (Fin.ext hval))
  have hsub : S.image (fun p ↦ p.2.val) ⊆ Finset.range (w z) := by
    intro m hm
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hm
    rw [Finset.mem_range, ← hS p hp]
    exact p.2.isLt
  calc S.card = (S.image (fun p ↦ p.2.val)).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ (Finset.range (w z)).card := Finset.card_le_card hsub
    _ = w z := Finset.card_range _

/-- The uniform $s$-blow-up of a $C_4$-free graph is $B_t$-free whenever $2s \le t + 1$. -/
theorem free_bookCycleGraph_blowUp {V : Type*} {G₁ : SimpleGraph V} {s t : ℕ}
    (hfree : (SimpleGraph.cycleGraph 4).Free G₁) (hs : 2 * s ≤ t + 1) :
    (bookCycleGraph t).Free (blowUp G₁ s) := by
  classical
  by_contra hnot
  obtain ⟨u, v, x, y, huv, hx_inj, hy_inj, _, hvx, huy, _, _, hux_adj, hxy_adj, hyv_adj⟩ :=
    exists_of_not_free_bookCycleGraph (fun hf ↦ hf hnot)
  simp only [blowUp_adj] at huv hux_adj hxy_adj hyv_adj
  have hcollapse (k : Fin t) : (x k).1 = v.1 ∨ (y k).1 = u.1 :=
    eq_or_eq_of_free_cycleGraph_four hfree huv (hux_adj k) (hxy_adj k) (hyv_adj k)
  let K₁ : Finset (Fin t) := Finset.univ.filter fun k ↦ (x k).1 = v.1
  let K₂ : Finset (Fin t) := Finset.univ.filter fun k ↦ (x k).1 ≠ v.1
  have hK_sum : K₁.card + K₂.card = t := by
    have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin t)))
      (p := fun k : Fin t ↦ (x k).1 = v.1)
    simpa [K₁, K₂] using h
  let F₁ : Finset (V × Fin s) := insert v (K₁.image x)
  have hv_nmem : v ∉ K₁.image x := by
    intro hm
    obtain ⟨k, _, hk⟩ := Finset.mem_image.mp hm
    exact hvx k hk.symm
  have hF₁_card : F₁.card = K₁.card + 1 := by
    rw [Finset.card_insert_of_notMem hv_nmem, Finset.card_image_of_injective _ hx_inj]
  have hF₁_sub : F₁.image Prod.snd ⊆ Finset.univ := Finset.subset_univ _
  have hF₁_inj : Set.InjOn Prod.snd (F₁ : Set (V × Fin s)) := by
    intro p hp q hq hsnd
    have hp1 : p.1 = v.1 := by
      rcases Finset.mem_insert.mp (Finset.mem_coe.mp hp) with rfl | hp'
      · rfl
      · obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hp'
        exact (Finset.mem_filter.mp hk).2
    have hq1 : q.1 = v.1 := by
      rcases Finset.mem_insert.mp (Finset.mem_coe.mp hq) with rfl | hq'
      · rfl
      · obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hq'
        exact (Finset.mem_filter.mp hk).2
    exact Prod.ext (hp1.trans hq1.symm) hsnd
  have hF₁_le : K₁.card + 1 ≤ s := by
    calc K₁.card + 1 = F₁.card := hF₁_card.symm
      _ = (F₁.image Prod.snd).card := (Finset.card_image_of_injOn hF₁_inj).symm
      _ ≤ (Finset.univ : Finset (Fin s)).card := Finset.card_le_card hF₁_sub
      _ = s := by simp
  let F₂ : Finset (V × Fin s) := insert u (K₂.image y)
  have hu_nmem : u ∉ K₂.image y := by
    intro hm
    obtain ⟨k, _, hk⟩ := Finset.mem_image.mp hm
    exact huy k hk.symm
  have hF₂_card : F₂.card = K₂.card + 1 := by
    rw [Finset.card_insert_of_notMem hu_nmem, Finset.card_image_of_injective _ hy_inj]
  have hF₂_inj : Set.InjOn Prod.snd (F₂ : Set (V × Fin s)) := by
    intro p hp q hq hsnd
    have hp1 : p.1 = u.1 := by
      rcases Finset.mem_insert.mp (Finset.mem_coe.mp hp) with rfl | hp'
      · rfl
      · obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hp'
        exact (hcollapse k).resolve_left (Finset.mem_filter.mp hk).2
    have hq1 : q.1 = u.1 := by
      rcases Finset.mem_insert.mp (Finset.mem_coe.mp hq) with rfl | hq'
      · rfl
      · obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hq'
        exact (hcollapse k).resolve_left (Finset.mem_filter.mp hk).2
    exact Prod.ext (hp1.trans hq1.symm) hsnd
  have hF₂_le : K₂.card + 1 ≤ s := by
    calc K₂.card + 1 = F₂.card := hF₂_card.symm
      _ = (F₂.image Prod.snd).card := (Finset.card_image_of_injOn hF₂_inj).symm
      _ ≤ (Finset.univ : Finset (Fin s)).card := Finset.card_le_card (Finset.subset_univ _)
      _ = s := by simp
  omega

/-- The unbalanced $(a, b)$-blow-up of a bipartite $C_4$-free graph is $B_t$-free whenever
$a + b \le t + 1$. -/
theorem free_bookCycleGraph_bipBlowUp {V : Type*} {G₁ : SimpleGraph V} {X Y : Set V}
    [DecidablePred (· ∈ X)] {a b t : ℕ}
    (hbip : G₁.IsBipartiteWith X Y) (hfree : (SimpleGraph.cycleGraph 4).Free G₁)
    (hab : a + b ≤ t + 1) :
    (bookCycleGraph t).Free (bipBlowUp G₁ X a b) := by
  classical
  by_contra hnot
  obtain ⟨u, v, x, y, huv, hx_inj, hy_inj, _, hvx, huy, _, _, hux_adj, hxy_adj, hyv_adj⟩ :=
    exists_of_not_free_bookCycleGraph (fun hf ↦ hf hnot)
  simp only [bipBlowUp_adj] at huv hux_adj hxy_adj hyv_adj
  have hcollapse (k : Fin t) : (x k).1 = v.1 ∨ (y k).1 = u.1 :=
    eq_or_eq_of_free_cycleGraph_four hfree huv (hux_adj k) (hxy_adj k) (hyv_adj k)
  let K₁ : Finset (Fin t) := Finset.univ.filter fun k ↦ (x k).1 = v.1
  let K₂ : Finset (Fin t) := Finset.univ.filter fun k ↦ (x k).1 ≠ v.1
  have hK_sum : K₁.card + K₂.card = t := by
    have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin t)))
      (p := fun k : Fin t ↦ (x k).1 = v.1)
    simpa [K₁, K₂] using h
  let F₁ := insert v (K₁.image x)
  have hv_nmem : v ∉ K₁.image x := by
    intro hm
    obtain ⟨k, _, hk⟩ := Finset.mem_image.mp hm
    exact hvx k hk.symm
  have hF₁_le : K₁.card + 1 ≤ if v.1 ∈ X then a else b := by
    have hc : F₁.card = K₁.card + 1 := by
      rw [Finset.card_insert_of_notMem hv_nmem, Finset.card_image_of_injective _ hx_inj]
    rw [← hc]
    refine card_sigma_fiber_le v.1 fun p hp ↦ ?_
    rcases Finset.mem_insert.mp hp with rfl | hp'
    · rfl
    · obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hp'
      exact (Finset.mem_filter.mp hk).2
  let F₂ := insert u (K₂.image y)
  have hu_nmem : u ∉ K₂.image y := by
    intro hm
    obtain ⟨k, _, hk⟩ := Finset.mem_image.mp hm
    exact huy k hk.symm
  have hF₂_le : K₂.card + 1 ≤ if u.1 ∈ X then a else b := by
    have hc : F₂.card = K₂.card + 1 := by
      rw [Finset.card_insert_of_notMem hu_nmem, Finset.card_image_of_injective _ hy_inj]
    rw [← hc]
    refine card_sigma_fiber_le u.1 fun p hp ↦ ?_
    rcases Finset.mem_insert.mp hp with rfl | hp'
    · rfl
    · obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hp'
      exact (hcollapse k).resolve_left (Finset.mem_filter.mp hk).2
  have hsum_ab : (if v.1 ∈ X then a else b) + (if u.1 ∈ X then a else b) = a + b := by
    rcases hbip.mem_of_adj huv with ⟨huX, hvY⟩ | ⟨huY, hvX⟩
    · have hvX : v.1 ∉ X := fun hx ↦ Set.disjoint_left.mp hbip.disjoint hx hvY
      simp only [huX, hvX, ↓reduceIte]
      omega
    · have huX : u.1 ∉ X := fun hx ↦ Set.disjoint_left.mp hbip.disjoint hx huY
      simp only [huX, hvX, ↓reduceIte]
  omega

/-- The modified $(s, s+1)$-blow-up `randMatchBlowUp G₀ A s` of a $C_4$-free graph $G_0$ is
$B_{2s}$-free for every vertex subset $A$. -/
theorem free_bookCycleGraph_two_mul_randMatchBlowUp {V : Type*} [DecidableEq V]
    {G₀ : SimpleGraph V} (A : Finset V) (s : ℕ)
    (hfree : (SimpleGraph.cycleGraph 4).Free G₀) :
    (bookCycleGraph (2 * s)).Free (randMatchBlowUp G₀ A s) := by
  classical
  by_contra hnot
  obtain ⟨u, v, x, y, huv, hx_inj, hy_inj, _, hvx, huy, _, _, hux_adj, hxy_adj, hyv_adj⟩ :=
    exists_of_not_free_bookCycleGraph (fun hf ↦ hf hnot)
  simp only [randMatchBlowUp_adj] at huv hux_adj hxy_adj hyv_adj
  have hcollapse (k : Fin (2 * s)) : (x k).1 = v.1 ∨ (y k).1 = u.1 :=
    eq_or_eq_of_free_cycleGraph_four hfree huv.1 (hux_adj k).1 (hxy_adj k).1 (hyv_adj k).1
  let K₁ : Finset (Fin (2 * s)) := Finset.univ.filter fun k ↦ (x k).1 = v.1
  let K₂ : Finset (Fin (2 * s)) := Finset.univ.filter fun k ↦ (x k).1 ≠ v.1
  have hK_sum : K₁.card + K₂.card = 2 * s := by
    have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin (2 * s))))
      (p := fun k : Fin (2 * s) ↦ (x k).1 = v.1)
    simpa [K₁, K₂] using h
  by_cases hboth : u.1 ∈ A ∧ v.1 ∈ A
  · rcases hboth with ⟨huA, hvA⟩
    have huv_val : u.2.val ≠ v.2.val := huv.2 huA hvA
    have hu_lt : u.2.val < s + 1 := by simpa [huA] using u.2.isLt
    have hv_lt : v.2.val < s + 1 := by simpa [hvA] using v.2.isLt
    have hs_pos : 1 ≤ s := by omega
    have hK₁_le : K₁.card ≤ s - 1 := by
      have hinj : Set.InjOn (fun k : Fin (2 * s) ↦ (x k).2.val) (K₁ : Set (Fin (2 * s))) := by
        intro j hj k hk hval
        dsimp only at hval
        apply hx_inj
        have hj1 : (x j).1 = v.1 := (Finset.mem_filter.mp (Finset.mem_coe.mp hj)).2
        have hk1 : (x k).1 = v.1 := (Finset.mem_filter.mp (Finset.mem_coe.mp hk)).2
        rcases hxj : x j with ⟨xj₁, xj₂⟩
        rcases hxk : x k with ⟨xk₁, xk₂⟩
        rw [hxj] at hj1 hval
        rw [hxk] at hk1 hval
        dsimp only at hj1 hk1 hval
        subst hj1
        subst hk1
        exact Sigma.ext rfl (heq_of_eq (Fin.ext hval))
      let T₁ := ((Finset.range (s + 1)).erase u.2.val).erase v.2.val
      have hsub : K₁.image (fun k ↦ (x k).2.val) ⊆ T₁ := by
        intro m hm
        obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hm
        have hxk1 : (x k).1 = v.1 := (Finset.mem_filter.mp hk).2
        have hxkA : (x k).1 ∈ A := hxk1.symm ▸ hvA
        have hne_u : (x k).2.val ≠ u.2.val := ((hux_adj k).2 huA hxkA).symm
        have hne_v : (x k).2.val ≠ v.2.val := by
          intro heq
          apply hvx k
          rcases hv_eq : v with ⟨v₁, v₂⟩
          rcases hx_eq : x k with ⟨xk₁, xk₂⟩
          rw [hv_eq] at hxk1 heq
          rw [hx_eq] at hxk1 heq
          dsimp only at hxk1 heq
          subst hxk1
          exact Sigma.ext rfl (heq_of_eq (Fin.ext heq.symm))
        have hlt : (x k).2.val < s + 1 := by simpa [hxkA] using (x k).2.isLt
        simp only [T₁, Finset.mem_erase, Finset.mem_range]
        exact ⟨hne_v, hne_u, hlt⟩
      have hT₁_card : T₁.card = s - 1 := by
        have hv_mem : v.2.val ∈ (Finset.range (s + 1)).erase u.2.val :=
          Finset.mem_erase.mpr ⟨huv_val.symm, Finset.mem_range.mpr hv_lt⟩
        rw [Finset.card_erase_of_mem hv_mem,
          Finset.card_erase_of_mem (Finset.mem_range.mpr hu_lt), Finset.card_range]
        omega
      calc K₁.card = (K₁.image (fun k ↦ (x k).2.val)).card := (Finset.card_image_of_injOn hinj).symm
        _ ≤ T₁.card := Finset.card_le_card hsub
        _ = s - 1 := hT₁_card
    have hK₂_le : K₂.card ≤ s - 1 := by
      have hinj : Set.InjOn (fun k : Fin (2 * s) ↦ (y k).2.val) (K₂ : Set (Fin (2 * s))) := by
        intro j hj k hk hval
        dsimp only at hval
        apply hy_inj
        have hj1 : (y j).1 = u.1 :=
          (hcollapse j).resolve_left (Finset.mem_filter.mp (Finset.mem_coe.mp hj)).2
        have hk1 : (y k).1 = u.1 :=
          (hcollapse k).resolve_left (Finset.mem_filter.mp (Finset.mem_coe.mp hk)).2
        rcases hyj : y j with ⟨yj₁, yj₂⟩
        rcases hyk : y k with ⟨yk₁, yk₂⟩
        rw [hyj] at hj1 hval
        rw [hyk] at hk1 hval
        dsimp only at hj1 hk1 hval
        subst hj1
        subst hk1
        exact Sigma.ext rfl (heq_of_eq (Fin.ext hval))
      let T₂ := ((Finset.range (s + 1)).erase u.2.val).erase v.2.val
      have hsub : K₂.image (fun k ↦ (y k).2.val) ⊆ T₂ := by
        intro m hm
        obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hm
        have hyk1 : (y k).1 = u.1 := (hcollapse k).resolve_left (Finset.mem_filter.mp hk).2
        have hykA : (y k).1 ∈ A := hyk1.symm ▸ huA
        have hne_v : (y k).2.val ≠ v.2.val := (hyv_adj k).2 hykA hvA
        have hne_u : (y k).2.val ≠ u.2.val := by
          intro heq
          apply huy k
          rcases hu_eq : u with ⟨u₁, u₂⟩
          rcases hy_eq : y k with ⟨yk₁, yk₂⟩
          rw [hu_eq] at hyk1 heq
          rw [hy_eq] at hyk1 heq
          dsimp only at hyk1 heq
          subst hyk1
          exact Sigma.ext rfl (heq_of_eq (Fin.ext heq.symm))
        have hlt : (y k).2.val < s + 1 := by simpa [hykA] using (y k).2.isLt
        simp only [T₂, Finset.mem_erase, Finset.mem_range]
        exact ⟨hne_v, hne_u, hlt⟩
      have hT₂_card : T₂.card = s - 1 := by
        have hv_mem : v.2.val ∈ (Finset.range (s + 1)).erase u.2.val :=
          Finset.mem_erase.mpr ⟨huv_val.symm, Finset.mem_range.mpr hv_lt⟩
        rw [Finset.card_erase_of_mem hv_mem,
          Finset.card_erase_of_mem (Finset.mem_range.mpr hu_lt), Finset.card_range]
        omega
      calc K₂.card = (K₂.image (fun k ↦ (y k).2.val)).card := (Finset.card_image_of_injOn hinj).symm
        _ ≤ T₂.card := Finset.card_le_card hsub
        _ = s - 1 := hT₂_card
    omega
  · let F₁ := insert v (K₁.image x)
    have hv_nmem : v ∉ K₁.image x := by
      intro hm
      obtain ⟨k, _, hk⟩ := Finset.mem_image.mp hm
      exact hvx k hk.symm
    have hF₁_le : K₁.card + 1 ≤ if v.1 ∈ A then s + 1 else s := by
      have hc : F₁.card = K₁.card + 1 := by
        rw [Finset.card_insert_of_notMem hv_nmem, Finset.card_image_of_injective _ hx_inj]
      rw [← hc]
      refine card_sigma_fiber_le (w := fun z ↦ if z ∈ A then s + 1 else s) v.1 fun p hp ↦ ?_
      rcases Finset.mem_insert.mp hp with rfl | hp'
      · rfl
      · obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hp'
        exact (Finset.mem_filter.mp hk).2
    let F₂ := insert u (K₂.image y)
    have hu_nmem : u ∉ K₂.image y := by
      intro hm
      obtain ⟨k, _, hk⟩ := Finset.mem_image.mp hm
      exact huy k hk.symm
    have hF₂_le : K₂.card + 1 ≤ if u.1 ∈ A then s + 1 else s := by
      have hc : F₂.card = K₂.card + 1 := by
        rw [Finset.card_insert_of_notMem hu_nmem, Finset.card_image_of_injective _ hy_inj]
      rw [← hc]
      refine card_sigma_fiber_le (w := fun z ↦ if z ∈ A then s + 1 else s) u.1 fun p hp ↦ ?_
      rcases Finset.mem_insert.mp hp with rfl | hp'
      · rfl
      · obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hp'
        exact (hcollapse k).resolve_left (Finset.mem_filter.mp hk).2
    have hcap : (if v.1 ∈ A then s + 1 else s) + (if u.1 ∈ A then s + 1 else s) ≤ 2 * s + 1 := by
      by_cases huA : u.1 ∈ A <;> by_cases hvA : v.1 ∈ A
      · exact absurd ⟨huA, hvA⟩ hboth
      all_goals simp only [huA, hvA, ↓reduceIte]; omega
    omega

end BlowUpFree

/-! ### Subset Averaging and Optimization for Even $t = 2s$ -/

section EvenOptimization

/-- Averaging `randMatchBlowUp G₀ A s` over all $k$-element subsets $A \subseteq V$ yields a subset
$A$ of size $k$ with at least the expected number of edges. -/
theorem exists_subset_card_edgeFinset_randMatchBlowUp_ge {V : Type*} [Fintype V]
    [DecidableEq V] (G₀ : SimpleGraph V) [DecidableRel G₀.Adj] {k : ℕ}
    (hk : k ≤ Fintype.card V) (s : ℕ) :
    ∃ A : Finset V, A.card = k ∧
      ((Fintype.card V).choose k * s ^ 2 +
          ((Fintype.card V).choose k - (Fintype.card V - 2).choose k) * s) *
        #G₀.edgeFinset ≤
      (Fintype.card V).choose k * #(randMatchBlowUp G₀ A s).edgeFinset := by
  let S : Finset (Finset V) := (Finset.univ : Finset V).powersetCard k
  have hS_card : S.card = (Fintype.card V).choose k := by
    simp [S]
  have hS_pos : 0 < S.card := by
    rw [hS_card]
    exact Nat.choose_pos hk
  have hhit : ∀ e ∈ G₀.edgeFinset,
      (S.filter fun A ↦ ∃ u ∈ e, u ∈ A).card =
        (Fintype.card V).choose k - (Fintype.card V - 2).choose k := by
    intro e he
    induction e using Sym2.ind with
    | _ u v =>
      have hadj : G₀.Adj u v := G₀.mem_edgeSet.mp (SimpleGraph.mem_edgeFinset.mp he)
      have huv : u ≠ v := hadj.ne
      have hpart := Finset.card_filter_add_card_filter_not (s := S)
        (p := fun A : Finset V ↦ ∃ w ∈ s(u, v), w ∈ A)
      have hmiss : (S.filter fun A ↦ ¬ ∃ w ∈ s(u, v), w ∈ A) =
          (((Finset.univ : Finset V).erase u).erase v).powersetCard k := by
        ext A
        simp only [S, Finset.mem_filter, Finset.mem_powersetCard,
          Sym2.mem_iff, Finset.subset_iff, Finset.mem_erase, Finset.mem_univ, imp_true_iff,
          true_and, and_true]
        constructor
        · rintro ⟨hcard, hno⟩
          refine ⟨fun x hx ↦ ⟨fun hxv ↦ hno ⟨v, Or.inr rfl, hxv ▸ hx⟩,
            fun hxu ↦ hno ⟨u, Or.inl rfl, hxu ▸ hx⟩⟩, hcard⟩
        · rintro ⟨hsub, hcard⟩
          refine ⟨hcard, ?_⟩
          rintro ⟨w, rfl | rfl, hwA⟩
          · exact (hsub hwA).2 rfl
          · exact (hsub hwA).1 rfl
      have hmiss_card : (S.filter fun A ↦ ¬ ∃ w ∈ s(u, v), w ∈ A).card =
          (Fintype.card V - 2).choose k := by
        rw [hmiss, Finset.card_powersetCard]
        have hv_mem : v ∈ (Finset.univ : Finset V).erase u :=
          Finset.mem_erase.mpr ⟨huv.symm, Finset.mem_univ v⟩
        rw [Finset.card_erase_of_mem hv_mem, Finset.card_erase_of_mem (Finset.mem_univ u),
          Finset.card_univ, Nat.sub_sub]
      rw [hmiss_card, hS_card] at hpart
      omega
  have hsum_edges : ∑ A ∈ S, #(randMatchBlowUp G₀ A s).edgeFinset =
      ((Fintype.card V).choose k * s ^ 2 +
        ((Fintype.card V).choose k - (Fintype.card V - 2).choose k) * s) * #G₀.edgeFinset := by
    simp_rw [card_edgeFinset_randMatchBlowUp, Finset.sum_add_distrib, Finset.sum_const, hS_card,
      smul_eq_mul, ← Finset.mul_sum]
    have hswap : (∑ A ∈ S, #(G₀.edgeFinset.filter fun e ↦ ∃ u ∈ e, u ∈ A)) =
        ∑ e ∈ G₀.edgeFinset, #(S.filter fun A ↦ ∃ u ∈ e, u ∈ A) := by
      simp_rw [Finset.card_filter]
      exact Finset.sum_comm
    rw [hswap, Finset.sum_congr rfl hhit, Finset.sum_const, smul_eq_mul]
    ring
  by_contra! hlt
  have hsum_lt : ∑ A ∈ S, (Fintype.card V).choose k * #(randMatchBlowUp G₀ A s).edgeFinset <
      ∑ _A ∈ S, ((Fintype.card V).choose k * s ^ 2 +
        ((Fintype.card V).choose k - (Fintype.card V - 2).choose k) * s) * #G₀.edgeFinset := by
    refine Finset.sum_lt_sum_of_nonempty (Finset.card_pos.mp hS_pos) fun A hA ↦ ?_
    exact hlt A (Finset.mem_powersetCard.mp hA).2
  rw [← Finset.mul_sum, hsum_edges, Finset.sum_const, hS_card, smul_eq_mul] at hsum_lt
  exact lt_irrefl _ hsum_lt

/-- Optimal leading coefficient for $\mathrm{ex}(n, B_{2s})$ obtained by maximizing
$f_s(p) = \frac{s^2 + s(2p - p^2)}{2(s + p)^{3/2}}$ over $p \in [0, 1]$:
$$\frac{2s(s + 1)(\sqrt{4s^2 + 5s + 1} - 2s - 1)}{(\sqrt{4s^2 + 5s + 1} - s - 1)^{3/2}}.$$ -/
noncomputable def evenBookLowerCoeff (s : ℕ) : ℝ :=
  2 * (s : ℝ) * ((s : ℝ) + 1) *
    (Real.sqrt (4 * (s : ℝ) ^ 2 + 5 * (s : ℝ) + 1) - 2 * (s : ℝ) - 1) /
    (Real.sqrt (4 * (s : ℝ) ^ 2 + 5 * (s : ℝ) + 1) - (s : ℝ) - 1) ^ ((3 : ℝ) / 2)

lemma evenBookLowerCoeff_def (s : ℕ) :
    evenBookLowerCoeff s =
      2 * (s : ℝ) * ((s : ℝ) + 1) *
        (Real.sqrt (4 * (s : ℝ) ^ 2 + 5 * (s : ℝ) + 1) - 2 * (s : ℝ) - 1) /
        (Real.sqrt (4 * (s : ℝ) ^ 2 + 5 * (s : ℝ) + 1) - (s : ℝ) - 1) ^ ((3 : ℝ) / 2) := by
  unfold evenBookLowerCoeff
  rfl

private lemma optParam_quadratic {s : ℕ} :
    let p₀ : ℝ := Real.sqrt (4 * (s : ℝ) ^ 2 + 5 * (s : ℝ) + 1) - 2 * (s : ℝ) - 1
    p₀ ^ 2 + (4 * (s : ℝ) + 2) * p₀ = (s : ℝ) := by
  intro p₀
  have hrad_nn : 0 ≤ 4 * (s : ℝ) ^ 2 + 5 * (s : ℝ) + 1 := by positivity
  have hsq : (p₀ + 2 * (s : ℝ) + 1) ^ 2 = 4 * (s : ℝ) ^ 2 + 5 * (s : ℝ) + 1 := by
    have heq : p₀ + 2 * (s : ℝ) + 1 = Real.sqrt (4 * (s : ℝ) ^ 2 + 5 * (s : ℝ) + 1) := by
      dsimp only [p₀]
      ring
    rw [heq, Real.sq_sqrt hrad_nn]
  linear_combination hsq

/-- For every $s \ge 1$, the optimal parameter $p_0 = \sqrt{4s^2 + 5s + 1} - 2s - 1$ lies strictly
between $0$ and $1$. -/
theorem evenBookOptParam_mem_Ioo {s : ℕ} (hs : 1 ≤ s) :
    Real.sqrt (4 * (s : ℝ) ^ 2 + 5 * (s : ℝ) + 1) - 2 * (s : ℝ) - 1 ∈ Set.Ioo (0 : ℝ) 1 := by
  have hsR : (1 : ℝ) ≤ (s : ℝ) := Nat.one_le_cast.mpr hs
  set R : ℝ := Real.sqrt (4 * (s : ℝ) ^ 2 + 5 * (s : ℝ) + 1)
  have hlo : 2 * (s : ℝ) + 1 < R := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ 2 * (s : ℝ) + 1)]
    exact Real.sqrt_lt_sqrt (by positivity) (by nlinarith)
  have hhi : R < 2 * (s : ℝ) + 2 := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ 2 * (s : ℝ) + 2)]
    exact Real.sqrt_lt_sqrt (by positivity) (by nlinarith)
  exact ⟨by linarith, by linarith⟩

/-- Evaluating $f_s(p) = \frac{s^2 + s(2p - p^2)}{2(s + p)^{3/2}}$ at
$p_0 = \sqrt{4s^2 + 5s + 1} - 2s - 1$ yields `evenBookLowerCoeff s`. -/
theorem evenBookObj_at_optParam {s : ℕ} (hs : 1 ≤ s) :
    let p₀ : ℝ := Real.sqrt (4 * (s : ℝ) ^ 2 + 5 * (s : ℝ) + 1) - 2 * (s : ℝ) - 1
    ((s : ℝ) ^ 2 + (s : ℝ) * (2 * p₀ - p₀ ^ 2)) / (2 * ((s : ℝ) + p₀) ^ ((3 : ℝ) / 2)) =
      evenBookLowerCoeff s := by
  have hsR : (1 : ℝ) ≤ (s : ℝ) := Nat.one_le_cast.mpr hs
  intro p₀
  have hp₀_quad : p₀ ^ 2 + (4 * (s : ℝ) + 2) * p₀ = (s : ℝ) := optParam_quadratic
  have hnum : (s : ℝ) ^ 2 + (s : ℝ) * (2 * p₀ - p₀ ^ 2) = 4 * (s : ℝ) * ((s : ℝ) + 1) * p₀ := by
    linear_combination -(s : ℝ) * hp₀_quad
  have hden : (s : ℝ) + p₀ = Real.sqrt (4 * (s : ℝ) ^ 2 + 5 * (s : ℝ) + 1) - (s : ℝ) - 1 := by
    dsimp only [p₀]
    ring
  have hp₀_pos : 0 < p₀ := (evenBookOptParam_mem_Ioo hs).1
  have hsp₀_pos : 0 < (s : ℝ) + p₀ := by linarith
  have hrpow_ne : ((s : ℝ) + p₀) ^ ((3 : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos hsp₀_pos _).ne'
  have hcoeff : evenBookLowerCoeff s =
      2 * (s : ℝ) * ((s : ℝ) + 1) * p₀ / ((s : ℝ) + p₀) ^ ((3 : ℝ) / 2) := by
    rw [evenBookLowerCoeff_def, ← hden]
  rw [hcoeff, hnum]
  field_simp [hrpow_ne]
  ring

/-- For $s \ge 1$, $f_s(p) = \frac{s^2 + s(2p - p^2)}{2(s + p)^{3/2}}$ attains its global maximum
on $[0, 1]$ at `evenBookLowerCoeff s`. -/
theorem evenBookObj_le_evenBookLowerCoeff {s : ℕ} (hs : 1 ≤ s) :
    ∀ p ∈ Set.Icc (0 : ℝ) 1,
      ((s : ℝ) ^ 2 + (s : ℝ) * (2 * p - p ^ 2)) / (2 * ((s : ℝ) + p) ^ ((3 : ℝ) / 2)) ≤
        evenBookLowerCoeff s := by
  intro p hp
  rcases hp with ⟨hp0, hp1⟩
  have hsR : (1 : ℝ) ≤ (s : ℝ) := Nat.one_le_cast.mpr hs
  set p₀ : ℝ := Real.sqrt (4 * (s : ℝ) ^ 2 + 5 * (s : ℝ) + 1) - 2 * (s : ℝ) - 1
  have hp₀_mem : p₀ ∈ Set.Ioo (0 : ℝ) 1 := evenBookOptParam_mem_Ioo hs
  have hp₀_pos : 0 < p₀ := hp₀_mem.1
  have hp₀_quad : p₀ ^ 2 + (4 * (s : ℝ) + 2) * p₀ = (s : ℝ) := optParam_quadratic
  set A : ℝ := (s : ℝ) + p₀
  have hobj : ((s : ℝ) ^ 2 + (s : ℝ) * (2 * p₀ - p₀ ^ 2)) / (2 * A ^ ((3 : ℝ) / 2)) =
      evenBookLowerCoeff s := evenBookObj_at_optParam hs
  clear_value p₀
  have hp₀_lt_quarter : p₀ < 1 / 4 := by
    nlinarith [sq_nonneg p₀]
  set B : ℝ := 4 * ((s : ℝ) + 1) * p₀
  set C : ℝ := 2 * (1 - p₀)
  set δ : ℝ := p - p₀
  have hA_gt1 : 1 < A := by dsimp only [A]; linarith
  have hB_gt1 : 1 < B := by
    have h1 : (s : ℝ) < (4 * (s : ℝ) + 3) * p₀ := by
      nlinarith [hp₀_quad, hp₀_pos, hp₀_lt_quarter]
    have h2 : 4 * (s : ℝ) + 3 < (4 * (s : ℝ) + 3) * B := by
      dsimp only [B]
      nlinarith
    nlinarith
  have hCA : 2 * C * A = 3 * B := by
    dsimp only [A, B, C]
    linear_combination -4 * hp₀_quad
  have hrew_p : (s : ℝ) + 2 * p - p ^ 2 = B + C * δ - δ ^ 2 := by
    dsimp only [B, C, δ]
    linear_combination -hp₀_quad
  have hrew_sp : (s : ℝ) + p = A + δ := by
    dsimp only [A, δ]
    ring
  have hδ_lo : -1 / 4 ≤ δ := by dsimp only [δ]; linarith
  have hδ_hi : δ ≤ 1 := by dsimp only [δ]; linarith
  have hnum0 : (s : ℝ) ^ 2 + (s : ℝ) * (2 * p₀ - p₀ ^ 2) = (s : ℝ) * B := by
    dsimp only [B]
    linear_combination -(s : ℝ) * hp₀_quad
  clear_value A B C δ
  have hA_pos : 0 < A := by linarith
  have hB_pos : 0 < B := by linarith
  have hident : 4 * (B ^ 2 * (A + δ) ^ 3 - (B + C * δ - δ ^ 2) ^ 2 * A ^ 3) =
      δ ^ 2 * ((3 * A * B ^ 2 + 8 * A ^ 3 * B) +
        4 * (B ^ 2 + 3 * A ^ 2 * B) * δ - 4 * A ^ 3 * δ ^ 2) := by
    linear_combination
      (-4 * B * A ^ 2 * δ - A * δ ^ 2 * (2 * C * A + 3 * B) + 4 * A ^ 2 * δ ^ 3) * hCA
  have hQ_nn : 0 ≤ (3 * A * B ^ 2 + 8 * A ^ 3 * B) +
      4 * (B ^ 2 + 3 * A ^ 2 * B) * δ - 4 * A ^ 3 * δ ^ 2 := by
    by_cases hδ0 : 0 ≤ δ
    · have hδ_sq : δ ^ 2 ≤ 1 := by nlinarith
      have ht1 : 0 ≤ 3 * A * B ^ 2 + 4 * (B ^ 2 + 3 * A ^ 2 * B) * δ := by positivity
      have ht2 : 0 ≤ 4 * A ^ 3 * (2 * B - δ ^ 2) :=
        mul_nonneg (by positivity) (by linarith)
      linarith
    · push Not at hδ0
      have hδ_sq : δ ^ 2 ≤ 1 / 16 := by nlinarith
      have ht1 : 0 ≤ B ^ 2 * (3 * A + 4 * δ) :=
        mul_nonneg (sq_nonneg B) (by linarith)
      have ht2 : 0 ≤ 4 * A ^ 2 * (A * (B - δ ^ 2) + B * (A + 3 * δ)) := by
        refine mul_nonneg (by positivity) (add_nonneg ?_ ?_)
        · exact mul_nonneg hA_pos.le (by linarith)
        · exact mul_nonneg hB_pos.le (by linarith)
      linarith
  have hpoly_le : ((s : ℝ) + 2 * p - p ^ 2) ^ 2 * A ^ 3 ≤ B ^ 2 * ((s : ℝ) + p) ^ 3 := by
    rw [hrew_p, hrew_sp]
    have hprod_nn : 0 ≤ δ ^ 2 * ((3 * A * B ^ 2 + 8 * A ^ 3 * B) +
        4 * (B ^ 2 + 3 * A ^ 2 * B) * δ - 4 * A ^ 3 * δ ^ 2) :=
      mul_nonneg (sq_nonneg δ) hQ_nn
    linarith
  rw [← hobj]
  have hnump :
      (s : ℝ) ^ 2 + (s : ℝ) * (2 * p - p ^ 2) = (s : ℝ) * ((s : ℝ) + 2 * p - p ^ 2) := by
    ring
  have hsp_pos : 0 < (s : ℝ) + p := by linarith
  have hrpow_p_sq : (((s : ℝ) + p) ^ ((3 : ℝ) / 2)) ^ 2 = ((s : ℝ) + p) ^ 3 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hsp_pos.le,
      show ((3 : ℝ) / 2) * (2 : ℕ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have hrpow_0_sq : (A ^ ((3 : ℝ) / 2)) ^ 2 = A ^ 3 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hA_pos.le,
      show ((3 : ℝ) / 2) * (2 : ℕ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have hrhs_pos :
      0 ≤ ((s : ℝ) ^ 2 + (s : ℝ) * (2 * p₀ - p₀ ^ 2)) / (2 * A ^ ((3 : ℝ) / 2)) := by
    rw [hnum0]
    positivity
  refine le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) hrhs_pos ?_
  rw [div_pow, div_pow, mul_pow, mul_pow, hrpow_p_sq, hrpow_0_sq, hnump, hnum0,
    div_le_div_iff₀ (by positivity) (by positivity)]
  have hmul := mul_le_mul_of_nonneg_left hpoly_le (by positivity : 0 ≤ 4 * (s : ℝ) ^ 2)
  linarith

end EvenOptimization

/-! ### Padding Helpers and Asymptotic Lower Bounds -/

section Asymptotics

private lemma bookCycleGraph_forall_exists_adj (t : ℕ) (p : Fin 2 × Fin (t + 1)) :
    ∃ q : Fin 2 × Fin (t + 1), (bookCycleGraph t).Adj p q := by
  refine ⟨(1 - p.1, p.2), bookCycleGraph_adj.mpr (Or.inl ⟨?_, rfl⟩)⟩
  rcases p with ⟨i, _⟩
  dsimp only
  fin_cases i <;> decide

private lemma free_bookCycleGraph_map {V W : Type*} {H : SimpleGraph V} {t : ℕ}
    (φ : V ↪ W) (hfree : (bookCycleGraph t).Free H) :
    (bookCycleGraph t).Free (H.map φ) := by
  rintro ⟨c⟩
  have himg : ∀ p : Fin 2 × Fin (t + 1), ∃ v : V, φ v = c p := fun p ↦ by
    obtain ⟨q, hpq⟩ := bookCycleGraph_forall_exists_adj t p
    obtain ⟨v, _, _, hv, _⟩ := (SimpleGraph.map_adj φ H _ _).mp (c.toHom.map_adj hpq)
    exact ⟨v, hv⟩
  choose g hg using himg
  refine hfree ⟨{
    toHom := {
      toFun := g
      map_rel' := fun {a b} hab ↦ by
        obtain ⟨v, v', hvv', hv, hv'⟩ := (SimpleGraph.map_adj φ H _ _).mp (c.toHom.map_adj hab)
        rw [← φ.injective (hv.trans (hg a).symm), ← φ.injective (hv'.trans (hg b).symm)]
        exact hvv' }
    injective' := fun a b (hab : g a = g b) ↦ c.injective (by
      change c a = c b
      rw [← hg a, ← hg b, hab]) }⟩

private lemma card_edgeFinset_le_extremalNumber_of_card_le {W : Type*} [Fintype W]
    {H : SimpleGraph W} [DecidableRel H.Adj] {t n : ℕ}
    (hfree : (bookCycleGraph t).Free H) (hc : Fintype.card W ≤ n) :
    #H.edgeFinset ≤ SimpleGraph.extremalNumber n (bookCycleGraph t) := by
  classical
  let φ : W ↪ Fin n := (Fintype.equivFinOfCardEq rfl).toEmbedding.trans (Fin.castLEEmb hc)
  let H' : SimpleGraph (Fin n) := H.map φ
  have hfree' : (bookCycleGraph t).Free H' := free_bookCycleGraph_map φ hfree
  have hedges : #H.edgeFinset ≤ #H'.edgeFinset := by
    rw [← H.card_edgeSet, ← H'.card_edgeSet]
    exact Fintype.card_le_of_injective _ (SimpleGraph.Embedding.map φ H).mapEdgeSet.injective
  have hex : #H'.edgeFinset ≤ SimpleGraph.extremalNumber n (bookCycleGraph t) := by
    simpa [Fintype.card_fin] using SimpleGraph.card_edgeFinset_le_extremalNumber hfree'
  exact hedges.trans hex

private lemma card_edgeFinset_le_bipartiteExtremalNumber_of_card_le {W : Type*} [Fintype W]
    {H : SimpleGraph W} [DecidableRel H.Adj] {t n : ℕ}
    (hbip : H.IsBipartite) (hfree : (bookCycleGraph t).Free H) (hc : Fintype.card W ≤ n) :
    #H.edgeFinset ≤ SimpleGraph.bipartiteExtremalNumber n (bookCycleGraph t) := by
  classical
  let φ : W ↪ Fin n := (Fintype.equivFinOfCardEq rfl).toEmbedding.trans (Fin.castLEEmb hc)
  let H' : SimpleGraph (Fin n) := H.map φ
  obtain ⟨X, Y, hXY⟩ := hbip.exists_isBipartiteWith
  have hbip' : H'.IsBipartite := by
    refine SimpleGraph.IsBipartiteWith.isBipartite (s := φ '' X) (t := φ '' Y) ⟨?_, ?_⟩
    · rw [Set.disjoint_left]
      rintro _ ⟨a, haX, rfl⟩ ⟨b, hbY, hab⟩
      exact Set.disjoint_left.mp hXY.disjoint haX (φ.injective hab ▸ hbY)
    · intro u v huv
      rw [SimpleGraph.map_adj] at huv
      obtain ⟨a, b, hab, rfl, rfl⟩ := huv
      rcases hXY.mem_of_adj hab with ⟨haX, hbY⟩ | ⟨haY, hbX⟩
      · exact Or.inl ⟨⟨a, haX, rfl⟩, ⟨b, hbY, rfl⟩⟩
      · exact Or.inr ⟨⟨a, haY, rfl⟩, ⟨b, hbX, rfl⟩⟩
  have hfree' : (bookCycleGraph t).Free H' := free_bookCycleGraph_map φ hfree
  have hedges : #H.edgeFinset ≤ #H'.edgeFinset := by
    rw [← H.card_edgeSet, ← H'.card_edgeSet]
    exact Fintype.card_le_of_injective _ (SimpleGraph.Embedding.map φ H).mapEdgeSet.injective
  have hex : #H'.edgeFinset ≤ SimpleGraph.bipartiteExtremalNumber n (bookCycleGraph t) :=
    SimpleGraph.card_edgeFinset_le_bipartiteExtremalNumber (Fintype.card_fin n) hbip' hfree'
  exact hedges.trans hex

private lemma tendsto_nat_div_cast_div {d : ℕ} (hd : 1 ≤ d) :
    Tendsto (fun n : ℕ ↦ ((n / d : ℕ) : ℝ) / (n : ℝ)) atTop (𝓝 (1 / (d : ℝ))) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hzero : Tendsto (fun n : ℕ ↦ ((d : ℝ) - 1) / ((d : ℝ) * (n : ℝ))) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.const_mul_atTop hd_pos)
  have hlo : Tendsto (fun n : ℕ ↦ 1 / (d : ℝ) - ((d : ℝ) - 1) / ((d : ℝ) * (n : ℝ)))
      atTop (𝓝 (1 / (d : ℝ))) := by
    simpa using tendsto_const_nhds.sub hzero
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hnat : n ≤ d * (n / d) + (d - 1) := by
      have hmod := Nat.div_add_mod n d
      have hlt := Nat.mod_lt n (by omega : 0 < d)
      omega
    have hcast : (n : ℝ) ≤ (d : ℝ) * ((n / d : ℕ) : ℝ) + ((d : ℝ) - 1) := by
      have h1 : (n : ℝ) ≤ ((d * (n / d) + (d - 1) : ℕ) : ℝ) := Nat.cast_le.mpr hnat
      rwa [Nat.cast_add, Nat.cast_mul, Nat.cast_sub hd, Nat.cast_one] at h1
    have hrew : 1 / (d : ℝ) - ((d : ℝ) - 1) / ((d : ℝ) * (n : ℝ)) =
        ((n : ℝ) - ((d : ℝ) - 1)) / ((d : ℝ) * (n : ℝ)) := by
      field_simp [hd_pos.ne', hn_pos.ne']
    rw [hrew, div_le_div_iff₀ (mul_pos hd_pos hn_pos) hn_pos]
    nlinarith
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hcast : (d : ℝ) * ((n / d : ℕ) : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast Nat.mul_div_le n d
    rw [div_le_div_iff₀ hn_pos hd_pos]
    linarith

private lemma cycleGraph_four_ne_bot : (SimpleGraph.cycleGraph 4) ≠ ⊥ := by
  intro h
  have hadj : (SimpleGraph.cycleGraph 4).Adj 0 1 := by decide
  rw [h] at hadj
  exact hadj

/-- Uniform blow-up lower bound on $\mathrm{ex}(n, B_t)$ for every $t \ge 1$:
$\mathrm{ex}(n, B_t) \ge \frac{\sqrt{\lfloor(t+1)/2\rfloor}}{2} (1 - \varepsilon) n^{3/2}$
eventually. -/
theorem eventually_extremalNumber_bookCycleGraph_ge_blowUp {t : ℕ} (ht : 1 ≤ t)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in Filter.atTop,
      (Real.sqrt (((t + 1) / 2 : ℕ) : ℝ) / 2) * (1 - ε) * (n : ℝ) ^ ((3 : ℝ) / 2) ≤
        (SimpleGraph.extremalNumber n (bookCycleGraph t) : ℝ) := by
  set s : ℕ := (t + 1) / 2
  have hs1 : 1 ≤ s := Nat.div_pos (Nat.succ_le_succ ht) (by decide)
  have h2s : 2 * s ≤ t + 1 := Nat.mul_div_le (t + 1) 2
  have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr hs1
  have hdiv_atTop : Tendsto (fun n : ℕ ↦ n / s) atTop atTop :=
    tendsto_atTop_atTop.mpr fun N ↦ ⟨N * s, fun n hn ↦ (Nat.le_div_iff_mul_le hs1).mpr hn⟩
  have hex_lim := SimpleGraph.tendsto_extremalNumber_cycleGraph_four_div_rpow.comp hdiv_atTop
  have hrat_lim := (tendsto_nat_div_cast_div hs1).rpow_const (p := (3 : ℝ) / 2) (by right; norm_num)
  have hprod_lim : Tendsto
      (fun n : ℕ ↦ (s : ℝ) ^ 2 *
        ((SimpleGraph.extremalNumber (n / s) (SimpleGraph.cycleGraph 4) : ℝ) /
          ((n / s : ℕ) : ℝ) ^ ((3 : ℝ) / 2)) *
        (((n / s : ℕ) : ℝ) / (n : ℝ)) ^ ((3 : ℝ) / 2))
      atTop (𝓝 ((s : ℝ) ^ 2 * (1 / 2) * (1 / (s : ℝ)) ^ ((3 : ℝ) / 2))) :=
    (tendsto_const_nhds.mul hex_lim).mul hrat_lim
  have hconst_eq : (s : ℝ) ^ 2 * (1 / 2) * (1 / (s : ℝ)) ^ ((3 : ℝ) / 2) =
      Real.sqrt (s : ℝ) / 2 := by
    have hrpow : (1 / (s : ℝ)) ^ ((3 : ℝ) / 2) = 1 / ((s : ℝ) * Real.sqrt (s : ℝ)) := by
      rw [one_div, Real.inv_rpow hs_pos.le, Real.sqrt_eq_rpow,
        show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num, Real.rpow_add hs_pos, Real.rpow_one,
        inv_eq_one_div]
    have hsq : Real.sqrt (s : ℝ) ^ 2 = (s : ℝ) := Real.sq_sqrt hs_pos.le
    have hsq_ne : Real.sqrt (s : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hs_pos).ne'
    rw [hrpow]
    field_simp [hs_pos.ne', hsq_ne]
    ring_nf
    rw [hsq]
  rw [hconst_eq] at hprod_lim
  have hlt : (Real.sqrt (s : ℝ) / 2) * (1 - ε) < Real.sqrt (s : ℝ) / 2 := by
    have hc_pos : 0 < Real.sqrt (s : ℝ) / 2 := by positivity
    nlinarith
  filter_upwards [eventually_ge_atTop s, hprod_lim.eventually (lt_mem_nhds hlt)] with n hns hlim
  have hm_pos : 0 < n / s := Nat.div_pos hns hs1
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hmR_pos : (0 : ℝ) < ((n / s : ℕ) : ℝ) := Nat.cast_pos.mpr hm_pos
  obtain ⟨G₁, _, hG₁⟩ :=
    SimpleGraph.exists_isExtremal_free (V := Fin (n / s)) cycleGraph_four_ne_bot
  rw [SimpleGraph.isExtremal_free_iff, Fintype.card_fin] at hG₁
  have hfree_bu : (bookCycleGraph t).Free (blowUp G₁ s) := free_bookCycleGraph_blowUp hG₁.1 h2s
  have hcard_bu : Fintype.card (Fin (n / s) × Fin s) ≤ n := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    exact Nat.div_mul_le_self n s
  have hge_nat : s ^ 2 * SimpleGraph.extremalNumber (n / s) (SimpleGraph.cycleGraph 4) ≤
      SimpleGraph.extremalNumber n (bookCycleGraph t) := by
    rw [← hG₁.2, ← card_edgeFinset_blowUp]
    exact card_edgeFinset_le_extremalNumber_of_card_le hfree_bu hcard_bu
  have hge_real : ((s : ℝ) ^ 2 *
      (SimpleGraph.extremalNumber (n / s) (SimpleGraph.cycleGraph 4) : ℝ)) ≤
      (SimpleGraph.extremalNumber n (bookCycleGraph t) : ℝ) := by
    exact_mod_cast hge_nat
  have hrew : (s : ℝ) ^ 2 *
      ((SimpleGraph.extremalNumber (n / s) (SimpleGraph.cycleGraph 4) : ℝ) /
        ((n / s : ℕ) : ℝ) ^ ((3 : ℝ) / 2)) *
      (((n / s : ℕ) : ℝ) / (n : ℝ)) ^ ((3 : ℝ) / 2) * (n : ℝ) ^ ((3 : ℝ) / 2) =
      (s : ℝ) ^ 2 * (SimpleGraph.extremalNumber (n / s) (SimpleGraph.cycleGraph 4) : ℝ) := by
    rw [Real.div_rpow hmR_pos.le hn_pos.le]
    have hmr_ne : (((n / s : ℕ) : ℝ) ^ ((3 : ℝ) / 2)) ≠ 0 := (Real.rpow_pos_of_pos hmR_pos _).ne'
    have hnr_ne : ((n : ℝ) ^ ((3 : ℝ) / 2)) ≠ 0 := (Real.rpow_pos_of_pos hn_pos _).ne'
    field_simp [hmr_ne, hnr_ne]
  have hrpow_pos : 0 < (n : ℝ) ^ ((3 : ℝ) / 2) := Real.rpow_pos_of_pos hn_pos _
  have hmul := mul_lt_mul_of_pos_right hlim hrpow_pos
  rw [hrew] at hmul
  linarith

/-- Odd-$t$ asymptotic lower bound on $\mathrm{ex}(n, B_t)$: for odd $t \ge 1$ and
$\varepsilon > 0$,
$\mathrm{ex}(n, B_t) \ge \frac{\sqrt{(t+1)/2}}{2} (1 - \varepsilon) n^{3/2}$
eventually. -/
theorem eventually_extremalNumber_bookCycleGraph_ge_odd {t : ℕ} (ht : 1 ≤ t) (hodd : Odd t)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in Filter.atTop,
      (Real.sqrt (((t : ℝ) + 1) / 2) / 2) * (1 - ε) * (n : ℝ) ^ ((3 : ℝ) / 2) ≤
        (SimpleGraph.extremalNumber n (bookCycleGraph t) : ℝ) := by
  have hdiv : (((t + 1) / 2 : ℕ) : ℝ) = ((t : ℝ) + 1) / 2 := by
    obtain ⟨k, rfl⟩ := hodd
    have hnat : (2 * k + 1 + 1) / 2 = k + 1 := by omega
    rw [hnat]
    push_cast
    ring
  simpa only [hdiv] using eventually_extremalNumber_bookCycleGraph_ge_blowUp ht hε

private lemma choose_mul_succ_eq {n k : ℕ} (hk : k ≤ n) :
    n.choose k * (n + 1) = (n + 1).choose k * (n + 1 - k) := by
  rcases k with _ | j
  · simp
  · have hstep : n.choose j * (n - j) = n.choose (j + 1) * (j + 1) :=
      (Nat.choose_succ_right_eq n j).symm
    calc n.choose (j + 1) * (n + 1)
        = n.choose (j + 1) * (j + 1) + n.choose (j + 1) * (n - j) := by
            rw [← mul_add, show j + 1 + (n - j) = n + 1 by omega]
      _ = n.choose j * (n - j) + n.choose (j + 1) * (n - j) := by rw [hstep]
      _ = (n.choose j + n.choose (j + 1)) * (n - j) := (add_mul _ _ _).symm
      _ = (n + 1).choose (j + 1) * (n + 1 - (j + 1)) := by
            rw [Nat.choose_succ_succ, Nat.add_sub_add_right]

private lemma choose_sub_two_mul {m k : ℕ} (hkm : k + 2 ≤ m) :
    (m - 2).choose k * (m * (m - 1)) = m.choose k * ((m - k) * (m - k - 1)) := by
  obtain ⟨r, rfl⟩ : ∃ r, m = r + 2 := ⟨m - 2, by omega⟩
  have hkr : k ≤ r := by omega
  have hkr1 : k ≤ r + 1 := by omega
  have h1 := choose_mul_succ_eq hkr
  have h2 := choose_mul_succ_eq hkr1
  have hr2 : r + 2 - 2 = r := by omega
  have hr1 : r + 2 - 1 = r + 1 := by omega
  have hsub : r + 2 - k - 1 = r + 1 - k := by omega
  rw [hr2, hr1, hsub]
  calc r.choose k * ((r + 2) * (r + 1))
      = (r.choose k * (r + 1)) * (r + 2) := by ring
    _ = ((r + 1).choose k * (r + 1 - k)) * (r + 2) := by rw [h1]
    _ = ((r + 1).choose k * (r + 2)) * (r + 1 - k) := by ring
    _ = ((r + 2).choose k * (r + 2 - k)) * (r + 1 - k) := by rw [h2]
    _ = (r + 2).choose k * ((r + 2 - k) * (r + 1 - k)) := by ring

/-- Even-$t$ asymptotic lower bound on $\mathrm{ex}(n, B_{2s})$: for $s \ge 1$ and
$\varepsilon > 0$, $\mathrm{ex}(n, B_{2s}) \ge c_s (1 - \varepsilon) n^{3/2}$ eventually, where
$c_s = \mathrm{evenBookLowerCoeff}(s)$. -/
theorem eventually_extremalNumber_bookCycleGraph_ge_even {s : ℕ} (hs : 1 ≤ s)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in Filter.atTop,
      evenBookLowerCoeff s * (1 - ε) * (n : ℝ) ^ ((3 : ℝ) / 2) ≤
        (SimpleGraph.extremalNumber n (bookCycleGraph (2 * s)) : ℝ) := by
  set p₀ : ℝ := Real.sqrt (4 * (s : ℝ) ^ 2 + 5 * (s : ℝ) + 1) - 2 * (s : ℝ) - 1
  have hsR : (1 : ℝ) ≤ (s : ℝ) := Nat.one_le_cast.mpr hs
  have hp₀_mem := evenBookOptParam_mem_Ioo hs
  have hp₀_pos : 0 < p₀ := hp₀_mem.1
  have hp₀_lt1 : p₀ < 1 := hp₀_mem.2
  set α : ℝ := (s : ℝ) + p₀
  have hα_pos : 0 < α := by dsimp only [α]; linarith
  let m : ℕ → ℕ := fun n ↦ ⌊(n : ℝ) / α⌋₊
  let k : ℕ → ℕ := fun n ↦ ⌊p₀ * (m n : ℝ)⌋₊
  have hm_atTop : Tendsto m atTop atTop := by
    refine tendsto_atTop_atTop.mpr fun N ↦ ⟨⌈(N : ℝ) * α⌉₊, fun n hn ↦ ?_⟩
    have hnR : (N : ℝ) * α ≤ (n : ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr hn)
    exact Nat.le_floor ((le_div_iff₀ hα_pos).mpr hnR)
  have hm_rat : Tendsto (fun n : ℕ ↦ (m n : ℝ) / (n : ℝ)) atTop (𝓝 (1 / α)) := by
    have hzero : Tendsto (fun n : ℕ ↦ 1 / (n : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have hlo : Tendsto (fun n : ℕ ↦ 1 / α - 1 / (n : ℝ)) atTop (𝓝 (1 / α)) := by
      simpa using tendsto_const_nhds.sub hzero
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds ?_ ?_
    · filter_upwards [eventually_ge_atTop 1] with n hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
      have hlt : (n : ℝ) / α - 1 < (m n : ℝ) := Nat.sub_one_lt_floor _
      have hrew : 1 / α - 1 / (n : ℝ) = ((n : ℝ) / α - 1) / (n : ℝ) := by
        field_simp [hα_pos.ne', hn_pos.ne']
      rw [hrew]
      exact div_le_div_of_nonneg_right hlt.le hn_pos.le
    · filter_upwards [eventually_ge_atTop 1] with n hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
      have hle : (m n : ℝ) ≤ (n : ℝ) / α := Nat.floor_le (by positivity)
      rw [div_le_iff₀ hn_pos]
      calc (m n : ℝ) ≤ (n : ℝ) / α := hle
        _ = 1 / α * (n : ℝ) := by ring
  have hk_rat : Tendsto (fun n : ℕ ↦ (k n : ℝ) / (m n : ℝ)) atTop (𝓝 p₀) := by
    have hzero : Tendsto (fun n : ℕ ↦ 1 / (m n : ℝ)) atTop (𝓝 0) :=
      (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop).comp hm_atTop
    have hlo : Tendsto (fun n : ℕ ↦ p₀ - 1 / (m n : ℝ)) atTop (𝓝 p₀) := by
      simpa using tendsto_const_nhds.sub hzero
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds ?_ ?_
    · filter_upwards [hm_atTop.eventually_ge_atTop 1] with n hm1
      have hm_pos : (0 : ℝ) < (m n : ℝ) := Nat.cast_pos.mpr hm1
      have hlt : p₀ * (m n : ℝ) - 1 < (k n : ℝ) := Nat.sub_one_lt_floor _
      have hrew : p₀ - 1 / (m n : ℝ) = (p₀ * (m n : ℝ) - 1) / (m n : ℝ) := by
        field_simp [hm_pos.ne']
      rw [hrew]
      exact div_le_div_of_nonneg_right hlt.le hm_pos.le
    · filter_upwards [hm_atTop.eventually_ge_atTop 1] with n hm1
      have hm_pos : (0 : ℝ) < (m n : ℝ) := Nat.cast_pos.mpr hm1
      have hle : (k n : ℝ) ≤ p₀ * (m n : ℝ) := Nat.floor_le (by positivity)
      exact (div_le_iff₀ hm_pos).mpr hle
  have hk_plus2 : ∀ᶠ n : ℕ in atTop, k n + 2 ≤ m n := by
    have h1mp_pos : 0 < 1 - p₀ := by linarith
    filter_upwards [(tendsto_natCast_atTop_atTop.comp hm_atTop).eventually_ge_atTop
      (2 / (1 - p₀))] with n hmbig
    have hmul := mul_le_mul_of_nonneg_left hmbig h1mp_pos.le
    rw [mul_div_cancel₀ _ h1mp_pos.ne'] at hmul
    dsimp only [Function.comp_apply] at hmul
    have hk_le : (k n : ℝ) ≤ p₀ * (m n : ℝ) := Nat.floor_le (by positivity)
    have hcast : ((k n + 2 : ℕ) : ℝ) ≤ (m n : ℝ) := by
      rw [Nat.cast_add, Nat.cast_ofNat]
      linarith
    exact Nat.cast_le.mp hcast
  have hchoose_rat : Tendsto
      (fun n : ℕ ↦ (((m n - 2).choose (k n) : ℕ) : ℝ) / ((m n).choose (k n) : ℝ))
      atTop (𝓝 ((1 - p₀) ^ 2)) := by
    have h1 : Tendsto (fun n : ℕ ↦ 1 - (k n : ℝ) / (m n : ℝ)) atTop (𝓝 (1 - p₀)) :=
      tendsto_const_nhds.sub hk_rat
    have hinv_m : Tendsto (fun n : ℕ ↦ 1 / (m n : ℝ)) atTop (𝓝 0) :=
      (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop).comp hm_atTop
    have hnum2 : Tendsto (fun n : ℕ ↦ 1 - (k n : ℝ) / (m n : ℝ) - 1 / (m n : ℝ))
        atTop (𝓝 (1 - p₀)) := by
      simpa using h1.sub hinv_m
    have hden2 : Tendsto (fun n : ℕ ↦ 1 - 1 / (m n : ℝ)) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.sub hinv_m
    have h2 : Tendsto
        (fun n : ℕ ↦ (1 - (k n : ℝ) / (m n : ℝ) - 1 / (m n : ℝ)) / (1 - 1 / (m n : ℝ)))
        atTop (𝓝 (1 - p₀)) := by
      simpa only [Pi.div_def, div_one] using hnum2.div hden2 one_ne_zero
    have hprod : Tendsto
        (fun n : ℕ ↦ (1 - (k n : ℝ) / (m n : ℝ)) *
          ((1 - (k n : ℝ) / (m n : ℝ) - 1 / (m n : ℝ)) / (1 - 1 / (m n : ℝ))))
        atTop (𝓝 ((1 - p₀) ^ 2)) := by
      rw [sq]
      exact h1.mul h2
    refine hprod.congr' ?_
    filter_upwards [hk_plus2] with n hkm
    have hm2 : 2 ≤ m n := by omega
    have hkm_le : k n ≤ m n := by omega
    have hch_pos : 0 < (m n).choose (k n) := Nat.choose_pos hkm_le
    have hch_ne : ((m n).choose (k n) : ℝ) ≠ 0 := (Nat.cast_pos.mpr hch_pos).ne'
    have hm_ne : (m n : ℝ) ≠ 0 := (Nat.cast_pos.mpr (by omega : 0 < m n)).ne'
    have hm1_ne : (m n : ℝ) - 1 ≠ 0 := by
      have : (2 : ℝ) ≤ (m n : ℝ) := Nat.ofNat_le_cast.mpr hm2
      linarith
    have hid := choose_sub_two_mul hkm
    have hidR : (((m n - 2).choose (k n) : ℕ) : ℝ) * ((m n : ℝ) * ((m n : ℝ) - 1)) =
        ((m n).choose (k n) : ℝ) *
          (((m n : ℝ) - (k n : ℝ)) * ((m n : ℝ) - (k n : ℝ) - 1)) := by
      have hcast : (((m n - 2).choose (k n) * (m n * (m n - 1)) : ℕ) : ℝ) =
          (((m n).choose (k n) * ((m n - k n) * (m n - k n - 1)) : ℕ) : ℝ) :=
        congrArg Nat.cast hid
      have hmk1 : 1 ≤ m n - k n := by omega
      have hm_ge1 : 1 ≤ m n := by omega
      simpa [Nat.cast_mul, Nat.cast_sub hm_ge1, Nat.cast_sub hkm_le, Nat.cast_sub hmk1] using hcast
    have h1m_ne : 1 - 1 / (m n : ℝ) ≠ 0 := by
      intro hz
      apply hm1_ne
      field_simp [hm_ne] at hz
      linarith
    field_simp [hm_ne, h1m_ne, hch_ne]
    linear_combination -hidR
  have hex_lim := SimpleGraph.tendsto_extremalNumber_cycleGraph_four_div_rpow.comp hm_atTop
  have hm_rpow := hm_rat.rpow_const (p := (3 : ℝ) / 2) (by right; norm_num)
  have hfac1 : Tendsto
      (fun n : ℕ ↦ (s : ℝ) ^ 2 +
        (1 - (((m n - 2).choose (k n) : ℕ) : ℝ) / ((m n).choose (k n) : ℝ)) * (s : ℝ))
      atTop (𝓝 ((s : ℝ) ^ 2 + (1 - (1 - p₀) ^ 2) * (s : ℝ))) :=
    tendsto_const_nhds.add ((tendsto_const_nhds.sub hchoose_rat).mul tendsto_const_nhds)
  have hobj : ((s : ℝ) ^ 2 + (s : ℝ) * (2 * p₀ - p₀ ^ 2)) / (2 * α ^ ((3 : ℝ) / 2)) =
      evenBookLowerCoeff s := evenBookObj_at_optParam hs
  have htot : Tendsto
      (fun n : ℕ ↦
        ((s : ℝ) ^ 2 +
          (1 - (((m n - 2).choose (k n) : ℕ) : ℝ) / ((m n).choose (k n) : ℝ)) * (s : ℝ)) *
        ((SimpleGraph.extremalNumber (m n) (SimpleGraph.cycleGraph 4) : ℝ) /
          (m n : ℝ) ^ ((3 : ℝ) / 2)) *
        ((m n : ℝ) / (n : ℝ)) ^ ((3 : ℝ) / 2))
      atTop (𝓝 (evenBookLowerCoeff s)) := by
    have hlim_eq : ((s : ℝ) ^ 2 + (1 - (1 - p₀) ^ 2) * (s : ℝ)) * (1 / 2) *
        (1 / α) ^ ((3 : ℝ) / 2) = evenBookLowerCoeff s := by
      rw [← hobj]
      have hrpow_inv : (1 / α) ^ ((3 : ℝ) / 2) = 1 / α ^ ((3 : ℝ) / 2) := by
        rw [one_div, Real.inv_rpow hα_pos.le, one_div]
      rw [hrpow_inv]
      have hα_rpow_ne : α ^ ((3 : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos hα_pos _).ne'
      field_simp [hα_rpow_ne]
      ring
    rw [← hlim_eq]
    exact (hfac1.mul hex_lim).mul hm_rpow
  have hcoeff_pos : 0 < evenBookLowerCoeff s := by
    rw [← hobj]
    have h2p : 0 < 2 * p₀ - p₀ ^ 2 := by nlinarith
    have hden_pos : 0 < 2 * α ^ ((3 : ℝ) / 2) := by positivity
    exact div_pos (by positivity) hden_pos
  have hlt : evenBookLowerCoeff s * (1 - ε) < evenBookLowerCoeff s := by nlinarith
  filter_upwards [eventually_ge_atTop 1, hk_plus2, htot.eventually (lt_mem_nhds hlt)]
    with n hn1 hkm hlim
  have hkm_le : k n ≤ m n := by omega
  obtain ⟨G₀, _, hG₀⟩ :=
    SimpleGraph.exists_isExtremal_free (V := Fin (m n)) cycleGraph_four_ne_bot
  rw [SimpleGraph.isExtremal_free_iff, Fintype.card_fin] at hG₀
  obtain ⟨A, hA_card, hA_edges⟩ :=
    exists_subset_card_edgeFinset_randMatchBlowUp_ge G₀ (by simpa using hkm_le) s
  simp only [Fintype.card_fin] at hA_edges
  have hfree_rm : (bookCycleGraph (2 * s)).Free (randMatchBlowUp G₀ A s) :=
    free_bookCycleGraph_two_mul_randMatchBlowUp A s hG₀.1
  have hcard_rm : Fintype.card (Σ u : Fin (m n), Fin (if u ∈ A then s + 1 else s)) ≤ n := by
    have hcard_eq : Fintype.card (Σ u : Fin (m n), Fin (if u ∈ A then s + 1 else s)) =
        s * m n + k n := by
      rw [Fintype.card_sigma]
      have hterm : ∀ u : Fin (m n), Fintype.card (Fin (if u ∈ A then s + 1 else s)) =
          s + (if u ∈ A then 1 else 0) := fun u ↦ by
        rw [Fintype.card_fin]
        split_ifs <;> omega
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, smul_eq_mul, mul_comm (m n) s]
      congr 1
      rw [← Finset.sum_filter]
      have hfilt : (Finset.univ : Finset (Fin (m n))).filter (· ∈ A) = A := by
        ext u; simp
      rw [hfilt, Finset.sum_const, hA_card, smul_eq_mul, mul_one]
    rw [hcard_eq]
    have hcast_le : ((s * m n + k n : ℕ) : ℝ) ≤ (n : ℝ) := by
      rw [Nat.cast_add, Nat.cast_mul]
      have hk_le : (k n : ℝ) ≤ p₀ * (m n : ℝ) := Nat.floor_le (by positivity)
      have hm_le : (m n : ℝ) ≤ (n : ℝ) / α := Nat.floor_le (by positivity)
      calc (s : ℝ) * (m n : ℝ) + (k n : ℝ)
          ≤ (s : ℝ) * (m n : ℝ) + p₀ * (m n : ℝ) := by linarith
        _ = α * (m n : ℝ) := by dsimp only [α]; ring
        _ ≤ α * ((n : ℝ) / α) := mul_le_mul_of_nonneg_left hm_le hα_pos.le
        _ = (n : ℝ) := mul_div_cancel₀ _ hα_pos.ne'
    exact Nat.cast_le.mp hcast_le
  have hex_ge : #(randMatchBlowUp G₀ A s).edgeFinset ≤
      SimpleGraph.extremalNumber n (bookCycleGraph (2 * s)) :=
    card_edgeFinset_le_extremalNumber_of_card_le hfree_rm hcard_rm
  have hch_le : (m n - 2).choose (k n) ≤ (m n).choose (k n) :=
    Nat.choose_le_choose (k n) (Nat.sub_le _ _)
  have hch_pos : (0 : ℝ) < ((m n).choose (k n) : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos hkm_le)
  have hA_edgesR : (((m n).choose (k n) : ℝ) * (s : ℝ) ^ 2 +
      (((m n).choose (k n) : ℝ) - (((m n - 2).choose (k n) : ℕ) : ℝ)) * (s : ℝ)) *
      (SimpleGraph.extremalNumber (m n) (SimpleGraph.cycleGraph 4) : ℝ) ≤
      ((m n).choose (k n) : ℝ) * (SimpleGraph.extremalNumber n (bookCycleGraph (2 * s)) : ℝ) := by
    have h1 := hA_edges.trans (Nat.mul_le_mul_left ((m n).choose (k n)) hex_ge)
    rw [hG₀.2] at h1
    have hcast : (((((m n).choose (k n) * s ^ 2 +
        ((m n).choose (k n) - (m n - 2).choose (k n)) * s) *
        SimpleGraph.extremalNumber (m n) (SimpleGraph.cycleGraph 4) : ℕ)) : ℝ) ≤
        ((((m n).choose (k n) *
          SimpleGraph.extremalNumber n (bookCycleGraph (2 * s)) : ℕ)) : ℝ) :=
      Nat.cast_le.mpr h1
    simpa [Nat.cast_mul, Nat.cast_add, Nat.cast_pow, Nat.cast_sub hch_le] using hcast
  have hdiv_edges : ((s : ℝ) ^ 2 +
      (1 - (((m n - 2).choose (k n) : ℕ) : ℝ) / ((m n).choose (k n) : ℝ)) * (s : ℝ)) *
      (SimpleGraph.extremalNumber (m n) (SimpleGraph.cycleGraph 4) : ℝ) ≤
      (SimpleGraph.extremalNumber n (bookCycleGraph (2 * s)) : ℝ) := by
    have hrew_lhs : ((s : ℝ) ^ 2 +
        (1 - (((m n - 2).choose (k n) : ℕ) : ℝ) / ((m n).choose (k n) : ℝ)) * (s : ℝ)) *
        ((m n).choose (k n) : ℝ) =
        ((m n).choose (k n) : ℝ) * (s : ℝ) ^ 2 +
          (((m n).choose (k n) : ℝ) - (((m n - 2).choose (k n) : ℕ) : ℝ)) * (s : ℝ) := by
      field_simp [hch_pos.ne']
    nlinarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  have hm_pos : (0 : ℝ) < (m n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hrpow_pos : (0 : ℝ) < (n : ℝ) ^ ((3 : ℝ) / 2) := Real.rpow_pos_of_pos hn_pos _
  have hrew : ((s : ℝ) ^ 2 +
      (1 - (((m n - 2).choose (k n) : ℕ) : ℝ) / ((m n).choose (k n) : ℝ)) * (s : ℝ)) *
      ((SimpleGraph.extremalNumber (m n) (SimpleGraph.cycleGraph 4) : ℝ) /
        (m n : ℝ) ^ ((3 : ℝ) / 2)) *
      ((m n : ℝ) / (n : ℝ)) ^ ((3 : ℝ) / 2) * (n : ℝ) ^ ((3 : ℝ) / 2) =
      ((s : ℝ) ^ 2 +
        (1 - (((m n - 2).choose (k n) : ℕ) : ℝ) / ((m n).choose (k n) : ℝ)) * (s : ℝ)) *
      (SimpleGraph.extremalNumber (m n) (SimpleGraph.cycleGraph 4) : ℝ) := by
    rw [Real.div_rpow hm_pos.le hn_pos.le]
    have hmr_ne : ((m n : ℝ) ^ ((3 : ℝ) / 2)) ≠ 0 := (Real.rpow_pos_of_pos hm_pos _).ne'
    field_simp [hmr_ne, hrpow_pos.ne']
  have hmul := mul_lt_mul_of_pos_right hlim hrpow_pos
  rw [hrew] at hmul
  linarith

private lemma eventually_bipartiteExtremalNumber_bookCycleGraph_ge_ab {a b t : ℕ}
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hab : a + b = t + 1) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in Filter.atTop,
      ((a : ℝ) * (b : ℝ) / ((t : ℝ) + 1) ^ ((3 : ℝ) / 2)) * (1 - ε) * (n : ℝ) ^ ((3 : ℝ) / 2) ≤
        (SimpleGraph.bipartiteExtremalNumber n (bookCycleGraph t) : ℝ) := by
  set η : ℝ := min (ε / 2) (1 / 2)
  have hη_pos : 0 < η := by positivity
  have h1mη_pos : 0 < 1 - η := by
    have : η ≤ 1 / 2 := min_le_right _ _
    linarith
  have ht1_pos : 1 ≤ t + 1 := Nat.succ_pos t
  have hr_atTop : Tendsto (fun n : ℕ ↦ n / (t + 1)) atTop atTop :=
    tendsto_atTop_atTop.mpr fun N ↦
      ⟨N * (t + 1), fun n hn ↦ (Nat.le_div_iff_mul_le ht1_pos).mpr hn⟩
  have hev_bal :=
    hr_atTop.eventually (SimpleGraph.exists_balanced_free_cycleGraph_four_eventually hη_pos)
  have hr_lim :=
    (tendsto_nat_div_cast_div ht1_pos).rpow_const (p := (3 : ℝ) / 2) (by right; norm_num)
  have hprod_lim : Tendsto
      (fun n : ℕ ↦ (a : ℝ) * (b : ℝ) * (1 - η) *
        (((n / (t + 1) : ℕ) : ℝ) / (n : ℝ)) ^ ((3 : ℝ) / 2))
      atTop (𝓝 ((a : ℝ) * (b : ℝ) * (1 - η) * (1 / ((t + 1 : ℕ) : ℝ)) ^ ((3 : ℝ) / 2))) :=
    tendsto_const_nhds.mul hr_lim
  have ht1R_pos : (0 : ℝ) < (t : ℝ) + 1 := by positivity
  have hconst_eq : (a : ℝ) * (b : ℝ) * (1 - η) * (1 / ((t + 1 : ℕ) : ℝ)) ^ ((3 : ℝ) / 2) =
      ((a : ℝ) * (b : ℝ) / ((t : ℝ) + 1) ^ ((3 : ℝ) / 2)) * (1 - η) := by
    rw [Nat.cast_add, Nat.cast_one, one_div, Real.inv_rpow ht1R_pos.le]
    ring
  rw [hconst_eq] at hprod_lim
  have hc_pos : 0 < (a : ℝ) * (b : ℝ) / ((t : ℝ) + 1) ^ ((3 : ℝ) / 2) := by
    have haR : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr ha
    have hbR : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb
    positivity
  have hlt : ((a : ℝ) * (b : ℝ) / ((t : ℝ) + 1) ^ ((3 : ℝ) / 2)) * (1 - ε) <
      ((a : ℝ) * (b : ℝ) / ((t : ℝ) + 1) ^ ((3 : ℝ) / 2)) * (1 - η) := by
    have hη_le : η ≤ ε / 2 := min_le_left _ _
    nlinarith
  filter_upwards [eventually_ge_atTop (t + 1), hev_bal, hprod_lim.eventually (lt_mem_nhds hlt)]
    with n hnt hbal hlim
  classical
  let r : ℕ := n / (t + 1)
  obtain ⟨G₁, _, hGle, hGfree, hGedges⟩ :
    ∃ (G : SimpleGraph (Fin r ⊕ Fin r)) (_ : DecidableRel G.Adj),
      G ≤ completeBipartiteGraph (Fin r) (Fin r) ∧
        (SimpleGraph.cycleGraph 4).Free G ∧ (1 - η) * (r : ℝ) ^ ((3 : ℝ) / 2) ≤ #G.edgeFinset :=
    hbal
  let X : Set (Fin r ⊕ Fin r) := Set.range Sum.inl
  let Y : Set (Fin r ⊕ Fin r) := Set.range Sum.inr
  have hbipG₁ : G₁.IsBipartiteWith X Y := by
    refine ⟨Set.disjoint_left.mpr ?_, fun {u v} huv ↦ ?_⟩
    · rintro _ ⟨x, rfl⟩ ⟨y, hy⟩
      exact Sum.inl_ne_inr hy.symm
    · have hcb := hGle huv
      rcases u with u | u <;> rcases v with v | v <;> simp at hcb
      · exact Or.inl ⟨⟨u, rfl⟩, ⟨v, rfl⟩⟩
      · exact Or.inr ⟨⟨u, rfl⟩, ⟨v, rfl⟩⟩
  let H := bipBlowUp G₁ X a b
  have hbipH : H.IsBipartite := isBipartite_bipBlowUp hbipG₁ a b
  have hfreeH : (bookCycleGraph t).Free H := free_bookCycleGraph_bipBlowUp hbipG₁ hGfree hab.le
  have hcardH : Fintype.card (Σ u : Fin r ⊕ Fin r, Fin (if u ∈ X then a else b)) ≤ n := by
    rw [Fintype.card_sigma, Fintype.sum_sum_type]
    have hX : ∀ x : Fin r, (Sum.inl x : Fin r ⊕ Fin r) ∈ X := fun x ↦ ⟨x, rfl⟩
    have hY : ∀ y : Fin r, (Sum.inr y : Fin r ⊕ Fin r) ∉ X := by
      rintro y ⟨x, hx⟩
      exact Sum.inl_ne_inr hx
    simp only [Fintype.card_fin, hX, hY, ↓reduceIte, Finset.sum_const, Finset.card_univ,
      smul_eq_mul]
    calc r * a + r * b = r * (a + b) := (mul_add r a b).symm
      _ = (n / (t + 1)) * (t + 1) := by rw [hab]
      _ ≤ n := Nat.div_mul_le_self n (t + 1)
  have hex_ge : a * b * #G₁.edgeFinset ≤
      SimpleGraph.bipartiteExtremalNumber n (bookCycleGraph t) := by
    rw [← card_edgeFinset_bipBlowUp hbipG₁ a b]
    exact card_edgeFinset_le_bipartiteExtremalNumber_of_card_le hbipH hfreeH hcardH
  have hex_geR : (a : ℝ) * (b : ℝ) * (1 - η) * (r : ℝ) ^ ((3 : ℝ) / 2) ≤
      (SimpleGraph.bipartiteExtremalNumber n (bookCycleGraph t) : ℝ) := by
    have h1 : (a : ℝ) * (b : ℝ) * (#G₁.edgeFinset : ℝ) ≤
        (SimpleGraph.bipartiteExtremalNumber n (bookCycleGraph t) : ℝ) := by
      exact_mod_cast hex_ge
    have hab_nn : 0 ≤ (a : ℝ) * (b : ℝ) := by positivity
    calc (a : ℝ) * (b : ℝ) * (1 - η) * (r : ℝ) ^ ((3 : ℝ) / 2)
        = (a : ℝ) * (b : ℝ) * ((1 - η) * (r : ℝ) ^ ((3 : ℝ) / 2)) := by ring
      _ ≤ (a : ℝ) * (b : ℝ) * (#G₁.edgeFinset : ℝ) := mul_le_mul_of_nonneg_left hGedges hab_nn
      _ ≤ (SimpleGraph.bipartiteExtremalNumber n (bookCycleGraph t) : ℝ) := h1
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (Nat.div_pos hnt ht1_pos)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hrpow_pos : (0 : ℝ) < (n : ℝ) ^ ((3 : ℝ) / 2) := Real.rpow_pos_of_pos hn_pos _
  have hrew : (a : ℝ) * (b : ℝ) * (1 - η) *
      ((r : ℝ) / (n : ℝ)) ^ ((3 : ℝ) / 2) * (n : ℝ) ^ ((3 : ℝ) / 2) =
      (a : ℝ) * (b : ℝ) * (1 - η) * (r : ℝ) ^ ((3 : ℝ) / 2) := by
    rw [Real.div_rpow hr_pos.le hn_pos.le]
    field_simp [hrpow_pos.ne']
  have hmul := mul_lt_mul_of_pos_right hlim hrpow_pos
  dsimp only [r] at hrew hex_geR
  rw [hrew] at hmul
  linarith

/-- Odd-$t$ asymptotic lower bound on $\mathrm{ex}_{\mathrm{bip}}(n, B_t)$: for odd $t \ge 1$ and
$\varepsilon > 0$,
$\mathrm{ex}_{\mathrm{bip}}(n, B_t) \ge
  \frac{\sqrt{(t+1)/2}}{2\sqrt{2}} (1 - \varepsilon) n^{3/2}$ eventually. -/
theorem eventually_bipartiteExtremalNumber_bookCycleGraph_ge_odd {t : ℕ} (ht : 1 ≤ t)
    (hodd : Odd t) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in Filter.atTop,
      (Real.sqrt (((t : ℝ) + 1) / 2) / (2 * Real.sqrt 2)) * (1 - ε) *
          (n : ℝ) ^ ((3 : ℝ) / 2) ≤
        (SimpleGraph.bipartiteExtremalNumber n (bookCycleGraph t) : ℝ) := by
  set s : ℕ := (t + 1) / 2
  have hs1 : 1 ≤ s := Nat.div_pos (Nat.succ_le_succ ht) (by decide)
  have h2s : s + s = t + 1 := by
    obtain ⟨k, rfl⟩ := hodd
    dsimp only [s]
    omega
  have hev := eventually_bipartiteExtremalNumber_bookCycleGraph_ge_ab hs1 hs1 h2s hε
  have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr hs1
  have ht1 : (t : ℝ) + 1 = 2 * (s : ℝ) := by
    have hcast : ((s + s : ℕ) : ℝ) = ((t + 1 : ℕ) : ℝ) := congrArg Nat.cast h2s
    push_cast at hcast
    linarith
  have hs_eq : ((t : ℝ) + 1) / 2 = (s : ℝ) := by linarith
  have hcoeff : ((s : ℝ) * (s : ℝ) / ((t : ℝ) + 1) ^ ((3 : ℝ) / 2)) =
      Real.sqrt (((t : ℝ) + 1) / 2) / (2 * Real.sqrt 2) := by
    rw [hs_eq]
    have hrpow : (2 * (s : ℝ)) ^ ((3 : ℝ) / 2) =
        2 * Real.sqrt 2 * ((s : ℝ) * Real.sqrt (s : ℝ)) := by
      rw [Real.mul_rpow (by norm_num) hs_pos.le]
      have h2 : (2 : ℝ) ^ ((3 : ℝ) / 2) = 2 * Real.sqrt 2 := by
        rw [Real.sqrt_eq_rpow, show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num,
          Real.rpow_add (by norm_num), Real.rpow_one]
      have hs32 : (s : ℝ) ^ ((3 : ℝ) / 2) = (s : ℝ) * Real.sqrt (s : ℝ) := by
        rw [Real.sqrt_eq_rpow, show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num,
          Real.rpow_add hs_pos, Real.rpow_one]
      rw [h2, hs32]
    have hsq : Real.sqrt (s : ℝ) ^ 2 = (s : ℝ) := Real.sq_sqrt hs_pos.le
    have hsq_ne : Real.sqrt (s : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hs_pos).ne'
    have hsq2_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    rw [ht1, hrpow]
    field_simp [hs_pos.ne', hsq_ne, hsq2_ne]
    ring_nf
    rw [hsq]
  rwa [hcoeff] at hev

/-- Even-$t$ asymptotic lower bound on $\mathrm{ex}_{\mathrm{bip}}(n, B_t)$: for even $t \ge 1$ and
$\varepsilon > 0$,
$\mathrm{ex}_{\mathrm{bip}}(n, B_t) \ge
  \frac{1}{4} \frac{t(t + 2)}{(t + 1)^{3/2}} (1 - \varepsilon) n^{3/2}$ eventually. -/
theorem eventually_bipartiteExtremalNumber_bookCycleGraph_ge_even {t : ℕ} (ht : 1 ≤ t)
    (heven : Even t) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in Filter.atTop,
      ((1 / 4 : ℝ) * ((t : ℝ) * ((t : ℝ) + 2) / ((t : ℝ) + 1) ^ ((3 : ℝ) / 2))) * (1 - ε) *
          (n : ℝ) ^ ((3 : ℝ) / 2) ≤
        (SimpleGraph.bipartiteExtremalNumber n (bookCycleGraph t) : ℝ) := by
  obtain ⟨s, rfl⟩ := heven
  have hs1 : 1 ≤ s := by omega
  have hab : s + (s + 1) = (s + s) + 1 := by omega
  have hev := eventually_bipartiteExtremalNumber_bookCycleGraph_ge_ab hs1 (by omega) hab hε
  have hcoeff : ((s : ℝ) * (((s + 1 : ℕ) : ℝ)) / (((s + s : ℕ) : ℝ) + 1) ^ ((3 : ℝ) / 2)) =
      (1 / 4 : ℝ) * ((((s + s : ℕ) : ℝ)) * ((((s + s : ℕ) : ℝ)) + 2) /
        ((((s + s : ℕ) : ℝ)) + 1) ^ ((3 : ℝ) / 2)) := by
    simp only [Nat.cast_add, Nat.cast_one]
    ring
  rwa [hcoeff] at hev

/-- Specialization of the even-$t$ bipartite lower bound to $B_2$: for every $\varepsilon > 0$,
$\mathrm{ex}_{\mathrm{bip}}(n, B_2) \ge \frac{2}{3\sqrt{3}} (1 - \varepsilon) n^{3/2}$
eventually. -/
theorem eventually_bipartiteExtremalNumber_bookCycleGraph_two_ge {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in Filter.atTop,
      (2 / (3 * Real.sqrt 3)) * (1 - ε) * (n : ℝ) ^ ((3 : ℝ) / 2) ≤
        (SimpleGraph.bipartiteExtremalNumber n (bookCycleGraph 2) : ℝ) := by
  have hev :=
    eventually_bipartiteExtremalNumber_bookCycleGraph_ge_even (t := 2) (by decide) (by decide) hε
  have hcoeff : (1 / 4 : ℝ) * (((2 : ℕ) : ℝ) * (((2 : ℕ) : ℝ) + 2) /
      (((2 : ℕ) : ℝ) + 1) ^ ((3 : ℝ) / 2)) = 2 / (3 * Real.sqrt 3) := by
    have h3 : (3 : ℝ) ^ ((3 : ℝ) / 2) = 3 * Real.sqrt 3 := by
      rw [Real.sqrt_eq_rpow, show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num,
        Real.rpow_add (by norm_num), Real.rpow_one]
    simp only [Nat.cast_ofNat]
    rw [show (2 : ℝ) + 1 = 3 by norm_num, h3]
    have hsq3_ne : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    field_simp [hsq3_ne]
    ring
  rwa [hcoeff] at hev

end Asymptotics

end Papers.arxiv_2604_11366
