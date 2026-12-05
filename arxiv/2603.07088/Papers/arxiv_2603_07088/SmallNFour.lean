module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stijn Cambie, Arne Decadt, Yanni Dong, Tao
   Hu, Quanyu Tang, "On the maximum product of distances of diameter $2$ point sets",
   arXiv:2603.07088, https://arxiv.org/abs/2603.07088. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2603_07088.Defs
public import Papers.arxiv_2603_07088.SmallNConfigs

import Mathlib.Analysis.Complex.Norm
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Papers.arxiv_2603_07088.DiameterGraph
import Papers.arxiv_2603_07088.KKT

/-!
# Classification of $n = 4$ Extremal Configurations (Proposition `\ref{prop:n4}`)

This module formalizes Appendix A and Proposition `\ref{prop:n4}` from
`arXiv:2603.07088` under standard Lean axioms, classifying all $n = 4$ diameter-$2$ maximizers
up to direct Euclidean isometry and permutation as the kite configuration `kiteConfig` and
computing $\overline{\Delta}_{\max}(4) = 16(7 - 4\sqrt{3})$. It also establishes optimality of
`kiteConfig`, exhibits its diameter graph as a $3$-cycle with one pendant edge, and records a
counterexample to the $n = 4$ case of Conjecture `\ref{conj:extrpolygonproperties}`(iii).

## Main declarations

- `isCongruent_kiteConfig_of_isMaximizer`: every $n = 4$ maximizer is congruent to `kiteConfig`
- `normalizedDeltaMax_four`: $\overline{\Delta}_{\max}(4) = 16(7 - 4\sqrt{3})$
- `isMaximizer_kiteConfig`: `kiteConfig` attains `IsMaximizer`
- `isOddCycleWithPendants_diameterGraph_kiteConfig`, `isUnicyclic_diameterGraph_kiteConfig`:
  the diameter graph of `kiteConfig` is a $3$-cycle with one pendant edge (and unicyclic)
- `kiteConfig_counterexample_conj_iii`: `diameterGraph kiteConfig` has no cycle of length
  $4 - 3 = 1$

## Source correspondence

- `paper.tex`, `arXiv:2603.07088`:
  - Section 3.1: `isCongruent_kiteConfig_of_isMaximizer`,
    `normalizedDeltaMax_four`, `isMaximizer_kiteConfig`
  - Appendix A: case classification and KKT elimination
  - Section 1 (`\label{conj:extrpolygonproperties}`(iii)): `kiteConfig_counterexample_conj_iii`

## Formalization Notes

In `paper.tex` (`\label{conj:extrpolygonproperties}`, clause
(iii)), the paper conjectures that for every even $n \ge 3$ maximizer, the diameter graph is
obtained from a cycle $C_{n-3}$ by attaching three pendant edges. For $n = 4$ (even, $4 \ge 3$),
`kiteConfig` is a maximizer (`isMaximizer_kiteConfig`), yet $n - 3 = 1$ cannot be the length of
a cycle in a simple graph (`kiteConfig_counterexample_conj_iii`). Instead, `diameterGraph
kiteConfig` consists of the $3$-cycle $0$--$1$--$2$--$0$ with one pendant edge $\{1, 3\}$
(`isOddCycleWithPendants_diameterGraph_kiteConfig`, `isUnicyclic_diameterGraph_kiteConfig`), so
clause (iii) requires $n \ge 6$ (as captured in `ConjectureExtrPolygonProperties`).
-/

public section

open Filter Set Finset Complex Real SimpleGraph
open scoped BigOperators

namespace Papers.arxiv_2603_07088

/-! ### 1. Proof of Proposition `prop:n4` (Appendix A) -/

private lemma cut_edge_of_connected {V : Type*} {G : SimpleGraph V} (hconn : G.Connected)
    {S : Finset V} {u v : V} (hu : u ∈ S) (hv : v ∉ S) :
    ∃ a ∈ S, ∃ b ∉ S, G.Adj a b := by
  obtain ⟨p⟩ := hconn.preconnected u v
  induction p with
  | nil => exact absurd hu hv
  | @cons x y z hxy _ ih =>
    by_cases hy : y ∈ S
    · exact ih hy hv
    · exact ⟨x, hu, y, hy, hxy⟩

private lemma not_four_cycle_of_isMaximizer {n : ℕ} {z : Fin n → ℂ} (hz : IsMaximizer z)
    {a b c d : Fin n} (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (h1 : (diameterGraph z).Adj a b) (h2 : (diameterGraph z).Adj b c)
    (h3 : (diameterGraph z).Adj c d) (h4 : (diameterGraph z).Adj d a) : False := by
  let q0 : (diameterGraph z).Walk a a := SimpleGraph.Walk.nil
  let q1 := SimpleGraph.Walk.cons h4 q0
  let q2 := SimpleGraph.Walk.cons h3 q1
  let p := SimpleGraph.Walk.cons h2 q2
  have hq1 : q1.IsPath := (SimpleGraph.Walk.cons_isPath_iff h4 q0).mpr
    ⟨SimpleGraph.Walk.IsPath.nil, by simp [q0, had.symm]⟩
  have hq2 : q2.IsPath := (SimpleGraph.Walk.cons_isPath_iff h3 q1).mpr
    ⟨hq1, by simp [q1, q0, hcd, hac.symm]⟩
  have hp : p.IsPath := (SimpleGraph.Walk.cons_isPath_iff h2 q2).mpr
    ⟨hq2, by simp [q2, q1, q0, hbc, hbd, hab.symm]⟩
  let w := SimpleGraph.Walk.cons h1 p
  have hw : w.IsCycle := (SimpleGraph.Walk.cons_isCycle_iff p h1).mpr
    ⟨hp, by simp [p, q2, q1, q0, hac, had, hbc, hbd]⟩
  have hodd := diameterGraph_no_even_cycle hz w hw
  have hlen : w.length = 4 := rfl
  rw [hlen] at hodd
  exact absurd hodd (by decide)

private lemma exists_third {a b : Fin 4} (hab : a ≠ b) : ∃ c : Fin 4, c ≠ a ∧ c ≠ b := by
  let s : Finset (Fin 4) := {a, b}
  have hs : s.card = 2 := by simp [s, hab]
  have hsum : s.card + (Finset.univ \ s).card = 4 := by
    rw [← Finset.card_union_of_disjoint Finset.disjoint_sdiff,
      Finset.union_sdiff_of_subset (Finset.subset_univ s), Finset.card_univ, Fintype.card_fin]
  obtain ⟨c, hc⟩ := Finset.card_pos.mp (by omega : 0 < (Finset.univ \ s).card)
  simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, s, Finset.mem_insert,
    Finset.mem_singleton, not_or] at hc
  exact ⟨c, hc.1, hc.2⟩

private lemma exists_fourth {a b c : Fin 4} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ∃ d : Fin 4, d ≠ a ∧ d ≠ b ∧ d ≠ c ∧ ∀ x : Fin 4, x ≠ a → x ≠ b → x ≠ c → x = d := by
  let s : Finset (Fin 4) := {a, b, c}
  have hs : s.card = 3 := by simp [s, hab, hac, hbc]
  have hsum : s.card + (Finset.univ \ s).card = 4 := by
    rw [← Finset.card_union_of_disjoint Finset.disjoint_sdiff,
      Finset.union_sdiff_of_subset (Finset.subset_univ s), Finset.card_univ, Fintype.card_fin]
  obtain ⟨d, hd⟩ := Finset.card_eq_one.mp (by omega : (Finset.univ \ s).card = 1)
  have hd_mem : d ∈ Finset.univ \ s := by rw [hd]; exact Finset.mem_singleton_self d
  simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, s, Finset.mem_insert,
    Finset.mem_singleton, not_or] at hd_mem
  refine ⟨d, hd_mem.1, hd_mem.2.1, hd_mem.2.2, fun x hxa hxb hxc ↦ ?_⟩
  have hx : x ∈ Finset.univ \ s := by simp [s, hxa, hxb, hxc]
  rw [hd, Finset.mem_singleton] at hx; exact hx

private noncomputable def permOfFour {v0 v1 v2 v3 : Fin 4}
    (h01 : v0 ≠ v1) (h02 : v0 ≠ v2) (h03 : v0 ≠ v3)
    (h12 : v1 ≠ v2) (h13 : v1 ≠ v3) (h23 : v2 ≠ v3) : Equiv.Perm (Fin 4) :=
  let f : Fin 4 → Fin 4 | 0 => v0 | 1 => v1 | 2 => v2 | 3 => v3
  have hf_inj : Function.Injective f := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> dsimp only [f] at hij <;> first
      | rfl | exact absurd hij h01 | exact absurd hij.symm h01
      | exact absurd hij h02 | exact absurd hij.symm h02
      | exact absurd hij h03 | exact absurd hij.symm h03
      | exact absurd hij h12 | exact absurd hij.symm h12
      | exact absurd hij h13 | exact absurd hij.symm h13
      | exact absurd hij h23 | exact absurd hij.symm h23
  Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, rfl⟩)

private lemma permOfFour_apply {v0 v1 v2 v3 : Fin 4}
    (h01 : v0 ≠ v1) (h02 : v0 ≠ v2) (h03 : v0 ≠ v3)
    (h12 : v1 ≠ v2) (h13 : v1 ≠ v3) (h23 : v2 ≠ v3) :
    let σ := permOfFour h01 h02 h03 h12 h13 h23
    σ 0 = v0 ∧ σ 1 = v1 ∧ σ 2 = v2 ∧ σ 3 = v3 :=
  ⟨rfl, rfl, rfl, rfl⟩

private lemma neighborFinset_eq_of_sub {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {v : V} {S : Finset V}
    (hsub : S ⊆ G.neighborFinset v) (hcard : G.degree v ≤ S.card) :
    G.neighborFinset v = S :=
  (Finset.eq_of_subset_of_card_le hsub
    (by rw [G.card_neighborFinset_eq_degree]; exact hcard)).symm

private lemma classify_diameterGraph_fin4 {z : Fin 4 → ℂ} (hz : IsMaximizer z) :
    ∃ σ : Equiv.Perm (Fin 4),
      (diameterGraph z).Adj (σ 1) (σ 3) ∧ (diameterGraph z).Adj (σ 1) (σ 2) ∧
      ¬ (diameterGraph z).Adj (σ 0) (σ 3) ∧ ¬ (diameterGraph z).Adj (σ 2) (σ 3) ∧
      ((diameterGraph z).Adj (σ 0) (σ 1) ∨ (diameterGraph z).Adj (σ 0) (σ 2)) := by
  classical
  let G := diameterGraph z
  have hconn : G.Connected := diameterGraph_connected_of_isMaximizer (by norm_num : 1 ≤ 4) hz
  have hcard4 : G.edgeFinset.card ≤ 4 := diameterGraph_edge_card_le hz.injective hz.feasible
  have hdeg_pos : ∀ v : Fin 4, 1 ≤ G.degree v :=
    degree_pos_of_isMaximizer (by norm_num : 2 ≤ 4) hz
  have hdeg_sum : ∑ v : Fin 4, G.degree v ≤ 8 := by
    rw [G.sum_degrees_eq_twice_card_edges]; omega
  have hdeg_le3 : ∀ v : Fin 4, G.degree v ≤ 3 := fun v ↦ by
    rw [← G.card_neighborFinset_eq_degree]
    calc (G.neighborFinset v).card ≤ (Finset.univ.erase v).card := Finset.card_le_card fun x hx ↦
          Finset.mem_erase.mpr ⟨((G.mem_neighborFinset v x).mp hx).ne.symm, Finset.mem_univ x⟩
      _ = 3 := by simp
  by_cases hmax3 : ∃ v1 : Fin 4, G.degree v1 = 3
  · obtain ⟨v1, hv1⟩ := hmax3
    have hneib1 : G.neighborFinset v1 = Finset.univ.erase v1 :=
      Finset.eq_of_subset_of_card_le (fun x hx ↦
        Finset.mem_erase.mpr ⟨((G.mem_neighborFinset v1 x).mp hx).ne.symm, Finset.mem_univ x⟩)
        (by rw [G.card_neighborFinset_eq_degree, hv1]; simp)
    have hadj1 : ∀ x : Fin 4, x ≠ v1 → G.Adj v1 x := fun x hx ↦
      (G.mem_neighborFinset v1 x).mp (by rw [hneib1]; simp [hx])
    have hsum_er : ∑ x ∈ Finset.univ.erase v1, G.degree x ≤ 5 := by
      have h := Finset.add_sum_erase Finset.univ (fun x ↦ G.degree x) (Finset.mem_univ v1); omega
    obtain ⟨v3, hv3_mem, hv3_lt⟩ : ∃ v3 ∈ Finset.univ.erase v1, G.degree v3 < 2 := by
      by_contra h; push Not at h
      have h6 : 6 ≤ ∑ x ∈ Finset.univ.erase v1, G.degree x :=
        calc 6 = ∑ _x ∈ Finset.univ.erase v1, 2 := by simp
          _ ≤ ∑ x ∈ Finset.univ.erase v1, G.degree x := Finset.sum_le_sum h
      omega
    have hv31 : v3 ≠ v1 := (Finset.mem_erase.mp hv3_mem).1
    have hneib3 : G.neighborFinset v3 = {v1} := neighborFinset_eq_of_sub
      (Finset.singleton_subset_iff.mpr ((G.mem_neighborFinset v3 v1).mpr (hadj1 v3 hv31).symm))
      (by simp; omega)
    have hadj3 : ∀ x : Fin 4, G.Adj x v3 → x = v1 := fun x hx ↦
      Finset.mem_singleton.mp (by rw [← hneib3]; exact (G.mem_neighborFinset v3 x).mpr hx.symm)
    obtain ⟨v0, hv01, hv03⟩ := exists_third hv31.symm
    obtain ⟨v2, hv21, hv23, hv20, _⟩ := exists_fourth hv31.symm hv01.symm hv03.symm
    obtain ⟨hσ0, hσ1, hσ2, hσ3⟩ :=
      permOfFour_apply hv01 hv20.symm hv03 hv21.symm hv31.symm hv23
    refine ⟨permOfFour hv01 hv20.symm hv03 hv21.symm hv31.symm hv23, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hσ1, hσ3]; exact hadj1 v3 hv31
    · rw [hσ1, hσ2]; exact hadj1 v2 hv21
    · rw [hσ0, hσ3]; exact fun h ↦ hv01 (hadj3 v0 h)
    · rw [hσ2, hσ3]; exact fun h ↦ hv21 (hadj3 v2 h)
    · rw [hσ0, hσ1]; exact Or.inl (hadj1 v0 hv01).symm
  · have hdeg_le2 : ∀ v : Fin 4, G.degree v ≤ 2 := fun v ↦ by
      have := hdeg_le3 v; have : G.degree v ≠ 3 := fun h ↦ hmax3 ⟨v, h⟩; omega
    by_cases hdeg1 : ∃ v0 : Fin 4, G.degree v0 = 1
    · obtain ⟨v0, hv0⟩ := hdeg1
      obtain ⟨v2, hv0_neib⟩ :=
        Finset.card_eq_one.mp (by rw [G.card_neighborFinset_eq_degree]; exact hv0)
      have hadj02 : G.Adj v0 v2 :=
        (G.mem_neighborFinset v0 v2).mp (by rw [hv0_neib]; simp)
      have hv20 : v2 ≠ v0 := hadj02.ne.symm
      have hadj0_only : ∀ x : Fin 4, G.Adj v0 x → x = v2 := fun x hx ↦
        Finset.mem_singleton.mp (by rw [← hv0_neib]; exact (G.mem_neighborFinset v0 x).mpr hx)
      have hdeg_v2 : G.degree v2 = 2 := by
        by_contra hne2
        have hle1 : G.degree v2 ≤ 1 := by have := hdeg_le2 v2; omega
        have hneib2 : G.neighborFinset v2 = {v0} := neighborFinset_eq_of_sub
          (Finset.singleton_subset_iff.mpr ((G.mem_neighborFinset v2 v0).mpr hadj02.symm))
          (by simp; omega)
        have hadj2_only : ∀ x : Fin 4, G.Adj v2 x → x = v0 := fun x hx ↦
          Finset.mem_singleton.mp (by rw [← hneib2]; exact (G.mem_neighborFinset v2 x).mpr hx)
        obtain ⟨u, hu0, hu2⟩ := exists_third hv20.symm
        have huS : u ∉ ({v0, v2} : Finset (Fin 4)) := by simp [hu0, hu2]
        obtain ⟨a, ha, b, hb, hab⟩ := cut_edge_of_connected hconn
          (Finset.mem_insert_self v0 {v2}) huS
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
        rcases ha with ha0 | ha2
        · rw [ha0] at hab; exact hb (Or.inr (hadj0_only b hab))
        · rw [ha2] at hab; exact hb (Or.inl (hadj2_only b hab))
      have hv0_mem : v0 ∈ G.neighborFinset v2 := (G.mem_neighborFinset v2 v0).mpr hadj02.symm
      have hcard_er : ((G.neighborFinset v2).erase v0).card = 1 := by
        rw [Finset.card_erase_of_mem hv0_mem, G.card_neighborFinset_eq_degree, hdeg_v2]
      obtain ⟨v1, hv1_mem⟩ :=
        Finset.card_pos.mp (by omega : 0 < ((G.neighborFinset v2).erase v0).card)
      have hv10 : v1 ≠ v0 := (Finset.mem_erase.mp hv1_mem).1
      have hadj21 : G.Adj v2 v1 :=
        (G.mem_neighborFinset v2 v1).mp (Finset.mem_erase.mp hv1_mem).2
      have hv12 : v1 ≠ v2 := hadj21.ne.symm
      have hneib2 : G.neighborFinset v2 = {v0, v1} := neighborFinset_eq_of_sub
        (Finset.insert_subset_iff.mpr ⟨hv0_mem,
          Finset.singleton_subset_iff.mpr ((G.mem_neighborFinset v2 v1).mpr hadj21)⟩)
        (by rw [hdeg_v2]; simp [hv10.symm])
      have hadj2_only : ∀ x : Fin 4, G.Adj v2 x → x = v0 ∨ x = v1 := fun x hx ↦ by
        have hm := (G.mem_neighborFinset v2 x).mpr hx
        rw [hneib2, Finset.mem_insert, Finset.mem_singleton] at hm; exact hm
      obtain ⟨v3, hv30, hv31, hv32, huniq3⟩ := exists_fourth hv10.symm hv20.symm hv12
      have hn03 : ¬ G.Adj v0 v3 := fun h ↦ hv32 (hadj0_only v3 h)
      have hn23 : ¬ G.Adj v2 v3 := fun h ↦
        (hadj2_only v3 h).elim (fun h0 ↦ hv30 h0) (fun h1 ↦ hv31 h1)
      obtain ⟨y, hy⟩ := Finset.card_pos.mp
        (by rw [G.card_neighborFinset_eq_degree]; exact hdeg_pos v3)
      have hy3 : G.Adj y v3 := ((G.mem_neighborFinset v3 y).mp hy).symm
      have hy_eq1 : y = v1 := by
        by_contra hy1
        exact hy3.ne (huniq3 y (fun h ↦ hn03 (h ▸ hy3)) hy1 (fun h ↦ hn23 (h ▸ hy3)))
      obtain ⟨hσ0, hσ1, hσ2, hσ3⟩ :=
        permOfFour_apply hv10.symm hv20.symm hv30.symm hv12 hv31.symm hv32.symm
      refine ⟨permOfFour hv10.symm hv20.symm hv30.symm hv12 hv31.symm hv32.symm,
        ?_, ?_, ?_, ?_, ?_⟩
      · rw [hσ1, hσ3]; exact hy_eq1 ▸ hy3
      · rw [hσ1, hσ2]; exact hadj21.symm
      · rw [hσ0, hσ3]; exact hn03
      · rw [hσ2, hσ3]; exact hn23
      · rw [hσ0, hσ2]; exact Or.inr hadj02
    · exfalso
      have hdeg2 : ∀ v : Fin 4, G.degree v = 2 := fun v ↦ by
        have h1 := hdeg_pos v; have h2 := hdeg_le2 v
        have hne1 : G.degree v ≠ 1 := fun h ↦ hdeg1 ⟨v, h⟩; omega
      obtain ⟨a, ha⟩ := Finset.card_pos.mp
        (by rw [G.card_neighborFinset_eq_degree, hdeg2 0]; omega)
      have hadj0a : G.Adj 0 a := (G.mem_neighborFinset 0 a).mp ha
      have ha0 : a ≠ 0 := hadj0a.ne.symm
      have hcard_er0 : ((G.neighborFinset 0).erase a).card = 1 := by
        rw [Finset.card_erase_of_mem ha, G.card_neighborFinset_eq_degree, hdeg2 0]
      obtain ⟨b, hb⟩ :=
        Finset.card_pos.mp (by omega : 0 < ((G.neighborFinset 0).erase a).card)
      have hba : b ≠ a := (Finset.mem_erase.mp hb).1
      have hadj0b : G.Adj 0 b := (G.mem_neighborFinset 0 b).mp (Finset.mem_erase.mp hb).2
      have hb0 : b ≠ 0 := hadj0b.ne.symm
      have hneib0 : G.neighborFinset 0 = {a, b} := neighborFinset_eq_of_sub
        (Finset.insert_subset_iff.mpr ⟨ha,
          Finset.singleton_subset_iff.mpr ((G.mem_neighborFinset 0 b).mpr hadj0b)⟩)
        (by rw [hdeg2 0]; simp [hba.symm])
      obtain ⟨c, hc0, hca, hcb, huniq_c⟩ := exists_fourth ha0.symm hb0.symm hba.symm
      have h0c : ¬ G.Adj 0 c := fun h ↦ by
        have hm := (G.mem_neighborFinset 0 c).mpr h
        rw [hneib0, Finset.mem_insert, Finset.mem_singleton] at hm; exact hm.elim hca hcb
      have hsubc : G.neighborFinset c ⊆ {a, b} := fun x hx ↦ by
        have hxc : G.Adj c x := (G.mem_neighborFinset c x).mp hx
        simp only [Finset.mem_insert, Finset.mem_singleton]
        by_contra hnot; push Not at hnot
        exact hxc.ne.symm (huniq_c x (fun h ↦ h0c (h ▸ hxc.symm)) hnot.1 hnot.2)
      have hneibc : G.neighborFinset c = {a, b} := Finset.eq_of_subset_of_card_le hsubc
        (by rw [G.card_neighborFinset_eq_degree, hdeg2 c]; simp [hba.symm])
      exact not_four_cycle_of_isMaximizer hz ha0.symm hc0.symm hb0.symm hca.symm hba.symm hcb
        hadj0a ((G.mem_neighborFinset c a).mp (by rw [hneibc]; simp)).symm
        ((G.mem_neighborFinset c b).mp (by rw [hneibc]; simp)) hadj0b.symm

private lemma unit_inv_add_inv_eq_neg_one {A B : ℂ} (hA : ‖A‖ = 1) (hB : ‖B‖ = 1)
    (hA1 : A ≠ 1) (hB1 : B ≠ 1) (him : ((A - 1)⁻¹ + (B - 1)⁻¹).im = 0) :
    (A - 1)⁻¹ + (B - 1)⁻¹ = -1 ∧ B = starRingEnd ℂ A := by
  have hre : ((A - 1)⁻¹ + (B - 1)⁻¹).re = -1 := by
    rw [Complex.add_re, unit_sub_one_inv_re hA hA1, unit_sub_one_inv_re hB hB1]; norm_num
  have hsum : (A - 1)⁻¹ + (B - 1)⁻¹ = -1 := Complex.ext hre (by simpa using him)
  have hclr := hsum; field_simp [sub_ne_zero.mpr hA1, sub_ne_zero.mpr hB1] at hclr
  have hAB : A * B = 1 := by linear_combination hclr
  exact ⟨hsum, (eq_inv_of_mul_eq_one_right hAB).trans (unit_conj_eq_inv hA).symm⟩

private lemma kkt_fin4_unpack {w : Fin 4 → ℂ} {lam : Fin 4 → Fin 4 → ℝ}
    (hw1 : w 1 = 0) (hw3 : w 3 = 2) (hl03 : lam 0 3 = 0) (hl23 : lam 2 3 = 0)
    (hkkt : ∀ k : Fin 4,
      ∑ j ∈ Finset.univ.erase k, (w j - w k)⁻¹ =
        (∑ j ∈ Finset.univ.filter (fun j ↦ j < k),
          (lam j k : ℂ) * (starRingEnd ℂ (w j) - starRingEnd ℂ (w k))) +
        (∑ j ∈ Finset.univ.filter (fun j ↦ k < j),
          (lam k j : ℂ) * (starRingEnd ℂ (w j) - starRingEnd ℂ (w k)))) :
    ((w 0 - 2)⁻¹ + (-2 : ℂ)⁻¹ + (w 2 - 2)⁻¹ = -2 * (lam 1 3 : ℂ)) ∧
    ((w 0)⁻¹ + (w 2)⁻¹ + (2 : ℂ)⁻¹ =
      (lam 0 1 : ℂ) * starRingEnd ℂ (w 0) + (lam 1 2 : ℂ) * starRingEnd ℂ (w 2) +
        2 * (lam 1 3 : ℂ)) ∧
    ((-w 0)⁻¹ + (w 2 - w 0)⁻¹ + (2 - w 0)⁻¹ =
      -(lam 0 1 : ℂ) * starRingEnd ℂ (w 0) +
        (lam 0 2 : ℂ) * (starRingEnd ℂ (w 2) - starRingEnd ℂ (w 0))) ∧
    ((w 0 - w 2)⁻¹ + (-w 2)⁻¹ + (2 - w 2)⁻¹ =
      (lam 0 2 : ℂ) * (starRingEnd ℂ (w 0) - starRingEnd ℂ (w 2)) -
        (lam 1 2 : ℂ) * starRingEnd ℂ (w 2)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hk := hkkt 3
    rw [show Finset.univ.erase (3 : Fin 4) = {0, 1, 2} by decide,
      show Finset.univ.filter (fun j : Fin 4 ↦ j < 3) = {0, 1, 2} by decide,
      show Finset.univ.filter (fun j : Fin 4 ↦ (3 : Fin 4) < j) = ∅ by decide] at hk
    simp only [Finset.sum_insert (by decide : (0 : Fin 4) ∉ ({1, 2} : Finset (Fin 4))),
      Finset.sum_pair (by decide : (1 : Fin 4) ≠ 2), Finset.sum_empty, add_zero, hw1, hw3,
      hl03, hl23, Complex.ofReal_zero, zero_mul, zero_add, map_zero, map_ofNat, zero_sub] at hk
    linear_combination hk
  · have hk := hkkt 1
    rw [show Finset.univ.erase (1 : Fin 4) = {0, 2, 3} by decide,
      show Finset.univ.filter (fun j : Fin 4 ↦ j < 1) = {0} by decide,
      show Finset.univ.filter (fun j : Fin 4 ↦ (1 : Fin 4) < j) = {2, 3} by decide] at hk
    simp only [Finset.sum_insert (by decide : (0 : Fin 4) ∉ ({2, 3} : Finset (Fin 4))),
      Finset.sum_pair (by decide : (2 : Fin 4) ≠ 3), Finset.sum_singleton, hw1, hw3, sub_zero,
      map_zero, map_ofNat] at hk
    linear_combination hk
  · have hk := hkkt 0
    rw [show Finset.univ.erase (0 : Fin 4) = {1, 2, 3} by decide,
      show Finset.univ.filter (fun j : Fin 4 ↦ j < 0) = ∅ by decide,
      show Finset.univ.filter (fun j : Fin 4 ↦ (0 : Fin 4) < j) = {1, 2, 3} by decide] at hk
    simp only [Finset.sum_insert (by decide : (1 : Fin 4) ∉ ({2, 3} : Finset (Fin 4))),
      Finset.sum_pair (by decide : (2 : Fin 4) ≠ 3), Finset.sum_empty, zero_add, hw1, hw3,
      hl03, Complex.ofReal_zero, zero_mul, add_zero, zero_sub, map_zero] at hk
    linear_combination hk
  · have hk := hkkt 2
    rw [show Finset.univ.erase (2 : Fin 4) = {0, 1, 3} by decide,
      show Finset.univ.filter (fun j : Fin 4 ↦ j < 2) = {0, 1} by decide,
      show Finset.univ.filter (fun j : Fin 4 ↦ (2 : Fin 4) < j) = {3} by decide] at hk
    simp only [Finset.sum_insert (by decide : (0 : Fin 4) ∉ ({1, 3} : Finset (Fin 4))),
      Finset.sum_pair (by decide : (1 : Fin 4) ≠ 3),
      Finset.sum_pair (by decide : (0 : Fin 4) ≠ 1), Finset.sum_singleton, hw1, hw3, hl23,
      Complex.ofReal_zero, zero_mul, add_zero, zero_sub, map_zero] at hk
    linear_combination hk

private lemma case_k13_impossible {A : ℂ} {lam01 : ℝ}
    (hA : ‖A‖ = 1) (hA1 : A ≠ 1) (hfeas : ‖2 * A - 2‖ ≤ 2)
    (hk0 : 2 * A * ((-(2 * A))⁻¹ + (2 * A⁻¹ - 2 * A)⁻¹ + (2 - 2 * A)⁻¹) =
      -4 * (lam01 : ℂ)) : False := by
  have hA0 : A ≠ 0 := unit_ne_zero hA
  have hAm1 : A ≠ -1 := fun h ↦ by rw [h] at hfeas; norm_num at hfeas
  have hAA_ne : A⁻¹ - A ≠ 0 := fun h ↦
    (sq_eq_one_iff.mp (by linear_combination -A * h + mul_inv_cancel₀ hA0 : A ^ 2 = 1)).elim
      hA1 hAm1
  have h1A_ne : 1 - A ≠ 0 := fun h ↦ hA1 (by linear_combination -h)
  have hke0 : -1 + A / (A⁻¹ - A) + A / (1 - A) = -4 * (lam01 : ℂ) := by
    have hl : 2 * A * ((-(2 * A))⁻¹ + (2 * A⁻¹ - 2 * A)⁻¹ + (2 - 2 * A)⁻¹) =
        -1 + A / (A⁻¹ - A) + A / (1 - A) := by
      field_simp [hA0, hAA_ne, h1A_ne, (fun h ↦ hAA_ne (by linear_combination h / 2) :
        2 * A⁻¹ - 2 * A ≠ 0), (fun h ↦ h1A_ne (by linear_combination h / 2) : 2 - 2 * A ≠ 0)]
    exact hl.symm.trans hk0
  have hconj_eq : -1 + A / (A⁻¹ - A) + A / (1 - A) =
      -1 + A⁻¹ / (A - A⁻¹) + A⁻¹ / (1 - A⁻¹) := by
    have hc := congr_arg (starRingEnd ℂ) hke0
    simp only [map_mul, map_neg, map_ofNat, Complex.conj_ofReal, map_add, map_one, map_div₀,
      map_sub, map_inv₀, unit_conj_eq_inv hA, inv_inv] at hc
    exact hke0.trans hc.symm
  have h1A2 : 1 - A ^ 2 ≠ 0 := by
    rw [show 1 - A ^ 2 = (1 - A) * (1 + A) by ring]
    exact mul_ne_zero h1A_ne fun h ↦ hAm1 (by linear_combination h)
  have hid : (A / (A⁻¹ - A) + A / (1 - A)) - (A⁻¹ / (A - A⁻¹) + A⁻¹ / (1 - A⁻¹)) =
      2 * (A ^ 2 + A + 1) / (1 - A ^ 2) := by
    rw [show A⁻¹ - A = (1 - A ^ 2) / A by field_simp [hA0],
      show A - A⁻¹ = -(1 - A ^ 2) / A by field_simp [hA0]; ring,
      show 1 - A⁻¹ = (A - 1) / A by field_simp [hA0]]
    field_simp [hA0, h1A_ne, h1A2]; ring
  have hA_cyc : A ^ 2 + A + 1 = 0 := by
    have hdiff0 : 2 * (A ^ 2 + A + 1) / (1 - A ^ 2) = 0 := by
      rw [← hid]; linear_combination hconj_eq
    linear_combination ((div_eq_zero_iff.mp hdiff0).resolve_right h1A2) / 2
  have hnorm12 : ‖2 * A - 2‖ ^ 2 = 12 := by
    have hc : ((‖2 * A - 2‖ ^ 2 : ℝ) : ℂ) = 12 := by
      rw [Complex.sq_norm, ← Complex.mul_conj]
      simp only [map_sub, map_mul, map_ofNat, unit_conj_eq_inv hA]
      have hnum : (2 * A - 2) * (2 * A⁻¹ - 2) = 12 - 4 * A⁻¹ * (A ^ 2 + A + 1) := by
        field_simp [hA0]; ring
      rw [hnum, hA_cyc, mul_zero, sub_zero]
    exact Complex.ofReal_inj.mp (by simpa using hc)
  nlinarith [norm_nonneg (2 * A - 2)]

private lemma discProd_eq_of_isCongruent {n : ℕ} {z w : Fin n → ℂ} (h : IsCongruent z w) :
    discProd z = discProd w := by
  rw [isCongruent_def] at h; obtain ⟨σ, u, c, hu, heq⟩ := h
  rw [← discProd_comp_equiv z σ, (funext heq : z ∘ σ = fun i ↦ u * w i + c),
    discProd_add_const, discProd_mul_unit hu]

/-- Proposition: every maximizer for $n = 4$ is congruent (up to translation,
rotation, and relabeling) to the kite configuration `kiteConfig`
`{0, 2, √3 + i, √3 - i}`. -/
theorem isCongruent_kiteConfig_of_isMaximizer :
    ∀ z : Fin 4 → ℂ, IsMaximizer z → IsCongruent z kiteConfig := by
  intro z hz
  obtain ⟨σ, h13, h12, h03, h23, h012⟩ := classify_diameterGraph_fin4 hz
  let z' : Fin 4 → ℂ := z ∘ σ
  have hz' : IsMaximizer z' := hz.comp_equiv σ
  have hz'13 : ‖z' 1 - z' 3‖ = 2 := ((diameterGraph_adj z _ _).mp h13).2
  have hz'12 : ‖z' 1 - z' 2‖ = 2 := ((diameterGraph_adj z _ _).mp h12).2
  have hz'03 : ‖z' 0 - z' 3‖ < 2 :=
    lt_of_le_of_ne ((isDiamTwoFeasible_iff _).mp hz'.feasible 0 3) fun h ↦
      h03 ((diameterGraph_adj z _ _).mpr ⟨fun heq ↦ absurd (σ.injective heq) (by decide), h⟩)
  have hz'23 : ‖z' 2 - z' 3‖ < 2 :=
    lt_of_le_of_ne ((isDiamTwoFeasible_iff _).mp hz'.feasible 2 3) fun h ↦
      h23 ((diameterGraph_adj z _ _).mpr ⟨fun heq ↦ absurd (σ.injective heq) (by decide), h⟩)
  have hz'012 : ‖z' 0 - z' 1‖ = 2 ∨ ‖z' 0 - z' 2‖ = 2 :=
    h012.imp (fun h ↦ ((diameterGraph_adj z _ _).mp h).2)
      (fun h ↦ ((diameterGraph_adj z _ _).mp h).2)
  let d : ℂ := (z' 3 - z' 1) / 2
  have hd_norm : ‖d‖ = 1 := by
    rw [norm_div, norm_sub_rev, hz'13, Complex.norm_ofNat, div_self two_ne_zero]
  let u : ℂ := d⁻¹
  have hu : ‖u‖ = 1 := by rw [norm_inv, hd_norm, inv_one]
  let w : Fin 4 → ℂ := fun i ↦ u * (z' i + -z' 1)
  have hw : IsMaximizer w := (hz'.add_const (-z' 1)).mul_unit hu
  have hzw : IsCongruent z w := by
    rw [isCongruent_def]
    refine ⟨σ, u⁻¹, z' 1, by rw [norm_inv, hu, inv_one], fun i ↦ ?_⟩
    simp only [w, z', Function.comp_apply]; field_simp [unit_ne_zero hu]; ring
  have hw1 : w 1 = 0 := by simp [w]
  have hw3 : w 3 = 2 := by
    simp only [w, show z' 3 + -z' 1 = 2 * d by simp [d]; ring, u]
    rw [mul_left_comm, inv_mul_cancel₀ (unit_ne_zero hd_norm), mul_one]
  have hw2_norm : ‖w 2‖ = 2 := by
    rw [show w 2 = u * (z' 2 - z' 1) by dsimp only [w]; ring, norm_mul, hu, one_mul,
      norm_sub_rev, hz'12]
  have hw03 : ‖w 0 - 2‖ < 2 := by
    rw [show w 0 - 2 = u * (z' 0 - z' 3) by rw [← hw3]; dsimp only [w]; ring,
      norm_mul, hu, one_mul]; exact hz'03
  have hw23 : ‖w 2 - 2‖ < 2 := by
    rw [show w 2 - 2 = u * (z' 2 - z' 3) by rw [← hw3]; dsimp only [w]; ring,
      norm_mul, hu, one_mul]; exact hz'23
  have hw012 : ‖w 0‖ = 2 ∨ ‖w 0 - w 2‖ = 2 := hz'012.imp
    (fun h ↦ by
      rw [show w 0 = u * (z' 0 - z' 1) by dsimp only [w]; ring, norm_mul, hu, one_mul, h])
    (fun h ↦ by
      rw [show w 0 - w 2 = u * (z' 0 - z' 2) by dsimp only [w]; ring, norm_mul, hu, one_mul, h])
  let B : ℂ := w 2 / 2
  have hB : ‖B‖ = 1 := by rw [norm_div, hw2_norm, Complex.norm_ofNat, div_self two_ne_zero]
  have hw2_eq : w 2 = 2 * B := by simp [B]; ring
  have hB1 : B ≠ 1 := fun h ↦
    absurd (hw.injective (by rw [hw2_eq, h, mul_one, hw3] : w 2 = w 3)) (by decide)
  obtain ⟨lam, _, hlam_comp, hlam_eq⟩ := exists_kkt_multipliers_of_isMaximizer hw
  have hlam_zero : ∀ j k : Fin 4, ‖w j - w k‖ < 2 → lam j k = 0 := fun j k hlt ↦
    (mul_eq_zero.mp (hlam_comp j k)).resolve_right (by
      rw [norm_sub_rev]; nlinarith [norm_nonneg (w j - w k)])
  obtain ⟨hkkt3, hkkt1, hkkt0, hkkt2⟩ := kkt_fin4_unpack hw1 hw3
    (hlam_zero 0 3 (by rwa [hw3])) (hlam_zero 2 3 (by rwa [hw3])) hlam_eq
  by_cases h01 : ‖w 0‖ = 2
  · let A : ℂ := w 0 / 2
    have hA : ‖A‖ = 1 := by rw [norm_div, h01, Complex.norm_ofNat, div_self two_ne_zero]
    have hw0_eq : w 0 = 2 * A := by simp [A]; ring
    have hA1 : A ≠ 1 := fun h ↦
      absurd (hw.injective (by rw [hw0_eq, h, mul_one, hw3] : w 0 = w 3)) (by decide)
    have hke3' : (A - 1)⁻¹ + (-1 : ℂ) + (B - 1)⁻¹ = -4 * (lam 1 3 : ℂ) := by
      have hm := congr_arg (fun x : ℂ ↦ 2 * x) hkkt3; rw [hw0_eq, hw2_eq] at hm
      have hA1' : A - 1 ≠ 0 := sub_ne_zero.mpr hA1
      have hB1' : B - 1 ≠ 0 := sub_ne_zero.mpr hB1
      have hl : 2 * ((2 * A - 2)⁻¹ + (-2 : ℂ)⁻¹ + (2 * B - 2)⁻¹) =
          (A - 1)⁻¹ + (-1 : ℂ) + (B - 1)⁻¹ := by
        field_simp [hA1', hB1', (fun h ↦ hA1' (by linear_combination h / 2) : 2 * A - 2 ≠ 0),
          (fun h ↦ hB1' (by linear_combination h / 2) : 2 * B - 2 ≠ 0)]
      linear_combination hm - hl
    have him3 : ((A - 1)⁻¹ + (B - 1)⁻¹).im = 0 := by
      have him := congr_arg Complex.im hke3'
      simp only [Complex.add_im, Complex.neg_im, Complex.one_im, Complex.mul_im,
        Complex.im_ofNat, Complex.ofReal_re, Complex.ofReal_im, mul_zero, add_zero, neg_zero,
        zero_mul] at him
      rw [Complex.add_im]; exact him
    obtain ⟨_, hB_conj⟩ := unit_inv_add_inv_eq_neg_one hA hB hA1 hB1 him3
    by_cases h02 : ‖w 0 - w 2‖ = 2
    · have hAB1 : ‖A - B‖ = 1 := by
        have h2 : 2 * ‖A - B‖ = 2 := by
          rw [← Complex.norm_ofNat, ← norm_mul, mul_sub, ← hw0_eq, ← hw2_eq, h02,
            Complex.norm_ofNat]
        linarith
      have hAB_im : A.im ^ 2 = 1 / 4 := by
        have hdiff : A - B = 2 * (A.im : ℂ) * Complex.I := by
          rw [hB_conj]; exact Complex.ext (by simp) (by simp; ring)
        have hnorm2 : ‖A - B‖ ^ 2 = 4 * A.im ^ 2 := by
          rw [hdiff, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real, Complex.norm_I,
            mul_one, mul_pow, Real.norm_eq_abs, sq_abs]; ring
        rw [hAB1, one_pow] at hnorm2; linarith
      have hA_sq : A.re ^ 2 + A.im ^ 2 = 1 := unit_re_sq_add_im_sq hA
      have hA_re_ge : 1 / 2 ≤ A.re := by
        have hlt : ‖2 * A - 2‖ ^ 2 ≤ 4 := by
          rw [← hw0_eq]; exact le_of_lt (by nlinarith [norm_nonneg (w 0 - 2)])
        have hn : ‖2 * A - 2‖ ^ 2 = 8 - 8 * A.re := by
          rw [norm_sq_complex]; simp; nlinarith [hA_sq]
        linarith
      have hA_re_eq : A.re = Real.sqrt 3 / 2 := (sq_eq_sq₀ (by linarith) (by positivity)).mp
        (by rw [div_pow, Real.sq_sqrt (by norm_num)]; linarith)
      have hA_im_cases : A.im = 1 / 2 ∨ A.im = -(1 / 2) :=
        (sq_eq_sq_iff_eq_or_eq_neg (a := A.im) (b := 1 / 2)).mp (by rw [hAB_im]; norm_num)
      refine hzw.trans ?_
      rw [isCongruent_def]
      rcases hA_im_cases with him | him
      · have hA_val : A = Real.sqrt 3 / 2 + 1 / 2 * Complex.I :=
          Complex.ext (by simp [hA_re_eq]) (by rw [him]; simp)
        have hB_val : B = Real.sqrt 3 / 2 - 1 / 2 * Complex.I := by
          rw [hB_conj, hA_val]; apply Complex.ext <;> simp [map_div₀, map_ofNat]
        refine ⟨Equiv.refl _, 1, 0, by simp, fun i ↦ ?_⟩
        fin_cases i <;> simp [hw0_eq, hw1, hw2_eq, hw3, hA_val, hB_val] <;> ring
      · have hA_val : A = Real.sqrt 3 / 2 - 1 / 2 * Complex.I :=
          Complex.ext (by simp [hA_re_eq]) (by rw [him]; simp)
        have hB_val : B = Real.sqrt 3 / 2 + 1 / 2 * Complex.I := by
          rw [hB_conj, hA_val]; apply Complex.ext <;> simp [map_div₀, map_ofNat]
        refine ⟨Equiv.swap 0 2, 1, 0, by simp, fun i ↦ ?_⟩
        fin_cases i <;>
          simp [Equiv.swap_apply_def, hw0_eq, hw1, hw2_eq, hw3, hA_val, hB_val] <;> ring
    · exfalso
      have hlam02 : lam 0 2 = 0 :=
        hlam_zero 0 2 (lt_of_le_of_ne ((isDiamTwoFeasible_iff _).mp hw.feasible 0 2) h02)
      have hke0' : 2 * A * ((-(2 * A))⁻¹ + (2 * A⁻¹ - 2 * A)⁻¹ + (2 - 2 * A)⁻¹) =
          -4 * (lam 0 1 : ℂ) := by
        rw [hw0_eq, hw2_eq, hB_conj, unit_conj_eq_inv hA, hlam02, Complex.ofReal_zero, zero_mul,
          add_zero, map_mul, map_ofNat, unit_conj_eq_inv hA] at hkkt0
        have hr : 2 * A * (-(lam 0 1 : ℂ) * (2 * A⁻¹)) = -4 * (lam 0 1 : ℂ) := by
          calc 2 * A * (-(lam 0 1 : ℂ) * (2 * A⁻¹)) = -4 * (lam 0 1 : ℂ) * (A * A⁻¹) := by ring
            _ = -4 * (lam 0 1 : ℂ) := by rw [mul_inv_cancel₀ (unit_ne_zero hA), mul_one]
        exact (congr_arg (fun x : ℂ ↦ 2 * A * x) hkkt0).trans hr
      exact case_k13_impossible hA hA1 (by rw [← hw0_eq]; exact hw03.le) hke0'
  · exfalso
    have h02 : ‖w 0 - w 2‖ = 2 := hw012.resolve_left h01
    let A : ℂ := (w 0 - w 2) / 2
    have hA : ‖A‖ = 1 := by rw [norm_div, h02, Complex.norm_ofNat, div_self two_ne_zero]
    have hw0_eq : w 0 = 2 * (A + B) := by simp [A, B]; ring
    have hAB0 : A + B ≠ 0 := fun h ↦
      absurd (hw.injective (by rw [hw0_eq, h, mul_zero, hw1] : w 0 = w 1)) (by decide)
    have hAB1 : A + B ≠ 1 := fun h ↦
      absurd (hw.injective (by rw [hw0_eq, h, mul_one, hw3] : w 0 = w 3)) (by decide)
    have hlam01 : lam 0 1 = 0 := hlam_zero 0 1
      (lt_of_le_of_ne ((isDiamTwoFeasible_iff _).mp hw.feasible 0 1) (by simpa [hw1] using h01))
    have hke4 : (2 * (A + B) - 2)⁻¹ + (-2 : ℂ)⁻¹ + (2 * B - 2)⁻¹ = -2 * (lam 1 3 : ℂ) := by
      simpa [hw0_eq, hw2_eq] using hkkt3
    have hke2 : (2 * (A + B))⁻¹ + (2 * B)⁻¹ + (2 : ℂ)⁻¹ =
        2 * (lam 1 2 : ℂ) * starRingEnd ℂ B + 2 * (lam 1 3 : ℂ) := by
      rw [hw0_eq, hw2_eq, hlam01, Complex.ofReal_zero, zero_mul, zero_add, map_mul,
        map_ofNat] at hkkt1
      linear_combination hkkt1
    have hke1 : (-2 * (A + B))⁻¹ + (-2 * A)⁻¹ + (2 - 2 * (A + B))⁻¹ =
        -2 * (lam 0 2 : ℂ) * starRingEnd ℂ A := by
      rw [hw0_eq, hw2_eq, hlam01, Complex.ofReal_zero, neg_zero, zero_mul, zero_add] at hkkt0
      simp only [map_mul, map_add, map_ofNat] at hkkt0
      linear_combination hkkt0
    have hke3' : (2 * A)⁻¹ + (-2 * B)⁻¹ + (2 - 2 * B)⁻¹ =
        2 * (lam 0 2 : ℂ) * starRingEnd ℂ A - 2 * (lam 1 2 : ℂ) * starRingEnd ℂ B := by
      rw [hw0_eq, hw2_eq] at hkkt2; simp only [map_mul, map_add, map_ofNat] at hkkt2
      linear_combination hkkt2
    obtain ⟨hAB_sol, _⟩ :=
      (solve_p4_kkt_equations hA hB hAB0 hB1 hAB1 (by simpa [hw2_eq] using hw23)).mp
        ⟨hke4, hke2, hke1, hke3'⟩
    have hw_norm : normalizedDiscProd w = 1 := by
      rcases hAB_sol with ⟨hBm, hAp⟩ | ⟨hBp, hAm⟩
      · have hw_eq : w = p4SaddleConfig := by
          ext i; fin_cases i <;>
            simp [hw0_eq, hw1, hw2_eq, hw3, hAp, hBm, p4SaddleConfig_def] <;> ring
        rw [hw_eq, normalizedDiscProd_p4SaddleConfig]
      · have hw_eq : w = fun i ↦ starRingEnd ℂ (p4SaddleConfig i) := by
          ext i; fin_cases i <;>
            simp [hw0_eq, hw1, hw2_eq, hw3, hAm, hBp, p4SaddleConfig_def,
              map_div₀, map_ofNat] <;> ring
        rw [hw_eq, normalizedDiscProd_conj, normalizedDiscProd_p4SaddleConfig]
    have hle_kite : normalizedDiscProd kiteConfig ≤ normalizedDeltaMax 4 :=
      normalizedDiscProd_le_normalizedDeltaMax isDiamTwoFeasible_kiteConfig
    have hmax_val : normalizedDeltaMax 4 = normalizedDiscProd w := by
      rw [normalizedDeltaMax_def, normalizedDiscProd_def, hw.discProd_eq]
    have hlt_kite : 1 < 16 * (7 - 4 * Real.sqrt 3) := by
      have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
      have hlt : 64 * Real.sqrt 3 < 111 := by
        by_contra h; push Not at h; nlinarith [Real.sqrt_nonneg 3]
      linarith
    linarith [normalizedDiscProd_kiteConfig]

/-- Proposition: $\overline{\Delta}_{\max}(4) = 16(7 - 4\sqrt{3})$. -/
theorem normalizedDeltaMax_four : normalizedDeltaMax 4 = 16 * (7 - 4 * Real.sqrt 3) := by
  obtain ⟨z, hz⟩ := exists_isMaximizer 4
  have hdisc := discProd_eq_of_isCongruent (isCongruent_kiteConfig_of_isMaximizer z hz)
  rw [normalizedDeltaMax_def, ← hz.discProd_eq, hdisc, ← normalizedDiscProd_def,
    normalizedDiscProd_kiteConfig]

/-- The kite configuration `kiteConfig` is a diameter-$2$ maximizer for $n = 4$. -/
theorem isMaximizer_kiteConfig : IsMaximizer kiteConfig := by
  rw [isMaximizer_iff]
  refine ⟨isDiamTwoFeasible_kiteConfig, ?_⟩
  have hnorm : normalizedDiscProd kiteConfig = normalizedDeltaMax 4 := by
    rw [normalizedDiscProd_kiteConfig, normalizedDeltaMax_four]
  rw [normalizedDiscProd_def, normalizedDeltaMax_def] at hnorm
  exact (div_left_inj₀ (by norm_num)).mp hnorm

/-- The diameter graph of `kiteConfig` is a $3$-cycle on `{0, 1, 2}` with one pendant edge
`{1, 3}` attached at vertex `1`. -/
theorem isOddCycleWithPendants_diameterGraph_kiteConfig :
    IsOddCycleWithPendants (diameterGraph kiteConfig) := by
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h13_lt : 1 < Real.sqrt 3 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have h01 : (diameterGraph kiteConfig).Adj 0 1 := by
    rw [diameterGraph_adj]
    refine ⟨by decide, (sq_eq_sq₀ (norm_nonneg _) (by norm_num)).mp ?_⟩
    rw [norm_sq_complex]; simp [kiteConfig_def]; linarith [h3]
  have h12 : (diameterGraph kiteConfig).Adj 1 2 := by
    rw [diameterGraph_adj]
    refine ⟨by decide, (sq_eq_sq₀ (norm_nonneg _) (by norm_num)).mp ?_⟩
    rw [norm_sq_complex]; simp [kiteConfig_def]; linarith [h3]
  have h20 : (diameterGraph kiteConfig).Adj 2 0 := by
    rw [diameterGraph_adj]
    refine ⟨by decide, (sq_eq_sq₀ (norm_nonneg _) (by norm_num)).mp ?_⟩
    rw [norm_sq_complex]; simp [kiteConfig_def]; norm_num
  have h13 : (diameterGraph kiteConfig).Adj 1 3 := by
    rw [diameterGraph_adj]
    refine ⟨by decide, (sq_eq_sq₀ (norm_nonneg _) (by norm_num)).mp ?_⟩
    rw [norm_sq_complex]; simp [kiteConfig_def]
  have hn03 : ¬ (diameterGraph kiteConfig).Adj 0 3 := by
    rw [diameterGraph_adj]; rintro ⟨_, heq⟩
    have hsq : ‖kiteConfig 0 - kiteConfig 3‖ ^ 2 = 4 := by rw [heq]; norm_num
    rw [norm_sq_complex] at hsq; simp [kiteConfig_def] at hsq
    ring_nf at hsq; linarith [h3, h13_lt]
  have hn23 : ¬ (diameterGraph kiteConfig).Adj 2 3 := by
    rw [diameterGraph_adj]; rintro ⟨_, heq⟩
    have hsq : ‖kiteConfig 2 - kiteConfig 3‖ ^ 2 = 4 := by rw [heq]; norm_num
    rw [norm_sq_complex] at hsq; simp [kiteConfig_def] at hsq
    ring_nf at hsq; linarith [h3, h13_lt]
  let q0 : (diameterGraph kiteConfig).Walk 0 0 := SimpleGraph.Walk.nil
  let q1 := SimpleGraph.Walk.cons h20 q0
  let p := SimpleGraph.Walk.cons h12 q1
  have hq1 : q1.IsPath := (SimpleGraph.Walk.cons_isPath_iff h20 q0).mpr
    ⟨SimpleGraph.Walk.IsPath.nil, by simp [q0]⟩
  have hp : p.IsPath := (SimpleGraph.Walk.cons_isPath_iff h12 q1).mpr
    ⟨hq1, by simp [q1, q0]⟩
  let c := SimpleGraph.Walk.cons h01 p
  have hc : c.IsCycle := (SimpleGraph.Walk.cons_isCycle_iff p h01).mpr
    ⟨hp, by simp [p, q1, q0]⟩
  have hsupp : c.support = [0, 1, 2, 0] := rfl
  have hedges : c.edges = [s(0, 1), s(1, 2), s(2, 0)] := rfl
  rw [isOddCycleWithPendants_def]
  refine ⟨0, c, hc, (by decide : Odd (3 : ℕ)), ?_, ?_⟩
  · intro a ha b hb
    rw [hsupp] at ha hb
    rw [hedges]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha hb ⊢
    rcases ha with rfl | rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl <;>
      first
        | exact ⟨fun h ↦ absurd rfl h.ne, fun h ↦ by simp at h⟩
        | exact ⟨fun _ ↦ by simp, fun _ ↦ by first
            | exact h01 | exact h01.symm | exact h12 | exact h12.symm
            | exact h20 | exact h20.symm⟩
  · intro v hv
    rw [hsupp] at hv
    have hv3 : v = 3 := by
      fin_cases v <;> first | (exfalso; simp at hv; done) | rfl
    subst hv3
    refine ⟨1, by simp [hsupp], fun x ↦ ?_⟩
    fin_cases x
    · exact ⟨fun h ↦ absurd h.symm hn03, fun h ↦ absurd h (by decide)⟩
    · exact ⟨fun _ ↦ rfl, fun _ ↦ h13.symm⟩
    · exact ⟨fun h ↦ absurd h.symm hn23, fun h ↦ absurd h (by decide)⟩
    · exact ⟨fun h ↦ absurd rfl h.ne, fun h ↦ absurd h (by decide)⟩

/-- The diameter graph of `kiteConfig` is unicyclic. -/
theorem isUnicyclic_diameterGraph_kiteConfig :
    @SimpleGraph.IsUnicyclic (Fin 4) _ (diameterGraph kiteConfig) (Classical.decRel _) :=
  @IsOddCycleWithPendants.isUnicyclic _ _ (diameterGraph kiteConfig) (Classical.decRel _)
    isOddCycleWithPendants_diameterGraph_kiteConfig

/-- Counterexample witnessing the $n = 4$ erratum in Conjecture
`\ref{conj:extrpolygonproperties}`(iii): `kiteConfig` is an extremal $4$-point configuration, yet
its diameter graph cannot contain a cycle of length $4 - 3 = 1$. -/
theorem kiteConfig_counterexample_conj_iii :
    ¬ (∃ (u : Fin 4) (c : (diameterGraph kiteConfig).Walk u u),
      c.IsCycle ∧ c.length = 4 - 3) := by
  rintro ⟨u, c, hc, hlen⟩
  have h3 := hc.three_le_length
  omega

end Papers.arxiv_2603_07088
