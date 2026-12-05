module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abeer M. Albalahi, Akbar Ali, "Corrigendum
   to "On the Maximum Symmetric Division Deg Index of $k$-Cyclic Graphs [J. Math. 2022, (2022)
   \#7783128]"", arXiv:2609.10561 (v1), https://arxiv.org/abs/2609.10561v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Combinatorics.SimpleGraph.Star
public import Papers.arxiv_2609_10561.IndependentComplement

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Maximum Degree of Extremal $k$-Cyclic Graphs for the $\mathrm{SDD}$ Index

Formalization (under standard Lean axioms) of Proposition 1 and
non-degenerate `n = 4` domain witnesses from Abeer M. Albalahi and Akbar Ali, *Corrigendum to
"On the Maximum Symmetric Division Deg Index of $k$-Cyclic Graphs [J. Math. 2022, (2022)
\#7783128]"* (`arXiv:2609.10561v1`).

## Main declarations

- `maxDegree_eq_card_sub_one_of_isMax_sdd`: Proposition 1, proving that if `G` maximizes
  `symmetricDivisionDegIndex` among all
  `k`-cyclic graphs of order `n` with `k + 2 ≤ n`, then `G.maxDegree = n - 1`.
- `Papers.arxiv_2609_10561.pathGraph_four_transfer_witness`: non-degenerate `n = 4` witness
  on `pathGraph 4` verifying joint consistency of `sdd_sub_transferEdges_lt_zero` (`P_4 ↦ K_{1,3}`,
  `SDD(P_4) = 7 < 10 = SDD(K_{1,3})`).
- `Papers.arxiv_2609_10561.starGraph_four_max_sdd_witness`: non-degenerate `n = 4, k = 0`
  witness on `starGraph (0 : Fin 4)` satisfying all hypotheses of
  `maxDegree_eq_card_sub_one_of_isMax_sdd`.

## Source correspondence

Corresponds to `8bAug26_Corrigendum_Max_SDD.tex`
(`arXiv:2609.10561v1`):
- Lines 65–72 (`\label{thm:main}`, `n ≤ 3` base cases):
  `maxDegree_eq_card_sub_one_of_card_le_three`.
- Lines 157–172 (`\eqref{eq:degree-comparison}`, `\eqref{eq:outside-degree}`):
  `exists_adj_neighbor_of_notMem_closedNeighborSet`, `degree_lt_of_adj_compl`,
  `three_le_degree_of_notMem_closedNeighborSet`.
- Lines 230–300 (`\eqref{eq:edge-count}`, `\eqref{eq:sum-z-upper}`):
  `edge_partition_degree_sums`.
- Lines 301–314 (`\eqref{eq-new004}`): `cauchy_schwarz_sum_inv`.
- Lines 355–374 (`\eqref{eq-finall}`): `theta_pos`.
- Lines 65–68, 173–374: `maxDegree_eq_card_sub_one_of_isMax_sdd`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped Finset

namespace Papers.arxiv_2609_10561

open SimpleGraph

section Helpers

private lemma maxDegree_eq_card_sub_one_of_card_le_three {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ} (hk : k + 2 ≤ Fintype.card V)
    (hcard : Fintype.card V ≤ 3) (hG : IsKCyclic G k) :
    G.maxDegree = Fintype.card V - 1 := by
  have hne : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have hlt : G.maxDegree < Fintype.card V := G.maxDegree_lt_card_verts
  have hsum_deg : ∑ x : V, G.degree x = 2 * G.edgeFinset.card := G.sum_degrees_eq_twice_card_edges
  have hsum_le : ∑ x : V, G.degree x ≤ Fintype.card V * G.maxDegree := by
    calc
      ∑ x : V, G.degree x ≤ ∑ _x : V, G.maxDegree :=
        Finset.sum_le_sum fun x _ ↦ G.degree_le_maxDegree x
      _ = Fintype.card V * G.maxDegree := by
        rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
  have hE : G.edgeFinset.card + 1 = Fintype.card V + k := hG.2
  have hcn : Fintype.card V = 2 ∨ Fintype.card V = 3 := by omega
  rcases hcn with hcn | hcn <;> rw [hcn] at hsum_le hlt hE <;> omega

private lemma exists_adj_neighbor_of_notMem_closedNeighborSet {V : Type*} {G : SimpleGraph V}
    (hConn : G.Connected) {v x : V} (hind : G.IsIndepSet (G.closedNeighborSet v)ᶜ)
    (hx : x ∉ G.closedNeighborSet v) : ∃ w ∈ G.neighborSet v, G.Adj w x := by
  have hxv : x ≠ v := fun h ↦ hx (h ▸ self_mem_closedNeighborSet G v)
  have hnvx : ¬ G.Adj v x := fun h ↦ hx (neighborSet_subset_closedNeighborSet G v h)
  obtain ⟨p⟩ := hConn x v
  obtain ⟨w, hxw, _, _⟩ := Walk.exists_eq_cons_of_ne hxv p
  have hw_cl : w ∈ G.closedNeighborSet v := by
    by_contra hw_ncl
    exact hind hx hw_ncl hxw.ne hxw
  rw [mem_closedNeighborSet] at hw_cl
  rcases hw_cl with rfl | hvw
  · exact absurd hxw.symm hnvx
  · exact ⟨w, hvw, hxw.symm⟩

private lemma degree_lt_of_adj_compl {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {k : ℕ} (hG : IsKCyclic G k)
    (hmax : ∀ (H : SimpleGraph V) [DecidableRel H.Adj],
      IsKCyclic H k → H.symmetricDivisionDegIndex ≤ G.symmetricDivisionDegIndex)
    {v w x : V} (hv : G.degree v = G.maxDegree) (hvw : G.Adj v w)
    (hx : x ∉ G.closedNeighborSet v) (hwx : G.Adj w x) :
    G.degree w < G.degree x := by
  classical
  by_contra hle
  push Not at hle
  let S : Finset V := (G.neighborFinset w \ G.closedNeighborFinset v).filter
    fun y ↦ G.degree y ≤ G.degree w
  have hxS : x ∈ S := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨(G.mem_neighborFinset w x).mpr hwx, ?_⟩,
      hle⟩
    intro hcl
    exact hx ((mem_closedNeighborFinset G v x).mp hcl)
  have hSw : (S : Set V) ⊆ G.neighborSet w := fun y hy ↦
    (G.mem_neighborFinset w y).mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp
      (Finset.mem_coe.mp hy)).1).1
  have hSv : Disjoint (S : Set V) (G.closedNeighborSet v) := by
    rw [Set.disjoint_left]
    intro y hy hycl
    exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp
      (Finset.mem_coe.mp hy)).1).2 ((mem_closedNeighborFinset G v y).mpr hycl)
  let G' := transferEdges G v w (S : Set V)
  have hG' : IsKCyclic G' k := isKCyclic_transferEdges_of_adj hG hvw hSw hSv
  have hlt := sdd_sub_transferEdges_lt_zero G hv hvw ⟨x, hxS⟩
  have hle' := hmax G' hG'
  linarith

private lemma three_le_degree_of_notMem_closedNeighborSet {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ} (hG : IsKCyclic G k)
    (hmax : ∀ (H : SimpleGraph V) [DecidableRel H.Adj],
      IsKCyclic H k → H.symmetricDivisionDegIndex ≤ G.symmetricDivisionDegIndex)
    {v : V} (hv : G.degree v = G.maxDegree) (hind : G.IsIndepSet (G.closedNeighborSet v)ᶜ)
    {x : V} (hx : x ∉ G.closedNeighborSet v) : 3 ≤ G.degree x := by
  classical
  obtain ⟨w, hvw, hwx⟩ := exists_adj_neighbor_of_notMem_closedNeighborSet hG.1 hind hx
  have hvx_ne : v ≠ x := fun h ↦ hx (h ▸ self_mem_closedNeighborSet G v)
  have hsub : ({v, x} : Finset V) ⊆ G.neighborFinset w := by
    intro y hy
    rw [Finset.mem_insert, Finset.mem_singleton] at hy
    rw [G.mem_neighborFinset]
    rcases hy with rfl | rfl
    · exact hvw.symm
    · exact hwx
  have hdw : 2 ≤ G.degree w := by
    rw [← card_neighborFinset_eq_degree, ← Finset.card_pair hvx_ne]
    exact Finset.card_le_card hsub
  have hlt := degree_lt_of_adj_compl hG hmax hv hvw hx hwx
  omega

private lemma edge_partition_degree_sums {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v : V)
    (hind : G.IsIndepSet (G.closedNeighborSet v)ᶜ) :
    let Nv := G.neighborFinset v
    let Ufin := Finset.univ \ G.closedNeighborFinset v
    let Eh := G.edgeFinset.filter fun e ↦ ∀ x ∈ e, x ∈ Nv
    let Ee := G.edgeFinset.filter fun e ↦ ∃ x ∈ e, x ∈ Ufin
    G.edgeFinset.card = G.degree v + Eh.card + Ee.card ∧
      Ee.card = ∑ α ∈ Ufin, G.degree α ∧
      ∑ u ∈ Nv, G.degree u = G.degree v + 2 * Eh.card + Ee.card ∧
      ∀ w ∈ Nv, (Nv ∩ G.neighborFinset w).card ≤ Eh.card := by
  let Nv := G.neighborFinset v
  let Ufin := Finset.univ \ G.closedNeighborFinset v
  let Ev := G.edgeFinset.filter fun e ↦ v ∈ e
  let Eh := G.edgeFinset.filter fun e ↦ ∀ x ∈ e, x ∈ Nv
  let Ee := G.edgeFinset.filter fun e ↦ ∃ x ∈ e, x ∈ Ufin
  have hv_nmem_Nv : v ∉ Nv := fun h ↦ G.loopless.irrefl v ((G.mem_neighborFinset v v).mp h)
  have hdisj_Nv_U : Disjoint Nv Ufin := by
    rw [Finset.disjoint_left]
    intro x hxN hxU
    exact (Finset.mem_sdiff.mp hxU).2 (by
      rw [mem_closedNeighborFinset]
      exact Or.inr ((G.mem_neighborFinset v x).mp hxN))
  have hv_nmem_U : v ∉ Ufin := fun h ↦
    (Finset.mem_sdiff.mp h).2 (self_mem_closedNeighborFinset G v)
  have hV_part : ∀ x : V, x = v ∨ x ∈ Nv ∨ x ∈ Ufin := fun x ↦ by
    by_cases hcl : x ∈ G.closedNeighborFinset v
    · rw [mem_closedNeighborFinset] at hcl
      rcases hcl with rfl | hvx
      · exact Or.inl rfl
      · exact Or.inr (Or.inl ((G.mem_neighborFinset v x).mpr hvx))
    · exact Or.inr (Or.inr (Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hcl⟩))
  have hU_nb_sub : ∀ α ∈ Ufin, G.neighborFinset α ⊆ Nv := fun α hα x hx ↦ by
    have hα_ncl : α ∉ G.closedNeighborSet v := fun hcl ↦
      (Finset.mem_sdiff.mp hα).2 ((mem_closedNeighborFinset G v α).mpr hcl)
    have hαx : G.Adj α x := (G.mem_neighborFinset α x).mp hx
    rcases hV_part x with hxv | hxN | hxU
    · exact absurd (hxv ▸ hαx.symm) fun h ↦ hα_ncl (neighborSet_subset_closedNeighborSet G v h)
    · exact hxN
    · have hx_ncl : x ∉ G.closedNeighborSet v := fun hcl ↦
        (Finset.mem_sdiff.mp hxU).2 ((mem_closedNeighborFinset G v x).mpr hcl)
      exact absurd hαx (hind hα_ncl hx_ncl hαx.ne)
  have hd_vh : Disjoint Ev Eh := Finset.disjoint_left.mpr fun e hev heh ↦
    hv_nmem_Nv ((Finset.mem_filter.mp heh).2 v (Finset.mem_filter.mp hev).2)
  have hd_ve : Disjoint Ev Ee := by
    rw [Finset.disjoint_left]
    intro e hev hee
    induction e using Sym2.ind with | _ a b =>
      have hev' := (Finset.mem_filter.mp hev).2
      have hadj : G.Adj a b := mem_edgeFinset.mp (Finset.mem_filter.mp hev).1
      rcases (Finset.mem_filter.mp hee).2 with ⟨α, hαe, hαU⟩
      have hα_ncl : α ∉ G.closedNeighborSet v := fun hcl ↦
        (Finset.mem_sdiff.mp hαU).2 ((mem_closedNeighborFinset G v α).mpr hcl)
      rw [Sym2.mem_iff] at hev' hαe
      rcases hev' with rfl | rfl <;> rcases hαe with rfl | rfl
      · exact hv_nmem_U hαU
      · exact hα_ncl (neighborSet_subset_closedNeighborSet G v hadj)
      · exact hα_ncl (neighborSet_subset_closedNeighborSet G v hadj.symm)
      · exact hv_nmem_U hαU
  have hd_he : Disjoint Eh Ee := by
    rw [Finset.disjoint_left]
    intro e heh hee
    rcases (Finset.mem_filter.mp hee).2 with ⟨α, hαe, hαU⟩
    exact Finset.disjoint_left.mp hdisj_Nv_U ((Finset.mem_filter.mp heh).2 α hαe) hαU
  have hE_eq : G.edgeFinset = Ev ∪ Eh ∪ Ee := by
    ext e
    constructor
    · intro he
      induction e using Sym2.ind with | _ a b =>
        have hadj : G.Adj a b := mem_edgeFinset.mp he
        rcases hV_part a with rfl | haN | haU <;> rcases hV_part b with rfl | hbN | hbU
        · exact absurd rfl hadj.ne
        · exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inl
            (Finset.mem_filter.mpr ⟨he, Sym2.mem_mk_left a b⟩))))
        · exact Finset.mem_union.mpr (Or.inr
            (Finset.mem_filter.mpr ⟨he, b, Sym2.mem_mk_right a b, hbU⟩))
        · exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inl
            (Finset.mem_filter.mpr ⟨he, Sym2.mem_mk_right a b⟩))))
        · refine Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inr
            (Finset.mem_filter.mpr ⟨he, fun x hx ↦ ?_⟩))))
          rw [Sym2.mem_iff] at hx
          rcases hx with rfl | rfl <;> assumption
        · exact Finset.mem_union.mpr (Or.inr
            (Finset.mem_filter.mpr ⟨he, b, Sym2.mem_mk_right a b, hbU⟩))
        · exact Finset.mem_union.mpr (Or.inr
            (Finset.mem_filter.mpr ⟨he, a, Sym2.mem_mk_left a b, haU⟩))
        · exact Finset.mem_union.mpr (Or.inr
            (Finset.mem_filter.mpr ⟨he, a, Sym2.mem_mk_left a b, haU⟩))
        · have ha_ncl : a ∉ G.closedNeighborSet v := fun hcl ↦
            (Finset.mem_sdiff.mp haU).2 ((mem_closedNeighborFinset G v a).mpr hcl)
          have hb_ncl : b ∉ G.closedNeighborSet v := fun hcl ↦
            (Finset.mem_sdiff.mp hbU).2 ((mem_closedNeighborFinset G v b).mpr hcl)
          exact absurd hadj (hind ha_ncl hb_ncl hadj.ne)
    · intro h
      rcases Finset.mem_union.mp h with h1 | hee
      · rcases Finset.mem_union.mp h1 with hev | heh
        · exact (Finset.mem_filter.mp hev).1
        · exact (Finset.mem_filter.mp heh).1
      · exact (Finset.mem_filter.mp hee).1
  have hEv_eq : Ev = Nv.image (fun u ↦ s(v, u)) := by
    ext e
    constructor
    · intro he
      induction e using Sym2.ind with | _ a b =>
        have hadj : G.Adj a b := mem_edgeFinset.mp (Finset.mem_filter.mp he).1
        have hv_mem := (Finset.mem_filter.mp he).2
        rw [Sym2.mem_iff] at hv_mem
        rw [Finset.mem_image]
        rcases hv_mem with rfl | rfl
        · exact ⟨b, (G.mem_neighborFinset v b).mpr hadj, rfl⟩
        · exact ⟨a, (G.mem_neighborFinset v a).mpr hadj.symm, Sym2.eq_swap⟩
    · intro he
      rcases Finset.mem_image.mp he with ⟨u, hu, rfl⟩
      exact Finset.mem_filter.mpr ⟨mem_edgeFinset.mpr ((G.mem_neighborFinset v u).mp hu),
        Sym2.mem_mk_left v u⟩
  have hEv_card : Ev.card = G.degree v := by
    rw [hEv_eq, Finset.card_image_of_injective Nv (fun x y h ↦ by
      rcases Sym2.eq_iff.mp h with ⟨_, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl),
      card_neighborFinset_eq_degree]
  have hE_card : G.edgeFinset.card = G.degree v + Eh.card + Ee.card := by
    have hd_vhe : Disjoint (Ev ∪ Eh) Ee := Finset.disjoint_union_left.mpr ⟨hd_ve, hd_he⟩
    rw [hE_eq, Finset.card_union_of_disjoint hd_vhe, Finset.card_union_of_disjoint hd_vh, hEv_card]
  have hEe_eq : Ee = Ufin.biUnion fun α ↦ (G.neighborFinset α).image (fun u ↦ s(α, u)) := by
    ext e
    constructor
    · intro he
      induction e using Sym2.ind with | _ a b =>
        have hadj : G.Adj a b := mem_edgeFinset.mp (Finset.mem_filter.mp he).1
        rcases (Finset.mem_filter.mp he).2 with ⟨α, hαe, hαU⟩
        rw [Finset.mem_biUnion]
        rw [Sym2.mem_iff] at hαe
        rcases hαe with hαa | hαb
        · exact ⟨a, hαa ▸ hαU, Finset.mem_image.mpr ⟨b, (G.mem_neighborFinset a b).mpr hadj, rfl⟩⟩
        · exact ⟨b, hαb ▸ hαU, Finset.mem_image.mpr ⟨a, (G.mem_neighborFinset b a).mpr hadj.symm,
            Sym2.eq_swap⟩⟩
    · intro he
      rcases Finset.mem_biUnion.mp he with ⟨α, hαU, he'⟩
      rcases Finset.mem_image.mp he' with ⟨u, hu, rfl⟩
      exact Finset.mem_filter.mpr ⟨mem_edgeFinset.mpr ((G.mem_neighborFinset α u).mp hu),
        α, Sym2.mem_mk_left α u, hαU⟩
  have hEe_card : Ee.card = ∑ α ∈ Ufin, G.degree α := by
    rw [hEe_eq, Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun α _ ↦ ?_
      rw [Finset.card_image_of_injective _ (fun x y h ↦ by
        rcases Sym2.eq_iff.mp h with ⟨_, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl),
        card_neighborFinset_eq_degree]
    · intro α hα β hβ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro e he1 he2
      rcases Finset.mem_image.mp he1 with ⟨u1, hu1, rfl⟩
      rcases Finset.mem_image.mp he2 with ⟨u2, hu2, heq⟩
      have hu1N : u1 ∈ Nv := hU_nb_sub α hα hu1
      rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact hne h1.symm
      · exact Finset.disjoint_left.mp hdisj_Nv_U hu1N (h1 ▸ hβ)
  have hdeg_sum_Nv : ∑ u ∈ Nv, G.degree u = G.degree v + 2 * Eh.card + Ee.card := by
    have hlhs : ∑ u ∈ Nv, G.degree u =
        ∑ u ∈ Nv, ∑ e ∈ G.edgeFinset, if u ∈ e then (1 : ℕ) else 0 := by
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      have heq : G.edgeFinset.filter (fun e ↦ u ∈ e) =
          (G.neighborFinset u).image (fun y ↦ s(u, y)) := by
        ext e
        constructor
        · intro he
          induction e using Sym2.ind with | _ a b =>
            have hadj : G.Adj a b := mem_edgeFinset.mp (Finset.mem_filter.mp he).1
            rcases Sym2.mem_iff.mp (Finset.mem_filter.mp he).2 with hua | hub
            · exact Finset.mem_image.mpr
                ⟨b, (G.mem_neighborFinset u b).mpr (hua ▸ hadj), by rw [hua]⟩
            · exact Finset.mem_image.mpr
                ⟨a, (G.mem_neighborFinset u a).mpr (hub ▸ hadj.symm), by rw [hub, Sym2.eq_swap]⟩
        · intro he
          rcases Finset.mem_image.mp he with ⟨y, hy, rfl⟩
          exact Finset.mem_filter.mpr ⟨mem_edgeFinset.mpr ((G.mem_neighborFinset u y).mp hy),
            Sym2.mem_mk_left u y⟩
      rw [← Finset.sum_filter, heq, Finset.sum_const, smul_eq_mul, mul_one,
        Finset.card_image_of_injective _ (fun x y h ↦ by
          rcases Sym2.eq_iff.mp h with ⟨_, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl),
        card_neighborFinset_eq_degree]
    have hrhs : ∑ e ∈ G.edgeFinset, ∑ u ∈ Nv, (if u ∈ e then (1 : ℕ) else 0) =
        G.degree v + 2 * Eh.card + Ee.card := by
      have hd_vhe : Disjoint (Ev ∪ Eh) Ee := Finset.disjoint_union_left.mpr ⟨hd_ve, hd_he⟩
      rw [hE_eq, Finset.sum_union hd_vhe, Finset.sum_union hd_vh]
      have hsum_Ev : ∑ e ∈ Ev, ∑ u ∈ Nv, (if u ∈ e then (1 : ℕ) else 0) = G.degree v := by
        calc
          ∑ e ∈ Ev, ∑ u ∈ Nv, (if u ∈ e then (1 : ℕ) else 0)
            = ∑ _e ∈ Ev, (1 : ℕ) := by
              refine Finset.sum_congr rfl fun e he ↦ ?_
              rw [hEv_eq] at he
              rcases Finset.mem_image.mp he with ⟨u0, hu0, rfl⟩
              have hflt : Nv.filter (fun u ↦ u ∈ s(v, u0)) = {u0} := by
                ext u
                simp only [Finset.mem_filter, Sym2.mem_iff, Finset.mem_singleton]
                constructor
                · rintro ⟨huN, rfl | rfl⟩
                  · exact absurd huN hv_nmem_Nv
                  · rfl
                · rintro rfl
                  exact ⟨hu0, Or.inr rfl⟩
              rw [← Finset.sum_filter, hflt, Finset.sum_singleton]
          _ = Ev.card := by simp
          _ = G.degree v := hEv_card
      have hsum_Eh : ∑ e ∈ Eh, ∑ u ∈ Nv, (if u ∈ e then (1 : ℕ) else 0) = 2 * Eh.card := by
        calc
          ∑ e ∈ Eh, ∑ u ∈ Nv, (if u ∈ e then (1 : ℕ) else 0)
            = ∑ _e ∈ Eh, (2 : ℕ) := by
              refine Finset.sum_congr rfl fun e he ↦ ?_
              induction e using Sym2.ind with | _ a b =>
                have hadj : G.Adj a b := mem_edgeFinset.mp (Finset.mem_filter.mp he).1
                have haN : a ∈ Nv := (Finset.mem_filter.mp he).2 a (Sym2.mem_mk_left a b)
                have hbN : b ∈ Nv := (Finset.mem_filter.mp he).2 b (Sym2.mem_mk_right a b)
                have hflt : Nv.filter (fun u ↦ u ∈ s(a, b)) = {a, b} := by
                  ext u
                  simp only [Finset.mem_filter, Sym2.mem_iff, Finset.mem_insert,
                    Finset.mem_singleton]
                  exact ⟨fun ⟨_, hu⟩ ↦ hu, fun hu ↦ ⟨by rcases hu with rfl | rfl <;> assumption,
                    hu⟩⟩
                rw [← Finset.sum_filter, hflt, Finset.sum_pair hadj.ne]
          _ = 2 * Eh.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      have hsum_Ee : ∑ e ∈ Ee, ∑ u ∈ Nv, (if u ∈ e then (1 : ℕ) else 0) = Ee.card := by
        calc
          ∑ e ∈ Ee, ∑ u ∈ Nv, (if u ∈ e then (1 : ℕ) else 0)
            = ∑ _e ∈ Ee, (1 : ℕ) := by
              refine Finset.sum_congr rfl fun e he ↦ ?_
              induction e using Sym2.ind with | _ a b =>
                have hadj : G.Adj a b := mem_edgeFinset.mp (Finset.mem_filter.mp he).1
                rcases (Finset.mem_filter.mp he).2 with ⟨α, hαe, hαU⟩
                rw [Sym2.mem_iff] at hαe
                rcases hαe with hαa | hαb
                · have hbN : b ∈ Nv :=
                    hU_nb_sub α hαU ((G.mem_neighborFinset α b).mpr (hαa ▸ hadj))
                  have hflt : Nv.filter (fun u ↦ u ∈ s(a, b)) = {b} := by
                    ext u
                    simp only [Finset.mem_filter, Sym2.mem_iff, Finset.mem_singleton]
                    constructor
                    · rintro ⟨huN, hua | hub⟩
                      · exact absurd (hαa ▸ hαU) (Finset.disjoint_left.mp hdisj_Nv_U (hua ▸ huN))
                      · exact hub
                    · rintro rfl
                      exact ⟨hbN, Or.inr rfl⟩
                  rw [← Finset.sum_filter, hflt, Finset.sum_singleton]
                · have haN : a ∈ Nv :=
                    hU_nb_sub α hαU ((G.mem_neighborFinset α a).mpr (hαb ▸ hadj.symm))
                  have hflt : Nv.filter (fun u ↦ u ∈ s(a, b)) = {a} := by
                    ext u
                    simp only [Finset.mem_filter, Sym2.mem_iff, Finset.mem_singleton]
                    constructor
                    · rintro ⟨huN, hua | hub⟩
                      · exact hua
                      · exact absurd (hαb ▸ hαU) (Finset.disjoint_left.mp hdisj_Nv_U (hub ▸ huN))
                    · rintro rfl
                      exact ⟨haN, Or.inl rfl⟩
                  rw [← Finset.sum_filter, hflt, Finset.sum_singleton]
          _ = Ee.card := by simp
      rw [hsum_Ev, hsum_Eh, hsum_Ee]
    rw [hlhs, Finset.sum_comm, hrhs]
  have hle_h : ∀ w ∈ Nv, (Nv ∩ G.neighborFinset w).card ≤ Eh.card := by
    intro w hwN
    let img := (Nv ∩ G.neighborFinset w).image fun y ↦ s(w, y)
    have hcard : img.card = (Nv ∩ G.neighborFinset w).card :=
      Finset.card_image_of_injective _ (fun x y h ↦ by
        rcases Sym2.eq_iff.mp h with ⟨_, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl)
    have hsub : img ⊆ Eh := by
      intro e he
      rcases Finset.mem_image.mp he with ⟨y, hy, rfl⟩
      have hyN : y ∈ Nv := (Finset.mem_inter.mp hy).1
      have hwy : G.Adj w y := (G.mem_neighborFinset w y).mp (Finset.mem_inter.mp hy).2
      refine Finset.mem_filter.mpr ⟨mem_edgeFinset.mpr hwy, fun x hx ↦ ?_⟩
      rcases Sym2.mem_iff.mp hx with rfl | rfl <;> assumption
    rw [← hcard]
    exact Finset.card_le_card hsub
  exact ⟨hE_card, hEe_card, hdeg_sum_Nv, hle_h⟩

private lemma cauchy_schwarz_sum_inv {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (N1 : Finset V) (hne : N1.Nonempty)
    (hpos : ∀ z ∈ N1, (0 : ℝ) < G.degree z)
    (hsum_lt : ∑ z ∈ N1, (G.degree z : ℝ) < 4 * (N1.card : ℝ)) :
    (N1.card : ℝ) / 4 < ∑ z ∈ N1, (1 : ℝ) / G.degree z := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq N1
    (fun z ↦ Real.sqrt (G.degree z : ℝ)) (fun z ↦ 1 / Real.sqrt (G.degree z : ℝ))
  have hlhs : ∑ z ∈ N1, Real.sqrt (G.degree z : ℝ) * (1 / Real.sqrt (G.degree z : ℝ)) =
      (N1.card : ℝ) := by
    calc
      ∑ z ∈ N1, Real.sqrt (G.degree z : ℝ) * (1 / Real.sqrt (G.degree z : ℝ))
        = ∑ _z ∈ N1, (1 : ℝ) := by
          refine Finset.sum_congr rfl fun z hz ↦ ?_
          have hsq : Real.sqrt (G.degree z : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (hpos z hz)).ne'
          field_simp [hsq]
      _ = (N1.card : ℝ) := by simp
  have hrhs1 : ∑ z ∈ N1, (Real.sqrt (G.degree z : ℝ)) ^ 2 = ∑ z ∈ N1, (G.degree z : ℝ) := by
    refine Finset.sum_congr rfl fun z hz ↦ ?_
    rw [sq, Real.mul_self_sqrt (hpos z hz).le]
  have hrhs2 : ∑ z ∈ N1, (1 / Real.sqrt (G.degree z : ℝ)) ^ 2 =
      ∑ z ∈ N1, (1 : ℝ) / G.degree z := by
    refine Finset.sum_congr rfl fun z hz ↦ ?_
    rw [div_pow, one_pow, sq, Real.mul_self_sqrt (hpos z hz).le]
  rw [hlhs, hrhs1, hrhs2] at hcs
  have hcard_pos : (0 : ℝ) < N1.card := Nat.cast_pos.mpr (Finset.card_pos.mpr hne)
  have hinv_pos : 0 < ∑ z ∈ N1, (1 : ℝ) / G.degree z :=
    Finset.sum_pos (fun z hz ↦ one_div_pos.mpr (hpos z hz)) hne
  have hmul : (N1.card : ℝ) ^ 2 < (4 * (N1.card : ℝ)) * ∑ z ∈ N1, (1 : ℝ) / G.degree z := by
    calc
      (N1.card : ℝ) ^ 2 ≤ (∑ z ∈ N1, (G.degree z : ℝ)) * ∑ z ∈ N1, (1 : ℝ) / G.degree z := hcs
      _ < (4 * (N1.card : ℝ)) * ∑ z ∈ N1, (1 : ℝ) / G.degree z :=
        mul_lt_mul_of_pos_right hsum_lt hinv_pos
  nlinarith

private lemma theta_pos {p q Δ : ℕ} (hp1 : 1 ≤ p) (hq1 : 1 ≤ q) (hΔ : p + q ≤ Δ) :
    0 < (q : ℝ) / 4 - 4 * (q : ℝ) / ((Δ : ℝ) * ((Δ : ℝ) + q)) -
      ((Δ : ℝ) - p + 2 * q) / (((Δ : ℝ) + q) * ((p : ℝ) + q)) +
      (q : ℝ) * ((Δ : ℝ) + p + q) ^ 2 /
        ((p : ℝ) * Δ * ((p : ℝ) + q) * ((Δ : ℝ) + q)) := by
  have hpR : (1 : ℝ) ≤ p := by exact_mod_cast hp1
  have hqR : (1 : ℝ) ≤ q := by exact_mod_cast hq1
  have hΔR : (p : ℝ) + q ≤ Δ := by exact_mod_cast hΔ
  have hp_pos : (0 : ℝ) < p := by linarith
  have hq_pos : (0 : ℝ) < q := by linarith
  have hΔ_pos : (0 : ℝ) < Δ := by linarith
  have hpq_pos : (0 : ℝ) < (p : ℝ) + q := by linarith
  have hΔq_pos : (0 : ℝ) < (Δ : ℝ) + q := by linarith
  have hden : 0 < 4 * (Δ : ℝ) * p * ((p : ℝ) + q) * ((Δ : ℝ) + q) := by positivity
  let Θ : ℝ := (q : ℝ) / 4 - 4 * (q : ℝ) / ((Δ : ℝ) * ((Δ : ℝ) + q)) -
    ((Δ : ℝ) - p + 2 * q) / (((Δ : ℝ) + q) * ((p : ℝ) + q)) +
    (q : ℝ) * ((Δ : ℝ) + p + q) ^ 2 /
      ((p : ℝ) * Δ * ((p : ℝ) + q) * ((Δ : ℝ) + q))
  change 0 < Θ
  have hid : 4 * (Δ : ℝ) * p * ((p : ℝ) + q) * ((Δ : ℝ) + q) * Θ =
      ((p : ℝ) * q * ((p : ℝ) + q) - 4 * ((p : ℝ) - q)) * ((Δ : ℝ) - p - q) ^ 2 +
      (2 * (p : ℝ) ^ 3 * q + (p : ℝ) ^ 2 * (5 * (q : ℝ) ^ 2 - 4) +
        3 * (p : ℝ) * (q : ℝ) ^ 3 + 16 * (q : ℝ) ^ 2) * ((Δ : ℝ) - p - q) +
      (q : ℝ) * ((p : ℝ) + q) * ((p : ℝ) * ((p : ℝ) + q) * ((p : ℝ) + 2 * q) -
        12 * p + 16 * q) := by
    dsimp only [Θ]
    field_simp [hp_pos.ne', hΔ_pos.ne', hpq_pos.ne', hΔq_pos.ne']
    ring
  have hdiff_nn : (0 : ℝ) ≤ (Δ : ℝ) - p - q := by linarith
  have hA : 0 < (p : ℝ) * q * ((p : ℝ) + q) - 4 * ((p : ℝ) - q) := by
    have h1 : (p : ℝ) * ((p : ℝ) + 1) ≤ (p : ℝ) * q * ((p : ℝ) + q) := by
      have hq1_mul : (p : ℝ) * 1 ≤ (p : ℝ) * q := mul_le_mul_of_nonneg_left hqR hp_pos.le
      simpa [mul_one] using mul_le_mul hq1_mul (by linarith : (p : ℝ) + 1 ≤ p + q)
        (by positivity) (by positivity)
    have h2 : (p : ℝ) - q ≤ (p : ℝ) - 1 := by linarith
    have h3 : (0 : ℝ) < (p : ℝ) * ((p : ℝ) + 1) - 4 * ((p : ℝ) - 1) := by
      nlinarith [sq_nonneg ((p : ℝ) - 3 / 2)]
    linarith
  have hB : 0 < 2 * (p : ℝ) ^ 3 * q + (p : ℝ) ^ 2 * (5 * (q : ℝ) ^ 2 - 4) +
      3 * (p : ℝ) * (q : ℝ) ^ 3 + 16 * (q : ℝ) ^ 2 := by
    have hq2 : 0 < 5 * (q : ℝ) ^ 2 - 4 := by nlinarith
    nlinarith [sq_nonneg (p : ℝ), mul_pos (sq_pos_of_pos hp_pos) hq2]
  have hC : 0 < (p : ℝ) * ((p : ℝ) + q) * ((p : ℝ) + 2 * q) - 12 * p + 16 * q := by
    have hmono : (p : ℝ) * ((p : ℝ) + 1) * ((p : ℝ) + 2) - 12 * p + 16 ≤
        (p : ℝ) * ((p : ℝ) + q) * ((p : ℝ) + 2 * q) - 12 * p + 16 * q := by
      have ha : (p : ℝ) * ((p : ℝ) + 1) ≤ (p : ℝ) * ((p : ℝ) + q) :=
        mul_le_mul_of_nonneg_left (by linarith) hp_pos.le
      have hb : (p : ℝ) * ((p : ℝ) + 1) * ((p : ℝ) + 2) ≤
          (p : ℝ) * ((p : ℝ) + q) * ((p : ℝ) + 2 * q) :=
        mul_le_mul ha (by linarith) (by positivity) (by positivity)
      linarith
    have hbase : 0 < (p : ℝ) * ((p : ℝ) + 1) * ((p : ℝ) + 2) - 12 * p + 16 := by
      rcases Nat.eq_or_lt_of_le hp1 with rfl | hp2
      · norm_num
      · have hp2R : (2 : ℝ) ≤ p := by exact_mod_cast hp2
        have h1 : (0 : ℝ) ≤ ((p : ℝ) + 1) * ((p : ℝ) + 2) - 12 := by nlinarith
        nlinarith
    linarith
  have hprod : 0 < 4 * (Δ : ℝ) * p * ((p : ℝ) + q) * ((Δ : ℝ) + q) * Θ := by
    rw [hid]
    have hT1 : 0 ≤ ((p : ℝ) * q * ((p : ℝ) + q) - 4 * ((p : ℝ) - q)) * ((Δ : ℝ) - p - q) ^ 2 :=
      mul_nonneg hA.le (sq_nonneg _)
    have hT2 : 0 ≤ (2 * (p : ℝ) ^ 3 * q + (p : ℝ) ^ 2 * (5 * (q : ℝ) ^ 2 - 4) +
        3 * (p : ℝ) * (q : ℝ) ^ 3 + 16 * (q : ℝ) ^ 2) * ((Δ : ℝ) - p - q) :=
      mul_nonneg hB.le hdiff_nn
    have hT3 : 0 < (q : ℝ) * ((p : ℝ) + q) *
        ((p : ℝ) * ((p : ℝ) + q) * ((p : ℝ) + 2 * q) - 12 * p + 16 * q) := by positivity
    linarith
  exact (mul_pos_iff_of_pos_left hden).mp hprod

private lemma nat_sum_z_lt {Δ p q r c S : ℕ} (hq : 1 ≤ q) (hp : 1 ≤ p) (hΔ : Δ = p + c)
    (h1 : q * (p + q) + p + r ≤ Δ + 2 * q) (h2 : S + 3 * p + q ≤ 3 * Δ + r) : S < 4 * c := by
  have hmul : q * 2 ≤ q * (p + q) := Nat.mul_le_mul_left q (by omega : 2 ≤ p + q)
  omega

private lemma real_four_add_lt {a₀ a₁ a₂ a₃ b₁ b₃ rhs : ℝ}
    (h1 : a₁ ≤ b₁) (h2 : a₂ ≤ 0) (h3 : a₃ < b₃)
    (heq : a₀ + b₁ + 0 + b₃ + 0 = rhs) :
    a₀ + a₁ + a₂ + a₃ + 0 < rhs := by
  linarith

end Helpers

section MainTheorem

/-- If a graph `G` of order `n` maximizes the symmetric division deg index among all `k`-cyclic
graphs on `V` (`k + 2 ≤ Fintype.card V`), then its maximum degree equals `Fintype.card V - 1`. -/
theorem maxDegree_eq_card_sub_one_of_isMax_sdd {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ} (hk : k + 2 ≤ Fintype.card V)
    (hG : IsKCyclic G k)
    (hmax : ∀ (H : SimpleGraph V) [DecidableRel H.Adj],
      IsKCyclic H k → H.symmetricDivisionDegIndex ≤ G.symmetricDivisionDegIndex) :
    G.maxDegree = Fintype.card V - 1 := by
  by_cases hn3 : Fintype.card V ≤ 3
  · exact maxDegree_eq_card_sub_one_of_card_le_three hk hn3 hG
  · classical
    have hn4 : 4 ≤ Fintype.card V := by omega
    have hneV : Nonempty V := Fintype.card_pos_iff.mp (by omega)
    by_contra hmax_ne
    have hlt_n : G.maxDegree < Fintype.card V := G.maxDegree_lt_card_verts
    have hΔ_le : G.maxDegree ≤ Fintype.card V - 2 := by omega
    obtain ⟨v, hv'⟩ := G.exists_maximal_degree_vertex
    have hv : G.degree v = G.maxDegree := hv'.symm
    let Δ := G.maxDegree
    have hind : G.IsIndepSet (G.closedNeighborSet v)ᶜ :=
      isIndepSet_compl_closedNeighborSet_of_isMax_sdd hG hmax hv
    let Nv := G.neighborFinset v
    let Ufin := Finset.univ \ G.closedNeighborFinset v
    have hcl_card : (G.closedNeighborFinset v).card = Δ + 1 := by
      have hcl_eq : G.closedNeighborFinset v = insert v Nv := by
        ext x
        simp [Nv, mem_closedNeighborFinset, G.mem_neighborFinset]
      have hv_nmem : v ∉ Nv := fun h ↦ G.loopless.irrefl v ((G.mem_neighborFinset v v).mp h)
      rw [hcl_eq, Finset.card_insert_of_notMem hv_nmem, card_neighborFinset_eq_degree, hv]
    have hsub_cl : G.closedNeighborFinset v ⊆ Finset.univ := Finset.subset_univ _
    have hr_eq : Ufin.card + (Δ + 1) = Fintype.card V := by
      rw [← hcl_card]
      have hs := Finset.card_sdiff_add_card_eq_card hsub_cl
      simpa [Ufin] using hs
    let r := Ufin.card
    have hr_pos : 1 ≤ r := by omega
    obtain ⟨x0, hx0U⟩ := Finset.card_pos.mp (by omega : 0 < Ufin.card)
    have hx0_ncl : x0 ∉ G.closedNeighborSet v := fun hcl ↦
      (Finset.mem_sdiff.mp hx0U).2 ((mem_closedNeighborFinset G v x0).mpr hcl)
    obtain ⟨w, hvw, hwx0⟩ := exists_adj_neighbor_of_notMem_closedNeighborSet hG.1 hind hx0_ncl
    let X : Finset V := G.neighborFinset w \ G.closedNeighborFinset v
    let Nvw : Finset V := Nv ∩ G.neighborFinset w
    let N1 : Finset V := Nv \ G.closedNeighborFinset w
    let q := X.card
    let p := 1 + Nvw.card
    have hwN : w ∈ Nv := (G.mem_neighborFinset v w).mpr hvw
    have hv_mem_w : v ∈ G.neighborFinset w := (G.mem_neighborFinset w v).mpr hvw.symm
    have hx0X : x0 ∈ X := Finset.mem_sdiff.mpr
      ⟨(G.mem_neighborFinset w x0).mpr hwx0,
        fun hcl ↦ hx0_ncl ((mem_closedNeighborFinset G v x0).mp hcl)⟩
    have hq_pos : 1 ≤ q := Finset.card_pos.mpr ⟨x0, hx0X⟩
    have hp_pos : 1 ≤ p := Nat.le_add_right 1 _
    have hXw : (X : Set V) ⊆ G.neighborSet w := fun x hx ↦
      (G.mem_neighborFinset w x).mp (Finset.mem_sdiff.mp (Finset.mem_coe.mp hx)).1
    have hXv : Disjoint (X : Set V) (G.closedNeighborSet v) := by
      rw [Set.disjoint_left]
      intro x hx hxcl
      exact (Finset.mem_sdiff.mp (Finset.mem_coe.mp hx)).2
        ((mem_closedNeighborFinset G v x).mpr hxcl)
    have hNw_part : G.neighborFinset w = insert v (Nvw ∪ X) := by
      ext y
      simp only [Nvw, X, Nv, Finset.mem_insert, Finset.mem_union, Finset.mem_inter,
        Finset.mem_sdiff, G.mem_neighborFinset, mem_closedNeighborFinset]
      constructor
      · intro hwy
        by_cases hyv : y = v
        · exact Or.inl hyv
        · by_cases hvy : G.Adj v y
          · exact Or.inr (Or.inl ⟨hvy, hwy⟩)
          · exact Or.inr (Or.inr ⟨hwy, by rintro (rfl | h); exacts [hyv rfl, hvy h]⟩)
      · rintro (rfl | ⟨_, hwy⟩ | ⟨hwy, _⟩)
        · exact hvw.symm
        · exact hwy
        · exact hwy
    have hv_nmem_union : v ∉ Nvw ∪ X := by
      rw [Finset.mem_union, not_or]
      refine ⟨fun h ↦ G.loopless.irrefl v ((G.mem_neighborFinset v v).mp
        (Finset.mem_inter.mp h).1), ?_⟩
      intro h
      exact (Finset.mem_sdiff.mp h).2 (self_mem_closedNeighborFinset G v)
    have hdisj_Nvw_X : Disjoint Nvw X := by
      rw [Finset.disjoint_left]
      intro y hy hyX
      exact (Finset.mem_sdiff.mp hyX).2 ((mem_closedNeighborFinset G v y).mpr
        (Or.inr ((G.mem_neighborFinset v y).mp (Finset.mem_inter.mp hy).1)))
    have hdw_eq : G.degree w = p + q := by
      rw [← card_neighborFinset_eq_degree, hNw_part, Finset.card_insert_of_notMem hv_nmem_union,
        Finset.card_union_of_disjoint hdisj_Nvw_X]
      dsimp only [p, q]
      omega
    have hNv_part : Nv = insert w (Nvw ∪ N1) := by
      ext z
      simp only [Nvw, N1, Nv, Finset.mem_insert, Finset.mem_union, Finset.mem_inter,
        Finset.mem_sdiff, G.mem_neighborFinset, mem_closedNeighborFinset]
      constructor
      · intro hvz
        by_cases hzw : z = w
        · exact Or.inl hzw
        · by_cases hwz : G.Adj w z
          · exact Or.inr (Or.inl ⟨hvz, hwz⟩)
          · exact Or.inr (Or.inr ⟨hvz, by rintro (rfl | h); exacts [hzw rfl, hwz h]⟩)
      · rintro (rfl | ⟨hvz, _⟩ | ⟨hvz, _⟩)
        · exact hvw
        · exact hvz
        · exact hvz
    have hw_nmem_union : w ∉ Nvw ∪ N1 := by
      rw [Finset.mem_union, not_or]
      refine ⟨fun h ↦ G.loopless.irrefl w ((G.mem_neighborFinset w w).mp
        (Finset.mem_inter.mp h).2), ?_⟩
      intro h
      exact (Finset.mem_sdiff.mp h).2 (self_mem_closedNeighborFinset G w)
    have hdisj_Nvw_N1 : Disjoint Nvw N1 := by
      rw [Finset.disjoint_left]
      intro z hz hz1
      exact (Finset.mem_sdiff.mp hz1).2 ((mem_closedNeighborFinset G w z).mpr
        (Or.inr ((G.mem_neighborFinset w z).mp (Finset.mem_inter.mp hz).2)))
    have hΔ_eq : Δ = p + N1.card := by
      dsimp only [Δ]
      rw [← hv, ← card_neighborFinset_eq_degree]
      change Nv.card = p + N1.card
      rw [hNv_part, Finset.card_insert_of_notMem hw_nmem_union,
        Finset.card_union_of_disjoint hdisj_Nvw_N1]
      dsimp only [p]
      omega
    have hdw_le_Δ : p + q ≤ Δ := by
      dsimp only [Δ]
      rw [← hdw_eq]
      exact G.degree_le_maxDegree w
    have hpart := edge_partition_degree_sums G v hind
    dsimp only at hpart
    rcases hpart with ⟨hE_card, hEe_card, hNv_sum, hle_h⟩
    have hNvw_le_h : Nvw.card ≤ (G.edgeFinset.filter fun e ↦ ∀ x ∈ e, x ∈ Nv).card :=
      hle_h w hwN
    let h := (G.edgeFinset.filter fun e ↦ ∀ x ∈ e, x ∈ Nv).card
    let e := (G.edgeFinset.filter fun e ↦ ∃ x ∈ e, x ∈ Ufin).card
    have hE_le : h + e + 1 ≤ Δ + 2 * r := by
      have h1 : G.edgeFinset.card + 1 = Fintype.card V + k := hG.2
      have h2 : G.edgeFinset.card = Δ + h + e := by rw [hE_card, hv]
      omega
    have hU_ge3 : ∀ α ∈ Ufin, 3 ≤ G.degree α := by
      intro α hα
      have hα_ncl : α ∉ G.closedNeighborSet v := fun hcl ↦
        (Finset.mem_sdiff.mp hα).2 ((mem_closedNeighborFinset G v α).mpr hcl)
      exact three_le_degree_of_notMem_closedNeighborSet hG hmax hv hind hα_ncl
    have h3r_le_e : 3 * r ≤ e := by
      have hsum3 : ∑ _α ∈ Ufin, (3 : ℕ) ≤ ∑ α ∈ Ufin, G.degree α := Finset.sum_le_sum hU_ge3
      rw [Finset.sum_const, smul_eq_mul, mul_comm, ← hEe_card] at hsum3
      exact hsum3
    have hh_le : h + r + 1 ≤ Δ := by omega
    have hpe_le : p + e ≤ Δ + 2 * r := by
      have hp_eq : p = 1 + Nvw.card := rfl
      omega
    have hXU : X ⊆ Ufin := by
      intro x hx
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, ?_⟩
      exact (Finset.mem_sdiff.mp hx).2
    have hq_le_r : q ≤ r := Finset.card_le_card hXU
    have hEe_split : e = ∑ x ∈ X, G.degree x + ∑ α ∈ Ufin \ X, G.degree α := by
      change (G.edgeFinset.filter fun e ↦ ∃ x ∈ e, x ∈ Ufin).card = _
      rw [hEe_card, ← Finset.sum_sdiff hXU, add_comm]
    have hrest_ge3 : 3 * (r - q) ≤ ∑ α ∈ Ufin \ X, G.degree α := by
      have h1 : ∑ _α ∈ Ufin \ X, (3 : ℕ) ≤ ∑ α ∈ Ufin \ X, G.degree α :=
        Finset.sum_le_sum fun α hα ↦ hU_ge3 α (Finset.mem_sdiff.mp hα).1
      rw [Finset.sum_const, smul_eq_mul, Finset.card_sdiff_of_subset hXU] at h1
      dsimp only [r, q] at h1 ⊢
      omega
    have hsum_x_r : (∑ x ∈ X, G.degree x) + p + r ≤ Δ + 3 * q := by omega
    have hsum_x_upper : (∑ x ∈ X, G.degree x) + p ≤ Δ + 2 * q := by omega
    have hdx_ge : ∀ x ∈ X, p + q + 1 ≤ G.degree x := by
      intro x hx
      have hwx : G.Adj w x := (G.mem_neighborFinset w x).mp (Finset.mem_sdiff.mp hx).1
      have hx_ncl : x ∉ G.closedNeighborSet v := fun hcl ↦
        (Finset.mem_sdiff.mp hx).2 ((mem_closedNeighborFinset G v x).mpr hcl)
      have hlt := degree_lt_of_adj_compl hG hmax hv hvw hx_ncl hwx
      omega
    have hq_dx : q * (p + q + 1) ≤ ∑ x ∈ X, G.degree x := by
      have h1 := Finset.sum_le_sum hdx_ge
      rwa [Finset.sum_const, smul_eq_mul] at h1
    have hdelta_p_r : q * (p + q) + p + r ≤ Δ + 2 * q := by nlinarith
    have hN1_pos : 1 ≤ N1.card := by nlinarith
    have hNvw_ge2 : ∀ y ∈ Nvw, 2 ≤ G.degree y := by
      intro y hy
      have hvy : G.Adj v y := (G.mem_neighborFinset v y).mp (Finset.mem_inter.mp hy).1
      have hwy : G.Adj w y := (G.mem_neighborFinset w y).mp (Finset.mem_inter.mp hy).2
      have hsub : ({v, w} : Finset V) ⊆ G.neighborFinset y := by
        intro t ht
        rw [Finset.mem_insert, Finset.mem_singleton] at ht
        rw [G.mem_neighborFinset]
        rcases ht with rfl | rfl
        · exact hvy.symm
        · exact hwy.symm
      rw [← card_neighborFinset_eq_degree, ← Finset.card_pair hvw.ne]
      exact Finset.card_le_card hsub
    have hNv_split : ∑ u ∈ Nv, G.degree u =
        G.degree w + ∑ y ∈ Nvw, G.degree y + ∑ z ∈ N1, G.degree z := by
      rw [hNv_part, Finset.sum_insert hw_nmem_union, Finset.sum_union hdisj_Nvw_N1]
      ring
    have hsum_Nvw_ge : 2 * Nvw.card ≤ ∑ y ∈ Nvw, G.degree y := by
      have h1 := Finset.sum_le_sum hNvw_ge2
      rwa [Finset.sum_const, smul_eq_mul, mul_comm] at h1
    have hsum_z_first : (∑ z ∈ N1, G.degree z) + 3 * p + q ≤ 3 * Δ + r := by
      have h1 : ∑ u ∈ Nv, G.degree u = Δ + 2 * h + e := by
        rw [hNv_sum, hv]
      omega
    have hsum_z_lt_nat : ∑ z ∈ N1, G.degree z < 4 * N1.card :=
      nat_sum_z_lt hq_pos hp_pos hΔ_eq hdelta_p_r hsum_z_first
    have hN1_ne : N1.Nonempty := Finset.card_pos.mp hN1_pos
    have hN1_posR : ∀ z ∈ N1, (0 : ℝ) < G.degree z := fun z hz ↦ by
      have hvz : G.Adj v z := (G.mem_neighborFinset v z).mp (Finset.mem_sdiff.mp hz).1
      exact Nat.cast_pos.mpr hvz.degree_pos_right
    have hsum_z_lt : ∑ z ∈ N1, (G.degree z : ℝ) < 4 * (N1.card : ℝ) := by
      exact_mod_cast hsum_z_lt_nat
    have hcs := cauchy_schwarz_sum_inv G N1 hN1_ne hN1_posR hsum_z_lt
    let G' := transferEdges G v w (X : Set V)
    have hG' : IsKCyclic G' k := isKCyclic_transferEdges_of_adj hG hvw hXw hXv
    have hdiff_eq := sdd_sub_transferEdges_eq G hvw.ne hXw hXv
    have hpR : (0 : ℝ) < p := Nat.cast_pos.mpr hp_pos
    have hqR : (0 : ℝ) < q := Nat.cast_pos.mpr hq_pos
    have hΔR : (0 : ℝ) < Δ := Nat.cast_pos.mpr (by omega : 0 < Δ)
    have hpqR : (0 : ℝ) < (p : ℝ) + q := by linarith
    have hΔqR : (0 : ℝ) < (Δ : ℝ) + q := by linarith
    have hN1_cardR : (N1.card : ℝ) = (Δ : ℝ) - p := by
      have : (Δ : ℝ) = p + N1.card := by exact_mod_cast hΔ_eq
      linarith
    have hΔ_sub_p : (0 : ℝ) < (Δ : ℝ) - p := by rw [← hN1_cardR]; exact Nat.cast_pos.mpr hN1_pos
    have hterm0 : sddWeight (G.degree v : ℝ) (G.degree w : ℝ) -
        sddWeight ((G.degree v + X.card : ℕ) : ℝ) ((G.degree w - X.card : ℕ) : ℝ) =
        -((q : ℝ) * ((Δ : ℝ) + p + q) ^ 2 * ((Δ : ℝ) - p)) /
          ((p : ℝ) * Δ * ((p : ℝ) + q) * ((Δ : ℝ) + q)) := by
      have hgv : (G.degree v : ℝ) = Δ := by exact_mod_cast hv
      have hgw : (G.degree w : ℝ) = (p : ℝ) + q := by exact_mod_cast hdw_eq
      have hadd : ((G.degree v + X.card : ℕ) : ℝ) = (Δ : ℝ) + q := by
        push_cast; rw [hgv]
      have hsub : ((G.degree w - X.card : ℕ) : ℝ) = p := by
        have : G.degree w - X.card = p := by rw [hdw_eq]; exact Nat.add_sub_cancel p q
        exact_mod_cast this
      rw [hgv, hgw, hadd, hsub]
      exact sddWeight_bridge_sub_eq hΔR.ne' hpR.ne' hpqR.ne' hΔqR.ne'
    have hterm1 : ∑ u ∈ N1,
        (sddWeight (G.degree v : ℝ) (G.degree u : ℝ) -
          sddWeight ((G.degree v + X.card : ℕ) : ℝ) (G.degree u : ℝ)) ≤
        -((Δ : ℝ) - p) * ((q : ℝ) / 4 - 4 * (q : ℝ) / ((Δ : ℝ) * ((Δ : ℝ) + q))) := by
      have hid1 : ∑ u ∈ N1,
          (sddWeight (G.degree v : ℝ) (G.degree u : ℝ) -
            sddWeight ((G.degree v + X.card : ℕ) : ℝ) (G.degree u : ℝ)) =
          -(q : ℝ) * ∑ u ∈ N1, ((1 : ℝ) / G.degree u -
            (G.degree u : ℝ) / ((Δ : ℝ) * ((Δ : ℝ) + q))) := by
        calc
          ∑ u ∈ N1, (sddWeight (G.degree v : ℝ) (G.degree u : ℝ) -
              sddWeight ((G.degree v + X.card : ℕ) : ℝ) (G.degree u : ℝ))
            = ∑ u ∈ N1, -(q : ℝ) * ((1 : ℝ) / G.degree u -
                (G.degree u : ℝ) / ((Δ : ℝ) * ((Δ : ℝ) + q))) := by
              refine Finset.sum_congr rfl fun u hu ↦ ?_
              have hgv : (G.degree v : ℝ) = Δ := by exact_mod_cast hv
              have hadd : ((G.degree v + X.card : ℕ) : ℝ) = (Δ : ℝ) + q := by
                push_cast; rw [hgv]
              rw [hgv, hadd, sddWeight_sub_eq_inv_sub hΔqR.ne' hΔR.ne' (hN1_posR u hu).ne']
              ring_nf
          _ = -(q : ℝ) * ∑ u ∈ N1, ((1 : ℝ) / G.degree u -
                (G.degree u : ℝ) / ((Δ : ℝ) * ((Δ : ℝ) + q))) := by
              rw [← Finset.mul_sum]
      rw [hid1, Finset.sum_sub_distrib, ← Finset.sum_div]
      rw [hN1_cardR] at hcs hsum_z_lt
      have hden : 0 < (Δ : ℝ) * ((Δ : ℝ) + q) := mul_pos hΔR hΔqR
      have h1 : ((Δ : ℝ) - p) / 4 < ∑ u ∈ N1, (1 : ℝ) / G.degree u := by linarith
      have h2 : (∑ u ∈ N1, (G.degree u : ℝ)) / ((Δ : ℝ) * ((Δ : ℝ) + q)) <
          4 * ((Δ : ℝ) - p) / ((Δ : ℝ) * ((Δ : ℝ) + q)) :=
        div_lt_div_of_pos_right hsum_z_lt hden
      have h3 : ((Δ : ℝ) - p) / 4 - 4 * ((Δ : ℝ) - p) / ((Δ : ℝ) * ((Δ : ℝ) + q)) <
          ∑ u ∈ N1, (1 : ℝ) / G.degree u -
            (∑ u ∈ N1, (G.degree u : ℝ)) / ((Δ : ℝ) * ((Δ : ℝ) + q)) := by
        linarith
      have h4 := mul_le_mul_of_nonpos_left h3.le (neg_nonpos.mpr hqR.le)
      have h5 : -(q : ℝ) * (((Δ : ℝ) - p) / 4 -
            4 * ((Δ : ℝ) - p) / ((Δ : ℝ) * ((Δ : ℝ) + q))) =
          -((Δ : ℝ) - p) * ((q : ℝ) / 4 - 4 * (q : ℝ) / ((Δ : ℝ) * ((Δ : ℝ) + q))) := by ring
      exact h4.trans_eq h5
    have hterm2 : ∑ y ∈ Nvw,
        (sddWeight (G.degree v : ℝ) (G.degree y : ℝ) +
          sddWeight (G.degree w : ℝ) (G.degree y : ℝ) -
          sddWeight ((G.degree v + X.card : ℕ) : ℝ) (G.degree y : ℝ) -
          sddWeight ((G.degree w - X.card : ℕ) : ℝ) (G.degree y : ℝ)) ≤ 0 := by
      refine Finset.sum_nonpos fun y hy ↦ ?_
      have hvy : G.Adj v y := (G.mem_neighborFinset v y).mp (Finset.mem_inter.mp hy).1
      have hdy_pos : (0 : ℝ) < G.degree y := Nat.cast_pos.mpr hvy.degree_pos_right
      have hlt_dw : (X.card : ℝ) < G.degree w := by
        have : X.card < G.degree w := by omega
        exact_mod_cast this
      have hdw_le_dv : (G.degree w : ℝ) ≤ G.degree v := by
        exact_mod_cast (hv ▸ G.degree_le_maxDegree w)
      have hcast_add : ((G.degree v + X.card : ℕ) : ℝ) = (G.degree v : ℝ) + X.card := by
        push_cast; rfl
      have hcast_sub : ((G.degree w - X.card : ℕ) : ℝ) = (G.degree w : ℝ) - X.card := by
        rw [Nat.cast_sub (by omega)]
      rw [hcast_add, hcast_sub]
      exact (sddWeight_pair_sub_lt_zero hdy_pos hqR hlt_dw hdw_le_dv).le
    have hterm3 : ∑ x ∈ X,
        (sddWeight (G.degree w : ℝ) (G.degree x : ℝ) -
          sddWeight ((G.degree v + X.card : ℕ) : ℝ) (G.degree x : ℝ)) <
        ((Δ : ℝ) - p) * (((Δ : ℝ) - p + 2 * q) / (((Δ : ℝ) + q) * ((p : ℝ) + q))) := by
      have hx_posR : ∀ x ∈ X, (0 : ℝ) < G.degree x := fun x hx ↦ by
        have hwx : G.Adj w x := (G.mem_neighborFinset w x).mp (Finset.mem_sdiff.mp hx).1
        exact Nat.cast_pos.mpr hwx.degree_pos_right
      have hid3 : ∑ x ∈ X,
          (sddWeight (G.degree w : ℝ) (G.degree x : ℝ) -
            sddWeight ((G.degree v + X.card : ℕ) : ℝ) (G.degree x : ℝ)) =
          -((Δ : ℝ) - p) * ∑ x ∈ X, ((1 : ℝ) / G.degree x -
            (G.degree x : ℝ) / (((p : ℝ) + q) * ((Δ : ℝ) + q))) := by
        calc
          ∑ x ∈ X, (sddWeight (G.degree w : ℝ) (G.degree x : ℝ) -
              sddWeight ((G.degree v + X.card : ℕ) : ℝ) (G.degree x : ℝ))
            = ∑ x ∈ X, -((Δ : ℝ) - p) * ((1 : ℝ) / G.degree x -
                (G.degree x : ℝ) / (((p : ℝ) + q) * ((Δ : ℝ) + q))) := by
              refine Finset.sum_congr rfl fun x hx ↦ ?_
              have hgv : (G.degree v : ℝ) = Δ := by exact_mod_cast hv
              have hgw : (G.degree w : ℝ) = (p : ℝ) + q := by exact_mod_cast hdw_eq
              have hadd : ((G.degree v + X.card : ℕ) : ℝ) = (Δ : ℝ) + q := by
                push_cast; rw [hgv]
              rw [hgw, hadd, sddWeight_sub_eq_inv_sub hΔqR.ne' hpqR.ne' (hx_posR x hx).ne']
              ring_nf
          _ = -((Δ : ℝ) - p) * ∑ x ∈ X, ((1 : ℝ) / G.degree x -
                (G.degree x : ℝ) / (((p : ℝ) + q) * ((Δ : ℝ) + q))) := by
              rw [← Finset.mul_sum]
      rw [hid3, Finset.sum_sub_distrib, ← Finset.sum_div]
      have hinv_pos : 0 < ∑ x ∈ X, (1 : ℝ) / G.degree x :=
        Finset.sum_pos (fun x hx ↦ one_div_pos.mpr (hx_posR x hx)) ⟨x0, hx0X⟩
      have hsum_x_leR : ∑ x ∈ X, (G.degree x : ℝ) ≤ (Δ : ℝ) - p + 2 * q := by
        have : (∑ x ∈ X, (G.degree x : ℝ)) + p ≤ (Δ : ℝ) + 2 * q := by exact_mod_cast hsum_x_upper
        linarith
      have hden : 0 < ((p : ℝ) + q) * ((Δ : ℝ) + q) := mul_pos hpqR hΔqR
      have hdiv_le : (∑ x ∈ X, (G.degree x : ℝ)) / (((p : ℝ) + q) * ((Δ : ℝ) + q)) ≤
          ((Δ : ℝ) - p + 2 * q) / (((p : ℝ) + q) * ((Δ : ℝ) + q)) :=
        div_le_div_of_nonneg_right hsum_x_leR hden.le
      have hprod_lt : -((Δ : ℝ) - p) * (∑ x ∈ X, (1 : ℝ) / G.degree x -
          (∑ x ∈ X, (G.degree x : ℝ)) / (((p : ℝ) + q) * ((Δ : ℝ) + q))) <
          ((Δ : ℝ) - p) * (((Δ : ℝ) - p + 2 * q) / (((Δ : ℝ) + q) * ((p : ℝ) + q))) := by
        have h1 : -((Δ : ℝ) - p) * ∑ x ∈ X, (1 : ℝ) / G.degree x < 0 :=
          mul_neg_of_neg_of_pos (neg_lt_zero.mpr hΔ_sub_p) hinv_pos
        have h2 : ((Δ : ℝ) - p) * ((∑ x ∈ X, (G.degree x : ℝ)) / (((p : ℝ) + q) * ((Δ : ℝ) + q))) ≤
            ((Δ : ℝ) - p) * (((Δ : ℝ) - p + 2 * q) / (((Δ : ℝ) + q) * ((p : ℝ) + q))) := by
          rw [mul_comm ((Δ : ℝ) + q) ((p : ℝ) + q)]
          exact mul_le_mul_of_nonneg_left hdiv_le hΔ_sub_p.le
        have h0 : -((Δ : ℝ) - p) * (∑ x ∈ X, (1 : ℝ) / G.degree x -
            (∑ x ∈ X, (G.degree x : ℝ)) / (((p : ℝ) + q) * ((Δ : ℝ) + q))) =
            -((Δ : ℝ) - p) * ∑ x ∈ X, (1 : ℝ) / G.degree x +
            ((Δ : ℝ) - p) * ((∑ x ∈ X, (G.degree x : ℝ)) /
              (((p : ℝ) + q) * ((Δ : ℝ) + q))) := by
          ring
        rw [h0]
        exact (add_lt_add_of_lt_of_le h1 h2).trans_eq (zero_add _)
      exact hprod_lt
    have hterm4_empty : (G.neighborFinset w \ G.closedNeighborFinset v) \ X = ∅ := sdiff_self
    have hdiff_lt_bound : G.symmetricDivisionDegIndex - G'.symmetricDivisionDegIndex <
        -((Δ : ℝ) - p) * ((q : ℝ) / 4 - 4 * (q : ℝ) / ((Δ : ℝ) * ((Δ : ℝ) + q)) -
          ((Δ : ℝ) - p + 2 * q) / (((Δ : ℝ) + q) * ((p : ℝ) + q)) +
          (q : ℝ) * ((Δ : ℝ) + p + q) ^ 2 /
            ((p : ℝ) * Δ * ((p : ℝ) + q) * ((Δ : ℝ) + q))) := by
      have hadj_vw : G.Adj v w := hvw
      rw [hdiff_eq]
      simp only [hadj_vw, ↓reduceIte]
      change _ + ∑ u ∈ N1, _ + ∑ y ∈ Nvw, _ + ∑ x ∈ X, _ +
        ∑ r ∈ (G.neighborFinset w \ G.closedNeighborFinset v) \ X, _ < _
      rw [hterm4_empty, Finset.sum_empty, hterm0]
      have hsum_ineq :
          -((q : ℝ) * ((Δ : ℝ) + p + q) ^ 2 * ((Δ : ℝ) - p)) /
            ((p : ℝ) * Δ * ((p : ℝ) + q) * ((Δ : ℝ) + q)) +
          -((Δ : ℝ) - p) * ((q : ℝ) / 4 - 4 * (q : ℝ) / ((Δ : ℝ) * ((Δ : ℝ) + q))) +
          0 +
          ((Δ : ℝ) - p) * (((Δ : ℝ) - p + 2 * q) / (((Δ : ℝ) + q) * ((p : ℝ) + q))) + 0 =
          -((Δ : ℝ) - p) * ((q : ℝ) / 4 - 4 * (q : ℝ) / ((Δ : ℝ) * ((Δ : ℝ) + q)) -
            ((Δ : ℝ) - p + 2 * q) / (((Δ : ℝ) + q) * ((p : ℝ) + q)) +
            (q : ℝ) * ((Δ : ℝ) + p + q) ^ 2 /
              ((p : ℝ) * Δ * ((p : ℝ) + q) * ((Δ : ℝ) + q))) := by
        ring
      exact real_four_add_lt hterm1 hterm2 hterm3 hsum_ineq
    have htheta := theta_pos hp_pos hq_pos hdw_le_Δ
    have hrhs_neg : -((Δ : ℝ) - p) * ((q : ℝ) / 4 - 4 * (q : ℝ) / ((Δ : ℝ) * ((Δ : ℝ) + q)) -
        ((Δ : ℝ) - p + 2 * q) / (((Δ : ℝ) + q) * ((p : ℝ) + q)) +
        (q : ℝ) * ((Δ : ℝ) + p + q) ^ 2 /
          ((p : ℝ) * Δ * ((p : ℝ) + q) * ((Δ : ℝ) + q))) < 0 :=
      mul_neg_of_neg_of_pos (neg_lt_zero.mpr hΔ_sub_p) htheta
    have hdiff_neg : G.symmetricDivisionDegIndex - G'.symmetricDivisionDegIndex < 0 :=
      hdiff_lt_bound.trans hrhs_neg
    have hle := hmax G' hG'
    linarith only [hdiff_neg, hle]

end MainTheorem

section Witnesses

private lemma edgeFinset_pathGraph_four :
    (pathGraph 4).edgeFinset = {s(0, 1), s(1, 2), s(2, 3)} := by
  ext e
  induction e using Sym2.ind with | _ a b =>
    simp only [mem_edgeFinset, mem_edgeSet, pathGraph_adj, Finset.mem_insert,
      Finset.mem_singleton, Sym2.eq_iff]
    fin_cases a <;> fin_cases b <;> decide

private lemma sdd_pathGraph_four : (pathGraph 4).symmetricDivisionDegIndex = 7 := by
  rw [symmetricDivisionDegIndex_def, edgeDegreeSum_def, edgeWeightSum_def]
  have hedge := edgeFinset_pathGraph_four
  have hdeg0 : (pathGraph 4).degree 0 = 1 := by decide
  have hdeg1 : (pathGraph 4).degree 1 = 2 := by decide
  have hdeg2 : (pathGraph 4).degree 2 = 2 := by decide
  have hdeg3 : (pathGraph 4).degree 3 = 1 := by decide
  have hd01 : s((0 : Fin 4), 1) ∉ ({s(1, 2), s(2, 3)} : Finset (Sym2 (Fin 4))) := by decide
  have hd12 : s((1 : Fin 4), 2) ∉ ({s(2, 3)} : Finset (Sym2 (Fin 4))) := by decide
  rw [hedge, Finset.sum_insert hd01, Finset.sum_insert hd12, Finset.sum_singleton]
  simp only [Sym2.lift_mk, hdeg0, hdeg1, hdeg2, hdeg3, sddWeight_def]
  norm_num

private lemma sdd_starGraph_four : (starGraph (0 : Fin 4)).symmetricDivisionDegIndex = 10 := by
  rw [symmetricDivisionDegIndex_def, edgeDegreeSum_def, edgeWeightSum_def]
  have hedge : (starGraph (0 : Fin 4)).edgeFinset = {s(0, 1), s(0, 2), s(0, 3)} := by
    ext e
    induction e using Sym2.ind with | _ a b =>
      simp only [mem_edgeFinset, mem_edgeSet, starGraph_adj, Finset.mem_insert,
        Finset.mem_singleton, Sym2.eq_iff]
      fin_cases a <;> fin_cases b <;> decide
  have hdeg0 : (starGraph (0 : Fin 4)).degree 0 = 3 := by decide
  have hdeg1 : (starGraph (0 : Fin 4)).degree 1 = 1 := by decide
  have hdeg2 : (starGraph (0 : Fin 4)).degree 2 = 1 := by decide
  have hdeg3 : (starGraph (0 : Fin 4)).degree 3 = 1 := by decide
  have hd01 : s((0 : Fin 4), 1) ∉ ({s(0, 2), s(0, 3)} : Finset (Sym2 (Fin 4))) := by decide
  have hd02 : s((0 : Fin 4), 2) ∉ ({s(0, 3)} : Finset (Sym2 (Fin 4))) := by decide
  rw [hedge, Finset.sum_insert hd01, Finset.sum_insert hd02, Finset.sum_singleton]
  simp only [Sym2.lift_mk, hdeg0, hdeg1, hdeg2, hdeg3, sddWeight_def]
  norm_num

private lemma sddWeight_le_ten_thirds_of_sum_le_four {a b : ℕ} (ha1 : 1 ≤ a) (hb1 : 1 ≤ b)
    (ha3 : a ≤ 3) (hb3 : b ≤ 3) (hab : a + b ≤ 4) :
    sddWeight (a : ℝ) (b : ℝ) ≤ 10 / 3 := by
  interval_cases a <;> interval_cases b <;> first | omega | norm_num [sddWeight_def]

/-- Non-degenerate `n = 4` witness verifying joint consistency of `sdd_sub_transferEdges_lt_zero`:
for `P_4 = pathGraph 4`, `v = 1`, `w = 2`, the transfer set `S` equals `{3}`, transferring
`s(2, 3)` to `s(1, 3)` yields a `0`-cyclic graph `G'` isomorphic to `starGraph (0 : Fin 4)`, and
`SDD(P_4) - SDD(G') = 7 - 10 = -3 < 0`. -/
theorem pathGraph_four_transfer_witness :
    let G := pathGraph 4
    let S : Finset (Fin 4) := (G.neighborFinset 2 \ G.closedNeighborFinset 1).filter
      fun x ↦ G.degree x ≤ G.degree 2
    let G' := transferEdges G 1 2 (S : Set (Fin 4))
    IsKCyclic G 0 ∧ G.degree 1 = G.maxDegree ∧ G.Adj 1 2 ∧ S = {3} ∧ S.Nonempty ∧
      IsKCyclic G' 0 ∧ G.symmetricDivisionDegIndex = 7 ∧
      G'.symmetricDivisionDegIndex = 10 ∧
      G.symmetricDivisionDegIndex - G'.symmetricDivisionDegIndex < 0 := by
  let G := pathGraph 4
  let S : Finset (Fin 4) := (G.neighborFinset 2 \ G.closedNeighborFinset 1).filter
    fun x ↦ G.degree x ≤ G.degree 2
  let G' := transferEdges G 1 2 (S : Set (Fin 4))
  have hG0 : IsKCyclic G 0 := by
    rw [isKCyclic_iff]
    refine ⟨connected_pathGraph.mpr (by decide), ?_⟩
    change (pathGraph 4).edgeFinset.card + 1 = Fintype.card (Fin 4) + 0
    rw [edgeFinset_pathGraph_four]
    decide
  have hv : G.degree 1 = G.maxDegree := by decide
  have hadj : G.Adj 1 2 := by decide
  have hS : S = {3} := by
    ext x
    simp only [S, Finset.mem_filter, Finset.mem_sdiff, mem_neighborFinset,
      mem_closedNeighborFinset, Finset.mem_singleton]
    fin_cases x <;> decide
  have hS_ne : S.Nonempty := ⟨3, by rw [hS]; exact Finset.mem_singleton_self 3⟩
  have hG'0 : IsKCyclic G' 0 := by
    have hSw : (S : Set (Fin 4)) ⊆ G.neighborSet 2 := fun x hx ↦
      (G.mem_neighborFinset 2 x).mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp
        (Finset.mem_coe.mp hx)).1).1
    have hSv : Disjoint (S : Set (Fin 4)) (G.closedNeighborSet 1) := by
      rw [Set.disjoint_left]
      intro x hx hxcl
      exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp
        (Finset.mem_coe.mp hx)).1).2 ((mem_closedNeighborFinset G 1 x).mpr hxcl)
    exact isKCyclic_transferEdges_of_adj hG0 hadj hSw hSv
  have hiso : G' ≃g starGraph (0 : Fin 4) :=
    { toEquiv :=
        { toFun := fun i ↦ match i with | 0 => 1 | 1 => 0 | 2 => 2 | 3 => 3
          invFun := fun i ↦ match i with | 0 => 1 | 1 => 0 | 2 => 2 | 3 => 3
          left_inv := fun i ↦ by fin_cases i <;> rfl
          right_inv := fun i ↦ by fin_cases i <;> rfl }
      map_rel_iff' := fun {a b} ↦ by
        fin_cases a <;> fin_cases b <;>
          simp only [G', G, transferEdges_adj_iff, hS, Finset.mem_coe, Finset.mem_singleton,
            pathGraph_adj, starGraph_adj] <;>
          decide }
  have hsddG : G.symmetricDivisionDegIndex = 7 := sdd_pathGraph_four
  have hsddG' : G'.symmetricDivisionDegIndex = 10 := by
    rw [Iso.symmetricDivisionDegIndex_eq hiso, sdd_starGraph_four]
  have hlt : G.symmetricDivisionDegIndex - G'.symmetricDivisionDegIndex < 0 :=
    sdd_sub_transferEdges_lt_zero G hv hadj hS_ne
  exact ⟨hG0, hv, hadj, hS, hS_ne, hG'0, hsddG, hsddG', hlt⟩

/-- Non-degenerate `n = 4, k = 0` intended-domain witness verifying joint satisfiability of all
hypotheses of `maxDegree_eq_card_sub_one_of_isMax_sdd`: `starGraph (0 : Fin 4)` is `0`-cyclic,
maximizes `symmetricDivisionDegIndex` among all `0`-cyclic graphs on `Fin 4` (with `SDD = 10`),
and achieves `maxDegree = 3 = 4 - 1`. -/
theorem starGraph_four_max_sdd_witness :
    0 + 2 ≤ Fintype.card (Fin 4) ∧
      IsKCyclic (starGraph (0 : Fin 4)) 0 ∧
      (∀ (H : SimpleGraph (Fin 4)) [DecidableRel H.Adj],
        IsKCyclic H 0 →
        H.symmetricDivisionDegIndex ≤ (starGraph (0 : Fin 4)).symmetricDivisionDegIndex) ∧
      (starGraph (0 : Fin 4)).symmetricDivisionDegIndex = 10 ∧
      (starGraph (0 : Fin 4)).maxDegree = Fintype.card (Fin 4) - 1 := by
  have hk : 0 + 2 ≤ Fintype.card (Fin 4) := by decide
  have hstar0 : IsKCyclic (starGraph (0 : Fin 4)) 0 :=
    (isKCyclic_zero_iff_isTree (starGraph (0 : Fin 4))).mpr (isTree_starGraph 0)
  have hmax : ∀ (H : SimpleGraph (Fin 4)) [DecidableRel H.Adj],
      IsKCyclic H 0 →
      H.symmetricDivisionDegIndex ≤ (starGraph (0 : Fin 4)).symmetricDivisionDegIndex := by
    intro H instH hH
    have hsum : ∑ x : Fin 4, H.degree x = 6 := by
      rw [H.sum_degrees_eq_twice_card_edges]
      have hc : H.edgeFinset.card + 1 = Fintype.card (Fin 4) + 0 := hH.2
      simp only [Fintype.card_fin] at hc
      omega
    have hdeg_ge : ∀ x : Fin 4, 1 ≤ H.degree x := by
      intro x
      obtain ⟨y, hy⟩ : ∃ y : Fin 4, y ≠ x := by
        fin_cases x
        · exact ⟨1, by decide⟩
        · exact ⟨0, by decide⟩
        · exact ⟨0, by decide⟩
        · exact ⟨0, by decide⟩
      obtain ⟨p⟩ := hH.1 x y
      obtain ⟨z, hxz, _, _⟩ := Walk.exists_eq_cons_of_ne hy.symm p
      exact hxz.degree_pos_left
    have hdeg_le : ∀ x : Fin 4, H.degree x ≤ 3 := fun x ↦ by
      have := H.degree_lt_card_verts x
      simp only [Fintype.card_fin] at this
      omega
    have hadj_weight : ∀ u v : Fin 4, H.Adj u v →
        sddWeight (H.degree u : ℝ) (H.degree v : ℝ) ≤ 10 / 3 := by
      intro u v huv
      let rem := (Finset.univ.erase u).erase v
      have hrem_card : rem.card = 2 := by
        have hv_mem : v ∈ Finset.univ.erase u :=
          Finset.mem_erase.mpr ⟨huv.ne.symm, Finset.mem_univ v⟩
        rw [Finset.card_erase_of_mem hv_mem, Finset.card_erase_of_mem (Finset.mem_univ u),
          Finset.card_univ, Fintype.card_fin]
      have hsplit : H.degree u + H.degree v + ∑ x ∈ rem, H.degree x = 6 := by
        rw [← hsum, ← Finset.add_sum_erase Finset.univ (fun x ↦ H.degree x) (Finset.mem_univ u),
          ← Finset.add_sum_erase (Finset.univ.erase u) (fun x ↦ H.degree x)
            (Finset.mem_erase.mpr ⟨huv.ne.symm, Finset.mem_univ v⟩)]
        ring
      have hrem_ge : 2 ≤ ∑ x ∈ rem, H.degree x := by
        calc
          2 = ∑ _x ∈ rem, (1 : ℕ) := by rw [Finset.sum_const, smul_eq_mul, hrem_card]
          _ ≤ ∑ x ∈ rem, H.degree x := Finset.sum_le_sum fun x _ ↦ hdeg_ge x
      exact sddWeight_le_ten_thirds_of_sum_le_four (hdeg_ge u) (hdeg_ge v) (hdeg_le u)
        (hdeg_le v) (by omega)
    have hle := H.edgeDegreeSum_le_card_mul (w := fun x y : ℕ ↦ sddWeight (x : ℝ) (y : ℝ))
      (fun _ _ ↦ sddWeight_comm _ _) (c := 10 / 3) hadj_weight
    have hE3 : (#H.edgeFinset : ℝ) = 3 := by
      have hc : H.edgeFinset.card + 1 = Fintype.card (Fin 4) + 0 := hH.2
      simp only [Fintype.card_fin] at hc
      exact_mod_cast (by omega : H.edgeFinset.card = 3)
    rw [← symmetricDivisionDegIndex_def, hE3] at hle
    rw [sdd_starGraph_four]
    linarith
  have hsdd : (starGraph (0 : Fin 4)).symmetricDivisionDegIndex = 10 := sdd_starGraph_four
  have hdeg : (starGraph (0 : Fin 4)).maxDegree = Fintype.card (Fin 4) - 1 :=
    maxDegree_eq_card_sub_one_of_isMax_sdd hk hstar0 hmax
  exact ⟨hk, hstar0, hmax, hsdd, hdeg⟩

end Witnesses

end Papers.arxiv_2609_10561
