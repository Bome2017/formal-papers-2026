module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chunqiang Guo, Baoyindureng Wu,
   "Counterexamples to two conjectures on modular edge colorings of graphs", arXiv:2608.10687,
   https://arxiv.org/abs/2608.10687. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_10687.LowerBound

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions
import Mathlib.Tactic.Linarith

/-!
# Bipartite and Nonbipartite Counterexamples

This module formalizes Section 4 and Corollary 1.4 of *Counterexamples to two conjectures on
modular edge colorings of
graphs* (`arXiv:2608.10687`).

## Main declarations

- `blockBipartiteGraph_isInBipartiteFamily`: verifies that `blockBipartiteGraph k t` belongs to
  `\mathcal{B}_{k,t}` whenever `1 ≤ t ≤ k - 1`.
- `IsInBipartiteFamily.connected`, `IsInBipartiteFamily.isBipartite`,
  `IsInBipartiteFamily.isZeroModGraph`, `IsInBipartiteFamily.degree_mem`:
  every member of `\mathcal{B}_{k,t}` is a connected bipartite `$0_k$-graph` with degree set
  `{k, 2k}`.
- `exists_edgeSwitch_params`, `edgeSwitchGraph_degree_eq`,
  `card_edgeFinset_induce_edgeSwitchGraph_X`, `card_edgeFinset_induce_edgeSwitchGraph_Y`,
  `edgeSwitchGraph_not_isBipartite`, `edgeSwitchGraph_connected`,
  `edgeSwitchGraph_isZeroModGraph`:
  Section 4.2's edge-switch construction `F` yields connected
  nonbipartite `$0_k$-graphs` with degree set `{k, 2k}` and `e(F[X]) = e(F[Y]) = 1`.
- `counterexamples_bipartite_lower_bound`, `counterexamples_nonbipartite_lower_bound`,
  `not_botlerColucciKohayakawaConjecture_by_bipartite`, `not_bertheEtAlConjecture_by_bipartite`,
  `not_botlerColucciKohayakawaConjecture_by_nonbipartite`,
  `not_bertheEtAlConjecture_by_nonbipartite`, `counterexamples_disprove_conjectures`:
  Corollary 1.4.

## Source correspondence

- Section 4.1: `blockBipartiteGraph_isInBipartiteFamily`,
  `IsInBipartiteFamily.connected`, `IsInBipartiteFamily.isBipartite`,
  `IsInBipartiteFamily.isZeroModGraph`, `IsInBipartiteFamily.degree_mem`,
  `counterexamples_bipartite_lower_bound`.
- Section 4.2: `exists_edgeSwitch_params`,
  `edgeSwitchGraph_degree_eq`, `card_edgeFinset_induce_edgeSwitchGraph_X`,
  `card_edgeFinset_induce_edgeSwitchGraph_Y`, `edgeSwitchGraph_not_isBipartite`,
  `edgeSwitchGraph_connected`, `edgeSwitchGraph_isZeroModGraph`,
  `counterexamples_nonbipartite_lower_bound`.
- : `counterexamples_disprove_conjectures`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_10687

open Asymptotics Filter Finset SimpleGraph Topology

/-! ### 1. Section 4.1: The Bipartite Family `\mathcal{B}_{k,t}` -/

section BipartiteExamples

private lemma blockBipartiteGraph_isBipartiteWith (k t : ℕ) :
    (blockBipartiteGraph k t).IsBipartiteWith (blockX k t : Set (Fin (4 * k - t)))
      (blockY k t : Set (Fin (4 * k - t))) where
  disjoint := by
    rw [Finset.disjoint_coe, Finset.disjoint_left]
    intro u huX huY
    rw [mem_blockX] at huX
    rw [mem_blockY] at huY
    omega
  mem_of_adj := by
    intro u v huv
    rw [blockBipartiteGraph_adj] at huv
    simp only [Finset.mem_coe, mem_blockX, mem_blockY]
    rcases huv with ⟨hu, hv, _⟩ | ⟨hv, hu, _⟩
    · exact Or.inl ⟨hu, hv⟩
    · exact Or.inr ⟨hu, hv⟩

private lemma fin_interval_filter_card {n a len : ℕ} (hle : a + len ≤ n) :
    #(Finset.univ.filter fun v : Fin n ↦ a ≤ v.val ∧ v.val < a + len) = len := by
  have himg :
      (Finset.univ.filter fun v : Fin n ↦ a ≤ v.val ∧ v.val < a + len) =
        (Finset.range len).attach.image fun j ↦
          ⟨a + j.1, Nat.lt_of_lt_of_le (Nat.add_lt_add_left (Finset.mem_range.mp j.2) a) hle⟩ := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
      Finset.mem_attach, Subtype.exists, Finset.mem_range]
    constructor
    · rintro ⟨hv1, hv2⟩
      refine ⟨v.1 - a, by omega, Fin.ext ?_⟩
      dsimp
      omega
    · rintro ⟨j, hj, rfl⟩
      dsimp
      omega
  rw [himg, Finset.card_image_of_injective]
  · simp
  · intro x y hxy
    exact Subtype.ext (Nat.add_left_cancel (congrArg Fin.val hxy))

private lemma blockX_card (k t : ℕ) : #(blockX k t) = 2 * k - t := by
  have heq : blockX k t =
      Finset.univ.filter fun u : Fin (4 * k - t) ↦ 0 ≤ u.val ∧ u.val < 0 + (2 * k - t) := by
    ext u
    simp [mem_blockX]
  rw [heq]
  exact fin_interval_filter_card (by omega)

private lemma blockY_card {k t : ℕ} (ht : t ≤ 2 * k) : #(blockY k t) = 2 * k := by
  have hsub : blockY k t = Finset.univ \ blockX k t := by
    ext u
    simp only [mem_blockY, Finset.mem_sdiff, Finset.mem_univ, true_and, mem_blockX]
    omega
  rw [hsub, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
    Fintype.card_fin, blockX_card k t]
  omega

private lemma blockBipartiteGraph_degree_eq {k t : ℕ} (ht1 : 1 ≤ t) (ht2 : t ≤ k - 1)
    (u : Fin (4 * k - t)) :
    (blockBipartiteGraph k t).degree u =
      if k - t ≤ u.val ∧ u.val < k then 2 * k else k := by
  classical
  let G := blockBipartiteGraph k t
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  by_cases huA : k - t ≤ u.val ∧ u.val < k
  · have hnbr : G.neighborFinset u = blockY k t := by
      ext v
      simp only [SimpleGraph.mem_neighborFinset, G, blockBipartiteGraph_adj, mem_blockY]
      constructor
      · rintro (⟨_, hv, _⟩ | ⟨_, hu, _⟩)
        · exact hv
        · omega
      · intro hv
        left
        exact ⟨by omega, hv, Or.inl huA⟩
    rw [hnbr, blockY_card (by omega)]
    simp [huA]
  · simp only [huA, ↓reduceIte]
    by_cases huB1 : u.val < k - t
    · have hnbr : G.neighborFinset u =
          Finset.univ.filter fun v : Fin (4 * k - t) ↦
            2 * k - t ≤ v.val ∧ v.val < (2 * k - t) + k := by
        ext v
        simp only [SimpleGraph.mem_neighborFinset, G, blockBipartiteGraph_adj,
          Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro (⟨_, hv, h⟩ | ⟨_, hu, _⟩)
          · rcases h with hA | hB1 | hB2 <;> omega
          · omega
        · rintro ⟨hv1, hv2⟩
          left
          exact ⟨by omega, hv1, Or.inr (Or.inl ⟨huB1, by omega⟩)⟩
      rw [hnbr]
      exact fin_interval_filter_card (by omega)
    · by_cases huB2 : k ≤ u.val ∧ u.val < 2 * k - t
      · have hnbr : G.neighborFinset u =
            Finset.univ.filter fun v : Fin (4 * k - t) ↦
              3 * k - t ≤ v.val ∧ v.val < (3 * k - t) + k := by
          ext v
          simp only [SimpleGraph.mem_neighborFinset, G, blockBipartiteGraph_adj,
            Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro (⟨_, hv, h⟩ | ⟨_, hu, _⟩)
            · rcases h with hA | hB1 | hB2 <;> omega
            · omega
          · rintro ⟨hv1, _⟩
            left
            exact ⟨by omega, by omega, Or.inr (Or.inr ⟨huB2.1, hv1⟩)⟩
        rw [hnbr]
        exact fin_interval_filter_card (by omega)
      · have huY : 2 * k - t ≤ u.val := by omega
        by_cases huY1 : u.val < 3 * k - t
        · have hnbr : G.neighborFinset u =
              Finset.univ.filter fun v : Fin (4 * k - t) ↦ 0 ≤ v.val ∧ v.val < 0 + k := by
            ext v
            simp only [SimpleGraph.mem_neighborFinset, G, blockBipartiteGraph_adj,
              Finset.mem_filter, Finset.mem_univ, true_and]
            constructor
            · rintro (⟨_, _, _⟩ | ⟨_, _, h⟩)
              · omega
              · rcases h with hA | hB1 | hB2 <;> omega
            · rintro ⟨_, hv⟩
              right
              refine ⟨by omega, huY, ?_⟩
              by_cases hv1 : v.val < k - t
              · exact Or.inr (Or.inl ⟨hv1, huY1⟩)
              · exact Or.inl ⟨by omega, by omega⟩
          rw [hnbr]
          exact fin_interval_filter_card (by omega)
        · have hnbr : G.neighborFinset u =
              Finset.univ.filter fun v : Fin (4 * k - t) ↦
                k - t ≤ v.val ∧ v.val < (k - t) + k := by
            ext v
            simp only [SimpleGraph.mem_neighborFinset, G, blockBipartiteGraph_adj,
              Finset.mem_filter, Finset.mem_univ, true_and]
            constructor
            · rintro (⟨_, _, _⟩ | ⟨_, _, h⟩)
              · omega
              · rcases h with hA | hB1 | hB2 <;> omega
            · rintro ⟨hv1, hv2⟩
              right
              refine ⟨by omega, huY, ?_⟩
              by_cases hvk : v.val < k
              · exact Or.inl ⟨hv1, hvk⟩
              · exact Or.inr (Or.inr ⟨by omega, by omega⟩)
          rw [hnbr]
          exact fin_interval_filter_card (by omega)

/-- The explicit graph `blockBipartiteGraph k t` belongs to `\mathcal{B}_{k,t}` whenever
`1 ≤ t ≤ k - 1`. -/
theorem blockBipartiteGraph_isInBipartiteFamily {k t : ℕ} (ht1 : 1 ≤ t)
    (ht2 : t ≤ k - 1) :
    IsInBipartiteFamily (blockBipartiteGraph k t) (blockX k t) (blockY k t) k t := by
  have huniv : blockX k t ∪ blockY k t = Finset.univ := by
    ext u
    simp only [Finset.mem_union, mem_blockX, mem_blockY, Finset.mem_univ, iff_true]
    omega
  have hA_eq :
      {v ∈ blockX k t | (blockBipartiteGraph k t).degree v = 2 * k} =
        Finset.univ.filter fun v : Fin (4 * k - t) ↦ k - t ≤ v.val ∧ v.val < (k - t) + t := by
    ext v
    simp only [Finset.mem_filter, mem_blockX, Finset.mem_univ, true_and,
      blockBipartiteGraph_degree_eq ht1 ht2 v]
    constructor
    · rintro ⟨_, hdeg⟩
      by_cases hv : k - t ≤ v.val ∧ v.val < k
      · omega
      · simp only [hv, ↓reduceIte] at hdeg
        omega
    · rintro ⟨hv1, hv2⟩
      have hv : k - t ≤ v.val ∧ v.val < k := ⟨hv1, by omega⟩
      exact ⟨by omega, by simp [hv]⟩
  have hA_card : #{v ∈ blockX k t | (blockBipartiteGraph k t).degree v = 2 * k} = t := by
    rw [hA_eq]
    exact fin_interval_filter_card (by omega)
  refine
    { bipartiteWith := blockBipartiteGraph_isBipartiteWith k t
      union_parts := huniv
      card_X := blockX_card k t
      card_Y := blockY_card (by omega)
      card_heavy := hA_card
      deg_not_heavy := fun v hv ↦ by
        rw [hA_eq] at hv
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
        rw [blockBipartiteGraph_degree_eq ht1 ht2 v]
        simp only [ite_eq_right_iff]
        intro ⟨h1, h2⟩
        exact absurd ⟨h1, by omega⟩ hv }

/-- Every vertex in `A = {v ∈ X | G.degree v = 2k}` of a graph in `\mathcal{B}_{k,t}` is complete
to `Y`. -/
theorem IsInBipartiteFamily.adj_of_mem_heavy {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {X Y : Finset V} {k t : ℕ}
    (h : IsInBipartiteFamily G X Y k t) {a y : V} (haX : a ∈ X) (ha_deg : G.degree a = 2 * k)
    (hy : y ∈ Y) :
    G.Adj a y := by
  have hsub : G.neighborFinset a ⊆ Y := by
    intro z hz
    exact h.bipartiteWith.mem_of_mem_adj haX ((SimpleGraph.mem_neighborFinset G a z).mp hz)
  have hcard : #(G.neighborFinset a) = #Y := by
    rw [SimpleGraph.card_neighborFinset_eq_degree, ha_deg, h.card_Y]
  have heq : G.neighborFinset a = Y := Finset.eq_of_subset_of_card_le hsub hcard.ge
  exact (SimpleGraph.mem_neighborFinset G a y).mp (heq ▸ hy)

/-- Every graph in `\mathcal{B}_{k,t}` (`1 ≤ t ≤ k - 1`, `k ≥ 2`) is connected. -/
theorem IsInBipartiteFamily.connected {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {X Y : Finset V} {k t : ℕ}
    (hk : 2 ≤ k) (ht1 : 1 ≤ t) (h : IsInBipartiteFamily G X Y k t) :
    G.Connected := by
  let A : Finset V := {v ∈ X | G.degree v = 2 * k}
  have hA_ne : A.Nonempty := Finset.card_pos.mp (by rw [h.card_heavy]; omega)
  obtain ⟨a, haA⟩ := hA_ne
  obtain ⟨haX, ha_deg⟩ := Finset.mem_filter.mp haA
  have hreachY : ∀ y ∈ Y, G.Reachable a y := fun y hy ↦
    (h.adj_of_mem_heavy haX ha_deg hy).reachable
  rw [SimpleGraph.connected_iff_exists_forall_reachable]
  refine ⟨a, fun v ↦ ?_⟩
  have hv_mem : v ∈ X ∨ v ∈ Y := by
    simpa [h.union_parts] using Finset.mem_union.mp (h.union_parts.symm ▸ Finset.mem_univ v)
  rcases hv_mem with hvX | hvY
  · by_cases hvA : v ∈ A
    · have hY_ne : Y.Nonempty := Finset.card_pos.mp (by rw [h.card_Y]; omega)
      obtain ⟨y, hyY⟩ := hY_ne
      have hadj : G.Adj v y := h.adj_of_mem_heavy hvX (Finset.mem_filter.mp hvA).2 hyY
      exact (hreachY y hyY).trans hadj.reachable.symm
    · have hdeg : G.degree v = k := h.deg_not_heavy v hvA
      have hpos : 0 < G.degree v := by omega
      obtain ⟨y, hy⟩ := (G.degree_pos_iff_exists_adj v).mp hpos
      have hyY : y ∈ Y := h.bipartiteWith.mem_of_mem_adj hvX hy
      exact (hreachY y hyY).trans hy.reachable.symm
  · exact hreachY v hvY

/-- Every graph in `\mathcal{B}_{k,t}` is bipartite. -/
theorem IsInBipartiteFamily.isBipartite {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {X Y : Finset V} {k t : ℕ}
    (h : IsInBipartiteFamily G X Y k t) :
    G.IsBipartite :=
  h.bipartiteWith.isBipartite

/-- Every graph in `\mathcal{B}_{k,t}` is a `$0_k$-graph`. -/
theorem IsInBipartiteFamily.isZeroModGraph {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {X Y : Finset V} {k t : ℕ}
    (h : IsInBipartiteFamily G X Y k t) :
    G.IsZeroModGraph k := by
  rw [SimpleGraph.isZeroModGraph_iff_forall_degree]
  intro v
  by_cases hv : v ∈ ({x ∈ X | G.degree x = 2 * k} : Finset V)
  · rw [(Finset.mem_filter.mp hv).2]; exact dvd_mul_left k 2
  · rw [h.deg_not_heavy v hv]

/-- Every vertex in a graph of `\mathcal{B}_{k,t}` has degree `k` or `2 * k`. -/
theorem IsInBipartiteFamily.degree_mem {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {X Y : Finset V} {k t : ℕ}
    (h : IsInBipartiteFamily G X Y k t) (v : V) :
    G.degree v = k ∨ G.degree v = 2 * k := by
  by_cases hv : v ∈ ({x ∈ X | G.degree x = 2 * k} : Finset V)
  · right; exact (Finset.mem_filter.mp hv).2
  · left; exact h.deg_not_heavy v hv

/-- In `\mathcal{B}_{k,t}`, the induced subgraph on `X` has zero edges (`e(G[X]) = 0`). -/
theorem IsInBipartiteFamily.card_edgeFinset_induce_X {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {X Y : Finset V} {k t : ℕ}
    (h : IsInBipartiteFamily G X Y k t) :
    #(G.induce (X : Set V)).edgeFinset = 0 := by
  rw [Finset.card_eq_zero, SimpleGraph.edgeFinset_eq_empty]
  ext x y
  simp only [SimpleGraph.induce_adj, SimpleGraph.bot_adj, iff_false]
  intro hadj
  have hyY := h.bipartiteWith.mem_of_mem_adj x.2 hadj
  exact Finset.disjoint_left.mp h.disjoint y.2 hyY

end BipartiteExamples

/-! ### 2. Section 4.2: Nonbipartite Examples via Edge Switching -/

section NonbipartiteExamples

private lemma degree_deleteEdges_two {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {a u b v : V} (hau : G.Adj a u) (hbv : G.Adj b v)
    (hne_e : s(a, u) ≠ s(b, v)) (hne_ab : a ≠ b) (hne_au : a ≠ u) (hne_av : a ≠ v) :
    (G.deleteEdges {s(a, u), s(b, v)}).degree a = G.degree a - 1 := by
  classical
  rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
  have hpart : (G.deleteEdges {s(a, u), s(b, v)}).neighborFinset a = G.neighborFinset a \ {u} := by
    ext x
    simp only [SimpleGraph.mem_neighborFinset, SimpleGraph.deleteEdges_adj,
      Set.mem_insert_iff, Set.mem_singleton_iff, not_or, Finset.mem_sdiff, Finset.mem_singleton]
    constructor
    · rintro ⟨hx, hne1, _⟩
      refine ⟨hx, fun hxu ↦ hne1 ?_⟩
      rw [hxu]
    · rintro ⟨hx, hxu⟩
      refine ⟨hx, ?_, ?_⟩
      · intro heq
        rcases Sym2.eq_iff.mp heq with ⟨_, rfl⟩ | ⟨h1, _⟩
        · exact hxu rfl
        · exact hne_au h1
      · intro heq
        rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, _⟩
        · exact hne_ab rfl
        · exact hne_av rfl
  have hu_mem : u ∈ G.neighborFinset a := (SimpleGraph.mem_neighborFinset G a u).mpr hau
  rw [hpart, Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr hu_mem),
    Finset.card_singleton]

private lemma degree_edgeSwitch_changed_left {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {a b u v : V}
    (hau : G.Adj a u) (hbv : G.Adj b v) (hab : ¬ G.Adj a b) (huv : ¬ G.Adj u v)
    (hne_ab : a ≠ b) (hne_au : a ≠ u) (hne_av : a ≠ v) (hne_bu : b ≠ u) (hne_uv : u ≠ v) :
    (edgeSwitchGraph G a b u v).degree a = G.degree a := by
  classical
  have hne_e : s(a, u) ≠ s(b, v) := by
    intro h
    rcases Sym2.eq_iff.mp h with ⟨rfl, _⟩ | ⟨rfl, _⟩
    · exact hne_ab rfl
    · exact hne_av rfl
  have hdel := degree_deleteEdges_two G hau hbv hne_e hne_ab hne_au hne_av
  rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
  have hpart : (edgeSwitchGraph G a b u v).neighborFinset a =
      insert b ((G.deleteEdges {s(a, u), s(b, v)}).neighborFinset a) := by
    ext x
    simp only [SimpleGraph.mem_neighborFinset, edgeSwitchGraph_adj, Finset.mem_insert,
      SimpleGraph.deleteEdges_adj, Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
    constructor
    · rintro (⟨hx, h1, h2⟩ | ⟨(h1 | h2), hne⟩)
      · exact Or.inr ⟨hx, h1, h2⟩
      · rcases Sym2.eq_iff.mp h1 with ⟨_, rfl⟩ | ⟨rfl, _⟩
        · exact Or.inl rfl
        · exact absurd rfl hne_ab
      · rcases Sym2.eq_iff.mp h2 with ⟨rfl, _⟩ | ⟨rfl, _⟩
        · exact absurd rfl hne_au
        · exact absurd rfl hne_av
    · rintro (rfl | ⟨hx, h1, h2⟩)
      · exact Or.inr ⟨Or.inl rfl, hne_ab⟩
      · exact Or.inl ⟨hx, h1, h2⟩
  have hb_notMem : b ∉ (G.deleteEdges {s(a, u), s(b, v)}).neighborFinset a := by
    simp only [SimpleGraph.mem_neighborFinset, SimpleGraph.deleteEdges_adj, not_and]
    intro h
    exact absurd h hab
  rw [hpart, Finset.card_insert_of_notMem hb_notMem, SimpleGraph.card_neighborFinset_eq_degree,
    SimpleGraph.card_neighborFinset_eq_degree, hdel]
  have hpos : 1 ≤ G.degree a := (G.degree_pos_iff_exists_adj a).mpr ⟨u, hau⟩
  omega

/-- Existence of vertices `a ∈ A`, `b ∈ B`, distinct `v, w ∈ N_G(b)`, and `u ∈ Y \ {v, w}` for
any `G ∈ \mathcal{B}_{k,t}` when `k ≥ 2` and `1 ≤ t ≤ k - 1`. -/
theorem exists_edgeSwitch_params {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {X Y : Finset V} {k t : ℕ}
    (hk : 2 ≤ k) (ht1 : 1 ≤ t) (ht2 : t ≤ k - 1) (h : IsInBipartiteFamily G X Y k t) :
    ∃ a b u v w : V,
      a ∈ ({x ∈ X | G.degree x = 2 * k} : Finset V) ∧
      b ∈ X \ {x ∈ X | G.degree x = 2 * k} ∧
      v ∈ Y ∧ w ∈ Y ∧ u ∈ Y ∧ v ≠ w ∧ u ≠ v ∧ u ≠ w ∧
      G.Adj b v ∧ G.Adj b w ∧ G.Adj a u ∧ G.Adj a v ∧ G.Adj a w := by
  let A : Finset V := {x ∈ X | G.degree x = 2 * k}
  have hA_ne : A.Nonempty := Finset.card_pos.mp (by rw [h.card_heavy]; omega)
  obtain ⟨a, haA⟩ := hA_ne
  obtain ⟨haX, ha_deg⟩ := Finset.mem_filter.mp haA
  have hAX : A ⊆ X := Finset.filter_subset _ _
  have hB_card : #(X \ A) = 2 * (k - t) := by
    rw [Finset.card_sdiff_of_subset hAX, h.card_X, h.card_heavy]
    omega
  have hB_ne : (X \ A).Nonempty := Finset.card_pos.mp (by rw [hB_card]; omega)
  obtain ⟨b, hbB⟩ := hB_ne
  have hbX : b ∈ X := (Finset.mem_sdiff.mp hbB).1
  have hb_notA : b ∉ A := (Finset.mem_sdiff.mp hbB).2
  have hb_deg : G.degree b = k := h.deg_not_heavy b hb_notA
  have hbnbr_card : 2 ≤ #(G.neighborFinset b) := by
    rw [SimpleGraph.card_neighborFinset_eq_degree, hb_deg]
    exact hk
  obtain ⟨v, hv_nbr, w, hw_nbr, hvw⟩ := Finset.one_lt_card.mp hbnbr_card
  have hbv : G.Adj b v := (SimpleGraph.mem_neighborFinset G b v).mp hv_nbr
  have hbw : G.Adj b w := (SimpleGraph.mem_neighborFinset G b w).mp hw_nbr
  have hvY : v ∈ Y := h.bipartiteWith.mem_of_mem_adj hbX hbv
  have hwY : w ∈ Y := h.bipartiteWith.mem_of_mem_adj hbX hbw
  have hY_diff : (Y \ {v, w}).Nonempty := by
    refine Finset.card_pos.mp ?_
    have hsub : {v, w} ⊆ Y := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    rw [Finset.card_sdiff_of_subset hsub, h.card_Y, Finset.card_pair hvw]
    omega
  obtain ⟨u, hu⟩ := hY_diff
  have huY : u ∈ Y := (Finset.mem_sdiff.mp hu).1
  have hu_vw : u ∉ ({v, w} : Finset V) := (Finset.mem_sdiff.mp hu).2
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hu_vw
  exact ⟨a, b, u, v, w, haA, hbB, hvY, hwY, huY, hvw, hu_vw.1, hu_vw.2, hbv, hbw,
    h.adj_of_mem_heavy haX ha_deg huY, h.adj_of_mem_heavy haX ha_deg hvY,
    h.adj_of_mem_heavy haX ha_deg hwY⟩

private lemma degree_congr {V : Type*} [Fintype V] {G₁ G₂ : SimpleGraph V}
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] (h : G₁ = G₂) (x : V) :
    G₁.degree x = G₂.degree x := by
  subst h
  congr!

/-- Under the edge-switch construction `F = edgeSwitchGraph G a b u v`, every vertex retains its
exact degree in `G`. -/
theorem edgeSwitchGraph_degree_eq {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {X Y : Finset V} {k t : ℕ}
    (h : IsInBipartiteFamily G X Y k t) {a b u v : V}
    (haX : a ∈ X) (hbX : b ∈ X) (huY : u ∈ Y) (hvY : v ∈ Y)
    (hab_ne : a ≠ b) (huv_ne : u ≠ v) (hau : G.Adj a u) (hbv : G.Adj b v) (x : V) :
    (edgeSwitchGraph G a b u v).degree x = G.degree x := by
  have disjXY : ∀ p ∈ X, ∀ q ∈ Y, p ≠ q := fun p hp q hq heq ↦
    Finset.disjoint_left.mp h.disjoint hp (heq ▸ hq)
  have hnotAdjX : ∀ p ∈ X, ∀ q ∈ X, ¬ G.Adj p q := fun p hp q hq hadj ↦
    Finset.disjoint_left.mp h.disjoint hq (h.bipartiteWith.mem_of_mem_adj hp hadj)
  have hnotAdjY : ∀ p ∈ Y, ∀ q ∈ Y, ¬ G.Adj p q := fun p hp q hq hadj ↦
    Finset.disjoint_left.mp h.disjoint (h.bipartiteWith.mem_of_mem_adj' hp hadj.symm) hq
  have hau_ne : a ≠ u := disjXY a haX u huY
  have hav_ne : a ≠ v := disjXY a haX v hvY
  have hbu_ne : b ≠ u := disjXY b hbX u huY
  have hbv_ne : b ≠ v := disjXY b hbX v hvY
  have hab_not : ¬ G.Adj a b := hnotAdjX a haX b hbX
  have huv_not : ¬ G.Adj u v := hnotAdjY u huY v hvY
  by_cases hxa : x = a
  · subst hxa
    exact degree_edgeSwitch_changed_left G hau hbv hab_not huv_not hab_ne hau_ne hav_ne
      hbu_ne huv_ne
  · by_cases hxb : x = b
    · have heq_graph : edgeSwitchGraph G a b u v = edgeSwitchGraph G b a v u := by
        ext p q
        simp only [edgeSwitchGraph_adj, Sym2.eq_swap]
        tauto
      rw [degree_congr heq_graph x, hxb]
      exact degree_edgeSwitch_changed_left G hbv hau (fun hba ↦ hab_not hba.symm)
        (fun hvu ↦ huv_not hvu.symm) hab_ne.symm hbv_ne hbu_ne hav_ne huv_ne.symm
    · by_cases hxu : x = u
      · have heq_graph : edgeSwitchGraph G a b u v = edgeSwitchGraph G u v a b := by
          ext p q
          simp only [edgeSwitchGraph_adj, Sym2.eq_swap]
          tauto
        rw [degree_congr heq_graph x, hxu]
        exact degree_edgeSwitch_changed_left G hau.symm hbv.symm huv_not hab_not huv_ne
          hau_ne.symm hbu_ne.symm hav_ne.symm hab_ne
      · by_cases hxv : x = v
        · have heq_graph : edgeSwitchGraph G a b u v = edgeSwitchGraph G v u b a := by
            ext p q
            simp only [edgeSwitchGraph_adj, Sym2.eq_swap]
            tauto
          rw [degree_congr heq_graph x, hxv]
          exact degree_edgeSwitch_changed_left G hbv.symm hau.symm (fun hvu ↦ huv_not hvu.symm)
            (fun hba ↦ hab_not hba.symm) huv_ne.symm hbv_ne.symm hav_ne.symm hbu_ne.symm
            hab_ne.symm
        · classical
          rw [← SimpleGraph.card_neighborFinset_eq_degree,
            ← SimpleGraph.card_neighborFinset_eq_degree]
          congr 1
          ext y
          simp only [SimpleGraph.mem_neighborFinset, edgeSwitchGraph_adj]
          constructor
          · rintro (⟨hxy, _⟩ | ⟨(h1 | h2), _⟩)
            · exact hxy
            · rcases Sym2.eq_iff.mp h1 with ⟨rfl, _⟩ | ⟨rfl, _⟩
              · exact absurd rfl hxa
              · exact absurd rfl hxb
            · rcases Sym2.eq_iff.mp h2 with ⟨rfl, _⟩ | ⟨rfl, _⟩
              · exact absurd rfl hxu
              · exact absurd rfl hxv
          · intro hxy
            left
            refine ⟨hxy, ?_, ?_⟩
            · intro h1
              rcases Sym2.eq_iff.mp h1 with ⟨rfl, _⟩ | ⟨rfl, _⟩
              · exact hxa rfl
              · exact hxu rfl
            · intro h2
              rcases Sym2.eq_iff.mp h2 with ⟨rfl, _⟩ | ⟨rfl, _⟩
              · exact hxb rfl
              · exact hxv rfl

/-- The edge-switched graph `F = edgeSwitchGraph G a b u v` has exactly `1` edge inside `X`. -/
theorem card_edgeFinset_induce_edgeSwitchGraph_X {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {X Y : Finset V} {k t : ℕ}
    (h : IsInBipartiteFamily G X Y k t) {a b u v : V}
    (haX : a ∈ X) (hbX : b ∈ X) (huY : u ∈ Y) (hvY : v ∈ Y) (hab : a ≠ b) :
    #((edgeSwitchGraph G a b u v).induce (X : Set V)).edgeFinset = 1 := by
  classical
  have hnotAdjX : ∀ p ∈ X, ∀ q ∈ X, ¬ G.Adj p q := fun p hp q hq hadj ↦
    Finset.disjoint_left.mp h.disjoint hq (h.bipartiteWith.mem_of_mem_adj hp hadj)
  have huNotX : u ∉ X := fun huX ↦ Finset.disjoint_left.mp h.disjoint huX huY
  have hvNotX : v ∉ X := fun hvX ↦ Finset.disjoint_left.mp h.disjoint hvX hvY
  have heq :
      ((edgeSwitchGraph G a b u v).induce (X : Set V)).edgeFinset =
        {s((⟨a, haX⟩ : X), (⟨b, hbX⟩ : X))} := by
    ext e
    rcases e with ⟨x, y⟩
    simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, SimpleGraph.induce_adj,
      edgeSwitchGraph_adj, Finset.mem_singleton]
    constructor
    · rintro (⟨hxy, _⟩ | ⟨(h1 | h2), hne⟩)
      · exact absurd hxy (hnotAdjX x.1 x.2 y.1 y.2)
      · rcases Sym2.eq_iff.mp h1 with ⟨hxa, hyb⟩ | ⟨hxb, hya⟩
        · exact Sym2.eq_iff.mpr (Or.inl ⟨Subtype.ext hxa, Subtype.ext hyb⟩)
        · exact Sym2.eq_iff.mpr (Or.inr ⟨Subtype.ext hxb, Subtype.ext hya⟩)
      · rcases Sym2.eq_iff.mp h2 with ⟨hxu, _⟩ | ⟨_, hyu⟩
        · exact absurd (hxu ▸ x.2) huNotX
        · exact absurd (hyu ▸ y.2) huNotX
    · intro he
      right
      rcases Sym2.eq_iff.mp he with ⟨hxa, hyb⟩ | ⟨hxb, hya⟩
      · have hxa' : x.1 = a := congrArg Subtype.val hxa
        have hyb' : y.1 = b := congrArg Subtype.val hyb
        exact ⟨Or.inl (by rw [hxa', hyb']), fun hxy ↦ hab (hxa'.symm.trans (hxy.trans hyb'))⟩
      · have hxb' : x.1 = b := congrArg Subtype.val hxb
        have hya' : y.1 = a := congrArg Subtype.val hya
        exact ⟨Or.inl (by rw [hxb', hya', Sym2.eq_swap]),
          fun hxy ↦ hab (hya'.symm.trans (hxy.symm.trans hxb'))⟩
  rw [heq, Finset.card_singleton]

/-- The edge-switched graph `F = edgeSwitchGraph G a b u v` has exactly `1` edge inside `Y`. -/
theorem card_edgeFinset_induce_edgeSwitchGraph_Y {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {X Y : Finset V} {k t : ℕ}
    (h : IsInBipartiteFamily G X Y k t) {a b u v : V}
    (haX : a ∈ X) (hbX : b ∈ X) (huY : u ∈ Y) (hvY : v ∈ Y) (huv : u ≠ v) :
    #((edgeSwitchGraph G a b u v).induce (Y : Set V)).edgeFinset = 1 := by
  classical
  have hnotAdjY : ∀ p ∈ Y, ∀ q ∈ Y, ¬ G.Adj p q := fun p hp q hq hadj ↦
    Finset.disjoint_left.mp h.disjoint (h.bipartiteWith.mem_of_mem_adj' hp hadj.symm) hq
  have haNotY : a ∉ Y := fun haY ↦ Finset.disjoint_left.mp h.disjoint haX haY
  have hbNotY : b ∉ Y := fun hbY ↦ Finset.disjoint_left.mp h.disjoint hbX hbY
  have heq :
      ((edgeSwitchGraph G a b u v).induce (Y : Set V)).edgeFinset =
        {s((⟨u, huY⟩ : Y), (⟨v, hvY⟩ : Y))} := by
    ext e
    rcases e with ⟨x, y⟩
    simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, SimpleGraph.induce_adj,
      edgeSwitchGraph_adj, Finset.mem_singleton]
    constructor
    · rintro (⟨hxy, _⟩ | ⟨(h1 | h2), _⟩)
      · exact absurd hxy (hnotAdjY x.1 x.2 y.1 y.2)
      · rcases Sym2.eq_iff.mp h1 with ⟨hxa, _⟩ | ⟨_, hya⟩
        · exact absurd (hxa ▸ x.2) haNotY
        · exact absurd (hya ▸ y.2) haNotY
      · rcases Sym2.eq_iff.mp h2 with ⟨hxu, hyv⟩ | ⟨hxv, hyu⟩
        · exact Sym2.eq_iff.mpr (Or.inl ⟨Subtype.ext hxu, Subtype.ext hyv⟩)
        · exact Sym2.eq_iff.mpr (Or.inr ⟨Subtype.ext hxv, Subtype.ext hyu⟩)
    · intro he
      right
      rcases Sym2.eq_iff.mp he with ⟨hxu, hyv⟩ | ⟨hxv, hyu⟩
      · have hxu' : x.1 = u := congrArg Subtype.val hxu
        have hyv' : y.1 = v := congrArg Subtype.val hyv
        exact ⟨Or.inr (by rw [hxu', hyv']), fun hxy ↦ huv (hxu'.symm.trans (hxy.trans hyv'))⟩
      · have hxv' : x.1 = v := congrArg Subtype.val hxv
        have hyu' : y.1 = u := congrArg Subtype.val hyu
        exact ⟨Or.inr (by rw [hxv', hyu', Sym2.eq_swap]),
          fun hxy ↦ huv (hyu'.symm.trans (hxy.symm.trans hxv'))⟩
  rw [heq, Finset.card_singleton]

/-- Because `a, b, w` form a triangle in `F = edgeSwitchGraph G a b u v`, `F` is not bipartite. -/
theorem edgeSwitchGraph_not_isBipartite {V : Type*}
    {G : SimpleGraph V} {X Y : Finset V}
    (hdisj : Disjoint X Y) {a b u v w : V}
    (haX : a ∈ X) (hbX : b ∈ X) (hwY : w ∈ Y)
    (hab : a ≠ b) (huw : u ≠ w) (hvw : v ≠ w)
    (haw : G.Adj a w) (hbw : G.Adj b w) :
    ¬ (edgeSwitchGraph G a b u v).IsBipartite := by
  intro hbip
  let F := edgeSwitchGraph G a b u v
  have hFab : F.Adj a b := by
    rw [edgeSwitchGraph_adj]
    exact Or.inr ⟨Or.inl rfl, hab⟩
  have hFbw : F.Adj b w := by
    rw [edgeSwitchGraph_adj]
    left
    refine ⟨hbw, ?_, ?_⟩
    · intro h
      rcases Sym2.eq_iff.mp h with ⟨hba, _⟩ | ⟨_, hwa⟩
      · exact hab hba.symm
      · exact Finset.disjoint_left.mp hdisj haX (hwa ▸ hwY)
    · intro h
      rcases Sym2.eq_iff.mp h with ⟨_, hwv⟩ | ⟨_, hwb⟩
      · exact hvw hwv.symm
      · exact Finset.disjoint_left.mp hdisj hbX (hwb ▸ hwY)
  have hFwa : F.Adj w a := by
    rw [edgeSwitchGraph_adj]
    left
    refine ⟨haw.symm, ?_, ?_⟩
    · intro h
      rcases Sym2.eq_iff.mp h with ⟨hwa, hau⟩ | ⟨hwu, haa⟩
      · exact Finset.disjoint_left.mp hdisj haX (hwa ▸ hwY)
      · exact huw hwu.symm
    · intro h
      rcases Sym2.eq_iff.mp h with ⟨hwb, hav⟩ | ⟨hwv, hab'⟩
      · exact Finset.disjoint_left.mp hdisj hbX (hwb ▸ hwY)
      · exact hvw hwv.symm
  let tri : F.Walk a a := .cons hFab (.cons hFbw (.cons hFwa .nil))
  have hlen : Odd tri.length := ⟨1, rfl⟩
  have heven : Even tri.length := SimpleGraph.isBipartite_iff_forall_walk_even_length.mp hbip a tri
  exact (Nat.not_odd_iff_even.mpr heven) hlen

/-- The edge-switched graph `F = edgeSwitchGraph G a b u v` is connected. -/
theorem edgeSwitchGraph_connected {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {X Y : Finset V} {k t : ℕ}
    (hk : 2 ≤ k) (h : IsInBipartiteFamily G X Y k t) {a b u v : V}
    (haA : a ∈ ({x ∈ X | G.degree x = 2 * k} : Finset V)) (hbX : b ∈ X)
    (huY : u ∈ Y) (hvY : v ∈ Y) (hab : a ≠ b) (huv : u ≠ v) :
    (edgeSwitchGraph G a b u v).Connected := by
  let F := edgeSwitchGraph G a b u v
  have haX : a ∈ X := (Finset.mem_filter.mp haA).1
  have ha_deg : G.degree a = 2 * k := (Finset.mem_filter.mp haA).2
  have hdisj : Disjoint X Y := h.disjoint
  have ha_notY : a ∉ Y := fun haY ↦ Finset.disjoint_left.mp hdisj haX haY
  have hF_au : ∀ y ∈ Y, y ≠ u → F.Adj a y := by
    intro y hyY hyu
    rw [edgeSwitchGraph_adj]
    left
    refine ⟨h.adj_of_mem_heavy haX ha_deg hyY, ?_, ?_⟩
    · intro heq
      rcases Sym2.eq_iff.mp heq with ⟨_, hyu'⟩ | ⟨_, hya⟩
      · exact hyu hyu'
      · exact ha_notY (hya ▸ hyY)
    · intro heq
      rcases Sym2.eq_iff.mp heq with ⟨hab', _⟩ | ⟨hav', _⟩
      · exact hab hab'
      · exact ha_notY (hav' ▸ hvY)
  have hF_uv : F.Adj u v := by
    rw [edgeSwitchGraph_adj]
    exact Or.inr ⟨Or.inr rfl, huv⟩
  have hF_ab : F.Adj a b := by
    rw [edgeSwitchGraph_adj]
    exact Or.inr ⟨Or.inl rfl, hab⟩
  have hreachY : ∀ y ∈ Y, F.Reachable a y := by
    intro y hyY
    by_cases hyu : y = u
    · subst hyu
      exact (hF_au v hvY huv.symm).reachable.trans hF_uv.symm.reachable
    · exact (hF_au y hyY hyu).reachable
  rw [SimpleGraph.connected_iff_exists_forall_reachable]
  refine ⟨a, fun x ↦ ?_⟩
  have hx_mem : x ∈ X ∨ x ∈ Y := by
    simpa [h.union_parts] using Finset.mem_union.mp (h.union_parts.symm ▸ Finset.mem_univ x)
  rcases hx_mem with hxX | hxY
  · by_cases hxa : x = a
    · rw [hxa]
    · by_cases hxb : x = b
      · rw [hxb]; exact hF_ab.reachable
      · have hx_deg : k ≤ G.degree x := by
          by_cases hxA : x ∈ ({z ∈ X | G.degree z = 2 * k} : Finset V)
          · rw [(Finset.mem_filter.mp hxA).2]; omega
          · rw [h.deg_not_heavy x hxA]
        have hgt : 1 < #(G.neighborFinset x) := by
          rw [SimpleGraph.card_neighborFinset_eq_degree]
          omega
        obtain ⟨y₁, hy₁, y₂, hy₂, hy12⟩ := Finset.one_lt_card.mp hgt
        have hxy₁ : G.Adj x y₁ := (SimpleGraph.mem_neighborFinset G x y₁).mp hy₁
        have hxy₂ : G.Adj x y₂ := (SimpleGraph.mem_neighborFinset G x y₂).mp hy₂
        have hy₁Y : y₁ ∈ Y := h.bipartiteWith.mem_of_mem_adj hxX hxy₁
        have hy₂Y : y₂ ∈ Y := h.bipartiteWith.mem_of_mem_adj hxX hxy₂
        have hF_adj_of_ne_u : ∀ {y : V}, G.Adj x y → y ∈ Y → y ≠ u → F.Adj x y := by
          intro y hxy hyY hyu
          rw [edgeSwitchGraph_adj]
          left
          refine ⟨hxy, ?_, ?_⟩
          · intro heq
            rcases Sym2.eq_iff.mp heq with ⟨hxa', _⟩ | ⟨_, hya⟩
            · exact hxa hxa'
            · exact ha_notY (hya ▸ hyY)
          · intro heq
            rcases Sym2.eq_iff.mp heq with ⟨hxb', _⟩ | ⟨_, hyb⟩
            · exact hxb hxb'
            · exact Finset.disjoint_left.mp hdisj hbX (hyb ▸ hyY)
        by_cases hy₁u : y₁ = u
        · have hy₂u : y₂ ≠ u := fun h2 ↦ hy12 (hy₁u.trans h2.symm)
          exact (hreachY y₂ hy₂Y).trans (hF_adj_of_ne_u hxy₂ hy₂Y hy₂u).reachable.symm
        · exact (hreachY y₁ hy₁Y).trans (hF_adj_of_ne_u hxy₁ hy₁Y hy₁u).reachable.symm
  · exact hreachY x hxY

/-- The edge-switched graph `F = edgeSwitchGraph G a b u v` is a `$0_k$-graph` with degree set
`{k, 2k}`. -/
theorem edgeSwitchGraph_isZeroModGraph {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {X Y : Finset V} {k t : ℕ}
    (h : IsInBipartiteFamily G X Y k t) {a b u v : V}
    (haX : a ∈ X) (hbX : b ∈ X) (huY : u ∈ Y) (hvY : v ∈ Y)
    (hab : a ≠ b) (huv : u ≠ v) (hau : G.Adj a u) (hbv : G.Adj b v) :
    (edgeSwitchGraph G a b u v).IsZeroModGraph k ∧
      ∀ x : V, (edgeSwitchGraph G a b u v).degree x = k ∨
        (edgeSwitchGraph G a b u v).degree x = 2 * k := by
  have hdeg : ∀ x : V, (edgeSwitchGraph G a b u v).degree x = G.degree x :=
    edgeSwitchGraph_degree_eq h haX hbX huY hvY hab huv hau hbv
  refine ⟨?_, fun x ↦ by rw [hdeg x]; exact h.degree_mem x⟩
  rw [SimpleGraph.isZeroModGraph_iff_forall_degree]
  intro x
  rw [hdeg x]
  exact h.isZeroModGraph.degree_dvd x

end NonbipartiteExamples

/-! ### 3. Disproof of Both Conjectures -/

section Counterexamples

private noncomputable abbrev bipCounterexample (k : ℕ) : SimpleGraph (Fin (4 * k - tSeq k)) :=
  blockBipartiteGraph k (tSeq k)

private lemma bipCounterexample_in_family {k : ℕ} (hk : 2 ≤ k) :
    IsInBipartiteFamily (bipCounterexample k) (blockX k (tSeq k)) (blockY k (tSeq k)) k
      (tSeq k) :=
  blockBipartiteGraph_isInBipartiteFamily (tSeq_bounds hk).1 (tSeq_bounds hk).2

private lemma exists_nonbipCounterexample (k : ℕ) :
    ∃ F : SimpleGraph (Fin (4 * k - tSeq k)),
      2 ≤ k → ∀ [DecidableRel F.Adj],
        F.Connected ∧ ¬ F.IsBipartite ∧ F.IsZeroModGraph k ∧
          (∀ x, F.degree x = k ∨ F.degree x = 2 * k) ∧
          #(F.induce (blockX k (tSeq k) : Set (Fin (4 * k - tSeq k)))).edgeFinset = 1 ∧
          #{x ∈ blockX k (tSeq k) | F.degree x = 2 * k} = tSeq k ∧
          (∀ x ∈ ({z ∈ blockX k (tSeq k) | F.degree z = 2 * k} :
            Finset (Fin (4 * k - tSeq k))), F.degree x = 2 * k) ∧
          (∀ x ∉ ({z ∈ blockX k (tSeq k) | F.degree z = 2 * k} :
            Finset (Fin (4 * k - tSeq k))), F.degree x = k) := by
  by_cases hk : 2 ≤ k
  · obtain ⟨ht1, ht2⟩ := tSeq_bounds hk
    let G0 := bipCounterexample k
    have hfam : IsInBipartiteFamily G0 (blockX k (tSeq k)) (blockY k (tSeq k)) k (tSeq k) :=
      bipCounterexample_in_family hk
    obtain ⟨a, b, u, v, w, haA, hbB, hvY, hwY, huY, hvw, huv, huw, hbv, hbw, hau, _, haw⟩ :=
      exists_edgeSwitch_params hk ht1 ht2 hfam
    have haX : a ∈ blockX k (tSeq k) := (Finset.mem_filter.mp haA).1
    have hbX : b ∈ blockX k (tSeq k) := (Finset.mem_sdiff.mp hbB).1
    have hb_notA : b ∉ ({x ∈ blockX k (tSeq k) | G0.degree x = 2 * k} :
        Finset (Fin (4 * k - tSeq k))) := (Finset.mem_sdiff.mp hbB).2
    have hab : a ≠ b := fun h ↦ hb_notA (h ▸ haA)
    refine ⟨edgeSwitchGraph G0 a b u v, fun _ hinst ↦ ?_⟩
    have heq_inst : hinst = instDecidableRelEdgeSwitchGraphAdj G0 a b u v := Subsingleton.elim _ _
    subst heq_inst
    have hdeg_eq : ∀ x, (edgeSwitchGraph G0 a b u v).degree x = G0.degree x :=
      edgeSwitchGraph_degree_eq hfam haX hbX huY hvY hab huv hau hbv
    have hA_eq :
        ({x ∈ blockX k (tSeq k) | (edgeSwitchGraph G0 a b u v).degree x = 2 * k} :
          Finset (Fin (4 * k - tSeq k))) =
          {x ∈ blockX k (tSeq k) | G0.degree x = 2 * k} := by
      ext x
      simp only [Finset.mem_filter]
      rw [hdeg_eq x]
    obtain ⟨hz, hdeg_mem⟩ := edgeSwitchGraph_isZeroModGraph hfam haX hbX huY hvY hab huv hau hbv
    refine ⟨?_, ?_, hz, hdeg_mem, ?_, ?_, ?_, ?_⟩
    · exact edgeSwitchGraph_connected hk hfam haA hbX huY hvY hab huv
    · exact edgeSwitchGraph_not_isBipartite hfam.disjoint haX hbX hwY hab huw hvw haw hbw
    · exact card_edgeFinset_induce_edgeSwitchGraph_X hfam haX hbX huY hvY hab
    · rw [hA_eq]; exact hfam.card_heavy
    · intro x hx
      rw [hdeg_eq x]
      rw [hA_eq] at hx
      exact (Finset.mem_filter.mp hx).2
    · intro x hx
      rw [hA_eq] at hx
      rw [hdeg_eq x]
      exact hfam.deg_not_heavy x hx
  · exact ⟨⊥, fun h _ ↦ absurd h hk⟩

/-- **Explicit connected bipartite counterexample sequence**: for `k ≥ 2`,
`G_k = blockBipartiteGraph k (tSeq k)` is a connected bipartite `$0_k$-graph` with degree set
`{k, 2k}` satisfying `χ_k'(G_k) ≥ (4 - 2√2 + o(1)) k`. -/
theorem counterexamples_bipartite_lower_bound :
    ∃ r : ℕ → ℝ, r =o[atTop] (fun _ ↦ (1 : ℝ)) ∧
      (∀ k : ℕ, 2 ≤ k →
        (blockBipartiteGraph k (tSeq k)).Connected ∧
        (blockBipartiteGraph k (tSeq k)).IsBipartite ∧
        (blockBipartiteGraph k (tSeq k)).IsZeroModGraph k ∧
        (∀ x, (blockBipartiteGraph k (tSeq k)).degree x = k ∨
          (blockBipartiteGraph k (tSeq k)).degree x = 2 * k) ∧
        (∃ x, (blockBipartiteGraph k (tSeq k)).degree x = k) ∧
        (∃ x, (blockBipartiteGraph k (tSeq k)).degree x = 2 * k)) ∧
      ∀ᶠ k in atTop,
        (4 - 2 * Real.sqrt 2 + r k) * (k : ℝ) ≤
          (((blockBipartiteGraph k (tSeq k)).modChromaticIndex k).toNat : ℝ) := by
  let G : ∀ k : ℕ, SimpleGraph (Fin (4 * k - tSeq k)) := fun k ↦ blockBipartiteGraph k (tSeq k)
  let X : ∀ k : ℕ, Finset (Fin (4 * k - tSeq k)) := fun k ↦ blockX k (tSeq k)
  let Y : ∀ k : ℕ, Finset (Fin (4 * k - tSeq k)) := fun k ↦ blockY k (tSeq k)
  let A : ∀ k : ℕ, Finset (Fin (4 * k - tSeq k)) := fun k ↦
    {v ∈ X k | (G k).degree v = 2 * k}
  have hfam_all : ∀ k : ℕ, 2 ≤ k → IsInBipartiteFamily (G k) (X k) (Y k) k (tSeq k) :=
    fun k hk ↦ bipCounterexample_in_family hk
  let r : ℕ → ℝ := fun k ↦ gFun k (tSeq k) / (k : ℝ) - (3 - 2 * Real.sqrt 2)
  have hr_lim : Tendsto r atTop (𝓝 0) := by
    have h1 := tendsto_gFun_tSeq_div.sub (tendsto_const_nhds (x := (3 - 2 * Real.sqrt 2 : ℝ)))
    simpa [r, sub_self] using h1
  refine ⟨r, (Asymptotics.isLittleO_one_iff (F := ℝ)).mpr hr_lim, fun k hk ↦ ?_, ?_⟩
  · have hfam := hfam_all k hk
    obtain ⟨ht1, _⟩ := tSeq_bounds hk
    have hA_ne : (A k).Nonempty := Finset.card_pos.mp (by rw [hfam.card_heavy]; omega)
    obtain ⟨a, ha⟩ := hA_ne
    have hY_ne : (Y k).Nonempty := Finset.card_pos.mp (by rw [hfam.card_Y]; omega)
    obtain ⟨y, hy⟩ := hY_ne
    have hy_notA : y ∉ A k := fun hyA ↦
      Finset.disjoint_left.mp hfam.disjoint (Finset.filter_subset _ _ hyA) hy
    exact ⟨hfam.connected hk ht1, hfam.isBipartite, hfam.isZeroModGraph, hfam.degree_mem,
      ⟨y, hfam.deg_not_heavy y hy_notA⟩, ⟨a, (Finset.mem_filter.mp ha).2⟩⟩
  · filter_upwards [eventually_ge_atTop 2] with k hk
    obtain ⟨ht1, ht2⟩ := tSeq_bounds hk
    have hfam := hfam_all k hk
    have hlb := general_lower_bound (G k) ht1 ht2 (X k) (Y k) (A k)
      hfam.disjoint hfam.union_parts hfam.card_X hfam.card_Y (Finset.filter_subset _ _)
      hfam.card_heavy (fun _ hv ↦ (Finset.mem_filter.mp hv).2) hfam.deg_not_heavy
    have hpX : #((G k).induce (X k : Set (Fin (4 * k - tSeq k)))).edgeFinset = 0 :=
      hfam.card_edgeFinset_induce_X
    rw [hpX] at hlb
    have hlb_z : (k : ℤ) + ⌈((tSeq k : ℤ) * ((k : ℤ) - tSeq k) - 2 * (0 : ℤ) : ℝ) /
        (2 * (k : ℝ) - tSeq k)⌉ ≤ ((G k).modChromaticIndex k).toNat := by
      have hmr : ⌈((tSeq k : ℤ) * ((k : ℤ) - tSeq k) - 2 * (0 : ℤ) : ℝ) /
          (2 * (k : ℝ) - tSeq k)⌉ ≤
          max (0 : ℤ) ⌈((tSeq k : ℤ) * ((k : ℤ) - tSeq k) - 2 * ((0 : ℕ) : ℤ) : ℝ) /
            (2 * (k : ℝ) - tSeq k)⌉ := by
        simp
      exact le_trans (add_le_add_right hmr (k : ℤ)) hlb
    have hcast :
        (((k : ℤ) + ⌈((tSeq k : ℤ) * ((k : ℤ) - tSeq k) - 2 * (0 : ℤ) : ℝ) /
          (2 * (k : ℝ) - tSeq k)⌉ : ℤ) : ℝ) ≤ (((G k).modChromaticIndex k).toNat : ℝ) := by
      exact_mod_cast hlb_z
    have hle1 : ((tSeq k : ℤ) * ((k : ℤ) - tSeq k) - 2 * (0 : ℤ) : ℝ) /
          (2 * (k : ℝ) - tSeq k) ≤
        (⌈((tSeq k : ℤ) * ((k : ℤ) - tSeq k) - 2 * (0 : ℤ) : ℝ) /
          (2 * (k : ℝ) - tSeq k)⌉ : ℝ) := Int.le_ceil _
    have hk_ne : (k : ℝ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
    have h2kt_ne : 2 * (k : ℝ) - tSeq k ≠ 0 := by
      have : (tSeq k : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : tSeq k ≤ k)
      have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      linarith
    have heq_lhs :
        (4 - 2 * Real.sqrt 2 + r k) * (k : ℝ) =
          (k : ℝ) + ((tSeq k : ℤ) * ((k : ℤ) - tSeq k) - 2 * (0 : ℤ) : ℝ) /
            (2 * (k : ℝ) - tSeq k) := by
      dsimp only [r]
      rw [gFun_apply]
      push_cast
      field_simp
      ring
    rw [heq_lhs]
    push_cast at hcast hle1 ⊢
    linarith

/-- **Explicit connected nonbipartite counterexample sequence**: for `k ≥ 2`, there exists a
connected nonbipartite `$0_k$-graph` `F_k` on `Fin (4k - t_k)` with degree set `{k, 2k}`
satisfying `χ_k'(F_k) ≥ (4 - 2√2 + o(1)) k`. -/
theorem counterexamples_nonbipartite_lower_bound :
    ∃ (F : ∀ k : ℕ, SimpleGraph (Fin (4 * k - tSeq k))) (r : ℕ → ℝ),
      r =o[atTop] (fun _ ↦ (1 : ℝ)) ∧
      (∀ k : ℕ, 2 ≤ k →
        (F k).Connected ∧ ¬ (F k).IsBipartite ∧ (F k).IsZeroModGraph k ∧
        (∀ x, ((F k).neighborSet x).ncard = k ∨ ((F k).neighborSet x).ncard = 2 * k) ∧
        (∃ x, ((F k).neighborSet x).ncard = k) ∧
        (∃ x, ((F k).neighborSet x).ncard = 2 * k)) ∧
      ∀ᶠ k in atTop,
        (4 - 2 * Real.sqrt 2 + r k) * (k : ℝ) ≤ (((F k).modChromaticIndex k).toNat : ℝ) := by
  classical
  choose F hF using exists_nonbipCounterexample
  let r : ℕ → ℝ := fun k ↦
    (gFun k (tSeq k) / (k : ℝ) - (3 - 2 * Real.sqrt 2)) -
      2 * (1 : ℝ) / ((k : ℝ) * (2 * (k : ℝ) - tSeq k))
  have h1_lim :
      Tendsto (fun k : ℕ ↦ 2 * (1 : ℝ) / ((k : ℝ) * (2 * (k : ℝ) - tSeq k))) atTop (𝓝 0) := by
    have hnum : Tendsto (fun k : ℕ ↦ (1 : ℝ) / (k : ℝ) ^ 2) atTop (𝓝 0) := by
      have hsq : Tendsto (fun k : ℕ ↦ (k : ℝ) ^ 2) atTop atTop :=
        (tendsto_pow_atTop (by omega : 2 ≠ 0)).comp tendsto_natCast_atTop_atTop
      have hinv : Tendsto (fun k : ℕ ↦ ((k : ℝ) ^ 2)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp hsq
      simpa [one_div] using hinv
    have hden :
        Tendsto (fun k : ℕ ↦ (2 : ℝ) / (2 - (tSeq k : ℝ) / (k : ℝ)))
          atTop (𝓝 (2 / (2 - (2 - Real.sqrt 2)))) := by
      refine tendsto_const_nhds.div (tendsto_const_nhds.sub tendsto_tSeq_div) ?_
      have hs : 0 < Real.sqrt 2 := Real.sqrt_pos_of_pos (by norm_num)
      linarith
    have hprod := hden.mul hnum
    rw [mul_zero] at hprod
    refine hprod.congr' ?_
    filter_upwards [eventually_ge_atTop 2] with k hk
    have hk_ne : (k : ℝ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
    have ht_le := (tSeq_bounds hk).2
    have h2kt_ne : (2 : ℝ) - (tSeq k : ℝ) / k ≠ 0 := by
      have : (tSeq k : ℝ) / k ≤ 1 := by
        rw [div_le_one (by exact_mod_cast (by omega : 0 < k))]
        exact_mod_cast (by omega : tSeq k ≤ k)
      linarith
    field_simp
  have hr_lim : Tendsto r atTop (𝓝 0) := by
    have h1 := tendsto_gFun_tSeq_div.sub (tendsto_const_nhds (x := (3 - 2 * Real.sqrt 2 : ℝ)))
    rw [sub_self] at h1
    simpa [r, sub_self] using h1.sub h1_lim
  refine ⟨F, r, (Asymptotics.isLittleO_one_iff (F := ℝ)).mpr hr_lim, ?_, ?_⟩
  · intro k hk
    obtain ⟨hc, hnb, hz, hd, _, hA_card, hA_deg, hnotA_deg⟩ := hF k hk
    obtain ⟨ht1, _⟩ := tSeq_bounds hk
    let A : Finset (Fin (4 * k - tSeq k)) := {z ∈ blockX k (tSeq k) | (F k).degree z = 2 * k}
    obtain ⟨a, ha⟩ := Finset.card_pos.mp (by rw [hA_card]; omega)
    have hfam := bipCounterexample_in_family hk
    obtain ⟨y, hy⟩ := Finset.card_pos.mp (by rw [hfam.card_Y]; omega)
    have hy_notA : y ∉ A := fun hyA ↦
      Finset.disjoint_left.mp hfam.disjoint (Finset.filter_subset _ _ hyA) hy
    refine ⟨hc, hnb, hz, fun x ↦ ?_, ⟨y, ?_⟩, ⟨a, ?_⟩⟩
    · rw [SimpleGraph.ncard_neighborSet]
      exact hd x
    · rw [SimpleGraph.ncard_neighborSet]
      exact hnotA_deg y hy_notA
    · rw [SimpleGraph.ncard_neighborSet]
      exact hA_deg a ha
  · filter_upwards [eventually_ge_atTop 2] with k hk
    obtain ⟨ht1, ht2⟩ := tSeq_bounds hk
    obtain ⟨_, _, _, _, hpX, hA_card, hA_deg, hnotA_deg⟩ := hF k hk
    have hfam := bipCounterexample_in_family hk
    let X : Finset (Fin (4 * k - tSeq k)) := blockX k (tSeq k)
    let Y : Finset (Fin (4 * k - tSeq k)) := blockY k (tSeq k)
    let A : Finset (Fin (4 * k - tSeq k)) := {x ∈ X | (F k).degree x = 2 * k}
    have hdisj : Disjoint X Y := hfam.disjoint
    have huniv : X ∪ Y = Finset.univ := hfam.union_parts
    have hX : #X = 2 * k - tSeq k := hfam.card_X
    have hY : #Y = 2 * k := hfam.card_Y
    have hlb := general_lower_bound (F k) ht1 ht2 X Y A hdisj huniv hX hY
      (Finset.filter_subset _ _) hA_card hA_deg hnotA_deg
    rw [hpX] at hlb
    have hlb_z : (k : ℤ) + ⌈((tSeq k : ℤ) * ((k : ℤ) - tSeq k) - 2 * (1 : ℤ) : ℝ) /
        (2 * (k : ℝ) - tSeq k)⌉ ≤ ((F k).modChromaticIndex k).toNat := by
      have hmr : ⌈((tSeq k : ℤ) * ((k : ℤ) - tSeq k) - 2 * (1 : ℤ) : ℝ) /
          (2 * (k : ℝ) - tSeq k)⌉ ≤
          max (0 : ℤ) ⌈((tSeq k : ℤ) * ((k : ℤ) - tSeq k) - 2 * ((1 : ℕ) : ℤ) : ℝ) /
            (2 * (k : ℝ) - tSeq k)⌉ := by
        simp
      exact le_trans (add_le_add_right hmr (k : ℤ)) hlb
    have hcast :
        (((k : ℤ) + ⌈((tSeq k : ℤ) * ((k : ℤ) - tSeq k) - 2 * (1 : ℤ) : ℝ) /
          (2 * (k : ℝ) - tSeq k)⌉ : ℤ) : ℝ) ≤ (((F k).modChromaticIndex k).toNat : ℝ) := by
      exact_mod_cast hlb_z
    have hle1 : ((tSeq k : ℤ) * ((k : ℤ) - tSeq k) - 2 * (1 : ℤ) : ℝ) /
          (2 * (k : ℝ) - tSeq k) ≤
        (⌈((tSeq k : ℤ) * ((k : ℤ) - tSeq k) - 2 * (1 : ℤ) : ℝ) /
          (2 * (k : ℝ) - tSeq k)⌉ : ℝ) := Int.le_ceil _
    have hk_ne : (k : ℝ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
    have h2kt_ne : 2 * (k : ℝ) - tSeq k ≠ 0 := by
      have : (tSeq k : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : tSeq k ≤ k)
      have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      linarith
    have heq_lhs :
        (4 - 2 * Real.sqrt 2 + r k) * (k : ℝ) =
          (k : ℝ) + ((tSeq k : ℤ) * ((k : ℤ) - tSeq k) - 2 * (1 : ℤ) : ℝ) /
            (2 * (k : ℝ) - tSeq k) := by
      dsimp only [r]
      rw [gFun_apply]
      push_cast
      field_simp
      ring
    rw [heq_lhs]
    push_cast at hcast hle1 ⊢
    linarith

private lemma three_sub_two_sqrt_two_pos : 0 < 3 - 2 * Real.sqrt 2 := by
  have h : 2 * Real.sqrt 2 < 3 := by
    have h2 : (2 * Real.sqrt 2) ^ 2 < 3 ^ 2 := by
      have hs : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      calc (2 * Real.sqrt 2) ^ 2 = 4 * Real.sqrt 2 ^ 2 := by ring
        _ = 8 := by rw [hs]; norm_num
        _ < 9 := by norm_num
        _ = 3 ^ 2 := by norm_num
    nlinarith [Real.sqrt_nonneg 2]
  linarith

private lemma not_le_additive_of_asymp {V : ℕ → Type*}
    (G : ∀ k, SimpleGraph (V k)) (r : ℕ → ℝ) (hr : r =o[atTop] (fun _ ↦ (1 : ℝ)))
    (hlb : ∀ᶠ k in atTop,
      (4 - 2 * Real.sqrt 2 + r k) * (k : ℝ) ≤ (((G k).modChromaticIndex k).toNat : ℝ))
    (C : ℕ) (hC : ∀ k, 2 ≤ k → (G k).modChromaticIndex k ≤ ((k + C : ℕ) : ℕ∞)) :
    False := by
  set α : ℝ := 3 - 2 * Real.sqrt 2
  have hα : 0 < α := three_sub_two_sqrt_two_pos
  have hr_lim : Tendsto r atTop (𝓝 0) := (Asymptotics.isLittleO_one_iff (F := ℝ)).mp hr
  have hr_ev : ∀ᶠ k in atTop, -(α / 2) ≤ r k := by
    have hball := hr_lim.eventually (Metric.ball_mem_nhds 0 (half_pos hα))
    filter_upwards [hball] with k hk
    rw [dist_zero_right, Real.norm_eq_abs] at hk
    linarith [(abs_lt.mp hk).1]
  have hgt_ev : ∀ᶠ k : ℕ in atTop, (C : ℝ) < (α / 2) * (k : ℝ) := by
    have hlim : Tendsto (fun k : ℕ ↦ (k : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
    have hev : ∀ᶠ k : ℕ in atTop, (2 * (C : ℝ) / α) < (k : ℝ) :=
      hlim.eventually (eventually_gt_atTop (2 * (C : ℝ) / α))
    filter_upwards [hev] with k hk
    rw [div_lt_iff₀ hα] at hk
    linarith
  obtain ⟨K, hk2, hC_lt, hrK, hlbK⟩ :=
    ((eventually_ge_atTop 2).and (hgt_ev.and (hr_ev.and hlb))).exists
  have hup : (((G K).modChromaticIndex K).toNat : ℝ) ≤ (K : ℝ) + C := by
    have h1 : ((G K).modChromaticIndex K).toNat ≤ K + C := by
      have hfin : (G K).modChromaticIndex K < ⊤ :=
        lt_of_le_of_lt (hC K hk2) (WithTop.coe_lt_top _)
      have hcast_eq : (((G K).modChromaticIndex K).toNat : ℕ∞) = (G K).modChromaticIndex K :=
        ENat.natCast_toNat hfin.ne
      rw [← Nat.cast_le (α := ℕ∞), hcast_eq]
      exact hC K hk2
    exact_mod_cast h1
  have h4 : (4 - 2 * Real.sqrt 2 + r K) * (K : ℝ) ≥ (1 + α / 2) * (K : ℝ) := by
    have hK_nonneg : (0 : ℝ) ≤ (K : ℝ) := Nat.cast_nonneg K
    have : 4 - 2 * Real.sqrt 2 + r K ≥ 1 + α / 2 := by dsimp only [α]; linarith
    nlinarith
  linarith

private lemma not_le_littleO_of_asymp {V : ℕ → Type*}
    (G : ∀ k, SimpleGraph (V k)) (r : ℕ → ℝ) (hr : r =o[atTop] (fun _ ↦ (1 : ℝ)))
    (hlb : ∀ᶠ k in atTop,
      (4 - 2 * Real.sqrt 2 + r k) * (k : ℝ) ≤ (((G k).modChromaticIndex k).toNat : ℝ))
    (f : ℕ → ℝ) (hf_o : f =o[atTop] (fun k : ℕ ↦ (k : ℝ)))
    (hf_le : ∀ k, 2 ≤ k → (((G k).modChromaticIndex k).toNat : ℝ) ≤ (k : ℝ) + f k) :
    False := by
  set α : ℝ := 3 - 2 * Real.sqrt 2
  have hα : 0 < α := three_sub_two_sqrt_two_pos
  have hr_lim : Tendsto r atTop (𝓝 0) := (Asymptotics.isLittleO_one_iff (F := ℝ)).mp hr
  have hr_ev : ∀ᶠ k in atTop, -(α / 4) ≤ r k := by
    have hball := hr_lim.eventually (Metric.ball_mem_nhds 0 (by positivity : 0 < α / 4))
    filter_upwards [hball] with k hk
    rw [dist_zero_right, Real.norm_eq_abs] at hk
    linarith [(abs_lt.mp hk).1]
  have hf_ev : ∀ᶠ k in atTop, f k ≤ (α / 4) * (k : ℝ) := by
    have h := (Asymptotics.isLittleO_iff.mp hf_o) (by positivity : 0 < α / 4)
    filter_upwards [h] with k hk
    rw [Real.norm_eq_abs, Real.norm_of_nonneg (Nat.cast_nonneg k)] at hk
    exact (le_abs_self (f k)).trans hk
  obtain ⟨K, hk2, hrK, hfK, hlbK⟩ :=
    ((eventually_ge_atTop 2).and (hr_ev.and (hf_ev.and hlb))).exists
  have hup := hf_le K hk2
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
  have hlow : (1 + 3 * α / 4) * (K : ℝ) ≤ (4 - 2 * Real.sqrt 2 + r K) * (K : ℝ) := by
    have : 1 + 3 * α / 4 ≤ 4 - 2 * Real.sqrt 2 + r K := by dsimp only [α]; linarith
    nlinarith
  nlinarith

/-- Disproof of `BotlerColucciKohayakawaConjecture` via connected bipartite `$0_k$-graphs` with
degree set `{k, 2k}`. -/
theorem not_botlerColucciKohayakawaConjecture_by_bipartite :
    ¬ BotlerColucciKohayakawaConjecture := by
  rintro ⟨C, hC⟩
  obtain ⟨r, hr, _, hlb⟩ := counterexamples_bipartite_lower_bound
  exact not_le_additive_of_asymp (fun k ↦ blockBipartiteGraph k (tSeq k)) r hr hlb C
    (fun k hk ↦ hC k hk (4 * k - tSeq k) (blockBipartiteGraph k (tSeq k)))

/-- Disproof of `BertheEtAlConjecture` via connected bipartite `$0_k$-graphs` with degree set
`{k, 2k}`. -/
theorem not_bertheEtAlConjecture_by_bipartite :
    ¬ BertheEtAlConjecture := by
  rintro ⟨f, hf_o, hf_le⟩
  obtain ⟨r, hr, hprop, hlb⟩ := counterexamples_bipartite_lower_bound
  exact not_le_littleO_of_asymp (fun k ↦ blockBipartiteGraph k (tSeq k)) r hr hlb f hf_o
    (fun k hk ↦ hf_le k hk (4 * k - tSeq k) (blockBipartiteGraph k (tSeq k)) (hprop k hk).2.2.1)

/-- Disproof of `BotlerColucciKohayakawaConjecture` via connected nonbipartite `$0_k$-graphs` with
degree set `{k, 2k}`. -/
theorem not_botlerColucciKohayakawaConjecture_by_nonbipartite :
    ¬ BotlerColucciKohayakawaConjecture := by
  rintro ⟨C, hC⟩
  obtain ⟨F, r, hr, _, hlb⟩ := counterexamples_nonbipartite_lower_bound
  exact not_le_additive_of_asymp F r hr hlb C (fun k hk ↦ hC k hk (4 * k - tSeq k) (F k))

/-- Disproof of `BertheEtAlConjecture` via connected nonbipartite `$0_k$-graphs` with degree set
`{k, 2k}`. -/
theorem not_bertheEtAlConjecture_by_nonbipartite :
    ¬ BertheEtAlConjecture := by
  rintro ⟨f, hf_o, hf_le⟩
  obtain ⟨F, r, hr, hprop, hlb⟩ := counterexamples_nonbipartite_lower_bound
  exact not_le_littleO_of_asymp F r hr hlb f hf_o
    (fun k hk ↦ hf_le k hk (4 * k - tSeq k) (F k) (hprop k hk).2.2.1)

/-- Both `BotlerColucciKohayakawaConjecture` and `BertheEtAlConjecture` are false, witnessed
explicitly by connected bipartite `$0_k$-graphs` with degree set `{k, 2k}` and by connected
nonbipartite `$0_k$-graphs` with degree set `{k, 2k}`. -/
theorem counterexamples_disprove_conjectures :
    ¬ BotlerColucciKohayakawaConjecture ∧ ¬ BertheEtAlConjecture ∧
      (∃ (G : ∀ k : ℕ, SimpleGraph (Fin (4 * k - tSeq k))) (r : ℕ → ℝ),
        r =o[atTop] (fun _ ↦ (1 : ℝ)) ∧
        (∀ k : ℕ, 2 ≤ k →
          (G k).Connected ∧ (G k).IsBipartite ∧ (G k).IsZeroModGraph k ∧
          (∀ x, ((G k).neighborSet x).ncard = k ∨ ((G k).neighborSet x).ncard = 2 * k) ∧
          (∃ x, ((G k).neighborSet x).ncard = k) ∧
          (∃ x, ((G k).neighborSet x).ncard = 2 * k)) ∧
        ∀ᶠ k in atTop,
          (4 - 2 * Real.sqrt 2 + r k) * (k : ℝ) ≤ (((G k).modChromaticIndex k).toNat : ℝ)) ∧
      (∃ (F : ∀ k : ℕ, SimpleGraph (Fin (4 * k - tSeq k))) (r : ℕ → ℝ),
        r =o[atTop] (fun _ ↦ (1 : ℝ)) ∧
        (∀ k : ℕ, 2 ≤ k →
          (F k).Connected ∧ ¬ (F k).IsBipartite ∧ (F k).IsZeroModGraph k ∧
          (∀ x, ((F k).neighborSet x).ncard = k ∨ ((F k).neighborSet x).ncard = 2 * k) ∧
          (∃ x, ((F k).neighborSet x).ncard = k) ∧
          (∃ x, ((F k).neighborSet x).ncard = 2 * k)) ∧
        ∀ᶠ k in atTop,
          (4 - 2 * Real.sqrt 2 + r k) * (k : ℝ) ≤ (((F k).modChromaticIndex k).toNat : ℝ)) := by
  refine ⟨not_botlerColucciKohayakawaConjecture_by_bipartite,
    not_bertheEtAlConjecture_by_bipartite, ?_, counterexamples_nonbipartite_lower_bound⟩
  obtain ⟨r, hr, hprop, hlb⟩ := counterexamples_bipartite_lower_bound
  refine ⟨fun k ↦ blockBipartiteGraph k (tSeq k), r, hr, fun k hk ↦ ?_, hlb⟩
  obtain ⟨hc, hb, hz, hd, hk_ex, h2k_ex⟩ := hprop k hk
  refine ⟨hc, hb, hz, fun x ↦ ?_, ?_, ?_⟩
  · rw [SimpleGraph.ncard_neighborSet]
    exact hd x
  · obtain ⟨x, hx⟩ := hk_ex
    exact ⟨x, by rw [SimpleGraph.ncard_neighborSet]; exact hx⟩
  · obtain ⟨x, hx⟩ := h2k_ex
    exact ⟨x, by rw [SimpleGraph.ncard_neighborSet]; exact hx⟩

end Counterexamples

/-! ### 4. Small-Parameter Sanity Checks (`k = 2, t = 1`) -/

section SanityChecks

/-- At `k = 2`, the optimal parameter is `tSeq 2 = 1` and the bipartite counterexample member
`blockBipartiteGraph 2 1` is non-degenerate on `Fin 7` with `3` vertices in `X`, `4` in `Y`,
`1` heavy vertex of degree `4`, and all other vertices of degree `2`. -/
theorem blockBipartiteGraph_two_one_sanity :
    tSeq 2 = 1 ∧
      IsInBipartiteFamily (blockBipartiteGraph 2 1) (blockX 2 1) (blockY 2 1) 2 1 ∧
      (blockBipartiteGraph 2 1).Connected ∧
      (blockBipartiteGraph 2 1).IsZeroModGraph 2 := by
  have ht : tSeq 2 = 1 := by
    have h := tSeq_bounds (k := 2) (by omega)
    omega
  have hfam :=
    blockBipartiteGraph_isInBipartiteFamily (k := 2) (t := 1) (le_rfl) (by omega)
  exact ⟨ht, hfam, hfam.connected (by omega) le_rfl, hfam.isZeroModGraph⟩

/-- At `k = 2`, the nonbipartite edge-switch graph on `Fin 7` satisfies all conditions
(connected, nonbipartite, `$0_2$-graph`, degree set `{2, 4}`). -/
theorem nonbipartite_two_sanity :
    ∃ F : SimpleGraph (Fin (4 * 2 - tSeq 2)),
      F.Connected ∧ ¬ F.IsBipartite ∧ F.IsZeroModGraph 2 ∧
        (∀ x, (F.neighborSet x).ncard = 2 ∨ (F.neighborSet x).ncard = 4) := by
  obtain ⟨F, r, hr, hprop, hlb⟩ := counterexamples_nonbipartite_lower_bound
  obtain ⟨hc, hnb, hz, hd, _⟩ := hprop 2 (by omega)
  exact ⟨F 2, hc, hnb, hz, hd⟩

end SanityChecks

end Papers.arxiv_2608_10687
