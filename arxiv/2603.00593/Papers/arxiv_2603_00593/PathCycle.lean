module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: András London, "Edge partitions into
   induced-$2K_2$-free bipartite graphs", arXiv:2603.00593 (v1),
   https://arxiv.org/abs/2603.00593v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_00593.Bounds
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.Floor.Div

import PaperLib.Combinatorics.OrderedGraph.Basic
import PaperLib.Algebra.Order.FloorDiv
import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions

/-!
# Exact Ferrers Partition and Induced Matching Numbers for Paths and Cycles

Formalizes Sections 5--5.2 (`lem:path-max3`, `thm:path`, `thm:cycle`) of András London,
*Edge partitions into induced-$2K_2$-free bipartite graphs* (`arXiv:2603.00593v1`), strictly inside
`namespace Papers.arxiv_2603_00593` and strictly under standard Lean axioms.

## Main declarations

- **Cycle edge counts**: `cycleGraphEdgeEmb`, `edgeFinset_cycleGraph`, `card_edgeFinset_cycleGraph`.
- **Max-3 edge bound (`lem:path-max3`)**: `ncard_edgeSet_le_three_of_isChainGraph`,
  `card_edgeFinset_le_three_of_isChainGraph_maxDeg_two`,
  `not_cycleGraph_four_isContained_pathGraph`, `not_cycleGraph_four_isContained_cycleGraph`,
  `card_edgeSet_le_three_of_le_pathGraph`, `card_edgeSet_le_three_of_le_cycleGraph`.
- **Paths (`thm:path`)**: `inducedMatchingNumber_pathGraph`, `ferrersPartitionNum_pathGraph`,
  `inducedMatchingNumber_pathGraph_eq_ceil`, `inducedMatchingNumber_pathGraph_eq_ceilDiv`,
  `ferrersPartitionNum_pathGraph_eq_ceil`, `ferrersPartitionNum_pathGraph_eq_ceilDiv`,
  `ferrersPartitionNum_pathGraph_eq_inducedMatchingNumber`.
- **Cycles (`thm:cycle`)**: `cycleGraphFourIsoCompleteBipartite`, `isChainGraph_cycleGraph_four`,
  `ferrersPartitionNum_cycleGraph_four`, `inducedMatchingNumber_cycleGraph`,
  `inducedMatchingNumber_cycleGraph_eq_floor`, `ferrersPartitionNum_cycleGraph`,
  `ferrersPartitionNum_cycleGraph_eq_ceil`, `ferrersPartitionNum_cycleGraph_eq_ceilDiv`,
  `ferrersPartitionNum_even_cycleGraph`.
- **Non-vacuity witnesses**: `nonvacuity_pathGraph_five`, `nonvacuity_cycleGraph_eight`.

## Source correspondence

- `2K2free_LA_ars_revised_v2__1_.tex`:
  Section 5 (`lem:path-max3`), Section 5.1 (`thm:path`), and Section 5.2 (`thm:cycle`).

## Formalization notes

In `arXiv:2603.00593v1`, `lem:path-max3` (line 219) states that any Ferrers subgraph of a path or
cycle has at most `3` edges, and `thm:cycle` (line 253) states `fp(C_n) = ⌈n/3⌉` for all `n ≥ 4`.
At `n = 4`, `cycleGraph 4 ≃g K_{2,2}` is itself a Ferrers graph with `4` edges, giving
`fp(C_4) = 1` rather than `⌈4/3⌉ = 2`. Here `card_edgeSet_le_three_of_le_cycleGraph` carries the
sharp condition `n ≠ 4`, `ferrersPartitionNum_cycleGraph_four` records `fp(C_4) = 1`, and
`ferrersPartitionNum_cycleGraph` proves `fp(C_n) = ⌈n/3⌉` for `n ≥ 5`, while
`inducedMatchingNumber_cycleGraph` (`⌊n/3⌋`) and `ferrersPartitionNum_even_cycleGraph` hold as
stated for all `n ≥ 4` and `t ≥ 2`.
-/

@[expose] public section

namespace Papers.arxiv_2603_00593

open SimpleGraph

/-! ### 1. Cycle Adjacency Arithmetic and Edge Counts -/

section CycleEdgeCount

private lemma mod_succ_fin {n : ℕ} (u : Fin n) :
    (u.1 + 1) % n = if u.1 + 1 < n then u.1 + 1 else 0 := by
  split_ifs with h
  · exact Nat.mod_eq_of_lt h
  · have : u.1 + 1 = n := by omega
    rw [this, Nat.mod_self]

private lemma sub_val_eq_one_iff_mod {n : ℕ} (hn : 2 ≤ n) {u v : Fin n} :
    (v - u).val = 1 ↔ (u.1 + 1) % n = v.1 := by
  rw [mod_succ_fin]
  rcases Nat.lt_or_ge v.1 u.1 with hlt | hge
  · rw [Fin.coe_sub_iff_lt.mpr (Fin.lt_def.mpr hlt)]; split_ifs <;> omega
  · rw [Fin.sub_val_of_le (Fin.le_def.mpr hge)]; split_ifs <;> omega

private lemma cycleGraph_adj_iff_mod {n : ℕ} (hn : 2 ≤ n) {u v : Fin n} :
    (cycleGraph n).Adj u v ↔ (u.1 + 1) % n = v.1 ∨ (v.1 + 1) % n = u.1 := by
  rw [cycleGraph_adj', sub_val_eq_one_iff_mod hn, sub_val_eq_one_iff_mod hn, or_comm]

private lemma not_cycleGraph_adj_both_mod {n : ℕ} (hn : 3 ≤ n) {u v : Fin n} :
    ¬ ((u.1 + 1) % n = v.1 ∧ (v.1 + 1) % n = u.1) := by
  rw [mod_succ_fin u, mod_succ_fin v]; split_ifs <;> omega

/-- Explicit embedding of `Fin n` onto the edges of `cycleGraph n` for `3 ≤ n`, sending vertex `i`
to the edge `{i, (i + 1) mod n}`. -/
def cycleGraphEdgeEmb {n : ℕ} (hn : 3 ≤ n) : Fin n ↪ Sym2 (Fin n) where
  toFun i := s(i, ⟨(i.1 + 1) % n, Nat.mod_lt _ (by omega)⟩)
  inj' i j hij := by
    rw [Sym2.eq_iff] at hij
    rcases hij with ⟨h1, _⟩ | ⟨h1, h2⟩
    · exact h1
    · exact absurd ⟨congrArg Fin.val h2, (congrArg Fin.val h1).symm⟩
        (not_cycleGraph_adj_both_mod hn)

@[simp]
theorem cycleGraphEdgeEmb_apply {n : ℕ} (hn : 3 ≤ n) (i : Fin n) :
    cycleGraphEdgeEmb hn i = s(i, ⟨(i.1 + 1) % n, Nat.mod_lt _ (by omega)⟩) := rfl

/-- For `3 ≤ n`, the edge finset of `cycleGraph n` is the image of `Fin n` under
`cycleGraphEdgeEmb hn`. -/
theorem edgeFinset_cycleGraph {n : ℕ} (hn : 3 ≤ n) :
    (cycleGraph n).edgeFinset = Finset.univ.map (cycleGraphEdgeEmb hn) := by
  ext e
  induction e using Sym2.ind with
  | _ u v =>
    simp only [mem_edgeFinset, mem_edgeSet, cycleGraph_adj_iff_mod (by omega : 2 ≤ n),
      Finset.mem_map, Finset.mem_univ, true_and, cycleGraphEdgeEmb_apply, Sym2.eq_iff, Fin.ext_iff]
    exact ⟨fun h ↦ h.elim (fun h ↦ ⟨u, Or.inl ⟨rfl, h⟩⟩) (fun h ↦ ⟨v, Or.inr ⟨rfl, h⟩⟩),
      fun ⟨_, h⟩ ↦ h.elim (fun ⟨h1, h2⟩ ↦ Or.inl (h1 ▸ h2)) (fun ⟨h1, h2⟩ ↦ Or.inr (h1 ▸ h2))⟩

/-- For `3 ≤ n`, `cycleGraph n` has exactly `n` edges. -/
theorem card_edgeFinset_cycleGraph {n : ℕ} (hn : 3 ≤ n) :
    (cycleGraph n).edgeFinset.card = n := by
  rw [edgeFinset_cycleGraph hn, Finset.card_map, Finset.card_univ, Fintype.card_fin]

end CycleEdgeCount

/-! ### 2. Max-3 Edges for Chain Subgraphs (`lem:path-max3`) -/

section PathCycleMaxThree

variable {V : Type*}

private lemma cycleGraph_four_adj_iff (i j : Fin 4) :
    (cycleGraph 4).Adj i j ↔
      (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) ∨
      (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 2) ∨ (i = 3 ∧ j = 0) ∨ (i = 0 ∧ j = 3) := by
  fin_cases i <;> fin_cases j <;> decide

private def copyCycleGraphFour {H : SimpleGraph V} {u₁ u₂ w₁ w₂ : V}
    (hu : u₁ ≠ u₂) (hw : w₁ ≠ w₂)
    (h11 : H.Adj u₁ w₁) (h21 : H.Adj u₂ w₁) (h22 : H.Adj u₂ w₂) (h12 : H.Adj u₁ w₂)
    (hu₁w₁ : u₁ ≠ w₁) (hu₁w₂ : u₁ ≠ w₂) (hu₂w₁ : u₂ ≠ w₁) (hu₂w₂ : u₂ ≠ w₂) :
    Copy (cycleGraph 4) H where
  toHom :=
    { toFun | 0 => u₁ | 1 => w₁ | 2 => u₂ | 3 => w₂
      map_rel' := fun {i j} hij ↦ by
        rw [cycleGraph_four_adj_iff] at hij
        fin_cases i <;> fin_cases j <;>
          simp_all [h11.symm, h21.symm, h22.symm, h12.symm] }
  injective' := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;>
      simp_all [hu.symm, hw.symm, hu₁w₁.symm, hu₁w₂.symm, hu₂w₁.symm, hu₂w₂.symm]

/-- Every finite chain graph `H` of maximum degree at most `2` containing no copy of
`cycleGraph 4` has at most `3` edges (`H.edgeSet.ncard ≤ 3`). -/
theorem ncard_edgeSet_le_three_of_isChainGraph [Finite V] {H : SimpleGraph V}
    (hH : H.IsChainGraph) (hdeg : ∀ v, (H.neighborSet v).ncard ≤ 2)
    (hnoC4 : ¬ (cycleGraph 4 ⊑ H)) :
    H.edgeSet.ncard ≤ 3 := by
  classical
  have : Fintype V := Fintype.ofFinite V
  have hdeg_fin : ∀ v : V, H.degree v ≤ 2 := fun v ↦ by
    have hv := hdeg v
    rwa [← coe_neighborFinset, Set.ncard_coe_finset, card_neighborFinset_eq_degree] at hv
  rw [← coe_edgeFinset, Set.ncard_coe_finset]
  rcases H.edgeFinset.eq_empty_or_nonempty with hemp | ⟨e₀, he₀⟩
  · simp [hemp]
  obtain ⟨U, W, hnb⟩ := isChainGraph_iff_exists_isNestedBipartition.mp hH
  let Ufin : Finset V := Finset.univ.filter (· ∈ U)
  have hU_ne : Ufin.Nonempty := by
    induction e₀ using Sym2.ind with
    | _ a b =>
      rcases hnb.1.mem_of_adj (mem_edgeFinset.mp he₀) with ⟨ha, _⟩ | ⟨_, hb⟩
      · exact ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩⟩
      · exact ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩⟩
  obtain ⟨umax, humax_mem, humax_max⟩ := Finset.exists_max_image Ufin (fun u ↦ H.degree u) hU_ne
  have humax_U : umax ∈ U := (Finset.mem_filter.mp humax_mem).2
  let S : Finset V := H.neighborFinset umax
  have hS_card : S.card ≤ 2 := by rw [card_neighborFinset_eq_degree]; exact hdeg_fin umax
  have hS_sub_W : ∀ w ∈ S, w ∈ W := fun w hw ↦
    hnb.1.mem_of_mem_adj humax_U ((H.mem_neighborFinset umax w).mp hw)
  have hsub_S : ∀ u ∈ U, H.neighborFinset u ⊆ S := by
    intro u hu
    rcases hnb.2.2.1 hu humax_U with hle | hge
    · exact fun w hw ↦ (H.mem_neighborFinset umax w).mpr (hle ((H.mem_neighborFinset u w).mp hw))
    · have hsub : S ⊆ H.neighborFinset u := fun w hw ↦
        (H.mem_neighborFinset u w).mpr (hge ((H.mem_neighborFinset umax w).mp hw))
      have hcard_le : (H.neighborFinset u).card ≤ S.card := by
        simpa [S, card_neighborFinset_eq_degree] using
          humax_max u (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩)
      exact (Finset.eq_of_subset_of_card_le hsub hcard_le).symm.subset
  have hedge_sub : H.edgeFinset ⊆
      S.biUnion (fun w ↦ (H.neighborFinset w).image (fun u ↦ s(u, w))) := by
    intro e he
    induction e using Sym2.ind with
    | _ x y =>
      have hxy : H.Adj x y := mem_edgeFinset.mp he
      rcases hnb.1.mem_of_adj hxy with ⟨hxU, _⟩ | ⟨_, hyU⟩
      · exact Finset.mem_biUnion.mpr ⟨y, hsub_S x hxU ((H.mem_neighborFinset x y).mpr hxy),
          Finset.mem_image.mpr ⟨x, (H.mem_neighborFinset y x).mpr hxy.symm, rfl⟩⟩
      · exact Finset.mem_biUnion.mpr
          ⟨x, hsub_S y hyU ((H.mem_neighborFinset y x).mpr hxy.symm),
          Finset.mem_image.mpr ⟨y, (H.mem_neighborFinset x y).mpr hxy, Sym2.eq_swap⟩⟩
  have hsum_bound : H.edgeFinset.card ≤ ∑ w ∈ S, H.degree w := calc
    H.edgeFinset.card
      ≤ (S.biUnion (fun w ↦ (H.neighborFinset w).image (fun u ↦ s(u, w)))).card :=
        Finset.card_le_card hedge_sub
    _ ≤ ∑ w ∈ S, ((H.neighborFinset w).image (fun u ↦ s(u, w))).card := Finset.card_biUnion_le
    _ ≤ ∑ w ∈ S, (H.neighborFinset w).card := Finset.sum_le_sum fun _ _ ↦ Finset.card_image_le
    _ = ∑ w ∈ S, H.degree w := by simp_rw [card_neighborFinset_eq_degree]
  have hsum_le_mul : ∑ w ∈ S, H.degree w ≤ S.card * 2 :=
    (Finset.sum_le_sum fun w _ ↦ hdeg_fin w).trans_eq (by simp)
  by_contra hgt
  have hS2 : S.card = 2 := by omega
  obtain ⟨w₁, w₂, hw_ne, hSeq⟩ := Finset.card_eq_two.mp hS2
  have hw₁_W : w₁ ∈ W := hS_sub_W w₁ (by simp [hSeq])
  have hw₂_W : w₂ ∈ W := hS_sub_W w₂ (by simp [hSeq])
  have hsum_eq : ∑ w ∈ S, H.degree w = H.degree w₁ + H.degree w₂ := by
    rw [hSeq, Finset.sum_pair hw_ne]
  have hd1 : H.degree w₁ = 2 := by have := hdeg_fin w₁; have := hdeg_fin w₂; omega
  have hd2 : H.degree w₂ = 2 := by have := hdeg_fin w₁; have := hdeg_fin w₂; omega
  have hnb_eq : H.neighborFinset w₁ = H.neighborFinset w₂ := by
    rcases hnb.2.2.2 hw₁_W hw₂_W with h12 | h21
    · refine Finset.eq_of_subset_of_card_le
        (fun u hu ↦ (H.mem_neighborFinset w₂ u).mpr (h12 ((H.mem_neighborFinset w₁ u).mp hu))) ?_
      simp [card_neighborFinset_eq_degree, hd1, hd2]
    · refine (Finset.eq_of_subset_of_card_le
        (fun u hu ↦ (H.mem_neighborFinset w₁ u).mpr
          (h21 ((H.mem_neighborFinset w₂ u).mp hu))) ?_).symm
      simp [card_neighborFinset_eq_degree, hd1, hd2]
  obtain ⟨u₁, u₂, hu_ne, hu_eq⟩ := Finset.card_eq_two.mp
    (show (H.neighborFinset w₁).card = 2 by rw [card_neighborFinset_eq_degree, hd1])
  have h11 : H.Adj u₁ w₁ := ((H.mem_neighborFinset w₁ u₁).mp (by simp [hu_eq])).symm
  have h21 : H.Adj u₂ w₁ := ((H.mem_neighborFinset w₁ u₂).mp (by simp [hu_eq])).symm
  have h12 : H.Adj u₁ w₂ := ((H.mem_neighborFinset w₂ u₁).mp (by simp [← hnb_eq, hu_eq])).symm
  have h22 : H.Adj u₂ w₂ := ((H.mem_neighborFinset w₂ u₂).mp (by simp [← hnb_eq, hu_eq])).symm
  have hneUW : ∀ u ∈ U, ∀ w ∈ W, u ≠ w := fun u hu w hw heq ↦
    Set.disjoint_left.mp hnb.disjoint hu (heq ▸ hw)
  exact hnoC4 ⟨copyCycleGraphFour hu_ne hw_ne h11 h21 h22 h12
    (hneUW u₁ (hnb.1.mem_of_mem_adj' hw₁_W h11) w₁ hw₁_W)
    (hneUW u₁ (hnb.1.mem_of_mem_adj' hw₁_W h11) w₂ hw₂_W)
    (hneUW u₂ (hnb.1.mem_of_mem_adj' hw₁_W h21) w₁ hw₁_W)
    (hneUW u₂ (hnb.1.mem_of_mem_adj' hw₁_W h21) w₂ hw₂_W)⟩

/-- Every finite chain graph `H` with `∀ v, H.degree v ≤ 2` and no copy of `cycleGraph 4`
satisfies `H.edgeFinset.card ≤ 3`. -/
theorem card_edgeFinset_le_three_of_isChainGraph_maxDeg_two [Fintype V]
    {H : SimpleGraph V} [DecidableRel H.Adj] (hH : H.IsChainGraph)
    (hdeg : ∀ v, H.degree v ≤ 2) (hnoC4 : ¬ (cycleGraph 4 ⊑ H)) :
    H.edgeFinset.card ≤ 3 := by
  have hcard : H.edgeFinset.card = H.edgeSet.ncard := by
    rw [← coe_edgeFinset, Set.ncard_coe_finset]
  rw [hcard]
  refine ncard_edgeSet_le_three_of_isChainGraph hH (fun v ↦ ?_) hnoC4
  have hv := hdeg v
  rwa [← card_neighborFinset_eq_degree, ← Set.ncard_coe_finset, coe_neighborFinset] at hv

/-- No path graph `pathGraph n` contains a copy of `cycleGraph 4`. -/
theorem not_cycleGraph_four_isContained_pathGraph (n : ℕ) :
    ¬ (cycleGraph 4 ⊑ pathGraph n) := by
  rintro ⟨f⟩
  obtain ⟨i, -, himax⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin 4))
    (fun k ↦ (f k).1) Finset.univ_nonempty
  have hadj₁ : (pathGraph n).Adj (f i) (f (i - 1)) :=
    f.toHom.map_rel (by fin_cases i <;> decide)
  have hadj₂ : (pathGraph n).Adj (f i) (f (i + 1)) :=
    f.toHom.map_rel (by fin_cases i <;> decide)
  have hne : i - 1 ≠ i + 1 := by fin_cases i <;> decide
  have hle₁ : (f (i - 1)).1 ≤ (f i).1 := himax (i - 1) (Finset.mem_univ _)
  have hle₂ : (f (i + 1)).1 ≤ (f i).1 := himax (i + 1) (Finset.mem_univ _)
  rw [pathGraph_adj] at hadj₁ hadj₂
  have heq : f (i - 1) = f (i + 1) := Fin.ext (by omega)
  exact hne (f.injective heq)

/-- For `n ≠ 4`, `cycleGraph n` contains no copy of `cycleGraph 4`. -/
theorem not_cycleGraph_four_isContained_cycleGraph {n : ℕ} (hn : n ≠ 4) :
    ¬ (cycleGraph 4 ⊑ cycleGraph n) := by
  rintro ⟨f⟩
  rcases Nat.lt_or_ge n 4 with hlt | hge
  · have hcard : Fintype.card (Fin 4) ≤ Fintype.card (Fin n) :=
      Fintype.card_le_of_injective f f.injective
    simp only [Fintype.card_fin] at hcard; omega
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 5 := ⟨n - 5, by omega⟩
    have hnb : ∀ {x y : Fin (m + 5)}, (cycleGraph (m + 5)).Adj x y → y = x - 1 ∨ y = x + 1 := by
      intro x y hxy
      have hmem : y ∈ (cycleGraph (m + 5)).neighborSet x := hxy
      rw [cycleGraph_neighborSet] at hmem; simpa using hmem
    have hne13 : f 1 ≠ f 3 := f.injective.ne (by decide)
    have hne20 : f 2 ≠ f 0 := f.injective.ne (by decide)
    have h1 := hnb (f.toHom.map_rel (by decide : (cycleGraph 4).Adj 0 1))
    have h3 := hnb (f.toHom.map_rel (by decide : (cycleGraph 4).Adj 0 3))
    have h2_1 := hnb (f.toHom.map_rel (by decide : (cycleGraph 4).Adj 1 2))
    have h2_3 := hnb (f.toHom.map_rel (by decide : (cycleGraph 4).Adj 3 2))
    have hcontra (heq : f 0 + 1 + 1 = f 0 - 1 - 1) : False := by
      have h0 : (1 + 1 + 1 + 1 : Fin (m + 5)) = 0 := calc
        (1 + 1 + 1 + 1 : Fin (m + 5)) = (f 0 + 1 + 1) - (f 0 - 1 - 1) := by abel
        _ = 0 := sub_eq_zero.mpr heq
      have hv : (1 + 1 + 1 + 1 : Fin (m + 5)).val = 0 := congrArg Fin.val h0
      have hv4 : (1 + 1 + 1 + 1 : Fin (m + 5)).val = 4 := by simp [Fin.val_add]
      omega
    rcases h1 with h1 | h1 <;> rcases h3 with h3 | h3
    · exact hne13 (h1.trans h3.symm)
    · rw [h1] at h2_1; rw [h3] at h2_3
      exact hcontra ((h2_3.resolve_left (by simpa using hne20)).symm.trans
        (h2_1.resolve_right (by simpa using hne20)))
    · rw [h1] at h2_1; rw [h3] at h2_3
      exact hcontra ((h2_1.resolve_left (by simpa using hne20)).symm.trans
        (h2_3.resolve_right (by simpa using hne20)))
    · exact hne13 (h1.trans h3.symm)

/-- Any Ferrers (chain) spanning subgraph `H ≤ pathGraph n` has at most `3` edges
(for all `n : ℕ`). -/
theorem card_edgeSet_le_three_of_le_pathGraph {n : ℕ} {H : SimpleGraph (Fin n)}
    (hle : H ≤ pathGraph n) (hH : H.IsChainGraph) :
    H.edgeSet.ncard ≤ 3 := by
  refine ncard_edgeSet_le_three_of_isChainGraph hH (fun v ↦ ?_) fun ⟨f⟩ ↦
    not_cycleGraph_four_isContained_pathGraph n ⟨(Copy.ofLE H (pathGraph n) hle).comp f⟩
  have hsub : H.neighborSet v ⊆ (pathGraph n).neighborSet v := fun _ hw ↦ hle hw
  calc (H.neighborSet v).ncard
      ≤ ((pathGraph n).neighborSet v).ncard := Set.ncard_le_ncard hsub (Set.toFinite _)
    _ = (pathGraph n).degree v := by
        rw [← card_neighborFinset_eq_degree, ← Set.ncard_coe_finset, coe_neighborFinset]
    _ = (pathGraph n).leftDegree v + (pathGraph n).rightDegree v :=
        ((pathGraph n).leftDegree_add_rightDegree v).symm
    _ ≤ 2 := by rw [leftDegree_pathGraph, rightDegree_pathGraph]; split_ifs <;> omega

/-- Any Ferrers (chain) spanning subgraph `H ≤ cycleGraph n` has at most `3` edges whenever
`n ≠ 4`. -/
theorem card_edgeSet_le_three_of_le_cycleGraph {n : ℕ} (hn : n ≠ 4) {H : SimpleGraph (Fin n)}
    (hle : H ≤ cycleGraph n) (hH : H.IsChainGraph) :
    H.edgeSet.ncard ≤ 3 := by
  refine ncard_edgeSet_le_three_of_isChainGraph hH (fun v ↦ ?_) fun ⟨f⟩ ↦
    not_cycleGraph_four_isContained_cycleGraph hn ⟨(Copy.ofLE H (cycleGraph n) hle).comp f⟩
  have hsub : H.neighborSet v ⊆ (cycleGraph n).neighborSet v := fun _ hw ↦ hle hw
  calc (H.neighborSet v).ncard
      ≤ ((cycleGraph n).neighborSet v).ncard := Set.ncard_le_ncard hsub (Set.toFinite _)
    _ = (cycleGraph n).degree v := by
        rw [← card_neighborFinset_eq_degree, ← Set.ncard_coe_finset, coe_neighborFinset]
    _ ≤ 2 := by
        match n with
        | 0 => exact v.elim0
        | 1 => simp [cycleGraph_one_eq_bot]
        | m + 2 => rw [cycleGraph_degree_two_le]; exact Finset.card_le_two

private lemma ceil_div_three_le_ferrersPartitionNum_of_le_three [Finite V] (G : SimpleGraph V)
    (hmax : ∀ H ≤ G, H.IsChainGraph → H.edgeSet.ncard ≤ 3) :
    (G.edgeSet.ncard + 2) / 3 ≤ ferrersPartitionNum G := by
  classical
  have : Fintype V := Fintype.ofFinite V
  rw [le_ferrersPartitionNum_iff]
  rintro k ⟨_, H, hle, hchain, -, hsup⟩
  have hcov : G.edgeFinset ⊆ Finset.univ.biUnion (fun i : Fin k ↦ (H i).edgeFinset) := by
    intro e he
    induction e using Sym2.ind with
    | _ u v =>
      obtain ⟨i, hi⟩ := iSup_adj.mp (hsup.symm ▸ mem_edgeFinset.mp he)
      exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, mem_edgeFinset.mpr hi⟩
  have hcard : G.edgeSet.ncard ≤ 3 * k := calc
    G.edgeSet.ncard
      = G.edgeFinset.card := by rw [← coe_edgeFinset, Set.ncard_coe_finset]
    _ ≤ (Finset.univ.biUnion (fun i : Fin k ↦ (H i).edgeFinset)).card := Finset.card_le_card hcov
    _ ≤ ∑ i : Fin k, (H i).edgeFinset.card := Finset.card_biUnion_le
    _ ≤ ∑ _i : Fin k, 3 := Finset.sum_le_sum fun i _ ↦ by
        have := hmax (H i) (hle i) (hchain i)
        rwa [← coe_edgeFinset, Set.ncard_coe_finset] at this
    _ = 3 * k := by simp [Nat.mul_comm]
  omega

private lemma isChainGraph_of_edges_subset_pathFour {B : SimpleGraph V}
    {a b c d : V} (hba : b ≠ a) (hbc : b ≠ c) (hda : d ≠ a) (hdc : d ≠ c)
    (hsub : ∀ x y, B.Adj x y → s(x, y) = s(a, b) ∨ s(x, y) = s(b, c) ∨ s(x, y) = s(c, d))
    (hconn : B.Adj c d → B.Adj b c) :
    B.IsChainGraph := by
  let U : Set V := {a, c}; let W : Set V := Uᶜ
  have hbW : b ∈ W := by simp [W, U, hba, hbc]
  have hdW : d ∈ W := by simp [W, U, hda, hdc]
  have haU : a ∈ U := by simp [U]
  have hcU : c ∈ U := by simp [U]
  have hbip : B.IsBipartiteWith U W :=
    { disjoint := disjoint_compl_right
      mem_of_adj := fun {x y} hxy ↦ by
        rcases hsub x y hxy with h | h | h <;> rw [Sym2.eq_iff] at h <;>
          rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        exacts [Or.inl ⟨haU, hbW⟩, Or.inr ⟨hbW, haU⟩, Or.inr ⟨hbW, hcU⟩, Or.inl ⟨hcU, hbW⟩,
          Or.inl ⟨hcU, hdW⟩, Or.inr ⟨hdW, hcU⟩] }
  rw [isChainGraph_iff_nested_left_of_isBipartiteWith hbip (Set.union_compl_self U)]
  have hcmp : B.neighborSet a ⊆ B.neighborSet c ∨ B.neighborSet c ⊆ B.neighborSet a := by
    by_cases hac : a = c
    · left; rw [hac]
    · by_cases hbc_adj : B.Adj b c
      · left; intro y hy
        rcases hsub a y hy with h | h | h <;> rw [Sym2.eq_iff] at h <;>
          rcases h with ⟨h1, h2⟩ | ⟨h1, _⟩
        exacts [h2 ▸ hbc_adj.symm, absurd h1.symm hba, absurd h1.symm hba, absurd h1 hac,
          absurd h1 hac, absurd h1.symm hda]
      · right; intro y hy; exfalso
        rcases hsub c y hy with h | h | h <;> rw [Sym2.eq_iff] at h <;>
          rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
        exacts [absurd h1.symm hac, absurd h1.symm hbc, absurd h1.symm hbc,
          hbc_adj (h2 ▸ hy.symm), hbc_adj (hconn (h2 ▸ hy)), absurd h1.symm hdc]
  intro u₁ hu₁ u₂ hu₂
  rcases hu₁ with rfl | rfl <;> rcases hu₂ with rfl | rfl
  exacts [Or.inl Set.Subset.rfl, hcmp, hcmp.symm, Or.inl Set.Subset.rfl]

end PathCycleMaxThree

/-! ### 3. Paths (`thm:path`) -/

section Paths

private lemma le_inducedMatchingNumber_pathGraph (n : ℕ) :
    (n + 1) / 3 ≤ (pathGraph n).inducedMatchingNumber := by
  let k := (n + 1) / 3
  let emb : Fin k ↪ Sym2 (Fin n) :=
    { toFun := fun j ↦ s(⟨3 * j.1, by omega⟩, ⟨3 * j.1 + 1, by omega⟩)
      inj' := fun i j hij ↦ by
        rw [Sym2.eq_iff] at hij
        rcases hij with ⟨h1, _⟩ | ⟨h1, h2⟩
        · exact Fin.ext (by have := congrArg Fin.val h1; dsimp at this; omega)
        · have := congrArg Fin.val h1; have := congrArg Fin.val h2; dsimp at *; omega }
  let M : Finset (Sym2 (Fin n)) := Finset.univ.map emb
  have hM : (pathGraph n).IsInducedMatching (M : Set (Sym2 (Fin n))) := by
    rw [isInducedMatching_iff]
    refine ⟨fun e he ↦ ?_, fun e₁ he₁ e₂ he₂ hne u hu v hv ↦ ?_⟩
    · obtain ⟨j, -, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp he)
      exact pathGraph_adj.mpr (Or.inl rfl)
    · obtain ⟨i, -, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp he₁)
      obtain ⟨j, -, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp he₂)
      have hij : i.1 ≠ j.1 := Fin.val_ne_of_ne fun h ↦ hne (congrArg emb h)
      have hu' : u.1 = 3 * i.1 ∨ u.1 = 3 * i.1 + 1 := by
        rcases Sym2.mem_iff.mp hu with rfl | rfl <;> simp
      have hv' : v.1 = 3 * j.1 ∨ v.1 = 3 * j.1 + 1 := by
        rcases Sym2.mem_iff.mp hv with rfl | rfl <;> simp
      refine ⟨fun heq ↦ by have := congrArg Fin.val heq; omega, ?_⟩
      rw [pathGraph_adj]; omega
  simpa [M, k] using hM.card_le_inducedMatchingNumber

private lemma ferrersPartitionNum_pathGraph_le {n : ℕ} (hn : 2 ≤ n) :
    ferrersPartitionNum (pathGraph n) ≤ (n + 1) / 3 := by
  let k := (n + 1) / 3
  let H : Fin k → SimpleGraph (Fin n) := fun i ↦
    { Adj := fun u v ↦ (pathGraph n).Adj u v ∧ min u.1 v.1 / 3 = i.1
      symm := ⟨fun _ _ ⟨hadj, hdiv⟩ ↦ ⟨hadj.symm, by rwa [min_comm]⟩⟩
      loopless := ⟨fun _ ⟨hadj, _⟩ ↦ (pathGraph n).loopless.irrefl _ hadj⟩ }
  rw [ferrersPartitionNum_le_iff]
  refine hasFerrersPartition_of_edgePartition (by omega : 1 ≤ k) H (fun _ _ _ h ↦ h.1)
    (fun i ↦ ?_) (fun _ _ hij _ _ ⟨h1, h2⟩ ↦ hij (Fin.ext (h1.2.symm.trans h2.2))) ?_
  · let U : Set (Fin n) := {u | u.1 % 2 = 0}; let W : Set (Fin n) := {u | u.1 % 2 = 1}
    have hbip : (H i).IsBipartiteWith U W :=
      { disjoint := Set.disjoint_left.mpr fun u hu0 hu1 ↦ by
          change u.1 % 2 = 0 at hu0; change u.1 % 2 = 1 at hu1; omega
        mem_of_adj := fun {u v} huv ↦ by
          have := pathGraph_adj.mp huv.1
          change (u.1 % 2 = 0 ∧ v.1 % 2 = 1) ∨ (u.1 % 2 = 1 ∧ v.1 % 2 = 0); omega }
    have huniv : U ∪ W = Set.univ := Set.eq_univ_iff_forall.mpr fun u ↦ by
      change u.1 % 2 = 0 ∨ u.1 % 2 = 1; omega
    rw [isChainGraph_iff_nested_left_of_isBipartiteWith hbip huniv]
    intro u₁ hu₁ u₂ hu₂
    change u₁.1 % 2 = 0 at hu₁; change u₂.1 % 2 = 0 at hu₂
    by_cases heq : u₁.1 = u₂.1
    · left; rw [Fin.ext heq]
    wlog hlt : u₁.1 < u₂.1 generalizing u₁ u₂
    · exact (this hu₂ hu₁ (Ne.symm heq) (by omega)).symm
    by_cases h1 : (H i).neighborSet u₁ = ∅
    · left; rw [h1]; exact Set.empty_subset _
    by_cases h2 : (H i).neighborSet u₂ = ∅
    · right; rw [h2]; exact Set.empty_subset _
    obtain ⟨w₁, hw₁⟩ := Set.nonempty_iff_ne_empty.mpr h1
    obtain ⟨w₂, hw₂⟩ := Set.nonempty_iff_ne_empty.mpr h2
    have h1_adj := pathGraph_adj.mp hw₁.1; have h2_adj := pathGraph_adj.mp hw₂.1
    have h1_div : min u₁.1 w₁.1 / 3 = i.1 := hw₁.2
    have h2_div : min u₂.1 w₂.1 / 3 = i.1 := hw₂.2
    rcases Nat.mod_two_eq_zero_or_one (3 * i.1) with hpar | hpar
    · left; intro w hw
      have := pathGraph_adj.mp hw.1; have : min u₁.1 w.1 / 3 = i.1 := hw.2
      refine ⟨pathGraph_adj.mpr ?_, ?_⟩ <;> omega
    · right; intro w hw
      have := pathGraph_adj.mp hw.1; have : min u₂.1 w.1 / 3 = i.1 := hw.2
      refine ⟨pathGraph_adj.mpr ?_, ?_⟩ <;> omega
  · intro u v huv; have := pathGraph_adj.mp huv; exact ⟨⟨min u.1 v.1 / 3, by omega⟩, huv, rfl⟩

/-- Induced matching number of paths: for every `n : ℕ`,
`(pathGraph n).inducedMatchingNumber = (n + 1) / 3`. -/
theorem inducedMatchingNumber_pathGraph (n : ℕ) :
    (pathGraph n).inducedMatchingNumber = (n + 1) / 3 := by
  rcases Nat.lt_or_ge n 2 with hlt | hn
  · have hbot : pathGraph n = ⊥ := by
      ext u v; simp only [pathGraph_adj, bot_adj, iff_false]
      have := u.isLt; have := v.isLt; omega
    rw [hbot, inducedMatchingNumber_bot]; omega
  · exact le_antisymm
      ((inducedMatchingNumber_le_ferrersPartitionNum (pathGraph n)).trans
        (ferrersPartitionNum_pathGraph_le hn))
      (le_inducedMatchingNumber_pathGraph n)

/-- Ferrers partition number of paths: for `2 ≤ n`,
`ferrersPartitionNum (pathGraph n) = (n + 1) / 3`. -/
theorem ferrersPartitionNum_pathGraph {n : ℕ} (hn : 2 ≤ n) :
    ferrersPartitionNum (pathGraph n) = (n + 1) / 3 := by
  refine le_antisymm (ferrersPartitionNum_pathGraph_le hn) ?_
  have hge := ceil_div_three_le_ferrersPartitionNum_of_le_three (pathGraph n)
    (fun _ hle hch ↦ card_edgeSet_le_three_of_le_pathGraph hle hch)
  have hcard : (pathGraph n).edgeSet.ncard = n - 1 := by
    rw [← coe_edgeFinset, Set.ncard_coe_finset, card_edgeFinset_pathGraph]
  rw [hcard, show (n - 1 + 2) / 3 = (n + 1) / 3 by omega] at hge
  exact hge

/-- Ceiling-division form of `inducedMatchingNumber_pathGraph` (`⌈(n - 1) / 3⌉` over `ℝ`). -/
theorem inducedMatchingNumber_pathGraph_eq_ceil {n : ℕ} (hn : 2 ≤ n) :
    (pathGraph n).inducedMatchingNumber = Nat.ceil (((n - 1 : ℕ) : ℝ) / 3) := by
  rw [inducedMatchingNumber_pathGraph, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num,
    Nat.ceil_div_eq_add_sub_one_div, show n - 1 + 3 - 1 = n + 1 by omega]

/-- Natural ceiling-division (`⌈/⌉`) form of `inducedMatchingNumber_pathGraph`. -/
theorem inducedMatchingNumber_pathGraph_eq_ceilDiv {n : ℕ} (hn : 2 ≤ n) :
    (pathGraph n).inducedMatchingNumber = (n - 1) ⌈/⌉ 3 := by
  rw [inducedMatchingNumber_pathGraph, Nat.ceilDiv_eq_add_pred_div,
    show n - 1 + 3 - 1 = n + 1 by omega]

/-- Ceiling-division form of `ferrersPartitionNum_pathGraph` (`⌈(n - 1) / 3⌉` over `ℝ`). -/
theorem ferrersPartitionNum_pathGraph_eq_ceil {n : ℕ} (hn : 2 ≤ n) :
    ferrersPartitionNum (pathGraph n) = Nat.ceil (((n - 1 : ℕ) : ℝ) / 3) := by
  rw [ferrersPartitionNum_pathGraph hn, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num,
    Nat.ceil_div_eq_add_sub_one_div, show n - 1 + 3 - 1 = n + 1 by omega]

/-- Natural ceiling-division (`⌈/⌉`) form of `ferrersPartitionNum_pathGraph`. -/
theorem ferrersPartitionNum_pathGraph_eq_ceilDiv {n : ℕ} (hn : 2 ≤ n) :
    ferrersPartitionNum (pathGraph n) = (n - 1) ⌈/⌉ 3 := by
  rw [ferrersPartitionNum_pathGraph hn, Nat.ceilDiv_eq_add_pred_div,
    show n - 1 + 3 - 1 = n + 1 by omega]

/-- Equality of Ferrers partition number and induced matching number on paths: for all `n ≥ 2`,
`ferrersPartitionNum (pathGraph n) = (pathGraph n).inducedMatchingNumber`. -/
theorem ferrersPartitionNum_pathGraph_eq_inducedMatchingNumber {n : ℕ} (hn : 2 ≤ n) :
    ferrersPartitionNum (pathGraph n) = (pathGraph n).inducedMatchingNumber := by
  rw [ferrersPartitionNum_pathGraph hn, inducedMatchingNumber_pathGraph]

end Paths

/-! ### 4. Cycles (`thm:cycle`) -/

section Cycles

/-- Explicit graph isomorphism `cycleGraph 4 ≃g completeBipartiteGraph (Fin 2) (Fin 2)`. -/
def cycleGraphFourIsoCompleteBipartite :
    cycleGraph 4 ≃g completeBipartiteGraph (Fin 2) (Fin 2) where
  toFun | 0 => .inl 0 | 1 => .inr 0 | 2 => .inl 1 | 3 => .inr 1
  invFun | .inl 0 => 0 | .inr 0 => 1 | .inl 1 => 2 | .inr 1 => 3
  left_inv i := by fin_cases i <;> rfl
  right_inv x := by rcases x with i | i <;> fin_cases i <;> rfl
  map_rel_iff' {i j} := by
    fin_cases i <;> fin_cases j <;>
      dsimp only [Equiv.coe_fn_mk] <;>
      rw [completeBipartiteGraph_adj, cycleGraph_adj] <;>
      decide

/-- `cycleGraph 4` is a chain (Ferrers) graph, being isomorphic to `K_{2,2}`. -/
theorem isChainGraph_cycleGraph_four : (cycleGraph 4).IsChainGraph :=
  cycleGraphFourIsoCompleteBipartite.isChainGraph_iff.mpr
    (isChainGraph_completeBipartiteGraph (Fin 2) (Fin 2))

/-- Exact Ferrers partition number of `C_4`: `ferrersPartitionNum (cycleGraph 4) = 1`. -/
theorem ferrersPartitionNum_cycleGraph_four :
    ferrersPartitionNum (cycleGraph 4) = 1 :=
  ferrersPartitionNum_eq_one_iff.mpr isChainGraph_cycleGraph_four

private def cycleGraphRotateIso {m : ℕ} (r : Fin (m + 2)) :
    cycleGraph (m + 2) ≃g cycleGraph (m + 2) where
  toEquiv := Equiv.subRight r
  map_rel_iff' := by simp [cycleGraph_adj, sub_sub_sub_cancel_right]

private def pathEmbedCycle (m : ℕ) : pathGraph m ↪g cycleGraph (m + 4) where
  toFun x := ⟨x.1 + 3, by omega⟩
  inj' x y h := Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)
  map_rel_iff' {x y} := by
    change (cycleGraph (m + 4)).Adj ⟨x.1 + 3, by omega⟩ ⟨y.1 + 3, by omega⟩ ↔ (pathGraph m).Adj x y
    rw [cycleGraph_adj_iff_mod (by omega : 2 ≤ m + 4), pathGraph_adj]
    dsimp only
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    omega

private lemma le_inducedMatchingNumber_cycleGraph {n : ℕ} (hn : 4 ≤ n) :
    n / 3 ≤ (cycleGraph n).inducedMatchingNumber := by
  let k := n / 3
  let emb : Fin k ↪ Sym2 (Fin n) :=
    { toFun := fun j ↦ s(⟨3 * j.1, by omega⟩, ⟨3 * j.1 + 1, by omega⟩)
      inj' := fun i j hij ↦ by
        rw [Sym2.eq_iff] at hij
        rcases hij with ⟨h1, _⟩ | ⟨h1, h2⟩
        · exact Fin.ext (by have := congrArg Fin.val h1; dsimp at this; omega)
        · have := congrArg Fin.val h1; have := congrArg Fin.val h2; dsimp at *; omega }
  let M : Finset (Sym2 (Fin n)) := Finset.univ.map emb
  have hM : (cycleGraph n).IsInducedMatching (M : Set (Sym2 (Fin n))) := by
    rw [isInducedMatching_iff]
    refine ⟨fun e he ↦ ?_, fun e₁ he₁ e₂ he₂ hne u hu v hv ↦ ?_⟩
    · obtain ⟨j, -, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp he)
      change (cycleGraph n).Adj ⟨3 * j.1, by omega⟩ ⟨3 * j.1 + 1, by omega⟩
      rw [cycleGraph_adj_iff_mod (by omega : 2 ≤ n)]
      left; dsimp only; exact Nat.mod_eq_of_lt (by omega)
    · obtain ⟨i, -, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp he₁)
      obtain ⟨j, -, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp he₂)
      have hij : i.1 ≠ j.1 := Fin.val_ne_of_ne fun h ↦ hne (congrArg emb h)
      have hu' : u.1 = 3 * i.1 ∨ u.1 = 3 * i.1 + 1 := by
        rcases Sym2.mem_iff.mp hu with rfl | rfl <;> simp
      have hv' : v.1 = 3 * j.1 ∨ v.1 = 3 * j.1 + 1 := by
        rcases Sym2.mem_iff.mp hv with rfl | rfl <;> simp
      refine ⟨fun heq ↦ by have := congrArg Fin.val heq; omega, ?_⟩
      rw [cycleGraph_adj_iff_mod (by omega : 2 ≤ n),
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      omega
  simpa [M, k] using hM.card_le_inducedMatchingNumber

private lemma inducedMatchingNumber_cycleGraph_le {n : ℕ} (hn : 4 ≤ n) :
    (cycleGraph n).inducedMatchingNumber ≤ n / 3 := by
  classical
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 4 := ⟨n - 4, by omega⟩
  rw [inducedMatchingNumber_le_iff_finset]
  intro M hM
  rcases M.eq_empty_or_nonempty with rfl | ⟨e₀, he₀⟩
  · simp
  obtain ⟨r, hr_eq⟩ : ∃ r : Fin (m + 4), e₀ = s(r, r + 1) := by
    induction e₀ using Sym2.ind with
    | _ a b =>
      have hab : (cycleGraph (m + 4)).Adj a b := hM.subset_edgeSet he₀
      rcases (cycleGraph_adj_iff_mod (by omega : 2 ≤ m + 4)).mp hab with h | h
      · exact ⟨a, by congr 1; exact Fin.ext (by simp [Fin.val_add, h])⟩
      · exact ⟨b, by rw [Sym2.eq_swap]; congr 1; exact Fin.ext (by simp [Fin.val_add, h])⟩
  let rot := cycleGraphRotateIso (m := m + 2) r
  let M' : Finset (Sym2 (Fin (m + 4))) := M.image (Sym2.map rot)
  have hM'_card : M'.card = M.card :=
    Finset.card_image_of_injective M (Sym2.map.injective rot.injective)
  have hM' : (cycleGraph (m + 4)).IsInducedMatching (M' : Set (Sym2 (Fin (m + 4)))) := by
    rw [Finset.coe_image]; exact hM.of_iso rot
  have h01_mem : s((0 : Fin (m + 4)), (1 : Fin (m + 4))) ∈ M' := by
    refine Finset.mem_image.mpr ⟨e₀, he₀, ?_⟩
    rw [hr_eq]; change s(rot r, rot (r + 1)) = s(0, 1); simp [rot, cycleGraphRotateIso]
  let M'' : Finset (Sym2 (Fin (m + 4))) := M'.erase s(0, 1)
  have hM''_card : M''.card + 1 = M.card := by
    rw [← hM'_card]; exact Finset.card_erase_add_one h01_mem
  have hverts : ∀ e ∈ M'', ∀ v ∈ e, 3 ≤ v.1 ∧ v.1 < m + 3 := by
    intro e he v hv
    have h0 := hM'.2 (Finset.mem_of_mem_erase he) h01_mem (Finset.ne_of_mem_erase he) hv
      (Sym2.mem_mk_left 0 1)
    have h1 := hM'.2 (Finset.mem_of_mem_erase he) h01_mem (Finset.ne_of_mem_erase he) hv
      (Sym2.mem_mk_right 0 1)
    have hne0 : v.1 ≠ 0 := fun h ↦ h0.1 (Fin.ext h)
    have hne1 : v.1 ≠ 1 := fun h ↦ h1.1 (Fin.ext h)
    have hne2 : v.1 ≠ 2 := fun h ↦ h1.2 ((cycleGraph_adj_iff_mod (by omega : 2 ≤ m + 4)).mpr
      (Or.inr (by simp [h, Nat.mod_eq_of_lt (by omega : 2 < m + 4)])))
    have hnelast : v.1 ≠ m + 3 := fun h ↦ h0.2 ((cycleGraph_adj_iff_mod (by omega : 2 ≤ m + 4)).mpr
      (Or.inl (by simp [h])))
    omega
  rcases m with _ | m
  · have hemp : M'' = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun e he ↦ by
      induction e using Sym2.ind with
      | _ u v => have := hverts s(u, v) he u (Sym2.mem_mk_left u v); omega
    rw [hemp, Finset.card_empty] at hM''_card; omega
  · let proj : Fin (m + 5) → Fin (m + 1) := fun v ↦
      if h : 3 ≤ v.1 ∧ v.1 < m + 4 then ⟨v.1 - 3, by omega⟩ else ⟨0, by omega⟩
    let emb := pathEmbedCycle (m + 1)
    have hemb_proj : ∀ e ∈ M'', ∀ v ∈ e, emb (proj v) = v := fun e he v hv ↦ by
      have hv_rng := hverts e he v hv
      refine Fin.ext ?_
      simp only [emb, pathEmbedCycle, proj, hv_rng, and_self, ↓reduceDIte]
      change v.1 - 3 + 3 = v.1; omega
    have hemb_map : ∀ e ∈ M'', Sym2.map emb (Sym2.map proj e) = e := fun e he ↦ by
      induction e using Sym2.ind with
      | _ u v =>
        change s(emb (proj u), emb (proj v)) = s(u, v)
        rw [hemb_proj s(u, v) he u (Sym2.mem_mk_left u v),
          hemb_proj s(u, v) he v (Sym2.mem_mk_right u v)]
    let Mpath : Finset (Sym2 (Fin (m + 1))) := M''.image (Sym2.map proj)
    have hMpath_card : Mpath.card = M''.card :=
      Finset.card_image_of_injOn fun e₁ he₁ e₂ he₂ heq ↦ by
        rw [← hemb_map e₁ he₁, ← hemb_map e₂ he₂, heq]
    have hM''_sub : (cycleGraph (m + 5)).IsInducedMatching (M'' : Set (Sym2 (Fin (m + 5)))) :=
      hM'.mono_subset (Finset.coe_subset.mpr (Finset.erase_subset s(0, 1) M'))
    have hMpath : (pathGraph (m + 1)).IsInducedMatching (Mpath : Set (Sym2 (Fin (m + 1)))) := by
      rw [isInducedMatching_iff]
      refine ⟨fun e he ↦ ?_, fun e₁ he₁ e₂ he₂ hne x hx y hy ↦ ?_⟩
      · obtain ⟨e', he', rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp he)
        induction e' using Sym2.ind with
        | _ u v =>
          have huv : (cycleGraph (m + 5)).Adj u v :=
            hM'.subset_edgeSet (Finset.mem_of_mem_erase he')
          change (pathGraph (m + 1)).Adj (proj u) (proj v)
          rw [← emb.map_adj_iff, hemb_proj s(u, v) he' u (Sym2.mem_mk_left u v),
            hemb_proj s(u, v) he' v (Sym2.mem_mk_right u v)]
          exact huv
      · obtain ⟨e₁', he₁', rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp he₁)
        obtain ⟨e₂', he₂', rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp he₂)
        have hne' : e₁' ≠ e₂' := fun h ↦ hne (congrArg (Sym2.map proj) h)
        obtain ⟨u, hu, rfl⟩ := Sym2.mem_map.mp hx
        obtain ⟨v, hv, rfl⟩ := Sym2.mem_map.mp hy
        have hu_eq : emb (proj u) = u := hemb_proj e₁' he₁' u hu
        have hv_eq : emb (proj v) = v := hemb_proj e₂' he₂' v hv
        obtain ⟨huv_ne, huv_nadj⟩ := hM''_sub.2 he₁' he₂' hne' hu hv
        refine ⟨fun heq ↦ huv_ne (by rw [← hu_eq, ← hv_eq, heq]), fun hadj ↦ ?_⟩
        exact huv_nadj (by rw [← hu_eq, ← hv_eq]; exact emb.map_adj_iff.mpr hadj)
    have hle_path : M''.card ≤ (m + 1 + 1) / 3 := by
      rw [← hMpath_card, ← inducedMatchingNumber_pathGraph (m + 1)]
      exact hMpath.card_le_inducedMatchingNumber
    omega

/-- Induced matching number of cycles: for `4 ≤ n`,
`(cycleGraph n).inducedMatchingNumber = n / 3`. -/
theorem inducedMatchingNumber_cycleGraph {n : ℕ} (hn : 4 ≤ n) :
    (cycleGraph n).inducedMatchingNumber = n / 3 :=
  le_antisymm (inducedMatchingNumber_cycleGraph_le hn) (le_inducedMatchingNumber_cycleGraph hn)

/-- Floor-division form of `inducedMatchingNumber_cycleGraph` (`⌊n / 3⌋` over `ℝ`). -/
theorem inducedMatchingNumber_cycleGraph_eq_floor {n : ℕ} (hn : 4 ≤ n) :
    (cycleGraph n).inducedMatchingNumber = Nat.floor ((n : ℝ) / 3) := by
  rw [inducedMatchingNumber_cycleGraph hn, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num,
    Nat.floor_div_eq_div]

private lemma ferrersPartitionNum_cycleGraph_le {n : ℕ} (hn : 4 ≤ n) :
    ferrersPartitionNum (cycleGraph n) ≤ (n + 2) / 3 := by
  let k := (n + 2) / 3
  let H : Fin k → SimpleGraph (Fin n) := fun i ↦
    { Adj := fun u v ↦
        ((u.1 + 1) % n = v.1 ∧ u.1 / 3 = i.1) ∨ ((v.1 + 1) % n = u.1 ∧ v.1 / 3 = i.1)
      symm := ⟨fun _ _ h ↦ h.symm⟩
      loopless := ⟨fun u h ↦ by
        rcases h with ⟨h1, _⟩ | ⟨h1, _⟩ <;> (rw [mod_succ_fin] at h1; split_ifs at h1 <;> omega)⟩ }
  rw [ferrersPartitionNum_le_iff]
  refine hasFerrersPartition_of_edgePartition (by omega : 1 ≤ k) H
    (fun _ _ _ h ↦ (cycleGraph_adj_iff_mod (by omega : 2 ≤ n)).mpr (h.imp And.left And.left))
    (fun i ↦ ?_) ?_ ?_
  · let m := 3 * i.1
    have hm : m < n := by omega
    let a : Fin n := ⟨m, hm⟩
    let b : Fin n := ⟨(m + 1) % n, Nat.mod_lt _ (by omega)⟩
    let c : Fin n := ⟨(m + 2) % n, Nat.mod_lt _ (by omega)⟩
    let d : Fin n := ⟨(m + 3) % n, Nat.mod_lt _ (by omega)⟩
    have hmod_eval : ∀ r : ℕ, r < 4 →
        (m + r) % n = if m + r < n then m + r else m + r - n := fun r hr ↦ by
      split_ifs with hlt
      · exact Nat.mod_eq_of_lt hlt
      · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    have hmod_ne : ∀ r₁ r₂ : ℕ, r₁ < 4 → r₂ < 4 → r₁ ≠ r₂ →
        (m + r₁) % n ≠ (m + r₂) % n := fun r₁ r₂ hr₁ hr₂ hne heq ↦ by
      rw [hmod_eval r₁ hr₁, hmod_eval r₂ hr₂] at heq; split_ifs at heq <;> omega
    have hba : b ≠ a := fun h ↦ hmod_ne 1 0 (by omega) (by omega) (by omega)
      (by simpa [a, b, Nat.mod_eq_of_lt hm] using congrArg Fin.val h)
    have hbc : b ≠ c := fun h ↦ hmod_ne 1 2 (by omega) (by omega) (by omega)
      (by simpa [b, c] using congrArg Fin.val h)
    have hda : d ≠ a := fun h ↦ hmod_ne 3 0 (by omega) (by omega) (by omega)
      (by simpa [a, d, Nat.mod_eq_of_lt hm] using congrArg Fin.val h)
    have hdc : d ≠ c := fun h ↦ hmod_ne 3 2 (by omega) (by omega) (by omega)
      (by simpa [c, d] using congrArg Fin.val h)
    refine isChainGraph_of_edges_subset_pathFour hba hbc hda hdc ?_ ?_
    · have hpair : ∀ x y : Fin n, (x.1 + 1) % n = y.1 → x.1 / 3 = i.1 →
          s(x, y) = s(a, b) ∨ s(x, y) = s(b, c) ∨ s(x, y) = s(c, d) := fun x y hxy hxdiv ↦ by
        rcases (by omega : x.1 = m ∨ x.1 = m + 1 ∨ x.1 = m + 2) with hx | hx | hx
        · left
          have hxa : x = a := Fin.ext hx
          have hyb : y = b := Fin.ext (by simp [b, ← hxy, hx])
          rw [hxa, hyb]
        · right; left
          have hxb : x = b := Fin.ext (by simp [b, hx, Nat.mod_eq_of_lt (by omega : m + 1 < n)])
          have hyc : y = c := Fin.ext (by simp [c, ← hxy, hx])
          rw [hxb, hyc]
        · right; right
          have hxc : x = c := Fin.ext (by simp [c, hx, Nat.mod_eq_of_lt (by omega : m + 2 < n)])
          have hyd : y = d := Fin.ext (by simp [d, ← hxy, hx])
          rw [hxc, hyd]
      intro x y hxy
      rcases hxy with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact hpair x y h1 h2
      · rw [Sym2.eq_swap]; exact hpair y x h1 h2
    · intro hcd
      have hcd_next : (c.1 + 1) % n = d.1 := by
        change ((m + 2) % n + 1) % n = (m + 3) % n
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      have hc_div : c.1 / 3 = i.1 := by
        rcases hcd with ⟨_, hc⟩ | ⟨hdc', _⟩
        · exact hc
        · exact absurd ⟨hcd_next, hdc'⟩ (not_cycleGraph_adj_both_mod (by omega : 3 ≤ n))
      have hm2 : m + 2 < n := by
        by_contra hge
        have hc_val : c.1 = m + 2 - n := by
          change (m + 2) % n = m + 2 - n
          rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
        rw [hc_val] at hc_div; dsimp only [m] at hc_div; omega
      left
      refine ⟨?_, ?_⟩
      · change ((m + 1) % n + 1) % n = (m + 2) % n
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      · change (m + 1) % n / 3 = i.1; rw [Nat.mod_eq_of_lt (by omega)]; omega
  · intro i j hij u v ⟨h1, h2⟩
    rcases h1 with ⟨hu1, hi1⟩ | ⟨hv1, hi1⟩ <;> rcases h2 with ⟨hu2, hj2⟩ | ⟨hv2, hj2⟩
    exacts [hij (Fin.ext (hi1.symm.trans hj2)),
      not_cycleGraph_adj_both_mod (by omega : 3 ≤ n) ⟨hu1, hv2⟩,
      not_cycleGraph_adj_both_mod (by omega : 3 ≤ n) ⟨hu2, hv1⟩,
      hij (Fin.ext (hi1.symm.trans hj2))]
  · intro u v huv
    rcases (cycleGraph_adj_iff_mod (by omega : 2 ≤ n)).mp huv with h | h
    · exact ⟨⟨u.1 / 3, by omega⟩, Or.inl ⟨h, rfl⟩⟩
    · exact ⟨⟨v.1 / 3, by omega⟩, Or.inr ⟨h, rfl⟩⟩

/-- Ferrers partition number of cycles: for `5 ≤ n`,
`ferrersPartitionNum (cycleGraph n) = (n + 2) / 3`. -/
theorem ferrersPartitionNum_cycleGraph {n : ℕ} (hn : 5 ≤ n) :
    ferrersPartitionNum (cycleGraph n) = (n + 2) / 3 := by
  refine le_antisymm (ferrersPartitionNum_cycleGraph_le (by omega)) ?_
  have hge := ceil_div_three_le_ferrersPartitionNum_of_le_three (cycleGraph n)
    (fun _ hle hch ↦ card_edgeSet_le_three_of_le_cycleGraph (by omega) hle hch)
  have hcard : (cycleGraph n).edgeSet.ncard = n := by
    rw [← coe_edgeFinset, Set.ncard_coe_finset, card_edgeFinset_cycleGraph (by omega)]
  rwa [hcard] at hge

/-- Ceiling-division form of `ferrersPartitionNum_cycleGraph` (`⌈n / 3⌉` over `ℝ`). -/
theorem ferrersPartitionNum_cycleGraph_eq_ceil {n : ℕ} (hn : 5 ≤ n) :
    ferrersPartitionNum (cycleGraph n) = Nat.ceil ((n : ℝ) / 3) := by
  rw [ferrersPartitionNum_cycleGraph hn, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num,
    Nat.ceil_div_eq_add_sub_one_div]
  rfl

/-- Natural ceiling-division (`⌈/⌉`) form of `ferrersPartitionNum_cycleGraph`. -/
theorem ferrersPartitionNum_cycleGraph_eq_ceilDiv {n : ℕ} (hn : 5 ≤ n) :
    ferrersPartitionNum (cycleGraph n) = n ⌈/⌉ 3 := by
  rw [ferrersPartitionNum_cycleGraph hn, Nat.ceilDiv_eq_add_pred_div]
  rfl

/-- Even-cycle gap bound: for `2 ≤ t`, the even cycle `cycleGraph (2 * t)` is bipartite and
satisfies `fp(C_{2t}) ∈ {ν_ind(C_{2t}), ν_ind(C_{2t}) + 1}`. -/
theorem ferrersPartitionNum_even_cycleGraph {t : ℕ} (ht : 2 ≤ t) :
    (cycleGraph (2 * t)).IsBipartite ∧
      (ferrersPartitionNum (cycleGraph (2 * t)) = (cycleGraph (2 * t)).inducedMatchingNumber ∨
       ferrersPartitionNum (cycleGraph (2 * t)) =
         (cycleGraph (2 * t)).inducedMatchingNumber + 1) := by
  refine ⟨IsBipartite.cycleGraph_of_even (even_two_mul t), ?_⟩
  rcases Nat.eq_or_lt_of_le ht with rfl | ht3
  · left
    rw [show 2 * 2 = 4 by rfl, ferrersPartitionNum_cycleGraph_four,
      inducedMatchingNumber_cycleGraph (by decide)]
  · rw [ferrersPartitionNum_cycleGraph (by omega), inducedMatchingNumber_cycleGraph (by omega)]
    omega

end Cycles

/-! ### 5. Concrete Non-Vacuity Witnesses -/

section NonVacuity

/-- Concrete non-vacuity check on `pathGraph 5`: bipartite, `4` edges, `ν_ind(P_5) = fp(P_5) = 2`.
-/
theorem nonvacuity_pathGraph_five :
    (pathGraph 5).IsBipartite ∧
      (pathGraph 5).edgeFinset.card = 4 ∧
      (pathGraph 5).inducedMatchingNumber = 2 ∧
      ferrersPartitionNum (pathGraph 5) = 2 :=
  ⟨IsBipartite.pathGraph 5,
    card_edgeFinset_pathGraph 5,
    inducedMatchingNumber_pathGraph 5,
    ferrersPartitionNum_pathGraph (by decide)⟩

/-- Concrete non-vacuity check on `cycleGraph 8`: bipartite, `8` edges, `ν_ind(C_8) = 2` while
`fp(C_8) = 3`. -/
theorem nonvacuity_cycleGraph_eight :
    (cycleGraph 8).IsBipartite ∧
      (cycleGraph 8).edgeFinset.card = 8 ∧
      (cycleGraph 8).inducedMatchingNumber = 2 ∧
      ferrersPartitionNum (cycleGraph 8) = 3 :=
  ⟨IsBipartite.cycleGraph_of_even ⟨4, rfl⟩,
    card_edgeFinset_cycleGraph (by decide),
    inducedMatchingNumber_cycleGraph (by decide),
    ferrersPartitionNum_cycleGraph (by decide)⟩

end NonVacuity

end Papers.arxiv_2603_00593
