module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guillaume Lecomte, "An improved lower bound
   for the blowup defective chromatic separation constant", arXiv:2609.17557,
   https://arxiv.org/abs/2609.17557. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_17557.Defs

/-!
# Explicit 30-Vertex, 10-Colour Base Instance `(B, L)` and Punctured Colouring

Formalization of the base graph `B` on `30` vertices with `72` edges, the size-`3` list
assignment `L : Fin 30 → Finset (Fin 10)` from Appendix A of Lecomte (`arXiv:2609.17557`), and the
explicit proper `L`-list colouring of `B - 0` from Appendix B, proved under standard Lean axioms:

- **Graph and list data**: `baseEdgePairs`, `baseGraph` (`#baseGraph.edgeFinset = 72`),
  `baseColorList`, `baseLists` (`∀ v, (baseLists v).card = 3`), and `puncturedColoring`.
- **Property (i)**: `baseLists_hasColorDegreeLe_two : HasColorDegreeLe baseGraph baseLists 2`.
- **Property (ii)**: `not_hasListColoring_baseGraph : ¬ baseGraph.HasListColoring baseLists`,
  proved via the three 10-vertex gadget blocks `{0..9}`, `{10..19}`, `{20..29}` and the
  inter-block cross edges `2~12, 2~17, 7~22, 7~27`.
- **Punctured colourability**: `punctured_hasListColoring_baseGraph` certifying that `B - 0`
  admits a proper `L`-list colouring via `puncturedColoring`.
-/

public section

namespace Papers.arxiv_2609_17557

open SimpleGraph
open scoped Finset

/-! ### 1. Explicit Edge List, Base Graph, and Color Lists (Appendix A) -/

section BaseData

/-- The `72` directed edge pairs `(u, v)` with `u < v` of the base graph `B` on `Fin 30`
from Appendix A of Lecomte (`arXiv:2609.17557`). -/
@[expose] def baseEdgePairs : List (Fin 30 × Fin 30) :=
  [ (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (1, 2), (1, 3), (1, 4), (1, 5), (1, 6),
    (2, 3), (2, 4), (2, 12), (2, 17), (3, 4),
    (5, 7), (5, 8), (5, 9), (6, 7), (6, 8), (6, 9), (7, 8), (7, 9), (7, 22), (7, 27), (8, 9),
    (10, 12), (10, 13), (10, 14), (10, 15), (10, 16),
    (11, 12), (11, 13), (11, 14), (11, 15), (11, 16),
    (12, 13), (12, 14), (12, 17), (13, 14),
    (15, 17), (15, 18), (15, 19), (16, 17), (16, 18), (16, 19), (17, 18), (17, 19), (18, 19),
    (20, 22), (20, 23), (20, 24), (20, 25), (20, 26),
    (21, 22), (21, 23), (21, 24), (21, 25), (21, 26),
    (22, 23), (22, 24), (22, 27), (23, 24),
    (25, 27), (25, 28), (25, 29), (26, 27), (26, 28), (26, 29), (27, 28), (27, 29), (28, 29) ]

/-- `baseEdgePairs` has length `72`. -/
theorem baseEdgePairs_length : baseEdgePairs.length = 72 := rfl

private lemma baseEdgePairs_lt_check :
    baseEdgePairs.all (fun p ↦ decide (p.1 < p.2)) = true := by
  decide

/-- Every pair in `baseEdgePairs` is strictly ordered `p.1 < p.2`. -/
theorem baseEdgePairs_lt : ∀ p ∈ baseEdgePairs, p.1 < p.2 := fun p hp ↦
  decide_eq_true_eq.mp (List.all_eq_true.mp baseEdgePairs_lt_check p hp)

private lemma baseEdgePairs_chain_lt :
    (baseEdgePairs.map fun p ↦ 30 * p.1.1 + p.2.1).IsChain (· < ·) := by
  decide

/-- The pairs in `baseEdgePairs` are pairwise distinct. -/
theorem baseEdgePairs_nodup : baseEdgePairs.Nodup :=
  List.Nodup.of_map (fun p : Fin 30 × Fin 30 ↦ 30 * p.1.1 + p.2.1)
    (baseEdgePairs_chain_lt.pairwise.imp ne_of_lt)

/-- The `30`-vertex base graph `B` from Appendix A of Lecomte (`arXiv:2609.17557`). -/
def baseGraph : SimpleGraph (Fin 30) where
  Adj u v := (u, v) ∈ baseEdgePairs ∨ (v, u) ∈ baseEdgePairs
  symm.symm _ _ h := h.symm
  loopless.irrefl v h := by
    rcases h with h | h <;> exact (baseEdgePairs_lt _ h).ne rfl

/-- Definitional expansion of adjacency in `baseGraph`. -/
lemma baseGraph_adj_def (u v : Fin 30) :
    baseGraph.Adj u v = ((u, v) ∈ baseEdgePairs ∨ (v, u) ∈ baseEdgePairs) := by
  rfl

/-- Logical characterization of adjacency in `baseGraph`. -/
@[simp, grind =]
theorem baseGraph_adj_iff {u v : Fin 30} :
    baseGraph.Adj u v ↔ (u, v) ∈ baseEdgePairs ∨ (v, u) ∈ baseEdgePairs := by
  rfl

/-- Decidable adjacency instance for `baseGraph`. -/
instance instDecidableRelBaseGraphAdj : DecidableRel baseGraph.Adj := fun u v ↦
  decidable_of_iff ((u, v) ∈ baseEdgePairs ∨ (v, u) ∈ baseEdgePairs) baseGraph_adj_iff.symm

/-- `baseGraph` has exactly `72` edges. -/
theorem baseGraph_edgeFinset_card : #baseGraph.edgeFinset = 72 := by
  let edgeList : List (Sym2 (Fin 30)) := baseEdgePairs.map fun p ↦ s(p.1, p.2)
  have hnodup : edgeList.Nodup := by
    refine baseEdgePairs_nodup.map_on fun p hp q hq heq ↦ ?_
    rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Prod.ext h1 h2
    · have hp_lt := baseEdgePairs_lt p hp
      have hq_lt := baseEdgePairs_lt q hq
      have : p.1 < p.1 := by calc
        p.1 < p.2 := hp_lt
        _ = q.1 := h2
        _ < q.2 := hq_lt
        _ = p.1 := h1.symm
      exact absurd this (lt_irrefl p.1)
  have hfin : baseGraph.edgeFinset = edgeList.toFinset := by
    ext e
    induction e using Sym2.ind with
    | h u v =>
      simp only [mem_edgeFinset, mem_edgeSet, baseGraph_adj_iff, List.mem_toFinset, edgeList,
        List.mem_map, Prod.exists, Sym2.eq_iff]
      constructor
      · rintro (h | h)
        · exact ⟨u, v, h, Or.inl ⟨rfl, rfl⟩⟩
        · exact ⟨v, u, h, Or.inr ⟨rfl, rfl⟩⟩
      · rintro ⟨a, b, hab, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
        · exact Or.inl hab
        · exact Or.inr hab
  rw [hfin, List.toFinset_card_of_nodup hnodup, List.length_map, baseEdgePairs_length]

/-- Explicit size-`3` color lists on `Fin 10` for each vertex `v : Fin 30` (Appendix A). -/
@[expose] def baseColorList (v : Fin 30) : List (Fin 10) :=
  match v.1 with
  | 0 => [3, 4, 7]
  | 1 => [3, 5, 8]
  | 2 => [4, 5, 9]
  | 3 => [5, 7, 8]
  | 4 => [4, 7, 8]
  | 5 => [0, 1, 3]
  | 6 => [2, 3, 6]
  | 7 => [0, 6, 7]
  | 8 => [1, 2, 6]
  | 9 => [0, 1, 2]
  | 10 => [3, 5, 7]
  | 11 => [3, 4, 6]
  | 12 => [6, 7, 9]
  | 13 => [4, 5, 7]
  | 14 => [4, 5, 6]
  | 15 => [0, 1, 3]
  | 16 => [2, 3, 8]
  | 17 => [1, 8, 9]
  | 18 => [0, 2, 8]
  | 19 => [0, 1, 2]
  | 20 => [3, 4, 5]
  | 21 => [3, 6, 8]
  | 22 => [5, 7, 8]
  | 23 => [4, 6, 8]
  | 24 => [4, 5, 6]
  | 25 => [0, 1, 3]
  | 26 => [2, 3, 9]
  | 27 => [1, 7, 9]
  | 28 => [0, 2, 9]
  | 29 => [0, 1, 2]
  | _ => []

private lemma baseColorList_nodup_check :
    (List.finRange 30).all (fun v ↦ decide (baseColorList v).Nodup) = true := by
  decide

private lemma baseColorList_length_check :
    (List.finRange 30).all (fun v ↦ decide ((baseColorList v).length = 3)) = true := by
  decide

/-- Every `baseColorList v` has no duplicate colors. -/
theorem baseColorList_nodup : ∀ v : Fin 30, (baseColorList v).Nodup := fun v ↦
  decide_eq_true_eq.mp (List.all_eq_true.mp baseColorList_nodup_check v (List.mem_finRange v))

/-- Every `baseColorList v` has length `3`. -/
theorem baseColorList_length : ∀ v : Fin 30, (baseColorList v).length = 3 := fun v ↦
  decide_eq_true_eq.mp (List.all_eq_true.mp baseColorList_length_check v (List.mem_finRange v))

/-- The `Finset (Fin 10)` list assignment `L(v)` for `baseGraph`. -/
def baseLists (v : Fin 30) : Finset (Fin 10) :=
  (baseColorList v).toFinset

/-- Definitional expansion of `baseLists`. -/
lemma baseLists_def (v : Fin 30) : baseLists v = (baseColorList v).toFinset := by
  rfl

/-- Membership characterization for `baseLists`. -/
@[simp, grind =]
theorem mem_baseLists_iff {v : Fin 30} {c : Fin 10} :
    c ∈ baseLists v ↔ c ∈ baseColorList v := by
  simp [baseLists_def]

/-- Every vertex list `baseLists v` has cardinality `3`. -/
theorem baseLists_card : ∀ v : Fin 30, (baseLists v).card = 3 := fun v ↦ by
  rw [baseLists_def, List.toFinset_card_of_nodup (baseColorList_nodup v), baseColorList_length v]

end BaseData

/-! ### 2. Colour-Degree Bound `HasColorDegreeLe baseGraph baseLists 2` -/

section ColorDegreeBound

private def adjColorEdges (v : Fin 30) (c : Fin 10) : List (Fin 30 × Fin 30) :=
  baseEdgePairs.filter fun p ↦
    decide ((p.1 = v ∧ c ∈ baseColorList p.2) ∨ (p.2 = v ∧ c ∈ baseColorList p.1))

private def otherEndpoint (v : Fin 30) (p : Fin 30 × Fin 30) : Fin 30 :=
  if p.1 = v then p.2 else p.1

private lemma ncard_colorNeighbors_eq_length (v : Fin 30) (c : Fin 10) :
    ({w : Fin 30 | baseGraph.Adj v w ∧ c ∈ baseLists w}).ncard = (adjColorEdges v c).length := by
  let L := adjColorEdges v c
  have hL_nodup : L.Nodup := baseEdgePairs_nodup.filter _
  have hmap_nodup : (L.map (otherEndpoint v)).Nodup := by
    refine hL_nodup.map_on fun p hp q hq heq ↦ ?_
    have hp_mem : p ∈ baseEdgePairs := (List.mem_filter.mp hp).1
    have hq_mem : q ∈ baseEdgePairs := (List.mem_filter.mp hq).1
    have hp_lt : p.1 < p.2 := baseEdgePairs_lt p hp_mem
    have hq_lt : q.1 < q.2 := baseEdgePairs_lt q hq_mem
    have hp_end : (p.1 = v ∧ c ∈ baseColorList p.2) ∨ (p.2 = v ∧ c ∈ baseColorList p.1) :=
      decide_eq_true_eq.mp (List.mem_filter.mp hp).2
    have hq_end : (q.1 = v ∧ c ∈ baseColorList q.2) ∨ (q.2 = v ∧ c ∈ baseColorList q.1) :=
      decide_eq_true_eq.mp (List.mem_filter.mp hq).2
    rcases hp_end with ⟨hp1, _⟩ | ⟨hp2, _⟩ <;> rcases hq_end with ⟨hq1, _⟩ | ⟨hq2, _⟩
    · have h2 : p.2 = q.2 := by simpa [otherEndpoint, hp1, hq1] using heq
      exact Prod.ext (hp1.trans hq1.symm) h2
    · have hq1_ne : q.1 ≠ v := (hq2 ▸ hq_lt).ne
      have h21 : p.2 = q.1 := by simpa [otherEndpoint, hp1, hq1_ne] using heq
      have hv_lt : v < v := by calc
        v = p.1 := hp1.symm
        _ < p.2 := hp_lt
        _ = q.1 := h21
        _ < q.2 := hq_lt
        _ = v := hq2
      exact absurd hv_lt (lt_irrefl v)
    · have hp1_ne : p.1 ≠ v := (hp2 ▸ hp_lt).ne
      have h12 : p.1 = q.2 := by simpa [otherEndpoint, hp1_ne, hq1] using heq
      have hv_lt : v < v := by calc
        v = q.1 := hq1.symm
        _ < q.2 := hq_lt
        _ = p.1 := h12.symm
        _ < p.2 := hp_lt
        _ = v := hp2
      exact absurd hv_lt (lt_irrefl v)
    · have hp1_ne : p.1 ≠ v := (hp2 ▸ hp_lt).ne
      have hq1_ne : q.1 ≠ v := (hq2 ▸ hq_lt).ne
      have h1 : p.1 = q.1 := by simpa [otherEndpoint, hp1_ne, hq1_ne] using heq
      exact Prod.ext h1 (hp2.trans hq2.symm)
  have hset : {w : Fin 30 | baseGraph.Adj v w ∧ c ∈ baseLists w} =
      ((L.map (otherEndpoint v)).toFinset : Set (Fin 30)) := by
    ext w
    simp only [Set.mem_ofPred_eq, Finset.mem_coe, List.mem_toFinset, List.mem_map,
      baseGraph_adj_iff, mem_baseLists_iff]
    constructor
    · rintro ⟨hvw | hwv, hcw⟩
      · refine ⟨(v, w), List.mem_filter.mpr ⟨hvw, decide_eq_true (Or.inl ⟨rfl, hcw⟩)⟩, ?_⟩
        simp [otherEndpoint]
      · refine ⟨(w, v), List.mem_filter.mpr ⟨hwv, decide_eq_true (Or.inr ⟨rfl, hcw⟩)⟩, ?_⟩
        have hwv_ne : w ≠ v := (baseEdgePairs_lt (w, v) hwv).ne
        simp [otherEndpoint, hwv_ne]
    · rintro ⟨p, hp, rfl⟩
      have hp_mem : p ∈ baseEdgePairs := (List.mem_filter.mp hp).1
      have hp_end : (p.1 = v ∧ c ∈ baseColorList p.2) ∨ (p.2 = v ∧ c ∈ baseColorList p.1) :=
        decide_eq_true_eq.mp (List.mem_filter.mp hp).2
      rcases hp_end with ⟨rfl, hc⟩ | ⟨rfl, hc⟩
      · simp [otherEndpoint, Or.inl hp_mem, hc]
      · have hp_ne : p.1 ≠ p.2 := (baseEdgePairs_lt p hp_mem).ne
        simp [otherEndpoint, hp_ne, Or.inr hp_mem, hc]
  rw [hset, Set.ncard_coe_finset, List.toFinset_card_of_nodup hmap_nodup, List.length_map]

private lemma adjColorEdges_length_le_two_check :
    (List.finRange 30).all (fun v ↦
      (baseColorList v).all (fun c ↦ decide ((adjColorEdges v c).length ≤ 2))) = true := by
  decide

/-- Property (i): `(baseGraph, baseLists)` has color-degree at most `2`. -/
theorem baseLists_hasColorDegreeLe_two : HasColorDegreeLe baseGraph baseLists 2 := by
  rw [hasColorDegreeLe_iff_ncard_le]
  intro c v hcv
  rw [mem_baseLists_iff] at hcv
  rw [ncard_colorNeighbors_eq_length]
  have hv := List.all_eq_true.mp adjColorEdges_length_le_two_check v (List.mem_finRange v)
  exact decide_eq_true_eq.mp (List.all_eq_true.mp hv c hcv)

end ColorDegreeBound

/-! ### 3. Non-List-Colourability of `(baseGraph, baseLists)` -/

section NonListColorable

private lemma gadget1_tail {c : baseGraph.Coloring (Fin 10)}
    (hc : ∀ v : Fin 30, c v ∈ baseColorList v) (h7ne : c 7 ≠ 7) :
    c 5 = 3 ∨ c 6 = 3 := by
  by_contra hnot
  push Not at hnot
  rcases hnot with ⟨h5ne, h6ne⟩
  have hmem : ∀ (v : Fin 30) (l : List (Fin 10)), baseColorList v = l → c v ∈ l :=
    fun v l hl ↦ hl ▸ hc v
  have h5 := hmem 5 [0, 1, 3] rfl
  have h6 := hmem 6 [2, 3, 6] rfl
  have h7 := hmem 7 [0, 6, 7] rfl
  have h8 := hmem 8 [1, 2, 6] rfl
  have h9 := hmem 9 [0, 1, 2] rfl
  have h57 : c 5 ≠ c 7 := c.valid (by decide)
  have h58 : c 5 ≠ c 8 := c.valid (by decide)
  have h59 : c 5 ≠ c 9 := c.valid (by decide)
  have h67 : c 6 ≠ c 7 := c.valid (by decide)
  have h68 : c 6 ≠ c 8 := c.valid (by decide)
  have h69 : c 6 ≠ c 9 := c.valid (by decide)
  have h78 : c 7 ≠ c 8 := c.valid (by decide)
  have h79 : c 7 ≠ c 9 := c.valid (by decide)
  have h89 : c 8 ≠ c 9 := c.valid (by decide)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h5 h6 h7 h8 h9
  rcases h7 with h7 | h7 | h7
  · have h5_1 : c 5 = 1 := by
      rcases h5 with h5 | h5 | h5
      · exact absurd (h5.trans h7.symm) h57
      · exact h5
      · exact absurd h5 h5ne
    have h9_2 : c 9 = 2 := by
      rcases h9 with h9 | h9 | h9
      · exact absurd (h9.trans h7.symm) h79.symm
      · exact absurd (h9.trans h5_1.symm) h59.symm
      · exact h9
    have h6_6 : c 6 = 6 := by
      rcases h6 with h6 | h6 | h6
      · exact absurd (h6.trans h9_2.symm) h69
      · exact absurd h6 h6ne
      · exact h6
    rcases h8 with h8 | h8 | h8
    · exact h58 (h5_1.trans h8.symm)
    · exact h89.symm (h9_2.trans h8.symm)
    · exact h68 (h6_6.trans h8.symm)
  · have h6_2 : c 6 = 2 := by
      rcases h6 with h6 | h6 | h6
      · exact h6
      · exact absurd h6 h6ne
      · exact absurd (h6.trans h7.symm) h67
    have h8_1 : c 8 = 1 := by
      rcases h8 with h8 | h8 | h8
      · exact h8
      · exact absurd (h8.trans h6_2.symm) h68.symm
      · exact absurd (h8.trans h7.symm) h78.symm
    have h5_0 : c 5 = 0 := by
      rcases h5 with h5 | h5 | h5
      · exact h5
      · exact absurd (h5.trans h8_1.symm) h58
      · exact absurd h5 h5ne
    rcases h9 with h9 | h9 | h9
    · exact h59 (h5_0.trans h9.symm)
    · exact h89 (h8_1.trans h9.symm)
    · exact h69 (h6_2.trans h9.symm)
  · exact h7ne h7

private lemma gadget1_head {c : baseGraph.Coloring (Fin 10)}
    (hc : ∀ v : Fin 30, c v ∈ baseColorList v) : c 2 = 9 ∨ c 7 = 7 := by
  by_contra hnot
  push Not at hnot
  rcases hnot with ⟨h2ne, h7ne⟩
  have h56 : c 5 = 3 ∨ c 6 = 3 := gadget1_tail hc h7ne
  have h0ne : c 0 ≠ 3 := by
    rcases h56 with h5 | h6
    · exact fun h ↦ c.valid (by decide : baseGraph.Adj 0 5) (h.trans h5.symm)
    · exact fun h ↦ c.valid (by decide : baseGraph.Adj 0 6) (h.trans h6.symm)
  have h1ne : c 1 ≠ 3 := by
    rcases h56 with h5 | h6
    · exact fun h ↦ c.valid (by decide : baseGraph.Adj 1 5) (h.trans h5.symm)
    · exact fun h ↦ c.valid (by decide : baseGraph.Adj 1 6) (h.trans h6.symm)
  have hmem : ∀ (v : Fin 30) (l : List (Fin 10)), baseColorList v = l → c v ∈ l :=
    fun v l hl ↦ hl ▸ hc v
  have h0 := hmem 0 [3, 4, 7] rfl
  have h1 := hmem 1 [3, 5, 8] rfl
  have h2 := hmem 2 [4, 5, 9] rfl
  have h3 := hmem 3 [5, 7, 8] rfl
  have h4 := hmem 4 [4, 7, 8] rfl
  have h02 : c 0 ≠ c 2 := c.valid (by decide)
  have h03 : c 0 ≠ c 3 := c.valid (by decide)
  have h04 : c 0 ≠ c 4 := c.valid (by decide)
  have h12 : c 1 ≠ c 2 := c.valid (by decide)
  have h13 : c 1 ≠ c 3 := c.valid (by decide)
  have h14 : c 1 ≠ c 4 := c.valid (by decide)
  have h23 : c 2 ≠ c 3 := c.valid (by decide)
  have h24 : c 2 ≠ c 4 := c.valid (by decide)
  have h34 : c 3 ≠ c 4 := c.valid (by decide)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h0 h1 h2 h3 h4
  rcases h2 with h2 | h2 | h2
  · have h0_7 : c 0 = 7 := by
      rcases h0 with h0 | h0 | h0
      · exact absurd h0 h0ne
      · exact absurd (h0.trans h2.symm) h02
      · exact h0
    have h4_8 : c 4 = 8 := by
      rcases h4 with h4 | h4 | h4
      · exact absurd (h4.trans h2.symm) h24.symm
      · exact absurd (h4.trans h0_7.symm) h04.symm
      · exact h4
    have h3_5 : c 3 = 5 := by
      rcases h3 with h3 | h3 | h3
      · exact h3
      · exact absurd (h3.trans h0_7.symm) h03.symm
      · exact absurd (h3.trans h4_8.symm) h34
    rcases h1 with h1 | h1 | h1
    · exact h1ne h1
    · exact h13 (h1.trans h3_5.symm)
    · exact h14 (h1.trans h4_8.symm)
  · have h1_8 : c 1 = 8 := by
      rcases h1 with h1 | h1 | h1
      · exact absurd h1 h1ne
      · exact absurd (h1.trans h2.symm) h12
      · exact h1
    have h3_7 : c 3 = 7 := by
      rcases h3 with h3 | h3 | h3
      · exact absurd (h3.trans h2.symm) h23.symm
      · exact h3
      · exact absurd (h3.trans h1_8.symm) h13.symm
    have h4_4 : c 4 = 4 := by
      rcases h4 with h4 | h4 | h4
      · exact h4
      · exact absurd (h4.trans h3_7.symm) h34.symm
      · exact absurd (h4.trans h1_8.symm) h14.symm
    rcases h0 with h0 | h0 | h0
    · exact h0ne h0
    · exact h04 (h0.trans h4_4.symm)
    · exact h03 (h0.trans h3_7.symm)
  · exact h2ne h2

private lemma gadget2_tail {c : baseGraph.Coloring (Fin 10)}
    (hc : ∀ v : Fin 30, c v ∈ baseColorList v) (h17ne : c 17 ≠ 9) :
    c 15 = 3 ∨ c 16 = 3 := by
  by_contra hnot
  push Not at hnot
  rcases hnot with ⟨h15ne, h16ne⟩
  have hmem : ∀ (v : Fin 30) (l : List (Fin 10)), baseColorList v = l → c v ∈ l :=
    fun v l hl ↦ hl ▸ hc v
  have h15 := hmem 15 [0, 1, 3] rfl
  have h16 := hmem 16 [2, 3, 8] rfl
  have h17 := hmem 17 [1, 8, 9] rfl
  have h18 := hmem 18 [0, 2, 8] rfl
  have h19 := hmem 19 [0, 1, 2] rfl
  have h1517 : c 15 ≠ c 17 := c.valid (by decide)
  have h1518 : c 15 ≠ c 18 := c.valid (by decide)
  have h1519 : c 15 ≠ c 19 := c.valid (by decide)
  have h1617 : c 16 ≠ c 17 := c.valid (by decide)
  have h1618 : c 16 ≠ c 18 := c.valid (by decide)
  have h1619 : c 16 ≠ c 19 := c.valid (by decide)
  have h1718 : c 17 ≠ c 18 := c.valid (by decide)
  have h1719 : c 17 ≠ c 19 := c.valid (by decide)
  have h1819 : c 18 ≠ c 19 := c.valid (by decide)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h15 h16 h17 h18 h19
  rcases h17 with h17 | h17 | h17
  · have h15_0 : c 15 = 0 := by
      rcases h15 with h15 | h15 | h15
      · exact h15
      · exact absurd (h15.trans h17.symm) h1517
      · exact absurd h15 h15ne
    have h19_2 : c 19 = 2 := by
      rcases h19 with h19 | h19 | h19
      · exact absurd (h19.trans h15_0.symm) h1519.symm
      · exact absurd (h19.trans h17.symm) h1719.symm
      · exact h19
    have h16_8 : c 16 = 8 := by
      rcases h16 with h16 | h16 | h16
      · exact absurd (h16.trans h19_2.symm) h1619
      · exact absurd h16 h16ne
      · exact h16
    rcases h18 with h18 | h18 | h18
    · exact h1518 (h15_0.trans h18.symm)
    · exact h1819.symm (h19_2.trans h18.symm)
    · exact h1618 (h16_8.trans h18.symm)
  · have h16_2 : c 16 = 2 := by
      rcases h16 with h16 | h16 | h16
      · exact h16
      · exact absurd h16 h16ne
      · exact absurd (h16.trans h17.symm) h1617
    have h18_0 : c 18 = 0 := by
      rcases h18 with h18 | h18 | h18
      · exact h18
      · exact absurd (h18.trans h16_2.symm) h1618.symm
      · exact absurd (h18.trans h17.symm) h1718.symm
    have h15_1 : c 15 = 1 := by
      rcases h15 with h15 | h15 | h15
      · exact absurd (h15.trans h18_0.symm) h1518
      · exact h15
      · exact absurd h15 h15ne
    rcases h19 with h19 | h19 | h19
    · exact h1819 (h18_0.trans h19.symm)
    · exact h1519 (h15_1.trans h19.symm)
    · exact h1619 (h16_2.trans h19.symm)
  · exact h17ne h17

private lemma gadget2_head {c : baseGraph.Coloring (Fin 10)}
    (hc : ∀ v : Fin 30, c v ∈ baseColorList v) : c 12 = 9 ∨ c 17 = 9 := by
  by_contra hnot
  push Not at hnot
  rcases hnot with ⟨h12ne, h17ne⟩
  have h1516 : c 15 = 3 ∨ c 16 = 3 := gadget2_tail hc h17ne
  have h10ne : c 10 ≠ 3 := by
    rcases h1516 with h15 | h16
    · exact fun h ↦ c.valid (by decide : baseGraph.Adj 10 15) (h.trans h15.symm)
    · exact fun h ↦ c.valid (by decide : baseGraph.Adj 10 16) (h.trans h16.symm)
  have h11ne : c 11 ≠ 3 := by
    rcases h1516 with h15 | h16
    · exact fun h ↦ c.valid (by decide : baseGraph.Adj 11 15) (h.trans h15.symm)
    · exact fun h ↦ c.valid (by decide : baseGraph.Adj 11 16) (h.trans h16.symm)
  have hmem : ∀ (v : Fin 30) (l : List (Fin 10)), baseColorList v = l → c v ∈ l :=
    fun v l hl ↦ hl ▸ hc v
  have h10 := hmem 10 [3, 5, 7] rfl
  have h11 := hmem 11 [3, 4, 6] rfl
  have h12 := hmem 12 [6, 7, 9] rfl
  have h13 := hmem 13 [4, 5, 7] rfl
  have h14 := hmem 14 [4, 5, 6] rfl
  have h1012 : c 10 ≠ c 12 := c.valid (by decide)
  have h1013 : c 10 ≠ c 13 := c.valid (by decide)
  have h1014 : c 10 ≠ c 14 := c.valid (by decide)
  have h1112 : c 11 ≠ c 12 := c.valid (by decide)
  have h1113 : c 11 ≠ c 13 := c.valid (by decide)
  have h1114 : c 11 ≠ c 14 := c.valid (by decide)
  have h1213 : c 12 ≠ c 13 := c.valid (by decide)
  have h1214 : c 12 ≠ c 14 := c.valid (by decide)
  have h1314 : c 13 ≠ c 14 := c.valid (by decide)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h10 h11 h12 h13 h14
  rcases h12 with h12 | h12 | h12
  · have h11_4 : c 11 = 4 := by
      rcases h11 with h11 | h11 | h11
      · exact absurd h11 h11ne
      · exact h11
      · exact absurd (h11.trans h12.symm) h1112
    have h14_5 : c 14 = 5 := by
      rcases h14 with h14 | h14 | h14
      · exact absurd (h14.trans h11_4.symm) h1114.symm
      · exact h14
      · exact absurd (h14.trans h12.symm) h1214.symm
    have h13_7 : c 13 = 7 := by
      rcases h13 with h13 | h13 | h13
      · exact absurd (h13.trans h11_4.symm) h1113.symm
      · exact absurd (h13.trans h14_5.symm) h1314
      · exact h13
    rcases h10 with h10 | h10 | h10
    · exact h10ne h10
    · exact h1014 (h10.trans h14_5.symm)
    · exact h1013 (h10.trans h13_7.symm)
  · have h10_5 : c 10 = 5 := by
      rcases h10 with h10 | h10 | h10
      · exact absurd h10 h10ne
      · exact h10
      · exact absurd (h10.trans h12.symm) h1012
    have h13_4 : c 13 = 4 := by
      rcases h13 with h13 | h13 | h13
      · exact h13
      · exact absurd (h13.trans h10_5.symm) h1013.symm
      · exact absurd (h13.trans h12.symm) h1213.symm
    have h14_6 : c 14 = 6 := by
      rcases h14 with h14 | h14 | h14
      · exact absurd (h14.trans h13_4.symm) h1314.symm
      · exact absurd (h14.trans h10_5.symm) h1014.symm
      · exact h14
    rcases h11 with h11 | h11 | h11
    · exact h11ne h11
    · exact h1113 (h11.trans h13_4.symm)
    · exact h1114 (h11.trans h14_6.symm)
  · exact h12ne h12

private lemma gadget3_tail {c : baseGraph.Coloring (Fin 10)}
    (hc : ∀ v : Fin 30, c v ∈ baseColorList v) (h27ne : c 27 ≠ 7) :
    c 25 = 3 ∨ c 26 = 3 := by
  by_contra hnot
  push Not at hnot
  rcases hnot with ⟨h25ne, h26ne⟩
  have hmem : ∀ (v : Fin 30) (l : List (Fin 10)), baseColorList v = l → c v ∈ l :=
    fun v l hl ↦ hl ▸ hc v
  have h25 := hmem 25 [0, 1, 3] rfl
  have h26 := hmem 26 [2, 3, 9] rfl
  have h27 := hmem 27 [1, 7, 9] rfl
  have h28 := hmem 28 [0, 2, 9] rfl
  have h29 := hmem 29 [0, 1, 2] rfl
  have h2527 : c 25 ≠ c 27 := c.valid (by decide)
  have h2528 : c 25 ≠ c 28 := c.valid (by decide)
  have h2529 : c 25 ≠ c 29 := c.valid (by decide)
  have h2627 : c 26 ≠ c 27 := c.valid (by decide)
  have h2628 : c 26 ≠ c 28 := c.valid (by decide)
  have h2629 : c 26 ≠ c 29 := c.valid (by decide)
  have h2728 : c 27 ≠ c 28 := c.valid (by decide)
  have h2729 : c 27 ≠ c 29 := c.valid (by decide)
  have h2829 : c 28 ≠ c 29 := c.valid (by decide)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h25 h26 h27 h28 h29
  rcases h27 with h27 | h27 | h27
  · have h25_0 : c 25 = 0 := by
      rcases h25 with h25 | h25 | h25
      · exact h25
      · exact absurd (h25.trans h27.symm) h2527
      · exact absurd h25 h25ne
    have h29_2 : c 29 = 2 := by
      rcases h29 with h29 | h29 | h29
      · exact absurd (h29.trans h25_0.symm) h2529.symm
      · exact absurd (h29.trans h27.symm) h2729.symm
      · exact h29
    have h26_9 : c 26 = 9 := by
      rcases h26 with h26 | h26 | h26
      · exact absurd (h26.trans h29_2.symm) h2629
      · exact absurd h26 h26ne
      · exact h26
    rcases h28 with h28 | h28 | h28
    · exact h2528 (h25_0.trans h28.symm)
    · exact h2829.symm (h29_2.trans h28.symm)
    · exact h2628 (h26_9.trans h28.symm)
  · exact h27ne h27
  · have h26_2 : c 26 = 2 := by
      rcases h26 with h26 | h26 | h26
      · exact h26
      · exact absurd h26 h26ne
      · exact absurd (h26.trans h27.symm) h2627
    have h28_0 : c 28 = 0 := by
      rcases h28 with h28 | h28 | h28
      · exact h28
      · exact absurd (h28.trans h26_2.symm) h2628.symm
      · exact absurd (h28.trans h27.symm) h2728.symm
    have h25_1 : c 25 = 1 := by
      rcases h25 with h25 | h25 | h25
      · exact absurd (h25.trans h28_0.symm) h2528
      · exact h25
      · exact absurd h25 h25ne
    rcases h29 with h29 | h29 | h29
    · exact h2829 (h28_0.trans h29.symm)
    · exact h2529 (h25_1.trans h29.symm)
    · exact h2629 (h26_2.trans h29.symm)

private lemma gadget3_head {c : baseGraph.Coloring (Fin 10)}
    (hc : ∀ v : Fin 30, c v ∈ baseColorList v) : c 22 = 7 ∨ c 27 = 7 := by
  by_contra hnot
  push Not at hnot
  rcases hnot with ⟨h22ne, h27ne⟩
  have h2526 : c 25 = 3 ∨ c 26 = 3 := gadget3_tail hc h27ne
  have h20ne : c 20 ≠ 3 := by
    rcases h2526 with h25 | h26
    · exact fun h ↦ c.valid (by decide : baseGraph.Adj 20 25) (h.trans h25.symm)
    · exact fun h ↦ c.valid (by decide : baseGraph.Adj 20 26) (h.trans h26.symm)
  have h21ne : c 21 ≠ 3 := by
    rcases h2526 with h25 | h26
    · exact fun h ↦ c.valid (by decide : baseGraph.Adj 21 25) (h.trans h25.symm)
    · exact fun h ↦ c.valid (by decide : baseGraph.Adj 21 26) (h.trans h26.symm)
  have hmem : ∀ (v : Fin 30) (l : List (Fin 10)), baseColorList v = l → c v ∈ l :=
    fun v l hl ↦ hl ▸ hc v
  have h20 := hmem 20 [3, 4, 5] rfl
  have h21 := hmem 21 [3, 6, 8] rfl
  have h22 := hmem 22 [5, 7, 8] rfl
  have h23 := hmem 23 [4, 6, 8] rfl
  have h24 := hmem 24 [4, 5, 6] rfl
  have h2022 : c 20 ≠ c 22 := c.valid (by decide)
  have h2023 : c 20 ≠ c 23 := c.valid (by decide)
  have h2024 : c 20 ≠ c 24 := c.valid (by decide)
  have h2122 : c 21 ≠ c 22 := c.valid (by decide)
  have h2123 : c 21 ≠ c 23 := c.valid (by decide)
  have h2124 : c 21 ≠ c 24 := c.valid (by decide)
  have h2223 : c 22 ≠ c 23 := c.valid (by decide)
  have h2224 : c 22 ≠ c 24 := c.valid (by decide)
  have h2324 : c 23 ≠ c 24 := c.valid (by decide)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h20 h21 h22 h23 h24
  rcases h22 with h22 | h22 | h22
  · have h20_4 : c 20 = 4 := by
      rcases h20 with h20 | h20 | h20
      · exact absurd h20 h20ne
      · exact h20
      · exact absurd (h20.trans h22.symm) h2022
    have h24_6 : c 24 = 6 := by
      rcases h24 with h24 | h24 | h24
      · exact absurd (h24.trans h20_4.symm) h2024.symm
      · exact absurd (h24.trans h22.symm) h2224.symm
      · exact h24
    have h23_8 : c 23 = 8 := by
      rcases h23 with h23 | h23 | h23
      · exact absurd (h23.trans h20_4.symm) h2023.symm
      · exact absurd (h23.trans h24_6.symm) h2324
      · exact h23
    rcases h21 with h21 | h21 | h21
    · exact h21ne h21
    · exact h2124 (h21.trans h24_6.symm)
    · exact h2123 (h21.trans h23_8.symm)
  · exact h22ne h22
  · have h21_6 : c 21 = 6 := by
      rcases h21 with h21 | h21 | h21
      · exact absurd h21 h21ne
      · exact h21
      · exact absurd (h21.trans h22.symm) h2122
    have h23_4 : c 23 = 4 := by
      rcases h23 with h23 | h23 | h23
      · exact h23
      · exact absurd (h23.trans h21_6.symm) h2123.symm
      · exact absurd (h23.trans h22.symm) h2223.symm
    have h24_5 : c 24 = 5 := by
      rcases h24 with h24 | h24 | h24
      · exact absurd (h24.trans h23_4.symm) h2324.symm
      · exact h24
      · exact absurd (h24.trans h21_6.symm) h2124.symm
    rcases h20 with h20 | h20 | h20
    · exact h20ne h20
    · exact h2023 (h20.trans h23_4.symm)
    · exact h2024 (h20.trans h24_5.symm)

/-- Property (ii): `(baseGraph, baseLists)` admits no proper list colouring. -/
theorem not_hasListColoring_baseGraph : ¬ baseGraph.HasListColoring baseLists := by
  rintro ⟨c, hc⟩
  have hcl : ∀ v : Fin 30, c v ∈ baseColorList v := fun v ↦ mem_baseLists_iff.mp (hc v)
  have hc2 : c 2 ≠ 9 := by
    rcases gadget2_head hcl with h12 | h17
    · exact fun h ↦ c.valid (by decide : baseGraph.Adj 2 12) (h.trans h12.symm)
    · exact fun h ↦ c.valid (by decide : baseGraph.Adj 2 17) (h.trans h17.symm)
  have hc7 : c 7 ≠ 7 := by
    rcases gadget3_head hcl with h22 | h27
    · exact fun h ↦ c.valid (by decide : baseGraph.Adj 7 22) (h.trans h22.symm)
    · exact fun h ↦ c.valid (by decide : baseGraph.Adj 7 27) (h.trans h27.symm)
  exact (gadget1_head hcl).elim hc2 hc7

end NonListColorable

/-! ### 4. Explicit Punctured List Colouring of `B - 0` (Appendix B) -/

section PuncturedColoring

/-- Explicit `L`-list colouring `ψ` of `B - 0` from Appendix B of Lecomte (`arXiv:2609.17557`),
with `0 ↦ 0` as an unused default value outside `{v : Fin 30 | v ≠ 0}`. -/
def puncturedColoring (v : Fin 30) : Fin 10 :=
  match v.1 with
  | 1 => 8
  | 2 => 4
  | 3 => 5
  | 4 => 7
  | 5 => 3
  | 6 => 3
  | 7 => 0
  | 8 => 2
  | 9 => 1
  | 10 => 3
  | 11 => 3
  | 12 => 7
  | 13 => 5
  | 14 => 4
  | 15 => 0
  | 16 => 8
  | 17 => 9
  | 18 => 2
  | 19 => 1
  | 20 => 3
  | 21 => 3
  | 22 => 5
  | 23 => 8
  | 24 => 4
  | 25 => 0
  | 26 => 9
  | 27 => 7
  | 28 => 2
  | 29 => 1
  | _ => 0

private lemma puncturedColoring_mem_check :
    (List.finRange 30).all
      (fun v ↦ v == 0 || decide (puncturedColoring v ∈ baseColorList v)) = true := by
  decide

private lemma puncturedColoring_edges_check :
    baseEdgePairs.all
      (fun p ↦ p.1 == 0 || p.2 == 0 || puncturedColoring p.1 != puncturedColoring p.2) =
        true := by
  decide

/-- The punctured graph `B - 0` is `L`-list colourable, certified by `puncturedColoring`. -/
theorem punctured_hasListColoring_baseGraph :
    (baseGraph.induce {v : Fin 30 | v ≠ 0}).HasListColoring (fun u ↦ baseLists u.1) := by
  refine ⟨Coloring.mk (fun u ↦ puncturedColoring u.1) ?_, fun u ↦ ?_⟩
  · intro u v huv
    change baseGraph.Adj u.1 v.1 at huv
    rw [baseGraph_adj_iff] at huv
    have hu : u.1 ≠ 0 := u.2
    have hv : v.1 ≠ 0 := v.2
    rcases huv with h | h
    · have hp := List.all_eq_true.mp puncturedColoring_edges_check (u.1, v.1) h
      simp only [Bool.or_eq_true, beq_iff_eq, bne_iff_ne] at hp
      rcases hp with (h0 | h0) | hne
      · exact absurd h0 hu
      · exact absurd h0 hv
      · exact hne
    · have hp := List.all_eq_true.mp puncturedColoring_edges_check (v.1, u.1) h
      simp only [Bool.or_eq_true, beq_iff_eq, bne_iff_ne] at hp
      rcases hp with (h0 | h0) | hne
      · exact absurd h0 hv
      · exact absurd h0 hu
      · exact hne.symm
  · rw [mem_baseLists_iff]
    have hm := List.all_eq_true.mp puncturedColoring_mem_check u.1 (List.mem_finRange u.1)
    simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
    exact hm.resolve_left u.2

end PuncturedColoring

end Papers.arxiv_2609_17557
