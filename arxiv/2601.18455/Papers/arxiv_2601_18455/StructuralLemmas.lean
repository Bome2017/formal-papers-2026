module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yihan Chen, Jialin He, Tianying Xie,
   "Saturation numbers for $3$-uniform Berge-$K_4$", arXiv:2601.18455,
   https://arxiv.org/abs/2601.18455. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_18455.Neighborhoods
public import PaperLib.Combinatorics.Hypergraph.TightPath

import Mathlib.Tactic.FinCases

/-!
# Structural Good-Pair and Tight $5$-Cycle Lemmas for Berge-$K_4$ Saturation

This module formalizes Fact 3.1 and Lemma 3.2 from Section 3.1 of `arXiv:2601.18455v1`,
establishing good/bad pair degree bounds and the tight $5$-cycle forcing lemma around
degree-$3$ vertices, proved under standard Lean axioms.

## Main declarations

- **Good and bad pair degree bounds (Fact 3.1)**:
  `isGoodPair_core_partner_degree_ge_three`, `IsGoodPair.degree_ge_two`,
  `fact1_part1_mem_berges_and_core`, `fact1_part1_pairNeighbors_card_le_two`,
  `fact1_part1_degree_ge_three`, `fact1_part2_one`, `fact1_part2_two`, `fact1_part2_three`.
- **Tight $5$-cycle forcing (Lemma 3.2)**:
  `HasTightCycle5On`, `hasTightCycle5On_def`, `hasTightCycle5On_iff`,
  `HasTightCycle5On.embeds_induce`, `embeds_tightCycle5_iff`, `lem1_tight_C5_aux`,
  `lem1_tight_C5`.

## Source correspondence

- `saturation_numbers_for_Berge_K4-260126.tex`, Section 3.1:
  - Fact 3.1 (`\label{Fact1}`): `fact1_part1_mem_berges_and_core`,
    `fact1_part1_pairNeighbors_card_le_two`, `fact1_part1_degree_ge_three`, `fact1_part2_one`,
    `fact1_part2_two`, `fact1_part2_three`.
  - Lemma 3.2 (`\label{lem1:tight C5}`): `lem1_tight_C5_aux`, `lem1_tight_C5`.

-/

public section

namespace Papers.arxiv_2601_18455

open Finset TauCeti TauCeti.UniformHypergraph

/-! ### Shared $3$-edge and $K_4 - e$ helpers -/

section Helpers

private lemma set3_rot {α : Type*} [DecidableEq α] (a b c : α) :
    ({a, b, c} : Finset α) = {b, c, a} := by ext x; simp [or_comm, or_left_comm]

private lemma set3_swap12 {α : Type*} [DecidableEq α] (a b c : α) :
    ({a, b, c} : Finset α) = {b, a, c} := insert_comm a b {c}

private lemma set3_swap23 {α : Type*} [DecidableEq α] (a b c : α) :
    ({a, b, c} : Finset α) = {a, c, b} := congrArg (insert a) (Finset.pair_comm b c)

private lemma set3_rev {α : Type*} [DecidableEq α] (a b c : α) :
    ({a, b, c} : Finset α) = {c, b, a} := by ext x; simp [or_comm, or_left_comm]

private lemma card_triple_eq {α : Type*} [DecidableEq α] {a b c : α} (hab : a ≠ b) (hac : a ≠ c)
    (hbc : b ≠ c) : #({a, b, c} : Finset α) = 3 := by
  rw [card_insert_of_notMem (by simp [hab, hac]), card_pair hbc]

private lemma erase_triple_self {α : Type*} [DecidableEq α] {u x y : α} (hx : x ≠ u)
    (hy : y ≠ u) : ({u, x, y} : Finset α).erase u = {x, y} := by
  ext z; simp only [mem_erase, mem_insert, mem_singleton]
  exact ⟨fun ⟨hzu, hz⟩ ↦ hz.elim (absurd · hzu) id,
    fun hz ↦ hz.elim (fun h ↦ ⟨h ▸ hx, Or.inr (Or.inl h)⟩) (fun h ↦ ⟨h ▸ hy, Or.inr (Or.inr h)⟩)⟩

/-- A `3`-uniform hyperedge containing three pairwise distinct vertices `a, b, c` equals
`{a, b, c}`. -/
lemma edge_eq_triple_of_mem {V : Type*} [DecidableEq V] {H : UniformHypergraph 3 V}
    {e : Finset V} (he : e ∈ H.edges) {a b c : V} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (ha : a ∈ e) (hb : b ∈ e) (hc : c ∈ e) : {a, b, c} = e :=
  eq_of_subset_of_card_le (insert_subset_iff.mpr ⟨ha, insert_subset_iff.mpr ⟨hb, by simpa⟩⟩)
    (by rw [H.edge_card e he, card_triple_eq hab hac hbc])

/-- Split a `3`-uniform hyperedge `e` containing `v` into `{v, x, y} = e` with `x, y, v`
distinct. -/
lemma edge_split_pair {V : Type*} [DecidableEq V] {H : UniformHypergraph 3 V}
    {e : Finset V} (he : e ∈ H.edges) {v : V} (hv : v ∈ e) :
    ∃ x y : V, x ≠ y ∧ x ≠ v ∧ y ≠ v ∧ {v, x, y} = e := by
  rcases card_eq_two.mp (by rw [card_erase_of_mem hv, H.edge_card e he] : #(e.erase v) = 2)
    with ⟨x, y, hxy, hEq⟩
  exact ⟨x, y, hxy, (mem_erase.mp (hEq ▸ mem_insert_self x {y})).1,
    (mem_erase.mp (hEq ▸ mem_insert_of_mem (mem_singleton_self y))).1,
    by rw [← insert_erase hv, hEq]⟩

private lemma edge_split_third {V : Type*} [DecidableEq V] {H : UniformHypergraph 3 V}
    {e : Finset V} (he : e ∈ H.edges) {a b : V} (hab : a ≠ b) (ha : a ∈ e) (hb : b ∈ e) :
    ∃ c : V, c ≠ a ∧ c ≠ b ∧ c ∈ e ∧ {a, b, c} = e := by
  have hc1 : #((e.erase a).erase b) = 1 := by
    rw [card_erase_of_mem (mem_erase.mpr ⟨hab.symm, hb⟩), card_erase_of_mem ha, H.edge_card e he]
  rcases card_eq_one.mp hc1 with ⟨c, hc⟩
  have hm : c ∈ (e.erase a).erase b := hc ▸ mem_singleton_self c
  exact ⟨c, (mem_erase.mp (mem_erase.mp hm).2).1, (mem_erase.mp hm).1,
    (mem_erase.mp (mem_erase.mp hm).2).2,
    by rw [← insert_erase ha, ← insert_erase (mem_erase.mpr ⟨hab.symm, hb⟩), hc]⟩

private lemma three_le_deg_of_distinct_edges {V : Type*} [DecidableEq V]
    {H : UniformHypergraph 3 V} {v : V} {e₁ e₂ e₃ : Finset V}
    (h1 : e₁ ∈ H.incEdges v) (h2 : e₂ ∈ H.incEdges v) (h3 : e₃ ∈ H.incEdges v)
    (d12 : e₁ ≠ e₂) (d13 : e₁ ≠ e₃) (d23 : e₂ ≠ e₃) : 3 ≤ H.degree v := by
  rw [degree_def]
  exact (card_triple_eq d12 d13 d23).symm.le.trans (card_le_card fun _ he ↦ by
    simp only [mem_insert, mem_singleton] at he; rcases he with rfl | rfl | rfl <;> assumption)

private lemma triple_ne_of_notMem {α : Type*} [DecidableEq α] {x a b c d e f : α}
    (hx : x ∈ ({a, b, c} : Finset α)) (hxd : x ≠ d) (hxe : x ≠ e) (hxf : x ≠ f) :
    ({a, b, c} : Finset α) ≠ {d, e, f} := fun h ↦ by
  have hm := h ▸ hx; simp [hxd, hxe, hxf] at hm

end Helpers

/-! ### Good/bad pair degree bounds and core properties -/

section Fact1

variable {V : Type*}

/-- Canonical edge element of `bergeK4MinusEdge.edgeSet` indexed by `i j : Fin 4`. -/
@[expose] def k4ME (i j : Fin 4) (h : bergeK4MinusEdge.Adj i j := by decide) :
    bergeK4MinusEdge.edgeSet := ⟨s(i, j), bergeK4MinusEdge.mem_edgeSet.mpr h⟩

/-- Exhaustive case split over the `5` edges of `bergeK4MinusEdge`. -/
lemma k4Minus_edge_cases (q : bergeK4MinusEdge.edgeSet) :
    q = k4ME 0 2 ∨ q = k4ME 0 3 ∨ q = k4ME 1 2 ∨ q = k4ME 1 3 ∨ q = k4ME 2 3 := by
  rcases q with ⟨q, hq⟩; refine Sym2.ind (fun a c hac ↦ ?_) q hq
  have hac' := bergeK4MinusEdge_adj_iff.mp (bergeK4MinusEdge.mem_edgeSet.mp hac)
  revert a c hac'; decide

/-- Distinct indices in a `BergeCopy bergeK4MinusEdge H` map to distinct vertices. -/
lemma bVNe {H : UniformHypergraph 3 V} (b : BergeCopy bergeK4MinusEdge H) (i j : Fin 4)
    (h : i ≠ j := by decide) : b.toVert i ≠ b.toVert j := fun e ↦ h (b.toVert.injective e)

/-- Distinct edge indices in a `BergeCopy bergeK4MinusEdge H` map to distinct hyperedges. -/
lemma bENe {H : UniformHypergraph 3 V} (b : BergeCopy bergeK4MinusEdge H)
    (p q : bergeK4MinusEdge.edgeSet) (hpq : p ≠ q := by decide) :
    (b.toEdge p).1 ≠ (b.toEdge q).1 := fun h ↦ hpq (b.toEdge.injective (Subtype.ext h))

/-- Left endpoint of `k4ME i j` belongs to the image hyperedge `b.toEdge (k4ME i j)`. -/
lemma bMemL {H : UniformHypergraph 3 V} (b : BergeCopy bergeK4MinusEdge H) (i j : Fin 4)
    (h : bergeK4MinusEdge.Adj i j := by decide) : b.toVert i ∈ (b.toEdge (k4ME i j h)).1 :=
  b.mem_toEdge _ (Sym2.mem_mk_left _ _)

/-- Right endpoint of `k4ME i j` belongs to the image hyperedge `b.toEdge (k4ME i j)`. -/
lemma bMemR {H : UniformHypergraph 3 V} (b : BergeCopy bergeK4MinusEdge H) (i j : Fin 4)
    (h : bergeK4MinusEdge.Adj i j := by decide) : b.toVert j ∈ (b.toEdge (k4ME i j h)).1 :=
  b.mem_toEdge _ (Sym2.mem_mk_right _ _)

/-- The hyperedge `b.toEdge (k4ME i j)` belongs to `H.incEdges (b.toVert i)`. -/
lemma bIncL [DecidableEq V] {H : UniformHypergraph 3 V} (b : BergeCopy bergeK4MinusEdge H)
    (i j : Fin 4) (h : bergeK4MinusEdge.Adj i j := by decide) :
    (b.toEdge (k4ME i j h)).1 ∈ H.incEdges (b.toVert i) :=
  mem_incEdges_iff.mpr ⟨(b.toEdge _).2, bMemL b i j h⟩

/-- The hyperedge `b.toEdge (k4ME i j)` belongs to `H.incEdges (b.toVert j)`. -/
lemma bIncR [DecidableEq V] {H : UniformHypergraph 3 V} (b : BergeCopy bergeK4MinusEdge H)
    (i j : Fin 4) (h : bergeK4MinusEdge.Adj i j := by decide) :
    (b.toEdge (k4ME i j h)).1 ∈ H.incEdges (b.toVert j) :=
  mem_incEdges_iff.mpr ⟨(b.toEdge _).2, bMemR b i j h⟩

/-- For adjacent `i, j` in `bergeK4MinusEdge`, `b.toVert j ∈ incNeighbors H (b.toVert i)`. -/
lemma bNei [DecidableEq V] {H : UniformHypergraph 3 V} (b : BergeCopy bergeK4MinusEdge H)
    (i j : Fin 4) (hij : bergeK4MinusEdge.Adj i j := by decide) :
    b.toVert j ∈ incNeighbors H (b.toVert i) :=
  mem_incNeighbors_iff.mpr ⟨fun h ↦ hij.1 (b.toVert.injective h.symm),
    (b.toEdge (k4ME i j hij)).1, (b.toEdge _).2, bMemL b i j hij, bMemR b i j hij⟩

private def bergeK4MinusSwap23 {H : UniformHypergraph 3 V}
    (b : BergeCopy bergeK4MinusEdge H) : BergeCopy bergeK4MinusEdge H :=
  let σ : Equiv.Perm (Fin 4) := Equiv.swap 2 3
  have hadj : ∀ i j : Fin 4, bergeK4MinusEdge.Adj (σ i) (σ j) ↔ bergeK4MinusEdge.Adj i j :=
    fun i j ↦ by fin_cases i <;> fin_cases j <;> decide
  { toVert := σ.toEmbedding.trans b.toVert
    toEdge :=
      { toFun := fun p ↦ b.toEdge ⟨p.1.map σ, Sym2.ind (fun a c hac ↦
          bergeK4MinusEdge.mem_edgeSet.mpr ((hadj a c).mpr (bergeK4MinusEdge.mem_edgeSet.mp hac)))
          p.1 p.2⟩
        inj' := fun _ _ h ↦ Subtype.ext
          (Sym2.map.injective σ.injective (congrArg Subtype.val (b.toEdge.injective h))) }
    mem_toEdge := fun p w hw ↦ b.mem_toEdge _ (Sym2.mem_map.mpr ⟨w, hw, rfl⟩) }

private lemma bergeK4MinusSwap23_verts {H : UniformHypergraph 3 V}
    (b : BergeCopy bergeK4MinusEdge H) :
    (bergeK4MinusSwap23 b).toVert 0 = b.toVert 0 ∧ (bergeK4MinusSwap23 b).toVert 1 = b.toVert 1 ∧
      (bergeK4MinusSwap23 b).toVert 2 = b.toVert 3 ∧
      (bergeK4MinusSwap23 b).toVert 3 = b.toVert 2 :=
  ⟨congrArg b.toVert (by decide), congrArg b.toVert (by decide),
    congrArg b.toVert (by decide), congrArg b.toVert (by decide)⟩

/-- In any copy of $K_4 - e$ inside `H`, both core partner vertices `b.toVert 2` and `b.toVert 3`
have degree at least `3` in `H`. -/
theorem isGoodPair_core_partner_degree_ge_three [DecidableEq V] {H : UniformHypergraph 3 V}
    (b : BergeCopy bergeK4MinusEdge H) :
    3 ≤ H.degree (b.toVert 2) ∧ 3 ≤ H.degree (b.toVert 3) :=
  ⟨three_le_deg_of_distinct_edges (bIncR b 0 2) (bIncR b 1 2) (bIncL b 2 3)
      (bENe b (k4ME 0 2) (k4ME 1 2)) (bENe b (k4ME 0 2) (k4ME 2 3))
      (bENe b (k4ME 1 2) (k4ME 2 3)),
    three_le_deg_of_distinct_edges (bIncR b 0 3) (bIncR b 1 3) (bIncR b 2 3)
      (bENe b (k4ME 0 3) (k4ME 1 3)) (bENe b (k4ME 0 3) (k4ME 2 3))
      (bENe b (k4ME 1 3) (k4ME 2 3))⟩

/-- Both endpoints of a good pair in `H` have degree at least `2`. -/
theorem IsGoodPair.degree_ge_two [DecidableEq V] {H : UniformHypergraph 3 V} {u v : V}
    (h : IsGoodPair H u v) : 2 ≤ H.degree u ∧ 2 ≤ H.degree v := by
  have aux : ∀ {x y : V}, IsGoodPair H x y → 2 ≤ H.degree x := fun hxy ↦ by
    rcases isGoodPair_iff.mp hxy with ⟨b, rfl, _⟩; rw [degree_def]
    refine (card_pair (bENe b (k4ME 0 2) (k4ME 0 3))).symm.le.trans (card_le_card fun _ hf ↦ ?_)
    exact (mem_insert.mp hf).elim (· ▸ bIncL b 0 2) (fun h ↦ (mem_singleton.mp h) ▸ bIncL b 0 3)
  exact ⟨aux h, aux h.symm⟩

/-- In a Berge-$K_4$-free $3$-graph `H`, for any copy `b` of $K_4 - e$ and any common neighbor
`w ∈ pairNeighbors H (b.toVert 0) (b.toVert 1)`, the hyperedge `{b.toVert 0, b.toVert 1, w}` is
already one of the `5` hyperedges of `b`, and `w` equals `b.toVert 2` or `b.toVert 3`. -/
theorem fact1_part1_mem_berges_and_core [DecidableEq V] {H : UniformHypergraph 3 V}
    (hfree : H.IsBergeFree bergeK4Graph) (b : BergeCopy bergeK4MinusEdge H) {w : V}
    (hw : w ∈ pairNeighbors H (b.toVert 0) (b.toVert 1)) :
    ({b.toVert 0, b.toVert 1, w} ∈ Set.range (Subtype.val ∘ b.toEdge)) ∧
      (w = b.toVert 2 ∨ w = b.toVert 3) := by
  rcases mem_pairNeighbors_iff.mp hw with ⟨_, _, _, heH⟩
  have hmem_range : {b.toVert 0, b.toVert 1, w} ∈ Set.range (Subtype.val ∘ b.toEdge) := by
    by_contra hnot
    have hne : ∀ q, (⟨{b.toVert 0, b.toVert 1, w}, heH⟩ : H.edges) ≠ b.toEdge q := fun q hEq ↦
      hnot ⟨q, (congrArg Subtype.val hEq).symm⟩
    have bE' : ∀ {p q}, p ≠ q → b.toEdge p ≠ b.toEdge q := fun h ↦ b.toEdge.injective.ne h
    exact (isBergeFree_iff.mp hfree) (containsBerge_bergeK4Graph_iff_exists_core.mpr
      ⟨b.toVert 0, b.toVert 1, b.toVert 2, b.toVert 3, bVNe b 0 1, bVNe b 0 2, bVNe b 0 3,
        bVNe b 1 2, bVNe b 1 3, bVNe b 2 3, ⟨{b.toVert 0, b.toVert 1, w}, heH⟩,
        b.toEdge (k4ME 0 2), b.toEdge (k4ME 0 3), b.toEdge (k4ME 1 2), b.toEdge (k4ME 1 3),
        b.toEdge (k4ME 2 3), hne _, hne _, hne _, hne _, hne _, bE' (by decide), bE' (by decide),
        bE' (by decide), bE' (by decide), bE' (by decide), bE' (by decide), bE' (by decide),
        bE' (by decide), bE' (by decide), bE' (by decide), by simp, by simp, bMemL b 0 2,
        bMemR b 0 2, bMemL b 0 3, bMemR b 0 3, bMemL b 1 2, bMemR b 1 2, bMemL b 1 3, bMemR b 1 3,
        bMemL b 2 3, bMemR b 2 3⟩)
  refine ⟨hmem_range, ?_⟩
  rcases hmem_range with ⟨q, hqEq⟩; dsimp at hqEq
  have mem_w : ∀ {k : Fin 4}, k ≠ 0 → k ≠ 1 → b.toVert k ∈ (b.toEdge q).1 → w = b.toVert k :=
    fun hk0 hk1 hm ↦ by
      rw [hqEq] at hm; simp only [mem_insert, mem_singleton] at hm
      exact hm.elim (fun h ↦ absurd (b.toVert.injective h) hk0)
        (·.elim (fun h ↦ absurd (b.toVert.injective h) hk1) Eq.symm)
  rcases k4Minus_edge_cases q with rfl | rfl | rfl | rfl | rfl
  · exact Or.inl (mem_w (by decide) (by decide) (bMemR b 0 2))
  · exact Or.inr (mem_w (by decide) (by decide) (bMemR b 0 3))
  · exact Or.inl (mem_w (by decide) (by decide) (bMemR b 1 2))
  · exact Or.inr (mem_w (by decide) (by decide) (bMemR b 1 3))
  · exact absurd ((mem_w (by decide) (by decide) (bMemL b 2 3)).symm.trans
      (mem_w (by decide) (by decide) (bMemR b 2 3))) (bVNe b 2 3)

/-- In a Berge-$K_4$-free $3$-graph `H`, every good pair `(u, v)` has at most `2` pair neighbors
and codegree at most `2`. -/
theorem fact1_part1_pairNeighbors_card_le_two [DecidableEq V] {H : UniformHypergraph 3 V}
    (hfree : H.IsBergeFree bergeK4Graph) {u v : V} (hgood : IsGoodPair H u v) :
    #(pairNeighbors H u v) ≤ 2 ∧ H.codegree {u, v} ≤ 2 := by
  have huv := hgood.ne; rcases isGoodPair_iff.mp hgood with ⟨b, rfl, rfl⟩
  have hcard : #(pairNeighbors H (b.toVert 0) (b.toVert 1)) ≤ 2 :=
    (card_le_card (fun w hw ↦ by
      rcases (fact1_part1_mem_berges_and_core hfree b hw).2 with rfl | rfl <;> simp :
      pairNeighbors H (b.toVert 0) (b.toVert 1) ⊆ {b.toVert 2, b.toVert 3})).trans
      (card_insert_le _ _)
  exact ⟨hcard, (card_pairNeighbors_eq_codegree huv) ▸ hcard⟩

/-- In a Berge-$K_4$-free $3$-graph `H`, every common neighbor `w ∈ pairNeighbors H u v` of a good
pair `(u, v)` has degree at least `3`. -/
theorem fact1_part1_degree_ge_three [DecidableEq V] {H : UniformHypergraph 3 V}
    (hfree : H.IsBergeFree bergeK4Graph) {u v : V} (hgood : IsGoodPair H u v)
    {w : V} (hw : w ∈ pairNeighbors H u v) : 3 ≤ H.degree w := by
  rcases isGoodPair_iff.mp hgood with ⟨b, rfl, rfl⟩
  have hdeg := isGoodPair_core_partner_degree_ge_three b
  rcases (fact1_part1_mem_berges_and_core hfree b hw).2 with rfl | rfl <;> tauto

/-- In a Berge-$K_4$-free $3$-graph `H`, if `{v₁, v₂, v₃} ∈ H.edges` with `H.degree v₁ ≤ 2`, then
`(v₂, v₃)` is a bad pair. -/
theorem fact1_part2_one [DecidableEq V] {H : UniformHypergraph 3 V}
    (hfree : H.IsBergeFree bergeK4Graph) {v₁ v₂ v₃ : V}
    (h₁₂ : v₁ ≠ v₂) (h₁₃ : v₁ ≠ v₃) (h₂₃ : v₂ ≠ v₃)
    (he : {v₁, v₂, v₃} ∈ H.edges) (hd₁ : H.degree v₁ ≤ 2) : IsBadPair H v₂ v₃ :=
  isBadPair_iff.mpr ⟨h₂₃, fun hg ↦ by
    have := fact1_part1_degree_ge_three hfree hg
      (mem_pairNeighbors_iff.mpr ⟨h₂₃, h₁₂, h₁₃, set3_rot v₁ v₂ v₃ ▸ he⟩)
    omega⟩

private lemma mem_core_partner_of_degree_le_two [DecidableEq V] {H : UniformHypergraph 3 V}
    (b : BergeCopy bergeK4MinusEdge H) (hd₀ : H.degree (b.toVert 0) ≤ 2)
    {e : Finset V} (he : e ∈ H.edges) (h₀ : b.toVert 0 ∈ e) :
    b.toVert 2 ∈ e ∨ b.toVert 3 ∈ e := by
  have hEq : {(b.toEdge (k4ME 0 2)).1, (b.toEdge (k4ME 0 3)).1} = H.incEdges (b.toVert 0) :=
    eq_of_subset_of_card_le (fun _ hf ↦ (mem_insert.mp hf).elim
      (· ▸ bIncL b 0 2) (fun h ↦ (mem_singleton.mp h) ▸ bIncL b 0 3))
      (by rw [← degree_def, card_pair (bENe b (k4ME 0 2) (k4ME 0 3))]; exact hd₀)
  have hm := hEq ▸ mem_incEdges_iff.mpr ⟨he, h₀⟩
  exact (mem_insert.mp hm).elim (fun h ↦ Or.inl (h ▸ bMemR b 0 2))
    (fun h ↦ Or.inr ((mem_singleton.mp h) ▸ bMemR b 0 3))

/-- In a Berge-$K_4$-free $3$-graph `H`, if `{v₁, v₂, v₃} ∈ H.edges` with `H.degree v₁ ≤ 2` and
`H.degree v₂ ≤ 2`, then `(v₁, v₂)`, `(v₁, v₃)`, and `(v₂, v₃)` are all bad pairs. -/
theorem fact1_part2_two [DecidableEq V] {H : UniformHypergraph 3 V}
    (hfree : H.IsBergeFree bergeK4Graph) {v₁ v₂ v₃ : V}
    (h₁₂ : v₁ ≠ v₂) (h₁₃ : v₁ ≠ v₃) (h₂₃ : v₂ ≠ v₃)
    (he : {v₁, v₂, v₃} ∈ H.edges) (hd₁ : H.degree v₁ ≤ 2) (hd₂ : H.degree v₂ ≤ 2) :
    IsBadPair H v₁ v₂ ∧ IsBadPair H v₁ v₃ ∧ IsBadPair H v₂ v₃ := by
  refine ⟨isBadPair_iff.mpr ⟨h₁₂, fun hg ↦ ?_⟩,
    fact1_part2_one hfree h₁₂.symm h₂₃ h₁₃ (set3_swap12 v₁ v₂ v₃ ▸ he) hd₂,
    fact1_part2_one hfree h₁₂ h₁₃ h₂₃ he hd₁⟩
  rcases isGoodPair_iff.mp hg with ⟨b, rfl, rfl⟩
  let S := ({k4ME 0 2, k4ME 0 3, k4ME 1 2, k4ME 1 3} : Finset _).image (fun q ↦ (b.toEdge q).1)
  have hS_sub : S ⊆ H.incEdges (b.toVert 0) ∪ H.incEdges (b.toVert 1) := fun _ hf ↦ by
    rcases mem_image.mp hf with ⟨q, hq, rfl⟩
    simp only [mem_insert, mem_singleton] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact mem_union_left _ (bIncL b 0 2)
    · exact mem_union_left _ (bIncL b 0 3)
    · exact mem_union_right _ (bIncL b 1 2)
    · exact mem_union_right _ (bIncL b 1 3)
  have hS4 : #S = 4 := by
    rw [card_image_of_injective _ (fun _ _ h ↦ b.toEdge.injective (Subtype.ext h))]; decide
  have hinter : 1 ≤ #(H.incEdges (b.toVert 0) ∩ H.incEdges (b.toVert 1)) := card_pos.mpr
    ⟨{b.toVert 0, b.toVert 1, v₃},
      mem_inter.mpr ⟨mem_incEdges_iff.mpr ⟨he, by simp⟩, mem_incEdges_iff.mpr ⟨he, by simp⟩⟩⟩
  have hunion := card_union_add_card_inter (H.incEdges (b.toVert 0)) (H.incEdges (b.toVert 1))
  have hle4 := hS4.symm.le.trans (card_le_card hS_sub)
  rw [← degree_def, ← degree_def] at hunion; omega

/-- If `{v₁, v₂, v₃} ∈ H.edges` has all three vertices of degree at most `2`, then `(v₁, u)`,
`(v₂, u)`, and `(v₃, u)` are bad pairs for every vertex `u ∉ {v₁, v₂, v₃}`. -/
theorem fact1_part2_three [DecidableEq V] {H : UniformHypergraph 3 V} {v₁ v₂ v₃ : V}
    (he : {v₁, v₂, v₃} ∈ H.edges) (hd₁ : H.degree v₁ ≤ 2) (hd₂ : H.degree v₂ ≤ 2)
    (hd₃ : H.degree v₃ ≤ 2) {u : V} (hu : u ∉ ({v₁, v₂, v₃} : Finset V)) :
    IsBadPair H v₁ u ∧ IsBadPair H v₂ u ∧ IsBadPair H v₃ u := by
  have aux : ∀ {x y z : V}, {x, y, z} ∈ H.edges → H.degree x ≤ 2 → H.degree y ≤ 2 →
      H.degree z ≤ 2 → u ≠ x → IsBadPair H x u := fun hxyz hdx hdy hdz hux ↦
    isBadPair_iff.mpr ⟨hux.symm, fun hg ↦ by
      rcases isGoodPair_iff.mp hg with ⟨b, hb₀, _⟩
      have hdeg3 := isGoodPair_core_partner_degree_ge_three b
      rcases mem_core_partner_of_degree_le_two b (hb₀.symm ▸ hdx) hxyz (hb₀.symm ▸ by simp)
        with hm | hm
      · have h20 := hb₀ ▸ bVNe b 2 0
        simp only [mem_insert, mem_singleton, h20, false_or] at hm
        rcases hm with rfl | rfl <;> omega
      · have h30 := hb₀ ▸ bVNe b 3 0
        simp only [mem_insert, mem_singleton, h30, false_or] at hm
        rcases hm with rfl | rfl <;> omega⟩
  simp only [mem_insert, mem_singleton, not_or] at hu
  exact ⟨aux he hd₁ hd₂ hd₃ hu.1, aux (set3_swap12 v₁ v₂ v₃ ▸ he) hd₂ hd₁ hd₃ hu.2.1,
    aux (set3_rot v₂ v₃ v₁ ▸ set3_rot v₁ v₂ v₃ ▸ he) hd₃ hd₁ hd₂ hu.2.2⟩

end Fact1

/-! ### Tight $5$-cycles and forcing lemma around degree-$3$ vertices -/

section TightCycle5

variable {V : Type*}

/-- Five pairwise distinct vertices `v₁, v₂, v₃, v₄, v₅` span a $3$-uniform tight $5$-cycle in `H`
in cyclic order `(v₁, v₂, v₃, v₄, v₅)`. -/
def HasTightCycle5On [DecidableEq V] (H : UniformHypergraph 3 V) (v₁ v₂ v₃ v₄ v₅ : V) : Prop :=
  Function.Injective ![v₁, v₂, v₃, v₄, v₅] ∧
    {v₁, v₂, v₃} ∈ H.edges ∧ {v₂, v₃, v₄} ∈ H.edges ∧ {v₃, v₄, v₅} ∈ H.edges ∧
    {v₄, v₅, v₁} ∈ H.edges ∧ {v₅, v₁, v₂} ∈ H.edges

/-- Definitional unfolding of `HasTightCycle5On H v₁ v₂ v₃ v₄ v₅`. -/
lemma hasTightCycle5On_def [DecidableEq V] (H : UniformHypergraph 3 V) (v₁ v₂ v₃ v₄ v₅ : V) :
    HasTightCycle5On H v₁ v₂ v₃ v₄ v₅ =
      (Function.Injective ![v₁, v₂, v₃, v₄, v₅] ∧
        {v₁, v₂, v₃} ∈ H.edges ∧ {v₂, v₃, v₄} ∈ H.edges ∧ {v₃, v₄, v₅} ∈ H.edges ∧
        {v₄, v₅, v₁} ∈ H.edges ∧ {v₅, v₁, v₂} ∈ H.edges) := by rfl

/-- Logical characterization of `HasTightCycle5On H v₁ v₂ v₃ v₄ v₅`. -/
@[simp, grind =] lemma hasTightCycle5On_iff [DecidableEq V] {H : UniformHypergraph 3 V}
    {v₁ v₂ v₃ v₄ v₅ : V} :
    HasTightCycle5On H v₁ v₂ v₃ v₄ v₅ ↔
      Function.Injective ![v₁, v₂, v₃, v₄, v₅] ∧
        {v₁, v₂, v₃} ∈ H.edges ∧ {v₂, v₃, v₄} ∈ H.edges ∧ {v₃, v₄, v₅} ∈ H.edges ∧
        {v₄, v₅, v₁} ∈ H.edges ∧ {v₅, v₁, v₂} ∈ H.edges := by rfl

/-- Explicit `Fin 5` triples of the cyclic arcs `cyclicArcFinset 5 3 i`. -/
lemma cyclicArc53_eq :
    cyclicArcFinset 5 3 0 = {0, 1, 2} ∧ cyclicArcFinset 5 3 1 = {1, 2, 3} ∧
      cyclicArcFinset 5 3 2 = {2, 3, 4} ∧ cyclicArcFinset 5 3 3 = {3, 4, 0} ∧
      cyclicArcFinset 5 3 4 = {4, 0, 1} := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> (ext x; rw [mem_cyclicArcFinset_iff]; revert x; decide)

/-- If `HasTightCycle5On H v₁ v₂ v₃ v₄ v₅`, then the canonical tight $5$-cycle `tightCycle 3 5`
embeds into `H.induce {v₁, v₂, v₃, v₄, v₅}`. -/
theorem HasTightCycle5On.embeds_induce [DecidableEq V] {H : UniformHypergraph 3 V}
    {v₁ v₂ v₃ v₄ v₅ : V} (h : HasTightCycle5On H v₁ v₂ v₃ v₄ v₅) :
    (tightCycle 3 5 (by decide)).Embeds (H.induce {v₁, v₂, v₃, v₄, v₅}) := by
  rcases hasTightCycle5On_iff.mp h with ⟨hinj, he₁, he₂, he₃, he₄, he₅⟩
  rcases cyclicArc53_eq with ⟨hc₀, hc₁, hc₂, hc₃, hc₄⟩
  refine embeds_iff.mpr ⟨![v₁, v₂, v₃, v₄, v₅], isEmbed_iff.mpr ⟨hinj, isHom_iff.mpr ?_⟩⟩
  intro e he; rcases (mem_tightCycle_edges_iff (by decide)).mp he with ⟨i, rfl⟩
  rw [mem_induce_edges_iff]
  fin_cases i <;> dsimp <;>
    simp only [hc₀, hc₁, hc₂, hc₃, hc₄, image_insert, image_singleton] <;>
    exact ⟨‹_›, fun x hx ↦ by simp at hx ⊢; tauto⟩

/-- `tightCycle 3 5` embeds into `H` iff `HasTightCycle5On H v₁ v₂ v₃ v₄ v₅` holds for some five
vertices of `H`. -/
theorem embeds_tightCycle5_iff [DecidableEq V] {H : UniformHypergraph 3 V} :
    (tightCycle 3 5 (by decide)).Embeds H ↔
      ∃ v₁ v₂ v₃ v₄ v₅ : V, HasTightCycle5On H v₁ v₂ v₃ v₄ v₅ := by
  rcases cyclicArc53_eq with ⟨hc₀, hc₁, hc₂, hc₃, hc₄⟩
  constructor
  · intro hemb; rcases embeds_iff.mp hemb with ⟨f, hf⟩
    rcases isEmbed_iff.mp hf with ⟨hinj, hhom⟩
    have hvec : ![f 0, f 1, f 2, f 3, f 4] = f := by ext i; fin_cases i <;> rfl
    have hmem : ∀ i : Fin 5, (cyclicArcFinset 5 3 i).image f ∈ H.edges := fun i ↦
      (isHom_iff.mp hhom) _ ((mem_tightCycle_edges_iff (by decide)).mpr ⟨i, rfl⟩)
    refine ⟨f 0, f 1, f 2, f 3, f 4,
      hasTightCycle5On_iff.mpr ⟨hvec.symm ▸ hinj, ?_, ?_, ?_, ?_, ?_⟩⟩
    · have := hmem 0; rwa [hc₀, image_insert, image_insert, image_singleton] at this
    · have := hmem 1; rwa [hc₁, image_insert, image_insert, image_singleton] at this
    · have := hmem 2; rwa [hc₂, image_insert, image_insert, image_singleton] at this
    · have := hmem 3; rwa [hc₃, image_insert, image_insert, image_singleton] at this
    · have := hmem 4; rwa [hc₄, image_insert, image_insert, image_singleton] at this
  · rintro ⟨v₁, v₂, v₃, v₄, v₅, h⟩
    rcases embeds_iff.mp h.embeds_induce with ⟨f, hf⟩
    rcases isEmbed_iff.mp hf with ⟨hinj, hhom⟩
    exact embeds_iff.mpr ⟨f, isEmbed_iff.mpr ⟨hinj,
      hhom.mono_right (fun e he ↦ (mem_induce_edges_iff.mp he).1)⟩⟩

private def c5ArcTable : Fin 5 → Finset (Fin 5) :=
  ![({0, 1, 2} : Finset (Fin 5)), {1, 2, 3}, {2, 3, 4}, {3, 4, 0}, {4, 0, 1}]

/-- Boolean predicate testing `a ∈ cyclicArcFinset 5 3 p`. -/
@[expose] def c5ArcMemBool (a p : Fin 5) : Bool :=
  p == a || p == ⟨(a.1 + 4) % 5, by omega⟩ || p == ⟨(a.1 + 3) % 5, by omega⟩

/-- Soundness of `c5ArcMemBool a p = true` with respect to `cyclicArcFinset 5 3 p`. -/
lemma c5MemArc {a p : Fin 5} (h : c5ArcMemBool a p = true) :
    a ∈ cyclicArcFinset 5 3 p := by
  have h1 : a ∈ c5ArcTable p := by revert a p h; decide
  rcases cyclicArc53_eq with ⟨c0, c1, c2, c3, c4⟩
  fin_cases p <;> simp_all [c5ArcTable]

private def c5PairWitness : Fin 5 → Fin 5 → Fin 5 × Fin 5 × Fin 5 × Fin 5 × Fin 5 × Fin 5 × Fin 5
  | 0, 1 => (2, 4, 0, 3, 1, 4, 2) | 0, 2 => (1, 3, 4, 3, 0, 2, 1) | 0, 3 => (1, 4, 0, 3, 1, 2, 4)
  | 0, 4 => (1, 3, 0, 3, 4, 2, 1) | 1, 2 => (0, 3, 4, 1, 0, 2, 3) | 1, 3 => (0, 2, 4, 1, 3, 2, 0)
  | 1, 4 => (0, 2, 4, 1, 3, 2, 0) | 2, 3 => (1, 4, 0, 2, 1, 3, 4) | 2, 4 => (0, 3, 0, 1, 4, 2, 3)
  | 3, 4 => (0, 2, 3, 1, 4, 2, 0) | 1, 0 => (2, 4, 1, 4, 0, 3, 2) | 2, 0 => (1, 3, 0, 2, 4, 3, 1)
  | 3, 0 => (1, 4, 1, 2, 0, 3, 4) | 4, 0 => (1, 3, 4, 2, 0, 3, 1) | 2, 1 => (0, 3, 0, 2, 4, 1, 3)
  | 3, 1 => (0, 2, 3, 2, 4, 1, 0) | 4, 1 => (0, 2, 3, 2, 4, 1, 0) | 3, 2 => (1, 4, 1, 3, 0, 2, 4)
  | 4, 2 => (0, 3, 4, 2, 0, 1, 3) | 4, 3 => (0, 2, 4, 2, 3, 1, 0) | _, _ => (0, 0, 0, 0, 0, 0, 0)

private lemma c5_pair_indices_good (a b : Fin 5) (hab : a ≠ b) :
    let (x, y, p₁₃, p₁₄, p₂₃, p₂₄, p₃₄) := c5PairWitness a b
    x ≠ a ∧ x ≠ b ∧ y ≠ a ∧ y ≠ b ∧ x ≠ y ∧
      p₁₃ ≠ p₁₄ ∧ p₁₃ ≠ p₂₃ ∧ p₁₃ ≠ p₂₄ ∧ p₁₃ ≠ p₃₄ ∧ p₁₄ ≠ p₂₃ ∧ p₁₄ ≠ p₂₄ ∧ p₁₄ ≠ p₃₄ ∧
      p₂₃ ≠ p₂₄ ∧ p₂₃ ≠ p₃₄ ∧ p₂₄ ≠ p₃₄ ∧
      c5ArcMemBool a p₁₃ = true ∧ c5ArcMemBool x p₁₃ = true ∧
      c5ArcMemBool a p₁₄ = true ∧ c5ArcMemBool y p₁₄ = true ∧
      c5ArcMemBool b p₂₃ = true ∧ c5ArcMemBool x p₂₃ = true ∧
      c5ArcMemBool b p₂₄ = true ∧ c5ArcMemBool y p₂₄ = true ∧
      c5ArcMemBool x p₃₄ = true ∧ c5ArcMemBool y p₃₄ = true := by
  fin_cases a <;> fin_cases b <;> first | exact absurd rfl hab | decide

/-- Structural properties of an injective tight $5$-cycle map `f : Fin 5 → V` into `H`: vertex and
edge counts, edge inclusion, degree `3` inside the cycle, and good pairs on all `10` pairs. -/
lemma c5_map_props [DecidableEq V] {H : UniformHypergraph 3 V} {f : Fin 5 → V}
    (hf : Function.Injective f) (hC : ∀ i : Fin 5, (cyclicArcFinset 5 3 i).image f ∈ H.edges) :
    #(univ.image f) = 5 ∧
      #(univ.image (fun i : Fin 5 ↦ (cyclicArcFinset 5 3 i).image f)) = 5 ∧
      univ.image (fun i : Fin 5 ↦ (cyclicArcFinset 5 3 i).image f) ⊆ H.edges ∧
      (∀ i : Fin 5,
        #((univ.image (fun j : Fin 5 ↦ (cyclicArcFinset 5 3 j).image f)).filter (f i ∈ ·)) = 3) ∧
      (∀ i j : Fin 5, i ≠ j → IsGoodPair (H.induce (univ.image f)) (f i) (f j)) := by
  let E : Finset (Finset V) := univ.image (fun i : Fin 5 ↦ (cyclicArcFinset 5 3 i).image f)
  have hE_inj : Function.Injective (fun i : Fin 5 ↦ (cyclicArcFinset 5 3 i).image f) :=
    fun _ _ hEq ↦ cyclicArcFinset_injective (by decide) (by decide) (Finset.image_injective hf hEq)
  rcases cyclicArc53_eq with ⟨c0, c1, c2, c3, c4⟩
  have hmem_arc : ∀ a p : Fin 5, a ∈ cyclicArcFinset 5 3 p ↔ a ∈ c5ArcTable p := fun a p ↦ by
    fin_cases p <;> simp [c5ArcTable, c0, c1, c2, c3, c4]
  have hdeg3 : ∀ i : Fin 5, #(E.filter (f i ∈ ·)) = 3 := fun i ↦ by
    have hbij : E.filter (f i ∈ ·) =
        (univ.filter (fun j : Fin 5 ↦ i ∈ cyclicArcFinset 5 3 j)).image
          (fun j ↦ (cyclicArcFinset 5 3 j).image f) := by
      ext e; simp only [E, mem_filter, mem_image, mem_univ, true_and]
      exact ⟨fun ⟨⟨j, hj⟩, hfi⟩ ↦ let ⟨k, hk, hkf⟩ := mem_image.mp (hj ▸ hfi)
          ⟨j, (hf hkf) ▸ hk, hj⟩,
        fun ⟨j, hj, hEq⟩ ↦ ⟨⟨j, hEq⟩, hEq ▸ mem_image_of_mem f hj⟩⟩
    rw [hbij, card_image_of_injective _ hE_inj]; simp_rw [hmem_arc]
    have hcount : ∀ k : Fin 5, #(univ.filter (fun j : Fin 5 ↦ k ∈ c5ArcTable j)) = 3 := by
      intro k; fin_cases k <;> decide
    exact hcount i
  have hgood : ∀ i j : Fin 5, i ≠ j → IsGoodPair (H.induce (univ.image f)) (f i) (f j) :=
    fun i j hij ↦ by
      obtain ⟨x, y, p₁₃, p₁₄, p₂₃, p₂₄, p₃₄, hw⟩ :
          ∃ x y p₁₃ p₁₄ p₂₃ p₂₄ p₃₄, (x, y, p₁₃, p₁₄, p₂₃, p₂₄, p₃₄) = c5PairWitness i j :=
        ⟨_, _, _, _, _, _, _, rfl⟩
      have hprops := c5_pair_indices_good i j hij; rw [← hw] at hprops
      rcases hprops with ⟨hxa, hxb, hya, hyb, hxy, d₁, d₂, d₃, d₄, d₅, d₆, d₇, d₈, d₉, d₁₀,
        m₁, m₂, m₃, m₄, m₅, m₆, m₇, m₈, m₉, m₁₀⟩
      let mkE : Fin 5 → (H.induce (univ.image f)).edges := fun p ↦
        ⟨(cyclicArcFinset 5 3 p).image f,
          mem_induce_edges_iff.mpr ⟨hC p, image_subset_image (subset_univ _)⟩⟩
      have mkNe : ∀ {p q : Fin 5}, p ≠ q → mkE p ≠ mkE q := fun hpq hEq ↦
        hpq (hE_inj (Subtype.mk.inj hEq))
      exact isGoodPair_iff_explicit.mpr ⟨hf.ne hij, f x, f y, hf.ne hxa, hf.ne hxb,
        hf.ne hya, hf.ne hyb, hf.ne hxy, mkE p₁₃, mkE p₁₄, mkE p₂₃, mkE p₂₄, mkE p₃₄,
        mkNe d₁, mkNe d₂, mkNe d₃, mkNe d₄, mkNe d₅, mkNe d₆, mkNe d₇, mkNe d₈, mkNe d₉, mkNe d₁₀,
        mem_image_of_mem f (c5MemArc m₁), mem_image_of_mem f (c5MemArc m₂),
        mem_image_of_mem f (c5MemArc m₃), mem_image_of_mem f (c5MemArc m₄),
        mem_image_of_mem f (c5MemArc m₅), mem_image_of_mem f (c5MemArc m₆),
        mem_image_of_mem f (c5MemArc m₇), mem_image_of_mem f (c5MemArc m₈),
        mem_image_of_mem f (c5MemArc m₉), mem_image_of_mem f (c5MemArc m₁₀)⟩
  exact ⟨by rw [card_image_of_injective _ hf, card_univ, Fintype.card_fin],
    by rw [card_image_of_injective _ hE_inj, card_univ, Fintype.card_fin],
    fun _ he ↦ by rcases mem_image.mp he with ⟨i, _, rfl⟩; exact hC i, hdeg3, hgood⟩

private lemma coll_three_outside [DecidableEq V] {H : UniformHypergraph 3 V}
    (hfree : H.IsBergeFree bergeK4Graph) {v₁ a b c : V}
    (h₁a : v₁ ≠ a) (h₁b : v₁ ≠ b) (h₁c : v₁ ≠ c) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    {f₁ f₂ f₃ g₁ g₂ g₃ : Finset V}
    (hf₁ : f₁ ∈ H.incEdges v₁) (hf₂ : f₂ ∈ H.incEdges v₁) (hf₃ : f₃ ∈ H.incEdges v₁)
    (hf₁₂ : f₁ ≠ f₂) (hf₁₃ : f₁ ≠ f₃) (hf₂₃ : f₂ ≠ f₃) (ha₁ : a ∈ f₁) (hb₂ : b ∈ f₂) (hc₃ : c ∈ f₃)
    (hg₁ : g₁ ∈ H.edges) (hg₂ : g₂ ∈ H.edges) (hg₃ : g₃ ∈ H.edges)
    (hn₁ : v₁ ∉ g₁) (hn₂ : v₁ ∉ g₂) (hn₃ : v₁ ∉ g₃) (mg₁a : a ∈ g₁) (mg₁b : b ∈ g₁)
    (mg₂a : a ∈ g₂) (mg₂c : c ∈ g₂) (mg₃b : b ∈ g₃) (mg₃c : c ∈ g₃) :
    g₁ = g₂ ∨ g₁ = g₃ ∨ g₂ = g₃ := by
  by_contra hno; push Not at hno
  rcases mem_incEdges_iff.mp hf₁ with ⟨hf₁H, hv₁₁⟩
  rcases mem_incEdges_iff.mp hf₂ with ⟨hf₂H, hv₁₂⟩
  rcases mem_incEdges_iff.mp hf₃ with ⟨hf₃H, hv₁₃⟩
  have hne : ∀ {x y : Finset V}, x ∈ H.incEdges v₁ → v₁ ∉ y →
      ∀ (hx : x ∈ H.edges) (hy : y ∈ H.edges), (⟨x, hx⟩ : H.edges) ≠ ⟨y, hy⟩ :=
    fun hx hny _ _ hEq ↦ hny ((Subtype.mk.inj hEq) ▸ (mem_incEdges_iff.mp hx).2)
  exact (isBergeFree_iff.mp hfree) (containsBerge_bergeK4Graph_iff_exists_core.mpr
    ⟨v₁, a, b, c, h₁a, h₁b, h₁c, hab, hac, hbc, ⟨f₁, hf₁H⟩, ⟨f₂, hf₂H⟩, ⟨f₃, hf₃H⟩,
      ⟨g₁, hg₁⟩, ⟨g₂, hg₂⟩, ⟨g₃, hg₃⟩, fun h ↦ hf₁₂ (Subtype.mk.inj h),
      fun h ↦ hf₁₃ (Subtype.mk.inj h), hne hf₁ hn₁ hf₁H hg₁, hne hf₁ hn₂ hf₁H hg₂,
      hne hf₁ hn₃ hf₁H hg₃, fun h ↦ hf₂₃ (Subtype.mk.inj h), hne hf₂ hn₁ hf₂H hg₁,
      hne hf₂ hn₂ hf₂H hg₂, hne hf₂ hn₃ hf₂H hg₃, hne hf₃ hn₁ hf₃H hg₁,
      hne hf₃ hn₂ hf₃H hg₂, hne hf₃ hn₃ hf₃H hg₃, fun h ↦ hno.1 (Subtype.mk.inj h),
      fun h ↦ hno.2.1 (Subtype.mk.inj h), fun h ↦ hno.2.2 (Subtype.mk.inj h),
      hv₁₁, ha₁, hv₁₂, hb₂, hv₁₃, hc₃, mg₁a, mg₁b, mg₂a, mg₂c, mg₃b, mg₃c⟩)

private lemma k4Minus_with_v1_in_core [DecidableEq V] {H : UniformHypergraph 3 V}
    (hfree : H.IsBergeFree bergeK4Graph) {v₁ x y : V}
    (hgood : IsGoodPair H x y) (hv₁ : v₁ ∈ pairNeighbors H x y) :
    ∃ b : BergeCopy bergeK4MinusEdge H, b.toVert 0 = x ∧ b.toVert 1 = y ∧ b.toVert 2 = v₁ := by
  rcases isGoodPair_iff.mp hgood with ⟨b, rfl, rfl⟩
  rcases (fact1_part1_mem_berges_and_core hfree b hv₁).2 with h2 | h3
  · exact ⟨b, rfl, rfl, h2.symm⟩
  · rcases bergeK4MinusSwap23_verts b with ⟨s0, s1, s2, _⟩
    exact ⟨bergeK4MinusSwap23 b, s0, s1, s2.trans h3.symm⟩

private lemma k4Minus_outside_edges_of_deg_three [DecidableEq V] {H : UniformHypergraph 3 V}
    {v₁ : V} (hdeg : H.degree v₁ = 3) (b : BergeCopy bergeK4MinusEdge H) (hb₂ : b.toVert 2 = v₁) :
    b.toVert 3 ∈ incNeighbors H v₁ ∧ v₁ ∉ (b.toEdge (k4ME 0 3)).1 ∧
      v₁ ∉ (b.toEdge (k4ME 1 3)).1 ∧ (b.toEdge (k4ME 0 3)).1 ≠ (b.toEdge (k4ME 1 3)).1 := by
  let S : Finset (Finset V) :=
    {(b.toEdge (k4ME 0 2)).1, (b.toEdge (k4ME 1 2)).1, (b.toEdge (k4ME 2 3)).1}
  have hEq : S = H.incEdges v₁ := eq_of_subset_of_card_le (fun _ he ↦ by
    simp only [S, mem_insert, mem_singleton] at he; rcases he with rfl | rfl | rfl
    · exact hb₂ ▸ bIncR b 0 2
    · exact hb₂ ▸ bIncR b 1 2
    · exact hb₂ ▸ bIncL b 2 3)
    (by rw [← degree_def, hdeg, card_triple_eq (bENe b (k4ME 0 2) (k4ME 1 2))
      (bENe b (k4ME 0 2) (k4ME 2 3)) (bENe b (k4ME 1 2) (k4ME 2 3))])
  have not_mem : ∀ q : bergeK4MinusEdge.edgeSet, q ≠ k4ME 0 2 → q ≠ k4ME 1 2 →
      q ≠ k4ME 2 3 → v₁ ∉ (b.toEdge q).1 := fun q h1 h2 h3 hv₁ ↦ by
    have hm : (b.toEdge q).1 ∈ S := hEq.symm ▸ mem_incEdges_iff.mpr ⟨(b.toEdge _).2, hv₁⟩
    simp only [S, mem_insert, mem_singleton] at hm; rcases hm with h | h | h
    · exact h1 (b.toEdge.injective (Subtype.ext h))
    · exact h2 (b.toEdge.injective (Subtype.ext h))
    · exact h3 (b.toEdge.injective (Subtype.ext h))
  exact ⟨hb₂ ▸ bNei b 2 3, not_mem (k4ME 0 3) (by decide) (by decide) (by decide),
    not_mem (k4ME 1 3) (by decide) (by decide) (by decide), bENe b (k4ME 0 3) (k4ME 1 3)⟩

/-- Neighborhood bound when `H.incEdges v₁` consists of three explicit triples. -/
lemma incNeighbors_subset_of_incEdges_triples [DecidableEq V] {H : UniformHypergraph 3 V}
    {v₁ a b c d p q : V} (hinc : H.incEdges v₁ = {{v₁, a, b}, {v₁, c, d}, {v₁, p, q}}) :
    incNeighbors H v₁ ⊆ {a, b, c, d, p, q} := fun _ hz ↦ by
  rw [incNeighbors_def, hinc, mem_biUnion] at hz
  rcases hz with ⟨_, he_in, hze⟩; rcases mem_erase.mp hze with ⟨hz₁, hze'⟩
  simp only [mem_insert, mem_singleton] at he_in ⊢
  rcases he_in with rfl | rfl | rfl <;>
    (simp only [mem_insert, mem_singleton, hz₁, false_or] at hze';
      rcases hze' with rfl | rfl <;> simp)

private lemma lem1_path_finish [DecidableEq V] {H : UniformHypergraph 3 V}
    (hfree : H.IsBergeFree bergeK4Graph) {v₁ v₂ v₃ v₄ v₅ : V} (hdeg : H.degree v₁ = 3)
    (hlink : ∀ x y, s(x, y) ∈ linkPairs H v₁ → IsGoodPair H x y)
    (hnei : ∀ w ∈ incNeighbors H v₁, IsGoodPair H v₁ w)
    (hinj : Function.Injective ![v₁, v₂, v₃, v₄, v₅])
    (hinc : H.incEdges v₁ = {{v₁, v₂, v₃}, {v₁, v₂, v₅}, {v₁, v₃, v₄}})
    {e₄ e₅ : Finset V} (he₄ : e₄ ∈ H.edges) (he₅ : e₅ ∈ H.edges) (hn₄ : v₁ ∉ e₄)
    (hn₅ : v₁ ∉ e₅) (he₄₅ : e₄ ≠ e₅) (m₄₂ : v₂ ∈ e₄) (m₄₄ : v₄ ∈ e₄)
    (m₅₃ : v₃ ∈ e₅) (m₅₄ : v₄ ∈ e₅) : HasTightCycle5On H v₁ v₂ v₅ v₄ v₃ := by
  have hne : ∀ i j : Fin 5, (h : i ≠ j := by decide) →
      ![v₁, v₂, v₃, v₄, v₅] i ≠ ![v₁, v₂, v₃, v₄, v₅] j := fun _ _ h ↦ hinj.ne h
  have h₁₂ : v₁ ≠ v₂ := hne 0 1; have h₁₃ : v₁ ≠ v₃ := hne 0 2
  have h₁₄ : v₁ ≠ v₄ := hne 0 3; have h₁₅ : v₁ ≠ v₅ := hne 0 4
  have h₂₃ : v₂ ≠ v₃ := hne 1 2; have h₂₄ : v₂ ≠ v₄ := hne 1 3
  have h₂₅ : v₂ ≠ v₅ := hne 1 4; have h₃₄ : v₃ ≠ v₄ := hne 2 3
  have h₃₅ : v₃ ≠ v₅ := hne 2 4; have h₄₅ : v₄ ≠ v₅ := hne 3 4
  have he₁_inc : {v₁, v₂, v₃} ∈ H.incEdges v₁ := hinc ▸ by simp
  have he₂_inc : {v₁, v₂, v₅} ∈ H.incEdges v₁ := hinc ▸ by simp
  have he₃_inc : {v₁, v₃, v₄} ∈ H.incEdges v₁ := hinc ▸ by simp
  have he₁ := (mem_incEdges_iff.mp he₁_inc).1; have he₂ := (mem_incEdges_iff.mp he₂_inc).1
  have he₃ := (mem_incEdges_iff.mp he₃_inc).1
  have hd₁₂ : ({v₁, v₂, v₃} : Finset V) ≠ {v₁, v₂, v₅} :=
    triple_ne_of_notMem (by simp) h₁₃.symm h₂₃.symm h₃₅
  have hd₁₃ : ({v₁, v₂, v₃} : Finset V) ≠ {v₁, v₃, v₄} :=
    triple_ne_of_notMem (by simp) h₁₂.symm h₂₃ h₂₄
  have hd₂₃ : ({v₁, v₂, v₅} : Finset V) ≠ {v₁, v₃, v₄} :=
    triple_ne_of_notMem (by simp) h₁₅.symm h₃₅.symm h₄₅.symm
  have hN_sub : incNeighbors H v₁ ⊆ {v₂, v₃, v₄, v₅} := fun _ hz ↦ by
    have hm := incNeighbors_subset_of_incEdges_triples hinc hz
    simp only [mem_insert, mem_singleton] at hm ⊢
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  rcases isGoodPair_iff.mp
    (hnei v₂ (mem_incNeighbors_iff.mpr ⟨h₁₂.symm, {v₁, v₂, v₃}, he₁, by simp, by simp⟩))
    with ⟨b₁₂, hb0, hb1⟩
  have hc₃ := (fact1_part1_mem_berges_and_core hfree b₁₂
    (hb0 ▸ hb1 ▸ mem_pairNeighbors_iff.mpr ⟨h₁₂, h₁₃.symm, h₂₃.symm, he₁⟩)).2
  have hc₅ := (fact1_part1_mem_berges_and_core hfree b₁₂
    (hb0 ▸ hb1 ▸ mem_pairNeighbors_iff.mpr ⟨h₁₂, h₁₅.symm, h₂₅.symm, he₂⟩)).2
  rcases (show ∃ b : BergeCopy bergeK4MinusEdge H,
      b.toVert 0 = v₁ ∧ b.toVert 1 = v₂ ∧ b.toVert 2 = v₃ ∧ b.toVert 3 = v₅ by
    rcases hc₃ with h32 | h33 <;> rcases hc₅ with h52 | h53
    · exact absurd (h32.trans h52.symm) h₃₅
    · exact ⟨b₁₂, hb0, hb1, h32.symm, h53.symm⟩
    · rcases bergeK4MinusSwap23_verts b₁₂ with ⟨s0, s1, s2, s3⟩
      exact ⟨bergeK4MinusSwap23 b₁₂, s0.trans hb0, s1.trans hb1,
        s2.trans h33.symm, s3.trans h52.symm⟩
    · exact absurd (h33.trans h53.symm) h₃₅) with ⟨b, b0, b1, b2, b3⟩
  have eq_125 : ∀ {e : Finset V}, e ∈ H.edges → v₁ ∈ e → v₅ ∈ e → e = {v₁, v₂, v₅} :=
    fun {e} heH m1 m5 ↦ by
      have hm := hinc ▸ mem_incEdges_iff.mpr ⟨heH, m1⟩; simp only [mem_insert, mem_singleton] at hm
      rcases hm with rfl | rfl | rfl
      · simp [h₁₅.symm, h₂₅.symm, h₃₅.symm] at m5
      · rfl
      · simp [h₁₅.symm, h₃₅.symm, h₄₅.symm] at m5
  have h03_eq : (b.toEdge (k4ME 0 3)).1 = {v₁, v₂, v₅} :=
    eq_125 (b.toEdge _).2 (b0 ▸ bMemL b 0 3) (b3 ▸ bMemR b 0 3)
  set e₆ := (b.toEdge (k4ME 1 3)).1; set e₇ := (b.toEdge (k4ME 2 3)).1
  have hn₆ : v₁ ∉ e₆ := fun hm ↦ (bENe b (k4ME 1 3) (k4ME 0 3))
    ((eq_125 (b.toEdge _).2 hm (b3 ▸ bMemR b 1 3)).trans h03_eq.symm)
  have hn₇ : v₁ ∉ e₇ := fun hm ↦ (bENe b (k4ME 2 3) (k4ME 0 3))
    ((eq_125 (b.toEdge _).2 hm (b3 ▸ bMemR b 2 3)).trans h03_eq.symm)
  rcases k4Minus_with_v1_in_core hfree (hlink v₃ v₄ (mem_linkPairs_iff.mpr ⟨h₃₄, h₁₃.symm, h₁₄.symm,
    he₃⟩)) (mem_pairNeighbors_iff.mpr ⟨h₃₄, h₁₃, h₁₄, set3_rot v₁ v₃ v₄ ▸ he₃⟩) with
    ⟨b₃₄, b34_0, b34_1, b34_2⟩
  rcases k4Minus_outside_edges_of_deg_three hdeg b₃₄ b34_2 with ⟨hu_nei, hn₈, hn₉, he₈₉⟩
  set u := b₃₄.toVert 3; set e₈ := (b₃₄.toEdge (k4ME 0 3)).1; set e₉ := (b₃₄.toEdge (k4ME 1 3)).1
  have m₈₃ : v₃ ∈ e₈ := b34_0 ▸ bMemL b₃₄ 0 3; have m₈u : u ∈ e₈ := bMemR b₃₄ 0 3
  have m₉₄ : v₄ ∈ e₉ := b34_1 ▸ bMemL b₃₄ 1 3; have m₉u : u ∈ e₉ := bMemR b₃₄ 1 3
  have hu_mem : u = v₂ ∨ u = v₅ := by
    have hm := hN_sub hu_nei; simp only [mem_insert, mem_singleton] at hm
    rcases hm with h | h | h | h
    · exact Or.inl h
    · exact absurd (h.trans b34_0.symm) (bVNe b₃₄ 3 0)
    · exact absurd (h.trans b34_1.symm) (bVNe b₃₄ 3 1)
    · exact Or.inr h
  rcases hu_mem with hu₂ | hu₅
  · rw [hu₂] at m₈u
    have hv₄_e₈ : v₄ ∈ e₈ := by
      rcases coll_three_outside hfree h₁₂ h₁₃ h₁₄ h₂₃ h₂₄ h₃₄ he₂_inc he₁_inc he₃_inc hd₁₂.symm
        hd₂₃ hd₁₃ (by simp) (by simp) (by simp) (b₃₄.toEdge _).2 he₄ he₅ hn₈ hn₄ hn₅ m₈u m₈₃
        m₄₂ m₄₄ m₅₃ m₅₄ with h | h | h
      · exact (show e₈ = e₄ from h) ▸ m₄₄
      · exact (show e₈ = e₅ from h) ▸ m₅₄
      · exact absurd h he₄₅
    have hv₅_e₈ : v₅ ∈ e₈ := by
      rcases coll_three_outside hfree h₁₂ h₁₃ h₁₅ h₂₃ h₂₅ h₃₅ he₁_inc he₃_inc he₂_inc hd₁₃ hd₁₂
        hd₂₃.symm (by simp) (by simp) (by simp) (b₃₄.toEdge _).2 (b.toEdge _).2 (b.toEdge _).2
        hn₈ hn₆ hn₇ m₈u m₈₃ (b1 ▸ bMemL b 1 3) (b3 ▸ bMemR b 1 3) (b2 ▸ bMemL b 2 3)
        (b3 ▸ bMemR b 2 3) with h | h | h
      · exact (show e₈ = e₆ from h) ▸ b3 ▸ bMemR b 1 3
      · exact (show e₈ = e₇ from h) ▸ b3 ▸ bMemR b 2 3
      · exact absurd h (bENe b (k4ME 1 3) (k4ME 2 3))
    have hcard4 : #({v₂, v₃, v₄, v₅} : Finset V) = 4 := by
      rw [card_insert_of_notMem (by simp [h₂₃, h₂₄, h₂₅]), card_triple_eq h₃₄ h₃₅ h₄₅]
    have hle := card_le_card (fun _ hx ↦ by
      simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> assumption : {v₂, v₃, v₄, v₅} ⊆ e₈)
    rw [H.edge_card e₈ (b₃₄.toEdge _).2, hcard4] at hle; omega
  · rw [hu₅] at m₈u m₉u
    have he₂₄₅ : {v₂, v₅, v₄} ∈ H.edges := by
      rcases coll_three_outside hfree h₁₂ h₁₄ h₁₅ h₂₄ h₂₅ h₄₅ he₁_inc he₃_inc he₂_inc hd₁₃ hd₁₂
        hd₂₃.symm (by simp) (by simp) (by simp) he₄ (b.toEdge _).2 (b₃₄.toEdge _).2 hn₄ hn₆ hn₉
        m₄₂ m₄₄ (b1 ▸ bMemL b 1 3) (b3 ▸ bMemR b 1 3) m₉₄ m₉u with hEq | hEq | hEq
      · exact edge_eq_triple_of_mem he₄ h₂₅ h₂₄ h₄₅.symm m₄₂ (hEq ▸ b3 ▸ bMemR b 1 3) m₄₄ ▸ he₄
      · exact edge_eq_triple_of_mem he₄ h₂₅ h₂₄ h₄₅.symm m₄₂ (hEq ▸ m₉u) m₄₄ ▸ he₄
      · exact (edge_eq_triple_of_mem (b.toEdge (k4ME 1 3)).2 h₂₅ h₂₄ h₄₅.symm
          (b1 ▸ bMemL b 1 3) (b3 ▸ bMemR b 1 3)
          ((show (b.toEdge (k4ME 1 3)).1 = e₉ from hEq) ▸ m₉₄)) ▸
          (b.toEdge (k4ME 1 3)).2
    have he₃₄₅ : {v₅, v₄, v₃} ∈ H.edges := by
      rcases coll_three_outside hfree h₁₃ h₁₄ h₁₅ h₃₄ h₃₅ h₄₅ he₁_inc he₃_inc he₂_inc hd₁₃ hd₁₂
        hd₂₃.symm (by simp) (by simp) (by simp) he₅ (b₃₄.toEdge _).2 (b₃₄.toEdge _).2 hn₅ hn₈ hn₉
        m₅₃ m₅₄ m₈₃ m₈u m₉₄ m₉u with hEq | hEq | hEq
      · exact edge_eq_triple_of_mem he₅ h₄₅.symm h₃₅.symm h₃₄.symm (hEq ▸ m₈u) m₅₄ m₅₃ ▸ he₅
      · exact edge_eq_triple_of_mem he₅ h₄₅.symm h₃₅.symm h₃₄.symm (hEq ▸ m₉u) m₅₄ m₅₃ ▸ he₅
      · exact absurd hEq he₈₉
    have hperm : ![v₁, v₂, v₅, v₄, v₃] = ![v₁, v₂, v₃, v₄, v₅] ∘ ![0, 1, 4, 3, 2] := by
      ext i; fin_cases i <;> rfl
    exact hasTightCycle5On_iff.mpr
      ⟨hperm ▸ hinj.comp (by decide : Function.Injective (![0, 1, 4, 3, 2] : Fin 5 → Fin 5)),
        he₂, he₂₄₅, he₃₄₅, set3_rev v₁ v₃ v₄ ▸ he₃, set3_rot v₂ v₃ v₁ ▸ set3_rot v₁ v₂ v₃ ▸ he₁⟩

private def shareOutside (v₁ : V) (g h : Finset V) : Prop := ∃ u : V, u ≠ v₁ ∧ u ∈ g ∧ u ∈ h

private lemma lem1_handle_path [DecidableEq V] {H : UniformHypergraph 3 V}
    (hfree : H.IsBergeFree bergeK4Graph) {v₁ : V} (hdeg : H.degree v₁ = 3)
    (hlink : ∀ x y, s(x, y) ∈ linkPairs H v₁ → IsGoodPair H x y)
    (hnei : ∀ w ∈ incNeighbors H v₁, IsGoodPair H v₁ w)
    {e₁ e₂ e₃ : Finset V} (hEq : H.incEdges v₁ = {e₁, e₂, e₃})
    (h12 : shareOutside v₁ e₁ e₂) (h13 : shareOutside v₁ e₁ e₃)
    (hno23 : ¬ shareOutside v₁ e₂ e₃) : ∃ v₂ v₃ v₄ v₅ : V, HasTightCycle5On H v₁ v₂ v₃ v₄ v₅ := by
  rcases h12 with ⟨v₂, hv₂₁, m12_1, m12_2⟩; rcases h13 with ⟨v₃, hv₃₁, m13_1, m13_3⟩
  rcases mem_incEdges_iff.mp (hEq ▸ by simp : e₁ ∈ H.incEdges v₁) with ⟨he₁H, hv₁e₁⟩
  rcases mem_incEdges_iff.mp (hEq ▸ by simp : e₂ ∈ H.incEdges v₁) with ⟨he₂H, hv₁e₂⟩
  rcases mem_incEdges_iff.mp (hEq ▸ by simp : e₃ ∈ H.incEdges v₁) with ⟨he₃H, hv₁e₃⟩
  have hv₂₃ : v₂ ≠ v₃ := fun h ↦ hno23 ⟨v₂, hv₂₁, m12_2, h ▸ m13_3⟩
  have he₁_eq := edge_eq_triple_of_mem he₁H hv₂₁.symm hv₃₁.symm hv₂₃ hv₁e₁ m12_1 m13_1
  rcases edge_split_third he₂H hv₂₁.symm hv₁e₂ m12_2 with ⟨v₅, hv₅₁, hv₅₂, m₅_e₂, he₂_eq⟩
  rcases edge_split_third he₃H hv₃₁.symm hv₁e₃ m13_3 with ⟨v₄, hv₄₁, hv₄₃, m₄_e₃, he₃_eq⟩
  have hv₅₃ : v₅ ≠ v₃ := fun h ↦ hno23 ⟨v₃, hv₃₁, h ▸ m₅_e₂, m13_3⟩
  have hv₄₂ : v₄ ≠ v₂ := fun h ↦ hno23 ⟨v₂, hv₂₁, m12_2, h ▸ m₄_e₃⟩
  have hv₄₅ : v₄ ≠ v₅ := fun h ↦ hno23 ⟨v₄, hv₄₁, h ▸ m₅_e₂, m₄_e₃⟩
  have hinj : Function.Injective ![v₁, v₂, v₃, v₄, v₅] := fun i j h ↦ by
    fin_cases i <;> fin_cases j <;> first | rfl |
      simp [hv₂₁, hv₃₁, hv₄₁, hv₅₁, hv₂₃, hv₄₂, hv₅₂, hv₄₃, hv₅₃, hv₄₅, hv₂₁.symm, hv₃₁.symm,
        hv₄₁.symm, hv₅₁.symm, hv₂₃.symm, hv₄₂.symm, hv₅₂.symm, hv₄₃.symm, hv₅₃.symm, hv₄₅.symm] at h
  have hinc' : H.incEdges v₁ = {{v₁, v₂, v₃}, {v₁, v₂, v₅}, {v₁, v₃, v₄}} := by
    rwa [he₁_eq, he₂_eq, he₃_eq]
  have hv₁₂₃H : {v₁, v₂, v₃} ∈ H.edges := by rwa [he₁_eq]
  rcases k4Minus_with_v1_in_core hfree (hlink v₂ v₃ (mem_linkPairs_iff.mpr ⟨hv₂₃, hv₂₁, hv₃₁,
    hv₁₂₃H⟩)) (mem_pairNeighbors_iff.mpr ⟨hv₂₃, hv₂₁.symm, hv₃₁.symm, set3_rot v₁ v₂ v₃ ▸ hv₁₂₃H⟩)
    with ⟨b₂₃, b0, b1, b2⟩
  rcases k4Minus_outside_edges_of_deg_three hdeg b₂₃ b2 with ⟨hw_nei, hn4, hn₅, hne45⟩
  have hw_mem := incNeighbors_subset_of_incEdges_triples hinc' hw_nei
  simp only [mem_insert, mem_singleton, b0 ▸ bVNe b₂₃ 3 0, b1 ▸ bVNe b₂₃ 3 1, false_or] at hw_mem
  rcases hw_mem with hw₅ | hw₄
  · have hinc_swap : H.incEdges v₁ = {{v₁, v₃, v₂}, {v₁, v₃, v₄}, {v₁, v₂, v₅}} := by
      rw [hinc', set3_swap23 v₁ v₂ v₃]; exact congrArg (insert _) (Finset.pair_comm _ _)
    have hperm : ![v₁, v₃, v₂, v₅, v₄] = ![v₁, v₂, v₃, v₄, v₅] ∘ ![0, 2, 1, 4, 3] := by
      ext i; fin_cases i <;> rfl
    exact ⟨v₃, v₄, v₅, v₂, lem1_path_finish hfree hdeg hlink hnei
      (hperm ▸ hinj.comp (by decide : Function.Injective (![0, 2, 1, 4, 3] : Fin 5 → Fin 5)))
      hinc_swap (b₂₃.toEdge (k4ME 1 3)).2 (b₂₃.toEdge (k4ME 0 3)).2 hn₅ hn4 hne45.symm
      (b1 ▸ bMemL b₂₃ 1 3) (hw₅ ▸ bMemR b₂₃ 1 3) (b0 ▸ bMemL b₂₃ 0 3) (hw₅ ▸ bMemR b₂₃ 0 3)⟩
  · exact ⟨v₂, v₅, v₄, v₃, lem1_path_finish hfree hdeg hlink hnei hinj hinc'
      (b₂₃.toEdge (k4ME 0 3)).2 (b₂₃.toEdge (k4ME 1 3)).2 hn4 hn₅ hne45
      (b0 ▸ bMemL b₂₃ 0 3) (hw₄ ▸ bMemR b₂₃ 0 3) (b1 ▸ bMemL b₂₃ 1 3) (hw₄ ▸ bMemR b₂₃ 1 3)⟩

private lemma lem1_triangle_contra [DecidableEq V] {H : UniformHypergraph 3 V}
    (hfree : H.IsBergeFree bergeK4Graph) {v₁ : V} (hdeg : H.degree v₁ = 3)
    (hlink : ∀ x y, s(x, y) ∈ linkPairs H v₁ → IsGoodPair H x y)
    (hnei : ∀ w ∈ incNeighbors H v₁, IsGoodPair H v₁ w)
    {f₁ f₂ f₃ : Finset V} (hinc_f : H.incEdges v₁ = {f₁, f₂, f₃})
    (hf₁₂ : f₁ ≠ f₂) (hf₁₃ : f₁ ≠ f₃) (hf₂₃ : f₂ ≠ f₃)
    (h12 : shareOutside v₁ f₁ f₂) (h13 : shareOutside v₁ f₁ f₃)
    (h23 : shareOutside v₁ f₂ f₃) : False := by
  rcases mem_incEdges_iff.mp (hinc_f ▸ by simp : f₁ ∈ H.incEdges v₁) with ⟨hf₁H, hv₁₁⟩
  rcases mem_incEdges_iff.mp (hinc_f ▸ by simp : f₂ ∈ H.incEdges v₁) with ⟨hf₂H, hv₁₂⟩
  rcases mem_incEdges_iff.mp (hinc_f ▸ by simp : f₃ ∈ H.incEdges v₁) with ⟨hf₃H, hv₁₃⟩
  have not_all3 : ∀ u : V, u ≠ v₁ → ¬ (u ∈ f₁ ∧ u ∈ f₂ ∧ u ∈ f₃) := by
    rintro u hu₁ ⟨m1, m2, m3⟩
    have hcod := (fact1_part1_pairNeighbors_card_le_two hfree
      (hnei u (mem_incNeighbors_iff.mpr ⟨hu₁, f₁, hf₁H, hv₁₁, m1⟩))).2
    have h3 : 3 ≤ H.codegree {v₁, u} := by
      rw [codegree_def]
      exact (card_triple_eq hf₁₂ hf₁₃ hf₂₃).symm.le.trans (card_le_card fun _ he ↦ by
        simp only [mem_insert, mem_singleton] at he; rcases he with rfl | rfl | rfl <;>
          exact mem_filter.mpr ⟨‹_›, fun _ hz ↦ by
            simp only [mem_insert, mem_singleton] at hz; rcases hz with rfl | rfl <;> assumption⟩)
    omega
  rcases h12 with ⟨a, ha₁, ma1, ma2⟩; rcases h13 with ⟨b, hb₁, mb1, mb3⟩
  rcases h23 with ⟨c, hc₁, mc2, mc3⟩
  have hab : a ≠ b := fun h ↦ not_all3 a ha₁ ⟨ma1, ma2, h ▸ mb3⟩
  have hac : a ≠ c := fun h ↦ not_all3 a ha₁ ⟨ma1, ma2, h ▸ mc3⟩
  have hbc : b ≠ c := fun h ↦ not_all3 b hb₁ ⟨mb1, h ▸ mc2, mb3⟩
  have hf₁_eq := edge_eq_triple_of_mem hf₁H ha₁.symm hb₁.symm hab hv₁₁ ma1 mb1
  have hf₂_eq := edge_eq_triple_of_mem hf₂H ha₁.symm hc₁.symm hac hv₁₂ ma2 mc2
  have hf₃_eq := edge_eq_triple_of_mem hf₃H hb₁.symm hc₁.symm hbc hv₁₃ mb3 mc3
  have hinc_abc : H.incEdges v₁ = {{v₁, a, b}, {v₁, a, c}, {v₁, b, c}} := by
    rwa [hf₁_eq, hf₂_eq, hf₃_eq]
  have hN_tri : incNeighbors H v₁ ⊆ {a, b, c} := fun _ hz ↦ by
    have hm := incNeighbors_subset_of_incEdges_triples hinc_abc hz
    simp only [mem_insert, mem_singleton] at hm ⊢
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  have hvabH : {v₁, a, b} ∈ H.edges := by rwa [hf₁_eq]
  rcases k4Minus_with_v1_in_core hfree (hlink a b (mem_linkPairs_iff.mpr ⟨hab, ha₁, hb₁, hvabH⟩))
    (mem_pairNeighbors_iff.mpr ⟨hab, ha₁.symm, hb₁.symm, set3_rot v₁ a b ▸ hvabH⟩) with
    ⟨bab, bab0, bab1, bab2⟩
  rcases k4Minus_outside_edges_of_deg_three hdeg bab bab2 with ⟨hc_nei, hn_e4, hn_e5, hne_45⟩
  have hb3_c : bab.toVert 3 = c := by
    have hm := hN_tri hc_nei
    simp only [mem_insert, mem_singleton, bab0 ▸ bVNe bab 3 0, bab1 ▸ bVNe bab 3 1, false_or] at hm
    exact hm
  have eq_abc_of_outside : ∀ {x : V} {g : Finset V}, x = a ∨ x = b →
      g ∈ H.edges → v₁ ∉ g → x ∈ g → c ∈ g → g = {a, b, c} := fun {x g} hxab hgH hnv₁ hxg hcg ↦ by
    have hxc : x ≠ c := hxab.elim (· ▸ hac) (· ▸ hbc)
    have hx₁ : x ≠ v₁ := hxab.elim (· ▸ ha₁) (· ▸ hb₁)
    have hvxc_H : {v₁, x, c} ∈ H.edges :=
      hxab.elim (fun h ↦ h ▸ hf₂_eq.symm ▸ hf₂H) (fun h ↦ h ▸ hf₃_eq.symm ▸ hf₃H)
    rcases edge_split_third hgH hxc hxg hcg with ⟨u, hux, huc, hug, hg_eq⟩
    rcases k4Minus_with_v1_in_core hfree (hlink x c (mem_linkPairs_iff.mpr ⟨hxc, hx₁, hc₁, hvxc_H⟩))
      (mem_pairNeighbors_iff.mpr ⟨hxc, hx₁.symm, hc₁.symm, set3_rot v₁ x c ▸ hvxc_H⟩) with
      ⟨bxc, bx0, bx1, bx2⟩
    rcases (fact1_part1_mem_berges_and_core hfree bxc (bx0 ▸ bx1 ▸
      mem_pairNeighbors_iff.mpr ⟨hxc, hux, huc, hg_eq ▸ hgH⟩)).2 with hu2 | hu3
    · exact absurd (hu2.trans bx2) (fun h ↦ hnv₁ (h ▸ hug))
    · have hu_abc := hN_tri (hu3 ▸ (k4Minus_outside_edges_of_deg_three hdeg bxc bx2).1)
      rw [← hg_eq]; rcases hxab with rfl | rfl
      · simp only [mem_insert, mem_singleton, hux, huc, or_false, false_or] at hu_abc
        rw [hu_abc, set3_swap23]
      · simp only [mem_insert, mem_singleton, hux, huc, or_false] at hu_abc
        rw [hu_abc]; ext z; simp [or_comm, or_left_comm]
  exact hne_45 ((eq_abc_of_outside (Or.inl rfl) (bab.toEdge (k4ME 0 3)).2 hn_e4
    (bab0 ▸ bMemL bab 0 3) (hb3_c ▸ bMemR bab 0 3)).trans
    (eq_abc_of_outside (Or.inr rfl) (bab.toEdge (k4ME 1 3)).2 hn_e5
      (bab1 ▸ bMemL bab 1 3) (hb3_c ▸ bMemR bab 1 3)).symm)

/-- **Tight $5$-cycle forcing lemma** (general form): in a Berge-$K_4$-free $3$-graph `H`, if
`H.degree v₁ = 3`, every link pair in `linkPairs H v₁` is good, and `(v₁, w)` is good for every
neighbor `w ∈ incNeighbors H v₁`, then `H` contains a tight $5$-cycle on `5` vertices including
`v₁`. -/
theorem lem1_tight_C5_aux [DecidableEq V] {H : UniformHypergraph 3 V}
    (hfree : H.IsBergeFree bergeK4Graph) {v₁ : V} (hdeg : H.degree v₁ = 3)
    (hlink : ∀ x y, s(x, y) ∈ linkPairs H v₁ → IsGoodPair H x y)
    (hnei : ∀ w ∈ incNeighbors H v₁, IsGoodPair H v₁ w) :
    ∃ v₂ v₃ v₄ v₅ : V,
      (tightCycle 3 5 (by decide)).Embeds (H.induce {v₁, v₂, v₃, v₄, v₅}) ∧
        HasTightCycle5On H v₁ v₂ v₃ v₄ v₅ := by
  suffices hex : ∃ v₂ v₃ v₄ v₅ : V, HasTightCycle5On H v₁ v₂ v₃ v₄ v₅ by
    rcases hex with ⟨v₂, v₃, v₄, v₅, hC⟩; exact ⟨v₂, v₃, v₄, v₅, hC.embeds_induce, hC⟩
  rcases card_eq_three.mp (degree_def H v₁ ▸ hdeg) with ⟨f₁, f₂, f₃, hf₁₂, hf₁₃, hf₂₃, hinc_f⟩
  have share_of_three : ∀ {g₁ g₂ g₃ : Finset V}, H.incEdges v₁ = {g₁, g₂, g₃} →
      shareOutside v₁ g₁ g₂ ∨ shareOutside v₁ g₁ g₃ := fun {g₁ _ _} hEq ↦ by
    rcases mem_incEdges_iff.mp (hEq ▸ by simp : g₁ ∈ H.incEdges v₁) with ⟨hg₁H, hv₁g₁⟩
    rcases edge_split_pair hg₁H hv₁g₁ with ⟨x, y, hxy, hx₁, hy₁, hg₁_eq⟩
    have hvxyH : {v₁, x, y} ∈ H.edges := by rwa [hg₁_eq]
    rcases k4Minus_with_v1_in_core hfree (hlink x y (mem_linkPairs_iff.mpr ⟨hxy, hx₁, hy₁, hvxyH⟩))
      (mem_pairNeighbors_iff.mpr ⟨hxy, hx₁.symm, hy₁.symm, set3_rot v₁ x y ▸ hvxyH⟩) with
      ⟨b, b0, b1, b2⟩
    have e02_inc := b2 ▸ bIncR b 0 2; have e12_inc := b2 ▸ bIncR b 1 2
    rw [hEq] at e02_inc e12_inc; simp only [mem_insert, mem_singleton] at e02_inc e12_inc
    have mxg : x ∈ g₁ := by rw [← hg₁_eq]; simp
    have myg : y ∈ g₁ := by rw [← hg₁_eq]; simp
    rcases e02_inc with h0 | h0 | h0
    · rcases e12_inc with h1 | h1 | h1
      · exact absurd (h0.trans h1.symm) (bENe b (k4ME 0 2) (k4ME 1 2))
      · exact Or.inl ⟨y, hy₁, myg, h1 ▸ b1 ▸ bMemL b 1 2⟩
      · exact Or.inr ⟨y, hy₁, myg, h1 ▸ b1 ▸ bMemL b 1 2⟩
    · exact Or.inl ⟨x, hx₁, mxg, h0 ▸ b0 ▸ bMemL b 0 2⟩
    · exact Or.inr ⟨x, hx₁, mxg, h0 ▸ b0 ▸ bMemL b 0 2⟩
  have symm_share : ∀ {g h : Finset V}, shareOutside v₁ g h ↔ shareOutside v₁ h g :=
    ⟨fun ⟨u, hu, hg, hh⟩ ↦ ⟨u, hu, hh, hg⟩, fun ⟨u, hu, hh, hg⟩ ↦ ⟨u, hu, hg, hh⟩⟩
  have s1 := share_of_three hinc_f
  have s2 := (share_of_three (hinc_f.trans (set3_swap12 f₁ f₂ f₃))).elim
    (Or.inl ∘ symm_share.mp) Or.inr
  have s3 := (share_of_three (hinc_f.trans ((set3_rot f₁ f₂ f₃).trans (set3_rot f₂ f₃ f₁)))).imp
    symm_share.mp symm_share.mp
  by_cases h12 : shareOutside v₁ f₁ f₂ <;> by_cases h13 : shareOutside v₁ f₁ f₃ <;>
    by_cases h23 : shareOutside v₁ f₂ f₃
  · exact False.elim (lem1_triangle_contra hfree hdeg hlink hnei hinc_f hf₁₂ hf₁₃ hf₂₃ h12 h13 h23)
  · exact lem1_handle_path hfree hdeg hlink hnei hinc_f h12 h13 h23
  · exact lem1_handle_path hfree hdeg hlink hnei (hinc_f.trans (set3_swap12 f₁ f₂ f₃))
      (symm_share.mp h12) h23 h13
  · exact False.elim (s3.elim h13 h23)
  · exact lem1_handle_path hfree hdeg hlink hnei
      (hinc_f.trans ((set3_rot f₁ f₂ f₃).trans (set3_rot f₂ f₃ f₁)))
      (symm_share.mp h13) (symm_share.mp h23) h12
  · exact False.elim (s2.elim h12 h23)
  · exact False.elim (s1.elim h12 h13)
  · exact False.elim (s1.elim h12 h13)

/-- **Tight $5$-cycle forcing lemma** on `Fin n`: in a Berge-$K_4$-saturated $3$-graph `H` on
`Fin n`, if `H.degree v₁ = 3`, every link pair in `linkPairs H v₁` is good, and `(v₁, w)` is good
for every neighbor `w ∈ incNeighbors H v₁`, then `tightCycle 3 5` embeds into
`H.induce {v₁, v₂, v₃, v₄, v₅}` for some four vertices `v₂, v₃, v₄, v₅ : Fin n` (generalizing the
paper's statement by dropping the redundant `5 ≤ n` and edge-minimality hypotheses). -/
theorem lem1_tight_C5 {n : ℕ} {H : UniformHypergraph 3 (Fin n)}
    (hsat : H.IsBergeSaturated bergeK4Graph) {v₁ : Fin n} (hdeg : H.degree v₁ = 3)
    (hlink : ∀ x y, s(x, y) ∈ linkPairs H v₁ → IsGoodPair H x y)
    (hnei : ∀ w ∈ incNeighbors H v₁, IsGoodPair H v₁ w) :
    ∃ v₂ v₃ v₄ v₅ : Fin n,
      (tightCycle 3 5 (by decide)).Embeds (H.induce {v₁, v₂, v₃, v₄, v₅}) :=
  let ⟨v₂, v₃, v₄, v₅, hemb, _⟩ :=
    lem1_tight_C5_aux (isBergeSaturated_iff.mp hsat).1 hdeg hlink hnei
  ⟨v₂, v₃, v₄, v₅, hemb⟩

end TightCycle5

end Papers.arxiv_2601_18455
