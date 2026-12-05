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

import Mathlib.Tactic.FinCases

/-!
# Gadget $\mathcal{T}$ Attachment Operations

This module defines the $2$-edge attachment gadget $\mathcal{T}$ (`addT`, `CanAddT`, `addTCopies`,
`addTTwoPairs`) for $3$-uniform hypergraphs (`arXiv:2601.18455v1`), together with hyperedge
cardinalities, vertex degree formulas, and inductive attachment isomorphisms under standard Lean
axioms.

## Main declarations

- **Single & multi-copy attachments**: `Papers.arxiv_2601_18455.addT`,
  `Papers.arxiv_2601_18455.CanAddT`, `Papers.arxiv_2601_18455.addTCopies`,
  `Papers.arxiv_2601_18455.addTTwoPairs`.
- **Cardinalities & degrees**: `Papers.arxiv_2601_18455.card_edges_addT`,
  `Papers.arxiv_2601_18455.card_edges_addTCopies`,
  `Papers.arxiv_2601_18455.card_edges_addTTwoPairs`,
  `Papers.arxiv_2601_18455.degree_addT_inr`,
  `Papers.arxiv_2601_18455.degree_addTCopies_inr`,
  `Papers.arxiv_2601_18455.degree_addTCopies_inl_left`,
  `Papers.arxiv_2601_18455.degree_addTCopies_inl_right`,
  `Papers.arxiv_2601_18455.degree_addTCopies_inl_of_ne`,
  `Papers.arxiv_2601_18455.degree_addTTwoPairs_inr`.
- **Structural isomorphisms**: `Papers.arxiv_2601_18455.canAddT_iso_iff`,
  `Papers.arxiv_2601_18455.addTCopiesZeroIso`,
  `Papers.arxiv_2601_18455.addTCopiesOneIso`,
  `Papers.arxiv_2601_18455.addTCopiesSuccIso`.

## Source correspondence

- `saturation_numbers_for_Berge_K4-260126.tex`, Section 2 (Upper bound, gadget $\mathcal{T}$):
  `addT`, `CanAddT`, `addTCopies`, `addTTwoPairs`.
-/

public section

namespace Papers.arxiv_2601_18455

open Finset TauCeti TauCeti.UniformHypergraph

section GadgetT

variable {V V' : Type*} [DecidableEq V]

private lemma card_gadgetTEdge (u : V) :
    #({Sum.inl u, Sum.inr 0, Sum.inr 1} : Finset (V ⊕ Fin 2)) = 3 := by
  rw [card_insert_of_notMem (by simp), card_pair (by simp)]

/-- Attach one copy of the gadget $\mathcal{T}$ on `(u, v)` (`u ≠ v`) to `H`, adding two new
vertices `Sum.inr 0, Sum.inr 1` and two hyperedges `{inl u, inr 0, inr 1}` and
`{inl v, inr 0, inr 1}`. -/
def addT (H : UniformHypergraph 3 V) (u v : V) (_huv : u ≠ v) :
    UniformHypergraph 3 (V ⊕ Fin 2) where
  edges := (H.mapEmb Function.Embedding.inl).edges ∪
    {{Sum.inl u, Sum.inr 0, Sum.inr 1}, {Sum.inl v, Sum.inr 0, Sum.inr 1}}
  edge_card e he := by
    rcases mem_union.mp he with heH | heT
    · exact (H.mapEmb Function.Embedding.inl).edge_card e heH
    · rcases mem_insert.mp heT with rfl | hsingle
      · exact card_gadgetTEdge u
      · rw [mem_singleton.mp hsingle]; exact card_gadgetTEdge v

/-- Definitional unfolding of `(addT H u v huv).edges`. -/
lemma addT_def (H : UniformHypergraph 3 V) (u v : V) (huv : u ≠ v) :
    (addT H u v huv).edges = (H.mapEmb Function.Embedding.inl).edges ∪
      {{Sum.inl u, Sum.inr 0, Sum.inr 1}, {Sum.inl v, Sum.inr 0, Sum.inr 1}} := by rfl

/-- Membership characterization of `(addT H u v huv).edges`. -/
@[simp, grind =] lemma mem_addT_edges_iff {H : UniformHypergraph 3 V} {u v : V} (huv : u ≠ v)
    {e : Finset (V ⊕ Fin 2)} :
    e ∈ (addT H u v huv).edges ↔
      (∃ e₀ ∈ H.edges, e₀.map Function.Embedding.inl = e) ∨
        e = {Sum.inl u, Sum.inr 0, Sum.inr 1} ∨
        e = {Sum.inl v, Sum.inr 0, Sum.inr 1} := by
  simp only [addT_def, mem_union, mem_mapEmb_edges_iff, mem_insert, mem_singleton]

/-- Attaching one copy of $\mathcal{T}$ increases the hyperedge count by `2`. -/
@[simp] theorem card_edges_addT (H : UniformHypergraph 3 V) {u v : V} (huv : u ≠ v) :
    #(addT H u v huv).edges = #H.edges + 2 := by
  have hdisj : Disjoint (H.mapEmb Function.Embedding.inl).edges
      ({{Sum.inl u, Sum.inr 0, Sum.inr 1}, {Sum.inl v, Sum.inr 0, Sum.inr 1}} :
        Finset (Finset (V ⊕ Fin 2))) := by
    refine disjoint_left.mpr fun e heH heT ↦ ?_
    rcases mem_mapEmb_edges_iff.mp heH with ⟨e₀, _, rfl⟩
    have hinr : (Sum.inr 0 : V ⊕ Fin 2) ∈ e₀.map Function.Embedding.inl := by
      rcases mem_insert.mp heT with hEq | hEq
      · rw [hEq]; simp
      · rw [mem_singleton.mp hEq]; simp
    rcases mem_map.mp hinr with ⟨_, _, hcon⟩
    exact Sum.inl_ne_inr hcon
  have hne : ({Sum.inl u, Sum.inr 0, Sum.inr 1} : Finset (V ⊕ Fin 2)) ≠
      {Sum.inl v, Sum.inr 0, Sum.inr 1} := by
    intro hEq
    have hmem : (Sum.inl u : V ⊕ Fin 2) ∈ ({Sum.inl v, Sum.inr 0, Sum.inr 1} : Finset _) :=
      hEq ▸ by simp
    simp only [mem_insert, mem_singleton, Sum.inl.injEq, reduceCtorEq, or_false] at hmem
    exact huv hmem
  rw [addT_def, card_union_of_disjoint hdisj, card_edges_mapEmb, card_pair hne]

/-- The two new leaves of `addT H u v huv` each have degree `2`. -/
@[simp] theorem degree_addT_inr (H : UniformHypergraph 3 V) {u v : V} (huv : u ≠ v) (j : Fin 2) :
    (addT H u v huv).degree (Sum.inr j) = 2 := by
  rw [degree_def, incEdges_def]
  have hfilt : (addT H u v huv).edges.filter (Sum.inr j ∈ ·) =
      {{Sum.inl u, Sum.inr 0, Sum.inr 1}, {Sum.inl v, Sum.inr 0, Sum.inr 1}} := by
    ext e
    simp only [mem_filter, mem_addT_edges_iff]
    constructor
    · rintro ⟨⟨e₀, _, rfl⟩ | rfl | rfl, hj⟩
      · rcases mem_map.mp hj with ⟨_, _, hcon⟩; exact absurd hcon Sum.inl_ne_inr
      · simp
      · simp
    · intro hmem
      simp only [mem_insert, mem_singleton] at hmem
      refine ⟨Or.inr hmem, ?_⟩
      rcases hmem with rfl | rfl <;> fin_cases j <;> simp
  have hne : ({Sum.inl u, Sum.inr 0, Sum.inr 1} : Finset (V ⊕ Fin 2)) ≠
      {Sum.inl v, Sum.inr 0, Sum.inr 1} := by
    intro hEq
    have hmem : (Sum.inl u : V ⊕ Fin 2) ∈ ({Sum.inl v, Sum.inr 0, Sum.inr 1} : Finset _) :=
      hEq ▸ by simp
    simp only [mem_insert, mem_singleton, Sum.inl.injEq, reduceCtorEq, or_false] at hmem
    exact huv hmem
  rw [hfilt, card_pair hne]

/-- Predicate asserting that $\mathcal{T}$ can be added to `H` on `(u, v)`, i.e., `u ≠ v` and
`addT H u v huv` is Berge-$K_4$-saturated. -/
def CanAddT (H : UniformHypergraph 3 V) (u v : V) : Prop :=
  ∃ huv : u ≠ v, (addT H u v huv).IsBergeSaturated bergeK4Graph

/-- Definitional unfolding of `CanAddT H u v`. -/
lemma canAddT_def (H : UniformHypergraph 3 V) (u v : V) :
    CanAddT H u v = ∃ huv : u ≠ v, (addT H u v huv).IsBergeSaturated bergeK4Graph := by rfl

/-- Logical characterization of `CanAddT H u v`. -/
@[grind =] lemma canAddT_iff {H : UniformHypergraph 3 V} {u v : V} :
    CanAddT H u v ↔ ∃ huv : u ≠ v, (addT H u v huv).IsBergeSaturated bergeK4Graph := by rfl

/-- If $\mathcal{T}$ can be added on `(u, v)`, then `u ≠ v`. -/
lemma CanAddT.ne {H : UniformHypergraph 3 V} {u v : V} (h : CanAddT H u v) : u ≠ v :=
  (canAddT_iff.mp h).1

/-- `CanAddT` is symmetric in `(u, v)`. -/
lemma CanAddT.symm {H : UniformHypergraph 3 V} {u v : V} (h : CanAddT H u v) :
    CanAddT H v u := by
  rcases canAddT_iff.mp h with ⟨huv, hsat⟩
  have heq : addT H v u huv.symm = addT H u v huv := by
    ext e; simp [addT_def, pair_comm]
  exact canAddT_iff.mpr ⟨huv.symm, heq ▸ hsat⟩

/-- Symmetry equivalence for `CanAddT`. -/
lemma canAddT_comm {H : UniformHypergraph 3 V} {u v : V} : CanAddT H u v ↔ CanAddT H v u :=
  ⟨CanAddT.symm, CanAddT.symm⟩

/-- Hypergraph isomorphisms preserve `CanAddT`. -/
theorem canAddT_iso_iff [DecidableEq V'] {H₁ : UniformHypergraph 3 V}
    {H₂ : UniformHypergraph 3 V'} (eH : H₁.Iso H₂) {u v : V} :
    CanAddT H₁ u v ↔ CanAddT H₂ (eH u) (eH v) := by
  let φ := Equiv.sumCongr eH.toEquiv (Equiv.refl (Fin 2))
  have hmk : ∀ (huv : u ≠ v),
      (addT H₁ u v huv).Iso (addT H₂ (eH u) (eH v) ((EquivLike.injective eH).ne huv)) :=
    fun huv ↦
      { toEquiv := φ
        mem_edges_iff := fun e _ ↦ by
          have hin : ∀ e₀ : Finset V,
              (e₀.map Function.Embedding.inl).map φ.toEmbedding =
                (e₀.map eH.toEquiv.toEmbedding).map Function.Embedding.inl := fun e₀ ↦ by
            ext x; rcases x with x | j <;> simp [φ]
          have hpair : ∀ w : V,
              ({Sum.inl w, Sum.inr 0, Sum.inr 1} : Finset (V ⊕ Fin 2)).map φ.toEmbedding =
                {Sum.inl (eH w), Sum.inr 0, Sum.inr 1} := fun w ↦ by
            ext x; rcases x with x | j <;> simp [φ]
          constructor
          · intro he
            simp only [mem_addT_edges_iff] at he ⊢
            rcases he with ⟨e₀, he₀, rfl⟩ | rfl | rfl
            · exact Or.inl
                ⟨e₀.map eH.toEquiv.toEmbedding, eH.map_mem_edges_iff.mpr he₀, (hin e₀).symm⟩
            · exact Or.inr (Or.inl (hpair u))
            · exact Or.inr (Or.inr (hpair v))
          · intro he
            have he' : e = (e.map φ.toEmbedding).map φ.symm.toEmbedding := by ext x; simp
            have hinv : ∀ a : V, eH.toEquiv.symm (eH a) = a := fun a ↦ by
              rw [← Iso.coe_toEquiv eH]; exact eH.toEquiv.symm_apply_apply a
            rw [he']
            simp only [mem_addT_edges_iff] at he ⊢
            rcases he with ⟨e₀, he₀, hEq⟩ | hEq | hEq
            · refine Or.inl
                ⟨e₀.map eH.symm.toEquiv.toEmbedding, eH.symm.map_mem_edges_iff.mpr he₀, ?_⟩
              rw [← hEq]; ext x; rcases x with x | j <;> simp [φ, Iso.symm_toEquiv]
            · refine Or.inr (Or.inl ?_)
              rw [hEq]; ext x; rcases x with x | j <;> simp [φ, hinv]
            · refine Or.inr (Or.inr ?_)
              rw [hEq]; ext x; rcases x with x | j <;> simp [φ, hinv] }
  constructor
  · rintro ⟨huv, hsat⟩
    exact ⟨(EquivLike.injective eH).ne huv, ((hmk huv).isBergeSaturated_iff).mp hsat⟩
  · rintro ⟨hφ, hsat⟩
    have huv : u ≠ v := fun h ↦ hφ (by simp [h])
    exact ⟨huv, ((hmk huv).isBergeSaturated_iff).mpr hsat⟩

/-- Attach `k` vertex-disjoint copies of $\mathcal{T}$ simultaneously on `(u, v)`. -/
def addTCopies (H : UniformHypergraph 3 V) (u v : V) (_huv : u ≠ v) (k : ℕ) :
    UniformHypergraph 3 (V ⊕ Fin k × Fin 2) where
  edges := (H.mapEmb Function.Embedding.inl).edges ∪
    (univ : Finset (Fin k)).biUnion fun i ↦
      {{Sum.inl u, Sum.inr (i, 0), Sum.inr (i, 1)},
       {Sum.inl v, Sum.inr (i, 0), Sum.inr (i, 1)}}
  edge_card e he := by
    rcases mem_union.mp he with heH | heT
    · exact (H.mapEmb Function.Embedding.inl).edge_card e heH
    · rcases mem_biUnion.mp heT with ⟨_, _, he_i⟩
      rcases mem_insert.mp he_i with rfl | hsingle
      · rw [card_insert_of_notMem (by simp), card_pair (by simp)]
      · rw [mem_singleton.mp hsingle, card_insert_of_notMem (by simp), card_pair (by simp)]

/-- Definitional unfolding of `(addTCopies H u v huv k).edges`. -/
lemma addTCopies_def (H : UniformHypergraph 3 V) (u v : V) (huv : u ≠ v) (k : ℕ) :
    (addTCopies H u v huv k).edges = (H.mapEmb Function.Embedding.inl).edges ∪
      (univ : Finset (Fin k)).biUnion fun i ↦
        {{Sum.inl u, Sum.inr (i, 0), Sum.inr (i, 1)},
         {Sum.inl v, Sum.inr (i, 0), Sum.inr (i, 1)}} := by rfl

/-- Membership characterization of `(addTCopies H u v huv k).edges`. -/
@[simp, grind =] lemma mem_addTCopies_edges_iff {H : UniformHypergraph 3 V} {u v : V}
    (huv : u ≠ v) (k : ℕ) {e : Finset (V ⊕ Fin k × Fin 2)} :
    e ∈ (addTCopies H u v huv k).edges ↔
      (∃ e₀ ∈ H.edges, e₀.map Function.Embedding.inl = e) ∨
        ∃ i : Fin k,
          e = {Sum.inl u, Sum.inr (i, 0), Sum.inr (i, 1)} ∨
          e = {Sum.inl v, Sum.inr (i, 0), Sum.inr (i, 1)} := by
  simp only [addTCopies_def, mem_union, mem_mapEmb_edges_iff, mem_biUnion, mem_univ, true_and,
    mem_insert, mem_singleton]

/-- Attaching `k` copies of $\mathcal{T}$ adds `2 * k` hyperedges. -/
@[simp] theorem card_edges_addTCopies (H : UniformHypergraph 3 V) {u v : V} (huv : u ≠ v)
    (k : ℕ) : #(addTCopies H u v huv k).edges = #H.edges + 2 * k := by
  have hdisj : Disjoint (H.mapEmb Function.Embedding.inl).edges
      ((univ : Finset (Fin k)).biUnion fun i ↦
        ({{Sum.inl u, Sum.inr (i, 0), Sum.inr (i, 1)},
          {Sum.inl v, Sum.inr (i, 0), Sum.inr (i, 1)}} :
          Finset (Finset (V ⊕ Fin k × Fin 2)))) := by
    refine disjoint_left.mpr fun e heH heT ↦ ?_
    rcases mem_mapEmb_edges_iff.mp heH with ⟨e₀, _, rfl⟩
    rcases mem_biUnion.mp heT with ⟨i, _, he_i⟩
    have hmem : (Sum.inr (i, (0 : Fin 2)) : V ⊕ Fin k × Fin 2) ∈
        e₀.map Function.Embedding.inl := by
      rcases mem_insert.mp he_i with hEq | hsingle
      · exact hEq ▸ (by simp)
      · exact (mem_singleton.mp hsingle) ▸ (by simp)
    rcases mem_map.mp hmem with ⟨_, _, hcon⟩
    exact Sum.inl_ne_inr hcon
  have hpair_disj : ((univ : Finset (Fin k)) : Set (Fin k)).PairwiseDisjoint fun i ↦
      ({{Sum.inl u, Sum.inr (i, 0), Sum.inr (i, 1)},
        {Sum.inl v, Sum.inr (i, 0), Sum.inr (i, 1)}} : Finset (Finset (V ⊕ Fin k × Fin 2))) := by
    intro i _ j _ hij
    refine disjoint_left.mpr fun e hei hej ↦ ?_
    have hi_mem : Sum.inr (i, (0 : Fin 2)) ∈ e := by
      rcases mem_insert.mp hei with rfl | hs <;> [simp; (rw [mem_singleton.mp hs]; simp)]
    rcases mem_insert.mp hej with hEq | hs
    · rw [hEq] at hi_mem; simp [hij] at hi_mem
    · rw [mem_singleton.mp hs] at hi_mem; simp [hij] at hi_mem
  have hcard_i : ∀ i : Fin k,
      #({{Sum.inl u, Sum.inr (i, 0), Sum.inr (i, 1)},
         {Sum.inl v, Sum.inr (i, 0), Sum.inr (i, 1)}} :
          Finset (Finset (V ⊕ Fin k × Fin 2))) = 2 :=
    fun i ↦ card_pair fun hEq ↦ by
      have hmem : (Sum.inl u : V ⊕ Fin k × Fin 2) ∈
          ({Sum.inl v, Sum.inr (i, 0), Sum.inr (i, 1)} : Finset _) := hEq ▸ by simp
      simp only [mem_insert, mem_singleton, Sum.inl.injEq, reduceCtorEq, or_false] at hmem
      exact huv hmem
  rw [addTCopies_def, card_union_of_disjoint hdisj, card_edges_mapEmb, card_biUnion hpair_disj,
    sum_congr rfl fun i _ ↦ hcard_i i, sum_const, card_univ, Fintype.card_fin, smul_eq_mul,
    mul_comm]

/-- Degree of `Sum.inr (i, j)` in `addTCopies H u v huv k` is `2`. -/
@[simp] theorem degree_addTCopies_inr (H : UniformHypergraph 3 V) {u v : V} (huv : u ≠ v)
    (k : ℕ) (i : Fin k) (j : Fin 2) :
    (addTCopies H u v huv k).degree (Sum.inr (i, j)) = 2 := by
  rw [degree_def, incEdges_def]
  have hfilt : (addTCopies H u v huv k).edges.filter (Sum.inr (i, j) ∈ ·) =
      {{Sum.inl u, Sum.inr (i, 0), Sum.inr (i, 1)},
       {Sum.inl v, Sum.inr (i, 0), Sum.inr (i, 1)}} := by
    ext e
    simp only [mem_filter, mem_addTCopies_edges_iff]
    constructor
    · rintro ⟨⟨e₀, _, rfl⟩ | ⟨i', he'⟩, hmem⟩
      · rcases mem_map.mp hmem with ⟨_, _, hcon⟩; exact absurd hcon Sum.inl_ne_inr
      · have hii : i' = i := by
          rcases he' with rfl | rfl <;>
            simp only [mem_insert, mem_singleton, reduceCtorEq, Sum.inr.injEq, Prod.mk.injEq,
              false_or] at hmem <;>
            [rcases hmem with h | h; rcases hmem with h | h] <;> exact h.1.symm
        subst hii; simpa using he'
    · intro he
      refine ⟨Or.inr ⟨i, by simpa using he⟩, ?_⟩
      rcases mem_insert.mp he with rfl | hs <;>
        [fin_cases j <;> simp; (rw [mem_singleton.mp hs]; fin_cases j <;> simp)]
  have hne : ({Sum.inl u, Sum.inr (i, 0), Sum.inr (i, 1)} : Finset (V ⊕ Fin k × Fin 2)) ≠
      {Sum.inl v, Sum.inr (i, 0), Sum.inr (i, 1)} := fun hEq ↦ by
    have hmem : (Sum.inl u : V ⊕ Fin k × Fin 2) ∈
        ({Sum.inl v, Sum.inr (i, 0), Sum.inr (i, 1)} : Finset _) := hEq ▸ by simp
    simp only [mem_insert, mem_singleton, Sum.inl.injEq, reduceCtorEq, or_false] at hmem
    exact huv hmem
  rw [hfilt, card_pair hne]

/-- Degree of `Sum.inl u` in `addTCopies H u v huv k` equals `H.degree u + k`. -/
@[simp] theorem degree_addTCopies_inl_left (H : UniformHypergraph 3 V) {u v : V} (huv : u ≠ v)
    (k : ℕ) : (addTCopies H u v huv k).degree (Sum.inl u) = H.degree u + k := by
  let mapInl : Finset V ↪ Finset (V ⊕ Fin k × Fin 2) :=
    ⟨Finset.map Function.Embedding.inl, Finset.map_injective Function.Embedding.inl⟩
  let gadgetU : Fin k ↪ Finset (V ⊕ Fin k × Fin 2) :=
    ⟨fun i ↦ {Sum.inl u, Sum.inr (i, 0), Sum.inr (i, 1)}, fun i₁ i₂ hEq ↦ by
      dsimp at hEq
      have hm : (Sum.inr (i₁, (0 : Fin 2)) : V ⊕ Fin k × Fin 2) ∈
          ({Sum.inl u, Sum.inr (i₂, 0), Sum.inr (i₂, 1)} : Finset _) := by
        rw [← hEq]; simp
      simpa using hm⟩
  have hfilt : (addTCopies H u v huv k).incEdges (Sum.inl u) =
      (H.incEdges u).map mapInl ∪ (univ : Finset (Fin k)).map gadgetU := by
    ext e
    simp only [mem_incEdges_iff, mem_addTCopies_edges_iff, mem_union, mem_map, mem_univ,
      true_and, mapInl, gadgetU, Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨⟨e₀, he₀, rfl⟩ | ⟨i, rfl | rfl⟩, hmem⟩
      · exact Or.inl ⟨e₀, ⟨he₀, by simpa using hmem⟩, rfl⟩
      · exact Or.inr ⟨i, rfl⟩
      · simp only [mem_insert, mem_singleton, Sum.inl.injEq, reduceCtorEq, or_false] at hmem
        exact absurd hmem huv
    · rintro (⟨e₀, ⟨he₀, hu₀⟩, rfl⟩ | ⟨i, rfl⟩)
      · exact ⟨Or.inl ⟨e₀, he₀, rfl⟩, mem_map.mpr ⟨u, hu₀, rfl⟩⟩
      · exact ⟨Or.inr ⟨i, Or.inl rfl⟩, mem_insert_self _ _⟩
  have hdisj : Disjoint ((H.incEdges u).map mapInl) ((univ : Finset (Fin k)).map gadgetU) := by
    refine disjoint_left.mpr fun e he₁ he₂ ↦ ?_
    rcases mem_map.mp he₁ with ⟨e₀, _, rfl⟩
    rcases mem_map.mp he₂ with ⟨i, _, hEq⟩
    dsimp [mapInl, gadgetU] at hEq
    have hm : (Sum.inr (i, (0 : Fin 2)) : V ⊕ Fin k × Fin 2) ∈
        e₀.map Function.Embedding.inl := hEq ▸ mem_insert_of_mem (mem_insert_self _ _)
    rcases mem_map.mp hm with ⟨_, _, hcon⟩
    exact Sum.inl_ne_inr hcon
  rw [degree_def, hfilt, card_union_of_disjoint hdisj, card_map, card_map, card_univ,
    Fintype.card_fin, ← degree_def]

/-- Degree of `Sum.inl v` in `addTCopies H u v huv k` equals `H.degree v + k`. -/
@[simp] theorem degree_addTCopies_inl_right (H : UniformHypergraph 3 V) {u v : V} (huv : u ≠ v)
    (k : ℕ) : (addTCopies H u v huv k).degree (Sum.inl v) = H.degree v + k := by
  have heq : addTCopies H u v huv k = addTCopies H v u huv.symm k := by
    ext e; simp [addTCopies_def, pair_comm]
  rw [heq, degree_addTCopies_inl_left]

/-- Degree of `Sum.inl w` (`w ≠ u`, `w ≠ v`) in `addTCopies H u v huv k` equals `H.degree w`. -/
theorem degree_addTCopies_inl_of_ne (H : UniformHypergraph 3 V) {u v w : V} (huv : u ≠ v)
    (hwu : w ≠ u) (hwv : w ≠ v) (k : ℕ) :
    (addTCopies H u v huv k).degree (Sum.inl w) = H.degree w := by
  let mapInl : Finset V ↪ Finset (V ⊕ Fin k × Fin 2) :=
    ⟨Finset.map Function.Embedding.inl, Finset.map_injective Function.Embedding.inl⟩
  have hfilt : (addTCopies H u v huv k).incEdges (Sum.inl w) =
      (H.incEdges w).map mapInl := by
    ext e
    simp only [mem_incEdges_iff, mem_addTCopies_edges_iff, mem_map, mapInl,
      Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨⟨e₀, he₀, rfl⟩ | ⟨i, rfl | rfl⟩, hmem⟩
      · exact ⟨e₀, ⟨he₀, by simpa using hmem⟩, rfl⟩
      · simp only [mem_insert, mem_singleton, Sum.inl.injEq, reduceCtorEq, or_false] at hmem
        exact absurd hmem hwu
      · simp only [mem_insert, mem_singleton, Sum.inl.injEq, reduceCtorEq, or_false] at hmem
        exact absurd hmem hwv
    · rintro ⟨e₀, ⟨he₀, hw₀⟩, rfl⟩
      exact ⟨Or.inl ⟨e₀, he₀, rfl⟩, mem_map.mpr ⟨w, hw₀, rfl⟩⟩
  rw [degree_def, hfilt, card_map, ← degree_def]

/-- Attaching `0` copies of $\mathcal{T}$ gives a hypergraph isomorphic to `H`. -/
def addTCopiesZeroIso (H : UniformHypergraph 3 V) {u v : V} (huv : u ≠ v) :
    (addTCopies H u v huv 0).Iso H where
  toEquiv := Equiv.sumEmpty V (Fin 0 × Fin 2)
  mem_edges_iff e _ := by
    simp only [mem_addTCopies_edges_iff]
    constructor
    · rintro (⟨e₀, he₀, hEq⟩ | ⟨i, _⟩)
      · have hmap : e.map (Equiv.sumEmpty V (Fin 0 × Fin 2)).toEmbedding = e₀ := by
          rw [← hEq, Finset.map_map]; ext w; simp
        rwa [hmap]
      · exact i.elim0
    · intro he
      refine Or.inl ⟨e.map (Equiv.sumEmpty V (Fin 0 × Fin 2)).toEmbedding, he, ?_⟩
      rw [Finset.map_map]; ext w
      rcases w with w | p
      · simp
      · exact p.1.elim0

/-- Attaching `1` copy of $\mathcal{T}$ is isomorphic to `addT H u v huv`. -/
def addTCopiesOneIso (H : UniformHypergraph 3 V) {u v : V} (huv : u ≠ v) :
    (addTCopies H u v huv 1).Iso (addT H u v huv) :=
  let φ : V ⊕ Fin 1 × Fin 2 ≃ V ⊕ Fin 2 :=
    { toFun := Sum.elim Sum.inl (fun p ↦ Sum.inr p.2)
      invFun := Sum.elim Sum.inl (fun j ↦ Sum.inr (0, j))
      left_inv := fun x ↦ by
        rcases x with w | ⟨i, j⟩
        · rfl
        · fin_cases i; rfl
      right_inv := fun x ↦ by rcases x with w | j <;> rfl }
  { toEquiv := φ
    mem_edges_iff := fun e _ ↦ by
      constructor
      · intro he
        simp only [mem_addTCopies_edges_iff] at he
        simp only [mem_addT_edges_iff]
        rcases he with ⟨e₀, he₀, rfl⟩ | ⟨i, rfl | rfl⟩
        · exact Or.inl ⟨e₀, he₀, by ext x; rcases x with x | j <;> simp [φ]⟩
        · exact Or.inr (Or.inl (by fin_cases i; ext x; rcases x with x | j <;> simp [φ]))
        · exact Or.inr (Or.inr (by fin_cases i; ext x; rcases x with x | j <;> simp [φ]))
      · intro he
        have hpre : e = (e.map φ.toEmbedding).map φ.symm.toEmbedding := by ext x; simp
        rw [hpre]
        simp only [mem_addT_edges_iff] at he
        simp only [mem_addTCopies_edges_iff]
        rcases he with ⟨e₀, he₀, hEq⟩ | hEq | hEq
        · refine Or.inl ⟨e₀, he₀, ?_⟩
          rw [← hEq]; ext x; rcases x with w | ⟨i, j⟩ <;> simp [φ]
        · refine Or.inr ⟨0, Or.inl ?_⟩
          rw [hEq]; ext x
          rcases x with w | ⟨i, j⟩
          · simp [φ]
          · fin_cases i; simp [φ]
        · refine Or.inr ⟨0, Or.inr ?_⟩
          rw [hEq]; ext x
          rcases x with w | ⟨i, j⟩
          · simp [φ]
          · fin_cases i; simp [φ] }

/-- Attaching `k + 1` copies of $\mathcal{T}$ is isomorphic to attaching one more copy of
$\mathcal{T}$ on `(Sum.inl u, Sum.inl v)` to `addTCopies H u v huv k`. -/
def addTCopiesSuccIso (H : UniformHypergraph 3 V) {u v : V} (huv : u ≠ v) (k : ℕ) :
    (addTCopies H u v huv (k + 1)).Iso
      (addT (addTCopies H u v huv k) (Sum.inl u) (Sum.inl v) (Sum.inl_injective.ne huv)) :=
  let φ : V ⊕ Fin (k + 1) × Fin 2 ≃ (V ⊕ Fin k × Fin 2) ⊕ Fin 2 :=
    { toFun := Sum.elim (fun v ↦ Sum.inl (Sum.inl v)) fun p ↦
        if h : p.1.1 < k then Sum.inl (Sum.inr (⟨p.1.1, h⟩, p.2)) else Sum.inr p.2
      invFun := Sum.elim (Sum.elim Sum.inl fun p ↦ Sum.inr (p.1.castSucc, p.2))
        fun j ↦ Sum.inr (Fin.last k, j)
      left_inv := fun x ↦ by
        rcases x with v | ⟨i, j⟩
        · rfl
        · by_cases h : i.1 < k
          · simp [h, Fin.castSucc]
          · have hi : i = Fin.last k := Fin.ext (by
              have hi_lt : i.1 < k + 1 := i.isLt
              have hi_eq : i.1 = k := by omega
              simpa using hi_eq)
            simp [hi]
      right_inv := fun x ↦ by
        rcases x with (v | ⟨i, j⟩) | j
        · rfl
        · simp [i.isLt]
        · simp }
  { toEquiv := φ
    mem_edges_iff := fun e _ ↦ by
      constructor
      · intro he
        simp only [mem_addTCopies_edges_iff] at he
        simp only [mem_addT_edges_iff, mem_addTCopies_edges_iff]
        rcases he with ⟨e₀, he₀, rfl⟩ | ⟨i, rfl | rfl⟩
        · refine Or.inl ⟨e₀.map Function.Embedding.inl, Or.inl ⟨e₀, he₀, rfl⟩, ?_⟩
          ext x; rcases x with (x | ⟨i, j⟩) | j <;> simp [φ]
        · by_cases hik : i.1 < k
          · refine Or.inl ⟨{Sum.inl u, Sum.inr (⟨i.1, hik⟩, 0), Sum.inr (⟨i.1, hik⟩, 1)},
              Or.inr ⟨⟨i.1, hik⟩, Or.inl rfl⟩, ?_⟩
            ext x; rcases x with (x | ⟨i', j'⟩) | j' <;> simp [φ, hik]
          · have hi : i = Fin.last k := Fin.ext (by have := i.isLt; simp; omega)
            subst hi
            refine Or.inr (Or.inl ?_)
            ext x; rcases x with (x | ⟨i', j'⟩) | j' <;> simp [φ]
        · by_cases hik : i.1 < k
          · refine Or.inl ⟨{Sum.inl v, Sum.inr (⟨i.1, hik⟩, 0), Sum.inr (⟨i.1, hik⟩, 1)},
              Or.inr ⟨⟨i.1, hik⟩, Or.inr rfl⟩, ?_⟩
            ext x; rcases x with (x | ⟨i', j'⟩) | j' <;> simp [φ, hik]
          · have hi : i = Fin.last k := Fin.ext (by have := i.isLt; simp; omega)
            subst hi
            refine Or.inr (Or.inr ?_)
            ext x; rcases x with (x | ⟨i', j'⟩) | j' <;> simp [φ]
      · intro he
        have hpre : e = (e.map φ.toEmbedding).map φ.symm.toEmbedding := by ext x; simp
        rw [hpre]
        simp only [mem_addT_edges_iff, mem_addTCopies_edges_iff] at he
        simp only [mem_addTCopies_edges_iff]
        rcases he with ⟨e', ⟨e₀, he₀, rfl⟩ | ⟨i, rfl | rfl⟩, hEq⟩ | hEq | hEq
        · refine Or.inl ⟨e₀, he₀, ?_⟩
          rw [← hEq]; ext x; rcases x with x | ⟨i, j⟩ <;> simp [φ]; split_ifs <;> simp
        · refine Or.inr ⟨i.castSucc, Or.inl ?_⟩
          rw [← hEq]; ext x; rcases x with x | ⟨i', j'⟩ <;> simp [φ]
        · refine Or.inr ⟨i.castSucc, Or.inr ?_⟩
          rw [← hEq]; ext x; rcases x with x | ⟨i', j'⟩ <;> simp [φ]
        · refine Or.inr ⟨Fin.last k, Or.inl ?_⟩
          rw [hEq]; ext x; rcases x with x | ⟨i', j'⟩ <;> simp [φ]
        · refine Or.inr ⟨Fin.last k, Or.inr ?_⟩
          rw [hEq]; ext x; rcases x with x | ⟨i', j'⟩ <;> simp [φ] }

/-- Attach two vertex-disjoint copies of $\mathcal{T}$ simultaneously on `(u₁, v₁)` and
`(u₂, v₂)`. -/
def addTTwoPairs (H : UniformHypergraph 3 V) (u₁ v₁ u₂ v₂ : V) (_h₁ : u₁ ≠ v₁)
    (_h₂ : u₂ ≠ v₂) : UniformHypergraph 3 (V ⊕ Fin 2 × Fin 2) where
  edges := (H.mapEmb Function.Embedding.inl).edges ∪
    {{Sum.inl u₁, Sum.inr (0, 0), Sum.inr (0, 1)},
     {Sum.inl v₁, Sum.inr (0, 0), Sum.inr (0, 1)},
     {Sum.inl u₂, Sum.inr (1, 0), Sum.inr (1, 1)},
     {Sum.inl v₂, Sum.inr (1, 0), Sum.inr (1, 1)}}
  edge_card e he := by
    rcases mem_union.mp he with heH | heT
    · exact (H.mapEmb Function.Embedding.inl).edge_card e heH
    · simp only [mem_insert, mem_singleton] at heT
      rcases heT with rfl | rfl | rfl | rfl <;>
        [rw [card_insert_of_notMem (by simp), card_pair (by simp)];
         rw [card_insert_of_notMem (by simp), card_pair (by simp)];
         rw [card_insert_of_notMem (by simp), card_pair (by simp)];
         rw [card_insert_of_notMem (by simp), card_pair (by simp)]]

/-- Definitional unfolding of `(addTTwoPairs H u₁ v₁ u₂ v₂ h₁ h₂).edges`. -/
lemma addTTwoPairs_def (H : UniformHypergraph 3 V) (u₁ v₁ u₂ v₂ : V) (h₁ : u₁ ≠ v₁)
    (h₂ : u₂ ≠ v₂) :
    (addTTwoPairs H u₁ v₁ u₂ v₂ h₁ h₂).edges = (H.mapEmb Function.Embedding.inl).edges ∪
      {{Sum.inl u₁, Sum.inr (0, 0), Sum.inr (0, 1)},
       {Sum.inl v₁, Sum.inr (0, 0), Sum.inr (0, 1)},
       {Sum.inl u₂, Sum.inr (1, 0), Sum.inr (1, 1)},
       {Sum.inl v₂, Sum.inr (1, 0), Sum.inr (1, 1)}} := by rfl

/-- Membership characterization of `(addTTwoPairs H u₁ v₁ u₂ v₂ h₁ h₂).edges`. -/
@[simp, grind =] lemma mem_addTTwoPairs_edges_iff {H : UniformHypergraph 3 V} {u₁ v₁ u₂ v₂ : V}
    (h₁ : u₁ ≠ v₁) (h₂ : u₂ ≠ v₂) {e : Finset (V ⊕ Fin 2 × Fin 2)} :
    e ∈ (addTTwoPairs H u₁ v₁ u₂ v₂ h₁ h₂).edges ↔
      (∃ e₀ ∈ H.edges, e₀.map Function.Embedding.inl = e) ∨
        e = {Sum.inl u₁, Sum.inr (0, 0), Sum.inr (0, 1)} ∨
        e = {Sum.inl v₁, Sum.inr (0, 0), Sum.inr (0, 1)} ∨
        e = {Sum.inl u₂, Sum.inr (1, 0), Sum.inr (1, 1)} ∨
        e = {Sum.inl v₂, Sum.inr (1, 0), Sum.inr (1, 1)} := by
  simp only [addTTwoPairs_def, mem_union, mem_mapEmb_edges_iff, mem_insert, mem_singleton]

/-- Attaching two copies of $\mathcal{T}$ on `(u₁, v₁)` and `(u₂, v₂)` adds `4` hyperedges. -/
@[simp] theorem card_edges_addTTwoPairs (H : UniformHypergraph 3 V) {u₁ v₁ u₂ v₂ : V}
    (h₁ : u₁ ≠ v₁) (h₂ : u₂ ≠ v₂) :
    #(addTTwoPairs H u₁ v₁ u₂ v₂ h₁ h₂).edges = #H.edges + 4 := by
  let e₁ : Finset (V ⊕ Fin 2 × Fin 2) := {Sum.inl u₁, Sum.inr (0, 0), Sum.inr (0, 1)}
  let e₂ : Finset (V ⊕ Fin 2 × Fin 2) := {Sum.inl v₁, Sum.inr (0, 0), Sum.inr (0, 1)}
  let e₃ : Finset (V ⊕ Fin 2 × Fin 2) := {Sum.inl u₂, Sum.inr (1, 0), Sum.inr (1, 1)}
  let e₄ : Finset (V ⊕ Fin 2 × Fin 2) := {Sum.inl v₂, Sum.inr (1, 0), Sum.inr (1, 1)}
  have hdisj : Disjoint (H.mapEmb Function.Embedding.inl).edges {e₁, e₂, e₃, e₄} := by
    refine disjoint_left.mpr fun e heH heT ↦ ?_
    rcases mem_mapEmb_edges_iff.mp heH with ⟨e₀, _, rfl⟩
    have hinr : ∃ p : Fin 2 × Fin 2, Sum.inr p ∈ e₀.map Function.Embedding.inl := by
      simp only [mem_insert, mem_singleton] at heT
      rcases heT with hEq | hEq | hEq | hEq <;> rw [hEq]
      · exact ⟨(0, 0), by simp [e₁]⟩
      · exact ⟨(0, 0), by simp [e₂]⟩
      · exact ⟨(1, 0), by simp [e₃]⟩
      · exact ⟨(1, 0), by simp [e₄]⟩
    rcases hinr with ⟨_, hp⟩
    rcases mem_map.mp hp with ⟨_, _, hcon⟩
    exact Sum.inl_ne_inr hcon
  have h12 : e₁ ≠ e₂ := fun h ↦ h₁ (by
    have hm : (Sum.inl u₁ : V ⊕ Fin 2 × Fin 2) ∈ e₂ := h ▸ (by simp [e₁])
    simpa [e₂] using hm)
  have h13 : e₁ ≠ e₃ := fun h ↦ by
    have hm : (Sum.inr (0, 0) : V ⊕ Fin 2 × Fin 2) ∈ e₃ := h ▸ (by simp [e₁])
    simp [e₃] at hm
  have h14 : e₁ ≠ e₄ := fun h ↦ by
    have hm : (Sum.inr (0, 0) : V ⊕ Fin 2 × Fin 2) ∈ e₄ := h ▸ (by simp [e₁])
    simp [e₄] at hm
  have h23 : e₂ ≠ e₃ := fun h ↦ by
    have hm : (Sum.inr (0, 0) : V ⊕ Fin 2 × Fin 2) ∈ e₃ := h ▸ (by simp [e₂])
    simp [e₃] at hm
  have h24 : e₂ ≠ e₄ := fun h ↦ by
    have hm : (Sum.inr (0, 0) : V ⊕ Fin 2 × Fin 2) ∈ e₄ := h ▸ (by simp [e₂])
    simp [e₄] at hm
  have h34 : e₃ ≠ e₄ := fun h ↦ h₂ (by
    have hm : (Sum.inl u₂ : V ⊕ Fin 2 × Fin 2) ∈ e₄ := h ▸ (by simp [e₃])
    simpa [e₄] using hm)
  have hcard4 : #({e₁, e₂, e₃, e₄} : Finset (Finset (V ⊕ Fin 2 × Fin 2))) = 4 := by
    rw [card_insert_of_notMem (by simp [h12, h13, h14]),
      card_insert_of_notMem (by simp [h23, h24]), card_pair h34]
  rw [addTTwoPairs_def]
  change #((H.mapEmb Function.Embedding.inl).edges ∪ {e₁, e₂, e₃, e₄}) = #H.edges + 4
  rw [card_union_of_disjoint hdisj, card_edges_mapEmb, hcard4]

/-- Each newly attached leaf vertex in `addTTwoPairs` has degree `2`. -/
@[simp] theorem degree_addTTwoPairs_inr (H : UniformHypergraph 3 V) {u₁ v₁ u₂ v₂ : V}
    (h₁ : u₁ ≠ v₁) (h₂ : u₂ ≠ v₂) (i j : Fin 2) :
    (addTTwoPairs H u₁ v₁ u₂ v₂ h₁ h₂).degree (Sum.inr (i, j)) = 2 := by
  rw [degree_def, incEdges_def]
  fin_cases i <;> dsimp
  · have hfilt : (addTTwoPairs H u₁ v₁ u₂ v₂ h₁ h₂).edges.filter
        (Sum.inr ((0 : Fin 2), j) ∈ ·) =
        {{Sum.inl u₁, Sum.inr (0, 0), Sum.inr (0, 1)},
         {Sum.inl v₁, Sum.inr (0, 0), Sum.inr (0, 1)}} := by
      ext e
      simp only [mem_filter, mem_addTTwoPairs_edges_iff]
      constructor
      · rintro ⟨⟨e₀, _, rfl⟩ | rfl | rfl | rfl | rfl, hmem⟩
        · rcases mem_map.mp hmem with ⟨_, _, hcon⟩; exact absurd hcon Sum.inl_ne_inr
        · simp
        · simp
        · fin_cases j <;> simp at hmem
        · fin_cases j <;> simp at hmem
      · intro he
        simp only [mem_insert, mem_singleton] at he
        refine ⟨Or.inr ?_, ?_⟩
        · rcases he with rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr (Or.inl rfl)
        · rcases he with rfl | rfl <;> fin_cases j <;> simp
    have hne : ({Sum.inl u₁, Sum.inr (0, 0), Sum.inr (0, 1)} : Finset (V ⊕ Fin 2 × Fin 2)) ≠
        {Sum.inl v₁, Sum.inr (0, 0), Sum.inr (0, 1)} := fun hEq ↦ by
      have hmem : (Sum.inl u₁ : V ⊕ Fin 2 × Fin 2) ∈
          ({Sum.inl v₁, Sum.inr (0, 0), Sum.inr (0, 1)} : Finset _) := hEq ▸ by simp
      simp only [mem_insert, mem_singleton, Sum.inl.injEq, reduceCtorEq, or_false] at hmem
      exact h₁ hmem
    rw [hfilt, card_pair hne]
  · have hfilt : (addTTwoPairs H u₁ v₁ u₂ v₂ h₁ h₂).edges.filter
        (Sum.inr ((1 : Fin 2), j) ∈ ·) =
        {{Sum.inl u₂, Sum.inr (1, 0), Sum.inr (1, 1)},
         {Sum.inl v₂, Sum.inr (1, 0), Sum.inr (1, 1)}} := by
      ext e
      simp only [mem_filter, mem_addTTwoPairs_edges_iff]
      constructor
      · rintro ⟨⟨e₀, _, rfl⟩ | rfl | rfl | rfl | rfl, hmem⟩
        · rcases mem_map.mp hmem with ⟨_, _, hcon⟩; exact absurd hcon Sum.inl_ne_inr
        · fin_cases j <;> simp at hmem
        · fin_cases j <;> simp at hmem
        · simp
        · simp
      · intro he
        simp only [mem_insert, mem_singleton] at he
        refine ⟨Or.inr ?_, ?_⟩
        · rcases he with rfl | rfl
          · exact Or.inr (Or.inr (Or.inl rfl))
          · exact Or.inr (Or.inr (Or.inr rfl))
        · rcases he with rfl | rfl <;> fin_cases j <;> simp
    have hne : ({Sum.inl u₂, Sum.inr (1, 0), Sum.inr (1, 1)} : Finset (V ⊕ Fin 2 × Fin 2)) ≠
        {Sum.inl v₂, Sum.inr (1, 0), Sum.inr (1, 1)} := fun hEq ↦ by
      have hmem : (Sum.inl u₂ : V ⊕ Fin 2 × Fin 2) ∈
          ({Sum.inl v₂, Sum.inr (1, 0), Sum.inr (1, 1)} : Finset _) := hEq ▸ by simp
      simp only [mem_insert, mem_singleton, Sum.inl.injEq, reduceCtorEq, or_false] at hmem
      exact h₂ hmem
    rw [hfilt, card_pair hne]

end GadgetT

end Papers.arxiv_2601_18455
