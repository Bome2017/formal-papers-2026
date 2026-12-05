module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rajat Adak, "An Upper Bound on the Linear
   Turán Number of $k$-Crowns", arXiv:2604.10467, https://arxiv.org/abs/2604.10467. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_10467.SmallKAndRemarks

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Extremal Degree Bound for $P_3^r$-Free Linear Hypergraphs (`arXiv:2604.10467`)

This module proves that every extremal `P_3^r`-free linear `r`-uniform hypergraph (`3 ≤ r`) on
`Fin n` has zero vertices of degree at least `r + 1` (`highDegCount H (r + 1) = 0`), establishing
non-vacuously the equality-case remark `s = 0` of Section 4 (`main.tex:283-286`) under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

The proof pairs the isolated star-component decomposition from `SmallKAndRemarks` with explicit
denser `P_3^r`-free linear replacements: disjoint Fano planes (`fanoBIBDHypergraph`) for `r = 3`,
and disjoint copies of the dual of `K_{r+1}` (`dualComplete`) augmented with `P_1^r` or `P_2^r`
when needed for `r ≥ 4`.

## Main declarations

- `Papers.arxiv_2604_10467.DualCompleteVertex`, `Papers.arxiv_2604_10467.dualComplete`:
  the `r`-uniform linear intersecting dual of `K_{r+1}` on `r * (r + 1) / 2` vertices with
  `r + 1` pairwise-intersecting hyperedges.
- `Papers.arxiv_2604_10467.highDegCount_eq_zero_of_eq_linearExtremalNumber_loosePath_three`:
  every extremal `P_3^r`-free linear `r`-uniform hypergraph (`3 ≤ r`) on `Fin n` satisfies
  `highDegCount H (r + 1) = 0`.
- `Papers.arxiv_2604_10467.exists_extremal_loosePath_three_highDegCount_zero`:
  joint non-vacuity witness showing that for all `3 ≤ r` and `n : ℕ`, there exists an extremal
  `P_3^r`-free linear hypergraph on `Fin n` attaining `highDegCount H (r + 1) = 0`.

## Source correspondence

- `main.tex`:
  - Section 4 Remark (`main.tex:283-286`, `s = 0` in the equality case for `P_3^r`):
    `highDegCount_eq_zero_of_eq_linearExtremalNumber_loosePath_three`.

## Formalization Notes

None in this module.
-/

public section

open Finset TauCeti UniformHypergraph

namespace Papers.arxiv_2604_10467

section IntersectingAndDual

private lemma card_edges_le_of_embeds {r : ℕ} {U V : Type*} [DecidableEq V]
    {F : UniformHypergraph r U} {H : UniformHypergraph r V} (h : F.Embeds H) :
    #F.edges ≤ #H.edges := by
  rcases embeds_iff.mp h with ⟨f, hf⟩
  rcases isEmbed_iff.mp hf with ⟨hfinj, hfhom⟩
  rw [← card_image_of_injective F.edges (Finset.image_injective hfinj)]
  refine card_le_card fun e he ↦ ?_
  rcases mem_image.mp he with ⟨e₀, he₀, rfl⟩
  exact hfhom.image_mem he₀

private lemma not_embeds_loosePath_three_of_edges_inter {r : ℕ} (hr : 2 ≤ r)
    {V : Type*} [DecidableEq V] {H : UniformHypergraph r V}
    (hinter : ∀ e₁ ∈ H.edges, ∀ e₂ ∈ H.edges, (e₁ ∩ e₂).Nonempty) :
    ¬ (loosePath r 3).Embeds H := by
  intro hemb
  rcases embeds_iff.mp hemb with ⟨f, hf⟩
  rcases isEmbed_iff.mp hf with ⟨hfinj, hfhom⟩
  have he0 : (loosePathEdge r 3 0).image f ∈ H.edges :=
    hfhom.image_mem (mem_edges_loosePath_iff.mpr ⟨0, rfl⟩)
  have he2 : (loosePathEdge r 3 2).image f ∈ H.edges :=
    hfhom.image_mem (mem_edges_loosePath_iff.mpr ⟨2, rfl⟩)
  obtain ⟨y, hy⟩ := hinter _ he0 _ he2
  rcases mem_inter.mp hy with ⟨hy0, hy2⟩
  rcases mem_image.mp hy0 with ⟨a, ha, rfl⟩
  rcases mem_image.mp hy2 with ⟨b, hb, hfab⟩
  obtain rfl := hfinj hfab.symm
  obtain ⟨_, ha2⟩ := mem_loosePathEdge_iff.mp ha
  obtain ⟨hb1, _⟩ := mem_loosePathEdge_iff.mp hb
  dsimp at ha2 hb1
  omega

private lemma fanoBIBDHypergraph_edges_intersect :
    ∀ e₁ ∈ fanoBIBDHypergraph.edges, ∀ e₂ ∈ fanoBIBDHypergraph.edges, (e₁ ∩ e₂).Nonempty := by
  intro e₁ he₁ e₂ he₂
  let H := fanoBIBDHypergraph
  let N := insert e₁ (e₁.biUnion (fun x ↦ (H.incEdges x).erase e₁))
  have hN_sub : N ⊆ H.edges := by
    intro f hf
    rcases mem_insert.mp hf with rfl | hbu
    · exact he₁
    · rcases mem_biUnion.mp hbu with ⟨x, _, hfx⟩
      exact (mem_incEdges_iff.mp (mem_of_mem_erase hfx)).1
  have he₁_not : e₁ ∉ e₁.biUnion (fun x ↦ (H.incEdges x).erase e₁) := by
    simp [mem_biUnion, mem_erase]
  have hdisj : (e₁ : Set (Fin 7)).PairwiseDisjoint (fun x ↦ (H.incEdges x).erase e₁) := by
    intro x₁ hx₁ x₂ hx₂ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro f hf₁ hf₂
    have hf₁_inc := mem_incEdges_iff.mp (mem_of_mem_erase hf₁)
    have hf₂_inc := mem_incEdges_iff.mp (mem_of_mem_erase hf₂)
    exact (mem_erase.mp hf₁).1
      (isLinear_fanoBIBDHypergraph.eq_of_pair_subset hf₁_inc.1 he₁ hne
        hf₁_inc.2 hf₂_inc.2 hx₁ hx₂)
  have hN_card : #N = 7 := by
    dsimp only [N]
    rw [card_insert_of_notMem he₁_not, card_biUnion hdisj]
    have hsum : ∑ x ∈ e₁, #((H.incEdges x).erase e₁) = 6 := by
      calc ∑ x ∈ e₁, #((H.incEdges x).erase e₁)
          = ∑ _x ∈ e₁, 2 := by
              refine sum_congr rfl fun x hx ↦ ?_
              have hx_inc : e₁ ∈ H.incEdges x := mem_incEdges_iff.mpr ⟨he₁, hx⟩
              have hdeg : #(H.incEdges x) = 3 := by
                rw [← degree_def]; exact degree_fanoBIBDHypergraph x
              rw [card_erase_of_mem hx_inc, hdeg]
        _ = #e₁ * 2 := by rw [sum_const, smul_eq_mul]
        _ = 6 := by rw [H.edge_card e₁ he₁]
    rw [hsum]
  have hN_eq : N = H.edges :=
    eq_of_subset_of_card_le hN_sub (by rw [hN_card, card_edges_fanoBIBDHypergraph])
  have he₂N : e₂ ∈ N := hN_eq ▸ he₂
  rcases mem_insert.mp he₂N with rfl | hbu
  · exact card_pos.mp (by rw [inter_self, H.edge_card e₂ he₂]; omega)
  · rcases mem_biUnion.mp hbu with ⟨x, hx₁, hx₂⟩
    exact ⟨x, mem_inter.mpr ⟨hx₁, (mem_incEdges_iff.mp (mem_of_mem_erase hx₂)).2⟩⟩

private lemma not_embeds_loosePath_three_fano :
    ¬ (loosePath 3 3).Embeds fanoBIBDHypergraph :=
  not_embeds_loosePath_three_of_edges_inter (by omega) fanoBIBDHypergraph_edges_intersect

/-- Vertex type of the dual of `K_{r+1}`: unordered pairs `(a, b) : Fin (r + 1) × Fin (r + 1)`
with `a < b`. -/
abbrev DualCompleteVertex (r : ℕ) : Type :=
  { p : Fin (r + 1) × Fin (r + 1) // p.1 < p.2 }

private lemma card_dualCompleteVertex (r : ℕ) :
    Fintype.card (DualCompleteVertex r) = r * (r + 1) / 2 := by
  let Off := { q : Fin (r + 1) × Fin (r + 1) // q.1 ≠ q.2 }
  let Diag := { q : Fin (r + 1) × Fin (r + 1) // q.1 = q.2 }
  let φ : Off ≃ DualCompleteVertex r ⊕ DualCompleteVertex r :=
    { toFun := fun q ↦
        if h : q.1.1 < q.1.2 then Sum.inl ⟨q.1, h⟩
        else Sum.inr ⟨(q.1.2, q.1.1), lt_of_le_of_ne (not_lt.mp h) q.2.symm⟩
      invFun := Sum.elim (fun p ↦ ⟨p.1, ne_of_lt p.2⟩)
        (fun p ↦ ⟨(p.1.2, p.1.1), ne_of_gt p.2⟩)
      left_inv := fun q ↦ by
        dsimp only
        split_ifs with h
        · rfl
        · ext <;> rfl
      right_inv := fun x ↦ by
        rcases x with p | p
        · simp [p.2]
        · have hnot : ¬ p.1.2 < p.1.1 := not_lt.mpr p.2.le
          simp [hnot] }
  let ψ : Fin (r + 1) ≃ Diag :=
    { toFun := fun i ↦ ⟨(i, i), rfl⟩
      invFun := fun q ↦ q.1.1
      left_inv := fun _ ↦ rfl
      right_inv := fun q ↦ Subtype.ext (Prod.ext rfl q.2) }
  let χ : Fin (r + 1) × Fin (r + 1) ≃ Off ⊕ Diag :=
    { toFun := fun q ↦ if h : q.1 = q.2 then Sum.inr ⟨q, h⟩ else Sum.inl ⟨q, h⟩
      invFun := Sum.elim Subtype.val Subtype.val
      left_inv := fun q ↦ by dsimp only; split_ifs <;> rfl
      right_inv := fun x ↦ by
        rcases x with q | q
        · simp [q.2]
        · simp [q.2] }
  have hχ := Fintype.card_congr χ
  have hψ := Fintype.card_congr ψ
  have hφ := Fintype.card_congr φ
  rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin] at hχ
  rw [Fintype.card_fin] at hψ
  rw [Fintype.card_sum] at hφ
  have hmul : 2 * Fintype.card (DualCompleteVertex r) = r * (r + 1) := by
    have hsq : (r + 1) * (r + 1) = r * (r + 1) + (r + 1) := by ring
    omega
  rw [← hmul, Nat.mul_div_right _ (by omega)]

private def dualCompleteEdge (r : ℕ) (i : Fin (r + 1)) : Finset (DualCompleteVertex r) :=
  univ.filter (fun p ↦ p.1.1 = i ∨ p.1.2 = i)

private lemma mem_dualCompleteEdge_iff {r : ℕ} {i : Fin (r + 1)} {p : DualCompleteVertex r} :
    p ∈ dualCompleteEdge r i ↔ p.1.1 = i ∨ p.1.2 = i := by
  simp [dualCompleteEdge]

private lemma card_dualCompleteEdge (r : ℕ) (i : Fin (r + 1)) :
    #(dualCompleteEdge r i) = r := by
  let S := { j : Fin (r + 1) // j ≠ i }
  let φ : S ≃ ↥(dualCompleteEdge r i) :=
    { toFun := fun j ↦
        if h : i < j.1 then
          ⟨⟨(i, j.1), h⟩, mem_dualCompleteEdge_iff.mpr (Or.inl rfl)⟩
        else
          ⟨⟨(j.1, i), lt_of_le_of_ne (not_lt.mp h) j.2⟩,
            mem_dualCompleteEdge_iff.mpr (Or.inr rfl)⟩
      invFun := fun p ↦
        if h : p.1.1.1 = i then
          ⟨p.1.1.2, fun hEq ↦ absurd (h.trans hEq.symm) (ne_of_lt p.1.2)⟩
        else
          ⟨p.1.1.1, fun hEq ↦ by
            rcases mem_dualCompleteEdge_iff.mp p.2 with h1 | h2
            · exact h h1
            · exact absurd (hEq.trans h2.symm) (ne_of_lt p.1.2)⟩
      left_inv := fun j ↦ by
        dsimp only
        split_ifs with h1 h2 h3
        · rfl
        · exact absurd rfl h2
        · exfalso
          exact absurd h3 (ne_of_lt (lt_of_le_of_ne (not_lt.mp h1) j.2))
        · rfl
      right_inv := fun p ↦ by
        rcases mem_dualCompleteEdge_iff.mp p.2 with h1 | h2
        · have hlt : i < p.1.1.2 := lt_of_eq_of_lt h1.symm p.1.2
          simp only [h1, ↓reduceDIte, hlt]
          exact Subtype.ext (Subtype.ext (Prod.ext h1.symm rfl))
        · have hne : p.1.1.1 ≠ i := fun hEq ↦ absurd (hEq.trans h2.symm) (ne_of_lt p.1.2)
          have hnot : ¬ i < p.1.1.1 := not_lt.mpr ((le_of_lt p.1.2).trans_eq h2)
          simp only [hne, ↓reduceDIte, hnot]
          exact Subtype.ext (Subtype.ext (Prod.ext rfl h2.symm)) }
  have hS : Fintype.card S + 1 = r + 1 := by
    let ψ : Fin (r + 1) ≃ S ⊕ Unit :=
      { toFun := fun j ↦ if h : j = i then Sum.inr () else Sum.inl ⟨j, h⟩
        invFun := Sum.elim Subtype.val (fun _ ↦ i)
        left_inv := fun j ↦ by dsimp only; split_ifs <;> simp_all
        right_inv := fun x ↦ by
          rcases x with j | ⟨⟩
          · simp [j.2]
          · simp }
    have hψ := Fintype.card_congr ψ
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_unit] at hψ
    exact hψ.symm
  have hcard := Fintype.card_congr φ
  rw [Fintype.card_coe] at hcard
  omega

private lemma dualCompleteEdge_inter {r : ℕ} {i₁ i₂ : Fin (r + 1)} (hne : i₁ ≠ i₂) :
    dualCompleteEdge r i₁ ∩ dualCompleteEdge r i₂ =
      {⟨(min i₁ i₂, max i₁ i₂), min_lt_max.mpr hne⟩} := by
  ext p
  simp only [mem_inter, mem_dualCompleteEdge_iff, mem_singleton, Subtype.ext_iff, Prod.ext_iff]
  constructor
  · rintro ⟨h1 | h1, h2 | h2⟩
    · exact absurd (h1.symm.trans h2) hne
    · have hlt : i₁ < i₂ := h1 ▸ h2 ▸ p.2
      exact ⟨h1.trans (min_eq_left hlt.le).symm, h2.trans (max_eq_right hlt.le).symm⟩
    · have hlt : i₂ < i₁ := h2 ▸ h1 ▸ p.2
      exact ⟨h2.trans (min_eq_right hlt.le).symm, h1.trans (max_eq_left hlt.le).symm⟩
    · exact absurd (h1.symm.trans h2) hne
  · rintro ⟨h1, h2⟩
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · rw [min_eq_left hlt.le] at h1
      rw [max_eq_right hlt.le] at h2
      exact ⟨Or.inl h1, Or.inr h2⟩
    · rw [min_eq_right hlt.le] at h1
      rw [max_eq_left hlt.le] at h2
      exact ⟨Or.inr h2, Or.inl h1⟩

private lemma dualCompleteEdge_injective {r : ℕ} (hr : 2 ≤ r) :
    Function.Injective (dualCompleteEdge r) := by
  intro i₁ i₂ hEq
  by_contra hne
  have hcard := congrArg Finset.card (dualCompleteEdge_inter hne)
  rw [hEq, inter_self, card_dualCompleteEdge, card_singleton] at hcard
  omega

/-- The dual of the complete graph `K_{r+1}`: a linear `r`-uniform hypergraph on
`r * (r + 1) / 2` vertices with `r + 1` pairwise-intersecting hyperedges. -/
def dualComplete (r : ℕ) : UniformHypergraph r (DualCompleteVertex r) where
  edges := univ.image (dualCompleteEdge r)
  edge_card _ he := by
    rcases mem_image.mp he with ⟨i, _, rfl⟩
    exact card_dualCompleteEdge r i

private lemma edges_dualComplete (r : ℕ) :
    (dualComplete r).edges = univ.image (dualCompleteEdge r) := rfl

private lemma isLinear_dualComplete (r : ℕ) : (dualComplete r).IsLinear := by
  rw [isLinear_iff_card_inter_le_one]
  intro e₁ he₁ e₂ he₂ hne
  rw [edges_dualComplete] at he₁ he₂
  rcases mem_image.mp he₁ with ⟨i₁, _, rfl⟩
  rcases mem_image.mp he₂ with ⟨i₂, _, rfl⟩
  have hi : i₁ ≠ i₂ := fun h ↦ hne (congrArg _ h)
  rw [dualCompleteEdge_inter hi, card_singleton]

private lemma card_edges_dualComplete {r : ℕ} (hr : 2 ≤ r) :
    #(dualComplete r).edges = r + 1 := by
  rw [edges_dualComplete, card_image_of_injective _ (dualCompleteEdge_injective hr),
    card_univ, Fintype.card_fin]

private lemma dualComplete_edges_intersect {r : ℕ} (hr : 1 ≤ r) :
    ∀ e₁ ∈ (dualComplete r).edges, ∀ e₂ ∈ (dualComplete r).edges, (e₁ ∩ e₂).Nonempty := by
  intro e₁ he₁ e₂ he₂
  rw [edges_dualComplete] at he₁ he₂
  rcases mem_image.mp he₁ with ⟨i₁, _, rfl⟩
  rcases mem_image.mp he₂ with ⟨i₂, _, rfl⟩
  by_cases hi : i₁ = i₂
  · subst hi
    rw [inter_self]
    exact card_pos.mp (by rw [card_dualCompleteEdge]; omega)
  · rw [dualCompleteEdge_inter hi]
    exact singleton_nonempty _

private lemma not_embeds_loosePath_three_dualComplete {r : ℕ} (hr : 2 ≤ r) :
    ¬ (loosePath r 3).Embeds (dualComplete r) :=
  not_embeds_loosePath_three_of_edges_inter hr (dualComplete_edges_intersect (by omega))

end IntersectingAndDual

section SumUnionAndDenseReplacement

private def inlEdgeEmbedding (U V : Type*) : Finset U ↪ Finset (U ⊕ V) where
  toFun e := e.map Function.Embedding.inl
  inj' := Finset.map_injective Function.Embedding.inl

private def inrEdgeEmbedding (U V : Type*) : Finset V ↪ Finset (U ⊕ V) where
  toFun e := e.map Function.Embedding.inr
  inj' := Finset.map_injective Function.Embedding.inr

private lemma inlEdgeEmbedding_apply {U V : Type*} (e : Finset U) :
    inlEdgeEmbedding U V e = e.map Function.Embedding.inl := rfl

private lemma inrEdgeEmbedding_apply {U V : Type*} (e : Finset V) :
    inrEdgeEmbedding U V e = e.map Function.Embedding.inr := rfl

private def sumUnion {r : ℕ} {U V : Type*} [DecidableEq U] [DecidableEq V]
    (H₀ : UniformHypergraph r U) (H₁ : UniformHypergraph r V) :
    UniformHypergraph r (U ⊕ V) where
  edges := H₀.edges.map (inlEdgeEmbedding U V) ∪ H₁.edges.map (inrEdgeEmbedding U V)
  edge_card e he := by
    rcases mem_union.mp he with h₀ | h₁
    · rcases mem_map.mp h₀ with ⟨e₀, he₀, rfl⟩
      rw [inlEdgeEmbedding_apply, card_map, H₀.edge_card e₀ he₀]
    · rcases mem_map.mp h₁ with ⟨e₁, he₁, rfl⟩
      rw [inrEdgeEmbedding_apply, card_map, H₁.edge_card e₁ he₁]

private lemma edges_sumUnion {r : ℕ} {U V : Type*} [DecidableEq U] [DecidableEq V]
    (H₀ : UniformHypergraph r U) (H₁ : UniformHypergraph r V) :
    (sumUnion H₀ H₁).edges =
      H₀.edges.map (inlEdgeEmbedding U V) ∪ H₁.edges.map (inrEdgeEmbedding U V) := rfl

private lemma isLinear_sumUnion {r : ℕ} {U V : Type*} [DecidableEq U] [DecidableEq V]
    {H₀ : UniformHypergraph r U} {H₁ : UniformHypergraph r V}
    (h₀ : H₀.IsLinear) (h₁ : H₁.IsLinear) : (sumUnion H₀ H₁).IsLinear := by
  rw [isLinear_iff_card_inter_le_one]
  intro e₁ he₁ e₂ he₂ hne
  rw [edges_sumUnion] at he₁ he₂
  rcases mem_union.mp he₁ with h₁L | h₁R <;> rcases mem_union.mp he₂ with h₂L | h₂R
  · rcases mem_map.mp h₁L with ⟨a₁, ha₁, rfl⟩
    rcases mem_map.mp h₂L with ⟨a₂, ha₂, rfl⟩
    have hane : a₁ ≠ a₂ := fun h ↦ hne (congrArg _ h)
    refine card_le_one.mpr fun x hx y hy ↦ ?_
    rcases mem_inter.mp hx with ⟨hx₁, hx₂⟩
    rcases mem_inter.mp hy with ⟨hy₁, hy₂⟩
    rw [inlEdgeEmbedding_apply, mem_map] at hx₁ hx₂ hy₁ hy₂
    rcases hx₁ with ⟨u₁, hu₁, rfl⟩
    rcases hx₂ with ⟨u₁', hu₁', hEq₁⟩
    rcases hy₁ with ⟨v₁, hv₁, rfl⟩
    rcases hy₂ with ⟨v₁', hv₁', hEq₂⟩
    exact congrArg Sum.inl (card_le_one.mp (h₀.card_inter_le_one ha₁ ha₂ hane)
      u₁ (mem_inter.mpr ⟨hu₁, Sum.inl.inj hEq₁ ▸ hu₁'⟩)
      v₁ (mem_inter.mpr ⟨hv₁, Sum.inl.inj hEq₂ ▸ hv₁'⟩))
  · rcases mem_map.mp h₁L with ⟨a₁, _, rfl⟩
    rcases mem_map.mp h₂R with ⟨a₂, _, rfl⟩
    refine card_le_one.mpr fun x hx ↦ ?_
    rcases mem_inter.mp hx with ⟨hx₁, hx₂⟩
    rw [inlEdgeEmbedding_apply, mem_map] at hx₁
    rw [inrEdgeEmbedding_apply, mem_map] at hx₂
    rcases hx₁ with ⟨_, _, rfl⟩
    rcases hx₂ with ⟨_, _, hEq⟩
    exact absurd hEq Sum.inr_ne_inl
  · rcases mem_map.mp h₁R with ⟨a₁, _, rfl⟩
    rcases mem_map.mp h₂L with ⟨a₂, _, rfl⟩
    refine card_le_one.mpr fun x hx ↦ ?_
    rcases mem_inter.mp hx with ⟨hx₁, hx₂⟩
    rw [inrEdgeEmbedding_apply, mem_map] at hx₁
    rw [inlEdgeEmbedding_apply, mem_map] at hx₂
    rcases hx₁ with ⟨_, _, rfl⟩
    rcases hx₂ with ⟨_, _, hEq⟩
    exact absurd hEq Sum.inl_ne_inr
  · rcases mem_map.mp h₁R with ⟨a₁, ha₁, rfl⟩
    rcases mem_map.mp h₂R with ⟨a₂, ha₂, rfl⟩
    have hane : a₁ ≠ a₂ := fun h ↦ hne (congrArg _ h)
    refine card_le_one.mpr fun x hx y hy ↦ ?_
    rcases mem_inter.mp hx with ⟨hx₁, hx₂⟩
    rcases mem_inter.mp hy with ⟨hy₁, hy₂⟩
    rw [inrEdgeEmbedding_apply, mem_map] at hx₁ hx₂ hy₁ hy₂
    rcases hx₁ with ⟨u₁, hu₁, rfl⟩
    rcases hx₂ with ⟨u₁', hu₁', hEq₁⟩
    rcases hy₁ with ⟨v₁, hv₁, rfl⟩
    rcases hy₂ with ⟨v₁', hv₁', hEq₂⟩
    exact congrArg Sum.inr (card_le_one.mp (h₁.card_inter_le_one ha₁ ha₂ hane)
      u₁ (mem_inter.mpr ⟨hu₁, Sum.inr.inj hEq₁ ▸ hu₁'⟩)
      v₁ (mem_inter.mpr ⟨hv₁, Sum.inr.inj hEq₂ ▸ hv₁'⟩))

private lemma card_edges_sumUnion {r : ℕ} (hr : 1 ≤ r) {U V : Type*} [DecidableEq U]
    [DecidableEq V] (H₀ : UniformHypergraph r U) (H₁ : UniformHypergraph r V) :
    #(sumUnion H₀ H₁).edges = #H₀.edges + #H₁.edges := by
  have hdisj : Disjoint
      (H₀.edges.map (inlEdgeEmbedding U V))
      (H₁.edges.map (inrEdgeEmbedding U V)) := by
    rw [Finset.disjoint_left]
    intro e he₀ he₁
    rcases mem_map.mp he₀ with ⟨a₀, ha₀, rfl⟩
    rcases mem_map.mp he₁ with ⟨a₁, _, hEq⟩
    obtain ⟨u, hu⟩ := card_pos.mp (by rw [H₀.edge_card a₀ ha₀]; omega : 0 < #a₀)
    have hmem : Sum.inl u ∈ a₁.map Function.Embedding.inr := by
      rw [← inrEdgeEmbedding_apply, hEq, inlEdgeEmbedding_apply]
      exact mem_map_of_mem Function.Embedding.inl hu
    rcases mem_map.mp hmem with ⟨_, _, h⟩
    exact absurd h Sum.inr_ne_inl
  rw [edges_sumUnion, card_union_of_disjoint hdisj, card_map, card_map]

private def boolPairEquivSum.{u} (U V : Type u) :
    (Σ b : Bool, Bool.rec U V b) ≃ U ⊕ V where
  toFun p := match p with
    | ⟨false, u⟩ => Sum.inl u
    | ⟨true, v⟩ => Sum.inr v
  invFun x := match x with
    | Sum.inl u => ⟨false, u⟩
    | Sum.inr v => ⟨true, v⟩
  left_inv p := by rcases p with ⟨_ | _, _⟩ <;> rfl
  right_inv x := by rcases x with _ | _ <;> rfl

private lemma sumUnion_iso_sigmaUnion.{u} {r : ℕ} {U V : Type u} [DecidableEq U] [DecidableEq V]
    (H₀ : UniformHypergraph r U) (H₁ : UniformHypergraph r V) :
    let F : ∀ b : Bool, UniformHypergraph r (Bool.rec U V b) := fun b ↦ match b with
      | false => H₀
      | true => H₁
    let _ : ∀ b : Bool, DecidableEq (Bool.rec U V b) := fun b ↦ match b with
      | false => inferInstance
      | true => inferInstance
    (sigmaUnion F).IsIso (sumUnion H₀ H₁) := by
  intro F hdec
  refine isIso_iff.mpr ⟨⟨boolPairEquivSum U V, fun e _ ↦ ?_⟩⟩
  rw [mem_edges_sigmaUnion_iff, edges_sumUnion, mem_union]
  constructor
  · rintro ⟨b, e₀, he₀, rfl⟩
    cases b
    · refine Or.inl (mem_map.mpr ⟨e₀, he₀, ?_⟩)
      rw [inlEdgeEmbedding_apply]
      ext x
      rcases x with u | v <;> simp [boolPairEquivSum]
    · refine Or.inr (mem_map.mpr ⟨e₀, he₀, ?_⟩)
      rw [inrEdgeEmbedding_apply]
      ext x
      rcases x with u | v <;> simp [boolPairEquivSum]
  · rintro (hL | hR)
    · rcases mem_map.mp hL with ⟨e₀, he₀, hEq⟩
      refine ⟨false, e₀, he₀, ?_⟩
      apply Finset.map_injective (boolPairEquivSum U V).toEmbedding
      rw [← hEq, inlEdgeEmbedding_apply, Finset.map_map]
      ext x
      simp [boolPairEquivSum]
    · rcases mem_map.mp hR with ⟨e₀, he₀, hEq⟩
      refine ⟨true, e₀, he₀, ?_⟩
      apply Finset.map_injective (boolPairEquivSum U V).toEmbedding
      rw [← hEq, inrEdgeEmbedding_apply, Finset.map_map]
      ext x
      simp [boolPairEquivSum]

private lemma not_embeds_loosePath_three_sumUnion.{u} {r : ℕ} (hr : 2 ≤ r) {U V : Type u}
    [DecidableEq U] [DecidableEq V] {H₀ : UniformHypergraph r U} {H₁ : UniformHypergraph r V}
    (h₀ : ¬ (loosePath r 3).Embeds H₀) (h₁ : ¬ (loosePath r 3).Embeds H₁) :
    ¬ (loosePath r 3).Embeds (sumUnion H₀ H₁) := by
  let F : ∀ b : Bool, UniformHypergraph r (Bool.rec U V b) := fun b ↦ match b with
    | false => H₀
    | true => H₁
  let _ : ∀ b : Bool, DecidableEq (Bool.rec U V b) := fun b ↦ match b with
    | false => inferInstance
    | true => inferInstance
  rcases isIso_iff.mp (sumUnion_iso_sigmaUnion H₀ H₁) with ⟨φ⟩
  intro hemb
  rcases embeds_iff.mp hemb with ⟨f, hf⟩
  have hsig : (loosePath r 3).Embeds (sigmaUnion F) :=
    (φ.symm.isInducedEmbed.isEmbed.comp hf).embeds
  rw [(isLooseHypertree_loosePath hr 3).embeds_sigmaUnion_iff (by omega : 1 ≤ r)] at hsig
  rcases hsig with ⟨b, hb⟩
  cases b
  · exact h₀ hb
  · exact h₁ hb

private lemma not_embeds_loosePath_three_mapEquiv {r : ℕ} {U V : Type*}
    [DecidableEq U] [DecidableEq V] (φ : U ≃ V) {G : UniformHypergraph r U}
    (hnot : ¬ (loosePath r 3).Embeds G) : ¬ (loosePath r 3).Embeds (G.mapEquiv φ) := by
  intro hemb
  rcases embeds_iff.mp hemb with ⟨f, hf⟩
  exact hnot ((G.isoMapEquiv φ).symm.isInducedEmbed.isEmbed.comp hf).embeds

private lemma isLinear_loosePath {r k : ℕ} (hr : 2 ≤ r) : (loosePath r k).IsLinear :=
  isLinear_iff_card_inter_le_one.mpr fun _ he₁ _ he₂ hne ↦
    (isLooseHypertree_loosePath hr k).isLooseForest.card_inter_le_one he₁ he₂ hne

private lemma exists_dense_linear_not_embeds_loosePath_three {r d : ℕ}
    (hr : 3 ≤ r) (hd : r + 1 ≤ d) :
    ∃ G : UniformHypergraph r (Fin (1 + d * (r - 1))),
      G.IsLinear ∧ ¬ (loosePath r 3).Embeds G ∧ d < #G.edges := by
  let m : ℕ := 1 + d * (r - 1)
  by_cases hr3 : r = 3
  · subst hr3
    let q : ℕ := m / 7
    have hm9 : 9 ≤ m := by
      dsimp only [m]
      omega
    have hq_pos : 1 ≤ q := Nat.div_pos (by omega) (by omega)
    have hq_le : 7 * q ≤ m := Nat.mul_div_le m 7
    have hlt_edges : d < 7 * q := by
      have hm_lt : m < 7 * (q + 1) := by
        have := Nat.lt_mul_div_succ m (by omega : 0 < 7)
        omega
      dsimp only [m] at hm_lt ⊢
      omega
    have hcard : Fintype.card ((Fin q × Fin 7) ⊕ Fin (m - 7 * q)) = Fintype.card (Fin m) := by
      rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
        Fintype.card_fin, Fintype.card_fin]
      omega
    let φ : (Fin q × Fin 7) ⊕ Fin (m - 7 * q) ≃ Fin m := Fintype.equivOfCardEq hcard
    let G₀ := sumUnion (disjointCopies q fanoBIBDHypergraph) (empty 3 (Fin (m - 7 * q)))
    let G : UniformHypergraph 3 (Fin m) := G₀.mapEquiv φ
    refine ⟨G, ?_, ?_, ?_⟩
    · rw [isLinear_mapEquiv]
      exact isLinear_sumUnion (isLinear_fanoBIBDHypergraph.disjointCopies q) isLinear_empty
    · refine not_embeds_loosePath_three_mapEquiv φ ?_
      refine not_embeds_loosePath_three_sumUnion (by omega) ?_ ?_
      · rw [(isLooseHypertree_loosePath (by omega : 2 ≤ 3) 3).embeds_disjointCopies_iff
          (by omega : 1 ≤ 3) hq_pos]
        exact not_embeds_loosePath_three_fano
      · intro hb
        have hle := card_edges_le_of_embeds hb
        rw [card_edges_loosePath (by omega : 2 ≤ 3), edges_empty, card_empty] at hle
        omega
    · rw [card_edges_mapEquiv, card_edges_sumUnion (by omega : 1 ≤ 3),
        card_edges_disjointCopies (by omega : 1 ≤ 3), card_edges_fanoBIBDHypergraph,
        edges_empty, card_empty, add_zero, mul_comm]
      exact hlt_edges
  · have hr4 : 4 ≤ r := by omega
    let V₀ : ℕ := r * (r + 1) / 2
    have hV₀_mul : 2 * V₀ = r * (r + 1) := by
      have heven : 2 ∣ r * (r + 1) := by
        rcases Nat.even_or_odd r with ⟨k, hk⟩ | ⟨k, hk⟩
        · exact ⟨k * (r + 1), by rw [hk]; ring⟩
        · exact ⟨r * (k + 1), by rw [hk]; ring⟩
      dsimp only [V₀]
      exact Nat.mul_div_cancel' heven
    by_cases hd1 : d = r + 1
    · have hm_eq : m = r ^ 2 := by
        dsimp only [m]
        rw [hd1]
        zify [show 1 ≤ r by omega]
        ring
      have hfit : V₀ + r ≤ m := by
        have h2 : 2 * (V₀ + r) ≤ 2 * (r ^ 2) := by
          rw [Nat.mul_add, hV₀_mul]
          nlinarith
        omega
      have hcard :
          Fintype.card (DualCompleteVertex r ⊕ (Fin (1 + (r - 1) * 1) ⊕ Fin (m - (V₀ + r)))) =
            Fintype.card (Fin m) := by
        rw [Fintype.card_sum, Fintype.card_sum, card_dualCompleteVertex, Fintype.card_fin,
          Fintype.card_fin, Fintype.card_fin]
        change V₀ + (1 + (r - 1) * 1 + (m - (V₀ + r))) = m
        omega
      let φ : DualCompleteVertex r ⊕ (Fin (1 + (r - 1) * 1) ⊕ Fin (m - (V₀ + r))) ≃ Fin m :=
        Fintype.equivOfCardEq hcard
      let G₀ := sumUnion (dualComplete r) (sumUnion (loosePath r 1) (empty r (Fin (m - (V₀ + r)))))
      let G : UniformHypergraph r (Fin m) := G₀.mapEquiv φ
      refine ⟨G, ?_, ?_, ?_⟩
      · rw [isLinear_mapEquiv]
        exact isLinear_sumUnion (isLinear_dualComplete r)
          (isLinear_sumUnion (isLinear_loosePath (by omega : 2 ≤ r)) isLinear_empty)
      · refine not_embeds_loosePath_three_mapEquiv φ ?_
        refine not_embeds_loosePath_three_sumUnion (by omega)
          (not_embeds_loosePath_three_dualComplete (by omega : 2 ≤ r))
          (not_embeds_loosePath_three_sumUnion (by omega) ?_ ?_)
        · intro hi
          have hle := card_edges_le_of_embeds hi
          rw [card_edges_loosePath (by omega : 2 ≤ r),
            card_edges_loosePath (by omega : 2 ≤ r)] at hle
          omega
        · intro hi
          have hle := card_edges_le_of_embeds hi
          rw [card_edges_loosePath (by omega : 2 ≤ r), edges_empty, card_empty] at hle
          omega
      · rw [card_edges_mapEquiv, card_edges_sumUnion (by omega : 1 ≤ r),
          card_edges_sumUnion (by omega : 1 ≤ r), card_edges_dualComplete (by omega : 2 ≤ r),
          card_edges_loosePath (by omega : 2 ≤ r), edges_empty, card_empty]
        omega
    · by_cases hd2 : d = r + 2
      · have hm_eq : m = r ^ 2 + r - 1 := by
          dsimp only [m]
          rw [hd2]
          zify [show 1 ≤ r by omega, show 1 ≤ r ^ 2 + r by nlinarith]
          ring
        have hfit : V₀ + (1 + (r - 1) * 2) ≤ m := by
          have h2 : 2 * (V₀ + (1 + (r - 1) * 2)) ≤ 2 * m := by
            rw [Nat.mul_add, hV₀_mul, hm_eq]
            zify [show 1 ≤ r by omega, show 1 ≤ r ^ 2 + r by nlinarith]
            nlinarith
          omega
        have hcard :
            Fintype.card
              (DualCompleteVertex r ⊕
                (Fin (1 + (r - 1) * 2) ⊕ Fin (m - (V₀ + (1 + (r - 1) * 2))))) =
              Fintype.card (Fin m) := by
          rw [Fintype.card_sum, Fintype.card_sum, card_dualCompleteVertex, Fintype.card_fin,
            Fintype.card_fin, Fintype.card_fin]
          change V₀ + (1 + (r - 1) * 2 + (m - (V₀ + (1 + (r - 1) * 2)))) = m
          omega
        let φ :
            DualCompleteVertex r ⊕
              (Fin (1 + (r - 1) * 2) ⊕ Fin (m - (V₀ + (1 + (r - 1) * 2)))) ≃ Fin m :=
          Fintype.equivOfCardEq hcard
        let G₀ := sumUnion (dualComplete r)
          (sumUnion (loosePath r 2) (empty r (Fin (m - (V₀ + (1 + (r - 1) * 2))))))
        let G : UniformHypergraph r (Fin m) := G₀.mapEquiv φ
        refine ⟨G, ?_, ?_, ?_⟩
        · rw [isLinear_mapEquiv]
          exact isLinear_sumUnion (isLinear_dualComplete r)
            (isLinear_sumUnion (isLinear_loosePath (by omega : 2 ≤ r)) isLinear_empty)
        · refine not_embeds_loosePath_three_mapEquiv φ ?_
          refine not_embeds_loosePath_three_sumUnion (by omega)
            (not_embeds_loosePath_three_dualComplete (by omega : 2 ≤ r))
            (not_embeds_loosePath_three_sumUnion (by omega) ?_ ?_)
          · intro hi
            have hle := card_edges_le_of_embeds hi
            rw [card_edges_loosePath (by omega : 2 ≤ r),
              card_edges_loosePath (by omega : 2 ≤ r)] at hle
            omega
          · intro hi
            have hle := card_edges_le_of_embeds hi
            rw [card_edges_loosePath (by omega : 2 ≤ r), edges_empty, card_empty] at hle
            omega
        · rw [card_edges_mapEquiv, card_edges_sumUnion (by omega : 1 ≤ r),
            card_edges_sumUnion (by omega : 1 ≤ r), card_edges_dualComplete (by omega : 2 ≤ r),
            card_edges_loosePath (by omega : 2 ≤ r), edges_empty, card_empty]
          omega
      · have hd3 : r + 3 ≤ d := by omega
        have hV₀_pos : 0 < V₀ := by
          have : 0 < 2 * V₀ := by rw [hV₀_mul]; positivity
          omega
        let q : ℕ := m / V₀
        have hq2 : 2 ≤ q := by
          refine (Nat.le_div_iff_mul_le hV₀_pos).mpr ?_
          have h2V₀ : 2 * (2 * V₀) ≤ 2 * m := by
            rw [hV₀_mul]
            have hm_ge : 1 + (r + 3) * (r - 1) ≤ m := by
              dsimp only [m]
              exact Nat.add_le_add_left (Nat.mul_le_mul_right _ hd3) 1
            zify [show 1 ≤ r by omega] at hm_ge ⊢
            nlinarith
          omega
        have hq_le : q * V₀ ≤ m := by
          rw [mul_comm]
          exact Nat.mul_div_le m V₀
        have hlt_edges : d < q * (r + 1) := by
          by_contra hle
          have hd_ge : q * (r + 1) ≤ d := by omega
          have hm_lt : m < (q + 1) * V₀ := by
            rw [mul_comm]
            exact Nat.lt_mul_div_succ m hV₀_pos
          have hm_ge : 1 + q * (r + 1) * (r - 1) ≤ m := by
            dsimp only [m]
            exact Nat.add_le_add_left (Nat.mul_le_mul_right _ hd_ge) 1
          have h2 : 2 * (1 + q * (r + 1) * (r - 1)) < 2 * ((q + 1) * V₀) := by omega
          have h2' : 2 * (1 + q * (r + 1) * (r - 1)) < (q + 1) * (r * (r + 1)) := by
            calc 2 * (1 + q * (r + 1) * (r - 1))
                < 2 * ((q + 1) * V₀) := h2
              _ = (q + 1) * (2 * V₀) := by ring
              _ = (q + 1) * (r * (r + 1)) := by rw [hV₀_mul]
          have hZ : (2 : ℤ) * (1 + (q : ℤ) * ((r : ℤ) + 1) * ((r : ℤ) - 1)) <
              ((q : ℤ) + 1) * ((r : ℤ) * ((r : ℤ) + 1)) := by
            zify [show 1 ≤ r by omega] at h2'
            exact h2'
          have hrZ : (4 : ℤ) ≤ (r : ℤ) := by exact_mod_cast hr4
          have hqZ : (2 : ℤ) ≤ (q : ℤ) := by exact_mod_cast hq2
          have hgap : 0 ≤ ((r : ℤ) + 1) * ((q : ℤ) * ((r : ℤ) - 2) - (r : ℤ)) := by
            have h1 : (r : ℤ) ≤ (q : ℤ) * ((r : ℤ) - 2) := by nlinarith
            nlinarith
          have hidentity : ((q : ℤ) + 1) * ((r : ℤ) * ((r : ℤ) + 1)) -
              (2 : ℤ) * (1 + (q : ℤ) * ((r : ℤ) + 1) * ((r : ℤ) - 1)) =
              -2 - ((r : ℤ) + 1) * ((q : ℤ) * ((r : ℤ) - 2) - (r : ℤ)) := by ring
          linarith
        have hcard :
            Fintype.card ((Fin q × DualCompleteVertex r) ⊕ Fin (m - q * V₀)) =
              Fintype.card (Fin m) := by
          rw [Fintype.card_sum, Fintype.card_prod, card_dualCompleteVertex, Fintype.card_fin,
            Fintype.card_fin, Fintype.card_fin]
          change q * V₀ + (m - q * V₀) = m
          omega
        let φ : (Fin q × DualCompleteVertex r) ⊕ Fin (m - q * V₀) ≃ Fin m :=
          Fintype.equivOfCardEq hcard
        let G₀ := sumUnion (disjointCopies q (dualComplete r)) (empty r (Fin (m - q * V₀)))
        let G : UniformHypergraph r (Fin m) := G₀.mapEquiv φ
        refine ⟨G, ?_, ?_, ?_⟩
        · rw [isLinear_mapEquiv]
          exact isLinear_sumUnion ((isLinear_dualComplete r).disjointCopies q) isLinear_empty
        · refine not_embeds_loosePath_three_mapEquiv φ ?_
          refine not_embeds_loosePath_three_sumUnion (by omega) ?_ ?_
          · rw [(isLooseHypertree_loosePath (by omega : 2 ≤ r) 3).embeds_disjointCopies_iff
              (by omega : 1 ≤ r) (by omega : 1 ≤ q)]
            exact not_embeds_loosePath_three_dualComplete (by omega : 2 ≤ r)
          · intro hb
            have hle := card_edges_le_of_embeds hb
            rw [card_edges_loosePath (by omega : 2 ≤ r), edges_empty, card_empty] at hle
            omega
        · rw [card_edges_mapEquiv, card_edges_sumUnion (by omega : 1 ≤ r),
            card_edges_disjointCopies (by omega : 1 ≤ r),
            card_edges_dualComplete (by omega : 2 ≤ r), edges_empty, card_empty, add_zero]
          exact hlt_edges

end SumUnionAndDenseReplacement

section ExtremalZeroHighDeg

/-- Every extremal `P_3^r`-free linear `r`-uniform hypergraph `H` on `Fin n` (`3 ≤ r`) has zero
vertices of degree at least `r + 1`, i.e., `highDegCount H (r + 1) = 0`. -/
theorem highDegCount_eq_zero_of_eq_linearExtremalNumber_loosePath_three {r n : ℕ} (hr : 3 ≤ r)
    {H : UniformHypergraph r (Fin n)} (hH : H.IsLinear) (hfree : ¬ (loosePath r 3).Embeds H)
    (hatt : #H.edges = linearExtremalNumber (loosePath r 3) n) :
    highDegCount H (r + 1) = 0 := by
  by_contra hne
  have hpos : 0 < highDegCount H (r + 1) := Nat.pos_of_ne_zero hne
  rw [highDegCount_def] at hpos
  obtain ⟨v, hv⟩ := card_pos.mp hpos
  have hd : r + 1 ≤ H.degree v := (mem_filter.mp hv).2
  let S : Finset (Fin n) := insert v ((H.incEdges v).biUnion (fun e ↦ e.erase v))
  have hv_not : v ∉ (H.incEdges v).biUnion (fun e ↦ e.erase v) := by
    simp [mem_biUnion, mem_erase]
  have hdisj : ((H.incEdges v) : Set (Finset (Fin n))).PairwiseDisjoint (fun e ↦ e.erase v) := by
    intro e₁ he₁ e₂ he₂ hne_e
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro y hy₁ hy₂
    rcases mem_erase.mp hy₁ with ⟨hyv, hye₁⟩
    rcases mem_erase.mp hy₂ with ⟨_, hye₂⟩
    have he₁_inc := mem_incEdges_iff.mp he₁
    have he₂_inc := mem_incEdges_iff.mp he₂
    exact hne_e (hH.eq_of_pair_subset he₁_inc.1 he₂_inc.1 hyv.symm
      he₁_inc.2 hye₁ he₂_inc.2 hye₂)
  have hS_card : #S = 1 + H.degree v * (r - 1) := by
    dsimp only [S]
    rw [card_insert_of_notMem hv_not, card_biUnion hdisj]
    have hsum : ∑ e ∈ H.incEdges v, #(e.erase v) = H.degree v * (r - 1) := by
      calc ∑ e ∈ H.incEdges v, #(e.erase v)
          = ∑ _e ∈ H.incEdges v, (r - 1) := by
              refine sum_congr rfl fun e he ↦ ?_
              have hinc := mem_incEdges_iff.mp he
              rw [card_erase_of_mem hinc.2, H.edge_card e hinc.1]
        _ = H.degree v * (r - 1) := by rw [sum_const, ← degree_def, smul_eq_mul]
    rw [hsum, add_comm]
  let V' : Finset (Fin n) := univ \ S
  have hE'_sub : H.edges \ H.incEdges v ⊆ (H.induce V').edges := by
    intro f hf
    rcases mem_sdiff.mp hf with ⟨hfH, hf_not_inc⟩
    refine mem_induce_edges_iff.mpr ⟨hfH, fun x hxf ↦ ?_⟩
    refine mem_sdiff.mpr ⟨mem_univ x, fun hxS ↦ ?_⟩
    have hv_not_f : v ∉ f := fun hvf ↦ hf_not_inc (mem_incEdges_iff.mpr ⟨hfH, hvf⟩)
    rcases mem_insert.mp hxS with rfl | hbu
    · exact hv_not_f hxf
    · rcases mem_biUnion.mp hbu with ⟨e₁, he₁, hxer⟩
      rcases mem_erase.mp hxer with ⟨hxv, hxe₁⟩
      exact hv_not_f (mem_of_mem_incEdges_of_mem_edge_of_not_embeds_loosePath_three
        (by omega : 2 ≤ r) hH hfree hd he₁ hxe₁ hxv hfH hxf)
  have hinc_sub : H.incEdges v ⊆ H.edges := fun _ he ↦ (mem_incEdges_iff.mp he).1
  have hrem_edges : #H.edges - H.degree v ≤ #(H.restrict V').edges := by
    rw [card_edges_restrict]
    have h1 := card_sdiff_add_card_eq_card hinc_sub
    have h2 : #(H.incEdges v) = H.degree v := (degree_def H v).symm
    have h3 : #(H.edges \ H.incEdges v) ≤ #(H.induce V').edges := card_le_card hE'_sub
    omega
  obtain ⟨G, hG_lin, hG_free, hG_edges⟩ :=
    exists_dense_linear_not_embeds_loosePath_three hr hd
  have hcard : Fintype.card (↥V' ⊕ Fin (1 + H.degree v * (r - 1))) = Fintype.card (Fin n) := by
    rw [Fintype.card_sum, Fintype.card_coe, Fintype.card_fin, ← hS_card]
    have h1 := card_sdiff_add_card_eq_card (subset_univ S)
    rwa [card_univ] at h1
  let φ : ↥V' ⊕ Fin (1 + H.degree v * (r - 1)) ≃ Fin n := Fintype.equivOfCardEq hcard
  let H' : UniformHypergraph r (Fin n) := (sumUnion (H.restrict V') G).mapEquiv φ
  have hH'_lin : H'.IsLinear := by
    rw [isLinear_mapEquiv]
    exact isLinear_sumUnion (hH.restrict V') hG_lin
  have hH'_free : ¬ (loosePath r 3).Embeds H' := by
    refine not_embeds_loosePath_three_mapEquiv φ ?_
    refine not_embeds_loosePath_three_sumUnion (by omega) ?_ hG_free
    intro hemb
    rcases embeds_iff.mp hemb with ⟨f, hf⟩
    exact hfree ((H.isInducedEmbed_restrict V').isEmbed.comp hf).embeds
  have hH'_edges : #H.edges < #H'.edges := by
    rw [card_edges_mapEquiv, card_edges_sumUnion (by omega : 1 ≤ r)]
    have hdeg_le : H.degree v ≤ #H.edges := by
      rw [degree_def]
      exact card_le_card hinc_sub
    omega
  have hle_ext : #H'.edges ≤ linearExtremalNumber (loosePath r 3) n :=
    card_edges_le_linearExtremalNumber hH'_free hH'_lin
  omega

/-- Joint non-vacuity witness for
`highDegCount_eq_zero_of_eq_linearExtremalNumber_loosePath_three`: for every `3 ≤ r` and `n : ℕ`,
there exists an extremal `P_3^r`-free linear `r`-uniform hypergraph `H` on `Fin n` (for which
`highDegCount H (r + 1) = 0`). -/
theorem exists_extremal_loosePath_three_highDegCount_zero {r : ℕ} (hr : 3 ≤ r) (n : ℕ) :
    ∃ H : UniformHypergraph r (Fin n),
      H.IsLinear ∧ ¬ (loosePath r 3).Embeds H ∧
      #H.edges = linearExtremalNumber (loosePath r 3) n ∧
      highDegCount H (r + 1) = 0 := by
  obtain ⟨H, hH, hfree, hatt, _⟩ := linearExtremalNumber_loosePath_three_le (by omega : 2 ≤ r) n
  exact ⟨H, hH, hfree, hatt,
    highDegCount_eq_zero_of_eq_linearExtremalNumber_loosePath_three hr hH hfree hatt⟩

end ExtremalZeroHighDeg

end Papers.arxiv_2604_10467
