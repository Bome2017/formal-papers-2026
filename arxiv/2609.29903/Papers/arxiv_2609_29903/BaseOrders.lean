module

/- Source paper attribution (adapted work):
   Author: Chunqiu Fang (Chun-Qiu Fang).
   Title: "On the Exact Turán Number of $F^-_{4,3}$", arXiv:2609.29903 (v1, 2026-09-24),
   https://arxiv.org/abs/2609.29903v1.
   Copyright © 2026 Chunqiu Fang, retained under Creative Commons Attribution 4.0 International
   (CC BY 4.0): https://creativecommons.org/licenses/by/4.0/
   Legal code & Section 5 disclaimer of warranties:
   https://creativecommons.org/licenses/by/4.0/legalcode
   Adaptation notice: AI-generated Lean 4 formalization adapted from the source preprint; the
   original work is provided without warranties, and this adaptation does not imply author
   endorsement. -/

public import Papers.arxiv_2609_29903.BipartiteBounds
public import Papers.arxiv_2609_29903.ForbiddenGraphs

import Papers.arxiv_2609_29903.CliqueLinks
import Papers.arxiv_2609_29903.SevenVertices
import Papers.arxiv_2609_29903.SixVertexLinks

/-!
# Base-Order Estimates for `n ∈ {8, 9, 11}` in the $F^-_{4,3}$ Turán Problem

This module establishes the six-set, five-clique, and four-set deletion estimates for the base
orders `n ∈ {8, 9, 11}` of the four-step induction in Chunqiu Fang's proof of the exact Turán
number of $F^-_{4,3}$ (`arXiv:2609.29903v1`):

1. **Six-set `≤ 18`-edge bound for `n ∈ {9, 11}`**:
   `card_induce_edges_le_eighteen_of_card_nine_or_eleven` proves that in an $F^-_{4,3}$-free
   `3`-uniform hypergraph `H` on `9` or `11` vertices with `#H.edges ≥ b(n)`, every `6`-element
   vertex subset induces at most `18` hyperedges.
2. **$K_5^{(3)}$-freeness for `n ∈ {9, 11}`**:
   `not_embeds_complete_five_of_card_nine_or_eleven` rules out any complete `5`-element vertex set
   under the same hypotheses.
3. **Four-set deletion estimates for `n ∈ {8, 9, 11}`**:
   `card_induce_compl_le_balancedBipartiteCount_of_card_eight` and
   `card_induce_compl_le_balancedBipartiteCount_of_card_nine_or_eleven` verify the deletion bound
   `#(H.induce (univ \ R)).edges ≤ b(n - 4)` for every `4`-element vertex set `R`.

## Main declarations

- `TauCeti.UniformHypergraph.card_induce_edges_le_eighteen_of_card_nine_or_eleven`
- `TauCeti.UniformHypergraph.not_embeds_complete_five_of_card_nine_or_eleven`
- `TauCeti.UniformHypergraph.card_induce_compl_le_balancedBipartiteCount_of_card_eight`
- `TauCeti.UniformHypergraph.card_induce_compl_le_balancedBipartiteCount_of_card_nine_or_eleven`

## Source correspondence

All labels below refer to `arXiv:2609.29903v1` (`The_Exact_Turan_Number_of_F43.tex`):

- `\label{lem:bases}` (orders `8`, `9`, and `11`):
  `card_induce_edges_le_eighteen_of_card_nine_or_eleven`,
  `not_embeds_complete_five_of_card_nine_or_eleven`,
  `card_induce_compl_le_balancedBipartiteCount_of_card_eight`,
  `card_induce_compl_le_balancedBipartiteCount_of_card_nine_or_eleven`.
- `\label{eq:base-six-lower}`: used inside
  `card_induce_edges_le_eighteen_of_card_nine_or_eleven`.

## Formalization Notes

None.
-/

public section

open Finset

namespace TauCeti.UniformHypergraph

/-! ### Double-counting and pair-splitting helpers -/

section Helpers

private lemma card_induce_compl_le_choose_three {V : Type*} [Fintype V] [DecidableEq V]
    (H : UniformHypergraph 3 V) (S : Finset V) :
    #(H.induce (univ \ S)).edges ≤ (Fintype.card V - #S).choose 3 := by
  rw [edges_induce]
  exact (H.card_filter_edges_le (univ \ S)).trans_eq
    (by rw [card_sdiff_of_subset (subset_univ S), card_univ])

private lemma sum_coreWeight_pair_split {V : Type*} [DecidableEq V]
    {H : UniformHypergraph 3 V} {Y U E : Finset V} (hEU : E ⊆ U) {c₁ c₂ c₃ : ℕ}
    (hc₁ : ∀ P ∈ E.powersetCard 2, H.coreWeight Y P ≤ c₁)
    (hc₂ : ∀ P ∈ (U \ E).powersetCard 2, H.coreWeight Y P ≤ c₂)
    (hc₃ : ∀ u ∈ E, ∀ z ∈ U \ E, H.coreWeight Y {u, z} ≤ c₃) :
    ∑ P ∈ U.powersetCard 2, H.coreWeight Y P ≤
      c₁ * (#E).choose 2 + c₂ * (#(U \ E)).choose 2 + c₃ * (#E * #(U \ E)) := by
  let P₁ : Finset (Finset V) := E.powersetCard 2
  let P₂ : Finset (Finset V) := (U \ E).powersetCard 2
  let P₃ : Finset (Finset V) := (E ×ˢ (U \ E)).image fun p ↦ ({p.1, p.2} : Finset V)
  have hpart : U.powersetCard 2 = (P₁ ∪ P₂) ∪ P₃ := by
    ext P
    simp only [P₁, P₂, P₃, mem_union, mem_powersetCard, mem_image, mem_product, mem_sdiff]
    constructor
    · rintro ⟨hPU, hP2⟩
      rcases card_eq_two.mp hP2 with ⟨x, y, hxy, rfl⟩
      have hxU : x ∈ U := hPU (mem_insert_self x {y})
      have hyU : y ∈ U := hPU (mem_insert_of_mem (mem_singleton_self y))
      by_cases hxE : x ∈ E <;> by_cases hyE : y ∈ E
      · exact Or.inl (Or.inl ⟨insert_subset hxE (singleton_subset_iff.mpr hyE), hP2⟩)
      · exact Or.inr ⟨(x, y), ⟨hxE, hyU, hyE⟩, rfl⟩
      · exact Or.inr ⟨(y, x), ⟨hyE, hxU, hxE⟩, pair_comm y x⟩
      · exact Or.inl (Or.inr ⟨insert_subset (mem_sdiff.mpr ⟨hxU, hxE⟩)
          (singleton_subset_iff.mpr (mem_sdiff.mpr ⟨hyU, hyE⟩)), hP2⟩)
    · rintro ((⟨hPE, hP2⟩ | ⟨hPD, hP2⟩) | ⟨⟨u, z⟩, ⟨huE, hzU, hzE⟩, rfl⟩)
      · exact ⟨hPE.trans hEU, hP2⟩
      · exact ⟨hPD.trans sdiff_subset, hP2⟩
      · exact ⟨insert_subset (hEU huE) (singleton_subset_iff.mpr hzU),
          card_pair fun hEq ↦ hzE (hEq ▸ huE)⟩
  have hdisj₁₂ : Disjoint P₁ P₂ := disjoint_left.mpr fun P hP₁ hP₂ ↦ by
    rcases mem_powersetCard.mp hP₁ with ⟨hPE, hPcard⟩
    rcases card_pos.mp (by omega : 0 < #P) with ⟨x, hxP⟩
    exact (mem_sdiff.mp ((mem_powersetCard.mp hP₂).1 hxP)).2 (hPE hxP)
  have hdisj₁₂₃ : Disjoint (P₁ ∪ P₂) P₃ := disjoint_left.mpr fun P hP₁₂ hP₃ ↦ by
    rcases mem_image.mp hP₃ with ⟨⟨u, z⟩, huz, rfl⟩
    rcases mem_product.mp huz with ⟨huE, hzD⟩
    rcases mem_union.mp hP₁₂ with hP₁ | hP₂
    · exact (mem_sdiff.mp hzD).2 ((mem_powersetCard.mp hP₁).1 (mem_insert_of_mem
        (mem_singleton_self z)))
    · exact (mem_sdiff.mp ((mem_powersetCard.mp hP₂).1 (mem_insert_self u {z}))).2 huE
  have hP₃_card : #P₃ = #E * #(U \ E) := by
    rw [← card_product]
    refine card_image_of_injOn fun p₁ hp₁ p₂ hp₂ hEq ↦ ?_
    rcases mem_product.mp hp₁ with ⟨hu₁E, hz₁D⟩
    rcases mem_product.mp hp₂ with ⟨hu₂E, hz₂D⟩
    have hu₁_mem : p₁.1 ∈ ({p₂.1, p₂.2} : Finset V) := hEq ▸ mem_insert_self p₁.1 {p₁.2}
    have hz₁_mem : p₁.2 ∈ ({p₂.1, p₂.2} : Finset V) :=
      hEq ▸ mem_insert_of_mem (mem_singleton_self p₁.2)
    have hu_eq : p₁.1 = p₂.1 := (mem_insert.mp hu₁_mem).resolve_right fun hEq' ↦
      (mem_sdiff.mp hz₂D).2 (mem_singleton.mp hEq' ▸ hu₁E)
    have hz_eq : p₁.2 = p₂.2 := (mem_insert.mp hz₁_mem).elim
      (fun hEq' ↦ absurd (hEq' ▸ hu₂E) (mem_sdiff.mp hz₁D).2) mem_singleton.mp
    exact Prod.ext hu_eq hz_eq
  have hs₁ : ∑ P ∈ P₁, H.coreWeight Y P ≤ c₁ * (#E).choose 2 :=
    (sum_le_sum hc₁).trans_eq (by rw [sum_const, card_powersetCard, smul_eq_mul, mul_comm])
  have hs₂ : ∑ P ∈ P₂, H.coreWeight Y P ≤ c₂ * (#(U \ E)).choose 2 :=
    (sum_le_sum hc₂).trans_eq (by rw [sum_const, card_powersetCard, smul_eq_mul, mul_comm])
  have hs₃ : ∑ P ∈ P₃, H.coreWeight Y P ≤ c₃ * (#E * #(U \ E)) := by
    have hP₃_le : ∀ P ∈ P₃, H.coreWeight Y P ≤ c₃ := fun P hP ↦ by
      rcases mem_image.mp hP with ⟨⟨u, z⟩, huz, rfl⟩
      rcases mem_product.mp huz with ⟨huE, hzD⟩
      exact hc₃ u huE z hzD
    exact (sum_le_sum hP₃_le).trans_eq (by rw [sum_const, hP₃_card, smul_eq_mul, mul_comm])
  rw [hpart, sum_union hdisj₁₂₃, sum_union hdisj₁₂]
  omega

private lemma sum_powersetCard_four_coreWeight {V : Type*} [DecidableEq V]
    (H : UniformHypergraph 3 V) {Y : Finset V} (hY : #Y = 6) (P : Finset V) :
    ∑ S ∈ Y.powersetCard 4, H.coreWeight S P = 10 * H.coreWeight Y P := by
  have hterm : ∀ S ∈ Y.powersetCard 4, H.coreWeight S P =
      ∑ u ∈ Y.filter (fun u ↦ insert u P ∈ H.edges), if u ∈ S then 1 else 0 := fun S hS ↦ by
    have hSY : S ⊆ Y := (mem_powersetCard.mp hS).1
    rw [coreWeight_def, ← sum_filter, ← card_eq_sum_ones]; congr 1; ext u
    simp only [mem_filter]; tauto
  rw [sum_congr rfl hterm, sum_comm]
  have hu_cnt : ∀ u ∈ Y.filter (fun u ↦ insert u P ∈ H.edges),
      (∑ S ∈ Y.powersetCard 4, if u ∈ S then 1 else 0) = 10 := fun u hu ↦ by
    have huY : u ∈ Y := (mem_filter.mp hu).1
    rw [← sum_filter, ← card_eq_sum_ones]
    have hbij : #((Y.powersetCard 4).filter (u ∈ ·)) = #((Y.erase u).powersetCard 3) := by
      refine card_bij (fun S _ ↦ S.erase u) ?_ ?_ ?_
      · intro S hS
        rcases mem_filter.mp hS with ⟨hS4, huS⟩
        rcases mem_powersetCard.mp hS4 with ⟨hSY, hScard⟩
        exact mem_powersetCard.mpr ⟨erase_subset_erase u hSY, by rw [card_erase_of_mem huS, hScard]⟩
      · intro S₁ hS₁ S₂ hS₂ hEq
        rw [← insert_erase (mem_filter.mp hS₁).2, ← insert_erase (mem_filter.mp hS₂).2, hEq]
      · intro T hT
        rcases mem_powersetCard.mp hT with ⟨hTYu, hT3⟩
        have huT : u ∉ T := fun h ↦ notMem_erase u Y (hTYu h)
        refine ⟨insert u T, mem_filter.mpr ⟨mem_powersetCard.mpr
          ⟨insert_subset huY (hTYu.trans (erase_subset u Y)),
            by rw [card_insert_of_notMem huT, hT3]⟩, mem_insert_self u T⟩, erase_insert huT⟩
    rw [hbij, card_powersetCard, card_erase_of_mem huY, hY]; decide
  rw [sum_congr rfl hu_cnt, sum_const, ← coreWeight_def, smul_eq_mul, mul_comm]

private lemma sum_product_sdiff_pair_coreWeight {V : Type*} [DecidableEq V]
    (H : UniformHypergraph 3 V) {Y A B : Finset V}
    (hYAB : Y = A ∪ B) (hdisj : Disjoint A B) (hA : #A = 3) (hB : #B = 3) (P : Finset V) :
    ∑ p ∈ A ×ˢ B, H.coreWeight (Y \ {p.1, p.2}) P = 6 * H.coreWeight Y P := by
  let C := Y.filter fun w ↦ insert w P ∈ H.edges
  have hterm : ∀ p ∈ A ×ˢ B, H.coreWeight (Y \ {p.1, p.2}) P =
      ∑ w ∈ C, if w ∉ ({p.1, p.2} : Finset V) then 1 else 0 := fun p _ ↦ by
    rw [coreWeight_def, ← sum_filter, ← card_eq_sum_ones]; congr 1; ext w
    simp only [C, mem_filter, mem_sdiff]; tauto
  have hw_six : ∀ w ∈ C,
      (∑ p ∈ A ×ˢ B, if w ∉ ({p.1, p.2} : Finset V) then 1 else 0) = 6 := fun w hwC ↦ by
    rw [← sum_filter, ← card_eq_sum_ones]
    rcases mem_union.mp (hYAB ▸ (mem_filter.mp hwC).1) with hwA | hwB
    · have hfeq : (A ×ˢ B).filter (fun p ↦ w ∉ ({p.1, p.2} : Finset V)) = (A.erase w) ×ˢ B := by
        ext ⟨a, b⟩
        simp only [mem_filter, mem_product, mem_insert, mem_singleton, not_or, mem_erase]
        exact ⟨fun ⟨⟨ha, hb⟩, hwa, _⟩ ↦ ⟨⟨Ne.symm hwa, ha⟩, hb⟩, fun ⟨⟨haw, ha⟩, hb⟩ ↦
          ⟨⟨ha, hb⟩, haw.symm, fun hwb ↦ disjoint_left.mp hdisj hwA (hwb ▸ hb)⟩⟩
      rw [hfeq, card_product, card_erase_of_mem hwA, hA, hB]
    · have hfeq : (A ×ˢ B).filter (fun p ↦ w ∉ ({p.1, p.2} : Finset V)) = A ×ˢ (B.erase w) := by
        ext ⟨a, b⟩
        simp only [mem_filter, mem_product, mem_insert, mem_singleton, not_or, mem_erase]
        exact ⟨fun ⟨⟨ha, hb⟩, _, hwb⟩ ↦ ⟨ha, Ne.symm hwb, hb⟩, fun ⟨ha, hbw, hb⟩ ↦
          ⟨⟨ha, hb⟩, fun hwa ↦ disjoint_right.mp hdisj hwB (hwa ▸ ha), hbw.symm⟩⟩
      rw [hfeq, card_product, card_erase_of_mem hwB, hA, hB]
  rw [sum_congr rfl hterm, sum_comm, sum_congr rfl hw_six, sum_const, smul_eq_mul, mul_comm,
    ← coreWeight_def]

private lemma sum_erase_coreWeight_five {V : Type*} [DecidableEq V]
    (H : UniformHypergraph 3 V) {X : Finset V} (hX : #X = 5) (P : Finset V) :
    ∑ x ∈ X, H.coreWeight (X.erase x) P = 4 * H.coreWeight X P := by
  have hterm : ∀ x ∈ X, H.coreWeight (X.erase x) P =
      ∑ u ∈ X.filter (fun u ↦ insert u P ∈ H.edges), if x ≠ u then 1 else 0 := fun x _ ↦ by
    rw [coreWeight_def, ← sum_filter, ← card_eq_sum_ones]; congr 1; ext u
    simp only [mem_filter, mem_erase]; tauto
  rw [sum_congr rfl hterm, sum_comm]
  have hu_cnt : ∀ u ∈ X.filter (fun u ↦ insert u P ∈ H.edges),
      (∑ x ∈ X, if x ≠ u then 1 else 0) = 4 := fun u hu ↦ by
    rw [← sum_filter, ← card_eq_sum_ones]
    have hfeq : X.filter (· ≠ u) = X.erase u := by
      ext x; simp only [mem_filter, mem_erase, and_comm]
    rw [hfeq, card_erase_of_mem (mem_filter.mp hu).1, hX]
  rw [sum_congr rfl hu_cnt, sum_const, ← coreWeight_def, smul_eq_mul, mul_comm]

end Helpers

/-! ### Six-set `≤ 18`-edge bound for orders `9` and `11` -/

section SixSetBound

private lemma two_mul_sliceEdges_one_le_of_isCompleteSet_six {V : Type*} [Fintype V] [DecidableEq V]
    {H : UniformHypergraph 3 V} {Y : Finset V} (hfree : ¬ f43Minus.Embeds H)
    (hY : #Y = 6) (hcomp : H.IsCompleteSet Y) :
    2 * #(H.sliceEdges Y 1) ≤ 3 * gammaBound (Fintype.card V - 6) := by
  have hUcard : #(univ \ Y) = Fintype.card V - 6 := by
    rw [card_sdiff_of_subset (subset_univ Y), card_univ, hY]
  have hS_le : ∀ S ∈ Y.powersetCard 4,
      ∑ P ∈ (univ \ Y).powersetCard 2, H.coreWeight S P ≤ gammaBound (Fintype.card V - 6) :=
    fun S hS ↦ by
      rcases mem_powersetCard.mp hS with ⟨hSY, hS4⟩
      exact sum_coreWeight_le_gammaBound_of_card hfree hS4 (hcomp.mono hSY)
        (Disjoint.mono_left hSY disjoint_sdiff_self_right) hUcard
  have hsum_le : ∑ S ∈ Y.powersetCard 4, ∑ P ∈ (univ \ Y).powersetCard 2, H.coreWeight S P ≤
      15 * gammaBound (Fintype.card V - 6) :=
    (sum_le_sum hS_le).trans_eq
      (by rw [sum_const, card_powersetCard, hY, smul_eq_mul, show (6 : ℕ).choose 4 = 15 by decide])
  rw [sum_comm] at hsum_le
  have hswap : (∑ P ∈ (univ \ Y).powersetCard 2, ∑ S ∈ Y.powersetCard 4, H.coreWeight S P) =
      10 * #(H.sliceEdges Y 1) := by
    simp_rw [sum_powersetCard_four_coreWeight H hY, ← Finset.mul_sum,
      H.sum_coreWeight_compl_eq_card_sliceEdges_one Y]
  rw [hswap] at hsum_le
  omega

private lemma two_mul_sliceEdges_one_le_of_induce_sdiff {V : Type*} [Fintype V] [DecidableEq V]
    {H : UniformHypergraph 3 V} {Y A B : Finset V} (hfree : ¬ f43Minus.Embeds H)
    (hY : #Y = 6) (hYAB : Y = A ∪ B) (hdisj : Disjoint A B) (hA : #A = 3) (hB : #B = 3)
    (hind : (H.induce Y).edges = Y.powersetCard 3 \ {A}) :
    2 * #(H.sliceEdges Y 1) ≤ 3 * gammaBound (Fintype.card V - 6) := by
  have hUcard : #(univ \ Y) = Fintype.card V - 6 := by
    rw [card_sdiff_of_subset (subset_univ Y), card_univ, hY]
  have hp_le : ∀ p ∈ A ×ˢ B,
      ∑ P ∈ (univ \ Y).powersetCard 2, H.coreWeight (Y \ {p.1, p.2}) P ≤
        gammaBound (Fintype.card V - 6) := fun p hp ↦ by
    rcases mem_product.mp hp with ⟨haA, hbB⟩
    have hab : p.1 ≠ p.2 := fun hEq ↦ disjoint_left.mp hdisj haA (hEq ▸ hbB)
    have haY : p.1 ∈ Y := hYAB ▸ mem_union_left B haA
    have hbY : p.2 ∈ Y := hYAB ▸ mem_union_right A hbB
    have hS4 : #(Y \ {p.1, p.2}) = 4 := by
      rw [card_sdiff_of_subset (insert_subset haY (singleton_subset_iff.mpr hbY)),
        hY, card_pair hab]
    have hcompS : H.IsCompleteSet (Y \ {p.1, p.2}) := isCompleteSet_iff.mpr fun e he ↦ by
      rcases mem_powersetCard.mp he with ⟨heS, he3⟩
      have he_ind : e ∈ (H.induce Y).edges := by
        rw [hind]
        exact mem_sdiff.mpr ⟨mem_powersetCard.mpr ⟨heS.trans sdiff_subset, he3⟩,
          mem_singleton.not.mpr fun hEq ↦
            (mem_sdiff.mp (heS (hEq ▸ haA))).2 (mem_insert_self p.1 {p.2})⟩
      exact (mem_induce_edges_iff.mp he_ind).1
    exact sum_coreWeight_le_gammaBound_of_card hfree hS4 hcompS
      (Disjoint.mono_left sdiff_subset disjoint_sdiff_self_right) hUcard
  have hsum_le : ∑ p ∈ A ×ˢ B, ∑ P ∈ (univ \ Y).powersetCard 2,
      H.coreWeight (Y \ {p.1, p.2}) P ≤ 9 * gammaBound (Fintype.card V - 6) :=
    (sum_le_sum hp_le).trans_eq (by rw [sum_const, card_product, hA, hB, smul_eq_mul])
  rw [sum_comm] at hsum_le
  have hswap : (∑ P ∈ (univ \ Y).powersetCard 2,
        ∑ p ∈ A ×ˢ B, H.coreWeight (Y \ {p.1, p.2}) P) = 6 * #(H.sliceEdges Y 1) := by
    simp_rw [sum_product_sdiff_pair_coreWeight H hYAB hdisj hA hB, ← Finset.mul_sum,
      H.sum_coreWeight_compl_eq_card_sliceEdges_one Y]
  rw [hswap] at hsum_le
  omega

private lemma not_isCompleteSet_six_of_card_nine_or_eleven {V : Type*} [Fintype V] [DecidableEq V]
    {H : UniformHypergraph 3 V} {Y : Finset V}
    (hn : Fintype.card V = 9 ∨ Fintype.card V = 11) (hfree : ¬ f43Minus.Embeds H)
    (hge : balancedBipartiteCount (Fintype.card V) ≤ #H.edges)
    (hY : #Y = 6) (hcomp : H.IsCompleteSet Y) : False := by
  have hcomp_le := card_induce_compl_le_choose_three H Y
  have htouch_eq := H.touchingCount_eq_sub Y
  have hslice_sum := H.touchingCount_eq_sum_sliceEdges Y
  have hs3 : #(H.sliceEdges Y 3) = 20 := by
    rw [H.card_sliceEdges_three_of_isCompleteSet hcomp, hY]; decide
  have hs2 : #(H.sliceEdges Y 2) ≤ 10 * (Fintype.card V - 6) := by
    rw [← H.sum_card_linkEdges_eq_card_sliceEdges_two Y]
    calc ∑ v ∈ univ \ Y, #(H.linkEdges v Y)
        ≤ ∑ _v ∈ univ \ Y, 10 := sum_le_sum fun v hv ↦
          card_linkEdges_le_ten_of_isCompleteSet_six hfree hY hcomp (mem_sdiff.mp hv).2
      _ = 10 * (Fintype.card V - 6) := by
          rw [sum_const, card_sdiff_of_subset (subset_univ Y), card_univ, hY, smul_eq_mul, mul_comm]
  have hs1 := two_mul_sliceEdges_one_le_of_isCompleteSet_six hfree hY hcomp
  rcases hn with h9 | h11
  · rw [h9, balancedBipartiteCount_nine] at hge
    rw [h9, hY] at hcomp_le; simp only [show (9 - 6 : ℕ).choose 3 = 1 by decide] at hcomp_le
    rw [h9, gammaBound_three] at hs1; rw [h9] at hs2
    omega
  · rw [h11, balancedBipartiteCount_eleven] at hge
    rw [h11, hY] at hcomp_le; simp only [show (11 - 6 : ℕ).choose 3 = 10 by decide] at hcomp_le
    rw [h11, gammaBound_five] at hs1; rw [h11] at hs2
    omega

private lemma not_induce_sdiff_singleton_of_card_nine_or_eleven
    {V : Type*} [Fintype V] [DecidableEq V] {H : UniformHypergraph 3 V} {Y A B : Finset V}
    (hn : Fintype.card V = 9 ∨ Fintype.card V = 11) (hfree : ¬ f43Minus.Embeds H)
    (hge : balancedBipartiteCount (Fintype.card V) ≤ #H.edges)
    (hY : #Y = 6) (hYAB : Y = A ∪ B) (hdisj : Disjoint A B) (hA : #A = 3) (hB : #B = 3)
    (hind : (H.induce Y).edges = Y.powersetCard 3 \ {A}) : False := by
  let U : Finset V := univ \ Y
  let E : Finset V := U.filter fun u ↦ H.linkEdges u Y = Y.powersetCard 2 \ A.powersetCard 2
  have hUcard : #U = Fintype.card V - 6 := by
    rw [card_sdiff_of_subset (subset_univ Y), card_univ, hY]
  have hEU : E ⊆ U := filter_subset _ U
  have hED_card : #E + #(U \ E) = Fintype.card V - 6 := by
    have h := card_sdiff_add_card_eq_card hEU; omega
  have hlink_le12 : ∀ u ∈ U, #(H.linkEdges u Y) ≤ 12 := fun u hu ↦
    card_linkEdges_le_twelve_of_induce_eq_sdiff_singleton hfree hY hYAB hA hB hind
      (mem_sdiff.mp hu).2
  have hlink_E_eq12 : ∀ u ∈ E, #(H.linkEdges u Y) = 12 := fun u hu ↦
    (card_linkEdges_eq_twelve_iff_eq_sdiff_powersetCard hfree hY hYAB hA hB hind
      (mem_sdiff.mp (hEU hu)).2).mpr (mem_filter.mp hu).2
  have hlink_D_le11 : ∀ z ∈ U \ E, #(H.linkEdges z Y) ≤ 11 := fun z hz ↦ by
    have hzU : z ∈ U := (mem_sdiff.mp hz).1
    have hne12 : #(H.linkEdges z Y) ≠ 12 := fun h12 ↦
      (mem_sdiff.mp hz).2 (mem_filter.mpr ⟨hzU,
        (card_linkEdges_eq_twelve_iff_eq_sdiff_powersetCard hfree hY hYAB hA hB hind
          (mem_sdiff.mp hzU).2).mp h12⟩)
    have h12 := hlink_le12 z hzU; omega
  have hs2_decomp : #(H.sliceEdges Y 2) = 12 * #E + ∑ z ∈ U \ E, #(H.linkEdges z Y) := by
    have hU_eq : univ \ Y = E ∪ (U \ E) := (union_sdiff_of_subset hEU).symm
    rw [← H.sum_card_linkEdges_eq_card_sliceEdges_two Y, hU_eq,
      sum_union disjoint_sdiff_self_right, sum_congr rfl hlink_E_eq12, sum_const, smul_eq_mul,
      mul_comm]
  have hs2_le : #(H.sliceEdges Y 2) ≤ 12 * #E + 11 * #(U \ E) := by
    have hD_le : ∑ z ∈ U \ E, #(H.linkEdges z Y) ≤ 11 * #(U \ E) :=
      (sum_le_sum hlink_D_le11).trans_eq (by rw [sum_const, smul_eq_mul, mul_comm])
    omega
  have hs3 : #(H.sliceEdges Y 3) = 19 := by
    rw [H.sliceEdges_three_eq_induce Y, hind,
      card_sdiff_of_subset (singleton_subset_iff.mpr
        (mem_powersetCard.mpr ⟨hYAB ▸ subset_union_left, hA⟩)),
      card_powersetCard, hY, card_singleton]
    decide
  have hcw_E : ∀ P ∈ E.powersetCard 2, H.coreWeight Y P ≤ 3 := fun P hP ↦ by
    rcases mem_powersetCard.mp hP with ⟨hPE, hP2⟩
    rcases card_eq_two.mp hP2 with ⟨u, v, huv, rfl⟩
    have huE := hPE (mem_insert_self u {v})
    have hvE := hPE (mem_insert_of_mem (mem_singleton_self v))
    exact coreWeight_pair_le_three_of_linkEdges_eq_sdiff hfree hY hYAB hA hB hind
      (mem_sdiff.mp (hEU huE)).2 (mem_sdiff.mp (hEU hvE)).2 huv
      (mem_filter.mp huE).2 (mem_filter.mp hvE).2
  have hcw_le6 : ∀ P : Finset V, H.coreWeight Y P ≤ 6 := fun P ↦
    (H.coreWeight_le_card Y P).trans_eq hY
  have hs1_split1 : #(H.sliceEdges Y 1) ≤
      3 * (#E).choose 2 + 6 * (#(U \ E)).choose 2 + 6 * (#E * #(U \ E)) := by
    rw [← H.sum_coreWeight_compl_eq_card_sliceEdges_one Y]
    exact sum_coreWeight_pair_split hEU hcw_E (fun P _ ↦ hcw_le6 P) (fun _ _ _ _ ↦ hcw_le6 _)
  have hs1_gamma := two_mul_sliceEdges_one_le_of_induce_sdiff hfree hY hYAB hdisj hA hB hind
  have hcomp_le := card_induce_compl_le_choose_three H Y
  have htouch_eq := H.touchingCount_eq_sub Y
  have hslice_sum := H.touchingCount_eq_sum_sliceEdges Y
  have hs1_eq : #(H.sliceEdges Y 1) = 3 * gammaBound (Fintype.card V - 6) / 2 ∧
      #(H.sliceEdges Y 2) = 12 * #E + 11 * #(U \ E) ∧
      ((Fintype.card V = 9 ∧ #E = 2) ∨ (Fintype.card V = 11 ∧ #E = 3)) := by
    rcases hn with h9 | h11
    · rw [h9, balancedBipartiteCount_nine] at hge
      rw [h9, hY] at hcomp_le; simp only [show (9 - 6 : ℕ).choose 3 = 1 by decide] at hcomp_le
      rw [h9, gammaBound_three] at hs1_gamma ⊢
      rw [h9] at hED_card
      rcases (by omega : #E = 0 ∨ #E = 1 ∨ #E = 2 ∨ #E = 3) with ha | ha | ha | ha <;>
        rw [ha] at hED_card hs2_le hs1_split1
      · simp only [show #(U \ E) = 3 by omega, Nat.choose] at hs1_split1 hs2_le; omega
      · simp only [show #(U \ E) = 2 by omega, Nat.choose] at hs1_split1 hs2_le; omega
      · exact ⟨by omega, by omega, Or.inl ⟨rfl, ha⟩⟩
      · simp only [show #(U \ E) = 0 by omega, Nat.choose] at hs1_split1 hs2_le; omega
    · rw [h11, balancedBipartiteCount_eleven] at hge
      rw [h11, hY] at hcomp_le; simp only [show (11 - 6 : ℕ).choose 3 = 10 by decide] at hcomp_le
      rw [h11, gammaBound_five] at hs1_gamma ⊢
      rw [h11] at hED_card
      rcases (by omega : #E = 0 ∨ #E = 1 ∨ #E = 2 ∨ #E = 3 ∨ #E = 4 ∨ #E = 5) with
          ha | ha | ha | ha | ha | ha <;>
        rw [ha] at hED_card hs2_le hs1_split1
      · simp only [show #(U \ E) = 5 by omega, Nat.choose] at hs1_split1 hs2_le; omega
      · simp only [show #(U \ E) = 4 by omega, Nat.choose] at hs1_split1 hs2_le; omega
      · simp only [show #(U \ E) = 3 by omega, Nat.choose] at hs1_split1 hs2_le; omega
      · exact ⟨by omega, by omega, Or.inr ⟨rfl, ha⟩⟩
      · simp only [show #(U \ E) = 1 by omega, Nat.choose] at hs1_split1 hs2_le; omega
      · simp only [show #(U \ E) = 0 by omega, Nat.choose] at hs1_split1 hs2_le; omega
  rcases hs1_eq with ⟨hs1_val, hs2_val, hcases⟩
  have hlink_D_eq11 : ∀ z ∈ U \ E, #(H.linkEdges z Y) = 11 := fun z hz ↦ by
    by_contra hne11
    have hz_lt : #(H.linkEdges z Y) ≤ 10 := by have h := hlink_D_le11 z hz; omega
    have her : ∑ w ∈ (U \ E).erase z, #(H.linkEdges w Y) ≤ 11 * (#(U \ E) - 1) :=
      (sum_le_sum fun w hw ↦ hlink_D_le11 w (mem_of_mem_erase hw)).trans_eq
        (by rw [sum_const, card_erase_of_mem hz, smul_eq_mul, mul_comm])
    have hadd := add_sum_erase (U \ E) (fun w ↦ #(H.linkEdges w Y)) hz
    omega
  have hcw_mixed : ∀ u ∈ E, ∀ z ∈ U \ E, H.coreWeight Y {u, z} ≤ 5 := fun u hu z hz ↦ by
    by_contra hgt5
    have h6 : H.coreWeight Y {u, z} = 6 := by have h := hcw_le6 {u, z}; omega
    have hfilt_eq : Y.filter (fun x ↦ insert x {u, z} ∈ H.edges) = Y :=
      eq_of_subset_of_card_le (filter_subset _ Y) (by rw [← coreWeight_def, h6, hY])
    have hall : ∀ x ∈ Y, ({x, u, z} : Finset V) ∈ H.edges := fun x hx ↦
      (mem_filter.mp (by rwa [hfilt_eq] : x ∈ Y.filter (fun x ↦ insert x {u, z} ∈ H.edges))).2
    have huz : u ≠ z := fun hEq ↦ (mem_sdiff.mp hz).2 (hEq ▸ hu)
    have hle10 := card_linkEdges_le_ten_of_linkEdges_eq_sdiff hfree hY hYAB hA hB hind
      (mem_sdiff.mp (hEU hu)).2 (mem_sdiff.mp (mem_sdiff.mp hz).1).2 huz
      (mem_filter.mp hu).2 hall
    have heq11 := hlink_D_eq11 z hz
    omega
  have hs1_split2 : #(H.sliceEdges Y 1) ≤
      3 * (#E).choose 2 + 6 * (#(U \ E)).choose 2 + 5 * (#E * #(U \ E)) := by
    rw [← H.sum_coreWeight_compl_eq_card_sliceEdges_one Y]
    exact sum_coreWeight_pair_split hEU hcw_E (fun P _ ↦ hcw_le6 P) hcw_mixed
  rcases hcases with ⟨h9, ha2⟩ | ⟨h11, ha3⟩
  · rw [h9, gammaBound_three] at hs1_val
    rw [h9] at hED_card
    rw [ha2] at hs1_split2 hED_card
    simp only [show #(U \ E) = 1 by omega, Nat.choose] at hs1_split2
    omega
  · rw [h11, gammaBound_five] at hs1_val
    rw [h11] at hED_card
    rw [ha3] at hs1_split2 hED_card
    simp only [show #(U \ E) = 2 by omega, Nat.choose] at hs1_split2
    omega

/-- In an `f43Minus`-free `3`-uniform hypergraph `H` on `9` or `11` vertices with at least
`balancedBipartiteCount (Fintype.card V)` hyperedges, every `6`-element vertex subset `Y` induces
at most `18` hyperedges. -/
theorem card_induce_edges_le_eighteen_of_card_nine_or_eleven {V : Type*} [Fintype V] [DecidableEq V]
    {H : UniformHypergraph 3 V} {Y : Finset V} (hn : Fintype.card V = 9 ∨ Fintype.card V = 11)
    (hfree : ¬ f43Minus.Embeds H) (hge : balancedBipartiteCount (Fintype.card V) ≤ #H.edges)
    (hY : #Y = 6) : #(H.induce Y).edges ≤ 18 := by
  by_contra hlt
  have h19 : 19 ≤ #(H.induce Y).edges := by omega
  rcases isCompleteSet_or_exists_sdiff_singleton_of_nineteen_le hY h19 with
    hcomp | ⟨A, B, hYAB, hdisj, hA, hB, hind⟩
  · exact not_isCompleteSet_six_of_card_nine_or_eleven hn hfree hge hY hcomp
  · exact not_induce_sdiff_singleton_of_card_nine_or_eleven hn hfree hge hY hYAB hdisj hA hB hind

end SixSetBound

/-! ### `K_5^{(3)}`-freeness for orders `9` and `11` -/

section FiveCliqueFree

private lemma card_linkEdges_le_eight_of_card_nine_or_eleven {V : Type*} [Fintype V] [DecidableEq V]
    {H : UniformHypergraph 3 V} {X : Finset V} {u : V}
    (hn : Fintype.card V = 9 ∨ Fintype.card V = 11) (hfree : ¬ f43Minus.Embeds H)
    (hge : balancedBipartiteCount (Fintype.card V) ≤ #H.edges)
    (hX : #X = 5) (hcomp : H.IsCompleteSet X) (hu : u ∉ X) :
    #(H.linkEdges u X) ≤ 8 := by
  have h18 := card_induce_edges_le_eighteen_of_card_nine_or_eleven hn hfree hge
    (Y := insert u X) (by rw [card_insert_of_notMem hu, hX])
  have hX10 : #(H.induce X).edges = 10 := by
    rw [card_induce_edges_eq_choose_iff_isCompleteSet.mpr hcomp, hX]; decide
  rw [H.card_induce_insert_eq hu, hX10] at h18
  omega

/-- An `f43Minus`-free `3`-uniform hypergraph `H` on `9` or `11` vertices with at least
`balancedBipartiteCount (Fintype.card V)` hyperedges contains no embedded copy of
`complete 3 (Fin 5)`. -/
theorem not_embeds_complete_five_of_card_nine_or_eleven {V : Type*} [Fintype V] [DecidableEq V]
    {H : UniformHypergraph 3 V} (hn : Fintype.card V = 9 ∨ Fintype.card V = 11)
    (hfree : ¬ f43Minus.Embeds H) (hge : balancedBipartiteCount (Fintype.card V) ≤ #H.edges) :
    ¬ (complete 3 (Fin 5)).Embeds H := by
  intro hemb
  rcases embeds_complete_iff_exists_isCompleteSet.mp hemb with ⟨X, hX, hcomp⟩
  let U : Finset V := univ \ X
  let E : Finset V := U.filter fun u ↦ #(H.linkEdges u X) = 8
  have hUcard : #U = Fintype.card V - 5 := by
    rw [card_sdiff_of_subset (subset_univ X), card_univ, hX]
  have hEU : E ⊆ U := filter_subset _ U
  have hED_card : #E + #(U \ E) = Fintype.card V - 5 := by
    have h := card_sdiff_add_card_eq_card hEU; omega
  have hlink_le8 : ∀ u ∈ U, #(H.linkEdges u X) ≤ 8 := fun u hu ↦
    card_linkEdges_le_eight_of_card_nine_or_eleven hn hfree hge hX hcomp (mem_sdiff.mp hu).2
  have hlink_E_eq8 : ∀ u ∈ E, #(H.linkEdges u X) = 8 := fun u hu ↦ (mem_filter.mp hu).2
  have hlink_D_le7 : ∀ z ∈ U \ E, #(H.linkEdges z X) ≤ 7 := fun z hz ↦ by
    have hzU := (mem_sdiff.mp hz).1
    have hne8 : #(H.linkEdges z X) ≠ 8 := fun h8 ↦
      (mem_sdiff.mp hz).2 (mem_filter.mpr ⟨hzU, h8⟩)
    have hle8 := hlink_le8 z hzU; omega
  have hs2_le : #(H.sliceEdges X 2) ≤ 8 * #E + 7 * #(U \ E) := by
    have hU_eq : univ \ X = E ∪ (U \ E) := (union_sdiff_of_subset hEU).symm
    rw [← H.sum_card_linkEdges_eq_card_sliceEdges_two X, hU_eq,
      sum_union disjoint_sdiff_self_right, sum_congr rfl hlink_E_eq8, sum_const, smul_eq_mul,
      mul_comm]
    have hD_le : ∑ z ∈ U \ E, #(H.linkEdges z X) ≤ 7 * #(U \ E) :=
      (sum_le_sum hlink_D_le7).trans_eq (by rw [sum_const, smul_eq_mul, mul_comm])
    omega
  have hs3 : #(H.sliceEdges X 3) = 10 := by
    rw [H.card_sliceEdges_three_of_isCompleteSet hcomp, hX]; decide
  have hs1_gamma : 4 * #(H.sliceEdges X 1) ≤ 5 * gammaBound (Fintype.card V - 5) := by
    have hx_le : ∀ x ∈ X, ∑ P ∈ U.powersetCard 2, H.coreWeight (X.erase x) P ≤
        gammaBound (Fintype.card V - 5) := fun x hx ↦ by
      have hS4 : #(X.erase x) = 4 := by rw [card_erase_of_mem hx, hX]
      exact sum_coreWeight_le_gammaBound_of_card hfree hS4 (hcomp.mono (erase_subset x X))
        (Disjoint.mono_left (erase_subset x X) disjoint_sdiff_self_right) hUcard
    have hsum_le : ∑ x ∈ X, ∑ P ∈ U.powersetCard 2, H.coreWeight (X.erase x) P ≤
        5 * gammaBound (Fintype.card V - 5) :=
      (sum_le_sum hx_le).trans_eq (by rw [sum_const, hX, smul_eq_mul])
    rw [sum_comm] at hsum_le
    have hswap : (∑ P ∈ U.powersetCard 2, ∑ x ∈ X, H.coreWeight (X.erase x) P) =
        4 * #(H.sliceEdges X 1) := by
      dsimp only [U]
      simp_rw [sum_erase_coreWeight_five H hX, ← Finset.mul_sum,
        H.sum_coreWeight_compl_eq_card_sliceEdges_one X]
    omega
  have hcw_E : ∀ P ∈ E.powersetCard 2, H.coreWeight X P ≤ 3 := fun P hP ↦ by
    rcases mem_powersetCard.mp hP with ⟨hPE, hP2⟩
    rcases card_eq_two.mp hP2 with ⟨u, v, huv, rfl⟩
    have huE := hPE (mem_insert_self u {v})
    have hvE := hPE (mem_insert_of_mem (mem_singleton_self v))
    exact coreWeight_pair_le_three_of_isCompleteSet_five hfree hX hcomp
      (mem_sdiff.mp (hEU huE)).2 (mem_sdiff.mp (hEU hvE)).2 huv
      (mem_filter.mp huE).2 (mem_filter.mp hvE).2
  have hcw_le5 : ∀ P : Finset V, H.coreWeight X P ≤ 5 := fun P ↦
    (H.coreWeight_le_card X P).trans_eq hX
  have hs1_split : #(H.sliceEdges X 1) ≤
      3 * (#E).choose 2 + 5 * (#(U \ E)).choose 2 + 5 * (#E * #(U \ E)) := by
    rw [← H.sum_coreWeight_compl_eq_card_sliceEdges_one X]
    exact sum_coreWeight_pair_split hEU hcw_E (fun P _ ↦ hcw_le5 P) (fun _ _ _ _ ↦ hcw_le5 _)
  have htouch_eq := H.touchingCount_eq_sub X
  have hslice_sum := H.touchingCount_eq_sum_sliceEdges X
  rcases hn with h9 | h11
  · have hcomp_le := card_induce_compl_le_choose_three H X
    rw [h9, hX] at hcomp_le; simp only [show (9 - 5 : ℕ).choose 3 = 4 by decide] at hcomp_le
    rw [h9, balancedBipartiteCount_nine] at hge
    rw [h9, gammaBound_four] at hs1_gamma
    rw [h9] at hED_card
    rcases (by omega : #E = 0 ∨ #E = 1 ∨ #E = 2 ∨ #E = 3 ∨ #E = 4) with
        ha | ha | ha | ha | ha <;> rw [ha] at hED_card hs2_le hs1_split
    · simp only [show #(U \ E) = 4 by omega, Nat.choose] at hs1_split hs2_le; omega
    · simp only [show #(U \ E) = 3 by omega, Nat.choose] at hs1_split hs2_le; omega
    · simp only [show #(U \ E) = 2 by omega, Nat.choose] at hs1_split hs2_le; omega
    · simp only [show #(U \ E) = 1 by omega, Nat.choose] at hs1_split hs2_le; omega
    · simp only [show #(U \ E) = 0 by omega, Nat.choose] at hs1_split hs2_le; omega
  · have hcomp_le : #(H.induce (univ \ X)).edges ≤ 18 :=
      card_induce_edges_le_eighteen_of_card_nine_or_eleven (Or.inr h11) hfree hge
        (by rw [hUcard, h11])
    have hg6 : gammaBound 6 = 48 := by
      have hg := gammaBound_add_two 4; rw [gammaBound_four] at hg; exact hg
    rw [h11, balancedBipartiteCount_eleven] at hge
    rw [h11, hg6] at hs1_gamma
    rw [h11] at hED_card
    rcases (by omega : #E = 0 ∨ #E = 1 ∨ #E = 2 ∨ #E = 3 ∨ #E = 4 ∨ #E = 5 ∨ #E = 6) with
        ha | ha | ha | ha | ha | ha | ha <;> rw [ha] at hED_card hs2_le hs1_split
    · simp only [show #(U \ E) = 6 by omega, Nat.choose] at hs1_split hs2_le; omega
    · simp only [show #(U \ E) = 5 by omega, Nat.choose] at hs1_split hs2_le; omega
    · simp only [show #(U \ E) = 4 by omega, Nat.choose] at hs1_split hs2_le; omega
    · simp only [show #(U \ E) = 3 by omega, Nat.choose] at hs1_split hs2_le; omega
    · simp only [show #(U \ E) = 2 by omega, Nat.choose] at hs1_split hs2_le; omega
    · simp only [show #(U \ E) = 1 by omega, Nat.choose] at hs1_split hs2_le; omega
    · simp only [show #(U \ E) = 0 by omega, Nat.choose] at hs1_split hs2_le; omega

end FiveCliqueFree

/-! ### Four-set deletion bounds for orders `8`, `9`, and `11` -/

section DeletionBounds

private lemma subtype_image_val_eq {V : Type*} [DecidableEq V] {U f : Finset V} (hfU : f ⊆ U) :
    (f.subtype (· ∈ U)).image Subtype.val = f := by
  ext x; simp only [mem_image, mem_subtype, Subtype.exists, exists_and_right, exists_eq_right]
  exact ⟨fun ⟨_, hx⟩ ↦ hx, fun hx ↦ ⟨hfU hx, hx⟩⟩

private def restrictToFinset {V : Type*} [DecidableEq V] (H : UniformHypergraph 3 V)
    (U : Finset V) : UniformHypergraph 3 ↥U where
  edges := (H.induce U).edges.image (Finset.subtype (· ∈ U))
  edge_card _ he := by
    rcases mem_image.mp he with ⟨f, hf, rfl⟩
    rcases mem_induce_edges_iff.mp hf with ⟨hfH, hfU⟩
    rw [← card_image_of_injective _ Subtype.val_injective, subtype_image_val_eq hfU]
    exact H.edge_card f hfH

private lemma card_edges_restrictToFinset {V : Type*} [DecidableEq V] (H : UniformHypergraph 3 V)
    (U : Finset V) : #(restrictToFinset H U).edges = #(H.induce U).edges :=
  card_image_of_injOn fun _ h₁ _ h₂ hEq ↦ by
    rw [← subtype_image_val_eq (mem_induce_edges_iff.mp h₁).2,
      ← subtype_image_val_eq (mem_induce_edges_iff.mp h₂).2, hEq]

private lemma restrictToFinset_embeds {V : Type*} [DecidableEq V] (H : UniformHypergraph 3 V)
    (U : Finset V) : (restrictToFinset H U).Embeds H :=
  embeds_iff.mpr ⟨Subtype.val, isEmbed_iff.mpr ⟨Subtype.val_injective, isHom_iff.mpr fun _ he ↦ by
    rcases mem_image.mp he with ⟨f, hf, rfl⟩
    rcases mem_induce_edges_iff.mp hf with ⟨hfH, hfU⟩
    rwa [subtype_image_val_eq hfU]⟩⟩

private lemma not_embeds_of_embeds {U V W : Type*} [DecidableEq V] [DecidableEq W]
    {F : UniformHypergraph 3 U} {H' : UniformHypergraph 3 V} {H : UniformHypergraph 3 W}
    (hfree : ¬ F.Embeds H) (hemb : H'.Embeds H) : ¬ F.Embeds H' := fun hF ↦ by
  rcases embeds_iff.mp hF with ⟨f, hf⟩
  rcases embeds_iff.mp hemb with ⟨g, hg⟩
  exact hfree (hg.comp hf).embeds

/-- In any `3`-uniform hypergraph `H` on `8` vertices, deleting any `4`-element vertex subset `R`
leaves at most `balancedBipartiteCount (Fintype.card V - 4)` (`= 4`) hyperedges. -/
theorem card_induce_compl_le_balancedBipartiteCount_of_card_eight
    {V : Type*} [Fintype V] [DecidableEq V] {H : UniformHypergraph 3 V} {R : Finset V}
    (hn : Fintype.card V = 8) (hR : #R = 4) :
    #(H.induce (univ \ R)).edges ≤ balancedBipartiteCount (Fintype.card V - 4) := by
  have hle := card_induce_compl_le_choose_three H R
  rw [hn, hR] at hle
  rw [hn, show 8 - 4 = 4 by omega, balancedBipartiteCount_four]
  exact hle.trans_eq (by decide)

/-- In an `f43Minus`-free `3`-uniform hypergraph `H` on `9` or `11` vertices with at least
`balancedBipartiteCount (Fintype.card V)` hyperedges, deleting any `4`-element vertex subset `R`
leaves at most `balancedBipartiteCount (Fintype.card V - 4)` hyperedges. -/
theorem card_induce_compl_le_balancedBipartiteCount_of_card_nine_or_eleven
    {V : Type*} [Fintype V] [DecidableEq V] {H : UniformHypergraph 3 V} {R : Finset V}
    (hn : Fintype.card V = 9 ∨ Fintype.card V = 11) (hfree : ¬ f43Minus.Embeds H)
    (hge : balancedBipartiteCount (Fintype.card V) ≤ #H.edges) (hR : #R = 4) :
    #(H.induce (univ \ R)).edges ≤ balancedBipartiteCount (Fintype.card V - 4) := by
  have hK5 := not_embeds_complete_five_of_card_nine_or_eleven hn hfree hge
  have hUcard : #(univ \ R) = Fintype.card V - 4 := by
    rw [card_sdiff_of_subset (subset_univ R), card_univ, hR]
  rcases hn with h9 | h11
  · have hle10 := card_induce_compl_le_choose_three H R
    rw [h9, hR] at hle10
    simp only [show (9 - 4 : ℕ).choose 3 = 10 by decide] at hle10
    have hne10 : #(H.induce (univ \ R)).edges ≠ 10 := fun h10 ↦ by
      have hU5 : #(univ \ R) = 5 := by rw [hUcard, h9]
      have hcomp := card_induce_edges_eq_choose_iff_isCompleteSet.mp
        (by rw [hU5, h10]; decide)
      exact hK5 (embeds_complete_iff_exists_isCompleteSet.mpr ⟨univ \ R, hU5, hcomp⟩)
    rw [h9, balancedBipartiteCount_five]; omega
  · let H' := restrictToFinset H (univ \ R)
    have hV'7 : Fintype.card ↥(univ \ R) = 7 := by rw [Fintype.card_coe, hUcard, h11]
    have hemb : H'.Embeds H := restrictToFinset_embeds H (univ \ R)
    have hH'free : ¬ f43Minus.Embeds H' := not_embeds_of_embeds hfree hemb
    have hH'K5 : ¬ (complete 3 (Fin 5)).Embeds H' := not_embeds_of_embeds hK5 hemb
    have hle31 := card_edges_le_thirty_one_of_card_seven hV'7 hH'free
    have hne31 : #H'.edges ≠ 31 := fun h31 ↦
      hH'K5 (embeds_complete_five_of_isIso_completeSevenMinusFour
        ((card_edges_eq_thirty_one_iff_isIso_completeSevenMinusFour hV'7 hH'free).mp h31))
    rw [card_edges_restrictToFinset] at hle31 hne31
    rw [h11, balancedBipartiteCount_seven]; omega

end DeletionBounds

end TauCeti.UniformHypergraph
