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

/-!
# Equality Characterization via Missing-Pair Types and Balanced Bipartitions

This module establishes the equality characterization for $F^-_{4,3}$-free and $K_5^{(3)}$-free
`3`-uniform hypergraphs attaining the balanced complete bipartite edge count $b(n)$ under the
complete four-set deletion bound (`arXiv:2609.29903v1`):

1. **Five-edge external links and unique missing pairs**: when `#H.edges = balancedBipartiteCount n`
   and `(complete 3 (Fin 5))` does not embed into `H`, squeezing `H.touchingCount R` on any complete
   `4`-set `R` forces `#(H.sliceEdges R 1) = gammaBound (n - 4)` and `#(H.linkEdges x R) = 5` for
   every external vertex `x ∉ R`, so each `x ∉ R` misses a unique pair in `R.powersetCard 2`.
2. **Missing-pair complementation and pair-deficiency structure**: fixing a complete `4`-set `S` and
   analyzing shifted complete `4`-sets `insert x (S.erase q)` for `q` in the missing pair `μ(x)` of
   `x ∈ univ \ S` determines `#((D(x, y)).erase q)` in terms of `q ∈ μ(y)`, showing that distinct
   missing pairs on `S` are complementary (`Q = S \ P`), both types occur when `8 ≤ n`, and
   `D(x, y)` equals `P`, `Q`, or `∅` according as `μ(x)` and `μ(y)` agree on `P`, agree on `Q`, or
   differ.
3. **Independence of type classes and isomorphism to $B_n$**: the induced type classes `U_P` and
   `U_Q` in `univ \ S`, as well as `P ∪ U_P` and `Q ∪ U_Q`, span no hyperedges of `H`; hence `H` is
   two-colorable with `balancedBipartiteCount n` hyperedges and therefore isomorphic to
   `balancedBipartite3 n`.

## Main declarations

- `TauCeti.UniformHypergraph.card_sliceEdges_one_eq_gammaBound_of_not_embeds_complete_five`
- `TauCeti.UniformHypergraph.card_linkEdges_eq_five_of_not_embeds_complete_five`
- `TauCeti.UniformHypergraph.existsUnique_missing_pair_of_not_embeds_complete_five`
- `TauCeti.UniformHypergraph.isIso_balancedBipartite3_of_card_eq_of_not_embeds_complete_five`

## Source correspondence

All labels below refer to `arXiv:2609.29903v1` (`The_Exact_Turan_Number_of_F43.tex`):

- `\label{lem:engine}` (equality characterization):
  `card_sliceEdges_one_eq_gammaBound_of_not_embeds_complete_five`,
  `isIso_balancedBipartite3_of_card_eq_of_not_embeds_complete_five`.
- `\label{eq:unique-missing-pair}`:
  `card_linkEdges_eq_five_of_not_embeds_complete_five`,
  `existsUnique_missing_pair_of_not_embeds_complete_five`.
- `\label{eq:mu-identity}`: `card_erase_missingCoreVerts` (internal helper).
- `\label{eq:D-structure}`: `missingCoreVerts_eq_empty_of_ne`, `missingCoreVerts_eq_of_eq`
  (internal helpers).

## Formalization Notes

None.
-/

public section

open Finset

namespace TauCeti.UniformHypergraph

/-! ### Unique missing link pair at equality -/

section UniqueMissingPair

private lemma card_linkEdges_le_five_of_not_embeds_complete_five {V : Type*} [DecidableEq V]
    {H : UniformHypergraph 3 V} {R : Finset V} {x : V}
    (hK5 : ¬ (complete 3 (Fin 5)).Embeds H) (hR : #R = 4) (hcomp : H.IsCompleteSet R)
    (hx : x ∉ R) : #(H.linkEdges x R) ≤ 5 := by
  have hle6 : #(H.linkEdges x R) ≤ 6 :=
    (H.card_linkEdges_le_choose_two x R).trans_eq (by rw [hR]; decide)
  by_contra hgt
  have heq6 : #(H.linkEdges x R) = 6 := by omega
  have hRind : #(H.induce R).edges = 4 := by
    rw [card_induce_edges_eq_choose_iff_isCompleteSet.mpr hcomp, hR]
    decide
  have hins_card : #(insert x R) = 5 := by rw [card_insert_of_notMem hx, hR]
  have hins_edges : #(H.induce (insert x R)).edges = (#(insert x R)).choose 3 := by
    rw [H.card_induce_insert_eq hx, hRind, heq6, hins_card]
    decide
  exact not_embeds_complete_iff_forall_not_isCompleteSet.mp hK5 (insert x R) hins_card
    (card_induce_edges_eq_choose_iff_isCompleteSet.mp hins_edges)

private lemma card_sliceEdges_two_le_five_mul {V : Type*} [Fintype V] [DecidableEq V]
    {H : UniformHypergraph 3 V} {R : Finset V}
    (hK5 : ¬ (complete 3 (Fin 5)).Embeds H) (hR : #R = 4) (hcomp : H.IsCompleteSet R) :
    #(H.sliceEdges R 2) ≤ 5 * (Fintype.card V - 4) := by
  rw [← H.sum_card_linkEdges_eq_card_sliceEdges_two R]
  calc ∑ v ∈ univ \ R, #(H.linkEdges v R)
      ≤ ∑ _v ∈ univ \ R, 5 := sum_le_sum fun v hv ↦
        card_linkEdges_le_five_of_not_embeds_complete_five hK5 hR hcomp (mem_sdiff.mp hv).2
    _ = 5 * (Fintype.card V - 4) := by
        rw [sum_const, card_sdiff_of_subset (subset_univ R), card_univ, hR, smul_eq_mul, mul_comm]

private lemma sliceEdges_one_and_two_eq_of_not_embeds_complete_five
    {V : Type*} [Fintype V] [DecidableEq V] {H : UniformHypergraph 3 V} {R : Finset V}
    (hn : 4 ≤ Fintype.card V) (hfree : ¬ f43Minus.Embeds H)
    (hdel : ∀ R' : Finset V, #R' = 4 → H.IsCompleteSet R' →
      #(H.induce (univ \ R')).edges ≤ balancedBipartiteCount (Fintype.card V - 4))
    (hcard : #H.edges = balancedBipartiteCount (Fintype.card V))
    (hK5 : ¬ (complete 3 (Fin 5)).Embeds H)
    (hR : #R = 4) (hcomp : H.IsCompleteSet R) :
    #(H.sliceEdges R 1) = gammaBound (Fintype.card V - 4) ∧
      #(H.sliceEdges R 2) = 5 * (Fintype.card V - 4) := by
  have hpart := H.touchingCount_add_card_induce_compl R
  rw [hcard, H.touchingCount_eq_sum_sliceEdges R, H.card_sliceEdges_three_of_isCompleteSet hcomp,
    hR] at hpart
  have hc3 : (4 : ℕ).choose 3 = 4 := by decide
  rw [hc3] at hpart
  have hdelR := hdel R hR hcomp
  have hs1 := card_sliceEdges_one_le_gammaBound hfree hR hcomp
  have hs2 := card_sliceEdges_two_le_five_mul hK5 hR hcomp
  have hinc := balancedBipartiteCount_eq_add_gammaBound hn
  omega

/-- If an `f43Minus`-free and `K_5^{(3)}`-free `3`-uniform hypergraph `H` on at least `4` vertices
has `balancedBipartiteCount (Fintype.card V)` hyperedges and deleting any complete `4`-element
vertex set leaves at most `balancedBipartiteCount (Fintype.card V - 4)` hyperedges, then every
complete `4`-element set `R` satisfies `#(H.sliceEdges R 1) = gammaBound (Fintype.card V - 4)`. -/
theorem card_sliceEdges_one_eq_gammaBound_of_not_embeds_complete_five
    {V : Type*} [Fintype V] [DecidableEq V] {H : UniformHypergraph 3 V} {R : Finset V}
    (hn : 4 ≤ Fintype.card V) (hfree : ¬ f43Minus.Embeds H)
    (hdel : ∀ R' : Finset V, #R' = 4 → H.IsCompleteSet R' →
      #(H.induce (univ \ R')).edges ≤ balancedBipartiteCount (Fintype.card V - 4))
    (hcard : #H.edges = balancedBipartiteCount (Fintype.card V))
    (hK5 : ¬ (complete 3 (Fin 5)).Embeds H)
    (hR : #R = 4) (hcomp : H.IsCompleteSet R) :
    #(H.sliceEdges R 1) = gammaBound (Fintype.card V - 4) :=
  (sliceEdges_one_and_two_eq_of_not_embeds_complete_five hn hfree hdel hcard hK5 hR hcomp).1

/-- If an `f43Minus`-free and `K_5^{(3)}`-free `3`-uniform hypergraph `H` on at least `4` vertices
has `balancedBipartiteCount (Fintype.card V)` hyperedges and deleting any complete `4`-element
vertex set leaves at most `balancedBipartiteCount (Fintype.card V - 4)` hyperedges, then for every
complete `4`-element set `R` and every external vertex `x ∉ R`, `#(H.linkEdges x R) = 5`. -/
theorem card_linkEdges_eq_five_of_not_embeds_complete_five
    {V : Type*} [Fintype V] [DecidableEq V] {H : UniformHypergraph 3 V} {R : Finset V} {x : V}
    (hn : 4 ≤ Fintype.card V) (hfree : ¬ f43Minus.Embeds H)
    (hdel : ∀ R' : Finset V, #R' = 4 → H.IsCompleteSet R' →
      #(H.induce (univ \ R')).edges ≤ balancedBipartiteCount (Fintype.card V - 4))
    (hcard : #H.edges = balancedBipartiteCount (Fintype.card V))
    (hK5 : ¬ (complete 3 (Fin 5)).Embeds H)
    (hR : #R = 4) (hcomp : H.IsCompleteSet R) (hx : x ∉ R) :
    #(H.linkEdges x R) = 5 := by
  have hs2 :=
    (sliceEdges_one_and_two_eq_of_not_embeds_complete_five hn hfree hdel hcard hK5 hR hcomp).2
  rw [← H.sum_card_linkEdges_eq_card_sliceEdges_two R] at hs2
  have hxU : x ∈ univ \ R := mem_sdiff.mpr ⟨mem_univ x, hx⟩
  have hUcard : #(univ \ R) = Fintype.card V - 4 := by
    rw [card_sdiff_of_subset (subset_univ R), card_univ, hR]
  have hx_pos : 1 ≤ Fintype.card V - 4 := hUcard ▸ card_pos.mpr ⟨x, hxU⟩
  have hsplit := add_sum_erase (univ \ R) (fun v ↦ #(H.linkEdges v R)) hxU
  have her_le : ∑ v ∈ (univ \ R).erase x, #(H.linkEdges v R) ≤ 5 * (Fintype.card V - 4 - 1) := by
    calc ∑ v ∈ (univ \ R).erase x, #(H.linkEdges v R)
        ≤ ∑ _v ∈ (univ \ R).erase x, 5 := sum_le_sum fun v hv ↦
          card_linkEdges_le_five_of_not_embeds_complete_five hK5 hR hcomp
            (mem_sdiff.mp (mem_of_mem_erase hv)).2
      _ = 5 * (Fintype.card V - 4 - 1) := by
          rw [sum_const, card_erase_of_mem hxU, hUcard, smul_eq_mul, mul_comm]
  have hx_le := card_linkEdges_le_five_of_not_embeds_complete_five hK5 hR hcomp hx
  omega

/-- Under the equality hypotheses on an `f43Minus`-free and `K_5^{(3)}`-free `3`-uniform hypergraph
`H`, every external vertex `x ∉ R` outside a complete `4`-element vertex set `R` misses a unique
`2`-element subset `P ∈ R.powersetCard 2`. -/
theorem existsUnique_missing_pair_of_not_embeds_complete_five
    {V : Type*} [Fintype V] [DecidableEq V] {H : UniformHypergraph 3 V} {R : Finset V} {x : V}
    (hn : 4 ≤ Fintype.card V) (hfree : ¬ f43Minus.Embeds H)
    (hdel : ∀ R' : Finset V, #R' = 4 → H.IsCompleteSet R' →
      #(H.induce (univ \ R')).edges ≤ balancedBipartiteCount (Fintype.card V - 4))
    (hcard : #H.edges = balancedBipartiteCount (Fintype.card V))
    (hK5 : ¬ (complete 3 (Fin 5)).Embeds H)
    (hR : #R = 4) (hcomp : H.IsCompleteSet R) (hx : x ∉ R) :
    ∃! P : Finset V, P ∈ R.powersetCard 2 ∧ insert x P ∉ H.edges := by
  have hl5 := card_linkEdges_eq_five_of_not_embeds_complete_five hn hfree hdel hcard hK5 hR hcomp hx
  have hsdiff_card : #(R.powersetCard 2 \ H.linkEdges x R) = 1 := by
    rw [card_sdiff_of_subset (H.linkEdges_subset_powersetCard_two x R), card_powersetCard, hR, hl5]
    decide
  rcases card_eq_one.mp hsdiff_card with ⟨P₀, hP₀⟩
  have hmem_iff : ∀ P : Finset V,
      P ∈ R.powersetCard 2 \ H.linkEdges x R ↔ P ∈ R.powersetCard 2 ∧ insert x P ∉ H.edges := by
    intro P
    rw [mem_sdiff, mem_linkEdges_iff]
    refine ⟨fun ⟨hPR, hnot⟩ ↦ ⟨hPR, fun he ↦ hnot ⟨(mem_powersetCard.mp hPR).1,
      (mem_powersetCard.mp hPR).2, he⟩⟩, fun ⟨hPR, hnot⟩ ↦ ⟨hPR, fun ⟨_, _, he⟩ ↦ hnot he⟩⟩
  refine ⟨P₀, (hmem_iff P₀).mp (hP₀ ▸ mem_singleton_self P₀), fun P hP ↦ ?_⟩
  exact mem_singleton.mp (hP₀ ▸ (hmem_iff P).mpr hP)

end UniqueMissingPair

/-! ### Missing-pair identity, pair-deficiency structure, and isomorphism to $B_n$ -/

section EqualityCharacterization

private def missingPair {V : Type*} [DecidableEq V] (H : UniformHypergraph 3 V) (S : Finset V)
    (x : V) : Finset V :=
  (S.powersetCard 2 \ H.linkEdges x S).biUnion id

private def missingCoreVerts {V : Type*} [DecidableEq V] (H : UniformHypergraph 3 V)
    (S : Finset V) (x y : V) : Finset V :=
  S.filter fun q ↦ insert q {x, y} ∉ H.edges

private lemma sdiff_linkEdges_eq_singleton {V : Type*} [DecidableEq V]
    {H : UniformHypergraph 3 V} {S : Finset V} {x : V}
    (hS : #S = 4) (hl5 : #(H.linkEdges x S) = 5) :
    S.powersetCard 2 \ H.linkEdges x S = {missingPair H S x} := by
  have hcard1 : #(S.powersetCard 2 \ H.linkEdges x S) = 1 := by
    rw [card_sdiff_of_subset (H.linkEdges_subset_powersetCard_two x S), card_powersetCard, hS, hl5]
    decide
  rcases card_eq_one.mp hcard1 with ⟨P, hP⟩
  have hbi : missingPair H S x = P := by rw [missingPair, hP, singleton_biUnion, id_eq]
  rw [hP, hbi]

private lemma missingPair_mem_powersetCard {V : Type*} [DecidableEq V]
    {H : UniformHypergraph 3 V} {S : Finset V} {x : V}
    (hS : #S = 4) (hl5 : #(H.linkEdges x S) = 5) :
    missingPair H S x ∈ S.powersetCard 2 := by
  have hmem : missingPair H S x ∈ S.powersetCard 2 \ H.linkEdges x S := by
    rw [sdiff_linkEdges_eq_singleton hS hl5]; exact mem_singleton_self _
  exact (mem_sdiff.mp hmem).1

private lemma missingPair_subset {V : Type*} [DecidableEq V]
    {H : UniformHypergraph 3 V} {S : Finset V} {x : V}
    (hS : #S = 4) (hl5 : #(H.linkEdges x S) = 5) :
    missingPair H S x ⊆ S :=
  (mem_powersetCard.mp (missingPair_mem_powersetCard hS hl5)).1

private lemma card_missingPair {V : Type*} [DecidableEq V]
    {H : UniformHypergraph 3 V} {S : Finset V} {x : V}
    (hS : #S = 4) (hl5 : #(H.linkEdges x S) = 5) :
    #(missingPair H S x) = 2 :=
  (mem_powersetCard.mp (missingPair_mem_powersetCard hS hl5)).2

private lemma insert_notMem_edges_iff_eq_missingPair {V : Type*} [DecidableEq V]
    {H : UniformHypergraph 3 V} {S P : Finset V} {x : V}
    (hS : #S = 4) (hl5 : #(H.linkEdges x S) = 5) (hP : P ∈ S.powersetCard 2) :
    insert x P ∉ H.edges ↔ P = missingPair H S x := by
  rcases mem_powersetCard.mp hP with ⟨hPS, hP2⟩
  rw [← mem_singleton, ← sdiff_linkEdges_eq_singleton hS hl5, mem_sdiff, mem_linkEdges_iff]
  exact ⟨fun hnot ↦ ⟨hP, fun ⟨_, _, he⟩ ↦ hnot he⟩, fun ⟨_, hnot⟩ he ↦ hnot ⟨hPS, hP2, he⟩⟩

private lemma insert_mem_edges_iff_ne_missingPair {V : Type*} [DecidableEq V]
    {H : UniformHypergraph 3 V} {S P : Finset V} {x : V}
    (hS : #S = 4) (hl5 : #(H.linkEdges x S) = 5) (hP : P ∈ S.powersetCard 2) :
    insert x P ∈ H.edges ↔ P ≠ missingPair H S x := by
  rw [← not_iff_not, not_not, insert_notMem_edges_iff_eq_missingPair hS hl5 hP]

private lemma insert_missingPair_notMem_edges {V : Type*} [DecidableEq V]
    {H : UniformHypergraph 3 V} {S : Finset V} {x : V}
    (hS : #S = 4) (hl5 : #(H.linkEdges x S) = 5) :
    insert x (missingPair H S x) ∉ H.edges :=
  (insert_notMem_edges_iff_eq_missingPair hS hl5 (missingPair_mem_powersetCard hS hl5)).mpr rfl

private lemma mem_missingCoreVerts_iff {V : Type*} [DecidableEq V]
    {H : UniformHypergraph 3 V} {S : Finset V} {x y q : V} :
    q ∈ missingCoreVerts H S x y ↔ q ∈ S ∧ insert q {x, y} ∉ H.edges :=
  mem_filter

private lemma missingCoreVerts_subset {V : Type*} [DecidableEq V]
    (H : UniformHypergraph 3 V) (S : Finset V) (x y : V) :
    missingCoreVerts H S x y ⊆ S :=
  filter_subset _ S

private lemma missingCoreVerts_comm {V : Type*} [DecidableEq V]
    (H : UniformHypergraph 3 V) (S : Finset V) (x y : V) :
    missingCoreVerts H S x y = missingCoreVerts H S y x := by
  simp only [missingCoreVerts, pair_comm x y]

private lemma coreWeight_add_card_missingCoreVerts {V : Type*} [DecidableEq V]
    (H : UniformHypergraph 3 V) (S : Finset V) (x y : V) :
    H.coreWeight S {x, y} + #(missingCoreVerts H S x y) = #S := by
  rw [coreWeight_def, missingCoreVerts, card_filter_add_card_filter_not]

private lemma insert_pair_rotate {V : Type*} [DecidableEq V] (w x y : V) :
    (insert w {x, y} : Finset V) = insert y {x, w} := by
  ext z; simp only [mem_insert, mem_singleton]; tauto

private lemma isCompleteSet_insert_erase_of_mem_missingPair {V : Type*} [DecidableEq V]
    {H : UniformHypergraph 3 V} {S : Finset V} {x q : V}
    (hS : #S = 4) (hScomp : H.IsCompleteSet S) (hlx : #(H.linkEdges x S) = 5)
    (hq : q ∈ missingPair H S x) :
    H.IsCompleteSet (insert x (S.erase q)) := by
  refine isCompleteSet_iff.mpr fun e he ↦ ?_
  rcases mem_powersetCard.mp he with ⟨he_sub, he3⟩
  by_cases hxe : x ∈ e
  · have hPsub : e.erase x ⊆ S.erase q := fun z hz ↦
      (mem_insert.mp (he_sub (mem_of_mem_erase hz))).resolve_left (ne_of_mem_erase hz)
    have hP2 : #(e.erase x) = 2 := by rw [card_erase_of_mem hxe, he3]
    have hPS : e.erase x ∈ S.powersetCard 2 :=
      mem_powersetCard.mpr ⟨hPsub.trans (erase_subset q S), hP2⟩
    have hne : e.erase x ≠ missingPair H S x := fun hEq ↦
      notMem_erase q S (hPsub (hEq ▸ hq))
    rw [← insert_erase hxe]
    exact (insert_mem_edges_iff_ne_missingPair hS hlx hPS).mpr hne
  · exact hScomp.mem_edges
      (fun z hz ↦ erase_subset q S ((mem_insert.mp (he_sub hz)).resolve_left
        fun hzx ↦ hxe (hzx ▸ hz))) he3

/-- Shifted-core missing-pair identity: for distinct external vertices
`x, y ∉ S` and `q ∈ missingPair H S x`, the number of vertices in
`(missingCoreVerts H S x y).erase q` equals `1` if `q ∈ missingPair H S y` and `0` otherwise. -/
private lemma card_erase_missingCoreVerts {V : Type*} [DecidableEq V]
    {H : UniformHypergraph 3 V} {S : Finset V} {x y q : V}
    (hlink5 : ∀ R : Finset V, #R = 4 → H.IsCompleteSet R → ∀ z ∉ R, #(H.linkEdges z R) = 5)
    (hS : #S = 4) (hScomp : H.IsCompleteSet S)
    (hx : x ∉ S) (hy : y ∉ S) (hxy : x ≠ y)
    (hq : q ∈ missingPair H S x) :
    #((missingCoreVerts H S x y).erase q) = if q ∈ missingPair H S y then 1 else 0 := by
  have hlx : #(H.linkEdges x S) = 5 := hlink5 S hS hScomp x hx
  have hly : #(H.linkEdges y S) = 5 := hlink5 S hS hScomp y hy
  have hqS : q ∈ S := missingPair_subset hS hlx hq
  let R' : Finset V := insert x (S.erase q)
  have hR'card : #R' = 4 := by
    rw [card_insert_of_notMem (fun h ↦ hx (erase_subset q S h)), card_erase_of_mem hqS, hS]
  have hR'comp : H.IsCompleteSet R' :=
    isCompleteSet_insert_erase_of_mem_missingPair hS hScomp hlx hq
  have hyR' : y ∉ R' := fun h ↦
    (mem_insert.mp h).elim (fun hyx ↦ hxy hyx.symm) (fun hyS ↦ hy (erase_subset q S hyS))
  let M' : Finset (Finset V) := R'.powersetCard 2 \ H.linkEdges y R'
  have hM'card : #M' = 1 := by
    rw [card_sdiff_of_subset (H.linkEdges_subset_powersetCard_two y R'), card_powersetCard,
      hR'card, hlink5 R' hR'card hR'comp y hyR']
    decide
  have hsplit := card_filter_add_card_filter_not (s := M') (p := fun P ↦ x ∈ P)
  have hhasx : #(M'.filter (fun P ↦ x ∈ P)) = #((missingCoreVerts H S x y).erase q) := by
    refine (card_bij (fun w _ ↦ ({x, w} : Finset V)) (fun w hw ↦ ?_) (fun w₁ hw₁ w₂ hw₂ hEq ↦ ?_)
      (fun P hP ↦ ?_)).symm
    · have hwq : w ≠ q := ne_of_mem_erase hw
      rcases mem_missingCoreVerts_iff.mp (mem_of_mem_erase hw) with ⟨hwS, hnotH⟩
      have hxw : x ≠ w := fun h ↦ hx (h ▸ hwS)
      have hPR' : ({x, w} : Finset V) ∈ R'.powersetCard 2 :=
        mem_powersetCard.mpr ⟨insert_subset (mem_insert_self x _)
          (singleton_subset_iff.mpr (mem_insert_of_mem (mem_erase.mpr ⟨hwq, hwS⟩))), card_pair hxw⟩
      have hnotL : ({x, w} : Finset V) ∉ H.linkEdges y R' := fun hL ↦ by
        rw [insert_pair_rotate w x y] at hnotH
        exact hnotH (mem_linkEdges_iff.mp hL).2.2
      exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨hPR', hnotL⟩, mem_insert_self x {w}⟩
    · have hw₁S : w₁ ∈ S := (mem_missingCoreVerts_iff.mp (mem_of_mem_erase hw₁)).1
      have hw₂S : w₂ ∈ S := (mem_missingCoreVerts_iff.mp (mem_of_mem_erase hw₂)).1
      have her := congrArg (Finset.erase · x) hEq
      rw [erase_insert (fun h ↦ hx (by rwa [mem_singleton.mp h])),
        erase_insert (fun h ↦ hx (by rwa [mem_singleton.mp h]))] at her
      exact singleton_injective her
    · rcases mem_filter.mp hP with ⟨hPM', hxP⟩
      rcases mem_sdiff.mp hPM' with ⟨hPR', hnotL⟩
      rcases mem_powersetCard.mp hPR' with ⟨hPsub, hP2⟩
      have her1 : #(P.erase x) = 1 := by rw [card_erase_of_mem hxP, hP2]
      rcases card_eq_one.mp her1 with ⟨w, hwEq⟩
      have hw_in : w ∈ P.erase x := hwEq ▸ mem_singleton_self w
      have hwSq : w ∈ S.erase q :=
        (mem_insert.mp (hPsub (mem_of_mem_erase hw_in))).resolve_left (ne_of_mem_erase hw_in)
      have hPeq : ({x, w} : Finset V) = P := by rw [← hwEq, insert_erase hxP]
      have hnotH : insert w {x, y} ∉ H.edges := fun he ↦
        hnotL (mem_linkEdges_iff.mpr ⟨hPsub, hP2, by rwa [← hPeq, ← insert_pair_rotate w x y]⟩)
      exact ⟨w, mem_erase.mpr ⟨ne_of_mem_erase hwSq,
        mem_missingCoreVerts_iff.mpr ⟨mem_of_mem_erase hwSq, hnotH⟩⟩, hPeq⟩
  have hnotx_eq : M'.filter (fun P ↦ ¬ x ∈ P) =
      if q ∈ missingPair H S y then ∅ else {missingPair H S y} := by
    ext P
    simp only [M', R', mem_filter, mem_sdiff, mem_powersetCard, mem_linkEdges_iff]
    have hsub_iff : (P ⊆ insert x (S.erase q) ∧ #P = 2) ∧ ¬ x ∈ P ↔
        P ∈ (S.erase q).powersetCard 2 := by
      rw [mem_powersetCard]
      refine ⟨fun ⟨⟨hPsub, hP2⟩, hxnot⟩ ↦ ⟨fun z hz ↦
        (mem_insert.mp (hPsub hz)).resolve_left (fun hzx ↦ hxnot (hzx ▸ hz)), hP2⟩,
        fun ⟨hPsub, hP2⟩ ↦ ⟨⟨hPsub.trans (subset_insert x _), hP2⟩,
          fun hxP ↦ hx (erase_subset q S (hPsub hxP))⟩⟩
    have hmem_iff : ((P ⊆ insert x (S.erase q) ∧ #P = 2) ∧
        ¬ (P ⊆ insert x (S.erase q) ∧ #P = 2 ∧ insert y P ∈ H.edges)) ∧ ¬ x ∈ P ↔
        P ∈ (S.erase q).powersetCard 2 ∧ P = missingPair H S y := by
      refine ⟨fun ⟨⟨hP1, hnotL⟩, hxnot⟩ ↦ ?_, fun ⟨hPSq, hPeq⟩ ↦ ?_⟩
      · have hPSq : P ∈ (S.erase q).powersetCard 2 := hsub_iff.mp ⟨hP1, hxnot⟩
        have hPS : P ∈ S.powersetCard 2 :=
          mem_powersetCard.mpr ⟨(mem_powersetCard.mp hPSq).1.trans (erase_subset q S),
            (mem_powersetCard.mp hPSq).2⟩
        exact ⟨hPSq, (insert_notMem_edges_iff_eq_missingPair hS hly hPS).mp
          fun he ↦ hnotL ⟨hP1.1, hP1.2, he⟩⟩
      · rcases hsub_iff.mpr hPSq with ⟨hP1, hxnot⟩
        have hPS : P ∈ S.powersetCard 2 :=
          mem_powersetCard.mpr ⟨(mem_powersetCard.mp hPSq).1.trans (erase_subset q S),
            (mem_powersetCard.mp hPSq).2⟩
        exact ⟨⟨hP1, fun ⟨_, _, he⟩ ↦
          ((insert_notMem_edges_iff_eq_missingPair hS hly hPS).mpr hPeq) he⟩, hxnot⟩
    rw [hmem_iff]
    by_cases hqy : q ∈ missingPair H S y
    · simp only [hqy, ↓reduceIte, notMem_empty, iff_false]
      rintro ⟨hPSq, rfl⟩
      exact notMem_erase q S ((mem_powersetCard.mp hPSq).1 hqy)
    · simp only [hqy, ↓reduceIte, mem_singleton]
      refine ⟨fun ⟨_, hEq⟩ ↦ hEq, fun hEq ↦ ⟨hEq ▸ mem_powersetCard.mpr
        ⟨subset_erase.mpr ⟨missingPair_subset hS hly, hqy⟩, card_missingPair hS hly⟩, hEq⟩⟩
  rw [hM'card, hhasx, hnotx_eq] at hsplit
  by_cases hqy : q ∈ missingPair H S y <;> simp only [hqy, ↓reduceIte, card_empty,
    card_singleton] at hsplit ⊢ <;> omega

private lemma disjoint_missingPair_of_ne {V : Type*} [DecidableEq V]
    {H : UniformHypergraph 3 V} {S : Finset V} {x y : V}
    (hlink5 : ∀ R : Finset V, #R = 4 → H.IsCompleteSet R → ∀ z ∉ R, #(H.linkEdges z R) = 5)
    (hS : #S = 4) (hScomp : H.IsCompleteSet S)
    (hx : x ∉ S) (hy : y ∉ S) (hne : missingPair H S x ≠ missingPair H S y) :
    Disjoint (missingPair H S x) (missingPair H S y) := by
  have hxy : x ≠ y := fun hEq ↦ hne (congrArg (missingPair H S) hEq)
  have hlx : #(H.linkEdges x S) = 5 := hlink5 S hS hScomp x hx
  have hly : #(H.linkEdges y S) = 5 := hlink5 S hS hScomp y hy
  have hcx := card_missingPair hS hlx
  have hcy := card_missingPair hS hly
  by_contra hndisj
  rcases not_disjoint_iff.mp hndisj with ⟨u, hux, huy⟩
  have herx1 : #((missingPair H S x).erase u) = 1 := by rw [card_erase_of_mem hux, hcx]
  have hery1 : #((missingPair H S y).erase u) = 1 := by rw [card_erase_of_mem huy, hcy]
  rcases card_eq_one.mp herx1 with ⟨v, hvEq⟩
  rcases card_eq_one.mp hery1 with ⟨w, hwEq⟩
  have hv_er : v ∈ (missingPair H S x).erase u := hvEq ▸ mem_singleton_self v
  have hw_er : w ∈ (missingPair H S y).erase u := hwEq ▸ mem_singleton_self w
  have hv_not_y : v ∉ missingPair H S y := fun hvy ↦ hne <| by
    have hPx : missingPair H S x = {u, v} := by rw [← insert_erase hux, hvEq]
    have hsub : ({u, v} : Finset V) ⊆ missingPair H S y :=
      insert_subset huy (singleton_subset_iff.mpr hvy)
    rw [hPx]
    exact eq_of_subset_of_card_le hsub (by rw [hcy, card_pair (ne_of_mem_erase hv_er).symm])
  have hw_not_x : w ∉ missingPair H S x := fun hwx ↦ hne <| by
    have hPy : missingPair H S y = {u, w} := by rw [← insert_erase huy, hwEq]
    have hsub : ({u, w} : Finset V) ⊆ missingPair H S x :=
      insert_subset hux (singleton_subset_iff.mpr hwx)
    rw [hPy]
    exact (eq_of_subset_of_card_le hsub (by rw [hcx, card_pair (ne_of_mem_erase hw_er).symm])).symm
  have hvw : v ≠ w := fun hEq ↦ hv_not_y (hEq ▸ mem_of_mem_erase hw_er)
  have hDv : (missingCoreVerts H S x y).erase v = ∅ := card_eq_zero.mp <| by
    simpa [hv_not_y] using
      card_erase_missingCoreVerts hlink5 hS hScomp hx hy hxy (mem_of_mem_erase hv_er)
  have hDw : (missingCoreVerts H S y x).erase w = ∅ := card_eq_zero.mp <| by
    simpa [hw_not_x] using
      card_erase_missingCoreVerts hlink5 hS hScomp hy hx hxy.symm (mem_of_mem_erase hw_er)
  rw [missingCoreVerts_comm H S y x] at hDw
  have hDempty : missingCoreVerts H S x y = ∅ := by
    ext z
    simp only [notMem_empty, iff_false]
    intro hz
    have hzv : z = v := by
      by_contra hne_zv
      exact notMem_empty z (hDv ▸ mem_erase.mpr ⟨hne_zv, hz⟩)
    have hzw : z = w := by
      by_contra hne_zw
      exact notMem_empty z (hDw ▸ mem_erase.mpr ⟨hne_zw, hz⟩)
    exact hvw (hzv.symm.trans hzw)
  have hDu := card_erase_missingCoreVerts hlink5 hS hScomp hx hy hxy hux
  simp [huy, hDempty] at hDu

private lemma missingPair_eq_sdiff_of_ne {V : Type*} [DecidableEq V]
    {H : UniformHypergraph 3 V} {S : Finset V} {x y : V}
    (hlink5 : ∀ R : Finset V, #R = 4 → H.IsCompleteSet R → ∀ z ∉ R, #(H.linkEdges z R) = 5)
    (hS : #S = 4) (hScomp : H.IsCompleteSet S)
    (hx : x ∉ S) (hy : y ∉ S) (hne : missingPair H S x ≠ missingPair H S y) :
    missingPair H S y = S \ missingPair H S x := by
  have hlx : #(H.linkEdges x S) = 5 := hlink5 S hS hScomp x hx
  have hly : #(H.linkEdges y S) = 5 := hlink5 S hS hScomp y hy
  have hdisj := disjoint_missingPair_of_ne hlink5 hS hScomp hx hy hne
  have hsub : missingPair H S y ⊆ S \ missingPair H S x :=
    subset_sdiff.mpr ⟨missingPair_subset hS hly, hdisj.symm⟩
  refine eq_of_subset_of_card_le hsub ?_
  rw [card_sdiff_of_subset (missingPair_subset hS hlx), hS, card_missingPair hS hlx,
    card_missingPair hS hly]

private lemma missingCoreVerts_eq_empty_of_ne {V : Type*} [DecidableEq V]
    {H : UniformHypergraph 3 V} {S : Finset V} {x y : V}
    (hlink5 : ∀ R : Finset V, #R = 4 → H.IsCompleteSet R → ∀ z ∉ R, #(H.linkEdges z R) = 5)
    (hS : #S = 4) (hScomp : H.IsCompleteSet S)
    (hx : x ∉ S) (hy : y ∉ S) (hne : missingPair H S x ≠ missingPair H S y) :
    missingCoreVerts H S x y = ∅ := by
  have hxy : x ≠ y := fun hEq ↦ hne (congrArg (missingPair H S) hEq)
  have hlx : #(H.linkEdges x S) = 5 := hlink5 S hS hScomp x hx
  have hdisj := disjoint_missingPair_of_ne hlink5 hS hScomp hx hy hne
  rcases card_eq_two.mp (card_missingPair hS hlx) with ⟨u, v, huv, huv_eq⟩
  have hux : u ∈ missingPair H S x := huv_eq ▸ mem_insert_self u {v}
  have hvx : v ∈ missingPair H S x := huv_eq ▸ mem_insert_of_mem (mem_singleton_self v)
  have huy : u ∉ missingPair H S y := disjoint_left.mp hdisj hux
  have hvy : v ∉ missingPair H S y := disjoint_left.mp hdisj hvx
  have hDu : (missingCoreVerts H S x y).erase u = ∅ := card_eq_zero.mp <| by
    simpa [huy] using card_erase_missingCoreVerts hlink5 hS hScomp hx hy hxy hux
  have hDv : (missingCoreVerts H S x y).erase v = ∅ := card_eq_zero.mp <| by
    simpa [hvy] using card_erase_missingCoreVerts hlink5 hS hScomp hx hy hxy hvx
  ext z
  simp only [notMem_empty, iff_false]
  intro hz
  have hzu : z = u := by
    by_contra hne_zu
    exact notMem_empty z (hDu ▸ mem_erase.mpr ⟨hne_zu, hz⟩)
  have hzv : z = v := by
    by_contra hne_zv
    exact notMem_empty z (hDv ▸ mem_erase.mpr ⟨hne_zv, hz⟩)
  exact huv (hzu.symm.trans hzv)

private lemma missingCoreVerts_eq_or_card_eq_one_of_eq {V : Type*} [DecidableEq V]
    {H : UniformHypergraph 3 V} {S : Finset V} {x y : V}
    (hlink5 : ∀ R : Finset V, #R = 4 → H.IsCompleteSet R → ∀ z ∉ R, #(H.linkEdges z R) = 5)
    (hS : #S = 4) (hScomp : H.IsCompleteSet S)
    (hx : x ∉ S) (hy : y ∉ S) (hxy : x ≠ y)
    (heq : missingPair H S x = missingPair H S y) :
    missingCoreVerts H S x y = missingPair H S x ∨ #(missingCoreVerts H S x y) = 1 := by
  have hlx : #(H.linkEdges x S) = 5 := hlink5 S hS hScomp x hx
  rcases card_eq_two.mp (card_missingPair hS hlx) with ⟨u, v, huv, huv_eq⟩
  have hux : u ∈ missingPair H S x := huv_eq ▸ mem_insert_self u {v}
  have hvx : v ∈ missingPair H S x := huv_eq ▸ mem_insert_of_mem (mem_singleton_self v)
  have huy : u ∈ missingPair H S y := heq ▸ hux
  have hvy : v ∈ missingPair H S y := heq ▸ hvx
  have hDu : #((missingCoreVerts H S x y).erase u) = 1 := by
    simpa [huy] using card_erase_missingCoreVerts hlink5 hS hScomp hx hy hxy hux
  have hDv : #((missingCoreVerts H S x y).erase v) = 1 := by
    simpa [hvy] using card_erase_missingCoreVerts hlink5 hS hScomp hx hy hxy hvx
  by_cases huD : u ∈ missingCoreVerts H S x y
  · have hDcard : #(missingCoreVerts H S x y) = 2 := by
      have hadd := card_erase_add_one huD; omega
    have hvD : v ∈ missingCoreVerts H S x y := by
      by_contra hvnot
      rw [erase_eq_of_notMem hvnot, hDcard] at hDv
      omega
    left
    refine (eq_of_subset_of_card_le ?_ ?_).symm
    · rw [huv_eq]; exact insert_subset huD (singleton_subset_iff.mpr hvD)
    · rw [hDcard, card_missingPair hS hlx]
  · right
    rwa [erase_eq_of_notMem huD] at hDu

private lemma missingCoreVerts_eq_of_eq {V : Type*} [DecidableEq V]
    {H : UniformHypergraph 3 V} {S : Finset V} {p q z : V}
    (hfree : ¬ f43Minus.Embeds H)
    (hlink5 : ∀ R : Finset V, #R = 4 → H.IsCompleteSet R → ∀ w ∉ R, #(H.linkEdges w R) = 5)
    (hS : #S = 4) (hScomp : H.IsCompleteSet S)
    (hp : p ∉ S) (hq : q ∉ S) (hz : z ∉ S) (hpq : p ≠ q)
    (hpq_eq : missingPair H S p = missingPair H S q)
    (hpz_ne : missingPair H S p ≠ missingPair H S z) :
    missingCoreVerts H S p q = missingPair H S p := by
  have hqz_ne : missingPair H S q ≠ missingPair H S z := hpq_eq ▸ hpz_ne
  have hpz : p ≠ z := fun hEq ↦ hpz_ne (congrArg (missingPair H S) hEq)
  have hqz : q ≠ z := fun hEq ↦ hqz_ne (congrArg (missingPair H S) hEq)
  have hDpz : missingCoreVerts H S p z = ∅ :=
    missingCoreVerts_eq_empty_of_ne hlink5 hS hScomp hp hz hpz_ne
  have hDqz : missingCoreVerts H S q z = ∅ :=
    missingCoreVerts_eq_empty_of_ne hlink5 hS hScomp hq hz hqz_ne
  have hcwpz : H.coreWeight S {p, z} = 4 := by
    have h := coreWeight_add_card_missingCoreVerts H S p z
    rw [hDpz, card_empty, hS] at h; omega
  have hcwqz : H.coreWeight S {q, z} = 4 := by
    have h := coreWeight_add_card_missingCoreVerts H S q z
    rw [hDqz, card_empty, hS] at h; omega
  have h10 := coreWeight_triple_le_ten_of_not_embeds_f43Minus hfree hS hScomp hp hq hz hpq hpz hqz
  have hcwpq := coreWeight_add_card_missingCoreVerts H S p q
  rw [hS] at hcwpq
  rcases missingCoreVerts_eq_or_card_eq_one_of_eq hlink5 hS hScomp hp hq hpq hpq_eq with hEq | h1
  · exact hEq
  · omega

private lemma exists_opposite_missingPairs {V : Type*} [Fintype V] [DecidableEq V]
    {H : UniformHypergraph 3 V} {S : Finset V}
    (hn : 8 ≤ Fintype.card V)
    (hlink5 : ∀ R : Finset V, #R = 4 → H.IsCompleteSet R → ∀ w ∉ R, #(H.linkEdges w R) = 5)
    (hS : #S = 4) (hScomp : H.IsCompleteSet S)
    (hslice1 : #(H.sliceEdges S 1) = gammaBound (Fintype.card V - 4)) :
    ∃ x₁ ∈ univ \ S, ∃ y₁ ∈ univ \ S, missingPair H S x₁ ≠ missingPair H S y₁ := by
  let U : Finset V := univ \ S
  have hUcard : #U = Fintype.card V - 4 := by
    rw [card_sdiff_of_subset (subset_univ S), card_univ, hS]
  have hsum : ∑ E ∈ U.powersetCard 2, H.coreWeight S E = gammaBound (Fintype.card V - 4) := by
    rw [H.sum_coreWeight_compl_eq_card_sliceEdges_one S, hslice1]
  have hgt : 3 * (Fintype.card V - 4).choose 2 < gammaBound (Fintype.card V - 4) := by
    rw [gammaBound_def]; omega
  have hexE : ∃ E ∈ U.powersetCard 2, ¬ H.coreWeight S E ≤ 3 := by
    by_contra hall
    push Not at hall
    have hle : ∑ E ∈ U.powersetCard 2, H.coreWeight S E ≤ 3 * (Fintype.card V - 4).choose 2 :=
      calc ∑ E ∈ U.powersetCard 2, H.coreWeight S E
          ≤ ∑ _E ∈ U.powersetCard 2, 3 := sum_le_sum hall
        _ = 3 * (Fintype.card V - 4).choose 2 := by
            rw [sum_const, card_powersetCard, hUcard, smul_eq_mul, mul_comm]
    omega
  rcases hexE with ⟨E, hEU, hEgt⟩
  rcases mem_powersetCard.mp hEU with ⟨hEsub, hE2⟩
  rcases card_eq_two.mp hE2 with ⟨x₁, y₁, hxy₁, rfl⟩
  have hx₁U : x₁ ∈ U := hEsub (mem_insert_self x₁ {y₁})
  have hy₁U : y₁ ∈ U := hEsub (mem_insert_of_mem (mem_singleton_self y₁))
  have hx₁S : x₁ ∉ S := (mem_sdiff.mp hx₁U).2
  have hy₁S : y₁ ∉ S := (mem_sdiff.mp hy₁U).2
  refine ⟨x₁, hx₁U, y₁, hy₁U, fun hEq ↦ ?_⟩
  have hcw := coreWeight_add_card_missingCoreVerts H S x₁ y₁
  rw [hS] at hcw
  rcases missingCoreVerts_eq_or_card_eq_one_of_eq hlink5 hS hScomp hx₁S hy₁S hxy₁ hEq with
    hDeq | hD1
  · rw [hDeq, card_missingPair hS (hlink5 S hS hScomp x₁ hx₁S)] at hcw; omega
  · omega

private lemma not_subset_typeClass_of_mem_edges {V : Type*} [Fintype V] [DecidableEq V]
    {H : UniformHypergraph 3 V} {S M : Finset V} {e : Finset V}
    (hlink5 : ∀ R : Finset V, #R = 4 → H.IsCompleteSet R → ∀ w ∉ R, #(H.linkEdges w R) = 5)
    (hS : #S = 4) (hMS : M ⊆ S) (hM2 : #M = 2)
    (hD : ∀ x ∈ (univ \ S).filter (fun w ↦ missingPair H S w = M),
      ∀ y ∈ (univ \ S).filter (fun w ↦ missingPair H S w = M),
        x ≠ y → missingCoreVerts H S x y = M)
    (he : e ∈ H.edges) :
    ¬ e ⊆ (univ \ S).filter (fun w ↦ missingPair H S w = M) := by
  intro he_sub
  have he3 : #e = 3 := H.edge_card e he
  have hSM_card : #(S \ M) = 2 := by rw [card_sdiff_of_subset hMS, hS, hM2]
  rcases card_pos.mp (by omega : 0 < #(S \ M)) with ⟨q, hqSM⟩
  rcases mem_sdiff.mp hqSM with ⟨hqS, hqnotM⟩
  let R₁ : Finset V := insert q e
  have hqe : q ∉ e := fun h ↦ (mem_sdiff.mp (mem_filter.mp (he_sub h)).1).2 hqS
  have hR₁card : #R₁ = 4 := by rw [card_insert_of_notMem hqe, he3]
  have hR₁comp : H.IsCompleteSet R₁ := by
    refine isCompleteSet_iff.mpr fun f hf ↦ ?_
    rcases mem_powersetCard.mp hf with ⟨hf_sub, hf3⟩
    by_cases hqf : q ∈ f
    · have hKsub : f.erase q ⊆ e := fun w hw ↦
        (mem_insert.mp (hf_sub (mem_of_mem_erase hw))).resolve_left (ne_of_mem_erase hw)
      have hK2 : #(f.erase q) = 2 := by rw [card_erase_of_mem hqf, hf3]
      rcases card_eq_two.mp hK2 with ⟨x, y, hxy, hxy_eq⟩
      have hx_e : x ∈ e := hKsub (hxy_eq ▸ mem_insert_self x {y})
      have hy_e : y ∈ e := hKsub (hxy_eq ▸ mem_insert_of_mem (mem_singleton_self y))
      have hDxy := hD x (he_sub hx_e) y (he_sub hy_e) hxy
      have hqnotD : q ∉ missingCoreVerts H S x y := hDxy ▸ hqnotM
      have hmem : insert q {x, y} ∈ H.edges := by
        by_contra hnot
        exact hqnotD (mem_missingCoreVerts_iff.mpr ⟨hqS, hnot⟩)
      rwa [← insert_erase hqf, hxy_eq]
    · have hf_sub_e : f ⊆ e := fun w hw ↦
        (mem_insert.mp (hf_sub hw)).resolve_left fun hwq ↦ hqf (hwq ▸ hw)
      exact eq_of_subset_of_card_le hf_sub_e (by rw [he3, hf3]) ▸ he
  rcases card_pos.mp (by omega : 0 < #M) with ⟨p, hpM⟩
  have hpS : p ∈ S := hMS hpM
  have hpR₁ : p ∉ R₁ := fun h ↦
    (mem_insert.mp h).elim (fun hpq ↦ hqnotM (hpq ▸ hpM))
      (fun hpe ↦ (mem_sdiff.mp (mem_filter.mp (he_sub hpe)).1).2 hpS)
  have hM₁card : #(R₁.powersetCard 2 \ H.linkEdges p R₁) = 1 := by
    rw [card_sdiff_of_subset (H.linkEdges_subset_powersetCard_two p R₁), card_powersetCard,
      hR₁card, hlink5 R₁ hR₁card hR₁comp p hpR₁]
    decide
  have he_miss : e.powersetCard 2 ⊆ R₁.powersetCard 2 \ H.linkEdges p R₁ := by
    intro K hK
    rcases mem_powersetCard.mp hK with ⟨hKe, hK2⟩
    have hKR₁ : K ∈ R₁.powersetCard 2 :=
      mem_powersetCard.mpr ⟨hKe.trans (subset_insert q e), hK2⟩
    refine mem_sdiff.mpr ⟨hKR₁, fun hL ↦ ?_⟩
    rcases card_eq_two.mp hK2 with ⟨x, y, hxy, rfl⟩
    have hx_e : x ∈ e := hKe (mem_insert_self x {y})
    have hy_e : y ∈ e := hKe (mem_insert_of_mem (mem_singleton_self y))
    have hpD : p ∈ missingCoreVerts H S x y := hD x (he_sub hx_e) y (he_sub hy_e) hxy ▸ hpM
    exact (mem_missingCoreVerts_iff.mp hpD).2 (mem_linkEdges_iff.mp hL).2.2
  have hle := card_le_card he_miss
  rw [card_powersetCard, he3, hM₁card] at hle
  exact absurd hle (by decide)

private lemma not_subset_part_of_mem_edges {V : Type*} [Fintype V] [DecidableEq V]
    {H : UniformHypergraph 3 V} {S M : Finset V} {e : Finset V}
    (hlink5 : ∀ R : Finset V, #R = 4 → H.IsCompleteSet R → ∀ w ∉ R, #(H.linkEdges w R) = 5)
    (hS : #S = 4) (hScomp : H.IsCompleteSet S) (hMS : M ⊆ S) (hM2 : #M = 2)
    (hD : ∀ x ∈ (univ \ S).filter (fun w ↦ missingPair H S w = M),
      ∀ y ∈ (univ \ S).filter (fun w ↦ missingPair H S w = M),
        x ≠ y → missingCoreVerts H S x y = M)
    (he : e ∈ H.edges) :
    ¬ e ⊆ M ∪ (univ \ S).filter (fun w ↦ missingPair H S w = M) := by
  let UM := (univ \ S).filter (fun w ↦ missingPair H S w = M)
  intro he_sub
  have he3 : #e = 3 := H.edge_card e he
  have hdisj : Disjoint M UM :=
    Disjoint.mono hMS (filter_subset _ (univ \ S)) disjoint_sdiff_self_right
  have hunion : (e ∩ M) ∪ (e ∩ UM) = e := by
    rw [← inter_union_distrib_left, inter_eq_left.mpr he_sub]
  have hadd : #(e ∩ M) + #(e ∩ UM) = 3 := by
    rw [← card_union_of_disjoint (Disjoint.mono inter_subset_right inter_subset_right hdisj),
      hunion, he3]
  have hle2 : #(e ∩ M) ≤ 2 := (card_le_card inter_subset_right).trans_eq hM2
  rcases (show #(e ∩ M) = 2 ∨ #(e ∩ M) = 1 ∨ #(e ∩ M) = 0 by omega) with hc2 | hc1 | hc0
  · have heM : e ∩ M = M := eq_of_subset_of_card_le inter_subset_right (by rw [hM2, hc2])
    rcases card_eq_one.mp (show #(e ∩ UM) = 1 by omega) with ⟨x, hxEq⟩
    have hxUM : x ∈ UM := (mem_inter.mp (hxEq ▸ mem_singleton_self x)).2
    rcases mem_filter.mp hxUM with ⟨hxU, hxM⟩
    have hxS : x ∉ S := (mem_sdiff.mp hxU).2
    have he_eq : insert x M = e := by
      rw [← singleton_union, ← hxEq, ← heM, union_comm, hunion]
    exact insert_missingPair_notMem_edges hS (hlink5 S hS hScomp x hxS) (hxM ▸ he_eq ▸ he)
  · rcases card_eq_one.mp hc1 with ⟨p, hpEq⟩
    have hpM : p ∈ M := (mem_inter.mp (hpEq ▸ mem_singleton_self p)).2
    rcases card_eq_two.mp (show #(e ∩ UM) = 2 by omega) with ⟨x, y, hxy, hxyEq⟩
    have hxUM : x ∈ UM := (mem_inter.mp (hxyEq ▸ mem_insert_self x {y})).2
    have hyUM : y ∈ UM := (mem_inter.mp (hxyEq ▸ mem_insert_of_mem (mem_singleton_self y))).2
    have he_eq : insert p {x, y} = e := by
      rw [← singleton_union, ← hpEq, ← hxyEq, hunion]
    have hpD : p ∈ missingCoreVerts H S x y := hD x hxUM y hyUM hxy ▸ hpM
    exact (mem_missingCoreVerts_iff.mp hpD).2 (he_eq ▸ he)
  · have heUM_card : #(e ∩ UM) = 3 := by omega
    have he_eq : e ∩ UM = e := eq_of_subset_of_card_le inter_subset_left (by rw [he3, heUM_card])
    exact not_subset_typeClass_of_mem_edges hlink5 hS hMS hM2 hD he
      (he_eq ▸ inter_subset_right)

/-- If an `f43Minus`-free and `K_5^{(3)}`-free `3`-uniform hypergraph `H` on at least `8` vertices
has `balancedBipartiteCount (Fintype.card V)` hyperedges and deleting any complete `4`-element
vertex set leaves at most `balancedBipartiteCount (Fintype.card V - 4)` hyperedges, then `H` is
isomorphic to `balancedBipartite3 (Fintype.card V)`. -/
theorem isIso_balancedBipartite3_of_card_eq_of_not_embeds_complete_five
    {V : Type*} [Fintype V] [DecidableEq V] {H : UniformHypergraph 3 V}
    (hn : 8 ≤ Fintype.card V) (hfree : ¬ f43Minus.Embeds H)
    (hdel : ∀ R : Finset V, #R = 4 → H.IsCompleteSet R →
      #(H.induce (univ \ R)).edges ≤ balancedBipartiteCount (Fintype.card V - 4))
    (hcard : #H.edges = balancedBipartiteCount (Fintype.card V))
    (hK5 : ¬ (complete 3 (Fin 5)).Embeds H) :
    H.IsIso (balancedBipartite3 (Fintype.card V)) := by
  have hn4 : 4 ≤ Fintype.card V := by omega
  have hgt : 3 * (Fintype.card V).choose 3 < 4 * #H.edges := by
    rw [hcard]; exact three_mul_choose_lt_four_mul_balancedBipartiteCount hn4
  rcases exists_complete_four_set_of_three_mul_choose_lt hn4 hgt with ⟨S, hS, hScomp⟩
  have hlink5 : ∀ R : Finset V, #R = 4 → H.IsCompleteSet R → ∀ w ∉ R, #(H.linkEdges w R) = 5 :=
    fun R hR hRcomp w hw ↦
      card_linkEdges_eq_five_of_not_embeds_complete_five hn4 hfree hdel hcard hK5 hR hRcomp hw
  have hslice1 : #(H.sliceEdges S 1) = gammaBound (Fintype.card V - 4) :=
    card_sliceEdges_one_eq_gammaBound_of_not_embeds_complete_five hn4 hfree hdel hcard hK5 hS hScomp
  rcases exists_opposite_missingPairs hn hlink5 hS hScomp hslice1 with
    ⟨x₁, hx₁U, y₁, hy₁U, hne₁⟩
  have hx₁S : x₁ ∉ S := (mem_sdiff.mp hx₁U).2
  have hy₁S : y₁ ∉ S := (mem_sdiff.mp hy₁U).2
  let P := missingPair H S x₁
  let Q := missingPair H S y₁
  have hPS : P ⊆ S := missingPair_subset hS (hlink5 S hS hScomp x₁ hx₁S)
  have hQS : Q ⊆ S := missingPair_subset hS (hlink5 S hS hScomp y₁ hy₁S)
  have hP2 : #P = 2 := card_missingPair hS (hlink5 S hS hScomp x₁ hx₁S)
  have hQ2 : #Q = 2 := card_missingPair hS (hlink5 S hS hScomp y₁ hy₁S)
  have hQ_eq : Q = S \ P := missingPair_eq_sdiff_of_ne hlink5 hS hScomp hx₁S hy₁S hne₁
  have hdisjPQ : Disjoint P Q := hQ_eq ▸ disjoint_sdiff_self_right
  have hunionPQ : P ∪ Q = S := by rw [hQ_eq, union_sdiff_of_subset hPS]
  have hmu_dichot : ∀ w ∈ univ \ S, missingPair H S w = P ∨ missingPair H S w = Q := by
    intro w hwU
    by_cases hwP : missingPair H S w = P
    · exact Or.inl hwP
    · right
      rw [hQ_eq]
      exact missingPair_eq_sdiff_of_ne hlink5 hS hScomp hx₁S (mem_sdiff.mp hwU).2 (Ne.symm hwP)
  let UP := (univ \ S).filter (fun w ↦ missingPair H S w = P)
  let UQ := (univ \ S).filter (fun w ↦ missingPair H S w = Q)
  have hDP : ∀ x ∈ UP, ∀ y ∈ UP, x ≠ y → missingCoreVerts H S x y = P := by
    intro x hx y hy hxy
    rcases mem_filter.mp hx with ⟨hxU, hxP⟩
    rcases mem_filter.mp hy with ⟨hyU, hyP⟩
    rw [← hxP]
    exact missingCoreVerts_eq_of_eq hfree hlink5 hS hScomp (mem_sdiff.mp hxU).2
      (mem_sdiff.mp hyU).2 hy₁S hxy (hxP.trans hyP.symm) (hxP ▸ hne₁)
  have hDQ : ∀ x ∈ UQ, ∀ y ∈ UQ, x ≠ y → missingCoreVerts H S x y = Q := by
    intro x hx y hy hxy
    rcases mem_filter.mp hx with ⟨hxU, hxQ⟩
    rcases mem_filter.mp hy with ⟨hyU, hyQ⟩
    rw [← hxQ]
    exact missingCoreVerts_eq_of_eq hfree hlink5 hS hScomp (mem_sdiff.mp hxU).2
      (mem_sdiff.mp hyU).2 hx₁S hxy (hxQ.trans hyQ.symm) (hxQ ▸ hne₁.symm)
  let A := P ∪ UP
  let B := Q ∪ UQ
  have hdisj_UPUQ : Disjoint UP UQ := disjoint_left.mpr fun w hwP hwQ ↦
    hne₁ (((mem_filter.mp hwP).2).symm.trans (mem_filter.mp hwQ).2)
  have hdisjAB : Disjoint A B := by
    refine disjoint_union_left.mpr ⟨disjoint_union_right.mpr ⟨hdisjPQ, ?_⟩,
      disjoint_union_right.mpr ⟨?_, hdisj_UPUQ⟩⟩
    · exact Disjoint.mono hPS (filter_subset _ (univ \ S)) disjoint_sdiff_self_right
    · exact (Disjoint.mono hQS (filter_subset _ (univ \ S)) disjoint_sdiff_self_right).symm
  have hunionAB : A ∪ B = univ := by
    ext w
    simp only [A, B, UP, UQ, mem_union, mem_filter, mem_univ, iff_true]
    by_cases hwS : w ∈ S
    · rcases mem_union.mp (hunionPQ ▸ hwS) with hwP | hwQ
      · exact Or.inl (Or.inl hwP)
      · exact Or.inr (Or.inl hwQ)
    · have hwU : w ∈ univ \ S := mem_sdiff.mpr ⟨mem_univ w, hwS⟩
      rcases hmu_dichot w hwU with hwP | hwQ
      · exact Or.inl (Or.inr ⟨hwU, hwP⟩)
      · exact Or.inr (Or.inr ⟨hwU, hwQ⟩)
  have hcol : H.IsTwoColorable3 := by
    refine isTwoColorable3_iff_exists_bipartition.mpr ⟨A, B, hdisjAB, hunionAB, fun e he ↦ ⟨?_, ?_⟩⟩
    · by_contra hnotA
      rw [not_nonempty_iff_eq_empty, ← disjoint_iff_inter_eq_empty] at hnotA
      have heB : e ⊆ B := fun w hwe ↦
        (mem_union.mp (hunionAB ▸ mem_univ w)).resolve_left (disjoint_left.mp hnotA hwe)
      exact not_subset_part_of_mem_edges hlink5 hS hScomp hQS hQ2 hDQ he heB
    · by_contra hnotB
      rw [not_nonempty_iff_eq_empty, ← disjoint_iff_inter_eq_empty] at hnotB
      have heA : e ⊆ A := fun w hwe ↦
        (mem_union.mp (hunionAB ▸ mem_univ w)).resolve_right (disjoint_left.mp hnotB hwe)
      exact not_subset_part_of_mem_edges hlink5 hS hScomp hPS hP2 hDP he heA
  exact isIso_balancedBipartite3_of_isTwoColorable3_card_eq hcol hcard

end EqualityCharacterization

end TauCeti.UniformHypergraph
