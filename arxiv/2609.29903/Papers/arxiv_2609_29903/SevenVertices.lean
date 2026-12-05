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

import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# Seven-Vertex Extremal Classification and Small-Order Turán Numbers for $F^-_{4,3}$

This module establishes the seven-vertex extremal bound, equality classification, $K_5^{(3)}$-free
thirty-edge characterization, and small-order Turán numbers for $F^-_{4,3}$ (`arXiv:2609.29903v1`):

1. **Exceptional seven-vertex configuration $K_7^{(3)} \setminus K_4^{(3)}$**:
   `TauCeti.UniformHypergraph.completeSevenMinusFour` on `Fin 7` with `31` hyperedges,
   $F^-_{4,3}$-freeness (`not_embeds_f43Minus_completeSevenMinusFour`), containment of $K_5^{(3)}$
   (`embeds_complete_five_completeSevenMinusFour`,
   `embeds_complete_five_of_isIso_completeSevenMinusFour`), and the missing-four-set isomorphism
   criterion (`isIso_completeSevenMinusFour_of_missing_four_set`).
2. **Missing-triple transversal inequality and seven-vertex classification**:
   the three-element transversal bound (`two_le_card_missing_inter_two_of_card_seven`), the sharp
   seven-vertex upper bound `#H.edges ≤ 31` (`card_edges_le_thirty_one_of_card_seven`), uniqueness
   of $K_7^{(3)} \setminus K_4^{(3)}$ at `31` edges
   (`card_edges_eq_thirty_one_iff_isIso_completeSevenMinusFour`), and uniqueness of $B_7$ at `30`
   edges among $F^-_{4,3}$-free and $K_5^{(3)}$-free `3`-graphs
   (`isIso_balancedBipartite3_seven_of_not_embeds_complete_five`).
3. **Small-order Turán numbers**: $\mathrm{ex}(n, F^-_{4,3}) = \binom{n}{3}$ for $n \le 6$
   (`singleTuranNumber_f43Minus_of_le_six`), $\mathrm{ex}(7, F^-_{4,3}) = 31$
   (`singleTuranNumber_f43Minus_seven`) with unique extremal `3`-graph `completeSevenMinusFour`
   (`card_edges_eq_singleTuranNumber_f43Minus_seven_iff`), and the failure of the bipartite formula
   at orders `5`, `6`, and `7`
   (`singleTuranNumber_f43Minus_ne_balancedBipartiteCount_iff_of_le_seven`).

## Main declarations

- `TauCeti.UniformHypergraph.completeSevenMinusFour`, `mem_completeSevenMinusFour_edges_iff`,
  `card_completeSevenMinusFour_edges`, `not_embeds_f43Minus_completeSevenMinusFour`,
  `not_embeds_f43Minus_of_isIso_completeSevenMinusFour`,
  `embeds_complete_five_completeSevenMinusFour`,
  `embeds_complete_five_of_isIso_completeSevenMinusFour`,
  `isIso_completeSevenMinusFour_of_missing_four_set`
- `TauCeti.UniformHypergraph.two_le_card_missing_inter_two_of_card_seven`,
  `card_edges_le_thirty_one_of_card_seven`,
  `card_edges_eq_thirty_one_iff_isIso_completeSevenMinusFour`,
  `isIso_balancedBipartite3_seven_of_not_embeds_complete_five`
- `TauCeti.UniformHypergraph.singleTuranNumber_f43Minus_of_le_six`,
  `singleTuranNumber_f43Minus_seven`, `card_edges_eq_singleTuranNumber_f43Minus_seven_iff`,
  `singleTuranNumber_f43Minus_ne_balancedBipartiteCount_iff_of_le_seven`

## Source correspondence

All labels below refer to `arXiv:2609.29903v1` (`The_Exact_Turan_Number_of_F43.tex`):

- `\label{eq:transversal}`: `two_le_card_missing_inter_two_of_card_seven`.
- `\label{lem:seven}`: `completeSevenMinusFour`, `card_completeSevenMinusFour_edges`,
  `not_embeds_f43Minus_completeSevenMinusFour`,
  `not_embeds_f43Minus_of_isIso_completeSevenMinusFour`,
  `isIso_completeSevenMinusFour_of_missing_four_set`,
  `card_edges_le_thirty_one_of_card_seven`,
  `card_edges_eq_thirty_one_iff_isIso_completeSevenMinusFour`,
  `isIso_balancedBipartite3_seven_of_not_embeds_complete_five`.
- `\label{sec:prelim}`: `embeds_complete_five_completeSevenMinusFour`,
  `embeds_complete_five_of_isIso_completeSevenMinusFour`,
  `singleTuranNumber_f43Minus_of_le_six`, `singleTuranNumber_f43Minus_seven`,
  `card_edges_eq_singleTuranNumber_f43Minus_seven_iff`,
  `singleTuranNumber_f43Minus_ne_balancedBipartiteCount_iff_of_le_seven`.

## Formalization Notes

None.
-/

public section

open Finset

namespace TauCeti.UniformHypergraph

/-! ### Exceptional `7`-vertex configuration $K_7^{(3)} \setminus K_4^{(3)}$ -/

section CompleteSevenMinusFour

/-- The `31`-edge `3`-uniform hypergraph $K_7^{(3)} \setminus K_4^{(3)}$ on `Fin 7`, retaining all
`3`-element subsets except those contained in `{0, 1, 2, 3}`. -/
def completeSevenMinusFour : UniformHypergraph 3 (Fin 7) where
  edges :=
    (univ : Finset (Fin 7)).powersetCard 3 \ ({0, 1, 2, 3} : Finset (Fin 7)).powersetCard 3
  edge_card _ he := (mem_powersetCard.mp (mem_sdiff.mp he).1).2

lemma completeSevenMinusFour_def :
    completeSevenMinusFour =
      ⟨(univ : Finset (Fin 7)).powersetCard 3 \ ({0, 1, 2, 3} : Finset (Fin 7)).powersetCard 3,
        fun _ he ↦ (mem_powersetCard.mp (mem_sdiff.mp he).1).2⟩ := by rfl

@[simp, grind =] lemma mem_completeSevenMinusFour_edges_iff {e : Finset (Fin 7)} :
    e ∈ completeSevenMinusFour.edges ↔ #e = 3 ∧ ¬ e ⊆ ({0, 1, 2, 3} : Finset (Fin 7)) := by
  rw [completeSevenMinusFour_def]; simp only [mem_sdiff, mem_powersetCard, subset_univ, true_and]
  tauto

/-- The `3`-uniform hypergraph `completeSevenMinusFour` has `31` hyperedges. -/
@[simp] theorem card_completeSevenMinusFour_edges : #completeSevenMinusFour.edges = 31 := by decide

/-- The forbidden `3`-graph `f43Minus` does not embed into `completeSevenMinusFour`. -/
theorem not_embeds_f43Minus_completeSevenMinusFour :
    ¬ f43Minus.Embeds completeSevenMinusFour := fun hemb ↦ by
  rcases embeds_iff.mp hemb with ⟨f, hf⟩; rcases isEmbed_iff.mp hf with ⟨hfinj, hfhom⟩
  let φ : Fin 7 ≃ Fin 7 := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hfinj)
  let S₀ : Finset (Fin 7) := {0, 1, 2, 3}
  have hW : #(S₀.map φ.symm.toEmbedding) = 4 := by rw [card_map]; decide
  rcases exists_edge_subset_of_card_four_f43Minus hW with ⟨e, he, heW⟩
  refine (mem_completeSevenMinusFour_edges_iff.mp ((isHom_iff.mp hfhom) e he)).2 fun y hy ↦ ?_
  rcases mem_image.mp hy with ⟨x, hxe, rfl⟩; rcases mem_map.mp (heW hxe) with ⟨z, hzS₀, rfl⟩
  change φ (φ.symm z) ∈ S₀; rwa [φ.apply_symm_apply]

/-- Any `3`-uniform hypergraph isomorphic to `completeSevenMinusFour` is `f43Minus`-free. -/
theorem not_embeds_f43Minus_of_isIso_completeSevenMinusFour {V : Type*} [DecidableEq V]
    {H : UniformHypergraph 3 V} (hiso : H.IsIso completeSevenMinusFour) : ¬ f43Minus.Embeds H :=
  fun hemb ↦ by
    rcases isIso_iff.mp hiso with ⟨φ⟩; rcases embeds_iff.mp hemb with ⟨f, hf⟩
    exact not_embeds_f43Minus_completeSevenMinusFour (φ.isInducedEmbed.isEmbed.comp hf).embeds

/-- The complete `3`-uniform hypergraph on `5` vertices embeds into `completeSevenMinusFour` via
`{0, 1, 4, 5, 6}`. -/
theorem embeds_complete_five_completeSevenMinusFour :
    (complete 3 (Fin 5)).Embeds completeSevenMinusFour := by
  refine embeds_complete_iff_exists_isCompleteSet.mpr ⟨{0, 1, 4, 5, 6}, by decide, ?_⟩
  rw [isCompleteSet_iff]; intro e he; rcases mem_powersetCard.mp he with ⟨heS, he3⟩
  refine mem_completeSevenMinusFour_edges_iff.mpr ⟨he3, fun heSub ↦ ?_⟩
  have hle : #e ≤ #(({0, 1, 4, 5, 6} : Finset (Fin 7)) ∩ {0, 1, 2, 3}) :=
    card_le_card (subset_inter heS heSub)
  have hinter : #(({0, 1, 4, 5, 6} : Finset (Fin 7)) ∩ {0, 1, 2, 3}) = 2 := by decide
  omega

/-- Every `3`-uniform hypergraph isomorphic to `completeSevenMinusFour` contains an embedded copy
of `complete 3 (Fin 5)`. -/
theorem embeds_complete_five_of_isIso_completeSevenMinusFour {V : Type*} [DecidableEq V]
    {H : UniformHypergraph 3 V} (hiso : H.IsIso completeSevenMinusFour) :
    (complete 3 (Fin 5)).Embeds H := by
  rcases isIso_iff.mp hiso.symm with ⟨φ⟩
  rcases embeds_iff.mp embeds_complete_five_completeSevenMinusFour with ⟨f, hf⟩
  exact (φ.isInducedEmbed.isEmbed.comp hf).embeds

private def finsetComplSumEquiv {V : Type*} [Fintype V] [DecidableEq V] (S : Finset V) :
    V ≃ ↥S ⊕ ↥(univ \ S) where
  toFun v := if hv : v ∈ S then Sum.inl ⟨v, hv⟩ else Sum.inr ⟨v, mem_sdiff.mpr ⟨mem_univ v, hv⟩⟩
  invFun := Sum.elim Subtype.val Subtype.val
  left_inv v := by dsimp; split_ifs <;> rfl
  right_inv := by rintro (⟨v, hv⟩ | ⟨v, hv⟩) <;> [simp [hv]; simp [(mem_sdiff.mp hv).2]]

/-- Any `3`-uniform hypergraph on `7` vertices whose hyperedges are all `3`-subsets not contained
in a fixed `4`-element vertex set `S` is isomorphic to `completeSevenMinusFour`. -/
theorem isIso_completeSevenMinusFour_of_missing_four_set {V : Type*} [Fintype V] [DecidableEq V]
    {H : UniformHypergraph 3 V} {S : Finset V} (hV : Fintype.card V = 7) (hS : #S = 4)
    (hedges : H.edges = (univ : Finset V).powersetCard 3 \ S.powersetCard 3) :
    H.IsIso completeSevenMinusFour := by
  let S₀ : Finset (Fin 7) := {0, 1, 2, 3}
  have hS₀ : #S₀ = 4 := by decide
  have hcardS : Fintype.card ↥S = Fintype.card ↥S₀ := by simp [hS, hS₀]
  have hcardC : Fintype.card ↥(univ \ S) = Fintype.card ↥(univ \ S₀) := by
    rw [Fintype.card_coe, Fintype.card_coe, card_sdiff_of_subset (subset_univ S),
      card_sdiff_of_subset (subset_univ S₀), card_univ, card_univ, hV, Fintype.card_fin, hS, hS₀]
  let eSum := Equiv.sumCongr (Fintype.equivOfCardEq hcardS) (Fintype.equivOfCardEq hcardC)
  let φ : V ≃ Fin 7 :=
    (finsetComplSumEquiv S).trans (eSum.trans (finsetComplSumEquiv S₀).symm)
  have hφS (v : V) : φ v ∈ S₀ ↔ v ∈ S := by
    by_cases hv : v ∈ S
    · simp [φ, finsetComplSumEquiv, hv, eSum]
    · have hmemC : φ v ∈ univ \ S₀ := by simp [φ, finsetComplSumEquiv, hv, eSum]
      exact ⟨fun h₀ ↦ absurd h₀ (mem_sdiff.mp hmemC).2, fun h' ↦ absurd h' hv⟩
  refine isIso_iff.mpr ⟨⟨φ, fun e he3 ↦ ?_⟩⟩
  have he3' : #(e.map φ.toEmbedding) = 3 := by simpa using he3
  rw [hedges, mem_sdiff, mem_powersetCard, mem_powersetCard, mem_completeSevenMinusFour_edges_iff]
  simp only [subset_univ, he3, he3', true_and, and_true]
  refine not_congr ⟨fun hsub i hi ↦ ?_, fun hsub v hv ↦ (hφS v).mp (hsub (mem_map_of_mem _ hv))⟩
  rcases mem_map.mp hi with ⟨v, hv, rfl⟩
  exact (hφS v).mpr (hsub hv)

end CompleteSevenMinusFour

/-! ### Missing-triple transversal bound and trace-graph structure -/

section TransversalHelpers

private lemma exists_superset_card {V : Type*} [Fintype V] {T₀ : Finset V} (k : ℕ)
    (hV : Fintype.card V = 7) (hk : k ≤ 7) (hT₀ : #T₀ ≤ k) :
    ∃ T : Finset V, T₀ ⊆ T ∧ #T = k := by
  classical
  have hle : k - #T₀ ≤ #(univ \ T₀) := by
    rw [card_sdiff_of_subset (subset_univ T₀), card_univ, hV]; omega
  rcases exists_subset_card_eq hle with ⟨R, hRsub, hRcard⟩
  have hdisj : Disjoint T₀ R := Disjoint.mono_right hRsub disjoint_sdiff_self_right
  exact ⟨T₀ ∪ R, subset_union_left, by rw [card_union_of_disjoint hdisj, hRcard]; omega⟩

private lemma exists_choice_transversal {V : Type*} [DecidableEq V] {ℱ : Finset (Finset V)}
    (hne : ∀ M ∈ ℱ, M.Nonempty) :
    ∃ T₀ : Finset V, #T₀ ≤ #ℱ ∧ ∀ M ∈ ℱ, (M ∩ T₀).Nonempty := by
  induction ℱ using Finset.induction_on with
  | empty => exact ⟨∅, by simp, fun _ h ↦ absurd h (notMem_empty _)⟩
  | @insert M₀ ℱ' hnot ih =>
    rcases ih (fun M hM ↦ hne M (mem_insert_of_mem hM)) with ⟨T', hT'le, hT'meet⟩
    rcases hne M₀ (mem_insert_self M₀ ℱ') with ⟨v₀, hv₀⟩
    refine ⟨insert v₀ T',
      (card_insert_le v₀ T').trans (by rw [card_insert_of_notMem hnot]; omega), fun M hM ↦ ?_⟩
    rcases mem_insert.mp hM with rfl | hM'
    · exact ⟨v₀, mem_inter.mpr ⟨hv₀, mem_insert_self v₀ T'⟩⟩
    · rcases hT'meet M hM' with ⟨w, hw⟩
      exact ⟨w, mem_inter.mpr ⟨(mem_inter.mp hw).1, mem_insert_of_mem (mem_inter.mp hw).2⟩⟩

private lemma inter_triple_eq_singleton {V : Type*} [DecidableEq V] {C : Finset V} {x u v : V}
    (hxC : x ∉ C) (huC : u ∈ C) (hvC : v ∉ C) : C ∩ {x, u, v} = {u} := by
  ext z; simp only [mem_inter, mem_insert, mem_singleton]
  refine ⟨fun ⟨hzC, hzT⟩ ↦ ?_, fun hzu ↦ ⟨hzu ▸ huC, Or.inr (Or.inl hzu)⟩⟩
  rcases hzT with rfl | rfl | rfl <;> [exact absurd hzC hxC; rfl; exact absurd hzC hvC]

end TransversalHelpers

section MissingTriplesAndTrace

variable {V : Type*} [Fintype V] [DecidableEq V]

private def missingFamily (H : UniformHypergraph 3 V) : Finset (Finset V) :=
  (univ : Finset V).powersetCard 3 \ H.edges

private lemma mem_missingFamily_iff {H : UniformHypergraph 3 V} {M : Finset V} :
    M ∈ missingFamily H ↔ #M = 3 ∧ M ∉ H.edges := by simp [missingFamily, mem_powersetCard]

private lemma edges_eq_sdiff_missingFamily (H : UniformHypergraph 3 V) :
    H.edges = (univ : Finset V).powersetCard 3 \ missingFamily H :=
  (Finset.sdiff_sdiff_eq_self H.edges_subset_powersetCard).symm

private lemma card_missingFamily_add_card_edges (H : UniformHypergraph 3 V) :
    #(missingFamily H) + #H.edges = (Fintype.card V).choose 3 := by
  rw [missingFamily, card_sdiff_add_card_eq_card H.edges_subset_powersetCard, card_powersetCard,
    card_univ]

private lemma sum_missingDeg_eq_three_mul (H : UniformHypergraph 3 V) :
    ∑ x : V, #((missingFamily H).filter (x ∈ ·)) = 3 * #(missingFamily H) := by
  have h1 (x : V) :
      #((missingFamily H).filter (x ∈ ·)) = ∑ M ∈ missingFamily H, if x ∈ M then 1 else 0 := by
    rw [card_eq_sum_ones, sum_filter]
  simp_rw [h1]; rw [sum_comm]
  have h2 : ∀ M ∈ missingFamily H, (∑ x : V, if x ∈ M then 1 else 0) = 3 := fun M hM ↦ by
    rw [← sum_filter, filter_mem_eq_inter, univ_inter, ← card_eq_sum_ones,
      (mem_missingFamily_iff.mp hM).1]
  rw [sum_congr rfl h2, sum_const, smul_eq_mul, mul_comm]

/-- Every `3`-element vertex set `T` meeting all missing `3`-subsets of a `7`-vertex
`f43Minus`-free `3`-uniform hypergraph `H` meets at least two missing `3`-subsets in `2`
vertices. -/
theorem two_le_card_missing_inter_two_of_card_seven {H : UniformHypergraph 3 V} {T : Finset V}
    (hV : Fintype.card V = 7) (hfree : ¬ f43Minus.Embeds H) (hT : #T = 3)
    (htrans : ∀ M ∈ (univ : Finset V).powersetCard 3 \ H.edges, (M ∩ T).Nonempty) :
    2 ≤ #(((univ : Finset V).powersetCard 3 \ H.edges).filter fun M ↦ #(M ∩ T) = 2) := by
  let S : Finset V := univ \ T
  have hcompl : univ \ S = T := Finset.sdiff_sdiff_eq_self (subset_univ T)
  have hS : #S = 4 := by rw [card_sdiff_of_subset (subset_univ T), card_univ, hV, hT]
  have hcomp : H.IsCompleteSet S := isCompleteSet_iff.mpr fun e he ↦ by
    rcases mem_powersetCard.mp he with ⟨heS, he3⟩; by_contra hnot
    rcases htrans e (mem_sdiff.mpr ⟨mem_powersetCard.mpr ⟨subset_univ e, he3⟩, hnot⟩) with ⟨v, hv⟩
    exact (mem_sdiff.mp (heS (mem_inter.mp hv).1)).2 (mem_inter.mp hv).2
  have hH_le : #(H.sliceEdges S 1) ≤ 10 := by
    rw [← H.sum_coreWeight_compl_eq_card_sliceEdges_one S, hcompl]
    exact sum_coreWeight_le_ten_of_not_embeds_f43Minus hfree hS hT disjoint_sdiff_self_left hcomp
  have hK_eq : #((complete 3 V).sliceEdges S 1) = 12 := by
    rw [← (complete 3 V).sum_coreWeight_compl_eq_card_sliceEdges_one S, hcompl]
    have h4 : ∀ P ∈ T.powersetCard 2, (complete 3 V).coreWeight S P = 4 := fun P hP ↦ by
      rcases mem_powersetCard.mp hP with ⟨hPT, hP2⟩
      rw [coreWeight_def, filter_true_of_mem fun u huS ↦ mem_edges_complete.mpr
        (by rw [card_insert_of_notMem fun h ↦ (mem_sdiff.mp huS).2 (hPT h), hP2]), hS]
    rw [sum_congr rfl h4, sum_const, card_powersetCard, hT, smul_eq_mul]; decide
  have hsub : H.sliceEdges S 1 ⊆ (complete 3 V).sliceEdges S 1 := fun e he ↦ by
    rcases mem_sliceEdges_iff.mp he with ⟨heH, h1⟩
    exact mem_sliceEdges_iff.mpr ⟨mem_edges_complete.mpr (H.edge_card e heH), h1⟩
  have hsdiff_eq : (complete 3 V).sliceEdges S 1 \ H.sliceEdges S 1 =
      ((univ : Finset V).powersetCard 3 \ H.edges).filter (fun M ↦ #(M ∩ T) = 2) := by
    ext M; simp only [mem_sdiff, mem_sliceEdges_iff, mem_edges_complete, mem_filter,
      mem_powersetCard, subset_univ, true_and]
    have hST (h3 : #M = 3) : #(M ∩ S) = 1 ↔ #(M ∩ T) = 2 := by
      have hEq : M ∩ S = M \ T := by ext x; simp [S]
      have hadd := card_sdiff_add_card_inter M T; rw [hEq]; omega
    exact ⟨fun ⟨⟨h3, h1⟩, hnot⟩ ↦ ⟨⟨h3, fun hH ↦ hnot ⟨hH, h1⟩⟩, (hST h3).mp h1⟩,
      fun ⟨⟨h3, hnot⟩, h2⟩ ↦ ⟨⟨h3, (hST h3).mpr h2⟩, fun ⟨hH, _⟩ ↦ hnot hH⟩⟩
  have hcard := card_sdiff_add_card_eq_card hsub
  rw [hsdiff_eq, hK_eq] at hcard; omega

private lemma exists_transversal_card_three_of_le_four {H : UniformHypergraph 3 V}
    (hV : Fintype.card V = 7) (hle : #(missingFamily H) ≤ 4) :
    ∃ T : Finset V, #T = 3 ∧ ∀ M ∈ missingFamily H, (M ∩ T).Nonempty := by
  have hne : ∀ M ∈ missingFamily H, M.Nonempty := fun M hM ↦
    card_pos.mp (by rw [(mem_missingFamily_iff.mp hM).1]; omega)
  by_cases h3 : #(missingFamily H) ≤ 3
  · rcases exists_choice_transversal hne with ⟨T₀, hT₀le, hT₀meet⟩
    rcases exists_superset_card 3 hV (by omega) (hT₀le.trans h3) with ⟨T, hsub, hT3⟩
    exact ⟨T, hT3, fun M hM ↦ by
      rcases hT₀meet M hM with ⟨w, hw⟩
      exact ⟨w, mem_inter.mpr ⟨(mem_inter.mp hw).1, hsub (mem_inter.mp hw).2⟩⟩⟩
  · have hcard4 : #(missingFamily H) = 4 := by omega
    have hnot_disj : ¬ (missingFamily H : Set (Finset V)).PairwiseDisjoint id := fun hpd ↦ by
      have hbi : #((missingFamily H).biUnion id) = 12 := by
        rw [card_biUnion hpd,
          sum_congr rfl (fun M hM ↦ show #(id M) = 3 from (mem_missingFamily_iff.mp hM).1),
          sum_const, hcard4, smul_eq_mul]
      have hle7 : #((missingFamily H).biUnion id) ≤ 7 := (card_le_univ _).trans_eq hV
      omega
    rw [Set.PairwiseDisjoint, Set.Pairwise] at hnot_disj; push Not at hnot_disj
    rcases hnot_disj with ⟨M₁, hM₁, M₂, hM₂, hne₁₂, hnd⟩
    rcases not_disjoint_iff.mp hnd with ⟨u, hu₁, hu₂⟩
    let ℱ' := ((missingFamily H).erase M₁).erase M₂
    have hℱ'card : #ℱ' = 2 := by
      rw [card_erase_of_mem (mem_erase.mpr ⟨hne₁₂.symm, hM₂⟩), card_erase_of_mem hM₁, hcard4]
    rcases exists_choice_transversal (ℱ := ℱ')
      (fun M hM ↦ hne M (mem_of_mem_erase (mem_of_mem_erase hM))) with ⟨T', hT'le, hT'meet⟩
    rcases exists_superset_card 3 hV (by omega) ((card_insert_le u T').trans (by omega)) with
      ⟨T, hsub, hT3⟩
    refine ⟨T, hT3, fun M hM ↦ ?_⟩
    by_cases h1 : M = M₁
    · exact ⟨u, mem_inter.mpr ⟨h1 ▸ hu₁, hsub (mem_insert_self u T')⟩⟩
    · by_cases h2 : M = M₂
      · exact ⟨u, mem_inter.mpr ⟨h2 ▸ hu₂, hsub (mem_insert_self u T')⟩⟩
      · rcases hT'meet M (mem_erase.mpr ⟨h2, mem_erase.mpr ⟨h1, hM⟩⟩) with ⟨w, hw⟩
        exact ⟨w, mem_inter.mpr
          ⟨(mem_inter.mp hw).1, hsub (mem_insert_of_mem (mem_inter.mp hw).2)⟩⟩

private lemma exists_pair_transversal_of_le_four {H : UniformHypergraph 3 V}
    (hV : Fintype.card V = 7) (hfree : ¬ f43Minus.Embeds H) (hle : #(missingFamily H) ≤ 4) :
    ∃ x y : V, x ≠ y ∧ ∀ M ∈ missingFamily H, x ∈ M ∨ y ∈ M := by
  rcases exists_transversal_card_three_of_le_four hV hle with ⟨T, hT3, hTmeet⟩
  by_contra hno_pair
  have hno_two : ∀ v ∈ T, ∃ M ∈ missingFamily H, M ∩ T = {v} := fun v hvT ↦ by
    rcases card_eq_two.mp (by rw [card_erase_of_mem hvT, hT3]) with ⟨x, y, hxy, hxy_eq⟩
    have hnot_all : ¬ ∀ M ∈ missingFamily H, x ∈ M ∨ y ∈ M := fun hall ↦ hno_pair ⟨x, y, hxy, hall⟩
    push Not at hnot_all; rcases hnot_all with ⟨M, hM, hxM, hyM⟩
    rcases hTmeet M hM with ⟨w, hw⟩; rcases mem_inter.mp hw with ⟨hwM, hwT⟩
    have honly (z : V) (hzM : z ∈ M) (hzT : z ∈ T) : z = v := by
      by_contra hzne
      have hz_er : z ∈ T.erase v := mem_erase.mpr ⟨hzne, hzT⟩
      rw [hxy_eq, mem_insert, mem_singleton] at hz_er
      rcases hz_er with rfl | rfl <;> [exact hxM hzM; exact hyM hzM]
    refine ⟨M, hM, Finset.ext fun z ↦ ?_⟩
    simp only [mem_inter, mem_singleton]
    exact ⟨fun ⟨hzM, hzT⟩ ↦ honly z hzM hzT, fun hzv ↦ hzv ▸ ⟨honly w hwM hwT ▸ hwM, hvT⟩⟩
  choose f hf_mem hf_inter using fun v : ↥T ↦ hno_two v.1 v.2
  have hfinj : Function.Injective f := fun v₁ v₂ hEq ↦
    Subtype.ext (singleton_injective
      ((hf_inter v₁).symm.trans ((congrArg (· ∩ T) hEq).trans (hf_inter v₂))))
  let N₁ := (missingFamily H).filter fun M ↦ ¬ #(M ∩ T) = 2
  have himg_sub : (univ : Finset ↥T).image f ⊆ N₁ := fun M hM ↦ by
    rcases mem_image.mp hM with ⟨v, _, rfl⟩
    exact mem_filter.mpr ⟨hf_mem v, by rw [hf_inter v, card_singleton]; omega⟩
  have hN₁_ge : 3 ≤ #N₁ := by
    calc 3 = #((univ : Finset ↥T).image f) := by
          rw [card_image_of_injective _ hfinj, card_univ, Fintype.card_coe, hT3]
      _ ≤ #N₁ := card_le_card himg_sub
  have hN₂_ge := two_le_card_missing_inter_two_of_card_seven hV hfree hT3 hTmeet
  have hpart := card_filter_add_card_filter_not (s := missingFamily H) (p := fun M ↦ #(M ∩ T) = 2)
  change #(((univ : Finset V).powersetCard 3 \ H.edges).filter fun M ↦ #(M ∩ T) = 2) + #N₁ =
    #(missingFamily H) at hpart
  omega

private lemma exists_missingDeg_ge_three_of_le_four {H : UniformHypergraph 3 V}
    (hV : Fintype.card V = 7) (hfree : ¬ f43Minus.Embeds H) (hle : #(missingFamily H) ≤ 4) :
    ∃ x : V, 3 ≤ #((missingFamily H).filter (x ∈ ·)) := by
  rcases exists_pair_transversal_of_le_four hV hfree hle with ⟨x, y, hxy, hmeet⟩
  let U : Finset V := univ \ {x, y}
  have hUcard : #U = 5 := by
    rw [card_sdiff_of_subset (subset_univ _), card_univ, hV, card_pair hxy]
  have hins_eq (z : V) : ({x, y, z} : Finset V) = insert z {x, y} := by
    ext w; simp [or_comm, or_left_comm]
  have hterm_ge : ∀ z ∈ U, 2 ≤ #((missingFamily H).filter fun M ↦ #(M ∩ {x, y, z}) = 2) :=
    fun z hzU ↦ two_le_card_missing_inter_two_of_card_seven hV hfree
      (by rw [hins_eq z, card_insert_of_notMem (mem_sdiff.mp hzU).2, card_pair hxy]) fun M hM ↦ by
        rcases hmeet M hM with hxM | hyM <;>
          [exact ⟨x, mem_inter.mpr ⟨hxM, by simp⟩⟩; exact ⟨y, mem_inter.mpr ⟨hyM, by simp⟩⟩]
  have h10 : 10 ≤ ∑ z ∈ U, #((missingFamily H).filter fun M ↦ #(M ∩ {x, y, z}) = 2) :=
    (by rw [sum_const, hUcard, smul_eq_mul] : 10 = ∑ z ∈ U, 2).trans_le (sum_le_sum hterm_ge)
  have hswap : (∑ z ∈ U, #((missingFamily H).filter fun M ↦ #(M ∩ {x, y, z}) = 2)) =
      ∑ M ∈ missingFamily H, #(U.filter fun z ↦ #(M ∩ {x, y, z}) = 2) := by
    simp_rw [card_eq_sum_ones, sum_filter]; exact sum_comm
  have hM_contrib : ∀ M ∈ missingFamily H,
      #(U.filter fun z ↦ #(M ∩ {x, y, z}) = 2) = 2 * #(M ∩ {x, y}) := fun M hM ↦ by
    have hM3 : #M = 3 := (mem_missingFamily_iff.mp hM).1
    have hpos : 0 < #(M ∩ {x, y}) := card_pos.mpr <| by
      rcases hmeet M hM with hxM | hyM <;>
        [exact ⟨x, mem_inter.mpr ⟨hxM, by simp⟩⟩; exact ⟨y, mem_inter.mpr ⟨hyM, by simp⟩⟩]
    have hle2 : #(M ∩ {x, y}) ≤ 2 := (card_le_card inter_subset_right).trans_eq (card_pair hxy)
    rcases (by omega : #(M ∩ {x, y}) = 1 ∨ #(M ∩ {x, y}) = 2) with h1 | h2
    · have hfeq : U.filter (fun z ↦ #(M ∩ {x, y, z}) = 2) = M \ {x, y} := by
        ext z; simp only [U, mem_filter, mem_sdiff, mem_univ, true_and, hins_eq]
        refine ⟨fun ⟨hznot, hc2⟩ ↦ ⟨?_, hznot⟩, fun ⟨hzM, hznot⟩ ↦ ⟨hznot, ?_⟩⟩
        · by_contra hznotM; rw [inter_insert_of_notMem hznotM, h1] at hc2; omega
        · rw [inter_insert_of_mem hzM, card_insert_of_notMem (fun h ↦ hznot (mem_inter.mp h).2), h1]
      have hsdiff := card_sdiff_add_card_inter M {x, y}; rw [hfeq, h1]; omega
    · have hsub : ({x, y} : Finset V) ⊆ M := by
        have hEq := eq_of_subset_of_card_le (inter_subset_right (s₁ := M) (s₂ := {x, y}))
          (by rw [card_pair hxy, h2])
        rw [← hEq]; exact inter_subset_left
      have hfeq : U.filter (fun z ↦ #(M ∩ {x, y, z}) = 2) = univ \ M := by
        ext z; simp only [U, mem_filter, mem_sdiff, mem_univ, true_and, hins_eq]
        refine ⟨fun ⟨hznot, hc2⟩ hzM ↦ ?_, fun hznotM ↦ ⟨fun h ↦ hznotM (hsub h), ?_⟩⟩
        · rw [inter_insert_of_mem hzM, inter_eq_right.mpr hsub,
            card_insert_of_notMem hznot, card_pair hxy] at hc2; omega
        · rw [inter_insert_of_notMem hznotM, inter_eq_right.mpr hsub, card_pair hxy]
      rw [hfeq, h2, card_sdiff_of_subset (subset_univ M), card_univ, hV, hM3]
  have hsum_deg : ∑ M ∈ missingFamily H, #(M ∩ {x, y}) =
      #((missingFamily H).filter (x ∈ ·)) + #((missingFamily H).filter (y ∈ ·)) := by
    have hpair_inter (M : Finset V) :
        #(M ∩ {x, y}) = (if x ∈ M then 1 else 0) + (if y ∈ M then 1 else 0) := by
      rw [inter_comm, ← filter_mem_eq_inter, card_eq_sum_ones, sum_filter,
        sum_insert (mem_singleton.not.mpr hxy), sum_singleton]
    simp_rw [hpair_inter, sum_add_distrib, ← sum_filter, ← card_eq_sum_ones]
  rw [hswap, sum_congr rfl hM_contrib, ← Finset.mul_sum, hsum_deg] at h10
  rcases (by omega : 3 ≤ #((missingFamily H).filter (x ∈ ·)) ∨
      3 ≤ #((missingFamily H).filter (y ∈ ·))) with hx | hy <;> [exact ⟨x, hx⟩; exact ⟨y, hy⟩]

private def traceGraph (H : UniformHypergraph 3 V) (x : V) :
    SimpleGraph ↥(univ.erase x) where
  Adj u v := u ≠ v ∧ ({x, u.1, v.1} : Finset V) ∈ missingFamily H
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, by rw [pair_comm]; exact h.2⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

private instance instDecidableRelTraceGraphAdj (H : UniformHypergraph 3 V) (x : V) :
    DecidableRel (traceGraph H x).Adj :=
  fun u v ↦ inferInstanceAs (Decidable (u ≠ v ∧ ({x, u.1, v.1} : Finset V) ∈ missingFamily H))

private def traceLift (x : V) : Sym2 ↥(univ.erase x) → Finset V :=
  Sym2.lift ⟨fun u v ↦ ({x, u.1, v.1} : Finset V), fun u v ↦ by dsimp only; rw [pair_comm]⟩

private lemma traceLift_injOn (H : UniformHypergraph 3 V) (x : V) :
    Set.InjOn (traceLift x) ↑(traceGraph H x).edgeFinset := by
  intro e₁ he₁ e₂ he₂ hEq
  induction e₁ using Sym2.ind with | _ u₁ v₁ =>
  induction e₂ using Sym2.ind with | _ u₂ v₂ =>
  have hadj₁ : u₁ ≠ v₁ := (SimpleGraph.mem_edgeFinset.mp he₁).1
  have hnot₁ : x ∉ ({u₁.1, v₁.1} : Finset V) := by
    simp [(ne_of_mem_erase u₁.2).symm, (ne_of_mem_erase v₁.2).symm]
  have hnot₂ : x ∉ ({u₂.1, v₂.1} : Finset V) := by
    simp [(ne_of_mem_erase u₂.2).symm, (ne_of_mem_erase v₂.2).symm]
  have her := congrArg (Finset.erase · x) hEq
  dsimp only [traceLift, Sym2.lift_mk] at her
  rw [erase_insert hnot₁, erase_insert hnot₂] at her
  have hu₁_mem : u₁.1 ∈ ({u₂.1, v₂.1} : Finset V) := her ▸ mem_insert_self u₁.1 {v₁.1}
  have hv₁_mem : v₁.1 ∈ ({u₂.1, v₂.1} : Finset V) :=
    her ▸ mem_insert_of_mem (mem_singleton_self v₁.1)
  rw [Sym2.eq_iff]
  rcases mem_insert.mp hu₁_mem with hu | hu <;> rcases mem_insert.mp hv₁_mem with hv | hv
  · exact absurd (Subtype.ext (hu.trans hv.symm)) hadj₁
  · exact Or.inl ⟨Subtype.ext hu, Subtype.ext (mem_singleton.mp hv)⟩
  · exact Or.inr ⟨Subtype.ext (mem_singleton.mp hu), Subtype.ext hv⟩
  · exact absurd (Subtype.ext ((mem_singleton.mp hu).trans (mem_singleton.mp hv).symm)) hadj₁

private lemma exists_traceGraph_adj_of_mem_missingFamily {H : UniformHypergraph 3 V} {x : V}
    {M : Finset V} (hM : M ∈ missingFamily H) (hxM : x ∈ M) :
    ∃ a b : ↥(univ.erase x), (traceGraph H x).Adj a b ∧ ({x, a.1, b.1} : Finset V) = M := by
  rcases card_eq_two.mp (by rw [card_erase_of_mem hxM, (mem_missingFamily_iff.mp hM).1]) with
    ⟨a₀, b₀, hab₀, hab_eq⟩
  let a : ↥(univ.erase x) :=
    ⟨a₀, mem_erase.mpr ⟨ne_of_mem_erase (hab_eq ▸ mem_insert_self a₀ {b₀}), mem_univ a₀⟩⟩
  let b : ↥(univ.erase x) :=
    ⟨b₀, mem_erase.mpr ⟨ne_of_mem_erase (hab_eq ▸ mem_insert_of_mem (mem_singleton_self b₀)),
      mem_univ b₀⟩⟩
  have hM_eq : ({x, a.1, b.1} : Finset V) = M := by
    change insert x {a₀, b₀} = M; rw [← hab_eq, insert_erase hxM]
  exact ⟨a, b, ⟨fun hEq ↦ hab₀ (congrArg Subtype.val hEq), hM_eq ▸ hM⟩, hM_eq⟩

private lemma card_traceGraph_edgeFinset (H : UniformHypergraph 3 V) (x : V) :
    #(traceGraph H x).edgeFinset = #((missingFamily H).filter (x ∈ ·)) := by
  refine card_bij (fun e _ ↦ traceLift x e) ?_
    (fun e₁ he₁ e₂ he₂ hEq ↦ traceLift_injOn H x he₁ he₂ hEq) ?_
  · intro e he
    induction e using Sym2.ind with | _ u v =>
    exact mem_filter.mpr ⟨(SimpleGraph.mem_edgeFinset.mp he).2, mem_insert_self x _⟩
  · intro M hM
    rcases mem_filter.mp hM with ⟨hMmem, hxM⟩
    rcases exists_traceGraph_adj_of_mem_missingFamily hMmem hxM with ⟨a, b, hadj, hM_eq⟩
    exact ⟨s(a, b), SimpleGraph.mem_edgeFinset.mpr hadj, hM_eq⟩

private lemma card_inter_traceTriple (x : V) (a b u v : ↥(univ.erase x)) :
    #(({x, a.1, b.1} : Finset V) ∩ {x, u.1, v.1}) =
      #(({a.1, b.1} : Finset V) ∩ {u.1, v.1}) + 1 := by
  have hinter_x : ({x, a.1, b.1} : Finset V) ∩ {x, u.1, v.1} =
      insert x (({a.1, b.1} : Finset V) ∩ {u.1, v.1}) := by
    ext z; simp only [mem_inter, mem_insert, mem_singleton]; tauto
  have hx_not : x ∉ ({a.1, b.1} : Finset V) ∩ {u.1, v.1} := by
    simp [(ne_of_mem_erase a.2).symm, (ne_of_mem_erase b.2).symm]
  rw [hinter_x, card_insert_of_notMem hx_not]

private lemma mem_cutEdges_traceGraph_iff {H : UniformHypergraph 3 V} {x : V}
    {a b u v : ↥(univ.erase x)} :
    s(a, b) ∈ (traceGraph H x).cutEdges {u, v} ↔
      (traceGraph H x).Adj a b ∧ #(({x, a.1, b.1} : Finset V) ∩ {x, u.1, v.1}) = 2 := by
  rw [SimpleGraph.mem_cutEdges_pair_iff, card_inter_traceTriple]
  refine and_congr_right fun hadj ↦ ?_
  have hab : a.1 ≠ b.1 := Subtype.val_injective.ne hadj.1
  have hcnt : #(({a.1, b.1} : Finset V) ∩ {u.1, v.1}) =
      (if a ∈ ({u, v} : Finset _) then 1 else 0) + (if b ∈ ({u, v} : Finset _) then 1 else 0) := by
    rw [← filter_mem_eq_inter, card_eq_sum_ones, sum_filter,
      sum_insert (mem_singleton.not.mpr hab), sum_singleton]
    have ha : a.1 ∈ ({u.1, v.1} : Finset V) ↔ a ∈ ({u, v} : Finset _) := by
      simp only [mem_insert, mem_singleton, Subtype.ext_iff]
    have hb : b.1 ∈ ({u.1, v.1} : Finset V) ↔ b ∈ ({u, v} : Finset _) := by
      simp only [mem_insert, mem_singleton, Subtype.ext_iff]
    simp only [ha, hb]
  rw [hcnt]
  by_cases ha : a ∈ ({u, v} : Finset _) <;> by_cases hb : b ∈ ({u, v} : Finset _) <;> simp [ha, hb]

private lemma card_traceGraph_cutEdges_pair (H : UniformHypergraph 3 V) (x : V)
    {u v : ↥(univ.erase x)} : #((traceGraph H x).cutEdges {u, v}) =
      #((missingFamily H).filter fun M ↦ x ∈ M ∧ #(M ∩ {x, u.1, v.1}) = 2) := by
  refine card_bij (fun e _ ↦ traceLift x e) ?_ (fun e₁ he₁ e₂ he₂ hEq ↦ traceLift_injOn H x
    (SimpleGraph.mem_cutEdges_iff.mp he₁).1 (SimpleGraph.mem_cutEdges_iff.mp he₂).1 hEq) ?_
  · intro e he; induction e using Sym2.ind with | _ a b =>
    rcases mem_cutEdges_traceGraph_iff.mp he with ⟨hadj, hc2⟩
    exact mem_filter.mpr ⟨hadj.2, mem_insert_self x _, hc2⟩
  · intro M hM; rcases mem_filter.mp hM with ⟨hMmem, hxM, hc2⟩
    rcases exists_traceGraph_adj_of_mem_missingFamily hMmem hxM with ⟨a, b, hadj, hM_eq⟩
    exact ⟨s(a, b), mem_cutEdges_traceGraph_iff.mpr ⟨hadj, hM_eq.symm ▸ hc2⟩, hM_eq⟩

private lemma not_forall_mem_missingFamily_of_le_four {H : UniformHypergraph 3 V} {x : V}
    (hV : Fintype.card V = 7) (hfree : ¬ f43Minus.Embeds H) (hle : #(missingFamily H) ≤ 4)
    (hall : ∀ M ∈ missingFamily H, x ∈ M) : False := by
  have hWcard : Fintype.card ↥(univ.erase x) = 6 := by
    rw [Fintype.card_coe, card_erase_of_mem (mem_univ x), card_univ, hV]
  have hGedges : #(traceGraph H x).edgeFinset ≤ 4 :=
    (card_traceGraph_edgeFinset H x).trans_le ((card_filter_le _ _).trans hle)
  rcases (traceGraph H x).exists_pair_card_cutEdges_le_one hWcard hGedges with ⟨P, hP2, hcut_le⟩
  rcases card_eq_two.mp hP2 with ⟨u, v, huv, rfl⟩
  have hT3 : #({x, u.1, v.1} : Finset V) = 3 := by
    rw [card_insert_of_notMem (by simp [(ne_of_mem_erase u.2).symm, (ne_of_mem_erase v.2).symm]),
      card_pair (Subtype.val_injective.ne huv)]
  have hge2 := two_le_card_missing_inter_two_of_card_seven hV hfree hT3 fun M hM ↦
    ⟨x, mem_inter.mpr ⟨hall M hM, mem_insert_self x _⟩⟩
  have hfeq : ((missingFamily H).filter fun M ↦ x ∈ M ∧ #(M ∩ {x, u.1, v.1}) = 2) =
      ((missingFamily H).filter fun M ↦ #(M ∩ {x, u.1, v.1}) = 2) := Finset.ext fun M ↦ by
    simp only [mem_filter]; exact ⟨fun ⟨hM, _, h2⟩ ↦ ⟨hM, h2⟩, fun ⟨hM, h2⟩ ↦ ⟨hM, hall M hM, h2⟩⟩
  rw [card_traceGraph_cutEdges_pair H x, hfeq] at hcut_le
  change #(((univ : Finset V).powersetCard 3 \ H.edges).filter fun M ↦
    #(M ∩ {x, u.1, v.1}) = 2) ≤ 1 at hcut_le
  omega

private lemma adj_iff_of_degree_two_zero {Y : Type*} [Fintype Y] [DecidableEq Y]
    {G : SimpleGraph Y} [DecidableRel G.Adj] {C' D' : Finset Y}
    (hunion : C' ∪ D' = univ) (hC' : #C' = 3)
    (hnbC : ∀ u ∈ C', G.neighborFinset u ⊆ C'.erase u)
    (hdegC : ∀ u ∈ C', G.degree u = 2) (hdegD : ∀ v ∈ D', G.degree v = 0)
    (y₁ y₂ : Y) : G.Adj y₁ y₂ ↔ y₁ ≠ y₂ ∧ y₁ ∈ C' ∧ y₂ ∈ C' := by
  have hnbC_eq : ∀ u ∈ C', G.neighborFinset u = C'.erase u := fun u hu ↦
    eq_of_subset_of_card_le (hnbC u hu)
      (by rw [card_erase_of_mem hu, hC', G.card_neighborFinset_eq_degree, hdegC u hu])
  refine ⟨fun hadj ↦ ⟨hadj.ne, ?_⟩, fun ⟨hne, hy₁, hy₂⟩ ↦
    (G.mem_neighborFinset y₁ y₂).mp (hnbC_eq y₁ hy₁ ▸ mem_erase.mpr ⟨hne.symm, hy₂⟩)⟩
  rcases mem_union.mp (hunion ▸ mem_univ y₁) with hy₁C | hy₁D
  · exact ⟨hy₁C, mem_of_mem_erase (hnbC y₁ hy₁C ((G.mem_neighborFinset y₁ y₂).mpr hadj))⟩
  · have hpos : 0 < G.degree y₁ := by
      rw [← G.card_neighborFinset_eq_degree]
      exact card_pos.mpr ⟨y₂, (G.mem_neighborFinset y₁ y₂).mpr hadj⟩
    have hd0 := hdegD y₁ hy₁D; omega

private lemma three_edge_cut_ge_two_triangle {Y : Type*} [Fintype Y] [DecidableEq Y]
    {G : SimpleGraph Y} [DecidableRel G.Adj] {A' B' : Finset Y}
    (hdisj : Disjoint A' B') (hunion : A' ∪ B' = univ) (hA' : #A' = 3) (hB' : #B' = 3)
    (hG : #G.edgeFinset = 3) (hcut : ∀ u ∈ A', ∀ v ∈ B', 2 ≤ #(G.cutEdges {u, v})) :
    (∀ y₁ y₂ : Y, G.Adj y₁ y₂ ↔ y₁ ≠ y₂ ∧ y₁ ∈ A' ∧ y₂ ∈ A') ∨
      (∀ y₁ y₂ : Y, G.Adj y₁ y₂ ↔ y₁ ≠ y₂ ∧ y₁ ∈ B' ∧ y₂ ∈ B') := by
  have hdeg_lb : ∀ p ∈ A' ×ˢ B',
      2 + (if G.Adj p.1 p.2 then 2 else 0) ≤ G.degree p.1 + G.degree p.2 := fun p hp ↦ by
    rcases mem_product.mp hp with ⟨huA, hvB⟩
    have huv : p.1 ≠ p.2 := fun hEq ↦ disjoint_left.mp hdisj huA (hEq ▸ hvB)
    by_cases hadj : G.Adj p.1 p.2
    · have hc := G.card_cutEdges_pair_of_adj hadj; have h2 := hcut p.1 huA p.2 hvB
      simp only [hadj, ↓reduceIte]; omega
    · have hc := G.card_cutEdges_pair_of_not_adj huv hadj; have h2 := hcut p.1 huA p.2 hvB
      simp only [hadj, ↓reduceIte]; omega
  have hsum_deg_prod : ∑ p ∈ A' ×ˢ B', (G.degree p.1 + G.degree p.2) = 18 := by
    rw [sum_add_distrib, sum_product, sum_product]
    have h1 : (∑ u ∈ A', ∑ v ∈ B', G.degree (u, v).1) = 3 * ∑ u ∈ A', G.degree u := by
      calc (∑ u ∈ A', ∑ v ∈ B', G.degree (u, v).1)
          = ∑ u ∈ A', 3 * G.degree u := sum_congr rfl fun u _ ↦ by
              change (∑ v ∈ B', G.degree u) = _; rw [sum_const, hB', smul_eq_mul]
        _ = 3 * ∑ u ∈ A', G.degree u := (Finset.mul_sum A' _ 3).symm
    have h2 : (∑ u ∈ A', ∑ v ∈ B', G.degree (u, v).2) = 3 * ∑ v ∈ B', G.degree v := by
      change (∑ u ∈ A', ∑ v ∈ B', G.degree v) = _; rw [sum_const, hA', smul_eq_mul]
    have htot : (∑ u ∈ A', G.degree u) + (∑ v ∈ B', G.degree v) = 6 := by
      rw [← sum_union hdisj, hunion, G.sum_degrees_eq_twice_card_edges, hG]
    omega
  have hno_cross : ∀ u ∈ A', ∀ v ∈ B', ¬ G.Adj u v := fun u₀ hu₀ v₀ hv₀ hadj₀ ↦ by
    have hp₀ : (u₀, v₀) ∈ A' ×ˢ B' := mem_product.mpr ⟨hu₀, hv₀⟩
    have hle_sum := sum_le_sum hdeg_lb
    rw [sum_add_distrib, sum_const, card_product, hA', hB', smul_eq_mul] at hle_sum
    have hsingle := single_le_sum (f := fun p : Y × Y ↦ if G.Adj p.1 p.2 then 2 else 0)
      (fun _ _ ↦ Nat.zero_le _) hp₀
    simp only [hadj₀, ↓reduceIte] at hsingle; omega
  have hdeg_sum_eq : ∀ u ∈ A', ∀ v ∈ B', G.degree u + G.degree v = 2 := fun u₀ hu₀ v₀ hv₀ ↦ by
    have hp₀ : (u₀, v₀) ∈ A' ×ˢ B' := mem_product.mpr ⟨hu₀, hv₀⟩
    have hall2 : ∀ p ∈ A' ×ˢ B', 2 ≤ G.degree p.1 + G.degree p.2 := fun p hp ↦
      (Nat.le_add_right 2 _).trans (hdeg_lb p hp)
    by_contra hne2
    have hgt2 : 3 ≤ G.degree u₀ + G.degree v₀ := by
      have h0 := hall2 (u₀, v₀) hp₀; dsimp only at h0; omega
    have h19 : 19 ≤ ∑ p ∈ A' ×ˢ B', (G.degree p.1 + G.degree p.2) := by
      rw [← add_sum_erase _ _ hp₀]; dsimp only
      have her_ge : 16 ≤ ∑ p ∈ (A' ×ˢ B').erase (u₀, v₀), (G.degree p.1 + G.degree p.2) := by
        calc 16 = ∑ p ∈ (A' ×ˢ B').erase (u₀, v₀), 2 := by
              rw [sum_const, card_erase_of_mem hp₀, card_product, hA', hB', smul_eq_mul]
          _ ≤ ∑ p ∈ (A' ×ˢ B').erase (u₀, v₀), (G.degree p.1 + G.degree p.2) :=
              sum_le_sum fun p hp ↦ hall2 p (mem_of_mem_erase hp)
      omega
    omega
  have hnbA : ∀ u ∈ A', G.neighborFinset u ⊆ A'.erase u := fun u hu w hw ↦ by
    have hadj := (G.mem_neighborFinset u w).mp hw
    refine mem_erase.mpr ⟨hadj.ne', ?_⟩
    exact (mem_union.mp (hunion ▸ mem_univ w)).resolve_right (hno_cross u hu w · <| hadj)
  have hnbB : ∀ v ∈ B', G.neighborFinset v ⊆ B'.erase v := fun v hv w hw ↦ by
    have hadj := (G.mem_neighborFinset v w).mp hw
    refine mem_erase.mpr ⟨hadj.ne', ?_⟩
    exact (mem_union.mp (hunion ▸ mem_univ w)).resolve_left (hno_cross w · v hv <| hadj.symm)
  rcases card_pos.mp (by omega : 0 < #A') with ⟨u₀, hu₀⟩
  rcases card_pos.mp (by omega : 0 < #B') with ⟨v₀, hv₀⟩
  have hu₀_le : G.degree u₀ ≤ 2 := by
    rw [← G.card_neighborFinset_eq_degree]
    exact (card_le_card (hnbA u₀ hu₀)).trans_eq (by rw [card_erase_of_mem hu₀, hA'])
  rcases (by omega : G.degree u₀ = 2 ∨ G.degree u₀ = 0 ∨ G.degree u₀ = 1) with hd2 | hd0 | hd1
  · have hv0 : ∀ v ∈ B', G.degree v = 0 := fun v hv ↦ by linarith [hdeg_sum_eq u₀ hu₀ v hv]
    have hu2 : ∀ u ∈ A', G.degree u = 2 := fun u hu ↦ by
      linarith [hdeg_sum_eq u hu v₀ hv₀, hv0 v₀ hv₀]
    exact Or.inl (adj_iff_of_degree_two_zero hunion hA' hnbA hu2 hv0)
  · have hv2 : ∀ v ∈ B', G.degree v = 2 := fun v hv ↦ by linarith [hdeg_sum_eq u₀ hu₀ v hv]
    have hu0 : ∀ u ∈ A', G.degree u = 0 := fun u hu ↦ by
      linarith [hdeg_sum_eq u hu v₀ hv₀, hv2 v₀ hv₀]
    exact Or.inr (adj_iff_of_degree_two_zero (union_comm A' B' ▸ hunion) hB' hnbB hv2 hu0)
  · exfalso
    have hv1 : ∀ v ∈ B', G.degree v = 1 := fun v hv ↦ by linarith [hdeg_sum_eq u₀ hu₀ v hv]
    have hu1 : ∀ u ∈ A', G.degree u = 1 := fun u hu ↦ by
      linarith [hdeg_sum_eq u hu v₀ hv₀, hv1 v₀ hv₀]
    have hrow : ∀ u ∈ A', (∑ w ∈ A', if G.Adj u w then 1 else 0) = 1 := fun u hu ↦ by
      have hfeq : A'.filter (G.Adj u) = G.neighborFinset u := Finset.ext fun w ↦ by
        simp only [mem_filter, G.mem_neighborFinset]
        exact ⟨fun ⟨_, h⟩ ↦ h,
          fun h ↦ ⟨mem_of_mem_erase (hnbA u hu ((G.mem_neighborFinset u w).mpr h)), h⟩⟩
      rw [← sum_filter, hfeq, ← card_eq_sum_ones, G.card_neighborFinset_eq_degree, hu1 u hu]
    have hsum3 : (∑ u ∈ A', ∑ w ∈ A', if G.Adj u w then 1 else 0) = 3 := by
      rw [sum_congr rfl hrow, sum_const, hA', smul_eq_mul]
    rcases card_eq_three.mp hA' with ⟨a, b, c, hab, hac, hbc, rfl⟩
    have hna : a ∉ ({b, c} : Finset Y) :=
      mem_insert.not.mpr (not_or.mpr ⟨hab, mem_singleton.not.mpr hac⟩)
    have hnb : b ∉ ({c} : Finset Y) := mem_singleton.not.mpr hbc
    rw [sum_insert hna, sum_insert hnb, sum_singleton] at hsum3
    simp only [sum_insert hna, sum_insert hnb, sum_singleton, SimpleGraph.irrefl, ↓reduceIte,
      G.adj_comm b a, G.adj_comm c a, G.adj_comm c b] at hsum3
    omega

private lemma triangle_side_of_erase_partition {H : UniformHypergraph 3 V} {x : V} {A B : Finset V}
    (hV : Fintype.card V = 7) (hfree : ¬ f43Minus.Embeds H)
    (hdx3 : #((missingFamily H).filter (x ∈ ·)) = 3) (hA_sub : A ⊆ univ.erase x)
    (hB_sub : B ⊆ univ.erase x) (hdisj : Disjoint A B) (hunion : A ∪ B = univ.erase x)
    (hA3 : #A = 3) (hB3 : #B = 3) (hcross : ∀ u ∈ A, ∀ v ∈ B,
      (∀ M ∈ missingFamily H, (M ∩ {x, u, v}).Nonempty) ∧
        (∀ M ∈ missingFamily H, x ∉ M → #(M ∩ {x, u, v}) ≠ 2)) :
    (∀ y₁ y₂ : ↥(univ.erase x), (traceGraph H x).Adj y₁ y₂ ↔
        y₁ ≠ y₂ ∧ y₁ ∈ A.subtype (· ∈ univ.erase x) ∧ y₂ ∈ A.subtype (· ∈ univ.erase x)) ∨
      (∀ y₁ y₂ : ↥(univ.erase x), (traceGraph H x).Adj y₁ y₂ ↔
        y₁ ≠ y₂ ∧ y₁ ∈ B.subtype (· ∈ univ.erase x) ∧ y₂ ∈ B.subtype (· ∈ univ.erase x)) := by
  let A' : Finset ↥(univ.erase x) := A.subtype (· ∈ univ.erase x)
  let B' : Finset ↥(univ.erase x) := B.subtype (· ∈ univ.erase x)
  have hdisj' : Disjoint A' B' := disjoint_left.mpr fun w hwA hwB ↦
    disjoint_left.mp hdisj (mem_subtype.mp hwA) (mem_subtype.mp hwB)
  have hunion' : A' ∪ B' = univ := Finset.ext fun ⟨w, hw⟩ ↦ by
    simp only [A', B', mem_union, mem_subtype, mem_univ, iff_true]; exact mem_union.mp (hunion ▸ hw)
  have hA'3 : #A' = 3 := by rw [card_subtype, filter_true_of_mem (fun z hz ↦ hA_sub hz), hA3]
  have hB'3 : #B' = 3 := by rw [card_subtype, filter_true_of_mem (fun z hz ↦ hB_sub hz), hB3]
  have hG3 : #(traceGraph H x).edgeFinset = 3 := by rw [card_traceGraph_edgeFinset, hdx3]
  refine three_edge_cut_ge_two_triangle hdisj' hunion' hA'3 hB'3 hG3 fun u huA v hvB ↦ ?_
  have huv : u ≠ v := fun hEq ↦ disjoint_left.mp hdisj' huA (hEq ▸ hvB)
  rcases hcross u.1 (mem_subtype.mp huA) v.1 (mem_subtype.mp hvB) with ⟨htrans, havoid⟩
  have hT3 : #({x, u.1, v.1} : Finset V) = 3 := by
    rw [card_insert_of_notMem (by simp [(ne_of_mem_erase u.2).symm, (ne_of_mem_erase v.2).symm]),
      card_pair (Subtype.val_injective.ne huv)]
  have hfeq : ((missingFamily H).filter fun M ↦ x ∈ M ∧ #(M ∩ {x, u.1, v.1}) = 2) =
      ((missingFamily H).filter fun M ↦ #(M ∩ {x, u.1, v.1}) = 2) := Finset.ext fun M ↦ by
    simp only [mem_filter]
    exact ⟨fun ⟨hM, _, h2⟩ ↦ ⟨hM, h2⟩, fun ⟨hM, h2⟩ ↦ ⟨hM, by_contra (havoid M hM · h2), h2⟩⟩
  rw [card_traceGraph_cutEdges_pair H x, hfeq]
  exact two_le_card_missing_inter_two_of_card_seven hV hfree hT3 htrans

private lemma powersetCard_insert_subset_missingFamily {H : UniformHypergraph 3 V} {x : V}
    {C : Finset V} (hC_sub : C ⊆ univ.erase x) (hC3 : #C = 3) (hCM : C ∈ missingFamily H)
    (htri : ∀ y₁ y₂ : ↥(univ.erase x), (traceGraph H x).Adj y₁ y₂ ↔
      y₁ ≠ y₂ ∧ y₁ ∈ C.subtype (· ∈ univ.erase x) ∧ y₂ ∈ C.subtype (· ∈ univ.erase x)) :
    (insert x C).powersetCard 3 ⊆ missingFamily H := fun M hM ↦ by
  rcases mem_powersetCard.mp hM with ⟨hMS, hM3⟩
  by_cases hxM : x ∈ M
  · have herC : M.erase x ⊆ C := fun z hz ↦
      (mem_insert.mp (hMS (mem_of_mem_erase hz))).resolve_left (ne_of_mem_erase hz)
    rcases card_eq_two.mp (by rw [card_erase_of_mem hxM, hM3]) with ⟨u, v, huv, huv_eq⟩
    have huC : u ∈ C := herC (huv_eq ▸ mem_insert_self u {v})
    have hvC : v ∈ C := herC (huv_eq ▸ mem_insert_of_mem (mem_singleton_self v))
    have hadj := (htri ⟨u, hC_sub huC⟩ ⟨v, hC_sub hvC⟩).mpr
      ⟨fun hEq ↦ huv (congrArg Subtype.val hEq), mem_subtype.mpr huC, mem_subtype.mpr hvC⟩
    have hMeq : ({x, u, v} : Finset V) = M := by rw [← huv_eq, insert_erase hxM]
    exact hMeq ▸ hadj.2
  · have hMC : M ⊆ C := fun z hz ↦
      (mem_insert.mp (hMS hz)).resolve_left fun hzx ↦ hxM (hzx ▸ hz)
    exact (eq_of_subset_of_card_le hMC (by rw [hC3, hM3])) ▸ hCM

end MissingTriplesAndTrace

/-! ### Seven-vertex extremal bound and equality classifications -/

section SevenVertexClassification

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Every `f43Minus`-free `3`-uniform hypergraph on `7` vertices has at most `31` hyperedges. -/
theorem card_edges_le_thirty_one_of_card_seven {H : UniformHypergraph 3 V}
    (hV : Fintype.card V = 7) (hfree : ¬ f43Minus.Embeds H) :
    #H.edges ≤ 31 := by
  have htot := card_missingFamily_add_card_edges H
  rw [hV, show (7 : ℕ).choose 3 = 35 by decide] at htot
  by_contra hgt
  rcases exists_missingDeg_ge_three_of_le_four hV hfree (by omega) with ⟨x, hx3⟩
  have hx_le : #((missingFamily H).filter (x ∈ ·)) ≤ #(missingFamily H) := card_filter_le _ _
  have hfeq : (missingFamily H).filter (x ∈ ·) = missingFamily H :=
    eq_of_subset_of_card_le (filter_subset _ _) (by omega)
  exact not_forall_mem_missingFamily_of_le_four hV hfree (by omega)
    fun M hM ↦ (mem_filter.mp (by rwa [hfeq] : M ∈ _)).2

private lemma isIso_completeSevenMinusFour_of_card_eq_thirty_one {H : UniformHypergraph 3 V}
    (hV : Fintype.card V = 7) (hfree : ¬ f43Minus.Embeds H) (hcard : #H.edges = 31) :
    H.IsIso completeSevenMinusFour := by
  have htot := card_missingFamily_add_card_edges H
  rw [hV, hcard, show (7 : ℕ).choose 3 = 35 by decide] at htot
  have hM4 : #(missingFamily H) = 4 := by omega
  rcases exists_missingDeg_ge_three_of_le_four hV hfree (by omega) with ⟨x, hx3⟩
  have hnot_all := not_forall_mem_missingFamily_of_le_four (x := x) hV hfree (by omega)
  have hdx3 : #((missingFamily H).filter (x ∈ ·)) = 3 := by
    have hle4 : #((missingFamily H).filter (x ∈ ·)) ≤ 4 := (card_filter_le _ _).trans_eq hM4
    by_contra hne3
    have hfeq : (missingFamily H).filter (x ∈ ·) = missingFamily H :=
      eq_of_subset_of_card_le (filter_subset _ _) (by omega)
    exact hnot_all fun M hM ↦ (mem_filter.mp (by rwa [hfeq] : M ∈ _)).2
  have havoid1 : #((missingFamily H).filter (x ∉ ·)) = 1 := by
    have hp := card_filter_add_card_filter_not (s := missingFamily H) (p := (x ∈ ·)); omega
  rcases card_eq_one.mp havoid1 with ⟨A, hA_eq⟩
  rcases mem_filter.mp (hA_eq ▸ mem_singleton_self A) with ⟨hAM, hxnotA⟩
  have hA3 : #A = 3 := (mem_missingFamily_iff.mp hAM).1
  have hA_unique : ∀ M ∈ missingFamily H, x ∉ M → M = A := fun M hM hxM ↦
    mem_singleton.mp (hA_eq ▸ mem_filter.mpr ⟨hM, hxM⟩)
  let B : Finset V := (univ.erase x) \ A
  have hA_sub : A ⊆ univ.erase x := fun u hu ↦
    mem_erase.mpr ⟨fun hux ↦ hxnotA (hux ▸ hu), mem_univ u⟩
  have hB3 : #B = 3 := by
    rw [card_sdiff_of_subset hA_sub, card_erase_of_mem (mem_univ x), card_univ, hV, hA3]
  have hcross : ∀ u ∈ A, ∀ v ∈ B,
      (∀ M ∈ missingFamily H, (M ∩ {x, u, v}).Nonempty) ∧
        (∀ M ∈ missingFamily H, x ∉ M → #(M ∩ {x, u, v}) ≠ 2) := fun u huA v hvB ↦ by
    refine ⟨fun M hM ↦ ?_, fun M hM hxM h2 ↦ ?_⟩
    · by_cases hxM : x ∈ M
      · exact ⟨x, mem_inter.mpr ⟨hxM, mem_insert_self x _⟩⟩
      · rw [hA_unique M hM hxM]; exact ⟨u, mem_inter.mpr ⟨huA, by simp⟩⟩
    · rw [hA_unique M hM hxM,
        inter_triple_eq_singleton hxnotA huA (mem_sdiff.mp hvB).2, card_singleton] at h2
      omega
  rcases triangle_side_of_erase_partition hV hfree hdx3 hA_sub sdiff_subset
      disjoint_sdiff_self_right (union_sdiff_of_subset hA_sub) hA3 hB3 hcross with htriA | htriB
  · have hS4 : #(insert x A) = 4 := by rw [card_insert_of_notMem hxnotA, hA3]
    have hMeq : missingFamily H = (insert x A).powersetCard 3 :=
      (eq_of_subset_of_card_le (powersetCard_insert_subset_missingFamily hA_sub hA3 hAM htriA)
        (by rw [hM4, card_powersetCard, hS4]; decide)).symm
    exact isIso_completeSevenMinusFour_of_missing_four_set hV hS4
      (by rw [edges_eq_sdiff_missingFamily, hMeq])
  · exfalso
    rcases exists_subset_card_eq (by rw [hA3]; omega : 2 ≤ #A) with ⟨P, hPA, hP2⟩
    rcases card_eq_two.mp hP2 with ⟨u, v, huv, rfl⟩
    have huA : u ∈ A := hPA (mem_insert_self u {v})
    have hvA : v ∈ A := hPA (mem_insert_of_mem (mem_singleton_self v))
    have hT3 : #({x, u, v} : Finset V) = 3 := by
      rw [card_insert_of_notMem (by simp [show x ≠ u from fun h ↦ hxnotA (h ▸ huA),
          show x ≠ v from fun h ↦ hxnotA (h ▸ hvA)]), card_pair huv]
    have hge2 := two_le_card_missing_inter_two_of_card_seven hV hfree hT3 fun M hM ↦ by
      by_cases hxM : x ∈ M
      · exact ⟨x, mem_inter.mpr ⟨hxM, mem_insert_self x _⟩⟩
      · rw [hA_unique M hM hxM]; exact ⟨u, mem_inter.mpr ⟨huA, by simp⟩⟩
    have hsub_A : ((missingFamily H).filter fun M ↦ #(M ∩ {x, u, v}) = 2) ⊆ {A} :=
      fun M hM ↦ by
        rcases mem_filter.mp hM with ⟨hMmem, hc2⟩
        rw [mem_singleton]; by_contra hneA
        have hxM : x ∈ M := by by_contra hxnot; exact hneA (hA_unique M hMmem hxnot)
        rcases exists_traceGraph_adj_of_mem_missingFamily hMmem hxM with ⟨a', b', hadj, hMeq⟩
        rcases (htriB a' b').mp hadj with ⟨_, haB', hbB'⟩
        have ha_notA : a'.1 ∉ A := (mem_sdiff.mp (mem_subtype.mp haB')).2
        have hb_notA : b'.1 ∉ A := (mem_sdiff.mp (mem_subtype.mp hbB')).2
        have hempty : ({a'.1, b'.1} : Finset V) ∩ {u, v} = ∅ := by
          ext z; simp only [mem_inter, mem_insert, mem_singleton, notMem_empty, iff_false, not_and]
          rintro (hza | hzb) hPA' <;>
            [exact ha_notA (hza ▸ hPA (mem_insert.mpr (hPA'.imp id mem_singleton.mpr)));
             exact hb_notA (hzb ▸ hPA (mem_insert.mpr (hPA'.imp id mem_singleton.mpr)))]
        have hc1 := card_inter_traceTriple x a' b' ⟨u, hA_sub huA⟩ ⟨v, hA_sub hvA⟩
        rw [← hMeq] at hc2; dsimp only at hc1; rw [hempty, card_empty] at hc1; omega
    have hle1 : #((missingFamily H).filter fun M ↦ #(M ∩ {x, u, v}) = 2) ≤ 1 :=
      (card_le_card hsub_A).trans_eq (card_singleton A)
    change #(((univ : Finset V).powersetCard 3 \ H.edges).filter fun M ↦
      #(M ∩ {x, u, v}) = 2) ≤ 1 at hle1
    omega

/-- Among `f43Minus`-free `3`-uniform hypergraphs `H` on `7` vertices, `#H.edges = 31` holds if
and only if `H` is isomorphic to `completeSevenMinusFour`. -/
theorem card_edges_eq_thirty_one_iff_isIso_completeSevenMinusFour {H : UniformHypergraph 3 V}
    (hV : Fintype.card V = 7) (hfree : ¬ f43Minus.Embeds H) :
    #H.edges = 31 ↔ H.IsIso completeSevenMinusFour := by
  refine ⟨isIso_completeSevenMinusFour_of_card_eq_thirty_one hV hfree, fun hiso ↦ ?_⟩
  rcases isIso_iff.mp hiso with ⟨φ⟩
  rw [φ.card_edges_eq, card_completeSevenMinusFour_edges]

private lemma isIso_balancedBipartite3_seven_of_triangle_side {H : UniformHypergraph 3 V} {x : V}
    {C D : Finset V} (hV : Fintype.card V = 7) (hM5 : #(missingFamily H) = 5)
    (hxC : x ∉ C) (hxD : x ∉ D) (hdisj : Disjoint C D) (hunion : C ∪ D = univ.erase x)
    (hC3 : #C = 3) (hD3 : #D = 3) (hCM : C ∈ missingFamily H) (hDM : D ∈ missingFamily H)
    (htri : ∀ y₁ y₂ : ↥(univ.erase x),
      (traceGraph H x).Adj y₁ y₂ ↔
        y₁ ≠ y₂ ∧ y₁ ∈ C.subtype (· ∈ univ.erase x) ∧ y₂ ∈ C.subtype (· ∈ univ.erase x)) :
    H.IsIso (balancedBipartite3 7) := by
  let P₁ : Finset V := D
  let P₂ : Finset V := insert x C
  have hP₂4 : #P₂ = 4 := by rw [card_insert_of_notMem hxC, hC3]
  have hdisjP : Disjoint P₁ P₂ := disjoint_insert_right.mpr ⟨hxD, hdisj.symm⟩
  have hunionP : P₁ ∪ P₂ = univ := Finset.ext fun z ↦ by
    simp only [P₁, P₂, mem_union, mem_insert, mem_univ, iff_true]
    by_cases hzx : z = x; · exact Or.inr (Or.inl hzx)
    exact (mem_union.mp (hunion.symm ▸ mem_erase.mpr ⟨hzx, mem_univ z⟩)).elim
      (Or.inr ∘ Or.inr) Or.inl
  have hsubM : P₁.powersetCard 3 ∪ P₂.powersetCard 3 ⊆ missingFamily H := union_subset
    (fun M hM ↦ (eq_of_subset_of_card_le (mem_powersetCard.mp hM).1
      (by rw [hD3, (mem_powersetCard.mp hM).2])) ▸ hDM)
    (powersetCard_insert_subset_missingFamily (subset_union_left.trans_eq hunion) hC3 hCM htri)
  have hdisj_pow : Disjoint (P₁.powersetCard 3) (P₂.powersetCard 3) :=
    disjoint_left.mpr fun M hM₁ hM₂ ↦ by
      rcases mem_powersetCard.mp hM₁ with ⟨hsub₁, h3⟩
      rcases card_pos.mp (by omega : 0 < #M) with ⟨z, hz⟩
      exact disjoint_left.mp hdisjP (hsub₁ hz) ((mem_powersetCard.mp hM₂).1 hz)
  have hcard_pow : #(P₁.powersetCard 3 ∪ P₂.powersetCard 3) = 5 := by
    rw [card_union_of_disjoint hdisj_pow, card_powersetCard, card_powersetCard, hD3, hP₂4]; decide
  have hMeq : missingFamily H = P₁.powersetCard 3 ∪ P₂.powersetCard 3 :=
    (eq_of_subset_of_card_le hsubM (by rw [hM5, hcard_pow])).symm
  have hiso := isIso_balancedBipartite3_of_bipartition (H := H) hdisjP hunionP
    (Or.inl ⟨by rw [hV, hD3], by rw [hV, hP₂4]⟩) (by rw [edges_eq_sdiff_missingFamily, hMeq])
  rwa [hV] at hiso

/-- Every `7`-vertex `3`-uniform hypergraph `H` with `30` hyperedges that embeds neither
`f43Minus` nor `complete 3 (Fin 5)` is isomorphic to `balancedBipartite3 7`. -/
theorem isIso_balancedBipartite3_seven_of_not_embeds_complete_five {H : UniformHypergraph 3 V}
    (hV : Fintype.card V = 7) (hfree : ¬ f43Minus.Embeds H)
    (hK5 : ¬ (complete 3 (Fin 5)).Embeds H) (hcard : #H.edges = 30) :
    H.IsIso (balancedBipartite3 7) := by
  have htot := card_missingFamily_add_card_edges H
  rw [hV, hcard, show (7 : ℕ).choose 3 = 35 by decide] at htot
  have hM5 : #(missingFamily H) = 5 := by omega
  have hno_pair : ∀ Q : Finset V, #Q = 2 → ¬ ∀ M ∈ missingFamily H, (M ∩ Q).Nonempty :=
    fun Q hQ2 hall ↦ by
      let X : Finset V := univ \ Q
      have hX5 : #X = 5 := by rw [card_sdiff_of_subset (subset_univ Q), card_univ, hV, hQ2]
      have hXcomp : H.IsCompleteSet X := isCompleteSet_iff.mpr fun e he ↦ by
        rcases mem_powersetCard.mp he with ⟨heX, he3⟩
        by_contra hnot
        rcases hall e (mem_missingFamily_iff.mpr ⟨he3, hnot⟩) with ⟨z, hz⟩
        exact (mem_sdiff.mp (heX (mem_inter.mp hz).1)).2 (mem_inter.mp hz).2
      exact (not_embeds_complete_iff_forall_not_isCompleteSet.mp hK5) X hX5 hXcomp
  have hdeg_le3 : ∀ x : V, #((missingFamily H).filter (x ∈ ·)) ≤ 3 := fun x ↦ by
    by_contra hgt3
    have hav_le1 : #((missingFamily H).filter (x ∉ ·)) ≤ 1 := by
      have hp := card_filter_add_card_filter_not (s := missingFamily H) (p := (x ∈ ·)); omega
    rcases exists_choice_transversal (ℱ := (missingFamily H).filter (x ∉ ·))
      (fun M hM ↦ card_pos.mp (by rw [(mem_missingFamily_iff.mp (mem_filter.mp hM).1).1]; omega))
      with ⟨T₀, hT₀le, hT₀meet⟩
    rcases exists_superset_card 2 hV (by omega) ((card_insert_le x T₀).trans (by omega)) with
      ⟨Q, hQsub, hQ2⟩
    refine hno_pair Q hQ2 fun M hM ↦ ?_
    by_cases hxM : x ∈ M
    · exact ⟨x, mem_inter.mpr ⟨hxM, hQsub (mem_insert_self x T₀)⟩⟩
    · rcases hT₀meet M (mem_filter.mpr ⟨hM, hxM⟩) with ⟨w, hw⟩
      exact ⟨w, mem_inter.mpr ⟨(mem_inter.mp hw).1, hQsub (mem_insert_of_mem (mem_inter.mp hw).2)⟩⟩
  have hex_deg3 : ∃ x : V, #((missingFamily H).filter (x ∈ ·)) = 3 := by
    by_contra! hne3
    have hsum15 := sum_missingDeg_eq_three_mul H; rw [hM5] at hsum15
    have hle14 : ∑ x : V, #((missingFamily H).filter (x ∈ ·)) ≤ 14 :=
      (sum_le_sum fun x _ ↦ (by have hd := hdeg_le3 x; have hn := hne3 x; omega : _ ≤ 2)).trans_eq
        (by rw [sum_const, card_univ, hV, smul_eq_mul])
    omega
  rcases hex_deg3 with ⟨x, hdx3⟩
  have hav2 : #((missingFamily H).filter (x ∉ ·)) = 2 := by
    have hp := card_filter_add_card_filter_not (s := missingFamily H) (p := (x ∈ ·)); omega
  rcases card_eq_two.mp hav2 with ⟨A, B, hAB_ne, hAB_eq⟩
  rcases mem_filter.mp (hAB_eq ▸ mem_insert_self A {B}) with ⟨hAM, hxnotA⟩
  rcases mem_filter.mp (hAB_eq ▸ mem_insert_of_mem (mem_singleton_self B)) with ⟨hBM, hxnotB⟩
  have hA3 : #A = 3 := (mem_missingFamily_iff.mp hAM).1
  have hB3 : #B = 3 := (mem_missingFamily_iff.mp hBM).1
  have hAB_avoid : ∀ M ∈ missingFamily H, x ∉ M → M = A ∨ M = B := fun M hM hxM ↦ by
    simpa using (hAB_eq ▸ mem_filter.mpr ⟨hM, hxM⟩ : M ∈ ({A, B} : Finset (Finset V)))
  have hdisjAB : Disjoint A B := by
    by_contra hnd
    rcases not_disjoint_iff.mp hnd with ⟨y, hyA, hyB⟩
    refine hno_pair {x, y} (card_pair fun hEq ↦ hxnotA (hEq ▸ hyA)) fun M hM ↦ ?_
    by_cases hxM : x ∈ M
    · exact ⟨x, mem_inter.mpr ⟨hxM, mem_insert_self x _⟩⟩
    · rcases hAB_avoid M hM hxM with rfl | rfl <;>
        exact ⟨y, mem_inter.mpr ⟨by assumption, mem_insert_of_mem (mem_singleton_self y)⟩⟩
  have hA_sub : A ⊆ univ.erase x := fun z hz ↦
    mem_erase.mpr ⟨fun hzx ↦ hxnotA (hzx ▸ hz), mem_univ z⟩
  have hB_sub : B ⊆ univ.erase x := fun z hz ↦
    mem_erase.mpr ⟨fun hzx ↦ hxnotB (hzx ▸ hz), mem_univ z⟩
  have hunionAB : A ∪ B = univ.erase x :=
    eq_of_subset_of_card_le (union_subset hA_sub hB_sub)
      (by rw [card_erase_of_mem (mem_univ x), card_univ, hV,
        card_union_of_disjoint hdisjAB, hA3, hB3])
  have hcross : ∀ u ∈ A, ∀ v ∈ B,
      (∀ M ∈ missingFamily H, (M ∩ {x, u, v}).Nonempty) ∧
        (∀ M ∈ missingFamily H, x ∉ M → #(M ∩ {x, u, v}) ≠ 2) := fun u huA v hvB ↦ by
    refine ⟨fun M hM ↦ ?_, fun M hM hxM h2 ↦ ?_⟩
    · by_cases hxM : x ∈ M
      · exact ⟨x, mem_inter.mpr ⟨hxM, mem_insert_self x _⟩⟩
      · rcases hAB_avoid M hM hxM with rfl | rfl <;>
          [exact ⟨u, mem_inter.mpr ⟨huA, by simp⟩⟩; exact ⟨v, mem_inter.mpr ⟨hvB, by simp⟩⟩]
    · rcases hAB_avoid M hM hxM with hMA | hMB
      · rw [hMA, inter_triple_eq_singleton hxnotA huA (disjoint_right.mp hdisjAB hvB),
          card_singleton] at h2; omega
      · rw [hMB, pair_comm u v, inter_triple_eq_singleton hxnotB hvB
          (disjoint_left.mp hdisjAB huA), card_singleton] at h2; omega
  rcases triangle_side_of_erase_partition hV hfree hdx3 hA_sub hB_sub hdisjAB hunionAB hA3 hB3
      hcross with htriA | htriB
  · exact isIso_balancedBipartite3_seven_of_triangle_side hV hM5 hxnotA hxnotB hdisjAB
      hunionAB hA3 hB3 hAM hBM htriA
  · exact isIso_balancedBipartite3_seven_of_triangle_side hV hM5 hxnotB hxnotA hdisjAB.symm
      (union_comm A B ▸ hunionAB) hB3 hA3 hBM hAM htriB

end SevenVertexClassification

/-! ### Small-order Turán numbers for $F^-_{4,3}$ -/

section SmallOrderTuranNumbers

/-- For every `n ≤ 6`, `singleTuranNumber f43Minus n = n.choose 3`. -/
theorem singleTuranNumber_f43Minus_of_le_six {n : ℕ} (hn : n ≤ 6) :
    singleTuranNumber f43Minus n = n.choose 3 := by
  refine le_antisymm (singleTuranNumber_le_choose f43Minus n) ?_
  have hfree : ¬ f43Minus.Embeds (complete 3 (Fin n)) := fun hemb ↦ by
    rcases embeds_iff.mp hemb with ⟨f, hf⟩
    have hcard := Fintype.card_le_of_injective f (isEmbed_iff.mp hf).1
    simp only [Fintype.card_fin] at hcard; omega
  have hle := card_edges_le_singleTuranNumber hfree
  rwa [card_edges_complete, Fintype.card_fin] at hle

/-- At order `7`, `singleTuranNumber f43Minus 7 = 31`. -/
theorem singleTuranNumber_f43Minus_seven : singleTuranNumber f43Minus 7 = 31 := by
  have hnot_empty : ¬ f43Minus.Embeds (empty 3 (Fin 7)) := fun hemb ↦ by
    rcases f43Minus_edges_nonempty with ⟨e, he⟩
    rcases embeds_iff.mp hemb with ⟨f, hf⟩
    have hedge := (isHom_iff.mp (isEmbed_iff.mp hf).2) e he
    rw [edges_empty] at hedge
    exact notMem_empty _ hedge
  rcases exists_not_embeds_card_edges_eq_singleTuranNumber hnot_empty with ⟨H, hHfree, hHcard⟩
  have hup : singleTuranNumber f43Minus 7 ≤ 31 :=
    hHcard ▸ card_edges_le_thirty_one_of_card_seven (Fintype.card_fin 7) hHfree
  have hlo : 31 ≤ singleTuranNumber f43Minus 7 := by
    have h := card_edges_le_singleTuranNumber not_embeds_f43Minus_completeSevenMinusFour
    rwa [card_completeSevenMinusFour_edges] at h
  exact le_antisymm hup hlo

/-- Among `f43Minus`-free `3`-uniform hypergraphs on `Fin 7`, `singleTuranNumber f43Minus 7` is
attained if and only if the hypergraph is isomorphic to `completeSevenMinusFour`. -/
theorem card_edges_eq_singleTuranNumber_f43Minus_seven_iff {H : UniformHypergraph 3 (Fin 7)}
    (hfree : ¬ f43Minus.Embeds H) :
    #H.edges = singleTuranNumber f43Minus 7 ↔ H.IsIso completeSevenMinusFour := by
  rw [singleTuranNumber_f43Minus_seven]
  exact card_edges_eq_thirty_one_iff_isIso_completeSevenMinusFour (Fintype.card_fin 7) hfree

/-- Among orders `n ≤ 7`, `singleTuranNumber f43Minus n` differs from `balancedBipartiteCount n`
if and only if `n` is `5`, `6`, or `7`. -/
theorem singleTuranNumber_f43Minus_ne_balancedBipartiteCount_iff_of_le_seven {n : ℕ}
    (hn : n ≤ 7) :
    singleTuranNumber f43Minus n ≠ balancedBipartiteCount n ↔ n = 5 ∨ n = 6 ∨ n = 7 := by
  rcases (by omega : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [singleTuranNumber_f43Minus_of_le_six, singleTuranNumber_f43Minus_seven, Nat.choose]

end SmallOrderTuranNumbers

end TauCeti.UniformHypergraph
