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

public import Papers.arxiv_2601_18455.Gadget
public import Papers.arxiv_2601_18455.Invariants

import Mathlib.Tactic.FinCases

/-!
# Appendix A Table 1: All $48$ Extremal Berge-$K_4$-Saturated $3$-Graphs of Order $7$

This module formalizes the $48$ non-isomorphic extremal $3$-uniform Berge-$K_4$-saturated
hypergraphs on $7$ vertices with $7$ hyperedges from Appendix A, Table 1 of `arXiv:2601.18455v1`,
verifies Berge-$K_4$ saturation, hyperedge count $7$, pairwise non-isomorphism via
`isoFingerprint`, the exact pairs on which the gadget $\mathcal{T}$ can be added across all $48$
hypergraphs, and extracts the $9$ degree-$2$-twin-free extendable bases under standard Lean
axioms.

## Main declarations

- **Table definitions**: `Papers.arxiv_2601_18455.tableOrder7Triples`,
  `Papers.arxiv_2601_18455.tableOrder7List`, `Papers.arxiv_2601_18455.order7At`,
  `Papers.arxiv_2601_18455.tableOrder7List_length`.
- **Saturation, edge count & pairwise non-isomorphism**:
  `Papers.arxiv_2601_18455.tableOrder7List_saturated_and_card_edges`,
  `Papers.arxiv_2601_18455.tableOrder7List_pairwise_not_isIso`,
  `Papers.arxiv_2601_18455.order7At_not_isIso_of_ne`.
- **Exact `CanAddT` characterization**: `Papers.arxiv_2601_18455.order7ExtendableSpecs`,
  `Papers.arxiv_2601_18455.tableOrder7_canAddT_listed`,
  `Papers.arxiv_2601_18455.tableOrder7_canAddT_exact`,
  `Papers.arxiv_2601_18455.tableOrder7_not_canAddT_nonExtendable`.
- **Twin-free extendable family**: `Papers.arxiv_2601_18455.order7TwinFreeSpecs`,
  `Papers.arxiv_2601_18455.order7TwinFreeExtendable`,
  `Papers.arxiv_2601_18455.order7TwinFreeExtendable_length`,
  `Papers.arxiv_2601_18455.tableOrder7_extendable_twinFree_iff`,
  `Papers.arxiv_2601_18455.tableOrder7_twinFree_extendable`,
  `Papers.arxiv_2601_18455.order7TwinFreeExtendable_pairwise_not_isIso`.

## Source correspondence

- `saturation_numbers_for_Berge_K4-260126.tex`, Appendix A (`Sec:Appendix A`,
  `Table: Extremal hypergraphs`, lines 844–938: all $48$ order-$7$ entries).
-/

public section

namespace Papers.arxiv_2601_18455

open Finset TauCeti TauCeti.UniformHypergraph

/-! ### Triple lists and hypergraph definitions for Appendix A Table 1 (Order 7) -/

section TableOrder7Defs

/-- List of all `48` hyperedge triple lists for Order `7` in Appendix A, Table 1. -/
@[expose] def tableOrder7Triples : List (List (Fin 7 × Fin 7 × Fin 7)) :=
  [ [(0, 1, 2), (0, 1, 3), (0, 1, 4), (0, 1, 5), (0, 2, 6), (2, 3, 4), (3, 5, 6)],
    [(0, 1, 2), (0, 1, 3), (0, 1, 4), (0, 2, 3), (0, 5, 6), (2, 3, 4), (2, 5, 6)],
    [(0, 1, 2), (0, 1, 3), (0, 1, 4), (0, 2, 3), (0, 5, 6), (2, 3, 5), (2, 4, 6)],
    [(0, 1, 2), (0, 1, 3), (0, 1, 4), (0, 2, 3), (1, 5, 6), (2, 3, 4), (2, 5, 6)],
    [(0, 1, 2), (0, 1, 3), (0, 1, 4), (0, 2, 3), (1, 5, 6), (2, 3, 5), (2, 4, 6)],
    [(0, 1, 2), (0, 1, 3), (0, 1, 4), (0, 2, 5), (0, 2, 6), (1, 3, 5), (1, 4, 6)],
    [(0, 1, 2), (0, 1, 3), (0, 1, 4), (0, 2, 5), (0, 2, 6), (1, 3, 5), (4, 5, 6)],
    [(0, 1, 2), (0, 1, 3), (0, 1, 4), (0, 2, 5), (0, 2, 6), (1, 5, 6), (2, 3, 4)],
    [(0, 1, 2), (0, 1, 3), (0, 1, 4), (0, 2, 5), (0, 2, 6), (1, 5, 6), (3, 4, 5)],
    [(0, 1, 2), (0, 1, 3), (0, 1, 4), (0, 2, 5), (0, 3, 6), (1, 2, 6), (1, 4, 5)],
    [(0, 1, 2), (0, 1, 3), (0, 1, 4), (0, 2, 5), (0, 3, 6), (1, 4, 5), (2, 5, 6)],
    [(0, 1, 2), (0, 1, 3), (0, 1, 4), (0, 2, 5), (0, 3, 6), (2, 4, 5), (2, 4, 6)],
    [(0, 1, 2), (0, 1, 3), (0, 1, 4), (0, 2, 5), (0, 3, 6), (2, 4, 6), (3, 4, 5)],
    [(0, 1, 2), (0, 1, 3), (0, 1, 4), (0, 2, 5), (0, 5, 6), (1, 2, 6), (2, 3, 4)],
    [(0, 1, 2), (0, 1, 3), (0, 1, 4), (0, 2, 5), (0, 5, 6), (2, 3, 5), (2, 4, 6)],
    [(0, 1, 2), (0, 1, 3), (0, 1, 4), (0, 2, 5), (1, 2, 6), (2, 3, 4), (2, 5, 6)],
    [(0, 1, 2), (0, 1, 3), (0, 1, 4), (0, 2, 5), (1, 2, 6), (2, 3, 4), (3, 5, 6)],
    [(0, 1, 2), (0, 1, 3), (0, 1, 4), (0, 2, 5), (1, 5, 6), (2, 3, 4), (2, 5, 6)],
    [(0, 1, 2), (0, 1, 3), (0, 1, 4), (0, 2, 5), (2, 3, 4), (2, 3, 6), (3, 5, 6)],
    [(0, 1, 2), (0, 1, 3), (0, 1, 4), (0, 2, 5), (2, 3, 4), (2, 3, 6), (4, 5, 6)],
    [(0, 1, 2), (0, 1, 3), (0, 1, 4), (0, 2, 5), (2, 3, 4), (3, 4, 6), (3, 5, 6)],
    [(0, 1, 2), (0, 1, 3), (0, 1, 4), (0, 2, 5), (2, 3, 5), (2, 3, 6), (2, 4, 6)],
    [(0, 1, 2), (0, 1, 3), (0, 1, 4), (0, 2, 5), (2, 3, 5), (2, 3, 6), (3, 4, 6)],
    [(0, 1, 2), (0, 1, 3), (0, 1, 4), (0, 2, 5), (2, 3, 5), (2, 4, 6), (3, 5, 6)],
    [(0, 1, 2), (0, 1, 3), (0, 1, 4), (0, 2, 5), (2, 3, 6), (3, 4, 5), (3, 4, 6)],
    [(0, 1, 2), (0, 1, 3), (0, 1, 4), (0, 2, 5), (2, 3, 6), (3, 4, 5), (4, 5, 6)],
    [(0, 1, 2), (0, 1, 3), (0, 2, 3), (1, 2, 4), (1, 3, 4), (2, 5, 6), (3, 5, 6)],
    [(0, 1, 2), (0, 1, 3), (0, 2, 3), (1, 2, 4), (1, 3, 5), (2, 5, 6), (3, 4, 6)],
    [(0, 1, 2), (0, 1, 3), (0, 2, 4), (0, 3, 4), (0, 5, 6), (1, 2, 5), (1, 3, 6)],
    [(0, 1, 2), (0, 1, 3), (0, 2, 4), (0, 3, 4), (0, 5, 6), (1, 2, 5), (3, 4, 6)],
    [(0, 1, 2), (0, 1, 3), (0, 2, 4), (0, 3, 5), (0, 4, 6), (1, 3, 4), (1, 5, 6)],
    [(0, 1, 2), (0, 1, 3), (0, 2, 4), (0, 3, 5), (0, 4, 6), (1, 3, 4), (4, 5, 6)],
    [(0, 1, 2), (0, 1, 3), (0, 2, 4), (0, 3, 5), (0, 4, 6), (1, 3, 6), (4, 5, 6)],
    [(0, 1, 2), (0, 1, 3), (0, 2, 4), (0, 3, 5), (0, 4, 6), (1, 4, 6), (1, 5, 6)],
    [(0, 1, 2), (0, 1, 3), (0, 2, 4), (0, 3, 5), (0, 4, 6), (1, 5, 6), (3, 4, 5)],
    [(0, 1, 2), (0, 1, 3), (0, 2, 4), (0, 3, 5), (1, 2, 5), (1, 3, 6), (4, 5, 6)],
    [(0, 1, 2), (0, 1, 3), (0, 2, 4), (0, 3, 5), (1, 2, 6), (1, 4, 5), (4, 5, 6)],
    [(0, 1, 2), (0, 1, 3), (0, 2, 4), (0, 3, 5), (2, 3, 4), (2, 5, 6), (3, 4, 6)],
    [(0, 1, 2), (0, 1, 3), (0, 2, 4), (0, 5, 6), (1, 2, 5), (1, 4, 6), (3, 5, 6)],
    [(0, 1, 2), (0, 1, 3), (0, 2, 4), (0, 5, 6), (1, 2, 5), (3, 4, 5), (3, 4, 6)],
    [(0, 1, 2), (0, 1, 3), (0, 2, 4), (0, 5, 6), (1, 3, 4), (1, 5, 6), (2, 3, 4)],
    [(0, 1, 2), (0, 1, 3), (0, 2, 4), (0, 5, 6), (1, 3, 4), (2, 3, 4), (3, 5, 6)],
    [(0, 1, 2), (0, 1, 3), (0, 2, 4), (0, 5, 6), (1, 3, 4), (2, 3, 5), (2, 3, 6)],
    [(0, 1, 2), (0, 1, 3), (0, 2, 4), (0, 5, 6), (1, 3, 4), (2, 3, 5), (3, 5, 6)],
    [(0, 1, 2), (0, 1, 3), (0, 2, 4), (0, 5, 6), (1, 3, 4), (2, 4, 5), (3, 4, 6)],
    [(0, 1, 2), (0, 1, 3), (0, 2, 4), (0, 5, 6), (1, 3, 4), (2, 4, 5), (4, 5, 6)],
    [(0, 1, 2), (0, 1, 3), (0, 2, 4), (1, 3, 4), (2, 3, 5), (2, 3, 6), (4, 5, 6)],
    [(0, 1, 2), (0, 1, 3), (0, 2, 4), (1, 3, 5), (2, 3, 6), (2, 5, 6), (3, 4, 6)] ]

/-- Every triple in `tableOrder7Triples` has pairwise distinct coordinates. -/
lemma tableOrder7Triples_distinct :
    tableOrder7Triples.all (fun ts ↦ ts.all fun t ↦
      decide (t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2)) = true := by
  decide

/-- List of all `48` extremal Berge-$K_4$-saturated `3`-uniform hypergraphs of order `7` from
Appendix A, Table 1. -/
@[expose] def tableOrder7List : List (UniformHypergraph 3 (Fin 7)) :=
  tableOrder7Triples.attach.map fun ⟨ts, hts⟩ ↦
    mkHypergraphFromTriples ts (List.all_eq_true.mp tableOrder7Triples_distinct ts hts)

/-- Definitional unfolding of `tableOrder7List`. -/
lemma tableOrder7List_def :
    tableOrder7List = tableOrder7Triples.attach.map fun ⟨ts, hts⟩ ↦
      mkHypergraphFromTriples ts (List.all_eq_true.mp tableOrder7Triples_distinct ts hts) := rfl

/-- `tableOrder7List` has length `48`. -/
@[simp] theorem tableOrder7List_length : tableOrder7List.length = 48 := by
  decide

/-- Indexed accessor for the `i`-th hypergraph (`0 ≤ i < 48`) in `tableOrder7List`. -/
@[expose] def order7At (i : Fin 48) : UniformHypergraph 3 (Fin 7) :=
  tableOrder7List[i.1]'(i.2.trans_eq tableOrder7List_length.symm)

/-- Definitional unfolding of `order7At`. -/
lemma order7At_def (i : Fin 48) :
    order7At i = tableOrder7List[i.1]'(i.2.trans_eq tableOrder7List_length.symm) := rfl

/-- Every `order7At i` belongs to `tableOrder7List`. -/
lemma order7At_mem_tableOrder7List (i : Fin 48) : order7At i ∈ tableOrder7List :=
  List.getElem_mem _

end TableOrder7Defs

/-! ### Saturation, edge count, and pairwise non-isomorphism for Order 7 -/

section Order7SaturationAndNonIso

private lemma sat_slice_0_5 :
    (tableOrder7List.take 6).all decideBergeK4Saturated = true := by
  decide

private lemma sat_slice_6_11 :
    ((tableOrder7List.drop 6).take 6).all decideBergeK4Saturated = true := by
  decide

private lemma sat_slice_12_17 :
    ((tableOrder7List.drop 12).take 6).all decideBergeK4Saturated = true := by
  decide

private lemma sat_slice_18_23 :
    ((tableOrder7List.drop 18).take 6).all decideBergeK4Saturated = true := by
  decide

private lemma sat_slice_24_29 :
    ((tableOrder7List.drop 24).take 6).all decideBergeK4Saturated = true := by
  decide

private lemma sat_slice_30_35 :
    ((tableOrder7List.drop 30).take 6).all decideBergeK4Saturated = true := by
  decide

private lemma sat_slice_36_41 :
    ((tableOrder7List.drop 36).take 6).all decideBergeK4Saturated = true := by
  decide

private lemma sat_slice_42_47 :
    ((tableOrder7List.drop 42).take 6).all decideBergeK4Saturated = true := by
  decide

private lemma list_mem_take_drop {α : Type*} (l : List α) {off len k : ℕ}
    (hk : k < l.length) (hlo : off ≤ k) (hhi : k < off + len) :
    l[k]'hk ∈ (l.drop off).take len := by
  rw [List.mem_take_iff_getElem]
  refine ⟨k - off, by simp; omega, ?_⟩
  simp [List.getElem_drop, Nat.add_sub_cancel' hlo]

private lemma order7At_decideBergeK4Saturated (i : Fin 48) :
    decideBergeK4Saturated (order7At i) = true := by
  have hi : i.1 < tableOrder7List.length := i.2.trans_eq tableOrder7List_length.symm
  rw [order7At_def]
  rcases Nat.lt_or_ge i.1 24 with h24 | h24
  · rcases Nat.lt_or_ge i.1 12 with h12 | h12
    · rcases Nat.lt_or_ge i.1 6 with h6 | h6
      · exact List.all_eq_true.mp sat_slice_0_5 _ (by
          simpa using list_mem_take_drop tableOrder7List hi
            (Nat.zero_le i.1) (by omega : i.1 < 0 + 6))
      · exact List.all_eq_true.mp sat_slice_6_11 _
          (list_mem_take_drop tableOrder7List hi h6 h12)
    · rcases Nat.lt_or_ge i.1 18 with h18 | h18
      · exact List.all_eq_true.mp sat_slice_12_17 _
          (list_mem_take_drop tableOrder7List hi h12 h18)
      · exact List.all_eq_true.mp sat_slice_18_23 _
          (list_mem_take_drop tableOrder7List hi h18 h24)
  · rcases Nat.lt_or_ge i.1 36 with h36 | h36
    · rcases Nat.lt_or_ge i.1 30 with h30 | h30
      · exact List.all_eq_true.mp sat_slice_24_29 _
          (list_mem_take_drop tableOrder7List hi h24 h30)
      · exact List.all_eq_true.mp sat_slice_30_35 _
          (list_mem_take_drop tableOrder7List hi h30 h36)
    · rcases Nat.lt_or_ge i.1 42 with h42 | h42
      · exact List.all_eq_true.mp sat_slice_36_41 _
          (list_mem_take_drop tableOrder7List hi h36 h42)
      · exact List.all_eq_true.mp sat_slice_42_47 _
          (list_mem_take_drop tableOrder7List hi h42 i.2)

private def listNodupBool {α : Type*} [BEq α] : List α → Bool
  | [] => true
  | x :: xs => !(xs.any (x == ·)) && listNodupBool xs

private lemma listNodupBool_eq_true_imp_pairwise_ne {α : Type*} [BEq α] [LawfulBEq α] :
    ∀ l : List α, listNodupBool l = true → l.Pairwise (· ≠ ·)
  | [], _ => List.Pairwise.nil
  | x :: xs, h => by
    simp only [listNodupBool, Bool.and_eq_true, Bool.not_eq_true', List.any_eq_false,
      beq_iff_eq] at h
    exact List.pairwise_cons.mpr
      ⟨fun y hy hEq ↦ h.1 y hy hEq, listNodupBool_eq_true_imp_pairwise_ne xs h.2⟩

private lemma tableOrder7Triples_sorted_nodup :
    (tableOrder7Triples.all fun ts ↦
      listNodupBool ts && decide (ts.length = 7) &&
        ts.all fun t ↦ decide (t.1 < t.2.1 ∧ t.2.1 < t.2.2)) = true := by
  decide

private lemma triple_finset_eq_of_lt {n : ℕ} {a₁ b₁ c₁ a₂ b₂ c₂ : Fin n}
    (hab₁ : a₁ < b₁) (hbc₁ : b₁ < c₁) (hab₂ : a₂ < b₂) (hbc₂ : b₂ < c₂)
    (hEq : ({a₁, b₁, c₁} : Finset (Fin n)) = {a₂, b₂, c₂}) :
    (a₁, b₁, c₁) = (a₂, b₂, c₂) := by
  have ha₁ : a₁ ∈ ({a₂, b₂, c₂} : Finset (Fin n)) := hEq ▸ by simp
  have ha₂ : a₂ ∈ ({a₁, b₁, c₁} : Finset (Fin n)) := hEq.symm ▸ by simp
  have hc₁ : c₁ ∈ ({a₂, b₂, c₂} : Finset (Fin n)) := hEq ▸ by simp
  have hc₂ : c₂ ∈ ({a₁, b₁, c₁} : Finset (Fin n)) := hEq.symm ▸ by simp
  have hb₁ : b₁ ∈ ({a₂, b₂, c₂} : Finset (Fin n)) := hEq ▸ by simp
  simp only [mem_insert, mem_singleton] at ha₁ ha₂ hc₁ hc₂ hb₁
  have hA : a₁ = a₂ := le_antisymm
    (by rcases ha₂ with h | h | h <;> omega) (by rcases ha₁ with h | h | h <;> omega)
  have hC : c₁ = c₂ := le_antisymm
    (by rcases hc₁ with h | h | h <;> omega) (by rcases hc₂ with h | h | h <;> omega)
  have hB : b₁ = b₂ := by rcases hb₁ with h | h | h <;> omega
  simp [hA, hB, hC]

private lemma tableOrder7List_getElem_eq (k : ℕ) (hk : k < tableOrder7List.length)
    (hk' : k < tableOrder7Triples.length) :
    tableOrder7List[k]'hk = mkHypergraphFromTriples (tableOrder7Triples[k]'hk')
      (List.all_eq_true.mp tableOrder7Triples_distinct _ (List.getElem_mem hk')) := by
  simp [tableOrder7List_def]

/-- Every hypergraph in `tableOrder7List` is Berge-$K_4$-saturated and has `7` hyperedges. -/
theorem tableOrder7List_saturated_and_card_edges :
    ∀ H ∈ tableOrder7List, H.IsBergeSaturated bergeK4Graph ∧ #H.edges = 7 := by
  intro H hH
  obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hH
  have hk48 : k < 48 := hk.trans_eq tableOrder7List_length
  have hk' : k < tableOrder7Triples.length := hk48.trans_eq (by decide)
  refine ⟨decideBergeK4Saturated_eq_true_iff.mp (order7At_decideBergeK4Saturated ⟨k, hk48⟩), ?_⟩
  rw [tableOrder7List_getElem_eq k hk hk']
  have hts := List.all_eq_true.mp tableOrder7Triples_sorted_nodup _ (List.getElem_mem hk')
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hts
  have hts_nodup : (tableOrder7Triples[k]'hk').Nodup :=
    listNodupBool_eq_true_imp_pairwise_ne _ hts.1.1
  have hnodup : ((tableOrder7Triples[k]'hk').map
      fun t ↦ ({t.1, t.2.1, t.2.2} : Finset (Fin 7))).Nodup := by
    refine hts_nodup.map_on fun t₁ ht₁ t₂ ht₂ hEq ↦ ?_
    rcases hts.2 t₁ ht₁ with ⟨h₁₁, h₁₂⟩
    rcases hts.2 t₂ ht₂ with ⟨h₂₁, h₂₂⟩
    exact triple_finset_eq_of_lt h₁₁ h₁₂ h₂₁ h₂₂ hEq
  rw [card_edges_mkHypergraphFromTriples hnodup, hts.1.2]

private lemma tableOrder7List_isoFingerprint_nodup :
    (tableOrder7List.map isoFingerprint).Nodup := by
  have h : listNodupBool (tableOrder7List.map isoFingerprint) = true := by decide
  exact listNodupBool_eq_true_imp_pairwise_ne _ h

/-- All `48` hypergraphs in `tableOrder7List` are pairwise non-isomorphic. -/
theorem tableOrder7List_pairwise_not_isIso :
    tableOrder7List.Pairwise (fun H₁ H₂ ↦ ¬ H₁.IsIso H₂) :=
  (List.pairwise_map.mp tableOrder7List_isoFingerprint_nodup).imp fun h ↦
    not_isIso_of_isoFingerprint_ne h

/-- Distinct indices `i ≠ j` in `Fin 48` yield non-isomorphic Order-`7` hypergraphs. -/
theorem order7At_not_isIso_of_ne {i j : Fin 48} (hne : i ≠ j) :
    ¬ (order7At i).IsIso (order7At j) := by
  have hpw := List.pairwise_iff_getElem.mp tableOrder7List_pairwise_not_isIso
  have hi : i.1 < tableOrder7List.length := i.2.trans_eq tableOrder7List_length.symm
  have hj : j.1 < tableOrder7List.length := j.2.trans_eq tableOrder7List_length.symm
  rcases lt_or_gt_of_ne (Fin.val_injective.ne hne) with hlt | hlt
  · exact hpw i.1 j.1 hi hj hlt
  · exact fun hiso ↦ hpw j.1 i.1 hj hi hlt hiso.symm

end Order7SaturationAndNonIso

/-! ### Exact `CanAddT` characterization and degree-2-twin-free extendable bases -/

section Order7CanAddTAndTwinFree

/-- The `14` `(0-based index, u, v)` entries in Appendix A, Table 1 (Order `7`) where
$\mathcal{T}$ can be attached (`No. 2, 3, 4, 5, 18, 27, 28, 38, 41, 42, 43, 44, 45, 46`). -/
@[expose] def order7ExtendableSpecs : List (Fin 48 × Fin 7 × Fin 7) :=
  [ (1, 0, 2), (2, 0, 2), (3, 1, 2), (4, 1, 2), (17, 1, 2),
    (26, 2, 3), (27, 2, 3), (37, 2, 3), (40, 0, 1), (41, 0, 3),
    (42, 0, 3), (43, 0, 3), (44, 0, 4), (45, 0, 4) ]

private lemma order7ExtendableSpecs_all_canAddT :
    order7ExtendableSpecs.all (fun s ↦ decideCanAddT (order7At s.1) s.2.1 s.2.2) = true := by
  decide

/-- For every entry `(i, u, v)` in `order7ExtendableSpecs`, `CanAddT (order7At i) u v` holds. -/
theorem tableOrder7_canAddT_listed :
    ∀ s ∈ order7ExtendableSpecs, CanAddT (order7At s.1) s.2.1 s.2.2 := fun s hs ↦
  decideCanAddT_eq_true_iff.mp (List.all_eq_true.mp order7ExtendableSpecs_all_canAddT s hs)

private lemma three_le_degree_of_three_edges' {V : Type*} [DecidableEq V]
    {H : UniformHypergraph 3 V} {z : V} {e₁ e₂ e₃ : H.edges}
    (h₁₂ : e₁ ≠ e₂) (h₁₃ : e₁ ≠ e₃) (h₂₃ : e₂ ≠ e₃)
    (hz₁ : z ∈ e₁.1) (hz₂ : z ∈ e₂.1) (hz₃ : z ∈ e₃.1) : 3 ≤ H.degree z := by
  have hsub : ({e₁.1, e₂.1, e₃.1} : Finset (Finset V)) ⊆ H.incEdges z := fun e he ↦ by
    simp only [mem_insert, mem_singleton] at he
    rcases he with rfl | rfl | rfl <;> exact mem_incEdges_iff.mpr ⟨Subtype.property _, ‹_›⟩
  have hcard : #({e₁.1, e₂.1, e₃.1} : Finset (Finset V)) = 3 := by
    rw [card_insert_of_notMem (by simp [Subtype.val_injective.ne h₁₂,
      Subtype.val_injective.ne h₁₃]), card_pair (Subtype.val_injective.ne h₂₃)]
  rw [degree_def]; exact hcard.symm.trans_le (card_le_card hsub)

private lemma mem_inl_uv_of_deg_ge_three' {V : Type*} [DecidableEq V]
    {H : UniformHypergraph 3 V} {u v : V} (huv : u ≠ v) {j : Fin 2} {z : V ⊕ Fin 2}
    (hdeg : 3 ≤ (addT H u v huv).degree z) {e : Finset (V ⊕ Fin 2)}
    (he : e ∈ (addT H u v huv).edges) (hj : Sum.inr j ∈ e) (hz : z ∈ e) :
    z = Sum.inl u ∨ z = Sum.inl v := by
  rcases (mem_addT_edges_iff huv).mp he with ⟨_, _, rfl⟩ | hEq
  · simp at hj
  · have hno (k : Fin 2) : z ≠ Sum.inr k := by rintro rfl; rw [degree_addT_inr] at hdeg; omega
    rcases hEq with rfl | rfl <;> simp only [mem_insert, mem_singleton] at hz
    · exact Or.inl (hz.resolve_right fun h ↦ h.elim (hno 0) (hno 1))
    · exact Or.inr (hz.resolve_right fun h ↦ h.elim (hno 0) (hno 1))

private lemma not_isGoodPair_addT_inl_inr' {V : Type*} [DecidableEq V]
    {H : UniformHypergraph 3 V} {u v w : V} (huv : u ≠ v) (hw : w = u ∨ w = v) (j : Fin 2) :
    ¬ IsGoodPair (addT H u v huv) (Sum.inl w) (Sum.inr j) := fun hg ↦ by
  rcases isGoodPair_iff_explicit.mp hg with
    ⟨_, x, y, hxu, _, hyu, _, hxy, e₁₃, e₁₄, e₂₃, e₂₄, e₃₄,
      _, d₂, _, d₄, _, d₆, d₇, _, d₉, d₁₀, _, m₂, _, m₄, m₅, m₆, m₇, m₈, m₉, m₁₀⟩
  have hx_uv := mem_inl_uv_of_deg_ge_three' huv
    (three_le_degree_of_three_edges' d₂ d₄ d₉ m₂ m₆ m₉) e₂₃.2 m₅ m₆
  have hy_uv := mem_inl_uv_of_deg_ge_three' huv
    (three_le_degree_of_three_edges' d₆ d₇ d₁₀ m₄ m₈ m₁₀) e₂₄.2 m₇ m₈
  rcases hw with rfl | rfl
  · exact hxy ((hx_uv.resolve_left hxu).trans (hy_uv.resolve_left hyu).symm)
  · exact hxy ((hx_uv.resolve_right hxu).trans (hy_uv.resolve_right hyu).symm)

private lemma not_isGoodPair_addT_inr_inr' {V : Type*} [DecidableEq V]
    {H : UniformHypergraph 3 V} {u v : V} (huv : u ≠ v) :
    ¬ IsGoodPair (addT H u v huv) (Sum.inr 0) (Sum.inr 1) := fun hg ↦ by
  rcases isGoodPair_iff_explicit.mp hg with
    ⟨_, _, _, _, _, _, _, _, e₁₃, e₁₄, e₂₃, _, _,
      d₁, d₂, _, _, d₅, _, _, _, _, _, m₁, _, m₃, _, m₅, _, _, _, _, _⟩
  have htwo {e : Finset (V ⊕ Fin 2)} (he : e ∈ (addT H u v huv).edges)
      (hj : ∃ j : Fin 2, Sum.inr j ∈ e) :
      e = {Sum.inl u, Sum.inr 0, Sum.inr 1} ∨ e = {Sum.inl v, Sum.inr 0, Sum.inr 1} := by
    rcases hj with ⟨j, hj⟩; rcases (mem_addT_edges_iff huv).mp he with ⟨_, _, rfl⟩ | hEq
    · simp at hj
    · exact hEq
  rcases htwo e₁₃.2 ⟨0, m₁⟩ with h1 | h1 <;>
    rcases htwo e₁₄.2 ⟨0, m₃⟩ with h2 | h2 <;>
    rcases htwo e₂₃.2 ⟨1, m₅⟩ with h3 | h3
  · exact d₁ (Subtype.ext (h1.trans h2.symm))
  · exact d₁ (Subtype.ext (h1.trans h2.symm))
  · exact d₂ (Subtype.ext (h1.trans h3.symm))
  · exact d₅ (Subtype.ext (h2.trans h3.symm))
  · exact d₅ (Subtype.ext (h2.trans h3.symm))
  · exact d₂ (Subtype.ext (h1.trans h3.symm))
  · exact d₁ (Subtype.ext (h1.trans h2.symm))
  · exact d₁ (Subtype.ext (h1.trans h2.symm))

private lemma not_isGoodPair_addT_inl_pair {V : Type*} [DecidableEq V]
    {H : UniformHypergraph 3 V} {u v w : V} (huv : u ≠ v) (hwu : w ≠ u) (hwv : w ≠ v)
    (j : Fin 2)
    (hnot : ¬ ∃ euv euw evw : H.edges, euv ≠ euw ∧ euv ≠ evw ∧ euw ≠ evw ∧
      u ∈ euv.1 ∧ v ∈ euv.1 ∧ u ∈ euw.1 ∧ w ∈ euw.1 ∧ v ∈ evw.1 ∧ w ∈ evw.1) :
    ¬ IsGoodPair (addT H u v huv) (Sum.inl w) (Sum.inr j) := by
  intro hg
  rcases isGoodPair_iff_explicit.mp hg with
    ⟨_, x, y, hxu, hx0, hyu, hy0, hxy, e₁₃, e₁₄, e₂₃, e₂₄, e₃₄,
      d₁, _, _, d₄, _, _, d₇, d₈, d₉, d₁₀, m₁, m₂, m₃, m₄, m₅, m₆, m₇, m₈, m₉, m₁₀⟩
  have htwo {e : Finset (V ⊕ Fin 2)} (he : e ∈ (addT H u v huv).edges)
      (hj : Sum.inr j ∈ e) :
      e = {Sum.inl u, Sum.inr 0, Sum.inr 1} ∨ e = {Sum.inl v, Sum.inr 0, Sum.inr 1} := by
    rcases (mem_addT_edges_iff huv).mp he with ⟨_, _, rfl⟩ | hEq
    · simp at hj
    · exact hEq
  have hnot1 : x ≠ Sum.inr (1 - j) ∧ y ≠ Sum.inr (1 - j) := by
    have hno_other (z : V ⊕ Fin 2) (hze : z = Sum.inr (1 - j))
        (he₁ : e₂₃.1 = {Sum.inl u, Sum.inr 0, Sum.inr 1} ∨
               e₂₃.1 = {Sum.inl v, Sum.inr 0, Sum.inr 1})
        (he₂ : e₂₄.1 = {Sum.inl u, Sum.inr 0, Sum.inr 1} ∨
               e₂₄.1 = {Sum.inl v, Sum.inr 0, Sum.inr 1})
        (hz34 : z ∈ e₃₄.1) : False := by
      have hj34 : Sum.inr j ∈ e₃₄.1 := by
        rw [hze] at hz34
        rcases (mem_addT_edges_iff huv).mp e₃₄.2 with ⟨_, _, hEq⟩ | hEq | hEq
        · rw [← hEq] at hz34; simp at hz34
        · rw [hEq]; fin_cases j <;> simp
        · rw [hEq]; fin_cases j <;> simp
      rcases he₁ with h1 | h1 <;> rcases he₂ with h2 | h2
      · exact d₈ (Subtype.ext (h1.trans h2.symm))
      · rcases htwo e₃₄.2 hj34 with h3 | h3
        · exact d₉ (Subtype.ext (h1.trans h3.symm))
        · exact d₁₀ (Subtype.ext (h2.trans h3.symm))
      · rcases htwo e₃₄.2 hj34 with h3 | h3
        · exact d₁₀ (Subtype.ext (h2.trans h3.symm))
        · exact d₉ (Subtype.ext (h1.trans h3.symm))
      · exact d₈ (Subtype.ext (h1.trans h2.symm))
    exact ⟨fun hx ↦ hno_other x hx (htwo e₂₃.2 m₅) (htwo e₂₄.2 m₇) m₉,
      fun hy ↦ hno_other y hy (htwo e₂₃.2 m₅) (htwo e₂₄.2 m₇) m₁₀⟩
  have hxy_uv : (x = Sum.inl u ∧ y = Sum.inl v) ∨ (x = Sum.inl v ∧ y = Sum.inl u) := by
    have hz_uv {z : V ⊕ Fin 2} (hz1 : z ≠ Sum.inr (1 - j)) (hz0 : z ≠ Sum.inr j)
        (he : ∃ e ∈ (addT H u v huv).edges, Sum.inr j ∈ e ∧ z ∈ e) :
        z = Sum.inl u ∨ z = Sum.inl v := by
      rcases he with ⟨e, he, hj, hz⟩
      rcases htwo he hj with rfl | rfl <;> fin_cases j <;>
        simp only [mem_insert, mem_singleton] at hz
      · rcases hz with rfl | rfl | rfl
        · exact Or.inl rfl
        · exact absurd rfl hz0
        · exact absurd rfl hz1
      · rcases hz with rfl | rfl | rfl
        · exact Or.inl rfl
        · exact absurd rfl hz1
        · exact absurd rfl hz0
      · rcases hz with rfl | rfl | rfl
        · exact Or.inr rfl
        · exact absurd rfl hz0
        · exact absurd rfl hz1
      · rcases hz with rfl | rfl | rfl
        · exact Or.inr rfl
        · exact absurd rfl hz1
        · exact absurd rfl hz0
    rcases hz_uv hnot1.1 hx0 ⟨e₂₃.1, e₂₃.2, m₅, m₆⟩ with rfl | rfl <;>
      rcases hz_uv hnot1.2 hy0 ⟨e₂₄.1, e₂₄.2, m₇, m₈⟩ with rfl | rfl
    · exact absurd rfl hxy
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl⟩
    · exact absurd rfl hxy
  have hpre {e : Finset (V ⊕ Fin 2)} (he : e ∈ (addT H u v huv).edges)
      {a b : V} (ha : Sum.inl a ∈ e) (hb : Sum.inl b ∈ e) (hab : a ≠ b) :
      ∃ e₀ : H.edges, e₀.1.map Function.Embedding.inl = e ∧ a ∈ e₀.1 ∧ b ∈ e₀.1 := by
    rcases (mem_addT_edges_iff huv).mp he with ⟨e₀, he₀, rfl⟩ | rfl | rfl
    · exact ⟨⟨e₀, he₀⟩, rfl, by simpa using ha, by simpa using hb⟩
    · simp only [mem_insert, mem_singleton, Sum.inl.injEq, reduceCtorEq, or_false] at ha hb
      exact absurd (ha.trans hb.symm) hab
    · simp only [mem_insert, mem_singleton, Sum.inl.injEq, reduceCtorEq, or_false] at ha hb
      exact absurd (ha.trans hb.symm) hab
  rcases hxy_uv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · obtain ⟨euv, heuv, hu1, hv1⟩ := hpre e₃₄.2 m₉ m₁₀ huv
    obtain ⟨euw, heuw, hw2, hu2⟩ := hpre e₁₃.2 m₁ m₂ hwu
    obtain ⟨evw, hevw, hw3, hv3⟩ := hpre e₁₄.2 m₃ m₄ hwv
    refine hnot ⟨euv, euw, evw, ?_, ?_, ?_, hu1, hv1, hu2, hw2, hv3, hw3⟩
    · intro hEq; apply d₄; apply Subtype.ext; rw [← heuw, ← heuv, congrArg Subtype.val hEq]
    · intro hEq; apply d₇; apply Subtype.ext; rw [← hevw, ← heuv, congrArg Subtype.val hEq]
    · intro hEq; apply d₁; apply Subtype.ext; rw [← heuw, ← hevw, congrArg Subtype.val hEq]
  · obtain ⟨euv, heuv, hv1, hu1⟩ := hpre e₃₄.2 m₉ m₁₀ huv.symm
    obtain ⟨evw, hevw, hw2, hv2⟩ := hpre e₁₃.2 m₁ m₂ hwv
    obtain ⟨euw, heuw, hw3, hu3⟩ := hpre e₁₄.2 m₃ m₄ hwu
    refine hnot ⟨euv, euw, evw, ?_, ?_, ?_, hu1, hv1, hu3, hw3, hv2, hw2⟩
    · intro hEq; apply d₇; apply Subtype.ext; rw [← heuw, ← heuv, congrArg Subtype.val hEq]
    · intro hEq; apply d₄; apply Subtype.ext; rw [← hevw, ← heuv, congrArg Subtype.val hEq]
    · intro hEq; apply d₁; apply Subtype.ext; rw [← hevw, ← heuw, congrArg Subtype.val hEq]

/-- Adding a copy of $\mathcal{T}$ on `(u, v)` cannot create a good pair `(inl a, inl b)` unless
`(a, b)` was already a good pair in `H`. -/
private lemma not_isGoodPair_addT_inl_inl_of_not {V : Type*} [DecidableEq V]
    {H : UniformHypergraph 3 V} {u v a b : V} (huv : u ≠ v) (hbad : ¬ IsGoodPair H a b) :
    ¬ IsGoodPair (addT H u v huv) (Sum.inl a) (Sum.inl b) := fun hg ↦ by
  rcases isGoodPair_iff_explicit.mp hg with
    ⟨hab, x, y, hxa, hxb, hya, hyb, hxy, e₁₃, e₁₄, e₂₃, e₂₄, e₃₄,
      d₁, d₂, d₃, d₄, d₅, d₆, d₇, d₈, d₉, d₁₀, m₁, m₂, m₃, m₄, m₅, m₆, m₇, m₈, m₉, m₁₀⟩
  have hno_inr (z : V ⊕ Fin 2) (h3 : 3 ≤ (addT H u v huv).degree z) : ∃ w : V, z = Sum.inl w := by
    rcases z with w | j
    · exact ⟨w, rfl⟩
    · rw [degree_addT_inr] at h3; omega
  obtain ⟨wx, rfl⟩ := hno_inr x (three_le_degree_of_three_edges' d₂ d₄ d₉ m₂ m₆ m₉)
  obtain ⟨wy, rfl⟩ := hno_inr y (three_le_degree_of_three_edges' d₆ d₇ d₁₀ m₄ m₈ m₁₀)
  have hpre {e : Finset (V ⊕ Fin 2)} (he : e ∈ (addT H u v huv).edges)
      {p q : V} (hp : Sum.inl p ∈ e) (hq : Sum.inl q ∈ e) (hpq : p ≠ q) :
      ∃ e₀ : H.edges, e₀.1.map Function.Embedding.inl = e ∧ p ∈ e₀.1 ∧ q ∈ e₀.1 := by
    rcases (mem_addT_edges_iff huv).mp he with ⟨e₀, he₀, rfl⟩ | rfl | rfl
    · exact ⟨⟨e₀, he₀⟩, rfl, by simpa using hp, by simpa using hq⟩
    · simp only [mem_insert, mem_singleton, Sum.inl.injEq, reduceCtorEq, or_false] at hp hq
      exact absurd (hp.trans hq.symm) hpq
    · simp only [mem_insert, mem_singleton, Sum.inl.injEq, reduceCtorEq, or_false] at hp hq
      exact absurd (hp.trans hq.symm) hpq
  have hab' : a ≠ b := fun h ↦ hab (congrArg Sum.inl h)
  have hxa' : wx ≠ a := fun h ↦ hxa (congrArg Sum.inl h)
  have hxb' : wx ≠ b := fun h ↦ hxb (congrArg Sum.inl h)
  have hya' : wy ≠ a := fun h ↦ hya (congrArg Sum.inl h)
  have hyb' : wy ≠ b := fun h ↦ hyb (congrArg Sum.inl h)
  have hxy' : wx ≠ wy := fun h ↦ hxy (congrArg Sum.inl h)
  obtain ⟨f₁₃, hf₁₃, ma1, mx1⟩ := hpre e₁₃.2 m₁ m₂ hxa'.symm
  obtain ⟨f₁₄, hf₁₄, ma2, my2⟩ := hpre e₁₄.2 m₃ m₄ hya'.symm
  obtain ⟨f₂₃, hf₂₃, mb3, mx3⟩ := hpre e₂₃.2 m₅ m₆ hxb'.symm
  obtain ⟨f₂₄, hf₂₄, mb4, my4⟩ := hpre e₂₄.2 m₇ m₈ hyb'.symm
  obtain ⟨f₃₄, hf₃₄, mx5, my5⟩ := hpre e₃₄.2 m₉ m₁₀ hxy'
  have hne {g₁ g₂ : H.edges} {f₁ f₂ : (addT H u v huv).edges} (hf : f₁ ≠ f₂)
      (h1 : g₁.1.map Function.Embedding.inl = f₁.1)
      (h2 : g₂.1.map Function.Embedding.inl = f₂.1) : g₁ ≠ g₂ := fun hEq ↦
    hf (Subtype.ext (h1.symm.trans
      ((congrArg (Finset.map Function.Embedding.inl ∘ Subtype.val) hEq).trans h2)))
  exact hbad (isGoodPair_iff_explicit.mpr
    ⟨hab', wx, wy, hxa', hxb', hya', hyb', hxy', f₁₃, f₁₄, f₂₃, f₂₄, f₃₄,
      hne d₁ hf₁₃ hf₁₄, hne d₂ hf₁₃ hf₂₃, hne d₃ hf₁₃ hf₂₄, hne d₄ hf₁₃ hf₃₄,
      hne d₅ hf₁₄ hf₂₃, hne d₆ hf₁₄ hf₂₄, hne d₇ hf₁₄ hf₃₄, hne d₈ hf₂₃ hf₂₄,
      hne d₉ hf₂₃ hf₃₄, hne d₁₀ hf₂₄ hf₃₄, ma1, mx1, ma2, my2, mb3, mx3, mb4, my4, mx5, my5⟩)

/-- Necessary condition for `CanAddT H u v` on any `3`-graph `H`: `(u, v)` is a good pair in
`H` and every `w ∉ ({u, v} : Finset V)` admits three pairwise distinct hyperedges covering
`{u, v}`, `{u, w}`, and `{v, w}`. -/
private lemma canAddT_imp_isGoodPair_and_triangle {V : Type*} [DecidableEq V]
    {H : UniformHypergraph 3 V} {u v : V} (h : CanAddT H u v) :
    IsGoodPair H u v ∧
      ∀ w : V, w ≠ u → w ≠ v →
        ∃ euv euw evw : H.edges, euv ≠ euw ∧ euv ≠ evw ∧ euw ≠ evw ∧
          u ∈ euv.1 ∧ v ∈ euv.1 ∧ u ∈ euw.1 ∧ w ∈ euw.1 ∧ v ∈ evw.1 ∧ w ∈ evw.1 := by
  rcases canAddT_iff.mp h with ⟨huv, hsat⟩
  constructor
  · by_contra hbad
    have hnot : ({Sum.inl u, Sum.inl v, Sum.inr 0} : Finset (V ⊕ Fin 2)) ∉
        (addT H u v huv).edges := by
      rw [mem_addT_edges_iff]; rintro (⟨_, _, hEq⟩ | hEq | hEq)
      · have hm : (Sum.inr 0 : V ⊕ Fin 2) ∈
            ({Sum.inl u, Sum.inl v, Sum.inr 0} : Finset (V ⊕ Fin 2)) := by simp
        rw [← hEq] at hm; simp at hm
      · have hm : (Sum.inr 1 : V ⊕ Fin 2) ∈
            ({Sum.inl u, Sum.inl v, Sum.inr 0} : Finset (V ⊕ Fin 2)) := hEq ▸ by simp
        simp at hm
      · have hm : (Sum.inr 1 : V ⊕ Fin 2) ∈
            ({Sum.inl u, Sum.inl v, Sum.inr 0} : Finset (V ⊕ Fin 2)) := hEq ▸ by simp
        simp at hm
    rcases exists_isGoodPair_of_notMem_saturated hsat (Sum.inl_injective.ne huv)
        Sum.inl_ne_inr Sum.inl_ne_inr hnot with hg | hg | hg
    · exact not_isGoodPair_addT_inl_inl_of_not huv hbad hg
    · exact not_isGoodPair_addT_inl_inr' huv (Or.inr rfl) 0 hg
    · exact not_isGoodPair_addT_inl_inr' huv (Or.inl rfl) 0 hg
  · intro w hwu hwv
    by_contra hnot_tri
    have hnot : ({Sum.inl w, Sum.inr 0, Sum.inr 1} : Finset (V ⊕ Fin 2)) ∉
        (addT H u v huv).edges := by
      rw [mem_addT_edges_iff]; rintro (⟨_, _, hEq⟩ | hEq | hEq)
      · have hm : (Sum.inr 0 : V ⊕ Fin 2) ∈
            ({Sum.inl w, Sum.inr 0, Sum.inr 1} : Finset (V ⊕ Fin 2)) := by simp
        rw [← hEq] at hm; simp at hm
      · have hm : (Sum.inl w : V ⊕ Fin 2) ∈
            ({Sum.inl u, Sum.inr 0, Sum.inr 1} : Finset (V ⊕ Fin 2)) := hEq ▸ by simp
        simp [hwu] at hm
      · have hm : (Sum.inl w : V ⊕ Fin 2) ∈
            ({Sum.inl v, Sum.inr 0, Sum.inr 1} : Finset (V ⊕ Fin 2)) := hEq ▸ by simp
        simp [hwv] at hm
    rcases exists_isGoodPair_of_notMem_saturated hsat
        Sum.inl_ne_inr (Sum.inr_injective.ne (by decide)) Sum.inl_ne_inr hnot with hg | hg | hg
    · exact not_isGoodPair_addT_inl_pair huv hwu hwv 0 hnot_tri hg
    · exact not_isGoodPair_addT_inr_inr' huv hg
    · exact not_isGoodPair_addT_inl_pair huv hwu hwv 1 hnot_tri hg

private def decideCanAddTNecessary {n : ℕ} (H : UniformHypergraph 3 (Fin n)) (u v : Fin n) :
    Bool :=
  decideGoodPair H u v &&
    (List.finRange n).all fun w ↦
      decide (w = u ∨ w = v) ||
        hasPairMatching [(u, v), (u, w), (v, w)] (edgeList H)

private lemma decideCanAddTNecessary_of_canAddT {n : ℕ} {H : UniformHypergraph 3 (Fin n)}
    {u v : Fin n} (h : CanAddT H u v) : decideCanAddTNecessary H u v = true := by
  rcases canAddT_imp_isGoodPair_and_triangle h with ⟨hgood, htri⟩
  rw [decideCanAddTNecessary, Bool.and_eq_true, decideGoodPair_eq_true_iff, List.all_eq_true]
  refine ⟨hgood, fun w _ ↦ ?_⟩
  simp only [Bool.or_eq_true, decide_eq_true_eq]
  by_cases hwu : w = u
  · exact Or.inl (Or.inl hwu)
  · by_cases hwv : w = v
    · exact Or.inl (Or.inr hwv)
    · right
      rcases htri w hwu hwv with ⟨euv, euw, evw, h12, h13, h23, hu1, hv1, hu2, hw2, hv3, hw3⟩
      refine (hasPairMatching_eq_true_iff (edgeList_nodup H)).mpr ⟨![euv.1, euw.1, evw.1], ?_, ?_⟩
      · intro a b hEq
        fin_cases a <;> fin_cases b <;> dsimp at hEq
        · rfl
        · exact absurd (Subtype.ext hEq) h12
        · exact absurd (Subtype.ext hEq) h13
        · exact absurd (Subtype.ext hEq.symm) h12
        · rfl
        · exact absurd (Subtype.ext hEq) h23
        · exact absurd (Subtype.ext hEq.symm) h13
        · exact absurd (Subtype.ext hEq.symm) h23
        · rfl
      · intro i
        fin_cases i
        · exact ⟨mem_edgeList_iff.mpr euv.2, hu1, hv1⟩
        · exact ⟨mem_edgeList_iff.mpr euw.2, hu2, hw2⟩
        · exact ⟨mem_edgeList_iff.mpr evw.2, hv3, hw3⟩

private lemma all_order7_necessary_matches :
    (List.finRange 48).all (fun i ↦
      (List.finRange 7).all fun u ↦
        (List.finRange 7).all fun v ↦
          decide (decideCanAddTNecessary (order7At i) u v = true →
            ∃ s ∈ order7ExtendableSpecs, s.1 = i ∧ s(u, v) = s(s.2.1, s.2.2))) = true := by
  decide

/-- For every Order-`7` hypergraph `order7At i` in Table 1 and every vertex pair `(u, v)`,
`CanAddT (order7At i) u v` holds iff `(i, u', v') ∈ order7ExtendableSpecs` with
`s(u, v) = s(u', v')`. -/
theorem tableOrder7_canAddT_exact (i : Fin 48) (u v : Fin 7) :
    CanAddT (order7At i) u v ↔
      ∃ s ∈ order7ExtendableSpecs, s.1 = i ∧ s(u, v) = s(s.2.1, s.2.2) := by
  constructor
  · intro h
    have hnec := decideCanAddTNecessary_of_canAddT h
    have hall := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp
      (List.all_eq_true.mp all_order7_necessary_matches i (List.mem_finRange i))
      u (List.mem_finRange u)) v (List.mem_finRange v))
    exact hall hnec
  · rintro ⟨s, hs, rfl, hsym⟩
    have hcan := tableOrder7_canAddT_listed s hs
    rcases Sym2.eq_iff.mp hsym with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hcan
    · exact hcan.symm

/-- On each of the `34` `"No"` rows of Appendix A, Table 1 (Order `7`), `CanAddT` fails for
every vertex pair `(u, v)`. -/
theorem tableOrder7_not_canAddT_nonExtendable {i : Fin 48}
    (hno : ∀ s ∈ order7ExtendableSpecs, s.1 ≠ i) (u v : Fin 7) :
    ¬ CanAddT (order7At i) u v := fun h ↦ by
  rcases (tableOrder7_canAddT_exact i u v).mp h with ⟨s, hs, rfl, _⟩
  exact hno s hs rfl

/-- The `9` `(0-based index, u, v)` entries of Order `7` that admit $\mathcal{T}$ attachment and
have no degree-`2` twins (`No. 3, 5, 18, 28, 38, 43, 44, 45, 46`). -/
@[expose] def order7TwinFreeSpecs : List (Fin 48 × Fin 7 × Fin 7) :=
  [ (2, 0, 2), (4, 1, 2), (17, 1, 2), (27, 2, 3), (37, 2, 3),
    (42, 0, 3), (43, 0, 3), (44, 0, 4), (45, 0, 4) ]

/-- The `9` degree-`2`-twin-free extendable Order-`7` hypergraphs together with their attachment
pairs `(H, u, v)`. -/
@[expose] def order7TwinFreeExtendable : List (UniformHypergraph 3 (Fin 7) × Fin 7 × Fin 7) :=
  order7TwinFreeSpecs.map fun s ↦ (order7At s.1, s.2.1, s.2.2)

/-- `order7TwinFreeExtendable` has length `9`. -/
@[simp] theorem order7TwinFreeExtendable_length : order7TwinFreeExtendable.length = 9 := by
  decide

private lemma degree_eq_length_filter_edgeList {n : ℕ} (H : UniformHypergraph 3 (Fin n))
    (v : Fin n) : H.degree v = ((edgeList H).filter (v ∈ ·)).length := by
  have hset : ((edgeList H).filter (v ∈ ·)).toFinset = H.incEdges v := by
    ext e; simp [mem_incEdges_iff]
  rw [degree_def, ← hset, List.toFinset_card_of_nodup ((edgeList_nodup H).filter _)]

private lemma order7TwinFreeSpecs_check :
    order7TwinFreeSpecs.all (fun s ↦
      (s ∈ order7ExtendableSpecs) &&
        !(decideHasDegTwoTwin (order7At s.1)) &&
        decide (2 ≤ ((edgeList (order7At s.1)).filter (s.2.1 ∈ ·)).length) &&
        decide (2 ≤ ((edgeList (order7At s.1)).filter (s.2.2 ∈ ·)).length)) = true := by
  decide

private lemma order7ExtendableSpecs_twinFree_check :
    order7ExtendableSpecs.all (fun s ↦
      decide (!(decideHasDegTwoTwin (order7At s.1)) ↔ s ∈ order7TwinFreeSpecs)) = true := by
  decide

/-- Among the `14` extendable Order-`7` entries in `order7ExtendableSpecs`, exactly the `9`
entries in `order7TwinFreeSpecs` have no degree-`2` twin vertices. -/
theorem tableOrder7_extendable_twinFree_iff :
    ∀ s ∈ order7ExtendableSpecs, ¬ HasDegTwoTwin (order7At s.1) ↔ s ∈ order7TwinFreeSpecs := by
  intro s hs
  have hchk := of_decide_eq_true (List.all_eq_true.mp order7ExtendableSpecs_twinFree_check s hs)
  rw [← decideHasDegTwoTwin_eq_false_iff]
  simpa [Bool.not_eq_true'] using hchk

/-- Every `(H, u, v)` in `order7TwinFreeExtendable` belongs to `tableOrder7List`, is
Berge-$K_4$-saturated with `7` edges, satisfies `CanAddT H u v`, has no degree-`2` twin vertices,
and has `2 ≤ H.degree u` and `2 ≤ H.degree v`. -/
theorem tableOrder7_twinFree_extendable :
    ∀ entry ∈ order7TwinFreeExtendable,
      entry.1 ∈ tableOrder7List ∧ entry.1.IsBergeSaturated bergeK4Graph ∧
        #entry.1.edges = 7 ∧ CanAddT entry.1 entry.2.1 entry.2.2 ∧
        ¬ HasDegTwoTwin entry.1 ∧ 2 ≤ entry.1.degree entry.2.1 ∧
        2 ≤ entry.1.degree entry.2.2 := by
  rintro ⟨H, u, v⟩ hmem
  rw [order7TwinFreeExtendable, List.mem_map] at hmem
  rcases hmem with ⟨s, hs, hEq⟩
  have hs_chk := List.all_eq_true.mp order7TwinFreeSpecs_check s hs
  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hs_chk
  rcases hs_chk with ⟨⟨⟨hs_ext, htwin⟩, hdu⟩, hdv⟩
  cases hEq
  have hmem7 : order7At s.1 ∈ tableOrder7List := order7At_mem_tableOrder7List s.1
  obtain ⟨hsat, hcard⟩ := tableOrder7List_saturated_and_card_edges _ hmem7
  refine ⟨hmem7, hsat, hcard, tableOrder7_canAddT_listed s hs_ext,
    decideHasDegTwoTwin_eq_false_iff.mp htwin, ?_, ?_⟩
  · simpa [degree_eq_length_filter_edgeList] using hdu
  · simpa [degree_eq_length_filter_edgeList] using hdv

/-- The underlying hypergraphs of the `9` entries in `order7TwinFreeExtendable` are pairwise
non-isomorphic. -/
theorem order7TwinFreeExtendable_pairwise_not_isIso :
    (order7TwinFreeExtendable.map Prod.fst).Pairwise (fun H₁ H₂ ↦ ¬ H₁.IsIso H₂) := by
  have hpw : (order7TwinFreeSpecs.map Prod.fst).Pairwise (· ≠ ·) :=
    listNodupBool_eq_true_imp_pairwise_ne _ (by decide)
  rw [order7TwinFreeExtendable, List.map_map, List.pairwise_map]
  exact (List.pairwise_map.mp hpw).imp fun h ↦ order7At_not_isIso_of_ne h

end Order7CanAddTAndTwinFree

end Papers.arxiv_2601_18455
