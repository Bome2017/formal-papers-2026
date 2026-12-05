/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhiwei Guo, Nanxi Pan, Li Li, Yangyang
   Chen, "Signless Laplacian spectral conditions for rainbow matchings in a collection of
   bipartite graphs", arXiv:2608.26712, https://arxiv.org/abs/2608.26712. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_26712.Defs
public import Papers.arxiv_2608_26712.GraphHrDegrees

/-!
# Cell-Row Sums of $Q(H_r)$ (`arXiv:2608.26712`)

This module proves the cell-row sum identities `equitable_row_inl` and `equitable_row_inr`
for `Q(H_r)` with respect to `partitionHr` (`Main.tex:299-309`) under standard Lean axioms.
-/

namespace Papers.arxiv_2608_26712

open SimpleGraph
open scoped Papers.arxiv_2608_26712

public section

private theorem sum_signlessLap_diag_block {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (i : V) (s : Finset V) (hi : i ∈ s)
    (hnon : ∀ j ∈ s, ¬ G.Adj i j) :
    ∑ j ∈ s, G.signlessLapMatrix ℝ i j = (G.degree i : ℝ) := by
  rw [Finset.sum_eq_single i]
  · exact SimpleGraph.signlessLapMatrix_apply_eq G ℝ i
  · intro j hj hne
    rw [SimpleGraph.signlessLapMatrix_apply_ne G ℝ hne.symm]
    exact ite_eq_right_iff.mpr fun h ↦ (hnon j hj h).elim
  · intro hnot; exact (hnot hi).elim

private theorem sum_signlessLap_zero_block {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (i : V) (s : Finset V)
    (hnon : ∀ j ∈ s, i ≠ j ∧ ¬ G.Adj i j) :
    ∑ j ∈ s, G.signlessLapMatrix ℝ i j = 0 := by
  refine Finset.sum_eq_zero fun j hj ↦ ?_
  rw [SimpleGraph.signlessLapMatrix_apply_ne G ℝ (hnon j hj).1]
  exact ite_eq_right_iff.mpr fun h ↦ ((hnon j hj).2 h).elim

private theorem sum_signlessLap_all_adj {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (i : V) (s : Finset V)
    (hadj : ∀ j ∈ s, i ≠ j ∧ G.Adj i j) :
    ∑ j ∈ s, G.signlessLapMatrix ℝ i j = (s.card : ℝ) := by
  have hterm : ∀ j ∈ s, G.signlessLapMatrix ℝ i j = 1 := fun j hj ↦ by
    rw [SimpleGraph.signlessLapMatrix_apply_ne G ℝ (hadj j hj).1]
    exact ite_eq_left_iff.mpr fun h ↦ (h (hadj j hj).2).elim
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, mul_one]

private theorem fin_four_cases (c : Fin 4) : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 := by
  rcases c with ⟨c, hc⟩
  have : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 := by omega
  rcases this with rfl | rfl | rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr (Or.inl rfl))
  · exact Or.inr (Or.inr (Or.inr rfl))

theorem equitable_row_inl {k a b r : ℕ} (hkb : k ≤ b) (u : Fin a) (c : Fin 4) :
    ∑ j ∈ Finset.univ.filter (fun j ↦ partitionHr k a b r j = c),
        (graphHr k a b r).signlessLapMatrix ℝ (.inl u) j =
      quotientMatrixHr k a b r (partitionHr k a b r (.inl u)) c := by
  have hc := fin_four_cases c
  by_cases hu : u.val < r - 1
  · have hp : partitionHr k a b r (.inl u) = 0 := by simp only [partitionHr_inl, hu, ↓reduceIte]
    rw [hp]
    rcases hc with rfl | rfl | rfl | rfl
    · rw [sum_signlessLap_diag_block (graphHr k a b r) (.inl u) _
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩)
        (fun j hj ↦ by
          obtain ⟨u', rfl, _⟩ := (mem_partitionHr_cases j).1.mp (Finset.mem_filter.mp hj).2
          exact graphHr_adj_inl_inl k a b r u u'),
        degree_graphHr_inl_lt u hu, quotientMatrixHr_def]
      rfl
    · rw [sum_signlessLap_zero_block (graphHr k a b r) (.inl u) _
        (fun j hj ↦ by
          obtain ⟨u', rfl, hu'⟩ := (mem_partitionHr_cases j).2.1.mp (Finset.mem_filter.mp hj).2
          exact ⟨fun h ↦ hu' (Sum.inl.inj h ▸ hu), graphHr_adj_inl_inl k a b r u u'⟩),
        quotientMatrixHr_def]
      rfl
    · rw [sum_signlessLap_all_adj (graphHr k a b r) (.inl u) _
        (fun j hj ↦ by
          obtain ⟨v', rfl, _⟩ := (mem_partitionHr_cases j).2.2.1.mp (Finset.mem_filter.mp hj).2
          exact ⟨Sum.inl_ne_inr, (graphHr_adj_inl_inr k a b r u v').mpr (Or.inl hu)⟩),
        card_filter_partitionHr_two hkb, quotientMatrixHr_def]
      rfl
    · rw [sum_signlessLap_all_adj (graphHr k a b r) (.inl u) _
        (fun j hj ↦ by
          obtain ⟨v', rfl, _⟩ := (mem_partitionHr_cases j).2.2.2.mp (Finset.mem_filter.mp hj).2
          exact ⟨Sum.inl_ne_inr, (graphHr_adj_inl_inr k a b r u v').mpr (Or.inl hu)⟩),
        card_filter_partitionHr_three hkb, quotientMatrixHr_def]
      rfl
  · have hp : partitionHr k a b r (.inl u) = 1 := by simp only [partitionHr_inl, hu, ↓reduceIte]
    rw [hp]
    rcases hc with rfl | rfl | rfl | rfl
    · rw [sum_signlessLap_zero_block (graphHr k a b r) (.inl u) _
        (fun j hj ↦ by
          obtain ⟨u', rfl, hu'⟩ := (mem_partitionHr_cases j).1.mp (Finset.mem_filter.mp hj).2
          exact ⟨fun h ↦ hu (Sum.inl.inj h ▸ hu'), graphHr_adj_inl_inl k a b r u u'⟩),
        quotientMatrixHr_def]
      rfl
    · rw [sum_signlessLap_diag_block (graphHr k a b r) (.inl u) _
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩)
        (fun j hj ↦ by
          obtain ⟨u', rfl, _⟩ := (mem_partitionHr_cases j).2.1.mp (Finset.mem_filter.mp hj).2
          exact graphHr_adj_inl_inl k a b r u u'),
        degree_graphHr_inl_ge hkb u hu, quotientMatrixHr_def]
      rfl
    · rw [sum_signlessLap_all_adj (graphHr k a b r) (.inl u) _
        (fun j hj ↦ by
          obtain ⟨v', rfl, hv'⟩ := (mem_partitionHr_cases j).2.2.1.mp (Finset.mem_filter.mp hj).2
          exact ⟨Sum.inl_ne_inr, (graphHr_adj_inl_inr k a b r u v').mpr (Or.inr hv')⟩),
        card_filter_partitionHr_two hkb, quotientMatrixHr_def]
      rfl
    · rw [sum_signlessLap_zero_block (graphHr k a b r) (.inl u) _
        (fun j hj ↦ by
          obtain ⟨v', rfl, hv'⟩ := (mem_partitionHr_cases j).2.2.2.mp (Finset.mem_filter.mp hj).2
          exact ⟨Sum.inl_ne_inr, by
            simp only [graphHr_adj_inl_inr, not_or]; exact ⟨hu, hv'⟩⟩),
        quotientMatrixHr_def]
      rfl

theorem equitable_row_inr {k a b r : ℕ} (hka : k ≤ a) (hr2 : r ≤ k - 1)
    (v : Fin b) (c : Fin 4) :
    ∑ j ∈ Finset.univ.filter (fun j ↦ partitionHr k a b r j = c),
        (graphHr k a b r).signlessLapMatrix ℝ (.inr v) j =
      quotientMatrixHr k a b r (partitionHr k a b r (.inr v)) c := by
  have hc := fin_four_cases c
  by_cases hv : v.val < k - r
  · have hp : partitionHr k a b r (.inr v) = 2 := by simp only [partitionHr_inr, hv, ↓reduceIte]
    rw [hp]
    rcases hc with rfl | rfl | rfl | rfl
    · rw [sum_signlessLap_all_adj (graphHr k a b r) (.inr v) _
        (fun j hj ↦ by
          obtain ⟨u', rfl, _⟩ := (mem_partitionHr_cases j).1.mp (Finset.mem_filter.mp hj).2
          exact ⟨Sum.inr_ne_inl, (graphHr_adj_inr_inl k a b r v u').mpr (Or.inr hv)⟩),
        card_filter_partitionHr_zero hka hr2, quotientMatrixHr_def]
      rfl
    · rw [sum_signlessLap_all_adj (graphHr k a b r) (.inr v) _
        (fun j hj ↦ by
          obtain ⟨u', rfl, _⟩ := (mem_partitionHr_cases j).2.1.mp (Finset.mem_filter.mp hj).2
          exact ⟨Sum.inr_ne_inl, (graphHr_adj_inr_inl k a b r v u').mpr (Or.inr hv)⟩),
        card_filter_partitionHr_one hka hr2, quotientMatrixHr_def]
      rfl
    · rw [sum_signlessLap_diag_block (graphHr k a b r) (.inr v) _
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩)
        (fun j hj ↦ by
          obtain ⟨v', rfl, _⟩ := (mem_partitionHr_cases j).2.2.1.mp (Finset.mem_filter.mp hj).2
          exact graphHr_adj_inr_inr k a b r v v'),
        degree_graphHr_inr_lt v hv, quotientMatrixHr_def]
      rfl
    · rw [sum_signlessLap_zero_block (graphHr k a b r) (.inr v) _
        (fun j hj ↦ by
          obtain ⟨v', rfl, hv'⟩ := (mem_partitionHr_cases j).2.2.2.mp (Finset.mem_filter.mp hj).2
          exact ⟨fun h ↦ hv' (Sum.inr.inj h ▸ hv), graphHr_adj_inr_inr k a b r v v'⟩),
        quotientMatrixHr_def]
      rfl
  · have hp : partitionHr k a b r (.inr v) = 3 := by simp only [partitionHr_inr, hv, ↓reduceIte]
    rw [hp]
    rcases hc with rfl | rfl | rfl | rfl
    · rw [sum_signlessLap_all_adj (graphHr k a b r) (.inr v) _
        (fun j hj ↦ by
          obtain ⟨u', rfl, hu'⟩ := (mem_partitionHr_cases j).1.mp (Finset.mem_filter.mp hj).2
          exact ⟨Sum.inr_ne_inl, (graphHr_adj_inr_inl k a b r v u').mpr (Or.inl hu')⟩),
        card_filter_partitionHr_zero hka hr2, quotientMatrixHr_def]
      rfl
    · rw [sum_signlessLap_zero_block (graphHr k a b r) (.inr v) _
        (fun j hj ↦ by
          obtain ⟨u', rfl, hu'⟩ := (mem_partitionHr_cases j).2.1.mp (Finset.mem_filter.mp hj).2
          exact ⟨Sum.inr_ne_inl, by
            simp only [graphHr_adj_inr_inl, not_or]; exact ⟨hu', hv⟩⟩),
        quotientMatrixHr_def]
      rfl
    · rw [sum_signlessLap_zero_block (graphHr k a b r) (.inr v) _
        (fun j hj ↦ by
          obtain ⟨v', rfl, hv'⟩ := (mem_partitionHr_cases j).2.2.1.mp (Finset.mem_filter.mp hj).2
          exact ⟨fun h ↦ hv (Sum.inr.inj h ▸ hv'), graphHr_adj_inr_inr k a b r v v'⟩),
        quotientMatrixHr_def]
      rfl
    · rw [sum_signlessLap_diag_block (graphHr k a b r) (.inr v) _
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩)
        (fun j hj ↦ by
          obtain ⟨v', rfl, _⟩ := (mem_partitionHr_cases j).2.2.2.mp (Finset.mem_filter.mp hj).2
          exact graphHr_adj_inr_inr k a b r v v'),
        degree_graphHr_inr_ge hka hr2 v hv, quotientMatrixHr_def]
      rfl

end

end Papers.arxiv_2608_26712
