module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sunghyeon Jo, "An Improved Upper Bound for
   Multicolour Ramsey Numbers", arXiv:2609.04596, https://arxiv.org/abs/2609.04596. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Ramsey.DensityIncrement

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Weighted Erdős–Szekeres Regularization for Multicolour Ramsey Numbers

This module formalizes the weighted Erdős–Szekeres regularization lemma from Section 2 of
Sunghyeon Jo, "An Improved Upper Bound for Multicolour Ramsey Numbers" (`arXiv:2609.04596`).

## Main declarations

- `Papers.arxiv_2609_04596.weighted_erdos_szekeres_regularization`: weighted multicolour
  Erdős–Szekeres regularization producing pairwise disjoint monochromatic spine cliques `S i` and
  a common attached reservoir `W` satisfying the weighted size lower bound and either total spine
  size `sStar` or minimum relative degree `(q i - η) * |W| - 1` at every vertex of `W`.

## Source correspondence

Corresponds to `main.tex`:
- `\label{lem:weighted}`, `\eqref{eq:weighted-size}`, `\eqref{eq:weighted-degree}`:
  `weighted_erdos_szekeres_regularization`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped BigOperators

namespace Papers.arxiv_2609_04596

/-! ### 1. Weighted Multicolour Erdős–Szekeres Regularization -/

section WeightedRegularization

private lemma weighted_erdos_szekeres_step {V : Type*} [DecidableEq V]
    {r : ℕ} (hr : 2 ≤ r) (q : Fin r → ℝ) (hq_pos : ∀ i, 0 < q i) (hq_sum : ∑ i, q i = 1)
    {η : ℝ} (hη_pos : 0 < η) (hη_lt : ∀ i, η < q i) (C : SimpleGraph.TopEdgeLabeling V (Fin r))
    (W : Finset V) (w : V) (hw : w ∈ W) (l : Fin r)
    (hfail : ((C.colorNeighborsOn l w W).card : ℝ) < (q l - η) * (W.card : ℝ) - 1) :
    ∃ j : Fin r, j ≠ l ∧
      q j * (1 + η) * (W.card : ℝ) < ((C.colorNeighborsOn j w W).card : ℝ) := by
  have hnt : Nontrivial (Fin r) := Fin.nontrivial_iff_two_le.mpr hr
  obtain ⟨j₀, hj₀⟩ := exists_ne l
  have hsum_er_q : ∑ j ∈ Finset.univ.erase l, q j = 1 - q l := by
    have := Finset.add_sum_erase Finset.univ q (Finset.mem_univ l)
    linarith [hq_sum]
  have h1_sub_ql : 0 < 1 - q l := by
    have hj₀_le : q j₀ ≤ ∑ j ∈ Finset.univ.erase l, q j :=
      Finset.single_le_sum (fun j _ ↦ (hq_pos j).le)
        (Finset.mem_erase.mpr ⟨hj₀, Finset.mem_univ _⟩)
    linarith [hη_pos, hη_lt j₀]
  have h1_sub_ql_lt : 1 - q l < 1 := by linarith [hq_pos l]
  have hW_pos : (0 : ℝ) < (W.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨w, hw⟩)
  have hcard_er : ((W.erase w).card : ℝ) = (W.card : ℝ) - 1 := by
    rw [Finset.card_erase_of_mem hw, Nat.cast_sub (Finset.card_pos.mpr ⟨w, hw⟩), Nat.cast_one]
  have hsum_deg : ∑ j ∈ Finset.univ.erase l, ((C.colorNeighborsOn j w W).card : ℝ) =
      (W.card : ℝ) - 1 - ((C.colorNeighborsOn l w W).card : ℝ) := by
    have htot := congrArg (Nat.cast (R := ℝ)) (C.card_sum_colorNeighborsOn w W)
    push_cast at htot
    rw [← Finset.add_sum_erase Finset.univ
      (fun j ↦ ((C.colorNeighborsOn j w W).card : ℝ)) (Finset.mem_univ l)] at htot
    linarith [hcard_er]
  have hsum_gt : (1 - q l + η) * (W.card : ℝ) <
      ∑ j ∈ Finset.univ.erase l, ((C.colorNeighborsOn j w W).card : ℝ) := by linarith
  by_contra! hle
  have hle' : ∀ j ∈ Finset.univ.erase l,
      ((C.colorNeighborsOn j w W).card : ℝ) ≤ q j * (1 + η / (1 - q l)) * (W.card : ℝ) := by
    intro j hj
    have hfrac : η ≤ η / (1 - q l) := le_div_self hη_pos.le h1_sub_ql h1_sub_ql_lt.le
    refine (hle j (Finset.mem_erase.mp hj).1).trans ?_
    gcongr
    exact (hq_pos j).le
  have hsum_le : ∑ j ∈ Finset.univ.erase l, ((C.colorNeighborsOn j w W).card : ℝ) ≤
      (1 - q l + η) * (W.card : ℝ) := by
    calc ∑ j ∈ Finset.univ.erase l, ((C.colorNeighborsOn j w W).card : ℝ)
        ≤ ∑ j ∈ Finset.univ.erase l, q j * (1 + η / (1 - q l)) * (W.card : ℝ) :=
          Finset.sum_le_sum hle'
      _ = (∑ j ∈ Finset.univ.erase l, q j) * (1 + η / (1 - q l)) * (W.card : ℝ) := by
          simp_rw [← Finset.sum_mul]
      _ = (1 - q l) * (1 + η / (1 - q l)) * (W.card : ℝ) := by rw [hsum_er_q]
      _ = (1 - q l + η) * (W.card : ℝ) := by field_simp [h1_sub_ql.ne']
  linarith

private lemma weighted_erdos_szekeres_loop {V : Type*} [Fintype V] [DecidableEq V]
    {r sStar : ℕ} (hr : 2 ≤ r) (q : Fin r → ℝ) (hq_pos : ∀ i, 0 < q i)
    (hq_sum : ∑ i, q i = 1) {η : ℝ} (hη_pos : 0 < η) (hη_lt : ∀ i, η < q i)
    (C : SimpleGraph.TopEdgeLabeling V (Fin r)) :
    ∀ (m : ℕ) (S : Fin r → Finset V) (W : Finset V),
      (Set.univ : Set (Fin r)).PairwiseDisjoint S →
      (∀ i, C.IsColorBook i (S i) W) →
      (Fintype.card V : ℝ) * (1 + η) ^ (∑ i, (S i).card) * ∏ i, q i ^ (S i).card ≤
        (W.card : ℝ) →
      ∑ i, (S i).card + m = sStar →
      ∃ (S' : Fin r → Finset V) (W' : Finset V),
        (Set.univ : Set (Fin r)).PairwiseDisjoint S' ∧
        (∀ i, Disjoint (S' i) W') ∧
        (∀ i, (C.labelGraph i).IsClique (S' i : Set V)) ∧
        (∀ i, ∀ u ∈ S' i, ∀ w ∈ W', ∃ h : u ≠ w, C.get u w h = i) ∧
        (Fintype.card V : ℝ) * (1 + η) ^ (∑ i, (S' i).card) * ∏ i, q i ^ (S' i).card ≤
          (W'.card : ℝ) ∧
        (∑ i, (S' i).card = sStar ∨
          (∑ i, (S' i).card < sStar ∧
            ∀ w ∈ W', ∀ i : Fin r,
              (q i - η) * (W'.card : ℝ) - 1 ≤ ((C.colorNeighborsOn i w W').card : ℝ)))
  | 0, S, W, hdisj, hbook, hsize, hm =>
    ⟨S, W, hdisj, fun i ↦ (hbook i).1, fun i ↦ (hbook i).2.1, fun i ↦ (hbook i).2.2,
      hsize, Or.inl (by omega)⟩
  | m + 1, S, W, hdisj, hbook, hsize, hm => by
    by_cases hdeg : ∀ w ∈ W, ∀ i : Fin r,
        (q i - η) * (W.card : ℝ) - 1 ≤ ((C.colorNeighborsOn i w W).card : ℝ)
    · exact ⟨S, W, hdisj, fun i ↦ (hbook i).1, fun i ↦ (hbook i).2.1, fun i ↦ (hbook i).2.2,
        hsize, Or.inr ⟨by omega, hdeg⟩⟩
    · push Not at hdeg
      obtain ⟨w, hw, l, hfail⟩ := hdeg
      obtain ⟨j, -, hj⟩ :=
        weighted_erdos_szekeres_step hr q hq_pos hq_sum hη_pos hη_lt C W w hw l hfail
      let S' : Fin r → Finset V := Function.update S j (insert w (S j))
      let W' : Finset V := C.colorNeighborsOn j w W
      have hw_not_mem : ∀ i, w ∉ S i := fun i hwi ↦
        Finset.disjoint_left.mp (hbook i).1 hwi hw
      have hdisj' : (Set.univ : Set (Fin r)).PairwiseDisjoint S' := by
        intro i₁ _ i₂ _ hne
        change Disjoint (S' i₁) (S' i₂)
        by_cases h1 : i₁ = j
        · subst h1
          simp only [S', Function.update_self, Function.update_of_ne hne.symm]
          exact Finset.disjoint_insert_left.mpr
            ⟨hw_not_mem i₂, hdisj (Set.mem_univ i₁) (Set.mem_univ i₂) hne⟩
        · by_cases h2 : i₂ = j
          · subst h2
            simp only [S', Function.update_self, Function.update_of_ne h1]
            exact Finset.disjoint_insert_right.mpr
              ⟨hw_not_mem i₁, hdisj (Set.mem_univ i₁) (Set.mem_univ i₂) hne⟩
          · simp only [S', Function.update_of_ne h1, Function.update_of_ne h2]
            exact hdisj (Set.mem_univ i₁) (Set.mem_univ i₂) hne
      have hW'_sub : W' ⊆ W := C.colorNeighborsOn_subset j w W
      have hbook' : ∀ i, C.IsColorBook i (S' i) W' := fun i ↦ by
        by_cases hij : i = j
        · subst hij; simp only [S', Function.update_self]; exact (hbook i).insert_of_mem hw
        · simp only [S', Function.update_of_ne hij]; exact (hbook i).mono_right hW'_sub
      have hsum' : ∑ i, (S' i).card = (∑ i, (S i).card) + 1 := by
        rw [← Finset.add_sum_erase Finset.univ (fun i ↦ (S' i).card) (Finset.mem_univ j),
          ← Finset.add_sum_erase Finset.univ (fun i ↦ (S i).card) (Finset.mem_univ j)]
        have hj_card : (S' j).card = (S j).card + 1 := by
          simp only [S', Function.update_self]
          exact Finset.card_insert_of_notMem (hw_not_mem j)
        have her : ∑ i ∈ Finset.univ.erase j, (S' i).card =
            ∑ i ∈ Finset.univ.erase j, (S i).card :=
          Finset.sum_congr rfl fun i hi ↦ by
            simp only [S', Function.update_of_ne (Finset.ne_of_mem_erase hi)]
        rw [hj_card, her]; omega
      have hprod' : ∏ i, q i ^ (S' i).card = q j * ∏ i, q i ^ (S i).card := by
        rw [← Finset.mul_prod_erase Finset.univ (fun i ↦ q i ^ (S' i).card) (Finset.mem_univ j),
          ← Finset.mul_prod_erase Finset.univ (fun i ↦ q i ^ (S i).card) (Finset.mem_univ j)]
        have hj_pow : q j ^ (S' j).card = q j * q j ^ (S j).card := by
          simp only [S', Function.update_self, Finset.card_insert_of_notMem (hw_not_mem j),
            pow_succ']
        have her : ∏ i ∈ Finset.univ.erase j, q i ^ (S' i).card =
            ∏ i ∈ Finset.univ.erase j, q i ^ (S i).card :=
          Finset.prod_congr rfl fun i hi ↦ by
            simp only [S', Function.update_of_ne (Finset.ne_of_mem_erase hi)]
        rw [hj_pow, her, mul_assoc]
      have hqη_pos : 0 < q j * (1 + η) := mul_pos (hq_pos j) (by linarith)
      have hsize' : (Fintype.card V : ℝ) * (1 + η) ^ (∑ i, (S' i).card) *
          ∏ i, q i ^ (S' i).card ≤ (W'.card : ℝ) := by
        calc (Fintype.card V : ℝ) * (1 + η) ^ (∑ i, (S' i).card) * ∏ i, q i ^ (S' i).card
            = (q j * (1 + η)) *
                ((Fintype.card V : ℝ) * (1 + η) ^ (∑ i, (S i).card) *
                  ∏ i, q i ^ (S i).card) := by
              rw [hsum', hprod', pow_succ']; ring
          _ ≤ q j * (1 + η) * (W.card : ℝ) := mul_le_mul_of_nonneg_left hsize hqη_pos.le
          _ ≤ (W'.card : ℝ) := hj.le
      exact weighted_erdos_szekeres_loop hr q hq_pos hq_sum hη_pos hη_lt C m S' W'
        hdisj' hbook' hsize' (by omega)

/-- **Weighted multicolour Erdős–Szekeres regularization**: for `sStar ≥ 1`, positive
probability vector `q`, `0 < η < q i`, and an `r`-edge coloring `C` of `V`, there exist pairwise
disjoint sets `S 0, ..., S (r - 1), W` such that each `S i` is a color-`i` clique, every edge
between `S i` and `W` has color `i`,
`(Fintype.card V : ℝ) * (1 + η) ^ (∑ i, (S i).card) * ∏ i, q i ^ (S i).card ≤ (W.card : ℝ)`,
and either `∑ i, (S i).card = sStar` or `∑ i, (S i).card < sStar` and every vertex `w ∈ W` has at
least `(q i - η) * (W.card : ℝ) - 1` color-`i` neighbors in `W` for all `i`. -/
theorem weighted_erdos_szekeres_regularization {V : Type*} [Fintype V] [DecidableEq V]
    {r sStar : ℕ} (hsStar : 1 ≤ sStar)
    (q : Fin r → ℝ) (hq_pos : ∀ i, 0 < q i) (hq_sum : ∑ i, q i = 1)
    {η : ℝ} (hη_pos : 0 < η) (hη_lt : ∀ i, η < q i)
    (C : SimpleGraph.TopEdgeLabeling V (Fin r)) :
    ∃ (S : Fin r → Finset V) (W : Finset V),
      (Set.univ : Set (Fin r)).PairwiseDisjoint S ∧
      (∀ i, Disjoint (S i) W) ∧
      (∀ i, (C.labelGraph i).IsClique (S i : Set V)) ∧
      (∀ i, ∀ u ∈ S i, ∀ w ∈ W, ∃ h : u ≠ w, C.get u w h = i) ∧
      (Fintype.card V : ℝ) * (1 + η) ^ (∑ i, (S i).card) *
        ∏ i, q i ^ (S i).card ≤ (W.card : ℝ) ∧
      (∑ i, (S i).card = sStar ∨
        (∑ i, (S i).card < sStar ∧
          ∀ w ∈ W, ∀ i : Fin r,
            (q i - η) * (W.card : ℝ) - 1 ≤ ((C.colorNeighborsOn i w W).card : ℝ))) := by
  by_cases hr : 2 ≤ r
  · obtain ⟨s0, hs0⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hsStar)
    have hres := weighted_erdos_szekeres_loop (sStar := sStar) hr q hq_pos hq_sum hη_pos hη_lt C
      (s0 + 1) (fun _ ↦ ∅) Finset.univ (fun _ _ _ _ _ ↦ by simp)
      (fun i ↦ C.isColorBook_empty_left i Finset.univ) (by simp [Finset.card_univ])
      (by simp [hs0])
    rcases hres with ⟨S, W, hdisj, hSW, hclique, hattach, hsize, hor⟩
    rcases hor with heq | ⟨hlt, hdeg⟩
    · exact ⟨S, W, hdisj, hSW, hclique, hattach, hsize, Or.inl heq⟩
    · exact ⟨S, W, hdisj, hSW, hclique, hattach, hsize, Or.inr ⟨hlt, hdeg⟩⟩
  · have hr01 : r = 0 ∨ r = 1 := by omega
    rcases hr01 with rfl | rfl
    · simp at hq_sum
    · refine ⟨fun _ ↦ ∅, Finset.univ, ?_, fun _ ↦ Finset.disjoint_empty_left _, ?_, ?_, ?_, ?_⟩
      · intro i _ j _ hij
        exact absurd (Subsingleton.elim i j) hij
      · intro i; simp
      · intro i u hu; simp at hu
      · simp [Finset.card_univ]
      · refine Or.inr ⟨by simp only [Finset.card_empty, Finset.sum_const_zero]; exact hsStar,
          fun w hw i ↦ ?_⟩
        have hq0 : q i = 1 := by
          have := Fin.sum_univ_one q
          rw [Fin.eq_zero i]
          linarith [hq_sum]
        have hdeg : (C.colorNeighborsOn i w Finset.univ).card =
            (Finset.univ.erase w).card := by
          have hsum := C.card_sum_colorNeighborsOn w Finset.univ
          rw [Fin.sum_univ_one] at hsum
          rw [Fin.eq_zero i]
          exact hsum
        have hcard_er : ((Finset.univ.erase w : Finset V).card : ℝ) =
            ((Finset.univ : Finset V).card : ℝ) - 1 := by
          rw [Finset.card_erase_of_mem hw, Nat.cast_sub (Finset.card_pos.mpr ⟨w, hw⟩),
            Nat.cast_one]
        have hW_nn : (0 : ℝ) ≤ ((Finset.univ : Finset V).card : ℝ) := Nat.cast_nonneg _
        rw [hdeg, hcard_er, hq0]
        nlinarith [hη_pos]

end WeightedRegularization

end Papers.arxiv_2609_04596
