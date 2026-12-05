module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mark Budden, Adam Gregory, "Weakened
   Gallai-Ramsey Numbers for Books", arXiv:2608.12673, https://arxiv.org/abs/2608.12673.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Ramsey.BookRamsey
public import PaperLib.Combinatorics.Ramsey.WeakenedGallaiRamsey

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Weighted Goodman Bound and Book-Extension Helpers for ZMMWY

This module provides the weighted `2`-color Goodman bound and book-extension / Gallai-partition
lemmas needed for the upper bound in Theorem `\cite{ZMMWY}` (Section 1 of `arXiv:2608.12673`).

## Main declarations

Inside `namespace Papers.arxiv_2608_12673`:
- `weighted_goodman_bound`: weighted `2`-color common-neighbor bound `∑ w ≤ 9 * M`.
- `commonNeighbors_card_le_of_free`: upper bound `S.card ≤ n - 1` on common monochromatic
  neighbors of an edge in a `bookGraph n`-free edge labeling.
- `copy_bookGraph_extend`: removing an `A.card`-vertex monochromatic join preserves
  `(bookGraph (n - A.card)).Free` on the remaining vertex set `R`.
- `gallaiPartition_two_cross_color`: unique cross-block color in a `2`-block Gallai partition.

## Source correspondence & errata

Supports the induction in Theorem `\cite{ZMMWY}` (Section 1, lines 138–141) of `arXiv:2608.12673`
(`Weakened_Gallai-Ramsey_Numbers_for_Books_-_arXiv.tex`). Errata: none.
-/

public section

namespace Papers.arxiv_2608_12673

open SimpleGraph

/-- Weighted `2`-color Goodman bound: if every vertex weight is at most `M` and every
monochromatic edge has common-neighbor weight sum at most `M`, then total weight is `≤ 9 * M`. -/
theorem weighted_goodman_bound {k : ℕ} (B : TopEdgeLabeling (Fin k) (Fin 2))
    (w : Fin k → ℕ) (M : ℕ) (hw_le : ∀ i, w i ≤ M)
    (hcn0 : ∀ ⦃i j : Fin k⦄, (B.labelGraph 0).Adj i j →
      ∑ l ∈ (B.labelGraph 0).neighborFinset i ∩ (B.labelGraph 0).neighborFinset j, w l ≤ M)
    (hcn1 : ∀ ⦃i j : Fin k⦄, (B.labelGraph 1).Adj i j →
      ∑ l ∈ (B.labelGraph 1).neighborFinset i ∩ (B.labelGraph 1).neighborFinset j, w l ≤ M) :
    ∑ i : Fin k, w i ≤ 9 * M := by
  classical
  let H := B.labelGraph 0
  have hHc : B.labelGraph 1 = Hᶜ := B.labelGraph_one_eq_compl
  have hcn1' : ∀ ⦃i j : Fin k⦄, Hᶜ.Adj i j →
      ∑ l ∈ Hᶜ.neighborFinset i ∩ Hᶜ.neighborFinset j, w l ≤ M := by
    intro i j hij
    have hij' : (B.labelGraph 1).Adj i j := by simpa [hHc] using hij
    have hset : Hᶜ.neighborFinset i ∩ Hᶜ.neighborFinset j =
        (B.labelGraph 1).neighborFinset i ∩ (B.labelGraph 1).neighborFinset j := by
      ext l
      simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset, hHc]
    rw [hset]
    exact hcn1 hij'
  let wr : Fin k → ℝ := fun i ↦ (w i : ℝ)
  let W : ℝ := ∑ i : Fin k, wr i
  let S₂ : ℝ := ∑ i : Fin k, wr i ^ 2
  let S₃ : ℝ := ∑ i : Fin k, wr i ^ 3
  let d₀ (i : Fin k) : ℝ := ∑ j ∈ H.neighborFinset i, wr j
  let d₁ (i : Fin k) : ℝ := ∑ j ∈ Hᶜ.neighborFinset i, wr j
  have hdisjN : ∀ i : Fin k, Disjoint (H.neighborFinset i) (Hᶜ.neighborFinset i) := fun i ↦
    Finset.disjoint_left.mpr fun j hj0 hj1 ↦
      ((H.compl_adj i j).mp ((Hᶜ.mem_neighborFinset i j).mp hj1)).2
        ((H.mem_neighborFinset i j).mp hj0)
  have hunionN : ∀ i : Fin k, H.neighborFinset i ∪ Hᶜ.neighborFinset i = Finset.univ.erase i :=
    fun i ↦ by
      ext j
      simp only [Finset.mem_union, H.mem_neighborFinset, Hᶜ.mem_neighborFinset,
        H.compl_adj, Finset.mem_erase, Finset.mem_univ, and_true]
      constructor
      · rintro (ha | ⟨hne, _⟩)
        · exact ha.ne.symm
        · exact hne.symm
      · intro hji
        by_cases ha : H.Adj i j
        · exact Or.inl ha
        · exact Or.inr ⟨hji.symm, ha⟩
  have hd_sum : ∀ i : Fin k, d₀ i + d₁ i = W - wr i := fun i ↦ by
    dsimp [d₀, d₁, W]
    rw [← Finset.sum_union (hdisjN i), hunionN i, Finset.sum_erase_eq_sub (Finset.mem_univ i)]
  let s2p (x y z : Fin k) : ℝ :=
    if y ≠ z ∧ ((H.Adj x y ∧ H.Adj x z) ∨ (Hᶜ.Adj x y ∧ Hᶜ.Adj x z)) then
      wr x * wr y * wr z else 0
  let tri₀ (x y z : Fin k) : ℝ :=
    if H.Adj x y ∧ H.Adj y z ∧ H.Adj x z then wr x * wr y * wr z else 0
  let tri₁ (x y z : Fin k) : ℝ :=
    if Hᶜ.Adj x y ∧ Hᶜ.Adj y z ∧ Hᶜ.Adj x z then wr x * wr y * wr z else 0
  let dist (x y z : Fin k) : ℝ :=
    if x ≠ y ∧ y ≠ z ∧ x ≠ z then wr x * wr y * wr z else 0
  have hpt : ∀ x y z : Fin k,
      s2p x y z + s2p y z x + s2p z x y = 2 * (tri₀ x y z + tri₁ x y z) + dist x y z := by
    intro x y z; dsimp [s2p, tri₀, tri₁, dist]
    by_cases hxy : x = y <;> by_cases hyz : y = z <;> by_cases hxz : x = z
    all_goals try subst_vars
    all_goals try (simp [compl_adj]; done)
    by_cases g1 : H.Adj x y <;> by_cases g2 : H.Adj y z <;> by_cases g3 : H.Adj x z <;>
      simp [compl_adj, hxy, hyz, hxz, Ne.symm hxy, Ne.symm hyz, Ne.symm hxz,
        H.adj_comm, g1, g2, g3] <;> ring
  have hcyc1 : (∑ x : Fin k, ∑ y : Fin k, ∑ z : Fin k, s2p y z x) =
      ∑ y : Fin k, ∑ z : Fin k, ∑ x : Fin k, s2p y z x := by
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
  have hcyc2 : (∑ x : Fin k, ∑ y : Fin k, ∑ z : Fin k, s2p z x y) =
      ∑ z : Fin k, ∑ x : Fin k, ∑ y : Fin k, s2p z x y := by
    rw [Finset.sum_comm, show (∑ y : Fin k, ∑ x : Fin k, ∑ z : Fin k, s2p z x y) =
      ∑ y : Fin k, ∑ z : Fin k, ∑ x : Fin k, s2p z x y from
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm, Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
  have hsum_tri : ∀ (G : SimpleGraph (Fin k)) [DecidableRel G.Adj],
      (∀ ⦃i j : Fin k⦄, G.Adj i j →
        ∑ l ∈ G.neighborFinset i ∩ G.neighborFinset j, w l ≤ M) →
      (∑ x : Fin k, ∑ y : Fin k, ∑ z : Fin k,
          if G.Adj x y ∧ G.Adj y z ∧ G.Adj x z then wr x * wr y * wr z else 0) ≤
        (M : ℝ) * ∑ x : Fin k, wr x * ∑ y ∈ G.neighborFinset x, wr y := by
    intro G _ hcn
    have heq : (∑ x : Fin k, ∑ y : Fin k, ∑ z : Fin k,
        if G.Adj x y ∧ G.Adj y z ∧ G.Adj x z then wr x * wr y * wr z else 0) =
        ∑ x : Fin k, wr x * ∑ y ∈ G.neighborFinset x, wr y *
          ∑ z ∈ G.neighborFinset x ∩ G.neighborFinset y, wr z := by
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      have h1 : (∑ y : Fin k, if G.Adj x y then wr x * (wr y *
          ∑ z ∈ G.neighborFinset x ∩ G.neighborFinset y, wr z) else 0) =
          wr x * ∑ y ∈ G.neighborFinset x, wr y *
            ∑ z ∈ G.neighborFinset x ∩ G.neighborFinset y, wr z := by
        rw [Finset.mul_sum, ← Finset.sum_filter]
        refine Finset.sum_congr ?_ (fun _ _ ↦ rfl)
        ext y; simp [G.mem_neighborFinset]
      rw [← h1]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      by_cases hxy : G.Adj x y
      · simp only [hxy, true_and, ↓reduceIte]
        have hflt2 : Finset.univ.filter (fun z ↦ G.Adj y z ∧ G.Adj x z) =
            G.neighborFinset x ∩ G.neighborFinset y := by
          ext z; simp [G.mem_neighborFinset, and_comm]
        rw [Finset.mul_sum, Finset.mul_sum, ← hflt2, Finset.sum_filter]
        refine Finset.sum_congr rfl fun z _ ↦ ?_
        by_cases hcond : G.Adj y z ∧ G.Adj x z
        · simp only [hcond]; ring
        · simp only [hcond, ↓reduceIte]
      · simp [hxy]
    rw [heq, Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ ↦ ?_
    rw [mul_left_comm]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun y hy ↦ ?_
    rw [mul_comm (M : ℝ) (wr y)]
    have hle : ∑ z ∈ G.neighborFinset x ∩ G.neighborFinset y, wr z ≤ (M : ℝ) := by
      dsimp [wr]; exact_mod_cast hcn ((G.mem_neighborFinset x y).mp hy)
    exact mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg (α := ℝ) (w y))
  have htri_ub : (∑ x : Fin k, ∑ y : Fin k, ∑ z : Fin k, (tri₀ x y z + tri₁ x y z)) ≤
      (M : ℝ) * (W ^ 2 - S₂) := by
    simp_rw [Finset.sum_add_distrib]
    have h0 := hsum_tri H hcn0
    have h1 := hsum_tri Hᶜ hcn1'
    have hid : ∑ x : Fin k, wr x * (d₀ x + d₁ x) = W ^ 2 - S₂ := by
      have hpt' : ∀ x : Fin k, wr x * (d₀ x + d₁ x) = W * wr x - wr x ^ 2 := fun x ↦ by
        rw [hd_sum x]; ring
      simp_rw [hpt', Finset.sum_sub_distrib, ← Finset.mul_sum]
      change W * W - S₂ = W ^ 2 - S₂; ring
    have hadd : (M : ℝ) * ∑ x : Fin k, wr x * d₀ x + (M : ℝ) * ∑ x : Fin k, wr x * d₁ x =
        (M : ℝ) * (W ^ 2 - S₂) := by
      rw [← mul_add, ← Finset.sum_add_distrib]
      simp_rw [← mul_add, hid]
    dsimp [tri₀, tri₁, d₀, d₁] at h0 h1 hadd ⊢
    linarith
  have hs2p_pair : ∀ (G : SimpleGraph (Fin k)) [DecidableRel G.Adj] (x : Fin k),
      (∑ y : Fin k, ∑ z : Fin k, if y ≠ z ∧ G.Adj x y ∧ G.Adj x z then wr y * wr z else 0) =
        (∑ y ∈ G.neighborFinset x, wr y) ^ 2 - ∑ y ∈ G.neighborFinset x, wr y ^ 2 := by
    intro G _ x
    have hpt' : ∀ y z : Fin k,
        (if y ≠ z ∧ G.Adj x y ∧ G.Adj x z then wr y * wr z else 0) =
        (if G.Adj x y ∧ G.Adj x z then wr y * wr z else 0) -
          (if y = z ∧ G.Adj x y then wr y * wr y else 0) := fun y z ↦ by
      by_cases hyz : y = z <;> by_cases h1 : G.Adj x y <;> by_cases h2 : G.Adj x z <;>
        simp [hyz, h1, h2]
    simp_rw [hpt', Finset.sum_sub_distrib]
    have hflt : Finset.univ.filter (fun y ↦ G.Adj x y) = G.neighborFinset x := by
      ext y; simp [G.mem_neighborFinset]
    have hs1 : (∑ y : Fin k, ∑ z : Fin k, if G.Adj x y ∧ G.Adj x z then wr y * wr z else 0) =
        (∑ y ∈ G.neighborFinset x, wr y) ^ 2 := by
      have hp : ∀ y : Fin k, (∑ z : Fin k, if G.Adj x y ∧ G.Adj x z then wr y * wr z else 0) =
          if G.Adj x y then wr y * ∑ z ∈ G.neighborFinset x, wr z else 0 := fun y ↦ by
        by_cases hy : G.Adj x y
        · simp only [hy, true_and, ↓reduceIte]
          rw [Finset.mul_sum, ← hflt, Finset.sum_filter]
        · simp [hy]
      simp_rw [hp, ← Finset.sum_filter, hflt, ← Finset.sum_mul, sq]
    have hs2 : (∑ y : Fin k, ∑ z : Fin k, if y = z ∧ G.Adj x y then wr y * wr y else 0) =
        ∑ y ∈ G.neighborFinset x, wr y ^ 2 := by
      have hp : ∀ y : Fin k, (∑ z : Fin k, if y = z ∧ G.Adj x y then wr y * wr y else 0) =
          if G.Adj x y then wr y ^ 2 else 0 := fun y ↦ by
        by_cases hy : G.Adj x y
        · simp [hy, sq]
        · simp [hy]
      simp_rw [hp, ← Finset.sum_filter, hflt]
    rw [hs1, hs2]
  have hs2p_sum : (∑ x : Fin k, ∑ y : Fin k, ∑ z : Fin k, s2p x y z) =
      (∑ x : Fin k, wr x * (d₀ x ^ 2 + d₁ x ^ 2)) - (W * S₂ - S₃) := by
    have hpt_x : ∀ x : Fin k, (∑ y : Fin k, ∑ z : Fin k, s2p x y z) =
        wr x * (d₀ x ^ 2 + d₁ x ^ 2 - (S₂ - wr x ^ 2)) := fun x ↦ by
      have hsplit : ∀ y z : Fin k, s2p x y z = wr x *
          ((if y ≠ z ∧ H.Adj x y ∧ H.Adj x z then wr y * wr z else 0) +
           (if y ≠ z ∧ Hᶜ.Adj x y ∧ Hᶜ.Adj x z then wr y * wr z else 0)) := fun y z ↦ by
        dsimp [s2p]
        by_cases hyz : y ≠ z <;> by_cases h1 : H.Adj x y <;> by_cases h2 : H.Adj x z <;>
          simp [hyz, h1, h2, compl_adj, mul_assoc]
      simp_rw [hsplit, ← Finset.mul_sum, Finset.sum_add_distrib, hs2p_pair H x, hs2p_pair Hᶜ x]
      have hsq_sum : ∑ y ∈ H.neighborFinset x, wr y ^ 2 + ∑ y ∈ Hᶜ.neighborFinset x, wr y ^ 2 =
          S₂ - wr x ^ 2 := by
        rw [← Finset.sum_union (hdisjN x), hunionN x, Finset.sum_erase_eq_sub (Finset.mem_univ x)]
      change wr x * (d₀ x ^ 2 - ∑ y ∈ H.neighborFinset x, wr y ^ 2 +
        (d₁ x ^ 2 - ∑ y ∈ Hᶜ.neighborFinset x, wr y ^ 2)) =
        wr x * (d₀ x ^ 2 + d₁ x ^ 2 - (S₂ - wr x ^ 2))
      rw [show d₀ x ^ 2 - ∑ y ∈ H.neighborFinset x, wr y ^ 2 +
        (d₁ x ^ 2 - ∑ y ∈ Hᶜ.neighborFinset x, wr y ^ 2) =
        d₀ x ^ 2 + d₁ x ^ 2 - (∑ y ∈ H.neighborFinset x, wr y ^ 2 +
          ∑ y ∈ Hᶜ.neighborFinset x, wr y ^ 2) by ring, hsq_sum]
    simp_rw [hpt_x, show ∀ x : Fin k, wr x * (d₀ x ^ 2 + d₁ x ^ 2 - (S₂ - wr x ^ 2)) =
      wr x * (d₀ x ^ 2 + d₁ x ^ 2) - (S₂ * wr x - wr x ^ 3) from fun _ ↦ by ring,
      Finset.sum_sub_distrib, ← Finset.mul_sum]
    change ∑ x : Fin k, wr x * (d₀ x ^ 2 + d₁ x ^ 2) - (S₂ * W - S₃) = _
    ring
  have hdist_sum : (∑ x : Fin k, ∑ y : Fin k, ∑ z : Fin k, dist x y z) =
      W ^ 3 - 3 * W * S₂ + 2 * S₃ := by
    have hpt_x : ∀ x : Fin k, (∑ y : Fin k, ∑ z : Fin k, dist x y z) =
        wr x * ((W - wr x) ^ 2 - (S₂ - wr x ^ 2)) := fun x ↦ by
      have hsplit : ∀ y z : Fin k, dist x y z = wr x *
          ((if y ≠ x ∧ z ≠ x then wr y * wr z else 0) -
           (if y ≠ x ∧ y = z then wr y * wr y else 0)) := fun y z ↦ by
        dsimp [dist]
        by_cases h1 : x = y <;> by_cases h2 : y = z <;> by_cases h3 : x = z <;>
          simp [h1, h2, h3, Ne.symm, mul_assoc]
      simp_rw [hsplit, ← Finset.mul_sum, Finset.sum_sub_distrib]
      have hflt_x : Finset.univ.filter (fun z : Fin k ↦ z ≠ x) = Finset.univ.erase x := by
        ext z; simp [Finset.mem_erase]
      have hs1 : (∑ y : Fin k, ∑ z : Fin k, if y ≠ x ∧ z ≠ x then wr y * wr z else 0) =
          (W - wr x) ^ 2 := by
        have hp : ∀ y : Fin k, (∑ z : Fin k, if y ≠ x ∧ z ≠ x then wr y * wr z else 0) =
            if y ≠ x then wr y * (W - wr x) else 0 := fun y ↦ by
          by_cases hy : y ≠ x
          · have h1 : ∀ z : Fin k, (if y ≠ x ∧ z ≠ x then wr y * wr z else 0) =
                wr y * (if z ≠ x then wr z else 0) := fun z ↦ by
              by_cases hz : z ≠ x <;> simp [hy, hz]
            simp only [h1, ← Finset.mul_sum, ← Finset.sum_filter]
            rw [hflt_x, Finset.sum_erase_eq_sub (Finset.mem_univ x),
              ite_eq_left_iff.mpr (fun h ↦ absurd hy h)]
          · simp [hy]
        simp_rw [hp, ← Finset.sum_filter, hflt_x, ← Finset.sum_mul,
          Finset.sum_erase_eq_sub (Finset.mem_univ x)]
        change (W - wr x) * (W - wr x) = (W - wr x) ^ 2; ring
      have hs2 : (∑ y : Fin k, ∑ z : Fin k, if y ≠ x ∧ y = z then wr y * wr y else 0) =
          S₂ - wr x ^ 2 := by
        have hp : ∀ y : Fin k, (∑ z : Fin k, if y ≠ x ∧ y = z then wr y * wr y else 0) =
            if y ≠ x then wr y ^ 2 else 0 := fun y ↦ by
          by_cases hy : y ≠ x
          · simp [hy, sq]
          · simp [hy]
        simp_rw [hp, ← Finset.sum_filter, hflt_x, Finset.sum_erase_eq_sub (Finset.mem_univ x)]
        rfl
      rw [hs1, hs2]
    simp_rw [hpt_x, show ∀ x : Fin k, wr x * ((W - wr x) ^ 2 - (S₂ - wr x ^ 2)) =
      (W ^ 2 - S₂) * wr x - 2 * W * wr x ^ 2 + 2 * wr x ^ 3 from fun _ ↦ by ring,
      Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    change (W ^ 2 - S₂) * W - 2 * W * S₂ + 2 * S₃ = W ^ 3 - 3 * W * S₂ + 2 * S₃; ring
  have hsum_eq : 3 * ∑ x : Fin k, ∑ y : Fin k, ∑ z : Fin k, s2p x y z =
      2 * ∑ x : Fin k, ∑ y : Fin k, ∑ z : Fin k, (tri₀ x y z + tri₁ x y z) +
        ∑ x : Fin k, ∑ y : Fin k, ∑ z : Fin k, dist x y z := by
    have hs : ∑ x : Fin k, ∑ y : Fin k, ∑ z : Fin k, (s2p x y z + s2p y z x + s2p z x y) =
        ∑ x : Fin k, ∑ y : Fin k, ∑ z : Fin k, (2 * (tri₀ x y z + tri₁ x y z) + dist x y z) :=
      Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦
        Finset.sum_congr rfl fun z _ ↦ hpt x y z
    simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hs
    rw [hcyc1, hcyc2] at hs; linarith
  have hcs_sum : ∑ x : Fin k, wr x * (W - wr x) ^ 2 ≤
      2 * ∑ x : Fin k, wr x * (d₀ x ^ 2 + d₁ x ^ 2) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ ↦ ?_
    have hsq : 0 ≤ (d₀ x - d₁ x) ^ 2 := sq_nonneg _
    have hid : (W - wr x) ^ 2 + (d₀ x - d₁ x) ^ 2 = 2 * (d₀ x ^ 2 + d₁ x ^ 2) := by
      rw [← hd_sum x]; ring
    calc wr x * (W - wr x) ^ 2
        ≤ wr x * (2 * (d₀ x ^ 2 + d₁ x ^ 2)) :=
          mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
      _ = 2 * (wr x * (d₀ x ^ 2 + d₁ x ^ 2)) := by ring
  have hcs_eval : ∑ x : Fin k, wr x * (W - wr x) ^ 2 = W ^ 3 - 2 * W * S₂ + S₃ := by
    simp_rw [show ∀ x : Fin k, wr x * (W - wr x) ^ 2 =
      W ^ 2 * wr x - 2 * W * wr x ^ 2 + wr x ^ 3 from fun _ ↦ by ring,
      Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    change W ^ 2 * W - 2 * W * S₂ + S₃ = W ^ 3 - 2 * W * S₂ + S₃; ring
  have hgood : W ^ 3 - 6 * W * S₂ + 5 * S₃ ≤ 4 * (M : ℝ) * (W ^ 2 - S₂) := by linarith
  by_contra! hgt
  have hW_eq : ((∑ i : Fin k, w i : ℕ) : ℝ) = W := by push_cast [W, wr]; rfl
  have hWR : 9 * (M : ℝ) < W := by rw [← hW_eq]; exact_mod_cast hgt
  have hM0 : (0 : ℝ) ≤ M := Nat.cast_nonneg M
  have hW_pos : 0 < W := by linarith
  have hWM_pos : 0 < W - (M : ℝ) := by linarith
  have hW9M_pos : 0 < W - 9 * (M : ℝ) := by linarith
  have hpt_cube : ∀ i : Fin k,
      (6 * W - 4 * (M : ℝ)) * wr i ^ 2 - 5 * wr i ^ 3 ≤
        ((6 * W - 4 * (M : ℝ)) * (M : ℝ) - 5 * (M : ℝ) ^ 2) * wr i := fun i ↦ by
    have hwi0 : 0 ≤ wr i := Nat.cast_nonneg (w i)
    have hwiM : wr i ≤ (M : ℝ) := Nat.cast_le.mpr (hw_le i)
    have hfac : 0 ≤ 6 * W - 9 * (M : ℝ) - 5 * wr i := by linarith
    have hprod : 0 ≤ wr i * ((M : ℝ) - wr i) * (6 * W - 9 * (M : ℝ) - 5 * wr i) :=
      mul_nonneg (mul_nonneg hwi0 (by linarith)) hfac
    linarith
  have hsum_cube := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hpt_cube i
  simp_rw [Finset.sum_sub_distrib, ← Finset.mul_sum] at hsum_cube
  change (6 * W - 4 * (M : ℝ)) * S₂ - 5 * S₃ ≤
    ((6 * W - 4 * (M : ℝ)) * (M : ℝ) - 5 * (M : ℝ) ^ 2) * W at hsum_cube
  have hfac_prod : W * (W - (M : ℝ)) * (W - 9 * (M : ℝ)) ≤ 0 := by linarith
  exact absurd (mul_pos (mul_pos hW_pos hWM_pos) hW9M_pos) hfac_prod.not_gt

/-- Upper bound `S.card ≤ n - 1` on a finset `S` of common monochromatic `c`-neighbors of
distinct vertices `u ≠ v` in a `bookGraph n`-free edge labeling. -/
theorem commonNeighbors_card_le_of_free {V : Type*} {t n : ℕ}
    {C : TopEdgeLabeling V (Fin t)} (hfree : ∀ c : Fin t, (bookGraph n).Free (C.labelGraph c))
    {u v : V} (huv : u ≠ v) {c : Fin t} (hc : C.get u v huv = c) {S : Finset V}
    (hS : ∀ w ∈ S, ∃ h1 : u ≠ w, ∃ h2 : v ≠ w, C.get u w h1 = c ∧ C.get v w h2 = c) :
    S.card ≤ n - 1 := by
  by_contra! hgt
  have hn : n ≤ S.card := by omega
  have hadj : (C.labelGraph c).Adj u v := (TopEdgeLabeling.labelGraph_adj u v).mpr ⟨huv, hc⟩
  have hSadj : ∀ w ∈ S, (C.labelGraph c).Adj u w ∧ (C.labelGraph c).Adj v w := fun w hw ↦ by
    obtain ⟨h1, h2, hc1, hc2⟩ := hS w hw
    exact ⟨(TopEdgeLabeling.labelGraph_adj u w).mpr ⟨h1, hc1⟩,
      (TopEdgeLabeling.labelGraph_adj v w).mpr ⟨h2, hc2⟩⟩
  exact hfree c ⟨Copy.bookGraphOfCommonNeighbors (C.labelGraph c) hadj hSadj hn⟩

/-- Removing a disjoint finset `A` joined in color `c` to every vertex of `R` preserves
`(bookGraph (n - A.card)).Free` on the induced `c`-graph of `R`. -/
theorem copy_bookGraph_extend {V : Type*} {t n : ℕ}
    {C : TopEdgeLabeling V (Fin t)} (hfree : ∀ c : Fin t, (bookGraph n).Free (C.labelGraph c))
    {c : Fin t} {A R : Finset V} (hdisj : Disjoint A R) (hA : A.card ≤ n)
    (hAR : ∀ x ∈ A, ∀ v ∈ R, ∃ h : x ≠ v, C.get x v h = c) :
    (bookGraph (n - A.card)).Free
      ((C.pullback (⟨Subtype.val, Subtype.val_injective⟩ : ↥R ↪ V)).labelGraph c) := by
  classical
  rintro ⟨g⟩
  let eA : Fin A.card ≃ ↥A :=
    (finCongr (Fintype.card_coe A).symm).trans (Fintype.equivFin A).symm
  let f : Fin 2 ⊕ Fin n → V := fun
    | .inl i => (g (.inl i)).1
    | .inr j => if h : j.1 < n - A.card then (g (.inr ⟨j.1, h⟩)).1
        else (eA ⟨j.1 - (n - A.card), by omega⟩).1
  have hinj : Function.Injective f := by
    rintro (i₁ | j₁) (i₂ | j₂) hEq
    · exact congrArg Sum.inl (Sum.inl.inj (g.injective (Subtype.ext hEq)))
    · dsimp [f] at hEq
      split_ifs at hEq with h2
      · exact absurd (g.injective (Subtype.ext hEq)) (by simp)
      · exact False.elim (Finset.disjoint_right.mp hdisj (g (.inl i₁)).2 (hEq ▸ (eA _).2))
    · dsimp [f] at hEq
      split_ifs at hEq with h1
      · exact absurd (g.injective (Subtype.ext hEq)) (by simp)
      · exact False.elim (Finset.disjoint_right.mp hdisj (g (.inl i₂)).2 (hEq.symm ▸ (eA _).2))
    · dsimp [f] at hEq
      by_cases h1 : j₁.1 < n - A.card <;> by_cases h2 : j₂.1 < n - A.card
      · simp only [h1, h2, ↓reduceDIte] at hEq
        have hv : (⟨j₁.1, h1⟩ : Fin (n - A.card)) = ⟨j₂.1, h2⟩ :=
          Sum.inr.inj (g.injective (Subtype.ext hEq))
        exact congrArg Sum.inr (Fin.ext (by simpa using congrArg Fin.val hv))
      · simp only [h1, h2, ↓reduceDIte] at hEq
        exact False.elim (Finset.disjoint_right.mp hdisj (g (.inr ⟨j₁.1, h1⟩)).2
          (hEq ▸ (eA _).2))
      · simp only [h1, h2, ↓reduceDIte] at hEq
        exact False.elim (Finset.disjoint_right.mp hdisj (g (.inr ⟨j₂.1, h2⟩)).2
          (hEq.symm ▸ (eA _).2))
      · simp only [h1, h2, ↓reduceDIte] at hEq
        have hv := eA.injective (Subtype.ext hEq)
        have hval := congrArg Fin.val hv
        dsimp at hval
        exact congrArg Sum.inr (Fin.ext (by omega))
  have hadj_g : ∀ u v : Fin 2 ⊕ Fin (n - A.card), (bookGraph (n - A.card)).Adj u v →
      (C.labelGraph c).Adj (g u).1 (g v).1 := by
    intro u v huv
    obtain ⟨hne, hcol⟩ := (TopEdgeLabeling.labelGraph_adj (g u) (g v)).mp (g.toHom.map_adj huv)
    exact (TopEdgeLabeling.labelGraph_adj (g u).1 (g v).1).mpr
      ⟨Subtype.val_injective.ne hne, hcol⟩
  refine hfree c ⟨⟨⟨f, ?_⟩, hinj⟩⟩
  rintro (i₁ | j₁) (i₂ | j₂) huv
  · exact hadj_g (.inl i₁) (.inl i₂) huv
  · dsimp [f]
    split_ifs with h2
    · exact hadj_g (.inl i₁) (.inr ⟨j₂.1, h2⟩) (bookGraph_adj_inl_inr i₁ _)
    · obtain ⟨hne, hc⟩ := hAR (eA _).1 (eA _).2 (g (.inl i₁)).1 (g (.inl i₁)).2
      rw [EdgeLabeling.get_comm] at hc
      exact (TopEdgeLabeling.labelGraph_adj _ _).mpr ⟨hne.symm, hc⟩
  · dsimp [f]
    split_ifs with h1
    · exact hadj_g (.inr ⟨j₁.1, h1⟩) (.inl i₂) (bookGraph_adj_inr_inl _ i₂)
    · obtain ⟨hne, hc⟩ := hAR (eA _).1 (eA _).2 (g (.inl i₂)).1 (g (.inl i₂)).2
      exact (TopEdgeLabeling.labelGraph_adj _ _).mpr ⟨hne, hc⟩
  · exact False.elim (bookGraph_adj_inr.mp huv)

/-- Every `2`-block Gallai partition has a single uniform cross-block color. -/
theorem gallaiPartition_two_cross_color {V κ : Type*} (C : TopEdgeLabeling V κ)
    {block : V → Fin 2} {c₀ c₁ : κ} {B : TopEdgeLabeling (Fin 2) (Fin 2)}
    (hP : C.IsIndexedGallaiPartition block c₀ c₁ B) :
    ∃ c : κ, ∀ {u v : V} (h : u ≠ v), block u ≠ block v → C.get u v h = c := by
  let c : κ := if B.get 0 1 (by decide) = 0 then c₀ else c₁
  have hcongr : ∀ {a₁ a₂ b₁ b₂ : Fin 2} (h₁ : a₁ ≠ b₁) (h₂ : a₂ ≠ b₂),
      a₁ = a₂ → b₁ = b₂ → B.get a₁ b₁ h₁ = B.get a₂ b₂ h₂ := fun _ _ ha hb ↦ by
    subst ha hb; rfl
  have eq2 : ∀ x : Fin 2, x = 0 ∨ x = 1 := fun x ↦ by fin_cases x <;> simp
  refine ⟨c, fun {u v} huv hb ↦ ?_⟩
  rw [hP.get_eq huv hb]
  have hB : B.get (block u) (block v) hb = B.get 0 1 (by decide) := by
    rcases eq2 (block u) with hu | hu <;> rcases eq2 (block v) with hv | hv
    · exact absurd (hu.trans hv.symm) hb
    · exact hcongr hb (by decide) hu hv
    · exact (hcongr hb (by decide) hu hv).trans (EdgeLabeling.get_comm (C := B) 0 1 (by decide))
    · exact absurd (hu.trans hv.symm) hb
  rw [hB]

end Papers.arxiv_2608_12673
