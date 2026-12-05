module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chris J Mitchell, Peter R Wild, "New upper
   bounds for the period of a negative orientable sequence", arXiv:2602.04433 (v3),
   https://arxiv.org/abs/2602.04433. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_04433.Defs

import Papers.arxiv_2602_04433.OverlapCounts
import Papers.arxiv_2602_04433.DegreeConstraints
import Papers.arxiv_2602_04433.SnsCounting
import Papers.arxiv_2602_04433.Periodic4Interactions
import Mathlib.Tactic

/-!
# Negative Orientable Sequences: Sharper Even-Alphabet Period Bounds

Direct combinatorial proofs of strictly sharper auxiliary even-alphabet period bounds
strengthening two subcases of Theorem 3.11 of Mitchell and
Wild (*New upper bounds for the period of a negative orientable sequence*, `arXiv:2602.04433v3`):

* `Papers.arxiv_2602_04433.two_mul_period_le_three_even_sharp`: strengthens Theorem 3.11(ii)
  for `n = 3` and `Even k`, establishing `(2 * m : ℤ) ≤ k^3 - 4 * k + 2` via handshaking over
  vertices of out-degree excess `B.outDegree v - H.outDegree v`.
* `Papers.arxiv_2602_04433.two_mul_period_le_odd_even_sharp`: strengthens Theorem 3.11(iv)b
  for `4 < n`, `Odd n`, and `Even k`, establishing `(2 * m : ℤ) ≤ k^n - 6 * k^((n - 1) / 2) + 12`
  via a vertex-potential flow argument on the deleted-arc set `B \ H`.

## Source correspondence

* `Better_new_NOS_bounds_final_corrected_arXiv_w_bbl.tex`:
  auxiliary strengthenings of Theorem 3.11, items `(ii)`
  (`Even k`) and `(iv)b`.

## Formalization notes

* In `arXiv:2602.04433v3`, Theorem 3.11(ii) (even `k`) and Theorem 3.11(iv)b were updated to
  `(k^3 - 2*k - 4)/2` and `(k^n - 6*k^((n-1)/2) + 4*k)/2` (proved directly from Lemma 3.10 in
  `PeriodBounds.lean`), while this module records the strictly sharper auxiliary bounds
  `two_mul_period_le_three_even_sharp` (`2*m ≤ k^3 - 4*k + 2`) and
  `two_mul_period_le_odd_even_sharp` (`2*m ≤ k^n - 6*k^((n-1)/2) + 12`).
-/

public section

namespace Papers.arxiv_2602_04433

open Finset

section DigraphSumHelpers

private lemma subgraph_outDegree_eq_spanningCoe {V : Type*} [Fintype V] {D : Digraph V}
    (H : D.Subgraph) (v : V) : H.outDegree v = H.spanningCoe.outDegree v := by
  rw [Digraph.Subgraph.outDegree_def, Digraph.outDegree_def]
  congr 1

private lemma subgraph_inDegree_eq_spanningCoe {V : Type*} [Fintype V] {D : Digraph V}
    (H : D.Subgraph) (v : V) : H.inDegree v = H.spanningCoe.inDegree v := by
  rw [Digraph.Subgraph.inDegree_def, Digraph.inDegree_def]
  congr 1

private lemma sum_subgraph_outDegree_int {V : Type*} [Fintype V] {D : Digraph V}
    (H : D.Subgraph) : ∑ v : V, (H.outDegree v : ℤ) = (H.spanningCoe.arcCount : ℤ) := by
  simp_rw [subgraph_outDegree_eq_spanningCoe]
  exact mod_cast H.spanningCoe.sum_outDegree_eq_arcCount

private lemma sum_filter_adj_sub {V : Type*} [Fintype V]
    (D : Digraph V) [DecidableRel D.Adj] (φ : V → ℤ) :
    ∑ p ∈ Finset.univ.filter (fun p : V × V ↦ D.Adj p.1 p.2), (φ p.1 - φ p.2) =
      ∑ v : V, φ v * ((D.outDegree v : ℤ) - (D.inDegree v : ℤ)) := by
  rw [Finset.sum_sub_distrib, Finset.sum_filter, Finset.sum_filter]
  have hout : ∑ p : V × V, (if D.Adj p.1 p.2 then φ p.1 else 0) =
      ∑ a : V, φ a * (D.outDegree a : ℤ) := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    dsimp only; rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
    congr 2; exact (Digraph.outDegree_eq_card_filter D a).symm
  have hin : ∑ p : V × V, (if D.Adj p.1 p.2 then φ p.2 else 0) =
      ∑ b : V, φ b * (D.inDegree b : ℤ) := by
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    dsimp only; rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
    congr 2; exact (Digraph.inDegree_eq_card_filter D b).symm
  rw [hout, hin, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun v _ ↦ (mul_sub _ _ _).symm

end DigraphSumHelpers

section ThreeEvenBound

private lemma card_leftSns_and_rightSns_two {k : ℕ} [NeZero k] (hke : Even k) :
    #{v : DeBruijnVertex (ZMod k) 2 | IsLeftSns v ∧ IsRightSns v} = 4 := by
  have hiff : ∀ v : DeBruijnVertex (ZMod k) 2, IsLeftSns v ∧ IsRightSns v ↔
      (2 : ZMod k) * v.val[0]'(by rw [v.length_val]; omega) = 0 ∧
        (2 : ZMod k) * v.val[1]'(by rw [v.length_val]; omega) = 0 := by
    intro v; constructor
    · rintro ⟨hl, hr⟩
      have h0 := hl.2 0 (by omega)
      have h1 := hr.2 1 (by omega) (by omega)
      have hv0 : v.val[2 - 2 - 0]'(by rw [v.length_val]; omega) =
          v.val[0]'(by rw [v.length_val]; omega) := rfl
      have hv1 : v.val[2 - 1]'(by rw [v.length_val]; omega) =
          v.val[1]'(by rw [v.length_val]; omega) := rfl
      rw [hv0] at h0; rw [hv1] at h1
      exact ⟨by rw [two_mul, eq_neg_iff_add_eq_zero.mp h0],
        by rw [two_mul, eq_neg_iff_add_eq_zero.mp h1]⟩
    · rintro ⟨h0, h1⟩
      refine ⟨⟨by omega, fun i hi ↦ ?_⟩, ⟨by omega, fun i hi1 hi2 ↦ ?_⟩⟩
      · obtain rfl : i = 0 := by omega
        exact (eq_neg_iff_add_eq_zero.mpr (by simpa [two_mul] using h0))
      · obtain rfl : i = 1 := by omega
        exact (eq_neg_iff_add_eq_zero.mpr (by simpa [two_mul] using h1))
  have hm : ∀ p : ZMod k × ZMod k, p ∈ twoTorsionFinset k ×ˢ twoTorsionFinset k ↔
      (2 : ZMod k) * p.1 = 0 ∧ (2 : ZMod k) * p.2 = 0 := fun p ↦ by
    simp only [Finset.mem_product, mem_twoTorsionFinset]
  have hcard := card_filter_of_left_inv (twoTorsionFinset k ×ˢ twoTorsionFinset k)
    (fun v : DeBruijnVertex (ZMod k) 2 ↦ IsLeftSns v ∧ IsRightSns v)
    (fun p ↦ mkPer 2 (fun i ↦ if i = 0 then p.1 else p.2))
    (fun v ↦ (v.val[0]'(by rw [v.length_val]; omega), v.val[1]'(by rw [v.length_val]; omega)))
    (fun p hp ↦ ⟨(hiff _).mpr (by simpa using (hm p).mp hp),
      Prod.ext (by simp) (by simp)⟩)
    fun v hv ↦ by
      have hv' := (hiff v).mp hv
      refine ⟨(hm _).mpr hv', mkPer_eq_iff.mpr fun i hi ↦ ?_⟩
      rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;> simp
  rw [hcard, Finset.card_product, card_twoTorsionFinset, ite_eq_left_iff.mpr fun h ↦ absurd hke h]

/-- Sharper auxiliary bound strengthening **Theorem 3.11(ii)** (even `k`): for `2 < k` with
`Even k`, every `IsNegOrientableSeq 3 m s` satisfies `(2 * m : ℤ) ≤ (k : ℤ) ^ 3 - 4 * k + 2`,
proved by handshaking over vertices of out-degree excess `B.outDegree v - H.outDegree v`. -/
theorem two_mul_period_le_three_even_sharp {k m : ℕ} {s : ℤ → ZMod k}
    (hk : 2 < k) (hke : Even k) (hs : IsNegOrientableSeq 3 m s) :
    (2 * m : ℤ) ≤ (k : ℤ) ^ 3 - 4 * (k : ℤ) + 2 := by
  classical
  have nz : NeZero k := ⟨by omega⟩
  have hk4 : 4 ≤ k := by obtain ⟨r, rfl⟩ := hke; omega
  let B := negDeBruijnSubgraph k 3 (by decide)
  let H := negaSeqSubgraph 3 m s hs
  have hle : H ≤ B := negaSeqSubgraph_le_negDeBruijnSubgraph 3 m s hs
  have hfinB : B.verts.Finite := by rw [negDeBruijnSubgraph_verts]; exact Set.finite_univ
  have hsumB : ∑ v : DeBruijnVertex (ZMod k) 2, (B.outDegree v : ℤ) = (k : ℤ) ^ 3 - 2 * k := by
    rw [sum_subgraph_outDegree_int, negDeBruijnSubgraph_arcCount_eq (k := k) (n := 3) (by decide)]
    have hno3 : ¬ Even (3 : ℕ) := by decide
    have hko : ¬ Odd k := Nat.not_odd_iff_even.mpr hke
    simp only [hno3, hko, ↓reduceIte, show (3 - 1) / 2 = 1 by decide, pow_one]
    have hk_le : 2 * k ≤ k ^ 3 := by
      calc 2 * k ≤ k * k := Nat.mul_le_mul_right k (by omega)
        _ ≤ k * k * k := Nat.le_mul_of_pos_right _ (by omega)
        _ = k ^ 3 := by ring
    rw [Nat.cast_sub hk_le]; push_cast; ring
  have hsumH : ∑ v : DeBruijnVertex (ZMod k) 2, (H.outDegree v : ℤ) = 2 * m := by
    rw [sum_subgraph_outDegree_int, negaSeqSubgraph_arcCount]; push_cast; ring
  have hnonneg : ∀ v : DeBruijnVertex (ZMod k) 2,
      (0 : ℤ) ≤ (B.outDegree v : ℤ) - (H.outDegree v : ℤ) := fun v ↦ by
    have := Digraph.Subgraph.outDegree_mono hle hfinB v; omega
  let S₁ : Finset (DeBruijnVertex (ZMod k) 2) :=
    Finset.univ.filter fun v ↦ IsLeftSns v ∧ ¬ IsRightSns v
  let S₂ : Finset (DeBruijnVertex (ZMod k) 2) :=
    Finset.univ.filter fun v ↦ IsUniform v ∧ IsNegasymmetric v
  have hdisj : Disjoint S₁ S₂ := Finset.disjoint_filter.mpr fun v _ ⟨hl, hnr⟩ ⟨hu, hneg⟩ ↦ by
    apply hnr
    rw [← isNegasymmetric_iff.mp hneg, isRightSns_negRevTuple_iff]
    exact (isLeftSns_of_isUniform_iff (by decide) hu).mpr hneg
  have hS1_card : S₁.card = 2 * k - 4 := by
    rw [show S₁ = Finset.univ.filter fun v : DeBruijnVertex (ZMod k) 2 ↦
        IsLeftSns v ∧ ¬ IsRightSns v from rfl, card_filter_not_eq, card_isLeftSns (by decide),
      card_leftSns_and_rightSns_two hke]
    simp [show Even (2 : ℕ) by decide, Nat.not_odd_iff_even.mpr hke]
  have hS2_card : S₂.card = 2 := by
    simpa [S₂, Nat.not_odd_iff_even.mpr hke] using
      card_isUniform_and_isNegasymmetric (k := k) (n := 2) (by decide)
  have hexcess : ∀ v ∈ S₁ ∪ S₂, (1 : ℤ) ≤ (B.outDegree v : ℤ) - (H.outDegree v : ℤ) := by
    intro v hv; rcases Finset.mem_union.mp hv with h1 | h2
    · obtain ⟨hl, hnr⟩ := (Finset.mem_filter.mp h1).2
      have hHin : H.outDegree v ≤ B.inDegree v := by
        rw [← negaSeqSubgraph_inDegree_eq_outDegree]
        exact Digraph.Subgraph.inDegree_mono hle hfinB v
      have hBin : B.inDegree v = k - 1 := by
        simpa [B, hl] using negDeBruijnSubgraph_inDegree_eq (k := k) (n := 3) (by decide) v
      have hBout : B.outDegree v = k := by
        simpa [B, hnr] using negDeBruijnSubgraph_outDegree_eq (k := k) (n := 3) (by decide) v
      omega
    · obtain ⟨hu, hneg⟩ := (Finset.mem_filter.mp h2).2
      have hevenH := (negaSeqSubgraph_even_degree_of_isNegasymmetric hs hneg).2
      have hr : IsRightSns v := by
        rw [← isNegasymmetric_iff.mp hneg, isRightSns_negRevTuple_iff]
        exact (isLeftSns_of_isUniform_iff (by decide) hu).mpr hneg
      have hBout : B.outDegree v = k - 1 := by
        simpa [B, hr] using negDeBruijnSubgraph_outDegree_eq (k := k) (n := 3) (by decide) v
      have hoddB : Odd (B.outDegree v) := by
        rw [hBout]; obtain ⟨r, rfl⟩ := hke; exact ⟨r - 1, by omega⟩
      have hlt : H.outDegree v < B.outDegree v := lt_of_le_of_ne
        (Digraph.Subgraph.outDegree_mono hle hfinB v)
        fun h ↦ Nat.not_even_iff_odd.mpr hoddB (h ▸ hevenH)
      omega
  have hsum_ge : ((S₁ ∪ S₂).card : ℤ) ≤
      ∑ v : DeBruijnVertex (ZMod k) 2, ((B.outDegree v : ℤ) - (H.outDegree v : ℤ)) := by
    calc ((S₁ ∪ S₂).card : ℤ) = ∑ _v ∈ S₁ ∪ S₂, (1 : ℤ) := by simp
      _ ≤ ∑ v ∈ S₁ ∪ S₂, ((B.outDegree v : ℤ) - (H.outDegree v : ℤ)) :=
        Finset.sum_le_sum fun v hv ↦ hexcess v hv
      _ ≤ ∑ v : DeBruijnVertex (ZMod k) 2, ((B.outDegree v : ℤ) - (H.outDegree v : ℤ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun v _ _ ↦ hnonneg v
  rw [Finset.card_union_of_disjoint hdisj, hS1_card, hS2_card, Finset.sum_sub_distrib,
    hsumB, hsumH] at hsum_ge
  have hk24 : 4 ≤ 2 * k := by omega
  have hsub_cast : ((2 * k - 4 : ℕ) : ℤ) = 2 * (k : ℤ) - 4 := by
    rw [Nat.cast_sub hk24]; push_cast; ring
  rw [Nat.cast_add, hsub_cast] at hsum_ge
  push_cast at hsum_ge
  have hk_cast : (4 : ℤ) ≤ (k : ℤ) := by exact_mod_cast hk4
  linarith

end ThreeEvenBound

section OddEvenPotentialBound

private lemma isLeftSns_and_not_isRightSns_iff_unequalDegLeft {k n : ℕ} (hk : 2 < k) (hn : 4 < n)
    (hno : Odd n) (hke : Even k) (v : DeBruijnVertex (ZMod k) (n - 1)) :
    IsLeftSns v ∧ ¬ IsRightSns v ↔ IsUnequalDegLeftVert k n v := by
  have hn0 : n % 2 ≠ 0 := by obtain ⟨r, rfl⟩ := hno; omega
  have hk0 : k % 2 = 0 := Nat.even_iff.mp hke
  rw [isUnequalDegLeftVert_def, ite_eq_right_iff.mpr fun h ↦ absurd h hn0,
    ite_eq_left_iff.mpr fun h ↦ absurd hk0 h]
  constructor
  · rintro ⟨hl, hnr⟩
    have hnu : ¬ IsUniform v := fun hu ↦ hnr <| by
      have hneg := (isLeftSns_of_isUniform_iff (by omega) hu).mp hl
      rw [← isNegasymmetric_iff.mp hneg, isRightSns_negRevTuple_iff]; exact hl
    have hna : ¬ IsAlternating v := fun ha ↦ hnr <| by
      obtain ⟨_, _, hall⟩ := isAlternating_iff_getElem.mp ha
      obtain ⟨r, rfl⟩ := hno
      have hleft0 := hl.2 0 (by omega)
      have hleft1 := hl.2 1 (by omega)
      have hhall0 := hall (2 * r + 1 - 1 - 2 - 0) (by omega)
      rw [ite_eq_left_iff.mpr fun h ↦ absurd (by omega : (2 * r + 1 - 1 - 2 - 0) % 2 = 0) h]
        at hhall0
      have hhall1 := hall (2 * r + 1 - 1 - 2 - 1) (by omega)
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h (by omega : (2 * r + 1 - 1 - 2 - 1) % 2 ≠ 0)]
        at hhall1
      have hc0 : (2 : ZMod k) * (v.val[0]'(by rw [v.length_val]; omega)) = 0 := by
        rw [hhall0] at hleft0
        rw [two_mul, eq_neg_iff_add_eq_zero.mp hleft0]
      have hc1 : (2 : ZMod k) * (v.val[1]'(by rw [v.length_val]; omega)) = 0 := by
        rw [hhall1] at hleft1
        rw [two_mul, eq_neg_iff_add_eq_zero.mp hleft1]
      refine ((isLeftSns_and_isRightSns_iff_of_odd_even (by omega) (by omega) ⟨r, rfl⟩
        hke v).mpr ⟨Or.inr ha, fun i hi ↦ ?_⟩).2
      rw [hall i hi]; split_ifs
      · exact (two_mul_eq_zero_iff_zmod (by omega) _).mp hc0 |>.imp id And.right
      · exact (two_mul_eq_zero_iff_zmod (by omega) _).mp hc1 |>.imp id And.right
    exact ⟨hnu, hna, hl⟩
  · rintro ⟨hnu, hna, hl⟩
    refine ⟨hl, fun hr ↦ ?_⟩
    exact ((isLeftSns_and_isRightSns_iff_of_odd_even (by omega) (by omega) hno
      hke v).mp ⟨hl, hr⟩).1.elim hnu hna

private lemma isRightSns_and_not_isLeftSns_iff_unequalDegRight {k n : ℕ} (hk : 2 < k) (hn : 4 < n)
    (hno : Odd n) (hke : Even k) (v : DeBruijnVertex (ZMod k) (n - 1)) :
    IsRightSns v ∧ ¬ IsLeftSns v ↔ IsUnequalDegRightVert k n v := by
  have h := isLeftSns_and_not_isRightSns_iff_unequalDegLeft hk hn hno hke (negRevTuple v)
  simpa only [isLeftSns_negRevTuple_iff, isRightSns_negRevTuple_iff,
    isUnequalDegLeftVert_negRevTuple_iff] using h

private lemma card_aIn_eq {k n : ℕ} [NeZero k] (hn : 4 < n) (hke : Even k) :
    #{v : DeBruijnVertex (ZMod k) (n - 1) | IsRightSns v ∧
      (2 : ZMod k) * (v.val[0]'(by rw [v.length_val]; omega)) ≠ 0 ∧
      ∀ (i : ℕ) (hi : i < n - 1), 1 ≤ i →
        (2 : ZMod k) * (v.val[i]'(by rw [v.length_val]; exact hi)) = 0} =
      (k - 2) * 2 ^ ((n - 1) / 2) := by
  let S₁ : Finset (ZMod k) := Finset.univ.filter fun y : ZMod k ↦ (2 : ZMod k) * y ≠ 0
  let S₂ : Finset (DeBruijnVertex (ZMod k) (n - 2)) :=
    Finset.univ.filter fun w ↦ IsNegasymmetric w ∧ ∀ x ∈ w.val, (2 : ZMod k) * x = 0
  have hm : ∀ (p : ZMod k × DeBruijnVertex (ZMod k) (n - 2)), p ∈ S₁ ×ˢ S₂ ↔
      (2 : ZMod k) * p.1 ≠ 0 ∧ IsNegasymmetric p.2 ∧ ∀ x ∈ p.2.val, (2 : ZMod k) * x = 0 := by
    intro p; simp only [S₁, S₂, Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and]
  have hcard := card_filter_of_left_inv (S₁ ×ˢ S₂)
    (fun v : DeBruijnVertex (ZMod k) (n - 1) ↦ IsRightSns v ∧
      (2 : ZMod k) * (v.val[0]'(by rw [v.length_val]; omega)) ≠ 0 ∧
      ∀ (i : ℕ) (hi : i < n - 1), 1 ≤ i →
        (2 : ZMod k) * (v.val[i]'(by rw [v.length_val]; exact hi)) = 0)
    (fun p ↦ prependVertex (by omega) p.1 p.2)
    (fun v ↦ (v.val[0]'(by rw [v.length_val]; omega), suffixVertex v))
    (fun p hp ↦ by
      obtain ⟨hp1, hneg, h2w⟩ := (hm p).mp hp
      refine ⟨⟨isRightSns_iff_isNegasymmetric_suffixVertex.mpr ⟨by omega, by simpa⟩, ?_, ?_⟩,
        Prod.ext (by simp) (suffixVertex_prependVertex _ _ _)⟩
      · simpa [prependVertex_getElem_zero] using hp1
      · intro i hi hi1
        obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
        rw [prependVertex_getElem_succ _ _ _ hi]
        exact h2w _ (List.getElem_mem _))
    (fun v ⟨hr, hv0, hvi⟩ ↦ by
      refine ⟨(hm _).mpr ⟨hv0, (isRightSns_iff_isNegasymmetric_suffixVertex.mp hr).2,
        fun x hx ↦ ?_⟩, eq_prependVertex_of_suffixVertex_eq (by omega) rfl⟩
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hx
      dsimp only at hj; rw [DeBruijnVertex.length_val] at hj
      rw [suffixVertex_getElem v (by omega)]
      exact hvi (j + 1) (by omega) (by omega))
  have hS1 : S₁.card = k - 2 := by
    have hS1_eq : S₁ = Finset.univ.filter fun y : ZMod k ↦ True ∧ ¬ ((2 : ZMod k) * y = 0) := by
      ext y; simp [S₁]
    rw [hS1_eq, card_filter_not_eq, Finset.filter_true, Finset.card_univ, ZMod.card]
    have h2 : (Finset.univ.filter fun y : ZMod k ↦ True ∧ (2 : ZMod k) * y = 0) =
        twoTorsionFinset k := by ext y; simp [mem_twoTorsionFinset]
    rw [h2, card_twoTorsionFinset, ite_eq_left_iff.mpr fun h ↦ absurd hke h]
  have hS2 : S₂.card = 2 ^ ((n - 1) / 2) := by
    rw [show S₂ = Finset.univ.filter fun w : DeBruijnVertex (ZMod k) (n - 2) ↦
        IsNegasymmetric w ∧ ∀ x ∈ w.val, (2 : ZMod k) * x = 0 from rfl,
      card_isNegasymmetric_and_two_mul_eq_zero,
      ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.not_odd_iff_even.mpr hke),
      show (n - 2 + 1) / 2 = (n - 1) / 2 by omega]
  rw [hcard, Finset.card_product, hS1, hS2]

private lemma deBruijnAdj_getElem_shift {α : Type*} {d : ℕ} (hd : 1 ≤ d)
    {a b : DeBruijnVertex α d} (hadj : DeBruijnAdj a b) {i : ℕ} (hi : i + 1 < d) :
    a.val[i + 1]'(by rw [a.length_val]; exact hi) = b.val[i]'(by rw [b.length_val]; omega) := by
  have hdt := (deBruijnAdj_iff_drop_eq_take hd).mp hadj
  have hget := congrArg (fun l : List α ↦ l[i]?) hdt
  rw [List.getElem?_eq_getElem (by simp [a.length_val]; omega),
    List.getElem?_eq_getElem (by simp [b.length_val]; omega)] at hget
  simpa using Option.some.inj hget

private lemma two_mul_neg_eq_zero {k : ℕ} {x : ZMod k} (hx : (2 : ZMod k) * x = 0) :
    (2 : ZMod k) * (-x) = 0 := by rw [mul_neg, hx, neg_zero]

private lemma two_mul_eq_zero_iff_neg_eq {k : ℕ} (x : ZMod k) :
    (2 : ZMod k) * x = 0 ↔ -x = x := by rw [two_mul, add_eq_zero_iff_neg_eq]

private lemma two_mul_neg_ne_zero {k : ℕ} {x : ZMod k} (hx : (2 : ZMod k) * x ≠ 0) :
    (2 : ZMod k) * (-x) ≠ 0 := by
  intro h; apply hx; simpa using congrArg (-·) h

/-- Sharper auxiliary bound strengthening **Theorem 3.11(iv)b**: for `2 < k`, `4 < n`, `Odd n`,
and `Even k`, every `IsNegOrientableSeq n m s` satisfies
`(2 * m : ℤ) ≤ (k : ℤ) ^ n - 6 * (k : ℤ) ^ ((n - 1) / 2) + 12`, proved via a vertex-potential
flow argument on the deleted-arc set `B \ H`. -/
theorem two_mul_period_le_odd_even_sharp {k n m : ℕ} {s : ℤ → ZMod k}
    (hk : 2 < k) (hn : 4 < n) (hno : Odd n) (hke : Even k) (hs : IsNegOrientableSeq n m s) :
    (2 * m : ℤ) ≤ (k : ℤ) ^ n - 6 * (k : ℤ) ^ ((n - 1) / 2) + 12 := by
  classical
  have nz : NeZero k := ⟨by omega⟩
  have hk4 : 4 ≤ k := by obtain ⟨r, rfl⟩ := hke; omega
  let B := negDeBruijnSubgraph k n (by omega)
  let H := negaSeqSubgraph n m s hs
  have hle : H ≤ B := negaSeqSubgraph_le_negDeBruijnSubgraph n m s hs
  let E_D : Finset (DeBruijnVertex (ZMod k) (n - 1) × DeBruijnVertex (ZMod k) (n - 1)) :=
    Finset.univ.filter fun p ↦ B.Adj p.1 p.2 ∧ ¬ H.Adj p.1 p.2
  have hED_card : (E_D.card : ℤ) + 2 * m = (k : ℤ) ^ n - 2 * (k : ℤ) ^ ((n - 1) / 2) := by
    have hsplit := Finset.card_filter_add_card_filter_not
      (s := Finset.univ.filter fun p : DeBruijnVertex (ZMod k) (n - 1) ×
        DeBruijnVertex (ZMod k) (n - 1) ↦ B.Adj p.1 p.2)
      (p := fun p ↦ H.Adj p.1 p.2)
    have hB_cnt : (Finset.univ.filter fun p : DeBruijnVertex (ZMod k) (n - 1) ×
        DeBruijnVertex (ZMod k) (n - 1) ↦ B.Adj p.1 p.2).card = B.spanningCoe.arcCount := by
      simpa [Digraph.Subgraph.spanningCoe_adj] using
        (Digraph.arcCount_eq_card_filter B.spanningCoe).symm
    have hH_cnt : (Finset.univ.filter fun p : DeBruijnVertex (ZMod k) (n - 1) ×
        DeBruijnVertex (ZMod k) (n - 1) ↦ B.Adj p.1 p.2 ∧ H.Adj p.1 p.2).card =
        H.spanningCoe.arcCount := by
      have hf : (Finset.univ.filter fun p : DeBruijnVertex (ZMod k) (n - 1) ×
            DeBruijnVertex (ZMod k) (n - 1) ↦ B.Adj p.1 p.2 ∧ H.Adj p.1 p.2) =
          Finset.univ.filter fun p ↦ H.spanningCoe.Adj p.1 p.2 := by
        ext p; simp only [Finset.mem_filter, Finset.mem_univ, true_and,
          Digraph.Subgraph.spanningCoe_adj]
        exact ⟨And.right, fun h ↦ ⟨Digraph.Subgraph.adj_mono hle h, h⟩⟩
      rw [hf, ← Digraph.arcCount_eq_card_filter H.spanningCoe]
    simp only [Finset.filter_filter] at hsplit
    rw [hH_cnt, negaSeqSubgraph_arcCount, hB_cnt,
      negDeBruijnSubgraph_arcCount_eq (by omega)] at hsplit
    have hne : ¬ Even n := Nat.not_even_iff_odd.mpr hno
    have hko : ¬ Odd k := Nat.not_odd_iff_even.mpr hke
    simp only [hne, hko, ↓reduceIte] at hsplit
    have hpow : 2 * k ^ ((n - 1) / 2) ≤ k ^ n := by
      calc 2 * k ^ ((n - 1) / 2) ≤ k * k ^ ((n - 1) / 2) := Nat.mul_le_mul_right _ (by omega)
        _ = k ^ ((n - 1) / 2 + 1) := (pow_succ' k _).symm
        _ ≤ k ^ n := Nat.pow_le_pow_right (by omega) (by omega)
    have hED_eq : E_D.card + 2 * m = k ^ n - 2 * k ^ ((n - 1) / 2) := by
      have hcard_eq : E_D.card = #{p : DeBruijnVertex (ZMod k) (n - 1) ×
          DeBruijnVertex (ZMod k) (n - 1) | B.Adj p.1 p.2 ∧ ¬ H.Adj p.1 p.2} := by
        congr 1
      rw [hcard_eq, add_comm]
      exact hsplit
    have hz := congrArg (Nat.cast (R := ℤ)) hED_eq
    rw [Nat.cast_add, Nat.cast_sub hpow] at hz
    push_cast at hz ⊢; exact hz
  let Uout : Finset (DeBruijnVertex (ZMod k) (n - 1)) :=
    Finset.univ.filter fun v ↦ IsLeftSns v ∧ ¬ IsRightSns v
  let Uin : Finset (DeBruijnVertex (ZMod k) (n - 1)) :=
    Finset.univ.filter fun v ↦ IsRightSns v ∧ ¬ IsLeftSns v
  let T : Finset (DeBruijnVertex (ZMod k) (n - 1)) :=
    Uout.filter fun a ↦ ∃ b ∈ Uin, B.Adj a b
  let A_in : Finset (DeBruijnVertex (ZMod k) (n - 1)) :=
    Finset.univ.filter fun v ↦ IsRightSns v ∧
      (2 : ZMod k) * (v.val[0]'(by rw [v.length_val]; omega)) ≠ 0 ∧
      ∀ (i : ℕ) (hi : i < n - 1), 1 ≤ i →
        (2 : ZMod k) * (v.val[i]'(by rw [v.length_val]; exact hi)) = 0
  let PredA : Finset (DeBruijnVertex (ZMod k) (n - 1)) :=
    Finset.univ.filter fun w ↦ ∃ v ∈ A_in, DeBruijnAdj w v
  have hAin_sub : A_in ⊆ Uin := by
    intro v hv
    obtain ⟨hr, hv0, hvi⟩ := (Finset.mem_filter.mp hv).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr, fun hl ↦ hv0 ?_⟩
    have h0 := hl.2 0 (by omega)
    have hlast := hvi (n - 1 - 2 - 0) (by omega) (by omega)
    rw [h0]; exact two_mul_neg_eq_zero hlast
  have hPred_coords : ∀ w ∈ PredA,
      (2 : ZMod k) * (w.val[1]'(by rw [w.length_val]; omega)) ≠ 0 ∧
      ∀ (j : ℕ) (hj₁ : 2 ≤ j) (hj₂ : j < n - 1),
        (2 : ZMod k) * (w.val[j]'(by rw [w.length_val]; exact hj₂)) = 0 := by
    intro w hw
    obtain ⟨v, hvA, hadj⟩ := (Finset.mem_filter.mp hw).2
    obtain ⟨_, hv0, hvi⟩ := (Finset.mem_filter.mp hvA).2
    refine ⟨?_, fun j hj1 hj2 ↦ ?_⟩
    · rwa [deBruijnAdj_getElem_shift (by omega) hadj (i := 0) (by omega)]
    · obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
      rw [deBruijnAdj_getElem_shift (by omega) hadj hj2]
      exact hvi i (by omega) (by omega)
  have hPred_not_left : ∀ w ∈ PredA, ¬ IsLeftSns w := fun w hw hl ↦ by
    obtain ⟨hw1, hwj⟩ := hPred_coords w hw
    have h1 := hl.2 1 (by omega)
    have hn57 : n = 5 ∨ 7 ≤ n := by obtain ⟨r, rfl⟩ := hno; omega
    rcases hn57 with rfl | hn7
    · have h1' : w.val[1]'(by rw [w.length_val]; omega) =
          -(w.val[1]'(by rw [w.length_val]; omega)) := h1
      exact hw1 (by rw [two_mul, eq_neg_iff_add_eq_zero.mp h1'])
    · exact hw1 (by rw [h1]; exact two_mul_neg_eq_zero (hwj (n - 1 - 2 - 1) (by omega) (by omega)))
  have hPred_not_right : ∀ w ∈ PredA, ¬ IsRightSns w := fun w hw hr ↦ by
    obtain ⟨hw1, hwj⟩ := hPred_coords w hw
    have h1 := hr.2 1 (by omega) (by omega)
    exact hw1 (by rw [h1]; exact two_mul_neg_eq_zero (hwj (n - 1 - 1) (by omega) (by omega)))
  let φ : DeBruijnVertex (ZMod k) (n - 1) → ℤ := fun v ↦
    if v ∈ Uout \ T then 1 else if v ∈ A_in then -2 else if v ∈ Uin ∪ PredA then -1 else 0
  have hphi_Uout : ∀ v ∈ Uout, φ v = if v ∈ T then 0 else 1 := fun v hv ↦ by
    have hni : v ∉ Uin := fun hi ↦ (Finset.mem_filter.mp hi).2.2 (Finset.mem_filter.mp hv).2.1
    have hnA : v ∉ A_in := fun hA ↦ hni (hAin_sub hA)
    have hnP : v ∉ PredA := fun hP ↦ hPred_not_left v hP (Finset.mem_filter.mp hv).2.1
    dsimp only [φ]
    by_cases hT : v ∈ T
    · simp [hT, hni, hnA, hnP]
    · simp [Finset.mem_sdiff.mpr ⟨hv, hT⟩, hT]
  have hphi_Uin : ∀ v ∈ Uin, φ v = if v ∈ A_in then -2 else -1 := fun v hv ↦ by
    have hno : v ∉ Uout := fun ho ↦ (Finset.mem_filter.mp ho).2.2 (Finset.mem_filter.mp hv).2.1
    dsimp only [φ]
    by_cases hA : v ∈ A_in
    · simp [Finset.mem_sdiff, hno, hA]
    · simp [Finset.mem_sdiff, hno, hA, hv]
  have hphi_edge : ∀ a b : DeBruijnVertex (ZMod k) (n - 1), B.Adj a b → φ a - φ b ≤ 1 := by
    intro a b hadj
    obtain ⟨hadjD, _⟩ := (negDeBruijnSubgraph_adj k n (by omega) a b).mp hadj
    by_cases hbA : b ∈ A_in
    · have haP : a ∈ PredA := Finset.mem_filter.mpr ⟨Finset.mem_univ _, b, hbA, hadjD⟩
      have ha_no : a ∉ Uout \ T := fun h ↦
        hPred_not_left a haP (Finset.mem_filter.mp (Finset.mem_sdiff.mp h).1).2.1
      have ha_nA : a ∉ A_in := fun h ↦
        hPred_not_right a haP (Finset.mem_filter.mp (hAin_sub h)).2.1
      have ha_val : φ a = -1 := by dsimp only [φ]; simp [ha_no, ha_nA, haP]
      have hb_val : φ b = -2 := by
        rw [hphi_Uin b (hAin_sub hbA), ite_eq_left_iff.mpr fun h ↦ absurd hbA h]
      omega
    · by_cases haOT : a ∈ Uout \ T
      · have haO : a ∈ Uout := (Finset.mem_sdiff.mp haOT).1
        have haT : a ∉ T := (Finset.mem_sdiff.mp haOT).2
        have hbI : b ∉ Uin := fun hbI ↦ haT (Finset.mem_filter.mpr ⟨haO, b, hbI, hadj⟩)
        have hbP : b ∉ PredA := fun hbP ↦ by
          obtain ⟨hb1, hbj⟩ := hPred_coords b hbP
          have ha2 : (2 : ZMod k) * (a.val[2]'(by rw [a.length_val]; omega)) ≠ 0 := by
            rwa [deBruijnAdj_getElem_shift (by omega) hadjD (i := 1) (by omega)]
          have haj : ∀ r (hr1 : 3 ≤ r) (hr2 : r < n - 1),
              (2 : ZMod k) * (a.val[r]'(by rw [a.length_val]; exact hr2)) = 0 := fun r hr1 hr2 ↦ by
            obtain ⟨i, rfl⟩ : ∃ i, r = i + 1 := ⟨r - 1, by omega⟩
            rw [deBruijnAdj_getElem_shift (by omega) hadjD hr2]
            exact hbj i (by omega) (by omega)
          have hla := (Finset.mem_filter.mp haO).2.1
          have hn57 : n = 5 ∨ 7 ≤ n := by obtain ⟨r, rfl⟩ := hno; omega
          rcases hn57 with rfl | hn7
          · let b' : DeBruijnVertex (ZMod k) (5 - 1) :=
              appendVertex (by omega) (suffixVertex a) (a.val[0]'(by rw [a.length_val]; omega))
            have h02 : a.val[0]'(by rw [a.length_val]; omega) =
                -(a.val[2]'(by rw [a.length_val]; omega)) := hla.2 0 (by omega)
            have ha1 : (2 : ZMod k) * (a.val[1]'(by rw [a.length_val]; omega)) = 0 := by
              have h11 : a.val[1]'(by rw [a.length_val]; omega) =
                  -(a.val[1]'(by rw [a.length_val]; omega)) := hla.2 1 (by omega)
              rw [two_mul, eq_neg_iff_add_eq_zero.mp h11]
            have ha3 : (2 : ZMod k) * (a.val[3]'(by rw [a.length_val]; omega)) = 0 :=
              haj 3 (by decide) (by decide)
            have hadj' : DeBruijnAdj a b' := by
              rw [deBruijnAdj_iff_drop_eq_take (by decide)]
              simp [b', appendVertex_val, suffixVertex_val, a.length_val]
            have hB' : B.Adj a b' :=
              (negDeBruijnSubgraph_adj k 5 (by decide) a b').mpr ⟨hadj', fun hneg ↦ by
                have hg0 := (isNegasymmetric_iff_forall_getElem.mp hneg) 0 (by decide)
                have hu0 : (mkOfPrefixSuffix (by decide) a b').val[0]'(by
                    rw [DeBruijnVertex.length_val]; omega) =
                    a.val[0]'(by rw [a.length_val]; omega) := by
                  rw [← prefixVertex_getElem _ (by decide)]
                  exact congrArg (fun v : DeBruijnVertex (ZMod k) (5 - 1) ↦
                    v.val[0]'(by rw [v.length_val]; omega))
                    (prefixVertex_mkOfPrefixSuffix (by decide) hadj')
                have hu4 : (mkOfPrefixSuffix (by decide) a b').val[4]'(by
                    rw [DeBruijnVertex.length_val]; omega) =
                    a.val[0]'(by rw [a.length_val]; omega) := by
                  rw [← suffixVertex_getElem _ (i := 3) (by decide)]
                  have hsub := congrArg (fun v : DeBruijnVertex (ZMod k) (5 - 1) ↦
                    v.val[3]'(by rw [v.length_val]; omega))
                    (suffixVertex_mkOfPrefixSuffix (by decide) a b')
                  exact hsub.trans (appendVertex_getElem_last (by omega) _ _)
                rw [hu0, hu4] at hg0
                exact (two_mul_neg_ne_zero ha2)
                  (by rw [← h02, two_mul, eq_neg_iff_add_eq_zero.mp hg0])⟩
            have hb1' : b'.val[1]'(by rw [b'.length_val]; omega) =
                a.val[2]'(by rw [a.length_val]; omega) := by
              rw [appendVertex_getElem_lt _ _ _ (by decide), suffixVertex_getElem a (by decide)]
            have hb2' : b'.val[2]'(by rw [b'.length_val]; omega) =
                a.val[3]'(by rw [a.length_val]; omega) := by
              rw [appendVertex_getElem_lt _ _ _ (by decide), suffixVertex_getElem a (by decide)]
            have hb3' : b'.val[3]'(by rw [b'.length_val]; omega) =
                a.val[0]'(by rw [a.length_val]; omega) :=
              appendVertex_getElem_last (by omega) _ _
            have hb'R : IsRightSns b' := by
              refine ⟨by decide, fun i hi1 hi2 ↦ ?_⟩
              rcases (by omega : i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl
              · rw [hb1', hb3', h02, neg_neg]
              · have ha3' : a.val[3]'(by rw [a.length_val]; omega) =
                    -(a.val[3]'(by rw [a.length_val]; omega)) :=
                  ((two_mul_eq_zero_iff_neg_eq _).mp ha3).symm
                have hb22 : b'.val[5 - 1 - 2]'(by rw [b'.length_val]; omega) =
                    b'.val[2]'(by rw [b'.length_val]; omega) := rfl
                rw [hb22, hb2']; exact ha3'
              · have hb31 : b'.val[5 - 1 - 3]'(by rw [b'.length_val]; omega) =
                    b'.val[1]'(by rw [b'.length_val]; omega) := rfl
                rw [hb31, hb3', hb1']; exact h02
            have hb'L : ¬ IsLeftSns b' := fun hl' ↦ ha2 <| by
              have h1 := hl'.2 1 (by decide)
              have hb11 : b'.val[5 - 1 - 2 - 1]'(by rw [b'.length_val]; omega) =
                  b'.val[1]'(by rw [b'.length_val]; omega) := rfl
              rw [hb11, hb1'] at h1
              rw [two_mul, eq_neg_iff_add_eq_zero.mp h1]
            exact haT (Finset.mem_filter.mpr ⟨haO, b',
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb'R, hb'L⟩, hB'⟩)
          · have h2 := hla.2 2 (by omega)
            have ha_other : (2 : ZMod k) * (a.val[n - 1 - 2 - 2]'(by
                rw [a.length_val]; omega)) = 0 := by
              have hn79 : n = 7 ∨ 9 ≤ n := by obtain ⟨r, rfl⟩ := hno; omega
              rcases hn79 with rfl | hn9
              · have h2' : a.val[7 - 1 - 2 - 2]'(by rw [a.length_val]; omega) =
                    -(a.val[7 - 1 - 2 - 2]'(by rw [a.length_val]; omega)) := h2
                rw [two_mul, eq_neg_iff_add_eq_zero.mp h2']
              · exact haj (n - 1 - 2 - 2) (by omega) (by omega)
            exact ha2 (by rw [h2]; exact two_mul_neg_eq_zero ha_other)
        have hb_val : 0 ≤ φ b := by
          dsimp only [φ]
          by_cases hbOT : b ∈ Uout \ T
          · simp [hbOT]
          · simp [hbOT, hbA, hbI, hbP]
        have ha_val : φ a = 1 := by
          dsimp only [φ]
          exact ite_eq_left_iff.mpr fun h ↦ absurd haOT h
        omega
      · have ha_le : φ a ≤ 0 := by
          dsimp only [φ]
          by_cases haA : a ∈ A_in <;> by_cases haU : a ∈ Uin ∪ PredA <;>
            simp [haOT, haA, haU]
        have hb_ge : -1 ≤ φ b := by
          dsimp only [φ]
          by_cases hbOT : b ∈ Uout \ T <;> by_cases hbU : b ∈ Uin ∪ PredA <;>
            simp [hbOT, hbA, hbU]
        omega
  have hsum_ED : ∑ p ∈ E_D, (φ p.1 - φ p.2) =
      ((Uout \ T).card : ℤ) + (Uin.card : ℤ) + (A_in.card : ℤ) := by
    have hsplit_sum : ∑ p ∈ E_D, (φ p.1 - φ p.2) =
        ∑ p ∈ Finset.univ.filter (fun p : DeBruijnVertex (ZMod k) (n - 1) ×
          DeBruijnVertex (ZMod k) (n - 1) ↦ B.Adj p.1 p.2), (φ p.1 - φ p.2) -
        ∑ p ∈ Finset.univ.filter (fun p : DeBruijnVertex (ZMod k) (n - 1) ×
          DeBruijnVertex (ZMod k) (n - 1) ↦ H.Adj p.1 p.2), (φ p.1 - φ p.2) := by
      have h1 := Finset.sum_filter_add_sum_filter_not
        (s := Finset.univ.filter fun p : DeBruijnVertex (ZMod k) (n - 1) ×
          DeBruijnVertex (ZMod k) (n - 1) ↦ B.Adj p.1 p.2)
        (p := fun p ↦ H.Adj p.1 p.2) (f := fun p ↦ φ p.1 - φ p.2)
      simp only [Finset.filter_filter] at h1
      have hH_eq : (Finset.univ.filter fun p : DeBruijnVertex (ZMod k) (n - 1) ×
            DeBruijnVertex (ZMod k) (n - 1) ↦ B.Adj p.1 p.2 ∧ H.Adj p.1 p.2) =
          Finset.univ.filter fun p ↦ H.Adj p.1 p.2 := by
        ext p; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨And.right, fun h ↦ ⟨Digraph.Subgraph.adj_mono hle h, h⟩⟩
      have hED_sum : ∑ p ∈ Finset.univ.filter (fun p : DeBruijnVertex (ZMod k) (n - 1) ×
            DeBruijnVertex (ZMod k) (n - 1) ↦ B.Adj p.1 p.2 ∧ ¬ H.Adj p.1 p.2),
            (φ p.1 - φ p.2) = ∑ p ∈ E_D, (φ p.1 - φ p.2) := by
        congr 1
      rw [hH_eq, hED_sum] at h1
      omega
    have hH_zero : ∑ p ∈ Finset.univ.filter (fun p : DeBruijnVertex (ZMod k) (n - 1) ×
        DeBruijnVertex (ZMod k) (n - 1) ↦ H.Adj p.1 p.2), (φ p.1 - φ p.2) = 0 := by
      have hf := sum_filter_adj_sub H.spanningCoe φ
      simp only [Digraph.Subgraph.spanningCoe_adj] at hf
      rw [hf]
      refine Finset.sum_eq_zero fun v _ ↦ ?_
      rw [← subgraph_outDegree_eq_spanningCoe, ← subgraph_inDegree_eq_spanningCoe,
        negaSeqSubgraph_inDegree_eq_outDegree, sub_self, mul_zero]
    have hB_sum : ∑ p ∈ Finset.univ.filter (fun p : DeBruijnVertex (ZMod k) (n - 1) ×
          DeBruijnVertex (ZMod k) (n - 1) ↦ B.Adj p.1 p.2), (φ p.1 - φ p.2) =
        ∑ v ∈ Uout, φ v - ∑ v ∈ Uin, φ v := by
      have hf := sum_filter_adj_sub B.spanningCoe φ
      simp only [Digraph.Subgraph.spanningCoe_adj] at hf
      rw [hf]
      have hdisjUI : Disjoint Uout Uin := Finset.disjoint_filter.mpr fun v _ ho hi ↦ ho.2 hi.1
      have hk1 : ((k - 1 : ℕ) : ℤ) = (k : ℤ) - 1 := by
        rw [Nat.cast_sub (by omega)]; push_cast; ring
      have hterm : ∀ v : DeBruijnVertex (ZMod k) (n - 1),
          φ v * ((B.spanningCoe.outDegree v : ℤ) - (B.spanningCoe.inDegree v : ℤ)) =
            if v ∈ Uout then φ v else if v ∈ Uin then -φ v else 0 := fun v ↦ by
        rw [← subgraph_outDegree_eq_spanningCoe, ← subgraph_inDegree_eq_spanningCoe,
          negDeBruijnSubgraph_outDegree_eq (by omega) v,
          negDeBruijnSubgraph_inDegree_eq (by omega) v]
        by_cases hl : IsLeftSns v <;> by_cases hr : IsRightSns v <;>
          simp [Uout, Uin, hl, hr, hk1]
      simp_rw [hterm]
      rw [← Finset.sum_sdiff (Finset.subset_univ Uout)]
      have hUout_term : ∑ x ∈ Uout, (if x ∈ Uout then φ x else if x ∈ Uin then -φ x else 0) =
          ∑ v ∈ Uout, φ v :=
        Finset.sum_congr rfl fun x hx ↦ ite_eq_left_iff.mpr fun h ↦ absurd hx h
      have hRest_term : ∑ x ∈ Finset.univ \ Uout,
          (if x ∈ Uout then φ x else if x ∈ Uin then -φ x else 0) = -∑ v ∈ Uin, φ v := by
        have hsubI : Uin ⊆ Finset.univ \ Uout := fun x hx ↦
          Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, Finset.disjoint_right.mp hdisjUI hx⟩
        rw [← Finset.sum_sdiff hsubI]
        have h1 : ∑ x ∈ Uin, (if x ∈ Uout then φ x else if x ∈ Uin then -φ x else 0) =
            -∑ v ∈ Uin, φ v := by
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun x hx ↦ ?_
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h (Finset.disjoint_right.mp hdisjUI hx),
            ite_eq_left_iff.mpr fun h ↦ absurd hx h]
        have h2 : ∑ x ∈ (Finset.univ \ Uout) \ Uin,
            (if x ∈ Uout then φ x else if x ∈ Uin then -φ x else 0) = 0 :=
          Finset.sum_eq_zero fun x hx ↦ by
            have hx' := Finset.mem_sdiff.mp hx
            have hx1 := (Finset.mem_sdiff.mp hx'.1).2
            rw [ite_eq_right_iff.mpr fun h ↦ absurd h hx1,
              ite_eq_right_iff.mpr fun h ↦ absurd h hx'.2]
        rw [h2, h1, zero_add]
      rw [hRest_term, hUout_term]; ring
    rw [hsplit_sum, hH_zero, sub_zero, hB_sum]
    have hT_sub : T ⊆ Uout := Finset.filter_subset _ _
    have hO_sum : ∑ v ∈ Uout, φ v = ((Uout \ T).card : ℤ) := by
      rw [Finset.sum_congr rfl hphi_Uout, ← Finset.sum_sdiff hT_sub]
      have h1 : ∑ x ∈ Uout \ T, (if x ∈ T then (0 : ℤ) else 1) = ((Uout \ T).card : ℤ) := by
        trans ∑ _x ∈ Uout \ T, (1 : ℤ)
        · refine Finset.sum_congr rfl fun x hx ↦
            ite_eq_right_iff.mpr fun h ↦ absurd h (Finset.mem_sdiff.mp hx).2
        · simp
      have h2 : ∑ x ∈ T, (if x ∈ T then (0 : ℤ) else 1) = 0 :=
        Finset.sum_eq_zero fun x hx ↦ ite_eq_left_iff.mpr fun h ↦ absurd hx h
      rw [h1, h2, add_zero]
    have hI_sum : ∑ v ∈ Uin, φ v = -((Uin.card : ℤ) + (A_in.card : ℤ)) := by
      rw [Finset.sum_congr rfl hphi_Uin, ← Finset.sum_sdiff hAin_sub]
      have h1 : ∑ x ∈ Uin \ A_in, (if x ∈ A_in then (-2 : ℤ) else -1) =
          -((Uin \ A_in).card : ℤ) := by
        trans ∑ _x ∈ Uin \ A_in, (-1 : ℤ)
        · refine Finset.sum_congr rfl fun x hx ↦
            ite_eq_right_iff.mpr fun h ↦ absurd h (Finset.mem_sdiff.mp hx).2
        · simp
      have h2 : ∑ x ∈ A_in, (if x ∈ A_in then (-2 : ℤ) else -1) = -2 * (A_in.card : ℤ) := by
        trans ∑ _x ∈ A_in, (-2 : ℤ)
        · refine Finset.sum_congr rfl fun x hx ↦ ite_eq_left_iff.mpr fun h ↦ absurd hx h
        · simp [mul_comm]
      rw [h1, h2, Finset.card_sdiff_of_subset hAin_sub, Nat.cast_sub (Finset.card_le_card hAin_sub)]
      ring
    rw [hO_sum, hI_sum]; ring
  have hUout_card : Uout.card = 2 * k ^ ((n - 1) / 2) - 4 := by
    have hf : Uout = Finset.univ.filter fun v ↦ IsUnequalDegLeftVert k n v := by
      ext v; simp only [Uout, Finset.mem_filter, Finset.mem_univ, true_and]
      exact isLeftSns_and_not_isRightSns_iff_unequalDegLeft hk hn hno hke v
    rw [hf, ← uOutVertCount_def, uOutVertCount_eq (by omega)]
    simp [Nat.not_even_iff_odd.mpr hno, Nat.not_odd_iff_even.mpr hke]
  have hUin_card : Uin.card = 2 * k ^ ((n - 1) / 2) - 4 := by
    have hf : Uin = Finset.univ.filter fun v ↦ IsUnequalDegRightVert k n v := by
      ext v; simp only [Uin, Finset.mem_filter, Finset.mem_univ, true_and]
      exact isRightSns_and_not_isLeftSns_iff_unequalDegRight hk hn hno hke v
    rw [hf, ← uInVertCount_def, uInVertCount_eq_uOutVertCount, uOutVertCount_eq (by omega)]
    simp [Nat.not_even_iff_odd.mpr hno, Nat.not_odd_iff_even.mpr hke]
  have hT_le : T.card ≤ 4 * k - 4 := by
    let S_UU := Finset.univ.filter fun u : DeBruijnVertex (ZMod k) n ↦ ¬ IsNegasymmetric u ∧
      IsUnequalDegLeftVert k n (prefixVertex u) ∧ IsUnequalDegRightVert k n (suffixVertex u)
    have hS_UU : S_UU.card = 4 * k - 4 := by
      rw [show S_UU.card = maxUUInter k n from rfl, maxUUInter_eq (by omega)]
      simp [Nat.not_even_iff_odd.mpr hno, Nat.not_odd_iff_even.mpr hke]
    rw [← hS_UU]
    have hmap : ∀ a ∈ T, ∃ u ∈ S_UU, prefixVertex u = a := by
      intro a ha
      obtain ⟨haO, b, hbI, hadj⟩ := Finset.mem_filter.mp ha
      obtain ⟨hadjD, hadjN⟩ := (negDeBruijnSubgraph_adj k n (by omega) a b).mp hadj
      let u := mkOfPrefixSuffix (by omega : 2 ≤ n) a b
      refine ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadjN, ?_, ?_⟩,
        prefixVertex_mkOfPrefixSuffix (by omega) hadjD⟩
      · rw [prefixVertex_mkOfPrefixSuffix (by omega) hadjD]
        exact (isLeftSns_and_not_isRightSns_iff_unequalDegLeft hk hn hno hke a).mp
          (Finset.mem_filter.mp haO).2
      · rw [suffixVertex_mkOfPrefixSuffix (by omega) a b]
        exact (isRightSns_and_not_isLeftSns_iff_unequalDegRight hk hn hno hke b).mp
          (Finset.mem_filter.mp hbI).2
    let f : DeBruijnVertex (ZMod k) (n - 1) → DeBruijnVertex (ZMod k) n := fun a ↦
      if ha : a ∈ T then Classical.choose (hmap a ha)
      else DeBruijnVertex.mk (List.replicate n 0) (by simp)
    have hf_spec : ∀ a (ha : a ∈ T), f a ∈ S_UU ∧ prefixVertex (f a) = a := fun a ha ↦ by
      dsimp only [f]
      split_ifs
      exact Classical.choose_spec (hmap a ha)
    refine Finset.card_le_card_of_injOn f (fun a ha ↦ (hf_spec a ha).1)
      fun a₁ ha₁ a₂ ha₂ heq ↦ ?_
    rw [← (hf_spec a₁ ha₁).2, ← (hf_spec a₂ ha₂).2, heq]
  have hAin_ge : 4 * k - 8 ≤ A_in.card := by
    rw [show A_in.card = (k - 2) * 2 ^ ((n - 1) / 2) from card_aIn_eq hn hke]
    have hpow4 : 4 ≤ 2 ^ ((n - 1) / 2) := by
      calc (4 : ℕ) = 2 ^ 2 := by decide
        _ ≤ 2 ^ ((n - 1) / 2) := Nat.pow_le_pow_right (by decide) (by omega)
    calc 4 * k - 8 = (k - 2) * 4 := by omega
      _ ≤ (k - 2) * 2 ^ ((n - 1) / 2) := Nat.mul_le_mul_left _ hpow4
  have hED_ge : ((Uout \ T).card : ℤ) + (Uin.card : ℤ) + (A_in.card : ℤ) ≤ (E_D.card : ℤ) := by
    rw [← hsum_ED]
    calc ∑ p ∈ E_D, (φ p.1 - φ p.2) ≤ ∑ _p ∈ E_D, (1 : ℤ) :=
        Finset.sum_le_sum fun p hp ↦ hphi_edge p.1 p.2 (Finset.mem_filter.mp hp).2.1
      _ = (E_D.card : ℤ) := by simp
  have hT_sub : T ⊆ Uout := Finset.filter_subset _ _
  have hsdiff : ((Uout \ T).card : ℤ) = (Uout.card : ℤ) - (T.card : ℤ) := by
    rw [Finset.card_sdiff_of_subset hT_sub, Nat.cast_sub (Finset.card_le_card hT_sub)]
  have hpow4 : 4 ≤ k ^ ((n - 1) / 2) := by
    calc 4 ≤ k := hk4
      _ = k ^ 1 := (pow_one k).symm
      _ ≤ k ^ ((n - 1) / 2) := Nat.pow_le_pow_right (by omega) (by omega)
  have hUout_z : (Uout.card : ℤ) = 2 * (k : ℤ) ^ ((n - 1) / 2) - 4 := by
    rw [hUout_card, Nat.cast_sub (by omega)]; push_cast; ring
  have hUin_z : (Uin.card : ℤ) = 2 * (k : ℤ) ^ ((n - 1) / 2) - 4 := by
    rw [hUin_card, Nat.cast_sub (by omega)]; push_cast; ring
  have hT_z : (T.card : ℤ) ≤ 4 * (k : ℤ) - 4 := by
    have hz : (T.card : ℤ) ≤ ((4 * k - 4 : ℕ) : ℤ) := Int.ofNat_le.mpr hT_le
    rw [Nat.cast_sub (by omega)] at hz; push_cast at hz; exact hz
  have hAin_z : 4 * (k : ℤ) - 8 ≤ (A_in.card : ℤ) := by
    have hz : ((4 * k - 8 : ℕ) : ℤ) ≤ (A_in.card : ℤ) := Int.ofNat_le.mpr hAin_ge
    rw [Nat.cast_sub (by omega)] at hz; push_cast at hz; exact hz
  have hk_z : (4 : ℤ) ≤ (k : ℤ) := by exact_mod_cast hk4
  rw [hsdiff, hUout_z, hUin_z] at hED_ge
  linarith

end OddEvenPotentialBound

end Papers.arxiv_2602_04433
