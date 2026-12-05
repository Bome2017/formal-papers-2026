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
import Papers.arxiv_2602_04433.HighLevelBound
import Papers.arxiv_2602_04433.SnsCounting
import Papers.arxiv_2602_04433.DeBruijnSubgraph
import Papers.arxiv_2602_04433.DegreeConstraints
import Papers.arxiv_2602_04433.ConstraintInteractions
import Mathlib.Tactic

/-!
# Negative Orientable Sequences: Period Upper Bounds (Theorem 3.11)

Complete proof of Theorem 3.11 of Mitchell and Wild (*New upper
bounds for the period of a negative orientable sequence*, `arXiv:2602.04433v3`) across all six
subcases (`n = 2`, `n = 3`, `n = 4`, and `n > 4` by parity of `n` and `k`), together with exact
evenness and non-truncation theorems for every numerator.

## Main declarations

* `Papers.arxiv_2602_04433.two_mul_period_le_two`,
  `Papers.arxiv_2602_04433.two_mul_period_le_three_odd`,
  `Papers.arxiv_2602_04433.two_mul_period_le_three_even`,
  `Papers.arxiv_2602_04433.two_mul_period_le_three`,
  `Papers.arxiv_2602_04433.two_mul_period_le_four`,
  `Papers.arxiv_2602_04433.two_mul_period_le_odd_odd`,
  `Papers.arxiv_2602_04433.two_mul_period_le_odd_even`,
  `Papers.arxiv_2602_04433.two_mul_period_le_even_odd`,
  `Papers.arxiv_2602_04433.two_mul_period_le_even_even`,
  `Papers.arxiv_2602_04433.two_mul_period_le_even_even_sharp`,
  `Papers.arxiv_2602_04433.two_mul_period_le_of_isNegOrientableSeq`: exact `ℤ`-valued upper bounds
  on `2 * m`
* `Papers.arxiv_2602_04433.period_le_two`, `Papers.arxiv_2602_04433.period_le_three`,
  `Papers.arxiv_2602_04433.period_le_four`, `Papers.arxiv_2602_04433.period_le_gt_four`,
  `Papers.arxiv_2602_04433.period_le_of_isNegOrientableSeq`: Theorem 3.11(i)–(iv) in `ℕ`
* `Papers.arxiv_2602_04433.even_periodBound_numerator`: exact parity (`2 ∣ numerator`) in all
  ten subcases, confirming exact halving without remainder

## Source correspondence

* `Better_new_NOS_bounds_final_corrected_arXiv_w_bbl.tex`:
  Section 3.5, `\label{theorem:new_NOS_bounds}` (Theorem 3.11, parts (i)–(iv)).

## Formalization notes

None for Theorem 3.11 in v3.
-/

public section

namespace Papers.arxiv_2602_04433

section IntegerPeriodBounds

private lemma subgraph_inDegree_eq_spanningCoe {V : Type*} [Fintype V] {D : Digraph V}
    (H : D.Subgraph) (v : V) : H.inDegree v = H.spanningCoe.inDegree v := by
  rw [Digraph.Subgraph.inDegree_def, Digraph.inDegree_def]
  congr 1

private lemma sum_subgraph_inDegree_int {V : Type*} [Fintype V] {D : Digraph V}
    (H : D.Subgraph) : ∑ v : V, (H.inDegree v : ℤ) = (H.spanningCoe.arcCount : ℤ) := by
  simp_rw [subgraph_inDegree_eq_spanningCoe]
  exact mod_cast H.spanningCoe.sum_inDegree_eq_arcCount

private lemma two_mul_period_le_high_level {k n m : ℕ} [NeZero k] (s : ℤ → ZMod k)
    (hs : IsNegOrientableSeq n m s) :
    (2 * m : ℤ) ≤
      if n = 2 then (nonNegasymCount k 2 : ℤ) - (parityVertCount k 2 : ℤ)
      else if n = 3 then
        (nonNegasymCount k 3 : ℤ) - (parityVertCount k 3 : ℤ) - (parityVertCount k 3 : ℤ) +
          (maxPPInter k 3 : ℤ)
      else if n = 4 then
        (nonNegasymCount k 4 : ℤ) - (uOutVertCount k 4 : ℤ) - (parityVertCount k 4 : ℤ)
      else
        (nonNegasymCount k n : ℤ) - (uOutVertCount k n : ℤ) - (uInVertCount k n : ℤ) -
          (parityVertCount k n : ℤ) - (parityVertCount k n : ℤ) +
          (maxUPInter k n : ℤ) + (maxPUInter k n : ℤ) + (maxUUInter k n : ℤ) +
          (maxPPInter k n : ℤ) := by
  have h := negaSeqSubgraph_arcCount_le_high_level s hs
  rw [negaSeqSubgraph_arcCount] at h
  push_cast at h ⊢
  exact h

/-- Integer form of **Theorem 3.11(i)** (`n = 2`). -/
theorem two_mul_period_le_two {k m : ℕ} {s : ℤ → ZMod k}
    (hk : 2 < k) (hs : IsNegOrientableSeq 2 m s) :
    (2 * m : ℤ) ≤ if Odd k then (k : ℤ) ^ 2 - (k : ℤ) else (k : ℤ) ^ 2 - (k : ℤ) - 2 := by
  have nz : NeZero k := ⟨by omega⟩
  have h := two_mul_period_le_high_level s hs
  simp only [↓reduceIte, nonNegasymCount_eq (k := k) (n := 2) (by decide), parityVertCount_two,
    show Even (2 : ℕ) by decide, show (2 : ℕ) / 2 = 1 by decide, pow_one] at h
  have hle : k ≤ k ^ 2 := by nlinarith
  by_cases hko : Odd k
  · simp only [hko, ↓reduceIte] at h ⊢
    rw [Nat.cast_sub hle] at h
    push_cast at h ⊢
    linarith
  · simp only [hko, ↓reduceIte] at h ⊢
    rw [Nat.cast_sub hle] at h
    push_cast at h ⊢
    linarith

private lemma card_filter_two_pair {k : ℕ} [NeZero k] (f : ZMod k → ZMod k) :
    (Finset.univ.filter fun v : DeBruijnVertex (ZMod k) 2 ↦
      v.val[0]'(by rw [v.length_val]; decide) ≠ 0 ∧
        v.val[1]'(by rw [v.length_val]; decide) =
          f (v.val[0]'(by rw [v.length_val]; decide))).card = k - 1 := by
  have hcard := card_filter_of_left_inv (Finset.univ.erase (0 : ZMod k))
    (fun v : DeBruijnVertex (ZMod k) 2 ↦
      v.val[0]'(by rw [v.length_val]; decide) ≠ 0 ∧
        v.val[1]'(by rw [v.length_val]; decide) =
          f (v.val[0]'(by rw [v.length_val]; decide)))
    (fun x ↦ mkPer 2 (fun i ↦ if i = 0 then x else f x))
    (fun v ↦ v.val[0]'(by rw [v.length_val]; decide))
    (fun x hx ↦ ⟨⟨by simpa using (Finset.mem_erase.mp hx).1, by simp⟩, by simp⟩)
    fun v ⟨hv0, hv1⟩ ↦ ⟨Finset.mem_erase.mpr ⟨hv0, Finset.mem_univ _⟩,
      mkPer_eq_iff.mpr fun i hi ↦ by
        rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;> simp [hv1]⟩
  simpa [Finset.card_erase_of_mem (Finset.mem_univ (0 : ZMod k)), ZMod.card k] using hcard

/-- Integer form of **Theorem 3.11(ii)** (`n = 3`, `Odd k`). -/
theorem two_mul_period_le_three_odd {k m : ℕ} {s : ℤ → ZMod k}
    (hk : 2 < k) (hko : Odd k) (hs : IsNegOrientableSeq 3 m s) :
    (2 * m : ℤ) ≤ (k : ℤ) ^ 3 - 3 * (k : ℤ) + 2 := by
  classical
  have nz : NeZero k := ⟨by omega⟩
  let B := negDeBruijnSubgraph k 3 (by decide)
  let H := negaSeqSubgraph 3 m s hs
  have hle : H ≤ B := negaSeqSubgraph_le_negDeBruijnSubgraph 3 m s hs
  have hfinB : B.verts.Finite := by rw [negDeBruijnSubgraph_verts]; exact Set.finite_univ
  have hsumB : ∑ v : DeBruijnVertex (ZMod k) 2, (B.inDegree v : ℤ) = (k : ℤ) ^ 3 - k := by
    rw [sum_subgraph_inDegree_int, negDeBruijnSubgraph_arcCount_eq (k := k) (n := 3) (by decide)]
    simp only [show ¬ Even (3 : ℕ) by decide, hko, ↓reduceIte,
      show (3 - 1 : ℕ) / 2 = 1 by decide, pow_one]
    have hk_le : k ≤ k ^ 3 := by
      calc k ≤ k * k := Nat.le_mul_of_pos_right k (by omega)
        _ ≤ k * k * k := Nat.le_mul_of_pos_right _ (by omega)
        _ = k ^ 3 := by ring
    rw [Nat.cast_sub hk_le, Nat.cast_pow]
  have hsumH : ∑ v : DeBruijnVertex (ZMod k) 2, (H.inDegree v : ℤ) = 2 * m := by
    rw [sum_subgraph_inDegree_int, negaSeqSubgraph_arcCount]; push_cast; ring
  have hnonneg : ∀ v : DeBruijnVertex (ZMod k) 2,
      (0 : ℤ) ≤ (B.inDegree v : ℤ) - (H.inDegree v : ℤ) := fun v ↦ by
    have := Digraph.Subgraph.inDegree_mono hle hfinB v; omega
  let S₁ : Finset (DeBruijnVertex (ZMod k) 2) :=
    Finset.univ.filter fun v ↦
      v.val[0]'(by rw [v.length_val]; decide) ≠ 0 ∧
        v.val[1]'(by rw [v.length_val]; decide) = 0
  let S₂ : Finset (DeBruijnVertex (ZMod k) 2) :=
    Finset.univ.filter fun v ↦
      v.val[0]'(by rw [v.length_val]; decide) ≠ 0 ∧
        v.val[1]'(by rw [v.length_val]; decide) =
          -(v.val[0]'(by rw [v.length_val]; decide))
  have hdisj : Disjoint S₁ S₂ := Finset.disjoint_filter.mpr fun v _ ⟨hv0, hv1⟩ ⟨_, hv1'⟩ ↦ by
    apply hv0
    have hneg0 : -(v.val[0]'(by rw [v.length_val]; decide)) = 0 := hv1'.symm.trans hv1
    exact neg_eq_zero.mp hneg0
  have hS1_card : S₁.card = k - 1 := card_filter_two_pair (k := k) (fun _ ↦ 0)
  have hS2_card : S₂.card = k - 1 := card_filter_two_pair (k := k) (fun x ↦ -x)
  have hexcess : ∀ v ∈ S₁ ∪ S₂, (1 : ℤ) ≤ (B.inDegree v : ℤ) - (H.inDegree v : ℤ) := by
    intro v hv; rcases Finset.mem_union.mp hv with h1 | h2
    · obtain ⟨hv0, hv1⟩ := (Finset.mem_filter.mp h1).2
      have hnl : ¬ IsLeftSns v := fun hl ↦ by
        have h0 := hl.2 0 (by decide)
        have hv0' : v.val[2 - 2 - 0]'(by rw [v.length_val]; decide) =
            v.val[0]'(by rw [v.length_val]; decide) := rfl
        rw [hv0'] at h0
        exact hv0 (eq_zero_of_neg_eq_self_of_odd hko h0.symm)
      have hr : IsRightSns v := ⟨by decide, fun i hi1 hi2 ↦ by
        obtain rfl : i = 1 := by omega
        have hv1' : v.val[2 - 1]'(by rw [v.length_val]; decide) =
            v.val[1]'(by rw [v.length_val]; decide) := rfl
        rw [hv1', hv1, neg_zero]⟩
      have hBin : B.inDegree v = k := by
        simpa [B, hnl] using negDeBruijnSubgraph_inDegree_eq (k := k) (n := 3) (by decide) v
      have hBout : B.outDegree v = k - 1 := by
        simpa [B, hr] using negDeBruijnSubgraph_outDegree_eq (k := k) (n := 3) (by decide) v
      have hHin : H.inDegree v ≤ B.outDegree v := by
        rw [negaSeqSubgraph_inDegree_eq_outDegree]
        exact Digraph.Subgraph.outDegree_mono hle hfinB v
      omega
    · obtain ⟨hv0, hv1⟩ := (Finset.mem_filter.mp h2).2
      have hneg : IsNegasymmetric v := isNegasymmetric_iff_forall_getElem.mpr fun i hi ↦ by
        rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
        · simp [hv1]
        · exact hv1
      have hnu : ¬ IsUniform v := fun hu ↦ by
        have h01 := hu 1 0 (by decide) (by decide)
        rw [hv1] at h01
        exact hv0 (eq_zero_of_neg_eq_self_of_odd hko h01)
      have hoddB : Odd (B.inDegree v) :=
        (negDeBruijnSubgraph_odd_degree_of_odd_k (k := k) (n := 3) (by decide) hko hneg hnu).1
      have hevenH : Even (H.inDegree v) :=
        (negaSeqSubgraph_even_degree_of_isNegasymmetric hs hneg).1
      have hlt : H.inDegree v < B.inDegree v := lt_of_le_of_ne
        (Digraph.Subgraph.inDegree_mono hle hfinB v)
        fun h ↦ Nat.not_even_iff_odd.mpr hoddB (h ▸ hevenH)
      omega
  have hsum_ge : ((S₁ ∪ S₂).card : ℤ) ≤
      ∑ v : DeBruijnVertex (ZMod k) 2, ((B.inDegree v : ℤ) - (H.inDegree v : ℤ)) := by
    calc ((S₁ ∪ S₂).card : ℤ) = ∑ _v ∈ S₁ ∪ S₂, (1 : ℤ) := by simp
      _ ≤ ∑ v ∈ S₁ ∪ S₂, ((B.inDegree v : ℤ) - (H.inDegree v : ℤ)) :=
        Finset.sum_le_sum fun v hv ↦ hexcess v hv
      _ ≤ ∑ v : DeBruijnVertex (ZMod k) 2, ((B.inDegree v : ℤ) - (H.inDegree v : ℤ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun v _ _ ↦ hnonneg v
  rw [Finset.card_union_of_disjoint hdisj, hS1_card, hS2_card, Finset.sum_sub_distrib,
    hsumB, hsumH] at hsum_ge
  have hk1 : 1 ≤ k := by omega
  rw [Nat.cast_add, Nat.cast_sub hk1] at hsum_ge
  push_cast at hsum_ge
  linarith

/-- Integer form of **Theorem 3.11(ii)** (`n = 3`, `Even k`). -/
theorem two_mul_period_le_three_even {k m : ℕ} {s : ℤ → ZMod k}
    (hk : 2 < k) (hke : Even k) (hs : IsNegOrientableSeq 3 m s) :
    (2 * m : ℤ) ≤ (k : ℤ) ^ 3 - 2 * (k : ℤ) - 4 := by
  have nz : NeZero k := ⟨by omega⟩
  have h := two_mul_period_le_high_level s hs
  have hne3 : ¬ Even (3 : ℕ) := by decide
  have hno3 : Odd (3 : ℕ) := by decide
  have hko : ¬ Odd k := Nat.not_odd_iff_even.mpr hke
  simp only [show (3 : ℕ) ≠ 2 by decide, ↓reduceIte,
    nonNegasymCount_eq (k := k) (n := 3) (by decide),
    parityVertCount_of_odd_even (k := k) (n := 3) (by decide) hno3 hke,
    maxPPInter_of_odd_even (k := k) (n := 3) (by decide) hno3 hke,
    hne3, hko, show (3 - 1 : ℕ) / 2 = 1 by decide, pow_one] at h
  have h2k : 2 * k ≤ k ^ 3 := by
    calc 2 * k ≤ k * k := Nat.mul_le_mul_right k (by omega)
      _ ≤ k * k * k := Nat.le_mul_of_pos_right _ (by omega)
      _ = k ^ 3 := by ring
  rw [Nat.cast_sub h2k] at h
  push_cast at h ⊢
  linarith

/-- Integer form of **Theorem 3.11(ii)** (`n = 3`, all `k > 2`). -/
theorem two_mul_period_le_three {k m : ℕ} {s : ℤ → ZMod k}
    (hk : 2 < k) (hs : IsNegOrientableSeq 3 m s) :
    (2 * m : ℤ) ≤
      if Odd k then (k : ℤ) ^ 3 - 3 * (k : ℤ) + 2 else (k : ℤ) ^ 3 - 2 * (k : ℤ) - 4 := by
  by_cases hko : Odd k
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hko h]
    exact two_mul_period_le_three_odd hk hko hs
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hko]
    exact two_mul_period_le_three_even hk (Nat.not_odd_iff_even.mp hko) hs

/-- Integer form of **Theorem 3.11(iii)** (`n = 4`). -/
theorem two_mul_period_le_four {k m : ℕ} {s : ℤ → ZMod k}
    (hk : 2 < k) (hs : IsNegOrientableSeq 4 m s) :
    (2 * m : ℤ) ≤
      if Odd k then (k : ℤ) ^ 4 - 2 * (k : ℤ) ^ 2 + 1
      else (k : ℤ) ^ 4 - 2 * (k : ℤ) ^ 2 + (k : ℤ) - 2 := by
  have nz : NeZero k := ⟨by omega⟩
  have h := two_mul_period_le_high_level s hs
  have hne4 : Even (4 : ℕ) := by decide
  simp only [show (4 : ℕ) ≠ 2 by decide, show (4 : ℕ) ≠ 3 by decide, ↓reduceIte,
    nonNegasymCount_eq (k := k) (n := 4) (by decide),
    uOutVertCount_eq (k := k) (n := 4) (by decide), hne4,
    show (4 : ℕ) / 2 = 2 by decide] at h
  have hle1 : k ^ 2 ≤ k ^ 4 := Nat.pow_le_pow_right (by omega) (by decide)
  have hle2 : k ≤ k ^ 2 := by nlinarith
  by_cases hko : Odd k
  · rw [parityVertCount_of_odd_k (k := k) (n := 4) (by decide) hko] at h
    simp only [show ¬ Odd (4 : ℕ) by decide, ↓reduceIte,
      show (4 - 2 : ℕ) / 2 = 1 by decide, pow_one] at h
    have hle3 : 1 ≤ k := by omega
    rw [Nat.cast_sub hle1, Nat.cast_sub hle2, Nat.cast_sub hle3] at h
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hko h]
    push_cast at h ⊢
    linarith
  · have hke : Even k := Nat.not_odd_iff_even.mp hko
    rw [parityVertCount_of_even_even (k := k) (n := 4) (by decide) hne4 hke] at h
    rw [Nat.cast_sub hle1, Nat.cast_sub hle2] at h
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hko]
    push_cast at h ⊢
    linarith

/-- Integer form of **Theorem 3.11(iv)a** (`4 < n`, `Odd n`, `Odd k`). -/
theorem two_mul_period_le_odd_odd {k n m : ℕ} {s : ℤ → ZMod k}
    (hk : 2 < k) (hn : 4 < n) (hno : Odd n) (hko : Odd k) (hs : IsNegOrientableSeq n m s) :
    (2 * m : ℤ) ≤ (k : ℤ) ^ n - 5 * (k : ℤ) ^ ((n - 1) / 2) + 4 * (k : ℤ) := by
  have nz : NeZero k := ⟨by omega⟩
  have h := two_mul_period_le_high_level s hs
  have hne : ¬ Even n := Nat.not_even_iff_odd.mpr hno
  simp only [show n ≠ 2 by omega, show n ≠ 3 by omega, show n ≠ 4 by omega, ↓reduceIte,
    nonNegasymCount_eq (k := k) (n := n) (by omega),
    uOutVertCount_eq (k := k) (n := n) (by omega), uInVertCount_eq_uOutVertCount,
    parityVertCount_of_odd_k (k := k) (n := n) (by omega) hko,
    maxUPInter_eq_maxPUInter, maxPUInter_of_odd_k (k := k) (n := n) hko (by omega),
    maxUUInter_eq (k := k) (n := n) (by omega),
    maxPPInter_of_odd_odd (k := k) (n := n) (by omega) hno hko,
    hne, hno, hko] at h
  have hle1 : k ^ ((n - 1) / 2) ≤ k ^ n := Nat.pow_le_pow_right (by omega) (by omega)
  have hle2 : 1 ≤ k ^ ((n - 1) / 2) := Nat.one_le_pow _ _ (by omega)
  have hle3 : 1 ≤ k := by omega
  rw [Nat.cast_sub hle1, Nat.cast_sub hle2, Nat.cast_sub hle3] at h
  push_cast at h ⊢
  linarith

/-- Integer form of **Theorem 3.11(iv)b** (`4 < n`, `Odd n`, `Even k`). -/
theorem two_mul_period_le_odd_even {k n m : ℕ} {s : ℤ → ZMod k}
    (hk : 2 < k) (hn : 4 < n) (hno : Odd n) (hke : Even k) (hs : IsNegOrientableSeq n m s) :
    (2 * m : ℤ) ≤ (k : ℤ) ^ n - 6 * (k : ℤ) ^ ((n - 1) / 2) + 4 * (k : ℤ) := by
  have nz : NeZero k := ⟨by omega⟩
  have h := two_mul_period_le_high_level s hs
  have hne : ¬ Even n := Nat.not_even_iff_odd.mpr hno
  have hko : ¬ Odd k := Nat.not_odd_iff_even.mpr hke
  simp only [show n ≠ 2 by omega, show n ≠ 3 by omega, show n ≠ 4 by omega, ↓reduceIte,
    nonNegasymCount_eq (k := k) (n := n) (by omega),
    uOutVertCount_eq (k := k) (n := n) (by omega), uInVertCount_eq_uOutVertCount,
    parityVertCount_of_odd_even (k := k) (n := n) (by omega) hno hke,
    maxUPInter_eq_maxPUInter, maxPUInter_of_odd_even (k := k) (n := n) (by omega) hno hke,
    maxUUInter_eq (k := k) (n := n) (by omega),
    maxPPInter_of_odd_even (k := k) (n := n) (by omega) hno hke,
    hne, hko] at h
  have hk4 : 4 ≤ k := by obtain ⟨r, rfl⟩ := hke; omega
  have hle1 : 2 * k ^ ((n - 1) / 2) ≤ k ^ n := by
    obtain ⟨r, rfl⟩ := hno
    have hexp : (2 * r + 1 - 1) / 2 = r := by omega
    rw [hexp]
    calc 2 * k ^ r ≤ k * k ^ r := Nat.mul_le_mul_right _ (by omega)
      _ = k ^ (r + 1) := (pow_succ' k r).symm
      _ ≤ k ^ (2 * r + 1) := Nat.pow_le_pow_right (by omega) (by omega)
  have hle2 : 4 ≤ 2 * k ^ ((n - 1) / 2) := by
    have h4 : 4 ≤ k ^ ((n - 1) / 2) := by
      calc 4 ≤ k := hk4
        _ = k ^ 1 := (pow_one k).symm
        _ ≤ k ^ ((n - 1) / 2) :=
          Nat.pow_le_pow_right (by omega) (by obtain ⟨r, rfl⟩ := hno; omega)
    omega
  have hle3 : 4 ≤ 4 * k := by omega
  rw [Nat.cast_sub hle1, Nat.cast_sub hle2, Nat.cast_sub hle3] at h
  push_cast at h ⊢
  linarith

/-- Integer form of **Theorem 3.11(iv)c** (`4 < n`, `Even n`, `Odd k`). -/
theorem two_mul_period_le_even_odd {k n m : ℕ} {s : ℤ → ZMod k}
    (hk : 2 < k) (hn : 4 < n) (hne : Even n) (hko : Odd k) (hs : IsNegOrientableSeq n m s) :
    (2 * m : ℤ) ≤
      (k : ℤ) ^ n - 3 * (k : ℤ) ^ (n / 2) - 2 * (k : ℤ) ^ ((n - 2) / 2) +
        (k : ℤ) ^ 2 + 3 * (k : ℤ) := by
  have nz : NeZero k := ⟨by omega⟩
  have h := two_mul_period_le_high_level s hs
  have hno : ¬ Odd n := Nat.not_odd_iff_even.mpr hne
  simp only [show n ≠ 2 by omega, show n ≠ 3 by omega, show n ≠ 4 by omega, ↓reduceIte,
    nonNegasymCount_eq (k := k) (n := n) (by omega),
    uOutVertCount_eq (k := k) (n := n) (by omega), uInVertCount_eq_uOutVertCount,
    parityVertCount_of_odd_k (k := k) (n := n) (by omega) hko,
    maxUPInter_eq_maxPUInter, maxPUInter_of_odd_k (k := k) (n := n) hko (by omega),
    maxUUInter_eq (k := k) (n := n) (by omega),
    maxPPInter_of_even (k := k) (n := n) (by omega) hne,
    hne, hno] at h
  have hle1 : k ^ (n / 2) ≤ k ^ n := Nat.pow_le_pow_right (by omega) (Nat.div_le_self n 2)
  have hle2 : k ≤ k ^ (n / 2) := by
    calc k = k ^ 1 := (pow_one k).symm
      _ ≤ k ^ (n / 2) := Nat.pow_le_pow_right (by omega) (by obtain ⟨r, rfl⟩ := hne; omega)
  have hle3 : 1 ≤ k ^ ((n - 2) / 2) := Nat.one_le_pow _ _ (by omega)
  have hle4 : 1 ≤ k := by omega
  rw [Nat.cast_sub hle1, Nat.cast_sub hle2, Nat.cast_sub hle3, Nat.cast_mul,
    Nat.cast_sub hle4] at h
  push_cast at h ⊢
  have hsq : (k : ℤ) * ((k : ℤ) - 1) = (k : ℤ) ^ 2 - (k : ℤ) := by ring
  rw [hsq] at h
  linarith

/-- Integer form of **Theorem 3.11(iv)c** (`4 < n`, `Even n`, `Even k`). -/
theorem two_mul_period_le_even_even {k n m : ℕ} {s : ℤ → ZMod k}
    (hk : 2 < k) (hn : 4 < n) (hne : Even n) (hke : Even k) (hs : IsNegOrientableSeq n m s) :
    (2 * m : ℤ) ≤ (k : ℤ) ^ n - 3 * (k : ℤ) ^ (n / 2) + (k : ℤ) ^ 2 + (k : ℤ) - 4 := by
  have nz : NeZero k := ⟨by omega⟩
  have h := two_mul_period_le_high_level s hs
  simp only [show n ≠ 2 by omega, show n ≠ 3 by omega, show n ≠ 4 by omega, ↓reduceIte,
    nonNegasymCount_eq (k := k) (n := n) (by omega),
    uOutVertCount_eq (k := k) (n := n) (by omega), uInVertCount_eq_uOutVertCount,
    parityVertCount_of_even_even (k := k) (n := n) (by omega) hne hke,
    maxUPInter_eq_maxPUInter, maxPUInter_of_even_even (k := k) (n := n) (by omega) hne hke,
    maxUUInter_eq (k := k) (n := n) (by omega),
    maxPPInter_of_even (k := k) (n := n) (by omega) hne, hne] at h
  have hle1 : k ^ (n / 2) ≤ k ^ n := Nat.pow_le_pow_right (by omega) (Nat.div_le_self n 2)
  have hle2 : k ≤ k ^ (n / 2) := by
    calc k = k ^ 1 := (pow_one k).symm
      _ ≤ k ^ (n / 2) := Nat.pow_le_pow_right (by omega) (by obtain ⟨r, rfl⟩ := hne; omega)
  have hle3 : 1 ≤ k := by omega
  rw [Nat.cast_sub hle1, Nat.cast_sub hle2, Nat.cast_mul, Nat.cast_sub hle3] at h
  push_cast at h ⊢
  have hsq : (k : ℤ) * ((k : ℤ) - 1) = (k : ℤ) ^ 2 - (k : ℤ) := by ring
  rw [hsq] at h
  linarith

/-- Alias for `two_mul_period_le_even_even` (`Theorem 3.11(iv)c` in v3 uses the `- 4` bound). -/
theorem two_mul_period_le_even_even_sharp {k n m : ℕ} {s : ℤ → ZMod k}
    (hk : 2 < k) (hn : 4 < n) (hne : Even n) (hke : Even k) (hs : IsNegOrientableSeq n m s) :
    (2 * m : ℤ) ≤ (k : ℤ) ^ n - 3 * (k : ℤ) ^ (n / 2) + (k : ℤ) ^ 2 + (k : ℤ) - 4 :=
  two_mul_period_le_even_even hk hn hne hke hs

/-- Unified integer form of **Theorem 3.11** for all `2 < k`
and `IsNegOrientableSeq n m s`. -/
theorem two_mul_period_le_of_isNegOrientableSeq {k n m : ℕ} {s : ℤ → ZMod k}
    (hk : 2 < k) (hs : IsNegOrientableSeq n m s) :
    (2 * m : ℤ) ≤
      if n = 2 then
        if Odd k then (k : ℤ) ^ 2 - (k : ℤ) else (k : ℤ) ^ 2 - (k : ℤ) - 2
      else if n = 3 then
        if Odd k then (k : ℤ) ^ 3 - 3 * (k : ℤ) + 2 else (k : ℤ) ^ 3 - 2 * (k : ℤ) - 4
      else if n = 4 then
        if Odd k then (k : ℤ) ^ 4 - 2 * (k : ℤ) ^ 2 + 1
        else (k : ℤ) ^ 4 - 2 * (k : ℤ) ^ 2 + (k : ℤ) - 2
      else if Odd n then
        if Odd k then (k : ℤ) ^ n - 5 * (k : ℤ) ^ ((n - 1) / 2) + 4 * (k : ℤ)
        else (k : ℤ) ^ n - 6 * (k : ℤ) ^ ((n - 1) / 2) + 4 * (k : ℤ)
      else if Odd k then
        (k : ℤ) ^ n - 3 * (k : ℤ) ^ (n / 2) - 2 * (k : ℤ) ^ ((n - 2) / 2) +
          (k : ℤ) ^ 2 + 3 * (k : ℤ)
      else (k : ℤ) ^ n - 3 * (k : ℤ) ^ (n / 2) + (k : ℤ) ^ 2 + (k : ℤ) - 4 := by
  have hn := hs.isNWindowSeq.one_lt_n
  by_cases hn2 : n = 2
  · subst hn2; exact two_mul_period_le_two hk hs
  · simp only [hn2, ↓reduceIte]
    by_cases hn3 : n = 3
    · subst hn3; exact two_mul_period_le_three hk hs
    · simp only [hn3, ↓reduceIte]
      by_cases hn4 : n = 4
      · subst hn4; exact two_mul_period_le_four hk hs
      · have hn4' : 4 < n := by omega
        simp only [hn4, ↓reduceIte]
        by_cases hno : Odd n
        · simp only [hno, ↓reduceIte]
          by_cases hko : Odd k
          · simp only [hko, ↓reduceIte]; exact two_mul_period_le_odd_odd hk hn4' hno hko hs
          · simp only [hko, ↓reduceIte]
            exact two_mul_period_le_odd_even hk hn4' hno (Nat.not_odd_iff_even.mp hko) hs
        · have hne : Even n := Nat.not_odd_iff_even.mp hno
          simp only [hno, ↓reduceIte]
          by_cases hko : Odd k
          · simp only [hko, ↓reduceIte]; exact two_mul_period_le_even_odd hk hn4' hne hko hs
          · simp only [hko, ↓reduceIte]
            exact two_mul_period_le_even_even hk hn4' hne (Nat.not_odd_iff_even.mp hko) hs

end IntegerPeriodBounds

section NonTruncationAndParity

private lemma five_mul_pow_le_pow {k n : ℕ} (hk : 2 < k) (hn : 4 < n) (hno : Odd n) :
    5 * k ^ ((n - 1) / 2) ≤ k ^ n := by
  obtain ⟨r, rfl⟩ := hno
  have hr2 : 2 ≤ r := by omega
  have h1 : 5 ≤ k ^ (r + 1) := by
    calc 5 ≤ 3 ^ 3 := by decide
      _ ≤ k ^ 3 := Nat.pow_le_pow_left (by omega) 3
      _ ≤ k ^ (r + 1) := Nat.pow_le_pow_right (by omega) (by omega)
  have hexp : (2 * r + 1 - 1) / 2 = r := by omega
  rw [hexp]
  calc 5 * k ^ r ≤ k ^ (r + 1) * k ^ r := Nat.mul_le_mul_right _ h1
    _ = k ^ (2 * r + 1) := by rw [← pow_add]; congr 1; omega

private lemma six_mul_pow_le_pow {k n : ℕ} (hk : 2 < k) (hke : Even k) (hn : 4 < n)
    (hno : Odd n) : 6 * k ^ ((n - 1) / 2) ≤ k ^ n := by
  obtain ⟨r, rfl⟩ := hno
  have hk4 : 4 ≤ k := by obtain ⟨c, rfl⟩ := hke; omega
  have h1 : 6 ≤ k ^ (r + 1) := by
    calc 6 ≤ 4 ^ 3 := by decide
      _ ≤ k ^ 3 := Nat.pow_le_pow_left hk4 3
      _ ≤ k ^ (r + 1) := Nat.pow_le_pow_right (by omega) (by omega)
  have hexp : (2 * r + 1 - 1) / 2 = r := by omega
  rw [hexp]
  calc 6 * k ^ r ≤ k ^ (r + 1) * k ^ r := Nat.mul_le_mul_right _ h1
    _ = k ^ (2 * r + 1) := by rw [← pow_add]; congr 1; omega

private lemma three_two_pow_le_pow {k n : ℕ} (hk : 2 < k) (hn : 4 < n) (hne : Even n) :
    3 * k ^ (n / 2) + 2 * k ^ ((n - 2) / 2) ≤ k ^ n := by
  obtain ⟨r, rfl⟩ := hne
  have hr3 : 3 ≤ r := by omega
  have hexp1 : (r + r) / 2 = r := by omega
  have hexp2 : (r + r - 2) / 2 = r - 1 := by omega
  rw [hexp1, hexp2]
  have hk_step : 2 * k ^ (r - 1) ≤ k ^ r := by
    have hr1 : r = (r - 1) + 1 := by omega
    conv_rhs => rw [hr1, pow_succ']
    exact Nat.mul_le_mul_right _ (by omega)
  have h4 : 4 ≤ k ^ r := by
    calc 4 ≤ 3 ^ 3 := by decide
      _ ≤ k ^ 3 := Nat.pow_le_pow_left (by omega) 3
      _ ≤ k ^ r := Nat.pow_le_pow_right (by omega) hr3
  calc 3 * k ^ r + 2 * k ^ (r - 1) ≤ 3 * k ^ r + k ^ r := by omega
    _ = 4 * k ^ r := by ring
    _ ≤ k ^ r * k ^ r := Nat.mul_le_mul_right _ h4
    _ = k ^ (r + r) := (pow_add k r r).symm

private lemma three_mul_pow_le_pow {k n : ℕ} (hk : 2 < k) (hn : 4 < n) (hne : Even n) :
    3 * k ^ (n / 2) ≤ k ^ n := by
  have h := three_two_pow_le_pow hk hn hne
  omega

private lemma le_div_two_of_two_mul_le_nat_cast {m N : ℕ} (h : (2 * m : ℤ) ≤ (N : ℤ)) :
    m ≤ N / 2 := by
  have hm : 2 * m ≤ N := by omega
  omega

private lemma mod2_pow_of_odd {k e : ℕ} (hko : Odd k) : (k ^ e) % 2 = 1 := by
  have hk1 : k % 2 = 1 := Nat.odd_iff.mp hko
  induction e with
  | zero => simp
  | succ e ih =>
    rw [pow_succ, Nat.mul_mod, ih, hk1]

private lemma mod2_pow_of_even {k e : ℕ} (hke : Even k) (he : 0 < e) : (k ^ e) % 2 = 0 := by
  have hk0 : k % 2 = 0 := Nat.even_iff.mp hke
  obtain ⟨d, rfl⟩ : ∃ d, e = d + 1 := ⟨e - 1, by omega⟩
  rw [pow_succ, Nat.mul_mod, hk0, mul_zero, Nat.zero_mod]

private lemma three_mul_le_cube {k : ℕ} (hk : 2 < k) : 3 * k ≤ k ^ 3 := by
  calc 3 * k ≤ k * k := Nat.mul_le_mul_right k (by omega)
    _ ≤ k * k * k := Nat.le_mul_of_pos_right _ (by omega)
    _ = k ^ 3 := by ring

private lemma two_mul_add_four_le_cube {k : ℕ} (hk4 : 4 ≤ k) : 2 * k + 4 ≤ k ^ 3 := by
  calc 2 * k + 4 ≤ 4 * k := by omega
    _ ≤ k * k := Nat.mul_le_mul_right k hk4
    _ ≤ k * k * k := Nat.le_mul_of_pos_right _ (by omega)
    _ = k ^ 3 := by ring

/-- Every numerator in **Theorem 3.11** is even when `2 < k` and `2 ≤ n`, so halving (`/ 2`)
in `ℕ` is exact with zero remainder. -/
theorem even_periodBound_numerator {k n : ℕ} (hk : 2 < k) (hn : 2 ≤ n) :
    Even (
      if n = 2 then
        if Odd k then k ^ 2 - k else k ^ 2 - k - 2
      else if n = 3 then
        if Odd k then k ^ 3 - 3 * k + 2 else k ^ 3 - 2 * k - 4
      else if n = 4 then
        if Odd k then k ^ 4 - 2 * k ^ 2 + 1 else k ^ 4 - 2 * k ^ 2 + k - 2
      else if Odd n then
        if Odd k then k ^ n - 5 * k ^ ((n - 1) / 2) + 4 * k
        else k ^ n - 6 * k ^ ((n - 1) / 2) + 4 * k
      else if Odd k then
        k ^ n - 3 * k ^ (n / 2) - 2 * k ^ ((n - 2) / 2) + k ^ 2 + 3 * k
      else k ^ n - 3 * k ^ (n / 2) + k ^ 2 + k - 4) := by
  rw [Nat.even_iff]
  by_cases hn2 : n = 2
  · subst hn2; simp only [↓reduceIte]
    have hk_le : k ≤ k ^ 2 := by nlinarith
    by_cases hko : Odd k
    · simp only [hko, ↓reduceIte]
      have hp := mod2_pow_of_odd hko (e := 2)
      have hk1 : k % 2 = 1 := Nat.odd_iff.mp hko
      omega
    · have hke := Nat.not_odd_iff_even.mp hko
      have hk4 : 4 ≤ k := by obtain ⟨r, rfl⟩ := hke; omega
      have hle2 : k + 2 ≤ k ^ 2 := by nlinarith
      simp only [hko, ↓reduceIte]
      have hp := mod2_pow_of_even hke (e := 2) (by decide)
      have hk0 : k % 2 = 0 := Nat.even_iff.mp hke
      omega
  · simp only [hn2, ↓reduceIte]
    by_cases hn3 : n = 3
    · subst hn3; simp only [↓reduceIte]
      by_cases hko : Odd k
      · have h3k := three_mul_le_cube hk
        simp only [hko, ↓reduceIte]
        have hp := mod2_pow_of_odd hko (e := 3)
        have hk1 : k % 2 = 1 := Nat.odd_iff.mp hko
        omega
      · have hke := Nat.not_odd_iff_even.mp hko
        have hk4 : 4 ≤ k := by obtain ⟨r, rfl⟩ := hke; omega
        have h2k4 := two_mul_add_four_le_cube hk4
        simp only [hko, ↓reduceIte]
        have hp := mod2_pow_of_even hke (e := 3) (by decide)
        omega
    · simp only [hn3, ↓reduceIte]
      by_cases hn4 : n = 4
      · subst hn4; simp only [↓reduceIte]
        have h2k2 : 2 * k ^ 2 ≤ k ^ 4 := by
          have hk2 : 2 ≤ k ^ 2 := by nlinarith
          calc 2 * k ^ 2 ≤ k ^ 2 * k ^ 2 := Nat.mul_le_mul_right _ hk2
            _ = k ^ 4 := by ring
        by_cases hko : Odd k
        · simp only [hko, ↓reduceIte]
          have hp := mod2_pow_of_odd hko (e := 4)
          omega
        · have hke := Nat.not_odd_iff_even.mp hko
          have hk4 : 4 ≤ k := by obtain ⟨r, rfl⟩ := hke; omega
          simp only [hko, ↓reduceIte]
          have hp := mod2_pow_of_even hke (e := 4) (by decide)
          have hp2 := mod2_pow_of_even hke (e := 2) (by decide)
          have hk0 : k % 2 = 0 := Nat.even_iff.mp hke
          omega
      · have hn4' : 4 < n := by omega
        simp only [hn4, ↓reduceIte]
        by_cases hno : Odd n
        · simp only [hno, ↓reduceIte]
          by_cases hko : Odd k
          · simp only [hko, ↓reduceIte]
            have hle := five_mul_pow_le_pow hk hn4' hno
            have hp1 := mod2_pow_of_odd hko (e := n)
            have hp2 := mod2_pow_of_odd hko (e := (n - 1) / 2)
            have hk1 : k % 2 = 1 := Nat.odd_iff.mp hko
            omega
          · have hke := Nat.not_odd_iff_even.mp hko
            simp only [hko, ↓reduceIte]
            have hle := six_mul_pow_le_pow hk hke hn4' hno
            have hp1 := mod2_pow_of_even hke (e := n) (by omega)
            have hp2 := mod2_pow_of_even hke (e := (n - 1) / 2) (by omega)
            omega
        · have hne := Nat.not_odd_iff_even.mp hno
          simp only [hno, ↓reduceIte]
          by_cases hko : Odd k
          · simp only [hko, ↓reduceIte]
            have hle := three_two_pow_le_pow hk hn4' hne
            have hp1 := mod2_pow_of_odd hko (e := n)
            have hp2 := mod2_pow_of_odd hko (e := n / 2)
            have hp3 := mod2_pow_of_odd hko (e := (n - 2) / 2)
            have hp4 := mod2_pow_of_odd hko (e := 2)
            have hk1 : k % 2 = 1 := Nat.odd_iff.mp hko
            omega
          · have hke := Nat.not_odd_iff_even.mp hko
            simp only [hko, ↓reduceIte]
            have hle := three_mul_pow_le_pow hk hn4' hne
            have hk4 : 4 ≤ k := by obtain ⟨r, rfl⟩ := hke; omega
            have hp1 := mod2_pow_of_even hke (e := n) (by omega)
            have hp2 := mod2_pow_of_even hke (e := n / 2) (by omega)
            have hp3 := mod2_pow_of_even hke (e := 2) (by decide)
            have hk0 : k % 2 = 0 := Nat.even_iff.mp hke
            omega

end NonTruncationAndParity

section Theorem3_11

/-- **Theorem 3.11(i)**: upper bound on the period of a
$k$-ary $\mathcal{NOS}_k(2)$ for `2 < k`. -/
theorem period_le_two {k m : ℕ} {s : ℤ → ZMod k}
    (hk : 2 < k) (hs : IsNegOrientableSeq 2 m s) :
    m ≤ if Odd k then (k ^ 2 - k) / 2 else (k ^ 2 - k - 2) / 2 := by
  have h := two_mul_period_le_two hk hs
  have hk_le : k ≤ k ^ 2 := by nlinarith
  by_cases hko : Odd k
  · simp only [hko, ↓reduceIte] at h ⊢
    refine le_div_two_of_two_mul_le_nat_cast ?_
    rw [Nat.cast_sub hk_le]; push_cast; exact h
  · have hke : Even k := Nat.not_odd_iff_even.mp hko
    have hk4 : 4 ≤ k := by obtain ⟨r, rfl⟩ := hke; omega
    have hle2 : k + 2 ≤ k ^ 2 := by nlinarith
    simp only [hko, ↓reduceIte] at h ⊢
    refine le_div_two_of_two_mul_le_nat_cast ?_
    rw [Nat.cast_sub (by omega), Nat.cast_sub hk_le]; push_cast; exact h

/-- **Theorem 3.11(ii)**: upper bound on the period of a
$k$-ary $\mathcal{NOS}_k(3)$ for `2 < k`. -/
theorem period_le_three {k m : ℕ} {s : ℤ → ZMod k}
    (hk : 2 < k) (hs : IsNegOrientableSeq 3 m s) :
    m ≤ if Odd k then (k ^ 3 - 3 * k + 2) / 2 else (k ^ 3 - 2 * k - 4) / 2 := by
  have h := two_mul_period_le_three hk hs
  by_cases hko : Odd k
  · have h3k := three_mul_le_cube hk
    simp only [hko, ↓reduceIte] at h ⊢
    refine le_div_two_of_two_mul_le_nat_cast ?_
    rw [Nat.cast_add, Nat.cast_sub h3k]; push_cast; exact h
  · have hke : Even k := Nat.not_odd_iff_even.mp hko
    have hk4 : 4 ≤ k := by obtain ⟨r, rfl⟩ := hke; omega
    have h2k4 := two_mul_add_four_le_cube hk4
    simp only [hko, ↓reduceIte] at h ⊢
    refine le_div_two_of_two_mul_le_nat_cast ?_
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; exact h

/-- **Theorem 3.11(iii)**: upper bound on the period of a
$k$-ary $\mathcal{NOS}_k(4)$ for `2 < k`. -/
theorem period_le_four {k m : ℕ} {s : ℤ → ZMod k}
    (hk : 2 < k) (hs : IsNegOrientableSeq 4 m s) :
    m ≤ if Odd k then (k ^ 4 - 2 * k ^ 2 + 1) / 2 else (k ^ 4 - 2 * k ^ 2 + k - 2) / 2 := by
  have h := two_mul_period_le_four hk hs
  have h2k2 : 2 * k ^ 2 ≤ k ^ 4 := by
    have hk2 : 2 ≤ k ^ 2 := by nlinarith
    calc 2 * k ^ 2 ≤ k ^ 2 * k ^ 2 := Nat.mul_le_mul_right _ hk2
      _ = k ^ 4 := by ring
  by_cases hko : Odd k
  · simp only [hko, ↓reduceIte] at h ⊢
    refine le_div_two_of_two_mul_le_nat_cast ?_
    rw [Nat.cast_add, Nat.cast_sub h2k2]; push_cast; exact h
  · have hke : Even k := Nat.not_odd_iff_even.mp hko
    have hk4 : 4 ≤ k := by obtain ⟨r, rfl⟩ := hke; omega
    simp only [hko, ↓reduceIte] at h ⊢
    refine le_div_two_of_two_mul_le_nat_cast ?_
    rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_sub h2k2]; push_cast; exact h

/-- **Theorem 3.11(iv)**: upper bound on the period of a
$k$-ary $\mathcal{NOS}_k(n)$ for `2 < k` and `4 < n`. -/
theorem period_le_gt_four {k n m : ℕ} {s : ℤ → ZMod k}
    (hk : 2 < k) (hn : 4 < n) (hs : IsNegOrientableSeq n m s) :
    m ≤
      if Odd n then
        if Odd k then (k ^ n - 5 * k ^ ((n - 1) / 2) + 4 * k) / 2
        else (k ^ n - 6 * k ^ ((n - 1) / 2) + 4 * k) / 2
      else if Odd k then
        (k ^ n - 3 * k ^ (n / 2) - 2 * k ^ ((n - 2) / 2) + k ^ 2 + 3 * k) / 2
      else (k ^ n - 3 * k ^ (n / 2) + k ^ 2 + k - 4) / 2 := by
  by_cases hno : Odd n
  · simp only [hno, ↓reduceIte]
    by_cases hko : Odd k
    · simp only [hko, ↓reduceIte]
      have h := two_mul_period_le_odd_odd hk hn hno hko hs
      refine le_div_two_of_two_mul_le_nat_cast ?_
      rw [Nat.cast_add, Nat.cast_sub (five_mul_pow_le_pow hk hn hno)]
      push_cast; exact h
    · have hke := Nat.not_odd_iff_even.mp hko
      simp only [hko, ↓reduceIte]
      have h := two_mul_period_le_odd_even hk hn hno hke hs
      refine le_div_two_of_two_mul_le_nat_cast ?_
      rw [Nat.cast_add, Nat.cast_sub (six_mul_pow_le_pow hk hke hn hno)]
      push_cast; exact h
  · have hne := Nat.not_odd_iff_even.mp hno
    simp only [hno, ↓reduceIte]
    by_cases hko : Odd k
    · simp only [hko, ↓reduceIte]
      have h := two_mul_period_le_even_odd hk hn hne hko hs
      have hle := three_two_pow_le_pow hk hn hne
      refine le_div_two_of_two_mul_le_nat_cast ?_
      rw [Nat.cast_add, Nat.cast_add, Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
      push_cast; exact h
    · have hke := Nat.not_odd_iff_even.mp hko
      simp only [hko, ↓reduceIte]
      have h := two_mul_period_le_even_even hk hn hne hke hs
      have hle := three_mul_pow_le_pow hk hn hne
      have hk4 : 4 ≤ k := by obtain ⟨r, rfl⟩ := hke; omega
      refine le_div_two_of_two_mul_le_nat_cast ?_
      rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_add, Nat.cast_sub hle]
      push_cast; exact h

/-- **Theorem 3.11**: unified upper bound on the period `m` of
any $k$-ary negative orientable sequence `IsNegOrientableSeq n m s` with `2 < k`. -/
theorem period_le_of_isNegOrientableSeq {k n m : ℕ} {s : ℤ → ZMod k}
    (hk : 2 < k) (hs : IsNegOrientableSeq n m s) :
    m ≤
      if n = 2 then
        if Odd k then (k ^ 2 - k) / 2 else (k ^ 2 - k - 2) / 2
      else if n = 3 then
        if Odd k then (k ^ 3 - 3 * k + 2) / 2 else (k ^ 3 - 2 * k - 4) / 2
      else if n = 4 then
        if Odd k then (k ^ 4 - 2 * k ^ 2 + 1) / 2 else (k ^ 4 - 2 * k ^ 2 + k - 2) / 2
      else if Odd n then
        if Odd k then (k ^ n - 5 * k ^ ((n - 1) / 2) + 4 * k) / 2
        else (k ^ n - 6 * k ^ ((n - 1) / 2) + 4 * k) / 2
      else if Odd k then
        (k ^ n - 3 * k ^ (n / 2) - 2 * k ^ ((n - 2) / 2) + k ^ 2 + 3 * k) / 2
      else (k ^ n - 3 * k ^ (n / 2) + k ^ 2 + k - 4) / 2 := by
  have hn := hs.isNWindowSeq.one_lt_n
  by_cases hn2 : n = 2
  · subst hn2; exact period_le_two hk hs
  · simp only [hn2, ↓reduceIte]
    by_cases hn3 : n = 3
    · subst hn3; exact period_le_three hk hs
    · simp only [hn3, ↓reduceIte]
      by_cases hn4 : n = 4
      · subst hn4; exact period_le_four hk hs
      · simp only [hn4, ↓reduceIte]
        exact period_le_gt_four hk (by omega) hs

end Theorem3_11

end Papers.arxiv_2602_04433
