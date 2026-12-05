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
import Papers.arxiv_2602_04433.DeBruijnSubgraph
import Mathlib.Tactic

/-!
# Negative Orientable Sequences: Preliminary Period Upper Bound (Theorem 2.1)

Formalization of Theorem 2.1 (`\label{result:NOS-bounds}`, citing Theorem 3.5 of `[Mitchell25a]`)
from Mitchell and Wild (*New upper bounds for the period of a negative orientable sequence*,
`arXiv:2602.04433v3`) for all `2 ≤ k` and `2 ≤ n`.

* `Papers.arxiv_2602_04433.two_mul_period_le_mitchell25a`: integer-valued bound on `2 * m`
* `Papers.arxiv_2602_04433.period_le_mitchell25a`: Theorem 2.1 in
  `ℕ`, proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`)

Source: `Better_new_NOS_bounds_final_corrected_arXiv_w_bbl.tex`,
lines 170–178.
-/

public section

namespace Papers.arxiv_2602_04433

open Finset

section Helpers

private lemma sum_subgraph_outDegree_int {V : Type*} [Fintype V] {D : Digraph V}
    (H : D.Subgraph) : ∑ v : V, (H.outDegree v : ℤ) = (H.spanningCoe.arcCount : ℤ) := by
  have hdeg : ∀ v, H.outDegree v = H.spanningCoe.outDegree v := fun v ↦ by
    rw [Digraph.Subgraph.outDegree_def, Digraph.outDegree_def]; congr 1
  simp_rw [hdeg]
  exact mod_cast H.spanningCoe.sum_outDegree_eq_arcCount

private lemma two_mul_pow_pred_half_le {k n : ℕ} (hk : 2 ≤ k) (hn : 3 ≤ n) :
    2 * k ^ ((n - 1) / 2) ≤ k ^ n :=
  calc 2 * k ^ ((n - 1) / 2) ≤ k * k ^ ((n - 1) / 2) := Nat.mul_le_mul_right _ hk
    _ = k ^ ((n - 1) / 2 + 1) := (pow_succ' k _).symm
    _ ≤ k ^ n := Nat.pow_le_pow_right (by omega) (by omega)

private lemma two_mul_period_le_sub_card {k n m : ℕ} [NeZero k] {s : ℤ → ZMod k}
    (hn : 2 ≤ n) (hs : IsNegOrientableSeq n m s)
    (S : Finset (DeBruijnVertex (ZMod k) (n - 1)))
    (hexcess : ∀ v ∈ S, (1 : ℤ) ≤
      ((negDeBruijnSubgraph k n hn).outDegree v : ℤ) -
        ((negaSeqSubgraph n m s hs).outDegree v : ℤ)) :
    (2 * m : ℤ) ≤ (nonNegasymCount k n : ℤ) - (S.card : ℤ) := by
  let B := negDeBruijnSubgraph k n hn
  let H := negaSeqSubgraph n m s hs
  have hle : H ≤ B := negaSeqSubgraph_le_negDeBruijnSubgraph n m s hs
  have hfinB : B.verts.Finite := by rw [negDeBruijnSubgraph_verts]; exact Set.finite_univ
  have hsumB : ∑ v : DeBruijnVertex (ZMod k) (n - 1), (B.outDegree v : ℤ) =
      (nonNegasymCount k n : ℤ) := by
    rw [sum_subgraph_outDegree_int, negDeBruijnSubgraph_arcCount k n hn, nonNegasymCount_def]
  have hsumH : ∑ v : DeBruijnVertex (ZMod k) (n - 1), (H.outDegree v : ℤ) = 2 * (m : ℤ) := by
    rw [sum_subgraph_outDegree_int, negaSeqSubgraph_arcCount]; push_cast; ring
  have hnonneg : ∀ v : DeBruijnVertex (ZMod k) (n - 1),
      (0 : ℤ) ≤ (B.outDegree v : ℤ) - (H.outDegree v : ℤ) := fun v ↦ by
    have := Digraph.Subgraph.outDegree_mono hle hfinB v; omega
  have hsum_ge : (S.card : ℤ) ≤
      ∑ v : DeBruijnVertex (ZMod k) (n - 1), ((B.outDegree v : ℤ) - (H.outDegree v : ℤ)) :=
    calc (S.card : ℤ) = ∑ _v ∈ S, (1 : ℤ) := by simp
      _ ≤ ∑ v ∈ S, ((B.outDegree v : ℤ) - (H.outDegree v : ℤ)) :=
        Finset.sum_le_sum fun v hv ↦ hexcess v hv
      _ ≤ ∑ v : DeBruijnVertex (ZMod k) (n - 1), ((B.outDegree v : ℤ) - (H.outDegree v : ℤ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun v _ _ ↦ hnonneg v
  rw [Finset.sum_sub_distrib, hsumB, hsumH] at hsum_ge
  linarith

private def constVertex {k : ℕ} (n : ℕ) (c : ZMod k) : DeBruijnVertex (ZMod k) (n - 1) :=
  DeBruijnVertex.mk (List.replicate (n - 1) c) List.length_replicate

private lemma constVertex_zero_ne_half {k n : ℕ} (hk : 2 ≤ k) (hn : 2 ≤ n) (hke : Even k) :
    constVertex n (0 : ZMod k) ≠ constVertex n ((k / 2 : ℕ) : ZMod k) := by
  intro h
  have h0 := congrArg
    (fun w : DeBruijnVertex (ZMod k) (n - 1) ↦ w.val[0]'(by rw [w.length_val]; omega)) h
  simp only [constVertex, DeBruijnVertex.val_mk, List.getElem_replicate] at h0
  obtain ⟨r, rfl⟩ := hke
  rw [show (r + r) / 2 = r by omega] at h0
  have hval := congrArg ZMod.val h0
  rw [ZMod.val_zero, ZMod.val_natCast_of_lt (by omega)] at hval
  omega

private lemma one_le_outDegree_diff_of_parity {k n m : ℕ} [NeZero k] {s : ℤ → ZMod k}
    (hn : 2 ≤ n) (hs : IsNegOrientableSeq n m s) {v : DeBruijnVertex (ZMod k) (n - 1)}
    (hoddB : Odd ((negDeBruijnSubgraph k n hn).outDegree v)) (hneg : IsNegasymmetric v) :
    (1 : ℤ) ≤ ((negDeBruijnSubgraph k n hn).outDegree v : ℤ) -
      ((negaSeqSubgraph n m s hs).outDegree v : ℤ) := by
  have hevenH := (negaSeqSubgraph_even_degree_of_isNegasymmetric hs hneg).2
  have hfinB : (negDeBruijnSubgraph k n hn).verts.Finite := by
    rw [negDeBruijnSubgraph_verts]; exact Set.finite_univ
  have hle_deg := Digraph.Subgraph.outDegree_mono
    (negaSeqSubgraph_le_negDeBruijnSubgraph n m s hs) hfinB v
  have hne : (negaSeqSubgraph n m s hs).outDegree v ≠ (negDeBruijnSubgraph k n hn).outDegree v :=
    fun h ↦ Nat.not_even_iff_odd.mpr hoddB (h ▸ hevenH)
  omega

private lemma one_le_outDegree_diff_constVertex {k n m : ℕ} [NeZero k] {s : ℤ → ZMod k}
    (hk : 2 ≤ k) (hn : 2 ≤ n) (hke : Even k) (hs : IsNegOrientableSeq n m s)
    {c : ZMod k} (hc : (2 : ZMod k) * c = 0) :
    (1 : ℤ) ≤
      ((negDeBruijnSubgraph k n hn).outDegree (constVertex n c) : ℤ) -
        ((negaSeqSubgraph n m s hs).outDegree (constVertex n c) : ℤ) := by
  let u := constVertex n c
  have hu : IsUniform u := fun i j hi hj ↦ by simp [u, constVertex]
  have hneg : IsNegasymmetric u := by
    rw [isNegasymmetric_of_isUniform_iff (by omega) hu]; simpa [u, constVertex] using hc
  have hBout : (negDeBruijnSubgraph k n hn).outDegree u = k - 1 := by
    rcases (by omega : n = 2 ∨ 3 ≤ n) with rfl | hn3
    · exact negDeBruijnSubgraph_outDegree_two u
    · have hright : IsRightSns u := by
        rw [← isNegasymmetric_iff.mp hneg, isRightSns_negRevTuple_iff]
        exact (isLeftSns_of_isUniform_iff (by omega) hu).mpr hneg
      simpa [hright] using negDeBruijnSubgraph_outDegree_eq (k := k) (n := n) hn3 u
  have hoddB : Odd ((negDeBruijnSubgraph k n hn).outDegree u) := by
    rw [hBout]; obtain ⟨r, rfl⟩ := hke; exact ⟨r - 1, by omega⟩
  exact one_le_outDegree_diff_of_parity hn hs hoddB hneg

end Helpers

section PreliminaryBound

/-- Integer upper bound on twice the period of any negative orientable sequence
`IsNegOrientableSeq n m s` with `2 ≤ k` and `2 ≤ n`. -/
theorem two_mul_period_le_mitchell25a {k n m : ℕ} {s : ℤ → ZMod k} (hk : 2 ≤ k) (hn : 2 ≤ n)
    (hs : IsNegOrientableSeq n m s) :
    (2 * m : ℤ) ≤
      if Odd k then (k : ℤ) ^ n - (k : ℤ) ^ (n / 2) - (k : ℤ) ^ ((n - 1) / 2) + 1
      else if Odd n then (k : ℤ) ^ n - 2 * (k : ℤ) ^ ((n - 1) / 2) - 2
      else (k : ℤ) ^ n - (k : ℤ) ^ (n / 2) - 2 := by
  classical
  have nz : NeZero k := ⟨by omega⟩
  by_cases hko : Odd k
  · simp only [hko, ↓reduceIte]
    let S : Finset (DeBruijnVertex (ZMod k) (n - 1)) :=
      Finset.univ.filter fun v ↦ IsParityVert k n v
    have hbound := two_mul_period_le_sub_card hn hs S fun v hv ↦ by
      have hp := (Finset.mem_filter.mp hv).2
      have hk1 : k % 2 = 1 := Nat.odd_iff.mp hko
      rw [isParityVert_def, ite_eq_left_iff.mpr fun h ↦ absurd hk1 h] at hp
      exact one_le_outDegree_diff_of_parity hn hs
        (negDeBruijnSubgraph_odd_degree_of_odd_k hn hko hp.1 hp.2).2 hp.1
    have hpvc : parityVertCount k n = k ^ ((n - 1) / 2) - 1 := by
      rcases (by omega : n = 2 ∨ 3 ≤ n) with rfl | hn3
      · rw [parityVertCount_two]; simp [hko]
      · rw [parityVertCount_of_odd_k hn3 hko]
        split_ifs with hno
        · rfl
        · have hne : Even n := Nat.not_odd_iff_even.mp hno
          rw [show (n - 2) / 2 = (n - 1) / 2 by obtain ⟨r, rfl⟩ := hne; omega]
    rw [show S.card = parityVertCount k n from (parityVertCount_def k n).symm, hpvc,
      nonNegasymCount_eq (k := k) hn] at hbound
    have hle2 : 1 ≤ k ^ ((n - 1) / 2) := Nat.one_le_pow _ _ (by omega)
    by_cases hno : Odd n
    · have hne : ¬ Even n := Nat.not_even_iff_odd.mpr hno
      have hdiv : n / 2 = (n - 1) / 2 := by obtain ⟨r, rfl⟩ := hno; omega
      have hle1 : k ^ ((n - 1) / 2) ≤ k ^ n := Nat.pow_le_pow_right (by omega) (by omega)
      simp only [hne, hko, ↓reduceIte] at hbound
      rw [Nat.cast_sub hle1, Nat.cast_sub hle2] at hbound
      rw [hdiv]; push_cast at hbound ⊢; linarith
    · have hne : Even n := Nat.not_odd_iff_even.mp hno
      have hle1 : k ^ (n / 2) ≤ k ^ n := Nat.pow_le_pow_right (by omega) (Nat.div_le_self n 2)
      simp only [hne, ↓reduceIte] at hbound
      rw [Nat.cast_sub hle1, Nat.cast_sub hle2] at hbound
      push_cast at hbound ⊢; linarith
  · have hke : Even k := Nat.not_odd_iff_even.mp hko
    simp only [hko, ↓reduceIte]
    let v₀ := constVertex n (0 : ZMod k)
    let v₁ := constVertex n ((k / 2 : ℕ) : ZMod k)
    have hcard : ({v₀, v₁} : Finset (DeBruijnVertex (ZMod k) (n - 1))).card = 2 :=
      Finset.card_pair (constVertex_zero_ne_half hk hn hke)
    have hbound := two_mul_period_le_sub_card hn hs ({v₀, v₁} : Finset _) fun v hv ↦ by
      rcases Finset.mem_insert.mp hv with rfl | hv'
      · exact one_le_outDegree_diff_constVertex hk hn hke hs (by simp)
      · rw [Finset.mem_singleton.mp hv']
        exact one_le_outDegree_diff_constVertex hk hn hke hs
          ((two_mul_eq_zero_iff_zmod (by omega) _).mpr (Or.inr ⟨hke, rfl⟩))
    rw [hcard, nonNegasymCount_eq (k := k) hn] at hbound
    by_cases hno : Odd n
    · have hne : ¬ Even n := Nat.not_even_iff_odd.mpr hno
      have hle1 : 2 * k ^ ((n - 1) / 2) ≤ k ^ n :=
        two_mul_pow_pred_half_le hk (by obtain ⟨r, rfl⟩ := hno; omega)
      simp only [hne, hko, hno, ↓reduceIte] at hbound ⊢
      rw [Nat.cast_sub hle1] at hbound; push_cast at hbound ⊢; linarith
    · have hne : Even n := Nat.not_odd_iff_even.mp hno
      have hle1 : k ^ (n / 2) ≤ k ^ n := Nat.pow_le_pow_right (by omega) (Nat.div_le_self n 2)
      simp only [hne, hno, ↓reduceIte] at hbound ⊢
      rw [Nat.cast_sub hle1] at hbound; push_cast at hbound ⊢; linarith

/-- Upper bound on the period `m` of any negative orientable sequence `IsNegOrientableSeq n m s`
with `2 ≤ k` and `2 ≤ n` (the Mitchell bound). -/
theorem period_le_mitchell25a {k n m : ℕ} {s : ℤ → ZMod k} (hk : 2 ≤ k) (hn : 2 ≤ n)
    (hs : IsNegOrientableSeq n m s) :
    m ≤ if Odd k then (k ^ n - k ^ (n / 2) - k ^ ((n - 1) / 2) + 1) / 2
      else if Odd n then (k ^ n - 2 * k ^ ((n - 1) / 2)) / 2 - 1
      else (k ^ n - k ^ (n / 2)) / 2 - 1 := by
  have h := two_mul_period_le_mitchell25a hk hn hs
  by_cases hko : Odd k
  · simp only [hko, ↓reduceIte] at h ⊢
    have hpow1 : k ^ (n / 2) ≤ k ^ (n - 1) := Nat.pow_le_pow_right (by omega) (by omega)
    have hpow2 : k ^ ((n - 1) / 2) ≤ k ^ (n - 1) := Nat.pow_le_pow_right (by omega) (by omega)
    have hsum : k ^ (n / 2) + k ^ ((n - 1) / 2) ≤ k ^ n :=
      calc k ^ (n / 2) + k ^ ((n - 1) / 2) ≤ 2 * k ^ (n - 1) := by omega
        _ ≤ k * k ^ (n - 1) := Nat.mul_le_mul_right _ hk
        _ = k ^ n := by rw [← pow_succ', show n - 1 + 1 = n by omega]
    have hmul : m * 2 ≤ k ^ n - k ^ (n / 2) - k ^ ((n - 1) / 2) + 1 := Nat.cast_le (α := ℤ).mp <| by
      rw [Nat.cast_add, Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
      push_cast at h ⊢; linarith
    exact (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mpr hmul
  · simp only [hko, ↓reduceIte] at h ⊢
    by_cases hno : Odd n
    · simp only [hno, ↓reduceIte] at h ⊢
      have hle : 2 * k ^ ((n - 1) / 2) ≤ k ^ n :=
        two_mul_pow_pred_half_le hk (by obtain ⟨r, rfl⟩ := hno; omega)
      have hmul : (m + 1) * 2 ≤ k ^ n - 2 * k ^ ((n - 1) / 2) := Nat.cast_le (α := ℤ).mp <| by
        rw [Nat.cast_sub hle]; push_cast at h ⊢; linarith
      have := (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mpr hmul
      omega
    · simp only [hno, ↓reduceIte] at h ⊢
      have hle : k ^ (n / 2) ≤ k ^ n := Nat.pow_le_pow_right (by omega) (Nat.div_le_self n 2)
      have hmul : (m + 1) * 2 ≤ k ^ n - k ^ (n / 2) := Nat.cast_le (α := ℤ).mp <| by
        rw [Nat.cast_sub hle]; push_cast at h ⊢; linarith
      have := (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mpr hmul
      omega

end PreliminaryBound

end Papers.arxiv_2602_04433
