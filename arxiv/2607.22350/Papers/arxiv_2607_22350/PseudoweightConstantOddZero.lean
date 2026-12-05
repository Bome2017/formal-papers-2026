module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chris J Mitchell, Peter R Wild,
   "Weight-constrained universal sequences", arXiv:2607.22350 (v4),
   https://arxiv.org/abs/2607.22350v4. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_22350.PseudoweightSingleLevel
import Papers.arxiv_2607_22350.PseudoweightConstantEven

/-!
# Single-Level Constant-Pseudoweight Characterization: Odd-$k$ Three-Zero Branch (Theorem 5.4)

This module splits out the three-zero tuple construction and lower-half contradiction branch for
odd $k \ge 3$ and $n \ge 3$ in Theorem 5.4 of Chris J
Mitchell and Peter R Wild, *Weight-constrained universal sequences* (arXiv:2607.22350v4):

- `exists_threeZeroTuple`: constructs a $k$-ary $n$-tuple ($n \ge 4$) of pseudoweight
  $(2q + 1)/2$ with three zero entries in the submaximal regime.
- `odd_lower_odd_t_threeZero_false`: rules out $3k + 2(n - 3) \le 2q + 1 \le kn$ when
  $P_k^{(2q+1)/2, (2q+1)/2}(n-1)$ is Eulerian.

## Source correspondence

Corresponds to the $3k + 2(n - 3) \le 2q + 1 \le kn$ subcase of Theorem 5.4 of `arXiv:2607.22350v4`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2607_22350

open Finset Function Relation

section Theorem5_4OddLowerZero

private lemma zmod_natCast_ne_zero {k a : ℕ} [NeZero k] (ha1 : 1 ≤ a) (hak : a < k) :
    (a : ZMod k) ≠ 0 := by
  simpa using natCast_ne_natCast_zmod hak (NeZero.pos k) (by omega)

private lemma exists_threeZeroTuple_sum {k n q e s' u' : ℕ} (hk : 3 ≤ k) (hn4 : 4 ≤ n)
    (hs' : s' < n - 3) (hdecomp : e = (n - 3) + s' * (k - 2) + u' - 1)
    (hq : 2 * q + 1 = 3 * k + (e + e)) :
    3 * k + (s' * (2 * (k - 1)) + (2 * u' + (n - 4 - s') * 2)) = 2 * q + 1 := by
  have hmul : s' * (2 * (k - 1)) = 2 * (s' * (k - 2)) + 2 * s' := by
    have hkm : k - 1 = (k - 2) + 1 := by omega
    rw [hkm]; ring
  rw [hmul]
  omega

/-- Constructs a $k$-ary $n$-tuple ($k \ge 3$, $n \ge 4$) with pseudoweight $(2q + 1)/2$ and
exactly three zero coordinates in the regime $2q + 1 = 3k + 2e$ with
$n - 3 \le e < (k - 1)(n - 3)$. -/
lemma exists_threeZeroTuple {k n q e : ℕ} [NeZero k] (hk : 3 ≤ k) (hn4 : 4 ≤ n)
    (he_lo : n - 3 ≤ e) (he_ub : e - (n - 3) ≤ (k - 2) * (n - 3))
    (he_top : e - (n - 3) ≠ (k - 2) * (n - 3)) (hq : 2 * q + 1 = 3 * k + (e + e)) :
    ∃ b : KTuple k n, pseudoWeight b = ((2 * q + 1 : ℕ) : ℚ) / 2 ∧ nonHalfValCount 0 b = 3 := by
  have : Fact (1 < k) := ⟨by omega⟩
  have hk2_pos : 0 < k - 2 := by omega
  let s' := (e - (n - 3)) / (k - 2)
  let u' := (e - (n - 3)) % (k - 2) + 1
  have he_lt : e - (n - 3) < (k - 2) * (n - 3) := lt_of_le_of_ne he_ub he_top
  have hs'_lt : s' < n - 3 := Nat.div_lt_of_lt_mul he_lt
  have hu'_lo : 1 ≤ u' := by dsimp [u']; omega
  have hu'_hi : u' ≤ k - 2 := by
    have := Nat.mod_lt (e - (n - 3)) hk2_pos; dsimp [u']; omega
  have he_decomp : e = (n - 3) + s' * (k - 2) + u' - 1 := by
    have hdiv' := Nat.div_add_mod (e - (n - 3)) (k - 2)
    have hcomm : (k - 2) * s' = s' * (k - 2) := Nat.mul_comm _ _
    change (k - 2) * s' + (e - (n - 3)) % (k - 2) = e - (n - 3) at hdiv'
    have hu'_eq' : u' = (e - (n - 3)) % (k - 2) + 1 := rfl
    omega
  have hs'n : 3 + s' < n := by omega
  let b : KTuple k n := tupleOfFn fun i : Fin n ↦
    if i.1 < 3 then 0 else if i.1 < 3 + s' then ((k - 1 : ℕ) : ZMod k)
    else if i.1 = 3 + s' then (u' : ZMod k) else 1
  refine ⟨b, ?_, ?_⟩
  · rw [pseudoWeight_eq_iff_twoPseudoWeight_eq]
    have hsum :
        twoPseudoWeight b = 3 * k + (s' * (2 * (k - 1)) + (2 * u' + (n - 4 - s') * 2)) := by
      rw [twoPseudoWeight_def]
      let S0 := Finset.univ.filter fun i : Fin n ↦ i.1 < 3
      let S1 := Finset.univ.filter fun i : Fin n ↦ 3 ≤ i.1 ∧ i.1 < 3 + s'
      let S2 : Finset (Fin n) := {⟨3 + s', hs'n⟩}
      let S3 := Finset.univ.filter fun i : Fin n ↦ 3 + s' < i.1
      have hsplit : (Finset.univ : Finset (Fin n)) = S0 ∪ (S1 ∪ (S2 ∪ S3)) := by
        ext i
        simp only [S0, S1, S2, S3, Finset.mem_univ, Finset.mem_union, Finset.mem_filter,
          Finset.mem_singleton, Fin.ext_iff, true_and, true_iff]
        omega
      have hd0 : Disjoint S0 (S1 ∪ (S2 ∪ S3)) := Finset.disjoint_left.mpr fun i h1 h2 ↦ by
        simp only [S0, S1, S2, S3, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_union, Finset.mem_singleton, Fin.ext_iff] at h1 h2
        rcases h2 with h2 | h2 | h2
        · exact Nat.not_le_of_gt h1 h2.1
        · exact absurd h1 (by rw [h2]; exact Nat.not_lt_of_le (Nat.le_add_right 3 s'))
        · exact Nat.lt_asymm h1 (Nat.lt_of_le_of_lt (Nat.le_add_right 3 s') h2)
      have hd1 : Disjoint S1 (S2 ∪ S3) := Finset.disjoint_left.mpr fun i h1 h2 ↦ by
        simp only [S1, S2, S3, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_union, Finset.mem_singleton, Fin.ext_iff] at h1 h2
        rcases h2 with h2 | h2
        · exact absurd h1.2 (by rw [h2]; exact Nat.lt_irrefl _)
        · exact Nat.lt_asymm h1.2 h2
      have hd2 : Disjoint S2 S3 := Finset.disjoint_left.mpr fun i h1 h2 ↦ by
        simp only [S2, S3, Finset.mem_singleton, Fin.ext_iff, Finset.mem_filter,
          Finset.mem_univ, true_and] at h1 h2
        exact absurd h2 (by rw [h1]; exact Nat.lt_irrefl _)
      have hc1 : S1.card = s' := by
        calc S1.card = (Finset.range s').card := by
              refine Finset.card_bij (fun (i : Fin n) _ ↦ i.1 - 3) ?_ ?_ ?_
              · intro i hi
                simp only [S1, Finset.mem_filter, Finset.mem_univ, true_and] at hi
                exact Finset.mem_range.mpr (by omega)
              · intro i₁ hi₁ i₂ hi₂ h
                simp only [S1, Finset.mem_filter, Finset.mem_univ, true_and] at hi₁ hi₂
                exact Fin.ext (by omega)
              · intro j hj
                rw [Finset.mem_range] at hj
                exact ⟨⟨3 + j, by omega⟩,
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega, by dsimp; omega⟩,
                  by dsimp; omega⟩
          _ = s' := Finset.card_range s'
      have h0_sum : ∑ i ∈ S0, twoPseudoSymbolWeight k (coord b i) = 3 * k := by
        have hcongr : ∀ i ∈ S0, twoPseudoSymbolWeight k (coord b i) = k := fun i hi ↦ by
          simp only [S0, Finset.mem_filter, Finset.mem_univ, true_and] at hi
          simp [b, hi, twoPseudoSymbolWeight_def]
        rw [Finset.sum_congr rfl hcongr, Finset.sum_const,
          card_filter_lt 3 (by omega), smul_eq_mul]
      have h1_sum : ∑ i ∈ S1, twoPseudoSymbolWeight k (coord b i) = s' * (2 * (k - 1)) := by
        have hcongr : ∀ i ∈ S1, twoPseudoSymbolWeight k (coord b i) = 2 * (k - 1) := fun i hi ↦ by
          simp only [S1, Finset.mem_filter, Finset.mem_univ, true_and] at hi
          have hnot : ¬(i.1 < 3) := by omega
          have hc_b : coord b i = ((k - 1 : ℕ) : ZMod k) := by simp [b, hnot, hi.2]
          rw [hc_b, twoPseudoSymbolWeight_natCast (by omega) (k - 1) (by omega) (by omega)]
        rw [Finset.sum_congr rfl hcongr, Finset.sum_const, hc1, smul_eq_mul]
      have h2_sum : twoPseudoSymbolWeight k (coord b ⟨3 + s', hs'n⟩) = 2 * u' := by
        have hnot1 : ¬(3 + s' < 3) := by omega
        have hcb : coord b ⟨3 + s', hs'n⟩ = (u' : ZMod k) := by simp [b, hnot1]
        rw [hcb]
        exact twoPseudoSymbolWeight_natCast (by omega) u' hu'_lo (by omega)
      have h3_sum : ∑ i ∈ S3, twoPseudoSymbolWeight k (coord b i) = (n - 4 - s') * 2 := by
        have hcongr : ∀ i ∈ S3, twoPseudoSymbolWeight k (coord b i) = 2 := fun i hi ↦ by
          simp only [S3, Finset.mem_filter, Finset.mem_univ, true_and] at hi
          simp only [b, coord_tupleOfFn, show ¬(i.1 < 3) by omega,
            show ¬(i.1 < 3 + s') by omega, show i.1 ≠ 3 + s' by omega, ↓reduceIte]
          exact twoPseudoSymbolWeight_one (by omega)
        rw [Finset.sum_congr rfl hcongr, Finset.sum_const,
          card_filter_gt (3 + s') (by omega), smul_eq_mul,
          show n - (3 + s') - 1 = n - 4 - s' by omega]
      rw [hsplit, Finset.sum_union hd0, Finset.sum_union hd1, Finset.sum_union hd2,
        Finset.sum_singleton, h0_sum, h1_sum, h2_sum, h3_sum]
    rw [hsum]
    exact exists_threeZeroTuple_sum hk hn4 hs'_lt he_decomp hq
  · classical
    rw [nonHalfValCount_def]
    have hfeq : (Finset.univ.filter fun i : Fin n ↦ coord b i = 0) =
        Finset.univ.filter fun i : Fin n ↦ i.1 < 3 := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, b, coord_tupleOfFn]
      have hkm1_nz : ((k - 1 : ℕ) : ZMod k) ≠ 0 := zmod_natCast_ne_zero (by omega) (by omega)
      have hu'_nz : (u' : ZMod k) ≠ 0 := zmod_natCast_ne_zero (by omega) (by omega)
      have h1_nz : (1 : ZMod k) ≠ 0 := one_ne_zero
      by_cases hi3 : i.1 < 3
      · simp [hi3]
      · by_cases his : i.1 < 3 + s'
        · simp [hi3, his, hkm1_nz]
        · by_cases hie : i.1 = 3 + s'
          · simp [hie, hu'_nz]
          · simp [hi3, his, hie, h1_nz]
    rw [hfeq, card_filter_lt 3 (by omega)]

/-- Rules out the odd-$t$ lower-half regime $3k + 2(n - 3) \le 2q + 1 \le kn$ when
$P_k^{(2q+1)/2, (2q+1)/2}(n-1)$ is Eulerian ($k \ge 3$ odd, $n \ge 3$). -/
lemma odd_lower_odd_t_threeZero_false {k n q d s u : ℕ} [NeZero k] (hk : 3 ≤ k)
    (hodd : Odd k) (hn : 3 ≤ n) (ht_mid : 2 * q + 1 ≤ k * n)
    (h3z : 3 * k + 2 * (n - 3) ≤ 2 * q + 1) (hd : 2 * q + 1 - k = d + d)
    (hs_lt : s < n - 1) (hu_lo : 1 ≤ u)
    (hu_hi : u ≤ k - 2)
    (hEul : IsEulerianSubgraph (pseudoWeightSubgraph (k := k) (by omega : 2 ≤ n)
      (((2 * q + 1 : ℕ) : ℚ) / 2) (((2 * q + 1 : ℕ) : ℚ) / 2)))
    (ha : pseudoWeight (blockTuple4 (n := n) s ((k - 1 : ℕ) : ZMod k) (u : ZMod k) 0 1) =
      ((2 * q + 1 : ℕ) : ℚ) / 2) :
    False := by
  have : Fact (1 < k) := ⟨by omega⟩
  let hn2 : 2 ≤ n := by omega
  let a := blockTuple4 (n := n) s ((k - 1 : ℕ) : ZMod k) (u : ZMod k) 0 1
  have hkm1_nz : ((k - 1 : ℕ) : ZMod k) ≠ 0 := zmod_natCast_ne_zero (by omega) (by omega)
  have hu_nz : (u : ZMod k) ≠ 0 := zmod_natCast_ne_zero (by omega) (by omega)
  by_cases hn3 : n = 3
  · subst hn3
    have h2q : 2 * q + 1 = 3 * k := by
      rw [Nat.sub_self, Nat.mul_zero, Nat.add_zero] at h3z
      omega
    let b := blockTuple3 (n := 3) 0 (0 : ZMod k) 0 0
    have hb : pseudoWeight b = ((2 * q + 1 : ℕ) : ℚ) / 2 := by
      rw [pseudoWeight_eq_iff_twoPseudoWeight_eq, twoPseudoWeight_blockTuple3 0 (by omega)]
      simp only [twoPseudoSymbolWeight_def, ↓reduceIte]; omega
    have hsh := isCyclicShiftOf_of_isEulerian_odd hk hodd hn2 _ hEul ha hb
    have hcnt := isCyclicShiftOf_symm_coord_count (by omega) hsh (0 : ZMod k)
    change nonHalfValCount 0 a = nonHalfValCount 0 b at hcnt
    rw [nonHalfValCount_blockTuple4 s (by omega),
      nonHalfValCount_blockTuple3 0 (by omega)] at hcnt
    simp [hkm1_nz, hu_nz] at hcnt
  · have hn4 : 4 ≤ n := by omega
    have hkn_le : k * n ≤ 3 * k + 2 * ((k - 1) * (n - 3)) := by
      have hn_eq : n = (n - 3) + 3 := by omega
      have hk_le : k ≤ 2 * (k - 1) := by omega
      have hmul_le : k * (n - 3) ≤ 2 * (k - 1) * (n - 3) :=
        Nat.mul_le_mul_right (n - 3) hk_le
      calc k * n = k * ((n - 3) + 3) := by rw [← hn_eq]
        _ = 3 * k + k * (n - 3) := by ring
        _ ≤ 3 * k + 2 * (k - 1) * (n - 3) := by omega
        _ = 3 * k + 2 * ((k - 1) * (n - 3)) := by ring
    let e := d - k
    have he : 2 * q + 1 = 3 * k + (e + e) := by dsimp [e]; omega
    have he_lo : n - 3 ≤ e := by omega
    have he_hi : e ≤ (k - 1) * (n - 3) := by omega
    have hexp' : (k - 1) * (n - 3) = (k - 2) * (n - 3) + (n - 3) := by
      have hk1 : k - 1 = (k - 2) + 1 := by omega
      calc (k - 1) * (n - 3) = ((k - 2) + 1) * (n - 3) := by rw [← hk1]
        _ = (k - 2) * (n - 3) + (n - 3) := by ring
    have he_ub : e - (n - 3) ≤ (k - 2) * (n - 3) := by omega
    by_cases he_top : e - (n - 3) = (k - 2) * (n - 3)
    · let b := blockTuple3 (n := n) (n - 3) ((k - 1 : ℕ) : ZMod k) 0 0
      have hb : pseudoWeight b = ((2 * q + 1 : ℕ) : ℚ) / 2 := by
        rw [pseudoWeight_eq_iff_twoPseudoWeight_eq,
          twoPseudoWeight_blockTuple3 (n - 3) (by omega),
          twoPseudoSymbolWeight_natCast (by omega) (k - 1) (by omega) (by omega)]
        simp only [twoPseudoSymbolWeight_def, ↓reduceIte]
        have hmul : (n - 3) * (2 * (k - 1)) = 2 * ((k - 2) * (n - 3)) + 2 * (n - 3) := by
          have hkm : k - 1 = (k - 2) + 1 := by omega
          rw [hkm]; ring
        have hn_sub : n - (n - 3) - 1 = 2 := by omega
        rw [hn_sub, hmul]; omega
      have hsh := isCyclicShiftOf_of_isEulerian_odd hk hodd hn2 _ hEul ha hb
      have hcnt := isCyclicShiftOf_symm_coord_count (by omega) hsh (0 : ZMod k)
      change nonHalfValCount 0 a = nonHalfValCount 0 b at hcnt
      rw [nonHalfValCount_blockTuple4 s (by omega),
        nonHalfValCount_blockTuple3 (n - 3) (by omega)] at hcnt
      simp [hkm1_nz, hu_nz] at hcnt
      omega
    · obtain ⟨b, hb, hb_cnt0⟩ := exists_threeZeroTuple hk hn4 he_lo he_ub he_top he
      have hsh := isCyclicShiftOf_of_isEulerian_odd hk hodd hn2 _ hEul ha hb
      have hcnt := isCyclicShiftOf_symm_coord_count (by omega) hsh (0 : ZMod k)
      change nonHalfValCount 0 a = nonHalfValCount 0 b at hcnt
      rw [nonHalfValCount_blockTuple4 s (by omega), hb_cnt0] at hcnt
      simp [hkm1_nz, hu_nz] at hcnt

end Theorem5_4OddLowerZero

end Papers.arxiv_2607_22350
