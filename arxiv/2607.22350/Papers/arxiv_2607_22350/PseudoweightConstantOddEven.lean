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
# Single-Level Constant-Pseudoweight Characterization: Odd-$k$ Integer-$r$ Lower Half (Theorem 5.4)

This module proves the integer-$r$ (even-$t$) lower-half necessity helper
`theorem_P_characteristic_a_odd_lower_even_t` for odd $k \ge 3$ and $n \ge 3$ in Theorem 5.4 of
Chris J Mitchell and Peter R Wild,
*Weight-constrained universal sequences* (arXiv:2607.22350v4).

## Source correspondence

Corresponds to the odd-$k$, integer-$r$ ($n \ge 3$) case of Theorem 5.4 of `arXiv:2607.22350v4`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2607_22350

open Finset Function Relation

section Theorem5_4OddLowerEven

private lemma zmod_natCast_ne_one {k a : ℕ} (hk : 2 ≤ k) (ha1 : a ≠ 1) (hak : a < k) :
    (a : ZMod k) ≠ 1 := by
  simpa using natCast_ne_natCast_zmod hak hk ha1

/-- Even-$t$ (integer-$r$) lower-half necessity helper for Theorem 5.4 (odd $k \ge 3$,
$n \ge 3$). -/
lemma theorem_P_characteristic_a_odd_lower_even_t {k n m : ℕ} [NeZero k] (hk : 3 ≤ k)
    (hodd : Odd k) (hn : 3 ≤ n) (ht_lo : 2 * n ≤ m + m) (ht_mid : m + m ≤ k * n)
    (hEul : IsEulerianSubgraph (pseudoWeightSubgraph (k := k) (by omega : 2 ≤ n)
      (((m + m : ℕ) : ℚ) / 2) (((m + m : ℕ) : ℚ) / 2))) :
    m + m = 2 * n ∨ m + m = 2 * ((k - 1) * n) ∨
      ((m + m = 2 * (n + 1) ∨ m + m = 2 * ((k - 1) * n - 1)) ∧ k ≠ 3) ∨
      m + m = 2 * (n - 1) + k ∨ m + m = 2 * ((k - 1) * (n - 1)) + k := by
  have : Fact (1 < k) := ⟨by omega⟩
  let hn2 : 2 ≤ n := by omega
  have hm_eq : ((m + m : ℕ) : ℚ) / 2 = (m : ℚ) := by push_cast; ring
  rw [hm_eq] at hEul
  by_cases hk3 : k = 3
  · subst hk3
    by_contra hnot
    push Not at hnot
    obtain ⟨h1, h2, _, h4, h5⟩ := hnot
    have hm_lo : n + 1 ≤ m := by omega
    have h_m_mid : 2 * m ≤ 3 * n := by omega
    have htw3_0 : twoPseudoSymbolWeight 3 (0 : ZMod 3) = 3 := by decide
    have htw3_1 : twoPseudoSymbolWeight 3 (1 : ZMod 3) = 2 := by decide
    have htw3_2 : twoPseudoSymbolWeight 3 (2 : ZMod 3) = 4 := by decide
    by_cases hm_n1 : m = n + 1
    · let a := blockTuple3 (n := n) 0 (1 : ZMod 3) 2 1
      let b := blockTuple3 (n := n) 1 (0 : ZMod 3) (0 : ZMod 3) (1 : ZMod 3)
      have ha : pseudoWeight a = (m : ℚ) := by
        have hcast : ((2 * m : ℕ) : ℚ) / 2 = (m : ℚ) := by push_cast; ring
        rw [← hcast, pseudoWeight_eq_iff_twoPseudoWeight_eq,
          twoPseudoWeight_blockTuple3 0 (by omega), htw3_2, htw3_1]
        rw [Nat.zero_mul, Nat.zero_add]; omega
      have hb : pseudoWeight b = (m : ℚ) := by
        have hcast : ((2 * m : ℕ) : ℚ) / 2 = (m : ℚ) := by push_cast; ring
        rw [← hcast, pseudoWeight_eq_iff_twoPseudoWeight_eq,
          twoPseudoWeight_blockTuple3 1 (by omega), htw3_0, htw3_1]
        rw [Nat.one_mul]; omega
      have hsh := isCyclicShiftOf_of_isEulerian_odd hk hodd hn2 (m : ℚ) hEul ha hb
      have hcnt := isCyclicShiftOf_symm_coord_count (by omega) hsh (0 : ZMod 3)
      change nonHalfValCount 0 a = nonHalfValCount 0 b at hcnt
      rw [nonHalfValCount_blockTuple3 0 (by omega),
        nonHalfValCount_blockTuple3 1 (by omega)] at hcnt
      have h10 : (1 : ZMod 3) ≠ 0 := by decide
      have h20 : (2 : ZMod 3) ≠ 0 := by decide
      simp only [h10, h20, ↓reduceIte] at hcnt
      omega
    · let s := m - n
      have hs2 : 2 ≤ s := by dsimp [s]; omega
      have h2sn : 2 * s ≤ n := by dsimp [s]; omega
      let a := blockTuple3 (n := n) (s - 1) (2 : ZMod 3) 2 1
      let b := blockTuple4 (n := n) (s - 1) (2 : ZMod 3) 0 0 1
      have ha : pseudoWeight a = (m : ℚ) := by
        have hcast : ((2 * m : ℕ) : ℚ) / 2 = (m : ℚ) := by push_cast; ring
        rw [← hcast, pseudoWeight_eq_iff_twoPseudoWeight_eq,
          twoPseudoWeight_blockTuple3 (s - 1) (by omega), htw3_2, htw3_1]
        dsimp [s]; omega
      have hb : pseudoWeight b = (m : ℚ) := by
        have hcast : ((2 * m : ℕ) : ℚ) / 2 = (m : ℚ) := by push_cast; ring
        rw [← hcast, pseudoWeight_eq_iff_twoPseudoWeight_eq,
          twoPseudoWeight_blockTuple4 (s - 1) (by omega), htw3_2, htw3_0, htw3_1]
        dsimp [s]; omega
      have hsh := isCyclicShiftOf_of_isEulerian_odd hk hodd hn2 (m : ℚ) hEul ha hb
      have hcnt := isCyclicShiftOf_symm_coord_count (by omega) hsh (0 : ZMod 3)
      change nonHalfValCount 0 a = nonHalfValCount 0 b at hcnt
      rw [nonHalfValCount_blockTuple3 (s - 1) (by omega),
        nonHalfValCount_blockTuple4 (s - 1) (by omega)] at hcnt
      have h10 : (1 : ZMod 3) ≠ 0 := by decide
      have h20 : (2 : ZMod 3) ≠ 0 := by decide
      simp only [h20, h10, ↓reduceIte] at hcnt
      omega
  · have hk5 : 5 ≤ k := by rcases hodd with ⟨ck, hk_eq⟩; omega
    by_contra hnot
    push Not at hnot
    obtain ⟨h1, h2, h3, _, _⟩ := hnot
    have hm_lo : n + 2 ≤ m := by
      have hm_ne_n1 : m ≠ n + 1 := fun h ↦ hk3 (h3 (.inl (by omega)))
      omega
    have hexp : (k - 1) * n = (k - 2) * n + n := by
      rw [show k - 1 = (k - 2) + 1 by omega, Nat.add_mul, Nat.one_mul]
    have h2k_le : k * n ≤ 2 * ((k - 1) * n) := by
      have : k ≤ 2 * (k - 1) := by omega
      calc k * n ≤ 2 * (k - 1) * n := Nat.mul_le_mul_right n this
        _ = 2 * ((k - 1) * n) := by ring
    have hm_le_kn2 : m ≤ (k - 1) * n := by
      have h2m_kn : 2 * m ≤ k * n := by omega
      nlinarith
    have hm_hi : m ≤ (k - 1) * n - 2 := by
      have hne_top : m ≠ (k - 1) * n := by omega
      have hne_top1 : m ≠ (k - 1) * n - 1 := fun h ↦ hk3 (h3 (.inr (by omega)))
      omega
    have hk2_pos : 0 < k - 2 := by omega
    have h_ub : m - n < (k - 2) * n := by omega
    let s := (m - n) / (k - 2)
    let u := (m - n) % (k - 2) + 1
    have hs_lt : s < n := Nat.div_lt_of_lt_mul h_ub
    have hu_lo : 1 ≤ u := by dsimp [u]; omega
    have hu_hi : u ≤ k - 2 := by
      have := Nat.mod_lt (m - n) hk2_pos; dsimp [u]; omega
    have hm_decomp : m = n + s * (k - 2) + u - 1 := by
      have hdiv_mod := Nat.div_add_mod (m - n) (k - 2)
      have hcomm : (k - 2) * s = s * (k - 2) := Nat.mul_comm _ _
      change (k - 2) * s + (m - n) % (k - 2) = m - n at hdiv_mod
      have hu_eq' : u = (m - n) % (k - 2) + 1 := rfl
      omega
    let a := blockTuple3 (n := n) s ((k - 1 : ℕ) : ZMod k) (u : ZMod k) 1
    have ha : pseudoWeight a = (m : ℚ) := by
      have hcast : ((2 * m : ℕ) : ℚ) / 2 = (m : ℚ) := by push_cast; ring
      rw [← hcast]
      exact pseudoWeight_blockTuple3_1 (k := k) (by omega) hs_lt hu_lo (by omega) (by omega)
    by_cases hs0 : s = 0
    · have hm_s0 : m = n + u - 1 := by rw [hm_decomp, hs0, Nat.zero_mul, Nat.add_zero]
      have hu3 : 3 ≤ u := by omega
      let b := blockTuple4 (n := n) 0 (1 : ZMod k) ((u - 1 : ℕ) : ZMod k) (2 : ZMod k) 1
      have hb : pseudoWeight b = (m : ℚ) := by
        have hcast : ((2 * m : ℕ) : ℚ) / 2 = (m : ℚ) := by push_cast; ring
        rw [← hcast]
        simpa using pseudoWeight_blockTuple4_1 (k := k) (n := n) (s := 0)
          (x := 1) (y := u - 1) (w := 2) (t := 2 * m)
          (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
          (by omega) (by omega) (by omega)
      have hsh := isCyclicShiftOf_of_isEulerian_odd hk hodd hn2 (m : ℚ) hEul ha hb
      have hcnt := isCyclicShiftOf_symm_coord_count (by omega) hsh (1 : ZMod k)
      change nonHalfValCount 1 a = nonHalfValCount 1 b at hcnt
      rw [nonHalfValCount_blockTuple3 s hs_lt, nonHalfValCount_blockTuple4 0 (by omega)] at hcnt
      have hkm1_ne1 : ((k - 1 : ℕ) : ZMod k) ≠ 1 :=
        zmod_natCast_ne_one (by omega) (by omega) (by omega)
      have hu_ne1 : (u : ZMod k) ≠ 1 := zmod_natCast_ne_one (by omega) (by omega) (by omega)
      have hum1_ne1 : ((u - 1 : ℕ) : ZMod k) ≠ 1 :=
        zmod_natCast_ne_one (by omega) (by omega) (by omega)
      have h2_ne1 : (2 : ZMod k) ≠ 1 := by
        simpa using zmod_natCast_ne_one (k := k) (a := 2) (by omega) (by omega) (by omega)
      simp [hs0, hkm1_ne1, hu_ne1, hum1_ne1, h2_ne1] at hcnt
      omega
    · by_cases hu_lt : u < k - 2
      · let b := blockTuple4 (n := n) (s - 1) ((k - 1 : ℕ) : ZMod k)
          ((k - 2 : ℕ) : ZMod k) ((u + 1 : ℕ) : ZMod k) 1
        have hb : pseudoWeight b = (m : ℚ) := by
          have hcast : ((2 * m : ℕ) : ℚ) / 2 = (m : ℚ) := by push_cast; ring
          have hmul : s * (k - 2) = (s - 1) * (k - 2) + (k - 2) := by
            have hs_eq : s = (s - 1) + 1 := (Nat.sub_add_cancel (Nat.pos_of_ne_zero hs0)).symm
            calc s * (k - 2) = ((s - 1) + 1) * (k - 2) := by rw [← hs_eq]
              _ = (s - 1) * (k - 2) + (k - 2) := by ring
          have hk_sub : (k - 1) - 1 = k - 2 := by omega
          have hnat : 2 * m = 2 * n + 2 * ((s - 1) * ((k - 1) - 1)) +
              2 * (k - 2) + 2 * (u + 1) - 4 := by rw [hk_sub]; omega
          rw [← hcast]
          exact pseudoWeight_blockTuple4_1 (k := k) (n := n) (s := s - 1) (x := k - 1)
            (y := k - 2) (w := u + 1) (t := 2 * m) (by omega) (by omega) (by omega) (by omega)
            (by omega) (by omega) (by omega) (by omega) hnat
        let c := ((k - 1 : ℕ) : ZMod k)
        have hsh := isCyclicShiftOf_of_isEulerian_odd hk hodd hn2 (m : ℚ) hEul ha hb
        have hcnt := isCyclicShiftOf_symm_coord_count (by omega) hsh c
        change nonHalfValCount c a = nonHalfValCount c b at hcnt
        rw [nonHalfValCount_blockTuple3 s hs_lt,
          nonHalfValCount_blockTuple4 (s - 1) (by omega)] at hcnt
        have hu_ne : (u : ZMod k) ≠ c :=
          natCast_ne_natCast_zmod (by omega) (by omega) (by omega)
        have h1_ne : (1 : ZMod k) ≠ c := by
          simpa using natCast_ne_natCast_zmod (k := k) (a := 1) (b := k - 1)
            (by omega) (by omega) (by omega)
        have hkm2_ne : ((k - 2 : ℕ) : ZMod k) ≠ c :=
          natCast_ne_natCast_zmod (by omega) (by omega) (by omega)
        have hc_self : ((k - 1 : ℕ) : ZMod k) = c := rfl
        have hup1_ne : ((u + 1 : ℕ) : ZMod k) ≠ c :=
          natCast_ne_natCast_zmod (by omega) (by omega) (by omega)
        simp only [hc_self, hu_ne, h1_ne, hkm2_ne, hup1_ne, ↓reduceIte] at hcnt
        omega
      · have hu_eq : u = k - 2 := by omega
        have hs_lt2 : s + 1 < n := by
          have hkn_comm : (k - 2) * n = n * (k - 2) := Nat.mul_comm _ _
          have hs_add : (s + 1) * (k - 2) = s * (k - 2) + (k - 2) := by ring
          have hmul_lt : (s + 1) * (k - 2) < n * (k - 2) := by omega
          exact Nat.lt_of_mul_lt_mul_right hmul_lt
        let b := blockTuple4 (n := n) s ((k - 1 : ℕ) : ZMod k)
          ((k - 3 : ℕ) : ZMod k) (2 : ZMod k) 1
        have hb : pseudoWeight b = (m : ℚ) := by
          have hcast : ((2 * m : ℕ) : ℚ) / 2 = (m : ℚ) := by push_cast; ring
          have hk_sub : (k - 1) - 1 = k - 2 := by omega
          have hnat : 2 * m = 2 * n + 2 * (s * ((k - 1) - 1)) +
              2 * (k - 3) + 2 * 2 - 4 := by rw [hk_sub]; omega
          rw [← hcast]
          simpa using pseudoWeight_blockTuple4_1 (k := k) (n := n) (s := s) (x := k - 1)
            (y := k - 3) (w := 2) (t := 2 * m) (by omega) hs_lt2 (by omega) (by omega) (by omega)
            (by omega) (by omega) (by omega) hnat
        let c := ((k - 2 : ℕ) : ZMod k)
        have hsh := isCyclicShiftOf_of_isEulerian_odd hk hodd hn2 (m : ℚ) hEul ha hb
        have hcnt := isCyclicShiftOf_symm_coord_count (by omega) hsh c
        change nonHalfValCount c a = nonHalfValCount c b at hcnt
        rw [nonHalfValCount_blockTuple3 s hs_lt,
          nonHalfValCount_blockTuple4 s hs_lt2] at hcnt
        have hkm1_ne : ((k - 1 : ℕ) : ZMod k) ≠ c :=
          natCast_ne_natCast_zmod (by omega) (by omega) (by omega)
        have h1_ne : (1 : ZMod k) ≠ c := by
          simpa using natCast_ne_natCast_zmod (k := k) (a := 1) (b := k - 2)
            (by omega) (by omega) (by omega)
        have hkm3_ne : ((k - 3 : ℕ) : ZMod k) ≠ c :=
          natCast_ne_natCast_zmod (by omega) (by omega) (by omega)
        have h2_ne : (2 : ZMod k) ≠ c := by
          simpa using natCast_ne_natCast_zmod (k := k) (a := 2) (b := k - 2)
            (by omega) (by omega) (by omega)
        simp [c, hu_eq, hkm1_ne, h1_ne, hkm3_ne, h2_ne] at hcnt

end Theorem5_4OddLowerEven

end Papers.arxiv_2607_22350
