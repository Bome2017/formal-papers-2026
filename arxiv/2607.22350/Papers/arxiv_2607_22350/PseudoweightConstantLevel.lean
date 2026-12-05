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
import Papers.arxiv_2607_22350.PseudoweightConstantOdd

/-!
# Single-Level Constant-Pseudoweight Eulerian Characterization (Theorem 5.4)

This module completes Theorem 5.4 of Chris J Mitchell and
Peter R Wild, *Weight-constrained universal sequences* (arXiv:2607.22350v4), characterizing when
the constant-pseudoweight subdigraph $P_k^{r,r}(n-1)$ of the order-$(n-1)$ $k$-ary de Bruijn
digraph $B_k(n-1)$ is Eulerian:

- `theorem_P_characteristic_a`: for $n \ge 2$, $k \ge 3$, and half-integer
  $r \in [n, (k - 1)n]$, $P_k^{r,r}(n-1)$ is Eulerian if and only if
  (i) $r \in \{n, (k - 1)n\}$,
  (ii) $r \in \{n + 1, (k - 1)n - 1\}$ with $k \neq 3$,
  (iii) $r \in \{n - 1 + k/2, (k - 1)(n - 1) + k/2\}$ with $k$ odd, or
  (iv) $r \in \{i + k/2 : 1 \le i \le k - 1\}$ with $n = 2$ and $k$ odd.
- `witness_theorem_P_characteristic_a` and `witness_theorem_P_characteristic_a_clause_iv`: joint
  non-vacuity witnesses at $(k, n, t) = (3, 3, 6)$ ($r = 3$, clause (i)) and
  $(k, n, t) = (5, 2, 9)$ ($r = 9/2$, clause (iv)).

## Source correspondence

Corresponds to Theorem 5.4 of `arXiv:2607.22350v4`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2607_22350

open Finset Function Relation

section Theorem5_4

/-- The $n \ge 3$ case of Theorem 5.4: for $n \ge 3$,
$k > 2$, and half-integer $r = t / 2 \in [n, (k - 1)n]$, $P_k^{r,r}(n-1)$ is Eulerian if and only
if (i) $r \in \{n, (k - 1)n\}$, (ii) $r \in \{n + 1, (k - 1)n - 1\}$ and $k \neq 3$, or
(iii) $r \in \{n - 1 + k/2, (k - 1)(n - 1) + k/2\}$ and $k$ is odd. -/
private lemma theorem_P_characteristic_a_ge_three {k n t : ℕ} [NeZero k] (hk : 3 ≤ k) (hn : 3 ≤ n)
    (heven_imp : Even k → Even t)
    (ht_lo : 2 * n ≤ t) (ht_hi : t ≤ 2 * ((k - 1) * n)) :
    let r : ℚ := (t : ℚ) / 2
    IsEulerianSubgraph (pseudoWeightSubgraph (k := k) (by omega : 2 ≤ n) r r) ↔
      r = (n : ℚ) ∨ r = ((k - 1 : ℕ) : ℚ) * (n : ℚ) ∨
        ((r = (n : ℚ) + 1 ∨ r = ((k - 1 : ℕ) : ℚ) * (n : ℚ) - 1) ∧ k ≠ 3) ∨
        ((r = (n : ℚ) - 1 + (k : ℚ) / 2 ∨
          r = ((k - 1 : ℕ) : ℚ) * ((n : ℚ) - 1) + (k : ℚ) / 2) ∧ Odd k) := by
  intro r
  let hn2 : 2 ≤ n := by omega
  rcases Nat.even_or_odd k with heven | hodd
  · obtain ⟨m, rfl⟩ := heven_imp heven
    have hk4 : 4 ≤ k := by rcases heven with ⟨c, rfl⟩; omega
    have hr_eq : r = (m : ℚ) := by dsimp [r]; push_cast; ring
    have hm_lo : n ≤ m := by omega
    have hm_hi : m ≤ (k - 1) * n := by omega
    rw [hr_eq, theorem_P_characteristic_a_even_k hk4 heven hn2 hm_lo hm_hi]
    have hnotodd : ¬Odd k := Nat.not_odd_iff_even.mpr heven
    have hk_ne3 : k ≠ 3 := by omega
    simp only [hnotodd, and_false, or_false, hk_ne3, ne_eq, not_false_eq_true, and_true]
    constructor
    · rintro (rfl | rfl | rfl | rfl)
      · exact .inl rfl
      · exact .inr (.inl (by push_cast; ring))
      · exact .inr (.inr (.inl (by push_cast; ring)))
      · refine .inr (.inr (.inr ?_))
        rw [Nat.cast_sub (by nlinarith : 1 ≤ (k - 1) * n), Nat.cast_mul, Nat.cast_one]
    · rintro (h | h | h | h)
      · exact .inl (Nat.cast_injective h)
      · refine .inr (.inl (Nat.cast_injective (R := ℚ) ?_)); push_cast; exact h
      · refine .inr (.inr (.inl (Nat.cast_injective (R := ℚ) ?_))); push_cast; exact h
      · refine .inr (.inr (.inr (Nat.cast_injective (R := ℚ) ?_)))
        rw [Nat.cast_sub (by nlinarith : 1 ≤ (k - 1) * n), Nat.cast_mul, Nat.cast_one]
        exact h
  · constructor
    · intro hEul
      have ht_res :
          t = 2 * n ∨ t = 2 * ((k - 1) * n) ∨
            ((t = 2 * (n + 1) ∨ t = 2 * ((k - 1) * n - 1)) ∧ k ≠ 3) ∨
            t = 2 * (n - 1) + k ∨ t = 2 * ((k - 1) * (n - 1)) + k := by
        by_cases ht_mid : t ≤ k * n
        · exact theorem_P_characteristic_a_odd_lower hk hodd hn ht_lo ht_mid hEul
        · have hneg := pseudoWeightSubgraph_neg_isEulerian hk hn2 r r hEul
          have hkm : (k - 1) * n + n = k * n := by
            have hk1 : k = (k - 1) + 1 := by omega
            calc (k - 1) * n + n = ((k - 1) + 1) * n := by ring
              _ = k * n := by rw [← hk1]
          have ht_le_2kn : t ≤ 2 * k * n := by
            have h2k : 2 * ((k - 1) * n) ≤ 2 * k * n := by
              calc 2 * ((k - 1) * n) ≤ 2 * (k * n) := by omega
                _ = 2 * k * n := by ring
            omega
          have hsub : (k : ℚ) * (n : ℚ) - r = ((2 * k * n - t : ℕ) : ℚ) / 2 := by
            dsimp [r]; rw [Nat.cast_sub ht_le_2kn]; push_cast; ring
          rw [hsub] at hneg
          have htot : 2 * n + 2 * ((k - 1) * n) = 2 * k * n := by
            calc 2 * n + 2 * ((k - 1) * n) = 2 * ((k - 1) * n + n) := by ring
              _ = 2 * (k * n) := by rw [hkm]
              _ = 2 * k * n := by ring
          have hlo_neg : 2 * n ≤ 2 * k * n - t := by omega
          have hmid_neg : 2 * k * n - t ≤ k * n := by
            have h2kn : 2 * k * n = k * n + k * n := by ring
            omega
          have hlow := theorem_P_characteristic_a_odd_lower hk hodd hn hlo_neg hmid_neg hneg
          have htot2 : (2 * (n - 1) + k) + (2 * ((k - 1) * (n - 1)) + k) = 2 * k * n := by
            have h1 : (k - 1) * (n - 1) + (n - 1) = k * (n - 1) := by
              have hk1 : k = (k - 1) + 1 := by omega
              calc (k - 1) * (n - 1) + (n - 1) = ((k - 1) + 1) * (n - 1) := by ring
                _ = k * (n - 1) := by rw [← hk1]
            have h2 : k * (n - 1) + k = k * n := by
              have hn1 : n = (n - 1) + 1 := by omega
              calc k * (n - 1) + k = k * ((n - 1) + 1) := by ring
                _ = k * n := by rw [← hn1]
            calc (2 * (n - 1) + k) + (2 * ((k - 1) * (n - 1)) + k)
                = 2 * ((k - 1) * (n - 1) + (n - 1) + k) := by ring
              _ = 2 * (k * (n - 1) + k) := by rw [h1]
              _ = 2 * (k * n) := by rw [h2]
              _ = 2 * k * n := by ring
          rcases hlow with h | h | ⟨h | h, hk3⟩ | h | h
          · exact .inr (.inl (by omega))
          · exact .inl (by omega)
          · exact .inr (.inr (.inl ⟨.inr (by omega), hk3⟩))
          · exact .inr (.inr (.inl ⟨.inl (by omega), hk3⟩))
          · exact .inr (.inr (.inr (.inr (by omega))))
          · exact .inr (.inr (.inr (.inl (by omega))))
      rcases ht_res with rfl | rfl | ⟨rfl | rfl, hk3⟩ | rfl | rfl
      · exact .inl (by dsimp [r]; push_cast; ring)
      · exact .inr (.inl (by dsimp [r]; push_cast; ring))
      · exact .inr (.inr (.inl ⟨.inl (by dsimp [r]; push_cast; ring), hk3⟩))
      · refine .inr (.inr (.inl ⟨.inr ?_, hk3⟩))
        dsimp [r]
        have h1_le : 1 ≤ (k - 1) * n := by nlinarith
        rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub h1_le, Nat.cast_mul, Nat.cast_one]
        ring
      · refine .inr (.inr (.inr ⟨.inl ?_, hodd⟩))
        dsimp [r]
        rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ n)]
        push_cast; ring
      · refine .inr (.inr (.inr ⟨.inr ?_, hodd⟩))
        dsimp [r]
        rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ n)]
        push_cast; ring
    · rintro (hr | hr | ⟨hr | hr, hk3⟩ | ⟨hr | hr, _⟩)
      · rw [hr]; exact isEulerian_pseudoWeight_case_i hk hn2 _ (.inl rfl)
      · rw [hr]; exact isEulerian_pseudoWeight_case_i hk hn2 _ (.inr rfl)
      · rw [hr]; exact isEulerian_pseudoWeight_case_ii_low (by omega) hn2
      · rw [hr]; exact isEulerian_pseudoWeight_case_ii_high (by omega) hn2
      · rw [hr]; exact isEulerian_pseudoWeight_case_iii_low hk hodd hn2
      · rw [hr]; exact isEulerian_pseudoWeight_case_iii_high hk hodd hn2

/-- Theorem 5.4: for $n \ge 2$, $k > 2$, and half-integer
$r = t / 2 \in [n, (k - 1)n]$, $P_k^{r,r}(n-1)$ is Eulerian if and only if
(i) $r \in \{n, (k - 1)n\}$,
(ii) $r \in \{n + 1, (k - 1)n - 1\}$ and $k \neq 3$,
(iii) $r \in \{n - 1 + k/2, (k - 1)(n - 1) + k/2\}$ and $k$ is odd, or
(iv) $r \in \{i + k/2 : 1 \le i \le k - 1\}$, $n = 2$, and $k$ is odd. -/
theorem theorem_P_characteristic_a {k n t : ℕ} [NeZero k] (hk : 3 ≤ k) (hn : 2 ≤ n)
    (heven_imp : Even k → Even t)
    (ht_lo : 2 * n ≤ t) (ht_hi : t ≤ 2 * ((k - 1) * n)) :
    let r : ℚ := (t : ℚ) / 2
    IsEulerianSubgraph (pseudoWeightSubgraph (k := k) hn r r) ↔
      r = (n : ℚ) ∨ r = ((k - 1 : ℕ) : ℚ) * (n : ℚ) ∨
        ((r = (n : ℚ) + 1 ∨ r = ((k - 1 : ℕ) : ℚ) * (n : ℚ) - 1) ∧ k ≠ 3) ∨
        ((r = (n : ℚ) - 1 + (k : ℚ) / 2 ∨
          r = ((k - 1 : ℕ) : ℚ) * ((n : ℚ) - 1) + (k : ℚ) / 2) ∧ Odd k) ∨
        (n = 2 ∧ Odd k ∧ ∃ m : ℕ, 1 ≤ m ∧ m ≤ k - 1 ∧ r = (m : ℚ) + (k : ℚ) / 2) := by
  intro r
  by_cases hn3 : 3 ≤ n
  · have hno2 : ¬(n = 2) := by omega
    simp only [hno2, false_and, or_false]
    exact theorem_P_characteristic_a_ge_three hk hn3 heven_imp ht_lo ht_hi
  · have hn_eq2 : n = 2 := by omega
    subst hn_eq2
    rcases Nat.even_or_odd k with heven | hodd
    · obtain ⟨m, rfl⟩ := heven_imp heven
      have hk4 : 4 ≤ k := by rcases heven with ⟨c, rfl⟩; omega
      have hr_eq : r = (m : ℚ) := by dsimp [r]; push_cast; ring
      have hm_lo : 2 ≤ m := by omega
      have hm_hi : m ≤ (k - 1) * 2 := by omega
      rw [hr_eq, theorem_P_characteristic_a_even_k hk4 heven le_rfl hm_lo hm_hi]
      have hnotodd : ¬Odd k := Nat.not_odd_iff_even.mpr heven
      have hk_ne3 : k ≠ 3 := by omega
      simp only [hnotodd, and_false, false_and, or_false, hk_ne3, ne_eq, not_false_eq_true,
        and_true]
      constructor
      · rintro (rfl | rfl | rfl | rfl)
        · exact .inl rfl
        · exact .inr (.inl (by push_cast; ring))
        · exact .inr (.inr (.inl (by push_cast; ring)))
        · refine .inr (.inr (.inr ?_))
          rw [Nat.cast_sub (by omega : 1 ≤ (k - 1) * 2), Nat.cast_mul, Nat.cast_one]
      · rintro (h | h | h | h)
        · exact .inl (Nat.cast_injective h)
        · refine .inr (.inl (Nat.cast_injective (R := ℚ) ?_)); push_cast; exact h
        · refine .inr (.inr (.inl (Nat.cast_injective (R := ℚ) ?_)))
          rw [Nat.cast_add, Nat.cast_ofNat]; exact h
        · refine .inr (.inr (.inr (Nat.cast_injective (R := ℚ) ?_)))
          rw [Nat.cast_sub (by omega : 1 ≤ (k - 1) * 2), Nat.cast_mul, Nat.cast_one]; exact h
    · have : Fact (1 < k) := ⟨by omega⟩
      rcases Nat.even_or_odd t with ⟨m, rfl⟩ | ⟨q, rfl⟩
      · have hr_eq : r = (m : ℚ) := by dsimp [r]; push_cast; ring
        rw [hr_eq]
        have hnot_half : ∀ y : ℤ, (m : ℚ) ≠ (y : ℚ) + (k : ℚ) / 2 := by
          intro y hy
          have hq2 := congrArg (fun z : ℚ ↦ 2 * z) hy
          rcases hodd with ⟨c, hk_eq⟩
          rw [hk_eq] at hq2
          have hq2' : ((2 * m : ℤ) : ℚ) = ((y * 2 + (2 * (c : ℤ) + 1) : ℤ) : ℚ) := by
            push_cast at hq2 ⊢; linarith
          have hint : (2 * m : ℤ) = y * 2 + (2 * (c : ℤ) + 1) := Int.cast_injective hq2'
          omega
        have hno_half1' :
            ¬(((m : ℚ) = ((2 : ℕ) : ℚ) - 1 + (k : ℚ) / 2 ∨
              (m : ℚ) = ((k - 1 : ℕ) : ℚ) * (((2 : ℕ) : ℚ) - 1) + (k : ℚ) / 2) ∧ Odd k) := by
          rintro ⟨h1 | h2, _⟩
          · exact hnot_half 1 (by push_cast at h1 ⊢; linarith)
          · exact hnot_half ((k - 1 : ℕ) : ℤ) (by push_cast at h2 ⊢; linarith)
        have hno_half2' :
            ¬(2 = 2 ∧ Odd k ∧ ∃ u : ℕ, 1 ≤ u ∧ u ≤ k - 1 ∧
              (m : ℚ) = (u : ℚ) + (k : ℚ) / 2) := by
          rintro ⟨_, _, u, _, _, hu⟩
          exact hnot_half (u : ℤ) (by push_cast; exact hu)
        rw [or_iff_left hno_half2', or_iff_left hno_half1']
        constructor
        · intro hEul
          by_contra hnot
          push Not at hnot
          obtain ⟨h1, h2, h3⟩ := hnot
          by_cases hk3 : k = 3
          · subst hk3
            have htw3_0 : twoPseudoSymbolWeight 3 (0 : ZMod 3) = 3 := by decide
            have htw3_1 : twoPseudoSymbolWeight 3 (1 : ZMod 3) = 2 := by decide
            have htw3_2 : twoPseudoSymbolWeight 3 (2 : ZMod 3) = 4 := by decide
            have hm_lo2 : 2 ≤ m := by omega
            have hm_hi4 : m ≤ 4 := by
              have : (3 - 1) * 2 = 4 := by decide
              omega
            have hm_ne2 : m ≠ 2 := fun h ↦ h1 (by exact_mod_cast h)
            have hm_ne4 : m ≠ 4 := fun h ↦ h2 (by rw [h]; norm_num)
            have hm3 : m = 3 := by omega
            subst hm3
            let a := blockTuple3 (n := 2) 0 (0 : ZMod 3) (2 : ZMod 3) (1 : ZMod 3)
            let b := blockTuple3 (n := 2) 0 (0 : ZMod 3) (0 : ZMod 3) (0 : ZMod 3)
            have ha : pseudoWeight a = (3 : ℚ) := by
              have hcast : ((6 : ℕ) : ℚ) / 2 = (3 : ℚ) := by norm_num
              rw [← hcast, pseudoWeight_eq_iff_twoPseudoWeight_eq,
                twoPseudoWeight_blockTuple3 0 (by omega), htw3_2, htw3_1]
              norm_num
            have hb : pseudoWeight b = (3 : ℚ) := by
              have hcast : ((6 : ℕ) : ℚ) / 2 = (3 : ℚ) := by norm_num
              rw [← hcast, pseudoWeight_eq_iff_twoPseudoWeight_eq,
                twoPseudoWeight_blockTuple3 0 (by omega), htw3_0]
            have hsh := isCyclicShiftOf_of_isEulerian_odd hk hodd le_rfl (3 : ℚ) hEul ha hb
            have hcnt := isCyclicShiftOf_symm_coord_count (by omega) hsh (0 : ZMod 3)
            change nonHalfValCount 0 a = nonHalfValCount 0 b at hcnt
            rw [nonHalfValCount_blockTuple3 0 (by omega),
              nonHalfValCount_blockTuple3 0 (by omega)] at hcnt
            simp [show (2 : ZMod 3) ≠ 0 by decide, show (1 : ZMod 3) ≠ 0 by decide] at hcnt
          · have hk5 : 5 ≤ k := by rcases hodd with ⟨ck, hk_eq⟩; omega
            have hm_ge2 : 2 ≤ m := by omega
            have hm_le2k : m ≤ (k - 1) * 2 := by omega
            have hm_ne2 : m ≠ 2 := fun h ↦ h1 (by exact_mod_cast h)
            have hm_ne3 : m ≠ 3 := fun h ↦ hk3 (h3 (.inl (by exact_mod_cast h)))
            have hm_lo : 4 ≤ m := by omega
            have hm_ne_top : m ≠ 2 * (k - 1) := fun h ↦ h2 (by rw [h]; push_cast; ring)
            have hm_ne_top1 : m ≠ 2 * (k - 1) - 1 := fun h ↦ hk3 (h3 (.inr (by
              rw [h, Nat.cast_sub (by omega : 1 ≤ 2 * (k - 1)), Nat.cast_mul, Nat.cast_ofNat,
                Nat.cast_one]
              ring)))
            have hm_hi : m ≤ 2 * k - 4 := by omega
            by_cases hm_low_half : m ≤ k
            · let u := m - 1
              have hu_lo : 1 ≤ u := by dsimp [u]; omega
              have hu_hi : u < k := by dsimp [u]; omega
              have hum1_lo : 1 ≤ u - 1 := by dsimp [u]; omega
              have hum1_hi : u - 1 < k := by dsimp [u]; omega
              let a := blockTuple3 (n := 2) 0 0 (u : ZMod k) 1
              let b := blockTuple3 (n := 2) 0 0 ((u - 1 : ℕ) : ZMod k) (2 : ZMod k)
              have ha : pseudoWeight a = (m : ℚ) := by
                have hcast : ((2 * m : ℕ) : ℚ) / 2 = (m : ℚ) := by push_cast; ring
                rw [← hcast, pseudoWeight_eq_iff_twoPseudoWeight_eq,
                  twoPseudoWeight_blockTuple3 0 (by omega),
                  twoPseudoSymbolWeight_natCast hk u hu_lo hu_hi, twoPseudoSymbolWeight_one hk,
                  Nat.zero_mul, Nat.zero_add]
                dsimp [u]; omega
              have hb : pseudoWeight b = (m : ℚ) := by
                have hcast : ((2 * m : ℕ) : ℚ) / 2 = (m : ℚ) := by push_cast; ring
                rw [← hcast, pseudoWeight_eq_iff_twoPseudoWeight_eq,
                  twoPseudoWeight_blockTuple3 0 (by omega),
                  twoPseudoSymbolWeight_natCast hk (u - 1) hum1_lo hum1_hi,
                  twoPseudoSymbolWeight_two hk,
                  Nat.zero_mul, Nat.zero_add]
                dsimp [u]; omega
              have hsh := isCyclicShiftOf_of_isEulerian_odd hk hodd le_rfl (m : ℚ) hEul ha hb
              have hcnt := isCyclicShiftOf_symm_coord_count (by omega) hsh (1 : ZMod k)
              change nonHalfValCount 1 a = nonHalfValCount 1 b at hcnt
              rw [nonHalfValCount_blockTuple3 0 (by omega),
                nonHalfValCount_blockTuple3 0 (by omega)] at hcnt
              have hu_ne1 : (u : ZMod k) ≠ 1 := by
                simpa using natCast_ne_natCast_zmod (k := k) (a := u) (b := 1)
                  hu_hi (by omega) (by dsimp [u]; omega)
              have hum1_ne1 : ((u - 1 : ℕ) : ZMod k) ≠ 1 := by
                simpa using natCast_ne_natCast_zmod (k := k) (a := u - 1) (b := 1)
                  hum1_hi (by omega) (by dsimp [u]; omega)
              have h2_ne1 : (2 : ZMod k) ≠ 1 := by
                simpa using natCast_ne_natCast_zmod (k := k) (a := 2) (b := 1)
                  (by omega) (by omega) (by omega)
              simp [hu_ne1, hum1_ne1, h2_ne1] at hcnt
            · let u := m - (k - 1)
              have hu_lo : 1 ≤ u := by dsimp [u]; omega
              have hu_hi : u < k := by dsimp [u]; omega
              have hup1_lo : 1 ≤ u + 1 := by omega
              have hup1_hi : u + 1 < k := by dsimp [u]; omega
              let a := blockTuple3 (n := 2) 1 ((k - 1 : ℕ) : ZMod k) (u : ZMod k) 1
              let b := blockTuple3 (n := 2) 0 0 ((k - 2 : ℕ) : ZMod k) ((u + 1 : ℕ) : ZMod k)
              have ha : pseudoWeight a = (m : ℚ) := by
                have hcast : ((2 * m : ℕ) : ℚ) / 2 = (m : ℚ) := by push_cast; ring
                rw [← hcast, pseudoWeight_eq_iff_twoPseudoWeight_eq,
                  twoPseudoWeight_blockTuple3 1 (by omega),
                  twoPseudoSymbolWeight_natCast hk (k - 1) (by omega) (by omega),
                  twoPseudoSymbolWeight_natCast hk u hu_lo hu_hi, twoPseudoSymbolWeight_one hk,
                  Nat.one_mul]
                dsimp [u]; omega
              have hb : pseudoWeight b = (m : ℚ) := by
                have hcast : ((2 * m : ℕ) : ℚ) / 2 = (m : ℚ) := by push_cast; ring
                rw [← hcast, pseudoWeight_eq_iff_twoPseudoWeight_eq,
                  twoPseudoWeight_blockTuple3 0 (by omega),
                  twoPseudoSymbolWeight_natCast hk (k - 2) (by omega) (by omega),
                  twoPseudoSymbolWeight_natCast hk (u + 1) hup1_lo hup1_hi,
                  Nat.zero_mul, Nat.zero_add]
                dsimp [u]; omega
              let c := ((k - 1 : ℕ) : ZMod k)
              have hsh := isCyclicShiftOf_of_isEulerian_odd hk hodd le_rfl (m : ℚ) hEul ha hb
              have hcnt := isCyclicShiftOf_symm_coord_count (by omega) hsh c
              change nonHalfValCount c a = nonHalfValCount c b at hcnt
              rw [nonHalfValCount_blockTuple3 1 (by omega),
                nonHalfValCount_blockTuple3 0 (by omega)] at hcnt
              have hu_ne : (u : ZMod k) ≠ c :=
                natCast_ne_natCast_zmod hu_hi (by omega) (by dsimp [u]; omega)
              have hkm2_ne : ((k - 2 : ℕ) : ZMod k) ≠ c :=
                natCast_ne_natCast_zmod (by omega) (by omega) (by omega)
              have hup1_ne : ((u + 1 : ℕ) : ZMod k) ≠ c :=
                natCast_ne_natCast_zmod hup1_hi (by omega) (by dsimp [u]; omega)
              have hc_self : ((k - 1 : ℕ) : ZMod k) = c := rfl
              simp only [hc_self, ↓reduceIte, hu_ne, hkm2_ne, hup1_ne, ite_self,
                Nat.sub_self, add_zero] at hcnt
              omega
        · rintro (hr | hr | ⟨hr | hr, hk3⟩)
          · rw [hr]; exact isEulerian_pseudoWeight_case_i hk le_rfl _ (.inl rfl)
          · rw [hr]; exact isEulerian_pseudoWeight_case_i hk le_rfl _ (.inr rfl)
          · rw [hr]; exact isEulerian_pseudoWeight_case_ii_low (by omega) le_rfl
          · rw [hr]; exact isEulerian_pseudoWeight_case_ii_high (by omega) le_rfl
      · constructor
        · intro hEul
          obtain ⟨w, hw⟩ := exists_tuple_of_pseudoWeightSubgraph_isEulerian le_rfl _ hEul
          rw [pseudoWeight_eq_iff_twoPseudoWeight_eq, twoPseudoWeight_def, Fin.sum_univ_two] at hw
          have hcase : (∃ x : ZMod k, x ≠ 0 ∧ (coord w 0 = 0 ∧ coord w 1 = x ∨
              coord w 1 = 0 ∧ coord w 0 = x)) := by
            by_cases h0 : coord w 0 = 0
            · refine ⟨coord w 1, fun h1 ↦ ?_, .inl ⟨h0, rfl⟩⟩
              rw [h0, h1] at hw; simp only [twoPseudoSymbolWeight_def, ↓reduceIte] at hw
              rcases hodd with ⟨ck, hk_eq⟩; omega
            · by_cases h1 : coord w 1 = 0
              · exact ⟨coord w 0, h0, .inr ⟨h1, rfl⟩⟩
              · exfalso; simp only [twoPseudoSymbolWeight_def, h0, h1, ↓reduceIte] at hw; omega
          obtain ⟨x, hx_nz, ⟨h0, h1⟩ | ⟨h1, h0⟩⟩ := hcase
          · let m := x.val
            have hm1 : 1 ≤ m := Nat.pos_of_ne_zero fun hv ↦ hx_nz ((ZMod.val_eq_zero _).mp hv)
            have hmk : m ≤ k - 1 := Nat.le_pred_of_lt (ZMod.val_lt _)
            have hm_eq : 2 * m + k = 2 * q + 1 := by
              rw [h0, h1] at hw
              simp only [twoPseudoSymbolWeight_def, ↓reduceIte, hx_nz] at hw
              dsimp [m]; omega
            refine .inr (.inr (.inr (.inr ⟨rfl, hodd, m, hm1, hmk, ?_⟩)))
            dsimp [r]
            have hq_cast : ((2 * q + 1 : ℕ) : ℚ) = ((2 * m + k : ℕ) : ℚ) := by
              exact_mod_cast hm_eq.symm
            rw [hq_cast]; push_cast; ring
          · let m := x.val
            have hm1 : 1 ≤ m := Nat.pos_of_ne_zero fun hv ↦ hx_nz ((ZMod.val_eq_zero _).mp hv)
            have hmk : m ≤ k - 1 := Nat.le_pred_of_lt (ZMod.val_lt _)
            have hm_eq : 2 * m + k = 2 * q + 1 := by
              rw [h0, h1] at hw
              simp only [twoPseudoSymbolWeight_def, ↓reduceIte, hx_nz] at hw
              dsimp [m]; omega
            refine .inr (.inr (.inr (.inr ⟨rfl, hodd, m, hm1, hmk, ?_⟩)))
            dsimp [r]
            have hq_cast : ((2 * q + 1 : ℕ) : ℚ) = ((2 * m + k : ℕ) : ℚ) := by
              exact_mod_cast hm_eq.symm
            rw [hq_cast]; push_cast; ring
        · rintro (hr | hr | ⟨hr | hr, _⟩ | ⟨hr | hr, _⟩ | ⟨_, _, m, hm1, hmk, hr⟩)
          · exfalso; have := congrArg (fun z : ℚ ↦ 2 * z) hr; dsimp [r] at this
            have hq2 : ((2 * q + 1 : ℕ) : ℚ) = ((4 : ℕ) : ℚ) := by
              push_cast at this ⊢; linarith
            have hnat : 2 * q + 1 = 4 := Nat.cast_injective hq2
            omega
          · exfalso; have := congrArg (fun z : ℚ ↦ 2 * z) hr; dsimp [r] at this
            have hq2 : ((2 * q + 1 : ℕ) : ℚ) = (((k - 1) * 4 : ℕ) : ℚ) := by
              push_cast at this ⊢; linarith
            have hnat : 2 * q + 1 = (k - 1) * 4 := Nat.cast_injective hq2
            omega
          · exfalso; have := congrArg (fun z : ℚ ↦ 2 * z) hr; dsimp [r] at this
            have hq2 : ((2 * q + 1 : ℕ) : ℚ) = ((6 : ℕ) : ℚ) := by
              push_cast at this ⊢; linarith
            have hnat : 2 * q + 1 = 6 := Nat.cast_injective hq2
            omega
          · exfalso; have := congrArg (fun z : ℚ ↦ 2 * z) hr; dsimp [r] at this
            have hq2 : ((2 * q + 1 : ℕ) : ℚ) = (((k - 1) * 4 - 2 : ℕ) : ℚ) := by
              rw [Nat.cast_sub (by omega : 2 ≤ (k - 1) * 4), Nat.cast_mul, Nat.cast_ofNat]
              push_cast at this ⊢; linarith
            have hnat : 2 * q + 1 = (k - 1) * 4 - 2 := Nat.cast_injective hq2
            omega
          · rw [hr]; exact isEulerian_pseudoWeight_case_iii_low hk hodd le_rfl
          · rw [hr]; exact isEulerian_pseudoWeight_case_iii_high hk hodd le_rfl
          · rw [hr]; exact isEulerian_pseudoWeight_case_iv hk hodd m hm1 hmk

/-- Joint non-vacuity witness for `theorem_P_characteristic_a` on the non-degenerate parameter
triple `(k, n, t) = (3, 3, 6)` (`r = 3`): all standing and local hypotheses hold simultaneously
and $P_3^{3,3}(2)$ is Eulerian. -/
theorem witness_theorem_P_characteristic_a :
    let k : ℕ := 3
    let n : ℕ := 3
    let t : ℕ := 6
    let r : ℚ := (t : ℚ) / 2
    NeZero k ∧ 3 ≤ k ∧ 2 ≤ n ∧ (Even k → Even t) ∧
      2 * n ≤ t ∧ t ≤ 2 * ((k - 1) * n) ∧ r = 3 ∧
      IsEulerianSubgraph (pseudoWeightSubgraph (k := k) (by decide : 2 ≤ n) r r) := by
  intro k n t r
  refine ⟨inferInstance, by decide, by decide,
    fun hev ↦ absurd hev (by decide), by decide, by decide, by norm_num [r], ?_⟩
  have hiff := theorem_P_characteristic_a (k := 3) (n := 3) (t := 6)
    (by decide) (by decide) (fun hev ↦ absurd hev (by decide)) (by decide) (by decide)
  exact hiff.mpr (.inl (by norm_num))

/-- Non-vacuity witness for clause (iv) of `theorem_P_characteristic_a` at `(k, n, t) = (5, 2, 9)`
($r = 9 / 2 = 2 + 5 / 2$): all hypotheses of Theorem 5.4 hold, clause (iv) is satisfied with
$i = 2$, and $P_5^{9/2, 9/2}(1)$ is Eulerian. -/
theorem witness_theorem_P_characteristic_a_clause_iv :
    let k : ℕ := 5
    let n : ℕ := 2
    let t : ℕ := 9
    let r : ℚ := (t : ℚ) / 2
    NeZero k ∧ 3 ≤ k ∧ 2 ≤ n ∧ (Even k → Even t) ∧
      2 * n ≤ t ∧ t ≤ 2 * ((k - 1) * n) ∧ r = 9 / 2 ∧
      (n = 2 ∧ Odd k ∧ ∃ m : ℕ, 1 ≤ m ∧ m ≤ k - 1 ∧ r = (m : ℚ) + (k : ℚ) / 2) ∧
      IsEulerianSubgraph (pseudoWeightSubgraph (k := 5) (by decide : 2 ≤ 2) (9 / 2) (9 / 2)) := by
  intro k n t r
  have hr : r = 9 / 2 := by dsimp only [r, t]; norm_num
  have hcl : n = 2 ∧ Odd k ∧ ∃ m : ℕ, 1 ≤ m ∧ m ≤ k - 1 ∧ r = (m : ℚ) + (k : ℚ) / 2 :=
    ⟨rfl, ⟨2, rfl⟩, 2, by decide, by decide, by dsimp only [r, t, k]; norm_num⟩
  refine ⟨inferInstance, by decide, by decide, fun hev ↦ absurd hev (by decide),
    by decide, by decide, hr, hcl, ?_⟩
  have hiff := theorem_P_characteristic_a (k := 5) (n := 2) (t := 9)
    (by decide) (by decide) (fun hev ↦ absurd hev (by decide)) (by decide) (by decide)
  have h9 : ((9 : ℕ) : ℚ) / 2 = (9 / 2 : ℚ) := by norm_num
  rw [← h9]
  exact hiff.mpr (.inr (.inr (.inr (.inr hcl))))

end Theorem5_4

end Papers.arxiv_2607_22350
