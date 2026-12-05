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
import Papers.arxiv_2607_22350.PseudoweightConstantOddEven
import Papers.arxiv_2607_22350.PseudoweightConstantOddZero

/-!
# Single-Level Constant-Pseudoweight Characterization: Odd-$k$ Lower Half (Theorem 5.4)

This module proves the lower-half necessity lemma `theorem_P_characteristic_a_odd_lower` for odd
$k \ge 3$ and $n \ge 3$ in Theorem 5.4 of Chris J Mitchell
and Peter R Wild, *Weight-constrained universal sequences* (arXiv:2607.22350v4):

- `theorem_P_characteristic_a_odd_lower`: if odd $k \ge 3$, $n \ge 3$, $2n \le t \le kn$, and
  $P_k^{t/2, t/2}(n-1)$ is Eulerian, then $t/2$ falls into one of the three families (i)–(iii)
  of Theorem 5.4.

## Source correspondence

Corresponds to the odd-$k$ ($n \ge 3$) case of Theorem 5.4
of `arXiv:2607.22350v4`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2607_22350

open Finset Function Relation

section Theorem5_1OddLower

private lemma odd_lower_odd_t_lo {k n q : ℕ} [NeZero k] (hk : 3 ≤ k) (hn : 3 ≤ n)
    (hEul : IsEulerianSubgraph (pseudoWeightSubgraph (k := k) (by omega : 2 ≤ n)
      (((2 * q + 1 : ℕ) : ℚ) / 2) (((2 * q + 1 : ℕ) : ℚ) / 2))) :
    2 * (n - 1) + k ≤ 2 * q + 1 := by
  have hn2 : 2 ≤ n := by omega
  obtain ⟨w, hw⟩ := exists_tuple_of_pseudoWeightSubgraph_isEulerian hn2 _ hEul
  rw [pseudoWeight_eq_iff_twoPseudoWeight_eq] at hw
  have hex0 : ∃ p : Fin n, coord w p = 0 := by
    by_contra hno0
    push Not at hno0
    have hev : Even (twoPseudoWeight w) :=
      Finset.even_sum _ fun i _ ↦ by simp [twoPseudoSymbolWeight_def, hno0 i]
    obtain ⟨d, hd⟩ := hev
    omega
  obtain ⟨p, hp0⟩ := hex0
  have her :
      2 * (n - 1) ≤ ∑ j ∈ Finset.univ.erase p, twoPseudoSymbolWeight k (coord w j) := by
    calc 2 * (n - 1) = ∑ _j ∈ Finset.univ.erase p, 2 := by
          rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ p),
            Finset.card_univ, Fintype.card_fin, smul_eq_mul, Nat.mul_comm]
      _ ≤ ∑ j ∈ Finset.univ.erase p, twoPseudoSymbolWeight k (coord w j) :=
          Finset.sum_le_sum fun j _ ↦ twoPseudoSymbolWeight_ge_two hk _
  have hp_w : twoPseudoSymbolWeight k (coord w p) = k := by
    simp [hp0, twoPseudoSymbolWeight_def]
  rw [← hw, twoPseudoWeight_def, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ p),
    hp_w, Nat.add_comm (2 * (n - 1)) k]
  exact Nat.add_le_add_left her k

private lemma odd_lower_odd_t_rem_even {k q : ℕ} (hodd : Odd k) :
    Even (2 * q + 1 - k) := by
  rcases hodd with ⟨c, rfl⟩
  exact ⟨q - c, by omega⟩

private lemma odd_lower_odd_t_hd_lo {k n q d : ℕ} (hw_lo : 2 * (n - 1) + k ≤ 2 * q + 1)
    (hd : 2 * q + 1 - k = d + d) (h4 : 2 * q + 1 ≠ 2 * (n - 1) + k) :
    n ≤ d := by
  omega

private lemma odd_lower_odd_t_kn_le {k n : ℕ} (hk : 3 ≤ k) (hn : 3 ≤ n) :
    k * n ≤ 3 * k + 2 * ((k - 1) * (n - 3)) := by
  have h1 : k * n = k * (n - 3) + 3 * k := by
    have hn_eq : n = (n - 3) + 3 := by omega
    calc k * n = k * ((n - 3) + 3) := by rw [← hn_eq]
      _ = k * (n - 3) + 3 * k := by ring
  have h2 : k * (n - 3) ≤ 2 * (k - 1) * (n - 3) :=
    Nat.mul_le_mul_right (n - 3) (by omega)
  have h3 : 2 * (k - 1) * (n - 3) = 2 * ((k - 1) * (n - 3)) := by ring
  omega

private lemma odd_lower_odd_t_hd_hi {k n q d : ℕ} (hk : 3 ≤ k) (hn : 3 ≤ n)
    (ht_mid : 2 * q + 1 ≤ k * n) (hd : 2 * q + 1 - k = d + d) :
    d ≤ (k - 1) * (n - 1) := by
  have hkn_le := odd_lower_odd_t_kn_le hk hn
  have h1 : (k - 1) * (n - 1) = (k - 1) * (n - 3) + 2 * (k - 1) := by
    have hn_eq : n - 1 = (n - 3) + 2 := by omega
    calc (k - 1) * (n - 1) = (k - 1) * ((n - 3) + 2) := by rw [← hn_eq]
      _ = (k - 1) * (n - 3) + 2 * (k - 1) := by ring
  omega

private lemma odd_lower_odd_t_ub {k n q d : ℕ} (hk : 3 ≤ k)
    (hw_lo : 2 * (n - 1) + k ≤ 2 * q + 1) (hd : 2 * q + 1 - k = d + d)
    (hd_hi : d ≤ (k - 1) * (n - 1)) (h5 : 2 * q + 1 ≠ 2 * ((k - 1) * (n - 1)) + k) :
    d - (n - 1) < (k - 2) * (n - 1) := by
  have hexp : (k - 1) * (n - 1) = (k - 2) * (n - 1) + (n - 1) := by
    have hk1 : k - 1 = (k - 2) + 1 := by omega
    calc (k - 1) * (n - 1) = ((k - 2) + 1) * (n - 1) := by rw [← hk1]
      _ = (k - 2) * (n - 1) + (n - 1) := by ring
  omega

private lemma odd_lower_odd_t_hu_hi {k x : ℕ} (hk : 3 ≤ k) :
    x % (k - 2) + 1 ≤ k - 2 :=
  Nat.succ_le_of_lt (Nat.mod_lt x (by omega))

private lemma odd_lower_odd_t_hd_decomp {k n d : ℕ} (hd_lo : n ≤ d) :
    d = (n - 1) + (d - (n - 1)) / (k - 2) * (k - 2) +
      ((d - (n - 1)) % (k - 2) + 1) - 1 := by
  have hdiv := Nat.div_add_mod (d - (n - 1)) (k - 2)
  have hcomm : (k - 2) * ((d - (n - 1)) / (k - 2)) =
      (d - (n - 1)) / (k - 2) * (k - 2) := Nat.mul_comm _ _
  omega

private lemma odd_lower_odd_t_ha_arith {k n q d s u : ℕ} (hk : 3 ≤ k) (hn : 3 ≤ n)
    (hw_lo : 2 * (n - 1) + k ≤ 2 * q + 1) (hd : 2 * q + 1 - k = d + d)
    (hs_lt : s < n - 1) (hu_lo : 1 ≤ u)
    (hd_decomp : d = (n - 1) + s * (k - 2) + u - 1) :
    s * (2 * (k - 1)) + 2 * u + k + (n - s - 2) * 2 = 2 * q + 1 := by
  have hmul : s * (2 * (k - 1)) = 2 * (s * (k - 2)) + 2 * s := by
    have hkm : k - 1 = (k - 2) + 1 := by omega
    rw [hkm]
    ring
  omega

private lemma odd_lower_odd_t_ha {k n q d s u : ℕ} (hk : 3 ≤ k) (hn : 3 ≤ n)
    (hw_lo : 2 * (n - 1) + k ≤ 2 * q + 1) (hd : 2 * q + 1 - k = d + d)
    (hs_lt : s < n - 1) (hu_lo : 1 ≤ u) (hu_hi : u ≤ k - 2)
    (hd_decomp : d = (n - 1) + s * (k - 2) + u - 1) :
    pseudoWeight (blockTuple4 (n := n) s ((k - 1 : ℕ) : ZMod k) (u : ZMod k) 0 1) =
      ((2 * q + 1 : ℕ) : ℚ) / 2 := by
  rw [pseudoWeight_eq_iff_twoPseudoWeight_eq, twoPseudoWeight_blockTuple4 s (by omega),
    twoPseudoSymbolWeight_natCast hk (k - 1) (by omega) (by omega),
    twoPseudoSymbolWeight_natCast hk u hu_lo (by omega),
    twoPseudoSymbolWeight_one hk]
  simp only [twoPseudoSymbolWeight_def, ↓reduceIte]
  exact odd_lower_odd_t_ha_arith hk hn hw_lo hd hs_lt hu_lo hd_decomp

private lemma odd_lower_odd_t_s0_arith {k n q d u : ℕ} (hk : 3 ≤ k) (hn : 3 ≤ n)
    (hnot3 : ¬3 * k + 2 * (n - 3) ≤ 2 * q + 1) (hw_lo : 2 * (n - 1) + k ≤ 2 * q + 1)
    (hd : 2 * q + 1 - k = d + d) (hd_lo : n ≤ d) (hu_hi : u ≤ k - 2)
    (hu_def : u = (d - (n - 1)) % (k - 2) + 1) :
    2 ≤ u ∧ 5 ≤ k ∧ 2 * u + k + (n - 2) * 2 = 2 * q + 1 := by
  have hlt : d - (n - 1) < k - 2 := by omega
  have hd_s0 : d = (n - 1) + u - 1 := by
    rw [hu_def, Nat.mod_eq_of_lt hlt]
    omega
  have hu2 : 2 ≤ u := by omega
  have hk5 : 5 ≤ k := by omega
  exact ⟨hu2, hk5, by omega⟩

private lemma odd_lower_odd_t_lt_threeZero {k n q d u : ℕ} [NeZero k] (hk : 3 ≤ k)
    (hodd : Odd k) (hn : 3 ≤ n) (hnot3 : ¬3 * k + 2 * (n - 3) ≤ 2 * q + 1)
    (hw_lo : 2 * (n - 1) + k ≤ 2 * q + 1) (hd : 2 * q + 1 - k = d + d) (hd_lo : n ≤ d)
    (hu_hi : u ≤ k - 2) (hu_def : u = (d - (n - 1)) % (k - 2) + 1)
    (hEul : IsEulerianSubgraph (pseudoWeightSubgraph (k := k) (by omega : 2 ≤ n)
      (((2 * q + 1 : ℕ) : ℚ) / 2) (((2 * q + 1 : ℕ) : ℚ) / 2))) :
    False := by
  obtain ⟨hu2, hk5, hsum_eq⟩ :=
    odd_lower_odd_t_s0_arith hk hn hnot3 hw_lo hd hd_lo hu_hi hu_def
  have ha0 :
      pseudoWeight (blockTuple4 (n := n) 0 0 (u : ZMod k) 0 1) =
        ((2 * q + 1 : ℕ) : ℚ) / 2 := by
    rw [pseudoWeight_eq_iff_twoPseudoWeight_eq, twoPseudoWeight_blockTuple4 0 (by omega),
      twoPseudoSymbolWeight_natCast hk u (by omega) (by omega),
      twoPseudoSymbolWeight_one hk]
    simp only [twoPseudoSymbolWeight_def, ↓reduceIte]
    rw [Nat.zero_mul, Nat.zero_add, Nat.sub_zero]
    exact hsum_eq
  have hb0 :
      pseudoWeight (blockTuple4 (n := n) 0 0 0 (u : ZMod k) 1) =
        ((2 * q + 1 : ℕ) : ℚ) / 2 := by
    rw [pseudoWeight_eq_iff_twoPseudoWeight_eq, twoPseudoWeight_blockTuple4 0 (by omega),
      twoPseudoSymbolWeight_natCast hk u (by omega) (by omega),
      twoPseudoSymbolWeight_one hk]
    simp only [twoPseudoSymbolWeight_def, ↓reduceIte]
    rw [Nat.zero_mul, Nat.zero_add, Nat.sub_zero, Nat.add_comm k (2 * u)]
    exact hsum_eq
  have hsh := isCyclicShiftOf_of_isEulerian_odd hk hodd (by omega : 2 ≤ n) _ hEul ha0 hb0
  exact not_isCyclicShiftOf_blockTuple4_swap hk5 hn hu2 hu_hi hsh

private lemma odd_lower_odd_t {k n q : ℕ} [NeZero k] (hk : 3 ≤ k)
    (hodd : Odd k) (hn : 3 ≤ n) (ht_mid : 2 * q + 1 ≤ k * n)
    (hEul : IsEulerianSubgraph (pseudoWeightSubgraph (k := k) (by omega : 2 ≤ n)
      (((2 * q + 1 : ℕ) : ℚ) / 2) (((2 * q + 1 : ℕ) : ℚ) / 2))) :
    2 * q + 1 = 2 * n ∨ 2 * q + 1 = 2 * ((k - 1) * n) ∨
      ((2 * q + 1 = 2 * (n + 1) ∨ 2 * q + 1 = 2 * ((k - 1) * n - 1)) ∧ k ≠ 3) ∨
      2 * q + 1 = 2 * (n - 1) + k ∨ 2 * q + 1 = 2 * ((k - 1) * (n - 1)) + k := by
  by_contra hnot
  push Not at hnot
  obtain ⟨_, _, _, h4, h5⟩ := hnot
  have hw_lo : 2 * (n - 1) + k ≤ 2 * q + 1 := odd_lower_odd_t_lo hk hn hEul
  obtain ⟨d, hd⟩ := odd_lower_odd_t_rem_even (q := q) hodd
  have hd_lo : n ≤ d := odd_lower_odd_t_hd_lo hw_lo hd h4
  have hd_hi : d ≤ (k - 1) * (n - 1) := odd_lower_odd_t_hd_hi hk hn ht_mid hd
  have h_ub : d - (n - 1) < (k - 2) * (n - 1) := odd_lower_odd_t_ub hk hw_lo hd hd_hi h5
  let s := (d - (n - 1)) / (k - 2)
  let u := (d - (n - 1)) % (k - 2) + 1
  have hs_lt : s < n - 1 := Nat.div_lt_of_lt_mul h_ub
  have hu_lo : 1 ≤ u := Nat.le_add_left 1 _
  have hu_hi : u ≤ k - 2 := odd_lower_odd_t_hu_hi hk
  have hd_decomp : d = (n - 1) + s * (k - 2) + u - 1 :=
    odd_lower_odd_t_hd_decomp (k := k) hd_lo
  clear h4 h5 h_ub
  by_cases h3z : 3 * k + 2 * (n - 3) ≤ 2 * q + 1
  · have ha :
        pseudoWeight (blockTuple4 (n := n) s ((k - 1 : ℕ) : ZMod k) (u : ZMod k) 0 1) =
          ((2 * q + 1 : ℕ) : ℚ) / 2 :=
      odd_lower_odd_t_ha hk hn hw_lo hd hs_lt hu_lo hu_hi hd_decomp
    exact odd_lower_odd_t_threeZero_false hk hodd hn ht_mid h3z hd hs_lt hu_lo hu_hi
      hEul ha
  · exact odd_lower_odd_t_lt_threeZero hk hodd hn h3z hw_lo hd hd_lo hu_hi rfl hEul

/-- Helper for Theorem 5.4 (odd $k \ge 3$, $n \ge 3$, lower half $2r \le kn$): if $P_k^{r,r}(n-1)$
is Eulerian, then $r$ satisfies one of the three conditions (i)–(iii). -/
lemma theorem_P_characteristic_a_odd_lower {k n t : ℕ} [NeZero k] (hk : 3 ≤ k)
    (hodd : Odd k) (hn : 3 ≤ n) (ht_lo : 2 * n ≤ t) (ht_mid : t ≤ k * n)
    (hEul : IsEulerianSubgraph (pseudoWeightSubgraph (k := k) (by omega : 2 ≤ n)
      ((t : ℚ) / 2) ((t : ℚ) / 2))) :
    t = 2 * n ∨ t = 2 * ((k - 1) * n) ∨
      ((t = 2 * (n + 1) ∨ t = 2 * ((k - 1) * n - 1)) ∧ k ≠ 3) ∨
      t = 2 * (n - 1) + k ∨ t = 2 * ((k - 1) * (n - 1)) + k := by
  rcases Nat.even_or_odd t with ⟨m, rfl⟩ | ⟨q, rfl⟩
  · exact theorem_P_characteristic_a_odd_lower_even_t hk hodd hn ht_lo ht_mid hEul
  · exact odd_lower_odd_t hk hodd hn ht_mid hEul

end Theorem5_1OddLower

end Papers.arxiv_2607_22350
