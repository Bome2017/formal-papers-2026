module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manuel-Alejandro Reyes Jiménez, "A
   Fibonacci theorem for Collatz trajectories via modular graph structure", arXiv:2606.02621,
   https://arxiv.org/abs/2606.02621. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_02621.ModularGraph
public import Mathlib.NumberTheory.Padics.PadicVal.Basic

/-!
# Modular Path Structure, Cycle Progression Separation, and $2$-Adic Rigidity

This module formalizes the modular path theorem, its cycle-separation corollary, $2$-adic
level rigidity, and confinement of odd trajectories to the effective subgraph
$G' = G[\{1, 2, 4, 5\}]$ from Section 4 of the paper.

Every declaration in this module is proved under standard Lean axioms (zero `sorry`, zero
custom axioms).

## Main declarations

- `binaryEncoding_eq_zero_iff_two_pow_dvd`, `hammingWeight_eq_zero_iff_pow_two_dvd`,
  `one_le_hammingWeight_iff_not_two_pow_dvd`:
  vanishing of the $k$-bit parity encoding and Hamming weight iff $2^k \mid n$.
- `modularLevel_add_two_pow`, `modularLevel_add_two_pow_of_not_dvd`,
  `modularLevel_add_two_pow_of_dvd_even`, `modularLevel_add_two_pow_of_dvd_odd`,
  `modularLevel_add_two_pow_succ`, `modularLevel_add_two_pow_succ_of_not_dvd`,
  `modularLevel_add_two_pow_succ_of_dvd_even`, `modularLevel_add_two_pow_succ_of_dvd_odd`,
  `modularLevel_add_two_pow_eq_iff`:
  the modular path theorem describing the exact modulo-$6$ action of $+2^m$ and $+2^{m+1}$
  on every modular level $h_i(n)$ ($1 \le i \le m$).
- `not_iterate_collatzInt_add_mul_two_pow_eq_self`,
  `modularLevel_add_mul_two_pow_succ_eq_one_iff`,
  `iterate_collatzInt_add_mul_two_pow_eq_self_iff_eq_zero`,
  `cycle_progression_separation`, `cycle_progression_unique_of_lt_six`:
  non-existence of shifted fixed points $n + k \cdot 2^m$ when $6 \nmid k$ and separation of
  length-$m$ cycles by multiples of $6 \cdot 2^m$.
- `modularLevel_add_two_pow_of_padicValInt_le`,
  `modularLevel_add_mul_two_pow_of_padicValInt_le`,
  `modularLevel_add_mul_two_pow_of_odd`:
  $2$-adic rigidity preserving levels $i \ge v_2(n) + 2$ ($i \le m$), and constancy of the
  odd-integer suffix $(h_2, \dots, h_m)$ along $n + k \cdot 2^m$.
- `modularLevel_two_of_odd`, `mem_effectiveVertexSet_of_adj`,
  `modularLevel_mem_effectiveVertexSet_of_odd`, `modularLevel_ne_zero_and_ne_three_of_odd`,
  `EffectiveWalk`, `effectiveWalkEquivVertexChain`, `effectiveWalkFromTwo`,
  `effectiveWalkFromTwo_start`, `effectiveWalkFromTwo_finish`, `effectiveWalkFromTwo_length`,
  `effectiveWalkFromTwo_vertex`, `effectiveWalkFromTwo_add_mul_two_pow`:
  confinement of odd trajectories from level $2$ onwards to the effective subgraph $G'$ and
  the lifted invariant walk from level $2$.

## Source correspondence

- `sec4_block_structure.tex`:
  - `\label{thm:camino-modular}`: `binaryEncoding_eq_zero_iff_two_pow_dvd`,
    `hammingWeight_eq_zero_iff_pow_two_dvd`, `modularLevel_add_two_pow`,
    `modularLevel_add_two_pow_succ`, `modularLevel_add_two_pow_eq_iff`.
  - `\label{cor:ciclos}` and Remark: `not_iterate_collatzInt_add_mul_two_pow_eq_self`,
    `modularLevel_add_mul_two_pow_succ_eq_one_iff`,
    `iterate_collatzInt_add_mul_two_pow_eq_self_iff_eq_zero`,
    `cycle_progression_separation`, `cycle_progression_unique_of_lt_six`.
  - `\label{cor:rigidez-2adica}`: `modularLevel_add_two_pow_of_padicValInt_le`,
    `modularLevel_add_mul_two_pow_of_padicValInt_le`, `modularLevel_add_mul_two_pow_of_odd`.
  - `\label{cor:subgrafo-efectivo}`: `modularLevel_two_of_odd`,
    `mem_effectiveVertexSet_of_adj`, `modularLevel_mem_effectiveVertexSet_of_odd`,
    `modularLevel_ne_zero_and_ne_three_of_odd`, `EffectiveWalk`, `effectiveWalkFromTwo`,
    `effectiveWalkFromTwo_add_mul_two_pow`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2606_02621

/-! ### 1. Vanishing of Binary Encoding and Modular Path Theorem -/

private lemma iterate_collatzInt_zero (j : ℕ) : collatzInt^[j] 0 = 0 := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply', ih]
    exact collatzInt_two_mul 0

private lemma binaryEncoding_zero (k : ℕ) : binaryEncoding k 0 = 0 := by
  ext j
  rw [binaryEncoding_apply, collatzParityBit_def, iterate_collatzInt_zero]
  simp

private lemma zmod_two_eq_zero_or_one (b : ZMod 2) : b = 0 ∨ b = 1 := by
  fin_cases b
  · exact Or.inl rfl
  · exact Or.inr rfl

private lemma zmod_six_cases (a : ZMod 6) :
    a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 ∨ a = 5 := by
  fin_cases a
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr (Or.inl rfl))
  · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))

private lemma zmod_six_two_pow_of_pos {e : ℕ} (he : 1 ≤ e) :
    (2 : ZMod 6) ^ e = if e % 2 = 1 then 2 else 4 := by
  induction e with
  | zero => omega
  | succ k ih =>
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · decide
    · have ih' := ih hk
      rw [pow_succ, ih']
      by_cases hpar : k % 2 = 1
      · have hk1 : (k + 1) % 2 ≠ 1 := by omega
        simp only [hpar, ↓reduceIte, hk1]
        decide
      · have hk1 : (k + 1) % 2 = 1 := by omega
        simp only [hpar, ↓reduceIte, hk1]
        decide

private lemma zmod_six_three_pow_of_pos {s : ℕ} (hs : 1 ≤ s) :
    (3 : ZMod 6) ^ s = 3 := by
  induction s with
  | zero => omega
  | succ k ih =>
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · decide
    · rw [pow_succ, ih hk]
      decide

private lemma two_pow_mul_three_pow_zmod_six {a s : ℕ} (ha : 1 ≤ a) (hs : 1 ≤ s) :
    ((2 : ℤ) ^ a * 3 ^ s : ZMod 6) = 0 := by
  push_cast
  have h2 : (2 : ZMod 6) ^ a = 2 * (2 : ZMod 6) ^ (a - 1) := by
    have ha_eq : a = (a - 1) + 1 := by omega
    conv_lhs => rw [ha_eq, pow_succ']
  have h3 : (3 : ZMod 6) ^ s = 3 * (3 : ZMod 6) ^ (s - 1) := by
    have hs_eq : s = (s - 1) + 1 := by omega
    conv_lhs => rw [hs_eq, pow_succ']
  rw [h2, h3]
  have h6 : (6 : ZMod 6) = 0 := by decide
  calc
    (2 * (2 : ZMod 6) ^ (a - 1)) * (3 * (3 : ZMod 6) ^ (s - 1))
        = 6 * ((2 : ZMod 6) ^ (a - 1) * (3 : ZMod 6) ^ (s - 1)) := by ring
    _ = 0 := by rw [h6, zero_mul]

/-- The `k`-bit binary encoding of `n` vanishes iff `2 ^ k ∣ n`. -/
theorem binaryEncoding_eq_zero_iff_two_pow_dvd (k : ℕ) (n : ℤ) :
    binaryEncoding k n = 0 ↔ (2 : ℤ) ^ k ∣ n := by
  rw [← binaryEncoding_zero k, binaryEncoding_eq_iff_modEq, Int.modEq_iff_dvd, zero_sub, dvd_neg]

/-- The Hamming weight of `binaryEncoding k n` vanishes iff `2 ^ k ∣ n`. -/
theorem hammingWeight_eq_zero_iff_pow_two_dvd (k : ℕ) (n : ℤ) :
    hammingWeight (binaryEncoding k n) = 0 ↔ (2 : ℤ) ^ k ∣ n := by
  rw [← binaryEncoding_eq_zero_iff_two_pow_dvd, hammingWeight_def, Finset.sum_eq_zero_iff]
  constructor
  · intro h
    ext j
    have hj : (binaryEncoding k n j).val = 0 := h j (Finset.mem_univ j)
    exact (ZMod.val_eq_zero (binaryEncoding k n j)).mp hj
  · intro h j _
    rw [h]
    rfl

/-- The Hamming weight of `binaryEncoding k n` is positive iff `¬ (2 : ℤ) ^ k ∣ n`. -/
theorem one_le_hammingWeight_iff_not_two_pow_dvd (k : ℕ) (n : ℤ) :
    1 ≤ hammingWeight (binaryEncoding k n) ↔ ¬ (2 : ℤ) ^ k ∣ n := by
  rw [Nat.one_le_iff_ne_zero, ne_eq, hammingWeight_eq_zero_iff_pow_two_dvd]

/-- Modular path theorem (displacement `+ 2 ^ m`): exact piecewise formula in `ZMod 6` for
`modularLevel (n + 2 ^ m) i` whenever `1 ≤ i ≤ m`. -/
theorem modularLevel_add_two_pow {m i : ℕ} (hi1 : 1 ≤ i) (him : i ≤ m) (n : ℤ) :
    modularLevel (n + 2 ^ m) i =
      if ¬ (2 : ℤ) ^ (i - 1) ∣ n then modularLevel n i
      else if (m + i) % 2 = 0 then modularLevel n i + 2
      else modularLevel n i + 4 := by
  have hm_eq : (i - 1) + (m - i + 1) = m := by omega
  have htr := iterate_collatzInt_add_mul_two_pow (i - 1) (m - i + 1) n 1
  rw [hm_eq, one_mul, one_mul] at htr
  have hlev :
      modularLevel (n + 2 ^ m) i =
        modularLevel n i +
          (((2 : ℤ) ^ (m - i + 1) * 3 ^ hammingWeight (binaryEncoding (i - 1) n) : ℤ) :
            ZMod 6) := by
    rw [modularLevel_def, modularLevel_def, htr, Int.cast_add]
  rw [hlev]
  by_cases hdvd : (2 : ℤ) ^ (i - 1) ∣ n
  · simp only [hdvd, not_true_eq_false, ↓reduceIte]
    have hs0 : hammingWeight (binaryEncoding (i - 1) n) = 0 :=
      (hammingWeight_eq_zero_iff_pow_two_dvd (i - 1) n).mpr hdvd
    rw [hs0, pow_zero, mul_one]
    push_cast
    rw [zmod_six_two_pow_of_pos (by omega : 1 ≤ m - i + 1)]
    by_cases hpar : (m + i) % 2 = 0
    · have hexp_odd : (m - i + 1) % 2 = 1 := by omega
      simp only [hpar, hexp_odd, ↓reduceIte]
    · have hexp_even : (m - i + 1) % 2 ≠ 1 := by omega
      simp only [hpar, hexp_even, ↓reduceIte]
  · simp only [hdvd, not_false_eq_true, ↓reduceIte]
    have hs : 1 ≤ hammingWeight (binaryEncoding (i - 1) n) :=
      (one_le_hammingWeight_iff_not_two_pow_dvd (i - 1) n).mpr hdvd
    have hdiff :
        (((2 : ℤ) ^ (m - i + 1) * 3 ^ hammingWeight (binaryEncoding (i - 1) n) : ℤ) :
          ZMod 6) = 0 := by
      push_cast
      exact two_pow_mul_three_pow_zmod_six (by omega) hs
    rw [hdiff, add_zero]

/-- Modular path theorem (`+ 2 ^ m`, non-divisibility case): if `¬ (2 : ℤ) ^ (i - 1) ∣ n`,
then `modularLevel (n + 2 ^ m) i = modularLevel n i`. -/
theorem modularLevel_add_two_pow_of_not_dvd {m i : ℕ} (hi1 : 1 ≤ i) (him : i ≤ m) {n : ℤ}
    (hdvd : ¬ (2 : ℤ) ^ (i - 1) ∣ n) :
    modularLevel (n + 2 ^ m) i = modularLevel n i := by
  rw [modularLevel_add_two_pow hi1 him n]
  simp [hdvd]

/-- Modular path theorem (`+ 2 ^ m`, even-parity divisibility case): if `(2 : ℤ) ^ (i - 1) ∣ n`
and `(m + i) % 2 = 0`, then `modularLevel (n + 2 ^ m) i = modularLevel n i + 2`. -/
theorem modularLevel_add_two_pow_of_dvd_even {m i : ℕ} (hi1 : 1 ≤ i) (him : i ≤ m) {n : ℤ}
    (hdvd : (2 : ℤ) ^ (i - 1) ∣ n) (hpar : (m + i) % 2 = 0) :
    modularLevel (n + 2 ^ m) i = modularLevel n i + 2 := by
  rw [modularLevel_add_two_pow hi1 him n]
  simp [hdvd, hpar]

/-- Modular path theorem (`+ 2 ^ m`, odd-parity divisibility case): if `(2 : ℤ) ^ (i - 1) ∣ n`
and `(m + i) % 2 = 1`, then `modularLevel (n + 2 ^ m) i = modularLevel n i + 4`. -/
theorem modularLevel_add_two_pow_of_dvd_odd {m i : ℕ} (hi1 : 1 ≤ i) (him : i ≤ m) {n : ℤ}
    (hdvd : (2 : ℤ) ^ (i - 1) ∣ n) (hpar : (m + i) % 2 = 1) :
    modularLevel (n + 2 ^ m) i = modularLevel n i + 4 := by
  rw [modularLevel_add_two_pow hi1 him n]
  have hne : (m + i) % 2 ≠ 0 := by omega
  simp [hdvd, hne]

/-- Modular path theorem (displacement `+ 2 ^ (m + 1)`): exact piecewise formula in `ZMod 6` for
`modularLevel (n + 2 ^ (m + 1)) i` whenever `1 ≤ i ≤ m`. -/
theorem modularLevel_add_two_pow_succ {m i : ℕ} (hi1 : 1 ≤ i) (him : i ≤ m) (n : ℤ) :
    modularLevel (n + 2 ^ (m + 1)) i =
      if ¬ (2 : ℤ) ^ (i - 1) ∣ n then modularLevel n i
      else if (m + i) % 2 = 0 then modularLevel n i + 4
      else modularLevel n i + 2 := by
  rw [modularLevel_add_two_pow hi1 (Nat.le_succ_of_le him) n]
  by_cases hdvd : (2 : ℤ) ^ (i - 1) ∣ n
  · simp only [hdvd, not_true_eq_false, ↓reduceIte]
    by_cases hpar : (m + i) % 2 = 0
    · have hpar_succ : (m + 1 + i) % 2 ≠ 0 := by omega
      simp only [hpar, hpar_succ, ↓reduceIte]
    · have hpar_succ : (m + 1 + i) % 2 = 0 := by omega
      simp only [hpar, hpar_succ, ↓reduceIte]
  · simp only [hdvd, not_false_eq_true, ↓reduceIte]

/-- Modular path theorem (`+ 2 ^ (m + 1)`, non-divisibility case). -/
theorem modularLevel_add_two_pow_succ_of_not_dvd {m i : ℕ} (hi1 : 1 ≤ i) (him : i ≤ m) {n : ℤ}
    (hdvd : ¬ (2 : ℤ) ^ (i - 1) ∣ n) :
    modularLevel (n + 2 ^ (m + 1)) i = modularLevel n i := by
  rw [modularLevel_add_two_pow_succ hi1 him n]
  simp [hdvd]

/-- Modular path theorem (`+ 2 ^ (m + 1)`, even-parity divisibility case). -/
theorem modularLevel_add_two_pow_succ_of_dvd_even {m i : ℕ} (hi1 : 1 ≤ i) (him : i ≤ m) {n : ℤ}
    (hdvd : (2 : ℤ) ^ (i - 1) ∣ n) (hpar : (m + i) % 2 = 0) :
    modularLevel (n + 2 ^ (m + 1)) i = modularLevel n i + 4 := by
  rw [modularLevel_add_two_pow_succ hi1 him n]
  simp [hdvd, hpar]

/-- Modular path theorem (`+ 2 ^ (m + 1)`, odd-parity divisibility case). -/
theorem modularLevel_add_two_pow_succ_of_dvd_odd {m i : ℕ} (hi1 : 1 ≤ i) (him : i ≤ m) {n : ℤ}
    (hdvd : (2 : ℤ) ^ (i - 1) ∣ n) (hpar : (m + i) % 2 = 1) :
    modularLevel (n + 2 ^ (m + 1)) i = modularLevel n i + 2 := by
  rw [modularLevel_add_two_pow_succ hi1 him n]
  have hne : (m + i) % 2 ≠ 0 := by omega
  simp [hdvd, hne]

/-- Level-preservation criterion under `+ 2 ^ m`: for `1 ≤ i ≤ m`, `modularLevel (n + 2 ^ m) i`
agrees with `modularLevel n i` iff `¬ (2 : ℤ) ^ (i - 1) ∣ n`. -/
theorem modularLevel_add_two_pow_eq_iff {m i : ℕ} (hi1 : 1 ≤ i) (him : i ≤ m) (n : ℤ) :
    modularLevel (n + 2 ^ m) i = modularLevel n i ↔ ¬ (2 : ℤ) ^ (i - 1) ∣ n := by
  rw [modularLevel_add_two_pow hi1 him n]
  by_cases hdvd : (2 : ℤ) ^ (i - 1) ∣ n
  · simp only [hdvd, not_true_eq_false, ↓reduceIte, iff_false]
    by_cases hpar : (m + i) % 2 = 0
    · simp only [hpar, ↓reduceIte, add_eq_left]
      decide
    · simp only [hpar, ↓reduceIte, add_eq_left]
      decide
  · simp only [hdvd, not_false_eq_true, ↓reduceIte]

/-! ### 2. Cycle Non-Coincidence and Arithmetic-Progression Separation -/

private lemma not_two_pow_dvd_of_odd {m : ℕ} (hm : 1 ≤ m) {n : ℤ} (hn : Odd n) :
    ¬ (2 : ℤ) ^ m ∣ n := by
  intro hdvd
  have h2pow : (2 : ℤ) ∣ (2 : ℤ) ^ m := dvd_pow_self (2 : ℤ) (by omega)
  have h2n : (2 : ℤ) ∣ n := dvd_trans h2pow hdvd
  rcases h2n with ⟨q, rfl⟩
  rcases hn with ⟨r, hr⟩
  omega

private lemma hammingWeight_pos_of_odd {m : ℕ} (hm : 1 ≤ m) {n : ℤ} (hn : Odd n) :
    1 ≤ hammingWeight (binaryEncoding m n) :=
  (one_le_hammingWeight_iff_not_two_pow_dvd m n).mpr (not_two_pow_dvd_of_odd hm hn)

/-- Adding an integer multiple of `2 ^ e` (`e ≥ 1`) preserves oddness. -/
theorem odd_add_mul_two_pow {n : ℤ} (hn : Odd n) {e : ℕ} (he : 1 ≤ e) (k : ℤ) :
    Odd (n + k * 2 ^ e) := by
  rcases hn with ⟨r, rfl⟩
  have hpow : (2 : ℤ) ^ e = 2 * 2 ^ (e - 1) := by
    have he_eq : e = (e - 1) + 1 := by omega
    conv_lhs => rw [he_eq, pow_succ']
  refine ⟨r + k * 2 ^ (e - 1), ?_⟩
  rw [hpow]
  ring

/-- Modulo-`6` endpoint characterization for shifted trajectories: when `m ≥ 1`, `n` is odd, and
`T^m(n) = n`, the endpoints `h_{m+1}(n + k * 2 ^ m)` and `h_1(n + k * 2 ^ m)` match in `ZMod 6`
iff `6 ∣ k`. -/
theorem modularLevel_add_mul_two_pow_succ_eq_one_iff {m : ℕ} {n k : ℤ}
    (hm : 1 ≤ m) (hn : Odd n) (hcyc : collatzInt^[m] n = n) :
    modularLevel (n + k * 2 ^ m) (m + 1) = modularLevel (n + k * 2 ^ m) 1 ↔ (6 : ℤ) ∣ k := by
  have hs : 1 ≤ hammingWeight (binaryEncoding m n) := hammingWeight_pos_of_odd hm hn
  have htr := iterate_collatzInt_add_mul_two_pow m 0 n k
  simp only [add_zero, pow_zero, mul_one] at htr
  have hlhs :
      modularLevel (n + k * 2 ^ m) (m + 1) = (n : ZMod 6) + (k : ZMod 6) * 3 := by
    rw [modularLevel_add_one, htr, hcyc]
    push_cast
    rw [zmod_six_three_pow_of_pos hs]
  have hrhs :
      modularLevel (n + k * 2 ^ m) 1 = (n : ZMod 6) + (k : ZMod 6) * (2 : ZMod 6) ^ m := by
    rw [modularLevel_one]
    push_cast
    rfl
  rw [hlhs, hrhs, add_left_cancel_iff, zmod_six_two_pow_of_pos hm]
  have hdvd_iff : (k : ZMod 6) = 0 ↔ (6 : ℤ) ∣ k := ZMod.intCast_zmod_eq_zero_iff_dvd k 6
  rw [← hdvd_iff]
  generalize (k : ZMod 6) = x
  by_cases hpar : m % 2 = 1
  · simp only [hpar, ↓reduceIte]
    rcases zmod_six_cases x with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  · simp only [hpar, ↓reduceIte]
    rcases zmod_six_cases x with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-- Cycle non-coincidence along progressions of difference `2 ^ m`: if `m ≥ 1`, `n` is odd, and
`T^m(n) = n`, then `T^m(n + k * 2 ^ m) ≠ n + k * 2 ^ m` whenever `¬ (6 : ℤ) ∣ k`. -/
theorem not_iterate_collatzInt_add_mul_two_pow_eq_self {m : ℕ} {n k : ℤ}
    (hm : 1 ≤ m) (hn : Odd n) (hcyc : collatzInt^[m] n = n) (hk : ¬ (6 : ℤ) ∣ k) :
    collatzInt^[m] (n + k * 2 ^ m) ≠ n + k * 2 ^ m := by
  intro hfix
  have hmod :
      modularLevel (n + k * 2 ^ m) (m + 1) = modularLevel (n + k * 2 ^ m) 1 := by
    rw [modularLevel_add_one, modularLevel_one, hfix]
  exact hk ((modularLevel_add_mul_two_pow_succ_eq_one_iff hm hn hcyc).mp hmod)

/-- Exact fixed-point characterization along progressions of difference `2 ^ m`: when `m ≥ 1`,
`n` is odd, and `T^m(n) = n`, `n + k * 2 ^ m` is fixed by `T^m` iff `k = 0`. -/
theorem iterate_collatzInt_add_mul_two_pow_eq_self_iff_eq_zero {m : ℕ} {n k : ℤ}
    (hm : 1 ≤ m) (hn : Odd n) (hcyc : collatzInt^[m] n = n) :
    collatzInt^[m] (n + k * 2 ^ m) = n + k * 2 ^ m ↔ k = 0 := by
  constructor
  · intro hfix
    have hs : 1 ≤ hammingWeight (binaryEncoding m n) := hammingWeight_pos_of_odd hm hn
    have htr := iterate_collatzInt_add_mul_two_pow m 0 n k
    simp only [add_zero, pow_zero, mul_one] at htr
    rw [htr, hcyc] at hfix
    have hmul : k * ((2 : ℤ) ^ m - 3 ^ hammingWeight (binaryEncoding m n)) = 0 := by
      linarith
    have hne : (2 : ℤ) ^ m - 3 ^ hammingWeight (binaryEncoding m n) ≠ 0 :=
      two_pow_sub_three_pow_ne_zero hs
    exact (mul_eq_zero.mp hmul).resolve_right hne
  · rintro rfl
    simpa using hcyc

/-- Separation of length-`m` cycles in progressions of step `2 ^ m`: any two odd-base fixed points
`n + k₁ * 2 ^ m` and `n + k₂ * 2 ^ m` satisfy `6 ∣ k₂ - k₁`. -/
theorem cycle_progression_separation {m : ℕ} {n k₁ k₂ : ℤ} (hm : 1 ≤ m) (hn : Odd n)
    (hk₁ : collatzInt^[m] (n + k₁ * 2 ^ m) = n + k₁ * 2 ^ m)
    (hk₂ : collatzInt^[m] (n + k₂ * 2 ^ m) = n + k₂ * 2 ^ m) :
    (6 : ℤ) ∣ k₂ - k₁ := by
  by_contra hndvd
  have hn₁ : Odd (n + k₁ * 2 ^ m) := odd_add_mul_two_pow hn hm k₁
  have hshift :
      n + k₂ * 2 ^ m = (n + k₁ * 2 ^ m) + (k₂ - k₁) * 2 ^ m := by
    ring
  rw [hshift] at hk₂
  exact not_iterate_collatzInt_add_mul_two_pow_eq_self hm hn₁ hk₁ hndvd hk₂

/-- Among six consecutive translates `n + k * 2 ^ m` (`0 ≤ k < 6`) of an odd integer `n`, at most
one can be fixed by `T^m`. -/
theorem cycle_progression_unique_of_lt_six {m : ℕ} {n k₁ k₂ : ℤ} (hm : 1 ≤ m) (hn : Odd n)
    (hk₁ : collatzInt^[m] (n + k₁ * 2 ^ m) = n + k₁ * 2 ^ m)
    (hk₂ : collatzInt^[m] (n + k₂ * 2 ^ m) = n + k₂ * 2 ^ m)
    (hk₁_nonneg : 0 ≤ k₁) (hk₁_lt : k₁ < 6) (hk₂_nonneg : 0 ≤ k₂) (hk₂_lt : k₂ < 6) :
    k₁ = k₂ := by
  obtain ⟨t, ht⟩ := cycle_progression_separation hm hn hk₁ hk₂
  have ht0 : t = 0 := by nlinarith
  omega

/-! ### 3. $2$-Adic Level Rigidity -/

private lemma not_two_pow_dvd_of_padicValInt_le {i : ℕ} {n : ℤ}
    (hn : n ≠ 0) (hi_low : padicValInt 2 n + 2 ≤ i) :
    ¬ (2 : ℤ) ^ (i - 1) ∣ n := by
  intro hdvd
  have h2ne1 : (2 : ℕ) ≠ 1 := by decide
  have hiff := padicValInt_dvd_iff_of_ne_one h2ne1 (i - 1) n
  have hdvd' : ((2 : ℕ) : ℤ) ^ (i - 1) ∣ n := by exact_mod_cast hdvd
  rcases hiff.mp hdvd' with rfl | hle
  · exact hn rfl
  · omega

/-- $2$-adic rigidity under `+ 2 ^ m`: for `n ≠ 0`, every level `i` with
`padicValInt 2 n + 2 ≤ i ≤ m` is preserved by adding `2 ^ m`. -/
theorem modularLevel_add_two_pow_of_padicValInt_le {m i : ℕ} {n : ℤ}
    (hn : n ≠ 0) (hi_low : padicValInt 2 n + 2 ≤ i) (hi_high : i ≤ m) :
    modularLevel (n + 2 ^ m) i = modularLevel n i :=
  modularLevel_add_two_pow_of_not_dvd (by omega) hi_high
    (not_two_pow_dvd_of_padicValInt_le hn hi_low)

/-- General progression form of $2$-adic rigidity: for `n ≠ 0` and `padicValInt 2 n + 2 ≤ i ≤ m`,
every translate `n + k * 2 ^ m` (`k : ℤ`) preserves `modularLevel _ i`. -/
theorem modularLevel_add_mul_two_pow_of_padicValInt_le {m i : ℕ} {n : ℤ}
    (hn : n ≠ 0) (hi_low : padicValInt 2 n + 2 ≤ i) (hi_high : i ≤ m) (k : ℤ) :
    modularLevel (n + k * 2 ^ m) i = modularLevel n i := by
  have hs : 1 ≤ hammingWeight (binaryEncoding (i - 1) n) :=
    (one_le_hammingWeight_iff_not_two_pow_dvd (i - 1) n).mpr
      (not_two_pow_dvd_of_padicValInt_le hn hi_low)
  have hm_eq : (i - 1) + (m - i + 1) = m := by omega
  have htr := iterate_collatzInt_add_mul_two_pow (i - 1) (m - i + 1) n k
  rw [hm_eq] at htr
  rw [modularLevel_def, modularLevel_def, htr]
  push_cast
  have hzero :
      ((2 : ZMod 6) ^ (m - i + 1) * (3 : ZMod 6) ^ hammingWeight (binaryEncoding (i - 1) n)) =
        0 := by
    exact_mod_cast two_pow_mul_three_pow_zmod_six (by omega : 1 ≤ m - i + 1) hs
  rw [mul_assoc, hzero, mul_zero, add_zero]

/-- Suffix rigidity for odd integers: for odd `n` and `2 ≤ i ≤ m`, `modularLevel (n + k * 2 ^ m) i`
is constant across all `k : ℤ`. -/
theorem modularLevel_add_mul_two_pow_of_odd {m i : ℕ} {n : ℤ}
    (hn : Odd n) (hi_low : 2 ≤ i) (hi_high : i ≤ m) (k : ℤ) :
    modularLevel (n + k * 2 ^ m) i = modularLevel n i := by
  have hndvd : ¬ (2 : ℤ) ^ (i - 1) ∣ n := not_two_pow_dvd_of_odd (by omega) hn
  have hs : 1 ≤ hammingWeight (binaryEncoding (i - 1) n) :=
    (one_le_hammingWeight_iff_not_two_pow_dvd (i - 1) n).mpr hndvd
  have hm_eq : (i - 1) + (m - i + 1) = m := by omega
  have htr := iterate_collatzInt_add_mul_two_pow (i - 1) (m - i + 1) n k
  rw [hm_eq] at htr
  rw [modularLevel_def, modularLevel_def, htr]
  push_cast
  have hzero :
      ((2 : ZMod 6) ^ (m - i + 1) * (3 : ZMod 6) ^ hammingWeight (binaryEncoding (i - 1) n)) =
        0 := by
    exact_mod_cast two_pow_mul_three_pow_zmod_six (by omega : 1 ≤ m - i + 1) hs
  rw [mul_assoc, hzero, mul_zero, add_zero]

/-! ### 4. Confinement to the Effective Subgraph $G'$ and Lifted Walks -/

/-- For every odd integer `n`, the second modular level `h_2(n)` equals `2` or `5`. -/
theorem modularLevel_two_of_odd {n : ℤ} (hn : Odd n) :
    modularLevel n 2 = 2 ∨ modularLevel n 2 = 5 := by
  rcases hn with ⟨k, rfl⟩
  rw [modularLevel_add_one, Function.iterate_one, collatzInt_two_mul_add_one]
  obtain ⟨q, hq⟩ : ∃ q : ℤ, q = k / 2 := ⟨_, rfl⟩
  obtain ⟨r, hr⟩ : ∃ r : ℤ, r = k % 2 := ⟨_, rfl⟩
  have hk : k = 2 * q + r := by omega
  have hr_cases : r = 0 ∨ r = 1 := by omega
  rw [hk]
  rcases hr_cases with rfl | rfl
  · left
    rw [show 3 * (2 * q + 0) + 2 = 6 * q + 2 by ring]
    push_cast
    rw [show (6 : ZMod 6) = 0 from by decide, zero_mul, zero_add]
  · right
    rw [show 3 * (2 * q + 1) + 2 = 6 * q + 5 by ring]
    push_cast
    rw [show (6 : ZMod 6) = 0 from by decide, zero_mul, zero_add]

/-- The effective vertex set `{1, 2, 4, 5}` is closed under outgoing arcs of `modularGraph`. -/
theorem mem_effectiveVertexSet_of_adj {u v : ZMod 6}
    (hu : u ∈ effectiveVertexSet) (huv : modularGraph.Adj u v) :
    v ∈ effectiveVertexSet := by
  rw [mem_effectiveVertexSet_iff] at hu
  rcases hu with rfl | rfl | rfl | rfl <;>
    rcases zmod_six_cases v with rfl | rfl | rfl | rfl | rfl | rfl <;>
    revert huv <;> decide

/-- Every odd integer enters and remains in `effectiveVertexSet` for all levels `i ≥ 2`. -/
theorem modularLevel_mem_effectiveVertexSet_of_odd {n : ℤ} (hn : Odd n) {i : ℕ} (hi : 2 ≤ i) :
    modularLevel n i ∈ effectiveVertexSet := by
  induction i, hi using Nat.le_induction with
  | base =>
    rw [mem_effectiveVertexSet_iff]
    rcases modularLevel_two_of_odd hn with h2 | h5
    · exact Or.inr (Or.inl h2)
    · exact Or.inr (Or.inr (Or.inr h5))
  | succ k hk ih =>
    exact mem_effectiveVertexSet_of_adj ih (modularGraph_adj_modularLevel (by omega))

/-- Membership in `effectiveVertexSet` is equivalent to avoiding `0` and `3`. -/
theorem mem_effectiveVertexSet_iff_ne_zero_and_ne_three (x : ZMod 6) :
    x ∈ effectiveVertexSet ↔ x ≠ 0 ∧ x ≠ 3 := by
  rw [mem_effectiveVertexSet_iff]
  rcases zmod_six_cases x with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-- For every odd integer `n` and every level `i ≥ 2`, `modularLevel n i` avoids `0` and `3`. -/
theorem modularLevel_ne_zero_and_ne_three_of_odd {n : ℤ} (hn : Odd n) {i : ℕ} (hi : 2 ≤ i) :
    modularLevel n i ≠ 0 ∧ modularLevel n i ≠ 3 :=
  (mem_effectiveVertexSet_iff_ne_zero_and_ne_three _).mp
    (modularLevel_mem_effectiveVertexSet_of_odd hn hi)

/-- Directed walks of exact length `len` in the effective subgraph `effectiveGraph`. -/
def EffectiveWalk (len : ℕ) : Type :=
  Σ u v : effectiveVertexSet,
    {p : TauCeti.ArrowWalk effectiveGraph.AdjHom u v // p.length = len}

/-- Definitional equality for `EffectiveWalk`. -/
lemma effectiveWalk_def (len : ℕ) :
    EffectiveWalk len =
      Σ u v : effectiveVertexSet,
        {p : TauCeti.ArrowWalk effectiveGraph.AdjHom u v // p.length = len} :=
  rfl

namespace EffectiveWalk

/-- Initial vertex of an effective walk. -/
def start {len : ℕ} (γ : EffectiveWalk len) : effectiveVertexSet :=
  γ.1

/-- Definitional equality for `EffectiveWalk.start`. -/
lemma start_def {len : ℕ} (γ : EffectiveWalk len) : γ.start = γ.1 :=
  rfl

/-- Terminal vertex of an effective walk. -/
def finish {len : ℕ} (γ : EffectiveWalk len) : effectiveVertexSet :=
  γ.2.1

/-- Definitional equality for `EffectiveWalk.finish`. -/
lemma finish_def {len : ℕ} (γ : EffectiveWalk len) : γ.finish = γ.2.1 :=
  rfl

/-- Underlying `TauCeti.ArrowWalk` of an effective walk. -/
def walk {len : ℕ} (γ : EffectiveWalk len) :
    TauCeti.ArrowWalk effectiveGraph.AdjHom γ.start γ.finish :=
  γ.2.2.1

/-- Definitional equality for `EffectiveWalk.walk`. -/
lemma walk_def {len : ℕ} (γ : EffectiveWalk len) : γ.walk = γ.2.2.1 :=
  rfl

/-- Length of the underlying walk of an effective walk. -/
theorem length_walk {len : ℕ} (γ : EffectiveWalk len) : γ.walk.length = len :=
  γ.2.2.2

/-- Structural extensionality for `EffectiveWalk`. -/
@[ext]
theorem ext {len : ℕ} {γ₁ γ₂ : EffectiveWalk len} (hstart : γ₁.start = γ₂.start)
    (hfinish : γ₁.finish = γ₂.finish) (hwalk : HEq γ₁.walk γ₂.walk) : γ₁ = γ₂ := by
  rcases γ₁ with ⟨u₁, v₁, p₁, hp₁⟩
  rcases γ₂ with ⟨u₂, v₂, p₂, hp₂⟩
  dsimp only [start, finish, walk] at hstart hfinish hwalk
  subst hstart hfinish
  cases eq_of_heq hwalk
  rfl

/-- Vertex-list extensionality for `EffectiveWalk`: two walks with identical vertex lists are
equal. -/
theorem ext_vertices {len : ℕ} {γ₁ γ₂ : EffectiveWalk len}
    (h : γ₁.walk.vertices = γ₂.walk.vertices) : γ₁ = γ₂ := by
  have hhead : γ₁.start = γ₂.start := by
    have h1 : γ₁.walk.vertices.head? = some γ₁.start :=
      @Quiver.Path.vertices_head? _ ⟨effectiveGraph.AdjHom⟩ _ _ γ₁.walk
    have h2 : γ₂.walk.vertices.head? = some γ₂.start :=
      @Quiver.Path.vertices_head? _ ⟨effectiveGraph.AdjHom⟩ _ _ γ₂.walk
    rw [h] at h1
    exact Option.some.inj (h1.symm.trans h2)
  have hlast : γ₁.finish = γ₂.finish := by
    have h1 := γ₁.walk.vertices_getLast?
    have h2 := γ₂.walk.vertices_getLast?
    rw [h] at h1
    exact Option.some.inj (h1.symm.trans h2)
  rcases γ₁ with ⟨u₁, v₁, p₁, hp₁⟩
  rcases γ₂ with ⟨u₂, v₂, p₂, hp₂⟩
  dsimp only [start, finish, walk] at hhead hlast h
  subst hhead hlast
  have hp : p₁ = p₂ :=
    @TauCeti.ArrowWalk.vertices_injective _ effectiveGraph.AdjHom
      (fun _ _ ↦ inferInstance) _ _ p₁ p₂ h
  subst hp
  rfl

/-- Decidable equality on `EffectiveWalk len` via vertex lists. -/
instance instDecidableEqEffectiveWalk (len : ℕ) : DecidableEq (EffectiveWalk len) :=
  fun γ₁ γ₂ ↦
    decidable_of_iff (γ₁.walk.vertices = γ₂.walk.vertices)
      ⟨ext_vertices, fun h ↦ by subst h; rfl⟩

/-- The `j`-th vertex visited by an effective walk `γ : EffectiveWalk len`. -/
def vertex {len : ℕ} (γ : EffectiveWalk len) (j : Fin (len + 1)) : effectiveVertexSet :=
  γ.walk.vertices[j.1]'(by
    have hv : γ.walk.vertices.length = γ.walk.length + 1 :=
      @Quiver.Path.vertices_length _ ⟨effectiveGraph.AdjHom⟩ _ _ γ.walk
    have hl := γ.length_walk
    omega)

/-- Definitional equality for `EffectiveWalk.vertex`. -/
lemma vertex_def {len : ℕ} (γ : EffectiveWalk len) (j : Fin (len + 1)) :
    γ.vertex j =
      γ.walk.vertices[j.1]'(by
        have hv : γ.walk.vertices.length = γ.walk.length + 1 :=
          @Quiver.Path.vertices_length _ ⟨effectiveGraph.AdjHom⟩ _ _ γ.walk
        have hl := γ.length_walk
        omega) :=
  rfl

/-- The initial vertex `γ.vertex 0` equals `γ.start`. -/
@[simp]
theorem vertex_zero {len : ℕ} (γ : EffectiveWalk len) : γ.vertex 0 = γ.start := by
  rw [vertex_def]
  have hhead : γ.walk.vertices.head? = some γ.start :=
    @Quiver.Path.vertices_head? _ ⟨effectiveGraph.AdjHom⟩ _ _ γ.walk
  have hne : γ.walk.vertices ≠ [] :=
    @Quiver.Path.vertices_ne_nil _ ⟨effectiveGraph.AdjHom⟩ _ _ γ.walk
  rw [List.head?_eq_some_iff] at hhead
  rcases hhead with ⟨tl, hverts⟩
  simp only [Fin.val_zero]
  have hv0 : γ.walk.vertices[0]'(List.length_pos_of_ne_nil hne) = γ.start := by
    simp [hverts]
  exact hv0

/-- The terminal vertex `γ.vertex (Fin.last len)` equals `γ.finish`. -/
@[simp]
theorem vertex_last {len : ℕ} (γ : EffectiveWalk len) :
    γ.vertex (Fin.last len) = γ.finish := by
  rw [vertex_def]
  have hv : γ.walk.vertices.length = γ.walk.length + 1 :=
    @Quiver.Path.vertices_length _ ⟨effectiveGraph.AdjHom⟩ _ _ γ.walk
  have hl := γ.length_walk
  have hlast := γ.walk.vertices_getLast?
  have hne : γ.walk.vertices ≠ [] :=
    @Quiver.Path.vertices_ne_nil _ ⟨effectiveGraph.AdjHom⟩ _ _ γ.walk
  rw [List.getLast?_eq_some_getLast hne, Option.some.injEq] at hlast
  simpa [List.getLast_eq_getElem, hv, hl] using hlast

end EffectiveWalk

/-- Construct a directed walk in `effectiveGraph` from a valid vertex chain of length `len`. -/
def effectiveArrowWalkOfVertexChain :
    ∀ (len : ℕ) (v : Fin (len + 1) → effectiveVertexSet)
      (_hv : ∀ j : Fin len, effectiveGraph.Adj (v j.castSucc) (v j.succ)),
      TauCeti.ArrowWalk effectiveGraph.AdjHom (v 0) (v (Fin.last len))
  | 0, v, _ => TauCeti.ArrowWalk.nil (v 0)
  | len + 1, v, hv =>
    let p := effectiveArrowWalkOfVertexChain len (fun j ↦ v j.castSucc) (fun j ↦ by
      simpa [Fin.castSucc_succ] using hv j.castSucc)
    have he : effectiveGraph.Adj (v (Fin.last len).castSucc) (v (Fin.last (len + 1))) := by
      have hsucc : (Fin.last len : Fin (len + 1)).succ = Fin.last (len + 1) := by
        ext
        simp
      simpa [hsucc] using hv (Fin.last len)
    p.cons ⟨he⟩

/-- Length of `effectiveArrowWalkOfVertexChain len v hv`. -/
theorem length_effectiveArrowWalkOfVertexChain :
    ∀ (len : ℕ) (v : Fin (len + 1) → effectiveVertexSet)
      (hv : ∀ j : Fin len, effectiveGraph.Adj (v j.castSucc) (v j.succ)),
      (effectiveArrowWalkOfVertexChain len v hv).length = len
  | 0, _, _ => rfl
  | len + 1, v, hv => by
    change (effectiveArrowWalkOfVertexChain len (fun j ↦ v j.castSucc) _).length + 1 = len + 1
    rw [length_effectiveArrowWalkOfVertexChain len]

/-- Vertex list of `effectiveArrowWalkOfVertexChain len v hv` equals `List.ofFn v`. -/
theorem vertices_effectiveArrowWalkOfVertexChain :
    ∀ (len : ℕ) (v : Fin (len + 1) → effectiveVertexSet)
      (hv : ∀ j : Fin len, effectiveGraph.Adj (v j.castSucc) (v j.succ)),
      (effectiveArrowWalkOfVertexChain len v hv).vertices = List.ofFn v
  | 0, v, _ => by
    simp [effectiveArrowWalkOfVertexChain, List.ofFn_succ]
  | len + 1, v, hv => by
    have ih :=
      vertices_effectiveArrowWalkOfVertexChain len (fun j ↦ v j.castSucc) (fun j ↦ by
        simpa [Fin.castSucc_succ] using hv j.castSucc)
    change (TauCeti.ArrowWalk.cons
        (effectiveArrowWalkOfVertexChain len (fun j ↦ v j.castSucc) _) _).vertices =
      List.ofFn v
    rw [TauCeti.ArrowWalk.vertices_cons, ih]
    conv_rhs => rw [List.ofFn_succ']

/-- Canonical equivalence between `EffectiveWalk len` and valid length-`len` vertex chains in
`effectiveGraph`. -/
def effectiveWalkEquivVertexChain (len : ℕ) :
    EffectiveWalk len ≃
      {v : Fin (len + 1) → effectiveVertexSet //
        ∀ j : Fin len, effectiveGraph.Adj (v j.castSucc) (v j.succ)} where
  toFun γ :=
    ⟨fun j ↦ γ.vertex j, fun j ↦ by
      have hchain : γ.walk.vertices.IsChain effectiveGraph.Adj :=
        effectiveGraph.isChain_vertices γ.walk
      have hv : γ.walk.vertices.length = γ.walk.length + 1 :=
        @Quiver.Path.vertices_length _ ⟨effectiveGraph.AdjHom⟩ _ _ γ.walk
      have hl := γ.length_walk
      have hget := (List.isChain_iff_getElem.mp hchain) j.1 (by omega)
      simpa [EffectiveWalk.vertex_def] using hget⟩
  invFun v :=
    ⟨v.1 0, v.1 (Fin.last len), effectiveArrowWalkOfVertexChain len v.1 v.2,
      length_effectiveArrowWalkOfVertexChain len v.1 v.2⟩
  left_inv γ := by
    apply EffectiveWalk.ext_vertices
    change (effectiveArrowWalkOfVertexChain len (fun j ↦ γ.vertex j) _).vertices =
      γ.walk.vertices
    rw [vertices_effectiveArrowWalkOfVertexChain]
    apply List.ext_getElem
    · have hv : γ.walk.vertices.length = γ.walk.length + 1 :=
        @Quiver.Path.vertices_length _ ⟨effectiveGraph.AdjHom⟩ _ _ γ.walk
      have hl := γ.length_walk
      simp [hv, hl]
    · intro i hi₁ hi₂
      rw [List.getElem_ofFn]
      rfl
  right_inv v := by
    ext j
    let γ : EffectiveWalk len :=
      ⟨v.1 0, v.1 (Fin.last len), effectiveArrowWalkOfVertexChain len v.1 v.2,
        length_effectiveArrowWalkOfVertexChain len v.1 v.2⟩
    have hverts : γ.walk.vertices = List.ofFn v.1 :=
      vertices_effectiveArrowWalkOfVertexChain len v.1 v.2
    have hv : γ.vertex j = v.1 j := by
      rw [EffectiveWalk.vertex_def]
      simp_rw [hverts]
      rw [List.getElem_ofFn]
    exact congrArg Subtype.val hv

/-- Coordinate evaluation of `effectiveWalkEquivVertexChain`. -/
@[simp]
theorem effectiveWalkEquivVertexChain_apply (len : ℕ) (γ : EffectiveWalk len)
    (j : Fin (len + 1)) :
    (effectiveWalkEquivVertexChain len γ).1 j = γ.vertex j :=
  rfl

/-- Coordinate evaluation of `(effectiveWalkEquivVertexChain len).symm`. -/
@[simp]
theorem effectiveWalkEquivVertexChain_symm_vertex (len : ℕ)
    (v : {v : Fin (len + 1) → effectiveVertexSet //
      ∀ j : Fin len, effectiveGraph.Adj (v j.castSucc) (v j.succ)})
    (j : Fin (len + 1)) :
    ((effectiveWalkEquivVertexChain len).symm v).vertex j = v.1 j := by
  have h := congrArg (fun x ↦ x.1 j) ((effectiveWalkEquivVertexChain len).apply_symm_apply v)
  rw [effectiveWalkEquivVertexChain_apply] at h
  exact h

/-- Finite type instance on `EffectiveWalk len` via `effectiveWalkEquivVertexChain`. -/
instance instFintypeEffectiveWalk (len : ℕ) : Fintype (EffectiveWalk len) :=
  Fintype.ofEquiv _ (effectiveWalkEquivVertexChain len).symm

/-- For an odd integer `n`, the lifted length-`len` walk `(h_2(n), ..., h_{len + 2}(n))` in
`effectiveGraph`. -/
def effectiveWalkFromTwo (len : ℕ) {n : ℤ} (hn : Odd n) : EffectiveWalk len :=
  (effectiveWalkEquivVertexChain len).symm
    ⟨fun j ↦
        ⟨modularLevel n (j.1 + 2),
          modularLevel_mem_effectiveVertexSet_of_odd hn (by omega)⟩,
      fun j ↦ by
        rw [effectiveGraph_adj]
        simpa [Fin.val_castSucc, Fin.val_succ] using
          modularGraph_adj_modularLevel (n := n) (i := j.1 + 2) (by omega)⟩

/-- Definitional equality for `effectiveWalkFromTwo`. -/
lemma effectiveWalkFromTwo_def (len : ℕ) {n : ℤ} (hn : Odd n) :
    effectiveWalkFromTwo len hn =
      (effectiveWalkEquivVertexChain len).symm
        ⟨fun j ↦
            ⟨modularLevel n (j.1 + 2),
              modularLevel_mem_effectiveVertexSet_of_odd hn (by omega)⟩,
          fun j ↦ by
            rw [effectiveGraph_adj]
            simpa [Fin.val_castSucc, Fin.val_succ] using
              modularGraph_adj_modularLevel (n := n) (i := j.1 + 2) (by omega)⟩ :=
  rfl

/-- Initial vertex of `effectiveWalkFromTwo len hn` in `effectiveVertexSet`. -/
@[simp, grind =]
theorem effectiveWalkFromTwo_start (len : ℕ) {n : ℤ} (hn : Odd n) :
    (effectiveWalkFromTwo len hn).start =
      ⟨modularLevel n 2, modularLevel_mem_effectiveVertexSet_of_odd hn (le_refl 2)⟩ :=
  rfl

/-- Terminal vertex of `effectiveWalkFromTwo len hn` in `effectiveVertexSet`. -/
@[simp, grind =]
theorem effectiveWalkFromTwo_finish (len : ℕ) {n : ℤ} (hn : Odd n) :
    (effectiveWalkFromTwo len hn).finish =
      ⟨modularLevel n (len + 2), modularLevel_mem_effectiveVertexSet_of_odd hn (by omega)⟩ :=
  rfl

/-- Length of `effectiveWalkFromTwo len hn`. -/
@[simp, grind =]
theorem effectiveWalkFromTwo_length (len : ℕ) {n : ℤ} (hn : Odd n) :
    (effectiveWalkFromTwo len hn).walk.length = len :=
  (effectiveWalkFromTwo len hn).length_walk

/-- The `j`-th vertex of `effectiveWalkFromTwo len hn` is `modularLevel n (j.1 + 2)`. -/
@[simp, grind =]
theorem effectiveWalkFromTwo_vertex (len : ℕ) {n : ℤ} (hn : Odd n) (j : Fin (len + 1)) :
    (effectiveWalkFromTwo len hn).vertex j =
      ⟨modularLevel n (j.1 + 2),
        modularLevel_mem_effectiveVertexSet_of_odd hn (by omega)⟩ := by
  rw [effectiveWalkFromTwo_def, effectiveWalkEquivVertexChain_symm_vertex]

/-- Underlying `ZMod 6` value of the `j`-th vertex of `effectiveWalkFromTwo len hn`. -/
theorem effectiveWalkFromTwo_vertex_coe (len : ℕ) {n : ℤ} (hn : Odd n) (j : Fin (len + 1)) :
    ((effectiveWalkFromTwo len hn).vertex j).1 = modularLevel n (j.1 + 2) := by
  rw [effectiveWalkFromTwo_vertex]

/-- The lifted walk `effectiveWalkFromTwo len hn` always starts at `2` or `5`. -/
theorem effectiveWalkFromTwo_start_mem_two_five (len : ℕ) {n : ℤ} (hn : Odd n) :
    (effectiveWalkFromTwo len hn).start.1 = 2 ∨
      (effectiveWalkFromTwo len hn).start.1 = 5 := by
  rw [effectiveWalkFromTwo_start]
  exact modularLevel_two_of_odd hn

/-- Fixed-start `TauCeti.ArrowWalk` bundle in `effectiveGraph` induced by an odd integer `n`
from `modularLevel n 2` of length `len`. -/
def effectiveWalkFromTwoArrow (len : ℕ) {n : ℤ} (hn : Odd n) :
    Σ v : effectiveVertexSet,
      {p : TauCeti.ArrowWalk effectiveGraph.AdjHom
        ⟨modularLevel n 2, modularLevel_mem_effectiveVertexSet_of_odd hn (le_refl 2)⟩ v //
        p.length = len} :=
  ⟨(effectiveWalkFromTwo len hn).finish,
    ⟨(effectiveWalkFromTwo len hn).walk, (effectiveWalkFromTwo len hn).length_walk⟩⟩

/-- Invariance of `effectiveWalkFromTwo len` along the arithmetic progression
`n + k * 2 ^ (len + 2)` for odd `n`. -/
theorem effectiveWalkFromTwo_add_mul_two_pow (len : ℕ) {n : ℤ} (hn : Odd n) (k : ℤ)
    (hnk : Odd (n + k * 2 ^ (len + 2)) := odd_add_mul_two_pow hn (by omega) k) :
    effectiveWalkFromTwo len hnk = effectiveWalkFromTwo len hn := by
  rw [← (effectiveWalkEquivVertexChain len).injective.eq_iff, Subtype.ext_iff]
  ext j
  change ((effectiveWalkFromTwo len hnk).vertex j).1 =
    ((effectiveWalkFromTwo len hn).vertex j).1
  rw [effectiveWalkFromTwo_vertex_coe, effectiveWalkFromTwo_vertex_coe]
  exact modularLevel_add_mul_two_pow_of_odd hn (by omega : 2 ≤ j.1 + 2) (by omega) k

/-- Vertex-chain form `(h_2(n), ..., h_m(n))` in `effectiveVertexSet` for odd `n`. -/
def effectiveVertexChain (m : ℕ) {n : ℤ} (hn : Odd n) :
    Fin (m - 1) → effectiveVertexSet :=
  fun j ↦ ⟨modularLevel n (j.1 + 2), modularLevel_mem_effectiveVertexSet_of_odd hn (by omega)⟩

/-- Coordinate evaluation of `effectiveVertexChain`. -/
@[simp, grind =]
theorem effectiveVertexChain_apply (m : ℕ) {n : ℤ} (hn : Odd n) (j : Fin (m - 1)) :
    (effectiveVertexChain m hn j).1 = modularLevel n (j.1 + 2) :=
  rfl

/-- Connection between `effectiveWalkFromTwo` and `inducedModularPath m n` for `m ≥ 2`. -/
theorem effectiveWalkFromTwo_vertex_eq_inducedModularPath_vertex {m : ℕ} (hm : 2 ≤ m)
    {n : ℤ} (hn : Odd n) (j : Fin (m - 2 + 1)) :
    ((effectiveWalkFromTwo (m - 2) hn).vertex j).1 =
      (inducedModularPath m n).vertex ⟨j.1 + 1, by omega⟩ := by
  rw [effectiveWalkFromTwo_vertex_coe]
  have hv := congrFun (inducedModularPath_vertexChain m n) ⟨j.1 + 1, by omega⟩
  rw [modularPathEquivVertexChain_apply] at hv
  rw [hv, modularEncoding_apply_eq_modularLevel]

end Papers.arxiv_2606_02621
