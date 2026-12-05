module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jaël Champagne Gareau, Daniel Lemire,
   "Converting an Integer to a Decimal String in Under Two Nanoseconds", arXiv:2604.26019,
   https://arxiv.org/abs/2604.26019, DOI: https://doi.org/10.1002/spe.70079. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-!
# Floor Division, Multiplicative Remainders, and Constant-Divisor Shift Bounds

This module formalizes the real floor-division and floor-remainder operations, the
Champagne Gareau–Lemire remainder-quotient characterization, the main multiplicative remainder
theorem for base-$d$ digit extraction, the optimal real and integer bounds for replacing division
by a constant with multiplication and shift, and the shift-exponent search procedure from
Jaël Champagne Gareau and Daniel Lemire, *Converting an Integer to a Decimal String in Under Two
Nanoseconds* (`main.tex`).

## Main declarations

- **Real floor division and remainder**:
  - `Real.floorDiv`, `Real.floorRem`, `Real.floorDiv_def`, `Real.floorRem_def`.
  - `Real.floorDiv_zero_right`, `Real.zero_floorDiv`, `Real.floorRem_zero_right`,
    `Real.zero_floorRem`, `Real.floorDiv_add_floorRem`, `Real.floorRem_add_floorDiv`,
    `Real.floorRem_nonneg_of_pos`, `Real.floorRem_lt_of_pos`, `Real.floorDiv_intCast`,
    `Real.floorRem_intCast`, `Real.floorDiv_natCast`, `Real.floorRem_natCast`.
- **Remainder-quotient characterization on unit intervals**:
  - `Int.floorRem_and_floorDiv_iff`, `Int.exists_floorDiv_ne_of_neg_and_mem_Ico`,
    `Nat.floorRem_and_floorDiv_iff`.
- **Main multiplicative remainder theorem, sharpness, and AVX-512 IFMA witness**:
  - `Nat.sub_one_div_add_one_mul_le_iff`, `Nat.mod_div_pow_eq_mul_mod_div_of_mul_le`,
    `Nat.remainder_div_pow_eq_floorDiv_floorRem`, `Nat.mod_div_pow_eq_mul_mod_div`.
  - `Nat.exists_mod_div_pow_ne_of_exp_zero`, `Nat.exists_mod_div_pow_ne_of_eq_upper_bound`,
    `Nat.exists_mod_div_pow_ne_of_lt_lower_bound`, `Nat.mod_div_ten_pow_seven_eq_ifma`.
- **Multiplicative division by constants and 64-bit chunking by $10^8$**:
  - `Nat.div_eq_mul_div_of_mul_lt`, `Nat.floorDiv_eq_mul_floorDiv_of_bounds`,
    `Nat.div_ten_pow_eight_eq_mul_div_two_pow_ninety`.
- **Shift-exponent and multiplier search**:
  - `Nat.exists_mulDiv_loop_test_div_ne_of_lt`, `Nat.exists_mulDiv_pow_two`,
    `Nat.exists_mulDiv_shift`, `Nat.mulDivFind`, `Nat.mulDivFind_def`, `Nat.mulDivFind_snd`,
    `Nat.mulDivFind_spec`, `Nat.mulDivFind_min`, `Nat.div_eq_mulDivFind`.

## Source correspondence

Corresponds to `main.tex`:
- Section 2, *Division by Constants* (`lines 315–316`) and Section 4 (`lines 558–559`):
  `Real.floorDiv`, `Real.floorRem`, `Real.floorDiv_def`, `Real.floorRem_def`,
  `Real.floorDiv_add_floorRem`, `Real.floorRem_nonneg_of_pos`, `Real.floorRem_lt_of_pos`,
  `Real.floorDiv_intCast`, `Real.floorRem_intCast`, `Real.floorDiv_natCast`,
  `Real.floorRem_natCast`.
- Section 2, *Division by Constants* (`lines 317–323`):
  `Nat.floorDiv_eq_mul_floorDiv_of_bounds`, `Nat.div_eq_mul_div_of_mul_lt`.
- Section 2, `\label{fig:formula}` (`lines 326–345`):
  `Nat.exists_mulDiv_loop_test_div_ne_of_lt`, `Nat.exists_mulDiv_pow_two`,
  `Nat.exists_mulDiv_shift`, `Nat.mulDivFind`, `Nat.mulDivFind_def`, `Nat.mulDivFind_snd`,
  `Nat.mulDivFind_spec`, `Nat.mulDivFind_min`, `Nat.div_eq_mulDivFind`.
- Section 4, `\label{lemma:buzz2}` (`lines 561–565`):
  `Int.floorRem_and_floorDiv_iff`, `Int.exists_floorDiv_ne_of_neg_and_mem_Ico`,
  `Nat.floorRem_and_floorDiv_iff`.
- Section 4, `\label{theorem:main}` (`lines 571–661`):
  `Nat.sub_one_div_add_one_mul_le_iff`, `Nat.mod_div_pow_eq_mul_mod_div_of_mul_le`,
  `Nat.remainder_div_pow_eq_floorDiv_floorRem`, `Nat.mod_div_pow_eq_mul_mod_div`,
  `Nat.exists_mod_div_pow_ne_of_exp_zero`, `Nat.exists_mod_div_pow_ne_of_eq_upper_bound`,
  `Nat.exists_mod_div_pow_ne_of_lt_lower_bound`, `Nat.mod_div_ten_pow_seven_eq_ifma`.
- Section 5.1, *Overview* (`line 677`, $\lceil 2^{90} / 10^8 \rceil$ shift division on 64-bit
  unsigned integers): `Nat.div_ten_pow_eight_eq_mul_div_two_pow_ninety`.

## Formalization notes

- `\label{fig:formula}` (`main.tex` lines 330–345): The Python search procedure `find(N, d)` sets
  `ra = N - (N + 1) % d` and returns the first `L ≥ 1` with `c = (2^L + d - 1) // d` satisfying
  `c * d * ra < 2^L * (ra + 1)` without requiring `d ≤ N + 1`. When `N + 1 < d`, one has
  `(N + 1) % d = N + 1`, so `ra = -1` in signed integer arithmetic (and `ra = 0` under truncated
  natural subtraction). For `N = 2, d = 4`, the loop terminates at `L = 1, c = 1`, yet at `n = 2`
  one has `⌊2 / 4⌋ = 0 ≠ 1 = ⌊(1 * 2) / 2^1⌋` (`Nat.exists_mulDiv_loop_test_div_ne_of_lt`).
  Adding the sharp domain condition `d ≤ N + 1` restores correctness
  (`Nat.div_eq_mul_div_of_mul_lt`, `Nat.exists_mulDiv_pow_two`, `Nat.mulDivFind`,
  `Nat.div_eq_mulDivFind`). By contrast, the real interval criterion
  (`Nat.floorDiv_eq_mul_floorDiv_of_bounds`) needs no repair because for `N + 1 < d` the upper
  bound `(1 + 1 / (N - remainder(N + 1, d))) * (1 / d)` evaluates to `0`, making the assumed
  interval `[1 / d, 0)` empty.
-/

@[expose] public section

namespace Papers.arxiv_2604_26019

section RealFloorDivRem

namespace Real

/-- Real floor division `⌊x / y⌋` valued in `ℤ`. -/
noncomputable def floorDiv (x y : ℝ) : ℤ :=
  ⌊x / y⌋

/-- Real floor remainder `x - (Real.floorDiv x y : ℝ) * y` associated with `Real.floorDiv`. -/
noncomputable def floorRem (x y : ℝ) : ℝ :=
  x - (Real.floorDiv x y : ℝ) * y

/-- Definitional expansion of `Real.floorDiv x y` as `⌊x / y⌋`. -/
theorem floorDiv_def (x y : ℝ) : Real.floorDiv x y = ⌊x / y⌋ :=
  rfl

/-- Definitional expansion of `Real.floorRem x y` as `x - (Real.floorDiv x y : ℝ) * y`. -/
theorem floorRem_def (x y : ℝ) : Real.floorRem x y = x - (Real.floorDiv x y : ℝ) * y :=
  rfl

@[simp]
theorem floorDiv_zero_right (x : ℝ) : Real.floorDiv x 0 = 0 := by
  rw [floorDiv_def, div_zero, Int.floor_zero]

@[simp]
theorem zero_floorDiv (y : ℝ) : Real.floorDiv 0 y = 0 := by
  rw [floorDiv_def, zero_div, Int.floor_zero]

@[simp]
theorem floorRem_zero_right (x : ℝ) : Real.floorRem x 0 = x := by
  rw [floorRem_def, mul_zero, sub_zero]

@[simp]
theorem zero_floorRem (y : ℝ) : Real.floorRem 0 y = 0 := by
  rw [floorRem_def, zero_floorDiv, Int.cast_zero, zero_mul, sub_zero]

@[simp]
theorem floorDiv_add_floorRem (x y : ℝ) :
    (Real.floorDiv x y : ℝ) * y + Real.floorRem x y = x := by
  rw [floorRem_def, add_sub_cancel]

@[simp]
theorem floorRem_add_floorDiv (x y : ℝ) :
    Real.floorRem x y + (Real.floorDiv x y : ℝ) * y = x := by
  rw [floorRem_def, sub_add_cancel]

/-- For a positive divisor `0 < y` and any `x : ℝ`, the floor remainder `Real.floorRem x y` is
non-negative. -/
theorem floorRem_nonneg_of_pos {y : ℝ} (hy : 0 < y) (x : ℝ) : 0 ≤ Real.floorRem x y := by
  rw [floorRem_def, floorDiv_def, sub_nonneg]
  exact (le_div_iff₀ hy).mp (Int.floor_le (x / y))

/-- For a positive divisor `0 < y` and any `x : ℝ`, the floor remainder `Real.floorRem x y` is
strictly less than `y`. -/
theorem floorRem_lt_of_pos {y : ℝ} (hy : 0 < y) (x : ℝ) : Real.floorRem x y < y := by
  rw [floorRem_def, floorDiv_def, sub_lt_iff_lt_add']
  have hlt : x < ((⌊x / y⌋ : ℝ) + 1) * y := (div_lt_iff₀ hy).mp (Int.lt_floor_add_one (x / y))
  rwa [add_one_mul] at hlt

/-- For integers `a, d : ℤ` with `0 ≤ d`, `Real.floorDiv (a : ℝ) (d : ℝ)` agrees with Euclidean
integer division `a / d`. -/
theorem floorDiv_intCast {d : ℤ} (hd : 0 ≤ d) (a : ℤ) :
    Real.floorDiv (a : ℝ) (d : ℝ) = a / d := by
  rw [floorDiv_def, Int.floor_div_cast_of_nonneg hd, Int.floor_intCast]

/-- For integers `a, d : ℤ` with `0 ≤ d`, `Real.floorRem (a : ℝ) (d : ℝ)` agrees with the cast of
the Euclidean integer remainder `a % d`. -/
theorem floorRem_intCast {d : ℤ} (hd : 0 ≤ d) (a : ℤ) :
    Real.floorRem (a : ℝ) (d : ℝ) = ((a % d : ℤ) : ℝ) := by
  rw [floorRem_def, floorDiv_intCast hd, Int.emod_def]
  push_cast
  ring

@[simp]
theorem floorDiv_natCast (a d : ℕ) :
    Real.floorDiv (a : ℝ) (d : ℝ) = ((a / d : ℕ) : ℤ) := by
  have h := floorDiv_intCast (Int.natCast_nonneg d) (a : ℤ)
  rwa [Int.cast_natCast, Int.cast_natCast, ← Int.natCast_ediv] at h

@[simp]
theorem floorRem_natCast (a d : ℕ) :
    Real.floorRem (a : ℝ) (d : ℝ) = ((a % d : ℕ) : ℝ) := by
  have h := floorRem_intCast (Int.natCast_nonneg d) (a : ℤ)
  rwa [Int.cast_natCast, Int.cast_natCast, ← Int.natCast_emod, Int.cast_natCast] at h

end Real

end RealFloorDivRem

section RemainderQuotientCharacterization

namespace Int

/-- For any positive integer divisor `0 < d`, any integer `n : ℤ`, and any real number `x : ℝ`,
the floor remainder `Real.floorRem (n : ℝ) (d : ℝ)` equals `(⌊Real.floorRem x (d : ℝ)⌋ : ℝ)` and
the floor quotients `Real.floorDiv (n : ℝ) (d : ℝ)` and `Real.floorDiv x (d : ℝ)` coincide if and
only if `(n : ℝ) ≤ x` and `x < (n : ℝ) + 1`. -/
theorem floorRem_and_floorDiv_iff {d : ℤ} (hd : 0 < d) (n : ℤ) (x : ℝ) :
    (Real.floorRem (n : ℝ) (d : ℝ) = (⌊Real.floorRem x (d : ℝ)⌋ : ℝ) ∧
        Real.floorDiv (n : ℝ) (d : ℝ) = Real.floorDiv x (d : ℝ)) ↔
      (n : ℝ) ≤ x ∧ x < (n : ℝ) + 1 := by
  constructor
  · rintro ⟨hrem, hdiv⟩
    have hle : (⌊Real.floorRem x (d : ℝ)⌋ : ℝ) ≤ Real.floorRem x (d : ℝ) :=
      Int.floor_le (Real.floorRem x (d : ℝ))
    have hlt : Real.floorRem x (d : ℝ) < (⌊Real.floorRem x (d : ℝ)⌋ : ℝ) + 1 :=
      Int.lt_floor_add_one (Real.floorRem x (d : ℝ))
    rw [← hrem, Real.floorRem_def, Real.floorRem_def, ← hdiv] at hle hlt
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨hnx, hxn⟩
    have hdR : (0 : ℝ) < (d : ℝ) := Int.cast_pos.mpr hd
    set q : ℤ := n / d
    set r : ℤ := n % d
    have hr0 : 0 ≤ r := Int.emod_nonneg n hd.ne'
    have hrd : r + 1 ≤ d := Int.add_one_le_iff.mpr (Int.emod_lt_of_pos n hd)
    have hdecomp : (n : ℝ) = (q : ℝ) * (d : ℝ) + (r : ℝ) := by
      have hint : d * q + r = n := Int.mul_ediv_add_emod n d
      have hcast : (d : ℝ) * (q : ℝ) + (r : ℝ) = (n : ℝ) := by exact_mod_cast hint
      linarith
    have hq_le : (q : ℝ) ≤ x / (d : ℝ) := by
      rw [le_div_iff₀ hdR]
      have hrR : (0 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr0
      linarith
    have hlt_q1 : x / (d : ℝ) < (q : ℝ) + 1 := by
      rw [div_lt_iff₀ hdR]
      have hrdR : (r : ℝ) + 1 ≤ (d : ℝ) := by exact_mod_cast hrd
      have hmul : ((q : ℝ) + 1) * (d : ℝ) = (q : ℝ) * (d : ℝ) + (d : ℝ) := add_one_mul _ _
      linarith
    have hqx : Real.floorDiv x (d : ℝ) = q := by
      rw [Real.floorDiv_def, Int.floor_eq_iff]
      exact ⟨hq_le, hlt_q1⟩
    have hqn : Real.floorDiv (n : ℝ) (d : ℝ) = q := Real.floorDiv_intCast hd.le n
    refine ⟨?_, hqn.trans hqx.symm⟩
    rw [Real.floorRem_def, hqn, Real.floorRem_def, hqx]
    have hfl : ⌊x - (q : ℝ) * (d : ℝ)⌋ = n - q * d := by
      rw [Int.floor_eq_iff]
      push_cast
      exact ⟨by linarith, by linarith⟩
    rw [hfl]
    push_cast
    ring

/-- Sharpness of `0 < d` in `Int.floorRem_and_floorDiv_iff`: at `d = -1`, `n = 0`, and `x = 1 / 2`,
one has `x ∈ Set.Ico (n : ℝ) ((n : ℝ) + 1)` yet `Real.floorDiv (n : ℝ) (d : ℝ) ≠
Real.floorDiv x (d : ℝ)`. -/
theorem exists_floorDiv_ne_of_neg_and_mem_Ico :
    ∃ (d n : ℤ) (x : ℝ), d < 0 ∧ x ∈ Set.Ico (n : ℝ) ((n : ℝ) + 1) ∧
      Real.floorDiv (n : ℝ) (d : ℝ) ≠ Real.floorDiv x (d : ℝ) := by
  refine ⟨-1, 0, 1 / 2, by decide, ⟨by norm_num, by norm_num⟩, ?_⟩
  rw [Int.cast_zero, Real.zero_floorDiv, Real.floorDiv_def]
  have hfl : ⌊(1 / 2 : ℝ) / ((-1 : ℤ) : ℝ)⌋ = -1 := by
    rw [Int.floor_eq_iff]
    constructor <;> norm_num
  rw [hfl]
  decide

end Int

namespace Nat

/-- Natural-number specialization of `Int.floorRem_and_floorDiv_iff`: for a positive natural
divisor `0 < d`, any `n : ℕ`, and any real `x : ℝ`, the floor remainders and floor quotients match
in the sense of `Real.floorRem (n : ℝ) (d : ℝ) = (⌊Real.floorRem x (d : ℝ)⌋ : ℝ)` and
`Real.floorDiv (n : ℝ) (d : ℝ) = Real.floorDiv x (d : ℝ)` if and only if
`(n : ℝ) ≤ x` and `x < (n : ℝ) + 1`. -/
theorem floorRem_and_floorDiv_iff {d : ℕ} (hd : 0 < d) (n : ℕ) (x : ℝ) :
    (Real.floorRem (n : ℝ) (d : ℝ) = (⌊Real.floorRem x (d : ℝ)⌋ : ℝ) ∧
        Real.floorDiv (n : ℝ) (d : ℝ) = Real.floorDiv x (d : ℝ)) ↔
      (n : ℝ) ≤ x ∧ x < (n : ℝ) + 1 := by
  simpa only [Int.cast_natCast] using
    Int.floorRem_and_floorDiv_iff (Int.natCast_pos.mpr hd) (n : ℤ) x

end Nat

end RemainderQuotientCharacterization

section MultiplicativeRemainderTheorem

namespace Nat

/-- For positive `d` and `m`, the real interval bound
`(1 - 1 / ((N : ℝ) + 1)) * (1 / (d : ℝ) ^ k) ≤ (c : ℝ) / (m : ℝ) < 1 / (d : ℝ) ^ k`
is equivalent to the natural-number inequalities `N * m ≤ c * d ^ k * (N + 1)` and
`c * d ^ k < m`. -/
theorem sub_one_div_add_one_mul_le_iff {d k N c m : ℕ} (hd : 0 < d) (hm : 0 < m) :
    ((1 - 1 / ((N : ℝ) + 1)) * (1 / (d : ℝ) ^ k) ≤ (c : ℝ) / (m : ℝ) ∧
        (c : ℝ) / (m : ℝ) < 1 / (d : ℝ) ^ k) ↔
      N * m ≤ c * d ^ k * (N + 1) ∧ c * d ^ k < m := by
  have hd_pos : (0 : ℝ) < (d : ℝ) ^ k := pow_pos (Nat.cast_pos.mpr hd) k
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hN_pos : (0 : ℝ) < (N : ℝ) + 1 := Nat.cast_add_one_pos N
  have hlhs :
      (1 - 1 / ((N : ℝ) + 1)) * (1 / (d : ℝ) ^ k) =
        (N : ℝ) / ((d : ℝ) ^ k * ((N : ℝ) + 1)) := by
    have hN_ne : (N : ℝ) + 1 ≠ 0 := hN_pos.ne'
    have hd_ne : (d : ℝ) ^ k ≠ 0 := hd_pos.ne'
    field_simp
    ring
  rw [hlhs, div_le_div_iff₀ (mul_pos hd_pos hN_pos) hm_pos, div_lt_div_iff₀ hm_pos hd_pos, one_mul,
    ← mul_assoc]
  norm_cast

/-- Core natural-number inequality step: if `0 < d`, `1 ≤ k`, `N * m ≤ c * d ^ k * (N + 1)`,
and `c * d ^ k < m`, then for every `n ≤ N` the scaled numerator `c * (n + 1) * d` lies in
`[(n / d ^ (k - 1)) * m, (n / d ^ (k - 1) + 1) * m)`. -/
private lemma mul_succ_mul_mem_Ico {d k N c m : ℕ}
    (hd : 0 < d) (hk : 1 ≤ k)
    (hlo : N * m ≤ c * d ^ k * (N + 1))
    (hhi : c * d ^ k < m)
    {n : ℕ} (hn : n ≤ N) :
    (n / d ^ (k - 1)) * m ≤ (c * n + c) * d ∧
      (c * n + c) * d < (n / d ^ (k - 1) + 1) * m := by
  set p : ℕ := d ^ (k - 1)
  set q : ℕ := n / p
  have hp_pos : 0 < p := Nat.pow_pos hd
  have hdk : d ^ k = p * d := by
    rw [← Nat.pow_add_one, Nat.sub_add_cancel hk]
  rw [hdk] at hlo hhi
  have hqp_le_n : q * p ≤ n := Nat.div_mul_le_self n p
  have hqp_le_N : q * p ≤ N := le_trans hqp_le_n hn
  have hblock_lo : q * p * (N + 1) ≤ N * (n + 1) := by
    calc
      q * p * (N + 1) = q * p * N + q * p := Nat.mul_succ (q * p) N
      _ ≤ n * N + N := Nat.add_le_add (Nat.mul_le_mul_right N hqp_le_n) hqp_le_N
      _ = N * (n + 1) := by rw [Nat.mul_comm n N, ← Nat.mul_succ]
  have hmul_lo : q * m * (p * (N + 1)) ≤ (c * n + c) * d * (p * (N + 1)) := by
    calc
      q * m * (p * (N + 1)) = q * p * (N + 1) * m := by ring
      _ ≤ N * (n + 1) * m := Nat.mul_le_mul_right m hblock_lo
      _ = N * m * (n + 1) := by ring
      _ ≤ c * (p * d) * (N + 1) * (n + 1) := Nat.mul_le_mul_right (n + 1) hlo
      _ = (c * n + c) * d * (p * (N + 1)) := by ring
  have hpN_pos : 0 < p * (N + 1) := Nat.mul_pos hp_pos (Nat.succ_pos N)
  have hleft : q * m ≤ (c * n + c) * d := Nat.le_of_mul_le_mul_right hmul_lo hpN_pos
  have hn_lt : n + 1 ≤ (q + 1) * p := by
    have hdiv : p * q + n % p = n := Nat.div_add_mod n p
    have hmod : n % p + 1 ≤ p := Nat.succ_le_of_lt (Nat.mod_lt n hp_pos)
    calc
      n + 1 = p * q + (n % p + 1) := by conv_lhs => rw [← hdiv, Nat.add_assoc]
      _ ≤ p * q + p := Nat.add_le_add_left hmod (p * q)
      _ = (q + 1) * p := by rw [Nat.mul_comm p q, Nat.succ_mul]
  have hright : (c * n + c) * d < (q + 1) * m := by
    calc
      (c * n + c) * d = c * (n + 1) * d := by ring
      _ ≤ c * ((q + 1) * p) * d :=
        Nat.mul_le_mul_right d (Nat.mul_le_mul_left c hn_lt)
      _ = (q + 1) * (c * (p * d)) := by ring
      _ < (q + 1) * m := (Nat.mul_lt_mul_left (Nat.succ_pos q)).mpr hhi
  exact ⟨hleft, hright⟩

/-- Real floor-division and floor-remainder form of the multiplicative remainder formula: if
`0 < d`, `1 ≤ k`, `0 < m`, and `(c : ℝ) / (m : ℝ)` lies in the half-open interval
`[(1 - 1 / ((N : ℝ) + 1)) * (1 / (d : ℝ) ^ k), 1 / (d : ℝ) ^ k)`, then for every `n ≤ N`,
`Real.floorRem (Real.floorDiv (n : ℝ) ((d ^ (k - 1) : ℕ) : ℝ) : ℝ) (d : ℝ)` equals
`(Real.floorDiv (Real.floorRem ((c * n + c : ℕ) : ℝ) (m : ℝ) * (d : ℝ)) (m : ℝ) : ℝ)`. -/
theorem remainder_div_pow_eq_floorDiv_floorRem {d k N c m : ℕ}
    (hd : 0 < d) (hk : 1 ≤ k) (hm : 0 < m)
    (hlo : (1 - 1 / ((N : ℝ) + 1)) * (1 / (d : ℝ) ^ k) ≤ (c : ℝ) / (m : ℝ))
    (hhi : (c : ℝ) / (m : ℝ) < 1 / (d : ℝ) ^ k) :
    ∀ n ≤ N,
      Real.floorRem (Real.floorDiv (n : ℝ) ((d ^ (k - 1) : ℕ) : ℝ) : ℝ) (d : ℝ) =
        (Real.floorDiv (Real.floorRem ((c * n + c : ℕ) : ℝ) (m : ℝ) * (d : ℝ)) (m : ℝ) : ℝ) := by
  obtain ⟨hlo_nat, hhi_nat⟩ := (sub_one_div_add_one_mul_le_iff hd hm).mp ⟨hlo, hhi⟩
  intro n hn
  obtain ⟨hleft, hright⟩ := mul_succ_mul_mem_Ico hd hk hlo_nat hhi_nat hn
  set q : ℕ := n / d ^ (k - 1)
  set x : ℝ := ((c * n + c : ℕ) : ℝ) * (d : ℝ) / (m : ℝ)
  have hdR : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hmR : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hqx : (q : ℝ) ≤ x ∧ x < (q : ℝ) + 1 := by
    rw [le_div_iff₀ hmR, div_lt_iff₀ hmR]
    exact ⟨by exact_mod_cast hleft, by exact_mod_cast hright⟩
  have hrem_q := ((floorRem_and_floorDiv_iff hd q x).mpr hqx).1
  have hx_div : x / (d : ℝ) = ((c * n + c : ℕ) : ℝ) / (m : ℝ) := by
    have hd_ne : (d : ℝ) ≠ 0 := hdR.ne'
    dsimp [x]
    field_simp
  have hx_rem :
      Real.floorRem x (d : ℝ) =
        Real.floorRem ((c * n + c : ℕ) : ℝ) (m : ℝ) * (d : ℝ) / (m : ℝ) := by
    rw [Real.floorRem_def, Real.floorDiv_def, hx_div, ← Real.floorDiv_def, Real.floorRem_def]
    have hm_ne : (m : ℝ) ≠ 0 := hmR.ne'
    dsimp [x]
    field_simp
  rw [Real.floorDiv_natCast, Int.cast_natCast, hrem_q, hx_rem, ← Real.floorDiv_def]

/-- Natural-number division and remainder form of `Nat.remainder_div_pow_eq_floorDiv_floorRem`:
if `0 < d`, `1 ≤ k`, `0 < m`, and `(c : ℝ) / (m : ℝ)` lies in
`[(1 - 1 / ((N : ℝ) + 1)) * (1 / (d : ℝ) ^ k), 1 / (d : ℝ) ^ k)`, then for every `n ≤ N`,
`(n / d ^ (k - 1)) % d = (c * n + c) % m * d / m`. -/
theorem mod_div_pow_eq_mul_mod_div {d k N c m : ℕ}
    (hd : 0 < d) (hk : 1 ≤ k) (hm : 0 < m)
    (hlo : (1 - 1 / ((N : ℝ) + 1)) * (1 / (d : ℝ) ^ k) ≤ (c : ℝ) / (m : ℝ))
    (hhi : (c : ℝ) / (m : ℝ) < 1 / (d : ℝ) ^ k) :
    ∀ n ≤ N, (n / d ^ (k - 1)) % d = (c * n + c) % m * d / m := by
  intro n hn
  have hreal := remainder_div_pow_eq_floorDiv_floorRem hd hk hm hlo hhi n hn
  rw [Real.floorDiv_natCast, Int.cast_natCast, Real.floorRem_natCast, Real.floorRem_natCast,
    ← Nat.cast_mul, Real.floorDiv_natCast, Int.cast_natCast] at hreal
  exact Nat.cast_inj.mp hreal

/-- Pure natural-number hypothesis form of `Nat.mod_div_pow_eq_mul_mod_div`: if `0 < d`, `1 ≤ k`,
`N * m ≤ c * d ^ k * (N + 1)`, and `c * d ^ k < m`, then for every `n ≤ N`,
`(n / d ^ (k - 1)) % d = (c * n + c) % m * d / m`. -/
theorem mod_div_pow_eq_mul_mod_div_of_mul_le {d k N c m : ℕ}
    (hd : 0 < d) (hk : 1 ≤ k)
    (hlo : N * m ≤ c * d ^ k * (N + 1))
    (hhi : c * d ^ k < m) :
    ∀ n ≤ N, (n / d ^ (k - 1)) % d = (c * n + c) % m * d / m := by
  have hm : 0 < m := Nat.zero_lt_of_lt hhi
  obtain ⟨hlo_real, hhi_real⟩ := (sub_one_div_add_one_mul_le_iff hd hm).mpr ⟨hlo, hhi⟩
  exact mod_div_pow_eq_mul_mod_div hd hk hm hlo_real hhi_real

/-- Sharpness of `1 ≤ k` in `Nat.mod_div_pow_eq_mul_mod_div`: at `k = 0`, `d = 2`, `N = 1`,
`c = 1`, `m = 2`, and `n = 1`, all positivity and interval hypotheses hold, yet
`(n / d ^ (0 - 1)) % d ≠ (c * n + c) % m * d / m`. -/
theorem exists_mod_div_pow_ne_of_exp_zero :
    ∃ d N c m n : ℕ, 2 ≤ d ∧ 0 < c ∧ 0 < m ∧ n ≤ N ∧
      (1 - 1 / ((N : ℝ) + 1)) * (1 / (d : ℝ) ^ 0) ≤ (c : ℝ) / (m : ℝ) ∧
      (c : ℝ) / (m : ℝ) < 1 / (d : ℝ) ^ 0 ∧
      (n / d ^ (0 - 1)) % d ≠ (c * n + c) % m * d / m :=
  ⟨2, 1, 1, 2, 1, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by decide⟩

/-- Sharpness of the strict upper bound `(c : ℝ) / (m : ℝ) < 1 / (d : ℝ) ^ k` in
`Nat.mod_div_pow_eq_mul_mod_div`: when equality `(c : ℝ) / (m : ℝ) = 1 / (d : ℝ) ^ k` holds at
`d = 2, k = 1, N = 1, c = 1, m = 2, n = 1`, all other hypotheses hold yet the digit identity
fails. -/
theorem exists_mod_div_pow_ne_of_eq_upper_bound :
    ∃ d k N c m n : ℕ, 2 ≤ d ∧ 1 ≤ k ∧ 0 < c ∧ 0 < m ∧ n ≤ N ∧
      (1 - 1 / ((N : ℝ) + 1)) * (1 / (d : ℝ) ^ k) ≤ (c : ℝ) / (m : ℝ) ∧
      (c : ℝ) / (m : ℝ) = 1 / (d : ℝ) ^ k ∧
      (n / d ^ (k - 1)) % d ≠ (c * n + c) % m * d / m :=
  ⟨2, 1, 1, 1, 2, 1, by decide, by decide, by decide, by decide, by decide, by norm_num,
    by norm_num, by decide⟩

/-- Sharpness of the lower bound `(1 - 1 / ((N : ℝ) + 1)) * (1 / (d : ℝ) ^ k) ≤ (c : ℝ) / (m : ℝ)`
in `Nat.mod_div_pow_eq_mul_mod_div`: when `(c : ℝ) / (m : ℝ)` lies strictly below the lower
endpoint at `d = 2, k = 1, N = 2, c = 1, m = 4, n = 2`, all other hypotheses hold yet the digit
identity fails. -/
theorem exists_mod_div_pow_ne_of_lt_lower_bound :
    ∃ d k N c m n : ℕ, 2 ≤ d ∧ 1 ≤ k ∧ 0 < c ∧ 0 < m ∧ n ≤ N ∧
      (c : ℝ) / (m : ℝ) < (1 - 1 / ((N : ℝ) + 1)) * (1 / (d : ℝ) ^ k) ∧
      (c : ℝ) / (m : ℝ) < 1 / (d : ℝ) ^ k ∧
      (n / d ^ (k - 1)) % d ≠ (c * n + c) % m * d / m :=
  ⟨2, 1, 2, 1, 4, 2, by decide, by decide, by decide, by decide, by decide, by norm_num,
    by norm_num, by decide⟩

/-- Intended-domain AVX-512 IFMA 8-digit decimal instance of `Nat.mod_div_pow_eq_mul_mod_div` at
`d = 10`, `k = 8`, `N = 10 ^ 8 - 1`, `c = 45035996`, and `m = 2 ^ 52`: the real interval condition
holds and extracts the most significant decimal digit `(n / 10 ^ 7) % 10` for all `n < 10 ^ 8`. -/
theorem mod_div_ten_pow_seven_eq_ifma :
    ((1 - 1 / (((10 ^ 8 - 1 : ℕ) : ℝ) + 1)) * (1 / (10 : ℝ) ^ 8) ≤
        (45035996 : ℝ) / ((2 ^ 52 : ℕ) : ℝ) ∧
      (45035996 : ℝ) / ((2 ^ 52 : ℕ) : ℝ) < 1 / (10 : ℝ) ^ 8) ∧
    ∀ n < 10 ^ 8, (n / 10 ^ 7) % 10 = (45035996 * n + 45035996) % 2 ^ 52 * 10 / 2 ^ 52 := by
  have hbounds :
      (1 - 1 / (((10 ^ 8 - 1 : ℕ) : ℝ) + 1)) * (1 / ((10 : ℕ) : ℝ) ^ 8) ≤
          ((45035996 : ℕ) : ℝ) / ((2 ^ 52 : ℕ) : ℝ) ∧
        ((45035996 : ℕ) : ℝ) / ((2 ^ 52 : ℕ) : ℝ) < 1 / ((10 : ℕ) : ℝ) ^ 8 :=
    (sub_one_div_add_one_mul_le_iff (d := 10) (k := 8) (N := 10 ^ 8 - 1) (c := 45035996)
      (m := 2 ^ 52) (by decide) (by norm_num)).mpr ⟨by norm_num, by norm_num⟩
  refine ⟨by simpa using hbounds, fun n hn ↦ ?_⟩
  have hn_le : n ≤ 10 ^ 8 - 1 := Nat.le_sub_one_of_lt hn
  exact mod_div_pow_eq_mul_mod_div (d := 10) (k := 8) (N := 10 ^ 8 - 1) (c := 45035996)
    (m := 2 ^ 52) (by decide) (by decide) (by norm_num) hbounds.1 hbounds.2 n hn_le

end Nat

end MultiplicativeRemainderTheorem

section MultiplicativeDivisionCriterion

namespace Nat

/-- When `0 < d` and `d ≤ N + 1`, the threshold `N - (N + 1) % d` satisfies
`N - (N + 1) % d + 1 = d * ((N + 1) / d)`. -/
private lemma sub_mod_add_one_eq_mul_div {N d : ℕ} (hd : 0 < d) (hN : d ≤ N + 1) :
    N - (N + 1) % d + 1 = d * ((N + 1) / d) := by
  have hdQ : 1 ≤ d * ((N + 1) / d) := le_trans hd (Nat.le_mul_of_pos_right d (Nat.div_pos hN hd))
  have hmod_le : (N + 1) % d ≤ N := by
    have h1 : 1 + (N + 1) % d ≤ N + 1 :=
      (Nat.add_le_add_right hdQ ((N + 1) % d)).trans_eq (Nat.div_add_mod (N + 1) d)
    exact Nat.le_of_succ_le_succ (by rwa [Nat.one_add] at h1)
  calc
    N - (N + 1) % d + 1 = N + 1 - (N + 1) % d := (Nat.sub_add_comm hmod_le).symm
    _ = d * ((N + 1) / d) := (Nat.eq_sub_of_add_eq (Nat.div_add_mod (N + 1) d)).symm

/-- Pure natural-number multiplicative-division criterion: if `0 < d`, `0 < m`, `d ≤ N + 1`,
`m ≤ c * d`, and `c * d * (N - (N + 1) % d) < m * (N - (N + 1) % d + 1)`, then
`n / d = (c * n) / m` for every `n ≤ N`. -/
theorem div_eq_mul_div_of_mul_lt {d N c m : ℕ}
    (hd : 0 < d) (hm : 0 < m) (hN : d ≤ N + 1)
    (hlo : m ≤ c * d)
    (hhi : c * d * (N - (N + 1) % d) < m * (N - (N + 1) % d + 1)) :
    ∀ n ≤ N, n / d = (c * n) / m := by
  intro n hn
  set q : ℕ := n / d
  set Q : ℕ := (N + 1) / d
  set ra : ℕ := N - (N + 1) % d
  have hQ_pos : 1 ≤ Q := Nat.div_pos hN hd
  have hra_eq : ra + 1 = d * Q := sub_mod_add_one_eq_mul_div hd hN
  have hlow : q * m ≤ c * n := by
    calc
      q * m ≤ q * (c * d) := Nat.mul_le_mul_left q hlo
      _ = c * (d * q) := by ring
      _ ≤ c * n := Nat.mul_le_mul_left c (Nat.mul_div_le n d)
  have hn_block : n * (ra + 1) ≤ (q + 1) * d * ra := by
    rcases le_or_gt (q + 1) Q with hqQ | hQq
    · have hn_succ : n + 1 ≤ d * (q + 1) := by
        have hdiv : d * q + n % d = n := Nat.div_add_mod n d
        have hmod : n % d + 1 ≤ d := Nat.succ_le_of_lt (Nat.mod_lt n hd)
        calc
          n + 1 = d * q + (n % d + 1) := by conv_lhs => rw [← hdiv, Nat.add_assoc]
          _ ≤ d * q + d := Nat.add_le_add_left hmod (d * q)
          _ = d * (q + 1) := (Nat.mul_succ d q).symm
      have hdq_le : d * (q + 1) ≤ ra + 1 := by
        rw [hra_eq]
        exact Nat.mul_le_mul_left d hqQ
      have hadd : n * (ra + 1) + (ra + 1) ≤ (q + 1) * d * ra + (ra + 1) := by
        calc
          n * (ra + 1) + (ra + 1) = (n + 1) * (ra + 1) := (Nat.succ_mul n (ra + 1)).symm
          _ ≤ d * (q + 1) * (ra + 1) := Nat.mul_le_mul_right (ra + 1) hn_succ
          _ = (q + 1) * d * ra + d * (q + 1) := by ring
          _ ≤ (q + 1) * d * ra + (ra + 1) := Nat.add_le_add_left hdq_le _
      exact Nat.le_of_add_le_add_right hadd
    · have hN_lt : N + 1 < d * (Q + 1) := by
        have hdiv : d * Q + (N + 1) % d = N + 1 := Nat.div_add_mod (N + 1) d
        have hmod : (N + 1) % d < d := Nat.mod_lt (N + 1) hd
        calc
          N + 1 = d * Q + (N + 1) % d := hdiv.symm
          _ < d * Q + d := Nat.add_lt_add_left hmod (d * Q)
          _ = d * (Q + 1) := (Nat.mul_succ d Q).symm
      have hq_le_Q : q ≤ Q := by
        have hdq_lt : d * q < d * (Q + 1) :=
          lt_of_le_of_lt (le_trans (Nat.mul_div_le n d) hn)
            (lt_trans (Nat.lt_succ_self N) hN_lt)
        exact Nat.lt_succ_iff.mp ((Nat.mul_lt_mul_left hd).mp hdq_lt)
      have hq_eq : q = Q := le_antisymm hq_le_Q (Nat.lt_succ_iff.mp hQq)
      have hn2 : n + 2 ≤ d * Q + d :=
        le_trans (Nat.add_le_add_right hn 2) (Nat.succ_le_of_lt hN_lt)
      have hd_le_dQ : d ≤ d * Q := Nat.le_mul_of_pos_right d hQ_pos
      have hsum_le : d * Q + d ≤ 2 * (d * Q) := by
        rw [Nat.two_mul]
        exact Nat.add_le_add_left hd_le_dQ (d * Q)
      have hadd : n * (ra + 1) + (d * Q + d) ≤ (Q + 1) * d * ra + (d * Q + d) := by
        calc
          n * (ra + 1) + (d * Q + d) ≤ n * (ra + 1) + 2 * (d * Q) :=
            Nat.add_le_add_left hsum_le (n * (ra + 1))
          _ = (n + 2) * (d * Q) := by rw [hra_eq]; ring
          _ ≤ (d * Q + d) * (d * Q) := Nat.mul_le_mul_right (d * Q) hn2
          _ = (Q + 1) * d * (ra + 1) := by rw [hra_eq]; ring
          _ = (Q + 1) * d * ra + (d * Q + d) := by ring
      rw [hq_eq]
      exact Nat.le_of_add_le_add_right hadd
  have hhigh : c * n < (q + 1) * m := by
    have hmul_lt : c * n * (ra + 1) < (q + 1) * m * (ra + 1) := by
      calc
        c * n * (ra + 1) = c * (n * (ra + 1)) := by ring
        _ ≤ c * ((q + 1) * d * ra) := Nat.mul_le_mul_left c hn_block
        _ = (q + 1) * (c * d * ra) := by ring
        _ < (q + 1) * (m * (ra + 1)) := (Nat.mul_lt_mul_left (Nat.succ_pos q)).mpr hhi
        _ = (q + 1) * m * (ra + 1) := by ring
    exact Nat.lt_of_mul_lt_mul_right hmul_lt
  exact le_antisymm ((Nat.le_div_iff_mul_le hm).mpr hlow)
    (Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hm).mpr hhigh))

/-- Real interval multiplicative-division criterion: for `0 < d`, `0 < m`, and any `N, c : ℕ`, if
`1 / (d : ℝ) ≤ (c : ℝ) / (m : ℝ)` and
`(c : ℝ) / (m : ℝ) < (1 + 1 / ((N : ℝ) - Real.floorRem ((N + 1 : ℕ) : ℝ) (d : ℝ))) * (1 / (d : ℝ))`,
then `Real.floorDiv (n : ℝ) (d : ℝ) = Real.floorDiv ((c * n : ℕ) : ℝ) (m : ℝ)` for all `n ≤ N`. -/
theorem floorDiv_eq_mul_floorDiv_of_bounds {d N c m : ℕ}
    (hd : 0 < d) (hm : 0 < m)
    (hlo : 1 / (d : ℝ) ≤ (c : ℝ) / (m : ℝ))
    (hhi : (c : ℝ) / (m : ℝ) <
      (1 + 1 / ((N : ℝ) - Real.floorRem ((N + 1 : ℕ) : ℝ) (d : ℝ))) * (1 / (d : ℝ))) :
    ∀ n ≤ N, Real.floorDiv (n : ℝ) (d : ℝ) = Real.floorDiv ((c * n : ℕ) : ℝ) (m : ℝ) := by
  have hdR : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hmR : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  rw [Real.floorRem_natCast] at hhi
  rcases lt_or_ge (N + 1) d with hNd | hN
  · exfalso
    rw [Nat.mod_eq_of_lt hNd, Nat.cast_add, Nat.cast_one] at hhi
    have hsub : (N : ℝ) - ((N : ℝ) + 1) = -1 := by ring
    rw [hsub] at hhi
    have hzero : (1 + 1 / (-1 : ℝ)) * (1 / (d : ℝ)) = 0 := by norm_num
    rw [hzero] at hhi
    have hpos : (0 : ℝ) < 1 / (d : ℝ) := one_div_pos.mpr hdR
    linarith
  · have hmod_le : (N + 1) % d ≤ N := by
      have hdQ : 1 ≤ d * ((N + 1) / d) :=
        le_trans hd (Nat.le_mul_of_pos_right d (Nat.div_pos hN hd))
      have h1 : 1 + (N + 1) % d ≤ N + 1 :=
        (Nat.add_le_add_right hdQ ((N + 1) % d)).trans_eq (Nat.div_add_mod (N + 1) d)
      exact Nat.le_of_succ_le_succ (by rwa [Nat.one_add] at h1)
    set ra : ℕ := N - (N + 1) % d
    have hra_cast : (N : ℝ) - (((N + 1) % d : ℕ) : ℝ) = (ra : ℝ) :=
      (Nat.cast_sub hmod_le).symm
    rw [hra_cast] at hhi
    rcases eq_or_ne ra 0 with hra0 | hra_ne
    · exfalso
      rw [hra0, Nat.cast_zero, div_zero, add_zero, one_mul] at hhi
      linarith
    · have hra_pos : 0 < ra := Nat.pos_of_ne_zero hra_ne
      have hraR : (0 : ℝ) < (ra : ℝ) := Nat.cast_pos.mpr hra_pos
      have hm_le : m ≤ c * d := by
        have hreal : (1 : ℝ) * (m : ℝ) ≤ (c : ℝ) * (d : ℝ) :=
          (div_le_div_iff₀ hdR hmR).mp hlo
        rw [one_mul] at hreal
        exact_mod_cast hreal
      have hrhs :
          (1 + 1 / (ra : ℝ)) * (1 / (d : ℝ)) =
            ((ra : ℝ) + 1) / ((d : ℝ) * (ra : ℝ)) := by
        have hra_neR : (ra : ℝ) ≠ 0 := hraR.ne'
        have hd_neR : (d : ℝ) ≠ 0 := hdR.ne'
        field_simp
      rw [hrhs] at hhi
      have hcd_lt : c * d * ra < m * (ra + 1) := by
        have hreal : (c : ℝ) * ((d : ℝ) * (ra : ℝ)) < ((ra : ℝ) + 1) * (m : ℝ) :=
          (div_lt_div_iff₀ hmR (mul_pos hdR hraR)).mp hhi
        rw [← mul_assoc, mul_comm ((ra : ℝ) + 1) (m : ℝ)] at hreal
        exact_mod_cast hreal
      intro n hn
      rw [Real.floorDiv_natCast, Real.floorDiv_natCast,
        div_eq_mul_div_of_mul_lt hd hm hN hm_le hcd_lt n hn]

/-- Compiler constant-division identity for 64-bit unsigned chunking by `10 ^ 8` using
`⌈2 ^ 90 / 10 ^ 8⌉ = 12379400392853802749`: for every `n < 2 ^ 64`,
`n / 10 ^ 8 = (12379400392853802749 * n) / 2 ^ 90`. -/
theorem div_ten_pow_eight_eq_mul_div_two_pow_ninety :
    ∀ n < 2 ^ 64, n / 10 ^ 8 = (12379400392853802749 * n) / 2 ^ 90 := by
  intro n hn
  have hn_le : n ≤ 2 ^ 64 - 1 := Nat.le_sub_one_of_lt hn
  exact div_eq_mul_div_of_mul_lt (d := 10 ^ 8) (N := 2 ^ 64 - 1)
    (c := 12379400392853802749) (m := 2 ^ 90)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n hn_le

end Nat

end MultiplicativeDivisionCriterion

section MulDivFinder

namespace Nat

/-- Counterexample showing the necessity of `d ≤ N + 1` in the constant-finder loop test: at
`N = 2` and `d = 4` (`N + 1 < d`), the first shift `L = 1` and multiplier
`c = (2 ^ L + d - 1) / d = 1` satisfy both the signed loop test
`(c * d : ℤ) * ((N : ℤ) - ((N + 1) % d : ℤ)) < (2 ^ L : ℤ) * ((N : ℤ) - ((N + 1) % d : ℤ) + 1)`
and the truncated natural test `c * d * (N - (N + 1) % d) < 2 ^ L * (N - (N + 1) % d + 1)`, yet at
`n = 2 ≤ N` one has `n / d ≠ (c * n) / 2 ^ L`. -/
theorem exists_mulDiv_loop_test_div_ne_of_lt :
    ∃ N d L c n : ℕ, 0 < d ∧ N + 1 < d ∧ L = 1 ∧ c = (2 ^ L + d - 1) / d ∧ n ≤ N ∧
      (c * d : ℤ) * ((N : ℤ) - (((N + 1) % d : ℕ) : ℤ)) <
        (2 ^ L : ℤ) * ((N : ℤ) - (((N + 1) % d : ℕ) : ℤ) + 1) ∧
      c * d * (N - (N + 1) % d) < 2 ^ L * (N - (N + 1) % d + 1) ∧
      n / d ≠ (c * n) / 2 ^ L :=
  ⟨2, 4, 1, 1, 2, by decide, by decide, rfl, by decide, by decide, by decide, by decide, by decide⟩

/-- Existence of a positive shift exponent `1 ≤ L` and ceiling multiplier
`c = (2 ^ L + d - 1) / d` satisfying `c * d * (N - (N + 1) % d) < 2 ^ L * (N - (N + 1) % d + 1)`
whenever `0 < d` and `d ≤ N + 1`. -/
theorem exists_mulDiv_pow_two {N d : ℕ} (hd : 0 < d) (hN : d ≤ N + 1) :
    ∃ L c : ℕ, 1 ≤ L ∧ c = (2 ^ L + d - 1) / d ∧
      c * d * (N - (N + 1) % d) < 2 ^ L * (N - (N + 1) % d + 1) := by
  set ra : ℕ := N - (N + 1) % d
  set L : ℕ := N * N + 1
  refine ⟨L, (2 ^ L + d - 1) / d, Nat.le_add_left 1 (N * N), rfl, ?_⟩
  calc
    (2 ^ L + d - 1) / d * d * ra
      ≤ (2 ^ L + d - 1) * ra :=
        Nat.mul_le_mul_right ra (Nat.div_mul_le_self (2 ^ L + d - 1) d)
    _ = (2 ^ L + (d - 1)) * ra := by rw [Nat.add_sub_assoc hd]
    _ = 2 ^ L * ra + (d - 1) * ra := Nat.add_mul (2 ^ L) (d - 1) ra
    _ ≤ 2 ^ L * ra + N * N :=
        Nat.add_le_add_left
          (Nat.mul_le_mul (Nat.sub_le_of_le_add hN) (Nat.sub_le N ((N + 1) % d))) _
    _ < 2 ^ L * ra + 2 ^ L :=
        Nat.add_lt_add_left (Nat.lt_trans (Nat.lt_succ_self (N * N)) Nat.lt_two_pow_self) _
    _ = 2 ^ L * (ra + 1) := (Nat.mul_succ (2 ^ L) ra).symm

/-- Existence of a positive shift exponent `1 ≤ L` passing the loop condition of
`Nat.mulDivFind`. -/
theorem exists_mulDiv_shift {N d : ℕ} (hd : 0 < d) (hN : d ≤ N + 1) :
    ∃ L : ℕ, 1 ≤ L ∧
      (2 ^ L + d - 1) / d * d * (N - (N + 1) % d) < 2 ^ L * (N - (N + 1) % d + 1) := by
  obtain ⟨L, c, hL, rfl, hlt⟩ := exists_mulDiv_pow_two hd hN
  exact ⟨L, hL, hlt⟩

/-- Computes the minimal positive shift exponent `L ≥ 1` and ceiling multiplier
`c = (2 ^ L + d - 1) / d` such that `c * d * (N - (N + 1) % d) < 2 ^ L * (N - (N + 1) % d + 1)`
for `0 < d` and `d ≤ N + 1`. -/
def mulDivFind (N d : ℕ) (hd : 0 < d) (hN : d ≤ N + 1) : ℕ × ℕ :=
  let L := Nat.find (exists_mulDiv_shift hd hN)
  (L, (2 ^ L + d - 1) / d)

/-- Definitional characterization of `Nat.mulDivFind` via `Nat.find`. -/
theorem mulDivFind_def (N d : ℕ) (hd : 0 < d) (hN : d ≤ N + 1) :
    Nat.mulDivFind N d hd hN =
      (Nat.find (exists_mulDiv_shift hd hN),
        (2 ^ Nat.find (exists_mulDiv_shift hd hN) + d - 1) / d) :=
  rfl

@[simp]
theorem mulDivFind_snd (N d : ℕ) (hd : 0 < d) (hN : d ≤ N + 1) :
    (Nat.mulDivFind N d hd hN).2 = (2 ^ (Nat.mulDivFind N d hd hN).1 + d - 1) / d :=
  rfl

/-- Specification of `Nat.mulDivFind`: its first component `L` satisfies `1 ≤ L`, its second
component is `(2 ^ L + d - 1) / d`, and
`c * d * (N - (N + 1) % d) < 2 ^ L * (N - (N + 1) % d + 1)`. -/
theorem mulDivFind_spec (N d : ℕ) (hd : 0 < d) (hN : d ≤ N + 1) :
    1 ≤ (Nat.mulDivFind N d hd hN).1 ∧
      (Nat.mulDivFind N d hd hN).2 = (2 ^ (Nat.mulDivFind N d hd hN).1 + d - 1) / d ∧
      (Nat.mulDivFind N d hd hN).2 * d * (N - (N + 1) % d) <
        2 ^ (Nat.mulDivFind N d hd hN).1 * (N - (N + 1) % d + 1) := by
  have hspec := Nat.find_spec (exists_mulDiv_shift hd hN)
  exact ⟨hspec.1, rfl, hspec.2⟩

/-- Minimality of `(Nat.mulDivFind N d hd hN).1`: every positive shift exponent `1 ≤ L'` strictly
smaller than `(Nat.mulDivFind N d hd hN).1` fails the loop inequality. -/
theorem mulDivFind_min {N d : ℕ} (hd : 0 < d) (hN : d ≤ N + 1) {L' : ℕ}
    (hL' : 1 ≤ L') (hlt : L' < (Nat.mulDivFind N d hd hN).1) :
    2 ^ L' * (N - (N + 1) % d + 1) ≤ (2 ^ L' + d - 1) / d * d * (N - (N + 1) % d) := by
  have hnot := Nat.find_min (exists_mulDiv_shift hd hN) hlt
  exact Nat.not_lt.mp fun hpass ↦ hnot ⟨hL', hpass⟩

/-- Correctness of `Nat.mulDivFind`: for `0 < d`, `d ≤ N + 1`, and every `n ≤ N`,
`n / d = ((Nat.mulDivFind N d hd hN).2 * n) / 2 ^ (Nat.mulDivFind N d hd hN).1`. -/
theorem div_eq_mulDivFind {N d : ℕ} (hd : 0 < d) (hN : d ≤ N + 1) (n : ℕ) (hn : n ≤ N) :
    n / d = ((Nat.mulDivFind N d hd hN).2 * n) / 2 ^ (Nat.mulDivFind N d hd hN).1 := by
  obtain ⟨_, hc, hhi⟩ := mulDivFind_spec N d hd hN
  set L : ℕ := (Nat.mulDivFind N d hd hN).1
  set c : ℕ := (Nat.mulDivFind N d hd hN).2
  have hlo : 2 ^ L ≤ c * d := by
    have hdiv : d * ((2 ^ L + d - 1) / d) + (2 ^ L + d - 1) % d = 2 ^ L + d - 1 :=
      Nat.div_add_mod (2 ^ L + d - 1) d
    have hmod : (2 ^ L + d - 1) % d ≤ d - 1 :=
      Nat.le_sub_one_of_lt (Nat.mod_lt (2 ^ L + d - 1) hd)
    have hsum : 2 ^ L + (d - 1) ≤ c * d + (d - 1) := by
      calc
        2 ^ L + (d - 1) = 2 ^ L + d - 1 := (Nat.add_sub_assoc hd (2 ^ L)).symm
        _ = d * ((2 ^ L + d - 1) / d) + (2 ^ L + d - 1) % d := hdiv.symm
        _ ≤ d * c + (d - 1) := by rw [← hc]; exact Nat.add_le_add_left hmod _
        _ = c * d + (d - 1) := by rw [Nat.mul_comm]
    exact Nat.le_of_add_le_add_right hsum
  exact div_eq_mul_div_of_mul_lt hd (Nat.two_pow_pos L) hN hlo hhi n hn

end Nat

end MulDivFinder

end Papers.arxiv_2604_26019
