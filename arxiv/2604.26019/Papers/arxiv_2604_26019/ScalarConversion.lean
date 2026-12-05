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

public import Papers.arxiv_2604_26019.DigitLength

import Papers.arxiv_2604_26019.FloorDivision

/-!
# Scalar Decimal Conversion, Signed Formatting, and 32-Bit Pseudo-Remainder Lookup

Formalization of the scalar baseline routines, signed 64-bit formatting, literature chunking and
quotient bounds, 64-bit multiplicative division by `100`, and the 32-bit pseudo-remainder
four-digit and one-to-four-digit emitters from Jaël Champagne Gareau and Daniel Lemire,
*Converting an Integer to a Decimal String in Under Two Nanoseconds*
(`main.tex`).

## Main declarations

- **Classic repeated division (`fig:naive_listing`)**:
  - `DecimalFormatting.naiveRevDigits`, `DecimalFormatting.naiveRevDigits_def`,
    `DecimalFormatting.naiveRevDigits_zero`, `DecimalFormatting.naiveRevDigits_of_pos`.
  - `DecimalFormatting.naiveToChars`, `DecimalFormatting.naiveToChars_def`,
    `DecimalFormatting.naiveToChars_zero`, `DecimalFormatting.naiveToChars_of_ne_zero`,
    `DecimalFormatting.naiveToChars_length`.
  - `DecimalFormatting.naiveToCharsWithZero`, `DecimalFormatting.naiveToCharsWithZero_def`,
    `DecimalFormatting.naiveToCharsWithZero_zero`,
    `DecimalFormatting.naiveToCharsWithZero_eq_toDigits_ten`,
    `DecimalFormatting.length_naiveToCharsWithZero`.
- **Signed decimal formatting**:
  - `DecimalFormatting.intToDecimalChars`, `DecimalFormatting.intToDecimalChars_def`,
    `DecimalFormatting.intToDecimalChars_of_nonneg`, `DecimalFormatting.intToDecimalChars_of_neg`,
    `DecimalFormatting.intToDecimalChars_zero`.
  - `DecimalFormatting.int64ToDecimalChars`, `DecimalFormatting.int64ToDecimalChars_def`,
    `DecimalFormatting.toNat_neg_toUInt64_eq_natAbs`,
    `DecimalFormatting.toNat_toUInt64_eq_natAbs_of_nonneg`,
    `DecimalFormatting.int64ToDecimalChars_eq`, `DecimalFormatting.int64ToDecimalChars_minValue`.
- **Literature chunking and 64-bit split bounds**:
  - `DecimalFormatting.hopman_example_chunks_112345678`,
    `DecimalFormatting.uint64_div_pow_ten_lt_two_pow_31`,
    `DecimalFormatting.toDigits_ten_div_pow_ten_of_ge`.
- **64-bit multiplicative division by `100`**:
  - `Nat.div_hundred_eq_mul_div_two_pow_64`.
- **32-bit pseudo-remainder and 256-entry lookup table**:
  - `DecimalFormatting.twoDigitTable100`, `DecimalFormatting.twoDigitTable100_def`,
    `DecimalFormatting.twoDigitTable100_fst`, `DecimalFormatting.twoDigitTable100_snd`,
    `DecimalFormatting.toChar_twoDigitTable100`.
  - `DecimalFormatting.pseudoRemRecip`, `DecimalFormatting.pseudoRemRecip_def`,
    `DecimalFormatting.pseudoRem8`, `DecimalFormatting.pseudoRem8_def`,
    `DecimalFormatting.pseudoRemDigitVal`, `DecimalFormatting.pseudoRemDigitVal_def`,
    `DecimalFormatting.pseudoRemDigitVal_lt_hundred`,
    `DecimalFormatting.pseudoRemTwoDigitTable`, `DecimalFormatting.pseudoRemTwoDigitTable_def`,
    `DecimalFormatting.pseudoRemTwoDigitTable_fst`,
    `DecimalFormatting.pseudoRemTwoDigitTable_snd`.
  - `DecimalFormatting.mul_pseudoRemRecip_lt_two_pow_32`,
    `DecimalFormatting.toNat_mul_pseudoRemRecip`,
    `DecimalFormatting.uint32_mul_pseudoRemRecip_shift24`, `DecimalFormatting.pseudoRem8_eq`,
    `DecimalFormatting.pseudoRemDigitVal_pseudoRem8`, `DecimalFormatting.pseudoRem8_injOn_mod_100`,
    `DecimalFormatting.pseudoRemTwoDigitTable_pseudoRem8`.
- **Scalar 4-digit and 1–4-digit emitters**:
  - `DecimalFormatting.writeFourDigits10000`, `DecimalFormatting.writeFourDigits10000_def`,
    `DecimalFormatting.length_writeFourDigits10000`,
    `DecimalFormatting.bytes_writeFourDigits10000`,
    `DecimalFormatting.chars_writeFourDigits10000`.
  - `DecimalFormatting.writeOneToFourDigits10000`,
    `DecimalFormatting.writeOneToFourDigits10000_def`,
    `DecimalFormatting.length_writeOneToFourDigits10000`,
    `DecimalFormatting.chars_writeOneToFourDigits10000`,
    `DecimalFormatting.chars_writeOneToFourDigits10000_div_pow_sixteen`.

## Source correspondence

- `main.tex`:
  - Section 2 (`lines 220–244`, `\label{fig:naive_listing}`): signed sign-magnitude conversion and
    repeated division by `10` (`naiveRevDigits`, `naiveToChars`, `naiveToCharsWithZero`,
    `intToDecimalChars`, `int64ToDecimalChars`).
  - Section 2 (`lines 364–367`, `471–475`): Hopman 4-digit chunk example on `112345678` and
    LLVM `libc++` split by `10^10` (`< 2^{31}`).
  - Section 5.3 (`lines 952–965`): 64-bit multiplicative division by `100` using
    $\lceil 2^{64} / 100 \rceil = 184467440737095517$, 32-bit reciprocal `167773`, 8-bit
    pseudo-remainder, 256-entry two-digit lookup table, and `write_four_digits_10000`.
  - Section 5.4 (`lines 1016`, `1034–1037`, `\label{fig:homogeneous_17_20}`): 1–4-digit prefix
    emitter `write_one_two_three_or_four_digits_10000` and `10^{16}` high-chunk correctness.

## Formalization notes

- Note that `uint64_to_str_naive` in `\label{fig:naive_listing}` (`main.tex` lines 230–240)
  executes `while (n > 0)` and therefore emits an empty list on `0` (consistent with the
  `[1, 2^{64}-1]` scope at line 223); `DecimalFormatting.naiveToChars` models this loop directly
  while `DecimalFormatting.naiveToCharsWithZero` explicitly handles `0 ↦ ['0']`.
-/

@[expose] public section

namespace Papers.arxiv_2604_26019

section MultiplicativeDivisionHundred

namespace Nat

/-- Standard 64-bit multiplicative division by `100` using `⌈2 ^ 64 / 100⌉ = 184467440737095517`:
for every 32-bit unsigned integer `n < 2 ^ 32`, `n / 100 = (184467440737095517 * n) / 2 ^ 64`. -/
theorem div_hundred_eq_mul_div_two_pow_64 :
    ∀ n < 2 ^ 32, n / 100 = (184467440737095517 * n) / 2 ^ 64 := by
  intro n hn
  have hn_le : n ≤ 2 ^ 32 - 1 := Nat.le_sub_one_of_lt hn
  exact div_eq_mul_div_of_mul_lt (d := 100) (N := 2 ^ 32 - 1)
    (c := 184467440737095517) (m := 2 ^ 64)
    (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n hn_le

end Nat

end MultiplicativeDivisionHundred

namespace DecimalFormatting

open _root_.Nat

/-! ### Classic Repeated Division (`uint64_to_str_naive`) -/

/-- Reversed ASCII decimal byte list produced by repeated `n % 10` and `n / 10` while `n > 0`. -/
def naiveRevDigits : ℕ → List UInt8
  | 0 => []
  | n + 1 => asciiDigitByte ((n + 1) % 10) :: naiveRevDigits ((n + 1) / 10)
termination_by n => n

/-- Definitional expansion of `DecimalFormatting.naiveRevDigits`. -/
theorem naiveRevDigits_def (n : ℕ) :
    naiveRevDigits n =
      if n = 0 then [] else asciiDigitByte (n % 10) :: naiveRevDigits (n / 10) := by
  cases n with
  | zero =>
    rw [naiveRevDigits]
    rfl
  | succ k =>
    simp only [Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false, ↓reduceIte]
    rw [naiveRevDigits]

@[simp]
theorem naiveRevDigits_zero : naiveRevDigits 0 = [] := by
  rw [naiveRevDigits]

/-- For every positive natural number `n`, `naiveRevDigits n` extracts `asciiDigitByte (n % 10)`
and recurses on `n / 10`. -/
theorem naiveRevDigits_of_pos {n : ℕ} (hn : 0 < n) :
    naiveRevDigits n = asciiDigitByte (n % 10) :: naiveRevDigits (n / 10) := by
  rw [naiveRevDigits_def, ite_eq_right (fun h ↦ absurd h (Nat.ne_of_gt hn))]

/-- Classic repeated-division conversion of a `UInt64` matching `uint64_to_str_naive`: reverses the
byte sequence from `naiveRevDigits n.toNat` and maps each byte to `Char`. -/
def naiveToChars (n : UInt64) : List Char :=
  (naiveRevDigits n.toNat).reverse.map UInt8.toChar

/-- Definitional expansion of `DecimalFormatting.naiveToChars`. -/
theorem naiveToChars_def (n : UInt64) :
    naiveToChars n = (naiveRevDigits n.toNat).reverse.map UInt8.toChar :=
  rfl

@[simp]
theorem naiveToChars_zero : naiveToChars 0 = [] := by
  simp [naiveToChars_def]

private lemma map_toChar_reverse_naiveRevDigits {m : ℕ} (hm : 0 < m) :
    (naiveRevDigits m).reverse.map UInt8.toChar = Nat.toDigits 10 m := by
  induction m using Nat.strong_induction_on with
  | ind k ih =>
    by_cases hk10 : k < 10
    · rw [naiveRevDigits_of_pos hm, Nat.div_eq_of_lt hk10, Nat.mod_eq_of_lt hk10,
        naiveRevDigits_zero, List.reverse_singleton, List.map_singleton,
        asciiDigitByte_toChar hk10, Nat.toDigits_of_lt_base hk10]
    · have hk_ge : 10 ≤ k := Nat.le_of_not_lt hk10
      have hdiv_pos : 0 < k / 10 := Nat.div_pos hk_ge (by decide)
      have hdiv_lt : k / 10 < k := Nat.div_lt_self hm (by decide)
      rw [naiveRevDigits_of_pos hm, List.reverse_cons, List.map_append, List.map_singleton,
        ih (k / 10) hdiv_lt hdiv_pos, asciiDigitByte_toChar (Nat.mod_lt k (by decide)),
        Nat.toDigits_of_base_le (by decide) hk_ge]

/-- For every nonzero `n : UInt64`, `naiveToChars n` equals `Nat.toDigits 10 n.toNat`. -/
theorem naiveToChars_of_ne_zero {n : UInt64} (hn : n ≠ 0) :
    naiveToChars n = Nat.toDigits 10 n.toNat := by
  have hpos : 0 < n.toNat := Nat.pos_of_ne_zero fun h ↦ hn (UInt64.toNat_inj.mp h)
  rw [naiveToChars_def, map_toChar_reverse_naiveRevDigits hpos]

/-- For every nonzero `n : UInt64`, `(naiveToChars n).length` equals `decimalLength n.toNat`. -/
theorem naiveToChars_length {n : UInt64} (hn : n ≠ 0) :
    (naiveToChars n).length = decimalLength n.toNat := by
  rw [naiveToChars_of_ne_zero hn, decimalLength_eq_length_toDigits]

/-- Zero-guarded repeated-division conversion returning `['0']` on `0` and `naiveToChars n` for
`n ≠ 0`. -/
def naiveToCharsWithZero (n : UInt64) : List Char :=
  if n = 0 then ['0'] else naiveToChars n

/-- Definitional expansion of `DecimalFormatting.naiveToCharsWithZero`. -/
theorem naiveToCharsWithZero_def (n : UInt64) :
    naiveToCharsWithZero n = if n = 0 then ['0'] else naiveToChars n :=
  rfl

@[simp]
theorem naiveToCharsWithZero_zero : naiveToCharsWithZero 0 = ['0'] := by
  simp [naiveToCharsWithZero_def]

/-- For every `n : UInt64`, `naiveToCharsWithZero n` equals `Nat.toDigits 10 n.toNat`. -/
theorem naiveToCharsWithZero_eq_toDigits_ten (n : UInt64) :
    naiveToCharsWithZero n = Nat.toDigits 10 n.toNat := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [Nat.toDigits_zero]
  · rw [naiveToCharsWithZero_def, ite_eq_right (fun h ↦ absurd h hn), naiveToChars_of_ne_zero hn]

@[simp]
theorem length_naiveToCharsWithZero (n : UInt64) :
    (naiveToCharsWithZero n).length = decimalLength n.toNat := by
  rw [naiveToCharsWithZero_eq_toDigits_ten, decimalLength_eq_length_toDigits]

/-! ### Signed Integer Decimal Formatting -/

/-- Canonical decimal representation of an arbitrary integer `n : ℤ`: prepends `'-'` when `n < 0`
and formats `n.natAbs` in base `10`. -/
def intToDecimalChars (n : ℤ) : List Char :=
  if n < 0 then '-' :: Nat.toDigits 10 n.natAbs else Nat.toDigits 10 n.natAbs

/-- Definitional expansion of `DecimalFormatting.intToDecimalChars`. -/
theorem intToDecimalChars_def (n : ℤ) :
    intToDecimalChars n =
      if n < 0 then '-' :: Nat.toDigits 10 n.natAbs else Nat.toDigits 10 n.natAbs :=
  rfl

/-- For non-negative integers `0 ≤ n`, `intToDecimalChars n` emits `Nat.toDigits 10 n.natAbs`. -/
theorem intToDecimalChars_of_nonneg {n : ℤ} (hn : 0 ≤ n) :
    intToDecimalChars n = Nat.toDigits 10 n.natAbs := by
  rw [intToDecimalChars_def, ite_eq_right (fun h ↦ absurd h (Int.not_lt.mpr hn))]

/-- For negative integers `n < 0`, `intToDecimalChars n` prepends `'-'` to
`Nat.toDigits 10 n.natAbs`. -/
theorem intToDecimalChars_of_neg {n : ℤ} (hn : n < 0) :
    intToDecimalChars n = '-' :: Nat.toDigits 10 n.natAbs := by
  rw [intToDecimalChars_def, ite_eq_left hn]

@[simp]
theorem intToDecimalChars_zero : intToDecimalChars 0 = ['0'] := by
  simp [intToDecimalChars_def, Nat.toDigits_zero]

/-- Two's-complement safe `Int64` decimal formatting: when `n < 0`, prepends `'-'` and converts
the unsigned negation `-n.toUInt64`, avoiding signed `INT64_MIN` negation overflow. -/
def int64ToDecimalChars (n : Int64) : List Char :=
  if n < 0 then
    '-' :: Nat.toDigits 10 (-n.toUInt64).toNat
  else
    Nat.toDigits 10 n.toUInt64.toNat

/-- Definitional expansion of `DecimalFormatting.int64ToDecimalChars`. -/
theorem int64ToDecimalChars_def (n : Int64) :
    int64ToDecimalChars n =
      if n < 0 then '-' :: Nat.toDigits 10 (-n.toUInt64).toNat
      else Nat.toDigits 10 n.toUInt64.toNat :=
  rfl

private lemma int64_toInt_eq_cond (n : Int64) :
    n.toInt =
      if 2 * n.toUInt64.toNat < 2 ^ 64 then (n.toUInt64.toNat : ℤ)
      else (n.toUInt64.toNat : ℤ) - (2 ^ 64 : ℤ) := by
  have hbv := BitVec.toInt_eq_toNat_cond n.toBitVec
  have hnat : n.toBitVec.toNat = n.toUInt64.toNat := by
    rw [← Int64.toBitVec_toUInt64 n, UInt64.toNat_toBitVec]
  change n.toBitVec.toInt = _
  rw [hbv, hnat]
  norm_cast

/-- For every negative `n : Int64` (including `Int64.minValue`), unsigned negation
`(-n.toUInt64).toNat` equals `n.toInt.natAbs`. -/
theorem toNat_neg_toUInt64_eq_natAbs {n : Int64} (hn : n < 0) :
    (-n.toUInt64).toNat = n.toInt.natAbs := by
  have hlt : n.toInt < 0 := by
    simpa using Int64.lt_iff_toInt_lt.mp hn
  have hcond := int64_toInt_eq_cond n
  split_ifs at hcond with htwo
  · omega
  · have hlt64 : n.toUInt64.toNat < 2 ^ 64 := n.toUInt64.toNat_lt
    have hpos : 0 < n.toUInt64.toNat := by omega
    rw [UInt64.toNat_neg]
    have hsz : UInt64.size = 2 ^ 64 := rfl
    rw [hsz, Nat.mod_eq_of_lt (by omega)]
    omega

/-- For every non-negative `n : Int64`, `n.toUInt64.toNat` equals `n.toInt.natAbs`. -/
theorem toNat_toUInt64_eq_natAbs_of_nonneg {n : Int64} (hn : 0 ≤ n) :
    n.toUInt64.toNat = n.toInt.natAbs := by
  have hle : 0 ≤ n.toInt := by
    simpa using Int64.le_iff_toInt_le.mp hn
  have hcond := int64_toInt_eq_cond n
  split_ifs at hcond with htwo
  · omega
  · have hlt64 : n.toUInt64.toNat < 2 ^ 64 := n.toUInt64.toNat_lt
    omega

/-- For every `n : Int64`, `int64ToDecimalChars n` agrees with `intToDecimalChars n.toInt`. -/
theorem int64ToDecimalChars_eq (n : Int64) :
    int64ToDecimalChars n = intToDecimalChars n.toInt := by
  rw [int64ToDecimalChars_def]
  by_cases hn : n < 0
  · have hlt : n.toInt < 0 := by simpa using Int64.lt_iff_toInt_lt.mp hn
    rw [ite_eq_left hn, toNat_neg_toUInt64_eq_natAbs hn, intToDecimalChars_of_neg hlt]
  · have hge0 : 0 ≤ n := Int64.not_lt.mp hn
    have hle : 0 ≤ n.toInt := by simpa using Int64.le_iff_toInt_le.mp hge0
    rw [ite_eq_right hn, toNat_toUInt64_eq_natAbs_of_nonneg hge0, intToDecimalChars_of_nonneg hle]

/-- Correctness on `Int64.minValue` (`-2 ^ 63`): `int64ToDecimalChars Int64.minValue` renders as
`"-9223372036854775808"`. -/
theorem int64ToDecimalChars_minValue :
    String.ofList (int64ToDecimalChars Int64.minValue) = "-9223372036854775808" := by
  rw [int64ToDecimalChars_eq, Int64.toInt_minValue, intToDecimalChars_of_neg (by norm_num)]
  have hnat : (-2 ^ 63 : ℤ).natAbs = 9223372036854775808 := by norm_num
  have hdig : Nat.toDigits 10 9223372036854775808 =
      ['9', '2', '2', '3', '3', '7', '2', '0', '3', '6', '8', '5', '4', '7', '7', '5', '8', '0',
        '8'] :=
    (eq_toDigits_ten_of_positional (by decide)
      (by
        intro c hc
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
        rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
          rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
      (by decide) (by decide)).symm
  rw [hnat, hdig]

/-! ### Literature Chunking and 64-Bit Split Bounds -/

/-- Hopman's 4-digit chunking example (`112345678`): dividing into `10 ^ 8` and `10 ^ 4` chunks
produces `0001`, `1234`, and `5678`. -/
theorem hopman_example_chunks_112345678 :
    112345678 / 10 ^ 8 = 1 ∧
      (112345678 / 10 ^ 4) % 10 ^ 4 = 1234 ∧
      112345678 % 10 ^ 4 = 5678 ∧
      String.ofList (zeroPaddedDigits 4 (112345678 / 10 ^ 8)) = "0001" ∧
      String.ofList (zeroPaddedDigits 4 ((112345678 / 10 ^ 4) % 10 ^ 4)) = "1234" ∧
      String.ofList (zeroPaddedDigits 4 (112345678 % 10 ^ 4)) = "5678" := by
  have hd1 : Nat.toDigits 10 (112345678 / 10 ^ 8) = ['1'] :=
    (eq_toDigits_ten_of_positional (by decide)
      (by intro c hc; simp only [List.mem_singleton] at hc; subst hc; decide)
      (by decide) (by decide)).symm
  have hd2 : Nat.toDigits 10 ((112345678 / 10 ^ 4) % 10 ^ 4) = ['1', '2', '3', '4'] :=
    (eq_toDigits_ten_of_positional (by decide)
      (by
        intro c hc
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
        rcases hc with rfl | rfl | rfl | rfl <;> decide)
      (by decide) (by decide)).symm
  have hd3 : Nat.toDigits 10 (112345678 % 10 ^ 4) = ['5', '6', '7', '8'] :=
    (eq_toDigits_ten_of_positional (by decide)
      (by
        intro c hc
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
        rcases hc with rfl | rfl | rfl | rfl <;> decide)
      (by decide) (by decide)).symm
  simp only [zeroPaddedDigits_def, hd1, hd2, hd3]
  decide

/-- LLVM `libc++` 64-bit split bound: for every `x : UInt64`, `x.toNat / 10 ^ 10 < 2 ^ 31`. -/
theorem uint64_div_pow_ten_lt_two_pow_31 (x : UInt64) :
    x.toNat / 10 ^ 10 < 2 ^ 31 := by
  rw [Nat.div_lt_iff_lt_mul (by decide)]
  exact lt_of_lt_of_le x.toNat_lt (by norm_num)

/-- LLVM `libc++` 64-bit split decomposition: when `10 ^ 10 ≤ x.toNat`, `Nat.toDigits 10 x.toNat`
splits into `Nat.toDigits 10 (x.toNat / 10 ^ 10)` followed by the 10 zero-padded low digits. -/
theorem toDigits_ten_div_pow_ten_of_ge {x : UInt64} (hx : 10 ^ 10 ≤ x.toNat) :
    Nat.toDigits 10 x.toNat =
      Nat.toDigits 10 (x.toNat / 10 ^ 10) ++ zeroPaddedDigits 10 (x.toNat % 10 ^ 10) := by
  have hq_pos : 0 < x.toNat / 10 ^ 10 := Nat.div_pos hx (by decide)
  have hr_lt : x.toNat % 10 ^ 10 < 10 ^ 10 := Nat.mod_lt x.toNat (by decide)
  have hsplit := toDigits_ten_mul_pow_add (k := 10) (by decide) hq_pos hr_lt
  simpa [Nat.div_add_mod'] using hsplit

/-! ### 32-Bit Pseudo-Remainder and 256-Entry Two-Digit Lookup Table -/

/-- Standard 100-entry two-digit ASCII byte pair lookup table for `r ∈ [0, 100)`. -/
def twoDigitTable100 (r : Fin 100) : UInt8 × UInt8 :=
  (asciiDigitByte (r.val / 10), asciiDigitByte (r.val % 10))

/-- Definitional expansion of `DecimalFormatting.twoDigitTable100`. -/
theorem twoDigitTable100_def (r : Fin 100) :
    twoDigitTable100 r = (asciiDigitByte (r.val / 10), asciiDigitByte (r.val % 10)) :=
  rfl

@[simp]
theorem twoDigitTable100_fst (r : Fin 100) :
    (twoDigitTable100 r).1 = asciiDigitByte (r.val / 10) :=
  rfl

@[simp]
theorem twoDigitTable100_snd (r : Fin 100) :
    (twoDigitTable100 r).2 = asciiDigitByte (r.val % 10) :=
  rfl

/-- Converting `twoDigitTable100 r` to `Char` produces `zeroPaddedDigits 2 r.val`. -/
theorem toChar_twoDigitTable100 (r : Fin 100) :
    [(twoDigitTable100 r).1.toChar, (twoDigitTable100 r).2.toChar] =
      zeroPaddedDigits 2 r.val := by
  have hdiv_lt : r.val / 10 < 10 := by omega
  have hmod_lt : r.val % 10 < 10 := Nat.mod_lt r.val (by decide)
  rw [twoDigitTable100_fst, twoDigitTable100_snd, asciiDigitByte_toChar hdiv_lt,
    asciiDigitByte_toChar hmod_lt, zeroPaddedDigits_def]
  by_cases hr10 : r.val < 10
  · have hd0 : r.val / 10 = 0 := Nat.div_eq_of_lt hr10
    have hm : r.val % 10 = r.val := Nat.mod_eq_of_lt hr10
    have h0 : Nat.digitChar 0 = '0' := (asciiDigitByte_toChar (by decide : 0 < 10)).symm
    rw [hd0, hm, Nat.toDigits_of_lt_base hr10, h0]
    rfl
  · have hge : 10 ≤ r.val := Nat.le_of_not_lt hr10
    have hdig : Nat.toDigits 10 r.val =
        [Nat.digitChar (r.val / 10), Nat.digitChar (r.val % 10)] := by
      rw [Nat.toDigits_of_base_le (by decide) hge, Nat.toDigits_of_lt_base hdiv_lt]
      rfl
    rw [hdig]
    rfl

/-- 32-bit fixed-point reciprocal constant `⌈2 ^ 24 / 100⌉ = 167773`. -/
def pseudoRemRecip : ℕ := 167773

/-- Definitional expansion of `DecimalFormatting.pseudoRemRecip`. -/
theorem pseudoRemRecip_def : pseudoRemRecip = 167773 :=
  rfl

/-- 8-bit pseudo-remainder extracted from bits `[23:16]` of `x * 167773`. -/
def pseudoRem8 (x : UInt32) : UInt8 :=
  ((x * UInt32.ofNat pseudoRemRecip) >>> 16).toUInt8

/-- Definitional expansion of `DecimalFormatting.pseudoRem8`. -/
theorem pseudoRem8_def (x : UInt32) :
    pseudoRem8 x = ((x * UInt32.ofNat pseudoRemRecip) >>> 16).toUInt8 :=
  rfl

/-- True remainder in `[0, 100)` recovered from an 8-bit pseudo-remainder index `k : Fin 256`. -/
def pseudoRemDigitVal (k : Fin 256) : ℕ :=
  ((k.val + 1) * 65536 - 1) / pseudoRemRecip

/-- Definitional expansion of `DecimalFormatting.pseudoRemDigitVal`. -/
theorem pseudoRemDigitVal_def (k : Fin 256) :
    pseudoRemDigitVal k = ((k.val + 1) * 65536 - 1) / pseudoRemRecip :=
  rfl

/-- Every entry `pseudoRemDigitVal k` (`k : Fin 256`) lies strictly below `100`. -/
theorem pseudoRemDigitVal_lt_hundred (k : Fin 256) :
    pseudoRemDigitVal k < 100 := by
  rw [pseudoRemDigitVal_def, pseudoRemRecip_def, Nat.div_lt_iff_lt_mul (by decide)]
  omega

/-- 256-entry two-digit ASCII lookup table indexed directly by `pseudoRem8`. -/
def pseudoRemTwoDigitTable (k : Fin 256) : UInt8 × UInt8 :=
  twoDigitTable100 ⟨pseudoRemDigitVal k, pseudoRemDigitVal_lt_hundred k⟩

/-- Definitional expansion of `DecimalFormatting.pseudoRemTwoDigitTable`. -/
theorem pseudoRemTwoDigitTable_def (k : Fin 256) :
    pseudoRemTwoDigitTable k =
      twoDigitTable100 ⟨pseudoRemDigitVal k, pseudoRemDigitVal_lt_hundred k⟩ :=
  rfl

@[simp]
theorem pseudoRemTwoDigitTable_fst (k : Fin 256) :
    (pseudoRemTwoDigitTable k).1 = asciiDigitByte (pseudoRemDigitVal k / 10) := by
  rw [pseudoRemTwoDigitTable_def, twoDigitTable100_fst]

@[simp]
theorem pseudoRemTwoDigitTable_snd (k : Fin 256) :
    (pseudoRemTwoDigitTable k).2 = asciiDigitByte (pseudoRemDigitVal k % 10) := by
  rw [pseudoRemTwoDigitTable_def, twoDigitTable100_snd]

/-- No 32-bit overflow occurs when multiplying `n < 10 ^ 4` by `pseudoRemRecip = 167773`. -/
theorem mul_pseudoRemRecip_lt_two_pow_32 {n : ℕ} (hn : n < 10 ^ 4) :
    n * pseudoRemRecip < 2 ^ 32 := by
  rw [pseudoRemRecip_def]
  omega

/-- Exact natural value of `x * UInt32.ofNat pseudoRemRecip` for `x.toNat < 10 ^ 4`. -/
theorem toNat_mul_pseudoRemRecip {x : UInt32} (hx : x.toNat < 10 ^ 4) :
    (x * UInt32.ofNat pseudoRemRecip).toNat = x.toNat * pseudoRemRecip := by
  have hrec : pseudoRemRecip < UInt32.size := by
    rw [pseudoRemRecip_def]
    decide
  rw [UInt32.toNat_mul, UInt32.toNat_ofNat_of_lt' hrec,
    Nat.mod_eq_of_lt (mul_pseudoRemRecip_lt_two_pow_32 hx)]

private lemma mul_pseudoRemRecip_div_pow24 {n : ℕ} (hn : n < 10 ^ 4) :
    n * pseudoRemRecip / 16777216 = n / 100 := by
  rw [pseudoRemRecip_def]
  set q := n / 100
  set r := n % 100
  have hqr : n = 100 * q + r := (Nat.div_add_mod n 100).symm
  have hr : r < 100 := Nat.mod_lt n (by decide)
  have hq : q < 100 := by omega
  have hlo : q * 16777216 ≤ (100 * q + r) * 167773 := by omega
  have hhi : (100 * q + r) * 167773 < (q + 1) * 16777216 := by omega
  rw [hqr]
  exact Nat.div_eq_of_lt_le hlo hhi

/-- Shifting `x * UInt32.ofNat pseudoRemRecip` right by `24` bits computes `x.toNat / 100` for
every `x.toNat < 10 ^ 4`. -/
theorem uint32_mul_pseudoRemRecip_shift24 {x : UInt32} (hx : x.toNat < 10 ^ 4) :
    ((x * UInt32.ofNat pseudoRemRecip) >>> 24).toNat = x.toNat / 100 := by
  rw [UInt32.toNat_shiftRight]
  have h24 : (24 : UInt32).toNat % 32 = 24 := rfl
  rw [h24, toNat_mul_pseudoRemRecip hx, Nat.shiftRight_eq_div_pow]
  have hpow : (2 : ℕ) ^ 24 = 16777216 := rfl
  rw [hpow]
  exact mul_pseudoRemRecip_div_pow24 hx

/-- Arithmetic characterization of `(pseudoRem8 x).toNat` for `x.toNat < 10 ^ 4`. -/
theorem pseudoRem8_eq {x : UInt32} (hx : x.toNat < 10 ^ 4) :
    (pseudoRem8 x).toNat = (x.toNat * pseudoRemRecip / 65536) % 256 := by
  rw [pseudoRem8_def, UInt32.toNat_toUInt8, UInt32.toNat_shiftRight]
  have h16 : (16 : UInt32).toNat % 32 = 16 := rfl
  rw [h16, toNat_mul_pseudoRemRecip hx, Nat.shiftRight_eq_div_pow]

private lemma pseudoRem_bounds_div {q r b k : ℕ} (hq : q < 100)
    (hk : k + 256 * q = b) (hlo : b * 65536 ≤ (100 * q + r) * 167773)
    (hhi : (100 * q + r) * 167773 < (b + 1) * 65536) :
    ((k + 1) * 65536 - 1) / 167773 = r := by
  have hk_lo : k * 65536 ≤ 84 * q + r * 167773 := by
    rw [← hk] at hlo
    linarith
  have hk_hi : r * 167773 < (k + 1) * 65536 := by
    rw [← hk] at hhi
    linarith
  have h1 : r * 167773 ≤ (k + 1) * 65536 - 1 := Nat.le_sub_one_of_lt hk_hi
  have h2 : (k + 1) * 65536 - 1 < (r + 1) * 167773 := by
    have hq_le : q ≤ 99 := Nat.le_sub_one_of_lt hq
    have hsub : (k + 1) * 65536 - 1 = k * 65536 + 65535 := by
      have hge : 1 ≤ (k + 1) * 65536 := by omega
      omega
    linarith
  exact Nat.div_eq_of_lt_le h1 h2

/-- For every `x : UInt32` with `x.toNat < 10 ^ 4`, the 256-entry decoder `pseudoRemDigitVal`
recovers the exact remainder `x.toNat % 100` from `pseudoRem8 x`. -/
theorem pseudoRemDigitVal_pseudoRem8 {x : UInt32} (hx : x.toNat < 10 ^ 4) :
    pseudoRemDigitVal ⟨(pseudoRem8 x).toNat, (pseudoRem8 x).toNat_lt⟩ = x.toNat % 100 := by
  rw [pseudoRemDigitVal_def]
  dsimp only
  rw [pseudoRem8_eq hx, pseudoRemRecip_def]
  have ha_div : x.toNat * 167773 / 16777216 = x.toNat / 100 := by
    simpa [pseudoRemRecip_def] using mul_pseudoRemRecip_div_pow24 hx
  have hb_div : (x.toNat * 167773 / 65536) / 256 = x.toNat / 100 := by
    rw [Nat.div_div_eq_div_mul]
    exact ha_div
  have hk : (x.toNat * 167773 / 65536) % 256 + 256 * (x.toNat / 100) =
      x.toNat * 167773 / 65536 := by
    rw [← hb_div]
    exact Nat.mod_add_div _ 256
  have hqr : x.toNat = 100 * (x.toNat / 100) + x.toNat % 100 :=
    (Nat.div_add_mod x.toNat 100).symm
  have hlo : (x.toNat * 167773 / 65536) * 65536 ≤
      (100 * (x.toNat / 100) + x.toNat % 100) * 167773 := by
    rw [← hqr]
    exact Nat.div_mul_le_self _ 65536
  have hhi : (100 * (x.toNat / 100) + x.toNat % 100) * 167773 <
      (x.toNat * 167773 / 65536 + 1) * 65536 := by
    rw [← hqr]
    have hlt := Nat.lt_div_mul_add (a := x.toNat * 167773) (by decide : 0 < 65536)
    omega
  exact pseudoRem_bounds_div (by omega) hk hlo hhi

/-- Injectivity of `pseudoRem8` modulo `100`: if `x₁.toNat < 10 ^ 4`, `x₂.toNat < 10 ^ 4`, and
`pseudoRem8 x₁ = pseudoRem8 x₂`, then `x₁.toNat % 100 = x₂.toNat % 100`. -/
theorem pseudoRem8_injOn_mod_100 {x₁ x₂ : UInt32}
    (hx₁ : x₁.toNat < 10 ^ 4) (hx₂ : x₂.toNat < 10 ^ 4)
    (heq : pseudoRem8 x₁ = pseudoRem8 x₂) :
    x₁.toNat % 100 = x₂.toNat % 100 := by
  have h1 := pseudoRemDigitVal_pseudoRem8 hx₁
  have h2 := pseudoRemDigitVal_pseudoRem8 hx₂
  have hfin :
      (⟨(pseudoRem8 x₁).toNat, (pseudoRem8 x₁).toNat_lt⟩ : Fin 256) =
        ⟨(pseudoRem8 x₂).toNat, (pseudoRem8 x₂).toNat_lt⟩ :=
    Fin.ext (congrArg UInt8.toNat heq)
  rw [← h1, ← h2, hfin]

/-- For every `x.toNat < 10 ^ 4`, looking up `pseudoRem8 x` in `pseudoRemTwoDigitTable` returns
the exact pair `twoDigitTable100 ⟨x.toNat % 100, _⟩`. -/
theorem pseudoRemTwoDigitTable_pseudoRem8 {x : UInt32} (hx : x.toNat < 10 ^ 4) :
    pseudoRemTwoDigitTable ⟨(pseudoRem8 x).toNat, (pseudoRem8 x).toNat_lt⟩ =
      twoDigitTable100 ⟨x.toNat % 100, Nat.mod_lt x.toNat (by decide)⟩ := by
  rw [pseudoRemTwoDigitTable_def]
  congr 1
  exact Fin.ext (pseudoRemDigitVal_pseudoRem8 hx)

private lemma toChar_pseudoRemTwoDigitTable_pseudoRem8 {x : UInt32} (hx : x.toNat < 10 ^ 4) :
    [(pseudoRemTwoDigitTable ⟨(pseudoRem8 x).toNat, (pseudoRem8 x).toNat_lt⟩).1.toChar,
      (pseudoRemTwoDigitTable ⟨(pseudoRem8 x).toNat, (pseudoRem8 x).toNat_lt⟩).2.toChar] =
      zeroPaddedDigits 2 (x.toNat % 100) := by
  rw [pseudoRemTwoDigitTable_pseudoRem8 hx]
  exact toChar_twoDigitTable100 ⟨x.toNat % 100, Nat.mod_lt x.toNat (by decide)⟩

/-! ### 4-Digit and 1–4-Digit Scalar Emitters -/

/-- Branchless 4-digit zero-padded scalar ASCII emitter (`write_four_digits_10000`): extracts the
high quotient `hiVal = prodLo >>> 24` and low pseudo-remainder `loByte = (prodLo >>> 16).toUInt8`
from `prodLo = x * 167773`, then decodes both two-digit blocks via `pseudoRemTwoDigitTable`. -/
def writeFourDigits10000 (x : UInt32) : List UInt8 :=
  let prodLo := x * UInt32.ofNat pseudoRemRecip
  let hiVal := prodLo >>> 24
  let loByte := (prodLo >>> 16).toUInt8
  let hiByte := pseudoRem8 hiVal
  let hiPair := pseudoRemTwoDigitTable ⟨hiByte.toNat, hiByte.toNat_lt⟩
  let loPair := pseudoRemTwoDigitTable ⟨loByte.toNat, loByte.toNat_lt⟩
  [hiPair.1, hiPair.2, loPair.1, loPair.2]

/-- Definitional expansion of `DecimalFormatting.writeFourDigits10000`. -/
theorem writeFourDigits10000_def (x : UInt32) :
    writeFourDigits10000 x =
      let prodLo := x * UInt32.ofNat pseudoRemRecip
      let hiVal := prodLo >>> 24
      let loByte := (prodLo >>> 16).toUInt8
      let hiByte := pseudoRem8 hiVal
      let hiPair := pseudoRemTwoDigitTable ⟨hiByte.toNat, hiByte.toNat_lt⟩
      let loPair := pseudoRemTwoDigitTable ⟨loByte.toNat, loByte.toNat_lt⟩
      [hiPair.1, hiPair.2, loPair.1, loPair.2] :=
  rfl

@[simp]
theorem length_writeFourDigits10000 (x : UInt32) :
    (writeFourDigits10000 x).length = 4 := by
  simp [writeFourDigits10000_def]

/-- Exact 4 ASCII decimal bytes emitted by `writeFourDigits10000 x` for `x.toNat < 10 ^ 4`. -/
theorem bytes_writeFourDigits10000 {x : UInt32} (hx : x.toNat < 10 ^ 4) :
    writeFourDigits10000 x =
      [asciiDigitByte (x.toNat / 1000), asciiDigitByte ((x.toNat / 100) % 10),
        asciiDigitByte ((x.toNat / 10) % 10), asciiDigitByte (x.toNat % 10)] := by
  rw [writeFourDigits10000_def]
  dsimp only
  set prodLo := x * UInt32.ofNat pseudoRemRecip
  set hiVal := prodLo >>> 24
  have hhi_val : hiVal.toNat = x.toNat / 100 := uint32_mul_pseudoRemRecip_shift24 hx
  have hhi_lt : hiVal.toNat < 10 ^ 4 := by omega
  have hhi_mod : hiVal.toNat % 100 = x.toNat / 100 := by
    rw [hhi_val]
    exact Nat.mod_eq_of_lt (by omega)
  have hhi_pair := pseudoRemTwoDigitTable_pseudoRem8 hhi_lt
  have hlo_pair :
      pseudoRemTwoDigitTable ⟨(prodLo >>> 16).toUInt8.toNat, (prodLo >>> 16).toUInt8.toNat_lt⟩ =
        twoDigitTable100 ⟨x.toNat % 100, Nat.mod_lt x.toNat (by decide)⟩ := by
    simpa [pseudoRem8_def, prodLo] using pseudoRemTwoDigitTable_pseudoRem8 hx
  rw [hhi_pair, hlo_pair]
  simp only [twoDigitTable100_fst, twoDigitTable100_snd, hhi_mod]
  have h1000 : (x.toNat / 100) / 10 = x.toNat / 1000 := Nat.div_div_eq_div_mul x.toNat 100 10
  have h10 : (x.toNat % 100) / 10 = (x.toNat / 10) % 10 := by omega
  have h1 : (x.toNat % 100) % 10 = x.toNat % 10 := by omega
  rw [h1000, h10, h1]

private lemma zeroPaddedDigits_four_eq_append {n : ℕ} (hn : n < 10 ^ 4) :
    zeroPaddedDigits 4 n = zeroPaddedDigits 2 (n / 100) ++ zeroPaddedDigits 2 (n % 100) := by
  by_cases hq0 : n / 100 = 0
  · have hn100 : n < 100 := by omega
    have hr : n % 100 = n := Nat.mod_eq_of_lt hn100
    have hz2 : zeroPaddedDigits 2 0 = ['0', '0'] := by
      rw [zeroPaddedDigits_def, Nat.toDigits_zero]
      rfl
    have hrep2 : List.replicate 2 '0' = ['0', '0'] := rfl
    rw [hq0, hr, hz2, zeroPaddedDigits_def, zeroPaddedDigits_def]
    have hlen : (Nat.toDigits 10 n).length ≤ 2 :=
      (Nat.length_toDigits_le_iff (by decide) (by decide)).mpr hn100
    have hrep : 4 - (Nat.toDigits 10 n).length = 2 + (2 - (Nat.toDigits 10 n).length) := by omega
    rw [hrep, List.replicate_add, hrep2, List.append_assoc]
  · have hq_pos : 0 < n / 100 := Nat.pos_of_ne_zero hq0
    have hr_lt : n % 100 < 100 := Nat.mod_lt n (by decide)
    have hq_lt : n / 100 < 100 := by omega
    have hdigits :
        Nat.toDigits 10 n = Nat.toDigits 10 (n / 100) ++ zeroPaddedDigits 2 (n % 100) := by
      simpa [Nat.div_add_mod'] using toDigits_ten_mul_pow_add (k := 2) (by decide) hq_pos hr_lt
    have hlen_r : (zeroPaddedDigits 2 (n % 100)).length = 2 :=
      length_zeroPaddedDigits (by decide) hr_lt
    have hlen_q : (Nat.toDigits 10 (n / 100)).length ≤ 2 :=
      (Nat.length_toDigits_le_iff (by decide) (by decide)).mpr hq_lt
    rw [zeroPaddedDigits_def, zeroPaddedDigits_def (k := 2) (r := n / 100), hdigits,
      List.length_append, hlen_r]
    have hsub : 4 - ((Nat.toDigits 10 (n / 100)).length + 2) =
        2 - (Nat.toDigits 10 (n / 100)).length := by
      omega
    rw [hsub, List.append_assoc]

/-- For every `x.toNat < 10 ^ 4`, `(writeFourDigits10000 x).map UInt8.toChar` equals
`zeroPaddedDigits 4 x.toNat`. -/
theorem chars_writeFourDigits10000 {x : UInt32} (hx : x.toNat < 10 ^ 4) :
    (writeFourDigits10000 x).map UInt8.toChar = zeroPaddedDigits 4 x.toNat := by
  rw [writeFourDigits10000_def]
  dsimp only
  set prodLo := x * UInt32.ofNat pseudoRemRecip
  set hiVal := prodLo >>> 24
  have hhi_val : hiVal.toNat = x.toNat / 100 := uint32_mul_pseudoRemRecip_shift24 hx
  have hhi_lt : hiVal.toNat < 10 ^ 4 := by omega
  have hhi_mod : hiVal.toNat % 100 = x.toNat / 100 := by
    rw [hhi_val]
    exact Nat.mod_eq_of_lt (by omega)
  have hhi_chars := toChar_pseudoRemTwoDigitTable_pseudoRem8 hhi_lt
  have hlo_chars :
      [(pseudoRemTwoDigitTable ⟨(prodLo >>> 16).toUInt8.toNat,
          (prodLo >>> 16).toUInt8.toNat_lt⟩).1.toChar,
        (pseudoRemTwoDigitTable ⟨(prodLo >>> 16).toUInt8.toNat,
          (prodLo >>> 16).toUInt8.toNat_lt⟩).2.toChar] =
        zeroPaddedDigits 2 (x.toNat % 100) := by
    simpa [pseudoRem8_def, prodLo] using toChar_pseudoRemTwoDigitTable_pseudoRem8 hx
  rw [hhi_mod] at hhi_chars
  have hmap :
      ([(pseudoRemTwoDigitTable ⟨(pseudoRem8 hiVal).toNat, (pseudoRem8 hiVal).toNat_lt⟩).1,
        (pseudoRemTwoDigitTable ⟨(pseudoRem8 hiVal).toNat, (pseudoRem8 hiVal).toNat_lt⟩).2,
        (pseudoRemTwoDigitTable ⟨(prodLo >>> 16).toUInt8.toNat,
          (prodLo >>> 16).toUInt8.toNat_lt⟩).1,
        (pseudoRemTwoDigitTable ⟨(prodLo >>> 16).toUInt8.toNat,
          (prodLo >>> 16).toUInt8.toNat_lt⟩).2]).map UInt8.toChar =
        [(pseudoRemTwoDigitTable ⟨(pseudoRem8 hiVal).toNat, (pseudoRem8 hiVal).toNat_lt⟩).1.toChar,
          (pseudoRemTwoDigitTable ⟨(pseudoRem8 hiVal).toNat,
            (pseudoRem8 hiVal).toNat_lt⟩).2.toChar] ++
        [(pseudoRemTwoDigitTable ⟨(prodLo >>> 16).toUInt8.toNat,
            (prodLo >>> 16).toUInt8.toNat_lt⟩).1.toChar,
          (pseudoRemTwoDigitTable ⟨(prodLo >>> 16).toUInt8.toNat,
            (prodLo >>> 16).toUInt8.toNat_lt⟩).2.toChar] := by
    simp
  rw [hmap, hhi_chars, hlo_chars, ← zeroPaddedDigits_four_eq_append hx]

/-- 1–4-digit variable-length scalar emitter (`write_one_two_three_or_four_digits_10000`) with
four specialized arms for `x < 10`, `x < 100`, `x < 1000`, and `1000 ≤ x`. -/
def writeOneToFourDigits10000 (x : UInt32) : List UInt8 :=
  if x < 10 then
    [asciiDigitByte x.toNat]
  else if x < 100 then
    let loPair := pseudoRemTwoDigitTable ⟨(pseudoRem8 x).toNat, (pseudoRem8 x).toNat_lt⟩
    [loPair.1, loPair.2]
  else if x < 1000 then
    let prodLo := x * UInt32.ofNat pseudoRemRecip
    let hiVal := prodLo >>> 24
    let loByte := (prodLo >>> 16).toUInt8
    let loPair := pseudoRemTwoDigitTable ⟨loByte.toNat, loByte.toNat_lt⟩
    [asciiDigitByte hiVal.toNat, loPair.1, loPair.2]
  else
    writeFourDigits10000 x

/-- Definitional expansion of `DecimalFormatting.writeOneToFourDigits10000`. -/
theorem writeOneToFourDigits10000_def (x : UInt32) :
    writeOneToFourDigits10000 x =
      if x < 10 then
        [asciiDigitByte x.toNat]
      else if x < 100 then
        let loPair := pseudoRemTwoDigitTable ⟨(pseudoRem8 x).toNat, (pseudoRem8 x).toNat_lt⟩
        [loPair.1, loPair.2]
      else if x < 1000 then
        let prodLo := x * UInt32.ofNat pseudoRemRecip
        let hiVal := prodLo >>> 24
        let loByte := (prodLo >>> 16).toUInt8
        let loPair := pseudoRemTwoDigitTable ⟨loByte.toNat, loByte.toNat_lt⟩
        [asciiDigitByte hiVal.toNat, loPair.1, loPair.2]
      else
        writeFourDigits10000 x :=
  rfl

private lemma zeroPaddedDigits_eq_toDigits_of_decimalLength {k n : ℕ}
    (hlen : decimalLength n = k) :
    zeroPaddedDigits k n = Nat.toDigits 10 n := by
  rw [zeroPaddedDigits_def, ← decimalLength_eq_length_toDigits, hlen, Nat.sub_self,
    List.replicate_zero, List.nil_append]

/-- For every `x : UInt32` with `x.toNat < 10 ^ 4`, `(writeOneToFourDigits10000 x).map UInt8.toChar`
equals `Nat.toDigits 10 x.toNat`. -/
theorem chars_writeOneToFourDigits10000 {x : UInt32} (hx : x.toNat < 10 ^ 4) :
    (writeOneToFourDigits10000 x).map UInt8.toChar = Nat.toDigits 10 x.toNat := by
  rw [writeOneToFourDigits10000_def]
  by_cases h10 : x < 10
  · have hnat : x.toNat < 10 := by simpa [UInt32.lt_iff_toNat_lt] using h10
    rw [ite_eq_left h10, List.map_singleton, asciiDigitByte_toChar hnat,
      Nat.toDigits_of_lt_base hnat]
  · have h10' : 10 ≤ x.toNat := by
      have hle := UInt32.not_lt.mp h10
      simpa [UInt32.le_iff_toNat_le] using hle
    rw [ite_eq_right h10]
    by_cases h100 : x < 100
    · have hnat : x.toNat < 100 := by simpa [UInt32.lt_iff_toNat_lt] using h100
      have hmod : x.toNat % 100 = x.toNat := Nat.mod_eq_of_lt hnat
      have hlen : decimalLength x.toNat = 2 :=
        (decimalLength_eq_iff (by decide) (by omega)).mpr ⟨by omega, by omega⟩
      rw [ite_eq_left h100]
      dsimp only
      rw [List.map_cons, List.map_singleton, toChar_pseudoRemTwoDigitTable_pseudoRem8 hx,
        hmod, zeroPaddedDigits_eq_toDigits_of_decimalLength hlen]
    · have h100' : 100 ≤ x.toNat := by
        have hle := UInt32.not_lt.mp h100
        simpa [UInt32.le_iff_toNat_le] using hle
      rw [ite_eq_right h100]
      by_cases h1000 : x < 1000
      · have hnat : x.toNat < 1000 := by simpa [UInt32.lt_iff_toNat_lt] using h1000
        have hhi : ((x * UInt32.ofNat pseudoRemRecip) >>> 24).toNat = x.toNat / 100 :=
          uint32_mul_pseudoRemRecip_shift24 hx
        have hq_pos : 0 < x.toNat / 100 := by omega
        have hq_lt : x.toNat / 100 < 10 := by omega
        have hr_lt : x.toNat % 100 < 100 := Nat.mod_lt x.toNat (by decide)
        have hlo_chars :
            [(pseudoRemTwoDigitTable ⟨((x * UInt32.ofNat pseudoRemRecip) >>> 16).toUInt8.toNat,
                ((x * UInt32.ofNat pseudoRemRecip) >>> 16).toUInt8.toNat_lt⟩).1.toChar,
              (pseudoRemTwoDigitTable ⟨((x * UInt32.ofNat pseudoRemRecip) >>> 16).toUInt8.toNat,
                ((x * UInt32.ofNat pseudoRemRecip) >>> 16).toUInt8.toNat_lt⟩).2.toChar] =
              zeroPaddedDigits 2 (x.toNat % 100) := by
          simpa [pseudoRem8_def] using toChar_pseudoRemTwoDigitTable_pseudoRem8 hx
        rw [ite_eq_left h1000]
        dsimp only
        rw [List.map_cons, List.map_cons, List.map_singleton, hhi, asciiDigitByte_toChar hq_lt]
        have hcons :
            Nat.digitChar (x.toNat / 100) ::
                [(pseudoRemTwoDigitTable ⟨((x * UInt32.ofNat pseudoRemRecip) >>> 16).toUInt8.toNat,
                    ((x * UInt32.ofNat pseudoRemRecip) >>> 16).toUInt8.toNat_lt⟩).1.toChar,
                  (pseudoRemTwoDigitTable ⟨((x * UInt32.ofNat pseudoRemRecip) >>> 16).toUInt8.toNat,
                    ((x * UInt32.ofNat pseudoRemRecip) >>> 16).toUInt8.toNat_lt⟩).2.toChar] =
              [Nat.digitChar (x.toNat / 100)] ++ zeroPaddedDigits 2 (x.toNat % 100) := by
          rw [hlo_chars]
          rfl
        rw [hcons, ← Nat.toDigits_of_lt_base hq_lt]
        simpa [Nat.div_add_mod'] using
          (toDigits_ten_mul_pow_add (k := 2) (by decide) hq_pos hr_lt).symm
      · have h1000' : 1000 ≤ x.toNat := by
          have hle := UInt32.not_lt.mp h1000
          simpa [UInt32.le_iff_toNat_le] using hle
        have hlen : decimalLength x.toNat = 4 :=
          (decimalLength_eq_iff (by decide) (by omega)).mpr ⟨by omega, by omega⟩
        rw [ite_eq_right h1000, chars_writeFourDigits10000 hx,
          zeroPaddedDigits_eq_toDigits_of_decimalLength hlen]

/-- For every `x : UInt32` with `x.toNat < 10 ^ 4`, `(writeOneToFourDigits10000 x).length` equals
`decimalLength x.toNat`. -/
theorem length_writeOneToFourDigits10000 {x : UInt32} (hx : x.toNat < 10 ^ 4) :
    (writeOneToFourDigits10000 x).length = decimalLength x.toNat := by
  have hlen := congrArg List.length (chars_writeOneToFourDigits10000 hx)
  rw [List.length_map, ← decimalLength_eq_length_toDigits] at hlen
  exact hlen

/-- Homogeneous 17–20 digit prefix correctness (`avx512_to_chars_homogeneous_17_20`): for every
`v : UInt64` with `10 ^ 16 ≤ v.toNat`, formatting `v.toNat / 10 ^ 16` via
`writeOneToFourDigits10000` and appending the 16 zero-padded low digits recovers
`Nat.toDigits 10 v.toNat`. -/
theorem chars_writeOneToFourDigits10000_div_pow_sixteen {v : UInt64} (hlo : 10 ^ 16 ≤ v.toNat) :
    (writeOneToFourDigits10000 (UInt32.ofNat (v.toNat / 10 ^ 16))).map UInt8.toChar ++
        zeroPaddedDigits 16 (v.toNat % 10 ^ 16) =
      Nat.toDigits 10 v.toNat := by
  obtain ⟨hq_pos, hq_lt, _, _, _, hr_lt⟩ :=
    div_pow_sixteen_bounds_of_lt_two_pow_64 hlo v.toNat_lt
  have hq32 : v.toNat / 10 ^ 16 < UInt32.size := lt_trans hq_lt (by decide)
  have htoNat : (UInt32.ofNat (v.toNat / 10 ^ 16)).toNat = v.toNat / 10 ^ 16 :=
    UInt32.toNat_ofNat_of_lt' hq32
  have hq_ui : (UInt32.ofNat (v.toNat / 10 ^ 16)).toNat < 10 ^ 4 := by
    rw [htoNat]
    exact hq_lt
  rw [chars_writeOneToFourDigits10000 hq_ui, htoNat]
  simpa [Nat.div_add_mod'] using
    (toDigits_ten_mul_pow_add (k := 16) (by decide) hq_pos hr_lt).symm

end DecimalFormatting

end Papers.arxiv_2604_26019
