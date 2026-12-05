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

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Nat.Digits.Lemmas
public import Mathlib.Data.UInt

/-!
# Decimal Digit Length, ASCII Positional Representation, and Branchless `clz` Counting

Formalization of the decimal representation, digit-length formulas, chunk-splitting length
invariants, and branchless `std::countl_zero`-based `fast_digit_count` routine from
Jaël Champagne Gareau and Daniel Lemire, *Converting an Integer to a Decimal String in Under
Two Nanoseconds* (`main.tex`).

## Main declarations

- **Decimal digit length & $\lfloor \log_{10} n \rfloor + 1$** (`Section 2`):
  - `DecimalFormatting.decimalLength`, `DecimalFormatting.decimalLength_def`,
    `DecimalFormatting.decimalLength_of_pos`, `DecimalFormatting.decimalLength_le_iff`,
    `DecimalFormatting.lt_decimalLength_iff`, `DecimalFormatting.decimalLength_eq_iff`,
    `DecimalFormatting.decimalLength_eq_length_digits`,
    `DecimalFormatting.decimalLength_eq_length_toDigits`,
    `DecimalFormatting.decimalLength_eq_length_repr`,
    `DecimalFormatting.decimalLength_eq_natFloor_logb`,
    `DecimalFormatting.intCast_decimalLength_eq_floor_logb`,
    `DecimalFormatting.decimalLength_lt_pow64_le`,
    `DecimalFormatting.decimalLength_uint64_le`,
    `DecimalFormatting.decimalLength_two_pow_64_sub_one`.
- **ASCII digit encoding & big-endian positional representation** (`Section 2`):
  - `DecimalFormatting.asciiDigitByte`, `DecimalFormatting.asciiDigitByte_def`,
    `DecimalFormatting.toNat_asciiDigitByte`, `DecimalFormatting.asciiDigitByte_toChar`,
    `DecimalFormatting.asciiDigitByte_eq_zero_add`,
    `DecimalFormatting.toChar_zero_add_of_lt_ten`,
    `DecimalFormatting.isASCIIDigit_asciiDigitByte`,
    `DecimalFormatting.mem_toDigits_ten_ascii_bounds`,
    `DecimalFormatting.ofDigitChars_ten_eq_sum`,
    `DecimalFormatting.sum_toDigits_ten_positional`,
    `DecimalFormatting.eq_toDigits_ten_of_positional`,
    `DecimalFormatting.length_eq_decimalLength_of_positional`.
- **Base-$10^k$ chunking & zero-padded sub-blocks** (`Sections 5.1, 5.3, 5.4`):
  - `DecimalFormatting.zeroPaddedDigits`, `DecimalFormatting.zeroPaddedDigits_def`,
    `DecimalFormatting.length_zeroPaddedDigits`,
    `DecimalFormatting.isDigit_of_mem_zeroPaddedDigits`,
    `DecimalFormatting.ofDigitChars_ten_zeroPaddedDigits`,
    `DecimalFormatting.toDigits_ten_mul_pow_add`,
    `DecimalFormatting.decimalLength_div_pow_ten_add`,
    `DecimalFormatting.div_pow_four_bounds_of_lt_two_pow_64`,
    `DecimalFormatting.div_pow_sixteen_bounds_of_lt_two_pow_64`,
    `DecimalFormatting.div_pow_eight_bounds_of_lt_pow_sixteen`.
- **Dyadic interval dichotomy & branchless `clz` digit counting** (`Section 5.3`):
  - `DecimalFormatting.dyadicLowerDigits`, `DecimalFormatting.dyadicLowerDigits_def`,
    `DecimalFormatting.dyadicUpperPredDigits`, `DecimalFormatting.dyadicUpperPredDigits_def`,
    `DecimalFormatting.decimalLength_eq_add_ite_of_mem_dyadic`,
    `DecimalFormatting.decimalLength_eq_dyadicLowerDigits_add_ite`,
    `DecimalFormatting.decimalLength_eq_dyadicUpperPredDigits_add_ite`,
    `DecimalFormatting.decimalLength_dyadic_dichotomy`,
    `DecimalFormatting.dyadicUpperPredDigits_bounds`.
  - `DecimalFormatting.countlZero`, `DecimalFormatting.countlZero_def`,
    `DecimalFormatting.countlZero_le`, `DecimalFormatting.countlZero_eq_64_iff`,
    `DecimalFormatting.countlZero_lt_of_ne_zero`,
    `DecimalFormatting.two_pow_sub_countlZero_le`,
    `DecimalFormatting.toNat_lt_two_pow_sub_countlZero`,
    `DecimalFormatting.countlZero_eq_sub_log_two`.
  - `DecimalFormatting.clzDigitsTable`, `DecimalFormatting.clzLowTable`,
    `DecimalFormatting.fastDigitCount`, `DecimalFormatting.fastDigitCount_eq_decimalLength`,
    `DecimalFormatting.fastDigitCount_eq_length_repr`,
    `DecimalFormatting.clzUpperPredTable`, `DecimalFormatting.clzUpperPredLowTable`,
    `DecimalFormatting.fastDigitCountUpperPred`,
    `DecimalFormatting.fastDigitCountUpperPred_eq_decimalLength`,
    `DecimalFormatting.clzMulShiftDigits`, `DecimalFormatting.fastDigitCountMulShift`,
    `DecimalFormatting.clzMulShiftDigits_eq_dyadicUpperPredDigits`,
    `DecimalFormatting.fastDigitCountMulShift_eq_length_digits`,
    `DecimalFormatting.fastDigitCountMulShift_eq_decimalLength`.

## Source correspondence

- `main.tex`:
  - Section 2 (lines 209–224): ASCII code points `48`–`57`, big-endian positional sum
    $n = \sum_{i=0}^{k-1} (c_i - \mathrm{`0'}) \cdot 10^{k-1-i}$, and decimal length
    $\lfloor \log_{10} n \rfloor + 1$ on $[1, 2^{64} - 1]$.
  - Section 5.1 (lines 675–680), Section 5.3 (lines 903–917), Section 5.4 (lines 1011–1038):
    $10^8$, $10^4$, and $10^{16}$ chunk-splitting bounds and digit-length decomposition.
  - Section 5.3 (lines 927–937): `std::countl_zero`-based `fast_digit_count` using two
    size-65 lookup tables and a single comparison `x > low`, together with the equivalent
    `((64 - clz) * 1233) >>> 12` formulation.

## Formalization notes

- Note on `main.tex`, lines 931–934: the threshold `low`
  for incrementing candidate `d` is $10^d - 1$, which has $d$ digits (one fewer than the
  incremented length $d + 1$). Both the lower-candidate table (`clzDigitsTable`, `clzLowTable`)
  and the upper-predecessor table (`clzUpperPredTable`, `clzUpperPredLowTable`, whose threshold
  for $z < 64$ has one fewer digit than the dyadic maximum length) are formalized and proved
  exact for all `x : UInt64`.
-/

@[expose] public section

namespace Papers.arxiv_2604_26019

namespace DecimalFormatting

open _root_.Nat

/-! ### Decimal Digit Length and Logarithmic Characterizations -/

/-- The number of decimal digits required to write a natural number `n`, defined as `1` for
`n = 0` and `Nat.log 10 n + 1` for `n > 0`. -/
def decimalLength (n : ℕ) : ℕ :=
  if n = 0 then 1 else Nat.log 10 n + 1

/-- Definitional expansion of `DecimalFormatting.decimalLength`. -/
theorem decimalLength_def (n : ℕ) :
    decimalLength n = if n = 0 then 1 else Nat.log 10 n + 1 :=
  rfl

@[simp, grind =]
theorem decimalLength_zero : decimalLength 0 = 1 := by
  simp [decimalLength_def]

/-- For every positive natural number `n`, `decimalLength n = Nat.log 10 n + 1`. -/
theorem decimalLength_of_pos {n : ℕ} (hn : 0 < n) :
    decimalLength n = Nat.log 10 n + 1 := by
  simp [decimalLength_def, Nat.ne_of_gt hn]

/-- `decimalLength n` is always at least `1`. -/
theorem decimalLength_pos (n : ℕ) : 0 < decimalLength n := by
  rcases eq_or_lt_of_le (Nat.zero_le n) with rfl | hn
  · simp
  · rw [decimalLength_of_pos hn]
    exact Nat.succ_pos _

/-- For every positive `k`, `decimalLength n ≤ k` if and only if `n < 10 ^ k`. -/
theorem decimalLength_le_iff {n k : ℕ} (hk : 0 < k) :
    decimalLength n ≤ k ↔ n < 10 ^ k := by
  rcases eq_or_lt_of_le (Nat.zero_le n) with rfl | hn
  · simp only [decimalLength_zero]
    exact ⟨fun _ ↦ Nat.pow_pos (by decide), fun _ ↦ hk⟩
  · rw [decimalLength_of_pos hn, Nat.add_one_le_iff,
      Nat.log_lt_iff_lt_pow (by decide) (Nat.ne_of_gt hn)]

/-- For every positive `k`, `k < decimalLength n` if and only if `10 ^ k ≤ n`. -/
theorem lt_decimalLength_iff {n k : ℕ} (hk : 0 < k) :
    k < decimalLength n ↔ 10 ^ k ≤ n := by
  rw [← Nat.not_le, decimalLength_le_iff hk, Nat.not_lt]

/-- For every positive natural number `n`, `10 ^ (decimalLength n - 1) ≤ n`. -/
theorem pow_sub_one_le_of_pos {n : ℕ} (hn : 0 < n) :
    10 ^ (decimalLength n - 1) ≤ n := by
  rw [decimalLength_of_pos hn, Nat.add_sub_cancel]
  exact Nat.pow_log_le_self 10 (Nat.ne_of_gt hn)

/-- Every natural number `n` satisfies `n < 10 ^ decimalLength n`. -/
theorem lt_pow_decimalLength (n : ℕ) : n < 10 ^ decimalLength n := by
  rcases eq_or_lt_of_le (Nat.zero_le n) with rfl | hn
  · simp
  · rw [decimalLength_of_pos hn]
    exact Nat.lt_pow_succ_log_self (by decide : 1 < 10) n

/-- Exact characterization of `decimalLength n = k` for positive `n` and `k`. -/
theorem decimalLength_eq_iff {n k : ℕ} (hk : 0 < k) (hn : 0 < n) :
    decimalLength n = k ↔ 10 ^ (k - 1) ≤ n ∧ n < 10 ^ k := by
  rw [decimalLength_of_pos hn]
  have hk' : (k - 1) + 1 = k := Nat.sub_add_cancel hk
  constructor
  · intro h
    have hlog : Nat.log 10 n = k - 1 := by omega
    rw [← hlog]
    refine ⟨Nat.pow_log_le_self 10 (Nat.ne_of_gt hn), ?_⟩
    have hlt := Nat.lt_pow_succ_log_self (by decide : 1 < 10) n
    simpa [hlog, Nat.succ_eq_add_one, hk'] using hlt
  · rintro ⟨hlo, hhi⟩
    have hlog : Nat.log 10 n = k - 1 :=
      Nat.log_eq_of_pow_le_of_lt_pow hlo (by rwa [hk'])
    omega

/-- `decimalLength n = 1` if and only if `n < 10`. -/
@[simp]
theorem decimalLength_eq_one_iff {n : ℕ} : decimalLength n = 1 ↔ n < 10 := by
  have hle := decimalLength_le_iff (n := n) (k := 1) (by decide)
  have hpos := decimalLength_pos n
  simp only [Nat.pow_one] at hle
  omega

/-- `decimalLength` is monotone on `ℕ`. -/
theorem decimalLength_mono {m n : ℕ} (h : m ≤ n) :
    decimalLength m ≤ decimalLength n := by
  rcases eq_or_lt_of_le (Nat.zero_le m) with rfl | hm
  · simp only [decimalLength_zero]
    exact decimalLength_pos n
  · have hn : 0 < n := lt_of_lt_of_le hm h
    rw [decimalLength_of_pos hm, decimalLength_of_pos hn]
    exact Nat.add_le_add_right (Nat.log_mono_right h) 1

/-- For positive `n`, `decimalLength n` equals the length of `Nat.digits 10 n`. -/
theorem decimalLength_eq_length_digits {n : ℕ} (hn : 0 < n) :
    decimalLength n = (Nat.digits 10 n).length := by
  rw [decimalLength_of_pos hn, Nat.length_digits 10 n (by decide) (Nat.ne_of_gt hn)]

/-- For every `n : ℕ`, `decimalLength n` equals `(Nat.toDigits 10 n).length`. -/
theorem decimalLength_eq_length_toDigits (n : ℕ) :
    decimalLength n = (Nat.toDigits 10 n).length := by
  apply Nat.le_antisymm
  · rw [decimalLength_le_iff Nat.length_toDigits_pos]
    exact (Nat.length_toDigits_le_iff (by decide) Nat.length_toDigits_pos).mp le_rfl
  · rw [Nat.length_toDigits_le_iff (by decide) (decimalLength_pos n)]
    exact lt_pow_decimalLength n

/-- For every `n : ℕ`, `decimalLength n` equals `n.repr.length`. -/
theorem decimalLength_eq_length_repr (n : ℕ) :
    decimalLength n = n.repr.length := by
  apply Nat.le_antisymm
  · rw [decimalLength_le_iff Nat.length_repr_pos]
    exact (Nat.length_repr_le_iff Nat.length_repr_pos).mp le_rfl
  · rw [Nat.length_repr_le_iff (decimalLength_pos n)]
    exact lt_pow_decimalLength n

/-- For positive `n`, `decimalLength n` equals `⌊Real.logb 10 n⌋₊ + 1`. -/
theorem decimalLength_eq_natFloor_logb {n : ℕ} (hn : 0 < n) :
    decimalLength n = ⌊Real.logb 10 n⌋₊ + 1 := by
  have hfl : ⌊Real.logb 10 (n : ℝ)⌋₊ = Nat.log 10 n := by
    simpa using Real.natFloor_logb_natCast 10 n
  rw [decimalLength_of_pos hn, hfl]

/-- For positive `n`, `(decimalLength n : ℤ)` equals `⌊Real.logb 10 n⌋ + 1`. -/
theorem intCast_decimalLength_eq_floor_logb {n : ℕ} (hn : 0 < n) :
    (decimalLength n : ℤ) = ⌊Real.logb 10 (n : ℝ)⌋ + 1 := by
  have hlog : 0 ≤ Real.logb 10 (n : ℝ) :=
    Real.logb_nonneg (by norm_num) (Nat.one_le_cast.mpr hn)
  rw [decimalLength_eq_natFloor_logb hn, Nat.cast_add, Nat.cast_one,
    Int.natCast_floor_eq_floor hlog]

/-- Every natural number strictly below `2 ^ 64` has at most `20` decimal digits. -/
theorem decimalLength_lt_pow64_le {n : ℕ} (hn : n < 2 ^ 64) :
    decimalLength n ≤ 20 := by
  rw [decimalLength_le_iff (by decide)]
  exact lt_of_lt_of_le hn (by norm_num)

/-- Every 64-bit unsigned integer has at most `20` decimal digits. -/
theorem decimalLength_uint64_le (x : UInt64) :
    decimalLength x.toNat ≤ 20 :=
  decimalLength_lt_pow64_le x.toNat_lt

/-- The maximum 64-bit unsigned integer `2 ^ 64 - 1` has exactly `20` decimal digits. -/
theorem decimalLength_two_pow_64_sub_one :
    decimalLength (2 ^ 64 - 1) = 20 := by
  rw [decimalLength_eq_iff (by decide) (by norm_num)]
  norm_num

/-! ### ASCII Digit Encoding and Big-Endian Positional Representation -/

/-- Encodes a decimal digit `d` as an ASCII byte `'0' + d` (code point `48 + d`). -/
def asciiDigitByte (d : ℕ) : UInt8 :=
  UInt8.ofNat (48 + d)

/-- Definitional expansion of `DecimalFormatting.asciiDigitByte`. -/
theorem asciiDigitByte_def (d : ℕ) :
    asciiDigitByte d = UInt8.ofNat (48 + d) :=
  rfl

/-- For `d < 10`, the integer value of `asciiDigitByte d` is `48 + d`. -/
@[simp]
theorem toNat_asciiDigitByte {d : ℕ} (hd : d < 10) :
    (asciiDigitByte d).toNat = 48 + d := by
  have hlt : 48 + d < UInt8.size := by
    change 48 + d < 2 ^ 8
    omega
  rw [asciiDigitByte_def, UInt8.toNat_ofNat_of_lt' hlt]

/-- For `d < 10`, converting `asciiDigitByte d` to `Char` yields `Nat.digitChar d`. -/
@[simp]
theorem asciiDigitByte_toChar {d : ℕ} (hd : d < 10) :
    (asciiDigitByte d).toChar = Nat.digitChar d := by
  apply Char.ext
  apply UInt32.toNat.inj
  have h1 : (asciiDigitByte d).toChar.val.toNat = (asciiDigitByte d).toNat := rfl
  have h2 : (Nat.digitChar d).val.toNat = (Nat.digitChar d).toNat := rfl
  rw [h1, h2, toNat_asciiDigitByte hd, Nat.toNat_digitChar_of_lt_ten hd]

/-- For `d < 10`, `asciiDigitByte d` is an ASCII digit byte (`'0'` through `'9'`). -/
@[simp]
theorem isASCIIDigit_asciiDigitByte {d : ℕ} (hd : d < 10) :
    (asciiDigitByte d).isASCIIDigit = true := by
  simp [UInt8.isASCIIDigit, UInt8.le_iff_toNat_le, toNat_asciiDigitByte hd]
  omega

/-- Byte-addition form `'0' + d` matching C/SIMD ASCII encoding. -/
theorem asciiDigitByte_eq_zero_add (d : ℕ) :
    asciiDigitByte d = UInt8.ofNat ('0'.toNat) + UInt8.ofNat d := by
  rw [asciiDigitByte_def]
  apply UInt8.toNat_inj.mp
  have h0 : ('0' : Char).toNat = 48 := rfl
  simp [h0, UInt8.toNat_add]

/-- Adding byte `'0'` to `d < 10` and converting to `Char` produces `Nat.digitChar d`. -/
theorem toChar_zero_add_of_lt_ten {d : ℕ} (hd : d < 10) :
    (UInt8.ofNat ('0'.toNat) + UInt8.ofNat d).toChar = Nat.digitChar d := by
  rw [← asciiDigitByte_eq_zero_add, asciiDigitByte_toChar hd]

/-- Every character in `Nat.toDigits 10 n` has ASCII code point in `[48, 57]`. -/
theorem mem_toDigits_ten_ascii_bounds {n : ℕ} {c : Char}
    (hc : c ∈ Nat.toDigits 10 n) :
    48 ≤ c.toNat ∧ c.toNat ≤ 57 := by
  have hd : c.isDigit = true := Nat.isDigit_of_mem_toDigits (by decide) (by decide) hc
  simp only [Char.isDigit, Bool.and_eq_true, decide_eq_true_eq, ge_iff_le] at hd
  exact hd

/-- Big-endian positional evaluation `Nat.ofDigitChars 10 l 0` equals the explicit weighted sum
`∑ i : Fin l.length, (l[i].toNat - '0'.toNat) * 10 ^ (l.length - 1 - i)`. -/
theorem ofDigitChars_ten_eq_sum (l : List Char) :
    Nat.ofDigitChars 10 l 0 =
      ∑ i : Fin l.length, (l[i].toNat - '0'.toNat) * 10 ^ (l.length - 1 - i) := by
  induction l with
  | nil => simp
  | cons c cs ih =>
    rw [Nat.ofDigitChars_cons, Nat.mul_zero, Nat.zero_add,
      Nat.ofDigitChars_eq_ofDigitChars_zero, ih]
    conv_rhs =>
      simp only [List.length_cons]
      rw [Fin.sum_univ_succ]
    simp only [Nat.add_sub_cancel, Fin.val_zero, Nat.sub_zero, Fin.val_succ,
      Fin.getElem_fin, List.getElem_cons_zero, List.getElem_cons_succ]
    have hpow : ∀ i : Fin cs.length,
        cs.length - (i.val + 1) = cs.length - 1 - i.val := by
      intro i
      omega
    simp_rw [hpow]
    rw [Nat.mul_comm (10 ^ cs.length)]

/-- The decimal character list `Nat.toDigits 10 n` reconstructs `n` under the big-endian
positional sum `∑ i, (cᵢ - '0') · 10^(k - 1 - i)`. -/
theorem sum_toDigits_ten_positional (n : ℕ) :
    ∑ i : Fin (Nat.toDigits 10 n).length,
        ((Nat.toDigits 10 n)[i].toNat - '0'.toNat) *
          10 ^ ((Nat.toDigits 10 n).length - 1 - i) = n := by
  rw [← ofDigitChars_ten_eq_sum]
  exact Nat.ofDigitChars_ten_toDigits

private theorem isDigit_iff_ascii_bounds (c : Char) :
    c.isDigit = true ↔ 48 ≤ c.toNat ∧ c.toNat ≤ 57 := by
  simp only [Char.isDigit, Bool.and_eq_true, decide_eq_true_eq, ge_iff_le, UInt32.le_iff_toNat_le]
  rfl

private theorem digitChar_toNat_sub_zero_of_isDigit {c : Char} (hc : c.isDigit = true) :
    (c.toNat - '0'.toNat).digitChar = c := by
  obtain ⟨hlo, hhi⟩ := (isDigit_iff_ascii_bounds c).mp hc
  have hlt : c.toNat - '0'.toNat < 10 := by
    change c.toNat - 48 < 10
    omega
  apply Char.ext
  apply UInt32.toNat.inj
  have hc1 : (c.toNat - '0'.toNat).digitChar.val.toNat =
      (c.toNat - '0'.toNat).digitChar.toNat := rfl
  have hc2 : c.val.toNat = c.toNat := rfl
  rw [hc1, hc2, Nat.toNat_digitChar_of_lt_ten hlt]
  change 48 + (c.toNat - 48) = c.toNat
  omega

private theorem toDigits_ten_eq_map_digitChar_reverse {n : ℕ} (hn : 0 < n) :
    Nat.toDigits 10 n = (Nat.digits 10 n).reverse.map Nat.digitChar := by
  induction n using Nat.strong_induction_on with
  | ind m ih =>
    by_cases hm : m < 10
    · rw [Nat.toDigits_of_lt_base hm, Nat.digits_of_lt 10 m (Nat.ne_of_gt hn) hm]
      simp
    · have h10 : 10 ≤ m := Nat.le_of_not_lt hm
      have hdiv_pos : 0 < m / 10 := Nat.div_pos h10 (by decide)
      have hdiv_lt : m / 10 < m := Nat.div_lt_self hn (by decide)
      rw [Nat.toDigits_of_base_le (by decide) h10, Nat.digits_def' (by decide) hn,
        List.reverse_cons, List.map_append, List.map_singleton, ih (m / 10) hdiv_lt hdiv_pos]

private theorem ofDigits_ten_reverse_map_eq_ofDigitChars (l : List Char) :
    Nat.ofDigits 10 (l.reverse.map (fun c ↦ c.toNat - '0'.toNat)) =
      Nat.ofDigitChars 10 l 0 := by
  induction l with
  | nil => simp
  | cons c cs ih =>
    simp only [List.reverse_cons, List.map_append, List.map_singleton, Nat.ofDigits_append,
      List.length_map, List.length_reverse, Nat.ofDigits_singleton, Nat.ofDigitChars_cons,
      Nat.mul_zero, Nat.zero_add, ih]
    conv_rhs => rw [Nat.ofDigitChars_eq_ofDigitChars_zero]
    ring

/-- Uniqueness of canonical big-endian ASCII decimal representations: any nonempty list of digit
characters with no leading `'0'` (unless of length `1`) whose positional sum is `n` equals
`Nat.toDigits 10 n`. -/
theorem eq_toDigits_ten_of_positional {l : List Char} (hl : l ≠ [])
    (hdig : ∀ c ∈ l, c.isDigit = true) (hlead : l.length = 1 ∨ l.head hl ≠ '0')
    {n : ℕ}
    (hsum : ∑ i : Fin l.length, (l[i].toNat - '0'.toNat) * 10 ^ (l.length - 1 - i) = n) :
    l = Nat.toDigits 10 n := by
  rw [← ofDigitChars_ten_eq_sum] at hsum
  rcases hlead with hlen1 | hhead
  · rw [List.length_eq_one_iff] at hlen1
    obtain ⟨c, rfl⟩ := hlen1
    have hc : c.isDigit = true := hdig c List.mem_cons_self
    obtain ⟨hlo, hhi⟩ := (isDigit_iff_ascii_bounds c).mp hc
    have hval : c.toNat - '0'.toNat = n := by
      simpa [Nat.ofDigitChars_cons] using hsum
    have hn10 : n < 10 := by
      change c.toNat - 48 = n at hval
      omega
    rw [Nat.toDigits_of_lt_base hn10, ← hval, digitChar_toNat_sub_zero_of_isDigit hc]
  · let D : List ℕ := l.reverse.map (fun c ↦ c.toNat - '0'.toNat)
    have hD_ne : D ≠ [] := by
      simp [D, hl]
    have hD_lt : ∀ d ∈ D, d < 10 := by
      intro d hd
      simp only [D, List.mem_map, List.mem_reverse] at hd
      obtain ⟨c, hcl, rfl⟩ := hd
      obtain ⟨hlo, hhi⟩ := (isDigit_iff_ascii_bounds c).mp (hdig c hcl)
      change c.toNat - 48 < 10
      omega
    have hD_last : D.getLast hD_ne ≠ 0 := by
      intro hzero
      have hhead_mem : l.head hl ∈ l := List.head_mem hl
      have hhead_dig := hdig _ hhead_mem
      obtain ⟨hlo, hhi⟩ := (isDigit_iff_ascii_bounds _).mp hhead_dig
      have hlast_eq : D.getLast hD_ne = (l.head hl).toNat - '0'.toNat := by
        simp only [D]
        rw [List.getLast_map, List.getLast_reverse]
      rw [hlast_eq] at hzero
      have h0 : ('0' : Char).toNat = 48 := rfl
      have hsub0 : (l.head hl).toNat - 48 = 0 := by simpa [h0] using hzero
      have hhead_toNat : (l.head hl).toNat = '0'.toNat := by
        rw [h0]
        omega
      exact hhead (Char.ext (UInt32.toNat.inj hhead_toNat))
    have hD_of : Nat.ofDigits 10 D = n := by
      rw [← hsum]
      exact ofDigits_ten_reverse_map_eq_ofDigitChars l
    have hn_pos : 0 < n := by
      by_contra hn0
      have hn_eq : n = 0 := by omega
      subst hn_eq
      exact hD_last (Nat.digits_zero_of_eq_zero (by decide) hD_of _ (List.getLast_mem hD_ne))
    have hdig_eq : Nat.digits 10 n = D := by
      rw [← hD_of]
      exact Nat.digits_ofDigits 10 (by decide) D hD_lt (fun _ ↦ hD_last)
    rw [toDigits_ten_eq_map_digitChar_reverse hn_pos, hdig_eq]
    simp only [D, ← List.map_reverse, List.reverse_reverse, List.map_map]
    symm
    simpa [Function.comp_def] using
      List.map_congr_left fun c hc ↦ digitChar_toNat_sub_zero_of_isDigit (hdig c hc)

/-- Any canonical big-endian ASCII decimal representation of `n` has length `decimalLength n`. -/
theorem length_eq_decimalLength_of_positional {l : List Char} (hl : l ≠ [])
    (hdig : ∀ c ∈ l, c.isDigit = true) (hlead : l.length = 1 ∨ l.head hl ≠ '0')
    {n : ℕ}
    (hsum : ∑ i : Fin l.length, (l[i].toNat - '0'.toNat) * 10 ^ (l.length - 1 - i) = n) :
    l.length = decimalLength n := by
  rw [eq_toDigits_ten_of_positional hl hdig hlead hsum, decimalLength_eq_length_toDigits]

/-! ### Base-$10^k$ Chunking and Zero-Padded Sub-Blocks -/

/-- Big-endian `k`-digit decimal character list for `r` left-padded with `'0'`. -/
def zeroPaddedDigits (k r : ℕ) : List Char :=
  List.replicate (k - (Nat.toDigits 10 r).length) '0' ++ Nat.toDigits 10 r

/-- Definitional expansion of `DecimalFormatting.zeroPaddedDigits`. -/
theorem zeroPaddedDigits_def (k r : ℕ) :
    zeroPaddedDigits k r =
      List.replicate (k - (Nat.toDigits 10 r).length) '0' ++ Nat.toDigits 10 r :=
  rfl

/-- For `k > 0` and `r < 10 ^ k`, `zeroPaddedDigits k r` has exact length `k`. -/
@[simp]
theorem length_zeroPaddedDigits {k r : ℕ} (hk : 0 < k) (hr : r < 10 ^ k) :
    (zeroPaddedDigits k r).length = k := by
  rw [zeroPaddedDigits_def, List.length_append, List.length_replicate]
  have hle : (Nat.toDigits 10 r).length ≤ k :=
    (Nat.length_toDigits_le_iff (by decide) hk).mpr hr
  omega

/-- Every character in `zeroPaddedDigits k r` is an ASCII decimal digit. -/
theorem isDigit_of_mem_zeroPaddedDigits {k r : ℕ} {c : Char}
    (hc : c ∈ zeroPaddedDigits k r) :
    c.isDigit = true := by
  rw [zeroPaddedDigits_def, List.mem_append, List.mem_replicate] at hc
  rcases hc with ⟨_, rfl⟩ | hc
  · decide
  · exact Nat.isDigit_of_mem_toDigits (by decide) (by decide) hc

/-- Positional evaluation of `zeroPaddedDigits k r` equals `r`. -/
@[simp]
theorem ofDigitChars_ten_zeroPaddedDigits (k r : ℕ) :
    Nat.ofDigitChars 10 (zeroPaddedDigits k r) 0 = r := by
  rw [zeroPaddedDigits_def, Nat.ofDigitChars_append, Nat.ofDigitChars_replicate_zero,
    Nat.mul_zero, Nat.ofDigitChars_ten_toDigits]

/-- Splitting a positive decimal integer into a high quotient `q > 0` and a low `k`-digit block
`r < 10 ^ k` (for `k > 0`) concatenates `Nat.toDigits 10 q` with `zeroPaddedDigits k r`. -/
theorem toDigits_ten_mul_pow_add {k q r : ℕ} (hk : 0 < k) (hq : 0 < q) (hr : r < 10 ^ k) :
    Nat.toDigits 10 (q * 10 ^ k + r) = Nat.toDigits 10 q ++ zeroPaddedDigits k r := by
  have hl_ne : Nat.toDigits 10 q ++ zeroPaddedDigits k r ≠ [] := by
    simp [Nat.toDigits_ne_nil]
  have hdig : ∀ c ∈ Nat.toDigits 10 q ++ zeroPaddedDigits k r, c.isDigit = true := by
    intro c hc
    rw [List.mem_append] at hc
    rcases hc with hc | hc
    · exact Nat.isDigit_of_mem_toDigits (by decide) (by decide) hc
    · exact isDigit_of_mem_zeroPaddedDigits hc
  have hlead :
      (Nat.toDigits 10 q ++ zeroPaddedDigits k r).length = 1 ∨
        (Nat.toDigits 10 q ++ zeroPaddedDigits k r).head hl_ne ≠ '0' := by
    right
    rw [List.head_append_of_ne_nil Nat.toDigits_ne_nil]
    have hq_digits : Nat.toDigits 10 q = (Nat.digits 10 q).reverse.map Nat.digitChar :=
      toDigits_ten_eq_map_digitChar_reverse hq
    have hdig_ne : Nat.digits 10 q ≠ [] :=
      Nat.digits_ne_nil_iff_ne_zero.mpr (Nat.ne_of_gt hq)
    have hlast_ne : (Nat.digits 10 q).getLast hdig_ne ≠ 0 :=
      Nat.getLast_digit_ne_zero 10 (Nat.ne_of_gt hq)
    intro hhead0
    have hhead_some :
        (Nat.toDigits 10 q).head? = some ((Nat.toDigits 10 q).head Nat.toDigits_ne_nil) :=
      List.head?_eq_some_head Nat.toDigits_ne_nil
    conv_lhs at hhead_some => rw [hq_digits]
    rw [List.head?_map, List.head?_reverse, List.getLast?_eq_some_getLast hdig_ne] at hhead_some
    have hd0 : Nat.digitChar ((Nat.digits 10 q).getLast hdig_ne) = '0' := by
      simpa [hhead0] using Option.some.inj hhead_some
    exact hlast_ne (Nat.digitChar_eq_zero.mp hd0)
  have hsum :
      ∑ i : Fin (Nat.toDigits 10 q ++ zeroPaddedDigits k r).length,
          ((Nat.toDigits 10 q ++ zeroPaddedDigits k r)[i].toNat - '0'.toNat) *
            10 ^ ((Nat.toDigits 10 q ++ zeroPaddedDigits k r).length - 1 - i) =
        q * 10 ^ k + r := by
    rw [← ofDigitChars_ten_eq_sum, Nat.ofDigitChars_append, Nat.ofDigitChars_ten_toDigits,
      zeroPaddedDigits_def, Nat.ofDigitChars_append, Nat.ofDigitChars_replicate_zero,
      Nat.ofDigitChars_eq_ofDigitChars_zero, Nat.ofDigitChars_ten_toDigits]
    have hlen : (Nat.toDigits 10 r).length + (k - (Nat.toDigits 10 r).length) = k := by
      have hle := (Nat.length_toDigits_le_iff (by decide) hk).mpr hr
      omega
    calc
      10 ^ (Nat.toDigits 10 r).length * (10 ^ (k - (Nat.toDigits 10 r).length) * q) + r
        = 10 ^ ((Nat.toDigits 10 r).length + (k - (Nat.toDigits 10 r).length)) * q + r := by
            rw [Nat.pow_add, Nat.mul_assoc]
      _ = q * 10 ^ k + r := by rw [hlen, Nat.mul_comm]
  exact (eq_toDigits_ten_of_positional hl_ne hdig hlead hsum).symm

/-- Dividing `n ≥ 10 ^ k` by `10 ^ k` lowers `decimalLength n` by exactly `k`. -/
theorem decimalLength_div_pow_ten_add {n k : ℕ} (hn : 10 ^ k ≤ n) :
    decimalLength (n / 10 ^ k) + k = decimalLength n := by
  have hpow_pos : 0 < 10 ^ k := Nat.pow_pos (by decide)
  have hq_pos : 0 < n / 10 ^ k := Nat.div_pos hn hpow_pos
  have hn_pos : 0 < n := lt_of_lt_of_le hpow_pos hn
  rw [decimalLength_of_pos hq_pos, decimalLength_of_pos hn_pos,
    Nat.log_div_base_pow 10 n k]
  have hk_le : k ≤ Nat.log 10 n := Nat.le_log_of_pow_le (by decide) hn
  omega

/-- Chunk-splitting bounds for `10 ^ 16 ≤ n < 2 ^ 64` divided by `10 ^ 4`: the quotient fits in
at most `16` digits (`< 10 ^ 16`), has length `decimalLength n - 4`, and the remainder satisfies
`n % 10 ^ 4 < 10 ^ 4`. -/
theorem div_pow_four_bounds_of_lt_two_pow_64 {n : ℕ}
    (hlo : 10 ^ 16 ≤ n) (hhi : n < 2 ^ 64) :
    n / 10 ^ 4 < 10 ^ 16 ∧
      1 ≤ decimalLength (n / 10 ^ 4) ∧
      decimalLength (n / 10 ^ 4) ≤ 16 ∧
      decimalLength (n / 10 ^ 4) + 4 = decimalLength n ∧
      n % 10 ^ 4 < 10 ^ 4 := by
  have hq_lt : n / 10 ^ 4 < 10 ^ 16 := by
    rw [Nat.div_lt_iff_lt_mul (by decide)]
    exact lt_of_lt_of_le hhi (by norm_num)
  have h4 : 10 ^ 4 ≤ n := le_trans (by norm_num) hlo
  refine ⟨hq_lt, decimalLength_pos _, (decimalLength_le_iff (by decide)).mpr hq_lt,
    decimalLength_div_pow_ten_add h4, Nat.mod_lt _ (by decide)⟩

/-- Chunk-splitting bounds for `10 ^ 16 ≤ n < 2 ^ 64` divided by `10 ^ 16` (homogeneous 17–20
digit specialization): the high prefix `q = n / 10 ^ 16` satisfies `1 ≤ q < 10 ^ 4` and has
`1 ≤ decimalLength q ≤ 4` with `decimalLength q + 16 = decimalLength n`. -/
theorem div_pow_sixteen_bounds_of_lt_two_pow_64 {n : ℕ}
    (hlo : 10 ^ 16 ≤ n) (hhi : n < 2 ^ 64) :
    1 ≤ n / 10 ^ 16 ∧
      n / 10 ^ 16 < 10 ^ 4 ∧
      1 ≤ decimalLength (n / 10 ^ 16) ∧
      decimalLength (n / 10 ^ 16) ≤ 4 ∧
      decimalLength (n / 10 ^ 16) + 16 = decimalLength n ∧
      n % 10 ^ 16 < 10 ^ 16 := by
  have hq_pos : 1 ≤ n / 10 ^ 16 := Nat.div_pos hlo (by decide)
  have hq_lt : n / 10 ^ 16 < 10 ^ 4 := by
    rw [Nat.div_lt_iff_lt_mul (by decide)]
    exact lt_of_lt_of_le hhi (by norm_num)
  refine ⟨hq_pos, hq_lt, decimalLength_pos _, (decimalLength_le_iff (by decide)).mpr hq_lt,
    decimalLength_div_pow_ten_add hlo, Nat.mod_lt _ (by decide)⟩

/-- Chunk-splitting bounds for `n < 10 ^ 16` divided by `10 ^ 8`: both `n / 10 ^ 8` and
`n % 10 ^ 8` lie in `[0, 10 ^ 8)`. -/
theorem div_pow_eight_bounds_of_lt_pow_sixteen {n : ℕ} (hn : n < 10 ^ 16) :
    n / 10 ^ 8 < 10 ^ 8 ∧ n % 10 ^ 8 < 10 ^ 8 := by
  refine ⟨?_, Nat.mod_lt _ (by decide)⟩
  rw [Nat.div_lt_iff_lt_mul (by decide)]
  exact lt_of_lt_of_le hn (by norm_num)

/-! ### Dyadic Interval Dichotomy and Single-Threshold Formulas -/

/-- Minimum decimal digit length on the dyadic interval `[2 ^ m, 2 ^ (m + 1))`. -/
def dyadicLowerDigits (m : ℕ) : ℕ :=
  decimalLength (2 ^ m)

/-- Definitional expansion of `DecimalFormatting.dyadicLowerDigits`. -/
theorem dyadicLowerDigits_def (m : ℕ) :
    dyadicLowerDigits m = decimalLength (2 ^ m) :=
  rfl

/-- Predecessor of the maximum decimal digit length on `[2 ^ m, 2 ^ (m + 1))`, equal to
`Nat.log 10 (2 ^ (m + 1) - 1)`. -/
def dyadicUpperPredDigits (m : ℕ) : ℕ :=
  Nat.log 10 (2 ^ (m + 1) - 1)

/-- Definitional expansion of `DecimalFormatting.dyadicUpperPredDigits`. -/
theorem dyadicUpperPredDigits_def (m : ℕ) :
    dyadicUpperPredDigits m = Nat.log 10 (2 ^ (m + 1) - 1) :=
  rfl

/-- Single-threshold characterization on dyadic intervals: if `x ∈ [2 ^ m, 2 ^ (m + 1))` and `k`
brackets `[2 ^ m, 2 ^ (m + 1))` inside `[10 ^ (k - 1), 10 ^ (k + 1))` (or `[1, 10)` when `k = 0`),
then `decimalLength x = k + if 10 ^ k - 1 < x then 1 else 0`. -/
theorem decimalLength_eq_add_ite_of_mem_dyadic {m x k : ℕ}
    (hlo : 2 ^ m ≤ x) (hhi : x < 2 ^ (m + 1))
    (hk0 : k = 0 → 2 ^ (m + 1) ≤ 10)
    (hkpos : 0 < k → 10 ^ (k - 1) ≤ 2 ^ m ∧ 2 ^ (m + 1) ≤ 10 ^ (k + 1)) :
    decimalLength x = k + if 10 ^ k - 1 < x then 1 else 0 := by
  have hx_pos : 0 < x := lt_of_lt_of_le (Nat.pow_pos (by decide)) hlo
  rcases eq_or_lt_of_le (Nat.zero_le k) with rfl | hk
  · have hlt10 : x < 10 := lt_of_lt_of_le hhi (hk0 rfl)
    simp only [Nat.pow_zero, Nat.sub_self, hx_pos, ↓reduceIte, Nat.zero_add]
    exact decimalLength_eq_one_iff.mpr hlt10
  · obtain ⟨h10_lo, h10_hi⟩ := hkpos hk
    have hpow_pos : 0 < 10 ^ k := Nat.pow_pos (by decide)
    by_cases hcmp : 10 ^ k - 1 < x
    · have hge : 10 ^ k ≤ x := by omega
      have hlt : x < 10 ^ (k + 1) := lt_of_lt_of_le hhi h10_hi
      simp only [hcmp, ↓reduceIte]
      exact (decimalLength_eq_iff (Nat.succ_pos k) hx_pos).mpr ⟨by simpa using hge, hlt⟩
    · have hlt : x < 10 ^ k := by omega
      have hge : 10 ^ (k - 1) ≤ x := le_trans h10_lo hlo
      simp only [hcmp, ↓reduceIte, Nat.add_zero]
      exact (decimalLength_eq_iff hk hx_pos).mpr ⟨hge, hlt⟩

/-- Lower-candidate single-threshold formula on every dyadic interval `[2 ^ m, 2 ^ (m + 1))`. -/
theorem decimalLength_eq_dyadicLowerDigits_add_ite {m x : ℕ}
    (hlo : 2 ^ m ≤ x) (hhi : x < 2 ^ (m + 1)) :
    decimalLength x =
      dyadicLowerDigits m + if 10 ^ dyadicLowerDigits m - 1 < x then 1 else 0 := by
  refine decimalLength_eq_add_ite_of_mem_dyadic hlo hhi ?_ ?_
  · intro h0
    exfalso
    exact (Nat.ne_of_gt (decimalLength_pos (2 ^ m))) h0
  · intro _
    have hpow_pos : 0 < (2 ^ m : ℕ) := Nat.pow_pos (by decide)
    refine ⟨pow_sub_one_le_of_pos hpow_pos, ?_⟩
    have hlt := lt_pow_decimalLength (2 ^ m)
    rw [dyadicLowerDigits_def]
    exact (calc
      2 ^ (m + 1) = 2 * 2 ^ m := by rw [Nat.pow_succ']
      _ ≤ 10 * 2 ^ m := Nat.mul_le_mul_right _ (by decide)
      _ < 10 * 10 ^ decimalLength (2 ^ m) := Nat.mul_lt_mul_of_pos_left hlt (by decide)
      _ = 10 ^ (decimalLength (2 ^ m) + 1) := by rw [Nat.pow_succ']).le

/-- Upper-predecessor single-threshold formula on every dyadic interval `[2 ^ m, 2 ^ (m + 1))`. -/
theorem decimalLength_eq_dyadicUpperPredDigits_add_ite {m x : ℕ}
    (hlo : 2 ^ m ≤ x) (hhi : x < 2 ^ (m + 1)) :
    decimalLength x =
      dyadicUpperPredDigits m + if 10 ^ dyadicUpperPredDigits m - 1 < x then 1 else 0 := by
  refine decimalLength_eq_add_ite_of_mem_dyadic hlo hhi ?_ ?_
  · intro h0
    rw [dyadicUpperPredDigits_def, Nat.log_eq_zero_iff] at h0
    rcases h0 with hlt | hle
    · omega
    · exfalso; omega
  · intro hk
    have hsub_pos : 2 ^ (m + 1) - 1 ≠ 0 := by
      have : 2 ≤ 2 ^ (m + 1) := by
        rw [Nat.pow_succ']
        exact Nat.le_mul_of_pos_right 2 (Nat.pow_pos (by decide))
      omega
    have hle_top : 10 ^ dyadicUpperPredDigits m ≤ 2 ^ (m + 1) - 1 :=
      Nat.pow_log_le_self 10 hsub_pos
    have hlt_top : 2 ^ (m + 1) - 1 < 10 ^ (dyadicUpperPredDigits m + 1) :=
      Nat.lt_pow_succ_log_self (by decide) _
    have htop_le : 2 ^ (m + 1) ≤ 10 ^ (dyadicUpperPredDigits m + 1) := by omega
    have hpow_le : 10 ^ dyadicUpperPredDigits m < 2 * 2 ^ m := by
      have : 2 ^ (m + 1) - 1 < 2 ^ (m + 1) := by
        have : 1 ≤ 2 ^ (m + 1) := Nat.pow_pos (by decide)
        omega
      calc
        10 ^ dyadicUpperPredDigits m ≤ 2 ^ (m + 1) - 1 := hle_top
        _ < 2 ^ (m + 1) := this
        _ = 2 * 2 ^ m := by rw [Nat.pow_succ']
    have hbot : 10 ^ (dyadicUpperPredDigits m - 1) ≤ 2 ^ m := by
      have hk1 : dyadicUpperPredDigits m = (dyadicUpperPredDigits m - 1) + 1 :=
        (Nat.sub_add_cancel hk).symm
      have hmul : 10 * 10 ^ (dyadicUpperPredDigits m - 1) < 2 * 2 ^ m :=
        calc
          10 * 10 ^ (dyadicUpperPredDigits m - 1)
            = 10 ^ ((dyadicUpperPredDigits m - 1) + 1) := (Nat.pow_succ' ..).symm
          _ = 10 ^ dyadicUpperPredDigits m := by rw [← hk1]
          _ < 2 * 2 ^ m := hpow_le
      have h2_le : 2 * 10 ^ (dyadicUpperPredDigits m - 1) ≤
          10 * 10 ^ (dyadicUpperPredDigits m - 1) :=
        Nat.mul_le_mul_right _ (by decide)
      omega
    exact ⟨hbot, htop_le⟩

/-- Dyadic dichotomy: on `[2 ^ m, 2 ^ (m + 1))`, every integer has decimal digit length either
`dyadicLowerDigits m` or `dyadicLowerDigits m + 1`. -/
theorem decimalLength_dyadic_dichotomy {m x : ℕ}
    (hlo : 2 ^ m ≤ x) (hhi : x < 2 ^ (m + 1)) :
    decimalLength x = dyadicLowerDigits m ∨ decimalLength x = dyadicLowerDigits m + 1 := by
  rw [decimalLength_eq_dyadicLowerDigits_add_ite hlo hhi]
  split_ifs
  · right; rfl
  · left; simp

/-- `dyadicUpperPredDigits m` is either `dyadicLowerDigits m - 1` or `dyadicLowerDigits m`. -/
theorem dyadicUpperPredDigits_bounds (m : ℕ) :
    dyadicLowerDigits m - 1 ≤ dyadicUpperPredDigits m ∧
      dyadicUpperPredDigits m ≤ dyadicLowerDigits m := by
  have hpow_pos : 0 < (2 ^ m : ℕ) := Nat.pow_pos (by decide)
  have h2m1_pos : 0 < 2 ^ (m + 1) - 1 := by
    have : 2 ≤ 2 ^ (m + 1) := by
      rw [Nat.pow_succ']
      exact Nat.le_mul_of_pos_right 2 hpow_pos
    omega
  have hle : 2 ^ m ≤ 2 ^ (m + 1) - 1 := by
    rw [Nat.pow_succ']
    omega
  have hlt : 2 ^ (m + 1) - 1 < 2 ^ (m + 1) := by
    have : 1 ≤ 2 ^ (m + 1) := Nat.pow_pos (by decide)
    omega
  have h1 : dyadicLowerDigits m - 1 ≤ dyadicUpperPredDigits m := by
    rw [dyadicLowerDigits_def, decimalLength_of_pos hpow_pos, Nat.add_sub_cancel,
      dyadicUpperPredDigits_def]
    exact Nat.log_mono_right hle
  have h2 : dyadicUpperPredDigits m ≤ dyadicLowerDigits m := by
    rw [dyadicUpperPredDigits_def]
    rcases decimalLength_dyadic_dichotomy hle hlt with hd | hd <;>
      rw [decimalLength_of_pos h2m1_pos] at hd <;>
      omega
  exact ⟨h1, h2⟩

/-! ### `std::countl_zero` and `UInt64` Branchless Digit Counting (`fast_digit_count`) -/

/-- Number of leading zero bits of a 64-bit unsigned integer (`std::countl_zero`). -/
def countlZero (x : UInt64) : ℕ :=
  x.toBitVec.clz.toNat

/-- Definitional expansion of `DecimalFormatting.countlZero`. -/
theorem countlZero_def (x : UInt64) :
    countlZero x = x.toBitVec.clz.toNat :=
  rfl

/-- `countlZero x ≤ 64` for every `x : UInt64`. -/
theorem countlZero_le (x : UInt64) : countlZero x ≤ 64 := by
  rw [countlZero_def]
  have h := BitVec.le_def.mp (BitVec.clz_le (x := x.toBitVec))
  simpa using h

/-- `countlZero x = 64` if and only if `x = 0`. -/
@[simp]
theorem countlZero_eq_64_iff (x : UInt64) : countlZero x = 64 ↔ x = 0 := by
  rw [countlZero_def]
  have h := BitVec.clz_eq_iff_eq_zero (x := x.toBitVec)
  constructor
  · intro heq
    apply UInt64.eq_of_toBitVec_eq
    apply h.mp
    apply BitVec.eq_of_toNat_eq
    simpa using heq
  · intro hx
    subst hx
    have hclz : (0#64).clz = BitVec.ofNat 64 64 := h.mpr rfl
    have htoBit : (0 : UInt64).toBitVec = 0#64 := rfl
    rw [htoBit, hclz]
    simp

/-- For nonzero `x : UInt64`, `countlZero x < 64`. -/
theorem countlZero_lt_of_ne_zero {x : UInt64} (hx : x ≠ 0) :
    countlZero x < 64 := by
  have hle := countlZero_le x
  have hne : countlZero x ≠ 64 := fun heq ↦ hx ((countlZero_eq_64_iff x).mp heq)
  omega

/-- For nonzero `x : UInt64`, `2 ^ (63 - countlZero x) ≤ x.toNat`. -/
theorem two_pow_sub_countlZero_le {x : UInt64} (hx : x ≠ 0) :
    2 ^ (63 - countlZero x) ≤ x.toNat := by
  have hbv : x.toBitVec ≠ 0#64 := fun h ↦ hx (UInt64.eq_of_toBitVec_eq h)
  have h := BitVec.two_pow_sub_clz_le_toNat_of_ne_zero (x := x.toBitVec) (by decide) hbv
  simpa [countlZero_def] using h

/-- For every `x : UInt64`, `x.toNat < 2 ^ (64 - countlZero x)`. -/
theorem toNat_lt_two_pow_sub_countlZero (x : UInt64) :
    x.toNat < 2 ^ (64 - countlZero x) := by
  have h := BitVec.toNat_lt_two_pow_sub_clz (x := x.toBitVec)
  simpa [countlZero_def] using h

private theorem mem_dyadic_countlZero {x : UInt64} (hx : x ≠ 0) :
    2 ^ (63 - countlZero x) ≤ x.toNat ∧ x.toNat < 2 ^ ((63 - countlZero x) + 1) := by
  have hlt := countlZero_lt_of_ne_zero hx
  refine ⟨two_pow_sub_countlZero_le hx, ?_⟩
  rw [show (63 - countlZero x) + 1 = 64 - countlZero x by omega]
  exact toNat_lt_two_pow_sub_countlZero x

/-- For nonzero `x : UInt64`, `countlZero x = 63 - Nat.log 2 x.toNat`. -/
theorem countlZero_eq_sub_log_two {x : UInt64} (hx : x ≠ 0) :
    countlZero x = 63 - Nat.log 2 x.toNat := by
  have hlt := countlZero_lt_of_ne_zero hx
  obtain ⟨hlo, hhi⟩ := mem_dyadic_countlZero hx
  have hlog : Nat.log 2 x.toNat = 63 - countlZero x :=
    Nat.log_eq_of_pow_le_of_lt_pow hlo hhi
  omega

/-- Candidate decimal length table of size `65` indexed by `std::countl_zero(x)`:
`dyadicLowerDigits (63 - z)` for `z < 64`, and `1` for `z = 64`. -/
def clzDigitsTable (z : Fin 65) : UInt32 :=
  if z.val < 64 then UInt32.ofNat (dyadicLowerDigits (63 - z.val)) else 1

/-- Definitional expansion of `DecimalFormatting.clzDigitsTable`. -/
theorem clzDigitsTable_def (z : Fin 65) :
    clzDigitsTable z =
      if z.val < 64 then UInt32.ofNat (dyadicLowerDigits (63 - z.val)) else 1 :=
  rfl

/-- Threshold table of size `65` indexed by `std::countl_zero(x)`, storing `10 ^ d - 1` where
`d = (clzDigitsTable z).toNat`. -/
def clzLowTable (z : Fin 65) : UInt64 :=
  if z.val < 64 then UInt64.ofNat (10 ^ dyadicLowerDigits (63 - z.val) - 1) else 9

/-- Definitional expansion of `DecimalFormatting.clzLowTable`. -/
theorem clzLowTable_def (z : Fin 65) :
    clzLowTable z =
      if z.val < 64 then UInt64.ofNat (10 ^ dyadicLowerDigits (63 - z.val) - 1) else 9 :=
  rfl

/-- Branchless two-table `fast_digit_count` routine on `UInt64`: computes `z = countlZero x`,
looks up `cand = clzDigitsTable z` and `low = clzLowTable z`, and increments `cand` iff
`x > low`. -/
def fastDigitCount (x : UInt64) : UInt32 :=
  let z : Fin 65 := ⟨countlZero x, Nat.lt_succ_of_le (countlZero_le x)⟩
  clzDigitsTable z + if x > clzLowTable z then 1 else 0

/-- Definitional expansion of `DecimalFormatting.fastDigitCount`. -/
theorem fastDigitCount_def (x : UInt64) :
    fastDigitCount x =
      let z : Fin 65 := ⟨countlZero x, Nat.lt_succ_of_le (countlZero_le x)⟩
      clzDigitsTable z + if x > clzLowTable z then 1 else 0 :=
  rfl

private theorem dyadicLowerDigits_le_19 {m : ℕ} (hm : m ≤ 63) :
    dyadicLowerDigits m ≤ 19 := by
  rw [dyadicLowerDigits_def, decimalLength_le_iff (by decide)]
  calc
    2 ^ m ≤ 2 ^ 63 := Nat.pow_le_pow_right (by decide) hm
    _ < 10 ^ 19 := by norm_num

private theorem dyadicUpperPredDigits_le_19 {m : ℕ} (hm : m ≤ 63) :
    dyadicUpperPredDigits m ≤ 19 := by
  rw [dyadicUpperPredDigits_def]
  have hsub_ne : 2 ^ (m + 1) - 1 ≠ 0 := by
    have : 2 ≤ 2 ^ (m + 1) := by
      rw [Nat.pow_succ']
      exact Nat.le_mul_of_pos_right 2 (Nat.pow_pos (by decide))
    omega
  have hlt : Nat.log 10 (2 ^ (m + 1) - 1) < 20 := by
    rw [Nat.log_lt_iff_lt_pow (by decide) hsub_ne]
    calc
      2 ^ (m + 1) - 1 < 2 ^ (m + 1) := by
        have : 1 ≤ 2 ^ (m + 1) := Nat.pow_pos (by decide)
        omega
      _ ≤ 2 ^ 64 := Nat.pow_le_pow_right (by decide) (by omega)
      _ < 10 ^ 20 := by norm_num
  omega

/-- Every threshold entry in `clzLowTable` has exact natural value `10 ^ d - 1 < 2 ^ 64`. -/
theorem toNat_clzLowTable (z : Fin 65) :
    (clzLowTable z).toNat = 10 ^ (clzDigitsTable z).toNat - 1 := by
  rw [clzLowTable_def, clzDigitsTable_def]
  split_ifs with hz
  · have hle : dyadicLowerDigits (63 - z.val) ≤ 19 := dyadicLowerDigits_le_19 (by omega)
    have hpow_lt64 : 10 ^ dyadicLowerDigits (63 - z.val) - 1 < 2 ^ 64 := by
      have h1 : 10 ^ dyadicLowerDigits (63 - z.val) ≤ 10 ^ 19 :=
        Nat.pow_le_pow_right (by decide) hle
      have h2 : (10 ^ 19 : ℕ) - 1 < 2 ^ 64 := by norm_num
      omega
    have hlt32 : dyadicLowerDigits (63 - z.val) < 2 ^ 32 :=
      lt_of_le_of_lt hle (by decide)
    rw [UInt64.toNat_ofNat_of_lt' hpow_lt64, UInt32.toNat_ofNat_of_lt' hlt32]
  · norm_num

private theorem uint32_cand_add_ite_eq {cand : ℕ} {low x : UInt64}
    (hcand_le : cand ≤ 19) (hlow : low.toNat = 10 ^ cand - 1) :
    (UInt32.ofNat cand + if x > low then (1 : UInt32) else 0).toNat =
      cand + if 10 ^ cand - 1 < x.toNat then 1 else 0 := by
  have hcand_lt : cand < 2 ^ 32 := lt_of_le_of_lt hcand_le (by decide)
  have hcand_nat : (UInt32.ofNat cand).toNat = cand := UInt32.toNat_ofNat_of_lt' hcand_lt
  have hcmp : (x > low) ↔ 10 ^ cand - 1 < x.toNat := by
    change low < x ↔ _
    rw [UInt64.lt_iff_toNat_lt, hlow]
  have hite_lt : (if x > low then (1 : UInt32) else 0).toNat ≤ 1 := by
    split_ifs <;> simp
  have hsum_lt :
      (UInt32.ofNat cand).toNat + (if x > low then (1 : UInt32) else 0).toNat < 2 ^ 32 := by
    omega
  rw [UInt32.toNat_add, Nat.mod_eq_of_lt hsum_lt, hcand_nat]
  by_cases hgt : 10 ^ cand - 1 < x.toNat
  · have hxgt : x > low := hcmp.mpr hgt
    simp [hgt, hxgt]
  · have hxngt : ¬ x > low := fun h ↦ hgt (hcmp.mp h)
    simp [hgt, hxngt]

/-- Exactness of `fastDigitCount`: for every `x : UInt64`, `(fastDigitCount x).toNat` equals
`decimalLength x.toNat` (and hence `x.toNat.repr.length`). -/
theorem fastDigitCount_eq_decimalLength (x : UInt64) :
    (fastDigitCount x).toNat = decimalLength x.toNat := by
  rw [fastDigitCount_def]
  dsimp only
  rcases eq_or_ne x 0 with rfl | hx
  · have hz64 : countlZero 0 = 64 := (countlZero_eq_64_iff 0).mpr rfl
    have hfin : (⟨countlZero 0, Nat.lt_succ_of_le (countlZero_le 0)⟩ : Fin 65) = ⟨64, by decide⟩ :=
      Fin.ext hz64
    rw [hfin]
    decide
  · have hz_lt := countlZero_lt_of_ne_zero hx
    obtain ⟨hlo, hhi⟩ := mem_dyadic_countlZero hx
    have hdec := decimalLength_eq_dyadicLowerDigits_add_ite hlo hhi
    let z : Fin 65 := ⟨countlZero x, Nat.lt_succ_of_le (countlZero_le x)⟩
    have hcand_le : dyadicLowerDigits (63 - z.val) ≤ 19 := dyadicLowerDigits_le_19 (by omega)
    have hcand_eq : clzDigitsTable z = UInt32.ofNat (dyadicLowerDigits (63 - z.val)) := by
      simp [clzDigitsTable_def, z, hz_lt]
    have hlow_eq :
        (clzLowTable z).toNat = 10 ^ dyadicLowerDigits (63 - z.val) - 1 := by
      rw [toNat_clzLowTable, hcand_eq,
        UInt32.toNat_ofNat_of_lt' (lt_of_le_of_lt hcand_le (by decide))]
    change (clzDigitsTable z + if x > clzLowTable z then 1 else 0).toNat = decimalLength x.toNat
    rw [hcand_eq, uint32_cand_add_ite_eq hcand_le hlow_eq]
    simpa [z] using hdec.symm

/-- For every `x : UInt64`, `(fastDigitCount x).toNat` equals `x.toNat.repr.length`. -/
theorem fastDigitCount_eq_length_repr (x : UInt64) :
    (fastDigitCount x).toNat = x.toNat.repr.length := by
  rw [fastDigitCount_eq_decimalLength, decimalLength_eq_length_repr]

/-- Alternative candidate table of size `65` storing `dyadicUpperPredDigits (63 - z)` for `z < 64`
(and `1` for `z = 64`), whose threshold `10 ^ k - 1` for `z < 64` is the largest integer with
one fewer digit than the dyadic maximum length `dyadicUpperPredDigits (63 - z) + 1`. -/
def clzUpperPredTable (z : Fin 65) : UInt32 :=
  if z.val < 64 then UInt32.ofNat (dyadicUpperPredDigits (63 - z.val)) else 1

/-- Definitional expansion of `DecimalFormatting.clzUpperPredTable`. -/
theorem clzUpperPredTable_def (z : Fin 65) :
    clzUpperPredTable z =
      if z.val < 64 then UInt32.ofNat (dyadicUpperPredDigits (63 - z.val)) else 1 :=
  rfl

/-- Threshold table matching `clzUpperPredTable`, storing `10 ^ d - 1` for `z < 64` and `9` at
`z = 64`. -/
def clzUpperPredLowTable (z : Fin 65) : UInt64 :=
  if z.val < 64 then UInt64.ofNat (10 ^ dyadicUpperPredDigits (63 - z.val) - 1) else 9

/-- Definitional expansion of `DecimalFormatting.clzUpperPredLowTable`. -/
theorem clzUpperPredLowTable_def (z : Fin 65) :
    clzUpperPredLowTable z =
      if z.val < 64 then UInt64.ofNat (10 ^ dyadicUpperPredDigits (63 - z.val) - 1) else 9 :=
  rfl

/-- Branchless two-table digit count using `clzUpperPredTable` and `clzUpperPredLowTable`. -/
def fastDigitCountUpperPred (x : UInt64) : UInt32 :=
  let z : Fin 65 := ⟨countlZero x, Nat.lt_succ_of_le (countlZero_le x)⟩
  clzUpperPredTable z + if x > clzUpperPredLowTable z then 1 else 0

/-- Definitional expansion of `DecimalFormatting.fastDigitCountUpperPred`. -/
theorem fastDigitCountUpperPred_def (x : UInt64) :
    fastDigitCountUpperPred x =
      let z : Fin 65 := ⟨countlZero x, Nat.lt_succ_of_le (countlZero_le x)⟩
      clzUpperPredTable z + if x > clzUpperPredLowTable z then 1 else 0 :=
  rfl

/-- Exactness of `fastDigitCountUpperPred` for every `x : UInt64`. -/
theorem fastDigitCountUpperPred_eq_decimalLength (x : UInt64) :
    (fastDigitCountUpperPred x).toNat = decimalLength x.toNat := by
  rw [fastDigitCountUpperPred_def]
  dsimp only
  rcases eq_or_ne x 0 with rfl | hx
  · have hz64 : countlZero 0 = 64 := (countlZero_eq_64_iff 0).mpr rfl
    have hfin : (⟨countlZero 0, Nat.lt_succ_of_le (countlZero_le 0)⟩ : Fin 65) = ⟨64, by decide⟩ :=
      Fin.ext hz64
    rw [hfin]
    decide
  · have hz_lt := countlZero_lt_of_ne_zero hx
    obtain ⟨hlo, hhi⟩ := mem_dyadic_countlZero hx
    have hdec := decimalLength_eq_dyadicUpperPredDigits_add_ite hlo hhi
    let z : Fin 65 := ⟨countlZero x, Nat.lt_succ_of_le (countlZero_le x)⟩
    have hcand_le : dyadicUpperPredDigits (63 - z.val) ≤ 19 :=
      dyadicUpperPredDigits_le_19 (by omega)
    have hcand_eq : clzUpperPredTable z = UInt32.ofNat (dyadicUpperPredDigits (63 - z.val)) := by
      simp [clzUpperPredTable_def, z, hz_lt]
    have hpow_lt64 : 10 ^ dyadicUpperPredDigits (63 - z.val) - 1 < 2 ^ 64 := by
      have h1 : 10 ^ dyadicUpperPredDigits (63 - z.val) ≤ 10 ^ 19 :=
        Nat.pow_le_pow_right (by decide) hcand_le
      have h2 : (10 ^ 19 : ℕ) - 1 < 2 ^ 64 := by norm_num
      omega
    have hlow_eq :
        (clzUpperPredLowTable z).toNat = 10 ^ dyadicUpperPredDigits (63 - z.val) - 1 := by
      simp only [clzUpperPredLowTable_def, z, hz_lt, ↓reduceIte]
      exact UInt64.toNat_ofNat_of_lt' hpow_lt64
    change (clzUpperPredTable z + if x > clzUpperPredLowTable z then 1 else 0).toNat =
      decimalLength x.toNat
    rw [hcand_eq, uint32_cand_add_ite_eq hcand_le hlow_eq]
    simpa [z] using hdec.symm

/-! ### Fixed-Point Multiply-Shift Variant `((64 - clz) * 1233) >>> 12` -/

/-- The fixed-point approximation `((64 - z) * 1233) >>> 12` to `⌊(64 - z) * log₁₀ 2⌋`. -/
def clzMulShiftDigits (z : ℕ) : ℕ :=
  ((64 - z) * 1233) >>> 12

/-- Definitional expansion of `DecimalFormatting.clzMulShiftDigits`. -/
theorem clzMulShiftDigits_def (z : ℕ) :
    clzMulShiftDigits z = ((64 - z) * 1233) >>> 12 :=
  rfl

/-- Branchless multiply-shift digit count using `((64 - countlZero (x ||| 1)) * 1233) >>> 12`
and a single comparison against `10 ^ t - 1`. Returns `0` for `x = 0` (`(Nat.digits 10 0).length`)
and `decimalLength x.toNat` for `x ≠ 0`. -/
def fastDigitCountMulShift (x : UInt64) : ℕ :=
  let t := clzMulShiftDigits (countlZero (x ||| 1))
  t + if 10 ^ t - 1 < x.toNat then 1 else 0

/-- Definitional expansion of `DecimalFormatting.fastDigitCountMulShift`. -/
theorem fastDigitCountMulShift_def (x : UInt64) :
    fastDigitCountMulShift x =
      let t := clzMulShiftDigits (countlZero (x ||| 1))
      t + if 10 ^ t - 1 < x.toNat then 1 else 0 :=
  rfl

private theorem pow_le_two_pow_sub_one_and_lt (b : Fin 65) (hb : 0 < b.val) :
    10 ^ ((b.val * 1233) >>> 12) ≤ 2 ^ b.val - 1 ∧
      2 ^ b.val - 1 < 10 ^ (((b.val * 1233) >>> 12) + 1) := by
  revert b
  decide

/-- For every `z < 64`, `((64 - z) * 1233) >>> 12` equals `dyadicUpperPredDigits (63 - z)`. -/
theorem clzMulShiftDigits_eq_dyadicUpperPredDigits {z : ℕ} (hz : z < 64) :
    clzMulShiftDigits z = dyadicUpperPredDigits (63 - z) := by
  rw [clzMulShiftDigits_def, dyadicUpperPredDigits_def,
    show (63 - z) + 1 = 64 - z by omega]
  let b : Fin 65 := ⟨64 - z, by omega⟩
  have hb : 0 < b.val := by simp [b]; omega
  obtain ⟨hlo, hhi⟩ := pow_le_two_pow_sub_one_and_lt b hb
  exact (Nat.log_eq_of_pow_le_of_lt_pow hlo hhi).symm

private theorem countlZero_or_one_eq {x : UInt64} (hx : x ≠ 0) :
    countlZero (x ||| 1) = countlZero x := by
  have hlt := countlZero_lt_of_ne_zero hx
  have hor_ne : x ||| 1 ≠ 0 := by
    intro h0
    have h1 : (1 : UInt64).toNat ≤ (x ||| 1).toNat := by
      rw [UInt64.toNat_or]
      exact Nat.right_le_or
    rw [h0] at h1
    simp at h1
  have hlo : 2 ^ (63 - countlZero x) ≤ (x ||| 1).toNat := by
    rw [UInt64.toNat_or]
    exact le_trans (two_pow_sub_countlZero_le hx) Nat.left_le_or
  have hhi : (x ||| 1).toNat < 2 ^ ((63 - countlZero x) + 1) := by
    rw [UInt64.toNat_or, show (63 - countlZero x) + 1 = 64 - countlZero x by omega]
    have h1 : (1 : UInt64).toNat < 2 ^ (64 - countlZero x) := by
      have hpos : 1 ≤ 64 - countlZero x := by omega
      have hpow : 2 ^ 1 ≤ 2 ^ (64 - countlZero x) := Nat.pow_le_pow_right (by decide) hpos
      change 1 < 2 ^ (64 - countlZero x)
      omega
    exact Nat.or_lt_two_pow (toNat_lt_two_pow_sub_countlZero x) h1
  have hlog : Nat.log 2 (x ||| 1).toNat = 63 - countlZero x :=
    Nat.log_eq_of_pow_le_of_lt_pow hlo hhi
  rw [countlZero_eq_sub_log_two hor_ne, hlog]
  omega

/-- For every `x : UInt64`, `fastDigitCountMulShift x` equals `(Nat.digits 10 x.toNat).length`. -/
theorem fastDigitCountMulShift_eq_length_digits (x : UInt64) :
    fastDigitCountMulShift x = (Nat.digits 10 x.toNat).length := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [fastDigitCountMulShift_def, clzMulShiftDigits_def, countlZero_def]
  · have hz_lt := countlZero_lt_of_ne_zero hx
    obtain ⟨hlo, hhi⟩ := mem_dyadic_countlZero hx
    rw [fastDigitCountMulShift_def, countlZero_or_one_eq hx,
      clzMulShiftDigits_eq_dyadicUpperPredDigits hz_lt]
    rw [← decimalLength_eq_length_digits
      (Nat.pos_of_ne_zero (fun h ↦ hx (UInt64.toNat_inj.mp h)))]
    exact (decimalLength_eq_dyadicUpperPredDigits_add_ite hlo hhi).symm

/-- For every nonzero `x : UInt64`, `fastDigitCountMulShift x` equals `decimalLength x.toNat`. -/
theorem fastDigitCountMulShift_eq_decimalLength {x : UInt64} (hx : x ≠ 0) :
    fastDigitCountMulShift x = decimalLength x.toNat := by
  rw [fastDigitCountMulShift_eq_length_digits,
    decimalLength_eq_length_digits (Nat.pos_of_ne_zero (fun h ↦ hx (UInt64.toNat_inj.mp h)))]

end DecimalFormatting

end Papers.arxiv_2604_26019
