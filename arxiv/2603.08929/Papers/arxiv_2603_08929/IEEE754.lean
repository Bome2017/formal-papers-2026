module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benjamín Guzmán, "bsort: A theoretically
   efficient non-comparison-based sorting algorithm for integer and floating-point numbers",
   arXiv:2603.08929, https://arxiv.org/abs/2603.08929. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2603_08929.BinaryQuickSort
public import Mathlib.Algebra.Field.Rat
public import Mathlib.Algebra.Order.Field.Rat

import Mathlib.Algebra.GroupWithZero.Basic
import Mathlib.Algebra.Order.GroupWithZero.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# IEEE-754 Floating-Point Values and Algorithms 4–5 (`bsortFloat`, `bsortF`)

This module formalizes Section 3.2–3.3 (`main.tex:534-815`) of arXiv:2603.08929:
- Exact IEEE-754 binary floating-point decoding on `BitVec (we + wm + 1)` (Figure 3,
  `main.tex:648-679`), covering normal numbers, subnormal numbers, `+0`, `-0`, `+∞`, `-∞`, and
  `±NaN` with payloads, together with the IEEE 754-2008 `totalOrder` relation `ieeeTotalLe`.
- Algorithm 5 (`alg:bsort-f`, `main.tex:604-642`): `bsortF` (proved equal to `binaryQuickSort` on
  all exponent bit masks).
- Algorithm 4 literal pseudocode (`alg:bsort-float`, `main.tex:574-602`): `bsortFloatLiteral`,
  together with compiling counterexamples showing that omitting the negative-partition direction
  inversion fails on the paper's own 6-bit example `[1.75, 1.25, -2.5, -∞]` (`main.tex:694`) and
  on general IEEE-754 formats (`we ≥ 2, wm ≥ 1`) for both `asc = true` and `asc = false`.
- Repaired Algorithm 4 (`bsortFloat`, matching the prose at `main.tex:503-504, 564` and Figure 4
  at `main.tex:696-814`): proved to sort every array of IEEE-754 bit patterns of arbitrary widths
  `we ≥ 1, wm : ℕ` into exact IEEE-754 `totalOrder` (and exact `ℚ` order on finite arrays),
  verifying all four special-value placement claims (`main.tex:683-689`) and Figure 4.

## Main definitions

- `Papers.arxiv_2603_08929.ieeeExp`, `ieeeMant`, `ieeeMagBits`, `ieeeBias`: IEEE-754 bit
  field extractors on `BitVec (we + wm + 1)`.
- `Papers.arxiv_2603_08929.IEEE754Value`, `ieeeDecode`, `ieeeTotalLe`: exact semantic decoding
  and IEEE 754-2008 `totalOrder`.
- `Papers.arxiv_2603_08929.bsortF`: Algorithm 5 (`alg:bsort-f`).
- `Papers.arxiv_2603_08929.bsortFloatLiteral`: literal Algorithm 4 (`alg:bsort-float`).
- `Papers.arxiv_2603_08929.bsortFloat`: repaired Algorithm 4 inverting the negative partition.
- `Papers.arxiv_2603_08929.bsortFloatPruned`: early-exit variant of `bsortFloat`.

## Main results

- `Papers.arxiv_2603_08929.ieeeTotalLe_iff_signMagBitOrder`: exact equivalence between semantic
  IEEE-754 `totalOrder` and sign-magnitude bit order for all `we ≥ 1, wm : ℕ`.
- `Papers.arxiv_2603_08929.bsortFloatLiteral_fails_paper_example` and
  `bsortFloatLiteral_fails_general`: counterexamples to literal Algorithm 4.
- `Papers.arxiv_2603_08929.bsortFloat_correct`: repaired Theorem 3 (`theorem:correctness-float`)
  for all IEEE-754 values of any format `we ≥ 1, wm : ℕ`.
- `Papers.arxiv_2603_08929.bsortFloat_correct_finite`: exact `ℚ`-order sorting on finite
  IEEE-754 arrays.
- `Papers.arxiv_2603_08929.fig4_bsortFloat_example`: verification of the 6-bit Figure 4 trace.
-/

public section

namespace Papers.arxiv_2603_08929

/-- Stored exponent field (bits `[wm, we + wm)`) of an IEEE-754 word `x : BitVec (we + wm + 1)`. -/
@[expose] def ieeeExp (we wm : ℕ) (x : BitVec (we + wm + 1)) : ℕ :=
  (x.toNat / 2 ^ wm) % 2 ^ we

/-- Stored mantissa field (bits `[0, wm)`) of an IEEE-754 word `x : BitVec (we + wm + 1)`. -/
@[expose] def ieeeMant (we wm : ℕ) (x : BitVec (we + wm + 1)) : ℕ :=
  x.toNat % 2 ^ wm

/-- Combined unsigned magnitude bits `(exp, mant)` (lower `we + wm` bits) of an IEEE-754 word. -/
@[expose] def ieeeMagBits (we wm : ℕ) (x : BitVec (we + wm + 1)) : ℕ :=
  x.toNat % 2 ^ (we + wm)

/-- IEEE-754 exponent bias `2^(we - 1) - 1` (`main.tex:679`). -/
@[expose] def ieeeBias (we : ℕ) : ℤ :=
  (2 : ℤ) ^ (we - 1) - 1

/-- The mantissa field satisfies `ieeeMant we wm x < 2 ^ wm`. -/
theorem ieeeMant_lt (we wm : ℕ) (x : BitVec (we + wm + 1)) :
    ieeeMant we wm x < 2 ^ wm :=
  Nat.mod_lt _ (Nat.two_pow_pos wm)

/-- The exponent field satisfies `ieeeExp we wm x < 2 ^ we`. -/
theorem ieeeExp_lt (we wm : ℕ) (x : BitVec (we + wm + 1)) :
    ieeeExp we wm x < 2 ^ we :=
  Nat.mod_lt _ (Nat.two_pow_pos we)

/-- Exact decomposition of the lower `we + wm` magnitude bits into exponent and mantissa. -/
theorem ieeeMagBits_eq (we wm : ℕ) (x : BitVec (we + wm + 1)) :
    ieeeMagBits we wm x = ieeeExp we wm x * 2 ^ wm + ieeeMant we wm x := by
  unfold ieeeMagBits ieeeExp ieeeMant
  have hpow : 2 ^ (we + wm) = 2 ^ wm * 2 ^ we := by rw [Nat.add_comm we wm, Nat.pow_add]
  have h1 : x.toNat % 2 ^ (we + wm) =
      2 ^ wm * ((x.toNat % 2 ^ (we + wm)) / 2 ^ wm) + (x.toNat % 2 ^ (we + wm)) % 2 ^ wm :=
    (Nat.div_add_mod _ _).symm
  have h2 : (x.toNat % 2 ^ (we + wm)) / 2 ^ wm = (x.toNat / 2 ^ wm) % 2 ^ we := by
    rw [hpow, Nat.mod_mul_right_div_self]
  have h3 : (x.toNat % 2 ^ (we + wm)) % 2 ^ wm = x.toNat % 2 ^ wm := by
    rw [hpow, Nat.mod_mul_right_mod]
  rw [h1, h2, h3, Nat.mul_comm]

/-- Decomposition of `x.toNat` into sign bit (`x.msb`) and magnitude bits (`ieeeMagBits`). -/
theorem bitVec_toNat_eq_sign_add_magBits (we wm : ℕ) (x : BitVec (we + wm + 1)) :
    x.toNat = (if x.msb then 2 ^ (we + wm) else 0) + ieeeMagBits we wm x := by
  have hlt : x.toNat < 2 ^ (we + wm) * 2 := by
    simpa [Nat.pow_succ] using x.isLt
  have hdiv_lt : x.toNat / 2 ^ (we + wm) < 2 := by
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)]
    simpa [Nat.mul_comm] using hlt
  have hmsb : x.msb = decide ((x.toNat / 2 ^ (we + wm)) % 2 = 1) := by
    have h1 : x.msb = x.getLsbD (we + wm) := BitVec.msb_eq_getLsbD_last x
    rw [h1]
    simp [BitVec.getLsbD, Nat.testBit_eq_decide_div_mod_eq]
  have hdm := Nat.div_add_mod x.toNat (2 ^ (we + wm))
  unfold ieeeMagBits
  cases hq : x.toNat / 2 ^ (we + wm) with
  | zero =>
    have hm : x.msb = false := by rw [hmsb, hq]; rfl
    rw [hm]
    simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
    rw [hq, Nat.mul_zero, Nat.zero_add] at hdm
    exact hdm.symm
  | succ q' =>
    have hq1 : q' = 0 := by omega
    subst hq1
    have hm : x.msb = true := by rw [hmsb, hq]; rfl
    rw [hm]
    simp only [↓reduceIte]
    rw [hq, Nat.mul_one] at hdm
    exact hdm.symm

/-- For equal sign bits, `ieeeMagBits` ordering matches unsigned `BitVec.toNat` ordering. -/
theorem ieeeMagBits_le_iff_toNat_le_of_msb_eq {we wm : ℕ} {x y : BitVec (we + wm + 1)}
    (h : x.msb = y.msb) :
    ieeeMagBits we wm x ≤ ieeeMagBits we wm y ↔ x.toNat ≤ y.toNat := by
  have hx := bitVec_toNat_eq_sign_add_magBits we wm x
  have hy := bitVec_toNat_eq_sign_add_magBits we wm y
  rw [h] at hx
  omega

/-- Strict magnitude-bit inequality is equivalent to lexicographical `(exp, mant)` inequality. -/
theorem ieeeMagBits_lt_iff_lex {we wm : ℕ} {x y : BitVec (we + wm + 1)} :
    ieeeMagBits we wm x < ieeeMagBits we wm y ↔
      ieeeExp we wm x < ieeeExp we wm y ∨
      (ieeeExp we wm x = ieeeExp we wm y ∧ ieeeMant we wm x < ieeeMant we wm y) := by
  rw [ieeeMagBits_eq, ieeeMagBits_eq]
  have hmx := ieeeMant_lt we wm x
  have hmy := ieeeMant_lt we wm y
  constructor
  · intro hlt
    by_cases he : ieeeExp we wm x < ieeeExp we wm y
    · exact Or.inl he
    · by_cases heq : ieeeExp we wm x = ieeeExp we wm y
      · right; exact ⟨heq, by rw [heq] at hlt; omega⟩
      · have hgt : ieeeExp we wm y + 1 ≤ ieeeExp we wm x := by omega
        have hmul : (ieeeExp we wm y + 1) * 2 ^ wm ≤ ieeeExp we wm x * 2 ^ wm :=
          Nat.mul_le_mul_right _ hgt
        rw [Nat.add_mul, Nat.one_mul] at hmul
        omega
  · rintro (he | ⟨heq, hm⟩)
    · have hmul : (ieeeExp we wm x + 1) * 2 ^ wm ≤ ieeeExp we wm y * 2 ^ wm :=
        Nat.mul_le_mul_right _ he
      rw [Nat.add_mul, Nat.one_mul] at hmul
      omega
    · rw [heq]; omega

/-- Whether `x` is a finite IEEE-754 value (`exp < 2^we - 1`). -/
@[expose] def ieeeIsFinite (we wm : ℕ) (x : BitVec (we + wm + 1)) : Bool :=
  decide (ieeeExp we wm x < 2 ^ we - 1)

/-- Whether `x` represents `+0`. -/
@[expose] def ieeeIsPosZero (we wm : ℕ) (x : BitVec (we + wm + 1)) : Bool :=
  !x.msb && (ieeeExp we wm x == 0) && (ieeeMant we wm x == 0)

/-- Whether `x` represents `-0`. -/
@[expose] def ieeeIsNegZero (we wm : ℕ) (x : BitVec (we + wm + 1)) : Bool :=
  x.msb && (ieeeExp we wm x == 0) && (ieeeMant we wm x == 0)

/-- Whether `x` represents `+∞`. -/
@[expose] def ieeeIsPosInf (we wm : ℕ) (x : BitVec (we + wm + 1)) : Bool :=
  !x.msb && (ieeeExp we wm x == 2 ^ we - 1) && (ieeeMant we wm x == 0)

/-- Whether `x` represents `-∞`. -/
@[expose] def ieeeIsNegInf (we wm : ℕ) (x : BitVec (we + wm + 1)) : Bool :=
  x.msb && (ieeeExp we wm x == 2 ^ we - 1) && (ieeeMant we wm x == 0)

/-- Whether `x` represents a `NaN` value (`exp = 2^we - 1` and `mant ≠ 0`). -/
@[expose] def ieeeIsNaN (we wm : ℕ) (x : BitVec (we + wm + 1)) : Bool :=
  (ieeeExp we wm x == 2 ^ we - 1) && (ieeeMant we wm x != 0)

/-- Non-negative rational magnitude of a finite IEEE-754 binary word (covering zero, subnormals,
and normals with implicit leading 1 bit, `main.tex:679`). -/
@[expose] def ieeeFiniteMagRat (we wm : ℕ) (x : BitVec (we + wm + 1)) : ℚ :=
  let e := ieeeExp we wm x
  let m := ieeeMant we wm x
  let bias := ieeeBias we
  if e = 0 then
    (m : ℚ) * (2 : ℚ) ^ (1 - bias - (wm : ℤ))
  else
    ((2 ^ wm + m : ℕ) : ℚ) * (2 : ℚ) ^ ((e : ℤ) - bias - (wm : ℤ))

/-- Exact signed rational value of a finite IEEE-754 word. -/
@[expose] def ieeeToRat (we wm : ℕ) (x : BitVec (we + wm + 1)) : ℚ :=
  if x.msb then -(ieeeFiniteMagRat we wm x) else ieeeFiniteMagRat we wm x

/-- `ieeeFiniteMagRat` is always non-negative. -/
theorem ieeeFiniteMagRat_nonneg (we wm : ℕ) (x : BitVec (we + wm + 1)) :
    0 ≤ ieeeFiniteMagRat we wm x := by
  unfold ieeeFiniteMagRat
  dsimp only
  split_ifs
  · exact mul_nonneg (Nat.cast_nonneg _) (le_of_lt (zpow_pos (by norm_num) _))
  · exact mul_nonneg (Nat.cast_nonneg _) (le_of_lt (zpow_pos (by norm_num) _))

/-- `ieeeFiniteMagRat` is strictly positive iff `ieeeMagBits > 0`. -/
theorem ieeeFiniteMagRat_pos_iff (we wm : ℕ) (x : BitVec (we + wm + 1)) :
    0 < ieeeFiniteMagRat we wm x ↔ 0 < ieeeMagBits we wm x := by
  rw [ieeeMagBits_eq]
  unfold ieeeFiniteMagRat
  dsimp only
  split_ifs with he0
  · rw [he0, Nat.zero_mul, Nat.zero_add]
    have hpow : (0 : ℚ) < (2 : ℚ) ^ (1 - ieeeBias we - (wm : ℤ)) := zpow_pos (by norm_num) _
    constructor
    · intro h
      have hm : (0 : ℚ) < (ieeeMant we wm x : ℚ) := pos_of_mul_pos_left h (le_of_lt hpow)
      exact_mod_cast hm
    · intro h
      exact mul_pos (by exact_mod_cast h) hpow
  · have hpos_lhs : (0 : ℚ) < ((2 ^ wm + ieeeMant we wm x : ℕ) : ℚ) *
        (2 : ℚ) ^ ((ieeeExp we wm x : ℤ) - ieeeBias we - (wm : ℤ)) := by
      have h1 : 0 < 2 ^ wm + ieeeMant we wm x := by have := Nat.two_pow_pos wm; omega
      exact mul_pos (by exact_mod_cast h1) (zpow_pos (by norm_num) _)
    have hpos_rhs : 0 < ieeeExp we wm x * 2 ^ wm + ieeeMant we wm x := by
      have h1 : 1 ≤ ieeeExp we wm x := by omega
      have h2 := Nat.two_pow_pos wm
      have h3 : 1 * 2 ^ wm ≤ ieeeExp we wm x * 2 ^ wm := Nat.mul_le_mul_right _ h1
      omega
    exact ⟨fun _ => hpos_rhs, fun _ => hpos_lhs⟩

/-- Strict monotonicity of `ieeeFiniteMagRat` with respect to `ieeeMagBits` across all zero,
subnormal, and normal bit patterns. -/
theorem ieeeFiniteMagRat_lt_of_magBits_lt {we wm : ℕ} {x y : BitVec (we + wm + 1)}
    (hlt : ieeeMagBits we wm x < ieeeMagBits we wm y) :
    ieeeFiniteMagRat we wm x < ieeeFiniteMagRat we wm y := by
  have hlex := ieeeMagBits_lt_iff_lex.mp hlt
  have hmx := ieeeMant_lt we wm x
  have hmy := ieeeMant_lt we wm y
  have h2pos : (0 : ℚ) < 2 := by norm_num
  have h2ge1 : (1 : ℚ) ≤ 2 := by norm_num
  unfold ieeeFiniteMagRat
  dsimp only
  rcases hlex with hexp | ⟨heq, hmant⟩
  · -- Strictly larger exponent
    have hy_ne : ieeeExp we wm y ≠ 0 := by omega
    simp only [hy_ne, ↓reduceIte]
    split_ifs with hx0
    · -- `x` is zero/subnormal (`e = 0`), `y` is normal (`e ≥ 1`)
      have hm_lt : (ieeeMant we wm x : ℚ) < (2 ^ wm : ℚ) := by exact_mod_cast hmx
      have h1 : (ieeeMant we wm x : ℚ) * (2 : ℚ) ^ (1 - ieeeBias we - (wm : ℤ)) <
          (2 ^ wm : ℚ) * (2 : ℚ) ^ (1 - ieeeBias we - (wm : ℤ)) :=
        mul_lt_mul_of_pos_right hm_lt (zpow_pos h2pos _)
      have h2 : (2 ^ wm : ℚ) ≤ ((2 ^ wm + ieeeMant we wm y : ℕ) : ℚ) := by
        exact_mod_cast Nat.le_add_right (2 ^ wm) (ieeeMant we wm y)
      have h3 : (2 : ℚ) ^ (1 - ieeeBias we - (wm : ℤ)) ≤
          (2 : ℚ) ^ ((ieeeExp we wm y : ℤ) - ieeeBias we - (wm : ℤ)) :=
        zpow_le_zpow_right₀ h2ge1 (by omega)
      have h4 : (2 ^ wm : ℚ) * (2 : ℚ) ^ (1 - ieeeBias we - (wm : ℤ)) ≤
          ((2 ^ wm + ieeeMant we wm y : ℕ) : ℚ) *
            (2 : ℚ) ^ ((ieeeExp we wm y : ℤ) - ieeeBias we - (wm : ℤ)) :=
        mul_le_mul h2 h3 (le_of_lt (zpow_pos h2pos _)) (by positivity)
      linarith
    · -- Both `x` and `y` are normal with `1 ≤ e_x < e_y`
      have hmx_lt : ((2 ^ wm + ieeeMant we wm x : ℕ) : ℚ) < (2 ^ (wm + 1) : ℚ) := by
        have : 2 ^ wm + ieeeMant we wm x < 2 ^ (wm + 1) := by
          rw [Nat.pow_succ]; omega
        exact_mod_cast this
      have h1 : ((2 ^ wm + ieeeMant we wm x : ℕ) : ℚ) *
            (2 : ℚ) ^ ((ieeeExp we wm x : ℤ) - ieeeBias we - (wm : ℤ)) <
          (2 ^ (wm + 1) : ℚ) *
            (2 : ℚ) ^ ((ieeeExp we wm x : ℤ) - ieeeBias we - (wm : ℤ)) :=
        mul_lt_mul_of_pos_right hmx_lt (zpow_pos h2pos _)
      have h2 : (2 ^ (wm + 1) : ℚ) *
            (2 : ℚ) ^ ((ieeeExp we wm x : ℤ) - ieeeBias we - (wm : ℤ)) =
          (2 ^ wm : ℚ) *
            (2 : ℚ) ^ (((ieeeExp we wm x : ℤ) + 1) - ieeeBias we - (wm : ℤ)) := by
        rw [pow_succ, mul_assoc, ← zpow_one_add₀ (ne_of_gt h2pos)]
        congr 2
        omega
      have h3 : (2 ^ wm : ℚ) ≤ ((2 ^ wm + ieeeMant we wm y : ℕ) : ℚ) := by
        exact_mod_cast Nat.le_add_right (2 ^ wm) (ieeeMant we wm y)
      have h4 : (2 : ℚ) ^ (((ieeeExp we wm x : ℤ) + 1) - ieeeBias we - (wm : ℤ)) ≤
          (2 : ℚ) ^ ((ieeeExp we wm y : ℤ) - ieeeBias we - (wm : ℤ)) :=
        zpow_le_zpow_right₀ h2ge1 (by omega)
      have h5 : (2 ^ wm : ℚ) *
            (2 : ℚ) ^ (((ieeeExp we wm x : ℤ) + 1) - ieeeBias we - (wm : ℤ)) ≤
          ((2 ^ wm + ieeeMant we wm y : ℕ) : ℚ) *
            (2 : ℚ) ^ ((ieeeExp we wm y : ℤ) - ieeeBias we - (wm : ℤ)) :=
        mul_le_mul h3 h4 (le_of_lt (zpow_pos h2pos _)) (by positivity)
      linarith
  · -- Equal exponents, strictly larger mantissa
    rw [heq]
    split_ifs
    · have hm : (ieeeMant we wm x : ℚ) < (ieeeMant we wm y : ℚ) := by exact_mod_cast hmant
      exact mul_lt_mul_of_pos_right hm (zpow_pos h2pos _)
    · have hm : ((2 ^ wm + ieeeMant we wm x : ℕ) : ℚ) <
          ((2 ^ wm + ieeeMant we wm y : ℕ) : ℚ) := by
        exact_mod_cast Nat.add_lt_add_left hmant (2 ^ wm)
      exact mul_lt_mul_of_pos_right hm (zpow_pos h2pos _)

/-- Exact equivalence between rational magnitude ordering and `ieeeMagBits` ordering. -/
theorem ieeeFiniteMagRat_lt_iff_magBits_lt {we wm : ℕ} {x y : BitVec (we + wm + 1)} :
    ieeeFiniteMagRat we wm x < ieeeFiniteMagRat we wm y ↔
      ieeeMagBits we wm x < ieeeMagBits we wm y := by
  constructor
  · intro hlt
    by_contra hge
    have hle : ieeeMagBits we wm y ≤ ieeeMagBits we wm x := Nat.le_of_not_lt hge
    rcases Nat.eq_or_lt_of_le hle with heq | hgt
    · have hsame : ieeeExp we wm x = ieeeExp we wm y ∧ ieeeMant we wm x = ieeeMant we wm y := by
        have hmx := ieeeMant_lt we wm x
        have hmy := ieeeMant_lt we wm y
        rw [ieeeMagBits_eq, ieeeMagBits_eq] at heq
        have he : ieeeExp we wm y = ieeeExp we wm x := by
          by_contra hne
          rcases Nat.lt_or_gt_of_ne hne with h1 | h2
          · have hm : (ieeeExp we wm y + 1) * 2 ^ wm ≤ ieeeExp we wm x * 2 ^ wm :=
              Nat.mul_le_mul_right _ h1
            rw [Nat.add_mul, Nat.one_mul] at hm; omega
          · have hm : (ieeeExp we wm x + 1) * 2 ^ wm ≤ ieeeExp we wm y * 2 ^ wm :=
              Nat.mul_le_mul_right _ h2
            rw [Nat.add_mul, Nat.one_mul] at hm; omega
        exact ⟨he.symm, by rw [he] at heq; omega⟩
      have hrat_eq : ieeeFiniteMagRat we wm x = ieeeFiniteMagRat we wm y := by
        unfold ieeeFiniteMagRat; rw [hsame.1, hsame.2]
      linarith
    · exact not_lt_of_gt (ieeeFiniteMagRat_lt_of_magBits_lt hgt) hlt
  · exact ieeeFiniteMagRat_lt_of_magBits_lt

/-- Semantic IEEE-754 value decoded from a binary floating-point word. -/
inductive IEEE754Value where
  /-- Negative `NaN` with nonzero mantissa payload. -/
  | negNaN (payload : ℕ)
  /-- Negative infinity (`-∞`). -/
  | negInf
  /-- Finite rational value, with `negZero = true` distinguishing `-0` from `+0`. -/
  | finite (val : ℚ) (negZero : Bool)
  /-- Positive infinity (`+∞`). -/
  | posInf
  /-- Positive `NaN` with nonzero mantissa payload. -/
  | posNaN (payload : ℕ)
deriving DecidableEq

/-- IEEE 754-2008 §5.10 `totalOrder` relation on decoded semantic `IEEE754Value`s:
`-NaN (descending payload) < -∞ < negative finites < -0 < +0 < positive finites < +∞ <
+NaN (ascending payload)`. -/
@[expose] def IEEE754Value.le : IEEE754Value → IEEE754Value → Prop
  | .negNaN p₁, .negNaN p₂ => p₂ ≤ p₁
  | .negNaN _, _ => True
  | .negInf, .negNaN _ => False
  | .negInf, _ => True
  | .finite _ _, .negNaN _ => False
  | .finite _ _, .negInf => False
  | .finite q₁ z₁, .finite q₂ z₂ => q₁ < q₂ ∨ (q₁ = q₂ ∧ (z₂ = true → z₁ = true))
  | .finite _ _, .posInf => True
  | .finite _ _, .posNaN _ => True
  | .posInf, .posInf => True
  | .posInf, .posNaN _ => True
  | .posInf, _ => False
  | .posNaN p₁, .posNaN p₂ => p₁ ≤ p₂
  | .posNaN _, _ => False

/-- Strict IEEE 754-2008 `totalOrder` relation (`u.le v ∧ ¬ v.le u`). -/
@[expose] def IEEE754Value.lt (u v : IEEE754Value) : Prop :=
  u.le v ∧ ¬ v.le u

/-- Decode an IEEE-754 bit vector `x : BitVec (we + wm + 1)` into its semantic `IEEE754Value`. -/
@[expose] def ieeeDecode (we wm : ℕ) (x : BitVec (we + wm + 1)) : IEEE754Value :=
  let e := ieeeExp we wm x
  let m := ieeeMant we wm x
  if e = 2 ^ we - 1 then
    if m = 0 then
      if x.msb then .negInf else .posInf
    else
      if x.msb then .negNaN m else .posNaN m
  else
    .finite (ieeeToRat we wm x) (x.msb && (e == 0) && (m == 0))

/-- Semantic IEEE 754-2008 `totalOrder` relation on raw IEEE-754 bit vectors. -/
@[expose] def ieeeTotalLe (we wm : ℕ) (x y : BitVec (we + wm + 1)) : Prop :=
  (ieeeDecode we wm x).le (ieeeDecode we wm y)

/-- Strict semantic IEEE 754-2008 `totalOrder` relation on raw IEEE-754 bit vectors. -/
@[expose] def ieeeTotalLt (we wm : ℕ) (x y : BitVec (we + wm + 1)) : Prop :=
  (ieeeDecode we wm x).lt (ieeeDecode we wm y)

/-- **Fundamental IEEE-754 bit-order theorem**: for every exponent width `we ≥ 1` and mantissa
width `wm : ℕ`, the semantic IEEE 754-2008 `totalOrder` `ieeeTotalLe we wm x y` holds if and only
if `(x, y)` satisfies sign-magnitude bit ordering:
- `x.msb = true` and `y.msb = false`, or
- both negative (`msb = true`) with `y.toNat ≤ x.toNat`, or
- both non-negative (`msb = false`) with `x.toNat ≤ y.toNat`. -/
theorem ieeeTotalLe_iff_signMagBitOrder {we wm : ℕ} (hwe : 1 ≤ we)
    (x y : BitVec (we + wm + 1)) :
    ieeeTotalLe we wm x y ↔
      (x.msb = true ∧ y.msb = false) ∨
      (x.msb = true ∧ y.msb = true ∧ y.toNat ≤ x.toNat) ∨
      (x.msb = false ∧ y.msb = false ∧ x.toNat ≤ y.toNat) := by
  have hmax_pos : 1 ≤ 2 ^ we - 1 := by
    have : 2 ≤ 2 ^ we := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ we := Nat.pow_le_pow_right (by omega) hwe
    omega
  have hex := ieeeExp_lt we wm x
  have hey := ieeeExp_lt we wm y
  have hmx := ieeeMant_lt we wm x
  have hmy := ieeeMant_lt we wm y
  unfold ieeeTotalLe ieeeDecode
  dsimp only
  cases hxmsb : x.msb <;> cases hymsb : y.msb
  · -- Both non-negative (`x.msb = false, y.msb = false`)
    simp only [Bool.false_eq_true, ↓reduceIte, false_and, true_and, false_or, and_self]
    rw [← ieeeMagBits_le_iff_toNat_le_of_msb_eq (by rw [hxmsb, hymsb])]
    by_cases hxe : ieeeExp we wm x = 2 ^ we - 1
    · by_cases hxm : ieeeMant we wm x = 0
      · by_cases hye : ieeeExp we wm y = 2 ^ we - 1
        · by_cases hym : ieeeMant we wm y = 0
          · simp [hxe, hxm, hye, hym, IEEE754Value.le, ieeeMagBits_eq]
          · simp [hxe, hxm, hye, hym, IEEE754Value.le, ieeeMagBits_eq]
        · simp only [hxe, hxm, hye, ↓reduceIte, IEEE754Value.le, false_iff, not_le]
          exact ieeeMagBits_lt_iff_lex.mpr (Or.inl (by omega))
      · by_cases hye : ieeeExp we wm y = 2 ^ we - 1
        · by_cases hym : ieeeMant we wm y = 0
          · simp only [hxe, hxm, hye, hym, ↓reduceIte, IEEE754Value.le, false_iff, not_le]
            exact ieeeMagBits_lt_iff_lex.mpr (Or.inr ⟨by rw [hxe, hye], by omega⟩)
          · simp only [hxe, hxm, hye, hym, ↓reduceIte, IEEE754Value.le, ieeeMagBits_eq]
            omega
        · simp only [hxe, hxm, hye, ↓reduceIte, IEEE754Value.le, false_iff, not_le]
          exact ieeeMagBits_lt_iff_lex.mpr (Or.inl (by omega))
    · by_cases hye : ieeeExp we wm y = 2 ^ we - 1
      · by_cases hym : ieeeMant we wm y = 0
        · simp only [hxe, hye, hym, ↓reduceIte, IEEE754Value.le, true_iff]
          exact Nat.le_of_lt (ieeeMagBits_lt_iff_lex.mpr (Or.inl (by omega)))
        · simp only [hxe, hye, hym, ↓reduceIte, IEEE754Value.le, true_iff]
          exact Nat.le_of_lt (ieeeMagBits_lt_iff_lex.mpr (Or.inl (by omega)))
      · simp only [hxe, hye, ↓reduceIte, IEEE754Value.le, Bool.false_and, Bool.false_eq_true,
          imp_self, and_true, ieeeToRat, hxmsb, hymsb]
        rw [← le_iff_lt_or_eq, ← not_lt, ← not_lt, ieeeFiniteMagRat_lt_iff_magBits_lt]
  · -- `x` non-negative (`false`), `y` negative (`true`): always false!
    simp only [Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte, false_and,
      and_false, or_self, iff_false]
    by_cases hxe : ieeeExp we wm x = 2 ^ we - 1 <;>
    by_cases hye : ieeeExp we wm y = 2 ^ we - 1
    · by_cases hxm : ieeeMant we wm x = 0 <;> by_cases hym : ieeeMant we wm y = 0 <;>
        simp [hxe, hye, hxm, hym, IEEE754Value.le]
    · by_cases hxm : ieeeMant we wm x = 0 <;> simp [hxe, hye, hxm, IEEE754Value.le]
    · by_cases hym : ieeeMant we wm y = 0 <;> simp [hxe, hye, hym, IEEE754Value.le]
    · simp only [hxe, hye, ↓reduceIte, IEEE754Value.le, Bool.false_and, Bool.true_and,
        Bool.false_eq_true, ieeeToRat, hxmsb, hymsb, not_or]
      have hxnn := ieeeFiniteMagRat_nonneg we wm x
      have hynn := ieeeFiniteMagRat_nonneg we wm y
      refine ⟨by linarith, ?_⟩
      rintro ⟨heq, hnegz⟩
      have hy0 : ieeeFiniteMagRat we wm y = 0 := by linarith
      have hy_mag0 : ieeeMagBits we wm y = 0 := by
        by_contra hne
        have hpos := (ieeeFiniteMagRat_pos_iff we wm y).mpr (Nat.pos_of_ne_zero hne)
        linarith
      rw [ieeeMagBits_eq] at hy_mag0
      have hye0 : ieeeExp we wm y = 0 := by
        by_contra hne
        have h1 : 1 ≤ ieeeExp we wm y := Nat.pos_of_ne_zero hne
        have h2 := Nat.two_pow_pos wm
        have h3 : 1 * 2 ^ wm ≤ ieeeExp we wm y * 2 ^ wm := Nat.mul_le_mul_right _ h1
        omega
      have hym0 : ieeeMant we wm y = 0 := by omega
      have htz : ((ieeeExp we wm y == 0) && (ieeeMant we wm y == 0)) = true := by
        simp [hye0, hym0]
      exact hnegz htz
  · -- `x` negative (`true`), `y` non-negative (`false`): always true!
    simp only [Bool.false_eq_true, ↓reduceIte, and_self, true_or, iff_true]
    by_cases hxe : ieeeExp we wm x = 2 ^ we - 1 <;>
    by_cases hye : ieeeExp we wm y = 2 ^ we - 1
    · by_cases hxm : ieeeMant we wm x = 0 <;> by_cases hym : ieeeMant we wm y = 0 <;>
        simp [hxe, hye, hxm, hym, IEEE754Value.le]
    · by_cases hxm : ieeeMant we wm x = 0 <;> simp [hxe, hye, hxm, IEEE754Value.le]
    · by_cases hym : ieeeMant we wm y = 0 <;> simp [hxe, hye, hym, IEEE754Value.le]
    · simp only [hxe, hye, ↓reduceIte, IEEE754Value.le, Bool.false_and, Bool.false_eq_true,
        IsEmpty.forall_iff, and_true, ieeeToRat, hxmsb, hymsb]
      have hxnn := ieeeFiniteMagRat_nonneg we wm x
      have hynn := ieeeFiniteMagRat_nonneg we wm y
      rw [← le_iff_lt_or_eq]
      linarith
  · -- Both negative (`x.msb = true, y.msb = true`)
    simp only [↓reduceIte, Bool.true_eq_false, false_and, and_false, false_or, true_and,
      or_false]
    rw [← ieeeMagBits_le_iff_toNat_le_of_msb_eq (by rw [hymsb, hxmsb])]
    by_cases hxe : ieeeExp we wm x = 2 ^ we - 1
    · by_cases hxm : ieeeMant we wm x = 0
      · by_cases hye : ieeeExp we wm y = 2 ^ we - 1
        · by_cases hym : ieeeMant we wm y = 0
          · simp [hxe, hxm, hye, hym, IEEE754Value.le, ieeeMagBits_eq]
          · simp only [hxe, hxm, hye, hym, ↓reduceIte, IEEE754Value.le, false_iff, not_le]
            exact ieeeMagBits_lt_iff_lex (x := x) (y := y) |>.mpr (Or.inr ⟨by omega, by omega⟩)
        · simp only [hxe, hxm, hye, ↓reduceIte, IEEE754Value.le, true_iff]
          exact Nat.le_of_lt (ieeeMagBits_lt_iff_lex (x := y) (y := x) |>.mpr (Or.inl (by omega)))
      · by_cases hye : ieeeExp we wm y = 2 ^ we - 1
        · by_cases hym : ieeeMant we wm y = 0
          · simp [hxe, hxm, hye, hym, IEEE754Value.le, ieeeMagBits_eq]
          · simp only [hxe, hxm, hye, hym, ↓reduceIte, IEEE754Value.le, ieeeMagBits_eq]
            constructor <;> omega
        · simp only [hxe, hxm, hye, ↓reduceIte, IEEE754Value.le, true_iff]
          exact Nat.le_of_lt (ieeeMagBits_lt_iff_lex (x := y) (y := x) |>.mpr (Or.inl (by omega)))
    · by_cases hye : ieeeExp we wm y = 2 ^ we - 1
      · by_cases hym : ieeeMant we wm y = 0
        · simp only [hxe, hye, hym, ↓reduceIte, IEEE754Value.le, false_iff, not_le]
          exact ieeeMagBits_lt_iff_lex (x := x) (y := y) |>.mpr (Or.inl (by omega))
        · simp only [hxe, hye, hym, ↓reduceIte, IEEE754Value.le, false_iff, not_le]
          exact ieeeMagBits_lt_iff_lex (x := x) (y := y) |>.mpr (Or.inl (by omega))
      · simp only [hxe, hye, ↓reduceIte, IEEE754Value.le, Bool.true_and, ieeeToRat, hxmsb, hymsb]
        have hneg_imp : (-ieeeFiniteMagRat we wm x = -ieeeFiniteMagRat we wm y →
            ((ieeeExp we wm y == 0) && (ieeeMant we wm y == 0)) = true →
            ((ieeeExp we wm x == 0) && (ieeeMant we wm x == 0)) = true) := by
          intro heq hye0
          have hmag_eq : ieeeFiniteMagRat we wm x = ieeeFiniteMagRat we wm y := by linarith
          have hye_z : ieeeExp we wm y = 0 ∧ ieeeMant we wm y = 0 := by
            simpa [Bool.and_eq_true, beq_iff_eq] using hye0
          have hy_mag : ieeeMagBits we wm y = 0 := by
            rw [ieeeMagBits_eq, hye_z.1, hye_z.2]; simp
          have hx_mag : ieeeMagBits we wm x = 0 := by
            by_contra hne
            have hlt := ieeeFiniteMagRat_lt_of_magBits_lt (x := y) (y := x) (by omega)
            linarith
          rw [ieeeMagBits_eq] at hx_mag
          have hxe0 : ieeeExp we wm x = 0 := by
            by_contra hne
            have h1 : 1 ≤ ieeeExp we wm x := Nat.pos_of_ne_zero hne
            have h2 := Nat.two_pow_pos wm
            have h3 : 1 * 2 ^ wm ≤ ieeeExp we wm x * 2 ^ wm := Nat.mul_le_mul_right _ h1
            omega
          have hxm0 : ieeeMant we wm x = 0 := by omega
          simp [hxe0, hxm0]
        constructor
        · rintro (hlt | ⟨heq, _⟩)
          · have hgt : ieeeFiniteMagRat we wm y < ieeeFiniteMagRat we wm x := by linarith
            exact Nat.le_of_lt (ieeeFiniteMagRat_lt_iff_magBits_lt.mp hgt)
          · have hmag_eq : ieeeFiniteMagRat we wm x = ieeeFiniteMagRat we wm y := by linarith
            by_contra hgt
            have hlt := ieeeFiniteMagRat_lt_of_magBits_lt (Nat.lt_of_not_ge hgt)
            linarith
        · intro hle
          rcases Nat.eq_or_lt_of_le hle with heq | hlt
          · right
            have hrat_eq : ieeeFiniteMagRat we wm x = ieeeFiniteMagRat we wm y := by
              by_contra hne
              rcases lt_or_gt_of_ne hne with h1 | h2
              · have := ieeeFiniteMagRat_lt_iff_magBits_lt.mp h1; omega
              · have := ieeeFiniteMagRat_lt_iff_magBits_lt.mp h2; omega
            exact ⟨by linarith, hneg_imp (by linarith)⟩
          · left
            have := ieeeFiniteMagRat_lt_of_magBits_lt hlt
            linarith

/-- On finite IEEE-754 words, `ieeeTotalLe` implies exact rational order `ieeeToRat x ≤ y`. -/
theorem ieeeTotalLe_toRat_le {we wm : ℕ} {x y : BitVec (we + wm + 1)}
    (hx : ieeeIsFinite we wm x = true) (hy : ieeeIsFinite we wm y = true)
    (hle : ieeeTotalLe we wm x y) :
    ieeeToRat we wm x ≤ ieeeToRat we wm y := by
  have hxe : ieeeExp we wm x ≠ 2 ^ we - 1 := by
    have : ieeeExp we wm x < 2 ^ we - 1 := by simpa [ieeeIsFinite] using hx
    omega
  have hye : ieeeExp we wm y ≠ 2 ^ we - 1 := by
    have : ieeeExp we wm y < 2 ^ we - 1 := by simpa [ieeeIsFinite] using hy
    omega
  unfold ieeeTotalLe ieeeDecode at hle
  simp only [hxe, hye, ↓reduceIte, IEEE754Value.le] at hle
  rcases hle with hlt | ⟨heq, _⟩
  · exact le_of_lt hlt
  · exact le_of_eq heq

/-- Verification of the four IEEE-754 special-value ordering properties (`main.tex:683-689`):
1. `+∞` is strictly greater than every element that is neither `+∞` nor `NaN`.
2. `-∞` is strictly less than every element that is neither `-∞` nor `NaN`.
3. `NaN` values lie strictly at the extremities (`-NaN < -∞` and `+∞ < +NaN`), ordered by
   mantissa payload.
4. `-0 < +0`, every strictly negative non-NaN value lies `< -0`, and every strictly positive
   non-NaN value lies `> +0`. -/
theorem ieee754_special_values_order {we wm : ℕ} (hwe : 1 ≤ we) :
    let posInf : BitVec (we + wm + 1) := BitVec.ofNat _ ((2 ^ we - 1) * 2 ^ wm)
    let negInf : BitVec (we + wm + 1) := BitVec.ofNat _ (2 ^ (we + wm) + (2 ^ we - 1) * 2 ^ wm)
    let posZero : BitVec (we + wm + 1) := 0
    let negZero : BitVec (we + wm + 1) := (1 : BitVec (we + wm + 1)) <<< (we + wm)
    (∀ x, ieeeIsPosInf we wm x = false → ieeeIsNaN we wm x = false →
      ieeeTotalLt we wm x posInf) ∧
    (∀ x, ieeeIsNegInf we wm x = false → ieeeIsNaN we wm x = false →
      ieeeTotalLt we wm negInf x) ∧
    (∀ x, ieeeIsNaN we wm x = true →
      (x.msb = true ∧ ieeeTotalLt we wm x negInf) ∨
      (x.msb = false ∧ ieeeTotalLt we wm posInf x)) ∧
    ieeeTotalLt we wm negZero posZero ∧
    (∀ x, x.msb = true → ieeeIsNaN we wm x = false → ieeeIsNegZero we wm x = false →
      ieeeTotalLt we wm x negZero) ∧
    (∀ x, x.msb = false → ieeeIsNaN we wm x = false → ieeeIsPosZero we wm x = false →
      ieeeTotalLt we wm posZero x) := by
  have hmax_pos : 1 ≤ 2 ^ we - 1 := by
    have : 2 ≤ 2 ^ we := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ we := Nat.pow_le_pow_right (by omega) hwe
    omega
  have h2pow_add : 2 ^ (we + wm) = 2 ^ we * 2 ^ wm := Nat.pow_add 2 we wm
  have h2pow_succ : 2 ^ (we + wm + 1) = 2 ^ (we + wm) * 2 := Nat.pow_succ 2 (we + wm)
  have hposInf_lt : (2 ^ we - 1) * 2 ^ wm < 2 ^ (we + wm) := by
    rw [h2pow_add]
    exact Nat.mul_lt_mul_of_pos_right (by omega) (Nat.two_pow_pos wm)
  have hnegInf_lt : 2 ^ (we + wm) + (2 ^ we - 1) * 2 ^ wm < 2 ^ (we + wm + 1) := by
    rw [h2pow_succ]; omega
  set posInf : BitVec (we + wm + 1) := BitVec.ofNat _ ((2 ^ we - 1) * 2 ^ wm)
  set negInf : BitVec (we + wm + 1) := BitVec.ofNat _ (2 ^ (we + wm) + (2 ^ we - 1) * 2 ^ wm)
  set posZero : BitVec (we + wm + 1) := 0
  set negZero : BitVec (we + wm + 1) := (1 : BitVec (we + wm + 1)) <<< (we + wm)
  have hposInf_nat : posInf.toNat = (2 ^ we - 1) * 2 ^ wm := by
    simp [posInf, Nat.mod_eq_of_lt (show (2 ^ we - 1) * 2 ^ wm < 2 ^ (we + wm + 1) by omega)]
  have hnegInf_nat : negInf.toNat = 2 ^ (we + wm) + (2 ^ we - 1) * 2 ^ wm := by
    simp [negInf, Nat.mod_eq_of_lt hnegInf_lt]
  have hposZero_nat : posZero.toNat = 0 := rfl
  have hnegZero_nat : negZero.toNat = 2 ^ (we + wm) :=
    bitVec_one_shiftLeft_toNat (by omega)
  have hposInf_msb : posInf.msb = false := by
    have h := bitVec_toNat_eq_sign_add_magBits we wm posInf
    rw [hposInf_nat] at h
    cases hm : posInf.msb
    · rfl
    · rw [hm] at h; simp only [↓reduceIte] at h; omega
  have hnegInf_msb : negInf.msb = true := by
    have h := bitVec_toNat_eq_sign_add_magBits we wm negInf
    rw [hnegInf_nat] at h
    have hmlt : ieeeMagBits we wm negInf < 2 ^ (we + wm) := Nat.mod_lt _ (Nat.two_pow_pos _)
    cases hm : negInf.msb
    · rw [hm] at h; simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add] at h; omega
    · rfl
  have hposZero_msb : posZero.msb = false := by
    have h := bitVec_toNat_eq_sign_add_magBits we wm posZero
    rw [hposZero_nat] at h
    have hpos := Nat.two_pow_pos (we + wm)
    cases hm : posZero.msb
    · rfl
    · rw [hm] at h; simp only [↓reduceIte] at h; omega
  have hnegZero_msb : negZero.msb = true := by
    have h := bitVec_toNat_eq_sign_add_magBits we wm negZero
    rw [hnegZero_nat] at h
    have hmlt : ieeeMagBits we wm negZero < 2 ^ (we + wm) := Nat.mod_lt _ (Nat.two_pow_pos _)
    cases hm : negZero.msb
    · rw [hm] at h; simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add] at h; omega
    · rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- 1. `+∞` strictly greater than every non-`{+∞, NaN}` element
    intro x hnotInf hnotNaN
    change ieeeTotalLe we wm x posInf ∧ ¬ ieeeTotalLe we wm posInf x
    rw [ieeeTotalLe_iff_signMagBitOrder hwe, ieeeTotalLe_iff_signMagBitOrder hwe, hposInf_msb]
    cases hx : x.msb
    · have hex := ieeeExp_lt we wm x
      have hmx := ieeeMant_lt we wm x
      have hlt_exp : ieeeExp we wm x < 2 ^ we - 1 := by
        by_contra hge
        have heq : ieeeExp we wm x = 2 ^ we - 1 := by omega
        by_cases hm0 : ieeeMant we wm x = 0
        · simp [ieeeIsPosInf, hx, heq, hm0] at hnotInf
        · simp [ieeeIsNaN, heq, hm0] at hnotNaN
      have hxnat : x.toNat < (2 ^ we - 1) * 2 ^ wm := by
        have hx1 := bitVec_toNat_eq_sign_add_magBits we wm x
        rw [hx] at hx1
        simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add, ieeeMagBits_eq] at hx1
        have hmul : (ieeeExp we wm x + 1) * 2 ^ wm ≤ (2 ^ we - 1) * 2 ^ wm :=
          Nat.mul_le_mul_right _ hlt_exp
        rw [Nat.add_mul, Nat.one_mul] at hmul
        omega
      rw [hposInf_nat]
      constructor
      · right; right; exact ⟨rfl, rfl, Nat.le_of_lt hxnat⟩
      · rintro (⟨h, _⟩ | ⟨h, _, _⟩ | ⟨_, _, hle⟩)
        · exact Bool.noConfusion h
        · exact Bool.noConfusion h
        · omega
    · constructor
      · left; exact ⟨rfl, rfl⟩
      · rintro (⟨h, _⟩ | ⟨h, _, _⟩ | ⟨_, h, _⟩)
        · exact Bool.noConfusion h
        · exact Bool.noConfusion h
        · exact Bool.noConfusion h
  · -- 2. `-∞` strictly less than every non-`{-∞, NaN}` element
    intro x hnotInf hnotNaN
    change ieeeTotalLe we wm negInf x ∧ ¬ ieeeTotalLe we wm x negInf
    rw [ieeeTotalLe_iff_signMagBitOrder hwe, ieeeTotalLe_iff_signMagBitOrder hwe, hnegInf_msb]
    cases hx : x.msb
    · constructor
      · left; exact ⟨rfl, rfl⟩
      · rintro (⟨h, _⟩ | ⟨h, _, _⟩ | ⟨_, h, _⟩)
        · exact Bool.noConfusion h
        · exact Bool.noConfusion h
        · exact Bool.noConfusion h
    · have hex := ieeeExp_lt we wm x
      have hmx := ieeeMant_lt we wm x
      have hlt_exp : ieeeExp we wm x < 2 ^ we - 1 := by
        by_contra hge
        have heq : ieeeExp we wm x = 2 ^ we - 1 := by omega
        by_cases hm0 : ieeeMant we wm x = 0
        · simp [ieeeIsNegInf, hx, heq, hm0] at hnotInf
        · simp [ieeeIsNaN, heq, hm0] at hnotNaN
      have hxnat : x.toNat < 2 ^ (we + wm) + (2 ^ we - 1) * 2 ^ wm := by
        have hx1 := bitVec_toNat_eq_sign_add_magBits we wm x
        rw [hx] at hx1
        simp only [↓reduceIte, ieeeMagBits_eq] at hx1
        have hmul : (ieeeExp we wm x + 1) * 2 ^ wm ≤ (2 ^ we - 1) * 2 ^ wm :=
          Nat.mul_le_mul_right _ hlt_exp
        rw [Nat.add_mul, Nat.one_mul] at hmul
        omega
      rw [hnegInf_nat]
      constructor
      · right; left; exact ⟨rfl, rfl, Nat.le_of_lt hxnat⟩
      · rintro (⟨_, h⟩ | ⟨_, _, hle⟩ | ⟨h, _, _⟩)
        · exact Bool.noConfusion h
        · omega
        · exact Bool.noConfusion h
  · -- 3. `NaN` values sit strictly at the extremities
    intro x hNaN
    have hparts : ieeeExp we wm x = 2 ^ we - 1 ∧ ieeeMant we wm x ≠ 0 := by
      simpa [ieeeIsNaN, Bool.and_eq_true, beq_iff_eq, bne_iff_ne] using hNaN
    cases hx : x.msb
    · right
      refine ⟨rfl, ?_⟩
      change ieeeTotalLe we wm posInf x ∧ ¬ ieeeTotalLe we wm x posInf
      rw [ieeeTotalLe_iff_signMagBitOrder hwe, ieeeTotalLe_iff_signMagBitOrder hwe,
        hposInf_msb, hx, hposInf_nat]
      have hxnat : x.toNat = (2 ^ we - 1) * 2 ^ wm + ieeeMant we wm x := by
        have hx1 := bitVec_toNat_eq_sign_add_magBits we wm x
        rw [hx] at hx1
        simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add, ieeeMagBits_eq, hparts.1] at hx1
        exact hx1
      have hgt : (2 ^ we - 1) * 2 ^ wm < x.toNat := by omega
      constructor
      · right; right; exact ⟨rfl, rfl, Nat.le_of_lt hgt⟩
      · rintro (⟨h, _⟩ | ⟨h, _, _⟩ | ⟨_, _, hle⟩)
        · exact Bool.noConfusion h
        · exact Bool.noConfusion h
        · omega
    · left
      refine ⟨rfl, ?_⟩
      change ieeeTotalLe we wm x negInf ∧ ¬ ieeeTotalLe we wm negInf x
      rw [ieeeTotalLe_iff_signMagBitOrder hwe, ieeeTotalLe_iff_signMagBitOrder hwe,
        hnegInf_msb, hx, hnegInf_nat]
      have hxnat : x.toNat = 2 ^ (we + wm) + (2 ^ we - 1) * 2 ^ wm + ieeeMant we wm x := by
        have hx1 := bitVec_toNat_eq_sign_add_magBits we wm x
        rw [hx] at hx1
        simp only [↓reduceIte, ieeeMagBits_eq, hparts.1] at hx1
        omega
      have hgt : 2 ^ (we + wm) + (2 ^ we - 1) * 2 ^ wm < x.toNat := by omega
      constructor
      · right; left; exact ⟨rfl, rfl, Nat.le_of_lt hgt⟩
      · rintro (⟨_, h⟩ | ⟨_, _, hle⟩ | ⟨h, _, _⟩)
        · exact Bool.noConfusion h
        · omega
        · exact Bool.noConfusion h
  · -- 4a. `-0 < +0`
    change ieeeTotalLe we wm negZero posZero ∧ ¬ ieeeTotalLe we wm posZero negZero
    rw [ieeeTotalLe_iff_signMagBitOrder hwe, ieeeTotalLe_iff_signMagBitOrder hwe,
      hnegZero_msb, hposZero_msb]
    constructor
    · left; exact ⟨rfl, rfl⟩
    · rintro (⟨h, _⟩ | ⟨h, _, _⟩ | ⟨_, h, _⟩)
      · exact Bool.noConfusion h
      · exact Bool.noConfusion h
      · exact Bool.noConfusion h
  · -- 4b. Every strictly negative non-NaN value `< -0`
    intro x hxmsb _ hnotNZ
    change ieeeTotalLe we wm x negZero ∧ ¬ ieeeTotalLe we wm negZero x
    rw [ieeeTotalLe_iff_signMagBitOrder hwe, ieeeTotalLe_iff_signMagBitOrder hwe,
      hxmsb, hnegZero_msb, hnegZero_nat]
    have hmag_pos : 0 < ieeeMagBits we wm x := by
      by_contra h0
      have hz : ieeeMagBits we wm x = 0 := by omega
      rw [ieeeMagBits_eq] at hz
      have he0 : ieeeExp we wm x = 0 := by
        by_contra hne
        have h1 : 1 ≤ ieeeExp we wm x := Nat.pos_of_ne_zero hne
        have h2 := Nat.two_pow_pos wm
        have h3 : 1 * 2 ^ wm ≤ ieeeExp we wm x * 2 ^ wm := Nat.mul_le_mul_right _ h1
        omega
      have hm0 : ieeeMant we wm x = 0 := by omega
      simp [ieeeIsNegZero, hxmsb, he0, hm0] at hnotNZ
    have hxgt : 2 ^ (we + wm) < x.toNat := by
      have hx1 := bitVec_toNat_eq_sign_add_magBits we wm x
      rw [hxmsb] at hx1; simp only [↓reduceIte] at hx1; omega
    constructor
    · right; left; exact ⟨rfl, rfl, Nat.le_of_lt hxgt⟩
    · rintro (⟨_, h⟩ | ⟨_, _, hle⟩ | ⟨h, _, _⟩)
      · exact Bool.noConfusion h
      · omega
      · exact Bool.noConfusion h
  · -- 4c. Every strictly positive non-NaN value `> +0`
    intro x hxmsb _ hnotPZ
    change ieeeTotalLe we wm posZero x ∧ ¬ ieeeTotalLe we wm x posZero
    rw [ieeeTotalLe_iff_signMagBitOrder hwe, ieeeTotalLe_iff_signMagBitOrder hwe,
      hxmsb, hposZero_msb, hposZero_nat]
    have hmag_pos : 0 < ieeeMagBits we wm x := by
      by_contra h0
      have hz : ieeeMagBits we wm x = 0 := by omega
      rw [ieeeMagBits_eq] at hz
      have he0 : ieeeExp we wm x = 0 := by
        by_contra hne
        have h1 : 1 ≤ ieeeExp we wm x := Nat.pos_of_ne_zero hne
        have h2 := Nat.two_pow_pos wm
        have h3 : 1 * 2 ^ wm ≤ ieeeExp we wm x * 2 ^ wm := Nat.mul_le_mul_right _ h1
        omega
      have hm0 : ieeeMant we wm x = 0 := by omega
      simp [ieeeIsPosZero, hxmsb, he0, hm0] at hnotPZ
    have hxgt : 0 < x.toNat := by
      have hx1 := bitVec_toNat_eq_sign_add_magBits we wm x
      rw [hxmsb] at hx1; simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add] at hx1; omega
    constructor
    · right; right; exact ⟨rfl, rfl, Nat.le_of_lt hxgt⟩
    · rintro (⟨h, _⟩ | ⟨h, _, _⟩ | ⟨_, _, hle⟩)
      · exact Bool.noConfusion h
      · exact Bool.noConfusion h
      · omega

/-- Fuel-indexed core of Algorithm 5 (`alg:bsort-f`, `main.tex:604-642`). -/
@[expose] def bsortFFuel {we wm : ℕ} :
    ℕ → Array (BitVec (we + wm + 1)) → BitVec (we + wm + 1) → ℕ → ℕ → Bool →
    Array (BitVec (we + wm + 1))
  | 0, a, _, _, _, _ => a
  | fuel + 1, a, m, ps, pe, asc =>
    let res := singlePassBSort a m ps pe asc
    let m' := m >>> 1
    if m == ((1 : BitVec (we + wm + 1)) <<< wm) then
      let a₁ := binaryQuickSort res.1 m' ps res.2 asc
      binaryQuickSort a₁ m' res.2 pe asc
    else if m' == 0 then
      res.1
    else
      let a₁ := bsortFFuel fuel res.1 m' ps res.2 asc
      bsortFFuel fuel a₁ m' res.2 pe asc

/-- Algorithm 5 (`alg:bsort-f`, `main.tex:604-642`): sort floating-point slice `[ps, pe)` by
exponent bits down to `1 <<< wm`, then hand off the mantissa bits to `binaryQuickSort`. -/
@[expose] def bsortF {we wm : ℕ} (a : Array (BitVec (we + wm + 1))) (m : BitVec (we + wm + 1))
    (ps pe : ℕ) (asc : Bool) : Array (BitVec (we + wm + 1)) :=
  bsortFFuel (we + wm + 1) a m ps pe asc

/-- Fuel-indexed early-exit variant of Algorithm 5 (`bsortF`). -/
@[expose] def bsortFPrunedFuel {we wm : ℕ} :
    ℕ → Array (BitVec (we + wm + 1)) → BitVec (we + wm + 1) → ℕ → ℕ → Bool →
    Array (BitVec (we + wm + 1))
  | 0, a, _, _, _, _ => a
  | fuel + 1, a, m, ps, pe, asc =>
    if pe ≤ ps + 1 then
      a
    else
      let res := singlePassBSort a m ps pe asc
      let m' := m >>> 1
      if m == ((1 : BitVec (we + wm + 1)) <<< wm) then
        let a₁ := binaryQuickSortPruned res.1 m' ps res.2 asc
        binaryQuickSortPruned a₁ m' res.2 pe asc
      else if m' == 0 then
        res.1
      else
        let a₁ := bsortFPrunedFuel fuel res.1 m' ps res.2 asc
        bsortFPrunedFuel fuel a₁ m' res.2 pe asc

/-- Early-exit variant of Algorithm 5 (`bsortF`). -/
@[expose] def bsortFPruned {we wm : ℕ} (a : Array (BitVec (we + wm + 1)))
    (m : BitVec (we + wm + 1)) (ps pe : ℕ) (asc : Bool) : Array (BitVec (we + wm + 1)) :=
  bsortFPrunedFuel (we + wm + 1) a m ps pe asc

/-- Key equivalence: on every bitmask `m` with `m.toNat < 2 ^ fuel`, Algorithm 5 (`bsortF`)
produces the exact same array as Algorithm 2 (`binaryQuickSort`). -/
theorem bsortFFuel_eq_binaryQuickSort {we wm : ℕ} (fuel : ℕ)
    (a : Array (BitVec (we + wm + 1))) (m : BitVec (we + wm + 1))
    (ps pe : ℕ) (asc : Bool) (hfuel : m.toNat < 2 ^ fuel) :
    bsortFFuel fuel a m ps pe asc = binaryQuickSort a m ps pe asc := by
  induction fuel generalizing a m ps pe with
  | zero =>
    have hm0 : m = 0 := by
      apply BitVec.eq_of_toNat_eq
      have h0 : (0 : BitVec (we + wm + 1)).toNat = 0 := rfl
      simp only [Nat.pow_zero] at hfuel
      omega
    subst hm0
    exact (binaryQuickSort_mask_zero a ps pe asc).symm
  | succ f ih =>
    dsimp only [bsortFFuel]
    conv_rhs => rw [binaryQuickSort_unfold]
    dsimp only
    by_cases hbase : m = (1 : BitVec (we + wm + 1)) <<< wm
    · simp only [hbase, beq_self_eq_true, ↓reduceIte]
      by_cases hm' : (((1 : BitVec (we + wm + 1)) <<< wm) >>> 1) = 0
      · simp only [hm', ↓reduceIte, binaryQuickSort_mask_zero]
      · simp only [hm', ↓reduceIte]
    · have hbeq : (m == (1 : BitVec (we + wm + 1)) <<< wm) = false := beq_false_of_ne hbase
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
      by_cases hm' : m >>> 1 = 0
      · simp only [hm', beq_self_eq_true, ↓reduceIte]
      · have hbeq' : (m >>> 1 == 0) = false := beq_false_of_ne hm'
        simp only [hbeq', Bool.false_eq_true, hm', ↓reduceIte]
        have hdiv : (m >>> 1).toNat = m.toNat / 2 := by
          simp [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
        have hlt : (m >>> 1).toNat < 2 ^ f := by
          rw [hdiv, Nat.div_lt_iff_lt_mul (by omega)]
          simpa [Nat.pow_succ] using hfuel
        rw [ih _ (m >>> 1) ps _ hlt]
        exact ih _ (m >>> 1) _ pe hlt

/-- Algorithm 5 (`bsortF`) coincides identically with `binaryQuickSort` on all inputs. -/
theorem bsortF_eq_binaryQuickSort {we wm : ℕ} (a : Array (BitVec (we + wm + 1)))
    (m : BitVec (we + wm + 1)) (ps pe : ℕ) (asc : Bool) :
    bsortF a m ps pe asc = binaryQuickSort a m ps pe asc :=
  bsortFFuel_eq_binaryQuickSort (we + wm + 1) a m ps pe asc m.isLt

/-- Early-exit `bsortFPruned` coincides identically with `bsortF` (and `binaryQuickSort`). -/
theorem bsortFPruned_eq_bsortF {we wm : ℕ} (a : Array (BitVec (we + wm + 1)))
    (m : BitVec (we + wm + 1)) (ps pe : ℕ) (asc : Bool) :
    bsortFPruned a m ps pe asc = bsortF a m ps pe asc := by
  have haux : ∀ (fuel : ℕ) (a : Array (BitVec (we + wm + 1))) (m : BitVec (we + wm + 1))
      (ps pe : ℕ), m.toNat < 2 ^ fuel →
      bsortFPrunedFuel fuel a m ps pe asc = binaryQuickSort a m ps pe asc := by
    intro fuel
    induction fuel with
    | zero =>
      intro a m ps pe hf
      have hm0 : m = 0 := by
        apply BitVec.eq_of_toNat_eq
        have h0 : (0 : BitVec (we + wm + 1)).toNat = 0 := rfl
        simp only [Nat.pow_zero] at hf
        omega
      subst hm0
      exact (binaryQuickSort_mask_zero a ps pe asc).symm
    | succ f ih =>
      intro a m ps pe hf
      by_cases hsub : pe ≤ ps + 1
      · dsimp only [bsortFPrunedFuel]
        simp only [hsub, ↓reduceIte]
        exact (binaryQuickSort_of_subsingleton a m asc hsub).symm
      · dsimp only [bsortFPrunedFuel]
        simp only [hsub, ↓reduceIte]
        rw [binaryQuickSort_unfold]
        dsimp only
        by_cases hbase : m = (1 : BitVec (we + wm + 1)) <<< wm
        · simp only [hbase, beq_self_eq_true, ↓reduceIte, binaryQuickSortPruned_eq_binaryQuickSort]
          by_cases hm' : (((1 : BitVec (we + wm + 1)) <<< wm) >>> 1) = 0
          · simp only [hm', ↓reduceIte, binaryQuickSort_mask_zero]
          · simp only [hm', ↓reduceIte]
        · have hbeq : (m == (1 : BitVec (we + wm + 1)) <<< wm) = false := beq_false_of_ne hbase
          simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
          by_cases hm' : m >>> 1 = 0
          · simp only [hm', beq_self_eq_true, ↓reduceIte]
          · have hbeq' : (m >>> 1 == 0) = false := beq_false_of_ne hm'
            simp only [hbeq', Bool.false_eq_true, hm', ↓reduceIte]
            have hdiv : (m >>> 1).toNat = m.toNat / 2 := by
              simp [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
            have hlt : (m >>> 1).toNat < 2 ^ f := by
              rw [hdiv, Nat.div_lt_iff_lt_mul (by omega)]
              simpa [Nat.pow_succ] using hf
            rw [ih _ (m >>> 1) ps _ hlt]
            exact ih _ (m >>> 1) _ pe hlt
  rw [bsortFPruned, haux (we + wm + 1) a m ps pe m.isLt, bsortF_eq_binaryQuickSort]

/-- **Literal Algorithm 4 (`alg:bsort-float`, `main.tex:574-602`)**: passes `asc` unchanged to BOTH
`bsortF` calls (`main.tex:595, 597`), omitting the direction inversion on the negative partition
required by the paper's prose (`main.tex:503-504, 564`) and Figure 4. -/
@[expose] def bsortFloatLiteral {we wm : ℕ} (a : Array (BitVec (we + wm + 1)))
    (asc : Bool) : Array (BitVec (we + wm + 1)) :=
  let m : BitVec (we + wm + 1) := (1 : BitVec (we + wm + 1)) <<< (we + wm)
  let res := singlePassBSort a m 0 a.size (!asc)
  let m' := m >>> 1
  let a₁ := bsortF res.1 m' 0 res.2 asc
  bsortF a₁ m' res.2 a.size asc

/-- **Repaired Algorithm 4 (`bsortFloat`)**: inverts the sort direction on the negative partition
(`main.tex:503-504, 564` and Figure 4): `[0, k)` is sorted with `false` (descending magnitude)
and `[k, |a|)` is sorted with `true` (ascending magnitude), which is `¬asc` on the negative
partition and `asc` on the non-negative partition in both ascending and descending modes. -/
@[expose] def bsortFloat {we wm : ℕ} (a : Array (BitVec (we + wm + 1)))
    (asc : Bool) : Array (BitVec (we + wm + 1)) :=
  let m : BitVec (we + wm + 1) := (1 : BitVec (we + wm + 1)) <<< (we + wm)
  let res := singlePassBSort a m 0 a.size (!asc)
  let m' := m >>> 1
  let a₁ := bsortF res.1 m' 0 res.2 false
  bsortF a₁ m' res.2 a.size true

/-- Early-exit variant of repaired `bsortFloat` using `bsortFPruned`. -/
@[expose] def bsortFloatPruned {we wm : ℕ} (a : Array (BitVec (we + wm + 1)))
    (asc : Bool) : Array (BitVec (we + wm + 1)) :=
  let m : BitVec (we + wm + 1) := (1 : BitVec (we + wm + 1)) <<< (we + wm)
  let res := singlePassBSort a m 0 a.size (!asc)
  let m' := m >>> 1
  let a₁ := bsortFPruned res.1 m' 0 res.2 false
  bsortFPruned a₁ m' res.2 a.size true

/-- `bsortFloatPruned` produces the exact same output array as `bsortFloat`. -/
theorem bsortFloatPruned_eq_bsortFloat {we wm : ℕ} (a : Array (BitVec (we + wm + 1)))
    (asc : Bool) :
    bsortFloatPruned a asc = bsortFloat a asc := by
  unfold bsortFloatPruned bsortFloat
  simp only [bsortFPruned_eq_bsortF]

/-- `bsortFloat` is the identity on empty or singleton arrays. -/
theorem bsortFloat_of_subsingleton {we wm : ℕ} (a : Array (BitVec (we + wm + 1))) (asc : Bool)
    (hsz : a.size ≤ 1) : bsortFloat a asc = a := by
  unfold bsortFloat
  dsimp only
  simp only [bsortF_eq_binaryQuickSort]
  have h1 := singlePassBSort_of_subsingleton a
    ((1 : BitVec (we + wm + 1)) <<< (we + wm)) (!asc) (by omega)
  have hb := singlePassBSort_subsingleton_bounds a
    ((1 : BitVec (we + wm + 1)) <<< (we + wm)) (!asc) (by omega)
  rw [h1, binaryQuickSort_of_subsingleton _ _ _ hb.1, binaryQuickSort_of_subsingleton _ _ _ hb.2]

/-- When shifting the sign mask right by 1 yields `0` (i.e. `we = wm = 0`), `bsortFloat` reduces
to its initial sign-bit `singlePassBSort`. -/
theorem bsortFloat_of_mask_zero {we wm : ℕ} (a : Array (BitVec (we + wm + 1))) (asc : Bool)
    (hm : ((1 : BitVec (we + wm + 1)) <<< (we + wm)) >>> 1 = 0) :
    bsortFloat a asc =
      (singlePassBSort a ((1 : BitVec (we + wm + 1)) <<< (we + wm)) 0 a.size (!asc)).1 := by
  unfold bsortFloat
  simp only [bsortF_eq_binaryQuickSort, hm, binaryQuickSort_mask_zero]

/-- For any format with `1 ≤ we + wm` (width `≥ 2`), `bsortFloat` runs one sign-bit pass followed
by descending and ascending `binaryQuickSort` on the front and back partitions at bit
`we + wm - 1`. -/
theorem bsortFloat_of_two_le {we wm : ℕ} (hw : 1 ≤ we + wm) (a : Array (BitVec (we + wm + 1)))
    (asc : Bool) :
    bsortFloat a asc =
      let res := singlePassBSort a ((1 : BitVec (we + wm + 1)) <<< (we + wm)) 0 a.size (!asc)
      let m' : BitVec (we + wm + 1) := (1 : BitVec (we + wm + 1)) <<< (we + wm - 1)
      let a₁ := binaryQuickSort res.1 m' 0 res.2 false
      binaryQuickSort a₁ m' res.2 a.size true := by
  have hshift : ((1 : BitVec (we + wm + 1)) <<< (we + wm)) >>> 1 =
      (1 : BitVec (we + wm + 1)) <<< (we + wm - 1) := by
    have heq : we + wm = (we + wm - 1) + 1 := by omega
    rw [heq]
    exact bitVec_one_shiftLeft_ushiftRight (by omega)
  unfold bsortFloat
  simp only [bsortF_eq_binaryQuickSort, hshift]

/-- **Counterexample to literal Algorithm 4 (`alg:bsort-float`, `main.tex:595,597`) on the paper's
own 6-bit IEEE-754 example (`main.tex:694`)**: on `a = [1.75, 1.25, -2.5, -∞]` with `asc = true`,
`bsortFloatLiteral` outputs `[-2.5, -∞, 1.25, 1.75]`, which is NOT sorted in ascending IEEE-754
order because `-2.5 > -∞`. -/
theorem bsortFloatLiteral_fails_paper_example :
    let f175 : BitVec (3 + 2 + 1) := 0b001111#6
    let f125 : BitVec (3 + 2 + 1) := 0b001101#6
    let fNeg25 : BitVec (3 + 2 + 1) := 0b110001#6
    let fNegInf : BitVec (3 + 2 + 1) := 0b111100#6
    bsortFloatLiteral #[f175, f125, fNeg25, fNegInf] true =
      #[fNeg25, fNegInf, f125, f175] ∧
    ¬ (bsortFloatLiteral #[f175, f125, fNeg25, fNegInf] true).toList.Pairwise
        (ieeeTotalLe 3 2) := by
  have heq : bsortFloatLiteral (we := 3) (wm := 2)
      #[0b001111#6, 0b001101#6, 0b110001#6, 0b111100#6] true =
      #[0b110001#6, 0b111100#6, 0b001101#6, 0b001111#6] := by
    decide
  refine ⟨heq, ?_⟩
  rw [heq]
  intro hpw
  have h01 := (List.pairwise_iff_getElem.mp hpw) 0 1 (by simp) (by simp) (by omega)
  have hle : ieeeTotalLe 3 2 (0b110001#6) (0b111100#6) := by simpa using h01
  rw [ieeeTotalLe_iff_signMagBitOrder (by omega)] at hle
  rcases hle with ⟨_, h⟩ | ⟨_, _, hle⟩ | ⟨h, _, _⟩
  · exact Bool.noConfusion h
  · revert hle; decide
  · exact Bool.noConfusion h

/-- **General counterexample to literal Algorithm 4 (`alg:bsort-float`, `main.tex:595,597`)**:
for every IEEE-754 format with `we ≥ 2` and `wm ≥ 1` (covering binary16, binary32, binary64,
binary128, and the paper's 6-bit format) and BOTH sort directions `asc : Bool`, there exist two
finite negative normal IEEE-754 values `x, y` on which `bsortFloatLiteral` outputs an unsorted
array. -/
theorem bsortFloatLiteral_fails_general {we wm : ℕ} (hwe : 2 ≤ we) (hwm : 1 ≤ wm) (asc : Bool) :
    ∃ x y : BitVec (we + wm + 1),
      ieeeIsFinite we wm x = true ∧ ieeeIsFinite we wm y = true ∧
      ieeeToRat we wm x < 0 ∧ ieeeToRat we wm y < 0 ∧
      ¬ (bsortFloatLiteral #[x, y] asc).toList.Pairwise
          (fun u v => if asc then ieeeTotalLe we wm u v else ieeeTotalLe we wm v u) := by
  have h2pow_add : 2 ^ (we + wm) = 2 ^ we * 2 ^ wm := Nat.pow_add 2 we wm
  have h2pow_succ : 2 ^ (we + wm + 1) = 2 ^ (we + wm) * 2 := Nat.pow_succ 2 (we + wm)
  have hwe_pow : 4 ≤ 2 ^ we := by
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ we := Nat.pow_le_pow_right (by omega) hwe
  have hwm_pos : 1 ≤ 2 ^ wm := Nat.two_pow_pos wm
  -- Construct two finite negative normal floats:
  -- `x`: sign = 1, exp = 1, mant = 0; `y`: sign = 1, exp = 2, mant = 0 (`|x| < |y|`, `y < x < 0`)
  let x : BitVec (we + wm + 1) := BitVec.ofNat _ (2 ^ (we + wm) + 1 * 2 ^ wm)
  let y : BitVec (we + wm + 1) := BitVec.ofNat _ (2 ^ (we + wm) + 2 * 2 ^ wm)
  have hx_lt : 2 ^ (we + wm) + 1 * 2 ^ wm < 2 ^ (we + wm + 1) := by
    have : 1 * 2 ^ wm < 2 ^ (we + wm) := by
      rw [h2pow_add]; exact Nat.mul_lt_mul_of_pos_right (by omega) hwm_pos
    omega
  have hy_lt : 2 ^ (we + wm) + 2 * 2 ^ wm < 2 ^ (we + wm + 1) := by
    have : 2 * 2 ^ wm < 2 ^ (we + wm) := by
      rw [h2pow_add]; exact Nat.mul_lt_mul_of_pos_right (by omega) hwm_pos
    omega
  have hx_nat : x.toNat = 2 ^ (we + wm) + 1 * 2 ^ wm := by
    simp only [x, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt hx_lt
  have hy_nat : y.toNat = 2 ^ (we + wm) + 2 * 2 ^ wm := by
    simp only [y, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt hy_lt
  have hx_msb : x.msb = true := by
    have h := bitVec_toNat_eq_sign_add_magBits we wm x
    rw [hx_nat] at h
    have hmlt : ieeeMagBits we wm x < 2 ^ (we + wm) := Nat.mod_lt _ (Nat.two_pow_pos _)
    cases hm : x.msb
    · rw [hm] at h; simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add] at h; omega
    · rfl
  have hy_msb : y.msb = true := by
    have h := bitVec_toNat_eq_sign_add_magBits we wm y
    rw [hy_nat] at h
    have hmlt : ieeeMagBits we wm y < 2 ^ (we + wm) := Nat.mod_lt _ (Nat.two_pow_pos _)
    cases hm : y.msb
    · rw [hm] at h; simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add] at h; omega
    · rfl
  have hx_exp : ieeeExp we wm x = 1 := by
    unfold ieeeExp
    rw [hx_nat, h2pow_add, ← Nat.add_mul, Nat.mul_div_cancel _ hwm_pos, Nat.add_mod_left]
    exact Nat.mod_eq_of_lt (by omega)
  have hy_exp : ieeeExp we wm y = 2 := by
    unfold ieeeExp
    rw [hy_nat, h2pow_add, ← Nat.add_mul, Nat.mul_div_cancel _ hwm_pos, Nat.add_mod_left]
    exact Nat.mod_eq_of_lt (by omega)
  have hx_fin : ieeeIsFinite we wm x = true := by simp [ieeeIsFinite, hx_exp]; omega
  have hy_fin : ieeeIsFinite we wm y = true := by simp [ieeeIsFinite, hy_exp]; omega
  have hx_neg : ieeeToRat we wm x < 0 := by
    simp only [ieeeToRat, hx_msb, ↓reduceIte]
    have hmag : 0 < ieeeMagBits we wm x := by
      rw [ieeeMagBits_eq, hx_exp, Nat.one_mul]; omega
    linarith [(ieeeFiniteMagRat_pos_iff we wm x).mpr hmag]
  have hy_neg : ieeeToRat we wm y < 0 := by
    simp only [ieeeToRat, hy_msb, ↓reduceIte]
    have hmag : 0 < ieeeMagBits we wm y := by
      rw [ieeeMagBits_eq, hy_exp]; omega
    linarith [(ieeeFiniteMagRat_pos_iff we wm y).mpr hmag]
  -- Since `x.msb = y.msb = true`, `bsortFloatLiteral #[x, y] asc` runs `bsortF` (= binaryQuickSort)
  -- with direction `asc` on the two negative floats, sorting them by `toNat` in direction `asc`,
  -- which is the exact opposite of `ieeeTotalLe` on negative floats.
  refine ⟨x, y, hx_fin, hy_fin, hx_neg, hy_neg, ?_⟩
  have hx_lt_y_nat : x.toNat < y.toNat := by omega
  -- Compute `bsortFloatLiteral #[x, y] asc` directly via `bsortF_eq_binaryQuickSort` and
  -- `binaryQuickSort_sorted_of_highBits_eq`.
  have hlit_eq : bsortFloatLiteral #[x, y] asc =
      binaryQuickSort #[x, y] (((1 : BitVec (we + wm + 1)) <<< (we + wm)) >>> 1) 0 2 asc := by
    unfold bsortFloatLiteral
    simp only [bsortF_eq_binaryQuickSort]
    have hpass_x : passesMask x ((1 : BitVec (we + wm + 1)) <<< (we + wm)) (!asc) = asc := by
      have hbit : x.getLsbD (we + wm) = true :=
        (BitVec.msb_eq_getLsbD_last x).symm.trans hx_msb
      cases asc
      · rw [Bool.not_false]
        exact (passesMask_true_false_iff _ _).mpr
          ((and_one_shiftLeft_ne_zero_iff x (by omega)).mpr hbit)
      · rw [Bool.not_true]
        exact (passesMask_false_iff _ _).mpr
          ((and_one_shiftLeft_ne_zero_iff x (by omega)).mpr hbit)
    have hpass_y : passesMask y ((1 : BitVec (we + wm + 1)) <<< (we + wm)) (!asc) = asc := by
      have hbit : y.getLsbD (we + wm) = true :=
        (BitVec.msb_eq_getLsbD_last y).symm.trans hy_msb
      cases asc
      · rw [Bool.not_false]
        exact (passesMask_true_false_iff _ _).mpr
          ((and_one_shiftLeft_ne_zero_iff y (by omega)).mpr hbit)
      · rw [Bool.not_true]
        exact (passesMask_false_iff _ _).mpr
          ((and_one_shiftLeft_ne_zero_iff y (by omega)).mpr hbit)
    cases asc
    · -- `asc = false`: neither passes, `k = 0`
      simp only [Bool.not_false] at hpass_x hpass_y
      have hsp : singlePassBSort #[x, y] ((1 : BitVec (we + wm + 1)) <<< (we + wm)) 0 2 true =
          (#[x, y], 0) := by
        rw [singlePassBSort_pair, hpass_x, hpass_y]
      change binaryQuickSort (binaryQuickSort (singlePassBSort #[x, y] _ 0 2 true).1 _ 0
        (singlePassBSort #[x, y] _ 0 2 true).2 false) _ (singlePassBSort #[x, y] _ 0 2 true).2 2
        false = _
      rw [hsp]
      dsimp only
      rw [binaryQuickSort_of_subsingleton #[x, y] _ false (by omega)]
    · -- `asc = true`: both pass, `k = 2`
      simp only [Bool.not_true] at hpass_x hpass_y
      have hsp : singlePassBSort #[x, y] ((1 : BitVec (we + wm + 1)) <<< (we + wm)) 0 2 false =
          (#[x, y], 2) := by
        rw [singlePassBSort_pair, hpass_x, hpass_y]
      change binaryQuickSort (binaryQuickSort (singlePassBSort #[x, y] _ 0 2 false).1 _ 0
        (singlePassBSort #[x, y] _ 0 2 false).2 true) _ (singlePassBSort #[x, y] _ 0 2 false).2 2
        true = _
      rw [hsp]
      dsimp only
      exact binaryQuickSort_of_subsingleton _ _ true (by omega)
  rw [hlit_eq]
  -- `binaryQuickSort` sorts `[x, y]` by `toNat` in direction `asc`, and permutes `[x, y]`!
  set out := binaryQuickSort #[x, y] (((1 : BitVec (we + wm + 1)) <<< (we + wm)) >>> 1) 0 2 asc
  have hshift : (((1 : BitVec (we + wm + 1)) <<< (we + wm)) >>> 1) =
      (1 : BitVec (we + wm + 1)) <<< (we + wm - 1) := by
    have heq : we + wm = (we + wm - 1) + 1 := by omega
    rw [heq]
    exact bitVec_one_shiftLeft_ushiftRight (by omega)
  have hperm : out.toList.Perm [x, y] :=
    binaryQuickSort_perm #[x, y] _ asc (Nat.zero_le 2) (Nat.le_refl 2)
  have hsz : out.size = 2 := binaryQuickSort_size #[x, y] _ asc (Nat.zero_le 2) (Nat.le_refl 2)
  have hnat_sort : SortedIn (fun u v => orderDir asc u.toNat v.toNat) out 0 2 := by
    dsimp only [out]
    rw [hshift]
    apply binaryQuickSort_sorted_of_highBits_eq (by omega) #[x, y] asc
      (Nat.zero_le 2) (Nat.le_refl 2)
    intro i j hi hj _ hi2 _ hj2 t ht htw
    have ht_eq : t = we + wm := by omega
    subst ht_eq
    have hxi : #[x, y][i].msb = true := by
      match i, hi2 with | 0, _ => exact hx_msb | 1, _ => exact hy_msb
    have hxj : #[x, y][j].msb = true := by
      match j, hj2 with | 0, _ => exact hx_msb | 1, _ => exact hy_msb
    exact ((BitVec.msb_eq_getLsbD_last _).symm.trans hxi).trans
      ((BitVec.msb_eq_getLsbD_last _).symm.trans hxj).symm
  have hord := hnat_sort 0 1 (by omega) (by omega) (Nat.zero_le 0) (by omega) (by omega)
  have hmem0 : out[0]'(by omega) = x ∨ out[0]'(by omega) = y := by
    have h : out[0]'(by omega) ∈ [x, y] := hperm.subset (by simp)
    simpa using h
  have hmem1 : out[1]'(by omega) = x ∨ out[1]'(by omega) = y := by
    have h : out[1]'(by omega) ∈ [x, y] := hperm.subset (by simp)
    simpa using h
  have hne : out[0]'(by omega) ≠ out[1]'(by omega) := by
    intro heq
    have hlist : out.toList = [out[0]'(by omega), out[1]'(by omega)] := by
      apply List.ext_getElem
      · simp [hsz]
      · intro j hj₁ hj₂
        have hj2 : j < 2 := by simpa [hsz] using hj₁
        match j, hj2 with | 0, _ => rfl | 1, _ => rfl
    rw [hlist, heq] at hperm
    have hx_ne_y : x ≠ y := fun h => by have := congrArg BitVec.toNat h; omega
    have hcnt := hperm.count_eq (a := x)
    rcases hmem1 with h1 | h1
    · rw [h1] at hcnt
      simp [hx_ne_y] at hcnt
    · rw [h1] at hcnt
      simp [hx_ne_y, Ne.symm hx_ne_y] at hcnt
  intro hpw
  have h01 := (List.pairwise_iff_getElem.mp hpw) 0 1 (by simp [hsz]) (by simp [hsz]) (by omega)
  cases asc
  · simp only [Bool.false_eq_true, ↓reduceIte] at h01
    simp only [orderDir_false] at hord
    rw [ieeeTotalLe_iff_signMagBitOrder (by omega)] at h01
    have h0_eq : out[0]'(by omega) = y ∧ out[1]'(by omega) = x := by
      rcases hmem0 with h0 | h0 <;> rcases hmem1 with h1 | h1
      · exact False.elim (hne (h0.trans h1.symm))
      · rw [h0, h1] at hord; omega
      · exact ⟨h0, h1⟩
      · exact False.elim (hne (h0.trans h1.symm))
    have h01' : (x.msb = true ∧ y.msb = false) ∨
        (x.msb = true ∧ y.msb = true ∧ y.toNat ≤ x.toNat) ∨
        (x.msb = false ∧ y.msb = false ∧ x.toNat ≤ y.toNat) := by
      simpa [h0_eq.1, h0_eq.2] using h01
    rcases h01' with ⟨_, h⟩ | ⟨_, _, hle⟩ | ⟨h, _, _⟩
    · rw [hy_msb] at h; exact Bool.noConfusion h
    · omega
    · rw [hx_msb] at h; exact Bool.noConfusion h
  · simp only [↓reduceIte] at h01
    simp only [orderDir_true] at hord
    rw [ieeeTotalLe_iff_signMagBitOrder (by omega)] at h01
    have h0_eq : out[0]'(by omega) = x ∧ out[1]'(by omega) = y := by
      rcases hmem0 with h0 | h0 <;> rcases hmem1 with h1 | h1
      · exact False.elim (hne (h0.trans h1.symm))
      · exact ⟨h0, h1⟩
      · rw [h0, h1] at hord; omega
      · exact False.elim (hne (h0.trans h1.symm))
    have h01' : (x.msb = true ∧ y.msb = false) ∨
        (x.msb = true ∧ y.msb = true ∧ y.toNat ≤ x.toNat) ∨
        (x.msb = false ∧ y.msb = false ∧ x.toNat ≤ y.toNat) := by
      simpa [h0_eq.1, h0_eq.2] using h01
    rcases h01' with ⟨_, h⟩ | ⟨_, _, hle⟩ | ⟨h, _, _⟩
    · rw [hy_msb] at h; exact Bool.noConfusion h
    · omega
    · rw [hx_msb] at h; exact Bool.noConfusion h

/-- **Repaired Theorem 3 (`theorem:correctness-float`, `main.tex:534-568`) for IEEE-754
floating-point values**: for every exponent width `we ≥ 1`, every mantissa width `wm : ℕ`, every
array `a : Array (BitVec (we + wm + 1))`, and every sort direction `asc : Bool`, repaired
`bsortFloat a asc` produces a permutation of `a` sorted in ascending or descending IEEE 754-2008
`totalOrder` (`ieeeTotalLe`). -/
theorem bsortFloat_correct {we wm : ℕ} (hwe : 1 ≤ we)
    (a : Array (BitVec (we + wm + 1))) (asc : Bool) :
    (bsortFloat a asc).toList.Perm a.toList ∧
    (bsortFloat a asc).toList.Pairwise
      (fun x y => if asc then ieeeTotalLe we wm x y else ieeeTotalLe we wm y x) := by
  set m : BitVec (we + wm + 1) := (1 : BitVec (we + wm + 1)) <<< (we + wm)
  set res := singlePassBSort a m 0 a.size (!asc)
  set m' := m >>> 1
  set a₁ := binaryQuickSort res.1 m' 0 res.2 false
  set a₂ := binaryQuickSort a₁ m' res.2 a.size true
  have hbf : bsortFloat a asc = a₂ := by
    unfold bsortFloat
    simp only [bsortF_eq_binaryQuickSort]
    rfl
  rw [hbf]
  have hsp_sz : res.1.size = a.size :=
    singlePassBSort_size a m (!asc) (Nat.zero_le _) (Nat.le_refl _)
  have hbnd : 0 ≤ res.2 ∧ res.2 ≤ a.size :=
    singlePassBSort_bounds a m (!asc) (Nat.zero_le _) (Nat.le_refl _)
  have hpart := singlePassBSort_partition a m (!asc) (Nat.zero_le _) (Nat.le_refl _)
  have hmsb_front : ∀ i, (hi : i < res.1.size) → 0 ≤ i → i < res.2 → res.1[i].msb = asc := by
    intro i hi h1 h2
    have hp := (passesMask_one_shiftLeft_iff _ (by omega) (!asc)).mp (hpart.1 i hi h1 h2)
    have htop : res.1[i].getLsbD (we + wm) = res.1[i].msb := (BitVec.msb_eq_getLsbD_last _).symm
    rw [htop] at hp
    simpa using hp
  have hmsb_back : ∀ i, (hi : i < res.1.size) → res.2 ≤ i → i < a.size →
      res.1[i].msb = !asc := by
    intro i hi h1 h2
    have hp := hpart.2 i hi h1 h2
    have hnot : ¬ res.1[i].getLsbD (we + wm) = asc := by
      intro h
      have h' : res.1[i].getLsbD (we + wm) = !(!asc) := by simpa using h
      have := (passesMask_one_shiftLeft_iff _ (by omega) (!asc)).mpr h'
      rw [this] at hp
      exact Bool.noConfusion hp
    have htop : res.1[i].getLsbD (we + wm) = res.1[i].msb := (BitVec.msb_eq_getLsbD_last _).symm
    rw [htop] at hnot
    cases hm : res.1[i].msb <;> cases asc <;> simp_all
  have hsz₁ : a₁.size = a.size := by
    rw [binaryQuickSort_size res.1 m' false hbnd.1 (by omega), hsp_sz]
  have hsz₂ : a₂.size = a.size := by
    rw [binaryQuickSort_size a₁ m' true hbnd.2 (by omega), hsz₁]
  have hperm : a₂.toList.Perm a.toList := by
    have p2 : a₂.toList.Perm a₁.toList := binaryQuickSort_perm a₁ m' true hbnd.2 (by omega)
    have p1 : a₁.toList.Perm res.1.toList := binaryQuickSort_perm res.1 m' false hbnd.1 (by omega)
    have p0 : res.1.toList.Perm a.toList :=
      singlePassBSort_perm a m (!asc) (Nat.zero_le _) (Nat.le_refl _)
    exact p2.trans (p1.trans p0)
  refine ⟨hperm, ?_⟩
  rw [← sortedIn_full_iff_pairwise]
  rw [hsz₂]
  have hshift : m' = (1 : BitVec (we + wm + 1)) <<< (we + wm - 1) := by
    dsimp only [m', m]
    have heq : we + wm = (we + wm - 1) + 1 := by omega
    rw [heq]
    exact bitVec_one_shiftLeft_ushiftRight (by omega)
  have hnat₁ : SortedIn (fun x y => orderDir false x.toNat y.toNat) a₁ 0 res.2 := by
    dsimp only [a₁]
    rw [hshift]
    apply binaryQuickSort_sorted_of_highBits_eq (by omega) res.1 false hbnd.1 (by omega)
    intro i j hi hj h1 h2 h3 h4 t ht htw
    have ht_eq : t = we + wm := by omega
    subst ht_eq
    have h1' : res.1[i].getLsbD (we + wm) = res.1[i].msb := (BitVec.msb_eq_getLsbD_last _).symm
    have h2' : res.1[j].getLsbD (we + wm) = res.1[j].msb := (BitVec.msb_eq_getLsbD_last _).symm
    rw [h1', h2', hmsb_front i hi h1 h2, hmsb_front j hj h3 h4]
  have hnat₂ : SortedIn (fun x y => orderDir true x.toNat y.toNat) a₂ res.2 a.size := by
    dsimp only [a₂]
    rw [hshift]
    apply binaryQuickSort_sorted_of_highBits_eq (by omega) a₁ true hbnd.2 (by omega)
    intro i j hi hj h1 h2 h3 h4 t ht htw
    have ht_eq : t = we + wm := by omega
    subst ht_eq
    have hi_eq : a₁[i] = res.1[i]'(by omega) :=
      binaryQuickSort_outside res.1 m' false hbnd.1 (by omega) hi (by omega) (Or.inr h1)
    have hj_eq : a₁[j] = res.1[j]'(by omega) :=
      binaryQuickSort_outside res.1 m' false hbnd.1 (by omega) hj (by omega) (Or.inr h3)
    have h1' : res.1[i].getLsbD (we + wm) = res.1[i].msb := (BitVec.msb_eq_getLsbD_last _).symm
    have h2' : res.1[j].getLsbD (we + wm) = res.1[j].msb := (BitVec.msb_eq_getLsbD_last _).symm
    rw [hi_eq, hj_eq, h1', h2', hmsb_back i (by omega) h1 h2, hmsb_back j (by omega) h3 h4]
  have hmsb_a₁ : ∀ i, (hi : i < a₁.size) → 0 ≤ i → i < res.2 → a₁[i].msb = asc :=
    binaryQuickSort_preserves_forall res.1 m' false hbnd.1 (by omega)
      (fun v => v.msb = asc) hmsb_front
  have hmsb_a₂_front : ∀ i, (hi : i < a₂.size) → 0 ≤ i → i < res.2 → a₂[i].msb = asc := by
    intro i hi h1 h2
    have heq : a₂[i] = a₁[i]'(by omega) :=
      binaryQuickSort_outside a₁ m' true hbnd.2 (by omega) hi (by omega) (Or.inl h2)
    rw [heq]
    exact hmsb_a₁ i (by omega) h1 h2
  have hmsb_a₂_back : ∀ i, (hi : i < a₂.size) → res.2 ≤ i → i < a.size → a₂[i].msb = !asc := by
    apply binaryQuickSort_preserves_forall a₁ m' true hbnd.2 (by omega) (fun v => v.msb = !asc)
    intro i hi h1 h2
    have heq : a₁[i] = res.1[i]'(by omega) :=
      binaryQuickSort_outside res.1 m' false hbnd.1 (by omega) hi (by omega) (Or.inr h1)
    rw [heq]
    exact hmsb_back i (by omega) h1 h2
  refine sortedIn_split (k := res.2) ?_ ?_ ?_
  · -- Front partition `[0, res.2)`: all have `msb = asc` and are sorted descending by `toNat`
    intro i j hi hj h1 hij h2
    have hi_eq : a₂[i] = a₁[i]'(by omega) :=
      binaryQuickSort_outside a₁ m' true hbnd.2 (by omega) hi (by omega) (Or.inl (by omega))
    have hj_eq : a₂[j] = a₁[j]'(by omega) :=
      binaryQuickSort_outside a₁ m' true hbnd.2 (by omega) hj (by omega) (Or.inl h2)
    have hnat_ij := hnat₁ i j (by omega) (by omega) h1 hij h2
    simp only [orderDir_false] at hnat_ij
    have hmi := hmsb_a₂_front i hi h1 (by omega)
    have hmj := hmsb_a₂_front j hj (by omega) h2
    rw [hi_eq] at hmi
    rw [hj_eq] at hmj
    rw [hi_eq, hj_eq]
    cases asc
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [ieeeTotalLe_iff_signMagBitOrder hwe]
      right; right; exact ⟨hmj, hmi, hnat_ij⟩
    · simp only [↓reduceIte]
      rw [ieeeTotalLe_iff_signMagBitOrder hwe]
      right; left; exact ⟨hmi, hmj, hnat_ij⟩
  · -- Back partition `[res.2, a.size)`: all have `msb = !asc` and are sorted ascending by `toNat`
    intro i j hi hj h1 hij h2
    have hnat_ij := hnat₂ i j hi hj h1 hij h2
    simp only [orderDir_true] at hnat_ij
    have hmi := hmsb_a₂_back i hi h1 (by omega)
    have hmj := hmsb_a₂_back j hj (by omega) h2
    cases asc
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [ieeeTotalLe_iff_signMagBitOrder hwe]
      right; left; exact ⟨hmj, hmi, hnat_ij⟩
    · simp only [↓reduceIte]
      rw [ieeeTotalLe_iff_signMagBitOrder hwe]
      right; right; exact ⟨hmi, hmj, hnat_ij⟩
  · -- Cross boundary: `i ∈ [0, res.2)` (`msb = asc`) vs `j ∈ [res.2, a.size)` (`msb = !asc`)
    intro i j hi hj h1 h2 h3 h4
    have hmi := hmsb_a₂_front i hi h1 h2
    have hmj := hmsb_a₂_back j hj h3 h4
    cases asc
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [ieeeTotalLe_iff_signMagBitOrder hwe]
      left; exact ⟨hmj, hmi⟩
    · simp only [↓reduceIte]
      rw [ieeeTotalLe_iff_signMagBitOrder hwe]
      left; exact ⟨hmi, hmj⟩

/-- Corollary of `bsortFloat_correct` for arrays of finite IEEE-754 values: `bsortFloat` sorts
by exact rational value `ieeeToRat`. -/
theorem bsortFloat_correct_finite {we wm : ℕ} (hwe : 1 ≤ we)
    (a : Array (BitVec (we + wm + 1))) (asc : Bool)
    (hfin : ∀ x ∈ a.toList, ieeeIsFinite we wm x = true) :
    (bsortFloat a asc).toList.Perm a.toList ∧
    (bsortFloat a asc).toList.Pairwise
      (fun x y => orderDir asc (ieeeToRat we wm x) (ieeeToRat we wm y)) := by
  rcases bsortFloat_correct hwe a asc with ⟨hperm, hpw⟩
  refine ⟨hperm, ?_⟩
  rw [List.pairwise_iff_getElem] at hpw ⊢
  intro i j hi hj hij
  have hmem_i : (bsortFloat a asc).toList[i] ∈ a.toList := hperm.subset (List.getElem_mem hi)
  have hmem_j : (bsortFloat a asc).toList[j] ∈ a.toList := hperm.subset (List.getElem_mem hj)
  have hstep := hpw i j hi hj hij
  cases asc
  · simp only [Bool.false_eq_true, ↓reduceIte] at hstep
    rw [orderDir_false]
    exact ieeeTotalLe_toRat_le (hfin _ hmem_j) (hfin _ hmem_i) hstep
  · simp only [↓reduceIte] at hstep
    rw [orderDir_true]
    exact ieeeTotalLe_toRat_le (hfin _ hmem_i) (hfin _ hmem_j) hstep

/-- Verification of the paper's 6-bit IEEE-754 example (`main.tex:692-694`, Figure 4):
with 1 sign bit, 3 exponent bits (bias 3), and 2 mantissa bits, the bit patterns
`001111_2, 001101_2, 110001_2, 111100_2` decode to `1.75, 1.25, -2.5, -∞`, and repaired
`bsortFloat` sorts them in ascending order into `[-∞, -2.5, 1.25, 1.75]`. -/
theorem fig4_bsortFloat_example :
    let f175 : BitVec (3 + 2 + 1) := 0b001111#6
    let f125 : BitVec (3 + 2 + 1) := 0b001101#6
    let fNeg25 : BitVec (3 + 2 + 1) := 0b110001#6
    let fNegInf : BitVec (3 + 2 + 1) := 0b111100#6
    ieeeToRat 3 2 f175 = 7 / 4 ∧
    ieeeToRat 3 2 f125 = 5 / 4 ∧
    ieeeToRat 3 2 fNeg25 = -5 / 2 ∧
    ieeeIsNegInf 3 2 fNegInf = true ∧
    bsortFloat #[f175, f125, fNeg25, fNegInf] true = #[fNegInf, fNeg25, f125, f175] := by
  refine ⟨?_, ?_, ?_, by decide, by decide⟩
  · have hm : (0b001111#6).msb = false := rfl
    norm_num [ieeeToRat, hm, ieeeFiniteMagRat, ieeeExp, ieeeMant, ieeeBias]
  · have hm : (0b001101#6).msb = false := rfl
    norm_num [ieeeToRat, hm, ieeeFiniteMagRat, ieeeExp, ieeeMant, ieeeBias]
  · have hm : (0b110001#6).msb = true := rfl
    norm_num [ieeeToRat, hm, ieeeFiniteMagRat, ieeeExp, ieeeMant, ieeeBias]

end Papers.arxiv_2603_08929
