module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Longfei Gao, Frimpong Baidoo, "Dekker's
   floating point number system and compensated summation algorithms", arXiv:2602.19452 (v1),
   https://arxiv.org/abs/2602.19452v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.FloatingPoint.Binade
public import PaperLib.NumericalAnalysis.FloatingPoint.IEEEFormat
public import Mathlib.Data.Set.Finite.Basic

import Mathlib.Data.Int.Interval
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Dekker's Floating-Point Format, Representations, and Proto-IEEE Equivalence

This module formalizes Dekker's floating-point number format and representation theory from
Longfei Gao and Frimpong Baidoo, *"Dekker's floating point number system and compensated summation
algorithms"* (`arXiv:2602.19452v1`), under standard Lean axioms.

Elements of Dekker's floating-point format with integer radix $\beta > 1$, mantissa precision
$t \ge 1$ ($M = \beta^t$), and exponent range $E_{\min} < E_{\max}$ are real numbers admitting at
least one representation $x = m(x) \cdot \beta^{e(x)}$ with $|m(x)| < M$ and
$E_{\min} \le e(x) \le E_{\max}$. Unlike IEEE-style systems, Dekker's format allows multiple
representations of the same number across exponent bins, while normal representations
($\beta^{t-1} \le |m(x)| < \beta^t$) remain unique and the resulting set of representable real
numbers coincides with the proto-IEEE floating-point number set.

## Main declarations

- `DekkerFormat`, `DekkerFormat.mantBound`, `DekkerFormat.normalLower`, `DekkerFormat.maxVal`,
  `DekkerFormat.unitRoundoff`, `DekkerFormat.unitRoundoff_eq_floatingPoint`.
- Concrete formats: `exampleFormat`, `binaryFormat`, `binary32Format`, `binary64Format`,
  `extended80Format`, `decimalExampleFormat`.
- `DekkerRepr`, `DekkerRepr.toReal`, `DekkerRepr.neg`, `DekkerRepr.zeroAt`, `DekkerRepr.zero`,
  `DekkerRepr.maxRepr`, `DekkerFormat.dekkerSet`, `DekkerFormat.finite_dekkerSet`.
- `DekkerRepr.IsNormal`, `DekkerRepr.IsSubnormalRepr`, `DekkerRepr.shiftDown`,
  `DekkerRepr.shiftDownOne`, `DekkerRepr.toReal_eq_zero_of_exp_sub_ge_prec`.
- `DekkerRepr.isNormal_unique`, `DekkerFormat.exists_normal_or_emin_repr`,
  `DekkerFormat.exists_repr_exp_le_of_abs_lt`.
- `DekkerFormat.IsSubnormal`, `DekkerFormat.nonNormalSet`,
  `DekkerFormat.mem_dekkerSet_and_not_exists_isNormal_iff`,
  `DekkerFormat.isSubnormal_iff_exists_emin`.
- `DekkerFormat.protoIEEESet`, `DekkerFormat.dekkerSet_eq_protoIEEESet`,
  `exists_subnormal_multiple_repr_exampleFormat`, `exists_even_and_odd_mant_repr_exampleFormat`.
- IEEE-754 `FloatingPoint` bridge theorems: `binary32Format_unitRoundoff_eq_formatUnitRoundoff`,
  `binary64Format_unitRoundoff_eq_formatUnitRoundoff`, `isBinaryFloat_of_mem_dekkerSet`,
  `mem_dekkerSet_iff_isFiniteBinaryFloat`, `mem_dekkerSet_binary32_iff_isFiniteBinaryFloat`,
  `dekkerSet_binary32_eq_isFiniteBinaryFloat`, `mem_dekkerSet_binary64_iff_isFiniteBinaryFloat`,
  `dekkerSet_binary64_eq_isFiniteBinaryFloat`.

## Source correspondence

- `arXiv:2602.19452v1`, Section 2.1:
  - `\label{eqn:DekkerNumberRepresentation}`, `\label{eqn:DekkerFloatingPointSystem}`:
    `DekkerFormat`, `DekkerFormat.mantBound`, `DekkerFormat.maxVal`, `DekkerRepr`,
    `DekkerRepr.toReal`, `DekkerFormat.dekkerSet`, `DekkerFormat.mem_dekkerSet_iff_exists_mant_exp`.
  - `\label{eqn:representationsWithExponentE-oneGroup}`,
    `\label{eqn:representationsWithExponentE:SubgroupFirstDigit=0:RepresentedWith(E-1)}`:
    `DekkerFormat.normalLower`, `DekkerRepr.IsNormal`, `DekkerRepr.IsSubnormalRepr`,
    `DekkerRepr.shiftDown`, `DekkerRepr.shiftDownOne`,
    `DekkerRepr.toReal_eq_zero_of_exp_sub_ge_prec`.
  - `\label{lemma:NormalRepresentationIsUnique}` (Lemma 2.1): `DekkerRepr.isNormal_unique`.
  - `\label{eqn:subnormalNumbers}`, Definition 2.2,
    `\label{rmk:subnormal_importance_and_practice}`: `DekkerFormat.IsSubnormal`,
    `DekkerFormat.nonNormalSet`, `DekkerFormat.mem_dekkerSet_and_not_exists_isNormal_iff`,
    `DekkerFormat.isSubnormal_iff_exists_emin`.
  - `\label{eqn:protoIEEEfloatingPointSystem}`,
    `\label{lemma:equivalence_Dekker_proto-IEEE}` (Lemma 2.3): `DekkerFormat.protoIEEESet`,
    `DekkerFormat.dekkerSet_eq_protoIEEESet`.
  - `\label{fig:number_system_example:entire_distribution}`,
    `\label{rmk:tie-breaking-ambiguity}`: `exampleFormat`, `exampleSubnormalLow`,
    `exampleSubnormalHigh`, `exists_subnormal_multiple_repr_exampleFormat`, `exampleParityEven`,
    `exampleParityOdd`, `exists_even_and_odd_mant_repr_exampleFormat`.
- `arXiv:2602.19452v1`, Section 3 (unit roundoff $\epsilon = \frac{1}{2}\beta^{1-t}$) and
  Section 5.2 (`\label{rmk:reference_sum_in_place_for_true_sum}`, Remark 10):
  `DekkerFormat.unitRoundoff`, `DekkerFormat.unitRoundoff_eq_floatingPoint`, `binary32Format`,
  `binary32Format_unitRoundoff`, `binary64Format`, `binary64Format_unitRoundoff`,
  `extended80Format`, `extended80Format_unitRoundoff`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2602_19452

/-! ### Dekker floating-point format parameters and derived quantities -/

/-- Parameters `(β, t, E_min, E_max)` of a Dekker floating-point format with integer radix
`β > 1`, mantissa length `t ≥ 1`, and exponent range `E_min < E_max`. -/
@[ext]
structure DekkerFormat where
  /-- Radix `β` of the floating-point format. -/
  base : ℕ
  /-- Number of mantissa digits `t`. -/
  prec : ℕ
  /-- Minimum exponent `E_min`. -/
  emin : ℤ
  /-- Maximum exponent `E_max`. -/
  emax : ℤ
  /-- Radix exceeds `1` (`β ≥ 2`). -/
  one_lt_base : 1 < base
  /-- Mantissa has at least one digit (`t ≥ 1`). -/
  one_le_prec : 1 ≤ prec
  /-- Exponent range contains at least two bins (`E_min < E_max`). -/
  emin_lt_emax : emin < emax

namespace DekkerFormat

/-- Non-strict exponent bound `E_min ≤ E_max`. -/
theorem emin_le_emax (F : DekkerFormat) : F.emin ≤ F.emax := F.emin_lt_emax.le

/-- Radix lower bound `2 ≤ β`. -/
theorem two_le_base (F : DekkerFormat) : 2 ≤ F.base := F.one_lt_base

/-- Positive integer radix `0 < β` in `ℤ`. -/
theorem base_pos_int (F : DekkerFormat) : (0 : ℤ) < (F.base : ℤ) := by
  have := F.one_lt_base; omega

/-- Strict integer bound `1 < β` in `ℤ`. -/
theorem one_lt_base_int (F : DekkerFormat) : (1 : ℤ) < (F.base : ℤ) := by
  exact_mod_cast F.one_lt_base

/-- Strict positivity `0 < β` in `ℝ`. -/
theorem base_pos (F : DekkerFormat) : 0 < (F.base : ℝ) := by
  exact_mod_cast lt_trans zero_lt_one F.one_lt_base

/-- Strict radix bound `1 < β` in `ℝ`. -/
theorem one_lt_base_real (F : DekkerFormat) : 1 < (F.base : ℝ) := by
  exact_mod_cast F.one_lt_base

/-- Exclusive mantissa magnitude bound `M = β ^ t`. -/
def mantBound (F : DekkerFormat) : ℤ := (F.base : ℤ) ^ F.prec
theorem mantBound_def (F : DekkerFormat) : F.mantBound = (F.base : ℤ) ^ F.prec := by rfl

/-- Strict bound `1 < M = β ^ t`. -/
theorem one_lt_mantBound (F : DekkerFormat) : 1 < F.mantBound := by
  rw [mantBound_def]; exact one_lt_pow₀ F.one_lt_base_int (by have := F.one_le_prec; omega)

/-- Lower bound `2 ≤ M = β ^ t`. -/
theorem two_le_mantBound (F : DekkerFormat) : 2 ≤ F.mantBound := by
  have := F.one_lt_mantBound; omega

/-- Strict positivity `0 < M = β ^ t`. -/
theorem mantBound_pos (F : DekkerFormat) : 0 < F.mantBound := by
  have := F.one_lt_mantBound; omega

/-- Lower mantissa magnitude threshold `β ^ (t - 1)` for normal representations. -/
def normalLower (F : DekkerFormat) : ℤ := (F.base : ℤ) ^ (F.prec - 1)
theorem normalLower_def (F : DekkerFormat) : F.normalLower = (F.base : ℤ) ^ (F.prec - 1) := by rfl

/-- Lower bound `1 ≤ β ^ (t - 1)`. -/
theorem one_le_normalLower (F : DekkerFormat) : 1 ≤ F.normalLower := by
  rw [normalLower_def]; exact one_le_pow₀ F.one_lt_base_int.le

/-- Strict positivity `0 < β ^ (t - 1)`. -/
theorem normalLower_pos (F : DekkerFormat) : 0 < F.normalLower := by
  have := F.one_le_normalLower; omega

/-- Exact radix step `β ^ (t - 1) * β = β ^ t`. -/
theorem normalLower_mul_base (F : DekkerFormat) : F.normalLower * (F.base : ℤ) = F.mantBound := by
  rw [normalLower_def, mantBound_def, ← pow_succ, Nat.sub_add_cancel F.one_le_prec]

/-- Strict separation `β ^ (t - 1) < β ^ t` between normal lower bound and mantissa bound. -/
theorem normalLower_lt_mantBound (F : DekkerFormat) : F.normalLower < F.mantBound := by
  rw [← F.normalLower_mul_base]; exact lt_mul_of_one_lt_right F.normalLower_pos F.one_lt_base_int

/-- Largest finite representable value `(M - 1) * β ^ E_max` in format `F`. -/
noncomputable def maxVal (F : DekkerFormat) : ℝ :=
  ((F.mantBound - 1 : ℤ) : ℝ) * (F.base : ℝ) ^ F.emax
theorem maxVal_def (F : DekkerFormat) :
    F.maxVal = ((F.mantBound - 1 : ℤ) : ℝ) * (F.base : ℝ) ^ F.emax := by rfl

/-- Strict positivity `0 < maxVal` for every Dekker format. -/
theorem maxVal_pos (F : DekkerFormat) : 0 < F.maxVal := by
  rw [maxVal_def]
  have hm : (0 : ℝ) < ((F.mantBound - 1 : ℤ) : ℝ) := by
    have := F.one_lt_mantBound; exact_mod_cast (show (0 : ℤ) < F.mantBound - 1 by omega)
  exact mul_pos hm (zpow_pos F.base_pos F.emax)

/-- Unit roundoff `ε = (1 / 2) * β ^ (1 - t)` under nearest rounding in format `F`. -/
noncomputable def unitRoundoff (F : DekkerFormat) : ℝ :=
  (1 / 2 : ℝ) * (F.base : ℝ) ^ (1 - (F.prec : ℤ))
theorem unitRoundoff_def (F : DekkerFormat) :
    F.unitRoundoff = (1 / 2 : ℝ) * (F.base : ℝ) ^ (1 - (F.prec : ℤ)) := by rfl

/-- Strict positivity `0 < ε` of the unit roundoff. -/
theorem unitRoundoff_pos (F : DekkerFormat) : 0 < F.unitRoundoff := by
  rw [unitRoundoff_def]; exact mul_pos (by norm_num) (zpow_pos F.base_pos _)

/-- For binary formats (`β = 2`), `F.unitRoundoff` coincides with `FloatingPoint.unitRoundoff`. -/
theorem unitRoundoff_eq_floatingPoint {F : DekkerFormat} (hb : F.base = 2) :
    F.unitRoundoff = FloatingPoint.unitRoundoff F.prec := by
  rw [unitRoundoff_def, hb, Nat.cast_ofNat, ← FloatingPoint.machineEps_def,
    FloatingPoint.unitRoundoff_eq_half_machineEps]
  ring

end DekkerFormat

/-! ### Concrete instantiated Dekker formats -/

/-- Four-bin toy binary format `(β = 2, t = 3, E_min = -3, E_max = 0)`. -/
def exampleFormat : DekkerFormat :=
  { base := 2, prec := 3, emin := -3, emax := 0
    one_lt_base := by decide, one_le_prec := by decide, emin_lt_emax := by decide }

@[simp, grind =] theorem exampleFormat_base : exampleFormat.base = 2 := by rfl
@[simp, grind =] theorem exampleFormat_prec : exampleFormat.prec = 3 := by rfl
@[simp, grind =] theorem exampleFormat_emin : exampleFormat.emin = -3 := by rfl
@[simp, grind =] theorem exampleFormat_emax : exampleFormat.emax = 0 := by rfl
@[simp, grind =] theorem exampleFormat_mantBound : exampleFormat.mantBound = 8 := by rfl
@[simp, grind =] theorem exampleFormat_normalLower : exampleFormat.normalLower = 4 := by rfl

/-- General radix-`2` Dekker format with precision `t ≥ 1` and exponent range `emin < emax`. -/
def binaryFormat (t : ℕ) (ht : 1 ≤ t) (emin emax : ℤ) (he : emin < emax) : DekkerFormat :=
  { base := 2, prec := t, emin := emin, emax := emax
    one_lt_base := by decide, one_le_prec := ht, emin_lt_emax := he }

@[simp, grind =] theorem binaryFormat_base (t : ℕ) (ht : 1 ≤ t) (emin emax : ℤ)
    (he : emin < emax) : (binaryFormat t ht emin emax he).base = 2 := by rfl
@[simp, grind =] theorem binaryFormat_prec (t : ℕ) (ht : 1 ≤ t) (emin emax : ℤ)
    (he : emin < emax) : (binaryFormat t ht emin emax he).prec = t := by rfl
@[simp, grind =] theorem binaryFormat_emin (t : ℕ) (ht : 1 ≤ t) (emin emax : ℤ)
    (he : emin < emax) : (binaryFormat t ht emin emax he).emin = emin := by rfl
@[simp, grind =] theorem binaryFormat_emax (t : ℕ) (ht : 1 ≤ t) (emin emax : ℤ)
    (he : emin < emax) : (binaryFormat t ht emin emax he).emax = emax := by rfl

/-- IEEE-754 single-precision (`binary32`) parameters in Dekker's integer-mantissa convention
(`β = 2, t = 24, E_min = -149, E_max = 104`). -/
def binary32Format : DekkerFormat := binaryFormat 24 (by decide) (-149) 104 (by decide)

@[simp, grind =] theorem binary32Format_base : binary32Format.base = 2 := by rfl
@[simp, grind =] theorem binary32Format_prec : binary32Format.prec = 24 := by rfl
@[simp, grind =] theorem binary32Format_emin : binary32Format.emin = -149 := by rfl
@[simp, grind =] theorem binary32Format_emax : binary32Format.emax = 104 := by rfl

/-- Unit roundoff `ε_32 = 2 ^ (-24)` of the single-precision format. -/
theorem binary32Format_unitRoundoff : binary32Format.unitRoundoff = (2 : ℝ) ^ (-24 : ℤ) := by
  rw [DekkerFormat.unitRoundoff_eq_floatingPoint binary32Format_base, binary32Format_prec,
    FloatingPoint.unitRoundoff_def]; norm_num

/-- IEEE-754 double-precision (`binary64`) parameters in Dekker's integer-mantissa convention
(`β = 2, t = 53, E_min = -1074, E_max = 971`). -/
def binary64Format : DekkerFormat := binaryFormat 53 (by decide) (-1074) 971 (by decide)

@[simp, grind =] theorem binary64Format_base : binary64Format.base = 2 := by rfl
@[simp, grind =] theorem binary64Format_prec : binary64Format.prec = 53 := by rfl
@[simp, grind =] theorem binary64Format_emin : binary64Format.emin = -1074 := by rfl
@[simp, grind =] theorem binary64Format_emax : binary64Format.emax = 971 := by rfl

/-- Unit roundoff `ε_64 = 2 ^ (-53)` of the double-precision format. -/
theorem binary64Format_unitRoundoff : binary64Format.unitRoundoff = (2 : ℝ) ^ (-53 : ℤ) := by
  rw [DekkerFormat.unitRoundoff_eq_floatingPoint binary64Format_base, binary64Format_prec,
    FloatingPoint.unitRoundoff_def]; norm_num

/-- Extended 80-bit (`x86` extended precision) parameters in Dekker's integer-mantissa convention
(`β = 2, t = 64, E_min = -16445, E_max = 16320`). -/
def extended80Format : DekkerFormat := binaryFormat 64 (by decide) (-16445) 16320 (by decide)

@[simp, grind =] theorem extended80Format_base : extended80Format.base = 2 := by rfl
@[simp, grind =] theorem extended80Format_prec : extended80Format.prec = 64 := by rfl
@[simp, grind =] theorem extended80Format_emin : extended80Format.emin = -16445 := by rfl
@[simp, grind =] theorem extended80Format_emax : extended80Format.emax = 16320 := by rfl

/-- Unit roundoff `ε_80 = 2 ^ (-64)` of the extended 80-bit format. -/
theorem extended80Format_unitRoundoff : extended80Format.unitRoundoff = (2 : ℝ) ^ (-64 : ℤ) := by
  rw [DekkerFormat.unitRoundoff_eq_floatingPoint extended80Format_base, extended80Format_prec,
    FloatingPoint.unitRoundoff_def]; norm_num

/-- Concrete radix-`10` two-digit Dekker format (`β = 10, t = 2, E_min = -3, E_max = 3`). -/
def decimalExampleFormat : DekkerFormat :=
  { base := 10, prec := 2, emin := -3, emax := 3
    one_lt_base := by decide, one_le_prec := by decide, emin_lt_emax := by decide }

@[simp, grind =] theorem decimalExampleFormat_base : decimalExampleFormat.base = 10 := by rfl
@[simp, grind =] theorem decimalExampleFormat_prec : decimalExampleFormat.prec = 2 := by rfl
@[simp, grind =] theorem decimalExampleFormat_emin : decimalExampleFormat.emin = -3 := by rfl
@[simp, grind =] theorem decimalExampleFormat_emax : decimalExampleFormat.emax = 3 := by rfl

/-! ### Dekker representations and the representable real number set -/

/-- Representation `(m(x), e(x))` of `x = m(x) * β ^ e(x)` in Dekker's floating-point format `F`,
subject to `|m(x)| < M = β ^ t` and `E_min ≤ e(x) ≤ E_max`. -/
@[ext]
structure DekkerRepr (F : DekkerFormat) where
  /-- Integer mantissa `m(x) ∈ ℤ`. -/
  mant : ℤ
  /-- Integer exponent `e(x) ∈ ℤ`. -/
  exp : ℤ
  /-- Mantissa magnitude bound `|m(x)| < M = β ^ t`. -/
  abs_mant_lt : |mant| < F.mantBound
  /-- Lower exponent bound `E_min ≤ e(x)`. -/
  emin_le_exp : F.emin ≤ exp
  /-- Upper exponent bound `e(x) ≤ E_max`. -/
  exp_le_emax : exp ≤ F.emax

namespace DekkerRepr

/-- Inclusive mantissa magnitude bound `|m(x)| ≤ M - 1`. -/
theorem abs_mant_le_pred {F : DekkerFormat} (r : DekkerRepr F) : |r.mant| ≤ F.mantBound - 1 := by
  have := r.abs_mant_lt; omega

/-- Real number `m(x) * β ^ e(x)` represented by `r : DekkerRepr F`. -/
noncomputable def toReal {F : DekkerFormat} (r : DekkerRepr F) : ℝ :=
  (r.mant : ℝ) * (F.base : ℝ) ^ r.exp
theorem toReal_def {F : DekkerFormat} (r : DekkerRepr F) :
    r.toReal = (r.mant : ℝ) * (F.base : ℝ) ^ r.exp := by rfl

@[simp, grind =] theorem toReal_mk {F : DekkerFormat} (m e : ℤ) (hm : |m| < F.mantBound)
    (hlo : F.emin ≤ e) (hhi : e ≤ F.emax) :
    (DekkerRepr.mk m e hm hlo hhi).toReal = (m : ℝ) * (F.base : ℝ) ^ e := by rfl

/-- Absolute value `|r.toReal| = |r.mant| * β ^ r.exp`. -/
theorem abs_toReal {F : DekkerFormat} (r : DekkerRepr F) :
    |r.toReal| = (|r.mant| : ℝ) * (F.base : ℝ) ^ r.exp := by
  rw [toReal_def, abs_mul, ← Int.cast_abs, abs_of_pos (zpow_pos F.base_pos r.exp)]

/-- A Dekker representation evaluates to `0` if and only if its mantissa is `0`. -/
theorem toReal_eq_zero_iff {F : DekkerFormat} (r : DekkerRepr F) :
    r.toReal = 0 ↔ r.mant = 0 := by
  rw [toReal_def, mul_eq_zero]; simp [(zpow_pos F.base_pos r.exp).ne']

/-- Negated representation `(-m(x), e(x))` representing `-r.toReal`. -/
def neg {F : DekkerFormat} (r : DekkerRepr F) : DekkerRepr F where
  mant := -r.mant; exp := r.exp
  abs_mant_lt := by simpa using r.abs_mant_lt
  emin_le_exp := r.emin_le_exp; exp_le_emax := r.exp_le_emax

@[simp, grind =] theorem neg_mant {F : DekkerFormat} (r : DekkerRepr F) :
    r.neg.mant = -r.mant := by rfl
@[simp, grind =] theorem neg_exp {F : DekkerFormat} (r : DekkerRepr F) :
    r.neg.exp = r.exp := by rfl

/-- Evaluating the negated representation negates the underlying real value. -/
@[simp, grind =] theorem toReal_neg {F : DekkerFormat} (r : DekkerRepr F) :
    r.neg.toReal = -r.toReal := by
  rw [toReal_def, toReal_def, neg_mant, neg_exp, Int.cast_neg, neg_mul]

/-- Zero representation `(0, e)` in any valid exponent bin `E_min ≤ e ≤ E_max`. -/
def zeroAt (F : DekkerFormat) (e : ℤ) (hlo : F.emin ≤ e) (hhi : e ≤ F.emax) : DekkerRepr F where
  mant := 0; exp := e
  abs_mant_lt := by simpa using F.mantBound_pos
  emin_le_exp := hlo; exp_le_emax := hhi

@[simp, grind =] theorem zeroAt_mant (F : DekkerFormat) (e : ℤ) (hlo : F.emin ≤ e)
    (hhi : e ≤ F.emax) : (zeroAt F e hlo hhi).mant = 0 := by rfl
@[simp, grind =] theorem zeroAt_exp (F : DekkerFormat) (e : ℤ) (hlo : F.emin ≤ e)
    (hhi : e ≤ F.emax) : (zeroAt F e hlo hhi).exp = e := by rfl
@[simp, grind =] theorem toReal_zeroAt (F : DekkerFormat) (e : ℤ) (hlo : F.emin ≤ e)
    (hhi : e ≤ F.emax) : (zeroAt F e hlo hhi).toReal = 0 := by simp [toReal_def]

/-- Canonical zero representation `(0, E_min)` at the minimal exponent. -/
def zero (F : DekkerFormat) : DekkerRepr F := zeroAt F F.emin le_rfl F.emin_le_emax

@[simp, grind =] theorem zero_mant (F : DekkerFormat) : (zero F).mant = 0 := by rfl
@[simp, grind =] theorem zero_exp (F : DekkerFormat) : (zero F).exp = F.emin := by rfl
@[simp, grind =] theorem toReal_zero (F : DekkerFormat) : (zero F).toReal = 0 := by
  simp [toReal_def]

/-- Representation `(M - 1, E_max)` attaining `F.maxVal`. -/
def maxRepr (F : DekkerFormat) : DekkerRepr F where
  mant := F.mantBound - 1; exp := F.emax
  abs_mant_lt := by have := F.one_lt_mantBound; exact abs_lt.mpr ⟨by omega, by omega⟩
  emin_le_exp := F.emin_le_emax; exp_le_emax := le_rfl

@[simp, grind =] theorem maxRepr_mant (F : DekkerFormat) :
    (maxRepr F).mant = F.mantBound - 1 := by rfl
@[simp, grind =] theorem maxRepr_exp (F : DekkerFormat) : (maxRepr F).exp = F.emax := by rfl
@[simp, grind =] theorem toReal_maxRepr (F : DekkerFormat) : (maxRepr F).toReal = F.maxVal := by rfl

/-- Every Dekker representation satisfies `|r.toReal| ≤ F.maxVal`. -/
theorem abs_toReal_le_maxVal {F : DekkerFormat} (r : DekkerRepr F) : |r.toReal| ≤ F.maxVal := by
  rw [r.abs_toReal, F.maxVal_def]
  calc (|r.mant| : ℝ) * (F.base : ℝ) ^ r.exp
      ≤ ((F.mantBound - 1 : ℤ) : ℝ) * (F.base : ℝ) ^ r.exp :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast r.abs_mant_le_pred)
          (zpow_pos F.base_pos r.exp).le
    _ ≤ ((F.mantBound - 1 : ℤ) : ℝ) * (F.base : ℝ) ^ F.emax :=
        mul_le_mul_of_nonneg_left (zpow_le_zpow_right₀ F.one_lt_base_real.le r.exp_le_emax)
          (by have := F.one_lt_mantBound; exact_mod_cast (show (0 : ℤ) ≤ F.mantBound - 1 by omega))

end DekkerRepr

namespace DekkerFormat

/-- Set `{x : ℝ | ∃ r : DekkerRepr F, r.toReal = x}` of real numbers representable in Dekker's
floating-point format `F`. -/
def dekkerSet (F : DekkerFormat) : Set ℝ := {x : ℝ | ∃ r : DekkerRepr F, r.toReal = x}
theorem dekkerSet_def (F : DekkerFormat) :
    F.dekkerSet = {x : ℝ | ∃ r : DekkerRepr F, r.toReal = x} := by rfl

@[simp, grind =] theorem mem_dekkerSet_iff (F : DekkerFormat) {x : ℝ} :
    x ∈ F.dekkerSet ↔ ∃ r : DekkerRepr F, r.toReal = x := by rfl

/-- Explicit mantissa-exponent characterization of membership in `F.dekkerSet`. -/
theorem mem_dekkerSet_iff_exists_mant_exp (F : DekkerFormat) (x : ℝ) :
    x ∈ F.dekkerSet ↔
      ∃ m e : ℤ, |m| < F.mantBound ∧ F.emin ≤ e ∧ e ≤ F.emax ∧
        x = (m : ℝ) * (F.base : ℝ) ^ e := by
  rw [mem_dekkerSet_iff]
  exact ⟨fun ⟨r, hr⟩ ↦ ⟨r.mant, r.exp, r.abs_mant_lt, r.emin_le_exp, r.exp_le_emax,
      hr.symm.trans r.toReal_def⟩,
    fun ⟨m, e, hm, hlo, hhi, hx⟩ ↦ ⟨⟨m, e, hm, hlo, hhi⟩, (DekkerRepr.toReal_mk ..).trans hx.symm⟩⟩

/-- Zero belongs to `F.dekkerSet`. -/
theorem zero_mem_dekkerSet (F : DekkerFormat) : (0 : ℝ) ∈ F.dekkerSet :=
  ⟨DekkerRepr.zero F, DekkerRepr.toReal_zero F⟩

/-- The largest finite number `F.maxVal` belongs to `F.dekkerSet`. -/
theorem maxVal_mem_dekkerSet (F : DekkerFormat) : F.maxVal ∈ F.dekkerSet :=
  ⟨DekkerRepr.maxRepr F, DekkerRepr.toReal_maxRepr F⟩

/-- `F.dekkerSet` is closed under negation. -/
theorem neg_mem_dekkerSet {F : DekkerFormat} {x : ℝ} (hx : x ∈ F.dekkerSet) :
    -x ∈ F.dekkerSet := by rcases hx with ⟨r, rfl⟩; exact ⟨r.neg, r.toReal_neg⟩

/-- Negation symmetry `-x ∈ F.dekkerSet ↔ x ∈ F.dekkerSet`. -/
theorem neg_mem_dekkerSet_iff (F : DekkerFormat) (x : ℝ) : -x ∈ F.dekkerSet ↔ x ∈ F.dekkerSet :=
  ⟨fun h ↦ by simpa using neg_mem_dekkerSet h, neg_mem_dekkerSet⟩

/-- The smallest finite number `-F.maxVal` belongs to `F.dekkerSet`. -/
theorem neg_maxVal_mem_dekkerSet (F : DekkerFormat) : -F.maxVal ∈ F.dekkerSet :=
  neg_mem_dekkerSet F.maxVal_mem_dekkerSet

/-- Every element `x ∈ F.dekkerSet` is bounded in magnitude by `F.maxVal`. -/
theorem abs_le_maxVal_of_mem_dekkerSet {F : DekkerFormat} {x : ℝ} (hx : x ∈ F.dekkerSet) :
    |x| ≤ F.maxVal := by rcases hx with ⟨r, rfl⟩; exact r.abs_toReal_le_maxVal

/-- `F.dekkerSet` is nonempty. -/
theorem nonempty_dekkerSet (F : DekkerFormat) : F.dekkerSet.Nonempty := ⟨0, F.zero_mem_dekkerSet⟩

/-- `F.dekkerSet` is a finite subset of `ℝ`. -/
theorem finite_dekkerSet (F : DekkerFormat) : F.dekkerSet.Finite := by
  let S : Finset (ℤ × ℤ) :=
    Finset.Ioo (-F.mantBound) F.mantBound ×ˢ Finset.Icc F.emin F.emax
  refine (S.finite_toSet.image (fun p : ℤ × ℤ ↦ (p.1 : ℝ) * (F.base : ℝ) ^ p.2)).subset ?_
  intro x hx
  rcases (F.mem_dekkerSet_iff_exists_mant_exp x).mp hx with ⟨m, e, hm, hlo, hhi, rfl⟩
  refine ⟨(m, e), ?_, rfl⟩
  simp only [S, Finset.mem_coe, Finset.mem_product, Finset.mem_Ioo, Finset.mem_Icc]
  exact ⟨abs_lt.mp hm, hlo, hhi⟩

end DekkerFormat

/-! ### Normal and subnormal representations, bin shifting, and uniqueness -/

namespace DekkerRepr

/-- A Dekker representation `r` is normal if its mantissa has nonzero leading digit, i.e.,
`β ^ (t - 1) ≤ |r.mant|`. -/
def IsNormal {F : DekkerFormat} (r : DekkerRepr F) : Prop := F.normalLower ≤ |r.mant|
theorem isNormal_def {F : DekkerFormat} (r : DekkerRepr F) :
    r.IsNormal = (F.normalLower ≤ |r.mant|) := by rfl
@[simp, grind =] theorem isNormal_iff {F : DekkerFormat} (r : DekkerRepr F) :
    r.IsNormal ↔ F.normalLower ≤ |r.mant| := by rfl

/-- A Dekker representation `r` is subnormal as a representation if its leading mantissa digit is
zero, i.e., `|r.mant| < β ^ (t - 1)`. -/
def IsSubnormalRepr {F : DekkerFormat} (r : DekkerRepr F) : Prop := |r.mant| < F.normalLower
theorem isSubnormalRepr_def {F : DekkerFormat} (r : DekkerRepr F) :
    r.IsSubnormalRepr = (|r.mant| < F.normalLower) := by rfl
@[simp, grind =] theorem isSubnormalRepr_iff {F : DekkerFormat} (r : DekkerRepr F) :
    r.IsSubnormalRepr ↔ |r.mant| < F.normalLower := by rfl

/-- A representation fails to be normal if and only if it is a subnormal representation. -/
theorem not_isNormal_iff_isSubnormalRepr {F : DekkerFormat} (r : DekkerRepr F) :
    ¬ r.IsNormal ↔ r.IsSubnormalRepr := by simp [isNormal_iff, isSubnormalRepr_iff]

/-- Every Dekker representation is either normal or subnormal as a representation. -/
theorem isNormal_or_isSubnormalRepr {F : DekkerFormat} (r : DekkerRepr F) :
    r.IsNormal ∨ r.IsSubnormalRepr := le_or_gt F.normalLower |r.mant|

/-- Shifting a representation with at least `k` leading zero digits down by `k` exponent bins
yields an equivalent representation `(m * β ^ k, e - k)` with `k` trailing zero digits. -/
def shiftDown {F : DekkerFormat} (r : DekkerRepr F) (k : ℕ) (hk : k ≤ F.prec)
    (hm : |r.mant| < (F.base : ℤ) ^ (F.prec - k)) (he : F.emin ≤ r.exp - (k : ℤ)) :
    DekkerRepr F where
  mant := r.mant * (F.base : ℤ) ^ k
  exp := r.exp - (k : ℤ)
  abs_mant_lt := by
    have hpow_pos : (0 : ℤ) < (F.base : ℤ) ^ k := pow_pos F.base_pos_int k
    rw [abs_mul, abs_of_pos hpow_pos, F.mantBound_def]
    calc |r.mant| * (F.base : ℤ) ^ k
        < (F.base : ℤ) ^ (F.prec - k) * (F.base : ℤ) ^ k := mul_lt_mul_of_pos_right hm hpow_pos
      _ = (F.base : ℤ) ^ (F.prec - k + k) := (pow_add _ _ _).symm
      _ = (F.base : ℤ) ^ F.prec := by rw [Nat.sub_add_cancel hk]
  emin_le_exp := he
  exp_le_emax := by have := r.exp_le_emax; omega

@[simp, grind =] theorem shiftDown_mant {F : DekkerFormat} (r : DekkerRepr F) (k : ℕ)
    (hk : k ≤ F.prec) (hm : |r.mant| < (F.base : ℤ) ^ (F.prec - k))
    (he : F.emin ≤ r.exp - (k : ℤ)) :
    (r.shiftDown k hk hm he).mant = r.mant * (F.base : ℤ) ^ k := by rfl

@[simp, grind =] theorem shiftDown_exp {F : DekkerFormat} (r : DekkerRepr F) (k : ℕ)
    (hk : k ≤ F.prec) (hm : |r.mant| < (F.base : ℤ) ^ (F.prec - k))
    (he : F.emin ≤ r.exp - (k : ℤ)) :
    (r.shiftDown k hk hm he).exp = r.exp - (k : ℤ) := by rfl

/-- Shifting down by `k` bins preserves the represented real number `r.toReal`. -/
@[simp, grind =] theorem toReal_shiftDown {F : DekkerFormat} (r : DekkerRepr F) (k : ℕ)
    (hk : k ≤ F.prec) (hm : |r.mant| < (F.base : ℤ) ^ (F.prec - k))
    (he : F.emin ≤ r.exp - (k : ℤ)) :
    (r.shiftDown k hk hm he).toReal = r.toReal := by
  rw [toReal_def, shiftDown_mant, shiftDown_exp, toReal_def]; push_cast
  rw [mul_assoc, ← zpow_natCast, ← zpow_add₀ F.base_pos.ne']; congr 2; ring

/-- Single-bin downward shift `(m * β, e - 1)` of a subnormal representation with `E_min < e`. -/
def shiftDownOne {F : DekkerFormat} (r : DekkerRepr F) (hr : r.IsSubnormalRepr)
    (he : F.emin < r.exp) : DekkerRepr F :=
  r.shiftDown 1 F.one_le_prec (by simpa [F.normalLower_def] using hr) (by omega)

@[simp, grind =] theorem shiftDownOne_mant {F : DekkerFormat} (r : DekkerRepr F)
    (hr : r.IsSubnormalRepr) (he : F.emin < r.exp) :
    (r.shiftDownOne hr he).mant = r.mant * (F.base : ℤ) := by simp [shiftDownOne]
@[simp, grind =] theorem shiftDownOne_exp {F : DekkerFormat} (r : DekkerRepr F)
    (hr : r.IsSubnormalRepr) (he : F.emin < r.exp) :
    (r.shiftDownOne hr he).exp = r.exp - 1 := by rfl
@[simp, grind =] theorem toReal_shiftDownOne {F : DekkerFormat} (r : DekkerRepr F)
    (hr : r.IsSubnormalRepr) (he : F.emin < r.exp) :
    (r.shiftDownOne hr he).toReal = r.toReal := r.toReal_shiftDown 1 F.one_le_prec _ _

/-- Two representations separated by at least `t` exponent bins can represent the same real number
only when that real number is `0` (so bins `E` and `E - t` overlap only at `0`, and bins separated
by more than `t` share no nonzero numbers). -/
theorem toReal_eq_zero_of_exp_sub_ge_prec {F : DekkerFormat} {r₁ r₂ : DekkerRepr F}
    (hexp : (F.prec : ℤ) ≤ r₁.exp - r₂.exp) (heq : r₁.toReal = r₂.toReal) :
    r₁.toReal = 0 := by
  rw [r₁.toReal_eq_zero_iff]
  by_contra hm1
  have h1le : (1 : ℝ) ≤ (|r₁.mant| : ℝ) := by exact_mod_cast Int.one_le_abs hm1
  have hpow_ge : (F.mantBound : ℝ) ≤ (F.base : ℝ) ^ (r₁.exp - r₂.exp) := by
    rw [F.mantBound_def, Int.cast_pow, Int.cast_natCast, ← zpow_natCast]
    exact zpow_le_zpow_right₀ F.one_lt_base_real.le hexp
  have he2_pos : (0 : ℝ) < (F.base : ℝ) ^ r₂.exp := zpow_pos F.base_pos r₂.exp
  have hlt : |r₂.toReal| < |r₁.toReal| := by
    rw [r₁.abs_toReal, r₂.abs_toReal,
      show r₁.exp = (r₁.exp - r₂.exp) + r₂.exp by ring, zpow_add₀ F.base_pos.ne']
    calc (|r₂.mant| : ℝ) * (F.base : ℝ) ^ r₂.exp
        < (F.mantBound : ℝ) * (F.base : ℝ) ^ r₂.exp :=
          mul_lt_mul_of_pos_right (by exact_mod_cast r₂.abs_mant_lt) he2_pos
      _ ≤ (F.base : ℝ) ^ (r₁.exp - r₂.exp) * (F.base : ℝ) ^ r₂.exp :=
          mul_le_mul_of_nonneg_right hpow_ge he2_pos.le
      _ = 1 * ((F.base : ℝ) ^ (r₁.exp - r₂.exp) * (F.base : ℝ) ^ r₂.exp) := (one_mul _).symm
      _ ≤ (|r₁.mant| : ℝ) * ((F.base : ℝ) ^ (r₁.exp - r₂.exp) * (F.base : ℝ) ^ r₂.exp) :=
          mul_le_mul_of_nonneg_right h1le (mul_nonneg (zpow_pos F.base_pos _).le he2_pos.le)
  rw [heq] at hlt; exact lt_irrefl _ hlt

/-- If `r` is a normal representation and `e < r.exp`, then `M * β ^ e ≤ |r.toReal|`. -/
theorem IsNormal.mantBound_mul_zpow_le_abs_toReal_of_lt {F : DekkerFormat} {r : DekkerRepr F}
    (hr : r.IsNormal) {e : ℤ} (he : e < r.exp) :
    (F.mantBound : ℝ) * (F.base : ℝ) ^ e ≤ |r.toReal| := by
  have he1 : e + 1 ≤ r.exp := by omega
  rw [r.abs_toReal, ← F.normalLower_mul_base, Int.cast_mul, Int.cast_natCast, mul_assoc,
    ← zpow_one_add₀ F.base_pos.ne', add_comm 1 e]
  calc (F.normalLower : ℝ) * (F.base : ℝ) ^ (e + 1)
      ≤ (F.normalLower : ℝ) * (F.base : ℝ) ^ r.exp :=
        mul_le_mul_of_nonneg_left (zpow_le_zpow_right₀ F.one_lt_base_real.le he1)
          (by exact_mod_cast F.normalLower_pos.le)
    _ ≤ (|r.mant| : ℝ) * (F.base : ℝ) ^ r.exp :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hr) (zpow_pos F.base_pos r.exp).le

/-- Any representation `r₂` with strictly smaller exponent than a normal representation `r₁` has
strictly smaller magnitude `|r₂.toReal| < |r₁.toReal|`. -/
theorem abs_toReal_lt_of_exp_lt_of_isNormal {F : DekkerFormat} {r₁ r₂ : DekkerRepr F}
    (h₁ : r₁.IsNormal) (hexp : r₂.exp < r₁.exp) : |r₂.toReal| < |r₁.toReal| := by
  calc |r₂.toReal|
      = (|r₂.mant| : ℝ) * (F.base : ℝ) ^ r₂.exp := r₂.abs_toReal
    _ < (F.mantBound : ℝ) * (F.base : ℝ) ^ r₂.exp :=
        mul_lt_mul_of_pos_right (by exact_mod_cast r₂.abs_mant_lt) (zpow_pos F.base_pos r₂.exp)
    _ ≤ |r₁.toReal| := h₁.mantBound_mul_zpow_le_abs_toReal_of_lt hexp

/-- Uniqueness of normal representation: each real number in Dekker's format admits at most one
normal representation. -/
theorem isNormal_unique {F : DekkerFormat} {r₁ r₂ : DekkerRepr F}
    (h₁ : r₁.IsNormal) (h₂ : r₂.IsNormal) (heq : r₁.toReal = r₂.toReal) : r₁ = r₂ := by
  have hexp : r₁.exp = r₂.exp := by
    rcases lt_trichotomy r₁.exp r₂.exp with hlt | hEq | hgt
    · exfalso; have := abs_toReal_lt_of_exp_lt_of_isNormal h₂ hlt; rw [heq] at this
      exact lt_irrefl _ this
    · exact hEq
    · exfalso; have := abs_toReal_lt_of_exp_lt_of_isNormal h₁ hgt; rw [heq] at this
      exact lt_irrefl _ this
  have hmant : r₁.mant = r₂.mant := by
    rw [toReal_def, toReal_def, hexp] at heq
    exact_mod_cast mul_right_cancel₀ (zpow_pos F.base_pos r₂.exp).ne' heq
  exact DekkerRepr.ext hmant hexp

/-- Any normal representation satisfying `|r.toReal| < M * β ^ e` has exponent `r.exp ≤ e`. -/
theorem IsNormal.exp_le_of_abs_toReal_lt {F : DekkerFormat} {r : DekkerRepr F}
    (hr : r.IsNormal) {e : ℤ} (hbound : |r.toReal| < (F.mantBound : ℝ) * (F.base : ℝ) ^ e) :
    r.exp ≤ e := by
  by_contra hlt; push Not at hlt; linarith [hr.mantBound_mul_zpow_le_abs_toReal_of_lt hlt]

private lemma exists_normal_or_emin_of_natAbs {F : DekkerFormat} :
    ∀ (n : ℕ) (r : DekkerRepr F), (r.exp - F.emin).natAbs = n →
      (∃ r' : DekkerRepr F, r'.IsNormal ∧ r'.toReal = r.toReal) ∨
        (∃ r' : DekkerRepr F, r'.exp = F.emin ∧ r'.IsSubnormalRepr ∧ r'.toReal = r.toReal)
  | 0, r, hn => by
    have hexp : r.exp = F.emin := by
      have h0 : r.exp - F.emin = 0 := Int.natAbs_eq_zero.mp hn; omega
    exact r.isNormal_or_isSubnormalRepr.imp (fun h ↦ ⟨r, h, rfl⟩) (fun h ↦ ⟨r, hexp, h, rfl⟩)
  | n + 1, r, hn => by
    rcases r.isNormal_or_isSubnormalRepr with hnorm | hsub
    · exact Or.inl ⟨r, hnorm, rfl⟩
    · have hgt : F.emin < r.exp := by
        have := r.emin_le_exp
        have hne : r.exp - F.emin ≠ 0 := by intro h0; rw [h0] at hn; simp at hn
        omega
      let r' := r.shiftDownOne hsub hgt
      have hn' : (r'.exp - F.emin).natAbs = n := by
        have hnn : 0 ≤ r.exp - F.emin := by omega
        have hnn' : 0 ≤ r'.exp - F.emin := by simp [r']; omega
        have h1 : ((r.exp - F.emin).natAbs : ℤ) = (n + 1 : ℤ) := by exact_mod_cast hn
        rw [Int.natAbs_of_nonneg hnn] at h1
        have h2 : ((r'.exp - F.emin).natAbs : ℤ) = (n : ℤ) := by
          rw [Int.natAbs_of_nonneg hnn']; simp [r']; omega
        exact_mod_cast h2
      rcases exists_normal_or_emin_of_natAbs n r' hn' with
        ⟨r'', hn'', hval⟩ | ⟨r'', he'', hs'', hval⟩
      · exact Or.inl ⟨r'', hn'', hval.trans (r.toReal_shiftDownOne hsub hgt)⟩
      · exact Or.inr ⟨r'', he'', hs'', hval.trans (r.toReal_shiftDownOne hsub hgt)⟩

end DekkerRepr

/-! ### Subnormal numbers, proto-IEEE equivalence, and non-uniqueness witnesses -/

namespace DekkerFormat

/-- Every element of `F.dekkerSet` admits either a normal representation or a subnormal
representation at the minimal exponent `F.emin`. -/
theorem exists_normal_or_emin_repr {F : DekkerFormat} {x : ℝ} (hx : x ∈ F.dekkerSet) :
    (∃ r : DekkerRepr F, r.IsNormal ∧ r.toReal = x) ∨
      (∃ r : DekkerRepr F, r.exp = F.emin ∧ r.IsSubnormalRepr ∧ r.toReal = x) := by
  rcases hx with ⟨r, rfl⟩
  exact DekkerRepr.exists_normal_or_emin_of_natAbs (r.exp - F.emin).natAbs r rfl

/-- Any `x ∈ F.dekkerSet` bounded in magnitude by `M * β ^ e` with `E_min ≤ e` admits a
representation in `F` with exponent at most `e`. -/
theorem exists_repr_exp_le_of_abs_lt {F : DekkerFormat} {x : ℝ} (hx : x ∈ F.dekkerSet)
    {e : ℤ} (hlo : F.emin ≤ e) (hbound : |x| < (F.mantBound : ℝ) * (F.base : ℝ) ^ e) :
    ∃ r : DekkerRepr F, r.exp ≤ e ∧ r.toReal = x := by
  rcases F.exists_normal_or_emin_repr hx with ⟨r, hr, rfl⟩ | ⟨r, hexp, _, rfl⟩
  · exact ⟨r, hr.exp_le_of_abs_toReal_lt hbound, rfl⟩
  · exact ⟨r, hexp ▸ hlo, rfl⟩

/-- A nonzero real number in `F.dekkerSet` is subnormal if it admits no normal representation in
`F`. -/
def IsSubnormal (F : DekkerFormat) (x : ℝ) : Prop :=
  x ≠ 0 ∧ x ∈ F.dekkerSet ∧ ¬ ∃ r : DekkerRepr F, r.IsNormal ∧ r.toReal = x
theorem isSubnormal_def (F : DekkerFormat) (x : ℝ) :
    F.IsSubnormal x =
      (x ≠ 0 ∧ x ∈ F.dekkerSet ∧ ¬ ∃ r : DekkerRepr F, r.IsNormal ∧ r.toReal = x) := by rfl
@[simp, grind =] theorem isSubnormal_iff (F : DekkerFormat) (x : ℝ) :
    F.IsSubnormal x ↔
      x ≠ 0 ∧ x ∈ F.dekkerSet ∧ ¬ ∃ r : DekkerRepr F, r.IsNormal ∧ r.toReal = x := by rfl

/-- Set `{m * β ^ E_min | |m| < β ^ (t - 1)}` of numbers in `F.dekkerSet` admitting no normal
representation (comprising `0` together with all subnormal numbers). -/
def nonNormalSet (F : DekkerFormat) : Set ℝ :=
  {x : ℝ | ∃ m : ℤ, |m| < F.normalLower ∧ x = (m : ℝ) * (F.base : ℝ) ^ F.emin}
theorem nonNormalSet_def (F : DekkerFormat) :
    F.nonNormalSet =
      {x : ℝ | ∃ m : ℤ, |m| < F.normalLower ∧ x = (m : ℝ) * (F.base : ℝ) ^ F.emin} := by rfl
@[simp, grind =] theorem mem_nonNormalSet_iff (F : DekkerFormat) {x : ℝ} :
    x ∈ F.nonNormalSet ↔
      ∃ m : ℤ, |m| < F.normalLower ∧ x = (m : ℝ) * (F.base : ℝ) ^ F.emin := by rfl

/-- Elements of `F.dekkerSet` without a normal representation are precisely `F.nonNormalSet`. -/
theorem mem_dekkerSet_and_not_exists_isNormal_iff (F : DekkerFormat) (x : ℝ) :
    (x ∈ F.dekkerSet ∧ ¬ ∃ r : DekkerRepr F, r.IsNormal ∧ r.toReal = x) ↔
      x ∈ F.nonNormalSet := by
  constructor
  · rintro ⟨hx, hnot⟩
    rcases F.exists_normal_or_emin_repr hx with hnorm | ⟨r, hexp, hsub, rfl⟩
    · exact False.elim (hnot hnorm)
    · exact ⟨r.mant, hsub, by rw [DekkerRepr.toReal_def, hexp]⟩
  · rintro ⟨m, hm, rfl⟩
    refine ⟨⟨⟨m, F.emin, lt_trans hm F.normalLower_lt_mantBound, le_rfl, F.emin_le_emax⟩, rfl⟩,
      ?_⟩
    rintro ⟨r, hr, heq⟩
    have hemin_pos : (0 : ℝ) < (F.base : ℝ) ^ F.emin := zpow_pos F.base_pos F.emin
    have hlt : |(m : ℝ) * (F.base : ℝ) ^ F.emin| <
        (F.normalLower : ℝ) * (F.base : ℝ) ^ F.emin := by
      rw [abs_mul, ← Int.cast_abs, abs_of_pos hemin_pos]
      exact mul_lt_mul_of_pos_right (by exact_mod_cast hm) hemin_pos
    have hge : (F.normalLower : ℝ) * (F.base : ℝ) ^ F.emin ≤ |r.toReal| := by
      rw [r.abs_toReal]
      calc (F.normalLower : ℝ) * (F.base : ℝ) ^ F.emin
          ≤ (F.normalLower : ℝ) * (F.base : ℝ) ^ r.exp :=
            mul_le_mul_of_nonneg_left (zpow_le_zpow_right₀ F.one_lt_base_real.le r.emin_le_exp)
              (by exact_mod_cast F.normalLower_pos.le)
        _ ≤ (|r.mant| : ℝ) * (F.base : ℝ) ^ r.exp :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hr) (zpow_pos F.base_pos r.exp).le
    rw [heq] at hge; linarith

/-- Minimal-exponent characterization of subnormal numbers: `F.IsSubnormal x` holds if and only if
`x = m * β ^ E_min` for some nonzero integer `|m| < β ^ (t - 1)`. -/
theorem isSubnormal_iff_exists_emin (F : DekkerFormat) (x : ℝ) :
    F.IsSubnormal x ↔
      ∃ m : ℤ, m ≠ 0 ∧ |m| < F.normalLower ∧ x = (m : ℝ) * (F.base : ℝ) ^ F.emin := by
  rw [isSubnormal_def, F.mem_dekkerSet_and_not_exists_isNormal_iff, mem_nonNormalSet_iff]
  constructor
  · rintro ⟨hx0, m, hm, rfl⟩
    exact ⟨m, fun hm0 ↦ hx0 (by simp [hm0]), hm, rfl⟩
  · rintro ⟨m, hm0, hm, rfl⟩
    exact ⟨mul_ne_zero (Int.cast_ne_zero.mpr hm0) (zpow_pos F.base_pos F.emin).ne', m, hm, rfl⟩

/-- Proto-IEEE floating-point number set associated with format `F`, formed as the union of normal
numbers `{m * β ^ e | β ^ (t - 1) ≤ |m| < β ^ t, E_min ≤ e ≤ E_max}` and `F.nonNormalSet`. -/
def protoIEEESet (F : DekkerFormat) : Set ℝ :=
  {x : ℝ | ∃ m e : ℤ, F.normalLower ≤ |m| ∧ |m| < F.mantBound ∧
    F.emin ≤ e ∧ e ≤ F.emax ∧ x = (m : ℝ) * (F.base : ℝ) ^ e} ∪ F.nonNormalSet
theorem protoIEEESet_def (F : DekkerFormat) :
    F.protoIEEESet =
      {x : ℝ | ∃ m e : ℤ, F.normalLower ≤ |m| ∧ |m| < F.mantBound ∧
        F.emin ≤ e ∧ e ≤ F.emax ∧ x = (m : ℝ) * (F.base : ℝ) ^ e} ∪ F.nonNormalSet := by rfl

@[simp, grind =] theorem mem_protoIEEESet_iff (F : DekkerFormat) {x : ℝ} :
    x ∈ F.protoIEEESet ↔
      (∃ m e : ℤ, F.normalLower ≤ |m| ∧ |m| < F.mantBound ∧
        F.emin ≤ e ∧ e ≤ F.emax ∧ x = (m : ℝ) * (F.base : ℝ) ^ e) ∨
      x ∈ F.nonNormalSet := by
  rw [protoIEEESet_def, Set.mem_union, Set.mem_ofPred_eq]

/-- Equivalence of Dekker's floating-point number set and the proto-IEEE floating-point number
set. -/
theorem dekkerSet_eq_protoIEEESet (F : DekkerFormat) : F.dekkerSet = F.protoIEEESet := by
  ext x
  rw [mem_protoIEEESet_iff]
  constructor
  · intro hx
    rcases F.exists_normal_or_emin_repr hx with ⟨r, hr, rfl⟩ | ⟨r, hexp, hsub, rfl⟩
    · exact Or.inl ⟨r.mant, r.exp, hr, r.abs_mant_lt, r.emin_le_exp, r.exp_le_emax, r.toReal_def⟩
    · exact Or.inr ⟨r.mant, hsub, by rw [DekkerRepr.toReal_def, hexp]⟩
  · rintro (⟨m, e, _, hm, hlo, hhi, rfl⟩ | hnon)
    · exact ⟨⟨m, e, hm, hlo, hhi⟩, rfl⟩
    · exact ((F.mem_dekkerSet_and_not_exists_isNormal_iff x).mpr hnon).1

end DekkerFormat

/-- Subnormal representation `010_2 * 2 ^ (-3) = 1 / 4` at `E_min = -3` in `exampleFormat`. -/
def exampleSubnormalLow : DekkerRepr exampleFormat :=
  { mant := 2, exp := -3
    abs_mant_lt := by decide, emin_le_exp := by decide, exp_le_emax := by decide }

@[simp, grind =] theorem exampleSubnormalLow_mant : exampleSubnormalLow.mant = 2 := by rfl
@[simp, grind =] theorem exampleSubnormalLow_exp : exampleSubnormalLow.exp = -3 := by rfl

/-- Subnormal representation `001_2 * 2 ^ (-2) = 1 / 4` at `E_min + 1 = -2` in `exampleFormat`. -/
def exampleSubnormalHigh : DekkerRepr exampleFormat :=
  { mant := 1, exp := -2
    abs_mant_lt := by decide, emin_le_exp := by decide, exp_le_emax := by decide }

@[simp, grind =] theorem exampleSubnormalHigh_mant : exampleSubnormalHigh.mant = 1 := by rfl
@[simp, grind =] theorem exampleSubnormalHigh_exp : exampleSubnormalHigh.exp = -2 := by rfl

/-- Concrete witness that a subnormal number (`1 / 4` in `exampleFormat`) can admit multiple
distinct representations in Dekker's format. -/
theorem exists_subnormal_multiple_repr_exampleFormat :
    ∃ (x : ℝ) (r₁ r₂ : DekkerRepr exampleFormat),
      exampleFormat.IsSubnormal x ∧ r₁ ≠ r₂ ∧ r₁.toReal = x ∧ r₂.toReal = x := by
  refine ⟨(1 / 4 : ℝ), exampleSubnormalLow, exampleSubnormalHigh, ?_, ?_, ?_, ?_⟩
  · rw [DekkerFormat.isSubnormal_iff_exists_emin]; exact ⟨2, by decide, by decide, by norm_num⟩
  · intro h; have := congr_arg DekkerRepr.mant h; simp at this
  · rw [DekkerRepr.toReal_def]; norm_num [exampleSubnormalLow_mant, exampleSubnormalLow_exp]
  · rw [DekkerRepr.toReal_def]; norm_num [exampleSubnormalHigh_mant, exampleSubnormalHigh_exp]

/-- Normal representation `100_2 * 2 ^ (-2) = 1` with even mantissa `4` in `exampleFormat`. -/
def exampleParityEven : DekkerRepr exampleFormat :=
  { mant := 4, exp := -2
    abs_mant_lt := by decide, emin_le_exp := by decide, exp_le_emax := by decide }

@[simp, grind =] theorem exampleParityEven_mant : exampleParityEven.mant = 4 := by rfl
@[simp, grind =] theorem exampleParityEven_exp : exampleParityEven.exp = -2 := by rfl

/-- Subnormal representation `001_2 * 2 ^ 0 = 1` with odd mantissa `1` in `exampleFormat`. -/
def exampleParityOdd : DekkerRepr exampleFormat :=
  { mant := 1, exp := 0
    abs_mant_lt := by decide, emin_le_exp := by decide, exp_le_emax := by decide }

@[simp, grind =] theorem exampleParityOdd_mant : exampleParityOdd.mant = 1 := by rfl
@[simp, grind =] theorem exampleParityOdd_exp : exampleParityOdd.exp = 0 := by rfl

/-- Concrete witness that the same number (`1` in `exampleFormat`) admits both an even-mantissa
normal representation (`4 * 2 ^ (-2)`) and an odd-mantissa representation (`1 * 2 ^ 0`). -/
theorem exists_even_and_odd_mant_repr_exampleFormat :
    ∃ r₁ r₂ : DekkerRepr exampleFormat,
      r₁.IsNormal ∧ Even r₁.mant ∧ Odd r₂.mant ∧ r₁.toReal = 1 ∧ r₂.toReal = 1 := by
  refine ⟨exampleParityEven, exampleParityOdd, ?_, ⟨2, by simp⟩, ⟨0, by simp⟩, ?_, ?_⟩
  · simp [DekkerRepr.isNormal_iff]
  · rw [DekkerRepr.toReal_def]; norm_num [exampleParityEven_mant, exampleParityEven_exp]
  · rw [DekkerRepr.toReal_def]; norm_num [exampleParityOdd_mant, exampleParityOdd_exp]

/-! ### Bridge to canonical IEEE-754 `FloatingPoint` formats -/

/-- The unit roundoff of `binary32Format` equals `FloatingPoint.formatUnitRoundoff` for
`FloatingPoint.binary32Format`. -/
theorem binary32Format_unitRoundoff_eq_formatUnitRoundoff :
    binary32Format.unitRoundoff =
      FloatingPoint.formatUnitRoundoff FloatingPoint.binary32Format := by
  rw [DekkerFormat.unitRoundoff_eq_floatingPoint binary32Format_base,
    FloatingPoint.formatUnitRoundoff_def, binary32Format_prec,
    FloatingPoint.binary32Format_params.1]

/-- The unit roundoff of `binary64Format` equals `FloatingPoint.formatUnitRoundoff` for
`FloatingPoint.binary64Format`. -/
theorem binary64Format_unitRoundoff_eq_formatUnitRoundoff :
    binary64Format.unitRoundoff =
      FloatingPoint.formatUnitRoundoff FloatingPoint.binary64Format := by
  rw [DekkerFormat.unitRoundoff_eq_floatingPoint binary64Format_base,
    FloatingPoint.formatUnitRoundoff_def, binary64Format_prec,
    FloatingPoint.binary64Format_params.1]

private lemma isBinaryFloat_of_mant_zpow {p : ℕ} (hp : 1 ≤ p) (m e : ℤ)
    (hlo : 1 ≤ m.natAbs) (hhi : m.natAbs < 2 ^ p) :
    FloatingPoint.IsBinaryFloat p ((m : ℝ) * (2 : ℝ) ^ e) := by
  by_cases hnorm : 2 ^ (p - 1) ≤ m.natAbs
  · rw [FloatingPoint.isBinaryFloat_iff]
    exact Or.inr ⟨e + (p : ℤ) - 1, m, hnorm, hhi, by congr 2; ring⟩
  · have hlt : m.natAbs < 2 ^ (p - 1) := Nat.lt_of_not_ge hnorm
    have hpow : 2 * 2 ^ (p - 1) = 2 ^ p := by
      rw [← pow_succ', Nat.sub_add_cancel hp]
    have hm2_abs : (2 * m).natAbs = 2 * m.natAbs := by
      rw [Int.natAbs_mul]; rfl
    have hm2_lo : 1 ≤ (2 * m).natAbs := by omega
    have hm2_hi : (2 * m).natAbs < 2 ^ p := by omega
    have hval : (m : ℝ) * (2 : ℝ) ^ e = ((2 * m : ℤ) : ℝ) * (2 : ℝ) ^ (e - 1) := by
      rw [Int.cast_mul, Int.cast_ofNat, mul_comm (2 : ℝ) (m : ℝ), mul_assoc,
        ← zpow_one_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
      congr 2; ring
    rw [hval]
    exact isBinaryFloat_of_mant_zpow hp (2 * m) (e - 1) hm2_lo hm2_hi
termination_by 2 ^ p - m.natAbs
decreasing_by omega

/-- Every element of a radix-`2` Dekker format `F` belongs to the unbounded precision-`F.prec`
binary floating-point grid `FloatingPoint.IsBinaryFloat F.prec`. -/
theorem isBinaryFloat_of_mem_dekkerSet {F : DekkerFormat} (hb : F.base = 2)
    {x : ℝ} (hx : x ∈ F.dekkerSet) : FloatingPoint.IsBinaryFloat F.prec x := by
  rcases (F.mem_dekkerSet_iff_exists_mant_exp x).mp hx with ⟨m, e, hm, _, _, rfl⟩
  have hbase : (F.base : ℝ) = 2 := by exact_mod_cast hb
  rw [hbase]
  by_cases hm0 : m = 0
  · simp [hm0]
  · have hhi : m.natAbs < 2 ^ F.prec := by
      rw [F.mantBound_def, hb, Int.abs_eq_natAbs] at hm
      exact_mod_cast hm
    exact isBinaryFloat_of_mant_zpow F.one_le_prec m e (by omega) hhi

/-- For any radix-`2` Dekker format whose precision and shifted exponent range match an IEEE-754
`FloatingPoint.BinaryFormat`, membership in `F.dekkerSet` coincides with
`FloatingPoint.IsFiniteBinaryFloat fmt`. -/
theorem mem_dekkerSet_iff_isFiniteBinaryFloat {F : DekkerFormat}
    {fmt : FloatingPoint.BinaryFormat} (hb : F.base = 2) (hp : F.prec = fmt.precision)
    (hmin : F.emin = fmt.minNormalExponent - (fmt.fracBits : ℤ))
    (hmax : F.emax = fmt.maxNormalExponent - (fmt.fracBits : ℤ)) {x : ℝ} :
    x ∈ F.dekkerSet ↔ FloatingPoint.IsFiniteBinaryFloat fmt x := by
  rw [F.dekkerSet_eq_protoIEEESet, F.mem_protoIEEESet_iff, F.mem_nonNormalSet_iff,
    FloatingPoint.isFiniteBinaryFloat_iff]
  have hnorm : F.normalLower = (2 : ℤ) ^ fmt.fracBits := by
    rw [F.normalLower_def, hb, hp, FloatingPoint.BinaryFormat.precision_def]
    simp
  have hmant : F.mantBound = (2 : ℤ) ^ (fmt.fracBits + 1) := by
    rw [F.mantBound_def, hb, hp, FloatingPoint.BinaryFormat.precision_def]
    simp
  have hbase : (F.base : ℝ) = 2 := by exact_mod_cast hb
  constructor
  · rintro (⟨m, e, hmlo, hmhi, helo, hehi, rfl⟩ | ⟨m, hm, rfl⟩)
    · refine Or.inr (Or.inl ⟨e + (fmt.fracBits : ℤ), m, by omega, by omega, ?_, ?_, ?_⟩)
      · rw [hnorm, Int.abs_eq_natAbs] at hmlo; exact_mod_cast hmlo
      · rw [hmant, Int.abs_eq_natAbs] at hmhi; exact_mod_cast hmhi
      · rw [hbase]; congr 2; ring
    · by_cases hm0 : m = 0
      · exact Or.inl (by simp [hm0])
      · refine Or.inr (Or.inr ⟨m, by omega, ?_, ?_⟩)
        · rw [hnorm, Int.abs_eq_natAbs] at hm; exact_mod_cast hm
        · rw [hbase, hmin]
  · rintro (rfl | ⟨e, m, helo, hehi, hmlo, hmhi, rfl⟩ | ⟨m, _, hmhi, rfl⟩)
    · exact Or.inr ⟨0, by simpa using F.normalLower_pos, by simp⟩
    · refine Or.inl ⟨m, e - (fmt.fracBits : ℤ), ?_, ?_, by omega, by omega, ?_⟩
      · rw [hnorm, Int.abs_eq_natAbs]; exact_mod_cast hmlo
      · rw [hmant, Int.abs_eq_natAbs]; exact_mod_cast hmhi
      · rw [hbase]
    · refine Or.inr ⟨m, ?_, ?_⟩
      · rw [hnorm, Int.abs_eq_natAbs]; exact_mod_cast hmhi
      · rw [hbase, hmin]

/-- Membership in `binary32Format.dekkerSet` coincides with finite IEEE-754 single-precision
representability `FloatingPoint.IsFiniteBinaryFloat FloatingPoint.binary32Format`. -/
theorem mem_dekkerSet_binary32_iff_isFiniteBinaryFloat {x : ℝ} :
    x ∈ binary32Format.dekkerSet ↔
      FloatingPoint.IsFiniteBinaryFloat FloatingPoint.binary32Format x :=
  mem_dekkerSet_iff_isFiniteBinaryFloat binary32Format_base
    (by rw [binary32Format_prec, FloatingPoint.binary32Format_params.1])
    (by rw [binary32Format_emin, FloatingPoint.binary32Format_params.2.2.1,
      FloatingPoint.binary32Format_def]; decide)
    (by rw [binary32Format_emax, FloatingPoint.binary32Format_params.2.2.2,
      FloatingPoint.binary32Format_def]; decide)

/-- The representable real set `binary32Format.dekkerSet` equals the set of finite IEEE-754
`binary32` floating-point numbers. -/
theorem dekkerSet_binary32_eq_isFiniteBinaryFloat :
    binary32Format.dekkerSet =
      {x : ℝ | FloatingPoint.IsFiniteBinaryFloat FloatingPoint.binary32Format x} := by
  ext x
  exact mem_dekkerSet_binary32_iff_isFiniteBinaryFloat

/-- Membership in `binary64Format.dekkerSet` coincides with finite IEEE-754 double-precision
representability `FloatingPoint.IsFiniteBinaryFloat FloatingPoint.binary64Format`. -/
theorem mem_dekkerSet_binary64_iff_isFiniteBinaryFloat {x : ℝ} :
    x ∈ binary64Format.dekkerSet ↔
      FloatingPoint.IsFiniteBinaryFloat FloatingPoint.binary64Format x :=
  mem_dekkerSet_iff_isFiniteBinaryFloat binary64Format_base
    (by rw [binary64Format_prec, FloatingPoint.binary64Format_params.1])
    (by rw [binary64Format_emin, FloatingPoint.binary64Format_params.2.2.1,
      FloatingPoint.binary64Format_def]; decide)
    (by rw [binary64Format_emax, FloatingPoint.binary64Format_params.2.2.2,
      FloatingPoint.binary64Format_def]; decide)

/-- The representable real set `binary64Format.dekkerSet` equals the set of finite IEEE-754
`binary64` floating-point numbers. -/
theorem dekkerSet_binary64_eq_isFiniteBinaryFloat :
    binary64Format.dekkerSet =
      {x : ℝ | FloatingPoint.IsFiniteBinaryFloat FloatingPoint.binary64Format x} := by
  ext x
  exact mem_dekkerSet_binary64_iff_isFiniteBinaryFloat

end Papers.arxiv_2602_19452
