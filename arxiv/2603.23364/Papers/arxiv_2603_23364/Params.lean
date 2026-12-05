module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kyrylo Riabov, Serhii Kryvyi, "Canonical
   Byte-String Encoding for Finite-Ring Cryptosystems", arXiv:2603.23364 (v2),
   https://arxiv.org/abs/2603.23364. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Nat.Log
public import Mathlib.Order.Bounds.Defs
public import Mathlib.Order.Lattice.Nat

/-!
# Base-m-Len Codec Parameters

This module defines the numerical codec parameters, the supported-modulus predicate, and the
fixed-width header length for the base-`m`-len byte-to-residue codec parameterized by a word
width `w : ℕ`, together with the global state-window estimate, width-feasibility bounds, and
prefix-width minimality theorems.

## Main declarations

* `decoderLowerBound`, `decoderLowerBound_def`, `decoderLowerBound_zero`,
  `decoderLowerBound_zero_width`, `dvd_decoderLowerBound`, `decoderLowerBound_mul_le`,
  `decoderLowerBound_mul_lt`: the decoder renormalization lower bound
  `L = (((2 ^ w - 1) / m) / 256) * 256`, its divisibility by `256`, and the unconditional global
  estimate `L * m ≤ 2 ^ w - 1 < 2 ^ w`.
* `encoderThreshold`, `encoderThreshold_def`: the encoder renormalization threshold
  `(L / 256) * m - 1`.
* `IsSupportedModulus`, `isSupportedModulus_def`, `isSupportedModulus_iff`,
  `instDecidableIsSupportedModulus`, `isSupportedModulus_iff_bounds`, `IsSupportedModulus.two_le`,
  `IsSupportedModulus.pos`, `IsSupportedModulus.one_lt`,
  `IsSupportedModulus.le_decoderLowerBound`, `IsSupportedModulus.one_le_div_256`,
  `IsSupportedModulus.div_256_mul_eq`, `IsSupportedModulus.decoderLowerBound_lt_mul`,
  `IsSupportedModulus.decoderLowerBound_lt_pow`, `IsSupportedModulus.ten_le_width`,
  `IsSupportedModulus.gt_encoderThreshold_iff`, `IsSupportedModulus.le_encoderThreshold_iff`,
  `exists_isSupportedModulus_iff`, `maxSupportedModulus_eq`, `isSupportedModulus_max`,
  `not_isSupportedModulus_succ_max`: supported moduli `m` at word width `w` characterized by
  `2 ≤ m` and `256 ≤ decoderLowerBound w m` (equivalently `2 ≤ m ≤ (2 ^ w - 1) / 256`),
  with decidability, threshold/window inequalities, width feasibility `10 ≤ w`, and extremal
  modulus characterization `2 ^ (w - 8) - 1`.
* `prefixWidth`, `prefixWidth_def`, `pow_prefixWidth_ge`, `pow_lt_of_lt_prefixWidth`,
  `prefixWidth_pos`, `isLeast_prefixWidth`, `prefixWidth_eq_sInf`: the fixed-width base-`m` header
  length `k = Nat.clog m (2 ^ w)` and its characterization as the least exponent `j` with
  `2 ^ w ≤ m ^ j`.

## Source correspondence

* `article.tex` (`arXiv:2603.23364v2`):
  * `\label{def:supported-modulus}` — `IsSupportedModulus`, `isSupportedModulus_def`,
    `isSupportedModulus_iff`, `instDecidableIsSupportedModulus`, `isSupportedModulus_iff_bounds`,
    `IsSupportedModulus.*` projections and inequalities, `exists_isSupportedModulus_iff`,
    `maxSupportedModulus_eq`, `isSupportedModulus_max`, `not_isSupportedModulus_succ_max`.
  * `\label{def:prefix-width}` — `prefixWidth`, `prefixWidth_def`, `prefixWidth_pos`.
  * `\label{subsec:payload}` — `decoderLowerBound`, `decoderLowerBound_def`,
    `decoderLowerBound_zero`, `decoderLowerBound_zero_width`, `dvd_decoderLowerBound`,
    `encoderThreshold`, `encoderThreshold_def`.
  * `\label{thm:k-minimal}` — `pow_prefixWidth_ge`, `pow_lt_of_lt_prefixWidth`,
    `isLeast_prefixWidth`, `prefixWidth_eq_sInf`.
  * `\label{prop:state-window}` — `decoderLowerBound_mul_le`, `decoderLowerBound_mul_lt`
    (global estimate `L * m ≤ 2 ^ w - 1`).

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2603_23364

/-! ### Decoder Lower Bound and Encoder Threshold -/

/-- Decoder renormalization lower bound `L` at word width `w` and modulus `m`, defined as the
largest multiple of `256` not exceeding `(2 ^ w - 1) / m`. -/
def decoderLowerBound (w m : ℕ) : ℕ :=
  (((2 ^ w - 1) / m) / 256) * 256

/-- Definitional expansion of `decoderLowerBound`. -/
theorem decoderLowerBound_def (w m : ℕ) :
    decoderLowerBound w m = (((2 ^ w - 1) / m) / 256) * 256 :=
  rfl

/-- At `m = 0`, `decoderLowerBound w 0` evaluates to `0` under totalized natural division. -/
@[simp, grind =]
theorem decoderLowerBound_zero (w : ℕ) : decoderLowerBound w 0 = 0 := by
  simp [decoderLowerBound]

/-- At word width `w = 0`, `decoderLowerBound 0 m` evaluates to `0`. -/
theorem decoderLowerBound_zero_width (m : ℕ) : decoderLowerBound 0 m = 0 := by
  simp [decoderLowerBound]

/-- For all natural numbers `w` and `m`, `256` divides `decoderLowerBound w m`. -/
theorem dvd_decoderLowerBound (w m : ℕ) : 256 ∣ decoderLowerBound w m :=
  ⟨((2 ^ w - 1) / m) / 256, mul_comm _ 256⟩

/-- Unconditional global state-window estimate: for all natural numbers `w` and `m`,
`decoderLowerBound w m * m ≤ 2 ^ w - 1`. -/
theorem decoderLowerBound_mul_le (w m : ℕ) : decoderLowerBound w m * m ≤ 2 ^ w - 1 := by
  calc
    decoderLowerBound w m * m
        = (((2 ^ w - 1) / m) / 256) * 256 * m := rfl
    _ ≤ ((2 ^ w - 1) / m) * m :=
        Nat.mul_le_mul_right m (Nat.div_mul_le_self ((2 ^ w - 1) / m) 256)
    _ ≤ 2 ^ w - 1 := Nat.div_mul_le_self (2 ^ w - 1) m

/-- Strict `w`-bit upper bound on the state-window top: for all natural numbers `w` and `m`,
`decoderLowerBound w m * m < 2 ^ w`. -/
theorem decoderLowerBound_mul_lt (w m : ℕ) : decoderLowerBound w m * m < 2 ^ w :=
  lt_of_le_of_lt (decoderLowerBound_mul_le w m)
    (Nat.sub_lt (Nat.two_pow_pos w) (by decide : 0 < 1))

/-- Encoder renormalization threshold `(decoderLowerBound w m / 256) * m - 1` at word width `w`
and modulus `m`. -/
def encoderThreshold (w m : ℕ) : ℕ :=
  (decoderLowerBound w m / 256) * m - 1

/-- Definitional expansion of `encoderThreshold`. -/
theorem encoderThreshold_def (w m : ℕ) :
    encoderThreshold w m = (decoderLowerBound w m / 256) * m - 1 :=
  rfl

/-! ### Supported Moduli -/

/-- A modulus `m` is supported at word width `w` if `2 ≤ m` and `256 ≤ decoderLowerBound w m`. -/
def IsSupportedModulus (w m : ℕ) : Prop :=
  2 ≤ m ∧ 256 ≤ decoderLowerBound w m

/-- Definitional equality for `IsSupportedModulus`. -/
theorem isSupportedModulus_def (w m : ℕ) :
    IsSupportedModulus w m = (2 ≤ m ∧ 256 ≤ decoderLowerBound w m) :=
  rfl

/-- Logical characterization of `IsSupportedModulus`. -/
@[simp, grind =]
theorem isSupportedModulus_iff {w m : ℕ} :
    IsSupportedModulus w m ↔ 2 ≤ m ∧ 256 ≤ decoderLowerBound w m :=
  Iff.rfl

/-- Decidability of `IsSupportedModulus w m`. -/
instance instDecidableIsSupportedModulus (w m : ℕ) : Decidable (IsSupportedModulus w m) :=
  inferInstanceAs (Decidable (2 ≤ m ∧ 256 ≤ decoderLowerBound w m))

/-- Explicit upper-and-lower bound characterization of supported moduli: for all natural numbers
`w` and `m`, `IsSupportedModulus w m` holds if and only if `2 ≤ m` and `m ≤ (2 ^ w - 1) / 256`. -/
theorem isSupportedModulus_iff_bounds {w m : ℕ} :
    IsSupportedModulus w m ↔ 2 ≤ m ∧ m ≤ (2 ^ w - 1) / 256 := by
  rw [isSupportedModulus_iff, decoderLowerBound_def]
  constructor
  · rintro ⟨hm2, hL⟩
    have hm_pos : 0 < m := by omega
    have hdiv256 : 1 ≤ ((2 ^ w - 1) / m) / 256 := by
      by_contra h
      have h0 : ((2 ^ w - 1) / m) / 256 = 0 := by omega
      rw [h0, Nat.zero_mul] at hL
      omega
    have hdivm : 256 ≤ (2 ^ w - 1) / m :=
      (Nat.le_div_iff_mul_le (by decide : 0 < 256)).mp hdiv256
    have hmul : 256 * m ≤ 2 ^ w - 1 :=
      (Nat.le_div_iff_mul_le hm_pos).mp hdivm
    refine ⟨hm2, (Nat.le_div_iff_mul_le (by decide : 0 < 256)).mpr ?_⟩
    rw [Nat.mul_comm]
    exact hmul
  · rintro ⟨hm2, hm_ub⟩
    have hm_pos : 0 < m := by omega
    have hmul : 256 * m ≤ 2 ^ w - 1 := by
      have h := (Nat.le_div_iff_mul_le (by decide : 0 < 256)).mp hm_ub
      rwa [Nat.mul_comm] at h
    have hdivm : 256 ≤ (2 ^ w - 1) / m :=
      (Nat.le_div_iff_mul_le hm_pos).mpr hmul
    have hdiv256 : 1 ≤ ((2 ^ w - 1) / m) / 256 := by
      rw [Nat.le_div_iff_mul_le (by decide : 0 < 256), Nat.one_mul]
      exact hdivm
    refine ⟨hm2, ?_⟩
    calc
      256 = 1 * 256 := (Nat.one_mul 256).symm
      _ ≤ (((2 ^ w - 1) / m) / 256) * 256 := Nat.mul_le_mul_right 256 hdiv256

/-- Every supported modulus satisfies `2 ≤ m`. -/
theorem IsSupportedModulus.two_le {w m : ℕ} (hm : IsSupportedModulus w m) : 2 ≤ m :=
  hm.1

/-- Every supported modulus is strictly positive. -/
theorem IsSupportedModulus.pos {w m : ℕ} (hm : IsSupportedModulus w m) : 0 < m :=
  lt_of_lt_of_le (by decide) hm.two_le

/-- Every supported modulus satisfies `1 < m`. -/
theorem IsSupportedModulus.one_lt {w m : ℕ} (hm : IsSupportedModulus w m) : 1 < m :=
  hm.two_le

/-- For every supported modulus `m`, `256 ≤ decoderLowerBound w m`. -/
theorem IsSupportedModulus.le_decoderLowerBound {w m : ℕ} (hm : IsSupportedModulus w m) :
    256 ≤ decoderLowerBound w m :=
  hm.2

/-- For every supported modulus `m`, `1 ≤ decoderLowerBound w m / 256`. -/
theorem IsSupportedModulus.one_le_div_256 {w m : ℕ} (hm : IsSupportedModulus w m) :
    1 ≤ decoderLowerBound w m / 256 :=
  Nat.div_pos hm.le_decoderLowerBound (by decide)

/-- For every supported modulus `m`,
`(decoderLowerBound w m / 256) * 256 = decoderLowerBound w m`. -/
theorem IsSupportedModulus.div_256_mul_eq {w m : ℕ} (_hm : IsSupportedModulus w m) :
    (decoderLowerBound w m / 256) * 256 = decoderLowerBound w m :=
  Nat.div_mul_cancel (dvd_decoderLowerBound w m)

/-- For every supported modulus `m`, the normalization window `[L, L * m)` is nontrivial:
`decoderLowerBound w m < decoderLowerBound w m * m`. -/
theorem IsSupportedModulus.decoderLowerBound_lt_mul {w m : ℕ} (hm : IsSupportedModulus w m) :
    decoderLowerBound w m < decoderLowerBound w m * m := by
  have hL : 0 < decoderLowerBound w m := lt_of_lt_of_le (by decide) hm.le_decoderLowerBound
  calc
    decoderLowerBound w m = decoderLowerBound w m * 1 := (Nat.mul_one _).symm
    _ < decoderLowerBound w m * m := Nat.mul_lt_mul_of_pos_left hm.one_lt hL

/-- For every supported modulus `m`, the initial decoder lower bound fits in `w` bits:
`decoderLowerBound w m < 2 ^ w`. -/
theorem IsSupportedModulus.decoderLowerBound_lt_pow {w m : ℕ} (hm : IsSupportedModulus w m) :
    decoderLowerBound w m < 2 ^ w :=
  lt_trans hm.decoderLowerBound_lt_mul (decoderLowerBound_mul_lt w m)

/-- Any word width `w` admitting a supported modulus satisfies `10 ≤ w`. -/
theorem IsSupportedModulus.ten_le_width {w m : ℕ} (hm : IsSupportedModulus w m) : 10 ≤ w := by
  have h512 : 512 ≤ decoderLowerBound w m * m := by
    calc
      512 = 256 * 2 := by decide
      _ ≤ decoderLowerBound w m * m := Nat.mul_le_mul hm.le_decoderLowerBound hm.two_le
  have hsub : 512 ≤ 2 ^ w - 1 := le_trans h512 (decoderLowerBound_mul_le w m)
  have h513 : 513 ≤ 2 ^ w := by omega
  have hpow : 2 ^ 9 < 2 ^ w := lt_of_lt_of_le (by decide : 2 ^ 9 < 513) h513
  exact (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hpow

/-- For every supported modulus `m` and natural number `x`, `encoderThreshold w m < x` holds if
and only if `(decoderLowerBound w m / 256) * m ≤ x`. -/
theorem IsSupportedModulus.gt_encoderThreshold_iff {w m : ℕ} (hm : IsSupportedModulus w m)
    {x : ℕ} : encoderThreshold w m < x ↔ (decoderLowerBound w m / 256) * m ≤ x := by
  have hpos : 1 ≤ (decoderLowerBound w m / 256) * m :=
    Nat.mul_pos hm.one_le_div_256 hm.pos
  rw [encoderThreshold_def]
  omega

/-- For every supported modulus `m` and natural number `x`, `x ≤ encoderThreshold w m` holds if
and only if `x < (decoderLowerBound w m / 256) * m`. -/
theorem IsSupportedModulus.le_encoderThreshold_iff {w m : ℕ} (hm : IsSupportedModulus w m)
    {x : ℕ} : x ≤ encoderThreshold w m ↔ x < (decoderLowerBound w m / 256) * m := by
  have hpos : 1 ≤ (decoderLowerBound w m / 256) * m :=
    Nat.mul_pos hm.one_le_div_256 hm.pos
  rw [encoderThreshold_def]
  omega

/-- Existence of a supported modulus at word width `w` is equivalent to `10 ≤ w`. -/
theorem exists_isSupportedModulus_iff (w : ℕ) : (∃ m, IsSupportedModulus w m) ↔ 10 ≤ w := by
  constructor
  · rintro ⟨m, hm⟩
    exact hm.ten_le_width
  · intro hw
    refine ⟨2, isSupportedModulus_iff_bounds.mpr ⟨le_rfl, ?_⟩⟩
    have hpow : 2 ^ 10 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hw
    have hmul : 256 * 2 ≤ 2 ^ w - 1 := by omega
    rw [Nat.le_div_iff_mul_le (by decide : 0 < 256)]
    simpa [Nat.mul_comm] using hmul

/-- Exact formula for the upper bound `(2 ^ w - 1) / 256` whenever `8 ≤ w`. -/
theorem maxSupportedModulus_eq {w : ℕ} (hw : 8 ≤ w) :
    (2 ^ w - 1) / 256 = 2 ^ (w - 8) - 1 := by
  have hpow : 2 ^ w = 2 ^ (w - 8) * 256 := by
    calc
      2 ^ w = 2 ^ (w - 8 + 8) := by rw [Nat.sub_add_cancel hw]
      _ = 2 ^ (w - 8) * 2 ^ 8 := pow_add 2 (w - 8) 8
      _ = 2 ^ (w - 8) * 256 := by rw [show (2 ^ 8 : ℕ) = 256 by decide]
  have hpos : 1 ≤ 2 ^ (w - 8) := Nat.one_le_two_pow
  have hsplit : 2 ^ w - 1 = 255 + 256 * (2 ^ (w - 8) - 1) := by
    set a := 2 ^ (w - 8)
    omega
  rw [hsplit, Nat.add_mul_div_left _ _ (by decide : 0 < 256)]
  simp

/-- The maximum modulus `2 ^ (w - 8) - 1` is supported whenever `10 ≤ w`. -/
theorem isSupportedModulus_max {w : ℕ} (hw : 10 ≤ w) :
    IsSupportedModulus w (2 ^ (w - 8) - 1) := by
  refine isSupportedModulus_iff_bounds.mpr ⟨?_, ?_⟩
  · have hpow : 2 ^ 2 ≤ 2 ^ (w - 8) := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  · rw [maxSupportedModulus_eq (by omega)]

/-- The successor modulus `2 ^ (w - 8)` is never supported for `8 ≤ w`. -/
theorem not_isSupportedModulus_succ_max {w : ℕ} (hw : 8 ≤ w) :
    ¬ IsSupportedModulus w (2 ^ (w - 8)) := by
  intro hm
  have hle : 2 ^ (w - 8) ≤ (2 ^ w - 1) / 256 := (isSupportedModulus_iff_bounds.mp hm).2
  rw [maxSupportedModulus_eq hw] at hle
  have hpos : 1 ≤ 2 ^ (w - 8) := Nat.one_le_two_pow
  omega

/-! ### Fixed-Width Prefix Length and Minimality -/

/-- Fixed-width base-`m` header length `k = Nat.clog m (2 ^ w)`. -/
def prefixWidth (w m : ℕ) : ℕ :=
  Nat.clog m (2 ^ w)

/-- Definitional expansion of `prefixWidth`. -/
theorem prefixWidth_def (w m : ℕ) : prefixWidth w m = Nat.clog m (2 ^ w) :=
  rfl

/-- For every supported modulus `m` at word width `w`, `m ^ prefixWidth w m` covers the `w`-bit
range: `2 ^ w ≤ m ^ prefixWidth w m`. -/
theorem pow_prefixWidth_ge (w m : ℕ) (hm : IsSupportedModulus w m) :
    2 ^ w ≤ m ^ prefixWidth w m :=
  Nat.le_pow_clog hm.one_lt (2 ^ w)

/-- For every supported modulus `m` at word width `w` and every exponent `j < prefixWidth w m`,
`m ^ j < 2 ^ w`. -/
theorem pow_lt_of_lt_prefixWidth (w m : ℕ) (hm : IsSupportedModulus w m) {j : ℕ}
    (hj : j < prefixWidth w m) : m ^ j < 2 ^ w := by
  by_contra! hle
  have hle' : prefixWidth w m ≤ j := (Nat.clog_le_iff_le_pow hm.one_lt).mpr hle
  exact Nat.not_le_of_gt hj hle'

/-- For every supported modulus `m` at word width `w`, the fixed prefix width `prefixWidth w m`
is strictly positive. -/
theorem prefixWidth_pos (w m : ℕ) (hm : IsSupportedModulus w m) : 0 < prefixWidth w m := by
  have hw : 1 < 2 ^ w :=
    lt_of_lt_of_le (by decide : 1 < 2 ^ 10) (Nat.pow_le_pow_right (by decide) hm.ten_le_width)
  exact Nat.clog_pos hm.one_lt hw

/-- Minimality of `prefixWidth w m`: for every supported modulus `m` at word width `w`,
`prefixWidth w m` is the least natural number `j` satisfying `2 ^ w ≤ m ^ j`. -/
theorem isLeast_prefixWidth (w m : ℕ) (hm : IsSupportedModulus w m) :
    IsLeast { j : ℕ | 2 ^ w ≤ m ^ j } (prefixWidth w m) :=
  ⟨pow_prefixWidth_ge w m hm, fun _ hj ↦ (Nat.clog_le_iff_le_pow hm.one_lt).mpr hj⟩

/-- Set-infimum characterization of `prefixWidth w m`: for every supported modulus `m` at word
width `w`, `prefixWidth w m = sInf { j : ℕ | 2 ^ w ≤ m ^ j }`. -/
theorem prefixWidth_eq_sInf (w m : ℕ) (hm : IsSupportedModulus w m) :
    prefixWidth w m = sInf { j : ℕ | 2 ^ w ≤ m ^ j } :=
  (isLeast_prefixWidth w m hm).csInf_eq.symm

end Papers.arxiv_2603_23364
