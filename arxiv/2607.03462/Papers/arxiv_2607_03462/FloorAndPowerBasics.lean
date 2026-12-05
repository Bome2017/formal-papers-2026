module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexandros V. Gerbessiotis, "Calculating
   the floor of y**(1/m)", arXiv:2607.03462, https://arxiv.org/abs/2607.03462. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.NthRootLemmas
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.Nat.Prime.Basic

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Floor, Ceiling, Logarithm, and Integer Power Foundations

This module formalizes the foundational arithmetic, floor/ceiling, base-2 logarithm, and
integer `m`-th root identities used in Alexandros V. Gerbessiotis, *Calculating the floor of
$y^{1/m}$* (`arXiv:2607.03462`). All results are proved under standard Lean axioms.

## Main declarations

- Real floor and ceiling inequalities:
  - `sub_one_lt_floor_le_self_le_ceil_lt_add_one`
  - `ceil_le_one_add_floor`
- Nested floor division identities:
  - `floor_floor_add_intCast_div_natCast`
  - `floor_floor_add_natCast_div_natCast`
- Real `m`-th root and integer power characterization (`Nat.nthRoot` bridge):
  - `rpow_inv_pos_of_pos`
  - `rpow_inv_pow_self`
  - `pow_le_iff_le_rpow_inv`
  - `lt_pow_iff_rpow_inv_lt`
  - `pow_le_and_lt_succ_pow_iff_rpow_inv`
  - `floor_rpow_inv_eq_iff`
  - `natFloor_rpow_inv_eq_iff`
  - `floor_rpow_inv_nonneg`
  - `floor_rpow_inv_eq_nthRoot`
  - `natFloor_rpow_inv_eq_nthRoot`
- Candidate solution verifier (`CheckCandidateSolution`):
  - `checkCandidateSolution`
  - `checkCandidateSolution_def`
  - `checkCandidateSolution_eq_true_iff`
  - `checkCandidateSolution_eq_false_iff`
  - `checkCandidateSolution_eq_true_iff_floor_rpow`
  - `checkCandidateSolution_eq_true_iff_nthRoot`
- Base-2 logarithm and integer ceiling logarithm bridges:
  - `nat_log_two_eq_floor_logb`
  - `ceilLog2Nat`
  - `ceilLog2Nat_def`
  - `ceilLog2Nat_eq_nat_clog`
  - `ceilLog2Nat_eq_ceil_logb`
  - `nat_log_two_le_ceilLog2Nat`
  - `ceilLog2Nat_le_nat_log_two_add_one`
  - `le_pow_ceilLog2Nat`
  - `rpow_inv_eq_two_pow_logb_div`
- Perfect-power predicate and logarithmic exponent bound:
  - `IsPerfectPower`
  - `isPerfectPower_def`
  - `isPerfectPower_iff`
  - `le_logb_two_of_pow_eq`
  - `le_nat_log_two_of_pow_eq`
  - `exists_pow_eq_iff_floor_rpow_pow`
  - `eq_natFloor_rpow_of_pow_eq`
  - `isPerfectPower_iff_exists_le_nat_log_two`
  - `isPerfectPower_iff_exists_prime_le_nat_log_two`

## Source correspondence

- `ag26arxv2a.tex` (compiled lines 31–1260):
  - Section 1 (lines 63–82, 100–102): `IsPerfectPower`, `le_logb_two_of_pow_eq`,
    `le_nat_log_two_of_pow_eq`, `exists_pow_eq_iff_floor_rpow_pow`,
    `eq_natFloor_rpow_of_pow_eq`, `isPerfectPower_iff_exists_le_nat_log_two`, and
    `isPerfectPower_iff_exists_prime_le_nat_log_two`.
  - Section 2, Eqs. `(pp1a)` and `(pp1b)` (lines 141–148):
    `sub_one_lt_floor_le_self_le_ceil_lt_add_one` and `ceil_le_one_add_floor`.
  - Section 2, Eqs. `(pp5)`–`(pp5c)` and shift-based $\lceil \lg y \rceil$ check (lines 217–246):
    `nat_log_two_eq_floor_logb`, `ceilLog2Nat`, `ceilLog2Nat_eq_ceil_logb`, and
    `rpow_inv_eq_two_pow_logb_div`.
  - Section 2, Eq. `(eqFloor)` and perfect-power shortcut (lines 597–613):
    `pow_le_iff_le_rpow_inv`, `lt_pow_iff_rpow_inv_lt`,
    `pow_le_and_lt_succ_pow_iff_rpow_inv`, `floor_rpow_inv_eq_iff`, and
    `natFloor_rpow_inv_eq_iff`.
  - Section 3, Eq. `(nnp1)`, Eq. `(npp5)`, and Algorithm `CF` (lines 724–729, 797–803,
    1157–1170): `floor_floor_add_intCast_div_natCast`,
    `floor_floor_add_natCast_div_natCast`, and `checkCandidateSolution`.

## Formalization notes

None.
-/

namespace Papers.arxiv_2607_03462

public section

/-! ### Floor and ceiling inequalities -/

/-- The standard floor and ceiling sandwich inequalities
`x - 1 < ⌊x⌋ ≤ x ≤ ⌈x⌉ < x + 1` for any real number `x`. -/
theorem sub_one_lt_floor_le_self_le_ceil_lt_add_one (x : ℝ) :
    x - 1 < (⌊x⌋ : ℝ) ∧ (⌊x⌋ : ℝ) ≤ x ∧ x ≤ (⌈x⌉ : ℝ) ∧ (⌈x⌉ : ℝ) < x + 1 :=
  ⟨Int.sub_one_lt_floor x, Int.floor_le x, Int.le_ceil x, Int.ceil_lt_add_one x⟩

/-- For any real number `x`, the ceiling satisfies `⌈x⌉ ≤ 1 + ⌊x⌋`. -/
theorem ceil_le_one_add_floor (x : ℝ) : ⌈x⌉ ≤ 1 + ⌊x⌋ := by
  linarith [Int.ceil_le_floor_add_one x]

/-! ### Nested floor division identities -/

private lemma floor_div_natCast_eq_floor_floor_div_natCast (a : ℝ) {n : ℕ} (hn : 0 < n) :
    ⌊a / (n : ℝ)⌋ = ⌊(⌊a⌋ : ℝ) / (n : ℝ)⌋ := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  refine eq_of_forall_le_iff fun z => ?_
  rw [Int.le_floor, le_div_iff₀ hn', Int.le_floor, le_div_iff₀ hn', ← Int.cast_natCast,
    ← Int.cast_mul, ← Int.le_floor, Int.cast_le]

/-- Nested floor division identity with an integer shift `k : ℤ` and a positive natural
divisor `n : ℕ`: `⌊(⌊x⌋ + k) / n⌋ = ⌊(x + k) / n⌋`. -/
theorem floor_floor_add_intCast_div_natCast (x : ℝ) (k : ℤ) {n : ℕ} (hn : 0 < n) :
    ⌊(((⌊x⌋ + k : ℤ) : ℝ) / (n : ℝ))⌋ = ⌊(x + (k : ℝ)) / (n : ℝ)⌋ := by
  rw [floor_div_natCast_eq_floor_floor_div_natCast (x + (k : ℝ)) hn, Int.floor_add_intCast]

/-- Nested floor division identity with a natural number shift `k : ℕ` and a positive natural
divisor `n : ℕ`: `⌊(⌊x⌋ + k) / n⌋ = ⌊(x + k) / n⌋`. -/
theorem floor_floor_add_natCast_div_natCast (x : ℝ) (k : ℕ) {n : ℕ} (hn : 0 < n) :
    ⌊(((⌊x⌋ : ℝ) + (k : ℝ)) / (n : ℝ))⌋ = ⌊(x + (k : ℝ)) / (n : ℝ)⌋ := by
  rw [← Int.cast_natCast k, ← Int.cast_add]
  exact floor_floor_add_intCast_div_natCast x (k : ℤ) hn

/-! ### Real `m`-th root and integer power characterization -/

/-- For a positive real `y` and any natural number `m`, the real `m`-th root `y ^ (1 / m)` is
strictly positive. -/
theorem rpow_inv_pos_of_pos {y : ℝ} (hy : 0 < y) (m : ℕ) : 0 < y ^ (1 / (m : ℝ)) :=
  Real.rpow_pos_of_pos hy _

/-- Raising `y ^ (1 / m)` to the `m`-th natural power recovers `y` for any `y ≥ 0` and
`m > 0`. -/
theorem rpow_inv_pow_self {y : ℝ} (hy : 0 ≤ y) {m : ℕ} (hm : 0 < m) :
    (y ^ (1 / (m : ℝ))) ^ m = y := by
  rw [one_div, Real.rpow_inv_natCast_pow hy hm.ne']

/-- For `m > 0` and natural numbers `x, y`, `x ^ m ≤ y ↔ x ≤ y ^ (1 / m)`. -/
theorem pow_le_iff_le_rpow_inv {y x m : ℕ} (hm : 0 < m) :
    x ^ m ≤ y ↔ (x : ℝ) ≤ (y : ℝ) ^ (1 / (m : ℝ)) := by
  rw [one_div, Real.le_rpow_inv_iff_of_pos (Nat.cast_nonneg x) (Nat.cast_nonneg y)
    (Nat.cast_pos.mpr hm), Real.rpow_natCast, ← Nat.cast_pow, Nat.cast_le]

/-- For `m > 0` and natural numbers `x, y`, `y < x ^ m ↔ y ^ (1 / m) < x`. -/
theorem lt_pow_iff_rpow_inv_lt {y x m : ℕ} (hm : 0 < m) :
    y < x ^ m ↔ (y : ℝ) ^ (1 / (m : ℝ)) < (x : ℝ) := by
  rw [one_div, Real.rpow_inv_lt_iff_of_pos (Nat.cast_nonneg y) (Nat.cast_nonneg x)
    (Nat.cast_pos.mpr hm), Real.rpow_natCast, ← Nat.cast_pow, Nat.cast_lt]

/-- Equivalence between the integer power bracket `x ^ m ≤ y < (x + 1) ^ m` and the real
`m`-th root bracket `x ≤ y ^ (1 / m) < x + 1` for `m > 0`. -/
theorem pow_le_and_lt_succ_pow_iff_rpow_inv {y x m : ℕ} (hm : 0 < m) :
    (x ^ m ≤ y ∧ y < (x + 1) ^ m) ↔
      ((x : ℝ) ≤ (y : ℝ) ^ (1 / (m : ℝ)) ∧ (y : ℝ) ^ (1 / (m : ℝ)) < ((x + 1 : ℕ) : ℝ)) :=
  and_congr (pow_le_iff_le_rpow_inv hm) (lt_pow_iff_rpow_inv_lt hm)

/-- Characterization of the integer-valued floor `⌊y ^ (1 / m)⌋ = x` via `x ^ m ≤ y < (x + 1) ^ m`
for `m > 0`. -/
theorem floor_rpow_inv_eq_iff {y x m : ℕ} (hm : 0 < m) :
    ⌊(y : ℝ) ^ (1 / (m : ℝ))⌋ = (x : ℤ) ↔ x ^ m ≤ y ∧ y < (x + 1) ^ m := by
  rw [Int.floor_eq_iff, Int.cast_natCast, ← Nat.cast_succ x,
    ← pow_le_and_lt_succ_pow_iff_rpow_inv hm]

/-- Characterization of the natural-valued floor `⌊y ^ (1 / m)⌋₊ = x` via
`x ^ m ≤ y < (x + 1) ^ m` for `m > 0`. -/
theorem natFloor_rpow_inv_eq_iff {y x m : ℕ} (hm : 0 < m) :
    ⌊(y : ℝ) ^ (1 / (m : ℝ))⌋₊ = x ↔ x ^ m ≤ y ∧ y < (x + 1) ^ m := by
  have hy : 0 ≤ (y : ℝ) ^ (1 / (m : ℝ)) := Real.rpow_nonneg (Nat.cast_nonneg y) _
  rw [Nat.floor_eq_iff hy, ← Nat.cast_succ x, ← pow_le_and_lt_succ_pow_iff_rpow_inv hm]

/-- The integer-valued floor `⌊y ^ (1 / m)⌋` is nonnegative for all natural numbers `y` and `m`. -/
theorem floor_rpow_inv_nonneg (y m : ℕ) : 0 ≤ ⌊(y : ℝ) ^ (1 / (m : ℝ))⌋ :=
  Int.floor_nonneg.mpr (Real.rpow_nonneg (Nat.cast_nonneg y) _)

/-- For `m > 0`, the integer-valued floor `⌊y ^ (1 / m)⌋` coincides with `(Nat.nthRoot m y : ℤ)`. -/
theorem floor_rpow_inv_eq_nthRoot {y m : ℕ} (hm : 0 < m) :
    ⌊(y : ℝ) ^ (1 / (m : ℝ))⌋ = (Nat.nthRoot m y : ℤ) :=
  (floor_rpow_inv_eq_iff hm).mpr
    ⟨Nat.pow_nthRoot_le (Or.inl hm.ne'), Nat.lt_pow_nthRoot_add_one hm.ne' y⟩

/-- For `m > 0`, the natural-valued floor `⌊y ^ (1 / m)⌋₊` coincides with `Nat.nthRoot m y`. -/
theorem natFloor_rpow_inv_eq_nthRoot {y m : ℕ} (hm : 0 < m) :
    ⌊(y : ℝ) ^ (1 / (m : ℝ))⌋₊ = Nat.nthRoot m y :=
  (natFloor_rpow_inv_eq_iff hm).mpr
    ⟨Nat.pow_nthRoot_le (Or.inl hm.ne'), Nat.lt_pow_nthRoot_add_one hm.ne' y⟩

/-! ### Candidate solution verifier -/

/-- Boolean verifier `CheckCandidateSolution(x, y, m)` testing whether `x = ⌊y ^ (1 / m)⌋`
via the integer power inequalities `x ^ m ≤ y` and `y < (x + 1) ^ m`. -/
@[expose] def checkCandidateSolution (x y m : ℕ) : Bool :=
  decide (x ^ m ≤ y ∧ y < (x + 1) ^ m)

/-- Unfolding lemma for `checkCandidateSolution`. -/
theorem checkCandidateSolution_def (x y m : ℕ) :
    checkCandidateSolution x y m = decide (x ^ m ≤ y ∧ y < (x + 1) ^ m) :=
  rfl

/-- `checkCandidateSolution x y m` returns `true` if and only if `x ^ m ≤ y ∧ y < (x + 1) ^ m`. -/
@[simp]
theorem checkCandidateSolution_eq_true_iff (x y m : ℕ) :
    checkCandidateSolution x y m = true ↔ x ^ m ≤ y ∧ y < (x + 1) ^ m := by
  rw [checkCandidateSolution_def]
  exact decide_eq_true_eq.to_iff

/-- `checkCandidateSolution x y m` returns `false` if and only if `y < x ^ m` or
`(x + 1) ^ m ≤ y`. -/
theorem checkCandidateSolution_eq_false_iff (x y m : ℕ) :
    checkCandidateSolution x y m = false ↔ y < x ^ m ∨ (x + 1) ^ m ≤ y := by
  rw [checkCandidateSolution_def, decide_eq_false_iff_not, not_and_or, not_le, not_lt]

/-- For `m > 0`, `checkCandidateSolution x y m = true` if and only if `⌊y ^ (1 / m)⌋ = x`. -/
theorem checkCandidateSolution_eq_true_iff_floor_rpow {x y m : ℕ} (hm : 0 < m) :
    checkCandidateSolution x y m = true ↔ ⌊(y : ℝ) ^ (1 / (m : ℝ))⌋ = (x : ℤ) := by
  rw [checkCandidateSolution_eq_true_iff, floor_rpow_inv_eq_iff hm]

/-- For `m > 0`, `checkCandidateSolution x y m = true` if and only if `Nat.nthRoot m y = x`. -/
theorem checkCandidateSolution_eq_true_iff_nthRoot {x y m : ℕ} (hm : 0 < m) :
    checkCandidateSolution x y m = true ↔ Nat.nthRoot m y = x := by
  rw [checkCandidateSolution_eq_true_iff_floor_rpow hm, floor_rpow_inv_eq_nthRoot hm,
    Nat.cast_inj]

/-! ### Base-2 logarithm and integer ceiling logarithm bridges -/

/-- For every positive natural number `y`, `(Nat.log 2 y : ℤ)` equals `⌊Real.logb 2 y⌋`. -/
theorem nat_log_two_eq_floor_logb {y : ℕ} (hy : 0 < y) :
    (Nat.log 2 y : ℤ) = ⌊Real.logb 2 (y : ℝ)⌋ := by
  have hy_pos : (0 : ℝ) < y := Nat.cast_pos.mpr hy
  have h12 : (1 : ℝ) < 2 := one_lt_two
  symm
  rw [Int.floor_eq_iff]
  refine ⟨?_, ?_⟩
  · rw [Int.cast_natCast, Real.le_logb_iff_rpow_le h12 hy_pos, Real.rpow_natCast]
    exact_mod_cast Nat.pow_log_le_self 2 hy.ne'
  · rw [Int.cast_natCast, ← Nat.cast_succ, Real.logb_lt_iff_lt_rpow h12 hy_pos,
      Real.rpow_natCast]
    exact_mod_cast Nat.lt_pow_succ_log_self Nat.one_lt_two y

/-- Natural-valued ceiling of the base-2 logarithm of `y`, computed by testing whether
`2 ^ Nat.log 2 y = y`. -/
@[expose] def ceilLog2Nat (y : ℕ) : ℕ :=
  if 2 ^ Nat.log 2 y = y then Nat.log 2 y else Nat.log 2 y + 1

/-- Unfolding lemma for `ceilLog2Nat`. -/
theorem ceilLog2Nat_def (y : ℕ) :
    ceilLog2Nat y = if 2 ^ Nat.log 2 y = y then Nat.log 2 y else Nat.log 2 y + 1 :=
  rfl

/-- For every positive natural number `y`, `ceilLog2Nat y` agrees with Mathlib's `Nat.clog 2 y`. -/
theorem ceilLog2Nat_eq_nat_clog {y : ℕ} (hy : 0 < y) : ceilLog2Nat y = Nat.clog 2 y := by
  rw [ceilLog2Nat_def]
  split_ifs with hpow
  · conv_rhs => rw [← hpow]
    rw [Nat.clog_pow 2 _ Nat.one_lt_two]
  · refine le_antisymm ?_ ?_
    · rw [Nat.succ_le_iff]
      exact (Nat.lt_clog_iff_pow_lt Nat.one_lt_two).mpr
        (lt_of_le_of_ne (Nat.pow_log_le_self 2 hy.ne') hpow)
    · exact (Nat.clog_le_iff_le_pow Nat.one_lt_two).mpr
        (Nat.lt_pow_succ_log_self Nat.one_lt_two y).le

/-- For every positive natural number `y`, `(ceilLog2Nat y : ℤ)` equals `⌈Real.logb 2 y⌉`. -/
theorem ceilLog2Nat_eq_ceil_logb {y : ℕ} (hy : 0 < y) :
    (ceilLog2Nat y : ℤ) = ⌈Real.logb 2 (y : ℝ)⌉ := by
  have hy_pos : (0 : ℝ) < y := Nat.cast_pos.mpr hy
  have h12 : (1 : ℝ) < 2 := one_lt_two
  rw [ceilLog2Nat_def]
  split_ifs with hpow
  · have hy_eq : (y : ℝ) = (2 : ℝ) ^ (Nat.log 2 y : ℝ) := by
      rw [Real.rpow_natCast]
      exact_mod_cast hpow.symm
    rw [hy_eq, Real.logb_rpow zero_lt_two (by norm_num : (2 : ℝ) ≠ 1), Int.ceil_natCast]
  · symm
    rw [Int.ceil_eq_iff]
    refine ⟨?_, ?_⟩
    · rw [Int.cast_natCast, Nat.cast_succ, add_sub_cancel_right,
        Real.lt_logb_iff_rpow_lt h12 hy_pos, Real.rpow_natCast]
      exact_mod_cast lt_of_le_of_ne (Nat.pow_log_le_self 2 hy.ne') hpow
    · rw [Int.cast_natCast, Real.logb_le_iff_le_rpow h12 hy_pos, Real.rpow_natCast]
      exact_mod_cast (Nat.lt_pow_succ_log_self Nat.one_lt_two y).le

/-- For every natural number `y`, `Nat.log 2 y ≤ ceilLog2Nat y`. -/
theorem nat_log_two_le_ceilLog2Nat (y : ℕ) : Nat.log 2 y ≤ ceilLog2Nat y := by
  rw [ceilLog2Nat_def]
  split_ifs
  · exact le_rfl
  · exact Nat.le_succ _

/-- For every natural number `y`, `ceilLog2Nat y ≤ Nat.log 2 y + 1`. -/
theorem ceilLog2Nat_le_nat_log_two_add_one (y : ℕ) : ceilLog2Nat y ≤ Nat.log 2 y + 1 := by
  rw [ceilLog2Nat_def]
  split_ifs
  · exact Nat.le_succ _
  · exact le_rfl

/-- For every positive natural number `y`, `y ≤ 2 ^ ceilLog2Nat y`. -/
theorem le_pow_ceilLog2Nat {y : ℕ} (hy : 0 < y) : y ≤ 2 ^ ceilLog2Nat y := by
  have hy_pos : (0 : ℝ) < y := Nat.cast_pos.mpr hy
  have h12 : (1 : ℝ) < 2 := one_lt_two
  have hceil : Real.logb 2 (y : ℝ) ≤ (ceilLog2Nat y : ℝ) := by
    have h := Int.le_ceil (Real.logb 2 (y : ℝ))
    rw [← ceilLog2Nat_eq_ceil_logb hy, Int.cast_natCast] at h
    exact h
  rw [Real.logb_le_iff_le_rpow h12 hy_pos, Real.rpow_natCast] at hceil
  exact_mod_cast hceil

/-- Representation of the real `m`-th root `y ^ (1 / m)` as the base-2 exponential
`2 ^ (Real.logb 2 y / m)` for any positive real `y`. -/
theorem rpow_inv_eq_two_pow_logb_div {y : ℝ} (hy : 0 < y) (m : ℝ) :
    y ^ (1 / m) = (2 : ℝ) ^ (Real.logb 2 y / m) := by
  conv_lhs => rw [← Real.rpow_logb zero_lt_two (by norm_num : (2 : ℝ) ≠ 1) hy]
  rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), mul_one_div]

/-! ### Perfect-power predicate and logarithmic exponent bound -/

/-- A natural number `y` is a perfect power if `y = x ^ m` for some natural numbers `x` and
`m > 1`. -/
@[expose] def IsPerfectPower (y : ℕ) : Prop := ∃ x m : ℕ, 1 < m ∧ x ^ m = y

/-- Unfolding equality for `IsPerfectPower`. -/
theorem isPerfectPower_def (y : ℕ) :
    IsPerfectPower y = ∃ x m : ℕ, 1 < m ∧ x ^ m = y :=
  rfl

/-- Logical equivalence unfolding `IsPerfectPower`. -/
theorem isPerfectPower_iff (y : ℕ) :
    IsPerfectPower y ↔ ∃ x m : ℕ, 1 < m ∧ x ^ m = y :=
  Iff.rfl

/-- If `y = x ^ m` with `2 ≤ x` and `1 < m`, then `m ≤ Real.logb 2 y`. -/
theorem le_logb_two_of_pow_eq {x y m : ℕ} (hx : 2 ≤ x) (hm : 1 < m) (h : y = x ^ m) :
    (m : ℝ) ≤ Real.logb 2 (y : ℝ) := by
  have hy_one : 1 < y := h ▸ Nat.one_lt_pow (zero_lt_one.trans hm).ne' (by omega)
  have hy_pos : (0 : ℝ) < y := Nat.cast_pos.mpr (zero_lt_one.trans hy_one)
  rw [Real.le_logb_iff_rpow_le one_lt_two hy_pos, Real.rpow_natCast, h]
  exact_mod_cast Nat.pow_le_pow_left hx m

/-- If `y = x ^ m` with `2 ≤ x` and `1 < m`, then `m ≤ Nat.log 2 y`. -/
theorem le_nat_log_two_of_pow_eq {x y m : ℕ} (hx : 2 ≤ x) (hm : 1 < m) (h : y = x ^ m) :
    m ≤ Nat.log 2 y := by
  have h_real : (m : ℝ) ≤ Real.logb 2 (y : ℝ) := le_logb_two_of_pow_eq hx hm h
  have hy_pos : 0 < y := by
    rw [h]
    exact Nat.pow_pos (by omega)
  have h_int : (m : ℤ) ≤ (Nat.log 2 y : ℤ) := by
    rw [nat_log_two_eq_floor_logb hy_pos]
    exact Int.le_floor.mpr h_real
  exact Nat.cast_le.mp h_int

/-- For `m > 0`, `y` is an `m`-th power of a natural number if and only if
`⌊y ^ (1 / m)⌋₊ ^ m = y`. -/
theorem exists_pow_eq_iff_floor_rpow_pow {y m : ℕ} (hm : 0 < m) :
    (∃ x : ℕ, x ^ m = y) ↔ (⌊(y : ℝ) ^ (1 / (m : ℝ))⌋₊) ^ m = y := by
  rw [natFloor_rpow_inv_eq_nthRoot hm, Nat.exists_pow_eq_iff']

/-- If `x ^ m = y` with `m > 0`, then `x = ⌊y ^ (1 / m)⌋₊`. -/
theorem eq_natFloor_rpow_of_pow_eq {x y m : ℕ} (hm : 0 < m) (h : x ^ m = y) :
    x = ⌊(y : ℝ) ^ (1 / (m : ℝ))⌋₊ := by
  rw [natFloor_rpow_inv_eq_nthRoot hm, ← h, Nat.nthRoot_pow hm.ne']

/-- For `y ≥ 2`, `y` is a perfect power if and only if there exists an exponent `m` with
`1 < m ≤ Nat.log 2 y` such that `⌊y ^ (1 / m)⌋₊ ^ m = y`. -/
theorem isPerfectPower_iff_exists_le_nat_log_two {y : ℕ} (hy : 2 ≤ y) :
    IsPerfectPower y ↔
      ∃ m : ℕ, 1 < m ∧ m ≤ Nat.log 2 y ∧ (⌊(y : ℝ) ^ (1 / (m : ℝ))⌋₊) ^ m = y := by
  rw [isPerfectPower_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨x, m, hm, hxm⟩
    have hx : 2 ≤ x := by
      rcases eq_or_ne x 0 with rfl | hx0
      · rw [zero_pow (by omega)] at hxm
        omega
      · rcases eq_or_ne x 1 with rfl | hx1
        · rw [one_pow] at hxm
          omega
        · omega
    refine ⟨m, hm, le_nat_log_two_of_pow_eq hx hm hxm.symm, ?_⟩
    exact (exists_pow_eq_iff_floor_rpow_pow (zero_lt_one.trans hm)).mp ⟨x, hxm⟩
  · rintro ⟨m, hm, _, hpow⟩
    exact ⟨⌊(y : ℝ) ^ (1 / (m : ℝ))⌋₊, m, hm, hpow⟩

/-- For `y ≥ 2`, `y` is a perfect power if and only if there exists a prime exponent `p` with
`p ≤ Nat.log 2 y` such that `⌊y ^ (1 / p)⌋₊ ^ p = y`. -/
theorem isPerfectPower_iff_exists_prime_le_nat_log_two {y : ℕ} (hy : 2 ≤ y) :
    IsPerfectPower y ↔
      ∃ p : ℕ, p.Prime ∧ p ≤ Nat.log 2 y ∧ (⌊(y : ℝ) ^ (1 / (p : ℝ))⌋₊) ^ p = y := by
  rw [isPerfectPower_iff_exists_le_nat_log_two hy]
  refine ⟨?_, ?_⟩
  · rintro ⟨m, hm, hm_log, hpow⟩
    obtain ⟨p, hp, hpm⟩ := Nat.exists_prime_and_dvd (by omega : m ≠ 1)
    rcases hpm with ⟨k, rfl⟩
    have hk : 0 < k := Nat.pos_of_ne_zero fun hk0 => by simp [hk0] at hm
    have hp_le : p ≤ Nat.log 2 y :=
      le_trans (Nat.le_mul_of_pos_right p hk) hm_log
    refine ⟨p, hp, hp_le, ?_⟩
    have hex : ∃ x : ℕ, x ^ p = y := by
      refine ⟨(⌊(y : ℝ) ^ (1 / ((p * k : ℕ) : ℝ))⌋₊) ^ k, ?_⟩
      rw [← pow_mul, mul_comm k p, hpow]
    exact (exists_pow_eq_iff_floor_rpow_pow hp.pos).mp hex
  · rintro ⟨p, hp, hp_log, hpow⟩
    exact ⟨p, hp.one_lt, hp_log, hpow⟩

end

end Papers.arxiv_2607_03462
