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

public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Papers.arxiv_2607_03462.FloorAndPowerBasics

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify

/-!
# First Integer Newton-Raphson Approach (`FindFloor` / Algorithm `F1`)

This module formalizes Section 2 (`First approach`, Algorithm `F1` / `FindFloor`, Lemma 1, and
Examples 1–4) of Alexandros V. Gerbessiotis, *Calculating the floor of $y^{1/m}$*
(`arXiv:2607.03462`). All results are proved under standard Lean axioms.

## Main declarations

- Newton-Raphson function & integer step: `nrFun1`, `hasDerivAt_nrFun1`, `nrStep1Real`,
  `nrStep1Real_eq_rpow`, `nrStep1Int`, `nrStep1Int_eq_ediv`, `nrStep1Nat`, `nrStep1Nat_eq_nat`,
  `one_le_nrStep1Int`, `nrStep1Nat_pos`.
- Initial guess: `init1`, `two_le_init1`, `init1_eq_two_pow_floor_ceil`, `rpow_inv_le_init1`,
  `init1_le_two_mul_two_pow_ceil_div`, `init1_le_four_mul_rpow_inv`, `init1_logb_bounds_iff`,
  `exists_mul_mem_Icc_logb`.
- Power bounds & recurrence invariants: `pow_sub_pow_le_mul`, `mul_le_pow_sub_pow`, `seq1`,
  `seq1_pos`, `seq1_ge_floor_rpow`, `seq1_one_le_seq1_zero`, `seq1_one_ge_rpow_sub_one`,
  `seq1_succ_ge_rpow_sub_one`, `seq1_succ_le_of_ge_rpow`, `seq1_eq_floor_of_ge_and_not_lt`,
  `seq1_succ_ge_of_between`, `seq1_succ_ge_self_of_between`,
  `seq1_eq_floor_of_between_and_not_gt`.
- Cases 1–2, Algorithm `F1`, Lemma 1, & Examples 1–4: `seq1_case1_floor_mem`,
  `seq1_case2_floor_mem`, `exists_pow_eq_iff_candidate_pow_eq`, `findFloor1Loop`, `findFloor1`,
  `findFloor1LiteralLoop`, `findFloor1Literal`, `findFloor1_correct`, `findFloor1_eq_nthRoot`,
  `findFloor1Literal_eq_findFloor1`, `findFloor1Literal_correct`,
  `example1_seq1_and_findFloor1`–`example4_seq1_and_findFloor1`.

## Source correspondence

- `ag26arxv2a.tex` (compiled lines 109–691): Eqs. `(pp2)`–`(pp4)`,
  Eqs. `(pp5)`–`(pp5c)`, Eqs. `(pp6)`–`(pp10a)`, Lemmas `ppl1`, `ppl2`, `ppl1a`, `ppl2a`, Cases 1–2,
  perfect-power shortcut (lines 609–613), Algorithm `F1` (`FindFloor`), Lemma 1, and Examples 1–4.
  Note: `findFloor1Literal` reproduces the source pseudocode's literal `\Return{x_i}` in the
  `x_i + 1` candidate branches; because `seq1_ge_floor_rpow` guarantees
  `⌊y ^ (1 / m)⌋ ≤ seq1 y m i`, those branches are never reached on `seq1`, so
  `findFloor1Literal_eq_findFloor1` holds. For Examples 3–4 (`m = 7`), `init1` evaluates to `64`
  rather than the source text's displayed `32` (which lies below `y ^ (1 / 7)`).

## Formalization notes

- In `ag26arxv2a.tex`, Algorithm `F1` (`FindFloor`, lines 638–640
  and 646–648) prints `\Return{x_i}` instead of `\Return{x_i + 1}` when
  `CheckCandidateSolution(x_i + 1, y, m) = YES`, and line 621 swaps `x` and `y` in `\KwOut`.
  See `README.md#formalization-notes` and `ErrataCounterexamples.lean`.
-/

namespace Papers.arxiv_2607_03462

public section

/-! ### Newton-Raphson function and integer step -/

/-- Objective function `x ↦ (y : ℝ) - x ^ m` whose positive root is `y ^ (1 / m)`. -/
@[expose] def nrFun1 (y m : ℕ) (x : ℝ) : ℝ := (y : ℝ) - x ^ m

/-- Unfolding lemma for `nrFun1`. -/
theorem nrFun1_def (y m : ℕ) (x : ℝ) : nrFun1 y m x = (y : ℝ) - x ^ m := rfl

/-- Derivative of `nrFun1 y m` at `x`: `-(m * x ^ (m - 1))`. -/
theorem hasDerivAt_nrFun1 (y m : ℕ) (x : ℝ) :
    HasDerivAt (nrFun1 y m) (-((m : ℝ) * x ^ (m - 1))) x :=
  HasDerivAt.const_sub (y : ℝ) (hasDerivAt_pow m x)

/-- Real-valued Newton-Raphson update `x + (y - x ^ m) / (m * x ^ (m - 1))`. -/
@[expose] noncomputable def nrStep1Real (y m : ℕ) (x : ℝ) : ℝ :=
  x + ((y : ℝ) - x ^ m) / ((m : ℝ) * x ^ (m - 1))

/-- Unfolding lemma for `nrStep1Real`. -/
theorem nrStep1Real_def (y m : ℕ) (x : ℝ) :
    nrStep1Real y m x = x + ((y : ℝ) - x ^ m) / ((m : ℝ) * x ^ (m - 1)) := rfl

/-- Rewriting `(y : ℝ)` in `nrStep1Real` as `((y : ℝ) ^ (1 / m)) ^ m` for `m > 0`. -/
theorem nrStep1Real_eq_rpow (y m : ℕ) {x : ℝ} (hm : 0 < m) :
    nrStep1Real y m x =
      x + (((y : ℝ) ^ (1 / (m : ℝ))) ^ m - x ^ m) / ((m : ℝ) * x ^ (m - 1)) := by
  rw [nrStep1Real_def, rpow_inv_pow_self (Nat.cast_nonneg y) hm]

/-- Integer-valued Newton-Raphson update `x + ⌊(y - x ^ m) / (m * x ^ (m - 1))⌋`. -/
@[expose] noncomputable def nrStep1Int (y m : ℕ) (x : ℤ) : ℤ :=
  x + ⌊((y : ℝ) - (x : ℝ) ^ m) / ((m : ℝ) * (x : ℝ) ^ (m - 1))⌋

/-- Unfolding lemma for `nrStep1Int`. -/
theorem nrStep1Int_def (y m : ℕ) (x : ℤ) :
    nrStep1Int y m x = x + ⌊((y : ℝ) - (x : ℝ) ^ m) / ((m : ℝ) * (x : ℝ) ^ (m - 1))⌋ := rfl

private lemma floor_intCast_div_intCast_of_pos (a : ℤ) {b : ℤ} (hb : 0 < b) :
    ⌊(a : ℝ) / (b : ℝ)⌋ = a / b := by
  have hb' : (0 : ℝ) < (b : ℝ) := Int.cast_pos.mpr hb
  rw [Int.floor_eq_iff, le_div_iff₀ hb', div_lt_iff₀ hb']
  have hmod := Int.emod_lt_of_pos a hb; have hdiv := Int.mul_ediv_add_emod a b
  exact ⟨by exact_mod_cast Int.ediv_mul_le a hb.ne',
    by exact_mod_cast (by linarith : a < (a / b + 1) * b)⟩

/-- Equivalence between `nrStep1Int` and exact integer quotient division (`Int.ediv`) for `m > 0`
and `x > 0`. -/
theorem nrStep1Int_eq_ediv (y : ℕ) {m : ℕ} (hm : 0 < m) {x : ℤ} (hx : 0 < x) :
    nrStep1Int y m x = x + ((y : ℤ) - x ^ m) / ((m : ℤ) * x ^ (m - 1)) := by
  have hden : (0 : ℤ) < (m : ℤ) * x ^ (m - 1) := mul_pos (Int.natCast_pos.mpr hm) (pow_pos hx _)
  rw [nrStep1Int_def, ← floor_intCast_div_intCast_of_pos ((y : ℤ) - x ^ m) hden]
  push_cast; rfl

/-- Natural-number wrapper around `nrStep1Int`. -/
@[expose] noncomputable def nrStep1Nat (y m x : ℕ) : ℕ := (nrStep1Int y m (x : ℤ)).toNat

/-- Unfolding lemma for `nrStep1Nat`. -/
theorem nrStep1Nat_def (y m x : ℕ) : nrStep1Nat y m x = (nrStep1Int y m (x : ℤ)).toNat := rfl

private lemma mul_pow_pred_eq (a : ℕ) {m : ℕ} (hm : 0 < m) : a * a ^ (m - 1) = a ^ m := by
  cases m with | zero => omega | succ k => simp [pow_succ']

private lemma mul_pred_add_self (a : ℕ) {m : ℕ} (hm : 0 < m) : (m - 1) * a + a = m * a := by
  cases m with | zero => omega | succ k => simp [add_mul]

private lemma succ_mul_eq_pred_add (a : ℕ) {m : ℕ} (hm : 0 < m) :
    (a + 1) * m = (m - 1) * a + (a + m) := by
  cases m with | zero => omega | succ k => simp [add_mul, mul_add]; ring

private lemma nrStep1Int_eq_natCast (y : ℕ) {m : ℕ} (hm : 0 < m) {x : ℕ} (hx : 0 < x) :
    nrStep1Int y m (x : ℤ) = ((((m - 1) * x + y / x ^ (m - 1)) / m : ℕ) : ℤ) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hxm1_pos : (0 : ℝ) < (x : ℝ) ^ (m - 1) := pow_pos (Nat.cast_pos.mpr hx) _
  have hpow : (x : ℝ) ^ m = (x : ℝ) * (x : ℝ) ^ (m - 1) := by
    exact_mod_cast (mul_pow_pred_eq x hm).symm
  have hfrac : (x : ℝ) + ((y : ℝ) - (x : ℝ) ^ m) / ((m : ℝ) * (x : ℝ) ^ (m - 1)) =
      ((y : ℝ) / (x : ℝ) ^ (m - 1) + (((m - 1) * x : ℕ) : ℝ)) / (m : ℝ) := by
    rw [Nat.cast_mul, Nat.cast_sub hm, Nat.cast_one, hpow]
    field_simp [(mul_pos hm_pos hxm1_pos).ne', hm_pos.ne', hxm1_pos.ne']; ring
  have hdiv := floor_intCast_div_intCast_of_pos (y : ℤ)
    (Int.natCast_pos.mpr (@Nat.pow_pos x (m - 1) hx))
  rw [← Int.natCast_ediv] at hdiv; push_cast at hdiv
  have hout := floor_intCast_div_intCast_of_pos (((m - 1) * x + y / x ^ (m - 1) : ℕ) : ℤ)
    (Int.natCast_pos.mpr hm)
  rw [← Int.natCast_ediv] at hout; push_cast at hout
  rw [nrStep1Int_def, ← Int.floor_intCast_add, Int.cast_natCast, hfrac,
    ← floor_floor_add_natCast_div_natCast _ ((m - 1) * x) hm, hdiv]
  push_cast; rwa [add_comm]

/-- Pure natural-number formula `((m - 1) * x + y / x ^ (m - 1)) / m` for `nrStep1Nat` when
`m > 0` and `x > 0`. -/
theorem nrStep1Nat_eq_nat (y : ℕ) {m : ℕ} (hm : 0 < m) {x : ℕ} (hx : 0 < x) :
    nrStep1Nat y m x = ((m - 1) * x + y / x ^ (m - 1)) / m := by
  rw [nrStep1Nat_def, nrStep1Int_eq_natCast y hm hx, Int.toNat_natCast]

/-- For `y > 0`, `m > 1`, and `x > 0`, `nrStep1Int y m x ≥ 1`. -/
theorem one_le_nrStep1Int {y m x : ℕ} (hy : 0 < y) (hm : 1 < m) (hx : 0 < x) :
    (1 : ℤ) ≤ nrStep1Int y m (x : ℤ) := by
  have hm0 : 0 < m := lt_trans zero_lt_one hm
  rw [nrStep1Int_eq_natCast y hm0 hx, ← Int.natCast_one, Int.ofNat_le, Nat.one_le_div_iff hm0]
  rcases eq_or_ne x 1 with rfl | hx1
  · rw [one_pow, Nat.div_one, mul_one]; omega
  · have hx2 : 2 ≤ x := by omega
    have hm_eq : m - 1 + 1 = m := Nat.sub_add_cancel hm0
    exact le_trans (by nlinarith : m ≤ (m - 1) * x) (Nat.le_add_right _ _)

/-- For `y > 0`, `m > 1`, and `x > 0`, `nrStep1Nat y m x > 0`. -/
theorem nrStep1Nat_pos {y m x : ℕ} (hy : 0 < y) (hm : 1 < m) (hx : 0 < x) :
    0 < nrStep1Nat y m x := by
  rw [nrStep1Nat_def]; exact Int.lt_toNat.mpr (by exact_mod_cast one_le_nrStep1Int hy hm hx)

/-! ### Initial guess `init1` -/

/-- Initial power-of-two guess `2 ^ (1 + ⌈lg y⌉ / m)` for the first algorithm. -/
@[expose] def init1 (y m : ℕ) : ℕ := 2 ^ (1 + ceilLog2Nat y / m)

/-- Unfolding lemma for `init1`. -/
theorem init1_def (y m : ℕ) : init1 y m = 2 ^ (1 + ceilLog2Nat y / m) := rfl

/-- The initial guess `init1 y m` is always at least `2`. -/
theorem two_le_init1 (y m : ℕ) : 2 ≤ init1 y m := by
  rw [init1_def]
  exact le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) (Nat.le_add_right 1 _))

/-- Real-valued representation of `init1 y m` in terms of `⌊⌈Real.logb 2 y⌉ / m⌋`. -/
theorem init1_eq_two_pow_floor_ceil {y m : ℕ} (hy : 0 < y) (hm : 0 < m) :
    (init1 y m : ℝ) = (2 : ℝ) ^ (1 + ⌊(⌈Real.logb 2 (y : ℝ)⌉ : ℝ) / (m : ℝ)⌋) := by
  have hdiv : ((ceilLog2Nat y / m : ℕ) : ℤ) = ⌊(⌈Real.logb 2 (y : ℝ)⌉ : ℝ) / (m : ℝ)⌋ := by
    rw [Int.natCast_ediv, ← floor_intCast_div_intCast_of_pos (ceilLog2Nat y : ℤ)
      (Int.natCast_pos.mpr hm), ← ceilLog2Nat_eq_ceil_logb hy]; push_cast; rfl
  rw [init1_def, Nat.cast_pow, Nat.cast_ofNat, ← zpow_natCast]
  congr 1; rw [Nat.cast_add, Nat.cast_one, hdiv]

/-- For `y > 0` and `m > 1`, `y ^ (1 / m) ≤ init1 y m`. -/
theorem rpow_inv_le_init1 {y m : ℕ} (hy : 0 < y) (hm : 1 < m) :
    (y : ℝ) ^ (1 / (m : ℝ)) ≤ (init1 y m : ℝ) := by
  have hm0 : 0 < m := lt_trans zero_lt_one hm
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm0
  rw [init1_eq_two_pow_floor_ceil hy hm0, rpow_inv_eq_two_pow_logb_div (Nat.cast_pos.mpr hy),
    ← Real.rpow_intCast]
  apply Real.rpow_le_rpow_of_exponent_le one_le_two
  have h1 := div_le_div_of_nonneg_right (Int.le_ceil (Real.logb 2 (y : ℝ))) hm_pos.le
  have h2 : (⌈Real.logb 2 (y : ℝ)⌉ : ℝ) / (m : ℝ) ≤
      ((1 + ⌊(⌈Real.logb 2 (y : ℝ)⌉ : ℝ) / (m : ℝ)⌋ : ℤ) : ℝ) := by
    push_cast; linarith [Int.lt_floor_add_one ((⌈Real.logb 2 (y : ℝ)⌉ : ℝ) / (m : ℝ))]
  exact h1.trans h2

/-- Upper bound `init1 y m ≤ 2 * 2 ^ (⌈Real.logb 2 y⌉ / m)` for `y > 0` and `m > 0`. -/
theorem init1_le_two_mul_two_pow_ceil_div {y m : ℕ} (hy : 0 < y) (hm : 0 < m) :
    (init1 y m : ℝ) ≤ 2 * (2 : ℝ) ^ ((⌈Real.logb 2 (y : ℝ)⌉ : ℝ) / (m : ℝ)) := by
  rw [init1_eq_two_pow_floor_ceil hy hm, ← Real.rpow_intCast, Int.cast_add, Int.cast_one,
    Real.rpow_add zero_lt_two, Real.rpow_one]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le one_le_two (Int.floor_le _))
    zero_le_two

/-- Linear upper bound `init1 y m ≤ 4 * y ^ (1 / m)` for `y > 0` and `m > 1`. -/
theorem init1_le_four_mul_rpow_inv {y m : ℕ} (hy : 0 < y) (hm : 1 < m) :
    (init1 y m : ℝ) ≤ 4 * (y : ℝ) ^ (1 / (m : ℝ)) := by
  have hm0 : 0 < m := lt_trans zero_lt_one hm
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm0
  have hinv : 1 / (m : ℝ) ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast hm0) hm_pos.le
  calc (init1 y m : ℝ) ≤ 2 * (2 : ℝ) ^ ((⌈Real.logb 2 (y : ℝ)⌉ : ℝ) / (m : ℝ)) :=
        init1_le_two_mul_two_pow_ceil_div hy hm0
    _ ≤ 2 * (2 : ℝ) ^ (Real.logb 2 (y : ℝ) / (m : ℝ) + 1) := by
        refine mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_le one_le_two ?_) zero_le_two
        have hd := div_le_div_of_nonneg_right (Int.ceil_lt_add_one (Real.logb 2 (y : ℝ))).le
          hm_pos.le
        rw [add_div] at hd; linarith
    _ = 4 * (y : ℝ) ^ (1 / (m : ℝ)) := by
        rw [Real.rpow_add zero_lt_two, Real.rpow_one,
          ← rpow_inv_eq_two_pow_logb_div (Nat.cast_pos.mpr hy)]; ring

/-- Equivalence between the real interval bounds on `x₀` and the base-2 logarithm bounds
`logb 2 y ≤ m * logb 2 x₀ ≤ m + ⌈logb 2 y⌉`. -/
theorem init1_logb_bounds_iff {y m x₀ : ℕ} (hy : 0 < y) (hm : 0 < m) (hx₀ : 0 < x₀) :
    ((y : ℝ) ^ (1 / (m : ℝ)) ≤ (x₀ : ℝ) ∧
        (x₀ : ℝ) ≤ 2 * (2 : ℝ) ^ ((⌈Real.logb 2 (y : ℝ)⌉ : ℝ) / (m : ℝ))) ↔
      (Real.logb 2 (y : ℝ) ≤ (m : ℝ) * Real.logb 2 (x₀ : ℝ) ∧
        (m : ℝ) * Real.logb 2 (x₀ : ℝ) ≤ (m : ℝ) + (⌈Real.logb 2 (y : ℝ)⌉ : ℝ)) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hx₀_eq : (x₀ : ℝ) = (2 : ℝ) ^ Real.logb 2 (x₀ : ℝ) :=
    (Real.rpow_logb zero_lt_two (by norm_num) (Nat.cast_pos.mpr hx₀)).symm
  have hrhs_eq : 2 * (2 : ℝ) ^ ((⌈Real.logb 2 (y : ℝ)⌉ : ℝ) / (m : ℝ)) =
      (2 : ℝ) ^ (((m : ℝ) + (⌈Real.logb 2 (y : ℝ)⌉ : ℝ)) / (m : ℝ)) := by
    rw [show ((m : ℝ) + (⌈Real.logb 2 (y : ℝ)⌉ : ℝ)) / (m : ℝ) =
      1 + (⌈Real.logb 2 (y : ℝ)⌉ : ℝ) / (m : ℝ) by field_simp [hm_pos.ne'],
      Real.rpow_add zero_lt_two, Real.rpow_one]
  rw [rpow_inv_eq_two_pow_logb_div (Nat.cast_pos.mpr hy), hrhs_eq]
  conv_lhs => rw [hx₀_eq]
  rw [Real.rpow_le_rpow_left_iff one_lt_two, Real.rpow_le_rpow_left_iff one_lt_two,
    div_le_iff₀' hm_pos, le_div_iff₀' hm_pos]

/-- Existence of an integer `k` with `m * k` lying in `[logb 2 y, m + ⌈logb 2 y⌉]`. -/
theorem exists_mul_mem_Icc_logb {y m : ℕ} (hy : 0 < y) (hm : 0 < m) :
    ∃ k : ℕ, Real.logb 2 (y : ℝ) ≤ (m : ℝ) * (k : ℝ) ∧
      (m : ℝ) * (k : ℝ) ≤ (m : ℝ) + (⌈Real.logb 2 (y : ℝ)⌉ : ℝ) := by
  have hceil : (ceilLog2Nat y : ℝ) = (⌈Real.logb 2 (y : ℝ)⌉ : ℝ) := by
    exact_mod_cast ceilLog2Nat_eq_ceil_logb hy
  have hdiv := Nat.div_add_mod (ceilLog2Nat y) m
  have hmod := Nat.mod_lt (ceilLog2Nat y) hm
  have hmul : m * (ceilLog2Nat y / m) ≤ ceilLog2Nat y := Nat.mul_div_le _ _
  refine ⟨1 + ceilLog2Nat y / m, ?_, ?_⟩
  · have hreal : (ceilLog2Nat y : ℝ) ≤ (m : ℝ) * ((1 + ceilLog2Nat y / m : ℕ) : ℝ) := by
      exact_mod_cast (by nlinarith : ceilLog2Nat y ≤ m * (1 + ceilLog2Nat y / m))
    rw [hceil] at hreal; exact (Int.le_ceil _).trans hreal
  · have hreal : (m : ℝ) * ((1 + ceilLog2Nat y / m : ℕ) : ℝ) ≤ (m : ℝ) + (ceilLog2Nat y : ℝ) := by
      exact_mod_cast (by linarith : m * (1 + ceilLog2Nat y / m) ≤ m + ceilLog2Nat y)
    rwa [hceil] at hreal

/-! ### Power-difference bounds and iteration sequence `seq1` -/

/-- Upper bound `x ^ m - Y ^ m ≤ (x - Y) * m * x ^ (m - 1)` for `0 ≤ Y ≤ x` and `m > 0`. -/
theorem pow_sub_pow_le_mul {x Y : ℝ} (hY : 0 ≤ Y) (hx : Y ≤ x) {m : ℕ} (hm : 0 < m) :
    x ^ m - Y ^ m ≤ (x - Y) * (m : ℝ) * x ^ (m - 1) := by
  induction m, hm using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    have h1 := mul_le_mul_of_nonneg_left ih (hY.trans hx)
    have h2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hY hx k) (sub_nonneg.mpr hx)
    have hpow : x * x ^ (k - 1) = x ^ k := by conv_rhs => rw [← Nat.sub_add_cancel hk, pow_succ']
    calc x ^ (k + 1) - Y ^ (k + 1) = x * (x ^ k - Y ^ k) + (x - Y) * Y ^ k := by ring
      _ ≤ x * ((x - Y) * (k : ℝ) * x ^ (k - 1)) + (x - Y) * x ^ k := add_le_add h1 h2
      _ = (x - Y) * ((k + 1 : ℕ) : ℝ) * x ^ (k + 1 - 1) := by
            rw [Nat.add_sub_cancel, Nat.cast_succ]; linear_combination (x - Y) * (k : ℝ) * hpow

/-- Lower bound `(Y - x) * m * x ^ (m - 1) ≤ Y ^ m - x ^ m` for `0 ≤ x ≤ Y` and `m > 0`. -/
theorem mul_le_pow_sub_pow {x Y : ℝ} (hx : 0 ≤ x) (hY : x ≤ Y) {m : ℕ} (hm : 0 < m) :
    (Y - x) * (m : ℝ) * x ^ (m - 1) ≤ Y ^ m - x ^ m := by
  induction m, hm using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    have h1 := mul_le_mul_of_nonneg_left ih hx
    have h2 := mul_le_mul_of_nonneg_right hY (sub_nonneg.mpr (pow_le_pow_left₀ hx hY k))
    have hpow : x * x ^ (k - 1) = x ^ k := by conv_rhs => rw [← Nat.sub_add_cancel hk, pow_succ']
    calc (Y - x) * ((k + 1 : ℕ) : ℝ) * x ^ (k + 1 - 1)
          = x * ((Y - x) * (k : ℝ) * x ^ (k - 1)) + (Y - x) * x ^ k := by
            rw [Nat.add_sub_cancel, Nat.cast_succ]
            linear_combination (Y - x) * (k : ℝ) * hpow.symm
      _ ≤ Y * (Y ^ k - x ^ k) + (Y - x) * x ^ k := add_le_add (h1.trans h2) le_rfl
      _ = Y ^ (k + 1) - x ^ (k + 1) := by ring

/-- Integer Newton-Raphson sequence starting at `init1 y m`. -/
@[expose] noncomputable def seq1 (y m : ℕ) : ℕ → ℕ
  | 0 => init1 y m
  | i + 1 => nrStep1Nat y m (seq1 y m i)

/-- Unfolding lemma for `seq1` at `0`. -/
@[simp] theorem seq1_zero (y m : ℕ) : seq1 y m 0 = init1 y m := rfl

/-- Unfolding lemma for `seq1` at `i + 1`. -/
@[simp] theorem seq1_succ (y m i : ℕ) : seq1 y m (i + 1) = nrStep1Nat y m (seq1 y m i) := rfl

/-- Every iterate `seq1 y m i` is strictly positive for `y > 0` and `m > 1`. -/
theorem seq1_pos {y m : ℕ} (hy : 0 < y) (hm : 1 < m) (i : ℕ) : 0 < seq1 y m i := by
  induction i with
  | zero => exact lt_of_lt_of_le (by norm_num) (two_le_init1 y m)
  | succ i ih => exact nrStep1Nat_pos hy hm ih

private lemma nrStep1Nat_real_eq {y m x : ℕ} (hy : 0 < y) (hm : 1 < m) (hx : 0 < x) :
    (nrStep1Nat y m x : ℝ) =
      (x : ℝ) + ⌊((y : ℝ) - (x : ℝ) ^ m) / ((m : ℝ) * (x : ℝ) ^ (m - 1))⌋ := by
  have hnat : (nrStep1Nat y m x : ℤ) = nrStep1Int y m (x : ℤ) := by
    rw [nrStep1Nat_def, Int.toNat_of_nonneg (le_trans (by norm_num) (one_le_nrStep1Int hy hm hx))]
  have hreal : (nrStep1Nat y m x : ℝ) = (nrStep1Int y m (x : ℤ) : ℝ) := by exact_mod_cast hnat
  rw [hreal, nrStep1Int_def]; push_cast; rfl

private lemma le_pow_of_rpow_inv_le {y m x : ℕ} (hm : 0 < m)
    (hle : (y : ℝ) ^ (1 / (m : ℝ)) ≤ (x : ℝ)) : y ≤ x ^ m := by
  have h : (y : ℝ) ≤ (x : ℝ) ^ m := by
    calc (y : ℝ) = ((y : ℝ) ^ (1 / (m : ℝ))) ^ m := (rpow_inv_pow_self (Nat.cast_nonneg y) hm).symm
      _ ≤ (x : ℝ) ^ m := pow_le_pow_left₀ (Real.rpow_nonneg (Nat.cast_nonneg y) _) hle m
  exact_mod_cast h

private lemma nrStep1Nat_gt_rpow_sub_one_of_le {y m x : ℕ} (hy : 0 < y) (hm : 1 < m) (hx : 0 < x)
    (hconv : ((y : ℝ) ^ (1 / (m : ℝ)) - (x : ℝ)) * (m : ℝ) * (x : ℝ) ^ (m - 1) ≤
      (y : ℝ) - (x : ℝ) ^ m) :
    (y : ℝ) ^ (1 / (m : ℝ)) - 1 < (nrStep1Nat y m x : ℝ) := by
  have hden : (0 : ℝ) < (m : ℝ) * (x : ℝ) ^ (m - 1) :=
    mul_pos (Nat.cast_pos.mpr (lt_trans zero_lt_one hm)) (pow_pos (Nat.cast_pos.mpr hx) _)
  have hfrac : (y : ℝ) ^ (1 / (m : ℝ)) - (x : ℝ) ≤
      ((y : ℝ) - (x : ℝ) ^ m) / ((m : ℝ) * (x : ℝ) ^ (m - 1)) := by
    rw [le_div_iff₀ hden]; linarith
  have hlt := lt_of_le_of_lt (sub_le_sub_right hfrac 1)
    (Int.sub_one_lt_floor (((y : ℝ) - (x : ℝ) ^ m) / ((m : ℝ) * (x : ℝ) ^ (m - 1))))
  rw [nrStep1Nat_real_eq hy hm hx]; linarith

private lemma nrStep1Nat_gt_rpow_sub_one {y m x : ℕ} (hy : 0 < y) (hm : 1 < m) (hx : 0 < x) :
    (y : ℝ) ^ (1 / (m : ℝ)) - 1 < (nrStep1Nat y m x : ℝ) := by
  have hm0 : 0 < m := lt_trans zero_lt_one hm
  refine nrStep1Nat_gt_rpow_sub_one_of_le hy hm hx ?_
  conv_rhs => rw [← rpow_inv_pow_self (Nat.cast_nonneg y) hm0]
  rcases le_total ((y : ℝ) ^ (1 / (m : ℝ))) (x : ℝ) with hle | hle
  · linarith [pow_sub_pow_le_mul (Real.rpow_nonneg (Nat.cast_nonneg y) _) hle hm0]
  · exact mul_le_pow_sub_pow (Nat.cast_nonneg _) hle hm0

/-- Every iterate `seq1 y m i` stays at or above `⌊y ^ (1 / m)⌋` for `y > 0` and `m > 1`. -/
theorem seq1_ge_floor_rpow {y m : ℕ} (hy : 0 < y) (hm : 1 < m) (i : ℕ) :
    ⌊(y : ℝ) ^ (1 / (m : ℝ))⌋ ≤ (seq1 y m i : ℤ) := by
  cases i with
  | zero =>
    rw [seq1_zero]
    exact_mod_cast ((Int.floor_le ((y : ℝ) ^ (1 / (m : ℝ)))).trans (rpow_inv_le_init1 hy hm))
  | succ i =>
    have hgt := nrStep1Nat_gt_rpow_sub_one hy hm (seq1_pos hy hm i)
    have hfloor : (⌊(y : ℝ) ^ (1 / (m : ℝ))⌋ : ℝ) - 1 < (seq1 y m (i + 1) : ℝ) :=
      lt_of_le_of_lt (sub_le_sub_right (Int.floor_le _) 1) (by simpa using hgt)
    have hint : ⌊(y : ℝ) ^ (1 / (m : ℝ))⌋ - 1 < (seq1 y m (i + 1) : ℤ) := by exact_mod_cast hfloor
    omega

/-- Lower bound `y ^ (1 / m) - 1 ≤ seq1 y m (i + 1)` whenever `y ^ (1 / m) ≤ seq1 y m i`. -/
theorem seq1_succ_ge_rpow_sub_one {y m i : ℕ} (hy : 0 < y) (hm : 1 < m)
    (hxi : (y : ℝ) ^ (1 / (m : ℝ)) ≤ (seq1 y m i : ℝ)) :
    (y : ℝ) ^ (1 / (m : ℝ)) - 1 ≤ (seq1 y m (i + 1) : ℝ) := by
  have hm0 : 0 < m := lt_trans zero_lt_one hm
  refine (nrStep1Nat_gt_rpow_sub_one_of_le hy hm (seq1_pos hy hm i) ?_).le
  conv_rhs => rw [← rpow_inv_pow_self (Nat.cast_nonneg y) hm0]
  linarith [pow_sub_pow_le_mul (Real.rpow_nonneg (Nat.cast_nonneg y) _) hxi hm0]

/-- Non-increase `seq1 y m (i + 1) ≤ seq1 y m i` whenever `y ^ (1 / m) ≤ seq1 y m i`. -/
theorem seq1_succ_le_of_ge_rpow {y m i : ℕ} (hy : 0 < y) (hm : 1 < m)
    (hxi : (y : ℝ) ^ (1 / (m : ℝ)) ≤ (seq1 y m i : ℝ)) :
    seq1 y m (i + 1) ≤ seq1 y m i := by
  have hm0 : 0 < m := lt_trans zero_lt_one hm
  have hi : 0 < seq1 y m i := seq1_pos hy hm i
  have hdiv : y / seq1 y m i ^ (m - 1) ≤ seq1 y m i := by
    refine Nat.div_le_of_le_mul ?_
    rw [mul_comm, mul_pow_pred_eq _ hm0]
    exact le_pow_of_rpow_inv_le hm0 hxi
  rw [seq1_succ, nrStep1Nat_eq_nat y hm0 hi]
  refine Nat.div_le_of_le_mul ?_
  calc (m - 1) * seq1 y m i + y / seq1 y m i ^ (m - 1)
      ≤ (m - 1) * seq1 y m i + seq1 y m i := Nat.add_le_add_left hdiv _
    _ = m * seq1 y m i := mul_pred_add_self _ hm0

/-- Monotonicity of the first Newton-Raphson step: `seq1 y m 1 ≤ seq1 y m 0`. -/
theorem seq1_one_le_seq1_zero {y m : ℕ} (hy : 0 < y) (hm : 1 < m) :
    seq1 y m 1 ≤ seq1 y m 0 :=
  seq1_succ_le_of_ge_rpow hy hm (by simpa using rpow_inv_le_init1 hy hm)

/-- Lower bound `y ^ (1 / m) - 1 ≤ seq1 y m 1` after the first step. -/
theorem seq1_one_ge_rpow_sub_one {y m : ℕ} (hy : 0 < y) (hm : 1 < m) :
    (y : ℝ) ^ (1 / (m : ℝ)) - 1 ≤ (seq1 y m 1 : ℝ) :=
  (nrStep1Nat_gt_rpow_sub_one hy hm (seq1_pos hy hm 0)).le

/-- Fixed-point characterization in the upper regime: if `y ^ (1 / m) ≤ seq1 y m i` and
`¬ seq1 y m (i + 1) < seq1 y m i`, then `seq1 y m (i + 1) = seq1 y m i` and
`⌊y ^ (1 / m)⌋ = seq1 y m i`. -/
theorem seq1_eq_floor_of_ge_and_not_lt {y m i : ℕ} (hy : 0 < y) (hm : 1 < m)
    (hxi : (y : ℝ) ^ (1 / (m : ℝ)) ≤ (seq1 y m i : ℝ))
    (hnot : ¬ seq1 y m (i + 1) < seq1 y m i) :
    seq1 y m (i + 1) = seq1 y m i ∧ ⌊(y : ℝ) ^ (1 / (m : ℝ))⌋ = (seq1 y m i : ℤ) := by
  have hm0 : 0 < m := lt_trans zero_lt_one hm
  have hi : 0 < seq1 y m i := seq1_pos hy hm i
  have heq := le_antisymm (seq1_succ_le_of_ge_rpow hy hm hxi) (not_lt.mp hnot)
  have hreal : (seq1 y m (i + 1) : ℝ) = (seq1 y m i : ℝ) := by exact_mod_cast heq
  have hfloor0 :
      ⌊((y : ℝ) - (seq1 y m i : ℝ) ^ m) / ((m : ℝ) * (seq1 y m i : ℝ) ^ (m - 1))⌋ = 0 := by
    rw [seq1_succ, nrStep1Nat_real_eq hy hm hi] at hreal
    exact_mod_cast (by linarith : (⌊((y : ℝ) - (seq1 y m i : ℝ) ^ m) /
      ((m : ℝ) * (seq1 y m i : ℝ) ^ (m - 1))⌋ : ℝ) = 0)
  have hden : (0 : ℝ) < (m : ℝ) * (seq1 y m i : ℝ) ^ (m - 1) :=
    mul_pos (Nat.cast_pos.mpr hm0) (pow_pos (Nat.cast_pos.mpr hi) _)
  have hge0 : 0 ≤ ((y : ℝ) - (seq1 y m i : ℝ) ^ m) / ((m : ℝ) * (seq1 y m i : ℝ) ^ (m - 1)) := by
    have h := (Int.floor_eq_iff.mp hfloor0).1; norm_num at h; exact h
  rw [le_div_iff₀ hden, zero_mul] at hge0
  have hy_eq : seq1 y m i ^ m = y :=
    le_antisymm (by exact_mod_cast (by linarith : (seq1 y m i : ℝ) ^ m ≤ y))
      (le_pow_of_rpow_inv_le hm0 hxi)
  refine ⟨heq, (floor_rpow_inv_eq_iff hm0).mpr ⟨hy_eq.le, ?_⟩⟩
  conv_lhs => rw [← hy_eq]
  exact Nat.pow_lt_pow_left (Nat.lt_succ_self _) hm0.ne'

/-- Lower bound `y ^ (1 / m) - 1 ≤ seq1 y m (i + 1)` in the strip
`y ^ (1 / m) - 1 ≤ seq1 y m i < y ^ (1 / m)`. -/
theorem seq1_succ_ge_of_between {y m i : ℕ} (hy : 0 < y) (hm : 1 < m)
    (hlo : (y : ℝ) ^ (1 / (m : ℝ)) - 1 ≤ (seq1 y m i : ℝ))
    (hhi : (seq1 y m i : ℝ) < (y : ℝ) ^ (1 / (m : ℝ))) :
    (y : ℝ) ^ (1 / (m : ℝ)) - 1 ≤ (seq1 y m (i + 1) : ℝ) := by
  have hm0 : 0 < m := lt_trans zero_lt_one hm
  have h1y := Real.one_le_rpow (by exact_mod_cast hy : (1 : ℝ) ≤ y)
    (div_nonneg zero_le_one (Nat.cast_nonneg m))
  refine (nrStep1Nat_gt_rpow_sub_one_of_le hy hm (seq1_pos hy hm i) ?_).le
  conv_rhs => rw [← rpow_inv_pow_self (Nat.cast_nonneg y) hm0]
  exact mul_le_pow_sub_pow (le_trans (sub_nonneg.mpr h1y) hlo) hhi.le hm0

/-- Non-decrease `seq1 y m i ≤ seq1 y m (i + 1)` in the strip
`y ^ (1 / m) - 1 ≤ seq1 y m i < y ^ (1 / m)`. -/
theorem seq1_succ_ge_self_of_between {y m i : ℕ} (hy : 0 < y) (hm : 1 < m)
    (hlo : (y : ℝ) ^ (1 / (m : ℝ)) - 1 ≤ (seq1 y m i : ℝ))
    (hhi : (seq1 y m i : ℝ) < (y : ℝ) ^ (1 / (m : ℝ))) :
    seq1 y m i ≤ seq1 y m (i + 1) := by
  have hm0 : 0 < m := lt_trans zero_lt_one hm
  have hi : 0 < seq1 y m i := seq1_pos hy hm i
  have h1y := Real.one_le_rpow (by exact_mod_cast hy : (1 : ℝ) ≤ y)
    (div_nonneg zero_le_one (Nat.cast_nonneg m))
  have hpow_lt : seq1 y m i ^ m ≤ y := by
    have hreal : (seq1 y m i : ℝ) ^ m < (y : ℝ) := by
      calc (seq1 y m i : ℝ) ^ m < ((y : ℝ) ^ (1 / (m : ℝ))) ^ m :=
            pow_lt_pow_left₀ hhi (le_trans (sub_nonneg.mpr h1y) hlo) hm0.ne'
        _ = (y : ℝ) := rpow_inv_pow_self (Nat.cast_nonneg y) hm0
    exact_mod_cast hreal.le
  have hdiv : seq1 y m i ≤ y / seq1 y m i ^ (m - 1) :=
    (Nat.le_div_iff_mul_le (Nat.pow_pos hi)).mpr (by rw [mul_pow_pred_eq _ hm0]; exact hpow_lt)
  rw [seq1_succ, nrStep1Nat_eq_nat y hm0 hi, Nat.le_div_iff_mul_le hm0]
  calc seq1 y m i * m = (m - 1) * seq1 y m i + seq1 y m i := by
        rw [mul_comm, mul_pred_add_self _ hm0]
    _ ≤ (m - 1) * seq1 y m i + y / seq1 y m i ^ (m - 1) := Nat.add_le_add_left hdiv _

private lemma pow_succ_add_mul_lt_succ_pow {a m : ℕ} (ha : 0 < a) (hm : 1 < m) :
    a ^ m + m * a ^ (m - 1) < (a + 1) ^ m := by
  induction m, hm using Nat.le_induction with
  | base => simp; nlinarith
  | succ k hk ih =>
    have hpow_pos : 0 < k * a ^ (k - 1) := Nat.mul_pos (by omega) (Nat.pow_pos ha)
    have hpow := mul_pow_pred_eq a (by omega : 0 < k)
    calc a ^ (k + 1) + (k + 1) * a ^ k = a * a ^ k + a ^ k + a * (k * a ^ (k - 1)) := by
          rw [pow_succ', ← mul_assoc, mul_comm a k, mul_assoc, hpow]; ring
      _ < (a + 1) * (a ^ k + k * a ^ (k - 1)) := by nlinarith
      _ < (a + 1) * (a + 1) ^ k := Nat.mul_lt_mul_of_pos_left ih (Nat.succ_pos a)
      _ = (a + 1) ^ (k + 1) := (pow_succ' (a + 1) k).symm

/-- Fixed-point characterization in the lower strip: if `y ^ (1 / m) - 1 ≤ seq1 y m i < y ^ (1 / m)`
and `¬ seq1 y m i < seq1 y m (i + 1)`, then `seq1 y m (i + 1) = seq1 y m i` and
`⌊y ^ (1 / m)⌋ = seq1 y m i`. -/
theorem seq1_eq_floor_of_between_and_not_gt {y m i : ℕ} (hy : 0 < y) (hm : 1 < m)
    (hlo : (y : ℝ) ^ (1 / (m : ℝ)) - 1 ≤ (seq1 y m i : ℝ))
    (hhi : (seq1 y m i : ℝ) < (y : ℝ) ^ (1 / (m : ℝ)))
    (hnot : ¬ seq1 y m i < seq1 y m (i + 1)) :
    seq1 y m (i + 1) = seq1 y m i ∧ ⌊(y : ℝ) ^ (1 / (m : ℝ))⌋ = (seq1 y m i : ℤ) := by
  have hm0 : 0 < m := lt_trans zero_lt_one hm
  have hi : 0 < seq1 y m i := seq1_pos hy hm i
  have heq := le_antisymm (not_lt.mp hnot) (seq1_succ_ge_self_of_between hy hm hlo hhi)
  have hlt_succ : (y : ℝ) ^ (1 / (m : ℝ)) < ((seq1 y m i + 1 : ℕ) : ℝ) := by
    by_contra hge
    have h_eq : (y : ℝ) ^ (1 / (m : ℝ)) = ((seq1 y m i + 1 : ℕ) : ℝ) :=
      le_antisymm (by push_cast; linarith) (not_lt.mp hge)
    have hy_eq : (seq1 y m i + 1) ^ m = y := by
      exact_mod_cast (show ((seq1 y m i + 1 : ℕ) : ℝ) ^ m = (y : ℝ) by
        rw [← h_eq]; exact rpow_inv_pow_self (Nat.cast_nonneg y) hm0)
    have hlt_nat : seq1 y m i ^ m + m * seq1 y m i ^ (m - 1) < y := by
      conv_rhs => rw [← hy_eq]
      exact pow_succ_add_mul_lt_succ_pow hi hm
    have hdiv : seq1 y m i + m < y / seq1 y m i ^ (m - 1) + 1 := by
      rw [Nat.lt_succ_iff, Nat.le_div_iff_mul_le (Nat.pow_pos hi)]
      have hmul : (seq1 y m i + m) * seq1 y m i ^ (m - 1) =
          seq1 y m i ^ m + m * seq1 y m i ^ (m - 1) := by
        rw [add_mul, mul_pow_pred_eq _ hm0]
      omega
    have hsucc : seq1 y m i + 1 ≤ seq1 y m (i + 1) := by
      rw [seq1_succ, nrStep1Nat_eq_nat y hm0 hi, Nat.le_div_iff_mul_le hm0,
        succ_mul_eq_pred_add _ hm0]
      omega
    exact hnot hsucc
  refine ⟨heq, ?_⟩
  rw [Int.floor_eq_iff, Int.cast_natCast, ← Nat.cast_succ]; exact ⟨hhi.le, hlt_succ⟩

/-! ### Cases 1 and 2, Algorithm `F1`, Lemma 1, and Examples 1–4 -/

private lemma seq1_ge_rpow_of_dec {y m n : ℕ} (hy : 0 < y) (hm : 1 < m)
    (hdec : ∀ k ≤ n, seq1 y m (k + 1) < seq1 y m k) :
    ∀ k ≤ n, (y : ℝ) ^ (1 / (m : ℝ)) ≤ (seq1 y m k : ℝ) := by
  intro k hk
  induction k with
  | zero => rw [seq1_zero]; exact rpow_inv_le_init1 hy hm
  | succ j ih =>
    have hlo := seq1_succ_ge_rpow_sub_one hy hm (ih (Nat.le_of_lt hk))
    by_contra hlt
    exact (not_le_of_gt (hdec (j + 1) hk)) (seq1_succ_ge_self_of_between hy hm hlo (not_le.mp hlt))

/-- Case 1 candidate membership: when `seq1 y m (n + 1) = seq1 y m n`, the integer floor
`⌊y ^ (1 / m)⌋₊` belongs to `{seq1 y m n, seq1 y m n + 1}`. -/
theorem seq1_case1_floor_mem {y m n : ℕ} (hy : 0 < y) (hm : 1 < m)
    (heq : seq1 y m (n + 1) = seq1 y m n) :
    ⌊(y : ℝ) ^ (1 / (m : ℝ))⌋₊ ∈ ({seq1 y m n, seq1 y m n + 1} : Set ℕ) := by
  have hm0 : 0 < m := lt_trans zero_lt_one hm
  have hfloor : ⌊(y : ℝ) ^ (1 / (m : ℝ))⌋ = (seq1 y m n : ℤ) := by
    rcases le_or_gt ((y : ℝ) ^ (1 / (m : ℝ))) (seq1 y m n : ℝ) with hge | hlt
    · exact (seq1_eq_floor_of_ge_and_not_lt hy hm hge (by rw [heq]; exact lt_irrefl _)).2
    · have hge_floor := seq1_ge_floor_rpow hy hm n
      have hlt_floor : (seq1 y m n : ℝ) < (⌊(y : ℝ) ^ (1 / (m : ℝ))⌋ + 1 : ℤ) := by
        push_cast; exact hlt.trans (Int.lt_floor_add_one _)
      have hint : (seq1 y m n : ℤ) < ⌊(y : ℝ) ^ (1 / (m : ℝ))⌋ + 1 := by exact_mod_cast hlt_floor
      omega
  have hnat : ⌊(y : ℝ) ^ (1 / (m : ℝ))⌋₊ = seq1 y m n := by
    rw [natFloor_rpow_inv_eq_nthRoot hm0, ← Int.ofNat_inj, ← floor_rpow_inv_eq_nthRoot hm0, hfloor]
  exact Or.inl hnat

/-- Case 2 candidate membership: after a strictly decreasing prefix `x_0 > ⋯ > x_n` with a flip
`x_n < x_{n+1}`, the integer floor `⌊y ^ (1 / m)⌋₊` belongs to `{seq1 y m n, seq1 y m n + 1}`. -/
theorem seq1_case2_floor_mem {y m n : ℕ} (hy : 0 < y) (hm : 1 < m) (hn : 0 < n)
    (hdec : ∀ k < n, seq1 y m (k + 1) < seq1 y m k)
    (hflip : seq1 y m n < seq1 y m (n + 1)) :
    ⌊(y : ℝ) ^ (1 / (m : ℝ))⌋₊ ∈ ({seq1 y m n, seq1 y m n + 1} : Set ℕ) := by
  have hprev := seq1_ge_rpow_of_dec hy hm (fun k hk => hdec k (by omega)) (n - 1) le_rfl
  have hlo : (y : ℝ) ^ (1 / (m : ℝ)) - 1 ≤ (seq1 y m n : ℝ) := by
    have h := seq1_succ_ge_rpow_sub_one hy hm hprev; rwa [Nat.sub_add_cancel hn] at h
  have hhi : (seq1 y m n : ℝ) < (y : ℝ) ^ (1 / (m : ℝ)) := by
    by_contra hge
    exact not_le_of_gt hflip (seq1_succ_le_of_ge_rpow hy hm (not_lt.mp hge))
  have hle_succ : (y : ℝ) ^ (1 / (m : ℝ)) ≤ ((seq1 y m n + 1 : ℕ) : ℝ) := by push_cast; linarith
  rcases eq_or_lt_of_le hle_succ with heq_succ | hlt_succ
  · have hnat : ⌊(y : ℝ) ^ (1 / (m : ℝ))⌋₊ = seq1 y m n + 1 := by
      rw [Nat.floor_eq_iff (Real.rpow_nonneg (Nat.cast_nonneg y) _), heq_succ]
      exact ⟨le_rfl, by push_cast; linarith⟩
    exact Or.inr hnat
  · have hnat : ⌊(y : ℝ) ^ (1 / (m : ℝ))⌋₊ = seq1 y m n := by
      rw [Nat.floor_eq_iff (Real.rpow_nonneg (Nat.cast_nonneg y) _)]
      push_cast at hlt_succ; exact ⟨hhi.le, hlt_succ⟩
    exact Or.inl hnat

/-- Perfect-power candidate shortcut: if `⌊y ^ (1 / m)⌋₊ ∈ {x, x + 1}` and `m > 0`, then `y` is
an `m`-th power if and only if `x ^ m = y` or `(x + 1) ^ m = y`. -/
theorem exists_pow_eq_iff_candidate_pow_eq {x y m : ℕ} (hm : 0 < m)
    (hmem : ⌊(y : ℝ) ^ (1 / (m : ℝ))⌋₊ ∈ ({x, x + 1} : Set ℕ)) :
    (∃ z : ℕ, z ^ m = y) ↔ x ^ m = y ∨ (x + 1) ^ m = y := by
  rw [exists_pow_eq_iff_floor_rpow_pow hm]
  rcases hmem with h | h <;> rw [h]
  · refine ⟨Or.inl, ?_⟩
    rintro (h1 | h2)
    · exact h1
    · exfalso
      have hlt : y < (x + 1) ^ m := ((natFloor_rpow_inv_eq_iff hm).mp h).2
      omega
  · refine ⟨Or.inr, ?_⟩
    rintro (h1 | h2)
    · exfalso
      have hle : (x + 1) ^ m ≤ y := ((natFloor_rpow_inv_eq_iff hm).mp h).1
      have hlt : x ^ m < (x + 1) ^ m := Nat.pow_lt_pow_left (Nat.lt_succ_self x) hm.ne'
      omega
    · exact h2

/-- Loop helper for the first Newton-Raphson floor algorithm (`FindFloor`), running up to `fuel`
iterations from index `i` along `seq1 y m`. -/
@[expose] noncomputable def findFloor1Loop (y m : ℕ) : ℕ → ℕ → ℕ
  | 0, i => seq1 y m i
  | fuel + 1, i =>
      let x := seq1 y m i; let xNext := seq1 y m (i + 1)
      if xNext = x then
        if checkCandidateSolution x y m then x
        else if checkCandidateSolution (x + 1) y m then x + 1
        else findFloor1Loop y m fuel (i + 1)
      else if 0 < i ∧ x < seq1 y m (i - 1) ∧ x < xNext then
        if checkCandidateSolution x y m then x
        else if checkCandidateSolution (x + 1) y m then x + 1
        else findFloor1Loop y m fuel (i + 1)
      else if xNext < x then findFloor1Loop y m fuel (i + 1) else x

/-- First integer Newton-Raphson algorithm (`FindFloor`), returning the floor `⌊y ^ (1 / m)⌋`. -/
@[expose] noncomputable def findFloor1 (y m : ℕ) : ℕ := findFloor1Loop y m (init1 y m + 1) 0

/-- Unfolding lemma for `findFloor1`. -/
theorem findFloor1_def (y m : ℕ) : findFloor1 y m = findFloor1Loop y m (init1 y m + 1) 0 := rfl

/-- Literal pseudocode loop helper for `FindFloor`, reproducing the source pseudocode's `return x_i`
inside the `CheckCandidateSolution(x_i + 1, y, m) = YES` branches. -/
@[expose] noncomputable def findFloor1LiteralLoop (y m : ℕ) : ℕ → ℕ → ℕ
  | 0, i => seq1 y m i
  | fuel + 1, i =>
      let x := seq1 y m i; let xNext := seq1 y m (i + 1)
      if xNext = x then
        if checkCandidateSolution x y m then x
        else if checkCandidateSolution (x + 1) y m then x
        else findFloor1LiteralLoop y m fuel (i + 1)
      else if 0 < i ∧ x < seq1 y m (i - 1) ∧ x < xNext then
        if checkCandidateSolution x y m then x
        else if checkCandidateSolution (x + 1) y m then x
        else findFloor1LiteralLoop y m fuel (i + 1)
      else if xNext < x then findFloor1LiteralLoop y m fuel (i + 1) else x

/-- Literal pseudocode version of `FindFloor`. -/
@[expose] noncomputable def findFloor1Literal (y m : ℕ) : ℕ :=
  findFloor1LiteralLoop y m (init1 y m + 1) 0

/-- Unfolding lemma for `findFloor1Literal`. -/
theorem findFloor1Literal_def (y m : ℕ) :
    findFloor1Literal y m = findFloor1LiteralLoop y m (init1 y m + 1) 0 := rfl

private lemma checkCandidateSolution_seq1_of_floor_mem {y m n : ℕ} (hm : 1 < m) (hy : 0 < y)
    (hmem : ⌊(y : ℝ) ^ (1 / (m : ℝ))⌋₊ ∈ ({seq1 y m n, seq1 y m n + 1} : Set ℕ)) :
    checkCandidateSolution (seq1 y m n) y m = true := by
  have hm0 : 0 < m := lt_trans zero_lt_one hm
  have hnat_le : ⌊(y : ℝ) ^ (1 / (m : ℝ))⌋₊ ≤ seq1 y m n := by
    rw [natFloor_rpow_inv_eq_nthRoot hm0, ← Int.ofNat_le, ← floor_rpow_inv_eq_nthRoot hm0]
    exact seq1_ge_floor_rpow hy hm n
  rcases hmem with heq | heq1
  · rw [checkCandidateSolution_eq_true_iff_floor_rpow hm0, floor_rpow_inv_eq_nthRoot hm0,
      ← natFloor_rpow_inv_eq_nthRoot hm0, heq]
  · exfalso; have : seq1 y m n + 1 ≤ seq1 y m n := heq1 ▸ hnat_le; omega

private lemma findFloor1Loop_inv {y m : ℕ} (hy : 0 < y) (hm : 1 < m) :
    ∀ fuel i : ℕ, seq1 y m i ≤ fuel → (∀ k < i, seq1 y m (k + 1) < seq1 y m k) →
      ((findFloor1Loop y m fuel i : ℤ) = ⌊(y : ℝ) ^ (1 / (m : ℝ))⌋ ∧
        findFloor1LiteralLoop y m fuel i = findFloor1Loop y m fuel i) := by
  intro fuel
  induction fuel with
  | zero => intro i hfuel _; have hpos := seq1_pos hy hm i; omega
  | succ fuel ih =>
    intro i hfuel hdec
    have hm0 : 0 < m := lt_trans zero_lt_one hm
    simp only [findFloor1Loop, findFloor1LiteralLoop]
    by_cases heq : seq1 y m (i + 1) = seq1 y m i
    · have hchk := checkCandidateSolution_seq1_of_floor_mem hm hy (seq1_case1_floor_mem hy hm heq)
      simp only [heq, ↓reduceIte, hchk]
      exact ⟨((checkCandidateSolution_eq_true_iff_floor_rpow hm0).mp hchk).symm, trivial⟩
    · by_cases hcase2 : 0 < i ∧ seq1 y m i < seq1 y m (i - 1) ∧ seq1 y m i < seq1 y m (i + 1)
      · have hchk := checkCandidateSolution_seq1_of_floor_mem hm hy
          (seq1_case2_floor_mem hy hm hcase2.1 hdec hcase2.2.2)
        simp only [heq, hcase2, and_self, ↓reduceIte, hchk]
        exact ⟨((checkCandidateSolution_eq_true_iff_floor_rpow hm0).mp hchk).symm, trivial⟩
      · have hlt : seq1 y m (i + 1) < seq1 y m i := by
          rcases Nat.lt_trichotomy (seq1 y m (i + 1)) (seq1 y m i) with h | h | h
          · exact h
          · exact absurd h heq
          · exfalso
            rcases Nat.eq_zero_or_pos i with rfl | hi_pos
            · exact not_le_of_gt h (seq1_one_le_seq1_zero hy hm)
            · have hprev : seq1 y m i < seq1 y m (i - 1) := by
                simpa [Nat.sub_add_cancel hi_pos] using hdec (i - 1) (by omega)
              exact hcase2 ⟨hi_pos, hprev, h⟩
        simp only [heq, ↓reduceIte, hcase2, hlt]
        refine ih (i + 1) (by omega) fun k hk => ?_
        rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hk' | rfl
        · exact hdec k hk'
        · exact hlt

/-- Correctness of `findFloor1`: for `y > 2` and `m > 1`, `findFloor1 y m` equals
`⌊y ^ (1 / m)⌋`. -/
theorem findFloor1_correct {y m : ℕ} (hy : 2 < y) (hm : 1 < m) :
    ((findFloor1 y m : ℕ) : ℤ) = ⌊(y : ℝ) ^ (1 / (m : ℝ))⌋ :=
  (findFloor1Loop_inv (by omega) hm (init1 y m + 1) 0 (by simp) (fun k hk => by omega)).1

/-- Equivalence between `findFloor1 y m` and Mathlib's `Nat.nthRoot m y` for `y > 2` and
`m > 1`. -/
theorem findFloor1_eq_nthRoot {y m : ℕ} (hy : 2 < y) (hm : 1 < m) :
    findFloor1 y m = Nat.nthRoot m y :=
  Int.ofNat.inj
    ((findFloor1_correct hy hm).trans (floor_rpow_inv_eq_nthRoot (lt_trans zero_lt_one hm)))

/-- Agreement of the literal pseudocode version `findFloor1Literal` with `findFloor1` for
`y > 2` and `m > 1`. -/
theorem findFloor1Literal_eq_findFloor1 {y m : ℕ} (hy : 2 < y) (hm : 1 < m) :
    findFloor1Literal y m = findFloor1 y m :=
  (findFloor1Loop_inv (by omega) hm (init1 y m + 1) 0 (by simp) (fun k hk => by omega)).2

/-- Correctness of the literal pseudocode version `findFloor1Literal` for `y > 2` and `m > 1`. -/
theorem findFloor1Literal_correct {y m : ℕ} (hy : 2 < y) (hm : 1 < m) :
    ((findFloor1Literal y m : ℕ) : ℤ) = ⌊(y : ℝ) ^ (1 / (m : ℝ))⌋ := by
  rw [findFloor1Literal_eq_findFloor1 hy hm]; exact findFloor1_correct hy hm

private lemma seq1_step_of_eq {y m i a : ℕ} (hm : 0 < m) (ha : 0 < a)
    (hprev : seq1 y m i = a) (b : ℕ) (heq : ((m - 1) * a + y / a ^ (m - 1)) / m = b) :
    seq1 y m (i + 1) = b := by
  rw [seq1_succ, hprev, nrStep1Nat_eq_nat y hm ha, heq]

private lemma findFloor1_eq_of_bracket {y m k : ℕ} (hy : 2 < y) (hm : 1 < m)
    (hlo : k ^ m ≤ y) (hhi : y < (k + 1) ^ m) : findFloor1 y m = k :=
  Int.ofNat.inj ((findFloor1_correct hy hm).trans
    ((floor_rpow_inv_eq_iff (lt_trans zero_lt_one hm)).mpr ⟨hlo, hhi⟩))

/-- Concrete trace and output of `seq1` and `findFloor1` for `y = 10 ^ 8`, `m = 8`. -/
theorem example1_seq1_and_findFloor1 :
    seq1 (10 ^ 8) 8 0 = 16 ∧ seq1 (10 ^ 8) 8 1 = 14 ∧ seq1 (10 ^ 8) 8 2 = 12 ∧
      seq1 (10 ^ 8) 8 3 = 10 ∧ seq1 (10 ^ 8) 8 4 = 10 ∧ findFloor1 (10 ^ 8) 8 = 10 := by
  have h0 : seq1 (10 ^ 8) 8 0 = 16 := by rw [seq1_zero, init1_def, ceilLog2Nat_def]; decide
  have h1 := seq1_step_of_eq (by norm_num) (by norm_num) h0 14 (by norm_num)
  have h2 := seq1_step_of_eq (by norm_num) (by norm_num) h1 12 (by norm_num)
  have h3 := seq1_step_of_eq (by norm_num) (by norm_num) h2 10 (by norm_num)
  have h4 := seq1_step_of_eq (by norm_num) (by norm_num) h3 10 (by norm_num)
  exact ⟨h0, h1, h2, h3, h4, findFloor1_eq_of_bracket (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)⟩

/-- Concrete trace and output of `seq1` and `findFloor1` for `y = 96889010407`, `m = 13`. -/
theorem example2_seq1_and_findFloor1 :
    seq1 96889010407 13 0 = 8 ∧ seq1 96889010407 13 1 = 7 ∧ seq1 96889010407 13 2 = 7 ∧
      findFloor1 96889010407 13 = 7 := by
  have h0 : seq1 96889010407 13 0 = 8 := by rw [seq1_zero, init1_def, ceilLog2Nat_def]; decide
  have h1 := seq1_step_of_eq (by norm_num) (by norm_num) h0 7 (by norm_num)
  have h2 := seq1_step_of_eq (by norm_num) (by norm_num) h1 7 (by norm_num)
  exact ⟨h0, h1, h2, findFloor1_eq_of_bracket (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)⟩

/-- Concrete trace and output of `seq1` and `findFloor1` for `y = 52523350144`, `m = 7`. -/
theorem example3_seq1_and_findFloor1 :
    seq1 52523350144 7 0 = 64 ∧ seq1 52523350144 7 1 = 54 ∧ seq1 52523350144 7 2 = 46 ∧
      seq1 52523350144 7 3 = 40 ∧ seq1 52523350144 7 4 = 36 ∧ seq1 52523350144 7 5 = 34 ∧
      seq1 52523350144 7 6 = 34 ∧ findFloor1 52523350144 7 = 34 := by
  have h0 : seq1 52523350144 7 0 = 64 := by rw [seq1_zero, init1_def, ceilLog2Nat_def]; decide
  have h1 := seq1_step_of_eq (by norm_num) (by norm_num) h0 54 (by norm_num)
  have h2 := seq1_step_of_eq (by norm_num) (by norm_num) h1 46 (by norm_num)
  have h3 := seq1_step_of_eq (by norm_num) (by norm_num) h2 40 (by norm_num)
  have h4 := seq1_step_of_eq (by norm_num) (by norm_num) h3 36 (by norm_num)
  have h5 := seq1_step_of_eq (by norm_num) (by norm_num) h4 34 (by norm_num)
  have h6 := seq1_step_of_eq (by norm_num) (by norm_num) h5 34 (by norm_num)
  exact ⟨h0, h1, h2, h3, h4, h5, h6, findFloor1_eq_of_bracket (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)⟩

/-- Concrete trace and output of `seq1` and `findFloor1` for `y = 52523350141`, `m = 7`. -/
theorem example4_seq1_and_findFloor1 :
    seq1 52523350141 7 0 = 64 ∧ seq1 52523350141 7 1 = 54 ∧ seq1 52523350141 7 2 = 46 ∧
      seq1 52523350141 7 3 = 40 ∧ seq1 52523350141 7 4 = 36 ∧ seq1 52523350141 7 5 = 34 ∧
      seq1 52523350141 7 6 = 33 ∧ seq1 52523350141 7 7 = 34 ∧ findFloor1 52523350141 7 = 33 := by
  have h0 : seq1 52523350141 7 0 = 64 := by rw [seq1_zero, init1_def, ceilLog2Nat_def]; decide
  have h1 := seq1_step_of_eq (by norm_num) (by norm_num) h0 54 (by norm_num)
  have h2 := seq1_step_of_eq (by norm_num) (by norm_num) h1 46 (by norm_num)
  have h3 := seq1_step_of_eq (by norm_num) (by norm_num) h2 40 (by norm_num)
  have h4 := seq1_step_of_eq (by norm_num) (by norm_num) h3 36 (by norm_num)
  have h5 := seq1_step_of_eq (by norm_num) (by norm_num) h4 34 (by norm_num)
  have h6 := seq1_step_of_eq (by norm_num) (by norm_num) h5 33 (by norm_num)
  have h7 := seq1_step_of_eq (by norm_num) (by norm_num) h6 34 (by norm_num)
  exact ⟨h0, h1, h2, h3, h4, h5, h6, h7, findFloor1_eq_of_bracket (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)⟩

end

end Papers.arxiv_2607_03462
