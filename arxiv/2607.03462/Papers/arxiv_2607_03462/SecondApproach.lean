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

public import Papers.arxiv_2607_03462.FloorAndPowerBasics
public import Mathlib.Analysis.Calculus.Deriv.Pow

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.ZPow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify

/-!
# Second Integer Newton-Raphson Approach (`Algorithm F2`)

This module formalizes Section 3 of Alexandros V. Gerbessiotis, *Calculating the floor of
$y^{1/m}$* (`arXiv:2607.03462`), introducing and proving the correctness of the second integer
Newton-Raphson algorithm (`FindFloor2` / Algorithm `F2`) for computing $\lfloor y^{1/m} \rfloor$.
All results are proved under standard Lean axioms.

## Main declarations

- Real and integer second Newton-Raphson steps: `nrStep2Real`, `nrStep2Nat`,
  `nrStep2Nat_eq_floor_floor`, `nrStep2Nat_eq_floor_real`.
- Initial iterate and lower-bound properties: `init2`, `two_le_init2`, `init2_eq_two_pow_ceil`,
  `rpow_inv_le_init2`, `floor_rpow_inv_le_init2`.
- Derivatives and global minimum of `nrStep2Real`: `nrStep2Deriv`, `nrStep2SecondDeriv`,
  `hasDerivAt_nrStep2Real`, `hasDerivAt_nrStep2Deriv`, `nrStep2Deriv_at_rpow_inv`,
  `nrStep2SecondDeriv_pos`, `nrStep2SecondDeriv_at_rpow_inv`, `nrStep2Real_at_rpow_inv`,
  `rpow_inv_le_nrStep2Real`, `floor_rpow_inv_le_nrStep2Nat`.
- Sequence `seq2` and convergence cases: `seq2`, `seq2_pos`, `seq2_ge_floor_rpow`,
  `seq2_one_le_seq2_zero`, `seq2_succ_le_sub_one_of_gt_rpow`, `seq2_succ_lt_of_gt_rpow`,
  `seq2_eq_floor_of_le_rpow`, `seq2_eq_rpow_iff_pow_eq`, `seq2_eq_floor_of_le_succ`,
  `nrStep2Real_ge_iff_pow_le`, `seq2_eq_floor_of_pow_le`.
- Algorithm `F2` and worked examples: `findFloor2Loop`, `findFloor2`, `findFloor2_correct`,
  `findFloor2_correct_of_two_lt`, `findFloor2_eq_nthRoot`, `example5_seq2_and_findFloor2`–
  `example8_seq2_and_findFloor2`.

## Source correspondence

- `ag26arxv2a.tex` (compiled lines 695–1197):
  - Section 3, Eqs. `(npp3)` and `(npp4a)`–`(npp4d)`: `nrStep2Real`, `nrStep2Nat`,
    `nrStep2Nat_eq_floor_floor`, `nrStep2Nat_eq_floor_real`.
  - Section 3(c), Eq. `(npp5)`: `init2`, `two_le_init2`, `init2_eq_two_pow_ceil`,
    `rpow_inv_le_init2`, `floor_rpow_inv_le_init2`.
  - Section 3(c) minimization and Eq. `(npp5a)`: `nrStep2Deriv`, `nrStep2SecondDeriv`,
    `hasDerivAt_nrStep2Real`, `hasDerivAt_nrStep2Deriv`, `rpow_inv_le_nrStep2Real`,
    `floor_rpow_inv_le_nrStep2Nat`.
  - Section 3(d), Lemma `lemn1`, repaired Lemmas `lemn2`–`lemn3`, Cases 1–3, Eq. `(npp7)`:
    `seq2`, `seq2_ge_floor_rpow`, `seq2_succ_lt_of_gt_rpow`, `seq2_eq_floor_of_le_rpow`,
    `seq2_eq_floor_of_le_succ`, `nrStep2Real_ge_iff_pow_le`, `seq2_eq_floor_of_pow_le`.
  - Algorithm `F2` (`FindFloor2`), Lemma 2, and Examples 5–8: `findFloor2Loop`, `findFloor2`,
    `findFloor2_correct`, `findFloor2_correct_of_two_lt`, `example5_seq2_and_findFloor2`–
    `example8_seq2_and_findFloor2`.

## Formalization notes

- In `ag26arxv2a.tex`, Section 3(c) (line 851) prints the
  second derivative exponent as `x^{-m+1}` instead of `x^{-m-1}`, though line 856–858
  evaluates it using `-m-1` (`nrStep2SecondDeriv`).
- Lemmas `lemn2` and `lemn3` (lines 968, 1017, 1022, 1066) claim `x_i ≥ y^{1/m}` (and that
  `x_i ≤ y^{1/m}` implies `x_i = y^{1/m}`). In Example 8 (`y = 52523350141`, `m = 7`),
  `x_6 = 33 = ⌊y^{1/7}⌋ < y^{1/7}` (`example8_seq2_six_lt_rpow`). Replacing `x_i ≥ y^{1/m}`
  with `x_i ≥ ⌊y^{1/m}⌋` repairs Lemmas `lemn2` and `lemn3` and leaves Case 2 valid.
- Line 1086 writes `x_i^m ≤ y^{1/m}` instead of `x_i^m ≤ y` (`nrStep2Real_ge_iff_pow_le`), and
  line 1114 swaps `x` and `y` in the output specification of Algorithm `F2`.
-/

namespace Papers.arxiv_2607_03462

public section

/-! ### Second Newton-Raphson step and floor identities -/

/-- Real-valued second Newton-Raphson step function
`f(x) = (((m - 1) * x + y / x ^ (m - 1)) * (1 / m))`. -/
@[expose] noncomputable def nrStep2Real (y m : ℕ) (x : ℝ) : ℝ :=
  (((m : ℝ) - 1) * x + (y : ℝ) / x ^ (m - 1)) * (1 / (m : ℝ))

/-- Unfolding lemma for `nrStep2Real`. -/
theorem nrStep2Real_def (y m : ℕ) (x : ℝ) :
    nrStep2Real y m x = (((m : ℝ) - 1) * x + (y : ℝ) / x ^ (m - 1)) * (1 / (m : ℝ)) :=
  rfl

/-- Natural-number integer Newton-Raphson step `((m - 1) * x + y / x ^ (m - 1)) / m`. -/
@[expose] def nrStep2Nat (y m x : ℕ) : ℕ :=
  ((m - 1) * x + y / x ^ (m - 1)) / m

/-- Unfolding lemma for `nrStep2Nat`. -/
theorem nrStep2Nat_def (y m x : ℕ) :
    nrStep2Nat y m x = ((m - 1) * x + y / x ^ (m - 1)) / m := rfl

private lemma floor_natCast_div_natCast (a b : ℕ) :
    ⌊(a : ℝ) / (b : ℝ)⌋ = ((a / b : ℕ) : ℤ) := by
  by_cases hb : b = 0
  · subst hb; simp
  · have hb_pos : 0 < b := Nat.pos_of_ne_zero hb
    have hbR : (0 : ℝ) < b := Nat.cast_pos.mpr hb_pos
    rw [Int.floor_eq_iff, Int.cast_natCast, ← Nat.cast_succ, le_div_iff₀ hbR, div_lt_iff₀ hbR]
    have hlt : a < (a / b + 1) * b := by linarith [Nat.lt_div_mul_add (a := a) hb_pos]
    exact_mod_cast (⟨Nat.div_mul_le_self a b, hlt⟩ : a / b * b ≤ a ∧ a < (a / b + 1) * b)

/-- For `m > 0`, `nrStep2Nat y m x` agrees with the nested-floor Newton-Raphson formula
`⌊((m - 1) * x + ⌊y / x ^ (m - 1)⌋) * (1 / m)⌋`. -/
theorem nrStep2Nat_eq_floor_floor (y : ℕ) {m : ℕ} (hm : 0 < m) (x : ℕ) :
    (nrStep2Nat y m x : ℤ) =
      ⌊((((m - 1 : ℤ) * (x : ℤ) + ⌊(y : ℝ) / (x : ℝ) ^ (m - 1)⌋) : ℝ) * (1 / (m : ℝ)))⌋ := by
  have hdiv1 : ⌊(y : ℝ) / (x : ℝ) ^ (m - 1)⌋ = ((y / x ^ (m - 1) : ℕ) : ℤ) := by
    simpa [Nat.cast_pow] using floor_natCast_div_natCast y (x ^ (m - 1))
  have hsum :
      ((m - 1 : ℤ) : ℝ) * ((x : ℤ) : ℝ) + (⌊(y : ℝ) / (x : ℝ) ^ (m - 1)⌋ : ℝ) =
        (((m - 1) * x + y / x ^ (m - 1) : ℕ) : ℝ) := by
    rw [hdiv1]
    simp only [Int.cast_natCast, Int.cast_sub, Int.cast_one]
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sub hm, Nat.cast_one]
  rw [nrStep2Nat_def, hsum, mul_one_div, floor_natCast_div_natCast]

/-- For `m > 0`, `nrStep2Nat y m x` equals `⌊nrStep2Real y m x⌋`. -/
theorem nrStep2Nat_eq_floor_real (y : ℕ) {m : ℕ} (hm : 0 < m) (x : ℕ) :
    (nrStep2Nat y m x : ℤ) = ⌊nrStep2Real y m (x : ℝ)⌋ := by
  rw [nrStep2Nat_eq_floor_floor y hm x, nrStep2Real_def, mul_one_div, mul_one_div]
  have hnest := floor_floor_add_intCast_div_natCast ((y : ℝ) / (x : ℝ) ^ (m - 1))
    ((m - 1 : ℤ) * (x : ℤ)) hm
  push_cast at hnest ⊢
  simpa [add_comm] using hnest

/-! ### Initial guess `init2` -/

/-- Initial integer guess `2 ^ ⌈(⌊lg y⌋ + 1) / m⌉` computed via integer ceiling division. -/
@[expose] def init2 (y m : ℕ) : ℕ :=
  2 ^ ((Nat.log 2 y + 1 + m - 1) / m)

/-- Unfolding lemma for `init2`. -/
theorem init2_def (y m : ℕ) :
    init2 y m = 2 ^ ((Nat.log 2 y + 1 + m - 1) / m) :=
  rfl

/-- For `m > 0`, the initial guess `init2 y m` is at least `2`. -/
theorem two_le_init2 (y : ℕ) {m : ℕ} (hm : 0 < m) : 2 ≤ init2 y m := by
  rw [init2_def]
  have hexp : 1 ≤ (Nat.log 2 y + 1 + m - 1) / m := Nat.div_pos (by omega) hm
  simpa using Nat.pow_le_pow_right (by norm_num : 0 < 2) hexp

/-- For `y > 0` and `m > 0`, `init2 y m` equals `2 ^ ⌈(⌊logb 2 y⌋ + 1) / m⌉`. -/
theorem init2_eq_two_pow_ceil {y m : ℕ} (hy : 0 < y) (hm : 0 < m) :
    (init2 y m : ℝ) = (2 : ℝ) ^ ⌈((⌊Real.logb 2 (y : ℝ)⌋ : ℝ) + 1) / (m : ℝ)⌉ := by
  set a : ℕ := Nat.log 2 y + 1
  set q : ℕ := (a + m - 1) / m
  have ha_pos : 0 < a := Nat.succ_pos _
  have hmR : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hq_le : q * m ≤ a + m - 1 := Nat.div_mul_le_self (a + m - 1) m
  have ha_lt : a + m - 1 < q * m + m := Nat.lt_div_mul_add hm
  have hceil_q : ⌈(a : ℝ) / (m : ℝ)⌉ = (q : ℤ) := by
    rw [Int.ceil_eq_iff, Int.cast_natCast, lt_div_iff₀ hmR, div_le_iff₀ hmR]
    constructor
    · exact_mod_cast (by linarith [show (q * m : ℤ) - (m : ℤ) < (a : ℤ) by omega] :
        ((q : ℤ) - 1) * (m : ℤ) < (a : ℤ))
    · exact_mod_cast (by omega : (a : ℤ) ≤ (q * m : ℤ))
  have ha_real : (a : ℝ) = (⌊Real.logb 2 (y : ℝ)⌋ : ℝ) + 1 := by
    simp [a, ← nat_log_two_eq_floor_logb hy]
  rw [init2_def, Nat.cast_pow, Nat.cast_ofNat, ← ha_real, hceil_q, zpow_natCast]

/-- For `y > 0` and `m > 1`, the real `m`-th root `y ^ (1 / m)` is at most `init2 y m`. -/
theorem rpow_inv_le_init2 {y m : ℕ} (hy : 0 < y) (hm : 1 < m) :
    (y : ℝ) ^ (1 / (m : ℝ)) ≤ (init2 y m : ℝ) := by
  have hm0 : 0 < m := zero_lt_one.trans hm
  have hyR : (0 : ℝ) < y := Nat.cast_pos.mpr hy
  have hmR : (0 : ℝ) < m := Nat.cast_pos.mpr hm0
  rw [init2_eq_two_pow_ceil hy hm0, rpow_inv_eq_two_pow_logb_div hyR (m : ℝ),
    ← Real.rpow_intCast (2 : ℝ)]
  refine Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) ?_
  have hdiv_le : Real.logb 2 (y : ℝ) / (m : ℝ) ≤
      ((⌊Real.logb 2 (y : ℝ)⌋ : ℝ) + 1) / (m : ℝ) :=
    div_le_div_of_nonneg_right (Int.lt_floor_add_one _).le hmR.le
  exact hdiv_le.trans (Int.le_ceil _)

/-- For `y > 0` and `m > 1`, `⌊y ^ (1 / m)⌋ ≤ init2 y m`. -/
theorem floor_rpow_inv_le_init2 {y m : ℕ} (hy : 0 < y) (hm : 1 < m) :
    ⌊(y : ℝ) ^ (1 / (m : ℝ))⌋ ≤ (init2 y m : ℤ) := by
  exact_mod_cast (Int.floor_le ((y : ℝ) ^ (1 / (m : ℝ)))).trans (rpow_inv_le_init2 hy hm)

/-! ### Derivatives and global minimum of `nrStep2Real` -/

/-- First derivative `(1 - 1 / m) - y * (1 - 1 / m) * x ^ (-m)` of `nrStep2Real y m`. -/
@[expose] noncomputable def nrStep2Deriv (y m : ℕ) (x : ℝ) : ℝ :=
  (1 - 1 / (m : ℝ)) - (y : ℝ) * (1 - 1 / (m : ℝ)) * x ^ (-(m : ℤ))

/-- Unfolding lemma for `nrStep2Deriv`. -/
theorem nrStep2Deriv_def (y m : ℕ) (x : ℝ) :
    nrStep2Deriv y m x = (1 - 1 / (m : ℝ)) - (y : ℝ) * (1 - 1 / (m : ℝ)) * x ^ (-(m : ℤ)) :=
  rfl

/-- Second derivative `y * m * (1 - 1 / m) * x ^ (-m - 1)` of `nrStep2Real y m`. -/
@[expose] noncomputable def nrStep2SecondDeriv (y m : ℕ) (x : ℝ) : ℝ :=
  (y : ℝ) * (m : ℝ) * (1 - 1 / (m : ℝ)) * x ^ (-(m : ℤ) - 1)

/-- Unfolding lemma for `nrStep2SecondDeriv`. -/
theorem nrStep2SecondDeriv_def (y m : ℕ) (x : ℝ) :
    nrStep2SecondDeriv y m x =
      (y : ℝ) * (m : ℝ) * (1 - 1 / (m : ℝ)) * x ^ (-(m : ℤ) - 1) :=
  rfl

/-- For `m > 0` and `x > 0`, `nrStep2Real y m` has derivative `nrStep2Deriv y m x` at `x`. -/
theorem hasDerivAt_nrStep2Real (y : ℕ) {m : ℕ} (hm : 0 < m) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (nrStep2Real y m) (nrStep2Deriv y m x) x := by
  have hmR : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hfun : nrStep2Real y m =
      fun t : ℝ => (((m : ℝ) - 1) * t + (y : ℝ) * t ^ (-((m - 1 : ℕ) : ℤ))) * (1 / (m : ℝ)) := by
    ext t; rw [nrStep2Real_def, div_eq_mul_inv, zpow_neg, zpow_natCast]
  rw [hfun]
  have h1 : HasDerivAt (fun t : ℝ => ((m : ℝ) - 1) * t) ((m : ℝ) - 1) x := by
    simpa using (hasDerivAt_id x).const_mul ((m : ℝ) - 1)
  have h2 := (hasDerivAt_zpow (-((m - 1 : ℕ) : ℤ)) x (Or.inl hx.ne')).const_mul (y : ℝ)
  convert (h1.add h2).mul_const (1 / (m : ℝ)) using 1
  have hexp : -((m - 1 : ℕ) : ℤ) - 1 = -(m : ℤ) := by omega
  have hcoeff : ((-((m - 1 : ℕ) : ℤ) : ℤ) : ℝ) = 1 - (m : ℝ) := by
    rw [Int.cast_neg, Int.cast_natCast, Nat.cast_sub hm, Nat.cast_one]; ring
  rw [hexp, hcoeff, nrStep2Deriv_def]
  field_simp; ring

/-- For `m > 0` and `x > 0`, `nrStep2Deriv y m` has derivative `nrStep2SecondDeriv y m x`
at `x`. -/
theorem hasDerivAt_nrStep2Deriv (y : ℕ) {m : ℕ} (hm : 0 < m) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (nrStep2Deriv y m) (nrStep2SecondDeriv y m x) x := by
  have hmR : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hfun : nrStep2Deriv y m =
      (fun _ : ℝ => 1 - 1 / (m : ℝ)) -
        fun t : ℝ => (y : ℝ) * (1 - 1 / (m : ℝ)) * t ^ (-(m : ℤ)) := by
    ext t; rfl
  rw [hfun]
  have hz := (hasDerivAt_zpow (-(m : ℤ)) x (Or.inl hx.ne')).const_mul
    ((y : ℝ) * (1 - 1 / (m : ℝ)))
  convert (hasDerivAt_const x (1 - 1 / (m : ℝ))).sub hz using 1
  rw [nrStep2SecondDeriv_def]
  push_cast; field_simp; ring

/-- At `x = y ^ (1 / m)`, the first derivative `nrStep2Deriv y m x` vanishes. -/
theorem nrStep2Deriv_at_rpow_inv {y m : ℕ} (hy : 0 < y) (hm : 1 < m) :
    nrStep2Deriv y m ((y : ℝ) ^ (1 / (m : ℝ))) = 0 := by
  have hm0 : 0 < m := zero_lt_one.trans hm
  have hyR : (y : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hy.ne'
  have hpow : ((y : ℝ) ^ (1 / (m : ℝ))) ^ m = (y : ℝ) :=
    rpow_inv_pow_self (Nat.cast_nonneg y) hm0
  rw [nrStep2Deriv_def, zpow_neg, zpow_natCast, hpow]
  field_simp; ring

/-- For `y > 0`, `m > 1`, and `x > 0`, the second derivative `nrStep2SecondDeriv y m x` is
strictly positive. -/
theorem nrStep2SecondDeriv_pos {y m : ℕ} (hy : 0 < y) (hm : 1 < m) {x : ℝ} (hx : 0 < x) :
    0 < nrStep2SecondDeriv y m x := by
  have hyR : (0 : ℝ) < y := Nat.cast_pos.mpr hy
  have hmR : (0 : ℝ) < m := Nat.cast_pos.mpr (zero_lt_one.trans hm)
  have hfactor : 0 < 1 - 1 / (m : ℝ) := by
    rw [sub_pos, div_lt_one hmR]; exact Nat.one_lt_cast.mpr hm
  rw [nrStep2SecondDeriv_def]
  exact mul_pos (mul_pos (mul_pos hyR hmR) hfactor) (zpow_pos hx _)

/-- Value of the second derivative `nrStep2SecondDeriv` at the critical point `y ^ (1 / m)`. -/
theorem nrStep2SecondDeriv_at_rpow_inv {y m : ℕ} (hy : 0 < y) (hm : 1 < m) :
    nrStep2SecondDeriv y m ((y : ℝ) ^ (1 / (m : ℝ))) =
      (y : ℝ) * (m : ℝ) * (1 - 1 / (m : ℝ)) * (1 / (y : ℝ)) *
        (1 / (y : ℝ) ^ (1 / (m : ℝ))) := by
  have hm0 : 0 < m := zero_lt_one.trans hm
  have hpos : 0 < (y : ℝ) ^ (1 / (m : ℝ)) := rpow_inv_pos_of_pos (Nat.cast_pos.mpr hy) m
  have hpow : ((y : ℝ) ^ (1 / (m : ℝ))) ^ m = (y : ℝ) :=
    rpow_inv_pow_self (Nat.cast_nonneg y) hm0
  rw [nrStep2SecondDeriv_def, sub_eq_add_neg (-(m : ℤ)) 1, zpow_add₀ hpos.ne', zpow_neg,
    zpow_natCast, hpow, zpow_neg_one]
  simp only [one_div]; ring

/-- `y ^ (1 / m)` is a fixed point of `nrStep2Real y m` for `y > 0` and `m > 0`. -/
theorem nrStep2Real_at_rpow_inv {y m : ℕ} (hy : 0 < y) (hm : 0 < m) :
    nrStep2Real y m ((y : ℝ) ^ (1 / (m : ℝ))) = (y : ℝ) ^ (1 / (m : ℝ)) := by
  set r : ℝ := (y : ℝ) ^ (1 / (m : ℝ))
  have hr_pos : 0 < r := rpow_inv_pos_of_pos (Nat.cast_pos.mpr hy) m
  have hpow : r ^ m = (y : ℝ) := rpow_inv_pow_self (Nat.cast_nonneg y) hm
  have hr_m1 : r ^ (m - 1) ≠ 0 := pow_ne_zero _ hr_pos.ne'
  have hmR : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hpow_split : r ^ m = r ^ (m - 1) * r := by rw [← pow_succ, Nat.sub_add_cancel hm]
  rw [nrStep2Real_def, ← hpow, hpow_split, mul_div_cancel_left₀ _ hr_m1]
  field_simp; ring

/-- Global lower bound: for `y > 0`, `m > 1`, and `x > 0`, `y ^ (1 / m) ≤ nrStep2Real y m x`. -/
theorem rpow_inv_le_nrStep2Real {y m : ℕ} (hy : 0 < y) (hm : 1 < m) {x : ℝ} (hx : 0 < x) :
    (y : ℝ) ^ (1 / (m : ℝ)) ≤ nrStep2Real y m x := by
  set r : ℝ := (y : ℝ) ^ (1 / (m : ℝ))
  have hm0 : 0 < m := zero_lt_one.trans hm
  have hyR : (0 : ℝ) < y := Nat.cast_pos.mpr hy
  have hmR : (0 : ℝ) < m := Nat.cast_pos.mpr hm0
  have hr_pos : 0 < r := rpow_inv_pos_of_pos hyR m
  have hpow : r ^ m = (y : ℝ) := rpow_inv_pow_self hyR.le hm0
  have hfactor : 0 < 1 - 1 / (m : ℝ) := by
    rw [sub_pos, div_lt_one hmR]; exact Nat.one_lt_cast.mpr hm
  have hderiv_eq : ∀ t : ℝ, 0 < t → deriv (nrStep2Real y m) t = nrStep2Deriv y m t :=
    fun t ht => (hasDerivAt_nrStep2Real y hm0 ht).deriv
  have hdiff_on : ∀ S : Set ℝ, (∀ t ∈ S, 0 < t) → DifferentiableOn ℝ (nrStep2Real y m) S :=
    fun S hS t ht =>
      (hasDerivAt_nrStep2Real y hm0 (hS t ht)).differentiableAt.differentiableWithinAt
  have hcont_on : ∀ S : Set ℝ, (∀ t ∈ S, 0 < t) → ContinuousOn (nrStep2Real y m) S :=
    fun S hS t ht =>
      (hasDerivAt_nrStep2Real y hm0 (hS t ht)).continuousAt.continuousWithinAt
  have hmin : nrStep2Real y m r = r := nrStep2Real_at_rpow_inv hy hm0
  rcases le_or_gt x r with hxr | hrx
  · have hanti : AntitoneOn (nrStep2Real y m) (Set.Ioc 0 r) := by
      refine antitoneOn_of_deriv_nonpos (convex_Ioc 0 r)
        (hcont_on _ fun _ ht => ht.1) (hdiff_on _ fun _ ht => (interior_subset ht).1) ?_
      intro t ht
      rw [interior_Ioc] at ht
      rw [hderiv_eq t ht.1, nrStep2Deriv_def, zpow_neg, zpow_natCast]
      have hdiv_ge : 1 ≤ (y : ℝ) * (t ^ m)⁻¹ := by
        rw [← div_eq_mul_inv, one_le_div (pow_pos ht.1 m), ← hpow]
        exact pow_le_pow_left₀ ht.1.le ht.2.le m
      nlinarith
    simpa [hmin] using hanti ⟨hx, hxr⟩ ⟨hr_pos, le_rfl⟩ hxr
  · have hmono : MonotoneOn (nrStep2Real y m) (Set.Ici r) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici r)
        (hcont_on _ fun _ ht => hr_pos.trans_le ht)
        (hdiff_on _ fun _ ht => hr_pos.trans_le (interior_subset ht)) ?_
      intro t ht
      rw [interior_Ici] at ht
      have ht_pos : 0 < t := hr_pos.trans ht
      rw [hderiv_eq t ht_pos, nrStep2Deriv_def, zpow_neg, zpow_natCast]
      have hdiv_le : (y : ℝ) * (t ^ m)⁻¹ ≤ 1 := by
        rw [← div_eq_mul_inv, div_le_one (pow_pos ht_pos m), ← hpow]
        exact pow_le_pow_left₀ hr_pos.le ht.le m
      nlinarith
    simpa [hmin] using hmono (Set.mem_Ici.mpr le_rfl) hrx.le hrx.le

/-- For `y > 0`, `m > 1`, and `x > 0`, `⌊y ^ (1 / m)⌋ ≤ nrStep2Nat y m x`. -/
theorem floor_rpow_inv_le_nrStep2Nat {y m x : ℕ} (hy : 0 < y) (hm : 1 < m) (hx : 0 < x) :
    ⌊(y : ℝ) ^ (1 / (m : ℝ))⌋ ≤ (nrStep2Nat y m x : ℤ) := by
  rw [nrStep2Nat_eq_floor_real y (zero_lt_one.trans hm) x]
  exact Int.floor_mono (rpow_inv_le_nrStep2Real hy hm (Nat.cast_pos.mpr hx))

/-! ### Iterative sequence `seq2` and convergence cases -/

/-- Sequence generated by Algorithm `F2` starting at `init2 y m` and iterating `nrStep2Nat`. -/
@[expose] def seq2 (y m : ℕ) : ℕ → ℕ
  | 0 => init2 y m
  | i + 1 => nrStep2Nat y m (seq2 y m i)

/-- Base-case unfolding for `seq2`. -/
theorem seq2_zero (y m : ℕ) : seq2 y m 0 = init2 y m := rfl

/-- Step unfolding for `seq2`. -/
theorem seq2_succ (y m i : ℕ) : seq2 y m (i + 1) = nrStep2Nat y m (seq2 y m i) := rfl

private lemma one_le_floor_rpow_inv {y m : ℕ} (hy : 0 < y) :
    (1 : ℤ) ≤ ⌊(y : ℝ) ^ (1 / (m : ℝ))⌋ := by
  rw [Int.le_floor, Int.cast_one]
  exact Real.one_le_rpow (by exact_mod_cast hy) (by positivity)

/-- Every iterate `seq2 y m i` satisfies `⌊y ^ (1 / m)⌋ ≤ seq2 y m i` (for `y > 0`, `m > 1`). -/
theorem seq2_ge_floor_rpow {y m : ℕ} (hy : 0 < y) (hm : 1 < m) (i : ℕ) :
    ⌊(y : ℝ) ^ (1 / (m : ℝ))⌋ ≤ (seq2 y m i : ℤ) := by
  induction i with
  | zero => exact floor_rpow_inv_le_init2 hy hm
  | succ i ih =>
      exact floor_rpow_inv_le_nrStep2Nat hy hm
        (by exact_mod_cast (one_le_floor_rpow_inv hy).trans ih)

/-- Every iterate `seq2 y m i` is strictly positive for `y > 0` and `m > 1`. -/
theorem seq2_pos {y m : ℕ} (hy : 0 < y) (hm : 1 < m) (i : ℕ) : 0 < seq2 y m i := by
  exact_mod_cast (one_le_floor_rpow_inv hy).trans (seq2_ge_floor_rpow hy hm i)

/-- First step non-increase: `seq2 y m 1 ≤ seq2 y m 0` for `y > 0` and `m > 1`. -/
theorem seq2_one_le_seq2_zero {y m : ℕ} (hy : 0 < y) (hm : 1 < m) :
    seq2 y m 1 ≤ seq2 y m 0 := by
  have hm0 : 0 < m := zero_lt_one.trans hm
  rw [seq2_succ, seq2_zero, nrStep2Nat_def]
  have hr : (y : ℝ) ^ (1 / (m : ℝ)) ≤ (init2 y m : ℝ) := rpow_inv_le_init2 hy hm
  have hpowR : (y : ℝ) ≤ (init2 y m : ℝ) ^ m := by
    rw [← rpow_inv_pow_self (Nat.cast_nonneg y) hm0]
    exact pow_le_pow_left₀ (Real.rpow_nonneg (Nat.cast_nonneg y) _) hr m
  have hmul : y ≤ init2 y m ^ (m - 1) * init2 y m := by
    rw [← pow_succ, Nat.sub_add_cancel hm0]; exact_mod_cast hpowR
  have hdiv : y / init2 y m ^ (m - 1) ≤ init2 y m := Nat.div_le_of_le_mul hmul
  refine Nat.div_le_of_le_mul ?_
  have hsum : (m - 1) * init2 y m + init2 y m = m * init2 y m := by zify [hm0]; ring
  exact (Nat.add_le_add_left hdiv _).trans_eq hsum

/-- If `y ^ (1 / m) < seq2 y m i`, then `seq2 y m (i + 1) ≤ seq2 y m i - 1`. -/
theorem seq2_succ_le_sub_one_of_gt_rpow {y m i : ℕ} (hy : 0 < y) (hm : 1 < m)
    (hgt : (y : ℝ) ^ (1 / (m : ℝ)) < (seq2 y m i : ℝ)) :
    seq2 y m (i + 1) ≤ seq2 y m i - 1 := by
  have hm0 : 0 < m := zero_lt_one.trans hm
  set x : ℕ := seq2 y m i
  have hx : 0 < x := seq2_pos hy hm i
  have hpow : y < x ^ m := (lt_pow_iff_rpow_inv_lt hm0).mpr hgt
  have hmul_lt : y < x ^ (m - 1) * x := by rwa [← pow_succ, Nat.sub_add_cancel hm0]
  have hdiv_le : y / x ^ (m - 1) ≤ x - 1 := Nat.le_pred_of_lt (Nat.div_lt_of_lt_mul hmul_lt)
  have hnum : (m - 1) * x + y / x ^ (m - 1) ≤ m * (x - 1) + (m - 1) := by
    have hsum : (m - 1) * x + (x - 1) = m * (x - 1) + (m - 1) := by zify [hm0, hx]; ring
    exact (Nat.add_le_add_left hdiv_le _).trans_eq hsum
  have hquot : (m * (x - 1) + (m - 1)) / m = x - 1 := by
    rw [Nat.mul_add_div hm0, Nat.div_eq_of_lt (Nat.sub_lt hm0 zero_lt_one), add_zero]
  rw [seq2_succ, nrStep2Nat_def]
  exact (Nat.div_le_div_right hnum).trans_eq hquot

/-- If `y ^ (1 / m) < seq2 y m i`, then `seq2 y m (i + 1) < seq2 y m i`. -/
theorem seq2_succ_lt_of_gt_rpow {y m i : ℕ} (hy : 0 < y) (hm : 1 < m)
    (hgt : (y : ℝ) ^ (1 / (m : ℝ)) < (seq2 y m i : ℝ)) :
    seq2 y m (i + 1) < seq2 y m i :=
  lt_of_le_of_lt (seq2_succ_le_sub_one_of_gt_rpow hy hm hgt)
    (Nat.sub_lt (seq2_pos hy hm i) zero_lt_one)

/-- Repaired lower bound equality: if `seq2 y m i ≤ y ^ (1 / m)`, then
`seq2 y m i = ⌊y ^ (1 / m)⌋`. -/
theorem seq2_eq_floor_of_le_rpow {y m i : ℕ} (hy : 0 < y) (hm : 1 < m)
    (hle : (seq2 y m i : ℝ) ≤ (y : ℝ) ^ (1 / (m : ℝ))) :
    (seq2 y m i : ℤ) = ⌊(y : ℝ) ^ (1 / (m : ℝ))⌋ :=
  le_antisymm (Int.le_floor.mpr hle) (seq2_ge_floor_rpow hy hm i)

/-- Equivalence between `seq2 y m i = y ^ (1 / m)` and `seq2 y m i ^ m = y`. -/
theorem seq2_eq_rpow_iff_pow_eq {y m i : ℕ} (hy : 0 < y) (hm : 0 < m) :
    (seq2 y m i : ℝ) = (y : ℝ) ^ (1 / (m : ℝ)) ↔ seq2 y m i ^ m = y := by
  constructor
  · intro h
    have hp : ((seq2 y m i : ℝ)) ^ m = (y : ℝ) := by
      rw [h, rpow_inv_pow_self (Nat.cast_pos.mpr hy).le hm]
    exact_mod_cast hp
  · intro h
    conv_rhs => rw [← h]
    rw [Nat.cast_pow, one_div, Real.pow_rpow_inv_natCast (Nat.cast_nonneg _) hm.ne']

/-- Case 2 stopping criterion: if `seq2 y m i ≤ seq2 y m (i + 1)`, then
`seq2 y m i = ⌊y ^ (1 / m)⌋`. -/
theorem seq2_eq_floor_of_le_succ {y m i : ℕ} (hy : 0 < y) (hm : 1 < m)
    (hstop : seq2 y m i ≤ seq2 y m (i + 1)) :
    (seq2 y m i : ℤ) = ⌊(y : ℝ) ^ (1 / (m : ℝ))⌋ := by
  rcases le_or_gt (seq2 y m i : ℝ) ((y : ℝ) ^ (1 / (m : ℝ))) with hle | hgt
  · exact seq2_eq_floor_of_le_rpow hy hm hle
  · exact False.elim ((seq2_succ_lt_of_gt_rpow hy hm hgt).not_ge hstop)

/-- Fixed-point inequality equivalence: `x ≤ nrStep2Real y m x ↔ x ^ m ≤ y`. -/
theorem nrStep2Real_ge_iff_pow_le {y m x : ℕ} (hm : 0 < m) (hx : 0 < x) :
    (x : ℝ) ≤ nrStep2Real y m (x : ℝ) ↔ x ^ m ≤ y := by
  have hmR : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hxm1 : (0 : ℝ) < (x : ℝ) ^ (m - 1) := pow_pos (Nat.cast_pos.mpr hx) _
  have hpow : (x : ℝ) * (x : ℝ) ^ (m - 1) = ((x ^ m : ℕ) : ℝ) := by
    rw [Nat.cast_pow, mul_comm, ← pow_succ, Nat.sub_add_cancel hm]
  rw [nrStep2Real_def, mul_one_div, le_div_iff₀ hmR]
  have h1 : (x : ℝ) * (m : ℝ) ≤ ((m : ℝ) - 1) * (x : ℝ) + (y : ℝ) / (x : ℝ) ^ (m - 1) ↔
      (x : ℝ) ≤ (y : ℝ) / (x : ℝ) ^ (m - 1) := ⟨fun h => by linarith, fun h => by linarith⟩
  rw [h1, le_div_iff₀ hxm1, hpow, Nat.cast_le]

/-- Case 3 stopping criterion: if `seq2 y m i ^ m ≤ y`, then
`seq2 y m i = ⌊y ^ (1 / m)⌋`. -/
theorem seq2_eq_floor_of_pow_le {y m i : ℕ} (hy : 0 < y) (hm : 1 < m)
    (hle : seq2 y m i ^ m ≤ y) :
    (seq2 y m i : ℤ) = ⌊(y : ℝ) ^ (1 / (m : ℝ))⌋ :=
  seq2_eq_floor_of_le_rpow hy hm ((pow_le_iff_le_rpow_inv (zero_lt_one.trans hm)).mp hle)

/-! ### Algorithm `F2` (`findFloor2`), correctness, and examples -/

/-- Bounded loop implementing Algorithm `F2` (`FindFloor2`), advancing `i` while
`seq2 y m (i + 1) < seq2 y m i` and returning `seq2 y m i` once Case 2 or Case 3 succeeds. -/
@[expose] def findFloor2Loop (y m : ℕ) : ℕ → ℕ → ℕ
  | 0, i => seq2 y m i
  | fuel + 1, i =>
      let xi := seq2 y m i
      let xnext := nrStep2Nat y m xi
      if xnext < xi then
        findFloor2Loop y m fuel (i + 1)
      else if xi ≤ xnext ∧ checkCandidateSolution xi y m = true then
        xi
      else if (xi ^ m = y ∨ xi ^ m < y) ∧ checkCandidateSolution xi y m = true then
        xi
      else
        findFloor2Loop y m fuel (i + 1)

/-- Algorithm `F2` (`FindFloor2`): computes `⌊y ^ (1 / m)⌋` starting from `init2 y m`
with sufficient termination fuel `init2 y m + 1`. -/
@[expose] def findFloor2 (y m : ℕ) : ℕ :=
  findFloor2Loop y m (init2 y m + 1) 0

/-- Unfolding lemma for `findFloor2`. -/
theorem findFloor2_def (y m : ℕ) :
    findFloor2 y m = findFloor2Loop y m (init2 y m + 1) 0 :=
  rfl

private lemma findFloor2Loop_correct {y m : ℕ} (hy : 0 < y) (hm : 1 < m) :
    ∀ fuel i : ℕ, seq2 y m i < fuel →
      ((findFloor2Loop y m fuel i : ℕ) : ℤ) = ⌊(y : ℝ) ^ (1 / (m : ℝ))⌋
  | 0, i, hfuel => False.elim (Nat.not_lt_zero _ hfuel)
  | fuel + 1, i, hfuel => by
      rw [findFloor2Loop]
      split_ifs with hlt hcond hcond2
      · exact findFloor2Loop_correct hy hm fuel (i + 1)
          (lt_of_lt_of_le hlt (Nat.lt_succ_iff.mp hfuel))
      · exact seq2_eq_floor_of_le_succ hy hm (Nat.le_of_not_lt hlt)
      · exact seq2_eq_floor_of_le_succ hy hm (Nat.le_of_not_lt hlt)
      · have hle : seq2 y m i ≤ seq2 y m (i + 1) := Nat.le_of_not_lt hlt
        have hchk : checkCandidateSolution (seq2 y m i) y m = true :=
          (checkCandidateSolution_eq_true_iff_floor_rpow (zero_lt_one.trans hm)).mpr
            (seq2_eq_floor_of_le_succ hy hm hle).symm
        exact False.elim (hcond ⟨hle, hchk⟩)

/-- Main correctness theorem for Algorithm `F2`: for `y > 0` and `m > 1`,
`findFloor2 y m = ⌊y ^ (1 / m)⌋`. -/
theorem findFloor2_correct {y m : ℕ} (hy : 0 < y) (hm : 1 < m) :
    ((findFloor2 y m : ℕ) : ℤ) = ⌊(y : ℝ) ^ (1 / (m : ℝ))⌋ :=
  findFloor2Loop_correct hy hm (init2 y m + 1) 0 (Nat.lt_succ_self _)

/-- Variant of `findFloor2_correct` under the hypothesis `y > 2` and `m > 1`. -/
theorem findFloor2_correct_of_two_lt {y m : ℕ} (hy : 2 < y) (hm : 1 < m) :
    ((findFloor2 y m : ℕ) : ℤ) = ⌊(y : ℝ) ^ (1 / (m : ℝ))⌋ :=
  findFloor2_correct (zero_lt_two.trans hy) hm

/-- Identification of `findFloor2 y m` with `Nat.nthRoot m y` for `y > 0` and `m > 1`. -/
theorem findFloor2_eq_nthRoot {y m : ℕ} (hy : 0 < y) (hm : 1 < m) :
    findFloor2 y m = Nat.nthRoot m y := by
  have h1 : (findFloor2 y m : ℤ) = ⌊(y : ℝ) ^ (1 / (m : ℝ))⌋ := findFloor2_correct hy hm
  rw [floor_rpow_inv_eq_nthRoot (zero_lt_one.trans hm)] at h1
  exact Nat.cast_inj.mp h1

private lemma seq2_zero_of_log {y m k v : ℕ} (h1 : 2 ^ k ≤ y) (h2 : y < 2 ^ (k + 1))
    (hv : 2 ^ ((k + 1 + m - 1) / m) = v) : seq2 y m 0 = v := by
  rw [seq2_zero, init2_def, Nat.log_eq_of_pow_le_of_lt_pow h1 h2, hv]

private lemma seq2_step_eq {y m i a b : ℕ} (hi : seq2 y m i = a)
    (h : ((m - 1) * a + y / a ^ (m - 1)) / m = b) : seq2 y m (i + 1) = b := by
  rw [seq2_succ, hi, nrStep2Nat_def, h]

private lemma findFloor2Loop_step_lt {y m fuel i a b : ℕ}
    (h1 : seq2 y m i = a) (h2 : seq2 y m (i + 1) = b) (hlt : b < a) :
    findFloor2Loop y m (fuel + 1) i = findFloor2Loop y m fuel (i + 1) := by
  have hlt' : nrStep2Nat y m (seq2 y m i) < seq2 y m i := by
    rw [← seq2_succ, h1, h2]; exact hlt
  rw [findFloor2Loop]; split_ifs; rfl

private lemma findFloor2Loop_step_stop {y m fuel i a b : ℕ}
    (h1 : seq2 y m i = a) (h2 : seq2 y m (i + 1) = b)
    (hle : a ≤ b) (hpow : a ^ m ≤ y ∧ y < (a + 1) ^ m) :
    findFloor2Loop y m (fuel + 1) i = a := by
  have hle' : seq2 y m i ≤ nrStep2Nat y m (seq2 y m i) := by
    rw [← seq2_succ, h1, h2]; exact hle
  have hchk : checkCandidateSolution (seq2 y m i) y m = true := by
    rw [h1, checkCandidateSolution_eq_true_iff]; exact hpow
  rw [findFloor2Loop]
  split_ifs with hlt hcond <;>
    first | exact False.elim ((Nat.not_lt.mpr hle') hlt) | exact h1 |
      exact False.elim (hcond ⟨hle', hchk⟩)

/-- Concrete trace and output of `seq2` and `findFloor2` for `y = 10 ^ 8`, `m = 8`. -/
theorem example5_seq2_and_findFloor2 :
    seq2 (10 ^ 8) 8 0 = 16 ∧ seq2 (10 ^ 8) 8 1 = 14 ∧
      seq2 (10 ^ 8) 8 2 = 12 ∧ seq2 (10 ^ 8) 8 3 = 10 ∧
      seq2 (10 ^ 8) 8 4 = 10 ∧ findFloor2 (10 ^ 8) 8 = 10 := by
  have h0 : seq2 (10 ^ 8) 8 0 = 16 :=
    seq2_zero_of_log (k := 26) (by norm_num) (by norm_num) (by norm_num)
  have h1 : seq2 (10 ^ 8) 8 1 = 14 := seq2_step_eq h0 (by norm_num)
  have h2 : seq2 (10 ^ 8) 8 2 = 12 := seq2_step_eq h1 (by norm_num)
  have h3 : seq2 (10 ^ 8) 8 3 = 10 := seq2_step_eq h2 (by norm_num)
  have h4 : seq2 (10 ^ 8) 8 4 = 10 := seq2_step_eq h3 (by norm_num)
  have hfind : findFloor2 (10 ^ 8) 8 = 10 := by
    rw [findFloor2_def, show init2 (10 ^ 8) 8 = 16 from h0,
      findFloor2Loop_step_lt h0 h1 (by decide), findFloor2Loop_step_lt h1 h2 (by decide),
      findFloor2Loop_step_lt h2 h3 (by decide),
      findFloor2Loop_step_stop h3 h4 (by decide) (by norm_num)]
  exact ⟨h0, h1, h2, h3, h4, hfind⟩

/-- Concrete trace and output of `seq2` and `findFloor2` for `y = 96889010407`, `m = 13`. -/
theorem example6_seq2_and_findFloor2 :
    seq2 96889010407 13 0 = 8 ∧ seq2 96889010407 13 1 = 7 ∧
      seq2 96889010407 13 2 = 7 ∧ findFloor2 96889010407 13 = 7 := by
  have h0 : seq2 96889010407 13 0 = 8 :=
    seq2_zero_of_log (k := 36) (by norm_num) (by norm_num) (by norm_num)
  have h1 : seq2 96889010407 13 1 = 7 := seq2_step_eq h0 (by norm_num)
  have h2 : seq2 96889010407 13 2 = 7 := seq2_step_eq h1 (by norm_num)
  have hfind : findFloor2 96889010407 13 = 7 := by
    rw [findFloor2_def, show init2 96889010407 13 = 8 from h0,
      findFloor2Loop_step_lt h0 h1 (by decide),
      findFloor2Loop_step_stop h1 h2 (by decide) (by norm_num)]
  exact ⟨h0, h1, h2, hfind⟩

/-- Concrete trace and output of `seq2` and `findFloor2` for `y = 52523350144`, `m = 7`. -/
theorem example7_seq2_and_findFloor2 :
    seq2 52523350144 7 0 = 64 ∧ seq2 52523350144 7 1 = 54 ∧
      seq2 52523350144 7 2 = 46 ∧ seq2 52523350144 7 3 = 40 ∧
      seq2 52523350144 7 4 = 36 ∧ seq2 52523350144 7 5 = 34 ∧
      seq2 52523350144 7 6 = 34 ∧ findFloor2 52523350144 7 = 34 := by
  have h0 : seq2 52523350144 7 0 = 64 :=
    seq2_zero_of_log (k := 35) (by norm_num) (by norm_num) (by norm_num)
  have h1 : seq2 52523350144 7 1 = 54 := seq2_step_eq h0 (by norm_num)
  have h2 : seq2 52523350144 7 2 = 46 := seq2_step_eq h1 (by norm_num)
  have h3 : seq2 52523350144 7 3 = 40 := seq2_step_eq h2 (by norm_num)
  have h4 : seq2 52523350144 7 4 = 36 := seq2_step_eq h3 (by norm_num)
  have h5 : seq2 52523350144 7 5 = 34 := seq2_step_eq h4 (by norm_num)
  have h6 : seq2 52523350144 7 6 = 34 := seq2_step_eq h5 (by norm_num)
  have hfind : findFloor2 52523350144 7 = 34 := by
    rw [findFloor2_def, show init2 52523350144 7 = 64 from h0,
      findFloor2Loop_step_lt h0 h1 (by decide), findFloor2Loop_step_lt h1 h2 (by decide),
      findFloor2Loop_step_lt h2 h3 (by decide), findFloor2Loop_step_lt h3 h4 (by decide),
      findFloor2Loop_step_lt h4 h5 (by decide),
      findFloor2Loop_step_stop h5 h6 (by decide) (by norm_num)]
  exact ⟨h0, h1, h2, h3, h4, h5, h6, hfind⟩

/-- Concrete trace and output of `seq2` and `findFloor2` for `y = 52523350141`, `m = 7`. -/
theorem example8_seq2_and_findFloor2 :
    seq2 52523350141 7 0 = 64 ∧ seq2 52523350141 7 1 = 54 ∧
      seq2 52523350141 7 2 = 46 ∧ seq2 52523350141 7 3 = 40 ∧
      seq2 52523350141 7 4 = 36 ∧ seq2 52523350141 7 5 = 34 ∧
      seq2 52523350141 7 6 = 33 ∧ seq2 52523350141 7 7 = 34 ∧
      findFloor2 52523350141 7 = 33 := by
  have h0 : seq2 52523350141 7 0 = 64 :=
    seq2_zero_of_log (k := 35) (by norm_num) (by norm_num) (by norm_num)
  have h1 : seq2 52523350141 7 1 = 54 := seq2_step_eq h0 (by norm_num)
  have h2 : seq2 52523350141 7 2 = 46 := seq2_step_eq h1 (by norm_num)
  have h3 : seq2 52523350141 7 3 = 40 := seq2_step_eq h2 (by norm_num)
  have h4 : seq2 52523350141 7 4 = 36 := seq2_step_eq h3 (by norm_num)
  have h5 : seq2 52523350141 7 5 = 34 := seq2_step_eq h4 (by norm_num)
  have h6 : seq2 52523350141 7 6 = 33 := seq2_step_eq h5 (by norm_num)
  have h7 : seq2 52523350141 7 7 = 34 := seq2_step_eq h6 (by norm_num)
  have hfind : findFloor2 52523350141 7 = 33 := by
    rw [findFloor2_def, show init2 52523350141 7 = 64 from h0,
      findFloor2Loop_step_lt h0 h1 (by decide), findFloor2Loop_step_lt h1 h2 (by decide),
      findFloor2Loop_step_lt h2 h3 (by decide), findFloor2Loop_step_lt h3 h4 (by decide),
      findFloor2Loop_step_lt h4 h5 (by decide), findFloor2Loop_step_lt h5 h6 (by decide),
      findFloor2Loop_step_stop h6 h7 (by decide) (by norm_num)]
  exact ⟨h0, h1, h2, h3, h4, h5, h6, h7, hfind⟩

/-- Counterexample at `y = 52523350141`, `m = 7`, `i = 6` to the unguarded lower bound
`x_i ≥ y ^ (1 / m)`: `seq2 52523350141 7 6 = 33 < 52523350141 ^ (1 / 7)`. -/
theorem example8_seq2_six_lt_rpow :
    (seq2 52523350141 7 6 : ℝ) < (52523350141 : ℝ) ^ (1 / (7 : ℝ)) := by
  rw [example8_seq2_and_findFloor2.2.2.2.2.2.2.1, one_div,
    Real.lt_rpow_inv_iff_of_pos (by norm_num) (by norm_num) (by norm_num)]
  norm_num

end

end Papers.arxiv_2607_03462
