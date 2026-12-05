module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Bogdan Dumitru and Mihai Prunescu, "Straight-line programs for the solutions of Pell's equation",
arXiv:2609.28649, https://arxiv.org/abs/2609.28649. Original paper copyright (c) 2026 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.Floor.Defs
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.NumberTheory.Pell

import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Find
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Reconstruction of Pell's Fundamental Solution from Coordinate Sums

This module develops the nonnegative solution sequence `(X_n, Y_n)` of Pell's equation
`x ^ 2 - d * y ^ 2 = 1` over `Pell.Solution₁ (d : ℤ)` for nonsquare integers `d ≥ 2`, proves the
exact reconstruction of the fundamental solution `(X_1, Y_1)` from coordinate sums over a square
box `{0, ..., K - 1}^2` (`K > X_1`), proves the geometric growth and sum bounds, proves the mutual
recovery of the coordinate sums via central-binomial ratios `R_j = 4 ^ j / C(2j, j)`, and derives
the central-binomial root-parameter bounds.

## Main declarations

- Fundamental solution and nonnegative sequence: `not_isSquare_intCast_iff`, `pellFund`,
  `isFundamental_pellFund`, `pellFund_eq_of_isFundamental`, `pellX`, `pellY`,
  `pellEps`, `pellEps_pow_eq`, `pellEps_inv_pow_eq`, `pellX_add_two_int`,
  `pellY_add_two_int`, `pellX_strictMono`, `pellY_strictMono`,
  `pellX_succ_ge_three_mul`, `pellX_lt_two_mul_pow`.
- Box enumeration and coordinate sums: `pellBoxCount`, `mem_pellBox_iff`,
  `pellSumX`, `pellSumY`, `pellSumX_eq_box_sum`, `pellSumY_eq_box_sum`,
  `pellSumX_add_mul_pellSumY_eq_box_sum`.
- Reconstruction from coordinate sums: `reconstruction_c_gt`,
  `reconstruction_sub_exact`, `reconstruction_eps_eq`, `reconstruction_dvd_x`,
  `reconstruction_dvd_y`, `reconstruction_x_eq`, `reconstruction_y_eq`.
- Coordinate sum bounds: `pellSumY_lt_pellSumX`, `pellSumX_lt_three_halves`,
  `pellSumX_lt_two_mul`, `pellSumY_lt_two_mul`.
- Coordinate recovery via central-binomial ratios: `centralBinomRatio`, `coordOmega`,
  `centralBinomRatio_succ`, `sq_centralBinomRatio_div_strictAnti`,
  `sq_centralBinomRatio_div_add_strictMono`, `coordOmega_sq_bounds`,
  `pellSumX_eq_floor_coordOmega_add_two`, `pellSumY_eq_floor_div_coordOmega`,
  `pellSumY_eq_nat_div`.
- Root-parameter bounds: `centralBinomRatio_bounds`, `rootParameter_bounds`,
  `two_le_rootParameter`.
- Concrete fundamental-solution values: `pellX_two_one`, `pellY_two_one`,
  `pellX_three_one`, `pellY_three_one`, `pellX_seven_one`, `pellY_seven_one`.

## Source correspondence

- `\label{lem:identity}`: `reconstruction_c_gt`, `reconstruction_sub_exact`,
  `reconstruction_eps_eq`, `reconstruction_dvd_x`, `reconstruction_dvd_y`,
  `reconstruction_x_eq`, `reconstruction_y_eq`.
- `\label{lem:sum-bound}`: `pellX_succ_ge_three_mul`, `pellSumY_lt_pellSumX`,
  `pellSumX_lt_three_halves`, `pellSumX_lt_two_mul`, `pellSumY_lt_two_mul`.
- `\label{thm:coordinate}`: `coordOmega_sq_bounds`,
  `pellSumX_eq_floor_coordOmega_add_two`, `pellSumY_eq_floor_div_coordOmega`,
  `pellSumY_eq_nat_div`.
- `\label{lem:root-parameter}`: `centralBinomRatio_bounds`, `rootParameter_bounds`,
  `two_le_rootParameter`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2609_28649

/-! ### Fundamental solution and nonnegative Pell sequence -/

/-- A natural number `d` is nonsquare in `ℤ` if and only if it is nonsquare in `ℕ`. -/
theorem not_isSquare_intCast_iff {d : ℕ} : ¬ IsSquare (d : ℤ) ↔ ¬ IsSquare d := by
  refine not_congr ⟨?_, fun ⟨a, h⟩ ↦ ⟨(a : ℤ), by push_cast [h]; rfl⟩⟩
  rintro ⟨a, ha⟩
  refine ⟨a.natAbs, Int.ofNat.inj ?_⟩
  change (d : ℤ) = (a.natAbs : ℤ) * (a.natAbs : ℤ)
  rw [ha, Int.natAbs_mul_self']

/-- The canonical fundamental solution of `x ^ 2 - d * y ^ 2 = 1` when `d ≥ 2` is nonsquare,
and the trivial solution `1` otherwise. -/
noncomputable def pellFund (d : ℕ) : Pell.Solution₁ (d : ℤ) := by
  classical
  exact if h : 2 ≤ d ∧ ¬ IsSquare d then
    Classical.choose (Pell.IsFundamental.exists_of_not_isSquare
      (by omega : (0 : ℤ) < (d : ℤ)) (not_isSquare_intCast_iff.mpr h.2))
  else 1

/-- For nonsquare `d ≥ 2`, `pellFund d` is a fundamental solution of `x ^ 2 - d * y ^ 2 = 1`. -/
theorem isFundamental_pellFund {d : ℕ} (hd : 2 ≤ d) (hns : ¬ IsSquare d) :
    Pell.IsFundamental (pellFund d) := by
  classical
  have h : 2 ≤ d ∧ ¬ IsSquare d := ⟨hd, hns⟩
  simpa [pellFund, h] using Classical.choose_spec
    (Pell.IsFundamental.exists_of_not_isSquare
      (by omega : (0 : ℤ) < (d : ℤ)) (not_isSquare_intCast_iff.mpr hns))

/-- Any fundamental solution of `x ^ 2 - d * y ^ 2 = 1` for nonsquare `d ≥ 2` equals `pellFund d`.
-/
theorem pellFund_eq_of_isFundamental {d : ℕ} (hd : 2 ≤ d) (hns : ¬ IsSquare d)
    {a : Pell.Solution₁ (d : ℤ)} (ha : Pell.IsFundamental a) : pellFund d = a :=
  (isFundamental_pellFund hd hns).subsingleton ha

/-- The `n`-th nonnegative `x`-coordinate `X_n` of Pell's equation `x ^ 2 - d * y ^ 2 = 1`. -/
noncomputable def pellX (d n : ℕ) : ℕ := ((pellFund d ^ n).x).toNat

/-- Defining equation of `pellX`. -/
theorem pellX_def (d n : ℕ) : pellX d n = ((pellFund d ^ n).x).toNat := rfl

/-- The `n`-th nonnegative `y`-coordinate `Y_n` of Pell's equation `x ^ 2 - d * y ^ 2 = 1`. -/
noncomputable def pellY (d n : ℕ) : ℕ := ((pellFund d ^ n).y).toNat

/-- Defining equation of `pellY`. -/
theorem pellY_def (d n : ℕ) : pellY d n = ((pellFund d ^ n).y).toNat := rfl

/-- The fundamental unit `ε = X_1 + Y_1 √d` in `ℝ`. -/
noncomputable def pellEps (d : ℕ) : ℝ :=
  (pellX d 1 : ℝ) + (pellY d 1 : ℝ) * Real.sqrt (d : ℝ)

/-- Defining equation of `pellEps`. -/
theorem pellEps_def (d : ℕ) :
    pellEps d = (pellX d 1 : ℝ) + (pellY d 1 : ℝ) * Real.sqrt (d : ℝ) := rfl

/-- The zeroth `x`-coordinate is `X_0 = 1`. -/
@[simp] theorem pellX_zero (d : ℕ) : pellX d 0 = 1 := by simp [pellX]

/-- The zeroth `y`-coordinate is `Y_0 = 0`. -/
@[simp] theorem pellY_zero (d : ℕ) : pellY d 0 = 0 := by simp [pellY]

section BasicAPI

variable {d : ℕ} (hd : 2 ≤ d) (hns : ¬ IsSquare d)
include hd hns

/-- The cast of `pellX d n` to `ℤ` equals `(pellFund d ^ n).x`. -/
theorem pellX_cast (n : ℕ) : (pellX d n : ℤ) = (pellFund d ^ n).x := by
  have hxpos : 0 < (pellFund d ^ n).x :=
    Pell.Solution₁.x_pow_pos (isFundamental_pellFund hd hns).x_pos n
  rw [pellX, Int.toNat_of_nonneg hxpos.le]

/-- The cast of `pellY d n` to `ℤ` equals `(pellFund d ^ n).y`. -/
theorem pellY_cast (n : ℕ) : (pellY d n : ℤ) = (pellFund d ^ n).y := by
  have hf := isFundamental_pellFund hd hns
  have hy : 0 ≤ (pellFund d ^ n).y := by
    cases n with
    | zero => simp
    | succ k => exact (Pell.Solution₁.y_pow_succ_pos hf.x_pos hf.2.1 k).le
  rw [pellY, Int.toNat_of_nonneg hy]

/-- Every pair `(pellX d n, pellY d n)` satisfies `X_n ^ 2 - d * Y_n ^ 2 = 1` in `ℤ`. -/
theorem pellX_sq_sub_mul_pellY_sq (n : ℕ) :
    (pellX d n : ℤ) ^ 2 - (d : ℤ) * (pellY d n : ℤ) ^ 2 = 1 := by
  rw [pellX_cast hd hns n, pellY_cast hd hns n]
  exact (pellFund d ^ n).prop

/-- Every pair `(pellX d n, pellY d n)` satisfies `X_n ^ 2 = 1 + d * Y_n ^ 2` in `ℕ`. -/
theorem pellX_sq_eq (n : ℕ) : pellX d n ^ 2 = 1 + d * pellY d n ^ 2 := by
  have h := pellX_sq_sub_mul_pellY_sq hd hns n
  exact_mod_cast (by linarith : (pellX d n : ℤ) ^ 2 = 1 + (d : ℤ) * (pellY d n : ℤ) ^ 2)

/-- The fundamental `x`-coordinate satisfies `X_1 ≥ 2`. -/
theorem two_le_pellX_one : 2 ≤ pellX d 1 := by
  have h1 : (1 : ℤ) < (pellX d 1 : ℤ) := by
    rw [pellX_cast hd hns 1, pow_one]
    exact (isFundamental_pellFund hd hns).1
  omega

/-- The fundamental `y`-coordinate satisfies `Y_1 ≥ 1`. -/
theorem one_le_pellY_one : 1 ≤ pellY d 1 := by
  have h1 : (0 : ℤ) < (pellY d 1 : ℤ) := by
    rw [pellY_cast hd hns 1, pow_one]
    exact (isFundamental_pellFund hd hns).2.1
  omega

/-- Every `pellX d n` is positive. -/
theorem pellX_pos (n : ℕ) : 0 < pellX d n := by
  have h1 : (0 : ℤ) < (pellX d n : ℤ) := by
    rw [pellX_cast hd hns n]
    exact Pell.Solution₁.x_pow_pos (isFundamental_pellFund hd hns).x_pos n
  omega

/-- For `n ≥ 1`, `pellY d n` is positive. -/
theorem pellY_pos {n : ℕ} (hn : 1 ≤ n) : 0 < pellY d n := by
  have hf := isFundamental_pellFund hd hns
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  have h1 : (0 : ℤ) < (pellY d (k + 1) : ℤ) := by
    rw [pellY_cast hd hns (k + 1)]
    exact Pell.Solution₁.y_pow_succ_pos hf.x_pos hf.2.1 k
  exact_mod_cast h1

/-- For every `n`, `pellY d n < pellX d n`. -/
theorem pellY_lt_pellX (n : ℕ) : pellY d n < pellX d n := by
  have hsq := pellX_sq_eq hd hns n
  nlinarith

/-- The fundamental coordinates `X_1` and `Y_1` are coprime. -/
theorem pellX_coprime_pellY : Nat.Coprime (pellX d 1) (pellY d 1) := by
  refine Nat.coprime_of_dvd' fun p _ hpx hpy ↦ ?_
  have h1 : p ∣ pellX d 1 ^ 2 := dvd_pow hpx two_ne_zero
  have h2 : p ∣ d * pellY d 1 ^ 2 := dvd_mul_of_dvd_right (dvd_pow hpy two_ne_zero) d
  exact (Nat.dvd_add_left h2).mp (pellX_sq_eq hd hns 1 ▸ h1)

/-- For nonsquare `d ≥ 2`, `d < X_1 ^ 2`. -/
theorem d_lt_pellX_one_sq : d < pellX d 1 ^ 2 := by
  have hsq := pellX_sq_eq hd hns 1
  have hy2 : 1 ≤ pellY d 1 ^ 2 := by
    have := one_le_pellY_one hd hns; nlinarith
  nlinarith

/-- The fundamental unit satisfies `ε > 1`. -/
theorem pellEps_gt_one : 1 < pellEps d := by
  rw [pellEps]
  have hx : (2 : ℝ) ≤ (pellX d 1 : ℝ) := by exact_mod_cast two_le_pellX_one hd hns
  have hys : 0 ≤ (pellY d 1 : ℝ) * Real.sqrt (d : ℝ) := by positivity
  linarith

/-- The fundamental unit satisfies `ε ≥ 2 + √3`. -/
theorem pellEps_ge_two_add_sqrt_three : 2 + Real.sqrt 3 ≤ pellEps d := by
  rw [pellEps]
  have hx : (2 : ℝ) ≤ (pellX d 1 : ℝ) := by exact_mod_cast two_le_pellX_one hd hns
  have hsq : ((pellY d 1 : ℝ) * Real.sqrt (d : ℝ)) ^ 2 = (pellX d 1 : ℝ) ^ 2 - 1 := by
    rw [mul_pow, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ (d : ℝ))]
    have hR : (pellX d 1 : ℝ) ^ 2 - (d : ℝ) * (pellY d 1 : ℝ) ^ 2 = 1 := by
      exact_mod_cast pellX_sq_sub_mul_pellY_sq hd hns 1
    linarith
  have h3 : Real.sqrt 3 ≤ (pellY d 1 : ℝ) * Real.sqrt (d : ℝ) := by
    have hle : (3 : ℝ) ≤ ((pellY d 1 : ℝ) * Real.sqrt (d : ℝ)) ^ 2 := by nlinarith
    have hsqrt := Real.sqrt_le_sqrt hle
    rwa [Real.sqrt_sq (by positivity)] at hsqrt
  linarith

/-- The fundamental unit satisfies `ε < 2 * X_1`. -/
theorem pellEps_lt_two_mul_pellX_one : pellEps d < 2 * (pellX d 1 : ℝ) := by
  rw [pellEps]
  have hsq : ((pellY d 1 : ℝ) * Real.sqrt (d : ℝ)) ^ 2 < (pellX d 1 : ℝ) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ (d : ℝ))]
    have hR : (pellX d 1 : ℝ) ^ 2 - (d : ℝ) * (pellY d 1 : ℝ) ^ 2 = 1 := by
      exact_mod_cast pellX_sq_sub_mul_pellY_sq hd hns 1
    linarith
  have hlt : (pellY d 1 : ℝ) * Real.sqrt (d : ℝ) < (pellX d 1 : ℝ) := by
    have hx0 : (0 : ℝ) ≤ (pellX d 1 : ℝ) := by positivity
    nlinarith [sq_nonneg ((pellX d 1 : ℝ) - (pellY d 1 : ℝ) * Real.sqrt (d : ℝ))]
  linarith

/-- Powers of the fundamental unit satisfy `ε ^ n = X_n + Y_n √d`. -/
theorem pellEps_pow_eq (n : ℕ) :
    (pellEps d) ^ n = (pellX d n : ℝ) + (pellY d n : ℝ) * Real.sqrt (d : ℝ) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ih, pellEps]
    have hx : (pellX d (k + 1) : ℤ) =
        (pellX d k : ℤ) * (pellX d 1 : ℤ) + (d : ℤ) * ((pellY d k : ℤ) * (pellY d 1 : ℤ)) := by
      rw [pellX_cast hd hns (k + 1), pellX_cast hd hns k, pellX_cast hd hns 1,
        pellY_cast hd hns k, pellY_cast hd hns 1, pow_succ, pow_one, Pell.Solution₁.x_mul]
    have hy : (pellY d (k + 1) : ℤ) =
        (pellX d k : ℤ) * (pellY d 1 : ℤ) + (pellY d k : ℤ) * (pellX d 1 : ℤ) := by
      rw [pellY_cast hd hns (k + 1), pellX_cast hd hns k, pellX_cast hd hns 1,
        pellY_cast hd hns k, pellY_cast hd hns 1, pow_succ, pow_one, Pell.Solution₁.y_mul]
    have hxR : (pellX d (k + 1) : ℝ) =
        (pellX d k : ℝ) * (pellX d 1 : ℝ) + (d : ℝ) * ((pellY d k : ℝ) * (pellY d 1 : ℝ)) := by
      exact_mod_cast hx
    have hyR : (pellY d (k + 1) : ℝ) =
        (pellX d k : ℝ) * (pellY d 1 : ℝ) + (pellY d k : ℝ) * (pellX d 1 : ℝ) := by
      exact_mod_cast hy
    rw [hxR, hyR]
    have hdsq : Real.sqrt (d : ℝ) * Real.sqrt (d : ℝ) = (d : ℝ) :=
      Real.mul_self_sqrt (by positivity)
    linear_combination (pellY d k : ℝ) * (pellY d 1 : ℝ) * hdsq

/-- Powers of `ε⁻¹` satisfy `ε⁻¹ ^ n = X_n - Y_n √d`. -/
theorem pellEps_inv_pow_eq (n : ℕ) :
    (pellEps d)⁻¹ ^ n = (pellX d n : ℝ) - (pellY d n : ℝ) * Real.sqrt (d : ℝ) := by
  rw [inv_pow]
  symm
  apply eq_inv_of_mul_eq_one_left
  rw [pellEps_pow_eq hd hns n]
  have hR : (pellX d n : ℝ) ^ 2 - (d : ℝ) * (pellY d n : ℝ) ^ 2 = 1 := by
    exact_mod_cast pellX_sq_sub_mul_pellY_sq hd hns n
  have hdsq : (Real.sqrt (d : ℝ)) ^ 2 = (d : ℝ) := Real.sq_sqrt (by positivity)
  linear_combination hR - (pellY d n : ℝ) ^ 2 * hdsq

/-- Linear recurrence for the `x`-coordinates: `X_{n + 2} = 2 X_1 X_{n + 1} - X_n`. -/
theorem pellX_add_two_int (n : ℕ) :
    (pellX d (n + 2) : ℤ) = 2 * (pellX d 1 : ℤ) * pellX d (n + 1) - pellX d n := by
  have h1 : (pellX d (n + 2) : ℤ) =
      (pellX d (n + 1) : ℤ) * pellX d 1 + (d : ℤ) * ((pellY d (n + 1) : ℤ) * pellY d 1) := by
    rw [pellX_cast hd hns (n + 2), pellX_cast hd hns (n + 1), pellX_cast hd hns 1,
      pellY_cast hd hns (n + 1), pellY_cast hd hns 1, pow_succ, pow_one, Pell.Solution₁.x_mul]
  have h2 : (pellX d n : ℤ) =
      (pellX d (n + 1) : ℤ) * pellX d 1 - (d : ℤ) * ((pellY d (n + 1) : ℤ) * pellY d 1) := by
    have hmul : pellFund d ^ (n + 1) * (pellFund d)⁻¹ = pellFund d ^ n := by
      rw [pow_succ, mul_inv_cancel_right]
    rw [pellX_cast hd hns n, ← hmul, Pell.Solution₁.x_mul, Pell.Solution₁.x_inv,
      Pell.Solution₁.y_inv, pellX_cast hd hns (n + 1), pellX_cast hd hns 1,
      pellY_cast hd hns (n + 1), pellY_cast hd hns 1, pow_one]
    ring
  linarith

/-- Linear recurrence for the `y`-coordinates: `Y_{n + 2} = 2 X_1 Y_{n + 1} - Y_n`. -/
theorem pellY_add_two_int (n : ℕ) :
    (pellY d (n + 2) : ℤ) = 2 * (pellX d 1 : ℤ) * pellY d (n + 1) - pellY d n := by
  have h1 : (pellY d (n + 2) : ℤ) =
      (pellX d (n + 1) : ℤ) * pellY d 1 + (pellY d (n + 1) : ℤ) * pellX d 1 := by
    rw [pellY_cast hd hns (n + 2), pellX_cast hd hns (n + 1), pellX_cast hd hns 1,
      pellY_cast hd hns (n + 1), pellY_cast hd hns 1, pow_succ, pow_one, Pell.Solution₁.y_mul]
  have h2 : (pellY d n : ℤ) =
      -(pellX d (n + 1) : ℤ) * pellY d 1 + (pellY d (n + 1) : ℤ) * pellX d 1 := by
    have hmul : pellFund d ^ (n + 1) * (pellFund d)⁻¹ = pellFund d ^ n := by
      rw [pow_succ, mul_inv_cancel_right]
    rw [pellY_cast hd hns n, ← hmul, Pell.Solution₁.y_mul, Pell.Solution₁.x_inv,
      Pell.Solution₁.y_inv, pellX_cast hd hns (n + 1), pellX_cast hd hns 1,
      pellY_cast hd hns (n + 1), pellY_cast hd hns 1, pow_one]
    ring
  linarith

/-- The sequence `n ↦ pellY d n` is strictly increasing. -/
theorem pellY_strictMono : StrictMono (pellY d) := by
  have hf := isFundamental_pellFund hd hns
  intro m n hmn
  have hlt : (pellFund d ^ (m : ℤ)).y < (pellFund d ^ (n : ℤ)).y :=
    hf.y_strictMono (Int.ofNat_lt.mpr hmn)
  rw [zpow_natCast, zpow_natCast, ← pellY_cast hd hns m, ← pellY_cast hd hns n] at hlt
  exact Int.ofNat_lt.mp hlt

/-- The sequence `n ↦ pellX d n` is strictly increasing. -/
theorem pellX_strictMono : StrictMono (pellX d) := by
  intro m n hmn
  have hy := pellY_strictMono hd hns hmn
  have hysq : pellY d m ^ 2 < pellY d n ^ 2 := by nlinarith
  have hxm := pellX_sq_eq hd hns m
  have hxn := pellX_sq_eq hd hns n
  nlinarith

/-- Geometric growth bound for the `x`-coordinates: `3 * X_n ≤ X_{n + 1}` for all `n ≥ 1`. -/
theorem pellX_succ_ge_three_mul {n : ℕ} (hn : 1 ≤ n) :
    3 * pellX d n ≤ pellX d (n + 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  induction k with
  | zero =>
    have hrec := pellX_add_two_int hd hns 0
    simp only [pellX_zero, Nat.cast_one] at hrec
    have hx1 : (2 : ℤ) ≤ (pellX d 1 : ℤ) := by exact_mod_cast two_le_pellX_one hd hns
    exact_mod_cast (by nlinarith : 3 * (pellX d 1 : ℤ) ≤ (pellX d 2 : ℤ))
  | succ k ih =>
    have hrec := pellX_add_two_int hd hns (k + 1)
    have hx1 : (2 : ℤ) ≤ (pellX d 1 : ℤ) := by exact_mod_cast two_le_pellX_one hd hns
    have hih : 3 * (pellX d (k + 1) : ℤ) ≤ (pellX d (k + 2) : ℤ) := by
      exact_mod_cast ih (Nat.succ_pos k)
    exact_mod_cast (by nlinarith : 3 * (pellX d (k + 2) : ℤ) ≤ (pellX d (k + 3) : ℤ))

/-- Exponential upper bound `X_n < (2 * X_1) ^ n` for all `n ≥ 1`. -/
theorem pellX_lt_two_mul_pow {n : ℕ} (hn : 1 ≤ n) :
    pellX d n < (2 * pellX d 1) ^ n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  induction k with
  | zero =>
    have hx1 := two_le_pellX_one hd hns
    simpa using (by omega : pellX d 1 < 2 * pellX d 1)
  | succ k ih =>
    have hrec := pellX_add_two_int hd hns k
    have hxpos : (0 : ℤ) < (pellX d k : ℤ) := by exact_mod_cast pellX_pos hd hns k
    have hih : (pellX d (k + 1) : ℤ) < ((2 * pellX d 1) ^ (k + 1) : ℤ) := by
      exact_mod_cast ih (Nat.succ_pos k)
    have h2x : (0 : ℤ) < 2 * (pellX d 1 : ℤ) := by
      have := two_le_pellX_one hd hns
      omega
    have hstep : (pellX d (k + 2) : ℤ) < (2 * (pellX d 1 : ℤ)) ^ (k + 2) := by
      rw [pow_succ']
      nlinarith
    exact_mod_cast hstep

end BasicAPI

/-! ### Box enumeration and coordinate sums -/

/-- The largest index `N` with `X_N < K` when `d ≥ 2` is nonsquare and `X_1 < K`, and `0`
otherwise. -/
noncomputable def pellBoxCount (d K : ℕ) : ℕ := by
  classical
  exact if h : 2 ≤ d ∧ ¬ IsSquare d ∧ pellX d 1 < K then
    Nat.find (⟨K, (pellX_strictMono h.1 h.2.1).id_le (K + 1) |> le_trans (Nat.le_succ K)⟩ :
      ∃ n : ℕ, K ≤ pellX d (n + 1))
  else 0

section BoxSums

variable {d K : ℕ} (hd : 2 ≤ d) (hns : ¬ IsSquare d) (hK : pellX d 1 < K)
include hd hns hK

/-- For `X_1 < K`, the box count `N` satisfies `1 ≤ N`. -/
theorem one_le_pellBoxCount : 1 ≤ pellBoxCount d K := by
  classical
  have hcond : 2 ≤ d ∧ ¬ IsSquare d ∧ pellX d 1 < K := ⟨hd, hns, hK⟩
  rw [pellBoxCount, dite_eq_left_of_eq_true (eq_true hcond)]
  set P : ∃ n : ℕ, K ≤ pellX d (n + 1) :=
    ⟨K, (pellX_strictMono hd hns).id_le (K + 1) |> le_trans (Nat.le_succ K)⟩
  by_contra hlt
  push Not at hlt
  have hspec := Nat.find_spec P
  rw [Nat.lt_one_iff.mp hlt, zero_add] at hspec
  omega

/-- The `N`-th `x`-coordinate lies strictly below `K`. -/
theorem pellX_pellBoxCount_lt : pellX d (pellBoxCount d K) < K := by
  classical
  have hcond : 2 ≤ d ∧ ¬ IsSquare d ∧ pellX d 1 < K := ⟨hd, hns, hK⟩
  have h1 := one_le_pellBoxCount hd hns hK
  rw [pellBoxCount, dite_eq_left_of_eq_true (eq_true hcond)] at h1 ⊢
  set P : ∃ n : ℕ, K ≤ pellX d (n + 1) :=
    ⟨K, (pellX_strictMono hd hns).id_le (K + 1) |> le_trans (Nat.le_succ K)⟩
  have hmin := Nat.find_min P (Nat.sub_lt (by omega) Nat.one_pos)
  rw [Nat.sub_add_cancel h1] at hmin
  omega

/-- The `(N + 1)`-th `x`-coordinate satisfies `K ≤ X_{N + 1}`. -/
theorem le_pellX_pellBoxCount_succ : K ≤ pellX d (pellBoxCount d K + 1) := by
  classical
  have hcond : 2 ≤ d ∧ ¬ IsSquare d ∧ pellX d 1 < K := ⟨hd, hns, hK⟩
  rw [pellBoxCount, dite_eq_left_of_eq_true (eq_true hcond)]
  exact Nat.find_spec
    (⟨K, (pellX_strictMono hd hns).id_le (K + 1) |> le_trans (Nat.le_succ K)⟩ :
      ∃ n : ℕ, K ≤ pellX d (n + 1))

/-- Solutions `(x, y)` of `x ^ 2 - d * y ^ 2 = 1` inside `{0, ..., K - 1}^2` are precisely the
initial segment `(X_n, Y_n)` for `0 ≤ n ≤ pellBoxCount d K`. -/
theorem mem_pellBox_iff {x y : ℕ} (hx : x < K) :
    (x : ℤ) ^ 2 - (d : ℤ) * (y : ℤ) ^ 2 = 1 ↔
      ∃ n ≤ pellBoxCount d K, x = pellX d n ∧ y = pellY d n := by
  constructor
  · intro hxy
    have hxpos : (0 : ℤ) < (x : ℤ) := by
      have hxne : x ≠ 0 := by
        intro hx0
        rw [hx0, Nat.cast_zero] at hxy
        have hnonneg : (0 : ℤ) ≤ (d : ℤ) * (y : ℤ) ^ 2 := by positivity
        linarith
      exact Int.natCast_pos.mpr (Nat.pos_of_ne_zero hxne)
    let a : Pell.Solution₁ (d : ℤ) := Pell.Solution₁.mk (x : ℤ) (y : ℤ) hxy
    obtain ⟨n, hn⟩ := (isFundamental_pellFund hd hns).eq_pow_of_nonneg (a := a) hxpos
      (Int.natCast_nonneg y)
    have hxn : x = pellX d n := by
      apply Int.ofNat.inj
      change (x : ℤ) = (pellX d n : ℤ)
      rw [pellX_cast hd hns n, ← hn]
      rfl
    have hyn : y = pellY d n := by
      apply Int.ofNat.inj
      change (y : ℤ) = (pellY d n : ℤ)
      rw [pellY_cast hd hns n, ← hn]
      rfl
    have hle : n ≤ pellBoxCount d K := by
      by_contra hgt
      push Not at hgt
      have hge1 : pellBoxCount d K + 1 ≤ n := hgt
      have hmono := (pellX_strictMono hd hns).monotone hge1
      have hge := le_pellX_pellBoxCount_succ hd hns hK
      omega
    exact ⟨n, hle, hxn, hyn⟩
  · rintro ⟨n, -, rfl, rfl⟩
    exact pellX_sq_sub_mul_pellY_sq hd hns n

end BoxSums

/-- The sum `A = ∑_{n = 0}^N X_n` of `x`-coordinates of Pell solutions in `{0, ..., K - 1}^2`. -/
noncomputable def pellSumX (d K : ℕ) : ℕ :=
  ∑ n ∈ Finset.range (pellBoxCount d K + 1), pellX d n

/-- The sum `B = ∑_{n = 0}^N Y_n` of `y`-coordinates of Pell solutions in `{0, ..., K - 1}^2`. -/
noncomputable def pellSumY (d K : ℕ) : ℕ :=
  ∑ n ∈ Finset.range (pellBoxCount d K + 1), pellY d n

section BoxSumEquiv

variable {d K : ℕ} (hd : 2 ≤ d) (hns : ¬ IsSquare d) (hK : pellX d 1 < K)
include hd hns hK

private lemma pellBox_filter_eq_image :
    (Finset.range K ×ˢ Finset.range K).filter
        (fun p ↦ (p.1 : ℤ) ^ 2 - 1 - (d : ℤ) * (p.2 : ℤ) ^ 2 = 0) =
      (Finset.range (pellBoxCount d K + 1)).image (fun n ↦ (pellX d n, pellY d n)) := by
  ext ⟨x, y⟩
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_image]
  constructor
  · rintro ⟨⟨hx, hy⟩, hzero⟩
    obtain ⟨n, hle, rfl, rfl⟩ := (mem_pellBox_iff hd hns hK hx).mp (by linarith)
    exact ⟨n, Nat.lt_succ_of_le hle, rfl⟩
  · rintro ⟨n, hn, hpair⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpair
    have hx : pellX d n < K := lt_of_le_of_lt
      ((pellX_strictMono hd hns).monotone (Nat.lt_succ_iff.mp hn)) (pellX_pellBoxCount_lt hd hns hK)
    have hxy := pellX_sq_sub_mul_pellY_sq hd hns n
    exact ⟨⟨hx, lt_trans (pellY_lt_pellX hd hns n) hx⟩, by linarith⟩

/-- The coordinate sum `pellSumX d K` equals the sum of `p.1` over all Pell solutions in the box
`{0, ..., K - 1}^2`. -/
theorem pellSumX_eq_box_sum :
    pellSumX d K =
      ∑ p ∈ (Finset.range K ×ˢ Finset.range K).filter
        (fun p ↦ (p.1 : ℤ) ^ 2 - 1 - (d : ℤ) * (p.2 : ℤ) ^ 2 = 0), p.1 := by
  rw [pellBox_filter_eq_image hd hns hK, Finset.sum_image]
  · rfl
  · intro m _ n _ h
    exact (pellX_strictMono hd hns).injective (Prod.mk.inj h).1

/-- The coordinate sum `pellSumY d K` equals the sum of `p.2` over all Pell solutions in the box
`{0, ..., K - 1}^2`. -/
theorem pellSumY_eq_box_sum :
    pellSumY d K =
      ∑ p ∈ (Finset.range K ×ˢ Finset.range K).filter
        (fun p ↦ (p.1 : ℤ) ^ 2 - 1 - (d : ℤ) * (p.2 : ℤ) ^ 2 = 0), p.2 := by
  rw [pellBox_filter_eq_image hd hns hK, Finset.sum_image]
  · rfl
  · intro m _ n _ h
    exact (pellX_strictMono hd hns).injective (Prod.mk.inj h).1

/-- The packed coordinate sum `pellSumX d K + C * pellSumY d K` equals the sum of `p.1 + C * p.2`
over all Pell solutions in `{0, ..., K - 1}^2`. -/
theorem pellSumX_add_mul_pellSumY_eq_box_sum (C : ℕ) :
    pellSumX d K + C * pellSumY d K =
      ∑ p ∈ (Finset.range K ×ˢ Finset.range K).filter
        (fun p ↦ (p.1 : ℤ) ^ 2 - 1 - (d : ℤ) * (p.2 : ℤ) ^ 2 = 0), (p.1 + C * p.2) := by
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← pellSumX_eq_box_sum hd hns hK,
    ← pellSumY_eq_box_sum hd hns hK]

end BoxSumEquiv

/-! ### Reconstruction from coordinate sums -/

section Reconstruction

variable {d K : ℕ} (hd : 2 ≤ d) (hns : ¬ IsSquare d)
include hd hns

private lemma sum_pellEps_pow_eq :
    ∑ n ∈ Finset.range (pellBoxCount d K + 1), (pellEps d) ^ n =
      (pellSumX d K : ℝ) + (pellSumY d K : ℝ) * Real.sqrt (d : ℝ) := by
  simp_rw [pellEps_pow_eq hd hns]
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, pellSumX, pellSumY]
  push_cast
  rfl

private lemma sum_pellEps_inv_pow_eq :
    ∑ n ∈ Finset.range (pellBoxCount d K + 1), (pellEps d)⁻¹ ^ n =
      (pellSumX d K : ℝ) - (pellSumY d K : ℝ) * Real.sqrt (d : ℝ) := by
  simp_rw [pellEps_inv_pow_eq hd hns]
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul, pellSumX, pellSumY]
  push_cast
  rfl

variable (hK : pellX d 1 < K)
include hK

private lemma one_le_pellSumY : 1 ≤ pellSumY d K := by
  have hN := one_le_pellBoxCount hd hns hK
  have hmem : 1 ∈ Finset.range (pellBoxCount d K + 1) := Finset.mem_range.mpr (by omega)
  exact le_trans (one_le_pellY_one hd hns) (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hmem)

private lemma one_lt_S_conj :
    1 < (pellSumX d K : ℝ) - (pellSumY d K : ℝ) * Real.sqrt (d : ℝ) := by
  rw [← sum_pellEps_inv_pow_eq hd hns]
  have hN := one_le_pellBoxCount hd hns hK
  have heps : 0 < (pellEps d)⁻¹ := inv_pos.mpr (by linarith [pellEps_gt_one hd hns])
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : pellBoxCount d K ≠ 0)
  rw [hm, Finset.sum_range_succ', pow_zero]
  have hpos : 0 < ∑ k ∈ Finset.range (m + 1), (pellEps d)⁻¹ ^ (k + 1) :=
    Finset.sum_pos (fun k _ ↦ pow_pos heps (k + 1)) ⟨0, Finset.mem_range.mpr (Nat.succ_pos m)⟩
  linarith

private lemma reconstruction_aux_S_ratio :
    let S : ℝ := (pellSumX d K : ℝ) + (pellSumY d K : ℝ) * Real.sqrt (d : ℝ)
    let Sbar : ℝ := (pellSumX d K : ℝ) - (pellSumY d K : ℝ) * Real.sqrt (d : ℝ)
    S / Sbar = (pellEps d) ^ (pellBoxCount d K) ∧
      (S - 1) / (Sbar - 1) = (pellEps d) ^ (pellBoxCount d K + 1) := by
  intro S Sbar
  set N := pellBoxCount d K
  set ε := pellEps d
  have hε1 : 1 < ε := pellEps_gt_one hd hns
  have hεne : ε ≠ 0 := by linarith
  have hεsub : ε - 1 ≠ 0 := by linarith
  have hpow0 : ε ^ N ≠ 0 := pow_ne_zero N hεne
  have hpow1 : ε ^ (N + 1) ≠ 0 := pow_ne_zero (N + 1) hεne
  have hS : S = (ε ^ (N + 1) - 1) / (ε - 1) := by
    change (pellSumX d K : ℝ) + (pellSumY d K : ℝ) * Real.sqrt (d : ℝ) = _
    rw [← sum_pellEps_pow_eq hd hns]
    exact geom_sum_eq hε1.ne' (N + 1)
  have hSbar : Sbar = (ε ^ (N + 1) - 1) / (ε ^ N * (ε - 1)) := by
    change (pellSumX d K : ℝ) - (pellSumY d K : ℝ) * Real.sqrt (d : ℝ) = _
    rw [← sum_pellEps_inv_pow_eq hd hns]
    have hinv_ne : ε⁻¹ ≠ 1 := fun h ↦ by have := inv_eq_one.mp h; linarith
    have h1sub : 1 - ε ≠ 0 := by linarith
    rw [geom_sum_eq hinv_ne (N + 1), inv_pow]
    field_simp [hεne, hεsub, h1sub, hpow0, hpow1]
    ring
  have hnum_ne : ε ^ (N + 1) - 1 ≠ 0 := by
    have : 1 < ε ^ (N + 1) := one_lt_pow₀ hε1 (Nat.succ_ne_zero N)
    linarith
  have hN1 : 1 ≤ N := one_le_pellBoxCount hd hns hK
  have hnumN_ne : ε ^ N - 1 ≠ 0 := by
    have : 1 < ε ^ N := one_lt_pow₀ hε1 (by omega)
    linarith
  have hS_sub : S - 1 = ε * (ε ^ N - 1) / (ε - 1) := by
    rw [hS]; field_simp [hεsub]; ring
  have hSbar_sub : Sbar - 1 = (ε ^ N - 1) / (ε ^ N * (ε - 1)) := by
    rw [hSbar]; field_simp [hεsub, hpow0]; ring
  constructor
  · rw [hS, hSbar]; field_simp [hεsub, hpow0, hnum_ne]
  · rw [hS_sub, hSbar_sub]; field_simp [hεsub, hpow0, hnumN_ne]; ring

/-- The reconstruction parameter `c = A ^ 2 - A - d * B ^ 2` satisfies `c > B √d > 0` and
`c > 0`. -/
theorem reconstruction_c_gt :
    let A := pellSumX d K
    let B := pellSumY d K
    let c : ℤ := (A : ℤ) ^ 2 - A - d * B ^ 2
    (B : ℝ) * Real.sqrt (d : ℝ) < (c : ℝ) ∧ 0 < (B : ℝ) * Real.sqrt (d : ℝ) ∧ 0 < c := by
  intro A B c
  set S : ℝ := (A : ℝ) + (B : ℝ) * Real.sqrt (d : ℝ)
  set Sbar : ℝ := (A : ℝ) - (B : ℝ) * Real.sqrt (d : ℝ)
  have hBpos : (0 : ℝ) < (B : ℝ) := by
    exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one (one_le_pellSumY hd hns hK))
  have hdposR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hBsqrt : 0 < (B : ℝ) * Real.sqrt (d : ℝ) := mul_pos hBpos (Real.sqrt_pos.mpr hdposR)
  have hSbar_gt : 1 < Sbar := one_lt_S_conj hd hns hK
  have hdsq : (Real.sqrt (d : ℝ)) ^ 2 = (d : ℝ) := Real.sq_sqrt hdposR.le
  have hcR : (c : ℝ) = (A : ℝ) ^ 2 - (A : ℝ) - (d : ℝ) * (B : ℝ) ^ 2 := by
    simp only [c]; push_cast; ring
  have hdenom_eq : (Sbar - 1) * S = (c : ℝ) - (B : ℝ) * Real.sqrt (d : ℝ) := by
    change ((A : ℝ) - (B : ℝ) * Real.sqrt (d : ℝ) - 1) *
        ((A : ℝ) + (B : ℝ) * Real.sqrt (d : ℝ)) = _
    rw [hcR]
    linear_combination -(B : ℝ) ^ 2 * hdsq
  have hpos_denom : 0 < (Sbar - 1) * S := mul_pos (by linarith) (by linarith)
  have hcgt : (B : ℝ) * Real.sqrt (d : ℝ) < (c : ℝ) := by linarith
  have hcpos : 0 < c := by exact_mod_cast (lt_trans hBsqrt hcgt)
  exact ⟨hcgt, hBsqrt, hcpos⟩

/-- The natural-number subtractions in the reconstruction subroutine are exact:
`d * B ^ 2 < A ^ 2 - A` and `d * B ^ 2 < c.toNat ^ 2`. -/
theorem reconstruction_sub_exact :
    let A := pellSumX d K
    let B := pellSumY d K
    let c : ℤ := (A : ℤ) ^ 2 - A - d * B ^ 2
    d * B ^ 2 < A ^ 2 - A ∧ d * B ^ 2 < c.toNat ^ 2 := by
  intro A B c
  obtain ⟨hcgt, hBsqrt, hcpos⟩ := reconstruction_c_gt hd hns hK
  have hA1 : 1 ≤ A := by
    have h0 : pellX d 0 ≤ A :=
      Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_range.mpr (Nat.succ_pos _))
    simpa [pellX_zero] using h0
  have hAle : A ≤ A ^ 2 := by nlinarith
  have hsub1 : d * B ^ 2 < A ^ 2 - A := by
    have hZ : ((d * B ^ 2 : ℕ) : ℤ) < ((A ^ 2 - A : ℕ) : ℤ) := by
      rw [Nat.cast_sub hAle]
      push_cast
      have : 0 < (A : ℤ) ^ 2 - A - d * B ^ 2 := hcpos
      linarith
    exact Int.ofNat_lt.mp hZ
  have hsub2 : d * B ^ 2 < c.toNat ^ 2 := by
    have hsqR : ((B : ℝ) * Real.sqrt (d : ℝ)) ^ 2 < (c : ℝ) ^ 2 := by nlinarith
    rw [mul_pow, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ (d : ℝ))] at hsqR
    have hc_eq : (c.toNat : ℤ) = c := Int.toNat_of_nonneg hcpos.le
    have hcR : (c.toNat : ℝ) = (c : ℝ) := by exact_mod_cast hc_eq
    have hsqR' : ((d * B ^ 2 : ℕ) : ℝ) < ((c.toNat ^ 2 : ℕ) : ℝ) := by
      push_cast; rw [hcR]; linarith
    exact_mod_cast hsqR'
  exact ⟨hsub1, hsub2⟩

/-- The fundamental unit is recovered from the coordinate sums by
`ε = (c + B √d) / (c - B √d)` with `c = A ^ 2 - A - d * B ^ 2`. -/
theorem reconstruction_eps_eq :
    let A := pellSumX d K
    let B := pellSumY d K
    let c : ℤ := (A : ℤ) ^ 2 - A - d * B ^ 2
    pellEps d = ((c : ℝ) + (B : ℝ) * Real.sqrt (d : ℝ)) /
      ((c : ℝ) - (B : ℝ) * Real.sqrt (d : ℝ)) := by
  intro A B c
  set S : ℝ := (A : ℝ) + (B : ℝ) * Real.sqrt (d : ℝ)
  set Sbar : ℝ := (A : ℝ) - (B : ℝ) * Real.sqrt (d : ℝ)
  obtain ⟨h1, h2⟩ := reconstruction_aux_S_ratio hd hns hK
  have hSbar_gt : 1 < Sbar := one_lt_S_conj hd hns hK
  have hBpos : 0 < (B : ℝ) * Real.sqrt (d : ℝ) := (reconstruction_c_gt hd hns hK).2.1
  have hS0 : S ≠ 0 := by linarith
  have hSbar0 : Sbar ≠ 0 := by linarith
  have hSbar1 : Sbar - 1 ≠ 0 := by linarith
  have hpow0 : (pellEps d) ^ (pellBoxCount d K) ≠ 0 :=
    pow_ne_zero _ (by linarith [pellEps_gt_one hd hns])
  have hquot : pellEps d = ((S - 1) * Sbar) / ((Sbar - 1) * S) := by
    have hdiv : ((S - 1) / (Sbar - 1)) / (S / Sbar) = pellEps d := by
      rw [h1, h2, pow_succ]; field_simp [hpow0]
    rw [← hdiv]; field_simp [hS0, hSbar0, hSbar1]
  have hdsq : (Real.sqrt (d : ℝ)) ^ 2 = (d : ℝ) := Real.sq_sqrt (by positivity)
  have hcR : (c : ℝ) = (A : ℝ) ^ 2 - (A : ℝ) - (d : ℝ) * (B : ℝ) ^ 2 := by
    simp only [c]; push_cast; ring
  have hnum : (S - 1) * Sbar = (c : ℝ) + (B : ℝ) * Real.sqrt (d : ℝ) := by
    change ((A : ℝ) + (B : ℝ) * Real.sqrt (d : ℝ) - 1) *
        ((A : ℝ) - (B : ℝ) * Real.sqrt (d : ℝ)) = _
    rw [hcR]; linear_combination -(B : ℝ) ^ 2 * hdsq
  have hden : (Sbar - 1) * S = (c : ℝ) - (B : ℝ) * Real.sqrt (d : ℝ) := by
    change ((A : ℝ) - (B : ℝ) * Real.sqrt (d : ℝ) - 1) *
        ((A : ℝ) + (B : ℝ) * Real.sqrt (d : ℝ)) = _
    rw [hcR]; linear_combination -(B : ℝ) ^ 2 * hdsq
  rw [hquot, hnum, hden]

private lemma reconstruction_real_eqs :
    let A := pellSumX d K
    let B := pellSumY d K
    let c : ℤ := (A : ℤ) ^ 2 - A - d * B ^ 2
    (pellX d 1 : ℤ) * (c ^ 2 - (d : ℤ) * B ^ 2) = c ^ 2 + (d : ℤ) * B ^ 2 ∧
      (pellY d 1 : ℤ) * (c ^ 2 - (d : ℤ) * B ^ 2) = 2 * (B : ℤ) * c := by
  intro A B c
  have heps := reconstruction_eps_eq hd hns hK
  obtain ⟨hcgt, _, _⟩ := reconstruction_c_gt hd hns hK
  have hden_pos : 0 < (c : ℝ) - (B : ℝ) * Real.sqrt (d : ℝ) := by linarith
  have hdsq : (Real.sqrt (d : ℝ)) ^ 2 = (d : ℝ) := Real.sq_sqrt (by positivity)
  have hmul : pellEps d * ((c : ℝ) - (B : ℝ) * Real.sqrt (d : ℝ)) =
      (c : ℝ) + (B : ℝ) * Real.sqrt (d : ℝ) := by
    rw [heps, div_mul_cancel₀ _ hden_pos.ne']
  have hmul2 : pellEps d * (((c : ℝ) - (B : ℝ) * Real.sqrt (d : ℝ)) *
        ((c : ℝ) + (B : ℝ) * Real.sqrt (d : ℝ))) =
      ((c : ℝ) + (B : ℝ) * Real.sqrt (d : ℝ)) ^ 2 := by
    rw [← mul_assoc, hmul, sq]
  rw [pellEps] at hmul2
  set u : ℤ := (pellX d 1 : ℤ) * (c ^ 2 - (d : ℤ) * B ^ 2) - (c ^ 2 + (d : ℤ) * B ^ 2)
  set v : ℤ := (pellY d 1 : ℤ) * (c ^ 2 - (d : ℤ) * B ^ 2) - 2 * (B : ℤ) * c
  have huv : (u : ℝ) + (v : ℝ) * Real.sqrt (d : ℝ) = 0 := by
    have huR : (u : ℝ) = (pellX d 1 : ℝ) * ((c : ℝ) ^ 2 - (d : ℝ) * (B : ℝ) ^ 2) -
        ((c : ℝ) ^ 2 + (d : ℝ) * (B : ℝ) ^ 2) := by simp only [u]; push_cast; ring
    have hvR : (v : ℝ) = (pellY d 1 : ℝ) * ((c : ℝ) ^ 2 - (d : ℝ) * (B : ℝ) ^ 2) -
        2 * (B : ℝ) * (c : ℝ) := by simp only [v]; push_cast; ring
    rw [huR, hvR]
    linear_combination hmul2 +
      ((pellX d 1 : ℝ) + (pellY d 1 : ℝ) * Real.sqrt (d : ℝ) + 1) * (B : ℝ) ^ 2 * hdsq
  have hv0 : v = 0 := by
    by_contra hvne
    have hvRne : (v : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hvne
    have hrat : (((-u : ℚ) / (v : ℚ) : ℚ) : ℝ) = Real.sqrt (d : ℝ) := by
      push_cast; field_simp [hvRne]; linarith
    exact (irrational_sqrt_natCast_iff.mpr hns) ⟨(-u : ℚ) / (v : ℚ), hrat⟩
  have hu0 : u = 0 := by
    rw [hv0, Int.cast_zero, zero_mul, add_zero] at huv
    exact Int.cast_eq_zero.mp huv
  exact ⟨sub_eq_zero.mp hu0, sub_eq_zero.mp hv0⟩

/-- In the reconstruction formula, `c ^ 2 - d * B ^ 2` divides `c ^ 2 + d * B ^ 2`. -/
theorem reconstruction_dvd_x :
    let A := pellSumX d K
    let B := pellSumY d K
    let c : ℤ := (A : ℤ) ^ 2 - A - d * B ^ 2
    (c ^ 2 - (d : ℤ) * B ^ 2) ∣ (c ^ 2 + (d : ℤ) * B ^ 2) := by
  intro A B c
  refine ⟨(pellX d 1 : ℤ), ?_⟩
  have h := (reconstruction_real_eqs hd hns hK).1
  linarith

/-- In the reconstruction formula, `c ^ 2 - d * B ^ 2` divides `2 * B * c`. -/
theorem reconstruction_dvd_y :
    let A := pellSumX d K
    let B := pellSumY d K
    let c : ℤ := (A : ℤ) ^ 2 - A - d * B ^ 2
    (c ^ 2 - (d : ℤ) * B ^ 2) ∣ (2 * (B : ℤ) * c) := by
  intro A B c
  refine ⟨(pellY d 1 : ℤ), ?_⟩
  have h := (reconstruction_real_eqs hd hns hK).2
  linarith

/-- Exact natural-number division formula for the fundamental `x`-coordinate:
`X_1 = (c.toNat ^ 2 + d * B ^ 2) / (c.toNat ^ 2 - d * B ^ 2)`. -/
theorem reconstruction_x_eq :
    let A := pellSumX d K
    let B := pellSumY d K
    let c : ℤ := (A : ℤ) ^ 2 - A - d * B ^ 2
    pellX d 1 = (c.toNat ^ 2 + d * B ^ 2) / (c.toNat ^ 2 - d * B ^ 2) := by
  intro A B c
  have hsub : d * B ^ 2 < c.toNat ^ 2 := (reconstruction_sub_exact hd hns hK).2
  have hc_eq : (c.toNat : ℤ) = c := Int.toNat_of_nonneg (reconstruction_c_gt hd hns hK).2.2.le
  have hmulN : pellX d 1 * (c.toNat ^ 2 - d * B ^ 2) = c.toNat ^ 2 + d * B ^ 2 := by
    apply Int.ofNat.inj
    change ((pellX d 1 * (c.toNat ^ 2 - d * B ^ 2) : ℕ) : ℤ) = ((c.toNat ^ 2 + d * B ^ 2 : ℕ) : ℤ)
    rw [Nat.cast_mul, Nat.cast_sub hsub.le, Nat.cast_add]
    push_cast
    rw [hc_eq]
    exact (reconstruction_real_eqs hd hns hK).1
  rw [← hmulN, Nat.mul_div_cancel _ (Nat.sub_pos_of_lt hsub)]

/-- Exact natural-number division formula for the fundamental `y`-coordinate:
`Y_1 = (2 * B * c.toNat) / (c.toNat ^ 2 - d * B ^ 2)`. -/
theorem reconstruction_y_eq :
    let A := pellSumX d K
    let B := pellSumY d K
    let c : ℤ := (A : ℤ) ^ 2 - A - d * B ^ 2
    pellY d 1 = (2 * B * c.toNat) / (c.toNat ^ 2 - d * B ^ 2) := by
  intro A B c
  have hsub : d * B ^ 2 < c.toNat ^ 2 := (reconstruction_sub_exact hd hns hK).2
  have hc_eq : (c.toNat : ℤ) = c := Int.toNat_of_nonneg (reconstruction_c_gt hd hns hK).2.2.le
  have hmulN : pellY d 1 * (c.toNat ^ 2 - d * B ^ 2) = 2 * B * c.toNat := by
    apply Int.ofNat.inj
    change ((pellY d 1 * (c.toNat ^ 2 - d * B ^ 2) : ℕ) : ℤ) = ((2 * B * c.toNat : ℕ) : ℤ)
    rw [Nat.cast_mul, Nat.cast_sub hsub.le]
    push_cast
    rw [hc_eq]
    exact (reconstruction_real_eqs hd hns hK).2
  rw [← hmulN, Nat.mul_div_cancel _ (Nat.sub_pos_of_lt hsub)]

end Reconstruction

/-! ### Sum bounds -/

section SumBounds

variable {d K : ℕ} (hd : 2 ≤ d) (hns : ¬ IsSquare d)
include hd hns

private lemma two_mul_sum_pellX_pos_lt (N : ℕ) (hN : 1 ≤ N) :
    2 * ∑ n ∈ Finset.Ico 1 (N + 1), pellX d n < 3 * pellX d N := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : N ≠ 0)
  induction k with
  | zero =>
    change 2 * ∑ n ∈ Finset.Ico 1 2, pellX d n < 3 * pellX d 1
    simp only [Nat.Ico_succ_singleton, Finset.sum_singleton]
    have hx := pellX_pos hd hns 1
    omega
  | succ k ih =>
    have hsplit : Finset.Ico 1 (k + 2 + 1) = insert (k + 2) (Finset.Ico 1 (k + 1 + 1)) := by
      ext m; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    change 2 * ∑ n ∈ Finset.Ico 1 (k + 2 + 1), pellX d n < 3 * pellX d (k + 2)
    rw [hsplit, Finset.sum_insert (by simp)]
    have hih : 2 * ∑ n ∈ Finset.Ico 1 (k + 1 + 1), pellX d n < 3 * pellX d (k + 1) :=
      ih (Nat.succ_pos k)
    have h3 : 3 * pellX d (k + 1) ≤ pellX d (k + 2) :=
      pellX_succ_ge_three_mul hd hns (Nat.succ_pos k : 1 ≤ k + 1)
    omega

/-- The `y`-coordinate sum is strictly smaller than the `x`-coordinate sum: `B < A`. -/
theorem pellSumY_lt_pellSumX : pellSumY d K < pellSumX d K := by
  rw [pellSumY, pellSumX]
  refine Finset.sum_lt_sum (fun n _ ↦ (pellY_lt_pellX hd hns n).le) ?_
  exact ⟨0, Finset.mem_range.mpr (Nat.succ_pos _), pellY_lt_pellX hd hns 0⟩

variable (hK : pellX d 1 < K)
include hK

/-- The `x`-coordinate sum satisfies `A < (3 / 2) * K`. -/
theorem pellSumX_lt_three_halves : (pellSumX d K : ℝ) < 3 / 2 * (K : ℝ) := by
  have hN := one_le_pellBoxCount hd hns hK
  have hXN := pellX_pellBoxCount_lt hd hns hK
  have hsplit : Finset.range (pellBoxCount d K + 1) =
      insert 0 (Finset.Ico 1 (pellBoxCount d K + 1)) := by
    ext m; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
  have hsum : pellSumX d K = 1 + ∑ n ∈ Finset.Ico 1 (pellBoxCount d K + 1), pellX d n := by
    rw [pellSumX, hsplit, Finset.sum_insert (by simp), pellX_zero]
  have hbound := two_mul_sum_pellX_pos_lt hd hns (pellBoxCount d K) hN
  have hR : (2 : ℝ) * (pellSumX d K : ℝ) < 3 * (K : ℝ) := by
    exact_mod_cast (by omega : 2 * pellSumX d K < 3 * K)
  linarith

/-- The `x`-coordinate sum satisfies `A < 2 * K`. -/
theorem pellSumX_lt_two_mul : pellSumX d K < 2 * K := by
  have h := pellSumX_lt_three_halves hd hns hK
  have hKpos : (0 : ℝ) < (K : ℝ) := by
    have := two_le_pellX_one hd hns
    exact_mod_cast (by omega : 0 < K)
  exact_mod_cast (by linarith : (pellSumX d K : ℝ) < 2 * (K : ℝ))

/-- The `y`-coordinate sum satisfies `B < 2 * K`. -/
theorem pellSumY_lt_two_mul : pellSumY d K < 2 * K :=
  lt_trans (pellSumY_lt_pellSumX hd hns) (pellSumX_lt_two_mul hd hns hK)

end SumBounds

/-! ### Central-binomial ratios and coordinate recovery -/

/-- The central-binomial ratio `R_j = 4 ^ j / C(2j, j)`. -/
noncomputable def centralBinomRatio (j : ℕ) : ℝ :=
  (4 : ℝ) ^ j / (Nat.choose (2 * j) j : ℝ)

/-- Defining equation of `centralBinomRatio`. -/
theorem centralBinomRatio_def (j : ℕ) :
    centralBinomRatio j = (4 : ℝ) ^ j / (Nat.choose (2 * j) j : ℝ) := rfl

/-- The rational approximation `ω = R_{dK} / R_K` to `√d`. -/
noncomputable def coordOmega (d K : ℕ) : ℝ :=
  centralBinomRatio (d * K) / centralBinomRatio K

/-- Defining equation of `coordOmega`. -/
theorem coordOmega_def (d K : ℕ) :
    coordOmega d K = centralBinomRatio (d * K) / centralBinomRatio K := rfl

private lemma choose_two_mul_pos (j : ℕ) : (0 : ℝ) < (Nat.choose (2 * j) j : ℝ) := by
  exact_mod_cast Nat.choose_pos (by omega : j ≤ 2 * j)

/-- Positivity of `centralBinomRatio j`. -/
theorem centralBinomRatio_pos (j : ℕ) : 0 < centralBinomRatio j :=
  div_pos (pow_pos (by norm_num) j) (choose_two_mul_pos j)

private lemma choose_two_mul_succ_eq (j : ℕ) :
    (j + 1) * Nat.choose (2 * (j + 1)) (j + 1) = 2 * (2 * j + 1) * Nat.choose (2 * j) j := by
  have h1 := Nat.succ_mul_centralBinom_succ j
  simp only [Nat.centralBinom_eq_two_mul_choose] at h1
  linarith

/-- Recurrence relation `R_{j + 1} = (2 * (j + 1) / (2 * j + 1)) * R_j`. -/
theorem centralBinomRatio_succ (j : ℕ) :
    centralBinomRatio (j + 1) =
      (2 * ((j : ℝ) + 1) / (2 * (j : ℝ) + 1)) * centralBinomRatio j := by
  rw [centralBinomRatio, centralBinomRatio, pow_succ]
  have hcb : ((j : ℝ) + 1) * (Nat.choose (2 * (j + 1)) (j + 1) : ℝ) =
      2 * (2 * (j : ℝ) + 1) * (Nat.choose (2 * j) j : ℝ) := by
    exact_mod_cast choose_two_mul_succ_eq j
  have hc0 : (Nat.choose (2 * j) j : ℝ) ≠ 0 := (choose_two_mul_pos j).ne'
  have hc1 : (Nat.choose (2 * (j + 1)) (j + 1) : ℝ) ≠ 0 := (choose_two_mul_pos (j + 1)).ne'
  have h2j1 : (2 * (j : ℝ) + 1) ≠ 0 := by positivity
  field_simp [hc0, hc1, h2j1]
  nlinarith

private lemma sq_centralBinomRatio_div_succ_lt {j : ℕ} (hj : 1 ≤ j) :
    (centralBinomRatio (j + 1)) ^ 2 / ((j + 1 : ℕ) : ℝ) <
      (centralBinomRatio j) ^ 2 / (j : ℝ) := by
  rw [centralBinomRatio_succ, mul_pow, div_pow, Nat.cast_add, Nat.cast_one]
  have hR : 0 < centralBinomRatio j := centralBinomRatio_pos j
  have hjR : (0 : ℝ) < (j : ℝ) := by exact_mod_cast (by omega : 0 < j)
  have hj1 : (0 : ℝ) < (j : ℝ) + 1 := by positivity
  have h2j1 : (0 : ℝ) < 2 * (j : ℝ) + 1 := by positivity
  rw [div_lt_div_iff₀ hj1 hjR]
  have hdiv : (2 * ((j : ℝ) + 1)) ^ 2 / (2 * (j : ℝ) + 1) ^ 2 * (j : ℝ) < (j : ℝ) + 1 := by
    rw [div_mul_eq_mul_div, div_lt_iff₀ (pow_pos h2j1 2)]
    nlinarith
  nlinarith [sq_pos_of_pos hR]

/-- The sequence `j ↦ R_j ^ 2 / j` is strictly decreasing on `{j : ℕ | 1 ≤ j}`. -/
theorem sq_centralBinomRatio_div_strictAnti {m n : ℕ} (hm : 1 ≤ m) (hmn : m < n) :
    (centralBinomRatio n) ^ 2 / (n : ℝ) < (centralBinomRatio m) ^ 2 / (m : ℝ) := by
  induction hmn with
  | refl => exact sq_centralBinomRatio_div_succ_lt hm
  | @step k hmk ih =>
    exact lt_trans (sq_centralBinomRatio_div_succ_lt (le_trans hm (Nat.le_of_lt hmk))) ih

private lemma sq_centralBinomRatio_div_add_succ_le {j : ℕ} (hj : 1 ≤ j) :
    (centralBinomRatio j) ^ 2 / ((j : ℝ) + 2 / 7) ≤
      (centralBinomRatio (j + 1)) ^ 2 / (((j + 1 : ℕ) : ℝ) + 2 / 7) := by
  rw [centralBinomRatio_succ, mul_pow, div_pow]
  have hR : 0 < centralBinomRatio j := centralBinomRatio_pos j
  have hj1 : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
  have h2j1 : (0 : ℝ) < 2 * (j : ℝ) + 1 := by positivity
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  push_cast
  have hdiv : ((j : ℝ) + 1 + 2 / 7) ≤
      (2 * ((j : ℝ) + 1)) ^ 2 / (2 * (j : ℝ) + 1) ^ 2 * ((j : ℝ) + 2 / 7) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (pow_pos h2j1 2)]
    nlinarith
  nlinarith [sq_pos_of_pos hR]

private lemma sq_centralBinomRatio_div_add_succ_lt {j : ℕ} (hj : 2 ≤ j) :
    (centralBinomRatio j) ^ 2 / ((j : ℝ) + 2 / 7) <
      (centralBinomRatio (j + 1)) ^ 2 / (((j + 1 : ℕ) : ℝ) + 2 / 7) := by
  rw [centralBinomRatio_succ, mul_pow, div_pow]
  have hR : 0 < centralBinomRatio j := centralBinomRatio_pos j
  have hj2 : (2 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
  have h2j1 : (0 : ℝ) < 2 * (j : ℝ) + 1 := by positivity
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  push_cast
  have hdiv : ((j : ℝ) + 1 + 2 / 7) <
      (2 * ((j : ℝ) + 1)) ^ 2 / (2 * (j : ℝ) + 1) ^ 2 * ((j : ℝ) + 2 / 7) := by
    rw [div_mul_eq_mul_div, lt_div_iff₀ (pow_pos h2j1 2)]
    nlinarith
  nlinarith [sq_pos_of_pos hR]

/-- The sequence `j ↦ R_j ^ 2 / (j + 2 / 7)` is strictly increasing on `{j : ℕ | 2 ≤ j}`. -/
theorem sq_centralBinomRatio_div_add_strictMono {m n : ℕ} (hm : 2 ≤ m) (hmn : m < n) :
    (centralBinomRatio m) ^ 2 / ((m : ℝ) + 2 / 7) <
      (centralBinomRatio n) ^ 2 / ((n : ℝ) + 2 / 7) := by
  induction hmn with
  | refl => exact sq_centralBinomRatio_div_add_succ_lt hm
  | @step k hmk ih =>
    exact lt_trans ih (sq_centralBinomRatio_div_add_succ_lt (le_trans hm (Nat.le_of_lt hmk)))

/-- The sequence `j ↦ R_j ^ 2 / (j + 2 / 7)` is monotone on `{j : ℕ | 1 ≤ j}`. -/
theorem sq_centralBinomRatio_div_add_mono {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) :
    (centralBinomRatio m) ^ 2 / ((m : ℝ) + 2 / 7) ≤
      (centralBinomRatio n) ^ 2 / ((n : ℝ) + 2 / 7) := by
  induction hmn with
  | refl => exact le_rfl
  | @step k hmk ih => exact le_trans ih (sq_centralBinomRatio_div_add_succ_le (le_trans hm hmk))

/-- Bounds on `ω ^ 2`: `(7 * d * K + 2) / (7 * K + 2) < (coordOmega d K) ^ 2 < d` for `d ≥ 2` and
`K ≥ 2`. -/
theorem coordOmega_sq_bounds {d K : ℕ} (hd : 2 ≤ d) (hK : 2 ≤ K) :
    (7 * (d : ℝ) * K + 2) / (7 * (K : ℝ) + 2) < (coordOmega d K) ^ 2 ∧
      (coordOmega d K) ^ 2 < (d : ℝ) := by
  have hKlt : K < d * K := by nlinarith
  have hRKsq : 0 < (centralBinomRatio K) ^ 2 := sq_pos_of_pos (centralBinomRatio_pos K)
  have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
  have hdKpos : (0 : ℝ) < ((d * K : ℕ) : ℝ) := by exact_mod_cast (by nlinarith : 0 < d * K)
  rw [coordOmega, div_pow]
  constructor
  · have hmono := sq_centralBinomRatio_div_add_strictMono hK hKlt
    rw [div_lt_div_iff₀ (by positivity) (by positivity)] at hmono
    rw [div_lt_div_iff₀ (by positivity) hRKsq]
    push_cast at hmono
    linarith
  · have hanti := sq_centralBinomRatio_div_strictAnti (by omega : 1 ≤ K) hKlt
    rw [div_lt_div_iff₀ hdKpos hKpos] at hanti
    rw [div_lt_iff₀ hRKsq]
    push_cast at hanti
    nlinarith

section CoordinateRecovery

private lemma coordOmega_pos (d K : ℕ) : 0 < coordOmega d K :=
  div_pos (centralBinomRatio_pos (d * K)) (centralBinomRatio_pos K)

variable {d K : ℕ} (hd : 2 ≤ d) (hns : ¬ IsSquare d) (hK : pellX d 1 < K)
include hd hns hK

private lemma three_le_K : 3 ≤ K := by
  have := two_le_pellX_one hd hns
  omega

private lemma coordOmega_lt_sqrt : coordOmega d K < Real.sqrt (d : ℝ) := by
  have hK2 : 2 ≤ K := by have := three_le_K hd hns hK; omega
  have hsq : (coordOmega d K) ^ 2 < (d : ℝ) := (coordOmega_sq_bounds hd hK2).2
  have hsqrt := Real.sqrt_lt_sqrt (sq_nonneg _) hsq
  rwa [Real.sqrt_sq (coordOmega_pos d K).le] at hsqrt

private lemma half_sqrt_lt_coordOmega : Real.sqrt (d : ℝ) / 2 < coordOmega d K := by
  have hK3 := three_le_K hd hns hK
  have hlb := (coordOmega_sq_bounds hd (by omega : 2 ≤ K)).1
  have hK_R : (3 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK3
  have hd_R : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hsq : (Real.sqrt (d : ℝ) / 2) ^ 2 < (coordOmega d K) ^ 2 := by
    rw [div_pow, Real.sq_sqrt (by positivity), show (2 : ℝ) ^ 2 = 4 by norm_num]
    have hstep : (d : ℝ) / 4 < (7 * (d : ℝ) * (K : ℝ) + 2) / (7 * (K : ℝ) + 2) := by
      rw [div_lt_div_iff₀ (by norm_num) (by positivity)]
      nlinarith
    exact lt_trans hstep hlb
  have hsqrt := Real.sqrt_lt_sqrt (sq_nonneg _) hsq
  rwa [Real.sqrt_sq (by positivity), Real.sqrt_sq (coordOmega_pos d K).le] at hsqrt

private lemma tau_bounds :
    let τ : ℝ := (pellSumX d K : ℝ) - (pellSumY d K : ℝ) * Real.sqrt (d : ℝ) - 1
    0 < τ ∧ τ < 1 / (pellEps d - 1) := by
  intro τ
  have hpos : 0 < τ := by dsimp only [τ]; linarith [one_lt_S_conj hd hns hK]
  have hε1 : 1 < pellEps d := pellEps_gt_one hd hns
  have hε0 : 0 < pellEps d := by linarith
  have hinv_lt : (pellEps d)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hε1
  have hinv_pos : 0 < (pellEps d)⁻¹ := inv_pos.mpr hε0
  have hτ_eq : τ = (pellEps d)⁻¹ * ((1 - (pellEps d)⁻¹ ^ (pellBoxCount d K)) /
      (1 - (pellEps d)⁻¹)) := by
    dsimp only [τ]
    rw [← sum_pellEps_inv_pow_eq hd hns, Finset.sum_range_succ', pow_zero, add_sub_cancel_right]
    have hshift : ∑ k ∈ Finset.range (pellBoxCount d K), (pellEps d)⁻¹ ^ (k + 1) =
        (pellEps d)⁻¹ * ∑ k ∈ Finset.range (pellBoxCount d K), (pellEps d)⁻¹ ^ k := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ pow_succ' _ k
    rw [hshift, geom_sum_eq hinv_lt.ne]
    have hne1 : (pellEps d)⁻¹ - 1 ≠ 0 := by linarith
    have hne2 : 1 - (pellEps d)⁻¹ ≠ 0 := by linarith
    have hne3 : 1 - pellEps d ≠ 0 := by linarith
    field_simp [hne1, hne2, hne3, hε0.ne']
    ring
  have hlt : τ < 1 / (pellEps d - 1) := by
    rw [hτ_eq]
    have hpow_pos : 0 < (pellEps d)⁻¹ ^ (pellBoxCount d K) := pow_pos hinv_pos _
    have h1 : (pellEps d)⁻¹ * ((1 - (pellEps d)⁻¹ ^ (pellBoxCount d K)) / (1 - (pellEps d)⁻¹)) <
        (pellEps d)⁻¹ * (1 / (1 - (pellEps d)⁻¹)) :=
      mul_lt_mul_of_pos_left (div_lt_div_of_pos_right (by linarith) (by linarith)) hinv_pos
    have h2 : (pellEps d)⁻¹ * (1 / (1 - (pellEps d)⁻¹)) = 1 / (pellEps d - 1) := by
      field_simp [hε0.ne', show pellEps d - 1 ≠ 0 by linarith]
    rwa [h2] at h1
  exact ⟨hpos, hlt⟩

private lemma delta_mul_B_bounds :
    0 < (Real.sqrt (d : ℝ) - coordOmega d K) * (pellSumY d K : ℝ) ∧
      (Real.sqrt (d : ℝ) - coordOmega d K) * (pellSumY d K : ℝ) <
        2 * ((d : ℝ) - 1) / (7 * (d : ℝ)) := by
  have hK3 := three_le_K hd hns hK
  have hω_lt := coordOmega_lt_sqrt hd hns hK
  have hω_half := half_sqrt_lt_coordOmega hd hns hK
  have hBpos : (0 : ℝ) < (pellSumY d K : ℝ) := by
    exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one (one_le_pellSumY hd hns hK))
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hd2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hsqrt_pos : 0 < Real.sqrt (d : ℝ) := Real.sqrt_pos.mpr hd_pos
  have hω_pos := coordOmega_pos d K
  have hsum_pos : 0 < Real.sqrt (d : ℝ) + coordOmega d K := by linarith
  have hB_bound : (pellSumY d K : ℝ) < 3 * (K : ℝ) / (2 * Real.sqrt (d : ℝ)) := by
    have h1 := one_lt_S_conj hd hns hK
    have h2 := pellSumX_lt_three_halves hd hns hK
    rw [lt_div_iff₀ (by positivity)]
    linarith
  have hsq_diff : (d : ℝ) - (coordOmega d K) ^ 2 < 2 * ((d : ℝ) - 1) / (7 * (K : ℝ) + 2) := by
    have hlb := (coordOmega_sq_bounds hd (by omega : 2 ≤ K)).1
    have h7K : (0 : ℝ) < 7 * (K : ℝ) + 2 := by positivity
    have hident : (d : ℝ) - (7 * (d : ℝ) * (K : ℝ) + 2) / (7 * (K : ℝ) + 2) =
        2 * ((d : ℝ) - 1) / (7 * (K : ℝ) + 2) := by
      field_simp [h7K.ne']; ring
    linarith
  have hΔ_eq : Real.sqrt (d : ℝ) - coordOmega d K =
      ((d : ℝ) - (coordOmega d K) ^ 2) / (Real.sqrt (d : ℝ) + coordOmega d K) := by
    rw [eq_div_iff hsum_pos.ne']
    have hdsq : (Real.sqrt (d : ℝ)) ^ 2 = (d : ℝ) := Real.sq_sqrt hd_pos.le
    linear_combination hdsq
  refine ⟨mul_pos (by linarith) hBpos, ?_⟩
  rw [hΔ_eq]
  have hnum_pos : 0 < (d : ℝ) - (coordOmega d K) ^ 2 := by
    linarith [(coordOmega_sq_bounds hd (by omega : 2 ≤ K)).2]
  have hdiv1 : ((d : ℝ) - (coordOmega d K) ^ 2) / (Real.sqrt (d : ℝ) + coordOmega d K) <
      (2 * ((d : ℝ) - 1) / (7 * (K : ℝ) + 2)) / (3 / 2 * Real.sqrt (d : ℝ)) := by
    refine lt_trans (div_lt_div_of_pos_right hsq_diff hsum_pos)
      (div_lt_div_of_pos_left ?_ (by positivity) (by linarith))
    have h7K : (0 : ℝ) < 7 * (K : ℝ) + 2 := by positivity
    exact div_pos (by linarith) h7K
  have h1 := mul_lt_mul'' hdiv1 hB_bound (div_nonneg hnum_pos.le hsum_pos.le) hBpos.le
  have h2 : (2 * ((d : ℝ) - 1) / (7 * (K : ℝ) + 2)) / (3 / 2 * Real.sqrt (d : ℝ)) *
        (3 * (K : ℝ) / (2 * Real.sqrt (d : ℝ))) < 2 * ((d : ℝ) - 1) / (7 * (d : ℝ)) := by
    have h7K : (0 : ℝ) < 7 * (K : ℝ) + 2 := by positivity
    have hsimp : (2 * ((d : ℝ) - 1) / (7 * (K : ℝ) + 2)) / (3 / 2 * Real.sqrt (d : ℝ)) *
          (3 * (K : ℝ) / (2 * Real.sqrt (d : ℝ))) =
        2 * ((d : ℝ) - 1) * (K : ℝ) / ((7 * (K : ℝ) + 2) * (d : ℝ)) := by
      have hdsq : Real.sqrt (d : ℝ) * Real.sqrt (d : ℝ) = (d : ℝ) := Real.mul_self_sqrt hd_pos.le
      field_simp [h7K.ne', hsqrt_pos.ne', hd_pos.ne']
      nlinarith [hdsq]
    rw [hsimp, div_lt_div_iff₀ (mul_pos h7K hd_pos) (by positivity)]
    nlinarith
  exact lt_trans h1 h2

/-- The `x`-coordinate sum is recovered from the `y`-coordinate sum via
`A = ⌊ω * B⌋₊ + 2`. -/
theorem pellSumX_eq_floor_coordOmega_add_two :
    pellSumX d K = ⌊coordOmega d K * (pellSumY d K : ℝ)⌋₊ + 2 := by
  obtain ⟨hτ_pos, hτ_lt⟩ := tau_bounds hd hns hK
  obtain ⟨hΔ_pos, hΔ_lt⟩ := delta_mul_B_bounds hd hns hK
  have hε := pellEps_ge_two_add_sqrt_three hd hns
  have hτ_half : (pellSumX d K : ℝ) - (pellSumY d K : ℝ) * Real.sqrt (d : ℝ) - 1 < 1 / 2 := by
    have h3 : (1 : ℝ) < Real.sqrt 3 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
    have hdiv : 1 / (pellEps d - 1) < 1 / 2 := by
      rw [one_div_lt_one_div (by linarith) (by norm_num)]; linarith
    exact lt_trans hτ_lt hdiv
  have hΔ_half : (Real.sqrt (d : ℝ) - coordOmega d K) * (pellSumY d K : ℝ) < 1 / 2 := by
    have hd2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    have hfrac : 2 * ((d : ℝ) - 1) / (7 * (d : ℝ)) < 1 / 2 := by
      rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith
    exact lt_trans hΔ_lt hfrac
  have hA2 : 2 ≤ pellSumX d K := by
    have hN := one_le_pellBoxCount hd hns hK
    have hmem : 1 ∈ Finset.range (pellBoxCount d K + 1) := Finset.mem_range.mpr (by omega)
    exact le_trans (two_le_pellX_one hd hns) (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hmem)
  have hfloor : ⌊coordOmega d K * (pellSumY d K : ℝ)⌋₊ = pellSumX d K - 2 := by
    rw [Nat.floor_eq_iff (mul_nonneg (coordOmega_pos d K).le (Nat.cast_nonneg _)),
      Nat.cast_sub hA2, Nat.cast_ofNat]
    constructor <;> linarith
  omega

omit hd hns hK in
private lemma pellX_two_one_aux : pellX 2 1 = 3 ∧ pellY 2 1 = 2 := by
  have hns2 : ¬ IsSquare (2 : ℕ) := by
    rintro ⟨k, hk⟩; have : k ≤ 2 := by nlinarith
    interval_cases k <;> omega
  let a : Pell.Solution₁ (2 : ℤ) := Pell.Solution₁.mk 3 2 (by norm_num)
  have ha : Pell.IsFundamental a := by
    refine ⟨by norm_num [a], by norm_num [a], fun {b} hb ↦ ?_⟩
    by_contra hlt; push Not at hlt
    have hax : a.x = 3 := rfl
    have hbx2 : b.x = 2 := by omega
    have hprop := b.prop
    rw [hbx2] at hprop
    have : 2 * b.y ^ 2 = 3 := by linarith
    omega
  have heq : pellFund 2 = a := pellFund_eq_of_isFundamental (by norm_num) hns2 ha
  exact ⟨by simp [pellX, heq, a], by simp [pellY, heq, a]⟩

/-- The `y`-coordinate sum is recovered from the `x`-coordinate sum via
`B = ⌊A / ω⌋₊`. -/
theorem pellSumY_eq_floor_div_coordOmega :
    pellSumY d K = ⌊(pellSumX d K : ℝ) / coordOmega d K⌋₊ := by
  have hK3 := three_le_K hd hns hK
  have hω_pos := coordOmega_pos d K
  obtain ⟨hτ_pos, hτ_lt⟩ := tau_bounds hd hns hK
  obtain ⟨hΔ_pos, hΔ_lt⟩ := delta_mul_B_bounds hd hns hK
  have hlb := (coordOmega_sq_bounds hd (by omega : 2 ≤ K)).1
  have hK_R : (3 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK3
  have hd_R : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hωsq_23 : (21 * (d : ℝ) + 2) / 23 < (coordOmega d K) ^ 2 := by
    have hstep : (21 * (d : ℝ) + 2) / 23 ≤ (7 * (d : ℝ) * (K : ℝ) + 2) / (7 * (K : ℝ) + 2) := by
      rw [div_le_div_iff₀ (by norm_num) (by positivity)]; nlinarith
    exact lt_of_le_of_lt hstep hlb
  have hdiff_pos : 0 < (pellSumX d K : ℝ) - coordOmega d K * (pellSumY d K : ℝ) := by linarith
  have hdiff_lt : (pellSumX d K : ℝ) - coordOmega d K * (pellSumY d K : ℝ) < coordOmega d K := by
    rcases eq_or_lt_of_le hd with rfl | hd3
    · have h2 := pellX_two_one_aux
      have hε2 : pellEps 2 = 3 + 2 * Real.sqrt 2 := by rw [pellEps, h2.1, h2.2]; norm_num
      have hsqrt2 : (14 : ℝ) / 10 < Real.sqrt 2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
      have hτ_bound : (pellSumX 2 K : ℝ) - (pellSumY 2 K : ℝ) * Real.sqrt (2 : ℝ) - 1 < 3 / 14 := by
        have hdiv : 1 / (pellEps 2 - 1) < 3 / 14 := by
          rw [div_lt_div_iff₀ (by linarith) (by norm_num)]; linarith
        exact lt_trans hτ_lt hdiv
      have hΔ_bound : (Real.sqrt (2 : ℝ) - coordOmega 2 K) * (pellSumY 2 K : ℝ) < 1 / 7 := by
        have h2' := hΔ_lt; norm_num at h2'; linarith
      have hω_lb : (11 : ℝ) / 8 < coordOmega 2 K := by
        have hsq : ((11 : ℝ) / 8) ^ 2 < (coordOmega 2 K) ^ 2 := by
          have : (21 * (2 : ℝ) + 2) / 23 < (coordOmega 2 K) ^ 2 := by simpa using hωsq_23
          linarith
        have hsqrt := Real.sqrt_lt_sqrt (sq_nonneg _) hsq
        rwa [Real.sqrt_sq (by norm_num), Real.sqrt_sq hω_pos.le] at hsqrt
      linarith
    · have hd3R : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (by omega : 3 ≤ d)
      have hε := pellEps_ge_two_add_sqrt_three hd hns
      have hsqrt3 : (17 : ℝ) / 10 < Real.sqrt 3 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
      have hτ_bound : (pellSumX d K : ℝ) - (pellSumY d K : ℝ) * Real.sqrt (d : ℝ) - 1 < 3 / 8 := by
        have hdiv : 1 / (pellEps d - 1) < 3 / 8 := by
          rw [div_lt_div_iff₀ (by linarith) (by norm_num)]; linarith
        exact lt_trans hτ_lt hdiv
      have hΔ_bound : (Real.sqrt (d : ℝ) - coordOmega d K) * (pellSumY d K : ℝ) < 2 / 7 := by
        have hfrac : 2 * ((d : ℝ) - 1) / (7 * (d : ℝ)) < 2 / 7 := by
          rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith
        exact lt_trans hΔ_lt hfrac
      have hω_lb : (5 : ℝ) / 3 < coordOmega d K := by
        have hsq : ((5 : ℝ) / 3) ^ 2 < (coordOmega d K) ^ 2 := by linarith
        have hsqrt := Real.sqrt_lt_sqrt (sq_nonneg _) hsq
        rwa [Real.sqrt_sq (by norm_num), Real.sqrt_sq hω_pos.le] at hsqrt
      linarith
  symm
  rw [Nat.floor_eq_iff (div_nonneg (Nat.cast_nonneg _) hω_pos.le)]
  exact ⟨(le_div_iff₀ hω_pos).mpr (by linarith), (div_lt_iff₀ hω_pos).mpr (by linarith)⟩

/-- Exact integer-division form of coordinate recovery:
`B = (A * C(2dK, dK)) / (2 ^ (2dK - 2K) * C(2K, K))`. -/
theorem pellSumY_eq_nat_div :
    pellSumY d K =
      (pellSumX d K * Nat.choose (2 * (d * K)) (d * K)) /
        (2 ^ (2 * d * K - 2 * K) * Nat.choose (2 * K) K) := by
  have hfloor := pellSumY_eq_floor_div_coordOmega hd hns hK
  have hsub : 2 * K ≤ 2 * d * K := by nlinarith
  have hpow : (2 : ℝ) ^ (2 * d * K - 2 * K) = (4 : ℝ) ^ (d * K) / (4 : ℝ) ^ K := by
    have h4a : (4 : ℝ) ^ (d * K) = (2 : ℝ) ^ (2 * d * K) := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, ← pow_mul]; ring_nf
    have h4b : (4 : ℝ) ^ K = (2 : ℝ) ^ (2 * K) := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, ← pow_mul]
    rw [h4a, h4b, eq_div_iff (pow_ne_zero _ (by norm_num)), ← pow_add, Nat.sub_add_cancel hsub]
  have hdiv_eq : (pellSumX d K : ℝ) / coordOmega d K =
      ((pellSumX d K * Nat.choose (2 * (d * K)) (d * K) : ℕ) : ℝ) /
        ((2 ^ (2 * d * K - 2 * K) * Nat.choose (2 * K) K : ℕ) : ℝ) := by
    rw [coordOmega, centralBinomRatio, centralBinomRatio]
    push_cast
    rw [hpow]
    field_simp [(choose_two_mul_pos K).ne', (choose_two_mul_pos (d * K)).ne']
  rw [hfloor, hdiv_eq, Nat.floor_div_eq_div]

end CoordinateRecovery

/-! ### Central-binomial root-parameter bounds -/

/-- Bounds on the central-binomial ratio: `√(3j + 1) ≤ R_j ≤ 2 √j` for all `j ≥ 1`. -/
theorem centralBinomRatio_bounds {j : ℕ} (hj : 1 ≤ j) :
    Real.sqrt (3 * (j : ℝ) + 1) ≤ centralBinomRatio j ∧
      centralBinomRatio j ≤ 2 * Real.sqrt (j : ℝ) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
  have hsq : ∀ k : ℕ, 3 * ((k + 1 : ℕ) : ℝ) + 1 ≤ (centralBinomRatio (k + 1)) ^ 2 ∧
      (centralBinomRatio (k + 1)) ^ 2 ≤ 4 * ((k + 1 : ℕ) : ℝ) := by
    intro k
    induction k with
    | zero =>
      have hR1 : centralBinomRatio 1 = 2 := by rw [centralBinomRatio]; norm_num
      rw [hR1]; norm_num
    | succ m ih =>
      rw [centralBinomRatio_succ (m + 1), mul_pow, div_pow]
      set t : ℝ := ((m + 1 : ℕ) : ℝ)
      have ht : (1 : ℝ) ≤ t := by dsimp only [t]; exact_mod_cast (Nat.succ_pos m)
      have hden_pos : (0 : ℝ) < (2 * t + 1) ^ 2 := by positivity
      have hcast : ((m + 1 + 1 : ℕ) : ℝ) = t + 1 := by dsimp only [t]; push_cast; ring
      rw [hcast]
      constructor
      · have h1 := mul_le_mul_of_nonneg_left ih.1
          (by positivity : 0 ≤ (2 * (t + 1)) ^ 2 / (2 * t + 1) ^ 2)
        have h2 : 3 * (t + 1) + 1 ≤ (2 * (t + 1)) ^ 2 / (2 * t + 1) ^ 2 * (3 * t + 1) := by
          rw [div_mul_eq_mul_div, le_div_iff₀ hden_pos]; nlinarith
        exact le_trans h2 h1
      · have h1 := mul_le_mul_of_nonneg_left ih.2
          (by positivity : 0 ≤ (2 * (t + 1)) ^ 2 / (2 * t + 1) ^ 2)
        have h2 : (2 * (t + 1)) ^ 2 / (2 * t + 1) ^ 2 * (4 * t) ≤ 4 * (t + 1) := by
          rw [div_mul_eq_mul_div, div_le_iff₀ hden_pos]; nlinarith
        exact le_trans h1 h2
  have hRpos := centralBinomRatio_pos (k + 1)
  constructor
  · have h1 := Real.sqrt_le_sqrt (hsq k).1
    rwa [Real.sqrt_sq hRpos.le] at h1
  · have h2 := Real.sqrt_le_sqrt (hsq k).2
    rw [Real.sqrt_sq hRpos.le, Real.sqrt_mul (by norm_num)] at h2
    have h4 : Real.sqrt (4 : ℝ) = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rwa [h4] at h2

/-- Root-parameter bounds: `√d < ⌊4 ^ d / C(2d, d)⌋ ≤ 2 √d` for all `d ≥ 2`. -/
theorem rootParameter_bounds {d : ℕ} (hd : 2 ≤ d) :
    Real.sqrt (d : ℝ) < ((4 ^ d / Nat.choose (2 * d) d : ℕ) : ℝ) ∧
      ((4 ^ d / Nat.choose (2 * d) d : ℕ) : ℝ) ≤ 2 * Real.sqrt (d : ℝ) := by
  have hcb := centralBinomRatio_bounds (by omega : 1 ≤ d)
  have hfloor : 4 ^ d / Nat.choose (2 * d) d = ⌊centralBinomRatio d⌋₊ := by
    rw [centralBinomRatio]
    have h4 : (4 : ℝ) ^ d = ((4 ^ d : ℕ) : ℝ) := by push_cast; rfl
    rw [h4, Nat.floor_div_eq_div]
  rw [hfloor]
  constructor
  · have hlt : Real.sqrt (d : ℝ) + 1 < Real.sqrt (3 * (d : ℝ) + 1) := by
      have hd2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
      have h2sqrt : Real.sqrt (d : ℝ) < (d : ℝ) := by
        have h2 := Real.sqrt_lt_sqrt (by positivity) (by nlinarith : (d : ℝ) < (d : ℝ) ^ 2)
        rwa [Real.sqrt_sq (by positivity)] at h2
      have hdsq : (Real.sqrt (d : ℝ)) ^ 2 = (d : ℝ) := Real.sq_sqrt (by positivity)
      have hsqrt := Real.sqrt_lt_sqrt (sq_nonneg _)
        (by nlinarith : (Real.sqrt (d : ℝ) + 1) ^ 2 < 3 * (d : ℝ) + 1)
      rwa [Real.sqrt_sq (by positivity)] at hsqrt
    have hfl := Nat.lt_floor_add_one (centralBinomRatio d)
    linarith
  · exact le_trans (Nat.floor_le (centralBinomRatio_pos d).le) hcb.2

/-- The root parameter `⌊4 ^ d / C(2d, d)⌋` is at least `2` for all `d ≥ 2`. -/
theorem two_le_rootParameter {d : ℕ} (hd : 2 ≤ d) :
    2 ≤ 4 ^ d / Nat.choose (2 * d) d := by
  have hlb := (rootParameter_bounds hd).1
  have h1 : (1 : ℝ) < Real.sqrt (d : ℝ) := by
    rw [Real.lt_sqrt (by norm_num)]
    have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  have h3 : 1 < 4 ^ d / Nat.choose (2 * d) d := by exact_mod_cast (lt_trans h1 hlb)
  omega

/-! ### Concrete fundamental-solution benchmarks -/

/-- For `d = 2`, the fundamental `x`-coordinate is `X_1 = 3`. -/
theorem pellX_two_one : pellX 2 1 = 3 := pellX_two_one_aux.1

/-- For `d = 2`, the fundamental `y`-coordinate is `Y_1 = 2`. -/
theorem pellY_two_one : pellY 2 1 = 2 := pellX_two_one_aux.2

private lemma pellFund_three : pellFund 3 = Pell.Solution₁.mk 2 1 (by norm_num) := by
  have hns3 : ¬ IsSquare (3 : ℕ) := by
    rintro ⟨k, hk⟩; have : k ≤ 2 := by nlinarith
    interval_cases k <;> omega
  refine pellFund_eq_of_isFundamental (by norm_num) hns3 ⟨by norm_num, by norm_num, ?_⟩
  intro b hb
  change (2 : ℤ) ≤ b.x
  omega

/-- For `d = 3`, the fundamental `x`-coordinate is `X_1 = 2`. -/
theorem pellX_three_one : pellX 3 1 = 2 := by simp [pellX, pellFund_three]

/-- For `d = 3`, the fundamental `y`-coordinate is `Y_1 = 1`. -/
theorem pellY_three_one : pellY 3 1 = 1 := by simp [pellY, pellFund_three]

private lemma pellFund_seven : pellFund 7 = Pell.Solution₁.mk 8 3 (by norm_num) := by
  have hns7 : ¬ IsSquare (7 : ℕ) := by
    rintro ⟨k, hk⟩; have : k ≤ 3 := by nlinarith
    interval_cases k <;> omega
  refine pellFund_eq_of_isFundamental (by norm_num) hns7 ⟨by norm_num, by norm_num, ?_⟩
  intro b hb
  change (8 : ℤ) ≤ b.x
  by_contra hlt; push Not at hlt
  have hprop : b.x ^ 2 - 7 * b.y ^ 2 = 1 := by simpa using b.prop
  have hby_sq : 7 * b.y ^ 2 = b.x ^ 2 - 1 := by linarith
  have hbx_cases : b.x = 2 ∨ b.x = 3 ∨ b.x = 4 ∨ b.x = 5 ∨ b.x = 6 ∨ b.x = 7 := by omega
  rcases hbx_cases with h | h | h | h | h | h
  · rw [h] at hby_sq; omega
  · rw [h] at hby_sq; omega
  · rw [h] at hby_sq; omega
  · rw [h] at hby_sq; omega
  · rw [h] at hby_sq
    have hy2 : b.y ^ 2 = 5 := by linarith
    have hlt3 : b.y.natAbs ≤ 2 := by
      have : (b.y.natAbs : ℤ) ^ 2 = 5 := by rw [Int.natAbs_sq, hy2]
      by_contra hgt
      have h3 : (3 : ℤ) ≤ (b.y.natAbs : ℤ) := by omega
      nlinarith
    have hnat : b.y.natAbs ^ 2 = 5 := by
      have : ((b.y.natAbs : ℤ) ^ 2) = 5 := by rw [Int.natAbs_sq, hy2]
      exact_mod_cast this
    interval_cases h0 : b.y.natAbs <;> simp_all
  · rw [h] at hby_sq; omega

/-- For `d = 7`, the fundamental `x`-coordinate is `X_1 = 8`. -/
theorem pellX_seven_one : pellX 7 1 = 8 := by simp [pellX, pellFund_seven]

/-- For `d = 7`, the fundamental `y`-coordinate is `Y_1 = 3`. -/
theorem pellY_seven_one : pellY 7 1 = 3 := by simp [pellY, pellFund_seven]

end Papers.arxiv_2609_28649
