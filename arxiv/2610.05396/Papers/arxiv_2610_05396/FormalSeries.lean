/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Reginald Koo, Zhenheng Li, "Enumeration of
   Upper Triangular Symplectic Renner Monoids", arXiv:2610.05396,
   https://arxiv.org/abs/2610.05396. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.RingTheory.PowerSeries.WellKnown
public import Papers.arxiv_2610_05396.LaguerreSeries

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Formal Exponential Generating Series, Order-3 Recurrence, and Closed Rank Formulas

Formalization of the formal power series differential equations, order-3 recurrence, column
exponential generating series, and
closed-form rank sum for `recSCount`, `recBCount`, `recSTotal`, and
`recBTotal` from Section 4 of Reginald Koo and Zhenheng Li, *Enumeration of Upper Triangular
Symplectic Renner Monoids* (`arXiv:2610.05396`,
`Enumeration_of_Upper_Triangular_Symplectic_Monoids_-_Final.tex`).

## Main declarations

All declarations reside in `namespace Papers.arxiv_2610_05396`:

- **Weighted Laguerre series and formal ODEs**:
  `laguerreWeightEGF`, `laguerreWeightEGF_def`, `coeff_laguerreWeightEGF`,
  `constantCoeff_laguerreWeightEGF`, `derivative_laguerreWeightEGF`, `egf_recSTotal`,
  `ode_egf_recSTotal`.
- **Order-3 pure recursion**:
  `recBTotal_zero`, `recBTotal_one`, `recBTotal_two`, `recBTotal_pure_recursion`.
- **Column exponential generating series and closed formula**:
  `colTargetEGF`, `colTargetEGF_def`, `egf_recSCount_eq`, `recBCount_closed_formula_rat`,
  `recBCount_closed_formula_real`.

## Source correspondence

- Lines 1300–1318, 1349–1391: `laguerreWeightEGF`,
  `derivative_laguerreWeightEGF`, `egf_recSTotal`, `ode_egf_recSTotal`, `recBTotal_zero`,
  `recBTotal_one`, `recBTotal_two`, `recBTotal_pure_recursion`.
- Lines 1397–1481: `colTargetEGF`,
  `egf_recSCount_eq`, `recBCount_closed_formula_rat`, `recBCount_closed_formula_real`.

## Formalization Notes

None (proof-level editorial notes in Section 4 are recorded in `README.md#formalization-notes`).
-/

@[expose] public section

namespace Papers.arxiv_2610_05396

open PaperLib
open scoped Nat PowerSeries

/-! ### 1. Weighted Laguerre generating series and formal ODEs -/

/-- Weighted Laguerre generating series `∑_{k ≥ 0} 2^k L_k(-1 / 2) X^k ∈ ℚ⟦X⟧`. -/
noncomputable def laguerreWeightEGF : PowerSeries ℚ :=
  PowerSeries.mk fun k ↦ (2 : ℚ) ^ k * (Polynomial.laguerre k).eval (-1 / 2 : ℚ)

/-- Definitional unfolding of `laguerreWeightEGF`. -/
theorem laguerreWeightEGF_def :
    laguerreWeightEGF =
      PowerSeries.mk fun k ↦ (2 : ℚ) ^ k * (Polynomial.laguerre k).eval (-1 / 2 : ℚ) := rfl

/-- Coefficient of `X^k` in `laguerreWeightEGF`. -/
@[simp, grind =] theorem coeff_laguerreWeightEGF (k : ℕ) :
    PowerSeries.coeff k laguerreWeightEGF =
      (2 : ℚ) ^ k * (Polynomial.laguerre k).eval (-1 / 2 : ℚ) := PowerSeries.coeff_mk k _

/-- Constant term of `laguerreWeightEGF` is `1`. -/
@[simp, grind =] theorem constantCoeff_laguerreWeightEGF :
    PowerSeries.constantCoeff laguerreWeightEGF = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_laguerreWeightEGF]; simp

private lemma one_sub_two_X_sq :
    (1 - PowerSeries.C (2 : ℚ) * PowerSeries.X) ^ 2 =
      1 - PowerSeries.C (4 : ℚ) * PowerSeries.X + PowerSeries.C (4 : ℚ) * PowerSeries.X ^ 2 := by
  rw [map_ofNat PowerSeries.C 2, map_ofNat PowerSeries.C 4]; ring

private lemma four_mul_one_sub_X_sq :
    PowerSeries.C (4 : ℚ) * (1 - PowerSeries.X) ^ 2 =
      PowerSeries.C (4 : ℚ) - PowerSeries.C (8 : ℚ) * PowerSeries.X +
        PowerSeries.C (4 : ℚ) * PowerSeries.X ^ 2 := by
  rw [map_ofNat PowerSeries.C 4, map_ofNat PowerSeries.C 8]; ring

/-- Formal differential equation satisfied by `laguerreWeightEGF`:
`(1 - 2X)^2 * d⁄dX laguerreWeightEGF = (3 - 4X) * laguerreWeightEGF`. -/
theorem derivative_laguerreWeightEGF :
    (1 - PowerSeries.C (2 : ℚ) * PowerSeries.X) ^ 2 * d⁄dX laguerreWeightEGF =
      (PowerSeries.C 3 - PowerSeries.C 4 * PowerSeries.X) * laguerreWeightEGF := by
  rw [one_sub_two_X_sq]; ext n
  cases n with
  | zero =>
    rw [add_mul, sub_mul, one_mul, sub_mul, map_add, map_sub, map_sub,
      mul_assoc (PowerSeries.C 4) PowerSeries.X,
      show PowerSeries.C (4 : ℚ) * PowerSeries.X ^ 2 * d⁄dX laguerreWeightEGF =
        PowerSeries.C 4 * (PowerSeries.X * (PowerSeries.X * d⁄dX laguerreWeightEGF)) by ring,
      mul_assoc (PowerSeries.C 4) PowerSeries.X laguerreWeightEGF,
      PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul,
      PowerSeries.coeff_C_mul, PowerSeries.coeff_zero_X_mul, PowerSeries.coeff_zero_X_mul,
      PowerSeries.coeff_zero_X_mul, PowerSeries.coeff_derivative]
    simp only [zero_add, mul_one, mul_zero, sub_zero, add_zero, coeff_laguerreWeightEGF,
      pow_one, pow_zero, Polynomial.laguerre_one, Polynomial.laguerre_zero, Polynomial.eval_sub,
      Polynomial.eval_one, Polynomial.eval_X]
    norm_num
  | succ m =>
    have hrec := Polynomial.aeval_laguerre_mul_add_two (R := ℚ) m (-1 / 2 : ℚ)
    change ((m : ℚ) + 2) * (Polynomial.laguerre (m + 2)).eval (-1 / 2 : ℚ) =
      (2 * (m : ℚ) + 3 - (-1 / 2 : ℚ)) * (Polynomial.laguerre (m + 1)).eval (-1 / 2 : ℚ) -
        ((m : ℚ) + 1) * (Polynomial.laguerre m).eval (-1 / 2 : ℚ) at hrec
    have hc_rec :
        ((m : ℚ) + 2) * PowerSeries.coeff (m + 2) laguerreWeightEGF =
          (4 * (m : ℚ) + 7) * PowerSeries.coeff (m + 1) laguerreWeightEGF -
            4 * ((m : ℚ) + 1) * PowerSeries.coeff m laguerreWeightEGF := by
      simp only [coeff_laguerreWeightEGF]
      have h2m1 : (2 : ℚ) ^ (m + 2) = 2 * (2 : ℚ) ^ (m + 1) := pow_succ' 2 (m + 1)
      have h2m2 : (2 : ℚ) ^ (m + 2) = 4 * (2 : ℚ) ^ m := by rw [pow_add]; ring
      rw [show ((m : ℚ) + 2) * ((2 : ℚ) ^ (m + 2) * (Polynomial.laguerre (m + 2)).eval (-1 / 2)) =
        (2 : ℚ) ^ (m + 2) * (((m : ℚ) + 2) * (Polynomial.laguerre (m + 2)).eval (-1 / 2)) by ring,
        hrec, mul_sub, ← mul_assoc, ← mul_assoc, h2m1,
        show 2 * (2 : ℚ) ^ (m + 1) * (m + 1 : ℚ) = 4 * (2 : ℚ) ^ m * (m + 1 : ℚ) by
          rw [← h2m1, h2m2]]
      ring
    rw [add_mul, sub_mul, one_mul, sub_mul, map_add, map_sub, map_sub,
      mul_assoc (PowerSeries.C 4) PowerSeries.X, mul_assoc (PowerSeries.C 4) (PowerSeries.X ^ 2),
      mul_assoc (PowerSeries.C 4) PowerSeries.X, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul,
      PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul,
      PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative,
      PowerSeries.coeff_derivative]
    cases m with
    | zero =>
      simp only [Nat.not_le_of_gt (by omega : 1 < 2), ↓reduceIte, zero_add, Nat.cast_zero,
        Nat.cast_one] at hc_rec ⊢
      linarith
    | succ k =>
      simp only [show 2 ≤ k + 2 by omega, ↓reduceIte, PowerSeries.coeff_derivative] at hc_rec ⊢
      push_cast at hc_rec ⊢; linarith

/-- Product factorization of the exponential generating series of `recSTotal`:
`PowerSeries.egf (fun n ↦ (recSTotal n : ℚ)) = PowerSeries.exp ℚ * laguerreWeightEGF`. -/
theorem egf_recSTotal :
    PowerSeries.egf (fun n ↦ (recSTotal n : ℚ)) = PowerSeries.exp ℚ * laguerreWeightEGF := by
  have hlag_egf :
      laguerreWeightEGF =
        PowerSeries.egf (fun k ↦
          (k.factorial : ℚ) * (2 : ℚ) ^ k * (Polynomial.laguerre k).eval (-1 / 2 : ℚ)) := by
    ext k; rw [coeff_laguerreWeightEGF, PowerSeries.coeff_egf]
    have hkf : (k.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    change (2 : ℚ) ^ k * (Polynomial.laguerre k).eval (-1 / 2 : ℚ) = (1 / (k.factorial : ℚ)) * _
    field_simp
  rw [hlag_egf, ← PowerSeries.egf_const_one, PowerSeries.egf_mul]
  congr 1; funext n
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j ↦ (n.choose i : ℚ) * 1 *
      ((j.factorial : ℚ) * (2 : ℚ) ^ j * (Polynomial.laguerre j).eval (-1 / 2 : ℚ))),
    ← Finset.sum_range_reflect _ (n + 1), recSTotal_eq_laguerre_rat, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hch :
      (n.choose k : ℚ) * (k.factorial : ℚ) * ((n - k).factorial : ℚ) = (n.factorial : ℚ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hkn
  have hnkf : ((n - k).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - k))
  rw [show n + 1 - 1 - k = n - k by omega, Nat.sub_sub_self hkn, Nat.choose_symm hkn, ← hch]
  field_simp

/-- Formal first-order differential equation satisfied by `egf (fun n ↦ (recSTotal n : ℚ))`. -/
theorem ode_egf_recSTotal :
    (1 - PowerSeries.C (2 : ℚ) * PowerSeries.X) ^ 2 *
        d⁄dX (PowerSeries.egf (fun n ↦ (recSTotal n : ℚ))) =
      PowerSeries.C 4 * (1 - PowerSeries.X) ^ 2 * PowerSeries.egf (fun n ↦ (recSTotal n : ℚ)) := by
  rw [egf_recSTotal, Derivation.leibniz, PowerSeries.derivative_exp, smul_eq_mul, smul_eq_mul,
    mul_add, show (1 - PowerSeries.C (2 : ℚ) * PowerSeries.X) ^ 2 *
      (PowerSeries.exp ℚ * d⁄dX laguerreWeightEGF) =
      PowerSeries.exp ℚ *
        ((1 - PowerSeries.C (2 : ℚ) * PowerSeries.X) ^ 2 * d⁄dX laguerreWeightEGF) by ring,
    derivative_laguerreWeightEGF]
  have hpoly :
      (PowerSeries.C (3 : ℚ) - PowerSeries.C 4 * PowerSeries.X) +
          (1 - PowerSeries.C (2 : ℚ) * PowerSeries.X) ^ 2 =
        PowerSeries.C 4 * (1 - PowerSeries.X) ^ 2 := by
    rw [map_ofNat PowerSeries.C 3, map_ofNat PowerSeries.C 4, map_ofNat PowerSeries.C 2]; ring
  linear_combination PowerSeries.exp ℚ * laguerreWeightEGF * hpoly

private lemma ode_egf_recSTotal_expanded :
    (PowerSeries.egf (fun n ↦ (recSTotal (n + 1) : ℚ)) -
        PowerSeries.C 4 * (PowerSeries.X * PowerSeries.egf (fun n ↦ (recSTotal (n + 1) : ℚ)))) +
      PowerSeries.C 4 * (PowerSeries.X ^ 2 * PowerSeries.egf (fun n ↦ (recSTotal (n + 1) : ℚ))) =
    (PowerSeries.C 4 * PowerSeries.egf (fun n ↦ (recSTotal n : ℚ)) -
        PowerSeries.C 8 * (PowerSeries.X * PowerSeries.egf (fun n ↦ (recSTotal n : ℚ)))) +
      PowerSeries.C 4 * (PowerSeries.X ^ 2 * PowerSeries.egf (fun n ↦ (recSTotal n : ℚ))) := by
  have h := ode_egf_recSTotal
  rw [one_sub_two_X_sq, four_mul_one_sub_X_sq, PowerSeries.derivative_egf] at h
  simpa only [add_mul, sub_mul, one_mul, mul_assoc] using h

/-! ### 2. Order-3 pure recursion -/

/-- Base value `recBTotal 0 = 2`. -/
@[simp] theorem recBTotal_zero : recBTotal 0 = 2 := by simp [recBTotal_def]

/-- Small value `recBTotal 1 = 5`. -/
theorem recBTotal_one : recBTotal 1 = 5 := by
  have h0 := congrArg (PowerSeries.coeff 0) ode_egf_recSTotal_expanded
  simp only [map_add, map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_zero_X_mul,
    PowerSeries.coeff_X_pow_mul', show ¬(2 ≤ 0) by omega, ↓reduceIte, PowerSeries.coeff_egf,
    Nat.factorial_zero, Nat.cast_one, div_one, eq_ratCast, Rat.cast_id, one_mul, mul_zero,
    sub_zero, add_zero, recSTotal_zero] at h0
  have hs1 : recSTotal 1 = 4 := by exact_mod_cast show (recSTotal 1 : ℚ) = 4 by linarith
  rw [recBTotal_def, hs1]

/-- Small value `recBTotal 2 = 25`. -/
theorem recBTotal_two : recBTotal 2 = 25 := by
  have h1 := congrArg (PowerSeries.coeff 1) ode_egf_recSTotal_expanded
  have hs1 : recSTotal 1 = 4 := by have := recBTotal_one; rw [recBTotal_def] at this; omega
  simp only [map_add, map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul,
    PowerSeries.coeff_X_pow_mul', show ¬(2 ≤ 1) by omega, ↓reduceIte, PowerSeries.coeff_egf,
    Nat.factorial_zero, Nat.factorial_one, Nat.cast_one, div_one, eq_ratCast, Rat.cast_id,
    one_mul, mul_zero, add_zero, recSTotal_zero, hs1, Nat.cast_ofNat] at h1
  rw [show (1 + 1 : ℕ) = 2 from rfl] at h1
  have hs2 : recSTotal 2 = 24 := by exact_mod_cast show (recSTotal 2 : ℚ) = 24 by linarith
  rw [recBTotal_def, hs2]

/-- Order-3 pure recurrence for `recBTotal n` for all `n ≥ 3`:
`b_n = 4n b_{n-1} - 4n(n-1) b_{n-2} + 4(n-1)(n-2) b_{n-3} + 4n - 7`. -/
theorem recBTotal_pure_recursion {n : ℕ} (hn : 3 ≤ n) :
    (recBTotal n : ℤ) =
      4 * (n : ℤ) * recBTotal (n - 1) - 4 * (n : ℤ) * (n - 1) * recBTotal (n - 2) +
        4 * ((n : ℤ) - 1) * (n - 2) * recBTotal (n - 3) + 4 * (n : ℤ) - 7 := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 3 := ⟨n - 3, by omega⟩
  have hk := congrArg (PowerSeries.coeff (k + 2)) ode_egf_recSTotal_expanded
  simp only [map_add, map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul,
    PowerSeries.coeff_X_pow_mul', show 2 ≤ k + 2 by omega, ↓reduceIte, Nat.add_sub_cancel,
    PowerSeries.coeff_egf, eq_ratCast, Rat.cast_id] at hk
  have hk1f : ((k + 1).factorial : ℚ) = ((k : ℚ) + 1) * (k.factorial : ℚ) := by
    rw [Nat.factorial_succ]; push_cast; ring
  have hk2f : ((k + 2).factorial : ℚ) = ((k : ℚ) + 2) * ((k : ℚ) + 1) * (k.factorial : ℚ) := by
    rw [Nat.factorial_succ (k + 1)]; push_cast; rw [hk1f]; ring
  have hkf : (k.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hk1 : (k : ℚ) + 1 ≠ 0 := by positivity
  have hk2 : (k : ℚ) + 2 ≠ 0 := by positivity
  rw [hk2f, hk1f, show k + 2 + 1 = k + 3 by omega, show k + 1 + 1 = k + 2 by omega] at hk
  have hs_rat :
      (recSTotal (k + 3) : ℚ) =
        4 * ((k : ℚ) + 3) * (recSTotal (k + 2) : ℚ) -
          4 * ((k : ℚ) + 3) * ((k : ℚ) + 2) * (recSTotal (k + 1) : ℚ) +
          4 * ((k : ℚ) + 2) * ((k : ℚ) + 1) * (recSTotal k : ℚ) := by field_simp at hk; linarith
  have hs_int :
      (recSTotal (k + 3) : ℤ) =
        4 * ((k : ℤ) + 3) * (recSTotal (k + 2) : ℤ) -
          4 * ((k : ℤ) + 3) * ((k : ℤ) + 2) * (recSTotal (k + 1) : ℤ) +
          4 * ((k : ℤ) + 2) * ((k : ℤ) + 1) * (recSTotal k : ℤ) := by exact_mod_cast hs_rat
  simp only [Nat.add_sub_cancel, show k + 3 - 1 = k + 2 by omega,
    show k + 3 - 2 = k + 1 by omega, recBTotal_def, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
  linarith

/-! ### 3. Column exponential generating series and closed formula for `recBCount` -/

/-- Target exponential generating series for column `k` of `recSCount`:
`colTargetEGF k = (1 / k!) * X^k * exp ℚ * (1 - 2X)^(-(k + 1))`. -/
noncomputable def colTargetEGF (k : ℕ) : PowerSeries ℚ :=
  PowerSeries.C (1 / (k.factorial : ℚ)) * PowerSeries.X ^ k * PowerSeries.exp ℚ *
    PowerSeries.rescale (2 : ℚ) (PowerSeries.invOneSubPow ℚ (k + 1)).val

/-- Definitional unfolding of `colTargetEGF`. -/
theorem colTargetEGF_def (k : ℕ) :
    colTargetEGF k =
      PowerSeries.C (1 / (k.factorial : ℚ)) * PowerSeries.X ^ k * PowerSeries.exp ℚ *
        PowerSeries.rescale (2 : ℚ) (PowerSeries.invOneSubPow ℚ (k + 1)).val := rfl

private lemma constantCoeff_colTargetEGF (k : ℕ) :
    PowerSeries.constantCoeff (colTargetEGF k) = if k = 0 then 1 else 0 := by
  rw [colTargetEGF_def]
  cases k with
  | zero =>
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, pow_zero, mul_one, Nat.factorial_zero,
      Nat.cast_one, div_one, map_one, one_mul, PowerSeries.coeff_mul]
    simp [PowerSeries.invOneSubPow_val_succ_eq_mk_add_choose]
  | succ k => simp [map_mul, map_pow]

private lemma invOneSubPow_two_mul_step (k : ℕ) :
    PowerSeries.rescale (2 : ℚ) (PowerSeries.invOneSubPow ℚ (k + 2)).val =
      PowerSeries.rescale (2 : ℚ) (PowerSeries.invOneSubPow ℚ (k + 1)).val +
        PowerSeries.C (2 : ℚ) * PowerSeries.X *
          PowerSeries.rescale (2 : ℚ) (PowerSeries.invOneSubPow ℚ (k + 2)).val := by
  have hrel :
      (1 - PowerSeries.X) * (PowerSeries.invOneSubPow ℚ (k + 2)).val =
        (PowerSeries.invOneSubPow ℚ (k + 1)).val := by
    simpa [add_comm 1 (k + 1)] using
      PowerSeries.one_sub_pow_mul_invOneSubPow_val_add_eq_invOneSubPow_val ℚ (k + 1) 1
  have hres := congrArg (PowerSeries.rescale (2 : ℚ)) hrel
  rw [map_mul, map_sub, map_one, PowerSeries.rescale_X, sub_mul, one_mul] at hres
  exact sub_eq_iff_eq_add.mp hres

private lemma derivative_rescale_invOneSubPow (k : ℕ) :
    d⁄dX (PowerSeries.rescale (2 : ℚ) (PowerSeries.invOneSubPow ℚ (k + 1)).val) =
      PowerSeries.C (2 * ((k : ℚ) + 1)) *
        PowerSeries.rescale (2 : ℚ) (PowerSeries.invOneSubPow ℚ (k + 2)).val := by
  ext n
  rw [PowerSeries.coeff_derivative, PowerSeries.coeff_rescale,
    PowerSeries.invOneSubPow_val_succ_eq_mk_add_choose, PowerSeries.coeff_mk,
    PowerSeries.coeff_C_mul, PowerSeries.coeff_rescale,
    PowerSeries.invOneSubPow_val_succ_eq_mk_add_choose, PowerSeries.coeff_mk]
  have hch : ((k + 1 + n).choose (k + 1) : ℚ) * ((k : ℚ) + 1) =
      ((k + (n + 1)).choose k : ℚ) * ((n : ℚ) + 1) := by
    have h1 := (Nat.add_one_mul_choose_eq (k + n) k).symm
    have h2 := (Nat.add_one_mul_choose_eq (k + n) n).symm
    have hsym1 : (k + n).choose n = (k + n).choose k := by
      rw [← Nat.choose_symm (by omega : k ≤ k + n), show k + n - k = n by omega]
    have hsym2 : (k + n + 1).choose (n + 1) = (k + n + 1).choose k := by
      rw [← Nat.choose_symm (by omega : k ≤ k + n + 1), show k + n + 1 - k = n + 1 by omega]
    rw [hsym1, hsym2] at h2
    have h1' : (k + 1 + n).choose (k + 1) * (k + 1) = (k + n + 1) * (k + n).choose k := by
      simpa [add_comm, add_left_comm, add_assoc] using h1
    have h2' : (k + (n + 1)).choose k * (n + 1) = (k + n + 1) * (k + n).choose k := by
      simpa [add_comm, add_left_comm, add_assoc] using h2
    exact_mod_cast h1'.trans h2'.symm
  rw [pow_succ']
  linear_combination 2 * (2 : ℚ) ^ n * hch.symm

private lemma colTargetEGF_mul_step (k : ℕ) :
    PowerSeries.C (1 / (k.factorial : ℚ)) * PowerSeries.X ^ k * PowerSeries.exp ℚ *
        PowerSeries.rescale (2 : ℚ) (PowerSeries.invOneSubPow ℚ (k + 2)).val =
      colTargetEGF k + PowerSeries.C (2 * ((k : ℚ) + 1)) * colTargetEGF (k + 1) := by
  have hmul :
      PowerSeries.C (1 / (k.factorial : ℚ)) * PowerSeries.X ^ k * PowerSeries.exp ℚ *
          (PowerSeries.C (2 : ℚ) * PowerSeries.X *
            PowerSeries.rescale (2 : ℚ) (PowerSeries.invOneSubPow ℚ (k + 2)).val) =
        PowerSeries.C (2 * ((k : ℚ) + 1)) * colTargetEGF (k + 1) := by
    rw [colTargetEGF_def, Nat.factorial_succ]
    have hkf : (k.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    have hk1 : (k : ℚ) + 1 ≠ 0 := by positivity
    have hcoeff : PowerSeries.C (2 * ((k : ℚ) + 1)) *
        PowerSeries.C (1 / (((k + 1) * k.factorial : ℕ) : ℚ)) =
        PowerSeries.C (1 / (k.factorial : ℚ) * 2) := by
      rw [← map_mul PowerSeries.C]; congr 1; push_cast; field_simp
    calc
      PowerSeries.C (1 / (k.factorial : ℚ)) * PowerSeries.X ^ k * PowerSeries.exp ℚ *
          (PowerSeries.C (2 : ℚ) * PowerSeries.X *
            PowerSeries.rescale (2 : ℚ) (PowerSeries.invOneSubPow ℚ (k + 2)).val)
          = PowerSeries.C (1 / (k.factorial : ℚ) * 2) * PowerSeries.X ^ (k + 1) *
              PowerSeries.exp ℚ *
              PowerSeries.rescale (2 : ℚ) (PowerSeries.invOneSubPow ℚ (k + 2)).val := by
            rw [map_mul PowerSeries.C, pow_succ]; ring
      _ = PowerSeries.C (2 * ((k : ℚ) + 1)) *
            (PowerSeries.C (1 / (((k + 1) * k.factorial : ℕ) : ℚ)) * PowerSeries.X ^ (k + 1) *
              PowerSeries.exp ℚ *
              PowerSeries.rescale (2 : ℚ) (PowerSeries.invOneSubPow ℚ (k + 2)).val) := by
            rw [← hcoeff]; ring
  rw [show PowerSeries.rescale (2 : ℚ) (PowerSeries.invOneSubPow ℚ (k + 2)).val =
      PowerSeries.rescale (2 : ℚ) (PowerSeries.invOneSubPow ℚ (k + 1)).val +
        PowerSeries.C (2 : ℚ) * PowerSeries.X *
          PowerSeries.rescale (2 : ℚ) (PowerSeries.invOneSubPow ℚ (k + 2)).val
      from invOneSubPow_two_mul_step k, mul_add, ← colTargetEGF_def, hmul]

private lemma derivative_colTargetEGF_zero :
    d⁄dX (colTargetEGF 0) =
      PowerSeries.C 3 * colTargetEGF 0 + PowerSeries.C 4 * colTargetEGF 1 := by
  have h0 : colTargetEGF 0 =
      PowerSeries.exp ℚ * PowerSeries.rescale (2 : ℚ) (PowerSeries.invOneSubPow ℚ 1).val := by
    simp [colTargetEGF_def]
  rw [h0, Derivation.leibniz, PowerSeries.derivative_exp, derivative_rescale_invOneSubPow 0,
    smul_eq_mul, smul_eq_mul]
  have hstep := colTargetEGF_mul_step 0
  simp only [pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one, div_one, map_one, one_mul,
    Nat.cast_zero, zero_add] at hstep
  simp only [Nat.cast_zero, zero_add, mul_one]
  rw [mul_left_comm, hstep, mul_comm _ (PowerSeries.exp ℚ), ← h0,
    map_ofNat PowerSeries.C 2, map_ofNat PowerSeries.C 3, map_ofNat PowerSeries.C 4]
  ring

private lemma derivative_colTargetEGF_succ (m : ℕ) :
    d⁄dX (colTargetEGF (m + 1)) =
      colTargetEGF m + PowerSeries.C (4 * ((m : ℚ) + 1) + 3) * colTargetEGF (m + 1) +
        PowerSeries.C (4 * ((m : ℚ) + 2) ^ 2) * colTargetEGF (m + 2) := by
  set I := PowerSeries.rescale (2 : ℚ) (PowerSeries.invOneSubPow ℚ (m + 2)).val
  have hdef : colTargetEGF (m + 1) =
      (PowerSeries.C (1 / ((m + 1).factorial : ℚ)) * PowerSeries.X ^ (m + 1)) *
        (PowerSeries.exp ℚ * I) := by rw [colTargetEGF_def]; ring
  have hd1 : d⁄dX (PowerSeries.C (1 / ((m + 1).factorial : ℚ)) * PowerSeries.X ^ (m + 1)) =
      PowerSeries.C (1 / (m.factorial : ℚ)) * PowerSeries.X ^ m := by
    rw [Derivation.leibniz, PowerSeries.derivative_C, PowerSeries.derivative_pow,
      PowerSeries.derivative_X, smul_eq_mul, smul_eq_mul, mul_zero, add_zero, mul_one,
      Nat.add_sub_cancel, ← mul_assoc, ← map_natCast PowerSeries.C, ← map_mul PowerSeries.C]
    congr 2; rw [Nat.factorial_succ]
    have hmf : (m.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    have hm1 : (m : ℚ) + 1 ≠ 0 := by positivity
    push_cast; field_simp
  have hd2 : d⁄dX (PowerSeries.exp ℚ * I) =
      PowerSeries.exp ℚ * I +
        PowerSeries.C (2 * ((m : ℚ) + 2)) *
          (PowerSeries.exp ℚ *
            PowerSeries.rescale (2 : ℚ) (PowerSeries.invOneSubPow ℚ (m + 3)).val) := by
    rw [Derivation.leibniz, PowerSeries.derivative_exp,
      show I = PowerSeries.rescale (2 : ℚ) (PowerSeries.invOneSubPow ℚ ((m + 1) + 1)).val from rfl,
      derivative_rescale_invOneSubPow (m + 1), smul_eq_mul, smul_eq_mul, Nat.cast_add,
      Nat.cast_one]
    ring_nf
  rw [hdef, Derivation.leibniz, smul_eq_mul, smul_eq_mul, hd1, hd2, mul_add,
    mul_comm (PowerSeries.exp ℚ * I)]
  have ha :
      PowerSeries.C (1 / (m.factorial : ℚ)) * PowerSeries.X ^ m * (PowerSeries.exp ℚ * I) =
        colTargetEGF m + PowerSeries.C (2 * ((m : ℚ) + 1)) * colTargetEGF (m + 1) := by
    simpa [I, mul_assoc] using colTargetEGF_mul_step m
  have hb :
      PowerSeries.C (1 / ((m + 1).factorial : ℚ)) * PowerSeries.X ^ (m + 1) *
          (PowerSeries.C (2 * ((m : ℚ) + 2)) *
            (PowerSeries.exp ℚ *
              PowerSeries.rescale (2 : ℚ) (PowerSeries.invOneSubPow ℚ (m + 3)).val)) =
        PowerSeries.C (2 * ((m : ℚ) + 2)) * colTargetEGF (m + 1) +
          PowerSeries.C (4 * ((m : ℚ) + 2) ^ 2) * colTargetEGF (m + 2) := by
    rw [show PowerSeries.C (1 / ((m + 1).factorial : ℚ)) * PowerSeries.X ^ (m + 1) *
        (PowerSeries.C (2 * ((m : ℚ) + 2)) * (PowerSeries.exp ℚ *
          PowerSeries.rescale (2 : ℚ) (PowerSeries.invOneSubPow ℚ (m + 3)).val)) =
      PowerSeries.C (2 * ((m : ℚ) + 2)) *
        (PowerSeries.C (1 / ((m + 1).factorial : ℚ)) * PowerSeries.X ^ (m + 1) *
          PowerSeries.exp ℚ *
          PowerSeries.rescale (2 : ℚ) (PowerSeries.invOneSubPow ℚ (m + 3)).val) by ring,
      show m + 3 = (m + 1) + 2 from rfl, colTargetEGF_mul_step (m + 1), mul_add, ← mul_assoc,
      show PowerSeries.C (2 * ((m : ℚ) + 2)) * PowerSeries.C (2 * (((m + 1 : ℕ) : ℚ) + 1)) =
        PowerSeries.C (4 * ((m : ℚ) + 2) ^ 2) by
        rw [← map_mul PowerSeries.C]; congr 1; push_cast; ring]
  have hc :
      PowerSeries.C (1 / ((m + 1).factorial : ℚ)) * PowerSeries.X ^ (m + 1) *
          (PowerSeries.exp ℚ * I) =
        colTargetEGF (m + 1) := by rw [colTargetEGF_def]; simp only [I]; ring
  rw [ha, hb, hc]
  have hsum :
      PowerSeries.C (2 * ((m : ℚ) + 1)) * colTargetEGF (m + 1) + colTargetEGF (m + 1) +
          PowerSeries.C (2 * ((m : ℚ) + 2)) * colTargetEGF (m + 1) =
        PowerSeries.C (4 * ((m : ℚ) + 1) + 3) * colTargetEGF (m + 1) := by
    nth_rw 2 [← one_mul (colTargetEGF (m + 1))]
    rw [← map_one PowerSeries.C]
    simp only [← add_mul, ← map_add]
    congr 2; ring
  linear_combination hsum

/-- Exact identity between the exponential generating series of `recSCount · k` and
`colTargetEGF k` for every `k : ℕ`. -/
theorem egf_recSCount_eq (k : ℕ) :
    PowerSeries.egf (fun n ↦ (recSCount n k : ℚ)) = colTargetEGF k := by
  have hderiv0 :
      d⁄dX (PowerSeries.egf (fun n ↦ (recSCount n 0 : ℚ))) =
        PowerSeries.C 3 * PowerSeries.egf (fun n ↦ (recSCount n 0 : ℚ)) +
          PowerSeries.C 4 * PowerSeries.egf (fun n ↦ (recSCount n 1 : ℚ)) := by
    rw [PowerSeries.derivative_egf]; ext n
    rw [PowerSeries.coeff_egf, map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul,
      PowerSeries.coeff_egf, PowerSeries.coeff_egf, recSCount_succ_zero]
    push_cast; ring
  have hderiv_succ (m : ℕ) :
      d⁄dX (PowerSeries.egf (fun n ↦ (recSCount n (m + 1) : ℚ))) =
        PowerSeries.egf (fun n ↦ (recSCount n m : ℚ)) +
          PowerSeries.C (4 * ((m : ℚ) + 1) + 3) *
            PowerSeries.egf (fun n ↦ (recSCount n (m + 1) : ℚ)) +
          PowerSeries.C (4 * ((m : ℚ) + 2) ^ 2) *
            PowerSeries.egf (fun n ↦ (recSCount n (m + 2) : ℚ)) := by
    rw [PowerSeries.derivative_egf]; ext n
    rw [PowerSeries.coeff_egf, map_add, map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul,
      PowerSeries.coeff_egf, PowerSeries.coeff_egf, PowerSeries.coeff_egf, recSCount_succ_succ]
    push_cast; ring
  suffices hcoeff : ∀ n k : ℕ,
      PowerSeries.coeff n (PowerSeries.egf (fun m ↦ (recSCount m k : ℚ))) =
        PowerSeries.coeff n (colTargetEGF k) from
    PowerSeries.ext fun n ↦ hcoeff n k
  intro n
  induction n with
  | zero =>
    intro k
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply,
      PowerSeries.coeff_zero_eq_constantCoeff_apply,
      PowerSeries.constantCoeff_egf, constantCoeff_colTargetEGF]
    cases k <;> simp
  | succ n ih =>
    intro k
    apply mul_right_cancel₀ (by positivity : ((n : ℚ) + 1) ≠ 0)
    rw [← PowerSeries.coeff_derivative, ← PowerSeries.coeff_derivative]
    cases k with
    | zero =>
      rw [hderiv0, derivative_colTargetEGF_zero, (PowerSeries.coeff n).map_add,
        (PowerSeries.coeff n).map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul,
        PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul, ih 0, ih 1]
    | succ m =>
      rw [hderiv_succ m, derivative_colTargetEGF_succ m, (PowerSeries.coeff n).map_add,
        (PowerSeries.coeff n).map_add, (PowerSeries.coeff n).map_add,
        (PowerSeries.coeff n).map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul,
        PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul, ih m, ih (m + 1), ih (m + 2)]

/-- Explicit closed formula over `ℚ` for `recBCount n r` when `r ≤ n`:
`b_{n,r} = ∑_{k=0}^r (n! * 2^k / ((n - r)! * (r - k)!)) * (n - r + k).choose k`. -/
theorem recBCount_closed_formula_rat {n r : ℕ} (hr : r ≤ n) :
    (recBCount n r : ℚ) =
      ∑ k ∈ Finset.range (r + 1),
        (n.factorial : ℚ) * (2 : ℚ) ^ k / (((n - r).factorial : ℚ) * ((r - k).factorial : ℚ)) *
          ((n - r + k).choose k : ℚ) := by
  have hegf := congrArg (PowerSeries.coeff n) (egf_recSCount_eq (n - r))
  rw [PowerSeries.coeff_egf, colTargetEGF_def, ← recBCount_of_le hr] at hegf
  rw [show PowerSeries.C (1 / ((n - r).factorial : ℚ)) * PowerSeries.X ^ (n - r) *
        PowerSeries.exp ℚ *
        PowerSeries.rescale (2 : ℚ) (PowerSeries.invOneSubPow ℚ (n - r + 1)).val =
      PowerSeries.C (1 / ((n - r).factorial : ℚ)) *
        (PowerSeries.X ^ (n - r) *
          (PowerSeries.exp ℚ *
            PowerSeries.rescale (2 : ℚ) (PowerSeries.invOneSubPow ℚ (n - r + 1)).val)) by ring,
    PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul'] at hegf
  simp only [Nat.sub_le n r, ↓reduceIte, Nat.sub_sub_self hr, PowerSeries.coeff_mul,
    eq_ratCast, Rat.cast_id] at hegf
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j ↦
    PowerSeries.coeff i (PowerSeries.exp ℚ) *
      PowerSeries.coeff j
        (PowerSeries.rescale (2 : ℚ) (PowerSeries.invOneSubPow ℚ (n - r + 1)).val)),
    ← Finset.sum_range_reflect _ (r + 1)] at hegf
  have hsum :
      ∑ k ∈ Finset.range (r + 1),
          PowerSeries.coeff (r + 1 - 1 - k) (PowerSeries.exp ℚ) *
            PowerSeries.coeff (r - (r + 1 - 1 - k)) (PowerSeries.rescale (2 : ℚ)
              (PowerSeries.invOneSubPow ℚ (n - r + 1)).val) =
        ∑ k ∈ Finset.range (r + 1),
          PowerSeries.coeff (r - k) (PowerSeries.exp ℚ) *
            PowerSeries.coeff k (PowerSeries.rescale (2 : ℚ)
              (PowerSeries.invOneSubPow ℚ (n - r + 1)).val) := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkr : k ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [show r + 1 - 1 - k = r - k by omega, Nat.sub_sub_self hkr]
  rw [hsum] at hegf
  have hnf : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  calc
    (recBCount n r : ℚ)
        = (n.factorial : ℚ) * ((1 / (n.factorial : ℚ)) * (recBCount n r : ℚ)) := by field_simp
    _ = (n.factorial : ℚ) * (1 / ((n - r).factorial : ℚ) *
          ∑ k ∈ Finset.range (r + 1),
            PowerSeries.coeff (r - k) (PowerSeries.exp ℚ) *
              PowerSeries.coeff k
                (PowerSeries.rescale (2 : ℚ) (PowerSeries.invOneSubPow ℚ (n - r + 1)).val)) :=
          congrArg ((n.factorial : ℚ) * ·) hegf
    _ = ∑ k ∈ Finset.range (r + 1),
          (n.factorial : ℚ) * (2 : ℚ) ^ k / (((n - r).factorial : ℚ) * ((r - k).factorial : ℚ)) *
            ((n - r + k).choose k : ℚ) := by
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [PowerSeries.coeff_exp, PowerSeries.coeff_rescale,
            PowerSeries.invOneSubPow_val_succ_eq_mk_add_choose, PowerSeries.coeff_mk,
            show (n - r + k).choose (n - r) = (n - r + k).choose k by
              rw [← Nat.choose_symm (Nat.le_add_right (n - r) k), Nat.add_sub_cancel_left]]
          simp only [eq_ratCast, Rat.cast_id]
          have hnkf : ((n - r).factorial : ℚ) ≠ 0 :=
            Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - r))
          have hrkf : ((r - k).factorial : ℚ) ≠ 0 :=
            Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (r - k))
          field_simp

/-- Explicit closed formula over `ℝ` for `recBCount n r` when `r ≤ n`. -/
theorem recBCount_closed_formula_real {n r : ℕ} (hr : r ≤ n) :
    (recBCount n r : ℝ) =
      ∑ k ∈ Finset.range (r + 1),
        (n.factorial : ℝ) * (2 : ℝ) ^ k / (((n - r).factorial : ℝ) * ((r - k).factorial : ℝ)) *
          ((n - r + k).choose k : ℝ) := by
  have hq := congrArg (algebraMap ℚ ℝ) (recBCount_closed_formula_rat hr)
  simpa only [map_sum, map_mul, map_div₀, map_pow, map_natCast, map_ofNat,
    RingHom.map_rat_algebraMap] using hq

end Papers.arxiv_2610_05396
