module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Iván Area, "Bernstein-type bases on
   $q$-quadratic lattices and Askey--Wilson\slash $q$-Racah connection coefficients",
   arXiv:2608.04802, https://arxiv.org/abs/2608.04802. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2608_04802.LatticeOperators
public import PaperLib.Analysis.OrthogonalPolynomials.AskeyWilson.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Algebra.Polynomial.Degree.Domain
import Mathlib.Algebra.Polynomial.Degree.Support
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.ComputeDegree

/-!
# Polynomial $q$-Quadratic Leibniz Rules, Lattice Agreement, and Degree Formulas

This module continues the formalization of Section 2.2 of `arXiv:2608.04802v2`, proving the
polynomial-level Leibniz product rules,
agreement with the pointwise real $q$-quadratic lattice operators, and exact degree and
leading-coefficient formulas for `qQuadAvg` and `qQuadDivDiff` under standard Lean axioms.

## Main declarations

* `qQuadDivDiff_mul`, `qQuadAvg_mul`: polynomial Leibniz product rules.
* `latticeAvg_eval_eq_qQuadAvg`, `latticeDivDiff_eval_eq_qQuadDivDiff`: agreement between the
  pointwise lattice operators and `qQuadAvg` / `qQuadDivDiff` on $x(s) = x_0(q^s)$.
* `degree_qQuadAvg`, `natDegree_qQuadAvg`, `leadingCoeff_qQuadAvg`, `degree_qQuadDivDiff`,
  `natDegree_qQuadDivDiff`, `leadingCoeff_qQuadDivDiff`: exact degree and leading-coefficient
  formulas for `qQuadAvg (r : ℂ) P` and `qQuadDivDiff (r : ℂ) P` ($0 < r$, $r \ne 1$).

## Source correspondence

`Bernstein_qquadratic_v2.tex`:
* Section 2.2

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_04802

open Polynomial

section LatticeOperators

/-- Polynomial Leibniz product rule for `qQuadDivDiff`. -/
theorem qQuadDivDiff_mul {K : Type*} [Field K] [NeZero (2 : K)] [Infinite K]
    {r : K} (hr0 : r ≠ 0) (hr1 : r ^ 2 ≠ 1) (P Q : K[X]) :
    qQuadDivDiff r (P * Q) =
      qQuadAvg r P * qQuadDivDiff r Q + qQuadDivDiff r P * qQuadAvg r Q := by
  symm
  refine eq_qQuadDivDiff_of_eval_joukowsky hr0 hr1 fun z hz ↦ ?_
  simp only [eval_add, eval_mul, eval_qQuadAvg_joukowsky hr0 _ hz]
  have h2 : (2 : K) ≠ 0 := NeZero.ne (2 : K)
  have hDP := eval_qQuadDivDiff_joukowsky hr0 P hz
  have hDQ := eval_qQuadDivDiff_joukowsky hr0 Q hz
  calc
    ((P.eval (joukowsky (r * z)) + P.eval (joukowsky (z / r))) / 2 *
          (qQuadDivDiff r Q).eval (joukowsky z) +
        (qQuadDivDiff r P).eval (joukowsky z) *
          ((Q.eval (joukowsky (r * z)) + Q.eval (joukowsky (z / r))) / 2)) *
        (joukowsky (r * z) - joukowsky (z / r))
        = (P.eval (joukowsky (r * z)) + P.eval (joukowsky (z / r))) / 2 *
            ((qQuadDivDiff r Q).eval (joukowsky z) *
              (joukowsky (r * z) - joukowsky (z / r))) +
          ((qQuadDivDiff r P).eval (joukowsky z) *
              (joukowsky (r * z) - joukowsky (z / r))) *
            ((Q.eval (joukowsky (r * z)) + Q.eval (joukowsky (z / r))) / 2) := by ring
    _ = (P.eval (joukowsky (r * z)) + P.eval (joukowsky (z / r))) / 2 *
            (Q.eval (joukowsky (r * z)) - Q.eval (joukowsky (z / r))) +
          (P.eval (joukowsky (r * z)) - P.eval (joukowsky (z / r))) *
            ((Q.eval (joukowsky (r * z)) + Q.eval (joukowsky (z / r))) / 2) := by
          rw [hDP, hDQ]
    _ = P.eval (joukowsky (r * z)) * Q.eval (joukowsky (r * z)) -
          P.eval (joukowsky (z / r)) * Q.eval (joukowsky (z / r)) := by
      field_simp [h2]; ring

/-- Polynomial Leibniz product rule for `qQuadAvg`. -/
theorem qQuadAvg_mul {K : Type*} [Field K] [NeZero (2 : K)] [Infinite K]
    {r : K} (hr0 : r ≠ 0) (P Q : K[X]) :
    qQuadAvg r (P * Q) =
      qQuadAvg r P * qQuadAvg r Q +
        C ((r - r⁻¹) ^ 2 / 4) * (X ^ 2 - 1) * qQuadDivDiff r P * qQuadDivDiff r Q := by
  symm
  refine eq_qQuadAvg_of_eval_joukowsky hr0 fun z hz ↦ ?_
  have h2 : (2 : K) ≠ 0 := NeZero.ne (2 : K)
  have hdiff_sq : (joukowsky (r * z) - joukowsky (z / r)) ^ 2 =
      (r - r⁻¹) ^ 2 * (joukowsky z ^ 2 - 1) := by
    rw [joukowsky_mul_sub_joukowsky_div hr0 hz, joukowsky_def]
    field_simp [h2, hz]; ring
  have hDP := eval_qQuadDivDiff_joukowsky hr0 P hz
  have hDQ := eval_qQuadDivDiff_joukowsky hr0 Q hz
  simp only [eval_add, eval_mul, eval_C, eval_sub, eval_pow, eval_X, eval_one,
    eval_qQuadAvg_joukowsky hr0 _ hz]
  have h4 : (4 : K) ≠ 0 := by
    have : (4 : K) = 2 * 2 := by norm_num
    rw [this]; exact mul_ne_zero h2 h2
  apply mul_right_cancel₀ h4
  have hprod :
      ((r - r⁻¹) ^ 2 * (joukowsky z ^ 2 - 1)) *
          ((qQuadDivDiff r P).eval (joukowsky z) * (qQuadDivDiff r Q).eval (joukowsky z)) =
        (P.eval (joukowsky (r * z)) - P.eval (joukowsky (z / r))) *
          (Q.eval (joukowsky (r * z)) - Q.eval (joukowsky (z / r))) := by
    rw [← hdiff_sq, ← hDP, ← hDQ]; ring
  have hL :
      ((P.eval (joukowsky (r * z)) + P.eval (joukowsky (z / r))) / 2 *
            ((Q.eval (joukowsky (r * z)) + Q.eval (joukowsky (z / r))) / 2) +
          (r - r⁻¹) ^ 2 / 4 * (joukowsky z ^ 2 - 1) *
            (qQuadDivDiff r P).eval (joukowsky z) * (qQuadDivDiff r Q).eval (joukowsky z)) * 4 =
        (P.eval (joukowsky (r * z)) + P.eval (joukowsky (z / r))) *
            (Q.eval (joukowsky (r * z)) + Q.eval (joukowsky (z / r))) +
          ((r - r⁻¹) ^ 2 * (joukowsky z ^ 2 - 1)) *
            ((qQuadDivDiff r P).eval (joukowsky z) * (qQuadDivDiff r Q).eval (joukowsky z)) := by
    field_simp [h4, h2]; ring
  have hR :
      (P.eval (joukowsky (r * z)) + P.eval (joukowsky (z / r))) *
            (Q.eval (joukowsky (r * z)) + Q.eval (joukowsky (z / r))) +
          (P.eval (joukowsky (r * z)) - P.eval (joukowsky (z / r))) *
            (Q.eval (joukowsky (r * z)) - Q.eval (joukowsky (z / r))) =
        (P.eval (joukowsky (r * z)) * Q.eval (joukowsky (r * z)) +
          P.eval (joukowsky (z / r)) * Q.eval (joukowsky (z / r))) / 2 * 4 := by
    field_simp [h4, h2]; ring
  rw [hL, hprod, hR]

/-- Agreement between `qQuadAvg` and `latticeAvg` on the real $q$-quadratic lattice
$x(s) = x_0(q^s)$ ($0 < q$, $r = \sqrt{q}$). -/
theorem latticeAvg_eval_eq_qQuadAvg {q : ℝ} (hq : 0 < q) (P : ℝ[X]) (s : ℝ) :
    latticeAvg (fun t ↦ P.eval (joukowsky (q ^ t))) s =
      (qQuadAvg (Real.sqrt q) P).eval (joukowsky (q ^ s)) := by
  have hr : Real.sqrt q ≠ 0 := (Real.sqrt_pos.mpr hq).ne'
  have hz : q ^ s ≠ 0 := (Real.rpow_pos_of_pos hq s).ne'
  have hplus : q ^ (s + 1 / 2) = Real.sqrt q * q ^ s := by
    rw [Real.rpow_add hq, Real.sqrt_eq_rpow, mul_comm]
  have hminus : q ^ (s - 1 / 2) = q ^ s / Real.sqrt q := by
    rw [Real.rpow_sub hq, Real.sqrt_eq_rpow]
  rw [latticeAvg_def, eval_qQuadAvg_joukowsky hr P hz, hplus, hminus]

/-- Agreement between `qQuadDivDiff` and `latticeDivDiff` on the real $q$-quadratic lattice
$x(s) = x_0(q^s)$ ($0 < q$, $q \ne 1$, $s \ne 0$). -/
theorem latticeDivDiff_eval_eq_qQuadDivDiff {q : ℝ} (hq : 0 < q) (hq1 : q ≠ 1) (P : ℝ[X])
    {s : ℝ} (hs : s ≠ 0) :
    latticeDivDiff (fun t ↦ joukowsky (q ^ t)) (fun t ↦ P.eval (joukowsky (q ^ t))) s =
      (qQuadDivDiff (Real.sqrt q) P).eval (joukowsky (q ^ s)) := by
  have hr : Real.sqrt q ≠ 0 := (Real.sqrt_pos.mpr hq).ne'
  have hz : q ^ s ≠ 0 := (Real.rpow_pos_of_pos hq s).ne'
  have hr1 : Real.sqrt q ≠ 1 := by
    intro h
    apply hq1
    calc
      q = (Real.sqrt q) ^ 2 := (Real.sq_sqrt hq.le).symm
      _ = 1 ^ 2 := by rw [h]
      _ = 1 := one_pow 2
  have hz1 : q ^ s ≠ 1 := by
    intro h
    have hlog := congrArg Real.log h
    rw [Real.log_rpow hq, Real.log_one, mul_eq_zero] at hlog
    rcases hlog with hs0 | hqlog
    · exact hs hs0
    · rcases Real.log_eq_zero.mp hqlog with hq0 | hqe1 | hqm1
      · exact hq.ne' hq0
      · exact hq1 hqe1
      · linarith
  have hplus : q ^ (s + 1 / 2) = Real.sqrt q * q ^ s := by
    rw [Real.rpow_add hq, Real.sqrt_eq_rpow, mul_comm]
  have hminus : q ^ (s - 1 / 2) = q ^ s / Real.sqrt q := by
    rw [Real.rpow_sub hq, Real.sqrt_eq_rpow]
  have hstep : joukowsky (Real.sqrt q * q ^ s) - joukowsky (q ^ s / Real.sqrt q) ≠ 0 := by
    rw [joukowsky_mul_sub_joukowsky_div hr hz]
    have hrr : Real.sqrt q - (Real.sqrt q)⁻¹ ≠ 0 := by
      intro h
      have hsq : (Real.sqrt q) ^ 2 = 1 := by
        have := congrArg (· * Real.sqrt q) h
        rw [sub_mul, inv_mul_cancel₀ hr, zero_mul] at this
        linear_combination this
      have h1 : Real.sqrt q = 1 := by nlinarith [Real.sqrt_pos.mpr hq]
      exact hr1 h1
    have hzz : q ^ s - (q ^ s)⁻¹ ≠ 0 := by
      intro h
      have hsq : (q ^ s) ^ 2 = 1 := by
        have := congrArg (· * q ^ s) h
        rw [sub_mul, inv_mul_cancel₀ hz, zero_mul] at this
        linear_combination this
      have h1 : q ^ s = 1 := by nlinarith [Real.rpow_pos_of_pos hq s]
      exact hz1 h1
    exact div_ne_zero (mul_ne_zero hrr hzz) two_ne_zero
  rw [latticeDivDiff_def, hplus, hminus]
  apply mul_right_cancel₀ hstep
  rw [div_mul_cancel₀ _ hstep, eval_qQuadDivDiff_joukowsky hr P hz]

/-! #### Degrees and leading coefficients of `qQuadMonoAvg`, `qQuadMonoDivDiff`,
`qQuadAvg`, `qQuadDivDiff` -/

private lemma qQuadMonoPair_degree_lc {K : Type*} [Field K] [NeZero (2 : K)] {r : K}
    (hsum_ne : ∀ n : ℕ, r ^ n + r⁻¹ ^ n ≠ 0)
    (hdiff_ne : ∀ n : ℕ, r ^ (n + 1) - r⁻¹ ^ (n + 1) ≠ 0) :
    ∀ n : ℕ,
      (qQuadMonoAvg r n).degree = n ∧
      (qQuadMonoAvg r n).leadingCoeff = (r ^ n + r⁻¹ ^ n) / 2 ∧
      (n = 0 → qQuadMonoDivDiff r 0 = 0) ∧
      (0 < n →
        (qQuadMonoDivDiff r n).degree = (n - 1 : ℕ) ∧
        (qQuadMonoDivDiff r n).leadingCoeff = (r ^ n - r⁻¹ ^ n) / (r - r⁻¹))
  | 0 => by
    refine ⟨by simp [qQuadMonoAvg_zero], by simp [qQuadMonoAvg_zero],
      fun _ ↦ qQuadMonoDivDiff_zero r, fun h ↦ absurd h (Nat.not_lt_zero 0)⟩
  | n + 1 => by
    have ih := qQuadMonoPair_degree_lc hsum_ne hdiff_ne n
    rcases ih with ⟨hdegA, hlcA, _, hDpos⟩
    have h2 : (2 : K) ≠ 0 := NeZero.ne (2 : K)
    have h4 : (4 : K) ≠ 0 := by
      have : (4 : K) = 2 * 2 := by norm_num
      rw [this]; exact mul_ne_zero h2 h2
    have hr_sub_ne : r - r⁻¹ ≠ 0 := by simpa using hdiff_ne 0
    have hr0 : r ≠ 0 := by
      intro h
      rw [h, inv_zero, sub_zero] at hr_sub_ne
      exact hr_sub_ne rfl
    have hlin_deg_le : (C ((r + r⁻¹) / 2) * X : K[X]).degree ≤ 1 := by
      refine (degree_mul_le _ _).trans ?_
      have h1 : (C ((r + r⁻¹) / 2) : K[X]).degree ≤ 0 := degree_C_le
      have h2' : (X : K[X]).degree ≤ 1 := degree_X_le
      exact (add_le_add h1 h2').trans_eq (by simp)
    by_cases hn : n = 0
    · subst hn
      have hA1 : qQuadMonoAvg r 1 = C ((r + r⁻¹) / 2) * X := by
        rw [qQuadMonoAvg_succ, qQuadMonoAvg_zero, qQuadMonoDivDiff_zero, one_mul, mul_zero,
          add_zero]
      have hD1 : qQuadMonoDivDiff r 1 = 1 := by
        rw [qQuadMonoDivDiff_succ, qQuadMonoAvg_zero, qQuadMonoDivDiff_zero, zero_mul, add_zero]
      refine ⟨?_, ?_, fun h ↦ absurd h (Nat.succ_ne_zero 0), ?_⟩
      · rw [hA1]
        have hc1 : (r + r⁻¹) / 2 ≠ 0 := div_ne_zero (by simpa using hsum_ne 1) h2
        simpa using degree_C_mul_X hc1
      · rw [hA1, leadingCoeff_C_mul_X]; simp
      · intro _
        rw [hD1]
        exact ⟨by simp, by simp [hr_sub_ne]⟩
    · have hn_pos : 0 < n := Nat.pos_of_ne_zero hn
      rcases hDpos hn_pos with ⟨hdegD, hlcD⟩
      have hc2_ne : (r - r⁻¹) ^ 2 / 4 ≠ 0 := div_ne_zero (pow_ne_zero 2 hr_sub_ne) h4
      have hX2_deg : (C ((r - r⁻¹) ^ 2 / 4) * (X ^ 2 - 1) : K[X]).degree = 2 := by
        compute_degree!
      have hX2_lc : (C ((r - r⁻¹) ^ 2 / 4) * (X ^ 2 - 1) : K[X]).leadingCoeff =
          (r - r⁻¹) ^ 2 / 4 := by
        have hmon : (X ^ 2 - 1 : K[X]).Monic := by
          rw [Monic.def, leadingCoeff_sub_of_degree_lt (by compute_degree!)]; simp
        rw [leadingCoeff_C_mul_of_isUnit (IsUnit.mk0 _ hc2_ne), hmon, mul_one]
      have hlcD_ne : (qQuadMonoDivDiff r n).leadingCoeff ≠ 0 := by
        rw [hlcD, (Nat.succ_pred_eq_of_pos hn_pos).symm]
        exact div_ne_zero (hdiff_ne (n - 1)) hr_sub_ne
      have hT2_deg : (C ((r - r⁻¹) ^ 2 / 4) * (X ^ 2 - 1) * qQuadMonoDivDiff r n).degree =
          ((n + 1 : ℕ) : WithBot ℕ) := by
        rw [degree_mul' (by rw [hX2_lc]; exact mul_ne_zero hc2_ne hlcD_ne), hX2_deg, hdegD]
        norm_cast; omega
      have hT2_lc : (C ((r - r⁻¹) ^ 2 / 4) * (X ^ 2 - 1) * qQuadMonoDivDiff r n).leadingCoeff =
          (r - r⁻¹) ^ 2 / 4 * ((r ^ n - r⁻¹ ^ n) / (r - r⁻¹)) := by
        rw [leadingCoeff_mul' (by rw [hX2_lc]; exact mul_ne_zero hc2_ne hlcD_ne), hX2_lc, hlcD]
      have hT1_deg_le : (qQuadMonoAvg r n * (C ((r + r⁻¹) / 2) * X)).degree ≤
          ((n + 1 : ℕ) : WithBot ℕ) := by
        refine (degree_mul_le _ _).trans ?_
        calc
          (qQuadMonoAvg r n).degree + (C ((r + r⁻¹) / 2) * X).degree ≤ (n : WithBot ℕ) + 1 :=
            add_le_add hdegA.le hlin_deg_le
          _ = ((n + 1 : ℕ) : WithBot ℕ) := by norm_cast
      have hA_deg_le : (qQuadMonoAvg r (n + 1)).degree ≤ ((n + 1 : ℕ) : WithBot ℕ) := by
        rw [qQuadMonoAvg_succ]
        exact degree_add_le_of_degree_le hT1_deg_le hT2_deg.le
      have hT1_coeff :
          (qQuadMonoAvg r n * (C ((r + r⁻¹) / 2) * X)).coeff (n + 1) =
            (r ^ n + r⁻¹ ^ n) / 2 * ((r + r⁻¹) / 2) := by
        rw [coeff_mul_add_eq_of_natDegree_le (df := n) (dg := 1)
          (natDegree_le_of_degree_le hdegA.le) (natDegree_le_of_degree_le hlin_deg_le)]
        have hlc1 : (qQuadMonoAvg r n).coeff n = (r ^ n + r⁻¹ ^ n) / 2 := by
          have := hlcA
          rw [leadingCoeff, natDegree_eq_of_degree_eq_some hdegA] at this
          exact this
        simp [hlc1]
      have hT2_coeff :
          (C ((r - r⁻¹) ^ 2 / 4) * (X ^ 2 - 1) * qQuadMonoDivDiff r n).coeff (n + 1) =
            (r - r⁻¹) ^ 2 / 4 * ((r ^ n - r⁻¹ ^ n) / (r - r⁻¹)) := by
        have hnat : (C ((r - r⁻¹) ^ 2 / 4) * (X ^ 2 - 1) * qQuadMonoDivDiff r n).natDegree =
            n + 1 := natDegree_eq_of_degree_eq_some hT2_deg
        rw [← hnat]
        exact hT2_lc
      have hA_coeff_eq :
          (qQuadMonoAvg r (n + 1)).coeff (n + 1) = (r ^ (n + 1) + r⁻¹ ^ (n + 1)) / 2 := by
        rw [qQuadMonoAvg_succ, coeff_add, hT1_coeff, hT2_coeff]
        have h1 : (r - r⁻¹) ^ 2 / 4 * ((r ^ n - r⁻¹ ^ n) / (r - r⁻¹)) =
            (r - r⁻¹) * (r ^ n - r⁻¹ ^ n) / 4 := by
          rw [div_mul_div_comm, sq, mul_assoc (r - r⁻¹) (r - r⁻¹) _,
            mul_comm (r - r⁻¹) (r ^ n - r⁻¹ ^ n), ← mul_assoc (r - r⁻¹) _ (r - r⁻¹),
            mul_div_mul_right _ _ hr_sub_ne, mul_comm]
        have hmul4 :
            (r ^ n + r⁻¹ ^ n) / 2 * ((r + r⁻¹) / 2) + (r - r⁻¹) * (r ^ n - r⁻¹ ^ n) / 4 =
              ((r ^ n + r⁻¹ ^ n) * (r + r⁻¹) + (r - r⁻¹) * (r ^ n - r⁻¹ ^ n)) / 4 := by
          rw [div_mul_div_comm, show (2 : K) * 2 = 4 by norm_num, add_div]
        have hinv : (r ^ n + r⁻¹ ^ n) * (r + r⁻¹) + (r - r⁻¹) * (r ^ n - r⁻¹ ^ n) =
            2 * (r ^ n * r + r⁻¹ ^ n * r⁻¹) := by ring
        rw [h1, hmul4, hinv, show (2 * (r ^ n * r + r⁻¹ ^ n * r⁻¹)) / (4 : K) =
            (r ^ n * r + r⁻¹ ^ n * r⁻¹) / 2 by
          rw [show (4 : K) = 2 * 2 by norm_num, mul_div_mul_left _ _ h2]]
        simp only [pow_succ]
      have hA_coeff_ne : (qQuadMonoAvg r (n + 1)).coeff (n + 1) ≠ 0 := by
        rw [hA_coeff_eq]; exact div_ne_zero (hsum_ne (n + 1)) h2
      have hA_deg : (qQuadMonoAvg r (n + 1)).degree = ((n + 1 : ℕ) : WithBot ℕ) :=
        degree_eq_of_le_of_coeff_ne_zero hA_deg_le hA_coeff_ne
      have hA_lc :
          (qQuadMonoAvg r (n + 1)).leadingCoeff = (r ^ (n + 1) + r⁻¹ ^ (n + 1)) / 2 := by
        rw [leadingCoeff, natDegree_eq_of_degree_eq_some hA_deg, hA_coeff_eq]
      have hD_deg_le : (qQuadMonoDivDiff r (n + 1)).degree ≤ (n : WithBot ℕ) := by
        rw [qQuadMonoDivDiff_succ]
        refine degree_add_le_of_degree_le hdegA.le ((degree_mul_le _ _).trans ?_)
        calc
          (qQuadMonoDivDiff r n).degree + (C ((r + r⁻¹) / 2) * X).degree
              ≤ ((n - 1 : ℕ) : WithBot ℕ) + 1 := add_le_add hdegD.le hlin_deg_le
          _ = (n : WithBot ℕ) := by norm_cast; omega
      have hD_term2_coeff :
          (qQuadMonoDivDiff r n * (C ((r + r⁻¹) / 2) * X)).coeff n =
            ((r ^ n - r⁻¹ ^ n) / (r - r⁻¹)) * ((r + r⁻¹) / 2) := by
        have hn_eq : n = (n - 1) + 1 := by omega
        conv_lhs => arg 2; rw [hn_eq]
        rw [coeff_mul_add_eq_of_natDegree_le (df := n - 1) (dg := 1)
          (natDegree_le_of_degree_le hdegD.le) (natDegree_le_of_degree_le hlin_deg_le)]
        have hlcD' : (qQuadMonoDivDiff r n).coeff (n - 1) = (r ^ n - r⁻¹ ^ n) / (r - r⁻¹) := by
          have := hlcD
          rw [leadingCoeff, natDegree_eq_of_degree_eq_some hdegD] at this
          exact this
        simp [hlcD']
      have hD_coeff_eq :
          (qQuadMonoDivDiff r (n + 1)).coeff n = (r ^ (n + 1) - r⁻¹ ^ (n + 1)) / (r - r⁻¹) := by
        rw [qQuadMonoDivDiff_succ, coeff_add, hD_term2_coeff]
        have hA_coeff' : (qQuadMonoAvg r n).coeff n = (r ^ n + r⁻¹ ^ n) / 2 := by
          have := hlcA
          rw [leadingCoeff, natDegree_eq_of_degree_eq_some hdegA] at this
          exact this
        rw [hA_coeff']
        have hsum_frac :
            (r ^ n + r⁻¹ ^ n) / 2 + (r ^ n - r⁻¹ ^ n) / (r - r⁻¹) * ((r + r⁻¹) / 2) =
              ((r ^ n + r⁻¹ ^ n) * (r - r⁻¹) + (r ^ n - r⁻¹ ^ n) * (r + r⁻¹)) /
                (2 * (r - r⁻¹)) := by
          calc
            (r ^ n + r⁻¹ ^ n) / 2 + (r ^ n - r⁻¹ ^ n) / (r - r⁻¹) * ((r + r⁻¹) / 2)
                = ((r ^ n + r⁻¹ ^ n) * (r - r⁻¹)) / (2 * (r - r⁻¹)) +
                    ((r ^ n - r⁻¹ ^ n) * (r + r⁻¹)) / (2 * (r - r⁻¹)) := by
                  rw [mul_div_mul_right _ _ hr_sub_ne, div_mul_div_comm, mul_comm (r - r⁻¹) 2]
            _ = _ := (add_div _ _ _).symm
        have hnum : (r ^ n + r⁻¹ ^ n) * (r - r⁻¹) + (r ^ n - r⁻¹ ^ n) * (r + r⁻¹) =
            2 * (r ^ n * r - r⁻¹ ^ n * r⁻¹) := by ring
        rw [hsum_frac, hnum, mul_div_mul_left _ _ h2]
        simp only [pow_succ]
      have hD_coeff_ne : (qQuadMonoDivDiff r (n + 1)).coeff n ≠ 0 := by
        rw [hD_coeff_eq]; exact div_ne_zero (hdiff_ne n) hr_sub_ne
      have hD_deg : (qQuadMonoDivDiff r (n + 1)).degree = (n : WithBot ℕ) :=
        degree_eq_of_le_of_coeff_ne_zero hD_deg_le hD_coeff_ne
      have hD_lc :
          (qQuadMonoDivDiff r (n + 1)).leadingCoeff =
            (r ^ (n + 1) - r⁻¹ ^ (n + 1)) / (r - r⁻¹) := by
        rw [leadingCoeff, natDegree_eq_of_degree_eq_some hD_deg, hD_coeff_eq]
      exact ⟨hA_deg, hA_lc, fun h ↦ absurd h (Nat.succ_ne_zero n), fun _ ↦ ⟨by simpa, hD_lc⟩⟩

private lemma qQuadAvg_degree_lc_aux {K : Type*} [Field K] [NeZero (2 : K)] {r : K}
    (hsum_ne : ∀ n : ℕ, r ^ n + r⁻¹ ^ n ≠ 0)
    (hdiff_ne : ∀ n : ℕ, r ^ (n + 1) - r⁻¹ ^ (n + 1) ≠ 0) (P : K[X]) :
    (P = 0 → qQuadAvg r P = 0) ∧
    (P ≠ 0 →
      (qQuadAvg r P).degree = P.degree ∧
      (qQuadAvg r P).leadingCoeff =
        P.leadingCoeff * ((r ^ P.natDegree + r⁻¹ ^ P.natDegree) / 2)) := by
  refine ⟨fun h0 ↦ by simp [h0], fun hP ↦ ?_⟩
  let d := P.natDegree
  have hA_eq : qQuadAvg r P = ∑ n ∈ Finset.range (d + 1), C (P.coeff n) * qQuadMonoAvg r n := by
    conv_lhs => rw [Polynomial.as_sum_range_C_mul_X_pow P]
    simp only [map_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [← smul_eq_C_mul, map_smul, qQuadAvg_X_pow, smul_eq_C_mul]
  have hspec := qQuadMonoPair_degree_lc hsum_ne hdiff_ne
  have hsplit : qQuadAvg r P =
      (∑ n ∈ Finset.range d, C (P.coeff n) * qQuadMonoAvg r n) +
        C P.leadingCoeff * qQuadMonoAvg r d := by
    rw [hA_eq, Finset.sum_range_succ, leadingCoeff]
  have hlt : (∑ n ∈ Finset.range d, C (P.coeff n) * qQuadMonoAvg r n).degree <
      (C P.leadingCoeff * qQuadMonoAvg r d).degree := by
    have hlead_ne : P.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hP
    rw [degree_C_mul hlead_ne, (hspec d).1]
    refine (degree_sum_le _ _).trans_lt ((Finset.sup_lt_iff (WithBot.bot_lt_coe d)).mpr ?_)
    intro n hn
    by_cases hcn : P.coeff n = 0
    · simp [hcn, WithBot.bot_lt_coe]
    · rw [degree_C_mul hcn, (hspec n).1]
      exact WithBot.coe_lt_coe.mpr (Finset.mem_range.mp hn)
  have hdeg : (qQuadAvg r P).degree = (d : WithBot ℕ) := by
    rw [hsplit, degree_add_eq_right_of_degree_lt hlt, degree_C_mul (leadingCoeff_ne_zero.mpr hP),
      (hspec d).1]
  have hlc : (qQuadAvg r P).leadingCoeff =
      P.leadingCoeff * ((r ^ d + r⁻¹ ^ d) / 2) := by
    rw [hsplit, leadingCoeff_add_of_degree_lt hlt,
      leadingCoeff_C_mul_of_isUnit (IsUnit.mk0 _ (leadingCoeff_ne_zero.mpr hP)), (hspec d).2.1]
  exact ⟨by rw [hdeg, degree_eq_natDegree hP], hlc⟩

private lemma qQuadDivDiff_degree_lc_aux {K : Type*} [Field K] [NeZero (2 : K)] {r : K}
    (hsum_ne : ∀ n : ℕ, r ^ n + r⁻¹ ^ n ≠ 0)
    (hdiff_ne : ∀ n : ℕ, r ^ (n + 1) - r⁻¹ ^ (n + 1) ≠ 0) (P : K[X]) :
    (P.natDegree = 0 → qQuadDivDiff r P = 0) ∧
    (0 < P.natDegree →
      (qQuadDivDiff r P).degree = ((P.natDegree - 1 : ℕ) : WithBot ℕ) ∧
      (qQuadDivDiff r P).leadingCoeff =
        P.leadingCoeff * ((r ^ P.natDegree - r⁻¹ ^ P.natDegree) / (r - r⁻¹))) := by
  have hspec := qQuadMonoPair_degree_lc hsum_ne hdiff_ne
  refine ⟨fun hd0 ↦ by rw [eq_C_of_natDegree_eq_zero hd0, qQuadDivDiff_C], fun hd_pos ↦ ?_⟩
  let d := P.natDegree
  have hP : P ≠ 0 := ne_zero_of_natDegree_gt hd_pos
  have hD_eq : qQuadDivDiff r P =
      ∑ n ∈ Finset.range (d + 1), C (P.coeff n) * qQuadMonoDivDiff r n := by
    conv_lhs => rw [Polynomial.as_sum_range_C_mul_X_pow P]
    simp only [map_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [← smul_eq_C_mul, map_smul, qQuadDivDiff_X_pow, smul_eq_C_mul]
  have hsplit : qQuadDivDiff r P =
      (∑ n ∈ Finset.range d, C (P.coeff n) * qQuadMonoDivDiff r n) +
        C P.leadingCoeff * qQuadMonoDivDiff r d := by
    rw [hD_eq, Finset.sum_range_succ, leadingCoeff]
  have hlt : (∑ n ∈ Finset.range d, C (P.coeff n) * qQuadMonoDivDiff r n).degree <
      (C P.leadingCoeff * qQuadMonoDivDiff r d).degree := by
    have hlead_ne : P.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hP
    rw [degree_C_mul hlead_ne, ((hspec d).2.2.2 hd_pos).1]
    refine (degree_sum_le _ _).trans_lt
      ((Finset.sup_lt_iff (WithBot.bot_lt_coe (d - 1))).mpr ?_)
    intro n hn
    have hnd : n < d := Finset.mem_range.mp hn
    by_cases hn0 : n = 0
    · subst hn0; simp [(hspec 0).2.2.1 rfl, WithBot.bot_lt_coe]
    · have hn_pos : 0 < n := Nat.pos_of_ne_zero hn0
      by_cases hcn : P.coeff n = 0
      · simp [hcn, WithBot.bot_lt_coe]
      · rw [degree_C_mul hcn, ((hspec n).2.2.2 hn_pos).1]
        have hlt_sub : n - 1 < d - 1 := by omega
        exact WithBot.coe_lt_coe.mpr hlt_sub
  have hdeg : (qQuadDivDiff r P).degree = ((d - 1 : ℕ) : WithBot ℕ) := by
    rw [hsplit, degree_add_eq_right_of_degree_lt hlt, degree_C_mul (leadingCoeff_ne_zero.mpr hP),
      ((hspec d).2.2.2 hd_pos).1]
  have hlc : (qQuadDivDiff r P).leadingCoeff =
      P.leadingCoeff * ((r ^ d - r⁻¹ ^ d) / (r - r⁻¹)) := by
    rw [hsplit, leadingCoeff_add_of_degree_lt hlt,
      leadingCoeff_C_mul_of_isUnit (IsUnit.mk0 _ (leadingCoeff_ne_zero.mpr hP)),
      ((hspec d).2.2.2 hd_pos).2]
  exact ⟨hdeg, hlc⟩

private lemma real_pow_add_inv_ne_zero {r : ℝ} (hr : 0 < r) (n : ℕ) :
    (r : ℂ) ^ n + (r : ℂ)⁻¹ ^ n ≠ 0 := by
  have hpos : 0 < r ^ n + r⁻¹ ^ n := add_pos (pow_pos hr n) (pow_pos (inv_pos.mpr hr) n)
  exact_mod_cast hpos.ne'

private lemma real_pow_sub_inv_ne_zero {r : ℝ} (hr0 : 0 < r) (hr1 : r ≠ 1) (n : ℕ) :
    (r : ℂ) ^ (n + 1) - (r : ℂ)⁻¹ ^ (n + 1) ≠ 0 := by
  have hne : r ^ (n + 1) - r⁻¹ ^ (n + 1) ≠ 0 := by
    rcases lt_trichotomy r 1 with hlt | rfl | hgt
    · have hinv : 1 < r⁻¹ := one_lt_inv₀ hr0 |>.mpr hlt
      have h1 : r ^ (n + 1) < 1 := pow_lt_one₀ hr0.le hlt (Nat.succ_ne_zero n)
      have h2 : 1 < r⁻¹ ^ (n + 1) := one_lt_pow₀ hinv (Nat.succ_ne_zero n)
      linarith
    · exact absurd rfl hr1
    · have hinv : r⁻¹ < 1 := inv_lt_one_of_one_lt₀ hgt
      have hinv0 : 0 ≤ r⁻¹ := (inv_pos.mpr hr0).le
      have h1 : 1 < r ^ (n + 1) := one_lt_pow₀ hgt (Nat.succ_ne_zero n)
      have h2 : r⁻¹ ^ (n + 1) < 1 := pow_lt_one₀ hinv0 hinv (Nat.succ_ne_zero n)
      linarith
  exact_mod_cast hne

theorem degree_qQuadAvg {r : ℝ} (hr0 : 0 < r) (hr1 : r ≠ 1) (P : ℂ[X]) :
    (qQuadAvg (r : ℂ) P).degree = P.degree := by
  by_cases hP : P = 0
  · simp [hP]
  · exact ((qQuadAvg_degree_lc_aux (real_pow_add_inv_ne_zero hr0)
      (real_pow_sub_inv_ne_zero hr0 hr1) P).2 hP).1

theorem natDegree_qQuadAvg {r : ℝ} (hr0 : 0 < r) (hr1 : r ≠ 1) (P : ℂ[X]) :
    (qQuadAvg (r : ℂ) P).natDegree = P.natDegree := by
  by_cases hP : P = 0
  · simp [hP]
  · exact natDegree_eq_natDegree (degree_qQuadAvg hr0 hr1 P)

theorem leadingCoeff_qQuadAvg {r : ℝ} (hr0 : 0 < r) (hr1 : r ≠ 1) {P : ℂ[X]} (hP : P ≠ 0) :
    (qQuadAvg (r : ℂ) P).leadingCoeff =
      P.leadingCoeff * (((r : ℂ) ^ P.natDegree + (r : ℂ)⁻¹ ^ P.natDegree) / 2) :=
  ((qQuadAvg_degree_lc_aux (real_pow_add_inv_ne_zero hr0)
    (real_pow_sub_inv_ne_zero hr0 hr1) P).2 hP).2

theorem degree_qQuadDivDiff {r : ℝ} (hr0 : 0 < r) (hr1 : r ≠ 1) {P : ℂ[X]}
    (hP : 0 < P.natDegree) :
    (qQuadDivDiff (r : ℂ) P).degree = ((P.natDegree - 1 : ℕ) : WithBot ℕ) :=
  ((qQuadDivDiff_degree_lc_aux (real_pow_add_inv_ne_zero hr0)
    (real_pow_sub_inv_ne_zero hr0 hr1) P).2 hP).1

theorem natDegree_qQuadDivDiff {r : ℝ} (hr0 : 0 < r) (hr1 : r ≠ 1) (P : ℂ[X]) :
    (qQuadDivDiff (r : ℂ) P).natDegree = P.natDegree - 1 := by
  by_cases hP : P.natDegree = 0
  · rw [((qQuadDivDiff_degree_lc_aux (real_pow_add_inv_ne_zero hr0)
      (real_pow_sub_inv_ne_zero hr0 hr1) P).1 hP), hP]
    simp
  · have hpos : 0 < P.natDegree := Nat.pos_of_ne_zero hP
    exact natDegree_eq_of_degree_eq_some (degree_qQuadDivDiff hr0 hr1 hpos)

theorem leadingCoeff_qQuadDivDiff {r : ℝ} (hr0 : 0 < r) (hr1 : r ≠ 1) {P : ℂ[X]}
    (hP : 0 < P.natDegree) :
    (qQuadDivDiff (r : ℂ) P).leadingCoeff =
      P.leadingCoeff *
        (((r : ℂ) ^ P.natDegree - (r : ℂ)⁻¹ ^ P.natDegree) / ((r : ℂ) - (r : ℂ)⁻¹)) :=
  ((qQuadDivDiff_degree_lc_aux (real_pow_add_inv_ne_zero hr0)
    (real_pow_sub_inv_ne_zero hr0 hr1) P).2 hP).2

/-! #### Parameter-shifting action of `qQuadDivDiff` and `qQuadAvg` on `askeyWilsonMonomial` -/

/-- Divided-difference action on the Askey--Wilson monomials:
`D_x(φ_{m+1}(·; a | s^2)) = (-2a (1 - (s^2)^{m+1}) / (1 - s^2)) • φ_m(·; as | s^2)`. -/
theorem qQuadDivDiff_askeyWilsonMonomial {K : Type*} [Field K] [NeZero (2 : K)] [Infinite K]
    (a : K) {s : K} (hs0 : s ≠ 0) (hs2 : s ^ 2 ≠ 1) (m : ℕ) :
    qQuadDivDiff s (askeyWilsonMonomial a (s ^ 2) (m + 1)) =
      ((-2 * a * (1 - (s ^ 2) ^ (m + 1))) / (1 - s ^ 2)) •
        askeyWilsonMonomial (a * s) (s ^ 2) m := by
  symm
  refine eq_qQuadDivDiff_of_eval_joukowsky hs0 hs2 fun z hz ↦ ?_
  have h2 : (2 : K) ≠ 0 := NeZero.ne (2 : K)
  have h1s2 : 1 - s ^ 2 ≠ 0 := sub_ne_zero.mpr hs2.symm
  rw [eval_smul, smul_eq_mul, joukowsky_mul_sub_joukowsky_div hs0 hz]
  simp only [joukowsky_def]
  rw [eval_askeyWilsonMonomial_joukowsky a (s ^ 2) (m + 1) (mul_ne_zero hs0 hz),
    eval_askeyWilsonMonomial_joukowsky a (s ^ 2) (m + 1) (div_ne_zero hz hs0),
    eval_askeyWilsonMonomial_joukowsky (a * s) (s ^ 2) m hz]
  have hp1 : TauCeti.qPochhammer (a * (s * z)) (s ^ 2) (m + 1) =
      TauCeti.qPochhammer (a * s * z) (s ^ 2) m * (1 - a * s * z * (s ^ 2) ^ m) := by
    rw [← mul_assoc, TauCeti.qPochhammer_succ]
  have hp2 : TauCeti.qPochhammer (a * (s * z)⁻¹) (s ^ 2) (m + 1) =
      (1 - a * s⁻¹ * z⁻¹) * TauCeti.qPochhammer (a * s * z⁻¹) (s ^ 2) m := by
    rw [mul_inv, ← mul_assoc, TauCeti.qPochhammer_succ_left,
      show a * s⁻¹ * z⁻¹ * s ^ 2 = a * s * z⁻¹ by field_simp [hs0]]
  have hm1 : TauCeti.qPochhammer (a * (z / s)) (s ^ 2) (m + 1) =
      (1 - a * s⁻¹ * z) * TauCeti.qPochhammer (a * s * z) (s ^ 2) m := by
    rw [show a * (z / s) = a * s⁻¹ * z by field_simp [hs0],
      TauCeti.qPochhammer_succ_left,
      show a * s⁻¹ * z * s ^ 2 = a * s * z by field_simp [hs0]]
  have hm2 : TauCeti.qPochhammer (a * (z / s)⁻¹) (s ^ 2) (m + 1) =
      TauCeti.qPochhammer (a * s * z⁻¹) (s ^ 2) m * (1 - a * s * z⁻¹ * (s ^ 2) ^ m) := by
    rw [show a * (z / s)⁻¹ = a * s * z⁻¹ by field_simp [hs0], TauCeti.qPochhammer_succ]
  rw [hp1, hp2, hm1, hm2, pow_succ (s ^ 2) m]
  field_simp [h2, hs0, hz, h1s2]
  ring

/-- Averaging-operator action on the Askey--Wilson monomials:
`S_x(φ_{m+1}(·; a | s^2)) = (C (1 + a^2 (s^2)^m) - C (a s⁻¹ (1 + (s^2)^{m+1})) * X)`
`× φ_m(·; as | s^2)`. -/
theorem qQuadAvg_askeyWilsonMonomial {K : Type*} [Field K] [NeZero (2 : K)] [Infinite K]
    (a : K) {s : K} (hs0 : s ≠ 0) (m : ℕ) :
    qQuadAvg s (askeyWilsonMonomial a (s ^ 2) (m + 1)) =
      (C (1 + a ^ 2 * (s ^ 2) ^ m) - C (a * s⁻¹ * (1 + (s ^ 2) ^ (m + 1))) * X) *
        askeyWilsonMonomial (a * s) (s ^ 2) m := by
  symm
  refine eq_qQuadAvg_of_eval_joukowsky hs0 fun z hz ↦ ?_
  have h2 : (2 : K) ≠ 0 := NeZero.ne (2 : K)
  simp only [eval_mul, eval_sub, eval_C, eval_X, joukowsky_def]
  rw [eval_askeyWilsonMonomial_joukowsky a (s ^ 2) (m + 1) (mul_ne_zero hs0 hz),
    eval_askeyWilsonMonomial_joukowsky a (s ^ 2) (m + 1) (div_ne_zero hz hs0),
    eval_askeyWilsonMonomial_joukowsky (a * s) (s ^ 2) m hz]
  have hp1 : TauCeti.qPochhammer (a * (s * z)) (s ^ 2) (m + 1) =
      TauCeti.qPochhammer (a * s * z) (s ^ 2) m * (1 - a * s * z * (s ^ 2) ^ m) := by
    rw [← mul_assoc, TauCeti.qPochhammer_succ]
  have hp2 : TauCeti.qPochhammer (a * (s * z)⁻¹) (s ^ 2) (m + 1) =
      (1 - a * s⁻¹ * z⁻¹) * TauCeti.qPochhammer (a * s * z⁻¹) (s ^ 2) m := by
    rw [mul_inv, ← mul_assoc, TauCeti.qPochhammer_succ_left,
      show a * s⁻¹ * z⁻¹ * s ^ 2 = a * s * z⁻¹ by field_simp [hs0]]
  have hm1 : TauCeti.qPochhammer (a * (z / s)) (s ^ 2) (m + 1) =
      (1 - a * s⁻¹ * z) * TauCeti.qPochhammer (a * s * z) (s ^ 2) m := by
    rw [show a * (z / s) = a * s⁻¹ * z by field_simp [hs0],
      TauCeti.qPochhammer_succ_left,
      show a * s⁻¹ * z * s ^ 2 = a * s * z by field_simp [hs0]]
  have hm2 : TauCeti.qPochhammer (a * (z / s)⁻¹) (s ^ 2) (m + 1) =
      TauCeti.qPochhammer (a * s * z⁻¹) (s ^ 2) m * (1 - a * s * z⁻¹ * (s ^ 2) ^ m) := by
    rw [show a * (z / s)⁻¹ = a * s * z⁻¹ by field_simp [hs0], TauCeti.qPochhammer_succ]
  rw [hp1, hp2, hm1, hm2, pow_succ (s ^ 2) m]
  field_simp [h2, hs0, hz]
  ring

end LatticeOperators

end Papers.arxiv_2608_04802
