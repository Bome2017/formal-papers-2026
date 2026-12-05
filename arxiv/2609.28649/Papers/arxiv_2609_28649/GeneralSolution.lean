module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Bogdan Dumitru and Mihai Prunescu, "Straight-line programs for the solutions of Pell's equation",
arXiv:2609.28649, https://arxiv.org/abs/2609.28649. Original paper copyright (c) 2026 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2609_28649.ArithSLP
public import Papers.arxiv_2609_28649.Reconstruction

import PaperLib.NumberTheory.QuadraticOrder.HuaBound
import Mathlib.Algebra.Order.Floor.Semifield

/-!
# General Pell Solution by Generating-Function Extraction

This module formalizes the generating-function extraction formulas for all positive solutions
`(X_n, Y_n)` of Pell's equation `x ^ 2 - d * y ^ 2 = 1`, the generating-function tail lemma, the
sharp threshold `b_0 = 2 * X_1 * (X_1 + 1) - 1` for the least admissible common integer base, the
`d = 7` benchmark example, the `21`-operation straight-line program computing `(X_n, Y_n)` from
`(X_1, Y_1, n)`, and both `O(n ^ 2 * log X_1)` and Hua's `O(n ^ 2 * √d * log d)` intermediate
bit-length bounds.

## Main declarations

- **Extraction formulas and admissibility**: `pellGenXFormula`, `pellGenXFormula_def`,
  `pellGenYFormula`, `pellGenYFormula_def`, `IsAdmissibleBase`,
  `isAdmissibleBase_def`, `leastBase`, `leastBase_def`.
- **Generating-function tail**: `pellTailX`, `pellTailX_def`, `pellTailY`,
  `pellTailY_def`, `summable_pellTailX`, `summable_pellTailY`,
  `pellTailX_nonneg`, `pellTailY_nonneg`, `pellTailY_lt_pellTailX`,
  `pellGenX_div_eq_sum_add_floor`, `pellGenY_div_eq_sum_add_floor`,
  `pellGenXFormula_eq_of_lt`, `pellGenYFormula_eq_of_lt`.
- **Least admissible base**: `pellTailX_one_eq`, `pellTailY_one_eq`,
  `pellTailX_one_lt_one_iff`, `pellGen_denom_pos`, `pellGenXFormula_eq_of_le`,
  `pellGenYFormula_eq_of_le`, `isAdmissibleBase_of_le`, `pellGen_pair_ne_of_le_lt`,
  `pellGen_denom_neg_at_one`, `pellGenYFormula_zero_one_ne`,
  `not_isAdmissibleBase_of_lt`, `isAdmissibleBase_iff`, `isLeast_admissibleBase`,
  `leastBase_pellX_seven_one`, `pellGenFormula_seven_base_143`,
  `pellGenXFormula_eight_142_one`.
- **General-solution straight-line program and bit-length bounds**: `generalSolProg`,
  `generalSolProg_def`, `generalSolProg_evalPair`, `generalSolProg_safeDiv`,
  `generalSolProg_exactSub`, `generalSolProg_maxStepVal`, `generalSolProg_maxVal`,
  `bitLen_leastBase_le`, `bitLen_generalSolProg_maxVal_le`,
  `bitLen_generalSolProg_maxVal_lt_hua`.

## Source correspondence

`mainnew_3.tex` (`arXiv:2609.28649`):
- `\label{sec:general}`, `\label{eq:general-y}` (lines 1602–1627):
  `pellGenXFormula`, `pellGenYFormula`, `IsAdmissibleBase`, `leastBase`.
- `\label{lem:tail}` (lines 1638–1662): `pellTailX`, `pellTailY`,
  `pellGenX_div_eq_sum_add_floor`, `pellGenY_div_eq_sum_add_floor`,
  `pellGenXFormula_eq_of_lt`, `pellGenYFormula_eq_of_lt`.
- `\label{thm:general-base}`, `\label{eq:base-quadratic}` (lines 1664–1762):
  `isAdmissibleBase_of_le`, `pellGen_pair_ne_of_le_lt`, `isAdmissibleBase_iff`,
  `isLeast_admissibleBase`, `leastBase_pellX_seven_one`,
  `pellGenFormula_seven_base_143`, `pellGenXFormula_eight_142_one`.
- Straight-line program G1–G5 (lines 1764–1815): `generalSolProg`,
  `generalSolProg_evalPair`, `generalSolProg_safeDiv`, `generalSolProg_exactSub`,
  `generalSolProg_maxStepVal`, `bitLen_generalSolProg_maxVal_le`,
  `bitLen_generalSolProg_maxVal_lt_hua`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2609_28649

open SLP

/-! ### Generating-function extraction formulas and admissibility -/

/-- Generating-function extraction formula over `ℕ` for `X_n` in base `b` from `X₁`. -/
def pellGenXFormula (X₁ b n : ℕ) : ℕ :=
  (b ^ (n ^ 2 + 2 * n) - X₁ * b ^ (n ^ 2 + n)) / (b ^ (2 * n) - 2 * X₁ * b ^ n + 1) % b ^ n

/-- Definitional unfolding of `pellGenXFormula`. -/
theorem pellGenXFormula_def (X₁ b n : ℕ) :
    pellGenXFormula X₁ b n =
      (b ^ (n ^ 2 + 2 * n) - X₁ * b ^ (n ^ 2 + n)) /
        (b ^ (2 * n) - 2 * X₁ * b ^ n + 1) % b ^ n := rfl

/-- Generating-function extraction formula over `ℕ` for `Y_n` in base `b` from `(X₁, Y₁)`. -/
def pellGenYFormula (X₁ Y₁ b n : ℕ) : ℕ :=
  (Y₁ * b ^ (n ^ 2 + n)) / (b ^ (2 * n) - 2 * X₁ * b ^ n + 1) % b ^ n

/-- Definitional unfolding of `pellGenYFormula`. -/
theorem pellGenYFormula_def (X₁ Y₁ b n : ℕ) :
    pellGenYFormula X₁ Y₁ b n =
      (Y₁ * b ^ (n ^ 2 + n)) / (b ^ (2 * n) - 2 * X₁ * b ^ n + 1) % b ^ n := rfl

/-- Admissibility predicate for a common extraction base `b` for Pell equation
`x ^ 2 - d * y ^ 2 = 1`: for all `n ≥ 1`, `0 < (b : ℤ) ^ (2 * n) - 2 * X_1 * b ^ n + 1`
and both extraction formulas return `(pellX d n, pellY d n)`. -/
def IsAdmissibleBase (d b : ℕ) : Prop :=
  ∀ n : ℕ, 1 ≤ n →
    0 < ((b : ℤ) ^ (2 * n) - 2 * (pellX d 1 : ℤ) * (b : ℤ) ^ n + 1) ∧
      pellGenXFormula (pellX d 1) b n = pellX d n ∧
      pellGenYFormula (pellX d 1) (pellY d 1) b n = pellY d n

/-- Definitional unfolding of `IsAdmissibleBase`. -/
theorem isAdmissibleBase_def (d b : ℕ) :
    IsAdmissibleBase d b ↔
      ∀ n : ℕ, 1 ≤ n →
        0 < ((b : ℤ) ^ (2 * n) - 2 * (pellX d 1 : ℤ) * (b : ℤ) ^ n + 1) ∧
          pellGenXFormula (pellX d 1) b n = pellX d n ∧
          pellGenYFormula (pellX d 1) (pellY d 1) b n = pellY d n := Iff.rfl

/-- The least admissible common base `b_0 = 2 * X₁ * (X₁ + 1) - 1`. -/
def leastBase (X₁ : ℕ) : ℕ :=
  2 * X₁ * (X₁ + 1) - 1

/-- Definitional unfolding of `leastBase`. -/
theorem leastBase_def (X₁ : ℕ) : leastBase X₁ = 2 * X₁ * (X₁ + 1) - 1 := rfl

private theorem two_mul_lt_leastBase {X₁ : ℕ} (hX : 2 ≤ X₁) : 2 * X₁ < leastBase X₁ := by
  rw [leastBase_def, show 2 * X₁ * (X₁ + 1) = 2 * X₁ ^ 2 + 2 * X₁ by ring]
  have : 4 ≤ X₁ ^ 2 := by nlinarith
  omega

private theorem one_le_two_mul_mul_succ {X₁ : ℕ} (hX : 1 ≤ X₁) : 1 ≤ 2 * X₁ * (X₁ + 1) := by
  nlinarith

/-! ### Generating-function tails -/

/-- Real generating-function tail `T_n = ∑' i : ℕ, X_{n + i + 1} * Λ⁻¹ ^ (i + 1)`. -/
noncomputable def pellTailX (d Λ n : ℕ) : ℝ :=
  ∑' i : ℕ, (pellX d (n + (i + 1)) : ℝ) * (Λ : ℝ)⁻¹ ^ (i + 1)

/-- Definitional unfolding of `pellTailX`. -/
theorem pellTailX_def (d Λ n : ℕ) :
    pellTailX d Λ n = ∑' i : ℕ, (pellX d (n + (i + 1)) : ℝ) * (Λ : ℝ)⁻¹ ^ (i + 1) := rfl

/-- Real generating-function tail `U_n = ∑' i : ℕ, Y_{n + i + 1} * Λ⁻¹ ^ (i + 1)`. -/
noncomputable def pellTailY (d Λ n : ℕ) : ℝ :=
  ∑' i : ℕ, (pellY d (n + (i + 1)) : ℝ) * (Λ : ℝ)⁻¹ ^ (i + 1)

/-- Definitional unfolding of `pellTailY`. -/
theorem pellTailY_def (d Λ n : ℕ) :
    pellTailY d Λ n = ∑' i : ℕ, (pellY d (n + (i + 1)) : ℝ) * (Λ : ℝ)⁻¹ ^ (i + 1) := rfl

section TailLemma

private theorem pellX_le_two_mul_pow {d : ℕ} (hd : 2 ≤ d) (hns : ¬ IsSquare d) (m : ℕ) :
    pellX d m ≤ (2 * pellX d 1) ^ m := by
  cases m with
  | zero => simp [pellX_zero]
  | succ k => exact (pellX_lt_two_mul_pow hd hns (Nat.succ_pos k)).le

private theorem pellY_le_two_mul_pow {d : ℕ} (hd : 2 ≤ d) (hns : ¬ IsSquare d) (m : ℕ) :
    pellY d m ≤ (2 * pellX d 1) ^ m :=
  (pellY_lt_pellX hd hns m).le.trans (pellX_le_two_mul_pow hd hns m)

private theorem summable_seq_pow_inv {a Λ : ℕ} (hΛ : 2 * a < Λ) {seq : ℕ → ℕ}
    (hbound : ∀ m : ℕ, seq m ≤ (2 * a) ^ m) :
    Summable (fun j : ℕ ↦ (seq j : ℝ) * (Λ : ℝ)⁻¹ ^ j) := by
  have hΛpos : (0 : ℝ) < (Λ : ℝ) := by exact_mod_cast (by omega : 0 < Λ)
  have hr1 : (2 * (a : ℝ)) * (Λ : ℝ)⁻¹ < 1 := by
    rw [← div_eq_mul_inv, div_lt_one hΛpos]; exact_mod_cast hΛ
  refine (summable_geometric_of_lt_one (by positivity) hr1).of_nonneg_of_le
    (fun _ ↦ by positivity) (fun j ↦ ?_)
  simpa only [mul_pow] using mul_le_mul_of_nonneg_right
    (by exact_mod_cast hbound j : (seq j : ℝ) ≤ (2 * (a : ℝ)) ^ j) (by positivity)

private theorem summable_tail_of_bound {a Λ : ℕ} (hΛ : 2 * a < Λ) {seq : ℕ → ℕ}
    (hbound : ∀ m : ℕ, seq m ≤ (2 * a) ^ m) (n : ℕ) :
    Summable (fun i : ℕ ↦ (seq (n + (i + 1)) : ℝ) * (Λ : ℝ)⁻¹ ^ (i + 1)) := by
  have hshift := (summable_nat_add_iff (n + 1)).mpr (summable_seq_pow_inv hΛ hbound)
  have hΛne : (Λ : ℝ) ≠ 0 := by exact_mod_cast (by omega : Λ ≠ 0)
  have hpow (i : ℕ) : (Λ : ℝ) ^ n * (Λ : ℝ)⁻¹ ^ (n + (i + 1)) = (Λ : ℝ)⁻¹ ^ (i + 1) := by
    rw [pow_add, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ hΛne, one_pow, one_mul]
  refine (hshift.mul_left ((Λ : ℝ) ^ n)).congr fun i ↦ ?_
  rw [show i + (n + 1) = n + (i + 1) by omega, mul_left_comm, hpow]

private theorem gf_seq_identity {a Λ : ℕ} (hΛ : 2 * a < Λ) {seq : ℕ → ℕ}
    (hbound : ∀ m : ℕ, seq m ≤ (2 * a) ^ m)
    (hrec : ∀ m : ℕ, (seq (m + 2) : ℝ) = 2 * (a : ℝ) * (seq (m + 1) : ℝ) - (seq m : ℝ))
    (n : ℕ) :
    let z : ℝ := (Λ : ℝ)⁻¹
    let S : ℝ := ∑' j : ℕ, (seq j : ℝ) * z ^ j
    (1 - 2 * (a : ℝ) * z + z ^ 2) * S =
        (seq 0 : ℝ) + ((seq 1 : ℝ) - 2 * (a : ℝ) * (seq 0 : ℝ)) * z ∧
      (Λ : ℝ) ^ n * S =
        (∑ j ∈ Finset.range (n + 1), (seq j : ℝ) * (Λ : ℝ) ^ (n - j)) +
          ∑' i : ℕ, (seq (n + (i + 1)) : ℝ) * z ^ (i + 1) := by
  intro z S
  have hΛne : (Λ : ℝ) ≠ 0 := by exact_mod_cast (by omega : Λ ≠ 0)
  have h0 : Summable (fun j : ℕ ↦ (seq j : ℝ) * z ^ j) := summable_seq_pow_inv hΛ hbound
  have h1 := (summable_nat_add_iff 1).mpr h0
  have h2 := (summable_nat_add_iff 2).mpr h0
  have hS_split :
      S = (seq 0 : ℝ) + (seq 1 : ℝ) * z + ∑' j : ℕ, (seq (j + 2) : ℝ) * z ^ (j + 2) := by
    rw [show S = (seq 0 : ℝ) * z ^ 0 + ∑' j : ℕ, (seq (j + 1) : ℝ) * z ^ (j + 1) from
      h0.tsum_eq_zero_add, h1.tsum_eq_zero_add]; simp [add_assoc]
  have hS_mid : (2 * (a : ℝ) * z) * S = 2 * (a : ℝ) * (seq 0 : ℝ) * z +
      ∑' j : ℕ, (2 * (a : ℝ) * z) * ((seq (j + 1) : ℝ) * z ^ (j + 1)) := by
    dsimp only [S]; rw [← h0.tsum_mul_left, (h0.mul_left _).tsum_eq_zero_add]
    simp only [pow_zero, mul_one]; ring
  have hS_sq : z ^ 2 * S = ∑' j : ℕ, z ^ 2 * ((seq j : ℝ) * z ^ j) := by
    dsimp only [S]; exact (h0.tsum_mul_left (z ^ 2)).symm
  have hvanish :
      (∑' j : ℕ, (seq (j + 2) : ℝ) * z ^ (j + 2)) -
          (∑' j : ℕ, (2 * (a : ℝ) * z) * ((seq (j + 1) : ℝ) * z ^ (j + 1))) +
          ∑' j : ℕ, z ^ 2 * ((seq j : ℝ) * z ^ j) = 0 := by
    rw [← h2.tsum_sub (h1.mul_left _), ← (h2.sub (h1.mul_left _)).tsum_add (h0.mul_left _)]
    have hzero : ∀ j : ℕ, ((seq (j + 2) : ℝ) * z ^ (j + 2) -
        (2 * (a : ℝ) * z) * ((seq (j + 1) : ℝ) * z ^ (j + 1))) +
        z ^ 2 * ((seq j : ℝ) * z ^ j) = 0 := fun j ↦ by
      rw [show ((seq (j + 2) : ℝ) * z ^ (j + 2) -
          (2 * (a : ℝ) * z) * ((seq (j + 1) : ℝ) * z ^ (j + 1))) +
          z ^ 2 * ((seq j : ℝ) * z ^ j) =
          ((seq (j + 2) : ℝ) - 2 * (a : ℝ) * (seq (j + 1) : ℝ) + (seq j : ℝ)) * z ^ (j + 2) by
        rw [pow_succ', pow_add]; ring,
        show (seq (j + 2) : ℝ) - 2 * (a : ℝ) * (seq (j + 1) : ℝ) + (seq j : ℝ) = 0 by
          linarith [hrec j], zero_mul]
    simp [hzero]
  constructor
  · have hmul : (1 - 2 * (a : ℝ) * z + z ^ 2) * S = S - (2 * (a : ℝ) * z) * S + z ^ 2 * S := by
      ring
    rw [hmul]; nth_rw 1 [hS_split]; rw [hS_mid, hS_sq]; linarith
  · have hsplit := h0.sum_add_tsum_nat_add (n + 1)
    dsimp only [S]; rw [← hsplit, mul_add, Finset.mul_sum]
    congr 1
    · refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjle : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [mul_left_comm]; congr 1
      rw [show (Λ : ℝ) ^ n = (Λ : ℝ) ^ (n - j) * (Λ : ℝ) ^ j by
        rw [← pow_add, Nat.sub_add_cancel hjle], mul_assoc, ← mul_pow,
        mul_inv_cancel₀ hΛne, one_pow, mul_one]
    · have hpow (i : ℕ) : (Λ : ℝ) ^ n * z ^ (n + (i + 1)) = z ^ (i + 1) := by
        rw [pow_add, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ hΛne, one_pow, one_mul]
      rw [← ((summable_nat_add_iff (n + 1)).mpr h0).tsum_mul_left]
      exact tsum_congr fun i ↦ by rw [show i + (n + 1) = n + (i + 1) by omega, mul_left_comm, hpow]

variable {d : ℕ} (hd : 2 ≤ d) (hns : ¬ IsSquare d)
include hd hns

/-- Summability of the real generating-function tail `pellTailX` when `2 * pellX d 1 < Λ`. -/
theorem summable_pellTailX {Λ : ℕ} (hΛ : 2 * pellX d 1 < Λ) (n : ℕ) :
    Summable (fun i : ℕ ↦ (pellX d (n + (i + 1)) : ℝ) * (Λ : ℝ)⁻¹ ^ (i + 1)) :=
  summable_tail_of_bound hΛ (pellX_le_two_mul_pow hd hns) n

/-- Summability of the real generating-function tail `pellTailY` when `2 * pellX d 1 < Λ`. -/
theorem summable_pellTailY {Λ : ℕ} (hΛ : 2 * pellX d 1 < Λ) (n : ℕ) :
    Summable (fun i : ℕ ↦ (pellY d (n + (i + 1)) : ℝ) * (Λ : ℝ)⁻¹ ^ (i + 1)) :=
  summable_tail_of_bound hΛ (pellY_le_two_mul_pow hd hns) n

omit hd hns in
/-- Nonnegativity of `pellTailX`. -/
theorem pellTailX_nonneg (Λ n : ℕ) : 0 ≤ pellTailX d Λ n :=
  tsum_nonneg fun _ ↦ by positivity

omit hd hns in
/-- Nonnegativity of `pellTailY`. -/
theorem pellTailY_nonneg (Λ n : ℕ) : 0 ≤ pellTailY d Λ n :=
  tsum_nonneg fun _ ↦ by positivity

/-- Strict inequality `U_n < T_n` between the `y`- and `x`-coordinate tails when `2 * X_1 < Λ`. -/
theorem pellTailY_lt_pellTailX {Λ : ℕ} (hΛ : 2 * pellX d 1 < Λ) (n : ℕ) :
    pellTailY d Λ n < pellTailX d Λ n := by
  have hΛpos : (0 : ℝ) < (Λ : ℝ) := by exact_mod_cast (by omega : 0 < Λ)
  refine (summable_pellTailX hd hns hΛ n).tsum_lt_tsum_of_nonneg (i := 0)
    (fun _ ↦ by positivity) (fun i ↦ ?_) ?_
  · exact mul_le_mul_of_nonneg_right (by exact_mod_cast (pellY_lt_pellX hd hns _).le)
      (by positivity)
  · exact mul_lt_mul_of_pos_right (by exact_mod_cast pellY_lt_pellX hd hns _)
      (pow_pos (inv_pos.mpr hΛpos) 1)

omit hd hns in
private theorem gf_denom_pos {a Λ : ℕ} (hΛ : 2 * a < Λ) :
    0 < 1 - 2 * (a : ℝ) * (Λ : ℝ)⁻¹ + (Λ : ℝ)⁻¹ ^ 2 := by
  have hΛpos : (0 : ℝ) < (Λ : ℝ) := by exact_mod_cast (by omega : 0 < Λ)
  have hΛgt : 2 * (a : ℝ) < (Λ : ℝ) := by exact_mod_cast hΛ
  have hsq : 0 < (Λ : ℝ) * ((Λ : ℝ) - 2 * (a : ℝ)) + 1 := by nlinarith
  have heq : 1 - 2 * (a : ℝ) * (Λ : ℝ)⁻¹ + (Λ : ℝ)⁻¹ ^ 2 =
      ((Λ : ℝ) * ((Λ : ℝ) - 2 * (a : ℝ)) + 1) / (Λ : ℝ) ^ 2 := by field_simp [hΛpos.ne']
  rw [heq]; exact div_pos hsq (pow_pos hΛpos 2)

private theorem pellTailX_gf_eq {Λ : ℕ} (hΛ : 2 * pellX d 1 < Λ) (n : ℕ) :
    (Λ : ℝ) ^ n * (1 - (pellX d 1 : ℝ) * (Λ : ℝ)⁻¹) /
        (1 - 2 * (pellX d 1 : ℝ) * (Λ : ℝ)⁻¹ + (Λ : ℝ)⁻¹ ^ 2) =
      (∑ j ∈ Finset.range (n + 1), (pellX d j : ℝ) * (Λ : ℝ) ^ (n - j)) + pellTailX d Λ n := by
  have hrec : ∀ m : ℕ,
      (pellX d (m + 2) : ℝ) = 2 * (pellX d 1 : ℝ) * (pellX d (m + 1) : ℝ) - (pellX d m : ℝ) :=
    fun m ↦ by exact_mod_cast pellX_add_two_int hd hns m
  obtain ⟨h1, h2⟩ := gf_seq_identity hΛ (pellX_le_two_mul_pow hd hns) hrec n
  simp only [pellX_zero, Nat.cast_one] at h1
  have hS : ∑' j : ℕ, (pellX d j : ℝ) * (Λ : ℝ)⁻¹ ^ j =
      (1 - (pellX d 1 : ℝ) * (Λ : ℝ)⁻¹) /
        (1 - 2 * (pellX d 1 : ℝ) * (Λ : ℝ)⁻¹ + (Λ : ℝ)⁻¹ ^ 2) := by
    rw [eq_div_iff (gf_denom_pos hΛ).ne',
      mul_comm _ (1 - 2 * (pellX d 1 : ℝ) * (Λ : ℝ)⁻¹ + (Λ : ℝ)⁻¹ ^ 2)]; linarith
  rw [pellTailX_def, ← h2, hS, mul_div_assoc']

private theorem pellTailY_gf_eq {Λ : ℕ} (hΛ : 2 * pellX d 1 < Λ) (n : ℕ) :
    (Λ : ℝ) ^ n * ((pellY d 1 : ℝ) * (Λ : ℝ)⁻¹) /
        (1 - 2 * (pellX d 1 : ℝ) * (Λ : ℝ)⁻¹ + (Λ : ℝ)⁻¹ ^ 2) =
      (∑ j ∈ Finset.range (n + 1), (pellY d j : ℝ) * (Λ : ℝ) ^ (n - j)) + pellTailY d Λ n := by
  have hrec : ∀ m : ℕ,
      (pellY d (m + 2) : ℝ) = 2 * (pellX d 1 : ℝ) * (pellY d (m + 1) : ℝ) - (pellY d m : ℝ) :=
    fun m ↦ by exact_mod_cast pellY_add_two_int hd hns m
  obtain ⟨h1, h2⟩ := gf_seq_identity hΛ (pellY_le_two_mul_pow hd hns) hrec n
  simp only [pellY_zero, Nat.cast_zero, mul_zero, sub_zero, zero_add] at h1
  have hS : ∑' j : ℕ, (pellY d j : ℝ) * (Λ : ℝ)⁻¹ ^ j = ((pellY d 1 : ℝ) * (Λ : ℝ)⁻¹) /
      (1 - 2 * (pellX d 1 : ℝ) * (Λ : ℝ)⁻¹ + (Λ : ℝ)⁻¹ ^ 2) := by
    rw [eq_div_iff (gf_denom_pos hΛ).ne',
      mul_comm _ (1 - 2 * (pellX d 1 : ℝ) * (Λ : ℝ)⁻¹ + (Λ : ℝ)⁻¹ ^ 2)]; exact h1
  rw [pellTailY_def, ← h2, hS, mul_div_assoc']

omit hd hns in
private theorem denom_ne_zero_real {a b n : ℕ} (hden : 2 * a * b ^ n ≤ b ^ (2 * n)) :
    ((b : ℝ) ^ n) ^ 2 - 2 * (a : ℝ) * ((b : ℝ) ^ n) + 1 ≠ 0 := by
  have hcast : ((b ^ (2 * n) - 2 * a * b ^ n + 1 : ℕ) : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.succ_pos (b ^ (2 * n) - 2 * a * b ^ n)).ne'
  rw [Nat.cast_add, Nat.cast_sub hden, Nat.cast_one] at hcast
  push_cast at hcast
  rwa [show (b : ℝ) ^ (2 * n) = ((b : ℝ) ^ n) ^ 2 by rw [← pow_mul, mul_comm]] at hcast

omit hd hns in
private theorem floor_nat_div_add {num den sum : ℕ} {tail : ℝ}
    (htail : 0 ≤ tail) (hreal : (num : ℝ) / (den : ℝ) = (sum : ℝ) + tail) :
    num / den = sum + ⌊tail⌋₊ := by
  rw [← Nat.floor_div_eq_div (K := ℝ), hreal, add_comm (sum : ℝ), Nat.floor_add_natCast htail,
    add_comm]

/-- Floor formula for the `x`-coordinate extraction quotient when `2 * X_1 < b ^ n`:
the quotient equals `∑_{j=0}^n X_j (b^n)^{n-j} + ⌊T_n⌋₊`. -/
theorem pellGenX_div_eq_sum_add_floor {b n : ℕ} (hb : 2 * pellX d 1 < b ^ n) :
    (b ^ (n ^ 2 + 2 * n) - pellX d 1 * b ^ (n ^ 2 + n)) /
        (b ^ (2 * n) - 2 * pellX d 1 * b ^ n + 1) =
      (∑ j ∈ Finset.range (n + 1), pellX d j * (b ^ n) ^ (n - j)) +
        ⌊pellTailX d (b ^ n) n⌋₊ := by
  set Λ := b ^ n
  have hΛpos : (0 : ℝ) < (Λ : ℝ) := by exact_mod_cast (by omega : 0 < Λ)
  have hsub_num : pellX d 1 * b ^ (n ^ 2 + n) ≤ b ^ (n ^ 2 + 2 * n) := by
    calc pellX d 1 * b ^ (n ^ 2 + n) ≤ b ^ n * b ^ (n ^ 2 + n) := Nat.mul_le_mul_right _ (by omega)
      _ = b ^ (n ^ 2 + 2 * n) := by rw [← pow_add, show n + (n ^ 2 + n) = n ^ 2 + 2 * n by ring]
  have hsub_den : 2 * pellX d 1 * b ^ n ≤ b ^ (2 * n) := by
    rw [show 2 * n = n + n by ring, pow_add]; exact Nat.mul_le_mul_right _ hb.le
  have hgf := pellTailX_gf_eq hd hns hb n
  have hΛcast : (b : ℝ) ^ n = (Λ : ℝ) := by dsimp [Λ]; push_cast; rfl
  have hdiv_real :
      ((b ^ (n ^ 2 + 2 * n) - pellX d 1 * b ^ (n ^ 2 + n) : ℕ) : ℝ) /
          ((b ^ (2 * n) - 2 * pellX d 1 * b ^ n + 1 : ℕ) : ℝ) =
        (Λ : ℝ) ^ n * (1 - (pellX d 1 : ℝ) * (Λ : ℝ)⁻¹) /
          (1 - 2 * (pellX d 1 : ℝ) * (Λ : ℝ)⁻¹ + (Λ : ℝ)⁻¹ ^ 2) := by
    rw [Nat.cast_sub hsub_num, Nat.cast_add, Nat.cast_sub hsub_den, Nat.cast_one]
    push_cast; rw [hΛcast,
      show (b : ℝ) ^ (n ^ 2 + 2 * n) = (Λ : ℝ) ^ (n + 2) by
        dsimp [Λ]; norm_cast; rw [← pow_mul]; congr 1; ring,
      show (b : ℝ) ^ (n ^ 2 + n) = (Λ : ℝ) ^ (n + 1) by
        dsimp [Λ]; norm_cast; rw [← pow_mul]; congr 1; ring,
      show (b : ℝ) ^ (2 * n) = (Λ : ℝ) ^ 2 by
        dsimp [Λ]; norm_cast; rw [← pow_mul]; congr 1; ring]
    have hden := denom_ne_zero_real hsub_den; rw [hΛcast] at hden
    field_simp [hΛpos.ne', hden]; ring
  refine floor_nat_div_add (pellTailX_nonneg _ _) ?_
  rw [hdiv_real, hgf]; push_cast; rfl

/-- Floor formula for the `y`-coordinate extraction quotient when `2 * X_1 < b ^ n`:
the quotient equals `∑_{j=0}^n Y_j (b^n)^{n-j} + ⌊U_n⌋₊`. -/
theorem pellGenY_div_eq_sum_add_floor {b n : ℕ} (hb : 2 * pellX d 1 < b ^ n) :
    (pellY d 1 * b ^ (n ^ 2 + n)) / (b ^ (2 * n) - 2 * pellX d 1 * b ^ n + 1) =
      (∑ j ∈ Finset.range (n + 1), pellY d j * (b ^ n) ^ (n - j)) +
        ⌊pellTailY d (b ^ n) n⌋₊ := by
  set Λ := b ^ n
  have hΛpos : (0 : ℝ) < (Λ : ℝ) := by exact_mod_cast (by omega : 0 < Λ)
  have hsub_den : 2 * pellX d 1 * b ^ n ≤ b ^ (2 * n) := by
    rw [show 2 * n = n + n by ring, pow_add]; exact Nat.mul_le_mul_right _ hb.le
  have hgf := pellTailY_gf_eq hd hns hb n
  have hΛcast : (b : ℝ) ^ n = (Λ : ℝ) := by dsimp [Λ]; push_cast; rfl
  have hdiv_real :
      ((pellY d 1 * b ^ (n ^ 2 + n) : ℕ) : ℝ) /
          ((b ^ (2 * n) - 2 * pellX d 1 * b ^ n + 1 : ℕ) : ℝ) =
        (Λ : ℝ) ^ n * ((pellY d 1 : ℝ) * (Λ : ℝ)⁻¹) /
          (1 - 2 * (pellX d 1 : ℝ) * (Λ : ℝ)⁻¹ + (Λ : ℝ)⁻¹ ^ 2) := by
    rw [Nat.cast_add, Nat.cast_sub hsub_den, Nat.cast_one]
    push_cast; rw [hΛcast,
      show (b : ℝ) ^ (n ^ 2 + n) = (Λ : ℝ) ^ (n + 1) by
        dsimp [Λ]; norm_cast; rw [← pow_mul]; congr 1; ring,
      show (b : ℝ) ^ (2 * n) = (Λ : ℝ) ^ 2 by
        dsimp [Λ]; norm_cast; rw [← pow_mul]; congr 1; ring]
    have hden := denom_ne_zero_real hsub_den; rw [hΛcast] at hden
    field_simp [hΛpos.ne', hden]; ring
  refine floor_nat_div_add (pellTailY_nonneg _ _) ?_
  rw [hdiv_real, hgf]; push_cast; rfl

omit hd hns in
private theorem sum_range_succ_mod_eq {seq : ℕ → ℕ} {Λ n : ℕ} (hseq : seq n < Λ) :
    (∑ j ∈ Finset.range (n + 1), seq j * Λ ^ (n - j)) % Λ = seq n := by
  rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, mul_one]
  have hdvd : Λ ∣ ∑ j ∈ Finset.range n, seq j * Λ ^ (n - j) := by
    refine Finset.dvd_sum fun j hj ↦ ?_
    have hjlt : j < n := Finset.mem_range.mp hj
    rw [show n - j = (n - j - 1) + 1 by omega, pow_succ]
    exact dvd_mul_of_dvd_right (dvd_mul_left Λ _) (seq j)
  obtain ⟨q, hq⟩ := hdvd
  rw [hq, add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hseq]

/-- Extraction consequence of the tail lemma for `X_n`: if `2 * X_1 < b ^ n`, `X_n < b ^ n`,
and `T_n < 1`, then `pellGenXFormula (pellX d 1) b n = pellX d n`. -/
theorem pellGenXFormula_eq_of_lt {b n : ℕ} (hb : 2 * pellX d 1 < b ^ n)
    (hx : pellX d n < b ^ n) (htail : pellTailX d (b ^ n) n < 1) :
    pellGenXFormula (pellX d 1) b n = pellX d n := by
  rw [pellGenXFormula_def, pellGenX_div_eq_sum_add_floor hd hns hb,
    Nat.floor_eq_zero.mpr htail, add_zero]
  exact sum_range_succ_mod_eq hx

/-- Extraction consequence of the tail lemma for `Y_n`: if `2 * X_1 < b ^ n`, `Y_n < b ^ n`,
and `U_n < 1`, then `pellGenYFormula (pellX d 1) (pellY d 1) b n = pellY d n`. -/
theorem pellGenYFormula_eq_of_lt {b n : ℕ} (hb : 2 * pellX d 1 < b ^ n)
    (hy : pellY d n < b ^ n) (htail : pellTailY d (b ^ n) n < 1) :
    pellGenYFormula (pellX d 1) (pellY d 1) b n = pellY d n := by
  rw [pellGenYFormula_def, pellGenY_div_eq_sum_add_floor hd hns hb,
    Nat.floor_eq_zero.mpr htail, add_zero]
  exact sum_range_succ_mod_eq hy

end TailLemma

/-! ### Least admissible common base -/

section GeneralBase

variable {d : ℕ} (hd : 2 ≤ d) (hns : ¬ IsSquare d)
include hd hns

omit hd hns in
private theorem denom_one_pos {a b : ℕ} (hb : 2 * a < b) :
    0 < (b : ℝ) ^ 2 - 2 * (a : ℝ) * (b : ℝ) + 1 := by
  have : 2 * (a : ℝ) < (b : ℝ) := by exact_mod_cast hb
  nlinarith

/-- Closed-form expression for `pellTailX d b 1` when `2 * X_1 < b`. -/
theorem pellTailX_one_eq {b : ℕ} (hb : 2 * pellX d 1 < b) :
    pellTailX d b 1 = ((b : ℝ) * (2 * (pellX d 1 : ℝ) ^ 2 - 1) - (pellX d 1 : ℝ)) /
        ((b : ℝ) ^ 2 - 2 * (pellX d 1 : ℝ) * (b : ℝ) + 1) := by
  have hgf := pellTailX_gf_eq hd hns hb 1
  have hbpos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 0 < b)
  have hden := denom_one_pos hb
  have hsum : ∑ j ∈ Finset.range 2, (pellX d j : ℝ) * (b : ℝ) ^ (1 - j) =
      (b : ℝ) + (pellX d 1 : ℝ) := by
    rw [Finset.sum_range_succ, Finset.sum_range_one, pellX_zero]; simp
  have hlhs : (b : ℝ) ^ 1 * (1 - (pellX d 1 : ℝ) * (b : ℝ)⁻¹) /
      (1 - 2 * (pellX d 1 : ℝ) * (b : ℝ)⁻¹ + (b : ℝ)⁻¹ ^ 2) =
      ((b : ℝ) ^ 3 - (pellX d 1 : ℝ) * (b : ℝ) ^ 2) /
        ((b : ℝ) ^ 2 - 2 * (pellX d 1 : ℝ) * (b : ℝ) + 1) := by field_simp [hbpos.ne', hden.ne']
  rw [hsum, hlhs] at hgf; rw [eq_div_iff hden.ne']
  have hmul := congrArg (· * ((b : ℝ) ^ 2 - 2 * (pellX d 1 : ℝ) * (b : ℝ) + 1)) hgf
  rw [div_mul_cancel₀ _ hden.ne'] at hmul; linarith

/-- Closed-form expression for `pellTailY d b 1` when `2 * X_1 < b`. -/
theorem pellTailY_one_eq {b : ℕ} (hb : 2 * pellX d 1 < b) :
    pellTailY d b 1 = ((pellY d 1 : ℝ) * (2 * (pellX d 1 : ℝ) * (b : ℝ) - 1)) /
        ((b : ℝ) ^ 2 - 2 * (pellX d 1 : ℝ) * (b : ℝ) + 1) := by
  have hgf := pellTailY_gf_eq hd hns hb 1
  have hbpos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 0 < b)
  have hden := denom_one_pos hb
  have hsum : ∑ j ∈ Finset.range 2, (pellY d j : ℝ) * (b : ℝ) ^ (1 - j) = (pellY d 1 : ℝ) := by
    rw [Finset.sum_range_succ, Finset.sum_range_one, pellY_zero]; simp
  have hlhs : (b : ℝ) ^ 1 * ((pellY d 1 : ℝ) * (b : ℝ)⁻¹) /
      (1 - 2 * (pellX d 1 : ℝ) * (b : ℝ)⁻¹ + (b : ℝ)⁻¹ ^ 2) =
      ((pellY d 1 : ℝ) * (b : ℝ) ^ 2) / ((b : ℝ) ^ 2 - 2 * (pellX d 1 : ℝ) * (b : ℝ) + 1) := by
    field_simp [hbpos.ne', hden.ne']
  rw [hsum, hlhs] at hgf; rw [eq_div_iff hden.ne']
  have hmul := congrArg (· * ((b : ℝ) ^ 2 - 2 * (pellX d 1 : ℝ) * (b : ℝ) + 1)) hgf
  rw [div_mul_cancel₀ _ hden.ne'] at hmul; linarith

/-- For `b > 2 * X_1`, the condition `T_1 < 1` is equivalent to the quadratic inequality
`b ^ 2 - (2 * X_1 ^ 2 + 2 * X_1 - 1) * b + (X_1 + 1) > 0`. -/
theorem pellTailX_one_lt_one_iff {b : ℕ} (hb : 2 * pellX d 1 < b) :
    pellTailX d b 1 < 1 ↔
      (0 : ℤ) < (b : ℤ) ^ 2 - (2 * (pellX d 1 : ℤ) ^ 2 + 2 * (pellX d 1 : ℤ) - 1) * (b : ℤ) +
        ((pellX d 1 : ℤ) + 1) := by
  rw [pellTailX_one_eq hd hns hb, div_lt_one (denom_one_pos hb)]
  constructor <;> intro h
  · exact_mod_cast (by linarith : (0 : ℝ) < (b : ℝ) ^ 2 -
      (2 * (pellX d 1 : ℝ) ^ 2 + 2 * (pellX d 1 : ℝ) - 1) * (b : ℝ) + ((pellX d 1 : ℝ) + 1))
  · have : (0 : ℝ) < (b : ℝ) ^ 2 - (2 * (pellX d 1 : ℝ) ^ 2 + 2 * (pellX d 1 : ℝ) - 1) * (b : ℝ) +
      ((pellX d 1 : ℝ) + 1) := by exact_mod_cast h
    linarith

private theorem two_mul_lt_pow_of_le {b n : ℕ} (hb : leastBase (pellX d 1) ≤ b) (hn : 1 ≤ n) :
    2 * pellX d 1 < b ^ n := by
  have hx1 := two_le_pellX_one hd hns
  have hlt := two_mul_lt_leastBase hx1
  have hble : b ≤ b ^ n := Nat.le_self_pow (by omega) b
  omega

private theorem leastBase_pow_gt_two_mul_pow_add {n : ℕ} (hn : 2 ≤ n) :
    (2 * pellX d 1) ^ (n + 1) + 2 * pellX d 1 < leastBase (pellX d 1) ^ n := by
  set a := pellX d 1
  have ha : 2 ≤ a := two_le_pellX_one hd hns
  have h2a_b0 : 2 * a < leastBase a := two_mul_lt_leastBase ha
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  induction k with
  | zero =>
    change (2 * a) ^ 3 + 2 * a < leastBase a ^ 2
    have hb0 : (leastBase a : ℤ) = 2 * (a : ℤ) ^ 2 + 2 * (a : ℤ) - 1 := by
      rw [leastBase_def, Int.natCast_sub (one_le_two_mul_mul_succ (by omega))]; push_cast; ring
    have haZ : (2 : ℤ) ≤ (a : ℤ) := by exact_mod_cast ha
    have hdiff : (leastBase a : ℤ) ^ 2 - ((2 * (a : ℤ)) ^ 3 + 2 * (a : ℤ)) =
        4 * (a : ℤ) ^ 4 - 6 * (a : ℤ) + 1 := by rw [hb0]; ring
    have hpos : (0 : ℤ) < 4 * (a : ℤ) ^ 4 - 6 * (a : ℤ) + 1 := by nlinarith
    exact_mod_cast (by linarith : (2 * (a : ℤ)) ^ 3 + 2 * (a : ℤ) < (leastBase a : ℤ) ^ 2)
  | succ k ih =>
    have hih := ih (by omega)
    have hsq : 2 * a < 4 * a ^ 2 := by nlinarith
    calc (2 * a) ^ (k + 2 + 1 + 1) + 2 * a
        < (2 * a) ^ (k + 2 + 1 + 1) + 4 * a ^ 2 := by omega
      _ = 2 * a * ((2 * a) ^ (k + 2 + 1) + 2 * a) := by rw [pow_succ']; ring
      _ ≤ leastBase a * ((2 * a) ^ (k + 2 + 1) + 2 * a) := Nat.mul_le_mul_right _ h2a_b0.le
      _ < leastBase a * leastBase a ^ (k + 2) := Nat.mul_lt_mul_of_pos_left hih (by omega)
      _ = leastBase a ^ (k + 2 + 1) := by rw [pow_succ' (leastBase a) (k + 2)]

/-- For nonsquare `d ≥ 2`, `leastBase (pellX d 1) ≤ b`, and `n ≥ 1`, the extraction denominator
`b ^ (2 * n) - 2 * X_1 * b ^ n + 1` is strictly positive in `ℤ`. -/
theorem pellGen_denom_pos {b n : ℕ} (hb : leastBase (pellX d 1) ≤ b) (hn : 1 ≤ n) :
    0 < ((b : ℤ) ^ (2 * n) - 2 * (pellX d 1 : ℤ) * (b : ℤ) ^ n + 1) := by
  have hlt : (2 * (pellX d 1 : ℤ)) < (b : ℤ) ^ n := by
    exact_mod_cast two_mul_lt_pow_of_le hd hns hb hn
  have heq : (b : ℤ) ^ (2 * n) = (b : ℤ) ^ n * (b : ℤ) ^ n := by rw [two_mul, pow_add]
  nlinarith

private theorem pellTailX_lt_one_of_le {b n : ℕ} (hb : leastBase (pellX d 1) ≤ b) (hn : 1 ≤ n) :
    pellTailX d (b ^ n) n < 1 := by
  set a := pellX d 1
  have ha : 2 ≤ a := two_le_pellX_one hd hns
  rcases eq_or_lt_of_le hn with rfl | hn2
  · have hb1 : 2 * pellX d 1 < b := by
      simpa only [pow_one] using two_mul_lt_pow_of_le hd hns hb le_rfl
    rw [pow_one, pellTailX_one_lt_one_iff hd hns hb1]
    have hcoeff : 2 * (a : ℤ) ^ 2 + 2 * (a : ℤ) - 1 = (leastBase a : ℤ) := by
      rw [leastBase_def, Int.natCast_sub (one_le_two_mul_mul_succ (by omega))]; push_cast; ring
    have hbZ : (leastBase a : ℤ) ≤ (b : ℤ) := by exact_mod_cast hb
    have hb0_pos : (0 : ℤ) ≤ (b : ℤ) := by positivity
    rw [hcoeff, show (b : ℤ) ^ 2 - (leastBase a : ℤ) * (b : ℤ) + ((a : ℤ) + 1) =
        (b : ℤ) * ((b : ℤ) - (leastBase a : ℤ)) + ((a : ℤ) + 1) by ring]
    nlinarith
  · have hpow_gt : (2 * a) ^ (n + 1) + 2 * a < b ^ n :=
      (leastBase_pow_gt_two_mul_pow_add hd hns hn2).trans_le (Nat.pow_le_pow_left hb n)
    have hbn_gt : 2 * a < b ^ n := by omega
    have hbn_pos : (0 : ℝ) < (b : ℝ) ^ n := by exact_mod_cast (by omega : 0 < b ^ n)
    let r : ℝ := (2 * (a : ℝ)) * ((b : ℝ) ^ n)⁻¹
    have hr1 : r < 1 := by
      rw [show r = (2 * (a : ℝ)) / ((b : ℝ) ^ n) by ring, div_lt_one hbn_pos]; exact_mod_cast hbn_gt
    have hg_sum : Summable (fun i : ℕ ↦ (2 * (a : ℝ)) ^ n * r ^ (i + 1)) :=
      ((summable_geometric_of_lt_one (by positivity) hr1).mul_left r).congr
        (fun i ↦ by rw [pow_succ']) |>.mul_left _
    have hpow_cast : ((b ^ n : ℕ) : ℝ) = (b : ℝ) ^ n := by push_cast; rfl
    have hlt_geom : pellTailX d (b ^ n) n < ∑' i : ℕ, (2 * (a : ℝ)) ^ n * r ^ (i + 1) := by
      rw [pellTailX_def]
      refine hg_sum.tsum_lt_tsum_of_nonneg (i := 0) (fun _ ↦ by positivity) (fun i ↦ ?_) ?_
      · rw [hpow_cast, ← show (2 * (a : ℝ)) ^ (n + (i + 1)) * ((b : ℝ) ^ n)⁻¹ ^ (i + 1) =
            (2 * (a : ℝ)) ^ n * r ^ (i + 1) by rw [pow_add, mul_assoc, ← mul_pow]]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast pellX_le_two_mul_pow hd hns _)
          (by positivity)
      · rw [hpow_cast, ← show (2 * (a : ℝ)) ^ (n + (0 + 1)) * ((b : ℝ) ^ n)⁻¹ ^ (0 + 1) =
            (2 * (a : ℝ)) ^ n * r ^ (0 + 1) by rw [pow_add, mul_assoc, ← mul_pow]]
        exact mul_lt_mul_of_pos_right (by exact_mod_cast pellX_lt_two_mul_pow hd hns (by omega))
          (pow_pos (inv_pos.mpr hbn_pos) 1)
    have hden : 0 < (b : ℝ) ^ n - 2 * (a : ℝ) := by
      have : 2 * (a : ℝ) < (b : ℝ) ^ n := by exact_mod_cast hbn_gt
      linarith
    have hgeom_val : ∑' i : ℕ, (2 * (a : ℝ)) ^ n * r ^ (i + 1) =
        (2 * (a : ℝ)) ^ (n + 1) / ((b : ℝ) ^ n - 2 * (a : ℝ)) := by
      have h1 : ∑' i : ℕ, (2 * (a : ℝ)) ^ n * r ^ (i + 1) =
          ((2 * (a : ℝ)) ^ n * r) * ∑' i : ℕ, r ^ i := by
        rw [← (summable_geometric_of_lt_one (by positivity) hr1).tsum_mul_left]
        exact tsum_congr fun i ↦ by rw [pow_succ']; ring
      rw [h1, tsum_geometric_of_lt_one (by positivity) hr1]
      dsimp [r]; rw [pow_succ]; field_simp [hbn_pos.ne', hden.ne']
    have hfrac_lt : (2 * (a : ℝ)) ^ (n + 1) / ((b : ℝ) ^ n - 2 * (a : ℝ)) < 1 := by
      rw [div_lt_one hden]
      have : (2 * (a : ℝ)) ^ (n + 1) + 2 * (a : ℝ) < (b : ℝ) ^ n := by exact_mod_cast hpow_gt
      linarith
    exact hlt_geom.trans (hgeom_val ▸ hfrac_lt)

private theorem pellX_lt_pow_of_le {b n : ℕ} (hb : leastBase (pellX d 1) ≤ b) (hn : 1 ≤ n) :
    pellX d n < b ^ n := by
  rcases eq_or_lt_of_le hn with rfl | hn2
  · rw [pow_one]; have := two_mul_lt_leastBase (two_le_pellX_one hd hns); omega
  · have h1 := pellX_lt_two_mul_pow hd hns hn
    have h2 : (2 * pellX d 1) ^ n < (2 * pellX d 1) ^ (n + 1) :=
      Nat.pow_lt_pow_right (by have := two_le_pellX_one hd hns; omega) (Nat.lt_succ_self n)
    have h3 : (2 * pellX d 1) ^ (n + 1) + 2 * pellX d 1 < b ^ n :=
      (leastBase_pow_gt_two_mul_pow_add hd hns hn2).trans_le (Nat.pow_le_pow_left hb n)
    omega

/-- For nonsquare `d ≥ 2`, `leastBase (pellX d 1) ≤ b`, and `1 ≤ n`, the `x`-extraction
formula returns `pellX d n`. -/
theorem pellGenXFormula_eq_of_le {b n : ℕ} (hb : leastBase (pellX d 1) ≤ b) (hn : 1 ≤ n) :
    pellGenXFormula (pellX d 1) b n = pellX d n :=
  pellGenXFormula_eq_of_lt hd hns (two_mul_lt_pow_of_le hd hns hb hn)
    (pellX_lt_pow_of_le hd hns hb hn) (pellTailX_lt_one_of_le hd hns hb hn)

/-- For nonsquare `d ≥ 2`, `leastBase (pellX d 1) ≤ b`, and `1 ≤ n`, the `y`-extraction
formula returns `pellY d n`. -/
theorem pellGenYFormula_eq_of_le {b n : ℕ} (hb : leastBase (pellX d 1) ≤ b) (hn : 1 ≤ n) :
    pellGenYFormula (pellX d 1) (pellY d 1) b n = pellY d n :=
  pellGenYFormula_eq_of_lt hd hns (two_mul_lt_pow_of_le hd hns hb hn)
    ((pellY_lt_pellX hd hns n).trans (pellX_lt_pow_of_le hd hns hb hn))
    ((pellTailY_lt_pellTailX hd hns (two_mul_lt_pow_of_le hd hns hb hn) n).trans
      (pellTailX_lt_one_of_le hd hns hb hn))

/-- Sufficiency direction of the least-base theorem: every `b ≥ leastBase (pellX d 1)` is an
admissible common base for nonsquare `d ≥ 2`. -/
theorem isAdmissibleBase_of_le {b : ℕ} (hb : leastBase (pellX d 1) ≤ b) :
    IsAdmissibleBase d b := fun _ hn ↦
  ⟨pellGen_denom_pos hd hns hb hn, pellGenXFormula_eq_of_le hd hns hb hn,
    pellGenYFormula_eq_of_le hd hns hb hn⟩

omit hd hns in
private theorem dvd_of_add_mod_eq {a t b : ℕ} (_ha : a < b) (hmod : (b + a + t) % b = a) :
    b ∣ t := by
  rw [add_assoc, Nat.add_mod_left] at hmod
  have hdiv : a + t = b * ((a + t) / b) + a := by
    conv_lhs => rw [← Nat.div_add_mod (a + t) b, hmod]
  exact ⟨(a + t) / b, by omega⟩

omit hd hns in
private theorem dvd_of_add_mod_eq' {y u b : ℕ} (_hy : y < b) (hmod : (y + u) % b = y) :
    b ∣ u := by
  have hdiv : y + u = b * ((y + u) / b) + y := by
    conv_lhs => rw [← Nat.div_add_mod (y + u) b, hmod]
  exact ⟨(y + u) / b, by omega⟩

/-- Necessity direction of the least-base theorem: for every `2 * X_1 ≤ b < leastBase X_1`,
the extraction pair fails already at `n = 1`. -/
theorem pellGen_pair_ne_of_le_lt {b : ℕ} (hlo : 2 * pellX d 1 ≤ b)
    (hhi : b < leastBase (pellX d 1)) :
    ¬ (pellGenXFormula (pellX d 1) b 1 = pellX d 1 ∧
      pellGenYFormula (pellX d 1) (pellY d 1) b 1 = pellY d 1) := by
  set a := pellX d 1
  set y := pellY d 1
  have ha : 2 ≤ a := two_le_pellX_one hd hns
  have hy1 : 1 ≤ y := one_le_pellY_one hd hns
  have hya : y < a := pellY_lt_pellX hd hns 1
  rcases eq_or_lt_of_le hlo with rfl | hgt
  · rintro ⟨hx, -⟩
    change pellGenXFormula a (2 * a) 1 = a at hx
    rw [pellGenXFormula_def] at hx
    have hnum : (2 * a) ^ (1 ^ 2 + 2 * 1) - a * (2 * a) ^ (1 ^ 2 + 1) = (2 * a) * (2 * a ^ 2) := by
      rw [show (2 * a) ^ (1 ^ 2 + 2 * 1) = 4 * a ^ 3 + 4 * a ^ 3 by ring,
        show a * (2 * a) ^ (1 ^ 2 + 1) = 4 * a ^ 3 by ring, Nat.add_sub_cancel]; ring
    have hden : (2 * a) ^ (2 * 1) - 2 * a * (2 * a) ^ 1 + 1 = 1 := by
      rw [show (2 * a) ^ (2 * 1) = 4 * a ^ 2 by ring,
        show 2 * a * (2 * a) ^ 1 = 4 * a ^ 2 by ring, Nat.sub_self, zero_add]
    rw [hnum, hden, Nat.div_one, pow_one, Nat.mul_mod_right] at hx; omega
  · rintro ⟨hx, hy⟩
    change pellGenXFormula a b 1 = a at hx
    change pellGenYFormula a y b 1 = y at hy
    have hb1 : 2 * a < b ^ 1 := by simpa only [pow_one] using hgt
    have hfx := pellGenX_div_eq_sum_add_floor hd hns hb1
    have hfy := pellGenY_div_eq_sum_add_floor hd hns hb1
    have hsumx : ∑ j ∈ Finset.range 2, pellX d j * (b ^ 1) ^ (1 - j) = b + a := by
      rw [Finset.sum_range_succ, Finset.sum_range_one, pellX_zero]; simp [a]
    have hsumy : ∑ j ∈ Finset.range 2, pellY d j * (b ^ 1) ^ (1 - j) = y := by
      rw [Finset.sum_range_succ, Finset.sum_range_one, pellY_zero]; simp [y]
    rw [pellGenXFormula_def, hfx, hsumx, pow_one] at hx
    rw [pellGenYFormula_def, hfy, hsumy, pow_one] at hy
    obtain ⟨k, hk⟩ := dvd_of_add_mod_eq (by omega : a < b) hx
    obtain ⟨l, hl⟩ := dvd_of_add_mod_eq' (by omega : y < b) hy
    rw [mul_comm b k] at hk; rw [mul_comm b l] at hl
    set s_b : ℤ := (b : ℤ) - 2 * (a : ℤ)
    set D_b : ℤ := (b : ℤ) * s_b + 1
    have hsb_pos : 1 ≤ s_b := by dsimp [s_b]; omega
    have hDb_eq : (b : ℝ) ^ 2 - 2 * (a : ℝ) * (b : ℝ) + 1 = (D_b : ℝ) := by
      dsimp [D_b, s_b]; push_cast; ring
    have hDb_pos : (0 : ℤ) < D_b := by dsimp [D_b]; nlinarith
    have hT := pellTailX_one_eq hd hns hgt
    have hU := pellTailY_one_eq hd hns hgt
    rw [hDb_eq] at hT hU
    have hT_fl : ((k * b : ℕ) : ℝ) ≤ pellTailX d b 1 ∧ pellTailX d b 1 < ((k * b + 1 : ℕ) : ℝ) := by
      have h1 := Nat.floor_le (pellTailX_nonneg (d := d) b 1)
      have h2 := Nat.lt_floor_add_one (pellTailX d b 1)
      rw [hk] at h1 h2; exact ⟨h1, by push_cast at h2 ⊢; linarith⟩
    have hU_fl : ((l * b : ℕ) : ℝ) ≤ pellTailY d b 1 ∧ pellTailY d b 1 < ((l * b + 1 : ℕ) : ℝ) := by
      have h1 := Nat.floor_le (pellTailY_nonneg (d := d) b 1)
      have h2 := Nat.lt_floor_add_one (pellTailY d b 1)
      rw [hl] at h1 h2; exact ⟨h1, by push_cast at h2 ⊢; linarith⟩
    have hDb_posR : (0 : ℝ) < (D_b : ℝ) := by exact_mod_cast hDb_pos
    have hmul_div_bounds : ∀ (m : ℕ) (num : ℤ) {val : ℝ},
        ((m * b : ℕ) : ℝ) ≤ val → val < ((m * b + 1 : ℕ) : ℝ) → val = (num : ℝ) / (D_b : ℝ) →
        (m : ℤ) * (b : ℤ) * D_b ≤ num ∧ num < ((m : ℤ) * (b : ℤ) + 1) * D_b := by
      intro m num val hfl1 hfl2 hval
      have hmul : val * (D_b : ℝ) = (num : ℝ) := by rw [hval, div_mul_cancel₀ _ hDb_posR.ne']
      exact ⟨by exact_mod_cast (mul_le_mul_of_nonneg_right hfl1 hDb_posR.le).trans_eq hmul,
        by exact_mod_cast hmul.symm.trans_lt (mul_lt_mul_of_pos_right hfl2 hDb_posR)⟩
    have hT_int := hmul_div_bounds k ((b : ℤ) * (2 * (a : ℤ) ^ 2 - 1) - (a : ℤ))
      hT_fl.1 hT_fl.2 (by rw [hT]; push_cast; rfl)
    have hU_int := hmul_div_bounds l ((y : ℤ) * (2 * (a : ℤ) * (b : ℤ) - 1))
      hU_fl.1 hU_fl.2 (by rw [hU]; push_cast; rfl)
    set H_b : ℤ := 2 * (a : ℤ) ^ 2 - 1 - (k : ℤ) * D_b
    set J_b : ℤ := 2 * (a : ℤ) * (y : ℤ) - (l : ℤ) * D_b
    have hb_posZ : (0 : ℤ) < (b : ℤ) := by omega
    have hHb_lo : 1 ≤ H_b := by
      have hbH : (a : ℤ) ≤ (b : ℤ) * H_b := by dsimp [H_b]; linarith [hT_int.1]
      by_contra hlt; have := mul_nonpos_of_nonneg_of_nonpos hb_posZ.le (by omega : H_b ≤ 0); omega
    have hHb_hi : H_b ≤ s_b := Int.lt_add_one_iff.mp (lt_of_mul_lt_mul_left
      (by dsimp [H_b, D_b]; linarith [hT_int.2] : (b : ℤ) * H_b < (b : ℤ) * (s_b + 1)) hb_posZ.le)
    have hJb_lo : 1 ≤ J_b := by
      have hbJ : (y : ℤ) ≤ (b : ℤ) * J_b := by dsimp [J_b]; linarith [hU_int.1]
      by_contra hlt; have := mul_nonpos_of_nonneg_of_nonpos hb_posZ.le (by omega : J_b ≤ 0); omega
    have hJb_hi : J_b ≤ s_b := Int.lt_add_one_iff.mp (lt_of_mul_lt_mul_left
      (by have : (y : ℤ) + 1 ≤ (a : ℤ) := by omega
          dsimp [J_b, D_b]; linarith [hU_int.2] : (b : ℤ) * J_b < (b : ℤ) * (s_b + 1)) hb_posZ.le)
    have haZ : (2 : ℤ) ≤ (a : ℤ) := by exact_mod_cast ha
    have habZ : (a : ℤ) < (b : ℤ) := by omega
    have hcomb_lo : -D_b < (y : ℤ) * H_b - (a : ℤ) * J_b + (y : ℤ) := by
      have h1 := mul_le_mul_of_nonneg_left hHb_lo (by omega : (0 : ℤ) ≤ y)
      have h2 := mul_le_mul_of_nonneg_left hJb_hi (by omega : (0 : ℤ) ≤ a)
      have h3 := mul_lt_mul_of_pos_right habZ (by omega : (0 : ℤ) < s_b)
      dsimp [D_b]; linarith
    have hcomb_hi : (y : ℤ) * H_b - (a : ℤ) * J_b + (y : ℤ) < D_b := by
      have h1 := mul_le_mul_of_nonneg_left hHb_hi (by omega : (0 : ℤ) ≤ y)
      have h2 := mul_le_mul_of_nonneg_left hJb_lo (by omega : (0 : ℤ) ≤ a)
      have h3 := mul_le_mul_of_nonneg_right (by omega : (y : ℤ) ≤ a - 1) (by omega : 0 ≤ s_b + 1)
      have h4 := mul_lt_mul_of_pos_right habZ (by omega : (0 : ℤ) < s_b)
      dsimp [D_b]; linarith
    have hq_zero : (a : ℤ) * (l : ℤ) - (y : ℤ) * (k : ℤ) = 0 := by
      have hcomb : (y : ℤ) * H_b - (a : ℤ) * J_b + (y : ℤ) =
          ((a : ℤ) * (l : ℤ) - (y : ℤ) * (k : ℤ)) * D_b := by dsimp [H_b, J_b]; ring
      rw [hcomb] at hcomb_lo hcomb_hi; set q := (a : ℤ) * (l : ℤ) - (y : ℤ) * (k : ℤ)
      by_contra hne
      rcases lt_or_gt_of_ne hne with hneg | hpos
      · have := mul_le_mul_of_nonneg_right (by omega : q ≤ -1) hDb_pos.le; linarith
      · have := mul_le_mul_of_nonneg_right (by omega : 1 ≤ q) hDb_pos.le; linarith
    have ha_dvd_k : a ∣ k := (pellX_coprime_pellY hd hns).dvd_of_dvd_mul_left
      ⟨l, (by exact_mod_cast (sub_eq_zero.mp hq_zero) : a * l = y * k).symm⟩
    have hk_lt_a : k < a := by
      have hkDb : (k : ℤ) * D_b < 2 * (a : ℤ) ^ 2 := lt_of_mul_lt_mul_left
        (by linarith [hT_int.1] : (b : ℤ) * ((k : ℤ) * D_b) < (b : ℤ) * (2 * (a : ℤ) ^ 2))
        hb_posZ.le
      have hDb_gt : 2 * (a : ℤ) < D_b := by
        have : 2 * (a : ℤ) < (b : ℤ) := by exact_mod_cast hgt
        have := le_mul_of_one_le_right hb_posZ.le hsb_pos; dsimp [D_b]; linarith
      have hk2a := mul_le_mul_of_nonneg_left hDb_gt.le (Int.natCast_nonneg k)
      exact_mod_cast lt_of_mul_lt_mul_left
        (by nlinarith only [hkDb, hk2a] : (2 * (a : ℤ)) * (k : ℤ) < (2 * (a : ℤ)) * (a : ℤ))
        (by omega : (0 : ℤ) ≤ 2 * (a : ℤ))
    have hk0 : k = 0 := Nat.eq_zero_of_dvd_of_lt ha_dvd_k hk_lt_a
    have hf_pos := (pellTailX_one_lt_one_iff hd hns hgt).mp
      (Nat.floor_eq_zero.mp (by rw [hk, hk0, zero_mul]))
    have hb0 : (leastBase a : ℤ) = 2 * (a : ℤ) ^ 2 + 2 * (a : ℤ) - 1 := by
      rw [leastBase_def, Int.natCast_sub (one_le_two_mul_mul_succ (by omega))]; push_cast; ring
    have hb_ge1 : (1 : ℤ) ≤ (b : ℤ) := by omega
    have hb_le : (b : ℤ) ≤ (leastBase a : ℤ) - 1 := by omega
    rw [show (b : ℤ) ^ 2 - (2 * (a : ℤ) ^ 2 + 2 * (a : ℤ) - 1) * (b : ℤ) + ((a : ℤ) + 1) =
        ((b : ℤ) - 1) * ((b : ℤ) - ((leastBase a : ℤ) - 1)) +
          (3 - (a : ℤ) - 2 * (a : ℤ) ^ 2) by rw [hb0]; ring] at hf_pos
    have hnonpos1 := mul_nonpos_of_nonneg_of_nonpos (by linarith : 0 ≤ (b : ℤ) - 1)
      (by linarith : (b : ℤ) - ((leastBase a : ℤ) - 1) ≤ 0)
    have hneg2 : 3 - (a : ℤ) - 2 * (a : ℤ) ^ 2 < 0 := by nlinarith only [haZ]
    linarith

/-- For `1 ≤ b < 2 * pellX d 1`, the integer denominator at `n = 1` is strictly negative. -/
theorem pellGen_denom_neg_at_one {b : ℕ} (hlo : 1 ≤ b) (hhi : b < 2 * pellX d 1) :
    ((b : ℤ) ^ (2 * 1) - 2 * (pellX d 1 : ℤ) * (b : ℤ) ^ 1 + 1) < 0 := by
  have ha : (2 : ℤ) ≤ (pellX d 1 : ℤ) := by exact_mod_cast two_le_pellX_one hd hns
  have hb2 : (b : ℤ) ≤ 2 * (pellX d 1 : ℤ) - 1 := by omega
  rcases eq_or_lt_of_le hlo with rfl | hb_gt
  · norm_num; linarith
  · have hb_ge2 : (2 : ℤ) ≤ (b : ℤ) := by exact_mod_cast hb_gt
    rw [show (b : ℤ) ^ (2 * 1) - 2 * (pellX d 1 : ℤ) * (b : ℤ) ^ 1 + 1 =
        (b : ℤ) * ((b : ℤ) - 2 * (pellX d 1 : ℤ)) + 1 by ring]
    nlinarith

/-- At `b = 0` and `n = 1`, the `y`-extraction formula evaluates to `0`, which differs from
`pellY d 1`. -/
theorem pellGenYFormula_zero_one_ne :
    pellGenYFormula (pellX d 1) (pellY d 1) 0 1 = 0 ∧
      pellGenYFormula (pellX d 1) (pellY d 1) 0 1 ≠ pellY d 1 := by
    have hval : pellGenYFormula (pellX d 1) (pellY d 1) 0 1 = 0 := by
      rw [pellGenYFormula_def]; simp
    have hy1 := one_le_pellY_one hd hns
    exact ⟨hval, by omega⟩

/-- Every base `b < leastBase (pellX d 1)` fails `IsAdmissibleBase d b`. -/
theorem not_isAdmissibleBase_of_lt {b : ℕ} (hhi : b < leastBase (pellX d 1)) :
    ¬ IsAdmissibleBase d b := by
  rintro hadm
  obtain ⟨hden, hx, hy⟩ := hadm 1 le_rfl
  rcases eq_or_ne b 0 with rfl | hb0
  · exact (pellGenYFormula_zero_one_ne hd hns).2 hy
  · by_cases hlt : b < 2 * pellX d 1
    · have := pellGen_denom_neg_at_one hd hns (Nat.one_le_iff_ne_zero.mpr hb0) hlt; omega
    · exact pellGen_pair_ne_of_le_lt hd hns (Nat.le_of_not_lt hlt) hhi ⟨hx, hy⟩

/-- Exact characterization of admissible common bases for nonsquare `d ≥ 2`:
`IsAdmissibleBase d b ↔ leastBase (pellX d 1) ≤ b`. -/
theorem isAdmissibleBase_iff {b : ℕ} :
    IsAdmissibleBase d b ↔ leastBase (pellX d 1) ≤ b :=
  ⟨fun h ↦ Nat.le_of_not_lt fun hlt ↦ not_isAdmissibleBase_of_lt hd hns hlt h,
    isAdmissibleBase_of_le hd hns⟩

/-- `leastBase (pellX d 1)` is the least element of `{b | IsAdmissibleBase d b}`. -/
theorem isLeast_admissibleBase :
    IsLeast {b | IsAdmissibleBase d b} (leastBase (pellX d 1)) :=
  ⟨isAdmissibleBase_of_le hd hns le_rfl, fun _ hb ↦ (isAdmissibleBase_iff hd hns).mp hb⟩

omit hd hns in
/-- Concrete example at `d = 7`: `leastBase (pellX 7 1) = 143`. -/
theorem leastBase_pellX_seven_one : leastBase (pellX 7 1) = 143 := by
  rw [pellX_seven_one, leastBase_def]

omit hd hns in
/-- Concrete example at `d = 7`, `b = 143`, `n = 1`: both extraction formulas return `(8, 3)`. -/
theorem pellGenFormula_seven_base_143 :
    (pellGenXFormula 8 143 1, pellGenYFormula 8 3 143 1) = (8, 3) := by
  rw [pellGenXFormula_def, pellGenYFormula_def]; norm_num

omit hd hns in
/-- Concrete example at `d = 7`, `b = 142`, `n = 1`: the `x`-formula returns `9` (excess tail). -/
theorem pellGenXFormula_eight_142_one : pellGenXFormula 8 142 1 = 9 := by
  rw [pellGenXFormula_def]; norm_num

end GeneralBase

/-! ### Straight-line program G1–G5 and intermediate bit-length bounds -/

/-- The `21`-operation straight-line program G1–G5 taking `(X₁, Y₁, n)` (registers `0`, `1`, `2`)
and producing `(X_n, Y_n)` in output registers `20` and `23`. -/
def generalSolProg : ArithSLP 3 21 :=
  ArithSLP.nil
    -- G1 (4 ops): registers 3..6
    |>.step .add (.reg ⟨0, by decide⟩) (.const 1)
    |>.step .mul (.reg ⟨0, by decide⟩) (.reg ⟨3, by decide⟩)
    |>.step .mul (.const 2) (.reg ⟨4, by decide⟩)
    |>.step .tsub (.reg ⟨5, by decide⟩) (.const 1)
    -- G2 (6 ops): registers 7..12
    |>.step .pow (.reg ⟨6, by decide⟩) (.reg ⟨2, by decide⟩)
    |>.step .mul (.reg ⟨7, by decide⟩) (.reg ⟨7, by decide⟩)
    |>.step .mul (.reg ⟨2, by decide⟩) (.reg ⟨2, by decide⟩)
    |>.step .add (.reg ⟨9, by decide⟩) (.reg ⟨2, by decide⟩)
    |>.step .pow (.reg ⟨6, by decide⟩) (.reg ⟨10, by decide⟩)
    |>.step .mul (.reg ⟨11, by decide⟩) (.reg ⟨7, by decide⟩)
    -- G3 (4 ops): registers 13..16
    |>.step .mul (.reg ⟨0, by decide⟩) (.reg ⟨7, by decide⟩)
    |>.step .mul (.const 2) (.reg ⟨13, by decide⟩)
    |>.step .tsub (.reg ⟨8, by decide⟩) (.reg ⟨14, by decide⟩)
    |>.step .add (.reg ⟨15, by decide⟩) (.const 1)
    -- G4 (4 ops): registers 17..20
    |>.step .mul (.reg ⟨0, by decide⟩) (.reg ⟨11, by decide⟩)
    |>.step .tsub (.reg ⟨12, by decide⟩) (.reg ⟨17, by decide⟩)
    |>.step .div (.reg ⟨18, by decide⟩) (.reg ⟨16, by decide⟩)
    |>.step .mod (.reg ⟨19, by decide⟩) (.reg ⟨7, by decide⟩)
    -- G5 (3 ops): registers 21..23
    |>.step .mul (.reg ⟨1, by decide⟩) (.reg ⟨11, by decide⟩)
    |>.step .div (.reg ⟨21, by decide⟩) (.reg ⟨16, by decide⟩)
    |>.step .mod (.reg ⟨22, by decide⟩) (.reg ⟨7, by decide⟩)

/-- Definitional unfolding of `generalSolProg`. -/
theorem generalSolProg_def :
    generalSolProg =
      (ArithSLP.nil
        |>.step .add (.reg ⟨0, by decide⟩) (.const 1)
        |>.step .mul (.reg ⟨0, by decide⟩) (.reg ⟨3, by decide⟩)
        |>.step .mul (.const 2) (.reg ⟨4, by decide⟩)
        |>.step .tsub (.reg ⟨5, by decide⟩) (.const 1)
        |>.step .pow (.reg ⟨6, by decide⟩) (.reg ⟨2, by decide⟩)
        |>.step .mul (.reg ⟨7, by decide⟩) (.reg ⟨7, by decide⟩)
        |>.step .mul (.reg ⟨2, by decide⟩) (.reg ⟨2, by decide⟩)
        |>.step .add (.reg ⟨9, by decide⟩) (.reg ⟨2, by decide⟩)
        |>.step .pow (.reg ⟨6, by decide⟩) (.reg ⟨10, by decide⟩)
        |>.step .mul (.reg ⟨11, by decide⟩) (.reg ⟨7, by decide⟩)
        |>.step .mul (.reg ⟨0, by decide⟩) (.reg ⟨7, by decide⟩)
        |>.step .mul (.const 2) (.reg ⟨13, by decide⟩)
        |>.step .tsub (.reg ⟨8, by decide⟩) (.reg ⟨14, by decide⟩)
        |>.step .add (.reg ⟨15, by decide⟩) (.const 1)
        |>.step .mul (.reg ⟨0, by decide⟩) (.reg ⟨11, by decide⟩)
        |>.step .tsub (.reg ⟨12, by decide⟩) (.reg ⟨17, by decide⟩)
        |>.step .div (.reg ⟨18, by decide⟩) (.reg ⟨16, by decide⟩)
        |>.step .mod (.reg ⟨19, by decide⟩) (.reg ⟨7, by decide⟩)
        |>.step .mul (.reg ⟨1, by decide⟩) (.reg ⟨11, by decide⟩)
        |>.step .div (.reg ⟨21, by decide⟩) (.reg ⟨16, by decide⟩)
        |>.step .mod (.reg ⟨22, by decide⟩) (.reg ⟨7, by decide⟩)) := rfl

section ProgVerification

private def gp0 : ArithSLP 3 0 := ArithSLP.nil
private def gp1 : ArithSLP 3 1 := gp0.step .add (.reg ⟨0, by decide⟩) (.const 1)
private def gp2 : ArithSLP 3 2 := gp1.step .mul (.reg ⟨0, by decide⟩) (.reg ⟨3, by decide⟩)
private def gp3 : ArithSLP 3 3 := gp2.step .mul (.const 2) (.reg ⟨4, by decide⟩)
private def gp4 : ArithSLP 3 4 := gp3.step .tsub (.reg ⟨5, by decide⟩) (.const 1)
private def gp5 : ArithSLP 3 5 := gp4.step .pow (.reg ⟨6, by decide⟩) (.reg ⟨2, by decide⟩)
private def gp6 : ArithSLP 3 6 := gp5.step .mul (.reg ⟨7, by decide⟩) (.reg ⟨7, by decide⟩)
private def gp7 : ArithSLP 3 7 := gp6.step .mul (.reg ⟨2, by decide⟩) (.reg ⟨2, by decide⟩)
private def gp8 : ArithSLP 3 8 := gp7.step .add (.reg ⟨9, by decide⟩) (.reg ⟨2, by decide⟩)
private def gp9 : ArithSLP 3 9 := gp8.step .pow (.reg ⟨6, by decide⟩) (.reg ⟨10, by decide⟩)
private def gp10 : ArithSLP 3 10 := gp9.step .mul (.reg ⟨11, by decide⟩) (.reg ⟨7, by decide⟩)
private def gp11 : ArithSLP 3 11 := gp10.step .mul (.reg ⟨0, by decide⟩) (.reg ⟨7, by decide⟩)
private def gp12 : ArithSLP 3 12 := gp11.step .mul (.const 2) (.reg ⟨13, by decide⟩)
private def gp13 : ArithSLP 3 13 := gp12.step .tsub (.reg ⟨8, by decide⟩) (.reg ⟨14, by decide⟩)
private def gp14 : ArithSLP 3 14 := gp13.step .add (.reg ⟨15, by decide⟩) (.const 1)
private def gp15 : ArithSLP 3 15 := gp14.step .mul (.reg ⟨0, by decide⟩) (.reg ⟨11, by decide⟩)
private def gp16 : ArithSLP 3 16 := gp15.step .tsub (.reg ⟨12, by decide⟩) (.reg ⟨17, by decide⟩)
private def gp17 : ArithSLP 3 17 := gp16.step .div (.reg ⟨18, by decide⟩) (.reg ⟨16, by decide⟩)
private def gp18 : ArithSLP 3 18 := gp17.step .mod (.reg ⟨19, by decide⟩) (.reg ⟨7, by decide⟩)
private def gp19 : ArithSLP 3 19 := gp18.step .mul (.reg ⟨1, by decide⟩) (.reg ⟨11, by decide⟩)
private def gp20 : ArithSLP 3 20 := gp19.step .div (.reg ⟨21, by decide⟩) (.reg ⟨16, by decide⟩)
private def gp21 : ArithSLP 3 21 := gp20.step .mod (.reg ⟨22, by decide⟩) (.reg ⟨7, by decide⟩)

private theorem generalSolProg_eq_gp21 : generalSolProg = gp21 := rfl

private theorem run_step_eq {k m : ℕ} (prog : ArithSLP k m) (op : ArithOp)
    (lhs rhs : Operand (k + m)) (inp : Fin k → ℕ) {i : ℕ} (hi : i = k + m)
    (hfin : i < k + (m + 1)) :
    (prog.step op lhs rhs).run inp ⟨i, hfin⟩ =
      op.eval (lhs.eval (prog.run inp)) (rhs.eval (prog.run inp)) := by
  subst hi
  rw [ArithSLP.step_eq_snoc, ArithSLP.run_snoc_self, ArithInstr.eval_def]

private theorem run_step_lt {k m : ℕ} (prog : ArithSLP k m) (op : ArithOp)
    (lhs rhs : Operand (k + m)) (inp : Fin k → ℕ) {i : ℕ} (hi : i < k + m)
    (hfin : i < k + (m + 1)) :
    (prog.step op lhs rhs).run inp ⟨i, hfin⟩ = prog.run inp ⟨i, hi⟩ := by
  rw [ArithSLP.step_eq_snoc, ArithSLP.run_snoc_of_lt _ _ _ hi]

private lemma run_inp0 {m : ℕ} (p : ArithSLP 3 m) (X₁ Y₁ n : ℕ) :
    p.run ![X₁, Y₁, n] ⟨0, by omega⟩ = X₁ := by
  rw [p.run_input ![X₁, Y₁, n] (by decide : 0 < 3)]; rfl

private lemma run_inp1 {m : ℕ} (p : ArithSLP 3 m) (X₁ Y₁ n : ℕ) :
    p.run ![X₁, Y₁, n] ⟨1, by omega⟩ = Y₁ := by
  rw [p.run_input ![X₁, Y₁, n] (by decide : 1 < 3)]; rfl

private lemma run_inp2 {m : ℕ} (p : ArithSLP 3 m) (X₁ Y₁ n : ℕ) :
    p.run ![X₁, Y₁, n] ⟨2, by omega⟩ = n := by
  rw [p.run_input ![X₁, Y₁, n] (by decide : 2 < 3)]; rfl

private lemma gp4_regs (X₁ Y₁ n : ℕ) :
    gp4.run ![X₁, Y₁, n] ⟨3, by decide⟩ = X₁ + 1 ∧
    gp4.run ![X₁, Y₁, n] ⟨4, by decide⟩ = X₁ * (X₁ + 1) ∧
    gp4.run ![X₁, Y₁, n] ⟨5, by decide⟩ = 2 * (X₁ * (X₁ + 1)) ∧
    gp4.run ![X₁, Y₁, n] ⟨6, by decide⟩ = leastBase X₁ := by
  have s3 : gp1.run ![X₁, Y₁, n] ⟨3, by decide⟩ = X₁ + 1 := by
    rw [gp1, run_step_eq _ _ _ _ _ rfl]
    simp only [Operand.eval_reg, Operand.eval_const, ArithOp.eval_add, run_inp0]
  have s4 : gp2.run ![X₁, Y₁, n] ⟨4, by decide⟩ = X₁ * (X₁ + 1) := by
    rw [gp2, run_step_eq _ _ _ _ _ rfl]
    simp only [Operand.eval_reg, ArithOp.eval_mul, run_inp0, s3]
  have s5 : gp3.run ![X₁, Y₁, n] ⟨5, by decide⟩ = 2 * (X₁ * (X₁ + 1)) := by
    rw [gp3, run_step_eq _ _ _ _ _ rfl]
    simp only [Operand.eval_const, Operand.eval_reg, ArithOp.eval_mul, s4]
  have s6 : gp4.run ![X₁, Y₁, n] ⟨6, by decide⟩ = leastBase X₁ := by
    rw [gp4, run_step_eq _ _ _ _ _ rfl]
    simp only [Operand.eval_reg, Operand.eval_const, ArithOp.eval_tsub, s5, leastBase_def]
    ring_nf
  refine ⟨?_, ?_, ?_, s6⟩
  · rw [gp4, run_step_lt _ _ _ _ _ (by decide), gp3, run_step_lt _ _ _ _ _ (by decide),
      gp2, run_step_lt _ _ _ _ _ (by decide), s3]
  · rw [gp4, run_step_lt _ _ _ _ _ (by decide), gp3, run_step_lt _ _ _ _ _ (by decide), s4]
  · rw [gp4, run_step_lt _ _ _ _ _ (by decide), s5]

private lemma gp10_regs (X₁ Y₁ n : ℕ) :
    (∀ {r : ℕ} (hr : r < 7) (hfin : r < 13),
      gp10.run ![X₁, Y₁, n] ⟨r, hfin⟩ = gp4.run ![X₁, Y₁, n] ⟨r, hr⟩) ∧
    gp10.run ![X₁, Y₁, n] ⟨7, by decide⟩ = (leastBase X₁) ^ n ∧
    gp10.run ![X₁, Y₁, n] ⟨8, by decide⟩ = (leastBase X₁) ^ (2 * n) ∧
    gp10.run ![X₁, Y₁, n] ⟨9, by decide⟩ = n ^ 2 ∧
    gp10.run ![X₁, Y₁, n] ⟨10, by decide⟩ = n ^ 2 + n ∧
    gp10.run ![X₁, Y₁, n] ⟨11, by decide⟩ = (leastBase X₁) ^ (n ^ 2 + n) ∧
    gp10.run ![X₁, Y₁, n] ⟨12, by decide⟩ = (leastBase X₁) ^ (n ^ 2 + 2 * n) := by
  obtain ⟨_, _, _, gp4_6⟩ := gp4_regs X₁ Y₁ n
  have s7 : gp5.run ![X₁, Y₁, n] ⟨7, by decide⟩ = (leastBase X₁) ^ n := by
    rw [gp5, run_step_eq _ _ _ _ _ rfl]
    simp only [Operand.eval_reg, ArithOp.eval_pow, gp4_6, run_inp2]
  have s8 : gp6.run ![X₁, Y₁, n] ⟨8, by decide⟩ = (leastBase X₁) ^ (2 * n) := by
    rw [gp6, run_step_eq _ _ _ _ _ rfl]
    simp only [Operand.eval_reg, ArithOp.eval_mul, s7, ← pow_add, ← two_mul]
  have s9 : gp7.run ![X₁, Y₁, n] ⟨9, by decide⟩ = n ^ 2 := by
    rw [gp7, run_step_eq _ _ _ _ _ rfl]
    simp only [Operand.eval_reg, ArithOp.eval_mul, run_inp2, sq]
  have s10 : gp8.run ![X₁, Y₁, n] ⟨10, by decide⟩ = n ^ 2 + n := by
    rw [gp8, run_step_eq _ _ _ _ _ rfl]
    simp only [Operand.eval_reg, ArithOp.eval_add, s9, run_inp2]
  have s11 : gp9.run ![X₁, Y₁, n] ⟨11, by decide⟩ = (leastBase X₁) ^ (n ^ 2 + n) := by
    have gp8_6 : gp8.run ![X₁, Y₁, n] ⟨6, by decide⟩ = leastBase X₁ := by
      simp only [gp8, gp7, gp6, gp5]
      (iterate 4 rw [run_step_lt _ _ _ _ _ (by decide)]); exact gp4_6
    rw [gp9, run_step_eq _ _ _ _ _ rfl]; simp only [Operand.eval_reg, ArithOp.eval_pow, gp8_6, s10]
  have s12 : gp10.run ![X₁, Y₁, n] ⟨12, by decide⟩ = (leastBase X₁) ^ (n ^ 2 + 2 * n) := by
    have gp9_7 : gp9.run ![X₁, Y₁, n] ⟨7, by decide⟩ = (leastBase X₁) ^ n := by
      simp only [gp9, gp8, gp7, gp6]; (iterate 4 rw [run_step_lt _ _ _ _ _ (by decide)]); exact s7
    rw [gp10, run_step_eq _ _ _ _ _ rfl]
    simp only [Operand.eval_reg, ArithOp.eval_mul, s11, gp9_7, ← pow_add,
      show n ^ 2 + n + n = n ^ 2 + 2 * n by ring]
  refine ⟨fun {r} hr hfin ↦ ?_, ?_, ?_, ?_, ?_, ?_, s12⟩
  · simp only [gp10, gp9, gp8, gp7, gp6, gp5]; iterate 6 rw [run_step_lt _ _ _ _ _ (by omega)]
  · simp only [gp10, gp9, gp8, gp7, gp6]
    (iterate 5 rw [run_step_lt _ _ _ _ _ (by decide)]); exact s7
  · simp only [gp10, gp9, gp8, gp7]; (iterate 4 rw [run_step_lt _ _ _ _ _ (by decide)]); exact s8
  · simp only [gp10, gp9, gp8]; (iterate 3 rw [run_step_lt _ _ _ _ _ (by decide)]); exact s9
  · simp only [gp10, gp9]; (iterate 2 rw [run_step_lt _ _ _ _ _ (by decide)]); exact s10
  · rw [gp10, run_step_lt _ _ _ _ _ (by decide), s11]

private lemma gp14_regs (X₁ Y₁ n : ℕ) :
    (∀ {r : ℕ} (hr : r < 13) (hfin : r < 17),
      gp14.run ![X₁, Y₁, n] ⟨r, hfin⟩ = gp10.run ![X₁, Y₁, n] ⟨r, hr⟩) ∧
    gp14.run ![X₁, Y₁, n] ⟨13, by decide⟩ = X₁ * (leastBase X₁) ^ n ∧
    gp14.run ![X₁, Y₁, n] ⟨14, by decide⟩ = 2 * X₁ * (leastBase X₁) ^ n ∧
    gp14.run ![X₁, Y₁, n] ⟨15, by decide⟩ =
      (leastBase X₁) ^ (2 * n) - 2 * X₁ * (leastBase X₁) ^ n ∧
    gp14.run ![X₁, Y₁, n] ⟨16, by decide⟩ =
      (leastBase X₁) ^ (2 * n) - 2 * X₁ * (leastBase X₁) ^ n + 1 ∧
    gp12.run ![X₁, Y₁, n] ⟨8, by decide⟩ = (leastBase X₁) ^ (2 * n) ∧
    gp12.run ![X₁, Y₁, n] ⟨14, by decide⟩ = 2 * X₁ * (leastBase X₁) ^ n := by
  obtain ⟨_, gp10_7, gp10_8, _, _, _, _⟩ := gp10_regs X₁ Y₁ n
  have s13 : gp11.run ![X₁, Y₁, n] ⟨13, by decide⟩ = X₁ * (leastBase X₁) ^ n := by
    rw [gp11, run_step_eq _ _ _ _ _ rfl]
    simp only [Operand.eval_reg, ArithOp.eval_mul, run_inp0, gp10_7]
  have s14 : gp12.run ![X₁, Y₁, n] ⟨14, by decide⟩ = 2 * X₁ * (leastBase X₁) ^ n := by
    rw [gp12, run_step_eq _ _ _ _ _ rfl]
    simp only [Operand.eval_const, Operand.eval_reg, ArithOp.eval_mul, s13, mul_assoc]
  have gp12_8 : gp12.run ![X₁, Y₁, n] ⟨8, by decide⟩ = (leastBase X₁) ^ (2 * n) := by
    rw [gp12, run_step_lt _ _ _ _ _ (by decide), gp11, run_step_lt _ _ _ _ _ (by decide), gp10_8]
  have s15 : gp13.run ![X₁, Y₁, n] ⟨15, by decide⟩ =
      (leastBase X₁) ^ (2 * n) - 2 * X₁ * (leastBase X₁) ^ n := by
    rw [gp13, run_step_eq _ _ _ _ _ rfl]
    simp only [Operand.eval_reg, ArithOp.eval_tsub, gp12_8, s14]
  have s16 : gp14.run ![X₁, Y₁, n] ⟨16, by decide⟩ =
      (leastBase X₁) ^ (2 * n) - 2 * X₁ * (leastBase X₁) ^ n + 1 := by
    rw [gp14, run_step_eq _ _ _ _ _ rfl]
    simp only [Operand.eval_reg, Operand.eval_const, ArithOp.eval_add, s15]
  refine ⟨fun {r} hr hfin ↦ ?_, ?_, ?_, ?_, s16, gp12_8, s14⟩
  · simp only [gp14, gp13, gp12, gp11]; iterate 4 rw [run_step_lt _ _ _ _ _ (by omega)]
  · simp only [gp14, gp13, gp12]; (iterate 3 rw [run_step_lt _ _ _ _ _ (by decide)]); exact s13
  · simp only [gp14, gp13]; (iterate 2 rw [run_step_lt _ _ _ _ _ (by decide)]); exact s14
  · rw [gp14, run_step_lt _ _ _ _ _ (by decide), s15]

private lemma gp18_regs (X₁ Y₁ n : ℕ) :
    (∀ {r : ℕ} (hr : r < 17) (hfin : r < 21),
      gp18.run ![X₁, Y₁, n] ⟨r, hfin⟩ = gp14.run ![X₁, Y₁, n] ⟨r, hr⟩) ∧
    gp18.run ![X₁, Y₁, n] ⟨17, by decide⟩ = X₁ * (leastBase X₁) ^ (n ^ 2 + n) ∧
    gp18.run ![X₁, Y₁, n] ⟨18, by decide⟩ =
      (leastBase X₁) ^ (n ^ 2 + 2 * n) - X₁ * (leastBase X₁) ^ (n ^ 2 + n) ∧
    gp18.run ![X₁, Y₁, n] ⟨19, by decide⟩ =
      ((leastBase X₁) ^ (n ^ 2 + 2 * n) - X₁ * (leastBase X₁) ^ (n ^ 2 + n)) /
        ((leastBase X₁) ^ (2 * n) - 2 * X₁ * (leastBase X₁) ^ n + 1) ∧
    gp18.run ![X₁, Y₁, n] ⟨20, by decide⟩ = pellGenXFormula X₁ (leastBase X₁) n ∧
    gp15.run ![X₁, Y₁, n] ⟨12, by decide⟩ = (leastBase X₁) ^ (n ^ 2 + 2 * n) ∧
    gp15.run ![X₁, Y₁, n] ⟨17, by decide⟩ = X₁ * (leastBase X₁) ^ (n ^ 2 + n) ∧
    gp16.run ![X₁, Y₁, n] ⟨16, by decide⟩ =
      (leastBase X₁) ^ (2 * n) - 2 * X₁ * (leastBase X₁) ^ n + 1 ∧
    gp17.run ![X₁, Y₁, n] ⟨7, by decide⟩ = (leastBase X₁) ^ n := by
  obtain ⟨_, gp10_7, _, _, _, gp10_11, gp10_12⟩ := gp10_regs X₁ Y₁ n
  obtain ⟨lift14, _, _, _, gp14_16, _, _⟩ := gp14_regs X₁ Y₁ n
  have s17 : gp15.run ![X₁, Y₁, n] ⟨17, by decide⟩ = X₁ * (leastBase X₁) ^ (n ^ 2 + n) := by
    rw [gp15, run_step_eq _ _ _ _ _ rfl]
    simp only [Operand.eval_reg, ArithOp.eval_mul, run_inp0]; rw [lift14 (by decide), gp10_11]
  have gp15_12 : gp15.run ![X₁, Y₁, n] ⟨12, by decide⟩ = (leastBase X₁) ^ (n ^ 2 + 2 * n) := by
    rw [gp15, run_step_lt _ _ _ _ _ (by decide), lift14 (by decide), gp10_12]
  have s18 : gp16.run ![X₁, Y₁, n] ⟨18, by decide⟩ =
      (leastBase X₁) ^ (n ^ 2 + 2 * n) - X₁ * (leastBase X₁) ^ (n ^ 2 + n) := by
    rw [gp16, run_step_eq _ _ _ _ _ rfl]
    simp only [Operand.eval_reg, ArithOp.eval_tsub, gp15_12, s17]
  have gp16_16 : gp16.run ![X₁, Y₁, n] ⟨16, by decide⟩ =
      (leastBase X₁) ^ (2 * n) - 2 * X₁ * (leastBase X₁) ^ n + 1 := by
    rw [gp16, run_step_lt _ _ _ _ _ (by decide), gp15, run_step_lt _ _ _ _ _ (by decide), gp14_16]
  have s19 : gp17.run ![X₁, Y₁, n] ⟨19, by decide⟩ =
      ((leastBase X₁) ^ (n ^ 2 + 2 * n) - X₁ * (leastBase X₁) ^ (n ^ 2 + n)) /
        ((leastBase X₁) ^ (2 * n) - 2 * X₁ * (leastBase X₁) ^ n + 1) := by
    rw [gp17, run_step_eq _ _ _ _ _ rfl]
    simp only [Operand.eval_reg, ArithOp.eval_div, s18, gp16_16]
  have gp17_7 : gp17.run ![X₁, Y₁, n] ⟨7, by decide⟩ = (leastBase X₁) ^ n := by
    simp only [gp17, gp16, gp15]; (iterate 3 rw [run_step_lt _ _ _ _ _ (by decide)])
    rw [lift14 (by decide), gp10_7]
  have s20 : gp18.run ![X₁, Y₁, n] ⟨20, by decide⟩ = pellGenXFormula X₁ (leastBase X₁) n := by
    rw [gp18, run_step_eq _ _ _ _ _ rfl]
    simp only [Operand.eval_reg, ArithOp.eval_mod, s19, gp17_7, pellGenXFormula_def]
  refine ⟨fun {r} hr hfin ↦ ?_, ?_, ?_, ?_, s20, gp15_12, s17, gp16_16, gp17_7⟩
  · simp only [gp18, gp17, gp16, gp15]; iterate 4 rw [run_step_lt _ _ _ _ _ (by omega)]
  · simp only [gp18, gp17, gp16]; (iterate 3 rw [run_step_lt _ _ _ _ _ (by decide)]); exact s17
  · simp only [gp18, gp17]; (iterate 2 rw [run_step_lt _ _ _ _ _ (by decide)]); exact s18
  · rw [gp18, run_step_lt _ _ _ _ _ (by decide), s19]

private lemma gp21_regs (X₁ Y₁ n : ℕ) :
    (∀ {r : ℕ} (hr : r < 21) (hfin : r < 24),
      gp21.run ![X₁, Y₁, n] ⟨r, hfin⟩ = gp18.run ![X₁, Y₁, n] ⟨r, hr⟩) ∧
    gp21.run ![X₁, Y₁, n] ⟨21, by decide⟩ = Y₁ * (leastBase X₁) ^ (n ^ 2 + n) ∧
    gp21.run ![X₁, Y₁, n] ⟨22, by decide⟩ =
      (Y₁ * (leastBase X₁) ^ (n ^ 2 + n)) /
        ((leastBase X₁) ^ (2 * n) - 2 * X₁ * (leastBase X₁) ^ n + 1) ∧
    gp21.run ![X₁, Y₁, n] ⟨23, by decide⟩ = pellGenYFormula X₁ Y₁ (leastBase X₁) n ∧
    gp19.run ![X₁, Y₁, n] ⟨16, by decide⟩ =
      (leastBase X₁) ^ (2 * n) - 2 * X₁ * (leastBase X₁) ^ n + 1 ∧
    gp20.run ![X₁, Y₁, n] ⟨7, by decide⟩ = (leastBase X₁) ^ n := by
  obtain ⟨_, gp10_7, _, _, _, gp10_11, _⟩ := gp10_regs X₁ Y₁ n
  obtain ⟨lift14, _, _, _, gp14_16, _, _⟩ := gp14_regs X₁ Y₁ n
  obtain ⟨lift18, _, _, _, _, _, _, _, _⟩ := gp18_regs X₁ Y₁ n
  have s21 : gp19.run ![X₁, Y₁, n] ⟨21, by decide⟩ = Y₁ * (leastBase X₁) ^ (n ^ 2 + n) := by
    rw [gp19, run_step_eq _ _ _ _ _ rfl]
    simp only [Operand.eval_reg, ArithOp.eval_mul, run_inp1]
    rw [lift18 (by decide), lift14 (by decide), gp10_11]
  have gp19_16 : gp19.run ![X₁, Y₁, n] ⟨16, by decide⟩ =
      (leastBase X₁) ^ (2 * n) - 2 * X₁ * (leastBase X₁) ^ n + 1 := by
    rw [gp19, run_step_lt _ _ _ _ _ (by decide), lift18 (by decide), gp14_16]
  have s22 : gp20.run ![X₁, Y₁, n] ⟨22, by decide⟩ =
      (Y₁ * (leastBase X₁) ^ (n ^ 2 + n)) /
        ((leastBase X₁) ^ (2 * n) - 2 * X₁ * (leastBase X₁) ^ n + 1) := by
    rw [gp20, run_step_eq _ _ _ _ _ rfl]
    simp only [Operand.eval_reg, ArithOp.eval_div, s21, gp19_16]
  have gp20_7 : gp20.run ![X₁, Y₁, n] ⟨7, by decide⟩ = (leastBase X₁) ^ n := by
    rw [gp20, run_step_lt _ _ _ _ _ (by decide), gp19, run_step_lt _ _ _ _ _ (by decide),
      lift18 (by decide), lift14 (by decide), gp10_7]
  have s23 : gp21.run ![X₁, Y₁, n] ⟨23, by decide⟩ = pellGenYFormula X₁ Y₁ (leastBase X₁) n := by
    rw [gp21, run_step_eq _ _ _ _ _ rfl]
    simp only [Operand.eval_reg, ArithOp.eval_mod, s22, gp20_7, pellGenYFormula_def]
  refine ⟨fun {r} hr hfin ↦ ?_, ?_, ?_, s23, gp19_16, gp20_7⟩
  · simp only [gp21, gp20, gp19]; iterate 3 rw [run_step_lt _ _ _ _ _ (by omega)]
  · rw [gp21, run_step_lt _ _ _ _ _ (by decide), gp20, run_step_lt _ _ _ _ _ (by decide), s21]
  · rw [gp21, run_step_lt _ _ _ _ _ (by decide), s22]

private lemma safeDiv_step_non_div {k m : ℕ} {prog : ArithSLP k m} (op : ArithOp)
    (hop : op ≠ .div ∧ op ≠ .mod) {lhs rhs : Operand (k + m)} {inp : Fin k → ℕ}
    (h : prog.SafeDiv inp) : (prog.step op lhs rhs).SafeDiv inp := by
  rw [ArithSLP.step_eq_snoc, ArithSLP.safeDiv_snoc, ArithInstr.safeDiv_iff]
  exact ⟨h, fun h0 ↦ absurd h0 (not_or.mpr hop)⟩

private lemma safeDiv_step_div_mod {k m : ℕ} {prog : ArithSLP k m} (op : ArithOp)
    {lhs rhs : Operand (k + m)} {inp : Fin k → ℕ} (h : prog.SafeDiv inp)
    (hr : 0 < rhs.eval (prog.run inp)) : (prog.step op lhs rhs).SafeDiv inp := by
  rw [ArithSLP.step_eq_snoc, ArithSLP.safeDiv_snoc, ArithInstr.safeDiv_iff]; exact ⟨h, fun _ ↦ hr⟩

private lemma exactSub_step_non_tsub {k m : ℕ} {prog : ArithSLP k m} (op : ArithOp)
    (hop : op ≠ .tsub) {lhs rhs : Operand (k + m)} {inp : Fin k → ℕ} (h : prog.ExactSub inp) :
    (prog.step op lhs rhs).ExactSub inp := by
  rw [ArithSLP.step_eq_snoc, ArithSLP.exactSub_snoc, ArithInstr.exactSub_iff]
  exact ⟨h, fun h0 ↦ absurd h0 hop⟩

private lemma exactSub_step_tsub {k m : ℕ} {prog : ArithSLP k m} {lhs rhs : Operand (k + m)}
    {inp : Fin k → ℕ} (h : prog.ExactSub inp)
    (hle : rhs.eval (prog.run inp) ≤ lhs.eval (prog.run inp)) :
    (prog.step .tsub lhs rhs).ExactSub inp := by
  rw [ArithSLP.step_eq_snoc, ArithSLP.exactSub_snoc, ArithInstr.exactSub_tsub_iff]; exact ⟨h, hle⟩

variable {d : ℕ} (hd : 2 ≤ d) (hns : ¬ IsSquare d)
include hd hns

/-- For nonsquare `d ≥ 2` and `n ≥ 1`, `generalSolProg` evaluates `(X_1, Y_1, n)` to
`(pellX d n, pellY d n)`. -/
theorem generalSolProg_evalPair {n : ℕ} (hn : 1 ≤ n) :
    generalSolProg.evalPair ⟨20, by decide⟩ ⟨23, by decide⟩ ![pellX d 1, pellY d 1, n] =
      (pellX d n, pellY d n) := by
  obtain ⟨_, _, _, _, gp18_20, _⟩ := gp18_regs (pellX d 1) (pellY d 1) n
  obtain ⟨lift21, _, _, gp21_23, _, _⟩ := gp21_regs (pellX d 1) (pellY d 1) n
  rw [ArithSLP.evalPair_def, generalSolProg_eq_gp21, lift21 (by decide), gp18_20, gp21_23]
  exact Prod.ext (pellGenXFormula_eq_of_le hd hns le_rfl hn)
    (pellGenYFormula_eq_of_le hd hns le_rfl hn)

/-- Every division and remainder instruction in `generalSolProg` has a strictly positive divisor on
input `![pellX d 1, pellY d 1, n]` for nonsquare `d ≥ 2` and any `n : ℕ`. -/
theorem generalSolProg_safeDiv (n : ℕ) :
    generalSolProg.SafeDiv ![pellX d 1, pellY d 1, n] := by
  have hlam : 0 < (leastBase (pellX d 1)) ^ n := Nat.pow_pos
    (by have := two_mul_lt_leastBase (two_le_pellX_one hd hns); omega)
  have hxi : 0 < (leastBase (pellX d 1)) ^ (2 * n) -
      2 * pellX d 1 * (leastBase (pellX d 1)) ^ n + 1 := Nat.succ_pos _
  obtain ⟨_, _, _, _, _, _, _, h16, h17_7⟩ := gp18_regs (pellX d 1) (pellY d 1) n
  obtain ⟨_, _, _, _, h19_16, h20_7⟩ := gp21_regs (pellX d 1) (pellY d 1) n
  have sd16 : gp16.SafeDiv ![pellX d 1, pellY d 1, n] := by
    rw [gp16, gp15, gp14, gp13, gp12, gp11]; iterate 6 refine safeDiv_step_non_div _ (by decide) ?_
    rw [gp10, gp9, gp8, gp7, gp6, gp5]; iterate 6 refine safeDiv_step_non_div _ (by decide) ?_
    rw [gp4, gp3, gp2, gp1]; iterate 4 refine safeDiv_step_non_div _ (by decide) ?_
    exact ArithSLP.safeDiv_nil _
  rw [generalSolProg_eq_gp21, gp21]
  refine safeDiv_step_div_mod _ ?_ (by rw [Operand.eval_reg, h20_7]; exact hlam)
  rw [gp20]; refine safeDiv_step_div_mod _ ?_ (by rw [Operand.eval_reg, h19_16]; exact hxi)
  rw [gp19]; refine safeDiv_step_non_div _ (by decide) ?_
  rw [gp18]; refine safeDiv_step_div_mod _ ?_ (by rw [Operand.eval_reg, h17_7]; exact hlam)
  rw [gp17]; exact safeDiv_step_div_mod _ sd16 (by rw [Operand.eval_reg, h16]; exact hxi)

/-- Every truncated subtraction in `generalSolProg` is exact on input `![pellX d 1, pellY d 1, n]`
for nonsquare `d ≥ 2` and `n ≥ 1`. -/
theorem generalSolProg_exactSub {n : ℕ} (hn : 1 ≤ n) :
    generalSolProg.ExactSub ![pellX d 1, pellY d 1, n] := by
  have hx1 := two_le_pellX_one hd hns
  have hbn : 2 * pellX d 1 < (leastBase (pellX d 1)) ^ n := two_mul_lt_pow_of_le hd hns le_rfl hn
  have hsub2 : 2 * pellX d 1 * (leastBase (pellX d 1)) ^ n ≤ (leastBase (pellX d 1)) ^ (2 * n) := by
    rw [show 2 * n = n + n by ring, pow_add]; exact Nat.mul_le_mul_right _ hbn.le
  have hsub3 : pellX d 1 * (leastBase (pellX d 1)) ^ (n ^ 2 + n) ≤
      (leastBase (pellX d 1)) ^ (n ^ 2 + 2 * n) := by
    calc pellX d 1 * (leastBase (pellX d 1)) ^ (n ^ 2 + n)
        ≤ (leastBase (pellX d 1)) ^ n * (leastBase (pellX d 1)) ^ (n ^ 2 + n) :=
          Nat.mul_le_mul_right _ (by omega)
      _ = (leastBase (pellX d 1)) ^ (n ^ 2 + 2 * n) := by
          rw [← pow_add, show n + (n ^ 2 + n) = n ^ 2 + 2 * n by ring]
  obtain ⟨_, _, gp4_5, _⟩ := gp4_regs (pellX d 1) (pellY d 1) n
  have h3_5 : gp3.run ![pellX d 1, pellY d 1, n] ⟨5, by decide⟩ =
      2 * (pellX d 1 * (pellX d 1 + 1)) := by
    rw [gp4, run_step_lt _ _ _ _ _ (by decide)] at gp4_5; exact gp4_5
  obtain ⟨_, _, _, _, _, h12_8, h12_14⟩ := gp14_regs (pellX d 1) (pellY d 1) n
  obtain ⟨_, _, _, _, _, h15_12, h15_17, _, _⟩ := gp18_regs (pellX d 1) (pellY d 1) n
  rw [generalSolProg_eq_gp21, gp21, gp20, gp19, gp18, gp17]
  iterate 5 refine exactSub_step_non_tsub _ (by decide) ?_
  rw [gp16]; refine exactSub_step_tsub ?_
    (by rw [Operand.eval_reg, Operand.eval_reg, h15_12, h15_17]; exact hsub3)
  rw [gp15, gp14]; iterate 2 refine exactSub_step_non_tsub _ (by decide) ?_
  rw [gp13]; refine exactSub_step_tsub ?_
    (by rw [Operand.eval_reg, Operand.eval_reg, h12_8, h12_14]; exact hsub2)
  rw [gp12, gp11, gp10, gp9, gp8, gp7, gp6, gp5]
  iterate 8 refine exactSub_step_non_tsub _ (by decide) ?_
  rw [gp4]; refine exactSub_step_tsub ?_
    (by rw [Operand.eval_const, Operand.eval_reg, h3_5]; nlinarith)
  rw [gp3, gp2, gp1]; iterate 3 refine exactSub_step_non_tsub _ (by decide) ?_
  exact ArithSLP.exactSub_nil _

omit hd hns in
private lemma le_two_pow_self (n : ℕ) : n ≤ 2 ^ n := by
  induction n with
  | zero => decide
  | succ k ih => cases k with | zero => decide | succ k => rw [Nat.pow_succ]; omega

private lemma base_pow_bounds {n : ℕ} (hn : 1 ≤ n) :
    let X₁ := pellX d 1; let Y₁ := pellY d 1; let b := leastBase X₁; let B := b ^ (n ^ 2 + 2 * n)
    X₁ ≤ B ∧ n ≤ B ∧ 2 * (X₁ * (X₁ + 1)) ≤ B ∧ b ≤ B ∧ b ^ n ≤ B ∧ b ^ (2 * n) ≤ B ∧
      n ^ 2 + n ≤ B ∧ b ^ (n ^ 2 + n) ≤ B ∧ X₁ * b ^ n ≤ B ∧ 2 * X₁ * b ^ n ≤ B ∧
      (b ^ (2 * n) - 2 * X₁ * b ^ n + 1) ≤ B ∧ X₁ * b ^ (n ^ 2 + n) ≤ B ∧
      Y₁ * b ^ (n ^ 2 + n) ≤ B := by
  intro X₁ Y₁ b B
  have hx1 : 2 ≤ X₁ := two_le_pellX_one hd hns
  have hyx : Y₁ < X₁ := pellY_lt_pellX hd hns 1
  have hb_gt : 2 * X₁ < b := two_mul_lt_leastBase hx1
  have hb11 : 11 ≤ b := by have : 12 ≤ 2 * X₁ * (X₁ + 1) := by nlinarith only [hx1]
                           dsimp [b]; rw [leastBase_def]; omega
  have h1_b : 1 ≤ b := by omega
  have h2_b : 2 ≤ b := by omega
  have hb_B : b ≤ B := Nat.le_self_pow (by nlinarith only [hn]) b
  have hb2n_B : b ^ (2 * n) ≤ B := Nat.pow_le_pow_right h1_b (by nlinarith only [hn])
  have hrb_B : 2 * (X₁ * (X₁ + 1)) ≤ B := by
    have hrb : 2 * (X₁ * (X₁ + 1)) = b + 1 := by
      have := one_le_two_mul_mul_succ (by omega : 1 ≤ X₁)
      dsimp [b]; rw [leastBase_def, ← mul_assoc]; omega
    exact hrb ▸ (by nlinarith only [hb11] : b + 1 ≤ b ^ 2).trans
      (Nat.pow_le_pow_right h1_b (by nlinarith only [hn]))
  have hn_B : n ≤ B := (le_two_pow_self n).trans
    ((Nat.pow_le_pow_left h2_b n).trans (Nat.pow_le_pow_right h1_b (by nlinarith only [hn])))
  have hln_B : n ^ 2 + n ≤ B := by
    have h1 := Nat.mul_le_mul (le_two_pow_self n) (le_two_pow_self (n + 1))
    rw [show 2 ^ n * 2 ^ (n + 1) = 2 ^ (2 * n + 1) by
      rw [← pow_add, show n + (n + 1) = 2 * n + 1 by ring]] at h1
    have h4 := (Nat.pow_le_pow_left h2_b (2 * n + 1)).trans
      (Nat.pow_le_pow_right h1_b (by nlinarith only [hn] : 2 * n + 1 ≤ n ^ 2 + 2 * n))
    have : n ^ 2 + n = n * (n + 1) := by ring
    omega
  have hbn : 2 * X₁ < b ^ n := two_mul_lt_pow_of_le hd hns le_rfl hn
  have hmulB : ∀ {c : ℕ} (hc : c ≤ b) {e : ℕ} (he : e + 1 ≤ n ^ 2 + 2 * n), c * b ^ e ≤ B := by
    intro c hc e he
    calc c * b ^ e ≤ b * b ^ e := Nat.mul_le_mul_right _ hc
      _ = b ^ (e + 1) := (pow_succ' b e).symm
      _ ≤ B := Nat.pow_le_pow_right h1_b he
  have hxi_B : b ^ (2 * n) - 2 * X₁ * b ^ n + 1 ≤ B := by
    have : 1 ≤ 2 * X₁ * b ^ n := Nat.mul_pos (by omega) (Nat.pow_pos (by omega))
    have : 2 * X₁ * b ^ n ≤ b ^ (2 * n) := by
      rw [show 2 * n = n + n by ring, pow_add]; exact Nat.mul_le_mul_right _ hbn.le
    exact (by omega : b ^ (2 * n) - 2 * X₁ * b ^ n + 1 ≤ b ^ (2 * n)).trans hb2n_B
  have hX1phi_B := hmulB (by omega : X₁ ≤ b) (e := n ^ 2 + n) (by nlinarith only [hn])
  exact ⟨(by omega : X₁ ≤ b).trans hb_B, hn_B, hrb_B, hb_B,
    Nat.pow_le_pow_right h1_b (by nlinarith only [hn]), hb2n_B, hln_B,
    Nat.pow_le_pow_right h1_b (by nlinarith only [hn]),
    hmulB (by omega : X₁ ≤ b) (e := n) (by nlinarith only [hn]),
    hmulB hb_gt.le (e := n) (by nlinarith only [hn]),
    hxi_B, hX1phi_B, (Nat.mul_le_mul_right _ hyx.le).trans hX1phi_B⟩

/-- The largest step value computed by `generalSolProg` on `![pellX d 1, pellY d 1, n]` for
nonsquare `d ≥ 2` and `n ≥ 1` is `leastBase (pellX d 1) ^ (n ^ 2 + 2 * n)`. -/
theorem generalSolProg_maxStepVal {n : ℕ} (hn : 1 ≤ n) :
    generalSolProg.maxStepVal ![pellX d 1, pellY d 1, n] =
      leastBase (pellX d 1) ^ (n ^ 2 + 2 * n) := by
  obtain ⟨_, _, hrb_B, hb_B, hlam_B, hb2n_B, hln_B, hphi_B, hX1lam_B, h2X1lam_B, hxi_B,
    hX1phi_B, hY1phi_B⟩ := base_pow_bounds hd hns hn
  obtain ⟨r3, r4, r5, r6⟩ := gp4_regs (pellX d 1) (pellY d 1) n
  obtain ⟨lift10, r7, r8, r9, r10, r11, r12⟩ := gp10_regs (pellX d 1) (pellY d 1) n
  obtain ⟨lift14, r13, r14, r15, r16, _, _⟩ := gp14_regs (pellX d 1) (pellY d 1) n
  obtain ⟨lift18, r17, r18, r19, r20, _, _, _, _⟩ := gp18_regs (pellX d 1) (pellY d 1) n
  obtain ⟨lift21, r21, r22, r23, _, _⟩ := gp21_regs (pellX d 1) (pellY d 1) n
  have lift4 : ∀ {r : ℕ} (hr : r < 7) (hfin : r < 24), gp21.run ![pellX d 1, pellY d 1, n]
      ⟨r, hfin⟩ = gp4.run ![pellX d 1, pellY d 1, n] ⟨r, hr⟩ :=
    fun hr _ ↦ by rw [lift21 (by omega), lift18 (by omega), lift14 (by omega), lift10 hr]
  have lift10' : ∀ {r : ℕ} (hr : r < 13) (hfin : r < 24), gp21.run ![pellX d 1, pellY d 1, n]
      ⟨r, hfin⟩ = gp10.run ![pellX d 1, pellY d 1, n] ⟨r, hr⟩ :=
    fun hr _ ↦ by rw [lift21 (by omega), lift18 (by omega), lift14 hr]
  have lift14' : ∀ {r : ℕ} (hr : r < 17) (hfin : r < 24), gp21.run ![pellX d 1, pellY d 1, n]
      ⟨r, hfin⟩ = gp14.run ![pellX d 1, pellY d 1, n] ⟨r, hr⟩ :=
    fun hr _ ↦ by rw [lift21 (by omega), lift18 hr]
  have hqX_B : ((leastBase (pellX d 1)) ^ (n ^ 2 + 2 * n) -
      pellX d 1 * (leastBase (pellX d 1)) ^ (n ^ 2 + n)) /
      ((leastBase (pellX d 1)) ^ (2 * n) - 2 * pellX d 1 * (leastBase (pellX d 1)) ^ n + 1) ≤
      (leastBase (pellX d 1)) ^ (n ^ 2 + 2 * n) := (Nat.div_le_self _ _).trans (Nat.sub_le _ _)
  have hqY_B : (pellY d 1 * (leastBase (pellX d 1)) ^ (n ^ 2 + n)) /
      ((leastBase (pellX d 1)) ^ (2 * n) - 2 * pellX d 1 * (leastBase (pellX d 1)) ^ n + 1) ≤
      (leastBase (pellX d 1)) ^ (n ^ 2 + 2 * n) := (Nat.div_le_self _ _).trans hY1phi_B
  have hle : generalSolProg.maxStepVal ![pellX d 1, pellY d 1, n] ≤
      leastBase (pellX d 1) ^ (n ^ 2 + 2 * n) := by
    rw [generalSolProg_eq_gp21, gp21.maxStepVal_le_iff]; intro j; fin_cases j <;> dsimp only
    · rw [lift4 (by decide), r3]
      exact (by have := two_mul_lt_leastBase (two_le_pellX_one hd hns); omega :
        pellX d 1 + 1 ≤ leastBase (pellX d 1)).trans hb_B
    · rw [lift4 (by decide), r4]
      exact (by nlinarith only [] : pellX d 1 * (pellX d 1 + 1) ≤
        2 * (pellX d 1 * (pellX d 1 + 1))).trans hrb_B
    · rw [lift4 (by decide), r5]; exact hrb_B
    · rw [lift4 (by decide), r6]; exact hb_B
    · rw [lift10' (by decide), r7]; exact hlam_B
    · rw [lift10' (by decide), r8]; exact hb2n_B
    · rw [lift10' (by decide), r9]; exact (by omega : n ^ 2 ≤ n ^ 2 + n).trans hln_B
    · rw [lift10' (by decide), r10]; exact hln_B
    · rw [lift10' (by decide), r11]; exact hphi_B
    · rw [lift10' (by decide), r12]
    · rw [lift14' (by decide), r13]; exact hX1lam_B
    · rw [lift14' (by decide), r14]; exact h2X1lam_B
    · rw [lift14' (by decide), r15]; exact (Nat.sub_le _ _).trans hb2n_B
    · rw [lift14' (by decide), r16]; exact hxi_B
    · rw [lift21 (by decide), r17]; exact hX1phi_B
    · rw [lift21 (by decide), r18]; exact Nat.sub_le _ _
    · rw [lift21 (by decide), r19]; exact hqX_B
    · rw [lift21 (by decide), r20, pellGenXFormula_def]; exact (Nat.mod_le _ _).trans hqX_B
    · rw [r21]; exact hY1phi_B
    · rw [r22]; exact hqY_B
    · rw [r23, pellGenYFormula_def]; exact (Nat.mod_le _ _).trans hqY_B
  have hge : leastBase (pellX d 1) ^ (n ^ 2 + 2 * n) ≤
      generalSolProg.maxStepVal ![pellX d 1, pellY d 1, n] := by
    rw [← show gp21.run ![pellX d 1, pellY d 1, n] ⟨12, by decide⟩ =
      leastBase (pellX d 1) ^ (n ^ 2 + 2 * n) by rw [lift10' (by decide), r12],
      generalSolProg_eq_gp21]
    exact gp21.le_maxStepVal_run ![pellX d 1, pellY d 1, n] ⟨9, by decide⟩
  exact le_antisymm hle hge

/-- The maximum register value (inputs and steps) in `generalSolProg` on
`![pellX d 1, pellY d 1, n]` for nonsquare `d ≥ 2` and `n ≥ 1` is
`leastBase (pellX d 1) ^ (n ^ 2 + 2 * n)`. -/
theorem generalSolProg_maxVal {n : ℕ} (hn : 1 ≤ n) :
    generalSolProg.maxVal ![pellX d 1, pellY d 1, n] =
      leastBase (pellX d 1) ^ (n ^ 2 + 2 * n) := by
  obtain ⟨hX1_B, hn_B, _⟩ := base_pow_bounds hd hns hn
  have hy_B := (pellY_lt_pellX hd hns 1).le.trans hX1_B
  have hsup : Finset.univ.sup ![pellX d 1, pellY d 1, n] ≤
      leastBase (pellX d 1) ^ (n ^ 2 + 2 * n) := by
    refine Finset.sup_le fun i _ ↦ ?_; fin_cases i <;> assumption
  rw [ArithSLP.maxVal_def, generalSolProg_maxStepVal hd hns hn, max_eq_right hsup]

omit hd hns in
/-- Binary digit length of the least admissible base:
`bitLen (leastBase X₁) ≤ 2 * bitLen X₁ + 1`. -/
theorem bitLen_leastBase_le (X₁ : ℕ) : bitLen (leastBase X₁) ≤ 2 * bitLen X₁ + 1 := by
  rw [bitLen_le_iff, leastBase_def]
  have hlt : X₁ < 2 ^ bitLen X₁ := lt_two_pow_bitLen X₁
  have hmul : 2 * X₁ * (X₁ + 1) < 2 ^ (2 * bitLen X₁ + 1) := by
    rw [pow_succ', show 2 * bitLen X₁ = bitLen X₁ + bitLen X₁ by ring, pow_add, mul_assoc]
    exact Nat.mul_lt_mul_of_pos_left
      (Nat.mul_lt_mul_of_lt_of_le' hlt hlt (Nat.succ_pos X₁)) (by decide : 0 < 2)
  exact (Nat.sub_le _ 1).trans_lt hmul

/-- Explicit `O(n ^ 2 * log X_1)` binary bit-length bound for `generalSolProg.maxVal`:
`bitLen (generalSolProg.maxVal ![pellX d 1, pellY d 1, n]) ≤
(n ^ 2 + 2 * n) * (2 * bitLen (pellX d 1) + 2)`. -/
theorem bitLen_generalSolProg_maxVal_le {n : ℕ} (hn : 1 ≤ n) :
    bitLen (generalSolProg.maxVal ![pellX d 1, pellY d 1, n]) ≤
      (n ^ 2 + 2 * n) * (2 * bitLen (pellX d 1) + 2) := by
  rw [generalSolProg_maxVal hd hns hn]
  have hpow := bitLen_pow_le (a := leastBase (pellX d 1)) (by nlinarith : 1 ≤ n ^ 2 + 2 * n)
  exact hpow.trans (Nat.mul_le_mul_left _ ((bitLen_leastBase_le (pellX d 1)).trans (by omega)))

/-- Explicit Hua `O(n ^ 2 * √d * log d)` intermediate bit-length bound for `generalSolProg`,
derived from `Pell.IsFundamental.x_lt_hua`. -/
theorem bitLen_generalSolProg_maxVal_lt_hua {n : ℕ} (hn : 1 ≤ n) :
    (bitLen (generalSolProg.maxVal ![pellX d 1, pellY d 1, n]) : ℝ) <
      65 * (n : ℝ) ^ 2 * Real.sqrt (d : ℝ) * Real.log (d : ℝ) := by
  set M := generalSolProg.maxVal ![pellX d 1, pellY d 1, n]
  set X₁ := pellX d 1; set b := leastBase X₁
  have hx1 : 2 ≤ X₁ := two_le_pellX_one hd hns
  have hM_eq : M = b ^ (n ^ 2 + 2 * n) := generalSolProg_maxVal hd hns hn
  have hbit_pos : 0 < bitLen M := bitLen_pos_iff.mpr
    (by rw [hM_eq]; have := two_mul_lt_leastBase hx1; exact Nat.pow_pos (by omega))
  have hb_lt : b < 4 * X₁ ^ 2 := by
    have : 2 * X₁ * (X₁ + 1) ≤ 4 * X₁ ^ 2 := by nlinarith
    have : 1 ≤ 2 * X₁ * (X₁ + 1) := by nlinarith
    dsimp [b]; rw [leastBase_def]; omega
  have hX1_posR : (0 : ℝ) < (X₁ : ℝ) := by exact_mod_cast (by omega : 0 < X₁)
  have hd_posR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hlog_pow : ((bitLen M - 1 : ℕ) : ℝ) * Real.log 2 <
      ((n ^ 2 + 2 * n : ℕ) : ℝ) * (Real.log 4 + 2 * Real.log (X₁ : ℝ)) := by
    have hM_lt : (M : ℝ) < (4 * (X₁ : ℝ) ^ 2) ^ (n ^ 2 + 2 * n) := by
      rw [hM_eq]; push_cast
      exact pow_lt_pow_left₀ (by exact_mod_cast hb_lt) (Nat.cast_nonneg b) (by nlinarith)
    have hlog := Real.log_lt_log (pow_pos (by norm_num : (0 : ℝ) < 2) _)
      (lt_of_le_of_lt (by exact_mod_cast lt_bitLen_iff.mp (Nat.sub_lt hbit_pos Nat.one_pos)) hM_lt)
    rw [Real.log_pow, Real.log_pow, Real.log_mul (by norm_num) (pow_ne_zero 2 hX1_posR.ne'),
      Real.log_pow] at hlog; simpa only [Nat.cast_ofNat] using hlog
  have hlog_X1 : Real.log (X₁ : ℝ) < Real.sqrt (d : ℝ) * (Real.log (4 * (d : ℝ)) + 2) := by
    have hX1_hua : (X₁ : ℝ) < (4 * Real.exp 2 * (d : ℝ)) ^ Real.sqrt (d : ℝ) := by
      have hhua := (isFundamental_pellFund hd hns).x_lt_hua
      have hx_cast : ((pellFund d).x : ℝ) = (X₁ : ℝ) := by
        exact_mod_cast (by simpa only [pow_one] using (pellX_cast hd hns 1).symm)
      rwa [hx_cast] at hhua
    have hlog := Real.log_lt_log hX1_posR hX1_hua
    rw [Real.log_rpow (by positivity), show 4 * Real.exp 2 * (d : ℝ) = (4 * (d : ℝ)) * Real.exp 2
      by ring, Real.log_mul (by positivity) (Real.exp_pos 2).ne', Real.log_exp] at hlog; exact hlog
  have hd2R : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hlog2 : (69 : ℝ) / 100 < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlogd : Real.log 2 ≤ Real.log (d : ℝ) := Real.log_le_log (by norm_num) hd2R
  have hlog4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
  have hlog4d := Real.log_mul (by norm_num : (4 : ℝ) ≠ 0) hd_posR.ne'
  have hsqrt_ge : (7 : ℝ) / 5 < Real.sqrt (d : ℝ) :=
    lt_of_lt_of_le (by rw [Real.lt_sqrt (by norm_num)]; norm_num) (Real.sqrt_le_sqrt hd2R)
  have hsqrt_pos : 0 < Real.sqrt (d : ℝ) := by linarith
  have hlogd_pos : 0 < Real.log (d : ℝ) := by linarith
  have hlog_combo :
      Real.log 4 + 2 * Real.log (X₁ : ℝ) < 14 * Real.sqrt (d : ℝ) * Real.log (d : ℝ) := by
    have : Real.log (4 * (d : ℝ)) + 2 < 6 * Real.log (d : ℝ) := by linarith
    have : Real.log 4 ≤ 2 * Real.sqrt (d : ℝ) * Real.log (d : ℝ) := by nlinarith
    nlinarith
  have hn_posR : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hbit_sub_lt :
      ((bitLen M - 1 : ℕ) : ℝ) < 63 * (n : ℝ) ^ 2 * Real.sqrt (d : ℝ) * Real.log (d : ℝ) := by
    have hmul_rhs : ((n ^ 2 + 2 * n : ℕ) : ℝ) * (Real.log 4 + 2 * Real.log (X₁ : ℝ)) <
        42 * ((n : ℝ) ^ 2 * Real.sqrt (d : ℝ) * Real.log (d : ℝ)) :=
      (mul_lt_mul_of_pos_left hlog_combo
        (by exact_mod_cast (by nlinarith : 0 < n ^ 2 + 2 * n))).trans_le
        ((mul_le_mul_of_nonneg_right
          (by push_cast; nlinarith : ((n ^ 2 + 2 * n : ℕ) : ℝ) ≤ 3 * (n : ℝ) ^ 2)
          (by positivity)).trans_eq (by ring))
    have hstep : ((bitLen M - 1 : ℕ) : ℝ) * Real.log 2 <
        (63 * (n : ℝ) ^ 2 * Real.sqrt (d : ℝ) * Real.log (d : ℝ)) * Real.log 2 := by
      have hn_pos' : 0 < (n : ℝ) := by linarith
      exact ((lt_trans hlog_pow hmul_rhs).trans (mul_lt_mul_of_pos_right
        (by linarith : (42 : ℝ) < 63 * Real.log 2) (by positivity))).trans_eq (by ring)
    exact lt_of_mul_lt_mul_right hstep (by linarith : (0 : ℝ) ≤ Real.log 2)
  have hcast_bit : (bitLen M : ℝ) = ((bitLen M - 1 : ℕ) : ℝ) + 1 := by
    rw [show bitLen M = bitLen M - 1 + 1 from (Nat.sub_add_cancel hbit_pos).symm]; push_cast; ring
  have hone_lt : (1 : ℝ) < 2 * (n : ℝ) ^ 2 * Real.sqrt (d : ℝ) * Real.log (d : ℝ) := by
    have : (7 / 5 : ℝ) * (69 / 100 : ℝ) < Real.sqrt (d : ℝ) * Real.log (d : ℝ) := by nlinarith
    have : (1 : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
    nlinarith
  rw [hcast_bit]; linarith

end ProgVerification

end Papers.arxiv_2609_28649
