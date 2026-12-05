module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. Arnal, F. Casas, J. L. Ruiz-Benito,
   "Error bounds for the truncated Baker--Campbell--Hausdorff and Zassenhaus formulas in unitary
   problems", arXiv:2607.07692 (v1), https://arxiv.org/abs/2607.07692. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_07692.LieExpressions
public import Papers.arxiv_2607_07692.UnitaryEstimates
public import Papers.arxiv_2607_07692.BCHTwoOperators

import Mathlib.Tactic.Module
import Mathlib.Tactic.NoncommRing

/-!
# Explicit Second- and Third-Order Baker--Campbell--Hausdorff Error Bounds

This module formalizes the explicit second-order comparison bounds and the third-order
Hall-basis error polynomial (`m = 3`, degrees `4` through `8`) for the two-operator
Baker--Campbell--Hausdorff (BCH) series from `arXiv:2607.07692v1` (Section 3 and Appendix A),
proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2607_07692.bchTwoErr`, `Papers.arxiv_2607_07692.bchTwoB1`,
  `Papers.arxiv_2607_07692.bchTwoB2`, `Papers.arxiv_2607_07692.bch_two_err_le_B1`,
  `Papers.arxiv_2607_07692.bchTwoB1_le_B2`, `Papers.arxiv_2607_07692.bch_two_err_le_B2`:
  second-order truncation error and bounds `B_1^{[2]} ≤ B_2^{[2]}`.
* `Papers.arxiv_2607_07692.bchTrunc_three`: explicit third-order truncation `Z^{[3]}(tA, tB)`.
* `Papers.arxiv_2607_07692.bchCoeffR_three_three`,
  `Papers.arxiv_2607_07692.bchCoeffR_three_four`,
  `Papers.arxiv_2607_07692.bchCoeffF_three_two_three`,
  `Papers.arxiv_2607_07692.bchCoeffF_three_two_four`,
  `Papers.arxiv_2607_07692.bchCoeffF_three_two_five`,
  `Papers.arxiv_2607_07692.bchCoeffF_three_two_six`,
  `Papers.arxiv_2607_07692.bchCoeffF_three_two_seven`: exact Hall-basis formulas for all `m = 3`
  residual and adjoint coefficients.
* `Papers.arxiv_2607_07692.bchThreeC4`, `Papers.arxiv_2607_07692.bchThreeC5`,
  `Papers.arxiv_2607_07692.bchThreeC6`, `Papers.arxiv_2607_07692.bchThreeC7`,
  `Papers.arxiv_2607_07692.bchThreeC8`,
  `Papers.arxiv_2607_07692.bchThreeC4_eq_bchLeadingCoeff`: explicit Hall-basis coefficients
  and links to `bchCoeffR 3`, `bchCoeffF 3 2`, and `bchLeadingCoeff 3`.
* `Papers.arxiv_2607_07692.bchThreeErr`, `Papers.arxiv_2607_07692.bchThreeB1`,
  `Papers.arxiv_2607_07692.bchThreeB2`, `Papers.arxiv_2607_07692.bch_three_explicit_bound`,
  `Papers.arxiv_2607_07692.bchThreeB1_le_bchThreeB2`: explicit third-order BCH error bounds.

## Source correspondence

* Section 3 (`BBCHZ.tex:532-591`): equations `\label{act_err_2}`, and
  the triangle-inequality bound `B_2^{[3]}` (`BBCHZ.tex:576`).
* Appendix A (`BBCHZ.tex:996-1023`): third-order truncation `Z^{[3]}(tA, tB)` and explicit
  bound `\label{B1_3}` (`C_4^{[3]}` through `C_8^{[3]}`).

## Formalization Notes

* `BBCHZ.tex:1015-1017` prints stray norm delimiters `\| ... \| - \| ... \|` in `C_6^{[3]}`
  and `C_7^{[3]}` (and an unbalanced `\|` in `C_7^{[3]}`); the single-norm formulas in
  `bchThreeC6` and `bchThreeC7` match `(1 / 36) ‖f_5^{(2)}‖` and the triangle-inequality split
  of `(1 / 42) ‖f_6^{(2)}‖`.
* `BBCHZ.tex:1010` (`C_4^{[3]}`) and `BBCHZ.tex:1012` (`C_5^{[3]}`) negate `r_3` and `r_4`
  inside their leading norms, matching `\label{exp_R}` up to norm-preserving negation.
-/

public section

namespace Papers.arxiv_2607_07692

open NormedSpace

section SecondOrderComparison

/-- Exact truncation error of the second-order BCH approximation. -/
noncomputable def bchTwoErr {𝒜 : Type*} [NormedRing 𝒜] [NormedAlgebra ℝ 𝒜]
    (t : ℝ) (A B : 𝒜) : ℝ :=
  ‖exp (t • A) * exp (t • B) - exp (bchTrunc 2 t A B)‖

/-- Definitional equation for `bchTwoErr`. -/
theorem bchTwoErr_def {𝒜 : Type*} [NormedRing 𝒜] [NormedAlgebra ℝ 𝒜]
    (t : ℝ) (A B : 𝒜) :
    bchTwoErr t A B = ‖exp (t • A) * exp (t • B) - exp (bchTrunc 2 t A B)‖ := by
  rw [bchTwoErr]

/-- Sharp third-order upper bound `B_1^{[2]}` for the second-order BCH truncation error. -/
noncomputable def bchTwoB1 {𝒜 : Type*} [NormedRing 𝒜] (t : ℝ) (A B : 𝒜) : ℝ :=
  (t ^ 3 / 6) * ‖adPow A 2 B‖ +
    (t ^ 3 / 12) * ‖adPow A 2 B + (B * (A * B - B * A) - (A * B - B * A) * B)‖

/-- Definitional equation for `bchTwoB1`. -/
theorem bchTwoB1_def {𝒜 : Type*} [NormedRing 𝒜] (t : ℝ) (A B : 𝒜) :
    bchTwoB1 t A B = (t ^ 3 / 6) * ‖adPow A 2 B‖ +
      (t ^ 3 / 12) * ‖adPow A 2 B + (B * (A * B - B * A) - (A * B - B * A) * B)‖ := by
  rw [bchTwoB1]

/-- Triangle-inequality third-order upper bound `B_2^{[2]}` for the second-order BCH truncation
error. -/
noncomputable def bchTwoB2 {𝒜 : Type*} [NormedRing 𝒜] (t : ℝ) (A B : 𝒜) : ℝ :=
  (t ^ 3 / 4) * ‖adPow A 2 B‖ + (t ^ 3 / 12) * ‖B * (A * B - B * A) - (A * B - B * A) * B‖

/-- Definitional equation for `bchTwoB2`. -/
theorem bchTwoB2_def {𝒜 : Type*} [NormedRing 𝒜] (t : ℝ) (A B : 𝒜) :
    bchTwoB2 t A B = (t ^ 3 / 4) * ‖adPow A 2 B‖ +
      (t ^ 3 / 12) * ‖B * (A * B - B * A) - (A * B - B * A) * B‖ := by
  rw [bchTwoB2]

/-- The second-order BCH truncation error is bounded by `B_1^{[2]}` for nonnegative `t` and
skew-adjoint generators. -/
theorem bch_two_err_le_B1 {𝒜 : Type*} [NormedRing 𝒜] [StarRing 𝒜] [CStarRing 𝒜]
    [NormedAlgebra ℝ 𝒜] [CompleteSpace 𝒜] {A B : 𝒜} (hA : A ∈ skewAdjoint 𝒜)
    (hB : B ∈ skewAdjoint 𝒜) {t : ℝ} (ht : 0 ≤ t) :
    bchTwoErr t A B ≤ bchTwoB1 t A B := by
  rw [bchTwoErr_def, bchTwoB1_def]
  exact bch_bound_two_sharp hA hB ht

/-- Comparison `B_1^{[2]} ≤ B_2^{[2]}` for nonnegative `t` via the triangle inequality. -/
theorem bchTwoB1_le_B2 {𝒜 : Type*} [NormedRing 𝒜] (A B : 𝒜) {t : ℝ} (ht : 0 ≤ t) :
    bchTwoB1 t A B ≤ bchTwoB2 t A B := by
  rw [bchTwoB1_def, bchTwoB2_def]
  have htri := norm_add_le (adPow A 2 B) (B * (A * B - B * A) - (A * B - B * A) * B)
  have hcoeff : 0 ≤ t ^ 3 / 12 := by positivity
  nlinarith

/-- The second-order BCH truncation error is bounded by `B_2^{[2]}` for nonnegative `t` and
skew-adjoint generators. -/
theorem bch_two_err_le_B2 {𝒜 : Type*} [NormedRing 𝒜] [StarRing 𝒜] [CStarRing 𝒜]
    [NormedAlgebra ℝ 𝒜] [CompleteSpace 𝒜] {A B : 𝒜} (hA : A ∈ skewAdjoint 𝒜)
    (hB : B ∈ skewAdjoint 𝒜) {t : ℝ} (ht : 0 ≤ t) :
    bchTwoErr t A B ≤ bchTwoB2 t A B :=
  (bch_two_err_le_B1 hA hB ht).trans (bchTwoB1_le_B2 A B ht)

end SecondOrderComparison

section ThirdOrderCoefficients

/-- Explicit formula for the third-order BCH truncation `Z^{[3]}(tA, tB)`. -/
theorem bchTrunc_three {𝒜 : Type*} [Ring 𝒜] [Algebra ℝ 𝒜] (t : ℝ) (A B : 𝒜) :
    bchTrunc 3 t A B =
      t • (A + B) + (t ^ 2 / 2) • (A * B - B * A) +
        (t ^ 3 / 12) • (adPow A 2 B - (B * (A * B - B * A) - (A * B - B * A) * B)) := by
  rw [bchTrunc_def, show Finset.Icc 1 3 = {1, 2, 3} by decide, Finset.sum_insert (by decide),
    Finset.sum_pair (by decide)]
  simp only [pow_one, bchPhi_one, bchPhi_two, bchPhi_three, adPow_succ, adPow_zero, smul_smul]
  rw [← add_assoc, mul_one_div, mul_one_div]

private theorem bracket_lin_3 {𝒜 : Type*} [Ring 𝒜] [Algebra ℝ 𝒜]
    (a₁ a₂ a₃ b₁ b₂ b₃ : ℝ) (X₁ X₂ X₃ : 𝒜) :
    (a₁ • X₁ + a₂ • X₂ + a₃ • X₃) * (b₁ • X₁ + b₂ • X₂ + b₃ • X₃) -
      (b₁ • X₁ + b₂ • X₂ + b₃ • X₃) * (a₁ • X₁ + a₂ • X₂ + a₃ • X₃) =
      (a₁ * b₂ - a₂ * b₁) • (X₁ * X₂ - X₂ * X₁) +
        (a₁ * b₃ - a₃ * b₁) • (X₁ * X₃ - X₃ * X₁) +
        (a₂ * b₃ - a₃ * b₂) • (X₂ * X₃ - X₃ * X₂) := by
  simp only [mul_add, add_mul, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_add, smul_sub,
    smul_smul, sub_smul]
  rw [mul_comm b₁ a₁, mul_comm b₁ a₂, mul_comm b₁ a₃, mul_comm b₂ a₁, mul_comm b₂ a₂,
    mul_comm b₂ a₃, mul_comm b₃ a₁, mul_comm b₃ a₂, mul_comm b₃ a₃]
  abel_nf

private theorem bracket_bilin_3 {𝒜 : Type*} [Ring 𝒜] [Algebra ℝ 𝒜]
    (a₁ a₂ a₃ b₁ b₂ b₃ : ℝ) (X₁ X₂ X₃ Y₁ Y₂ Y₃ : 𝒜) :
    (a₁ • X₁ + a₂ • X₂ + a₃ • X₃) * (b₁ • Y₁ + b₂ • Y₂ + b₃ • Y₃) -
      (b₁ • Y₁ + b₂ • Y₂ + b₃ • Y₃) * (a₁ • X₁ + a₂ • X₂ + a₃ • X₃) =
      (a₁ * b₁) • (X₁ * Y₁ - Y₁ * X₁) + (a₁ * b₂) • (X₁ * Y₂ - Y₂ * X₁) +
        (a₁ * b₃) • (X₁ * Y₃ - Y₃ * X₁) + (a₂ * b₁) • (X₂ * Y₁ - Y₁ * X₂) +
        (a₂ * b₂) • (X₂ * Y₂ - Y₂ * X₂) + (a₂ * b₃) • (X₂ * Y₃ - Y₃ * X₂) +
        (a₃ * b₁) • (X₃ * Y₁ - Y₁ * X₃) + (a₃ * b₂) • (X₃ * Y₂ - Y₂ * X₃) +
        (a₃ * b₃) • (X₃ * Y₃ - Y₃ * X₃) := by
  simp only [mul_add, add_mul, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_add, smul_sub,
    smul_smul]
  rw [mul_comm b₁ a₁, mul_comm b₁ a₂, mul_comm b₁ a₃, mul_comm b₂ a₁, mul_comm b₂ a₂,
    mul_comm b₂ a₃, mul_comm b₃ a₁, mul_comm b₃ a₂, mul_comm b₃ a₃]
  abel_nf

private theorem bchTrunc_three_phi {𝒜 : Type*} [Ring 𝒜] [Algebra ℝ 𝒜] (s : ℝ) (A B : 𝒜) :
    bchTrunc 3 s A B = s • bchPhi 1 A B + s ^ 2 • bchPhi 2 A B + s ^ 3 • bchPhi 3 A B := by
  rw [bchTrunc_def, show Finset.Icc 1 3 = {1, 2, 3} by decide, Finset.sum_insert (by decide),
    Finset.sum_pair (by decide), pow_one, add_assoc]

private theorem bchTruncDeriv_three_phi {𝒜 : Type*} [Ring 𝒜] [Algebra ℝ 𝒜] (s : ℝ) (A B : 𝒜) :
    bchTruncDeriv 3 s A B =
      (1 : ℝ) • bchPhi 1 A B + (2 * s) • bchPhi 2 A B + (3 * s ^ 2) • bchPhi 3 A B := by
  rw [bchTruncDeriv_def, show Finset.Icc 1 3 = {1, 2, 3} by decide, Finset.sum_insert (by decide),
    Finset.sum_pair (by decide)]
  simp [add_assoc]

private theorem adPow_bchTrunc_three_one {𝒜 : Type*} [Ring 𝒜] [Algebra ℝ 𝒜]
    (s : ℝ) (A B : 𝒜) :
    adPow (bchTrunc 3 s A B) 1 (bchTruncDeriv 3 s A B) =
      s ^ 2 • (bchPhi 1 A B * bchPhi 2 A B - bchPhi 2 A B * bchPhi 1 A B) +
        (2 * s ^ 3) • (bchPhi 1 A B * bchPhi 3 A B - bchPhi 3 A B * bchPhi 1 A B) +
        s ^ 4 • (bchPhi 2 A B * bchPhi 3 A B - bchPhi 3 A B * bchPhi 2 A B) := by
  rw [bchTrunc_three_phi, bchTruncDeriv_three_phi, adPow_succ, adPow_zero, bracket_lin_3]
  rw [show s * (2 * s) - s ^ 2 * 1 = s ^ 2 by ring,
    show s * (3 * s ^ 2) - s ^ 3 * 1 = 2 * s ^ 3 by ring,
    show s ^ 2 * (3 * s ^ 2) - s ^ 3 * (2 * s) = s ^ 4 by ring]

private theorem bchPhi_one_comm_two {𝒜 : Type*} [Ring 𝒜] [Algebra ℝ 𝒜] (A B : 𝒜) :
    bchPhi 1 A B * bchPhi 2 A B - bchPhi 2 A B * bchPhi 1 A B =
      (1 / 2 : ℝ) • (adPow A 2 B + adPow B 1 (A * B - B * A)) := by
  rw [bchPhi_one, bchPhi_two]
  simp only [adPow_succ, adPow_zero, Algebra.mul_smul_comm, Algebra.smul_mul_assoc, mul_add,
    add_mul, mul_sub, sub_mul, mul_assoc]
  module

private theorem bchResidual_three_phi {𝒜 : Type*} [Ring 𝒜] [Algebra ℝ 𝒜] (s : ℝ) (A B : 𝒜) :
    bchResidual 3 s A B =
      -(s ^ 3 • (bchPhi 1 A B * bchPhi 3 A B - bchPhi 3 A B * bchPhi 1 A B) +
        s ^ 4 • ((1 / 2 : ℝ) •
          (bchPhi 2 A B * bchPhi 3 A B - bchPhi 3 A B * bchPhi 2 A B))) := by
  rw [bchResidual_def, show Finset.range 3 = {0, 1, 2} by decide,
    show Finset.range (3 - 1) = {0, 1} by decide,
    Finset.sum_insert (by decide), Finset.sum_pair (by decide), Finset.sum_pair (by decide),
    adPow_bchTrunc_three_one, bchTruncDeriv_three_phi, bchPhi_one_comm_two, bchPhi_one,
    bchPhi_two, bchPhi_three, adPow_succ A 0 B]
  simp only [pow_zero, Nat.zero_add, Nat.reduceAdd, Nat.factorial_zero, Nat.factorial_one,
    Nat.factorial_two, Nat.cast_one, Nat.cast_ofNat, div_one, one_mul, one_smul, adPow_zero,
    pow_one, smul_add, smul_sub, smul_smul]
  rw [show 2 * s * (1 / 2) = s by ring,
    show s ^ 2 / 2 = s ^ 2 / 4 + s ^ 2 / 4 by ring,
    show 3 * s ^ 2 * (1 / 12) = s ^ 2 / 4 by ring,
    show (1 / 2 : ℝ) * (s ^ 2 * (1 / 2)) = s ^ 2 / 4 by ring,
    show (1 / 2 : ℝ) * (2 * s ^ 3) = s ^ 3 by ring,
    show (1 / 2 : ℝ) * s ^ 4 = s ^ 4 * (1 / 2) by ring,
    add_smul (s ^ 2 / 4) (s ^ 2 / 4) (adPow A 2 B)]
  abel_nf

private theorem bchCoeffR_three_three_eq_adPhi {𝒜 : Type*} [Ring 𝒜] [Algebra ℝ 𝒜] (A B : 𝒜) :
    bchCoeffR 3 3 A B = bchPhi 1 A B * bchPhi 3 A B - bchPhi 3 A B * bchPhi 1 A B := by
  have hpoly : ∀ s : ℝ, s ^ 3 • bchCoeffR 3 3 A B + s ^ 4 • bchCoeffR 3 4 A B =
      s ^ 3 • (bchPhi 1 A B * bchPhi 3 A B - bchPhi 3 A B * bchPhi 1 A B) +
        s ^ 4 • ((1 / 2 : ℝ) •
          (bchPhi 2 A B * bchPhi 3 A B - bchPhi 3 A B * bchPhi 2 A B)) := by
    intro s
    have h := bchResidual_eq_neg_sum_bchCoeffR (m := 3) (by decide) s A B
    rw [bchResidual_three_phi, show Finset.Icc 3 ((3 - 1) * 3 - 2) = {3, 4} by decide,
      Finset.sum_pair (by decide)] at h
    exact neg_inj.mp h.symm
  have h1 := hpoly 1
  have hm1 := hpoly (-1)
  calc bchCoeffR 3 3 A B
      = (1 / 2 : ℝ) • (((1 : ℝ) ^ 3 • bchCoeffR 3 3 A B + (1 : ℝ) ^ 4 • bchCoeffR 3 4 A B) -
          ((-1 : ℝ) ^ 3 • bchCoeffR 3 3 A B + (-1 : ℝ) ^ 4 • bchCoeffR 3 4 A B)) := by
        norm_num only [one_pow, one_smul]; module
    _ = (1 / 2 : ℝ) • (((1 : ℝ) ^ 3 • (bchPhi 1 A B * bchPhi 3 A B -
            bchPhi 3 A B * bchPhi 1 A B) +
          (1 : ℝ) ^ 4 • ((1 / 2 : ℝ) •
            (bchPhi 2 A B * bchPhi 3 A B - bchPhi 3 A B * bchPhi 2 A B))) -
          ((-1 : ℝ) ^ 3 • (bchPhi 1 A B * bchPhi 3 A B - bchPhi 3 A B * bchPhi 1 A B) +
          (-1 : ℝ) ^ 4 • ((1 / 2 : ℝ) •
            (bchPhi 2 A B * bchPhi 3 A B - bchPhi 3 A B * bchPhi 2 A B)))) := by rw [h1, hm1]
    _ = bchPhi 1 A B * bchPhi 3 A B - bchPhi 3 A B * bchPhi 1 A B := by
        norm_num only [one_pow, one_smul]; module

private theorem bchCoeffR_three_four_eq_adPhi {𝒜 : Type*} [Ring 𝒜] [Algebra ℝ 𝒜] (A B : 𝒜) :
    bchCoeffR 3 4 A B =
      (1 / 2 : ℝ) • (bchPhi 2 A B * bchPhi 3 A B - bchPhi 3 A B * bchPhi 2 A B) := by
  have hpoly : ∀ s : ℝ, s ^ 3 • bchCoeffR 3 3 A B + s ^ 4 • bchCoeffR 3 4 A B =
      s ^ 3 • (bchPhi 1 A B * bchPhi 3 A B - bchPhi 3 A B * bchPhi 1 A B) +
        s ^ 4 • ((1 / 2 : ℝ) •
          (bchPhi 2 A B * bchPhi 3 A B - bchPhi 3 A B * bchPhi 2 A B)) := by
    intro s
    have h := bchResidual_eq_neg_sum_bchCoeffR (m := 3) (by decide) s A B
    rw [bchResidual_three_phi, show Finset.Icc 3 ((3 - 1) * 3 - 2) = {3, 4} by decide,
      Finset.sum_pair (by decide)] at h
    exact neg_inj.mp h.symm
  have h1 := hpoly 1
  simp only [bchCoeffR_three_three_eq_adPhi, one_pow, one_smul] at h1
  exact add_left_cancel h1

/-- Explicit Hall-basis formula for the residual coefficient `r_3(A, B)` at `m = 3`. -/
theorem bchCoeffR_three_three {𝒜 : Type*} [Ring 𝒜] [Algebra ℝ 𝒜] (A B : 𝒜) :
    bchCoeffR 3 3 A B = (1 / 12 : ℝ) • (adPow A 3 B - adPow B 2 (A * B - B * A)) := by
  rw [bchCoeffR_three_three_eq_adPhi, bchPhi_one, bchPhi_three]
  simp only [adPow_succ, adPow_zero, Algebra.mul_smul_comm, Algebra.smul_mul_assoc, mul_add,
    add_mul, mul_sub, sub_mul, mul_assoc]
  module

/-- Explicit Hall-basis formula for the adjoint coefficient `f_3^{(2)}(A, B)` at `m = 3`. -/
theorem bchCoeffF_three_two_three {𝒜 : Type*} [Ring 𝒜] [Algebra ℝ 𝒜] (A B : 𝒜) :
    bchCoeffF 3 2 3 A B =
      (1 / 2 : ℝ) • (adPow A 3 B + 2 • adPow B 1 (adPow A 2 B) + adPow B 2 (A * B - B * A)) := by
  rw [bchCoeffF_leading (m := 3) (by decide) A B]
  simp only [Nat.reduceSub, adPow_succ, adPow_zero, mul_add, add_mul, mul_sub, sub_mul, mul_assoc,
    two_smul]
  module

private theorem comm_eq_adPow_sub {𝒜 : Type*} [Ring 𝒜] (U V₁ V₂ : 𝒜) :
    U * (V₁ - V₂) - (V₁ - V₂) * U = adPow U 1 V₁ - adPow U 1 V₂ := by
  simp only [adPow_succ, adPow_zero]
  noncomm_ring

private theorem comm_eq_adPow_add {𝒜 : Type*} [Ring 𝒜] (U V₁ V₂ : 𝒜) :
    U * (V₁ + V₂) - (V₁ + V₂) * U = adPow U 1 V₁ + adPow U 1 V₂ := by
  simp only [adPow_succ, adPow_zero]
  noncomm_ring

private theorem comm_sub_comm_eq_adPow {𝒜 : Type*} [Ring 𝒜] (U₁ U₂ V₁ V₂ : 𝒜) :
    (U₁ - U₂) * (V₁ - V₂) - (V₁ - V₂) * (U₁ - U₂) =
      adPow U₁ 1 V₁ - adPow U₁ 1 V₂ - adPow U₂ 1 V₁ + adPow U₂ 1 V₂ := by
  simp only [adPow_succ, adPow_zero]
  noncomm_ring

private theorem comm_adPow_one_sub {𝒜 : Type*} [Ring 𝒜] (U V₁ V₂ : 𝒜) :
    U * (adPow U 1 V₁ - adPow U 1 V₂) - (adPow U 1 V₁ - adPow U 1 V₂) * U =
      adPow U 2 V₁ - adPow U 2 V₂ := by
  simp only [adPow_succ, adPow_zero]
  noncomm_ring

private theorem smul_comm_smul {𝒜 : Type*} [Ring 𝒜] [Algebra ℝ 𝒜]
    (a b : ℝ) (X Y : 𝒜) :
    (a • X) * (b • Y) - (b • Y) * (a • X) = (a * b) • (X * Y - Y * X) := by
  simp only [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_sub, smul_smul]
  rw [mul_comm b a]

/-- Explicit Hall-basis formula for the residual coefficient `r_4(A, B)` at `m = 3`. -/
theorem bchCoeffR_three_four {𝒜 : Type*} [Ring 𝒜] [Algebra ℝ 𝒜] (A B : 𝒜) :
    bchCoeffR 3 4 A B =
      (1 / 48 : ℝ) •
        (adPow (A * B - B * A) 1 (adPow A 2 B) -
          adPow (A * B - B * A) 1 (adPow B 1 (A * B - B * A))) := by
  rw [bchCoeffR_three_four_eq_adPhi, bchPhi_two, bchPhi_three, smul_comm_smul,
    comm_eq_adPow_sub, smul_smul]
  norm_num

private theorem adPow_bchTrunc_three_two_phi {𝒜 : Type*} [Ring 𝒜] [Algebra ℝ 𝒜]
    (s : ℝ) (A B : 𝒜) :
    adPow (bchTrunc 3 s A B) 2 (bchTruncDeriv 3 s A B) =
      s ^ 3 • (bchPhi 1 A B * (bchPhi 1 A B * bchPhi 2 A B - bchPhi 2 A B * bchPhi 1 A B) -
          (bchPhi 1 A B * bchPhi 2 A B - bchPhi 2 A B * bchPhi 1 A B) * bchPhi 1 A B) +
        s ^ 4 • ((2 : ℝ) • (bchPhi 1 A B *
              (bchPhi 1 A B * bchPhi 3 A B - bchPhi 3 A B * bchPhi 1 A B) -
            (bchPhi 1 A B * bchPhi 3 A B - bchPhi 3 A B * bchPhi 1 A B) * bchPhi 1 A B) +
          (bchPhi 2 A B * (bchPhi 1 A B * bchPhi 2 A B - bchPhi 2 A B * bchPhi 1 A B) -
            (bchPhi 1 A B * bchPhi 2 A B - bchPhi 2 A B * bchPhi 1 A B) * bchPhi 2 A B)) +
        s ^ 5 • ((3 : ℝ) • (bchPhi 2 A B *
              (bchPhi 1 A B * bchPhi 3 A B - bchPhi 3 A B * bchPhi 1 A B) -
            (bchPhi 1 A B * bchPhi 3 A B - bchPhi 3 A B * bchPhi 1 A B) * bchPhi 2 A B)) +
        s ^ 6 • ((bchPhi 2 A B * (bchPhi 2 A B * bchPhi 3 A B - bchPhi 3 A B * bchPhi 2 A B) -
            (bchPhi 2 A B * bchPhi 3 A B - bchPhi 3 A B * bchPhi 2 A B) * bchPhi 2 A B) +
          (2 : ℝ) • (bchPhi 3 A B * (bchPhi 1 A B * bchPhi 3 A B - bchPhi 3 A B * bchPhi 1 A B) -
            (bchPhi 1 A B * bchPhi 3 A B - bchPhi 3 A B * bchPhi 1 A B) * bchPhi 3 A B)) +
        s ^ 7 • (bchPhi 3 A B * (bchPhi 2 A B * bchPhi 3 A B - bchPhi 3 A B * bchPhi 2 A B) -
          (bchPhi 2 A B * bchPhi 3 A B - bchPhi 3 A B * bchPhi 2 A B) * bchPhi 3 A B) := by
  rw [adPow_succ, adPow_bchTrunc_three_one, bchTrunc_three_phi, bracket_bilin_3]
  have hjac :
      bchPhi 1 A B * (bchPhi 2 A B * bchPhi 3 A B - bchPhi 3 A B * bchPhi 2 A B) -
          (bchPhi 2 A B * bchPhi 3 A B - bchPhi 3 A B * bchPhi 2 A B) * bchPhi 1 A B +
        (bchPhi 3 A B * (bchPhi 1 A B * bchPhi 2 A B - bchPhi 2 A B * bchPhi 1 A B) -
          (bchPhi 1 A B * bchPhi 2 A B - bchPhi 2 A B * bchPhi 1 A B) * bchPhi 3 A B) =
        bchPhi 2 A B * (bchPhi 1 A B * bchPhi 3 A B - bchPhi 3 A B * bchPhi 1 A B) -
          (bchPhi 1 A B * bchPhi 3 A B - bchPhi 3 A B * bchPhi 1 A B) * bchPhi 2 A B := by
    noncomm_ring
  rw [show s * s ^ 2 = s ^ 3 by ring,
    show s * (2 * s ^ 3) = s ^ 4 * 2 by ring,
    show s * s ^ 4 = s ^ 5 by ring,
    show s ^ 2 * s ^ 2 = s ^ 4 by ring,
    show s ^ 2 * (2 * s ^ 3) = s ^ 5 * 2 by ring,
    show s ^ 2 * s ^ 4 = s ^ 6 by ring,
    show s ^ 3 * s ^ 2 = s ^ 5 by ring,
    show s ^ 3 * (2 * s ^ 3) = s ^ 6 * 2 by ring,
    show s ^ 3 * s ^ 4 = s ^ 7 by ring,
    mul_smul, mul_smul, mul_smul,
    smul_add (s ^ 4), smul_add (s ^ 6)]
  have hs5 : s ^ 5 • (bchPhi 1 A B * (bchPhi 2 A B * bchPhi 3 A B - bchPhi 3 A B * bchPhi 2 A B) -
        (bchPhi 2 A B * bchPhi 3 A B - bchPhi 3 A B * bchPhi 2 A B) * bchPhi 1 A B) +
      s ^ 5 • (bchPhi 3 A B * (bchPhi 1 A B * bchPhi 2 A B - bchPhi 2 A B * bchPhi 1 A B) -
        (bchPhi 1 A B * bchPhi 2 A B - bchPhi 2 A B * bchPhi 1 A B) * bchPhi 3 A B) =
      s ^ 5 • (bchPhi 2 A B * (bchPhi 1 A B * bchPhi 3 A B - bchPhi 3 A B * bchPhi 1 A B) -
        (bchPhi 1 A B * bchPhi 3 A B - bchPhi 3 A B * bchPhi 1 A B) * bchPhi 2 A B) := by
    rw [← smul_add, hjac]
  have hs5' : s ^ 5 • (bchPhi 2 A B *
          (bchPhi 1 A B * bchPhi 3 A B - bchPhi 3 A B * bchPhi 1 A B) -
        (bchPhi 1 A B * bchPhi 3 A B - bchPhi 3 A B * bchPhi 1 A B) * bchPhi 2 A B) +
      s ^ 5 • (2 : ℝ) • (bchPhi 2 A B *
          (bchPhi 1 A B * bchPhi 3 A B - bchPhi 3 A B * bchPhi 1 A B) -
        (bchPhi 1 A B * bchPhi 3 A B - bchPhi 3 A B * bchPhi 1 A B) * bchPhi 2 A B) =
      s ^ 5 • (3 : ℝ) • (bchPhi 2 A B *
          (bchPhi 1 A B * bchPhi 3 A B - bchPhi 3 A B * bchPhi 1 A B) -
        (bchPhi 1 A B * bchPhi 3 A B - bchPhi 3 A B * bchPhi 1 A B) * bchPhi 2 A B) := by
    rw [← smul_add]; congr 1; module
  rw [← hs5', ← hs5]
  abel_nf

private theorem bchCoeffF_three_two_three_eq_adPhi {𝒜 : Type*} [Ring 𝒜] [Algebra ℝ 𝒜]
    (A B : 𝒜) :
    bchCoeffF 3 2 3 A B =
      bchPhi 1 A B * (bchPhi 1 A B * bchPhi 2 A B - bchPhi 2 A B * bchPhi 1 A B) -
        (bchPhi 1 A B * bchPhi 2 A B - bchPhi 2 A B * bchPhi 1 A B) * bchPhi 1 A B := by
  rw [bchCoeffF_three_two_three, bchPhi_one_comm_two, bchPhi_one]
  simp only [adPow_succ, adPow_zero, Algebra.mul_smul_comm, Algebra.smul_mul_assoc, mul_add,
    add_mul, mul_sub, sub_mul, mul_assoc, two_smul]
  module

private theorem bchCoeffF_three_two_poly {𝒜 : Type*} [Ring 𝒜] [Algebra ℝ 𝒜]
    (A B : 𝒜) (s : ℝ) :
    s ^ 4 • bchCoeffF 3 2 4 A B + s ^ 5 • bchCoeffF 3 2 5 A B +
        s ^ 6 • bchCoeffF 3 2 6 A B + s ^ 7 • bchCoeffF 3 2 7 A B =
      s ^ 4 • ((2 : ℝ) • (bchPhi 1 A B *
              (bchPhi 1 A B * bchPhi 3 A B - bchPhi 3 A B * bchPhi 1 A B) -
            (bchPhi 1 A B * bchPhi 3 A B - bchPhi 3 A B * bchPhi 1 A B) * bchPhi 1 A B) +
          (bchPhi 2 A B * (bchPhi 1 A B * bchPhi 2 A B - bchPhi 2 A B * bchPhi 1 A B) -
            (bchPhi 1 A B * bchPhi 2 A B - bchPhi 2 A B * bchPhi 1 A B) * bchPhi 2 A B)) +
        s ^ 5 • ((3 : ℝ) • (bchPhi 2 A B *
              (bchPhi 1 A B * bchPhi 3 A B - bchPhi 3 A B * bchPhi 1 A B) -
            (bchPhi 1 A B * bchPhi 3 A B - bchPhi 3 A B * bchPhi 1 A B) * bchPhi 2 A B)) +
        s ^ 6 • ((bchPhi 2 A B * (bchPhi 2 A B * bchPhi 3 A B - bchPhi 3 A B * bchPhi 2 A B) -
            (bchPhi 2 A B * bchPhi 3 A B - bchPhi 3 A B * bchPhi 2 A B) * bchPhi 2 A B) +
          (2 : ℝ) • (bchPhi 3 A B * (bchPhi 1 A B * bchPhi 3 A B - bchPhi 3 A B * bchPhi 1 A B) -
            (bchPhi 1 A B * bchPhi 3 A B - bchPhi 3 A B * bchPhi 1 A B) * bchPhi 3 A B)) +
        s ^ 7 • (bchPhi 3 A B * (bchPhi 2 A B * bchPhi 3 A B - bchPhi 3 A B * bchPhi 2 A B) -
          (bchPhi 2 A B * bchPhi 3 A B - bchPhi 3 A B * bchPhi 2 A B) * bchPhi 3 A B) := by
  have h := adPow_bchTrunc_pred_eq_sum_bchCoeffF (m := 3) (by decide) s A B
  rw [show 3 - 1 = 2 by decide, show Finset.Icc 3 (3 ^ 2 - 2) = {3, 4, 5, 6, 7} by decide,
    Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_pair (by decide),
    adPow_bchTrunc_three_two_phi, bchCoeffF_three_two_three_eq_adPhi] at h
  simp only [add_assoc] at h ⊢
  exact add_left_cancel h.symm

private theorem poly_extract_even4 {M : Type*} [AddCommGroup M] [Module ℝ M]
    (x₄ x₅ x₆ x₇ y₄ y₅ y₆ y₇ : M)
    (hp : ∀ s : ℝ, s ^ 4 • x₄ + s ^ 5 • x₅ + s ^ 6 • x₆ + s ^ 7 • x₇ =
      s ^ 4 • y₄ + s ^ 5 • y₅ + s ^ 6 • y₆ + s ^ 7 • y₇) :
    x₄ = y₄ ∧ x₆ = y₆ := by
  have h1 := hp 1
  have hm1 := hp (-1)
  have h2 := hp 2
  have hm2 := hp (-2)
  have he1 : x₄ + x₆ = y₄ + y₆ := by
    calc x₄ + x₆
        = (1 / 2 : ℝ) • (((1 : ℝ) ^ 4 • x₄ + (1 : ℝ) ^ 5 • x₅ + (1 : ℝ) ^ 6 • x₆ +
            (1 : ℝ) ^ 7 • x₇) + ((-1 : ℝ) ^ 4 • x₄ + (-1 : ℝ) ^ 5 • x₅ +
            (-1 : ℝ) ^ 6 • x₆ + (-1 : ℝ) ^ 7 • x₇)) := by
          norm_num only [one_pow, one_smul]; module
      _ = (1 / 2 : ℝ) • (((1 : ℝ) ^ 4 • y₄ + (1 : ℝ) ^ 5 • y₅ + (1 : ℝ) ^ 6 • y₆ +
            (1 : ℝ) ^ 7 • y₇) + ((-1 : ℝ) ^ 4 • y₄ + (-1 : ℝ) ^ 5 • y₅ +
            (-1 : ℝ) ^ 6 • y₆ + (-1 : ℝ) ^ 7 • y₇)) := by rw [h1, hm1]
      _ = y₄ + y₆ := by norm_num only [one_pow, one_smul]; module
  have he2 : (16 : ℝ) • x₄ + (64 : ℝ) • x₆ = (16 : ℝ) • y₄ + (64 : ℝ) • y₆ := by
    calc (16 : ℝ) • x₄ + (64 : ℝ) • x₆
        = (1 / 2 : ℝ) • (((2 : ℝ) ^ 4 • x₄ + (2 : ℝ) ^ 5 • x₅ + (2 : ℝ) ^ 6 • x₆ +
            (2 : ℝ) ^ 7 • x₇) + ((-2 : ℝ) ^ 4 • x₄ + (-2 : ℝ) ^ 5 • x₅ +
            (-2 : ℝ) ^ 6 • x₆ + (-2 : ℝ) ^ 7 • x₇)) := by
          norm_num only; module
      _ = (1 / 2 : ℝ) • (((2 : ℝ) ^ 4 • y₄ + (2 : ℝ) ^ 5 • y₅ + (2 : ℝ) ^ 6 • y₆ +
            (2 : ℝ) ^ 7 • y₇) + ((-2 : ℝ) ^ 4 • y₄ + (-2 : ℝ) ^ 5 • y₅ +
            (-2 : ℝ) ^ 6 • y₆ + (-2 : ℝ) ^ 7 • y₇)) := by rw [h2, hm2]
      _ = (16 : ℝ) • y₄ + (64 : ℝ) • y₆ := by norm_num only; module
  refine ⟨?_, ?_⟩
  · calc x₄
        = (4 / 3 : ℝ) • (x₄ + x₆) - (1 / 48 : ℝ) • ((16 : ℝ) • x₄ + (64 : ℝ) • x₆) := by module
      _ = (4 / 3 : ℝ) • (y₄ + y₆) - (1 / 48 : ℝ) • ((16 : ℝ) • y₄ + (64 : ℝ) • y₆) := by
          rw [he1, he2]
      _ = y₄ := by module
  · calc x₆
        = (1 / 48 : ℝ) • ((16 : ℝ) • x₄ + (64 : ℝ) • x₆) - (1 / 3 : ℝ) • (x₄ + x₆) := by module
      _ = (1 / 48 : ℝ) • ((16 : ℝ) • y₄ + (64 : ℝ) • y₆) - (1 / 3 : ℝ) • (y₄ + y₆) := by
          rw [he1, he2]
      _ = y₆ := by module

private theorem poly_extract_odd4 {M : Type*} [AddCommGroup M] [Module ℝ M]
    (x₄ x₅ x₆ x₇ y₄ y₅ y₆ y₇ : M)
    (hp : ∀ s : ℝ, s ^ 4 • x₄ + s ^ 5 • x₅ + s ^ 6 • x₆ + s ^ 7 • x₇ =
      s ^ 4 • y₄ + s ^ 5 • y₅ + s ^ 6 • y₆ + s ^ 7 • y₇) :
    x₅ = y₅ ∧ x₇ = y₇ := by
  have h1 := hp 1
  have hm1 := hp (-1)
  have h2 := hp 2
  have hm2 := hp (-2)
  have ho1 : x₅ + x₇ = y₅ + y₇ := by
    calc x₅ + x₇
        = (1 / 2 : ℝ) • (((1 : ℝ) ^ 4 • x₄ + (1 : ℝ) ^ 5 • x₅ + (1 : ℝ) ^ 6 • x₆ +
            (1 : ℝ) ^ 7 • x₇) - ((-1 : ℝ) ^ 4 • x₄ + (-1 : ℝ) ^ 5 • x₅ +
            (-1 : ℝ) ^ 6 • x₆ + (-1 : ℝ) ^ 7 • x₇)) := by
          norm_num only [one_pow, one_smul]; module
      _ = (1 / 2 : ℝ) • (((1 : ℝ) ^ 4 • y₄ + (1 : ℝ) ^ 5 • y₅ + (1 : ℝ) ^ 6 • y₆ +
            (1 : ℝ) ^ 7 • y₇) - ((-1 : ℝ) ^ 4 • y₄ + (-1 : ℝ) ^ 5 • y₅ +
            (-1 : ℝ) ^ 6 • y₆ + (-1 : ℝ) ^ 7 • y₇)) := by rw [h1, hm1]
      _ = y₅ + y₇ := by norm_num only [one_pow, one_smul]; module
  have ho2 : (32 : ℝ) • x₅ + (128 : ℝ) • x₇ = (32 : ℝ) • y₅ + (128 : ℝ) • y₇ := by
    calc (32 : ℝ) • x₅ + (128 : ℝ) • x₇
        = (1 / 2 : ℝ) • (((2 : ℝ) ^ 4 • x₄ + (2 : ℝ) ^ 5 • x₅ + (2 : ℝ) ^ 6 • x₆ +
            (2 : ℝ) ^ 7 • x₇) - ((-2 : ℝ) ^ 4 • x₄ + (-2 : ℝ) ^ 5 • x₅ +
            (-2 : ℝ) ^ 6 • x₆ + (-2 : ℝ) ^ 7 • x₇)) := by
          norm_num only; module
      _ = (1 / 2 : ℝ) • (((2 : ℝ) ^ 4 • y₄ + (2 : ℝ) ^ 5 • y₅ + (2 : ℝ) ^ 6 • y₆ +
            (2 : ℝ) ^ 7 • y₇) - ((-2 : ℝ) ^ 4 • y₄ + (-2 : ℝ) ^ 5 • y₅ +
            (-2 : ℝ) ^ 6 • y₆ + (-2 : ℝ) ^ 7 • y₇)) := by rw [h2, hm2]
      _ = (32 : ℝ) • y₅ + (128 : ℝ) • y₇ := by norm_num only; module
  refine ⟨?_, ?_⟩
  · calc x₅
        = (4 / 3 : ℝ) • (x₅ + x₇) - (1 / 96 : ℝ) • ((32 : ℝ) • x₅ + (128 : ℝ) • x₇) := by module
      _ = (4 / 3 : ℝ) • (y₅ + y₇) - (1 / 96 : ℝ) • ((32 : ℝ) • y₅ + (128 : ℝ) • y₇) := by
          rw [ho1, ho2]
      _ = y₅ := by module
  · calc x₇
        = (1 / 96 : ℝ) • ((32 : ℝ) • x₅ + (128 : ℝ) • x₇) - (1 / 3 : ℝ) • (x₅ + x₇) := by module
      _ = (1 / 96 : ℝ) • ((32 : ℝ) • y₅ + (128 : ℝ) • y₇) - (1 / 3 : ℝ) • (y₅ + y₇) := by
          rw [ho1, ho2]
      _ = y₇ := by module

private theorem bchCoeffF_three_two_four_eq_adPhi {𝒜 : Type*} [Ring 𝒜] [Algebra ℝ 𝒜]
    (A B : 𝒜) :
    bchCoeffF 3 2 4 A B =
      (2 : ℝ) • (bchPhi 1 A B * (bchPhi 1 A B * bchPhi 3 A B - bchPhi 3 A B * bchPhi 1 A B) -
          (bchPhi 1 A B * bchPhi 3 A B - bchPhi 3 A B * bchPhi 1 A B) * bchPhi 1 A B) +
        (bchPhi 2 A B * (bchPhi 1 A B * bchPhi 2 A B - bchPhi 2 A B * bchPhi 1 A B) -
          (bchPhi 1 A B * bchPhi 2 A B - bchPhi 2 A B * bchPhi 1 A B) * bchPhi 2 A B) :=
  (poly_extract_even4 _ _ _ _ _ _ _ _ (bchCoeffF_three_two_poly A B)).1

private theorem bchCoeffF_three_two_six_eq_adPhi {𝒜 : Type*} [Ring 𝒜] [Algebra ℝ 𝒜]
    (A B : 𝒜) :
    bchCoeffF 3 2 6 A B =
      (bchPhi 2 A B * (bchPhi 2 A B * bchPhi 3 A B - bchPhi 3 A B * bchPhi 2 A B) -
          (bchPhi 2 A B * bchPhi 3 A B - bchPhi 3 A B * bchPhi 2 A B) * bchPhi 2 A B) +
        (2 : ℝ) • (bchPhi 3 A B * (bchPhi 1 A B * bchPhi 3 A B - bchPhi 3 A B * bchPhi 1 A B) -
          (bchPhi 1 A B * bchPhi 3 A B - bchPhi 3 A B * bchPhi 1 A B) * bchPhi 3 A B) :=
  (poly_extract_even4 _ _ _ _ _ _ _ _ (bchCoeffF_three_two_poly A B)).2

private theorem bchCoeffF_three_two_five_eq_adPhi {𝒜 : Type*} [Ring 𝒜] [Algebra ℝ 𝒜]
    (A B : 𝒜) :
    bchCoeffF 3 2 5 A B =
      (3 : ℝ) • (bchPhi 2 A B * (bchPhi 1 A B * bchPhi 3 A B - bchPhi 3 A B * bchPhi 1 A B) -
        (bchPhi 1 A B * bchPhi 3 A B - bchPhi 3 A B * bchPhi 1 A B) * bchPhi 2 A B) :=
  (poly_extract_odd4 _ _ _ _ _ _ _ _ (bchCoeffF_three_two_poly A B)).1

private theorem bchCoeffF_three_two_seven_eq_adPhi {𝒜 : Type*} [Ring 𝒜] [Algebra ℝ 𝒜]
    (A B : 𝒜) :
    bchCoeffF 3 2 7 A B =
      bchPhi 3 A B * (bchPhi 2 A B * bchPhi 3 A B - bchPhi 3 A B * bchPhi 2 A B) -
        (bchPhi 2 A B * bchPhi 3 A B - bchPhi 3 A B * bchPhi 2 A B) * bchPhi 3 A B :=
  (poly_extract_odd4 _ _ _ _ _ _ _ _ (bchCoeffF_three_two_poly A B)).2

private theorem ad_A_adPow_B2 {𝒜 : Type*} [Ring 𝒜] (A B : 𝒜) :
    A * adPow B 2 (A * B - B * A) - adPow B 2 (A * B - B * A) * A =
      adPow B 2 (adPow A 2 B) + adPow (A * B - B * A) 1 (adPow B 1 (A * B - B * A)) := by
  simp only [adPow_succ, adPow_zero]
  noncomm_ring

/-- Explicit Hall-basis formula for the adjoint coefficient `f_4^{(2)}(A, B)` at `m = 3`. -/
theorem bchCoeffF_three_two_four {𝒜 : Type*} [Ring 𝒜] [Algebra ℝ 𝒜] (A B : 𝒜) :
    bchCoeffF 3 2 4 A B =
      (1 / 6 : ℝ) • (adPow A 4 B + adPow B 1 (adPow A 3 B) - adPow B 2 (adPow A 2 B) -
          adPow B 3 (A * B - B * A)) +
        (1 / 4 : ℝ) • adPow (A * B - B * A) 1 (adPow A 2 B) +
        (1 / 12 : ℝ) • adPow (A * B - B * A) 1 (adPow B 1 (A * B - B * A)) := by
  rw [bchCoeffF_three_two_four_eq_adPhi, ← bchCoeffR_three_three_eq_adPhi, bchCoeffR_three_three,
    bchPhi_one_comm_two, bchPhi_one, bchPhi_two]
  have h1 : (A + B) * ((1 / 12 : ℝ) • (adPow A 3 B - adPow B 2 (A * B - B * A))) -
      ((1 / 12 : ℝ) • (adPow A 3 B - adPow B 2 (A * B - B * A))) * (A + B) =
      (1 / 12 : ℝ) • (adPow A 4 B + adPow B 1 (adPow A 3 B) - adPow B 2 (adPow A 2 B) -
        adPow (A * B - B * A) 1 (adPow B 1 (A * B - B * A)) -
        adPow B 3 (A * B - B * A)) := by
    simp only [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, ← smul_sub]
    congr 1
    have hsplit : (A + B) * (adPow A 3 B - adPow B 2 (A * B - B * A)) -
        (adPow A 3 B - adPow B 2 (A * B - B * A)) * (A + B) =
        (A * adPow A 3 B - adPow A 3 B * A) +
          (B * adPow A 3 B - adPow A 3 B * B) -
          (A * adPow B 2 (A * B - B * A) - adPow B 2 (A * B - B * A) * A) -
          (B * adPow B 2 (A * B - B * A) - adPow B 2 (A * B - B * A) * B) := by
      noncomm_ring
    rw [hsplit, show A * adPow A 3 B - adPow A 3 B * A = adPow A 4 B by simp [adPow_succ],
      show B * adPow A 3 B - adPow A 3 B * B = adPow B 1 (adPow A 3 B) by simp [adPow_succ],
      show B * adPow B 2 (A * B - B * A) - adPow B 2 (A * B - B * A) * B =
        adPow B 3 (A * B - B * A) by simp [adPow_succ],
      ad_A_adPow_B2]
    abel_nf
  have h2 : ((1 / 2 : ℝ) • (A * B - B * A)) *
        ((1 / 2 : ℝ) • (adPow A 2 B + adPow B 1 (A * B - B * A))) -
      ((1 / 2 : ℝ) • (adPow A 2 B + adPow B 1 (A * B - B * A))) *
        ((1 / 2 : ℝ) • (A * B - B * A)) =
      (1 / 4 : ℝ) • (adPow (A * B - B * A) 1 (adPow A 2 B) +
        adPow (A * B - B * A) 1 (adPow B 1 (A * B - B * A))) := by
    rw [smul_comm_smul, comm_eq_adPow_add, show (1 / 2 : ℝ) * (1 / 2) = 1 / 4 by norm_num]
  rw [h1, h2]
  module

/-- Explicit Hall-basis formula for the adjoint coefficient `f_5^{(2)}(A, B)` at `m = 3`. -/
theorem bchCoeffF_three_two_five {𝒜 : Type*} [Ring 𝒜] [Algebra ℝ 𝒜] (A B : 𝒜) :
    bchCoeffF 3 2 5 A B =
      (1 / 8 : ℝ) •
        (adPow (A * B - B * A) 1 (adPow A 3 B) -
          adPow (A * B - B * A) 1 (adPow B 2 (A * B - B * A))) := by
  rw [bchCoeffF_three_two_five_eq_adPhi, ← bchCoeffR_three_three_eq_adPhi, bchCoeffR_three_three,
    bchPhi_two, smul_comm_smul, comm_eq_adPow_sub, smul_smul]
  norm_num

private theorem bchPhi_two_comm_three {𝒜 : Type*} [Ring 𝒜] [Algebra ℝ 𝒜] (A B : 𝒜) :
    bchPhi 2 A B * bchPhi 3 A B - bchPhi 3 A B * bchPhi 2 A B =
      (1 / 24 : ℝ) • (adPow (A * B - B * A) 1 (adPow A 2 B) -
        adPow (A * B - B * A) 1 (adPow B 1 (A * B - B * A))) := by
  have h := congrArg ((2 : ℝ) • ·) (bchCoeffR_three_four A B)
  rw [bchCoeffR_three_four_eq_adPhi, smul_smul, smul_smul] at h
  norm_num only [one_smul] at h
  exact h

/-- Explicit Hall-basis formula for the adjoint coefficient `f_6^{(2)}(A, B)` at `m = 3`. -/
theorem bchCoeffF_three_two_six {𝒜 : Type*} [Ring 𝒜] [Algebra ℝ 𝒜] (A B : 𝒜) :
    bchCoeffF 3 2 6 A B =
      (1 / 48 : ℝ) •
          (adPow (A * B - B * A) 2 (adPow A 2 B) -
            adPow (A * B - B * A) 2 (adPow B 1 (A * B - B * A))) +
        (1 / 72 : ℝ) •
          (adPow (adPow A 2 B) 1 (adPow A 3 B) -
            adPow (adPow A 2 B) 1 (adPow B 2 (A * B - B * A)) -
            adPow (adPow B 1 (A * B - B * A)) 1 (adPow A 3 B) +
            adPow (adPow B 1 (A * B - B * A)) 1 (adPow B 2 (A * B - B * A))) := by
  rw [bchCoeffF_three_two_six_eq_adPhi, bchPhi_two_comm_three, ← bchCoeffR_three_three_eq_adPhi,
    bchCoeffR_three_three, bchPhi_two, bchPhi_three, smul_comm_smul, smul_comm_smul,
    comm_adPow_one_sub, comm_sub_comm_eq_adPow, smul_smul,
    show (1 / 2 : ℝ) * (1 / 24) = 1 / 48 by norm_num,
    show (2 : ℝ) * (1 / 12 * (1 / 12)) = 1 / 72 by norm_num]

/-- Explicit Hall-basis formula for the adjoint coefficient `f_7^{(2)}(A, B)` at `m = 3`. -/
theorem bchCoeffF_three_two_seven {𝒜 : Type*} [Ring 𝒜] [Algebra ℝ 𝒜] (A B : 𝒜) :
    bchCoeffF 3 2 7 A B =
      (1 / 288 : ℝ) •
        (adPow (adPow A 2 B) 1 (adPow (A * B - B * A) 1 (adPow A 2 B)) -
          adPow (adPow A 2 B) 1 (adPow (A * B - B * A) 1 (adPow B 1 (A * B - B * A))) -
          adPow (adPow B 1 (A * B - B * A)) 1 (adPow (A * B - B * A) 1 (adPow A 2 B)) +
          adPow (adPow B 1 (A * B - B * A)) 1
            (adPow (A * B - B * A) 1 (adPow B 1 (A * B - B * A)))) := by
  rw [bchCoeffF_three_two_seven_eq_adPhi, bchPhi_two_comm_three, bchPhi_three, smul_comm_smul,
    comm_sub_comm_eq_adPow, show (1 / 12 : ℝ) * (1 / 24) = 1 / 288 by norm_num]

end ThirdOrderCoefficients

section ThirdOrderBounds

/-- Explicit fourth-order Hall-basis coefficient `C_4^{[3]}(A, B)` in `B_1^{[3]}`. -/
noncomputable def bchThreeC4 {𝒜 : Type*} [NormedRing 𝒜] (A B : 𝒜) : ℝ :=
  (1 / 48 : ℝ) * ‖-adPow A 3 B + adPow B 2 (A * B - B * A)‖ +
    (1 / 24 : ℝ) * ‖adPow A 3 B‖ +
    (1 / 48 : ℝ) * ‖adPow A 3 B + 2 • adPow B 1 (adPow A 2 B) + adPow B 2 (A * B - B * A)‖

/-- Definitional equation for `bchThreeC4`. -/
theorem bchThreeC4_def {𝒜 : Type*} [NormedRing 𝒜] (A B : 𝒜) :
    bchThreeC4 A B = (1 / 48 : ℝ) * ‖-adPow A 3 B + adPow B 2 (A * B - B * A)‖ +
      (1 / 24 : ℝ) * ‖adPow A 3 B‖ +
      (1 / 48 : ℝ) * ‖adPow A 3 B + 2 • adPow B 1 (adPow A 2 B) + adPow B 2 (A * B - B * A)‖ := by
  rw [bchThreeC4]

/-- Explicit fifth-order Hall-basis coefficient `C_5^{[3]}(A, B)` in `B_1^{[3]}`. -/
noncomputable def bchThreeC5 {𝒜 : Type*} [NormedRing 𝒜] [Algebra ℝ 𝒜] (A B : 𝒜) : ℝ :=
  (1 / 240 : ℝ) *
      ‖-adPow (A * B - B * A) 1 (adPow A 2 B) +
        adPow (A * B - B * A) 1 (adPow B 1 (A * B - B * A))‖ +
    ‖(1 / 180 : ℝ) • (adPow A 4 B + adPow B 1 (adPow A 3 B) - adPow B 2 (adPow A 2 B) -
          adPow B 3 (A * B - B * A)) +
        (1 / 120 : ℝ) • adPow (A * B - B * A) 1 (adPow A 2 B) +
        (1 / 360 : ℝ) • adPow (A * B - B * A) 1 (adPow B 1 (A * B - B * A))‖

/-- Definitional equation for `bchThreeC5`. -/
theorem bchThreeC5_def {𝒜 : Type*} [NormedRing 𝒜] [Algebra ℝ 𝒜] (A B : 𝒜) :
    bchThreeC5 A B =
      (1 / 240 : ℝ) *
          ‖-adPow (A * B - B * A) 1 (adPow A 2 B) +
            adPow (A * B - B * A) 1 (adPow B 1 (A * B - B * A))‖ +
        ‖(1 / 180 : ℝ) • (adPow A 4 B + adPow B 1 (adPow A 3 B) - adPow B 2 (adPow A 2 B) -
              adPow B 3 (A * B - B * A)) +
            (1 / 120 : ℝ) • adPow (A * B - B * A) 1 (adPow A 2 B) +
            (1 / 360 : ℝ) • adPow (A * B - B * A) 1 (adPow B 1 (A * B - B * A))‖ := by
  rw [bchThreeC5]

/-- Explicit sixth-order Hall-basis coefficient `C_6^{[3]}(A, B)` in `B_1^{[3]}` (using the
single-norm expression matching `(1 / 36) ‖f_5^{(2)}‖`). -/
noncomputable def bchThreeC6 {𝒜 : Type*} [NormedRing 𝒜] (A B : 𝒜) : ℝ :=
  (1 / 288 : ℝ) *
    ‖adPow (A * B - B * A) 1 (adPow A 3 B) -
      adPow (A * B - B * A) 1 (adPow B 2 (A * B - B * A))‖

/-- Definitional equation for `bchThreeC6`. -/
theorem bchThreeC6_def {𝒜 : Type*} [NormedRing 𝒜] (A B : 𝒜) :
    bchThreeC6 A B =
      (1 / 288 : ℝ) *
        ‖adPow (A * B - B * A) 1 (adPow A 3 B) -
          adPow (A * B - B * A) 1 (adPow B 2 (A * B - B * A))‖ := by
  rw [bchThreeC6]

/-- Explicit seventh-order Hall-basis coefficient `C_7^{[3]}(A, B)` in `B_1^{[3]}` (using
single-norm expressions for each term). -/
noncomputable def bchThreeC7 {𝒜 : Type*} [NormedRing 𝒜] (A B : 𝒜) : ℝ :=
  (1 / 2016 : ℝ) *
      ‖adPow (A * B - B * A) 2 (adPow A 2 B) -
        adPow (A * B - B * A) 2 (adPow B 1 (A * B - B * A))‖ +
    (1 / 3024 : ℝ) *
      ‖adPow (adPow A 2 B) 1 (adPow A 3 B) -
        adPow (adPow A 2 B) 1 (adPow B 2 (A * B - B * A)) -
        adPow (adPow B 1 (A * B - B * A)) 1 (adPow A 3 B) +
        adPow (adPow B 1 (A * B - B * A)) 1 (adPow B 2 (A * B - B * A))‖

/-- Definitional equation for `bchThreeC7`. -/
theorem bchThreeC7_def {𝒜 : Type*} [NormedRing 𝒜] (A B : 𝒜) :
    bchThreeC7 A B =
      (1 / 2016 : ℝ) *
          ‖adPow (A * B - B * A) 2 (adPow A 2 B) -
            adPow (A * B - B * A) 2 (adPow B 1 (A * B - B * A))‖ +
        (1 / 3024 : ℝ) *
          ‖adPow (adPow A 2 B) 1 (adPow A 3 B) -
            adPow (adPow A 2 B) 1 (adPow B 2 (A * B - B * A)) -
            adPow (adPow B 1 (A * B - B * A)) 1 (adPow A 3 B) +
            adPow (adPow B 1 (A * B - B * A)) 1 (adPow B 2 (A * B - B * A))‖ := by
  rw [bchThreeC7]

/-- Explicit eighth-order Hall-basis coefficient `C_8^{[3]}(A, B)` in `B_1^{[3]}`. -/
noncomputable def bchThreeC8 {𝒜 : Type*} [NormedRing 𝒜] (A B : 𝒜) : ℝ :=
  (1 / 13824 : ℝ) *
    ‖adPow (adPow A 2 B) 1 (adPow (A * B - B * A) 1 (adPow A 2 B)) -
      adPow (adPow A 2 B) 1 (adPow (A * B - B * A) 1 (adPow B 1 (A * B - B * A))) -
      adPow (adPow B 1 (A * B - B * A)) 1 (adPow (A * B - B * A) 1 (adPow A 2 B)) +
      adPow (adPow B 1 (A * B - B * A)) 1
        (adPow (A * B - B * A) 1 (adPow B 1 (A * B - B * A)))‖

/-- Definitional equation for `bchThreeC8`. -/
theorem bchThreeC8_def {𝒜 : Type*} [NormedRing 𝒜] (A B : 𝒜) :
    bchThreeC8 A B =
      (1 / 13824 : ℝ) *
        ‖adPow (adPow A 2 B) 1 (adPow (A * B - B * A) 1 (adPow A 2 B)) -
          adPow (adPow A 2 B) 1 (adPow (A * B - B * A) 1 (adPow B 1 (A * B - B * A))) -
          adPow (adPow B 1 (A * B - B * A)) 1 (adPow (A * B - B * A) 1 (adPow A 2 B)) +
          adPow (adPow B 1 (A * B - B * A)) 1
            (adPow (A * B - B * A) 1 (adPow B 1 (A * B - B * A)))‖ := by
  rw [bchThreeC8]

/-- Equivalence between `bchThreeC4` and the general leading error coefficient
`bchLeadingCoeff 3`. -/
theorem bchThreeC4_eq_bchLeadingCoeff {𝒜 : Type*} [NormedRing 𝒜] [NormedAlgebra ℝ 𝒜]
    (A B : 𝒜) :
    bchThreeC4 A B = bchLeadingCoeff 3 A B := by
  rw [bchThreeC4_def, bchLeadingCoeff_def, bchCoeffR_three_three]
  have h1 : ‖(1 / 12 : ℝ) • (adPow A 3 B - adPow B 2 (A * B - B * A))‖ =
      (1 / 12 : ℝ) * ‖-adPow A 3 B + adPow B 2 (A * B - B * A)‖ := by
    rw [norm_smul, Real.norm_of_nonneg (by norm_num), ← norm_neg]
    congr 1; abel_nf
  have h2 : adPow (A + B) (3 - 1) (A * B - B * A) =
      adPow A 3 B + 2 • adPow B 1 (adPow A 2 B) + adPow B 2 (A * B - B * A) := by
    simp only [Nat.reduceSub, adPow_succ, adPow_zero, mul_add, add_mul, mul_sub, sub_mul,
      mul_assoc, two_smul]
    module
  rw [h1, h2]
  simp only [Nat.factorial]
  push_cast
  ring

/-- Exact match between the fourth-order terms of `bch_refined_polynomial_bound` (`m = 3`) and
`bchThreeC4`. -/
theorem bchThreeC4_eq_refined {𝒜 : Type*} [NormedRing 𝒜] [NormedAlgebra ℝ 𝒜] (A B : 𝒜) :
    (1 / 4 : ℝ) * ‖bchCoeffR 3 3 A B‖ + (1 / 24 : ℝ) * ‖adPow A 3 B‖ +
        (1 / 24 : ℝ) * ‖bchCoeffF 3 2 3 A B‖ = bchThreeC4 A B := by
  rw [bchThreeC4_def, bchCoeffR_three_three, bchCoeffF_three_two_three, norm_smul, norm_smul,
    Real.norm_of_nonneg (by norm_num), Real.norm_of_nonneg (by norm_num),
    show ‖adPow A 3 B - adPow B 2 (A * B - B * A)‖ =
      ‖-adPow A 3 B + adPow B 2 (A * B - B * A)‖ by rw [← norm_neg]; congr 1; abel_nf]
  ring

/-- Exact match between the fifth-order terms of `bch_refined_polynomial_bound` (`m = 3`) and
`bchThreeC5`. -/
theorem bchThreeC5_eq_refined {𝒜 : Type*} [NormedRing 𝒜] [NormedAlgebra ℝ 𝒜] (A B : 𝒜) :
    (1 / 5 : ℝ) * ‖bchCoeffR 3 4 A B‖ + (1 / 30 : ℝ) * ‖bchCoeffF 3 2 4 A B‖ =
      bchThreeC5 A B := by
  rw [bchThreeC5_def, bchCoeffR_three_four, bchCoeffF_three_two_four, norm_smul,
    Real.norm_of_nonneg (by norm_num)]
  have h1 : ‖adPow (A * B - B * A) 1 (adPow A 2 B) -
        adPow (A * B - B * A) 1 (adPow B 1 (A * B - B * A))‖ =
      ‖-adPow (A * B - B * A) 1 (adPow A 2 B) +
        adPow (A * B - B * A) 1 (adPow B 1 (A * B - B * A))‖ := by
    rw [← norm_neg]; congr 1; abel_nf
  have h2 : (1 / 30 : ℝ) * ‖(1 / 6 : ℝ) • (adPow A 4 B + adPow B 1 (adPow A 3 B) -
        adPow B 2 (adPow A 2 B) - adPow B 3 (A * B - B * A)) +
        (1 / 4 : ℝ) • adPow (A * B - B * A) 1 (adPow A 2 B) +
        (1 / 12 : ℝ) • adPow (A * B - B * A) 1 (adPow B 1 (A * B - B * A))‖ =
      ‖(1 / 180 : ℝ) • (adPow A 4 B + adPow B 1 (adPow A 3 B) - adPow B 2 (adPow A 2 B) -
          adPow B 3 (A * B - B * A)) +
        (1 / 120 : ℝ) • adPow (A * B - B * A) 1 (adPow A 2 B) +
        (1 / 360 : ℝ) • adPow (A * B - B * A) 1 (adPow B 1 (A * B - B * A))‖ := by
    rw [← Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 30), ← norm_smul]
    congr 1
    simp only [smul_add, smul_smul]
    norm_num
  rw [h1, h2]
  ring

/-- Exact match between the sixth-order term of `bch_refined_polynomial_bound` (`m = 3`) and
`bchThreeC6`. -/
theorem bchThreeC6_eq_refined {𝒜 : Type*} [NormedRing 𝒜] [NormedAlgebra ℝ 𝒜] (A B : 𝒜) :
    (1 / 36 : ℝ) * ‖bchCoeffF 3 2 5 A B‖ = bchThreeC6 A B := by
  rw [bchThreeC6_def, bchCoeffF_three_two_five, norm_smul, Real.norm_of_nonneg (by norm_num)]
  ring

/-- Triangle-inequality bound from the seventh-order term of `bch_refined_polynomial_bound`
(`m = 3`) to `bchThreeC7`. -/
theorem bchThreeC7_ge_refined {𝒜 : Type*} [NormedRing 𝒜] [NormedAlgebra ℝ 𝒜] (A B : 𝒜) :
    (1 / 42 : ℝ) * ‖bchCoeffF 3 2 6 A B‖ ≤ bchThreeC7 A B := by
  rw [bchThreeC7_def, bchCoeffF_three_two_six]
  have htri := norm_add_le
    ((1 / 48 : ℝ) • (adPow (A * B - B * A) 2 (adPow A 2 B) -
      adPow (A * B - B * A) 2 (adPow B 1 (A * B - B * A))))
    ((1 / 72 : ℝ) • (adPow (adPow A 2 B) 1 (adPow A 3 B) -
      adPow (adPow A 2 B) 1 (adPow B 2 (A * B - B * A)) -
      adPow (adPow B 1 (A * B - B * A)) 1 (adPow A 3 B) +
      adPow (adPow B 1 (A * B - B * A)) 1 (adPow B 2 (A * B - B * A))))
  rw [norm_smul, norm_smul, Real.norm_of_nonneg (by norm_num),
    Real.norm_of_nonneg (by norm_num)] at htri
  linarith

/-- Exact match between the eighth-order term of `bch_refined_polynomial_bound` (`m = 3`) and
`bchThreeC8`. -/
theorem bchThreeC8_eq_refined {𝒜 : Type*} [NormedRing 𝒜] [NormedAlgebra ℝ 𝒜] (A B : 𝒜) :
    (1 / 48 : ℝ) * ‖bchCoeffF 3 2 7 A B‖ = bchThreeC8 A B := by
  rw [bchThreeC8_def, bchCoeffF_three_two_seven, norm_smul, Real.norm_of_nonneg (by norm_num)]
  ring

/-- Exact truncation error of the third-order BCH approximation. -/
noncomputable def bchThreeErr {𝒜 : Type*} [NormedRing 𝒜] [NormedAlgebra ℝ 𝒜]
    (t : ℝ) (A B : 𝒜) : ℝ :=
  ‖exp (t • A) * exp (t • B) - exp (bchTrunc 3 t A B)‖

/-- Definitional equation for `bchThreeErr`. -/
theorem bchThreeErr_def {𝒜 : Type*} [NormedRing 𝒜] [NormedAlgebra ℝ 𝒜]
    (t : ℝ) (A B : 𝒜) :
    bchThreeErr t A B = ‖exp (t • A) * exp (t • B) - exp (bchTrunc 3 t A B)‖ := by
  rw [bchThreeErr]

/-- Explicit third-order polynomial error bound `B_1^{[3]}` in the classical Hall basis. -/
noncomputable def bchThreeB1 {𝒜 : Type*} [NormedRing 𝒜] [Algebra ℝ 𝒜]
    (t : ℝ) (A B : 𝒜) : ℝ :=
  t ^ 4 * bchThreeC4 A B + t ^ 5 * bchThreeC5 A B + t ^ 6 * bchThreeC6 A B +
    t ^ 7 * bchThreeC7 A B + t ^ 8 * bchThreeC8 A B

/-- Definitional equation for `bchThreeB1`. -/
theorem bchThreeB1_def {𝒜 : Type*} [NormedRing 𝒜] [Algebra ℝ 𝒜] (t : ℝ) (A B : 𝒜) :
    bchThreeB1 t A B = t ^ 4 * bchThreeC4 A B + t ^ 5 * bchThreeC5 A B +
      t ^ 6 * bchThreeC6 A B + t ^ 7 * bchThreeC7 A B + t ^ 8 * bchThreeC8 A B := by
  rw [bchThreeB1]

/-- Triangle-inequality third-order polynomial error bound `B_2^{[3]}` obtained from `B_1^{[3]}`
by expanding each `C_j^{[3]}` into individual Hall-basis commutator norms. -/
noncomputable def bchThreeB2 {𝒜 : Type*} [NormedRing 𝒜] (t : ℝ) (A B : 𝒜) : ℝ :=
  t ^ 4 * ((1 / 12 : ℝ) * ‖adPow A 3 B‖ + (1 / 24 : ℝ) * ‖adPow B 1 (adPow A 2 B)‖ +
      (1 / 24 : ℝ) * ‖adPow B 2 (A * B - B * A)‖) +
    t ^ 5 * ((1 / 180 : ℝ) * (‖adPow A 4 B‖ + ‖adPow B 1 (adPow A 3 B)‖ +
          ‖adPow B 2 (adPow A 2 B)‖ + ‖adPow B 3 (A * B - B * A)‖) +
        (1 / 80 : ℝ) * ‖adPow (A * B - B * A) 1 (adPow A 2 B)‖ +
        (1 / 144 : ℝ) * ‖adPow (A * B - B * A) 1 (adPow B 1 (A * B - B * A))‖) +
    t ^ 6 * ((1 / 288 : ℝ) * (‖adPow (A * B - B * A) 1 (adPow A 3 B)‖ +
        ‖adPow (A * B - B * A) 1 (adPow B 2 (A * B - B * A))‖)) +
    t ^ 7 * ((1 / 2016 : ℝ) * (‖adPow (A * B - B * A) 2 (adPow A 2 B)‖ +
          ‖adPow (A * B - B * A) 2 (adPow B 1 (A * B - B * A))‖) +
        (1 / 3024 : ℝ) * (‖adPow (adPow A 2 B) 1 (adPow A 3 B)‖ +
          ‖adPow (adPow A 2 B) 1 (adPow B 2 (A * B - B * A))‖ +
          ‖adPow (adPow B 1 (A * B - B * A)) 1 (adPow A 3 B)‖ +
          ‖adPow (adPow B 1 (A * B - B * A)) 1 (adPow B 2 (A * B - B * A))‖)) +
    t ^ 8 * ((1 / 13824 : ℝ) *
        (‖adPow (adPow A 2 B) 1 (adPow (A * B - B * A) 1 (adPow A 2 B))‖ +
          ‖adPow (adPow A 2 B) 1 (adPow (A * B - B * A) 1 (adPow B 1 (A * B - B * A)))‖ +
          ‖adPow (adPow B 1 (A * B - B * A)) 1 (adPow (A * B - B * A) 1 (adPow A 2 B))‖ +
          ‖adPow (adPow B 1 (A * B - B * A)) 1
            (adPow (A * B - B * A) 1 (adPow B 1 (A * B - B * A)))‖))

/-- Definitional equation for `bchThreeB2`. -/
theorem bchThreeB2_def {𝒜 : Type*} [NormedRing 𝒜] (t : ℝ) (A B : 𝒜) :
    bchThreeB2 t A B =
      t ^ 4 * ((1 / 12 : ℝ) * ‖adPow A 3 B‖ + (1 / 24 : ℝ) * ‖adPow B 1 (adPow A 2 B)‖ +
          (1 / 24 : ℝ) * ‖adPow B 2 (A * B - B * A)‖) +
        t ^ 5 * ((1 / 180 : ℝ) * (‖adPow A 4 B‖ + ‖adPow B 1 (adPow A 3 B)‖ +
              ‖adPow B 2 (adPow A 2 B)‖ + ‖adPow B 3 (A * B - B * A)‖) +
            (1 / 80 : ℝ) * ‖adPow (A * B - B * A) 1 (adPow A 2 B)‖ +
            (1 / 144 : ℝ) * ‖adPow (A * B - B * A) 1 (adPow B 1 (A * B - B * A))‖) +
        t ^ 6 * ((1 / 288 : ℝ) * (‖adPow (A * B - B * A) 1 (adPow A 3 B)‖ +
            ‖adPow (A * B - B * A) 1 (adPow B 2 (A * B - B * A))‖)) +
        t ^ 7 * ((1 / 2016 : ℝ) * (‖adPow (A * B - B * A) 2 (adPow A 2 B)‖ +
              ‖adPow (A * B - B * A) 2 (adPow B 1 (A * B - B * A))‖) +
            (1 / 3024 : ℝ) * (‖adPow (adPow A 2 B) 1 (adPow A 3 B)‖ +
              ‖adPow (adPow A 2 B) 1 (adPow B 2 (A * B - B * A))‖ +
              ‖adPow (adPow B 1 (A * B - B * A)) 1 (adPow A 3 B)‖ +
              ‖adPow (adPow B 1 (A * B - B * A)) 1 (adPow B 2 (A * B - B * A))‖)) +
        t ^ 8 * ((1 / 13824 : ℝ) *
            (‖adPow (adPow A 2 B) 1 (adPow (A * B - B * A) 1 (adPow A 2 B))‖ +
              ‖adPow (adPow A 2 B) 1 (adPow (A * B - B * A) 1 (adPow B 1 (A * B - B * A)))‖ +
              ‖adPow (adPow B 1 (A * B - B * A)) 1 (adPow (A * B - B * A) 1 (adPow A 2 B))‖ +
              ‖adPow (adPow B 1 (A * B - B * A)) 1
                (adPow (A * B - B * A) 1 (adPow B 1 (A * B - B * A)))‖)) := by
  rw [bchThreeB2]

/-- Explicit third-order BCH error bound `‖exp (t • A) * exp (t • B) - exp (Z^{[3]}(tA, tB))‖
≤ B_1^{[3]}` for nonnegative `t` and skew-adjoint generators. -/
theorem bch_three_explicit_bound {𝒜 : Type*} [NormedRing 𝒜] [StarRing 𝒜] [CStarRing 𝒜]
    [NormedAlgebra ℝ 𝒜] [CompleteSpace 𝒜] {A B : 𝒜} (hA : A ∈ skewAdjoint 𝒜)
    (hB : B ∈ skewAdjoint 𝒜) {t : ℝ} (ht : 0 ≤ t) :
    ‖exp (t • A) * exp (t • B) - exp (bchTrunc 3 t A B)‖ ≤ bchThreeB1 t A B := by
  refine (bch_refined_polynomial_bound (m := 3) (by decide) hA hB ht).trans ?_
  rw [show Finset.Icc (3 + 1) ((3 - 1) * 3 - 1) = {4, 5} by decide,
    show Finset.Icc (3 + 1) (3 ^ 2 - 1) = {4, 5, 6, 7, 8} by decide,
    Finset.sum_pair (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
  simp only [Nat.reduceSub, Nat.reduceAdd, Nat.cast_ofNat, Nat.factorial]
  push_cast
  have hgroup : (t ^ 4 / 4 * ‖bchCoeffR 3 3 A B‖ + t ^ 5 / 5 * ‖bchCoeffR 3 4 A B‖) +
      t ^ 4 / 24 * ‖adPow A 3 B‖ +
      1 / 6 * (t ^ 4 / 4 * ‖bchCoeffF 3 2 3 A B‖ + (t ^ 5 / 5 * ‖bchCoeffF 3 2 4 A B‖ +
        (t ^ 6 / 6 * ‖bchCoeffF 3 2 5 A B‖ + (t ^ 7 / 7 * ‖bchCoeffF 3 2 6 A B‖ +
          t ^ 8 / 8 * ‖bchCoeffF 3 2 7 A B‖)))) =
      t ^ 4 * ((1 / 4 : ℝ) * ‖bchCoeffR 3 3 A B‖ + (1 / 24 : ℝ) * ‖adPow A 3 B‖ +
          (1 / 24 : ℝ) * ‖bchCoeffF 3 2 3 A B‖) +
        t ^ 5 * ((1 / 5 : ℝ) * ‖bchCoeffR 3 4 A B‖ + (1 / 30 : ℝ) * ‖bchCoeffF 3 2 4 A B‖) +
        t ^ 6 * ((1 / 36 : ℝ) * ‖bchCoeffF 3 2 5 A B‖) +
        t ^ 7 * ((1 / 42 : ℝ) * ‖bchCoeffF 3 2 6 A B‖) +
        t ^ 8 * ((1 / 48 : ℝ) * ‖bchCoeffF 3 2 7 A B‖) := by
    ring
  rw [hgroup, bchThreeC4_eq_refined, bchThreeC5_eq_refined, bchThreeC6_eq_refined,
    bchThreeC8_eq_refined, bchThreeB1_def]
  have hc7 : t ^ 7 * ((1 / 42 : ℝ) * ‖bchCoeffF 3 2 6 A B‖) ≤ t ^ 7 * bchThreeC7 A B :=
    mul_le_mul_of_nonneg_left (bchThreeC7_ge_refined A B) (pow_nonneg ht 7)
  linarith

/-- The third-order BCH truncation error `bchThreeErr` is bounded by `B_1^{[3]}` for nonnegative
`t` and skew-adjoint generators. -/
theorem bch_three_err_le_B1 {𝒜 : Type*} [NormedRing 𝒜] [StarRing 𝒜] [CStarRing 𝒜]
    [NormedAlgebra ℝ 𝒜] [CompleteSpace 𝒜] {A B : 𝒜} (hA : A ∈ skewAdjoint 𝒜)
    (hB : B ∈ skewAdjoint 𝒜) {t : ℝ} (ht : 0 ≤ t) :
    bchThreeErr t A B ≤ bchThreeB1 t A B := by
  rw [bchThreeErr_def]
  exact bch_three_explicit_bound hA hB ht

/-- Comparison `B_1^{[3]} ≤ B_2^{[3]}` for nonnegative `t` via the triangle inequality. -/
theorem bchThreeB1_le_bchThreeB2 {𝒜 : Type*} [NormedRing 𝒜] [NormedAlgebra ℝ 𝒜]
    (A B : 𝒜) {t : ℝ} (ht : 0 ≤ t) :
    bchThreeB1 t A B ≤ bchThreeB2 t A B := by
  rw [bchThreeB1_def, bchThreeB2_def, bchThreeC4_def, bchThreeC5_def, bchThreeC6_def,
    bchThreeC7_def, bchThreeC8_def]
  have hc4 : (1 / 48 : ℝ) * ‖-adPow A 3 B + adPow B 2 (A * B - B * A)‖ +
        (1 / 24 : ℝ) * ‖adPow A 3 B‖ +
        (1 / 48 : ℝ) * ‖adPow A 3 B + 2 • adPow B 1 (adPow A 2 B) + adPow B 2 (A * B - B * A)‖ ≤
      (1 / 12 : ℝ) * ‖adPow A 3 B‖ + (1 / 24 : ℝ) * ‖adPow B 1 (adPow A 2 B)‖ +
        (1 / 24 : ℝ) * ‖adPow B 2 (A * B - B * A)‖ := by
    have h1 := norm_add_le (-adPow A 3 B) (adPow B 2 (A * B - B * A))
    rw [norm_neg] at h1
    have h2n : ‖2 • adPow B 1 (adPow A 2 B)‖ = 2 * ‖adPow B 1 (adPow A 2 B)‖ := by
      rw [two_smul, ← two_smul ℝ, norm_smul, Real.norm_of_nonneg (by norm_num)]
    have h2 := (norm_add_le (adPow A 3 B + 2 • adPow B 1 (adPow A 2 B))
      (adPow B 2 (A * B - B * A))).trans
      (add_le_add (norm_add_le (adPow A 3 B) (2 • adPow B 1 (adPow A 2 B))) le_rfl)
    rw [h2n] at h2
    linarith
  have hc5 : (1 / 240 : ℝ) *
        ‖-adPow (A * B - B * A) 1 (adPow A 2 B) +
          adPow (A * B - B * A) 1 (adPow B 1 (A * B - B * A))‖ +
        ‖(1 / 180 : ℝ) • (adPow A 4 B + adPow B 1 (adPow A 3 B) - adPow B 2 (adPow A 2 B) -
              adPow B 3 (A * B - B * A)) +
            (1 / 120 : ℝ) • adPow (A * B - B * A) 1 (adPow A 2 B) +
            (1 / 360 : ℝ) • adPow (A * B - B * A) 1 (adPow B 1 (A * B - B * A))‖ ≤
      (1 / 180 : ℝ) * (‖adPow A 4 B‖ + ‖adPow B 1 (adPow A 3 B)‖ +
          ‖adPow B 2 (adPow A 2 B)‖ + ‖adPow B 3 (A * B - B * A)‖) +
        (1 / 80 : ℝ) * ‖adPow (A * B - B * A) 1 (adPow A 2 B)‖ +
        (1 / 144 : ℝ) * ‖adPow (A * B - B * A) 1 (adPow B 1 (A * B - B * A))‖ := by
    have h1 := norm_add_le (-adPow (A * B - B * A) 1 (adPow A 2 B))
      (adPow (A * B - B * A) 1 (adPow B 1 (A * B - B * A)))
    rw [norm_neg] at h1
    have h2 : ‖(1 / 180 : ℝ) • (adPow A 4 B + adPow B 1 (adPow A 3 B) - adPow B 2 (adPow A 2 B) -
            adPow B 3 (A * B - B * A)) +
          (1 / 120 : ℝ) • adPow (A * B - B * A) 1 (adPow A 2 B) +
          (1 / 360 : ℝ) • adPow (A * B - B * A) 1 (adPow B 1 (A * B - B * A))‖ ≤
        (1 / 180 : ℝ) * (‖adPow A 4 B‖ + ‖adPow B 1 (adPow A 3 B)‖ +
            ‖adPow B 2 (adPow A 2 B)‖ + ‖adPow B 3 (A * B - B * A)‖) +
          (1 / 120 : ℝ) * ‖adPow (A * B - B * A) 1 (adPow A 2 B)‖ +
          (1 / 360 : ℝ) * ‖adPow (A * B - B * A) 1 (adPow B 1 (A * B - B * A))‖ := by
      have ha : ‖(1 / 180 : ℝ) • (adPow A 4 B + adPow B 1 (adPow A 3 B) -
              adPow B 2 (adPow A 2 B) - adPow B 3 (A * B - B * A)) +
            (1 / 120 : ℝ) • adPow (A * B - B * A) 1 (adPow A 2 B) +
            (1 / 360 : ℝ) • adPow (A * B - B * A) 1 (adPow B 1 (A * B - B * A))‖ ≤
          ‖(1 / 180 : ℝ) • (adPow A 4 B + adPow B 1 (adPow A 3 B) - adPow B 2 (adPow A 2 B) -
              adPow B 3 (A * B - B * A))‖ +
            ‖(1 / 120 : ℝ) • adPow (A * B - B * A) 1 (adPow A 2 B)‖ +
            ‖(1 / 360 : ℝ) • adPow (A * B - B * A) 1 (adPow B 1 (A * B - B * A))‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
      have hb : ‖(1 / 180 : ℝ) • (adPow A 4 B + adPow B 1 (adPow A 3 B) -
            adPow B 2 (adPow A 2 B) - adPow B 3 (A * B - B * A))‖ ≤
          (1 / 180 : ℝ) * (‖adPow A 4 B‖ + ‖adPow B 1 (adPow A 3 B)‖ +
            ‖adPow B 2 (adPow A 2 B)‖ + ‖adPow B 3 (A * B - B * A)‖) := by
        rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
        refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
        exact (norm_sub_le _ _).trans (add_le_add
          ((norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)) le_rfl)
      rw [norm_smul, Real.norm_of_nonneg (by norm_num),
        norm_smul, Real.norm_of_nonneg (by norm_num),
        norm_smul, Real.norm_of_nonneg (by norm_num)] at ha
      rw [norm_smul, Real.norm_of_nonneg (by norm_num)] at hb
      linarith
    linarith
  have hc6 : (1 / 288 : ℝ) *
        ‖adPow (A * B - B * A) 1 (adPow A 3 B) -
          adPow (A * B - B * A) 1 (adPow B 2 (A * B - B * A))‖ ≤
      (1 / 288 : ℝ) * (‖adPow (A * B - B * A) 1 (adPow A 3 B)‖ +
        ‖adPow (A * B - B * A) 1 (adPow B 2 (A * B - B * A))‖) := by
    have h1 := norm_sub_le (adPow (A * B - B * A) 1 (adPow A 3 B))
      (adPow (A * B - B * A) 1 (adPow B 2 (A * B - B * A)))
    linarith
  have hc7 : (1 / 2016 : ℝ) *
          ‖adPow (A * B - B * A) 2 (adPow A 2 B) -
            adPow (A * B - B * A) 2 (adPow B 1 (A * B - B * A))‖ +
        (1 / 3024 : ℝ) *
          ‖adPow (adPow A 2 B) 1 (adPow A 3 B) -
            adPow (adPow A 2 B) 1 (adPow B 2 (A * B - B * A)) -
            adPow (adPow B 1 (A * B - B * A)) 1 (adPow A 3 B) +
            adPow (adPow B 1 (A * B - B * A)) 1 (adPow B 2 (A * B - B * A))‖ ≤
      (1 / 2016 : ℝ) * (‖adPow (A * B - B * A) 2 (adPow A 2 B)‖ +
          ‖adPow (A * B - B * A) 2 (adPow B 1 (A * B - B * A))‖) +
        (1 / 3024 : ℝ) * (‖adPow (adPow A 2 B) 1 (adPow A 3 B)‖ +
          ‖adPow (adPow A 2 B) 1 (adPow B 2 (A * B - B * A))‖ +
          ‖adPow (adPow B 1 (A * B - B * A)) 1 (adPow A 3 B)‖ +
          ‖adPow (adPow B 1 (A * B - B * A)) 1 (adPow B 2 (A * B - B * A))‖) := by
    refine add_le_add
      (mul_le_mul_of_nonneg_left (norm_sub_le _ _) (by norm_num))
      (mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans
        (add_le_add ((norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)) le_rfl))
        (by norm_num))
  have hc8 : (1 / 13824 : ℝ) *
        ‖adPow (adPow A 2 B) 1 (adPow (A * B - B * A) 1 (adPow A 2 B)) -
          adPow (adPow A 2 B) 1 (adPow (A * B - B * A) 1 (adPow B 1 (A * B - B * A))) -
          adPow (adPow B 1 (A * B - B * A)) 1 (adPow (A * B - B * A) 1 (adPow A 2 B)) +
          adPow (adPow B 1 (A * B - B * A)) 1
            (adPow (A * B - B * A) 1 (adPow B 1 (A * B - B * A)))‖ ≤
      (1 / 13824 : ℝ) *
        (‖adPow (adPow A 2 B) 1 (adPow (A * B - B * A) 1 (adPow A 2 B))‖ +
          ‖adPow (adPow A 2 B) 1 (adPow (A * B - B * A) 1 (adPow B 1 (A * B - B * A)))‖ +
          ‖adPow (adPow B 1 (A * B - B * A)) 1 (adPow (A * B - B * A) 1 (adPow A 2 B))‖ +
          ‖adPow (adPow B 1 (A * B - B * A)) 1
            (adPow (A * B - B * A) 1 (adPow B 1 (A * B - B * A)))‖) := by
    refine mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans
      (add_le_add ((norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)) le_rfl))
      (by norm_num)
  exact add_le_add (add_le_add (add_le_add (add_le_add
    (mul_le_mul_of_nonneg_left hc4 (pow_nonneg ht 4))
    (mul_le_mul_of_nonneg_left hc5 (pow_nonneg ht 5)))
    (mul_le_mul_of_nonneg_left hc6 (pow_nonneg ht 6)))
    (mul_le_mul_of_nonneg_left hc7 (pow_nonneg ht 7)))
    (mul_le_mul_of_nonneg_left hc8 (pow_nonneg ht 8))

/-- The third-order BCH truncation error is bounded by `B_2^{[3]}` for nonnegative `t` and
skew-adjoint generators. -/
theorem bch_three_err_le_B2 {𝒜 : Type*} [NormedRing 𝒜] [StarRing 𝒜] [CStarRing 𝒜]
    [NormedAlgebra ℝ 𝒜] [CompleteSpace 𝒜] {A B : 𝒜} (hA : A ∈ skewAdjoint 𝒜)
    (hB : B ∈ skewAdjoint 𝒜) {t : ℝ} (ht : 0 ≤ t) :
    bchThreeErr t A B ≤ bchThreeB2 t A B :=
  (bch_three_err_le_B1 hA hB ht).trans (bchThreeB1_le_bchThreeB2 A B ht)

end ThirdOrderBounds

end Papers.arxiv_2607_07692
