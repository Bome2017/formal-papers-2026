module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: K. Castillo, S. Sadigova, "The lower
   envelope of ultraspherical polynomials", arXiv:2609.15473, https://arxiv.org/abs/2609.15473.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2609_15473/README.md.
-/

public import PaperLib.Analysis.OrthogonalPolynomials.JacobiInterlacing
public import PaperLib.Analysis.OrthogonalPolynomials.JacobiShift
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Spectral Bound on the Largest Zero of Shifted Ultraspherical Polynomials

Establishes positivity, angle localization in `(0, π / 2)`, the quadratic boundary-distance
bound, and the angular upper bound
`arccos (jacobiLargestZero (α + 1) α (k - 1)) ≤ 4 * π * (α + 1 / 2) / (k + 1)`
for `0 ≤ α` and `3 ≤ k` under standard Lean axioms, via a weighted symmetric tridiagonal
matrix realization and Rayleigh quotient estimate.

## Main declarations

* `Papers.arxiv_2609_15473.largest_zero_pos`:
  `0 < Polynomial.jacobiLargestZero (α + 1) α (k - 1) < 1` for `0 ≤ α` and `3 ≤ k`.
* `Papers.arxiv_2609_15473.largest_zero_angle_mem_Ioo`:
  `Real.arccos (Polynomial.jacobiLargestZero (α + 1) α (k - 1)) ∈ Set.Ioo 0 (Real.pi / 2)`.
* `Papers.arxiv_2609_15473.one_sub_largest_zero_le`:
  `1 - Polynomial.jacobiLargestZero (α + 1) α (k - 1) ≤ 12 * (2 * (α + 1 / 2) / (k + 1)) ^ 2`.
* `Papers.arxiv_2609_15473.largest_zero_angle_le`:
  `Real.arccos (Polynomial.jacobiLargestZero (α + 1) α (k - 1)) ≤ 4 * π * (α + 1 / 2) / (k + 1)`.

## Source correspondence

* `OliveiraQuestion2.tex`:
  - `Papers.arxiv_2609_15473.largest_zero_pos`,
    `Papers.arxiv_2609_15473.largest_zero_angle_mem_Ioo`: positivity of `\xi_{k-1}` and
    `\theta_* < \pi / 2`.
  - `Papers.arxiv_2609_15473.one_sub_largest_zero_le`: rational and quadratic spectral bound
    `1 - \xi_r \le 12 \tau^2`.
  - `Papers.arxiv_2609_15473.largest_zero_angle_le`: main angular bound `\theta_* \le 2\pi\tau`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Finset Matrix Polynomial
open scoped Nat

namespace Papers.arxiv_2609_15473

section PolynomialIdentities

private lemma ringChoose_add_succ_eq (α : ℝ) (n : ℕ) :
    ((n : ℝ) + 1) * Ring.choose (α + (n : ℝ) + 1) (n + 1) =
      (α + (n : ℝ) + 1) * Ring.choose (α + (n : ℝ)) n := by
  have h := Ring.choose_smul_choose (α + (n : ℝ) + 1) (show 1 ≤ n + 1 by omega)
  rw [Nat.choose_one_right, nsmul_eq_mul, Ring.choose_one_right, Nat.add_sub_cancel] at h
  push_cast at h
  rw [show α + (n : ℝ) + 1 - 1 = α + (n : ℝ) by ring] at h
  exact h

private lemma ringChoose_shifted_eq (α : ℝ) (r : ℕ) :
    ((r : ℝ) + 1) * Ring.choose (α + (r : ℝ) + 1) (r + 1) =
      (α + 1) * Ring.choose (α + 1 + (r : ℝ)) r := by
  have h := Ring.choose_smul_choose (α + (r : ℝ) + 1) (show r ≤ r + 1 by omega)
  rw [Nat.choose_succ_self_right, nsmul_eq_mul, Nat.add_sub_cancel_left,
    Ring.choose_one_right] at h
  push_cast at h
  rw [show α + (r : ℝ) + 1 - (r : ℝ) = α + 1 by ring] at h
  rw [show α + 1 + (r : ℝ) = α + (r : ℝ) + 1 by ring]
  linarith

private lemma normJacobiPoly_symm_eval_zero (α t : ℝ) :
    (normJacobiPoly ℝ α α 0).eval t = 1 := by
  simp

private lemma normJacobiPoly_symm_eval_one {α : ℝ} (hα : 0 ≤ α) (t : ℝ) :
    (normJacobiPoly ℝ α α 1).eval t = t := by
  have h1 : (jacobiPoly ℝ α α 1).eval 1 = α + 1 := by
    rw [jacobiPoly_one]
    simp only [eval_add, eval_mul, eval_C, eval_X]
    ring
  rw [eval_normJacobiPoly_eq, h1, jacobiPoly_one]
  simp only [eval_add, eval_mul, eval_C, eval_X]
  have hne : α + 1 ≠ 0 := by linarith
  field_simp [hne]
  ring

private lemma normJacobiPoly_symm_recurrence {α : ℝ} (hα : 0 ≤ α) (n : ℕ) (t : ℝ) :
    ((n : ℝ) + (2 * α + 2)) * (normJacobiPoly ℝ α α (n + 2)).eval t =
      (2 * (n : ℝ) + (2 * α + 2) + 1) * t * (normJacobiPoly ℝ α α (n + 1)).eval t -
        ((n : ℝ) + 1) * (normJacobiPoly ℝ α α n).eval t := by
  have ha : -1 < α := by linarith
  set d : ℝ := 2 * α + 2
  set p0 : ℝ := (jacobiPoly ℝ α α n).eval 1
  set p1 : ℝ := (jacobiPoly ℝ α α (n + 1)).eval 1
  set p2 : ℝ := (jacobiPoly ℝ α α (n + 2)).eval 1
  have hp0 : p0 ≠ 0 := (eval_one_jacobiPoly_pos ha α n).ne'
  have hp1 : p1 ≠ 0 := (eval_one_jacobiPoly_pos ha α (n + 1)).ne'
  have hp2 : p2 ≠ 0 := (eval_one_jacobiPoly_pos ha α (n + 2)).ne'
  have hrec := congrArg (eval t) (jacobiPoly_three_term_cleared ℝ α α n)
  simp only [eval_sub, eval_mul, eval_add, eval_C, eval_X] at hrec
  have hU0 : (jacobiPoly ℝ α α n).eval t = p0 * (normJacobiPoly ℝ α α n).eval t := by
    rw [eval_normJacobiPoly_eq, mul_div_cancel₀ _ hp0]
  have hU1 : (jacobiPoly ℝ α α (n + 1)).eval t = p1 * (normJacobiPoly ℝ α α (n + 1)).eval t := by
    rw [eval_normJacobiPoly_eq, mul_div_cancel₀ _ hp1]
  have hU2 : (jacobiPoly ℝ α α (n + 2)).eval t = p2 * (normJacobiPoly ℝ α α (n + 2)).eval t := by
    rw [eval_normJacobiPoly_eq, mul_div_cancel₀ _ hp2]
  have hr1 : ((n : ℝ) + 1) * p1 = ((n : ℝ) + α + 1) * p0 := by
    dsimp only [p0, p1]
    rw [eval_one_jacobiPoly, eval_one_jacobiPoly, Nat.cast_add, Nat.cast_one, ← add_assoc]
    have h := ringChoose_add_succ_eq α n
    linarith
  have hr2 : ((n : ℝ) + 2) * p2 = ((n : ℝ) + α + 2) * p1 := by
    dsimp only [p1, p2]
    rw [eval_one_jacobiPoly, eval_one_jacobiPoly]
    have h := ringChoose_add_succ_eq α (n + 1)
    push_cast at h ⊢
    rw [show (n : ℝ) + 1 + 1 = (n : ℝ) + 2 by ring,
      show α + ((n : ℝ) + 1) + 1 = α + ((n : ℝ) + 2) by ring] at h
    linarith
  have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
  have hn2 : (n : ℝ) + 2 ≠ 0 := by positivity
  have hp1_eq : p1 = ((n : ℝ) + α + 1) / ((n : ℝ) + 1) * p0 := by
    field_simp [hn1]; linarith
  have hp2_eq : p2 = ((n : ℝ) + α + 2) * ((n : ℝ) + α + 1) / (((n : ℝ) + 2) * ((n : ℝ) + 1)) *
      p0 := by
    have h2 : p2 = ((n : ℝ) + α + 2) / ((n : ℝ) + 2) * p1 := by
      field_simp [hn2]; linarith
    rw [h2, hp1_eq]
    field_simp [hn1, hn2]
  rw [hU0, hU1, hU2, hp1_eq, hp2_eq] at hrec
  have hcommon : (2 * (n : ℝ) + d + 2) * ((n : ℝ) + α + 1) * (2 * (n : ℝ) + d) * p0 ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero (mul_ne_zero ?_ ?_) ?_) hp0
    · dsimp [d]; linarith [Nat.cast_nonneg (α := ℝ) n]
    · linarith [Nat.cast_nonneg (α := ℝ) n]
    · dsimp [d]; linarith [Nat.cast_nonneg (α := ℝ) n]
  apply mul_left_cancel₀ hcommon
  have h1 : (2 * (n : ℝ) + d + 2) * ((n : ℝ) + α + 1) * (2 * (n : ℝ) + d) * p0 *
      (((n : ℝ) + d) * (normJacobiPoly ℝ α α (n + 2)).eval t) =
      ((n : ℝ) + 1) * (2 * ((n : ℝ) + 2) * ((n : ℝ) + α + α + 2) *
        (2 * (n : ℝ) + α + α + 2) *
        (((n : ℝ) + α + 2) * ((n : ℝ) + α + 1) / (((n : ℝ) + 2) * ((n : ℝ) + 1)) * p0 *
          (normJacobiPoly ℝ α α (n + 2)).eval t)) := by
    dsimp [d]
    field_simp [hn1, hn2]
    ring
  have h2 : (2 * (n : ℝ) + d + 2) * ((n : ℝ) + α + 1) * (2 * (n : ℝ) + d) * p0 *
      ((2 * (n : ℝ) + d + 1) * t * (normJacobiPoly ℝ α α (n + 1)).eval t -
        ((n : ℝ) + 1) * (normJacobiPoly ℝ α α n).eval t) =
      ((n : ℝ) + 1) * ((2 * (n : ℝ) + α + α + 3) *
        ((2 * (n : ℝ) + α + α + 2) * (2 * (n : ℝ) + α + α + 4) * t + (α ^ 2 - α ^ 2)) *
        (((n : ℝ) + α + 1) / ((n : ℝ) + 1) * p0 * (normJacobiPoly ℝ α α (n + 1)).eval t) -
        2 * ((n : ℝ) + 1 + α) * ((n : ℝ) + 1 + α) * (2 * (n : ℝ) + α + α + 4) *
          (p0 * (normJacobiPoly ℝ α α n).eval t)) := by
    dsimp [d]
    field_simp [hn1]
    ring
  rw [h1, h2, hrec]

private lemma contiguous_difference_eval {α : ℝ} (hα : 0 ≤ α) (r : ℕ) (t : ℝ) :
    ((r : ℝ) + α + 1) * (1 - t) * (normJacobiPoly ℝ (α + 1) α r).eval t =
      (α + 1) * ((normJacobiPoly ℝ α α r).eval t - (normJacobiPoly ℝ α α (r + 1)).eval t) := by
  have ha : -1 < α := by linarith
  have ha1 : -1 < α + 1 := by linarith
  have hshift := congrArg (eval (-t)) (one_add_X_mul_jacobiPoly_cleared ℝ α α r)
  simp only [eval_add, eval_mul, eval_C, eval_X, eval_one, jacobiPoly_eval_neg] at hshift
  have hsign : (-1 : ℝ) ^ r * (-1 : ℝ) ^ r = 1 := by
    rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
  have hmul := congrArg ((-1 : ℝ) ^ r * ·) hshift
  have hraw : ((r : ℝ) + α + 1) * (1 - t) * (jacobiPoly ℝ (α + 1) α r).eval t =
      ((r : ℝ) + α + 1) * (jacobiPoly ℝ α α r).eval t -
        ((r : ℝ) + 1) * (jacobiPoly ℝ α α (r + 1)).eval t := by
    calc ((r : ℝ) + α + 1) * (1 - t) * (jacobiPoly ℝ (α + 1) α r).eval t
        = ((-1 : ℝ) ^ r * (-1 : ℝ) ^ r) *
            (((r : ℝ) + α + 1) * (1 - t) * (jacobiPoly ℝ (α + 1) α r).eval t) := by
          rw [hsign, one_mul]
      _ = (-1 : ℝ) ^ r * ((2 * (r : ℝ) + α + α + 2) * (2⁻¹ * (-t + 1)) *
            ((-1 : ℝ) ^ r * (jacobiPoly ℝ (α + 1) α r).eval t)) := by ring
      _ = (-1 : ℝ) ^ r * (((r : ℝ) + 1) * ((-1 : ℝ) ^ (r + 1) *
              (jacobiPoly ℝ α α (r + 1)).eval t) +
            ((r : ℝ) + α + 1) * ((-1 : ℝ) ^ r * (jacobiPoly ℝ α α r).eval t)) := hmul
      _ = ((-1 : ℝ) ^ r * (-1 : ℝ) ^ r) *
            (((r : ℝ) + α + 1) * (jacobiPoly ℝ α α r).eval t -
              ((r : ℝ) + 1) * (jacobiPoly ℝ α α (r + 1)).eval t) := by
          rw [pow_succ]; ring
      _ = _ := by rw [hsign, one_mul]
  set p0 : ℝ := (jacobiPoly ℝ α α r).eval 1
  set p1 : ℝ := (jacobiPoly ℝ α α (r + 1)).eval 1
  set q0 : ℝ := (jacobiPoly ℝ (α + 1) α r).eval 1
  have hp0 : p0 ≠ 0 := (eval_one_jacobiPoly_pos ha α r).ne'
  have hp1 : p1 ≠ 0 := (eval_one_jacobiPoly_pos ha α (r + 1)).ne'
  have hq0 : q0 ≠ 0 := (eval_one_jacobiPoly_pos ha1 α r).ne'
  have hU0 : (jacobiPoly ℝ α α r).eval t = p0 * (normJacobiPoly ℝ α α r).eval t := by
    rw [eval_normJacobiPoly_eq, mul_div_cancel₀ _ hp0]
  have hU1 : (jacobiPoly ℝ α α (r + 1)).eval t = p1 * (normJacobiPoly ℝ α α (r + 1)).eval t := by
    rw [eval_normJacobiPoly_eq, mul_div_cancel₀ _ hp1]
  have hQ0 : (jacobiPoly ℝ (α + 1) α r).eval t =
      q0 * (normJacobiPoly ℝ (α + 1) α r).eval t := by
    rw [eval_normJacobiPoly_eq, mul_div_cancel₀ _ hq0]
  have hr1 : ((r : ℝ) + 1) * p1 = ((r : ℝ) + α + 1) * p0 := by
    dsimp only [p0, p1]
    rw [eval_one_jacobiPoly, eval_one_jacobiPoly, Nat.cast_add, Nat.cast_one, ← add_assoc]
    have h := ringChoose_add_succ_eq α r
    linarith
  have hq1 : ((r : ℝ) + 1) * p1 = (α + 1) * q0 := by
    dsimp only [p1, q0]
    rw [eval_one_jacobiPoly, eval_one_jacobiPoly, Nat.cast_add, Nat.cast_one, ← add_assoc,
      show α + 1 + (r : ℝ) = α + 1 + (r : ℝ) by rfl]
    exact ringChoose_shifted_eq α r
  have hα1 : α + 1 ≠ 0 := by linarith
  have hq0_eq : q0 = ((r : ℝ) + α + 1) / (α + 1) * p0 := by
    field_simp [hα1]; linarith
  rw [hU0, hU1, hQ0] at hraw
  have hcommon : ((r : ℝ) + α + 1) * p0 ≠ 0 :=
    mul_ne_zero (by linarith [Nat.cast_nonneg (α := ℝ) r]) hp0
  apply mul_left_cancel₀ hcommon
  calc ((r : ℝ) + α + 1) * p0 *
          (((r : ℝ) + α + 1) * (1 - t) * (normJacobiPoly ℝ (α + 1) α r).eval t)
      = (α + 1) * (((r : ℝ) + α + 1) * (1 - t) *
          ((((r : ℝ) + α + 1) / (α + 1) * p0) * (normJacobiPoly ℝ (α + 1) α r).eval t)) := by
        field_simp [hα1]
    _ = (α + 1) * (((r : ℝ) + α + 1) * (1 - t) *
          (q0 * (normJacobiPoly ℝ (α + 1) α r).eval t)) := by rw [← hq0_eq]
    _ = (α + 1) * (((r : ℝ) + α + 1) * (p0 * (normJacobiPoly ℝ α α r).eval t) -
          (((r : ℝ) + 1) * p1) * (normJacobiPoly ℝ α α (r + 1)).eval t) := by
        rw [hraw]; ring
    _ = (α + 1) * (((r : ℝ) + α + 1) * (p0 * (normJacobiPoly ℝ α α r).eval t) -
          (((r : ℝ) + α + 1) * p0) * (normJacobiPoly ℝ α α (r + 1)).eval t) := by rw [hr1]
    _ = _ := by ring

private lemma normJacobiPoly_shifted_two_eval_zero {α : ℝ} (hα : 0 ≤ α) :
    (normJacobiPoly ℝ (α + 1) α 2).eval 0 = -(1 / (2 * α + 6)) := by
  rw [eval_normJacobiPoly_eq, eval_one_jacobiPoly]
  nth_rw 1 [jacobiPoly_def]
  rw [eval_finsetSum, sum_range_succ, sum_range_succ, sum_range_one]
  have hc0 : Ring.choose (α + 1 + 2) 0 = 1 := Ring.choose_zero_right _
  have hc1 : Ring.choose (α + 1 + 2) 1 = α + 3 := by
    rw [Ring.choose_one_right]; ring
  have hc2 : Ring.choose (α + 1 + 2) 2 = (α + 3) * (α + 2) / 2 := by
    have h := ringChoose_add_succ_eq (α + 1) 1
    rw [show (1 : ℕ) + 1 = 2 by rfl, Nat.cast_one] at h
    rw [show α + 1 + (1 : ℝ) + 1 = α + 1 + 2 by ring,
      show α + 1 + (1 : ℝ) = α + 2 by ring, Ring.choose_one_right] at h
    linarith
  have hd0 : Ring.choose (α + 2) 0 = 1 := Ring.choose_zero_right _
  have hd1 : Ring.choose (α + 2) 1 = α + 2 := Ring.choose_one_right _
  have hd2 : Ring.choose (α + 2) 2 = (α + 2) * (α + 1) / 2 := by
    have h := ringChoose_add_succ_eq α 1
    rw [show (1 : ℕ) + 1 = 2 by rfl, Nat.cast_one] at h
    rw [show α + (1 : ℝ) + 1 = α + 2 by ring,
      show α + (1 : ℝ) = α + 1 by ring, Ring.choose_one_right] at h
    linarith
  simp only [Nat.cast_ofNat, Nat.sub_zero, Nat.sub_self, show 2 - 1 = 1 by rfl,
    eval_mul, eval_C, eval_pow, eval_sub, eval_add, eval_X, eval_one,
    hc0, hc1, hc2, hd0, hd1, hd2]
  have h2a6 : 2 * α + 6 ≠ 0 := by linarith
  have ha2 : α + 2 ≠ 0 := by linarith
  have ha3 : α + 3 ≠ 0 := by linarith
  field_simp [h2a6, ha2, ha3]
  ring

/-- For `0 ≤ α` and `3 ≤ k`, the largest zero of `P_{k - 1}^{(α + 1, α)}` lies strictly in
`(0, 1)`. -/
theorem largest_zero_pos {α : ℝ} (hα : 0 ≤ α) {k : ℕ} (hk : 3 ≤ k) :
    0 < Polynomial.jacobiLargestZero (α + 1) α (k - 1) ∧
      Polynomial.jacobiLargestZero (α + 1) α (k - 1) < 1 := by
  have ha : -1 < α := by linarith
  have ha1 : -1 < α + 1 := by linarith
  have h2_pos : 0 < jacobiLargestZero (α + 1) α 2 := by
    by_contra hle
    push Not at hle
    have hnonneg : 0 ≤ (normJacobiPoly ℝ (α + 1) α 2).eval 0 :=
      eval_normJacobiPoly_nonneg_of_ge_jacobiLargestZero ha1 ha 2 fun _ ↦ hle
    rw [normJacobiPoly_shifted_two_eval_zero hα] at hnonneg
    have hneg : -(1 / (2 * α + 6)) < 0 := by
      have hp : 0 < 2 * α + 6 := by linarith
      linarith [one_div_pos.mpr hp]
    linarith
  have hle_kr : jacobiLargestZero (α + 1) α 2 ≤ jacobiLargestZero (α + 1) α (k - 1) := by
    rcases eq_or_lt_of_le (show 2 ≤ k - 1 by omega) with heq | hlt
    · rw [← heq]
    · exact (jacobiLargestZero_lt_of_lt ha1 ha (by omega : 1 ≤ 2) hlt).le
  exact ⟨lt_of_lt_of_le h2_pos hle_kr,
    (jacobiLargestZero_mem_Ioo ha1 ha (by omega : 0 < k - 1)).2⟩

/-- For `0 ≤ α` and `3 ≤ k`, `arccos (jacobiLargestZero (α + 1) α (k - 1))` lies strictly in
`(0, π / 2)`. -/
theorem largest_zero_angle_mem_Ioo {α : ℝ} (hα : 0 ≤ α) {k : ℕ} (hk : 3 ≤ k) :
    Real.arccos (Polynomial.jacobiLargestZero (α + 1) α (k - 1)) ∈ Set.Ioo 0 (Real.pi / 2) := by
  obtain ⟨hpos, hlt⟩ := largest_zero_pos hα hk
  exact ⟨Real.arccos_pos.mpr hlt, Real.arccos_lt_pi_div_two.mpr hpos⟩

end PolynomialIdentities

section SpectralRayleigh

private def spectralWeight (d : ℝ) (j : ℕ) : ℝ :=
  (ascPochhammer ℝ j).eval d / (j ! : ℝ)

private def spectralNodeWeight (d : ℝ) : ℕ → ℝ
  | 0 => 1
  | j + 1 => spectralWeight d (j + 1) + spectralWeight d j

private def spectralUpper (d : ℝ) (j : ℕ) : ℝ :=
  ((j : ℝ) + d - 1) / (2 * (j : ℝ) + d - 1)

private def spectralLower (d : ℝ) (j : ℕ) : ℝ :=
  (j : ℝ) / (2 * (j : ℝ) + d - 1)

private lemma spectralWeight_zero (d : ℝ) : spectralWeight d 0 = 1 := by
  simp [spectralWeight]

private lemma spectralWeight_succ (d : ℝ) (j : ℕ) :
    spectralWeight d (j + 1) = (d + (j : ℝ)) / ((j : ℝ) + 1) * spectralWeight d j := by
  rw [spectralWeight, spectralWeight, ascPochhammer_succ_eval, Nat.factorial_succ]
  push_cast
  have hj : (j : ℝ) + 1 ≠ 0 := by positivity
  have hf : (j ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr j.factorial_ne_zero
  field_simp [hj, hf]

private lemma spectralWeight_pos {d : ℝ} (hd : 0 < d) (j : ℕ) : 0 < spectralWeight d j := by
  induction j with
  | zero => rw [spectralWeight_zero]; exact zero_lt_one
  | succ j ih =>
    rw [spectralWeight_succ]
    exact mul_pos (div_pos (by linarith [Nat.cast_nonneg (α := ℝ) j]) (by positivity)) ih

private lemma spectralNodeWeight_zero (d : ℝ) : spectralNodeWeight d 0 = 1 := rfl

private lemma spectralNodeWeight_succ (d : ℝ) (j : ℕ) :
    spectralNodeWeight d (j + 1) = spectralWeight d (j + 1) + spectralWeight d j := rfl

private lemma spectralNodeWeight_pos {d : ℝ} (hd : 0 < d) (j : ℕ) :
    0 < spectralNodeWeight d j := by
  cases j with
  | zero => rw [spectralNodeWeight_zero]; exact zero_lt_one
  | succ j =>
    rw [spectralNodeWeight_succ]
    exact add_pos (spectralWeight_pos hd (j + 1)) (spectralWeight_pos hd j)

private lemma spectralUpper_pos {d : ℝ} (hd : 2 ≤ d) (j : ℕ) : 0 < spectralUpper d j := by
  rw [spectralUpper]
  refine div_pos ?_ ?_ <;> linarith [Nat.cast_nonneg (α := ℝ) j]

private lemma spectralUpper_succ (d : ℝ) (j : ℕ) :
    spectralUpper d (j + 1) = (d + (j : ℝ)) / (d + 2 * (j : ℝ) + 1) := by
  rw [spectralUpper]; push_cast; ring

private lemma spectralLower_succ (d : ℝ) (j : ℕ) :
    spectralLower d (j + 1) = ((j : ℝ) + 1) / (d + 2 * (j : ℝ) + 1) := by
  rw [spectralLower]; push_cast; ring

private lemma spectralNodeWeight_mul_upper {d : ℝ} (hd : 2 ≤ d) (j : ℕ) :
    spectralNodeWeight d j * spectralUpper d j = spectralWeight d j := by
  cases j with
  | zero =>
    rw [spectralNodeWeight_zero, spectralWeight_zero, spectralUpper, Nat.cast_zero, zero_add,
      mul_zero, zero_add, one_mul, div_self (by linarith : d - 1 ≠ 0)]
  | succ m =>
    rw [spectralNodeWeight_succ, spectralWeight_succ, spectralUpper_succ]
    have hden : d + 2 * (m : ℝ) + 1 ≠ 0 := by linarith [Nat.cast_nonneg (α := ℝ) m]
    have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
    field_simp [hden, hm1]
    ring

private lemma spectralNodeWeight_mul_lower {d : ℝ} (hd : 2 ≤ d) (j : ℕ) :
    spectralNodeWeight d (j + 1) * spectralLower d (j + 1) = spectralWeight d j := by
  rw [spectralNodeWeight_succ, spectralWeight_succ, spectralLower_succ]
  have hden : d + 2 * (j : ℝ) + 1 ≠ 0 := by linarith [Nat.cast_nonneg (α := ℝ) j]
  have hj1 : (j : ℝ) + 1 ≠ 0 := by positivity
  field_simp [hden, hj1]
  ring

private lemma symm_recurrence_tridiag {α : ℝ} (hα : 0 ≤ α) {j : ℕ} (hj : 1 ≤ j) (t : ℝ) :
    t * (normJacobiPoly ℝ α α j).eval t =
      spectralLower (2 * α + 2) j * (normJacobiPoly ℝ α α (j - 1)).eval t +
        spectralUpper (2 * α + 2) j * (normJacobiPoly ℝ α α (j + 1)).eval t := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, j = m + 1 := ⟨j - 1, by omega⟩
  rw [Nat.add_sub_cancel]
  have hrec := normJacobiPoly_symm_recurrence hα m t
  rw [show m + 2 = (m + 1) + 1 by omega] at hrec
  rw [spectralLower_succ, spectralUpper_succ]
  have hden : (2 * α + 2) + 2 * (m : ℝ) + 1 ≠ 0 := by
    linarith [Nat.cast_nonneg (α := ℝ) m]
  field_simp [hden]
  linear_combination -hrec

private def spectralMat (d : ℝ) (r : ℕ) : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ :=
  Matrix.of fun i j ↦
    (if i.val + 1 = j.val then
      spectralWeight d i.val / Real.sqrt (spectralNodeWeight d i.val * spectralNodeWeight d j.val)
    else 0) +
    (if j.val + 1 = i.val then
      spectralWeight d j.val / Real.sqrt (spectralNodeWeight d j.val * spectralNodeWeight d i.val)
    else 0) +
    (if i.val = r ∧ j.val = r then spectralUpper d r else 0)

private lemma isHermitian_spectralMat (d : ℝ) (r : ℕ) : (spectralMat d r).IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply, spectralMat, Matrix.of_apply, star_trivial, and_comm]
  ring

private lemma spectralMat_mulVec_apply (d : ℝ) (r : ℕ) (v : Fin (r + 1) → ℝ)
    (i : Fin (r + 1)) :
    (spectralMat d r *ᵥ v) i =
      (if h : i.val < r then
        spectralWeight d i.val /
          Real.sqrt (spectralNodeWeight d i.val * spectralNodeWeight d (i.val + 1)) *
          v ⟨i.val + 1, by omega⟩
      else 0) +
      (if h : 0 < i.val then
        spectralWeight d (i.val - 1) /
          Real.sqrt (spectralNodeWeight d (i.val - 1) * spectralNodeWeight d i.val) *
          v ⟨i.val - 1, by omega⟩
      else 0) +
      (if i.val = r then spectralUpper d r * v ⟨r, Nat.lt_succ_self r⟩ else 0) := by
  simp only [Matrix.mulVec, dotProduct, spectralMat, Matrix.of_apply, add_mul, sum_add_distrib]
  have h1 : (∑ j : Fin (r + 1),
      (if i.val + 1 = j.val then
        spectralWeight d i.val / Real.sqrt (spectralNodeWeight d i.val * spectralNodeWeight d j.val)
      else 0) * v j) =
      if h : i.val < r then
        spectralWeight d i.val /
          Real.sqrt (spectralNodeWeight d i.val * spectralNodeWeight d (i.val + 1)) *
          v ⟨i.val + 1, by omega⟩
      else 0 := by
    split_ifs with hir
    · let k : Fin (r + 1) := ⟨i.val + 1, by omega⟩
      have hite : ∀ j : Fin (r + 1),
          (if i.val + 1 = j.val then
            spectralWeight d i.val /
              Real.sqrt (spectralNodeWeight d i.val * spectralNodeWeight d j.val)
          else 0) * v j =
          if k = j then
            spectralWeight d i.val /
              Real.sqrt (spectralNodeWeight d i.val * spectralNodeWeight d j.val) * v j
          else 0 := fun j ↦ by
        by_cases h : k = j
        · have hj : i.val + 1 = j.val := by subst h; rfl
          simp [h, hj]
        · have hj : i.val + 1 ≠ j.val := fun h' ↦ h (Fin.ext h')
          simp [h, hj]
      simp only [hite, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, k]
    · exact Finset.sum_eq_zero fun j _ ↦ by
        simp [show i.val + 1 ≠ j.val by omega]
  have h2 : (∑ j : Fin (r + 1),
      (if j.val + 1 = i.val then
        spectralWeight d j.val / Real.sqrt (spectralNodeWeight d j.val * spectralNodeWeight d i.val)
      else 0) * v j) =
      if h : 0 < i.val then
        spectralWeight d (i.val - 1) /
          Real.sqrt (spectralNodeWeight d (i.val - 1) * spectralNodeWeight d i.val) *
          v ⟨i.val - 1, by omega⟩
      else 0 := by
    split_ifs with hi0
    · let k : Fin (r + 1) := ⟨i.val - 1, by omega⟩
      have hite : ∀ j : Fin (r + 1),
          (if j.val + 1 = i.val then
            spectralWeight d j.val /
              Real.sqrt (spectralNodeWeight d j.val * spectralNodeWeight d i.val)
          else 0) * v j =
          if k = j then
            spectralWeight d j.val /
              Real.sqrt (spectralNodeWeight d j.val * spectralNodeWeight d i.val) * v j
          else 0 := fun j ↦ by
        by_cases h : k = j
        · have hj : j.val + 1 = i.val := by subst h; dsimp [k]; omega
          simp [h, hj]
        · have hj : j.val + 1 ≠ i.val := fun h' ↦ h (Fin.ext (by dsimp [k]; omega))
          simp [h, hj]
      simp only [hite, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, k]
    · exact Finset.sum_eq_zero fun j _ ↦ by
        simp [show j.val + 1 ≠ i.val by omega]
  have h3 : (∑ j : Fin (r + 1),
      (if i.val = r ∧ j.val = r then spectralUpper d r else 0) * v j) =
      if i.val = r then spectralUpper d r * v ⟨r, Nat.lt_succ_self r⟩ else 0 := by
    split_ifs with hir
    · let k : Fin (r + 1) := ⟨r, Nat.lt_succ_self r⟩
      have hite : ∀ j : Fin (r + 1),
          (if i.val = r ∧ j.val = r then spectralUpper d r else 0) * v j =
          if k = j then spectralUpper d r * v j else 0 := fun j ↦ by
        by_cases h : k = j
        · have hj : j.val = r := by subst h; rfl
          simp [hir, h, hj]
        · have hj : j.val ≠ r := fun h' ↦ h (Fin.ext h'.symm)
          simp [h, hj]
      simp only [hite, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, k]
    · exact Finset.sum_eq_zero fun j _ ↦ by
        simp [hir]
  rw [h1, h2, h3]

private lemma sqrt_quad_offdiag {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (w x y : ℝ) :
    (Real.sqrt a * x) * (w / Real.sqrt (a * b) * (Real.sqrt b * y)) = w * x * y := by
  have hsa : Real.sqrt a ≠ 0 := (Real.sqrt_pos.mpr ha).ne'
  have hsb : Real.sqrt b ≠ 0 := (Real.sqrt_pos.mpr hb).ne'
  rw [Real.sqrt_mul ha.le]
  field_simp [hsa, hsb]

private lemma sqrt_weight_div_mul {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (w x : ℝ) :
    w / Real.sqrt (a * b) * (Real.sqrt b * x) = Real.sqrt a * (w / a * x) := by
  have hsa : Real.sqrt a ≠ 0 := (Real.sqrt_pos.mpr ha).ne'
  have hsb : Real.sqrt b ≠ 0 := (Real.sqrt_pos.mpr hb).ne'
  rw [Real.sqrt_mul ha.le]
  field_simp [hsa, hsb]
  rw [Real.sq_sqrt ha.le]
  ring

private lemma sqrt_weight_div_mul' {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (w x : ℝ) :
    w / Real.sqrt (b * a) * (Real.sqrt b * x) = Real.sqrt a * (w / a * x) := by
  rw [mul_comm b a]
  exact sqrt_weight_div_mul ha hb w x

private lemma spectralMat_quadratic_form {d : ℝ} (hd : 2 ≤ d) (r : ℕ) (g : Fin (r + 1) → ℝ) :
    (∑ i : Fin (r + 1), (Real.sqrt (spectralNodeWeight d i.val) * g i) ^ 2) -
      (∑ i : Fin (r + 1),
        (Real.sqrt (spectralNodeWeight d i.val) * g i) *
          (spectralMat d r *ᵥ (fun j ↦ Real.sqrt (spectralNodeWeight d j.val) * g j)) i) =
      ∑ m : Fin r,
        spectralWeight d m.val * (g m.succ - g m.castSucc) ^ 2 := by
  have hd0 : 0 < d := by linarith
  let u : Fin (r + 1) → ℝ := fun j ↦ Real.sqrt (spectralNodeWeight d j.val) * g j
  have hquad_term : ∀ i : Fin (r + 1),
      u i * (spectralMat d r *ᵥ u) i =
        (if h : i.val < r then
          spectralWeight d i.val * g i * g ⟨i.val + 1, by omega⟩
        else 0) +
        (if h : 0 < i.val then
          spectralWeight d (i.val - 1) * g ⟨i.val - 1, by omega⟩ * g i
        else 0) +
        (if i.val = r then spectralWeight d r * (g (Fin.last r)) ^ 2 else 0) := by
    intro i
    rw [spectralMat_mulVec_apply]
    dsimp only [u]
    have hbi : 0 < spectralNodeWeight d i.val := spectralNodeWeight_pos hd0 i.val
    have hterm1 : (Real.sqrt (spectralNodeWeight d i.val) * g i) *
        (if h : i.val < r then
          spectralWeight d i.val /
            Real.sqrt (spectralNodeWeight d i.val * spectralNodeWeight d (i.val + 1)) *
            (Real.sqrt (spectralNodeWeight d (i.val + 1)) * g ⟨i.val + 1, by omega⟩)
        else 0) =
        if h : i.val < r then
          spectralWeight d i.val * g i * g ⟨i.val + 1, by omega⟩
        else 0 := by
      split_ifs with hir
      · exact sqrt_quad_offdiag hbi (spectralNodeWeight_pos hd0 (i.val + 1)) _ _ _
      · simp
    have hterm2 : (Real.sqrt (spectralNodeWeight d i.val) * g i) *
        (if h : 0 < i.val then
          spectralWeight d (i.val - 1) /
            Real.sqrt (spectralNodeWeight d (i.val - 1) * spectralNodeWeight d i.val) *
            (Real.sqrt (spectralNodeWeight d (i.val - 1)) * g ⟨i.val - 1, by omega⟩)
        else 0) =
        if h : 0 < i.val then
          spectralWeight d (i.val - 1) * g ⟨i.val - 1, by omega⟩ * g i
        else 0 := by
      split_ifs with hi0
      · rw [mul_comm (spectralNodeWeight d (i.val - 1)) (spectralNodeWeight d i.val),
          sqrt_quad_offdiag hbi (spectralNodeWeight_pos hd0 (i.val - 1))]
        ring
      · simp
    have hterm3 : (Real.sqrt (spectralNodeWeight d i.val) * g i) *
        (if i.val = r then
          spectralUpper d r * (Real.sqrt (spectralNodeWeight d r) * g ⟨r, Nat.lt_succ_self r⟩)
        else 0) =
        if i.val = r then spectralWeight d r * (g (Fin.last r)) ^ 2 else 0 := by
      split_ifs with hir
      · have hieq : i = Fin.last r := Fin.ext hir
        have hlast : (⟨r, Nat.lt_succ_self r⟩ : Fin (r + 1)) = Fin.last r := rfl
        rw [hieq, hlast]
        simp only [Fin.val_last]
        have hsq : Real.sqrt (spectralNodeWeight d r) *
            Real.sqrt (spectralNodeWeight d r) = spectralNodeWeight d r :=
          Real.mul_self_sqrt (spectralNodeWeight_pos hd0 r).le
        have hbal := spectralNodeWeight_mul_upper hd r
        rw [← hbal]
        nth_rw 3 [← hsq]
        ring
      · simp
    rw [mul_add, mul_add, hterm1, hterm2, hterm3]
  have hquad_sum : (∑ i : Fin (r + 1), u i * (spectralMat d r *ᵥ u) i) =
      2 * (∑ m : Fin r, spectralWeight d m.val * g m.castSucc * g m.succ) +
        spectralWeight d r * (g (Fin.last r)) ^ 2 := by
    simp_rw [hquad_term, sum_add_distrib]
    have hs1 : (∑ i : Fin (r + 1),
        if h : i.val < r then spectralWeight d i.val * g i * g ⟨i.val + 1, by omega⟩ else 0) =
        ∑ m : Fin r, spectralWeight d m.val * g m.castSucc * g m.succ := by
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last, lt_irrefl, ↓reduceDIte, add_zero]
      refine sum_congr rfl fun m _ ↦ ?_
      simp only [m.isLt, ↓reduceDIte]
      rfl
    have hs2 : (∑ i : Fin (r + 1),
        if h : 0 < i.val then
          spectralWeight d (i.val - 1) * g ⟨i.val - 1, by omega⟩ * g i
        else 0) =
        ∑ m : Fin r, spectralWeight d m.val * g m.castSucc * g m.succ := by
      rw [Fin.sum_univ_succ]
      simp only [Fin.val_zero, Fin.val_succ, lt_irrefl, ↓reduceDIte, zero_add]
      refine sum_congr rfl fun m _ ↦ ?_
      simp only [Nat.succ_pos m.val, ↓reduceDIte, Nat.add_sub_cancel]
      rfl
    have hs3 : (∑ i : Fin (r + 1),
        if i.val = r then spectralWeight d r * (g (Fin.last r)) ^ 2 else 0) =
        spectralWeight d r * (g (Fin.last r)) ^ 2 := by
      have hite : ∀ i : Fin (r + 1),
          (if i.val = r then spectralWeight d r * (g (Fin.last r)) ^ 2 else 0) =
          if Fin.last r = i then spectralWeight d r * (g (Fin.last r)) ^ 2 else 0 := fun i ↦ by
        by_cases h : Fin.last r = i
        · have hi : i.val = r := by subst h; rfl
          simp [h, hi]
        · have hi : i.val ≠ r := fun h' ↦ h (Fin.ext h'.symm)
          simp [h, hi]
      simp only [hite, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    rw [hs1, hs2, hs3]
    ring
  have hdiag_sum : (∑ i : Fin (r + 1), (u i) ^ 2) =
      (∑ m : Fin r, spectralWeight d m.val * (g m.castSucc) ^ 2) +
        (∑ m : Fin r, spectralWeight d m.val * (g m.succ) ^ 2) +
        spectralWeight d r * (g (Fin.last r)) ^ 2 := by
    have hsq : ∀ i : Fin (r + 1), (u i) ^ 2 = spectralNodeWeight d i.val * (g i) ^ 2 := by
      intro i
      dsimp only [u]
      rw [mul_pow, Real.sq_sqrt (spectralNodeWeight_pos hd0 i.val).le]
    simp_rw [hsq]
    have hW1 : (∑ i : Fin (r + 1), spectralWeight d i.val * (g i) ^ 2) =
        (∑ m : Fin r, spectralWeight d m.val * (g m.castSucc) ^ 2) +
          spectralWeight d r * (g (Fin.last r)) ^ 2 := by
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last]
    have hW2 : (∑ i : Fin (r + 1), spectralWeight d i.val * (g i) ^ 2) =
        spectralWeight d 0 * (g 0) ^ 2 +
          ∑ m : Fin r, spectralWeight d (m.val + 1) * (g m.succ) ^ 2 := by
      rw [Fin.sum_univ_succ]
      simp only [Fin.val_zero, Fin.val_succ]
    have hW_eq := hW2.symm.trans hW1
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, Fin.val_succ, spectralNodeWeight_zero, spectralNodeWeight_succ,
      add_mul, sum_add_distrib]
    rw [← spectralWeight_zero d]
    linarith [hW_eq]
  change (∑ i : Fin (r + 1), (u i) ^ 2) - (∑ i : Fin (r + 1), u i * (spectralMat d r *ᵥ u) i) = _
  rw [hdiag_sum, hquad_sum]
  have hcomm : ∀ m : Fin r,
      spectralWeight d m.val * (2 * g m.succ * g m.castSucc) =
        2 * (spectralWeight d m.val * g m.castSucc * g m.succ) := fun m ↦ by ring
  simp_rw [sub_sq, mul_add, mul_sub, hcomm, sum_add_distrib, sum_sub_distrib, ← mul_sum]
  ring

private lemma spectralMat_eigenvector_spec {α : ℝ} (hα : 0 ≤ α) {r : ℕ} (hr : 1 ≤ r)
    (μ : ℝ) (v : Fin (r + 1) → ℝ) (hv_ne : v ≠ 0)
    (hv_eig : spectralMat (2 * α + 2) r *ᵥ v = μ • v) :
    (μ = 1 ∧ ∃ h0 : ℝ,
      ∀ j : Fin (r + 1), v j = h0 * Real.sqrt (spectralNodeWeight (2 * α + 2) j.val)) ∨
      (normJacobiPoly ℝ (α + 1) α r).eval μ = 0 := by
  set d : ℝ := 2 * α + 2
  have hd : 2 ≤ d := by dsimp [d]; linarith
  have hd0 : 0 < d := by linarith
  let h : ∀ m : ℕ, m ≤ r → ℝ := fun m hm ↦
    v ⟨m, by omega⟩ / Real.sqrt (spectralNodeWeight d m)
  have hv_eq : ∀ (m : ℕ) (hm : m ≤ r),
      v ⟨m, by omega⟩ = Real.sqrt (spectralNodeWeight d m) * h m hm := by
    intro m hm
    dsimp only [h]
    have hsb : Real.sqrt (spectralNodeWeight d m) ≠ 0 :=
      (Real.sqrt_pos.mpr (spectralNodeWeight_pos hd0 m)).ne'
    field_simp [hsb]
  have hrow0 : μ * h 0 (Nat.zero_le r) = h 1 hr := by
    have hev := congrFun hv_eig ⟨0, Nat.zero_lt_succ r⟩
    rw [spectralMat_mulVec_apply] at hev
    have hr0 : 0 < r := by omega
    simp only [hr0, lt_irrefl, show (0 : ℕ) ≠ r by omega, ↓reduceDIte, ↓reduceIte,
      add_zero, zero_add, Pi.smul_apply, smul_eq_mul] at hev
    have h1eq : (⟨1, Nat.succ_lt_succ hr0⟩ : Fin (r + 1)) = ⟨1, by omega⟩ := rfl
    rw [h1eq, hv_eq 0 (Nat.zero_le r), hv_eq 1 hr,
      sqrt_weight_div_mul (spectralNodeWeight_pos hd0 0) (spectralNodeWeight_pos hd0 1)] at hev
    have hs0 : Real.sqrt (spectralNodeWeight d 0) ≠ 0 :=
      (Real.sqrt_pos.mpr (spectralNodeWeight_pos hd0 0)).ne'
    have hmul := mul_left_cancel₀ hs0 (by linarith :
      Real.sqrt (spectralNodeWeight d 0) * (spectralWeight d 0 / spectralNodeWeight d 0 * h 1 hr) =
        Real.sqrt (spectralNodeWeight d 0) * (μ * h 0 (Nat.zero_le r)))
    rw [spectralNodeWeight_zero, spectralWeight_zero, div_one, one_mul] at hmul
    exact hmul.symm
  have hrow_mid : ∀ (m : ℕ) (hm0 : 0 < m) (hmr : m < r),
      μ * h m hmr.le =
        spectralLower d m * h (m - 1) (by omega) +
          spectralUpper d m * h (m + 1) (by omega) := by
    intro m hm0 hmr
    have hev := congrFun hv_eig ⟨m, by omega⟩
    rw [spectralMat_mulVec_apply] at hev
    simp only [hmr, hm0, hmr.ne, ↓reduceDIte, ↓reduceIte, add_zero, Pi.smul_apply,
      smul_eq_mul] at hev
    have hbm := spectralNodeWeight_pos hd0 m
    rw [hv_eq m hmr.le, hv_eq (m + 1) (by omega), hv_eq (m - 1) (by omega),
      sqrt_weight_div_mul hbm (spectralNodeWeight_pos hd0 (m + 1)),
      sqrt_weight_div_mul' hbm (spectralNodeWeight_pos hd0 (m - 1))] at hev
    have hsm : Real.sqrt (spectralNodeWeight d m) ≠ 0 := (Real.sqrt_pos.mpr hbm).ne'
    have hmul := mul_left_cancel₀ hsm (by linear_combination hev :
      Real.sqrt (spectralNodeWeight d m) *
        (spectralWeight d (m - 1) / spectralNodeWeight d m * h (m - 1) (by omega) +
          spectralWeight d m / spectralNodeWeight d m * h (m + 1) (by omega)) =
        Real.sqrt (spectralNodeWeight d m) * (μ * h m hmr.le))
    have hup : spectralWeight d m / spectralNodeWeight d m = spectralUpper d m := by
      have hb := spectralNodeWeight_mul_upper hd m
      field_simp [hbm.ne']; linarith
    have hlo : spectralWeight d (m - 1) / spectralNodeWeight d m = spectralLower d m := by
      obtain ⟨p, rfl⟩ : ∃ p : ℕ, m = p + 1 := ⟨m - 1, by omega⟩
      rw [Nat.add_sub_cancel]
      have hb := spectralNodeWeight_mul_lower hd p
      field_simp [hbm.ne']; linarith
    rw [hup, hlo] at hmul
    exact hmul.symm
  have hpoly : ∀ (m : ℕ) (hm : m ≤ r),
      h m hm = h 0 (Nat.zero_le r) * (normJacobiPoly ℝ α α m).eval μ := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro hm
      rcases m with _ | _ | p
      · rw [normJacobiPoly_symm_eval_zero, mul_one]
      · rw [normJacobiPoly_symm_eval_one hα, ← hrow0, mul_comm]
      · have hp1_lt : p + 1 < r := by omega
        have hstep := hrow_mid (p + 1) (Nat.succ_pos p) hp1_lt
        have hp_eq : h (p + 1 - 1) (by omega) = h p (by omega) := by congr 1; omega
        have hp2_eq : h (p + 1 + 1) (by omega) = h (p + 2) hm := rfl
        rw [hp_eq, hp2_eq, ih (p + 1) (by omega) hp1_lt.le, ih p (by omega) (by omega)] at hstep
        have ha_pos : 0 < spectralUpper d (p + 1) := spectralUpper_pos hd (p + 1)
        have htri : μ * (normJacobiPoly ℝ α α (p + 1)).eval μ =
            spectralLower d (p + 1) * (normJacobiPoly ℝ α α p).eval μ +
              spectralUpper d (p + 1) * (normJacobiPoly ℝ α α (p + 2)).eval μ := by
          simpa [d] using symm_recurrence_tridiag hα (by omega : 1 ≤ p + 1) μ
        have hs1 : spectralUpper d (p + 1) * h (p + 2) hm =
            μ * (h 0 (Nat.zero_le r) * (normJacobiPoly ℝ α α (p + 1)).eval μ) -
              spectralLower d (p + 1) *
                (h 0 (Nat.zero_le r) * (normJacobiPoly ℝ α α p).eval μ) := by
          linarith [hstep]
        have hs2 : spectralUpper d (p + 1) * (normJacobiPoly ℝ α α (p + 2)).eval μ =
            μ * (normJacobiPoly ℝ α α (p + 1)).eval μ -
              spectralLower d (p + 1) * (normJacobiPoly ℝ α α p).eval μ := by
          linarith [htri]
        have hdiff : spectralUpper d (p + 1) * h (p + 2) hm =
            spectralUpper d (p + 1) *
              (h 0 (Nat.zero_le r) * (normJacobiPoly ℝ α α (p + 2)).eval μ) := by
          rw [hs1, mul_left_comm (spectralUpper d (p + 1)), hs2]
          ring
        exact mul_left_cancel₀ ha_pos.ne' hdiff
  have hh0_ne : h 0 (Nat.zero_le r) ≠ 0 := by
    intro hh0
    apply hv_ne
    ext j
    rw [hv_eq j.val (by omega), hpoly j.val (by omega), hh0, zero_mul, mul_zero, Pi.zero_apply]
  have hrow_last : μ * h r le_rfl = spectralLower d r * h (r - 1) (by omega) +
      spectralUpper d r * h r le_rfl := by
    have hev := congrFun hv_eig ⟨r, Nat.lt_succ_self r⟩
    rw [spectralMat_mulVec_apply] at hev
    have hr0 : 0 < r := by omega
    simp only [lt_irrefl, hr0, ↓reduceDIte, ↓reduceIte, zero_add, Pi.smul_apply,
      smul_eq_mul] at hev
    have hbr := spectralNodeWeight_pos hd0 r
    rw [hv_eq r le_rfl, hv_eq (r - 1) (by omega),
      sqrt_weight_div_mul' hbr (spectralNodeWeight_pos hd0 (r - 1))] at hev
    have hsr : Real.sqrt (spectralNodeWeight d r) ≠ 0 := (Real.sqrt_pos.mpr hbr).ne'
    have hmul := mul_left_cancel₀ hsr (by linear_combination hev :
      Real.sqrt (spectralNodeWeight d r) *
        (spectralWeight d (r - 1) / spectralNodeWeight d r * h (r - 1) (by omega) +
          spectralUpper d r * h r le_rfl) =
        Real.sqrt (spectralNodeWeight d r) * (μ * h r le_rfl))
    have hlo : spectralWeight d (r - 1) / spectralNodeWeight d r = spectralLower d r := by
      obtain ⟨p, rfl⟩ : ∃ p : ℕ, r = p + 1 := ⟨r - 1, by omega⟩
      rw [Nat.add_sub_cancel]
      have hb := spectralNodeWeight_mul_lower hd p
      field_simp [hbr.ne']; linarith
    rw [hlo] at hmul
    exact hmul.symm
  rw [hpoly r le_rfl, hpoly (r - 1) (by omega)] at hrow_last
  have htri_r : μ * (normJacobiPoly ℝ α α r).eval μ =
      spectralLower d r * (normJacobiPoly ℝ α α (r - 1)).eval μ +
        spectralUpper d r * (normJacobiPoly ℝ α α (r + 1)).eval μ := by
    simpa [d] using symm_recurrence_tridiag hα hr μ
  have har_pos : 0 < spectralUpper d r := spectralUpper_pos hd r
  have hU_eq : (normJacobiPoly ℝ α α r).eval μ - (normJacobiPoly ℝ α α (r + 1)).eval μ = 0 := by
    have hs1 : h 0 (Nat.zero_le r) * (spectralUpper d r * (normJacobiPoly ℝ α α r).eval μ) =
        h 0 (Nat.zero_le r) * (μ * (normJacobiPoly ℝ α α r).eval μ -
          spectralLower d r * (normJacobiPoly ℝ α α (r - 1)).eval μ) := by
      linarith [hrow_last]
    have hs2 : spectralUpper d r * (normJacobiPoly ℝ α α (r + 1)).eval μ =
        μ * (normJacobiPoly ℝ α α r).eval μ -
          spectralLower d r * (normJacobiPoly ℝ α α (r - 1)).eval μ := by
      linarith [htri_r]
    have h1 : h 0 (Nat.zero_le r) * (spectralUpper d r *
        ((normJacobiPoly ℝ α α r).eval μ - (normJacobiPoly ℝ α α (r + 1)).eval μ)) = 0 := by
      rw [mul_sub, mul_sub, hs1, hs2, sub_self]
    exact mul_eq_zero.mp (mul_eq_zero.mp h1 |>.resolve_left hh0_ne) |>.resolve_left har_pos.ne'
  have hcont := contiguous_difference_eval hα r μ
  rw [hU_eq, mul_zero] at hcont
  have hden_pos : 0 < (r : ℝ) + α + 1 := by linarith [Nat.cast_nonneg (α := ℝ) r]
  rcases mul_eq_zero.mp hcont with h1m | hQ
  · have hμ : μ = 1 := by linarith [mul_eq_zero.mp h1m |>.resolve_left hden_pos.ne']
    subst hμ
    left
    refine ⟨rfl, h 0 (Nat.zero_le r), fun j ↦ ?_⟩
    rw [hv_eq j.val (by omega), hpoly j.val (by omega),
      eval_one_normJacobiPoly (by linarith : -1 < α), mul_one, mul_comm]
  · exact Or.inr hQ

private lemma spectral_rayleigh_quotient {α : ℝ} (hα : 0 ≤ α) {r : ℕ} (hr : 1 ≤ r)
    (f : Fin (r + 1) → ℝ) :
    (1 - jacobiLargestZero (α + 1) α r) *
      (∑ j : Fin (r + 1), spectralNodeWeight (2 * α + 2) j.val *
        (f j - (∑ i : Fin (r + 1), spectralNodeWeight (2 * α + 2) i.val * f i) /
          (∑ i : Fin (r + 1), spectralNodeWeight (2 * α + 2) i.val)) ^ 2) ≤
      ∑ m : Fin r,
        spectralWeight (2 * α + 2) m.val * (f m.succ - f m.castSucc) ^ 2 := by
  classical
  set d : ℝ := 2 * α + 2
  have hd : 2 ≤ d := by dsimp [d]; linarith
  have hd0 : 0 < d := by linarith
  set B0 : ℝ := ∑ i : Fin (r + 1), spectralNodeWeight d i.val
  have hB0_pos : 0 < B0 :=
    Finset.sum_pos (fun i _ ↦ spectralNodeWeight_pos hd0 i.val)
      ⟨⟨0, Nat.zero_lt_succ r⟩, Finset.mem_univ _⟩
  let fbar : ℝ := (∑ i : Fin (r + 1), spectralNodeWeight d i.val * f i) / B0
  let g : Fin (r + 1) → ℝ := fun j ↦ f j - fbar
  have hg_orth : ∑ j : Fin (r + 1), spectralNodeWeight d j.val * g j = 0 := by
    dsimp only [g, fbar]
    simp_rw [mul_sub, sum_sub_distrib, ← sum_mul]
    change (∑ x : Fin (r + 1), spectralNodeWeight d x.val * f x) -
      B0 * ((∑ i : Fin (r + 1), spectralNodeWeight d i.val * f i) / B0) = 0
    rw [mul_div_cancel₀ _ hB0_pos.ne', sub_self]
  let S : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ := spectralMat d r
  have hS : S.IsHermitian := isHermitian_spectralMat d r
  let v := hS.eigenvectorBasis
  let μ := hS.eigenvalues
  let u_fun : Fin (r + 1) → ℝ := fun j ↦ Real.sqrt (spectralNodeWeight d j.val) * g j
  let u : EuclideanSpace ℝ (Fin (r + 1)) := WithLp.toLp 2 u_fun
  let c : Fin (r + 1) → ℝ := fun m ↦ v.repr u m
  have hu_exp : u = ∑ m : Fin (r + 1), c m • v m := (v.sum_repr u).symm
  have hinner_uu_coord : inner ℝ u u = ∑ j : Fin (r + 1), (u_fun j) ^ 2 := by
    rw [EuclideanSpace.inner_toLp_toLp]
    simp only [dotProduct, star_trivial, sq]
  have hinner_uu_spec : inner ℝ u u = ∑ m : Fin (r + 1), (c m) ^ 2 := by
    conv_lhs => rw [hu_exp]
    simp_rw [sum_inner, inner_sum, inner_smul_left, inner_smul_right,
      orthonormal_iff_ite.mp v.orthonormal]
    simp [sq]
  let Su : EuclideanSpace ℝ (Fin (r + 1)) := WithLp.toLp 2 (S *ᵥ u_fun)
  have hinner_uSu_coord : inner ℝ u Su = ∑ i : Fin (r + 1), u_fun i * (S *ᵥ u_fun) i := by
    rw [EuclideanSpace.inner_toLp_toLp]
    simp only [dotProduct, star_trivial, mul_comm]
  have hinner_vm_Su : ∀ m : Fin (r + 1), inner ℝ (v m) Su = μ m * c m := by
    intro m
    have hvm_eq : v m = WithLp.toLp 2 (WithLp.ofLp (v m)) := rfl
    have heig : S *ᵥ WithLp.ofLp (v m) = μ m • WithLp.ofLp (v m) :=
      hS.mulVec_eigenvectorBasis m
    have hrepr : c m = inner ℝ (v m) u := v.repr_apply_apply u m
    have hdot : WithLp.ofLp (v m) ⬝ᵥ (S *ᵥ u_fun) = (S *ᵥ WithLp.ofLp (v m)) ⬝ᵥ u_fun := by
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      have hij : S i j = S j i := by
        have h := congrFun (congrFun hS.eq i) j
        simpa [Matrix.conjTranspose_apply] using h.symm
      rw [hij]; ring
    rw [hvm_eq, EuclideanSpace.inner_toLp_toLp]
    simp only [star_trivial]
    rw [dotProduct_comm, hdot, heig, smul_dotProduct, smul_eq_mul, dotProduct_comm, hrepr]
    nth_rw 2 [hvm_eq]
    rw [EuclideanSpace.inner_toLp_toLp]
    simp only [star_trivial]
  have hinner_uSu_spec : inner ℝ u Su = ∑ m : Fin (r + 1), μ m * (c m) ^ 2 := by
    conv_lhs => rw [hu_exp]
    simp_rw [sum_inner, inner_smul_left, hinner_vm_Su]
    refine sum_congr rfl fun m _ ↦ by
      have hstar : (starRingEnd ℝ) (c m) = c m := by simp
      rw [hstar]
      ring
  set ξ : ℝ := jacobiLargestZero (α + 1) α r
  have hterm_le : ∀ m : Fin (r + 1), (1 - ξ) * (c m) ^ 2 ≤ (1 - μ m) * (c m) ^ 2 := by
    intro m
    have hvm_ne : WithLp.ofLp (v m) ≠ 0 := by
      intro hz
      have h1 : ‖v m‖ = 1 := v.orthonormal.1 m
      have h0 : v m = 0 := PiLp.ext fun j ↦ congrFun hz j
      rw [h0, norm_zero] at h1
      exact zero_ne_one h1
    rcases spectralMat_eigenvector_spec hα hr (μ m) (WithLp.ofLp (v m)) hvm_ne
        (hS.mulVec_eigenvectorBasis m) with
      ⟨_, h0, hvm⟩ | hQ
    · have hcm0 : c m = 0 := by
        have hrepr : c m = inner ℝ (v m) u := v.repr_apply_apply u m
        rw [hrepr]
        have hinner : inner ℝ (v m) u =
            ∑ j : Fin (r + 1), WithLp.ofLp (v m) j * u_fun j := by
          have hv_eq : v m = WithLp.toLp 2 (WithLp.ofLp (v m)) := rfl
          rw [hv_eq, EuclideanSpace.inner_toLp_toLp]
          simp only [dotProduct, star_trivial, mul_comm]
        rw [hinner]
        have hsum0 : (∑ j : Fin (r + 1), WithLp.ofLp (v m) j * u_fun j) =
            h0 * ∑ j : Fin (r + 1), spectralNodeWeight d j.val * g j := by
          rw [mul_sum]
          refine sum_congr rfl fun j _ ↦ ?_
          rw [hvm j]
          dsimp only [u_fun]
          have hsq : Real.sqrt (spectralNodeWeight d j.val) *
              Real.sqrt (spectralNodeWeight d j.val) = spectralNodeWeight d j.val :=
            Real.mul_self_sqrt (spectralNodeWeight_pos hd0 j.val).le
          calc (h0 * Real.sqrt (spectralNodeWeight d j.val)) *
                (Real.sqrt (spectralNodeWeight d j.val) * g j)
              = h0 * ((Real.sqrt (spectralNodeWeight d j.val) *
                  Real.sqrt (spectralNodeWeight d j.val)) * g j) := by ring
            _ = _ := by rw [hsq]
        rw [hsum0, hg_orth, mul_zero]
      rw [hcm0, sq, mul_zero, mul_zero]; simp
    · have hle : μ m ≤ ξ := by
        by_contra hlt
        push Not at hlt
        have hpos := eval_normJacobiPoly_pos_of_gt_jacobiLargestZero
          (by linarith : -1 < α + 1) (by linarith : -1 < α) hr hlt
        linarith
      exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg (c m))
  have hspec_chain : (1 - ξ) * (∑ j : Fin (r + 1), (u_fun j) ^ 2) ≤
      (∑ i : Fin (r + 1), (u_fun i) ^ 2) - (∑ i : Fin (r + 1), u_fun i * (S *ᵥ u_fun) i) := by
    calc (1 - ξ) * (∑ j : Fin (r + 1), (u_fun j) ^ 2)
        = (1 - ξ) * (∑ m : Fin (r + 1), (c m) ^ 2) := by rw [← hinner_uu_coord, hinner_uu_spec]
      _ = ∑ m : Fin (r + 1), (1 - ξ) * (c m) ^ 2 := by rw [mul_sum]
      _ ≤ ∑ m : Fin (r + 1), (1 - μ m) * (c m) ^ 2 := Finset.sum_le_sum fun m _ ↦ hterm_le m
      _ = (∑ m : Fin (r + 1), (c m) ^ 2) - (∑ m : Fin (r + 1), μ m * (c m) ^ 2) := by
          simp_rw [sub_mul, one_mul, sum_sub_distrib]
      _ = (∑ i : Fin (r + 1), (u_fun i) ^ 2) -
            (∑ i : Fin (r + 1), u_fun i * (S *ᵥ u_fun) i) := by
          rw [← hinner_uu_spec, hinner_uu_coord, ← hinner_uSu_spec, hinner_uSu_coord]
  have hu_sq_sum : (∑ j : Fin (r + 1), (u_fun j) ^ 2) =
      ∑ j : Fin (r + 1), spectralNodeWeight d j.val * (g j) ^ 2 := by
    refine sum_congr rfl fun j _ ↦ ?_
    dsimp only [u_fun]
    rw [mul_pow, Real.sq_sqrt (spectralNodeWeight_pos hd0 j.val).le]
  have hdiff_g : (∑ m : Fin r, spectralWeight d m.val * (g m.succ - g m.castSucc) ^ 2) =
      ∑ m : Fin r, spectralWeight d m.val * (f m.succ - f m.castSucc) ^ 2 := by
    refine sum_congr rfl fun m _ ↦ ?_
    dsimp only [g]
    ring
  rw [← hu_sq_sum]
  exact hspec_chain.trans_eq ((spectralMat_quadratic_form hd r g).trans hdiff_g)

end SpectralRayleigh

section MomentsAndRationalBound

private lemma sum_pochhammer_div_factorial (γ : ℝ) (m : ℕ) :
    (∑ j ∈ Finset.range (m + 1), (ascPochhammer ℝ j).eval γ / (j ! : ℝ)) =
      (ascPochhammer ℝ m).eval (γ + 1) / (m ! : ℝ) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ, ih]
    have hleft : (ascPochhammer ℝ (m + 1)).eval γ = γ * (ascPochhammer ℝ m).eval (γ + 1) := by
      simp [ascPochhammer_succ_left]
    have hright : (ascPochhammer ℝ (m + 1)).eval (γ + 1) =
        (ascPochhammer ℝ m).eval (γ + 1) * (γ + 1 + (m : ℝ)) :=
      ascPochhammer_succ_eval m (γ + 1)
    rw [hleft, hright, Nat.factorial_succ]
    push_cast
    have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
    have hmf : (m ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
    field_simp [hm1, hmf]
    ring

private lemma sum_spectralWeight_eq (d : ℝ) {r : ℕ} (hr : 1 ≤ r) :
    (∑ j ∈ Finset.range r, spectralWeight d j) =
      (ascPochhammer ℝ (r - 1)).eval (d + 1) / ((r - 1)! : ℝ) := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, r = m + 1 := ⟨r - 1, by omega⟩
  rw [Nat.add_sub_cancel]
  exact sum_pochhammer_div_factorial d m

private lemma spectralWeight_succ_shift (d : ℝ) (j : ℕ) :
    spectralWeight d (j + 1) =
      d / ((j : ℝ) + 1) * ((ascPochhammer ℝ j).eval (d + 1) / (j ! : ℝ)) := by
  have hleft : (ascPochhammer ℝ (j + 1)).eval d = d * (ascPochhammer ℝ j).eval (d + 1) := by
    simp [ascPochhammer_succ_left]
  rw [spectralWeight, Nat.factorial_succ, hleft]
  push_cast
  have hj1 : (j : ℝ) + 1 ≠ 0 := by positivity
  have hjf : (j ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr j.factorial_ne_zero
  field_simp [hj1, hjf]

private lemma pochhammer_shift_two (d : ℝ) (hd : 0 < d + 1) (m : ℕ) :
    (ascPochhammer ℝ m).eval (d + 2) / (m ! : ℝ) =
      (d + 1 + (m : ℝ)) / (d + 1) * ((ascPochhammer ℝ m).eval (d + 1) / (m ! : ℝ)) := by
  have hleft : (ascPochhammer ℝ (m + 1)).eval (d + 1) =
      (d + 1) * (ascPochhammer ℝ m).eval (d + 2) := by
    rw [ascPochhammer_succ_left, eval_mul, eval_comp, eval_add, eval_X, eval_one,
      show d + 1 + 1 = d + 2 by ring]
  have hright : (ascPochhammer ℝ (m + 1)).eval (d + 1) =
      (ascPochhammer ℝ m).eval (d + 1) * (d + 1 + (m : ℝ)) :=
    ascPochhammer_succ_eval m (d + 1)
  have heq := hleft.symm.trans hright
  rw [← mul_div_mul_left _ _ hd.ne', heq, mul_comm ((ascPochhammer ℝ m).eval (d + 1)) _,
    mul_div_mul_comm]

private lemma pochhammer_pred_eq (d : ℝ) (hd : 0 < d + 1) {r : ℕ} (hr : 2 ≤ r) :
    (ascPochhammer ℝ (r - 2)).eval (d + 2) / ((r - 2)! : ℝ) =
      ((r : ℝ) - 1) / (d + 1) *
        ((ascPochhammer ℝ (r - 1)).eval (d + 1) / ((r - 1)! : ℝ)) := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, r = m + 2 := ⟨r - 2, by omega⟩
  rw [show m + 2 - 2 = m by omega, show m + 2 - 1 = m + 1 by omega]
  have hleft : (ascPochhammer ℝ (m + 1)).eval (d + 1) =
      (d + 1) * (ascPochhammer ℝ m).eval (d + 2) := by
    rw [ascPochhammer_succ_left, eval_mul, eval_comp, eval_add, eval_X, eval_one,
      show d + 1 + 1 = d + 2 by ring]
  rw [← mul_div_mul_left _ _ hd.ne', ← hleft, Nat.factorial_succ]
  push_cast
  have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
  rw [show (m : ℝ) + 2 - 1 = (m : ℝ) + 1 by ring, ← mul_div_mul_comm,
    ← mul_div_mul_left _ _ hm1]
  congr 1; ring

private lemma pochhammer_pred_two_eq {d : ℝ} (hd1 : d + 1 ≠ 0) (hd2 : d + 2 ≠ 0)
    {r : ℕ} (hr : 3 ≤ r) :
    (ascPochhammer ℝ (r - 3)).eval (d + 3) / ((r - 3)! : ℝ) =
      ((r : ℝ) - 1) * ((r : ℝ) - 2) / ((d + 1) * (d + 2)) *
        ((ascPochhammer ℝ (r - 1)).eval (d + 1) / ((r - 1)! : ℝ)) := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, r = m + 3 := ⟨r - 3, by omega⟩
  rw [show m + 3 - 3 = m by omega, show m + 3 - 1 = m + 2 by omega]
  have hs1 : (ascPochhammer ℝ (m + 2)).eval (d + 1) =
      (d + 1) * (ascPochhammer ℝ (m + 1)).eval (d + 2) := by
    rw [ascPochhammer_succ_left, eval_mul, eval_comp, eval_add, eval_X, eval_one,
      show d + 1 + 1 = d + 2 by ring]
  have hs2 : (ascPochhammer ℝ (m + 1)).eval (d + 2) =
      (d + 2) * (ascPochhammer ℝ m).eval (d + 3) := by
    rw [ascPochhammer_succ_left, eval_mul, eval_comp, eval_add, eval_X, eval_one,
      show d + 2 + 1 = d + 3 by ring]
  have hcomb : (ascPochhammer ℝ (m + 2)).eval (d + 1) =
      ((d + 1) * (d + 2)) * (ascPochhammer ℝ m).eval (d + 3) := by
    rw [hs1, hs2, mul_assoc]
  rw [← mul_div_mul_left _ _ (mul_ne_zero hd1 hd2), ← hcomb, Nat.factorial_succ,
    Nat.factorial_succ]
  push_cast
  have hm12 : ((m : ℝ) + 1 + 1) * ((m : ℝ) + 1) ≠ 0 := by positivity
  rw [show (m : ℝ) + 3 - 1 = (m : ℝ) + 1 + 1 by ring,
    show (m : ℝ) + 3 - 2 = (m : ℝ) + 1 by ring,
    ← mul_div_mul_comm, ← mul_div_mul_left _ _ hm12]
  congr 1; ring

private lemma sum_spectralNodeWeight_eq (d : ℝ) {r : ℕ} (hr : 1 ≤ r) :
    (∑ j ∈ Finset.range (r + 1), spectralNodeWeight d j) =
      ((ascPochhammer ℝ (r - 1)).eval (d + 1) / ((r - 1)! : ℝ)) *
        ((d + 2 * (r : ℝ)) / (r : ℝ)) := by
  set C : ℝ := (ascPochhammer ℝ (r - 1)).eval (d + 1) / ((r - 1)! : ℝ)
  have hsum : (∑ j ∈ Finset.range (r + 1), spectralNodeWeight d j) =
      2 * (∑ j ∈ Finset.range r, spectralWeight d j) + spectralWeight d r := by
    rw [sum_range_succ' _ r]
    have htail : (∑ j ∈ Finset.range r, spectralNodeWeight d (j + 1)) =
        (∑ j ∈ Finset.range r, spectralWeight d (j + 1)) +
          (∑ j ∈ Finset.range r, spectralWeight d j) := by
      simp_rw [spectralNodeWeight_succ, sum_add_distrib]
    have hshift : (∑ j ∈ Finset.range r, spectralWeight d (j + 1)) + spectralWeight d 0 =
        (∑ j ∈ Finset.range r, spectralWeight d j) + spectralWeight d r := by
      rw [← sum_range_succ' _ r, sum_range_succ]
    rw [spectralNodeWeight_zero, ← spectralWeight_zero d]
    linarith
  have hwr : spectralWeight d r = (d / (r : ℝ)) * C := by
    obtain ⟨m, rfl⟩ : ∃ m : ℕ, r = m + 1 := ⟨r - 1, by omega⟩
    dsimp only [C]
    rw [Nat.add_sub_cancel, spectralWeight_succ_shift]
    push_cast
    rfl
  rw [hsum, sum_spectralWeight_eq d hr]
  change 2 * C + spectralWeight d r = C * ((d + 2 * (r : ℝ)) / (r : ℝ))
  rw [hwr]
  have hr_ne : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp [hr_ne]
  ring

private lemma sum_nat_mul_spectralWeight_eq (d : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    (∑ j ∈ Finset.range (n + 1), (j : ℝ) * spectralWeight d j) =
      d * ((ascPochhammer ℝ (n - 1)).eval (d + 2) / ((n - 1)! : ℝ)) := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 1 := ⟨n - 1, by omega⟩
  rw [Nat.add_sub_cancel, sum_range_succ', Nat.cast_zero, zero_mul, add_zero]
  have hterm : ∀ j : ℕ, ((j + 1 : ℕ) : ℝ) * spectralWeight d (j + 1) =
      d * ((ascPochhammer ℝ j).eval (d + 1) / (j ! : ℝ)) := by
    intro j
    rw [spectralWeight_succ_shift]
    push_cast
    have hj1 : (j : ℝ) + 1 ≠ 0 := by positivity
    field_simp [hj1]
  simp_rw [hterm, ← mul_sum, sum_pochhammer_div_factorial, show d + 1 + 1 = d + 2 by ring]

private lemma sum_mul_spectralNodeWeight_eq {d : ℝ} (hd : 2 ≤ d) {r : ℕ} (hr : 2 ≤ r) :
    (∑ j ∈ Finset.range (r + 1), (j : ℝ) * spectralNodeWeight d j) =
      ((ascPochhammer ℝ (r - 1)).eval (d + 1) / ((r - 1)! : ℝ)) *
        ((d ^ 2 + 2 * d * (r : ℝ) + 1) / (d + 1)) := by
  set C : ℝ := (ascPochhammer ℝ (r - 1)).eval (d + 1) / ((r - 1)! : ℝ)
  have hsplit : (∑ j ∈ Finset.range (r + 1), (j : ℝ) * spectralNodeWeight d j) =
      (∑ j ∈ Finset.range (r + 1), (j : ℝ) * spectralWeight d j) +
        (∑ j ∈ Finset.range r, (j : ℝ) * spectralWeight d j) +
        (∑ j ∈ Finset.range r, spectralWeight d j) := by
    rw [sum_range_succ' _ r, Nat.cast_zero, zero_mul, add_zero]
    have h1 : (∑ j ∈ Finset.range r, ((j + 1 : ℕ) : ℝ) * spectralNodeWeight d (j + 1)) =
        (∑ j ∈ Finset.range r, ((j + 1 : ℕ) : ℝ) * spectralWeight d (j + 1)) +
          (∑ j ∈ Finset.range r, (j : ℝ) * spectralWeight d j) +
          (∑ j ∈ Finset.range r, spectralWeight d j) := by
      have hfn : ∀ j : ℕ, ((j + 1 : ℕ) : ℝ) * spectralNodeWeight d (j + 1) =
          ((j + 1 : ℕ) : ℝ) * spectralWeight d (j + 1) +
            ((j : ℝ) * spectralWeight d j + spectralWeight d j) := by
        intro j; rw [spectralNodeWeight_succ]; push_cast; ring
      simp_rw [hfn, sum_add_distrib]
      ring
    have h2 : (∑ j ∈ Finset.range (r + 1), (j : ℝ) * spectralWeight d j) =
        ∑ j ∈ Finset.range r, ((j + 1 : ℕ) : ℝ) * spectralWeight d (j + 1) := by
      rw [sum_range_succ', Nat.cast_zero, zero_mul, add_zero]
    rw [h1, h2]
  rw [hsplit, sum_nat_mul_spectralWeight_eq d (by omega : 1 ≤ r)]
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, r = m + 1 := ⟨r - 1, by omega⟩
  rw [sum_nat_mul_spectralWeight_eq d (by omega : 1 ≤ m),
    sum_spectralWeight_eq d (by omega : 1 ≤ m + 1)]
  have hs1 := pochhammer_shift_two d (by linarith) m
  have hs2 := pochhammer_pred_eq d (by linarith) hr
  rw [show m + 1 - 1 = m by omega, show m + 1 - 2 = m - 1 by omega] at hs2
  change d * ((ascPochhammer ℝ m).eval (d + 2) / (m ! : ℝ)) +
      d * ((ascPochhammer ℝ (m - 1)).eval (d + 2) / ((m - 1)! : ℝ)) + C =
    C * ((d ^ 2 + 2 * d * ((m + 1 : ℕ) : ℝ) + 1) / (d + 1))
  have hC : C = (ascPochhammer ℝ m).eval (d + 1) / (m ! : ℝ) := by
    dsimp only [C]; rw [Nat.add_sub_cancel]
  rw [hs1, hs2, ← hC]
  have hd1 : d + 1 ≠ 0 := by linarith
  push_cast
  field_simp [hd1]
  ring

private lemma sum_nat_sq_mul_spectralWeight_eq {d : ℝ} (hd : 2 ≤ d) {n : ℕ} (hn : 2 ≤ n) :
    (∑ j ∈ Finset.range (n + 1), (j : ℝ) ^ 2 * spectralWeight d j) =
      d * (d + 1) * ((ascPochhammer ℝ (n - 2)).eval (d + 3) / ((n - 2)! : ℝ)) +
        d * ((ascPochhammer ℝ (n - 1)).eval (d + 2) / ((n - 1)! : ℝ)) := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 1 := ⟨n - 1, by omega⟩
  rw [Nat.add_sub_cancel, show m + 1 - 2 = m - 1 by omega]
  rw [sum_range_succ', Nat.cast_zero, sq, zero_mul, zero_mul, add_zero]
  have hsplit : (∑ j ∈ Finset.range (m + 1), ((j + 1 : ℕ) : ℝ) ^ 2 * spectralWeight d (j + 1)) =
      (∑ j ∈ Finset.range (m + 1), (j : ℝ) * (((j + 1 : ℕ) : ℝ) * spectralWeight d (j + 1))) +
        (∑ j ∈ Finset.range (m + 1), ((j + 1 : ℕ) : ℝ) * spectralWeight d (j + 1)) := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun j _ ↦ ?_
    push_cast
    ring
  have hfirst : (∑ j ∈ Finset.range (m + 1),
      (j : ℝ) * (((j + 1 : ℕ) : ℝ) * spectralWeight d (j + 1))) =
      d * (d + 1) * ((ascPochhammer ℝ (m - 1)).eval (d + 3) / ((m - 1)! : ℝ)) := by
    have hterm : ∀ j : ℕ, (j : ℝ) * (((j + 1 : ℕ) : ℝ) * spectralWeight d (j + 1)) =
        d * ((j : ℝ) * spectralWeight (d + 1) j) := by
      intro j
      rw [spectralWeight_succ_shift, spectralWeight]
      push_cast
      have hj1 : (j : ℝ) + 1 ≠ 0 := by positivity
      field_simp [hj1]
    simp_rw [hterm, ← mul_sum]
    rw [sum_nat_mul_spectralWeight_eq (d + 1) (by omega : 1 ≤ m), show d + 1 + 2 = d + 3 by ring]
    ring
  have hsecond : (∑ j ∈ Finset.range (m + 1), ((j + 1 : ℕ) : ℝ) * spectralWeight d (j + 1)) =
      d * ((ascPochhammer ℝ m).eval (d + 2) / (m ! : ℝ)) := by
    have hsub := sum_nat_mul_spectralWeight_eq d (by omega : 1 ≤ m + 1)
    rw [sum_range_succ', Nat.cast_zero, zero_mul, add_zero, Nat.add_sub_cancel] at hsub
    exact hsub
  rw [hsplit, hfirst, hsecond]

private lemma sum_sq_mul_spectralNodeWeight_eq {d : ℝ} (hd : 2 ≤ d) {r : ℕ} (hr : 2 ≤ r) :
    (∑ j ∈ Finset.range (r + 1), (j : ℝ) ^ 2 * spectralNodeWeight d j) =
      ((ascPochhammer ℝ (r - 1)).eval (d + 1) / ((r - 1)! : ℝ)) *
        (d * ((r : ℝ) - 1) * (d + 2 * (r : ℝ) - 2) / (d + 2) +
          d * (d + 4 * (r : ℝ) - 3) / (d + 1) + 1) := by
  set C : ℝ := (ascPochhammer ℝ (r - 1)).eval (d + 1) / ((r - 1)! : ℝ)
  have hd1 : d + 1 ≠ 0 := by linarith
  have hd2 : d + 2 ≠ 0 := by linarith
  rcases eq_or_lt_of_le hr with rfl | hr3
  · have hC : C = d + 1 := by dsimp only [C]; norm_num
    rw [sum_range_succ, sum_range_succ, sum_range_one]
    have hb0 : spectralNodeWeight d 0 = 1 := rfl
    have hb1 : spectralNodeWeight d 1 = d + 1 := by
      rw [spectralNodeWeight_succ, spectralWeight_zero, spectralWeight_succ, spectralWeight_zero]
      norm_num
    have hb2 : spectralNodeWeight d 2 = d * (d + 1) / 2 + d := by
      rw [spectralNodeWeight_succ, spectralWeight_succ, spectralWeight_succ, spectralWeight_zero]
      norm_num; ring
    rw [hb0, hb1, hb2, hC]
    push_cast
    field_simp [hd1, hd2]
    ring
  · have hsplit : (∑ j ∈ Finset.range (r + 1), (j : ℝ) ^ 2 * spectralNodeWeight d j) =
        (∑ j ∈ Finset.range (r + 1), (j : ℝ) ^ 2 * spectralWeight d j) +
          (∑ j ∈ Finset.range r, (j : ℝ) ^ 2 * spectralWeight d j) +
          2 * (∑ j ∈ Finset.range r, (j : ℝ) * spectralWeight d j) +
          (∑ j ∈ Finset.range r, spectralWeight d j) := by
      rw [sum_range_succ' _ r, Nat.cast_zero, sq, zero_mul, zero_mul, add_zero]
      have hfn : ∀ j : ℕ, ((j + 1 : ℕ) : ℝ) ^ 2 * spectralNodeWeight d (j + 1) =
          ((j + 1 : ℕ) : ℝ) ^ 2 * spectralWeight d (j + 1) +
            ((j : ℝ) ^ 2 * spectralWeight d j + 2 * ((j : ℝ) * spectralWeight d j) +
              spectralWeight d j) := by
        intro j; rw [spectralNodeWeight_succ]; push_cast; ring
      have h2 : (∑ j ∈ Finset.range (r + 1), (j : ℝ) ^ 2 * spectralWeight d j) =
          ∑ j ∈ Finset.range r, ((j + 1 : ℕ) : ℝ) ^ 2 * spectralWeight d (j + 1) := by
        rw [sum_range_succ', Nat.cast_zero, sq, zero_mul, zero_mul, add_zero]
      simp_rw [hfn, sum_add_distrib, ← mul_sum, h2]
      ring
    obtain ⟨m, rfl⟩ : ∃ m : ℕ, r = m + 1 := ⟨r - 1, by omega⟩
    have hm2 : 2 ≤ m := by omega
    rw [hsplit, sum_nat_sq_mul_spectralWeight_eq hd (by omega : 2 ≤ m + 1),
      sum_nat_sq_mul_spectralWeight_eq hd hm2,
      sum_nat_mul_spectralWeight_eq d (by omega : 1 ≤ m),
      sum_spectralWeight_eq d (by omega : 1 ≤ m + 1),
      show m + 1 - 2 = m - 1 by omega, show m + 1 - 1 = m by omega]
    have hC : C = (ascPochhammer ℝ m).eval (d + 1) / (m ! : ℝ) := by
      dsimp only [C]; rw [Nat.add_sub_cancel]
    have ha1 := pochhammer_pred_two_eq hd1 hd2 (show 3 ≤ m + 2 by omega)
    rw [show m + 2 - 3 = m - 1 by omega, show m + 2 - 1 = m + 1 by omega] at ha1
    have ha1' : (ascPochhammer ℝ (m - 1)).eval (d + 3) / ((m - 1)! : ℝ) =
        ((m : ℝ) + 1) * (m : ℝ) / ((d + 1) * (d + 2)) *
          ((ascPochhammer ℝ (m + 1)).eval (d + 1) / ((m + 1)! : ℝ)) := by
      rw [ha1]
      push_cast
      ring
    have hCm1 : (ascPochhammer ℝ (m + 1)).eval (d + 1) / ((m + 1)! : ℝ) =
        (d + 1 + (m : ℝ)) / ((m : ℝ) + 1) * C := by
      rw [hC, ascPochhammer_succ_eval, Nat.factorial_succ]
      push_cast
      have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
      have hmf : (m ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
      field_simp [hm1, hmf]
    have ha2 := pochhammer_pred_two_eq hd1 hd2 hr3
    rw [show m + 1 - 3 = m - 2 by omega, show m + 1 - 1 = m by omega] at ha2
    have hb1 := pochhammer_shift_two d (by linarith) m
    have hb2 := pochhammer_pred_eq d (by linarith) hr
    rw [show m + 1 - 1 = m by omega, show m + 1 - 2 = m - 1 by omega] at hb2
    rw [ha1', hCm1, ha2, hb1, hb2, ← hC]
    push_cast
    field_simp [hd1, hd2]
    ring

private lemma one_sub_largest_zero_le_rational {α : ℝ} (hα : 0 ≤ α) {k : ℕ} (hk : 3 ≤ k) :
    1 - jacobiLargestZero (α + 1) α (k - 1) ≤
      ((2 * α + 3) ^ 2 * (2 * α + 4) * (2 * α + 2 + 2 * ((k - 1 : ℕ) : ℝ))) /
        ((2 * α + 2 + ((k - 1 : ℕ) : ℝ)) *
          ((2 * α + 2) ^ 3 + 4 * (2 * α + 2) ^ 2 * ((k - 1 : ℕ) : ℝ) +
            4 * (2 * α + 2) * ((k - 1 : ℕ) : ℝ) ^ 2 + (2 * α + 2) + 2)) := by
  set r : ℕ := k - 1
  have hr2 : 2 ≤ r := by omega
  have hr1 : 1 ≤ r := by omega
  set d : ℝ := 2 * α + 2
  have hd : 2 ≤ d := by dsimp [d]; linarith
  have hd0 : 0 < d := by linarith
  let f : Fin (r + 1) → ℝ := fun j ↦ (j.val : ℝ)
  have hray := spectral_rayleigh_quotient hα hr1 f
  set M0 : ℝ := ∑ j : Fin (r + 1), spectralNodeWeight d j.val
  set M1 : ℝ := ∑ j : Fin (r + 1), spectralNodeWeight d j.val * f j
  set M2 : ℝ := ∑ j : Fin (r + 1), spectralNodeWeight d j.val * (f j) ^ 2
  set C : ℝ := (ascPochhammer ℝ (r - 1)).eval (d + 1) / ((r - 1)! : ℝ)
  have hC_pos : 0 < C := by
    dsimp only [C]
    refine div_pos ?_ (Nat.cast_pos.mpr (r - 1).factorial_pos)
    clear hray M0 M1 M2 f
    induction (r - 1) with
    | zero => simp
    | succ m ih =>
      rw [ascPochhammer_succ_eval]
      exact mul_pos ih (by linarith [Nat.cast_nonneg (α := ℝ) m])
  have hM0_pos : 0 < M0 :=
    Finset.sum_pos (fun j _ ↦ spectralNodeWeight_pos hd0 j.val)
      ⟨⟨0, Nat.zero_lt_succ r⟩, Finset.mem_univ _⟩
  have hnum : (∑ m : Fin r, spectralWeight d m.val * (f m.succ - f m.castSucc) ^ 2) = C := by
    have hterm : ∀ m : Fin r,
        spectralWeight d m.val * (f m.succ - f m.castSucc) ^ 2 = spectralWeight d m.val := by
      intro m
      dsimp only [f]
      simp only [Fin.val_succ, Fin.val_castSucc]
      push_cast
      ring
    rw [sum_congr rfl fun m _ ↦ hterm m,
      Fin.sum_univ_eq_sum_range (fun m ↦ spectralWeight d m) r, sum_spectralWeight_eq d hr1]
  have hM0_eq : M0 = C * ((d + 2 * (r : ℝ)) / (r : ℝ)) := by
    have hfn : M0 = ∑ j ∈ Finset.range (r + 1), spectralNodeWeight d j :=
      Fin.sum_univ_eq_sum_range (fun j ↦ spectralNodeWeight d j) (r + 1)
    rw [hfn, sum_spectralNodeWeight_eq d hr1]
  have hM1_eq : M1 = C * ((d ^ 2 + 2 * d * (r : ℝ) + 1) / (d + 1)) := by
    have hfn : M1 = ∑ j ∈ Finset.range (r + 1), (j : ℝ) * spectralNodeWeight d j := by
      dsimp only [M1, f]
      simp_rw [mul_comm (spectralNodeWeight d _)]
      exact Fin.sum_univ_eq_sum_range (fun j ↦ (j : ℝ) * spectralNodeWeight d j) (r + 1)
    rw [hfn, sum_mul_spectralNodeWeight_eq hd hr2]
  have hM2_eq : M2 = C * (d * ((r : ℝ) - 1) * (d + 2 * (r : ℝ) - 2) / (d + 2) +
      d * (d + 4 * (r : ℝ) - 3) / (d + 1) + 1) := by
    have hfn : M2 = ∑ j ∈ Finset.range (r + 1), (j : ℝ) ^ 2 * spectralNodeWeight d j := by
      dsimp only [M2, f]
      simp_rw [mul_comm (spectralNodeWeight d _)]
      exact Fin.sum_univ_eq_sum_range (fun j ↦ (j : ℝ) ^ 2 * spectralNodeWeight d j) (r + 1)
    rw [hfn, sum_sq_mul_spectralNodeWeight_eq hd hr2]
  have hvar_eq : (∑ j : Fin (r + 1), spectralNodeWeight d j.val * (f j - M1 / M0) ^ 2) =
      (M0 * M2 - M1 ^ 2) / M0 := by
    have hexp : ∀ j : Fin (r + 1), spectralNodeWeight d j.val * (f j - M1 / M0) ^ 2 =
        spectralNodeWeight d j.val * (f j) ^ 2 -
          2 * (M1 / M0) * (spectralNodeWeight d j.val * f j) +
          (M1 / M0) ^ 2 * spectralNodeWeight d j.val := fun j ↦ by ring
    simp_rw [hexp, sum_add_distrib, sum_sub_distrib, ← mul_sum]
    change M2 - 2 * (M1 / M0) * M1 + (M1 / M0) ^ 2 * M0 = (M0 * M2 - M1 ^ 2) / M0
    field_simp [hM0_pos.ne']
    ring
  have hr_ne : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hd1 : d + 1 ≠ 0 := by linarith
  have hd2 : d + 2 ≠ 0 := by linarith
  have hden1 : d + (r : ℝ) ≠ 0 := by linarith [Nat.cast_nonneg (α := ℝ) r]
  have hden2 : d ^ 3 + 4 * d ^ 2 * (r : ℝ) + 4 * d * (r : ℝ) ^ 2 + d + 2 ≠ 0 := by
    have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
    nlinarith
  have hdet_eq : M0 * M2 - M1 ^ 2 =
      C ^ 2 * ((d + (r : ℝ)) * (d ^ 3 + 4 * d ^ 2 * (r : ℝ) + 4 * d * (r : ℝ) ^ 2 + d + 2) /
        ((r : ℝ) * (d + 1) ^ 2 * (d + 2))) := by
    rw [hM0_eq, hM1_eq, hM2_eq]
    field_simp [hr_ne, hd1, hd2]
    ring
  have hdet_pos : 0 < M0 * M2 - M1 ^ 2 := by
    rw [hdet_eq]
    refine mul_pos (sq_pos_of_pos hC_pos) (div_pos (mul_pos ?_ ?_) ?_)
    · linarith [Nat.cast_nonneg (α := ℝ) r]
    · have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
      nlinarith
    · have hr0 : (0 : ℝ) < r := Nat.cast_pos.mpr (by omega)
      positivity
  have hvar_pos : 0 < (M0 * M2 - M1 ^ 2) / M0 := div_pos hdet_pos hM0_pos
  have hquot_eq : C / ((M0 * M2 - M1 ^ 2) / M0) =
      ((d + 1) ^ 2 * (d + 2) * (d + 2 * (r : ℝ))) /
        ((d + (r : ℝ)) * (d ^ 3 + 4 * d ^ 2 * (r : ℝ) + 4 * d * (r : ℝ) ^ 2 + d + 2)) := by
    rw [hdet_eq, hM0_eq]
    field_simp [hC_pos.ne', hr_ne, hd1, hd2, hden1, hden2]
  rw [hnum, hvar_eq] at hray
  have hle : 1 - jacobiLargestZero (α + 1) α r ≤ C / ((M0 * M2 - M1 ^ 2) / M0) :=
    (le_div_iff₀ hvar_pos).mpr hray
  rw [hquot_eq] at hle
  simpa [d, show 2 * α + 2 + 1 = 2 * α + 3 by ring, show 2 * α + 2 + 2 = 2 * α + 4 by ring]
    using hle

/-- Rational and quadratic spectral bound on `1 - jacobiLargestZero (α + 1) α (k - 1)` for
`0 ≤ α` and `3 ≤ k`:
`1 - jacobiLargestZero (α + 1) α (k - 1) ≤ 12 * (2 * (α + 1 / 2) / ((k : ℝ) + 1)) ^ 2`. -/
theorem one_sub_largest_zero_le {α : ℝ} (hα : 0 ≤ α) {k : ℕ} (hk : 3 ≤ k) :
    1 - Polynomial.jacobiLargestZero (α + 1) α (k - 1) ≤
      12 * (2 * (α + 1 / 2) / ((k : ℝ) + 1)) ^ 2 := by
  have hrat := one_sub_largest_zero_le_rational hα hk
  set r : ℝ := ((k - 1 : ℕ) : ℝ)
  have hr2 : 2 ≤ r := by
    dsimp only [r]
    exact_mod_cast (by omega : 2 ≤ k - 1)
  have hrk : r + 2 = (k : ℝ) + 1 := by
    dsimp only [r]
    rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
    ring
  set d : ℝ := 2 * α + 2
  have hd2 : 2 ≤ d := by dsimp [d]; linarith
  have hd1 : d - 1 = 2 * (α + 1 / 2) := by dsimp [d]; ring
  have hden1 : 0 < d + r := by linarith
  have hden2 : 0 < d + 2 * r := by linarith
  have hpoly_ge : d * (d + 2 * r) ^ 2 ≤
      d ^ 3 + 4 * d ^ 2 * r + 4 * d * r ^ 2 + d + 2 := by
    have heq : d ^ 3 + 4 * d ^ 2 * r + 4 * d * r ^ 2 + d + 2 =
        d * (d + 2 * r) ^ 2 + (d + 2) := by ring
    linarith
  have hstep1 : ((d + 1) ^ 2 * (d + 2) * (d + 2 * r)) /
      ((d + r) * (d ^ 3 + 4 * d ^ 2 * r + 4 * d * r ^ 2 + d + 2)) ≤
      ((d + 1) ^ 2 * (d + 2)) / (d * (d + r) * (d + 2 * r)) := by
    have hden_pos1 : 0 < (d + r) * (d ^ 3 + 4 * d ^ 2 * r + 4 * d * r ^ 2 + d + 2) :=
      mul_pos hden1 (by nlinarith)
    have hden_pos2 : 0 < d * (d + r) * (d + 2 * r) := by positivity
    rw [div_le_div_iff₀ hden_pos1 hden_pos2]
    have hmul : ((d + 1) ^ 2 * (d + 2) * (d + 2 * r)) * (d * (d + r) * (d + 2 * r)) =
        ((d + 1) ^ 2 * (d + 2)) * ((d + r) * (d * (d + 2 * r) ^ 2)) := by ring
    rw [hmul]
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpoly_ge hden1.le) (by positivity)
  have hf1 : (d + 1) ^ 2 ≤ 9 * (d - 1) ^ 2 := by
    have hdiff : 9 * (d - 1) ^ 2 - (d + 1) ^ 2 = 4 * (d - 2) * (2 * d - 1) := by ring
    have hp : 0 ≤ 4 * (d - 2) * (2 * d - 1) := by nlinarith
    linarith
  have hf2 : d + 2 ≤ 2 * d := by linarith
  have hf3 : 3 * (r + 2) ^ 2 ≤ 2 * ((d + r) * (d + 2 * r)) := by
    have h1 : (r + 2) * (2 * r + 2) ≤ (d + r) * (d + 2 * r) := by nlinarith
    have h2 : 3 * (r + 2) ^ 2 ≤ 2 * ((r + 2) * (2 * r + 2)) := by
      have hdiff : 2 * ((r + 2) * (2 * r + 2)) - 3 * (r + 2) ^ 2 = (r + 2) * (r - 2) := by ring
      have hp : 0 ≤ (r + 2) * (r - 2) := by nlinarith
      linarith
    linarith
  have hstep2 : ((d + 1) ^ 2 * (d + 2)) / (d * (d + r) * (d + 2 * r)) ≤
      12 * ((d - 1) / (r + 2)) ^ 2 := by
    have hden_pos2 : 0 < d * (d + r) * (d + 2 * r) := by positivity
    have hr2_pos : 0 < (r + 2) ^ 2 := by positivity
    rw [div_pow, mul_div_assoc', div_le_div_iff₀ hden_pos2 hr2_pos]
    calc (d + 1) ^ 2 * (d + 2) * (r + 2) ^ 2
        ≤ (9 * (d - 1) ^ 2) * (2 * d) * (r + 2) ^ 2 := by
          refine mul_le_mul_of_nonneg_right
            (mul_le_mul hf1 hf2 (by positivity) (by positivity)) hr2_pos.le
      _ = 6 * d * (d - 1) ^ 2 * (3 * (r + 2) ^ 2) := by ring
      _ ≤ 6 * d * (d - 1) ^ 2 * (2 * ((d + r) * (d + 2 * r))) := by
          refine mul_le_mul_of_nonneg_left hf3 (by positivity)
      _ = 12 * (d - 1) ^ 2 * (d * (d + r) * (d + 2 * r)) := by ring
  have hrat' : 1 - jacobiLargestZero (α + 1) α (k - 1) ≤
      ((d + 1) ^ 2 * (d + 2) * (d + 2 * r)) /
        ((d + r) * (d ^ 3 + 4 * d ^ 2 * r + 4 * d * r ^ 2 + d + 2)) := by
    simpa [d, r, show 2 * α + 2 + 1 = 2 * α + 3 by ring,
      show 2 * α + 2 + 2 = 2 * α + 4 by ring] using hrat
  rw [← hd1, ← hrk]
  exact hrat'.trans (hstep1.trans hstep2)

end MomentsAndRationalBound

section AngleBound

private lemma sin_pi_mul_ge_of_le_quarter {τ : ℝ} (h0 : 0 ≤ τ) (h1 : τ ≤ 1 / 4) :
    2 * Real.sqrt 2 * τ ≤ Real.sin (Real.pi * τ) := by
  have hconc := strictConcaveOn_sin_Icc.concaveOn.2
    (x := 0) (y := Real.pi / 4)
    ⟨le_rfl, Real.pi_pos.le⟩
    ⟨by positivity, by linarith [Real.pi_pos]⟩
    (show 0 ≤ 1 - 4 * τ by linarith)
    (show 0 ≤ 4 * τ by linarith)
    (show (1 - 4 * τ) + 4 * τ = 1 by ring)
  simp only [smul_eq_mul, mul_zero, Real.sin_zero, zero_add, Real.sin_pi_div_four] at hconc
  have harg : 4 * τ * (Real.pi / 4) = Real.pi * τ := by ring
  have hval : 4 * τ * (Real.sqrt 2 / 2) = 2 * Real.sqrt 2 * τ := by ring
  rwa [harg, hval] at hconc

/-- For `0 ≤ α` and `3 ≤ k`,
`Real.arccos (Polynomial.jacobiLargestZero (α + 1) α (k - 1)) ≤ 4 * π * (α + 1 / 2) / (k + 1)`.
-/
theorem largest_zero_angle_le {α : ℝ} (hα : 0 ≤ α) {k : ℕ} (hk : 3 ≤ k) :
    Real.arccos (Polynomial.jacobiLargestZero (α + 1) α (k - 1)) ≤
      4 * Real.pi * (α + 1 / 2) / ((k : ℝ) + 1) := by
  set τ : ℝ := 2 * (α + 1 / 2) / ((k : ℝ) + 1)
  have hτ_pos : 0 < τ := by positivity
  have hgoal_eq : 4 * Real.pi * (α + 1 / 2) / ((k : ℝ) + 1) = 2 * Real.pi * τ := by
    dsimp only [τ]; ring
  rw [hgoal_eq]
  rcases le_total (1 / 4 : ℝ) τ with hge | hle
  · have hpi2 : Real.arccos (jacobiLargestZero (α + 1) α (k - 1)) < Real.pi / 2 :=
      (largest_zero_angle_mem_Ioo hα hk).2
    have hle_pi : Real.pi / 2 ≤ 2 * Real.pi * τ := by
      calc Real.pi / 2 = 2 * Real.pi * (1 / 4) := by ring
        _ ≤ 2 * Real.pi * τ := mul_le_mul_of_nonneg_left hge (by positivity)
    exact hpi2.le.trans hle_pi
  · have hsin := sin_pi_mul_ge_of_le_quarter hτ_pos.le hle
    have hsq : 8 * τ ^ 2 ≤ (Real.sin (Real.pi * τ)) ^ 2 := by
      have hsq' : (2 * Real.sqrt 2 * τ) ^ 2 ≤ (Real.sin (Real.pi * τ)) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hsin 2
      have hid : (2 * Real.sqrt 2 * τ) ^ 2 = 8 * τ ^ 2 := by
        calc (2 * Real.sqrt 2 * τ) ^ 2 = 4 * (Real.sqrt 2) ^ 2 * τ ^ 2 := by ring
          _ = 4 * 2 * τ ^ 2 := by rw [Real.sq_sqrt (by norm_num)]
          _ = 8 * τ ^ 2 := by ring
      rwa [hid] at hsq'
    have hcos_eq : 1 - Real.cos (2 * Real.pi * τ) = 2 * (Real.sin (Real.pi * τ)) ^ 2 := by
      have h := Real.cos_two_mul (Real.pi * τ)
      have htrig := Real.sin_sq_add_cos_sq (Real.pi * τ)
      rw [show 2 * (Real.pi * τ) = 2 * Real.pi * τ by ring] at h
      linarith
    have hrat : 1 - jacobiLargestZero (α + 1) α (k - 1) ≤ 12 * τ ^ 2 :=
      one_sub_largest_zero_le hα hk
    have hcos_le : Real.cos (2 * Real.pi * τ) ≤ jacobiLargestZero (α + 1) α (k - 1) := by
      linarith [sq_nonneg τ]
    have harc := Real.arccos_le_arccos hcos_le
    have harg_le : 2 * Real.pi * τ ≤ Real.pi := by
      calc 2 * Real.pi * τ ≤ 2 * Real.pi * (1 / 4) :=
            mul_le_mul_of_nonneg_left hle (by positivity)
        _ = Real.pi / 2 := by ring
        _ ≤ Real.pi := by linarith [Real.pi_pos]
    rwa [Real.arccos_cos (by positivity) harg_le] at harc

end AngleBound

end Papers.arxiv_2609_15473
