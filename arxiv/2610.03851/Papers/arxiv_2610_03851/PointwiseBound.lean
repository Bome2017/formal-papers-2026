module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Simone Costa, "An Improved Upper Bound for
   Recovering Pairs", arXiv:2610.03851, https://arxiv.org/abs/2610.03851. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_03851.Potentials

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Certified Pointwise Bound for Costa's Convex Combination Potential

This module establishes the pointwise inequality `gCombined x y ≤ Real.logb 2 muConst` on
`marginalDomain muConst` via certified pure-integer `artanh` logarithm bounds, a bidegree-`(2, 2)`
9-point Bernstein negativity criterion, and a finite pure-integer dyadic subdivision verifier over
the 66 upper-triangular cells of the initial parameter partition.

## Main declarations

* `Papers.arxiv_2610_03851.artanhPoly`, `Papers.arxiv_2610_03851.abs_log_div_sub_artanhPoly_le`:
  truncated odd Taylor series for `log ((1 + u) / (1 - u))` and rigorous remainder bound on
  `(-1, 1)`.
* `Papers.arxiv_2610_03851.ln2Scale`, `Papers.arxiv_2610_03851.ln2LowerInt`,
  `Papers.arxiv_2610_03851.ln2UpperInt`, `Papers.arxiv_2610_03851.ln2LowerInt_le_log_two`,
  `Papers.arxiv_2610_03851.log_two_le_ln2UpperInt`: certified integer bounds on `Real.log 2`
  at scale `10 ^ 12`.
* `Papers.arxiv_2610_03851.logScale`, `Papers.arxiv_2610_03851.certLog2Lower`,
  `Papers.arxiv_2610_03851.certLog2Upper`, `Papers.arxiv_2610_03851.certLog2Lower_le`,
  `Papers.arxiv_2610_03851.le_certLog2Upper`: general computable integer lower and upper bounds
  for `Real.logb 2 (p / q)` at scale `10 ^ 9`.
* `Papers.arxiv_2610_03851.bidegree22_nonpos_of_bernstein`: 9-point Bernstein negativity
  criterion for real polynomials of bidegree at most `(2, 2)` on a closed rectangle.
* `Papers.arxiv_2610_03851.gCombined_le_logb_muConst`: pointwise bound on
  `marginalDomain muConst`.

## Source correspondence

In `recovering_pairs_arxiv_v23.tex`:
* Section 4 (, `\eqref{eq:certified}`): `gCombined_le_logb_muConst`.
* Appendix A (, `\eqref{eq:tangent-appendix}`, `\eqref{eq:exclude-appendix}`):
  `certLog2Lower`, `certLog2Upper`, `bidegree22_nonpos_of_bernstein`, and the finite subdivision
  verifier discharging `gCombined_le_logb_muConst`.

## Formalization Notes

None.
-/

public section

open scoped BigOperators
open InformationTheory Set

namespace Papers.arxiv_2610_03851

/-! ### 1. Certified Pure-Integer `artanh` Bounds for `Real.log` and `Real.logb 2` -/

section ArtanhBounds

/-- Truncated odd series `2 * ∑ k < m, u ^ (2 * k + 1) / (2 * k + 1)` for `log((1+u)/(1-u))`. -/
noncomputable def artanhPoly (m : ℕ) (u : ℝ) : ℝ :=
  2 * ∑ k ∈ Finset.range m, u ^ (2 * k + 1) / ((2 * k + 1 : ℕ) : ℝ)

/-- Definitional unfolding of `artanhPoly`. -/
theorem artanhPoly_def (m : ℕ) (u : ℝ) :
    artanhPoly m u = 2 * ∑ k ∈ Finset.range m, u ^ (2 * k + 1) / ((2 * k + 1 : ℕ) : ℝ) := by rfl

private lemma hasDerivAt_artanhPoly (m : ℕ) (t : ℝ) :
    HasDerivAt (artanhPoly m) (2 * ∑ k ∈ Finset.range m, t ^ (2 * k)) t := by
  have hsum : ∀ n : ℕ, HasDerivAt
      (fun x : ℝ ↦ ∑ k ∈ Finset.range n, x ^ (2 * k + 1) / ((2 * k + 1 : ℕ) : ℝ))
      (∑ k ∈ Finset.range n, t ^ (2 * k)) t := by
    intro n; induction n with
    | zero => simpa using hasDerivAt_const t (0 : ℝ)
    | succ n ih =>
      simp only [Finset.sum_range_succ]
      refine ih.add ?_
      have hne : ((2 * n + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
      refine ((hasDerivAt_pow (2 * n + 1) t).div_const ((2 * n + 1 : ℕ) : ℝ)).congr_deriv ?_
      simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] at hne ⊢
      field_simp [hne]; rw [Nat.add_sub_cancel]
  exact (hsum m).const_mul 2

private lemma hasDerivAt_log_one_add_div_one_sub {t : ℝ} (ht : |t| < 1) :
    HasDerivAt (fun x : ℝ ↦ Real.log ((1 + x) / (1 - x))) (2 / (1 - t ^ 2)) t := by
  have h1 : 0 < 1 + t := by linarith [(abs_lt.mp ht).1]
  have h2 : 0 < 1 - t := by linarith [(abs_lt.mp ht).2]
  have h3 : 1 - t ^ 2 ≠ 0 := by nlinarith
  have hd1 := ((hasDerivAt_const t 1).add (hasDerivAt_id t)).log h1.ne'
  have hd2 := ((hasDerivAt_const t 1).sub (hasDerivAt_id t)).log h2.ne'
  have heq : ∀ᶠ x in nhds t,
      Real.log ((1 + x) / (1 - x)) = Real.log (1 + x) - Real.log (1 - x) := by
    filter_upwards [eventually_gt_nhds (by linarith : -1 < t),
      eventually_lt_nhds (by linarith : t < 1)] with x hx1 hx2
    rw [Real.log_div (by linarith) (by linarith)]
  refine ((hd1.sub hd2).congr_of_eventuallyEq heq).congr_deriv ?_
  simp only [Pi.add_apply, Pi.sub_apply, id_eq] at *
  field_simp [h1.ne', h2.ne', h3]; ring

private lemma deriv_artanh_gap_eq (m : ℕ) {t : ℝ} (ht : 1 - t ^ 2 ≠ 0) :
    2 / (1 - t ^ 2) - 2 * ∑ k ∈ Finset.range m, t ^ (2 * k) =
      2 * t ^ (2 * m) / (1 - t ^ 2) := by
  have hgeom : (∑ k ∈ Finset.range m, (t ^ 2) ^ k) * (1 - t ^ 2) = 1 - (t ^ 2) ^ m := by
    rw [← neg_sub (t ^ 2) 1, mul_neg, geom_sum_mul, neg_sub]
  simp_rw [show ∀ k : ℕ, t ^ (2 * k) = (t ^ 2) ^ k from fun k ↦ by rw [pow_mul]]
  field_simp [ht]; linarith [hgeom, show (t ^ 2) ^ m = t ^ (2 * m) from by rw [← pow_mul]]

private lemma artanh_gap_bounds_of_nonneg (m : ℕ) {r u : ℝ} (hr1 : r < 1)
    (hu0 : 0 ≤ u) (hur : u ≤ r) :
    0 ≤ Real.log ((1 + u) / (1 - u)) - artanhPoly m u ∧
      Real.log ((1 + u) / (1 - u)) - artanhPoly m u ≤
        2 * u ^ (2 * m + 1) / (((2 * m + 1 : ℕ) : ℝ) * (1 - r ^ 2)) := by
  have hr0 : 0 ≤ r := hu0.trans hur
  have hr2 : 0 < 1 - r ^ 2 := by nlinarith
  let D : Set ℝ := Set.Icc (-r) r
  let g : ℝ → ℝ := fun t ↦ Real.log ((1 + t) / (1 - t)) - artanhPoly m t
  let h : ℝ → ℝ := fun t ↦
    2 * t ^ (2 * m + 1) / (((2 * m + 1 : ℕ) : ℝ) * (1 - r ^ 2)) - g t
  have hD_sub : ∀ t ∈ D, |t| < 1 := fun t ht ↦ lt_of_le_of_lt (abs_le.mpr ht) hr1
  have hcont_g : ContinuousOn g D := fun t ht ↦
    (hasDerivAt_log_one_add_div_one_sub (hD_sub t ht)).continuousAt.continuousWithinAt.sub
      (hasDerivAt_artanhPoly m t).continuousAt.continuousWithinAt
  have hcont_h : ContinuousOn h D :=
    ContinuousOn.sub (((continuous_id.pow (2 * m + 1)).const_mul 2).div_const _).continuousOn
      hcont_g
  have hmono_g : MonotoneOn g D := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun t ↦ 2 * t ^ (2 * m) / (1 - t ^ 2))
      (convex_Icc (-r) r) hcont_g ?_ ?_
    · intro t ht; have hsub := hD_sub t (interior_subset ht)
      have hd := (hasDerivAt_log_one_add_div_one_sub hsub).sub (hasDerivAt_artanhPoly m t)
      rw [deriv_artanh_gap_eq m (by nlinarith [abs_lt.mp hsub])] at hd; exact hd.hasDerivWithinAt
    · intro t ht
      have ht2 : 0 < 1 - t ^ 2 := by nlinarith [abs_lt.mp (hD_sub t (interior_subset ht))]
      have htm : 0 ≤ t ^ (2 * m) := by rw [pow_mul]; positivity
      positivity
  have hmono_h : MonotoneOn h D := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg
      (f' := fun t ↦ 2 * t ^ (2 * m) / (1 - r ^ 2) - 2 * t ^ (2 * m) / (1 - t ^ 2))
      (convex_Icc (-r) r) hcont_h ?_ ?_
    · intro t ht; have hsub := hD_sub t (interior_subset ht)
      have hd_pow : HasDerivAt
          (fun x : ℝ ↦ 2 * x ^ (2 * m + 1) / (((2 * m + 1 : ℕ) : ℝ) * (1 - r ^ 2)))
          (2 * t ^ (2 * m) / (1 - r ^ 2)) t := by
        convert ((hasDerivAt_pow (2 * m + 1) t).const_mul 2).div_const
          (((2 * m + 1 : ℕ) : ℝ) * (1 - r ^ 2)) using 1
        have hne1 : ((2 * m + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
        simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] at hne1 ⊢
        field_simp [hne1, hr2.ne']; rw [Nat.add_sub_cancel]
      have hd_g := (hasDerivAt_log_one_add_div_one_sub hsub).sub (hasDerivAt_artanhPoly m t)
      rw [deriv_artanh_gap_eq m (by nlinarith [abs_lt.mp hsub])] at hd_g
      exact (hd_pow.sub hd_g).hasDerivWithinAt
    · intro t ht; have hmem := interior_subset ht
      have ht_le_r : t ^ 2 ≤ r ^ 2 := by nlinarith [hmem.1, hmem.2]
      have htm : 0 ≤ t ^ (2 * m) := by rw [pow_mul]; positivity
      have hinv : (1 - t ^ 2)⁻¹ ≤ (1 - r ^ 2)⁻¹ := (inv_le_inv₀ (by linarith) hr2).mpr (by linarith)
      simpa [div_eq_mul_inv, sub_nonneg] using
        mul_le_mul_of_nonneg_left hinv (by positivity : 0 ≤ 2 * t ^ (2 * m))
  have h0D : (0 : ℝ) ∈ D := ⟨neg_nonpos.mpr hr0, hr0⟩
  have huD : u ∈ D := ⟨by linarith, hur⟩
  have hg0 : g 0 = 0 := by simp [g, artanhPoly]
  have hh0 : h 0 = 0 := by simp [h, g, artanhPoly]
  have hg_le : 0 ≤ g u := by simpa [hg0] using hmono_g h0D huD hu0
  have hh_le : 0 ≤ h u := by simpa [hh0] using hmono_h h0D huD hu0
  exact ⟨hg_le, sub_nonneg.mp hh_le⟩

/-- Rigorous remainder bound for `artanhPoly m` on `(-1, 1)`:
`|Real.log ((1 + u) / (1 - u)) - artanhPoly m u| ≤ 2*|u|^(2*m+1) / ((2*m+1)*(1 - u^2))`. -/
theorem abs_log_div_sub_artanhPoly_le (m : ℕ) {u : ℝ} (hu : |u| < 1) :
    |Real.log ((1 + u) / (1 - u)) - artanhPoly m u| ≤
      2 * |u| ^ (2 * m + 1) / (((2 * m + 1 : ℕ) : ℝ) * (1 - u ^ 2)) := by
  rcases le_total 0 u with hu0 | hu0
  · have hpair := artanh_gap_bounds_of_nonneg m (by rwa [abs_of_nonneg hu0] at hu) hu0 le_rfl
    rw [abs_of_nonneg hpair.1, abs_of_nonneg hu0]; exact hpair.2
  · have hpair := artanh_gap_bounds_of_nonneg m (by simpa [abs_of_nonpos hu0] using hu)
      (neg_nonneg.mpr hu0) le_rfl
    have hlog_neg : Real.log ((1 + u) / (1 - u)) = -Real.log ((1 + (-u)) / (1 - (-u))) := by
      rw [← Real.log_inv, inv_div]; ring_nf
    have hpoly_neg : artanhPoly m u = -artanhPoly m (-u) := by
      rw [artanhPoly_def, artanhPoly_def, ← mul_neg, ← Finset.sum_neg_distrib]
      congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [show (-u) ^ (2 * k + 1) = -(u ^ (2 * k + 1)) from Odd.neg_pow ⟨k, rfl⟩ u,
        neg_div, neg_neg]
    rw [hlog_neg, hpoly_neg, show -Real.log ((1 + -u) / (1 - -u)) - -artanhPoly m (-u) =
      -(Real.log ((1 + -u) / (1 - -u)) - artanhPoly m (-u)) by ring, abs_neg,
      abs_of_nonneg hpair.1, abs_of_nonpos hu0]
    simpa [neg_sq] using hpair.2

/-- Numerator of the exact rational evaluation of `artanhPoly 7 (num / den)`. -/
@[expose] def artanh7Num (num den : ℤ) : ℤ :=
  let a := num * num; let b := den * den
  2 * num * (45045 * b ^ 6 + a * (15015 * b ^ 5 + a * (9009 * b ^ 4 +
    a * (6435 * b ^ 3 + a * (5005 * b ^ 2 + a * (4095 * b + 3465 * a))))))

/-- Denominator of the exact rational evaluation of `artanhPoly 7 (num / den)`. -/
@[expose] def artanh7Den (den : ℤ) : ℤ := 45045 * den * (den * den) ^ 6

private lemma artanh7_eq (num den : ℤ) (hden : (den : ℝ) ≠ 0) :
    (artanh7Num num den : ℝ) / (artanh7Den den : ℝ) = artanhPoly 7 ((num : ℝ) / (den : ℝ)) := by
  simp only [artanh7Num, artanh7Den, artanhPoly, Finset.sum_range_succ, Finset.sum_range_zero]
  push_cast; field_simp [hden]; ring

/-- Scale factor `10 ^ 12` for certified integer bounds on `Real.log 2`. -/
@[expose] def ln2Scale : ℕ := 10 ^ 12

/-- Certified integer lower bound on `Real.log 2` scaled by `ln2Scale`. -/
@[expose] def ln2LowerInt : ℤ :=
  let ln43Num := artanh7Num 1 7; let ln43Den := artanh7Den 7; let err43Inv : ℤ := 360 * 7 ^ 13
  let ln32Num := artanh7Num 1 5; let ln32Den := artanh7Den 5; let err32Inv : ℤ := 180 * 5 ^ 13
  let num := (ln43Num * err43Inv - ln43Den) * (ln32Den * err32Inv) +
    (ln32Num * err32Inv - ln32Den) * (ln43Den * err43Inv)
  (num * (ln2Scale : ℤ)) / ((ln43Den * err43Inv) * (ln32Den * err32Inv))

/-- Certified integer upper bound on `Real.log 2` scaled by `ln2Scale`. -/
@[expose] def ln2UpperInt : ℤ :=
  let ln43Num := artanh7Num 1 7; let ln43Den := artanh7Den 7; let err43Inv : ℤ := 360 * 7 ^ 13
  let ln32Num := artanh7Num 1 5; let ln32Den := artanh7Den 5; let err32Inv : ℤ := 180 * 5 ^ 13
  let num := (ln43Num * err43Inv + ln43Den) * (ln32Den * err32Inv) +
    (ln32Num * err32Inv + ln32Den) * (ln43Den * err43Inv)
  let res := -((- (num * (ln2Scale : ℤ))) / ((ln43Den * err43Inv) * (ln32Den * err32Inv)))
  res

private lemma ln2_bounds_aux (u : ℝ) (hu : |u| < 1) (num den errInv : ℤ)
    (heval : (num : ℝ) / (den : ℝ) = artanhPoly 7 u)
    (herr : 2 * |u| ^ (2 * 7 + 1) / (((2 * 7 + 1 : ℕ) : ℝ) * (1 - u ^ 2)) = 1 / (errInv : ℝ)) :
    (num : ℝ) / (den : ℝ) - 1 / (errInv : ℝ) ≤ Real.log ((1 + u) / (1 - u)) ∧
      Real.log ((1 + u) / (1 - u)) ≤ (num : ℝ) / (den : ℝ) + 1 / (errInv : ℝ) := by
  have h := abs_log_div_sub_artanhPoly_le 7 hu
  rw [herr, ← heval] at h
  exact ⟨by linarith [(abs_le.mp h).1], by linarith [(abs_le.mp h).2]⟩

private lemma ln2_bounds :
    (ln2LowerInt : ℝ) / (ln2Scale : ℝ) ≤ Real.log 2 ∧
      Real.log 2 ≤ (ln2UpperInt : ℝ) / (ln2Scale : ℝ) := by
  set ln43Num := artanh7Num 1 7; set ln43Den := artanh7Den 7; set err43Inv : ℤ := 360 * 7 ^ 13
  set ln32Num := artanh7Num 1 5; set ln32Den := artanh7Den 5; set err32Inv : ℤ := 180 * 5 ^ 13
  set den : ℤ := (ln43Den * err43Inv) * (ln32Den * err32Inv)
  have hden : 0 < den := by decide
  have hb43 := ln2_bounds_aux (1 / 7) (by norm_num) ln43Num ln43Den err43Inv
    (by simpa using artanh7_eq 1 7 (by norm_num)) (by norm_num [err43Inv])
  have hb32 := ln2_bounds_aux (1 / 5) (by norm_num) ln32Num ln32Den err32Inv
    (by simpa using artanh7_eq 1 5 (by norm_num)) (by norm_num [err32Inv])
  have hlog2 : Real.log 2 = Real.log ((1 + (1 / 7 : ℝ)) / (1 - 1 / 7)) +
      Real.log ((1 + (1 / 5 : ℝ)) / (1 - 1 / 5)) := by
    rw [show (1 + (1 / 7 : ℝ)) / (1 - 1 / 7) = 4 / 3 by norm_num,
      show (1 + (1 / 5 : ℝ)) / (1 - 1 / 5) = 3 / 2 by norm_num,
      ← Real.log_mul (by norm_num) (by norm_num)]; norm_num
  have h1 : (ln43Den : ℝ) ≠ 0 := by norm_num [ln43Den, artanh7Den]
  have h2 : (err43Inv : ℝ) ≠ 0 := by norm_num [err43Inv]
  have h3 : (ln32Den : ℝ) ≠ 0 := by norm_num [ln32Den, artanh7Den]
  have h4 : (err32Inv : ℝ) ≠ 0 := by norm_num [err32Inv]
  constructor
  · set num := (ln43Num * err43Inv - ln43Den) * (ln32Den * err32Inv) +
      (ln32Num * err32Inv - ln32Den) * (ln43Den * err43Inv)
    have hflR : (ln2LowerInt : ℝ) * (den : ℝ) ≤ (num : ℝ) * (ln2Scale : ℝ) := by
      exact_mod_cast Int.ediv_mul_le (num * (ln2Scale : ℤ)) hden.ne'
    have hdiv : (ln2LowerInt : ℝ) / (ln2Scale : ℝ) ≤ (num : ℝ) / (den : ℝ) := by
      rw [div_le_div_iff₀ (by norm_num [ln2Scale]) (Int.cast_pos.mpr hden)]; exact hflR
    have hfrac : (num : ℝ) / (den : ℝ) = ((ln43Num : ℝ) / ln43Den - 1 / err43Inv) +
        ((ln32Num : ℝ) / ln32Den - 1 / err32Inv) := by
      push_cast [num, den]; field_simp [h1, h2, h3, h4]
    rw [hlog2]; linarith [hdiv, hfrac, hb43.1, hb32.1]
  · set num := (ln43Num * err43Inv + ln43Den) * (ln32Den * err32Inv) +
      (ln32Num * err32Inv + ln32Den) * (ln43Den * err43Inv)
    have hclR : (num : ℝ) * (ln2Scale : ℝ) ≤ (ln2UpperInt : ℝ) * (den : ℝ) := by
      have h := Int.ediv_mul_le (-(num * (ln2Scale : ℤ))) hden.ne'
      exact_mod_cast (show num * (ln2Scale : ℤ) ≤ ln2UpperInt * den by
        dsimp only [ln2UpperInt]; linarith)
    have hdiv : (num : ℝ) / (den : ℝ) ≤ (ln2UpperInt : ℝ) / (ln2Scale : ℝ) := by
      rw [div_le_div_iff₀ (Int.cast_pos.mpr hden) (by norm_num [ln2Scale])]; exact hclR
    have hfrac : (num : ℝ) / (den : ℝ) = ((ln43Num : ℝ) / ln43Den + 1 / err43Inv) +
        ((ln32Num : ℝ) / ln32Den + 1 / err32Inv) := by
      push_cast [num, den]; field_simp [h1, h2, h3, h4]
    rw [hlog2]; linarith [hdiv, hfrac, hb43.2, hb32.2]

/-- Certified lower bound `(ln2LowerInt : ℝ) / ln2Scale ≤ Real.log 2`. -/
theorem ln2LowerInt_le_log_two : (ln2LowerInt : ℝ) / (ln2Scale : ℝ) ≤ Real.log 2 := ln2_bounds.1

/-- Certified upper bound `Real.log 2 ≤ (ln2UpperInt : ℝ) / ln2Scale`. -/
theorem log_two_le_ln2UpperInt : Real.log 2 ≤ (ln2UpperInt : ℝ) / (ln2Scale : ℝ) := ln2_bounds.2

private lemma ln2LowerInt_pos : 0 < ln2LowerInt := by decide
private lemma ln2LowerInt_le_ln2UpperInt : ln2LowerInt ≤ ln2UpperInt := by decide

/-- Common output denominator `10 ^ 9` for certified `Real.logb 2` integer bounds. -/
@[expose] def logScale : ℕ := 10 ^ 9

/-- Positivity `0 < logScale`. -/
theorem logScale_pos : 0 < logScale := by norm_num [logScale]

/-- Certified pure-integer `(lower, upper)` pair for `Real.logb 2 (p / q)` scaled by `logScale`. -/
@[expose] def certLog2Pair (p q : ℕ) : ℤ × ℤ :=
  if p = 0 ∨ q = 0 then (0, 0) else
  let lp := Nat.log2 p; let lq := Nat.log2 q
  let p0 : ℤ := if lp ≥ lq then (p : ℤ) else ((p <<< (lq - lp)) : ℤ)
  let q0 : ℤ := if lp ≥ lq then ((q <<< (lp - lq)) : ℤ) else (q : ℤ)
  let k0 : ℤ := (lp : ℤ) - (lq : ℤ)
  let norm := if 3 * p0 < 2 * q0 then (2 * p0, q0, k0 - 1)
    else if 4 * q0 < 3 * p0 then (p0, 2 * q0, k0 + 1) else (p0, q0, k0)
  let pp := norm.1; let qq := norm.2.1; let k := norm.2.2
  let errInv : ℤ := 180 * 5 ^ 13
  let pNum := artanh7Num (pp - qq) (pp + qq); let pDen := artanh7Den (pp + qq)
  let lNum := pNum * errInv - pDen; let uNum := pNum * errInv + pDen; let d := pDen * errInv
  let ln2DenLo := if 0 ≤ lNum then ln2UpperInt else ln2LowerInt
  let ln2DenHi := if 0 ≤ uNum then ln2LowerInt else ln2UpperInt
  let lo := (lNum * (ln2Scale : ℤ) * (logScale : ℤ)) / (d * ln2DenLo)
  let hi := -((- (uNum * (ln2Scale : ℤ) * (logScale : ℤ))) / (d * ln2DenHi))
  (k * (logScale : ℤ) + lo, k * (logScale : ℤ) + hi)

/-- Certified pure-integer lower bound for `Real.logb 2 (p / q)` scaled by `logScale`. -/
@[expose] def certLog2Lower (p q : ℕ) : ℤ := (certLog2Pair p q).1

/-- Certified pure-integer upper bound for `Real.logb 2 (p / q)` scaled by `logScale`. -/
@[expose] def certLog2Upper (p q : ℕ) : ℤ := (certLog2Pair p q).2

/-- Definitional unfolding of `certLog2Lower`. -/
theorem certLog2Lower_def (p q : ℕ) : certLog2Lower p q = (certLog2Pair p q).1 := by rfl

/-- Definitional unfolding of `certLog2Upper`. -/
theorem certLog2Upper_def (p q : ℕ) : certLog2Upper p q = (certLog2Pair p q).2 := by rfl

private lemma shiftNormalize_aux {p q : ℝ} (p0 q0 k0 : ℤ) (hp0 : 0 < p0) (hq0 : 0 < q0)
    (h1 : q0 < 2 * p0) (h2 : p0 < 2 * q0) (heq : p / q = (2 : ℝ) ^ k0 * ((p0 : ℝ) / q0)) :
    let r := if 3 * p0 < 2 * q0 then (2 * p0, q0, k0 - 1)
      else if 4 * q0 < 3 * p0 then (p0, 2 * q0, k0 + 1) else (p0, q0, k0)
    0 < r.1 ∧ 0 < r.2.1 ∧ 2 * r.2.1 ≤ 3 * r.1 ∧ 3 * r.1 ≤ 4 * r.2.1 ∧
      p / q = (2 : ℝ) ^ r.2.2 * ((r.1 : ℝ) / r.2.1) := by
  dsimp only
  split_ifs with c1 c2 <;> dsimp only
  · refine ⟨by omega, hq0, by omega, by omega, ?_⟩
    rw [heq, zpow_sub₀ two_ne_zero, zpow_one]; push_cast; ring
  · refine ⟨hp0, by omega, by omega, by omega, ?_⟩
    rw [heq, zpow_add₀ two_ne_zero, zpow_one]; push_cast; ring
  · exact ⟨hp0, hq0, by omega, by omega, heq⟩

private lemma shiftNormalize_bounds {p q : ℕ} (hp : 0 < p) (hq : 0 < q) :
    let lp := Nat.log2 p; let lq := Nat.log2 q
    let p0 : ℤ := if lp ≥ lq then (p : ℤ) else ((p <<< (lq - lp)) : ℤ)
    let q0 : ℤ := if lp ≥ lq then ((q <<< (lp - lq)) : ℤ) else (q : ℤ)
    let k0 : ℤ := (lp : ℤ) - (lq : ℤ)
    let r := if 3 * p0 < 2 * q0 then (2 * p0, q0, k0 - 1)
      else if 4 * q0 < 3 * p0 then (p0, 2 * q0, k0 + 1) else (p0, q0, k0)
    0 < r.1 ∧ 0 < r.2.1 ∧ 2 * r.2.1 ≤ 3 * r.1 ∧ 3 * r.1 ≤ 4 * r.2.1 ∧
      (p : ℝ) / (q : ℝ) = (2 : ℝ) ^ r.2.2 * ((r.1 : ℝ) / (r.2.1 : ℝ)) := by
  have hlp1 : 2 ^ Nat.log2 p ≤ p := by rw [Nat.log2_eq_log_two]; exact Nat.pow_log_le_self 2 hp.ne'
  have hlp2 : p < 2 ^ (Nat.log2 p + 1) := by
    rw [Nat.log2_eq_log_two]; exact Nat.lt_pow_succ_log_self Nat.one_lt_two p
  have hlq1 : 2 ^ Nat.log2 q ≤ q := by rw [Nat.log2_eq_log_two]; exact Nat.pow_log_le_self 2 hq.ne'
  have hlq2 : q < 2 ^ (Nat.log2 q + 1) := by
    rw [Nat.log2_eq_log_two]; exact Nat.lt_pow_succ_log_self Nat.one_lt_two q
  set lp := Nat.log2 p; set lq := Nat.log2 q
  set p0 : ℤ := if lp ≥ lq then (p : ℤ) else ((p <<< (lq - lp)) : ℤ)
  set q0 : ℤ := if lp ≥ lq then ((q <<< (lp - lq)) : ℤ) else (q : ℤ)
  set k0 : ℤ := (lp : ℤ) - (lq : ℤ)
  have hp0q0 : 0 < p0 ∧ 0 < q0 ∧ q0 < 2 * p0 ∧ p0 < 2 * q0 ∧
      (p : ℝ) / (q : ℝ) = (2 : ℝ) ^ k0 * ((p0 : ℝ) / (q0 : ℝ)) := by
    by_cases hge : lp ≥ lq
    · have hp0e : p0 = (p : ℤ) := ite_eq_left_iff.mpr fun h ↦ False.elim (h hge)
      have hq0e : q0 = ((q * 2 ^ (lp - lq) : ℕ) : ℤ) := by
        rw [show q0 = ((q <<< (lp - lq)) : ℤ) from ite_eq_left_iff.mpr fun h ↦ False.elim (h hge),
          Nat.shiftLeft_eq]
      have hq'1 : 2 ^ lp ≤ q * 2 ^ (lp - lq) :=
        calc 2 ^ lp = 2 ^ lq * 2 ^ (lp - lq) := by rw [← pow_add, Nat.add_sub_cancel' hge]
          _ ≤ q * 2 ^ (lp - lq) := Nat.mul_le_mul_right _ hlq1
      have hq'2 : q * 2 ^ (lp - lq) < 2 ^ (lp + 1) :=
        calc q * 2 ^ (lp - lq) < 2 ^ (lq + 1) * 2 ^ (lp - lq) :=
            Nat.mul_lt_mul_of_pos_right hlq2 (by positivity)
          _ = 2 ^ (lp + 1) := by rw [← pow_add, show lq + 1 + (lp - lq) = lp + 1 by omega]
      have hpow2 : 2 ^ (lp + 1) = 2 * 2 ^ lp := pow_succ' 2 lp
      rw [hp0e, hq0e]
      refine ⟨Int.natCast_pos.mpr hp, Int.natCast_pos.mpr (by positivity),
        by exact_mod_cast (show q * 2 ^ (lp - lq) < 2 * p by linarith),
        by exact_mod_cast (show p < 2 * (q * 2 ^ (lp - lq)) by linarith), ?_⟩
      rw [show k0 = ((lp - lq : ℕ) : ℤ) from by dsimp [k0]; omega, zpow_natCast]
      push_cast; field_simp [(Nat.cast_pos.mpr hq).ne']
    · have hlt : lp < lq := Nat.lt_of_not_ge hge
      have hp0e : p0 = ((p * 2 ^ (lq - lp) : ℕ) : ℤ) := by
        rw [show p0 = ((p <<< (lq - lp)) : ℤ) from ite_eq_right_iff.mpr fun h ↦ False.elim (hge h),
          Nat.shiftLeft_eq]
      have hq0e : q0 = (q : ℤ) := ite_eq_right_iff.mpr fun h ↦ False.elim (hge h)
      have hp'1 : 2 ^ lq ≤ p * 2 ^ (lq - lp) :=
        calc 2 ^ lq = 2 ^ lp * 2 ^ (lq - lp) := by rw [← pow_add, Nat.add_sub_cancel' hlt.le]
          _ ≤ p * 2 ^ (lq - lp) := Nat.mul_le_mul_right _ hlp1
      have hp'2 : p * 2 ^ (lq - lp) < 2 ^ (lq + 1) :=
        calc p * 2 ^ (lq - lp) < 2 ^ (lp + 1) * 2 ^ (lq - lp) :=
            Nat.mul_lt_mul_of_pos_right hlp2 (by positivity)
          _ = 2 ^ (lq + 1) := by rw [← pow_add, show lp + 1 + (lq - lp) = lq + 1 by omega]
      have hpow2 : 2 ^ (lq + 1) = 2 * 2 ^ lq := pow_succ' 2 lq
      rw [hp0e, hq0e]
      refine ⟨Int.natCast_pos.mpr (by positivity), Int.natCast_pos.mpr hq,
        by exact_mod_cast (show q < 2 * (p * 2 ^ (lq - lp)) by linarith),
        by exact_mod_cast (show p * 2 ^ (lq - lp) < 2 * q by linarith), ?_⟩
      rw [show k0 = -((lq - lp : ℕ) : ℤ) from by dsimp [k0]; omega, zpow_neg, zpow_natCast]
      push_cast; field_simp [(Nat.cast_pos.mpr hq).ne']
  exact shiftNormalize_aux p0 q0 k0 hp0q0.1 hp0q0.2.1 hp0q0.2.2.1 hp0q0.2.2.2.1 hp0q0.2.2.2.2

private lemma artanh7_norm_bounds {pp qq : ℤ} (hq : 0 < qq)
    (hlo : 2 * qq ≤ 3 * pp) (hhi : 3 * pp ≤ 4 * qq) :
    let errInv : ℤ := 180 * 5 ^ 13
    let pNum := artanh7Num (pp - qq) (pp + qq); let pDen := artanh7Den (pp + qq)
    let d := pDen * errInv
    0 < d ∧
      ((pNum * errInv - pDen : ℤ) : ℝ) / (d : ℝ) ≤ Real.log ((pp : ℝ) / (qq : ℝ)) ∧
      Real.log ((pp : ℝ) / (qq : ℝ)) ≤ ((pNum * errInv + pDen : ℤ) : ℝ) / (d : ℝ) := by
  have hp : 0 < pp := by omega
  have hden_pos : 0 < pp + qq := by omega
  have hdenR : (0 : ℝ) < ((pp + qq : ℤ) : ℝ) := Int.cast_pos.mpr hden_pos
  have hu_le : |((pp - qq : ℤ) : ℝ) / ((pp + qq : ℤ) : ℝ)| ≤ 1 / 5 := by
    rw [abs_div, abs_of_pos hdenR, div_le_iff₀ hdenR, abs_le]
    have hloR : (2 : ℝ) * qq ≤ 3 * pp := by exact_mod_cast hlo
    have hhiR : (3 : ℝ) * pp ≤ 4 * qq := by exact_mod_cast hhi
    push_cast; constructor <;> linarith
  have hu_lt : |((pp - qq : ℤ) : ℝ) / ((pp + qq : ℤ) : ℝ)| < 1 := lt_of_le_of_lt hu_le (by norm_num)
  have h_one_sub : 1 - (((pp - qq : ℤ) : ℝ) / ((pp + qq : ℤ) : ℝ)) ^ 2 ≥ 24 / 25 := by
    have hsq : (((pp - qq : ℤ) : ℝ) / ((pp + qq : ℤ) : ℝ)) ^ 2 ≤ (1 / 5 : ℝ) ^ 2 := by
      simpa [sq_abs] using sq_le_sq' (abs_le.mp hu_le).1 (abs_le.mp hu_le).2
    linarith
  have herr_le : 2 * |((pp - qq : ℤ) : ℝ) / ((pp + qq : ℤ) : ℝ)| ^ (2 * 7 + 1) /
      (((2 * 7 + 1 : ℕ) : ℝ) * (1 - (((pp - qq : ℤ) : ℝ) / ((pp + qq : ℤ) : ℝ)) ^ 2)) ≤
      1 / ((180 * 5 ^ 13 : ℤ) : ℝ) := by
    have hnum_le := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hu_le (2 * 7 + 1))
      (by norm_num : (0 : ℝ) ≤ 2)
    have hden_ge := mul_le_mul_of_nonneg_left h_one_sub
      (by positivity : (0 : ℝ) ≤ ((2 * 7 + 1 : ℕ) : ℝ))
    exact (div_le_div₀ (by positivity) hnum_le (by norm_num) hden_ge).trans_eq (by norm_num)
  have hratio : (1 + ((pp - qq : ℤ) : ℝ) / ((pp + qq : ℤ) : ℝ)) /
      (1 - ((pp - qq : ℤ) : ℝ) / ((pp + qq : ℤ) : ℝ)) = (pp : ℝ) / (qq : ℝ) := by
    field_simp [hdenR.ne', (Int.cast_pos.mpr hq).ne']; push_cast; ring
  have hpDen_pos : 0 < artanh7Den (pp + qq) := by
    dsimp only [artanh7Den]
    exact mul_pos (mul_pos (by norm_num) hden_pos) (pow_pos (mul_pos hden_pos hden_pos) 6)
  have habs := ((abs_log_div_sub_artanhPoly_le 7 hu_lt).trans herr_le)
  rw [hratio, ← artanh7_eq (pp - qq) (pp + qq) hdenR.ne'] at habs
  have hpDenR : (artanh7Den (pp + qq) : ℝ) ≠ 0 := (Int.cast_pos.mpr hpDen_pos).ne'
  have herrR : ((180 * 5 ^ 13 : ℤ) : ℝ) ≠ 0 := by norm_num
  refine ⟨mul_pos hpDen_pos (by norm_num), ?_, ?_⟩
  · have h1 := (abs_le.mp habs).1
    have heq : ((artanh7Num (pp - qq) (pp + qq) * (180 * 5 ^ 13) -
        artanh7Den (pp + qq) : ℤ) : ℝ) / ((artanh7Den (pp + qq) * (180 * 5 ^ 13) : ℤ) : ℝ) =
        (artanh7Num (pp - qq) (pp + qq) : ℝ) / (artanh7Den (pp + qq) : ℝ) -
          1 / ((180 * 5 ^ 13 : ℤ) : ℝ) := by push_cast; field_simp [hpDenR, herrR]
    linarith
  · have h2 := (abs_le.mp habs).2
    have heq : ((artanh7Num (pp - qq) (pp + qq) * (180 * 5 ^ 13) +
        artanh7Den (pp + qq) : ℤ) : ℝ) / ((artanh7Den (pp + qq) * (180 * 5 ^ 13) : ℤ) : ℝ) =
        (artanh7Num (pp - qq) (pp + qq) : ℝ) / (artanh7Den (pp + qq) : ℝ) +
          1 / ((180 * 5 ^ 13 : ℤ) : ℝ) := by push_cast; field_simp [hpDenR, herrR]
    linarith

private lemma ln2Up_pos : 0 < ln2UpperInt :=
  ln2LowerInt_pos.trans_le ln2LowerInt_le_ln2UpperInt
private lemma ln2Sc_posR : (0 : ℝ) < (ln2Scale : ℝ) := by norm_num [ln2Scale]
private lemma logSc_posR : (0 : ℝ) < (logScale : ℝ) := Nat.cast_pos.mpr logScale_pos

private lemma floorDiv_le_log_div {a d : ℤ} {r : ℝ} (hd : 0 < d) (hr : (a : ℝ) / (d : ℝ) ≤ r) :
    let c := if 0 ≤ a then ln2UpperInt else ln2LowerInt
    (((a * (ln2Scale : ℤ) * (logScale : ℤ)) / (d * c) : ℤ) : ℝ) / (logScale : ℝ) ≤
      r / Real.log 2 := by
  intro c
  have hlo := ln2LowerInt_pos; have hup := ln2Up_pos
  have hc : 0 < c := by dsimp only [c]; split_ifs <;> assumption
  have hdR : (0 : ℝ) < d := Int.cast_pos.mpr hd; have hcR : (0 : ℝ) < c := Int.cast_pos.mpr hc
  have hsR := ln2Sc_posR; have hlsR := logSc_posR; have hln2 := Real.log_pos one_lt_two
  have hfl : (((a * (ln2Scale : ℤ) * (logScale : ℤ)) / (d * c) : ℤ) : ℝ) / (logScale : ℝ) ≤
      ((a : ℝ) / (d : ℝ)) / ((c : ℝ) / (ln2Scale : ℝ)) := by
    rw [show ((a : ℝ) / (d : ℝ)) / ((c : ℝ) / (ln2Scale : ℝ)) =
        ((a : ℝ) * (ln2Scale : ℝ)) / ((d : ℝ) * (c : ℝ)) by field_simp [hdR.ne', hcR.ne', hsR.ne'],
      div_le_div_iff₀ hlsR (mul_pos hdR hcR)]
    exact_mod_cast Int.ediv_mul_le (a * (ln2Scale : ℤ) * (logScale : ℤ)) (mul_pos hd hc).ne'
  refine hfl.trans ?_
  by_cases ha : 0 ≤ a
  · have hden : c = ln2UpperInt := ite_eq_left_iff.mpr fun h ↦ False.elim (h ha)
    have haR : (0 : ℝ) ≤ (a : ℝ) / (d : ℝ) := div_nonneg (by exact_mod_cast ha) hdR.le
    rw [hden]
    exact (div_le_div_of_nonneg_right hr (div_pos (Int.cast_pos.mpr hup) hsR).le).trans
      (div_le_div_of_nonneg_left (haR.trans hr) hln2 log_two_le_ln2UpperInt)
  · have hden : c = ln2LowerInt := ite_eq_right_iff.mpr fun h ↦ False.elim (ha h)
    have haR : (a : ℝ) / (d : ℝ) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast (le_of_not_ge ha)) hdR.le
    rw [hden]
    refine le_trans ?_ (div_le_div_of_nonneg_right hr hln2.le)
    rw [div_le_div_iff₀ (div_pos (Int.cast_pos.mpr hlo) hsR) hln2]
    exact mul_le_mul_of_nonpos_left ln2LowerInt_le_log_two haR

private lemma log_div_le_ceilDiv {a d : ℤ} {r : ℝ} (hd : 0 < d) (hr : r ≤ (a : ℝ) / (d : ℝ)) :
    let c := if 0 ≤ a then ln2LowerInt else ln2UpperInt
    r / Real.log 2 ≤
      ((-((- (a * (ln2Scale : ℤ) * (logScale : ℤ))) / (d * c)) : ℤ) : ℝ) / (logScale : ℝ) := by
  intro c
  have hlo := ln2LowerInt_pos; have hup := ln2Up_pos
  have hc : 0 < c := by dsimp only [c]; split_ifs <;> assumption
  have hdR : (0 : ℝ) < d := Int.cast_pos.mpr hd; have hcR : (0 : ℝ) < c := Int.cast_pos.mpr hc
  have hsR := ln2Sc_posR; have hlsR := logSc_posR; have hln2 := Real.log_pos one_lt_two
  have hcl : ((a : ℝ) / (d : ℝ)) / ((c : ℝ) / (ln2Scale : ℝ)) ≤
      ((-((- (a * (ln2Scale : ℤ) * (logScale : ℤ))) / (d * c)) : ℤ) : ℝ) / (logScale : ℝ) := by
    rw [show ((a : ℝ) / (d : ℝ)) / ((c : ℝ) / (ln2Scale : ℝ)) =
        ((a : ℝ) * (ln2Scale : ℝ)) / ((d : ℝ) * (c : ℝ)) by field_simp [hdR.ne', hcR.ne', hsR.ne'],
      div_le_div_iff₀ (mul_pos hdR hcR) hlsR]
    have h := Int.ediv_mul_le (-(a * (ln2Scale : ℤ) * (logScale : ℤ))) (mul_pos hd hc).ne'
    exact_mod_cast (show a * (ln2Scale : ℤ) * (logScale : ℤ) ≤
      (-((- (a * (ln2Scale : ℤ) * (logScale : ℤ))) / (d * c))) * (d * c) by linarith)
  refine le_trans ?_ hcl
  by_cases ha : 0 ≤ a
  · have hden : c = ln2LowerInt := ite_eq_left_iff.mpr fun h ↦ False.elim (h ha)
    have haR : (0 : ℝ) ≤ (a : ℝ) / (d : ℝ) := div_nonneg (by exact_mod_cast ha) hdR.le
    rw [hden]
    refine (div_le_div_of_nonneg_right hr hln2.le).trans ?_
    rw [div_le_div_iff₀ hln2 (div_pos (Int.cast_pos.mpr hlo) hsR)]
    exact mul_le_mul_of_nonneg_left ln2LowerInt_le_log_two haR
  · have hden : c = ln2UpperInt := ite_eq_right_iff.mpr fun h ↦ False.elim (ha h)
    have haR : (a : ℝ) / (d : ℝ) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast (le_of_not_ge ha)) hdR.le
    rw [hden]
    refine (div_le_div_of_nonneg_right hr hln2.le).trans ?_
    rw [div_le_div_iff₀ hln2 (div_pos (Int.cast_pos.mpr hup) hsR)]
    exact mul_le_mul_of_nonpos_left log_two_le_ln2UpperInt haR

private lemma certLog2Pair_spec {p q : ℕ} (hp : 0 < p) (hq : 0 < q) :
    ((certLog2Pair p q).1 : ℝ) / (logScale : ℝ) ≤ Real.logb 2 ((p : ℝ) / (q : ℝ)) ∧
      Real.logb 2 ((p : ℝ) / (q : ℝ)) ≤ ((certLog2Pair p q).2 : ℝ) / (logScale : ℝ) := by
  obtain ⟨hpp, hqq, hlo, hhi, hratio⟩ := shiftNormalize_bounds hp hq
  set lp := Nat.log2 p; set lq := Nat.log2 q
  set p0 : ℤ := if lp ≥ lq then (p : ℤ) else ((p <<< (lq - lp)) : ℤ)
  set q0 : ℤ := if lp ≥ lq then ((q <<< (lp - lq)) : ℤ) else (q : ℤ)
  set k0 : ℤ := (lp : ℤ) - (lq : ℤ)
  set norm := if 3 * p0 < 2 * q0 then (2 * p0, q0, k0 - 1)
    else if 4 * q0 < 3 * p0 then (p0, 2 * q0, k0 + 1) else (p0, q0, k0)
  set pp := norm.1; set qq := norm.2.1; set k := norm.2.2
  have hba := artanh7_norm_bounds hqq hlo hhi
  set errInv : ℤ := 180 * 5 ^ 13
  set pNum := artanh7Num (pp - qq) (pp + qq); set pDen := artanh7Den (pp + qq)
  set lNum := pNum * errInv - pDen; set uNum := pNum * errInv + pDen; set d := pDen * errInv
  have hfl := floorDiv_le_log_div hba.1 hba.2.1
  have hcl := log_div_le_ceilDiv hba.1 hba.2.2
  have hln2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlsR : (0 : ℝ) < (logScale : ℝ) := Nat.cast_pos.mpr logScale_pos
  have hlog_eq : Real.logb 2 ((p : ℝ) / (q : ℝ)) =
      (k : ℝ) + Real.log ((pp : ℝ) / (qq : ℝ)) / Real.log 2 := by
    have hr0 : 0 < (pp : ℝ) / (qq : ℝ) := div_pos (Int.cast_pos.mpr hpp) (Int.cast_pos.mpr hqq)
    rw [hratio, Real.logb_mul (zpow_ne_zero k two_ne_zero) hr0.ne']
    simp only [Real.logb, Real.log_zpow, mul_div_cancel_right₀ _ hln2.ne']
  have hpq : ¬(p = 0 ∨ q = 0) := by omega
  have hpair : certLog2Pair p q =
      (k * (logScale : ℤ) + (lNum * (ln2Scale : ℤ) * (logScale : ℤ)) /
          (d * if 0 ≤ lNum then ln2UpperInt else ln2LowerInt),
       k * (logScale : ℤ) + -((- (uNum * (ln2Scale : ℤ) * (logScale : ℤ))) /
          (d * if 0 ≤ uNum then ln2LowerInt else ln2UpperInt))) := by
    dsimp only [certLog2Pair]; exact ite_eq_right_iff.mpr fun h ↦ False.elim (hpq h)
  rw [hpair, hlog_eq]; push_cast at hcl ⊢
  rw [add_div, add_div, mul_div_cancel_right₀ _ hlsR.ne']
  exact ⟨add_le_add_right hfl _, add_le_add_right hcl _⟩

/-- Certified lower bound `(certLog2Lower p q : ℝ) / logScale ≤ Real.logb 2 (p / q)` for positive
naturals `p, q`. -/
theorem certLog2Lower_le {p q : ℕ} (hp : 0 < p) (hq : 0 < q) :
    (certLog2Lower p q : ℝ) / (logScale : ℝ) ≤ Real.logb 2 ((p : ℝ) / (q : ℝ)) :=
  (certLog2Pair_spec hp hq).1

/-- Certified upper bound `Real.logb 2 (p / q) ≤ (certLog2Upper p q : ℝ) / logScale` for positive
naturals `p, q`. -/
theorem le_certLog2Upper {p q : ℕ} (hp : 0 < p) (hq : 0 < q) :
    Real.logb 2 ((p : ℝ) / (q : ℝ)) ≤ (certLog2Upper p q : ℝ) / (logScale : ℝ) :=
  (certLog2Pair_spec hp hq).2

end ArtanhBounds

/-! ### 2. Bidegree-`(2, 2)` 9-Point Bernstein Negativity Criterion -/

section BernsteinCriterion

private def bern1D (r : Fin 3) (u : ℝ) : ℝ :=
  if r = 0 then (1 - u) ^ 2 else if r = 1 then 2 * u * (1 - u) else u ^ 2

/-- 3 × 3 scaled Bernstein conversion matrix `M` sending nodal values at `{0, 1/2, 1}` to
scaled Bernstein coefficients. -/
def bernMat (r i : Fin 3) : ℝ :=
  if r = 0 ∧ i = 0 then 2 else if r = 1 ∧ i = 0 then -1
  else if r = 1 ∧ i = 1 then 4 else if r = 1 ∧ i = 2 then -1
  else if r = 2 ∧ i = 2 then 2 else 0

private lemma bern1D_nonneg (r : Fin 3) {u : ℝ} (hu : u ∈ Icc 0 1) : 0 ≤ bern1D r u := by
  have hu0 : 0 ≤ u := hu.1; have hu1 : 0 ≤ 1 - u := sub_nonneg.mpr hu.2
  fin_cases r <;> simp only [bern1D, Fin.ext_iff, Fin.val_zero, Fin.val_one] <;>
    norm_num <;> positivity

private lemma bern1D_quad_identity (c0 c1 c2 a b u : ℝ) :
    let q : ℝ → ℝ := fun z ↦ c0 + c1 * z + c2 * z ^ 2
    let zs : Fin 3 → ℝ := ![a, (a + b) / 2, b]
    2 * q (a + (b - a) * u) =
      ∑ r : Fin 3, (∑ i : Fin 3, bernMat r i * q (zs i)) * bern1D r u := by
  simp only [Fin.sum_univ_three, bernMat, bern1D, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, Fin.ext_iff, Fin.val_zero, Fin.val_one, Fin.val_two]
  norm_num; ring

private lemma bernstein22_identity (c : Fin 3 → Fin 3 → ℝ) (a b c0 e0 u v : ℝ) :
    let P : ℝ → ℝ → ℝ := fun x y ↦
      ∑ i : Fin 3, ∑ j : Fin 3, c i j * x ^ (i : ℕ) * y ^ (j : ℕ)
    let xs : Fin 3 → ℝ := ![a, (a + b) / 2, b]
    let ys : Fin 3 → ℝ := ![c0, (c0 + e0) / 2, e0]
    4 * P (a + (b - a) * u) (c0 + (e0 - c0) * v) =
      ∑ r : Fin 3, ∑ s : Fin 3,
        (∑ i : Fin 3, ∑ j : Fin 3, bernMat r i * bernMat s j * P (xs i) (ys j)) *
          bern1D r u * bern1D s v := by
  intro P xs ys
  have hx : ∀ y : ℝ, 2 * P (a + (b - a) * u) y =
      ∑ r : Fin 3, (∑ i : Fin 3, bernMat r i * P (xs i) y) * bern1D r u := fun y ↦ by
    have hP : ∀ z : ℝ, P z y = (∑ j : Fin 3, c 0 j * y ^ (j : ℕ)) +
        (∑ j : Fin 3, c 1 j * y ^ (j : ℕ)) * z +
        (∑ j : Fin 3, c 2 j * y ^ (j : ℕ)) * z ^ 2 := fun z ↦ by
      simp only [P, Fin.sum_univ_three, Fin.val_zero, Fin.val_one, Fin.val_two]; ring
    simp_rw [hP]; exact bern1D_quad_identity _ _ _ a b u
  have hy : ∀ x : ℝ, 2 * P x (c0 + (e0 - c0) * v) =
      ∑ s : Fin 3, (∑ j : Fin 3, bernMat s j * P x (ys j)) * bern1D s v := fun x ↦ by
    have hP : ∀ z : ℝ, P x z = (∑ i : Fin 3, c i 0 * x ^ (i : ℕ)) +
        (∑ i : Fin 3, c i 1 * x ^ (i : ℕ)) * z +
        (∑ i : Fin 3, c i 2 * x ^ (i : ℕ)) * z ^ 2 := fun z ↦ by
      simp only [P, Fin.sum_univ_three, Fin.val_zero, Fin.val_one, Fin.val_two]; ring
    simp_rw [hP]; exact bern1D_quad_identity _ _ _ c0 e0 v
  calc
    4 * P (a + (b - a) * u) (c0 + (e0 - c0) * v)
      = 2 * (2 * P (a + (b - a) * u) (c0 + (e0 - c0) * v)) := by ring
    _ = 2 * ∑ r : Fin 3,
          (∑ i : Fin 3, bernMat r i * P (xs i) (c0 + (e0 - c0) * v)) * bern1D r u := by rw [hx]
    _ = ∑ r : Fin 3,
          (∑ i : Fin 3, bernMat r i * (2 * P (xs i) (c0 + (e0 - c0) * v))) * bern1D r u := by
        simp only [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring
    _ = ∑ r : Fin 3, ∑ s : Fin 3,
          (∑ i : Fin 3, ∑ j : Fin 3, bernMat r i * bernMat s j * P (xs i) (ys j)) *
            bern1D r u * bern1D s v := by
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [Finset.sum_mul]
        simp_rw [hy, Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
        simp only [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ ↦ by ring

private lemma exists_param_Icc {a b x : ℝ} (hx : x ∈ Icc a b) :
    ∃ u ∈ Icc (0 : ℝ) 1, a + (b - a) * u = x := by
  rcases eq_or_lt_of_le (hx.1.trans hx.2) with rfl | hab
  · exact ⟨0, ⟨le_rfl, zero_le_one⟩, by linarith [hx.1, hx.2]⟩
  · refine ⟨(x - a) / (b - a), ⟨div_nonneg (sub_nonneg.mpr hx.1) (sub_pos.mpr hab).le,
      (div_le_one (sub_pos.mpr hab)).mpr (by linarith [hx.2])⟩, ?_⟩
    field_simp [(sub_pos.mpr hab).ne']; ring

/-- 9-point Bernstein negativity criterion on `[a, b] × [c0, e0]`: if `P` has bidegree at most
`(2, 2)` and all 9 scaled Bernstein control values `B_{r, s}` computed from the 3 × 3 midpoint grid
are nonpositive, then `P x y ≤ 0` everywhere on `[a, b] × [c0, e0]`. -/
theorem bidegree22_nonpos_of_bernstein {P : ℝ → ℝ → ℝ}
    (hdeg : ∃ c : Fin 3 → Fin 3 → ℝ,
      ∀ x y, P x y = ∑ i : Fin 3, ∑ j : Fin 3, c i j * x ^ (i : ℕ) * y ^ (j : ℕ))
    {a b c0 e0 : ℝ}
    (hB : ∀ r s : Fin 3,
      ∑ i : Fin 3, ∑ j : Fin 3,
        bernMat r i * bernMat s j * P (![a, (a + b) / 2, b] i) (![c0, (c0 + e0) / 2, e0] j) ≤ 0)
    {x y : ℝ} (hx : x ∈ Icc a b) (hy : y ∈ Icc c0 e0) : P x y ≤ 0 := by
  obtain ⟨c, hc⟩ := hdeg
  obtain ⟨u, hu, hxu⟩ := exists_param_Icc hx; obtain ⟨v, hv, hyv⟩ := exists_param_Icc hy
  have hid := bernstein22_identity c a b c0 e0 u v
  simp only [← hc] at hid; rw [hxu, hyv] at hid
  have hsum_nonpos : ∑ r : Fin 3, ∑ s : Fin 3,
        (∑ i : Fin 3, ∑ j : Fin 3, bernMat r i * bernMat s j *
          P (![a, (a + b) / 2, b] i) (![c0, (c0 + e0) / 2, e0] j)) *
          bern1D r u * bern1D s v ≤ 0 :=
    Finset.sum_nonpos fun r _ ↦ Finset.sum_nonpos fun s _ ↦
      mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg (hB r s) (bern1D_nonneg r hu)) (bern1D_nonneg s hv)
  linarith [hid, hsum_nonpos]

end BernsteinCriterion

/-! ### 3. Pure-Integer Subdivision Verifier on the 66 Upper-Triangular Cells -/

section SubdivisionVerifier

private def gScale : ℤ := 100000
private def wScale : ℤ := 1000000000
private def nGrid : ℕ := 512

private def gridInt : ℕ → ℤ
  | 0 => 0 | 1 => 26587 | 2 => 26789 | 3 => 27593 | 4 => 28000 | 5 => 33329
  | 6 => 34121 | 7 => 35649 | 8 => 37285 | 9 => 38331 | 10 => 50000 | _ => 100000

private def lamInt : ℕ → ℤ
  | 0 => 26789 | 1 => 26789 | 2 => 27593 | 3 => 28000 | _ => 26587

private def tauInt : ℕ → ℤ
  | 0 => 33329 | 1 => 34121 | 2 => 38331 | 3 => 35649 | _ => 37285

private def wNumInt : ℕ → ℤ
  | 0 => 775 | 1 => 6725 | 2 => 10055 | 3 => 13862 | _ => 6314

private def dNumInt (k : ℕ) : ℤ := 100000 + 2 * tauInt k - lamInt k
private def alphaUp (k : ℕ) : ℤ := (wNumInt k * wScale + dNumInt k - 1) / dNumInt k

private inductive LogTree where | leaf (lo hi : ℤ) | node (left right : LogTree)

private def buildLogTree : ℕ → ℕ → ℕ → LogTree
  | 0, base, _ =>
    if base = 0 ∨ nGrid ≤ base then .leaf 0 0
    else .leaf (certLog2Lower (nGrid - base) nGrid) (certLog2Upper (nGrid - base) base)
  | d + 1, base, step =>
    .node (buildLogTree d base (2 * step)) (buildLogTree d (base + step) (2 * step))

private def lookupLogTree : LogTree → ℕ → ℤ × ℤ
  | .leaf lo hi, _ => (lo, hi)
  | .node l r, k => if k % 2 = 0 then lookupLogTree l (k / 2) else lookupLogTree r (k / 2)

private def tangentTree : LogTree := buildLogTree 9 0 1

private lemma lookupLogTree_build (d base step k : ℕ) :
    lookupLogTree (buildLogTree d base step) k =
      let idx := base + step * (k % 2 ^ d)
      if idx = 0 ∨ nGrid ≤ idx then (0, 0)
      else (certLog2Lower (nGrid - idx) nGrid, certLog2Upper (nGrid - idx) idx) := by
  induction d generalizing base step k with
  | zero =>
    simp only [buildLogTree, Nat.pow_zero, Nat.mod_one, mul_zero, add_zero]
    split_ifs <;> rfl
  | succ d ih =>
    simp only [buildLogTree, lookupLogTree]
    by_cases hpar : k % 2 = 0
    · have hk : k = 2 * (k / 2) := by omega
      have hmod : k % 2 ^ (d + 1) = 2 * ((k / 2) % 2 ^ d) := by
        conv_lhs => rw [hk, pow_succ', Nat.mul_mod_mul_left]
      have hid : base + step * (k % 2 ^ (d + 1)) = base + 2 * step * ((k / 2) % 2 ^ d) := by
        rw [hmod]; ring
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hpar h, ih, hid]
    · have hk : k = 2 * (k / 2) + 1 := by omega
      have hp : 2 ^ (d + 1) = 2 * 2 ^ d := pow_succ' 2 d
      have hlt : 2 * ((k / 2) % 2 ^ d) + 1 < 2 ^ (d + 1) := by
        have := Nat.mod_lt (k / 2) (by positivity : 0 < 2 ^ d); omega
      have hdiv : k = 2 ^ (d + 1) * ((k / 2) / 2 ^ d) + (2 * ((k / 2) % 2 ^ d) + 1) := by
        have h1 := Nat.div_add_mod (k / 2) (2 ^ d)
        calc k = 2 * (2 ^ d * (k / 2 / 2 ^ d) + k / 2 % 2 ^ d) + 1 := by
              conv_lhs => rw [hk, ← h1]
          _ = 2 ^ (d + 1) * (k / 2 / 2 ^ d) + (2 * (k / 2 % 2 ^ d) + 1) := by rw [hp]; ring
      have hmod : k % 2 ^ (d + 1) = 2 * ((k / 2) % 2 ^ d) + 1 := by
        conv_lhs => rw [hdiv]; rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
      have hid : base + step * (k % 2 ^ (d + 1)) =
          base + step + 2 * step * ((k / 2) % 2 ^ d) := by rw [hmod]; ring
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hpar, ih, hid]

private lemma lookupLogTree_tangentTree {t : ℕ} (ht1 : 1 ≤ t) (ht2 : t ≤ 511) :
    lookupLogTree tangentTree t =
      (certLog2Lower (nGrid - t) nGrid, certLog2Upper (nGrid - t) t) := by
  have h := lookupLogTree_build 9 0 1 t
  have hmod : t % 2 ^ 9 = t := Nat.mod_eq_of_lt (by omega)
  have h0 : ¬(t = 0 ∨ nGrid ≤ t) := by simp only [nGrid]; omega
  rw [tangentTree, h, hmod, zero_add, one_mul, ite_eq_right_iff.mpr fun h1 ↦ absurd h1 h0]

private def fhUpInt : ℤ := certLog2Upper 9 4
private def muLoInt : ℤ := certLog2Lower 223949 100000

private def cxTermInt (i j k : ℕ) (X Y d : ℤ) : ℤ :=
  let D := gScale * d
  (if lamInt k ≤ gridInt j then 0 else D * (lamInt k * d - Y)) +
    (if lamInt k ≤ gridInt i then (X - lamInt k * d) * (D - Y) else 0) +
    (D - Y) * (if lamInt k ≤ gridInt j then
      (if tauInt k ≤ gridInt j then 0 else tauInt k * d - Y)
      else (tauInt k - lamInt k) * d)

private def cxInt (i j : ℕ) (X Y d : ℤ) : ℤ :=
  let D := gScale * d
  62269 * wScale * X * (D - Y) +
    3 * gScale * (alphaUp 0 * cxTermInt i j 0 X Y d + alphaUp 1 * cxTermInt i j 1 X Y d +
      alphaUp 2 * cxTermInt i j 2 X Y d + alphaUp 3 * cxTermInt i j 3 X Y d +
      alphaUp 4 * cxTermInt i j 4 X Y d)

private def cpTermInt (i k : ℕ) (X d : ℤ) : ℤ :=
  let D := gScale * d
  D - (if lamInt k ≤ gridInt i then X - lamInt k * d else 0) + (tauInt k - lamInt k) * d

private def cpInt (i : ℕ) (X d : ℤ) : ℤ :=
  let D := gScale * d
  62269 * wScale * D +
    3 * gScale * (alphaUp 0 * cpTermInt i 0 X d + alphaUp 1 * cpTermInt i 1 X d +
      alphaUp 2 * cpTermInt i 2 X d + alphaUp 3 * cpTermInt i 3 X d +
      alphaUp 4 * cpTermInt i 4 X d)

private def evalScaledP (i j : ℕ) (d : ℤ) (tx ty tp tq : ℕ) (X Y : ℤ) : ℤ :=
  let D := gScale * d
  let txv := lookupLogTree tangentTree tx; let tyv := lookupLogTree tangentTree ty
  let tpv := lookupLogTree tangentTree tp; let tqv := lookupLogTree tangentTree tq
  let hx := -txv.1 * D + txv.2 * X; let hy := -tyv.1 * D + tyv.2 * Y
  let hp := -tpv.1 * D * D + tpv.2 * X * (D - Y); let hq := -tqv.1 * D * D + tqv.2 * Y * (D - X)
  let cTerm := 62269 * wScale * (2 * D - X - Y) * D * D * fhUpInt -
    3 * gScale * wScale * muLoInt * D * D * D
  cxInt i j X Y d * hx + cxInt j i Y X d * hy + cpInt i X d * hp + cpInt j Y d * hq + cTerm

private def snapNat (num den : ℤ) : ℕ :=
  let raw := (2 * (nGrid : ℤ) * num + den) / (2 * den)
  if raw < 1 then 1 else if raw ≥ 512 then 511 else raw.toNat

private lemma snapNat_bounds (num den : ℤ) : 1 ≤ snapNat num den ∧ snapNat num den ≤ 511 := by
  dsimp only [snapNat]; split_ifs <;> omega

private def isExcluded (A B C E d : ℤ) : Bool :=
  let half := 50000 * d; let D := gScale * d
  if B ≤ half then
    if E ≤ half then 223949 * (D - B) * (D - E) > 100000 * D * D
    else if half ≤ C then 223949 * (D - B) * C > 100000 * D * D else false
  else if half ≤ A then
    if E ≤ half then 223949 * A * (D - E) > 100000 * D * D
    else if half ≤ C then 223949 * A * C > 100000 * D * D else false
  else false

private def bernMatInt (r i : Fin 3) : ℤ :=
  if r = 0 ∧ i = 0 then 2 else if r = 1 ∧ i = 0 then -1
  else if r = 1 ∧ i = 1 then 4 else if r = 1 ∧ i = 2 then -1
  else if r = 2 ∧ i = 2 then 2 else 0

private def coordInt3 (a b : ℤ) (k : Fin 3) : ℤ :=
  if k = 0 then 2 * a else if k = 1 then a + b else 2 * b

private def bernValInt (i j : ℕ) (A B C E d : ℤ) (r s : Fin 3) : ℤ :=
  let d2 := 2 * d; let D2 := gScale * d2
  let tx := snapNat (A + B) D2; let ty := snapNat (C + E) D2
  let tp := snapNat ((A + B) * (D2 - (C + E))) (D2 * D2)
  let tq := snapNat ((C + E) * (D2 - (A + B))) (D2 * D2)
  ∑ a : Fin 3, ∑ b : Fin 3,
    bernMatInt r a * bernMatInt s b *
      evalScaledP i j d2 tx ty tp tq (coordInt3 A B a) (coordInt3 C E b)

private def checkBernstein (i j : ℕ) (A B C E d : ℤ) : Bool :=
  let d2 := 2 * d; let D2 := gScale * d2
  let x0 := 2 * A; let x1 := A + B; let x2 := 2 * B
  let y0 := 2 * C; let y1 := C + E; let y2 := 2 * E
  let tx := snapNat x1 D2; let ty := snapNat y1 D2
  let tp := snapNat (x1 * (D2 - y1)) (D2 * D2)
  let tq := snapNat (y1 * (D2 - x1)) (D2 * D2)
  let p00 := evalScaledP i j d2 tx ty tp tq x0 y0; let p01 := evalScaledP i j d2 tx ty tp tq x0 y1
  let p02 := evalScaledP i j d2 tx ty tp tq x0 y2; let p10 := evalScaledP i j d2 tx ty tp tq x1 y0
  let p11 := evalScaledP i j d2 tx ty tp tq x1 y1; let p12 := evalScaledP i j d2 tx ty tp tq x1 y2
  let p20 := evalScaledP i j d2 tx ty tp tq x2 y0; let p21 := evalScaledP i j d2 tx ty tp tq x2 y1
  let p22 := evalScaledP i j d2 tx ty tp tq x2 y2
  let r00 := 2 * p00; let r01 := -p00 + 4 * p01 - p02; let r02 := 2 * p02
  let r10 := 2 * p10; let r11 := -p10 + 4 * p11 - p12; let r12 := 2 * p12
  let r20 := 2 * p20; let r21 := -p20 + 4 * p21 - p22; let r22 := 2 * p22
  2 * r00 ≤ 0 && 2 * r01 ≤ 0 && 2 * r02 ≤ 0 &&
    (-r00 + 4 * r10 - r20) ≤ 0 && (-r01 + 4 * r11 - r21) ≤ 0 &&
    (-r02 + 4 * r12 - r22) ≤ 0 && 2 * r20 ≤ 0 && 2 * r21 ≤ 0 && 2 * r22 ≤ 0

private lemma bernValInt_le_zero_of_checkBernstein {i j : ℕ} {A B C E d : ℤ}
    (hb : checkBernstein i j A B C E d = true) (r s : Fin 3) :
    bernValInt i j A B C E d r s ≤ 0 := by
  simp only [checkBernstein, Bool.and_eq_true, decide_eq_true_eq] at hb
  rcases hb with ⟨⟨⟨⟨⟨⟨⟨⟨hb00, hb01⟩, hb02⟩, hb10⟩, hb11⟩, hb12⟩, hb20⟩, hb21⟩, hb22⟩
  dsimp only [bernValInt]; simp only [Fin.sum_univ_three]
  fin_cases r <;> fin_cases s <;>
    simp only [bernMatInt, coordInt3, Fin.ext_iff, Fin.val_zero, Fin.val_one, Fin.val_two] <;>
    norm_num <;> linarith

private def checkRect (i j : ℕ) (A B C E d : ℤ) : ℕ → Bool
  | 0 => isExcluded A B C E d || checkBernstein i j A B C E d
  | fuel + 1 =>
    if isExcluded A B C E d then true
    else if checkBernstein i j A B C E d then true
    else if B - A ≥ E - C then
      checkRect i j (2 * A) (A + B) (2 * C) (2 * E) (2 * d) fuel &&
        checkRect i j (A + B) (2 * B) (2 * C) (2 * E) (2 * d) fuel
    else
      checkRect i j (2 * A) (2 * B) (2 * C) (C + E) (2 * d) fuel &&
        checkRect i j (2 * A) (2 * B) (C + E) (2 * E) (2 * d) fuel

private def checkAllCells : Bool :=
  (List.range 11).all fun i ↦ (List.range 11).all fun j ↦
    if i ≤ j then checkRect i j (gridInt i) (gridInt (i + 1)) (gridInt j) (gridInt (j + 1)) 1 15
    else true

private theorem gridInt_nonneg : ∀ i : Fin 12, 0 ≤ gridInt i.1 := by decide
private theorem gridInt_le_gScale : ∀ i : Fin 12, gridInt i.1 ≤ gScale := by decide
private theorem gridInt_lam_dichotomy :
    ∀ (i : Fin 11) (k : Fin 5),
      lamInt k.1 ≤ gridInt i.1 ∨ gridInt (i.1 + 1) ≤ lamInt k.1 := by decide
private theorem gridInt_tau_dichotomy :
    ∀ (i : Fin 11) (k : Fin 5),
      tauInt k.1 ≤ gridInt i.1 ∨ gridInt (i.1 + 1) ≤ tauInt k.1 := by decide
private theorem alphaUp_spec :
    ∀ k : Fin 5, wNumInt k.1 * wScale ≤ alphaUp k.1 * dNumInt k.1 := by decide
private theorem checkAllCells_eq_true : checkAllCells = true := by decide

private lemma checkRect_of_checkAllCells {i j : ℕ} (hi : i < 11) (hj : j < 11) (hij : i ≤ j) :
    checkRect i j (gridInt i) (gridInt (i + 1)) (gridInt j) (gridInt (j + 1)) 1 15 = true := by
  have h := checkAllCells_eq_true
  simp only [checkAllCells, List.all_eq_true, List.mem_range] at h
  simpa [hij] using h i hi j hj

private lemma costaLambda_eq_div (k : Fin 5) :
    costaLambda k = (lamInt k.1 : ℝ) / (gScale : ℝ) := by
  fin_cases k <;> norm_num [costaLambda_def, lamInt, gScale]

private lemma costaTau_eq_div (k : Fin 5) :
    costaTau k = (tauInt k.1 : ℝ) / (gScale : ℝ) := by
  fin_cases k <;> norm_num [costaTau_def, tauInt, gScale]

private lemma costaWeight_div_denom_le (k : Fin 5) :
    costaWeight k / (1 + 2 * costaTau k - costaLambda k) ≤ (alphaUp k.1 : ℝ) / (wScale : ℝ) := by
  have hcomp : costaWeight k / (1 + 2 * costaTau k - costaLambda k) =
      (wNumInt k.1 : ℝ) / (dNumInt k.1 : ℝ) := by
    fin_cases k <;> norm_num [costaWeight_def, costaTau_def, costaLambda_def,
      wNumInt, dNumInt, lamInt, tauInt]
  have hdpos : (0 : ℝ) < (dNumInt k.1 : ℝ) := by
    fin_cases k <;> norm_num [dNumInt, lamInt, tauInt]
  rw [hcomp, div_le_div_iff₀ hdpos (by norm_num [wScale])]
  exact_mod_cast alphaUp_spec k

private lemma grid_mem_Icc01 {i : ℕ} (hi : i < 11) {x : ℝ}
    (hx : x ∈ Icc ((gridInt i : ℝ) / gScale) ((gridInt (i + 1) : ℝ) / gScale)) :
    x ∈ Icc (0 : ℝ) 1 := by
  have h0 : (0 : ℝ) ≤ (gridInt i : ℝ) := by exact_mod_cast gridInt_nonneg ⟨i, by omega⟩
  have h1 : (gridInt (i + 1) : ℝ) ≤ gScale := by
    exact_mod_cast gridInt_le_gScale ⟨i + 1, by omega⟩
  exact ⟨(div_nonneg h0 (by norm_num [gScale])).trans hx.1,
    hx.2.trans ((div_le_one (by norm_num [gScale])).mpr h1)⟩

private lemma lam_cell_dichotomy {i : ℕ} (hi : i < 11) (k : Fin 5) {z : ℝ}
    (hz : z ∈ Icc ((gridInt i : ℝ) / gScale) ((gridInt (i + 1) : ℝ) / gScale)) :
    (lamInt k.1 ≤ gridInt i ∧ costaLambda k ≤ z) ∨
      (¬lamInt k.1 ≤ gridInt i ∧ z ≤ costaLambda k) := by
  have hg0 : (0 : ℝ) ≤ gScale := by norm_num [gScale]
  by_cases h : lamInt k.1 ≤ gridInt i
  · have hle : costaLambda k ≤ (gridInt i : ℝ) / gScale := by
      rw [costaLambda_eq_div]; exact div_le_div_of_nonneg_right (by exact_mod_cast h) hg0
    exact Or.inl ⟨h, hle.trans hz.1⟩
  · have h2 := (gridInt_lam_dichotomy ⟨i, hi⟩ k).resolve_left h
    have hle : (gridInt (i + 1) : ℝ) / gScale ≤ costaLambda k := by
      rw [costaLambda_eq_div]; exact div_le_div_of_nonneg_right (by exact_mod_cast h2) hg0
    exact Or.inr ⟨h, hz.2.trans hle⟩

private lemma tau_cell_dichotomy {i : ℕ} (hi : i < 11) (k : Fin 5) {z : ℝ}
    (hz : z ∈ Icc ((gridInt i : ℝ) / gScale) ((gridInt (i + 1) : ℝ) / gScale)) :
    (tauInt k.1 ≤ gridInt i ∧ costaTau k ≤ z) ∨
      (¬tauInt k.1 ≤ gridInt i ∧ z ≤ costaTau k) := by
  have hg0 : (0 : ℝ) ≤ gScale := by norm_num [gScale]
  by_cases h : tauInt k.1 ≤ gridInt i
  · have hle : costaTau k ≤ (gridInt i : ℝ) / gScale := by
      rw [costaTau_eq_div]; exact div_le_div_of_nonneg_right (by exact_mod_cast h) hg0
    exact Or.inl ⟨h, hle.trans hz.1⟩
  · have h2 := (gridInt_tau_dichotomy ⟨i, hi⟩ k).resolve_left h
    have hle : (gridInt (i + 1) : ℝ) / gScale ≤ costaTau k := by
      rw [costaTau_eq_div]; exact div_le_div_of_nonneg_right (by exact_mod_cast h2) hg0
    exact Or.inr ⟨h, hz.2.trans hle⟩

private lemma posPart_sub_lam_eq {i : ℕ} (hi : i < 11) (k : Fin 5) {x : ℝ}
    (hx : x ∈ Icc ((gridInt i : ℝ) / gScale) ((gridInt (i + 1) : ℝ) / gScale)) :
    (x - costaLambda k)⁺ = if lamInt k.1 ≤ gridInt i then x - costaLambda k else 0 := by
  rcases lam_cell_dichotomy hi k hx with ⟨h, hle⟩ | ⟨h, hle⟩
  · rw [ite_eq_left_iff.mpr fun h' ↦ False.elim (h' h), posPart_eq_self.mpr (sub_nonneg.mpr hle)]
  · rw [ite_eq_right_iff.mpr fun h' ↦ False.elim (h h'), posPart_eq_zero.mpr (sub_nonpos.mpr hle)]

private lemma posPart_lam_sub_eq {j : ℕ} (hj : j < 11) (k : Fin 5) {y : ℝ}
    (hy : y ∈ Icc ((gridInt j : ℝ) / gScale) ((gridInt (j + 1) : ℝ) / gScale)) :
    (costaLambda k - y)⁺ = if lamInt k.1 ≤ gridInt j then 0 else costaLambda k - y := by
  rcases lam_cell_dichotomy hj k hy with ⟨h, hle⟩ | ⟨h, hle⟩
  · rw [ite_eq_left_iff.mpr fun h' ↦ False.elim (h' h), posPart_eq_zero.mpr (sub_nonpos.mpr hle)]
  · rw [ite_eq_right_iff.mpr fun h' ↦ False.elim (h h'), posPart_eq_self.mpr (sub_nonneg.mpr hle)]

private lemma posPart_tau_max_eq {j : ℕ} (hj : j < 11) (k : Fin 5) {y : ℝ}
    (hy : y ∈ Icc ((gridInt j : ℝ) / gScale) ((gridInt (j + 1) : ℝ) / gScale)) :
    (costaTau k - max (costaLambda k) y)⁺ =
      if lamInt k.1 ≤ gridInt j then
        (if tauInt k.1 ≤ gridInt j then 0 else costaTau k - y)
      else costaTau k - costaLambda k := by
  rcases lam_cell_dichotomy hj k hy with ⟨hl, hlam⟩ | ⟨hl, hlam⟩
  · rw [ite_eq_left_iff.mpr fun h' ↦ False.elim (h' hl), max_eq_right hlam]
    rcases tau_cell_dichotomy hj k hy with ⟨ht, htau⟩ | ⟨ht, htau⟩
    · rw [ite_eq_left_iff.mpr fun h' ↦ False.elim (h' ht),
        posPart_eq_zero.mpr (sub_nonpos.mpr htau)]
    · rw [ite_eq_right_iff.mpr fun h' ↦ False.elim (ht h'),
        posPart_eq_self.mpr (sub_nonneg.mpr htau)]
  · rw [ite_eq_right_iff.mpr fun h' ↦ False.elim (hl h'), max_eq_left hlam,
      posPart_eq_self.mpr (sub_nonneg.mpr (costaLambda_le_costaTau k))]

private noncomputable def cxTermReal (i j : ℕ) (k : Fin 5) (x y : ℝ) : ℝ :=
  (if lamInt k.1 ≤ gridInt j then 0 else costaLambda k - y) +
    (if lamInt k.1 ≤ gridInt i then (x - costaLambda k) * (1 - y) else 0) +
    (1 - y) * (if lamInt k.1 ≤ gridInt j then
      (if tauInt k.1 ≤ gridInt j then 0 else costaTau k - y)
      else costaTau k - costaLambda k)

private noncomputable def cxReal (i j : ℕ) (x y : ℝ) : ℝ :=
  costaWeight0 * (x * (1 - y)) / 3 +
    ∑ k : Fin 5, ((alphaUp k.1 : ℝ) / (wScale : ℝ)) * cxTermReal i j k x y

private noncomputable def cpTermReal (i : ℕ) (k : Fin 5) (x : ℝ) : ℝ :=
  1 - (if lamInt k.1 ≤ gridInt i then x - costaLambda k else 0) + (costaTau k - costaLambda k)

private noncomputable def cpReal (i : ℕ) (x : ℝ) : ℝ :=
  costaWeight0 / 3 + ∑ k : Fin 5, ((alphaUp k.1 : ℝ) / (wScale : ℝ)) * cpTermReal i k x

private lemma coeffX_le_cxReal {i j : ℕ} (hi : i < 11) (hj : j < 11) {x y : ℝ}
    (hx : x ∈ Icc ((gridInt i : ℝ) / gScale) ((gridInt (i + 1) : ℝ) / gScale))
    (hy : y ∈ Icc ((gridInt j : ℝ) / gScale) ((gridInt (j + 1) : ℝ) / gScale)) :
    coeffX x y ≤ cxReal i j x y := by
  have hy1 : 0 ≤ 1 - y := sub_nonneg.mpr (grid_mem_Icc01 hj hy).2
  rw [coeffX_def, cxReal]
  refine add_le_add le_rfl (Finset.sum_le_sum fun k _ ↦ ?_)
  have h1 := posPart_lam_sub_eq hj k hy; have h2 := posPart_sub_lam_eq hi k hx
  have h3 := posPart_tau_max_eq hj k hy
  have heq : (costaLambda k - y)⁺ + (x - costaLambda k)⁺ * (1 - y) +
      (1 - y) * (costaTau k - max (costaLambda k) y)⁺ = cxTermReal i j k x y := by
    rw [h1, h2, h3, cxTermReal]; split_ifs <;> ring
  have hnonneg : 0 ≤ cxTermReal i j k x y := by
    rw [← heq]; exact add_nonneg (add_nonneg (posPart_nonneg _) (mul_nonneg (posPart_nonneg _) hy1))
      (mul_nonneg hy1 (posPart_nonneg _))
  rw [heq]; exact mul_le_mul_of_nonneg_right (costaWeight_div_denom_le k) hnonneg

private lemma coeffP_le_cpReal {i : ℕ} (hi : i < 11) {x y : ℝ}
    (hx : x ∈ Icc ((gridInt i : ℝ) / gScale) ((gridInt (i + 1) : ℝ) / gScale)) :
    coeffP x y ≤ cpReal i x := by
  have hx01 := grid_mem_Icc01 hi hx
  rw [coeffP_def, cpReal]
  refine add_le_add le_rfl (Finset.sum_le_sum fun k _ ↦ ?_)
  have h2 := posPart_sub_lam_eq hi k hx
  have heq : 1 - (x - costaLambda k)⁺ + (costaTau k - costaLambda k) = cpTermReal i k x := by
    rw [h2, cpTermReal]
  have hnonneg : 0 ≤ cpTermReal i k x := by
    rw [← heq]
    have hle1 : (x - costaLambda k)⁺ ≤ 1 := by
      rw [posPart_def]; exact sup_le (by linarith [hx01.2, costaLambda_nonneg k]) zero_le_one
    linarith [costaLambda_le_costaTau k]
  rw [heq]; exact mul_le_mul_of_nonneg_right (costaWeight_div_denom_le k) hnonneg

private noncomputable def hBar (t : ℕ) (z : ℝ) : ℝ :=
  -((lookupLogTree tangentTree t).1 : ℝ) / (logScale : ℝ) +
    (((lookupLogTree tangentTree t).2 : ℝ) / (logScale : ℝ)) * z

private lemma binEnt_le_hBar {t : ℕ} (ht1 : 1 ≤ t) (ht2 : t ≤ 511) {z : ℝ} (hz : z ∈ Icc 0 1) :
    binEntropyTwo z ≤ hBar t z := by
  have hng : (nGrid : ℝ) ≠ 0 := by norm_num [nGrid]
  have ht01 : ((t : ℝ) / (nGrid : ℝ)) ∈ Ioo 0 1 := by
    have h2 : (t : ℝ) < nGrid := by exact_mod_cast (by dsimp [nGrid]; omega : t < nGrid)
    exact ⟨div_pos (by positivity) (by norm_num [nGrid]),
      (div_lt_one (by norm_num [nGrid])).mpr h2⟩
  have htan := binEntropyTwo_le_tangent ht01 hz
  have hlook := lookupLogTree_tangentTree ht1 ht2
  have htn : t ≤ nGrid := by simp [nGrid]; omega
  have hl : ((lookupLogTree tangentTree t).1 : ℝ) / (logScale : ℝ) ≤
      Real.logb 2 (1 - (t : ℝ) / (nGrid : ℝ)) := by
    rw [hlook]
    have h := certLog2Lower_le (p := nGrid - t) (q := nGrid) (by simp [nGrid]; omega)
      (by simp [nGrid])
    rwa [show 1 - (t : ℝ) / (nGrid : ℝ) = ((nGrid - t : ℕ) : ℝ) / (nGrid : ℝ) from by
      rw [Nat.cast_sub htn]; field_simp [hng]]
  have hs : Real.logb 2 ((1 - (t : ℝ) / (nGrid : ℝ)) / ((t : ℝ) / (nGrid : ℝ))) ≤
      ((lookupLogTree tangentTree t).2 : ℝ) / (logScale : ℝ) := by
    rw [hlook]
    have h := le_certLog2Upper (p := nGrid - t) (q := t) (by simp [nGrid]; omega) (by omega)
    rwa [show (1 - (t : ℝ) / (nGrid : ℝ)) / ((t : ℝ) / (nGrid : ℝ)) =
      ((nGrid - t : ℕ) : ℝ) / (t : ℝ) from by
        rw [Nat.cast_sub htn]; field_simp [hng, (by positivity : (t : ℝ) ≠ 0)]]
  have hmul : z * Real.logb 2 ((1 - (t : ℝ) / (nGrid : ℝ)) / ((t : ℝ) / (nGrid : ℝ))) ≤
      z * (((lookupLogTree tangentTree t).2 : ℝ) / (logScale : ℝ)) :=
    mul_le_mul_of_nonneg_left hs hz.1
  rw [hBar, neg_div]; linarith

private noncomputable def polyBound (i j tx ty tp tq : ℕ) (x y : ℝ) : ℝ :=
  cxReal i j x y * hBar tx x + cxReal j i y x * hBar ty y +
    cpReal i x * hBar tp (x * (1 - y)) + cpReal j y * hBar tq (y * (1 - x)) +
    (costaWeight0 / 3) * (2 - x - y) * ((fhUpInt : ℝ) / (logScale : ℝ)) -
    ((muLoInt : ℝ) / (logScale : ℝ))

private lemma gCombined_le_polyBound {i j tx ty tp tq : ℕ} (hi : i < 11) (hj : j < 11)
    (htx1 : 1 ≤ tx) (htx2 : tx ≤ 511) (hty1 : 1 ≤ ty) (hty2 : ty ≤ 511)
    (htp1 : 1 ≤ tp) (htp2 : tp ≤ 511) (htq1 : 1 ≤ tq) (htq2 : tq ≤ 511)
    {x y : ℝ}
    (hx : x ∈ Icc ((gridInt i : ℝ) / gScale) ((gridInt (i + 1) : ℝ) / gScale))
    (hy : y ∈ Icc ((gridInt j : ℝ) / gScale) ((gridInt (j + 1) : ℝ) / gScale)) :
    gCombined x y - Real.logb 2 muConst ≤ polyBound i j tx ty tp tq x y := by
  have hx01 := grid_mem_Icc01 hi hx; have hy01 := grid_mem_Icc01 hj hy
  have hp01 : x * (1 - y) ∈ Icc (0 : ℝ) 1 :=
    ⟨mul_nonneg hx01.1 (sub_nonneg.mpr hy01.2),
      (mul_le_mul hx01.2 (sub_le_self 1 hy01.1) (sub_nonneg.mpr hy01.2) zero_le_one).trans_eq
        (mul_one 1)⟩
  have hq01 : y * (1 - x) ∈ Icc (0 : ℝ) 1 :=
    ⟨mul_nonneg hy01.1 (sub_nonneg.mpr hx01.2),
      (mul_le_mul hy01.2 (sub_le_self 1 hx01.1) (sub_nonneg.mpr hx01.2) zero_le_one).trans_eq
        (mul_one 1)⟩
  have hx_t := mul_le_mul (coeffX_le_cxReal hi hj hx hy) (binEnt_le_hBar htx1 htx2 hx01)
    (binEntropyTwo_nonneg hx01.1 hx01.2)
    ((coeffX_nonneg hx01 hy01).trans (coeffX_le_cxReal hi hj hx hy))
  have hy_t : coeffY x y * binEntropyTwo y ≤ cxReal j i y x * hBar ty y := by
    rw [coeffY_eq_coeffX_swap]
    exact mul_le_mul (coeffX_le_cxReal hj hi hy hx) (binEnt_le_hBar hty1 hty2 hy01)
      (binEntropyTwo_nonneg hy01.1 hy01.2)
      ((coeffX_nonneg hy01 hx01).trans (coeffX_le_cxReal hj hi hy hx))
  have hp_t := mul_le_mul (coeffP_le_cpReal hi (y := y) hx) (binEnt_le_hBar htp1 htp2 hp01)
    (binEntropyTwo_nonneg hp01.1 hp01.2)
    ((coeffP_nonneg (y := y) hx01).trans (coeffP_le_cpReal hi (y := y) hx))
  have hq_t : coeffQ x y * binEntropyTwo (y * (1 - x)) ≤ cpReal j y * hBar tq (y * (1 - x)) := by
    rw [coeffQ_eq_coeffP_swap]
    exact mul_le_mul (coeffP_le_cpReal hj (y := x) hy) (binEnt_le_hBar htq1 htq2 hq01)
      (binEntropyTwo_nonneg hq01.1 hq01.2)
      ((coeffP_nonneg (y := x) hy01).trans (coeffP_le_cpReal hj (y := x) hy))
  have hfh : fhLog ≤ (fhUpInt : ℝ) / (logScale : ℝ) := by
    rw [fhLog_def, fhUpInt]
    have h := le_certLog2Upper (p := 9) (q := 4) (by norm_num) (by norm_num)
    norm_num at h; exact h
  have hmu : (muLoInt : ℝ) / (logScale : ℝ) ≤ Real.logb 2 muConst := by
    rw [muConst_def, muLoInt]
    have h := certLog2Lower_le (p := 223949) (q := 100000) (by norm_num) (by norm_num)
    norm_num at h; exact h
  have hrem : (costaWeight0 / 3) * (2 - x - y) * fhLog ≤
      (costaWeight0 / 3) * (2 - x - y) * ((fhUpInt : ℝ) / (logScale : ℝ)) :=
    mul_le_mul_of_nonneg_left hfh
      (mul_nonneg (div_nonneg costaWeight0_pos.le (by norm_num)) (by linarith [hx01.2, hy01.2]))
  rw [gCombined_eq_coeff, polyBound]; linarith

private lemma polyBound_bidegree22 (i j tx ty tp tq : ℕ) :
    ∃ c : Fin 3 → Fin 3 → ℝ,
      ∀ x y, polyBound i j tx ty tp tq x y =
        ∑ r : Fin 3, ∑ s : Fin 3, c r s * x ^ (r : ℕ) * y ^ (s : ℕ) := by
  have hcx : ∀ i' j' : ℕ, ∃ a00 a10 a01 a11 a02 : ℝ,
      ∀ x y, cxReal i' j' x y = a00 + a10 * x + a01 * y + a11 * x * y + a02 * y ^ 2 := by
    intro i' j'
    have hterm : ∀ k : Fin 5, ∃ a00 a10 a01 a11 a02 : ℝ,
        ∀ x y, cxTermReal i' j' k x y = a00 + a10 * x + a01 * y + a11 * x * y + a02 * y ^ 2 := by
      intro k
      have h1 : ∃ u0 u1 : ℝ, ∀ y,
          (if lamInt k.1 ≤ gridInt j' then (0 : ℝ) else costaLambda k - y) = u0 + u1 * y := by
        split_ifs <;> [exact ⟨0, 0, fun _ ↦ by ring⟩; exact ⟨costaLambda k, -1, fun _ ↦ by ring⟩]
      have h2 : ∃ v00 v10 v01 v11 : ℝ, ∀ x y,
          (if lamInt k.1 ≤ gridInt i' then (x - costaLambda k) * (1 - y) else (0 : ℝ)) =
            v00 + v10 * x + v01 * y + v11 * x * y := by
        split_ifs <;> [exact ⟨-costaLambda k, 1, costaLambda k, -1, fun _ _ ↦ by ring⟩;
          exact ⟨0, 0, 0, 0, fun _ _ ↦ by ring⟩]
      have h3 : ∃ w0 w1 w2 : ℝ, ∀ y,
          (1 - y) * (if lamInt k.1 ≤ gridInt j' then
            (if tauInt k.1 ≤ gridInt j' then (0 : ℝ) else costaTau k - y)
            else costaTau k - costaLambda k) = w0 + w1 * y + w2 * y ^ 2 := by
        split_ifs
        · exact ⟨0, 0, 0, fun _ ↦ by ring⟩
        · exact ⟨costaTau k, -(1 + costaTau k), 1, fun _ ↦ by ring⟩
        · exact ⟨costaTau k - costaLambda k, -(costaTau k - costaLambda k), 0, fun _ ↦ by ring⟩
      obtain ⟨u0, u1, hu⟩ := h1; obtain ⟨v00, v10, v01, v11, hv⟩ := h2
      obtain ⟨w0, w1, w2, hw⟩ := h3
      refine ⟨u0 + v00 + w0, v10, u1 + v01 + w1, v11, w2, fun x y ↦ ?_⟩
      dsimp only [cxTermReal]; rw [hu y, hv x y, hw y]; ring
    choose a00 a10 a01 a11 a02 ha using hterm
    refine ⟨∑ k : Fin 5, ((alphaUp k.1 : ℝ) / wScale) * a00 k,
      costaWeight0 / 3 + ∑ k : Fin 5, ((alphaUp k.1 : ℝ) / wScale) * a10 k,
      ∑ k : Fin 5, ((alphaUp k.1 : ℝ) / wScale) * a01 k,
      -(costaWeight0 / 3) + ∑ k : Fin 5, ((alphaUp k.1 : ℝ) / wScale) * a11 k,
      ∑ k : Fin 5, ((alphaUp k.1 : ℝ) / wScale) * a02 k, fun x y ↦ ?_⟩
    dsimp only [cxReal]
    simp_rw [ha, mul_add, Finset.sum_add_distrib, ← mul_assoc, ← Finset.sum_mul]; ring
  have hcp : ∀ i' : ℕ, ∃ b0 b1 : ℝ, ∀ x, cpReal i' x = b0 + b1 * x := by
    intro i'
    have hterm : ∀ k : Fin 5, ∃ b0 b1 : ℝ, ∀ x, cpTermReal i' k x = b0 + b1 * x := by
      intro k; dsimp only [cpTermReal]
      split_ifs <;> [exact ⟨1 + costaTau k, -1, fun _ ↦ by ring⟩;
        exact ⟨1 + costaTau k - costaLambda k, 0, fun _ ↦ by ring⟩]
    choose b0 b1 hb using hterm
    refine ⟨costaWeight0 / 3 + ∑ k : Fin 5, ((alphaUp k.1 : ℝ) / wScale) * b0 k,
      ∑ k : Fin 5, ((alphaUp k.1 : ℝ) / wScale) * b1 k, fun x ↦ ?_⟩
    dsimp only [cpReal]
    simp_rw [hb, mul_add, Finset.sum_add_distrib, ← mul_assoc, ← Finset.sum_mul]; ring
  obtain ⟨ax00, ax10, ax01, ax11, ax02, hax⟩ := hcx i j
  obtain ⟨ay00, ay10, ay01, ay11, ay02, hay⟩ := hcx j i
  obtain ⟨px0, px1, hpx⟩ := hcp i; obtain ⟨py0, py1, hpy⟩ := hcp j
  set lx := -((lookupLogTree tangentTree tx).1 : ℝ) / (logScale : ℝ)
  set sx := ((lookupLogTree tangentTree tx).2 : ℝ) / (logScale : ℝ)
  set ly := -((lookupLogTree tangentTree ty).1 : ℝ) / (logScale : ℝ)
  set sy := ((lookupLogTree tangentTree ty).2 : ℝ) / (logScale : ℝ)
  set lp := -((lookupLogTree tangentTree tp).1 : ℝ) / (logScale : ℝ)
  set sp := ((lookupLogTree tangentTree tp).2 : ℝ) / (logScale : ℝ)
  set lq := -((lookupLogTree tangentTree tq).1 : ℝ) / (logScale : ℝ)
  set sq := ((lookupLogTree tangentTree tq).2 : ℝ) / (logScale : ℝ)
  set fc := (costaWeight0 / 3) * ((fhUpInt : ℝ) / (logScale : ℝ))
  set mc := (muLoInt : ℝ) / (logScale : ℝ)
  refine ⟨![
    ![ax00 * lx + ay00 * ly + px0 * lp + py0 * lq + 2 * fc - mc,
      ax01 * lx + ay00 * sy + ay10 * ly + py0 * sq + py1 * lq - fc,
      ax02 * lx + ay10 * sy + py1 * sq],
    ![ax00 * sx + ax10 * lx + ay01 * ly + px0 * sp + px1 * lp - fc,
      ax01 * sx + ax11 * lx + ay01 * sy + ay11 * ly - px0 * sp - py0 * sq,
      ax02 * sx + ay11 * sy - py1 * sq],
    ![ax10 * sx + ay02 * ly + px1 * sp, ax11 * sx + ay02 * sy - px1 * sp, 0]], fun x y ↦ ?_⟩
  rw [polyBound, hax, hay, hpx, hpy]
  simp only [hBar, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    Fin.val_zero, Fin.val_one, Fin.val_two]
  ring

private lemma gScale_ne : (gScale : ℝ) ≠ 0 := by norm_num [gScale]
private lemma wScale_ne : (wScale : ℝ) ≠ 0 := by norm_num [wScale]
private lemma cw0_eq : costaWeight0 = (62269 : ℝ) / (gScale : ℝ) := by
  norm_num [costaWeight0_def, gScale]

private lemma cxTermReal_eq_int (i j : ℕ) (k : Fin 5) (X Y d : ℤ) (hd : (d : ℝ) ≠ 0) :
    cxTermReal i j k ((X : ℝ) / (gScale * d)) ((Y : ℝ) / (gScale * d)) =
      (cxTermInt i j k.1 X Y d : ℝ) / (((gScale : ℝ) * d) ^ 2) := by
  have hg := gScale_ne; have hD : (gScale : ℝ) * (d : ℝ) ≠ 0 := mul_ne_zero hg hd
  simp only [cxTermReal, cxTermInt, costaLambda_eq_div, costaTau_eq_div]
  split_ifs <;> push_cast <;> field_simp [hg, hd, hD] <;> ring

private lemma cxReal_eq_int (i j : ℕ) (X Y d : ℤ) (hd : (d : ℝ) ≠ 0) :
    cxReal i j ((X : ℝ) / (gScale * d)) ((Y : ℝ) / (gScale * d)) =
      (cxInt i j X Y d : ℝ) / (3 * (gScale : ℝ) * wScale * ((gScale : ℝ) * d) ^ 2) := by
  have hg := gScale_ne; have hw := wScale_ne
  have hD : (gScale : ℝ) * (d : ℝ) ≠ 0 := mul_ne_zero hg hd
  rw [cxReal, Fin.sum_univ_five]; simp_rw [cxTermReal_eq_int i j _ X Y d hd, cw0_eq]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two]
  have h3 : (3 : Fin 5).1 = 3 := (by rfl); have h4 : (4 : Fin 5).1 = 4 := by rfl
  rw [h3, h4]; push_cast [cxInt]; field_simp [hg, hw, hd, hD]

private lemma cpTermReal_eq_int (i : ℕ) (k : Fin 5) (X d : ℤ) (hd : (d : ℝ) ≠ 0) :
    cpTermReal i k ((X : ℝ) / (gScale * d)) =
      (cpTermInt i k.1 X d : ℝ) / ((gScale : ℝ) * d) := by
  have hg := gScale_ne; have hD : (gScale : ℝ) * (d : ℝ) ≠ 0 := mul_ne_zero hg hd
  simp only [cpTermReal, cpTermInt, costaLambda_eq_div, costaTau_eq_div]
  split_ifs <;> push_cast <;> field_simp [hg, hd, hD]; ring

private lemma cpReal_eq_int (i : ℕ) (X d : ℤ) (hd : (d : ℝ) ≠ 0) :
    cpReal i ((X : ℝ) / (gScale * d)) =
      (cpInt i X d : ℝ) / (3 * (gScale : ℝ) * wScale * ((gScale : ℝ) * d)) := by
  have hg := gScale_ne; have hw := wScale_ne
  have hD : (gScale : ℝ) * (d : ℝ) ≠ 0 := mul_ne_zero hg hd
  rw [cpReal, Fin.sum_univ_five]; simp_rw [cpTermReal_eq_int i _ X d hd, cw0_eq]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two]
  have h3 : (3 : Fin 5).1 = 3 := (by rfl); have h4 : (4 : Fin 5).1 = 4 := by rfl
  rw [h3, h4]; push_cast [cpInt]; field_simp [hg, hw, hd, hD]

private lemma polyBound_eq_evalScaledP (i j : ℕ) (d : ℤ) (hd : (d : ℝ) ≠ 0)
    (tx ty tp tq : ℕ) (X Y : ℤ) :
    polyBound i j tx ty tp tq ((X : ℝ) / (gScale * d)) ((Y : ℝ) / (gScale * d)) =
      (evalScaledP i j d tx ty tp tq X Y : ℝ) /
        (3 * (gScale : ℝ) * wScale * (logScale : ℝ) * ((gScale : ℝ) * d) ^ 3) := by
  have hg := gScale_ne; have hw := wScale_ne
  have hls : (logScale : ℝ) ≠ 0 := (Nat.cast_pos.mpr logScale_pos).ne'
  have hD : (gScale : ℝ) * (d : ℝ) ≠ 0 := mul_ne_zero hg hd
  rw [polyBound, cxReal_eq_int i j X Y d hd, cxReal_eq_int j i Y X d hd,
    cpReal_eq_int i X d hd, cpReal_eq_int j Y d hd, cw0_eq]
  simp only [hBar, evalScaledP]; push_cast; field_simp [hg, hw, hls, hd, hD]; ring

private lemma rect_bounds_of_grid {i : ℕ} (hi : i < 11) {A B d : ℤ} (hd : 0 < d)
    (hA : gridInt i * d ≤ A) (hB : B ≤ gridInt (i + 1) * d) : 0 ≤ A ∧ B ≤ gScale * d :=
  ⟨(mul_nonneg (gridInt_nonneg ⟨i, by omega⟩) hd.le).trans hA,
   hB.trans (mul_le_mul_of_nonneg_right (gridInt_le_gScale ⟨i + 1, by omega⟩) hd.le)⟩

private lemma grid_subcell_mem {k : ℕ} {L U d : ℤ} {z : ℝ} (hd : 0 < d)
    (hL : gridInt k * d ≤ L) (hU : U ≤ gridInt (k + 1) * d)
    (hz : z ∈ Icc ((L : ℝ) / (gScale * d)) ((U : ℝ) / (gScale * d))) :
    z ∈ Icc ((gridInt k : ℝ) / gScale) ((gridInt (k + 1) : ℝ) / gScale) := by
  have hdR : (0 : ℝ) < d := Int.cast_pos.mpr hd
  have hgR : (0 : ℝ) < gScale := by norm_num [gScale]
  have hg0 : (0 : ℤ) ≤ gScale := by decide
  refine ⟨le_trans ?_ hz.1, hz.2.trans ?_⟩
  · rw [div_le_div_iff₀ hgR (mul_pos hgR hdR)]
    exact_mod_cast le_of_eq_of_le (by ring) (mul_le_mul_of_nonneg_right hL hg0)
  · rw [div_le_div_iff₀ (mul_pos hgR hdR) hgR]
    exact_mod_cast le_of_le_of_eq (mul_le_mul_of_nonneg_right hU hg0) (by ring)

private lemma isExcluded_sound {A B C E d : ℤ} (hd : 0 < d) (hA : 0 ≤ A) (hB : B ≤ gScale * d)
    (hC : 0 ≤ C) (hE : E ≤ gScale * d) (hex : isExcluded A B C E d = true) {x y : ℝ}
    (hx : x ∈ Icc ((A : ℝ) / (gScale * d)) ((B : ℝ) / (gScale * d)))
    (hy : y ∈ Icc ((C : ℝ) / (gScale * d)) ((E : ℝ) / (gScale * d))) :
    (x, y) ∉ marginalDomain muConst := by
  intro hmem; rw [mem_marginalDomain, muConst_def] at hmem
  have hdR : (0 : ℝ) < d := Int.cast_pos.mpr hd
  have hgR : (0 : ℝ) < gScale := by norm_num [gScale]
  have hD_pos : (0 : ℝ) < (gScale : ℝ) * d := mul_pos hgR hdR
  have hhalf : ((50000 * d : ℤ) : ℝ) / ((gScale : ℝ) * d) = 1 / 2 := by
    push_cast; norm_num [gScale]; field_simp [hdR.ne']; norm_num
  have hleft : ∀ {L U : ℤ} {z : ℝ}, U ≤ gScale * d →
      z ∈ Icc ((L : ℝ) / (gScale * d)) ((U : ℝ) / (gScale * d)) → U ≤ 50000 * d →
      ((gScale * d - U : ℤ) : ℝ) / ((gScale : ℝ) * d) ≤ max z (1 - z) ∧
        0 ≤ ((gScale * d - U : ℤ) : ℝ) / ((gScale : ℝ) * d) := by
    intro L U z hU hz hm
    have hle : z ≤ 1 / 2 := hz.2.trans (by
      rw [← hhalf]; exact div_le_div_of_nonneg_right (by exact_mod_cast hm) hD_pos.le)
    refine ⟨?_, div_nonneg (by exact_mod_cast (sub_nonneg.mpr hU)) hD_pos.le⟩
    rw [max_eq_right (by linarith)]; push_cast; rw [sub_div, div_self hD_pos.ne']; linarith [hz.2]
  have hright : ∀ {L U : ℤ} {z : ℝ}, 0 ≤ L →
      z ∈ Icc ((L : ℝ) / (gScale * d)) ((U : ℝ) / (gScale * d)) → 50000 * d ≤ L →
      (L : ℝ) / ((gScale : ℝ) * d) ≤ max z (1 - z) ∧ 0 ≤ (L : ℝ) / ((gScale : ℝ) * d) := by
    intro L U z hL hz hm
    have hge : 1 / 2 ≤ z := le_trans (by
      rw [← hhalf]; exact div_le_div_of_nonneg_right (by exact_mod_cast hm) hD_pos.le) hz.1
    refine ⟨?_, div_nonneg (by exact_mod_cast hL) hD_pos.le⟩
    rw [max_eq_left (by linarith)]; exact hz.1
  have finish : ∀ mx my : ℤ, 0 ≤ (mx : ℝ) / ((gScale : ℝ) * d) →
      0 ≤ (my : ℝ) / ((gScale : ℝ) * d) → (mx : ℝ) / ((gScale : ℝ) * d) ≤ max x (1 - x) →
      (my : ℝ) / ((gScale : ℝ) * d) ≤ max y (1 - y) →
      223949 * mx * my > 100000 * (gScale * d) * (gScale * d) → False := by
    intro mx my hmx0 hmy0 hmx hmy hgt
    have hprod := (mul_le_mul hmx hmy hmy0 (hmx0.trans hmx)).trans hmem.2.2
    have hlt : (100000 : ℝ) / 223949 <
        ((mx : ℝ) / ((gScale : ℝ) * d)) * ((my : ℝ) / ((gScale : ℝ) * d)) := by
      have hgtR : (100000 : ℝ) * ((gScale : ℝ) * d) * ((gScale : ℝ) * d) <
          223949 * (mx : ℝ) * (my : ℝ) := by exact_mod_cast hgt
      rw [div_mul_div_comm, div_lt_div_iff₀ (by norm_num) (mul_pos hD_pos hD_pos)]; linarith
    norm_num at hprod; linarith
  dsimp only [isExcluded] at hex
  by_cases cB : B ≤ 50000 * d <;> simp only [cB, ↓reduceIte] at hex
  · by_cases cE : E ≤ 50000 * d <;> simp only [cE, ↓reduceIte] at hex
    · exact finish _ _ (hleft hB hx cB).2 (hleft hE hy cE).2 (hleft hB hx cB).1
        (hleft hE hy cE).1 (decide_eq_true_eq.mp hex)
    · by_cases cC : 50000 * d ≤ C <;> simp only [cC, ↓reduceIte] at hex
      · exact finish _ _ (hleft hB hx cB).2 (hright hC hy cC).2 (hleft hB hx cB).1
          (hright hC hy cC).1 (decide_eq_true_eq.mp hex)
      · exact Bool.false_ne_true hex
  · by_cases cA : 50000 * d ≤ A <;> simp only [cA, ↓reduceIte] at hex
    · by_cases cE : E ≤ 50000 * d <;> simp only [cE, ↓reduceIte] at hex
      · exact finish _ _ (hright hA hx cA).2 (hleft hE hy cE).2 (hright hA hx cA).1
          (hleft hE hy cE).1 (decide_eq_true_eq.mp hex)
      · by_cases cC : 50000 * d ≤ C <;> simp only [cC, ↓reduceIte] at hex
        · exact finish _ _ (hright hA hx cA).2 (hright hC hy cC).2 (hright hA hx cA).1
            (hright hC hy cC).1 (decide_eq_true_eq.mp hex)
        · exact Bool.false_ne_true hex
    · exact Bool.false_ne_true hex

private lemma grid3_vec_eq (A B d : ℤ) :
    ![((A : ℝ) / (gScale * d)), (((A : ℝ) / (gScale * d) + (B : ℝ) / (gScale * d)) / 2),
      ((B : ℝ) / (gScale * d))] =
      fun r : Fin 3 ↦ (coordInt3 A B r : ℝ) / ((gScale : ℝ) * (2 * d : ℤ)) := by
  have hg := gScale_ne
  ext r; fin_cases r
  · change (A : ℝ) / (gScale * d) = ((2 * A : ℤ) : ℝ) / ((gScale : ℝ) * ((2 * d : ℤ) : ℝ))
    push_cast; field_simp [hg]
  · change ((A : ℝ) / (gScale * d) + (B : ℝ) / (gScale * d)) / 2 =
      ((A + B : ℤ) : ℝ) / ((gScale : ℝ) * ((2 * d : ℤ) : ℝ))
    push_cast; field_simp [hg]
  · change (B : ℝ) / (gScale * d) = ((2 * B : ℤ) : ℝ) / ((gScale : ℝ) * ((2 * d : ℤ) : ℝ))
    push_cast; field_simp [hg]

private lemma checkBernstein_sound {i j : ℕ} (hi : i < 11) (hj : j < 11)
    {A B C E d : ℤ} (hd : 0 < d)
    (hIx : gridInt i * d ≤ A ∧ B ≤ gridInt (i + 1) * d)
    (hIy : gridInt j * d ≤ C ∧ E ≤ gridInt (j + 1) * d)
    (hb : checkBernstein i j A B C E d = true) {x y : ℝ}
    (hx : x ∈ Icc ((A : ℝ) / (gScale * d)) ((B : ℝ) / (gScale * d)))
    (hy : y ∈ Icc ((C : ℝ) / (gScale * d)) ((E : ℝ) / (gScale * d))) :
    gCombined x y ≤ Real.logb 2 muConst := by
  set d2 := 2 * d
  have hd2_pos : 0 < d2 := by omega
  have hd2R : (d2 : ℝ) ≠ 0 := (Int.cast_pos.mpr hd2_pos).ne'
  have hden_pos : 0 < 3 * (gScale : ℝ) * wScale * (logScale : ℝ) * ((gScale : ℝ) * d2) ^ 3 := by
    have : (0 : ℝ) < d2 := Int.cast_pos.mpr hd2_pos
    have : (0 : ℝ) < gScale := by norm_num [gScale]
    have : (0 : ℝ) < wScale := by norm_num [wScale]
    have : (0 : ℝ) < logScale := Nat.cast_pos.mpr logScale_pos; positivity
  set tx := snapNat (A + B) (gScale * d2); set ty := snapNat (C + E) (gScale * d2)
  set tp := snapNat ((A + B) * (gScale * d2 - (C + E))) ((gScale * d2) * (gScale * d2))
  set tq := snapNat ((C + E) * (gScale * d2 - (A + B))) ((gScale * d2) * (gScale * d2))
  have htx := snapNat_bounds (A + B) (gScale * d2); have hty := snapNat_bounds (C + E) (gScale * d2)
  have htp := snapNat_bounds ((A + B) * (gScale * d2 - (C + E))) ((gScale * d2) * (gScale * d2))
  have htq := snapNat_bounds ((C + E) * (gScale * d2 - (A + B))) ((gScale * d2) * (gScale * d2))
  have hP_nonpos : polyBound i j tx ty tp tq x y ≤ 0 := by
    refine bidegree22_nonpos_of_bernstein (polyBound_bidegree22 i j tx ty tp tq)
      (a := (A : ℝ) / (gScale * d)) (b := (B : ℝ) / (gScale * d))
      (c0 := (C : ℝ) / (gScale * d)) (e0 := (E : ℝ) / (gScale * d)) ?_ hx hy
    rw [grid3_vec_eq A B d, grid3_vec_eq C E d]; intro r s
    have hBInt : (bernValInt i j A B C E d r s : ℝ) ≤ 0 := by
      exact_mod_cast bernValInt_le_zero_of_checkBernstein hb r s
    have hsum_eq : ∑ a : Fin 3, ∑ b : Fin 3, bernMat r a * bernMat s b *
          polyBound i j tx ty tp tq ((coordInt3 A B a : ℝ) / ((gScale : ℝ) * d2))
            ((coordInt3 C E b : ℝ) / ((gScale : ℝ) * d2)) =
          (bernValInt i j A B C E d r s : ℝ) /
            (3 * (gScale : ℝ) * wScale * (logScale : ℝ) * ((gScale : ℝ) * d2) ^ 3) := by
      simp_rw [polyBound_eq_evalScaledP i j d2 hd2R tx ty tp tq]
      dsimp only [bernValInt]
      have hmat : ∀ u v : Fin 3, bernMat u v = (bernMatInt u v : ℝ) := fun u v ↦ by
        fin_cases u <;> fin_cases v <;> norm_num [bernMat, bernMatInt]
      simp_rw [hmat, ← mul_div_assoc, ← Finset.sum_div]; push_cast; rfl
    rw [hsum_eq]; exact div_nonpos_of_nonpos_of_nonneg hBInt hden_pos.le
  have hg := gCombined_le_polyBound hi hj htx.1 htx.2 hty.1 hty.2 htp.1 htp.2 htq.1 htq.2
    (grid_subcell_mem hd hIx.1 hIx.2 hx) (grid_subcell_mem hd hIy.1 hIy.2 hy)
  linarith

private lemma checkRect_sound (fuel : ℕ) {i j : ℕ} (hi : i < 11) (hj : j < 11) :
    ∀ {A B C E d : ℤ}, 0 < d →
      gridInt i * d ≤ A → B ≤ gridInt (i + 1) * d →
      gridInt j * d ≤ C → E ≤ gridInt (j + 1) * d →
      checkRect i j A B C E d fuel = true →
      ∀ {x y : ℝ}, (x, y) ∈ marginalDomain muConst →
        x ∈ Icc ((A : ℝ) / (gScale * d)) ((B : ℝ) / (gScale * d)) →
        y ∈ Icc ((C : ℝ) / (gScale * d)) ((E : ℝ) / (gScale * d)) →
        gCombined x y ≤ Real.logb 2 muConst := by
  induction fuel with
  | zero =>
    intro A B C E d hd hA1 hB1 hC1 hE1 hchk x y hmem hx hy
    obtain ⟨hA0, hB0⟩ := rect_bounds_of_grid hi hd hA1 hB1
    obtain ⟨hC0, hE0⟩ := rect_bounds_of_grid hj hd hC1 hE1
    rcases Bool.or_eq_true _ _ |>.mp hchk with hex | hb
    · exact False.elim (isExcluded_sound hd hA0 hB0 hC0 hE0 hex hx hy hmem)
    · exact checkBernstein_sound hi hj hd ⟨hA1, hB1⟩ ⟨hC1, hE1⟩ hb hx hy
  | succ fuel ih =>
    intro A B C E d hd hA1 hB1 hC1 hE1 hchk x y hmem hx hy
    obtain ⟨hA0, hB0⟩ := rect_bounds_of_grid hi hd hA1 hB1
    obtain ⟨hC0, hE0⟩ := rect_bounds_of_grid hj hd hC1 hE1
    dsimp only [checkRect] at hchk
    by_cases hex : isExcluded A B C E d = true
    · exact False.elim (isExcluded_sound hd hA0 hB0 hC0 hE0 hex hx hy hmem)
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hex] at hchk
    by_cases hb : checkBernstein i j A B C E d = true
    · exact checkBernstein_sound hi hj hd ⟨hA1, hB1⟩ ⟨hC1, hE1⟩ hb hx hy
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hb] at hchk
    have hd2 : 0 < 2 * d := by omega
    have hD_eq : ∀ u : ℤ, ((2 * u : ℤ) : ℝ) / ((gScale : ℝ) * ((2 * d : ℤ) : ℝ)) =
        (u : ℝ) / ((gScale : ℝ) * d) := fun u ↦ by
      have hg := gScale_ne; have hdR : (d : ℝ) ≠ 0 := (Int.cast_pos.mpr hd).ne'
      push_cast; field_simp [hg, hdR]
    have hgR : (0 : ℝ) < (gScale : ℝ) * d := mul_pos (by norm_num [gScale]) (Int.cast_pos.mpr hd)
    have hx2L : ((2 * A : ℤ) : ℝ) / ((gScale : ℝ) * ((2 * d : ℤ) : ℝ)) ≤ x := hD_eq A ▸ hx.1
    have hx2R : x ≤ ((2 * B : ℤ) : ℝ) / ((gScale : ℝ) * ((2 * d : ℤ) : ℝ)) := hD_eq B ▸ hx.2
    have hy2L : ((2 * C : ℤ) : ℝ) / ((gScale : ℝ) * ((2 * d : ℤ) : ℝ)) ≤ y := hD_eq C ▸ hy.1
    have hy2R : y ≤ ((2 * E : ℤ) : ℝ) / ((gScale : ℝ) * ((2 * d : ℤ) : ℝ)) := hD_eq E ▸ hy.2
    split_ifs at hchk with hsplit
    · rcases Bool.and_eq_true _ _ |>.mp hchk with ⟨hl, hr⟩
      have hAB : A ≤ B := by exact_mod_cast (div_le_div_iff_of_pos_right hgR).mp (hx.1.trans hx.2)
      rcases le_total x ((A + B : ℤ) / ((gScale : ℝ) * ((2 * d : ℤ) : ℝ))) with hxm | hxm
      · exact ih hd2 (by nlinarith) (by nlinarith) (by nlinarith) (by nlinarith) hl hmem
          ⟨hx2L, hxm⟩ ⟨hy2L, hy2R⟩
      · exact ih hd2 (by nlinarith) (by nlinarith) (by nlinarith) (by nlinarith) hr hmem
          ⟨hxm, hx2R⟩ ⟨hy2L, hy2R⟩
    · rcases Bool.and_eq_true _ _ |>.mp hchk with ⟨hl, hr⟩
      have hCE : C ≤ E := by exact_mod_cast (div_le_div_iff_of_pos_right hgR).mp (hy.1.trans hy.2)
      rcases le_total y ((C + E : ℤ) / ((gScale : ℝ) * ((2 * d : ℤ) : ℝ))) with hym | hym
      · exact ih hd2 (by nlinarith) (by nlinarith) (by nlinarith) (by nlinarith) hl hmem
          ⟨hx2L, hx2R⟩ ⟨hy2L, hym⟩
      · exact ih hd2 (by nlinarith) (by nlinarith) (by nlinarith) (by nlinarith) hr hmem
          ⟨hx2L, hx2R⟩ ⟨hym, hy2R⟩

private lemma exists_grid_cell (n : ℕ) (hn : n ≤ 11) (hn0 : 0 < n) (t : ℝ)
    (ht0 : (gridInt 0 : ℝ) / gScale ≤ t) (ht1 : t ≤ (gridInt n : ℝ) / gScale) :
    ∃ i : ℕ, i < n ∧ t ∈ Icc ((gridInt i : ℝ) / gScale) ((gridInt (i + 1) : ℝ) / gScale) := by
  induction n with
  | zero => omega
  | succ k ih =>
    rcases eq_or_lt_of_le (Nat.zero_le k) with rfl | hk0
    · exact ⟨0, by omega, ht0, ht1⟩
    · rcases le_total t ((gridInt k : ℝ) / gScale) with htk | hkt
      · obtain ⟨i, hik, hmem⟩ := ih (by omega) hk0 htk; exact ⟨i, by omega, hmem⟩
      · exact ⟨k, by omega, hkt, ht1⟩

private lemma gCombined_le_of_le {x y : ℝ} (hxy : (x, y) ∈ marginalDomain muConst) (hle : x ≤ y) :
    gCombined x y ≤ Real.logb 2 muConst := by
  rcases (mem_marginalDomain.mp hxy) with ⟨hx01, hy01, _⟩
  have h0 : (gridInt 0 : ℝ) / gScale = 0 := by norm_num [gridInt, gScale]
  have h11 : (gridInt 11 : ℝ) / gScale = 1 := by norm_num [gridInt, gScale]
  obtain ⟨i, hi, hxi⟩ := exists_grid_cell 11 le_rfl (by omega) x
    (by linarith [hx01.1, h0]) (by linarith [hx01.2, h11])
  obtain ⟨j, hj, hyj⟩ := exists_grid_cell 11 le_rfl (by omega) y
    (by linarith [hy01.1, h0]) (by linarith [hy01.2, h11])
  have h1D : ∀ a : ℤ, (a : ℝ) / ((gScale : ℝ) * ((1 : ℤ) : ℝ)) = (a : ℝ) / gScale := fun a ↦ by
    push_cast; rw [mul_one]
  by_cases hij : i ≤ j
  · exact checkRect_sound 15 hi hj (by norm_num) (by rw [mul_one]) (by rw [mul_one])
      (by rw [mul_one]) (by rw [mul_one]) (checkRect_of_checkAllCells hi hj hij) hxy
      ⟨by rw [h1D]; exact hxi.1, by rw [h1D]; exact hxi.2⟩
      ⟨by rw [h1D]; exact hyj.1, by rw [h1D]; exact hyj.2⟩
  · have hj_lt : j + 1 ≤ i := by omega
    have hmono : ∀ a b : Fin 12, a.1 ≤ b.1 → gridInt a.1 ≤ gridInt b.1 := by decide
    have hgj_le_gi : (gridInt (j + 1) : ℝ) / gScale ≤ (gridInt i : ℝ) / gScale :=
      div_le_div_of_nonneg_right
        (by exact_mod_cast hmono ⟨j + 1, by omega⟩ ⟨i, by omega⟩ hj_lt) (by norm_num [gScale])
    have heq : x = y := le_antisymm hle (hyj.2.trans (hgj_le_gi.trans hxi.1))
    have hyi : y ∈ Icc ((gridInt i : ℝ) / gScale) ((gridInt (i + 1) : ℝ) / gScale) := by
      rwa [← heq]
    exact checkRect_sound 15 hi hi (by norm_num) (by rw [mul_one]) (by rw [mul_one])
      (by rw [mul_one]) (by rw [mul_one]) (checkRect_of_checkAllCells hi hi le_rfl) hxy
      ⟨by rw [h1D]; exact hxi.1, by rw [h1D]; exact hxi.2⟩
      ⟨by rw [h1D]; exact hyi.1, by rw [h1D]; exact hyi.2⟩

/-- Pointwise bound `gCombined x y ≤ Real.logb 2 muConst` for every pair `(x, y)` in
`marginalDomain muConst`. -/
theorem gCombined_le_logb_muConst {x y : ℝ} (hxy : (x, y) ∈ marginalDomain muConst) :
    gCombined x y ≤ Real.logb 2 muConst := by
  rcases le_total x y with hle | hle
  · exact gCombined_le_of_le hxy hle
  · rw [gCombined_symm]; exact gCombined_le_of_le (swap_mem_marginalDomain hxy) hle

end SubdivisionVerifier

end Papers.arxiv_2610_03851

end
