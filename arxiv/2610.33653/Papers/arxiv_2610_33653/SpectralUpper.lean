module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad Javaheri, "A new arrangement
   inequality (revised and extended version)", arXiv:2610.33653 (v1),
   https://arxiv.org/abs/2610.33653. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Fourier.ZMod
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_2610_33653.Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Finiteness, Second Variation, and the Spectral Upper Bound

This module formalizes Section 4 of Mohammad Javaheri, "A new arrangement inequality (revised and
extended version)" (`arXiv:2610.33653v1`), establishing the discrete Fourier Parseval identities on
`ZMod n`, the spectral upper bound `N(a, b) ≤ N^*(a, b)` via second-order Taylor analysis around
the constant vector, the duplication descent `(k + 1) → k` showing finiteness `N(a, b) < ∞` for
`a + b ≠ 1`, concrete examples (`N(1, 1) ≤ 8`, `N(0, b) = 1`), and the triangle criterion for
`N^*(a, b) ≥ 4`.

## Main declarations

- `Papers.«arxiv-2610.33653».dftCoeff`, `Papers.«arxiv-2610.33653».parseval_sq`,
  `Papers.«arxiv-2610.33653».parseval_shift`: unnormalized discrete Fourier transform and Parseval
  identities on `ZMod n`.
- `Papers.«arxiv-2610.33653».sum_mul_shift_le_cos`, `Papers.«arxiv-2610.33653».sum_cos_eq_zero`,
  `Papers.«arxiv-2610.33653».sum_cos_mul_shift_eq`: sharp spectral inequality for cyclic shifts of
  zero-sum vectors.
- `Papers.«arxiv-2610.33653».starCond_anti`,
  `Papers.«arxiv-2610.33653».natCast_le_thresholdNStar_iff`: antitonicity and threshold equivalence
  for `starCond` and `thresholdNStar`.
- `Papers.«arxiv-2610.33653».not_holdsFor_of_threshold_lt`,
  `Papers.«arxiv-2610.33653».thresholdN_le_thresholdNStar`,
  `Papers.«arxiv-2610.33653».strict_local_max_of_lt_threshold`: second-variation upper bound and
  local maximality.
- `Papers.«arxiv-2610.33653».holdsFor_of_holdsFor_succ`,
  `Papers.«arxiv-2610.33653».thresholdN_lt_top_of_add_ne_one`,
  `Papers.«arxiv-2610.33653».holdsFor_iff_natCast_le_thresholdN`: duplication descent and
  finiteness for `a + b ≠ 1`.
- `Papers.«arxiv-2610.33653».thresholdN_one_one_le_eight`,
  `Papers.«arxiv-2610.33653».not_holdsFor_one_one_of_nine_le`,
  `Papers.«arxiv-2610.33653».thresholdN_zero_left`,
  `Papers.«arxiv-2610.33653».thresholdN_zero_right`,
  `Papers.«arxiv-2610.33653».le_max_one_div_of_holdsFor`: explicit examples and asymptotic bound.
- `Papers.«arxiv-2610.33653».four_le_thresholdNStar_iff`,
  `Papers.«arxiv-2610.33653».four_le_thresholdNStar_of_inTriangleRegion`: triangle criterion for
  `4 ≤ N^*(a, b)`.

## Source correspondence

From `arrangement_revised.tex` (`arXiv:2610.33653v1`):
- Section 4 (`\label{prop:finite}`): `holdsFor_of_holdsFor_succ`, `thresholdN_lt_top_of_add_ne_one`,
  `holdsFor_iff_natCast_le_thresholdN`.
- Section 1 & 4 (`\label{thm:upper}`, `\label{eq:quadform}`): `dftCoeff`, `parseval_sq`,
  `parseval_shift`, `sum_mul_shift_le_cos`, `not_holdsFor_of_threshold_lt`,
  `thresholdN_le_thresholdNStar`, `strict_local_max_of_lt_threshold`.
- Section 4 (`\label{cor:examples}`): `thresholdN_one_one_le_eight`,
  `not_holdsFor_one_one_of_nine_le`, `thresholdN_zero_left`, `thresholdN_zero_right`,
  `le_max_one_div_of_holdsFor`.
- Section 4 (`\label{lem:sqrt-triangle}`): `four_le_thresholdNStar_iff`,
  `four_le_thresholdNStar_of_inTriangleRegion`.

-/

@[expose] public section

namespace Papers.arxiv_2610_33653

/-! ### Discrete Fourier Parseval identities on `ZMod n` -/

/-- The unnormalized discrete Fourier coefficient `∑ j, stdAddChar (-(j * k)) * w j` on `ZMod n`.
-/
noncomputable def dftCoeff {n : ℕ} [NeZero n] (w : ZMod n → ℝ) (k : ZMod n) : ℂ :=
  ∑ j : ZMod n, ZMod.stdAddChar (-(j * k)) * (w j : ℂ)

lemma dftCoeff_def {n : ℕ} [NeZero n] (w : ZMod n → ℝ) (k : ZMod n) :
    dftCoeff w k = ∑ j : ZMod n, ZMod.stdAddChar (-(j * k)) * (w j : ℂ) := rfl

lemma dftCoeff_zero {n : ℕ} [NeZero n] (w : ZMod n → ℝ) :
    dftCoeff w 0 = ∑ j : ZMod n, (w j : ℂ) := by
  simp [dftCoeff_def]

private lemma conj_stdAddChar {n : ℕ} [NeZero n] (x : ZMod n) :
    starRingEnd ℂ (ZMod.stdAddChar x) = ZMod.stdAddChar (-x) := by
  rw [ZMod.stdAddChar_apply, ← Complex.inv_eq_conj (Circle.norm_coe _),
    ← Circle.coe_inv, ← AddChar.map_neg_eq_inv, ← ZMod.stdAddChar_apply]

private lemma stdAddChar_natCast_eq {n : ℕ} [NeZero n] (m : ℕ) :
    (ZMod.stdAddChar (m : ZMod n) : ℂ) =
      Complex.exp (((2 * Real.pi * (m : ℝ) / n : ℝ) : ℂ) * Complex.I) := by
  rw [← Int.cast_natCast m, ZMod.stdAddChar_coe]
  congr 1; push_cast; ring

private lemma stdAddChar_natCast_re {n : ℕ} [NeZero n] (m : ℕ) :
    (ZMod.stdAddChar (m : ZMod n) : ℂ).re = Real.cos (2 * Real.pi * (m : ℝ) / n) := by
  rw [stdAddChar_natCast_eq, Complex.exp_ofReal_mul_I_re]

private lemma stdAddChar_natCast_im {n : ℕ} [NeZero n] (m : ℕ) :
    (ZMod.stdAddChar (m : ZMod n) : ℂ).im = Real.sin (2 * Real.pi * (m : ℝ) / n) := by
  rw [stdAddChar_natCast_eq, Complex.exp_ofReal_mul_I_im]

private lemma sum_stdAddChar_mul {n : ℕ} [NeZero n] (d : ZMod n) :
    ∑ k : ZMod n, ZMod.stdAddChar (d * k) = if d = 0 then (n : ℂ) else 0 := by
  simp_rw [mul_comm d]
  simpa [ZMod.card] using AddChar.sum_mulShift d (ZMod.isPrimitive_stdAddChar n)

private lemma sum_stdAddChar_mul_norm_dftCoeff_sq {n : ℕ} [NeZero n]
    (w : ZMod n → ℝ) (s : ZMod n) :
    ∑ k : ZMod n, ZMod.stdAddChar (s * k) * ((‖dftCoeff w k‖ ^ 2 : ℝ) : ℂ) =
      (n : ℂ) * ∑ r : ZMod n, ((w r * w (r - s) : ℝ) : ℂ) := by
  have hnorm : ∀ z : ℂ, ((‖z‖ ^ 2 : ℝ) : ℂ) = z * starRingEnd ℂ z := fun z ↦ by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  simp_rw [hnorm, dftCoeff_def, map_sum, map_mul, conj_stdAddChar, Complex.conj_ofReal, neg_neg]
  calc ∑ k : ZMod n, ZMod.stdAddChar (s * k) *
        ((∑ r : ZMod n, ZMod.stdAddChar (-(r * k)) * (w r : ℂ)) *
          ∑ t : ZMod n, ZMod.stdAddChar (t * k) * (w t : ℂ))
      = ∑ k : ZMod n, ∑ r : ZMod n, ∑ t : ZMod n,
          ((w r * w t : ℝ) : ℂ) * ZMod.stdAddChar ((s - r + t) * k) := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        simp_rw [Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun t _ ↦ ?_
        rw [show (s - r + t) * k = s * k + -(r * k) + t * k by ring,
          AddChar.map_add_eq_mul, AddChar.map_add_eq_mul]; push_cast; ring
    _ = ∑ r : ZMod n, ∑ t : ZMod n, ((w r * w t : ℝ) : ℂ) *
          ∑ k : ZMod n, ZMod.stdAddChar ((s - r + t) * k) := by
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun t _ ↦ (Finset.mul_sum _ _ _).symm
    _ = (n : ℂ) * ∑ r : ZMod n, ((w r * w (r - s) : ℝ) : ℂ) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [Finset.sum_eq_single (r - s) (fun t _ ht ↦ ?_) (fun h ↦ absurd (Finset.mem_univ _) h)]
        · rw [show s - r + (r - s) = 0 by ring, sum_stdAddChar_mul]; simp [mul_comm]
        · rw [sum_stdAddChar_mul]
          simp [show s - r + t ≠ 0 from fun h ↦ ht (eq_of_sub_eq_zero (by rw [← h]; ring))]

/-- Discrete Parseval identity for `L²` norms on `ZMod n`. -/
theorem parseval_sq {n : ℕ} [NeZero n] (w : ZMod n → ℝ) :
    (n : ℝ) * ∑ r : ZMod n, w r ^ 2 = ∑ k : ZMod n, ‖dftCoeff w k‖ ^ 2 := by
  have h := congrArg Complex.re (sum_stdAddChar_mul_norm_dftCoeff_sq w 0)
  simp only [zero_mul, AddChar.map_zero_eq_one, one_mul, sub_zero, ← sq, Complex.re_sum,
    Complex.ofReal_re, Complex.natCast_re, Complex.mul_re, Complex.natCast_im] at h
  exact h.symm

/-- Discrete Parseval identity for the unit cyclic shift `r ↦ r + 1` on `ZMod n`. -/
theorem parseval_shift {n : ℕ} [NeZero n] (w : ZMod n → ℝ) :
    (n : ℝ) * ∑ r : ZMod n, w r * w (r + 1) =
      ∑ k : ZMod n, Real.cos (2 * Real.pi * (k.val : ℝ) / n) * ‖dftCoeff w k‖ ^ 2 := by
  have h := congrArg Complex.re (sum_stdAddChar_mul_norm_dftCoeff_sq w 1)
  simp only [one_mul, Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    mul_zero, sub_zero, Complex.natCast_re, Complex.natCast_im, zero_mul] at h
  have hshift : ∑ r : ZMod n, w r * w (r - 1) = ∑ r : ZMod n, w r * w (r + 1) :=
    (Equiv.sum_comp (Equiv.addRight (1 : ZMod n)) (fun r ↦ w r * w (r - 1))).symm.trans
      (Finset.sum_congr rfl fun r _ ↦ by
        change w (r + 1) * w (r + 1 - 1) = _; rw [add_sub_cancel_right, mul_comm])
  rw [hshift] at h; rw [← h]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  congr 1; rw [← stdAddChar_natCast_re, ZMod.natCast_zmod_val]

private lemma finEquiv_apply_eq_natCast {n : ℕ} [NeZero n] (i : Fin n) :
    ZMod.finEquiv n i = (i.val : ZMod n) := by
  apply ZMod.val_injective n
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne n)
  rw [ZMod.val_natCast_of_lt i.isLt]; rfl

private lemma finEquiv_symm_add_one {n : ℕ} [NeZero n] (i : Fin n) :
    (ZMod.finEquiv n).symm (ZMod.finEquiv n i + 1) = cycNext i := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne n)
  exact Fin.ext (by simp [cycNext_val, Fin.val_add])

private lemma cos_two_pi_mul_div_le {n m : ℕ} (hm1 : 1 ≤ m) (hm2 : 2 * m ≤ n) :
    Real.cos (2 * Real.pi * (m : ℝ) / n) ≤ Real.cos (2 * Real.pi / n) := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  refine Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) ?_ ?_
  · have hle : (2 * m : ℝ) ≤ n := by exact_mod_cast hm2
    rw [div_le_iff₀ hn_pos]; nlinarith [Real.pi_pos]
  · have hm : (1 : ℝ) ≤ m := by exact_mod_cast hm1
    rw [div_le_div_iff_of_pos_right hn_pos]; nlinarith [Real.pi_pos]

/-- Spectral bound for the cyclic shift inner product of a zero-sum vector:
`∑ w_i w_{i+1} ≤ cos (2π / n) ∑ w_i^2` for `n ≥ 2`. -/
theorem sum_mul_shift_le_cos {n : ℕ} (hn : 2 ≤ n) (w : Fin n → ℝ)
    (hw : ∑ i : Fin n, w i = 0) :
    ∑ i : Fin n, w i * w (cycNext i) ≤ Real.cos (2 * Real.pi / n) * ∑ i : Fin n, w i ^ 2 := by
  have hn0 : NeZero n := ⟨by omega⟩
  let wZ : ZMod n → ℝ := fun r ↦ w ((ZMod.finEquiv n).symm r)
  have hsum0 : ∑ r : ZMod n, wZ r = 0 :=
    (Equiv.sum_comp (ZMod.finEquiv n).symm.toEquiv w).trans hw
  have hsq : ∑ r : ZMod n, wZ r ^ 2 = ∑ i : Fin n, w i ^ 2 :=
    Equiv.sum_comp (ZMod.finEquiv n).symm.toEquiv (fun i ↦ w i ^ 2)
  have hshift : ∑ r : ZMod n, wZ r * wZ (r + 1) = ∑ i : Fin n, w i * w (cycNext i) :=
    (Equiv.sum_comp (ZMod.finEquiv n).toEquiv (fun r ↦ wZ r * wZ (r + 1))).symm.trans
      (Finset.sum_congr rfl fun i _ ↦ by
        change w ((ZMod.finEquiv n).symm (ZMod.finEquiv n i)) *
          w ((ZMod.finEquiv n).symm (ZMod.finEquiv n i + 1)) = _
        rw [RingEquiv.symm_apply_apply, finEquiv_symm_add_one])
  have hdft0 : dftCoeff wZ 0 = 0 := by
    rw [dftCoeff_zero]
    have hre : (∑ j : ZMod n, (wZ j : ℂ)) = ((∑ j : ZMod n, wZ j : ℝ) : ℂ) := by push_cast; rfl
    rw [hre, hsum0, Complex.ofReal_zero]
  have hcos_le : ∀ k : ZMod n, k ≠ 0 →
      Real.cos (2 * Real.pi * (k.val : ℝ) / n) ≤ Real.cos (2 * Real.pi / n) := by
    intro k hk
    have hk_pos : 1 ≤ k.val :=
      Nat.succ_le_of_lt (Nat.pos_of_ne_zero (mt (ZMod.val_eq_zero k).mp hk))
    have hk_lt : k.val < n := ZMod.val_lt k
    by_cases hhalf : 2 * k.val ≤ n
    · exact cos_two_pi_mul_div_le hk_pos hhalf
    · push Not at hhalf
      set m : ℕ := n - k.val
      rw [show 2 * Real.pi * (k.val : ℝ) / n = 2 * Real.pi - 2 * Real.pi * (m : ℝ) / n by
        rw [show (m : ℝ) = (n : ℝ) - (k.val : ℝ) by rw [Nat.cast_sub hk_lt.le]]; field_simp; ring,
        Real.cos_two_pi_sub]
      exact cos_two_pi_mul_div_le (by omega) (by omega)
  have hspec : ∑ k : ZMod n, Real.cos (2 * Real.pi * (k.val : ℝ) / n) * ‖dftCoeff wZ k‖ ^ 2 ≤
      Real.cos (2 * Real.pi / n) * ∑ k : ZMod n, ‖dftCoeff wZ k‖ ^ 2 := by
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun k _ ↦ ?_
    by_cases hk : k = 0
    · simp [hk, hdft0]
    · exact mul_le_mul_of_nonneg_right (hcos_le k hk) (sq_nonneg _)
  rw [← parseval_shift wZ, ← parseval_sq wZ, hshift, hsq, mul_left_comm (Real.cos _)] at hspec
  exact le_of_mul_le_mul_left hspec (Nat.cast_pos.mpr (by omega))

/-- The cosine mode `i ↦ cos (2π i / n)` has zero sum on `Fin n` for `n ≥ 2`. -/
theorem sum_cos_eq_zero {n : ℕ} (hn : 2 ≤ n) :
    ∑ i : Fin n, Real.cos (2 * Real.pi * (i.val : ℝ) / n) = 0 := by
  have hn0 : NeZero n := ⟨by omega⟩
  have h1 : (1 : ZMod n) ≠ 0 := fun h ↦ by
    have hv := congrArg ZMod.val h
    rw [← Nat.cast_one, ZMod.val_natCast_of_lt (by omega : 1 < n), ZMod.val_zero] at hv
    exact Nat.one_ne_zero hv
  have hre := congrArg Complex.re (sum_stdAddChar_mul (1 : ZMod n))
  simp only [one_mul, h1, ↓reduceIte, Complex.re_sum, Complex.zero_re] at hre
  rw [← hre]
  exact (Finset.sum_congr rfl fun i _ ↦ by
    change _ = (ZMod.stdAddChar (ZMod.finEquiv n i) : ℂ).re
    rw [finEquiv_apply_eq_natCast, stdAddChar_natCast_re]).trans
    (Equiv.sum_comp (ZMod.finEquiv n).toEquiv (fun k ↦ (ZMod.stdAddChar k : ℂ).re))

/-- Equality holds in `sum_mul_shift_le_cos` for the fundamental cosine mode `cos (2π i / n)`. -/
theorem sum_cos_mul_shift_eq {n : ℕ} (hn : 2 ≤ n) :
    ∑ i : Fin n, Real.cos (2 * Real.pi * (i.val : ℝ) / n) *
        Real.cos (2 * Real.pi * ((cycNext i).val : ℝ) / n) =
      Real.cos (2 * Real.pi / n) *
        ∑ i : Fin n, Real.cos (2 * Real.pi * (i.val : ℝ) / n) ^ 2 := by
  have hn0 : NeZero n := ⟨by omega⟩
  have hsin_sum : ∑ i : Fin n, Real.sin (2 * (2 * Real.pi * (i.val : ℝ) / n)) = 0 := by
    have him := congrArg Complex.im (sum_stdAddChar_mul (2 : ZMod n))
    rw [Complex.im_sum, show (if (2 : ZMod n) = 0 then (n : ℂ) else 0).im = 0 by
      split_ifs <;> simp] at him
    rw [← him]
    refine (Finset.sum_congr rfl fun i _ ↦ ?_).trans
      (Equiv.sum_comp (ZMod.finEquiv n).toEquiv (fun k ↦ (ZMod.stdAddChar (2 * k) : ℂ).im))
    change _ = (ZMod.stdAddChar (2 * ZMod.finEquiv n i) : ℂ).im
    rw [finEquiv_apply_eq_natCast,
      show (2 : ZMod n) * (i.val : ZMod n) = ((2 * i.val : ℕ) : ZMod n) by push_cast; rfl,
      stdAddChar_natCast_im]
    congr 1; push_cast; ring
  have hnext : ∀ i : Fin n, Real.cos (2 * Real.pi * ((cycNext i).val : ℝ) / n) =
      Real.cos (2 * Real.pi * (i.val : ℝ) / n + 2 * Real.pi / n) := fun i ↦ by
    rw [cycNext_val]
    by_cases hi : i.val + 1 < n
    · rw [Nat.mod_eq_of_lt hi]; congr 1; push_cast; ring
    · have hi_eq : i.val + 1 = n := by omega
      have harg : 2 * Real.pi * (i.val : ℝ) / n + 2 * Real.pi / n = 2 * Real.pi := by
        have hi_r : (i.val : ℝ) + 1 = n := by exact_mod_cast hi_eq
        have hn_ne : (n : ℝ) ≠ 0 := by positivity
        field_simp; linarith
      rw [hi_eq, Nat.mod_self, Nat.cast_zero, mul_zero, zero_div, harg,
        Real.cos_zero, Real.cos_two_pi]
  calc ∑ i : Fin n, Real.cos (2 * Real.pi * (i.val : ℝ) / n) *
          Real.cos (2 * Real.pi * ((cycNext i).val : ℝ) / n)
      = ∑ i : Fin n, (Real.cos (2 * Real.pi / n) *
            Real.cos (2 * Real.pi * (i.val : ℝ) / n) ^ 2 -
          Real.sin (2 * Real.pi / n) / 2 *
            Real.sin (2 * (2 * Real.pi * (i.val : ℝ) / n))) :=
        Finset.sum_congr rfl fun i _ ↦ by rw [hnext i, Real.cos_add, Real.sin_two_mul]; ring
    _ = Real.cos (2 * Real.pi / n) *
          ∑ i : Fin n, Real.cos (2 * Real.pi * (i.val : ℝ) / n) ^ 2 := by
        rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hsin_sum, mul_zero,
          sub_zero]

private lemma sum_cos_sq_pos {n : ℕ} (hn : 2 ≤ n) :
    0 < ∑ i : Fin n, Real.cos (2 * Real.pi * (i.val : ℝ) / n) ^ 2 := by
  have hle := Finset.single_le_sum
    (fun i _ ↦ sq_nonneg (Real.cos (2 * Real.pi * (i.val : ℝ) / n)))
    (Finset.mem_univ (⟨0, by omega⟩ : Fin n))
  simp only [Nat.cast_zero, mul_zero, zero_div, Real.cos_zero, one_pow] at hle
  linarith

/-! ### Monotonicity of `starCond` and characterization of `thresholdNStar` -/

private lemma sin_pi_div_anti {m n : ℕ} (hm : 2 ≤ m) (hmn : m ≤ n) :
    0 ≤ Real.sin (Real.pi / n) ∧ Real.sin (Real.pi / n) ≤ Real.sin (Real.pi / m) := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  refine ⟨Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (div_le_self Real.pi_pos.le hn1),
    Real.sin_le_sin_of_le_of_le_pi_div_two
      (by linarith [Real.pi_pos, show (0 : ℝ) ≤ Real.pi / n by positivity])
      (div_le_div_of_nonneg_left Real.pi_pos.le zero_lt_two (by exact_mod_cast hm))
      (div_le_div_of_nonneg_left Real.pi_pos.le (by positivity) (by exact_mod_cast hmn))⟩

private lemma sin_pi_div_sq_le {n : ℕ} (hn : 1 ≤ n) :
    Real.sin (Real.pi / n) ^ 2 ≤ (Real.pi / n) ^ 2 := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hnn : 0 ≤ Real.sin (Real.pi / n) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (div_le_self Real.pi_pos.le hn1)
  exact pow_le_pow_left₀ hnn (Real.sin_le (by positivity)) 2

/-- `starCond a b` is antitone on `{n | 1 ≤ n}` because `sin (π / n)` decreases in `n ≥ 2`. -/
lemma starCond_anti {a b : ℝ} {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) (hn : starCond a b n) :
    starCond a b m := by
  rcases eq_or_lt_of_le hm with rfl | hm2
  · exact starCond_one a b
  · rw [starCond_def] at hn ⊢
    rcases hn with rfl | ⟨_, hbound⟩
    · omega
    · refine Or.inr ⟨hm2, hbound.trans ?_⟩
      have hsin_pos : 0 < Real.sin (Real.pi / n) := Real.sin_pos_of_pos_of_lt_pi (by positivity)
        (div_lt_self Real.pi_pos (by exact_mod_cast (by omega : 1 < n)))
      have hab_nonneg : 0 ≤ 8 * a * b := by
        have hsin2 : 0 < Real.sin (Real.pi / n) ^ 2 := sq_pos_of_pos hsin_pos
        nlinarith [sq_nonneg (a + b - 1)]
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ hsin_pos.le (sin_pi_div_anti hm2 hmn).2 2) hab_nonneg

private lemma natCast_le_sSup_iff_of_anti {P : ℕ → Prop}
    (hanti : ∀ ⦃m n : ℕ⦄, 1 ≤ m → m ≤ n → P n → P m) {n : ℕ} (hn : 1 ≤ n) :
    (n : ℕ∞) ≤ sSup ((Nat.cast : ℕ → ℕ∞) '' {k : ℕ | P k}) ↔ P n := by
  constructor
  · intro hle; by_contra hPn
    have hlt : ∀ k : ℕ, P k → k < n := fun k hk ↦ by
      by_contra hnk; push Not at hnk; exact hPn (hanti hn hnk hk)
    have hsup_le : sSup ((Nat.cast : ℕ → ℕ∞) '' {k : ℕ | P k}) ≤ ((n - 1 : ℕ) : ℕ∞) :=
      sSup_le (Set.forall_mem_image.2 fun k hk ↦
        Nat.cast_le.mpr (Nat.le_sub_one_of_lt (hlt k hk)))
    have hn_le : n ≤ n - 1 := Nat.cast_le.mp (hle.trans hsup_le)
    omega
  · intro hPn; exact le_sSup ⟨n, hPn, rfl⟩

/-- For `1 ≤ n`, `n ≤ N^*(a, b)` holds if and only if `starCond a b n`. -/
lemma natCast_le_thresholdNStar_iff {a b : ℝ} {n : ℕ} (hn : 1 ≤ n) :
    (n : ℕ∞) ≤ thresholdNStar a b ↔ starCond a b n := by
  rw [thresholdNStar_def]
  exact natCast_le_sSup_iff_of_anti (fun _ _ hm hmn h ↦ starCond_anti hm hmn h) hn

/-- Whenever `a + b ≠ 1`, the spectral upper bound `N^*(a, b)` is finite. -/
theorem thresholdNStar_lt_top_of_add_ne_one {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a + b ≠ 1) : thresholdNStar a b < ⊤ := by
  have hpos : 0 < (a + b - 1) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hab)
  obtain ⟨N, hN⟩ := exists_nat_gt (Real.sqrt (8 * a * b * Real.pi ^ 2 / (a + b - 1) ^ 2) + 2)
  have hN2 : 2 ≤ N := by
    exact_mod_cast (by linarith [Real.sqrt_nonneg (8 * a * b * Real.pi ^ 2 / (a + b - 1) ^ 2)] :
      (2 : ℝ) < N).le
  have hN_sq : 8 * a * b * Real.pi ^ 2 / (a + b - 1) ^ 2 < (N : ℝ) ^ 2 := by
    have hlt : Real.sqrt (8 * a * b * Real.pi ^ 2 / (a + b - 1) ^ 2) < (N : ℝ) := by linarith
    simpa [Real.sq_sqrt (by positivity : 0 ≤ 8 * a * b * Real.pi ^ 2 / (a + b - 1) ^ 2)] using
      pow_lt_pow_left₀ hlt (Real.sqrt_nonneg _) two_ne_zero
  have hfail : ¬ starCond a b N := by
    rw [starCond_def]; rintro (rfl | ⟨_, hcond⟩)
    · omega
    · have hN_pos : (0 : ℝ) < N := by positivity
      have h1 : (a + b - 1) ^ 2 ≤ 8 * a * b * (Real.pi / N) ^ 2 :=
        hcond.trans (mul_le_mul_of_nonneg_left (sin_pi_div_sq_le (by omega)) (by positivity))
      have hmul := (div_lt_iff₀ hpos).mp hN_sq
      have h3 : 8 * a * b * (Real.pi / N) ^ 2 < (a + b - 1) ^ 2 := by
        rw [div_pow, ← mul_div_assoc, div_lt_iff₀ (sq_pos_of_pos hN_pos)]; linarith
      linarith
  have hlt : thresholdNStar a b < (N : ℕ∞) := by
    rw [lt_iff_not_ge, natCast_le_thresholdNStar_iff (by omega)]; exact hfail
  exact lt_of_lt_of_le hlt le_top

/-! ### Second-variation analysis and upper bound -/

private lemma abs_le_of_deriv_bd {f f' : ℝ → ℝ} {r C : ℝ} (hr : 0 ≤ r) (hC : 0 ≤ C)
    (h0 : f 0 = 0) (hd : ∀ x ∈ Set.Icc (-r) r, HasDerivAt f (f' x) x)
    (hbd : ∀ x ∈ Set.Icc (-r) r, |f' x| ≤ C) :
    ∀ x ∈ Set.Icc (-r) r, |f x| ≤ C * r := by
  intro x hx
  have hmv := (convex_Icc (-r) r).norm_image_sub_le_of_norm_deriv_le
    (fun y hy ↦ (hd y hy).differentiableAt)
    (fun y hy ↦ by rw [(hd y hy).deriv, Real.norm_eq_abs]; exact hbd y hy)
    ⟨neg_nonpos.mpr hr, hr⟩ hx
  rw [h0, sub_zero, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs] at hmv
  exact hmv.trans (mul_le_mul_of_nonneg_left (abs_le.mpr hx) hC)

private lemma rpow_one_add_le_const (s : ℝ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t : ℝ, |t| ≤ 1 / 2 → (1 + t) ^ s ≤ M := by
  refine ⟨(1 / 2 : ℝ) ^ s + (3 / 2 : ℝ) ^ s, by positivity, fun t ht ↦ ?_⟩
  rcases abs_le.mp ht with ⟨h1, h2⟩
  rcases le_total 0 s with hs | hs
  · have hle := Real.rpow_le_rpow (by linarith) (by linarith : 1 + t ≤ 3 / 2) hs
    linarith [Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) s]
  · have hle := Real.rpow_le_rpow_of_nonpos (by norm_num : (0 : ℝ) < 1 / 2)
      (by linarith : (1 / 2 : ℝ) ≤ 1 + t) hs
    linarith [Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 2) s]

private lemma hasDerivAt_one_add_rpow (p x : ℝ) (hx : 1 + x ≠ 0) :
    HasDerivAt (fun y : ℝ ↦ (1 + y) ^ p) (p * (1 + x) ^ (p - 1)) x := by
  simpa using ((hasDerivAt_id' x).const_add 1).rpow_const (p := p) (Or.inl hx)

private lemma rpow_one_add_taylor (s : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {r t : ℝ}, r ≤ 1 / 2 → |t| ≤ r →
      |(1 + t) ^ s - (1 + s * t + s * (s - 1) / 2 * t ^ 2)| ≤ C * r * t ^ 2 := by
  obtain ⟨M0, hM0, hB0⟩ := rpow_one_add_le_const (s - 3)
  let M : ℝ := |s * (s - 1) * (s - 2)| * M0
  refine ⟨M, by positivity, fun {r t} hr1 htr ↦ ?_⟩
  let R₀ : ℝ → ℝ := fun x ↦ (1 + x) ^ s - (1 + s * x + s * (s - 1) / 2 * x ^ 2)
  let R₁ : ℝ → ℝ := fun x ↦ s * (1 + x) ^ (s - 1) - (s + s * (s - 1) * x)
  let R₂ : ℝ → ℝ := fun x ↦ s * (s - 1) * (1 + x) ^ (s - 2) - s * (s - 1)
  let R₃ : ℝ → ℝ := fun x ↦ s * (s - 1) * (s - 2) * (1 + x) ^ (s - 3)
  have ht_half : |t| ≤ 1 / 2 := htr.trans hr1
  have hne : ∀ x : ℝ, |x| ≤ 1 / 2 → 1 + x ≠ 0 := fun x hx ↦ by linarith [(abs_le.mp hx).1]
  have hd0 : ∀ x : ℝ, |x| ≤ 1 / 2 → HasDerivAt R₀ (R₁ x) x := fun x hx ↦
    ((hasDerivAt_one_add_rpow s x (hne x hx)).sub (((hasDerivAt_const x 1).add
      ((hasDerivAt_id' x).const_mul s)).add (((hasDerivAt_id' x).pow 2).const_mul
        (s * (s - 1) / 2)))).congr_deriv (by ring)
  have hd1 : ∀ x : ℝ, |x| ≤ 1 / 2 → HasDerivAt R₁ (R₂ x) x := fun x hx ↦
    (((hasDerivAt_one_add_rpow (s - 1) x (hne x hx)).const_mul s).sub
      ((hasDerivAt_const x s).add ((hasDerivAt_id' x).const_mul (s * (s - 1))))).congr_deriv
      (by rw [show s - 1 - 1 = s - 2 by ring]; ring)
  have hd2 : ∀ x : ℝ, |x| ≤ 1 / 2 → HasDerivAt R₂ (R₃ x) x := fun x hx ↦
    (((hasDerivAt_one_add_rpow (s - 2) x (hne x hx)).const_mul (s * (s - 1))).sub
      (hasDerivAt_const x (s * (s - 1)))).congr_deriv
      (by rw [show s - 2 - 1 = s - 3 by ring]; ring)
  have hR3_bd : ∀ x : ℝ, |x| ≤ 1 / 2 → |R₃ x| ≤ M := fun x hx ↦ by
    have hnn : 0 ≤ (1 + x) ^ (s - 3) := Real.rpow_nonneg (by linarith [(abs_le.mp hx).1]) _
    simpa [R₃, M, abs_mul, abs_of_nonneg hnn] using
      mul_le_mul_of_nonneg_left (hB0 x hx) (abs_nonneg (s * (s - 1) * (s - 2)))
  have hsub : ∀ x ∈ Set.Icc (-|t|) |t|, |x| ≤ 1 / 2 := fun _ hx ↦ (abs_le.mpr hx).trans ht_half
  have hR2_bd := abs_le_of_deriv_bd (abs_nonneg t) (by positivity) (by simp [R₂])
    (fun x hx ↦ hd2 x (hsub x hx)) (fun x hx ↦ hR3_bd x (hsub x hx))
  have hR1_bd := abs_le_of_deriv_bd (abs_nonneg t) (by positivity) (by simp [R₁])
    (fun x hx ↦ hd1 x (hsub x hx)) hR2_bd
  have hR0_bd := abs_le_of_deriv_bd (abs_nonneg t) (by positivity) (by simp [R₀])
    (fun x hx ↦ hd0 x (hsub x hx)) hR1_bd t (abs_le.mp le_rfl)
  have hM : 0 ≤ M := by positivity
  calc |R₀ t| ≤ M * |t| * |t| * |t| := hR0_bd
    _ = M * |t| * t ^ 2 := by rw [← sq_abs t]; ring
    _ ≤ M * r * t ^ 2 := by gcongr

private lemma cyclicSum_one_add_approx (a b : ℝ) (n : ℕ) :
    ∃ K1 : ℝ, 0 ≤ K1 ∧ ∀ r : ℝ, 0 ≤ r → r ≤ 1 / 2 →
      ∀ w : Fin n → ℝ, (∑ i, w i = 0) → (∀ i, |w i| ≤ r) →
        |cyclicSum a b (fun i ↦ 1 + w i) - ((n : ℝ) +
          (a * (a - 1) / 2 + b * (b - 1) / 2) * (∑ i, w i ^ 2) +
          a * b * ∑ i, w i * w (cycNext i))| ≤ K1 * r * (∑ i, w i ^ 2) := by
  obtain ⟨Ca, hCa, hTa⟩ := rpow_one_add_taylor a
  obtain ⟨Cb, hCb, hTb⟩ := rpow_one_add_taylor b
  obtain ⟨Mb, hMb, hBb⟩ := rpow_one_add_le_const b
  let Ba : ℝ := 1 + |a| + |a * (a - 1)| / 2
  let c1 : ℝ := a * (b * (b - 1) / 2)
  let c2 : ℝ := b * (a * (a - 1) / 2)
  let c3 : ℝ := a * (a - 1) / 2 * (b * (b - 1) / 2)
  refine ⟨|c1| + |c2| + |c3| + Ca * Mb + Ba * Cb, by positivity, fun r hr0 hr1 w hw0 hwr ↦ ?_⟩
  have hBa : 0 ≤ Ba := by positivity
  have hr1' : r ≤ 1 := by linarith
  have hW2_shift : ∑ i : Fin n, w (cycNext i) ^ 2 = ∑ i : Fin n, w i ^ 2 :=
    sum_cycNext (fun i ↦ w i ^ 2)
  let Ra : Fin n → ℝ := fun i ↦ (1 + w i) ^ a - (1 + a * w i + a * (a - 1) / 2 * w i ^ 2)
  let Rb : Fin n → ℝ := fun i ↦ (1 + w i) ^ b - (1 + b * w i + b * (b - 1) / 2 * w i ^ 2)
  let Pa : Fin n → ℝ := fun i ↦ a * w i + a * (a - 1) / 2 * w i ^ 2
  have hPa_bd : ∀ i, |1 + Pa i| ≤ Ba := fun i ↦ by
    have hwi : |w i| ≤ 1 := (hwr i).trans hr1'
    have hwi2 : |w i ^ 2| ≤ 1 := by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) hwi
    calc |1 + Pa i| ≤ |1| + |Pa i| := abs_add_le _ _
      _ ≤ |1| + (|a| * |w i| + |a * (a - 1)| / 2 * |w i ^ 2|) := by
          gcongr
          exact (abs_add_le _ _).trans (by simp [abs_mul, abs_div])
      _ ≤ Ba := by rw [abs_one]; simp only [Ba]; nlinarith [abs_nonneg a, abs_nonneg (a * (a - 1))]
  have hwb_bd : ∀ i, |(1 + w i) ^ b| ≤ Mb := fun i ↦ by
    rw [abs_of_nonneg (Real.rpow_nonneg (by linarith [(abs_le.mp ((hwr i).trans hr1)).1]) b)]
    exact hBb (w i) ((hwr i).trans hr1)
  let errTerm : Fin n → ℝ := fun i ↦
    (1 + w i) ^ a * (1 + w (cycNext i)) ^ b -
      (1 + a * w i + b * w (cycNext i) + a * (a - 1) / 2 * w i ^ 2 +
        b * (b - 1) / 2 * w (cycNext i) ^ 2 + a * b * (w i * w (cycNext i)))
  have herrTerm_bd : ∀ i, |errTerm i| ≤
      (|c1| * r * w (cycNext i) ^ 2 + |c2| * r * w i ^ 2 + |c3| * r * w i ^ 2) +
      (Ca * Mb * r * w i ^ 2 + Ba * Cb * r * w (cycNext i) ^ 2) := fun i ↦ by
    rw [show errTerm i = c1 * (w i * w (cycNext i) ^ 2) + c2 * (w i ^ 2 * w (cycNext i)) +
        c3 * (w i ^ 2 * w (cycNext i) ^ 2) +
        (Ra i * (1 + w (cycNext i)) ^ b + (1 + Pa i) * Rb (cycNext i)) by
      simp only [errTerm, c1, c2, c3, Ra, Rb, Pa]; ring]
    have h1 : |c1 * (w i * w (cycNext i) ^ 2)| ≤ |c1| * r * w (cycNext i) ^ 2 := by
      rw [abs_mul c1, abs_mul (w i), abs_sq]
      have hle : |w i| * w (cycNext i) ^ 2 ≤ r * w (cycNext i) ^ 2 :=
        mul_le_mul_of_nonneg_right (hwr i) (sq_nonneg _)
      exact (mul_le_mul_of_nonneg_left hle (abs_nonneg c1)).trans_eq (by ring)
    have h2 : |c2 * (w i ^ 2 * w (cycNext i))| ≤ |c2| * r * w i ^ 2 := by
      rw [abs_mul c2, abs_mul (w i ^ 2), abs_sq]
      have hle : w i ^ 2 * |w (cycNext i)| ≤ w i ^ 2 * r :=
        mul_le_mul_of_nonneg_left (hwr (cycNext i)) (sq_nonneg _)
      exact (mul_le_mul_of_nonneg_left hle (abs_nonneg c2)).trans_eq (by ring)
    have h3 : |c3 * (w i ^ 2 * w (cycNext i) ^ 2)| ≤ |c3| * r * w i ^ 2 := by
      rw [abs_mul c3, abs_mul (w i ^ 2), abs_sq, abs_sq]
      have hsq : w (cycNext i) ^ 2 ≤ r := by nlinarith [abs_le.mp (hwr (cycNext i)), hr0, hr1']
      have hle : w i ^ 2 * w (cycNext i) ^ 2 ≤ w i ^ 2 * r :=
        mul_le_mul_of_nonneg_left hsq (sq_nonneg _)
      exact (mul_le_mul_of_nonneg_left hle (abs_nonneg c3)).trans_eq (by ring)
    have h4 : |Ra i * (1 + w (cycNext i)) ^ b| ≤ Ca * Mb * r * w i ^ 2 := by
      rw [abs_mul]
      exact (mul_le_mul (hTa hr1 (hwr i)) (hwb_bd (cycNext i)) (abs_nonneg _)
        (by positivity)).trans_eq (by ring)
    have h5 : |(1 + Pa i) * Rb (cycNext i)| ≤ Ba * Cb * r * w (cycNext i) ^ 2 := by
      rw [abs_mul]
      exact (mul_le_mul (hPa_bd i) (hTb hr1 (hwr (cycNext i))) (abs_nonneg _) hBa).trans_eq
        (by ring)
    have ht1 := (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add h1 h2)) h3)
    exact (abs_add_le _ _).trans (add_le_add ht1 ((abs_add_le _ _).trans (add_le_add h4 h5)))
  have hw_next : ∑ i : Fin n, w (cycNext i) = 0 := (sum_cycNext w).trans hw0
  rw [show cyclicSum a b (fun i ↦ 1 + w i) - ((n : ℝ) +
      (a * (a - 1) / 2 + b * (b - 1) / 2) * (∑ i, w i ^ 2) +
      a * b * ∑ i, w i * w (cycNext i)) = ∑ i : Fin n, errTerm i by
    simp only [cyclicSum_def, errTerm, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
      ← Finset.mul_sum, hw0, hw_next, mul_zero, add_zero, hW2_shift]; ring]
  calc |∑ i : Fin n, errTerm i| ≤ ∑ i : Fin n, |errTerm i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : Fin n, ((|c1| * r * w (cycNext i) ^ 2 + |c2| * r * w i ^ 2 +
          |c3| * r * w i ^ 2) + (Ca * Mb * r * w i ^ 2 + Ba * Cb * r * w (cycNext i) ^ 2)) :=
        Finset.sum_le_sum fun i _ ↦ herrTerm_bd i
    _ = (|c1| + |c2| + |c3| + Ca * Mb + Ba * Cb) * r * (∑ i, w i ^ 2) := by
        simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hW2_shift]; ring

private lemma sum_rpow_one_add_sq_approx (c : ℝ) (n : ℕ) :
    ∃ K2 : ℝ, 0 ≤ K2 ∧ ∀ r : ℝ, 0 ≤ r → r ≤ 1 / 2 →
      ∀ w : Fin n → ℝ, (∑ i, w i = 0) → (∀ i, |w i| ≤ r) →
        |(∑ i : Fin n, (1 + w i) ^ c) ^ 2 -
          ((n : ℝ) ^ 2 + (n : ℝ) * (c * (c - 1)) * (∑ i, w i ^ 2))| ≤
          K2 * r * (∑ i, w i ^ 2) := by
  obtain ⟨Cc, hCc, hTc⟩ := rpow_one_add_taylor c
  refine ⟨2 * (n : ℝ) * Cc + (|c * (c - 1) / 2| + Cc) ^ 2 * (n : ℝ), by positivity,
    fun r hr0 hr1 w hw0 hwr ↦ ?_⟩
  let W2 : ℝ := ∑ i : Fin n, w i ^ 2
  have hW2_nonneg : 0 ≤ W2 := Finset.sum_nonneg fun i _ ↦ sq_nonneg _
  have hr1' : r ≤ 1 := by linarith
  let Rc : Fin n → ℝ := fun i ↦ (1 + w i) ^ c - (1 + c * w i + c * (c - 1) / 2 * w i ^ 2)
  let Δ : ℝ := c * (c - 1) / 2 * W2 + ∑ i : Fin n, Rc i
  have hc_sum : ∑ i : Fin n, (1 + w i) ^ c = (n : ℝ) + Δ := by
    have hpt : ∀ i, (1 + w i) ^ c = 1 + c * w i + c * (c - 1) / 2 * w i ^ 2 + Rc i := fun i ↦ by
      simp only [Rc]; ring
    simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one, ← Finset.mul_sum, hw0, mul_zero, add_zero]
    simp only [Δ, W2]; ring
  have hRc_sum : |∑ i : Fin n, Rc i| ≤ Cc * r * W2 :=
    (Finset.abs_sum_le_sum_abs _ _).trans
      ((Finset.sum_le_sum fun i _ ↦ hTc hr1 (hwr i)).trans_eq (Finset.mul_sum _ _ _).symm)
  have hΔ_bd : |Δ| ≤ (|c * (c - 1) / 2| + Cc) * W2 := by
    calc |Δ| ≤ |c * (c - 1) / 2 * W2| + |∑ i : Fin n, Rc i| := abs_add_le _ _
      _ ≤ |c * (c - 1) / 2| * W2 + Cc * r * W2 := by
          rw [abs_mul, abs_of_nonneg hW2_nonneg]; exact add_le_add_right hRc_sum _
      _ ≤ |c * (c - 1) / 2| * W2 + Cc * 1 * W2 := by gcongr
      _ = (|c * (c - 1) / 2| + Cc) * W2 := by ring
  have hW2_bd : W2 ≤ (n : ℝ) * r := by
    have hr2 : r ^ 2 ≤ r := by nlinarith [hr0, hr1']
    calc W2 ≤ ∑ _ : Fin n, r ^ 2 := Finset.sum_le_sum fun i _ ↦ by nlinarith [abs_le.mp (hwr i)]
      _ = (n : ℝ) * r ^ 2 := by simp [nsmul_eq_mul]
      _ ≤ (n : ℝ) * r := by gcongr
  have hΔ2 : Δ ^ 2 ≤ (|c * (c - 1) / 2| + Cc) ^ 2 * (n : ℝ) * r * W2 := by
    calc Δ ^ 2 ≤ ((|c * (c - 1) / 2| + Cc) * W2) ^ 2 := by
          rw [← sq_abs Δ]; exact pow_le_pow_left₀ (abs_nonneg _) hΔ_bd 2
      _ = (|c * (c - 1) / 2| + Cc) ^ 2 * W2 * W2 := by ring
      _ ≤ (|c * (c - 1) / 2| + Cc) ^ 2 * ((n : ℝ) * r) * W2 := by gcongr
      _ = (|c * (c - 1) / 2| + Cc) ^ 2 * (n : ℝ) * r * W2 := by ring
  rw [show (∑ i : Fin n, (1 + w i) ^ c) ^ 2 - ((n : ℝ) ^ 2 + (n : ℝ) * (c * (c - 1)) * W2) =
      2 * (n : ℝ) * ∑ i : Fin n, Rc i + Δ ^ 2 by rw [hc_sum]; simp only [Δ]; ring]
  calc |2 * (n : ℝ) * ∑ i : Fin n, Rc i + Δ ^ 2|
      ≤ 2 * (n : ℝ) * |∑ i : Fin n, Rc i| + Δ ^ 2 := by
        refine (abs_add_le _ _).trans_eq ?_
        rw [abs_mul, abs_of_nonneg (by positivity), abs_sq]
    _ ≤ (2 * (n : ℝ) * Cc + (|c * (c - 1) / 2| + Cc) ^ 2 * (n : ℝ)) * r * W2 := by
        have := mul_le_mul_of_nonneg_left hRc_sum (by positivity : 0 ≤ 2 * (n : ℝ))
        linarith

private lemma second_variation_approx (a b : ℝ) (n : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ r : ℝ, 0 ≤ r → r ≤ 1 / 2 →
      ∀ w : Fin n → ℝ, (∑ i, w i = 0) → (∀ i, |w i| ≤ r) →
        |(n : ℝ) * cyclicSum a b (fun i ↦ 1 + w i) -
            (∑ i : Fin n, (1 + w i) ^ exponentC a b) ^ 2 -
          (n : ℝ) * (((a + b - 1) ^ 2 / 4 - a * b) * (∑ i, w i ^ 2) +
            a * b * ∑ i, w i * w (cycNext i))| ≤
          K * r * (∑ i, w i ^ 2) := by
  obtain ⟨K1, hK1, hA⟩ := cyclicSum_one_add_approx a b n
  obtain ⟨K2, hK2, hB⟩ := sum_rpow_one_add_sq_approx (exponentC a b) n
  refine ⟨(n : ℝ) * K1 + K2, by positivity, fun r hr0 hr1 w hw0 hwr ↦ ?_⟩
  have hquad_alg : a * (a - 1) / 2 + b * (b - 1) / 2 - exponentC a b * (exponentC a b - 1) =
      (a + b - 1) ^ 2 / 4 - a * b := by rw [exponentC_def]; ring
  set W2 := ∑ i : Fin n, w i ^ 2
  set E1 := cyclicSum a b (fun i ↦ 1 + w i) - ((n : ℝ) +
    (a * (a - 1) / 2 + b * (b - 1) / 2) * W2 + a * b * ∑ i, w i * w (cycNext i))
  set E2 := (∑ i : Fin n, (1 + w i) ^ exponentC a b) ^ 2 -
    ((n : ℝ) ^ 2 + (n : ℝ) * (exponentC a b * (exponentC a b - 1)) * W2)
  rw [show (n : ℝ) * cyclicSum a b (fun i ↦ 1 + w i) -
      (∑ i : Fin n, (1 + w i) ^ exponentC a b) ^ 2 -
      (n : ℝ) * (((a + b - 1) ^ 2 / 4 - a * b) * W2 + a * b * ∑ i, w i * w (cycNext i)) =
      (n : ℝ) * E1 - E2 by rw [← hquad_alg]; simp only [E1, E2]; ring]
  calc |(n : ℝ) * E1 - E2| ≤ (n : ℝ) * |E1| + |E2| := by
        refine (abs_sub _ _).trans_eq ?_; rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg n)]
    _ ≤ ((n : ℝ) * K1 + K2) * r * W2 := by
        have h1 := mul_le_mul_of_nonneg_left (hA r hr0 hr1 w hw0 hwr) (Nat.cast_nonneg n)
        have h2 := hB r hr0 hr1 w hw0 hwr
        linarith

private lemma cos_two_pi_div_eq {n : ℕ} :
    Real.cos (2 * Real.pi / n) = 1 - 2 * Real.sin (Real.pi / n) ^ 2 := by
  rw [show 2 * Real.pi / n = 2 * (Real.pi / n) by ring, Real.cos_two_mul]
  linarith [Real.sin_sq_add_cos_sq (Real.pi / n)]

/-- Failure above the spectral threshold: for `a, b ≥ 0` and `n ≥ 2`, if
`(a + b - 1)^2 > 8 a b sin^2(π / n)`, then there exists a positive vector `x : Fin n → ℝ`
violating the arrangement inequality. -/
theorem not_holdsFor_of_threshold_lt {a b : ℝ} {n : ℕ} (_ : 0 ≤ a) (_ : 0 ≤ b) (hn : 2 ≤ n)
    (h : 8 * a * b * Real.sin (Real.pi / n) ^ 2 < (a + b - 1) ^ 2) :
    ∃ x : Fin n → ℝ, (∀ i, 0 < x i) ∧
      (∑ i : Fin n, x i ^ exponentC a b) ^ 2 < (∑ i : Fin n, x i) * cyclicSum a b x := by
  obtain ⟨K, hK, happrox⟩ := second_variation_approx a b n
  let v : Fin n → ℝ := fun i ↦ Real.cos (2 * Real.pi * (i.val : ℝ) / n)
  let η : ℝ := (n : ℝ) * ((a + b - 1) ^ 2 / 4 - 2 * a * b * Real.sin (Real.pi / n) ^ 2)
  have hη_pos : 0 < η := mul_pos (by positivity) (by linarith)
  let ε : ℝ := min (1 / 2) (η / (2 * K + 1))
  have hε_pos : 0 < ε := lt_min (by norm_num) (div_pos hη_pos (by positivity))
  have hε_half : ε ≤ 1 / 2 := min_le_left _ _
  have hε_K : K * ε < η := by
    have hmul := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * K + 1)).mp
      (min_le_right (1 / 2) (η / (2 * K + 1)))
    nlinarith [hK, hε_pos]
  let w : Fin n → ℝ := fun i ↦ ε * v i
  have hw_sum : ∑ i : Fin n, w i = 0 := by
    dsimp only [w, v]; rw [← Finset.mul_sum, sum_cos_eq_zero hn, mul_zero]
  have hw_bd : ∀ i, |w i| ≤ ε := fun i ↦ by
    rw [abs_mul, abs_of_pos hε_pos]; exact mul_le_of_le_one_right hε_pos.le (Real.abs_cos_le_one _)
  have hw_sq : ∑ i : Fin n, w i ^ 2 = ε ^ 2 * ∑ i : Fin n, v i ^ 2 := by
    simp only [w, mul_pow, ← Finset.mul_sum]
  have hw_sq_pos : 0 < ∑ i : Fin n, w i ^ 2 := by
    rw [hw_sq]; exact mul_pos (sq_pos_of_pos hε_pos) (sum_cos_sq_pos hn)
  have hw_shift : ∑ i : Fin n, w i * w (cycNext i) =
      Real.cos (2 * Real.pi / n) * ∑ i : Fin n, w i ^ 2 := by
    have heq : ∑ i : Fin n, w i * w (cycNext i) = ε ^ 2 * ∑ i : Fin n, v i * v (cycNext i) := by
      simp only [w, Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [heq, sum_cos_mul_shift_eq hn, hw_sq]; ring
  have hquad : (n : ℝ) * (((a + b - 1) ^ 2 / 4 - a * b) * (∑ i, w i ^ 2) +
      a * b * ∑ i, w i * w (cycNext i)) = η * ∑ i : Fin n, w i ^ 2 := by
    rw [hw_shift, cos_two_pi_div_eq]; simp only [η]; ring
  have hlo := (abs_le.mp (happrox ε hε_pos.le hε_half w hw_sum hw_bd)).1
  rw [hquad] at hlo
  have hsum_1w : ∑ i : Fin n, (1 + w i) = (n : ℝ) := by simp [Finset.sum_add_distrib, hw_sum]
  refine ⟨fun i ↦ 1 + w i, fun i ↦ by linarith [(abs_le.mp ((hw_bd i).trans hε_half)).1], ?_⟩
  rw [hsum_1w]; nlinarith [hε_K, hw_sq_pos]

/-- Failure of `HoldsFor a b n` when `(a + b - 1)^2 > 8 a b sin^2(π / n)` (`a, b ≥ 0`, `n ≥ 2`).
-/
theorem not_holdsFor_of_threshold_lt' {a b : ℝ} {n : ℕ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hn : 2 ≤ n)
    (h : 8 * a * b * Real.sin (Real.pi / n) ^ 2 < (a + b - 1) ^ 2) : ¬ HoldsFor a b n := by
  intro hholds
  obtain ⟨x, hxpos, hstrict⟩ := not_holdsFor_of_threshold_lt ha hb hn h
  rw [holdsFor_def] at hholds
  linarith [hholds x (fun i ↦ (hxpos i).le)]

/-- The threshold `N(a, b)` is bounded above by the spectral bound `N^*(a, b)` for `a, b ≥ 0`. -/
theorem thresholdN_le_thresholdNStar {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    thresholdN a b ≤ thresholdNStar a b := by
  rw [thresholdN_def]
  refine sSup_le ?_; rintro _ ⟨n, hn, rfl⟩
  rcases n with _ | _ | m
  · exact zero_le
  · exact one_le_thresholdNStar a b
  · refine natCast_le_thresholdNStar_of_starCond (Or.inr ⟨by omega, ?_⟩)
    by_contra hlt; push Not at hlt
    exact not_holdsFor_of_threshold_lt' ha hb (by omega) hlt hn

/-- Converse local maximality: if `(a + b - 1)^2 < 8 a b sin^2(π / n)` with `a, b ≥ 0` and
`n ≥ 2`, then the constant vector `1` is a strict local maximum modulo scaling. -/
theorem strict_local_max_of_lt_threshold {a b : ℝ} {n : ℕ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hn : 2 ≤ n)
    (h : (a + b - 1) ^ 2 < 8 * a * b * Real.sin (Real.pi / n) ^ 2) :
    ∃ δ > 0, ∀ x : Fin n → ℝ, (∀ i, |x i - 1| < δ) → (¬ ∀ i j, x i = x j) →
      (∑ i : Fin n, x i) * cyclicSum a b x < (∑ i : Fin n, x i ^ exponentC a b) ^ 2 := by
  obtain ⟨K, hK, happrox⟩ := second_variation_approx a b n
  let μ : ℝ := (n : ℝ) * (2 * a * b * Real.sin (Real.pi / n) ^ 2 - (a + b - 1) ^ 2 / 4)
  have hμ_pos : 0 < μ := mul_pos (by positivity) (by linarith)
  let δ : ℝ := min (3 / 16) (3 * μ / (16 * (K + 1)))
  have hδ_pos : 0 < δ := lt_min (by norm_num) (div_pos (by linarith) (by positivity))
  refine ⟨δ, hδ_pos, fun x hx hnotconst ↦ ?_⟩
  have hn_pos : (0 : ℝ) < n := by positivity
  let m : ℝ := (∑ i : Fin n, x i) / n
  have hm_bd : |m - 1| < δ := by
    have hsub : m - 1 = (∑ i : Fin n, (x i - 1)) / n := by
      simp only [m, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_one]; field_simp
    rw [hsub, abs_div, abs_of_pos hn_pos, div_lt_iff₀ hn_pos]
    have hsum_abs : |∑ i : Fin n, (x i - 1)| ≤ ∑ i : Fin n, |x i - 1| :=
      Finset.abs_sum_le_sum_abs _ _
    have hlt_sum : ∑ i : Fin n, |x i - 1| < ∑ _ : Fin n, δ :=
      Finset.sum_lt_sum (fun i _ ↦ (hx i).le) ⟨⟨0, by omega⟩, Finset.mem_univ _, hx _⟩
    have hδ_sum : ∑ _ : Fin n, δ = δ * n := by simp [nsmul_eq_mul, mul_comm]
    linarith
  have hδ_le : δ ≤ 3 / 16 := min_le_left _ _
  have hm_lo : 3 / 4 < m := by linarith [(abs_lt.mp hm_bd).1]
  have hm_pos : 0 < m := by linarith
  let w : Fin n → ℝ := fun i ↦ x i / m - 1
  have hw_sum : ∑ i : Fin n, w i = 0 := by
    simp only [w, Finset.sum_sub_distrib, ← Finset.sum_div, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_one]
    have hsum_eq : ∑ i : Fin n, x i = m * n := by simp only [m]; field_simp
    rw [hsum_eq, mul_div_cancel_left₀ _ hm_pos.ne']; ring
  let r : ℝ := 8 / 3 * δ
  have hr0 : 0 ≤ r := by positivity
  have hr1 : r ≤ 1 / 2 := by simp only [r]; linarith
  have hwr : ∀ i, |w i| ≤ r := fun i ↦ by
    rw [show w i = (x i - 1 - (m - 1)) / m by simp only [w]; field_simp; ring,
      abs_div, abs_of_pos hm_pos]
    have hnum : |x i - 1 - (m - 1)| ≤ 2 * δ :=
      (abs_sub _ _).trans ((add_le_add (hx i).le hm_bd.le).trans_eq (by ring))
    exact (div_le_div₀ (by positivity) hnum (by norm_num) hm_lo.le).trans_eq
      (by simp only [r]; ring)
  have hw_sq_pos : 0 < ∑ i : Fin n, w i ^ 2 := by
    have hw_nz : ∃ i, w i ≠ 0 := by
      by_contra hall; push Not at hall; apply hnotconst; intro i j
      have hpt : ∀ k, x k = m := fun k ↦ by
        have hk := hall k; dsimp only [w] at hk
        rwa [sub_eq_zero, div_eq_iff hm_pos.ne', one_mul] at hk
      exact (hpt i).trans (hpt j).symm
    obtain ⟨i₀, hi₀⟩ := hw_nz
    linarith [Finset.single_le_sum (fun i _ ↦ sq_nonneg (w i)) (Finset.mem_univ i₀),
      sq_pos_of_ne_zero hi₀]
  have hquad_le : (n : ℝ) * (((a + b - 1) ^ 2 / 4 - a * b) * (∑ i, w i ^ 2) +
      a * b * ∑ i, w i * w (cycNext i)) ≤ -μ * ∑ i : Fin n, w i ^ 2 := by
    have hshift := mul_le_mul_of_nonneg_left (sum_mul_shift_le_cos hn w hw_sum) (mul_nonneg ha hb)
    have hstep := mul_le_mul_of_nonneg_left
      (add_le_add_left hshift (((a + b - 1) ^ 2 / 4 - a * b) * ∑ i, w i ^ 2)) hn_pos.le
    have hid : (n : ℝ) * (((a + b - 1) ^ 2 / 4 - a * b) * (∑ i, w i ^ 2) +
        a * b * (Real.cos (2 * Real.pi / n) * ∑ i, w i ^ 2)) = -μ * ∑ i : Fin n, w i ^ 2 := by
      rw [cos_two_pi_div_eq]; simp only [μ]; ring
    linarith
  have hKr : K * r < μ := by
    have hmul := (le_div_iff₀ (by positivity : (0 : ℝ) < 16 * (K + 1))).mp
      (min_le_right (3 / 16) (3 * μ / (16 * (K + 1))))
    have hle : K * r ≤ μ / 2 := by simp only [r]; nlinarith [hK, hδ_pos]
    linarith
  have hhi := (abs_le.mp (happrox r hr0 hr1 w hw_sum hwr)).2
  have hnorm_strict : (n : ℝ) * cyclicSum a b (fun i ↦ 1 + w i) <
      (∑ i : Fin n, (1 + w i) ^ exponentC a b) ^ 2 := by
    have hneg : (-μ + K * r) * ∑ i : Fin n, w i ^ 2 < 0 :=
      mul_neg_of_neg_of_pos (by linarith) hw_sq_pos
    linarith
  have hx_eq : x = fun i ↦ m * (1 + w i) := funext fun i ↦ by simp only [w]; field_simp; ring
  have h1w_nn : ∀ i, 0 ≤ 1 + w i := fun i ↦ by linarith [(abs_le.mp ((hwr i).trans hr1)).1]
  have hx_sum : ∑ i : Fin n, x i = m * (n : ℝ) := by
    rw [hx_eq, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_one, hw_sum, add_zero]
  have hcyc : cyclicSum a b x = m ^ (a + b) * cyclicSum a b (fun i ↦ 1 + w i) := by
    rw [hx_eq, cyclicSum_smul hm_pos h1w_nn]
  have hrhs : (∑ i : Fin n, x i ^ exponentC a b) ^ 2 =
      m ^ (a + b + 1) * (∑ i : Fin n, (1 + w i) ^ exponentC a b) ^ 2 := by
    have hpt : ∀ i, x i ^ exponentC a b = m ^ exponentC a b * (1 + w i) ^ exponentC a b :=
      fun i ↦ by rw [hx_eq, Real.mul_rpow hm_pos.le (h1w_nn i)]
    simp_rw [hpt, ← Finset.mul_sum, mul_pow, ← Real.rpow_natCast, ← Real.rpow_mul hm_pos.le]
    congr 2; rw [exponentC_def]; push_cast; ring
  have hm_pow : m * m ^ (a + b) = m ^ (a + b + 1) := by
    calc m * m ^ (a + b) = m ^ (1 : ℝ) * m ^ (a + b) := by rw [Real.rpow_one]
      _ = m ^ (1 + (a + b)) := (Real.rpow_add hm_pos _ _).symm
      _ = m ^ (a + b + 1) := by congr 1; ring
  rw [hx_sum, hcyc, hrhs,
    show m * (n : ℝ) * (m ^ (a + b) * cyclicSum a b (fun i ↦ 1 + w i)) =
      m ^ (a + b + 1) * ((n : ℝ) * cyclicSum a b (fun i ↦ 1 + w i)) by rw [← hm_pow]; ring]
  exact mul_lt_mul_of_pos_left hnorm_strict (Real.rpow_pos_of_pos hm_pos _)

/-! ### Descent and finiteness -/

private lemma sum_comp_cycShiftPerm_pow {k : ℕ} (f : Fin k → ℝ) :
    ∀ t : ℕ, ∑ j : Fin k, f ((cycShiftPerm k ^ t) j) = ∑ j : Fin k, f j
  | 0 => by simp
  | t + 1 => by
    have h := Equiv.sum_comp (cycShiftPerm k) (fun j ↦ f ((cycShiftPerm k ^ t) j))
    simpa only [pow_succ, Equiv.Perm.mul_apply, sum_comp_cycShiftPerm_pow f t] using h

private lemma cyclicSum_comp_cycShiftPerm_pow {a b : ℝ} {k : ℕ} (f : Fin k → ℝ) :
    ∀ t : ℕ, cyclicSum a b (fun j ↦ f ((cycShiftPerm k ^ t) j)) = cyclicSum a b f
  | 0 => by simp
  | t + 1 => by
    have h := cyclicSum_comp_cycShiftPerm a b (fun j ↦ f ((cycShiftPerm k ^ t) j))
    simpa only [Function.comp_def, ← Equiv.Perm.mul_apply, ← pow_succ,
      cyclicSum_comp_cycShiftPerm_pow f t] using h

private lemma cycShiftPerm_pow_zero {k : ℕ} (hk : 0 < k) :
    ∀ t : ℕ, (cycShiftPerm k ^ t) ⟨0, hk⟩ = ⟨t % k, Nat.mod_lt t hk⟩
  | 0 => by simp
  | t + 1 => by
    rw [pow_succ', Equiv.Perm.mul_apply, cycShiftPerm_pow_zero hk t, cycShiftPerm_apply]
    exact Fin.ext (by simp [cycNext_val, Nat.mod_add_mod])

private lemma cyclicSum_le_sum_rpow_add {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) {k : ℕ}
    {y : Fin k → ℝ} (hy : ∀ j, 0 ≤ y j) :
    cyclicSum a b y ≤ ∑ j : Fin k, y j ^ (a + b) := by
  rw [cyclicSum_def]
  rcases eq_or_lt_of_le (add_nonneg ha hb) with hab0 | hab_pos
  · simp [show a = 0 by linarith, show b = 0 by linarith]
  · rcases eq_or_lt_of_le ha with rfl | _
    · simpa [zero_add] using (sum_cycNext (fun j ↦ y j ^ b)).le
    · rcases eq_or_lt_of_le hb with rfl | _
      · simp
      · have hwsum : a / (a + b) + b / (a + b) = 1 := by field_simp
        calc ∑ j : Fin k, y j ^ a * y (cycNext j) ^ b
            ≤ ∑ j : Fin k, (a / (a + b) * y j ^ (a + b) +
                b / (a + b) * y (cycNext j) ^ (a + b)) := by
              refine Finset.sum_le_sum fun j _ ↦ ?_
              have h1 : (y j ^ (a + b)) ^ (a / (a + b)) = y j ^ a := by
                rw [← Real.rpow_mul (hy j)]; congr 1; field_simp
              have h2 : (y (cycNext j) ^ (a + b)) ^ (b / (a + b)) = y (cycNext j) ^ b := by
                rw [← Real.rpow_mul (hy (cycNext j))]; congr 1; field_simp
              rw [← h1, ← h2]
              exact Real.geom_mean_le_arith_mean2_weighted (div_nonneg ha hab_pos.le)
                (div_nonneg hb hab_pos.le) (Real.rpow_nonneg (hy j) _)
                (Real.rpow_nonneg (hy (cycNext j)) _) hwsum
          _ = ∑ j : Fin k, y j ^ (a + b) := by
              rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
                sum_cycNext (fun j ↦ y j ^ (a + b)), ← add_mul, hwsum, one_mul]

/-- Duplication descent: if the arrangement inequality holds for `k + 1` variables, then it
holds for `k` variables. -/
theorem holdsFor_of_holdsFor_succ {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) {k : ℕ}
    (hk : HoldsFor a b (k + 1)) : HoldsFor a b k := by
  rcases k with _ | m
  · exact holdsFor_zero a b
  · set k := m + 1
    have hk_pos : 0 < k := Nat.succ_pos m
    intro y hy
    let c := exponentC a b
    let S : ℝ := ∑ j : Fin k, y j
    let A : ℝ := cyclicSum a b y
    let P : ℝ := ∑ j : Fin k, y j ^ c
    have hdup : ∀ z : Fin k → ℝ, (∀ j, 0 ≤ z j) →
        (∑ j, z j + z ⟨0, hk_pos⟩) * (cyclicSum a b z + z ⟨0, hk_pos⟩ ^ (a + b)) ≤
          (∑ j, z j ^ c + z ⟨0, hk_pos⟩ ^ c) ^ 2 := by
      intro z hz
      let w : Fin (k + 1) → ℝ := Fin.cons (z ⟨0, hk_pos⟩) z
      have h0_next : cycNext (0 : Fin (k + 1)) = (⟨0, hk_pos⟩ : Fin k).succ :=
        Fin.ext (by simp [cycNext_val, Nat.mod_eq_of_lt (by omega : 1 < k + 1)])
      have hsucc_next : ∀ j : Fin k, w (cycNext j.succ) = z (cycNext j) := fun j ↦ by
        by_cases hj : j.val + 1 < k
        · rw [show cycNext j.succ = (cycNext j).succ from Fin.ext (by simp [cycNext_val,
            Nat.mod_eq_of_lt (by omega : j.val + 2 < k + 1), Nat.mod_eq_of_lt hj])]; rfl
        · have hj_eq : j.val + 1 = k := by omega
          rw [show cycNext j.succ = 0 from Fin.ext (by simp [cycNext_val, hj_eq]),
            show cycNext j = ⟨0, hk_pos⟩ from Fin.ext (by simp [cycNext_val, hj_eq])]; rfl
      have h0_pow : z ⟨0, hk_pos⟩ ^ a * z ⟨0, hk_pos⟩ ^ b = z ⟨0, hk_pos⟩ ^ (a + b) := by
        by_cases hab : a + b = 0
        · simp [show a = 0 by linarith, show b = 0 by linarith]
        · exact (Real.rpow_add' (hz ⟨0, hk_pos⟩) hab).symm
      rw [holdsFor_def] at hk
      have hres := hk w (Fin.cases (hz ⟨0, hk_pos⟩) hz)
      have hsum_w : ∑ r : Fin (k + 1), w r = ∑ j : Fin k, z j + z ⟨0, hk_pos⟩ := by
        rw [Fin.sum_univ_succ]; simp only [w, Fin.cons_zero, Fin.cons_succ]; ring
      have hpow_w : ∑ r : Fin (k + 1), w r ^ c = ∑ j : Fin k, z j ^ c + z ⟨0, hk_pos⟩ ^ c := by
        rw [Fin.sum_univ_succ]; simp only [w, Fin.cons_zero, Fin.cons_succ]; ring
      have hcyc_w : cyclicSum a b w = cyclicSum a b z + z ⟨0, hk_pos⟩ ^ (a + b) := by
        rw [cyclicSum_def, Fin.sum_univ_succ]
        simp only [w, Fin.cons_zero, Fin.cons_succ, h0_next, hsucc_next, h0_pow, cyclicSum_def]
        ring
      rwa [hsum_w, hpow_w, hcyc_w] at hres
    have hstep : ∀ i : Fin k, S * A + S * y i ^ (a + b) + A * y i ≤ P ^ 2 + 2 * P * y i ^ c := by
      intro i
      let z : Fin k → ℝ := fun j ↦ y ((cycShiftPerm k ^ i.val) j)
      have hz0 : z ⟨0, hk_pos⟩ = y i := by
        simp only [z, cycShiftPerm_pow_zero hk_pos i.val, Nat.mod_eq_of_lt i.isLt]
      have hineq := hdup z (fun j ↦ hy _)
      rw [sum_comp_cycShiftPerm_pow y i.val, sum_comp_cycShiftPerm_pow (fun j ↦ y j ^ c) i.val,
        cyclicSum_comp_cycShiftPerm_pow y i.val, hz0] at hineq
      have hcancel : y i * y i ^ (a + b) = (y i ^ c) ^ 2 := by
        calc y i * y i ^ (a + b) = y i ^ (1 + (a + b)) :=
              (Real.rpow_one_add' (hy i) (by linarith)).symm
          _ = y i ^ (c * (2 : ℕ)) := by congr 1; simp only [c, exponentC_def]; push_cast; ring
          _ = (y i ^ c) ^ 2 := by rw [Real.rpow_mul (hy i), Real.rpow_natCast]
      linarith
    have hsum_ineq := Finset.sum_le_sum fun i (_ : i ∈ (Finset.univ : Finset (Fin k))) ↦ hstep i
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, ← Finset.mul_sum] at hsum_ineq
    have hSA_le : S * A ≤ S * ∑ i : Fin k, y i ^ (a + b) :=
      mul_le_mul_of_nonneg_left (cyclicSum_le_sum_rpow_add ha hb hy)
        (Finset.sum_nonneg fun i _ ↦ hy i)
    have hbound : ((k : ℝ) + 2) * (S * A) ≤ ((k : ℝ) + 2) * P ^ 2 := by
      change (k : ℝ) * (S * A) + S * ∑ i, y i ^ (a + b) + A * S ≤
        (k : ℝ) * P ^ 2 + 2 * P * P at hsum_ineq
      linarith
    exact le_of_mul_le_mul_left hbound (by positivity)

/-- Monotonicity of `HoldsFor a b` under `≤`. -/
lemma holdsFor_of_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) {m n : ℕ} (hmn : m ≤ n)
    (hn : HoldsFor a b n) : HoldsFor a b m := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmn
  clear hmn
  induction d with
  | zero => simpa using hn
  | succ d ih => rw [← Nat.add_assoc] at hn; exact ih (holdsFor_of_holdsFor_succ ha hb hn)

/-- Finiteness of the threshold: `N(a, b) < ∞` whenever `a + b ≠ 1` (`a, b ≥ 0`). -/
theorem thresholdN_lt_top_of_add_ne_one {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b ≠ 1) :
    thresholdN a b < ⊤ :=
  (thresholdN_le_thresholdNStar ha hb).trans_lt (thresholdNStar_lt_top_of_add_ne_one ha hb hab)

/-- For all `a, b ≥ 0`, the arrangement inequality holds for `n` variables if and only if
`n ≤ N(a, b)`. -/
theorem holdsFor_iff_natCast_le_thresholdN {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (n : ℕ) :
    HoldsFor a b n ↔ (n : ℕ∞) ≤ thresholdN a b := by
  rcases n with _ | m
  · simp [holdsFor_zero]
  · rw [thresholdN_def]
    exact (natCast_le_sSup_iff_of_anti
      (fun _ _ _ hle h ↦ holdsFor_of_le ha hb hle h) (Nat.succ_pos m)).symm

/-- If `N(a, b) < n`, then the arrangement inequality fails for `n` variables. -/
theorem not_holdsFor_of_thresholdN_lt {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) {n : ℕ}
    (hn : thresholdN a b < n) : ¬ HoldsFor a b n := by
  rw [holdsFor_iff_natCast_le_thresholdN ha hb n]; exact not_le_of_gt hn

/-! ### Examples and asymptotic bound -/

/-- Spectral check for `a = b = 1`, `n = 9`: `8 sin^2(π / 9) < 1`. -/
lemma eight_mul_sin_pi_div_nine_sq_lt_one : 8 * Real.sin (Real.pi / 9) ^ 2 < 1 := by
  set s := Real.sin (Real.pi / 9)
  have hs_pos : 0 < s := Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
  have hs_lt : s < 1 / 2 := by
    rw [← Real.sin_pi_div_six]
    exact Real.sin_lt_sin_of_lt_of_le_pi_div_two
      (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos]) (by nlinarith [Real.pi_pos])
  have hsq_eq : s ^ 2 * (3 - 4 * s ^ 2) ^ 2 = 3 / 4 := by
    have htriple : 3 * s - 4 * s ^ 3 = Real.sin (Real.pi / 3) := by
      rw [show Real.pi / 3 = 3 * (Real.pi / 9) by ring, Real.sin_three_mul]
    rw [← show (3 * s - 4 * s ^ 3) ^ 2 = s ^ 2 * (3 - 4 * s ^ 2) ^ 2 by ring,
      htriple, Real.sq_sin_pi_div_three]
  by_contra hge; push Not at hge
  set u := s ^ 2
  have hu_lo : 1 / 8 ≤ u := by linarith
  have hu_hi : u < 1 / 4 := by nlinarith
  have hquad_pos : 0 < 16 * u ^ 2 - 22 * u + 25 / 4 := by
    rw [show 16 * u ^ 2 - 22 * u + 25 / 4 = (1 / 4 - u) * (18 - 16 * u) + 7 / 4 by ring]
    nlinarith
  have hpoly : u * (3 - 4 * u) ^ 2 - 25 / 32 = (u - 1 / 8) * (16 * u ^ 2 - 22 * u + 25 / 4) := by
    ring
  nlinarith

/-- For `a = b = 1`, the arrangement inequality fails for all `n ≥ 9`. -/
theorem not_holdsFor_one_one_of_nine_le {n : ℕ} (hn : 9 ≤ n) : ¬ HoldsFor 1 1 n := by
  refine not_holdsFor_of_threshold_lt' zero_le_one zero_le_one (by omega) ?_
  have ⟨hsin_nn, hsin_le⟩ := sin_pi_div_anti (by norm_num : 2 ≤ 9) hn
  have hsq := pow_le_pow_left₀ hsin_nn hsin_le 2
  nlinarith [eight_mul_sin_pi_div_nine_sq_lt_one]

/-- The threshold at `a = b = 1` satisfies `N(1, 1) ≤ 8`. -/
theorem thresholdN_one_one_le_eight : thresholdN 1 1 ≤ 8 := by
  by_contra hgt; push Not at hgt
  have h9 : ((9 : ℕ) : ℕ∞) ≤ thresholdN 1 1 := Order.add_one_le_of_lt hgt
  rw [← holdsFor_iff_natCast_le_thresholdN zero_le_one zero_le_one 9] at h9
  exact not_holdsFor_one_one_of_nine_le le_rfl h9

/-- When `a = 0` and `b ≥ 0` with `b ≠ 1`, `N(0, b) = 1`. -/
theorem thresholdN_zero_left {b : ℝ} (hb : 0 ≤ b) (hb1 : b ≠ 1) : thresholdN 0 b = 1 := by
  refine le_antisymm ?_ (one_le_thresholdN le_rfl hb)
  by_contra hgt; push Not at hgt
  have h2 : ((2 : ℕ) : ℕ∞) ≤ thresholdN 0 b := Order.add_one_le_of_lt hgt
  rw [← holdsFor_iff_natCast_le_thresholdN le_rfl hb 2] at h2
  exact not_holdsFor_of_threshold_lt' le_rfl hb le_rfl
    (by simp [sq_pos_iff, sub_eq_zero, hb1]) h2

/-- When `b = 0` and `a ≥ 0` with `a ≠ 1`, `N(a, 0) = 1`. -/
theorem thresholdN_zero_right {a : ℝ} (ha : 0 ≤ a) (ha1 : a ≠ 1) : thresholdN a 0 = 1 := by
  refine le_antisymm ?_ (one_le_thresholdN ha le_rfl)
  by_contra hgt; push Not at hgt
  have h2 : ((2 : ℕ) : ℕ∞) ≤ thresholdN a 0 := Order.add_one_le_of_lt hgt
  rw [← holdsFor_iff_natCast_le_thresholdN ha le_rfl 2] at h2
  exact not_holdsFor_of_threshold_lt' ha le_rfl le_rfl
    (by simp [sq_pos_iff, sub_eq_zero, ha1]) h2

/-- Asymptotic upper bound: whenever `a, b ≥ 0` and `a + b ≠ 1`, if the arrangement inequality
holds for `n`, then `n ≤ max 1 (2π √(2ab) / |a + b - 1|)`. -/
theorem le_max_one_div_of_holdsFor {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b ≠ 1)
    {n : ℕ} (hn : HoldsFor a b n) :
    (n : ℝ) ≤ max 1 (2 * Real.pi * Real.sqrt (2 * a * b) / |a + b - 1|) := by
  rcases le_or_gt n 1 with hn1 | hn2
  · exact (by exact_mod_cast hn1 : (n : ℝ) ≤ 1).trans (le_max_left _ _)
  · have hstar : starCond a b n := by
      rw [← natCast_le_thresholdNStar_iff (by omega)]
      exact ((holdsFor_iff_natCast_le_thresholdN ha hb n).mp hn).trans
        (thresholdN_le_thresholdNStar ha hb)
    rw [starCond_def] at hstar
    rcases hstar with rfl | ⟨_, hcond⟩
    · omega
    · refine le_trans ?_ (le_max_right _ _)
      have hn_pos : (0 : ℝ) < n := by positivity
      have hsq_le : (a + b - 1) ^ 2 ≤ (2 * Real.pi * Real.sqrt (2 * a * b) / n) ^ 2 := by
        have h1 := hcond.trans (mul_le_mul_of_nonneg_left (sin_pi_div_sq_le (by omega))
          (by positivity))
        have h2 : (2 * Real.pi * Real.sqrt (2 * a * b) / n) ^ 2 =
            8 * a * b * (Real.pi / n) ^ 2 := by
          rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity), div_pow]; ring
        linarith
      have hlin : |a + b - 1| ≤ 2 * Real.pi * Real.sqrt (2 * a * b) / n :=
        le_of_sq_le_sq (by rwa [sq_abs]) (by positivity)
      rw [le_div_iff₀ hn_pos, mul_comm] at hlin
      exact (le_div_iff₀ (abs_pos.mpr (sub_ne_zero.mpr hab))).mpr hlin

/-! ### Triangle condition for `4 ≤ thresholdNStar a b` -/

/-- For `a, b ≥ 0`, `4 ≤ N^*(a, b)` if and only if `√a, √b, 1` satisfy the triangle
inequalities. -/
theorem four_le_thresholdNStar_iff {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    4 ≤ thresholdNStar a b ↔
      1 ≤ Real.sqrt a + Real.sqrt b ∧
      Real.sqrt a ≤ Real.sqrt b + 1 ∧
      Real.sqrt b ≤ Real.sqrt a + 1 := by
  rw [show (4 : ℕ∞) = ((4 : ℕ) : ℕ∞) from rfl, natCast_le_thresholdNStar_iff (by norm_num),
    starCond_def]
  have h4 : (a + b - 1) ^ 2 ≤ 8 * a * b * Real.sin (Real.pi / (4 : ℕ)) ^ 2 ↔
      (a + b - 1) ^ 2 ≤ 4 * a * b := by
    rw [Nat.cast_ofNat, Real.sin_pi_div_four, show 8 * a * b * (Real.sqrt 2 / 2) ^ 2 = 4 * a * b
      by rw [div_pow, Real.sq_sqrt (by norm_num)]; ring]
  rw [show (4 = 1 ∨ (2 ≤ 4 ∧ (a + b - 1) ^ 2 ≤ 8 * a * b * Real.sin (Real.pi / (4 : ℕ)) ^ 2)) ↔
      (a + b - 1) ^ 2 ≤ 4 * a * b from
    ⟨fun h ↦ h4.mp (h.elim (fun h1 ↦ absurd h1 (by omega)) And.right),
     fun h ↦ Or.inr ⟨by omega, h4.mpr h⟩⟩]
  set u := Real.sqrt a; set v := Real.sqrt b
  have hu := Real.sqrt_nonneg a; have hv := Real.sqrt_nonneg b
  have hfac : 4 * a * b - (a + b - 1) ^ 2 =
      (u + v + 1) * (u + v - 1) * (v + 1 - u) * (u + 1 - v) := by
    rw [← Real.sq_sqrt ha, ← Real.sq_sqrt hb]; ring
  constructor
  · intro hle
    have hp : 0 ≤ (u + v - 1) * (v + 1 - u) * (u + 1 - v) :=
      nonneg_of_mul_nonneg_right
        (show 0 ≤ (u + v + 1) * ((u + v - 1) * (v + 1 - u) * (u + 1 - v)) by linarith)
        (by linarith)
    refine ⟨?_, ?_, ?_⟩ <;> by_contra hneg <;> push Not at hneg
    · exact absurd hp (not_le_of_gt (mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos
        (by linarith) (by linarith)) (by linarith)))
    · exact absurd hp (not_le_of_gt (mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg
        (by linarith) (by linarith)) (by linarith)))
    · exact absurd hp (not_le_of_gt (mul_neg_of_pos_of_neg (mul_pos
        (by linarith) (by linarith)) (by linarith)))
  · rintro ⟨h1, h2, h3⟩
    have hprod := mul_nonneg (mul_nonneg (mul_nonneg (by linarith : 0 ≤ u + v + 1)
      (by linarith : 0 ≤ u + v - 1)) (by linarith : 0 ≤ v + 1 - u)) (by linarith : 0 ≤ u + 1 - v)
    linarith

/-- If `(a, b)` lies in the triangle region `InTriangleRegion a b`, then `4 ≤ N^*(a, b)`. -/
theorem four_le_thresholdNStar_of_inTriangleRegion {a b : ℝ} (h : InTriangleRegion a b) :
    4 ≤ thresholdNStar a b := by
  obtain ⟨ha, hb⟩ := inTriangleRegion_nonneg h
  rw [inTriangleRegion_def] at h; rcases h with ⟨hba, hab, hsum⟩
  rw [four_le_thresholdNStar_iff ha hb]
  have ha_sq : Real.sqrt a ^ 2 = a := Real.sq_sqrt ha
  have hb_sq : Real.sqrt b ^ 2 = b := Real.sq_sqrt hb
  refine ⟨?_, ?_, ?_⟩ <;> nlinarith [Real.sqrt_nonneg a, Real.sqrt_nonneg b]

end Papers.arxiv_2610_33653
