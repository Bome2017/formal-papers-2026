module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Michalis Kokkinos, Oliver Roche-Newton,
"Growth beyond exponent $3/2$ for convexity and iterated sum sets", arXiv:2609.15265 (v1),
https://arxiv.org/abs/2609.15265v1. Original paper copyright (c) 2026 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See Papers/arxiv_2609_15265/README.md.
-/

public import PaperLib.Combinatorics.Additive.ConvexSumset.InverseDeriv
public import Mathlib.Algebra.Group.Pointwise.Finset.Scalar
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs

import Papers.arxiv_2609_15265.SpecialFunctions
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.ZPow
import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
import Mathlib.Analysis.Convex.SpecificFunctions.Pow

/-!
# Negative Integer Powers `x ↦ x^{-r}` (`r ≥ 1`) and Inverse Derivative Bounds

This module develops the negative-integer-power derivative-zero bounds and sign-reflection
invariance lemmas for Michalis Kokkinos and Oliver Roche-Newton, *Growth beyond exponent 3/2 for
convexity and iterated sum sets* (`arXiv:2609.15265`, Section 3):

1. **`C^4` regularity and strict convexity**: `x ↦ x^{-r}` (`r ≥ 1`) is `C^4` and strictly convex
   on `(0, ∞)`.
2. **Explicit polynomial numerators and derivative-zero count bound**: explicit polynomial
   numerators `negPowNum2`, `negPowNum3`, `negPowNum4` of degrees `r + 1`, `2r + 2`, `3r + 3` with
   positive leading coefficients for the second, third, and fourth inverse derivatives of
   `(x ↦ x^{-r})_d`, yielding the `6r + 6` combined derivative-zero bound.
3. **Sign-reflection invariance**: invariance of `#(k • f(B))` under negation of the elements of
   `B` for `f(x) = x^{-r}`.

## Main declarations

* `Papers.arxiv_2609_15265.contDiffOn_four_Ioi_zpow_neg`,
  `Papers.arxiv_2609_15265.strictConvexOn_Ioi_zpow_neg`,
  `Papers.arxiv_2609_15265.deriv_shiftDiff_zpow_neg_pos`,
  `Papers.arxiv_2609_15265.negPowNum2`, `Papers.arxiv_2609_15265.negPowNum2_def`,
  `Papers.arxiv_2609_15265.neg_iteratedDeriv_two_shiftDiff_zpow_neg`,
  `Papers.arxiv_2609_15265.coeff_negPowNum2`,
  `Papers.arxiv_2609_15265.natDegree_negPowNum2`,
  `Papers.arxiv_2609_15265.negPowNum2_ne_zero`,
  `Papers.arxiv_2609_15265.negPowNum3`, `Papers.arxiv_2609_15265.negPowNum3_def`,
  `Papers.arxiv_2609_15265.invDeriv3Num_shiftDiff_zpow_neg_eq`,
  `Papers.arxiv_2609_15265.coeff_negPowNum3`,
  `Papers.arxiv_2609_15265.natDegree_negPowNum3`,
  `Papers.arxiv_2609_15265.negPowNum3_ne_zero`,
  `Papers.arxiv_2609_15265.negPowNum4`, `Papers.arxiv_2609_15265.negPowNum4_def`,
  `Papers.arxiv_2609_15265.invDeriv4Num_shiftDiff_zpow_neg_eq`,
  `Papers.arxiv_2609_15265.coeff_negPowNum4`,
  `Papers.arxiv_2609_15265.natDegree_negPowNum4`,
  `Papers.arxiv_2609_15265.negPowNum4_ne_zero`,
  `Papers.arxiv_2609_15265.zpow_neg_shiftDiff_invFunOn_deriv_zero_encard_le`,
  `Papers.arxiv_2609_15265.card_nsmul_image_zpow_neg_neg`: negative integer power regularity,
  strict convexity, inverse-derivative numerator polynomials, derivative-zero count bound, and
  sign invariance.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2609.15265`), Section 3:

* Section 3 negative-power theorem proof steps (lines 279–305): `contDiffOn_four_Ioi_zpow_neg`,
  `strictConvexOn_Ioi_zpow_neg`, `deriv_shiftDiff_zpow_neg_pos`, `negPowNum2`,
  `neg_iteratedDeriv_two_shiftDiff_zpow_neg`, `natDegree_negPowNum2`, `negPowNum2_ne_zero`,
  `negPowNum3`, `invDeriv3Num_shiftDiff_zpow_neg_eq`, `coeff_negPowNum3`, `natDegree_negPowNum3`,
  `negPowNum3_ne_zero`, `negPowNum4`, `invDeriv4Num_shiftDiff_zpow_neg_eq`, `coeff_negPowNum4`,
  `natDegree_negPowNum4`, `negPowNum4_ne_zero`,
  `zpow_neg_shiftDiff_invFunOn_deriv_zero_encard_le`, `card_nsmul_image_zpow_neg_neg`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped Finset Pointwise

namespace Papers.arxiv_2609_15265

/-! ### Negative Integer Powers `x ↦ x^{-r}` (`r ≥ 1`) -/

/-- For any positive integer `r ≥ 1`, `x ↦ x ^ (-(r : ℤ))` is `C^4` on `(0, ∞)`. -/
theorem contDiffOn_four_Ioi_zpow_neg {r : ℕ} (hr : 1 ≤ r) :
    ContDiffOn ℝ 4 (fun x : ℝ ↦ x ^ (-(r : ℤ))) (Set.Ioi 0) := by
  have hneg : -(r : ℤ) = Int.negSucc (r - 1) := by omega
  have hfun : (fun x : ℝ ↦ x ^ (-(r : ℤ))) = fun x : ℝ ↦ (x ^ (r - 1 + 1))⁻¹ := by
    ext x
    rw [hneg, zpow_negSucc]
  rw [hfun]
  exact (contDiff_id.pow (r - 1 + 1)).contDiffOn.inv
    fun x hx ↦ pow_ne_zero (r - 1 + 1) (Set.mem_Ioi.1 hx).ne'

/-- For any positive integer `r ≥ 1`, `x ↦ x ^ (-(r : ℤ))` is strictly convex on `(0, ∞)`. -/
theorem strictConvexOn_Ioi_zpow_neg {r : ℕ} (hr : 1 ≤ r) :
    StrictConvexOn ℝ (Set.Ioi 0) (fun x : ℝ ↦ x ^ (-(r : ℤ))) :=
  strictConvexOn_zpow (by omega) (by omega)

private lemma contDiffOn_four_Ioi_zpow_neg_all (r : ℕ) :
    ContDiffOn ℝ 4 (fun z : ℝ ↦ z ^ (-(r : ℤ))) (Set.Ioi 0) := by
  have hfun : (fun z : ℝ ↦ z ^ (-(r : ℤ))) = fun z : ℝ ↦ (z ^ r)⁻¹ := by
    ext z; rw [zpow_neg, zpow_natCast]
  rw [hfun]
  exact (contDiff_id.pow r).contDiffOn.inv fun z hz ↦ pow_ne_zero r (Set.mem_Ioi.1 hz).ne'

private lemma iteratedDeriv_zpow_neg_apply (r k : ℕ) (z : ℝ) :
    iteratedDeriv k (fun y : ℝ ↦ y ^ (-(r : ℤ))) z =
      (∏ i ∈ Finset.range k, (-(r : ℝ) - (i : ℝ))) * (z ^ (r + k))⁻¹ := by
  rw [iteratedDeriv_eq_iterate, iter_deriv_zpow]
  have hexp : -(r : ℤ) - (k : ℤ) = -((r + k : ℕ) : ℤ) := by push_cast; ring
  rw [hexp, zpow_neg, zpow_natCast]
  simp [Int.cast_neg, Int.cast_natCast]

private lemma inv_pow_sub_inv_pow {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) (m : ℕ) :
    (b ^ m)⁻¹ - (a ^ m)⁻¹ = -(b ^ m - a ^ m) / (a * b) ^ m := by
  rw [mul_pow]
  field_simp [pow_ne_zero m ha, pow_ne_zero m hb]
  ring

private lemma iteratedDeriv_one_shiftDiff_zpow_neg_eq (r : ℕ) {d : ℝ} (hd : 0 < d)
    {x : ℝ} (hx : 0 < x) :
    iteratedDeriv 1 (Real.shiftDiff (fun z : ℝ ↦ z ^ (-(r : ℤ))) d) x =
      (r : ℝ) * ((x + d) ^ (r + 1) - x ^ (r + 1)) / (x * (x + d)) ^ (r + 1) := by
  have hx_mem : x ∈ (Set.Ioi (0 : ℝ)).shiftDomain d := ⟨hx, add_pos hx hd⟩
  rw [Real.iteratedDeriv_shiftDiff isOpen_Ioi (contDiffOn_four_Ioi_zpow_neg_all r)
    (by decide : (1 : WithTop ℕ∞) ≤ 4) d hx_mem,
    Real.shiftDiff_apply, iteratedDeriv_zpow_neg_apply r 1 (x + d),
    iteratedDeriv_zpow_neg_apply r 1 x]
  simp only [Finset.prod_range_one, Nat.cast_zero, sub_zero, ← mul_sub,
    inv_pow_sub_inv_pow hx.ne' (add_pos hx hd).ne' (r + 1)]
  ring

private lemma iteratedDeriv_two_shiftDiff_zpow_neg_eq (r : ℕ) {d : ℝ} (hd : 0 < d)
    {x : ℝ} (hx : 0 < x) :
    iteratedDeriv 2 (Real.shiftDiff (fun z : ℝ ↦ z ^ (-(r : ℤ))) d) x =
      -(r : ℝ) * (r + 1 : ℝ) * ((x + d) ^ (r + 2) - x ^ (r + 2)) / (x * (x + d)) ^ (r + 2) := by
  have hx_mem : x ∈ (Set.Ioi (0 : ℝ)).shiftDomain d := ⟨hx, add_pos hx hd⟩
  rw [Real.iteratedDeriv_shiftDiff isOpen_Ioi (contDiffOn_four_Ioi_zpow_neg_all r)
    (by decide : (2 : WithTop ℕ∞) ≤ 4) d hx_mem,
    Real.shiftDiff_apply, iteratedDeriv_zpow_neg_apply r 2 (x + d),
    iteratedDeriv_zpow_neg_apply r 2 x, Finset.prod_range_succ, Finset.prod_range_one,
    ← mul_sub, inv_pow_sub_inv_pow hx.ne' (add_pos hx hd).ne' (r + 2)]
  push_cast
  ring

private lemma iteratedDeriv_three_shiftDiff_zpow_neg_eq (r : ℕ) {d : ℝ} (hd : 0 < d)
    {x : ℝ} (hx : 0 < x) :
    iteratedDeriv 3 (Real.shiftDiff (fun z : ℝ ↦ z ^ (-(r : ℤ))) d) x =
      (r : ℝ) * (r + 1 : ℝ) * (r + 2 : ℝ) * ((x + d) ^ (r + 3) - x ^ (r + 3)) /
        (x * (x + d)) ^ (r + 3) := by
  have hx_mem : x ∈ (Set.Ioi (0 : ℝ)).shiftDomain d := ⟨hx, add_pos hx hd⟩
  rw [Real.iteratedDeriv_shiftDiff isOpen_Ioi (contDiffOn_four_Ioi_zpow_neg_all r)
    (by decide : (3 : WithTop ℕ∞) ≤ 4) d hx_mem,
    Real.shiftDiff_apply, iteratedDeriv_zpow_neg_apply r 3 (x + d),
    iteratedDeriv_zpow_neg_apply r 3 x, Finset.prod_range_succ, Finset.prod_range_succ,
    Finset.prod_range_one, ← mul_sub,
    inv_pow_sub_inv_pow hx.ne' (add_pos hx hd).ne' (r + 3)]
  push_cast
  ring

private lemma iteratedDeriv_four_shiftDiff_zpow_neg_eq (r : ℕ) {d : ℝ} (hd : 0 < d)
    {x : ℝ} (hx : 0 < x) :
    iteratedDeriv 4 (Real.shiftDiff (fun z : ℝ ↦ z ^ (-(r : ℤ))) d) x =
      -(r : ℝ) * (r + 1 : ℝ) * (r + 2 : ℝ) * (r + 3 : ℝ) * ((x + d) ^ (r + 4) - x ^ (r + 4)) /
        (x * (x + d)) ^ (r + 4) := by
  have hx_mem : x ∈ (Set.Ioi (0 : ℝ)).shiftDomain d := ⟨hx, add_pos hx hd⟩
  rw [Real.iteratedDeriv_shiftDiff isOpen_Ioi (contDiffOn_four_Ioi_zpow_neg_all r)
    (by decide : (4 : WithTop ℕ∞) ≤ 4) d hx_mem,
    Real.shiftDiff_apply, iteratedDeriv_zpow_neg_apply r 4 (x + d),
    iteratedDeriv_zpow_neg_apply r 4 x, Finset.prod_range_succ, Finset.prod_range_succ,
    Finset.prod_range_succ, Finset.prod_range_one, ← mul_sub,
    inv_pow_sub_inv_pow hx.ne' (add_pos hx hd).ne' (r + 4)]
  push_cast
  ring

/-- For `r ≥ 1`, `d > 0`, and `x > 0`, the derivative of the forward shift difference of
`z ↦ z ^ (-(r : ℤ))` at `x` is strictly positive. -/
theorem deriv_shiftDiff_zpow_neg_pos {r : ℕ} (hr : 1 ≤ r) {d : ℝ} (hd : 0 < d)
    {x : ℝ} (hx : 0 < x) :
    0 < deriv (Real.shiftDiff (fun z : ℝ ↦ z ^ (-(r : ℤ))) d) x := by
  rw [← iteratedDeriv_one, iteratedDeriv_one_shiftDiff_zpow_neg_eq r hd hx]
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
  have hpow : x ^ (r + 1) < (x + d) ^ (r + 1) :=
    pow_lt_pow_left₀ (by linarith) hx.le (by omega)
  exact div_pos (mul_pos hr_pos (sub_pos.2 hpow)) (pow_pos (mul_pos hx (by linarith)) (r + 1))

/-! #### Polynomial Numerators and Leading Terms -/

private noncomputable def shiftPowDiffPoly (m : ℕ) (d : ℝ) : Polynomial ℝ :=
  (Polynomial.X + Polynomial.C d) ^ (m + 1) - Polynomial.X ^ (m + 1)

private lemma natDegree_le_and_coeff_shiftPowDiffPoly (d : ℝ) :
    ∀ m : ℕ, (shiftPowDiffPoly m d).natDegree ≤ m ∧
      (shiftPowDiffPoly m d).coeff m = (m + 1 : ℝ) * d
  | 0 => by
    have h0 : shiftPowDiffPoly 0 d = Polynomial.C d := by
      simp only [shiftPowDiffPoly]
      ring
    rw [h0]
    simp
  | m + 1 => by
    obtain ⟨hle, hcoeff⟩ := natDegree_le_and_coeff_shiftPowDiffPoly d m
    have hstep : shiftPowDiffPoly (m + 1) d =
        shiftPowDiffPoly m d * Polynomial.X +
          Polynomial.C d * (Polynomial.X + Polynomial.C d) ^ (m + 1) := by
      simp only [shiftPowDiffPoly]
      ring
    have hmonic : ((Polynomial.X + Polynomial.C d) ^ (m + 1)).Monic :=
      (Polynomial.monic_X_add_C d).pow (m + 1)
    have hdeg_pow : ((Polynomial.X + Polynomial.C d) ^ (m + 1)).natDegree = m + 1 := by
      rw [(Polynomial.monic_X_add_C d).natDegree_pow, Polynomial.natDegree_X_add_C, mul_one]
    have hcoeff_pow : ((Polynomial.X + Polynomial.C d) ^ (m + 1)).coeff (m + 1) = 1 := by
      rw [← hmonic.leadingCoeff, Polynomial.leadingCoeff, hdeg_pow]
    have hdeg1 : (shiftPowDiffPoly m d * Polynomial.X).natDegree ≤ m + 1 :=
      Polynomial.natDegree_mul_le.trans (add_le_add hle Polynomial.natDegree_X_le)
    have hdeg2 : (Polynomial.C d * (Polynomial.X + Polynomial.C d) ^ (m + 1)).natDegree ≤ m + 1 :=
      (Polynomial.natDegree_C_mul_le _ _).trans hdeg_pow.le
    rw [hstep]
    refine ⟨(Polynomial.natDegree_add_le _ _).trans (max_le hdeg1 hdeg2), ?_⟩
    rw [Polynomial.coeff_add, Polynomial.coeff_mul_X, Polynomial.coeff_C_mul, hcoeff, hcoeff_pow]
    push_cast
    ring

private lemma coeff_mul_of_natDegree_le {p q : Polynomial ℝ} {m n : ℕ}
    (hp : p.natDegree ≤ m) (hq : q.natDegree ≤ n) :
    (p * q).coeff (m + n) = p.coeff m * q.coeff n := by
  rw [Polynomial.coeff_mul, Finset.sum_eq_single (m, n)]
  · rintro ⟨i, j⟩ hij hne
    rw [Finset.mem_antidiagonal] at hij
    simp only [ne_eq, Prod.mk.injEq] at hne
    by_cases h1 : m < i
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (hp.trans_lt h1), zero_mul]
    · have h2 : n < j := by omega
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt (hq.trans_lt h2), mul_zero]
  · intro hmem
    exact False.elim (hmem (Finset.mem_antidiagonal.2 rfl))

private lemma natDegree_pow_le_of_le {p : Polynomial ℝ} {m : ℕ} (hp : p.natDegree ≤ m) :
    ∀ k : ℕ, (p ^ k).natDegree ≤ k * m
  | 0 => by simp
  | k + 1 => by
    rw [pow_succ, Nat.succ_mul]
    exact Polynomial.natDegree_mul_le.trans (add_le_add (natDegree_pow_le_of_le hp k) hp)

private lemma coeff_pow_of_natDegree_le {p : Polynomial ℝ} {m : ℕ} (hp : p.natDegree ≤ m) :
    ∀ k : ℕ, (p ^ k).coeff (k * m) = (p.coeff m) ^ k
  | 0 => by simp
  | k + 1 => by
    rw [pow_succ, Nat.succ_mul, coeff_mul_of_natDegree_le (natDegree_pow_le_of_le hp k) hp,
      coeff_pow_of_natDegree_le hp k, pow_succ]

/-- Polynomial numerator `r(r + 1) ((X + d)^{r + 2} - X^{r + 2})` of `-f_d^{(2)}(x)` for
`f(x) = x^{-r}`. -/
noncomputable def negPowNum2 (r : ℕ) (d : ℝ) : Polynomial ℝ :=
  Polynomial.C ((r : ℝ) * (r + 1 : ℝ)) *
    ((Polynomial.X + Polynomial.C d) ^ (r + 2) - Polynomial.X ^ (r + 2))

/-- Definitional unfolding of `negPowNum2`. -/
theorem negPowNum2_def (r : ℕ) (d : ℝ) :
    negPowNum2 r d =
      Polynomial.C ((r : ℝ) * (r + 1 : ℝ)) *
        ((Polynomial.X + Polynomial.C d) ^ (r + 2) - Polynomial.X ^ (r + 2)) :=
  rfl

/-- Rational-function identity `-f_d^{(2)}(x) = (negPowNum2 r d).eval x / (x(x + d))^{r + 2}` for
`f(z) = z ^ (-(r : ℤ))`, `d > 0`, and `x > 0`. -/
theorem neg_iteratedDeriv_two_shiftDiff_zpow_neg (r : ℕ) {d : ℝ} (hd : 0 < d)
    {x : ℝ} (hx : 0 < x) :
    -iteratedDeriv 2 (Real.shiftDiff (fun z : ℝ ↦ z ^ (-(r : ℤ))) d) x =
      (negPowNum2 r d).eval x / (x * (x + d)) ^ (r + 2) := by
  rw [iteratedDeriv_two_shiftDiff_zpow_neg_eq r hd hx, negPowNum2_def]
  simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_add,
    Polynomial.eval_X, Polynomial.eval_C]
  ring

/-- Coefficient of `X^{r + 1}` in `negPowNum2 r d`. -/
theorem coeff_negPowNum2 (r : ℕ) (d : ℝ) :
    (negPowNum2 r d).coeff (r + 1) = (r : ℝ) * (r + 1 : ℝ) * (r + 2 : ℝ) * d := by
  have heq : negPowNum2 r d = Polynomial.C ((r : ℝ) * (r + 1 : ℝ)) * shiftPowDiffPoly (r + 1) d :=
    rfl
  rw [heq, Polynomial.coeff_C_mul, (natDegree_le_and_coeff_shiftPowDiffPoly d (r + 1)).2]
  push_cast
  ring

/-- For `r ≥ 1` and `d > 0`, `negPowNum2 r d` has degree `r + 1`. -/
theorem natDegree_negPowNum2 {r : ℕ} (hr : 1 ≤ r) {d : ℝ} (hd : 0 < d) :
    (negPowNum2 r d).natDegree = r + 1 := by
  have hle : (negPowNum2 r d).natDegree ≤ r + 1 :=
    (Polynomial.natDegree_C_mul_le _ _).trans
      (natDegree_le_and_coeff_shiftPowDiffPoly d (r + 1)).1
  have hr0 : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
  have hpos : 0 < (negPowNum2 r d).coeff (r + 1) := by
    rw [coeff_negPowNum2]
    positivity
  exact Polynomial.natDegree_eq_of_le_of_coeff_ne_zero hle hpos.ne'

/-- For `r ≥ 1` and `d > 0`, `negPowNum2 r d` is a nonzero polynomial. -/
theorem negPowNum2_ne_zero {r : ℕ} (hr : 1 ≤ r) {d : ℝ} (hd : 0 < d) :
    negPowNum2 r d ≠ 0 := by
  intro h0
  have hdeg := natDegree_negPowNum2 hr hd
  rw [h0, Polynomial.natDegree_zero] at hdeg
  omega

/-- Polynomial numerator of `-f_d^{(3)}(x) f_d^{(1)}(x) + 3 (f_d^{(2)}(x))^2` over
`(x(x + d))^{2r + 4}` for `f(x) = x^{-r}`. -/
noncomputable def negPowNum3 (r : ℕ) (d : ℝ) : Polynomial ℝ :=
  Polynomial.C (3 * (r : ℝ) ^ 2 * (r + 1 : ℝ) ^ 2) *
      ((Polynomial.X + Polynomial.C d) ^ (r + 2) - Polynomial.X ^ (r + 2)) ^ 2 -
    Polynomial.C ((r : ℝ) ^ 2 * (r + 1 : ℝ) * (r + 2 : ℝ)) *
      ((Polynomial.X + Polynomial.C d) ^ (r + 3) - Polynomial.X ^ (r + 3)) *
      ((Polynomial.X + Polynomial.C d) ^ (r + 1) - Polynomial.X ^ (r + 1))

/-- Definitional unfolding of `negPowNum3`. -/
theorem negPowNum3_def (r : ℕ) (d : ℝ) :
    negPowNum3 r d =
      Polynomial.C (3 * (r : ℝ) ^ 2 * (r + 1 : ℝ) ^ 2) *
          ((Polynomial.X + Polynomial.C d) ^ (r + 2) - Polynomial.X ^ (r + 2)) ^ 2 -
        Polynomial.C ((r : ℝ) ^ 2 * (r + 1 : ℝ) * (r + 2 : ℝ)) *
          ((Polynomial.X + Polynomial.C d) ^ (r + 3) - Polynomial.X ^ (r + 3)) *
          ((Polynomial.X + Polynomial.C d) ^ (r + 1) - Polynomial.X ^ (r + 1)) :=
  rfl

/-- Rational-function identity expressing `-f_d^{(3)}(x) f_d^{(1)}(x) + 3 (f_d^{(2)}(x))^2` as
`(negPowNum3 r d).eval x / (x(x + d))^{2r + 4}` for `f(z) = z ^ (-(r : ℤ))`, `d > 0`, `x > 0`. -/
theorem invDeriv3Num_shiftDiff_zpow_neg_eq (r : ℕ) {d : ℝ} (hd : 0 < d) {x : ℝ} (hx : 0 < x) :
    -iteratedDeriv 3 (Real.shiftDiff (fun z : ℝ ↦ z ^ (-(r : ℤ))) d) x *
        iteratedDeriv 1 (Real.shiftDiff (fun z : ℝ ↦ z ^ (-(r : ℤ))) d) x +
      3 * (iteratedDeriv 2 (Real.shiftDiff (fun z : ℝ ↦ z ^ (-(r : ℤ))) d) x) ^ 2 =
      (negPowNum3 r d).eval x / (x * (x + d)) ^ (2 * r + 4) := by
  rw [iteratedDeriv_one_shiftDiff_zpow_neg_eq r hd hx,
    iteratedDeriv_two_shiftDiff_zpow_neg_eq r hd hx,
    iteratedDeriv_three_shiftDiff_zpow_neg_eq r hd hx, negPowNum3_def]
  simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_add,
    Polynomial.eval_X, Polynomial.eval_C]
  set D : ℝ := x * (x + d)
  have hD : D ≠ 0 := (mul_pos hx (by linarith)).ne'
  set P : ℝ := D ^ r
  have hP : P ≠ 0 := pow_ne_zero r hD
  have hp1 : D ^ (r + 1) = P * D := by rw [pow_add, pow_one]
  have hp2 : D ^ (r + 2) = P * D ^ 2 := pow_add D r 2
  have hp3 : D ^ (r + 3) = P * D ^ 3 := pow_add D r 3
  have hp24 : D ^ (2 * r + 4) = P ^ 2 * D ^ 4 := by rw [pow_add, mul_comm 2 r, pow_mul]
  rw [hp1, hp2, hp3, hp24]
  field_simp [hD, hP]
  ring

private lemma natDegree_negPowNum3_le (r : ℕ) (d : ℝ) :
    (negPowNum3 r d).natDegree ≤ 2 * r + 2 := by
  obtain ⟨h1, _⟩ := natDegree_le_and_coeff_shiftPowDiffPoly d r
  obtain ⟨h2, _⟩ := natDegree_le_and_coeff_shiftPowDiffPoly d (r + 1)
  obtain ⟨h3, _⟩ := natDegree_le_and_coeff_shiftPowDiffPoly d (r + 2)
  have heq : negPowNum3 r d =
      Polynomial.C (3 * (r : ℝ) ^ 2 * (r + 1 : ℝ) ^ 2) * (shiftPowDiffPoly (r + 1) d) ^ 2 -
        Polynomial.C ((r : ℝ) ^ 2 * (r + 1 : ℝ) * (r + 2 : ℝ)) *
          (shiftPowDiffPoly (r + 2) d * shiftPowDiffPoly r d) := by
    simp only [negPowNum3_def, shiftPowDiffPoly]
    ring
  have hd_left : (Polynomial.C (3 * (r : ℝ) ^ 2 * (r + 1 : ℝ) ^ 2) *
      (shiftPowDiffPoly (r + 1) d) ^ 2).natDegree ≤ 2 * r + 2 :=
    (Polynomial.natDegree_C_mul_le _ _).trans
      ((natDegree_pow_le_of_le h2 2).trans (by omega))
  have hd_right : (Polynomial.C ((r : ℝ) ^ 2 * (r + 1 : ℝ) * (r + 2 : ℝ)) *
      (shiftPowDiffPoly (r + 2) d * shiftPowDiffPoly r d)).natDegree ≤ 2 * r + 2 :=
    (Polynomial.natDegree_C_mul_le _ _).trans
      (Polynomial.natDegree_mul_le.trans ((add_le_add h3 h1).trans (by omega)))
  rw [heq]
  exact (Polynomial.natDegree_sub_le _ _).trans (max_le hd_left hd_right)

/-- Exact coefficient of `X^{2r + 2}` in `negPowNum3 r d`. -/
theorem coeff_negPowNum3 (r : ℕ) (d : ℝ) :
    (negPowNum3 r d).coeff (2 * r + 2) =
      (r : ℝ) ^ 2 * (r + 1 : ℝ) ^ 2 * (r + 2 : ℝ) * (2 * r + 3 : ℝ) * d ^ 2 := by
  obtain ⟨h1, hc1⟩ := natDegree_le_and_coeff_shiftPowDiffPoly d r
  obtain ⟨h2, hc2⟩ := natDegree_le_and_coeff_shiftPowDiffPoly d (r + 1)
  obtain ⟨h3, hc3⟩ := natDegree_le_and_coeff_shiftPowDiffPoly d (r + 2)
  have heq : negPowNum3 r d =
      Polynomial.C (3 * (r : ℝ) ^ 2 * (r + 1 : ℝ) ^ 2) * (shiftPowDiffPoly (r + 1) d) ^ 2 -
        Polynomial.C ((r : ℝ) ^ 2 * (r + 1 : ℝ) * (r + 2 : ℝ)) *
          (shiftPowDiffPoly (r + 2) d * shiftPowDiffPoly r d) := by
    simp only [negPowNum3_def, shiftPowDiffPoly]
    ring
  have hpow : ((shiftPowDiffPoly (r + 1) d) ^ 2).coeff (2 * r + 2) =
      ((shiftPowDiffPoly (r + 1) d).coeff (r + 1)) ^ 2 := by
    simpa [Nat.mul_add] using coeff_pow_of_natDegree_le h2 2
  have hmul : (shiftPowDiffPoly (r + 2) d * shiftPowDiffPoly r d).coeff (2 * r + 2) =
      (shiftPowDiffPoly (r + 2) d).coeff (r + 2) * (shiftPowDiffPoly r d).coeff r := by
    have idx_eq : 2 * r + 2 = (r + 2) + r := by omega
    rw [idx_eq]
    exact coeff_mul_of_natDegree_le h3 h1
  rw [heq, Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_C_mul, hpow, hmul, hc1,
    hc2, hc3]
  push_cast
  ring

/-- For `r ≥ 1` and `d > 0`, `negPowNum3 r d` has degree `2r + 2`. -/
theorem natDegree_negPowNum3 {r : ℕ} (hr : 1 ≤ r) {d : ℝ} (hd : 0 < d) :
    (negPowNum3 r d).natDegree = 2 * r + 2 := by
  have hr0 : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
  have hpos : 0 < (negPowNum3 r d).coeff (2 * r + 2) := by
    rw [coeff_negPowNum3]
    positivity
  exact Polynomial.natDegree_eq_of_le_of_coeff_ne_zero (natDegree_negPowNum3_le r d) hpos.ne'

/-- For `r ≥ 1` and `d > 0`, `negPowNum3 r d` is a nonzero polynomial. -/
theorem negPowNum3_ne_zero {r : ℕ} (hr : 1 ≤ r) {d : ℝ} (hd : 0 < d) :
    negPowNum3 r d ≠ 0 := by
  intro h0
  have hdeg := natDegree_negPowNum3 hr hd
  rw [h0, Polynomial.natDegree_zero] at hdeg
  omega

/-- Polynomial numerator of
`10 f_d^{(1)}(x) f_d^{(2)}(x) f_d^{(3)}(x) - (f_d^{(1)}(x))^2 f_d^{(4)}(x) - 15 (f_d^{(2)}(x))^3`
over `(x(x + d))^{3r + 6}` for `f(x) = x^{-r}`. -/
noncomputable def negPowNum4 (r : ℕ) (d : ℝ) : Polynomial ℝ :=
  Polynomial.C ((r : ℝ) ^ 3 * (r + 1 : ℝ) * (r + 2 : ℝ) * (r + 3 : ℝ)) *
      ((Polynomial.X + Polynomial.C d) ^ (r + 1) - Polynomial.X ^ (r + 1)) ^ 2 *
      ((Polynomial.X + Polynomial.C d) ^ (r + 4) - Polynomial.X ^ (r + 4)) +
    Polynomial.C (15 * (r : ℝ) ^ 3 * (r + 1 : ℝ) ^ 3) *
      ((Polynomial.X + Polynomial.C d) ^ (r + 2) - Polynomial.X ^ (r + 2)) ^ 3 -
    Polynomial.C (10 * (r : ℝ) ^ 3 * (r + 1 : ℝ) ^ 2 * (r + 2 : ℝ)) *
      ((Polynomial.X + Polynomial.C d) ^ (r + 1) - Polynomial.X ^ (r + 1)) *
      ((Polynomial.X + Polynomial.C d) ^ (r + 2) - Polynomial.X ^ (r + 2)) *
      ((Polynomial.X + Polynomial.C d) ^ (r + 3) - Polynomial.X ^ (r + 3))

/-- Definitional unfolding of `negPowNum4`. -/
theorem negPowNum4_def (r : ℕ) (d : ℝ) :
    negPowNum4 r d =
      Polynomial.C ((r : ℝ) ^ 3 * (r + 1 : ℝ) * (r + 2 : ℝ) * (r + 3 : ℝ)) *
          ((Polynomial.X + Polynomial.C d) ^ (r + 1) - Polynomial.X ^ (r + 1)) ^ 2 *
          ((Polynomial.X + Polynomial.C d) ^ (r + 4) - Polynomial.X ^ (r + 4)) +
        Polynomial.C (15 * (r : ℝ) ^ 3 * (r + 1 : ℝ) ^ 3) *
          ((Polynomial.X + Polynomial.C d) ^ (r + 2) - Polynomial.X ^ (r + 2)) ^ 3 -
        Polynomial.C (10 * (r : ℝ) ^ 3 * (r + 1 : ℝ) ^ 2 * (r + 2 : ℝ)) *
          ((Polynomial.X + Polynomial.C d) ^ (r + 1) - Polynomial.X ^ (r + 1)) *
          ((Polynomial.X + Polynomial.C d) ^ (r + 2) - Polynomial.X ^ (r + 2)) *
          ((Polynomial.X + Polynomial.C d) ^ (r + 3) - Polynomial.X ^ (r + 3)) :=
  rfl

/-- Rational-function identity expressing
`10 f_d^{(1)}(x) f_d^{(2)}(x) f_d^{(3)}(x) - (f_d^{(1)}(x))^2 f_d^{(4)}(x) - 15 (f_d^{(2)}(x))^3`
as `(negPowNum4 r d).eval x / (x(x + d))^{3r + 6}` for `f(z) = z ^ (-(r : ℤ))`, `d > 0`, `x > 0`. -/
theorem invDeriv4Num_shiftDiff_zpow_neg_eq (r : ℕ) {d : ℝ} (hd : 0 < d) {x : ℝ} (hx : 0 < x) :
    10 * iteratedDeriv 1 (Real.shiftDiff (fun z : ℝ ↦ z ^ (-(r : ℤ))) d) x *
        iteratedDeriv 2 (Real.shiftDiff (fun z : ℝ ↦ z ^ (-(r : ℤ))) d) x *
        iteratedDeriv 3 (Real.shiftDiff (fun z : ℝ ↦ z ^ (-(r : ℤ))) d) x -
      (iteratedDeriv 1 (Real.shiftDiff (fun z : ℝ ↦ z ^ (-(r : ℤ))) d) x) ^ 2 *
        iteratedDeriv 4 (Real.shiftDiff (fun z : ℝ ↦ z ^ (-(r : ℤ))) d) x -
      15 * (iteratedDeriv 2 (Real.shiftDiff (fun z : ℝ ↦ z ^ (-(r : ℤ))) d) x) ^ 3 =
      (negPowNum4 r d).eval x / (x * (x + d)) ^ (3 * r + 6) := by
  rw [iteratedDeriv_one_shiftDiff_zpow_neg_eq r hd hx,
    iteratedDeriv_two_shiftDiff_zpow_neg_eq r hd hx,
    iteratedDeriv_three_shiftDiff_zpow_neg_eq r hd hx,
    iteratedDeriv_four_shiftDiff_zpow_neg_eq r hd hx, negPowNum4_def]
  simp only [Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_X, Polynomial.eval_C]
  set D : ℝ := x * (x + d)
  have hD : D ≠ 0 := (mul_pos hx (by linarith)).ne'
  set P : ℝ := D ^ r
  have hP : P ≠ 0 := pow_ne_zero r hD
  have hp1 : D ^ (r + 1) = P * D := by rw [pow_add, pow_one]
  have hp2 : D ^ (r + 2) = P * D ^ 2 := pow_add D r 2
  have hp3 : D ^ (r + 3) = P * D ^ 3 := pow_add D r 3
  have hp4 : D ^ (r + 4) = P * D ^ 4 := pow_add D r 4
  have hp36 : D ^ (3 * r + 6) = P ^ 3 * D ^ 6 := by rw [pow_add, mul_comm 3 r, pow_mul]
  rw [hp1, hp2, hp3, hp4, hp36]
  field_simp [hD, hP]
  ring

private lemma natDegree_negPowNum4_le (r : ℕ) (d : ℝ) :
    (negPowNum4 r d).natDegree ≤ 3 * r + 3 := by
  obtain ⟨h1, _⟩ := natDegree_le_and_coeff_shiftPowDiffPoly d r
  obtain ⟨h2, _⟩ := natDegree_le_and_coeff_shiftPowDiffPoly d (r + 1)
  obtain ⟨h3, _⟩ := natDegree_le_and_coeff_shiftPowDiffPoly d (r + 2)
  obtain ⟨h4, _⟩ := natDegree_le_and_coeff_shiftPowDiffPoly d (r + 3)
  have heq : negPowNum4 r d =
      Polynomial.C ((r : ℝ) ^ 3 * (r + 1 : ℝ) * (r + 2 : ℝ) * (r + 3 : ℝ)) *
          ((shiftPowDiffPoly r d) ^ 2 * shiftPowDiffPoly (r + 3) d) +
        Polynomial.C (15 * (r : ℝ) ^ 3 * (r + 1 : ℝ) ^ 3) * (shiftPowDiffPoly (r + 1) d) ^ 3 -
        Polynomial.C (10 * (r : ℝ) ^ 3 * (r + 1 : ℝ) ^ 2 * (r + 2 : ℝ)) *
          ((shiftPowDiffPoly r d * shiftPowDiffPoly (r + 1) d) * shiftPowDiffPoly (r + 2) d) := by
    simp only [negPowNum4_def, shiftPowDiffPoly]
    ring
  have hd_t1 : (Polynomial.C ((r : ℝ) ^ 3 * (r + 1 : ℝ) * (r + 2 : ℝ) * (r + 3 : ℝ)) *
      ((shiftPowDiffPoly r d) ^ 2 * shiftPowDiffPoly (r + 3) d)).natDegree ≤ 3 * r + 3 :=
    (Polynomial.natDegree_C_mul_le _ _).trans
      (Polynomial.natDegree_mul_le.trans
        ((add_le_add (natDegree_pow_le_of_le h1 2) h4).trans (by omega)))
  have hd_t2 : (Polynomial.C (15 * (r : ℝ) ^ 3 * (r + 1 : ℝ) ^ 3) *
      (shiftPowDiffPoly (r + 1) d) ^ 3).natDegree ≤ 3 * r + 3 :=
    (Polynomial.natDegree_C_mul_le _ _).trans
      ((natDegree_pow_le_of_le h2 3).trans (by omega))
  have hd_t3 : (Polynomial.C (10 * (r : ℝ) ^ 3 * (r + 1 : ℝ) ^ 2 * (r + 2 : ℝ)) *
      ((shiftPowDiffPoly r d * shiftPowDiffPoly (r + 1) d) *
        shiftPowDiffPoly (r + 2) d)).natDegree ≤ 3 * r + 3 :=
    (Polynomial.natDegree_C_mul_le _ _).trans
      (Polynomial.natDegree_mul_le.trans
        ((add_le_add (Polynomial.natDegree_mul_le.trans (add_le_add h1 h2)) h3).trans (by omega)))
  rw [heq]
  exact (Polynomial.natDegree_sub_le _ _).trans
    (max_le ((Polynomial.natDegree_add_le _ _).trans (max_le hd_t1 hd_t2)) hd_t3)

/-- Exact coefficient of `X^{3r + 3}` in `negPowNum4 r d`. -/
theorem coeff_negPowNum4 (r : ℕ) (d : ℝ) :
    (negPowNum4 r d).coeff (3 * r + 3) =
      (r : ℝ) ^ 3 * (r + 1 : ℝ) ^ 3 * (r + 2 : ℝ) * (2 * r + 3 : ℝ) * (3 * r + 4 : ℝ) *
        d ^ 3 := by
  obtain ⟨h1, hc1⟩ := natDegree_le_and_coeff_shiftPowDiffPoly d r
  obtain ⟨h2, hc2⟩ := natDegree_le_and_coeff_shiftPowDiffPoly d (r + 1)
  obtain ⟨h3, hc3⟩ := natDegree_le_and_coeff_shiftPowDiffPoly d (r + 2)
  obtain ⟨h4, hc4⟩ := natDegree_le_and_coeff_shiftPowDiffPoly d (r + 3)
  have heq : negPowNum4 r d =
      Polynomial.C ((r : ℝ) ^ 3 * (r + 1 : ℝ) * (r + 2 : ℝ) * (r + 3 : ℝ)) *
          ((shiftPowDiffPoly r d) ^ 2 * shiftPowDiffPoly (r + 3) d) +
        Polynomial.C (15 * (r : ℝ) ^ 3 * (r + 1 : ℝ) ^ 3) * (shiftPowDiffPoly (r + 1) d) ^ 3 -
        Polynomial.C (10 * (r : ℝ) ^ 3 * (r + 1 : ℝ) ^ 2 * (r + 2 : ℝ)) *
          ((shiftPowDiffPoly r d * shiftPowDiffPoly (r + 1) d) * shiftPowDiffPoly (r + 2) d) := by
    simp only [negPowNum4_def, shiftPowDiffPoly]
    ring
  have ht1 : ((shiftPowDiffPoly r d) ^ 2 * shiftPowDiffPoly (r + 3) d).coeff (3 * r + 3) =
      ((shiftPowDiffPoly r d).coeff r) ^ 2 * (shiftPowDiffPoly (r + 3) d).coeff (r + 3) := by
    have idx_eq : 3 * r + 3 = 2 * r + (r + 3) := by omega
    rw [idx_eq, coeff_mul_of_natDegree_le (natDegree_pow_le_of_le h1 2) h4,
      coeff_pow_of_natDegree_le h1 2]
  have ht2 : ((shiftPowDiffPoly (r + 1) d) ^ 3).coeff (3 * r + 3) =
      ((shiftPowDiffPoly (r + 1) d).coeff (r + 1)) ^ 3 := by
    simpa [Nat.mul_add] using coeff_pow_of_natDegree_le h2 3
  have ht3 : ((shiftPowDiffPoly r d * shiftPowDiffPoly (r + 1) d) *
      shiftPowDiffPoly (r + 2) d).coeff (3 * r + 3) =
      (shiftPowDiffPoly r d).coeff r * (shiftPowDiffPoly (r + 1) d).coeff (r + 1) *
        (shiftPowDiffPoly (r + 2) d).coeff (r + 2) := by
    have idx_eq : 3 * r + 3 = (r + (r + 1)) + (r + 2) := by omega
    rw [idx_eq, coeff_mul_of_natDegree_le (Polynomial.natDegree_mul_le.trans (add_le_add h1 h2)) h3,
      coeff_mul_of_natDegree_le h1 h2]
  rw [heq, Polynomial.coeff_sub, Polynomial.coeff_add, Polynomial.coeff_C_mul,
    Polynomial.coeff_C_mul, Polynomial.coeff_C_mul, ht1, ht2, ht3, hc1, hc2, hc3, hc4]
  push_cast
  ring

/-- For `r ≥ 1` and `d > 0`, `negPowNum4 r d` has degree `3r + 3`. -/
theorem natDegree_negPowNum4 {r : ℕ} (hr : 1 ≤ r) {d : ℝ} (hd : 0 < d) :
    (negPowNum4 r d).natDegree = 3 * r + 3 := by
  have hr0 : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
  have hpos : 0 < (negPowNum4 r d).coeff (3 * r + 3) := by
    rw [coeff_negPowNum4]
    positivity
  exact Polynomial.natDegree_eq_of_le_of_coeff_ne_zero (natDegree_negPowNum4_le r d) hpos.ne'

/-- For `r ≥ 1` and `d > 0`, `negPowNum4 r d` is a nonzero polynomial. -/
theorem negPowNum4_ne_zero {r : ℕ} (hr : 1 ≤ r) {d : ℝ} (hd : 0 < d) :
    negPowNum4 r d ≠ 0 := by
  intro h0
  have hdeg := natDegree_negPowNum4 hr hd
  rw [h0, Polynomial.natDegree_zero] at hdeg
  omega

private lemma encard_image_zero_le_natDegree {V : Set ℝ} {h g : ℝ → ℝ} {k : ℕ}
    {P : Polynomial ℝ} (hP : P ≠ 0)
    (himp : ∀ x ∈ V, iteratedDeriv k g (h x) = 0 → P.eval x = 0) :
    {y ∈ h '' V | iteratedDeriv k g y = 0}.encard ≤ (P.natDegree : ℕ∞) := by
  classical
  have hsub1 : {y ∈ h '' V | iteratedDeriv k g y = 0} ⊆ h '' {x : ℝ | P.eval x = 0} := by
    rintro _ ⟨⟨x, hx, rfl⟩, hzero⟩
    exact ⟨x, himp x hx hzero, rfl⟩
  have hsub2 : {x : ℝ | P.eval x = 0} ⊆ (↑(P.roots.toFinset) : Set ℝ) := by
    intro x hx
    rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hP]
    exact hx
  calc {y ∈ h '' V | iteratedDeriv k g y = 0}.encard
      ≤ (h '' {x : ℝ | P.eval x = 0}).encard := Set.encard_le_encard hsub1
    _ ≤ {x : ℝ | P.eval x = 0}.encard := Set.encard_image_le _ _
    _ ≤ (↑(P.roots.toFinset) : Set ℝ).encard := Set.encard_le_encard hsub2
    _ = (P.roots.toFinset.card : ℕ∞) := Set.encard_coe_eq_coe_finsetCard _
    _ ≤ (P.roots.card : ℕ∞) := by exact_mod_cast Multiset.toFinset_card_le P.roots
    _ ≤ (P.natDegree : ℕ∞) := by exact_mod_cast Polynomial.card_roots' P

/-- Combined derivative-zero count bound for negative integer powers: for any integer `r ≥ 1` and
step `d > 0`, the first four derivatives of `Function.invFunOn` of the forward shift difference of
`x ↦ x ^ (-(r : ℤ))` on `(0, ∞)` have a combined total of at most `6r + 6` zeroes on its range. -/
theorem zpow_neg_shiftDiff_invFunOn_deriv_zero_encard_le
    {r : ℕ} (hr : 1 ≤ r) {d : ℝ} (hd : 0 < d) :
    ∑ k ∈ Finset.Icc 1 4,
      {y ∈ Real.shiftDiff (fun x : ℝ ↦ x ^ (-(r : ℤ))) d '' (Set.Ioi 0).shiftDomain d |
        iteratedDeriv k
          (Function.invFunOn (Real.shiftDiff (fun x : ℝ ↦ x ^ (-(r : ℤ))) d)
            ((Set.Ioi 0).shiftDomain d)) y = 0}.encard ≤ ((6 * r + 6 : ℕ) : ℕ∞) := by
  set f : ℝ → ℝ := fun x ↦ x ^ (-(r : ℤ))
  set V : Set ℝ := (Set.Ioi (0 : ℝ)).shiftDomain d
  set h : ℝ → ℝ := Real.shiftDiff f d
  set g : ℝ → ℝ := Function.invFunOn h V
  have hV : IsOpen V := isOpen_Ioi.shiftDomain d
  have hh : ContDiffOn ℝ 4 h V := Real.contDiffOn_shiftDiff (contDiffOn_four_Ioi_zpow_neg hr) d
  have hinj : Set.InjOn h V := (strictConvexOn_Ioi_zpow_neg hr).injOn_shiftDiff hd
  have hderiv : ∀ z ∈ V, deriv h z ≠ 0 := fun z hz ↦
    (deriv_shiftDiff_zpow_neg_pos hr hd hz.1).ne'
  have h1 : {y ∈ h '' V | iteratedDeriv 1 g y = 0}.encard = 0 := by
    rw [Set.encard_eq_zero, Set.eq_empty_iff_forall_notMem]
    rintro _ ⟨⟨x, hx, rfl⟩, hy0⟩
    rw [Real.iteratedDeriv_one_invFunOn hV hh hinj hderiv hx, iteratedDeriv_one] at hy0
    exact (one_div_ne_zero (hderiv x hx)) hy0
  have h2 : {y ∈ h '' V | iteratedDeriv 2 g y = 0}.encard ≤ ((r + 1 : ℕ) : ℕ∞) := by
    rw [← natDegree_negPowNum2 hr hd]
    refine encard_image_zero_le_natDegree (negPowNum2_ne_zero hr hd) fun x hx hy0 ↦ ?_
    rw [Real.iteratedDeriv_two_invFunOn hV hh hinj hderiv hx,
      neg_iteratedDeriv_two_shiftDiff_zpow_neg r hd hx.1] at hy0
    have h1ne : (iteratedDeriv 1 h x) ^ 3 ≠ 0 :=
      pow_ne_zero 3 (by simpa [iteratedDeriv_one] using hderiv x hx)
    have hnum := (div_eq_zero_iff.1 hy0).resolve_right h1ne
    have hden : (x * (x + d)) ^ (r + 2) ≠ 0 :=
      pow_ne_zero (r + 2) (mul_pos hx.1 hx.2).ne'
    exact (div_eq_zero_iff.1 hnum).resolve_right hden
  have h3 : {y ∈ h '' V | iteratedDeriv 3 g y = 0}.encard ≤ ((2 * r + 2 : ℕ) : ℕ∞) := by
    rw [← natDegree_negPowNum3 hr hd]
    refine encard_image_zero_le_natDegree (negPowNum3_ne_zero hr hd) fun x hx hy0 ↦ ?_
    rw [Real.iteratedDeriv_three_invFunOn hV hh hinj hderiv hx,
      invDeriv3Num_shiftDiff_zpow_neg_eq r hd hx.1] at hy0
    have h1ne : (iteratedDeriv 1 h x) ^ 5 ≠ 0 :=
      pow_ne_zero 5 (by simpa [iteratedDeriv_one] using hderiv x hx)
    have hnum := (div_eq_zero_iff.1 hy0).resolve_right h1ne
    have hden : (x * (x + d)) ^ (2 * r + 4) ≠ 0 :=
      pow_ne_zero (2 * r + 4) (mul_pos hx.1 hx.2).ne'
    exact (div_eq_zero_iff.1 hnum).resolve_right hden
  have h4 : {y ∈ h '' V | iteratedDeriv 4 g y = 0}.encard ≤ ((3 * r + 3 : ℕ) : ℕ∞) := by
    rw [← natDegree_negPowNum4 hr hd]
    refine encard_image_zero_le_natDegree (negPowNum4_ne_zero hr hd) fun x hx hy0 ↦ ?_
    rw [Real.iteratedDeriv_four_invFunOn hV hh hinj hderiv hx,
      invDeriv4Num_shiftDiff_zpow_neg_eq r hd hx.1] at hy0
    have h1ne : (iteratedDeriv 1 h x) ^ 7 ≠ 0 :=
      pow_ne_zero 7 (by simpa [iteratedDeriv_one] using hderiv x hx)
    have hnum := (div_eq_zero_iff.1 hy0).resolve_right h1ne
    have hden : (x * (x + d)) ^ (3 * r + 6) ≠ 0 :=
      pow_ne_zero (3 * r + 6) (mul_pos hx.1 hx.2).ne'
    exact (div_eq_zero_iff.1 hnum).resolve_right hden
  have hIcc : (Finset.Icc 1 4 : Finset ℕ) = {1, 2, 3, 4} := by decide
  rw [hIcc]
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Nat.reduceEqDiff,
    not_false_eq_true, or_self, Finset.sum_singleton, h1, zero_add]
  calc {y ∈ h '' V | iteratedDeriv 2 g y = 0}.encard +
        ({y ∈ h '' V | iteratedDeriv 3 g y = 0}.encard +
          {y ∈ h '' V | iteratedDeriv 4 g y = 0}.encard)
      ≤ ((r + 1 : ℕ) : ℕ∞) + (((2 * r + 2 : ℕ) : ℕ∞) + ((3 * r + 3 : ℕ) : ℕ∞)) :=
        add_le_add h2 (add_le_add h3 h4)
    _ = ((6 * r + 6 : ℕ) : ℕ∞) := by
        norm_cast
        omega

/-- Sign-reflection invariance of iterated sumsets under `x ↦ x ^ (-(r : ℤ))`: negating the
elements of `B` before applying `x ↦ x ^ (-(r : ℤ))` either leaves the image unchanged (`r` even)
or negates every image element (`r` odd), preserving `#(k • ...)`. -/
theorem card_nsmul_image_zpow_neg_neg (k r : ℕ) (B : Finset ℝ) :
    #(k • (B.image Neg.neg).image (fun x ↦ x ^ (-(r : ℤ)))) =
      #(k • B.image (fun x ↦ x ^ (-(r : ℤ)))) := by
  rw [Finset.image_image]
  rcases Nat.even_or_odd r with hr | hr
  · have heq : ((fun x : ℝ ↦ x ^ (-(r : ℤ))) ∘ Neg.neg) = fun x : ℝ ↦ x ^ (-(r : ℤ)) := by
      ext x
      simp only [Function.comp_apply, zpow_neg, zpow_natCast, hr.neg_pow]
    rw [heq]
  · have heq : ((fun x : ℝ ↦ x ^ (-(r : ℤ))) ∘ Neg.neg) = fun x : ℝ ↦ -(x ^ (-(r : ℤ))) := by
      ext x
      simp only [Function.comp_apply, zpow_neg, zpow_natCast, hr.neg_pow, inv_neg]
    rw [heq, card_nsmul_image_neg]

end Papers.arxiv_2609_15265
