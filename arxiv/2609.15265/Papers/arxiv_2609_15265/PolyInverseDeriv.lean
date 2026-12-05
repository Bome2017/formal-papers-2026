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
public import Mathlib.Algebra.Polynomial.Derivative

import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Convex.Deriv

/-!
# Polynomial Shift-Difference Inverse Derivative Formulas and Numerator Degrees

This module formalizes the inverse-derivative formulas `\eqref{d1}`--`\eqref{d4}` for forward shift
differences `f_d(x) = f(x + d) - f(x)`, together with the numerator polynomials and exact
leading-term calculations for degree-`m ≥ 3` real polynomials `f`.

## Main declarations

* `Papers.arxiv_2609_15265.shiftDiff_invFunOn_deriv_one`,
  `Papers.arxiv_2609_15265.shiftDiff_invFunOn_deriv_two`,
  `Papers.arxiv_2609_15265.shiftDiff_invFunOn_deriv_three`,
  `Papers.arxiv_2609_15265.shiftDiff_invFunOn_deriv_four`: explicit first through fourth
  derivative formulas for `Function.invFunOn (Real.shiftDiff f d) (I.shiftDomain d)` at
  `Real.shiftDiff f d x`.
* `Papers.arxiv_2609_15265.deriv_shiftDiff_ne_zero`,
  `Papers.arxiv_2609_15265.deriv_shiftDiff_eval_ne_zero`: strict convexity or strict concavity on
  an open set `I` ensures `deriv (Real.shiftDiff f d) z ≠ 0` on `I.shiftDomain d` for `0 < d`.
* `Papers.arxiv_2609_15265.polyShiftDiff`, `Papers.arxiv_2609_15265.polyShiftDiff_def`,
  `Papers.arxiv_2609_15265.eval_polyShiftDiff`,
  `Papers.arxiv_2609_15265.iteratedDeriv_shiftDiff_eval`: polynomial representation of
  `Real.shiftDiff f.eval d` and its iterated derivatives.
* `Papers.arxiv_2609_15265.polyInvDerivNum2`, `Papers.arxiv_2609_15265.polyInvDerivNum3`,
  `Papers.arxiv_2609_15265.polyInvDerivNum4`: numerator polynomials of the second, third, and
  fourth derivatives of `f_d⁻¹`, with `_def` and `eval_` APIs.
* `Papers.arxiv_2609_15265.coeff_polyShiftDiff_pred`,
  `Papers.arxiv_2609_15265.coeff_polyInvDerivNum2`,
  `Papers.arxiv_2609_15265.coeff_polyInvDerivNum3`,
  `Papers.arxiv_2609_15265.coeff_polyInvDerivNum4`: exact degrees, leading coefficients, and
  nonvanishing of the shift-difference and numerator polynomials for `f.natDegree = m ≥ 3` and
  `0 < d`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2609.15265`), lines 155--195:

* `\label{d1}`--`\label{d4}` (lines 157--164): `shiftDiff_invFunOn_deriv_one`,
  `shiftDiff_invFunOn_deriv_two`, `shiftDiff_invFunOn_deriv_three`,
  `shiftDiff_invFunOn_deriv_four`, `deriv_shiftDiff_ne_zero`, `deriv_shiftDiff_eval_ne_zero`
* Proof of `\label{generalpoly}`, polynomial numerator analysis (lines 180--195):
  `polyShiftDiff`, `iteratedDeriv_shiftDiff_eval`, `polyInvDerivNum2`, `polyInvDerivNum3`,
  `polyInvDerivNum4`, `coeff_polyShiftDiff_pred`, `coeff_polyInvDerivNum2`,
  `coeff_polyInvDerivNum3`, `coeff_polyInvDerivNum4`

## Formalization Notes

None.
-/

@[expose] public section

open scoped ContDiff Finset Topology

namespace Papers.arxiv_2609_15265

/-! ### Shift-Difference Inverse Derivative Formulas -/

/-- Injectivity helper for `Real.shiftDiff f d` under strict convexity or strict concavity. -/
private lemma injOn_shiftDiff_of_convex_or_concave {I : Set ℝ} {f : ℝ → ℝ}
    (hf : StrictConvexOn ℝ I f ∨ StrictConcaveOn ℝ I f) {d : ℝ} (hd : 0 < d) :
    Set.InjOn (Real.shiftDiff f d) (I.shiftDomain d) :=
  hf.elim (fun h ↦ h.injOn_shiftDiff hd) (fun h ↦ h.injOn_shiftDiff hd)

/-- First derivative of the inverse of `Real.shiftDiff f d` on `I.shiftDomain d` at
`Real.shiftDiff f d x`. -/
theorem shiftDiff_invFunOn_deriv_one {I : Set ℝ} {f : ℝ → ℝ}
    (hI : IsOpen I) (hf4 : ContDiffOn ℝ 4 f I)
    (hf : StrictConvexOn ℝ I f ∨ StrictConcaveOn ℝ I f) {d : ℝ} (hd : 0 < d)
    (hderiv : ∀ z ∈ I.shiftDomain d, deriv (Real.shiftDiff f d) z ≠ 0)
    {x : ℝ} (hx : x ∈ I.shiftDomain d) :
    iteratedDeriv 1 (Function.invFunOn (Real.shiftDiff f d) (I.shiftDomain d))
        (Real.shiftDiff f d x) =
      1 / iteratedDeriv 1 (Real.shiftDiff f d) x :=
  Real.iteratedDeriv_one_invFunOn (hI.shiftDomain d) (Real.contDiffOn_shiftDiff hf4 d)
    (injOn_shiftDiff_of_convex_or_concave hf hd) hderiv hx

/-- Second derivative of the inverse of `Real.shiftDiff f d` on `I.shiftDomain d` at
`Real.shiftDiff f d x`. -/
theorem shiftDiff_invFunOn_deriv_two {I : Set ℝ} {f : ℝ → ℝ}
    (hI : IsOpen I) (hf4 : ContDiffOn ℝ 4 f I)
    (hf : StrictConvexOn ℝ I f ∨ StrictConcaveOn ℝ I f) {d : ℝ} (hd : 0 < d)
    (hderiv : ∀ z ∈ I.shiftDomain d, deriv (Real.shiftDiff f d) z ≠ 0)
    {x : ℝ} (hx : x ∈ I.shiftDomain d) :
    iteratedDeriv 2 (Function.invFunOn (Real.shiftDiff f d) (I.shiftDomain d))
        (Real.shiftDiff f d x) =
      -iteratedDeriv 2 (Real.shiftDiff f d) x / (iteratedDeriv 1 (Real.shiftDiff f d) x) ^ 3 :=
  Real.iteratedDeriv_two_invFunOn (hI.shiftDomain d) (Real.contDiffOn_shiftDiff hf4 d)
    (injOn_shiftDiff_of_convex_or_concave hf hd) hderiv hx

/-- Third derivative of the inverse of `Real.shiftDiff f d` on `I.shiftDomain d` at
`Real.shiftDiff f d x`. -/
theorem shiftDiff_invFunOn_deriv_three {I : Set ℝ} {f : ℝ → ℝ}
    (hI : IsOpen I) (hf4 : ContDiffOn ℝ 4 f I)
    (hf : StrictConvexOn ℝ I f ∨ StrictConcaveOn ℝ I f) {d : ℝ} (hd : 0 < d)
    (hderiv : ∀ z ∈ I.shiftDomain d, deriv (Real.shiftDiff f d) z ≠ 0)
    {x : ℝ} (hx : x ∈ I.shiftDomain d) :
    iteratedDeriv 3 (Function.invFunOn (Real.shiftDiff f d) (I.shiftDomain d))
        (Real.shiftDiff f d x) =
      (-iteratedDeriv 3 (Real.shiftDiff f d) x * iteratedDeriv 1 (Real.shiftDiff f d) x +
          3 * (iteratedDeriv 2 (Real.shiftDiff f d) x) ^ 2) /
        (iteratedDeriv 1 (Real.shiftDiff f d) x) ^ 5 :=
  Real.iteratedDeriv_three_invFunOn (hI.shiftDomain d) (Real.contDiffOn_shiftDiff hf4 d)
    (injOn_shiftDiff_of_convex_or_concave hf hd) hderiv hx

/-- Fourth derivative of the inverse of `Real.shiftDiff f d` on `I.shiftDomain d` at
`Real.shiftDiff f d x`. -/
theorem shiftDiff_invFunOn_deriv_four {I : Set ℝ} {f : ℝ → ℝ}
    (hI : IsOpen I) (hf4 : ContDiffOn ℝ 4 f I)
    (hf : StrictConvexOn ℝ I f ∨ StrictConcaveOn ℝ I f) {d : ℝ} (hd : 0 < d)
    (hderiv : ∀ z ∈ I.shiftDomain d, deriv (Real.shiftDiff f d) z ≠ 0)
    {x : ℝ} (hx : x ∈ I.shiftDomain d) :
    iteratedDeriv 4 (Function.invFunOn (Real.shiftDiff f d) (I.shiftDomain d))
        (Real.shiftDiff f d x) =
      (10 * iteratedDeriv 1 (Real.shiftDiff f d) x * iteratedDeriv 2 (Real.shiftDiff f d) x *
            iteratedDeriv 3 (Real.shiftDiff f d) x -
          (iteratedDeriv 1 (Real.shiftDiff f d) x) ^ 2 *
            iteratedDeriv 4 (Real.shiftDiff f d) x -
          15 * (iteratedDeriv 2 (Real.shiftDiff f d) x) ^ 3) /
        (iteratedDeriv 1 (Real.shiftDiff f d) x) ^ 7 :=
  Real.iteratedDeriv_four_invFunOn (hI.shiftDomain d) (Real.contDiffOn_shiftDiff hf4 d)
    (injOn_shiftDiff_of_convex_or_concave hf hd) hderiv hx

/-- On an open set `I ⊆ ℝ`, if `f` is differentiable on `I` and strictly convex or strictly concave
on `I`, then `deriv (Real.shiftDiff f d) z ≠ 0` for every `0 < d` and `z ∈ I.shiftDomain d`. -/
theorem deriv_shiftDiff_ne_zero {I : Set ℝ} {f : ℝ → ℝ}
    (hI : IsOpen I) (hf_diff : DifferentiableOn ℝ f I)
    (hf : StrictConvexOn ℝ I f ∨ StrictConcaveOn ℝ I f) {d : ℝ} (hd : 0 < d)
    {z : ℝ} (hz : z ∈ I.shiftDomain d) :
    deriv (Real.shiftDiff f d) z ≠ 0 := by
  have hdiff_at : ∀ w ∈ I, DifferentiableAt ℝ f w :=
    fun w hw ↦ hf_diff.differentiableAt (hI.mem_nhds hw)
  have hiter : iteratedDeriv 1 (Real.shiftDiff f d) z = Real.shiftDiff (iteratedDeriv 1 f) d z :=
    Real.iteratedDeriv_shiftDiff_of_differentiableOn hI
      (fun j hj ↦ by
        obtain rfl : j = 0 := by omega
        simpa using hf_diff) d hz
  simp only [iteratedDeriv_one, Real.shiftDiff_apply] at hiter
  rw [hiter]
  have hlt : z < z + d := by linarith
  rcases hf with hcvx | hcnc
  · have hmono := hcvx.strictMonoOn_deriv hdiff_at hz.1 hz.2 hlt
    linarith
  · have hdiff_neg : ∀ w ∈ I, DifferentiableAt ℝ (-f) w := fun w hw ↦ (hdiff_at w hw).neg
    have hmono := hcnc.neg.strictMonoOn_deriv hdiff_neg hz.1 hz.2 hlt
    simp only [deriv.neg] at hmono
    linarith

/-- For any polynomial `f : Polynomial ℝ` that is strictly convex or strictly concave on an open set
`I ⊆ ℝ` and any step `0 < d`, `deriv (Real.shiftDiff f.eval d)` never vanishes on
`I.shiftDomain d`. -/
theorem deriv_shiftDiff_eval_ne_zero {f : Polynomial ℝ} {I : Set ℝ}
    (hI : IsOpen I) (hf : StrictConvexOn ℝ I f.eval ∨ StrictConcaveOn ℝ I f.eval)
    {d : ℝ} (hd : 0 < d) {z : ℝ} (hz : z ∈ I.shiftDomain d) :
    deriv (Real.shiftDiff f.eval d) z ≠ 0 :=
  deriv_shiftDiff_ne_zero hI f.differentiable.differentiableOn hf hd hz

/-! ### Polynomial Shift Differences and Inverse-Derivative Numerator Polynomials -/

/-- Forward shift difference `f(X + d) - f(X)` of a real polynomial `f` with step `d`. -/
noncomputable def polyShiftDiff (f : Polynomial ℝ) (d : ℝ) : Polynomial ℝ :=
  f.comp (Polynomial.X + Polynomial.C d) - f

/-- Explicit formula for `polyShiftDiff`. -/
theorem polyShiftDiff_def (f : Polynomial ℝ) (d : ℝ) :
    polyShiftDiff f d = f.comp (Polynomial.X + Polynomial.C d) - f :=
  rfl

@[simp, grind =]
theorem eval_polyShiftDiff (f : Polynomial ℝ) (d x : ℝ) :
    (polyShiftDiff f d).eval x = Real.shiftDiff f.eval d x := by
  simp [polyShiftDiff_def, Real.shiftDiff_apply]

/-- Iterated derivatives of `p.eval` agree with evaluation of iterated formal derivatives of `p`. -/
private lemma iteratedDeriv_poly_eval (p : Polynomial ℝ) (k : ℕ) (x : ℝ) :
    iteratedDeriv k p.eval x = (Polynomial.derivative^[k] p).eval x := by
  induction k generalizing x with
  | zero => simp
  | succ n ih =>
    have heq : iteratedDeriv n p.eval = (Polynomial.derivative^[n] p).eval := funext (ih ·)
    rw [iteratedDeriv_succ, heq, Polynomial.deriv, Function.iterate_succ_apply']

/-- The `k`-th iterated derivative of `Real.shiftDiff f.eval d` at `x` equals the evaluation at `x`
of the `k`-th formal derivative of `polyShiftDiff f d`. -/
theorem iteratedDeriv_shiftDiff_eval (f : Polynomial ℝ) (d : ℝ) (k : ℕ) (x : ℝ) :
    iteratedDeriv k (Real.shiftDiff f.eval d) x =
      (Polynomial.derivative^[k] (polyShiftDiff f d)).eval x := by
  have hfun : Real.shiftDiff f.eval d = (polyShiftDiff f d).eval :=
    funext fun z ↦ (eval_polyShiftDiff f d z).symm
  rw [hfun, iteratedDeriv_poly_eval]

/-- Numerator polynomial `-(f_d)''` of the second derivative of `f_d⁻¹`. -/
noncomputable def polyInvDerivNum2 (f : Polynomial ℝ) (d : ℝ) : Polynomial ℝ :=
  -(Polynomial.derivative^[2] (polyShiftDiff f d))

/-- Explicit formula for `polyInvDerivNum2`. -/
theorem polyInvDerivNum2_def (f : Polynomial ℝ) (d : ℝ) :
    polyInvDerivNum2 f d = -(Polynomial.derivative^[2] (polyShiftDiff f d)) :=
  rfl

@[simp, grind =]
theorem eval_polyInvDerivNum2 (f : Polynomial ℝ) (d x : ℝ) :
    (polyInvDerivNum2 f d).eval x = -iteratedDeriv 2 (Real.shiftDiff f.eval d) x := by
  rw [polyInvDerivNum2_def, Polynomial.eval_neg, ← iteratedDeriv_shiftDiff_eval]

/-- Numerator polynomial `-(f_d)''' (f_d)' + 3 ((f_d)'')^2` of the third derivative of `f_d⁻¹`. -/
noncomputable def polyInvDerivNum3 (f : Polynomial ℝ) (d : ℝ) : Polynomial ℝ :=
  -(Polynomial.derivative^[3] (polyShiftDiff f d)) * Polynomial.derivative (polyShiftDiff f d) +
    3 * (Polynomial.derivative^[2] (polyShiftDiff f d)) ^ 2

/-- Explicit formula for `polyInvDerivNum3`. -/
theorem polyInvDerivNum3_def (f : Polynomial ℝ) (d : ℝ) :
    polyInvDerivNum3 f d =
      -(Polynomial.derivative^[3] (polyShiftDiff f d)) *
          Polynomial.derivative (polyShiftDiff f d) +
        3 * (Polynomial.derivative^[2] (polyShiftDiff f d)) ^ 2 :=
  rfl

@[simp, grind =]
theorem eval_polyInvDerivNum3 (f : Polynomial ℝ) (d x : ℝ) :
    (polyInvDerivNum3 f d).eval x =
      -iteratedDeriv 3 (Real.shiftDiff f.eval d) x *
          iteratedDeriv 1 (Real.shiftDiff f.eval d) x +
        3 * (iteratedDeriv 2 (Real.shiftDiff f.eval d) x) ^ 2 := by
  have hd1 : (Polynomial.derivative (polyShiftDiff f d)).eval x =
      iteratedDeriv 1 (Real.shiftDiff f.eval d) x := by
    rw [iteratedDeriv_shiftDiff_eval, Function.iterate_one]
  rw [polyInvDerivNum3_def]
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_neg, Polynomial.eval_ofNat,
    Polynomial.eval_pow, hd1, ← iteratedDeriv_shiftDiff_eval]

/-- Numerator polynomial `10 (f_d)' (f_d)'' (f_d)''' - ((f_d)')^2 (f_d)'''' - 15 ((f_d)'')^3` of the
fourth derivative of `f_d⁻¹`. -/
noncomputable def polyInvDerivNum4 (f : Polynomial ℝ) (d : ℝ) : Polynomial ℝ :=
  10 * Polynomial.derivative (polyShiftDiff f d) *
      Polynomial.derivative^[2] (polyShiftDiff f d) *
      Polynomial.derivative^[3] (polyShiftDiff f d) -
    (Polynomial.derivative (polyShiftDiff f d)) ^ 2 *
      Polynomial.derivative^[4] (polyShiftDiff f d) -
    15 * (Polynomial.derivative^[2] (polyShiftDiff f d)) ^ 3

/-- Explicit formula for `polyInvDerivNum4`. -/
theorem polyInvDerivNum4_def (f : Polynomial ℝ) (d : ℝ) :
    polyInvDerivNum4 f d =
      10 * Polynomial.derivative (polyShiftDiff f d) *
          Polynomial.derivative^[2] (polyShiftDiff f d) *
          Polynomial.derivative^[3] (polyShiftDiff f d) -
        (Polynomial.derivative (polyShiftDiff f d)) ^ 2 *
          Polynomial.derivative^[4] (polyShiftDiff f d) -
        15 * (Polynomial.derivative^[2] (polyShiftDiff f d)) ^ 3 :=
  rfl

@[simp, grind =]
theorem eval_polyInvDerivNum4 (f : Polynomial ℝ) (d x : ℝ) :
    (polyInvDerivNum4 f d).eval x =
      10 * iteratedDeriv 1 (Real.shiftDiff f.eval d) x *
          iteratedDeriv 2 (Real.shiftDiff f.eval d) x *
          iteratedDeriv 3 (Real.shiftDiff f.eval d) x -
        (iteratedDeriv 1 (Real.shiftDiff f.eval d) x) ^ 2 *
          iteratedDeriv 4 (Real.shiftDiff f.eval d) x -
        15 * (iteratedDeriv 2 (Real.shiftDiff f.eval d) x) ^ 3 := by
  have hd1 : (Polynomial.derivative (polyShiftDiff f d)).eval x =
      iteratedDeriv 1 (Real.shiftDiff f.eval d) x := by
    rw [iteratedDeriv_shiftDiff_eval, Function.iterate_one]
  rw [polyInvDerivNum4_def]
  simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_pow,
    hd1, ← iteratedDeriv_shiftDiff_eval]

/-! ### Leading Coefficients, Degrees, and Zero-Count Bounds -/

/-- For a polynomial `f` of degree `m ≥ 3` and step `0 < d`, `polyShiftDiff f d` has degree `m - 1`
and leading coefficient `f.coeff m * m * d`. -/
theorem coeff_polyShiftDiff_pred {f : Polynomial ℝ} {m : ℕ}
    (hdeg : f.natDegree = m) (hm : 3 ≤ m) {d : ℝ} (hd : 0 < d) :
    (polyShiftDiff f d).natDegree = m - 1 ∧
      (polyShiftDiff f d).coeff (m - 1) = f.coeff m * (m : ℝ) * d := by
  have hf_ne : f ≠ 0 := by
    rintro rfl
    simp at hdeg
    omega
  have hfm_ne : f.coeff m ≠ 0 := by
    rw [← hdeg, ← Polynomial.leadingCoeff]
    exact Polynomial.leadingCoeff_ne_zero.2 hf_ne
  have hcoeff_eq : ∀ n : ℕ,
      (polyShiftDiff f d).coeff n = (Polynomial.hasseDeriv n f).eval d - f.coeff n := fun n ↦ by
    rw [polyShiftDiff_def, ← Polynomial.taylor_apply, Polynomial.coeff_sub, Polynomial.taylor_coeff]
  have hle : (polyShiftDiff f d).natDegree ≤ m - 1 := by
    refine Polynomial.natDegree_le_iff_coeff_eq_zero.2 fun n hn ↦ ?_
    rw [hcoeff_eq]
    rcases (by omega : n = m ∨ m < n) with rfl | hgt
    · rw [← hdeg, Polynomial.hasseDeriv_natDegree_eq_C, Polynomial.eval_C,
        Polynomial.leadingCoeff, sub_self]
    · rw [Polynomial.hasseDeriv_eq_zero_of_lt_natDegree f n (hdeg ▸ hgt), Polynomial.eval_zero,
        Polynomial.coeff_eq_zero_of_natDegree_lt (hdeg ▸ hgt), sub_zero]
  have hpred : (polyShiftDiff f d).coeff (m - 1) = f.coeff m * (m : ℝ) * d := by
    rw [hcoeff_eq]
    have hd_le : (Polynomial.hasseDeriv (m - 1) f).natDegree < 2 := by
      have h1 := Polynomial.natDegree_hasseDeriv_le f (m - 1)
      omega
    rw [(Polynomial.hasseDeriv (m - 1) f).eval_eq_sum_range' hd_le d, Finset.sum_range_succ,
      Finset.sum_range_one]
    simp only [Polynomial.hasseDeriv_coeff, zero_add, Nat.choose_self, Nat.cast_one, one_mul,
      pow_zero, mul_one, pow_one, show 1 + (m - 1) = m by omega]
    have hchoose : m.choose (m - 1) = m := by
      rw [← Nat.choose_symm (by omega : m - 1 ≤ m), show m - (m - 1) = 1 by omega,
        Nat.choose_one_right]
    rw [hchoose]
    ring
  have hpred_ne : (polyShiftDiff f d).coeff (m - 1) ≠ 0 := by
    rw [hpred]
    have hm_pos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
    exact mul_ne_zero (mul_ne_zero hfm_ne hm_pos.ne') hd.ne'
  exact ⟨Polynomial.natDegree_eq_of_le_of_coeff_ne_zero hle hpred_ne, hpred⟩

/-- Helper giving `natDegree` bound and leading coefficient of `derivative^[k] (polyShiftDiff f d)`
when `k ≤ m - 1`. -/
private lemma coeff_iterate_derivative_polyShiftDiff {f : Polynomial ℝ} {m : ℕ}
    (hdeg : f.natDegree = m) (hm : 3 ≤ m) {d : ℝ} (hd : 0 < d) {k : ℕ} (hk : k ≤ m - 1) :
    (Polynomial.derivative^[k] (polyShiftDiff f d)).natDegree ≤ m - 1 - k ∧
      (Polynomial.derivative^[k] (polyShiftDiff f d)).coeff (m - 1 - k) =
        ((m - 1).descFactorial k : ℝ) * (f.coeff m * (m : ℝ) * d) := by
  obtain ⟨hdg, hcg⟩ := coeff_polyShiftDiff_pred hdeg hm hd
  refine ⟨?_, ?_⟩
  · calc (Polynomial.derivative^[k] (polyShiftDiff f d)).natDegree
      _ ≤ (polyShiftDiff f d).natDegree - k := Polynomial.natDegree_iterate_derivative _ k
      _ = m - 1 - k := by rw [hdg]
  · rw [Polynomial.coeff_iterate_derivative, show m - 1 - k + k = m - 1 by omega, hcg,
      nsmul_eq_mul]

/-- Nonvanishing of `f.coeff m` when `f.natDegree = m` and `3 ≤ m`. -/
private lemma polyShiftDiff_lead_factors_ne_zero {f : Polynomial ℝ} {m : ℕ}
    (hdeg : f.natDegree = m) (hm : 3 ≤ m) {d : ℝ} (hd : 0 < d) :
    f.coeff m * (m : ℝ) * (m - 1 : ℝ) * d ≠ 0 ∧ (m - 2 : ℝ) ≠ 0 := by
  have hf_ne : f ≠ 0 := by
    rintro rfl
    simp at hdeg
    omega
  have hfm : f.coeff m ≠ 0 := by
    rw [← hdeg, ← Polynomial.leadingCoeff]
    exact Polynomial.leadingCoeff_ne_zero.2 hf_ne
  have hm_real : (3 : ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : 0 < (m : ℝ) := by linarith
  have hm1 : 0 < (m : ℝ) - 1 := by linarith
  have hm2 : 0 < (m : ℝ) - 2 := by linarith
  exact ⟨mul_ne_zero (mul_ne_zero (mul_ne_zero hfm hm0.ne') hm1.ne') hd.ne', hm2.ne'⟩

/-- Degree, leading coefficient, and nonvanishing of `polyInvDerivNum2 f d` for
`f.natDegree = m ≥ 3` and `0 < d`. -/
theorem coeff_polyInvDerivNum2 {f : Polynomial ℝ} {m : ℕ}
    (hdeg : f.natDegree = m) (hm : 3 ≤ m) {d : ℝ} (hd : 0 < d) :
    (polyInvDerivNum2 f d).natDegree = m - 3 ∧
      (polyInvDerivNum2 f d).coeff (m - 3) =
        -f.coeff m * (m : ℝ) * (m - 1 : ℝ) * (m - 2 : ℝ) * d ∧
      polyInvDerivNum2 f d ≠ 0 := by
  obtain ⟨hd2, hc2⟩ := coeff_iterate_derivative_polyShiftDiff hdeg hm hd (k := 2) (by omega)
  have hsub : m - 1 - 2 = m - 3 := by omega
  rw [hsub] at hd2 hc2
  have hle : (polyInvDerivNum2 f d).natDegree ≤ m - 3 := by
    rw [polyInvDerivNum2_def, Polynomial.natDegree_neg]
    exact hd2
  have hdesc : ((m - 1).descFactorial 2 : ℝ) = (m - 1 : ℝ) * (m - 2 : ℝ) := by
    rw [Nat.descFactorial_succ, Nat.descFactorial_one, Nat.cast_mul]
    have hm1 : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
    have hm2 : ((m - 1 - 1 : ℕ) : ℝ) = (m : ℝ) - 2 := by
      rw [show m - 1 - 1 = m - 2 by omega, Nat.cast_sub (by omega), Nat.cast_ofNat]
    rw [hm1, hm2]
    ring
  have hcoeff : (polyInvDerivNum2 f d).coeff (m - 3) =
      -f.coeff m * (m : ℝ) * (m - 1 : ℝ) * (m - 2 : ℝ) * d := by
    rw [polyInvDerivNum2_def, Polynomial.coeff_neg, hc2, hdesc]
    ring
  obtain ⟨hlead_ne, hm2_ne⟩ := polyShiftDiff_lead_factors_ne_zero hdeg hm hd
  have hne_coeff : (polyInvDerivNum2 f d).coeff (m - 3) ≠ 0 := by
    rw [hcoeff, show -f.coeff m * (m : ℝ) * (m - 1 : ℝ) * (m - 2 : ℝ) * d =
      -(f.coeff m * (m : ℝ) * (m - 1 : ℝ) * d) * (m - 2 : ℝ) by ring]
    exact mul_ne_zero (neg_ne_zero.2 hlead_ne) hm2_ne
  refine ⟨Polynomial.natDegree_eq_of_le_of_coeff_ne_zero hle hne_coeff, hcoeff, ?_⟩
  rintro h0
  exact hne_coeff (by simp [h0])

/-- Degree bound for multiplication by a numeric literal in `Polynomial ℝ`. -/
private lemma natDegree_ofNat_mul_le (c : ℕ) [c.AtLeastTwo] (p : Polynomial ℝ) :
    ((ofNat(c) : Polynomial ℝ) * p).natDegree ≤ p.natDegree := by
  rw [← Polynomial.C_ofNat]
  exact Polynomial.natDegree_C_mul_le _ _

/-- Coefficient formula for multiplication by a numeric literal in `Polynomial ℝ`. -/
private lemma coeff_ofNat_mul_eq (c : ℕ) [c.AtLeastTwo] (p : Polynomial ℝ) (n : ℕ) :
    ((ofNat(c) : Polynomial ℝ) * p).coeff n = ofNat(c) * p.coeff n := by
  rw [← Polynomial.C_ofNat, Polynomial.coeff_C_mul]

/-- Helper expanding `(m - 1).descFactorial k` in `ℝ` for `k ≤ 4` when `k ≤ m - 1`. -/
private lemma descFactorial_pred_cast {m : ℕ} :
    (3 ≤ m → ((m - 1).descFactorial 1 : ℝ) = (m - 1 : ℝ)) ∧
      (3 ≤ m → ((m - 1).descFactorial 2 : ℝ) = (m - 1 : ℝ) * (m - 2 : ℝ)) ∧
      (4 ≤ m → ((m - 1).descFactorial 3 : ℝ) = (m - 1 : ℝ) * (m - 2 : ℝ) * (m - 3 : ℝ)) ∧
      (5 ≤ m → ((m - 1).descFactorial 4 : ℝ) =
        (m - 1 : ℝ) * (m - 2 : ℝ) * (m - 3 : ℝ) * (m - 4 : ℝ)) := by
  refine ⟨fun hm ↦ ?_, fun hm ↦ ?_, fun hm ↦ ?_, fun hm ↦ ?_⟩
  · rw [Nat.descFactorial_one, Nat.cast_sub (by omega), Nat.cast_one]
  · rw [Nat.descFactorial_succ, Nat.descFactorial_one, Nat.cast_mul,
      show m - 1 - 1 = m - 2 by omega, Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
    norm_num; ring
  · rw [Nat.descFactorial_succ, Nat.descFactorial_succ, Nat.descFactorial_one]
    push_cast
    rw [show m - 1 - 1 = m - 2 by omega, show m - 1 - 2 = m - 3 by omega,
      Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
    norm_num; ring
  · rw [Nat.descFactorial_succ, Nat.descFactorial_succ, Nat.descFactorial_succ,
      Nat.descFactorial_one]
    push_cast
    rw [show m - 1 - 1 = m - 2 by omega, show m - 1 - 2 = m - 3 by omega,
      show m - 1 - 3 = m - 4 by omega, Nat.cast_sub (by omega), Nat.cast_sub (by omega),
      Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
    norm_num; ring

/-- Degree, leading coefficient, and nonvanishing of `polyInvDerivNum3 f d` for
`f.natDegree = m ≥ 3` and `0 < d`. -/
theorem coeff_polyInvDerivNum3 {f : Polynomial ℝ} {m : ℕ}
    (hdeg : f.natDegree = m) (hm : 3 ≤ m) {d : ℝ} (hd : 0 < d) :
    (polyInvDerivNum3 f d).natDegree = 2 * m - 6 ∧
      (polyInvDerivNum3 f d).coeff (2 * m - 6) =
        f.coeff m ^ 2 * (m : ℝ) ^ 2 * (m - 1 : ℝ) ^ 2 * (m - 2 : ℝ) * d ^ 2 *
          (-(m - 3 : ℝ) + 3 * (m - 2 : ℝ)) ∧
      polyInvDerivNum3 f d ≠ 0 := by
  obtain ⟨hdg, _⟩ := coeff_polyShiftDiff_pred hdeg hm hd
  obtain ⟨hd1, hc1⟩ := coeff_iterate_derivative_polyShiftDiff hdeg hm hd (k := 1) (by omega)
  obtain ⟨hd2, hc2⟩ := coeff_iterate_derivative_polyShiftDiff hdeg hm hd (k := 2) (by omega)
  rw [Function.iterate_one, show m - 1 - 1 = m - 2 by omega] at hd1 hc1
  rw [show m - 1 - 2 = m - 3 by omega] at hd2 hc2
  obtain ⟨hdesc1, hdesc2, hdesc3, -⟩ := descFactorial_pred_cast (m := m)
  have hle_sq :
      (3 * (Polynomial.derivative^[2] (polyShiftDiff f d)) ^ 2).natDegree ≤ 2 * m - 6 :=
    (natDegree_ofNat_mul_le 3 _).trans
      ((Polynomial.natDegree_pow_le_of_le 2 hd2).trans_eq (by omega))
  have hc_sq : (3 * (Polynomial.derivative^[2] (polyShiftDiff f d)) ^ 2).coeff (2 * m - 6) =
      3 * (f.coeff m * (m : ℝ) * d * ((m - 1 : ℝ) * (m - 2 : ℝ))) ^ 2 := by
    rw [coeff_ofNat_mul_eq, show 2 * m - 6 = 2 * (m - 3) by omega,
      Polynomial.coeff_pow_of_natDegree_le hd2, hc2, hdesc2 hm]
    ring
  have hmain : (polyInvDerivNum3 f d).natDegree ≤ 2 * m - 6 ∧
      (polyInvDerivNum3 f d).coeff (2 * m - 6) =
        f.coeff m ^ 2 * (m : ℝ) ^ 2 * (m - 1 : ℝ) ^ 2 * (m - 2 : ℝ) * d ^ 2 *
          (-(m - 3 : ℝ) + 3 * (m - 2 : ℝ)) := by
    rcases (by omega : m = 3 ∨ 4 ≤ m) with rfl | hm4
    · have hg3 : Polynomial.derivative^[3] (polyShiftDiff f d) = 0 :=
        Polynomial.iterate_derivative_eq_zero (by omega)
      have heq3 : polyInvDerivNum3 f d =
          3 * (Polynomial.derivative^[2] (polyShiftDiff f d)) ^ 2 := by
        simp [polyInvDerivNum3_def, hg3]
      refine ⟨heq3 ▸ hle_sq, ?_⟩
      rw [heq3, hc_sq]
      norm_num; ring
    · obtain ⟨hd3, hc3⟩ := coeff_iterate_derivative_polyShiftDiff hdeg hm hd (k := 3) (by omega)
      rw [show m - 1 - 3 = m - 4 by omega] at hd3 hc3
      have hd3_neg : (-(Polynomial.derivative^[3] (polyShiftDiff f d))).natDegree ≤ m - 4 :=
        (Polynomial.natDegree_neg _).trans_le hd3
      have hle_p : (-(Polynomial.derivative^[3] (polyShiftDiff f d)) *
          Polynomial.derivative (polyShiftDiff f d)).natDegree ≤ 2 * m - 6 :=
        Polynomial.natDegree_mul_le.trans ((add_le_add hd3_neg hd1).trans_eq (by omega))
      refine ⟨polyInvDerivNum3_def f d ▸ (Polynomial.natDegree_add_le _ _).trans
        (max_le hle_p hle_sq), ?_⟩
      rw [polyInvDerivNum3_def, Polynomial.coeff_add, hc_sq,
        show 2 * m - 6 = (m - 4) + (m - 2) by omega,
        Polynomial.coeff_mul_add_eq_of_natDegree_le hd3_neg hd1,
        Polynomial.coeff_neg, hc3, hc1, hdesc3 hm4, hdesc1 hm]
      ring
  obtain ⟨hlead_ne, hm2_ne⟩ := polyShiftDiff_lead_factors_ne_zero hdeg hm hd
  have hne_coeff : (polyInvDerivNum3 f d).coeff (2 * m - 6) ≠ 0 := by
    rw [hmain.2, show f.coeff m ^ 2 * (m : ℝ) ^ 2 * (m - 1 : ℝ) ^ 2 * (m - 2 : ℝ) * d ^ 2 *
        (-(m - 3 : ℝ) + 3 * (m - 2 : ℝ)) =
      (f.coeff m * (m : ℝ) * (m - 1 : ℝ) * d) ^ 2 * (m - 2 : ℝ) *
        (-(m - 3 : ℝ) + 3 * (m - 2 : ℝ)) by ring]
    have hm_real : (3 : ℝ) ≤ m := by exact_mod_cast hm
    have hlin : 0 < -(m - 3 : ℝ) + 3 * (m - 2 : ℝ) := by linarith
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hlead_ne) hm2_ne) hlin.ne'
  refine ⟨Polynomial.natDegree_eq_of_le_of_coeff_ne_zero hmain.1 hne_coeff, hmain.2, ?_⟩
  rintro h0
  exact hne_coeff (by simp [h0])

/-- Degree, leading coefficient, and nonvanishing of `polyInvDerivNum4 f d` for
`f.natDegree = m ≥ 3` and `0 < d`. -/
theorem coeff_polyInvDerivNum4 {f : Polynomial ℝ} {m : ℕ}
    (hdeg : f.natDegree = m) (hm : 3 ≤ m) {d : ℝ} (hd : 0 < d) :
    (polyInvDerivNum4 f d).natDegree = 3 * m - 9 ∧
      (polyInvDerivNum4 f d).coeff (3 * m - 9) =
        f.coeff m ^ 3 * (m : ℝ) ^ 3 * (m - 1 : ℝ) ^ 3 * (m - 2 : ℝ) * d ^ 3 *
          (10 * (m - 2 : ℝ) * (m - 3 : ℝ) - (m - 3 : ℝ) * (m - 4 : ℝ) -
            15 * (m - 2 : ℝ) ^ 2) ∧
      polyInvDerivNum4 f d ≠ 0 := by
  obtain ⟨hdg, _⟩ := coeff_polyShiftDiff_pred hdeg hm hd
  obtain ⟨hd1, hc1⟩ := coeff_iterate_derivative_polyShiftDiff hdeg hm hd (k := 1) (by omega)
  obtain ⟨hd2, hc2⟩ := coeff_iterate_derivative_polyShiftDiff hdeg hm hd (k := 2) (by omega)
  rw [Function.iterate_one, show m - 1 - 1 = m - 2 by omega] at hd1 hc1
  rw [show m - 1 - 2 = m - 3 by omega] at hd2 hc2
  obtain ⟨hdesc1, hdesc2, hdesc3, hdesc4⟩ := descFactorial_pred_cast (m := m)
  have hle_c :
      (15 * (Polynomial.derivative^[2] (polyShiftDiff f d)) ^ 3).natDegree ≤ 3 * m - 9 :=
    (natDegree_ofNat_mul_le 15 _).trans
      ((Polynomial.natDegree_pow_le_of_le 3 hd2).trans_eq (by omega))
  have hc_c :
      (15 * (Polynomial.derivative^[2] (polyShiftDiff f d)) ^ 3).coeff (3 * m - 9) =
        15 * (f.coeff m * (m : ℝ) * d * ((m - 1 : ℝ) * (m - 2 : ℝ))) ^ 3 := by
    rw [coeff_ofNat_mul_eq, show 3 * m - 9 = 3 * (m - 3) by omega,
      Polynomial.coeff_pow_of_natDegree_le hd2, hc2, hdesc2 hm]
    ring
  have hmain : (polyInvDerivNum4 f d).natDegree ≤ 3 * m - 9 ∧
      (polyInvDerivNum4 f d).coeff (3 * m - 9) =
        f.coeff m ^ 3 * (m : ℝ) ^ 3 * (m - 1 : ℝ) ^ 3 * (m - 2 : ℝ) * d ^ 3 *
          (10 * (m - 2 : ℝ) * (m - 3 : ℝ) - (m - 3 : ℝ) * (m - 4 : ℝ) -
            15 * (m - 2 : ℝ) ^ 2) := by
    rcases (by omega : m = 3 ∨ m = 4 ∨ 5 ≤ m) with rfl | rfl | hm5
    · have hg3 : Polynomial.derivative^[3] (polyShiftDiff f d) = 0 :=
        Polynomial.iterate_derivative_eq_zero (by omega)
      have hg4 : Polynomial.derivative^[4] (polyShiftDiff f d) = 0 :=
        Polynomial.iterate_derivative_eq_zero (by omega)
      have heq : polyInvDerivNum4 f d =
          -(15 * (Polynomial.derivative^[2] (polyShiftDiff f d)) ^ 3) := by
        simp [polyInvDerivNum4_def, hg3, hg4]
      refine ⟨heq ▸ (Polynomial.natDegree_neg _).trans_le hle_c, ?_⟩
      rw [heq, Polynomial.coeff_neg, hc_c]
      norm_num; ring
    · have hg4 : Polynomial.derivative^[4] (polyShiftDiff f d) = 0 :=
        Polynomial.iterate_derivative_eq_zero (by omega)
      obtain ⟨hd3, hc3⟩ := coeff_iterate_derivative_polyShiftDiff hdeg hm hd (k := 3) (by omega)
      simp only [Nat.reduceSub] at hd1 hc1 hd2 hc2 hd3 hc3
      have hc_10 : (10 * Polynomial.derivative (polyShiftDiff f d)).natDegree ≤ 2 :=
        (natDegree_ofNat_mul_le 10 _).trans hd1
      have hle_a12 : (10 * Polynomial.derivative (polyShiftDiff f d) *
          Polynomial.derivative^[2] (polyShiftDiff f d)).natDegree ≤ 3 :=
        Polynomial.natDegree_mul_le.trans ((add_le_add hc_10 hd2).trans_eq rfl)
      have hle_a : (10 * Polynomial.derivative (polyShiftDiff f d) *
          Polynomial.derivative^[2] (polyShiftDiff f d) *
          Polynomial.derivative^[3] (polyShiftDiff f d)).natDegree ≤ 3 :=
        Polynomial.natDegree_mul_le.trans ((add_le_add hle_a12 hd3).trans_eq rfl)
      have heq : polyInvDerivNum4 f d =
          10 * Polynomial.derivative (polyShiftDiff f d) *
            Polynomial.derivative^[2] (polyShiftDiff f d) *
            Polynomial.derivative^[3] (polyShiftDiff f d) -
          15 * (Polynomial.derivative^[2] (polyShiftDiff f d)) ^ 3 := by
        simp [polyInvDerivNum4_def, hg4]
      refine ⟨heq ▸ (Polynomial.natDegree_sub_le _ _).trans (max_le hle_a hle_c), ?_⟩
      have ha4 : (10 * Polynomial.derivative (polyShiftDiff f d) *
          Polynomial.derivative^[2] (polyShiftDiff f d) *
          Polynomial.derivative^[3] (polyShiftDiff f d)).coeff (3 * 4 - 9) =
          10 * (Polynomial.derivative (polyShiftDiff f d)).coeff 2 *
            (Polynomial.derivative^[2] (polyShiftDiff f d)).coeff 1 *
            (Polynomial.derivative^[3] (polyShiftDiff f d)).coeff 0 := by
        refine (Polynomial.coeff_mul_add_eq_of_natDegree_le (df := 3) (dg := 0) hle_a12 hd3).trans
          ?_
        rw [Polynomial.coeff_mul_add_eq_of_natDegree_le (df := 2) (dg := 1) hc_10 hd2,
          coeff_ofNat_mul_eq]
      rw [heq, Polynomial.coeff_sub, ha4, hc_c, hc1, hc2, hc3, hdesc1 hm, hdesc2 hm,
        hdesc3 (by omega)]
      norm_num; ring
    · obtain ⟨hd3, hc3⟩ := coeff_iterate_derivative_polyShiftDiff hdeg hm hd (k := 3) (by omega)
      obtain ⟨hd4, hc4⟩ := coeff_iterate_derivative_polyShiftDiff hdeg hm hd (k := 4) (by omega)
      rw [show m - 1 - 3 = m - 4 by omega] at hd3 hc3
      rw [show m - 1 - 4 = m - 5 by omega] at hd4 hc4
      have hc_10 : (10 * Polynomial.derivative (polyShiftDiff f d)).natDegree ≤ m - 2 :=
        (natDegree_ofNat_mul_le 10 _).trans hd1
      have hle_a12 : (10 * Polynomial.derivative (polyShiftDiff f d) *
          Polynomial.derivative^[2] (polyShiftDiff f d)).natDegree ≤ (m - 2) + (m - 3) :=
        Polynomial.natDegree_mul_le.trans (add_le_add hc_10 hd2)
      have hle_a : (10 * Polynomial.derivative (polyShiftDiff f d) *
          Polynomial.derivative^[2] (polyShiftDiff f d) *
          Polynomial.derivative^[3] (polyShiftDiff f d)).natDegree ≤ 3 * m - 9 :=
        Polynomial.natDegree_mul_le.trans ((add_le_add hle_a12 hd3).trans_eq (by omega))
      have hle_g1sq : ((Polynomial.derivative (polyShiftDiff f d)) ^ 2).natDegree ≤ 2 * (m - 2) :=
        Polynomial.natDegree_pow_le_of_le 2 hd1
      have hle_b : ((Polynomial.derivative (polyShiftDiff f d)) ^ 2 *
          Polynomial.derivative^[4] (polyShiftDiff f d)).natDegree ≤ 3 * m - 9 :=
        Polynomial.natDegree_mul_le.trans ((add_le_add hle_g1sq hd4).trans_eq (by omega))
      refine ⟨polyInvDerivNum4_def f d ▸ (Polynomial.natDegree_sub_le _ _).trans
        (max_le ((Polynomial.natDegree_sub_le _ _).trans (max_le hle_a hle_b)) hle_c), ?_⟩
      have ha_eq : (10 * Polynomial.derivative (polyShiftDiff f d) *
          Polynomial.derivative^[2] (polyShiftDiff f d) *
          Polynomial.derivative^[3] (polyShiftDiff f d)).coeff (3 * m - 9) =
          10 * (Polynomial.derivative (polyShiftDiff f d)).coeff (m - 2) *
            (Polynomial.derivative^[2] (polyShiftDiff f d)).coeff (m - 3) *
            (Polynomial.derivative^[3] (polyShiftDiff f d)).coeff (m - 4) := by
        rw [show 3 * m - 9 = ((m - 2) + (m - 3)) + (m - 4) by omega,
          Polynomial.coeff_mul_add_eq_of_natDegree_le hle_a12 hd3,
          Polynomial.coeff_mul_add_eq_of_natDegree_le hc_10 hd2, coeff_ofNat_mul_eq]
      have hb_eq : ((Polynomial.derivative (polyShiftDiff f d)) ^ 2 *
          Polynomial.derivative^[4] (polyShiftDiff f d)).coeff (3 * m - 9) =
          (Polynomial.derivative (polyShiftDiff f d)).coeff (m - 2) ^ 2 *
            (Polynomial.derivative^[4] (polyShiftDiff f d)).coeff (m - 5) := by
        rw [show 3 * m - 9 = 2 * (m - 2) + (m - 5) by omega,
          Polynomial.coeff_mul_add_eq_of_natDegree_le hle_g1sq hd4,
          Polynomial.coeff_pow_of_natDegree_le hd1]
      rw [polyInvDerivNum4_def, Polynomial.coeff_sub, Polynomial.coeff_sub, ha_eq, hb_eq, hc_c,
        hc1, hc2, hc3, hc4, hdesc1 hm, hdesc2 hm, hdesc3 (by omega), hdesc4 hm5]
      ring
  obtain ⟨hlead_ne, hm2_ne⟩ := polyShiftDiff_lead_factors_ne_zero hdeg hm hd
  have hne_coeff : (polyInvDerivNum4 f d).coeff (3 * m - 9) ≠ 0 := by
    rw [hmain.2, show f.coeff m ^ 3 * (m : ℝ) ^ 3 * (m - 1 : ℝ) ^ 3 * (m - 2 : ℝ) * d ^ 3 *
        (10 * (m - 2 : ℝ) * (m - 3 : ℝ) - (m - 3 : ℝ) * (m - 4 : ℝ) - 15 * (m - 2 : ℝ) ^ 2) =
      (f.coeff m * (m : ℝ) * (m - 1 : ℝ) * d) ^ 3 * (m - 2 : ℝ) *
        (-(2 * (m : ℝ) - 3) * (3 * (m : ℝ) - 4)) by ring]
    have hm_real : (3 : ℝ) ≤ m := by exact_mod_cast hm
    have hquad : -(2 * (m : ℝ) - 3) * (3 * (m : ℝ) - 4) < 0 := by nlinarith
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero 3 hlead_ne) hm2_ne) hquad.ne
  refine ⟨Polynomial.natDegree_eq_of_le_of_coeff_ne_zero hmain.1 hne_coeff, hmain.2, ?_⟩
  rintro h0
  exact hne_coeff (by simp [h0])

end Papers.arxiv_2609_15265
