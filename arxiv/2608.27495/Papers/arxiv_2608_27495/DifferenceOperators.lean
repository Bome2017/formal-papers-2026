module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anier Soria-Lorente and Junior Michel,
   "Mehler--Heine asymptotics for finite differences of mass-modified Charlier and Meixner
   polynomials", arXiv:2608.27495 (MHMP_full.tex), https://arxiv.org/abs/2608.27495.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors or
   copyright holders is implied. See README.md. -/

public import PaperLib.Algebra.Polynomial.FiniteDifference
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Mathlib.RingTheory.Polynomial.Pochhammer

import TauCeti.Algebra.Group.ForwardDiff
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic
import TauCeti.RingTheory.Polynomial.Pochhammer

/-!
# Finite Difference Operators and Falling/Rising Factorial Calculus

This module formalizes unit-step forward and backward difference operators on functions and
polynomials, linearity, shift relations, commutativity, alternating binomial expansions, and
falling/rising factorial difference and Gamma-ratio identities.

## Main declarations

* `Papers.arxiv_2608_27495.fwdDiffPoly`, `Papers.arxiv_2608_27495.bwdDiffPoly`: unit-step
  forward and backward difference operators on `R[X]`.
* `Papers.arxiv_2608_27495.eval_fwdDiffPoly`, `Papers.arxiv_2608_27495.eval_bwdDiffPoly`,
  `Papers.arxiv_2608_27495.eval_fwdDiffPoly_iter`,
  `Papers.arxiv_2608_27495.eval_bwdDiffPoly_iter`: pointwise evaluation of polynomial differences.
* `Papers.arxiv_2608_27495.bwdDiffPoly_eq_fwdDiffPoly_comp_sub_one`,
  `Papers.arxiv_2608_27495.bwdDiffPoly_iter_eq_fwdDiffPoly_iter_comp`,
  `Papers.arxiv_2608_27495.fwdDiffPoly_bwdDiffPoly_comm`,
  `Papers.arxiv_2608_27495.fwdDiff_backwardDiff_comm`,
  `Papers.arxiv_2608_27495.fwdDiff_one_eq_backwardDiff_add`: shift and commutativity laws.
* `Papers.arxiv_2608_27495.fwdDiff_iter_eq_sum_range_ring`,
  `Papers.arxiv_2608_27495.backwardDiff_one_iter_eq_sum_range`: alternating binomial expansions
  of iterated forward and backward differences.
* `Papers.arxiv_2608_27495.fwdDiffPoly_descPochhammer_succ`,
  `Papers.arxiv_2608_27495.bwdDiffPoly_descPochhammer_succ`,
  `Papers.arxiv_2608_27495.fwdDiffPoly_iter_descPochhammer`,
  `Papers.arxiv_2608_27495.bwdDiffPoly_iter_descPochhammer`,
  `Papers.arxiv_2608_27495.ascPochhammer_eval_eq_neg_one_pow_descPochhammer`,
  `Papers.arxiv_2608_27495.ascPochhammer_eval_eq_gamma_div_complex`,
  `Papers.arxiv_2608_27495.ascPochhammer_eval_eq_gamma_div_real`: falling and rising factorial
  identities.

## Source correspondence

* `MHMP_full.tex`:
  - `\label{eq:diffops}`, `\label{eq:linearity}`:
    `fwdDiffPoly`, `bwdDiffPoly`, `bwdDiffPoly_eq_fwdDiffPoly_comp_sub_one`,
    `fwdDiff_one_eq_backwardDiff_add`, `fwdDiffPoly_add`, `bwdDiffPoly_add`, `fwdDiffPoly_smul`,
    `bwdDiffPoly_smul`.
  - `\label{eq:falling}`, `\label{eq:pochhammer}`:
    `fwdDiffPoly_descPochhammer_succ`, `bwdDiffPoly_descPochhammer_succ`,
    `fwdDiffPoly_iter_descPochhammer`, `bwdDiffPoly_iter_descPochhammer`,
    `ascPochhammer_eval_eq_neg_one_pow_descPochhammer`,
    `ascPochhammer_eval_eq_gamma_div_complex`, `ascPochhammer_eval_eq_gamma_div_real`.
  - Section 6 (`\label{subsec:numsetup}`, alternating binomial formulas):
    `fwdDiff_iter_eq_sum_range_ring`, `backwardDiff_one_iter_eq_sum_range`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_27495

open Finset Polynomial
open scoped Nat

section DifferenceOperators

/-- Unit-step forward difference operator on polynomials: `Δ P(X) = P(X + 1) - P(X)`. -/
noncomputable def fwdDiffPoly {R : Type*} [CommRing R] (P : R[X]) : R[X] := P.comp (X + 1) - P

/-- Definitional unfolding of `fwdDiffPoly`. -/
theorem fwdDiffPoly_def {R : Type*} [CommRing R] (P : R[X]) :
    fwdDiffPoly P = P.comp (X + 1) - P := by rfl

/-- Unit-step backward difference operator on polynomials: `∇ P(X) = P(X) - P(X - 1)`. -/
noncomputable def bwdDiffPoly {R : Type*} [CommRing R] (P : R[X]) : R[X] := P - P.comp (X - 1)

/-- Definitional unfolding of `bwdDiffPoly`. -/
theorem bwdDiffPoly_def {R : Type*} [CommRing R] (P : R[X]) :
    bwdDiffPoly P = P - P.comp (X - 1) := by rfl

variable {R : Type*} [CommRing R]

@[simp, grind =] theorem eval_fwdDiffPoly (P : R[X]) (x : R) :
    (fwdDiffPoly P).eval x = fwdDiff (1 : R) (fun t ↦ P.eval t) x := by
  simp [fwdDiffPoly_def, fwdDiff]

@[simp, grind =] theorem eval_bwdDiffPoly (P : R[X]) (x : R) :
    (bwdDiffPoly P).eval x = backwardDiff (1 : R) (fun t ↦ P.eval t) x := by
  simp [bwdDiffPoly_def]

@[simp] theorem eval_fwdDiffPoly_iter (P : R[X]) (k : ℕ) (x : R) :
    (fwdDiffPoly^[k] P).eval x = (fwdDiff (1 : R))^[k] (fun t ↦ P.eval t) x := by
  induction k generalizing P with
  | zero => rfl
  | succ k ih =>
    have hf : (fun t ↦ (fwdDiffPoly P).eval t) = fwdDiff (1 : R) (fun t ↦ P.eval t) :=
      funext (eval_fwdDiffPoly P)
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ih, hf]

@[simp] theorem eval_bwdDiffPoly_iter (P : R[X]) (k : ℕ) (x : R) :
    (bwdDiffPoly^[k] P).eval x = (backwardDiff (1 : R))^[k] (fun t ↦ P.eval t) x := by
  induction k generalizing P with
  | zero => rfl
  | succ k ih =>
    have hb : (fun t ↦ (bwdDiffPoly P).eval t) = backwardDiff (1 : R) (fun t ↦ P.eval t) :=
      funext (eval_bwdDiffPoly P)
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ih, hb]

@[simp] theorem fwdDiffPoly_zero : fwdDiffPoly (0 : R[X]) = 0 := by simp [fwdDiffPoly_def]
@[simp] theorem bwdDiffPoly_zero : bwdDiffPoly (0 : R[X]) = 0 := by simp [bwdDiffPoly_def]
@[simp] theorem fwdDiffPoly_C (c : R) : fwdDiffPoly (C c) = 0 := by simp [fwdDiffPoly_def]
@[simp] theorem bwdDiffPoly_C (c : R) : bwdDiffPoly (C c) = 0 := by simp [bwdDiffPoly_def]
@[simp] theorem fwdDiffPoly_add (P Q : R[X]) :
    fwdDiffPoly (P + Q) = fwdDiffPoly P + fwdDiffPoly Q := by
  simp [fwdDiffPoly_def, add_comp]; ring
@[simp] theorem bwdDiffPoly_add (P Q : R[X]) :
    bwdDiffPoly (P + Q) = bwdDiffPoly P + bwdDiffPoly Q := by
  simp [bwdDiffPoly_def, add_comp]; ring
@[simp] theorem fwdDiffPoly_sub (P Q : R[X]) :
    fwdDiffPoly (P - Q) = fwdDiffPoly P - fwdDiffPoly Q := by
  simp [fwdDiffPoly_def, sub_comp]; ring
@[simp] theorem bwdDiffPoly_sub (P Q : R[X]) :
    bwdDiffPoly (P - Q) = bwdDiffPoly P - bwdDiffPoly Q := by
  simp [bwdDiffPoly_def, sub_comp]; ring
@[simp] theorem fwdDiffPoly_C_mul (c : R) (P : R[X]) :
    fwdDiffPoly (C c * P) = C c * fwdDiffPoly P := by simp [fwdDiffPoly_def, mul_comp, mul_sub]
@[simp] theorem bwdDiffPoly_C_mul (c : R) (P : R[X]) :
    bwdDiffPoly (C c * P) = C c * bwdDiffPoly P := by simp [bwdDiffPoly_def, mul_comp, mul_sub]
@[simp] theorem fwdDiffPoly_smul (c : R) (P : R[X]) :
    fwdDiffPoly (c • P) = c • fwdDiffPoly P := by
  rw [smul_eq_C_mul, smul_eq_C_mul, fwdDiffPoly_C_mul]
@[simp] theorem bwdDiffPoly_smul (c : R) (P : R[X]) :
    bwdDiffPoly (c • P) = c • bwdDiffPoly P := by
  rw [smul_eq_C_mul, smul_eq_C_mul, bwdDiffPoly_C_mul]

@[simp] theorem fwdDiffPoly_finsetSum {ι : Type*} (s : Finset ι) (f : ι → R[X]) :
    fwdDiffPoly (∑ i ∈ s, f i) = ∑ i ∈ s, fwdDiffPoly (f i) := by
  classical
  induction s using Finset.induction_on with | empty => simp | insert i s hi ih => simp [hi, ih]

@[simp] theorem bwdDiffPoly_finsetSum {ι : Type*} (s : Finset ι) (f : ι → R[X]) :
    bwdDiffPoly (∑ i ∈ s, f i) = ∑ i ∈ s, bwdDiffPoly (f i) := by
  classical
  induction s using Finset.induction_on with | empty => simp | insert i s hi ih => simp [hi, ih]

@[simp] theorem fwdDiffPoly_iter_C_mul (c : R) (P : R[X]) (k : ℕ) :
    fwdDiffPoly^[k] (C c * P) = C c * fwdDiffPoly^[k] P := by
  induction k generalizing P with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply, fwdDiffPoly_C_mul, ih, Function.iterate_succ_apply]

@[simp] theorem bwdDiffPoly_iter_C_mul (c : R) (P : R[X]) (k : ℕ) :
    bwdDiffPoly^[k] (C c * P) = C c * bwdDiffPoly^[k] P := by
  induction k generalizing P with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply, bwdDiffPoly_C_mul, ih, Function.iterate_succ_apply]

private lemma X_sub_one_comp_X_add_one : ((X - 1 : R[X]).comp (X + 1)) = X := by
  rw [sub_comp, X_comp, one_comp, add_sub_cancel_right]

private lemma X_add_one_comp_X_sub_one : ((X + 1 : R[X]).comp (X - 1)) = X := by
  rw [add_comp, X_comp, one_comp, sub_add_cancel]

/-- Shift relation between `bwdDiffPoly` and `fwdDiffPoly`: `∇ P(X) = (Δ P)(X - 1)`. -/
theorem bwdDiffPoly_eq_fwdDiffPoly_comp_sub_one (P : R[X]) :
    bwdDiffPoly P = (fwdDiffPoly P).comp (X - 1) := by
  rw [bwdDiffPoly_def, fwdDiffPoly_def, sub_comp, comp_assoc, X_add_one_comp_X_sub_one, comp_X]

/-- Iterated shift relation between `bwdDiffPoly` and `fwdDiffPoly`:
`(∇^k P)(X) = (Δ^k P)(X - k)`. -/
theorem bwdDiffPoly_iter_eq_fwdDiffPoly_iter_comp (P : R[X]) (k : ℕ) :
    bwdDiffPoly^[k] P = (fwdDiffPoly^[k] P).comp (X - C (k : R)) := by
  have hcomm : ∀ (Q : R[X]) (m : ℕ),
      fwdDiffPoly^[m] (Q.comp (X - 1)) = (fwdDiffPoly^[m] Q).comp (X - 1) := by
    intro Q m; induction m generalizing Q with
    | zero => rfl
    | succ m ihm =>
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ← ihm]; congr 1
      rw [fwdDiffPoly_def, fwdDiffPoly_def, sub_comp, comp_assoc, comp_assoc,
        X_sub_one_comp_X_add_one, X_add_one_comp_X_sub_one]
  induction k generalizing P with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply, ih, bwdDiffPoly_eq_fwdDiffPoly_comp_sub_one, hcomm, comp_assoc,
      ← Function.iterate_succ_apply]
    congr 1; rw [sub_comp, X_comp, one_comp, Nat.cast_succ, map_add, map_one]; ring

/-- The polynomial forward and backward difference operators commute. -/
theorem fwdDiffPoly_bwdDiffPoly_comm (P : R[X]) :
    fwdDiffPoly (bwdDiffPoly P) = bwdDiffPoly (fwdDiffPoly P) := by
  rw [fwdDiffPoly_def, bwdDiffPoly_def, bwdDiffPoly_def, fwdDiffPoly_def, sub_comp, sub_comp,
    comp_assoc, comp_assoc, X_sub_one_comp_X_add_one, X_add_one_comp_X_sub_one, comp_X]

/-- Unit-step forward and backward difference operators commute on functions `M → G`. -/
theorem fwdDiff_backwardDiff_comm {M G : Type*} [AddCommGroup M] [AddCommGroup G]
    (h : M) (f : M → G) : fwdDiff h (backwardDiff h f) = backwardDiff h (fwdDiff h f) := by
  funext x; simp only [fwdDiff, backwardDiff_apply, add_sub_cancel_right, sub_add_cancel]

/-- One-step unit forward difference equals the backward difference shifted forward by `1`. -/
theorem fwdDiff_one_eq_backwardDiff_add {M G : Type*} [AddCommGroup M] [One M] [AddCommGroup G]
    (f : M → G) (x : M) : fwdDiff (1 : M) f x = backwardDiff (1 : M) f (x + 1) := by
  rw [backwardDiff_eq_fwdDiff_sub, add_sub_cancel_right]

/-- Alternating binomial expansion of the `k`-th unit-step forward difference over a ring:
`Δ^k f(z) = ∑_{i=0}^k (-1)^{k-i} C(k, i) f(z + i)`. -/
theorem fwdDiff_iter_eq_sum_range_ring {M S : Type*} [AddCommMonoid M] [One M] [Ring S]
    (f : M → S) (k : ℕ) (z : M) :
    (fwdDiff (1 : M))^[k] f z =
      ∑ i ∈ range (k + 1), (-1 : S) ^ (k - i) * (k.choose i : S) * f (z + i • (1 : M)) := by
  rw [fwdDiff_iter_eq_sum_shift]
  simp only [zsmul_eq_mul, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one,
    Int.cast_natCast]

/-- Alternating binomial expansion of the `k`-th unit-step backward difference of a ring-valued
function: `∇^k f(z) = ∑_{i=0}^k (-1)^i C(k, i) f(z - i)`. -/
theorem backwardDiff_one_iter_eq_sum_range {S : Type*} [Ring S] (f : S → S) (k : ℕ) (z : S) :
    (backwardDiff (1 : S))^[k] f z =
      ∑ i ∈ range (k + 1), (-1 : S) ^ i * (k.choose i : S) * f (z - (i : S)) := by
  rw [backwardDiff_iter_eq_sum_range_ring]
  simp only [mul_one]

/-- Forward difference of a falling factorial polynomial: `Δ [X]_{k+1} = (k + 1) [X]_k`. -/
theorem fwdDiffPoly_descPochhammer_succ (k : ℕ) :
    fwdDiffPoly (descPochhammer R (k + 1)) = C ((k + 1 : ℕ) : R) * descPochhammer R k := by
  rw [fwdDiffPoly_def]
  conv_lhs =>
    lhs; rw [descPochhammer_succ_left, mul_comp, X_comp, comp_assoc, X_sub_one_comp_X_add_one,
      comp_X]
  conv_lhs => rhs; rw [descPochhammer_succ_right]
  rw [map_natCast, Nat.cast_succ]; ring

/-- Backward difference of a falling factorial polynomial:
`∇ [X]_{k+1} = (k + 1) [X - 1]_k`. -/
theorem bwdDiffPoly_descPochhammer_succ (k : ℕ) :
    bwdDiffPoly (descPochhammer R (k + 1)) =
      C ((k + 1 : ℕ) : R) * (descPochhammer R k).comp (X - 1) := by
  rw [bwdDiffPoly_eq_fwdDiffPoly_comp_sub_one, fwdDiffPoly_descPochhammer_succ, mul_comp, C_comp]

/-- Iterated forward difference of a falling factorial polynomial:
`Δ^k [X]_m = m.descFactorial k * [X]_{m - k}` for all `k m : ℕ`. -/
theorem fwdDiffPoly_iter_descPochhammer (k m : ℕ) :
    fwdDiffPoly^[k] (descPochhammer R m) =
      C (m.descFactorial k : R) * descPochhammer R (m - k) := by
  induction k generalizing m with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    cases m with
    | zero =>
      simp only [descPochhammer_zero, ← C_1, fwdDiffPoly_C,
        Nat.descFactorial_of_lt (Nat.succ_pos k), Nat.cast_zero, map_zero, zero_mul]
      exact Function.iterate_fixed (fwdDiffPoly_zero (R := R)) k
    | succ m =>
      rw [fwdDiffPoly_descPochhammer_succ, fwdDiffPoly_iter_C_mul, ih, ← mul_assoc, ← map_mul,
        Nat.succ_descFactorial_succ, Nat.cast_mul, Nat.add_sub_add_right]

/-- Iterated backward difference of a falling factorial polynomial:
`∇^k [X]_m = m.descFactorial k * [X - k]_{m - k}` for all `k m : ℕ`. -/
theorem bwdDiffPoly_iter_descPochhammer (k m : ℕ) :
    bwdDiffPoly^[k] (descPochhammer R m) =
      C (m.descFactorial k : R) * (descPochhammer R (m - k)).comp (X - C (k : R)) := by
  rw [bwdDiffPoly_iter_eq_fwdDiffPoly_iter_comp, fwdDiffPoly_iter_descPochhammer, mul_comp, C_comp]

/-- Relation between rising and falling factorials: `(x)_k = (-1)^k [-x]_k`. -/
theorem ascPochhammer_eval_eq_neg_one_pow_descPochhammer (k : ℕ) (x : R) :
    (ascPochhammer R k).eval x = (-1 : R) ^ k * (descPochhammer R k).eval (-x) := by
  have h := ascPochhammer_eval_neg_eq_descPochhammer R (-x) k; rwa [neg_neg] at h

/-- Complex Gamma-ratio representation of the rising factorial away from nonpositive integers. -/
theorem ascPochhammer_eval_eq_gamma_div_complex {z : ℂ} (hz : ∀ m : ℕ, z ≠ -(m : ℂ)) (k : ℕ) :
    (ascPochhammer ℂ k).eval z = Complex.Gamma (z + (k : ℂ)) / Complex.Gamma z :=
  (Complex.Gamma_add_nat_div_Gamma_eq z hz).symm

/-- Real Gamma-ratio representation of the rising factorial for positive real arguments. -/
theorem ascPochhammer_eval_eq_gamma_div_real {x : ℝ} (hx : 0 < x) (k : ℕ) :
    (ascPochhammer ℝ k).eval x = Real.Gamma (x + (k : ℝ)) / Real.Gamma x := by
  refine (Real.Gamma_add_nat_div_Gamma_eq x fun m hm ↦ ?_).symm
  have hle : (-(m : ℝ)) ≤ 0 := neg_nonpos.mpr (Nat.cast_nonneg m); linarith

end DifferenceOperators

end Papers.arxiv_2608_27495
