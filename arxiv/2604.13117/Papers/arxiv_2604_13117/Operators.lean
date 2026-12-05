module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luc Ramsès Talla Waffo, "Structure and
   Zero Asymptotics of Differential Operators Associated with Ξ_n and Λ_n", arXiv:2604.13117
   (v1), https://arxiv.org/abs/2604.13117v1. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
   the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.Polynomial.Eval.SMul
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Differential Operators Associated with $\Xi_n$ and $\Lambda_n$

This module formalizes Part I, Sections 1–2 of Luc Ramsès Talla Waffo's preprint
*Structure and Zero Asymptotics of Differential Operators Associated with $\Xi_n$ and $\Lambda_n$*
(`arXiv:2604.13117v1`).

## Main declarations

* `Papers.arxiv_2604_13117.dXi`, `Papers.arxiv_2604_13117.dLambda`: the second-order linear
  differential operators $\mathcal{D}_{\Xi}$ and $\mathcal{D}_{\Lambda}$ on polynomials
  `R[X]`, together with their scalar-function counterparts `dXiFun` and `dLambdaFun`.
* Monomial action (`dXi_X_pow`, `dXi_one`, `dLambda_X_pow`, `dLambda_one`), degree bounds and exact
  degree/leading-coefficient growth (`natDegree_dXi_le`, `natDegree_dXi`, `leadingCoeff_dXi`,
  `natDegree_dLambda_le`, `natDegree_dLambda`, `leadingCoeff_dLambda`), boundary evaluations at
  $0$ and $1$ (`eval_dXi_zero`, `eval_dXi_one`, `eval_dLambda_zero`, `eval_dLambda_one`), and
  ideal invariance (`X_sub_one_dvd_dXi`, `X_sub_one_dvd_dLambda`).
* First-order factorizations `aOp`, `bOp` (`aOp_comp_bOp`, `dXi_eq_aOp_comp_bOp`,
  `dLambda_eq_aOp_comp_bOp`).
* Weighted Sturm–Liouville representations (`weightXi`, `weightLambda`, `dXiFun_eq_weighted_form`,
  `dLambdaFun_eq_weighted_form`) and formal self-adjointness
  (`innerXi`, `innerLambda`, `innerXi_dXiFun_symm`, `innerLambda_dLambdaFun_symm`).

## Source correspondence

* Section 1 (`article4.tex`, lines 191–266): `dXi`, `dLambda`, `dXiFun`, `dLambdaFun`, monomial,
  degree, leading-coefficient, boundary-evaluation, and `(X - 1)`-ideal lemmas.
* Section 2 (`article4.tex`, lines 267–512): `aOp`, `bOp`, `dXi_eq_aOp_comp_bOp`,
  `dLambda_eq_aOp_comp_bOp`, `dXiFun_eq_weighted_form`,
  `dLambdaFun_eq_weighted_form`, `innerXi_dXiFun_symm`,
  `innerLambda_dLambdaFun_symm`.

## Formalization Notes

* In Section 1 (`article4.tex`, lines 250–260), the special-point evaluations at $x = 0$ state
  $(\mathcal{D}_{\Xi}[p])(0) = -6p'(0) - 5p(0)$ and
  $(\mathcal{D}_{\Lambda}[p])(0) = -6p'(0) - 8p(0)$.
  Since $2(0 - 1)(7 \cdot 0 - 3) = +6$ and $6(0 - 1)(3 \cdot 0 - 1) = +6$, the actual sign of
  $6p'(0)$ is positive (`eval_dXi_zero`, `eval_dLambda_zero`; disproved on $p = X$ in
  `dXi_eval_zero_erratum_witness` and `dLambda_eval_zero_erratum_witness`).
-/

@[expose] public section

open Filter MeasureTheory Polynomial Set
open scoped Interval Topology

namespace Papers.arxiv_2604_13117

/-! ### Section 1: Basic properties of $\mathcal{D}_{\Xi}$ and $\mathcal{D}_{\Lambda}$ -/

section BasicOperators

/-- The second-order polynomial differential operator
$\mathcal{D}_{\Xi}[f](x) = 4x(x-1)^2 f''(x) + 2(x-1)(7x-3)f'(x) + (6x-5)f(x)$. -/
noncomputable def dXi (R : Type*) [CommRing R] : R[X] →ₗ[R] R[X] where
  toFun f :=
    4 • X * (X - 1) ^ 2 * derivative (derivative f) +
      2 • (X - 1) * (7 • X - 3) * derivative f + (6 • X - 5) * f
  map_add' f g := by
    simp only [derivative_add, mul_add]
    ring
  map_smul' r f := by
    simp only [RingHom.id_apply, smul_eq_C_mul, derivative_C_mul]
    ring

/-- The second-order polynomial differential operator
$\mathcal{D}_{\Lambda}[f](x) = 4x(x-1)^2 f''(x) + 6(x-1)(3x-1)f'(x) + 4(3x-2)f(x)$. -/
noncomputable def dLambda (R : Type*) [CommRing R] : R[X] →ₗ[R] R[X] where
  toFun f :=
    4 • X * (X - 1) ^ 2 * derivative (derivative f) +
      6 • (X - 1) * (3 • X - 1) * derivative f + 4 • (3 • X - 2) * f
  map_add' f g := by
    simp only [derivative_add, mul_add]
    ring
  map_smul' r f := by
    simp only [RingHom.id_apply, smul_eq_C_mul, derivative_C_mul]
    ring

variable {R : Type*} [CommRing R]

theorem dXi_def (f : R[X]) :
    dXi R f =
      4 • X * (X - 1) ^ 2 * derivative (derivative f) +
        2 • (X - 1) * (7 • X - 3) * derivative f + (6 • X - 5) * f :=
  rfl

theorem dLambda_def (f : R[X]) :
    dLambda R f =
      4 • X * (X - 1) ^ 2 * derivative (derivative f) +
        6 • (X - 1) * (3 • X - 1) * derivative f + 4 • (3 • X - 2) * f :=
  rfl

@[simp, grind =]
theorem eval_dXi (f : R[X]) (x : R) :
    (dXi R f).eval x =
      4 * x * (x - 1) ^ 2 * (derivative (derivative f)).eval x +
        2 * (x - 1) * (7 * x - 3) * (derivative f).eval x + (6 * x - 5) * f.eval x := by
  simp only [dXi_def, eval_add, eval_mul, eval_sub, eval_pow, eval_X, eval_one, eval_ofNat,
    eval_natCast, nsmul_eq_mul]
  ring

@[simp, grind =]
theorem eval_dLambda (f : R[X]) (x : R) :
    (dLambda R f).eval x =
      4 * x * (x - 1) ^ 2 * (derivative (derivative f)).eval x +
        6 * (x - 1) * (3 * x - 1) * (derivative f).eval x + 4 * (3 * x - 2) * f.eval x := by
  simp only [dLambda_def, eval_add, eval_mul, eval_sub, eval_pow, eval_X, eval_one, eval_ofNat,
    eval_natCast, nsmul_eq_mul]
  ring

theorem map_dXi {S : Type*} [CommRing S] (φ : R →+* S) (f : R[X]) :
    (dXi R f).map φ = dXi S (f.map φ) := by
  simp only [dXi_def, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_sub,
    Polynomial.map_pow, Polynomial.map_X, Polynomial.map_one, Polynomial.map_ofNat,
    Polynomial.map_natCast, derivative_map, nsmul_eq_mul]

theorem map_dLambda {S : Type*} [CommRing S] (φ : R →+* S) (f : R[X]) :
    (dLambda R f).map φ = dLambda S (f.map φ) := by
  simp only [dLambda_def, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_sub,
    Polynomial.map_pow, Polynomial.map_X, Polynomial.map_one, Polynomial.map_ofNat,
    Polynomial.map_natCast, derivative_map, nsmul_eq_mul]

/-- Action of $\mathcal{D}_{\Xi}$ on $X^m$ for $m \ge 1$. -/
theorem dXi_X_pow (m : ℕ) :
    dXi R (X ^ (m + 1)) =
      C ((4 * ((m : R) + 1) ^ 2 + 10 * ((m : R) + 1) + 6)) * X ^ (m + 2) -
        C ((8 * ((m : R) + 1) ^ 2 + 12 * ((m : R) + 1) + 5)) * X ^ (m + 1) +
        C ((4 * ((m : R) + 1) ^ 2 + 2 * ((m : R) + 1))) * X ^ m := by
  cases m with
  | zero =>
    simp [dXi_def, map_ofNat]
    ring
  | succ k =>
    rw [dXi_def, derivative_X_pow, Nat.add_sub_cancel, derivative_mul, derivative_C,
      zero_mul, zero_add, derivative_X_pow, Nat.add_sub_cancel]
    have h1 : (X : R[X]) ^ (k + 2) = X ^ k * X ^ 2 := by ring
    have h2 : (X : R[X]) ^ (k + 1) = X ^ k * X := by ring
    have h3 : (X : R[X]) ^ (k + 3) = X ^ k * X ^ 3 := by ring
    rw [h3, h1, h2]
    simp only [map_add, map_mul, map_pow, map_ofNat, map_natCast, map_one, nsmul_eq_mul]
    push_cast
    ring

/-- Action of $\mathcal{D}_{\Xi}$ on $1 = X^0$. -/
theorem dXi_one : dXi R (1 : R[X]) = 6 • X - 5 := by
  rw [dXi_def]
  simp

/-- Action of $\mathcal{D}_{\Lambda}$ on $X^m$ for $m \ge 1$. -/
theorem dLambda_X_pow (m : ℕ) :
    dLambda R (X ^ (m + 1)) =
      C ((4 * ((m : R) + 1) ^ 2 + 14 * ((m : R) + 1) + 12)) * X ^ (m + 2) -
        C ((8 * ((m : R) + 1) ^ 2 + 16 * ((m : R) + 1) + 8)) * X ^ (m + 1) +
        C ((4 * ((m : R) + 1) ^ 2 + 2 * ((m : R) + 1))) * X ^ m := by
  cases m with
  | zero =>
    simp [dLambda_def, map_ofNat]
    ring
  | succ k =>
    rw [dLambda_def, derivative_X_pow, Nat.add_sub_cancel, derivative_mul, derivative_C,
      zero_mul, zero_add, derivative_X_pow, Nat.add_sub_cancel]
    have h1 : (X : R[X]) ^ (k + 2) = X ^ k * X ^ 2 := by ring
    have h2 : (X : R[X]) ^ (k + 1) = X ^ k * X := by ring
    have h3 : (X : R[X]) ^ (k + 3) = X ^ k * X ^ 3 := by ring
    rw [h3, h1, h2]
    simp only [map_add, map_mul, map_pow, map_ofNat, map_natCast, map_one, nsmul_eq_mul]
    push_cast
    ring

/-- Action of $\mathcal{D}_{\Lambda}$ on $1 = X^0$. -/
theorem dLambda_one : dLambda R (1 : R[X]) = 4 • (3 • X - 2) := by
  rw [dLambda_def]
  simp

private lemma coeff_dXi_eq (f : R[X]) (k : ℕ) :
    (dXi R f).coeff (k + 1) =
      (4 * (k : R) ^ 2 + 10 * (k : R) + 6) * f.coeff k -
        (8 * ((k : R) + 1) ^ 2 + 12 * ((k : R) + 1) + 5) * f.coeff (k + 1) +
        (4 * ((k : R) + 2) ^ 2 + 2 * ((k : R) + 2)) * f.coeff (k + 2) := by
  have hd : dXi R f =
      C 4 * (X ^ 3 * derivative (derivative f)) -
        C 8 * (X ^ 2 * derivative (derivative f)) +
        C 4 * (X ^ 1 * derivative (derivative f)) +
        C 14 * (X ^ 2 * derivative f) -
        C 20 * (X ^ 1 * derivative f) +
        C 6 * derivative f +
        C 6 * (X ^ 1 * f) -
        C 5 * f := by
    rw [dXi_def]
    simp only [pow_one, map_ofNat, nsmul_eq_mul]
    push_cast
    ring
  rw [hd]
  simp only [coeff_add, coeff_sub, coeff_C_mul, coeff_X_pow_mul', coeff_derivative]
  rcases k with _ | _ | m <;> simp <;> ring

private lemma coeff_dXi_gt_succ {f : R[X]} {k : ℕ} (hk : f.natDegree + 1 < k) :
    (dXi R f).coeff k = 0 := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  rw [coeff_dXi_eq]
  have hm0 : f.coeff m = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
  have hm1 : f.coeff (m + 1) = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
  have hm2 : f.coeff (m + 2) = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
  simp [hm0, hm1, hm2]

private lemma coeff_dXi_natDegree_succ (f : R[X]) :
    (dXi R f).coeff (f.natDegree + 1) =
      (4 * (f.natDegree : R) ^ 2 + 10 * (f.natDegree : R) + 6) * f.leadingCoeff := by
  rw [coeff_dXi_eq, leadingCoeff]
  have h1 : f.coeff (f.natDegree + 1) = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
  have h2 : f.coeff (f.natDegree + 2) = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
  simp [h1, h2]

private lemma coeff_dLambda_eq (f : R[X]) (k : ℕ) :
    (dLambda R f).coeff (k + 1) =
      (4 * (k : R) ^ 2 + 14 * (k : R) + 12) * f.coeff k -
        (8 * ((k : R) + 1) ^ 2 + 16 * ((k : R) + 1) + 8) * f.coeff (k + 1) +
        (4 * ((k : R) + 2) ^ 2 + 2 * ((k : R) + 2)) * f.coeff (k + 2) := by
  have hd : dLambda R f =
      C 4 * (X ^ 3 * derivative (derivative f)) -
        C 8 * (X ^ 2 * derivative (derivative f)) +
        C 4 * (X ^ 1 * derivative (derivative f)) +
        C 18 * (X ^ 2 * derivative f) -
        C 24 * (X ^ 1 * derivative f) +
        C 6 * derivative f +
        C 12 * (X ^ 1 * f) -
        C 8 * f := by
    rw [dLambda_def]
    simp only [pow_one, map_ofNat, nsmul_eq_mul]
    push_cast
    ring
  rw [hd]
  simp only [coeff_add, coeff_sub, coeff_C_mul, coeff_X_pow_mul', coeff_derivative]
  rcases k with _ | _ | m <;> simp <;> ring

private lemma coeff_dLambda_gt_succ {f : R[X]} {k : ℕ} (hk : f.natDegree + 1 < k) :
    (dLambda R f).coeff k = 0 := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  rw [coeff_dLambda_eq]
  have hm0 : f.coeff m = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
  have hm1 : f.coeff (m + 1) = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
  have hm2 : f.coeff (m + 2) = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
  simp [hm0, hm1, hm2]

private lemma coeff_dLambda_natDegree_succ (f : R[X]) :
    (dLambda R f).coeff (f.natDegree + 1) =
      (4 * (f.natDegree : R) ^ 2 + 14 * (f.natDegree : R) + 12) * f.leadingCoeff := by
  rw [coeff_dLambda_eq, leadingCoeff]
  have h1 : f.coeff (f.natDegree + 1) = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
  have h2 : f.coeff (f.natDegree + 2) = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
  simp [h1, h2]

/-- Over any commutative ring, `dXi` maps `R_m[X]` into `R_{m+1}[X]`. -/
theorem natDegree_dXi_le (f : R[X]) : (dXi R f).natDegree ≤ f.natDegree + 1 :=
  natDegree_le_iff_coeff_eq_zero.mpr fun _ hk ↦ coeff_dXi_gt_succ hk

/-- Over any commutative ring, `dLambda` maps `R_m[X]` into `R_{m+1}[X]`. -/
theorem natDegree_dLambda_le (f : R[X]) : (dLambda R f).natDegree ≤ f.natDegree + 1 :=
  natDegree_le_iff_coeff_eq_zero.mpr fun _ hk ↦ coeff_dLambda_gt_succ hk

/-- Over a characteristic-zero integral domain (e.g. `ℝ` or `ℂ`), `dXi` increases `natDegree` by
one for every nonzero polynomial. -/
theorem natDegree_dXi [IsDomain R] [CharZero R] {f : R[X]} (hf : f ≠ 0) :
    (dXi R f).natDegree = f.natDegree + 1 := by
  refine natDegree_eq_of_le_of_coeff_ne_zero (natDegree_dXi_le f) ?_
  rw [coeff_dXi_natDegree_succ]
  have hpoly : (4 * (f.natDegree : R) ^ 2 + 10 * (f.natDegree : R) + 6) =
      ((2 * f.natDegree + 2 : ℕ) : R) * ((2 * f.natDegree + 3 : ℕ) : R) := by
    push_cast
    ring
  rw [hpoly]
  exact mul_ne_zero (mul_ne_zero (Nat.cast_ne_zero.mpr (by omega))
    (Nat.cast_ne_zero.mpr (by omega))) (leadingCoeff_ne_zero.mpr hf)

theorem leadingCoeff_dXi [IsDomain R] [CharZero R] {f : R[X]} (hf : f ≠ 0) :
    (dXi R f).leadingCoeff =
      (4 * (f.natDegree : R) ^ 2 + 10 * (f.natDegree : R) + 6) * f.leadingCoeff := by
  rw [leadingCoeff, natDegree_dXi hf, coeff_dXi_natDegree_succ]

theorem dXi_ne_zero [IsDomain R] [CharZero R] {f : R[X]} (hf : f ≠ 0) : dXi R f ≠ 0 := by
  intro h0
  have hc := congrArg (fun p : R[X] ↦ p.coeff (f.natDegree + 1)) h0
  rw [coeff_zero, coeff_dXi_natDegree_succ] at hc
  have hpoly : (4 * (f.natDegree : R) ^ 2 + 10 * (f.natDegree : R) + 6) =
      ((2 * f.natDegree + 2 : ℕ) : R) * ((2 * f.natDegree + 3 : ℕ) : R) := by
    push_cast
    ring
  rw [hpoly] at hc
  exact mul_ne_zero (mul_ne_zero (Nat.cast_ne_zero.mpr (by omega))
    (Nat.cast_ne_zero.mpr (by omega))) (leadingCoeff_ne_zero.mpr hf) hc

/-- Over a characteristic-zero integral domain, `dLambda` increases `natDegree` by one for every
nonzero polynomial. -/
theorem natDegree_dLambda [IsDomain R] [CharZero R] {f : R[X]} (hf : f ≠ 0) :
    (dLambda R f).natDegree = f.natDegree + 1 := by
  refine natDegree_eq_of_le_of_coeff_ne_zero (natDegree_dLambda_le f) ?_
  rw [coeff_dLambda_natDegree_succ]
  have hpoly : (4 * (f.natDegree : R) ^ 2 + 14 * (f.natDegree : R) + 12) =
      ((2 * f.natDegree + 4 : ℕ) : R) * ((2 * f.natDegree + 3 : ℕ) : R) := by
    push_cast
    ring
  rw [hpoly]
  exact mul_ne_zero (mul_ne_zero (Nat.cast_ne_zero.mpr (by omega))
    (Nat.cast_ne_zero.mpr (by omega))) (leadingCoeff_ne_zero.mpr hf)

theorem leadingCoeff_dLambda [IsDomain R] [CharZero R] {f : R[X]} (hf : f ≠ 0) :
    (dLambda R f).leadingCoeff =
      (4 * (f.natDegree : R) ^ 2 + 14 * (f.natDegree : R) + 12) * f.leadingCoeff := by
  rw [leadingCoeff, natDegree_dLambda hf, coeff_dLambda_natDegree_succ]

theorem dLambda_ne_zero [IsDomain R] [CharZero R] {f : R[X]} (hf : f ≠ 0) : dLambda R f ≠ 0 := by
  intro h0
  have hc := congrArg (fun p : R[X] ↦ p.coeff (f.natDegree + 1)) h0
  rw [coeff_zero, coeff_dLambda_natDegree_succ] at hc
  have hpoly : (4 * (f.natDegree : R) ^ 2 + 14 * (f.natDegree : R) + 12) =
      ((2 * f.natDegree + 4 : ℕ) : R) * ((2 * f.natDegree + 3 : ℕ) : R) := by
    push_cast
    ring
  rw [hpoly] at hc
  exact mul_ne_zero (mul_ne_zero (Nat.cast_ne_zero.mpr (by omega))
    (Nat.cast_ne_zero.mpr (by omega))) (leadingCoeff_ne_zero.mpr hf) hc

/-- Boundary value of $\mathcal{D}_{\Xi}[p]$ at $x = 0$:
$(\mathcal{D}_{\Xi}[p])(0) = 6p'(0) - 5p(0)$.
(Corrects the sign of the $6p'(0)$ term written as $-6p'(0) - 5p(0)$ in `article4.tex` line 251.) -/
theorem eval_dXi_zero (p : R[X]) :
    (dXi R p).eval 0 = 6 * p.derivative.eval 0 - 5 * p.eval 0 := by
  rw [eval_dXi]
  ring

theorem eval_dXi_one (p : R[X]) : (dXi R p).eval 1 = p.eval 1 := by
  rw [eval_dXi]
  ring

/-- Boundary value of $\mathcal{D}_{\Lambda}[p]$ at $x = 0$:
$(\mathcal{D}_{\Lambda}[p])(0) = 6p'(0) - 8p(0)$.
(Corrects the sign of the $6p'(0)$ term written as $-6p'(0) - 8p(0)$ in `article4.tex` line 257.) -/
theorem eval_dLambda_zero (p : R[X]) :
    (dLambda R p).eval 0 = 6 * p.derivative.eval 0 - 8 * p.eval 0 := by
  rw [eval_dLambda]
  ring

theorem eval_dLambda_one (p : R[X]) : (dLambda R p).eval 1 = 4 * p.eval 1 := by
  rw [eval_dLambda]
  ring

/-- Explicit counterexample witnessing that `article4.tex` line 251
(`(D_Xi[p])(0) = -6p'(0) - 5p(0)`) fails on `p = X`, where `(D_Xi[X])(0) = 6 ≠ -6`. -/
theorem dXi_eval_zero_erratum_witness :
    (dXi ℝ X).eval 0 ≠ -6 * (X : ℝ[X]).derivative.eval 0 - 5 * (X : ℝ[X]).eval 0 := by
  norm_num

/-- Explicit counterexample witnessing that `article4.tex` line 257
(`(D_Lambda[p])(0) = -6p'(0) - 8p(0)`) fails on `p = X`, where `(D_Lambda[X])(0) = 6 ≠ -6`. -/
theorem dLambda_eval_zero_erratum_witness :
    (dLambda ℝ X).eval 0 ≠ -6 * (X : ℝ[X]).derivative.eval 0 - 8 * (X : ℝ[X]).eval 0 := by
  norm_num

/-- Both operators preserve the ideal $(X - 1)R[X]$. -/
theorem X_sub_one_dvd_dXi {p : R[X]} (hp : X - 1 ∣ p) : X - 1 ∣ dXi R p := by
  rw [← C_1, dvd_iff_isRoot, IsRoot] at hp ⊢
  simp [hp]

theorem X_sub_one_dvd_dLambda {p : R[X]} (hp : X - 1 ∣ p) : X - 1 ∣ dLambda R p := by
  rw [← C_1, dvd_iff_isRoot, IsRoot] at hp ⊢
  simp [hp]

/-- Vanishing at $x = 0$ is not preserved by $\mathcal{D}_{\Xi}$ or $\mathcal{D}_{\Lambda}$:
for $p = X$, $p(0) = 0$ while $(\mathcal{D}_{\Xi}[X])(0) = (\mathcal{D}_{\Lambda}[X])(0) = 6$. -/
theorem dXi_eval_zero_ne_zero_witness :
    (X : ℝ[X]).eval 0 = 0 ∧ (dXi ℝ X).eval 0 ≠ 0 := by
  norm_num

theorem dLambda_eval_zero_ne_zero_witness :
    (X : ℝ[X]).eval 0 = 0 ∧ (dLambda ℝ X).eval 0 ≠ 0 := by
  norm_num

end BasicOperators

/-! ### Section 1 (Analytic): Differential operators on scalar functions -/

section FunctionOperators

/-- The second-order differential operator $\mathcal{D}_{\Xi}$ acting on functions `ℝ → ℝ`. -/
noncomputable def dXiFun (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  4 * x * (x - 1) ^ 2 * deriv (deriv f) x +
    2 * (x - 1) * (7 * x - 3) * deriv f x + (6 * x - 5) * f x

/-- The second-order differential operator $\mathcal{D}_{\Lambda}$ acting on functions `ℝ → ℝ`. -/
noncomputable def dLambdaFun (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  4 * x * (x - 1) ^ 2 * deriv (deriv f) x +
    6 * (x - 1) * (3 * x - 1) * deriv f x + 4 * (3 * x - 2) * f x

theorem dXiFun_def (f : ℝ → ℝ) (x : ℝ) :
    dXiFun f x =
      4 * x * (x - 1) ^ 2 * deriv (deriv f) x +
        2 * (x - 1) * (7 * x - 3) * deriv f x + (6 * x - 5) * f x :=
  rfl

theorem dLambdaFun_def (f : ℝ → ℝ) (x : ℝ) :
    dLambdaFun f x =
      4 * x * (x - 1) ^ 2 * deriv (deriv f) x +
        6 * (x - 1) * (3 * x - 1) * deriv f x + 4 * (3 * x - 2) * f x :=
  rfl

theorem deriv_poly_eval (p : ℝ[X]) :
    deriv (fun x : ℝ ↦ p.eval x) = fun x ↦ p.derivative.eval x :=
  funext fun x ↦ (Polynomial.hasDerivAt p x).deriv

theorem contDiff_poly_eval (p : ℝ[X]) : ContDiff ℝ 2 (fun x : ℝ ↦ p.eval x) := by
  have heq : (fun x : ℝ ↦ p.eval x) = fun x ↦ ∑ i ∈ Finset.range (p.natDegree + 1),
      p.coeff i * x ^ i :=
    funext fun x ↦ eval_eq_sum_range x
  rw [heq]
  fun_prop

@[simp]
theorem dXiFun_polynomial (p : ℝ[X]) (x : ℝ) :
    dXiFun (fun y ↦ p.eval y) x = (dXi ℝ p).eval x := by
  rw [dXiFun_def, eval_dXi, deriv_poly_eval p, deriv_poly_eval p.derivative]

@[simp]
theorem dLambdaFun_polynomial (p : ℝ[X]) (x : ℝ) :
    dLambdaFun (fun y ↦ p.eval y) x = (dLambda ℝ p).eval x := by
  rw [dLambdaFun_def, eval_dLambda, deriv_poly_eval p, deriv_poly_eval p.derivative]

theorem dXiFun_congr {f g : ℝ → ℝ} {s : Set ℝ} (hs : IsOpen s) (hfg : EqOn f g s)
    {x : ℝ} (hx : x ∈ s) : dXiFun f x = dXiFun g x := by
  have hev : f =ᶠ[𝓝 x] g := Filter.eventuallyEq_of_mem (hs.mem_nhds hx) hfg
  have hd1 : deriv f =ᶠ[𝓝 x] deriv g := hev.deriv
  rw [dXiFun_def, dXiFun_def, hev.eq_of_nhds, hd1.eq_of_nhds, hd1.deriv.eq_of_nhds]

theorem dLambdaFun_congr {f g : ℝ → ℝ} {s : Set ℝ} (hs : IsOpen s) (hfg : EqOn f g s)
    {x : ℝ} (hx : x ∈ s) : dLambdaFun f x = dLambdaFun g x := by
  have hev : f =ᶠ[𝓝 x] g := Filter.eventuallyEq_of_mem (hs.mem_nhds hx) hfg
  have hd1 : deriv f =ᶠ[𝓝 x] deriv g := hev.deriv
  rw [dLambdaFun_def, dLambdaFun_def, hev.eq_of_nhds, hd1.eq_of_nhds, hd1.deriv.eq_of_nhds]

end FunctionOperators

/-! ### Section 2: Factorization and formal weighted self-adjoint form -/

section FactorizationAndSturmLiouville

/-- The first-order differential operator $A_n[f] := 2(X - 1)f' + n f$. -/
noncomputable def aOp (R : Type*) [CommRing R] (n : ℕ) : R[X] →ₗ[R] R[X] where
  toFun f := 2 • (X - 1) * derivative f + (n : R[X]) * f
  map_add' f g := by
    simp only [derivative_add, mul_add]
    ring
  map_smul' r f := by
    simp only [RingHom.id_apply, smul_eq_C_mul, derivative_C_mul]
    ring

/-- The first-order differential operator $B_n[f] := 2X(X - 1)f' + ((n + 1)X - 1) f$. -/
noncomputable def bOp (R : Type*) [CommRing R] (n : ℕ) : R[X] →ₗ[R] R[X] where
  toFun f := 2 • X * (X - 1) * derivative f + (((n + 1 : ℕ) : R[X]) * X - 1) * f
  map_add' f g := by
    simp only [derivative_add, mul_add]
    ring
  map_smul' r f := by
    simp only [RingHom.id_apply, smul_eq_C_mul, derivative_C_mul]
    ring

variable {R : Type*} [CommRing R]

theorem aOp_def (n : ℕ) (f : R[X]) :
    aOp R n f = 2 • (X - 1) * derivative f + (n : R[X]) * f :=
  rfl

theorem bOp_def (n : ℕ) (f : R[X]) :
    bOp R n f = 2 • X * (X - 1) * derivative f + (((n + 1 : ℕ) : R[X]) * X - 1) * f :=
  rfl

@[simp, grind =]
theorem eval_aOp (n : ℕ) (f : R[X]) (x : R) :
    (aOp R n f).eval x = 2 * (x - 1) * f.derivative.eval x + (n : R) * f.eval x := by
  simp only [aOp_def, eval_add, eval_mul, eval_sub, eval_X, eval_one, eval_natCast, nsmul_eq_mul]
  ring

@[simp, grind =]
theorem eval_bOp (n : ℕ) (f : R[X]) (x : R) :
    (bOp R n f).eval x =
      2 * x * (x - 1) * f.derivative.eval x + (((n : R) + 1) * x - 1) * f.eval x := by
  simp only [bOp_def, eval_add, eval_mul, eval_sub, eval_X, eval_one, eval_natCast, Nat.cast_succ,
    nsmul_eq_mul]
  ring

theorem map_aOp {S : Type*} [CommRing S] (φ : R →+* S) (n : ℕ) (f : R[X]) :
    (aOp R n f).map φ = aOp S n (f.map φ) := by
  simp only [aOp_def, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_X,
    Polynomial.map_one, Polynomial.map_natCast, derivative_map, nsmul_eq_mul]

theorem map_bOp {S : Type*} [CommRing S] (φ : R →+* S) (n : ℕ) (f : R[X]) :
    (bOp R n f).map φ = bOp S n (f.map φ) := by
  simp only [bOp_def, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_X,
    Polynomial.map_one, Polynomial.map_natCast, derivative_map, nsmul_eq_mul]

/-- General composition $(A_n \circ B_n)[f]$ (`\label{prop:factorization}` proof formula). -/
theorem aOp_comp_bOp (n : ℕ) (f : R[X]) :
    aOp R n (bOp R n f) =
      4 • X * (X - 1) ^ 2 * derivative (derivative f) +
        2 • (X - 1) * (((2 * n + 5 : ℕ) : R[X]) * X - 3) * derivative f +
        ((((n + 1) * (n + 2) : ℕ) : R[X]) * X - ((3 * n + 2 : ℕ) : R[X])) * f := by
  rw [aOp_def, bOp_def]
  simp only [derivative_add, derivative_mul, derivative_sub, derivative_natCast, derivative_X,
    derivative_one, sub_zero, zero_mul, mul_one, nsmul_eq_mul]
  push_cast
  ring

/-- Factorization $\mathcal{D}_{\Xi} = A_1 \circ B_1$. -/
theorem dXi_eq_aOp_comp_bOp : dXi R = (aOp R 1).comp (bOp R 1) := by
  refine LinearMap.ext fun f ↦ ?_
  rw [LinearMap.comp_apply, aOp_comp_bOp, dXi_def]
  push_cast
  ring

/-- Factorization $\mathcal{D}_{\Lambda} = A_2 \circ B_2$. -/
theorem dLambda_eq_aOp_comp_bOp : dLambda R = (aOp R 2).comp (bOp R 2) := by
  refine LinearMap.ext fun f ↦ ?_
  rw [LinearMap.comp_apply, aOp_comp_bOp, dLambda_def]
  push_cast
  ring

/-- The first-order operator $A_n$ acting on functions `ℝ → ℝ`. -/
noncomputable def aFun (n : ℕ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  2 * (x - 1) * deriv f x + (n : ℝ) * f x

/-- The first-order operator $B_n$ acting on functions `ℝ → ℝ`. -/
noncomputable def bFun (n : ℕ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  2 * x * (x - 1) * deriv f x + (((n : ℝ) + 1) * x - 1) * f x

@[simp]
theorem aFun_polynomial (n : ℕ) (p : ℝ[X]) (x : ℝ) :
    aFun n (fun y ↦ p.eval y) x = (aOp ℝ n p).eval x := by
  rw [aFun, eval_aOp, deriv_poly_eval p]

@[simp]
theorem bFun_polynomial (n : ℕ) (p : ℝ[X]) (x : ℝ) :
    bFun n (fun y ↦ p.eval y) x = (bOp ℝ n p).eval x := by
  rw [bFun, eval_bOp, deriv_poly_eval p]

/-- Factorization $\mathcal{D}_{\Xi}[f](x) = A_1[B_1[f]](x)$ for twice-differentiable functions. -/
theorem dXiFun_eq_aFun_comp_bFun {f : ℝ → ℝ} {x : ℝ} (hf : DifferentiableAt ℝ f x)
    (hf' : DifferentiableAt ℝ (deriv f) x) :
    dXiFun f x = aFun 1 (bFun 1 f) x := by
  have hp1 : HasDerivAt (fun y : ℝ ↦ 2 * y * (y - 1)) (4 * x - 2) x :=
    (((hasDerivAt_id' x).const_mul 2).fun_mul
      ((hasDerivAt_id' x).sub_const 1)).congr_deriv (by ring)
  have h1 : HasDerivAt (fun y : ℝ ↦ 2 * y * (y - 1) * deriv f y)
      ((4 * x - 2) * deriv f x + 2 * x * (x - 1) * deriv (deriv f) x) x :=
    hp1.fun_mul hf'.hasDerivAt
  have hp2 : HasDerivAt (fun y : ℝ ↦ (((1 : ℕ) : ℝ) + 1) * y - 1) 2 x :=
    (((hasDerivAt_id' x).const_mul (((1 : ℕ) : ℝ) + 1)).sub_const 1).congr_deriv (by ring)
  have h2 : HasDerivAt (fun y : ℝ ↦ ((((1 : ℕ) : ℝ) + 1) * y - 1) * f y)
      (2 * f x + ((((1 : ℕ) : ℝ) + 1) * x - 1) * deriv f x) x :=
    hp2.fun_mul hf.hasDerivAt
  have hb : deriv (bFun 1 f) x =
      ((4 * x - 2) * deriv f x + 2 * x * (x - 1) * deriv (deriv f) x) +
        (2 * f x + ((((1 : ℕ) : ℝ) + 1) * x - 1) * deriv f x) := by
    unfold bFun
    exact (h1.fun_add h2).deriv
  rw [aFun, hb, bFun, dXiFun_def]
  norm_num
  ring

/-- Factorization $\mathcal{D}_{\Lambda}[f](x) = A_2[B_2[f]](x)$ for twice-differentiable
functions. -/
theorem dLambdaFun_eq_aFun_comp_bFun {f : ℝ → ℝ} {x : ℝ} (hf : DifferentiableAt ℝ f x)
    (hf' : DifferentiableAt ℝ (deriv f) x) :
    dLambdaFun f x = aFun 2 (bFun 2 f) x := by
  have hp1 : HasDerivAt (fun y : ℝ ↦ 2 * y * (y - 1)) (4 * x - 2) x :=
    (((hasDerivAt_id' x).const_mul 2).fun_mul
      ((hasDerivAt_id' x).sub_const 1)).congr_deriv (by ring)
  have h1 : HasDerivAt (fun y : ℝ ↦ 2 * y * (y - 1) * deriv f y)
      ((4 * x - 2) * deriv f x + 2 * x * (x - 1) * deriv (deriv f) x) x :=
    hp1.fun_mul hf'.hasDerivAt
  have hp2 : HasDerivAt (fun y : ℝ ↦ ((2 : ℝ) + 1) * y - 1) 3 x :=
    (((hasDerivAt_id' x).const_mul ((2 : ℝ) + 1)).sub_const 1).congr_deriv (by ring)
  have h2 : HasDerivAt (fun y : ℝ ↦ (((2 : ℝ) + 1) * y - 1) * f y)
      (3 * f x + (((2 : ℝ) + 1) * x - 1) * deriv f x) x :=
    hp2.fun_mul hf.hasDerivAt
  have hb : deriv (bFun 2 f) x =
      ((4 * x - 2) * deriv f x + 2 * x * (x - 1) * deriv (deriv f) x) +
        (3 * f x + (((2 : ℝ) + 1) * x - 1) * deriv f x) := by
    unfold bFun
    exact (h1.fun_add h2).deriv
  rw [aFun, hb, bFun, dLambdaFun_def]
  norm_num
  ring

/-- Weight function $\rho_{\Xi}(x) = x^{1/2}$ for $\mathcal{D}_{\Xi}$. -/
noncomputable def weightXi (x : ℝ) : ℝ := Real.sqrt x

/-- Weight function $\rho_{\Lambda}(x) = x^{1/2}(1 - x)$ for $\mathcal{D}_{\Lambda}$. -/
noncomputable def weightLambda (x : ℝ) : ℝ := Real.sqrt x * (1 - x)

/-- Leading divergence coefficient $p_{\Xi}(x) = 4 x^{3/2} (x - 1)^2$. -/
noncomputable def pCoeffXi (x : ℝ) : ℝ := 4 * (x * Real.sqrt x) * (x - 1) ^ 2

/-- Leading divergence coefficient $p_{\Lambda}(x) = 4 x^{3/2} (1 - x)^3$. -/
noncomputable def pCoeffLambda (x : ℝ) : ℝ := 4 * (x * Real.sqrt x) * (1 - x) ^ 3

lemma hasDerivAt_mul_sqrt {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun y : ℝ ↦ y * Real.sqrt y) (3 / 2 * Real.sqrt x) x := by
  have hs := Real.hasDerivAt_sqrt hx.ne'
  refine ((hasDerivAt_id' x).fun_mul hs).congr_deriv ?_
  have hsq : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hx.le
  field_simp [Real.sqrt_ne_zero'.mpr hx]
  linarith

lemma hasDerivAt_pCoeffXi {x : ℝ} (hx : 0 < x) :
    HasDerivAt pCoeffXi (2 * Real.sqrt x * (x - 1) * (7 * x - 3)) x := by
  have hpoly : HasDerivAt (fun y : ℝ ↦ (y - 1) ^ 2) (2 * (x - 1)) x :=
    (((hasDerivAt_id' x).sub_const 1).pow 2).congr_deriv (by ring)
  have hm : HasDerivAt (fun y : ℝ ↦ 4 * (y * Real.sqrt y) * (y - 1) ^ 2)
      (4 * (3 / 2 * Real.sqrt x) * (x - 1) ^ 2 + 4 * (x * Real.sqrt x) * (2 * (x - 1))) x :=
    ((hasDerivAt_mul_sqrt hx).const_mul 4).fun_mul hpoly
  exact hm.congr_deriv (by ring)

lemma hasDerivAt_pCoeffLambda {x : ℝ} (hx : 0 < x) :
    HasDerivAt pCoeffLambda (6 * Real.sqrt x * (1 - x) ^ 2 * (1 - 3 * x)) x := by
  have hpoly : HasDerivAt (fun y : ℝ ↦ (1 - y) ^ 3) (-3 * (1 - x) ^ 2) x :=
    (((hasDerivAt_const x (1 : ℝ)).fun_sub (hasDerivAt_id' x)).pow 3).congr_deriv (by ring)
  have hm : HasDerivAt (fun y : ℝ ↦ 4 * (y * Real.sqrt y) * (1 - y) ^ 3)
      (4 * (3 / 2 * Real.sqrt x) * (1 - x) ^ 3 + 4 * (x * Real.sqrt x) * (-3 * (1 - x) ^ 2)) x :=
    ((hasDerivAt_mul_sqrt hx).const_mul 4).fun_mul hpoly
  exact hm.congr_deriv (by ring)

/-- Weighted Sturm–Liouville form for $\mathcal{D}_{\Xi}$ on $x > 0$. -/
theorem dXiFun_eq_weighted_form {f : ℝ → ℝ} {x : ℝ} (hx : 0 < x)
    (hf' : DifferentiableAt ℝ (deriv f) x) :
    dXiFun f x =
      (weightXi x)⁻¹ *
        (deriv (fun y ↦ pCoeffXi y * deriv f y) x + weightXi x * (6 * x - 5) * f x) := by
  have hd : HasDerivAt (fun y ↦ pCoeffXi y * deriv f y)
      (2 * Real.sqrt x * (x - 1) * (7 * x - 3) * deriv f x + pCoeffXi x * deriv (deriv f) x) x :=
    (hasDerivAt_pCoeffXi hx).fun_mul hf'.hasDerivAt
  have hsq_pos : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx
  rw [hd.deriv, dXiFun_def, weightXi, pCoeffXi]
  field_simp [hsq_pos.ne']
  ring

/-- Weighted Sturm–Liouville form for $\mathcal{D}_{\Lambda}$ on $x > 0$, $x \neq 1$. -/
theorem dLambdaFun_eq_weighted_form {f : ℝ → ℝ} {x : ℝ} (hx : 0 < x) (hx1 : x ≠ 1)
    (hf' : DifferentiableAt ℝ (deriv f) x) :
    dLambdaFun f x =
      (weightLambda x)⁻¹ *
        (deriv (fun y ↦ pCoeffLambda y * deriv f y) x +
          4 * weightLambda x * (3 * x - 2) * f x) := by
  have hd : HasDerivAt (fun y ↦ pCoeffLambda y * deriv f y)
      (6 * Real.sqrt x * (1 - x) ^ 2 * (1 - 3 * x) * deriv f x +
        pCoeffLambda x * deriv (deriv f) x) x :=
    (hasDerivAt_pCoeffLambda hx).fun_mul hf'.hasDerivAt
  have hsq_pos : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx
  have h1x : 1 - x ≠ 0 := sub_ne_zero.mpr hx1.symm
  rw [hd.deriv, dLambdaFun_def, weightLambda, pCoeffLambda]
  field_simp [hsq_pos.ne', h1x]
  ring

/-- Weighted $L^2((0, 1), x^{1/2}\,dx)$ inner product for $\mathcal{D}_{\Xi}$. -/
noncomputable def innerXi (f g : ℝ → ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..1, f x * g x * weightXi x

/-- Weighted $L^2((0, 1), x^{1/2}(1 - x)\,dx)$ inner product for $\mathcal{D}_{\Lambda}$. -/
noncomputable def innerLambda (f g : ℝ → ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..1, f x * g x * weightLambda x

lemma hasDerivAt_wronskian_pCoeffXi {f g : ℝ → ℝ} {x : ℝ} (hx : 0 < x)
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x)
    (hf' : DifferentiableAt ℝ (deriv f) x) (hg' : DifferentiableAt ℝ (deriv g) x) :
    HasDerivAt (fun y ↦ pCoeffXi y * (deriv f y * g y - f y * deriv g y))
      ((dXiFun f x * g x - f x * dXiFun g x) * weightXi x) x := by
  have h1 : HasDerivAt (fun y ↦ pCoeffXi y * deriv f y * g y)
      ((2 * Real.sqrt x * (x - 1) * (7 * x - 3) * deriv f x + pCoeffXi x * deriv (deriv f) x) *
          g x + (pCoeffXi x * deriv f x) * deriv g x) x :=
    ((hasDerivAt_pCoeffXi hx).fun_mul hf'.hasDerivAt).fun_mul hg.hasDerivAt
  have h2 : HasDerivAt (fun y ↦ f y * (pCoeffXi y * deriv g y))
      (deriv f x * (pCoeffXi x * deriv g x) +
        f x * (2 * Real.sqrt x * (x - 1) * (7 * x - 3) * deriv g x +
          pCoeffXi x * deriv (deriv g) x)) x :=
    hf.hasDerivAt.fun_mul ((hasDerivAt_pCoeffXi hx).fun_mul hg'.hasDerivAt)
  refine (h1.fun_sub h2).congr_of_eventuallyEq (Eventually.of_forall fun y ↦ by ring)
    |>.congr_deriv ?_
  rw [dXiFun_def, dXiFun_def, weightXi, pCoeffXi]
  ring

lemma hasDerivAt_wronskian_pCoeffLambda {f g : ℝ → ℝ} {x : ℝ} (hx : 0 < x)
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x)
    (hf' : DifferentiableAt ℝ (deriv f) x) (hg' : DifferentiableAt ℝ (deriv g) x) :
    HasDerivAt (fun y ↦ pCoeffLambda y * (deriv f y * g y - f y * deriv g y))
      ((dLambdaFun f x * g x - f x * dLambdaFun g x) * weightLambda x) x := by
  have h1 : HasDerivAt (fun y ↦ pCoeffLambda y * deriv f y * g y)
      ((6 * Real.sqrt x * (1 - x) ^ 2 * (1 - 3 * x) * deriv f x +
          pCoeffLambda x * deriv (deriv f) x) * g x +
        (pCoeffLambda x * deriv f x) * deriv g x) x :=
    ((hasDerivAt_pCoeffLambda hx).fun_mul hf'.hasDerivAt).fun_mul hg.hasDerivAt
  have h2 : HasDerivAt (fun y ↦ f y * (pCoeffLambda y * deriv g y))
      (deriv f x * (pCoeffLambda x * deriv g x) +
        f x * (6 * Real.sqrt x * (1 - x) ^ 2 * (1 - 3 * x) * deriv g x +
          pCoeffLambda x * deriv (deriv g) x)) x :=
    hf.hasDerivAt.fun_mul ((hasDerivAt_pCoeffLambda hx).fun_mul hg'.hasDerivAt)
  refine (h1.fun_sub h2).congr_of_eventuallyEq (Eventually.of_forall fun y ↦ by ring)
    |>.congr_deriv ?_
  rw [dLambdaFun_def, dLambdaFun_def, weightLambda, pCoeffLambda]
  ring

private lemma contDiff_to_diff {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) :
    Continuous f ∧ Continuous (deriv f) ∧ Continuous (deriv (deriv f)) ∧
      (∀ x, DifferentiableAt ℝ f x) ∧ (∀ x, DifferentiableAt ℝ (deriv f) x) := by
  have hd1 : ContDiff ℝ 1 (deriv f) := hf.deriv' (n := 1)
  have hd2 : ContDiff ℝ 0 (deriv (deriv f)) := hd1.deriv' (n := 0)
  exact ⟨hf.continuous, hd1.continuous, hd2.continuous,
    fun x ↦ hf.differentiable (by norm_num) x, fun x ↦ hd1.differentiable (by norm_num) x⟩

/-- Lagrange/Green boundary identity for $\mathcal{D}_{\Xi}$ on $[a, b] \subseteq (0, \infty)$. -/
theorem integral_dXiFun_sub_eq_boundary {f g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (ha : 0 < a)
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) :
    ∫ x in a..b, (dXiFun f x * g x - f x * dXiFun g x) * weightXi x =
      pCoeffXi b * (deriv f b * g b - f b * deriv g b) -
        pCoeffXi a * (deriv f a * g a - f a * deriv g a) := by
  obtain ⟨hf1, hf2, hf3, hf_d, hf'_d⟩ := contDiff_to_diff hf
  obtain ⟨hg1, hg2, hg3, hg_d, hg'_d⟩ := contDiff_to_diff hg
  have hcont :
      ContinuousOn (fun y ↦ pCoeffXi y * (deriv f y * g y - f y * deriv g y)) (Icc a b) := by
    rw [show (fun y ↦ pCoeffXi y * (deriv f y * g y - f y * deriv g y)) = fun y ↦
        4 * (y * Real.sqrt y) * (y - 1) ^ 2 * (deriv f y * g y - f y * deriv g y) from rfl]
    fun_prop
  have hint : IntervalIntegrable
      (fun x ↦ (dXiFun f x * g x - f x * dXiFun g x) * weightXi x) volume a b := by
    rw [show (fun x ↦ (dXiFun f x * g x - f x * dXiFun g x) * weightXi x) = fun x ↦
        ((4 * x * (x - 1) ^ 2 * deriv (deriv f) x + 2 * (x - 1) * (7 * x - 3) * deriv f x +
          (6 * x - 5) * f x) * g x - f x * (4 * x * (x - 1) ^ 2 * deriv (deriv g) x +
          2 * (x - 1) * (7 * x - 3) * deriv g x + (6 * x - 5) * g x)) * Real.sqrt x from rfl]
    exact Continuous.intervalIntegrable (by fun_prop) a b
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hcont
    (fun x hx ↦ hasDerivAt_wronskian_pCoeffXi (ha.trans hx.1) (hf_d x) (hg_d x) (hf'_d x) (hg'_d x))
    hint

/-- Formal self-adjointness of $\mathcal{D}_{\Xi}$ with respect to
$\langle f, g \rangle_{\Xi} = \int_0^1 f(x) g(x) x^{1/2}\,dx$. -/
theorem innerXi_dXiFun_symm {f g : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) :
    innerXi (dXiFun f) g = innerXi f (dXiFun g) := by
  obtain ⟨hf1, hf2, hf3, hf_d, hf'_d⟩ := contDiff_to_diff hf
  obtain ⟨hg1, hg2, hg3, hg_d, hg'_d⟩ := contDiff_to_diff hg
  have hcx : Continuous (dXiFun f) := by
    rw [show dXiFun f = fun x ↦ 4 * x * (x - 1) ^ 2 * deriv (deriv f) x +
        2 * (x - 1) * (7 * x - 3) * deriv f x + (6 * x - 5) * f x from rfl]
    fun_prop
  have hcy : Continuous (dXiFun g) := by
    rw [show dXiFun g = fun x ↦ 4 * x * (x - 1) ^ 2 * deriv (deriv g) x +
        2 * (x - 1) * (7 * x - 3) * deriv g x + (6 * x - 5) * g x from rfl]
    fun_prop
  have hint1 : IntervalIntegrable (fun x ↦ dXiFun f x * g x * weightXi x) volume 0 1 :=
    Continuous.intervalIntegrable (by simp only [weightXi]; fun_prop) 0 1
  have hint2 : IntervalIntegrable (fun x ↦ f x * dXiFun g x * weightXi x) volume 0 1 :=
    Continuous.intervalIntegrable (by simp only [weightXi]; fun_prop) 0 1
  have hcont : ContinuousOn (fun y ↦ pCoeffXi y * (deriv f y * g y - f y * deriv g y))
      (Icc (0 : ℝ) 1) := by
    rw [show (fun y ↦ pCoeffXi y * (deriv f y * g y - f y * deriv g y)) = fun y ↦
        4 * (y * Real.sqrt y) * (y - 1) ^ 2 * (deriv f y * g y - f y * deriv g y) from rfl]
    fun_prop
  have hsub : ∫ x in (0 : ℝ)..1, (dXiFun f x * g x - f x * dXiFun g x) * weightXi x = 0 := by
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (a := (0 : ℝ)) (b := 1)
      zero_le_one hcont
      (fun x hx ↦ hasDerivAt_wronskian_pCoeffXi hx.1 (hf_d x) (hg_d x) (hf'_d x) (hg'_d x))
      (Continuous.intervalIntegrable (by simp only [weightXi]; fun_prop) 0 1)
    have hp0 : pCoeffXi 0 = 0 := by simp [pCoeffXi]
    have hp1 : pCoeffXi 1 = 0 := by simp [pCoeffXi]
    simpa [hp0, hp1] using h
  rw [innerXi, innerXi, ← sub_eq_zero, ← intervalIntegral.integral_sub hint1 hint2]
  exact (intervalIntegral.integral_congr fun x _ ↦ by ring).trans hsub

/-- Formal self-adjointness of $\mathcal{D}_{\Lambda}$ with respect to
$\langle f, g \rangle_{\Lambda} = \int_0^1 f(x) g(x) x^{1/2}(1 - x)\,dx$. -/
theorem innerLambda_dLambdaFun_symm {f g : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) :
    innerLambda (dLambdaFun f) g = innerLambda f (dLambdaFun g) := by
  obtain ⟨hf1, hf2, hf3, hf_d, hf'_d⟩ := contDiff_to_diff hf
  obtain ⟨hg1, hg2, hg3, hg_d, hg'_d⟩ := contDiff_to_diff hg
  have hcx : Continuous (dLambdaFun f) := by
    rw [show dLambdaFun f = fun x ↦ 4 * x * (x - 1) ^ 2 * deriv (deriv f) x +
        6 * (x - 1) * (3 * x - 1) * deriv f x + 4 * (3 * x - 2) * f x from rfl]
    fun_prop
  have hcy : Continuous (dLambdaFun g) := by
    rw [show dLambdaFun g = fun x ↦ 4 * x * (x - 1) ^ 2 * deriv (deriv g) x +
        6 * (x - 1) * (3 * x - 1) * deriv g x + 4 * (3 * x - 2) * g x from rfl]
    fun_prop
  have hint1 : IntervalIntegrable (fun x ↦ dLambdaFun f x * g x * weightLambda x) volume 0 1 :=
    Continuous.intervalIntegrable (by simp only [weightLambda]; fun_prop) 0 1
  have hint2 : IntervalIntegrable (fun x ↦ f x * dLambdaFun g x * weightLambda x) volume 0 1 :=
    Continuous.intervalIntegrable (by simp only [weightLambda]; fun_prop) 0 1
  have hcont : ContinuousOn (fun y ↦ pCoeffLambda y * (deriv f y * g y - f y * deriv g y))
      (Icc (0 : ℝ) 1) := by
    rw [show (fun y ↦ pCoeffLambda y * (deriv f y * g y - f y * deriv g y)) = fun y ↦
        4 * (y * Real.sqrt y) * (1 - y) ^ 3 * (deriv f y * g y - f y * deriv g y) from rfl]
    fun_prop
  have hsub : ∫ x in (0 : ℝ)..1, (dLambdaFun f x * g x - f x * dLambdaFun g x) * weightLambda x =
      0 := by
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (a := (0 : ℝ)) (b := 1)
      zero_le_one hcont
      (fun x hx ↦ hasDerivAt_wronskian_pCoeffLambda hx.1 (hf_d x) (hg_d x) (hf'_d x) (hg'_d x))
      (Continuous.intervalIntegrable (by simp only [weightLambda]; fun_prop) 0 1)
    have hp0 : pCoeffLambda 0 = 0 := by simp [pCoeffLambda]
    have hp1 : pCoeffLambda 1 = 0 := by simp [pCoeffLambda]
    simpa [hp0, hp1] using h
  rw [innerLambda, innerLambda, ← sub_eq_zero, ← intervalIntegral.integral_sub hint1 hint2]
  exact (intervalIntegral.integral_congr fun x _ ↦ by ring).trans hsub

/-- Polynomial specialization of formal self-adjointness for $\mathcal{D}_{\Xi}$. -/
theorem innerXi_dXi_symm (p q : ℝ[X]) :
    innerXi (fun x ↦ (dXi ℝ p).eval x) (fun x ↦ q.eval x) =
      innerXi (fun x ↦ p.eval x) (fun x ↦ (dXi ℝ q).eval x) := by
  have hp : (fun x ↦ (dXi ℝ p).eval x) = dXiFun (fun x ↦ p.eval x) :=
    funext fun x ↦ (dXiFun_polynomial p x).symm
  have hq : (fun x ↦ (dXi ℝ q).eval x) = dXiFun (fun x ↦ q.eval x) :=
    funext fun x ↦ (dXiFun_polynomial q x).symm
  rw [hp, hq]
  exact innerXi_dXiFun_symm (contDiff_poly_eval p) (contDiff_poly_eval q)

/-- Polynomial specialization of formal self-adjointness for $\mathcal{D}_{\Lambda}$. -/
theorem innerLambda_dLambda_symm (p q : ℝ[X]) :
    innerLambda (fun x ↦ (dLambda ℝ p).eval x) (fun x ↦ q.eval x) =
      innerLambda (fun x ↦ p.eval x) (fun x ↦ (dLambda ℝ q).eval x) := by
  have hp : (fun x ↦ (dLambda ℝ p).eval x) = dLambdaFun (fun x ↦ p.eval x) :=
    funext fun x ↦ (dLambdaFun_polynomial p x).symm
  have hq : (fun x ↦ (dLambda ℝ q).eval x) = dLambdaFun (fun x ↦ q.eval x) :=
    funext fun x ↦ (dLambdaFun_polynomial q x).symm
  rw [hp, hq]
  exact innerLambda_dLambdaFun_symm (contDiff_poly_eval p) (contDiff_poly_eval q)

end FactorizationAndSturmLiouville

end Papers.arxiv_2604_13117
