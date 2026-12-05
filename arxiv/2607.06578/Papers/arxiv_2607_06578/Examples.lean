module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antonio J. Durán, Mario Pérez, Juan L.
   Varona, "Zeros of GKP sequences of polynomials", arXiv:2607.06578 (v1),
   https://arxiv.org/abs/2607.06578. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_06578.Defs
public import PaperLib.Analysis.OrthogonalPolynomials.Jacobi
public import PaperLib.Combinatorics.Derangements.EulerianSeries
public import PaperLib.Combinatorics.Derangements.Excedance
public import PaperLib.Combinatorics.Enumerative.FubiniPolynomial
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Combinatorics.Enumerative.Stirling
public import Mathlib.NumberTheory.LSeries.RiemannZeta

import PaperLib.Analysis.OrthogonalPolynomials.JacobiZeros
import PaperLib.NumberTheory.BernoulliPolynomial.Genocchi
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.NumberTheory.LSeries.HurwitzZetaValues
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Classical Polynomial Families as GKP Sequences

Formalizes Section 2 (Examples 2.1, 2.2, and 2.3) of Durán, Pérez, and Varona, showing that
tangent/hyperbolic tangent and secant/hyperbolic secant derivative polynomials, Eulerian and
Fubini (modified Eulerian) polynomials, and classical Jacobi polynomials arise as
Graham–Knuth–Patashnik (GKP) sequences of polynomials.

## Main declarations

* **Section 2.1 (Tangent and Secant polynomials)**:
  - `Papers.«arxiv-2607.06578».tangentPoly`,
    `Papers.«arxiv-2607.06578».iteratedDeriv_tan_eq_eval_tangentPoly`,
    `Papers.«arxiv-2607.06578».tanhDerivPoly`,
    `Papers.«arxiv-2607.06578».tanhDerivPoly_eq_tangentPoly_complex`,
    `Papers.«arxiv-2607.06578».tangentPoly_zero_sign_counterexample`,
    `Papers.«arxiv-2607.06578».tanhDerivPoly_eq_gkpSeq`,
    `Papers.«arxiv-2607.06578».tanhDerivPoly_add_two_eq`: tangent polynomials $P_n$ via
    $d^n/dx^n \tan x = P_{n+1}(\tan x)$, complex substitution $T_n(x) = -i^n P_n(ix)$ for
    $n \ge 1$ (with $n = 0$ counterexample), and GKP reduction
    $T_{n+2}(x) = (1 - x^2) s_n^{0, -2}(x)$.
  - `Papers.«arxiv-2607.06578».secantPoly`,
    `Papers.«arxiv-2607.06578».iteratedDeriv_sec_eq_eval_secantPoly`,
    `Papers.«arxiv-2607.06578».sechDerivPoly`,
    `Papers.«arxiv-2607.06578».sechDerivPoly_eq_secantPoly_complex`,
    `Papers.«arxiv-2607.06578».sechDerivPoly_eq_gkpSeq`: secant polynomials $Q_n$ via
    $d^n/dx^n \sec x = Q_n(\tan x)\sec x$, complex substitution $R_n(x) = i^n Q_n(ix)$, and
    GKP reduction $R_n = s_n^{0, -1}$.
* **Section 2.2 (Eulerian and Fubini polynomials)**:
  - `Papers.«arxiv-2607.06578».eulerianPolyReal`, `Papers.«arxiv-2607.06578».eulerianPolyReal_rec`,
    `Papers.«arxiv-2607.06578».eulerianPolyReal_eq_gkpPoly`,
    `Papers.«arxiv-2607.06578».eulerianPolyReal_eval_neg_one_eq_zeta`: real Eulerian polynomials
    $\mathfrak{e}_n$, their differential-difference recurrence, representation as a general
    GKP sequence, and $\mathfrak{e}_n(-1) = (2^{n+1} - 4^{n+1})\zeta(-n)$.
  - `Papers.«arxiv-2607.06578».factorial_mul_stirlingSecond_eq_sum_eulerianNumber`,
    `Papers.«arxiv-2607.06578».fubini_eq_sum_eulerianNumber_mul_X_add_one_pow`,
    `Papers.«arxiv-2607.06578».fubini_eq_eval_eulerianPolyReal`,
    `Papers.«arxiv-2607.06578».fubini_succ`,
    `Papers.«arxiv-2607.06578».fubini_succ_eq_gkpSeq`: Fubini (modified Eulerian) polynomials
    `Polynomial.fubini ℝ n`, combinatorial Stirling–Eulerian conversion, relation
    $e_n(x) = x^n \mathfrak{e}_n(1 + 1/x)$, and differential/GKP identities
    $e_{n+1}(x) = (-2)^{-n} x\, s_n^{0, -2}(1 + 2x)$ (`\eqref{reul}`, `\eqref{reulx}`).
* **Section 2.3 (Jacobi polynomials)**:
  - `Papers.«arxiv-2607.06578».jacobiPoly_backward_shift`,
    `Papers.«arxiv-2607.06578».gkpSeq_jacobi_le`, `Papers.«arxiv-2607.06578».gkpSeq_jacobi`:
    backward-shift differential step and exact identification
    $s_n^{\phi, \psi^n}(x) = (-1)^n 2^n n!\, P_n^{(\alpha, \beta)}(x)$.

## Source correspondence

* `GKP-pol-para-arxiv.tex`:
  - Section 2.1, Tangent and Secant polynomials (lines 304–349).
  - Section 2.2, Eulerian polynomials (lines 351–404, `\eqref{reul}`, `\eqref{reulx}`).
  - Section 2.3, Jacobi polynomials (lines 407–423).

## Formalization notes

* In Section 2.1 (`GKP-pol-para-arxiv.tex:313`), the source defines $T_n(x) = -i^n P_n(ix)$ with
  $T_0 = P_0 = 1$, which has a sign discrepancy at $n = 0$ ($-i^0 P_0(ix) = -1 \ne 1 = T_0(x)$)
  while holding for all $n \ge 1$ (`tangentPoly_zero_sign_counterexample`).
-/

@[expose] public section

noncomputable section

open Polynomial Finset

namespace Papers.arxiv_2607_06578

section TangentAndSecant

/-- Tangent derivative polynomials `P_n(x)` defined recursively by `P_0 = 1`, `P_1 = X`, and
`P_{n+1} = (1 + X^2) P_n'` for `n ≥ 1`, satisfying `d^n/dx^n tan x = P_{n+1}(tan x)`. -/
def tangentPoly : ℕ → ℝ[X]
  | 0 => 1
  | 1 => X
  | n + 2 => (1 + X ^ 2) * (tangentPoly (n + 1)).derivative

/-- Base value `tangentPoly 0 = 1`. -/
@[simp]
theorem tangentPoly_zero : tangentPoly 0 = 1 := rfl

/-- Linear value `tangentPoly 1 = X`. -/
@[simp]
theorem tangentPoly_one : tangentPoly 1 = X := rfl

/-- Recursive step `P_{n+1} = (1 + X^2) P_n'` for all `n ≥ 1`. -/
theorem tangentPoly_succ_of_pos {n : ℕ} (hn : 1 ≤ n) :
    tangentPoly (n + 1) = (1 + X ^ 2) * (tangentPoly n).derivative := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rfl

/-- Analytic characterization of `tangentPoly`: for `cos x ≠ 0` and `n : ℕ`,
`d^n/dx^n tan x = P_{n+1}(tan x)`. -/
theorem iteratedDeriv_tan_eq_eval_tangentPoly (n : ℕ) {x : ℝ} (hcos : Real.cos x ≠ 0) :
    iteratedDeriv n Real.tan x = (tangentPoly (n + 1)).eval (Real.tan x) := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    rw [iteratedDeriv_succ]
    have hnhds : ∀ᶠ t in nhds x, Real.cos t ≠ 0 :=
      Real.continuous_cos.continuousAt.eventually_ne hcos
    have heq : iteratedDeriv n Real.tan =ᶠ[nhds x]
        fun t ↦ (tangentPoly (n + 1)).eval (Real.tan t) :=
      hnhds.mono fun _ ht ↦ ih ht
    rw [heq.deriv_eq]
    have htan : HasDerivAt (fun t ↦ (tangentPoly (n + 1)).eval (Real.tan t))
        ((tangentPoly (n + 1)).derivative.eval (Real.tan x) * (1 / Real.cos x ^ 2)) x :=
      ((tangentPoly (n + 1)).hasDerivAt (Real.tan x)).comp x (Real.hasDerivAt_tan hcos)
    have hsq : 1 / Real.cos x ^ 2 = 1 + Real.tan x ^ 2 := by
      have hid := Real.one_add_tan_sq_mul_cos_sq_eq_one hcos
      have hcos2 : Real.cos x ^ 2 ≠ 0 := pow_ne_zero 2 hcos
      field_simp [hcos2]
      rw [mul_comm]
      exact hid.symm
    rw [htan.deriv, hsq, tangentPoly_succ_of_pos (Nat.succ_pos n)]
    simp only [eval_mul, eval_add, eval_one, eval_pow, eval_X]
    ring

/-- Hyperbolic tangent derivative polynomials `T_n(x)`, defined recursively by
`T_0 = 1`, `T_1 = X`, and `T_{n+1} = (1 - X^2) T_n'` for `n ≥ 1`. -/
def tanhDerivPoly : ℕ → ℝ[X]
  | 0 => 1
  | 1 => X
  | n + 2 => (1 - X ^ 2) * (tanhDerivPoly (n + 1)).derivative

/-- Base value `tanhDerivPoly 0 = 1`. -/
@[simp]
theorem tanhDerivPoly_zero : tanhDerivPoly 0 = 1 := rfl

/-- Linear value `tanhDerivPoly 1 = X`. -/
@[simp]
theorem tanhDerivPoly_one : tanhDerivPoly 1 = X := rfl

/-- Recursive step `T_{n+1} = (1 - X^2) T_n'` for all `n ≥ 1`. -/
theorem tanhDerivPoly_succ_of_pos {n : ℕ} (hn : 1 ≤ n) :
    tanhDerivPoly (n + 1) = (1 - X ^ 2) * (tanhDerivPoly n).derivative := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rfl

/-- Quadratic value `T_2(X) = 1 - X^2`. -/
@[simp]
theorem tanhDerivPoly_two : tanhDerivPoly 2 = 1 - X ^ 2 := by
  simp [tanhDerivPoly]

/-- Complex substitution relating `T_n` and `P_n` (`GKP-pol-para-arxiv.tex:313`): for all
`n ≥ 1`, `T_n(X) = -i^n P_n(i X)` in `ℂ[X]`. -/
theorem tanhDerivPoly_eq_tangentPoly_complex {n : ℕ} (hn : 1 ≤ n) :
    (tanhDerivPoly n).map (algebraMap ℝ ℂ) =
      C (-Complex.I ^ n) * ((tangentPoly n).map (algebraMap ℝ ℂ)).comp (C Complex.I * X) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  clear hn
  induction m with
  | zero =>
    simp only [Nat.zero_add, pow_one, tanhDerivPoly_one, tangentPoly_one, Polynomial.map_X,
      X_comp]
    rw [← mul_assoc, ← C_mul, neg_mul, Complex.I_mul_I, neg_neg, map_one, one_mul]
  | succ m ih =>
    have hm1 : 1 ≤ m + 1 := Nat.succ_pos m
    rw [tanhDerivPoly_succ_of_pos hm1, tangentPoly_succ_of_pos hm1]
    simp only [Polynomial.map_sub, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_one,
      Polynomial.map_pow, Polynomial.map_X, ← Polynomial.derivative_map]
    rw [ih, derivative_mul, derivative_C, zero_mul, zero_add]
    have hcomp_der :
        (((tangentPoly (m + 1)).map (algebraMap ℝ ℂ)).comp (C Complex.I * X)).derivative =
          (((tangentPoly (m + 1)).map (algebraMap ℝ ℂ)).derivative.comp (C Complex.I * X)) *
            C Complex.I := by
      rw [derivative_comp, derivative_mul, derivative_C, zero_mul, zero_add, derivative_X, mul_one]
      ring
    rw [hcomp_der]
    simp only [mul_comp, add_comp, one_comp, pow_comp, X_comp]
    have hsub : (1 + (C Complex.I * X) ^ 2 : ℂ[X]) = 1 - X ^ 2 := by
      rw [mul_pow, ← C_pow, Complex.I_sq, map_neg, map_one]
      ring
    have hpow_rhs : C (-Complex.I ^ (m + 1 + 1)) = C (-Complex.I ^ (m + 1)) * C Complex.I := by
      rw [pow_succ Complex.I (m + 1), ← neg_mul, map_mul]
    rw [hsub, hpow_rhs]
    ring

/-- Counterexample at `n = 0` to `T_n(x) = -i^n P_n(ix)` in `GKP-pol-para-arxiv.tex:313`:
`-i^0 P_0(i x) = -1 ≠ 1 = T_0(x)`. -/
theorem tangentPoly_zero_sign_counterexample :
    (tanhDerivPoly 0).map (algebraMap ℝ ℂ) ≠
      C (-Complex.I ^ 0) * ((tangentPoly 0).map (algebraMap ℝ ℂ)).comp (C Complex.I * X) := by
  intro h
  have hc := congrArg (fun p : ℂ[X] ↦ p.eval 0) h
  norm_num at hc

/-- Representation of `tanhDerivPoly` as the normalized GKP sequence `s_n^{0, ψ̂}` with
`ψ̂_1 = 1` and `ψ̂_i = 0` for `i ≥ 2`. -/
theorem tanhDerivPoly_eq_gkpSeq (n : ℕ) :
    tanhDerivPoly n = gkpSeq (fun _ ↦ 0) (fun i ↦ if i = 1 then 1 else 0) n := by
  match n with
  | 0 => rfl
  | 1 =>
    simp [gkpSeq_succ]
  | m + 2 =>
    have ih := tanhDerivPoly_eq_gkpSeq (m + 1)
    rw [tanhDerivPoly_succ_of_pos (by omega), ih, gkpSeq_succ]
    simp

/-- Factorization of `T_{n+2}` removing the common roots at `±1`:
`T_{n+2}(X) = (1 - X^2) s_n^{0, -2}(X)`. -/
theorem tanhDerivPoly_add_two_eq (n : ℕ) :
    tanhDerivPoly (n + 2) = (1 - X ^ 2) * gkpSeq (fun _ ↦ 0) (fun _ ↦ -2) n := by
  let φ : ℕ → ℝ := fun _ ↦ 0
  let ψ : ℕ → ℝ := fun i ↦ if i = 1 then 1 else 0
  have hm1 : (gkpSeq φ ψ 2).eval (-1) = 0 := by
    rw [eval_neg_one_gkpSeq, Finset.prod_Icc_succ_top (by omega : 1 ≤ 2)]
    simp [φ, ψ]
  have hp1 : (gkpSeq φ ψ 2).eval 1 = 0 := by
    rw [eval_one_gkpSeq, Finset.prod_Icc_succ_top (by omega : 1 ≤ 2)]
    simp [φ, ψ]
  have hfac := gkpSeq_add_two_eq_of_eval_pm_one hm1 hp1 n
  have hconst : ψ 1 * (1 - ψ 2) = 1 := by simp [ψ]
  have hφ' : (fun i ↦ φ (i + 2)) = fun _ ↦ (0 : ℝ) := rfl
  have hψ' : (fun i ↦ ψ (i + 2) - 2) = fun _ ↦ (-2 : ℝ) := by
    ext i
    simp [ψ]
  rw [tanhDerivPoly_eq_gkpSeq]
  change gkpSeq φ ψ (n + 2) = (1 - X ^ 2) * gkpSeq (fun _ ↦ 0) (fun _ ↦ -2) n
  rw [hfac, hconst, hφ', hψ']
  simp

/-- Secant derivative polynomials `Q_n(x)` defined recursively by `Q_0 = 1` and
`Q_{n+1} = (1 + X^2) Q_n' + X Q_n`, satisfying `d^n/dx^n sec x = Q_n(tan x) sec x`. -/
def secantPoly : ℕ → ℝ[X]
  | 0 => 1
  | n + 1 => (1 + X ^ 2) * (secantPoly n).derivative + X * secantPoly n

/-- Base value `secantPoly 0 = 1`. -/
@[simp]
theorem secantPoly_zero : secantPoly 0 = 1 := rfl

/-- Recursive step for `secantPoly`. -/
@[simp]
theorem secantPoly_succ (n : ℕ) :
    secantPoly (n + 1) = (1 + X ^ 2) * (secantPoly n).derivative + X * secantPoly n :=
  rfl

/-- Analytic characterization of `secantPoly`: for `cos x ≠ 0` and `n : ℕ`,
`d^n/dx^n (cos x)⁻¹ = Q_n(tan x) (cos x)⁻¹`. -/
theorem iteratedDeriv_sec_eq_eval_secantPoly (n : ℕ) {x : ℝ} (hcos : Real.cos x ≠ 0) :
    iteratedDeriv n (fun t ↦ (Real.cos t)⁻¹) x =
      (secantPoly n).eval (Real.tan x) * (Real.cos x)⁻¹ := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    rw [iteratedDeriv_succ]
    have hnhds : ∀ᶠ t in nhds x, Real.cos t ≠ 0 :=
      Real.continuous_cos.continuousAt.eventually_ne hcos
    have heq : iteratedDeriv n (fun t ↦ (Real.cos t)⁻¹) =ᶠ[nhds x]
        fun t ↦ (secantPoly n).eval (Real.tan t) * (Real.cos t)⁻¹ :=
      hnhds.mono fun _ ht ↦ ih ht
    rw [heq.deriv_eq]
    have hsec : HasDerivAt (fun t ↦ (Real.cos t)⁻¹)
        (Real.tan x * (Real.cos x)⁻¹) x := by
      have h := (Real.hasDerivAt_cos x).inv hcos
      refine h.congr_deriv ?_
      rw [Real.tan_eq_sin_div_cos]
      ring
    have hpoly : HasDerivAt (fun t ↦ (secantPoly n).eval (Real.tan t))
        ((secantPoly n).derivative.eval (Real.tan x) * (1 / Real.cos x ^ 2)) x :=
      ((secantPoly n).hasDerivAt (Real.tan x)).comp x (Real.hasDerivAt_tan hcos)
    have hsq : 1 / Real.cos x ^ 2 = 1 + Real.tan x ^ 2 := by
      have hid := Real.one_add_tan_sq_mul_cos_sq_eq_one hcos
      have hcos2 : Real.cos x ^ 2 ≠ 0 := pow_ne_zero 2 hcos
      field_simp [hcos2]
      rw [mul_comm]
      exact hid.symm
    have hmul : HasDerivAt (fun t ↦ (secantPoly n).eval (Real.tan t) * (Real.cos t)⁻¹)
        ((secantPoly n).derivative.eval (Real.tan x) * (1 / Real.cos x ^ 2) * (Real.cos x)⁻¹ +
          (secantPoly n).eval (Real.tan x) * (Real.tan x * (Real.cos x)⁻¹)) x :=
      hpoly.mul hsec
    rw [hmul.deriv, hsq, secantPoly_succ]
    simp only [eval_add, eval_mul, eval_one, eval_pow, eval_X]
    ring

/-- Hyperbolic secant derivative polynomials `R_n(x) = i^n Q_n(i x)`, defined recursively by
`R_0 = 1` and `R_{n+1} = (1 - X^2) R_n' - X R_n`. -/
def sechDerivPoly : ℕ → ℝ[X]
  | 0 => 1
  | n + 1 => (1 - X ^ 2) * (sechDerivPoly n).derivative - X * sechDerivPoly n

/-- Base value `sechDerivPoly 0 = 1`. -/
@[simp]
theorem sechDerivPoly_zero : sechDerivPoly 0 = 1 := rfl

/-- Recursive step for `sechDerivPoly`. -/
@[simp]
theorem sechDerivPoly_succ (n : ℕ) :
    sechDerivPoly (n + 1) = (1 - X ^ 2) * (sechDerivPoly n).derivative - X * sechDerivPoly n :=
  rfl

/-- Complex substitution relating `R_n` and `Q_n` (`GKP-pol-para-arxiv.tex:336`): for all
`n : ℕ`, `R_n(X) = i^n Q_n(i X)` in `ℂ[X]`. -/
theorem sechDerivPoly_eq_secantPoly_complex (n : ℕ) :
    (sechDerivPoly n).map (algebraMap ℝ ℂ) =
      C (Complex.I ^ n) * ((secantPoly n).map (algebraMap ℝ ℂ)).comp (C Complex.I * X) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sechDerivPoly_succ, secantPoly_succ]
    simp only [Polynomial.map_sub, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_one,
      Polynomial.map_pow, Polynomial.map_X, ← Polynomial.derivative_map]
    rw [ih, derivative_mul, derivative_C, zero_mul, zero_add]
    have hcomp_der : (((secantPoly n).map (algebraMap ℝ ℂ)).comp (C Complex.I * X)).derivative =
        (((secantPoly n).map (algebraMap ℝ ℂ)).derivative.comp (C Complex.I * X)) *
          C Complex.I := by
      rw [derivative_comp, derivative_mul, derivative_C, zero_mul, zero_add, derivative_X, mul_one]
      ring
    rw [hcomp_der, add_comp, mul_comp, mul_comp, add_comp, one_comp, pow_comp, X_comp]
    have hsub : (1 + (C Complex.I * X) ^ 2 : ℂ[X]) = 1 - X ^ 2 := by
      rw [mul_pow, ← C_pow, Complex.I_sq, map_neg, map_one]
      ring
    have hlin : -(X * C (Complex.I ^ n)) = C (Complex.I ^ (n + 1)) * (C Complex.I * X) := by
      rw [pow_succ Complex.I n, map_mul]
      calc -(X * C (Complex.I ^ n)) = C (Complex.I ^ n) * (-(1 : ℂ[X]) * X) := by ring
        _ = C (Complex.I ^ n) * (C (Complex.I * Complex.I) * X) := by
              rw [← sq, Complex.I_sq, map_neg, map_one]
        _ = (C (Complex.I ^ n) * C Complex.I) * (C Complex.I * X) := by
              rw [map_mul]; ring
    rw [hsub, mul_add, ← mul_assoc _ (C Complex.I * X), ← hlin, pow_succ Complex.I n, map_mul]
    ring

/-- Representation of `sechDerivPoly` as the normalized GKP sequence `s_n^{0, -1}`. -/
theorem sechDerivPoly_eq_gkpSeq (n : ℕ) :
    sechDerivPoly n = gkpSeq (fun _ ↦ 0) (fun _ ↦ -1) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [sechDerivPoly_succ, ih, gkpSeq_succ]
    simp only [map_zero, map_neg, map_one, zero_add]
    ring

end TangentAndSecant

section EulerianAndFubini

/-- Real Eulerian polynomials `𝔢_n(X)`, defined by `𝔢_0 = 1` and
`𝔢_n(X) = ∑_{j=0}^{n-1} ⟨n  atop j⟩ X^j` for `n ≥ 1`. -/
def eulerianPolyReal : ℕ → ℝ[X]
  | 0 => 1
  | n + 1 => ∑ j ∈ range (n + 1), C ((n + 1).eulerianNumber j : ℝ) * X ^ j

/-- Base value `eulerianPolyReal 0 = 1`. -/
@[simp]
theorem eulerianPolyReal_zero : eulerianPolyReal 0 = 1 := rfl

/-- Linear value `eulerianPolyReal 1 = 1`. -/
@[simp]
theorem eulerianPolyReal_one : eulerianPolyReal 1 = 1 := by
  simp [eulerianPolyReal]

/-- For `n ≥ 1`, `eulerianPolyReal n` coincides with `Polynomial.hirzebruchEulerianPoly ℝ n`. -/
theorem eulerianPolyReal_eq_hirzebruchEulerianPoly {n : ℕ} (hn : 1 ≤ n) :
    eulerianPolyReal n = hirzebruchEulerianPoly ℝ n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rfl

/-- Differential-difference recurrence for `eulerianPolyReal`: for every `n ≥ 1`,
`𝔢_n(X) = X (1 - X) 𝔢_{n-1}'(X) + (1 + (n - 1) X) 𝔢_{n-1}(X)`. -/
theorem eulerianPolyReal_rec {n : ℕ} (hn : 1 ≤ n) :
    eulerianPolyReal n =
      X * (1 - X) * (eulerianPolyReal (n - 1)).derivative +
        (1 + C ((n - 1 : ℕ) : ℝ) * X) * eulerianPolyReal (n - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rcases m with _ | m
  · simp
  · rw [Nat.add_sub_cancel, eulerianPolyReal_eq_hirzebruchEulerianPoly (by omega),
      eulerianPolyReal_eq_hirzebruchEulerianPoly (by omega),
      hirzebruchEulerianPoly_succ ℝ (by omega)]
    ring

/-- Representation of `eulerianPolyReal` as the general GKP sequence with `a = -1`, `b = 1`,
`c = 0`, `φ_j = 1`, and `ψ_j = j - 1`. -/
theorem eulerianPolyReal_eq_gkpPoly (n : ℕ) :
    eulerianPolyReal n = gkpPoly (-1) 1 0 (fun _ ↦ 1) (fun j ↦ (j : ℝ) - 1) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [eulerianPolyReal_rec (Nat.succ_pos n), Nat.succ_sub_one, ih, gkpPoly_succ]
    simp only [map_neg, map_one, map_zero, Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
    ring

private lemma nat_pow_eq_sum_stirlingSecond_local (x n : ℕ) :
    x ^ n = ∑ j ∈ range (n + 1), x.choose j * (j.factorial * Nat.stirlingSecond n j) := by
  induction n generalizing x with
  | zero => simp [Nat.stirlingSecond_zero]
  | succ l ih =>
    have hsplit : ∀ k ∈ range (l + 2),
        x.choose k * (k.factorial * Nat.stirlingSecond (l + 1) k) =
          (x.choose k * (k.factorial * (k * Nat.stirlingSecond l k)) +
            x.choose k * (k.factorial * (if k = 0 then 0 else Nat.stirlingSecond l (k - 1)))) :=
      fun k _ ↦ by rcases k with _ | k <;> simp [Nat.stirlingSecond_succ_zero,
        Nat.stirlingSecond_succ_succ]; ring
    have hmul : ∀ k ∈ range (l + 1),
        x.choose k * (k.factorial * (k * Nat.stirlingSecond l k)) +
          x.choose (k + 1) * ((k + 1).factorial * Nat.stirlingSecond l k) =
          x * (x.choose k * (k.factorial * Nat.stirlingSecond l k)) := fun k _ ↦ by
      calc
        x.choose k * (k.factorial * (k * Nat.stirlingSecond l k)) +
            x.choose (k + 1) * ((k + 1).factorial * Nat.stirlingSecond l k)
          = x.choose k * (k.factorial * (k * Nat.stirlingSecond l k)) +
              (x.choose (k + 1) * (k + 1)) * (k.factorial * Nat.stirlingSecond l k) := by
                rw [Nat.factorial_succ]; ring
        _ = x.choose k * (k.factorial * (k * Nat.stirlingSecond l k)) +
              (x.choose k * (x - k)) * (k.factorial * Nat.stirlingSecond l k) := by
                rw [← Nat.choose_succ_right_eq x k]
        _ = x * (x.choose k * (k.factorial * Nat.stirlingSecond l k)) := by
              by_cases hkx : k ≤ x
              · have hsum : k + (x - k) = x := Nat.add_sub_cancel' hkx
                calc
                  x.choose k * (k.factorial * (k * Nat.stirlingSecond l k)) +
                      x.choose k * (x - k) * (k.factorial * Nat.stirlingSecond l k)
                    = (k + (x - k)) * (x.choose k * (k.factorial * Nat.stirlingSecond l k)) := by
                        ring
                  _ = _ := by rw [hsum]
              · simp [Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hkx)]
    rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib]
    have hshift :
        ∑ k ∈ range (l + 2),
            x.choose k * (k.factorial * (if k = 0 then 0 else Nat.stirlingSecond l (k - 1))) =
          ∑ k ∈ range (l + 1),
            x.choose (k + 1) * ((k + 1).factorial * Nat.stirlingSecond l k) := by
      rw [Finset.sum_range_succ']
      simp
    have hfirst :
        ∑ k ∈ range (l + 2), x.choose k * (k.factorial * (k * Nat.stirlingSecond l k)) =
          ∑ k ∈ range (l + 1), x.choose k * (k.factorial * (k * Nat.stirlingSecond l k)) := by
      rw [Finset.sum_range_succ, Nat.stirlingSecond_eq_zero_of_lt (Nat.lt_succ_self l)]
      simp
    rw [hshift, hfirst, ← Finset.sum_add_distrib, Finset.sum_congr rfl hmul, ← Finset.mul_sum,
      ← ih x, pow_succ']

/-- Combinatorial identity expressing `j! S(n, j)` in terms of Eulerian numbers (`GKP` /
`GKP-pol-para-arxiv.tex:384`): for all `j ≤ n`,
`j! S(n, j) = ∑_{k=0}^n ⟨n atop k⟩ \binom{k}{n - j}`. -/
theorem factorial_mul_stirlingSecond_eq_sum_eulerianNumber {n j : ℕ} (hjn : j ≤ n) :
    j.factorial * n.stirlingSecond j =
      ∑ k ∈ range (n + 1), n.eulerianNumber k * k.choose (n - j) := by
  rcases n with _ | m
  · obtain rfl : j = 0 := by omega
    simp [Nat.stirlingSecond_zero]
  · set n : ℕ := m + 1
    have hn : 1 ≤ n := Nat.succ_pos m
    let R : ℕ → ℕ := fun r ↦ ∑ k ∈ range (n + 1), n.eulerianNumber k * k.choose (n - r)
    have hsum_eq : ∀ x : ℕ,
        ∑ r ∈ range (n + 1), x.choose r * (r.factorial * n.stirlingSecond r) =
          ∑ r ∈ range (n + 1), x.choose r * R r := fun x ↦ by
      rw [← nat_pow_eq_sum_stirlingSecond_local x n, ← Nat.sum_eulerianNumber_mul_choose hn x]
      have hw : ∑ k ∈ range n, n.eulerianNumber k * (x + k).choose n =
          ∑ k ∈ range (n + 1), n.eulerianNumber k * (x + k).choose n := by
        symm
        rw [Finset.sum_range_succ, Nat.eulerianNumber_eq_zero_of_le hn le_rfl, zero_mul, add_zero]
      rw [hw]
      have hexp : ∀ k : ℕ, (x + k).choose n =
          ∑ r ∈ range (n + 1), x.choose r * k.choose (n - r) := fun k ↦ by
        rw [Nat.add_choose_eq, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
          (fun a b ↦ x.choose a * k.choose b)]
      simp_rw [hexp, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      dsimp only [R]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ by ring
    have hall : ∀ r ≤ n, r.factorial * n.stirlingSecond r = R r := by
      intro r hr
      induction r using Nat.strong_induction_on with
      | ind x ih =>
        have h := hsum_eq x
        have hsplit : ∀ f : ℕ → ℕ,
            ∑ r ∈ range (n + 1), x.choose r * f r =
              (∑ r ∈ range x, x.choose r * f r) + f x := fun f ↦ by
          have hsub : range (n + 1) = range (x + 1) ∪ Ico (x + 1) (n + 1) := by
            ext k; simp only [mem_range, mem_union, mem_Ico]; omega
          rw [hsub, Finset.sum_union (Finset.disjoint_left.mpr fun k hk1 hk2 ↦ by
            simp only [mem_range, mem_Ico] at hk1 hk2; omega)]
          have htail : ∑ k ∈ Ico (x + 1) (n + 1), x.choose k * f k = 0 :=
            Finset.sum_eq_zero fun k hk ↦ by
              rw [Nat.choose_eq_zero_of_lt (mem_Ico.mp hk).1, zero_mul]
          rw [htail, add_zero, Finset.sum_range_succ, Nat.choose_self, one_mul]
        rw [hsplit (fun r ↦ r.factorial * n.stirlingSecond r), hsplit R] at h
        have hpre : ∑ r ∈ range x, x.choose r * (r.factorial * n.stirlingSecond r) =
            ∑ r ∈ range x, x.choose r * R r :=
          Finset.sum_congr rfl fun r hr' ↦ by
            have hrx : r < x := mem_range.mp hr'
            rw [ih r hrx (le_trans hrx.le hr)]
        omega
    exact hall j hjn

/-- Polynomial bridge between `Polynomial.fubini ℝ n` and Eulerian numbers:
`e_n(X) = ∑_{k=0}^n ⟨n atop k⟩ X^{n-k} (X + 1)^k`. -/
theorem fubini_eq_sum_eulerianNumber_mul_X_add_one_pow (n : ℕ) :
    Polynomial.fubini ℝ n =
      ∑ k ∈ range (n + 1), C (n.eulerianNumber k : ℝ) * X ^ (n - k) * (X + 1) ^ k := by
  ext j
  rw [Polynomial.coeff_fubini, finsetSum_coeff]
  simp_rw [mul_assoc, coeff_C_mul, coeff_X_pow_mul']
  by_cases hjn : j ≤ n
  · have hsum :
        ∑ k ∈ range (n + 1), (n.eulerianNumber k : ℝ) *
            (if n - k ≤ j then ((X + 1 : ℝ[X]) ^ k).coeff (j - (n - k)) else 0) =
          ∑ k ∈ range (n + 1), (n.eulerianNumber k : ℝ) * (k.choose (n - j) : ℝ) := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkn : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
      split_ifs with hle
      · rw [show (X + 1 : ℝ[X]) = X + C (1 : ℝ) by simp, coeff_X_add_C_pow, one_pow, one_mul]
        have hsym : k.choose (j - (n - k)) = k.choose (n - j) := by
          rw [← Nat.choose_symm (by omega : j - (n - k) ≤ k)]
          congr 1; omega
        rw [hsym]
      · rw [Nat.choose_eq_zero_of_lt (by omega : k < n - j), Nat.cast_zero]
    rw [hsum]
    have hid := congrArg (Nat.cast : ℕ → ℝ)
      (factorial_mul_stirlingSecond_eq_sum_eulerianNumber hjn)
    push_cast at hid
    exact hid
  · have hnj : n < j := Nat.lt_of_not_ge hjn
    rw [Nat.stirlingSecond_eq_zero_of_lt hnj, Nat.cast_zero, mul_zero]
    symm
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
    split_ifs with hle
    · have hgt : k < j - (n - k) := by omega
      rw [coeff_eq_zero_of_natDegree_lt ((natDegree_pow_le).trans_lt (by simp [hgt])), mul_zero]
    · simp

/-- Pointwise identity relating Fubini and Eulerian polynomials (`GKP-pol-para-arxiv.tex:380`):
for all `n : ℕ` and `x ≠ 0`, `e_n(x) = x^n 𝔢_n(1 + 1/x)`. -/
theorem fubini_eq_eval_eulerianPolyReal (n : ℕ) {x : ℝ} (hx : x ≠ 0) :
    (Polynomial.fubini ℝ n).eval x = x ^ n * (eulerianPolyReal n).eval (1 + 1 / x) := by
  rw [fubini_eq_sum_eulerianNumber_mul_X_add_one_pow]
  rcases n with _ | m
  · simp
  · rw [Finset.sum_range_succ, Nat.eulerianNumber_eq_zero_of_le (Nat.succ_pos m) le_rfl]
    simp only [Nat.cast_zero, map_zero, zero_mul, add_zero, eval_finsetSum, eval_mul, eval_C,
      eval_pow, eval_X, eval_add, eval_one]
    simp only [eulerianPolyReal, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkm : k < m + 1 := mem_range.mp hk
    have h1x : x + 1 = x * (1 + 1 / x) := by field_simp [hx]
    rw [h1x, mul_pow]
    calc (((m + 1).eulerianNumber k : ℕ) : ℝ) * x ^ (m + 1 - k) * (x ^ k * (1 + 1 / x) ^ k)
        = (((m + 1).eulerianNumber k : ℕ) : ℝ) * (x ^ (m + 1 - k) * x ^ k) * (1 + 1 / x) ^ k := by
            ring
      _ = (((m + 1).eulerianNumber k : ℕ) : ℝ) * x ^ (m + 1) * (1 + 1 / x) ^ k := by
            rw [← pow_add, Nat.sub_add_cancel hkm.le]
      _ = x ^ (m + 1) * ((((m + 1).eulerianNumber k : ℕ) : ℝ) * (1 + 1 / x) ^ k) := by ring

/-- Evaluation of Eulerian polynomials at `-1` in terms of the Riemann zeta function at negative
integers (`GKP-pol-para-arxiv.tex:369`): `𝔢_n(-1) = (2^{n+1} - 4^{n+1}) ζ(-n)` for all
`n : ℕ`. -/
theorem eulerianPolyReal_eval_neg_one_eq_zeta (n : ℕ) :
    (((eulerianPolyReal n).eval (-1 : ℝ) : ℝ) : ℂ) =
      ((2 : ℂ) ^ (n + 1) - (4 : ℂ) ^ (n + 1)) * riemannZeta (-(n : ℂ)) := by
  have h1 : (1 - PowerSeries.C (-1 / 2 : ℚ) * (PowerSeries.exp ℚ - 1)) *
      (PowerSeries.mk fun k ↦ algebraMap ℚ ℚ (1 / (k.factorial : ℚ)) *
        fubiniPoly (-1 / 2 : ℚ) k) = 1 :=
    PowerSeries.one_sub_exp_mul_fubini (-1 / 2 : ℚ)
  have hhalf : (1 - PowerSeries.C (-1 / 2 : ℚ) * (PowerSeries.exp ℚ - 1)) =
      PowerSeries.C (1 / 2 : ℚ) * (PowerSeries.exp ℚ + 1) := by
    have hneg : PowerSeries.C (-1 / 2 : ℚ) = -(PowerSeries.C (1 / 2 : ℚ)) := by
      rw [← map_neg]; norm_num
    have htwo : (2 : PowerSeries ℚ) = PowerSeries.C 2 := (map_ofNat _ 2).symm
    have hhalf2 : PowerSeries.C (1 / 2 : ℚ) * 2 = 1 := by
      rw [htwo, ← map_mul]
      norm_num
    rw [hneg]
    calc (1 : PowerSeries ℚ) - -(PowerSeries.C (1 / 2 : ℚ)) * (PowerSeries.exp ℚ - 1)
        = (PowerSeries.C (1 / 2 : ℚ) * 2) +
            PowerSeries.C (1 / 2 : ℚ) * (PowerSeries.exp ℚ - 1) := by rw [hhalf2]; ring
      _ = PowerSeries.C (1 / 2 : ℚ) * (PowerSeries.exp ℚ + 1) := by ring
  have hgen_prod : (PowerSeries.exp ℚ + 1) *
      (PowerSeries.X * PowerSeries.mk fun k ↦
        algebraMap ℚ ℚ (1 / (k.factorial : ℚ)) * fubiniPoly (-1 / 2 : ℚ) k) =
      (PowerSeries.exp ℚ + 1) * PowerSeries.genocchi ℚ := by
    rw [PowerSeries.exp_add_one_mul_genocchi ℚ]
    have hmul : (PowerSeries.exp ℚ + 1) *
        (PowerSeries.mk fun k ↦
          algebraMap ℚ ℚ (1 / (k.factorial : ℚ)) * fubiniPoly (-1 / 2 : ℚ) k) = 2 := by
      have h2 := congrArg (PowerSeries.C (2 : ℚ) * ·) h1
      rw [hhalf, ← mul_assoc, ← mul_assoc, ← map_mul, show (2 : ℚ) * (1 / 2) = 1 by norm_num,
        map_one, one_mul, mul_one] at h2
      exact h2
    calc
      (PowerSeries.exp ℚ + 1) *
          (PowerSeries.X * PowerSeries.mk fun k ↦
            algebraMap ℚ ℚ (1 / (k.factorial : ℚ)) * fubiniPoly (-1 / 2 : ℚ) k)
        = PowerSeries.X * ((PowerSeries.exp ℚ + 1) *
            (PowerSeries.mk fun k ↦
              algebraMap ℚ ℚ (1 / (k.factorial : ℚ)) * fubiniPoly (-1 / 2 : ℚ) k)) := by ring
      _ = PowerSeries.X * 2 := by rw [hmul]
      _ = 2 • PowerSeries.X := by rw [two_smul]; ring
  have hexp_ne : (PowerSeries.exp ℚ + 1 : PowerSeries ℚ) ≠ 0 := fun hz ↦ by
    have h0 := congrArg (PowerSeries.coeff 0) hz
    simp at h0
  have hseries := mul_left_cancel₀ hexp_ne hgen_prod
  have hcoeff := congrArg (PowerSeries.coeff (n + 1)) hseries
  rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mk, PowerSeries.coeff_genocchi] at hcoeff
  simp only [Algebra.algebraMap_self, RingHom.id_apply] at hcoeff
  have hfub_q : fubiniPoly (-1 / 2 : ℚ) n = genocchiNumber (n + 1) / ((n : ℚ) + 1) := by
    have hn_fac : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    have hn1_fac : ((n + 1).factorial : ℚ) = ((n : ℚ) + 1) * (n.factorial : ℚ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    have hmul := congrArg (· * (n.factorial : ℚ)) hcoeff
    rw [one_div, inv_mul_eq_div, div_mul_cancel₀ _ hn_fac, hn1_fac, div_mul_eq_mul_div,
      mul_div_mul_right _ _ hn_fac] at hmul
    exact hmul
  have hfub_r : (Polynomial.fubini ℝ n).eval (-1 / 2 : ℝ) =
      ((genocchiNumber (n + 1) / ((n : ℚ) + 1) : ℚ) : ℝ) := by
    rw [Polynomial.eval_fubini]
    have hmap := RingHom.map_fubiniPoly (algebraMap ℚ ℝ) (-1 / 2 : ℚ) n
    rw [map_div₀, map_neg, map_one, map_ofNat] at hmap
    rw [← hmap, hfub_q]
    rfl
  have heul_r : (eulerianPolyReal n).eval (-1) =
      (-2 : ℝ) ^ n * ((genocchiNumber (n + 1) / ((n : ℚ) + 1) : ℚ) : ℝ) := by
    have hev := fubini_eq_eval_eulerianPolyReal n (show (-1 / 2 : ℝ) ≠ 0 by norm_num)
    rw [show (1 : ℝ) + 1 / (-1 / 2 : ℝ) = -1 by norm_num, hfub_r] at hev
    have hmul := congrArg ((-2 : ℝ) ^ n * ·) hev
    rw [← mul_assoc, ← mul_pow, show (-2 : ℝ) * (-1 / 2) = 1 by norm_num, one_pow, one_mul] at hmul
    exact hmul.symm
  rw [heul_r, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_neg, Complex.ofReal_ofNat,
    Complex.ofReal_ratCast, genocchiNumber_eq_mul_bernoulli (n + 1),
    riemannZeta_neg_nat_eq_bernoulli n]
  push_cast
  have h24 : ((2 : ℂ) ^ (n + 1) - (4 : ℂ) ^ (n + 1)) =
      (2 : ℂ) ^ (n + 1) * (1 - (2 : ℂ) ^ (n + 1)) := by
    rw [show (4 : ℂ) = 2 * 2 by norm_num, mul_pow]
    ring
  rw [h24]
  calc
    (-2 : ℂ) ^ n * (2 * (1 - (2 : ℂ) ^ (n + 1)) * (bernoulli (n + 1) : ℂ) / ((n : ℂ) + 1))
      = (-1 : ℂ) ^ n * ((2 : ℂ) ^ n * 2) * (1 - (2 : ℂ) ^ (n + 1)) *
          ((bernoulli (n + 1) : ℂ) / ((n : ℂ) + 1)) := by
            rw [show (-2 : ℂ) = (-1) * 2 by ring, mul_pow]; ring
    _ = ((2 : ℂ) ^ (n + 1) * (1 - (2 : ℂ) ^ (n + 1))) *
          ((-1 : ℂ) ^ n * (bernoulli (n + 1) : ℂ) / ((n : ℂ) + 1)) := by
            rw [← pow_succ]; ring

/-- Differential recurrence for Fubini polynomials (`\eqref{reul}`):
`e_{n+1}(X) = X (e_n(X) + (1 + X) e_n'(X))`. -/
theorem fubini_succ (n : ℕ) :
    Polynomial.fubini ℝ (n + 1) =
      X * (Polynomial.fubini ℝ n + (1 + X) * (Polynomial.fubini ℝ n).derivative) := by
  ext k
  cases k with
  | zero =>
    simp [Nat.stirlingSecond_succ_zero]
  | succ j =>
    rw [Polynomial.coeff_fubini, coeff_X_mul, coeff_add, add_mul, one_mul, coeff_add,
      Polynomial.coeff_fubini, coeff_derivative, Polynomial.coeff_fubini,
      Nat.stirlingSecond_succ_succ, Nat.factorial_succ]
    rcases j with _ | m
    · simp; ring
    · rw [coeff_X_mul, coeff_derivative, Polynomial.coeff_fubini, Nat.factorial_succ]
      push_cast
      ring

/-- Main GKP representation of Fubini polynomials (`\eqref{reulx}`):
`e_{n+1}(X) = (-2)^{-n} X s_n^{0, -2}(1 + 2 X)`. -/
theorem fubini_succ_eq_gkpSeq (n : ℕ) :
    Polynomial.fubini ℝ (n + 1) =
      C ((-2 : ℝ)⁻¹ ^ n) * X * (gkpSeq (fun _ ↦ 0) (fun _ ↦ -2) n).comp (1 + C 2 * X) := by
  let Y : ℝ[X] := 1 + C 2 * X
  have hY_der : Y.derivative = C 2 := by
    simp [Y]
  induction n with
  | zero =>
    have hf0 : Polynomial.fubini ℝ 0 = 1 := by
      ext k; rcases k with _ | k <;> simp [Polynomial.coeff_fubini, coeff_one]
    rw [fubini_succ 0, hf0]
    simp [gkpSeq_zero]
  | succ n ih =>
    rw [fubini_succ (n + 1), ih, gkpSeq_succ]
    set c : ℝ[X] := C ((-2 : ℝ)⁻¹ ^ n)
    have hder : (c * X * (gkpSeq (fun _ ↦ 0) (fun _ ↦ -2) n).comp Y).derivative =
        c * (gkpSeq (fun _ ↦ 0) (fun _ ↦ -2) n).comp Y +
          c * X * ((gkpSeq (fun _ ↦ 0) (fun _ ↦ -2) n).derivative.comp Y) * C 2 := by
      rw [derivative_mul, derivative_mul, derivative_C, zero_mul, zero_add, derivative_X, mul_one,
        derivative_comp, hY_der]
      ring
    rw [hder]
    simp only [add_comp, sub_comp, mul_comp, pow_comp, X_comp, one_comp, neg_comp, ofNat_comp,
      map_zero, map_neg, map_ofNat, zero_add]
    have hc_step : C ((-2 : ℝ)⁻¹ ^ (n + 1)) = c * C (-2 : ℝ)⁻¹ := by
      simp only [c, pow_succ, map_mul]
    have hinv : C (-2 : ℝ)⁻¹ * (2 : ℝ[X]) = -1 := by
      rw [← C_ofNat, ← map_mul, show (-2 : ℝ)⁻¹ * 2 = -1 by norm_num, map_neg, map_one]
    have h_lin : C (-2 : ℝ)⁻¹ * (-(2 * Y)) = 1 + 2 * X := by
      dsimp only [Y]
      simp only [C_ofNat]
      calc C (-2 : ℝ)⁻¹ * (-(2 * (1 + 2 * X)))
          = -(C (-2 : ℝ)⁻¹ * 2) * (1 + 2 * X) := by ring
        _ = 1 + 2 * X := by rw [hinv]; ring
    have h_quad : C (-2 : ℝ)⁻¹ * (1 - Y ^ 2) = 2 * X * (1 + X) := by
      dsimp only [Y]
      simp only [C_ofNat]
      have h1Y : (1 - (1 + 2 * X) ^ 2 : ℝ[X]) = -2 * (2 * X * (1 + X)) := by ring
      calc C (-2 : ℝ)⁻¹ * (1 - (1 + 2 * X) ^ 2)
          = -(C (-2 : ℝ)⁻¹ * 2) * (2 * X * (1 + X)) := by rw [h1Y]; ring
        _ = 2 * X * (1 + X) := by rw [hinv]; ring
    rw [hc_step]
    calc X * (c * X * (gkpSeq (fun _ ↦ 0) (fun _ ↦ -2) n).comp Y +
            (1 + X) * (c * (gkpSeq (fun _ ↦ 0) (fun _ ↦ -2) n).comp Y +
              c * X * ((gkpSeq (fun _ ↦ 0) (fun _ ↦ -2) n).derivative.comp Y) * 2))
        = c * X * ((2 * X * (1 + X)) *
              ((gkpSeq (fun _ ↦ 0) (fun _ ↦ -2) n).derivative.comp Y) +
            (1 + 2 * X) * ((gkpSeq (fun _ ↦ 0) (fun _ ↦ -2) n).comp Y)) := by ring
      _ = c * X * ((C (-2 : ℝ)⁻¹ * (1 - Y ^ 2)) *
              ((gkpSeq (fun _ ↦ 0) (fun _ ↦ -2) n).derivative.comp Y) +
            (C (-2 : ℝ)⁻¹ * (-(2 * Y))) *
              ((gkpSeq (fun _ ↦ 0) (fun _ ↦ -2) n).comp Y)) := by rw [h_quad, h_lin]
      _ = _ := by dsimp only [Y]; simp only [C_ofNat]; ring

end EulerianAndFubini

section JacobiPolynomials

private lemma continuous_ring_choose (r : ℕ) :
    Continuous (fun t : ℝ ↦ Ring.choose t r) := by
  induction r with
  | zero =>
    simpa using continuous_const
  | succ r ih =>
    have hrec : (fun t : ℝ ↦ Ring.choose t (r + 1)) =
        fun t : ℝ ↦ (t - (r : ℝ)) * Ring.choose t r / ((r : ℝ) + 1) := by
      ext t
      have h := Ring.choose_smul_choose t (show r ≤ r + 1 by omega)
      rw [Nat.choose_succ_self_right, nsmul_eq_mul, Nat.add_sub_cancel_left,
        Ring.choose_one_right] at h
      have hr1 : ((r : ℝ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero r
      push_cast at h
      field_simp [hr1]
      linear_combination h
    rw [hrec]
    exact ((continuous_id.sub continuous_const).mul ih).div_const _

private lemma continuous_coeff_jacobiPoly (b : ℝ) (k j : ℕ) :
    Continuous (fun a : ℝ ↦ (jacobiPoly ℝ a b k).coeff j) := by
  have heq : (fun a : ℝ ↦ (jacobiPoly ℝ a b k).coeff j) =
      fun a : ℝ ↦ ∑ r ∈ range (k + 1),
        Ring.choose (a + (k : ℝ)) r *
          (Ring.choose (b + (k : ℝ)) (k - r) *
            (((C (2 : ℝ)⁻¹ * (X - 1)) ^ (k - r) * (C (2 : ℝ)⁻¹ * (X + 1)) ^ r).coeff j)) := by
    ext a
    rw [jacobiPoly_def, finsetSum_coeff]
    refine sum_congr rfl fun r _ ↦ ?_
    rw [mul_assoc, coeff_C_mul]
    ring
  rw [heq]
  suffices h : ∀ m : ℕ, Continuous (fun a : ℝ ↦ ∑ r ∈ range m,
      Ring.choose (a + (k : ℝ)) r *
        (Ring.choose (b + (k : ℝ)) (k - r) *
          (((C (2 : ℝ)⁻¹ * (X - 1)) ^ (k - r) * (C (2 : ℝ)⁻¹ * (X + 1)) ^ r).coeff j))) from
    h (k + 1)
  intro m
  induction m with
  | zero =>
    simpa using continuous_const
  | succ m ih =>
    simp_rw [Finset.sum_range_succ]
    exact ih.add (((continuous_ring_choose m).comp (continuous_id.add continuous_const)).mul
      continuous_const)

private def jacobiBackwardOp (a b : ℝ) (k : ℕ) : ℝ[X] :=
  (1 - X ^ 2) * (jacobiPoly ℝ (a + 1) (b + 1) k).derivative +
    (C (b - a) - C (a + b + 2) * X) * jacobiPoly ℝ (a + 1) (b + 1) k

private lemma continuous_coeff_jacobiBackwardOp (b : ℝ) (k j : ℕ) :
    Continuous (fun a : ℝ ↦ (jacobiBackwardOp a b k).coeff j) := by
  have hc : ∀ s : ℕ, Continuous (fun a : ℝ ↦ (jacobiPoly ℝ (a + 1) (b + 1) k).coeff s) :=
    fun s ↦ (continuous_coeff_jacobiPoly (b + 1) k s).comp (continuous_id.add continuous_const)
  have heq : (fun a : ℝ ↦ (jacobiBackwardOp a b k).coeff j) =
      fun a : ℝ ↦
        (((j : ℝ) + 1) * (jacobiPoly ℝ (a + 1) (b + 1) k).coeff (j + 1) -
          (if 2 ≤ j then (((j - 2 : ℕ) : ℝ) + 1) *
            (jacobiPoly ℝ (a + 1) (b + 1) k).coeff (j - 2 + 1) else 0)) +
        ((b - a) * (jacobiPoly ℝ (a + 1) (b + 1) k).coeff j -
          (a + b + 2) * (if j = 0 then 0 else
            (jacobiPoly ℝ (a + 1) (b + 1) k).coeff (j - 1))) := by
    ext a
    dsimp only [jacobiBackwardOp]
    rw [sub_mul, one_mul, sub_mul, mul_assoc (C (a + b + 2)) X, coeff_add, coeff_sub, coeff_sub,
      coeff_derivative, coeff_X_pow_mul', coeff_derivative, coeff_C_mul, coeff_C_mul]
    rcases j with _ | _ | r
    · simp
    · simp [coeff_X_mul]; ring
    · simp [coeff_X_mul]; ring
  rw [heq]
  refine Continuous.add (Continuous.sub (continuous_const.mul (hc (j + 1))) ?_)
    (Continuous.sub ((continuous_const.sub continuous_id).mul (hc j))
      (((continuous_id.add continuous_const).add continuous_const).mul ?_))
  · by_cases hj : 2 ≤ j
    · simp only [hj, ↓reduceIte]
      exact continuous_const.mul (hc (j - 2 + 1))
    · simp only [hj, ↓reduceIte]
      exact continuous_const
  · cases j with
    | zero => exact continuous_const
    | succ m => exact hc m

private lemma jacobiPoly_backward_shift_of_ne (a b : ℝ) (k : ℕ)
    (hreg : (k : ℝ) + a + b + 2 ≠ 0) :
    jacobiBackwardOp a b k = C (-2 * ((k : ℝ) + 1)) * jacobiPoly ℝ a b (k + 1) := by
  have hode := jacobiPoly_ode ℝ a b (k + 1)
  have hder := derivative_jacobiPoly_succ ℝ a b k
  have hder2 : (jacobiPoly ℝ a b (k + 1)).derivative.derivative =
      C (((k : ℝ) + a + b + 2) / 2) * (jacobiPoly ℝ (a + 1) (b + 1) k).derivative := by
    rw [hder, derivative_C_mul]
  rw [hder2, hder] at hode
  have hfact : C (((k : ℝ) + a + b + 2) / 2) *
      (jacobiBackwardOp a b k + C (2 * ((k : ℝ) + 1)) * jacobiPoly ℝ a b (k + 1)) = 0 := by
    dsimp only [jacobiBackwardOp]
    have hc : C (((k + 1 : ℕ) : ℝ) * (((k + 1 : ℕ) : ℝ) + a + b + 1)) =
        C (((k : ℝ) + a + b + 2) / 2) * C (2 * ((k : ℝ) + 1)) := by
      rw [← map_mul]
      congr 1
      push_cast
      ring
    calc C (((k : ℝ) + a + b + 2) / 2) *
            ((1 - X ^ 2) * (jacobiPoly ℝ (a + 1) (b + 1) k).derivative +
              (C (b - a) - C (a + b + 2) * X) * jacobiPoly ℝ (a + 1) (b + 1) k +
              C (2 * ((k : ℝ) + 1)) * jacobiPoly ℝ a b (k + 1))
        = (1 - X ^ 2) * (C (((k : ℝ) + a + b + 2) / 2) *
              (jacobiPoly ℝ (a + 1) (b + 1) k).derivative) +
            (C (b - a) - C (a + b + 2) * X) *
              (C (((k : ℝ) + a + b + 2) / 2) * jacobiPoly ℝ (a + 1) (b + 1) k) +
            (C (((k : ℝ) + a + b + 2) / 2) * C (2 * ((k : ℝ) + 1))) *
              jacobiPoly ℝ a b (k + 1) := by ring
      _ = 0 := by rw [← hc]; exact hode
  have hc_ne : C (((k : ℝ) + a + b + 2) / 2) ≠ (0 : ℝ[X]) :=
    C_ne_zero.mpr (div_ne_zero hreg two_ne_zero)
  have hsum0 := (mul_eq_zero.mp hfact).resolve_left hc_ne
  rw [show -2 * ((k : ℝ) + 1) = -(2 * ((k : ℝ) + 1)) by ring, map_neg]
  linear_combination hsum0

/-- Backward shift operator identity for classical Jacobi polynomials:
`(1 - X^2) (P_k^{(a+1, b+1)})'(X) + ((b - a) - (a + b + 2) X) P_k^{(a+1, b+1)}(X)
  = -2 (k + 1) P_{k+1}^{(a, b)}(X)`. -/
theorem jacobiPoly_backward_shift (a b : ℝ) (k : ℕ) :
    (1 - X ^ 2) * (jacobiPoly ℝ (a + 1) (b + 1) k).derivative +
      (C (b - a) - C (a + b + 2) * X) * jacobiPoly ℝ (a + 1) (b + 1) k =
      C (-2 * ((k : ℝ) + 1)) * jacobiPoly ℝ a b (k + 1) := by
  change jacobiBackwardOp a b k = C (-2 * ((k : ℝ) + 1)) * jacobiPoly ℝ a b (k + 1)
  by_cases hreg : (k : ℝ) + a + b + 2 ≠ 0
  · exact jacobiPoly_backward_shift_of_ne a b k hreg
  · push Not at hreg
    ext j
    let u : ℕ → ℝ := fun m ↦ a + 1 / ((m : ℝ) + 1)
    have hu_lim : Filter.Tendsto u Filter.atTop (nhds a) := by
      simpa [u, one_div] using
        (tendsto_const_nhds (x := a)).add tendsto_one_div_add_atTop_nhds_zero_nat
    have heq_m : ∀ m : ℕ,
        (jacobiBackwardOp (u m) b k).coeff j =
          (C (-2 * ((k : ℝ) + 1)) * jacobiPoly ℝ (u m) b (k + 1)).coeff j := by
      intro m
      have hreg_m : (k : ℝ) + u m + b + 2 ≠ 0 := by
        have hm_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
        have h1 : (k : ℝ) + u m + b + 2 = 1 / ((m : ℝ) + 1) := by
          dsimp only [u]
          linear_combination hreg
        rw [h1]
        exact div_ne_zero one_ne_zero hm_pos.ne'
      exact congrArg (fun P ↦ P.coeff j) (jacobiPoly_backward_shift_of_ne (u m) b k hreg_m)
    have hlhs : Filter.Tendsto (fun m ↦ (jacobiBackwardOp (u m) b k).coeff j)
        Filter.atTop (nhds ((jacobiBackwardOp a b k).coeff j)) :=
      ((continuous_coeff_jacobiBackwardOp b k j).tendsto a).comp hu_lim
    have hrhs : Filter.Tendsto
        (fun m ↦ (C (-2 * ((k : ℝ) + 1)) * jacobiPoly ℝ (u m) b (k + 1)).coeff j)
        Filter.atTop
        (nhds ((C (-2 * ((k : ℝ) + 1)) * jacobiPoly ℝ a b (k + 1)).coeff j)) := by
      simp_rw [coeff_C_mul]
      exact tendsto_const_nhds.mul
        (((continuous_coeff_jacobiPoly b (k + 1) j).tendsto a).comp hu_lim)
    exact tendsto_nhds_unique hlhs (by simpa only [heq_m] using hrhs)

/-- Partial GKP-Jacobi identity for `m ≤ n`:
`s_m^{φ, ψ^n}(X) = (-1)^m 2^m m! P_m^{(α + n - m, β + n - m)}(X)` where `φ_i = β - α` and
`ψ^n_i = -(α + β + 2 (n - i + 1))`. -/
theorem gkpSeq_jacobi_le (α β : ℝ) {m n : ℕ} (hmn : m ≤ n) :
    gkpSeq (fun _ ↦ β - α) (fun i ↦ -(α + β + 2 * ((n : ℝ) - (i : ℝ) + 1))) m =
      C ((-1 : ℝ) ^ m * 2 ^ m * (m.factorial : ℝ)) *
        jacobiPoly ℝ (α + (n : ℝ) - (m : ℝ)) (β + (n : ℝ) - (m : ℝ)) m := by
  induction m with
  | zero =>
    simp
  | succ k ih =>
    rw [gkpSeq_succ, ih (Nat.le_of_succ_le hmn), derivative_C_mul]
    set a : ℝ := α + (n : ℝ) - ((k + 1 : ℕ) : ℝ)
    set b : ℝ := β + (n : ℝ) - ((k + 1 : ℕ) : ℝ)
    have ha1 : α + (n : ℝ) - (k : ℝ) = a + 1 := by
      dsimp only [a]; push_cast; ring
    have hb1 : β + (n : ℝ) - (k : ℝ) = b + 1 := by
      dsimp only [b]; push_cast; ring
    have hba : β - α = b - a := by
      dsimp only [a, b]; ring
    have hab2 : -(α + β + 2 * ((n : ℝ) - ((k + 1 : ℕ) : ℝ) + 1)) = -(a + b + 2) := by
      dsimp only [a, b]; push_cast; ring
    rw [ha1, hb1, hba, hab2]
    set c : ℝ[X] := C ((-1 : ℝ) ^ k * 2 ^ k * (k.factorial : ℝ))
    have hlin : C (b - a) + C (-(a + b + 2)) * X = C (b - a) - C (a + b + 2) * X := by
      rw [map_neg]; ring
    calc (1 - X ^ 2) * (c * (jacobiPoly ℝ (a + 1) (b + 1) k).derivative) +
          (C (b - a) + C (-(a + b + 2)) * X) * (c * jacobiPoly ℝ (a + 1) (b + 1) k)
        = c * ((1 - X ^ 2) * (jacobiPoly ℝ (a + 1) (b + 1) k).derivative +
            (C (b - a) - C (a + b + 2) * X) * jacobiPoly ℝ (a + 1) (b + 1) k) := by
            rw [hlin]; ring
      _ = c * (C (-2 * ((k : ℝ) + 1)) * jacobiPoly ℝ a b (k + 1)) := by
            rw [jacobiPoly_backward_shift]
      _ = C ((-1 : ℝ) ^ (k + 1) * 2 ^ (k + 1) * ((k + 1).factorial : ℝ)) *
            jacobiPoly ℝ a b (k + 1) := by
            rw [← mul_assoc, ← map_mul]
            congr 2
            rw [pow_succ, pow_succ, Nat.factorial_succ]
            push_cast
            ring

/-- Representation of classical Jacobi polynomials as GKP sequences:
`s_n^{φ, ψ^n}(X) = (-1)^n 2^n n! P_n^{(α, β)}(X)` where `φ_i = β - α` and
`ψ^n_i = -(α + β + 2 (n - i + 1))`. -/
theorem gkpSeq_jacobi (α β : ℝ) (n : ℕ) :
    gkpSeq (fun _ ↦ β - α) (fun i ↦ -(α + β + 2 * ((n : ℝ) - (i : ℝ) + 1))) n =
      C ((-1 : ℝ) ^ n * 2 ^ n * (n.factorial : ℝ)) * jacobiPoly ℝ α β n := by
  simpa using gkpSeq_jacobi_le α β (le_refl n)

end JacobiPolynomials

end Papers.arxiv_2607_06578
