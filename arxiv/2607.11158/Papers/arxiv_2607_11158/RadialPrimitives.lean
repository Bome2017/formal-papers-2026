module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Patrice Koehl, Stephan Tillmann, "An
   Edge-Based Formulation for the Exact Computation of High-Order Zernike Moments of 2D Shapes
   and Images", arXiv:2607.11158, https://arxiv.org/abs/2607.11158. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.OrthogonalPolynomials.Zernike.Radial
public import PaperLib.Analysis.SpecialFunctions.Bessel
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Fourier.RiemannLebesgueLemma
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Topology.Algebra.Polynomial

/-!
# Radial Primitive Polynomials and Recurrence Identities for 2D Zernike Moments

This module formalizes the radial primitive polynomials $S_n^m(r) = \int_0^r R_n^m(t)\,dt$ and
$Q_n^m(r) = \int_0^r t R_n^m(t)\,dt$ of the Zernike radial polynomials $R_n^m(r)$, their radial
square factorization $Q_n^m(r) = r^{|m|+2} V_n^{|m|}(r^2)$, exact degrees and diagonal
initializations, the derivative and integral recurrence hierarchy, and the Bessel function
identities and finite-cutoff integration-by-parts steps from `arXiv:2607.11158v1`.

All declarations in this module are proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main declarations

* `Papers.arxiv_2607_11158.radialIntegralS`: polynomial primitive $S_n^m(X) \in \mathbb{R}[X]$
  satisfying $(S_n^m)' = R_n^m$ and $S_n^m(0) = 0$, with integral representation
  `eval_radialIntegralS_eq_integral`.
* `Papers.arxiv_2607_11158.radialPrimitiveQ`: weighted radial primitive
  $Q_n^m(X) \in \mathbb{R}[X]$ satisfying $(Q_n^m)' = X R_n^m$ and $Q_n^m(0) = 0$, with integral
  representation `eval_radialPrimitiveQ_eq_integral`.
* `Papers.arxiv_2607_11158.radialPrimitiveSqPart`: radial-square polynomial factor
  $V_n^{|m|}(u) \in \mathbb{R}[X]$ of degree $(n - |m|)/2$ satisfying
  $Q_n^m(X) = X^{|m|+2} V_n^{|m|}(X^2)$ (`radialPrimitiveQ_eq_X_pow_mul_sqPart`).
* `Papers.arxiv_2607_11158.zernikeRadial_derivative_recurrence`: unconditional derivative
  recurrence $(R_n^m)' = (R_{n-2}^m)' + n (R_{n-1}^{m-1} + R_{n-1}^{m+1})$ for $n \ge 2$.
* `Papers.arxiv_2607_11158.radialIntegralS_add_step`,
  `Papers.arxiv_2607_11158.radialIntegralS_recurrence`,
  `Papers.arxiv_2607_11158.radialPrimitiveQ_recurrence`, and
  `Papers.arxiv_2607_11158.prop1_radial_recurrences`: recursive evaluation of $R_n^m$,
  $S_n^m$, and $Q_n^m$ together with exact degrees and $m = n$ initializations.
* `Papers.arxiv_2607_11158.besselJ_add_recurrence`,
  `Papers.arxiv_2607_11158.besselJ_sub_eq_two_deriv`,
  `Papers.arxiv_2607_11158.tendsto_besselJ_int_atTop`,
  `Papers.arxiv_2607_11158.besselJ_cutoff_ibp`, and
  `Papers.arxiv_2607_11158.besselJ_cutoff_kintner_step`: Bessel recurrence, decay, and
  integration-by-parts identities.

## Source correspondence (`Zernike2D.tex`)

* Lines 387–392 (definitions of $S_n^m$ and $Q_n^m$): `radialIntegralS`, `radialPrimitiveQ`,
  `eval_radialIntegralS_eq_integral`, `eval_radialPrimitiveQ_eq_integral`.
* Lines 395–410 (Proposition 1, `eqn:rec1`–`eqn:rec3`, $m = n$ initializations, and exact degrees
  $n$, $n + 1$, $n + 2$): `radialIntegralS_self`, `radialPrimitiveQ_self`,
  `natDegree_radialIntegralS`, `natDegree_radialPrimitiveQ`, `radialIntegralS_recurrence`,
  `radialPrimitiveQ_recurrence`, `prop1_radial_recurrences`.
* Lines 475–479 (`eq:qv`, $Q_n^m(r) = r^{|m|+2} V_n^{|m|}(r^2)$ and degree $(n - |m|)/2$):
  `radialPrimitiveSqPart`, `radialPrimitiveQ_eq_X_pow_mul_sqPart`,
  `eval_radialPrimitiveQ_eq_pow_mul_sqPart`, `natDegree_radialPrimitiveSqPart_le`,
  `natDegree_radialPrimitiveSqPart`.
* Appendix lines 958–1035 (`eqn:b1`, `eqn:b2`, boundary decay, integration by parts,
  `eqn:a2eq6`, `eqn:a2eq7`): `besselJ_add_recurrence`, `besselJ_sub_eq_two_deriv`,
  `besselJ_pos_zero`, `tendsto_besselJ_int_atTop`, `besselJ_cutoff_ibp`,
  `besselJ_cutoff_kintner_step`, `besselJ_cutoff_deriv_step`,
  `zernikeRadial_derivative_recurrence`, `radialIntegralS_add_step`,
  `appendix_radialIntegralS_unshifted_of_pos_m`, `zernikeRadial_succ_eq_add_radialIntegralS`.
  Under the Appendix standing assumption $1 \le m$ (`Zernike2D.tex:963`), the unshifted
  display at line 1017 holds verbatim (`appendix_radialIntegralS_unshifted_of_pos_m`), while
  `radialIntegralS_add_step` also records the general identity retaining the origin constant
  difference $R_{n+1}^m(0) - R_{n-1}^m(0)$ when $m = 0$.
-/

public section

namespace Papers.arxiv_2607_11158

open Finset Polynomial MeasureTheory Filter
open scoped Topology

/-! ### Helper Lemmas on Real Polynomial Primitives and Origin Values -/

private lemma eq_of_derivative_eq_of_eval_zero {P Q : ℝ[X]}
    (hd : P.derivative = Q.derivative) (h0 : P.eval 0 = Q.eval 0) : P = Q := by
  have hsub : (P - Q).derivative = 0 := by rw [derivative_sub, hd, sub_self]
  have hC := Polynomial.eq_C_of_derivative_eq_zero hsub
  have hc0 : (P - Q).coeff 0 = 0 := by rw [coeff_zero_eq_eval_zero, eval_sub, h0, sub_self]
  rw [hc0, C_0] at hC
  exact sub_eq_zero.mp hC

private lemma derivative_C_div_mul_X_pow (c : ℝ) (d : ℕ) :
    (C (c / ((d : ℝ) + 1)) * X ^ (d + 1)).derivative = C c * X ^ d := by
  have hd : (d : ℝ) + 1 ≠ 0 := by positivity
  rw [derivative_C_mul, derivative_X_pow, Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel,
    ← mul_assoc, ← C_mul, div_mul_cancel₀ _ hd]

/-- Outside azimuthal order zero, the Zernike radial polynomial vanishes at the origin. -/
theorem eval_zero_zernikeRadial_of_ne_zero (K : Type*) [CommRing K] (n : ℕ) {m : ℤ}
    (hm : m ≠ 0) : (Zernike.radialPoly K n m).eval 0 = 0 := by
  rw [Zernike.radialPoly_eq_X_pow_mul_sqPart, eval_mul, eval_pow, eval_X,
    zero_pow (Int.natAbs_ne_zero.mpr hm), zero_mul]

/-- At azimuthal order zero, the Zernike radial polynomial at the origin equals $(-1)^{n/2}$ for
even $n$ and $0$ for odd $n$. -/
theorem eval_zero_zernikeRadial_zero (K : Type*) [CommRing K] (n : ℕ) :
    (Zernike.radialPoly K n 0).eval 0 = if Even n then (-1 : K) ^ (n / 2) else 0 := by
  rw [← coeff_zero_eq_eval_zero, Zernike.coeff_radialPoly]
  by_cases he : Even n
  · have hc : Zernike.radialCoeff n 0 (n / 2) = 1 := by
      rw [Zernike.radialCoeff_of_valid (Nat.zero_le n) (by simpa using he) (by simp)]
      obtain ⟨p, rfl⟩ := he
      rw [Nat.sub_zero, show (p + p) / 2 = p by omega, show p + p - p = p by omega,
        show p + p - 2 * p = 0 by omega, Nat.sub_self, Nat.choose_self, Nat.choose_zero_right,
        mul_one]
    simp [he, hc]
  · simp [he]

/-! ### Radial Primitive Polynomials `S_n^m`, `Q_n^m`, and `V_n^m` -/

/-- The radial primitive polynomial $S_n^m(X) \in \mathbb{R}[X]$ obtained by termwise integration
of $R_n^{|m|}(t)$ from $0$ to $X$ (vanishing when $|m| > n$ or $n - |m|$ is odd). -/
noncomputable def radialIntegralS (n : ℕ) (m : ℤ) : ℝ[X] :=
  if m.natAbs ≤ n ∧ Even (n - m.natAbs) then
    ∑ k ∈ range ((n - m.natAbs) / 2 + 1),
      C ((-1 : ℝ) ^ k * (Zernike.radialCoeff n m.natAbs k : ℝ) /
        ((n : ℝ) - 2 * (k : ℝ) + 1)) * X ^ (n - 2 * k + 1)
  else 0

/-- Definitional expansion of `radialIntegralS`. -/
theorem radialIntegralS_def (n : ℕ) (m : ℤ) :
    radialIntegralS n m =
      if m.natAbs ≤ n ∧ Even (n - m.natAbs) then
        ∑ k ∈ range ((n - m.natAbs) / 2 + 1),
          C ((-1 : ℝ) ^ k * (Zernike.radialCoeff n m.natAbs k : ℝ) /
            ((n : ℝ) - 2 * (k : ℝ) + 1)) * X ^ (n - 2 * k + 1)
      else 0 := by
  rfl

/-- Negating the azimuthal index preserves `radialIntegralS`. -/
@[simp, grind =]
theorem radialIntegralS_neg (n : ℕ) (m : ℤ) :
    radialIntegralS n (-m) = radialIntegralS n m := by
  simp [radialIntegralS_def]

/-- Vanishing of `radialIntegralS` outside the valid Zernike index regime. -/
theorem radialIntegralS_of_not_valid {n : ℕ} {m : ℤ}
    (h : ¬ (m.natAbs ≤ n ∧ Even (n - m.natAbs))) :
    radialIntegralS n m = 0 := by
  simp [radialIntegralS_def, h]

/-- Constant coefficient of `radialIntegralS` at the origin vanishes. -/
@[simp, grind =]
theorem coeff_zero_radialIntegralS (n : ℕ) (m : ℤ) :
    (radialIntegralS n m).coeff 0 = 0 := by
  rw [radialIntegralS_def]
  split_ifs
  · simp
  · simp

/-- Evaluation of `radialIntegralS` at `0` vanishes. -/
@[simp, grind =]
theorem eval_zero_radialIntegralS (n : ℕ) (m : ℤ) :
    (radialIntegralS n m).eval 0 = 0 := by
  rw [← coeff_zero_eq_eval_zero, coeff_zero_radialIntegralS]

/-- Formal derivative of `radialIntegralS` equals `Zernike.radialPoly ℝ n m`. -/
@[simp, grind =]
theorem derivative_radialIntegralS (n : ℕ) (m : ℤ) :
    (radialIntegralS n m).derivative = Zernike.radialPoly ℝ n m := by
  rw [radialIntegralS_def, Zernike.radialPoly_def]
  split_ifs with h
  · rw [derivative_sum]
    refine sum_congr rfl fun k hk ↦ ?_
    have hk' : k ≤ (n - m.natAbs) / 2 := Nat.lt_succ_iff.mp (mem_range.mp hk)
    have hkn : 2 * k ≤ n := by omega
    have hcast : (n : ℝ) - 2 * (k : ℝ) = ((n - 2 * k : ℕ) : ℝ) := by
      rw [Nat.cast_sub hkn, Nat.cast_mul, Nat.cast_ofNat]
    rw [hcast, derivative_C_div_mul_X_pow]
  · simp

/-- Integral representation $S_n^m(r) = \int_0^r R_n^m(t)\,dt$ for all $n \in \mathbb{N}$,
$m \in \mathbb{Z}$, and $r \in \mathbb{R}$. -/
theorem eval_radialIntegralS_eq_integral (n : ℕ) (m : ℤ) (r : ℝ) :
    (radialIntegralS n m).eval r =
      ∫ t in (0 : ℝ)..r, (Zernike.radialPoly ℝ n m).eval t := by
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) r,
      HasDerivAt (fun x : ℝ ↦ (radialIntegralS n m).eval x)
        ((Zernike.radialPoly ℝ n m).eval t) t := by
    intro t _
    simpa [derivative_radialIntegralS] using (radialIntegralS n m).hasDerivAt t
  have hint : IntervalIntegrable (fun t : ℝ ↦ (Zernike.radialPoly ℝ n m).eval t) volume 0 r :=
    (Zernike.radialPoly ℝ n m).continuous.intervalIntegrable 0 r
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint, eval_zero_radialIntegralS,
    sub_zero]

/-- The weighted radial primitive polynomial $Q_n^m(X) \in \mathbb{R}[X]$ obtained by termwise
integration of $t R_n^{|m|}(t)$ from $0$ to $X$ (vanishing when $|m| > n$ or $n - |m|$ is odd). -/
noncomputable def radialPrimitiveQ (n : ℕ) (m : ℤ) : ℝ[X] :=
  if m.natAbs ≤ n ∧ Even (n - m.natAbs) then
    ∑ k ∈ range ((n - m.natAbs) / 2 + 1),
      C ((-1 : ℝ) ^ k * (Zernike.radialCoeff n m.natAbs k : ℝ) /
        ((n : ℝ) - 2 * (k : ℝ) + 2)) * X ^ (n - 2 * k + 2)
  else 0

/-- Definitional expansion of `radialPrimitiveQ`. -/
theorem radialPrimitiveQ_def (n : ℕ) (m : ℤ) :
    radialPrimitiveQ n m =
      if m.natAbs ≤ n ∧ Even (n - m.natAbs) then
        ∑ k ∈ range ((n - m.natAbs) / 2 + 1),
          C ((-1 : ℝ) ^ k * (Zernike.radialCoeff n m.natAbs k : ℝ) /
            ((n : ℝ) - 2 * (k : ℝ) + 2)) * X ^ (n - 2 * k + 2)
      else 0 := by
  rfl

/-- Negating the azimuthal index preserves `radialPrimitiveQ`. -/
@[simp, grind =]
theorem radialPrimitiveQ_neg (n : ℕ) (m : ℤ) :
    radialPrimitiveQ n (-m) = radialPrimitiveQ n m := by
  simp [radialPrimitiveQ_def]

/-- Vanishing of `radialPrimitiveQ` outside the valid Zernike index regime. -/
theorem radialPrimitiveQ_of_not_valid {n : ℕ} {m : ℤ}
    (h : ¬ (m.natAbs ≤ n ∧ Even (n - m.natAbs))) :
    radialPrimitiveQ n m = 0 := by
  simp [radialPrimitiveQ_def, h]

/-- Constant coefficient of `radialPrimitiveQ` at the origin vanishes. -/
@[simp, grind =]
theorem coeff_zero_radialPrimitiveQ (n : ℕ) (m : ℤ) :
    (radialPrimitiveQ n m).coeff 0 = 0 := by
  rw [radialPrimitiveQ_def]
  split_ifs
  · simp
  · simp

/-- Evaluation of `radialPrimitiveQ` at `0` vanishes. -/
@[simp, grind =]
theorem eval_zero_radialPrimitiveQ (n : ℕ) (m : ℤ) :
    (radialPrimitiveQ n m).eval 0 = 0 := by
  rw [← coeff_zero_eq_eval_zero, coeff_zero_radialPrimitiveQ]

/-- Formal derivative of `radialPrimitiveQ` equals $X R_n^m(X)$. -/
@[simp, grind =]
theorem derivative_radialPrimitiveQ (n : ℕ) (m : ℤ) :
    (radialPrimitiveQ n m).derivative = X * Zernike.radialPoly ℝ n m := by
  rw [radialPrimitiveQ_def, Zernike.radialPoly_def]
  split_ifs with h
  · rw [derivative_sum, mul_sum]
    refine sum_congr rfl fun k hk ↦ ?_
    have hk' : k ≤ (n - m.natAbs) / 2 := Nat.lt_succ_iff.mp (mem_range.mp hk)
    have hkn : 2 * k ≤ n := by omega
    have hcast : (n : ℝ) - 2 * (k : ℝ) + 2 = ((n - 2 * k + 1 : ℕ) : ℝ) + 1 := by
      rw [Nat.cast_add, Nat.cast_sub hkn, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
      ring
    rw [hcast, show n - 2 * k + 2 = (n - 2 * k + 1) + 1 by omega,
      derivative_C_div_mul_X_pow]
    ring
  · simp

/-- Integral representation $Q_n^m(r) = \int_0^r t R_n^m(t)\,dt$ for all $n \in \mathbb{N}$,
$m \in \mathbb{Z}$, and $r \in \mathbb{R}$. -/
theorem eval_radialPrimitiveQ_eq_integral (n : ℕ) (m : ℤ) (r : ℝ) :
    (radialPrimitiveQ n m).eval r =
      ∫ t in (0 : ℝ)..r, t * (Zernike.radialPoly ℝ n m).eval t := by
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) r,
      HasDerivAt (fun x : ℝ ↦ (radialPrimitiveQ n m).eval x)
        (t * (Zernike.radialPoly ℝ n m).eval t) t := by
    intro t _
    simpa [derivative_radialPrimitiveQ, eval_mul, eval_X] using (radialPrimitiveQ n m).hasDerivAt t
  have hint : IntervalIntegrable (fun t : ℝ ↦ t * (Zernike.radialPoly ℝ n m).eval t) volume 0 r :=
    (continuous_id.mul (Zernike.radialPoly ℝ n m).continuous).intervalIntegrable 0 r
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint, eval_zero_radialPrimitiveQ,
    sub_zero]

/-- The radial-square factor polynomial $V_n^{|m|}(u) \in \mathbb{R}[X]$ satisfying
$Q_n^m(X) = X^{|m|+2} V_n^{|m|}(X^2)$ (vanishing when $|m| > n$ or $n - |m|$ is odd). -/
noncomputable def radialPrimitiveSqPart (n : ℕ) (m : ℤ) : ℝ[X] :=
  if m.natAbs ≤ n ∧ Even (n - m.natAbs) then
    ∑ k ∈ range ((n - m.natAbs) / 2 + 1),
      C ((-1 : ℝ) ^ k * (Zernike.radialCoeff n m.natAbs k : ℝ) /
        ((n : ℝ) - 2 * (k : ℝ) + 2)) * X ^ ((n - m.natAbs) / 2 - k)
  else 0

/-- Definitional expansion of `radialPrimitiveSqPart`. -/
theorem radialPrimitiveSqPart_def (n : ℕ) (m : ℤ) :
    radialPrimitiveSqPart n m =
      if m.natAbs ≤ n ∧ Even (n - m.natAbs) then
        ∑ k ∈ range ((n - m.natAbs) / 2 + 1),
          C ((-1 : ℝ) ^ k * (Zernike.radialCoeff n m.natAbs k : ℝ) /
            ((n : ℝ) - 2 * (k : ℝ) + 2)) * X ^ ((n - m.natAbs) / 2 - k)
      else 0 := by
  rfl

/-- Negating the azimuthal index preserves `radialPrimitiveSqPart`. -/
@[simp, grind =]
theorem radialPrimitiveSqPart_neg (n : ℕ) (m : ℤ) :
    radialPrimitiveSqPart n (-m) = radialPrimitiveSqPart n m := by
  simp [radialPrimitiveSqPart_def]

/-- Vanishing of `radialPrimitiveSqPart` outside the valid Zernike index regime. -/
theorem radialPrimitiveSqPart_of_not_valid {n : ℕ} {m : ℤ}
    (h : ¬ (m.natAbs ≤ n ∧ Even (n - m.natAbs))) :
    radialPrimitiveSqPart n m = 0 := by
  simp [radialPrimitiveSqPart_def, h]

/-! ### Factorization, Exact Degrees, and Diagonal Initializations -/

/-- Radial-square factorization $Q_n^m(X) = X^{|m|+2} V_n^{|m|}(X^2)$ in $\mathbb{R}[X]$. -/
theorem radialPrimitiveQ_eq_X_pow_mul_sqPart (n : ℕ) (m : ℤ) :
    radialPrimitiveQ n m =
      X ^ (m.natAbs + 2) * (radialPrimitiveSqPart n m).comp (X ^ 2) := by
  rw [radialPrimitiveQ_def, radialPrimitiveSqPart_def]
  split_ifs with h
  · rw [Polynomial.sum_comp, mul_sum]
    refine sum_congr rfl fun k hk ↦ ?_
    have hk' : k ≤ (n - m.natAbs) / 2 := Nat.lt_succ_iff.mp (mem_range.mp hk)
    rw [mul_comp, C_comp, pow_comp, X_comp, ← pow_mul, ← mul_assoc,
      mul_comm (X ^ (m.natAbs + 2)), mul_assoc, ← pow_add]
    congr 2
    obtain ⟨p, hp⟩ := h.2
    have h2 : (m.natAbs + 2) + 2 * ((n - m.natAbs) / 2 - k) = n - 2 * k + 2 := by omega
    rw [h2]
  · simp

/-- Pointwise radial-square factorization $Q_n^m(r) = r^{|m|+2} V_n^{|m|}(r^2)$. -/
theorem eval_radialPrimitiveQ_eq_pow_mul_sqPart (n : ℕ) (m : ℤ) (r : ℝ) :
    (radialPrimitiveQ n m).eval r =
      r ^ (m.natAbs + 2) * (radialPrimitiveSqPart n m).eval (r ^ 2) := by
  rw [radialPrimitiveQ_eq_X_pow_mul_sqPart, eval_mul, eval_pow, eval_X, eval_comp, eval_pow,
    eval_X]

/-- Unconditional degree bound $\deg V_n^{|m|} \le (n - |m|)/2$. -/
theorem natDegree_radialPrimitiveSqPart_le (n : ℕ) (m : ℤ) :
    (radialPrimitiveSqPart n m).natDegree ≤ (n - m.natAbs) / 2 := by
  rw [radialPrimitiveSqPart_def]
  split_ifs
  · refine natDegree_sum_le_of_forall_le _ _ fun k _ ↦ ?_
    exact (natDegree_C_mul_X_pow_le _ _).trans (Nat.sub_le _ _)
  · simp

/-- Exact degree $\deg V_n^{|m|} = (n - |m|)/2$ in the valid Zernike index regime. -/
theorem natDegree_radialPrimitiveSqPart {n : ℕ} {m : ℤ}
    (hm : m.natAbs ≤ n) (he : Even (n - m.natAbs)) :
    (radialPrimitiveSqPart n m).natDegree = (n - m.natAbs) / 2 := by
  refine le_antisymm (natDegree_radialPrimitiveSqPart_le n m) (le_natDegree_of_ne_zero ?_)
  rw [radialPrimitiveSqPart_def]
  simp only [hm, he, and_self, ↓reduceIte, finsetSum_coeff]
  rw [sum_eq_single 0]
  · simp only [coeff_C_mul_X_pow, Nat.sub_zero, ↓reduceIte, pow_zero, one_mul, Nat.cast_zero,
      mul_zero, sub_zero, Zernike.radialCoeff_zero_idx hm he]
    have hpos : 0 < n.choose ((n - m.natAbs) / 2) :=
      Nat.choose_pos ((Nat.div_le_self _ 2).trans (Nat.sub_le n _))
    exact div_ne_zero (Nat.cast_ne_zero.mpr hpos.ne') (by positivity)
  · intro k hk hne
    have hk' : k ≤ (n - m.natAbs) / 2 := Nat.lt_succ_iff.mp (mem_range.mp hk)
    rw [coeff_C_mul_X_pow, ite_eq_right_iff.mpr]
    intro heq
    omega
  · simp

/-- Diagonal initialization $S_n^n(X) = \frac{1}{n + 1} X^{n + 1}$. -/
@[simp, grind =]
theorem radialIntegralS_self (n : ℕ) :
    radialIntegralS n n = C (((n : ℝ) + 1)⁻¹) * X ^ (n + 1) := by
  refine eq_of_derivative_eq_of_eval_zero ?_ (by simp)
  have hd : (n : ℝ) + 1 ≠ 0 := by positivity
  rw [derivative_radialIntegralS, Zernike.radialPoly_self, derivative_C_mul, derivative_X_pow,
    Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel, ← mul_assoc, ← C_mul, inv_mul_cancel₀ hd,
    C_1, one_mul]

/-- Pointwise diagonal initialization $S_n^n(r) = \frac{r^{n + 1}}{n + 1}$. -/
theorem eval_radialIntegralS_self (n : ℕ) (r : ℝ) :
    (radialIntegralS n n).eval r = r ^ (n + 1) / ((n : ℝ) + 1) := by
  rw [radialIntegralS_self, eval_mul, eval_C, eval_pow, eval_X, inv_mul_eq_div]

/-- Diagonal initialization $Q_n^n(X) = \frac{1}{n + 2} X^{n + 2}$. -/
@[simp, grind =]
theorem radialPrimitiveQ_self (n : ℕ) :
    radialPrimitiveQ n n = C (((n : ℝ) + 2)⁻¹) * X ^ (n + 2) := by
  refine eq_of_derivative_eq_of_eval_zero ?_ (by simp)
  have hd : (n : ℝ) + 2 ≠ 0 := by positivity
  have hcast : ((n + 2 : ℕ) : ℝ) = (n : ℝ) + 2 := by push_cast; ring
  rw [derivative_radialPrimitiveQ, Zernike.radialPoly_self, ← pow_succ', derivative_C_mul,
    derivative_X_pow, hcast, show n + 2 - 1 = n + 1 by omega, ← mul_assoc, ← C_mul,
    inv_mul_cancel₀ hd, C_1, one_mul]

/-- Pointwise diagonal initialization $Q_n^n(r) = \frac{r^{n + 2}}{n + 2}$. -/
theorem eval_radialPrimitiveQ_self (n : ℕ) (r : ℝ) :
    (radialPrimitiveQ n n).eval r = r ^ (n + 2) / ((n : ℝ) + 2) := by
  rw [radialPrimitiveQ_self, eval_mul, eval_C, eval_pow, eval_X, inv_mul_eq_div]

/-- Diagonal initialization $V_n^n(u) = \frac{1}{n + 2}$. -/
@[simp, grind =]
theorem radialPrimitiveSqPart_self (n : ℕ) :
    radialPrimitiveSqPart n n = C (((n : ℝ) + 2)⁻¹) := by
  rw [radialPrimitiveSqPart_def]
  simp [div_eq_inv_mul]

/-- Unconditional degree bound $\deg S_n^m \le n + 1$. -/
theorem natDegree_radialIntegralS_le (n : ℕ) (m : ℤ) :
    (radialIntegralS n m).natDegree ≤ n + 1 := by
  rw [radialIntegralS_def]
  split_ifs
  · refine natDegree_sum_le_of_forall_le _ _ fun k _ ↦ ?_
    exact (natDegree_C_mul_X_pow_le _ _).trans (by omega)
  · simp

/-- Exact degree $\deg S_n^m = n + 1$ in the valid Zernike index regime. -/
theorem natDegree_radialIntegralS {n : ℕ} {m : ℤ}
    (hm : m.natAbs ≤ n) (he : Even (n - m.natAbs)) :
    (radialIntegralS n m).natDegree = n + 1 := by
  refine le_antisymm (natDegree_radialIntegralS_le n m) (le_natDegree_of_ne_zero ?_)
  intro h0
  have hc := congrArg (fun P : ℝ[X] ↦ P.coeff n) (derivative_radialIntegralS n m)
  rw [coeff_derivative, h0, zero_mul, Zernike.coeff_radialPoly_self ℝ hm he] at hc
  have hpos : 0 < n.choose ((n - m.natAbs) / 2) :=
    Nat.choose_pos ((Nat.div_le_self _ 2).trans (Nat.sub_le n _))
  exact (Nat.cast_ne_zero.mpr hpos.ne') hc.symm

/-- Unconditional degree bound $\deg Q_n^m \le n + 2$. -/
theorem natDegree_radialPrimitiveQ_le (n : ℕ) (m : ℤ) :
    (radialPrimitiveQ n m).natDegree ≤ n + 2 := by
  rw [radialPrimitiveQ_def]
  split_ifs
  · refine natDegree_sum_le_of_forall_le _ _ fun k _ ↦ ?_
    exact (natDegree_C_mul_X_pow_le _ _).trans (by omega)
  · simp

/-- Exact degree $\deg Q_n^m = n + 2$ in the valid Zernike index regime. -/
theorem natDegree_radialPrimitiveQ {n : ℕ} {m : ℤ}
    (hm : m.natAbs ≤ n) (he : Even (n - m.natAbs)) :
    (radialPrimitiveQ n m).natDegree = n + 2 := by
  refine le_antisymm (natDegree_radialPrimitiveQ_le n m) (le_natDegree_of_ne_zero ?_)
  intro h0
  have hc := congrArg (fun P : ℝ[X] ↦ P.coeff (n + 1)) (derivative_radialPrimitiveQ n m)
  rw [coeff_derivative, h0, zero_mul, coeff_X_mul, Zernike.coeff_radialPoly_self ℝ hm he] at hc
  have hpos : 0 < n.choose ((n - m.natAbs) / 2) :=
    Nat.choose_pos ((Nat.div_le_self _ 2).trans (Nat.sub_le n _))
  exact (Nat.cast_ne_zero.mpr hpos.ne') hc.symm

/-! ### Derivative and Primitive Recurrences -/

private lemma zernikeRadial_derivative_recurrence_of_nat {n : ℕ}
    (hnat : ∀ q : ℕ, (Zernike.radialPoly ℝ n (q : ℤ)).derivative =
      (Zernike.radialPoly ℝ (n - 2) (q : ℤ)).derivative +
        C (n : ℝ) * (Zernike.radialPoly ℝ (n - 1) ((q : ℤ) - 1) +
          Zernike.radialPoly ℝ (n - 1) ((q : ℤ) + 1))) (m : ℤ) :
    (Zernike.radialPoly ℝ n m).derivative =
      (Zernike.radialPoly ℝ (n - 2) m).derivative +
        C (n : ℝ) * (Zernike.radialPoly ℝ (n - 1) (m - 1) + Zernike.radialPoly ℝ (n - 1) (m +
          1)) := by
  rcases Int.le_total 0 m with hm | hm
  · obtain ⟨q, rfl⟩ := Int.eq_ofNat_of_zero_le hm
    exact hnat q
  · obtain ⟨q, hq⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ -m)
    rw [show m = -(q : ℤ) by omega, Zernike.radialPoly_neg, Zernike.radialPoly_neg,
      show -(q : ℤ) - 1 = -((q : ℤ) + 1) by ring, Zernike.radialPoly_neg,
      show -(q : ℤ) + 1 = -((q : ℤ) - 1) by ring, Zernike.radialPoly_neg,
      add_comm (Zernike.radialPoly ℝ (n - 1) ((q : ℤ) + 1))]
    exact hnat q

private lemma zernikeRadial_derivative_recurrence_two (m : ℤ) :
    (Zernike.radialPoly ℝ 2 m).derivative =
      (Zernike.radialPoly ℝ 0 m).derivative +
        C ((2 : ℕ) : ℝ) * (Zernike.radialPoly ℝ 1 (m - 1) + Zernike.radialPoly ℝ 1 (m + 1)) := by
  refine zernikeRadial_derivative_recurrence_of_nat (n := 2) (fun q ↦ ?_) m
  rcases q with _ | _ | _ | q
  · rw [Nat.cast_zero, Zernike.radialPoly_two_zero, Zernike.radialPoly_zero_zero, zero_sub,
    zero_add,
      Zernike.radialPoly_neg, Zernike.radialPoly_one_one, Nat.cast_ofNat,
        map_ofNat (C : ℝ →+* ℝ[X]) 2]
    simp only [derivative_sub, derivative_mul, derivative_ofNat, derivative_X_pow_succ,
      Nat.cast_one, map_add, map_one, derivative_one]
    ring
  · rw [Zernike.radialPoly_of_not_valid ℝ (by decide),
    Zernike.radialPoly_of_not_valid ℝ (by decide),
      Zernike.radialPoly_of_not_valid ℝ (by decide), Zernike.radialPoly_of_not_valid ℝ (by decide)]
    simp
  · rw [Zernike.radialPoly_self ℝ 2, Zernike.radialPoly_of_not_valid ℝ (by decide),
      show ((2 : ℕ) : ℤ) - 1 = 1 by rfl, Zernike.radialPoly_one_one,
      Zernike.radialPoly_of_not_valid ℝ (by decide), Nat.cast_ofNat, map_ofNat (C : ℝ →+* ℝ[X]) 2]
    simp only [derivative_X_pow_succ, Nat.cast_one, map_add, map_one, derivative_zero]
    ring
  · rw [Zernike.radialPoly_of_not_valid ℝ (fun ⟨h, _⟩ ↦ by omega),
      Zernike.radialPoly_of_not_valid ℝ (fun ⟨h, _⟩ ↦ by omega),
      Zernike.radialPoly_of_not_valid ℝ (fun ⟨h, _⟩ ↦ by omega),
      Zernike.radialPoly_of_not_valid ℝ (fun ⟨h, _⟩ ↦ by omega)]
    simp

private lemma zernikeRadial_derivative_recurrence_three (m : ℤ) :
    (Zernike.radialPoly ℝ 3 m).derivative =
      (Zernike.radialPoly ℝ 1 m).derivative +
        C ((3 : ℕ) : ℝ) * (Zernike.radialPoly ℝ 2 (m - 1) + Zernike.radialPoly ℝ 2 (m + 1)) := by
  refine zernikeRadial_derivative_recurrence_of_nat (n := 3) (fun q ↦ ?_) m
  rcases q with _ | _ | _ | _ | q
  · rw [Zernike.radialPoly_of_not_valid ℝ (by decide),
    Zernike.radialPoly_of_not_valid ℝ (by decide),
      Zernike.radialPoly_of_not_valid ℝ (by decide), Zernike.radialPoly_of_not_valid ℝ (by decide)]
    simp
  · rw [Nat.cast_one, Zernike.radialPoly_three_one, Zernike.radialPoly_one_one, sub_self,
      Zernike.radialPoly_two_zero, show (1 : ℤ) + 1 =
        ((2 : ℕ) : ℤ) by rfl, Zernike.radialPoly_self ℝ 2,
      Nat.cast_ofNat, map_ofNat (C : ℝ →+* ℝ[X]) 3]
    simp only [derivative_sub, derivative_mul, derivative_ofNat, derivative_X_pow_succ,
      Nat.cast_ofNat, map_add, map_one, derivative_X, map_ofNat (C : ℝ →+* ℝ[X]) 2]
    ring
  · rw [Zernike.radialPoly_of_not_valid ℝ (by decide),
    Zernike.radialPoly_of_not_valid ℝ (by decide),
      Zernike.radialPoly_of_not_valid ℝ (by decide), Zernike.radialPoly_of_not_valid ℝ (by decide)]
    simp
  · rw [Zernike.radialPoly_self ℝ 3, Zernike.radialPoly_of_not_valid ℝ (by decide),
      show ((3 : ℕ) : ℤ) - 1 = ((2 : ℕ) : ℤ) by rfl, Zernike.radialPoly_self ℝ 2,
      Zernike.radialPoly_of_not_valid ℝ (by decide), Nat.cast_ofNat, map_ofNat (C : ℝ →+* ℝ[X]) 3]
    simp only [derivative_X_pow_succ, Nat.cast_ofNat, map_add, map_one, derivative_zero,
      map_ofNat (C : ℝ →+* ℝ[X]) 2]
    ring
  · rw [Zernike.radialPoly_of_not_valid ℝ (fun ⟨h, _⟩ ↦ by omega),
      Zernike.radialPoly_of_not_valid ℝ (fun ⟨h, _⟩ ↦ by omega),
      Zernike.radialPoly_of_not_valid ℝ (fun ⟨h, _⟩ ↦ by omega),
      Zernike.radialPoly_of_not_valid ℝ (fun ⟨h, _⟩ ↦ by omega)]
    simp

/-- Unconditional derivative recurrence
$(R_n^m)' = (R_{n-2}^m)' + n (R_{n-1}^{m-1} + R_{n-1}^{m+1})$ for all $n \ge 2$ and
$m \in \mathbb{Z}$. -/
theorem zernikeRadial_derivative_recurrence {n : ℕ} (hn : 2 ≤ n) (m : ℤ) :
    (Zernike.radialPoly ℝ n m).derivative =
      (Zernike.radialPoly ℝ (n - 2) m).derivative +
        C (n : ℝ) * (Zernike.radialPoly ℝ (n - 1) (m - 1) + Zernike.radialPoly ℝ (n - 1) (m +
          1)) := by
  induction n using Nat.strong_induction_on generalizing m with
  | ind n ih =>
    rcases lt_or_ge n 4 with hn4 | hn4
    · interval_cases n
      · simpa using zernikeRadial_derivative_recurrence_two m
      · simpa using zernikeRadial_derivative_recurrence_three m
    · have hrec_n := congrArg Polynomial.derivative (Zernike.radialPoly_recurrence ℝ hn m)
      rw [derivative_sub, derivative_mul, derivative_X, one_mul, derivative_add] at hrec_n
      have hrec_n2 :=
        congrArg Polynomial.derivative (Zernike.radialPoly_recurrence ℝ (n := n - 2) (by omega) m)
      rw [derivative_sub, derivative_mul, derivative_X, one_mul, derivative_add,
        show n - 2 - 1 = n - 3 by omega, show n - 2 - 2 = n - 4 by omega] at hrec_n2
      have ih1a := ih (n - 1) (by omega) (by omega) (m - 1)
      rw [show n - 1 - 2 = n - 3 by omega, show n - 1 - 1 = n - 2 by omega,
        show m - 1 - 1 = m - 2 by ring, show m - 1 + 1 = m by ring] at ih1a
      have ih1b := ih (n - 1) (by omega) (by omega) (m + 1)
      rw [show n - 1 - 2 = n - 3 by omega, show n - 1 - 1 = n - 2 by omega,
        show m + 1 - 1 = m by ring, show m + 1 + 1 = m + 2 by ring] at ih1b
      have ih2 := ih (n - 2) (by omega) (by omega) m
      rw [show n - 2 - 2 = n - 4 by omega, show n - 2 - 1 = n - 3 by omega] at ih2
      have hk1a := Zernike.radialPoly_recurrence ℝ (n := n - 1) (by omega) (m - 1)
      rw [show n - 1 - 1 = n - 2 by omega, show n - 1 - 2 = n - 3 by omega,
        show m - 1 - 1 = m - 2 by ring, show m - 1 + 1 = m by ring] at hk1a
      have hk1b := Zernike.radialPoly_recurrence ℝ (n := n - 1) (by omega) (m + 1)
      rw [show n - 1 - 1 = n - 2 by omega, show n - 1 - 2 = n - 3 by omega,
        show m + 1 - 1 = m by ring, show m + 1 + 1 = m + 2 by ring] at hk1b
      have hc1 : C ((n - 1 : ℕ) : ℝ) = C (n : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega), Nat.cast_one, map_sub, map_one]
      have hc2 : C ((n - 2 : ℕ) : ℝ) = C (n : ℝ) - 2 := by
        rw [Nat.cast_sub (by omega), Nat.cast_ofNat, map_sub, map_ofNat]
      rw [hc1] at ih1a ih1b
      rw [hc2] at ih2
      linear_combination hrec_n + X * ih1a + X * ih1b - hrec_n2 - ih2 -
        (C (n : ℝ) - 1) * hk1a - (C (n : ℝ) - 1) * hk1b

/-- Exact integrated form of the Zernike derivative recurrence for all $n \in \mathbb{N}$ and
$m \in \mathbb{Z}$, retaining the origin constant terms $R_{n+1}^m(0)$ and $R_{n-1}^m(0)$. -/
theorem radialIntegralS_add_step (n : ℕ) (m : ℤ) :
    C ((n : ℝ) + 1) * (radialIntegralS n (m - 1) + radialIntegralS n (m + 1)) =
      (Zernike.radialPoly ℝ (n + 1) m - C ((Zernike.radialPoly ℝ (n + 1) m).eval 0)) -
        (if 1 ≤ n then
          Zernike.radialPoly ℝ (n - 1) m - C ((Zernike.radialPoly ℝ (n - 1) m).eval 0)
         else 0) := by
  refine eq_of_derivative_eq_of_eval_zero ?_ ?_
  · rcases eq_or_ne n 0 with rfl | hn0
    · simp only [Nat.cast_zero, zero_add, map_one, one_mul, derivative_add,
        derivative_radialIntegralS, show ¬ (1 ≤ 0) by decide, ↓reduceIte, sub_zero,
        derivative_sub, derivative_C]
      rcases eq_or_ne m 1 with rfl | hm1
      · rw [sub_self, Zernike.radialPoly_zero_zero, Zernike.radialPoly_one_one,
          Zernike.radialPoly_of_not_valid ℝ (by decide)]
        simp
      · rcases eq_or_ne m (-1) with rfl | hm_neg1
        · rw [show (-1 : ℤ) + 1 = 0 by rfl, Zernike.radialPoly_zero_zero, Zernike.radialPoly_neg,
            Zernike.radialPoly_one_one, Zernike.radialPoly_of_not_valid ℝ (by decide)]
          simp
        · rcases eq_or_ne m 0 with rfl | hm0
          · rw [Zernike.radialPoly_of_not_valid ℝ (by decide),
            Zernike.radialPoly_of_not_valid ℝ (by decide),
              Zernike.radialPoly_of_not_valid ℝ (by decide)]
            simp
          · rw [Zernike.radialPoly_of_not_valid ℝ (fun ⟨h, _⟩ ↦ by omega),
              Zernike.radialPoly_of_not_valid ℝ (fun ⟨h, _⟩ ↦ by omega),
              Zernike.radialPoly_of_not_valid ℝ (fun ⟨h, _⟩ ↦ by omega)]
            simp
    · have hn1 : 1 ≤ n := by omega
      have hrec := zernikeRadial_derivative_recurrence (n := n + 1) (by omega) m
      rw [show n + 1 - 2 = n - 1 by omega, show n + 1 - 1 = n by omega, Nat.cast_add,
        Nat.cast_one] at hrec
      simp only [hn1, ↓reduceIte, derivative_mul, derivative_C, zero_mul, zero_add,
        derivative_add, derivative_radialIntegralS, derivative_sub, sub_zero]
      linear_combination -hrec
  · split_ifs <;> simp

/-- Exactness of the unshifted Appendix integral display (`Zernike2D.tex:1017`) under the
standing assumption $1 \le m$ (`Zernike2D.tex:963`) for all $n \ge 2$:
$R_n^m = R_{n-2}^m + n (S_{n-1}^{m-1} + S_{n-1}^{m+1})$. -/
theorem appendix_radialIntegralS_unshifted_of_pos_m {n : ℕ} (hn : 2 ≤ n) {m : ℤ} (hm : 1 ≤ m) :
    Zernike.radialPoly ℝ n m =
      Zernike.radialPoly ℝ (n - 2) m +
        C (n : ℝ) * (radialIntegralS (n - 1) (m - 1) + radialIntegralS (n - 1) (m + 1)) := by
  have hm0 : m ≠ 0 := by omega
  have hstep := radialIntegralS_add_step (n - 1) m
  have hn1 : 1 ≤ n - 1 := by omega
  rw [show (n - 1 : ℕ) + 1 = n by omega, show (n - 1 : ℕ) - 1 = n - 2 by omega] at hstep
  simp only [hn1, ↓reduceIte, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one,
    sub_add_cancel, eval_zero_zernikeRadial_of_ne_zero ℝ n hm0,
    eval_zero_zernikeRadial_of_ne_zero ℝ (n - 2) hm0, C_0, sub_zero] at hstep
  linear_combination -hstep

/-- Shifted integral recurrence
$R_{n+1}^{m+1} = R_{n-1}^{m+1} + (n + 1)(S_n^m + S_n^{m+2})$ for $1 \le n$ and $m \ne -1$. -/
theorem zernikeRadial_succ_eq_add_radialIntegralS {n : ℕ} (hn : 1 ≤ n) {m : ℤ}
    (hm : m ≠ -1) :
    Zernike.radialPoly ℝ (n + 1) (m + 1) =
      Zernike.radialPoly ℝ (n - 1) (m + 1) +
        C ((n : ℝ) + 1) * (radialIntegralS n m + radialIntegralS n (m + 2)) := by
  have hm0 : m + 1 ≠ 0 := by omega
  have hstep := radialIntegralS_add_step n (m + 1)
  simp only [show m + 1 - 1 = m by ring, show m + 1 + 1 = m + 2 by ring,
    eval_zero_zernikeRadial_of_ne_zero ℝ (n + 1) hm0,
    eval_zero_zernikeRadial_of_ne_zero ℝ (n - 1) hm0,
    C_0, sub_zero, hn, ↓reduceIte] at hstep
  linear_combination -hstep

/-- Azimuthal step-down recurrence for $S_n^m$: for $1 \le n$ and $m \ne 1$,
$S_n^{m-2} = \frac{1}{n + 1}(R_{n+1}^{m-1} - R_{n-1}^{m-1}) - S_n^m$. -/
theorem radialIntegralS_recurrence {n : ℕ} (hn : 1 ≤ n) {m : ℤ} (hm : m ≠ 1) :
    radialIntegralS n (m - 2) =
      C (((n : ℝ) + 1)⁻¹) *
        (Zernike.radialPoly ℝ (n + 1) (m - 1) - Zernike.radialPoly ℝ (n - 1) (m - 1)) -
        radialIntegralS n m := by
  have hm0 : m - 1 ≠ 0 := by omega
  have hstep := radialIntegralS_add_step n (m - 1)
  simp only [show m - 1 - 1 = m - 2 by ring, show m - 1 + 1 = m by ring,
    eval_zero_zernikeRadial_of_ne_zero ℝ (n + 1) hm0,
    eval_zero_zernikeRadial_of_ne_zero ℝ (n - 1) hm0,
    C_0, sub_zero, hn, ↓reduceIte] at hstep
  have hinv : C (((n : ℝ) + 1)⁻¹) * C ((n : ℝ) + 1) = 1 := by
    rw [← C_mul, inv_mul_cancel₀ (by positivity), C_1]
  calc radialIntegralS n (m - 2)
      = 1 * (radialIntegralS n (m - 2) + radialIntegralS n m) - radialIntegralS n m := by ring
    _ = C (((n : ℝ) + 1)⁻¹) * (C ((n : ℝ) + 1) *
          (radialIntegralS n (m - 2) + radialIntegralS n m)) - radialIntegralS n m := by
          rw [← mul_assoc, hinv]
    _ = C (((n : ℝ) + 1)⁻¹) *
          (Zernike.radialPoly ℝ (n + 1) (m - 1) - Zernike.radialPoly ℝ (n - 1) (m - 1)) -
          radialIntegralS n m := by rw [hstep]

/-- Unconditional azimuthal step-down recurrence for $Q_n^m$: for all $1 \le n$ and
$m \in \mathbb{Z}$, $Q_n^{m-2} = S_{n+1}^{m-1} + S_{n-1}^{m-1} - Q_n^m$. -/
theorem radialPrimitiveQ_recurrence {n : ℕ} (hn : 1 ≤ n) (m : ℤ) :
    radialPrimitiveQ n (m - 2) =
      radialIntegralS (n + 1) (m - 1) + radialIntegralS (n - 1) (m - 1) -
        radialPrimitiveQ n m := by
  have heq : radialPrimitiveQ n (m - 2) + radialPrimitiveQ n m =
      radialIntegralS (n + 1) (m - 1) + radialIntegralS (n - 1) (m - 1) := by
    refine eq_of_derivative_eq_of_eval_zero ?_ (by simp)
    have hk := Zernike.radialPoly_recurrence ℝ (n := n + 1) (by omega) (m - 1)
    rw [show n + 1 - 1 = n by omega, show n + 1 - 2 = n - 1 by omega,
      show m - 1 - 1 = m - 2 by ring, show m - 1 + 1 = m by ring] at hk
    simp only [derivative_add, derivative_radialPrimitiveQ, derivative_radialIntegralS]
    linear_combination -hk
  linear_combination heq

/-- Complete recurrence, diagonal-initialization, and exact polynomial-degree system for
$R_n^m(r)$, $S_n^m(r)$, and $Q_n^m(r)$ for integers $2 \le m \le n$ with $n - m$ even. -/
theorem prop1_radial_recurrences {n m : ℕ} (hn : 2 ≤ n) (hm : 2 ≤ m)
    (hmn : m ≤ n) (he : Even (n - m)) (r : ℝ) :
    (Zernike.radialPoly ℝ n (m : ℤ)).eval r =
        r * ((Zernike.radialPoly ℝ (n - 1) (((m : ℤ) - 1).natAbs : ℤ)).eval r +
          (Zernike.radialPoly ℝ (n - 1) ((m : ℤ) + 1)).eval r) -
          (Zernike.radialPoly ℝ (n - 2) (m : ℤ)).eval r ∧
      (radialIntegralS n ((m : ℤ) - 2)).eval r =
        1 / ((n : ℝ) + 1) *
          ((Zernike.radialPoly ℝ (n + 1) ((m : ℤ) - 1)).eval r -
            (Zernike.radialPoly ℝ (n - 1) ((m : ℤ) - 1)).eval r) -
          (radialIntegralS n (m : ℤ)).eval r ∧
      (radialPrimitiveQ n ((m : ℤ) - 2)).eval r =
        (radialIntegralS (n + 1) ((m : ℤ) - 1)).eval r +
          (radialIntegralS (n - 1) ((m : ℤ) - 1)).eval r -
          (radialPrimitiveQ n (m : ℤ)).eval r ∧
      (Zernike.radialPoly ℝ n (n : ℤ)).eval r = r ^ n ∧
      (radialIntegralS n (n : ℤ)).eval r = r ^ (n + 1) / ((n : ℝ) + 1) ∧
      (radialPrimitiveQ n (n : ℤ)).eval r = r ^ (n + 2) / ((n : ℝ) + 2) ∧
      (Zernike.radialPoly ℝ n (m : ℤ)).natDegree = n ∧
      (radialIntegralS n (m : ℤ)).natDegree = n + 1 ∧
      (radialPrimitiveQ n (m : ℤ)).natDegree = n + 2 := by
  have hmabs : ((m : ℤ).natAbs) = m := Int.natAbs_natCast m
  have hmn' : (m : ℤ).natAbs ≤ n := by omega
  have he' : Even (n - (m : ℤ).natAbs) := by rwa [hmabs]
  refine ⟨?_, ?_, ?_, ?_, eval_radialIntegralS_self n r, eval_radialPrimitiveQ_self n r,
    Zernike.natDegree_radialPoly ℝ hmn' he', natDegree_radialIntegralS hmn' he',
    natDegree_radialPrimitiveQ hmn' he'⟩
  · have habs : (((m : ℤ) - 1).natAbs : ℤ) = (m : ℤ) - 1 := by omega
    rw [habs]
    have hrec := congrArg (Polynomial.eval r) (Zernike.radialPoly_recurrence ℝ hn (m : ℤ))
    simpa [eval_sub, eval_mul, eval_add, eval_X] using hrec
  · have hm1 : (m : ℤ) ≠ 1 := by omega
    have hrec :=
      congrArg (Polynomial.eval r) (radialIntegralS_recurrence (by omega : 1 ≤ n) hm1)
    simpa [eval_sub, eval_mul, eval_C, one_div] using hrec
  · have hrec :=
      congrArg (Polynomial.eval r) (radialPrimitiveQ_recurrence (by omega : 1 ≤ n) (m : ℤ))
    simpa [eval_sub, eval_add] using hrec
  · simp [Zernike.radialPoly_self]

/-! ### Bessel Function Recurrences, Boundary Decay, and Cutoff Integration by Parts -/

/-- Three-term Bessel contiguous recurrence $J_{n-1}(x) + J_{n+1}(x) = \frac{2n}{x} J_n(x)$ for
$x \ne 0$. -/
theorem besselJ_add_recurrence (n : ℕ) {x : ℝ} (hx : x ≠ 0) :
    Real.besselJ ((n : ℝ) - 1) x + Real.besselJ ((n : ℝ) + 1) x =
      (2 * (n : ℝ) / x) * Real.besselJ n x := by
  have h := Real.two_mul_self_mul_besselJ (n : ℝ) x
  field_simp [hx]
  linear_combination -h

/-- Symmetric Bessel derivative identity $J_{n-1}(x) - J_{n+1}(x) = 2 J_n'(x)$ for integer order
and all $x \in \mathbb{R}$. -/
theorem besselJ_sub_eq_two_deriv (n : ℕ) (x : ℝ) :
    Real.besselJ ((n : ℤ) - 1 : ℤ) x - Real.besselJ ((n : ℤ) + 1 : ℤ) x =
      2 * deriv (Real.besselJ (n : ℤ)) x := by
  have h := Real.deriv_besselJ_int_eq_sub_div (n : ℤ) x
  have h1 : (((n : ℤ) - 1 : ℤ) : ℝ) = ((n : ℤ) : ℝ) - 1 := by push_cast; ring
  have h2 : (((n : ℤ) + 1 : ℤ) : ℝ) = ((n : ℤ) : ℝ) + 1 := by push_cast; ring
  rw [h1, h2, h]
  ring

/-- Symmetric Bessel derivative identity $J_{m-1}(x) - J_{m+1}(x) = 2 J_m'(x)$ for arbitrary
integer order $m \in \mathbb{Z}$ and $x \in \mathbb{R}$. -/
theorem besselJ_int_sub_eq_two_deriv (m : ℤ) (x : ℝ) :
    Real.besselJ (m - 1 : ℤ) x - Real.besselJ (m + 1 : ℤ) x =
      2 * deriv (Real.besselJ m) x := by
  have h := Real.deriv_besselJ_int_eq_sub_div m x
  have h1 : ((m - 1 : ℤ) : ℝ) = (m : ℝ) - 1 := by push_cast; ring
  have h2 : ((m + 1 : ℤ) : ℝ) = (m : ℝ) + 1 := by push_cast; ring
  rw [h1, h2, h]
  ring

/-- Origin vanishing $J_n(0) = 0$ for positive integer order $1 \le n$. -/
theorem besselJ_pos_zero {n : ℕ} (hn : 1 ≤ n) :
    Real.besselJ (n : ℤ) 0 = 0 := by
  rw [Real.besselJ_zero]
  simp [show n ≠ 0 by omega]

private lemma tendsto_besselJ_zero_atTop :
    Tendsto (Real.besselJ 0) atTop (𝓝 0) := by
  let g : ℝ → ℝ := fun t ↦ (1 - t ^ 2) ^ (-(1 / 2 : ℝ))
  let φ : ℝ → ℂ := Set.indicator (Set.Ioc (-1 : ℝ) 1) (fun t ↦ (g t : ℂ))
  have hg_int : IntervalIntegrable g volume (-1) 1 := by
    simpa [g] using Real.intervalIntegrable_poissonBesselJ (ν := 0) (by norm_num) 0
  have hrl : Tendsto (fun w : ℝ ↦ ∫ t : ℝ, Real.fourierChar (-(t * w)) • φ t)
      (cocompact ℝ) (𝓝 0) := Real.tendsto_integral_exp_smul_cocompact φ
  have hw : Tendsto (fun x : ℝ ↦ x / (2 * Real.pi)) atTop (cocompact ℝ) := by
    rw [← comap_dist_left_atTop_eq_cocompact (0 : ℝ), tendsto_comap_iff]
    refine (tendsto_id.atTop_div_const (by positivity : 0 < 2 * Real.pi)).congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
    rw [Function.comp_apply, Real.dist_eq, zero_sub, abs_neg,
      abs_of_nonneg (div_nonneg hx (by positivity)), id_eq]
  have hre : Tendsto (fun x : ℝ ↦
      Complex.re (∫ t : ℝ, Real.fourierChar (-(t * (x / (2 * Real.pi)))) • φ t)) atTop (𝓝 0) :=
    (Complex.continuous_re.tendsto 0).comp (hrl.comp hw)
  let c₀ : ℝ := 1 / (Real.sqrt Real.pi * Real.Gamma (0 + 1 / 2))
  have hc : Tendsto (fun x : ℝ ↦
      c₀ * Complex.re (∫ t : ℝ, Real.fourierChar (-(t * (x / (2 * Real.pi)))) • φ t))
      atTop (𝓝 0) := by simpa using hre.const_mul c₀
  refine hc.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  have hind : (fun t : ℝ ↦ Real.fourierChar (-(t * (x / (2 * Real.pi)))) • φ t) =
      Set.indicator (Set.Ioc (-1 : ℝ) 1)
        (fun t : ℝ ↦ Real.fourierChar (-(t * (x / (2 * Real.pi)))) • (g t : ℂ)) := by
    ext t; by_cases ht : t ∈ Set.Ioc (-1 : ℝ) 1 <;> simp [φ, ht]
  have h_iv_c : IntervalIntegrable
      (fun t : ℝ ↦ Real.fourierChar (-(t * (x / (2 * Real.pi)))) • (g t : ℂ)) volume (-1) 1 := by
    have hnorm : ∀ t : ℝ,
        ‖Real.fourierChar (-(t * (x / (2 * Real.pi)))) • (g t : ℂ)‖ = ‖g t‖ := fun t ↦ by
      rw [Circle.norm_smul, Complex.norm_real]
    rw [intervalIntegrable_iff] at hg_int ⊢
    refine hg_int.norm.mono' (AEStronglyMeasurable.smul ?_ ?_)
      (Filter.Eventually.of_forall fun t ↦ (hnorm t).le)
    · have hcont_fc : Continuous (fun t : ℝ ↦ Real.fourierChar (-(t * (x / (2 * Real.pi))))) := by
        simp_rw [Real.fourierChar_apply']
        exact Circle.exp.continuous.comp
          (continuous_const.mul (continuous_neg.comp (continuous_id.mul continuous_const)))
      exact (continuous_subtype_val.comp hcont_fc).aestronglyMeasurable
    · exact Complex.continuous_ofReal.comp_aestronglyMeasurable hg_int.1
  have hre_iv :
      (∫ t in (-1 : ℝ)..1, Real.fourierChar (-(t * (x / (2 * Real.pi)))) • (g t : ℂ)).re =
        ∫ t in (-1 : ℝ)..1, (Real.fourierChar (-(t * (x / (2 * Real.pi)))) • (g t : ℂ)).re :=
    (intervalIntegral.intervalIntegral_re h_iv_c).symm
  rw [hind, integral_indicator measurableSet_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1), hre_iv,
    Real.besselJ_eq_poisson_integral (by norm_num : (-1 / 2 : ℝ) < 0) hx, Real.rpow_zero]
  congr 1
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  have hexp : 2 * Real.pi * -(t * (x / (2 * Real.pi))) = -(x * t) := by
    field_simp [Real.pi_ne_zero]
  rw [Circle.smul_def, Real.fourierChar_apply, hexp]
  have hre_exp : (Complex.exp (↑(-(x * t)) * Complex.I) * (g t : ℂ)).re =
      g t * Real.cos (x * t) := by
    rw [mul_comm _ (g t : ℂ), Complex.re_ofReal_mul,
      show (↑(-(x * t)) : ℂ) * Complex.I = (-(x * t) : ℝ) * Complex.I by push_cast; rfl,
      Complex.exp_ofReal_mul_I_re, Real.cos_neg]
  simpa [g, show (0 : ℝ) - 1 / 2 = -(1 / 2 : ℝ) by norm_num] using hre_exp

private lemma tendsto_besselJ_one_atTop :
    Tendsto (Real.besselJ 1) atTop (𝓝 0) := by
  have hcont1 : Continuous (Real.besselJ 1) := by simpa using Real.continuous_besselJ_int 1
  rw [Metric.tendsto_atTop]
  intro ε hε
  let h : ℝ := ε / 2
  have hh : 0 < h := half_pos hε
  obtain ⟨X, hX⟩ := Metric.tendsto_atTop.mp tendsto_besselJ_zero_atTop (h * (ε / 4))
    (mul_pos hh (by positivity))
  refine ⟨X, fun x hx ↦ ?_⟩
  have hx0 : |Real.besselJ 0 x| < h * (ε / 4) := by simpa [Real.dist_eq] using hX x hx
  have hxh0 : |Real.besselJ 0 (x + h)| < h * (ε / 4) := by
    simpa [Real.dist_eq] using hX (x + h) (by linarith)
  have hftc0 : ∫ t in x..(x + h), Real.besselJ 1 t =
      Real.besselJ 0 x - Real.besselJ 0 (x + h) := by
    have hsub := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ ↦ Real.hasDerivAt_besselJ_zero t) (hcont1.neg.intervalIntegrable x (x + h))
    rw [intervalIntegral.integral_neg] at hsub; linarith
  have hlip : ∀ t ∈ Set.Icc x (x + h), |Real.besselJ 1 x - Real.besselJ 1 t| ≤ h := by
    intro t ht
    have hd1 : ∀ s ∈ Set.uIcc x t,
        HasDerivAt (Real.besselJ (1 : ℤ)) (deriv (Real.besselJ (1 : ℤ)) s) s := fun s _ ↦ by
      rw [Real.deriv_besselJ_int_eq_sub_div]; exact Real.hasDerivAt_besselJ_int 1 s
    have hcont_d1 : Continuous (deriv (Real.besselJ (1 : ℤ))) :=
      (Real.contDiff_besselJ_int 1).continuous_deriv (by decide)
    have hsub := intervalIntegral.integral_eq_sub_of_hasDerivAt hd1
      (hcont_d1.intervalIntegrable x t)
    have hcast : Real.besselJ (1 : ℤ) = Real.besselJ 1 := by ext y; simp
    rw [← hcast, abs_sub_comm, ← hsub]
    refine (intervalIntegral.abs_integral_le_integral_abs ht.1).trans ?_
    refine (intervalIntegral.integral_mono_on ht.1
      (hcont_d1.abs.intervalIntegrable x t) (intervalIntegrable_const (c := (1 : ℝ))) fun s _ ↦
        ?_).trans (by simp; linarith [ht.2])
    rw [Real.deriv_besselJ_int_eq_sub_div, abs_div, Nat.abs_ofNat]
    have hb0 := Real.abs_besselJ_int_le_one 0 s
    have hb2 := Real.abs_besselJ_int_le_one 2 s
    simp only [Int.cast_zero, Int.cast_ofNat] at hb0 hb2
    have hsub_le := abs_sub (Real.besselJ ((1 : ℝ) - 1) s) (Real.besselJ ((1 : ℝ) + 1) s)
    norm_num at hsub_le ⊢; linarith
  have hdecomp : h * Real.besselJ 1 x =
      (∫ t in x..(x + h), Real.besselJ 1 t) +
        ∫ t in x..(x + h), (Real.besselJ 1 x - Real.besselJ 1 t) := by
    have hint1 := hcont1.intervalIntegrable (μ := volume) x (x + h)
    rw [← intervalIntegral.integral_add hint1 (intervalIntegrable_const.sub hint1)]
    simp [add_sub_cancel]
  have habs_rem : |∫ t in x..(x + h), (Real.besselJ 1 x - Real.besselJ 1 t)| ≤ h * h := by
    have hle : x ≤ x + h := by linarith
    refine (intervalIntegral.abs_integral_le_integral_abs hle).trans
      ((intervalIntegral.integral_mono_on hle
        ((continuous_const.sub hcont1).abs.intervalIntegrable x (x + h))
        intervalIntegrable_const hlip).trans (by simp))
  have hbound : h * |Real.besselJ 1 x| < h * ε := by
    have hmul : |h * Real.besselJ 1 x| = h * |Real.besselJ 1 x| := by rw [abs_mul, abs_of_pos hh]
    rw [← hmul, hdecomp]
    calc |(∫ t in x..(x + h), Real.besselJ 1 t) +
            ∫ t in x..(x + h), (Real.besselJ 1 x - Real.besselJ 1 t)|
        ≤ |∫ t in x..(x + h), Real.besselJ 1 t| +
            |∫ t in x..(x + h), (Real.besselJ 1 x - Real.besselJ 1 t)| := abs_add_le _ _
      _ ≤ |Real.besselJ 0 x| + |Real.besselJ 0 (x + h)| + h * h := by
          rw [hftc0]; linarith [abs_sub (Real.besselJ 0 x) (Real.besselJ 0 (x + h)), habs_rem]
      _ < h * (ε / 4) + h * (ε / 4) + h * (ε / 2) := by
          have hh_eq : h * h = h * (ε / 2) := rfl
          linarith
      _ = h * ε := by ring
  rw [Real.dist_eq, sub_zero]
  exact lt_of_mul_lt_mul_left hbound hh.le

/-- Large-argument decay $\lim_{x \to +\infty} J_n(x) = 0$ for every integer order
$n \in \mathbb{Z}$. -/
theorem tendsto_besselJ_int_atTop (n : ℤ) :
    Tendsto (Real.besselJ n) atTop (𝓝 0) := by
  suffices hnat : ∀ k : ℕ, Tendsto (Real.besselJ (k : ℝ)) atTop (𝓝 0) by
    rcases Int.le_total 0 n with hn | hn
    · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hn
      simpa using hnat k
    · obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ -n)
      have heq : Real.besselJ n = fun x : ℝ ↦ (-1 : ℝ) ^ (k : ℤ) * Real.besselJ (k : ℝ) x := by
        ext x; rw [show n = -(k : ℤ) by omega, Real.besselJ_neg_int]; simp
      rw [heq]; simpa using (hnat k).const_mul ((-1 : ℝ) ^ (k : ℤ))
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    rcases k with _ | _ | k
    · simpa using tendsto_besselJ_zero_atTop
    · simpa using tendsto_besselJ_one_atTop
    · have hdiv : Tendsto (fun x : ℝ ↦ 2 * ((k + 1 : ℕ) : ℝ) / x) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop tendsto_id
      have hcomb : Tendsto
          (fun x : ℝ ↦ (2 * ((k + 1 : ℕ) : ℝ) / x) * Real.besselJ ((k + 1 : ℕ) : ℝ) x -
            Real.besselJ (k : ℝ) x) atTop (𝓝 0) := by
        simpa using (hdiv.mul (ih (k + 1) (by omega))).sub (ih k (by omega))
      refine hcomb.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
      have hrec := besselJ_add_recurrence (k + 1) hx.ne'
      rw [show ((k + 1 : ℕ) : ℝ) - 1 = (k : ℝ) by push_cast; ring,
        show ((k + 1 : ℕ) : ℝ) + 1 = ((k + 2 : ℕ) : ℝ) by push_cast; ring] at hrec
      linarith

/-- Large-argument decay of the cutoff boundary product $\lim_{T \to +\infty} J_n(T) J_m(rT) = 0$
for all $n, m \in \mathbb{Z}$ and $r \in \mathbb{R}$. -/
theorem tendsto_besselJ_mul_besselJ_atTop (n m : ℤ) (r : ℝ) :
    Tendsto (fun T : ℝ ↦ Real.besselJ n T * Real.besselJ m (r * T)) atTop (𝓝 0) := by
  refine squeeze_zero_norm' (Eventually.of_forall fun T ↦ ?_)
    (tendsto_zero_iff_norm_tendsto_zero.mp (tendsto_besselJ_int_atTop n))
  rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
  exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_besselJ_int_le_one m (r * T))

/-- Finite-cutoff integration by parts on $[0, T]$ for $\int_0^T J_n'(x) J_m(rx)\,dx$ with
$1 \le n$, using $J_n(0) = 0$. -/
theorem besselJ_cutoff_ibp {n : ℕ} (hn : 1 ≤ n) (m : ℤ) (r T : ℝ) :
    ∫ x in (0 : ℝ)..T, deriv (Real.besselJ (n : ℤ)) x * Real.besselJ m (r * x) =
      Real.besselJ (n : ℤ) T * Real.besselJ m (r * T) -
        r * ∫ x in (0 : ℝ)..T, Real.besselJ (n : ℤ) x * deriv (Real.besselJ m) (r * x) := by
  have hu : ∀ x ∈ Set.uIcc (0 : ℝ) T,
      HasDerivAt (fun y : ℝ ↦ Real.besselJ m (r * y))
        (deriv (Real.besselJ m) (r * x) * r) x := fun x _ ↦ by
    have hmul : HasDerivAt (fun y : ℝ ↦ r * y) r x := by simpa using (hasDerivAt_id' x).const_mul r
    have hbm : HasDerivAt (Real.besselJ m) (deriv (Real.besselJ m) (r * x)) (r * x) := by
      rw [Real.deriv_besselJ_int_eq_sub_div]; exact Real.hasDerivAt_besselJ_int m (r * x)
    exact hbm.comp x hmul
  have hv : ∀ x ∈ Set.uIcc (0 : ℝ) T,
      HasDerivAt (Real.besselJ (n : ℤ)) (deriv (Real.besselJ (n : ℤ)) x) x := fun x _ ↦ by
    rw [Real.deriv_besselJ_int_eq_sub_div]; exact Real.hasDerivAt_besselJ_int (n : ℤ) x
  have hcont_dm : Continuous (deriv (Real.besselJ m)) :=
    (Real.contDiff_besselJ_int m).continuous_deriv (by decide)
  have hcont_dn : Continuous (deriv (Real.besselJ (n : ℤ))) :=
    (Real.contDiff_besselJ_int (n : ℤ)).continuous_deriv (by decide)
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu hv
    (((hcont_dm.comp (continuous_const.mul continuous_id)).mul continuous_const).intervalIntegrable
      0 T) (hcont_dn.intervalIntegrable 0 T)
  rw [besselJ_pos_zero hn, mul_zero, sub_zero] at hibp
  have hswap1 :
      (∫ x in (0 : ℝ)..T, deriv (Real.besselJ (n : ℤ)) x * Real.besselJ m (r * x)) =
        ∫ x in (0 : ℝ)..T, Real.besselJ m (r * x) * deriv (Real.besselJ (n : ℤ)) x :=
    intervalIntegral.integral_congr fun _ _ ↦ mul_comm _ _
  have hswap2 :
      (∫ x in (0 : ℝ)..T, deriv (Real.besselJ m) (r * x) * r * Real.besselJ (n : ℤ) x) =
        r * ∫ x in (0 : ℝ)..T, Real.besselJ (n : ℤ) x * deriv (Real.besselJ m) (r * x) := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun _ _ ↦ by ring
  rw [hswap1, hibp, hswap2]; ring

/-- Complete finite-cutoff $[0, T]$ Bessel reduction underlying the Kintner radial recurrence:
combining $J_{n+1} = J_{n-1} - 2 J_n'$, integration by parts with $J_n(0) = 0$, and
$2 J_m'(rx) = J_{m-1}(rx) - J_{m+1}(rx)$. -/
theorem besselJ_cutoff_kintner_step {n : ℕ} (hn : 1 ≤ n) (m : ℤ) (r T : ℝ) :
    ∫ x in (0 : ℝ)..T, Real.besselJ ((n : ℤ) + 1 : ℤ) x * Real.besselJ m (r * x) =
      (∫ x in (0 : ℝ)..T, Real.besselJ ((n : ℤ) - 1 : ℤ) x * Real.besselJ m (r * x)) -
        2 * (Real.besselJ (n : ℤ) T * Real.besselJ m (r * T)) +
        r * ∫ x in (0 : ℝ)..T, Real.besselJ (n : ℤ) x *
          (Real.besselJ (m - 1 : ℤ) (r * x) - Real.besselJ (m + 1 : ℤ) (r * x)) := by
  have hcont_m : Continuous (fun x : ℝ ↦ Real.besselJ m (r * x)) :=
    (Real.continuous_besselJ_int m).comp (continuous_const.mul continuous_id)
  have hcont_dn : Continuous (deriv (Real.besselJ (n : ℤ))) :=
    (Real.contDiff_besselJ_int (n : ℤ)).continuous_deriv (by decide)
  have hint1 : IntervalIntegrable
      (fun x : ℝ ↦ Real.besselJ ((n : ℤ) - 1 : ℤ) x * Real.besselJ m (r * x)) volume 0 T :=
    ((Real.continuous_besselJ_int ((n : ℤ) - 1)).mul hcont_m).intervalIntegrable 0 T
  have hint2 : IntervalIntegrable
      (fun x : ℝ ↦ 2 * (deriv (Real.besselJ (n : ℤ)) x * Real.besselJ m (r * x))) volume 0 T :=
    (continuous_const.mul (hcont_dn.mul hcont_m)).intervalIntegrable 0 T
  have hstep1 :
      (∫ x in (0 : ℝ)..T, Real.besselJ ((n : ℤ) + 1 : ℤ) x * Real.besselJ m (r * x)) =
        (∫ x in (0 : ℝ)..T, Real.besselJ ((n : ℤ) - 1 : ℤ) x * Real.besselJ m (r * x)) -
          2 * ∫ x in (0 : ℝ)..T, deriv (Real.besselJ (n : ℤ)) x * Real.besselJ m (r * x) := by
    rw [intervalIntegral.integral_congr fun x _ ↦ show
      Real.besselJ ((n : ℤ) + 1 : ℤ) x * Real.besselJ m (r * x) =
        Real.besselJ ((n : ℤ) - 1 : ℤ) x * Real.besselJ m (r * x) -
          2 * (deriv (Real.besselJ (n : ℤ)) x * Real.besselJ m (r * x)) by
      linear_combination -(besselJ_sub_eq_two_deriv n x) * Real.besselJ m (r * x),
      intervalIntegral.integral_sub hint1 hint2, intervalIntegral.integral_const_mul]
  have hstep3 :
      2 * r * (∫ x in (0 : ℝ)..T, Real.besselJ (n : ℤ) x * deriv (Real.besselJ m) (r * x)) =
        r * ∫ x in (0 : ℝ)..T, Real.besselJ (n : ℤ) x *
          (Real.besselJ (m - 1 : ℤ) (r * x) - Real.besselJ (m + 1 : ℤ) (r * x)) := by
    rw [show 2 * r * (∫ x in (0 : ℝ)..T, Real.besselJ (n : ℤ) x * deriv (Real.besselJ m) (r * x)) =
      r * (2 * ∫ x in (0 : ℝ)..T, Real.besselJ (n : ℤ) x * deriv (Real.besselJ m) (r * x)) by
      ring, ← intervalIntegral.integral_const_mul]
    congr 1
    exact intervalIntegral.integral_congr fun x _ ↦ by
      linear_combination -Real.besselJ (n : ℤ) x * besselJ_int_sub_eq_two_deriv m (r * x)
  rw [hstep1, besselJ_cutoff_ibp hn m r T]; linear_combination hstep3

/-- Finite-cutoff $[0, T]$ Bessel reduction underlying the derivative recurrence: combining
$x J_{n+1}(x) = 2n J_n(x) - x J_{n-1}(x)$ and $2 J_m'(rx) = J_{m-1}(rx) - J_{m+1}(rx)$. -/
theorem besselJ_cutoff_deriv_step (n : ℕ) (m : ℤ) (r T : ℝ) :
    ∫ x in (0 : ℝ)..T, Real.besselJ ((n : ℤ) + 1 : ℤ) x * (x * deriv (Real.besselJ m) (r * x)) =
      -(∫ x in (0 : ℝ)..T,
          Real.besselJ ((n : ℤ) - 1 : ℤ) x * (x * deriv (Real.besselJ m) (r * x))) +
        (n : ℝ) * ∫ x in (0 : ℝ)..T, Real.besselJ (n : ℤ) x *
          (Real.besselJ (m - 1 : ℤ) (r * x) - Real.besselJ (m + 1 : ℤ) (r * x)) := by
  have hcont_dm : Continuous (fun x : ℝ ↦ x * deriv (Real.besselJ m) (r * x)) :=
    continuous_id.mul (((Real.contDiff_besselJ_int m).continuous_deriv (by decide)).comp
      (continuous_const.mul continuous_id))
  have hint1 : IntervalIntegrable
      (fun x : ℝ ↦ -(Real.besselJ ((n : ℤ) - 1 : ℤ) x * (x * deriv (Real.besselJ m) (r * x))))
      volume 0 T :=
    (((Real.continuous_besselJ_int ((n : ℤ) - 1)).mul hcont_dm).neg).intervalIntegrable 0 T
  have hint2 : IntervalIntegrable
      (fun x : ℝ ↦ (n : ℝ) * (Real.besselJ (n : ℤ) x *
        (Real.besselJ (m - 1 : ℤ) (r * x) - Real.besselJ (m + 1 : ℤ) (r * x)))) volume 0 T :=
    (continuous_const.mul ((Real.continuous_besselJ_int (n : ℤ)).mul
      (((Real.continuous_besselJ_int (m - 1)).comp (continuous_const.mul continuous_id)).sub
        ((Real.continuous_besselJ_int (m + 1)).comp
          (continuous_const.mul continuous_id))))).intervalIntegrable 0 T
  have hcongr :
      (∫ x in (0 : ℝ)..T,
        Real.besselJ ((n : ℤ) + 1 : ℤ) x * (x * deriv (Real.besselJ m) (r * x))) =
        ∫ x in (0 : ℝ)..T,
          (-(Real.besselJ ((n : ℤ) - 1 : ℤ) x * (x * deriv (Real.besselJ m) (r * x))) +
            (n : ℝ) * (Real.besselJ (n : ℤ) x *
              (Real.besselJ (m - 1 : ℤ) (r * x) - Real.besselJ (m + 1 : ℤ) (r * x)))) := by
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    have hb1 := Real.two_mul_self_mul_besselJ (n : ℝ) x
    rw [show (((n : ℤ) - 1 : ℤ) : ℝ) = (n : ℝ) - 1 by push_cast; ring,
      show (((n : ℤ) + 1 : ℤ) : ℝ) = (n : ℝ) + 1 by push_cast; ring, Int.cast_natCast]
    linear_combination -hb1 * deriv (Real.besselJ m) (r * x) -
      (n : ℝ) * Real.besselJ (n : ℝ) x * besselJ_int_sub_eq_two_deriv m (r * x)
  rw [hcongr, intervalIntegral.integral_add hint1 hint2, intervalIntegral.integral_neg,
    intervalIntegral.integral_const_mul]

end Papers.arxiv_2607_11158
end
