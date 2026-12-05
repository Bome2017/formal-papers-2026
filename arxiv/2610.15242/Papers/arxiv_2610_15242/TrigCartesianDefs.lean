module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Wasim Audeh, Fuad Kittaneh, and Hamid Reza
Moradi, "Integral Representations and Sharp Numerical Radius Inequalities for Hilbert Space
Operators", arXiv:2610.15242 (arXiv:2610.15242v1), https://arxiv.org/abs/2610.15242.
Original paper copyright (c) 2026 Wasim Audeh, Fuad Kittaneh, and Hamid Reza Moradi, licensed
under Creative Commons Attribution 4.0 International (CC BY 4.0,
https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2610_15242/README.md.
-/

public import PaperLib.Analysis.InnerProductSpace.NumericalRange
public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TauCeti.Analysis.CStarAlgebra.State.Space
public import TauCeti.Analysis.InnerProductSpace.Positive.VectorFunctional
public import TauCeti.Analysis.InnerProductSpace.UltraweakTopology

import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Trigonometric Integrals, Cartesian Operator Pencils, and Normal States

Foundational trigonometric moments, Cartesian operator-pencil calculus, and vector/normal state
infrastructure on $\mathbb{B}(\mathbb{H}) = \mathbb{H} \to_L \mathbb{H}$ for Wasim Audeh, Fuad
Kittaneh, and Hamid Reza Moradi, *Integral Representations and Sharp Numerical Radius Inequalities
for Hilbert Space Operators* (`arXiv:2610.15242v1`).

## Main declarations

- **Trigonometric integral identities on $[0, 1]$**:
  - `NumericalRadiusIntegral.integral_cos_add_sin_pow_two_mul`,
    `NumericalRadiusIntegral.integral_cos_add_sin_sq`: even-power and quadratic trigonometric
    integrals $\int_0^1 (a \cos(\pi t) + b \sin(\pi t))^{2n}\,dt$.
  - `NumericalRadiusIntegral.integral_abs_cos_pi`,
    `NumericalRadiusIntegral.integral_abs_cos_add_sin`,
    `NumericalRadiusIntegral.pi_div_two_mul_integral_abs_cos_add_sin`: $L^1$ trigonometric norm
    identities $\int_0^1 |a \cos(\pi t) + b \sin(\pi t)|\,dt = \frac{2}{\pi}\sqrt{a^2 + b^2}$.
  - `NumericalRadiusIntegral.integral_cos_pi_sq`, `NumericalRadiusIntegral.integral_sin_pi_sq`,
    `NumericalRadiusIntegral.integral_cos_pi_mul_sin_pi`,
    `NumericalRadiusIntegral.integral_cos_pi_pow_four`,
    `NumericalRadiusIntegral.integral_sin_pi_pow_four`,
    `NumericalRadiusIntegral.integral_cos_pi_sq_mul_sin_pi_sq`,
    `NumericalRadiusIntegral.integral_cos_pi_pow_mul_sin_pi_pow_of_odd`,
    `NumericalRadiusIntegral.choose_mul_integral_cos_pi_pow_even_mul_sin_pi_pow_even`: scalar
    trigonometric moments on $[0, 1]$ for operator-polynomial expansions.
- **Cartesian decomposition and self-adjoint pencil $R(t) = A \cos(\pi t) + B \sin(\pi t)$**:
  - `NumericalRadiusIntegral.cartesianPencil`,
    `NumericalRadiusIntegral.isSelfAdjoint_cartesianPencil`,
    `NumericalRadiusIntegral.continuous_cartesianPencil`,
    `NumericalRadiusIntegral.cartesianPencil_eq_realPart_exp_neg_I_smul`.
  - `NumericalRadiusIntegral.opNorm_realPart_le_numericalRadius`,
    `NumericalRadiusIntegral.opNorm_imaginaryPart_le_numericalRadius`,
    `NumericalRadiusIntegral.opNorm_cartesianPencil_le_numericalRadius`.
  - `NumericalRadiusIntegral.adjoint_mul_self_add_self_mul_adjoint`,
    `NumericalRadiusIntegral.realPart_sq_add_imaginaryPart_sq_eq_half`,
    `NumericalRadiusIntegral.commute_realPart_imaginaryPart_of_isStarNormal`,
    `NumericalRadiusIntegral.realPart_sq_add_imaginaryPart_sq_of_isStarNormal`.
  - `NumericalRadiusIntegral.im_inner_self_eq_zero_of_isSelfAdjoint`,
    `NumericalRadiusIntegral.ofReal_re_inner_self_of_isSelfAdjoint`,
    `NumericalRadiusIntegral.inner_cartesianPencil_self_eq`,
    `NumericalRadiusIntegral.re_inner_cartesianPencil_self_eq`,
    `NumericalRadiusIntegral.norm_inner_cartesianPencil_self_eq`,
    `NumericalRadiusIntegral.norm_inner_sq_eq_re_realPart_sq_add_re_imaginaryPart_sq`.
- **Vector states and normal ($\sigma$-weakly continuous) states on $\mathbb{B}(\mathbb{H})$**:
  - `NumericalRadiusIntegral.vectorState`, `NumericalRadiusIntegral.vectorStateSpace`,
    `NumericalRadiusIntegral.IsUltraweaklyContinuousFunctional`,
    `NumericalRadiusIntegral.normalStateSpace`.
  - `NumericalRadiusIntegral.vectorState_mem_stateSpace`,
    `NumericalRadiusIntegral.isUltraweaklyContinuousFunctional_vectorState`,
    `NumericalRadiusIntegral.vectorState_mem_normalStateSpace`,
    `NumericalRadiusIntegral.vectorStateSpace_subset_normalStateSpace`,
    `NumericalRadiusIntegral.normalStateSpace_subset_stateSpace`,
    `NumericalRadiusIntegral.vectorStateSpace_eq_empty_of_subsingleton`,
    `NumericalRadiusIntegral.normalStateSpace_eq_empty_of_subsingleton`.
  - `NumericalRadiusIntegral.im_apply_eq_zero_of_mem_stateSpace`,
    `NumericalRadiusIntegral.ofReal_re_apply_of_mem_stateSpace`,
    `NumericalRadiusIntegral.apply_cartesianPencil_of_mem_stateSpace`,
    `NumericalRadiusIntegral.re_apply_cartesianPencil_of_mem_stateSpace`,
    `NumericalRadiusIntegral.norm_apply_cartesianPencil_of_mem_stateSpace`,
    `norm_apply_sq_eq_re_realPart_sq_add_re_imaginaryPart_sq_of_mem_stateSpace`,
    `NumericalRadiusIntegral.norm_apply_le_numericalRadius_of_mem_stateSpace`.
  - `NumericalRadiusIntegral.seriesNormalState`,
    `NumericalRadiusIntegral.summable_seriesNormalState_term`,
    `NumericalRadiusIntegral.seriesNormalState_mem_normalStateSpace`: countable convex combinations
    $\sum_j w_j \langle S u_j, u_j \rangle$ realized via $\ell^2(\mathbb{N}, \mathbb{H})$
    ampliation.

## Source correspondence

- `1__17_.tex`:
  - Section 1, lines 79–95 (Cartesian decomposition and $\|\Re T\|, \|\Im T\| \le \omega(T)$):
    `opNorm_realPart_le_numericalRadius`, `opNorm_imaginaryPart_le_numericalRadius`.
  - Section 1, lines 215–223 & Section 2, lines 947–953, 1107–1142 (vector states $\mathscr{P}$,
    normal states $\mathcal{S}(\mathbb{B}(\mathbb{H}))$, and countable convex series):
    `vectorState`, `vectorStateSpace`, `IsUltraweaklyContinuousFunctional`, `normalStateSpace`,
    `vectorState_mem_normalStateSpace`, `vectorStateSpace_subset_normalStateSpace`,
    `seriesNormalState`, `seriesNormalState_mem_normalStateSpace`.
  - Section 2, Lemma 2.2 (`lem:trig-2n`, `eq:trig-2`, lines 856–938):
    `integral_cos_add_sin_pow_two_mul`, `integral_cos_add_sin_sq`,
    `integral_cos_pi_pow_mul_sin_pi_pow_of_odd`,
    `choose_mul_integral_cos_pi_pow_even_mul_sin_pi_pow_even`.
  - Section 2, proof of Theorem 2.2 & Corollary 2.2 & Remark 2.4 & Corollary 2.3 & Remark 2.5
    (lines 1052–1094, 1260–1286, 1325–1336, 1404–1414, 1468–1479, 1500–1508):
    `cartesianPencil`, `isSelfAdjoint_cartesianPencil`, `continuous_cartesianPencil`,
    `cartesianPencil_eq_realPart_exp_neg_I_smul`, `opNorm_cartesianPencil_le_numericalRadius`,
    `integral_abs_cos_pi`, `integral_abs_cos_add_sin`, `pi_div_two_mul_integral_abs_cos_add_sin`,
    `integral_cos_pi_sq`, `integral_sin_pi_sq`, `integral_cos_pi_mul_sin_pi`,
    `integral_cos_pi_pow_four`, `integral_sin_pi_pow_four`, `integral_cos_pi_sq_mul_sin_pi_sq`,
    `adjoint_mul_self_add_self_mul_adjoint`, `realPart_sq_add_imaginaryPart_sq_eq_half`,
    `commute_realPart_imaginaryPart_of_isStarNormal`,
    `realPart_sq_add_imaginaryPart_sq_of_isStarNormal`.
-/

public section

open scoped ComplexOrder ComplexStarModule ENNReal InnerProduct InnerProductSpace lp

namespace Papers.arxiv_2610_15242.NumericalRadiusIntegral

/-! ### Section 1: Trigonometric Integral Identities on `[0, 1]` -/

private lemma exists_polar_cos_sin (a b : ℝ) :
    ∃ φ : ℝ, ∀ t : ℝ,
      a * Real.cos (Real.pi * t) + b * Real.sin (Real.pi * t) =
        √(a ^ 2 + b ^ 2) * Real.cos (Real.pi * t - φ) := by
  let z : ℂ := ⟨a, b⟩
  refine ⟨z.arg, fun t ↦ ?_⟩
  have hnorm : ‖z‖ = √(a ^ 2 + b ^ 2) := by simp [z, Complex.norm_def, sq]
  have ha : a = √(a ^ 2 + b ^ 2) * Real.cos z.arg := by
    simpa [z, hnorm] using (Complex.norm_mul_cos_arg z).symm
  have hb : b = √(a ^ 2 + b ^ 2) * Real.sin z.arg := by
    simpa [z, hnorm] using (Complex.norm_mul_sin_arg z).symm
  rw [Real.cos_sub]
  linear_combination Real.cos (Real.pi * t) * ha + Real.sin (Real.pi * t) * hb

private lemma integral_periodic_pi_mul_sub {f : ℝ → ℝ} (hf : Function.Periodic f Real.pi)
    (φ : ℝ) :
    ∫ t in (0 : ℝ)..1, f (Real.pi * t - φ) = Real.pi⁻¹ * ∫ s in (0 : ℝ)..Real.pi, f s := by
  have h1 := intervalIntegral.integral_comp_mul_sub (f := f) Real.pi_ne_zero φ (a := 0) (b := 1)
  rw [mul_zero, zero_sub, mul_one, show Real.pi - φ = -φ + Real.pi by ring,
    hf.intervalIntegral_add_eq (-φ) 0, zero_add] at h1
  exact h1

private lemma integral_cos_pow_two_mul_zero_pi (n : ℕ) :
    ∫ s in (0 : ℝ)..Real.pi, Real.cos s ^ (2 * n) =
      Real.pi * ((Nat.choose (2 * n) n : ℝ) / 4 ^ n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hexp : 2 * (n + 1) = 2 * n + 2 := by ring
    rw [hexp, integral_cos_pow, Real.sin_pi, Real.sin_zero, mul_zero, mul_zero, sub_zero, zero_div,
      zero_add, ih]
    have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
    have hcb : (Nat.choose (2 * n + 2) (n + 1) : ℝ) =
        (2 * (2 * (n : ℝ) + 1) * (Nat.choose (2 * n) n : ℝ)) / ((n : ℝ) + 1) := by
      rw [eq_div_iff hn1, mul_comm _ ((n : ℝ) + 1)]
      have hnat := Nat.succ_mul_centralBinom_succ n
      rw [Nat.centralBinom_eq_two_mul_choose, Nat.centralBinom_eq_two_mul_choose, hexp] at hnat
      exact_mod_cast hnat
    rw [hcb, pow_succ, Nat.cast_mul, Nat.cast_ofNat]
    field_simp
    ring

private lemma integral_abs_cos_zero_pi :
    ∫ s in (0 : ℝ)..Real.pi, |Real.cos s| = 2 := by
  have hint1 : IntervalIntegrable (fun s ↦ |Real.cos s|) MeasureTheory.volume 0 (Real.pi / 2) :=
    Real.continuous_cos.abs.intervalIntegrable _ _
  have hint2 : IntervalIntegrable (fun s ↦ |Real.cos s|) MeasureTheory.volume
      (Real.pi / 2) Real.pi :=
    Real.continuous_cos.abs.intervalIntegrable _ _
  rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2]
  have hleft : ∫ s in (0 : ℝ)..(Real.pi / 2), |Real.cos s| = 1 := by
    have hcongr : ∫ s in (0 : ℝ)..(Real.pi / 2), |Real.cos s| =
        ∫ s in (0 : ℝ)..(Real.pi / 2), Real.cos s := by
      refine intervalIntegral.integral_congr fun s hs ↦ abs_of_nonneg ?_
      rw [Set.uIcc_of_le (by positivity)] at hs
      exact Real.cos_nonneg_of_mem_Icc ⟨by linarith [hs.1, Real.pi_pos], hs.2⟩
    rw [hcongr, integral_cos, Real.sin_pi_div_two, Real.sin_zero, sub_zero]
  have hright : ∫ s in (Real.pi / 2)..Real.pi, |Real.cos s| = 1 := by
    have hcongr : ∫ s in (Real.pi / 2)..Real.pi, |Real.cos s| =
        ∫ s in (Real.pi / 2)..Real.pi, -Real.cos s := by
      refine intervalIntegral.integral_congr fun s hs ↦ abs_of_nonpos ?_
      rw [Set.uIcc_of_le (by linarith [Real.pi_pos])] at hs
      exact Real.cos_nonpos_of_pi_div_two_le_of_le hs.1 (by linarith [hs.2, Real.pi_pos])
    rw [hcongr, intervalIntegral.integral_neg, integral_cos, Real.sin_pi, Real.sin_pi_div_two]
    ring
  linarith

/-- Even-power trigonometric integral identity on `[0, 1]`: for every `n : ℕ` and all `a, b : ℝ`,
the integral of `(a * cos(π t) + b * sin(π t)) ^ (2 * n)` equals
`(choose (2 * n) n / 4 ^ n) * (a ^ 2 + b ^ 2) ^ n`. -/
theorem integral_cos_add_sin_pow_two_mul (n : ℕ) (a b : ℝ) :
    ∫ t in (0 : ℝ)..1,
      (a * Real.cos (Real.pi * t) + b * Real.sin (Real.pi * t)) ^ (2 * n) =
        ((Nat.choose (2 * n) n : ℝ) / 4 ^ n) * (a ^ 2 + b ^ 2) ^ n := by
  obtain ⟨φ, hφ⟩ := exists_polar_cos_sin a b
  have hper : Function.Periodic (fun s : ℝ ↦ Real.cos s ^ (2 * n)) Real.pi := fun s ↦ by
    dsimp only
    rw [Real.cos_add_pi, pow_mul, pow_mul, neg_sq]
  have hpow : √(a ^ 2 + b ^ 2) ^ (2 * n) = (a ^ 2 + b ^ 2) ^ n := by
    rw [pow_mul, Real.sq_sqrt (by positivity)]
  calc
    ∫ t in (0 : ℝ)..1, (a * Real.cos (Real.pi * t) + b * Real.sin (Real.pi * t)) ^ (2 * n)
      = ∫ t in (0 : ℝ)..1, √(a ^ 2 + b ^ 2) ^ (2 * n) * Real.cos (Real.pi * t - φ) ^ (2 * n) := by
          refine intervalIntegral.integral_congr fun t _ ↦ ?_
          rw [hφ t, mul_pow]
    _ = (a ^ 2 + b ^ 2) ^ n * ∫ t in (0 : ℝ)..1, Real.cos (Real.pi * t - φ) ^ (2 * n) := by
          rw [intervalIntegral.integral_const_mul, hpow]
    _ = (a ^ 2 + b ^ 2) ^ n *
          (Real.pi⁻¹ * (Real.pi * ((Nat.choose (2 * n) n : ℝ) / 4 ^ n))) := by
          rw [integral_periodic_pi_mul_sub hper φ, integral_cos_pow_two_mul_zero_pi]
    _ = ((Nat.choose (2 * n) n : ℝ) / 4 ^ n) * (a ^ 2 + b ^ 2) ^ n := by
          rw [inv_mul_cancel_left₀ Real.pi_ne_zero, mul_comm]

/-- Quadratic trigonometric integral identity on `[0, 1]`:
`∫ t in 0..1, (a * cos(π t) + b * sin(π t)) ^ 2 = (a ^ 2 + b ^ 2) / 2`. -/
theorem integral_cos_add_sin_sq (a b : ℝ) :
    ∫ t in (0 : ℝ)..1, (a * Real.cos (Real.pi * t) + b * Real.sin (Real.pi * t)) ^ 2 =
      (a ^ 2 + b ^ 2) / 2 := by
  have h := integral_cos_add_sin_pow_two_mul 1 a b
  have hc : Nat.choose (2 * 1) 1 = 2 := by decide
  rw [hc] at h
  norm_num at h
  linarith

/-- First-order absolute cosine integral on `[0, 1]`: `∫ t in 0..1, |cos(π t)| = 2 / π`. -/
theorem integral_abs_cos_pi :
    ∫ t in (0 : ℝ)..1, |Real.cos (Real.pi * t)| = 2 / Real.pi := by
  have hper : Function.Periodic (fun s : ℝ ↦ |Real.cos s|) Real.pi := fun s ↦ by
    dsimp only
    rw [Real.cos_add_pi, abs_neg]
  have h := integral_periodic_pi_mul_sub hper 0
  simp only [sub_zero, integral_abs_cos_zero_pi] at h
  rw [h, div_eq_inv_mul]

/-- First-order $L^1$ trigonometric integral identity on `[0, 1]`:
`∫ t in 0..1, |a * cos(π t) + b * sin(π t)| = (2 / π) * √(a ^ 2 + b ^ 2)`. -/
theorem integral_abs_cos_add_sin (a b : ℝ) :
    ∫ t in (0 : ℝ)..1, |a * Real.cos (Real.pi * t) + b * Real.sin (Real.pi * t)| =
      (2 / Real.pi) * √(a ^ 2 + b ^ 2) := by
  obtain ⟨φ, hφ⟩ := exists_polar_cos_sin a b
  have hper : Function.Periodic (fun s : ℝ ↦ |Real.cos s|) Real.pi := fun s ↦ by
    dsimp only
    rw [Real.cos_add_pi, abs_neg]
  calc
    ∫ t in (0 : ℝ)..1, |a * Real.cos (Real.pi * t) + b * Real.sin (Real.pi * t)|
      = ∫ t in (0 : ℝ)..1, √(a ^ 2 + b ^ 2) * |Real.cos (Real.pi * t - φ)| := by
          refine intervalIntegral.integral_congr fun t _ ↦ ?_
          rw [hφ t, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
    _ = √(a ^ 2 + b ^ 2) * (Real.pi⁻¹ * 2) := by
          rw [intervalIntegral.integral_const_mul, integral_periodic_pi_mul_sub hper φ,
            integral_abs_cos_zero_pi]
    _ = (2 / Real.pi) * √(a ^ 2 + b ^ 2) := by ring

/-- Normalized $L^1$ trigonometric identity
`(π / 2) * ∫_0^1 |a cos(π t) + b sin(π t)| dt = √(a ^ 2 + b ^ 2)`. -/
theorem pi_div_two_mul_integral_abs_cos_add_sin (a b : ℝ) :
    (Real.pi / 2) *
        ∫ t in (0 : ℝ)..1, |a * Real.cos (Real.pi * t) + b * Real.sin (Real.pi * t)| =
      √(a ^ 2 + b ^ 2) := by
  rw [integral_abs_cos_add_sin, ← mul_assoc, div_mul_div_cancel₀' Real.pi_ne_zero,
    div_self two_ne_zero, one_mul]

/-- Scalar cosine-squared moment on `[0, 1]`: `∫ t in 0..1, cos(π t) ^ 2 = 1 / 2`. -/
theorem integral_cos_pi_sq : ∫ t in (0 : ℝ)..1, Real.cos (Real.pi * t) ^ 2 = 1 / 2 := by
  simpa using integral_cos_add_sin_sq 1 0

/-- Scalar sine-squared moment on `[0, 1]`: `∫ t in 0..1, sin(π t) ^ 2 = 1 / 2`. -/
theorem integral_sin_pi_sq : ∫ t in (0 : ℝ)..1, Real.sin (Real.pi * t) ^ 2 = 1 / 2 := by
  simpa using integral_cos_add_sin_sq 0 1

/-- Reflection vanishing of mixed trigonometric moments `∫_0^1 cos(π t) ^ p * sin(π t) ^ q dt`
whenever `p` is odd. -/
theorem integral_cos_pi_pow_mul_sin_pi_pow_of_odd {p q : ℕ} (hp : Odd p) :
    ∫ t in (0 : ℝ)..1, Real.cos (Real.pi * t) ^ p * Real.sin (Real.pi * t) ^ q = 0 := by
  have hsub := intervalIntegral.integral_comp_sub_left
    (fun t : ℝ ↦ Real.cos (Real.pi * t) ^ p * Real.sin (Real.pi * t) ^ q) (1 : ℝ) (a := 0) (b := 1)
  rw [sub_self, sub_zero] at hsub
  have hneg : ∫ t in (0 : ℝ)..1,
      Real.cos (Real.pi * (1 - t)) ^ p * Real.sin (Real.pi * (1 - t)) ^ q =
        -∫ t in (0 : ℝ)..1, Real.cos (Real.pi * t) ^ p * Real.sin (Real.pi * t) ^ q := by
    rw [← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    rw [show Real.pi * (1 - t) = Real.pi - Real.pi * t by ring, Real.cos_pi_sub, Real.sin_pi_sub,
      hp.neg_pow, neg_mul]
  linarith

/-- Orthogonality of `cos(π t)` and `sin(π t)` on `[0, 1]`:
`∫ t in 0..1, cos(π t) * sin(π t) = 0`. -/
theorem integral_cos_pi_mul_sin_pi :
    ∫ t in (0 : ℝ)..1, Real.cos (Real.pi * t) * Real.sin (Real.pi * t) = 0 := by
  simpa using integral_cos_pi_pow_mul_sin_pi_pow_of_odd (p := 1) (q := 1) odd_one

/-- Fourth-power cosine moment on `[0, 1]`: `∫ t in 0..1, cos(π t) ^ 4 = 3 / 8`. -/
theorem integral_cos_pi_pow_four : ∫ t in (0 : ℝ)..1, Real.cos (Real.pi * t) ^ 4 = 3 / 8 := by
  have h := integral_cos_add_sin_pow_two_mul 2 1 0
  have hc : Nat.choose (2 * 2) 2 = 6 := by decide
  rw [hc] at h
  norm_num at h
  exact h

/-- Fourth-power sine moment on `[0, 1]`: `∫ t in 0..1, sin(π t) ^ 4 = 3 / 8`. -/
theorem integral_sin_pi_pow_four : ∫ t in (0 : ℝ)..1, Real.sin (Real.pi * t) ^ 4 = 3 / 8 := by
  have h := integral_cos_add_sin_pow_two_mul 2 0 1
  have hc : Nat.choose (2 * 2) 2 = 6 := by decide
  rw [hc] at h
  norm_num at h
  exact h

/-- Even-degree trigonometric moment identity extracted from the polynomial identity in `b`:
`(choose (2 * n) (2 * q) : ℝ) * ∫_0^1 cos(π t) ^ (2 * n - 2 * q) * sin(π t) ^ (2 * q) dt`
equals `((choose (2 * n) n : ℝ) / 4 ^ n) * (choose n q : ℝ)`. -/
theorem choose_mul_integral_cos_pi_pow_even_mul_sin_pi_pow_even (n : ℕ) {q : ℕ} (hq : q ≤ n) :
    (Nat.choose (2 * n) (2 * q) : ℝ) *
        ∫ t in (0 : ℝ)..1,
          Real.cos (Real.pi * t) ^ (2 * n - 2 * q) * Real.sin (Real.pi * t) ^ (2 * q) =
      ((Nat.choose (2 * n) n : ℝ) / 4 ^ n) * (Nat.choose n q : ℝ) := by
  let c : ℕ → ℝ := fun k ↦
    (Nat.choose (2 * n) k : ℝ) *
      ∫ t in (0 : ℝ)..1, Real.cos (Real.pi * t) ^ (2 * n - k) * Real.sin (Real.pi * t) ^ k
  let P : Polynomial ℝ :=
    ∑ k ∈ Finset.range (2 * n + 1), Polynomial.C (c k) * Polynomial.X ^ k
  let Q : Polynomial ℝ :=
    ∑ j ∈ Finset.range (n + 1),
      Polynomial.C (((Nat.choose (2 * n) n : ℝ) / 4 ^ n) * (Nat.choose n j : ℝ)) *
        Polynomial.X ^ (2 * j)
  have hPQ : P = Q := Polynomial.funext fun b ↦ by
    have hlhs : P.eval b =
        ∫ t in (0 : ℝ)..1, (Real.cos (Real.pi * t) + b * Real.sin (Real.pi * t)) ^ (2 * n) := by
      have hexp : ∀ t : ℝ, (Real.cos (Real.pi * t) + b * Real.sin (Real.pi * t)) ^ (2 * n) =
          ∑ k ∈ Finset.range (2 * n + 1),
            ((Nat.choose (2 * n) k : ℝ) * b ^ k) *
              (Real.cos (Real.pi * t) ^ (2 * n - k) * Real.sin (Real.pi * t) ^ k) := fun t ↦ by
        rw [add_comm, add_pow]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [mul_pow]; ring
      simp_rw [hexp]
      rw [intervalIntegral.integral_finsetSum]
      · simp only [P, c, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_pow, Polynomial.eval_X, intervalIntegral.integral_const_mul]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        ring
      · intro k _
        exact Continuous.intervalIntegrable (by fun_prop) 0 1
    have hrhs : Q.eval b = ((Nat.choose (2 * n) n : ℝ) / 4 ^ n) * (1 + b ^ 2) ^ n := by
      rw [add_comm 1 (b ^ 2), add_pow, Finset.mul_sum]
      simp only [Q, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_X, one_pow, mul_one, ← pow_mul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    rw [hlhs, hrhs]
    simpa [one_mul, one_pow] using integral_cos_add_sin_pow_two_mul n 1 b
  have hcoeff := congrArg (fun p : Polynomial ℝ ↦ p.coeff (2 * q)) hPQ
  have hPcoeff : P.coeff (2 * q) = c (2 * q) := by
    simp only [P, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_range]
    exact ite_eq_left_iff.mpr fun h ↦ absurd (by omega) h
  have hQcoeff : Q.coeff (2 * q) =
      ((Nat.choose (2 * n) n : ℝ) / 4 ^ n) * (Nat.choose n q : ℝ) := by
    simp only [Q, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      mul_ite, mul_one, mul_zero]
    have hkey : ∀ j : ℕ, (2 * q = 2 * j) ↔ j = q := fun j ↦ by omega
    simp_rw [hkey]
    rw [Finset.sum_ite_eq', ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_range.mpr (by omega)) h]
  simpa [c, hPcoeff, hQcoeff] using hcoeff

/-- Mixed fourth-order moment on `[0, 1]`:
`∫ t in 0..1, cos(π t) ^ 2 * sin(π t) ^ 2 = 1 / 8`. -/
theorem integral_cos_pi_sq_mul_sin_pi_sq :
    ∫ t in (0 : ℝ)..1, Real.cos (Real.pi * t) ^ 2 * Real.sin (Real.pi * t) ^ 2 = 1 / 8 := by
  have h := choose_mul_integral_cos_pi_pow_even_mul_sin_pi_pow_even 2 (q := 1) (by omega)
  have hc1 : Nat.choose (2 * 2) (2 * 1) = 6 := by decide
  have hc2 : Nat.choose 2 1 = 2 := by decide
  rw [hc1, hc2] at h
  norm_num at h
  linarith

/-! ### Section 2: Cartesian Decomposition and the Self-Adjoint Pencil `cartesianPencil` -/

section CartesianPencil

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The self-adjoint Cartesian operator pencil
`R(t) = cos(π t) • ℜ T + sin(π t) • ℑ T` associated with `T : H →L[ℂ] H`. -/
noncomputable def cartesianPencil (T : H →L[ℂ] H) (t : ℝ) : H →L[ℂ] H :=
  Real.cos (Real.pi * t) • (ℜ T : H →L[ℂ] H) + Real.sin (Real.pi * t) • (ℑ T : H →L[ℂ] H)

theorem cartesianPencil_def (T : H →L[ℂ] H) (t : ℝ) :
    cartesianPencil T t =
      Real.cos (Real.pi * t) • (ℜ T : H →L[ℂ] H) +
        Real.sin (Real.pi * t) • (ℑ T : H →L[ℂ] H) := by rfl

@[simp, grind =]
theorem cartesianPencil_apply (T : H →L[ℂ] H) (t : ℝ) (x : H) :
    cartesianPencil T t x =
      Real.cos (Real.pi * t) • (ℜ T : H →L[ℂ] H) x +
        Real.sin (Real.pi * t) • (ℑ T : H →L[ℂ] H) x := by rfl

@[simp]
theorem cartesianPencil_zero (T : H →L[ℂ] H) :
    cartesianPencil T 0 = (ℜ T : H →L[ℂ] H) := by
  simp [cartesianPencil_def]

/-- At `t = 1 / 2`, the Cartesian pencil `cartesianPencil T (1 / 2)` equals `ℑ T`. -/
theorem cartesianPencil_half (T : H →L[ℂ] H) :
    cartesianPencil T (1 / 2) = (ℑ T : H →L[ℂ] H) := by
  rw [cartesianPencil_def, show Real.pi * (1 / 2 : ℝ) = Real.pi / 2 by ring,
    Real.cos_pi_div_two, Real.sin_pi_div_two, zero_smul, one_smul, zero_add]

@[simp]
theorem cartesianPencil_zero_op (t : ℝ) :
    cartesianPencil (0 : H →L[ℂ] H) t = 0 := by
  simp [cartesianPencil_def]

@[simp]
theorem cartesianPencil_one_op (t : ℝ) :
    cartesianPencil (1 : H →L[ℂ] H) t = Real.cos (Real.pi * t) • (1 : H →L[ℂ] H) := by
  have hsa : IsSelfAdjoint (1 : H →L[ℂ] H) := IsSelfAdjoint.one (H →L[ℂ] H)
  rw [cartesianPencil_def, hsa.coe_realPart, hsa.imaginaryPart, ZeroMemClass.coe_zero, smul_zero,
    add_zero]

/-- For every `t : ℝ`, the Cartesian pencil operator `cartesianPencil T t` is self-adjoint. -/
theorem isSelfAdjoint_cartesianPencil (T : H →L[ℂ] H) (t : ℝ) :
    IsSelfAdjoint (cartesianPencil T t) := by
  rw [cartesianPencil_def]
  change star (Real.cos (Real.pi * t) • (ℜ T : H →L[ℂ] H) +
    Real.sin (Real.pi * t) • (ℑ T : H →L[ℂ] H)) = _
  simp only [star_add, ← Complex.coe_smul, star_smul, Complex.star_def, Complex.conj_ofReal,
    (ℜ T).prop.star_eq, (ℑ T).prop.star_eq]

/-- Continuity of the operator-valued curve `t ↦ cartesianPencil T t` in the operator norm. -/
@[fun_prop]
theorem continuous_cartesianPencil (T : H →L[ℂ] H) : Continuous (cartesianPencil T) := by
  unfold cartesianPencil
  fun_prop

/-- Phase-rotated real-part representation `cartesianPencil T t = ℜ (exp(-I * (π * t)) • T)`. -/
theorem cartesianPencil_eq_realPart_exp_neg_I_smul (T : H →L[ℂ] H) (t : ℝ) :
    cartesianPencil T t = (ℜ (Complex.exp (-Complex.I * (Real.pi * t)) • T) : H →L[ℂ] H) := by
  set z : ℂ := Complex.exp (-Complex.I * (Real.pi * t))
  have hz_arg : -Complex.I * (Real.pi * t : ℂ) = (-(Real.pi * t) : ℝ) * Complex.I := by
    push_cast; ring
  have hexp : z = (Real.cos (Real.pi * t) : ℂ) - (Real.sin (Real.pi * t) : ℂ) * Complex.I := by
    rw [show z = Complex.exp ((-(Real.pi * t) : ℝ) * Complex.I) by rw [← hz_arg],
      Complex.exp_ofReal_mul_I, Real.cos_neg, Real.sin_neg, Complex.ofReal_neg]
    ring
  have hre : z.re = Real.cos (Real.pi * t) := by
    rw [hexp, Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im]
    ring
  have him : z.im = -Real.sin (Real.pi * t) := by
    rw [hexp, Complex.sub_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im]
    ring
  have hval := congrArg Subtype.val (realPart_smul z T)
  change (ℜ (z • T) : H →L[ℂ] H) = z.re • (ℜ T : H →L[ℂ] H) - z.im • (ℑ T : H →L[ℂ] H) at hval
  rw [hval, hre, him, neg_smul, sub_neg_eq_add, cartesianPencil_def]

/-- The operator norm of the real part `ℜ T` is bounded above by `T.numericalRadius`. -/
theorem opNorm_realPart_le_numericalRadius (T : H →L[ℂ] H) :
    ‖(ℜ T : H →L[ℂ] H)‖ ≤ T.numericalRadius := by
  rw [← (ℜ T).prop.numericalRadius_eq_opNorm, realPart_apply_coe,
    ContinuousLinearMap.star_eq_adjoint, ← Complex.coe_smul,
    ContinuousLinearMap.numericalRadius_smul]
  have hadd : (T + (T†)).numericalRadius ≤ 2 * T.numericalRadius := by
    linarith [T.numericalRadius_add_le (T†), T.numericalRadius_adjoint]
  have hn : ‖((2⁻¹ : ℝ) : ℂ)‖ = (2 : ℝ)⁻¹ := by norm_num
  rw [hn]
  linarith

/-- The operator norm of the imaginary part `ℑ T` is bounded above by `T.numericalRadius`. -/
theorem opNorm_imaginaryPart_le_numericalRadius (T : H →L[ℂ] H) :
    ‖(ℑ T : H →L[ℂ] H)‖ ≤ T.numericalRadius := by
  have hI : (ℑ T : H →L[ℂ] H) = -(ℜ (Complex.I • T) : H →L[ℂ] H) := by
    have h := congrArg Subtype.val (realPart_I_smul T)
    change (ℜ (Complex.I • T) : H →L[ℂ] H) = -(ℑ T : H →L[ℂ] H) at h
    rw [h, neg_neg]
  rw [hI, norm_neg]
  exact (opNorm_realPart_le_numericalRadius (Complex.I • T)).trans_eq (by
    rw [ContinuousLinearMap.numericalRadius_smul, Complex.norm_I, one_mul])

/-- Pointwise operator-norm bound `‖cartesianPencil T t‖ ≤ T.numericalRadius` for every `t : ℝ`. -/
theorem opNorm_cartesianPencil_le_numericalRadius (T : H →L[ℂ] H) (t : ℝ) :
    ‖cartesianPencil T t‖ ≤ T.numericalRadius := by
  rw [cartesianPencil_eq_realPart_exp_neg_I_smul]
  refine (opNorm_realPart_le_numericalRadius _).trans_eq ?_
  have hnorm : ‖Complex.exp (-Complex.I * (Real.pi * t))‖ = 1 := by
    rw [show -Complex.I * (Real.pi * t : ℂ) = (-(Real.pi * t) : ℝ) * Complex.I by push_cast; ring]
    exact Complex.norm_exp_ofReal_mul_I _
  rw [ContinuousLinearMap.numericalRadius_smul, hnorm, one_mul]

/-- Cartesian sum-of-squares identity `T† * T + T * T† = 2 • ((ℜ T) ^ 2 + (ℑ T) ^ 2)`. -/
theorem adjoint_mul_self_add_self_mul_adjoint (T : H →L[ℂ] H) :
    T† * T + T * T† = (2 : ℝ) • ((ℜ T : H →L[ℂ] H) ^ 2 + (ℑ T : H →L[ℂ] H) ^ 2) := by
  set A : H →L[ℂ] H := (ℜ T : H →L[ℂ] H)
  set B : H →L[ℂ] H := (ℑ T : H →L[ℂ] H)
  have hT : T = A + Complex.I • B := (realPart_add_I_smul_imaginaryPart T).symm
  have hTs : T† = A - Complex.I • B := by
    rw [← ContinuousLinearMap.star_eq_adjoint, hT, star_add, star_smul, (ℜ T).prop.star_eq,
      (ℑ T).prop.star_eq, Complex.star_def, Complex.conj_I, neg_smul, sub_eq_add_neg]
  rw [hTs, hT]
  simp only [add_mul, mul_add, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, smul_add,
    smul_sub, smul_smul, Complex.I_mul_I, neg_one_smul, sub_neg_eq_add, sq]
  rw [← Nat.cast_two, Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul, two_nsmul, two_nsmul]
  abel

/-- Equivalent Cartesian identity `(ℜ T) ^ 2 + (ℑ T) ^ 2 = (1 / 2 : ℝ) • (T† * T + T * T†)`. -/
theorem realPart_sq_add_imaginaryPart_sq_eq_half (T : H →L[ℂ] H) :
    (ℜ T : H →L[ℂ] H) ^ 2 + (ℑ T : H →L[ℂ] H) ^ 2 = (1 / 2 : ℝ) • (T† * T + T * T†) := by
  rw [adjoint_mul_self_add_self_mul_adjoint, smul_smul]
  norm_num

/-- The real and imaginary parts of a normal operator commute. -/
theorem commute_realPart_imaginaryPart_of_isStarNormal (T : H →L[ℂ] H) [hT : IsStarNormal T] :
    Commute (ℜ T : H →L[ℂ] H) (ℑ T : H →L[ℂ] H) := by
  rw [realPart_apply_coe, imaginaryPart_apply_coe]
  have hc1 : Commute T (star T) := hT.star_comm_self.symm
  have hc2 : Commute (T + star T) (T - star T) :=
    ((Commute.refl T).sub_right hc1).add_left (hc1.symm.sub_right (Commute.refl _))
  exact (hc2.smul_right _).smul_right _ |>.smul_left _

/-- For a normal operator `T`, `(ℜ T) ^ 2 + (ℑ T) ^ 2 = T† * T`. -/
theorem realPart_sq_add_imaginaryPart_sq_of_isStarNormal (T : H →L[ℂ] H) [hT : IsStarNormal T] :
    (ℜ T : H →L[ℂ] H) ^ 2 + (ℑ T : H →L[ℂ] H) ^ 2 = T† * T := by
  have hcomm : T * (T†) = T† * T := by
    simpa [ContinuousLinearMap.star_eq_adjoint] using hT.star_comm_self.symm.eq
  rw [realPart_sq_add_imaginaryPart_sq_eq_half, hcomm, ← two_smul ℝ (T† * T), smul_smul]
  norm_num

/-- For any self-adjoint operator `S : H →L[ℂ] H`, the diagonal quadratic form `⟪x, S x⟫_ℂ` has
vanishing imaginary part. -/
theorem im_inner_self_eq_zero_of_isSelfAdjoint {S : H →L[ℂ] H} (hS : IsSelfAdjoint S) (x : H) :
    (⟪x, S x⟫_ℂ).im = 0 := by
  have hconj := inner_conj_symm (𝕜 := ℂ) x (S x)
  rw [hS.isSymmetric.apply_clm x x] at hconj
  exact Complex.conj_eq_iff_im.mp hconj

/-- For any self-adjoint operator `S : H →L[ℂ] H`, `((⟪x, S x⟫_ℂ).re : ℂ) = ⟪x, S x⟫_ℂ`. -/
theorem ofReal_re_inner_self_of_isSelfAdjoint {S : H →L[ℂ] H} (hS : IsSelfAdjoint S) (x : H) :
    ((⟪x, S x⟫_ℂ).re : ℂ) = ⟪x, S x⟫_ℂ := by
  apply Complex.ext
  · simp
  · simp [im_inner_self_eq_zero_of_isSelfAdjoint hS x]

/-- Diagonal quadratic form of the Cartesian pencil `cartesianPencil T t` in terms of the real
quadratic forms of `ℜ T` and `ℑ T`. -/
theorem inner_cartesianPencil_self_eq (T : H →L[ℂ] H) (t : ℝ) (x : H) :
    ⟪x, cartesianPencil T t x⟫_ℂ =
      ((⟪x, (ℜ T : H →L[ℂ] H) x⟫_ℂ).re * Real.cos (Real.pi * t) +
        (⟪x, (ℑ T : H →L[ℂ] H) x⟫_ℂ).re * Real.sin (Real.pi * t) : ℂ) := by
  calc
    ⟪x, cartesianPencil T t x⟫_ℂ
      = (Real.cos (Real.pi * t) : ℂ) * ⟪x, (ℜ T : H →L[ℂ] H) x⟫_ℂ +
          (Real.sin (Real.pi * t) : ℂ) * ⟪x, (ℑ T : H →L[ℂ] H) x⟫_ℂ := by
          rw [cartesianPencil_apply, inner_add_right, ← Complex.coe_smul, ← Complex.coe_smul,
            inner_smul_right, inner_smul_right]
    _ = ((⟪x, (ℜ T : H →L[ℂ] H) x⟫_ℂ).re * Real.cos (Real.pi * t) +
          (⟪x, (ℑ T : H →L[ℂ] H) x⟫_ℂ).re * Real.sin (Real.pi * t) : ℂ) := by
          conv_lhs =>
            rw [← ofReal_re_inner_self_of_isSelfAdjoint (ℜ T).prop x,
              ← ofReal_re_inner_self_of_isSelfAdjoint (ℑ T).prop x]
          ring

/-- Real part of the diagonal quadratic form of `cartesianPencil T t`. -/
theorem re_inner_cartesianPencil_self_eq (T : H →L[ℂ] H) (t : ℝ) (x : H) :
    (⟪x, cartesianPencil T t x⟫_ℂ).re =
      (⟪x, (ℜ T : H →L[ℂ] H) x⟫_ℂ).re * Real.cos (Real.pi * t) +
        (⟪x, (ℑ T : H →L[ℂ] H) x⟫_ℂ).re * Real.sin (Real.pi * t) := by
  rw [inner_cartesianPencil_self_eq, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
    ← Complex.ofReal_add, Complex.ofReal_re]

/-- Norm of the diagonal quadratic form of `cartesianPencil T t`. -/
theorem norm_inner_cartesianPencil_self_eq (T : H →L[ℂ] H) (t : ℝ) (x : H) :
    ‖⟪x, cartesianPencil T t x⟫_ℂ‖ =
      |(⟪x, (ℜ T : H →L[ℂ] H) x⟫_ℂ).re * Real.cos (Real.pi * t) +
        (⟪x, (ℑ T : H →L[ℂ] H) x⟫_ℂ).re * Real.sin (Real.pi * t)| := by
  rw [inner_cartesianPencil_self_eq, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
    ← Complex.ofReal_add, Complex.norm_real, Real.norm_eq_abs]

/-- Pythagorean decomposition of `‖⟪x, T x⟫_ℂ‖ ^ 2` into the squares of the real quadratic forms
of `ℜ T` and `ℑ T`. -/
theorem norm_inner_sq_eq_re_realPart_sq_add_re_imaginaryPart_sq (T : H →L[ℂ] H) (x : H) :
    ‖⟪x, T x⟫_ℂ‖ ^ 2 =
      (⟪x, (ℜ T : H →L[ℂ] H) x⟫_ℂ).re ^ 2 + (⟪x, (ℑ T : H →L[ℂ] H) x⟫_ℂ).re ^ 2 := by
  have hTx : ⟪x, T x⟫_ℂ =
      ((⟪x, (ℜ T : H →L[ℂ] H) x⟫_ℂ).re : ℂ) +
        Complex.I * ((⟪x, (ℑ T : H →L[ℂ] H) x⟫_ℂ).re : ℂ) := by
    conv_lhs => rw [← realPart_add_I_smul_imaginaryPart T]
    rw [add_apply, smul_apply, inner_add_right, inner_smul_right,
      ofReal_re_inner_self_of_isSelfAdjoint (ℜ T).prop x,
      ofReal_re_inner_self_of_isSelfAdjoint (ℑ T).prop x]
  rw [Complex.sq_norm, Complex.normSq_apply, hTx]
  simp [sq]

end CartesianPencil

/-! ### Section 3: Vector States and Normal States on `H →L[ℂ] H` -/

section VectorStates

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The vector functional `S ↦ ⟪x, S x⟫_ℂ` on `H →L[ℂ] H` viewed as an element of the weak-* dual
`WeakDual ℂ (H →L[ℂ] H)` (a vector state when `‖x‖ = 1`). -/
noncomputable def vectorState (x : H) : WeakDual ℂ (H →L[ℂ] H) :=
  StrongDual.toWeakDual <|
    LinearMap.mkContinuous (ContinuousLinearMap.innerPositiveLinearMap ℂ x).toLinearMap
      (‖x‖ ^ 2) (ContinuousLinearMap.norm_innerPositiveLinearMap_apply_le x)

theorem vectorState_def (x : H) :
    vectorState x =
      StrongDual.toWeakDual
        (LinearMap.mkContinuous (ContinuousLinearMap.innerPositiveLinearMap ℂ x).toLinearMap
          (‖x‖ ^ 2) (ContinuousLinearMap.norm_innerPositiveLinearMap_apply_le x)) := by rfl

@[simp, grind =]
theorem vectorState_apply (x : H) (S : H →L[ℂ] H) :
    vectorState x S = ⟪x, S x⟫_ℂ := by
  simp [vectorState_def]

variable (H) in
/-- The set $\mathscr{P}$ of all vector states on `H →L[ℂ] H`, defined as the image of the unit
sphere `Metric.sphere (0 : H) 1` under `vectorState`. -/
noncomputable def vectorStateSpace : Set (WeakDual ℂ (H →L[ℂ] H)) :=
  vectorState '' Metric.sphere (0 : H) 1

variable (H) in
theorem vectorStateSpace_def :
    vectorStateSpace H = vectorState '' Metric.sphere (0 : H) 1 := by rfl

@[simp, grind =]
theorem mem_vectorStateSpace_iff {φ : WeakDual ℂ (H →L[ℂ] H)} :
    φ ∈ vectorStateSpace H ↔ ∃ x : H, ‖x‖ = 1 ∧ vectorState x = φ := by
  simp [vectorStateSpace_def]

/-- A functional `φ : WeakDual ℂ (H →L[ℂ] H)` is *ultraweakly ($\sigma$-weakly) continuous* if
`A ↦ φ A.toCLM` is continuous on `TauCeti.ContinuousLinearMapUltraweak ℂ H H`. -/
def IsUltraweaklyContinuousFunctional (φ : WeakDual ℂ (H →L[ℂ] H)) : Prop :=
  Continuous fun A : TauCeti.ContinuousLinearMapUltraweak ℂ H H ↦ φ A.toCLM

theorem isUltraweaklyContinuousFunctional_def (φ : WeakDual ℂ (H →L[ℂ] H)) :
    IsUltraweaklyContinuousFunctional φ ↔
      Continuous fun A : TauCeti.ContinuousLinearMapUltraweak ℂ H H ↦ φ A.toCLM := by rfl

@[simp, grind =]
theorem isUltraweaklyContinuousFunctional_iff (φ : WeakDual ℂ (H →L[ℂ] H)) :
    IsUltraweaklyContinuousFunctional φ ↔
      Continuous fun A : TauCeti.ContinuousLinearMapUltraweak ℂ H H ↦ φ A.toCLM := by rfl

/-- Every vector functional `vectorState x` is ultraweakly ($\sigma$-weakly) continuous. -/
theorem isUltraweaklyContinuousFunctional_vectorState (x : H) :
    IsUltraweaklyContinuousFunctional (vectorState x) := by
  classical
  rw [isUltraweaklyContinuousFunctional_iff]
  refine (TauCeti.ContinuousLinearMapUltraweak.continuous_inner_ampliation_apply
    (lp.single 2 0 x) (lp.single 2 0 x)).congr fun A ↦ ?_
  simp [lp.inner_single_left]

/-- On a subsingleton space `H`, the vector state space `vectorStateSpace H` is empty. -/
@[simp]
theorem vectorStateSpace_eq_empty_of_subsingleton [Subsingleton H] :
    vectorStateSpace H = ∅ := by
  ext φ
  simp only [mem_vectorStateSpace_iff, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
  exact fun x hx ↦ absurd hx (by rw [Subsingleton.elim x 0, norm_zero]; exact zero_ne_one)

private lemma memℓp_sqrt_smul (u : ℕ → H) (w : ℕ → ℝ) (hu : ∀ j, ‖u j‖ = 1)
    (hw_nonneg : ∀ j, 0 ≤ w j) (hw_sum : Summable w) :
    Memℓp (fun j ↦ √(w j) • u j) 2 := by
  rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
  refine hw_sum.congr fun j ↦ ?_
  rw [ENNReal.toReal_ofNat, Real.rpow_two, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _), hu j, mul_one, Real.sq_sqrt (hw_nonneg j)]

private noncomputable def seriesWeightVec (u : ℕ → H) (w : ℕ → ℝ) (hu : ∀ j, ‖u j‖ = 1)
    (hw_nonneg : ∀ j, 0 ≤ w j) (hw_sum : Summable w) : ℓ²(ℕ, H) :=
  ⟨fun j ↦ √(w j) • u j, memℓp_sqrt_smul u w hu hw_nonneg hw_sum⟩

/-- Countable convex combination of unit-vector functionals `S ↦ ∑' j, w j * ⟪u j, S (u j)⟫_ℂ`,
constructed via the ampliation `lp.ampliation ℕ 2` at `ξ_j = √(w_j) • u_j` in `ℓ²(ℕ, H)`. -/
noncomputable def seriesNormalState (u : ℕ → H) (w : ℕ → ℝ) (hu : ∀ j, ‖u j‖ = 1)
    (hw_nonneg : ∀ j, 0 ≤ w j) (hw_sum : Summable w) : WeakDual ℂ (H →L[ℂ] H) :=
  StrongDual.toWeakDual <|
    (WeakDual.toStrongDual (vectorState (seriesWeightVec u w hu hw_nonneg hw_sum))).comp
      (lp.ampliation ℕ 2)

/-- Absolute summability of the series `∑' j, (w j : ℂ) * ⟪u j, S (u j)⟫_ℂ` defining
`seriesNormalState`. -/
theorem summable_seriesNormalState_term (u : ℕ → H) (w : ℕ → ℝ) (hu : ∀ j, ‖u j‖ = 1)
    (hw_nonneg : ∀ j, 0 ≤ w j) (hw_sum : Summable w) (S : H →L[ℂ] H) :
    Summable fun j ↦ (w j : ℂ) * ⟪u j, S (u j)⟫_ℂ := by
  refine Summable.of_norm_bounded (hw_sum.mul_right ‖S‖) fun j ↦ ?_
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hw_nonneg j)]
  refine mul_le_mul_of_nonneg_left ?_ (hw_nonneg j)
  exact (norm_inner_le_norm (u j) (S (u j))).trans (by simpa [hu j] using S.le_opNorm (u j))

@[simp, grind =]
theorem seriesNormalState_apply (u : ℕ → H) (w : ℕ → ℝ) (hu : ∀ j, ‖u j‖ = 1)
    (hw_nonneg : ∀ j, 0 ≤ w j) (hw_sum : Summable w) (S : H →L[ℂ] H) :
    seriesNormalState u w hu hw_nonneg hw_sum S = ∑' j, (w j : ℂ) * ⟪u j, S (u j)⟫_ℂ := by
  simp only [seriesNormalState, StrongDual.toWeakDual_apply, ContinuousLinearMap.comp_apply,
    WeakDual.toStrongDual_apply, vectorState_apply, lp.inner_ampliation_apply]
  refine tsum_congr fun j ↦ ?_
  change ⟪√(w j) • u j, S (√(w j) • u j)⟫_ℂ = _
  rw [← Complex.coe_smul, map_smul, inner_smul_left, inner_smul_right, Complex.conj_ofReal,
    ← mul_assoc, ← Complex.ofReal_mul, ← sq, Real.sq_sqrt (hw_nonneg j)]

end VectorStates

section NormalStates

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

variable (H) in
/-- The set $\mathcal{S}(\mathbb{B}(\mathbb{H}))$ of all *normal states* on `H →L[ℂ] H`: states in
`TauCeti.stateSpace (H →L[ℂ] H)` that are ultraweakly ($\sigma$-weakly) continuous. -/
def normalStateSpace : Set (WeakDual ℂ (H →L[ℂ] H)) :=
  {φ ∈ TauCeti.stateSpace (H →L[ℂ] H) | IsUltraweaklyContinuousFunctional φ}

variable (H) in
theorem normalStateSpace_def :
    normalStateSpace H =
      {φ ∈ TauCeti.stateSpace (H →L[ℂ] H) | IsUltraweaklyContinuousFunctional φ} := by rfl

@[simp, grind =]
theorem mem_normalStateSpace_iff {φ : WeakDual ℂ (H →L[ℂ] H)} :
    φ ∈ normalStateSpace H ↔
      φ ∈ TauCeti.stateSpace (H →L[ℂ] H) ∧ IsUltraweaklyContinuousFunctional φ := by rfl

/-- Every unit vector `x : H` (`‖x‖ = 1`) defines a C⋆-algebra state `vectorState x`. -/
theorem vectorState_mem_stateSpace {x : H} (hx : ‖x‖ = 1) :
    vectorState x ∈ TauCeti.stateSpace (H →L[ℂ] H) := by
  refine TauCeti.mem_stateSpace_iff_map_one.mpr ⟨fun a ha ↦ ?_, ?_⟩
  · simpa using (ContinuousLinearMap.innerPositiveLinearMap ℂ x).map_nonneg ha
  · simp [vectorState_apply, inner_self_eq_norm_sq_to_K, hx]

/-- Every unit vector `x : H` (`‖x‖ = 1`) defines a normal state
`vectorState x ∈ normalStateSpace H`. -/
theorem vectorState_mem_normalStateSpace {x : H} (hx : ‖x‖ = 1) :
    vectorState x ∈ normalStateSpace H :=
  ⟨vectorState_mem_stateSpace hx, isUltraweaklyContinuousFunctional_vectorState x⟩

/-- Every vector state on `H →L[ℂ] H` is a normal state:
`vectorStateSpace H ⊆ normalStateSpace H`. -/
theorem vectorStateSpace_subset_normalStateSpace :
    vectorStateSpace H ⊆ normalStateSpace H := by
  rintro _ ⟨x, hx, rfl⟩
  exact vectorState_mem_normalStateSpace (by simpa using hx)

/-- Every normal state on `H →L[ℂ] H` lies in `TauCeti.stateSpace (H →L[ℂ] H)`. -/
theorem normalStateSpace_subset_stateSpace :
    normalStateSpace H ⊆ TauCeti.stateSpace (H →L[ℂ] H) :=
  fun _ hφ ↦ hφ.1

/-- On a subsingleton Hilbert space `H`, `normalStateSpace H` is empty because `0 ≠ 1` in `ℝ`. -/
@[simp]
theorem normalStateSpace_eq_empty_of_subsingleton [Subsingleton H] :
    normalStateSpace H = ∅ := by
  ext φ
  simp only [mem_normalStateSpace_iff, Set.mem_empty_iff_false, iff_false, not_and]
  intro hφ
  have hnorm := TauCeti.norm_toStrongDual_of_mem_stateSpace hφ
  have hzero : WeakDual.toStrongDual φ = 0 := by
    ext S
    rw [Subsingleton.elim S 0, map_zero, zero_apply]
  rw [hzero, norm_zero] at hnorm
  exact absurd hnorm zero_ne_one

/-- Every state `φ ∈ TauCeti.stateSpace (H →L[ℂ] H)` takes real values on self-adjoint operators. -/
theorem im_apply_eq_zero_of_mem_stateSpace {φ : WeakDual ℂ (H →L[ℂ] H)}
    (hφ : φ ∈ TauCeti.stateSpace (H →L[ℂ] H)) {S : H →L[ℂ] H} (hS : IsSelfAdjoint S) :
    (φ S).im = 0 := by
  have hpos : (0 : H →L[ℂ] H) ≤ S + (‖S‖ : ℂ) • (1 : H →L[ℂ] H) := by
    rw [ContinuousLinearMap.nonneg_iff_isPositive, ContinuousLinearMap.isPositive_iff']
    refine ⟨?_, fun x ↦ ?_⟩
    · change star (S + (‖S‖ : ℂ) • (1 : H →L[ℂ] H)) = _
      simp [hS.star_eq, star_smul]
    · have hSx : ⟪S x, x⟫_ℂ = ((⟪x, S x⟫_ℂ).re : ℂ) := by
        rw [hS.isSymmetric.apply_clm x x, ofReal_re_inner_self_of_isSelfAdjoint hS x]
      have hval : ⟪(S + (‖S‖ : ℂ) • (1 : H →L[ℂ] H)) x, x⟫_ℂ =
          (((⟪x, S x⟫_ℂ).re + ‖S‖ * ‖x‖ ^ 2 : ℝ) : ℂ) := by
        rw [add_apply, smul_apply, one_apply_eq_self, inner_add_left, inner_smul_left, hSx,
          Complex.conj_ofReal, inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal]
        push_cast
        ring
      rw [hval, Complex.zero_le_real]
      have habs : |(⟪x, S x⟫_ℂ).re| ≤ ‖S‖ * ‖x‖ ^ 2 :=
        (Complex.abs_re_le_norm _).trans <|
          (norm_inner_le_norm x (S x)).trans <| by
            have := mul_le_mul_of_nonneg_left (S.le_opNorm x) (norm_nonneg x)
            linarith [show ‖x‖ * (‖S‖ * ‖x‖) = ‖S‖ * ‖x‖ ^ 2 by ring]
      linarith [neg_abs_le (⟪x, S x⟫_ℂ).re]
  have hmap := TauCeti.map_nonneg_of_mem_stateSpace hφ hpos
  rw [map_add, map_smul, TauCeti.map_one_of_mem_stateSpace hφ, smul_eq_mul, mul_one,
    Complex.nonneg_iff] at hmap
  have him : 0 = (φ S + (‖S‖ : ℂ)).im := hmap.2
  simp only [Complex.add_im, Complex.ofReal_im, add_zero] at him
  exact him.symm

/-- For a state `φ` and self-adjoint `S : H →L[ℂ] H`, `((φ S).re : ℂ) = φ S`. -/
theorem ofReal_re_apply_of_mem_stateSpace {φ : WeakDual ℂ (H →L[ℂ] H)}
    (hφ : φ ∈ TauCeti.stateSpace (H →L[ℂ] H)) {S : H →L[ℂ] H} (hS : IsSelfAdjoint S) :
    ((φ S).re : ℂ) = φ S := by
  apply Complex.ext
  · simp
  · simp [im_apply_eq_zero_of_mem_stateSpace hφ hS]

/-- Evaluation of any state `φ ∈ TauCeti.stateSpace (H →L[ℂ] H)` on the Cartesian pencil
`cartesianPencil T t`. -/
theorem apply_cartesianPencil_of_mem_stateSpace {φ : WeakDual ℂ (H →L[ℂ] H)}
    (hφ : φ ∈ TauCeti.stateSpace (H →L[ℂ] H)) (T : H →L[ℂ] H) (t : ℝ) :
    φ (cartesianPencil T t) =
      ((φ (ℜ T : H →L[ℂ] H)).re * Real.cos (Real.pi * t) +
        (φ (ℑ T : H →L[ℂ] H)).re * Real.sin (Real.pi * t) : ℂ) := by
  calc
    φ (cartesianPencil T t)
      = (Real.cos (Real.pi * t) : ℂ) * φ (ℜ T : H →L[ℂ] H) +
          (Real.sin (Real.pi * t) : ℂ) * φ (ℑ T : H →L[ℂ] H) := by
          rw [cartesianPencil_def, map_add, ← Complex.coe_smul, ← Complex.coe_smul,
            map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    _ = ((φ (ℜ T : H →L[ℂ] H)).re * Real.cos (Real.pi * t) +
          (φ (ℑ T : H →L[ℂ] H)).re * Real.sin (Real.pi * t) : ℂ) := by
          conv_lhs =>
            rw [← ofReal_re_apply_of_mem_stateSpace hφ (ℜ T).prop,
              ← ofReal_re_apply_of_mem_stateSpace hφ (ℑ T).prop]
          ring

/-- Real part of `φ (cartesianPencil T t)` for a state `φ`. -/
theorem re_apply_cartesianPencil_of_mem_stateSpace {φ : WeakDual ℂ (H →L[ℂ] H)}
    (hφ : φ ∈ TauCeti.stateSpace (H →L[ℂ] H)) (T : H →L[ℂ] H) (t : ℝ) :
    (φ (cartesianPencil T t)).re =
      (φ (ℜ T : H →L[ℂ] H)).re * Real.cos (Real.pi * t) +
        (φ (ℑ T : H →L[ℂ] H)).re * Real.sin (Real.pi * t) := by
  rw [apply_cartesianPencil_of_mem_stateSpace hφ, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
    ← Complex.ofReal_add, Complex.ofReal_re]

/-- Norm of `φ (cartesianPencil T t)` for a state `φ`. -/
theorem norm_apply_cartesianPencil_of_mem_stateSpace {φ : WeakDual ℂ (H →L[ℂ] H)}
    (hφ : φ ∈ TauCeti.stateSpace (H →L[ℂ] H)) (T : H →L[ℂ] H) (t : ℝ) :
    ‖φ (cartesianPencil T t)‖ =
      |(φ (ℜ T : H →L[ℂ] H)).re * Real.cos (Real.pi * t) +
        (φ (ℑ T : H →L[ℂ] H)).re * Real.sin (Real.pi * t)| := by
  rw [apply_cartesianPencil_of_mem_stateSpace hφ, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
    ← Complex.ofReal_add, Complex.norm_real, Real.norm_eq_abs]

/-- Pythagorean decomposition of `‖φ T‖ ^ 2` for any state `φ ∈ TauCeti.stateSpace (H →L[ℂ] H)`. -/
theorem norm_apply_sq_eq_re_realPart_sq_add_re_imaginaryPart_sq_of_mem_stateSpace
    {φ : WeakDual ℂ (H →L[ℂ] H)} (hφ : φ ∈ TauCeti.stateSpace (H →L[ℂ] H)) (T : H →L[ℂ] H) :
    ‖φ T‖ ^ 2 = (φ (ℜ T : H →L[ℂ] H)).re ^ 2 + (φ (ℑ T : H →L[ℂ] H)).re ^ 2 := by
  have hφT : φ T =
      ((φ (ℜ T : H →L[ℂ] H)).re : ℂ) + Complex.I * ((φ (ℑ T : H →L[ℂ] H)).re : ℂ) := by
    conv_lhs => rw [← realPart_add_I_smul_imaginaryPart T]
    rw [map_add, map_smul, smul_eq_mul, ofReal_re_apply_of_mem_stateSpace hφ (ℜ T).prop,
      ofReal_re_apply_of_mem_stateSpace hφ (ℑ T).prop]
  rw [Complex.sq_norm, Complex.normSq_apply, hφT]
  simp [sq]

/-- Every C⋆-algebra state `φ ∈ TauCeti.stateSpace (H →L[ℂ] H)` satisfies
`‖φ T‖ ≤ T.numericalRadius`. -/
theorem norm_apply_le_numericalRadius_of_mem_stateSpace {φ : WeakDual ℂ (H →L[ℂ] H)}
    (hφ : φ ∈ TauCeti.stateSpace (H →L[ℂ] H)) (T : H →L[ℂ] H) :
    ‖φ T‖ ≤ T.numericalRadius := by
  obtain ⟨c, hc_norm, hc_mul⟩ := RCLike.exists_norm_eq_mul_self (φ T)
  set A : H →L[ℂ] H := (ℜ (c • T) : H →L[ℂ] H)
  set B : H →L[ℂ] H := (ℑ (c • T) : H →L[ℂ] H)
  have hcT : (‖φ T‖ : ℂ) = φ A + Complex.I * φ B := by
    calc
      (‖φ T‖ : ℂ) = c * φ T := by simpa [RCLike.ofReal_eq_complex_ofReal] using hc_mul
      _ = φ (c • T) := by rw [map_smul, smul_eq_mul]
      _ = φ (A + Complex.I • B) := by
          rw [show c • T = A + Complex.I • B from (realPart_add_I_smul_imaginaryPart (c • T)).symm]
      _ = φ A + Complex.I * φ B := by rw [map_add, map_smul, smul_eq_mul]
  have hre : ‖φ T‖ = (φ A).re := by
    have h1 := congrArg Complex.re hcT
    rw [Complex.ofReal_re, Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      zero_mul, one_mul, zero_sub, im_apply_eq_zero_of_mem_stateSpace hφ (ℑ (c • T)).prop,
      neg_zero, add_zero] at h1
    exact h1
  calc
    ‖φ T‖ = (φ A).re := hre
    _ ≤ ‖φ A‖ := Complex.re_le_norm _
    _ ≤ ‖A‖ := TauCeti.norm_apply_le_of_mem_stateSpace hφ A
    _ ≤ (c • T).numericalRadius := opNorm_realPart_le_numericalRadius (c • T)
    _ = T.numericalRadius := by rw [ContinuousLinearMap.numericalRadius_smul, hc_norm, one_mul]

/-- Every countable convex combination `seriesNormalState u w hu hw_nonneg hw_sum` with
`∑' j, w j = 1` is a normal state in `normalStateSpace H`. -/
theorem seriesNormalState_mem_normalStateSpace (u : ℕ → H) (w : ℕ → ℝ) (hu : ∀ j, ‖u j‖ = 1)
    (hw_nonneg : ∀ j, 0 ≤ w j) (hw_sum : Summable w) (hw_one : ∑' j, w j = 1) :
    seriesNormalState u w hu hw_nonneg hw_sum ∈ normalStateSpace H := by
  refine ⟨TauCeti.mem_stateSpace_iff_map_one.mpr ⟨fun S hS ↦ ?_, ?_⟩, ?_⟩
  · rw [seriesNormalState_apply, Complex.nonneg_iff]
    have hsum := summable_seriesNormalState_term u w hu hw_nonneg hw_sum S
    have hposS := ContinuousLinearMap.nonneg_iff_isPositive.mp hS
    have hterm_re : ∀ j, 0 ≤ ((w j : ℂ) * ⟪u j, S (u j)⟫_ℂ).re := fun j ↦ by
      have huj : 0 ≤ ⟪u j, S (u j)⟫_ℂ := by
        simpa using (ContinuousLinearMap.innerPositiveLinearMap ℂ (u j)).map_nonneg hS
      exact (Complex.nonneg_iff.mp (mul_nonneg (Complex.zero_le_real.mpr (hw_nonneg j)) huj)).1
    refine ⟨?_, ?_⟩
    · rw [Complex.re_tsum hsum]
      exact tsum_nonneg hterm_re
    · rw [Complex.im_tsum hsum]
      simp [im_inner_self_eq_zero_of_isSelfAdjoint hposS.isSelfAdjoint]
  · rw [seriesNormalState_apply]
    have h1 : (fun j ↦ (w j : ℂ) * ⟪u j, (1 : H →L[ℂ] H) (u j)⟫_ℂ) = fun j ↦ (w j : ℂ) := by
      ext j
      simp [inner_self_eq_norm_sq_to_K, hu j]
    rw [h1, ← Complex.ofReal_tsum, hw_one, Complex.ofReal_one]
  · rw [isUltraweaklyContinuousFunctional_iff]
    refine (TauCeti.ContinuousLinearMapUltraweak.continuous_inner_ampliation_apply
      (seriesWeightVec u w hu hw_nonneg hw_sum) (seriesWeightVec u w hu hw_nonneg hw_sum)).congr
      fun A ↦ ?_
    simp [seriesNormalState, vectorState_apply]

end NormalStates

end Papers.arxiv_2610_15242.NumericalRadiusIntegral
