module

/- Source paper attribution (adapted work):
   Title: The Winding Number at the Critical Hölder Exponent 1/3:
     Failure of Universal Fourier Summation
   Authors: Rupert L. Frank, Paata Ivanisvili
   Source: arXiv:2607.25862 (July 28, 2026), https://arxiv.org/abs/2607.25862
   Copyright © 2026 Rupert L. Frank, Paata Ivanisvili.
   License: CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/ and
     https://creativecommons.org/licenses/by/4.0/legalcode).
   Adaptation & disclaimer: Adapted into Lean 4 as an AI-generated formalization,
     provided without warranties (see Section 5 of CC BY 4.0) and without
     endorsement by the original authors. -/

public import Papers.arxiv_2607_25862.Autocorrelation
public import Papers.arxiv_2607_25862.WeightedSineSpace

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Cubic Autocorrelation Atoms and Fifth-Order Phase Estimates

This module defines the exact cubic atom phases $\phi_{r,s}$ and scaling coefficients
$\lambda_{r,s}$ for balanced integer pairs $(r, s)$ ($1 \le r \le s \le r + 1$), proves the
exact cubic autocorrelation identity
$\int_{\mathbb{T}} (\phi_{r,s}(x + t) - \phi_{r,s}(x))^3\,\frac{dx}{2\pi} =
\lambda_{r,s} E_{r,s}(t)$ (Lemma 2.3), and establishes derivative and fifth-order $Y$-norm
estimates for $b_{r,s}(\tau, t) = B_{e^{i\tau\phi_{r,s}}}(t)$ (Lemma 2.4).

## Main declarations

* `Papers.arxiv_2607_25862.cubicAtomPhase`,
  `Papers.arxiv_2607_25862.cubicAtomCoeff`: the trigonometric phase $\phi_{r,s}$ and cubic
  coefficient $\lambda_{r,s}$ for balanced pairs $(r, s)$.
* `Papers.arxiv_2607_25862.norm_iteratedDeriv_cubicAtomPhase_le`,
  `Papers.arxiv_2607_25862.abs_cubicAtomCoeff_bounds`: derivative estimates
  $\|\phi_{r,s}^{(k)}\|_\infty \le 9 (r + s)^{k - 1}$ and comparability
  $3 (r + s)^{-3} \le |\lambda_{r,s}| \le 18 (r + s)^{-3}$.
* `Papers.arxiv_2607_25862.cubic_autocorrelation_atom`: Lemma 2.3 (`lem:cubic-atoms`).

## Source correspondence

* `Brezis_5.6_V4.tex` (`arXiv:2607.25862`, July 28, 2026):
  * Section 2.2.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Complex Filter MeasureTheory Set Topology
open scoped BigOperators ComplexConjugate ENNReal NNReal Real

namespace Papers.arxiv_2607_25862

/-! ### 1. Exact Cubic Atom Phases $\phi_{r,s}$ and Coefficients $\lambda_{r,s}$ (Lemma 2.3) -/

/-- Equation (`eq:phi-rs`): trigonometric phase function $\phi_{r,s}$ for a balanced pair
$(r, s)$. -/
def cubicAtomPhase (r s : ℕ) (x : ℝ) : ℝ :=
  if r < s then
    Real.cos ((r : ℝ) * x) / (r : ℝ) + Real.cos ((s : ℝ) * x) / (s : ℝ) +
      Real.sin (((r + s : ℕ) : ℝ) * x) / ((r + s : ℕ) : ℝ)
  else
    Real.cos ((r : ℝ) * x) / (r : ℝ) + Real.sin (((2 * r : ℕ) : ℝ) * x) / ((2 * r : ℕ) : ℝ)

/-- Equation (`eq:lambda-rs`): cubic autocorrelation coefficient $\lambda_{r,s}$. -/
def cubicAtomCoeff (r s : ℕ) : ℝ :=
  if r < s then
    -3 / ((r : ℝ) * (s : ℝ) * ((r + s : ℕ) : ℝ))
  else
    -3 / (4 * (r : ℝ) ^ 3)

theorem periodic_cubicAtomPhase (r s : ℕ) :
    Function.Periodic (cubicAtomPhase r s) (2 * Real.pi) := fun x ↦ by
  have hcos (k : ℕ) : Real.cos ((k : ℝ) * (x + 2 * Real.pi)) = Real.cos ((k : ℝ) * x) := by
    rw [show (k : ℝ) * (x + 2 * Real.pi) = (k : ℝ) * x + (k : ℤ) * (2 * Real.pi) by
      push_cast; ring]
    exact Real.cos_add_int_mul_two_pi _ k
  have hsin (k : ℕ) : Real.sin ((k : ℝ) * (x + 2 * Real.pi)) = Real.sin ((k : ℝ) * x) := by
    rw [show (k : ℝ) * (x + 2 * Real.pi) = (k : ℝ) * x + (k : ℤ) * (2 * Real.pi) by
      push_cast; ring]
    exact Real.sin_add_int_mul_two_pi _ k
  unfold cubicAtomPhase
  split_ifs
  · have hsin_rs : Real.sin (((r + s : ℕ) : ℝ) * (x + 2 * Real.pi)) =
        Real.sin (((r + s : ℕ) : ℝ) * x) := hsin (r + s)
    rw [hcos r, hcos s, hsin_rs]
  · have hsin_2r : Real.sin (((2 * r : ℕ) : ℝ) * (x + 2 * Real.pi)) =
        Real.sin (((2 * r : ℕ) : ℝ) * x) := hsin (2 * r)
    rw [hcos r, hsin_2r]

theorem contDiff_cubicAtomPhase (r s : ℕ) :
    ContDiff ℝ ⊤ (cubicAtomPhase r s) := by
  unfold cubicAtomPhase
  split_ifs
  · exact (((Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)).div_const _).add
      ((Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)).div_const _)).add
      ((Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)).div_const _)
  · exact ((Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)).div_const _).add
      ((Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)).div_const _)

/-- Equation (`eq:lambda-comparable`): for every balanced pair $(r, s)$ with $N = r + s$,
$3 N^{-3} \le |\lambda_{r,s}| \le 18 N^{-3}$. -/
theorem abs_cubicAtomCoeff_bounds {r s : ℕ} (hbal : IsBalancedPair r s) :
    3 * (((r + s : ℕ) : ℝ) ^ 3)⁻¹ ≤ |cubicAtomCoeff r s| ∧
      |cubicAtomCoeff r s| ≤ 18 * (((r + s : ℕ) : ℝ) ^ 3)⁻¹ := by
  rcases hbal with ⟨hr1, hrs, hsr⟩
  have hr_pos : (0 : ℝ) < r := by exact_mod_cast hr1
  have hs_pos : (0 : ℝ) < s := by exact_mod_cast (hr1.trans hrs)
  have hN_pos : (0 : ℝ) < (r + s : ℕ) := by positivity
  unfold cubicAtomCoeff
  split_ifs with hlt
  · have hs_eq : s = r + 1 := by omega
    subst hs_eq
    have hneg : -3 / ((r : ℝ) * ((r + 1 : ℕ) : ℝ) * ((r + (r + 1) : ℕ) : ℝ)) < 0 := by
      apply div_neg_of_neg_of_pos (by norm_num)
      positivity
    rw [abs_of_neg hneg]
    have h1 : -(-3 / ((r : ℝ) * ((r + 1 : ℕ) : ℝ) * ((r + (r + 1) : ℕ) : ℝ))) =
        3 / ((r : ℝ) * ((r + 1 : ℕ) : ℝ) * ((r + (r + 1) : ℕ) : ℝ)) := by ring
    rw [h1]
    push_cast
    refine ⟨?_, ?_⟩
    · rw [← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [sq_nonneg (r : ℝ)]
    · rw [← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by positivity)]
      have hr1' : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr1
      nlinarith [sq_nonneg ((r : ℝ) - 1)]
  · have hs_eq : s = r := by omega
    subst hs_eq
    have hneg : -3 / (4 * (s : ℝ) ^ 3) < 0 := by
      apply div_neg_of_neg_of_pos (by norm_num)
      positivity
    rw [abs_of_neg hneg]
    have h1 : -(-3 / (4 * (s : ℝ) ^ 3)) = 3 / (4 * (s : ℝ) ^ 3) := by ring
    rw [h1]
    push_cast
    refine ⟨?_, ?_⟩
    · rw [← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [sq_nonneg (s : ℝ)]
    · rw [← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [sq_nonneg (s : ℝ)]

/-- Joint iterated derivative bound for `x ↦ Real.cos (m * x)` and `x ↦ Real.sin (m * x)`. -/
private lemma norm_iteratedDeriv_cos_and_sin_mul (m k : ℕ) :
    (∀ x : ℝ, ‖iteratedDeriv k (fun y : ℝ ↦ Real.cos ((m : ℝ) * y)) x‖ ≤ (m : ℝ) ^ k) ∧
    (∀ x : ℝ, ‖iteratedDeriv k (fun y : ℝ ↦ Real.sin ((m : ℝ) * y)) x‖ ≤ (m : ℝ) ^ k) := by
  induction k with
  | zero =>
    refine ⟨fun x ↦ ?_, fun x ↦ ?_⟩
    · simp [Real.abs_cos_le_one]
    · simp [Real.abs_sin_le_one]
  | succ k ih =>
    have hderiv_cos : deriv (fun y : ℝ ↦ Real.cos ((m : ℝ) * y)) =
        fun y : ℝ ↦ (-(m : ℝ)) * Real.sin ((m : ℝ) * y) := by
      ext y
      have hd : HasDerivAt (fun z : ℝ ↦ (m : ℝ) * z) (m : ℝ) y := by
        simpa using (hasDerivAt_id y).const_mul (m : ℝ)
      simp [mul_comm]
    have hderiv_sin : deriv (fun y : ℝ ↦ Real.sin ((m : ℝ) * y)) =
        fun y : ℝ ↦ (m : ℝ) * Real.cos ((m : ℝ) * y) := by
      ext y
      have hd : HasDerivAt (fun z : ℝ ↦ (m : ℝ) * z) (m : ℝ) y := by
        simpa using (hasDerivAt_id y).const_mul (m : ℝ)
      simp [mul_comm]
    refine ⟨fun x ↦ ?_, fun x ↦ ?_⟩
    · rw [iteratedDeriv_succ', hderiv_cos]
      change ‖iteratedDeriv k ((-(m : ℝ)) • fun y : ℝ ↦ Real.sin ((m : ℝ) * y)) x‖ ≤ _
      rw [iteratedDeriv_const_smul_field, norm_smul, Real.norm_eq_abs, abs_neg,
        Nat.abs_cast, pow_succ']
      exact mul_le_mul_of_nonneg_left (ih.2 x) (Nat.cast_nonneg m)
    · rw [iteratedDeriv_succ', hderiv_sin]
      change ‖iteratedDeriv k ((m : ℝ) • fun y : ℝ ↦ Real.cos ((m : ℝ) * y)) x‖ ≤ _
      rw [iteratedDeriv_const_smul_field, norm_smul, Real.norm_eq_abs,
        Nat.abs_cast, pow_succ']
      exact mul_le_mul_of_nonneg_left (ih.1 x) (Nat.cast_nonneg m)

/-- Equation (`eq:phi-derivative-bound`): for every balanced pair $(r, s)$ with $N = r + s$
and every $k \in \mathbb{N}$, $\|\phi_{r,s}^{(k)}\|_\infty \le 9 N^{k - 1}$. -/
theorem norm_iteratedDeriv_cubicAtomPhase_le {r s : ℕ} (hbal : IsBalancedPair r s)
    (k : ℕ) (x : ℝ) :
    ‖iteratedDeriv k (cubicAtomPhase r s) x‖ ≤
      9 * ((r + s : ℕ) : ℝ) ^ ((k : ℤ) - 1) := by
  rcases hbal with ⟨hr1, hrs, hsr⟩
  have hr_pos : (0 : ℝ) < r := by exact_mod_cast hr1
  have hs_pos : (0 : ℝ) < s := by exact_mod_cast (hr1.trans hrs)
  have hN_pos : (0 : ℝ) < (r + s : ℕ) := by positivity
  have hN_ge_3r : ((r + s : ℕ) : ℝ) ≤ 3 * (r : ℝ) := by
    have : r + s ≤ 3 * r := by omega
    exact_mod_cast this
  have hN_ge_2s : ((r + s : ℕ) : ℝ) ≤ 2 * (s : ℝ) := by
    have : r + s ≤ 2 * s := by omega
    exact_mod_cast this
  have hterm_scale (f : ℝ → ℝ) (hf_bound : ‖iteratedDeriv k f x‖ ≤ ((r + s : ℕ) : ℝ) ^ k)
      {m : ℕ} (hm_pos : (0 : ℝ) < m) (hN_le_3m : ((r + s : ℕ) : ℝ) ≤ 3 * (m : ℝ)) :
      ‖iteratedDeriv k (fun y : ℝ ↦ f y / (m : ℝ)) x‖ ≤
        3 * ((r + s : ℕ) : ℝ) ^ ((k : ℤ) - 1) := by
    have hdiv : (fun y : ℝ ↦ f y / (m : ℝ)) = ((m : ℝ)⁻¹) • f := by
      ext y; simp [div_eq_inv_mul]
    rw [hdiv, iteratedDeriv_const_smul_field, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hm_pos)]
    calc (m : ℝ)⁻¹ * ‖iteratedDeriv k f x‖
        ≤ (m : ℝ)⁻¹ * ((r + s : ℕ) : ℝ) ^ k :=
          mul_le_mul_of_nonneg_left hf_bound (by positivity)
      _ ≤ (3 * ((r + s : ℕ) : ℝ)⁻¹) * ((r + s : ℕ) : ℝ) ^ k := by
          gcongr
          rw [inv_le_iff_one_le_mul₀ hm_pos]
          calc (1 : ℝ) = ((r + s : ℕ) : ℝ)⁻¹ * ((r + s : ℕ) : ℝ) :=
                (inv_mul_cancel₀ hN_pos.ne').symm
            _ ≤ ((r + s : ℕ) : ℝ)⁻¹ * (3 * (m : ℝ)) := by gcongr
            _ = 3 * ((r + s : ℕ) : ℝ)⁻¹ * (m : ℝ) := by ring
      _ = 3 * ((r + s : ℕ) : ℝ) ^ ((k : ℤ) - 1) := by
          rw [zpow_sub₀ hN_pos.ne', zpow_natCast, zpow_one, div_eq_mul_inv]
          ring
  have hterm_cos (m : ℕ) (hm_pos : (0 : ℝ) < m) (hm_le : (m : ℝ) ≤ (r + s : ℕ))
      (hN_le_3m : ((r + s : ℕ) : ℝ) ≤ 3 * (m : ℝ)) :
      ‖iteratedDeriv k (fun y : ℝ ↦ Real.cos ((m : ℝ) * y) / (m : ℝ)) x‖ ≤
        3 * ((r + s : ℕ) : ℝ) ^ ((k : ℤ) - 1) :=
    hterm_scale (fun y : ℝ ↦ Real.cos ((m : ℝ) * y))
      (((norm_iteratedDeriv_cos_and_sin_mul m k).1 x).trans
        (pow_le_pow_left₀ hm_pos.le hm_le k)) hm_pos hN_le_3m
  have hterm_sin (m : ℕ) (hm_pos : (0 : ℝ) < m) (hm_le : (m : ℝ) ≤ (r + s : ℕ))
      (hN_le_3m : ((r + s : ℕ) : ℝ) ≤ 3 * (m : ℝ)) :
      ‖iteratedDeriv k (fun y : ℝ ↦ Real.sin ((m : ℝ) * y) / (m : ℝ)) x‖ ≤
        3 * ((r + s : ℕ) : ℝ) ^ ((k : ℤ) - 1) :=
    hterm_scale (fun y : ℝ ↦ Real.sin ((m : ℝ) * y))
      (((norm_iteratedDeriv_cos_and_sin_mul m k).2 x).trans
        (pow_le_pow_left₀ hm_pos.le hm_le k)) hm_pos hN_le_3m
  have hc_cos (m : ℕ) : ContDiff ℝ k (fun y : ℝ ↦ Real.cos ((m : ℝ) * y) / (m : ℝ)) :=
    ((Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)).div_const _).of_le le_top
  have hc_sin (m : ℕ) : ContDiff ℝ k (fun y : ℝ ↦ Real.sin ((m : ℝ) * y) / (m : ℝ)) :=
    ((Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)).div_const _).of_le le_top
  unfold cubicAtomPhase
  split_ifs with hlt
  · have h1 := (hc_cos r).contDiffAt (x := x)
    have h2 := (hc_cos s).contDiffAt (x := x)
    have h3 := (hc_sin (r + s)).contDiffAt (x := x)
    have heq1 : iteratedDeriv k (fun y ↦ Real.cos ((r : ℝ) * y) / (r : ℝ) +
        Real.cos ((s : ℝ) * y) / (s : ℝ) + Real.sin (((r + s : ℕ) : ℝ) * y) / ((r + s : ℕ) : ℝ)) x =
        iteratedDeriv k (fun y ↦ Real.cos ((r : ℝ) * y) / (r : ℝ)) x +
        iteratedDeriv k (fun y ↦ Real.cos ((s : ℝ) * y) / (s : ℝ)) x +
        iteratedDeriv k (fun y ↦ Real.sin (((r + s : ℕ) : ℝ) * y) / ((r + s : ℕ) : ℝ)) x := by
      have hadd12 :
          (fun y ↦ Real.cos ((r : ℝ) * y) / (r : ℝ) + Real.cos ((s : ℝ) * y) / (s : ℝ) +
            Real.sin (((r + s : ℕ) : ℝ) * y) / ((r + s : ℕ) : ℝ)) =
          (fun y ↦ Real.cos ((r : ℝ) * y) / (r : ℝ) + Real.cos ((s : ℝ) * y) / (s : ℝ)) +
            fun y ↦ Real.sin (((r + s : ℕ) : ℝ) * y) / ((r + s : ℕ) : ℝ) := rfl
      have hadd1 :
          (fun y ↦ Real.cos ((r : ℝ) * y) / (r : ℝ) + Real.cos ((s : ℝ) * y) / (s : ℝ)) =
          (fun y ↦ Real.cos ((r : ℝ) * y) / (r : ℝ)) +
            fun y ↦ Real.cos ((s : ℝ) * y) / (s : ℝ) := rfl
      rw [hadd12, iteratedDeriv_add (h1.add h2) h3, hadd1, iteratedDeriv_add h1 h2]
    rw [heq1]
    have b1 := hterm_cos r hr_pos (by exact_mod_cast Nat.le_add_right r s) hN_ge_3r
    have b2 := hterm_cos s hs_pos (by exact_mod_cast Nat.le_add_left s r) (by linarith)
    have b3 := hterm_sin (r + s) hN_pos le_rfl (by linarith)
    calc ‖iteratedDeriv k _ x + iteratedDeriv k _ x + iteratedDeriv k _ x‖
        ≤ ‖iteratedDeriv k _ x + iteratedDeriv k _ x‖ + ‖iteratedDeriv k _ x‖ := norm_add_le _ _
      _ ≤ ‖iteratedDeriv k _ x‖ + ‖iteratedDeriv k _ x‖ + ‖iteratedDeriv k _ x‖ := by
          gcongr; exact norm_add_le _ _
      _ ≤ 9 * ((r + s : ℕ) : ℝ) ^ ((k : ℤ) - 1) := by linarith
  · have hs_eq : s = r := by omega
    subst hs_eq
    have h1 := (hc_cos s).contDiffAt (x := x)
    have h2 := (hc_sin (2 * s)).contDiffAt (x := x)
    have heq1 : iteratedDeriv k (fun y ↦ Real.cos ((s : ℝ) * y) / (s : ℝ) +
        Real.sin (((2 * s : ℕ) : ℝ) * y) / ((2 * s : ℕ) : ℝ)) x =
        iteratedDeriv k (fun y ↦ Real.cos ((s : ℝ) * y) / (s : ℝ)) x +
        iteratedDeriv k (fun y ↦ Real.sin (((2 * s : ℕ) : ℝ) * y) / ((2 * s : ℕ) : ℝ)) x := by
      have hadd :
          (fun y ↦ Real.cos ((s : ℝ) * y) / (s : ℝ) +
            Real.sin (((2 * s : ℕ) : ℝ) * y) / ((2 * s : ℕ) : ℝ)) =
          (fun y ↦ Real.cos ((s : ℝ) * y) / (s : ℝ)) +
            fun y ↦ Real.sin (((2 * s : ℕ) : ℝ) * y) / ((2 * s : ℕ) : ℝ) := rfl
      rw [hadd, iteratedDeriv_add h1 h2]
    rw [heq1]
    have b1 := hterm_cos s hs_pos (by exact_mod_cast Nat.le_add_right s s) hN_ge_3r
    have h2s_eq : 2 * s = s + s := by omega
    have b2 := hterm_sin (2 * s) (by positivity) (by exact_mod_cast h2s_eq.le)
      (by have : ((s + s : ℕ) : ℝ) = ((2 * s : ℕ) : ℝ) := by exact_mod_cast h2s_eq.symm
          linarith)
    have hpos_pow : 0 ≤ ((s + s : ℕ) : ℝ) ^ ((k : ℤ) - 1) := zpow_nonneg hN_pos.le _
    calc ‖iteratedDeriv k _ x + iteratedDeriv k _ x‖
        ≤ ‖iteratedDeriv k _ x‖ + ‖iteratedDeriv k _ x‖ := norm_add_le _ _
      _ ≤ 9 * ((s + s : ℕ) : ℝ) ^ ((k : ℤ) - 1) := by linarith

/-- Helper: `e^{-i a} = cos a - i sin a` in `ℂ` for `a : ℂ`. -/
private lemma exp_neg_mul_I (a : ℂ) :
    Complex.exp (-(a * Complex.I)) = Complex.cos a - Complex.sin a * Complex.I := by
  rw [Complex.exp_neg, Complex.exp_mul_I]
  apply inv_eq_of_mul_eq_one_right
  calc (Complex.cos a + Complex.sin a * Complex.I) * (Complex.cos a - Complex.sin a * Complex.I)
      = Complex.cos a ^ 2 - (Complex.sin a) ^ 2 * Complex.I ^ 2 := by ring
    _ = Complex.cos a ^ 2 + Complex.sin a ^ 2 := by rw [Complex.I_sq]; ring
    _ = 1 := Complex.cos_sq_add_sin_sq a

/-- Equation (`eq:triangle-product`):
$(e^{irt} - 1)(e^{ist} - 1)(e^{-i(r+s)t} - 1) = 2i (\sin(rt) + \sin(st) - \sin((r+s)t))$. -/
theorem exp_triangle_product (r s : ℕ) (t : ℝ) :
    (Complex.exp ((r : ℂ) * t * Complex.I) - 1) *
      (Complex.exp ((s : ℂ) * t * Complex.I) - 1) *
      (Complex.exp (-(((r + s : ℕ) : ℂ) * t * Complex.I)) - 1) =
    2 * Complex.I *
      ((Real.sin ((r : ℝ) * t) + Real.sin ((s : ℝ) * t) -
        Real.sin (((r + s : ℕ) : ℝ) * t) : ℝ) : ℂ) := by
  set u := Complex.exp ((r : ℂ) * t * Complex.I)
  set v := Complex.exp ((s : ℂ) * t * Complex.I)
  have huv : Complex.exp (((r + s : ℕ) : ℂ) * t * Complex.I) = u * v := by
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  have hinv_u : Complex.exp (-((r : ℂ) * t * Complex.I)) = u⁻¹ := by
    simp [u, Complex.exp_neg]
  have hinv_v : Complex.exp (-((s : ℂ) * t * Complex.I)) = v⁻¹ := by
    simp [v, Complex.exp_neg]
  have hinv_uv : Complex.exp (-(((r + s : ℕ) : ℂ) * t * Complex.I)) = (u * v)⁻¹ := by
    rw [← huv, Complex.exp_neg]
  have hsin_mul (a : ℝ) :
      2 * Complex.I * (Real.sin a : ℂ) =
        Complex.exp ((a : ℂ) * Complex.I) - Complex.exp (-((a : ℂ) * Complex.I)) := by
    rw [Complex.exp_mul_I, exp_neg_mul_I]
    push_cast
    ring
  have hsin_r : 2 * Complex.I * (Real.sin ((r : ℝ) * t) : ℂ) = u - u⁻¹ := by
    rw [← hinv_u]
    simpa [u, mul_assoc] using hsin_mul ((r : ℝ) * t)
  have hsin_s : 2 * Complex.I * (Real.sin ((s : ℝ) * t) : ℂ) = v - v⁻¹ := by
    rw [← hinv_v]
    simpa [v, mul_assoc] using hsin_mul ((s : ℝ) * t)
  have hsin_rs : 2 * Complex.I * (Real.sin (((r + s : ℕ) : ℝ) * t) : ℂ) = u * v - (u * v)⁻¹ := by
    rw [← huv, ← Complex.exp_neg]
    simpa [mul_assoc] using hsin_mul (((r + s : ℕ) : ℝ) * t)
  have hu0 : u ≠ 0 := Complex.exp_ne_zero _
  have hv0 : v ≠ 0 := Complex.exp_ne_zero _
  rw [hinv_uv, Complex.ofReal_sub, Complex.ofReal_add]
  have hlhs : (u - 1) * (v - 1) * ((u * v)⁻¹ - 1) =
      (u - u⁻¹) + (v - v⁻¹) - (u * v - (u * v)⁻¹) := by
    field_simp [hu0, hv0]
    ring
  rw [hlhs, ← hsin_r, ← hsin_s, ← hsin_rs]
  ring

/-- Vanishing of $\int_0^{2\pi} e^{ikx}\,dx$ for every nonzero integer $k \neq 0$. -/
theorem integral_exp_int_mul_eq_zero {k : ℤ} (hk : k ≠ 0) :
    (∫ x : ℝ in (0 : ℝ)..(2 * Real.pi), Complex.exp ((k : ℂ) * x * Complex.I)) = 0 := by
  have hk' : (k : ℂ) * Complex.I ≠ 0 := mul_ne_zero (Int.cast_ne_zero.mpr hk) Complex.I_ne_zero
  have hprim (x : ℝ) : HasDerivAt
      (fun y : ℝ ↦ Complex.exp ((k : ℂ) * y * Complex.I) / ((k : ℂ) * Complex.I))
      (Complex.exp ((k : ℂ) * x * Complex.I)) x := by
    have hd : HasDerivAt (fun y : ℝ ↦ (k : ℂ) * (y : ℂ) * Complex.I) ((k : ℂ) * Complex.I) x := by
      have h1 := (Complex.ofRealCLM.hasDerivAt (x := x)).const_mul (k : ℂ)
      simpa using h1.mul_const Complex.I
    have hd2 := hd.cexp.div_const ((k : ℂ) * Complex.I)
    convert hd2 using 1
    rw [mul_div_cancel_right₀ _ hk']
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hprim x)
    ((Complex.continuous_exp.comp (by fun_prop)).intervalIntegrable _ _)]
  have h2pi : Complex.exp ((k : ℂ) * ((2 * Real.pi : ℝ) : ℂ) * Complex.I) = 1 := by
    rw [show (k : ℂ) * ((2 * Real.pi : ℝ) : ℂ) * Complex.I =
      (k : ℂ) * (2 * Real.pi * Complex.I) by push_cast; ring]
    exact Complex.exp_int_mul_two_pi_mul_I k
  have h0 : Complex.exp ((k : ℂ) * ((0 : ℝ) : ℂ) * Complex.I) = 1 := by simp
  rw [h2pi, h0, sub_self]

/-- Complex exponential representation of `Real.cos (m * x) / m`. -/
private lemma cos_div_eq_complex (m : ℕ) (hm : (m : ℂ) ≠ 0) (x : ℝ) :
    ((Real.cos ((m : ℝ) * x) / (m : ℝ) : ℝ) : ℂ) =
      (1 / (2 * (m : ℂ))) * Complex.exp ((m : ℂ) * x * Complex.I) +
        (1 / (2 * (m : ℂ))) * Complex.exp (-((m : ℂ) * x * Complex.I)) := by
  have hcos : ((Real.cos ((m : ℝ) * x) : ℝ) : ℂ) =
      (Complex.exp ((m : ℂ) * x * Complex.I) + Complex.exp (-((m : ℂ) * x * Complex.I))) / 2 := by
    have h1 := Complex.exp_mul_I ((m : ℝ) * x : ℂ)
    have h2 := exp_neg_mul_I ((m : ℝ) * x : ℂ)
    push_cast at h1 h2 ⊢
    linear_combination -(h1 + h2) / 2
  rw [Complex.ofReal_div, Complex.ofReal_natCast, hcos]
  field_simp [hm]

/-- Complex exponential representation of `Real.sin (m * x) / m`. -/
private lemma sin_div_eq_complex (m : ℕ) (hm : (m : ℂ) ≠ 0) (x : ℝ) :
    ((Real.sin ((m : ℝ) * x) / (m : ℝ) : ℝ) : ℂ) =
      (-(Complex.I / (2 * (m : ℂ)))) * Complex.exp ((m : ℂ) * x * Complex.I) +
        (Complex.I / (2 * (m : ℂ))) * Complex.exp (-((m : ℂ) * x * Complex.I)) := by
  have hsin : ((Real.sin ((m : ℝ) * x) : ℝ) : ℂ) =
      (Complex.exp ((m : ℂ) * x * Complex.I) - Complex.exp (-((m : ℂ) * x * Complex.I))) /
        (2 * Complex.I) := by
    have h1 := Complex.exp_mul_I ((m : ℝ) * x : ℂ)
    have h2 := exp_neg_mul_I ((m : ℝ) * x : ℂ)
    push_cast at h1 h2 ⊢
    have h2i : (2 * Complex.I) ≠ 0 := by simp [Complex.I_ne_zero]
    field_simp [h2i]
    linear_combination -(h1 - h2)
  rw [Complex.ofReal_div, Complex.ofReal_natCast, hsin]
  have h2i : (2 * Complex.I) ≠ 0 := by simp [Complex.I_ne_zero]
  field_simp [hm, h2i]
  rw [Complex.I_sq]
  ring

private lemma continuous_finset_sum_torus {ι : Type*} (T : Finset ι) (g : ι → ℝ → ℂ)
    (hg : ∀ j ∈ T, Continuous (g j)) : Continuous (fun x ↦ ∑ j ∈ T, g j x) := by
  classical
  induction T using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert j s hj ih =>
    simp_rw [Finset.sum_insert hj]
    exact (hg j (Finset.mem_insert_self j s)).add
      (ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum_torus {ι : Type*} (T : Finset ι) (f : ι → ℝ → ℂ)
    (hf : ∀ i ∈ T, IntervalIntegrable (f i) volume 0 (2 * Real.pi)) :
    (∫ x : ℝ in (0 : ℝ)..(2 * Real.pi), ∑ i ∈ T, f i x) =
      ∑ i ∈ T, ∫ x : ℝ in (0 : ℝ)..(2 * Real.pi), f i x := by
  classical
  induction T using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    have hjf : IntervalIntegrable (f j) volume 0 (2 * Real.pi) :=
      hf j (Finset.mem_insert_self j s)
    have hsf : IntervalIntegrable (fun x ↦ ∑ i ∈ s, f i x) volume 0 (2 * Real.pi) := by
      convert IntervalIntegrable.sum s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi) using 1
      ext x; simp
    simp_rw [Finset.sum_insert hj]
    rw [intervalIntegral.integral_add hjf hsf, ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

/-- Helper: integral of `Δ(x ↦ ∑ c_i e^{ik_i x})^3` over `[0, 2π]`. -/
private lemma integral_fourier_sum_cube {ι : Type*} (S : Finset ι) (k : ι → ℤ)
    (c : ι → ℂ) (t : ℝ) :
    (∫ x : ℝ in (0 : ℝ)..(2 * Real.pi),
      (∑ i ∈ S, c i * (Complex.exp ((k i : ℂ) * t * Complex.I) - 1) *
        Complex.exp ((k i : ℂ) * x * Complex.I)) ^ 3) =
      (2 * Real.pi : ℂ) *
        ∑ i₁ ∈ S, ∑ i₂ ∈ S, ∑ i₃ ∈ S,
          if k i₁ + k i₂ + k i₃ = 0 then
            c i₁ * c i₂ * c i₃ *
              (Complex.exp ((k i₁ : ℂ) * t * Complex.I) - 1) *
              (Complex.exp ((k i₂ : ℂ) * t * Complex.I) - 1) *
              (Complex.exp ((k i₃ : ℂ) * t * Complex.I) - 1)
          else 0 := by
  have main (a : ι → ℂ) :
      (∫ x : ℝ in (0 : ℝ)..(2 * Real.pi),
        (∑ i ∈ S, a i * Complex.exp ((k i : ℂ) * x * Complex.I)) ^ 3) =
        (2 * Real.pi : ℂ) *
          ∑ i₁ ∈ S, ∑ i₂ ∈ S, ∑ i₃ ∈ S,
            if k i₁ + k i₂ + k i₃ = 0 then a i₁ * a i₂ * a i₃ else 0 := by
    have hexp (x : ℝ) :
        (∑ i ∈ S, a i * Complex.exp ((k i : ℂ) * x * Complex.I)) ^ 3 =
          ∑ i₁ ∈ S, ∑ i₂ ∈ S, ∑ i₃ ∈ S,
            (a i₁ * a i₂ * a i₃) *
              Complex.exp (((k i₁ + k i₂ + k i₃ : ℤ) : ℂ) * x * Complex.I) := by
      rw [pow_three, Finset.sum_mul_sum, Finset.sum_mul]
      simp_rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i₁ _ ↦ Finset.sum_congr rfl fun i₂ _ ↦
        Finset.sum_congr rfl fun i₃ _ ↦ ?_
      have hex : Complex.exp ((k i₁ : ℂ) * x * Complex.I) *
          Complex.exp ((k i₂ : ℂ) * x * Complex.I) *
          Complex.exp ((k i₃ : ℂ) * x * Complex.I) =
          Complex.exp (((k i₁ + k i₂ + k i₃ : ℤ) : ℂ) * x * Complex.I) := by
        rw [← Complex.exp_add, ← Complex.exp_add]
        congr 1; push_cast; ring
      calc a i₁ * Complex.exp ((k i₁ : ℂ) * x * Complex.I) *
              (a i₂ * Complex.exp ((k i₂ : ℂ) * x * Complex.I) *
                (a i₃ * Complex.exp ((k i₃ : ℂ) * x * Complex.I)))
          = (a i₁ * a i₂ * a i₃) * (Complex.exp ((k i₁ : ℂ) * x * Complex.I) *
              Complex.exp ((k i₂ : ℂ) * x * Complex.I) *
              Complex.exp ((k i₃ : ℂ) * x * Complex.I)) := by ring
        _ = (a i₁ * a i₂ * a i₃) *
              Complex.exp (((k i₁ + k i₂ + k i₃ : ℤ) : ℂ) * x * Complex.I) := by rw [hex]
    rw [intervalIntegral.integral_congr fun x _ ↦ hexp x]
    have hcont3 (i₁ i₂ i₃ : ι) :
        Continuous (fun x : ℝ ↦
          (a i₁ * a i₂ * a i₃) * Complex.exp (((k i₁ + k i₂ + k i₃ : ℤ) : ℂ) * x * Complex.I)) :=
      continuous_const.mul (Complex.continuous_exp.comp (by fun_prop))
    have hint1 := integral_finset_sum_torus S (fun i₁ x ↦ ∑ i₂ ∈ S, ∑ i₃ ∈ S,
        (a i₁ * a i₂ * a i₃) * Complex.exp (((k i₁ + k i₂ + k i₃ : ℤ) : ℂ) * x * Complex.I))
      fun i₁ _ ↦ (continuous_finset_sum_torus S _ fun i₂ _ ↦
        continuous_finset_sum_torus S _ fun i₃ _ ↦ hcont3 i₁ i₂ i₃).intervalIntegrable _ _
    rw [hint1, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i₁ _ ↦ ?_
    have hint2 := integral_finset_sum_torus S (fun i₂ x ↦ ∑ i₃ ∈ S,
        (a i₁ * a i₂ * a i₃) * Complex.exp (((k i₁ + k i₂ + k i₃ : ℤ) : ℂ) * x * Complex.I))
      fun i₂ _ ↦ (continuous_finset_sum_torus S _ fun i₃ _ ↦ hcont3 i₁ i₂ i₃).intervalIntegrable _ _
    rw [hint2, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i₂ _ ↦ ?_
    have hint3 := integral_finset_sum_torus S (fun i₃ x ↦
        (a i₁ * a i₂ * a i₃) * Complex.exp (((k i₁ + k i₂ + k i₃ : ℤ) : ℂ) * x * Complex.I))
      fun i₃ _ ↦ (hcont3 i₁ i₂ i₃).intervalIntegrable _ _
    rw [hint3, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i₃ _ ↦ ?_
    rw [intervalIntegral.integral_const_mul]
    split_ifs with hm
    · rw [hm]; simp [mul_comm]
    · rw [integral_exp_int_mul_eq_zero hm, mul_zero, mul_zero]
  rw [main]
  congr 1
  refine Finset.sum_congr rfl fun i₁ _ ↦ Finset.sum_congr rfl fun i₂ _ ↦
    Finset.sum_congr rfl fun i₃ _ ↦ ?_
  split_ifs
  · ring
  · rfl

/-- Helper: conjugate of `exp_triangle_product`. -/
private lemma exp_triangle_product_conj (r s : ℕ) (t : ℝ) :
    (Complex.exp (-((r : ℂ) * t * Complex.I)) - 1) *
      (Complex.exp (-((s : ℂ) * t * Complex.I)) - 1) *
      (Complex.exp (((r + s : ℕ) : ℂ) * t * Complex.I) - 1) =
    -(2 * Complex.I *
      ((Real.sin ((r : ℝ) * t) + Real.sin ((s : ℝ) * t) -
        Real.sin (((r + s : ℕ) : ℝ) * t) : ℝ) : ℂ)) := by
  have hexp_conj (a : ℝ) :
      starRingEnd ℂ (Complex.exp ((a : ℂ) * Complex.I)) =
        Complex.exp (-((a : ℂ) * Complex.I)) := by
    rw [← Complex.exp_conj]
    congr 1
    simp [Complex.conj_I]
  have hconj := congrArg (starRingEnd ℂ) (exp_triangle_product r s t)
  simp only [map_mul, map_sub, map_one, map_ofNat, Complex.conj_I, Complex.conj_ofReal] at hconj
  have hr_c : starRingEnd ℂ (Complex.exp ((r : ℂ) * t * Complex.I)) =
      Complex.exp (-((r : ℂ) * t * Complex.I)) := by
    simpa [mul_assoc] using hexp_conj ((r : ℝ) * t)
  have hs_c : starRingEnd ℂ (Complex.exp ((s : ℂ) * t * Complex.I)) =
      Complex.exp (-((s : ℂ) * t * Complex.I)) := by
    simpa [mul_assoc] using hexp_conj ((s : ℝ) * t)
  have hrs_c : starRingEnd ℂ (Complex.exp (-(((r + s : ℕ) : ℂ) * t * Complex.I))) =
      Complex.exp (((r + s : ℕ) : ℂ) * t * Complex.I) := by
    simpa [mul_assoc, neg_neg] using hexp_conj (-(((r + s : ℕ) : ℝ) * t))
  rw [hr_c, hs_c, hrs_c] at hconj
  linear_combination hconj

private def resSixSet : Finset (Fin 6 × Fin 6 × Fin 6) := {
  (0, 2, 5), (0, 5, 2), (2, 0, 5), (2, 5, 0), (5, 0, 2), (5, 2, 0),
  (1, 3, 4), (1, 4, 3), (3, 1, 4), (3, 4, 1), (4, 1, 3), (4, 3, 1),
  (0, 0, 3), (0, 3, 0), (3, 0, 0), (1, 1, 2), (1, 2, 1), (2, 1, 1)
}

private def resFourSet : Finset (Fin 4 × Fin 4 × Fin 4) := {
  (0, 0, 3), (0, 3, 0), (3, 0, 0), (1, 1, 2), (1, 2, 1), (2, 1, 1)
}

private lemma resSix_small (r : Fin 4) (hr : 1 ≤ r.1) (i₁ i₂ i₃ : Fin 6)
    (h : let k : Fin 6 → ℤ := ![(r.1 : ℤ), -(r.1 : ℤ), r.1 + 1, -(r.1 + 1),
           r.1 + (r.1 + 1), -(r.1 + (r.1 + 1))]
         k i₁ + k i₂ + k i₃ = 0) :
    (i₁, i₂, i₃) ∈ resSixSet := by
  revert hr i₁ i₂ i₃ h
  fin_cases r <;> decide

private lemma resSix_large (i₁ i₂ i₃ : Fin 6)
    (ha : (![1, -1, 1, -1, 2, -2] : Fin 6 → ℤ) i₁ +
          (![1, -1, 1, -1, 2, -2] : Fin 6 → ℤ) i₂ +
          (![1, -1, 1, -1, 2, -2] : Fin 6 → ℤ) i₃ = 0)
    (hb : (![0, 0, 1, -1, 1, -1] : Fin 6 → ℤ) i₁ +
          (![0, 0, 1, -1, 1, -1] : Fin 6 → ℤ) i₂ +
          (![0, 0, 1, -1, 1, -1] : Fin 6 → ℤ) i₃ = 0) :
    (i₁, i₂, i₃) ∈ resSixSet := by
  revert i₁ i₂ i₃ ha hb; decide

private lemma resFour_coeffs (i₁ i₂ i₃ : Fin 4)
    (ha : (![1, -1, 2, -2] : Fin 4 → ℤ) i₁ +
          (![1, -1, 2, -2] : Fin 4 → ℤ) i₂ +
          (![1, -1, 2, -2] : Fin 4 → ℤ) i₃ = 0) :
    (i₁, i₂, i₃) ∈ resFourSet := by
  revert i₁ i₂ i₃ ha; decide

/-- Explicit resonance classification for the 6-frequency balanced set
`![r, -r, r + 1, -(r + 1), r + (r + 1), -(r + (r + 1))]` with `1 ≤ r`. -/
private lemma res_six_ne_zero {r : ℤ} (hr : 1 ≤ r) :
    let k : Fin 6 → ℤ := ![r, -r, r + 1, -(r + 1), r + (r + 1), -(r + (r + 1))]
    ∀ i₁ i₂ i₃ : Fin 6, (i₁, i₂, i₃) ∉ resSixSet → k i₁ + k i₂ + k i₃ ≠ 0 := by
  intro k i₁ i₂ i₃ hmem hk0
  refine hmem ?_
  by_cases hr4 : r < 4
  · let r0 : Fin 4 := ⟨r.toNat, by omega⟩
    have hr0_eq : (r0.1 : ℤ) = r := by dsimp [r0]; omega
    have h0 : (let k' : Fin 6 → ℤ := ![(r0.1 : ℤ), -(r0.1 : ℤ), r0.1 + 1, -(r0.1 + 1),
          r0.1 + (r0.1 + 1), -(r0.1 + (r0.1 + 1))]
        k' i₁ + k' i₂ + k' i₃ = 0) := by
      simpa only [k, hr0_eq] using hk0
    exact resSix_small r0 (by dsimp [r0]; omega) i₁ i₂ i₃ h0
  · let a : Fin 6 → ℤ := ![1, -1, 1, -1, 2, -2]
    let b : Fin 6 → ℤ := ![0, 0, 1, -1, 1, -1]
    have hkab (i : Fin 6) : k i = a i * r + b i := by
      fin_cases i <;> simp [k, a, b] <;> ring
    have hsum : (a i₁ + a i₂ + a i₃) * r + (b i₁ + b i₂ + b i₃) = 0 := by
      rw [hkab i₁, hkab i₂, hkab i₃] at hk0; linarith
    have hb (i : Fin 6) : -1 ≤ b i ∧ b i ≤ 1 := by fin_cases i <;> simp [b]
    have hba_ge : -3 ≤ b i₁ + b i₂ + b i₃ := by linarith [hb i₁, hb i₂, hb i₃]
    have hba_le : b i₁ + b i₂ + b i₃ ≤ 3 := by linarith [hb i₁, hb i₂, hb i₃]
    have ha0 : a i₁ + a i₂ + a i₃ = 0 := by
      by_contra hane
      rcases lt_or_gt_of_ne hane with ha_neg | ha_pos <;> nlinarith
    have hb0 : b i₁ + b i₂ + b i₃ = 0 := by
      rw [ha0, zero_mul, zero_add] at hsum; exact hsum
    exact resSix_large i₁ i₂ i₃ ha0 hb0

private lemma res_four_ne_zero {r : ℤ} (hr : 1 ≤ r) :
    let k : Fin 4 → ℤ := ![r, -r, 2 * r, -(2 * r)]
    ∀ i₁ i₂ i₃ : Fin 4, (i₁, i₂, i₃) ∉ resFourSet → k i₁ + k i₂ + k i₃ ≠ 0 := by
  intro k i₁ i₂ i₃ hmem hk0
  refine hmem ?_
  let a : Fin 4 → ℤ := ![1, -1, 2, -2]
  have hka (i : Fin 4) : k i = a i * r := by fin_cases i <;> simp [k, a]
  have ha0 : a i₁ + a i₂ + a i₃ = 0 := by
    rw [hka i₁, hka i₂, hka i₃] at hk0; nlinarith
  exact resFour_coeffs i₁ i₂ i₃ ha0

/-- Helper: `(z + t)` exponential increment factorization. -/
private lemma exp_diff_factor (m : ℤ) (t z : ℝ) :
    Complex.exp ((m : ℂ) * (z + t) * Complex.I) - Complex.exp ((m : ℂ) * z * Complex.I) =
      (Complex.exp ((m : ℂ) * t * Complex.I) - 1) *
        Complex.exp ((m : ℂ) * z * Complex.I) := by
  have hadd : Complex.exp ((m : ℂ) * (z + t) * Complex.I) =
      Complex.exp ((m : ℂ) * t * Complex.I) * Complex.exp ((m : ℂ) * z * Complex.I) := by
    rw [← Complex.exp_add]; congr 1; ring
  rw [hadd]; ring

private def resTerm {n : ℕ} (k : Fin n → ℤ) (c : Fin n → ℂ) (t : ℝ)
    (i₁ i₂ i₃ : Fin n) : ℂ :=
  if k i₁ + k i₂ + k i₃ = 0 then
    c i₁ * c i₂ * c i₃ *
      (Complex.exp ((k i₁ : ℂ) * t * Complex.I) - 1) *
      (Complex.exp ((k i₂ : ℂ) * t * Complex.I) - 1) *
      (Complex.exp ((k i₃ : ℂ) * t * Complex.I) - 1)
  else 0

private lemma resTerm_perm6 {n : ℕ} (k : Fin n → ℤ) (c : Fin n → ℂ) (t : ℝ)
    (a b d : Fin n) (hk : k a + k b + k d = 0) {v : ℂ}
    (hv : c a * c b * c d *
        (Complex.exp ((k a : ℂ) * t * Complex.I) - 1) *
        (Complex.exp ((k b : ℂ) * t * Complex.I) - 1) *
        (Complex.exp ((k d : ℂ) * t * Complex.I) - 1) = v) :
    resTerm k c t a b d + resTerm k c t a d b + resTerm k c t b a d +
      resTerm k c t b d a + resTerm k c t d a b + resTerm k c t d b a = 6 * v := by
  have h1 : resTerm k c t a b d = v := by simp [resTerm, hk, hv]
  have h2 : resTerm k c t a d b = v := by
    have hk' : k a + k d + k b = 0 := by omega
    simp only [resTerm, hk', ↓reduceIte, ← hv]; ring
  have h3 : resTerm k c t b a d = v := by
    have hk' : k b + k a + k d = 0 := by omega
    simp only [resTerm, hk', ↓reduceIte, ← hv]; ring
  have h4 : resTerm k c t b d a = v := by
    have hk' : k b + k d + k a = 0 := by omega
    simp only [resTerm, hk', ↓reduceIte, ← hv]; ring
  have h5 : resTerm k c t d a b = v := by
    have hk' : k d + k a + k b = 0 := by omega
    simp only [resTerm, hk', ↓reduceIte, ← hv]; ring
  have h6 : resTerm k c t d b a = v := by
    have hk' : k d + k b + k a = 0 := by omega
    simp only [resTerm, hk', ↓reduceIte, ← hv]; ring
  rw [h1, h2, h3, h4, h5, h6]; ring

private lemma resTerm_perm3 {n : ℕ} (k : Fin n → ℤ) (c : Fin n → ℂ) (t : ℝ)
    (a d : Fin n) (hk : k a + k a + k d = 0) {v : ℂ}
    (hv : c a * c a * c d *
        (Complex.exp ((k a : ℂ) * t * Complex.I) - 1) *
        (Complex.exp ((k a : ℂ) * t * Complex.I) - 1) *
        (Complex.exp ((k d : ℂ) * t * Complex.I) - 1) = v) :
    resTerm k c t a a d + resTerm k c t a d a + resTerm k c t d a a = 3 * v := by
  have h1 : resTerm k c t a a d = v := by simp [resTerm, hk, hv]
  have h2 : resTerm k c t a d a = v := by
    have hk' : k a + k d + k a = 0 := by omega
    simp only [resTerm, hk', ↓reduceIte, ← hv]; ring
  have h3 : resTerm k c t d a a = v := by
    have hk' : k d + k a + k a = 0 := by omega
    simp only [resTerm, hk', ↓reduceIte, ← hv]; ring
  rw [h1, h2, h3]; ring

private lemma exp_diff_pair_cos (m : ℕ) (hm : (m : ℂ) ≠ 0) (t x : ℝ) :
    ((Real.cos ((m : ℝ) * (x + t)) / (m : ℝ) - Real.cos ((m : ℝ) * x) / (m : ℝ) : ℝ) : ℂ) =
      (1 / (2 * (m : ℂ))) * (Complex.exp ((m : ℂ) * t * Complex.I) - 1) *
          Complex.exp ((m : ℂ) * x * Complex.I) +
        (1 / (2 * (m : ℂ))) * (Complex.exp ((-((m : ℤ) : ℂ)) * t * Complex.I) - 1) *
          Complex.exp ((-((m : ℤ) : ℂ)) * x * Complex.I) := by
  have h1 := cos_div_eq_complex m hm (x + t)
  have h0 := cos_div_eq_complex m hm x
  have hp : Complex.exp ((m : ℂ) * ((x + t : ℝ) : ℂ) * Complex.I) -
      Complex.exp ((m : ℂ) * (x : ℂ) * Complex.I) =
      (Complex.exp ((m : ℂ) * t * Complex.I) - 1) * Complex.exp ((m : ℂ) * x * Complex.I) := by
    have h := exp_diff_factor (m : ℤ) t x
    push_cast at h ⊢; exact h
  have hn : Complex.exp (-((m : ℂ) * ((x + t : ℝ) : ℂ) * Complex.I)) -
      Complex.exp (-((m : ℂ) * (x : ℂ) * Complex.I)) =
      (Complex.exp ((-((m : ℤ) : ℂ)) * t * Complex.I) - 1) *
        Complex.exp ((-((m : ℤ) : ℂ)) * x * Complex.I) := by
    have h := exp_diff_factor (-(m : ℤ)) t x
    push_cast at h ⊢
    convert h using 3 <;> ring
  rw [Complex.ofReal_sub, h1, h0]
  push_cast at hp hn ⊢
  linear_combination (1 / (2 * (m : ℂ))) * hp + (1 / (2 * (m : ℂ))) * hn

private lemma exp_diff_pair_sin (m : ℕ) (hm : (m : ℂ) ≠ 0) (t x : ℝ) :
    ((Real.sin ((m : ℝ) * (x + t)) / (m : ℝ) - Real.sin ((m : ℝ) * x) / (m : ℝ) : ℝ) : ℂ) =
      (-(Complex.I / (2 * (m : ℂ)))) * (Complex.exp ((m : ℂ) * t * Complex.I) - 1) *
          Complex.exp ((m : ℂ) * x * Complex.I) +
        (Complex.I / (2 * (m : ℂ))) * (Complex.exp ((-((m : ℤ) : ℂ)) * t * Complex.I) - 1) *
          Complex.exp ((-((m : ℤ) : ℂ)) * x * Complex.I) := by
  have h1 := sin_div_eq_complex m hm (x + t)
  have h0 := sin_div_eq_complex m hm x
  have hp : Complex.exp ((m : ℂ) * ((x + t : ℝ) : ℂ) * Complex.I) -
      Complex.exp ((m : ℂ) * (x : ℂ) * Complex.I) =
      (Complex.exp ((m : ℂ) * t * Complex.I) - 1) * Complex.exp ((m : ℂ) * x * Complex.I) := by
    have h := exp_diff_factor (m : ℤ) t x
    push_cast at h ⊢; exact h
  have hn : Complex.exp (-((m : ℂ) * ((x + t : ℝ) : ℂ) * Complex.I)) -
      Complex.exp (-((m : ℂ) * (x : ℂ) * Complex.I)) =
      (Complex.exp ((-((m : ℤ) : ℂ)) * t * Complex.I) - 1) *
        Complex.exp ((-((m : ℤ) : ℂ)) * x * Complex.I) := by
    have h := exp_diff_factor (-(m : ℤ)) t x
    push_cast at h ⊢
    convert h using 3 <;> ring
  rw [Complex.ofReal_sub, h1, h0]
  push_cast at hp hn ⊢
  linear_combination (-(Complex.I / (2 * (m : ℂ)))) * hp + (Complex.I / (2 * (m : ℂ))) * hn

/-- Equation (`eq:cubic-atom`) / Lemma 2.3 (`lem:cubic-atoms`):
for every balanced pair $(r, s)$,
$\int_0^{2\pi} (\phi_{r,s}(x+t) - \phi_{r,s}(x))^3\,\frac{dx}{2\pi} = \lambda_{r,s} E_{r,s}(t)$. -/
theorem cubic_autocorrelation_atom {r s : ℕ} (hbal : IsBalancedPair r s) (t : ℝ) :
    (2 * Real.pi)⁻¹ * ∫ x : ℝ in (0 : ℝ)..(2 * Real.pi),
      (cubicAtomPhase r s (x + t) - cubicAtomPhase r s x) ^ 3 =
      cubicAtomCoeff r s * (triangleAtom r s).evalReal t := by
  rcases hbal with ⟨hr1, hrs, hsr⟩
  have hr_pos : 0 < r := hr1
  have hs_pos : 0 < s := hr1.trans hrs
  have hpi : (2 * Real.pi : ℂ) ≠ 0 := by norm_cast; exact Real.two_pi_pos.ne'
  rw [evalReal_triangleAtom hr1 hs_pos t]
  apply Complex.ofReal_injective
  push_cast
  have hint_cast :
      ((∫ x : ℝ in (0 : ℝ)..(2 * Real.pi),
          (cubicAtomPhase r s (x + t) - cubicAtomPhase r s x) ^ 3 : ℝ) : ℂ) =
        ∫ x : ℝ in (0 : ℝ)..(2 * Real.pi),
          ((cubicAtomPhase r s (x + t) - cubicAtomPhase r s x : ℝ) : ℂ) ^ 3 := by
    have hcont : Continuous (fun x : ℝ ↦
        (cubicAtomPhase r s (x + t) - cubicAtomPhase r s x) ^ 3) :=
      (((contDiff_cubicAtomPhase r s).continuous.comp (continuous_id.add continuous_const)).sub
        (contDiff_cubicAtomPhase r s).continuous).pow 3
    have hcomm := Complex.ofRealCLM.intervalIntegral_comp_comm
      (a := (0 : ℝ)) (b := 2 * Real.pi) (μ := volume)
      (hcont.intervalIntegrable 0 (2 * Real.pi))
    change ((∫ x : ℝ in (0 : ℝ)..(2 * Real.pi),
        (cubicAtomPhase r s (x + t) - cubicAtomPhase r s x) ^ 3 : ℝ) : ℂ) =
      ∫ x : ℝ in (0 : ℝ)..(2 * Real.pi),
        ((cubicAtomPhase r s (x + t) - cubicAtomPhase r s x : ℝ) : ℂ) ^ 3
    simpa [Complex.ofRealCLM_apply, Complex.ofReal_pow] using hcomm.symm
  rw [hint_cast]
  unfold cubicAtomPhase cubicAtomCoeff
  split_ifs with hlt
  · have hs_eq : s = r + 1 := by omega
    subst hs_eq
    have hrc : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hr_pos.ne'
    have hsc : ((r + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hrsc : ((r + (r + 1) : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    let k : Fin 6 → ℤ :=
      ![(r : ℤ), -(r : ℤ), (r : ℤ) + 1, -((r : ℤ) + 1),
        (r : ℤ) + ((r : ℤ) + 1), -((r : ℤ) + ((r : ℤ) + 1))]
    let c : Fin 6 → ℂ := ![
      1 / (2 * (r : ℂ)), 1 / (2 * (r : ℂ)),
      1 / (2 * ((r + 1 : ℕ) : ℂ)), 1 / (2 * ((r + 1 : ℕ) : ℂ)),
      -(Complex.I / (2 * ((r + (r + 1) : ℕ) : ℂ))),
      Complex.I / (2 * ((r + (r + 1) : ℕ) : ℂ))]
    have hdiff_eq (x : ℝ) :
        ((Real.cos ((r : ℝ) * (x + t)) / (r : ℝ) +
            Real.cos (((r + 1 : ℕ) : ℝ) * (x + t)) / ((r + 1 : ℕ) : ℝ) +
            Real.sin (((r + (r + 1) : ℕ) : ℝ) * (x + t)) / ((r + (r + 1) : ℕ) : ℝ) -
          (Real.cos ((r : ℝ) * x) / (r : ℝ) +
            Real.cos (((r + 1 : ℕ) : ℝ) * x) / ((r + 1 : ℕ) : ℝ) +
            Real.sin (((r + (r + 1) : ℕ) : ℝ) * x) / ((r + (r + 1) : ℕ) : ℝ)) : ℝ) : ℂ) =
          ∑ i : Fin 6, c i * (Complex.exp ((k i : ℂ) * t * Complex.I) - 1) *
            Complex.exp ((k i : ℂ) * x * Complex.I) := by
      have p1 := exp_diff_pair_cos r hrc t x
      have p2 := exp_diff_pair_cos (r + 1) hsc t x
      have p3 := exp_diff_pair_sin (r + (r + 1)) hrsc t x
      rw [Fin.sum_univ_six]
      simp only [k, c, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      have hlhs : ((Real.cos ((r : ℝ) * (x + t)) / (r : ℝ) +
            Real.cos (((r + 1 : ℕ) : ℝ) * (x + t)) / ((r + 1 : ℕ) : ℝ) +
            Real.sin (((r + (r + 1) : ℕ) : ℝ) * (x + t)) / ((r + (r + 1) : ℕ) : ℝ) -
          (Real.cos ((r : ℝ) * x) / (r : ℝ) +
            Real.cos (((r + 1 : ℕ) : ℝ) * x) / ((r + 1 : ℕ) : ℝ) +
            Real.sin (((r + (r + 1) : ℕ) : ℝ) * x) / ((r + (r + 1) : ℕ) : ℝ)) : ℝ) : ℂ) =
          ((Real.cos ((r : ℝ) * (x + t)) / (r : ℝ) - Real.cos ((r : ℝ) * x) / (r : ℝ) : ℝ) : ℂ) +
          ((Real.cos (((r + 1 : ℕ) : ℝ) * (x + t)) / ((r + 1 : ℕ) : ℝ) -
            Real.cos (((r + 1 : ℕ) : ℝ) * x) / ((r + 1 : ℕ) : ℝ) : ℝ) : ℂ) +
          ((Real.sin (((r + (r + 1) : ℕ) : ℝ) * (x + t)) / ((r + (r + 1) : ℕ) : ℝ) -
            Real.sin (((r + (r + 1) : ℕ) : ℝ) * x) / ((r + (r + 1) : ℕ) : ℝ) : ℝ) : ℂ) := by
        push_cast; ring
      rw [hlhs, p1, p2, p3]
      push_cast
      ring
    simp_rw [hdiff_eq]
    rw [integral_fourier_sum_cube Finset.univ k c t, ← mul_assoc, inv_mul_cancel₀ hpi, one_mul]
    have hsplit_sum :
        (∑ i₁ : Fin 6, ∑ i₂ : Fin 6, ∑ i₃ : Fin 6, resTerm k c t i₁ i₂ i₃) =
          (resTerm k c t 0 2 5 + resTerm k c t 0 5 2 + resTerm k c t 2 0 5 +
            resTerm k c t 2 5 0 + resTerm k c t 5 0 2 + resTerm k c t 5 2 0) +
          (resTerm k c t 1 3 4 + resTerm k c t 1 4 3 + resTerm k c t 3 1 4 +
            resTerm k c t 3 4 1 + resTerm k c t 4 1 3 + resTerm k c t 4 3 1) +
          ((resTerm k c t 0 0 3 + resTerm k c t 0 3 0 + resTerm k c t 3 0 0) +
            (resTerm k c t 1 1 2 + resTerm k c t 1 2 1 + resTerm k c t 2 1 1)) := by
      have hk_nz {i₁ i₂ i₃ : Fin 6} (hmem : (i₁, i₂, i₃) ∉ resSixSet) :
          resTerm k c t i₁ i₂ i₃ = 0 :=
        ite_eq_right_iff.mpr fun hk0 ↦
          False.elim (res_six_ne_zero (by exact_mod_cast hr_pos : (1 : ℤ) ≤ r) i₁ i₂ i₃ hmem hk0)
      have hsum_eq :
          (∑ p ∈ (Finset.univ : Finset (Fin 6 × Fin 6 × Fin 6)),
            resTerm k c t p.1 p.2.1 p.2.2) =
            (resTerm k c t 0 2 5 + resTerm k c t 0 5 2 + resTerm k c t 2 0 5 +
              resTerm k c t 2 5 0 + resTerm k c t 5 0 2 + resTerm k c t 5 2 0) +
            (resTerm k c t 1 3 4 + resTerm k c t 1 4 3 + resTerm k c t 3 1 4 +
              resTerm k c t 3 4 1 + resTerm k c t 4 1 3 + resTerm k c t 4 3 1) +
            ((resTerm k c t 0 0 3 + resTerm k c t 0 3 0 + resTerm k c t 3 0 0) +
              (resTerm k c t 1 1 2 + resTerm k c t 1 2 1 + resTerm k c t 2 1 1)) := by
        rw [← Finset.sum_subset (Finset.subset_univ resSixSet) (fun p _ hp ↦ hk_nz hp)]
        simp only [resSixSet]
        repeat rw [Finset.sum_insert (by decide)]
        rw [Finset.sum_singleton]; ring
      have huniv :
          (∑ p ∈ (Finset.univ : Finset (Fin 6 × Fin 6 × Fin 6)),
            resTerm k c t p.1 p.2.1 p.2.2) =
            ∑ i₁ : Fin 6, ∑ i₂ : Fin 6, ∑ i₃ : Fin 6, resTerm k c t i₁ i₂ i₃ := by
        rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type']
        exact Fintype.sum_equiv (Equiv.prodAssoc _ _ _).symm _ _ fun _ ↦ rfl
      exact huniv.symm.trans hsum_eq
    have hRR_cancel :
        (resTerm k c t 0 0 3 + resTerm k c t 0 3 0 + resTerm k c t 3 0 0) +
          (resTerm k c t 1 1 2 + resTerm k c t 1 2 1 + resTerm k c t 2 1 1) = 0 := by
      by_cases hr_one : r = 1
      · subst hr_one
        have hE1 : (Complex.exp ((1 : ℂ) * t * Complex.I) - 1) *
            (Complex.exp ((1 : ℂ) * t * Complex.I) - 1) *
            (Complex.exp (-(((1 + 1 : ℕ) : ℂ) * t * Complex.I)) - 1) =
            2 * Complex.I * ((Real.sin ((1 : ℝ) * t) + Real.sin ((1 : ℝ) * t) -
              Real.sin (((1 + 1 : ℕ) : ℝ) * t) : ℝ) : ℂ) := by
          convert exp_triangle_product 1 1 t using 2 <;> norm_num
        have hE2 : (Complex.exp (-((1 : ℂ) * t * Complex.I)) - 1) *
            (Complex.exp (-((1 : ℂ) * t * Complex.I)) - 1) *
            (Complex.exp (((1 + 1 : ℕ) : ℂ) * t * Complex.I) - 1) =
            -(2 * Complex.I * ((Real.sin ((1 : ℝ) * t) + Real.sin ((1 : ℝ) * t) -
              Real.sin (((1 + 1 : ℕ) : ℝ) * t) : ℝ) : ℂ)) := by
          convert exp_triangle_product_conj 1 1 t using 2 <;> norm_num
        have hp := resTerm_perm3 k c t 0 3 (by decide)
          (v := (1 / 16 : ℂ) * ((Complex.exp ((1 : ℂ) * t * Complex.I) - 1) *
            (Complex.exp ((1 : ℂ) * t * Complex.I) - 1) *
            (Complex.exp (-(((1 + 1 : ℕ) : ℂ) * t * Complex.I)) - 1)))
          (by dsimp [k, c]; norm_num; ring)
        have hm := resTerm_perm3 k c t 1 2 (by decide)
          (v := (1 / 16 : ℂ) * ((Complex.exp (-((1 : ℂ) * t * Complex.I)) - 1) *
            (Complex.exp (-((1 : ℂ) * t * Complex.I)) - 1) *
            (Complex.exp (((1 + 1 : ℕ) : ℂ) * t * Complex.I) - 1)))
          (by dsimp [k, c]; norm_num; ring)
        rw [hp, hm, hE1, hE2]; ring
      · have hk003 : k 0 + k 0 + k 3 ≠ 0 := by simp [k]; omega
        have hk030 : k 0 + k 3 + k 0 ≠ 0 := by simp [k]; omega
        have hk300 : k 3 + k 0 + k 0 ≠ 0 := by simp [k]; omega
        have hk112 : k 1 + k 1 + k 2 ≠ 0 := by simp [k]; omega
        have hk121 : k 1 + k 2 + k 1 ≠ 0 := by simp [k]; omega
        have hk211 : k 2 + k 1 + k 1 ≠ 0 := by simp [k]; omega
        simp [resTerm, hk003, hk030, hk300, hk112, hk121, hk211]
    let cp : ℂ := (1 / (2 * (r : ℂ))) * (1 / (2 * ((r + 1 : ℕ) : ℂ))) *
      (Complex.I / (2 * ((r + (r + 1) : ℕ) : ℂ)))
    let ep : ℂ := (Complex.exp ((r : ℂ) * t * Complex.I) - 1) *
      (Complex.exp (((r + 1 : ℕ) : ℂ) * t * Complex.I) - 1) *
      (Complex.exp (-(((r + (r + 1) : ℕ) : ℂ) * t * Complex.I)) - 1)
    let em : ℂ := (Complex.exp (-((r : ℂ) * t * Complex.I)) - 1) *
      (Complex.exp (-(((r + 1 : ℕ) : ℂ) * t * Complex.I)) - 1) *
      (Complex.exp (((r + (r + 1) : ℕ) : ℂ) * t * Complex.I) - 1)
    have hp := resTerm_perm6 k c t 0 2 5 (by dsimp [k]; omega) (v := cp * ep)
      (by simp [k, c, cp, ep, add_mul, mul_add]; ring)
    have hm := resTerm_perm6 k c t 1 3 4 (by dsimp [k]; omega) (v := -cp * em)
      (by simp [k, c, cp, em, add_mul, mul_add]; ring)
    change (∑ i₁ : Fin 6, ∑ i₂ : Fin 6, ∑ i₃ : Fin 6, resTerm k c t i₁ i₂ i₃) = _
    rw [hsplit_sum, hRR_cancel, add_zero, hp, hm]
    set E : ℂ := ((Real.sin ((r : ℝ) * t) + Real.sin (((r + 1 : ℕ) : ℝ) * t) -
      Real.sin (((r + (r + 1) : ℕ) : ℝ) * t) : ℝ) : ℂ)
    have hep : ep = 2 * Complex.I * E := exp_triangle_product r (r + 1) t
    have hem : em = -(2 * Complex.I * E) := exp_triangle_product_conj r (r + 1) t
    rw [hep, hem]
    dsimp [cp]
    have hcoeff :
        6 * (1 / (2 * (r : ℂ)) * (1 / (2 * ((r + 1 : ℕ) : ℂ))) *
            (Complex.I / (2 * ((r + (r + 1) : ℕ) : ℂ))) * (2 * Complex.I)) +
          6 * (-(1 / (2 * (r : ℂ)) * (1 / (2 * ((r + 1 : ℕ) : ℂ))) *
            (Complex.I / (2 * ((r + (r + 1) : ℕ) : ℂ)))) * -(2 * Complex.I)) =
          (-3 : ℂ) / ((r : ℂ) * ((r + 1 : ℕ) : ℂ) * ((r + (r + 1) : ℕ) : ℂ)) := by
      field_simp [hrc, hsc, hrsc]
      rw [Complex.I_sq]; ring
    have hlhs_E : 6 * (1 / (2 * (r : ℂ)) * (1 / (2 * ((r + 1 : ℕ) : ℂ))) *
          (Complex.I / (2 * ((r + (r + 1) : ℕ) : ℂ))) * (2 * Complex.I * E)) +
        6 * (-(1 / (2 * (r : ℂ)) * (1 / (2 * ((r + 1 : ℕ) : ℂ))) *
          (Complex.I / (2 * ((r + (r + 1) : ℕ) : ℂ)))) * -(2 * Complex.I * E)) =
        (6 * (1 / (2 * (r : ℂ)) * (1 / (2 * ((r + 1 : ℕ) : ℂ))) *
            (Complex.I / (2 * ((r + (r + 1) : ℕ) : ℂ))) * (2 * Complex.I)) +
          6 * (-(1 / (2 * (r : ℂ)) * (1 / (2 * ((r + 1 : ℕ) : ℂ))) *
            (Complex.I / (2 * ((r + (r + 1) : ℕ) : ℂ)))) * -(2 * Complex.I))) * E := by
      ring
    rw [hlhs_E, hcoeff]
    have hrhs : ((-3 / ((r : ℝ) * ((r + 1 : ℕ) : ℝ) * ((r + (r + 1) : ℕ) : ℝ)) : ℝ) : ℂ) *
        (Complex.sin ((r : ℂ) * t) + Complex.sin (((r + 1 : ℕ) : ℂ) * t) -
          Complex.sin (((r : ℂ) + ((r + 1 : ℕ) : ℂ)) * t)) =
        ((-3 : ℂ) / ((r : ℂ) * ((r + 1 : ℕ) : ℂ) * ((r + (r + 1) : ℕ) : ℂ))) * E := by
      dsimp [E]
      simp only [Complex.ofReal_sub, Complex.ofReal_add, Complex.ofReal_sin,
        Complex.ofReal_mul, Complex.ofReal_natCast, Complex.ofReal_div, Complex.ofReal_neg,
        Complex.ofReal_ofNat]
      push_cast; rfl
    exact hrhs.symm
  · have hs_eq : s = r := by omega
    rw [hs_eq]
    have hrc : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hr_pos.ne'
    have h2rc : ((2 * r : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    let k : Fin 4 → ℤ := ![(r : ℤ), -(r : ℤ), 2 * (r : ℤ), -(2 * (r : ℤ))]
    let c : Fin 4 → ℂ := ![
      1 / (2 * (r : ℂ)), 1 / (2 * (r : ℂ)),
      -(Complex.I / (2 * ((2 * r : ℕ) : ℂ))), Complex.I / (2 * ((2 * r : ℕ) : ℂ))]
    have hdiff_eq (x : ℝ) :
        ((Real.cos ((r : ℝ) * (x + t)) / (r : ℝ) +
            Real.sin (((2 * r : ℕ) : ℝ) * (x + t)) / ((2 * r : ℕ) : ℝ) -
          (Real.cos ((r : ℝ) * x) / (r : ℝ) +
            Real.sin (((2 * r : ℕ) : ℝ) * x) / ((2 * r : ℕ) : ℝ)) : ℝ) : ℂ) =
          ∑ i : Fin 4, c i * (Complex.exp ((k i : ℂ) * t * Complex.I) - 1) *
            Complex.exp ((k i : ℂ) * x * Complex.I) := by
      have p1 := exp_diff_pair_cos r hrc t x
      have p2 := exp_diff_pair_sin (2 * r) h2rc t x
      rw [Fin.sum_univ_four]
      simp only [k, c, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      have hlhs : ((Real.cos ((r : ℝ) * (x + t)) / (r : ℝ) +
            Real.sin (((2 * r : ℕ) : ℝ) * (x + t)) / ((2 * r : ℕ) : ℝ) -
          (Real.cos ((r : ℝ) * x) / (r : ℝ) +
            Real.sin (((2 * r : ℕ) : ℝ) * x) / ((2 * r : ℕ) : ℝ)) : ℝ) : ℂ) =
          ((Real.cos ((r : ℝ) * (x + t)) / (r : ℝ) - Real.cos ((r : ℝ) * x) / (r : ℝ) : ℝ) : ℂ) +
          ((Real.sin (((2 * r : ℕ) : ℝ) * (x + t)) / ((2 * r : ℕ) : ℝ) -
            Real.sin (((2 * r : ℕ) : ℝ) * x) / ((2 * r : ℕ) : ℝ) : ℝ) : ℂ) := by
        push_cast; ring
      rw [hlhs, p1, p2]
      push_cast
      ring
    simp_rw [hdiff_eq]
    rw [integral_fourier_sum_cube Finset.univ k c t, ← mul_assoc, inv_mul_cancel₀ hpi, one_mul]
    have hsplit_sum :
        (∑ i₁ : Fin 4, ∑ i₂ : Fin 4, ∑ i₃ : Fin 4, resTerm k c t i₁ i₂ i₃) =
          (resTerm k c t 0 0 3 + resTerm k c t 0 3 0 + resTerm k c t 3 0 0) +
          (resTerm k c t 1 1 2 + resTerm k c t 1 2 1 + resTerm k c t 2 1 1) := by
      have hk_nz {i₁ i₂ i₃ : Fin 4} (hmem : (i₁, i₂, i₃) ∉ resFourSet) :
          resTerm k c t i₁ i₂ i₃ = 0 :=
        ite_eq_right_iff.mpr fun hk0 ↦
          False.elim (res_four_ne_zero (by exact_mod_cast hr_pos : (1 : ℤ) ≤ r) i₁ i₂ i₃ hmem hk0)
      have hsum_eq :
          (∑ p ∈ (Finset.univ : Finset (Fin 4 × Fin 4 × Fin 4)),
            resTerm k c t p.1 p.2.1 p.2.2) =
            (resTerm k c t 0 0 3 + resTerm k c t 0 3 0 + resTerm k c t 3 0 0) +
            (resTerm k c t 1 1 2 + resTerm k c t 1 2 1 + resTerm k c t 2 1 1) := by
        rw [← Finset.sum_subset (Finset.subset_univ resFourSet) (fun p _ hp ↦ hk_nz hp)]
        simp only [resFourSet]
        repeat rw [Finset.sum_insert (by decide)]
        rw [Finset.sum_singleton]; ring
      have huniv :
          (∑ p ∈ (Finset.univ : Finset (Fin 4 × Fin 4 × Fin 4)),
            resTerm k c t p.1 p.2.1 p.2.2) =
            ∑ i₁ : Fin 4, ∑ i₂ : Fin 4, ∑ i₃ : Fin 4, resTerm k c t i₁ i₂ i₃ := by
        rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type']
        exact Fintype.sum_equiv (Equiv.prodAssoc _ _ _).symm _ _ fun _ ↦ rfl
      exact huniv.symm.trans hsum_eq
    let cp : ℂ := (1 / (2 * (r : ℂ))) * (1 / (2 * (r : ℂ))) *
      (Complex.I / (2 * ((2 * r : ℕ) : ℂ)))
    let ep : ℂ := (Complex.exp ((r : ℂ) * t * Complex.I) - 1) *
      (Complex.exp ((r : ℂ) * t * Complex.I) - 1) *
      (Complex.exp (-(((r + r : ℕ) : ℂ) * t * Complex.I)) - 1)
    let em : ℂ := (Complex.exp (-((r : ℂ) * t * Complex.I)) - 1) *
      (Complex.exp (-((r : ℂ) * t * Complex.I)) - 1) *
      (Complex.exp (((r + r : ℕ) : ℂ) * t * Complex.I) - 1)
    have hp := resTerm_perm3 k c t 0 3 (by dsimp [k]; omega) (v := cp * ep)
      (by simp [k, c, cp, ep, add_mul, mul_add, two_mul]; ring)
    have hm := resTerm_perm3 k c t 1 2 (by dsimp [k]; omega) (v := -cp * em)
      (by simp [k, c, cp, em, add_mul, mul_add, two_mul]; ring)
    change (∑ i₁ : Fin 4, ∑ i₂ : Fin 4, ∑ i₃ : Fin 4, resTerm k c t i₁ i₂ i₃) = _
    rw [hsplit_sum, hp, hm]
    set E : ℂ := ((Real.sin ((r : ℝ) * t) + Real.sin ((r : ℝ) * t) -
      Real.sin (((r + r : ℕ) : ℝ) * t) : ℝ) : ℂ)
    have hep : ep = 2 * Complex.I * E := exp_triangle_product r r t
    have hem : em = -(2 * Complex.I * E) := exp_triangle_product_conj r r t
    rw [hep, hem]
    dsimp [cp]
    have hcoeff :
        3 * (1 / (2 * (r : ℂ)) * (1 / (2 * (r : ℂ))) *
            (Complex.I / (2 * ((2 * r : ℕ) : ℂ))) * (2 * Complex.I)) +
          3 * (-(1 / (2 * (r : ℂ)) * (1 / (2 * (r : ℂ))) *
            (Complex.I / (2 * ((2 * r : ℕ) : ℂ)))) * -(2 * Complex.I)) =
          (-3 : ℂ) / (4 * (r : ℂ) ^ 3) := by
      field_simp [hrc, h2rc]
      rw [Complex.I_sq]; push_cast; ring
    have hlhs_E : 3 * (1 / (2 * (r : ℂ)) * (1 / (2 * (r : ℂ))) *
          (Complex.I / (2 * ((2 * r : ℕ) : ℂ))) * (2 * Complex.I * E)) +
        3 * (-(1 / (2 * (r : ℂ)) * (1 / (2 * (r : ℂ))) *
          (Complex.I / (2 * ((2 * r : ℕ) : ℂ)))) * -(2 * Complex.I * E)) =
        (3 * (1 / (2 * (r : ℂ)) * (1 / (2 * (r : ℂ))) *
            (Complex.I / (2 * ((2 * r : ℕ) : ℂ))) * (2 * Complex.I)) +
          3 * (-(1 / (2 * (r : ℂ)) * (1 / (2 * (r : ℂ))) *
            (Complex.I / (2 * ((2 * r : ℕ) : ℂ)))) * -(2 * Complex.I))) * E := by
      ring
    rw [hlhs_E, hcoeff]
    have hrhs : ((-3 / (4 * (r : ℝ) ^ 3) : ℝ) : ℂ) *
        (Complex.sin ((r : ℂ) * t) + Complex.sin ((r : ℂ) * t) -
          Complex.sin (((r : ℂ) + (r : ℂ)) * t)) =
        ((-3 : ℂ) / (4 * (r : ℂ) ^ 3)) * E := by
      dsimp [E]
      simp only [Complex.ofReal_sub, Complex.ofReal_add, Complex.ofReal_sin,
        Complex.ofReal_mul, Complex.ofReal_natCast, Complex.ofReal_div, Complex.ofReal_neg,
        Complex.ofReal_ofNat, Complex.ofReal_pow]
      push_cast; rfl
    exact hrhs.symm

end Papers.arxiv_2607_25862
