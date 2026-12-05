module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. R. Holcombe, "A Regularised Wallis
   Hierarchy", arXiv:2606.23973, https://arxiv.org/abs/2606.23973. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.NumberTheory.Harmonic.EulerMascheroni
public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import TauCeti.Analysis.SpecialFunctions.Gamma.Real

import PaperLib.Analysis.SpecialFunctions.BarnesG
import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Dougall
import PaperLib.Analysis.SpecialFunctions.LogGammaFourier
import PaperLib.Analysis.SpecialFunctions.Polygamma
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.NumberTheory.LSeries.Deriv
import Mathlib.NumberTheory.LSeries.Dirichlet
import TauCeti.Analysis.SpecialFunctions.Gamma.GaussSeries

/-!
# Analytical Log-Gamma and Digamma Moments and Odd-Zeta Generating Series

This module formalizes under standard Lean axioms the special-function generating series,
unit-interval polynomial-trigonometric moments, digamma moments $M_k$, and log-Gamma moments $L_p$
used to evaluate the regularised Wallis hierarchy.

## Main declarations

* `Papers.arxiv_2606_23973.integral_pow_mul_cos_two_pi_mul`,
  `Papers.arxiv_2606_23973.integral_pow_mul_sin_two_pi_mul`: finite factorial evaluations of
  $\int_0^1 x^p \cos(2\pi k x)\,dx$ and $\int_0^1 x^p \sin(2\pi k x)\,dx$ for $k \ge 1$.
* `Papers.arxiv_2606_23973.hasSum_log_Gamma_one_add`,
  `Papers.arxiv_2606_23973.log_Gamma_one_add_eq_tsum`: Taylor expansion of $\log\Gamma(1 + x)$ on
  $|x| < 1$.
* `Papers.arxiv_2606_23973.hasSum_zeta_odd_mul_pow`,
  `Papers.arxiv_2606_23973.tsum_zeta_odd_mul_pow`,
  `Papers.arxiv_2606_23973.hasSum_zeta_odd_sub_one_mul_pow`,
  `Papers.arxiv_2606_23973.tsum_zeta_odd_sub_one_mul_pow`: digamma generating series for
  $\sum_{r \ge 1} \zeta(2r + 1) x^{2r}$ and $\sum_{r \ge 1} (\zeta(2r + 1) - 1) x^{2r}$ on
  $|x| < 1$.
* `Papers.arxiv_2606_23973.digammaMoment`, `Papers.arxiv_2606_23973.logGammaMoment`,
  `Papers.arxiv_2606_23973.digammaMoment_zero`, `Papers.arxiv_2606_23973.logGammaMoment_zero`,
  `Papers.arxiv_2606_23973.digammaMoment_of_pos`,
  `Papers.arxiv_2606_23973.logGammaMoment_eq_closed_form`: moments $M_k$ and $L_p$, base values,
  reduction of $M_k$ ($k \ge 1$) to $L_{k - 1}$, and closed finite evaluation of $L_p$ in terms of
  $\gamma$, $\log 2$, $\log \pi$, odd zeta values $\zeta(2\ell + 1)$, and even zeta derivatives
  $\zeta'(2\ell + 2)$.

## Source correspondence

* `regularised_wallis_hierarchy.tex`, Section 3 ("Evaluation of the
  two branches"):
  - Unit-interval polynomial-trigonometric moments underlying lines 231–239 and 356–390:
    `integral_pow_mul_cos_two_pi_mul`, `integral_pow_mul_sin_two_pi_mul`.
  - Lines 279–298 ($\log\Gamma(1 + x)$ Taylor series and odd-zeta digamma generating functions):
    `hasSum_log_Gamma_one_add`, `log_Gamma_one_add_eq_tsum`, `hasSum_zeta_odd_mul_pow`,
    `tsum_zeta_odd_mul_pow`, `hasSum_zeta_odd_sub_one_mul_pow`,
    `tsum_zeta_odd_sub_one_mul_pow`.
  - Lines 320–391 (definitions of $M_k$ and $L_p$, $M_0 = \gamma$, recurrence for $M_k$, and
    closed finite formula for $L_p$ via Kummer's Fourier expansion): `digammaMoment`,
    `digammaMoment_def`, `logGammaMoment`, `logGammaMoment_def`, `digammaMoment_zero`,
    `logGammaMoment_zero`, `digammaMoment_of_pos`, `logGammaMoment_eq_closed_form`.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory Set Topology

namespace Papers.arxiv_2606_23973

/-! ### Part 1: Unit-interval polynomial-trigonometric moments -/

private lemma sin_two_pi_nat (n : ℕ) : Real.sin (2 * Real.pi * (n : ℝ)) = 0 := by
  rw [show 2 * Real.pi * (n : ℝ) = ((2 * n : ℕ) : ℝ) * Real.pi by push_cast; ring]
  exact Real.sin_nat_mul_pi (2 * n)

private lemma cos_two_pi_nat (n : ℕ) : Real.cos (2 * Real.pi * (n : ℝ)) = 1 := by
  rw [show 2 * Real.pi * (n : ℝ) = ((2 * n : ℕ) : ℝ) * Real.pi by push_cast; ring,
    Real.cos_nat_mul_pi, pow_mul]
  norm_num

private lemma hasDerivAt_sin_mul (ω x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Real.sin (ω * t)) (Real.cos (ω * x) * ω) x := by
  simpa using ((hasDerivAt_id x).const_mul ω).sin

private lemma hasDerivAt_cos_mul (ω x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Real.cos (ω * t)) (-Real.sin (ω * x) * ω) x := by
  simpa using ((hasDerivAt_id x).const_mul ω).cos

private lemma integral_cos_two_pi_nat_of_pos {k : ℕ} (hk : 1 ≤ k) :
    ∫ x in (0 : ℝ)..1, Real.cos (2 * Real.pi * (k : ℝ) * x) = 0 := by
  set ω : ℝ := 2 * Real.pi * (k : ℝ)
  have hω : ω ≠ 0 := by positivity
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun x : ℝ ↦ Real.sin (ω * x) / ω)
    (fun x _ ↦ ((hasDerivAt_sin_mul ω x).div_const ω).congr_deriv (by field_simp [hω]))
    ((by fun_prop : Continuous fun x : ℝ ↦ Real.cos (ω * x)).intervalIntegrable 0 1)]
  simp [ω, sin_two_pi_nat]

private lemma integral_sin_two_pi_nat (k : ℕ) :
    ∫ x in (0 : ℝ)..1, Real.sin (2 * Real.pi * (k : ℝ) * x) = 0 := by
  rcases eq_or_ne k 0 with rfl | hk0
  · simp
  · set ω : ℝ := 2 * Real.pi * (k : ℝ)
    have hω : ω ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero)
      (Nat.cast_ne_zero.mpr hk0)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun x : ℝ ↦ -Real.cos (ω * x) / ω)
      (fun x _ ↦ ((hasDerivAt_cos_mul ω x).fun_neg.div_const ω).congr_deriv
        (by field_simp [hω]))
      ((by fun_prop : Continuous fun x : ℝ ↦ Real.sin (ω * x)).intervalIntegrable 0 1)]
    simp [ω, cos_two_pi_nat]

private lemma integral_pow_mul_cos_and_sin_two_pi_mul (p : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    (∫ x in (0 : ℝ)..1, x ^ p * Real.cos (2 * Real.pi * (k : ℝ) * x) =
      ∑ l ∈ Finset.Icc 1 (p / 2),
        (-1 : ℝ) ^ (l + 1) * ((Nat.factorial p : ℝ) / (Nat.factorial (p - 2 * l + 1) : ℝ)) /
          (2 * Real.pi * (k : ℝ)) ^ (2 * l)) ∧
    (∫ x in (0 : ℝ)..1, x ^ p * Real.sin (2 * Real.pi * (k : ℝ) * x) =
      -∑ l ∈ Finset.range ((p + 1) / 2),
        (-1 : ℝ) ^ l * ((Nat.factorial p : ℝ) / (Nat.factorial (p - 2 * l) : ℝ)) /
          (2 * Real.pi * (k : ℝ)) ^ (2 * l + 1)) := by
  set ω : ℝ := 2 * Real.pi * (k : ℝ)
  have hω : ω ≠ 0 := by positivity
  induction p with
  | zero =>
    simp [ω, integral_cos_two_pi_nat_of_pos hk, integral_sin_two_pi_nat]
  | succ p ih =>
    rcases ih with ⟨ih_cos, ih_sin⟩
    have hibp_cos : ∫ x in (0 : ℝ)..1, x ^ (p + 1) * Real.cos (ω * x) =
        -(((p : ℝ) + 1) / ω) * ∫ x in (0 : ℝ)..1, x ^ p * Real.sin (ω * x) := by
      have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul
        (a := (0 : ℝ)) (b := 1)
        (u := fun x : ℝ ↦ x ^ (p + 1))
        (u' := fun x : ℝ ↦ ((p + 1 : ℕ) : ℝ) * x ^ p)
        (v := fun x : ℝ ↦ Real.sin (ω * x) / ω)
        (v' := fun x : ℝ ↦ Real.cos (ω * x))
        (fun x _ ↦ by simpa using hasDerivAt_pow (p + 1) x)
        (fun x _ ↦ ((hasDerivAt_sin_mul ω x).div_const ω).congr_deriv (by field_simp [hω]))
        ((by fun_prop : Continuous _).intervalIntegrable 0 1)
        ((by fun_prop : Continuous _).intervalIntegrable 0 1)
      have hbd : (1 : ℝ) ^ (p + 1) * (Real.sin (ω * 1) / ω) -
          (0 : ℝ) ^ (p + 1) * (Real.sin (ω * 0) / ω) = 0 := by
        simp [ω, sin_two_pi_nat]
      rw [hbd, zero_sub, show (∫ x in (0 : ℝ)..1,
          ((p + 1 : ℕ) : ℝ) * x ^ p * (Real.sin (ω * x) / ω)) =
          (((p : ℝ) + 1) / ω) * ∫ x in (0 : ℝ)..1, x ^ p * Real.sin (ω * x) by
            rw [← intervalIntegral.integral_const_mul]
            exact intervalIntegral.integral_congr fun x _ ↦ by push_cast; ring] at h
      linarith
    have hibp_sin : ∫ x in (0 : ℝ)..1, x ^ (p + 1) * Real.sin (ω * x) =
        -1 / ω + (((p : ℝ) + 1) / ω) * ∫ x in (0 : ℝ)..1, x ^ p * Real.cos (ω * x) := by
      have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul
        (a := (0 : ℝ)) (b := 1)
        (u := fun x : ℝ ↦ x ^ (p + 1))
        (u' := fun x : ℝ ↦ ((p + 1 : ℕ) : ℝ) * x ^ p)
        (v := fun x : ℝ ↦ -Real.cos (ω * x) / ω)
        (v' := fun x : ℝ ↦ Real.sin (ω * x))
        (fun x _ ↦ by simpa using hasDerivAt_pow (p + 1) x)
        (fun x _ ↦ ((hasDerivAt_cos_mul ω x).fun_neg.div_const ω).congr_deriv
          (by field_simp [hω]))
        ((by fun_prop : Continuous _).intervalIntegrable 0 1)
        ((by fun_prop : Continuous _).intervalIntegrable 0 1)
      have hbd : (1 : ℝ) ^ (p + 1) * (-Real.cos (ω * 1) / ω) -
          (0 : ℝ) ^ (p + 1) * (-Real.cos (ω * 0) / ω) = -1 / ω := by
        simp [ω, cos_two_pi_nat, neg_div]
      rw [hbd, show (∫ x in (0 : ℝ)..1,
          ((p + 1 : ℕ) : ℝ) * x ^ p * (-Real.cos (ω * x) / ω)) =
          -((((p : ℝ) + 1) / ω) * ∫ x in (0 : ℝ)..1, x ^ p * Real.cos (ω * x)) by
            rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_neg]
            exact intervalIntegral.integral_congr fun x _ ↦ by push_cast; ring] at h
      linarith
    constructor
    · rw [hibp_cos, ih_sin, mul_neg, neg_mul, neg_neg, Finset.mul_sum]
      have hbij : ∑ m ∈ Finset.Icc 1 ((p + 1) / 2),
          (-1 : ℝ) ^ (m + 1) *
            ((Nat.factorial (p + 1) : ℝ) / (Nat.factorial (p + 1 - 2 * m + 1) : ℝ)) /
            ω ^ (2 * m) =
          ∑ l ∈ Finset.range ((p + 1) / 2),
            (((p : ℝ) + 1) / ω *
              ((-1 : ℝ) ^ l * ((Nat.factorial p : ℝ) / (Nat.factorial (p - 2 * l) : ℝ)) /
                ω ^ (2 * l + 1))) := by
        refine Finset.sum_bij (fun m _ ↦ m - 1) (fun m hm ↦ ?_) (fun m₁ hm₁ m₂ hm₂ h ↦ ?_)
          (fun l hl ↦ ?_) (fun m hm ↦ ?_)
        · rw [Finset.mem_Icc] at hm
          rw [Finset.mem_range]
          omega
        · rw [Finset.mem_Icc] at hm₁ hm₂
          omega
        · rw [Finset.mem_range] at hl
          exact ⟨l + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
        · rw [Finset.mem_Icc] at hm
          have hsub : p + 1 - 2 * m + 1 = p - 2 * (m - 1) := by omega
          have hpow1 : (-1 : ℝ) ^ (m + 1) = (-1 : ℝ) ^ (m - 1) := by
            rw [show m + 1 = (m - 1) + 2 by omega, pow_add]; norm_num
          have hpowω : ω ^ (2 * m) = ω * ω ^ (2 * (m - 1) + 1) := by
            rw [show 2 * m = 1 + (2 * (m - 1) + 1) by omega, pow_add, pow_one]
          rw [hsub, hpow1, hpowω, Nat.factorial_succ]
          push_cast
          field_simp [hω]
      exact hbij.symm
    · rw [hibp_sin, ih_cos, Finset.mul_sum]
      have hdiv : (p + 1 + 1) / 2 = p / 2 + 1 := by omega
      rw [hdiv, Finset.sum_range_succ']
      simp only [pow_zero, one_mul, Nat.mul_zero, Nat.sub_zero]
      have hfac_ne : (Nat.factorial (p + 1) : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      rw [div_self hfac_ne, pow_one]
      have hsum_eq : ∑ l ∈ Finset.Icc 1 (p / 2),
            (((p : ℝ) + 1) / ω *
              ((-1 : ℝ) ^ (l + 1) *
                ((Nat.factorial p : ℝ) / (Nat.factorial (p - 2 * l + 1) : ℝ)) /
                ω ^ (2 * l))) =
          -∑ k ∈ Finset.range (p / 2),
            (-1 : ℝ) ^ (k + 1) *
              ((Nat.factorial (p + 1) : ℝ) / (Nat.factorial (p + 1 - 2 * (k + 1)) : ℝ)) /
              ω ^ (2 * (k + 1) + 1) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_bij (fun l _ ↦ l - 1) (fun l hl ↦ ?_) (fun l₁ hl₁ l₂ hl₂ h ↦ ?_)
          (fun j hj ↦ ?_) (fun l hl ↦ ?_)
        · rw [Finset.mem_Icc] at hl
          rw [Finset.mem_range]
          omega
        · rw [Finset.mem_Icc] at hl₁ hl₂
          omega
        · rw [Finset.mem_range] at hj
          exact ⟨j + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
        · rw [Finset.mem_Icc] at hl
          have hl1 : l - 1 + 1 = l := by omega
          have hsub : p + 1 - 2 * l = p - 2 * l + 1 := by omega
          rw [Nat.factorial_succ p, hl1, hsub, pow_succ ω (2 * l)]
          push_cast
          field_simp [hω]
          ring
      rw [hsum_eq]
      ring

/-- Finite closed form for the unit-interval polynomial-cosine moment
$\int_0^1 x^p \cos(2\pi k x)\,dx$ ($k \ge 1$). -/
theorem integral_pow_mul_cos_two_pi_mul (p : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    ∫ x in (0 : ℝ)..1, x ^ p * Real.cos (2 * Real.pi * (k : ℝ) * x) =
      ∑ l ∈ Finset.Icc 1 (p / 2),
        (-1 : ℝ) ^ (l + 1) * ((Nat.factorial p : ℝ) / (Nat.factorial (p - 2 * l + 1) : ℝ)) /
          (2 * Real.pi * (k : ℝ)) ^ (2 * l) :=
  (integral_pow_mul_cos_and_sin_two_pi_mul p hk).1

/-- Finite closed form for the unit-interval polynomial-sine moment
$\int_0^1 x^p \sin(2\pi k x)\,dx$ ($k \ge 1$). -/
theorem integral_pow_mul_sin_two_pi_mul (p : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    ∫ x in (0 : ℝ)..1, x ^ p * Real.sin (2 * Real.pi * (k : ℝ) * x) =
      -∑ l ∈ Finset.range ((p + 1) / 2),
        (-1 : ℝ) ^ l * ((Nat.factorial p : ℝ) / (Nat.factorial (p - 2 * l) : ℝ)) /
          (2 * Real.pi * (k : ℝ)) ^ (2 * l + 1) :=
  (integral_pow_mul_cos_and_sin_two_pi_mul p hk).2

/-! ### Part 2: $\log\Gamma(1 + x)$ Taylor series and digamma odd-zeta generating series -/

private lemma hasSum_one_div_nat_add_one_pow_eq_zeta_re {s : ℕ} (hs : 2 ≤ s) :
    HasSum (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1) ^ s) (riemannZeta (s : ℂ)).re ∧
      ((riemannZeta (s : ℂ)).re : ℂ) = riemannZeta (s : ℂ) := by
  have hs_sum : Summable (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1) ^ s) := by
    simpa using (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr (by omega))
  have hs_re : 1 < (s : ℂ).re := by
    rw [Complex.natCast_re]
    exact_mod_cast (by omega : 1 < s)
  have hc : riemannZeta (s : ℂ) = ((∑' n : ℕ, (1 : ℝ) / ((n : ℝ) + 1) ^ s : ℝ) : ℂ) := by
    rw [zeta_eq_tsum_one_div_nat_add_one_cpow hs_re, Complex.ofReal_tsum]
    exact tsum_congr fun n ↦ by
      rw [Complex.cpow_natCast]
      push_cast
      rfl
  refine ⟨?_, ?_⟩
  · rw [hc, Complex.ofReal_re]
    exact hs_sum.hasSum
  · rw [hc, Complex.ofReal_re]

private lemma abs_riemannZeta_re_le_two {s : ℕ} (hs : 2 ≤ s) :
    |(riemannZeta (s : ℂ)).re| ≤ 2 := by
  have h1 := (hasSum_one_div_nat_add_one_pow_eq_zeta_re hs).1
  have h2 := (hasSum_one_div_nat_add_one_pow_eq_zeta_re (s := 2) le_rfl).1
  have hnn : 0 ≤ (riemannZeta (s : ℂ)).re := h1.nonneg fun _ ↦ by positivity
  rw [abs_of_nonneg hnn, ← h1.tsum_eq]
  have hle : ∀ n : ℕ, (1 : ℝ) / ((n : ℝ) + 1) ^ s ≤ (1 : ℝ) / ((n : ℝ) + 1) ^ 2 := fun n ↦
    one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]) hs)
  have hz2 : (riemannZeta ((2 : ℕ) : ℂ)).re ≤ 2 := by
    rw [← h2.tsum_eq, h2.summable.tsum_eq_zero_add, Nat.cast_zero,
      show (1 : ℝ) / ((0 : ℝ) + 1) ^ 2 = 1 by norm_num]
    have htele : ∀ k : ℕ,
        (1 : ℝ) / (((k + 1 : ℕ) : ℝ) + 1) ^ 2 ≤ 1 / ((k : ℝ) + 1) - 1 / ((k : ℝ) + 2) :=
      fun k ↦ by
        have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
        have hk2 : (0 : ℝ) < (k : ℝ) + 2 := by positivity
        rw [div_sub_div _ _ hk1.ne' hk2.ne',
          show (1 : ℝ) * ((k : ℝ) + 2) - ((k : ℝ) + 1) * 1 = 1 by ring,
          show ((k + 1 : ℕ) : ℝ) + 1 = (k : ℝ) + 2 by push_cast; ring]
        exact one_div_le_one_div_of_le (by positivity) (by nlinarith)
    have hst : HasSum (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 1) - 1 / ((k : ℝ) + 2)) 1 := by
      rw [hasSum_iff_tendsto_nat_of_nonneg
        (fun k ↦ sub_nonneg.mpr (one_div_le_one_div_of_le (by positivity) (by linarith)))]
      have hsum_eq : ∀ N : ℕ,
          (∑ k ∈ Finset.range N, ((1 : ℝ) / ((k : ℝ) + 1) - 1 / ((k : ℝ) + 2))) =
            1 - 1 / ((N : ℝ) + 1) := fun N ↦ by
        induction N with
        | zero => simp
        | succ N ih => rw [Finset.sum_range_succ, ih]; push_cast; ring
      simp_rw [hsum_eq]
      simpa using tendsto_const_nhds.sub (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    have htail : ∑' k : ℕ, (1 : ℝ) / (((k + 1 : ℕ) : ℝ) + 1) ^ 2 ≤ 1 :=
      (Summable.tsum_le_tsum htele
        (hst.summable.of_nonneg_of_le (fun _ ↦ by positivity) htele) hst.summable).trans_eq
        hst.tsum_eq
    linarith
  exact (Summable.tsum_le_tsum hle h1.summable h2.summable).trans (h2.tsum_eq.trans_le hz2)

/-- Convergent Taylor power series for $\log\Gamma(1 + x) + \gamma x$ on $|x| < 1$. -/
theorem hasSum_log_Gamma_one_add {x : ℝ} (hx : |x| < 1) :
    HasSum (fun k : ℕ ↦
      (-1 : ℝ) ^ (k + 2) * (riemannZeta ((k + 2 : ℕ) : ℂ)).re / ((k + 2 : ℕ) : ℝ) * x ^ (k + 2))
      (Real.log (Real.Gamma (1 + x)) + Real.eulerMascheroniConstant * x) := by
  let f : ℕ → ℝ := fun k ↦
    (-1 : ℝ) ^ (k + 2) * (riemannZeta ((k + 2 : ℕ) : ℂ)).re / ((k + 2 : ℕ) : ℝ) * x ^ (k + 2)
  have hf_sum : Summable f := by
    have hgeom : Summable (fun k : ℕ ↦ |x| ^ (k + 2)) :=
      (summable_geometric_of_lt_one (abs_nonneg x) hx).comp_injective
        fun _ _ h ↦ Nat.add_right_cancel h
    refine hgeom.of_norm_bounded fun k ↦ ?_
    dsimp [f]
    rw [abs_mul, abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_pow, abs_of_pos (by positivity : (0 : ℝ) < ((k + 2 : ℕ) : ℝ))]
    have hdiv_le : |(riemannZeta ((k + 2 : ℕ) : ℂ)).re| / ((k + 2 : ℕ) : ℝ) ≤ 1 := by
      rw [div_le_one (by positivity)]
      exact (abs_riemannZeta_re_le_two (by omega)).trans
        (by exact_mod_cast (by omega : 2 ≤ k + 2))
    exact mul_le_of_le_one_left (pow_nonneg (abs_nonneg x) _) hdiv_le
  have hz : ‖(-(x : ℂ))‖ < 1 := by
    simpa [Complex.norm_real, Real.norm_eq_abs] using hx
  have hG := Complex.Gamma_one_sub_eq_exp_tsum_riemannZeta hz
  rw [sub_neg_eq_add, ← Complex.ofReal_one, ← Complex.ofReal_add, Complex.Gamma_ofReal] at hG
  have htsum_c :
      (Real.eulerMascheroniConstant : ℂ) * -(x : ℂ) +
          ∑' k : ℕ, riemannZeta ((k : ℂ) + 2) / ((k : ℂ) + 2) * (-(x : ℂ)) ^ (k + 2) =
        ((-Real.eulerMascheroniConstant * x + ∑' k : ℕ, f k : ℝ) : ℂ) := by
    rw [Complex.ofReal_add, Complex.ofReal_tsum]
    congr 1
    · push_cast; ring
    · refine tsum_congr fun k ↦ ?_
      have hz_real := (hasSum_one_div_nat_add_one_pow_eq_zeta_re (s := k + 2) (by omega)).2
      rw [show (k : ℂ) + 2 = ((k + 2 : ℕ) : ℂ) by push_cast; ring, ← hz_real,
        neg_eq_neg_one_mul (x : ℂ), mul_pow]
      dsimp [f]
      push_cast
      ring
  rw [htsum_c, ← Complex.ofReal_exp] at hG
  have hlog := congrArg Real.log (Complex.ofReal_injective hG)
  rw [Real.log_exp] at hlog
  have htsum_eq : ∑' k : ℕ, f k =
      Real.log (Real.Gamma (1 + x)) + Real.eulerMascheroniConstant * x := by
    linarith
  rw [← htsum_eq]
  exact hf_sum.hasSum

/-- Zeta-coefficient Taylor series expansion of $\log\Gamma(1 + x)$ on $|x| < 1$. -/
theorem log_Gamma_one_add_eq_tsum {x : ℝ} (hx : |x| < 1) :
    Real.log (Real.Gamma (1 + x)) =
      -Real.eulerMascheroniConstant * x +
        ∑' k : ℕ, (-1 : ℝ) ^ (k + 2) * (riemannZeta ((k + 2 : ℕ) : ℂ)).re / ((k + 2 : ℕ) : ℝ) *
          x ^ (k + 2) := by
  linarith [(hasSum_log_Gamma_one_add hx).tsum_eq]

private lemma hasSum_digamma_gauss_real {y : ℝ} (hy : 0 < y) :
    HasSum (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1) - 1 / (y + (n : ℝ)))
      (Real.digamma y + Real.eulerMascheroniConstant) := by
  have hnp : ∀ m : ℕ, (y : ℂ) ≠ -(m : ℂ) := fun m hm ↦ by
    have hre := congrArg Complex.re hm
    simp only [Complex.ofReal_re, Complex.neg_re, Complex.natCast_re] at hre
    linarith [Nat.cast_nonneg (α := ℝ) m]
  have hc := (Complex.summable_gaussSeries (y : ℂ)).hasSum
  have hd := Complex.digamma_eq_gaussSeries hnp
  rw [Complex.digamma_ofReal] at hd
  have hsum_eq : ∑' n : ℕ, ((1 : ℂ) / ((n : ℂ) + 1) - 1 / ((y : ℂ) + (n : ℂ))) =
      ((Real.digamma y + Real.eulerMascheroniConstant : ℝ) : ℂ) := by
    push_cast
    linear_combination -hd
  rw [hsum_eq] at hc
  have hre := Complex.reCLM.hasSum hc
  rw [Complex.reCLM_apply, Complex.ofReal_re] at hre
  refine hre.congr_fun fun n ↦ ?_
  have heq : (1 : ℂ) / ((n : ℂ) + 1) - 1 / ((y : ℂ) + (n : ℂ)) =
      (((1 : ℝ) / ((n : ℝ) + 1) - 1 / (y + (n : ℝ)) : ℝ) : ℂ) := by
    push_cast
    rfl
  rw [Complex.reCLM_apply, heq, Complex.ofReal_re]

/-- Generating series for odd Riemann zeta values on $|x| < 1$:
$\sum_{k \ge 0} \mathrm{Re}(\zeta(2(k + 1) + 1)) x^{2(k + 1)} =
-(\psi(1 + x) + \psi(1 - x) + 2\gamma) / 2$. -/
theorem hasSum_zeta_odd_mul_pow {x : ℝ} (hx : |x| < 1) :
    HasSum (fun k : ℕ ↦ (riemannZeta (2 * ((k + 1 : ℕ) : ℂ) + 1)).re * x ^ (2 * (k + 1)))
      (-(Real.digamma (1 + x) + Real.digamma (1 - x) + 2 * Real.eulerMascheroniConstant) / 2) := by
  let F : ℕ → ℕ → ℝ := fun k n ↦ x ^ (2 * (k + 1)) / ((n : ℝ) + 1) ^ (2 * (k + 1) + 1)
  have hx2 : x ^ 2 < 1 := by nlinarith [abs_lt.mp hx]
  have h1px : 0 < 1 + x := by linarith [(abs_lt.mp hx).1]
  have h1mx : 0 < 1 - x := by linarith [(abs_lt.mp hx).2]
  have hu : Summable (fun k : ℕ ↦ (x ^ 2) ^ (k + 1)) :=
    (summable_geometric_of_lt_one (sq_nonneg x) hx2).comp_injective
      fun _ _ h ↦ Nat.add_right_cancel h
  have hF_nn : ∀ k n : ℕ, 0 ≤ F k n := fun k n ↦ by
    dsimp [F]
    rw [pow_mul]
    positivity
  have hrow : ∀ k : ℕ, HasSum (fun n : ℕ ↦ F k n)
      ((riemannZeta (2 * ((k + 1 : ℕ) : ℂ) + 1)).re * x ^ (2 * (k + 1))) := fun k ↦ by
    have hz := (hasSum_one_div_nat_add_one_pow_eq_zeta_re (s := 2 * (k + 1) + 1) (by omega)).1
    have hm := hz.mul_right (x ^ (2 * (k + 1)))
    rw [show ((2 * (k + 1) + 1 : ℕ) : ℂ) = 2 * ((k + 1 : ℕ) : ℂ) + 1 by push_cast; ring] at hm
    exact hm.congr_fun fun n ↦ by dsimp [F]; ring
  have hlhs_sum : Summable
      (fun k : ℕ ↦ (riemannZeta (2 * ((k + 1 : ℕ) : ℂ) + 1)).re * x ^ (2 * (k + 1))) := by
    refine (hu.mul_left 2).of_norm_bounded fun k ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, pow_mul, abs_of_nonneg (pow_nonneg (sq_nonneg x) _)]
    have hcast : 2 * ((k + 1 : ℕ) : ℂ) + 1 = ((2 * (k + 1) + 1 : ℕ) : ℂ) := by push_cast; ring
    rw [hcast]
    exact mul_le_mul_of_nonneg_right (abs_riemannZeta_re_le_two (by omega))
      (pow_nonneg (sq_nonneg x) _)
  have hF_sum : Summable (Function.uncurry F) := by
    rw [summable_prod_of_nonneg (fun ⟨k, n⟩ ↦ hF_nn k n)]
    exact ⟨fun k ↦ (hrow k).summable, hlhs_sum.congr fun k ↦ (hrow k).tsum_eq.symm⟩
  have hcol_tsum : ∀ n : ℕ, ∑' k : ℕ, F k n =
      -(((1 : ℝ) / ((n : ℝ) + 1) - 1 / (1 + x + (n : ℝ))) +
          ((1 : ℝ) / ((n : ℝ) + 1) - 1 / (1 - x + (n : ℝ)))) / 2 := fun n ↦ by
    set m : ℝ := (n : ℝ) + 1
    have hm1 : 1 ≤ m := by dsimp [m]; linarith [Nat.cast_nonneg (α := ℝ) n]
    have hm0 : 0 < m := zero_lt_one.trans_le hm1
    have hrat_lt : x ^ 2 / m ^ 2 < 1 := by
      rw [div_lt_one (by positivity)]
      nlinarith [sq_nonneg x]
    have hg := (hasSum_geometric_of_lt_one (by positivity) hrat_lt).mul_left (x ^ 2 / m ^ 3)
    have hval : x ^ 2 / m ^ 3 * (1 - x ^ 2 / m ^ 2)⁻¹ =
        -(((1 : ℝ) / m - 1 / (1 + x + (n : ℝ))) + ((1 : ℝ) / m - 1 / (1 - x + (n : ℝ)))) / 2 := by
      have hmp : 1 + x + (n : ℝ) = m + x := by dsimp [m]; ring
      have hmm : 1 - x + (n : ℝ) = m - x := by dsimp [m]; ring
      have hmp0 : m + x ≠ 0 := by linarith
      have hmm0 : m - x ≠ 0 := by linarith
      have hdiff0 : m ^ 2 - x ^ 2 ≠ 0 := by
        rw [show m ^ 2 - x ^ 2 = (m + x) * (m - x) by ring]
        exact mul_ne_zero hmp0 hmm0
      have h1sub : 1 - x ^ 2 / m ^ 2 = (m ^ 2 - x ^ 2) / m ^ 2 := by
        field_simp [hm0.ne']
      rw [hmp, hmm, h1sub, inv_div]
      field_simp [hm0.ne', hmp0, hmm0, hdiff0]
      ring
    rw [hval] at hg
    exact (hg.congr_fun fun k ↦ by
      dsimp [F, m]
      rw [div_pow, show 2 * (k + 1) = 2 + 2 * k by omega,
        show 2 + 2 * k + 1 = 3 + 2 * k by omega, pow_add, pow_add, pow_mul, pow_mul]
      field_simp [hm0.ne']).tsum_eq
  have hcol_sum : HasSum
      (fun n : ℕ ↦ -(((1 : ℝ) / ((n : ℝ) + 1) - 1 / (1 + x + (n : ℝ))) +
          ((1 : ℝ) / ((n : ℝ) + 1) - 1 / (1 - x + (n : ℝ)))) / 2)
      (-(Real.digamma (1 + x) + Real.digamma (1 - x) + 2 * Real.eulerMascheroniConstant) / 2) := by
    have hadd := ((hasSum_digamma_gauss_real h1px).add
      (hasSum_digamma_gauss_real h1mx)).neg.div_const 2
    rw [show -((Real.digamma (1 + x) + Real.eulerMascheroniConstant) +
          (Real.digamma (1 - x) + Real.eulerMascheroniConstant)) / 2 =
        -(Real.digamma (1 + x) + Real.digamma (1 - x) + 2 * Real.eulerMascheroniConstant) / 2 by
      ring] at hadd
    exact hadd.congr_fun fun _ ↦ by ring
  have hcomm := Summable.tsum_comm (f := F) hF_sum
  simp_rw [(fun k ↦ (hrow k).tsum_eq), hcol_tsum] at hcomm
  rw [hcol_sum.tsum_eq] at hcomm
  exact hcomm ▸ hlhs_sum.hasSum

/-- Infinite-sum evaluation of $\sum_{k \ge 0} \mathrm{Re}(\zeta(2(k + 1) + 1)) x^{2(k + 1)}$ on
$|x| < 1$. -/
theorem tsum_zeta_odd_mul_pow {x : ℝ} (hx : |x| < 1) :
    (∑' k : ℕ, (riemannZeta (2 * ((k + 1 : ℕ) : ℂ) + 1)).re * x ^ (2 * (k + 1))) =
      (-(Real.digamma (1 + x) + Real.digamma (1 - x) + 2 * Real.eulerMascheroniConstant) / 2) :=
  (hasSum_zeta_odd_mul_pow hx).tsum_eq

/-- Generating series for shifted odd zeta values $\zeta(2r + 1) - 1$ on $|x| < 1$. -/
theorem hasSum_zeta_odd_sub_one_mul_pow {x : ℝ} (hx : |x| < 1) :
    HasSum (fun k : ℕ ↦ ((riemannZeta (2 * ((k + 1 : ℕ) : ℂ) + 1)).re - 1) * x ^ (2 * (k + 1)))
      (-(Real.digamma (1 + x) + Real.digamma (1 - x) + 2 * Real.eulerMascheroniConstant) / 2 -
        x ^ 2 / (1 - x ^ 2)) := by
  have hx2 : x ^ 2 < 1 := by nlinarith [abs_lt.mp hx]
  have hgeom : HasSum (fun k : ℕ ↦ x ^ (2 * (k + 1))) (x ^ 2 / (1 - x ^ 2)) := by
    have hg := (hasSum_geometric_of_lt_one (sq_nonneg x) hx2).mul_left (x ^ 2)
    rw [← div_eq_mul_inv] at hg
    exact hg.congr_fun fun k ↦ by
      rw [show 2 * (k + 1) = 2 + 2 * k by omega, pow_add, pow_mul]
  exact ((hasSum_zeta_odd_mul_pow hx).sub hgeom).congr_fun fun _ ↦ by ring

/-- Infinite-sum evaluation of $\sum_{k \ge 0} (\mathrm{Re}(\zeta(2(k + 1) + 1)) - 1) x^{2(k + 1)}$
on $|x| < 1$. -/
theorem tsum_zeta_odd_sub_one_mul_pow {x : ℝ} (hx : |x| < 1) :
    (∑' k : ℕ, ((riemannZeta (2 * ((k + 1 : ℕ) : ℂ) + 1)).re - 1) * x ^ (2 * (k + 1))) =
      (-(Real.digamma (1 + x) + Real.digamma (1 - x) + 2 * Real.eulerMascheroniConstant) / 2 -
        x ^ 2 / (1 - x ^ 2)) :=
  (hasSum_zeta_odd_sub_one_mul_pow hx).tsum_eq

/-! ### Part 3: Digamma moments $M_k$ and log-Gamma moments $L_p$ -/

/-- The unit-interval digamma moment
$M_k = \int_0^1 x^k (\psi(1 + x) + \gamma)\,dx$. -/
noncomputable def digammaMoment (k : ℕ) : ℝ :=
  ∫ x in (0 : ℝ)..1, x ^ k * (Real.digamma (1 + x) + Real.eulerMascheroniConstant)

/-- Definitional unfolding of `digammaMoment`. -/
lemma digammaMoment_def (k : ℕ) :
    digammaMoment k =
      ∫ x in (0 : ℝ)..1, x ^ k * (Real.digamma (1 + x) + Real.eulerMascheroniConstant) := by
  rfl

/-- The unit-interval log-Gamma moment
$L_p = \int_0^1 x^p \log\Gamma(x)\,dx$. -/
noncomputable def logGammaMoment (p : ℕ) : ℝ :=
  ∫ x in (0 : ℝ)..1, x ^ p * Real.log (Real.Gamma x)

/-- Definitional unfolding of `logGammaMoment`. -/
lemma logGammaMoment_def (p : ℕ) :
    logGammaMoment p = ∫ x in (0 : ℝ)..1, x ^ p * Real.log (Real.Gamma x) := by
  rfl

private lemma continuousOn_digamma_Ioi : ContinuousOn Real.digamma (Ioi 0) := by
  simpa [funext Real.polygamma_zero] using (Real.contDiffOn_polygamma_Ioi 0).continuousOn

private lemma hasDerivAt_log_Gamma_one_add {x : ℝ} (hx : -1 < x) :
    HasDerivAt (fun t : ℝ ↦ Real.log (Real.Gamma (1 + t))) (Real.digamma (1 + x)) x := by
  have hnp : ∀ m : ℕ, 1 + x ≠ -(m : ℝ) := fun m ↦ by
    linarith [Nat.cast_nonneg (α := ℝ) m]
  simpa [Function.comp_def] using
    HasDerivAt.comp x (Real.hasDerivAt_log_Gamma hnp) ((hasDerivAt_id x).const_add 1)

/-- Zeroth digamma moment: $M_0 = \gamma$. -/
@[simp, grind =]
theorem digammaMoment_zero : digammaMoment 0 = Real.eulerMascheroniConstant := by
  rw [digammaMoment_def]
  simp only [pow_zero, one_mul]
  have hcont : ContinuousOn (fun x : ℝ ↦ Real.digamma (1 + x)) (uIcc (0 : ℝ) 1) :=
    continuousOn_digamma_Ioi.comp (continuous_const.add continuous_id).continuousOn fun x hx ↦ by
      rw [uIcc_of_le zero_le_one] at hx
      exact mem_Ioi.mpr (by linarith [hx.1])
  rw [intervalIntegral.integral_add hcont.intervalIntegrable intervalIntegrable_const,
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun x : ℝ ↦ Real.log (Real.Gamma (1 + x)))
      (fun x hx ↦ hasDerivAt_log_Gamma_one_add (by
        rw [uIcc_of_le zero_le_one] at hx; linarith [hx.1]))
      hcont.intervalIntegrable,
    intervalIntegral.integral_const]
  simp [show (1 : ℝ) + 1 = 2 by norm_num]

/-- Zeroth log-Gamma moment (Raabe's integral): $L_0 = \log(2\pi) / 2$. -/
@[simp, grind =]
theorem logGammaMoment_zero : logGammaMoment 0 = Real.log (2 * Real.pi) / 2 := by
  simp [logGammaMoment_def, Real.integral_log_Gamma_zero_one]

private lemma integral_pow_mul_log_zero_one {k : ℕ} (hk : 1 ≤ k) :
    ∫ x in (0 : ℝ)..1, x ^ (k - 1) * Real.log x = -1 / (k : ℝ) ^ 2 := by
  have hkR : (k : ℝ) ≠ 0 := by positivity
  let F : ℝ → ℝ := fun x ↦ x ^ k * Real.log x / (k : ℝ) - x ^ k / (k : ℝ) ^ 2
  have hderiv : ∀ x ∈ Ioo (0 : ℝ) 1, HasDerivAt F (x ^ (k - 1) * Real.log x) x :=
    fun x ⟨hx0, _⟩ ↦ by
      have hd1 := ((hasDerivAt_pow k x).mul (Real.hasDerivAt_log hx0.ne')).div_const (k : ℝ)
      have hd2 := (hasDerivAt_pow k x).div_const ((k : ℝ) ^ 2)
      refine (hd1.sub hd2).congr_deriv ?_
      have hxpow : x ^ k = x ^ (k - 1) * x := by
        rw [← pow_succ, show k - 1 + 1 = k by omega]
      rw [hxpow]
      field_simp [hx0.ne', hkR]
      ring
  have hint : IntervalIntegrable (fun x : ℝ ↦ x ^ (k - 1) * Real.log x) volume 0 1 :=
    intervalIntegral.intervalIntegrable_log'.continuousOn_mul (by fun_prop)
  have ha : Tendsto F (𝓝[>] 0) (𝓝 0) := by
    have hlog1 : Tendsto (fun x : ℝ ↦ Real.log x * x) (𝓝[>] 0) (𝓝 0) := by
      simpa using tendsto_log_mul_rpow_nhdsGT_zero zero_lt_one
    have hp1 : Tendsto (fun x : ℝ ↦ x ^ (k - 1)) (𝓝[>] 0) (𝓝 ((0 : ℝ) ^ (k - 1))) :=
      tendsto_nhdsWithin_of_tendsto_nhds
        (((continuous_pow (k - 1)).continuousAt (x := 0)).tendsto)
    have hmul : Tendsto (fun x : ℝ ↦ x ^ k * Real.log x / (k : ℝ)) (𝓝[>] 0) (𝓝 0) := by
      simpa using ((hp1.mul hlog1).div_const (k : ℝ)).congr' (Eventually.of_forall fun x ↦ by
        rw [show x ^ k = x ^ (k - 1) * x by rw [← pow_succ, show k - 1 + 1 = k by omega]]
        ring)
    have hp2 : Tendsto (fun x : ℝ ↦ x ^ k / (k : ℝ) ^ 2) (𝓝[>] 0) (𝓝 0) := by
      have ht := tendsto_nhdsWithin_of_tendsto_nhds (s := Ioi (0 : ℝ))
        ((((continuous_pow k).div_const ((k : ℝ) ^ 2)).continuousAt (x := 0)).tendsto)
      simpa [zero_pow (by omega : k ≠ 0)] using ht
    simpa [F] using hmul.sub hp2
  have hb : Tendsto F (𝓝[<] 1) (𝓝 (-1 / (k : ℝ) ^ 2)) := by
    have hcont1 : ContinuousAt F 1 := by unfold F; fun_prop (disch := norm_num)
    simpa [F, neg_div] using tendsto_nhdsWithin_of_tendsto_nhds (s := Iio (1 : ℝ)) hcont1.tendsto
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto zero_lt_one hderiv hint ha hb,
    sub_zero]

/-- Reduction of the positive-order digamma moment $M_k$ ($k \ge 1$) to the log-Gamma moment
$L_{k - 1}$: $M_k = \gamma / (k + 1) + 1 / k - k L_{k - 1}$. -/
theorem digammaMoment_of_pos {k : ℕ} (hk : 1 ≤ k) :
    digammaMoment k =
      Real.eulerMascheroniConstant / ((k : ℝ) + 1) + 1 / (k : ℝ) -
        (k : ℝ) * logGammaMoment (k - 1) := by
  have hkR : (k : ℝ) ≠ 0 := by positivity
  have hcont_psi : ContinuousOn (fun x : ℝ ↦ Real.digamma (1 + x)) (uIcc (0 : ℝ) 1) :=
    continuousOn_digamma_Ioi.comp (continuous_const.add continuous_id).continuousOn fun x hx ↦ by
      rw [uIcc_of_le zero_le_one] at hx
      exact mem_Ioi.mpr (by linarith [hx.1])
  have hint_psi : IntervalIntegrable (fun x : ℝ ↦ x ^ k * Real.digamma (1 + x)) volume 0 1 :=
    ((continuous_pow k).continuousOn.mul hcont_psi).intervalIntegrable
  have hint_gam : IntervalIntegrable
      (fun x : ℝ ↦ x ^ k * Real.eulerMascheroniConstant) volume 0 1 :=
    (by fun_prop : Continuous _).intervalIntegrable 0 1
  rw [digammaMoment_def, show (fun x : ℝ ↦ x ^ k *
        (Real.digamma (1 + x) + Real.eulerMascheroniConstant)) =
      fun x : ℝ ↦ x ^ k * Real.digamma (1 + x) + x ^ k * Real.eulerMascheroniConstant by
        funext x; ring,
    intervalIntegral.integral_add hint_psi hint_gam,
    intervalIntegral.integral_mul_const, integral_pow]
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (a := (0 : ℝ)) (b := 1)
    (u := fun x : ℝ ↦ x ^ k)
    (u' := fun x : ℝ ↦ (k : ℝ) * x ^ (k - 1))
    (v := fun x : ℝ ↦ Real.log (Real.Gamma (1 + x)))
    (v' := fun x : ℝ ↦ Real.digamma (1 + x))
    (fun x _ ↦ hasDerivAt_pow k x)
    (fun x hx ↦ hasDerivAt_log_Gamma_one_add (by
      rw [uIcc_of_le zero_le_one] at hx; linarith [hx.1]))
    ((by fun_prop : Continuous _).intervalIntegrable 0 1)
    hcont_psi.intervalIntegrable
  have hbd : (1 : ℝ) ^ k * Real.log (Real.Gamma (1 + 1)) -
      (0 : ℝ) ^ k * Real.log (Real.Gamma (1 + 0)) = 0 := by
    simp [show (1 : ℝ) + 1 = 2 by norm_num]
  rw [hbd, zero_sub] at hibp
  have hsplit : ∫ x in (0 : ℝ)..1, (k : ℝ) * x ^ (k - 1) * Real.log (Real.Gamma (1 + x)) =
      (k : ℝ) * ((∫ x in (0 : ℝ)..1, x ^ (k - 1) * Real.log x) + logGammaMoment (k - 1)) := by
    have hi_log : IntervalIntegrable (fun x : ℝ ↦ x ^ (k - 1) * Real.log x) volume 0 1 :=
      intervalIntegral.intervalIntegrable_log'.continuousOn_mul (by fun_prop)
    have hi_lg : IntervalIntegrable
        (fun x : ℝ ↦ x ^ (k - 1) * Real.log (Real.Gamma x)) volume 0 1 :=
      Real.intervalIntegrable_log_Gamma.continuousOn_mul (by fun_prop)
    rw [logGammaMoment_def, ← intervalIntegral.integral_add hi_log hi_lg,
      ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun x hx ↦ ?_)
    rw [uIoc_of_le zero_le_one] at hx
    rw [add_comm 1 x, Real.Gamma_add_one hx.1.ne',
      Real.log_mul hx.1.ne' (Real.Gamma_pos_of_pos hx.1).ne']
    ring
  rw [hibp, hsplit, integral_pow_mul_log_zero_one hk]
  simp only [one_pow, zero_pow (Nat.succ_ne_zero k), sub_zero]
  field_simp [hkR, show (k : ℝ) + 1 ≠ 0 by positivity]
  ring

/-! ### Part 4: Closed-form evaluation of $L_p$ via Kummer–Parseval expansion -/

private lemma hasSum_log_div_pow_eq_neg_deriv_riemannZeta {s : ℕ} (hs : 2 ≤ s) :
    HasSum (fun n : ℕ ↦ Real.log ((n : ℝ) + 1) / ((n : ℝ) + 1) ^ s)
      (-(deriv riemannZeta (s : ℂ)).re) := by
  have hs1 : (1 : ℝ) < (s : ℂ).re := by
    rw [Complex.natCast_re]
    exact_mod_cast (by omega : 1 < s)
  have hlt : LSeries.abscissaOfAbsConv 1 < (s : ℂ).re := by
    rw [LSeries.abscissaOfAbsConv_one]
    exact_mod_cast hs1
  have hs_c : HasSum (fun n : ℕ ↦ LSeries.term (LSeries.logMul 1) (s : ℂ) n)
      (-deriv riemannZeta (s : ℂ)) := by
    have h1 := (LSeriesSummable_logMul_of_lt_re hlt).LSeriesHasSum
    rwa [show LSeries (LSeries.logMul 1) (s : ℂ) = -deriv riemannZeta (s : ℂ) by
      rw [← Filter.EventuallyEq.deriv_eq (by
        filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds hs1]
          with z hz using LSeries_one_eq_riemannZeta hz),
        LSeries_deriv hlt, neg_neg]] at h1
  have hs_shift := (hasSum_nat_add_iff' 1).mpr
    (by simpa [Complex.neg_re] using Complex.reCLM.hasSum hs_c)
  simp only [Finset.sum_range_one, LSeries.term_zero, Complex.zero_re, sub_zero] at hs_shift
  exact hs_shift.congr_fun fun n ↦ by
    rw [LSeries.term_of_ne_zero (Nat.succ_ne_zero n), LSeries.logMul, Pi.one_apply, mul_one,
      show (((n + 1 : ℕ) : ℂ)) = (((((n : ℝ) + 1 : ℝ)) : ℂ)) by push_cast; rfl,
      ← Complex.ofReal_log (by positivity), Complex.cpow_natCast, ← Complex.ofReal_pow,
      Complex.div_ofReal_re, Complex.ofReal_re]

private lemma integrableOn_mul_bdd {f g : ℝ → ℝ} {s : Set ℝ} (hf : IntegrableOn f s)
    (hg : AEStronglyMeasurable g (volume.restrict s)) (hb : ∀ᵐ x ∂volume.restrict s, |g x| ≤ 1) :
    IntegrableOn (fun x ↦ g x * f x) s :=
  Integrable.mono hf (hg.mul hf.aestronglyMeasurable) (hb.mono fun _ hx ↦ by
    simp only [Real.norm_eq_abs, abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) hx)

private lemma real_parseval_inner {f g : ℝ → ℝ}
    (hf : MemLp (fun x : ℝ ↦ (f x : ℂ)) 2 (volume.restrict (Ioc (0 : ℝ) 1)))
    (hg : MemLp (fun x : ℝ ↦ (g x : ℂ)) 2 (volume.restrict (Ioc (0 : ℝ) 1))) :
    HasSum (fun p : ℕ ↦
        2 * ((∫ x in (0 : ℝ)..1, Real.cos (2 * Real.pi * ((p : ℝ) + 1) * x) * f x) *
              (∫ x in (0 : ℝ)..1, Real.cos (2 * Real.pi * ((p : ℝ) + 1) * x) * g x) +
            (∫ x in (0 : ℝ)..1, Real.sin (2 * Real.pi * ((p : ℝ) + 1) * x) * f x) *
              (∫ x in (0 : ℝ)..1, Real.sin (2 * Real.pi * ((p : ℝ) + 1) * x) * g x)))
      ((∫ x in (0 : ℝ)..1, f x * g x) -
        (∫ x in (0 : ℝ)..1, f x) * (∫ x in (0 : ℝ)..1, g x)) := by
  let μ := volume.restrict (Ioc (0 : ℝ) 1)
  have to_L1 {h : ℝ → ℝ} (hh : MemLp (fun x : ℝ ↦ (h x : ℂ)) 2 μ) : IntegrableOn h (Ioc 0 1) :=
    (Complex.reCLM.integrable_comp (hh.integrable one_le_two)).congr (ae_of_all _ fun _ ↦ rfl)
  have to_ii {h : ℝ → ℝ} (hh : MemLp (fun x : ℝ ↦ (h x : ℂ)) 2 μ) :
      IntervalIntegrable h volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr (to_L1 hh)
  have mul_bdd_int {h b : ℝ → ℝ} (hh : IntegrableOn h (Ioc 0 1)) (hb : Continuous b)
      (hle : ∀ x, |b x| ≤ 1) : IntervalIntegrable (fun x : ℝ ↦ b x * h x) volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr
      (integrableOn_mul_bdd hh hb.aestronglyMeasurable (ae_of_all _ hle))
  have to_c {h : ℝ → ℝ} (hh : IntervalIntegrable h volume 0 1) :
      IntervalIntegrable (fun x : ℝ ↦ (h x : ℂ)) volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr
      (Complex.ofRealCLM.integrable_comp
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp hh))
  have hparseval {h : ℝ → ℝ} (hh : MemLp (fun x : ℝ ↦ (h x : ℂ)) 2 μ) :
      HasSum (fun p : ℕ ↦
          2 * ((∫ x in (0 : ℝ)..1, Real.cos (2 * Real.pi * ((p : ℝ) + 1) * x) * h x) ^ 2 +
            (∫ x in (0 : ℝ)..1, Real.sin (2 * Real.pi * ((p : ℝ) + 1) * x) * h x) ^ 2))
        ((∫ x in (0 : ℝ)..1, h x ^ 2) - (∫ x in (0 : ℝ)..1, h x) ^ 2) := by
    have hcoeff (n : ℤ) : ‖fourierCoeffOn zero_lt_one (fun x : ℝ ↦ (h x : ℂ)) n‖ ^ 2 =
        (∫ x in (0 : ℝ)..1, Real.cos (2 * Real.pi * (n : ℝ) * x) * h x) ^ 2 +
          (∫ x in (0 : ℝ)..1, Real.sin (2 * Real.pi * (n : ℝ) * x) * h x) ^ 2 := by
      rw [fourierCoeffOn_eq_integral]
      simp only [sub_zero, div_one, one_smul]
      have hcos_int := mul_bdd_int (to_L1 hh) (by fun_prop)
        fun x ↦ Real.abs_cos_le_one (2 * Real.pi * n * x)
      have hsin_int := mul_bdd_int (to_L1 hh) (by fun_prop)
        fun x ↦ Real.abs_sin_le_one (2 * Real.pi * n * x)
      have h1c := Complex.ofRealCLM.intervalIntegral_comp_comm hcos_int
      have h2c := Complex.ofRealCLM.intervalIntegral_comp_comm hsin_int.neg
      simp only [Complex.ofRealCLM_apply, Pi.neg_apply] at h1c h2c
      rw [intervalIntegral.integral_congr (g := fun x : ℝ ↦
            (((Real.cos (2 * Real.pi * (n : ℝ) * x) * h x : ℝ) : ℂ) +
              ((-(Real.sin (2 * Real.pi * (n : ℝ) * x) * h x) : ℝ) : ℂ) * Complex.I)) fun x _ ↦ by
            rw [smul_eq_mul, fourier_coe_apply, sub_zero, Complex.ofReal_one, div_one,
              show 2 * (Real.pi : ℂ) * Complex.I * ((-n : ℤ) : ℂ) * (x : ℂ) =
                ((-(2 * Real.pi * (n : ℝ) * x) : ℝ) : ℂ) * Complex.I by push_cast; ring,
              Complex.exp_ofReal_mul_I, Real.cos_neg, Real.sin_neg]
            push_cast; ring,
        intervalIntegral.integral_add (to_c hcos_int)
          ((to_c (h := fun x : ℝ ↦ -(Real.sin (2 * Real.pi * (n : ℝ) * x) * h x))
            hsin_int.neg).mul_const Complex.I),
        intervalIntegral.integral_mul_const, h1c, h2c, intervalIntegral.integral_neg,
        Complex.sq_norm, Complex.normSq_apply]
      simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
        Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero, Complex.add_im,
        Complex.mul_im, zero_add]
      ring
    have hps := hasSum_sq_fourierCoeffOn zero_lt_one hh
    simp only [sub_zero, inv_one, one_smul] at hps
    have hps_real : HasSum
        (fun n : ℤ ↦ (∫ x in (0 : ℝ)..1, Real.cos (2 * Real.pi * (n : ℝ) * x) * h x) ^ 2 +
          (∫ x in (0 : ℝ)..1, Real.sin (2 * Real.pi * (n : ℝ) * x) * h x) ^ 2)
        (∫ x in (0 : ℝ)..1, h x ^ 2) := by
      rw [show ∫ x in (0 : ℝ)..1, h x ^ 2 = ∫ x in (0 : ℝ)..1, ‖(h x : ℂ)‖ ^ 2 from
        intervalIntegral.integral_congr fun _ _ ↦ by
          rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]]
      exact hps.congr_fun fun n ↦ (hcoeff n).symm
    have hnat := (hasSum_nat_add_iff' 1).mpr hps_real.nat_add_neg
    simp only [Finset.sum_range_one, Nat.cast_zero, Int.cast_zero, neg_zero, mul_zero, zero_mul,
      Real.cos_zero, Real.sin_zero, one_mul, intervalIntegral.integral_zero, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero] at hnat
    rw [show (∫ x in (0 : ℝ)..1, h x ^ 2) + (∫ x in (0 : ℝ)..1, h x) ^ 2 -
          ((∫ x in (0 : ℝ)..1, h x) ^ 2 + (∫ x in (0 : ℝ)..1, h x) ^ 2) =
        (∫ x in (0 : ℝ)..1, h x ^ 2) - (∫ x in (0 : ℝ)..1, h x) ^ 2 by ring] at hnat
    exact hnat.congr_fun fun p ↦ by
      rw [Int.cast_neg,
        show ∫ x in (0 : ℝ)..1,
            Real.cos (2 * Real.pi * (-((p + 1 : ℕ) : ℤ) : ℝ) * x) * h x =
          ∫ x in (0 : ℝ)..1, Real.cos (2 * Real.pi * ((p : ℝ) + 1) * x) * h x from
          intervalIntegral.integral_congr fun x _ ↦ by
            push_cast
            rw [show 2 * Real.pi * (-((p : ℝ) + 1)) * x =
              -(2 * Real.pi * ((p : ℝ) + 1) * x) by ring, Real.cos_neg],
        show ∫ x in (0 : ℝ)..1,
            Real.sin (2 * Real.pi * (-((p + 1 : ℕ) : ℤ) : ℝ) * x) * h x =
          -(∫ x in (0 : ℝ)..1, Real.sin (2 * Real.pi * ((p : ℝ) + 1) * x) * h x) by
          rw [← intervalIntegral.integral_neg]
          exact intervalIntegral.integral_congr fun x _ ↦ by
            push_cast
            rw [show 2 * Real.pi * (-((p : ℝ) + 1)) * x =
              -(2 * Real.pi * ((p : ℝ) + 1) * x) by ring, Real.sin_neg]
            ring,
        neg_sq]
      push_cast
      ring
  have hadd_lp : MemLp (fun x : ℝ ↦ ((f x + g x : ℝ) : ℂ)) 2 μ :=
    (hf.add hg).ae_eq (ae_of_all _ fun _ ↦ by simp)
  have hsub_lp : MemLp (fun x : ℝ ↦ ((f x - g x : ℝ) : ℂ)) 2 μ :=
    (hf.sub hg).ae_eq (ae_of_all _ fun _ ↦ by simp)
  have to_sq {h : ℝ → ℝ} (hh : MemLp (fun x : ℝ ↦ (h x : ℂ)) 2 μ) :
      IntervalIntegrable (fun x : ℝ ↦ h x ^ 2) volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr
      ((hh.integrable_norm_pow two_ne_zero).congr (ae_of_all _ fun _ ↦ by
        dsimp; rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]))
  have hpol := ((hparseval hadd_lp).sub (hparseval hsub_lp)).div_const 4
  have hrhs : (((∫ x in (0 : ℝ)..1, (f x + g x) ^ 2) - (∫ x in (0 : ℝ)..1, (f x + g x)) ^ 2) -
        ((∫ x in (0 : ℝ)..1, (f x - g x) ^ 2) - (∫ x in (0 : ℝ)..1, (f x - g x)) ^ 2)) / 4 =
      (∫ x in (0 : ℝ)..1, f x * g x) -
        (∫ x in (0 : ℝ)..1, f x) * (∫ x in (0 : ℝ)..1, g x) := by
    have h1 : (∫ x in (0 : ℝ)..1, (f x + g x) ^ 2) - ∫ x in (0 : ℝ)..1, (f x - g x) ^ 2 =
        4 * ∫ x in (0 : ℝ)..1, f x * g x := by
      rw [← intervalIntegral.integral_sub (to_sq hadd_lp) (to_sq hsub_lp),
        ← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun _ _ ↦ by ring
    rw [intervalIntegral.integral_add (to_ii hf) (to_ii hg),
      intervalIntegral.integral_sub (to_ii hf) (to_ii hg)]
    linarith
  rw [hrhs] at hpol
  exact hpol.congr_fun fun p ↦ by
    set ω : ℝ := 2 * Real.pi * ((p : ℝ) + 1)
    have hcf := mul_bdd_int (to_L1 hf) (by fun_prop) fun x ↦ Real.abs_cos_le_one (ω * x)
    have hcg := mul_bdd_int (to_L1 hg) (by fun_prop) fun x ↦ Real.abs_cos_le_one (ω * x)
    have hsf := mul_bdd_int (to_L1 hf) (by fun_prop) fun x ↦ Real.abs_sin_le_one (ω * x)
    have hsg := mul_bdd_int (to_L1 hg) (by fun_prop) fun x ↦ Real.abs_sin_le_one (ω * x)
    rw [show ∫ x in (0 : ℝ)..1, Real.cos (ω * x) * (f x + g x) =
          (∫ x in (0 : ℝ)..1, Real.cos (ω * x) * f x) +
            ∫ x in (0 : ℝ)..1, Real.cos (ω * x) * g x by
          rw [← intervalIntegral.integral_add hcf hcg]
          exact intervalIntegral.integral_congr fun _ _ ↦ by ring,
      show ∫ x in (0 : ℝ)..1, Real.cos (ω * x) * (f x - g x) =
          (∫ x in (0 : ℝ)..1, Real.cos (ω * x) * f x) -
            ∫ x in (0 : ℝ)..1, Real.cos (ω * x) * g x by
          rw [← intervalIntegral.integral_sub hcf hcg]
          exact intervalIntegral.integral_congr fun _ _ ↦ by ring,
      show ∫ x in (0 : ℝ)..1, Real.sin (ω * x) * (f x + g x) =
          (∫ x in (0 : ℝ)..1, Real.sin (ω * x) * f x) +
            ∫ x in (0 : ℝ)..1, Real.sin (ω * x) * g x by
          rw [← intervalIntegral.integral_add hsf hsg]
          exact intervalIntegral.integral_congr fun _ _ ↦ by ring,
      show ∫ x in (0 : ℝ)..1, Real.sin (ω * x) * (f x - g x) =
          (∫ x in (0 : ℝ)..1, Real.sin (ω * x) * f x) -
            ∫ x in (0 : ℝ)..1, Real.sin (ω * x) * g x by
          rw [← intervalIntegral.integral_sub hsf hsg]
          exact intervalIntegral.integral_congr fun _ _ ↦ by ring]
    ring

private lemma memLp_log_Gamma_Ioc :
    MemLp (fun α : ℝ ↦ Real.log (Real.Gamma α)) 2 (volume.restrict (Ioc (0 : ℝ) 1)) := by
  let μ := volume.restrict (Ioc (0 : ℝ) 1)
  have hlog_L2 : MemLp (fun α : ℝ ↦ Real.log α) 2 μ := by
    rw [memLp_two_iff_integrable_sq Real.measurable_log.aestronglyMeasurable]
    refine (((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
      (intervalIntegral.intervalIntegrable_rpow' (by norm_num : (-1 : ℝ) < -1 / 2))).const_mul
      16).mono' (Real.measurable_log.pow_const 2).aestronglyMeasurable
      ((ae_restrict_mem measurableSet_Ioc).mono fun α ⟨hα0, hα1⟩ ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        have hlog_le : -Real.log α ≤ 4 * α ^ (-1 / 4 : ℝ) := by
          have h1 := (Real.log_le_sub_one_of_pos
            (inv_pos.mpr (Real.rpow_pos_of_pos hα0 (1 / 4)))).trans
            (by linarith : _ ≤ (α ^ (1 / 4 : ℝ))⁻¹)
          rw [Real.log_inv, Real.log_rpow hα0, ← Real.rpow_neg hα0.le] at h1
          linarith
        exact (by nlinarith [Real.log_nonpos hα0.le hα1] :
          Real.log α ^ 2 ≤ (4 * α ^ (-1 / 4 : ℝ)) ^ 2).trans_eq
          (by
            rw [mul_pow, ← Real.rpow_natCast (α ^ (-1 / 4 : ℝ)), ← Real.rpow_mul hα0.le]
            norm_num))
  have hcont : ContinuousOn (fun α : ℝ ↦ Real.log (Real.Gamma (α + 1))) (Icc (0 : ℝ) 1) :=
    fun α hα ↦ (by
      simpa [add_comm] using hasDerivAt_log_Gamma_one_add (x := α) (by linarith [hα.1]) :
      HasDerivAt (fun t : ℝ ↦ Real.log (Real.Gamma (t + 1))) _ α).continuousAt.continuousWithinAt
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
  exact ((MemLp.of_bound ((hcont.mono Ioc_subset_Icc_self).aestronglyMeasurable
    measurableSet_Ioc) C ((ae_restrict_mem measurableSet_Ioc).mono fun α hα ↦
      hC α (Ioc_subset_Icc_self hα))).sub hlog_L2).ae_eq
    ((ae_restrict_mem measurableSet_Ioc).mono fun α ⟨hα0, _⟩ ↦ by
      dsimp
      rw [Real.Gamma_add_one hα0.ne', Real.log_mul hα0.ne' (Real.Gamma_pos_of_pos hα0).ne']
      ring)

private lemma intervalIntegrable_log_sin_pi :
    IntervalIntegrable (fun x : ℝ ↦ Real.log (Real.sin (Real.pi * x))) volume 0 1 := by
  have hlg1 : IntervalIntegrable (fun x : ℝ ↦ Real.log (Real.Gamma (1 - x))) volume 0 1 := by
    have hc := Real.intervalIntegrable_log_Gamma.comp_sub_left 1
    simpa only [sub_zero, sub_self] using hc.symm
  have hsum : IntervalIntegrable
      (fun x : ℝ ↦ Real.log Real.pi - Real.log (Real.Gamma x) - Real.log (Real.Gamma (1 - x)))
      volume 0 1 :=
    (intervalIntegrable_const.sub Real.intervalIntegrable_log_Gamma).sub hlg1
  have hae : ∀ᵐ x ∂volume, x ∈ uIoc (0 : ℝ) 1 →
      Real.log Real.pi - Real.log (Real.Gamma x) - Real.log (Real.Gamma (1 - x)) =
        Real.log (Real.sin (Real.pi * x)) := by
    have hne1 : ∀ᵐ x : ℝ ∂volume, x ≠ 1 := ae_iff.mpr (by simp)
    filter_upwards [hne1] with x hx1ne hx
    rw [uIoc_of_le zero_le_one] at hx
    have hx0 : 0 < x := hx.1
    have hx1 : x < 1 := lt_of_le_of_ne hx.2 hx1ne
    have hsin_pos : 0 < Real.sin (Real.pi * x) :=
      Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [Real.pi_pos])
    have hG1 := Real.Gamma_pos_of_pos hx0
    have hG2 := Real.Gamma_pos_of_pos (sub_pos.mpr hx1)
    have hlog := congrArg Real.log (Real.Gamma_mul_Gamma_one_sub x)
    rw [Real.log_mul hG1.ne' hG2.ne', Real.log_div Real.pi_ne_zero hsin_pos.ne'] at hlog
    linarith
  exact hsum.congr_ae ((ae_restrict_iff' measurableSet_uIoc).mpr hae)

private noncomputable def chebyshevTrigKernel (k : ℕ) (x : ℝ) : ℝ :=
  2 * ∑ j ∈ Finset.range k, Real.cos ((2 * (j : ℝ) + 1) * Real.pi * x)

private noncomputable def chebyshevCosSum (k : ℕ) (x : ℝ) : ℝ :=
  ∑ j ∈ Finset.range k,
    (Real.cos (2 * Real.pi * (j : ℝ) * x) + Real.cos (2 * Real.pi * ((j : ℝ) + 1) * x))

private lemma sin_two_pi_mul_eq_sin_pi_mul_chebyshevTrigKernel (k : ℕ) (x : ℝ) :
    Real.sin (2 * Real.pi * (k : ℝ) * x) = Real.sin (Real.pi * x) * chebyshevTrigKernel k x := by
  induction k with
  | zero => simp [chebyshevTrigKernel]
  | succ k ih =>
    have hstep : Real.sin (Real.pi * x) * chebyshevTrigKernel (k + 1) x =
        Real.sin (Real.pi * x) * chebyshevTrigKernel k x +
          Real.sin (Real.pi * x) * (2 * Real.cos ((2 * (k : ℝ) + 1) * Real.pi * x)) := by
      rw [chebyshevTrigKernel, Finset.sum_range_succ, mul_add, ← chebyshevTrigKernel]
      ring
    have htrig : Real.sin (2 * Real.pi * ((k + 1 : ℕ) : ℝ) * x) -
        Real.sin (2 * Real.pi * (k : ℝ) * x) =
        Real.sin (Real.pi * x) * (2 * Real.cos ((2 * (k : ℝ) + 1) * Real.pi * x)) := by
      rw [show 2 * Real.pi * ((k + 1 : ℕ) : ℝ) * x =
          (2 * (k : ℝ) + 1) * Real.pi * x + Real.pi * x by push_cast; ring,
        show 2 * Real.pi * (k : ℝ) * x =
          (2 * (k : ℝ) + 1) * Real.pi * x - Real.pi * x by ring,
        Real.sin_add, Real.sin_sub]
      ring
    linarith

private lemma chebyshevTrigKernel_mul_cos_eq_chebyshevCosSum (k : ℕ) (x : ℝ) :
    chebyshevTrigKernel k x * Real.cos (Real.pi * x) = chebyshevCosSum k x := by
  rw [chebyshevTrigKernel, chebyshevCosSum, mul_assoc, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [show 2 * Real.pi * (j : ℝ) * x =
      (2 * (j : ℝ) + 1) * Real.pi * x - Real.pi * x by ring,
    show 2 * Real.pi * ((j : ℝ) + 1) * x =
      (2 * (j : ℝ) + 1) * Real.pi * x + Real.pi * x by ring,
    Real.cos_sub, Real.cos_add]
  ring

private lemma continuous_chebyshevCosSum (k : ℕ) : Continuous (chebyshevCosSum k) := by
  unfold chebyshevCosSum
  fun_prop

private lemma integral_chebyshevCosSum {k : ℕ} (hk : 1 ≤ k) :
    ∫ x in (0 : ℝ)..1, chebyshevCosSum k x = 1 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  induction m with
  | zero =>
    simp only [zero_add, chebyshevCosSum, Finset.sum_range_one, Nat.cast_zero, mul_zero,
      zero_mul, Real.cos_zero, zero_add, mul_one]
    rw [intervalIntegral.integral_add intervalIntegrable_const
      ((by fun_prop : Continuous _).intervalIntegrable 0 1),
      show 2 * Real.pi = 2 * Real.pi * ((1 : ℕ) : ℝ) by push_cast; ring,
      integral_cos_two_pi_nat_of_pos le_rfl]
    simp
  | succ m ih =>
    have hstep : chebyshevCosSum (m + 1 + 1) =
        fun x : ℝ ↦ chebyshevCosSum (m + 1) x +
          (Real.cos (2 * Real.pi * ((m + 1 : ℕ) : ℝ) * x) +
            Real.cos (2 * Real.pi * ((m + 2 : ℕ) : ℝ) * x)) := by
      funext x
      simp only [chebyshevCosSum, Finset.sum_range_succ]
      rw [show (((m + 1 : ℕ) : ℝ) + 1) = ((m + 2 : ℕ) : ℝ) by push_cast; ring]
    rw [hstep, intervalIntegral.integral_add
      ((continuous_chebyshevCosSum (m + 1)).intervalIntegrable 0 1)
      ((by fun_prop : Continuous _).intervalIntegrable 0 1),
      ih (by omega), intervalIntegral.integral_add
      ((by fun_prop : Continuous _).intervalIntegrable 0 1)
      ((by fun_prop : Continuous _).intervalIntegrable 0 1),
      integral_cos_two_pi_nat_of_pos (by omega),
      integral_cos_two_pi_nat_of_pos (by omega)]
    ring

private lemma integral_cos_two_pi_mul_log_sin_pi {k : ℕ} (hk : 1 ≤ k) :
    ∫ x in (0 : ℝ)..1, Real.cos (2 * Real.pi * (k : ℝ) * x) * Real.log (Real.sin (Real.pi * x)) =
      -1 / (2 * (k : ℝ)) := by
  set ω : ℝ := 2 * Real.pi * (k : ℝ)
  have hω : ω ≠ 0 := by positivity
  have hkR : (k : ℝ) ≠ 0 := by positivity
  let F : ℝ → ℝ := fun x ↦ Real.sin (ω * x) / ω * Real.log (Real.sin (Real.pi * x))
  let G : ℝ → ℝ := fun x ↦
    Real.cos (ω * x) * Real.log (Real.sin (Real.pi * x)) +
      (1 / (2 * (k : ℝ))) * chebyshevCosSum k x
  have hF_eq : ∀ x : ℝ, F x =
      (chebyshevTrigKernel k x / ω) *
        (Real.sin (Real.pi * x) * Real.log (Real.sin (Real.pi * x))) :=
    fun x ↦ by
      dsimp [F, ω]
      rw [sin_two_pi_mul_eq_sin_pi_mul_chebyshevTrigKernel]
      ring
  have hderiv : ∀ x ∈ Ioo (0 : ℝ) 1, HasDerivAt F (G x) x := fun x ⟨hx0, hx1⟩ ↦ by
    have hsin_pos : 0 < Real.sin (Real.pi * x) :=
      Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [Real.pi_pos])
    have hd1 : HasDerivAt (fun t : ℝ ↦ Real.sin (ω * t) / ω) (Real.cos (ω * x)) x :=
      ((hasDerivAt_sin_mul ω x).div_const ω).congr_deriv (by field_simp [hω])
    have hd2 : HasDerivAt (fun t : ℝ ↦ Real.log (Real.sin (Real.pi * t)))
        (Real.cos (Real.pi * x) * Real.pi / Real.sin (Real.pi * x)) x := by
      simpa [div_eq_inv_mul, mul_comm] using
        HasDerivAt.log (hasDerivAt_sin_mul Real.pi x) hsin_pos.ne'
    refine (hd1.mul hd2).congr_deriv ?_
    dsimp [G, ω]
    rw [sin_two_pi_mul_eq_sin_pi_mul_chebyshevTrigKernel,
      ← chebyshevTrigKernel_mul_cos_eq_chebyshevCosSum]
    field_simp [hsin_pos.ne', Real.pi_ne_zero, hkR]
  have hint_cos_log : IntervalIntegrable
      (fun x : ℝ ↦ Real.cos (ω * x) * Real.log (Real.sin (Real.pi * x))) volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr
      (integrableOn_mul_bdd
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
          intervalIntegrable_log_sin_pi)
        (by fun_prop : Continuous fun x : ℝ ↦ Real.cos (ω * x)).aestronglyMeasurable
        (ae_of_all _ fun _ ↦ Real.abs_cos_le_one _))
  have hint_cheb : IntervalIntegrable
      (fun x : ℝ ↦ (1 / (2 * (k : ℝ))) * chebyshevCosSum k x) volume 0 1 :=
    ((continuous_chebyshevCosSum k).const_mul _).intervalIntegrable 0 1
  have hlog_lim : Tendsto (fun u : ℝ ↦ u * Real.log u) (𝓝[>] 0) (𝓝 0) := by
    simpa [mul_comm] using tendsto_log_mul_rpow_nhdsGT_zero zero_lt_one
  have hcont_K : Continuous (fun x : ℝ ↦ chebyshevTrigKernel k x / ω) := by
    unfold chebyshevTrigKernel; fun_prop
  have hcont_sin : Continuous (fun x : ℝ ↦ Real.sin (Real.pi * x)) := by fun_prop
  have ha : Tendsto F (𝓝[>] 0) (𝓝 0) := by
    have h0 : Tendsto (fun x : ℝ ↦ Real.sin (Real.pi * x)) (𝓝[>] 0) (𝓝 0) := by
      simpa using tendsto_nhdsWithin_of_tendsto_nhds ((hcont_sin.continuousAt (x := 0)).tendsto)
    have hpos0 : ∀ᶠ x in 𝓝[>] (0 : ℝ), Real.sin (Real.pi * x) ∈ Ioi (0 : ℝ) := by
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with x ⟨hx0, hx1⟩
      exact Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [Real.pi_pos])
    have hsin0 : Tendsto (fun x : ℝ ↦ Real.sin (Real.pi * x)) (𝓝[>] 0) (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.mpr ⟨h0, hpos0⟩
    have hm := (tendsto_nhdsWithin_of_tendsto_nhds
      ((hcont_K.continuousAt (x := 0)).tendsto)).mul (hlog_lim.comp hsin0)
    rw [mul_zero] at hm
    exact hm.congr' (Eventually.of_forall fun x ↦ (hF_eq x).symm)
  have hb : Tendsto F (𝓝[<] 1) (𝓝 0) := by
    have h1 : Tendsto (fun x : ℝ ↦ Real.sin (Real.pi * x)) (𝓝[<] 1) (𝓝 0) := by
      simpa [Real.sin_pi] using
        tendsto_nhdsWithin_of_tendsto_nhds ((hcont_sin.continuousAt (x := 1)).tendsto)
    have hpos1 : ∀ᶠ x in 𝓝[<] (1 : ℝ), Real.sin (Real.pi * x) ∈ Ioi (0 : ℝ) := by
      filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with x ⟨hx0, hx1⟩
      exact Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [Real.pi_pos])
    have hsin1 : Tendsto (fun x : ℝ ↦ Real.sin (Real.pi * x)) (𝓝[<] 1) (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.mpr ⟨h1, hpos1⟩
    have hm := (tendsto_nhdsWithin_of_tendsto_nhds
      ((hcont_K.continuousAt (x := 1)).tendsto)).mul (hlog_lim.comp hsin1)
    rw [mul_zero] at hm
    exact hm.congr' (Eventually.of_forall fun x ↦ (hF_eq x).symm)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto zero_lt_one hderiv
    (hint_cos_log.add hint_cheb) ha hb
  rw [sub_zero, intervalIntegral.integral_add hint_cos_log hint_cheb,
    intervalIntegral.integral_const_mul, integral_chebyshevCosSum hk, mul_one] at hftc
  linarith [show -1 / (2 * (k : ℝ)) = -(1 / (2 * (k : ℝ))) by ring]

private lemma integral_cos_two_pi_mul_log_Gamma {k : ℕ} (hk : 1 ≤ k) :
    ∫ x in (0 : ℝ)..1, Real.cos (2 * Real.pi * (k : ℝ) * x) * Real.log (Real.Gamma x) =
      1 / (4 * (k : ℝ)) := by
  set ω : ℝ := 2 * Real.pi * (k : ℝ)
  have hk0 : (k : ℝ) ≠ 0 := by positivity
  have hcos_lg : IntervalIntegrable
      (fun x : ℝ ↦ Real.cos (ω * x) * Real.log (Real.Gamma x)) volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr
      (integrableOn_mul_bdd
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
          Real.intervalIntegrable_log_Gamma)
        (by fun_prop : Continuous fun x : ℝ ↦ Real.cos (ω * x)).aestronglyMeasurable
        (ae_of_all _ fun _ ↦ Real.abs_cos_le_one _))
  have hcos_lg1 : IntervalIntegrable
      (fun x : ℝ ↦ Real.cos (ω * x) * Real.log (Real.Gamma (1 - x))) volume 0 1 := by
    have hc := hcos_lg.comp_sub_left 1
    simp only [sub_zero, sub_self] at hc
    refine hc.symm.congr fun x _ ↦ ?_
    rw [show ω * (1 - x) = ((2 * k : ℕ) : ℝ) * Real.pi - ω * x by dsimp [ω]; push_cast; ring,
      Real.cos_sub, Real.cos_nat_mul_pi, Real.sin_nat_mul_pi, pow_mul]
    norm_num
  have hsymm : ∫ x in (0 : ℝ)..1, Real.cos (ω * x) * Real.log (Real.Gamma (1 - x)) =
      ∫ x in (0 : ℝ)..1, Real.cos (ω * x) * Real.log (Real.Gamma x) := by
    have hc := intervalIntegral.integral_comp_sub_left
      (fun x : ℝ ↦ Real.cos (ω * x) * Real.log (Real.Gamma x)) (1 : ℝ) (a := (0 : ℝ)) (b := 1)
    simp only [sub_zero, sub_self] at hc
    rw [← hc]
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    rw [show ω * (1 - x) = ((2 * k : ℕ) : ℝ) * Real.pi - ω * x by dsimp [ω]; push_cast; ring,
      Real.cos_sub, Real.cos_nat_mul_pi, Real.sin_nat_mul_pi, pow_mul]
    norm_num
  have hcos_lsin : IntervalIntegrable
      (fun x : ℝ ↦ Real.cos (ω * x) * Real.log (Real.sin (Real.pi * x))) volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr
      (integrableOn_mul_bdd
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
          intervalIntegrable_log_sin_pi)
        (by fun_prop : Continuous fun x : ℝ ↦ Real.cos (ω * x)).aestronglyMeasurable
        (ae_of_all _ fun _ ↦ Real.abs_cos_le_one _))
  have hrefl_int : (∫ x in (0 : ℝ)..1, Real.cos (ω * x) * Real.log (Real.Gamma x)) +
      (∫ x in (0 : ℝ)..1, Real.cos (ω * x) * Real.log (Real.Gamma (1 - x))) =
      -(∫ x in (0 : ℝ)..1, Real.cos (ω * x) * Real.log (Real.sin (Real.pi * x))) := by
    have hconst : ∫ x in (0 : ℝ)..1, Real.cos (ω * x) * Real.log Real.pi = 0 := by
      rw [intervalIntegral.integral_mul_const, integral_cos_two_pi_nat_of_pos hk, zero_mul]
    have heq_sub : (∫ x in (0 : ℝ)..1, Real.cos (ω * x) * Real.log (Real.Gamma x)) +
        (∫ x in (0 : ℝ)..1, Real.cos (ω * x) * Real.log (Real.Gamma (1 - x))) =
        (∫ x in (0 : ℝ)..1, Real.cos (ω * x) * Real.log Real.pi) -
          ∫ x in (0 : ℝ)..1, Real.cos (ω * x) * Real.log (Real.sin (Real.pi * x)) := by
      rw [← intervalIntegral.integral_add hcos_lg hcos_lg1,
        ← intervalIntegral.integral_sub ((by fun_prop : Continuous _).intervalIntegrable 0 1)
          hcos_lsin]
      have hne1 : ∀ᵐ x : ℝ ∂volume, x ≠ 1 := ae_iff.mpr (by simp)
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [hne1] with x hx1ne hx
      rw [uIoc_of_le zero_le_one] at hx
      have hx0 : 0 < x := hx.1
      have hx1 : x < 1 := lt_of_le_of_ne hx.2 hx1ne
      have hsin_pos : 0 < Real.sin (Real.pi * x) :=
        Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [Real.pi_pos])
      have hG1 := Real.Gamma_pos_of_pos hx0
      have hG2 := Real.Gamma_pos_of_pos (sub_pos.mpr hx1)
      have hrefl := Real.Gamma_mul_Gamma_one_sub x
      change Real.cos (ω * x) * Real.log (Real.Gamma x) +
          Real.cos (ω * x) * Real.log (Real.Gamma (1 - x)) =
        Real.cos (ω * x) * Real.log Real.pi -
          Real.cos (ω * x) * Real.log (Real.sin (Real.pi * x))
      rw [← mul_add, ← Real.log_mul hG1.ne' hG2.ne', hrefl,
        Real.log_div Real.pi_ne_zero hsin_pos.ne']
      ring
    rw [heq_sub, hconst, zero_sub]
  rw [hsymm, integral_cos_two_pi_mul_log_sin_pi hk] at hrefl_int
  linarith [show -(-1 / (2 * (k : ℝ))) = 2 * (1 / (4 * (k : ℝ))) by field_simp [hk0]; ring]

/-- Closed finite evaluation of the log-Gamma moment $L_p = \int_0^1 x^p \log\Gamma(x)\,dx$
in terms of $\gamma$, $\log 2$, $\log \pi$, odd Riemann zeta values, and derivatives of $\zeta$
at positive even integers. -/
theorem logGammaMoment_eq_closed_form (p : ℕ) :
    logGammaMoment p =
      (Real.eulerMascheroniConstant + Real.log 2) * (1 / (2 * ((p : ℝ) + 1)) - 1 / ((p : ℝ) + 2)) +
        Real.log Real.pi * (1 / ((p : ℝ) + 1) - 1 / ((p : ℝ) + 2)) +
        Real.log 2 / (2 * ((p : ℝ) + 1)) +
        (1 / 2 : ℝ) * ∑ l ∈ Finset.Icc 1 (p / 2),
          (-1 : ℝ) ^ (l + 1) * ((Nat.factorial p : ℝ) / (Nat.factorial (p - 2 * l + 1) : ℝ)) *
            ((riemannZeta (2 * (l : ℂ) + 1)).re / (2 * Real.pi) ^ (2 * l)) +
        (1 / Real.pi) * ∑ l ∈ Finset.range ((p + 1) / 2),
          (-1 : ℝ) ^ l * ((Nat.factorial p : ℝ) / (Nat.factorial (p - 2 * l) : ℝ)) *
            ((deriv riemannZeta (2 * (l : ℂ) + 2)).re / (2 * Real.pi) ^ (2 * l + 1)) := by
  let μ := volume.restrict (Ioc (0 : ℝ) 1)
  set c : ℝ := Real.eulerMascheroniConstant + Real.log (2 * Real.pi)
  let f : ℝ → ℝ := fun x ↦ x ^ p
  let h : ℝ → ℝ := fun x ↦ Real.log (Real.Gamma x) - (1 / 2 - x) * c
  have hf_lp : MemLp (fun x : ℝ ↦ (f x : ℂ)) 2 μ := by
    refine Complex.ofRealCLM.comp_memLp' ?_
    exact MemLp.of_bound ((continuous_pow p).aestronglyMeasurable) 1
      ((ae_restrict_mem measurableSet_Ioc).mono fun x ⟨hx0, hx1⟩ ↦ by
        change ‖x ^ p‖ ≤ 1
        rw [Real.norm_eq_abs, abs_of_pos (pow_pos hx0 p)]
        exact pow_le_one₀ hx0.le hx1)
  have hlin_lp : MemLp (fun x : ℝ ↦ (1 / 2 - x) * c) 2 μ :=
    MemLp.of_bound ((by fun_prop : Continuous fun x : ℝ ↦ (1 / 2 - x) * c).aestronglyMeasurable)
      |c| ((ae_restrict_mem measurableSet_Ioc).mono fun x ⟨hx0, hx1⟩ ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_of_le_one_left (abs_nonneg c) (abs_le.mpr ⟨by linarith, by linarith⟩))
  have hh_lp : MemLp (fun x : ℝ ↦ (h x : ℂ)) 2 μ :=
    Complex.ofRealCLM.comp_memLp' (memLp_log_Gamma_Ioc.sub hlin_lp)
  have hf_int0 : ∫ x in (0 : ℝ)..1, f x = 1 / ((p : ℝ) + 1) := by
    simp [f, integral_pow]
  have hh_int0 : ∫ x in (0 : ℝ)..1, h x = Real.log (2 * Real.pi) / 2 := by
    dsimp [h]
    rw [intervalIntegral.integral_sub Real.intervalIntegrable_log_Gamma
        ((by fun_prop : Continuous _).intervalIntegrable 0 1),
      Real.integral_log_Gamma_zero_one, intervalIntegral.integral_mul_const,
      intervalIntegral.integral_sub intervalIntegrable_const
        ((by fun_prop : Continuous _).intervalIntegrable 0 1),
      integral_id]
    norm_num
  have hfh_int : ∫ x in (0 : ℝ)..1, f x * h x =
      logGammaMoment p - c * (1 / (2 * ((p : ℝ) + 1)) - 1 / ((p : ℝ) + 2)) := by
    have hfg : IntervalIntegrable (fun x : ℝ ↦ x ^ p * Real.log (Real.Gamma x)) volume 0 1 :=
      Real.intervalIntegrable_log_Gamma.continuousOn_mul (by fun_prop)
    have hflin : IntervalIntegrable (fun x : ℝ ↦ x ^ p * ((1 / 2 - x) * c)) volume 0 1 :=
      (by fun_prop : Continuous _).intervalIntegrable 0 1
    rw [show (fun x : ℝ ↦ f x * h x) =
          fun x : ℝ ↦ x ^ p * Real.log (Real.Gamma x) - x ^ p * ((1 / 2 - x) * c) by
        funext x; dsimp [f, h]; ring,
      intervalIntegral.integral_sub hfg hflin, ← logGammaMoment_def]
    congr 1
    rw [show (fun x : ℝ ↦ x ^ p * ((1 / 2 - x) * c)) =
          fun x : ℝ ↦ c * ((1 / 2 : ℝ) * x ^ p - x ^ (p + 1)) by
        funext x; rw [pow_succ]; ring,
      intervalIntegral.integral_const_mul,
      intervalIntegral.integral_sub ((by fun_prop : Continuous _).intervalIntegrable 0 1)
        ((by fun_prop : Continuous _).intervalIntegrable 0 1),
      intervalIntegral.integral_const_mul, integral_pow, integral_pow]
    push_cast
    have hp1 : (p : ℝ) + 1 ≠ 0 := by positivity
    have hp2 : (p : ℝ) + 2 ≠ 0 := by positivity
    simp only [one_pow, zero_pow (Nat.succ_ne_zero _), sub_zero]
    field_simp [hp1, hp2]
    ring
  have hh_cos : ∀ n : ℕ,
      ∫ x in (0 : ℝ)..1, Real.cos (2 * Real.pi * ((n : ℝ) + 1) * x) * h x =
        1 / (4 * ((n : ℝ) + 1)) := fun n ↦ by
    set k : ℕ := n + 1
    have hk : 1 ≤ k := by omega
    have hkcast : (n : ℝ) + 1 = (k : ℝ) := by dsimp [k]; push_cast; rfl
    rw [hkcast]
    have hcos_lg : IntervalIntegrable
        (fun x : ℝ ↦ Real.cos (2 * Real.pi * (k : ℝ) * x) * Real.log (Real.Gamma x)) volume 0 1 :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr
        (integrableOn_mul_bdd
          ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
            Real.intervalIntegrable_log_Gamma)
          (by fun_prop : Continuous _).aestronglyMeasurable
          (ae_of_all _ fun _ ↦ Real.abs_cos_le_one _))
    rw [show (fun x : ℝ ↦ Real.cos (2 * Real.pi * (k : ℝ) * x) * h x) =
          fun x : ℝ ↦ Real.cos (2 * Real.pi * (k : ℝ) * x) * Real.log (Real.Gamma x) -
            c * ((1 / 2 : ℝ) * Real.cos (2 * Real.pi * (k : ℝ) * x) -
              x * Real.cos (2 * Real.pi * (k : ℝ) * x)) by
        funext x; dsimp [h]; ring,
      intervalIntegral.integral_sub hcos_lg ((by fun_prop : Continuous _).intervalIntegrable 0 1),
      integral_cos_two_pi_mul_log_Gamma hk, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_sub ((by fun_prop : Continuous _).intervalIntegrable 0 1)
        ((by fun_prop : Continuous _).intervalIntegrable 0 1),
      intervalIntegral.integral_const_mul, integral_cos_two_pi_nat_of_pos hk]
    have hxcos := integral_pow_mul_cos_two_pi_mul 1 hk
    simp only [pow_one, Nat.reduceDiv, Finset.Icc_eq_empty_of_lt (by omega : 1 / 2 < 1),
      Finset.sum_empty] at hxcos
    rw [hxcos]
    ring
  have hh_sin : ∀ n : ℕ,
      ∫ x in (0 : ℝ)..1, Real.sin (2 * Real.pi * ((n : ℝ) + 1) * x) * h x =
        Real.log ((n : ℝ) + 1) / (2 * Real.pi * ((n : ℝ) + 1)) := fun n ↦ by
    set k : ℕ := n + 1
    have hk : 1 ≤ k := by omega
    have hkcast : (n : ℝ) + 1 = (k : ℝ) := by dsimp [k]; push_cast; rfl
    rw [hkcast]
    have hkpos : 0 < (k : ℝ) := by positivity
    rw [show (fun x : ℝ ↦ Real.sin (2 * Real.pi * (k : ℝ) * x) * h x) =
          fun x : ℝ ↦ Real.sin (2 * Real.pi * (k : ℝ) * x) * Real.log (Real.Gamma x) -
            c * ((1 / 2 : ℝ) * Real.sin (2 * Real.pi * (k : ℝ) * x) -
              x * Real.sin (2 * Real.pi * (k : ℝ) * x)) by
        funext x; dsimp [h]; ring,
      intervalIntegral.integral_sub (Real.intervalIntegrable_sin_mul_log_Gamma k)
        ((by fun_prop : Continuous _).intervalIntegrable 0 1),
      Real.integral_sin_two_pi_mul_log_Gamma hk, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_sub ((by fun_prop : Continuous _).intervalIntegrable 0 1)
        ((by fun_prop : Continuous _).intervalIntegrable 0 1),
      intervalIntegral.integral_const_mul, integral_sin_two_pi_nat k]
    have hxsin := integral_pow_mul_sin_two_pi_mul 1 hk
    simp only [pow_one, show (1 + 1) / 2 = 1 by omega, Finset.sum_range_one, pow_zero, one_mul,
      Nat.mul_zero, Nat.sub_zero, Nat.factorial_one, Nat.cast_one, div_one] at hxsin
    rw [hxsin, Real.log_mul (by positivity) hkpos.ne']
    dsimp [c]
    have hω : 2 * Real.pi * (k : ℝ) ≠ 0 := by positivity
    field_simp [hω]
    ring
  have hparseval := real_parseval_inner hf_lp hh_lp
  rw [hf_int0, hh_int0, hfh_int] at hparseval
  let cosTerm : ℕ → ℕ → ℝ := fun l n ↦
    ((1 / 2 : ℝ) * ((-1 : ℝ) ^ (l + 1) *
      ((Nat.factorial p : ℝ) / (Nat.factorial (p - 2 * l + 1) : ℝ)) /
      (2 * Real.pi) ^ (2 * l))) * (1 / ((n : ℝ) + 1) ^ (2 * l + 1))
  have hcos_series : HasSum
      (fun n : ℕ ↦ 2 * ((∫ x in (0 : ℝ)..1,
            Real.cos (2 * Real.pi * ((n : ℝ) + 1) * x) * f x) *
          (∫ x in (0 : ℝ)..1, Real.cos (2 * Real.pi * ((n : ℝ) + 1) * x) * h x)))
      ((1 / 2 : ℝ) * ∑ l ∈ Finset.Icc 1 (p / 2),
        (-1 : ℝ) ^ (l + 1) * ((Nat.factorial p : ℝ) / (Nat.factorial (p - 2 * l + 1) : ℝ)) *
          ((riemannZeta (2 * (l : ℂ) + 1)).re / (2 * Real.pi) ^ (2 * l))) := by
    rw [Finset.mul_sum]
    have hsum_cos : HasSum (fun n : ℕ ↦ ∑ l ∈ Finset.Icc 1 (p / 2), cosTerm l n)
        (∑ l ∈ Finset.Icc 1 (p / 2),
          (1 / 2 : ℝ) * ((-1 : ℝ) ^ (l + 1) *
            ((Nat.factorial p : ℝ) / (Nat.factorial (p - 2 * l + 1) : ℝ)) *
            ((riemannZeta (2 * (l : ℂ) + 1)).re / (2 * Real.pi) ^ (2 * l)))) :=
      hasSum_sum fun l hl ↦ by
        rw [Finset.mem_Icc] at hl
        have hz := (hasSum_one_div_nat_add_one_pow_eq_zeta_re (s := 2 * l + 1) (by omega)).1
        rw [show ((2 * l + 1 : ℕ) : ℂ) = 2 * (l : ℂ) + 1 by push_cast; ring] at hz
        have hm := hz.mul_left
          ((1 / 2 : ℝ) * ((-1 : ℝ) ^ (l + 1) *
            ((Nat.factorial p : ℝ) / (Nat.factorial (p - 2 * l + 1) : ℝ)) /
            (2 * Real.pi) ^ (2 * l)))
        rw [show ((1 / 2 : ℝ) * ((-1 : ℝ) ^ (l + 1) *
              ((Nat.factorial p : ℝ) / (Nat.factorial (p - 2 * l + 1) : ℝ)) /
              (2 * Real.pi) ^ (2 * l))) * (riemannZeta (2 * (l : ℂ) + 1)).re =
            (1 / 2 : ℝ) * ((-1 : ℝ) ^ (l + 1) *
              ((Nat.factorial p : ℝ) / (Nat.factorial (p - 2 * l + 1) : ℝ)) *
              ((riemannZeta (2 * (l : ℂ) + 1)).re / (2 * Real.pi) ^ (2 * l))) by ring] at hm
        exact hm
    refine hsum_cos.congr_fun fun n ↦ ?_
    set k : ℕ := n + 1
    have hk : 1 ≤ k := by omega
    have hkcast : (n : ℝ) + 1 = (k : ℝ) := by dsimp [k]; push_cast; rfl
    rw [hh_cos n, hkcast, show (∫ x in (0 : ℝ)..1,
          Real.cos (2 * Real.pi * (k : ℝ) * x) * f x) =
        ∫ x in (0 : ℝ)..1, x ^ p * Real.cos (2 * Real.pi * (k : ℝ) * x) from
        intervalIntegral.integral_congr fun x _ ↦ by dsimp [f]; ring,
      integral_pow_mul_cos_two_pi_mul p hk, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    dsimp [cosTerm]
    rw [hkcast]
    have hk0 : (k : ℝ) ≠ 0 := by positivity
    have h2pi0 : (2 * Real.pi : ℝ) ≠ 0 := by positivity
    rw [mul_pow, pow_succ (k : ℝ) (2 * l)]
    field_simp [hk0, h2pi0]
    ring
  let sinTerm : ℕ → ℕ → ℝ := fun l n ↦
    (-(1 / Real.pi) * ((-1 : ℝ) ^ l *
      ((Nat.factorial p : ℝ) / (Nat.factorial (p - 2 * l) : ℝ)) /
      (2 * Real.pi) ^ (2 * l + 1))) * (Real.log ((n : ℝ) + 1) / ((n : ℝ) + 1) ^ (2 * l + 2))
  have hsin_series : HasSum
      (fun n : ℕ ↦ 2 * ((∫ x in (0 : ℝ)..1,
            Real.sin (2 * Real.pi * ((n : ℝ) + 1) * x) * f x) *
          (∫ x in (0 : ℝ)..1, Real.sin (2 * Real.pi * ((n : ℝ) + 1) * x) * h x)))
      ((1 / Real.pi) * ∑ l ∈ Finset.range ((p + 1) / 2),
        (-1 : ℝ) ^ l * ((Nat.factorial p : ℝ) / (Nat.factorial (p - 2 * l) : ℝ)) *
          ((deriv riemannZeta (2 * (l : ℂ) + 2)).re / (2 * Real.pi) ^ (2 * l + 1))) := by
    rw [Finset.mul_sum]
    have hsum_sin : HasSum (fun n : ℕ ↦ ∑ l ∈ Finset.range ((p + 1) / 2), sinTerm l n)
        (∑ l ∈ Finset.range ((p + 1) / 2),
          (1 / Real.pi) * ((-1 : ℝ) ^ l *
            ((Nat.factorial p : ℝ) / (Nat.factorial (p - 2 * l) : ℝ)) *
            ((deriv riemannZeta (2 * (l : ℂ) + 2)).re / (2 * Real.pi) ^ (2 * l + 1)))) :=
      hasSum_sum fun l _ ↦ by
        have hz := hasSum_log_div_pow_eq_neg_deriv_riemannZeta (s := 2 * l + 2) (by omega)
        rw [show ((2 * l + 2 : ℕ) : ℂ) = 2 * (l : ℂ) + 2 by push_cast; ring] at hz
        have hm := hz.mul_left
          (-(1 / Real.pi) * ((-1 : ℝ) ^ l *
            ((Nat.factorial p : ℝ) / (Nat.factorial (p - 2 * l) : ℝ)) /
            (2 * Real.pi) ^ (2 * l + 1)))
        rw [show (-(1 / Real.pi) * ((-1 : ℝ) ^ l *
              ((Nat.factorial p : ℝ) / (Nat.factorial (p - 2 * l) : ℝ)) /
              (2 * Real.pi) ^ (2 * l + 1))) * -(deriv riemannZeta (2 * (l : ℂ) + 2)).re =
            (1 / Real.pi) * ((-1 : ℝ) ^ l *
              ((Nat.factorial p : ℝ) / (Nat.factorial (p - 2 * l) : ℝ)) *
              ((deriv riemannZeta (2 * (l : ℂ) + 2)).re / (2 * Real.pi) ^ (2 * l + 1))) by
          ring] at hm
        exact hm
    refine hsum_sin.congr_fun fun n ↦ ?_
    set k : ℕ := n + 1
    have hk : 1 ≤ k := by omega
    have hkcast : (n : ℝ) + 1 = (k : ℝ) := by dsimp [k]; push_cast; rfl
    rw [hh_sin n, hkcast, show (∫ x in (0 : ℝ)..1,
          Real.sin (2 * Real.pi * (k : ℝ) * x) * f x) =
        ∫ x in (0 : ℝ)..1, x ^ p * Real.sin (2 * Real.pi * (k : ℝ) * x) from
        intervalIntegral.integral_congr fun x _ ↦ by dsimp [f]; ring,
      integral_pow_mul_sin_two_pi_mul p hk, neg_mul, mul_neg,
      Finset.sum_mul, Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    dsimp [sinTerm]
    rw [hkcast]
    have hk0 : (k : ℝ) ≠ 0 := by positivity
    have hpi0 : Real.pi ≠ 0 := Real.pi_ne_zero
    rw [mul_pow, pow_succ (k : ℝ) (2 * l + 1)]
    field_simp [hk0, hpi0]
  have heq := (hparseval.congr_fun fun n ↦ by ring).unique (hcos_series.add hsin_series)
  have hlog2pi : Real.log (2 * Real.pi) = Real.log 2 + Real.log Real.pi :=
    Real.log_mul two_ne_zero Real.pi_ne_zero
  dsimp [c] at heq
  rw [hlog2pi] at heq
  have hp1 : (p : ℝ) + 1 ≠ 0 := by positivity
  have hp2 : (p : ℝ) + 2 ≠ 0 := by positivity
  linarith [show (Real.eulerMascheroniConstant + (Real.log 2 + Real.log Real.pi)) *
        (1 / (2 * ((p : ℝ) + 1)) - 1 / ((p : ℝ) + 2)) +
      1 / ((p : ℝ) + 1) * ((Real.log 2 + Real.log Real.pi) / 2) =
      (Real.eulerMascheroniConstant + Real.log 2) *
        (1 / (2 * ((p : ℝ) + 1)) - 1 / ((p : ℝ) + 2)) +
      Real.log Real.pi * (1 / ((p : ℝ) + 1) - 1 / ((p : ℝ) + 2)) +
      Real.log 2 / (2 * ((p : ℝ) + 1)) by
    field_simp [hp1, hp2]; ring]

end Papers.arxiv_2606_23973
