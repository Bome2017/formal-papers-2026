module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sandeep Jangid, Aman Kumbhakar, Juliane U.
   Klamser, Tridib Sadhu, "Current fluctuations in a gas of active Ornstein-Uhlenbeck
   particles", arXiv:2608.25916 (v1), https://arxiv.org/abs/2608.25916. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_25916.Defs

import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Probability.Distributions.Gaussian.Basic
import TauCeti.Probability.Distributions.Gaussian.Cdf

/-!
# Two-Time AOUP Covariance Structure, Marginal Consistency, and Propagator Integrals

This module establishes the two-time covariance identities, strict correlation bounds `|R| < 1`
and `|\tilde{R}| < 1` for `0 < t₁ < t₂`, marginal consistency at `λ₁ = 0` or `λ₂ = 0`, and the
bivariate orthant integrals of `twoTimeQuenchedPropagator` and `twoTimeAnnealedPropagator`.

## Main declarations

* `annealedCov12_eq_quenchedCov12_add`, `quenchedVar_sub_two_mul_quenchedCov12_add`,
  `annealedVar_sub_two_mul_annealedCov12_add` — variance and covariance identities linking
  `\Sigma_{1,2}`, `\tilde{\Sigma}_{1,2}`, `a_{t_i}`, and `\tilde{\sigma}_{t_2 - t_1}^2`.
* `quenchedCov12_pos`, `abs_quenchedCorrCoeff_lt_one`, `annealedCov12_pos`,
  `abs_annealedCorrCoeff_lt_one`, `abs_driftCoeff_mul_div_annealedStd_lt_one` — positivity and
  strict sub-unit bounds for `D > 0`, `τ > 0`, `0 < t₁ < t₂`.
* `twoTimeParticleFactor_zero_right`, `twoTimeParticleFactor_zero_left`,
  `twoTimeAnnealedFactor_zero_right`, `twoTimeAnnealedFactor_zero_left`,
  `twoTimeCgfAnAn_zero_right`, `twoTimeCgfAnAn_zero_left` — marginal consistency.
* `integral_Ioi_twoTimeAnnealedPropagator`, `integral_Iic_twoTimeAnnealedPropagator`,
  `integral_Ioi_twoTimeQuenchedPropagator`, `integral_Iic_twoTimeQuenchedPropagator` — evaluation
  of two-time propagator orthant integrals in terms of `bivariateStdGaussianCDF`.

## Source correspondence

* `Main.tex` (`arXiv:2608.25916v1`), Section "Two-time statistics" (`eq:F12`,
  `eq:bi_variate_gauss`, `eq:R12`, `eq:tidleC12`), and Section "Main results" (line 186).

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set TauCeti.Probability

namespace Papers.arxiv_2608_25916

/-! ### 1. Two-time covariance structure and correlation bounds -/

section CovarianceStructure

/-- Relation `\tilde{\Sigma}_{1,2} = \Sigma_{1,2} + a_{t_1} a_{t_2}` for `D ≥ 0`, `τ > 0`. -/
theorem annealedCov12_eq_quenchedCov12_add {D τ : ℝ} (hD : 0 ≤ D) (hτ : 0 < τ)
    (pe t1 t2 : ℝ) :
    annealedCov12 D τ pe t1 t2 =
      quenchedCov12 D τ pe t1 t2 + driftCoeff D τ pe t1 * driftCoeff D τ pe t2 := by
  simp only [annealedCov12_apply, quenchedCov12_apply, quenchedVar_apply, annealedVar_apply,
    driftCoeff_apply]
  have hsq : (pe * √(D * τ) * (1 - Real.exp (-t1 / τ))) ^ 2 =
      D * τ * pe ^ 2 * (1 - Real.exp (-t1 / τ)) ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (mul_nonneg hD hτ.le)]
    ring
  have hprod : pe * √(D * τ) * (1 - Real.exp (-t1 / τ)) *
      (pe * √(D * τ) * (1 - Real.exp (-t2 / τ))) =
      D * τ * pe ^ 2 * (1 - Real.exp (-t1 / τ)) * (1 - Real.exp (-t2 / τ)) := by
    calc
      pe * √(D * τ) * (1 - Real.exp (-t1 / τ)) *
          (pe * √(D * τ) * (1 - Real.exp (-t2 / τ)))
          = pe ^ 2 * (√(D * τ) * √(D * τ)) *
              (1 - Real.exp (-t1 / τ)) * (1 - Real.exp (-t2 / τ)) := by ring
      _ = D * τ * pe ^ 2 * (1 - Real.exp (-t1 / τ)) * (1 - Real.exp (-t2 / τ)) := by
          rw [Real.mul_self_sqrt (mul_nonneg hD hτ.le)]; ring
  have hexp : Real.exp (-(t2 - t1) / τ) * Real.exp (-t1 / τ) = Real.exp (-t2 / τ) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [hsq, hprod]
  calc
    (2 * D * t1 * (1 + pe ^ 2) - 2 * D * τ * pe ^ 2 * (1 - Real.exp (-t1 / τ)) +
        (2 * D * t2 * (1 + pe ^ 2) - 2 * D * τ * pe ^ 2 * (1 - Real.exp (-t2 / τ))) -
        (2 * D * (t2 - t1) * (1 + pe ^ 2) -
          2 * D * τ * pe ^ 2 * (1 - Real.exp (-(t2 - t1) / τ)))) / 2
        = 2 * D * t1 * (1 + pe ^ 2) - D * τ * pe ^ 2 *
            (1 - Real.exp (-t1 / τ) - Real.exp (-t2 / τ) + Real.exp (-(t2 - t1) / τ)) := by ring
    _ = 2 * D * t1 * (1 + pe ^ 2) - D * τ * pe ^ 2 *
            (1 - Real.exp (-t1 / τ) - Real.exp (-(t2 - t1) / τ) * Real.exp (-t1 / τ) +
              Real.exp (-(t2 - t1) / τ)) := by rw [hexp]
    _ = 2 * D * t1 * (1 + pe ^ 2) - 2 * D * τ * pe ^ 2 * (1 - Real.exp (-t1 / τ)) -
          D * τ * pe ^ 2 * (1 - Real.exp (-t1 / τ)) ^ 2 +
          D * τ * pe ^ 2 * (1 - Real.exp (-t1 / τ)) ^ 2 * (1 - Real.exp (-(t2 - t1) / τ)) +
          D * τ * pe ^ 2 * (1 - Real.exp (-t1 / τ)) *
            (1 - Real.exp (-(t2 - t1) / τ) * Real.exp (-t1 / τ)) := by ring
    _ = _ := by rw [hexp]

/-- Variance-difference identity
`\sigma_{t_1}^2 + \sigma_{t_2}^2 - 2\Sigma_{1,2} =`
`\tilde{\sigma}_{t_2 - t_1}^2 - (a_{t_1} - a_{t_2})^2`. -/
theorem quenchedVar_sub_two_mul_quenchedCov12_add {D τ : ℝ} (hD : 0 ≤ D) (hτ : 0 < τ)
    (pe t1 t2 : ℝ) :
    quenchedVar D τ pe t1 + quenchedVar D τ pe t2 - 2 * quenchedCov12 D τ pe t1 t2 =
      annealedVar D τ pe (t2 - t1) - (driftCoeff D τ pe t1 - driftCoeff D τ pe t2) ^ 2 := by
  have hcov := annealedCov12_eq_quenchedCov12_add hD hτ pe t1 t2
  simp only [annealedCov12_apply, quenchedVar_apply] at hcov ⊢
  linarith

/-- Variance-difference identity
`\tilde{\sigma}_{t_1}^2 + \tilde{\sigma}_{t_2}^2 - 2\tilde{\Sigma}_{1,2} =`
`\tilde{\sigma}_{t_2 - t_1}^2`. -/
theorem annealedVar_sub_two_mul_annealedCov12_add (D τ pe t1 t2 : ℝ) :
    annealedVar D τ pe t1 + annealedVar D τ pe t2 - 2 * annealedCov12 D τ pe t1 t2 =
      annealedVar D τ pe (t2 - t1) := by
  simp only [annealedCov12_apply]
  ring

private lemma intervalIntegral_exp_sub_neg {τ s : ℝ} (hτ : 0 < τ) (t : ℝ) :
    ∫ r in (0 : ℝ)..s, Real.exp (-(t - r) / τ) =
      τ * (Real.exp (-(t - s) / τ) - Real.exp (-t / τ)) := by
  have hderiv : ∀ r ∈ Set.uIcc 0 s,
      HasDerivAt (fun x : ℝ ↦ τ * Real.exp (-(t - x) / τ))
        (Real.exp (-(t - r) / τ)) r := by
    intro r _
    have hsub : HasDerivAt (fun x : ℝ ↦ -(t - x) / τ) (1 / τ) r := by
      have h1 : HasDerivAt (fun x : ℝ ↦ x / τ - t / τ) (1 / τ) r := by
        simpa using ((hasDerivAt_id r).div_const τ).sub_const (t / τ)
      convert h1 using 1
      ext x
      ring
    convert (hsub.exp.const_mul τ) using 1
    field_simp [hτ.ne']
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((by fun_prop : Continuous _).intervalIntegrable 0 s)]
  simp [sub_zero, mul_sub]

private lemma intervalIntegral_exp_two_sub_neg {τ s : ℝ} (hτ : 0 < τ) (t1 t2 : ℝ) :
    ∫ r in (0 : ℝ)..s, Real.exp (-((t1 - r) + (t2 - r)) / τ) =
      (τ / 2) * (Real.exp (-((t1 - s) + (t2 - s)) / τ) - Real.exp (-(t1 + t2) / τ)) := by
  have hderiv : ∀ r ∈ Set.uIcc 0 s,
      HasDerivAt (fun x : ℝ ↦ (τ / 2) * Real.exp (-((t1 - x) + (t2 - x)) / τ))
        (Real.exp (-((t1 - r) + (t2 - r)) / τ)) r := by
    intro r _
    have hsub : HasDerivAt (fun x : ℝ ↦ -((t1 - x) + (t2 - x)) / τ) (2 / τ) r := by
      have h1 : HasDerivAt (fun x : ℝ ↦ (2 * x - (t1 + t2)) / τ) (2 / τ) r := by
        simpa using (((hasDerivAt_id r).const_mul 2).sub_const (t1 + t2)).div_const τ
      convert h1 using 1
      ext x
      ring
    convert (hsub.exp.const_mul (τ / 2)) using 1
    field_simp [hτ.ne']
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((by fun_prop : Continuous _).intervalIntegrable 0 s)]
  simp [sub_zero, mul_sub]

private lemma active_integral_self {D τ : ℝ} (hD : 0 < D) (hτ : 0 < τ) (pe t : ℝ) :
    2 * D * t + 2 * D * pe ^ 2 *
        ∫ r in (0 : ℝ)..t, (1 - Real.exp (-(t - r) / τ)) ^ 2 =
      quenchedVar D τ pe t := by
  have hfun : (fun r : ℝ ↦ (1 - Real.exp (-(t - r) / τ)) ^ 2) =
      fun r : ℝ ↦ 1 - 2 * Real.exp (-(t - r) / τ) + Real.exp (-((t - r) + (t - r)) / τ) := by
    ext r
    have hsq : (Real.exp (-(t - r) / τ)) ^ 2 = Real.exp (-((t - r) + (t - r)) / τ) := by
      rw [sq, ← Real.exp_add]
      congr 1
      ring
    rw [sub_sq, one_pow, hsq]
    ring
  rw [hfun, intervalIntegral.integral_add
    (intervalIntegrable_const.sub
      ((by fun_prop : Continuous _).intervalIntegrable 0 t))
    ((by fun_prop : Continuous _).intervalIntegrable 0 t),
    intervalIntegral.integral_sub intervalIntegrable_const
      ((by fun_prop : Continuous _).intervalIntegrable 0 t),
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
    intervalIntegral_exp_sub_neg hτ t, intervalIntegral_exp_two_sub_neg hτ t t,
    quenchedVar_eq hD hτ pe t]
  have h0 : -(t - t) / τ = 0 := by ring
  have hneg : -((t - t) + (t - t)) / τ = 0 := by ring
  have hneg2 : -(t + t) / τ = -2 * t / τ := by ring
  simp only [smul_eq_mul, sub_zero, mul_one]
  rw [h0, hneg, Real.exp_zero, hneg2]
  ring

private lemma active_integral_cross {D τ : ℝ} (hD : 0 < D) (hτ : 0 < τ) (pe t1 t2 : ℝ) :
    2 * D * t1 + 2 * D * pe ^ 2 *
        ∫ r in (0 : ℝ)..t1, (1 - Real.exp (-(t1 - r) / τ)) * (1 - Real.exp (-(t2 - r) / τ)) =
      quenchedCov12 D τ pe t1 t2 := by
  have hfun : (fun r : ℝ ↦
        (1 - Real.exp (-(t1 - r) / τ)) * (1 - Real.exp (-(t2 - r) / τ))) =
      fun r : ℝ ↦ 1 - Real.exp (-(t1 - r) / τ) - Real.exp (-(t2 - r) / τ) +
        Real.exp (-((t1 - r) + (t2 - r)) / τ) := by
    ext r
    have hmul : Real.exp (-(t1 - r) / τ) * Real.exp (-(t2 - r) / τ) =
        Real.exp (-((t1 - r) + (t2 - r)) / τ) := by
      rw [← Real.exp_add]
      congr 1
      ring
    linarith [mul_sub (1 : ℝ) (Real.exp (-(t1 - r) / τ)) (Real.exp (-(t2 - r) / τ)),
      sub_mul (1 : ℝ) (Real.exp (-(t1 - r) / τ)) (1 - Real.exp (-(t2 - r) / τ))]
  rw [hfun, intervalIntegral.integral_add
    ((intervalIntegrable_const.sub ((by fun_prop : Continuous _).intervalIntegrable 0 t1)).sub
      ((by fun_prop : Continuous _).intervalIntegrable 0 t1))
    ((by fun_prop : Continuous _).intervalIntegrable 0 t1),
    intervalIntegral.integral_sub
      (intervalIntegrable_const.sub ((by fun_prop : Continuous _).intervalIntegrable 0 t1))
      ((by fun_prop : Continuous _).intervalIntegrable 0 t1),
    intervalIntegral.integral_sub intervalIntegrable_const
      ((by fun_prop : Continuous _).intervalIntegrable 0 t1),
    intervalIntegral.integral_const,
    intervalIntegral_exp_sub_neg hτ t1, intervalIntegral_exp_sub_neg hτ t2,
    intervalIntegral_exp_two_sub_neg hτ t1 t2,
    quenchedCov12_apply, quenchedVar_eq hD hτ pe t1, driftCoeff_apply]
  have hsq : (pe * √(D * τ) * (1 - Real.exp (-t1 / τ))) ^ 2 =
      D * τ * pe ^ 2 * (1 - Real.exp (-t1 / τ)) ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
    ring
  have h0 : -(t1 - t1) / τ = 0 := by ring
  have h2 : -((t1 - t1) + (t2 - t1)) / τ = -(t2 - t1) / τ := by ring
  have h3 : -(t1 + t2) / τ = (-t1 / τ) + (-t2 / τ) := by ring
  have h4 : -2 * t1 / τ = (-t1 / τ) + (-t1 / τ) := by ring
  have hexp2 : Real.exp (-(t2 - t1) / τ) * Real.exp (-t1 / τ) = Real.exp (-t2 / τ) := by
    rw [← Real.exp_add]
    congr 1
    ring
  simp only [smul_eq_mul, sub_zero, mul_one]
  rw [hsq, h0, h2, h3, h4, Real.exp_zero, Real.exp_add, Real.exp_add]
  calc
    2 * D * t1 + 2 * D * pe ^ 2 *
        (t1 - τ * (1 - Real.exp (-t1 / τ)) -
          τ * (Real.exp (-(t2 - t1) / τ) - Real.exp (-t2 / τ)) +
          τ / 2 * (Real.exp (-(t2 - t1) / τ) - Real.exp (-t1 / τ) * Real.exp (-t2 / τ)))
        = 2 * D * t1 + D * pe ^ 2 * (2 * t1 - 3 * τ + 4 * τ * Real.exp (-t1 / τ) -
            τ * (Real.exp (-t1 / τ) * Real.exp (-t1 / τ))) +
            D * τ * pe ^ 2 * (1 - Real.exp (-t1 / τ)) ^ 2 * (1 - Real.exp (-(t2 - t1) / τ)) +
            2 * D * τ * pe ^ 2 * Real.exp (-t2 / τ) -
            2 * D * τ * pe ^ 2 * (Real.exp (-(t2 - t1) / τ) * Real.exp (-t1 / τ)) +
            D * τ * pe ^ 2 * (Real.exp (-t1 / τ)) ^ 2 * Real.exp (-(t2 - t1) / τ) -
            D * τ * pe ^ 2 * Real.exp (-t1 / τ) * Real.exp (-t2 / τ) := by ring
    _ = _ := by rw [← hexp2]; ring

/-- Strictly positive quadratic-form lower bound for the quenched two-time covariance matrix when
`D > 0`, `τ > 0`, `0 < t₁ < t₂`. -/
theorem quenchedVar_quadratic_form_ge {D τ t1 t2 : ℝ} (hD : 0 < D) (hτ : 0 < τ)
    (pe : ℝ) (ht1 : 0 < t1) (ht12 : t1 < t2) (c : ℝ) :
    2 * D * (t2 - t1) ≤
      quenchedVar D τ pe t2 - 2 * c * quenchedCov12 D τ pe t1 t2 +
        c ^ 2 * quenchedVar D τ pe t1 := by
  let k1 : ℝ → ℝ := fun r ↦ 1 - Real.exp (-(t1 - r) / τ)
  let k2 : ℝ → ℝ := fun r ↦ 1 - Real.exp (-(t2 - r) / τ)
  have hk1_int : IntervalIntegrable (fun r ↦ k1 r ^ 2) volume 0 t1 :=
    (by fun_prop : Continuous _).intervalIntegrable 0 t1
  have hk12_int : IntervalIntegrable (fun r ↦ k1 r * k2 r) volume 0 t1 :=
    (by fun_prop : Continuous _).intervalIntegrable 0 t1
  have hk2_int1 : IntervalIntegrable (fun r ↦ k2 r ^ 2) volume 0 t1 :=
    (by fun_prop : Continuous _).intervalIntegrable 0 t1
  have hk2_int2 : IntervalIntegrable (fun r ↦ k2 r ^ 2) volume t1 t2 :=
    (by fun_prop : Continuous _).intervalIntegrable t1 t2
  have hk2_split : ∫ r in (0 : ℝ)..t2, k2 r ^ 2 =
      (∫ r in (0 : ℝ)..t1, k2 r ^ 2) + ∫ r in t1..t2, k2 r ^ 2 :=
    (intervalIntegral.integral_add_adjacent_intervals hk2_int1 hk2_int2).symm
  have hdiff_sq : (fun r : ℝ ↦ (k2 r - c * k1 r) ^ 2) =
      fun r : ℝ ↦ k2 r ^ 2 - 2 * c * (k1 r * k2 r) + c ^ 2 * k1 r ^ 2 := by
    ext r
    ring
  have hint_diff : 0 ≤ ∫ r in (0 : ℝ)..t1, (k2 r - c * k1 r) ^ 2 :=
    intervalIntegral.integral_nonneg ht1.le fun r _ ↦ sq_nonneg _
  have hint_tail : 0 ≤ ∫ r in t1..t2, k2 r ^ 2 :=
    intervalIntegral.integral_nonneg ht12.le fun r _ ↦ sq_nonneg _
  have hint_expand : ∫ r in (0 : ℝ)..t1, (k2 r - c * k1 r) ^ 2 =
      (∫ r in (0 : ℝ)..t1, k2 r ^ 2) - 2 * c * (∫ r in (0 : ℝ)..t1, k1 r * k2 r) +
        c ^ 2 * (∫ r in (0 : ℝ)..t1, k1 r ^ 2) := by
    rw [hdiff_sq, intervalIntegral.integral_add
      (hk2_int1.sub (hk12_int.const_mul (2 * c))) (hk1_int.const_mul (c ^ 2)),
      intervalIntegral.integral_sub hk2_int1 (hk12_int.const_mul (2 * c)),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  have hid : quenchedVar D τ pe t2 - 2 * c * quenchedCov12 D τ pe t1 t2 +
      c ^ 2 * quenchedVar D τ pe t1 =
      2 * D * (t2 - t1) + 2 * D * t1 * (c - 1) ^ 2 +
        2 * D * pe ^ 2 * ((∫ r in (0 : ℝ)..t1, (k2 r - c * k1 r) ^ 2) +
          ∫ r in t1..t2, k2 r ^ 2) := by
    rw [← active_integral_self hD hτ pe t2, ← active_integral_cross hD hτ pe t1 t2,
      ← active_integral_self hD hτ pe t1, hk2_split, hint_expand]
    ring
  rw [hid]
  have h1 : 0 ≤ 2 * D * t1 * (c - 1) ^ 2 := by positivity
  have h2 : 0 ≤ 2 * D * pe ^ 2 * ((∫ r in (0 : ℝ)..t1, (k2 r - c * k1 r) ^ 2) +
      ∫ r in t1..t2, k2 r ^ 2) :=
    mul_nonneg (by positivity) (add_nonneg hint_diff hint_tail)
  linarith

/-- Strict positivity `\Sigma_{1,2} > 0` for `D > 0`, `τ > 0`, `0 < t₁ < t₂`. -/
theorem quenchedCov12_pos {D τ t1 t2 : ℝ} (hD : 0 < D) (hτ : 0 < τ)
    (pe : ℝ) (ht1 : 0 < t1) (ht12 : t1 < t2) :
    0 < quenchedCov12 D τ pe t1 t2 := by
  rw [quenchedCov12_apply]
  have hq := quenchedVar_pos hD hτ pe ht1
  have hexp : Real.exp (-(t2 - t1) / τ) < 1 :=
    Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (neg_lt_zero.mpr (sub_pos.mpr ht12)) hτ)
  have hnonneg : 0 ≤ (driftCoeff D τ pe t1) ^ 2 * (1 - Real.exp (-(t2 - t1) / τ)) :=
    mul_nonneg (sq_nonneg _) (sub_pos.mpr hexp).le
  linarith

/-- Strict Cauchy–Schwarz inequality `\Sigma_{1,2}^2 < \sigma_{t_1}^2 \sigma_{t_2}^2` for
`D > 0`, `τ > 0`, `0 < t₁ < t₂`. -/
theorem quenchedCov12_sq_lt {D τ t1 t2 : ℝ} (hD : 0 < D) (hτ : 0 < τ)
    (pe : ℝ) (ht1 : 0 < t1) (ht12 : t1 < t2) :
    quenchedCov12 D τ pe t1 t2 ^ 2 < quenchedVar D τ pe t1 * quenchedVar D τ pe t2 := by
  have hv1 := quenchedVar_pos hD hτ pe ht1
  have hlb := quenchedVar_quadratic_form_ge hD hτ pe ht1 ht12
    (quenchedCov12 D τ pe t1 t2 / quenchedVar D τ pe t1)
  have h2D : 0 < 2 * D * (t2 - t1) := mul_pos (mul_pos two_pos hD) (sub_pos.mpr ht12)
  have hmul : 2 * D * (t2 - t1) * quenchedVar D τ pe t1 ≤
      (quenchedVar D τ pe t2 - 2 * (quenchedCov12 D τ pe t1 t2 / quenchedVar D τ pe t1) *
        quenchedCov12 D τ pe t1 t2 +
        (quenchedCov12 D τ pe t1 t2 / quenchedVar D τ pe t1) ^ 2 * quenchedVar D τ pe t1) *
        quenchedVar D τ pe t1 :=
    mul_le_mul_of_nonneg_right hlb hv1.le
  have hsimp : (quenchedVar D τ pe t2 - 2 * (quenchedCov12 D τ pe t1 t2 / quenchedVar D τ pe t1) *
      quenchedCov12 D τ pe t1 t2 +
      (quenchedCov12 D τ pe t1 t2 / quenchedVar D τ pe t1) ^ 2 * quenchedVar D τ pe t1) *
      quenchedVar D τ pe t1 =
      quenchedVar D τ pe t1 * quenchedVar D τ pe t2 - quenchedCov12 D τ pe t1 t2 ^ 2 := by
    field_simp [hv1.ne']
    ring
  rw [hsimp] at hmul
  linarith [mul_pos h2D hv1]

/-- Strict positivity `0 < R` of the quenched correlation coefficient for `0 < t₁ < t₂`. -/
theorem quenchedCorrCoeff_pos {D τ t1 t2 : ℝ} (hD : 0 < D) (hτ : 0 < τ)
    (pe : ℝ) (ht1 : 0 < t1) (ht12 : t1 < t2) :
    0 < quenchedCorrCoeff D τ pe t1 t2 := by
  rw [quenchedCorrCoeff_apply]
  exact div_pos (quenchedCov12_pos hD hτ pe ht1 ht12)
    (mul_pos (quenchedStd_pos hD hτ pe ht1) (quenchedStd_pos hD hτ pe (ht1.trans ht12)))

/-- Strict sub-unit correlation bound `|R| < 1` for `D > 0`, `τ > 0`, `0 < t₁ < t₂`. -/
theorem abs_quenchedCorrCoeff_lt_one {D τ t1 t2 : ℝ} (hD : 0 < D) (hτ : 0 < τ)
    (pe : ℝ) (ht1 : 0 < t1) (ht12 : t1 < t2) :
    |quenchedCorrCoeff D τ pe t1 t2| < 1 := by
  have hs1 := quenchedStd_pos hD hτ pe ht1
  have hs2 := quenchedStd_pos hD hτ pe (ht1.trans ht12)
  have hdenom : 0 < quenchedStd D τ pe t1 * quenchedStd D τ pe t2 := mul_pos hs1 hs2
  have hsq : quenchedCov12 D τ pe t1 t2 ^ 2 <
      (quenchedStd D τ pe t1 * quenchedStd D τ pe t2) ^ 2 := by
    rw [mul_pow, quenchedStd_apply, quenchedStd_apply,
      Real.sq_sqrt (quenchedVar_pos hD hτ pe ht1).le,
      Real.sq_sqrt (quenchedVar_pos hD hτ pe (ht1.trans ht12)).le]
    exact quenchedCov12_sq_lt hD hτ pe ht1 ht12
  rw [quenchedCorrCoeff_apply, abs_div, abs_of_pos hdenom, div_lt_one hdenom]
  exact abs_lt.mpr (abs_lt_of_sq_lt_sq' hsq hdenom.le)

/-- Strict positivity `\tilde{\Sigma}_{1,2} > 0` for `D > 0`, `τ > 0`, `0 < t₁ < t₂`. -/
theorem annealedCov12_pos {D τ t1 t2 : ℝ} (hD : 0 < D) (hτ : 0 < τ)
    (pe : ℝ) (ht1 : 0 < t1) (ht12 : t1 < t2) :
    0 < annealedCov12 D τ pe t1 t2 := by
  rw [annealedCov12_eq_quenchedCov12_add hD.le hτ pe t1 t2]
  have hq := quenchedCov12_pos hD hτ pe ht1 ht12
  have hexp1 : Real.exp (-t1 / τ) ≤ 1 :=
    Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht1.le) hτ.le)
  have hexp2 : Real.exp (-t2 / τ) ≤ 1 :=
    Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr (ht1.trans ht12).le) hτ.le)
  have hprod : 0 ≤ driftCoeff D τ pe t1 * driftCoeff D τ pe t2 := by
    simp only [driftCoeff_apply]
    have h1 : pe * √(D * τ) * (1 - Real.exp (-t1 / τ)) *
        (pe * √(D * τ) * (1 - Real.exp (-t2 / τ))) =
        pe ^ 2 * (√(D * τ)) ^ 2 * ((1 - Real.exp (-t1 / τ)) * (1 - Real.exp (-t2 / τ))) := by ring
    rw [h1]
    exact mul_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))
      (mul_nonneg (sub_nonneg.mpr hexp1) (sub_nonneg.mpr hexp2))
  linarith

/-- Strict Cauchy–Schwarz inequality
`\tilde{\Sigma}_{1,2}^2 < \tilde{\sigma}_{t_1}^2 \tilde{\sigma}_{t_2}^2`
for `D > 0`, `τ > 0`, `0 < t₁ < t₂`. -/
theorem annealedCov12_sq_lt {D τ t1 t2 : ℝ} (hD : 0 < D) (hτ : 0 < τ)
    (pe : ℝ) (ht1 : 0 < t1) (ht12 : t1 < t2) :
    annealedCov12 D τ pe t1 t2 ^ 2 < annealedVar D τ pe t1 * annealedVar D τ pe t2 := by
  have hv1 := annealedVar_pos hD hτ pe ht1
  let c := annealedCov12 D τ pe t1 t2 / annealedVar D τ pe t1
  have hq := quenchedVar_quadratic_form_ge hD hτ pe ht1 ht12 c
  have hid : annealedVar D τ pe t2 - 2 * c * annealedCov12 D τ pe t1 t2 +
      c ^ 2 * annealedVar D τ pe t1 =
      (quenchedVar D τ pe t2 - 2 * c * quenchedCov12 D τ pe t1 t2 +
        c ^ 2 * quenchedVar D τ pe t1) +
        (driftCoeff D τ pe t2 - c * driftCoeff D τ pe t1) ^ 2 := by
    rw [annealedCov12_eq_quenchedCov12_add hD.le hτ pe t1 t2,
      show annealedVar D τ pe t1 = quenchedVar D τ pe t1 + driftCoeff D τ pe t1 ^ 2 by
        simp [quenchedVar_apply],
      show annealedVar D τ pe t2 = quenchedVar D τ pe t2 + driftCoeff D τ pe t2 ^ 2 by
        simp [quenchedVar_apply]]
    ring
  have h2D : 0 < 2 * D * (t2 - t1) := mul_pos (mul_pos two_pos hD) (sub_pos.mpr ht12)
  have hlb : 2 * D * (t2 - t1) ≤
      annealedVar D τ pe t2 - 2 * c * annealedCov12 D τ pe t1 t2 +
        c ^ 2 * annealedVar D τ pe t1 := by
    rw [hid]
    linarith [sq_nonneg (driftCoeff D τ pe t2 - c * driftCoeff D τ pe t1)]
  have hmul : 2 * D * (t2 - t1) * annealedVar D τ pe t1 ≤
      (annealedVar D τ pe t2 - 2 * c * annealedCov12 D τ pe t1 t2 +
        c ^ 2 * annealedVar D τ pe t1) * annealedVar D τ pe t1 :=
    mul_le_mul_of_nonneg_right hlb hv1.le
  have hsimp : (annealedVar D τ pe t2 - 2 * c * annealedCov12 D τ pe t1 t2 +
      c ^ 2 * annealedVar D τ pe t1) * annealedVar D τ pe t1 =
      annealedVar D τ pe t1 * annealedVar D τ pe t2 - annealedCov12 D τ pe t1 t2 ^ 2 := by
    dsimp [c]
    field_simp [hv1.ne']
    ring
  rw [hsimp] at hmul
  linarith [mul_pos h2D hv1]

/-- Strict positivity `0 < \tilde{R}` of the annealed correlation coefficient for `0 < t₁ < t₂`. -/
theorem annealedCorrCoeff_pos {D τ t1 t2 : ℝ} (hD : 0 < D) (hτ : 0 < τ)
    (pe : ℝ) (ht1 : 0 < t1) (ht12 : t1 < t2) :
    0 < annealedCorrCoeff D τ pe t1 t2 := by
  rw [annealedCorrCoeff_apply]
  exact div_pos (annealedCov12_pos hD hτ pe ht1 ht12)
    (mul_pos (annealedStd_pos hD hτ pe ht1) (annealedStd_pos hD hτ pe (ht1.trans ht12)))

/-- Strict sub-unit correlation bound `|\tilde{R}| < 1` for `D > 0`, `τ > 0`, `0 < t₁ < t₂`. -/
theorem abs_annealedCorrCoeff_lt_one {D τ t1 t2 : ℝ} (hD : 0 < D) (hτ : 0 < τ)
    (pe : ℝ) (ht1 : 0 < t1) (ht12 : t1 < t2) :
    |annealedCorrCoeff D τ pe t1 t2| < 1 := by
  have hs1 := annealedStd_pos hD hτ pe ht1
  have hs2 := annealedStd_pos hD hτ pe (ht1.trans ht12)
  have hdenom : 0 < annealedStd D τ pe t1 * annealedStd D τ pe t2 := mul_pos hs1 hs2
  have hsq : annealedCov12 D τ pe t1 t2 ^ 2 <
      (annealedStd D τ pe t1 * annealedStd D τ pe t2) ^ 2 := by
    rw [mul_pow, annealedStd_apply, annealedStd_apply,
      Real.sq_sqrt (annealedVar_pos hD hτ pe ht1).le,
      Real.sq_sqrt (annealedVar_pos hD hτ pe (ht1.trans ht12)).le]
    exact annealedCov12_sq_lt hD hτ pe ht1 ht12
  rw [annealedCorrCoeff_apply, abs_div, abs_of_pos hdenom, div_lt_one hdenom]
  exact abs_lt.mpr (abs_lt_of_sq_lt_sq' hsq hdenom.le)

/-- Strict bound `|a_{t_1} a_{t_2} / (\tilde{\sigma}_{t_1} \tilde{\sigma}_{t_2})| < 1` for
`D > 0`, `τ > 0`, `0 < t₁ < t₂`. -/
theorem abs_driftCoeff_mul_div_annealedStd_lt_one {D τ t1 t2 : ℝ} (hD : 0 < D) (hτ : 0 < τ)
    (pe : ℝ) (ht1 : 0 < t1) (ht12 : t1 < t2) :
    |driftCoeff D τ pe t1 * driftCoeff D τ pe t2 /
      (annealedStd D τ pe t1 * annealedStd D τ pe t2)| < 1 := by
  have hs1 := annealedStd_pos hD hτ pe ht1
  have hs2 := annealedStd_pos hD hτ pe (ht1.trans ht12)
  have hdenom : 0 < annealedStd D τ pe t1 * annealedStd D τ pe t2 := mul_pos hs1 hs2
  have h1 : driftCoeff D τ pe t1 ^ 2 < annealedVar D τ pe t1 := by
    have hq := quenchedVar_pos hD hτ pe ht1
    rw [quenchedVar_apply] at hq
    linarith
  have h2 : driftCoeff D τ pe t2 ^ 2 < annealedVar D τ pe t2 := by
    have hq := quenchedVar_pos hD hτ pe (ht1.trans ht12)
    rw [quenchedVar_apply] at hq
    linarith
  have hsq : (driftCoeff D τ pe t1 * driftCoeff D τ pe t2) ^ 2 <
      (annealedStd D τ pe t1 * annealedStd D τ pe t2) ^ 2 := by
    rw [mul_pow, mul_pow, annealedStd_apply, annealedStd_apply,
      Real.sq_sqrt (annealedVar_pos hD hτ pe ht1).le,
      Real.sq_sqrt (annealedVar_pos hD hτ pe (ht1.trans ht12)).le]
    exact mul_lt_mul' h1.le h2 (sq_nonneg _) (annealedVar_pos hD hτ pe ht1)
  rw [abs_div, abs_of_pos hdenom, div_lt_one hdenom]
  exact abs_lt.mpr (abs_lt_of_sq_lt_sq' hsq hdenom.le)

end CovarianceStructure

/-! ### 2. Marginal consistency of two-time factors and CGFs -/

section MarginalConsistency

/-- Setting `λ₂ = 0` in `twoTimeParticleFactor` recovers `singleParticleFactor` at `t₁`. -/
@[simp]
theorem twoTimeParticleFactor_zero_right (D τ pe t1 t2 lam1 y u : ℝ) :
    twoTimeParticleFactor D τ pe t1 t2 lam1 0 y u = singleParticleFactor D τ pe t1 lam1 y u := by
  by_cases hy : y ≤ 0
  · simp [twoTimeParticleFactor_of_nonpos hy, singleParticleFactor_of_nonpos hy]; ring
  · simp [twoTimeParticleFactor_of_pos (not_le.mp hy),
      singleParticleFactor_of_pos (not_le.mp hy)]; ring

/-- Setting `λ₁ = 0` in `twoTimeParticleFactor` recovers `singleParticleFactor` at `t₂`. -/
@[simp]
theorem twoTimeParticleFactor_zero_left (D τ pe t1 t2 lam2 y u : ℝ) :
    twoTimeParticleFactor D τ pe t1 t2 0 lam2 y u = singleParticleFactor D τ pe t2 lam2 y u := by
  by_cases hy : y ≤ 0
  · simp [twoTimeParticleFactor_of_nonpos hy, singleParticleFactor_of_nonpos hy]
  · simp [twoTimeParticleFactor_of_pos (not_le.mp hy),
      singleParticleFactor_of_pos (not_le.mp hy)]

/-- Setting `λ₂ = 0` in `twoTimeAnnealedFactor` recovers `annealedParticleFactor` at `t₁`. -/
@[simp]
theorem twoTimeAnnealedFactor_zero_right (D τ pe t1 t2 lam1 y : ℝ) :
    twoTimeAnnealedFactor D τ pe t1 t2 lam1 0 y = annealedParticleFactor D τ pe t1 lam1 y := by
  by_cases hy : y ≤ 0
  · simp [twoTimeAnnealedFactor_of_nonpos hy, annealedParticleFactor_of_nonpos hy]; ring
  · simp [twoTimeAnnealedFactor_of_pos (not_le.mp hy),
      annealedParticleFactor_of_pos (not_le.mp hy)]; ring

/-- Setting `λ₁ = 0` in `twoTimeAnnealedFactor` recovers `annealedParticleFactor` at `t₂`. -/
@[simp]
theorem twoTimeAnnealedFactor_zero_left (D τ pe t1 t2 lam2 y : ℝ) :
    twoTimeAnnealedFactor D τ pe t1 t2 0 lam2 y = annealedParticleFactor D τ pe t2 lam2 y := by
  by_cases hy : y ≤ 0
  · simp [twoTimeAnnealedFactor_of_nonpos hy, annealedParticleFactor_of_nonpos hy]
  · simp [twoTimeAnnealedFactor_of_pos (not_le.mp hy),
      annealedParticleFactor_of_pos (not_le.mp hy)]

/-- Marginal consistency `μ_{\mathrm{an},\mathrm{an}}(λ₁, 0) = μ_{\mathrm{an},\mathrm{an}}(λ₁)`. -/
theorem twoTimeCgfAnAn_zero_right (D τ pe ρa ρb t1 t2 lam1 : ℝ) :
    twoTimeCgfAnAn D τ pe ρa ρb t1 t2 lam1 0 = cgfAnAn D τ pe ρa ρb t1 lam1 := by
  simp only [twoTimeCgfAnAn_apply, twoTimeAnnealedFactor_zero_right, cgfAnAn_apply]

/-- Marginal consistency `μ_{\mathrm{an},\mathrm{an}}(0, λ₂) = μ_{\mathrm{an},\mathrm{an}}(λ₂)`. -/
theorem twoTimeCgfAnAn_zero_left (D τ pe ρa ρb t1 t2 lam2 : ℝ) :
    twoTimeCgfAnAn D τ pe ρa ρb t1 t2 0 lam2 = cgfAnAn D τ pe ρa ρb t2 lam2 := by
  simp only [twoTimeCgfAnAn_apply, twoTimeAnnealedFactor_zero_left, cgfAnAn_apply]

/-- Marginal consistency `μ_{\mathrm{an},\mathrm{qu}}(λ₁, 0) = μ_{\mathrm{an},\mathrm{qu}}(λ₁)`. -/
theorem twoTimeCgfAnQu_zero_right (D τ pe ρa ρb t1 t2 lam1 : ℝ) :
    twoTimeCgfAnQu D τ pe ρa ρb t1 t2 lam1 0 = cgfAnQu D τ pe ρa ρb t1 lam1 := by
  simp only [twoTimeCgfAnQu_apply, twoTimeParticleFactor_zero_right, cgfAnQu_apply]

/-- Marginal consistency `μ_{\mathrm{an},\mathrm{qu}}(0, λ₂) = μ_{\mathrm{an},\mathrm{qu}}(λ₂)`. -/
theorem twoTimeCgfAnQu_zero_left (D τ pe ρa ρb t1 t2 lam2 : ℝ) :
    twoTimeCgfAnQu D τ pe ρa ρb t1 t2 0 lam2 = cgfAnQu D τ pe ρa ρb t2 lam2 := by
  simp only [twoTimeCgfAnQu_apply, twoTimeParticleFactor_zero_left, cgfAnQu_apply]

/-- Marginal consistency `μ_{\mathrm{qu},\mathrm{an}}(λ₁, 0) = μ_{\mathrm{qu},\mathrm{an}}(λ₁)`. -/
theorem twoTimeCgfQuAn_zero_right (D τ pe ρa ρb t1 t2 lam1 : ℝ) :
    twoTimeCgfQuAn D τ pe ρa ρb t1 t2 lam1 0 = cgfQuAn D τ pe ρa ρb t1 lam1 := by
  simp only [twoTimeCgfQuAn_apply, twoTimeAnnealedFactor_zero_right, cgfQuAn_apply]

/-- Marginal consistency `μ_{\mathrm{qu},\mathrm{an}}(0, λ₂) = μ_{\mathrm{qu},\mathrm{an}}(λ₂)`. -/
theorem twoTimeCgfQuAn_zero_left (D τ pe ρa ρb t1 t2 lam2 : ℝ) :
    twoTimeCgfQuAn D τ pe ρa ρb t1 t2 0 lam2 = cgfQuAn D τ pe ρa ρb t2 lam2 := by
  simp only [twoTimeCgfQuAn_apply, twoTimeAnnealedFactor_zero_left, cgfQuAn_apply]

/-- Marginal consistency `μ_{\mathrm{qu},\mathrm{qu}}(λ₁, 0) = μ_{\mathrm{qu},\mathrm{qu}}(λ₁)`. -/
theorem twoTimeCgfQuQu_zero_right (D τ pe ρa ρb t1 t2 lam1 : ℝ) :
    twoTimeCgfQuQu D τ pe ρa ρb t1 t2 lam1 0 = cgfQuQu D τ pe ρa ρb t1 lam1 := by
  simp only [twoTimeCgfQuQu_apply, twoTimeParticleFactor_zero_right, cgfQuQu_apply]

/-- Marginal consistency `μ_{\mathrm{qu},\mathrm{qu}}(0, λ₂) = μ_{\mathrm{qu},\mathrm{qu}}(λ₂)`. -/
theorem twoTimeCgfQuQu_zero_left (D τ pe ρa ρb t1 t2 lam2 : ℝ) :
    twoTimeCgfQuQu D τ pe ρa ρb t1 t2 0 lam2 = cgfQuQu D τ pe ρa ρb t2 lam2 := by
  simp only [twoTimeCgfQuQu_apply, twoTimeParticleFactor_zero_left, cgfQuQu_apply]

/-- Marginal consistency `μ_{\mathrm{qu},0}(λ₁, 0) = μ_{\mathrm{qu},0}(λ₁)`. -/
theorem twoTimeCgfQuZero_zero_right (D τ pe ρa ρb t1 t2 lam1 : ℝ) :
    twoTimeCgfQuZero D τ pe ρa ρb t1 t2 lam1 0 = cgfQuZero D τ pe ρa ρb t1 lam1 := by
  simp only [twoTimeCgfQuZero_apply, twoTimeParticleFactor_zero_right, cgfQuZero_apply]

/-- Marginal consistency `μ_{\mathrm{qu},0}(0, λ₂) = μ_{\mathrm{qu},0}(λ₂)`. -/
theorem twoTimeCgfQuZero_zero_left (D τ pe ρa ρb t1 t2 lam2 : ℝ) :
    twoTimeCgfQuZero D τ pe ρa ρb t1 t2 0 lam2 = cgfQuZero D τ pe ρa ρb t2 lam2 := by
  simp only [twoTimeCgfQuZero_apply, twoTimeParticleFactor_zero_left, cgfQuZero_apply]

end MarginalConsistency

/-! ### 3. Two-time propagator orthant integrals -/

section PropagatorIntegrals

private lemma integral_Iic_gaussianPDFReal_div {m s : ℝ} (hs : 0 < s) (x : ℝ) :
    ∫ u in Iic x, gaussianPDFReal m (Real.toNNReal (s ^ 2)) u =
      cdf (gaussianReal 0 1) ((x - m) / s) := by
  have hv : Real.toNNReal (s ^ 2) ≠ 0 := by
    rw [ne_eq, Real.toNNReal_eq_zero, not_le]
    exact sq_pos_of_pos hs
  rw [integral_Iic_gaussianPDFReal m hv x, ← cdf_gaussianReal_eq m hv x,
    cdf_gaussianReal_eq_cdf_zero_one m hv x, Real.coe_toNNReal _ (sq_nonneg s),
    Real.sqrt_sq hs.le]

/-- Affine substitution `\int_{-\infty}^{c} s^{-1} g((x - m) / s)\,dx =`
`\int_{-\infty}^{(c-m)/s} g(u)\,du` for `s > 0`. -/
theorem integral_Iic_comp_mul_sub {c s m : ℝ} (hs : 0 < s) (g : ℝ → ℝ) :
    (∫ x in Iic c, s⁻¹ * g ((x - m) / s)) = ∫ u in Iic ((c - m) / s), g u := by
  have hrew : (fun x : ℝ ↦ s⁻¹ * g ((x - m) / s)) =
      fun x : ℝ ↦ s⁻¹ * g (s⁻¹ * x + (-m / s)) := by
    ext x
    congr 2
    ring
  rw [hrew, integral_const_mul]
  let G : ℝ → ℝ := (Iic ((c - m) / s)).indicator g
  have hind : (Iic c).indicator (fun x ↦ g (s⁻¹ * x + (-m / s))) =
      fun x ↦ G (s⁻¹ * x + (-m / s)) := by
    ext x
    by_cases hx : x ≤ c
    · have hx' : s⁻¹ * x + (-m / s) ≤ (c - m) / s := by
        rw [show s⁻¹ * x + (-m / s) = (x - m) / s by ring, div_le_div_iff_of_pos_right hs]
        exact sub_le_sub_right hx m
      simp [G, hx, hx']
    · have hx' : ¬ (s⁻¹ * x + (-m / s) ≤ (c - m) / s) := by
        rw [show s⁻¹ * x + (-m / s) = (x - m) / s by ring, div_le_div_iff_of_pos_right hs]
        linarith
      simp [G, hx, hx']
  rw [← integral_indicator measurableSet_Iic, hind,
    Measure.integral_comp_mul_left (fun y ↦ G (y + (-m / s))) s⁻¹,
    integral_add_right_eq_self (μ := volume) G (-m / s),
    abs_of_pos (inv_pos.mpr (inv_pos.mpr hs)), inv_inv, smul_eq_mul,
    ← mul_assoc, inv_mul_cancel₀ hs.ne', one_mul, integral_indicator measurableSet_Iic]

private lemma integral_Iic_bivariatePDF_scaled {m1 m2 s1 s2 ρ : ℝ}
    (hs1 : 0 < s1) (hs2 : 0 < s2) (hρ : |ρ| < 1) (c1 c2 : ℝ) :
    ∫ x1 in Iic c1, ∫ x2 in Iic c2,
        bivariateStdGaussianPDF ((x1 - m1) / s1) ((x2 - m2) / s2) ρ / (s1 * s2) =
      bivariateStdGaussianCDF ((c1 - m1) / s1) ((c2 - m2) / s2) ρ := by
  have hinner : ∀ x1 : ℝ, ∫ x2 in Iic c2,
      bivariateStdGaussianPDF ((x1 - m1) / s1) ((x2 - m2) / s2) ρ / (s1 * s2) =
      gaussianPDFReal 0 1 ((x1 - m1) / s1) / s1 *
        cdf (gaussianReal 0 1) (((c2 - m2) / s2 - ρ * ((x1 - m1) / s1)) / √(1 - ρ ^ 2)) := by
    intro x1
    have hpdf : ∀ x2 : ℝ,
        bivariateStdGaussianPDF ((x1 - m1) / s1) ((x2 - m2) / s2) ρ / (s1 * s2) =
        (gaussianPDFReal 0 1 ((x1 - m1) / s1) / s1) *
          (gaussianPDFReal 0 1 (((x2 - m2) / s2 - ρ * ((x1 - m1) / s1)) / √(1 - ρ ^ 2)) /
            (s2 * √(1 - ρ ^ 2))) := by
      intro x2
      rw [bivariateStdGaussianPDF_eq_std_conditional_mul ((x1 - m1) / s1) ((x2 - m2) / s2) hρ]
      ring
    simp_rw [hpdf, integral_const_mul]
    congr 1
    have hs2_pos : 0 < 1 - ρ ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg ρ]
    have hsig_pos : 0 < s2 * √(1 - ρ ^ 2) := mul_pos hs2 (Real.sqrt_pos.mpr hs2_pos)
    have hgauss : ∀ x2 : ℝ,
        gaussianPDFReal 0 1 (((x2 - m2) / s2 - ρ * ((x1 - m1) / s1)) / √(1 - ρ ^ 2)) /
          (s2 * √(1 - ρ ^ 2)) =
          gaussianPDFReal (m2 + s2 * ρ * ((x1 - m1) / s1))
            (Real.toNNReal ((s2 * √(1 - ρ ^ 2)) ^ 2)) x2 := by
      intro x2
      rw [gaussianPDFReal_eq_gaussianPDFReal_zero_one (m2 + s2 * ρ * ((x1 - m1) / s1)),
        Real.coe_toNNReal _ (sq_nonneg _), Real.sqrt_sq hsig_pos.le]
      congr 2
      field_simp [hs2.ne', (Real.sqrt_pos.mpr hs2_pos).ne']
      ring
    simp_rw [hgauss]
    rw [integral_Iic_gaussianPDFReal_div hsig_pos c2]
    congr 1
    field_simp [hs2.ne', (Real.sqrt_pos.mpr hs2_pos).ne']
    ring
  simp_rw [hinner]
  let g : ℝ → ℝ := fun u1 ↦ gaussianPDFReal 0 1 u1 *
    cdf (gaussianReal 0 1) (((c2 - m2) / s2 - ρ * u1) / √(1 - ρ ^ 2))
  have hshift : ∫ x1 in Iic c1, gaussianPDFReal 0 1 ((x1 - m1) / s1) / s1 *
      cdf (gaussianReal 0 1) (((c2 - m2) / s2 - ρ * ((x1 - m1) / s1)) / √(1 - ρ ^ 2)) =
      ∫ u1 in Iic ((c1 - m1) / s1), g u1 := by
    have hrew : (fun x1 : ℝ ↦ gaussianPDFReal 0 1 ((x1 - m1) / s1) / s1 *
        cdf (gaussianReal 0 1) (((c2 - m2) / s2 - ρ * ((x1 - m1) / s1)) / √(1 - ρ ^ 2))) =
        fun x1 : ℝ ↦ s1⁻¹ * g ((x1 - m1) / s1) := by
      ext x1
      simp only [g, div_eq_inv_mul]
      ring
    rw [hrew, integral_Iic_comp_mul_sub hs1 g]
  rw [hshift, bivariateStdGaussianCDF_eq_integral_cdf _ _ hρ]

private lemma integral_Ioi_bivariatePDF_scaled {m1 m2 s1 s2 ρ : ℝ}
    (hs1 : 0 < s1) (hs2 : 0 < s2) (hρ : |ρ| < 1) (c1 c2 : ℝ) :
    ∫ x1 in Ioi c1, ∫ x2 in Ioi c2,
        bivariateStdGaussianPDF ((x1 - m1) / s1) ((x2 - m2) / s2) ρ / (s1 * s2) =
      bivariateStdGaussianCDF ((m1 - c1) / s1) ((m2 - c2) / s2) ρ := by
  have h1 : ∀ x1 : ℝ, ∫ x2 in Ioi c2,
      bivariateStdGaussianPDF ((x1 - m1) / s1) ((x2 - m2) / s2) ρ / (s1 * s2) =
      ∫ y2 in Iic (-c2),
        bivariateStdGaussianPDF (((-x1) - (-m1)) / s1) ((y2 - (-m2)) / s2) ρ / (s1 * s2) := by
    intro x1
    have h := integral_comp_neg_Ioi c2
      (fun y2 : ℝ ↦ bivariateStdGaussianPDF (((-x1) - (-m1)) / s1) ((y2 - (-m2)) / s2) ρ /
        (s1 * s2))
    refine Eq.trans ?_ h
    refine setIntegral_congr_fun measurableSet_Ioi fun x2 _ ↦ ?_
    rw [← bivariateStdGaussianPDF_neg_neg]
    congr 2 <;> ring
  simp_rw [h1]
  have h0 := integral_comp_neg_Ioi c1 (fun y1 : ℝ ↦ ∫ y2 in Iic (-c2),
    bivariateStdGaussianPDF ((y1 - (-m1)) / s1) ((y2 - (-m2)) / s2) ρ / (s1 * s2))
  rw [h0]
  have h2 := integral_Iic_bivariatePDF_scaled (m1 := -m1) (m2 := -m2) hs1 hs2 hρ (-c1) (-c2)
  rw [h2]
  congr 1 <;> ring

/-- Exact bivariate orthant integral of `twoTimeAnnealedPropagator` on `(0, ∞) × (0, ∞)`. -/
theorem integral_Ioi_twoTimeAnnealedPropagator {D τ t1 t2 : ℝ} (hD : 0 < D) (hτ : 0 < τ)
    (pe : ℝ) (ht1 : 0 < t1) (ht12 : t1 < t2) (y : ℝ) :
    ∫ x1 in Ioi (0 : ℝ), ∫ x2 in Ioi (0 : ℝ),
        twoTimeAnnealedPropagator D τ pe t1 t2 y x1 x2 =
      bivariateStdGaussianCDF (y / annealedStd D τ pe t1) (y / annealedStd D τ pe t2)
        (annealedCorrCoeff D τ pe t1 t2) := by
  simp_rw [twoTimeAnnealedPropagator_apply]
  simpa using integral_Ioi_bivariatePDF_scaled
    (annealedStd_pos hD hτ pe ht1) (annealedStd_pos hD hτ pe (ht1.trans ht12))
    (abs_annealedCorrCoeff_lt_one hD hτ pe ht1 ht12) 0 0

/-- Exact bivariate orthant integral of `twoTimeAnnealedPropagator` on `(-∞, 0] × (-∞, 0]`. -/
theorem integral_Iic_twoTimeAnnealedPropagator {D τ t1 t2 : ℝ} (hD : 0 < D) (hτ : 0 < τ)
    (pe : ℝ) (ht1 : 0 < t1) (ht12 : t1 < t2) (y : ℝ) :
    ∫ x1 in Iic (0 : ℝ), ∫ x2 in Iic (0 : ℝ),
        twoTimeAnnealedPropagator D τ pe t1 t2 y x1 x2 =
      bivariateStdGaussianCDF (-y / annealedStd D τ pe t1) (-y / annealedStd D τ pe t2)
        (annealedCorrCoeff D τ pe t1 t2) := by
  simp_rw [twoTimeAnnealedPropagator_apply]
  simpa using integral_Iic_bivariatePDF_scaled
    (annealedStd_pos hD hτ pe ht1) (annealedStd_pos hD hτ pe (ht1.trans ht12))
    (abs_annealedCorrCoeff_lt_one hD hτ pe ht1 ht12) 0 0

/-- Exact bivariate orthant integral of `twoTimeQuenchedPropagator` on `(0, ∞) × (0, ∞)`. -/
theorem integral_Ioi_twoTimeQuenchedPropagator {D τ t1 t2 : ℝ} (hD : 0 < D) (hτ : 0 < τ)
    (pe : ℝ) (ht1 : 0 < t1) (ht12 : t1 < t2) (y u : ℝ) :
    ∫ x1 in Ioi (0 : ℝ), ∫ x2 in Ioi (0 : ℝ),
        twoTimeQuenchedPropagator D τ pe t1 t2 y u x1 x2 =
      bivariateStdGaussianCDF (meanPos τ y u t1 / quenchedStd D τ pe t1)
        (meanPos τ y u t2 / quenchedStd D τ pe t2) (quenchedCorrCoeff D τ pe t1 t2) := by
  simp_rw [twoTimeQuenchedPropagator_apply]
  simpa using integral_Ioi_bivariatePDF_scaled
    (quenchedStd_pos hD hτ pe ht1) (quenchedStd_pos hD hτ pe (ht1.trans ht12))
    (abs_quenchedCorrCoeff_lt_one hD hτ pe ht1 ht12) 0 0

/-- Exact bivariate orthant integral of `twoTimeQuenchedPropagator` on `(-∞, 0] × (-∞, 0]`. -/
theorem integral_Iic_twoTimeQuenchedPropagator {D τ t1 t2 : ℝ} (hD : 0 < D) (hτ : 0 < τ)
    (pe : ℝ) (ht1 : 0 < t1) (ht12 : t1 < t2) (y u : ℝ) :
    ∫ x1 in Iic (0 : ℝ), ∫ x2 in Iic (0 : ℝ),
        twoTimeQuenchedPropagator D τ pe t1 t2 y u x1 x2 =
      bivariateStdGaussianCDF (-meanPos τ y u t1 / quenchedStd D τ pe t1)
        (-meanPos τ y u t2 / quenchedStd D τ pe t2) (quenchedCorrCoeff D τ pe t1 t2) := by
  simp_rw [twoTimeQuenchedPropagator_apply]
  have h := integral_Iic_bivariatePDF_scaled (m1 := meanPos τ y u t1) (m2 := meanPos τ y u t2)
    (quenchedStd_pos hD hτ pe ht1) (quenchedStd_pos hD hτ pe (ht1.trans ht12))
    (abs_quenchedCorrCoeff_lt_one hD hτ pe ht1 ht12) 0 0
  simpa only [zero_sub] using h

end PropagatorIntegrals

end Papers.arxiv_2608_25916
