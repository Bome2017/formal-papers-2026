module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hadi Zayyani, Felipe A. P. de Figueiredo,
   "Fluid Antenna Multiple Access for Noise Modulation", arXiv:2608.30104 (v1),
   https://arxiv.org/abs/2608.30104v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Probability.Distributions.Gamma
public import PaperLib.Analysis.SpecialFunctions.UpperIncompleteGamma
public import TauCeti.Analysis.SpecialFunctions.IncompleteGamma.Basic

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Probability.Distributions.Gamma.Cdf

/-!
# Exact Finite-Sample ML Energy Detector and Conditional BEP

This module formalizes Section III of Zayyani and de Figueiredo
(`arXiv:2608.30104v1`): the exact maximum-likelihood (ML) energy detection threshold
$\eta_{\mathrm{ML}}(V_0, V_1)$ for equiprobable two-level NoiseMod under $\mathrm{Gamma}(N_s,
N_s/V_b)$ sample-energy statistics, the exact conditional bit-error probability
$p_e(N_s, V_0, V_1)$ in terms of regularized incomplete Gamma functions, its scale invariance,
and its variance-ratio parameterization $p_e(N_s, \rho)$.

## Main declarations

* `mlEnergyThreshold`: finite-$N_s$ ML threshold $\eta_{\mathrm{ML}}(V_0, V_1) =
  \frac{V_0 V_1}{V_1 - V_0}\ln(V_1/V_0)$, with bounds $V_0 < \eta_{\mathrm{ML}} < V_1$ and
  likelihood-equality characterization `gammaPDFReal_eq_at_mlEnergyThreshold`.
* `exactCondBEP`: exact conditional BEP $p_e(N_s, V_0, V_1) =
  \frac{1}{2}[Q(N_s, N_s\eta_{\mathrm{ML}}/V_0) + P(N_s, N_s\eta_{\mathrm{ML}}/V_1)]$,
  together with `exactCondBEP_scale_inv`, `exactCondBEP_pos`, `exactCondBEP_lt_half`, and
  `exactCondBEP_eq_gammaMeasure_prob`.
* `bepThresholdArgLow`, `bepThresholdArgHigh`, `bepOfRatio`: variance-ratio parameterization
  $a(\rho) = \frac{N_s \ln \rho}{\rho - 1}$, $z(\rho) = \rho a(\rho)$, and $p_e(N_s, \rho)$.

## Source correspondence

* `fama_noisemod_fama_journal.tex`:
  - `\label{eq:eta}`: `mlEnergyThreshold`, `gammaPDFReal_eq_at_mlEnergyThreshold`,
    `V₀_lt_mlEnergyThreshold`, `mlEnergyThreshold_lt_V₁`.
  - `\label{eq:exact_bep}`: `exactCondBEP`, `exactCondBEP_scale_inv`, `exactCondBEP_pos`,
    `exactCondBEP_lt_half`, `exactCondBEP_eq_gammaMeasure_prob`.
  - Section V (`\label{sec:selection}`, eqs. (19)--(20)): `bepThresholdArgLow`,
    `bepThresholdArgHigh`, `bepOfRatio`, `exactCondBEP_eq_bepOfRatio`.

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set

namespace Papers.arxiv_2608_30104

/-! ### Exact finite-sample ML energy threshold -/

/-- Exact finite-sample ML energy detection threshold
`η_ML(V₀, V₁) = (V₀ * V₁ / (V₁ - V₀)) * log (V₁ / V₀)` for `0 < V₀ < V₁`. -/
def mlEnergyThreshold (V₀ V₁ : ℝ) : ℝ :=
  V₀ * V₁ / (V₁ - V₀) * Real.log (V₁ / V₀)

/-- Unfolding lemma for `mlEnergyThreshold`. -/
theorem mlEnergyThreshold_def (V₀ V₁ : ℝ) :
    mlEnergyThreshold V₀ V₁ = V₀ * V₁ / (V₁ - V₀) * Real.log (V₁ / V₀) := by
  rfl

/-- Positivity of `mlEnergyThreshold V₀ V₁` when `0 < V₀ < V₁`. -/
theorem mlEnergyThreshold_pos {V₀ V₁ : ℝ} (h₀ : 0 < V₀) (h₀₁ : V₀ < V₁) :
    0 < mlEnergyThreshold V₀ V₁ := by
  rw [mlEnergyThreshold_def]
  have h1 : 0 < V₁ := h₀.trans h₀₁
  have hlog : 0 < Real.log (V₁ / V₀) := Real.log_pos ((one_lt_div h₀).2 h₀₁)
  exact mul_pos (div_pos (mul_pos h₀ h1) (sub_pos.2 h₀₁)) hlog

/-- Lower bound `V₀ < η_ML(V₀, V₁)` for `0 < V₀ < V₁`. -/
theorem V₀_lt_mlEnergyThreshold {V₀ V₁ : ℝ} (h₀ : 0 < V₀) (h₀₁ : V₀ < V₁) :
    V₀ < mlEnergyThreshold V₀ V₁ := by
  rw [mlEnergyThreshold_def]
  have h1 : 0 < V₁ := h₀.trans h₀₁
  have hρ : 1 < V₁ / V₀ := (one_lt_div h₀).2 h₀₁
  have hρ_pos : 0 < V₁ / V₀ := zero_lt_one.trans hρ
  have hlog_inv : Real.log ((V₁ / V₀)⁻¹) < (V₁ / V₀)⁻¹ - 1 :=
    Real.log_lt_sub_one_of_pos (inv_pos.2 hρ_pos) (inv_ne_one.2 hρ.ne')
  rw [Real.log_inv] at hlog_inv
  have hlog_gt : 1 - (V₁ / V₀)⁻¹ < Real.log (V₁ / V₀) := by linarith
  have hsub : 0 < V₁ - V₀ := sub_pos.2 h₀₁
  have hineq : (V₁ - V₀) / V₁ < Real.log (V₁ / V₀) := by
    have hinv : 1 - (V₁ / V₀)⁻¹ = (V₁ - V₀) / V₁ := by
      field_simp [h₀.ne', h1.ne']
    rwa [← hinv]
  calc
    V₀ = V₀ * V₁ / (V₁ - V₀) * ((V₁ - V₀) / V₁) := by
      field_simp [h₀.ne', h1.ne', hsub.ne']
    _ < V₀ * V₁ / (V₁ - V₀) * Real.log (V₁ / V₀) :=
      mul_lt_mul_of_pos_left hineq (div_pos (mul_pos h₀ h1) hsub)

/-- Upper bound `η_ML(V₀, V₁) < V₁` for `0 < V₀ < V₁`. -/
theorem mlEnergyThreshold_lt_V₁ {V₀ V₁ : ℝ} (h₀ : 0 < V₀) (h₀₁ : V₀ < V₁) :
    mlEnergyThreshold V₀ V₁ < V₁ := by
  rw [mlEnergyThreshold_def]
  have h1 : 0 < V₁ := h₀.trans h₀₁
  have hρ : 1 < V₁ / V₀ := (one_lt_div h₀).2 h₀₁
  have hlog_lt : Real.log (V₁ / V₀) < V₁ / V₀ - 1 :=
    Real.log_lt_sub_one_of_pos (zero_lt_one.trans hρ) (ne_of_gt hρ)
  have hsub : 0 < V₁ - V₀ := sub_pos.2 h₀₁
  have hineq : Real.log (V₁ / V₀) < (V₁ - V₀) / V₀ := by
    have hdiv : V₁ / V₀ - 1 = (V₁ - V₀) / V₀ := by
      field_simp [h₀.ne']
    rwa [← hdiv]
  calc
    V₀ * V₁ / (V₁ - V₀) * Real.log (V₁ / V₀)
        < V₀ * V₁ / (V₁ - V₀) * ((V₁ - V₀) / V₀) :=
      mul_lt_mul_of_pos_left hineq (div_pos (mul_pos h₀ h1) hsub)
    _ = V₁ := by
      field_simp [h₀.ne', h1.ne', hsub.ne']

/-- Linear homogeneity `η_ML(c * V₀, c * V₁) = c * η_ML(V₀, V₁)` for `c > 0`. -/
theorem mlEnergyThreshold_scale_inv {c V₀ V₁ : ℝ} (hc : 0 < c) :
    mlEnergyThreshold (c * V₀) (c * V₁) = c * mlEnergyThreshold V₀ V₁ := by
  rw [mlEnergyThreshold_def, mlEnergyThreshold_def, mul_div_mul_left V₁ V₀ hc.ne']
  have hfactor : (c * V₀) * (c * V₁) / (c * V₁ - c * V₀) = c * (V₀ * V₁ / (V₁ - V₀)) := by
    have hsub : c * V₁ - c * V₀ = c * (V₁ - V₀) := by ring
    rw [hsub]
    field_simp [hc.ne']
  rw [hfactor, mul_assoc]

/-- The two `Gamma(Ns, Ns / V_b)` PDFs intersect at `x = η_ML(V₀, V₁)`. -/
theorem gammaPDFReal_eq_at_mlEnergyThreshold {Ns : ℕ} (hNs : 1 ≤ Ns)
    {V₀ V₁ : ℝ} (h₀ : 0 < V₀) (h₀₁ : V₀ < V₁) :
    ProbabilityTheory.gammaPDFReal (Ns : ℝ) ((Ns : ℝ) / V₀) (mlEnergyThreshold V₀ V₁) =
      ProbabilityTheory.gammaPDFReal (Ns : ℝ) ((Ns : ℝ) / V₁) (mlEnergyThreshold V₀ V₁) := by
  have h1 : 0 < V₁ := h₀.trans h₀₁
  have hNs_pos : (0 : ℝ) < (Ns : ℝ) := Nat.cast_pos.2 hNs
  have hη : 0 < mlEnergyThreshold V₀ V₁ := mlEnergyThreshold_pos h₀ h₀₁
  have hsub : 0 < V₁ - V₀ := sub_pos.2 h₀₁
  rw [TauCeti.Probability.gammaPDFReal_of_nonneg hη.le,
    TauCeti.Probability.gammaPDFReal_of_nonneg hη.le]
  have hexp_arg :
      -((Ns : ℝ) / V₀ * mlEnergyThreshold V₀ V₁) =
        -((Ns : ℝ) * Real.log (V₁ / V₀)) + -((Ns : ℝ) / V₁ * mlEnergyThreshold V₀ V₁) := by
    rw [mlEnergyThreshold_def]
    field_simp [h₀.ne', h1.ne', hsub.ne']
    ring
  have hexp_ratio :
      Real.exp (-((Ns : ℝ) / V₀ * mlEnergyThreshold V₀ V₁)) =
        Real.exp (-((Ns : ℝ) * Real.log (V₁ / V₀))) *
          Real.exp (-((Ns : ℝ) / V₁ * mlEnergyThreshold V₀ V₁)) := by
    rw [hexp_arg, Real.exp_add]
  have hpow_ratio :
      ((Ns : ℝ) / V₀) ^ (Ns : ℝ) * Real.exp (-((Ns : ℝ) * Real.log (V₁ / V₀))) =
        ((Ns : ℝ) / V₁) ^ (Ns : ℝ) := by
    rw [Real.exp_neg, Real.exp_nat_mul, Real.exp_log (div_pos h1 h₀),
      Real.rpow_natCast, Real.rpow_natCast, div_pow, div_pow, div_pow]
    have hV₀_pow : V₀ ^ Ns ≠ 0 := pow_ne_zero Ns h₀.ne'
    have hV₁_pow : V₁ ^ Ns ≠ 0 := pow_ne_zero Ns h1.ne'
    field_simp [hV₀_pow, hV₁_pow]
  calc
    ((Ns : ℝ) / V₀) ^ (Ns : ℝ) / Real.Gamma (Ns : ℝ) *
        mlEnergyThreshold V₀ V₁ ^ ((Ns : ℝ) - 1) *
        Real.exp (-((Ns : ℝ) / V₀ * mlEnergyThreshold V₀ V₁))
      = (((Ns : ℝ) / V₀) ^ (Ns : ℝ) * Real.exp (-((Ns : ℝ) * Real.log (V₁ / V₀)))) /
          Real.Gamma (Ns : ℝ) * mlEnergyThreshold V₀ V₁ ^ ((Ns : ℝ) - 1) *
          Real.exp (-((Ns : ℝ) / V₁ * mlEnergyThreshold V₀ V₁)) := by
        rw [hexp_ratio]
        ring
    _ = ((Ns : ℝ) / V₁) ^ (Ns : ℝ) / Real.Gamma (Ns : ℝ) *
          mlEnergyThreshold V₀ V₁ ^ ((Ns : ℝ) - 1) *
          Real.exp (-((Ns : ℝ) / V₁ * mlEnergyThreshold V₀ V₁)) := by
        rw [hpow_ratio]

/-! ### Exact conditional BEP and scale invariance -/

/-- Exact finite-sample conditional bit-error probability
`p_e(N_s, V₀, V₁) = (1/2) * [Q(N_s, N_s * η_ML / V₀) + P(N_s, N_s * η_ML / V₁)]`. -/
def exactCondBEP (Ns : ℕ) (V₀ V₁ : ℝ) : ℝ :=
  (1 / 2) *
    (Real.regularizedUpperGamma (Ns : ℝ) ((Ns : ℝ) * mlEnergyThreshold V₀ V₁ / V₀) +
      TauCeti.regularizedGamma (Ns : ℝ) ((Ns : ℝ) * mlEnergyThreshold V₀ V₁ / V₁))

/-- Unfolding lemma for `exactCondBEP`. -/
theorem exactCondBEP_def (Ns : ℕ) (V₀ V₁ : ℝ) :
    exactCondBEP Ns V₀ V₁ =
      (1 / 2) *
        (Real.regularizedUpperGamma (Ns : ℝ) ((Ns : ℝ) * mlEnergyThreshold V₀ V₁ / V₀) +
          TauCeti.regularizedGamma (Ns : ℝ) ((Ns : ℝ) * mlEnergyThreshold V₀ V₁ / V₁)) := by
  rfl

/-- Scale invariance `p_e(N_s, c * V₀, c * V₁) = p_e(N_s, V₀, V₁)` for all `c > 0`. -/
theorem exactCondBEP_scale_inv (Ns : ℕ) {c V₀ V₁ : ℝ} (hc : 0 < c) :
    exactCondBEP Ns (c * V₀) (c * V₁) = exactCondBEP Ns V₀ V₁ := by
  rw [exactCondBEP_def, exactCondBEP_def, mlEnergyThreshold_scale_inv hc]
  have harg0 : (Ns : ℝ) * (c * mlEnergyThreshold V₀ V₁) / (c * V₀) =
      (Ns : ℝ) * mlEnergyThreshold V₀ V₁ / V₀ := by
    have hnum : (Ns : ℝ) * (c * mlEnergyThreshold V₀ V₁) =
        c * ((Ns : ℝ) * mlEnergyThreshold V₀ V₁) := by ring
    rw [hnum, mul_div_mul_left _ V₀ hc.ne']
  have harg1 : (Ns : ℝ) * (c * mlEnergyThreshold V₀ V₁) / (c * V₁) =
      (Ns : ℝ) * mlEnergyThreshold V₀ V₁ / V₁ := by
    have hnum : (Ns : ℝ) * (c * mlEnergyThreshold V₀ V₁) =
        c * ((Ns : ℝ) * mlEnergyThreshold V₀ V₁) := by ring
    rw [hnum, mul_div_mul_left _ V₁ hc.ne']
  rw [harg0, harg1]

/-- Strict positivity `0 < p_e(N_s, V₀, V₁)` for any finite sample count `N_s ≥ 1` and
`0 < V₀ < V₁`. -/
theorem exactCondBEP_pos {Ns : ℕ} (hNs : 1 ≤ Ns) {V₀ V₁ : ℝ} (h₀ : 0 < V₀) (h₀₁ : V₀ < V₁) :
    0 < exactCondBEP Ns V₀ V₁ := by
  rw [exactCondBEP_def]
  have h1 : 0 < V₁ := h₀.trans h₀₁
  have hNs_pos : (0 : ℝ) < (Ns : ℝ) := Nat.cast_pos.2 hNs
  have hη : 0 < mlEnergyThreshold V₀ V₁ := mlEnergyThreshold_pos h₀ h₀₁
  have hQ : 0 < Real.regularizedUpperGamma (Ns : ℝ) ((Ns : ℝ) * mlEnergyThreshold V₀ V₁ / V₀) :=
    Real.regularizedUpperGamma_pos hNs_pos _
  have hP : 0 < TauCeti.regularizedGamma (Ns : ℝ) ((Ns : ℝ) * mlEnergyThreshold V₀ V₁ / V₁) :=
    TauCeti.regularizedGamma_pos hNs_pos (div_pos (mul_pos hNs_pos hη) h1)
  linarith

/-- Strict upper bound `p_e(N_s, V₀, V₁) < 1 / 2` for `N_s ≥ 1` and `0 < V₀ < V₁`. -/
theorem exactCondBEP_lt_half {Ns : ℕ} (hNs : 1 ≤ Ns) {V₀ V₁ : ℝ} (h₀ : 0 < V₀) (h₀₁ : V₀ < V₁) :
    exactCondBEP Ns V₀ V₁ < 1 / 2 := by
  rw [exactCondBEP_def]
  have h1 : 0 < V₁ := h₀.trans h₀₁
  have hNs_pos : (0 : ℝ) < (Ns : ℝ) := Nat.cast_pos.2 hNs
  have hη : 0 < mlEnergyThreshold V₀ V₁ := mlEnergyThreshold_pos h₀ h₀₁
  have harg_lt : (Ns : ℝ) * mlEnergyThreshold V₀ V₁ / V₁ <
      (Ns : ℝ) * mlEnergyThreshold V₀ V₁ / V₀ :=
    div_lt_div_of_pos_left (mul_pos hNs_pos hη) h₀ h₀₁
  have hQ_lt : Real.regularizedUpperGamma (Ns : ℝ) ((Ns : ℝ) * mlEnergyThreshold V₀ V₁ / V₀) <
      Real.regularizedUpperGamma (Ns : ℝ) ((Ns : ℝ) * mlEnergyThreshold V₀ V₁ / V₁) :=
    Real.strictAntiOn_regularizedUpperGamma hNs_pos
      (div_nonneg (mul_nonneg hNs_pos.le hη.le) h1.le)
      (div_nonneg (mul_nonneg hNs_pos.le hη.le) h₀.le)
      harg_lt
  have hcomp := Real.regularizedGamma_add_regularizedUpperGamma hNs_pos
    ((Ns : ℝ) * mlEnergyThreshold V₀ V₁ / V₁)
  linarith

/-- Identification of `exactCondBEP` with the average of false-alarm (`Gamma(Ns, 1)` upper tail)
and missed-detection (`Gamma(Ns, 1)` lower tail) probabilities. -/
theorem exactCondBEP_eq_gammaMeasure_prob {Ns : ℕ} (hNs : 1 ≤ Ns) (V₀ V₁ : ℝ) :
    exactCondBEP Ns V₀ V₁ =
      (1 / 2) *
        ((ProbabilityTheory.gammaMeasure (Ns : ℝ) 1
            (Set.Ioi ((Ns : ℝ) * mlEnergyThreshold V₀ V₁ / V₀))).toReal +
          (ProbabilityTheory.gammaMeasure (Ns : ℝ) 1
            (Set.Iic ((Ns : ℝ) * mlEnergyThreshold V₀ V₁ / V₁))).toReal) := by
  have hNs_pos : (0 : ℝ) < (Ns : ℝ) := Nat.cast_pos.2 hNs
  have hcdf0 : ProbabilityTheory.cdf (ProbabilityTheory.gammaMeasure (Ns : ℝ) 1)
      ((Ns : ℝ) * mlEnergyThreshold V₀ V₁ / V₀) =
      TauCeti.regularizedGamma (Ns : ℝ) ((Ns : ℝ) * mlEnergyThreshold V₀ V₁ / V₀) := by
    rw [TauCeti.Probability.cdf_gammaMeasure_eq hNs_pos zero_lt_one, one_mul]
  have hcdf1 : ProbabilityTheory.cdf (ProbabilityTheory.gammaMeasure (Ns : ℝ) 1)
      ((Ns : ℝ) * mlEnergyThreshold V₀ V₁ / V₁) =
      TauCeti.regularizedGamma (Ns : ℝ) ((Ns : ℝ) * mlEnergyThreshold V₀ V₁ / V₁) := by
    rw [TauCeti.Probability.cdf_gammaMeasure_eq hNs_pos zero_lt_one, one_mul]
  have hprob_inst : IsProbabilityMeasure (ProbabilityTheory.gammaMeasure (Ns : ℝ) 1) :=
    ProbabilityTheory.isProbabilityMeasure_gammaMeasure hNs_pos zero_lt_one
  have hIic0 :
      (ProbabilityTheory.gammaMeasure (Ns : ℝ) 1
        (Set.Iic ((Ns : ℝ) * mlEnergyThreshold V₀ V₁ / V₀))).toReal =
      TauCeti.regularizedGamma (Ns : ℝ) ((Ns : ℝ) * mlEnergyThreshold V₀ V₁ / V₀) := by
    rw [← Measure.real_def, ← ProbabilityTheory.cdf_eq_real]
    exact hcdf0
  have hIic1 :
      (ProbabilityTheory.gammaMeasure (Ns : ℝ) 1
        (Set.Iic ((Ns : ℝ) * mlEnergyThreshold V₀ V₁ / V₁))).toReal =
      TauCeti.regularizedGamma (Ns : ℝ) ((Ns : ℝ) * mlEnergyThreshold V₀ V₁ / V₁) := by
    rw [← Measure.real_def, ← ProbabilityTheory.cdf_eq_real]
    exact hcdf1
  have hIoi0 :
      (ProbabilityTheory.gammaMeasure (Ns : ℝ) 1
        (Set.Ioi ((Ns : ℝ) * mlEnergyThreshold V₀ V₁ / V₀))).toReal =
      Real.regularizedUpperGamma (Ns : ℝ) ((Ns : ℝ) * mlEnergyThreshold V₀ V₁ / V₀) := by
    have hcomp : ProbabilityTheory.gammaMeasure (Ns : ℝ) 1
        (Set.Ioi ((Ns : ℝ) * mlEnergyThreshold V₀ V₁ / V₀)) =
        1 - ProbabilityTheory.gammaMeasure (Ns : ℝ) 1
          (Set.Iic ((Ns : ℝ) * mlEnergyThreshold V₀ V₁ / V₀)) := by
      rw [← compl_Iic, prob_compl_eq_one_sub measurableSet_Iic]
    rw [hcomp, ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top,
      ENNReal.toReal_one, hIic0, Real.regularizedUpperGamma_eq_one_sub hNs_pos]
  rw [exactCondBEP_def, hIoi0, hIic1]

/-! ### Variance-ratio parameterization `p_e(N_s, ρ)` -/

/-- Lower-tail normalized threshold argument `a(ρ) = N_s * log ρ / (ρ - 1)` for `ρ > 1`. -/
def bepThresholdArgLow (Ns : ℕ) (ρ : ℝ) : ℝ :=
  (Ns : ℝ) * Real.log ρ / (ρ - 1)

/-- Unfolding lemma for `bepThresholdArgLow`. -/
theorem bepThresholdArgLow_def (Ns : ℕ) (ρ : ℝ) :
    bepThresholdArgLow Ns ρ = (Ns : ℝ) * Real.log ρ / (ρ - 1) := by
  rfl

/-- Upper-tail normalized threshold argument `z(ρ) = ρ * a(ρ)` for `ρ > 1`. -/
def bepThresholdArgHigh (Ns : ℕ) (ρ : ℝ) : ℝ :=
  ρ * bepThresholdArgLow Ns ρ

/-- Unfolding lemma for `bepThresholdArgHigh`. -/
theorem bepThresholdArgHigh_def (Ns : ℕ) (ρ : ℝ) :
    bepThresholdArgHigh Ns ρ = ρ * bepThresholdArgLow Ns ρ := by
  rfl

/-- Exact conditional BEP parameterized by variance ratio `ρ = V₁ / V₀ > 1`. -/
def bepOfRatio (Ns : ℕ) (ρ : ℝ) : ℝ :=
  (1 / 2) *
    (Real.regularizedUpperGamma (Ns : ℝ) (bepThresholdArgHigh Ns ρ) +
      TauCeti.regularizedGamma (Ns : ℝ) (bepThresholdArgLow Ns ρ))

/-- Unfolding lemma for `bepOfRatio`. -/
theorem bepOfRatio_def (Ns : ℕ) (ρ : ℝ) :
    bepOfRatio Ns ρ =
      (1 / 2) *
        (Real.regularizedUpperGamma (Ns : ℝ) (bepThresholdArgHigh Ns ρ) +
          TauCeti.regularizedGamma (Ns : ℝ) (bepThresholdArgLow Ns ρ)) := by
  rfl

/-- Equivalence `exactCondBEP Ns V₀ V₁ = bepOfRatio Ns (V₁ / V₀)` for `0 < V₀ < V₁`. -/
theorem exactCondBEP_eq_bepOfRatio (Ns : ℕ) {V₀ V₁ : ℝ} (h₀ : 0 < V₀) (h₀₁ : V₀ < V₁) :
    exactCondBEP Ns V₀ V₁ = bepOfRatio Ns (V₁ / V₀) := by
  have h1 : 0 < V₁ := h₀.trans h₀₁
  have hsub : V₁ - V₀ ≠ 0 := (sub_pos.2 h₀₁).ne'
  rw [exactCondBEP_def, bepOfRatio_def, bepThresholdArgHigh_def, bepThresholdArgLow_def,
    mlEnergyThreshold_def]
  have harg1 : (Ns : ℝ) * (V₀ * V₁ / (V₁ - V₀) * Real.log (V₁ / V₀)) / V₁ =
      (Ns : ℝ) * Real.log (V₁ / V₀) / (V₁ / V₀ - 1) := by
    have : V₁ / V₀ - 1 = (V₁ - V₀) / V₀ := by field_simp [h₀.ne']
    rw [this]
    field_simp [h₀.ne', h1.ne', hsub]
  have harg0 : (Ns : ℝ) * (V₀ * V₁ / (V₁ - V₀) * Real.log (V₁ / V₀)) / V₀ =
      (V₁ / V₀) * ((Ns : ℝ) * Real.log (V₁ / V₀) / (V₁ / V₀ - 1)) := by
    rw [← harg1]
    field_simp [h₀.ne', h1.ne', hsub]
  rw [harg0, harg1]

end Papers.arxiv_2608_30104

end
