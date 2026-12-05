module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anay Aggarwal, "Resolution of a Conjecture
   on Shifted R'enyi Divergence", arXiv:2608.07842, https://arxiv.org/abs/2608.07842v1. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Anay Aggarwal,
"Resolution of a Conjecture on Shifted Rényi Divergence", arXiv:2608.07842 (v1),
https://arxiv.org/abs/2608.07842v1. Original paper copyright (c) 2026 the author(s),
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See Papers/arxiv_2608_07842/README.md.
-/

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Probability.Distributions.Gaussian.ChiSquared

/-!
# Gaussian Sub-Gaussian Shift Budget and Perturbed Rényi Objective

This module formalizes the scalar Gaussian exponential-moment calculation and the one-parameter
perturbation calculus used to refute the shifted Rényi divergence conjecture for $q > 1$.

Specifically, we compute the exponential quadratic moment $\mathbb{E}[\exp(D^2 / w^2)]$ of a
scalar normal law $\mathcal{N}(a, \tau^2)$ under $2\tau^2 < w^2$ and characterize the unit
$\psi_2$-Orlicz budget condition $\mathbb{E}[\exp(D^2 / w^2)] = 2$ in terms of $a^2$. Specializing
to $\tau = \beta \sigma$ defines the feasible displacement mean $\mu_D(\beta)$, which we prove is
even and real-analytic at $\beta = 0$ with $\mu_D(0) = w\sqrt{\log 2}$, $\mu_D'(0) = 0$, and
$w\sqrt{\log 2} - \mu_D(\beta) = O(\beta^2)$. Finally, we analyze the resulting scalar Gaussian
Rényi divergence objective $J(\beta)$, proving $J(0) = q(m - w\sqrt{\log 2})^2 / (2\sigma^2)$ and
$J'(0) = -q(q - 1)(m - w\sqrt{\log 2})^2 / \sigma^2 < 0$ whenever $q > 1$ and
$w\sqrt{\log 2} < m$, so $J(\beta) < J(0)$ for all sufficiently small $\beta > 0$.

## Main declarations

* `ProbabilityTheory.integrable_exp_sq_div_gaussianReal`,
  `ProbabilityTheory.integral_exp_sq_div_gaussianReal`,
  `ProbabilityTheory.integral_exp_sq_div_gaussianReal_eq_two_iff`: integrability, closed form, and
  unit $\psi_2$-budget characterization for $\int \exp(d^2 / w^2)\,d\mathcal{N}(a, \tau^2)$.
* `ProbabilityTheory.HasLaw.integrable_exp_sq_div`,
  `ProbabilityTheory.HasLaw.integral_exp_sq_div`,
  `ProbabilityTheory.HasLaw.integral_exp_sq_div_eq_two_iff`: random-variable counterparts for
  $D \sim \mathcal{N}(a, \tau^2)$.
* `InformationTheory.displacementMeanSq`, `InformationTheory.displacementMean`,
  `InformationTheory.displacementAlpha`: squared displacement mean $\mu_D(\beta)^2$, nonnegative
  displacement mean $\mu_D(\beta)$, and affine intercept $\alpha(\beta) = \mu_D(\beta) - \beta m$.
* `InformationTheory.even_displacementMeanSq`, `InformationTheory.analyticAt_displacementMeanSq`,
  `InformationTheory.even_displacementMean`, `InformationTheory.analyticAt_displacementMean`,
  `InformationTheory.hasDerivAt_displacementMean_zero`,
  `InformationTheory.deriv_displacementMean_zero`,
  `InformationTheory.displacementMean_le_zero_val`,
  `InformationTheory.isBigO_sub_displacementMean`: evenness, real analyticity, vanishing first
  derivative at $0$, global upper bound, and quadratic remainder of $\mu_D(\beta)$.
* `InformationTheory.perturbedSigmaSq`, `InformationTheory.perturbedRenyiObjective`,
  `InformationTheory.perturbedRenyiObjective_zero`,
  `InformationTheory.hasDerivAt_perturbedRenyiObjective_zero`,
  `InformationTheory.deriv_perturbedRenyiObjective_zero_lt_zero`,
  `InformationTheory.eventually_perturbedRenyiObjective_lt`: effective variance $\sigma_q^2(\beta)$,
  perturbed Rényi objective $J(\beta)$, evaluation at $\beta = 0$, negative derivative $J'(0) < 0$,
  and strict local decrease for $\beta > 0$.

## Source correspondence

* Lemma `\label{lem:budget}` and `\label{eq:muD}`:
  `ProbabilityTheory.integrable_exp_sq_div_gaussianReal`,
  `ProbabilityTheory.integral_exp_sq_div_gaussianReal`,
  `ProbabilityTheory.integral_exp_sq_div_gaussianReal_eq_two_iff`,
  `ProbabilityTheory.HasLaw.integrable_exp_sq_div`,
  `ProbabilityTheory.HasLaw.integral_exp_sq_div`,
  `ProbabilityTheory.HasLaw.integral_exp_sq_div_eq_two_iff`.
* Equation `\label{eq:muDbeta}` and Corollary `\label{cor:even}`:
  `InformationTheory.displacementMeanSq`, `InformationTheory.displacementMean`,
  `InformationTheory.displacementAlpha`, `InformationTheory.even_displacementMeanSq`,
  `InformationTheory.analyticAt_displacementMeanSq`, `InformationTheory.even_displacementMean`,
  `InformationTheory.analyticAt_displacementMean`,
  `InformationTheory.hasDerivAt_displacementMean_zero`,
  `InformationTheory.deriv_displacementMean_zero`,
  `InformationTheory.displacementMean_le_zero_val`,
  `InformationTheory.isBigO_sub_displacementMean`.
* Equations `\label{eq:J}` and `\label{eq:J0}`, and the derivative computation in the proof of
  Theorem `\label{thm:qbig}`:
  `InformationTheory.perturbedSigmaSq`, `InformationTheory.perturbedRenyiObjective`,
  `InformationTheory.perturbedRenyiObjective_zero`,
  `InformationTheory.hasDerivAt_perturbedRenyiObjective_zero`,
  `InformationTheory.deriv_perturbedRenyiObjective_zero_lt_zero`,
  `InformationTheory.eventually_perturbedRenyiObjective_lt`.

## Formalization Notes

None.
-/

public section

open MeasureTheory (Integrable Measure ae_of_all integrable_dirac integrable_map_measure
  integral_map)
open Filter
open scoped Topology NNReal

namespace ProbabilityTheory

private lemma gaussianReal_toNNReal_sq_eq_map (a : ℝ) {τ : ℝ} (hτ : τ ≠ 0) :
    gaussianReal a (Real.toNNReal (τ ^ 2)) = (gaussianReal (a / τ) 1).map (τ * ·) := by
  rw [gaussianReal_map_const_mul, mul_div_cancel₀ _ hτ, mul_one]
  congr 1
  ext
  simp [Real.coe_toNNReal _ (sq_nonneg τ)]

private lemma integrable_exp_mul_sq_gaussianReal_one (m : ℝ) {t : ℝ} (ht : t < 2⁻¹) :
    Integrable (fun z : ℝ ↦ Real.exp (t * z ^ 2)) (gaussianReal m 1) := by
  have hb : 0 < (1 - 2 * t) / 2 := by linarith
  rw [TauCeti.Probability.integrable_gaussianReal_iff_integrable_gaussianPDFReal_smul one_ne_zero]
  have hcomplete (z : ℝ) :
      gaussianPDFReal m 1 z • Real.exp (t * z ^ 2) =
        ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (m ^ 2 * t / (1 - 2 * t))) *
          Real.exp (-((1 - 2 * t) / 2) * (z - m / (1 - 2 * t)) ^ 2) := by
    simp only [gaussianPDFReal, NNReal.coe_one, mul_one, smul_eq_mul]
    rw [mul_assoc, ← Real.exp_add]
    have hexp :
        -(z - m) ^ 2 / 2 + t * z ^ 2 =
          m ^ 2 * t / (1 - 2 * t) + -((1 - 2 * t) / 2) * (z - m / (1 - 2 * t)) ^ 2 := by
      field_simp [show 1 - 2 * t ≠ 0 by linarith]
      ring
    rw [hexp, Real.exp_add, ← mul_assoc]
  simp_rw [hcomplete]
  exact ((integrable_exp_neg_mul_sq hb).comp_sub_right (m / (1 - 2 * t))).const_mul _

/-- For any real mean $a$ and parameters $\tau, w \in \mathbb{R}$ with $2\tau^2 < w^2$, the
function $d \mapsto \exp(d^2 / w^2)$ is integrable under $\mathcal{N}(a, \tau^2)$. -/
theorem integrable_exp_sq_div_gaussianReal (a : ℝ) {τ w : ℝ} (hτw : 2 * τ ^ 2 < w ^ 2) :
    Integrable (fun d : ℝ ↦ Real.exp (d ^ 2 / w ^ 2))
      (gaussianReal a (Real.toNNReal (τ ^ 2))) := by
  have hw2 : 0 < w ^ 2 := by nlinarith [sq_nonneg τ]
  rcases eq_or_ne τ 0 with rfl | hτ
  · simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Real.toNNReal_zero,
      gaussianReal_zero_var]
    exact integrable_dirac (by simp)
  · rw [gaussianReal_toNNReal_sq_eq_map a hτ, integrable_map_measure (by fun_prop) (by fun_prop)]
    have ht : τ ^ 2 / w ^ 2 < 2⁻¹ := by
      rw [div_lt_iff₀ hw2]
      linarith
    refine (integrable_exp_mul_sq_gaussianReal_one (a / τ) ht).congr (ae_of_all _ fun z ↦ ?_)
    simp only [Function.comp_apply]
    congr 1
    ring

/-- Under $\mathcal{N}(a, \tau^2)$ with $2\tau^2 < w^2$, the exponential quadratic moment
$\int \exp(d^2 / w^2)\,d\mathcal{N}(a, \tau^2)$ equals
$(1 - 2\tau^2 / w^2)^{-1/2} \exp(a^2 / (w^2 - 2\tau^2))$. -/
theorem integral_exp_sq_div_gaussianReal (a : ℝ) {τ w : ℝ} (hτw : 2 * τ ^ 2 < w ^ 2) :
    ∫ d : ℝ, Real.exp (d ^ 2 / w ^ 2) ∂gaussianReal a (Real.toNNReal (τ ^ 2)) =
      (1 - 2 * τ ^ 2 / w ^ 2) ^ (-(1 / 2 : ℝ)) * Real.exp (a ^ 2 / (w ^ 2 - 2 * τ ^ 2)) := by
  have hw2 : 0 < w ^ 2 := by nlinarith [sq_nonneg τ]
  rcases eq_or_ne τ 0 with rfl | hτ
  · simp
  · rw [gaussianReal_toNNReal_sq_eq_map a hτ, integral_map (by fun_prop) (by fun_prop)]
    have ht : τ ^ 2 / w ^ 2 < 2⁻¹ := by
      rw [div_lt_iff₀ hw2]
      linarith
    have hmgf := TauCeti.Probability.mgf_sq_gaussianReal_one (a / τ) ht
    have hint :
        (∫ z : ℝ, Real.exp ((τ * z) ^ 2 / w ^ 2) ∂gaussianReal (a / τ) 1) =
          mgf (fun z : ℝ ↦ z ^ 2) (gaussianReal (a / τ) 1) (τ ^ 2 / w ^ 2) := by
      rw [mgf]
      congr with z
      ring_nf
    rw [hint, hmgf]
    have hw2_ne : w ^ 2 ≠ 0 := hw2.ne'
    have h1 : 1 - 2 * (τ ^ 2 / w ^ 2) = 1 - 2 * τ ^ 2 / w ^ 2 := by ring
    have h2 : (-1 / 2 : ℝ) = -(1 / 2 : ℝ) := by norm_num
    have hmul_sub : 1 - 2 * τ ^ 2 / w ^ 2 = (w ^ 2 - 2 * τ ^ 2) / w ^ 2 := by
      rw [sub_div, div_self hw2_ne]
    have hτ2_ne : τ ^ 2 ≠ 0 := pow_ne_zero 2 hτ
    have hnum : (a / τ) ^ 2 * (τ ^ 2 / w ^ 2) = a ^ 2 / w ^ 2 := by
      rw [div_pow, div_mul_div_comm, mul_comm (a ^ 2), mul_div_mul_left _ _ hτ2_ne]
    have h3 : (a / τ) ^ 2 * (τ ^ 2 / w ^ 2) / (1 - 2 * τ ^ 2 / w ^ 2) =
        a ^ 2 / (w ^ 2 - 2 * τ ^ 2) := by
      rw [hnum, hmul_sub, div_div_div_cancel_right₀ hw2_ne]
    rw [h1, h2, h3]

/-- Under $\mathcal{N}(a, \tau^2)$ with $2\tau^2 < w^2$, the unit $\psi_2$-Orlicz budget equation
$\int \exp(d^2 / w^2)\,d\mathcal{N}(a, \tau^2) = 2$ holds if and only if
$a^2 = (w^2 - 2\tau^2)(\log 2 + \tfrac{1}{2}\log(1 - 2\tau^2 / w^2))$. -/
theorem integral_exp_sq_div_gaussianReal_eq_two_iff (a : ℝ) {τ w : ℝ} (hτw : 2 * τ ^ 2 < w ^ 2) :
    ∫ d : ℝ, Real.exp (d ^ 2 / w ^ 2) ∂gaussianReal a (Real.toNNReal (τ ^ 2)) = 2 ↔
      a ^ 2 = (w ^ 2 - 2 * τ ^ 2) * (Real.log 2 + 2⁻¹ * Real.log (1 - 2 * τ ^ 2 / w ^ 2)) := by
  have hw2 : 0 < w ^ 2 := by nlinarith [sq_nonneg τ]
  have hw2_ne : w ^ 2 ≠ 0 := hw2.ne'
  have hv : 0 < w ^ 2 - 2 * τ ^ 2 := by linarith
  have hu : 0 < 1 - 2 * τ ^ 2 / w ^ 2 := by
    have : 1 - 2 * τ ^ 2 / w ^ 2 = (w ^ 2 - 2 * τ ^ 2) / w ^ 2 := by
      rw [sub_div, div_self hw2_ne]
    rw [this]
    positivity
  rw [integral_exp_sq_div_gaussianReal a hτw, Real.rpow_def_of_pos hu, ← Real.exp_add]
  have hexp2 : (Real.exp (Real.log (1 - 2 * τ ^ 2 / w ^ 2) * -(1 / 2) +
      a ^ 2 / (w ^ 2 - 2 * τ ^ 2)) = 2) ↔
      (Real.exp (Real.log (1 - 2 * τ ^ 2 / w ^ 2) * -(1 / 2) +
        a ^ 2 / (w ^ 2 - 2 * τ ^ 2)) = Real.exp (Real.log 2)) := by
    rw [Real.exp_log (by norm_num : (0 : ℝ) < 2)]
  rw [hexp2, Real.exp_injective.eq_iff]
  constructor
  · intro h
    have hdiv : a ^ 2 / (w ^ 2 - 2 * τ ^ 2) =
        Real.log 2 + 2⁻¹ * Real.log (1 - 2 * τ ^ 2 / w ^ 2) := by linarith
    rw [mul_comm]
    exact (div_eq_iff hv.ne').mp hdiv
  · intro h
    rw [mul_comm] at h
    have hdiv : a ^ 2 / (w ^ 2 - 2 * τ ^ 2) =
        Real.log 2 + 2⁻¹ * Real.log (1 - 2 * τ ^ 2 / w ^ 2) := (div_eq_iff hv.ne').mpr h
    linarith

/-- If $D$ has Gaussian law $\mathcal{N}(a, \tau^2)$ under $P$ and $2\tau^2 < w^2$, then
$\exp(D^2 / w^2)$ is integrable under $P$. -/
theorem HasLaw.integrable_exp_sq_div {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {D : Ω → ℝ}
    {a τ w : ℝ} (hD : HasLaw D (gaussianReal a (Real.toNNReal (τ ^ 2))) P)
    (hτw : 2 * τ ^ 2 < w ^ 2) :
    Integrable (fun ω ↦ Real.exp (D ω ^ 2 / w ^ 2)) P :=
  hD.integrable_fun_comp (integrable_exp_sq_div_gaussianReal a hτw)

/-- If $D$ has Gaussian law $\mathcal{N}(a, \tau^2)$ under $P$ and $2\tau^2 < w^2$, then
$\mathbb{E}[\exp(D^2 / w^2)] = (1 - 2\tau^2 / w^2)^{-1/2} \exp(a^2 / (w^2 - 2\tau^2))$. -/
theorem HasLaw.integral_exp_sq_div {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {D : Ω → ℝ}
    {a τ w : ℝ} (hD : HasLaw D (gaussianReal a (Real.toNNReal (τ ^ 2))) P)
    (hτw : 2 * τ ^ 2 < w ^ 2) :
    ∫ ω, Real.exp (D ω ^ 2 / w ^ 2) ∂P =
      (1 - 2 * τ ^ 2 / w ^ 2) ^ (-(1 / 2 : ℝ)) * Real.exp (a ^ 2 / (w ^ 2 - 2 * τ ^ 2)) :=
  (hD.integral_comp (f := fun d : ℝ ↦ Real.exp (d ^ 2 / w ^ 2)) (by fun_prop)).trans
    (integral_exp_sq_div_gaussianReal a hτw)

/-- If $D$ has Gaussian law $\mathcal{N}(a, \tau^2)$ under $P$ and $2\tau^2 < w^2$, then
$\mathbb{E}[\exp(D^2 / w^2)] = 2$ if and only if
$a^2 = (w^2 - 2\tau^2)(\log 2 + \tfrac{1}{2}\log(1 - 2\tau^2 / w^2))$. -/
theorem HasLaw.integral_exp_sq_div_eq_two_iff {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {D : Ω → ℝ} {a τ w : ℝ} (hD : HasLaw D (gaussianReal a (Real.toNNReal (τ ^ 2))) P)
    (hτw : 2 * τ ^ 2 < w ^ 2) :
    ∫ ω, Real.exp (D ω ^ 2 / w ^ 2) ∂P = 2 ↔
      a ^ 2 = (w ^ 2 - 2 * τ ^ 2) * (Real.log 2 + 2⁻¹ * Real.log (1 - 2 * τ ^ 2 / w ^ 2)) := by
  rw [hD.integral_exp_sq_div hτw, ← integral_exp_sq_div_gaussianReal a hτw,
    integral_exp_sq_div_gaussianReal_eq_two_iff a hτw]

end ProbabilityTheory

namespace InformationTheory

/-- Squared mean $\mu_D(\beta)^2 = (w^2 - 2\beta^2\sigma^2)(\log 2 +
\tfrac{1}{2}\log(1 - 2\beta^2\sigma^2 / w^2))$ of the scalar Gaussian displacement saturating the
$\psi_2$-Orlicz budget $w$ at slope parameter $\beta$ and standard deviation $\sigma$. -/
noncomputable def displacementMeanSq (w σ β : ℝ) : ℝ :=
  (w ^ 2 - 2 * β ^ 2 * σ ^ 2) * (Real.log 2 + 2⁻¹ * Real.log (1 - 2 * β ^ 2 * σ ^ 2 / w ^ 2))

/-- Definitional unfolding of `displacementMeanSq`. -/
theorem displacementMeanSq_def (w σ β : ℝ) :
    displacementMeanSq w σ β =
      (w ^ 2 - 2 * β ^ 2 * σ ^ 2) *
        (Real.log 2 + 2⁻¹ * Real.log (1 - 2 * β ^ 2 * σ ^ 2 / w ^ 2)) := by
  rfl

@[simp, grind =]
theorem displacementMeanSq_zero (w σ : ℝ) :
    displacementMeanSq w σ 0 = w ^ 2 * Real.log 2 := by
  simp [displacementMeanSq]

private lemma log_one_fourth : Real.log (1 / 4 : ℝ) = -(2 * Real.log 2) := by
  have h4 : (1 / 4 : ℝ) = ((2 : ℝ) ^ 2)⁻¹ := by norm_num
  rw [h4, Real.log_inv, Real.log_pow, Nat.cast_ofNat]

/-- Whenever $w > 0$ and $2\beta^2\sigma^2 < \tfrac{3}{4} w^2$, the squared displacement mean
`displacementMeanSq w σ β` is strictly positive. -/
theorem displacementMeanSq_pos_of_lt {w σ β : ℝ} (hw : 0 < w)
    (hβ : 2 * β ^ 2 * σ ^ 2 < (3 / 4) * w ^ 2) :
    0 < displacementMeanSq w σ β := by
  rw [displacementMeanSq_def]
  have hw2 : 0 < w ^ 2 := sq_pos_of_pos hw
  have h1 : 0 < w ^ 2 - 2 * β ^ 2 * σ ^ 2 := by linarith
  have hdiv : 2 * β ^ 2 * σ ^ 2 / w ^ 2 < 3 / 4 := (div_lt_iff₀ hw2).mpr (by linarith)
  have hlog : Real.log (1 / 4 : ℝ) < Real.log (1 - 2 * β ^ 2 * σ ^ 2 / w ^ 2) :=
    Real.log_lt_log (by norm_num) (by linarith)
  rw [log_one_fourth] at hlog
  exact mul_pos h1 (by linarith)

/-- Whenever $2\beta^2\sigma^2 \le \tfrac{3}{4} w^2$, the squared displacement mean
`displacementMeanSq w σ β` is nonnegative. -/
theorem displacementMeanSq_nonneg_of_le {w σ β : ℝ}
    (hβ : 2 * β ^ 2 * σ ^ 2 ≤ (3 / 4) * w ^ 2) :
    0 ≤ displacementMeanSq w σ β := by
  rw [displacementMeanSq_def]
  rcases eq_or_ne w 0 with rfl | hw
  · have h0 : 2 * β ^ 2 * σ ^ 2 = 0 := by nlinarith [sq_nonneg β, sq_nonneg σ]
    simp [h0]
  · have hw2 : 0 < w ^ 2 := sq_pos_of_ne_zero hw
    have h1 : 0 ≤ w ^ 2 - 2 * β ^ 2 * σ ^ 2 := by linarith
    have hdiv : 2 * β ^ 2 * σ ^ 2 / w ^ 2 ≤ 3 / 4 := (div_le_iff₀ hw2).mpr (by linarith)
    have hlog : Real.log (1 / 4 : ℝ) ≤ Real.log (1 - 2 * β ^ 2 * σ ^ 2 / w ^ 2) :=
      Real.log_le_log (by norm_num) (by linarith)
    rw [log_one_fourth] at hlog
    exact mul_nonneg h1 (by linarith)

/-- Nonnegative displacement mean $\mu_D(\beta) = \sqrt{\mu_D(\beta)^2}$ achieving unit
$\psi_2$-Orlicz norm $w$ for variance $\beta^2\sigma^2$. -/
noncomputable def displacementMean (w σ β : ℝ) : ℝ :=
  Real.sqrt (displacementMeanSq w σ β)

/-- Definitional unfolding of `displacementMean`. -/
theorem displacementMean_def (w σ β : ℝ) :
    displacementMean w σ β = Real.sqrt (displacementMeanSq w σ β) := by
  rfl

/-- The displacement mean `displacementMean w σ β` is always nonnegative. -/
theorem displacementMean_nonneg (w σ β : ℝ) : 0 ≤ displacementMean w σ β := by
  rw [displacementMean_def]
  exact Real.sqrt_nonneg _

/-- On the nonnegativity domain $2\beta^2\sigma^2 \le \tfrac{3}{4} w^2$, squaring
`displacementMean w σ β` recovers `displacementMeanSq w σ β`. -/
theorem sq_displacementMean {w σ β : ℝ} (hβ : 2 * β ^ 2 * σ ^ 2 ≤ (3 / 4) * w ^ 2) :
    displacementMean w σ β ^ 2 = displacementMeanSq w σ β := by
  rw [displacementMean_def]
  exact Real.sq_sqrt (displacementMeanSq_nonneg_of_le hβ)

@[simp, grind =]
theorem displacementMean_zero {w : ℝ} (hw : 0 ≤ w) (σ : ℝ) :
    displacementMean w σ 0 = w * Real.sqrt (Real.log 2) := by
  rw [displacementMean_def, displacementMeanSq_zero, Real.sqrt_mul (sq_nonneg w), Real.sqrt_sq hw]

/-- Intercept parameter $\alpha(\beta) = \mu_D(\beta) - \beta m$ of the affine Gaussian
displacement $D_\beta = (\alpha(\beta) + \beta \langle u, X \rangle) u$. -/
noncomputable def displacementAlpha (m w σ β : ℝ) : ℝ :=
  displacementMean w σ β - β * m

/-- Definitional unfolding of `displacementAlpha`. -/
theorem displacementAlpha_def (m w σ β : ℝ) :
    displacementAlpha m w σ β = displacementMean w σ β - β * m := by
  rfl

/-- As a function of $\beta$, the squared displacement mean $\beta \mapsto \mu_D(\beta)^2$ is
even. -/
theorem even_displacementMeanSq (w σ : ℝ) : Function.Even (displacementMeanSq w σ) := by
  intro β
  simp [displacementMeanSq]

/-- For $w > 0$, the squared displacement mean $\beta \mapsto \mu_D(\beta)^2$ is real-analytic at
$\beta = 0$. -/
theorem analyticAt_displacementMeanSq {w : ℝ} (hw : 0 < w) (σ : ℝ) :
    AnalyticAt ℝ (displacementMeanSq w σ) 0 := by
  have hpoly1 : AnalyticAt ℝ (fun β : ℝ ↦ w ^ 2 - 2 * β ^ 2 * σ ^ 2) 0 := by fun_prop
  have hpoly2 : AnalyticAt ℝ (fun β : ℝ ↦ 1 - 2 * β ^ 2 * σ ^ 2 / w ^ 2) 0 := by fun_prop
  have hlog : AnalyticAt ℝ (fun β : ℝ ↦ Real.log (1 - 2 * β ^ 2 * σ ^ 2 / w ^ 2)) 0 := by
    refine hpoly2.log ?_
    have : 0 < w ^ 2 := sq_pos_of_pos hw
    simp
  exact hpoly1.mul (analyticAt_const.add (hlog.const_smul (c := (2⁻¹ : ℝ))))

/-- As a function of $\beta$, the displacement mean $\beta \mapsto \mu_D(\beta)$ is even. -/
theorem even_displacementMean (w σ : ℝ) : Function.Even (displacementMean w σ) := by
  intro β
  simp only [displacementMean_def, even_displacementMeanSq w σ β]

/-- For $w > 0$, the displacement mean $\beta \mapsto \mu_D(\beta)$ is real-analytic at
$\beta = 0$. -/
theorem analyticAt_displacementMean {w : ℝ} (hw : 0 < w) (σ : ℝ) :
    AnalyticAt ℝ (displacementMean w σ) 0 := by
  have hsq : AnalyticAt ℝ (displacementMeanSq w σ) 0 := analyticAt_displacementMeanSq hw σ
  have hpos0 : 0 < displacementMeanSq w σ 0 := by
    rw [displacementMeanSq_zero]
    exact mul_pos (sq_pos_of_pos hw) (Real.log_pos one_lt_two)
  have hexp :
      AnalyticAt ℝ (fun β : ℝ ↦ Real.exp (2⁻¹ * Real.log (displacementMeanSq w σ β))) 0 :=
    ((hsq.log hpos0).const_smul (c := (2⁻¹ : ℝ))).rexp'
  refine hexp.congr ?_
  filter_upwards [hsq.continuousAt.eventually (lt_mem_nhds hpos0)] with β hβ
  rw [displacementMean_def, Real.sqrt_eq_rpow, Real.rpow_def_of_pos hβ]
  ring_nf

/-- For $w > 0$, the displacement mean $\beta \mapsto \mu_D(\beta)$ has derivative $0$ at
$\beta = 0$. -/
theorem hasDerivAt_displacementMean_zero {w : ℝ} (hw : 0 < w) (σ : ℝ) :
    HasDerivAt (displacementMean w σ) 0 0 := by
  have hd : HasDerivAt (displacementMean w σ) (deriv (displacementMean w σ) 0) 0 :=
    (analyticAt_displacementMean hw σ).differentiableAt.hasDerivAt
  have hd0 : HasDerivAt (displacementMean w σ) (deriv (displacementMean w σ) 0) (-(0 : ℝ)) := by
    simpa only [neg_zero] using hd
  have hneg : HasDerivAt (fun β : ℝ ↦ displacementMean w σ (-β))
      (deriv (displacementMean w σ) 0 * (-1)) 0 :=
    hd0.comp (0 : ℝ) (hasDerivAt_neg (0 : ℝ))
  have heq : (fun β : ℝ ↦ displacementMean w σ (-β)) = displacementMean w σ :=
    funext (even_displacementMean w σ)
  rw [heq] at hneg
  have hzero : deriv (displacementMean w σ) 0 = 0 := by linarith [hd.unique hneg]
  rwa [hzero] at hd

/-- For $w > 0$, the derivative of $\beta \mapsto \mu_D(\beta)$ at $\beta = 0$ vanishes. -/
@[simp]
theorem deriv_displacementMean_zero {w : ℝ} (hw : 0 < w) (σ : ℝ) :
    deriv (displacementMean w σ) 0 = 0 :=
  (hasDerivAt_displacementMean_zero hw σ).deriv

/-- Whenever $w \ge 0$ and $2\beta^2\sigma^2 \le \tfrac{3}{4} w^2$, the displacement mean
$\mu_D(\beta)$ never exceeds its deterministic value $\mu_D(0) = w\sqrt{\log 2}$. -/
theorem displacementMean_le_zero_val {w σ β : ℝ} (hw : 0 ≤ w)
    (hβ : 2 * β ^ 2 * σ ^ 2 ≤ (3 / 4) * w ^ 2) :
    displacementMean w σ β ≤ w * Real.sqrt (Real.log 2) := by
  rw [← displacementMean_zero hw σ, displacementMean_def, displacementMean_def]
  refine Real.sqrt_le_sqrt ?_
  rw [displacementMeanSq_zero, displacementMeanSq_def]
  rcases eq_or_lt_of_le hw with rfl | hw_pos
  · have h0 : 2 * β ^ 2 * σ ^ 2 = 0 := by nlinarith [sq_nonneg β, sq_nonneg σ]
    simp [h0]
  · have hw2 : 0 < w ^ 2 := sq_pos_of_pos hw_pos
    have ht_nonneg : 0 ≤ 2 * β ^ 2 * σ ^ 2 := by positivity
    have h1_nonneg : 0 ≤ w ^ 2 - 2 * β ^ 2 * σ ^ 2 := by linarith
    have h1_le : w ^ 2 - 2 * β ^ 2 * σ ^ 2 ≤ w ^ 2 := by linarith
    have hdiv : 2 * β ^ 2 * σ ^ 2 / w ^ 2 ≤ 3 / 4 := (div_le_iff₀ hw2).mpr (by linarith)
    have harg_pos : 0 < 1 - 2 * β ^ 2 * σ ^ 2 / w ^ 2 := by linarith
    have harg_le : 1 - 2 * β ^ 2 * σ ^ 2 / w ^ 2 ≤ 1 := by
      have : 0 ≤ 2 * β ^ 2 * σ ^ 2 / w ^ 2 := by positivity
      linarith
    have hlog_nonpos : Real.log (1 - 2 * β ^ 2 * σ ^ 2 / w ^ 2) ≤ 0 :=
      Real.log_nonpos harg_pos.le harg_le
    have hlog_lb : Real.log (1 / 4 : ℝ) ≤ Real.log (1 - 2 * β ^ 2 * σ ^ 2 / w ^ 2) :=
      Real.log_le_log (by norm_num) (by linarith)
    rw [log_one_fourth] at hlog_lb
    have h2_nonneg : 0 ≤ Real.log 2 + 2⁻¹ * Real.log (1 - 2 * β ^ 2 * σ ^ 2 / w ^ 2) := by
      linarith
    have h2_le : Real.log 2 + 2⁻¹ * Real.log (1 - 2 * β ^ 2 * σ ^ 2 / w ^ 2) ≤ Real.log 2 := by
      linarith
    exact mul_le_mul h1_le h2_le h2_nonneg (sq_nonneg w)

/-- For $w > 0$, the displacement loss $w\sqrt{\log 2} - \mu_D(\beta)$ satisfies
$w\sqrt{\log 2} - \mu_D(\beta) = O(\beta^2)$ as $\beta \to 0$. -/
theorem isBigO_sub_displacementMean {w : ℝ} (hw : 0 < w) (σ : ℝ) :
    Asymptotics.IsBigO (nhds 0) (fun β ↦ w * Real.sqrt (Real.log 2) - displacementMean w σ β)
      (fun β ↦ β ^ 2) := by
  obtain ⟨p, hp⟩ := analyticAt_displacementMean hw σ
  have hO := hp.isBigO_sub_partialSum_pow 2
  have hfderiv : fderiv ℝ (displacementMean w σ) 0 = 0 := by
    simpa using (hasDerivAt_displacementMean_zero hw σ).hasFDerivAt.fderiv
  have hp1 (β : ℝ) : p 1 (fun _ ↦ β) = 0 := by
    have hcurry := hp.fderiv_eq
    rw [hfderiv] at hcurry
    have hval := ContinuousLinearMap.ext_iff.mp hcurry.symm β
    simpa [continuousMultilinearCurryFin1_apply] using hval
  have hpart (β : ℝ) : p.partialSum 2 β = w * Real.sqrt (Real.log 2) := by
    rw [FormalMultilinearSeries.partialSum, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_zero, zero_add, hp.coeff_zero, displacementMean_zero hw.le σ, hp1, add_zero]
  have hneg := hO.neg_left
  refine hneg.congr' (Eventually.of_forall fun β ↦ ?_) (Eventually.of_forall fun β ↦ ?_)
  · simp [hpart β]
  · simp

/-- Effective Rényi denominator variance $\sigma_q^2(\beta) = q\sigma^2 - (q - 1)(1 - \beta)^2
\sigma^2$ along the perturbed Gaussian family. -/
noncomputable def perturbedSigmaSq (q σ β : ℝ) : ℝ :=
  q * σ ^ 2 - (q - 1) * (1 - β) ^ 2 * σ ^ 2

/-- Definitional unfolding of `perturbedSigmaSq`. -/
theorem perturbedSigmaSq_def (q σ β : ℝ) :
    perturbedSigmaSq q σ β = q * σ ^ 2 - (q - 1) * (1 - β) ^ 2 * σ ^ 2 := by
  rfl

@[simp, grind =]
theorem perturbedSigmaSq_zero (q σ : ℝ) : perturbedSigmaSq q σ 0 = σ ^ 2 := by
  rw [perturbedSigmaSq_def]
  ring

/-- For $q \ge 1$ and $\beta \in [0, 1]$, the effective variance `perturbedSigmaSq q σ β` is at
least $\sigma^2$. -/
theorem sq_le_perturbedSigmaSq {q σ β : ℝ} (hq : 1 ≤ q) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) :
    σ ^ 2 ≤ perturbedSigmaSq q σ β := by
  have hdiff : perturbedSigmaSq q σ β - σ ^ 2 = (q - 1) * (β * (2 - β)) * σ ^ 2 := by
    rw [perturbedSigmaSq_def]
    ring
  have hnonneg : 0 ≤ (q - 1) * (β * (2 - β)) * σ ^ 2 :=
    mul_nonneg (mul_nonneg (by linarith) (mul_nonneg hβ0 (by linarith))) (sq_nonneg σ)
  linarith

/-- For $q > 1$, $\sigma > 0$, and $\beta \in [0, 1)$, the effective variance
`perturbedSigmaSq q σ β` is strictly positive. -/
theorem perturbedSigmaSq_pos_of_mem_Ico {q σ β : ℝ} (hq : 1 < q) (hσ : 0 < σ)
    (hβ : β ∈ Set.Ico (0 : ℝ) 1) :
    0 < perturbedSigmaSq q σ β :=
  (sq_pos_of_pos hσ).trans_le (sq_le_perturbedSigmaSq hq.le hβ.1 hβ.2.le)

/-- Scalar Rényi divergence objective
$$J(\beta) = \frac{q(m - \mu_D(\beta))^2}{2\sigma_q^2(\beta)} +
  \frac{1}{1 - q}\log\frac{\sigma_q(\beta)}{((1 - \beta)\sigma)^{1 - q}\sigma^q}$$
attained along the affine Gaussian perturbation family. -/
noncomputable def perturbedRenyiObjective (q m w σ β : ℝ) : ℝ :=
  q * (m - displacementMean w σ β) ^ 2 / (2 * perturbedSigmaSq q σ β) +
    (1 - q)⁻¹ *
      Real.log (Real.sqrt (perturbedSigmaSq q σ β) / (((1 - β) * σ) ^ (1 - q) * σ ^ q))

/-- Definitional unfolding of `perturbedRenyiObjective`. -/
theorem perturbedRenyiObjective_def (q m w σ β : ℝ) :
    perturbedRenyiObjective q m w σ β =
      q * (m - displacementMean w σ β) ^ 2 / (2 * perturbedSigmaSq q σ β) +
        (1 - q)⁻¹ *
          Real.log (Real.sqrt (perturbedSigmaSq q σ β) / (((1 - β) * σ) ^ (1 - q) * σ ^ q)) := by
  rfl

private lemma perturbedRenyiObjective_eq_of_pos {q : ℝ} (hq : 1 < q) (m w : ℝ) {σ β : ℝ}
    (hσ : 0 < σ) (hβ1 : β < 1) (hσq : 0 < perturbedSigmaSq q σ β) :
    perturbedRenyiObjective q m w σ β =
      q * (m - displacementMean w σ β) ^ 2 / (2 * perturbedSigmaSq q σ β) +
        ((2 * (1 - q))⁻¹ * Real.log (perturbedSigmaSq q σ β) -
          Real.log (1 - β) - (1 - q)⁻¹ * Real.log σ) := by
  have h1β : 0 < 1 - β := sub_pos.mpr hβ1
  have h1q : 1 - q ≠ 0 := sub_ne_zero.mpr hq.ne
  have hden : ((1 - β) * σ) ^ (1 - q) * σ ^ q = (1 - β) ^ (1 - q) * σ := by
    rw [Real.mul_rpow h1β.le hσ.le, mul_assoc, ← Real.rpow_add hσ, sub_add_cancel, Real.rpow_one]
  have hrpow_pos : 0 < (1 - β) ^ (1 - q) := Real.rpow_pos_of_pos h1β _
  rw [perturbedRenyiObjective_def, hden,
    Real.log_div (Real.sqrt_pos.mpr hσq).ne' (mul_pos hrpow_pos hσ).ne',
    Real.log_sqrt hσq.le, Real.log_mul hrpow_pos.ne' hσ.ne', Real.log_rpow h1β]
  congr 1
  field_simp [h1q]
  ring

/-- At $\beta = 0$, the perturbed Rényi objective equals the deterministic-shift divergence
$J(0) = q(m - w\sqrt{\log 2})^2 / (2\sigma^2)$. -/
theorem perturbedRenyiObjective_zero {q : ℝ} (hq : 1 < q) (m : ℝ) {w σ : ℝ} (hw : 0 ≤ w)
    (hσ : 0 < σ) :
    perturbedRenyiObjective q m w σ 0 =
      q * (m - w * Real.sqrt (Real.log 2)) ^ 2 / (2 * σ ^ 2) := by
  rw [perturbedRenyiObjective_eq_of_pos hq m w hσ zero_lt_one
    (perturbedSigmaSq_pos_of_mem_Ico hq hσ (Set.left_mem_Ico.mpr zero_lt_one)),
    displacementMean_zero hw σ, perturbedSigmaSq_zero, sub_zero, Real.log_one, Real.log_pow,
    Nat.cast_ofNat]
  have h1q : 1 - q ≠ 0 := sub_ne_zero.mpr hq.ne
  field_simp [h1q, hσ.ne']
  ring

/-- For $q > 1$, $w > 0$, and $\sigma > 0$, the perturbed Rényi objective $J(\beta)$ is
differentiable at $\beta = 0$ with derivative
$J'(0) = -q(q - 1)(m - w\sqrt{\log 2})^2 / \sigma^2$. -/
theorem hasDerivAt_perturbedRenyiObjective_zero {q m w σ : ℝ} (hq : 1 < q) (hw : 0 < w)
    (hσ : 0 < σ) :
    HasDerivAt (perturbedRenyiObjective q m w σ)
      (-(q * (q - 1) * (m - w * Real.sqrt (Real.log 2)) ^ 2 / σ ^ 2)) 0 := by
  have hσ2 : 0 < σ ^ 2 := sq_pos_of_pos hσ
  have h1q : 1 - q ≠ 0 := sub_ne_zero.mpr hq.ne
  have hd_one_sub : HasDerivAt (fun β : ℝ ↦ 1 - β) (-1) 0 := by
    simpa using (hasDerivAt_const (0 : ℝ) (1 : ℝ)).fun_sub (hasDerivAt_id (0 : ℝ))
  have hd_sigmaSq : HasDerivAt (perturbedSigmaSq q σ) (2 * (q - 1) * σ ^ 2) 0 := by
    have hsq : HasDerivAt (fun β : ℝ ↦ (1 - β) ^ 2) (-2) 0 := by
      simpa using hd_one_sub.fun_pow 2
    have hmul : HasDerivAt (fun β : ℝ ↦ (q - 1) * (1 - β) ^ 2 * σ ^ 2)
        (-(2 * (q - 1) * σ ^ 2)) 0 := by
      convert (hsq.const_mul (q - 1)).mul_const (σ ^ 2) using 1
      ring
    have hsub : HasDerivAt (fun β : ℝ ↦ q * σ ^ 2 - (q - 1) * (1 - β) ^ 2 * σ ^ 2)
        (2 * (q - 1) * σ ^ 2) 0 := by
      convert (hasDerivAt_const (0 : ℝ) (q * σ ^ 2)).fun_sub hmul using 1
      ring
    exact hsub.congr_of_eventuallyEq (Eventually.of_forall (perturbedSigmaSq_def q σ))
  have hd_num : HasDerivAt (fun β : ℝ ↦ q * (m - displacementMean w σ β) ^ 2) 0 0 := by
    have hsub : HasDerivAt (fun β : ℝ ↦ m - displacementMean w σ β) 0 0 := by
      simpa using (hasDerivAt_const (0 : ℝ) m).fun_sub (hasDerivAt_displacementMean_zero hw σ)
    have hpow := (hsub.fun_pow 2).const_mul q
    simpa using hpow
  have hd_den : HasDerivAt (fun β : ℝ ↦ 2 * perturbedSigmaSq q σ β) (4 * (q - 1) * σ ^ 2) 0 := by
    convert hd_sigmaSq.const_mul 2 using 1
    ring
  have hd_mean_term :
      HasDerivAt (fun β : ℝ ↦ q * (m - displacementMean w σ β) ^ 2 / (2 * perturbedSigmaSq q σ β))
        (-(q * (q - 1) * (m - w * Real.sqrt (Real.log 2)) ^ 2 / σ ^ 2)) 0 := by
    have hdiv := hd_num.div hd_den (by rw [perturbedSigmaSq_zero]; positivity)
    convert hdiv using 1
    rw [displacementMean_zero hw.le σ, perturbedSigmaSq_zero]
    field_simp [hσ.ne']
    ring
  have hd_log_sigmaSq :
      HasDerivAt (fun β : ℝ ↦ (2 * (1 - q))⁻¹ * Real.log (perturbedSigmaSq q σ β)) (-1) 0 := by
    have hlog := (hd_sigmaSq.log (by rw [perturbedSigmaSq_zero]; exact hσ2.ne')).const_mul
      (2 * (1 - q))⁻¹
    convert hlog using 1
    rw [perturbedSigmaSq_zero]
    field_simp [h1q, hσ.ne']
    ring
  have hd_log_one_sub : HasDerivAt (fun β : ℝ ↦ Real.log (1 - β)) (-1) 0 := by
    simpa using hd_one_sub.log (by norm_num)
  have hd_log_term :
      HasDerivAt (fun β : ℝ ↦
          (2 * (1 - q))⁻¹ * Real.log (perturbedSigmaSq q σ β) -
            Real.log (1 - β) - (1 - q)⁻¹ * Real.log σ)
        0 0 := by
    simpa using (hd_log_sigmaSq.fun_sub hd_log_one_sub).sub_const ((1 - q)⁻¹ * Real.log σ)
  have hd_sum :
      HasDerivAt (fun β : ℝ ↦
          q * (m - displacementMean w σ β) ^ 2 / (2 * perturbedSigmaSq q σ β) +
            ((2 * (1 - q))⁻¹ * Real.log (perturbedSigmaSq q σ β) -
              Real.log (1 - β) - (1 - q)⁻¹ * Real.log σ))
        (-(q * (q - 1) * (m - w * Real.sqrt (Real.log 2)) ^ 2 / σ ^ 2)) 0 := by
    simpa using hd_mean_term.fun_add hd_log_term
  refine hd_sum.congr_of_eventuallyEq ?_
  have hcont : ContinuousAt (perturbedSigmaSq q σ) 0 := hd_sigmaSq.continuousAt
  have hpos0 : 0 < perturbedSigmaSq q σ 0 := by
    rw [perturbedSigmaSq_zero]
    exact hσ2
  filter_upwards [gt_mem_nhds zero_lt_one, hcont.eventually (lt_mem_nhds hpos0)] with β hβ1 hσq
  exact perturbedRenyiObjective_eq_of_pos hq m w hσ hβ1 hσq

/-- Whenever $q > 1$, $\sigma > 0$, and $w\sqrt{\log 2} < m$, the derivative formula
$-q(q - 1)(m - w\sqrt{\log 2})^2 / \sigma^2$ at $\beta = 0$ is strictly negative. -/
theorem deriv_perturbedRenyiObjective_zero_lt_zero {q m w σ : ℝ} (hq : 1 < q) (hσ : 0 < σ)
    (hsm : w * Real.sqrt (Real.log 2) < m) :
    -(q * (q - 1) * (m - w * Real.sqrt (Real.log 2)) ^ 2 / σ ^ 2) < 0 := by
  have hq0 : 0 < q := by linarith
  have hq1 : 0 < q - 1 := sub_pos.mpr hq
  have hm : 0 < m - w * Real.sqrt (Real.log 2) := sub_pos.mpr hsm
  exact neg_lt_zero.mpr (by positivity)

/-- Whenever $q > 1$, $w > 0$, $\sigma > 0$, and $w\sqrt{\log 2} < m$, for all sufficiently small
$\beta > 0$ the perturbed Rényi objective satisfies
$J(\beta) < q(m - w\sqrt{\log 2})^2 / (2\sigma^2)$. -/
theorem eventually_perturbedRenyiObjective_lt {q m w σ : ℝ} (hq : 1 < q) (hw : 0 < w)
    (hσ : 0 < σ) (hsm : w * Real.sqrt (Real.log 2) < m) :
    ∀ᶠ β in nhdsWithin 0 (Set.Ioi 0),
      perturbedRenyiObjective q m w σ β <
        q * (m - w * Real.sqrt (Real.log 2)) ^ 2 / (2 * σ ^ 2) := by
  have hf := hasDerivAt_perturbedRenyiObjective_zero (m := m) hq hw hσ
  have hf' := deriv_perturbedRenyiObjective_zero_lt_zero hq hσ hsm
  filter_upwards [hf.tendsto_slope_zero_right.eventually (gt_mem_nhds hf'), self_mem_nhdsWithin]
    with β hβ hβ0
  rw [Set.mem_Ioi] at hβ0
  rw [zero_add, smul_eq_mul, inv_mul_lt_iff₀ hβ0, mul_zero,
    perturbedRenyiObjective_zero hq m hw.le hσ, sub_lt_zero] at hβ
  exact hβ

end InformationTheory

end
