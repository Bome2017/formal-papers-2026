module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dan Han, Vicki Modisette, Ting Li, Akidul
   Haque, "Empirical-Bayes Elastic-Net Computation for Exponential Random Graph Models",
   arXiv:2608.25280 (v1), https://arxiv.org/abs/2608.25280. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2608_25280.ExchangeMCMC
public import Mathlib.Probability.Distributions.Gaussian.Real

import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Hierarchical Conditional Densities and Augmented Posterior Disintegration

This module formalizes the hierarchical conditional densities, complete-data posterior density,
and two-way Gibbs disintegration of the single-chain augmented posterior
$\pi(\theta, t \mid y, \lambda_1, \lambda_2)$ from Sections 2.4, 2.5, and 3 of Han, Modisette,
Li, and Haque (`arXiv:2608.25280v1`).

## Main declarations

* `ChainState`: single-chain augmented state space `(Fin p → ℝ) × (Fin p → ℝ)` for
  $(\theta_h, t_h)$.
* `condGaussPrior1D`, `condGaussPrior`, `condGaussPrior1D_eq_gaussianPDFReal`: conditional
  Gaussian prior density $\pi(\theta_j \mid t_j, \lambda_2)$ of eq. `\eqref{eq:theta_given_t}`
  (with variance $V_j = (t_j - 1)/(2 t_j \lambda_2)$ for $t_j > 1$, bridged to
  `ProbabilityTheory.gaussianPDFReal`).
* `truncGammaLatentPrior1D`, `truncGammaLatentPrior`, `integral_truncGammaLatentPrior_eq_one`:
  truncated-Gamma latent-scale prior density $\pi(t_j \mid \lambda_1, \lambda_2)$ on $(1, \infty)$
  of eq. `\eqref{eq:t_prior}` and its unit normalization.
* `condLatentScaleDensity1D`, `condLatentScaleDensity`, `condLatentKernel`,
  `condLatentScaleDensity1D_one_add_eq_gigPDFReal`: exact GIG conditional latent-scale density and
  Markov kernel of eq. `\eqref{eq:gig_update}` and Algorithm 1 lines 11–13.
* `completeDataUnnormDensity`, `completeDataPosteriorDensity`, `ergmAugPosteriorMeasure`,
  `isProbabilityMeasure_ergmAugPosteriorMeasure`, `ergmAugPosteriorMeasure_eq_compProd`,
  `ergmAugPosteriorMeasure_eq_swap_compProd`, `ergmAugPosteriorMeasure_latent_gt_one`:
  complete-data joint density (eq. `\eqref{eq:complete_data_density_lambda_main}`), propriety,
  two-way Gibbs disintegration, and full-mass concentration on $\{t_j > 1\}$.

## Source correspondence

* `main.tex` (`\label{sec:model}`, Sections 2.4–2.5;
  `\label{sec:algorithms}`, Section 3):
  - Eq. `\eqref{eq:theta_given_t}`: `condGaussPrior1D`, `condGaussPrior`,
    `condGaussPrior1D_eq_gaussianPDFReal`.
  - Eq. `\eqref{eq:t_prior}`: `truncGammaLatentPrior1D`, `truncGammaLatentPrior`,
    `integral_truncGammaLatentPrior1D_eq_one`, `integral_truncGammaLatentPrior_eq_one`.
  - Eq. `\eqref{eq:gig_update}` & Algorithm 1 lines 11–13: `condLatentScaleDensity1D`,
    `condLatentScaleDensity1D_one_add_eq_gigPDFReal`, `condLatentKernel`.
  - Eq. `\eqref{eq:complete_data_density_lambda_main}` & Theorem 3: `completeDataUnnormDensity`,
    `completeDataPosteriorDensity`, `ergmAugPosteriorMeasure`,
    `ergmAugPosteriorMeasure_eq_compProd`, `ergmAugPosteriorMeasure_eq_swap_compProd`,
    `ergmAugPosteriorMeasure_latent_gt_one`.

## Formalization Notes

None in this module (see `Papers/arxiv_2608_25280/README.md` (`## Formalization Notes`),
`PerturbationSharpness.lean`, and `CompactDomainContraction.lean` for Proposition 2).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2608_25280

/-- Single-chain augmented state space $(\theta_h, t_h) \in \mathbb{R}^p \times \mathbb{R}^p$
for Algorithm 1. -/
abbrev ChainState (p : ℕ) := (Fin p → ℝ) × (Fin p → ℝ)

private lemma continuous_finset_prod' {α β : Type*} [TopologicalSpace α] [TopologicalSpace β]
    [CommMonoid β] [ContinuousMul β] {ι : Type*} (s : Finset ι) {f : ι → α → β}
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun a ↦ ∏ i ∈ s, f i a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert i s hi ih =>
    simp_rw [Finset.prod_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).mul
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

/-! ### 1. Hierarchical Conditional Densities (Eqs. (24)–(27)) -/

/-- One-dimensional conditional Gaussian prior density $\pi(\theta_j \mid t_j, \lambda_2)$
for $t_j > 1$ (eq. `\eqref{eq:theta_given_t}`, variance $V_j = (t_j - 1)/(2 t_j \lambda_2)$),
extended by the standard normal density on $t_j \le 1$ so the conditional Markov kernel is
globally defined on $\mathbb{R}^p \times \mathbb{R}^p$. -/
def condGaussPrior1D (lam2 t_j θ_j : ℝ) : ℝ :=
  if 1 < t_j then
    Real.sqrt ((t_j * lam2) / (Real.pi * (t_j - 1))) *
      Real.exp (-((t_j * lam2) / (t_j - 1)) * θ_j ^ 2)
  else
    (1 / Real.sqrt (2 * Real.pi)) * Real.exp (-(θ_j ^ 2 / 2))

theorem condGaussPrior1D_def (lam2 t_j θ_j : ℝ) :
    condGaussPrior1D lam2 t_j θ_j =
      if 1 < t_j then
        Real.sqrt ((t_j * lam2) / (Real.pi * (t_j - 1))) *
          Real.exp (-((t_j * lam2) / (t_j - 1)) * θ_j ^ 2)
      else
        (1 / Real.sqrt (2 * Real.pi)) * Real.exp (-(θ_j ^ 2 / 2)) := rfl

/-- On $t_j > 1$, `condGaussPrior1D` matches eq. `\eqref{eq:theta_given_t}`. -/
theorem condGaussPrior1D_of_one_lt (lam2 : ℝ) {t_j : ℝ} (ht : 1 < t_j) (θ_j : ℝ) :
    condGaussPrior1D lam2 t_j θ_j =
      Real.sqrt ((t_j * lam2) / (Real.pi * (t_j - 1))) *
        Real.exp (-((t_j * lam2) / (t_j - 1)) * θ_j ^ 2) := by
  rw [condGaussPrior1D_def]; simp only [ht, ↓reduceIte]

/-- Exact identification of `condGaussPrior1D` for $t_j > 1$ and $\lambda_2 > 0$ with Mathlib's
`ProbabilityTheory.gaussianPDFReal 0 ⟨(t_j - 1) / (2 * t_j * lam2), _⟩ θ_j`
($\theta_j \mid t_j, \lambda_2 \sim N(0, (t_j - 1)/(2 t_j \lambda_2))$). -/
theorem condGaussPrior1D_eq_gaussianPDFReal {lam2 t_j : ℝ} (hlam2 : 0 < lam2) (ht : 1 < t_j)
    (θ_j : ℝ) :
    condGaussPrior1D lam2 t_j θ_j =
      ProbabilityTheory.gaussianPDFReal 0
        (⟨(t_j - 1) / (2 * t_j * lam2),
          div_nonneg (sub_pos.mpr ht).le
            (mul_nonneg (mul_nonneg zero_le_two (zero_lt_one.trans ht).le) hlam2.le)⟩ : ℝ≥0)
        θ_j := by
  have ht0 : 0 < t_j := zero_lt_one.trans ht
  have hsub : 0 < t_j - 1 := sub_pos.mpr ht
  have hpi : 0 < Real.pi := Real.pi_pos
  set v : ℝ≥0 := ⟨(t_j - 1) / (2 * t_j * lam2),
    div_nonneg hsub.le (mul_nonneg (mul_nonneg zero_le_two ht0.le) hlam2.le)⟩
  have hv : (v : ℝ) = (t_j - 1) / (2 * t_j * lam2) := rfl
  rw [condGaussPrior1D_of_one_lt lam2 ht θ_j,
    congrFun (ProbabilityTheory.gaussianPDFReal_def 0 v) θ_j, hv]
  have hvar : 2 * Real.pi * ((t_j - 1) / (2 * t_j * lam2)) =
      ((t_j * lam2) / (Real.pi * (t_j - 1)))⁻¹ := by
    field_simp [ht0.ne', hsub.ne', hlam2.ne', hpi.ne']
  have hexp : -(θ_j - 0) ^ 2 / (2 * ((t_j - 1) / (2 * t_j * lam2))) =
      -((t_j * lam2) / (t_j - 1)) * θ_j ^ 2 := by
    field_simp [ht0.ne', hsub.ne', hlam2.ne']; ring
  rw [hvar, Real.sqrt_inv, inv_inv, hexp]

/-- Strict positivity of `condGaussPrior1D lam2 t_j θ_j` for `0 < lam2`. -/
theorem condGaussPrior1D_pos {lam2 : ℝ} (hlam2 : 0 < lam2) (t_j θ_j : ℝ) :
    0 < condGaussPrior1D lam2 t_j θ_j := by
  rw [condGaussPrior1D_def]; split_ifs with ht
  · have h1 : 0 < t_j := by linarith
    have h2 : 0 < t_j - 1 := sub_pos.mpr ht
    have hpi : 0 < Real.pi := Real.pi_pos
    exact mul_pos (Real.sqrt_pos.mpr (by positivity)) (Real.exp_pos _)
  · exact mul_pos (div_pos one_pos (Real.sqrt_pos.mpr (by positivity))) (Real.exp_pos _)

/-- Continuity of `condGaussPrior1D lam2 t_j` in `θ_j`. -/
theorem continuous_condGaussPrior1D (lam2 t_j : ℝ) : Continuous (condGaussPrior1D lam2 t_j) := by
  have heq : condGaussPrior1D lam2 t_j = fun θ_j ↦
      if 1 < t_j then
        Real.sqrt ((t_j * lam2) / (Real.pi * (t_j - 1))) *
          Real.exp (-((t_j * lam2) / (t_j - 1)) * θ_j ^ 2)
      else
        (1 / Real.sqrt (2 * Real.pi)) * Real.exp (-(θ_j ^ 2 / 2)) :=
    funext (condGaussPrior1D_def lam2 t_j)
  rw [heq]; by_cases ht : 1 < t_j <;> simp only [ht, ↓reduceIte] <;> fun_prop

/-- Joint measurability of `condGaussPrior1D lam2` in `(t_j, θ_j)`. -/
theorem measurable_condGaussPrior1D (lam2 : ℝ) :
    Measurable (Function.uncurry (condGaussPrior1D lam2)) := by
  change Measurable fun p : ℝ × ℝ ↦
    if 1 < p.1 then
      Real.sqrt ((p.1 * lam2) / (Real.pi * (p.1 - 1))) *
        Real.exp (-((p.1 * lam2) / (p.1 - 1)) * p.2 ^ 2)
    else
      (1 / Real.sqrt (2 * Real.pi)) * Real.exp (-(p.2 ^ 2 / 2))
  exact Measurable.ite (measurableSet_lt measurable_const measurable_fst)
    (by fun_prop) (by fun_prop)

/-- Lebesgue integrability of `condGaussPrior1D lam2 t_j` on `ℝ` for `0 < lam2`. -/
theorem integrable_condGaussPrior1D {lam2 : ℝ} (hlam2 : 0 < lam2) (t_j : ℝ) :
    Integrable (condGaussPrior1D lam2 t_j) := by
  have heq := funext (condGaussPrior1D_def lam2 t_j)
  rw [heq]; by_cases ht : 1 < t_j
  · simp only [ht, ↓reduceIte]
    have h1 : 0 < t_j := by linarith
    have h2 : 0 < t_j - 1 := sub_pos.mpr ht
    exact (integrable_exp_neg_mul_sq (by positivity : 0 < (t_j * lam2) / (t_j - 1))).const_mul _
  · simp only [ht, ↓reduceIte]
    have hrew : (fun θ_j : ℝ ↦ (1 / Real.sqrt (2 * Real.pi)) * Real.exp (-(θ_j ^ 2 / 2))) =
        fun θ_j : ℝ ↦ (1 / Real.sqrt (2 * Real.pi)) * Real.exp (-(1 / 2 : ℝ) * θ_j ^ 2) := by
      ext θ_j; congr 2; ring
    rw [hrew]; exact (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)).const_mul _

/-- Unit normalization $\int_{-\infty}^\infty \pi(\theta_j \mid t_j, \lambda_2)\,d\theta_j = 1$
for `0 < lam2` and every `t_j : ℝ`. -/
theorem integral_condGaussPrior1D_eq_one {lam2 : ℝ} (hlam2 : 0 < lam2) (t_j : ℝ) :
    ∫ θ_j : ℝ, condGaussPrior1D lam2 t_j θ_j = 1 := by
  simp_rw [condGaussPrior1D_def]; by_cases ht : 1 < t_j
  · simp only [ht, ↓reduceIte]
    have h1 : 0 < t_j := by linarith
    have h2 : 0 < t_j - 1 := sub_pos.mpr ht
    have hpi : 0 < Real.pi := Real.pi_pos
    rw [integral_const_mul, integral_gaussian ((t_j * lam2) / (t_j - 1)),
      ← Real.sqrt_mul (by positivity)]
    have hmul : (t_j * lam2) / (Real.pi * (t_j - 1)) *
        (Real.pi / ((t_j * lam2) / (t_j - 1))) = 1 := by
      field_simp [h1.ne', h2.ne', hlam2.ne', hpi.ne']
    rw [hmul, Real.sqrt_one]
  · simp only [ht, ↓reduceIte]
    have heq : (fun θ_j : ℝ ↦ (1 / Real.sqrt (2 * Real.pi)) * Real.exp (-(θ_j ^ 2 / 2))) =
        fun θ_j : ℝ ↦ (1 / Real.sqrt (2 * Real.pi)) * Real.exp (-(1 / 2 : ℝ) * θ_j ^ 2) := by
      ext θ_j; congr 2; ring
    rw [heq, integral_const_mul, integral_gaussian (1 / 2 : ℝ)]
    have hpi : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
    rw [show Real.pi / (1 / 2 : ℝ) = 2 * Real.pi by ring, one_div_mul_cancel hpi.ne']

/-- Joint $p$-dimensional conditional Gaussian prior density
$\pi(\theta \mid t, \lambda_2) = \prod_{j=1}^p \pi(\theta_j \mid t_j, \lambda_2)$
(eq. `\eqref{eq:theta_given_t}`). -/
def condGaussPrior {p : ℕ} (lam2 : ℝ) (t θ : Fin p → ℝ) : ℝ :=
  ∏ j : Fin p, condGaussPrior1D lam2 (t j) (θ j)

theorem condGaussPrior_def {p : ℕ} (lam2 : ℝ) (t θ : Fin p → ℝ) :
    condGaussPrior lam2 t θ = ∏ j : Fin p, condGaussPrior1D lam2 (t j) (θ j) := rfl

/-- Strict positivity of `condGaussPrior lam2 t θ` for `0 < lam2`. -/
theorem condGaussPrior_pos {p : ℕ} {lam2 : ℝ} (hlam2 : 0 < lam2) (t θ : Fin p → ℝ) :
    0 < condGaussPrior lam2 t θ :=
  Finset.prod_pos fun j _ ↦ condGaussPrior1D_pos hlam2 (t j) (θ j)

/-- Continuity of `condGaussPrior lam2 t` in `θ`. -/
theorem continuous_condGaussPrior {p : ℕ} (lam2 : ℝ) (t : Fin p → ℝ) :
    Continuous (condGaussPrior lam2 t) :=
  continuous_finset_prod' Finset.univ fun j _ ↦
    (continuous_condGaussPrior1D lam2 (t j)).comp (continuous_apply j)

/-- Joint measurability of `condGaussPrior lam2` in `(t, θ)`. -/
theorem measurable_condGaussPrior {p : ℕ} (lam2 : ℝ) :
    Measurable (Function.uncurry (condGaussPrior (p := p) lam2)) := by
  change Measurable fun a : (Fin p → ℝ) × (Fin p → ℝ) ↦
    ∏ j : Fin p, condGaussPrior1D lam2 (a.1 j) (a.2 j)
  refine Finset.measurable_prod Finset.univ fun j _ ↦ ?_
  have hg : Measurable (fun a : (Fin p → ℝ) × (Fin p → ℝ) ↦ (a.1 j, a.2 j)) := by fun_prop
  exact (measurable_condGaussPrior1D lam2).comp hg

/-- Lebesgue integrability of `condGaussPrior lam2 t` on `Fin p → ℝ` for `0 < lam2`. -/
theorem integrable_condGaussPrior {p : ℕ} {lam2 : ℝ} (hlam2 : 0 < lam2) (t : Fin p → ℝ) :
    Integrable (condGaussPrior lam2 t) :=
  Integrable.fintype_prod fun j : Fin p ↦ integrable_condGaussPrior1D hlam2 (t j)

/-- Unit normalization $\int_{\mathbb{R}^p} \pi(\theta \mid t, \lambda_2)\,d\theta = 1$. -/
theorem integral_condGaussPrior_eq_one {p : ℕ} {lam2 : ℝ} (hlam2 : 0 < lam2) (t : Fin p → ℝ) :
    ∫ θ : Fin p → ℝ, condGaussPrior lam2 t θ = 1 := by
  simp_rw [condGaussPrior_def]
  rw [integral_fintype_prod_volume_eq_prod (fun j : Fin p ↦ condGaussPrior1D lam2 (t j))]
  simp [integral_condGaussPrior1D_eq_one hlam2]

/-- One-dimensional truncated-Gamma prior density $\pi(t_j \mid \lambda_1, \lambda_2)$ on
$(1, \infty)$ with shape $1/2$ and rate $\delta = \lambda_1^2 / (4\lambda_2)$
(eq. `\eqref{eq:t_prior}`). -/
def truncGammaLatentPrior1D (lam1 lam2 t_j : ℝ) : ℝ :=
  if 1 < t_j then
    ((lam1 ^ 2 / (4 * lam2)) ^ (1 / 2 : ℝ) /
        Real.upperIncompleteGamma (1 / 2) (lam1 ^ 2 / (4 * lam2))) *
      t_j ^ (-(1 / 2 : ℝ)) * Real.exp (-(lam1 ^ 2 / (4 * lam2)) * t_j)
  else 0

theorem truncGammaLatentPrior1D_def (lam1 lam2 t_j : ℝ) :
    truncGammaLatentPrior1D lam1 lam2 t_j =
      if 1 < t_j then
        ((lam1 ^ 2 / (4 * lam2)) ^ (1 / 2 : ℝ) /
            Real.upperIncompleteGamma (1 / 2) (lam1 ^ 2 / (4 * lam2))) *
          t_j ^ (-(1 / 2 : ℝ)) * Real.exp (-(lam1 ^ 2 / (4 * lam2)) * t_j)
      else 0 := rfl

/-- Nonnegativity of `truncGammaLatentPrior1D` for `0 < lam1` and `0 < lam2`. -/
theorem truncGammaLatentPrior1D_nonneg {lam1 lam2 : ℝ} (hlam1 : 0 < lam1) (hlam2 : 0 < lam2)
    (t_j : ℝ) : 0 ≤ truncGammaLatentPrior1D lam1 lam2 t_j := by
  rw [truncGammaLatentPrior1D_def]; split_ifs with ht
  · have hgamma : 0 < Real.upperIncompleteGamma (1 / 2) (lam1 ^ 2 / (4 * lam2)) :=
      Real.upperIncompleteGamma_pos_of_pos_right (by positivity)
    have ht0 : 0 < t_j := by linarith
    positivity
  · exact le_rfl

/-- Measurability of `truncGammaLatentPrior1D lam1 lam2`. -/
theorem measurable_truncGammaLatentPrior1D (lam1 lam2 : ℝ) :
    Measurable (truncGammaLatentPrior1D lam1 lam2) := by
  change Measurable fun t_j : ℝ ↦
    if 1 < t_j then
      ((lam1 ^ 2 / (4 * lam2)) ^ (1 / 2 : ℝ) /
          Real.upperIncompleteGamma (1 / 2) (lam1 ^ 2 / (4 * lam2))) *
        t_j ^ (-(1 / 2 : ℝ)) * Real.exp (-(lam1 ^ 2 / (4 * lam2)) * t_j)
    else 0
  exact Measurable.ite (measurableSet_lt measurable_const measurable_id) (by fun_prop)
    measurable_const

/-- Unit normalization $\int_{-\infty}^\infty \pi(t_j \mid \lambda_1, \lambda_2)\,dt_j = 1$
for `0 < lam1` and `0 < lam2`. -/
theorem integral_truncGammaLatentPrior1D_eq_one {lam1 lam2 : ℝ} (hlam1 : 0 < lam1)
    (hlam2 : 0 < lam2) :
    ∫ t_j : ℝ, truncGammaLatentPrior1D lam1 lam2 t_j = 1 := by
  set δ : ℝ := lam1 ^ 2 / (4 * lam2)
  have hδ : 0 < δ := by positivity
  have hgamma : 0 < Real.upperIncompleteGamma (1 / 2) δ :=
    Real.upperIncompleteGamma_pos_of_pos_right hδ
  have hrew : truncGammaLatentPrior1D lam1 lam2 =
      (Ioi (1 : ℝ)).indicator (fun t_j : ℝ ↦
        (δ ^ (1 / 2 : ℝ) / Real.upperIncompleteGamma (1 / 2) δ) *
          (t_j ^ ((1 / 2 : ℝ) - 1) * Real.exp (-(δ * t_j)))) := by
    ext t_j; rw [truncGammaLatentPrior1D_def, indicator_apply]
    by_cases ht : 1 < t_j
    · have hmem : t_j ∈ Ioi (1 : ℝ) := ht
      simp only [ht, hmem, ↓reduceIte]
      rw [show -(1 / 2 : ℝ) = (1 / 2 : ℝ) - 1 by norm_num,
        show -δ * t_j = -(δ * t_j) by ring]
      ring
    · have hmem : t_j ∉ Ioi (1 : ℝ) := ht
      simp only [ht, hmem, ↓reduceIte]
  rw [hrew, integral_indicator measurableSet_Ioi, integral_const_mul,
    Real.integral_Ioi_one_rpow_mul_exp_neg_mul (1 / 2) hδ, Real.scaledUpperGamma_def]
  have hpow : δ ^ (1 / 2 : ℝ) * δ ^ (-(1 / 2 : ℝ)) = 1 := by
    rw [← Real.rpow_add hδ, add_neg_cancel, Real.rpow_zero]
  calc (δ ^ (1 / 2 : ℝ) / Real.upperIncompleteGamma (1 / 2) δ) *
        (δ ^ (-(1 / 2 : ℝ)) * Real.upperIncompleteGamma (1 / 2) δ)
    _ = (δ ^ (1 / 2 : ℝ) * δ ^ (-(1 / 2 : ℝ))) *
          (Real.upperIncompleteGamma (1 / 2) δ / Real.upperIncompleteGamma (1 / 2) δ) := by ring
    _ = 1 := by rw [hpow, div_self hgamma.ne', mul_one]

/-- Product factorization of the latent-scale prior density
$\pi(t \mid \lambda_1, \lambda_2) = \prod_{j=1}^p \pi(t_j \mid \lambda_1, \lambda_2)$. -/
def truncGammaLatentPrior {p : ℕ} (lam1 lam2 : ℝ) (t : Fin p → ℝ) : ℝ :=
  ∏ j : Fin p, truncGammaLatentPrior1D lam1 lam2 (t j)

theorem truncGammaLatentPrior_def {p : ℕ} (lam1 lam2 : ℝ) (t : Fin p → ℝ) :
    truncGammaLatentPrior lam1 lam2 t = ∏ j : Fin p, truncGammaLatentPrior1D lam1 lam2 (t j) := rfl

/-- Nonnegativity of `truncGammaLatentPrior`. -/
theorem truncGammaLatentPrior_nonneg {p : ℕ} {lam1 lam2 : ℝ} (hlam1 : 0 < lam1) (hlam2 : 0 < lam2)
    (t : Fin p → ℝ) : 0 ≤ truncGammaLatentPrior lam1 lam2 t :=
  Finset.prod_nonneg fun j _ ↦ truncGammaLatentPrior1D_nonneg hlam1 hlam2 (t j)

/-- Measurability of `truncGammaLatentPrior`. -/
theorem measurable_truncGammaLatentPrior {p : ℕ} (lam1 lam2 : ℝ) :
    Measurable (truncGammaLatentPrior (p := p) lam1 lam2) := by
  unfold truncGammaLatentPrior
  exact Finset.measurable_prod _ fun j _ ↦
    (measurable_truncGammaLatentPrior1D lam1 lam2).comp (measurable_pi_apply j)

/-- Integrability of `truncGammaLatentPrior1D lam1 lam2` for `0 < lam1` and `0 < lam2`. -/
theorem integrable_truncGammaLatentPrior1D {lam1 lam2 : ℝ} (hlam1 : 0 < lam1)
    (hlam2 : 0 < lam2) : Integrable (truncGammaLatentPrior1D lam1 lam2) := by
  set δ : ℝ := lam1 ^ 2 / (4 * lam2)
  have hδ : 0 < δ := by positivity
  have hrew : truncGammaLatentPrior1D lam1 lam2 =
      (Ioi (1 : ℝ)).indicator (fun t_j : ℝ ↦
        (δ ^ (1 / 2 : ℝ) / Real.upperIncompleteGamma (1 / 2) δ) *
          (t_j ^ ((1 / 2 : ℝ) - 1) * Real.exp (-(δ * t_j)))) := by
    ext t_j; rw [truncGammaLatentPrior1D_def, indicator_apply]
    by_cases ht : 1 < t_j
    · have hmem : t_j ∈ Ioi (1 : ℝ) := ht
      simp only [ht, hmem, ↓reduceIte]
      rw [show -(1 / 2 : ℝ) = (1 / 2 : ℝ) - 1 by norm_num,
        show -δ * t_j = -(δ * t_j) by ring]
      ring
    · have hmem : t_j ∉ Ioi (1 : ℝ) := ht
      simp only [ht, hmem, ↓reduceIte]
  rw [hrew, integrable_indicator_iff measurableSet_Ioi]
  exact (Real.integrableOn_rpow_mul_exp_neg_mul_Ioi_of_pos
    (by norm_num : (0 : ℝ) < 1 / 2) hδ zero_le_one).const_mul _

/-- Unit normalization $\int_{\mathbb{R}^p} \pi(t \mid \lambda_1, \lambda_2)\,dt = 1$. -/
theorem integral_truncGammaLatentPrior_eq_one {p : ℕ} {lam1 lam2 : ℝ} (hlam1 : 0 < lam1)
    (hlam2 : 0 < lam2) :
    ∫ t : Fin p → ℝ, truncGammaLatentPrior lam1 lam2 t = 1 := by
  simp_rw [truncGammaLatentPrior_def]
  rw [integral_fintype_prod_volume_eq_prod (fun _ : Fin p ↦ truncGammaLatentPrior1D lam1 lam2)]
  simp [integral_truncGammaLatentPrior1D_eq_one hlam1 hlam2]

/-- Unnormalized conditional latent-scale weight in $t_j \in (1, \infty)$ given $\theta_j$
(eqs. `\eqref{eq:theta_given_t}`–`\eqref{eq:gig_update}`). -/
def condLatentWeight1D (lam1 lam2 θ_j t_j : ℝ) : ℝ :=
  if 1 < t_j then
    (t_j - 1) ^ (-(1 / 2 : ℝ)) *
      Real.exp (-((lam2 * t_j / (t_j - 1)) * θ_j ^ 2) - (lam1 ^ 2 / (4 * lam2)) * t_j)
  else 0

theorem condLatentWeight1D_def (lam1 lam2 θ_j t_j : ℝ) :
    condLatentWeight1D lam1 lam2 θ_j t_j =
      if 1 < t_j then
        (t_j - 1) ^ (-(1 / 2 : ℝ)) *
          Real.exp (-((lam2 * t_j / (t_j - 1)) * θ_j ^ 2) - (lam1 ^ 2 / (4 * lam2)) * t_j)
      else 0 := rfl

/-- Nonnegativity of `condLatentWeight1D`. -/
theorem condLatentWeight1D_nonneg (lam1 lam2 θ_j t_j : ℝ) :
    0 ≤ condLatentWeight1D lam1 lam2 θ_j t_j := by
  rw [condLatentWeight1D_def]; split_ifs with ht
  · have hsub : 0 < t_j - 1 := sub_pos.mpr ht
    positivity
  · exact le_rfl

/-- Joint measurability of `condLatentWeight1D lam1 lam2` in `(θ_j, t_j)`. -/
theorem measurable_condLatentWeight1D (lam1 lam2 : ℝ) :
    Measurable (Function.uncurry (condLatentWeight1D lam1 lam2)) := by
  change Measurable fun p : ℝ × ℝ ↦
    if 1 < p.2 then
      (p.2 - 1) ^ (-(1 / 2 : ℝ)) *
        Real.exp (-((lam2 * p.2 / (p.2 - 1)) * p.1 ^ 2) - (lam1 ^ 2 / (4 * lam2)) * p.2)
    else 0
  exact Measurable.ite (measurableSet_lt measurable_const measurable_snd) (by fun_prop)
    measurable_const

/-- Exact 1D hierarchical prior factorization
$\pi(\theta_j \mid t_j, \lambda_2)\,\pi(t_j \mid \lambda_1, \lambda_2) =
\frac{\lambda_1}{2\sqrt{\pi}\,\Gamma_U(1/2, \delta)}\,w_{\mathrm{lat}}(\theta_j, t_j)$
for all $t_j, \theta_j \in \mathbb{R}$. -/
theorem condGaussPrior1D_mul_truncGammaLatentPrior1D {lam1 lam2 : ℝ} (hlam1 : 0 < lam1)
    (hlam2 : 0 < lam2) (t_j θ_j : ℝ) :
    condGaussPrior1D lam2 t_j θ_j * truncGammaLatentPrior1D lam1 lam2 t_j =
      (lam1 / (2 * Real.sqrt Real.pi *
        Real.upperIncompleteGamma (1 / 2) (lam1 ^ 2 / (4 * lam2)))) *
        condLatentWeight1D lam1 lam2 θ_j t_j := by
  rw [condGaussPrior1D_def, truncGammaLatentPrior1D_def, condLatentWeight1D_def]
  split_ifs with ht
  · have ht0 : 0 < t_j := by linarith
    have hsub : 0 < t_j - 1 := sub_pos.mpr ht
    have hpi : 0 < Real.pi := Real.pi_pos
    have hgamma : 0 < Real.upperIncompleteGamma (1 / 2) (lam1 ^ 2 / (4 * lam2)) :=
      Real.upperIncompleteGamma_pos_of_pos_right (by positivity)
    have hdelta_sqrt : (lam1 ^ 2 / (4 * lam2)) ^ (1 / 2 : ℝ) = lam1 / (2 * Real.sqrt lam2) := by
      rw [← Real.sqrt_eq_rpow, Real.sqrt_div (sq_nonneg lam1), Real.sqrt_sq hlam1.le,
        Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4),
        show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    have ht_rpow : t_j ^ (-(1 / 2 : ℝ)) = (Real.sqrt t_j)⁻¹ := by
      rw [Real.rpow_neg ht0.le, ← Real.sqrt_eq_rpow]
    have hsub_rpow : (t_j - 1) ^ (-(1 / 2 : ℝ)) = (Real.sqrt (t_j - 1))⁻¹ := by
      rw [Real.rpow_neg hsub.le, ← Real.sqrt_eq_rpow]
    have hgauss_sqrt :
        Real.sqrt ((t_j * lam2) / (Real.pi * (t_j - 1))) =
          (Real.sqrt t_j * Real.sqrt lam2) / (Real.sqrt Real.pi * Real.sqrt (t_j - 1)) := by
      rw [Real.sqrt_div (by positivity), Real.sqrt_mul ht0.le, Real.sqrt_mul hpi.le]
    have hexp_mul :
        Real.exp (-((t_j * lam2) / (t_j - 1)) * θ_j ^ 2) *
          Real.exp (-(lam1 ^ 2 / (4 * lam2)) * t_j) =
        Real.exp (-((lam2 * t_j / (t_j - 1)) * θ_j ^ 2) - (lam1 ^ 2 / (4 * lam2)) * t_j) := by
      rw [← Real.exp_add]; congr 1; ring
    have hst : 0 < Real.sqrt t_j := Real.sqrt_pos.mpr ht0
    have hsl : 0 < Real.sqrt lam2 := Real.sqrt_pos.mpr hlam2
    have hsp : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr hpi
    have hss : 0 < Real.sqrt (t_j - 1) := Real.sqrt_pos.mpr hsub
    calc (Real.sqrt ((t_j * lam2) / (Real.pi * (t_j - 1))) *
            Real.exp (-((t_j * lam2) / (t_j - 1)) * θ_j ^ 2)) *
          (((lam1 ^ 2 / (4 * lam2)) ^ (1 / 2 : ℝ) /
              Real.upperIncompleteGamma (1 / 2) (lam1 ^ 2 / (4 * lam2))) *
            t_j ^ (-(1 / 2 : ℝ)) * Real.exp (-(lam1 ^ 2 / (4 * lam2)) * t_j))
      _ = (Real.sqrt ((t_j * lam2) / (Real.pi * (t_j - 1))) *
            ((lam1 ^ 2 / (4 * lam2)) ^ (1 / 2 : ℝ) /
              Real.upperIncompleteGamma (1 / 2) (lam1 ^ 2 / (4 * lam2))) *
            t_j ^ (-(1 / 2 : ℝ))) *
          (Real.exp (-((t_j * lam2) / (t_j - 1)) * θ_j ^ 2) *
            Real.exp (-(lam1 ^ 2 / (4 * lam2)) * t_j)) := by ring
      _ = ((lam1 / (2 * Real.sqrt Real.pi *
              Real.upperIncompleteGamma (1 / 2) (lam1 ^ 2 / (4 * lam2)))) *
            (t_j - 1) ^ (-(1 / 2 : ℝ))) *
          Real.exp (-((lam2 * t_j / (t_j - 1)) * θ_j ^ 2) - (lam1 ^ 2 / (4 * lam2)) * t_j) := by
          rw [hgauss_sqrt, hdelta_sqrt, ht_rpow, hsub_rpow, hexp_mul]
          congr 1; field_simp [hst.ne', hsl.ne', hsp.ne', hss.ne', hgamma.ne']
      _ = _ := by ring
  · simp

private lemma integrableOn_shifted_gamma_Ioi {δ : ℝ} (hδ : 0 < δ) :
    IntegrableOn (fun t : ℝ ↦ (t - 1) ^ (-(1 / 2 : ℝ)) * Real.exp (-δ * t)) (Ioi 1) := by
  let f : ℝ → ℝ := fun u ↦ 1 + u / δ
  let f' : ℝ → ℝ := fun _ ↦ 1 / δ
  have hf' : ∀ u ∈ Ioi (0 : ℝ), HasDerivWithinAt f (f' u) (Ioi 0) u := fun u _ ↦ by
    have hd : HasDerivAt (fun x : ℝ ↦ x / δ) (1 / δ) u := by
      simpa using (hasDerivAt_id u).div_const δ
    simpa [f, f'] using (hd.const_add 1).hasDerivWithinAt
  have hf_inj : InjOn f (Ioi 0) := fun u _ v _ huv ↦ by
    dsimp only [f] at huv
    exact div_left_inj₀ hδ.ne' |>.mp (by linarith)
  have hf_img : f '' Ioi 0 = Ioi 1 := by
    ext t; simp only [mem_image, mem_Ioi]
    refine ⟨?_, fun ht ↦ ⟨δ * (t - 1), mul_pos hδ (sub_pos.mpr ht), ?_⟩⟩
    · rintro ⟨u, hu, rfl⟩; dsimp only [f]; linarith [div_pos hu hδ]
    · dsimp only [f]; field_simp [hδ.ne']; ring
  let g : ℝ → ℝ := fun t ↦ (t - 1) ^ (-(1 / 2 : ℝ)) * Real.exp (-δ * t)
  rw [← hf_img, integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi hf' hf_inj g]
  have hgam : IntegrableOn (fun u : ℝ ↦
      (δ ^ (-(1 / 2 : ℝ)) * Real.exp (-δ)) * (Real.exp (-u) * u ^ ((1 / 2 : ℝ) - 1))) (Ioi 0) :=
    (Real.GammaIntegral_convergent (by norm_num : (0 : ℝ) < 1 / 2)).const_mul _
  refine hgam.congr_fun (fun u (hu : 0 < u) ↦ ?_) measurableSet_Ioi
  rw [smul_eq_mul, abs_of_pos (by positivity : 0 < f' u)]
  dsimp only [f', g, f]
  have hsub : 1 + u / δ - 1 = u / δ := by ring
  have hexp : -δ * (1 + u / δ) = -δ + -u := by field_simp [hδ.ne']; ring
  have hpow : (u / δ) ^ (-(1 / 2 : ℝ)) = u ^ ((1 / 2 : ℝ) - 1) * δ ^ (1 / 2 : ℝ) := by
    rw [Real.div_rpow hu.le hδ.le, div_eq_mul_inv, Real.rpow_neg hδ.le, inv_inv,
      show -(1 / 2 : ℝ) = (1 / 2 : ℝ) - 1 by norm_num]
  have hδ_pow : δ ^ (-(1 / 2 : ℝ)) = δ ^ (1 / 2 : ℝ) * δ⁻¹ := by
    have : -(1 / 2 : ℝ) = (1 / 2 : ℝ) + (-1) := by norm_num
    rw [this, Real.rpow_add hδ, Real.rpow_neg_one]
  rw [hsub, hexp, Real.exp_add, hpow, hδ_pow]; ring

/-- Integrability of `condLatentWeight1D lam1 lam2 θ_j` on `ℝ` for every `θ_j : ℝ`. -/
theorem integrable_condLatentWeight1D {lam1 lam2 : ℝ} (hlam1 : 0 < lam1) (hlam2 : 0 < lam2)
    (θ_j : ℝ) : Integrable (condLatentWeight1D lam1 lam2 θ_j) := by
  rw [← integrableOn_univ, ← Iic_union_Ioi (a := (1 : ℝ))]
  refine IntegrableOn.union ?_ ?_
  · refine (integrableOn_zero (μ := volume) (s := Iic 1)).congr_fun
      (fun t ht ↦ ?_) measurableSet_Iic
    have hnot : ¬ (1 < t) := not_lt.mpr (mem_Iic.mp ht)
    simp [condLatentWeight1D_def, hnot]
  · refine (integrableOn_shifted_gamma_Ioi (by positivity : 0 < lam1 ^ 2 / (4 * lam2))).mono'
      ((measurable_condLatentWeight1D lam1 lam2).of_uncurry_left.aestronglyMeasurable.restrict) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht1 : 1 < t := mem_Ioi.mp ht
    rw [Real.norm_of_nonneg (condLatentWeight1D_nonneg lam1 lam2 θ_j t),
      condLatentWeight1D_def]
    simp only [ht1, ↓reduceIte]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_)
      (Real.rpow_nonneg (sub_pos.mpr ht1).le _)
    have hquad : 0 ≤ (lam2 * t / (t - 1)) * θ_j ^ 2 := by
      have : 0 < t := by linarith
      have : 0 < t - 1 := sub_pos.mpr ht1
      positivity
    linarith

/-- Closed-form integral of `condLatentWeight1D lam1 lam2 θ_j` over `ℝ` via Theorem 2
(`elasticNetPrior1D_eq_latent_integral`). -/
theorem integral_condLatentWeight1D {lam1 lam2 : ℝ} (hlam1 : 0 < lam1) (hlam2 : 0 < lam2)
    (θ_j : ℝ) :
    ∫ t_j : ℝ, condLatentWeight1D lam1 lam2 θ_j t_j =
      ((2 * Real.sqrt Real.pi *
        Real.upperIncompleteGamma (1 / 2) (lam1 ^ 2 / (4 * lam2))) / lam1) *
        elasticNetPrior1D lam1 lam2 θ_j := by
  have hrew : condLatentWeight1D lam1 lam2 θ_j =
      (Ioi (1 : ℝ)).indicator (fun t_j : ℝ ↦ (t_j - 1) ^ (-(1 / 2 : ℝ)) *
        Real.exp (-((lam2 * t_j / (t_j - 1)) * θ_j ^ 2) - (lam1 ^ 2 / (4 * lam2)) * t_j)) := by
    ext t_j; rw [condLatentWeight1D_def, indicator_apply]; rfl
  rw [hrew, integral_indicator measurableSet_Ioi, elasticNetPrior1D_eq_latent_integral hlam1 hlam2]
  set D : ℝ := 2 * Real.sqrt Real.pi * Real.upperIncompleteGamma (1 / 2) (lam1 ^ 2 / (4 * lam2))
  set J : ℝ := ∫ t in Ioi (1 : ℝ), (t - 1) ^ (-(1 / 2 : ℝ)) *
    Real.exp (-((lam2 * t / (t - 1)) * θ_j ^ 2) - (lam1 ^ 2 / (4 * lam2)) * t)
  have hD : 0 < D := mul_pos (mul_pos two_pos (Real.sqrt_pos.mpr Real.pi_pos))
    (Real.upperIncompleteGamma_pos_of_pos_right (by positivity))
  field_simp [hlam1.ne', hD.ne']

/-- Exact closed-form normalizing constant of `condLatentWeight1D lam1 lam2 θ_j`. -/
def condLatentNorm1D (lam1 lam2 θ_j : ℝ) : ℝ :=
  ((2 * Real.sqrt Real.pi *
    Real.upperIncompleteGamma (1 / 2) (lam1 ^ 2 / (4 * lam2))) / lam1) *
    elasticNetPrior1D lam1 lam2 θ_j

theorem condLatentNorm1D_def (lam1 lam2 θ_j : ℝ) :
    condLatentNorm1D lam1 lam2 θ_j =
      ((2 * Real.sqrt Real.pi *
        Real.upperIncompleteGamma (1 / 2) (lam1 ^ 2 / (4 * lam2))) / lam1) *
        elasticNetPrior1D lam1 lam2 θ_j := rfl

/-- Strict positivity of `condLatentNorm1D lam1 lam2 θ_j`. -/
theorem condLatentNorm1D_pos {lam1 lam2 : ℝ} (hlam1 : 0 < lam1) (hlam2 : 0 < lam2) (θ_j : ℝ) :
    0 < condLatentNorm1D lam1 lam2 θ_j := by
  rw [condLatentNorm1D_def]
  have hpi : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have hgamma : 0 < Real.upperIncompleteGamma (1 / 2) (lam1 ^ 2 / (4 * lam2)) :=
    Real.upperIncompleteGamma_pos_of_pos_right (by positivity)
  exact mul_pos (by positivity) (elasticNetPrior1D_pos hlam1 hlam2 θ_j)

/-- Normalized 1D conditional latent-scale density $\pi(t_j \mid \theta_j, \lambda_1, \lambda_2)$
(eq. `\eqref{eq:gig_update}`, Algorithm 1 lines 12–13). -/
def condLatentScaleDensity1D (lam1 lam2 θ_j t_j : ℝ) : ℝ :=
  condLatentWeight1D lam1 lam2 θ_j t_j / condLatentNorm1D lam1 lam2 θ_j

theorem condLatentScaleDensity1D_def (lam1 lam2 θ_j t_j : ℝ) :
    condLatentScaleDensity1D lam1 lam2 θ_j t_j =
      condLatentWeight1D lam1 lam2 θ_j t_j / condLatentNorm1D lam1 lam2 θ_j := rfl

/-- Nonnegativity of `condLatentScaleDensity1D`. -/
theorem condLatentScaleDensity1D_nonneg {lam1 lam2 : ℝ} (hlam1 : 0 < lam1) (hlam2 : 0 < lam2)
    (θ_j t_j : ℝ) : 0 ≤ condLatentScaleDensity1D lam1 lam2 θ_j t_j :=
  div_nonneg (condLatentWeight1D_nonneg lam1 lam2 θ_j t_j)
    (condLatentNorm1D_pos hlam1 hlam2 θ_j).le

/-- Joint measurability of `condLatentScaleDensity1D lam1 lam2`. -/
theorem measurable_condLatentScaleDensity1D (lam1 lam2 : ℝ) :
    Measurable (Function.uncurry (condLatentScaleDensity1D lam1 lam2)) := by
  unfold Function.uncurry condLatentScaleDensity1D condLatentNorm1D
  refine (measurable_condLatentWeight1D lam1 lam2).div ?_
  exact measurable_const.mul
    ((continuous_elasticNetPrior1D lam1 lam2).measurable.comp measurable_fst)

/-- Integrability of `condLatentScaleDensity1D lam1 lam2 θ_j`. -/
theorem integrable_condLatentScaleDensity1D {lam1 lam2 : ℝ} (hlam1 : 0 < lam1) (hlam2 : 0 < lam2)
    (θ_j : ℝ) : Integrable (condLatentScaleDensity1D lam1 lam2 θ_j) :=
  (integrable_condLatentWeight1D hlam1 hlam2 θ_j).div_const _

/-- Unit normalization
$\int_{-\infty}^\infty \pi(t_j \mid \theta_j, \lambda_1, \lambda_2)\,dt_j = 1$. -/
theorem integral_condLatentScaleDensity1D_eq_one {lam1 lam2 : ℝ} (hlam1 : 0 < lam1)
    (hlam2 : 0 < lam2) (θ_j : ℝ) :
    ∫ t_j : ℝ, condLatentScaleDensity1D lam1 lam2 θ_j t_j = 1 := by
  simp_rw [condLatentScaleDensity1D_def]
  rw [integral_div, integral_condLatentWeight1D hlam1 hlam2 θ_j, ← condLatentNorm1D_def]
  exact div_self (condLatentNorm1D_pos hlam1 hlam2 θ_j).ne'

/-- Exact identification of the shifted conditional latent-scale density at $t_j = 1 + u_j$
($u_j > 0$, $\theta_j \neq 0$) with
`ProbabilityTheory.gigPDFReal (1 / 2) (lam1 ^ 2 / (2 * lam2)) (2 * lam2 * θ_j ^ 2) u_j`
(eq. `\eqref{eq:gig_update}`, Algorithm 1 line 12). -/
theorem condLatentScaleDensity1D_one_add_eq_gigPDFReal {lam1 lam2 : ℝ} (hlam1 : 0 < lam1)
    (hlam2 : 0 < lam2) {θ_j : ℝ} (hθ : θ_j ≠ 0) {u : ℝ} (hu : 0 < u) :
    condLatentScaleDensity1D lam1 lam2 θ_j (1 + u) =
      ProbabilityTheory.gigPDFReal (1 / 2) (lam1 ^ 2 / (2 * lam2))
        (2 * lam2 * θ_j ^ 2) u := by
  have h1u : 1 < 1 + u := by linarith
  have hpt : ∀ v : ℝ, (1 + v - 1) ^ (-(1 / 2 : ℝ)) *
      Real.exp (-((lam2 * (1 + v) / (1 + v - 1)) * θ_j ^ 2) -
        (lam1 ^ 2 / (4 * lam2)) * (1 + v)) =
      v ^ (-(1 / 2 : ℝ)) *
        Real.exp (-((lam2 * (1 + v) / v) * (θ_j - 0) ^ 2) -
          (lam1 ^ 2 / (4 * lam2)) * (1 + v)) := fun v ↦ by
    rw [show 1 + v - 1 = v by ring, sub_zero]
  have hnum : condLatentWeight1D lam1 lam2 θ_j (1 + u) =
      u ^ (-(1 / 2 : ℝ)) *
        Real.exp (-((lam2 * (1 + u) / u) * (θ_j - 0) ^ 2) -
          (lam1 ^ 2 / (4 * lam2)) * (1 + u)) := by
    rw [condLatentWeight1D_def]; simp only [h1u, ↓reduceIte]; exact hpt u
  have hden : condLatentNorm1D lam1 lam2 θ_j =
      ∫ v in Ioi (0 : ℝ), v ^ (-(1 / 2 : ℝ)) *
        Real.exp (-((lam2 * (1 + v) / v) * (θ_j - 0) ^ 2) -
          (lam1 ^ 2 / (4 * lam2)) * (1 + v)) := by
    rw [condLatentNorm1D_def, ← integral_condLatentWeight1D hlam1 hlam2 θ_j]
    let f : ℝ → ℝ := fun v ↦ 1 + v
    have hf' : ∀ v ∈ Ioi (0 : ℝ), HasDerivWithinAt f 1 (Ioi 0) v := fun v _ ↦ by
      simpa [f] using ((hasDerivAt_id v).const_add 1).hasDerivWithinAt
    have hf_inj : InjOn f (Ioi 0) := fun v₁ _ v₂ _ huv ↦ by dsimp only [f] at huv; linarith
    have hf_img : f '' Ioi 0 = Ioi 1 := by
      ext t; simp only [mem_image, mem_Ioi]
      exact ⟨fun ⟨v, hv, hvt⟩ ↦ hvt ▸ by linarith, fun ht ↦ ⟨t - 1, sub_pos.mpr ht, by ring⟩⟩
    have hrew : condLatentWeight1D lam1 lam2 θ_j =
        (Ioi (1 : ℝ)).indicator (fun t : ℝ ↦ (t - 1) ^ (-(1 / 2 : ℝ)) *
          Real.exp (-((lam2 * t / (t - 1)) * θ_j ^ 2) - (lam1 ^ 2 / (4 * lam2)) * t)) := by
      ext t; rw [condLatentWeight1D_def, indicator_apply]; rfl
    rw [hrew, integral_indicator measurableSet_Ioi, ← hf_img,
      integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hf' hf_inj]
    refine setIntegral_congr_fun measurableSet_Ioi fun v _ ↦ ?_
    rw [abs_one, one_smul]; exact hpt v
  have hgig := latentScaleGIG_div_integral_eq_gigPDFReal hlam1 hlam2 (μj := 0) hθ hu
  rw [condLatentScaleDensity1D_def, hnum, hden, hgig]
  simp only [sub_zero]

/-- Joint $p$-dimensional conditional latent-scale density
$\pi(t \mid \theta, \lambda_1, \lambda_2) =
\prod_{j=1}^p \pi(t_j \mid \theta_j, \lambda_1, \lambda_2)$. -/
def condLatentScaleDensity {p : ℕ} (lam1 lam2 : ℝ) (θ t : Fin p → ℝ) : ℝ :=
  ∏ j : Fin p, condLatentScaleDensity1D lam1 lam2 (θ j) (t j)

theorem condLatentScaleDensity_def {p : ℕ} (lam1 lam2 : ℝ) (θ t : Fin p → ℝ) :
    condLatentScaleDensity lam1 lam2 θ t =
       ∏ j : Fin p, condLatentScaleDensity1D lam1 lam2 (θ j) (t j) := rfl

/-- Nonnegativity of `condLatentScaleDensity`. -/
theorem condLatentScaleDensity_nonneg {p : ℕ} {lam1 lam2 : ℝ} (hlam1 : 0 < lam1) (hlam2 : 0 < lam2)
    (θ t : Fin p → ℝ) : 0 ≤ condLatentScaleDensity lam1 lam2 θ t :=
  Finset.prod_nonneg fun j _ ↦ condLatentScaleDensity1D_nonneg hlam1 hlam2 (θ j) (t j)

/-- Joint measurability of `condLatentScaleDensity lam1 lam2`. -/
theorem measurable_condLatentScaleDensity {p : ℕ} (lam1 lam2 : ℝ) :
    Measurable (Function.uncurry (condLatentScaleDensity (p := p) lam1 lam2)) := by
  change Measurable fun a : (Fin p → ℝ) × (Fin p → ℝ) ↦
    ∏ j : Fin p, condLatentScaleDensity1D lam1 lam2 (a.1 j) (a.2 j)
  refine Finset.measurable_prod Finset.univ fun j _ ↦ ?_
  have hg : Measurable (fun a : (Fin p → ℝ) × (Fin p → ℝ) ↦ (a.1 j, a.2 j)) := by fun_prop
  exact (measurable_condLatentScaleDensity1D lam1 lam2).comp hg

/-- Integrability of `condLatentScaleDensity lam1 lam2 θ`. -/
theorem integrable_condLatentScaleDensity {p : ℕ} {lam1 lam2 : ℝ} (hlam1 : 0 < lam1)
    (hlam2 : 0 < lam2) (θ : Fin p → ℝ) : Integrable (condLatentScaleDensity lam1 lam2 θ) :=
  Integrable.fintype_prod fun j : Fin p ↦ integrable_condLatentScaleDensity1D hlam1 hlam2 (θ j)

/-- Unit normalization $\int_{\mathbb{R}^p} \pi(t \mid \theta, \lambda_1, \lambda_2)\,dt = 1$. -/
theorem integral_condLatentScaleDensity_eq_one {p : ℕ} {lam1 lam2 : ℝ} (hlam1 : 0 < lam1)
    (hlam2 : 0 < lam2) (θ : Fin p → ℝ) :
    ∫ t : Fin p → ℝ, condLatentScaleDensity lam1 lam2 θ t = 1 := by
  simp_rw [condLatentScaleDensity_def]
  rw [integral_fintype_prod_volume_eq_prod
    (fun j : Fin p ↦ condLatentScaleDensity1D lam1 lam2 (θ j))]
  simp [integral_condLatentScaleDensity1D_eq_one hlam1 hlam2]

/-- Joint product factorization
$\pi(\theta \mid t, \lambda_2)\,\pi(t \mid \lambda_1, \lambda_2) =
\pi(\theta \mid \lambda_1, \lambda_2)\,\pi(t \mid \theta, \lambda_1, \lambda_2)$. -/
theorem condGaussPrior_mul_truncGammaLatentPrior_eq {p : ℕ} {lam1 lam2 : ℝ}
    (hlam1 : 0 < lam1) (hlam2 : 0 < lam2) (t θ : Fin p → ℝ) :
    condGaussPrior lam2 t θ * truncGammaLatentPrior lam1 lam2 t =
      elasticNetPrior lam1 lam2 θ * condLatentScaleDensity lam1 lam2 θ t := by
  rw [condGaussPrior_def, truncGammaLatentPrior_def, ← Finset.prod_mul_distrib,
    elasticNetPrior_eq_prod, condLatentScaleDensity_def, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [condGaussPrior1D_mul_truncGammaLatentPrior1D hlam1 hlam2 (t j) (θ j),
    condLatentScaleDensity1D_def, condLatentNorm1D_def]
  have hpi : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have hgamma : 0 < Real.upperIncompleteGamma (1 / 2) (lam1 ^ 2 / (4 * lam2)) :=
    Real.upperIncompleteGamma_pos_of_pos_right (by positivity)
  have hprior := (elasticNetPrior1D_pos hlam1 hlam2 (θ j)).ne'
  field_simp [hlam1.ne', hpi.ne', hgamma.ne', hprior]

/-- Exact Stage-2 Gibbs Markov kernel updating $t_h \mid \theta_h, \lambda_1, \lambda_2$
(Algorithm 1 lines 11–13). -/
def condLatentKernel {p : ℕ} (lam1 lam2 : ℝ) : Kernel (Fin p → ℝ) (Fin p → ℝ) :=
  proposalDensityKernel volume
    (fun θ t ↦ ENNReal.ofReal (condLatentScaleDensity lam1 lam2 θ t))

theorem condLatentKernel_def {p : ℕ} (lam1 lam2 : ℝ) :
    condLatentKernel (p := p) lam1 lam2 =
      proposalDensityKernel volume
        (fun θ t ↦ ENNReal.ofReal (condLatentScaleDensity lam1 lam2 θ t)) := rfl

/-- `condLatentKernel lam1 lam2` is a Markov kernel for `0 < lam1` and `0 < lam2`. -/
theorem isMarkovKernel_condLatentKernel {p : ℕ} {lam1 lam2 : ℝ} (hlam1 : 0 < lam1)
    (hlam2 : 0 < lam2) : IsMarkovKernel (condLatentKernel (p := p) lam1 lam2) := by
  refine isMarkovKernel_proposalDensityKernel volume
    (ENNReal.measurable_ofReal.comp (measurable_condLatentScaleDensity lam1 lam2)) fun θ ↦ ?_
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_condLatentScaleDensity hlam1 hlam2 θ)
      (Eventually.of_forall (condLatentScaleDensity_nonneg hlam1 hlam2 θ)),
    integral_condLatentScaleDensity_eq_one hlam1 hlam2 θ, ENNReal.ofReal_one]

/-! ### 2. Augmented Joint Posterior Measure and Two-Way Disintegration -/

/-- Unnormalized complete-data joint density $\pi(y \mid \theta) \pi(\theta \mid t, \lambda_2)
\pi(t \mid \lambda_1, \lambda_2)$ (eq. `\eqref{eq:complete_data_density_lambda_main}`). -/
def completeDataUnnormDensity {𝒴 : Type*} [Fintype 𝒴] {p : ℕ}
    (s : 𝒴 → Fin p → ℝ) (y : 𝒴) (lam1 lam2 : ℝ) (z : ChainState p) : ℝ :=
  ergmProb s z.1 y * condGaussPrior lam2 z.2 z.1 * truncGammaLatentPrior lam1 lam2 z.2

theorem completeDataUnnormDensity_def {𝒴 : Type*} [Fintype 𝒴] {p : ℕ}
    (s : 𝒴 → Fin p → ℝ) (y : 𝒴) (lam1 lam2 : ℝ) (z : ChainState p) :
    completeDataUnnormDensity s y lam1 lam2 z =
      ergmProb s z.1 y * condGaussPrior lam2 z.2 z.1 * truncGammaLatentPrior lam1 lam2 z.2 := rfl

/-- Factorization of `completeDataUnnormDensity` into the unnormalized $\theta$-posterior times
the conditional latent-scale density. -/
theorem completeDataUnnormDensity_eq_marginal {𝒴 : Type*} [Fintype 𝒴] {p : ℕ}
    (s : 𝒴 → Fin p → ℝ) (y : 𝒴) {lam1 lam2 : ℝ} (hlam1 : 0 < lam1) (hlam2 : 0 < lam2)
    (θ t : Fin p → ℝ) :
    completeDataUnnormDensity s y lam1 lam2 (θ, t) =
      ergmUnnormPosterior s y lam1 lam2 θ * condLatentScaleDensity lam1 lam2 θ t := by
  rw [completeDataUnnormDensity_def, mul_assoc,
    condGaussPrior_mul_truncGammaLatentPrior_eq hlam1 hlam2 t θ, ← mul_assoc,
    ergmUnnormPosterior_def]

/-- Normalized complete-data posterior density
$\pi(\theta, t \mid y, \lambda_1, \lambda_2) =
\pi(y \mid \theta)\pi(\theta \mid t, \lambda_2)\pi(t \mid \lambda_1, \lambda_2) / \pi(y)$. -/
def completeDataPosteriorDensity {𝒴 : Type*} [Fintype 𝒴] {p : ℕ}
    (s : 𝒴 → Fin p → ℝ) (y : 𝒴) (lam1 lam2 : ℝ) (z : ChainState p) : ℝ :=
  completeDataUnnormDensity s y lam1 lam2 z / ergmMarginalLik s y lam1 lam2

theorem completeDataPosteriorDensity_def {𝒴 : Type*} [Fintype 𝒴] {p : ℕ}
    (s : 𝒴 → Fin p → ℝ) (y : 𝒴) (lam1 lam2 : ℝ) (z : ChainState p) :
    completeDataPosteriorDensity s y lam1 lam2 z =
      completeDataUnnormDensity s y lam1 lam2 z / ergmMarginalLik s y lam1 lam2 := rfl

/-- Factorization of `completeDataPosteriorDensity` into `ergmPosteriorDensity` times
`condLatentScaleDensity`. -/
theorem completeDataPosteriorDensity_eq_marginal {𝒴 : Type*} [Fintype 𝒴] {p : ℕ}
    (s : 𝒴 → Fin p → ℝ) (y : 𝒴) {lam1 lam2 : ℝ} (hlam1 : 0 < lam1) (hlam2 : 0 < lam2)
    (θ t : Fin p → ℝ) :
    completeDataPosteriorDensity s y lam1 lam2 (θ, t) =
      ergmPosteriorDensity s y lam1 lam2 θ * condLatentScaleDensity lam1 lam2 θ t := by
  rw [completeDataPosteriorDensity_def, completeDataUnnormDensity_eq_marginal s y hlam1 hlam2 θ t,
    ergmPosteriorDensity_def, div_mul_eq_mul_div]

/-- Single-chain augmented posterior probability measure
$\pi(\theta, t \mid y, \lambda_1, \lambda_2)$ on $\mathbb{R}^p \times \mathbb{R}^p$
(Theorem 3). -/
def ergmAugPosteriorMeasure {𝒴 : Type*} [Fintype 𝒴] {p : ℕ}
    (s : 𝒴 → Fin p → ℝ) (y : 𝒴) (lam1 lam2 : ℝ) : Measure (ChainState p) :=
  volume.withDensity (fun z ↦ ENNReal.ofReal (completeDataPosteriorDensity s y lam1 lam2 z))

theorem ergmAugPosteriorMeasure_def {𝒴 : Type*} [Fintype 𝒴] {p : ℕ}
    (s : 𝒴 → Fin p → ℝ) (y : 𝒴) (lam1 lam2 : ℝ) :
    ergmAugPosteriorMeasure s y lam1 lam2 =
      volume.withDensity
        (fun z ↦ ENNReal.ofReal (completeDataPosteriorDensity s y lam1 lam2 z)) := rfl

private lemma measurable_completeDataPosteriorDensity {𝒴 : Type*} [Fintype 𝒴] [Nonempty 𝒴]
    {p : ℕ} (s : 𝒴 → Fin p → ℝ) (y : 𝒴) (lam1 lam2 : ℝ) :
    Measurable (completeDataPosteriorDensity s y lam1 lam2) := by
  unfold completeDataPosteriorDensity completeDataUnnormDensity
  refine Measurable.div_const ?_ _
  exact (((continuous_ergmProb s y).measurable.comp measurable_fst).mul
    ((measurable_condGaussPrior lam2).comp (measurable_snd.prodMk measurable_fst))).mul
    ((measurable_truncGammaLatentPrior lam1 lam2).comp measurable_snd)

/-- Disintegration 1: `ergmAugPosteriorMeasure s y lam1 lam2` factors as the $\theta$-posterior
composed with `condLatentKernel lam1 lam2`. -/
theorem ergmAugPosteriorMeasure_eq_compProd {𝒴 : Type*} [Fintype 𝒴] [Nonempty 𝒴] {p : ℕ}
    (s : 𝒴 → Fin p → ℝ) (y : 𝒴) {lam1 lam2 : ℝ} (hlam1 : 0 < lam1) (hlam2 : 0 < lam2) :
    ergmAugPosteriorMeasure s y lam1 lam2 =
      ergmPosteriorMeasure s y lam1 lam2 ⊗ₘ condLatentKernel lam1 lam2 := by
  have : IsProbabilityMeasure (ergmPosteriorMeasure s y lam1 lam2) :=
    isProbabilityMeasure_ergmPosteriorMeasure s y hlam1 hlam2
  have : IsMarkovKernel (condLatentKernel (p := p) lam1 lam2) :=
    isMarkovKernel_condLatentKernel hlam1 hlam2
  let μ_prod := ergmPosteriorMeasure s y lam1 lam2 ⊗ₘ condLatentKernel lam1 lam2
  have : IsProbabilityMeasure μ_prod := inferInstance
  have hF : μ_prod.FiniteSpanningSetsIn
      (image2 (· ×ˢ ·) {s : Set (Fin p → ℝ) | MeasurableSet s}
        {t : Set (Fin p → ℝ) | MeasurableSet t}) :=
    ⟨fun _ ↦ univ ×ˢ univ,
      fun _ ↦ ⟨univ, by simp, univ, by simp, rfl⟩,
      fun _ ↦ measure_lt_top _ _, by ext ⟨x, y⟩; simp⟩
  refine (hF.ext generateFrom_prod.symm isPiSystem_prod ?_).symm
  rintro _ ⟨A, hA : MeasurableSet A, B, hB : MeasurableSet B, rfl⟩
  symm
  have hdens_meas : Measurable (fun z : ChainState p ↦
      ENNReal.ofReal (completeDataPosteriorDensity s y lam1 lam2 z)) :=
    ENNReal.measurable_ofReal.comp (measurable_completeDataPosteriorDensity s y lam1 lam2)
  rw [ergmAugPosteriorMeasure_def, withDensity_apply _ (hA.prod hB)]
  change (∫⁻ z in A ×ˢ B, ENNReal.ofReal (completeDataPosteriorDensity s y lam1 lam2 z)
    ∂(volume.prod volume)) = _
  rw [setLIntegral_prod _ hdens_meas.aemeasurable]
  have hm_lat : Measurable (Function.uncurry fun θ t : Fin p → ℝ ↦
      ENNReal.ofReal (condLatentScaleDensity lam1 lam2 θ t)) :=
    ENNReal.measurable_ofReal.comp (measurable_condLatentScaleDensity lam1 lam2)
  have hinner : ∀ θ : Fin p → ℝ,
      (∫⁻ t in B, ENNReal.ofReal (completeDataPosteriorDensity s y lam1 lam2 (θ, t)) ∂volume) =
        ENNReal.ofReal (ergmPosteriorDensity s y lam1 lam2 θ) *
          condLatentKernel lam1 lam2 θ B := fun θ ↦ by
    have hpt : ∀ t : Fin p → ℝ,
        ENNReal.ofReal (completeDataPosteriorDensity s y lam1 lam2 (θ, t)) =
          ENNReal.ofReal (ergmPosteriorDensity s y lam1 lam2 θ) *
            ENNReal.ofReal (condLatentScaleDensity lam1 lam2 θ t) := fun t ↦ by
      rw [completeDataPosteriorDensity_eq_marginal s y hlam1 hlam2 θ t,
        ENNReal.ofReal_mul (ergmPosteriorDensity_pos s y hlam1 hlam2 θ).le]
    rw [setLIntegral_congr_fun hB (fun t _ ↦ hpt t),
      lintegral_const_mul _ hm_lat.of_uncurry_left,
      condLatentKernel_def, proposalDensityKernel_apply volume hm_lat θ,
      withDensity_apply _ hB]
  have hm_post : Measurable (fun θ : Fin p → ℝ ↦
      ENNReal.ofReal (ergmPosteriorDensity s y lam1 lam2 θ)) :=
    ENNReal.measurable_ofReal.comp
      (((continuous_ergmProb s y).mul (continuous_elasticNetPrior lam1 lam2)).div_const _
        |>.measurable)
  rw [setLIntegral_congr_fun hA (fun θ _ ↦ hinner θ)]
  dsimp only [μ_prod]
  rw [Measure.compProd_apply_prod hA hB, ergmPosteriorMeasure_eq_withDensity s y hlam1 hlam2,
    setLIntegral_withDensity_eq_setLIntegral_mul volume hm_post
      ((condLatentKernel lam1 lam2).measurable_coe hB) hA]
  simp only [Pi.mul_apply]

/-- Propriety (`IsProbabilityMeasure`) of `ergmAugPosteriorMeasure` for `0 < lam1` and
`0 < lam2`. -/
theorem isProbabilityMeasure_ergmAugPosteriorMeasure {𝒴 : Type*} [Fintype 𝒴] [Nonempty 𝒴]
    {p : ℕ} (s : 𝒴 → Fin p → ℝ) (y : 𝒴) {lam1 lam2 : ℝ} (hlam1 : 0 < lam1) (hlam2 : 0 < lam2) :
    IsProbabilityMeasure (ergmAugPosteriorMeasure s y lam1 lam2) := by
  have : IsProbabilityMeasure (ergmPosteriorMeasure s y lam1 lam2) :=
    isProbabilityMeasure_ergmPosteriorMeasure s y hlam1 hlam2
  have : IsMarkovKernel (condLatentKernel (p := p) lam1 lam2) :=
    isMarkovKernel_condLatentKernel hlam1 hlam2
  exact ⟨by rw [ergmAugPosteriorMeasure_eq_compProd s y hlam1 hlam2]; exact measure_univ⟩

/-- Conditional normalizing constant $Z_\theta(t) = \int \pi(y \mid \theta)
\pi(\theta \mid t, \lambda_2)\,d\theta \in (0, 1]$ given $t \in \mathbb{R}^p$. -/
def condThetaNorm {𝒴 : Type*} [Fintype 𝒴] {p : ℕ}
    (s : 𝒴 → Fin p → ℝ) (y : 𝒴) (lam2 : ℝ) (t : Fin p → ℝ) : ℝ :=
  ∫ θ : Fin p → ℝ, ergmProb s θ y * condGaussPrior lam2 t θ

theorem condThetaNorm_def {𝒴 : Type*} [Fintype 𝒴] {p : ℕ}
    (s : 𝒴 → Fin p → ℝ) (y : 𝒴) (lam2 : ℝ) (t : Fin p → ℝ) :
    condThetaNorm s y lam2 t = ∫ θ : Fin p → ℝ, ergmProb s θ y * condGaussPrior lam2 t θ := rfl

/-- Integrability of `θ ↦ ergmProb s θ y * condGaussPrior lam2 t θ`. -/
theorem integrable_ergmProb_mul_condGaussPrior {𝒴 : Type*} [Fintype 𝒴] [Nonempty 𝒴] {p : ℕ}
    (s : 𝒴 → Fin p → ℝ) (y : 𝒴) {lam2 : ℝ} (hlam2 : 0 < lam2) (t : Fin p → ℝ) :
    Integrable (fun θ : Fin p → ℝ ↦ ergmProb s θ y * condGaussPrior lam2 t θ) := by
  refine (integrable_condGaussPrior hlam2 t).mono'
    ((continuous_ergmProb s y).mul (continuous_condGaussPrior lam2 t)).aestronglyMeasurable ?_
  filter_upwards with θ
  rw [Real.norm_of_nonneg (mul_nonneg (ergmProb_pos s θ y).le (condGaussPrior_pos hlam2 t θ).le)]
  exact mul_le_of_le_one_left (condGaussPrior_pos hlam2 t θ).le (ergmProb_le_one s θ y)

/-- Strict positivity of `condThetaNorm s y lam2 t` for `0 < lam2`. -/
theorem condThetaNorm_pos {𝒴 : Type*} [Fintype 𝒴] [Nonempty 𝒴] {p : ℕ}
    (s : 𝒴 → Fin p → ℝ) (y : 𝒴) {lam2 : ℝ} (hlam2 : 0 < lam2) (t : Fin p → ℝ) :
    0 < condThetaNorm s y lam2 t := by
  rw [condThetaNorm_def]
  exact integral_pos_of_integrable_nonneg_ne_zero
    ((continuous_ergmProb s y).mul (continuous_condGaussPrior lam2 t))
    (integrable_ergmProb_mul_condGaussPrior s y hlam2 t)
    (fun θ ↦ mul_nonneg (ergmProb_pos s θ y).le (condGaussPrior_pos hlam2 t θ).le)
    (mul_pos (ergmProb_pos s 0 y) (condGaussPrior_pos hlam2 t 0)).ne'

/-- Measurability of `condThetaNorm s y lam2`. -/
theorem measurable_condThetaNorm {𝒴 : Type*} [Fintype 𝒴] [Nonempty 𝒴] {p : ℕ}
    (s : 𝒴 → Fin p → ℝ) (y : 𝒴) (lam2 : ℝ) :
    Measurable (condThetaNorm s y lam2) := by
  unfold condThetaNorm
  have hm : Measurable (fun q : (Fin p → ℝ) × (Fin p → ℝ) ↦
      ergmProb s q.2 y * condGaussPrior lam2 q.1 q.2) :=
    ((continuous_ergmProb s y).measurable.comp measurable_snd).mul
      ((measurable_condGaussPrior lam2).comp (measurable_fst.prodMk measurable_snd))
  exact hm.stronglyMeasurable.integral_prod_right'.measurable

/-- Exact conditional posterior Markov kernel $\pi(\theta \mid t, y, \lambda_2)$ given $t$. -/
def condThetaPosteriorKernel {𝒴 : Type*} [Fintype 𝒴] {p : ℕ}
    (s : 𝒴 → Fin p → ℝ) (y : 𝒴) (lam2 : ℝ) : Kernel (Fin p → ℝ) (Fin p → ℝ) :=
  proposalDensityKernel volume (fun t θ ↦
    ENNReal.ofReal ((ergmProb s θ y * condGaussPrior lam2 t θ) / condThetaNorm s y lam2 t))

theorem condThetaPosteriorKernel_def {𝒴 : Type*} [Fintype 𝒴] {p : ℕ}
    (s : 𝒴 → Fin p → ℝ) (y : 𝒴) (lam2 : ℝ) :
    condThetaPosteriorKernel s y lam2 =
      proposalDensityKernel volume (fun t θ ↦
        ENNReal.ofReal ((ergmProb s θ y * condGaussPrior lam2 t θ) /
          condThetaNorm s y lam2 t)) := rfl

/-- `condThetaPosteriorKernel s y lam2` is a Markov kernel for `0 < lam2`. -/
theorem isMarkovKernel_condThetaPosteriorKernel {𝒴 : Type*} [Fintype 𝒴] [Nonempty 𝒴] {p : ℕ}
    (s : 𝒴 → Fin p → ℝ) (y : 𝒴) {lam2 : ℝ} (hlam2 : 0 < lam2) :
    IsMarkovKernel (condThetaPosteriorKernel s y lam2) := by
  rw [condThetaPosteriorKernel_def]
  have hm : Measurable (Function.uncurry fun t θ : Fin p → ℝ ↦
      ENNReal.ofReal ((ergmProb s θ y * condGaussPrior lam2 t θ) / condThetaNorm s y lam2 t)) := by
    refine ENNReal.measurable_ofReal.comp (Measurable.div ?_
      ((measurable_condThetaNorm s y lam2).comp measurable_fst))
    exact ((continuous_ergmProb s y).measurable.comp measurable_snd).mul
      (measurable_condGaussPrior lam2)
  refine isMarkovKernel_proposalDensityKernel volume hm fun t ↦ ?_
  have hint := (integrable_ergmProb_mul_condGaussPrior s y hlam2 t).div_const
    (condThetaNorm s y lam2 t)
  have hnn : ∀ θ : Fin p → ℝ,
      0 ≤ (ergmProb s θ y * condGaussPrior lam2 t θ) / condThetaNorm s y lam2 t := fun θ ↦
    div_nonneg (mul_nonneg (ergmProb_pos s θ y).le (condGaussPrior_pos hlam2 t θ).le)
      (condThetaNorm_pos s y hlam2 t).le
  rw [← ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall hnn),
    integral_div, ← condThetaNorm_def, div_self (condThetaNorm_pos s y hlam2 t).ne',
    ENNReal.ofReal_one]

/-- Marginal posterior measure of the latent scales $t \in \mathbb{R}^p$. -/
def latentMarginalPosteriorMeasure {𝒴 : Type*} [Fintype 𝒴] {p : ℕ}
    (s : 𝒴 → Fin p → ℝ) (y : 𝒴) (lam1 lam2 : ℝ) : Measure (Fin p → ℝ) :=
  volume.withDensity (fun t ↦ ENNReal.ofReal
    ((condThetaNorm s y lam2 t * truncGammaLatentPrior lam1 lam2 t) /
      ergmMarginalLik s y lam1 lam2))

theorem latentMarginalPosteriorMeasure_def {𝒴 : Type*} [Fintype 𝒴] {p : ℕ}
    (s : 𝒴 → Fin p → ℝ) (y : 𝒴) (lam1 lam2 : ℝ) :
    latentMarginalPosteriorMeasure s y lam1 lam2 =
      volume.withDensity (fun t ↦ ENNReal.ofReal
        ((condThetaNorm s y lam2 t * truncGammaLatentPrior lam1 lam2 t) /
          ergmMarginalLik s y lam1 lam2)) := rfl

private lemma ergmAugPosteriorMeasure_rect {𝒴 : Type*} [Fintype 𝒴] [Nonempty 𝒴] {p : ℕ}
    (s : 𝒴 → Fin p → ℝ) (y : 𝒴) {lam1 lam2 : ℝ} (hlam1 : 0 < lam1) (hlam2 : 0 < lam2)
    {A B : Set (Fin p → ℝ)} (hA : MeasurableSet A) (hB : MeasurableSet B) :
    ergmAugPosteriorMeasure s y lam1 lam2 (A ×ˢ B) =
      ∫⁻ t in B, ENNReal.ofReal
        ((condThetaNorm s y lam2 t * truncGammaLatentPrior lam1 lam2 t) /
          ergmMarginalLik s y lam1 lam2) *
        condThetaPosteriorKernel s y lam2 t A ∂volume := by
  have hm_lik := ergmMarginalLik_pos s y hlam1 hlam2
  have hdens_meas : Measurable (fun z : ChainState p ↦
      ENNReal.ofReal (completeDataPosteriorDensity s y lam1 lam2 z)) :=
    ENNReal.measurable_ofReal.comp (measurable_completeDataPosteriorDensity s y lam1 lam2)
  rw [ergmAugPosteriorMeasure_def, withDensity_apply _ (hA.prod hB)]
  change (∫⁻ z in A ×ˢ B, ENNReal.ofReal (completeDataPosteriorDensity s y lam1 lam2 z)
    ∂(volume.prod volume)) = _
  rw [setLIntegral_prod_symm _ hdens_meas.aemeasurable]
  refine setLIntegral_congr_fun hB fun t _ ↦ ?_
  have hpt : ∀ θ : Fin p → ℝ,
      ENNReal.ofReal (completeDataPosteriorDensity s y lam1 lam2 (θ, t)) =
        ENNReal.ofReal (truncGammaLatentPrior lam1 lam2 t / ergmMarginalLik s y lam1 lam2) *
          ENNReal.ofReal (ergmProb s θ y * condGaussPrior lam2 t θ) := fun θ ↦ by
    rw [← ENNReal.ofReal_mul (div_nonneg (truncGammaLatentPrior_nonneg hlam1 hlam2 t) hm_lik.le)]
    congr 1; rw [completeDataPosteriorDensity_def, completeDataUnnormDensity_def]; ring
  have hθ_meas : Measurable (fun θ : Fin p → ℝ ↦
      ENNReal.ofReal (ergmProb s θ y * condGaussPrior lam2 t θ)) :=
    ENNReal.measurable_ofReal.comp
      ((continuous_ergmProb s y).measurable.mul (continuous_condGaussPrior lam2 t).measurable)
  rw [setLIntegral_congr_fun hA (fun θ _ ↦ hpt θ), lintegral_const_mul _ hθ_meas]
  have hcond_apply :
      condThetaPosteriorKernel s y lam2 t A =
        ENNReal.ofReal (condThetaNorm s y lam2 t)⁻¹ *
          ∫⁻ θ in A, ENNReal.ofReal (ergmProb s θ y * condGaussPrior lam2 t θ) ∂volume := by
    have hm_cond : Measurable (Function.uncurry fun t' θ' : Fin p → ℝ ↦ ENNReal.ofReal
        ((ergmProb s θ' y * condGaussPrior lam2 t' θ') / condThetaNorm s y lam2 t')) :=
      ENNReal.measurable_ofReal.comp (Measurable.div
        (((continuous_ergmProb s y).measurable.comp measurable_snd).mul
          (measurable_condGaussPrior lam2))
        ((measurable_condThetaNorm s y lam2).comp measurable_fst))
    rw [condThetaPosteriorKernel_def, proposalDensityKernel_apply volume hm_cond t,
      withDensity_apply _ hA]
    have hpt2 : ∀ θ : Fin p → ℝ,
        ENNReal.ofReal ((ergmProb s θ y * condGaussPrior lam2 t θ) /
          condThetaNorm s y lam2 t) =
        ENNReal.ofReal (condThetaNorm s y lam2 t)⁻¹ *
          ENNReal.ofReal (ergmProb s θ y * condGaussPrior lam2 t θ) := fun θ ↦ by
      rw [← ENNReal.ofReal_mul (inv_nonneg.mpr (condThetaNorm_pos s y hlam2 t).le),
        div_eq_inv_mul]
    rw [setLIntegral_congr_fun hA (fun θ _ ↦ hpt2 θ), lintegral_const_mul _ hθ_meas]
  have hZ_pos := condThetaNorm_pos s y hlam2 t
  rw [hcond_apply, ← mul_assoc,
    ← ENNReal.ofReal_mul (div_nonneg
      (mul_nonneg hZ_pos.le (truncGammaLatentPrior_nonneg hlam1 hlam2 t)) hm_lik.le)]
  congr 2; field_simp [hm_lik.ne', hZ_pos.ne']

/-- `latentMarginalPosteriorMeasure s y lam1 lam2` is a probability measure for `0 < lam1`
and `0 < lam2`. -/
theorem isProbabilityMeasure_latentMarginalPosteriorMeasure {𝒴 : Type*} [Fintype 𝒴] [Nonempty 𝒴]
    {p : ℕ} (s : 𝒴 → Fin p → ℝ) (y : 𝒴) {lam1 lam2 : ℝ} (hlam1 : 0 < lam1) (hlam2 : 0 < lam2) :
    IsProbabilityMeasure (latentMarginalPosteriorMeasure s y lam1 lam2) := by
  have : IsProbabilityMeasure (ergmAugPosteriorMeasure s y lam1 lam2) :=
    isProbabilityMeasure_ergmAugPosteriorMeasure s y hlam1 hlam2
  have : IsMarkovKernel (condThetaPosteriorKernel s y lam2) :=
    isMarkovKernel_condThetaPosteriorKernel s y hlam2
  refine ⟨?_⟩
  rw [latentMarginalPosteriorMeasure_def, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
  have h1 := ergmAugPosteriorMeasure_rect s y hlam1 hlam2 MeasurableSet.univ MeasurableSet.univ
  rw [univ_prod_univ, measure_univ] at h1
  simpa [setLIntegral_univ] using h1.symm

/-- Disintegration 2: `ergmAugPosteriorMeasure s y lam1 lam2` factors via the $t$-marginal
composed with `condThetaPosteriorKernel s y lam2` (after swapping `(t, θ) ↦ (θ, t)`). -/
theorem ergmAugPosteriorMeasure_eq_swap_compProd {𝒴 : Type*} [Fintype 𝒴] [Nonempty 𝒴] {p : ℕ}
    (s : 𝒴 → Fin p → ℝ) (y : 𝒴) {lam1 lam2 : ℝ} (hlam1 : 0 < lam1) (hlam2 : 0 < lam2) :
    ergmAugPosteriorMeasure s y lam1 lam2 =
      (latentMarginalPosteriorMeasure s y lam1 lam2 ⊗ₘ
        condThetaPosteriorKernel s y lam2).map Prod.swap := by
  have : IsProbabilityMeasure (latentMarginalPosteriorMeasure s y lam1 lam2) :=
    isProbabilityMeasure_latentMarginalPosteriorMeasure s y hlam1 hlam2
  have : IsMarkovKernel (condThetaPosteriorKernel s y lam2) :=
    isMarkovKernel_condThetaPosteriorKernel s y hlam2
  have hlat_meas : Measurable (fun t : Fin p → ℝ ↦ ENNReal.ofReal
      ((condThetaNorm s y lam2 t * truncGammaLatentPrior lam1 lam2 t) /
        ergmMarginalLik s y lam1 lam2)) :=
    ENNReal.measurable_ofReal.comp (Measurable.div_const
      ((measurable_condThetaNorm s y lam2).mul (measurable_truncGammaLatentPrior lam1 lam2)) _)
  let μ_swap := (latentMarginalPosteriorMeasure s y lam1 lam2 ⊗ₘ
    condThetaPosteriorKernel s y lam2).map Prod.swap
  have : IsProbabilityMeasure μ_swap :=
    ⟨by
      dsimp only [μ_swap]
      rw [Measure.map_apply measurable_swap MeasurableSet.univ]
      exact measure_univ⟩
  have hF : μ_swap.FiniteSpanningSetsIn
      (image2 (· ×ˢ ·) {s : Set (Fin p → ℝ) | MeasurableSet s}
        {t : Set (Fin p → ℝ) | MeasurableSet t}) :=
    ⟨fun _ ↦ univ ×ˢ univ,
      fun _ ↦ ⟨univ, by simp, univ, by simp, rfl⟩,
      fun _ ↦ measure_lt_top _ _, by ext ⟨x, y⟩; simp⟩
  refine (hF.ext generateFrom_prod.symm isPiSystem_prod ?_).symm
  rintro _ ⟨A, hA : MeasurableSet A, B, hB : MeasurableSet B, rfl⟩
  symm
  rw [ergmAugPosteriorMeasure_rect s y hlam1 hlam2 hA hB]
  dsimp only [μ_swap]
  rw [Measure.map_apply measurable_swap (hA.prod hB), preimage_swap_prod,
    Measure.compProd_apply_prod hB hA,
    latentMarginalPosteriorMeasure_def,
    setLIntegral_withDensity_eq_setLIntegral_mul volume hlat_meas
      ((condThetaPosteriorKernel s y lam2).measurable_coe hA) hB]
  simp only [Pi.mul_apply]

/-- Full-mass concentration of `ergmAugPosteriorMeasure` on the valid latent-scale domain
$\{(\theta, t) : \forall j,\;1 < t_j\}$ (eq. `\eqref{eq:complete_data_density_lambda_main}`). -/
theorem ergmAugPosteriorMeasure_latent_gt_one {𝒴 : Type*} [Fintype 𝒴] [Nonempty 𝒴] {p : ℕ}
    (s : 𝒴 → Fin p → ℝ) (y : 𝒴) {lam1 lam2 : ℝ} (hlam1 : 0 < lam1) (hlam2 : 0 < lam2) :
    ergmAugPosteriorMeasure s y lam1 lam2 {z : ChainState p | ∀ j : Fin p, 1 < z.2 j} = 1 := by
  have : IsProbabilityMeasure (ergmAugPosteriorMeasure s y lam1 lam2) :=
    isProbabilityMeasure_ergmAugPosteriorMeasure s y hlam1 hlam2
  let S : Set (ChainState p) := {z : ChainState p | ∀ j : Fin p, 1 < z.2 j}
  have hS : MeasurableSet S := by
    have heq : S = ⋂ j : Fin p, {z : ChainState p | 1 < z.2 j} := by
      ext z; simp [S]
    rw [heq]
    exact MeasurableSet.iInter fun j ↦
      measurableSet_lt measurable_const ((measurable_pi_apply j).comp measurable_snd)
  have hcompl0 : ergmAugPosteriorMeasure s y lam1 lam2 Sᶜ = 0 := by
    rw [ergmAugPosteriorMeasure_def, withDensity_apply _ hS.compl]
    refine (setLIntegral_congr_fun hS.compl fun z hz ↦ ?_).trans lintegral_zero
    have hnot : ¬ ∀ j : Fin p, 1 < z.2 j := hz
    push Not at hnot
    obtain ⟨j₀, hj₀⟩ := hnot
    have hnot0 : ¬ (1 < z.2 j₀) := not_lt.mpr hj₀
    have htrunc0 : truncGammaLatentPrior lam1 lam2 z.2 = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ j₀) (by
        rw [truncGammaLatentPrior1D_def]; simp only [hnot0, ↓reduceIte])
    simp [completeDataPosteriorDensity_def, completeDataUnnormDensity_def, htrunc0]
  have hsum := measure_add_measure_compl (μ := ergmAugPosteriorMeasure s y lam1 lam2) hS
  rw [hcompl0, add_zero, measure_univ] at hsum
  exact hsum

end Papers.arxiv_2608_25280

end
