module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Fauss, H. Vincent Poor, and
   Abdelhak M. Zoubir, "The Nonparametric Kiefer--Weiss Problem", arXiv:2605.31465 (v1),
   https://arxiv.org/abs/2605.31465. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import TauCeti.Probability.Distributions.Gaussian.Smooth

import PaperLib.Probability.GaussianTail.MillsRatio
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Approximate Stopping Policies for the Nonparametric Kiefer–Weiss Problem

This module formalizes the normal-approximation stopping policies and asymptotic sample-budget
lower bounds for the nonparametric Kiefer–Weiss test (Section 6 and Appendix I of Fauss, Poor, and
Zoubir, `arXiv:2605.31465v1`).

On top of Mathlib's `ProbabilityTheory.gaussianPDFReal`, `ProbabilityTheory.gaussianReal`, and
`ProbabilityTheory.cdf`, we define the two-sided normal approximation to the fixed-sample-size
likelihood-ratio test cost, the single-randomization approximate upper-bound objective, the high-
and low-likelihood-ratio single-term asymptotic objectives, and the closed-form three-branch
approximate lower bound. Using Feller's standard normal Mills ratio inequality, we establish
existence of maximizers over $[1, \infty)$, derive the exact derivative and first-order stationarity
characterization, and prove the strict second-order corrected lower bounds on every maximizer over
$[1, \infty)$ in both asymptotic regimes. Evaluating the one-sided first-order optimality condition
$f'(b^*) \le 0$ directly at any maximizer $b^* \in [1, \infty)$ handles interior ($b^* > 1$) and
boundary ($b^* = 1$) maximizers uniformly, yielding the strict bound for all $z > 0$ via the
positive quadratic-root chain for $z > 1$ and sign comparison with $1 \le b^*$ for $0 < z \le 1$.

## Main declarations

- `Papers.«arxiv-2605.31465».neg_lt_gaussianPDFReal_div_cdf`: Feller's Mills ratio lower bound
  $-u < \phi(u) / \Phi(u)$ for every $u \in \mathbb{R}$.
- `Papers.«arxiv-2605.31465».normalFSSTCostApprox`,
  `Papers.«arxiv-2605.31465».normalFSSTCostApprox_def`,
  `Papers.«arxiv-2605.31465».normalFSSTCostApprox_apply`,
  `Papers.«arxiv-2605.31465».approxUpperBoundObjective`,
  `Papers.«arxiv-2605.31465».approxUpperBoundObjective_def`,
  `Papers.«arxiv-2605.31465».approxUpperBoundObjective_apply`,
  `Papers.«arxiv-2605.31465».exists_isMaxOn_approxUpperBoundObjective`: normal approximation to the
  fixed-sample-size test cost $\rho_0(z, c)$, single-randomization approximate upper-bound
  objective, and existence of a global maximizer over $[1, \infty)$.
- `Papers.«arxiv-2605.31465».min_sub_cdf_div_eq_cdf_neg_div`,
  `Papers.«arxiv-2605.31465».min_sub_cdf_div_eq_asymptoticHighLRObjective`,
  `Papers.«arxiv-2605.31465».asymptoticHighLRObjective`,
  `Papers.«arxiv-2605.31465».asymptoticHighLRObjective_def`,
  `Papers.«arxiv-2605.31465».asymptoticHighLRObjective_apply`,
  `Papers.«arxiv-2605.31465».asymptoticLowLRObjective`,
  `Papers.«arxiv-2605.31465».asymptoticLowLRObjective_def`,
  `Papers.«arxiv-2605.31465».asymptoticLowLRObjective_apply`,
  `Papers.«arxiv-2605.31465».asymptoticLowLRObjective_eq_asymptoticHighLRObjective_inv`: high- and
  low-likelihood-ratio single-term asymptotic objectives, reduction identity for $z \ge 1$, and
  likelihood-ratio inversion duality $(z, \mu_0, \sigma_0) \mapsto (z^{-1}, -\mu_1, \sigma_1)$.
- `Papers.«arxiv-2605.31465».approxLowerBound`,
  `Papers.«arxiv-2605.31465».approxLowerBound_def`,
  `Papers.«arxiv-2605.31465».approxLowerBound_apply`,
  `Papers.«arxiv-2605.31465».approxLowerBound_one`,
  `Papers.«arxiv-2605.31465».one_le_approxLowerBound`,
  `Papers.«arxiv-2605.31465».neg_log_div_sub_le_approxLowerBound_left`,
  `Papers.«arxiv-2605.31465».neg_log_div_sub_le_approxLowerBound_right`,
  `Papers.«arxiv-2605.31465».approxLowerBound_inv`: closed-form approximate lower bound
  $\max\{-\log z / \mu_1 - \sigma_1^2 / \mu_1^2,\, 1,\, -\log z / \mu_0 - \sigma_0^2 / \mu_0^2\}$
  and its lattice and inversion properties.
- `Papers.«arxiv-2605.31465».exists_isMaxOn_asymptoticHighLRObjective`,
  `Papers.«arxiv-2605.31465».hasDerivAt_asymptoticHighLRObjective`,
  `Papers.«arxiv-2605.31465».deriv_asymptoticHighLRObjective`,
  `Papers.«arxiv-2605.31465».deriv_asymptoticHighLRObjective_eq_zero_iff`,
  `Papers.«arxiv-2605.31465».pos_quadratic_of_isMaxOn_asymptoticHighLRObjective`,
  `Papers.«arxiv-2605.31465».div_add_sqrt_lt_of_isMaxOn_asymptoticHighLRObjective`,
  `Papers.«arxiv-2605.31465».neg_log_div_sub_lt_div_add_sqrt`,
  `Papers.«arxiv-2605.31465».lt_of_isMaxOn_asymptoticHighLRObjective`,
  `Papers.«arxiv-2605.31465».le_of_isMaxOn_asymptoticHighLRObjective`: existence of maximizers,
  first-order optimality condition, quadratic-root lower bound, and strict and non-strict lower
  bounds $-\log z / \mu_0 - \sigma_0^2 / \mu_0^2 < b^*$ for every maximizer $b^* \ge 1$.
- `Papers.«arxiv-2605.31465».exists_isMaxOn_asymptoticLowLRObjective`,
  `Papers.«arxiv-2605.31465».lt_of_isMaxOn_asymptoticLowLRObjective`,
  `Papers.«arxiv-2605.31465».le_of_isMaxOn_asymptoticLowLRObjective`,
  `Papers.«arxiv-2605.31465».approxLowerBound_le_max_of_isMaxOn`: dual low-likelihood-ratio
  maximizer existence and lower bounds $-\log z / \mu_1 - \sigma_1^2 / \mu_1^2 < b^*$, together
  with the combined upper bound on `Papers.«arxiv-2605.31465».approxLowerBound`.

## Source correspondence

`manuscript.tex`:
- Section 6 (`\label{sec:approximations}`):
  - `\label{eq:rho0_approx}`: `Papers.«arxiv-2605.31465».normalFSSTCostApprox`,
    `Papers.«arxiv-2605.31465».normalFSSTCostApprox_def`,
    `Papers.«arxiv-2605.31465».normalFSSTCostApprox_apply`.
  - `\label{eq:approx_ub}`: `Papers.«arxiv-2605.31465».approxUpperBoundObjective`,
    `Papers.«arxiv-2605.31465».approxUpperBoundObjective_def`,
    `Papers.«arxiv-2605.31465».approxUpperBoundObjective_apply`,
    `Papers.«arxiv-2605.31465».exists_isMaxOn_approxUpperBoundObjective`.
  - High-likelihood-ratio reduction identity (lines 471–475):
    `Papers.«arxiv-2605.31465».min_sub_cdf_div_eq_cdf_neg_div`,
    `Papers.«arxiv-2605.31465».min_sub_cdf_div_eq_asymptoticHighLRObjective`.
  - `\label{EQ:BOPT_LB0}`: `Papers.«arxiv-2605.31465».asymptoticHighLRObjective`,
    `Papers.«arxiv-2605.31465».asymptoticHighLRObjective_def`,
    `Papers.«arxiv-2605.31465».asymptoticHighLRObjective_apply`,
    `Papers.«arxiv-2605.31465».exists_isMaxOn_asymptoticHighLRObjective`,
    `Papers.«arxiv-2605.31465».lt_of_isMaxOn_asymptoticHighLRObjective`,
    `Papers.«arxiv-2605.31465».le_of_isMaxOn_asymptoticHighLRObjective`.
  - `\label{eq:bopt_lb1}`: `Papers.«arxiv-2605.31465».asymptoticLowLRObjective`,
    `Papers.«arxiv-2605.31465».asymptoticLowLRObjective_def`,
    `Papers.«arxiv-2605.31465».asymptoticLowLRObjective_apply`,
    `Papers.«arxiv-2605.31465».asymptoticLowLRObjective_eq_asymptoticHighLRObjective_inv`,
    `Papers.«arxiv-2605.31465».exists_isMaxOn_asymptoticLowLRObjective`,
    `Papers.«arxiv-2605.31465».lt_of_isMaxOn_asymptoticLowLRObjective`,
    `Papers.«arxiv-2605.31465».le_of_isMaxOn_asymptoticLowLRObjective`.
  - `\label{apr:lower_bound}` (`\label{eq:approx_lb}`):
    `Papers.«arxiv-2605.31465».approxLowerBound`,
    `Papers.«arxiv-2605.31465».approxLowerBound_def`,
    `Papers.«arxiv-2605.31465».approxLowerBound_apply`,
    `Papers.«arxiv-2605.31465».approxLowerBound_one`,
    `Papers.«arxiv-2605.31465».one_le_approxLowerBound`,
    `Papers.«arxiv-2605.31465».neg_log_div_sub_le_approxLowerBound_left`,
    `Papers.«arxiv-2605.31465».neg_log_div_sub_le_approxLowerBound_right`,
    `Papers.«arxiv-2605.31465».approxLowerBound_inv`,
    `Papers.«arxiv-2605.31465».approxLowerBound_le_max_of_isMaxOn`.
- Appendix I (`\label{apx:proof_lb_approx}`):
  - `\label{eq:foc}`: `Papers.«arxiv-2605.31465».hasDerivAt_asymptoticHighLRObjective`,
    `Papers.«arxiv-2605.31465».deriv_asymptoticHighLRObjective`,
    `Papers.«arxiv-2605.31465».deriv_asymptoticHighLRObjective_eq_zero_iff`.
  - `\label{eq:mills_bound}`: `Papers.«arxiv-2605.31465».neg_lt_gaussianPDFReal_div_cdf`.
  - `\label{eq:foc_mod}` and positive-root comparison (lines 1079–1089):
    `Papers.«arxiv-2605.31465».pos_quadratic_of_isMaxOn_asymptoticHighLRObjective`,
    `Papers.«arxiv-2605.31465».div_add_sqrt_lt_of_isMaxOn_asymptoticHighLRObjective`,
    `Papers.«arxiv-2605.31465».neg_log_div_sub_lt_div_add_sqrt`.
-/

public section

noncomputable section

namespace Papers.arxiv_2605_31465

open MeasureTheory ProbabilityTheory Filter Set
open scoped ContDiff Topology NNReal

/-! ### Standard normal Mills ratio lower bound -/

/-- **Feller's Mills ratio lower bound** in standard normal cumulative distribution form: for every
$u \in \mathbb{R}$, $-u < \phi(u) / \Phi(u)$, where $\phi$ is
`ProbabilityTheory.gaussianPDFReal 0 1` and $\Phi$ is
`ProbabilityTheory.cdf (gaussianReal 0 1)`. -/
theorem neg_lt_gaussianPDFReal_div_cdf (u : ℝ) :
    -u < gaussianPDFReal 0 1 u / cdf (gaussianReal 0 1) u := by
  have hcdf : gaussianQ (-u) = cdf (gaussianReal 0 1) u := by
    rw [gaussianQ_eq_cdf_neg, neg_neg]
  have hpos : 0 < cdf (gaussianReal 0 1) u :=
    TauCeti.Probability.cdf_gaussianReal_pos 0 one_ne_zero u
  rw [lt_div_iff₀ hpos, ← hcdf, ← TauCeti.Probability.gaussianPDFReal_zero_neg 1 u]
  exact mul_gaussianQ_lt_gaussianPDFReal (-u)

/-! ### Normal-approximation stopping objectives and approximate bounds -/

/-- Normal approximation $\Phi((\log z + \mu_0 c) / (\sigma_0 \sqrt{c})) +
z\,\Phi(-(\log z + \mu_1 c) / (\sigma_1 \sqrt{c}))$ to the optimal fixed-sample-size test cost
$\rho_0(z, c)$, parameterized by the log-likelihood-ratio means $\mu_0, \mu_1$, standard deviations
$\sigma_0, \sigma_1$, likelihood ratio $z$, and sample budget $c$. -/
def normalFSSTCostApprox (μ₀ σ₀ μ₁ σ₁ z c : ℝ) : ℝ :=
  cdf (gaussianReal 0 1) ((Real.log z + μ₀ * c) / (σ₀ * Real.sqrt c)) +
    z * cdf (gaussianReal 0 1) (-(Real.log z + μ₁ * c) / (σ₁ * Real.sqrt c))

/-- Unapplied defining formula for `normalFSSTCostApprox` as a function of the sample budget. -/
theorem normalFSSTCostApprox_def (μ₀ σ₀ μ₁ σ₁ z : ℝ) :
    normalFSSTCostApprox μ₀ σ₀ μ₁ σ₁ z = fun c ↦
      cdf (gaussianReal 0 1) ((Real.log z + μ₀ * c) / (σ₀ * Real.sqrt c)) +
        z * cdf (gaussianReal 0 1) (-(Real.log z + μ₁ * c) / (σ₁ * Real.sqrt c)) := by
  rfl

/-- Pointwise evaluation formula for `normalFSSTCostApprox`. -/
@[simp, grind =]
theorem normalFSSTCostApprox_apply (μ₀ σ₀ μ₁ σ₁ z c : ℝ) :
    normalFSSTCostApprox μ₀ σ₀ μ₁ σ₁ z c =
      cdf (gaussianReal 0 1) ((Real.log z + μ₀ * c) / (σ₀ * Real.sqrt c)) +
        z * cdf (gaussianReal 0 1) (-(Real.log z + μ₁ * c) / (σ₁ * Real.sqrt c)) := by
  rfl

/-- Single-randomization normal-approximation objective
$(\min\{1, z\} - \tilde{\rho}_0(z, b)) / b$, where $\tilde{\rho}_0$ is `normalFSSTCostApprox`,
whose maximizers over $b \ge 1$ define the approximate upper-bound stopping policy. -/
def approxUpperBoundObjective (μ₀ σ₀ μ₁ σ₁ z b : ℝ) : ℝ :=
  (min 1 z - normalFSSTCostApprox μ₀ σ₀ μ₁ σ₁ z b) / b

/-- Unapplied defining formula for `approxUpperBoundObjective` as a function of $b$. -/
theorem approxUpperBoundObjective_def (μ₀ σ₀ μ₁ σ₁ z : ℝ) :
    approxUpperBoundObjective μ₀ σ₀ μ₁ σ₁ z =
      fun b ↦ (min 1 z - normalFSSTCostApprox μ₀ σ₀ μ₁ σ₁ z b) / b := by
  rfl

/-- Pointwise evaluation formula for `approxUpperBoundObjective`. -/
@[simp, grind =]
theorem approxUpperBoundObjective_apply (μ₀ σ₀ μ₁ σ₁ z b : ℝ) :
    approxUpperBoundObjective μ₀ σ₀ μ₁ σ₁ z b =
      (min 1 z - normalFSSTCostApprox μ₀ σ₀ μ₁ σ₁ z b) / b := by
  rfl

private lemma continuous_cdf_std_normal : Continuous (cdf (gaussianReal 0 1)) :=
  (TauCeti.Probability.contDiff_cdf_gaussianReal 0 one_ne_zero (n := 0)).continuous

private lemma tendsto_sqrt_atTop : Tendsto Real.sqrt atTop atTop :=
  tendsto_atTop.mpr fun M ↦ eventually_atTop.mpr ⟨max 0 (M ^ 2), fun b hb ↦ by
    rcases le_or_gt M 0 with hM | hM
    · exact hM.trans (Real.sqrt_nonneg b)
    · calc
        M = Real.sqrt (M ^ 2) := (Real.sqrt_sq hM.le).symm
        _ ≤ Real.sqrt b := Real.sqrt_le_sqrt ((le_max_right 0 (M ^ 2)).trans hb)⟩

private lemma tendsto_add_mul_div_mul_sqrt_atBot {c μ σ : ℝ} (hμ : μ < 0) (hσ : 0 < σ) :
    Tendsto (fun b : ℝ ↦ (c + μ * b) / (σ * Real.sqrt b)) atTop atBot := by
  have hslope : μ / σ < 0 := div_neg_of_neg_of_pos hμ hσ
  have hlin : Tendsto (fun b : ℝ ↦ |c| / σ + (μ / σ) * Real.sqrt b) atTop atBot :=
    tendsto_atBot_add_const_left _ (|c| / σ)
      (Tendsto.const_mul_atTop_of_neg hslope tendsto_sqrt_atTop)
  refine tendsto_atBot_mono' atTop ?_ hlin
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with b hb
  have hsb_ge : 1 ≤ Real.sqrt b := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt hb
  have hsb_pos : 0 < Real.sqrt b := zero_lt_one.trans_le hsb_ge
  have hden_ge : σ ≤ σ * Real.sqrt b := le_mul_of_one_le_right hσ.le hsb_ge
  have hden_pos : 0 < σ * Real.sqrt b := mul_pos hσ hsb_pos
  have hc_bound : c / (σ * Real.sqrt b) ≤ |c| / σ := calc
    c / (σ * Real.sqrt b) ≤ |c| / (σ * Real.sqrt b) :=
      div_le_div_of_nonneg_right (le_abs_self c) hden_pos.le
    _ ≤ |c| / σ := div_le_div_of_nonneg_left (abs_nonneg c) hσ hden_ge
  have hμ_eq : μ * b / (σ * Real.sqrt b) = (μ / σ) * Real.sqrt b := by
    have hsq : Real.sqrt b ^ 2 = b := Real.sq_sqrt (zero_le_one.trans hb)
    rw [div_eq_iff hden_pos.ne', div_mul_eq_mul_div, div_mul_eq_mul_div, eq_div_iff hσ.ne']
    linear_combination -(μ * σ) * hsq
  rw [add_div, hμ_eq]
  linarith

private lemma exists_isMaxOn_Ici_of_continuousOn_of_upper {f : ℝ → ℝ} {b₀ : ℝ} (M : ℝ)
    (hf : ContinuousOn f (Set.Ici 1)) (hb₀ : 1 ≤ b₀) (hf₀ : 0 < f b₀)
    (hbound : ∀ b : ℝ, 1 ≤ b → f b ≤ M / b) :
    ∃ bStar ∈ Set.Ici (1 : ℝ), IsMaxOn f (Set.Ici 1) bStar := by
  set B : ℝ := max b₀ (M / f b₀)
  have hb₀B : b₀ ≤ B := le_max_left b₀ (M / f b₀)
  have h1B : (1 : ℝ) ≤ B := hb₀.trans hb₀B
  have hne : (Set.Icc (1 : ℝ) B).Nonempty := Set.nonempty_Icc.mpr h1B
  obtain ⟨bStar, hbStar_mem, hmax_Icc⟩ :=
    isCompact_Icc.exists_isMaxOn hne (hf.mono Set.Icc_subset_Ici_self)
  have hbStar_Ici : bStar ∈ Set.Ici (1 : ℝ) := hbStar_mem.1
  have hfb₀_le : f b₀ ≤ f bStar := hmax_Icc ⟨hb₀, hb₀B⟩
  refine ⟨bStar, hbStar_Ici, fun b hb ↦ ?_⟩
  rcases le_or_gt b B with hbB | hbB
  · exact hmax_Icc ⟨hb, hbB⟩
  · have hMB : M / f b₀ < b := (le_max_right b₀ (M / f b₀)).trans_lt hbB
    have hb_pos : 0 < b := zero_lt_one.trans_le hb
    have hdiv_lt : M / b < f b₀ := by
      rw [div_lt_iff₀ hb_pos]
      have hmul : M < b * f b₀ := (div_lt_iff₀ hf₀).mp hMB
      linarith
    exact ((hbound b hb).trans_lt hdiv_lt).le.trans hfb₀_le

/-- For every $z > 0$, negative null drift $\mu_0 < 0$, positive alternative drift $\mu_1 > 0$, and
positive standard deviations $\sigma_0, \sigma_1 > 0$, the single-randomization approximate
upper-bound objective `approxUpperBoundObjective` attains a global maximum on $[1, \infty)$. -/
theorem exists_isMaxOn_approxUpperBoundObjective {μ₀ σ₀ μ₁ σ₁ z : ℝ}
    (hz : 0 < z) (hμ₀ : μ₀ < 0) (hμ₁ : 0 < μ₁) (hσ₀ : 0 < σ₀) (hσ₁ : 0 < σ₁) :
    ∃ bStar ∈ Set.Ici (1 : ℝ),
      IsMaxOn (approxUpperBoundObjective μ₀ σ₀ μ₁ σ₁ z) (Set.Ici 1) bStar := by
  have hcont_cost : ContinuousOn (normalFSSTCostApprox μ₀ σ₀ μ₁ σ₁ z) (Set.Ici 1) := by
    intro b hb
    have hb_pos : 0 < b := zero_lt_one.trans_le hb
    have hsb_ne : Real.sqrt b ≠ 0 := (Real.sqrt_pos.mpr hb_pos).ne'
    have hd0 : σ₀ * Real.sqrt b ≠ 0 := mul_ne_zero hσ₀.ne' hsb_ne
    have hd1 : σ₁ * Real.sqrt b ≠ 0 := mul_ne_zero hσ₁.ne' hsb_ne
    have hc_arg0 : ContinuousAt (fun x : ℝ ↦ (Real.log z + μ₀ * x) / (σ₀ * Real.sqrt x)) b :=
      (continuousAt_const.add (continuousAt_const.mul continuousAt_id)).div
        (continuousAt_const.mul Real.continuous_sqrt.continuousAt) hd0
    have hc_arg1 : ContinuousAt (fun x : ℝ ↦ -(Real.log z + μ₁ * x) / (σ₁ * Real.sqrt x)) b :=
      (continuousAt_const.add (continuousAt_const.mul continuousAt_id)).neg.div
        (continuousAt_const.mul Real.continuous_sqrt.continuousAt) hd1
    exact ((continuous_cdf_std_normal.continuousAt.comp hc_arg0).add
      (continuousAt_const.mul
        (continuous_cdf_std_normal.continuousAt.comp hc_arg1))).continuousWithinAt
  have hcont : ContinuousOn (approxUpperBoundObjective μ₀ σ₀ μ₁ σ₁ z) (Set.Ici 1) := by
    refine (continuousOn_const.sub hcont_cost).div continuousOn_id fun b hb ↦ ?_
    exact (zero_lt_one.trans_le hb).ne'
  have ht0 : Tendsto (fun b : ℝ ↦ (Real.log z + μ₀ * b) / (σ₀ * Real.sqrt b)) atTop atBot :=
    tendsto_add_mul_div_mul_sqrt_atBot hμ₀ hσ₀
  have ht1 : Tendsto (fun b : ℝ ↦ -(Real.log z + μ₁ * b) / (σ₁ * Real.sqrt b)) atTop atBot := by
    have h := tendsto_add_mul_div_mul_sqrt_atBot (c := -Real.log z) (neg_neg_of_pos hμ₁) hσ₁
    refine h.congr fun b ↦ ?_
    congr 1
    ring
  have hcost_lim : Tendsto (normalFSSTCostApprox μ₀ σ₀ μ₁ σ₁ z) atTop (𝓝 0) := by
    have h0 := (tendsto_cdf_atBot (gaussianReal 0 1)).comp ht0
    have h1 := (tendsto_cdf_atBot (gaussianReal 0 1)).comp ht1
    have hsum : Tendsto (normalFSSTCostApprox μ₀ σ₀ μ₁ σ₁ z) atTop (𝓝 (0 + z * 0)) :=
      h0.add (tendsto_const_nhds.mul h1)
    rwa [mul_zero, add_zero] at hsum
  have hg_pos : 0 < min 1 z := lt_min zero_lt_one hz
  have hev : ∀ᶠ b : ℝ in atTop, normalFSSTCostApprox μ₀ σ₀ μ₁ σ₁ z b < min 1 z :=
    (tendsto_order.mp hcost_lim).2 (min 1 z) hg_pos
  obtain ⟨B₁, hB₁⟩ := eventually_atTop.mp hev
  set b₀ : ℝ := max 1 B₁
  have hb₀_ge : 1 ≤ b₀ := le_max_left 1 B₁
  have hfb₀_pos : 0 < approxUpperBoundObjective μ₀ σ₀ μ₁ σ₁ z b₀ :=
    div_pos (sub_pos.mpr (hB₁ b₀ (le_max_right 1 B₁))) (zero_lt_one.trans_le hb₀_ge)
  refine exists_isMaxOn_Ici_of_continuousOn_of_upper (min 1 z) hcont hb₀_ge hfb₀_pos fun b hb ↦ ?_
  have hb_pos : 0 < b := zero_lt_one.trans_le hb
  have hcost_nonneg : 0 ≤ normalFSSTCostApprox μ₀ σ₀ μ₁ σ₁ z b := by
    rw [normalFSSTCostApprox_apply]
    exact add_nonneg (TauCeti.Probability.cdf_gaussianReal_pos 0 one_ne_zero _).le
      (mul_nonneg hz.le (TauCeti.Probability.cdf_gaussianReal_pos 0 one_ne_zero _).le)
  exact div_le_div_of_nonneg_right (sub_le_self (min 1 z) hcost_nonneg) hb_pos.le

/-- Asymptotic high-likelihood-ratio ($z \to \infty$) single-term objective
$\Phi(-(\log z + \mu_0 b) / (\sigma_0 \sqrt{b})) / b$. -/
def asymptoticHighLRObjective (μ₀ σ₀ z b : ℝ) : ℝ :=
  cdf (gaussianReal 0 1) (-(Real.log z + μ₀ * b) / (σ₀ * Real.sqrt b)) / b

/-- Unapplied defining formula for `asymptoticHighLRObjective` as a function of $b$. -/
theorem asymptoticHighLRObjective_def (μ₀ σ₀ z : ℝ) :
    asymptoticHighLRObjective μ₀ σ₀ z =
      fun b ↦ cdf (gaussianReal 0 1) (-(Real.log z + μ₀ * b) / (σ₀ * Real.sqrt b)) / b := by
  rfl

/-- Pointwise evaluation formula for `asymptoticHighLRObjective`. -/
@[simp, grind =]
theorem asymptoticHighLRObjective_apply (μ₀ σ₀ z b : ℝ) :
    asymptoticHighLRObjective μ₀ σ₀ z b =
      cdf (gaussianReal 0 1) (-(Real.log z + μ₀ * b) / (σ₀ * Real.sqrt b)) / b := by
  rfl

/-- Asymptotic low-likelihood-ratio ($z \to 0$) single-term objective
$\Phi((\log z + \mu_1 b) / (\sigma_1 \sqrt{b})) / b$. -/
def asymptoticLowLRObjective (μ₁ σ₁ z b : ℝ) : ℝ :=
  cdf (gaussianReal 0 1) ((Real.log z + μ₁ * b) / (σ₁ * Real.sqrt b)) / b

/-- Unapplied defining formula for `asymptoticLowLRObjective` as a function of $b$. -/
theorem asymptoticLowLRObjective_def (μ₁ σ₁ z : ℝ) :
    asymptoticLowLRObjective μ₁ σ₁ z =
      fun b ↦ cdf (gaussianReal 0 1) ((Real.log z + μ₁ * b) / (σ₁ * Real.sqrt b)) / b := by
  rfl

/-- Pointwise evaluation formula for `asymptoticLowLRObjective`. -/
@[simp, grind =]
theorem asymptoticLowLRObjective_apply (μ₁ σ₁ z b : ℝ) :
    asymptoticLowLRObjective μ₁ σ₁ z b =
      cdf (gaussianReal 0 1) ((Real.log z + μ₁ * b) / (σ₁ * Real.sqrt b)) / b := by
  rfl

/-- High-likelihood-ratio single-term reduction identity: for $z \ge 1$, since $\min\{1, z\} = 1$
and $1 - \Phi(x) = \Phi(-x)$, subtracting the first normal-approximation error term from
$\min\{1, z\}$ and dividing by $b$ yields $\Phi(-(\log z + \mu_0 b) / (\sigma_0 \sqrt{b})) / b$. -/
theorem min_sub_cdf_div_eq_cdf_neg_div {z : ℝ} (μ₀ σ₀ b : ℝ) (hz : 1 ≤ z) :
    (min 1 z - cdf (gaussianReal 0 1) ((Real.log z + μ₀ * b) / (σ₀ * Real.sqrt b))) / b =
      cdf (gaussianReal 0 1) (-(Real.log z + μ₀ * b) / (σ₀ * Real.sqrt b)) / b := by
  rw [min_eq_left hz, neg_div, TauCeti.Probability.cdf_gaussianReal_zero_one_neg]

/-- For $z \ge 1$, the single-term reduced objective coincides with
`asymptoticHighLRObjective`. -/
theorem min_sub_cdf_div_eq_asymptoticHighLRObjective {z : ℝ} (μ₀ σ₀ b : ℝ) (hz : 1 ≤ z) :
    (min 1 z - cdf (gaussianReal 0 1) ((Real.log z + μ₀ * b) / (σ₀ * Real.sqrt b))) / b =
      asymptoticHighLRObjective μ₀ σ₀ z b := by
  rw [asymptoticHighLRObjective_apply]
  exact min_sub_cdf_div_eq_cdf_neg_div μ₀ σ₀ b hz

/-- Likelihood-ratio inversion duality between the low- and high-likelihood-ratio single-term
objectives under $(z, \mu_0, \sigma_0) \mapsto (z^{-1}, -\mu_1, \sigma_1)$. -/
theorem asymptoticLowLRObjective_eq_asymptoticHighLRObjective_inv (μ₁ σ₁ z b : ℝ) :
    asymptoticLowLRObjective μ₁ σ₁ z b = asymptoticHighLRObjective (-μ₁) σ₁ z⁻¹ b := by
  rw [asymptoticLowLRObjective_apply, asymptoticHighLRObjective_apply, Real.log_inv]
  congr 2
  ring

/-- Closed-form three-branch approximate lower bound
$\max\{-\log z / \mu_1 - \sigma_1^2 / \mu_1^2,\, 1,\, -\log z / \mu_0 - \sigma_0^2 / \mu_0^2\}$
on the optimal sample-budget function $m^*(z)$. -/
def approxLowerBound (μ₀ σ₀ μ₁ σ₁ z : ℝ) : ℝ :=
  max (max (-Real.log z / μ₁ - σ₁ ^ 2 / μ₁ ^ 2) 1) (-Real.log z / μ₀ - σ₀ ^ 2 / μ₀ ^ 2)

/-- Unapplied defining formula for `approxLowerBound` as a function of the likelihood ratio $z$. -/
theorem approxLowerBound_def (μ₀ σ₀ μ₁ σ₁ : ℝ) :
    approxLowerBound μ₀ σ₀ μ₁ σ₁ = fun z ↦
      max (max (-Real.log z / μ₁ - σ₁ ^ 2 / μ₁ ^ 2) 1) (-Real.log z / μ₀ - σ₀ ^ 2 / μ₀ ^ 2) := by
  rfl

/-- Pointwise evaluation formula for `approxLowerBound`. -/
theorem approxLowerBound_apply (μ₀ σ₀ μ₁ σ₁ z : ℝ) :
    approxLowerBound μ₀ σ₀ μ₁ σ₁ z =
      max (max (-Real.log z / μ₁ - σ₁ ^ 2 / μ₁ ^ 2) 1) (-Real.log z / μ₀ - σ₀ ^ 2 / μ₀ ^ 2) := by
  rfl

/-- At the neutral likelihood ratio $z = 1$, `approxLowerBound` evaluates to $1$. -/
@[simp, grind =]
theorem approxLowerBound_one (μ₀ σ₀ μ₁ σ₁ : ℝ) :
    approxLowerBound μ₀ σ₀ μ₁ σ₁ 1 = 1 := by
  rw [approxLowerBound_apply, Real.log_one, neg_zero, zero_div, zero_div, zero_sub, zero_sub]
  have h1 : -(σ₁ ^ 2 / μ₁ ^ 2) ≤ (1 : ℝ) := by
    have hnn : 0 ≤ σ₁ ^ 2 / μ₁ ^ 2 := by positivity
    linarith
  have h0 : -(σ₀ ^ 2 / μ₀ ^ 2) ≤ (1 : ℝ) := by
    have hnn : 0 ≤ σ₀ ^ 2 / μ₀ ^ 2 := by positivity
    linarith
  rw [max_eq_right h1, max_eq_left h0]

/-- `approxLowerBound` is always bounded below by $1$. -/
theorem one_le_approxLowerBound (μ₀ σ₀ μ₁ σ₁ z : ℝ) :
    1 ≤ approxLowerBound μ₀ σ₀ μ₁ σ₁ z :=
  le_max_of_le_left (le_max_right _ _)

/-- `approxLowerBound` dominates the low-likelihood-ratio asymptotic branch
$-\log z / \mu_1 - \sigma_1^2 / \mu_1^2$. -/
theorem neg_log_div_sub_le_approxLowerBound_left (μ₀ σ₀ μ₁ σ₁ z : ℝ) :
    -Real.log z / μ₁ - σ₁ ^ 2 / μ₁ ^ 2 ≤ approxLowerBound μ₀ σ₀ μ₁ σ₁ z :=
  le_max_of_le_left (le_max_left _ _)

/-- `approxLowerBound` dominates the high-likelihood-ratio asymptotic branch
$-\log z / \mu_0 - \sigma_0^2 / \mu_0^2$. -/
theorem neg_log_div_sub_le_approxLowerBound_right (μ₀ σ₀ μ₁ σ₁ z : ℝ) :
    -Real.log z / μ₀ - σ₀ ^ 2 / μ₀ ^ 2 ≤ approxLowerBound μ₀ σ₀ μ₁ σ₁ z :=
  le_max_right _ _

/-- Symmetry of `approxLowerBound` under hypothesis swap and likelihood-ratio inversion
$(z, \mu_0, \sigma_0, \mu_1, \sigma_1) \mapsto (z^{-1}, -\mu_1, \sigma_1, -\mu_0, \sigma_0)$. -/
theorem approxLowerBound_inv (μ₀ σ₀ μ₁ σ₁ z : ℝ) :
    approxLowerBound (-μ₁) σ₁ (-μ₀) σ₀ z⁻¹ = approxLowerBound μ₀ σ₀ μ₁ σ₁ z := by
  rw [approxLowerBound_apply, approxLowerBound_apply, Real.log_inv, neg_neg,
    div_neg, div_neg, ← neg_div, ← neg_div, neg_sq, neg_sq]
  simp only [max_left_comm, max_comm]

/-! ### Proof of the asymptotic sample-budget lower bounds -/

/-- For every $\sigma_0 > 0$, `asymptoticHighLRObjective` attains a global maximum on
$[1, \infty)$. -/
theorem exists_isMaxOn_asymptoticHighLRObjective {μ₀ σ₀ z : ℝ} (hσ₀ : 0 < σ₀) :
    ∃ bStar ∈ Set.Ici (1 : ℝ), IsMaxOn (asymptoticHighLRObjective μ₀ σ₀ z) (Set.Ici 1) bStar := by
  have hcont : ContinuousOn (asymptoticHighLRObjective μ₀ σ₀ z) (Set.Ici 1) := by
    intro b hb
    have hb_pos : 0 < b := zero_lt_one.trans_le hb
    have hd : σ₀ * Real.sqrt b ≠ 0 := mul_ne_zero hσ₀.ne' (Real.sqrt_pos.mpr hb_pos).ne'
    have hc_arg : ContinuousAt (fun x : ℝ ↦ -(Real.log z + μ₀ * x) / (σ₀ * Real.sqrt x)) b :=
      (continuousAt_const.add (continuousAt_const.mul continuousAt_id)).neg.div
        (continuousAt_const.mul Real.continuous_sqrt.continuousAt) hd
    exact ((continuous_cdf_std_normal.continuousAt.comp hc_arg).div
      continuousAt_id hb_pos.ne').continuousWithinAt
  have hf1 : 0 < asymptoticHighLRObjective μ₀ σ₀ z 1 := by
    rw [asymptoticHighLRObjective_apply, div_one]
    exact TauCeti.Probability.cdf_gaussianReal_pos 0 one_ne_zero _
  refine exists_isMaxOn_Ici_of_continuousOn_of_upper 1 hcont le_rfl hf1 fun b hb ↦ ?_
  have hb_pos : 0 < b := zero_lt_one.trans_le hb
  exact div_le_div_of_nonneg_right
    (TauCeti.Probability.cdf_gaussianReal_lt_one 0 one_ne_zero _).le hb_pos.le

private lemma hasDerivAt_highLR_arg {μ₀ σ₀ z b : ℝ} (hσ₀ : 0 < σ₀) (hb : 0 < b) :
    HasDerivAt (fun x : ℝ ↦ -(Real.log z + μ₀ * x) / (σ₀ * Real.sqrt x))
      ((Real.log z - μ₀ * b) / (2 * σ₀ * b * Real.sqrt b)) b := by
  have hsb_pos : 0 < Real.sqrt b := Real.sqrt_pos.mpr hb
  have hd_ne : σ₀ * Real.sqrt b ≠ 0 := mul_ne_zero hσ₀.ne' hsb_pos.ne'
  have hnum : HasDerivAt (fun x : ℝ ↦ -(Real.log z + μ₀ * x)) (-μ₀) b :=
    (((hasDerivAt_id' b).const_mul μ₀).const_add (Real.log z)).fun_neg.congr_deriv (by ring)
  have hden : HasDerivAt (fun x : ℝ ↦ σ₀ * Real.sqrt x) (σ₀ / (2 * Real.sqrt b)) b :=
    (((hasDerivAt_id' b).sqrt hb.ne').const_mul σ₀).congr_deriv (by ring)
  refine (hnum.fun_div hden hd_ne).congr_deriv ?_
  have hsq : Real.sqrt b ^ 2 = b := Real.sq_sqrt hb.le
  field_simp [hσ₀.ne', hb.ne', hsb_pos.ne']
  linear_combination (-(Real.log z + μ₀ * b)) * hsq

/-- Exact derivative of `asymptoticHighLRObjective` with respect to the sample budget $b > 0$ for
$\sigma_0 > 0$. -/
theorem hasDerivAt_asymptoticHighLRObjective {μ₀ σ₀ z b : ℝ} (hσ₀ : 0 < σ₀) (hb : 0 < b) :
    HasDerivAt (asymptoticHighLRObjective μ₀ σ₀ z)
      ((gaussianPDFReal 0 1 (-(Real.log z + μ₀ * b) / (σ₀ * Real.sqrt b)) *
          ((Real.log z - μ₀ * b) / (2 * σ₀ * Real.sqrt b)) -
        cdf (gaussianReal 0 1) (-(Real.log z + μ₀ * b) / (σ₀ * Real.sqrt b))) / b ^ 2) b := by
  rw [asymptoticHighLRObjective_def]
  set u : ℝ → ℝ := fun x ↦ -(Real.log z + μ₀ * x) / (σ₀ * Real.sqrt x)
  have hu : HasDerivAt u ((Real.log z - μ₀ * b) / (2 * σ₀ * b * Real.sqrt b)) b :=
    hasDerivAt_highLR_arg hσ₀ hb
  have hcdf : HasDerivAt (fun x : ℝ ↦ cdf (gaussianReal 0 1) (u x))
      (gaussianPDFReal 0 1 (u b) * ((Real.log z - μ₀ * b) / (2 * σ₀ * b * Real.sqrt b))) b :=
    (TauCeti.Probability.hasDerivAt_cdf_gaussianReal 0 one_ne_zero (u b)).comp b hu
  refine (hcdf.fun_div (hasDerivAt_id' b) hb.ne').congr_deriv ?_
  have hsb_ne : Real.sqrt b ≠ 0 := (Real.sqrt_pos.mpr hb).ne'
  have hsimp : (Real.log z - μ₀ * b) / (2 * σ₀ * b * Real.sqrt b) * b =
      (Real.log z - μ₀ * b) / (2 * σ₀ * Real.sqrt b) := by
    field_simp [hb.ne', hσ₀.ne', hsb_ne]
  rw [mul_assoc, hsimp, mul_one]

/-- Pointwise `deriv` formula for `asymptoticHighLRObjective` at $b > 0$. -/
theorem deriv_asymptoticHighLRObjective {μ₀ σ₀ z b : ℝ} (hσ₀ : 0 < σ₀) (hb : 0 < b) :
    deriv (asymptoticHighLRObjective μ₀ σ₀ z) b =
      (gaussianPDFReal 0 1 (-(Real.log z + μ₀ * b) / (σ₀ * Real.sqrt b)) *
          ((Real.log z - μ₀ * b) / (2 * σ₀ * Real.sqrt b)) -
        cdf (gaussianReal 0 1) (-(Real.log z + μ₀ * b) / (σ₀ * Real.sqrt b))) / b ^ 2 :=
  (hasDerivAt_asymptoticHighLRObjective hσ₀ hb).deriv

/-- First-order stationarity characterization for `asymptoticHighLRObjective`: for $b > 0$,
$\sigma_0 > 0$, and $\log z - \mu_0 b > 0$, the derivative vanishes at $b$ if and only if
$\phi(u(b)) / \Phi(u(b)) = 2 \sigma_0 \sqrt{b} / (\log z - \mu_0 b)$ with
$u(b) = -(\log z + \mu_0 b) / (\sigma_0 \sqrt{b})$. -/
theorem deriv_asymptoticHighLRObjective_eq_zero_iff {μ₀ σ₀ z b : ℝ}
    (hσ₀ : 0 < σ₀) (hb : 0 < b) (hnum : 0 < Real.log z - μ₀ * b) :
    deriv (asymptoticHighLRObjective μ₀ σ₀ z) b = 0 ↔
      gaussianPDFReal 0 1 (-(Real.log z + μ₀ * b) / (σ₀ * Real.sqrt b)) /
        cdf (gaussianReal 0 1) (-(Real.log z + μ₀ * b) / (σ₀ * Real.sqrt b)) =
        2 * σ₀ * Real.sqrt b / (Real.log z - μ₀ * b) := by
  rw [deriv_asymptoticHighLRObjective hσ₀ hb]
  set u : ℝ := -(Real.log z + μ₀ * b) / (σ₀ * Real.sqrt b)
  set φ : ℝ := gaussianPDFReal 0 1 u
  set Φ : ℝ := cdf (gaussianReal 0 1) u
  have hΦ : 0 < Φ := TauCeti.Probability.cdf_gaussianReal_pos 0 one_ne_zero u
  have hb2 : b ^ 2 ≠ 0 := pow_ne_zero 2 hb.ne'
  have hden : 0 < 2 * σ₀ * Real.sqrt b := by positivity
  rw [div_eq_zero_iff, or_iff_left hb2, sub_eq_zero, ← mul_div_assoc, div_eq_iff hden.ne',
    div_eq_div_iff hΦ.ne' hnum.ne']
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

private lemma nonpos_of_hasDerivAt_of_isMaxOn_Ici {f : ℝ → ℝ} {a bStar d : ℝ}
    (hb : a ≤ bStar) (hmax : IsMaxOn f (Set.Ici a) bStar) (hd : HasDerivAt f d bStar) :
    d ≤ 0 := by
  let t : ℕ → ℝ := fun n ↦ ((n : ℝ) + 1)⁻¹
  have ht_pos : ∀ n : ℕ, 0 < t n := fun n ↦ by positivity
  have ht_lim : Tendsto t atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.congr fun n ↦ one_div ((n : ℝ) + 1)
  have ht_nhds : Tendsto t atTop (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨ht_lim, Filter.Eventually.of_forall fun n ↦ (ht_pos n).ne'⟩
  have hslope : Tendsto (fun n : ℕ ↦ (t n)⁻¹ * (f (bStar + t n) - f bStar)) atTop (𝓝 d) :=
    ((hasDerivAt_iff_tendsto_slope_zero.mp hd).comp ht_nhds).congr fun n ↦ by
      simp only [Function.comp_apply, smul_eq_mul]
  refine le_of_tendsto' hslope fun n ↦ ?_
  have hmem : bStar + t n ∈ Set.Ici a := hb.trans (le_add_of_nonneg_right (ht_pos n).le)
  exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr (ht_pos n).le) (sub_nonpos.mpr (hmax hmem))

/-- Strict quadratic inequality at any maximizer of `asymptoticHighLRObjective`: for $z > 1$ (so
$\log z > 0$), $\mu_0 < 0$, and $\sigma_0 > 0$, every maximizer $b^* \ge 1$ on $[1, \infty)$
satisfies $0 < \mu_0^2 (b^*)^2 + 2 \sigma_0^2 b^* - (\log z)^2$. -/
theorem pos_quadratic_of_isMaxOn_asymptoticHighLRObjective {μ₀ σ₀ z bStar : ℝ}
    (hz : 1 < z) (hμ₀ : μ₀ < 0) (hσ₀ : 0 < σ₀)
    (hbStar : bStar ∈ Set.Ici (1 : ℝ))
    (hmax : IsMaxOn (asymptoticHighLRObjective μ₀ σ₀ z) (Set.Ici 1) bStar) :
    0 < μ₀ ^ 2 * bStar ^ 2 + 2 * σ₀ ^ 2 * bStar - (Real.log z) ^ 2 := by
  have hb_pos : 0 < bStar := zero_lt_one.trans_le hbStar
  have hlog : 0 < Real.log z := Real.log_pos hz
  have hnum : 0 < Real.log z - μ₀ * bStar := by nlinarith
  have hd_nonpos : ((gaussianPDFReal 0 1 (-(Real.log z + μ₀ * bStar) / (σ₀ * Real.sqrt bStar)) *
        ((Real.log z - μ₀ * bStar) / (2 * σ₀ * Real.sqrt bStar)) -
      cdf (gaussianReal 0 1) (-(Real.log z + μ₀ * bStar) / (σ₀ * Real.sqrt bStar))) /
      bStar ^ 2) ≤ 0 :=
    nonpos_of_hasDerivAt_of_isMaxOn_Ici hbStar hmax
      (hasDerivAt_asymptoticHighLRObjective hσ₀ hb_pos)
  set u : ℝ := -(Real.log z + μ₀ * bStar) / (σ₀ * Real.sqrt bStar)
  set φ : ℝ := gaussianPDFReal 0 1 u
  set Φ : ℝ := cdf (gaussianReal 0 1) u
  have hΦ : 0 < Φ := TauCeti.Probability.cdf_gaussianReal_pos 0 one_ne_zero u
  have hsb_pos : 0 < Real.sqrt bStar := Real.sqrt_pos.mpr hb_pos
  have hden1 : 0 < σ₀ * Real.sqrt bStar := mul_pos hσ₀ hsb_pos
  have hden2 : 0 < 2 * σ₀ * Real.sqrt bStar := by positivity
  have hb2_pos : 0 < bStar ^ 2 := sq_pos_of_pos hb_pos
  have hsub_nonpos : φ * ((Real.log z - μ₀ * bStar) / (2 * σ₀ * Real.sqrt bStar)) - Φ ≤ 0 := by
    have hmul := mul_nonpos_of_nonpos_of_nonneg hd_nonpos hb2_pos.le
    rwa [div_mul_cancel₀ _ hb2_pos.ne'] at hmul
  have hfoc_le : φ / Φ ≤ 2 * σ₀ * Real.sqrt bStar / (Real.log z - μ₀ * bStar) := by
    rw [div_le_div_iff₀ hΦ hnum]
    have h1 : φ * (Real.log z - μ₀ * bStar) ≤ Φ * (2 * σ₀ * Real.sqrt bStar) := by
      rw [← div_le_iff₀ hden2, mul_div_assoc]
      linarith
    linarith
  have hmills : -u < φ / Φ := neg_lt_gaussianPDFReal_div_cdf u
  have hu_lt : (Real.log z + μ₀ * bStar) / (σ₀ * Real.sqrt bStar) <
      2 * σ₀ * Real.sqrt bStar / (Real.log z - μ₀ * bStar) := by
    have hneg_u : -u = (Real.log z + μ₀ * bStar) / (σ₀ * Real.sqrt bStar) := by
      dsimp only [u]
      ring
    rw [← hneg_u]
    exact hmills.trans_le hfoc_le
  have hcross : (Real.log z + μ₀ * bStar) * (Real.log z - μ₀ * bStar) <
      2 * σ₀ * Real.sqrt bStar * (σ₀ * Real.sqrt bStar) :=
    (div_lt_div_iff₀ hden1 hnum).mp hu_lt
  have hsq : Real.sqrt bStar * Real.sqrt bStar = bStar := Real.mul_self_sqrt hb_pos.le
  have hrhs : 2 * σ₀ * Real.sqrt bStar * (σ₀ * Real.sqrt bStar) = 2 * σ₀ ^ 2 * bStar := by
    linear_combination (2 * σ₀ ^ 2) * hsq
  nlinarith [hcross, hrhs]

/-- Positive quadratic-root lower bound: for $z > 1$ (equivalently $z > 0$ and $\log z > 0$),
$\mu_0 < 0$, and $\sigma_0 > 0$, every maximizer $b^* \ge 1$ of `asymptoticHighLRObjective` on
$[1, \infty)$ strictly exceeds the positive root
$(-\sigma_0^2 + \sqrt{\sigma_0^4 + \mu_0^2 (\log z)^2}) / \mu_0^2$ of
$\mu_0^2 b^2 + 2 \sigma_0^2 b - (\log z)^2 = 0$. -/
theorem div_add_sqrt_lt_of_isMaxOn_asymptoticHighLRObjective {μ₀ σ₀ z bStar : ℝ}
    (hz : 1 < z) (hμ₀ : μ₀ < 0) (hσ₀ : 0 < σ₀)
    (hbStar : bStar ∈ Set.Ici (1 : ℝ))
    (hmax : IsMaxOn (asymptoticHighLRObjective μ₀ σ₀ z) (Set.Ici 1) bStar) :
    (-σ₀ ^ 2 + Real.sqrt (σ₀ ^ 4 + μ₀ ^ 2 * (Real.log z) ^ 2)) / μ₀ ^ 2 < bStar := by
  have hquad := pos_quadratic_of_isMaxOn_asymptoticHighLRObjective hz hμ₀ hσ₀ hbStar hmax
  have hμ2 : 0 < μ₀ ^ 2 := sq_pos_of_neg hμ₀
  have hb_pos : 0 < bStar := zero_lt_one.trans_le hbStar
  have hlhs_pos : 0 < μ₀ ^ 2 * bStar + σ₀ ^ 2 := by positivity
  have hsq_lt : σ₀ ^ 4 + μ₀ ^ 2 * (Real.log z) ^ 2 < (μ₀ ^ 2 * bStar + σ₀ ^ 2) ^ 2 := by
    nlinarith [mul_pos hμ2 hquad]
  have hsqrt_lt : Real.sqrt (σ₀ ^ 4 + μ₀ ^ 2 * (Real.log z) ^ 2) < μ₀ ^ 2 * bStar + σ₀ ^ 2 :=
    (Real.sqrt_lt' hlhs_pos).mpr hsq_lt
  rw [div_lt_iff₀ hμ2]
  linarith

/-- Strict algebraic under-approximation of the positive quadratic root by the linear-constant
bound $-\log z / \mu_0 - \sigma_0^2 / \mu_0^2$ for $\mu_0 < 0$ and $\sigma_0 > 0$. -/
theorem neg_log_div_sub_lt_div_add_sqrt {μ₀ σ₀ : ℝ} (z : ℝ) (hμ₀ : μ₀ < 0) (hσ₀ : 0 < σ₀) :
    -Real.log z / μ₀ - σ₀ ^ 2 / μ₀ ^ 2 <
      (-σ₀ ^ 2 + Real.sqrt (σ₀ ^ 4 + μ₀ ^ 2 * (Real.log z) ^ 2)) / μ₀ ^ 2 := by
  have hμ_ne : μ₀ ≠ 0 := hμ₀.ne
  have hμ2 : 0 < μ₀ ^ 2 := sq_pos_of_neg hμ₀
  have hσ4 : 0 < σ₀ ^ 4 := by positivity
  have hrad_lt : -μ₀ * Real.log z < Real.sqrt (σ₀ ^ 4 + μ₀ ^ 2 * (Real.log z) ^ 2) := by
    have hsq : (-μ₀ * Real.log z) ^ 2 < σ₀ ^ 4 + μ₀ ^ 2 * (Real.log z) ^ 2 := by nlinarith
    exact (le_abs_self (-μ₀ * Real.log z)).trans_lt
      (by rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_lt_sqrt (sq_nonneg _) hsq)
  have hrew : -Real.log z / μ₀ - σ₀ ^ 2 / μ₀ ^ 2 = (-σ₀ ^ 2 - μ₀ * Real.log z) / μ₀ ^ 2 := by
    field_simp [hμ_ne]
    ring
  rw [hrew]
  exact div_lt_div_of_pos_right (by linarith) hμ2

/-- **Strict asymptotic high-likelihood-ratio maximizer lower bound**: for every $z > 0$,
$\mu_0 < 0$, and $\sigma_0 > 0$, every maximizer $b^* \ge 1$ of `asymptoticHighLRObjective` on
$[1, \infty)$ satisfies $-\log z / \mu_0 - \sigma_0^2 / \mu_0^2 < b^*$. -/
theorem lt_of_isMaxOn_asymptoticHighLRObjective {μ₀ σ₀ z bStar : ℝ}
    (hz : 0 < z) (hμ₀ : μ₀ < 0) (hσ₀ : 0 < σ₀)
    (hbStar : bStar ∈ Set.Ici (1 : ℝ))
    (hmax : IsMaxOn (asymptoticHighLRObjective μ₀ σ₀ z) (Set.Ici 1) bStar) :
    -Real.log z / μ₀ - σ₀ ^ 2 / μ₀ ^ 2 < bStar := by
  rcases lt_or_ge 1 z with hz1 | hz1
  · exact (neg_log_div_sub_lt_div_add_sqrt z hμ₀ hσ₀).trans
      (div_add_sqrt_lt_of_isMaxOn_asymptoticHighLRObjective hz1 hμ₀ hσ₀ hbStar hmax)
  · have hlog : Real.log z ≤ 0 := Real.log_nonpos hz.le hz1
    have hterm1 : -Real.log z / μ₀ ≤ 0 :=
      div_nonpos_of_nonneg_of_nonpos (neg_nonneg.mpr hlog) hμ₀.le
    have hterm2 : 0 < σ₀ ^ 2 / μ₀ ^ 2 := div_pos (sq_pos_of_pos hσ₀) (sq_pos_of_neg hμ₀)
    have hb1 : (1 : ℝ) ≤ bStar := hbStar
    linarith

/-- **Asymptotic high-likelihood-ratio maximizer lower bound**: for every $z > 0$, $\mu_0 < 0$, and
$\sigma_0 > 0$, every maximizer $b^* \ge 1$ of `asymptoticHighLRObjective` on $[1, \infty)$
satisfies $-\log z / \mu_0 - \sigma_0^2 / \mu_0^2 \le b^*$. -/
theorem le_of_isMaxOn_asymptoticHighLRObjective {μ₀ σ₀ z bStar : ℝ}
    (hz : 0 < z) (hμ₀ : μ₀ < 0) (hσ₀ : 0 < σ₀)
    (hbStar : bStar ∈ Set.Ici (1 : ℝ))
    (hmax : IsMaxOn (asymptoticHighLRObjective μ₀ σ₀ z) (Set.Ici 1) bStar) :
    -Real.log z / μ₀ - σ₀ ^ 2 / μ₀ ^ 2 ≤ bStar :=
  (lt_of_isMaxOn_asymptoticHighLRObjective hz hμ₀ hσ₀ hbStar hmax).le

/-- For every $\sigma_1 > 0$, `asymptoticLowLRObjective` attains a global maximum on
$[1, \infty)$. -/
theorem exists_isMaxOn_asymptoticLowLRObjective {μ₁ σ₁ z : ℝ} (hσ₁ : 0 < σ₁) :
    ∃ bStar ∈ Set.Ici (1 : ℝ), IsMaxOn (asymptoticLowLRObjective μ₁ σ₁ z) (Set.Ici 1) bStar := by
  have heq : asymptoticLowLRObjective μ₁ σ₁ z = asymptoticHighLRObjective (-μ₁) σ₁ z⁻¹ :=
    funext (asymptoticLowLRObjective_eq_asymptoticHighLRObjective_inv μ₁ σ₁ z)
  rw [heq]
  exact exists_isMaxOn_asymptoticHighLRObjective hσ₁

/-- **Strict asymptotic low-likelihood-ratio maximizer lower bound**: for every $z > 0$,
$\mu_1 > 0$, and $\sigma_1 > 0$, every maximizer $b^* \ge 1$ of `asymptoticLowLRObjective` on
$[1, \infty)$ satisfies $-\log z / \mu_1 - \sigma_1^2 / \mu_1^2 < b^*$. -/
theorem lt_of_isMaxOn_asymptoticLowLRObjective {μ₁ σ₁ z bStar : ℝ}
    (hz : 0 < z) (hμ₁ : 0 < μ₁) (hσ₁ : 0 < σ₁)
    (hbStar : bStar ∈ Set.Ici (1 : ℝ))
    (hmax : IsMaxOn (asymptoticLowLRObjective μ₁ σ₁ z) (Set.Ici 1) bStar) :
    -Real.log z / μ₁ - σ₁ ^ 2 / μ₁ ^ 2 < bStar := by
  have heq : asymptoticLowLRObjective μ₁ σ₁ z = asymptoticHighLRObjective (-μ₁) σ₁ z⁻¹ :=
    funext (asymptoticLowLRObjective_eq_asymptoticHighLRObjective_inv μ₁ σ₁ z)
  rw [heq] at hmax
  have hlt := lt_of_isMaxOn_asymptoticHighLRObjective
    (inv_pos.mpr hz) (neg_neg_of_pos hμ₁) hσ₁ hbStar hmax
  rwa [Real.log_inv, neg_neg, div_neg, ← neg_div, neg_sq] at hlt

/-- **Asymptotic low-likelihood-ratio maximizer lower bound**: for every $z > 0$, $\mu_1 > 0$, and
$\sigma_1 > 0$, every maximizer $b^* \ge 1$ of `asymptoticLowLRObjective` on $[1, \infty)$
satisfies $-\log z / \mu_1 - \sigma_1^2 / \mu_1^2 \le b^*$. -/
theorem le_of_isMaxOn_asymptoticLowLRObjective {μ₁ σ₁ z bStar : ℝ}
    (hz : 0 < z) (hμ₁ : 0 < μ₁) (hσ₁ : 0 < σ₁)
    (hbStar : bStar ∈ Set.Ici (1 : ℝ))
    (hmax : IsMaxOn (asymptoticLowLRObjective μ₁ σ₁ z) (Set.Ici 1) bStar) :
    -Real.log z / μ₁ - σ₁ ^ 2 / μ₁ ^ 2 ≤ bStar :=
  (lt_of_isMaxOn_asymptoticLowLRObjective hz hμ₁ hσ₁ hbStar hmax).le

/-- Combined lower-bound theorem: for $z > 0$, $\mu_0 < 0 < \mu_1$, and $\sigma_0, \sigma_1 > 0$,
`approxLowerBound` is bounded above by $\max\{b_1^*, b_0^*\}$ for any maximizers $b_0^* \ge 1$ of
`asymptoticHighLRObjective` and $b_1^* \ge 1$ of `asymptoticLowLRObjective` on $[1, \infty)$. -/
theorem approxLowerBound_le_max_of_isMaxOn {μ₀ σ₀ μ₁ σ₁ z b₀ b₁ : ℝ}
    (hz : 0 < z) (hμ₀ : μ₀ < 0) (hσ₀ : 0 < σ₀) (hμ₁ : 0 < μ₁) (hσ₁ : 0 < σ₁)
    (hb₀ : b₀ ∈ Set.Ici (1 : ℝ))
    (hmax₀ : IsMaxOn (asymptoticHighLRObjective μ₀ σ₀ z) (Set.Ici 1) b₀)
    (hb₁ : b₁ ∈ Set.Ici (1 : ℝ))
    (hmax₁ : IsMaxOn (asymptoticLowLRObjective μ₁ σ₁ z) (Set.Ici 1) b₁) :
    approxLowerBound μ₀ σ₀ μ₁ σ₁ z ≤ max b₁ b₀ := by
  rw [approxLowerBound_apply]
  exact max_le_max
    (max_le (le_of_isMaxOn_asymptoticLowLRObjective hz hμ₁ hσ₁ hb₁ hmax₁) hb₁)
    (le_of_isMaxOn_asymptoticHighLRObjective hz hμ₀ hσ₀ hb₀ hmax₀)

end Papers.arxiv_2605_31465
