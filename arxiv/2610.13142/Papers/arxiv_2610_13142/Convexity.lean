module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yoshiaki Inoue, Michel Mandjes, Liron
   Ravner, "Structure-Aware Online Optimization of the Age of Information with Unknown System
   Statistics", arXiv:2610.13142 (v1), https://arxiv.org/abs/2610.13142. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_13142.AoIModel
public import PaperLib.Probability.Queueing.PollaczekKhinchin
public import PaperLib.Probability.Queueing.MG1BusyTransform
public import PaperLib.Probability.Queueing.MG1BusyPeriod

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import TauCeti.Probability.Distributions.Exponential.Basic

/-!
# Strict Convexity and Parametric Gradients of Stationary Mean AoI in $M/GI/1$ Queues

This module formalizes the stationary mean Age of Information (AoI) formulas, finite-dimensional
parametric gradient representations, Laplace–Stieltjes moment-exponential inequalities, and strict
convexity theorems for both the dedicated-channel FCFS $M/GI/1$ queue (Example 1, Theorem 2, and
Appendix A Lemma 10) and the FCFS $M+M/GI/1$ queue with an unknown background Poisson arrival
stream (Example 2, Theorem 6, and Appendix B Corollary 11) under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2610_13142.sq_sub_one_mul_exp_neg_le`,
  `Papers.arxiv_2610_13142.integral_mul_exp_neg_le_mul_integral`,
  `Papers.arxiv_2610_13142.lem_ineq_first`, `Papers.arxiv_2610_13142.lem_ineq_second`,
  `Papers.arxiv_2610_13142.lem_ineq`:
  pointwise linear upper bound $(y^2 - 1)e^{-y} \le 2 e^{-1}(y - 1)$ on $[0, \infty)$, Chebyshev
  anti-comonotonic covariance inequality $\mathbb{E}[Y e^{-Y}] \le \mathbb{E}[Y]\mathbb{E}[e^{-Y}]$,
  and Lemma 10 bounds $\mathbb{E}[Y e^{-Y}] \le \mathbb{E}[e^{-Y}]$ and
  $\mathbb{E}[Y^2 e^{-Y}] \le \mathbb{E}[e^{-Y}]$ for $Y \ge 0$ a.s. with $\mathbb{E}[Y] \le 1$.
* `Papers.arxiv_2610_13142.fcfsMeanAoI`, `Papers.arxiv_2610_13142.fcfsPsi`,
  `Papers.arxiv_2610_13142.fcfsPhi`, `Papers.arxiv_2610_13142.fcfsTrueParam`,
  `Papers.arxiv_2610_13142.fcfsGrad`, `Papers.arxiv_2610_13142.hasDerivAt_fcfsMeanAoI`,
  `Papers.arxiv_2610_13142.contDiffOn_fcfsMeanAoI`,
  `Papers.arxiv_2610_13142.thm_FD_convex_region`, `Papers.arxiv_2610_13142.thm_FD_convex`:
  stationary mean AoI, $\psi + \phi$ decomposition, four-parameter representation, exact
  differentiation, $C^1$ regularity, and strict convexity on the subcritical region (Theorem 2).
* `Papers.arxiv_2610_13142.cor_zeta_ineq_1`, `Papers.arxiv_2610_13142.cor_zeta_ineq_2`,
  `Papers.arxiv_2610_13142.cor_zeta_ineq`:
  busy-period Laplace–Stieltjes derivative inequalities $\zeta + \lambda \zeta' \ge 0$ and
  $\zeta - \lambda^2 \zeta'' \ge 0$ under $(\lambda + \lambda_{\mathrm{bg}})\mathbb{E}[H] < 1$
  (Corollary 11).
* `Papers.arxiv_2610_13142.bgMeanAoI`, `Papers.arxiv_2610_13142.bgPsi`,
  `Papers.arxiv_2610_13142.bgPhi`, `Papers.arxiv_2610_13142.bgTrueParam5`,
  `Papers.arxiv_2610_13142.bgGrad5`, `Papers.arxiv_2610_13142.bgTrueParam3`,
  `Papers.arxiv_2610_13142.bgGrad3`, `Papers.arxiv_2610_13142.bgTrueParam1`,
  `Papers.arxiv_2610_13142.bgGradScalar`, `Papers.arxiv_2610_13142.bgGradReduced`,
  `Papers.arxiv_2610_13142.hasDerivAt_bgMeanAoI`,
  `Papers.arxiv_2610_13142.contDiffOn_bgMeanAoI`,
  `Papers.arxiv_2610_13142.thm_FB_convex_region`, `Papers.arxiv_2610_13142.thm_FB_convex`:
  stationary mean AoI with background traffic, 5-parameter, 3-parameter, and 1-parameter gradient
  representations, Takács implicit-derivative and busy-period identities, $C^1$ regularity, and
  strict convexity on the subcritical stability region (Theorem 6).
* `Papers.arxiv_2610_13142.not_convexOn_bgMeanAoI_unadjusted_Ioo`,
  `Papers.arxiv_2610_13142.not_strictConvexOn_bgMeanAoI_unadjusted_Ioo`:
  counterexample for `expMeasure 1` with $\lambda_{\mathrm{bg}} = 1/2$ refuting convexity of the
  algebraic formula `\eqref{eq:EA_bg}` on the unadjusted interval $(0, 1/\mathbb{E}[H])$.

## Source correspondence

* `arXiv:2610.13142v1`, Section II-C, Examples 1 and 2 (`\eqref{eq:EA}`, `\eqref{eq:psi_grad-0}`,
  `\eqref{eq:f_H'-def}`, `\eqref{eq:stability}`, `\eqref{eq:EA_bg}`, `\eqref{eq:Ex2FP}`,
  `\eqref{eq:zeta-by-f_B_bg}`): `fcfsMeanAoI`, `fcfsTrueParam`, `fcfsGrad`, `bgMeanAoI`,
  `bgTrueParam5`, `bgGrad5`, `zeta_fixedPoint`, and `zeta_eq_busyPeriod_serviceLaplace`.
* `arXiv:2610.13142v1`, Section IV-A Theorem 2 and Appendix A Lemma 10
  (`\label{lem:ineq}`, `\eqref{eq:YexpY-bound}`, `\eqref{eq:Y2expY-bound}`, `\eqref{eq:linear-UB}`,
  `\eqref{eq:psi-phi-def}`): `sq_sub_one_mul_exp_neg_le`, `lem_ineq`, `fcfsPsi`, `fcfsPhi`,
  `thm_FD_convex_region`, and `thm_FD_convex`.
* `arXiv:2610.13142v1`, Section IV-B Theorem 6 (`\label{thm:FB_convex}`,
  `\eqref{eq:zeta_lambda_prime}`, $g^\circ$) and Appendix B Corollary 11 (`\eqref{eq:zeta-ineq-1}`,
  `\eqref{eq:zeta-ineq-2}`): `cor_zeta_ineq`, `bgTrueParam3`, `bgGrad3`, `bgGradScalar`,
  `bgGradReduced`, `thm_FB_convex_region`, and `thm_FB_convex`.

## Formalization notes

* In `arXiv:2610.13142v1`, Section IV-B, Theorem 6 (`\label{thm:FB_convex}`,
  `AoI_Opt_main.tex:1226–1228`), the domain of strict convexity of the background-traffic mean AoI
  formula `\eqref{eq:EA_bg}` is written as $\lambda \in (0, 1/\mathbb{E}[H])$ rather than the
  subcritical stability interval $\lambda \in (0, 1/\mathbb{E}[H] - \lambda_{\mathrm{bg}})$
  defined by `\eqref{eq:stability}` ($(\lambda + \lambda_{\mathrm{bg}})\mathbb{E}[H] < 1$, used
  explicitly in Appendix B and in the feasible parameter set
  $\Theta_\epsilon = [0, 1/\mathbb{E}[H] - \epsilon - \lambda_{\max}]$ right after Theorem 6). For
  $\mu_H = \mathrm{Exp}(1)$ ($\mathbb{E}[H] = 1$, $\mathbb{E}[H^2] = 2$) and
  $\lambda_{\mathrm{bg}} = 1/2 > 0$, the formula `\eqref{eq:EA_bg}` has a vertical asymptote at
  $\lambda = 1/2$ and is smooth and strictly concave on $(1/2, 1) \subseteq (0, 1/\mathbb{E}[H])$,
  as witnessed at the pole-free points $15/28, 3/4, 51/55 \in (1/2, 1)$ in
  `not_convexOn_bgMeanAoI_unadjusted_Ioo`. Theorems `thm_FB_convex_region` and `thm_FB_convex`
  establish strict convexity on the sharp stability region
  $\{\lambda > 0 \mid (\lambda + \lambda_{\mathrm{bg}})\mathbb{E}[H] < 1\} =
  (0, 1/\mathbb{E}[H] - \lambda_{\mathrm{bg}})$.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped Topology MeasureTheory

namespace Papers.arxiv_2610_13142

/-! ### Appendix A, Lemma 10: Exponential-Moment and Covariance Inequalities -/

private lemma hasDerivAt_add_one_mul_exp_neg (y : ℝ) :
    HasDerivAt (fun t : ℝ ↦ (t + 1) * Real.exp (-t)) (-y * Real.exp (-y)) y := by
  have h1 : HasDerivAt (fun t : ℝ ↦ t + 1) 1 y := (hasDerivAt_id y).add_const 1
  have h2 : HasDerivAt (fun t : ℝ ↦ Real.exp (-t)) (-Real.exp (-y)) y := by
    simpa using (hasDerivAt_id y).neg.exp
  exact (h1.mul h2).congr_deriv (by ring)

private lemma antitoneOn_add_one_mul_exp_neg :
    AntitoneOn (fun t : ℝ ↦ (t + 1) * Real.exp (-t)) (Set.Ici 0) := by
  have hcont : ContinuousOn (fun t : ℝ ↦ (t + 1) * Real.exp (-t)) (Set.Ici 0) :=
    ((continuous_id.add continuous_const).mul
      (Real.continuous_exp.comp continuous_neg)).continuousOn
  refine antitoneOn_of_deriv_nonpos (convex_Ici 0) hcont
    (fun y _ ↦ (hasDerivAt_add_one_mul_exp_neg y).differentiableAt.differentiableWithinAt) ?_
  intro y hy
  have hy0 : 0 ≤ y := le_of_lt (by simpa [interior_Ici] using hy)
  rw [(hasDerivAt_add_one_mul_exp_neg y).deriv]
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hy0) (Real.exp_pos _).le

/-- Pointwise linear upper bound `(y^2 - 1) e^{-y} ≤ 2 e^{-1} (y - 1)` for all `y ≥ 0`
(`\eqref{eq:linear-UB}` in the proof of Lemma 10). -/
theorem sq_sub_one_mul_exp_neg_le {y : ℝ} (hy : 0 ≤ y) :
    (y ^ 2 - 1) * Real.exp (-y) ≤ 2 * Real.exp (-1) * (y - 1) := by
  rw [show (y ^ 2 - 1) * Real.exp (-y) = ((y + 1) * Real.exp (-y)) * (y - 1) by ring]
  have h1 : (1 : ℝ) ∈ Set.Ici (0 : ℝ) := zero_le_one
  have hy_mem : y ∈ Set.Ici (0 : ℝ) := hy
  have hval : ((1 : ℝ) + 1) * Real.exp (-(1 : ℝ)) = 2 * Real.exp (-1) := by ring
  rcases le_total y 1 with hle | hge
  · have hanti := antitoneOn_add_one_mul_exp_neg hy_mem h1 hle
    dsimp only at hanti; rw [hval] at hanti
    exact mul_le_mul_of_nonpos_right hanti (sub_nonpos.mpr hle)
  · have hanti := antitoneOn_add_one_mul_exp_neg h1 hy_mem hge
    dsimp only at hanti; rw [hval] at hanti
    exact mul_le_mul_of_nonneg_right hanti (sub_nonneg.mpr hge)

private lemma integrable_exp_neg_of_ae_nonneg {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Y : Ω → ℝ} (hY_nn : 0 ≤ᵐ[P] Y)
    (hY_meas : AEStronglyMeasurable Y P) : Integrable (fun ω ↦ Real.exp (-Y ω)) P := by
  refine Integrable.of_bound (Real.continuous_exp.comp_aestronglyMeasurable hY_meas.neg) 1 ?_
  filter_upwards [hY_nn] with ω hω
  simp only [Pi.zero_apply] at hω
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]; linarith

private lemma integrable_mul_exp_neg_of_ae_nonneg {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y : Ω → ℝ} (hY_nn : 0 ≤ᵐ[P] Y) (hY_int : Integrable Y P) :
    Integrable (fun ω ↦ Y ω * Real.exp (-Y ω)) P := by
  refine hY_int.mono' (hY_int.aestronglyMeasurable.mul
    (Real.continuous_exp.comp_aestronglyMeasurable hY_int.aestronglyMeasurable.neg)) ?_
  filter_upwards [hY_nn] with ω hω
  simp only [Pi.zero_apply] at hω
  rw [norm_mul, Real.norm_of_nonneg hω, Real.norm_of_nonneg (Real.exp_pos _).le]
  exact mul_le_of_le_one_right hω (Real.exp_le_one_iff.mpr (by linarith))

private lemma sq_mul_exp_neg_le_four {y : ℝ} (hy : 0 ≤ y) : y ^ 2 * Real.exp (-y) ≤ 4 := by
  have h1 : y / 2 ≤ Real.exp (y / 2) := by linarith [Real.add_one_le_exp (y / 2)]
  have h2 : (y / 2) ^ 2 ≤ Real.exp (y / 2) ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
  rw [show Real.exp (y / 2) ^ 2 = Real.exp y by rw [sq, ← Real.exp_add]; ring_nf] at h2
  calc y ^ 2 * Real.exp (-y) ≤ (4 * Real.exp y) * Real.exp (-y) :=
        mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
    _ = 4 * (Real.exp y * Real.exp (-y)) := by ring
    _ = 4 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]

private lemma integrable_sq_mul_exp_neg_of_ae_nonneg {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Y : Ω → ℝ} (hY_nn : 0 ≤ᵐ[P] Y)
    (hY_meas : AEStronglyMeasurable Y P) : Integrable (fun ω ↦ Y ω ^ 2 * Real.exp (-Y ω)) P := by
  refine Integrable.of_bound
    ((hY_meas.pow 2).mul (Real.continuous_exp.comp_aestronglyMeasurable hY_meas.neg)) 4 ?_
  filter_upwards [hY_nn] with ω hω
  rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (Real.exp_pos _).le)]
  exact sq_mul_exp_neg_le_four hω

private lemma sub_mul_exp_neg_sub_nonpos (y z : ℝ) :
    (y - z) * (Real.exp (-y) - Real.exp (-z)) ≤ 0 := by
  rcases le_total y z with h | h
  · exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h)
      (sub_nonneg.mpr (Real.exp_le_exp.mpr (neg_le_neg h)))
  · exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr h)
      (sub_nonpos.mpr (Real.exp_le_exp.mpr (neg_le_neg h)))

/-- Chebyshev covariance inequality for `Y` and `e^{-Y}`: for any a.s. nonnegative integrable
random variable `Y` on a probability space, `E[Y e^{-Y}] ≤ E[Y] E[e^{-Y}]`. -/
theorem integral_mul_exp_neg_le_mul_integral {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Y : Ω → ℝ} (hY_nn : 0 ≤ᵐ[P] Y) (hY_int : Integrable Y P) :
    (∫ ω, Y ω * Real.exp (-Y ω) ∂P) ≤ (∫ ω, Y ω ∂P) * (∫ ω, Real.exp (-Y ω) ∂P) := by
  have hE_int := integrable_exp_neg_of_ae_nonneg hY_nn hY_int.aestronglyMeasurable
  have hYE_int := integrable_mul_exp_neg_of_ae_nonneg hY_nn hY_int
  let mY : ℝ := ∫ ω, Y ω ∂P; let mE : ℝ := ∫ ω, Real.exp (-Y ω) ∂P
  let mYE : ℝ := ∫ ω, Y ω * Real.exp (-Y ω) ∂P
  have hpoint : ∀ y : ℝ, y * Real.exp (-y) + mYE ≤ y * mE + mY * Real.exp (-y) := fun y ↦ by
    have hsub_int1 : Integrable (fun ω ↦ y * Real.exp (-y) - y * Real.exp (-Y ω)) P :=
      (integrable_const _).sub (hE_int.const_mul y)
    have hsub_int2 : Integrable (fun ω ↦ Real.exp (-y) * Y ω - Y ω * Real.exp (-Y ω)) P :=
      (hY_int.const_mul (Real.exp (-y))).sub hYE_int
    have hnonpos : ∫ ω, (y - Y ω) * (Real.exp (-y) - Real.exp (-Y ω)) ∂P ≤ 0 :=
      integral_nonpos fun ω ↦ sub_mul_exp_neg_sub_nonpos y (Y ω)
    rw [show (fun ω ↦ (y - Y ω) * (Real.exp (-y) - Real.exp (-Y ω))) =
      fun ω ↦ (y * Real.exp (-y) - y * Real.exp (-Y ω)) -
        (Real.exp (-y) * Y ω - Y ω * Real.exp (-Y ω)) by ext ω; ring,
      integral_sub hsub_int1 hsub_int2,
      integral_sub (integrable_const _) (hE_int.const_mul y),
      integral_sub (hY_int.const_mul (Real.exp (-y))) hYE_int,
      integral_const, probReal_univ, one_smul, integral_const_mul, integral_const_mul] at hnonpos
    linarith
  have hIntL : Integrable (fun ω ↦ Y ω * Real.exp (-Y ω) + mYE) P :=
    hYE_int.add (integrable_const mYE)
  have hIntR : Integrable (fun ω ↦ Y ω * mE + mY * Real.exp (-Y ω)) P :=
    (hY_int.mul_const mE).add (hE_int.const_mul mY)
  have hmono : (∫ ω, Y ω * Real.exp (-Y ω) + mYE ∂P) ≤
      ∫ ω, Y ω * mE + mY * Real.exp (-Y ω) ∂P :=
    integral_mono hIntL hIntR fun ω ↦ hpoint (Y ω)
  rw [integral_add hYE_int (integrable_const mYE),
    integral_add (hY_int.mul_const mE) (hE_int.const_mul mY),
    integral_const, probReal_univ, one_smul, integral_mul_const, integral_const_mul] at hmono
  linarith

/-- First inequality of Lemma 10 (`\eqref{eq:YexpY-bound}`): for any a.s. nonnegative integrable
random variable `Y` with `E[Y] ≤ 1`, `E[Y e^{-Y}] ≤ E[e^{-Y}]`. -/
theorem lem_ineq_first {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Y : Ω → ℝ} (hY_nn : 0 ≤ᵐ[P] Y) (hY_int : Integrable Y P)
    (hY_le : ∫ ω, Y ω ∂P ≤ 1) :
    (∫ ω, Y ω * Real.exp (-Y ω) ∂P) ≤ ∫ ω, Real.exp (-Y ω) ∂P := by
  calc (∫ ω, Y ω * Real.exp (-Y ω) ∂P) ≤ (∫ ω, Y ω ∂P) * (∫ ω, Real.exp (-Y ω) ∂P) :=
        integral_mul_exp_neg_le_mul_integral hY_nn hY_int
    _ ≤ 1 * ∫ ω, Real.exp (-Y ω) ∂P :=
        mul_le_mul_of_nonneg_right hY_le (integral_nonneg fun _ ↦ (Real.exp_pos _).le)
    _ = ∫ ω, Real.exp (-Y ω) ∂P := one_mul _

/-- Second inequality of Lemma 10 (`\eqref{eq:Y2expY-bound}`): for any a.s. nonnegative integrable
random variable `Y` with `E[Y] ≤ 1`, `E[Y^2 e^{-Y}] ≤ E[e^{-Y}]`. -/
theorem lem_ineq_second {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Y : Ω → ℝ} (hY_nn : 0 ≤ᵐ[P] Y) (hY_int : Integrable Y P)
    (hY_le : ∫ ω, Y ω ∂P ≤ 1) :
    (∫ ω, Y ω ^ 2 * Real.exp (-Y ω) ∂P) ≤ ∫ ω, Real.exp (-Y ω) ∂P := by
  have hE_int := integrable_exp_neg_of_ae_nonneg hY_nn hY_int.aestronglyMeasurable
  have hY2E_int := integrable_sq_mul_exp_neg_of_ae_nonneg hY_nn hY_int.aestronglyMeasurable
  have heq : (fun ω ↦ (Y ω ^ 2 - 1) * Real.exp (-Y ω)) =
      fun ω ↦ Y ω ^ 2 * Real.exp (-Y ω) - Real.exp (-Y ω) := by ext ω; ring
  have hL_int : Integrable (fun ω ↦ (Y ω ^ 2 - 1) * Real.exp (-Y ω)) P :=
    heq ▸ hY2E_int.sub hE_int
  have hR_int : Integrable (fun ω ↦ 2 * Real.exp (-1) * (Y ω - 1)) P :=
    (hY_int.sub (integrable_const 1)).const_mul (2 * Real.exp (-1))
  have hae : (fun ω ↦ (Y ω ^ 2 - 1) * Real.exp (-Y ω)) ≤ᵐ[P]
      fun ω ↦ 2 * Real.exp (-1) * (Y ω - 1) := by
    filter_upwards [hY_nn] with ω hω using sq_sub_one_mul_exp_neg_le hω
  have hint_le := integral_mono_ae hL_int hR_int hae
  rw [heq, integral_sub hY2E_int hE_int, integral_const_mul,
    integral_sub hY_int (integrable_const 1), integral_const, probReal_univ, one_smul] at hint_le
  have hnonpos : 2 * Real.exp (-1) * ((∫ ω, Y ω ∂P) - 1) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr hY_le)
  linarith

/-- **Lemma 10**: for any a.s. nonnegative integrable random variable `Y` on a
probability space with `E[Y] ≤ 1`, both `E[Y e^{-Y}] ≤ E[e^{-Y}]` and
`E[Y^2 e^{-Y}] ≤ E[e^{-Y}]` hold. -/
theorem lem_ineq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Y : Ω → ℝ} (hY_nn : 0 ≤ᵐ[P] Y) (hY_int : Integrable Y P)
    (hY_le : ∫ ω, Y ω ∂P ≤ 1) :
    (∫ ω, Y ω * Real.exp (-Y ω) ∂P) ≤ ∫ ω, Real.exp (-Y ω) ∂P ∧
      (∫ ω, Y ω ^ 2 * Real.exp (-Y ω) ∂P) ≤ ∫ ω, Real.exp (-Y ω) ∂P :=
  ⟨lem_ineq_first hY_nn hY_int hY_le, lem_ineq_second hY_nn hY_int hY_le⟩

/-! ### Shared Moment, Laplace–Stieltjes, and Second-Derivative Convexity Helpers -/

private lemma ae_nonneg_of_Iio_zero_eq_zero {μ : Measure ℝ} (hsupp : μ (Set.Iio 0) = 0) :
    ∀ᵐ u ∂μ, 0 ≤ u := by
  rwa [ae_iff, show {u : ℝ | ¬ (0 : ℝ) ≤ u} = Set.Iio 0 by ext u; simp]

private lemma integral_id_nonneg_of_Iio_zero {μ : Measure ℝ} (hsupp : μ (Set.Iio 0) = 0) :
    0 ≤ ∫ u, u ∂μ :=
  integral_nonneg_of_ae (ae_nonneg_of_Iio_zero_eq_zero hsupp)

private lemma sq_integral_le_integral_sq {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hH2 : MemLp id 2 μ) : (∫ h, h ∂μ) ^ 2 ≤ ∫ h, h ^ 2 ∂μ := by
  have hH1 : Integrable (fun h : ℝ ↦ h) μ := hH2.integrable one_le_two
  have hHsq : Integrable (fun h : ℝ ↦ h ^ 2) μ := by simpa [sq] using hH2.integrable_sq
  let m₁ : ℝ := ∫ h, h ∂μ
  have hsub_int : Integrable (fun h : ℝ ↦ h ^ 2 - 2 * m₁ * h) μ :=
    hHsq.sub (hH1.const_mul (2 * m₁))
  have hnn : 0 ≤ ∫ h, (h - m₁) ^ 2 ∂μ := integral_nonneg fun h ↦ sq_nonneg (h - m₁)
  rw [show (fun h : ℝ ↦ (h - m₁) ^ 2) = fun h ↦ (h ^ 2 - 2 * m₁ * h) + m₁ ^ 2 by ext h; ring,
    integral_add hsub_int (integrable_const (m₁ ^ 2)),
    integral_sub hHsq (hH1.const_mul (2 * m₁)), integral_const_mul, integral_const,
    probReal_univ, one_smul] at hnn
  dsimp only [m₁] at hnn; nlinarith

private lemma serviceLaplace_deriv_ineqs {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hsupp : μ (Set.Iio 0) = 0) (h1 : Integrable id μ) {lam : ℝ} (hlam : 0 ≤ lam)
    (hrho : lam * ∫ u, u ∂μ ≤ 1) :
    0 ≤ serviceLaplace μ lam + lam * serviceLaplaceDeriv1 μ lam ∧
      0 ≤ serviceLaplace μ lam - lam ^ 2 * serviceLaplaceDeriv2 μ lam := by
  have hY_nn : 0 ≤ᵐ[μ] fun u : ℝ ↦ lam * u := by
    filter_upwards [ae_nonneg_of_Iio_zero_eq_zero hsupp] with u hu using mul_nonneg hlam hu
  have hY_le : ∫ u, lam * u ∂μ ≤ 1 := by rwa [integral_const_mul]
  obtain ⟨hb1, hb2⟩ := lem_ineq hY_nn (h1.const_mul lam) hY_le
  have hD1 : (∫ u, (lam * u) * Real.exp (-(lam * u)) ∂μ) = -lam * serviceLaplaceDeriv1 μ lam := by
    rw [serviceLaplaceDeriv1_apply, mul_neg, neg_mul, neg_neg, ← integral_const_mul]
    congr 1; ext u; ring
  have hD2 : (∫ u, (lam * u) ^ 2 * Real.exp (-(lam * u)) ∂μ) =
      lam ^ 2 * serviceLaplaceDeriv2 μ lam := by
    rw [serviceLaplaceDeriv2_apply, ← integral_const_mul]; congr 1; ext u; ring
  rw [(serviceLaplace_apply μ lam).symm, hD1] at hb1
  rw [(serviceLaplace_apply μ lam).symm, hD2] at hb2
  exact ⟨by linarith, by linarith⟩

private lemma hasDerivAt_psi_aux {μH : Measure ℝ} (hH2 : MemLp id 2 μH) {c lam : ℝ}
    (hrho : (lam + c) * ∫ h, h ∂μH < 1) :
    HasDerivAt
      (fun t : ℝ ↦ ((t + c) * ∫ h, h ^ 2 ∂μH) / (2 * (1 - (t + c) * ∫ h, h ∂μH)) + ∫ h, h ∂μH)
      ((∫ h, h ^ 2 ∂μH) / (2 * (1 - (lam + c) * ∫ h, h ∂μH) ^ 2)) lam := by
  have hHsq : Integrable (fun h : ℝ ↦ h ^ 2) μH := by simpa [sq] using hH2.integrable_sq
  have hnum_int := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μH)
    (F := fun t h ↦ (t + c) * h ^ 2) (F' := fun _ h ↦ h ^ 2) (bound := fun h ↦ h ^ 2)
    Filter.univ_mem
    (Filter.Eventually.of_forall fun t ↦ (hHsq.const_mul (t + c)).aestronglyMeasurable)
    (hHsq.const_mul (lam + c)) hHsq.aestronglyMeasurable
    (Filter.Eventually.of_forall fun h _ _ ↦ by rw [Real.norm_of_nonneg (sq_nonneg h)]) hHsq
    (Filter.Eventually.of_forall fun h t _ ↦
      (((hasDerivAt_id t).add_const c).mul_const (h ^ 2)).congr_deriv (by ring))
  have hnum : HasDerivAt (fun t : ℝ ↦ (t + c) * ∫ h, h ^ 2 ∂μH) (∫ h, h ^ 2 ∂μH) lam := by
    simpa only [integral_const_mul] using hnum_int.2
  have hden : HasDerivAt (fun t : ℝ ↦ 2 * (1 - (t + c) * ∫ h, h ∂μH))
      (2 * (0 - 1 * ∫ h, h ∂μH)) lam :=
    ((hasDerivAt_const lam 1).sub (((hasDerivAt_id lam).add_const c).mul_const
      (∫ h, h ∂μH))).const_mul 2
  have hsub_pos : 0 < 1 - (lam + c) * ∫ h, h ∂μH := sub_pos.mpr hrho
  refine ((hnum.div hden (by positivity)).add_const (∫ h, h ∂μH)).congr_deriv ?_
  field_simp [hsub_pos.ne']; ring

private lemma hasDerivAt_psi_deriv_aux {m₁ m₂ c lam : ℝ} (hrho : (lam + c) * m₁ < 1) :
    HasDerivAt (fun t : ℝ ↦ m₂ / (2 * (1 - (t + c) * m₁) ^ 2))
      ((m₁ * m₂) / (1 - (lam + c) * m₁) ^ 3) lam := by
  have hinner : HasDerivAt (fun t : ℝ ↦ 1 - (t + c) * m₁) (0 - 1 * m₁) lam :=
    (hasDerivAt_const lam 1).sub (((hasDerivAt_id lam).add_const c).mul_const m₁)
  have hsq : HasDerivAt (fun t : ℝ ↦ (1 - (t + c) * m₁) ^ 2)
      ((0 - 1 * m₁) * (1 - (lam + c) * m₁) + (1 - (lam + c) * m₁) * (0 - 1 * m₁)) lam := by
    have hmul : HasDerivAt (fun t : ℝ ↦ (1 - (t + c) * m₁) * (1 - (t + c) * m₁))
        ((0 - 1 * m₁) * (1 - (lam + c) * m₁) + (1 - (lam + c) * m₁) * (0 - 1 * m₁)) lam :=
      hinner.mul hinner
    simpa only [sq] using hmul
  have hsub_pos : 0 < 1 - (lam + c) * m₁ := sub_pos.mpr hrho
  refine ((hasDerivAt_const lam m₂).div (hsq.const_mul 2) (by positivity)).congr_deriv ?_
  field_simp [hsub_pos.ne']; ring

private lemma hasDerivAt_phi_aux {z : ℝ → ℝ} {a c lam z' : ℝ} (hlam : 0 < lam)
    (hz_pos : 0 < z lam) (hz : HasDerivAt z z' lam) :
    HasDerivAt (fun t : ℝ ↦ (a - t * c) / (t * z t))
      (-c / (lam * z lam) - (a - lam * c) / (lam ^ 2 * z lam ^ 2) * (z lam + lam * z')) lam := by
  have hnum : HasDerivAt (fun t : ℝ ↦ a - t * c) (0 - 1 * c) lam :=
    (hasDerivAt_const lam a).sub ((hasDerivAt_id lam).mul_const c)
  have hden : HasDerivAt (fun t : ℝ ↦ t * z t) (1 * z lam + lam * z') lam :=
    (hasDerivAt_id lam).mul hz
  refine (hnum.div hden (mul_pos hlam hz_pos).ne').congr_deriv ?_
  field_simp [hlam.ne', hz_pos.ne']; ring

private noncomputable def phiDeriv2Val (a c lam z_val z'_val z''_val : ℝ) : ℝ :=
  ((a - lam * c) * ((z_val + lam * z'_val) ^ 2 + z_val * (z_val - lam ^ 2 * z''_val) +
    lam ^ 2 * z'_val ^ 2) + 2 * c * lam * z_val * (z_val + lam * z'_val)) /
      (lam ^ 3 * z_val ^ 3)

private lemma hasDerivAt_phi_deriv_aux {z z' : ℝ → ℝ} {a c lam z'' : ℝ} (hlam : 0 < lam)
    (hz_pos : 0 < z lam) (hz : HasDerivAt z (z' lam) lam) (hz' : HasDerivAt z' z'' lam) :
    HasDerivAt
      (fun t : ℝ ↦ -c / (t * z t) - (a - t * c) / (t ^ 2 * z t ^ 2) * (z t + t * z' t))
      (phiDeriv2Val a c lam (z lam) (z' lam) z'') lam := by
  let N : ℝ → ℝ := fun t ↦ -a * z t - t * (a - t * c) * z' t
  let D : ℝ → ℝ := fun t ↦ (t * z t) ^ 2
  have hpoly : HasDerivAt (fun t : ℝ ↦ t * (a - t * c)) (a - 2 * c * lam) lam := by
    have hlin : HasDerivAt (fun t : ℝ ↦ a - t * c) (0 - 1 * c) lam :=
      (hasDerivAt_const lam a).sub ((hasDerivAt_id lam).mul_const c)
    have hmul : HasDerivAt (fun t : ℝ ↦ t * (a - t * c))
        (1 * (a - lam * c) + lam * (0 - 1 * c)) lam := (hasDerivAt_id lam).mul hlin
    exact hmul.congr_deriv (by ring)
  have hN : HasDerivAt N
      (-a * z' lam - ((a - 2 * c * lam) * z' lam + lam * (a - lam * c) * z'')) lam :=
    (hz.const_mul (-a)).sub (hpoly.mul hz')
  have htz : HasDerivAt (fun t : ℝ ↦ t * z t) (1 * z lam + lam * z' lam) lam :=
    (hasDerivAt_id lam).mul hz
  have hD : HasDerivAt D (2 * (lam * z lam) * (z lam + lam * z' lam)) lam := by
    have hmul : HasDerivAt (fun t : ℝ ↦ (t * z t) * (t * z t))
        ((1 * z lam + lam * z' lam) * (lam * z lam) +
          (lam * z lam) * (1 * z lam + lam * z' lam)) lam := htz.mul htz
    have hsq : HasDerivAt D ((1 * z lam + lam * z' lam) * (lam * z lam) +
        (lam * z lam) * (1 * z lam + lam * z' lam)) lam := by simpa only [D, sq] using hmul
    exact hsq.congr_deriv (by ring)
  have hD_ne : D lam ≠ 0 := pow_ne_zero 2 (mul_pos hlam hz_pos).ne'
  have hquot : HasDerivAt (fun t ↦ N t / D t) (phiDeriv2Val a c lam (z lam) (z' lam) z'') lam := by
    refine (hN.div hD hD_ne).congr_deriv ?_
    dsimp only [N, D, phiDeriv2Val]; field_simp [hlam.ne', hz_pos.ne']; ring
  have hev : (fun t ↦ N t / D t) =ᶠ[𝓝 lam]
      fun t ↦ -c / (t * z t) - (a - t * c) / (t ^ 2 * z t ^ 2) * (z t + t * z' t) := by
    filter_upwards [Ioi_mem_nhds hlam, hz.continuousAt.eventually (Ioi_mem_nhds hz_pos)] with t ht h
    dsimp only [N, D]; field_simp [ht.ne', h.ne']; ring
  exact hquot.congr_of_eventuallyEq hev.symm

private lemma phiDeriv2Val_nonneg {a c lam z_val z'_val z''_val : ℝ} (hlam : 0 < lam)
    (hz : 0 < z_val) (hac : 0 < a - lam * c) (hc : 0 ≤ c) (hineq1 : 0 ≤ z_val + lam * z'_val)
    (hineq2 : 0 ≤ z_val - lam ^ 2 * z''_val) :
    0 ≤ phiDeriv2Val a c lam z_val z'_val z''_val := by
  dsimp only [phiDeriv2Val]; refine div_nonneg ?_ (by positivity)
  have h2 : 0 ≤ z_val * (z_val - lam ^ 2 * z''_val) := mul_nonneg hz.le hineq2
  have h4 : 0 ≤ 2 * c * lam * z_val * (z_val + lam * z'_val) :=
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg zero_le_two hc) hlam.le) hz.le) hineq1
  exact add_nonneg (mul_nonneg hac.le (add_nonneg (add_nonneg (sq_nonneg _) h2) (by positivity))) h4

private lemma phiDeriv2Val_pos_of_deriv1_zero {a lam z_val z''_val : ℝ} (hlam : 0 < lam)
    (hz : 0 < z_val) (ha : 0 < a) (hineq2 : 0 ≤ z_val - lam ^ 2 * z''_val) :
    0 < phiDeriv2Val a 0 lam z_val 0 z''_val := by
  dsimp only [phiDeriv2Val]; refine div_pos ?_ (by positivity)
  nlinarith [sq_pos_of_pos hz, mul_nonneg hz.le hineq2]

private lemma contDiffOn_one_of_hasDerivAt2 {U : Set ℝ} {f f' f'' : ℝ → ℝ} (hU : IsOpen U)
    (hf' : ∀ x ∈ U, HasDerivAt f (f' x) x) (hf'' : ∀ x ∈ U, HasDerivAt f' (f'' x) x) :
    ContDiffOn ℝ 1 f U := by
  rw [contDiffOn_one_iff_derivWithin hU.uniqueDiffOn]
  refine ⟨fun x hx ↦ (hf' x hx).differentiableAt.differentiableWithinAt,
    (ContinuousOn.congr (fun x hx ↦ (hf'' x hx).continuousAt.continuousWithinAt)
      fun x hx ↦ (derivWithin_of_isOpen hU hx).trans (hf' x hx).deriv)⟩

private lemma strictConvexOn_of_hasDerivAt2_pos {U : Set ℝ} {f f' f'' : ℝ → ℝ}
    (hU_open : IsOpen U) (hU_conv : Convex ℝ U) (hf' : ∀ x ∈ U, HasDerivAt f (f' x) x)
    (hf'' : ∀ x ∈ U, HasDerivAt f' (f'' x) x) (hpos : ∀ x ∈ U, 0 < f'' x) :
    StrictConvexOn ℝ U f := by
  refine strictConvexOn_of_deriv2_pos' hU_conv
    (fun x hx ↦ (hf' x hx).continuousAt.continuousWithinAt) fun x hx ↦ ?_
  have hev : deriv f =ᶠ[𝓝 x] f' := by
    filter_upwards [hU_open.mem_nhds hx] with y hy using (hf' y hy).deriv
  change 0 < deriv (deriv f) x
  rw [((hf'' x hx).congr_of_eventuallyEq hev).deriv]; exact hpos x hx

/-! ### Example 1 and Theorem 2: Dedicated FCFS $M/GI/1$ Mean AoI and Strict Convexity -/

/-- Stationary mean AoI `\eqref{eq:EA}` in the dedicated FCFS $M/GI/1$ queue with arrival rate
`lam` and service-time distribution `μH`. -/
noncomputable def fcfsMeanAoI (μH : Measure ℝ) (lam : ℝ) : ℝ :=
  (lam * ∫ h, h ^ 2 ∂μH) / (2 * (1 - lam * ∫ h, h ∂μH)) + (∫ h, h ∂μH) +
    (1 - lam * ∫ h, h ∂μH) / (lam * ProbabilityTheory.serviceLaplace μH lam)

/-- Unapplied characterization of `fcfsMeanAoI`. -/
theorem fcfsMeanAoI_def (μH : Measure ℝ) :
    fcfsMeanAoI μH = fun lam ↦
      (lam * ∫ h, h ^ 2 ∂μH) / (2 * (1 - lam * ∫ h, h ∂μH)) + (∫ h, h ∂μH) +
        (1 - lam * ∫ h, h ∂μH) / (lam * serviceLaplace μH lam) := by rfl

@[simp] theorem fcfsMeanAoI_apply (μH : Measure ℝ) (lam : ℝ) :
    fcfsMeanAoI μH lam =
      (lam * ∫ h, h ^ 2 ∂μH) / (2 * (1 - lam * ∫ h, h ∂μH)) + (∫ h, h ∂μH) +
        (1 - lam * ∫ h, h ∂μH) / (lam * serviceLaplace μH lam) := by rfl

/-- Bridge expressing `fcfsMeanAoI` via `mg1MeanResponseTime` and `mg1TrafficIntensity`. -/
theorem fcfsMeanAoI_eq_mg1MeanResponseTime_add (μH : Measure ℝ) (lam : ℝ) :
    fcfsMeanAoI μH lam = ProbabilityTheory.mg1MeanResponseTime lam μH +
      (1 - ProbabilityTheory.mg1TrafficIntensity lam μH) /
        (lam * ProbabilityTheory.serviceLaplace μH lam) := by
  rw [fcfsMeanAoI_apply, mg1MeanResponseTime_def, mg1MeanWaitFormula_def, mg1TrafficIntensity_def]

/-- Pollaczek–Khinchin bridge expressing `fcfsMeanAoI` via `mg1StationaryWait`. -/
theorem fcfsMeanAoI_eq_stationaryWait_add {μH : Measure ℝ} [IsProbabilityMeasure μH]
    (hsupp : μH (Set.Iio 0) = 0) (hH2 : MemLp id 2 μH) {lam : ℝ} (hlam : 0 < lam)
    (hrho : lam * ∫ h, h ∂μH < 1) :
    fcfsMeanAoI μH lam = (∫ w, w ∂(ProbabilityTheory.mg1StationaryWait lam μH)) + (∫ h, h ∂μH) +
      (1 - lam * ∫ h, h ∂μH) / (lam * ProbabilityTheory.serviceLaplace μH lam) := by
  have hrho' : mg1TrafficIntensity lam μH < 1 := by rwa [mg1TrafficIntensity_def]
  rw [fcfsMeanAoI_eq_mg1MeanResponseTime_add, mg1TrafficIntensity_def,
    ← integral_id_add_mg1StationaryWait hsupp hlam hH2 hrho']

/-- First summand `\psi(\lambda)` in `\eqref{eq:psi-phi-def}` of the FCFS $M/GI/1$ mean AoI. -/
noncomputable def fcfsPsi (μH : Measure ℝ) (lam : ℝ) : ℝ :=
  (lam * ∫ h, h ^ 2 ∂μH) / (2 * (1 - lam * ∫ h, h ∂μH)) + ∫ h, h ∂μH

/-- Unapplied characterization of `fcfsPsi`. -/
theorem fcfsPsi_def (μH : Measure ℝ) :
    fcfsPsi μH = fun lam ↦
      (lam * ∫ h, h ^ 2 ∂μH) / (2 * (1 - lam * ∫ h, h ∂μH)) + ∫ h, h ∂μH := by rfl

@[simp] theorem fcfsPsi_apply (μH : Measure ℝ) (lam : ℝ) :
    fcfsPsi μH lam = (lam * ∫ h, h ^ 2 ∂μH) / (2 * (1 - lam * ∫ h, h ∂μH)) + ∫ h, h ∂μH := by rfl

/-- Second summand `\phi(\lambda)` in `\eqref{eq:psi-phi-def}` of the FCFS $M/GI/1$ mean AoI. -/
noncomputable def fcfsPhi (μH : Measure ℝ) (lam : ℝ) : ℝ :=
  (1 - lam * ∫ h, h ∂μH) / (lam * ProbabilityTheory.serviceLaplace μH lam)

/-- Unapplied characterization of `fcfsPhi`. -/
theorem fcfsPhi_def (μH : Measure ℝ) :
    fcfsPhi μH = fun lam ↦ (1 - lam * ∫ h, h ∂μH) / (lam * serviceLaplace μH lam) := by rfl

@[simp] theorem fcfsPhi_apply (μH : Measure ℝ) (lam : ℝ) :
    fcfsPhi μH lam = (1 - lam * ∫ h, h ∂μH) / (lam * serviceLaplace μH lam) := by rfl

/-- Decomposition `E_λ[A] = ψ(λ) + φ(λ)` (`\eqref{eq:psi-phi-def}`). -/
theorem fcfsMeanAoI_eq_psi_add_phi (μH : Measure ℝ) (lam : ℝ) :
    fcfsMeanAoI μH lam = fcfsPsi μH lam + fcfsPhi μH lam := by rfl

/-- True four-dimensional parameter vector `θ_λ = (E[H], E[H^2], f_H^*(λ), f_H'(λ))` in
Example 1. -/
noncomputable def fcfsTrueParam (μH : Measure ℝ) (lam : ℝ) : EuclideanSpace ℝ (Fin 4) :=
  WithLp.toLp 2 ![∫ h, h ∂μH, ∫ h, h ^ 2 ∂μH,
    ProbabilityTheory.serviceLaplace μH lam, ProbabilityTheory.serviceLaplaceDeriv1 μH lam]

/-- Unapplied characterization of `fcfsTrueParam`. -/
theorem fcfsTrueParam_def (μH : Measure ℝ) :
    fcfsTrueParam μH = fun lam ↦ WithLp.toLp 2 ![∫ h, h ∂μH, ∫ h, h ^ 2 ∂μH,
      serviceLaplace μH lam, serviceLaplaceDeriv1 μH lam] := by rfl

@[simp] theorem fcfsTrueParam_zero (μH : Measure ℝ) (lam : ℝ) :
    fcfsTrueParam μH lam 0 = ∫ h, h ∂μH := by rfl
@[simp] theorem fcfsTrueParam_one (μH : Measure ℝ) (lam : ℝ) :
    fcfsTrueParam μH lam 1 = ∫ h, h ^ 2 ∂μH := by rfl
@[simp] theorem fcfsTrueParam_two (μH : Measure ℝ) (lam : ℝ) :
    fcfsTrueParam μH lam 2 = serviceLaplace μH lam := by rfl
@[simp] theorem fcfsTrueParam_three (μH : Measure ℝ) (lam : ℝ) :
    fcfsTrueParam μH lam 3 = serviceLaplaceDeriv1 μH lam := by rfl

/-- Parametric structural AoI gradient `g(λ; θ)` in `\eqref{eq:psi_grad-0}` for Example 1. -/
noncomputable def fcfsGrad (lam : ℝ) (θ : EuclideanSpace ℝ (Fin 4)) : ℝ :=
  θ 1 / (2 * (1 - lam * θ 0) ^ 2) - θ 3 / (lam * (θ 2) ^ 2) -
    1 / (lam ^ 2 * θ 2) + (θ 0 * θ 3) / (θ 2) ^ 2

/-- Unapplied characterization of `fcfsGrad`. -/
theorem fcfsGrad_def (lam : ℝ) :
    fcfsGrad lam = fun θ ↦ θ 1 / (2 * (1 - lam * θ 0) ^ 2) - θ 3 / (lam * (θ 2) ^ 2) -
      1 / (lam ^ 2 * θ 2) + (θ 0 * θ 3) / (θ 2) ^ 2 := by rfl

@[simp] theorem fcfsGrad_apply (lam : ℝ) (θ : EuclideanSpace ℝ (Fin 4)) :
    fcfsGrad lam θ = θ 1 / (2 * (1 - lam * θ 0) ^ 2) - θ 3 / (lam * (θ 2) ^ 2) -
      1 / (lam ^ 2 * θ 2) + (θ 0 * θ 3) / (θ 2) ^ 2 := by rfl

/-- Exact differentiation `\eqref{eq:psi_grad-0}` of `fcfsMeanAoI μH` at any subcritical arrival
rate `0 < lam` with `lam * E[H] < 1`. -/
theorem hasDerivAt_fcfsMeanAoI {μH : Measure ℝ} [IsProbabilityMeasure μH]
    (hsupp : μH (Set.Iio 0) = 0) (hH2 : MemLp id 2 μH) {lam : ℝ} (hlam : 0 < lam)
    (hrho : lam * ∫ h, h ∂μH < 1) :
    HasDerivAt (fcfsMeanAoI μH) (fcfsGrad lam (fcfsTrueParam μH lam)) lam := by
  have hpsi : HasDerivAt (fcfsPsi μH)
      ((∫ h, h ^ 2 ∂μH) / (2 * (1 - lam * ∫ h, h ∂μH) ^ 2)) lam := by
    rw [fcfsPsi_def]
    simpa only [add_zero] using hasDerivAt_psi_aux hH2 (c := 0) (by simpa using hrho)
  have hf_pos : 0 < serviceLaplace μH lam := serviceLaplace_pos hsupp hlam.le
  have hphi : HasDerivAt (fcfsPhi μH)
      (-(∫ h, h ∂μH) / (lam * serviceLaplace μH lam) -
        (1 - lam * ∫ h, h ∂μH) / (lam ^ 2 * serviceLaplace μH lam ^ 2) *
          (serviceLaplace μH lam + lam * serviceLaplaceDeriv1 μH lam)) lam := by
    rw [fcfsPhi_def]
    exact hasDerivAt_phi_aux hlam hf_pos (hasDerivAt_serviceLaplace hsupp hlam)
  rw [show fcfsMeanAoI μH = fun t ↦ fcfsPsi μH t + fcfsPhi μH t by
    ext t; exact fcfsMeanAoI_eq_psi_add_phi μH t]
  refine (hpsi.add hphi).congr_deriv ?_
  simp only [fcfsGrad_apply, fcfsTrueParam_zero, fcfsTrueParam_one, fcfsTrueParam_two,
    fcfsTrueParam_three]
  field_simp [hlam.ne', hf_pos.ne', (sub_pos.mpr hrho).ne']; ring

private noncomputable def fcfsDeriv2Val (μH : Measure ℝ) (lam : ℝ) : ℝ :=
  ((∫ h, h ∂μH) * (∫ h, h ^ 2 ∂μH)) / (1 - lam * ∫ h, h ∂μH) ^ 3 +
    phiDeriv2Val 1 (∫ h, h ∂μH) lam (serviceLaplace μH lam)
      (serviceLaplaceDeriv1 μH lam) (serviceLaplaceDeriv2 μH lam)

private lemma hasDerivAt_fcfsGrad_trueParam {μH : Measure ℝ} [IsProbabilityMeasure μH]
    (hsupp : μH (Set.Iio 0) = 0) {lam : ℝ} (hlam : 0 < lam) (hrho : lam * ∫ h, h ∂μH < 1) :
    HasDerivAt (fun t ↦ fcfsGrad t (fcfsTrueParam μH t)) (fcfsDeriv2Val μH lam) lam := by
  have hpsi' : HasDerivAt (fun t : ℝ ↦ (∫ h, h ^ 2 ∂μH) / (2 * (1 - t * ∫ h, h ∂μH) ^ 2))
      (((∫ h, h ∂μH) * (∫ h, h ^ 2 ∂μH)) / (1 - lam * ∫ h, h ∂μH) ^ 3) lam := by
    simpa only [add_zero] using hasDerivAt_psi_deriv_aux (m₁ := ∫ h, h ∂μH) (m₂ := ∫ h, h ^ 2 ∂μH)
      (c := 0) (by simpa using hrho)
  have hf_pos : 0 < serviceLaplace μH lam := serviceLaplace_pos hsupp hlam.le
  have hphi' := hasDerivAt_phi_deriv_aux (a := 1) (c := ∫ h, h ∂μH) hlam hf_pos
    (hasDerivAt_serviceLaplace hsupp hlam) (hasDerivAt_serviceLaplaceDeriv1 hsupp hlam)
  have hev : (fun t : ℝ ↦ (∫ h, h ^ 2 ∂μH) / (2 * (1 - t * ∫ h, h ∂μH) ^ 2) +
      (-(∫ h, h ∂μH) / (t * serviceLaplace μH t) -
        (1 - t * ∫ h, h ∂μH) / (t ^ 2 * serviceLaplace μH t ^ 2) *
          (serviceLaplace μH t + t * serviceLaplaceDeriv1 μH t))) =ᶠ[𝓝 lam]
      fun t ↦ fcfsGrad t (fcfsTrueParam μH t) := by
    have hrho_ev := ((continuous_id.mul continuous_const).tendsto lam).eventually
      (Iio_mem_nhds hrho)
    filter_upwards [Ioi_mem_nhds hlam, hrho_ev] with t ht hrt
    have hft : 0 < serviceLaplace μH t := serviceLaplace_pos hsupp ht.le
    simp only [fcfsGrad_apply, fcfsTrueParam_zero, fcfsTrueParam_one, fcfsTrueParam_two,
      fcfsTrueParam_three]
    field_simp [ht.ne', hft.ne', (sub_pos.mpr hrt).ne']; ring
  exact (hpsi'.add hphi').congr_of_eventuallyEq hev.symm

private lemma isOpen_subcritRegion (m₁ c : ℝ) :
    IsOpen {lam : ℝ | 0 < lam ∧ (lam + c) * m₁ < 1} :=
  (isOpen_lt continuous_const continuous_id).inter
    (isOpen_lt ((continuous_id.add continuous_const).mul continuous_const) continuous_const)

private lemma convex_subcritRegion (m₁ c : ℝ) :
    Convex ℝ {lam : ℝ | 0 < lam ∧ (lam + c) * m₁ < 1} := by
  intro x hx y hy a b ha hb hab
  refine ⟨?_, ?_⟩
  · rcases ha.eq_or_lt with rfl | ha_pos
    · rw [zero_add] at hab; subst hab; simpa using hy.1
    · exact add_pos_of_pos_of_nonneg (mul_pos ha_pos hx.1) (mul_nonneg hb hy.1.le)
  · calc (a * x + b * y + c) * m₁ = a * ((x + c) * m₁) + b * ((y + c) * m₁) := by
          rw [show a * x + b * y + c = a * x + b * y + (a + b) * c by rw [hab, one_mul]]; ring
      _ ≤ a * max ((x + c) * m₁) ((y + c) * m₁) + b * max ((x + c) * m₁) ((y + c) * m₁) :=
        add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) ha)
          (mul_le_mul_of_nonneg_left (le_max_right _ _) hb)
      _ = max ((x + c) * m₁) ((y + c) * m₁) := by rw [← add_mul, hab, one_mul]
      _ < 1 := max_lt hx.2 hy.2

/-- Continuous differentiability (`C^1`) of `fcfsMeanAoI μH` on the subcritical region
`{lam : ℝ | 0 < lam ∧ lam * ∫ h, h ∂μH < 1}`. -/
theorem contDiffOn_fcfsMeanAoI {μH : Measure ℝ} [IsProbabilityMeasure μH]
    (hsupp : μH (Set.Iio 0) = 0) (hH2 : MemLp id 2 μH) :
    ContDiffOn ℝ 1 (fcfsMeanAoI μH) {lam : ℝ | 0 < lam ∧ lam * ∫ h, h ∂μH < 1} := by
  rw [show {lam : ℝ | 0 < lam ∧ lam * ∫ h, h ∂μH < 1} =
    {lam : ℝ | 0 < lam ∧ (lam + 0) * ∫ h, h ∂μH < 1} by simp]
  exact contDiffOn_one_of_hasDerivAt2 (isOpen_subcritRegion _ 0)
    (fun _ h ↦ hasDerivAt_fcfsMeanAoI hsupp hH2 h.1 (by simpa using h.2))
    (fun _ h ↦ hasDerivAt_fcfsGrad_trueParam hsupp h.1 (by simpa using h.2))

/-- **Theorem 2 (`\label{thm:FD_convex}`, region form)**: `fcfsMeanAoI μH` is strictly convex on
the subcritical stability region `{lam : ℝ | 0 < lam ∧ lam * ∫ h, h ∂μH < 1}` (including the
degenerate `E[H] = 0` case where the region is `(0, ∞)` and `E_λ[A] = 1 / λ`). -/
theorem thm_FD_convex_region {μH : Measure ℝ} [IsProbabilityMeasure μH]
    (hsupp : μH (Set.Iio 0) = 0) (hH2 : MemLp id 2 μH) :
    StrictConvexOn ℝ {lam : ℝ | 0 < lam ∧ lam * ∫ h, h ∂μH < 1} (fcfsMeanAoI μH) := by
  have hH1 : Integrable id μH := hH2.integrable one_le_two
  rw [show {lam : ℝ | 0 < lam ∧ lam * ∫ h, h ∂μH < 1} =
    {lam : ℝ | 0 < lam ∧ (lam + 0) * ∫ h, h ∂μH < 1} by simp]
  refine strictConvexOn_of_hasDerivAt2_pos (isOpen_subcritRegion _ 0) (convex_subcritRegion _ 0)
    (fun _ h ↦ hasDerivAt_fcfsMeanAoI hsupp hH2 h.1 (by simpa using h.2))
    (fun _ h ↦ hasDerivAt_fcfsGrad_trueParam hsupp h.1 (by simpa using h.2))
    fun lam ⟨hlam, hrho0⟩ ↦ ?_
  have hrho : lam * ∫ h, h ∂μH < 1 := by simpa using hrho0
  dsimp only [fcfsDeriv2Val]
  have hm1_nn : 0 ≤ ∫ h, h ∂μH := integral_id_nonneg_of_Iio_zero hsupp
  have hf_pos : 0 < serviceLaplace μH lam := serviceLaplace_pos hsupp hlam.le
  obtain ⟨hi1, hi2⟩ := serviceLaplace_deriv_ineqs hsupp hH1 hlam.le hrho.le
  rcases hm1_nn.eq_or_lt with hm1_zero | hm1_pos
  · have habs := abs_serviceLaplaceDeriv1_le hsupp hH1 hlam.le; rw [← hm1_zero] at habs
    rw [← hm1_zero, zero_mul, zero_div, zero_add, abs_nonpos_iff.mp habs]
    exact phiDeriv2Val_pos_of_deriv1_zero hlam hf_pos zero_lt_one hi2
  · have hm2_pos : 0 < ∫ h, h ^ 2 ∂μH :=
      lt_of_lt_of_le (sq_pos_of_pos hm1_pos) (sq_integral_le_integral_sq hH2)
    have hpsi_pos : 0 < ((∫ h, h ∂μH) * (∫ h, h ^ 2 ∂μH)) / (1 - lam * ∫ h, h ∂μH) ^ 3 :=
      div_pos (mul_pos hm1_pos hm2_pos) (pow_pos (sub_pos.mpr hrho) 3)
    exact add_pos_of_pos_of_nonneg hpsi_pos
      (phiDeriv2Val_nonneg hlam hf_pos (sub_pos.mpr hrho) hm1_pos.le hi1 hi2)

/-- **Theorem 2**: when `0 < E[H]` and `E[H^2] < ∞`, the FCFS $M/GI/1$
stationary mean AoI `fcfsMeanAoI μH` is strictly convex on `(0, 1 / E[H])`. -/
theorem thm_FD_convex {μH : Measure ℝ} [IsProbabilityMeasure μH] (hsupp : μH (Set.Iio 0) = 0)
    (hH2 : MemLp id 2 μH) (hpos : 0 < ∫ h, h ∂μH) :
    StrictConvexOn ℝ (Set.Ioo 0 (∫ h, h ∂μH)⁻¹) (fcfsMeanAoI μH) := by
  have hset : Set.Ioo 0 (∫ h, h ∂μH)⁻¹ = {lam : ℝ | 0 < lam ∧ lam * ∫ h, h ∂μH < 1} := by
    ext lam; simp only [Set.mem_Ioo, Set.mem_ofPred_eq, and_congr_right_iff]; intro _
    rw [← one_div, lt_div_iff₀ hpos]
  rw [hset]; exact thm_FD_convex_region hsupp hH2

/-! ### Appendix B, Corollary 11: Busy-Period Transform Derivative Inequalities -/

/-- **Corollary 11 (`\eqref{eq:zeta-ineq-1}` and `\eqref{eq:zeta-ineq-2}`)**: under the subcritical
stability condition `(lam + lamBg) * E[H] < 1` with `0 < lam` and `0 ≤ lamBg`, the $M/GI/1$
background busy-period Laplace–Stieltjes transform `ζ(λ, λ_bg) = mg1BusyLaplace lamBg μH lam`
satisfies both `0 ≤ ζ + λ ζ'` and `0 ≤ ζ - λ^2 ζ''`. -/
theorem cor_zeta_ineq {μH : Measure ℝ} [IsProbabilityMeasure μH]
    (hsupp : μH (Set.Iio 0) = 0) (hH1 : Integrable id μH) {lam lamBg : ℝ}
    (hlam : 0 < lam) (hlamBg : 0 ≤ lamBg) (hrho : (lam + lamBg) * ∫ h, h ∂μH < 1) :
    0 ≤ ProbabilityTheory.mg1BusyLaplace lamBg μH lam +
        lam * ProbabilityTheory.mg1BusyLaplaceDeriv1 lamBg μH lam ∧
      0 ≤ ProbabilityTheory.mg1BusyLaplace lamBg μH lam -
        lam ^ 2 * ProbabilityTheory.mg1BusyLaplaceDeriv2 lamBg μH lam := by
  have hm1_nn : 0 ≤ ∫ h, h ∂μH := integral_id_nonneg_of_Iio_zero hsupp
  have hrhoBg : mg1TrafficIntensity lamBg μH < 1 := by rw [mg1TrafficIntensity_def]; nlinarith
  let μB := mg1BusyPeriodLaw lamBg μH
  have _ : IsProbabilityMeasure μB := isProbabilityMeasure_mg1BusyPeriodLaw lamBg
  have hB1 : Integrable id μB := integrable_id_mg1BusyPeriodLaw hsupp hlamBg hH1 hrhoBg
  have hmeanB : lam * ∫ b, b ∂μB ≤ 1 := by
    rw [integral_id_mg1BusyPeriodLaw hsupp hlamBg hH1 hrhoBg, mg1TrafficIntensity_def]
    rw [← mul_div_assoc, div_le_one (by nlinarith)]; linarith
  obtain ⟨hi1, hi2⟩ := serviceLaplace_deriv_ineqs (mg1BusyPeriodLaw_Iio_zero hsupp lamBg)
    hB1 hlam.le hmeanB
  rw [serviceLaplace_mg1BusyPeriodLaw hsupp hlamBg hH1 hrhoBg hlam.le,
    serviceLaplaceDeriv1_mg1BusyPeriodLaw hsupp hlamBg hH1 hrhoBg hlam] at hi1
  rw [serviceLaplace_mg1BusyPeriodLaw hsupp hlamBg hH1 hrhoBg hlam.le,
    serviceLaplaceDeriv2_mg1BusyPeriodLaw hsupp hlamBg hH1 hrhoBg hlam] at hi2
  exact ⟨hi1, hi2⟩

/-- First inequality `\eqref{eq:zeta-ineq-1}` of Corollary 11: `0 ≤ ζ(λ, λ_bg) + λ ζ'(λ, λ_bg)`. -/
theorem cor_zeta_ineq_1 {μH : Measure ℝ} [IsProbabilityMeasure μH]
    (hsupp : μH (Set.Iio 0) = 0) (hH1 : Integrable id μH) {lam lamBg : ℝ}
    (hlam : 0 < lam) (hlamBg : 0 ≤ lamBg) (hrho : (lam + lamBg) * ∫ h, h ∂μH < 1) :
    0 ≤ ProbabilityTheory.mg1BusyLaplace lamBg μH lam +
      lam * ProbabilityTheory.mg1BusyLaplaceDeriv1 lamBg μH lam :=
  (cor_zeta_ineq hsupp hH1 hlam hlamBg hrho).1

/-- Second inequality `\eqref{eq:zeta-ineq-2}` of Corollary 11:
`0 ≤ ζ(λ, λ_bg) - λ^2 ζ''(λ, λ_bg)`. -/
theorem cor_zeta_ineq_2 {μH : Measure ℝ} [IsProbabilityMeasure μH]
    (hsupp : μH (Set.Iio 0) = 0) (hH1 : Integrable id μH) {lam lamBg : ℝ}
    (hlam : 0 < lam) (hlamBg : 0 ≤ lamBg) (hrho : (lam + lamBg) * ∫ h, h ∂μH < 1) :
    0 ≤ ProbabilityTheory.mg1BusyLaplace lamBg μH lam -
      lam ^ 2 * ProbabilityTheory.mg1BusyLaplaceDeriv2 lamBg μH lam :=
  (cor_zeta_ineq hsupp hH1 hlam hlamBg hrho).2

/-! ### Example 2 and Theorem 6: FCFS $M+M/GI/1$ Mean AoI with Background Traffic -/

/-- Fixed-point characterization `\eqref{eq:Ex2FP}` of `ζ(λ, λ_bg) = mg1BusyLaplace lamBg μH lam`
as the unique solution in `[0, 1]` of `x = f_H^*(λ + λ_bg - λ_bg x)`. -/
theorem zeta_fixedPoint {μH : Measure ℝ} [IsProbabilityMeasure μH]
    (hsupp : μH (Set.Iio 0) = 0) {lam lamBg : ℝ} (hlam : 0 ≤ lam) (hlamBg : 0 ≤ lamBg)
    (hcond : (Integrable id μH ∧ lamBg * ∫ h, h ∂μH < 1) ∨ 0 < lam) :
    ProbabilityTheory.mg1BusyLaplace lamBg μH lam ∈ Set.Icc 0 1 ∧
      ProbabilityTheory.mg1BusyLaplace lamBg μH lam =
        ProbabilityTheory.serviceLaplace μH
          (lam + lamBg - lamBg * ProbabilityTheory.mg1BusyLaplace lamBg μH lam) := by
  have hcond' : (Integrable id μH ∧ mg1TrafficIntensity lamBg μH < 1) ∨ 0 < lam := by
    rwa [mg1TrafficIntensity_def]
  refine ⟨mg1BusyLaplace_mem_Icc lamBg μH lam, ?_⟩
  have hfp := mg1BusyLaplace_fixedPoint hsupp hlamBg hlam hcond'
  rwa [show lam + lamBg * (1 - mg1BusyLaplace lamBg μH lam) =
    lam + lamBg - lamBg * mg1BusyLaplace lamBg μH lam by ring] at hfp

/-- Closed-form derivative formula `\eqref{eq:zeta_lambda_prime}` for `ζ'(λ, λ_bg)`. -/
theorem zeta_lambda_prime (μH : Measure ℝ) (lam lamBg : ℝ) :
    ProbabilityTheory.mg1BusyLaplaceDeriv1 lamBg μH lam =
      ProbabilityTheory.serviceLaplaceDeriv1 μH
        (lam + lamBg - lamBg * ProbabilityTheory.mg1BusyLaplace lamBg μH lam) /
        (1 + lamBg * ProbabilityTheory.serviceLaplaceDeriv1 μH
          (lam + lamBg - lamBg * ProbabilityTheory.mg1BusyLaplace lamBg μH lam)) := by
  rw [mg1BusyLaplaceDeriv1_apply]; dsimp only
  rw [show lam + lamBg * (1 - mg1BusyLaplace lamBg μH lam) =
    lam + lamBg - lamBg * mg1BusyLaplace lamBg μH lam by ring]

/-- Implicit differentiation identity
`ζ'(λ, λ_bg) = f_H'(λ + λ_bg - λ_bg ζ(λ, λ_bg)) * (1 - λ_bg ζ'(λ, λ_bg))` leading to
`\eqref{eq:zeta_lambda_prime}`. -/
theorem zeta_lambda_prime_implicit {μH : Measure ℝ} (hsupp : μH (Set.Iio 0) = 0)
    (hH1 : Integrable id μH) {lam lamBg : ℝ} (hlam : 0 ≤ lam) (hlamBg : 0 ≤ lamBg)
    (hrhoBg : lamBg * ∫ h, h ∂μH < 1) :
    ProbabilityTheory.mg1BusyLaplaceDeriv1 lamBg μH lam =
      ProbabilityTheory.serviceLaplaceDeriv1 μH
        (lam + lamBg - lamBg * ProbabilityTheory.mg1BusyLaplace lamBg μH lam) *
        (1 - lamBg * ProbabilityTheory.mg1BusyLaplaceDeriv1 lamBg μH lam) := by
  have hrho' : mg1TrafficIntensity lamBg μH < 1 := by rwa [mg1TrafficIntensity_def]
  let a := lam + lamBg - lamBg * mg1BusyLaplace lamBg μH lam
  have ha : 0 ≤ a := by
    rw [show a = lam + lamBg * (1 - mg1BusyLaplace lamBg μH lam) by dsimp [a]; ring]
    exact add_nonneg hlam (mul_nonneg hlamBg (sub_nonneg.mpr
      (mg1BusyLaplace_mem_Icc lamBg μH lam).2))
  let d := 1 + lamBg * serviceLaplaceDeriv1 μH a
  have hd_pos : 0 < d := one_add_mul_serviceLaplaceDeriv1_pos hsupp hlamBg hH1 hrho' ha
  rw [zeta_lambda_prime]
  change serviceLaplaceDeriv1 μH a / d =
    serviceLaplaceDeriv1 μH a * (1 - lamBg * (serviceLaplaceDeriv1 μH a / d))
  have hd_eq : 1 - lamBg * (serviceLaplaceDeriv1 μH a / d) = 1 / d := by
    rw [eq_div_iff hd_pos.ne']
    calc (1 - lamBg * (serviceLaplaceDeriv1 μH a / d)) * d =
          d - lamBg * ((serviceLaplaceDeriv1 μH a / d) * d) := by ring
      _ = d - lamBg * serviceLaplaceDeriv1 μH a := by rw [div_mul_cancel₀ _ hd_pos.ne']
      _ = 1 := by dsimp [d]; ring
  rw [hd_eq, mul_one_div]

/-- Representation `\eqref{eq:zeta-by-f_B_bg}` of `ζ(λ, λ_bg)` and `ζ'(λ, λ_bg)` via the
Laplace–Stieltjes transform `f_{B_bg}^*(λ)` of a background-only busy period `B_bg`. -/
theorem zeta_eq_busyPeriod_serviceLaplace {μH : Measure ℝ} [IsProbabilityMeasure μH]
    (hsupp : μH (Set.Iio 0) = 0) (hH1 : Integrable id μH) {lam lamBg : ℝ}
    (hlam : 0 < lam) (hlamBg : 0 ≤ lamBg) (hrho : (lam + lamBg) * ∫ h, h ∂μH < 1) :
    ProbabilityTheory.mg1BusyLaplace lamBg μH lam =
        ProbabilityTheory.serviceLaplace (ProbabilityTheory.mg1BusyPeriodLaw lamBg μH) lam ∧
      HasDerivAt
        (ProbabilityTheory.serviceLaplace (ProbabilityTheory.mg1BusyPeriodLaw lamBg μH))
        (ProbabilityTheory.mg1BusyLaplaceDeriv1 lamBg μH lam) lam ∧
      ProbabilityTheory.mg1BusyLaplaceDeriv1 lamBg μH lam =
        deriv (ProbabilityTheory.serviceLaplace (ProbabilityTheory.mg1BusyPeriodLaw lamBg μH))
          lam := by
  have hm1_nn : 0 ≤ ∫ h, h ∂μH := integral_id_nonneg_of_Iio_zero hsupp
  have hrhoBg : mg1TrafficIntensity lamBg μH < 1 := by rw [mg1TrafficIntensity_def]; nlinarith
  let μB := mg1BusyPeriodLaw lamBg μH
  have _ : IsProbabilityMeasure μB := isProbabilityMeasure_mg1BusyPeriodLaw lamBg
  have hd : HasDerivAt (serviceLaplace μB) (mg1BusyLaplaceDeriv1 lamBg μH lam) lam := by
    rw [← serviceLaplaceDeriv1_mg1BusyPeriodLaw hsupp hlamBg hH1 hrhoBg hlam]
    exact hasDerivAt_serviceLaplace (mg1BusyPeriodLaw_Iio_zero hsupp lamBg) hlam
  exact ⟨(serviceLaplace_mg1BusyPeriodLaw hsupp hlamBg hH1 hrhoBg hlam.le).symm,
    hd, hd.deriv.symm⟩

/-- Stationary mean AoI `\eqref{eq:EA_bg}` of the tagged stream in the FCFS $M+M/GI/1$ queue with
background Poisson arrival rate `lamBg`, tagged arrival rate `lam`, and service law `μH`. -/
noncomputable def bgMeanAoI (μH : Measure ℝ) (lamBg lam : ℝ) : ℝ :=
  ((lam + lamBg) * ∫ h, h ^ 2 ∂μH) / (2 * (1 - (lam + lamBg) * ∫ h, h ∂μH)) +
    (∫ h, h ∂μH) + (lamBg * ∫ h, h ∂μH) / lam +
    (1 - (lam + lamBg) * ∫ h, h ∂μH) / (lam * ProbabilityTheory.mg1BusyLaplace lamBg μH lam)

/-- Unapplied characterization of `bgMeanAoI`. -/
theorem bgMeanAoI_def (μH : Measure ℝ) (lamBg : ℝ) :
    bgMeanAoI μH lamBg = fun lam ↦
      ((lam + lamBg) * ∫ h, h ^ 2 ∂μH) / (2 * (1 - (lam + lamBg) * ∫ h, h ∂μH)) + (∫ h, h ∂μH) +
        (lamBg * ∫ h, h ∂μH) / lam +
        (1 - (lam + lamBg) * ∫ h, h ∂μH) / (lam * mg1BusyLaplace lamBg μH lam) := by rfl

@[simp] theorem bgMeanAoI_apply (μH : Measure ℝ) (lamBg lam : ℝ) :
    bgMeanAoI μH lamBg lam =
      ((lam + lamBg) * ∫ h, h ^ 2 ∂μH) / (2 * (1 - (lam + lamBg) * ∫ h, h ∂μH)) + (∫ h, h ∂μH) +
        (lamBg * ∫ h, h ∂μH) / lam +
        (1 - (lam + lamBg) * ∫ h, h ∂μH) / (lam * mg1BusyLaplace lamBg μH lam) := by rfl

/-- At `lamBg = 0`, `bgMeanAoI μH 0 lam` reduces to `fcfsMeanAoI μH lam` for `lam ≥ 0`. -/
theorem bgMeanAoI_zero_lamBg {μH : Measure ℝ} [IsProbabilityMeasure μH]
    (hsupp : μH (Set.Iio 0) = 0) {lam : ℝ} (hlam : 0 ≤ lam) :
    bgMeanAoI μH 0 lam = fcfsMeanAoI μH lam := by
  rw [bgMeanAoI_apply, fcfsMeanAoI_apply, mg1BusyLaplace_zero_left hsupp hlam]; ring

/-- Shifted Pollaczek–Khinchin summand `\psi(\lambda, \lambda_{\mathrm{bg}})` in Appendix B. -/
noncomputable def bgPsi (μH : Measure ℝ) (lamBg lam : ℝ) : ℝ :=
  ((lam + lamBg) * ∫ h, h ^ 2 ∂μH) / (2 * (1 - (lam + lamBg) * ∫ h, h ∂μH)) + ∫ h, h ∂μH

/-- Unapplied characterization of `bgPsi`. -/
theorem bgPsi_def (μH : Measure ℝ) (lamBg : ℝ) :
    bgPsi μH lamBg = fun lam ↦
      ((lam + lamBg) * ∫ h, h ^ 2 ∂μH) / (2 * (1 - (lam + lamBg) * ∫ h, h ∂μH)) +
        ∫ h, h ∂μH := by rfl

@[simp] theorem bgPsi_apply (μH : Measure ℝ) (lamBg lam : ℝ) :
    bgPsi μH lamBg lam =
      ((lam + lamBg) * ∫ h, h ^ 2 ∂μH) / (2 * (1 - (lam + lamBg) * ∫ h, h ∂μH)) +
        ∫ h, h ∂μH := by rfl

/-- Shift identity `ψ(λ, λ_bg) = ψ(λ + λ_bg)` relating `bgPsi` and `fcfsPsi`. -/
theorem bgPsi_eq_fcfsPsi_add (μH : Measure ℝ) (lamBg lam : ℝ) :
    bgPsi μH lamBg lam = fcfsPsi μH (lam + lamBg) := by rfl

/-- Busy-period transform summand `\phi(\lambda, \lambda_{\mathrm{bg}})` in Appendix B. -/
noncomputable def bgPhi (μH : Measure ℝ) (lamBg lam : ℝ) : ℝ :=
  (1 - (lam + lamBg) * ∫ h, h ∂μH) / (lam * ProbabilityTheory.mg1BusyLaplace lamBg μH lam)

/-- Unapplied characterization of `bgPhi`. -/
theorem bgPhi_def (μH : Measure ℝ) (lamBg : ℝ) :
    bgPhi μH lamBg = fun lam ↦
      (1 - (lam + lamBg) * ∫ h, h ∂μH) / (lam * mg1BusyLaplace lamBg μH lam) := by rfl

@[simp] theorem bgPhi_apply (μH : Measure ℝ) (lamBg lam : ℝ) :
    bgPhi μH lamBg lam =
      (1 - (lam + lamBg) * ∫ h, h ∂μH) / (lam * mg1BusyLaplace lamBg μH lam) := by rfl

/-- Appendix B three-term decomposition `E_λ[A] = ψ(λ, λ_bg) + λ_bg E[H] / λ + φ(λ, λ_bg)`. -/
theorem bgMeanAoI_eq_psi_add_phi (μH : Measure ℝ) (lamBg lam : ℝ) :
    bgMeanAoI μH lamBg lam =
      bgPsi μH lamBg lam + (lamBg * ∫ h, h ∂μH) / lam + bgPhi μH lamBg lam := by rfl

/-- Five-dimensional parameter vector `θ_λ = (E[H], E[H^2], λ_bg, ζ(λ, λ_bg), ζ'(λ, λ_bg))` in
Section II-C, Example 2. -/
noncomputable def bgTrueParam5 (μH : Measure ℝ) (lamBg lam : ℝ) : EuclideanSpace ℝ (Fin 5) :=
  WithLp.toLp 2 ![∫ h, h ∂μH, ∫ h, h ^ 2 ∂μH, lamBg,
    ProbabilityTheory.mg1BusyLaplace lamBg μH lam,
    ProbabilityTheory.mg1BusyLaplaceDeriv1 lamBg μH lam]

/-- Unapplied characterization of `bgTrueParam5`. -/
theorem bgTrueParam5_def (μH : Measure ℝ) (lamBg : ℝ) :
    bgTrueParam5 μH lamBg = fun lam ↦ WithLp.toLp 2 ![∫ h, h ∂μH, ∫ h, h ^ 2 ∂μH, lamBg,
      mg1BusyLaplace lamBg μH lam, mg1BusyLaplaceDeriv1 lamBg μH lam] := by rfl

@[simp] theorem bgTrueParam5_zero (μH : Measure ℝ) (lamBg lam : ℝ) :
    bgTrueParam5 μH lamBg lam 0 = ∫ h, h ∂μH := by rfl
@[simp] theorem bgTrueParam5_one (μH : Measure ℝ) (lamBg lam : ℝ) :
    bgTrueParam5 μH lamBg lam 1 = ∫ h, h ^ 2 ∂μH := by rfl
@[simp] theorem bgTrueParam5_two (μH : Measure ℝ) (lamBg lam : ℝ) :
    bgTrueParam5 μH lamBg lam 2 = lamBg := by rfl
@[simp] theorem bgTrueParam5_three (μH : Measure ℝ) (lamBg lam : ℝ) :
    bgTrueParam5 μH lamBg lam 3 = mg1BusyLaplace lamBg μH lam := by rfl
@[simp] theorem bgTrueParam5_four (μH : Measure ℝ) (lamBg lam : ℝ) :
    bgTrueParam5 μH lamBg lam 4 = mg1BusyLaplaceDeriv1 lamBg μH lam := by rfl

/-- Five-parameter structural AoI gradient `g(λ; θ)` in Section II-C, Example 2. -/
noncomputable def bgGrad5 (lam : ℝ) (θ : EuclideanSpace ℝ (Fin 5)) : ℝ :=
  θ 1 / (2 * (1 - (lam + θ 2) * θ 0) ^ 2) - (θ 2 * θ 0) / lam ^ 2 - θ 0 / (lam * θ 3) -
    (1 - (lam + θ 2) * θ 0) / (lam ^ 2 * (θ 3) ^ 2) * (θ 3 + lam * θ 4)

/-- Unapplied characterization of `bgGrad5`. -/
theorem bgGrad5_def (lam : ℝ) :
    bgGrad5 lam = fun θ ↦ θ 1 / (2 * (1 - (lam + θ 2) * θ 0) ^ 2) - (θ 2 * θ 0) / lam ^ 2 -
      θ 0 / (lam * θ 3) - (1 - (lam + θ 2) * θ 0) / (lam ^ 2 * (θ 3) ^ 2) *
        (θ 3 + lam * θ 4) := by rfl

@[simp] theorem bgGrad5_apply (lam : ℝ) (θ : EuclideanSpace ℝ (Fin 5)) :
    bgGrad5 lam θ = θ 1 / (2 * (1 - (lam + θ 2) * θ 0) ^ 2) - (θ 2 * θ 0) / lam ^ 2 -
      θ 0 / (lam * θ 3) - (1 - (lam + θ 2) * θ 0) / (lam ^ 2 * (θ 3) ^ 2) *
        (θ 3 + lam * θ 4) := by rfl

/-- Three-dimensional parameter vector `θ_λ = (λ_bg, ζ(λ, λ_bg), ζ'(λ, λ_bg))` in Section IV-B
when `μH` is known. -/
noncomputable def bgTrueParam3 (μH : Measure ℝ) (lamBg lam : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![lamBg, ProbabilityTheory.mg1BusyLaplace lamBg μH lam,
    ProbabilityTheory.mg1BusyLaplaceDeriv1 lamBg μH lam]

/-- Unapplied characterization of `bgTrueParam3`. -/
theorem bgTrueParam3_def (μH : Measure ℝ) (lamBg : ℝ) :
    bgTrueParam3 μH lamBg = fun lam ↦ WithLp.toLp 2 ![lamBg,
      mg1BusyLaplace lamBg μH lam, mg1BusyLaplaceDeriv1 lamBg μH lam] := by rfl

@[simp] theorem bgTrueParam3_zero (μH : Measure ℝ) (lamBg lam : ℝ) :
    bgTrueParam3 μH lamBg lam 0 = lamBg := by rfl
@[simp] theorem bgTrueParam3_one (μH : Measure ℝ) (lamBg lam : ℝ) :
    bgTrueParam3 μH lamBg lam 1 = mg1BusyLaplace lamBg μH lam := by rfl
@[simp] theorem bgTrueParam3_two (μH : Measure ℝ) (lamBg lam : ℝ) :
    bgTrueParam3 μH lamBg lam 2 = mg1BusyLaplaceDeriv1 lamBg μH lam := by rfl

/-- Three-parameter structural AoI gradient `g(λ; θ)` in Section IV-B with known `μH`. -/
noncomputable def bgGrad3 (μH : Measure ℝ) (lam : ℝ) (θ : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  (∫ h, h ^ 2 ∂μH) / (2 * (1 - (lam + θ 0) * ∫ h, h ∂μH) ^ 2) -
    (θ 0 * ∫ h, h ∂μH) / lam ^ 2 - (∫ h, h ∂μH) / (lam * θ 1) -
    (1 - (lam + θ 0) * ∫ h, h ∂μH) / (lam ^ 2 * (θ 1) ^ 2) * (θ 1 + lam * θ 2)

/-- Unapplied characterization of `bgGrad3`. -/
theorem bgGrad3_def (μH : Measure ℝ) (lam : ℝ) :
    bgGrad3 μH lam = fun θ ↦ (∫ h, h ^ 2 ∂μH) / (2 * (1 - (lam + θ 0) * ∫ h, h ∂μH) ^ 2) -
      (θ 0 * ∫ h, h ∂μH) / lam ^ 2 - (∫ h, h ∂μH) / (lam * θ 1) -
      (1 - (lam + θ 0) * ∫ h, h ∂μH) / (lam ^ 2 * (θ 1) ^ 2) * (θ 1 + lam * θ 2) := by rfl

@[simp] theorem bgGrad3_apply (μH : Measure ℝ) (lam : ℝ) (θ : EuclideanSpace ℝ (Fin 3)) :
    bgGrad3 μH lam θ = (∫ h, h ^ 2 ∂μH) / (2 * (1 - (lam + θ 0) * ∫ h, h ∂μH) ^ 2) -
      (θ 0 * ∫ h, h ∂μH) / lam ^ 2 - (∫ h, h ∂μH) / (lam * θ 1) -
      (1 - (lam + θ 0) * ∫ h, h ∂μH) / (lam ^ 2 * (θ 1) ^ 2) * (θ 1 + lam * θ 2) := by rfl

/-- Scalar reduced AoI gradient `g^\circ(λ; λ_bg)` in Section IV-B. -/
noncomputable def bgGradScalar (μH : Measure ℝ) (lam lamBg : ℝ) : ℝ :=
  let ζ := ProbabilityTheory.mg1BusyLaplace lamBg μH lam
  let ζ' := ProbabilityTheory.mg1BusyLaplaceDeriv1 lamBg μH lam
  (∫ h, h ^ 2 ∂μH) / (2 * (1 - (lam + lamBg) * ∫ h, h ∂μH) ^ 2) -
    (lamBg * ∫ h, h ∂μH) / lam ^ 2 - (∫ h, h ∂μH) / (lam * ζ) -
    (1 - (lam + lamBg) * ∫ h, h ∂μH) / (lam ^ 2 * ζ ^ 2) * (ζ + lam * ζ')

/-- Unapplied characterization of `bgGradScalar`. -/
theorem bgGradScalar_def (μH : Measure ℝ) (lam : ℝ) :
    bgGradScalar μH lam = fun lamBg ↦
      let ζ := mg1BusyLaplace lamBg μH lam
      let ζ' := mg1BusyLaplaceDeriv1 lamBg μH lam
      (∫ h, h ^ 2 ∂μH) / (2 * (1 - (lam + lamBg) * ∫ h, h ∂μH) ^ 2) -
        (lamBg * ∫ h, h ∂μH) / lam ^ 2 - (∫ h, h ∂μH) / (lam * ζ) -
        (1 - (lam + lamBg) * ∫ h, h ∂μH) / (lam ^ 2 * ζ ^ 2) * (ζ + lam * ζ') := by rfl

@[simp] theorem bgGradScalar_apply (μH : Measure ℝ) (lam lamBg : ℝ) :
    bgGradScalar μH lam lamBg =
      let ζ := mg1BusyLaplace lamBg μH lam
      let ζ' := mg1BusyLaplaceDeriv1 lamBg μH lam
      (∫ h, h ^ 2 ∂μH) / (2 * (1 - (lam + lamBg) * ∫ h, h ∂μH) ^ 2) -
        (lamBg * ∫ h, h ∂μH) / lam ^ 2 - (∫ h, h ∂μH) / (lam * ζ) -
        (1 - (lam + lamBg) * ∫ h, h ∂μH) / (lam ^ 2 * ζ ^ 2) * (ζ + lam * ζ') := by rfl

/-- One-dimensional Euclidean parameter vector `θ = (λ_bg)` for reduced Example 2 optimization. -/
noncomputable def bgTrueParam1 (lamBg : ℝ) : EuclideanSpace ℝ (Fin 1) :=
  WithLp.toLp 2 (fun _ ↦ lamBg)

/-- Unapplied characterization of `bgTrueParam1`. -/
theorem bgTrueParam1_def :
    bgTrueParam1 = fun lamBg ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ lamBg) := by rfl

@[simp] theorem bgTrueParam1_apply (lamBg : ℝ) (i : Fin 1) :
    bgTrueParam1 lamBg i = lamBg := by rfl

/-- Coordinate `0` evaluation of `bgTrueParam1`. -/
theorem bgTrueParam1_zero (lamBg : ℝ) : bgTrueParam1 lamBg 0 = lamBg := by rfl

/-- One-dimensional Euclidean wrapper `bgGradReduced μH lam θ = g^\circ(λ; θ_0)` matching
`RegularityAssumptions` with `d = 1`. -/
noncomputable def bgGradReduced (μH : Measure ℝ) (lam : ℝ) (θ : EuclideanSpace ℝ (Fin 1)) : ℝ :=
  bgGradScalar μH lam (θ 0)

/-- Unapplied characterization of `bgGradReduced`. -/
theorem bgGradReduced_def (μH : Measure ℝ) (lam : ℝ) :
    bgGradReduced μH lam = fun θ ↦ bgGradScalar μH lam (θ 0) := by rfl

@[simp] theorem bgGradReduced_apply (μH : Measure ℝ) (lam : ℝ) (θ : EuclideanSpace ℝ (Fin 1)) :
    bgGradReduced μH lam θ = bgGradScalar μH lam (θ 0) := by rfl

/-- Compatibility `g^\circ(λ; λ_bg) = g_3(λ; θ_{3,λ})` in Section IV-B. -/
theorem bgGradScalar_eq_bgGrad3 (μH : Measure ℝ) (lam lamBg : ℝ) :
    bgGradScalar μH lam lamBg = bgGrad3 μH lam (bgTrueParam3 μH lamBg lam) := by rfl

/-- Compatibility `g^\circ(λ; λ_bg) = g_5(λ; θ_{5,λ})` in Section II-C. -/
theorem bgGradScalar_eq_bgGrad5 (μH : Measure ℝ) (lam lamBg : ℝ) :
    bgGradScalar μH lam lamBg = bgGrad5 lam (bgTrueParam5 μH lamBg lam) := by rfl

/-- Compatibility `g_3(λ; θ_{3,λ}) = g_5(λ; θ_{5,λ})` between the 3- and 5-parameter forms. -/
theorem bgGrad3_trueParam3_eq_bgGrad5_trueParam5 (μH : Measure ℝ) (lam lamBg : ℝ) :
    bgGrad3 μH lam (bgTrueParam3 μH lamBg lam) = bgGrad5 lam (bgTrueParam5 μH lamBg lam) := by rfl

/-- Compatibility `bgGradReduced μH lam (bgTrueParam1 lamBg) = bgGradScalar μH lam lamBg`. -/
theorem bgGradReduced_trueParam1 (μH : Measure ℝ) (lam lamBg : ℝ) :
    bgGradReduced μH lam (bgTrueParam1 lamBg) = bgGradScalar μH lam lamBg := by rfl

/-- Exact differentiation of `bgMeanAoI μH lamBg` at any subcritical rate `0 < lam` with
`0 ≤ lamBg` and `(lam + lamBg) * E[H] < 1`. -/
theorem hasDerivAt_bgMeanAoI {μH : Measure ℝ} [IsProbabilityMeasure μH]
    (hsupp : μH (Set.Iio 0) = 0) (hH2 : MemLp id 2 μH) {lam lamBg : ℝ}
    (hlam : 0 < lam) (hlamBg : 0 ≤ lamBg) (hrho : (lam + lamBg) * ∫ h, h ∂μH < 1) :
    HasDerivAt (bgMeanAoI μH lamBg) (bgGradScalar μH lam lamBg) lam := by
  have hH1 : Integrable id μH := hH2.integrable one_le_two
  have hm1_nn : 0 ≤ ∫ h, h ∂μH := integral_id_nonneg_of_Iio_zero hsupp
  have hrhoBg : mg1TrafficIntensity lamBg μH < 1 := by rw [mg1TrafficIntensity_def]; nlinarith
  have hpsi : HasDerivAt (bgPsi μH lamBg)
      ((∫ h, h ^ 2 ∂μH) / (2 * (1 - (lam + lamBg) * ∫ h, h ∂μH) ^ 2)) lam := by
    rw [bgPsi_def]; exact hasDerivAt_psi_aux hH2 hrho
  have hmid : HasDerivAt (fun t : ℝ ↦ (lamBg * ∫ h, h ∂μH) / t)
      (-(lamBg * ∫ h, h ∂μH) / lam ^ 2) lam := by
    refine ((hasDerivAt_const lam (lamBg * ∫ h, h ∂μH)).div
      (hasDerivAt_id lam) hlam.ne').congr_deriv ?_
    dsimp only [id]; field_simp [hlam.ne']; ring
  have hζ_pos : 0 < mg1BusyLaplace lamBg μH lam :=
    mg1BusyLaplace_pos hsupp hlamBg hlam.le (Or.inr hlam)
  have hphi : HasDerivAt (bgPhi μH lamBg)
      (-(∫ h, h ∂μH) / (lam * mg1BusyLaplace lamBg μH lam) -
        (1 - (lam + lamBg) * ∫ h, h ∂μH) / (lam ^ 2 * mg1BusyLaplace lamBg μH lam ^ 2) *
          (mg1BusyLaplace lamBg μH lam + lam * mg1BusyLaplaceDeriv1 lamBg μH lam)) lam := by
    have hphi0 := hasDerivAt_phi_aux (a := 1 - lamBg * ∫ h, h ∂μH) (c := ∫ h, h ∂μH)
      hlam hζ_pos (hasDerivAt_mg1BusyLaplace hsupp hlamBg hH1 hrhoBg hlam)
    have hfun : bgPhi μH lamBg = fun t ↦ (1 - lamBg * ∫ h, h ∂μH - t * ∫ h, h ∂μH) /
        (t * mg1BusyLaplace lamBg μH t) := by ext t; rw [bgPhi_apply]; congr 1; ring
    rw [hfun]; exact hphi0.congr_deriv (by congr 2; ring)
  have heq : bgMeanAoI μH lamBg =
      fun t ↦ bgPsi μH lamBg t + (lamBg * ∫ h, h ∂μH) / t + bgPhi μH lamBg t := by
    ext t; exact bgMeanAoI_eq_psi_add_phi μH lamBg t
  rw [heq]; refine ((hpsi.add hmid).add hphi).congr_deriv ?_
  rw [bgGradScalar_apply]; dsimp only; ring

private noncomputable def bgDeriv2Val (μH : Measure ℝ) (lamBg lam : ℝ) : ℝ :=
  ((∫ h, h ∂μH) * (∫ h, h ^ 2 ∂μH)) / (1 - (lam + lamBg) * ∫ h, h ∂μH) ^ 3 +
    2 * (lamBg * ∫ h, h ∂μH) / lam ^ 3 +
    phiDeriv2Val (1 - lamBg * ∫ h, h ∂μH) (∫ h, h ∂μH) lam (mg1BusyLaplace lamBg μH lam)
      (mg1BusyLaplaceDeriv1 lamBg μH lam) (mg1BusyLaplaceDeriv2 lamBg μH lam)

private lemma hasDerivAt_bgGradScalar {μH : Measure ℝ} [IsProbabilityMeasure μH]
    (hsupp : μH (Set.Iio 0) = 0) (hH1 : Integrable id μH) {lam lamBg : ℝ}
    (hlam : 0 < lam) (hlamBg : 0 ≤ lamBg) (hrho : (lam + lamBg) * ∫ h, h ∂μH < 1) :
    HasDerivAt (fun t ↦ bgGradScalar μH t lamBg) (bgDeriv2Val μH lamBg lam) lam := by
  have hm1_nn : 0 ≤ ∫ h, h ∂μH := integral_id_nonneg_of_Iio_zero hsupp
  have hrhoBg : mg1TrafficIntensity lamBg μH < 1 := by rw [mg1TrafficIntensity_def]; nlinarith
  have hpsi' := hasDerivAt_psi_deriv_aux (m₂ := ∫ h, h ^ 2 ∂μH) hrho
  have hmid' : HasDerivAt (fun t : ℝ ↦ -((lamBg * ∫ h, h ∂μH) / t ^ 2))
      (2 * (lamBg * ∫ h, h ∂μH) / lam ^ 3) lam := by
    have hsq : HasDerivAt (fun t : ℝ ↦ t ^ 2) (1 * lam + lam * 1) lam := by
      have hmul : HasDerivAt (fun t : ℝ ↦ t * t) (1 * lam + lam * 1) lam :=
        (hasDerivAt_id lam).mul (hasDerivAt_id lam)
      simpa only [sq] using hmul
    refine (((hasDerivAt_const lam (lamBg * ∫ h, h ∂μH)).div hsq
      (pow_ne_zero 2 hlam.ne')).neg).congr_deriv ?_
    field_simp [hlam.ne']; ring
  have hζ_pos : 0 < mg1BusyLaplace lamBg μH lam :=
    mg1BusyLaplace_pos hsupp hlamBg hlam.le (Or.inr hlam)
  have hphi' := hasDerivAt_phi_deriv_aux (a := 1 - lamBg * ∫ h, h ∂μH) (c := ∫ h, h ∂μH)
    hlam hζ_pos (hasDerivAt_mg1BusyLaplace hsupp hlamBg hH1 hrhoBg hlam)
    (hasDerivAt_mg1BusyLaplaceDeriv1 hsupp hlamBg hH1 hrhoBg hlam)
  let G : ℝ → ℝ := fun t ↦ (∫ h, h ^ 2 ∂μH) / (2 * (1 - (t + lamBg) * ∫ h, h ∂μH) ^ 2) +
    -((lamBg * ∫ h, h ∂μH) / t ^ 2) + (-(∫ h, h ∂μH) / (t * mg1BusyLaplace lamBg μH t) -
      (1 - lamBg * ∫ h, h ∂μH - t * ∫ h, h ∂μH) / (t ^ 2 * mg1BusyLaplace lamBg μH t ^ 2) *
        (mg1BusyLaplace lamBg μH t + t * mg1BusyLaplaceDeriv1 lamBg μH t))
  have hsum : HasDerivAt G (bgDeriv2Val μH lamBg lam) lam := (hpsi'.add hmid').add hphi'
  have hfun : G = fun t ↦ bgGradScalar μH t lamBg := by
    ext t; dsimp only [G]; rw [bgGradScalar_apply]; dsimp only; ring
  rwa [hfun] at hsum

/-- Continuous differentiability (`C^1`) of `bgMeanAoI μH lamBg` on the subcritical region
`{lam : ℝ | 0 < lam ∧ (lam + lamBg) * ∫ h, h ∂μH < 1}`. -/
theorem contDiffOn_bgMeanAoI {μH : Measure ℝ} [IsProbabilityMeasure μH]
    (hsupp : μH (Set.Iio 0) = 0) (hH2 : MemLp id 2 μH) {lamBg : ℝ} (hlamBg : 0 ≤ lamBg) :
    ContDiffOn ℝ 1 (bgMeanAoI μH lamBg) {lam : ℝ | 0 < lam ∧ (lam + lamBg) * ∫ h, h ∂μH < 1} :=
  contDiffOn_one_of_hasDerivAt2 (isOpen_subcritRegion _ lamBg)
    (fun _ h ↦ hasDerivAt_bgMeanAoI hsupp hH2 h.1 hlamBg h.2)
    (fun _ h ↦ hasDerivAt_bgGradScalar hsupp (hH2.integrable one_le_two) h.1 hlamBg h.2)

/-- **Theorem 6 (`\label{thm:FB_convex}`, region form)**: `bgMeanAoI μH lamBg` is strictly convex
on the subcritical stability region `{lam : ℝ | 0 < lam ∧ (lam + lamBg) * ∫ h, h ∂μH < 1}` for
every `0 ≤ lamBg`. -/
theorem thm_FB_convex_region {μH : Measure ℝ} [IsProbabilityMeasure μH]
    (hsupp : μH (Set.Iio 0) = 0) (hH2 : MemLp id 2 μH) {lamBg : ℝ} (hlamBg : 0 ≤ lamBg) :
    StrictConvexOn ℝ {lam : ℝ | 0 < lam ∧ (lam + lamBg) * ∫ h, h ∂μH < 1}
      (bgMeanAoI μH lamBg) := by
  have hH1 : Integrable id μH := hH2.integrable one_le_two
  refine strictConvexOn_of_hasDerivAt2_pos (isOpen_subcritRegion _ lamBg)
    (convex_subcritRegion _ lamBg)
    (fun _ h ↦ hasDerivAt_bgMeanAoI hsupp hH2 h.1 hlamBg h.2)
    (fun _ h ↦ hasDerivAt_bgGradScalar hsupp hH1 h.1 hlamBg h.2) fun lam ⟨hlam, hrho⟩ ↦ ?_
  dsimp only [bgDeriv2Val]
  have hm1_nn : 0 ≤ ∫ h, h ∂μH := integral_id_nonneg_of_Iio_zero hsupp
  have hζ_pos : 0 < mg1BusyLaplace lamBg μH lam :=
    mg1BusyLaplace_pos hsupp hlamBg hlam.le (Or.inr hlam)
  obtain ⟨hi1, hi2⟩ := cor_zeta_ineq hsupp hH1 hlam hlamBg hrho
  rcases hm1_nn.eq_or_lt with hm1_zero | hm1_pos
  · have hd1_zero : mg1BusyLaplaceDeriv1 lamBg μH lam = 0 := by
      let a := lam + lamBg * (1 - mg1BusyLaplace lamBg μH lam)
      have ha : 0 ≤ a := add_nonneg hlam.le
        (mul_nonneg hlamBg (sub_nonneg.mpr (mg1BusyLaplace_mem_Icc lamBg μH lam).2))
      have habs := abs_serviceLaplaceDeriv1_le hsupp hH1 ha; rw [← hm1_zero] at habs
      have hsa : serviceLaplaceDeriv1 μH a = 0 := abs_nonpos_iff.mp habs
      rw [mg1BusyLaplaceDeriv1_apply]; dsimp only
      change serviceLaplaceDeriv1 μH a / (1 + lamBg * serviceLaplaceDeriv1 μH a) = 0
      rw [hsa, zero_div]
    rw [← hm1_zero, zero_mul, zero_div, mul_zero, mul_zero, zero_div, add_zero, zero_add,
      sub_zero, hd1_zero]
    exact phiDeriv2Val_pos_of_deriv1_zero hlam hζ_pos zero_lt_one hi2
  · have hm2_pos : 0 < ∫ h, h ^ 2 ∂μH :=
      lt_of_lt_of_le (sq_pos_of_pos hm1_pos) (sq_integral_le_integral_sq hH2)
    have hpsi_pos :
        0 < ((∫ h, h ∂μH) * (∫ h, h ^ 2 ∂μH)) / (1 - (lam + lamBg) * ∫ h, h ∂μH) ^ 3 :=
      div_pos (mul_pos hm1_pos hm2_pos) (pow_pos (sub_pos.mpr hrho) 3)
    have hphi_nn := phiDeriv2Val_nonneg (a := 1 - lamBg * ∫ h, h ∂μH) hlam hζ_pos
      (by linarith [hrho]) hm1_pos.le hi1 hi2
    exact add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg hpsi_pos (by positivity)) hphi_nn

/-- **Theorem 6**: when `0 < E[H]`, `E[H^2] < ∞`, and `0 ≤ lamBg`,
`bgMeanAoI μH lamBg` is strictly convex on the subcritical interval `(0, 1 / E[H] - lamBg)`. -/
theorem thm_FB_convex {μH : Measure ℝ} [IsProbabilityMeasure μH] (hsupp : μH (Set.Iio 0) = 0)
    (hH2 : MemLp id 2 μH) (hpos : 0 < ∫ h, h ∂μH) {lamBg : ℝ} (hlamBg : 0 ≤ lamBg) :
    StrictConvexOn ℝ (Set.Ioo 0 ((∫ h, h ∂μH)⁻¹ - lamBg)) (bgMeanAoI μH lamBg) := by
  have hset : Set.Ioo 0 ((∫ h, h ∂μH)⁻¹ - lamBg) =
      {lam : ℝ | 0 < lam ∧ (lam + lamBg) * ∫ h, h ∂μH < 1} := by
    ext lam; simp only [Set.mem_Ioo, Set.mem_ofPred_eq, and_congr_right_iff]; intro _
    rw [lt_sub_iff_add_lt, ← one_div, lt_div_iff₀ hpos]
  rw [hset]; exact thm_FB_convex_region hsupp hH2 hlamBg

/-! ### Formalization Note Counterexample and Concrete Exponential Witnesses -/

private lemma expMeasure_Iio_zero (r : ℝ) : expMeasure r (Set.Iio 0) = 0 := by
  rcases le_or_gt r 0 with hr | hr
  · rw [expMeasure_of_nonpos hr]; simp
  · have hae : ∀ᵐ x ∂expMeasure r, 0 < x := ae_pos_expMeasure r
    rw [ae_iff] at hae
    exact measure_mono_null (fun x hx ↦ not_lt.mpr (Set.mem_Iio.mp hx).le) hae

private lemma mg1BusyLaplace_expMeasure_one_half_eval {lam x : ℝ} (hlam : 0 < lam)
    (hx : x ∈ Set.Icc 0 1) (heq : x = 1 / (1 + (lam + (1 / 2) * (1 - x)))) :
    mg1BusyLaplace (1 / 2) (expMeasure 1) lam = x := by
  have _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  have hθ : 0 ≤ lam + (1 / 2) * (1 - x) :=
    add_nonneg hlam.le (mul_nonneg (by norm_num) (sub_nonneg.mpr hx.2))
  have hfp : x = serviceLaplace (expMeasure 1) (lam + (1 / 2) * (1 - x)) := by
    rw [serviceLaplace_expMeasure zero_lt_one hθ]; exact heq
  exact (eq_mg1BusyLaplace_of_fixedPoint (expMeasure_Iio_zero 1) (by norm_num) hlam.le
    (Or.inr hlam) hx hfp).symm

/-- **Formalization-note counterexample for Theorem 6**: for exponential
unit-rate service times `μH = expMeasure 1` (`E[H] = 1`, `E[H^2] = 2`, `MemLp id 2 μH`,
`μH (Set.Iio 0) = 0`) and subcritical background rate `lamBg = 1 / 2 > 0`
(`lamBg * E[H] = 1 / 2 < 1`), `bgMeanAoI` is **not** convex on the unadjusted interval
`(0, 1 / E[H]) = (0, 1)`, refuted strictly inside the pole-free supercritical subinterval
`(1 / 2, 1)` at `15 / 28, 3 / 4, 51 / 55`. -/
theorem not_convexOn_bgMeanAoI_unadjusted_Ioo :
    ¬ ConvexOn ℝ (Set.Ioo 0 (∫ h, h ∂(ProbabilityTheory.expMeasure 1))⁻¹)
        (bgMeanAoI (ProbabilityTheory.expMeasure 1) (1 / 2)) := by
  intro hconv
  have hm1 : ∫ h, h ∂(expMeasure 1) = 1 :=
    (integral_id_expMeasure (r := 1) zero_lt_one).trans (by norm_num)
  have hm2 : ∫ h, h ^ 2 ∂(expMeasure 1) = 2 :=
    (integral_sq_expMeasure (r := 1) zero_lt_one).trans (by norm_num)
  rw [hm1, inv_one] at hconv
  have hζ1 : mg1BusyLaplace (1 / 2) (expMeasure 1) (15 / 28) = 4 / 7 :=
    mg1BusyLaplace_expMeasure_one_half_eval (by norm_num) ⟨by norm_num, by norm_num⟩ (by norm_num)
  have hζ2 : mg1BusyLaplace (1 / 2) (expMeasure 1) (3 / 4) = 1 / 2 :=
    mg1BusyLaplace_expMeasure_one_half_eval (by norm_num) ⟨by norm_num, by norm_num⟩ (by norm_num)
  have hζ3 : mg1BusyLaplace (1 / 2) (expMeasure 1) (51 / 55) = 5 / 11 :=
    mg1BusyLaplace_expMeasure_one_half_eval (by norm_num) ⟨by norm_num, by norm_num⟩ (by norm_num)
  have hineq := hconv.2 (show (15 / 28 : ℝ) ∈ Set.Ioo 0 1 by norm_num)
    (show (51 / 55 : ℝ) ∈ Set.Ioo 0 1 by norm_num)
    (show (0 : ℝ) ≤ 91 / 201 by norm_num) (show (0 : ℝ) ≤ 110 / 201 by norm_num) (by norm_num)
  rw [show (91 / 201 : ℝ) • (15 / 28 : ℝ) + (110 / 201 : ℝ) • (51 / 55 : ℝ) = 3 / 4 by
    norm_num] at hineq
  simp only [smul_eq_mul, bgMeanAoI_apply, hm1, hm2, hζ1, hζ2, hζ3] at hineq
  norm_num at hineq

/-- Corollary of `not_convexOn_bgMeanAoI_unadjusted_Ioo`: `bgMeanAoI (expMeasure 1) (1 / 2)` is
not strictly convex on the unadjusted interval `(0, 1 / E[H])`. -/
theorem not_strictConvexOn_bgMeanAoI_unadjusted_Ioo :
    ¬ StrictConvexOn ℝ (Set.Ioo 0 (∫ h, h ∂(ProbabilityTheory.expMeasure 1))⁻¹)
        (bgMeanAoI (ProbabilityTheory.expMeasure 1) (1 / 2)) :=
  fun h ↦ not_convexOn_bgMeanAoI_unadjusted_Ioo h.convexOn

/-- Concrete intended-domain non-vacuity witness on `expMeasure 2` (`E[H] = 1 / 2`,
`E[H^2] = 1 / 2`): verifies strict convexity and closed-form mean AoI and gradient values for both
Example 1 (on `(0, 2)` at `lam = 1`) and Example 2 with `lamBg = 1` (on `(0, 1)` at
`lam = 2 / 3`). -/
theorem aoi_convexity_expMeasure_two_witness :
    StrictConvexOn ℝ (Set.Ioo 0 2) (fcfsMeanAoI (ProbabilityTheory.expMeasure 2)) ∧
      fcfsMeanAoI (ProbabilityTheory.expMeasure 2) 1 = 7 / 4 ∧
      HasDerivAt (fcfsMeanAoI (ProbabilityTheory.expMeasure 2)) (-1 / 4) 1 ∧
      StrictConvexOn ℝ (Set.Ioo 0 1) (bgMeanAoI (ProbabilityTheory.expMeasure 2) 1) ∧
      bgMeanAoI (ProbabilityTheory.expMeasure 2) 1 (2 / 3) = 33 / 8 ∧
      HasDerivAt (bgMeanAoI (ProbabilityTheory.expMeasure 2) 1) (711 / 112) (2 / 3) := by
  let μH := expMeasure 2
  have _ : IsProbabilityMeasure μH := isProbabilityMeasure_expMeasure zero_lt_two
  have hsupp : μH (Set.Iio 0) = 0 := expMeasure_Iio_zero 2
  have hH2 : MemLp id 2 μH := memLp_id_expMeasure zero_lt_two
  have hm1 : ∫ h, h ∂μH = 1 / 2 := (integral_id_expMeasure zero_lt_two).trans (by norm_num)
  have hm2 : ∫ h, h ^ 2 ∂μH = 1 / 2 := (integral_sq_expMeasure zero_lt_two).trans (by norm_num)
  have hconv1 : StrictConvexOn ℝ (Set.Ioo 0 2) (fcfsMeanAoI μH) := by
    have h := thm_FD_convex hsupp hH2 (by rw [hm1]; norm_num)
    rwa [hm1, show ((1 / 2 : ℝ)⁻¹ : ℝ) = 2 by norm_num] at h
  have hlap1 : serviceLaplace μH 1 = 2 / 3 :=
    (serviceLaplace_expMeasure zero_lt_two zero_le_one).trans (by norm_num)
  have hd1_1 : serviceLaplaceDeriv1 μH 1 = -2 / 9 := by
    have hev : serviceLaplace μH =ᶠ[𝓝 (1 : ℝ)] fun θ ↦ 2 / (2 + θ) := by
      filter_upwards [Ioi_mem_nhds zero_lt_one] with θ hθ
      exact serviceLaplace_expMeasure zero_lt_two hθ.le
    have hd_closed : HasDerivAt (fun θ : ℝ ↦ 2 / (2 + θ)) (-2 / 9) 1 :=
      ((hasDerivAt_const (1 : ℝ) (2 : ℝ)).div ((hasDerivAt_id (1 : ℝ)).const_add 2)
        (by norm_num)).congr_deriv (by norm_num)
    exact ((hasDerivAt_serviceLaplace hsupp zero_lt_one).congr_of_eventuallyEq hev.symm).unique
      hd_closed
  have hval1 : fcfsMeanAoI μH 1 = 7 / 4 := by rw [fcfsMeanAoI_apply, hm1, hm2, hlap1]; norm_num
  have hderiv1 : HasDerivAt (fcfsMeanAoI μH) (-1 / 4) 1 := by
    refine (hasDerivAt_fcfsMeanAoI hsupp hH2 zero_lt_one (by rw [hm1]; norm_num)).congr_deriv ?_
    simp only [fcfsGrad_apply, fcfsTrueParam_zero, fcfsTrueParam_one, fcfsTrueParam_two,
      fcfsTrueParam_three, hm1, hm2, hlap1, hd1_1]; norm_num
  have hconv2 : StrictConvexOn ℝ (Set.Ioo 0 1) (bgMeanAoI μH 1) := by
    have h := thm_FB_convex hsupp hH2 (by rw [hm1]; norm_num) (lamBg := 1) zero_le_one
    rwa [hm1, show (1 / 2 : ℝ)⁻¹ - 1 = 1 by norm_num] at h
  obtain ⟨hζ_val, hζ'_val⟩ := mg1BusyLaplace_expMeasure_witness
  have hval2 : bgMeanAoI μH 1 (2 / 3) = 33 / 8 := by
    rw [bgMeanAoI_apply, hm1, hm2]; dsimp only [μH]; rw [hζ_val]; norm_num
  have hderiv2 : HasDerivAt (bgMeanAoI μH 1) (711 / 112) (2 / 3) := by
    refine (hasDerivAt_bgMeanAoI hsupp hH2 (by norm_num) zero_le_one
      (by rw [hm1]; norm_num)).congr_deriv ?_
    rw [bgGradScalar_apply, hm1, hm2]; dsimp only [μH]; rw [hζ_val, hζ'_val]; norm_num
  exact ⟨hconv1, hval1, hderiv1, hconv2, hval2, hderiv2⟩

end Papers.arxiv_2610_13142
