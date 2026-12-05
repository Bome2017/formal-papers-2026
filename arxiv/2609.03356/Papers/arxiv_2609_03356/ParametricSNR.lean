module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohamed Akrout, Robert W. Heath,
   "Finite-SNR Closed Form for the Square Marčenko-Pastur MIMO Capacity", arXiv:2609.03356 (v1),
   https://arxiv.org/abs/2609.03356v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_03356.WaterfillingModel

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

/-!
# Trigonometric Parametrization and Parametric Operating SNR at $\beta = 1$

This module formalizes the trigonometric change of variable $\lambda = 4\sin^2\theta$ for the
square ($\beta = 1$) Marčenko–Pastur law, the raised-cosine pushforward identity
$f_1(\lambda)\,d\lambda = \frac{4}{\pi}\cos^2\theta\,d\theta$, the reference cutoff angle
$\theta_0 \in (0, \pi/2)$ defined by
$\sin^2\theta_0 = \lambda_{\mathrm{cut}}/4 = 1/(4\nu\,\mathsf{SNR})$,
the auxiliary trigonometric integrals $J_0(\theta_0)$ and $K_0(\theta_0)$, and the closed-form
parametric operating signal-to-noise ratio $\mathsf{SNR}(\theta_0)$, proving that
$\theta_0 \mapsto \mathsf{SNR}(\theta_0)$ is a strictly decreasing bijection from $(0, \pi/2)$
onto $(0, \infty)$ with $\mathsf{SNR}(\theta_0) \to 0$ as $\theta_0 \to \pi/2$ and
$\mathsf{SNR}(\theta_0) \sim 1/(4\theta_0^2) \to \infty$ as $\theta_0 \to 0^+$.

## Main declarations

* `Papers.arxiv_2609_03356.lambdaOfAngle`, `Papers.arxiv_2609_03356.angleOfCutoff`,
  `Papers.arxiv_2609_03356.hasDerivAt_lambdaOfAngle`,
  `Papers.arxiv_2609_03356.bijOn_lambdaOfAngle_Ioc`,
  `Papers.arxiv_2609_03356.bijOn_lambdaOfAngle_Ioo`: trigonometric eigenvalue map
  $\lambda(\theta) = 4\sin^2\theta$, inverse cutoff-angle map
  $\theta_0(\lambda) = \arcsin(\sqrt{\lambda}/2)$, derivative $8\sin\theta\cos\theta$, and
  bijections $(0, \pi/2] \leftrightarrow (0, 4]$ and $(0, \pi/2) \leftrightarrow (0, 4)$.
* `Papers.arxiv_2609_03356.sqrt_four_sub_lambdaOfAngle_div`,
  `Papers.arxiv_2609_03356.mpSquareDensity_lambdaOfAngle_mul_deriv`,
  `Papers.arxiv_2609_03356.inv_lambdaOfAngle_mul_mpSquareDensity_mul_deriv`: raised-cosine
  pushforward $f_1(\lambda(\theta)) \cdot 8\sin\theta\cos\theta = \frac{4}{\pi}\cos^2\theta$ and
  weighted reciprocal pushforward $\frac{1}{\pi}\cot^2\theta$.
* `Papers.arxiv_2609_03356.kappaOfAngle`,
  `Papers.arxiv_2609_03356.sin_sq_eq_waterfillCutoff_div_four_iff`,
  `Papers.arxiv_2609_03356.waterfillCutoff_one_eq_lambdaOfAngle`: water-level product
  $\kappa(\theta_0) = \nu\,\mathsf{SNR} = \frac{1}{4\sin^2\theta_0}$ and equivalence with
  $\sin^2\theta_0 = \lambda_{\mathrm{cut}}/4$.
* `Papers.arxiv_2609_03356.integralJ0`, `Papers.arxiv_2609_03356.integralK0`,
  `Papers.arxiv_2609_03356.integral_cos_sq_eq_integralJ0`,
  `Papers.arxiv_2609_03356.integral_cot_sq_eq_integralK0`,
  `Papers.arxiv_2609_03356.integral_mpSquareDensity_eq_four_div_pi_mul_integralJ0`,
  `Papers.arxiv_2609_03356.integral_inv_mul_mpSquareDensity_eq_one_div_pi_mul_integralK0`:
  closed-form trigonometric integrals $J_0(\theta_0)$ and $K_0(\theta_0)$ and change-of-variables
  reductions of the truncated Marčenko–Pastur moments.
* `Papers.arxiv_2609_03356.parametricSNR`,
  `Papers.arxiv_2609_03356.integralJ0_div_sin_sq_sub_integralK0`,
  `Papers.arxiv_2609_03356.pi_mul_parametricSNR_eq`,
  `Papers.arxiv_2609_03356.mpPowerConstraintIntegral_one_eq_one_iff`,
  `Papers.arxiv_2609_03356.mpPowerConstraintIntegral_one_parametricSNR`: closed-form parametric
  operating SNR $\mathsf{SNR}(\theta_0)$ and exact equivalence with the waterfilling total-power
  constraint at $\beta = 1$.
* `Papers.arxiv_2609_03356.hasDerivAt_parametricSNR`,
  `Papers.arxiv_2609_03356.strictAntiOn_parametricSNR`,
  `Papers.arxiv_2609_03356.parametricSNR_pos`,
  `Papers.arxiv_2609_03356.tendsto_parametricSNR_pi_div_two`,
  `Papers.arxiv_2609_03356.tendsto_four_mul_sq_mul_parametricSNR_zero`,
  `Papers.arxiv_2609_03356.tendsto_parametricSNR_zero_atTop`,
  `Papers.arxiv_2609_03356.bijOn_parametricSNR`,
  `Papers.arxiv_2609_03356.existsUnique_angle_of_snr`,
  `Papers.arxiv_2609_03356.waterLevel_eq_kappaOfAngle_div_of_constraint`,
  `Papers.arxiv_2609_03356.existsUnique_waterLevel_of_snr`: derivative formula, strict
  monotonicity, positivity, low- and high-SNR endpoint limits, decreasing bijection of
  $\mathsf{SNR}(\theta_0)$ from $(0, \pi/2)$ onto $(0, \infty)$, and existence and uniqueness of
  the positive water level $\nu > 0$ satisfying the total-power constraint.

## Source correspondence

* `main_arxiv.tex` (`arXiv:2609.03356v1`):
  - Section IV, Equations `\label{eq:sub}`, `\label{eq:K0}`: `lambdaOfAngle`, `angleOfCutoff`,
    `hasDerivAt_lambdaOfAngle`, `bijOn_lambdaOfAngle_Ioc`, `bijOn_lambdaOfAngle_Ioo`,
    `sqrt_four_sub_lambdaOfAngle_div`, `mpSquareDensity_lambdaOfAngle_mul_deriv`,
    `inv_lambdaOfAngle_mul_mpSquareDensity_mul_deriv`, `kappaOfAngle`,
    `sin_sq_eq_waterfillCutoff_div_four_iff`, `integralJ0`, `integralK0`,
    `integral_cos_sq_eq_integralJ0`, `integral_cot_sq_eq_integralK0`.
  - Section IV-A, Equations `\label{eq:constr1}`, and Proposition 1 (`\label{prop:snr}`,
    Equation `\label{eq:snr-final}`): `integral_mpSquareDensity_eq_four_div_pi_mul_integralJ0`,
    `integral_inv_mul_mpSquareDensity_eq_one_div_pi_mul_integralK0`, `parametricSNR`,
    `integralJ0_div_sin_sq_sub_integralK0`, `pi_mul_parametricSNR_eq`,
    `mpPowerConstraintIntegral_one_eq_one_iff`, `mpPowerConstraintIntegral_one_parametricSNR`,
    `hasDerivAt_parametricSNR`, `strictAntiOn_parametricSNR`, `parametricSNR_pos`,
    `tendsto_parametricSNR_pi_div_two`, `tendsto_four_mul_sq_mul_parametricSNR_zero`,
    `tendsto_parametricSNR_zero_atTop`, `bijOn_parametricSNR`, `existsUnique_angle_of_snr`,
    `waterLevel_eq_kappaOfAngle_div_of_constraint`, `existsUnique_waterLevel_of_snr`.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory Real Set
open scoped Topology

namespace Papers.arxiv_2609_03356

/-! ### Section IV Preamble: Trigonometric Parametrization $\lambda = 4\sin^2\theta$ -/

section TrigParametrization

/-- The trigonometric eigenvalue substitution $\lambda(\theta) = 4\sin^2\theta$ mapping
$\theta \in (0, \pi/2]$ onto the square Marčenko–Pastur support $(0, 4]$. -/
noncomputable def lambdaOfAngle (θ : ℝ) : ℝ :=
  4 * Real.sin θ ^ 2

/-- Definitional unfolding of `lambdaOfAngle`. -/
theorem lambdaOfAngle_def (θ : ℝ) : lambdaOfAngle θ = 4 * Real.sin θ ^ 2 := by
  rfl

/-- At $\theta = 0$, $\lambda(0) = 0$. -/
@[simp, grind =]
theorem lambdaOfAngle_zero : lambdaOfAngle 0 = 0 := by
  simp [lambdaOfAngle_def]

/-- At $\theta = \pi / 2$, $\lambda(\pi / 2) = 4$. -/
@[simp, grind =]
theorem lambdaOfAngle_pi_div_two : lambdaOfAngle (π / 2) = 4 := by
  simp [lambdaOfAngle_def]

/-- At $\theta = \pi / 4$, $\lambda(\pi / 4) = 2$. -/
@[simp, grind =]
theorem lambdaOfAngle_pi_div_four : lambdaOfAngle (π / 4) = 2 := by
  rw [lambdaOfAngle_def, Real.sin_pi_div_four, div_pow, Real.sq_sqrt zero_le_two]
  norm_num

/-- `lambdaOfAngle θ` is always non-negative. -/
@[simp]
theorem lambdaOfAngle_nonneg (θ : ℝ) : 0 ≤ lambdaOfAngle θ := by
  rw [lambdaOfAngle_def]
  positivity

/-- `lambdaOfAngle θ` never exceeds $4$. -/
theorem lambdaOfAngle_le_four (θ : ℝ) : lambdaOfAngle θ ≤ 4 := by
  rw [lambdaOfAngle_def]
  nlinarith [Real.sin_sq_le_one θ]

/-- Complementary identity $4 - \lambda(\theta) = 4\cos^2\theta$. -/
theorem four_sub_lambdaOfAngle (θ : ℝ) : 4 - lambdaOfAngle θ = 4 * Real.cos θ ^ 2 := by
  rw [lambdaOfAngle_def]
  linear_combination -4 * Real.sin_sq_add_cos_sq θ

/-- For $\theta \in (0, \pi)$, $\lambda(\theta) > 0$. -/
theorem lambdaOfAngle_pos {θ : ℝ} (hθ0 : 0 < θ) (hθpi : θ < π) :
    0 < lambdaOfAngle θ := by
  rw [lambdaOfAngle_def]
  have hsin : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ0 hθpi
  positivity

/-- For $\theta \in (0, \pi / 2)$, $\lambda(\theta) < 4$. -/
theorem lambdaOfAngle_lt_four {θ : ℝ} (hθ0 : 0 < θ) (hθ2 : θ < π / 2) :
    lambdaOfAngle θ < 4 := by
  have hcos : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hθ2⟩
  have hsub : 0 < 4 - lambdaOfAngle θ := by
    rw [four_sub_lambdaOfAngle]
    positivity
  linarith

/-- Derivative of the trigonometric parametrization:
$\frac{d}{d\theta}(4\sin^2\theta) = 8\sin\theta\cos\theta$. -/
theorem hasDerivAt_lambdaOfAngle (θ : ℝ) :
    HasDerivAt lambdaOfAngle (8 * Real.sin θ * Real.cos θ) θ := by
  unfold lambdaOfAngle
  refine (((Real.hasDerivAt_sin θ).pow 2).const_mul 4).congr_deriv ?_
  ring

/-- The inverse cutoff-angle map $\theta_0(\lambda) = \arcsin(\sqrt{\lambda} / 2)$ for
$\lambda \in [0, 4]$. -/
noncomputable def angleOfCutoff (l : ℝ) : ℝ :=
  Real.arcsin (√l / 2)

/-- Definitional unfolding of `angleOfCutoff`. -/
theorem angleOfCutoff_def (l : ℝ) : angleOfCutoff l = Real.arcsin (√l / 2) := by
  rfl

/-- At $\lambda = 0$, `angleOfCutoff 0 = 0`. -/
@[simp, grind =]
theorem angleOfCutoff_zero : angleOfCutoff 0 = 0 := by
  simp [angleOfCutoff_def]

/-- At $\lambda = 4$, `angleOfCutoff 4 = \pi / 2`. -/
@[simp, grind =]
theorem angleOfCutoff_four : angleOfCutoff 4 = π / 2 := by
  rw [angleOfCutoff_def, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two,
    div_self two_ne_zero, Real.arcsin_one]

/-- For $\lambda \in [0, 4]$, $\sin(\theta_0(\lambda)) = \sqrt{\lambda} / 2$. -/
theorem sin_angleOfCutoff {l : ℝ} (hl4 : l ≤ 4) :
    Real.sin (angleOfCutoff l) = √l / 2 := by
  rw [angleOfCutoff_def]
  have h1 : -1 ≤ √l / 2 := by linarith [Real.sqrt_nonneg l]
  have h2 : √l / 2 ≤ 1 := by
    rw [div_le_one zero_lt_two, ← Real.sqrt_sq zero_le_two]
    exact Real.sqrt_le_sqrt (by linarith)
  exact Real.sin_arcsin h1 h2

/-- For $\lambda \in [0, 4]$, $\cos(\theta_0(\lambda)) = \sqrt{4 - \lambda} / 2$. -/
theorem cos_angleOfCutoff {l : ℝ} (hl0 : 0 ≤ l) (hl4 : l ≤ 4) :
    Real.cos (angleOfCutoff l) = √(4 - l) / 2 := by
  rw [angleOfCutoff_def, Real.cos_arcsin]
  have hrew : 1 - (√l / 2) ^ 2 = (4 - l) / 2 ^ 2 := by
    rw [div_pow, Real.sq_sqrt hl0]
    ring
  rw [hrew, Real.sqrt_div (by linarith), Real.sqrt_sq zero_le_two]

/-- Right inverse property: $\lambda(\theta_0(\lambda)) = \lambda$ for all $\lambda \in [0, 4]$. -/
theorem lambdaOfAngle_angleOfCutoff {l : ℝ} (hl0 : 0 ≤ l) (hl4 : l ≤ 4) :
    lambdaOfAngle (angleOfCutoff l) = l := by
  rw [lambdaOfAngle_def, sin_angleOfCutoff hl4, div_pow, Real.sq_sqrt hl0]
  ring

/-- Left inverse property: $\theta_0(\lambda(\theta)) = \theta$ for all
$\theta \in [0, \pi / 2]$. -/
theorem angleOfCutoff_lambdaOfAngle {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ2 : θ ≤ π / 2) :
    angleOfCutoff (lambdaOfAngle θ) = θ := by
  have hsin : 0 ≤ Real.sin θ :=
    Real.sin_nonneg_of_nonneg_of_le_pi hθ0 (by linarith [Real.pi_pos])
  rw [angleOfCutoff_def, lambdaOfAngle_def,
    show (4 : ℝ) * Real.sin θ ^ 2 = (2 * Real.sin θ) ^ 2 by ring,
    Real.sqrt_sq (by positivity), mul_div_cancel_left₀ _ two_ne_zero,
    Real.arcsin_sin (by linarith [Real.pi_pos]) hθ2]

/-- `lambdaOfAngle` is strictly increasing on $[0, \pi / 2]$. -/
theorem strictMonoOn_lambdaOfAngle : StrictMonoOn lambdaOfAngle (Icc 0 (π / 2)) := by
  intro θ₁ hθ₁ θ₂ hθ₂ hlt
  rw [lambdaOfAngle_def, lambdaOfAngle_def]
  have hs1 : 0 ≤ Real.sin θ₁ :=
    Real.sin_nonneg_of_nonneg_of_le_pi hθ₁.1 (by linarith [hθ₁.2, Real.pi_pos])
  have hsin_lt : Real.sin θ₁ < Real.sin θ₂ :=
    Real.strictMonoOn_sin ⟨by linarith [hθ₁.1, Real.pi_pos], hθ₁.2⟩
      ⟨by linarith [hθ₂.1, Real.pi_pos], hθ₂.2⟩ hlt
  have hsq : Real.sin θ₁ ^ 2 < Real.sin θ₂ ^ 2 := sq_lt_sq.mpr (by
    rw [abs_of_nonneg hs1, abs_of_nonneg (hs1.trans hsin_lt.le)]
    exact hsin_lt)
  linarith

/-- `lambdaOfAngle` maps $[0, \pi / 2]$ bijectively onto $[0, 4]$. -/
theorem bijOn_lambdaOfAngle_Icc : BijOn lambdaOfAngle (Icc 0 (π / 2)) (Icc 0 4) := by
  refine ⟨fun θ hθ ↦ ⟨lambdaOfAngle_nonneg θ, lambdaOfAngle_le_four θ⟩,
    strictMonoOn_lambdaOfAngle.injOn, ?_⟩
  intro l hl
  refine ⟨angleOfCutoff l, ?_, lambdaOfAngle_angleOfCutoff hl.1 hl.2⟩
  rw [mem_Icc, angleOfCutoff_def]
  refine ⟨Real.arcsin_nonneg.mpr (by positivity), ?_⟩
  rw [← Real.arcsin_one]
  exact Real.arcsin_le_arcsin <| by
    rw [div_le_one zero_lt_two, ← Real.sqrt_sq zero_le_two]
    exact Real.sqrt_le_sqrt (by linarith [hl.2])

/-- `lambdaOfAngle` maps $(0, \pi / 2]$ bijectively onto $(0, 4]$. -/
theorem bijOn_lambdaOfAngle_Ioc : BijOn lambdaOfAngle (Ioc 0 (π / 2)) (Ioc 0 4) := by
  refine ⟨fun θ hθ ↦ ⟨lambdaOfAngle_pos hθ.1 (by linarith [hθ.2, Real.pi_pos]),
      lambdaOfAngle_le_four θ⟩,
    strictMonoOn_lambdaOfAngle.injOn.mono Ioc_subset_Icc_self, ?_⟩
  intro l hl
  refine ⟨angleOfCutoff l, ?_, lambdaOfAngle_angleOfCutoff hl.1.le hl.2⟩
  rw [mem_Ioc, angleOfCutoff_def]
  refine ⟨Real.arcsin_pos.mpr (div_pos (Real.sqrt_pos.mpr hl.1) zero_lt_two), ?_⟩
  rw [← Real.arcsin_one]
  exact Real.arcsin_le_arcsin <| by
    rw [div_le_one zero_lt_two, ← Real.sqrt_sq zero_le_two]
    exact Real.sqrt_le_sqrt (by linarith [hl.2])

/-- `lambdaOfAngle` maps $(0, \pi / 2)$ bijectively onto $(0, 4)$. -/
theorem bijOn_lambdaOfAngle_Ioo : BijOn lambdaOfAngle (Ioo 0 (π / 2)) (Ioo 0 4) := by
  refine ⟨fun θ hθ ↦ ⟨lambdaOfAngle_pos hθ.1 (by linarith [hθ.2, Real.pi_pos]),
      lambdaOfAngle_lt_four hθ.1 hθ.2⟩,
    strictMonoOn_lambdaOfAngle.injOn.mono Ioo_subset_Icc_self, ?_⟩
  intro l hl
  refine ⟨angleOfCutoff l, ?_, lambdaOfAngle_angleOfCutoff hl.1.le hl.2.le⟩
  rw [mem_Ioo, angleOfCutoff_def]
  refine ⟨Real.arcsin_pos.mpr (div_pos (Real.sqrt_pos.mpr hl.1) zero_lt_two), ?_⟩
  rw [Real.arcsin_lt_pi_div_two, div_lt_one zero_lt_two, ← Real.sqrt_sq zero_lt_two.le]
  exact Real.sqrt_lt_sqrt hl.1.le (by norm_num [hl.2])

/-! ### Raised-Cosine Pushforward and Reference Angle $\theta_0$ -/

/-- For $\theta \in (0, \pi / 2]$, $\sqrt{(4 - \lambda(\theta)) / \lambda(\theta)} = \cot\theta$. -/
theorem sqrt_four_sub_lambdaOfAngle_div {θ : ℝ} (hθ0 : 0 < θ) (hθ2 : θ ≤ π / 2) :
    √((4 - lambdaOfAngle θ) / lambdaOfAngle θ) = Real.cos θ / Real.sin θ := by
  have hsin : 0 < Real.sin θ :=
    Real.sin_pos_of_pos_of_lt_pi hθ0 (by linarith [Real.pi_pos])
  have hcos : 0 ≤ Real.cos θ :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hθ2⟩
  rw [four_sub_lambdaOfAngle, lambdaOfAngle_def,
    mul_div_mul_left _ _ (by norm_num : (4 : ℝ) ≠ 0), ← div_pow,
    Real.sqrt_sq (div_nonneg hcos hsin.le)]

/-- Raised-cosine pushforward of the square Marčenko–Pastur density: for $\theta \in (0, \pi / 2]$,
$f_1(\lambda(\theta)) \cdot 8\sin\theta\cos\theta = \frac{4}{\pi}\cos^2\theta$. -/
theorem mpSquareDensity_lambdaOfAngle_mul_deriv {θ : ℝ} (hθ0 : 0 < θ) (hθ2 : θ ≤ π / 2) :
    mpSquareDensity (lambdaOfAngle θ) * (8 * Real.sin θ * Real.cos θ) =
      (4 / π) * Real.cos θ ^ 2 := by
  have hl_pos : 0 < lambdaOfAngle θ :=
    lambdaOfAngle_pos hθ0 (by linarith [Real.pi_pos])
  have hsin : Real.sin θ ≠ 0 :=
    (Real.sin_pos_of_pos_of_lt_pi hθ0 (by linarith [Real.pi_pos])).ne'
  rw [mpSquareDensity_eq_sqrt_div hl_pos, sqrt_four_sub_lambdaOfAngle_div hθ0 hθ2]
  field_simp [hsin, Real.pi_ne_zero]
  ring

/-- Weighted reciprocal pushforward of the square Marčenko–Pastur density: for
$\theta \in (0, \pi / 2]$,
$\frac{1}{\lambda(\theta)} f_1(\lambda(\theta)) \cdot 8\sin\theta\cos\theta
  = \frac{1}{\pi} \cot^2\theta$. -/
theorem inv_lambdaOfAngle_mul_mpSquareDensity_mul_deriv {θ : ℝ} (hθ0 : 0 < θ)
    (hθ2 : θ ≤ π / 2) :
    (lambdaOfAngle θ)⁻¹ * mpSquareDensity (lambdaOfAngle θ) * (8 * Real.sin θ * Real.cos θ) =
      (1 / π) * (Real.cos θ / Real.sin θ) ^ 2 := by
  have hsin : Real.sin θ ≠ 0 :=
    (Real.sin_pos_of_pos_of_lt_pi hθ0 (by linarith [Real.pi_pos])).ne'
  rw [mul_assoc, mpSquareDensity_lambdaOfAngle_mul_deriv hθ0 hθ2, lambdaOfAngle_def]
  field_simp [hsin, Real.pi_ne_zero]

/-- The dimensionless water-level product $\kappa(\theta_0) = \frac{1}{4\sin^2\theta_0}$ encoding
$\nu\,\mathsf{SNR}$ in terms of the reference cutoff angle $\theta_0$. -/
noncomputable def kappaOfAngle (θ₀ : ℝ) : ℝ :=
  1 / (4 * Real.sin θ₀ ^ 2)

/-- Definitional unfolding of `kappaOfAngle`. -/
theorem kappaOfAngle_def (θ₀ : ℝ) : kappaOfAngle θ₀ = 1 / (4 * Real.sin θ₀ ^ 2) := by
  rfl

/-- For $\theta_0 \in (0, \pi)$, $\kappa(\theta_0) > 0$. -/
theorem kappaOfAngle_pos {θ₀ : ℝ} (hθ0 : 0 < θ₀) (hθpi : θ₀ < π) :
    0 < kappaOfAngle θ₀ := by
  rw [kappaOfAngle_def]
  have hsin : 0 < Real.sin θ₀ := Real.sin_pos_of_pos_of_lt_pi hθ0 hθpi
  positivity

/-- Reference-angle equivalence at $\beta = 1$: for $\mathsf{SNR} \ne 0$, $\nu \ne 0$, and
$\sin\theta_0 \ne 0$,
$\sin^2\theta_0 = \frac{\lambda_{\mathrm{cut}}(1, \mathsf{SNR}, \nu)}{4}
  \leftrightarrow \nu\,\mathsf{SNR} = \kappa(\theta_0)$. -/
theorem sin_sq_eq_waterfillCutoff_div_four_iff {θ₀ snr ν : ℝ} (hsnr : snr ≠ 0) (hν : ν ≠ 0)
    (hsin : Real.sin θ₀ ≠ 0) :
    Real.sin θ₀ ^ 2 = waterfillCutoff 1 snr ν / 4 ↔ ν * snr = kappaOfAngle θ₀ := by
  rw [waterfillCutoff_def, kappaOfAngle_def, div_div]
  have hsin2 : 4 * Real.sin θ₀ ^ 2 ≠ 0 := by positivity
  have hsnrv : snr * ν * 4 ≠ 0 := by positivity
  rw [eq_div_iff hsnrv, eq_div_iff hsin2]
  constructor <;> intro h <;> linarith

/-- When $\nu = \kappa(\theta_0) / \mathsf{SNR}$ with $\mathsf{SNR} \ne 0$ and
$\sin\theta_0 \ne 0$, the waterfilling cutoff at $\beta = 1$ equals $\lambda(\theta_0)$. -/
theorem waterfillCutoff_one_eq_lambdaOfAngle {θ₀ snr : ℝ} (hsnr : snr ≠ 0)
    (hsin : Real.sin θ₀ ≠ 0) :
    waterfillCutoff 1 snr (kappaOfAngle θ₀ / snr) = lambdaOfAngle θ₀ := by
  rw [waterfillCutoff_def, kappaOfAngle_def, lambdaOfAngle_def]
  field_simp [hsnr, hsin]

/-! ### Auxiliary Integrals $J_0(\theta_0)$ and $K_0(\theta_0)$ -/

/-- Closed form of the raised-cosine integral
$J_0(\theta_0) = \frac{1}{2}(\frac{\pi}{2} - \theta_0) - \frac{1}{4}\sin(2\theta_0)$. -/
noncomputable def integralJ0 (θ₀ : ℝ) : ℝ :=
  (1 / 2) * (π / 2 - θ₀) - (1 / 4) * Real.sin (2 * θ₀)

/-- Definitional unfolding of `integralJ0`. -/
theorem integralJ0_def (θ₀ : ℝ) :
    integralJ0 θ₀ = (1 / 2) * (π / 2 - θ₀) - (1 / 4) * Real.sin (2 * θ₀) := by
  rfl

/-- At $\theta_0 = \pi / 2$, $J_0(\pi / 2) = 0$. -/
@[simp, grind =]
theorem integralJ0_pi_div_two : integralJ0 (π / 2) = 0 := by
  rw [integralJ0_def, sub_self, mul_zero, zero_sub,
    show (2 : ℝ) * (π / 2) = π by ring, Real.sin_pi, mul_zero, neg_zero]

/-- At $\theta_0 = 0$, $J_0(0) = \pi / 4$. -/
@[simp, grind =]
theorem integralJ0_zero : integralJ0 0 = π / 4 := by
  rw [integralJ0_def]
  simp
  ring

/-- Derivative of $J_0$: $J_0'(\theta_0) = -\cos^2\theta_0$. -/
theorem hasDerivAt_integralJ0 (θ₀ : ℝ) :
    HasDerivAt integralJ0 (-Real.cos θ₀ ^ 2) θ₀ := by
  unfold integralJ0
  have h1 : HasDerivAt (fun θ : ℝ ↦ (1 / 2 : ℝ) * (π / 2 - θ)) (-(1 / 2 : ℝ)) θ₀ := by
    simpa using ((hasDerivAt_id θ₀).const_sub (π / 2)).const_mul (1 / 2 : ℝ)
  have h2 : HasDerivAt (fun θ : ℝ ↦ (1 / 4 : ℝ) * Real.sin (2 * θ))
      ((1 / 2 : ℝ) * Real.cos (2 * θ₀)) θ₀ := by
    have hmul : HasDerivAt (fun θ : ℝ ↦ (2 : ℝ) * θ) 2 θ₀ := by
      simpa using (hasDerivAt_id θ₀).const_mul (2 : ℝ)
    refine (((Real.hasDerivAt_sin (2 * θ₀)).comp θ₀ hmul).const_mul (1 / 4 : ℝ)).congr_deriv ?_
    ring
  refine (h1.sub h2).congr_deriv ?_
  rw [Real.cos_two_mul]
  ring

/-- Exact evaluation of $\int_{\theta_0}^{\pi/2} \cos^2\theta\,d\theta = J_0(\theta_0)$. -/
theorem integral_cos_sq_eq_integralJ0 (θ₀ : ℝ) :
    ∫ θ in θ₀..(π / 2), Real.cos θ ^ 2 = integralJ0 θ₀ := by
  have hderiv : ∀ θ ∈ uIcc θ₀ (π / 2),
      HasDerivAt (fun x ↦ -integralJ0 x) (Real.cos θ ^ 2) θ := fun θ _ ↦
    (hasDerivAt_integralJ0 θ).neg.congr_deriv (neg_neg _)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((Real.continuous_cos.pow 2).intervalIntegrable _ _)]
  simp

/-- For $\theta_0 \in [0, \pi / 2)$, $J_0(\theta_0) > 0$. -/
theorem integralJ0_pos {θ₀ : ℝ} (hθ0 : 0 ≤ θ₀) (hθ2 : θ₀ < π / 2) :
    0 < integralJ0 θ₀ := by
  have hanti : StrictAntiOn integralJ0 (Icc θ₀ (π / 2)) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc θ₀ (π / 2)) ?_ fun θ hθ ↦ ?_
    · intro θ _
      exact (hasDerivAt_integralJ0 θ).continuousAt.continuousWithinAt
    · rw [interior_Icc] at hθ
      rw [(hasDerivAt_integralJ0 θ).deriv, neg_lt_zero]
      have hcos : 0 < Real.cos θ :=
        Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ0, hθ.1, Real.pi_pos], hθ.2⟩
      positivity
  have hlt := hanti ⟨le_rfl, hθ2.le⟩ ⟨hθ2.le, le_rfl⟩ hθ2
  rwa [integralJ0_pi_div_two] at hlt

/-- Closed form of the cotangent-squared integral
$K_0(\theta_0) = \cot\theta_0 - (\frac{\pi}{2} - \theta_0)$. -/
noncomputable def integralK0 (θ₀ : ℝ) : ℝ :=
  Real.cos θ₀ / Real.sin θ₀ - (π / 2 - θ₀)

/-- Definitional unfolding of `integralK0`. -/
theorem integralK0_def (θ₀ : ℝ) :
    integralK0 θ₀ = Real.cos θ₀ / Real.sin θ₀ - (π / 2 - θ₀) := by
  rfl

/-- At $\theta_0 = \pi / 2$, $K_0(\pi / 2) = 0$. -/
@[simp, grind =]
theorem integralK0_pi_div_two : integralK0 (π / 2) = 0 := by
  simp [integralK0_def]

/-- Derivative of $K_0$: for $\sin\theta_0 \ne 0$, $K_0'(\theta_0) = -\cot^2\theta_0$. -/
theorem hasDerivAt_integralK0 {θ₀ : ℝ} (hsin : Real.sin θ₀ ≠ 0) :
    HasDerivAt integralK0 (-(Real.cos θ₀ / Real.sin θ₀) ^ 2) θ₀ := by
  unfold integralK0
  have hcot : HasDerivAt (fun θ : ℝ ↦ Real.cos θ / Real.sin θ) (-1 / Real.sin θ₀ ^ 2) θ₀ := by
    refine ((Real.hasDerivAt_cos θ₀).div (Real.hasDerivAt_sin θ₀) hsin).congr_deriv ?_
    have hsq := Real.sin_sq_add_cos_sq θ₀
    congr 1
    linear_combination -hsq
  have hlin : HasDerivAt (fun θ : ℝ ↦ π / 2 - θ) (-1) θ₀ := by
    simpa using (hasDerivAt_id θ₀).const_sub (π / 2)
  refine (hcot.sub hlin).congr_deriv ?_
  have hsq := Real.sin_sq_add_cos_sq θ₀
  field_simp [hsin]
  linear_combination hsq

/-- Exact evaluation of $\int_{\theta_0}^{\pi/2} \cot^2\theta\,d\theta = K_0(\theta_0)$ for
$\theta_0 \in (0, \pi / 2]$. -/
theorem integral_cot_sq_eq_integralK0 {θ₀ : ℝ} (hθ0 : 0 < θ₀) (hθ2 : θ₀ ≤ π / 2) :
    ∫ θ in θ₀..(π / 2), (Real.cos θ / Real.sin θ) ^ 2 = integralK0 θ₀ := by
  have hsin_ne : ∀ θ ∈ uIcc θ₀ (π / 2), Real.sin θ ≠ 0 := fun θ hθ ↦ by
    rw [uIcc_of_le hθ2] at hθ
    exact (Real.sin_pos_of_pos_of_lt_pi (hθ0.trans_le hθ.1)
      (by linarith [hθ.2, Real.pi_pos])).ne'
  have hderiv : ∀ θ ∈ uIcc θ₀ (π / 2),
      HasDerivAt (fun x ↦ -integralK0 x) ((Real.cos θ / Real.sin θ) ^ 2) θ := fun θ hθ ↦
    (hasDerivAt_integralK0 (hsin_ne θ hθ)).neg.congr_deriv (neg_neg _)
  have hint : IntervalIntegrable (fun θ ↦ (Real.cos θ / Real.sin θ) ^ 2) volume θ₀ (π / 2) := by
    refine (ContinuousOn.pow (ContinuousOn.div Real.continuous_cos.continuousOn
      Real.continuous_sin.continuousOn hsin_ne) 2).intervalIntegrable
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp

/-- Change of variable for the truncated square Marčenko–Pastur mass integral: for
$\theta_0 \in (0, \pi / 2]$,
$\int_{\lambda(\theta_0)}^4 f_1(\lambda)\,d\lambda = \frac{4}{\pi} J_0(\theta_0)$. -/
theorem integral_mpSquareDensity_eq_four_div_pi_mul_integralJ0 {θ₀ : ℝ} (hθ0 : 0 < θ₀)
    (hθ2 : θ₀ ≤ π / 2) :
    ∫ l in lambdaOfAngle θ₀..4, mpSquareDensity l = (4 / π) * integralJ0 θ₀ := by
  have h4 : (4 : ℝ) = lambdaOfAngle (π / 2) := lambdaOfAngle_pi_div_two.symm
  conv_lhs => rw [h4]
  have hderiv : ∀ θ ∈ uIcc θ₀ (π / 2),
      HasDerivAt lambdaOfAngle (8 * Real.sin θ * Real.cos θ) θ :=
    fun θ _ ↦ hasDerivAt_lambdaOfAngle θ
  have hcont_deriv : ContinuousOn (fun θ ↦ 8 * Real.sin θ * Real.cos θ) (uIcc θ₀ (π / 2)) := by
    fun_prop
  have hcont_f : ContinuousOn mpSquareDensity (lambdaOfAngle '' uIcc θ₀ (π / 2)) := by
    rw [funext mpSquareDensity_def]
    refine ContinuousOn.div (by fun_prop) (by fun_prop) ?_
    rintro _ ⟨θ, hθ, rfl⟩
    rw [uIcc_of_le hθ2] at hθ
    have hl : 0 < lambdaOfAngle θ :=
      lambdaOfAngle_pos (hθ0.trans_le hθ.1) (by linarith [hθ.2, Real.pi_pos])
    positivity
  rw [← intervalIntegral.integral_comp_mul_deriv' hderiv hcont_deriv hcont_f]
  have hcongr : ∫ θ in θ₀..(π / 2),
      (mpSquareDensity ∘ lambdaOfAngle) θ * (8 * Real.sin θ * Real.cos θ) =
      ∫ θ in θ₀..(π / 2), (4 / π) * Real.cos θ ^ 2 := by
    refine intervalIntegral.integral_congr fun θ hθ ↦ ?_
    rw [uIcc_of_le hθ2] at hθ
    exact mpSquareDensity_lambdaOfAngle_mul_deriv (hθ0.trans_le hθ.1) hθ.2
  rw [hcongr, intervalIntegral.integral_const_mul, integral_cos_sq_eq_integralJ0]

/-- Change of variable for the truncated square Marčenko–Pastur reciprocal integral: for
$\theta_0 \in (0, \pi / 2]$,
$\int_{\lambda(\theta_0)}^4 \frac{1}{\lambda} f_1(\lambda)\,d\lambda
  = \frac{1}{\pi} K_0(\theta_0)$. -/
theorem integral_inv_mul_mpSquareDensity_eq_one_div_pi_mul_integralK0 {θ₀ : ℝ} (hθ0 : 0 < θ₀)
    (hθ2 : θ₀ ≤ π / 2) :
    ∫ l in lambdaOfAngle θ₀..4, l⁻¹ * mpSquareDensity l = (1 / π) * integralK0 θ₀ := by
  have h4 : (4 : ℝ) = lambdaOfAngle (π / 2) := lambdaOfAngle_pi_div_two.symm
  conv_lhs => rw [h4]
  have hderiv : ∀ θ ∈ uIcc θ₀ (π / 2),
      HasDerivAt lambdaOfAngle (8 * Real.sin θ * Real.cos θ) θ :=
    fun θ _ ↦ hasDerivAt_lambdaOfAngle θ
  have hcont_deriv : ContinuousOn (fun θ ↦ 8 * Real.sin θ * Real.cos θ) (uIcc θ₀ (π / 2)) := by
    fun_prop
  have hpos_img : ∀ l ∈ lambdaOfAngle '' uIcc θ₀ (π / 2), 0 < l := by
    rintro _ ⟨θ, hθ, rfl⟩
    rw [uIcc_of_le hθ2] at hθ
    exact lambdaOfAngle_pos (hθ0.trans_le hθ.1) (by linarith [hθ.2, Real.pi_pos])
  have hcont_f : ContinuousOn (fun l : ℝ ↦ l⁻¹ * mpSquareDensity l)
      (lambdaOfAngle '' uIcc θ₀ (π / 2)) := by
    simp_rw [mpSquareDensity_def]
    refine ContinuousOn.mul (ContinuousOn.inv₀ continuousOn_id fun l hl ↦ (hpos_img l hl).ne')
      (ContinuousOn.div (by fun_prop) (by fun_prop) fun l hl ↦ ?_)
    have hlp := hpos_img l hl
    positivity
  rw [← intervalIntegral.integral_comp_mul_deriv' hderiv hcont_deriv hcont_f]
  have hcongr : ∫ θ in θ₀..(π / 2),
      ((fun l : ℝ ↦ l⁻¹ * mpSquareDensity l) ∘ lambdaOfAngle) θ *
        (8 * Real.sin θ * Real.cos θ) =
      ∫ θ in θ₀..(π / 2), (1 / π) * (Real.cos θ / Real.sin θ) ^ 2 := by
    refine intervalIntegral.integral_congr fun θ hθ ↦ ?_
    rw [uIcc_of_le hθ2] at hθ
    exact inv_lambdaOfAngle_mul_mpSquareDensity_mul_deriv (hθ0.trans_le hθ.1) hθ.2
  rw [hcongr, intervalIntegral.integral_const_mul, integral_cot_sq_eq_integralK0 hθ0 hθ2]

end TrigParametrization

/-! ### Section IV-A: Parametric Operating SNR $\mathsf{SNR}(\theta_0)$ (Proposition 1) -/

section ParametricSNR

/-- The parametric operating signal-to-noise ratio at reference cutoff angle $\theta_0$:
$\mathsf{SNR}(\theta_0) = \frac{1}{\pi}\left[(\frac{\pi}{2} - \theta_0)
  (1 + \frac{1}{2\sin^2\theta_0}) - \frac{3}{2}\cot\theta_0\right]$. -/
noncomputable def parametricSNR (θ₀ : ℝ) : ℝ :=
  (1 / π) * ((π / 2 - θ₀) * (1 + 1 / (2 * Real.sin θ₀ ^ 2)) -
    (3 / 2) * (Real.cos θ₀ / Real.sin θ₀))

/-- Definitional unfolding of `parametricSNR`. -/
theorem parametricSNR_def (θ₀ : ℝ) :
    parametricSNR θ₀ =
      (1 / π) * ((π / 2 - θ₀) * (1 + 1 / (2 * Real.sin θ₀ ^ 2)) -
        (3 / 2) * (Real.cos θ₀ / Real.sin θ₀)) := by
  rfl

/-- At $\theta_0 = \pi / 2$, $\mathsf{SNR}(\pi / 2) = 0$. -/
@[simp, grind =]
theorem parametricSNR_pi_div_two : parametricSNR (π / 2) = 0 := by
  simp [parametricSNR_def]

/-- Algebraic simplification of $\frac{J_0(\theta_0)}{\sin^2\theta_0} - K_0(\theta_0)$ for
$\sin\theta_0 \ne 0$. -/
theorem integralJ0_div_sin_sq_sub_integralK0 {θ₀ : ℝ} (hsin : Real.sin θ₀ ≠ 0) :
    integralJ0 θ₀ / Real.sin θ₀ ^ 2 - integralK0 θ₀ =
      (π / 2 - θ₀) * (1 + 1 / (2 * Real.sin θ₀ ^ 2)) -
        (3 / 2) * (Real.cos θ₀ / Real.sin θ₀) := by
  rw [integralJ0_def, integralK0_def, Real.sin_two_mul]
  field_simp [hsin]
  ring

/-- Relation between `parametricSNR`, `integralJ0`, and `integralK0`: for $\sin\theta_0 \ne 0$,
$\pi\,\mathsf{SNR}(\theta_0) = \frac{J_0(\theta_0)}{\sin^2\theta_0} - K_0(\theta_0)$. -/
theorem pi_mul_parametricSNR_eq {θ₀ : ℝ} (hsin : Real.sin θ₀ ≠ 0) :
    π * parametricSNR θ₀ = integralJ0 θ₀ / Real.sin θ₀ ^ 2 - integralK0 θ₀ := by
  rw [parametricSNR_def, integralJ0_div_sin_sq_sub_integralK0 hsin]
  field_simp [Real.pi_ne_zero]

/-- Angular evaluation of the waterfilling total-power constraint integral at $\beta = 1$: for
$\theta_0 \in (0, \pi / 2]$ and $\mathsf{SNR} \ne 0$, with
$\nu = \kappa(\theta_0) / \mathsf{SNR}$,
$\int_{\lambda_{\mathrm{cut}}}^4 (\nu - \frac{1}{\mathsf{SNR}\,\lambda}) f_1(\lambda)\,d\lambda
  = \frac{\mathsf{SNR}(\theta_0)}{\mathsf{SNR}}$. -/
theorem mpPowerConstraintIntegral_one_eq_div {θ₀ snr : ℝ} (hθ0 : 0 < θ₀) (hθ2 : θ₀ ≤ π / 2)
    (hsnr : snr ≠ 0) :
    mpPowerConstraintIntegral 1 snr (kappaOfAngle θ₀ / snr) = parametricSNR θ₀ / snr := by
  have hsin : Real.sin θ₀ ≠ 0 :=
    (Real.sin_pos_of_pos_of_lt_pi hθ0 (by linarith [Real.pi_pos])).ne'
  have hcut : waterfillCutoff 1 snr (kappaOfAngle θ₀ / snr) = lambdaOfAngle θ₀ :=
    waterfillCutoff_one_eq_lambdaOfAngle hsnr hsin
  rw [mpPowerConstraintIntegral_def, mpLowerEdge_one, mpUpperEdge_one, hcut,
    max_eq_right (lambdaOfAngle_nonneg θ₀)]
  set ν := kappaOfAngle θ₀ / snr
  have hl_le : lambdaOfAngle θ₀ ≤ 4 := lambdaOfAngle_le_four θ₀
  have hl_pos : 0 < lambdaOfAngle θ₀ :=
    lambdaOfAngle_pos hθ0 (by linarith [Real.pi_pos])
  have hint1 : IntervalIntegrable mpSquareDensity volume (lambdaOfAngle θ₀) 4 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hl_le]
    have hcont : ContinuousOn mpSquareDensity (Icc (lambdaOfAngle θ₀) 4) := by
      rw [funext mpSquareDensity_def]
      refine ContinuousOn.div (by fun_prop) (by fun_prop) fun x hx ↦ ?_
      have hxp : 0 < x := hl_pos.trans_le hx.1
      positivity
    exact hcont.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hint2 : IntervalIntegrable (fun l : ℝ ↦ l⁻¹ * mpSquareDensity l) volume
      (lambdaOfAngle θ₀) 4 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hl_le]
    have hcont : ContinuousOn (fun l : ℝ ↦ l⁻¹ * mpSquareDensity l)
        (Icc (lambdaOfAngle θ₀) 4) := by
      simp_rw [mpSquareDensity_def]
      refine ContinuousOn.mul
        (ContinuousOn.inv₀ continuousOn_id fun x hx ↦ (hl_pos.trans_le hx.1).ne')
        (ContinuousOn.div (by fun_prop) (by fun_prop) fun x hx ↦ ?_)
      have hxp : 0 < x := hl_pos.trans_le hx.1
      positivity
    exact hcont.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hrew : (fun l : ℝ ↦ (ν - 1 / (snr * l)) * mpDensity 1 l) =
      fun l : ℝ ↦ ν * mpSquareDensity l - (1 / snr) * (l⁻¹ * mpSquareDensity l) := by
    ext l
    rw [mpDensity_one_eq_mpSquareDensity, sub_mul, div_mul_eq_div_mul_one_div,
      one_div l, mul_assoc]
  rw [hrew, intervalIntegral.integral_sub (hint1.const_mul ν) (hint2.const_mul (1 / snr)),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_mpSquareDensity_eq_four_div_pi_mul_integralJ0 hθ0 hθ2,
    integral_inv_mul_mpSquareDensity_eq_one_div_pi_mul_integralK0 hθ0 hθ2]
  dsimp [ν]
  rw [kappaOfAngle_def]
  have hpi_snr := pi_mul_parametricSNR_eq hsin
  field_simp [hsnr, hsin, Real.pi_ne_zero] at hpi_snr ⊢
  linarith

/-- For $\theta_0 \in (0, \pi / 2]$ and $\mathsf{SNR} \ne 0$, the waterfilling total-power
constraint at $\beta = 1$ with reference angle $\theta_0$ is satisfied if and only if
$\mathsf{SNR} = \mathsf{SNR}(\theta_0)$. -/
theorem mpPowerConstraintIntegral_one_eq_one_iff {θ₀ snr : ℝ} (hθ0 : 0 < θ₀) (hθ2 : θ₀ ≤ π / 2)
    (hsnr : snr ≠ 0) :
    mpPowerConstraintIntegral 1 snr (kappaOfAngle θ₀ / snr) = 1 ↔ snr = parametricSNR θ₀ := by
  rw [mpPowerConstraintIntegral_one_eq_div hθ0 hθ2 hsnr, div_eq_one_iff_eq hsnr, eq_comm]

/-- Derivative of $\mathsf{SNR}(\theta_0)$: for $\sin\theta_0 \ne 0$,
$\mathsf{SNR}'(\theta_0)
  = \frac{1}{\pi}\frac{\cos\theta_0}{\sin^3\theta_0}
    \left[\frac{1}{2}\sin(2\theta_0) - (\frac{\pi}{2} - \theta_0)\right]$. -/
theorem hasDerivAt_parametricSNR {θ₀ : ℝ} (hsin : Real.sin θ₀ ≠ 0) :
    HasDerivAt parametricSNR
      (((Real.cos θ₀ / Real.sin θ₀ ^ 3) *
        ((1 / 2) * Real.sin (2 * θ₀) - (π / 2 - θ₀))) / π) θ₀ := by
  have hrew : parametricSNR =
      fun θ ↦ (1 / π) * (integralJ0 θ / Real.sin θ ^ 2 - integralK0 θ) := by
    ext θ
    by_cases hs : Real.sin θ = 0
    · simp [parametricSNR_def, integralJ0_def, integralK0_def, hs]
    · rw [integralJ0_div_sin_sq_sub_integralK0 hs, parametricSNR_def]
  rw [hrew]
  have hsin2 : HasDerivAt (fun θ : ℝ ↦ Real.sin θ ^ 2) (2 * Real.sin θ₀ * Real.cos θ₀) θ₀ := by
    refine ((Real.hasDerivAt_sin θ₀).pow 2).congr_deriv (by ring)
  have hquot : HasDerivAt (fun θ : ℝ ↦ integralJ0 θ / Real.sin θ ^ 2)
      ((-Real.cos θ₀ ^ 2 * Real.sin θ₀ ^ 2 -
        integralJ0 θ₀ * (2 * Real.sin θ₀ * Real.cos θ₀)) / (Real.sin θ₀ ^ 2) ^ 2) θ₀ :=
    (hasDerivAt_integralJ0 θ₀).div hsin2 (pow_ne_zero 2 hsin)
  refine (((hquot.sub (hasDerivAt_integralK0 hsin)).const_mul (1 / π))).congr_deriv ?_
  rw [integralJ0_def, Real.sin_two_mul]
  field_simp [hsin, Real.pi_ne_zero]
  ring

/-- Auxiliary inequality from the proof of Proposition 1: for $\theta \in (0, \pi / 2)$,
$g(\theta) = \frac{\pi}{2} - \theta - \frac{1}{2}\sin(2\theta) > 0$. -/
theorem half_pi_sub_sub_half_sin_two_mul_pos {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ2 : θ < π / 2) :
    0 < π / 2 - θ - (1 / 2) * Real.sin (2 * θ) := by
  have hpos : 0 < integralJ0 θ := integralJ0_pos hθ0 hθ2
  rw [integralJ0_def] at hpos
  linarith

/-- On $(0, \pi / 2)$, the derivative of `parametricSNR` is strictly negative. -/
theorem deriv_parametricSNR_neg {θ₀ : ℝ} (hθ0 : 0 < θ₀) (hθ2 : θ₀ < π / 2) :
    deriv parametricSNR θ₀ < 0 := by
  have hsin : 0 < Real.sin θ₀ :=
    Real.sin_pos_of_pos_of_lt_pi hθ0 (by linarith [Real.pi_pos])
  have hcos : 0 < Real.cos θ₀ :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hθ2⟩
  rw [(hasDerivAt_parametricSNR hsin.ne').deriv]
  have hbr : (1 / 2) * Real.sin (2 * θ₀) - (π / 2 - θ₀) < 0 := by
    linarith [half_pi_sub_sub_half_sin_two_mul_pos hθ0.le hθ2]
  exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by positivity) hbr) Real.pi_pos

/-- `parametricSNR` is continuous on $(0, \pi)$. -/
theorem continuousOn_parametricSNR_Ioo : ContinuousOn parametricSNR (Ioo 0 π) :=
  fun _ hθ ↦
    (hasDerivAt_parametricSNR (Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2).ne').continuousAt
      |>.continuousWithinAt

/-- `parametricSNR` is strictly decreasing on $(0, \pi / 2]$. -/
theorem strictAntiOn_parametricSNR_Ioc : StrictAntiOn parametricSNR (Ioc 0 (π / 2)) := by
  refine strictAntiOn_of_deriv_neg (convex_Ioc 0 (π / 2)) ?_ fun θ hθ ↦ ?_
  · exact continuousOn_parametricSNR_Ioo.mono fun x hx ↦
      ⟨hx.1, by linarith [hx.2, Real.pi_pos]⟩
  · rw [interior_Ioc] at hθ
    exact deriv_parametricSNR_neg hθ.1 hθ.2

/-- `parametricSNR` is strictly decreasing on $(0, \pi / 2)$. -/
theorem strictAntiOn_parametricSNR : StrictAntiOn parametricSNR (Ioo 0 (π / 2)) :=
  strictAntiOn_parametricSNR_Ioc.mono Ioo_subset_Ioc_self

/-- For every $\theta_0 \in (0, \pi / 2)$, the operating SNR $\mathsf{SNR}(\theta_0)$ is strictly
positive. -/
theorem parametricSNR_pos {θ₀ : ℝ} (hθ0 : 0 < θ₀) (hθ2 : θ₀ < π / 2) :
    0 < parametricSNR θ₀ := by
  have hlt := strictAntiOn_parametricSNR_Ioc ⟨hθ0, hθ2.le⟩
    ⟨by positivity, le_rfl⟩ hθ2
  rwa [parametricSNR_pi_div_two] at hlt

/-- At $\mathsf{SNR} = \mathsf{SNR}(\theta_0)$ and
$\nu = \kappa(\theta_0) / \mathsf{SNR}(\theta_0)$ for $\theta_0 \in (0, \pi / 2)$, the waterfilling
power constraint integral at $\beta = 1$ equals $1$. -/
theorem mpPowerConstraintIntegral_one_parametricSNR {θ₀ : ℝ} (hθ0 : 0 < θ₀)
    (hθ2 : θ₀ < π / 2) :
    mpPowerConstraintIntegral 1 (parametricSNR θ₀)
      (kappaOfAngle θ₀ / parametricSNR θ₀) = 1 :=
  (mpPowerConstraintIntegral_one_eq_one_iff hθ0 hθ2.le
    (parametricSNR_pos hθ0 hθ2).ne').mpr rfl

/-- Low-SNR limit of Proposition 1: as $\theta_0 \to (\pi / 2)^-$,
$\mathsf{SNR}(\theta_0) \to 0$. -/
theorem tendsto_parametricSNR_pi_div_two :
    Tendsto parametricSNR (𝓝[<] (π / 2)) (𝓝 0) := by
  have hcont : ContinuousAt parametricSNR (π / 2) :=
    (hasDerivAt_parametricSNR (by simp)).continuousAt
  rw [← parametricSNR_pi_div_two]
  exact hcont.tendsto.mono_left nhdsWithin_le_nhds

private lemma tendsto_theta_div_sin_zero :
    Tendsto (fun θ : ℝ ↦ θ / Real.sin θ) (𝓝[≠] 0) (𝓝 1) := by
  have h : HasDerivAt Real.sin 1 0 := by simpa using Real.hasDerivAt_sin 0
  rw [hasDerivAt_iff_tendsto_slope] at h
  have hlim : Tendsto (fun θ : ℝ ↦ Real.sin θ / θ) (𝓝[≠] 0) (𝓝 1) := by
    refine h.congr fun θ ↦ ?_
    simp [slope_def_field]
  simpa using hlim.inv₀ one_ne_zero

/-- High-SNR asymptotic equivalence of Proposition 1: as $\theta_0 \to 0^+$,
$\mathsf{SNR}(\theta_0) \sim \frac{1}{4\theta_0^2}$, i.e.,
$\lim_{\theta_0 \to 0^+} 4\theta_0^2\,\mathsf{SNR}(\theta_0) = 1$. -/
theorem tendsto_four_mul_sq_mul_parametricSNR_zero :
    Tendsto (fun θ₀ : ℝ ↦ 4 * θ₀ ^ 2 * parametricSNR θ₀) (𝓝[>] 0) (𝓝 1) := by
  have hsin_ratio : Tendsto (fun θ : ℝ ↦ θ / Real.sin θ) (𝓝[>] 0) (𝓝 1) :=
    tendsto_theta_div_sin_zero.mono_left (nhdsWithin_mono 0 fun _ h ↦ ne_of_gt h)
  have hrew : (fun θ₀ : ℝ ↦ 4 * θ₀ ^ 2 * parametricSNR θ₀) =ᶠ[𝓝[>] 0]
      fun θ₀ : ℝ ↦
        (1 / π) * ((π / 2 - θ₀) * (4 * θ₀ ^ 2 + 2 * (θ₀ / Real.sin θ₀) ^ 2) -
          6 * θ₀ * Real.cos θ₀ * (θ₀ / Real.sin θ₀)) := by
    filter_upwards [Ioo_mem_nhdsGT Real.pi_pos] with θ₀ hθ₀
    have hsin : Real.sin θ₀ ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi hθ₀.1 hθ₀.2).ne'
    rw [parametricSNR_def]
    field_simp [hsin, Real.pi_ne_zero]
    ring
  refine Tendsto.congr' hrew.symm ?_
  have h0 : Tendsto (fun θ : ℝ ↦ θ) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hcos : Tendsto Real.cos (𝓝[>] 0) (𝓝 1) := by
    simpa using (Real.continuous_cos.tendsto 0).mono_left nhdsWithin_le_nhds
  have hlim : Tendsto
      (fun θ₀ : ℝ ↦
        (1 / π) * ((π / 2 - θ₀) * (4 * θ₀ ^ 2 + 2 * (θ₀ / Real.sin θ₀) ^ 2) -
          6 * θ₀ * Real.cos θ₀ * (θ₀ / Real.sin θ₀)))
      (𝓝[>] 0)
      (𝓝 ((1 / π) * ((π / 2 - 0) * (4 * 0 ^ 2 + 2 * 1 ^ 2) - 6 * 0 * 1 * 1))) :=
    tendsto_const_nhds.mul
      (((tendsto_const_nhds.sub h0).mul
        ((tendsto_const_nhds.mul (h0.pow 2)).add
          (tendsto_const_nhds.mul (hsin_ratio.pow 2)))).sub
        (((tendsto_const_nhds.mul h0).mul hcos).mul hsin_ratio))
  have hval : (1 / π) * ((π / 2 - 0) * (4 * 0 ^ 2 + 2 * 1 ^ 2) - 6 * 0 * 1 * 1) = 1 := by
    field_simp [Real.pi_ne_zero]
    ring
  rwa [hval] at hlim

/-- High-SNR divergence of Proposition 1: as $\theta_0 \to 0^+$,
$\mathsf{SNR}(\theta_0) \to +\infty$. -/
theorem tendsto_parametricSNR_zero_atTop :
    Tendsto parametricSNR (𝓝[>] 0) atTop := by
  rw [Filter.tendsto_atTop]
  intro B
  let M : ℝ := max B 1
  have hM : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right B 1)
  have hev1 : ∀ᶠ θ₀ : ℝ in 𝓝[>] 0, 1 / 2 < 4 * θ₀ ^ 2 * parametricSNR θ₀ :=
    tendsto_four_mul_sq_mul_parametricSNR_zero.eventually (Ioi_mem_nhds (by norm_num))
  let δ : ℝ := 1 / √(8 * M)
  have hδ : 0 < δ := by positivity
  filter_upwards [hev1, Ioo_mem_nhdsGT hδ] with θ₀ h1 hθ₀
  have hθ0_pos : 0 < θ₀ := hθ₀.1
  have hθ0_lt : θ₀ < δ := hθ₀.2
  have hsq : θ₀ ^ 2 < 1 / (8 * M) := by
    have hlt : θ₀ ^ 2 < δ ^ 2 := sq_lt_sq.mpr (by
      rw [abs_of_pos hθ0_pos, abs_of_pos hδ]
      exact hθ0_lt)
    have hδ2 : δ ^ 2 = 1 / (8 * M) := by
      dsimp [δ]
      rw [div_pow, one_pow, Real.sq_sqrt (by positivity : 0 ≤ 8 * M)]
    rwa [hδ2] at hlt
  have h4sq : 0 < 4 * θ₀ ^ 2 := by positivity
  have hsnr_gt : 1 / (8 * θ₀ ^ 2) < parametricSNR θ₀ := by
    rw [div_lt_iff₀ (by positivity)]
    linarith
  have hM_le : M ≤ 1 / (8 * θ₀ ^ 2) := by
    rw [le_div_iff₀ (by positivity)]
    have h' := (lt_div_iff₀ (by positivity : 0 < 8 * M)).mp hsq
    linarith
  exact ((le_max_left B 1).trans hM_le).trans hsnr_gt.le

/-- Proposition 1 (bijection): $\theta_0 \mapsto \mathsf{SNR}(\theta_0)$ is a strictly decreasing
bijection from $(0, \pi / 2)$ onto $(0, \infty)$. -/
theorem bijOn_parametricSNR : BijOn parametricSNR (Ioo 0 (π / 2)) (Ioi 0) := by
  refine ⟨fun θ₀ hθ₀ ↦ parametricSNR_pos hθ₀.1 hθ₀.2, strictAntiOn_parametricSNR.injOn, ?_⟩
  intro y hy
  rw [mem_Ioi] at hy
  have htop := (Filter.tendsto_atTop.mp tendsto_parametricSNR_zero_atTop (y + 1)).and
    (Ioo_mem_nhdsGT (by positivity : 0 < π / 4))
  obtain ⟨θ₁, hθ₁_snr, hθ₁_mem⟩ := htop.exists
  have hbot := (Metric.tendsto_nhds.mp tendsto_parametricSNR_pi_div_two (y / 2)
    (half_pos hy)).and (Ioo_mem_nhdsLT (by linarith [Real.pi_pos] : π / 4 < π / 2))
  obtain ⟨θ₂, hθ₂_dist, hθ₂_mem⟩ := hbot.exists
  rw [Real.dist_eq, sub_zero] at hθ₂_dist
  have hθ₂_snr : parametricSNR θ₂ < y := by linarith [(abs_lt.mp hθ₂_dist).2]
  have h12 : θ₁ ≤ θ₂ := by linarith [hθ₁_mem.2, hθ₂_mem.1]
  have hcont : ContinuousOn parametricSNR (Icc θ₁ θ₂) :=
    continuousOn_parametricSNR_Ioo.mono fun x hx ↦
      ⟨hθ₁_mem.1.trans_le hx.1, hx.2.trans_lt (by linarith [hθ₂_mem.2, Real.pi_pos])⟩
  have hivt : y ∈ parametricSNR '' Icc θ₁ θ₂ :=
    intermediate_value_Icc' h12 hcont ⟨hθ₂_snr.le, by linarith⟩
  obtain ⟨θ₀, hθ₀_mem, hθ₀_eq⟩ := hivt
  exact ⟨θ₀, ⟨hθ₁_mem.1.trans_le hθ₀_mem.1, hθ₀_mem.2.trans_lt hθ₂_mem.2⟩, hθ₀_eq⟩

/-- For every target signal-to-noise ratio $\mathsf{SNR} > 0$, there exists a unique reference
cutoff angle $\theta_0 \in (0, \pi / 2)$ such that $\mathsf{SNR}(\theta_0) = \mathsf{SNR}$ and the
square-channel waterfilling power constraint holds at water level
$\nu = \kappa(\theta_0) / \mathsf{SNR}$. -/
theorem existsUnique_angle_of_snr {snr : ℝ} (hsnr : 0 < snr) :
    ∃! θ₀ : ℝ, θ₀ ∈ Ioo 0 (π / 2) ∧ parametricSNR θ₀ = snr := by
  obtain ⟨θ₀, hθ₀_mem, hθ₀_eq⟩ := bijOn_parametricSNR.surjOn hsnr
  refine ⟨θ₀, ⟨hθ₀_mem, hθ₀_eq⟩, ?_⟩
  rintro θ' ⟨hθ'_mem, hθ'_eq⟩
  exact bijOn_parametricSNR.injOn hθ'_mem hθ₀_mem (hθ'_eq.trans hθ₀_eq.symm)

/-- Any positive water level $\nu > 0$ satisfying the square-channel total-power constraint at
operating $\mathsf{SNR} > 0$ equals $\kappa(\theta_0) / \mathsf{SNR}$, and its waterfilling cutoff
equals $\lambda(\theta_0)$, where $\theta_0 \in (0, \pi / 2)$ satisfies
$\mathsf{SNR}(\theta_0) = \mathsf{SNR}$. -/
theorem waterLevel_eq_kappaOfAngle_div_of_constraint {snr ν θ₀ : ℝ} (hsnr : 0 < snr) (hν : 0 < ν)
    (hconstr : mpPowerConstraintIntegral 1 snr ν = 1) (hθ₀ : θ₀ ∈ Ioo 0 (π / 2))
    (hθ₀_eq : parametricSNR θ₀ = snr) :
    ν = kappaOfAngle θ₀ / snr ∧ waterfillCutoff 1 snr ν = lambdaOfAngle θ₀ := by
  have hcut_pos : 0 < waterfillCutoff 1 snr ν := waterfillCutoff_pos zero_lt_one hsnr hν
  have hcut_lt : waterfillCutoff 1 snr ν < 4 := by
    by_contra hge
    push Not at hge
    have hzero : mpPowerConstraintIntegral 1 snr ν = 0 := by
      rw [mpPowerConstraintIntegral_def, mpLowerEdge_one, mpUpperEdge_one,
        max_eq_right hcut_pos.le, intervalIntegral.integral_of_ge hge, neg_eq_zero]
      refine setIntegral_eq_zero_of_forall_eq_zero fun l hl ↦ ?_
      have hnot : l ∉ Icc (mpLowerEdge 1) (mpUpperEdge 1) := by
        rw [mpLowerEdge_one, mpUpperEdge_one, mem_Icc]
        rintro ⟨_, hl4⟩
        linarith [hl.1]
      rw [mpDensity_eq_zero_of_notMem_Icc hnot, mul_zero]
    linarith
  obtain ⟨θ', hθ'_mem, hθ'_cut⟩ := bijOn_lambdaOfAngle_Ioo.surjOn ⟨hcut_pos, hcut_lt⟩
  have hsin' : Real.sin θ' ≠ 0 :=
    (Real.sin_pos_of_pos_of_lt_pi hθ'_mem.1 (by linarith [hθ'_mem.2, Real.pi_pos])).ne'
  have hsin_sq : Real.sin θ' ^ 2 = waterfillCutoff 1 snr ν / 4 := by
    rw [← hθ'_cut, lambdaOfAngle_def]
    ring
  have hmul : ν * snr = kappaOfAngle θ' :=
    (sin_sq_eq_waterfillCutoff_div_four_iff hsnr.ne' hν.ne' hsin').mp hsin_sq
  have hν_eq : ν = kappaOfAngle θ' / snr := (eq_div_iff hsnr.ne').mpr hmul
  have hconstr' : mpPowerConstraintIntegral 1 snr (kappaOfAngle θ' / snr) = 1 := by
    rwa [← hν_eq]
  have hsnr_eq : snr = parametricSNR θ' :=
    (mpPowerConstraintIntegral_one_eq_one_iff hθ'_mem.1 hθ'_mem.2.le hsnr.ne').mp hconstr'
  have hθ'_eq : θ' = θ₀ :=
    bijOn_parametricSNR.injOn hθ'_mem hθ₀ (hsnr_eq.symm.trans hθ₀_eq.symm)
  subst hθ'_eq
  exact ⟨hν_eq, hθ'_cut.symm⟩

/-- For every operating signal-to-noise ratio $\mathsf{SNR} > 0$ at $\beta = 1$, there exists a
unique positive water level $\nu > 0$ satisfying the total-power constraint
`mpPowerConstraintIntegral 1 snr ν = 1`; moreover, its cutoff lies strictly inside $(0, 4)$ and
equals $\lambda(\theta_0)$ for the unique $\theta_0 \in (0, \pi / 2)$ with
$\mathsf{SNR}(\theta_0) = \mathsf{SNR}$. -/
theorem existsUnique_waterLevel_of_snr {snr : ℝ} (hsnr : 0 < snr) :
    ∃! ν : ℝ, 0 < ν ∧ mpPowerConstraintIntegral 1 snr ν = 1 := by
  obtain ⟨θ₀, hθ₀_mem, hθ₀_eq⟩ := bijOn_parametricSNR.surjOn hsnr
  refine ⟨kappaOfAngle θ₀ / snr, ⟨?_, ?_⟩, ?_⟩
  · exact div_pos (kappaOfAngle_pos hθ₀_mem.1 (by linarith [hθ₀_mem.2, Real.pi_pos])) hsnr
  · exact (mpPowerConstraintIntegral_one_eq_one_iff hθ₀_mem.1 hθ₀_mem.2.le hsnr.ne').mpr
      hθ₀_eq.symm
  · rintro ν' ⟨hν', hconstr'⟩
    exact (waterLevel_eq_kappaOfAngle_div_of_constraint hsnr hν' hconstr' hθ₀_mem hθ₀_eq).1

end ParametricSNR

end Papers.arxiv_2609_03356
