module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ye Liang, "Parity-Skeleton First-Passage Dynamics and Optimal Intervention in Two-Sided Discrete
Monitoring Systems", arXiv:2609.13000v1, https://arxiv.org/abs/2609.13000v1.
Original paper copyright (c) 2026 Ye Liang, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import PaperLib.Statistics.Survival.DiscreteAging
public import Papers.arxiv_2609_13000.RandomWalk
public import TauCeti.Probability.Distributions.InverseGaussian.Basic
public import TauCeti.Probability.Distributions.Weibull.Basic

import TauCeti.Probability.Distributions.InverseGaussian.Moments

/-!
# Sensor Moment-Matching Calibration, Parametric Benchmarks, and AR(1) Variance Matching

This module formalizes the sensor-to-random-walk calibration map, scaling invariance,
rolling-window adaptive calibration, moment-matched Weibull and Inverse-Gaussian parametric
survival benchmarks, renewal policy regret and efficiency gain, and stationary AR(1) innovation
variance matching for `arxiv.tex`.

## Main declarations

* **Moment-matching calibration, scaling invariance, and rolling-window statistics**:
  `calibratedStep`, `calibratedProbReal`, `calibratedProb`, `calibratedBuffer`,
  `calibratedIncrementMeasure`, `integral_id_calibratedIncrementMeasure`,
  `variance_id_calibratedIncrementMeasure`, `eq_calibrated_of_bernoulliMeasure_moments`,
  `calibratedStep_mul_left`, `calibratedProbReal_mul_left`, `rollingMean`, `rollingVar`,
  `rollingStd`, `rollingCalibratedStep`, `rollingCalibratedProb`, `rollingCalibratedBuffer`,
  `rollingVar_nonneg`.
* **Parametric survival benchmarks (Weibull and Inverse-Gaussian) and renewal efficiency**:
  `weibullMatchedScale`, `survivalFun_weibullMeasure_of_nonneg`,
  `survivalFun_weibullMeasure_natCast`, `integral_id_weibullMeasure_matchedScale`,
  `variance_id_weibullMeasure_matchedScale`, `weibullMeasure_moments_iff`,
  `invGaussMatchedShape`, `integral_id_inverseGaussianMeasure_matched`,
  `variance_id_inverseGaussianMeasure_matched`, `inverseGaussianMeasure_moments_iff`,
  `inverseGaussianMeasure_map_scipy_scale`, `reactiveCostRate`, `policyRegret`,
  `efficiencyGain`, `efficiencyGain_lt_one`.
* **Stationary AR(1) mean and variance matching**:
  `ar1_integral_succ`, `ar1_stationary_integral`, `ar1_variance_succ`,
  `ar1_variance_fixed_point`, `ar1_stationary_variance_eq_div`,
  `ar1_stationary_variance_forall`, `ar1_matched_innovation_variance`,
  `exists_ar1_stationary_step_witness`.

## Source correspondence

`arxiv.tex` (`arXiv:2609.13000`):
* Section 3.1 (`\label{sec:calib}`, lines 454–520, eq. `\label{eq:cal}`): `calibratedStep`,
  `calibratedProbReal`, `calibratedProb`, `calibratedBuffer`, `calibratedIncrementMeasure`,
  `integral_id_bernoulliMeasure_symm`, `variance_id_bernoulliMeasure_symm`,
  `isProbabilityMeasure_calibratedIncrementMeasure`, `integral_id_calibratedIncrementMeasure`,
  `variance_id_calibratedIncrementMeasure`, `eq_calibrated_of_bernoulliMeasure_moments`,
  `streamIncrement`, `rollingMean`, `rollingVar`, `rollingStd`, `rollingCalibratedStep`,
  `rollingCalibratedProb`, `rollingCalibratedBuffer`, `rollingVar_nonneg`,
  `integral_id_rollingCalibratedIncrement`, `variance_id_rollingCalibratedIncrement`.
* Section 4.3 (lines 852–914): `weibullMatchedScale`, `survivalFun_weibullMeasure_of_nonneg`,
  `survivalFun_weibullMeasure_natCast`, `integral_id_weibullMeasure_matchedScale`,
  `variance_id_weibullMeasure_matchedScale`, `weibullMeasure_moments_iff`,
  `invGaussMatchedShape`, `isProbabilityMeasure_inverseGaussianMeasure_matched`,
  `integral_id_inverseGaussianMeasure_matched`, `variance_id_inverseGaussianMeasure_matched`,
  `inverseGaussianMeasure_moments_iff`, `policyRegret`.
* Section 4.4 (lines 966–988): `ar1_integral_succ`, `ar1_stationary_integral`,
  `ar1_variance_succ`, `ar1_variance_fixed_point`, `ar1_stationary_variance_eq_div`,
  `ar1_stationary_variance_forall`, `ar1_matched_innovation_variance`,
  `exists_ar1_stationary_step_witness`.
* Section 4.5 (lines 1009–1012): `calibratedStep_mul_left`, `calibratedProbReal_mul_left`,
  `calibratedProb_mul_left`, `calibratedBuffer_mul_all`, `calibratedBuffer_mul_left`.
* Section 4.8 (`\label{sec:reproducibility}`, lines 1091–1095):
  `inverseGaussianMeasure_map_scipy_scale`, `integral_id_scipy_invgauss`,
  `variance_id_scipy_invgauss`, `reactiveCostRate`, `efficiencyGain`,
  `tendsto_ageReplacementCost_reactive`, `efficiencyGain_nonneg_iff`, `efficiencyGain_lt_one`.
-/

@[expose] public section

namespace Papers.arxiv_2609_13000

open Filter MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped BigOperators ENNReal NNReal Matrix Topology

/-! ### 1. Moment-matching calibration, scaling invariance, and rolling-window statistics -/

section MomentMatchingCalibration

/-- Calibrated step size $\delta = \sqrt{\mu^2 + \sigma^2}$ for increment mean $\mu$ and standard
deviation $\sigma$. -/
noncomputable def calibratedStep (μ σ : ℝ) : ℝ := √(μ ^ 2 + σ ^ 2)

theorem calibratedStep_def (μ σ : ℝ) : calibratedStep μ σ = √(μ ^ 2 + σ ^ 2) := rfl

/-- The calibrated step size is everywhere nonnegative. -/
theorem calibratedStep_nonneg (μ σ : ℝ) : 0 ≤ calibratedStep μ σ := Real.sqrt_nonneg _

@[simp, grind =]
theorem calibratedStep_zero_zero : calibratedStep 0 0 = 0 := by simp [calibratedStep_def]

/-- Squaring `calibratedStep μ σ` recovers $\mu^2 + \sigma^2$. -/
@[simp, grind =]
theorem sq_calibratedStep (μ σ : ℝ) : (calibratedStep μ σ) ^ 2 = μ ^ 2 + σ ^ 2 := by
  rw [calibratedStep_def, Real.sq_sqrt (by positivity)]

/-- `calibratedStep μ σ` is strictly positive if and only if $\mu^2 + \sigma^2 > 0$. -/
theorem calibratedStep_pos_iff {μ σ : ℝ} : 0 < calibratedStep μ σ ↔ 0 < μ ^ 2 + σ ^ 2 := by
  rw [calibratedStep_def, Real.sqrt_pos]

/-- `calibratedStep μ σ` vanishes if and only if both $\mu = 0$ and $\sigma = 0$. -/
theorem calibratedStep_eq_zero_iff {μ σ : ℝ} : calibratedStep μ σ = 0 ↔ μ = 0 ∧ σ = 0 := by
  rw [calibratedStep_def, Real.sqrt_eq_zero (by positivity)]
  exact ⟨fun h ↦ ⟨by nlinarith [sq_nonneg μ, sq_nonneg σ],
    by nlinarith [sq_nonneg μ, sq_nonneg σ]⟩, fun ⟨hμ, hσ⟩ ↦ by simp [hμ, hσ]⟩

/-- When $\sigma \ne 0$, the calibrated step size is strictly positive. -/
theorem calibratedStep_pos_of_ne_zero {μ σ : ℝ} (hσ : σ ≠ 0) : 0 < calibratedStep μ σ :=
  calibratedStep_pos_iff.mpr (by positivity)

/-- $|\mu| \le \delta$ for all $\mu, \sigma \in \mathbb{R}$. -/
theorem abs_le_calibratedStep_left (μ σ : ℝ) : |μ| ≤ calibratedStep μ σ := by
  rw [calibratedStep_def, ← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (by linarith [sq_nonneg σ])

/-- $|\sigma| \le \delta$ for all $\mu, \sigma \in \mathbb{R}$. -/
theorem abs_le_calibratedStep_right (μ σ : ℝ) : |σ| ≤ calibratedStep μ σ := by
  rw [calibratedStep_def, ← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (by linarith [sq_nonneg μ])

/-- Strict bound $|\mu| < \delta$ whenever $\sigma \ne 0$. -/
theorem abs_lt_calibratedStep_left {μ σ : ℝ} (hσ : σ ≠ 0) : |μ| < calibratedStep μ σ := by
  rw [calibratedStep_def, ← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_lt_sqrt (sq_nonneg μ) (by linarith [sq_pos_of_ne_zero hσ])

/-- Real-valued calibrated upward-step probability $p = (1 + \mu / \delta) / 2$ (evaluating to
$1 / 2$ at $(\mu, \sigma) = (0, 0)$ under totalized division). -/
noncomputable def calibratedProbReal (μ σ : ℝ) : ℝ := (1 + μ / calibratedStep μ σ) / 2

theorem calibratedProbReal_def (μ σ : ℝ) :
    calibratedProbReal μ σ = (1 + μ / calibratedStep μ σ) / 2 := rfl

@[simp, grind =]
theorem calibratedProbReal_zero_left (σ : ℝ) : calibratedProbReal 0 σ = 1 / 2 := by
  simp [calibratedProbReal_def]

/-- Reversing the sign of the drift $\mu$ sends $p$ to $1 - p$. -/
theorem calibratedProbReal_neg_left (μ σ : ℝ) :
    calibratedProbReal (-μ) σ = 1 - calibratedProbReal μ σ := by
  have hstep : calibratedStep (-μ) σ = calibratedStep μ σ := by simp [calibratedStep_def]
  rw [calibratedProbReal_def, calibratedProbReal_def, hstep, neg_div]; ring

/-- `calibratedProbReal μ σ` is unconditionally nonnegative for all $\mu, \sigma \in \mathbb{R}$. -/
theorem calibratedProbReal_nonneg (μ σ : ℝ) : 0 ≤ calibratedProbReal μ σ := by
  rw [calibratedProbReal_def]
  rcases (calibratedStep_nonneg μ σ).eq_or_lt with h0 | hpos
  · rw [← h0, div_zero]; norm_num
  · have hle := neg_le_of_abs_le (abs_le_calibratedStep_left μ σ)
    linarith [(le_div_iff₀ hpos).mpr (by linarith : (-1) * calibratedStep μ σ ≤ μ)]

/-- `calibratedProbReal μ σ` is unconditionally at most `1` for all $\mu, \sigma \in \mathbb{R}$. -/
theorem calibratedProbReal_le_one (μ σ : ℝ) : calibratedProbReal μ σ ≤ 1 := by
  rw [calibratedProbReal_def]
  rcases (calibratedStep_nonneg μ σ).eq_or_lt with h0 | hpos
  · rw [← h0, div_zero]; norm_num
  · linarith [(div_le_one hpos).mpr (le_of_abs_le (abs_le_calibratedStep_left μ σ))]

/-- Strict positivity $0 < p$ whenever $\sigma \ne 0$. -/
theorem calibratedProbReal_pos {μ σ : ℝ} (hσ : σ ≠ 0) : 0 < calibratedProbReal μ σ := by
  have hpos := calibratedStep_pos_of_ne_zero (μ := μ) hσ
  have hlt := neg_lt_of_abs_lt (abs_lt_calibratedStep_left (μ := μ) hσ)
  rw [calibratedProbReal_def]
  linarith [(lt_div_iff₀ hpos).mpr (by linarith : (-1) * calibratedStep μ σ < μ)]

/-- Strict upper bound $p < 1$ whenever $\sigma \ne 0$. -/
theorem calibratedProbReal_lt_one {μ σ : ℝ} (hσ : σ ≠ 0) : calibratedProbReal μ σ < 1 := by
  have hpos := calibratedStep_pos_of_ne_zero (μ := μ) hσ
  rw [calibratedProbReal_def]
  linarith [(div_lt_one hpos).mpr (lt_of_abs_lt (abs_lt_calibratedStep_left hσ))]

/-- Calibrated upward-step probability $p \in [0, 1]$ bundled in `unitInterval`. -/
noncomputable def calibratedProb (μ σ : ℝ) : unitInterval :=
  ⟨calibratedProbReal μ σ, ⟨calibratedProbReal_nonneg μ σ, calibratedProbReal_le_one μ σ⟩⟩

theorem calibratedProb_def (μ σ : ℝ) :
    calibratedProb μ σ =
      ⟨calibratedProbReal μ σ, ⟨calibratedProbReal_nonneg μ σ, calibratedProbReal_le_one μ σ⟩⟩ :=
  rfl

@[simp, grind =]
theorem coe_calibratedProb (μ σ : ℝ) :
    ((calibratedProb μ σ : unitInterval) : ℝ) = calibratedProbReal μ σ := rfl

/-- When $\sigma \ne 0$, `(calibratedProb μ σ : ℝ) > 0`. -/
theorem calibratedProb_pos {μ σ : ℝ} (hσ : σ ≠ 0) : 0 < (calibratedProb μ σ : ℝ) :=
  calibratedProbReal_pos hσ

/-- When $\sigma \ne 0$, `(calibratedProb μ σ : ℝ) < 1`. -/
theorem calibratedProb_lt_one {μ σ : ℝ} (hσ : σ ≠ 0) : (calibratedProb μ σ : ℝ) < 1 :=
  calibratedProbReal_lt_one hσ

/-- Calibrated integer buffer capacity $k = \mathrm{toNat}\lfloor L / \delta \rfloor$. -/
noncomputable def calibratedBuffer (μ σ L : ℝ) : ℕ := Int.toNat ⌊L / calibratedStep μ σ⌋

theorem calibratedBuffer_def (μ σ L : ℝ) :
    calibratedBuffer μ σ L = Int.toNat ⌊L / calibratedStep μ σ⌋ := rfl

/-- For any nonnegative threshold $L \ge 0$, `(calibratedBuffer μ σ L : ℤ) = ⌊L / δ⌋`. -/
theorem natCast_calibratedBuffer {μ σ L : ℝ} (hL : 0 ≤ L) :
    (calibratedBuffer μ σ L : ℤ) = ⌊L / calibratedStep μ σ⌋ :=
  Int.toNat_of_nonneg (Int.floor_nonneg.mpr (div_nonneg hL (calibratedStep_nonneg μ σ)))

/-- For $L \ge 0$ and $\delta > 0$, $k \delta \le L < (k + 1) \delta$. -/
theorem calibratedBuffer_mul_calibratedStep_bounds {μ σ L : ℝ} (hL : 0 ≤ L)
    (hδ : 0 < calibratedStep μ σ) :
    (calibratedBuffer μ σ L : ℝ) * calibratedStep μ σ ≤ L ∧
      L < ((calibratedBuffer μ σ L : ℝ) + 1) * calibratedStep μ σ := by
  have hcast : (calibratedBuffer μ σ L : ℝ) = ((⌊L / calibratedStep μ σ⌋ : ℤ) : ℝ) := by
    exact_mod_cast natCast_calibratedBuffer hL
  rw [hcast]
  exact ⟨(le_div_iff₀ hδ).mp (Int.floor_le _), (div_lt_iff₀ hδ).mp (Int.lt_floor_add_one _)⟩

/-- Mean of a symmetric-support Bernoulli law $\mathrm{Ber}(\delta, -\delta, p)$:
$\mathbb{E}[Z] = \delta (2p - 1)$. -/
theorem integral_id_bernoulliMeasure_symm (δ : ℝ) (p : unitInterval) :
    ∫ x, x ∂bernoulliMeasure δ (-δ) p = δ * (2 * (p : ℝ) - 1) := by
  rw [integral_bernoulliMeasure]; simp only [smul_eq_mul]; ring

/-- Variance of a symmetric-support Bernoulli law $\mathrm{Ber}(\delta, -\delta, p)$:
$\mathrm{Var}(Z) = 4 p (1 - p) \delta^2$. -/
theorem variance_id_bernoulliMeasure_symm (δ : ℝ) (p : unitInterval) :
    variance id (bernoulliMeasure δ (-δ) p) = 4 * (p : ℝ) * (1 - (p : ℝ)) * δ ^ 2 := by
  have hm : ∫ x, id x ∂bernoulliMeasure δ (-δ) p = δ * (2 * (p : ℝ) - 1) :=
    integral_id_bernoulliMeasure_symm δ p
  rw [variance_eq_integral measurable_id.aemeasurable, hm, integral_bernoulliMeasure]
  simp only [id_eq, smul_eq_mul]; ring

/-- The moment-matched two-point increment law
$\mathrm{Ber}(\delta(\mu,\sigma), -\delta(\mu,\sigma), p(\mu,\sigma))$ on $\mathbb{R}$. -/
noncomputable def calibratedIncrementMeasure (μ σ : ℝ) : Measure ℝ :=
  bernoulliMeasure (calibratedStep μ σ) (-calibratedStep μ σ) (calibratedProb μ σ)

theorem calibratedIncrementMeasure_def (μ σ : ℝ) :
    calibratedIncrementMeasure μ σ =
      bernoulliMeasure (calibratedStep μ σ) (-calibratedStep μ σ) (calibratedProb μ σ) := rfl

/-- `calibratedIncrementMeasure μ σ` is a Borel probability measure on $\mathbb{R}$. -/
theorem isProbabilityMeasure_calibratedIncrementMeasure (μ σ : ℝ) :
    IsProbabilityMeasure (calibratedIncrementMeasure μ σ) := by
  rw [calibratedIncrementMeasure_def]; infer_instance

scoped instance instIsProbabilityMeasureCalibratedIncrementMeasure (μ σ : ℝ) :
    IsProbabilityMeasure (calibratedIncrementMeasure μ σ) :=
  isProbabilityMeasure_calibratedIncrementMeasure μ σ

/-- **Exact first-moment matching**: `calibratedIncrementMeasure μ σ` has mean $\mu$. -/
@[simp]
theorem integral_id_calibratedIncrementMeasure (μ σ : ℝ) :
    ∫ x, x ∂calibratedIncrementMeasure μ σ = μ := by
  rw [calibratedIncrementMeasure_def, integral_id_bernoulliMeasure_symm, coe_calibratedProb,
    calibratedProbReal_def]
  by_cases h0 : calibratedStep μ σ = 0
  · obtain ⟨rfl, rfl⟩ := calibratedStep_eq_zero_iff.mp h0; simp [h0]
  · field_simp [h0]; ring

/-- **Exact second-central-moment matching**: `calibratedIncrementMeasure μ σ` has variance
$\sigma^2$. -/
@[simp]
theorem variance_id_calibratedIncrementMeasure (μ σ : ℝ) :
    variance id (calibratedIncrementMeasure μ σ) = σ ^ 2 := by
  rw [calibratedIncrementMeasure_def, variance_id_bernoulliMeasure_symm, coe_calibratedProb,
    calibratedProbReal_def]
  by_cases h0 : calibratedStep μ σ = 0
  · obtain ⟨rfl, rfl⟩ := calibratedStep_eq_zero_iff.mp h0; simp [h0]
  · have hcalc : 4 * ((1 + μ / calibratedStep μ σ) / 2) *
        (1 - (1 + μ / calibratedStep μ σ) / 2) * (calibratedStep μ σ) ^ 2 =
        (calibratedStep μ σ) ^ 2 - μ ^ 2 := by field_simp [h0]; ring
    rw [hcalc, sq_calibratedStep]; ring

/-- **Uniqueness of moment-matching calibration**: if $\delta > 0$ and $\mathrm{Ber}(\delta,
-\delta, p)$ has mean $\mu$ and variance $\sigma^2$, then $\delta = \sqrt{\mu^2 + \sigma^2}$ and
$p = (1 + \mu / \delta) / 2$. -/
theorem eq_calibrated_of_bernoulliMeasure_moments {δ μ σ : ℝ} (hδ : 0 < δ) {p : unitInterval}
    (hmean : ∫ x, x ∂bernoulliMeasure δ (-δ) p = μ)
    (hvar : variance id (bernoulliMeasure δ (-δ) p) = σ ^ 2) :
    δ = calibratedStep μ σ ∧ (p : ℝ) = calibratedProbReal μ σ := by
  rw [integral_id_bernoulliMeasure_symm] at hmean
  rw [variance_id_bernoulliMeasure_symm] at hvar
  have hsq : δ ^ 2 = μ ^ 2 + σ ^ 2 := by rw [← hmean, ← hvar]; ring
  have hδ_eq : δ = calibratedStep μ σ := by rw [calibratedStep_def, ← hsq, Real.sqrt_sq hδ.le]
  refine ⟨hδ_eq, ?_⟩
  rw [calibratedProbReal_def, ← hδ_eq, ← hmean, mul_div_cancel_left₀ _ hδ.ne']; ring

/-- **Positive homogeneity of `calibratedStep`**: for $c \ge 0$,
$\delta(c\mu, c\sigma) = c\,\delta(\mu, \sigma)$. -/
theorem calibratedStep_mul_left {c : ℝ} (hc : 0 ≤ c) (μ σ : ℝ) :
    calibratedStep (c * μ) (c * σ) = c * calibratedStep μ σ := by
  rw [calibratedStep_def, calibratedStep_def]
  have hrad : (c * μ) ^ 2 + (c * σ) ^ 2 = c ^ 2 * (μ ^ 2 + σ ^ 2) := by ring
  rw [hrad, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc]

/-- **Scale invariance of `calibratedProbReal`**: proportional scaling $(c\mu, c\sigma)$ by $c > 0$
leaves $p$ invariant. -/
theorem calibratedProbReal_mul_left {c : ℝ} (hc : 0 < c) (μ σ : ℝ) :
    calibratedProbReal (c * μ) (c * σ) = calibratedProbReal μ σ := by
  rw [calibratedProbReal_def, calibratedProbReal_def, calibratedStep_mul_left hc.le,
    mul_div_mul_left _ _ hc.ne']

/-- **Scale invariance of `calibratedProb`**: for $c > 0$,
`calibratedProb (c * μ) (c * σ) = calibratedProb μ σ`. -/
theorem calibratedProb_mul_left {c : ℝ} (hc : 0 < c) (μ σ : ℝ) :
    calibratedProb (c * μ) (c * σ) = calibratedProb μ σ :=
  Subtype.ext (calibratedProbReal_mul_left hc μ σ)

/-- Joint scaling of $(\mu, \sigma, L)$ by $c > 0$ preserves `calibratedBuffer`. -/
theorem calibratedBuffer_mul_all {c : ℝ} (hc : 0 < c) (μ σ L : ℝ) :
    calibratedBuffer (c * μ) (c * σ) (c * L) = calibratedBuffer μ σ L := by
  rw [calibratedBuffer_def, calibratedBuffer_def, calibratedStep_mul_left hc.le,
    mul_div_mul_left _ _ hc.ne']

/-- Proportional scaling of $(\mu, \sigma)$ alone by $c > 0$ replaces $L$ by $L / c$ inside
`calibratedBuffer`. -/
theorem calibratedBuffer_mul_left {c : ℝ} (hc : 0 < c) (μ σ L : ℝ) :
    calibratedBuffer (c * μ) (c * σ) L = calibratedBuffer μ σ (L / c) := by
  rw [calibratedBuffer_def, calibratedBuffer_def, calibratedStep_mul_left hc.le, div_div,
    mul_comm c]

/-! #### Rolling-window sample statistics and adaptive calibration -/

/-- One-step increment $\Delta X_t = X_t - X_{t - 1}$ of a stream $X : \mathbb{Z} \to \mathbb{R}$.
-/
def streamIncrement (X : ℤ → ℝ) (t : ℤ) : ℝ := X t - X (t - 1)

theorem streamIncrement_def (X : ℤ → ℝ) (t : ℤ) : streamIncrement X t = X t - X (t - 1) := rfl

/-- Telescoping sum of `W` backward increments:
$\sum_{\ell=0}^{W-1} \Delta X_{t-\ell} = X_t - X_{t - W}$. -/
theorem sum_streamIncrement_eq (X : ℤ → ℝ) (W : ℕ) (t : ℤ) :
    ∑ l ∈ Finset.range W, streamIncrement X (t - (l : ℤ)) = X t - X (t - (W : ℤ)) := by
  induction W with
  | zero => simp
  | succ W ih =>
    rw [Finset.sum_range_succ, ih, streamIncrement_def]
    have hidx : t - (W : ℤ) - 1 = t - ((W + 1 : ℕ) : ℤ) := by push_cast; ring
    rw [hidx]; ring

/-- Rolling sample mean $\hat\mu_t = \frac{1}{W} \sum_{\ell=0}^{W-1} \Delta X_{t-\ell}$. -/
noncomputable def rollingMean (X : ℤ → ℝ) (W : ℕ) (t : ℤ) : ℝ :=
  (∑ l ∈ Finset.range W, streamIncrement X (t - (l : ℤ))) / (W : ℝ)

theorem rollingMean_def (X : ℤ → ℝ) (W : ℕ) (t : ℤ) :
    rollingMean X W t = (∑ l ∈ Finset.range W, streamIncrement X (t - (l : ℤ))) / (W : ℝ) := rfl

/-- Closed-form telescoping evaluation $\hat\mu_t = (X_t - X_{t - W}) / W$. -/
theorem rollingMean_eq_sub_div (X : ℤ → ℝ) (W : ℕ) (t : ℤ) :
    rollingMean X W t = (X t - X (t - (W : ℤ))) / (W : ℝ) := by
  rw [rollingMean_def, sum_streamIncrement_eq]

/-- Centered rolling increments sum to zero whenever $W > 0$. -/
theorem sum_streamIncrement_sub_rollingMean {W : ℕ} (hW : 0 < W) (X : ℤ → ℝ) (t : ℤ) :
    ∑ l ∈ Finset.range W, (streamIncrement X (t - (l : ℤ)) - rollingMean X W t) = 0 := by
  have hW_ne : (W : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hW.ne'
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, rollingMean_def,
    mul_div_cancel₀ _ hW_ne, sub_self]

/-- Unbiased rolling sample variance
$\hat\sigma_t^2 = \frac{1}{W - 1} \sum_{\ell=0}^{W-1} (\Delta X_{t-\ell} - \hat\mu_t)^2$. -/
noncomputable def rollingVar (X : ℤ → ℝ) (W : ℕ) (t : ℤ) : ℝ :=
  (∑ l ∈ Finset.range W, (streamIncrement X (t - (l : ℤ)) - rollingMean X W t) ^ 2) /
    ((W : ℝ) - 1)

theorem rollingVar_def (X : ℤ → ℝ) (W : ℕ) (t : ℤ) :
    rollingVar X W t =
      (∑ l ∈ Finset.range W, (streamIncrement X (t - (l : ℤ)) - rollingMean X W t) ^ 2) /
        ((W : ℝ) - 1) := rfl

/-- `rollingVar X W t` is unconditionally nonnegative for every $X$, $W$, and $t$. -/
theorem rollingVar_nonneg (X : ℤ → ℝ) (W : ℕ) (t : ℤ) : 0 ≤ rollingVar X W t := by
  rw [rollingVar_def]
  cases W with
  | zero => simp
  | succ m =>
    have hden : 0 ≤ ((m + 1 : ℕ) : ℝ) - 1 := by
      have hm : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
      push_cast; linarith
    exact div_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hden

/-- Empirical second-moment decomposition of `rollingVar` for $W \ge 2$:
$(W - 1)\hat\sigma_t^2 = \sum_{\ell=0}^{W-1} (\Delta X_{t-\ell})^2 - W \hat\mu_t^2$. -/
theorem mul_rollingVar_eq_sum_sq_sub {W : ℕ} (hW : 2 ≤ W) (X : ℤ → ℝ) (t : ℤ) :
    ((W : ℝ) - 1) * rollingVar X W t =
      (∑ l ∈ Finset.range W, (streamIncrement X (t - (l : ℤ))) ^ 2) -
        (W : ℝ) * (rollingMean X W t) ^ 2 := by
  have hW_ne : (W : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hden_ne : (W : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (W : ℝ) := by exact_mod_cast hW
    linarith
  rw [rollingVar_def, mul_div_cancel₀ _ hden_ne]
  have hexpand : ∀ l : ℕ, (streamIncrement X (t - (l : ℤ)) - rollingMean X W t) ^ 2 =
      (streamIncrement X (t - (l : ℤ))) ^ 2 -
        2 * rollingMean X W t * streamIncrement X (t - (l : ℤ)) +
        (rollingMean X W t) ^ 2 := fun _ ↦ by ring
  simp_rw [hexpand, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hsum : ∑ i ∈ Finset.range W, streamIncrement X (t - (i : ℤ)) =
      (W : ℝ) * rollingMean X W t := by rw [rollingMean_def, mul_div_cancel₀ _ hW_ne]
  rw [hsum]; ring

/-- Rolling sample standard deviation $\hat\sigma_t = \sqrt{\hat\sigma_t^2}$. -/
noncomputable def rollingStd (X : ℤ → ℝ) (W : ℕ) (t : ℤ) : ℝ := √(rollingVar X W t)

theorem rollingStd_def (X : ℤ → ℝ) (W : ℕ) (t : ℤ) : rollingStd X W t = √(rollingVar X W t) := rfl

@[simp, grind =]
theorem sq_rollingStd (X : ℤ → ℝ) (W : ℕ) (t : ℤ) :
    (rollingStd X W t) ^ 2 = rollingVar X W t := Real.sq_sqrt (rollingVar_nonneg X W t)

/-- Adaptive rolling calibrated step size $\delta_t = \sqrt{\hat\mu_t^2 + \hat\sigma_t^2}$. -/
noncomputable def rollingCalibratedStep (X : ℤ → ℝ) (W : ℕ) (t : ℤ) : ℝ :=
  calibratedStep (rollingMean X W t) (rollingStd X W t)

theorem rollingCalibratedStep_def (X : ℤ → ℝ) (W : ℕ) (t : ℤ) :
    rollingCalibratedStep X W t = calibratedStep (rollingMean X W t) (rollingStd X W t) := rfl

@[simp, grind =]
theorem sq_rollingCalibratedStep (X : ℤ → ℝ) (W : ℕ) (t : ℤ) :
    (rollingCalibratedStep X W t) ^ 2 = (rollingMean X W t) ^ 2 + rollingVar X W t := by
  rw [rollingCalibratedStep_def, sq_calibratedStep, sq_rollingStd]

/-- Adaptive rolling calibrated upward probability $p_t \in [0, 1]$. -/
noncomputable def rollingCalibratedProb (X : ℤ → ℝ) (W : ℕ) (t : ℤ) : unitInterval :=
  calibratedProb (rollingMean X W t) (rollingStd X W t)

theorem rollingCalibratedProb_def (X : ℤ → ℝ) (W : ℕ) (t : ℤ) :
    rollingCalibratedProb X W t = calibratedProb (rollingMean X W t) (rollingStd X W t) := rfl

/-- Adaptive rolling calibrated buffer capacity $k_t = \mathrm{toNat}\lfloor L / \delta_t \rfloor$.
-/
noncomputable def rollingCalibratedBuffer (X : ℤ → ℝ) (W : ℕ) (L : ℝ) (t : ℤ) : ℕ :=
  calibratedBuffer (rollingMean X W t) (rollingStd X W t) L

theorem rollingCalibratedBuffer_def (X : ℤ → ℝ) (W : ℕ) (L : ℝ) (t : ℤ) :
    rollingCalibratedBuffer X W L t =
      calibratedBuffer (rollingMean X W t) (rollingStd X W t) L := rfl

/-- Exact rolling mean matching at epoch $t$. -/
theorem integral_id_rollingCalibratedIncrement (X : ℤ → ℝ) (W : ℕ) (t : ℤ) :
    ∫ z, z ∂calibratedIncrementMeasure (rollingMean X W t) (rollingStd X W t) =
      rollingMean X W t := integral_id_calibratedIncrementMeasure _ _

/-- Exact rolling variance matching at epoch $t$. -/
theorem variance_id_rollingCalibratedIncrement (X : ℤ → ℝ) (W : ℕ) (t : ℤ) :
    variance id (calibratedIncrementMeasure (rollingMean X W t) (rollingStd X W t)) =
      rollingVar X W t := by rw [variance_id_calibratedIncrementMeasure, sq_rollingStd]

end MomentMatchingCalibration

/-! ### 2. Parametric survival benchmarks (Weibull and Inverse-Gaussian) and renewal efficiency -/

section ParametricBenchmarks

/-- Closed-form survival function of `weibullMeasure α β` on $[0, \infty)$:
$\bar F_{\mathrm{W}}(x) = \exp(-(x / \beta)^\alpha)$ for $x \ge 0$, $\alpha > 0$, $\beta > 0$. -/
theorem survivalFun_weibullMeasure_of_nonneg {α β x : ℝ} (hα : 0 < α) (hβ : 0 < β) (hx : 0 ≤ x) :
    survivalFun (weibullMeasure α β) x = Real.exp (-(x / β) ^ α) := by
  rw [survivalFun_def, cdf_weibullMeasure_eq hα hβ]
  rcases hx.eq_or_lt with rfl | hxpos
  · rw [ite_eq_left le_rfl, zero_div, Real.zero_rpow hα.ne', neg_zero, Real.exp_zero, sub_zero]
  · rw [ite_eq_right (not_le.mpr hxpos), sub_sub_cancel]

/-- Integer-age Weibull survival formula:
`survivalFun (weibullMeasure α β) n = Real.exp (-((n : ℝ) / β) ^ α)` for all `n : ℕ`. -/
theorem survivalFun_weibullMeasure_natCast {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (n : ℕ) :
    survivalFun (weibullMeasure α β) (n : ℝ) = Real.exp (-((n : ℝ) / β) ^ α) :=
  survivalFun_weibullMeasure_of_nonneg hα hβ (Nat.cast_nonneg n)

/-- Weibull scale parameter $\beta = m / \Gamma(1 + 1 / \alpha)$ determined by target mean $m$ and
shape $\alpha$. -/
noncomputable def weibullMatchedScale (m α : ℝ) : ℝ := m / Real.Gamma (1 + 1 / α)

theorem weibullMatchedScale_def (m α : ℝ) :
    weibullMatchedScale m α = m / Real.Gamma (1 + 1 / α) := rfl

/-- For $m > 0$ and $\alpha > 0$, `weibullMatchedScale m α` is strictly positive. -/
theorem weibullMatchedScale_pos {m α : ℝ} (hm : 0 < m) (hα : 0 < α) :
    0 < weibullMatchedScale m α := div_pos hm (Real.Gamma_pos_of_pos (by positivity))

/-- **Weibull mean matching**: for $m > 0$ and $\alpha > 0$,
`∫ x, x ∂weibullMeasure α (weibullMatchedScale m α) = m`. -/
theorem integral_id_weibullMeasure_matchedScale {m α : ℝ} (hm : 0 < m) (hα : 0 < α) :
    ∫ x, x ∂weibullMeasure α (weibullMatchedScale m α) = m := by
  have hΓ : Real.Gamma (1 + 1 / α) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
  rw [integral_id_weibullMeasure hα (weibullMatchedScale_pos hm hα), weibullMatchedScale_def,
    div_mul_cancel₀ _ hΓ]

/-- **Weibull variance matching**: if $m > 0$, $\alpha > 0$, and
$v / m^2 = \Gamma(1 + 2 / \alpha) / \Gamma(1 + 1 / \alpha)^2 - 1$, then
`variance id (weibullMeasure α (weibullMatchedScale m α)) = v`. -/
theorem variance_id_weibullMeasure_matchedScale {m v α : ℝ} (hm : 0 < m) (hα : 0 < α)
    (hcv : v / m ^ 2 = Real.Gamma (1 + 2 / α) / (Real.Gamma (1 + 1 / α)) ^ 2 - 1) :
    variance id (weibullMeasure α (weibullMatchedScale m α)) = v := by
  have hΓ : Real.Gamma (1 + 1 / α) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
  rw [variance_id_weibullMeasure hα (weibullMatchedScale_pos hm hα), weibullMatchedScale_def]
  have hcalc : (m / Real.Gamma (1 + 1 / α)) ^ 2 *
      (Real.Gamma (1 + 2 / α) - Real.Gamma (1 + 1 / α) ^ 2) =
      m ^ 2 * (Real.Gamma (1 + 2 / α) / (Real.Gamma (1 + 1 / α)) ^ 2 - 1) := by field_simp [hΓ]
  rw [hcalc, ← hcv, mul_div_cancel₀ _ (pow_ne_zero 2 hm.ne')]

/-- **Exact equivalence of the Weibull moment-matching system** for $\alpha > 0$, $\beta > 0$, and
$m > 0$. -/
theorem weibullMeasure_moments_iff {α β m v : ℝ} (hα : 0 < α) (hβ : 0 < β) (hm : 0 < m) :
    ∫ x, x ∂weibullMeasure α β = m ∧ variance id (weibullMeasure α β) = v ↔
      β = weibullMatchedScale m α ∧
        v / m ^ 2 = Real.Gamma (1 + 2 / α) / (Real.Gamma (1 + 1 / α)) ^ 2 - 1 := by
  have hΓ : Real.Gamma (1 + 1 / α) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
  constructor
  · rintro ⟨hmean, hvar⟩
    rw [integral_id_weibullMeasure hα hβ] at hmean
    rw [variance_id_weibullMeasure hα hβ] at hvar
    refine ⟨by rw [weibullMatchedScale_def, ← hmean, mul_div_cancel_right₀ _ hΓ], ?_⟩
    rw [← hvar, ← hmean]; field_simp [hβ.ne', hΓ]
  · rintro ⟨rfl, hcv⟩
    exact ⟨integral_id_weibullMeasure_matchedScale hm hα,
      variance_id_weibullMeasure_matchedScale hm hα hcv⟩

/-- Concrete non-vacuity witness for Weibull moment matching: at unit shape $\alpha = 1$, every
pair $(m, m^2)$ with $m > 0$ satisfies the Weibull moment-matching equations with $\beta = m$. -/
theorem weibullMeasure_moments_unit_shape {m : ℝ} (hm : 0 < m) :
    ∫ x, x ∂weibullMeasure 1 m = m ∧ variance id (weibullMeasure 1 m) = m ^ 2 := by
  have hΓ2 : Real.Gamma (1 + 1 / (1 : ℝ)) = 1 := by
    rw [show (1 : ℝ) + 1 / 1 = (1 : ℝ) + 1 by ring, Real.Gamma_add_one one_ne_zero,
      Real.Gamma_one, mul_one]
  have hΓ3 : Real.Gamma (1 + 2 / (1 : ℝ)) = 2 := by
    rw [show (1 : ℝ) + 2 / 1 = (2 : ℝ) + 1 by ring, Real.Gamma_add_one two_ne_zero,
      show (2 : ℝ) = (1 : ℝ) + 1 by ring, Real.Gamma_add_one one_ne_zero, Real.Gamma_one]; ring
  rw [weibullMeasure_moments_iff one_pos hm hm, weibullMatchedScale_def, hΓ2, hΓ3]
  refine ⟨by ring, ?_⟩
  field_simp [hm.ne']; ring

/-- Inverse-Gaussian moment-matched shape parameter $\lambda = m^3 / v$. -/
noncomputable def invGaussMatchedShape (m v : ℝ) : ℝ := m ^ 3 / v

theorem invGaussMatchedShape_def (m v : ℝ) : invGaussMatchedShape m v = m ^ 3 / v := rfl

/-- For $m > 0$ and $v > 0$, `invGaussMatchedShape m v` is strictly positive. -/
theorem invGaussMatchedShape_pos {m v : ℝ} (hm : 0 < m) (hv : 0 < v) :
    0 < invGaussMatchedShape m v := div_pos (pow_pos hm 3) hv

/-- For $m > 0$ and $v > 0$, `inverseGaussianMeasure m (invGaussMatchedShape m v)` is a probability
measure. -/
theorem isProbabilityMeasure_inverseGaussianMeasure_matched {m v : ℝ} (hm : 0 < m) (hv : 0 < v) :
    IsProbabilityMeasure (inverseGaussianMeasure m (invGaussMatchedShape m v)) :=
  isProbabilityMeasure_inverseGaussianMeasure hm (invGaussMatchedShape_pos hm hv)

/-- **Inverse-Gaussian mean matching**: `∫ x, x ∂inverseGaussianMeasure m (m^3 / v) = m`. -/
theorem integral_id_inverseGaussianMeasure_matched {m v : ℝ} (hm : 0 < m) (hv : 0 < v) :
    ∫ x, x ∂inverseGaussianMeasure m (invGaussMatchedShape m v) = m :=
  integral_id_inverseGaussianMeasure hm (invGaussMatchedShape_pos hm hv)

/-- **Inverse-Gaussian variance matching**:
`variance id (inverseGaussianMeasure m (m^3 / v)) = v`. -/
theorem variance_id_inverseGaussianMeasure_matched {m v : ℝ} (hm : 0 < m) (hv : 0 < v) :
    variance id (inverseGaussianMeasure m (invGaussMatchedShape m v)) = v := by
  rw [variance_id_inverseGaussianMeasure hm (invGaussMatchedShape_pos hm hv),
    invGaussMatchedShape_def, div_div_cancel₀ (pow_ne_zero 3 hm.ne')]

/-- **Uniqueness and exact equivalence of Inverse-Gaussian moment matching** for $\mu, \lambda, m,
v > 0$. -/
theorem inverseGaussianMeasure_moments_iff {μ lam m v : ℝ} (hμ : 0 < μ) (hlam : 0 < lam)
    (hm : 0 < m) (hv : 0 < v) :
    ∫ x, x ∂inverseGaussianMeasure μ lam = m ∧ variance id (inverseGaussianMeasure μ lam) = v ↔
      μ = m ∧ lam = invGaussMatchedShape m v := by
  constructor
  · rintro ⟨hmean, hvar⟩
    rw [integral_id_inverseGaussianMeasure hμ hlam] at hmean
    rw [variance_id_inverseGaussianMeasure hμ hlam, hmean] at hvar
    exact ⟨hmean, by rw [invGaussMatchedShape_def, ← hvar, div_div_cancel₀ (pow_ne_zero 3 hm.ne')]⟩
  · rintro ⟨rfl, rfl⟩
    exact ⟨integral_id_inverseGaussianMeasure_matched hm hv,
      variance_id_inverseGaussianMeasure_matched hm hv⟩

/-- Closed-form Inverse-Gaussian survival function at positive cutoffs $x > 0$. -/
theorem survivalFun_inverseGaussianMeasure_of_pos {m lam x : ℝ} (hm : 0 < m) (hlam : 0 < lam)
    (hx : 0 < x) :
    survivalFun (inverseGaussianMeasure m lam) x =
      1 - (cdf (gaussianReal 0 1) (√(lam / x) * (x / m - 1)) +
        Real.exp (2 * lam / m) * cdf (gaussianReal 0 1) (-(√(lam / x) * (x / m + 1)))) := by
  rw [survivalFun_def, cdf_inverseGaussianMeasure_of_pos hm hlam hx]

/-- At nonpositive cutoffs $x \le 0$, a valid Inverse-Gaussian law has unit survival. -/
theorem survivalFun_inverseGaussianMeasure_of_nonpos {m lam x : ℝ} (hm : 0 < m) (hlam : 0 < lam)
    (hx : x ≤ 0) : survivalFun (inverseGaussianMeasure m lam) x = 1 := by
  rw [survivalFun_def, cdf_inverseGaussianMeasure_of_nonpos hm hlam hx, sub_zero]

/-- **SciPy `invgauss(mu = m / lam, scale = lam)` pushforward identity**: scaling the unit-shape
law `inverseGaussianMeasure (m / lam) 1` by `lam > 0` yields `inverseGaussianMeasure m lam`. -/
theorem inverseGaussianMeasure_map_scipy_scale {m lam : ℝ} (hlam : 0 < lam) :
    (inverseGaussianMeasure (m / lam) 1).map (fun x ↦ lam * x) = inverseGaussianMeasure m lam := by
  rw [inverseGaussianMeasure_map_const_mul hlam, mul_div_cancel₀ m hlam.ne', mul_one]

/-- Mean of `(inverseGaussianMeasure (m / lam) 1).map (lam * ·)` equals $m$ for $m, \lambda > 0$. -/
theorem integral_id_scipy_invgauss {m lam : ℝ} (hm : 0 < m) (hlam : 0 < lam) :
    ∫ x, x ∂((inverseGaussianMeasure (m / lam) 1).map (fun x ↦ lam * x)) = m := by
  rw [inverseGaussianMeasure_map_scipy_scale hlam, integral_id_inverseGaussianMeasure hm hlam]

/-- Variance of `(inverseGaussianMeasure (m / lam) 1).map (lam * ·)` equals $m^3 / \lambda$ for
$m, \lambda > 0$. -/
theorem variance_id_scipy_invgauss {m lam : ℝ} (hm : 0 < m) (hlam : 0 < lam) :
    variance id ((inverseGaussianMeasure (m / lam) 1).map (fun x ↦ lam * x)) = m ^ 3 / lam := by
  rw [inverseGaussianMeasure_map_scipy_scale hlam, variance_id_inverseGaussianMeasure hm hlam]

/-! #### Benchmark regret and preventive efficiency gain over reactive care -/

/-- Asymptotic reactive-care renewal cost rate $J(\infty) = c_F / \sum_{n=0}^\infty S(n)$. -/
noncomputable def reactiveCostRate (S : ℕ → ℝ) (cF : ℝ) : ℝ := cF / ∑' n : ℕ, S n

theorem reactiveCostRate_def (S : ℕ → ℝ) (cF : ℝ) :
    reactiveCostRate S cF = cF / ∑' n : ℕ, S n := rfl

/-- As $\tau \to \infty$, `ageReplacementCost S cP cF τ` converges to `reactiveCostRate S cF`. -/
theorem tendsto_ageReplacementCost_reactive {S : ℕ → ℝ} (cP cF : ℝ) (hsum : Summable S)
    (hnn : ∀ n, 0 ≤ S n) (hS0 : 0 < S 0) :
    Tendsto (ageReplacementCost S cP cF) atTop (𝓝 (reactiveCostRate S cF)) := by
  rw [reactiveCostRate_def]; exact tendsto_ageReplacementCost_atTop cP cF hsum hnn hS0

/-- Relative policy regret $(J(\tau_{\mathrm{bench}}) - J(\tau^*)) / J(\tau^*)$. -/
noncomputable def policyRegret (S : ℕ → ℝ) (cP cF : ℝ) (τBench τOpt : ℕ) : ℝ :=
  (ageReplacementCost S cP cF τBench - ageReplacementCost S cP cF τOpt) /
    ageReplacementCost S cP cF τOpt

theorem policyRegret_def (S : ℕ → ℝ) (cP cF : ℝ) (τBench τOpt : ℕ) :
    policyRegret S cP cF τBench τOpt =
      (ageReplacementCost S cP cF τBench - ageReplacementCost S cP cF τOpt) /
        ageReplacementCost S cP cF τOpt := rfl

@[simp, grind =]
theorem policyRegret_self (S : ℕ → ℝ) (cP cF : ℝ) (τ : ℕ) : policyRegret S cP cF τ τ = 0 := by
  simp [policyRegret_def]

/-- When $0 < J(\tau^*) \le J(\tau_{\mathrm{bench}})$, `policyRegret` is nonnegative. -/
theorem policyRegret_nonneg {S : ℕ → ℝ} {cP cF : ℝ} {τBench τOpt : ℕ}
    (hpos : 0 < ageReplacementCost S cP cF τOpt)
    (hopt : ageReplacementCost S cP cF τOpt ≤ ageReplacementCost S cP cF τBench) :
    0 ≤ policyRegret S cP cF τBench τOpt := div_nonneg (sub_nonneg.mpr hopt) hpos.le

/-- Preventive efficiency gain $\mathcal{G}(\tau) = (J(\infty) - J(\tau)) / J(\infty)$. -/
noncomputable def efficiencyGain (S : ℕ → ℝ) (cP cF : ℝ) (τ : ℕ) : ℝ :=
  (reactiveCostRate S cF - ageReplacementCost S cP cF τ) / reactiveCostRate S cF

theorem efficiencyGain_def (S : ℕ → ℝ) (cP cF : ℝ) (τ : ℕ) :
    efficiencyGain S cP cF τ =
      (reactiveCostRate S cF - ageReplacementCost S cP cF τ) / reactiveCostRate S cF := rfl

/-- When `reactiveCostRate S cF ≠ 0`, $\mathcal{G}(\tau) = 1 - J(\tau) / J(\infty)$. -/
theorem efficiencyGain_eq_one_sub {S : ℕ → ℝ} {cF : ℝ} (cP : ℝ) (τ : ℕ)
    (hR : reactiveCostRate S cF ≠ 0) :
    efficiencyGain S cP cF τ = 1 - ageReplacementCost S cP cF τ / reactiveCostRate S cF := by
  rw [efficiencyGain_def, sub_div, div_self hR]

/-- When `0 < reactiveCostRate S cF`, efficiency gain is nonnegative iff $J(\tau) \le J(\infty)$. -/
theorem efficiencyGain_nonneg_iff {S : ℕ → ℝ} {cP cF : ℝ} {τ : ℕ}
    (hR : 0 < reactiveCostRate S cF) :
    0 ≤ efficiencyGain S cP cF τ ↔ ageReplacementCost S cP cF τ ≤ reactiveCostRate S cF := by
  rw [efficiencyGain_def, div_nonneg_iff]
  exact ⟨fun h ↦ by rcases h with ⟨h1, _⟩ | ⟨_, h2⟩ <;> linarith,
    fun h ↦ Or.inl ⟨sub_nonneg.mpr h, hR.le⟩⟩

/-- Strict upper bound $\mathcal{G}(\tau) < 1$ whenever $0 < c_P \le c_F$, $S$ is summable in
$[0, 1]$ with $S(0) > 0$, and $\tau \ge 1$. -/
theorem efficiencyGain_lt_one {S : ℕ → ℝ} {cP cF : ℝ} {τ : ℕ}
    (hcP : 0 < cP) (hcF : cP ≤ cF) (hsum : Summable S) (hnn : ∀ n, 0 ≤ S n)
    (hle1 : S τ ≤ 1) (hS0 : 0 < S 0) (hτ : 1 ≤ τ) :
    efficiencyGain S cP cF τ < 1 := by
  have hR_pos : 0 < reactiveCostRate S cF :=
    div_pos (hcP.trans_le hcF) (hS0.trans_le (hsum.le_tsum 0 fun n _ ↦ hnn n))
  have hnum_pos : 0 < ageReplacementCostNum S cP cF τ := by
    rw [ageReplacementCostNum_def]
    linarith [add_le_add_right (mul_le_mul_of_nonneg_right hcF (sub_nonneg.mpr hle1)) (cP * S τ)]
  have hJ_pos : 0 < ageReplacementCost S cP cF τ := by
    rw [ageReplacementCost_def]; exact div_pos hnum_pos (discreteTruncMean_pos hnn hS0 hτ)
  rw [efficiencyGain_eq_one_sub cP τ hR_pos.ne']
  linarith [div_pos hJ_pos hR_pos]

end ParametricBenchmarks

/-! ### 3. Stationary AR(1) mean and variance-matching identities -/

section AR1Stationarity

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

private lemma one_sub_sq_pos_of_abs_lt_one {φ : ℝ} (hφ : |φ| < 1) : 0 < 1 - φ ^ 2 := by
  obtain ⟨h1, h2⟩ := abs_lt.mp hφ
  nlinarith

/-- **One-step AR(1) expectation recursion**: if
$Y_{n+1} = (1 - \phi)\mu + \phi Y_n + \varepsilon_{n+1}$ with $\mathbb{E}[\varepsilon_{n+1}] = 0$,
then $\mathbb{E}[Y_{n+1}] = (1 - \phi)\mu + \phi \mathbb{E}[Y_n]$. -/
theorem ar1_integral_succ [IsProbabilityMeasure P] {Y ε : ℕ → Ω → ℝ} {φ μ : ℝ} {n : ℕ}
    (hY : Integrable (Y n) P) (hε : Integrable (ε (n + 1)) P)
    (hε0 : ∫ ω, ε (n + 1) ω ∂P = 0)
    (hrec : ∀ ω, Y (n + 1) ω = (1 - φ) * μ + φ * Y n ω + ε (n + 1) ω) :
    ∫ ω, Y (n + 1) ω ∂P = (1 - φ) * μ + φ * ∫ ω, Y n ω ∂P := by
  have hlin : Integrable (fun ω ↦ (1 - φ) * μ + φ * Y n ω) P :=
    (integrable_const ((1 - φ) * μ)).add (hY.const_mul φ)
  rw [funext hrec, integral_add hlin hε, integral_add (integrable_const _) (hY.const_mul φ),
    integral_const, probReal_univ, one_smul, integral_const_mul, hε0, add_zero]

/-- **Stationary AR(1) expectation**: if $\mathbb{E}[Y_0] = \mu$ and the zero-mean innovation
AR(1) recursion holds at every step, then $\mathbb{E}[Y_n] = \mu$ for all $n \in \mathbb{N}$. -/
theorem ar1_stationary_integral [IsProbabilityMeasure P] {Y ε : ℕ → Ω → ℝ} {φ μ : ℝ}
    (hY : ∀ n, Integrable (Y n) P) (hε : ∀ n, Integrable (ε (n + 1)) P)
    (hε0 : ∀ n, ∫ ω, ε (n + 1) ω ∂P = 0)
    (hrec : ∀ n ω, Y (n + 1) ω = (1 - φ) * μ + φ * Y n ω + ε (n + 1) ω)
    (h0 : ∫ ω, Y 0 ω ∂P = μ) : ∀ n : ℕ, ∫ ω, Y n ω ∂P = μ := fun n ↦ by
  induction n with
  | zero => exact h0
  | succ n ih => rw [ar1_integral_succ (hY n) (hε n) (hε0 n) (hrec n), ih]; ring

/-- **One-step AR(1) variance recursion**: if
$Y_{n+1} = (1 - \phi)\mu + \phi Y_n + \varepsilon_{n+1}$ with $Y_n, \varepsilon_{n+1} \in L^2(P)$
and $Y_n \perp\!\!\!\perp \varepsilon_{n+1}$, then
$\mathrm{Var}(Y_{n+1}) = \phi^2 \mathrm{Var}(Y_n) + \mathrm{Var}(\varepsilon_{n+1})$. -/
theorem ar1_variance_succ [IsProbabilityMeasure P] {Y ε : ℕ → Ω → ℝ} {φ μ : ℝ} {n : ℕ}
    (hY : MemLp (Y n) 2 P) (hε : MemLp (ε (n + 1)) 2 P)
    (hind : IndepFun (Y n) (ε (n + 1)) P)
    (hrec : ∀ ω, Y (n + 1) ω = (1 - φ) * μ + φ * Y n ω + ε (n + 1) ω) :
    variance (Y (n + 1)) P = φ ^ 2 * variance (Y n) P + variance (ε (n + 1)) P := by
  have hfun : Y (n + 1) = fun ω ↦ (1 - φ) * μ + (φ * Y n ω + ε (n + 1) ω) :=
    funext fun ω ↦ by rw [hrec ω, add_assoc]
  have hφY : MemLp (fun ω ↦ φ * Y n ω) 2 P := hY.const_mul φ
  have hsum_meas : AEStronglyMeasurable (fun ω ↦ φ * Y n ω + ε (n + 1) ω) P :=
    hφY.aestronglyMeasurable.add hε.aestronglyMeasurable
  have hind_φ : IndepFun (fun ω ↦ φ * Y n ω) (ε (n + 1)) P :=
    hind.comp (measurable_const_mul φ) measurable_id
  rw [hfun, variance_const_add hsum_meas ((1 - φ) * μ), hind_φ.variance_fun_add hφY hε,
    variance_const_mul]

/-- **Stationary AR(1) variance fixed-point equation**: $v = \phi^2 v + \sigma_\varepsilon^2$. -/
theorem ar1_variance_fixed_point [IsProbabilityMeasure P] {Y ε : ℕ → Ω → ℝ} {φ μ v σ_ε : ℝ} {n : ℕ}
    (hY : MemLp (Y n) 2 P) (hε : MemLp (ε (n + 1)) 2 P)
    (hind : IndepFun (Y n) (ε (n + 1)) P)
    (hrec : ∀ ω, Y (n + 1) ω = (1 - φ) * μ + φ * Y n ω + ε (n + 1) ω)
    (hvn : variance (Y n) P = v) (hvsucc : variance (Y (n + 1)) P = v)
    (hvε : variance (ε (n + 1)) P = σ_ε ^ 2) :
    v = φ ^ 2 * v + σ_ε ^ 2 := by
  have h := ar1_variance_succ hY hε hind hrec
  rwa [hvn, hvsucc, hvε] at h

/-- **Stationary AR(1) marginal variance formula**: when $|\phi| < 1$, any stationary variance $v$
satisfies $v = \sigma_\varepsilon^2 / (1 - \phi^2)$. -/
theorem ar1_stationary_variance_eq_div [IsProbabilityMeasure P] {Y ε : ℕ → Ω → ℝ}
    {φ μ v σ_ε : ℝ} {n : ℕ} (hφ : |φ| < 1)
    (hY : MemLp (Y n) 2 P) (hε : MemLp (ε (n + 1)) 2 P)
    (hind : IndepFun (Y n) (ε (n + 1)) P)
    (hrec : ∀ ω, Y (n + 1) ω = (1 - φ) * μ + φ * Y n ω + ε (n + 1) ω)
    (hvn : variance (Y n) P = v) (hvsucc : variance (Y (n + 1)) P = v)
    (hvε : variance (ε (n + 1)) P = σ_ε ^ 2) :
    v = σ_ε ^ 2 / (1 - φ ^ 2) := by
  have hfp := ar1_variance_fixed_point hY hε hind hrec hvn hvsucc hvε
  exact (eq_div_iff (one_sub_sq_pos_of_abs_lt_one hφ).ne').mpr (by linarith)

/-- **All-time variance stationarity**: if $|\phi| < 1$ and
$\mathrm{Var}(Y_0) = \sigma_\varepsilon^2 / (1 - \phi^2)$, then
$\mathrm{Var}(Y_n) = \sigma_\varepsilon^2 / (1 - \phi^2)$ for every $n \in \mathbb{N}$. -/
theorem ar1_stationary_variance_forall [IsProbabilityMeasure P] {Y ε : ℕ → Ω → ℝ}
    {φ μ σ_ε : ℝ} (hφ : |φ| < 1)
    (hY : ∀ n, MemLp (Y n) 2 P) (hε : ∀ n, MemLp (ε (n + 1)) 2 P)
    (hind : ∀ n, IndepFun (Y n) (ε (n + 1)) P)
    (hrec : ∀ n ω, Y (n + 1) ω = (1 - φ) * μ + φ * Y n ω + ε (n + 1) ω)
    (hvε : ∀ n, variance (ε (n + 1)) P = σ_ε ^ 2)
    (h0 : variance (Y 0) P = σ_ε ^ 2 / (1 - φ ^ 2)) :
    ∀ n : ℕ, variance (Y n) P = σ_ε ^ 2 / (1 - φ ^ 2) := by
  have hden := (one_sub_sq_pos_of_abs_lt_one hφ).ne'
  intro n
  induction n with
  | zero => exact h0
  | succ n ih =>
    rw [ar1_variance_succ (hY n) (hε n) (hind n) (hrec n), ih, hvε n]
    field_simp [hden]; ring

/-- **AR(1) innovation-variance calibration to the $\{\pm\delta\}$ walk**: when $|\phi| < 1$ and
$\sigma_\varepsilon^2 = (1 - \phi^2) \cdot 4 p (1 - p) \delta^2$, the stationary variance
$\sigma_\varepsilon^2 / (1 - \phi^2)$ equals $\mathrm{Var}(Z) = 4 p (1 - p) \delta^2$. -/
theorem ar1_matched_innovation_variance {φ σ_ε δ : ℝ} (hφ : |φ| < 1) (p : unitInterval)
    (hσ : σ_ε ^ 2 = (1 - φ ^ 2) * (4 * (p : ℝ) * (1 - (p : ℝ)) * δ ^ 2)) :
    σ_ε ^ 2 / (1 - φ ^ 2) = 4 * (p : ℝ) * (1 - (p : ℝ)) * δ ^ 2 ∧
      σ_ε ^ 2 / (1 - φ ^ 2) = variance id (bernoulliMeasure δ (-δ) p) := by
  have hval : σ_ε ^ 2 / (1 - φ ^ 2) = 4 * (p : ℝ) * (1 - (p : ℝ)) * δ ^ 2 := by
    rw [hσ, mul_div_cancel_left₀ _ (one_sub_sq_pos_of_abs_lt_one hφ).ne']
  exact ⟨hval, hval.trans (variance_id_bernoulliMeasure_symm δ p).symm⟩

/-- **Non-vacuity witness on product Gaussian space**: for every $|\phi| < 1$, $\mu \in \mathbb{R}$,
and $\sigma_\varepsilon \ne 0$, a product Gaussian law on $\mathbb{R} \times \mathbb{R}$ realizes a
non-degenerate stationary AR(1) transition with mean $\mu$ and positive variance
$\sigma_\varepsilon^2 / (1 - \phi^2)$. -/
theorem exists_ar1_stationary_step_witness {φ : ℝ} (hφ : |φ| < 1) (μ : ℝ)
    {σ_ε : ℝ} (hσ : σ_ε ≠ 0) :
    ∃ (P₀ : Measure (ℝ × ℝ)) (_ : IsProbabilityMeasure P₀) (Y₀ Y₁ ε₁ : ℝ × ℝ → ℝ),
      MemLp Y₀ 2 P₀ ∧ MemLp ε₁ 2 P₀ ∧ IndepFun Y₀ ε₁ P₀ ∧
        (∫ z, ε₁ z ∂P₀ = 0) ∧ (∫ z, Y₀ z ∂P₀ = μ) ∧ (∫ z, Y₁ z ∂P₀ = μ) ∧
        (∀ z, Y₁ z = (1 - φ) * μ + φ * Y₀ z + ε₁ z) ∧
        variance ε₁ P₀ = σ_ε ^ 2 ∧
        variance Y₀ P₀ = σ_ε ^ 2 / (1 - φ ^ 2) ∧
        variance Y₁ P₀ = σ_ε ^ 2 / (1 - φ ^ 2) ∧
        0 < variance Y₁ P₀ := by
  have hden := one_sub_sq_pos_of_abs_lt_one hφ
  have hσ2 : 0 < σ_ε ^ 2 := sq_pos_of_ne_zero hσ
  let v : ℝ≥0 := ⟨σ_ε ^ 2 / (1 - φ ^ 2), (div_pos hσ2 hden).le⟩
  let vε : ℝ≥0 := ⟨σ_ε ^ 2, hσ2.le⟩
  let P₀ : Measure (ℝ × ℝ) := (gaussianReal μ v).prod (gaussianReal 0 vε)
  let Y₀ : ℝ × ℝ → ℝ := Prod.fst
  let ε₁ : ℝ × ℝ → ℝ := Prod.snd
  let Y₁ : ℝ × ℝ → ℝ := fun z ↦ (1 - φ) * μ + φ * Y₀ z + ε₁ z
  have hfst : MeasurePreserving Y₀ P₀ (gaussianReal μ v) := measurePreserving_fst
  have hsnd : MeasurePreserving ε₁ P₀ (gaussianReal 0 vε) := measurePreserving_snd
  have hY₀_lp : MemLp Y₀ 2 P₀ := (memLp_id_gaussianReal 2).comp_measurePreserving hfst
  have hε₁_lp : MemLp ε₁ 2 P₀ := (memLp_id_gaussianReal 2).comp_measurePreserving hsnd
  have hind : IndepFun Y₀ ε₁ P₀ := indepFun_prod (X := id) (Y := id) measurable_id measurable_id
  have hint_ε : ∫ z, ε₁ z ∂P₀ = 0 := by
    change ∫ z, id (ε₁ z) ∂P₀ = 0
    rw [← integral_map measurable_snd.aemeasurable measurable_id.aestronglyMeasurable, hsnd.map_eq]
    simpa only [id_eq] using integral_id_gaussianReal
  have hint_Y₀ : ∫ z, Y₀ z ∂P₀ = μ := by
    change ∫ z, id (Y₀ z) ∂P₀ = μ
    rw [← integral_map measurable_fst.aemeasurable measurable_id.aestronglyMeasurable, hfst.map_eq]
    simpa only [id_eq] using integral_id_gaussianReal
  have hvar_ε : variance ε₁ P₀ = σ_ε ^ 2 := by
    change variance (fun z ↦ id (ε₁ z)) P₀ = σ_ε ^ 2
    rw [hsnd.variance_fun_comp measurable_id.aemeasurable, variance_id_gaussianReal]; rfl
  have hvar_Y₀ : variance Y₀ P₀ = σ_ε ^ 2 / (1 - φ ^ 2) := by
    change variance (fun z ↦ id (Y₀ z)) P₀ = σ_ε ^ 2 / (1 - φ ^ 2)
    rw [hfst.variance_fun_comp measurable_id.aemeasurable, variance_id_gaussianReal]; rfl
  let Yseq : ℕ → ℝ × ℝ → ℝ := fun | 0 => Y₀ | _ + 1 => Y₁
  let εseq : ℕ → ℝ × ℝ → ℝ := fun _ ↦ ε₁
  have hint_Y₁ : ∫ z, Y₁ z ∂P₀ = μ := by
    have h := ar1_integral_succ (Y := Yseq) (ε := εseq) (φ := φ) (μ := μ) (n := 0)
      (hY₀_lp.integrable one_le_two) (hε₁_lp.integrable one_le_two) hint_ε (fun _ ↦ rfl)
    change ∫ z, Y₁ z ∂P₀ = (1 - φ) * μ + φ * ∫ z, Y₀ z ∂P₀ at h
    rw [h, hint_Y₀]; ring
  have hvar_Y₁ : variance Y₁ P₀ = σ_ε ^ 2 / (1 - φ ^ 2) := by
    have h := ar1_variance_succ (Y := Yseq) (ε := εseq) (φ := φ) (μ := μ) (n := 0)
      hY₀_lp hε₁_lp hind (fun _ ↦ rfl)
    change variance Y₁ P₀ = φ ^ 2 * variance Y₀ P₀ + variance ε₁ P₀ at h
    rw [h, hvar_Y₀, hvar_ε]; field_simp [hden.ne']; ring
  exact ⟨P₀, inferInstance, Y₀, Y₁, ε₁, hY₀_lp, hε₁_lp, hind, hint_ε, hint_Y₀, hint_Y₁,
    fun _ ↦ rfl, hvar_ε, hvar_Y₀, hvar_Y₁, hvar_Y₁ ▸ div_pos hσ2 hden⟩

end AR1Stationarity

end Papers.arxiv_2609_13000
