module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alfredo Alegría, John Gómez, Jorge Mateu,
   Ronny Vallejos, "Effective Sample Size for Functional Spatial Data", arXiv:2601.20812 (v1),
   https://arxiv.org/abs/2601.20812. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Topology.Piecewise

/-!
# Parametric Trace-Covariograms, Sinusoidal Projection, and Variogram Fitting

Formalization of the parametric trace-covariogram models, trace-variogram models, sinusoidal
planar coordinate projection, and least-squares variogram fitting objective from Section 4
(`sec:data`) of:

- Alfredo Alegría, John Gómez, Jorge Mateu, and Ronny Vallejos,
  *Effective Sample Size for Functional Spatial Data*, `arXiv:2601.20812v1` (2026).

## Main declarations (in `Papers.arxiv_2601_20812`)

1. **Parametric trace-covariograms and trace-variograms**:
   - `expTraceCov`, `expTraceVariogram`: exponential trace-covariogram
     $\sigma_{\mathrm{tr}}(h) = \sigma^2 \exp(-h/\alpha)$ and trace-variogram
     $\gamma_{\mathrm{tr}}(h) = \sigma_{\mathrm{tr}}(0) - \sigma_{\mathrm{tr}}(h)$, with zero-lag
     values, $[0, \sigma^2]$ bounds, antitonicity/monotonicity on $[0, \infty)$, and continuity.
   - `sphTraceCov`, `sphTraceVariogram`: compactly supported spherical trace-covariogram and
     trace-variogram, algebraic factorizations on $[0, \alpha]$, $[0, \sigma^2]$ bounds, vanishing
     at $h = \alpha$, antitonicity/monotonicity on $[0, \infty)$, and continuity across
     $h = \alpha$.
   - `gaussTraceCov`, `gaussTraceVariogram`: Gaussian trace-covariogram
     $\sigma_{\mathrm{tr}}(h) = \sigma^2 \exp(-h^2/\alpha^2)$ and trace-variogram, with zero-lag
     values, $[0, \sigma^2]$ bounds, antitonicity/monotonicity on $[0, \infty)$, and continuity.
2. **Sinusoidal planar projection and least-squares variogram fitting**:
   - `sinusoidalProjection`, `dist_sq_sinusoidalProjection`, `dist_sinusoidalProjection`: planar
     projection $(\varphi, \lambda) \mapsto (R \lambda \cos \varphi, R \varphi)$ into
     $\mathbb{R}^2$ and its Euclidean distance identities.
   - `variogramLeastSquaresLoss`, `variogramLeastSquaresLoss_nonneg`,
     `variogramLeastSquaresLoss_eq_zero_iff`: quadratic discrepancy between empirical and
     theoretical trace-variograms over lag distances.

## Source correspondence (`main.tex`, lines 582–600)

- Section 4: `expTraceCov`, `expTraceVariogram`,
  `sphTraceCov`, `sphTraceVariogram`, `gaussTraceCov`, `gaussTraceVariogram`,
  `sinusoidalProjection`, `variogramLeastSquaresLoss`.

## Formalization Notes

- The spherical trace-covariogram `sphTraceCov` follows the exact piecewise definition in
  `main.tex:586-592` (`0 ≤ h ≤ α`, and `0` otherwise including `h < 0`). Consequently, continuity
  and factorization theorems are stated on the lag-distance domain `[0, ∞)` (`Set.Ici 0`,
  `sphTraceCov_continuous`, `sphTraceCov_continuousOn`, `sphTraceVariogram_continuous`,
  `sphTraceVariogram_continuousOn`), `[0, α]`, and across the range threshold `h = α`
  (`sphTraceCov_continuousAt_range`).
-/

public section

namespace Papers.arxiv_2601_20812

/-! ### 1. Parametric Trace-Covariogram and Trace-Variogram Models -/

section ParametricModels

/-- Exponential trace-covariogram $\sigma_{\mathrm{tr}}(h) = \sigma^2 \exp(-h/\alpha)$ with sill
`sigmaSq`, range parameter `alpha`, and lag distance `h`. -/
noncomputable def expTraceCov (sigmaSq alpha h : ℝ) : ℝ :=
  sigmaSq * Real.exp (-h / alpha)

lemma expTraceCov_def (sigmaSq alpha h : ℝ) :
    expTraceCov sigmaSq alpha h = sigmaSq * Real.exp (-h / alpha) := by rfl

@[grind =]
lemma expTraceCov_apply (sigmaSq alpha h : ℝ) :
    expTraceCov sigmaSq alpha h = sigmaSq * Real.exp (-h / alpha) := by rfl

/-- At lag zero, the exponential trace-covariogram equals the sill `sigmaSq`. -/
@[simp]
theorem expTraceCov_zero (sigmaSq alpha : ℝ) :
    expTraceCov sigmaSq alpha 0 = sigmaSq := by
  rw [expTraceCov_apply]
  simp

/-- Nonnegativity of the exponential trace-covariogram for `0 ≤ sigmaSq`. -/
theorem expTraceCov_nonneg {sigmaSq alpha : ℝ} (hσ : 0 ≤ sigmaSq) (h : ℝ) :
    0 ≤ expTraceCov sigmaSq alpha h :=
  mul_nonneg hσ (Real.exp_pos _).le

/-- Upper bound `expTraceCov sigmaSq alpha h ≤ sigmaSq` for nonnegative lags when `0 ≤ sigmaSq`
and `0 < alpha`. -/
theorem expTraceCov_le {sigmaSq alpha h : ℝ} (hσ : 0 ≤ sigmaSq) (hα : 0 < alpha) (hh : 0 ≤ h) :
    expTraceCov sigmaSq alpha h ≤ sigmaSq := by
  rw [expTraceCov_apply]
  have harg : -h / alpha ≤ 0 := div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hh) hα.le
  exact mul_le_of_le_one_right hσ (Real.exp_le_one_iff.mpr harg)

/-- The exponential trace-covariogram is antitone on `[0, ∞)` when `0 ≤ sigmaSq` and
`0 < alpha`. -/
theorem expTraceCov_antitoneOn {sigmaSq alpha : ℝ} (hσ : 0 ≤ sigmaSq) (hα : 0 < alpha) :
    AntitoneOn (expTraceCov sigmaSq alpha) (Set.Ici 0) := by
  intro h₁ _ h₂ _ hle
  simp only [expTraceCov_apply]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hσ
  rw [neg_div, neg_div, neg_le_neg_iff]
  exact div_le_div_of_nonneg_right hle hα.le

/-- Continuity of the exponential trace-covariogram in the lag distance `h`. -/
theorem expTraceCov_continuous (sigmaSq alpha : ℝ) :
    Continuous (expTraceCov sigmaSq alpha) := by
  change Continuous fun h : ℝ ↦ sigmaSq * Real.exp (-h / alpha)
  fun_prop

/-- Continuity of the exponential trace-covariogram on `[0, ∞)`. -/
theorem expTraceCov_continuousOn (sigmaSq alpha : ℝ) :
    ContinuousOn (expTraceCov sigmaSq alpha) (Set.Ici 0) :=
  (expTraceCov_continuous sigmaSq alpha).continuousOn

/-- Exponential trace-variogram $\gamma_{\mathrm{tr}}(h) = \sigma_{\mathrm{tr}}(0) -
\sigma_{\mathrm{tr}}(h) = \sigma^2 (1 - \exp(-h/\alpha))$. -/
noncomputable def expTraceVariogram (sigmaSq alpha h : ℝ) : ℝ :=
  sigmaSq - expTraceCov sigmaSq alpha h

lemma expTraceVariogram_def (sigmaSq alpha h : ℝ) :
    expTraceVariogram sigmaSq alpha h = sigmaSq - expTraceCov sigmaSq alpha h := by rfl

@[grind =]
lemma expTraceVariogram_apply (sigmaSq alpha h : ℝ) :
    expTraceVariogram sigmaSq alpha h = sigmaSq - expTraceCov sigmaSq alpha h := by rfl

/-- At lag zero, the exponential trace-variogram vanishes. -/
@[simp]
theorem expTraceVariogram_zero (sigmaSq alpha : ℝ) :
    expTraceVariogram sigmaSq alpha 0 = 0 := by
  rw [expTraceVariogram_apply, expTraceCov_zero, sub_self]

/-- Relation $\gamma_{\mathrm{tr}}(h) = \sigma_{\mathrm{tr}}(0) - \sigma_{\mathrm{tr}}(h)$ for the
exponential model. -/
theorem expTraceVariogram_eq_cov_zero_sub (sigmaSq alpha h : ℝ) :
    expTraceVariogram sigmaSq alpha h =
      expTraceCov sigmaSq alpha 0 - expTraceCov sigmaSq alpha h := by
  rw [expTraceVariogram_apply, expTraceCov_zero]

/-- Nonnegativity of the exponential trace-variogram on `[0, ∞)` when `0 ≤ sigmaSq` and
`0 < alpha`. -/
theorem expTraceVariogram_nonneg {sigmaSq alpha h : ℝ} (hσ : 0 ≤ sigmaSq) (hα : 0 < alpha)
    (hh : 0 ≤ h) : 0 ≤ expTraceVariogram sigmaSq alpha h :=
  sub_nonneg.mpr (expTraceCov_le hσ hα hh)

/-- Upper bound `expTraceVariogram sigmaSq alpha h ≤ sigmaSq` when `0 ≤ sigmaSq`. -/
theorem expTraceVariogram_le {sigmaSq alpha : ℝ} (hσ : 0 ≤ sigmaSq) (h : ℝ) :
    expTraceVariogram sigmaSq alpha h ≤ sigmaSq :=
  sub_le_self sigmaSq (expTraceCov_nonneg hσ h)

/-- The exponential trace-variogram is monotone on `[0, ∞)` when `0 ≤ sigmaSq` and
`0 < alpha`. -/
theorem expTraceVariogram_monotoneOn {sigmaSq alpha : ℝ} (hσ : 0 ≤ sigmaSq) (hα : 0 < alpha) :
    MonotoneOn (expTraceVariogram sigmaSq alpha) (Set.Ici 0) := by
  intro h₁ hh₁ h₂ hh₂ hle
  exact sub_le_sub_left ((expTraceCov_antitoneOn hσ hα) hh₁ hh₂ hle) sigmaSq

/-- Continuity of the exponential trace-variogram in the lag distance `h`. -/
theorem expTraceVariogram_continuous (sigmaSq alpha : ℝ) :
    Continuous (expTraceVariogram sigmaSq alpha) :=
  continuous_const.sub (expTraceCov_continuous sigmaSq alpha)

/-- Continuity of the exponential trace-variogram on `[0, ∞)`. -/
theorem expTraceVariogram_continuousOn (sigmaSq alpha : ℝ) :
    ContinuousOn (expTraceVariogram sigmaSq alpha) (Set.Ici 0) :=
  (expTraceVariogram_continuous sigmaSq alpha).continuousOn

/-- Spherical trace-covariogram with sill `sigmaSq` and range `alpha`, given by
$\sigma^2 [1 - \frac{3}{2}(h/\alpha) + \frac{1}{2}(h/\alpha)^3]$ for $0 \le h \le \alpha$ and $0$
otherwise. -/
noncomputable def sphTraceCov (sigmaSq alpha h : ℝ) : ℝ :=
  if 0 ≤ h ∧ h ≤ alpha then
    sigmaSq * (1 - (3 / 2 : ℝ) * (h / alpha) + (1 / 2 : ℝ) * (h / alpha) ^ 3)
  else 0

lemma sphTraceCov_def (sigmaSq alpha h : ℝ) :
    sphTraceCov sigmaSq alpha h =
      if 0 ≤ h ∧ h ≤ alpha then
        sigmaSq * (1 - (3 / 2 : ℝ) * (h / alpha) + (1 / 2 : ℝ) * (h / alpha) ^ 3)
      else 0 := by rfl

@[grind =]
lemma sphTraceCov_apply (sigmaSq alpha h : ℝ) :
    sphTraceCov sigmaSq alpha h =
      if 0 ≤ h ∧ h ≤ alpha then
        sigmaSq * (1 - (3 / 2 : ℝ) * (h / alpha) + (1 / 2 : ℝ) * (h / alpha) ^ 3)
      else 0 := by rfl

private lemma sphPoly_eq_factor (u : ℝ) :
    1 - (3 / 2 : ℝ) * u + (1 / 2 : ℝ) * u ^ 3 = (1 / 2 : ℝ) * (1 - u) ^ 2 * (2 + u) := by
  ring

private lemma one_sub_sphPoly_eq_factor (u : ℝ) :
    1 - (1 - (3 / 2 : ℝ) * u + (1 / 2 : ℝ) * u ^ 3) = (1 / 2 : ℝ) * u * (3 - u ^ 2) := by
  ring

private lemma sphPoly_sub_sphPoly (u₁ u₂ : ℝ) :
    (1 - (3 / 2 : ℝ) * u₁ + (1 / 2 : ℝ) * u₁ ^ 3) -
      (1 - (3 / 2 : ℝ) * u₂ + (1 / 2 : ℝ) * u₂ ^ 3) =
      (1 / 2 : ℝ) * (u₂ - u₁) * ((1 - u₁ ^ 2) + (1 - u₁ * u₂) + (1 - u₂ ^ 2)) := by
  ring

/-- At lag zero, the spherical trace-covariogram equals the sill `sigmaSq` whenever `0 ≤ alpha`. -/
@[simp]
theorem sphTraceCov_zero {sigmaSq alpha : ℝ} (hα : 0 ≤ alpha) :
    sphTraceCov sigmaSq alpha 0 = sigmaSq := by
  rw [sphTraceCov_apply]
  split_ifs with h
  · simp
  · exact absurd ⟨le_rfl, hα⟩ h

/-- For negative arguments `h < 0`, the spherical trace-covariogram vanishes identically. -/
theorem sphTraceCov_of_lt {sigmaSq alpha h : ℝ} (hlt : h < 0) :
    sphTraceCov sigmaSq alpha h = 0 := by
  rw [sphTraceCov_apply]
  split_ifs with hcond
  · exact absurd hcond.1 (not_le.mpr hlt)
  · rfl

/-- Beyond the range `alpha`, the spherical trace-covariogram vanishes identically. -/
theorem sphTraceCov_of_gt {sigmaSq alpha h : ℝ} (hgt : alpha < h) :
    sphTraceCov sigmaSq alpha h = 0 := by
  rw [sphTraceCov_apply]
  split_ifs with hcond
  · exact absurd hcond.2 (not_le.mpr hgt)
  · rfl

/-- At the range threshold `h = alpha` (with `alpha ≠ 0`), the spherical trace-covariogram
vanishes. -/
theorem sphTraceCov_self {sigmaSq alpha : ℝ} (hα : alpha ≠ 0) :
    sphTraceCov sigmaSq alpha alpha = 0 := by
  rw [sphTraceCov_apply]
  split_ifs
  · rw [div_self hα]
    ring
  · rfl

/-- Factored algebraic form of the spherical trace-covariogram on `0 ≤ h ≤ alpha`. -/
theorem sphTraceCov_eq_factor_of_le {sigmaSq alpha h : ℝ} (hh : 0 ≤ h) (hle : h ≤ alpha) :
    sphTraceCov sigmaSq alpha h =
      sigmaSq * ((1 / 2 : ℝ) * (1 - h / alpha) ^ 2 * (2 + h / alpha)) := by
  rw [sphTraceCov_apply]
  split_ifs with hcond
  · rw [sphPoly_eq_factor]
  · exact absurd ⟨hh, hle⟩ hcond

/-- Mid-range benchmark evaluation of the spherical trace-covariogram at `h = alpha / 2` for
`0 < alpha`. -/
theorem sphTraceCov_half_range {sigmaSq alpha : ℝ} (hα : 0 < alpha) :
    sphTraceCov sigmaSq alpha (alpha / 2) = (5 / 16 : ℝ) * sigmaSq := by
  have hh : 0 ≤ alpha / 2 := by positivity
  have hle : alpha / 2 ≤ alpha := by linarith
  have hdiv : (alpha / 2) / alpha = (1 / 2 : ℝ) := by field_simp
  rw [sphTraceCov_eq_factor_of_le hh hle, hdiv]
  ring

/-- Nonnegativity of the spherical trace-covariogram on `[0, ∞)` when `0 ≤ sigmaSq` and
`0 < alpha`. -/
theorem sphTraceCov_nonneg {sigmaSq alpha h : ℝ} (hσ : 0 ≤ sigmaSq) (hα : 0 < alpha)
    (hh : 0 ≤ h) : 0 ≤ sphTraceCov sigmaSq alpha h := by
  by_cases hle : h ≤ alpha
  · rw [sphTraceCov_eq_factor_of_le hh hle]
    have hu : 0 ≤ h / alpha := div_nonneg hh hα.le
    have h2u : 0 ≤ 2 + h / alpha := by linarith
    exact mul_nonneg hσ (mul_nonneg (mul_nonneg (by positivity) (sq_nonneg _)) h2u)
  · rw [sphTraceCov_of_gt (not_le.mp hle)]

/-- Upper bound `sphTraceCov sigmaSq alpha h ≤ sigmaSq` on `[0, ∞)` when `0 ≤ sigmaSq` and
`0 < alpha`. -/
theorem sphTraceCov_le {sigmaSq alpha h : ℝ} (hσ : 0 ≤ sigmaSq) (hα : 0 < alpha)
    (hh : 0 ≤ h) : sphTraceCov sigmaSq alpha h ≤ sigmaSq := by
  by_cases hle : h ≤ alpha
  · rw [sphTraceCov_apply]
    split_ifs with hcond
    · rw [← sub_nonneg]
      have hdiff :
          sigmaSq -
              sigmaSq * (1 - (3 / 2 : ℝ) * (h / alpha) + (1 / 2 : ℝ) * (h / alpha) ^ 3) =
            sigmaSq * ((1 / 2 : ℝ) * (h / alpha) * (3 - (h / alpha) ^ 2)) := by
        rw [← mul_one_sub, one_sub_sphPoly_eq_factor]
      rw [hdiff]
      have hu0 : 0 ≤ h / alpha := div_nonneg hh hα.le
      have hu1 : h / alpha ≤ 1 := (div_le_one hα).mpr hle
      have h3u : 0 ≤ 3 - (h / alpha) ^ 2 := by nlinarith
      exact mul_nonneg hσ (mul_nonneg (mul_nonneg (by positivity) hu0) h3u)
    · exact absurd ⟨hh, hle⟩ hcond
  · rw [sphTraceCov_of_gt (not_le.mp hle)]
    exact hσ

/-- The spherical trace-covariogram is antitone on `[0, ∞)` when `0 ≤ sigmaSq` and
`0 < alpha`. -/
theorem sphTraceCov_antitoneOn {sigmaSq alpha : ℝ} (hσ : 0 ≤ sigmaSq) (hα : 0 < alpha) :
    AntitoneOn (sphTraceCov sigmaSq alpha) (Set.Ici 0) := by
  intro h₁ hh₁ h₂ hh₂ hle
  by_cases h2α : h₂ ≤ alpha
  · have h1α : h₁ ≤ alpha := le_trans hle h2α
    rw [sphTraceCov_apply, sphTraceCov_apply]
    split_ifs with hcond2 hcond1
    · rw [← sub_nonneg, ← mul_sub, sphPoly_sub_sphPoly]
      have hu10 : 0 ≤ h₁ / alpha := div_nonneg hh₁ hα.le
      have hu11 : h₁ / alpha ≤ 1 := (div_le_one hα).mpr h1α
      have hu21 : h₂ / alpha ≤ 1 := (div_le_one hα).mpr h2α
      have hudiff : 0 ≤ h₂ / alpha - h₁ / alpha :=
        sub_nonneg.mpr (div_le_div_of_nonneg_right hle hα.le)
      have hquad :
          0 ≤ (1 - (h₁ / alpha) ^ 2) + (1 - (h₁ / alpha) * (h₂ / alpha)) +
            (1 - (h₂ / alpha) ^ 2) := by
        nlinarith
      exact mul_nonneg hσ (mul_nonneg (mul_nonneg (by positivity) hudiff) hquad)
    · exact absurd ⟨hh₁, h1α⟩ hcond1
    · exact absurd ⟨hh₂, h2α⟩ hcond2
    · exact absurd ⟨hh₂, h2α⟩ hcond2
  · rw [sphTraceCov_of_gt (not_le.mp h2α)]
    exact sphTraceCov_nonneg hσ hα hh₁

private lemma sphTraceCov_unconstrained_continuous {sigmaSq alpha : ℝ} (hα : alpha ≠ 0) :
    Continuous (fun h : ℝ ↦
      if h ≤ alpha then
        sigmaSq * (1 - (3 / 2 : ℝ) * (h / alpha) + (1 / 2 : ℝ) * (h / alpha) ^ 3)
      else 0) := by
  refine continuous_if_le continuous_id continuous_const ?_ continuous_const.continuousOn ?_
  · exact (by fun_prop : Continuous fun h : ℝ ↦
      sigmaSq * (1 - (3 / 2 : ℝ) * (h / alpha) + (1 / 2 : ℝ) * (h / alpha) ^ 3)).continuousOn
  · intro h hh
    subst hh
    rw [div_self hα]
    ring

/-- Continuity of the spherical trace-covariogram on `[0, ∞)` when `0 < alpha`. -/
theorem sphTraceCov_continuousOn {sigmaSq alpha : ℝ} (hα : 0 < alpha) :
    ContinuousOn (sphTraceCov sigmaSq alpha) (Set.Ici 0) := by
  have hcont :
      ContinuousOn
        (fun h : ℝ ↦
          if h ≤ alpha then
            sigmaSq * (1 - (3 / 2 : ℝ) * (h / alpha) + (1 / 2 : ℝ) * (h / alpha) ^ 3)
          else 0)
        (Set.Ici 0) :=
    (sphTraceCov_unconstrained_continuous hα.ne').continuousOn
  refine hcont.congr fun h hh ↦ ?_
  rw [sphTraceCov_apply]
  dsimp only
  split_ifs with h1 h2 h2
  · rfl
  · exact absurd h1.2 h2
  · exact absurd ⟨hh, h2⟩ h1
  · rfl

/-- Continuity of the spherical trace-covariogram on the lag-distance domain `[0, ∞)` (including at
the range threshold `h = alpha`) whenever `alpha ≠ 0`. -/
theorem sphTraceCov_continuous {sigmaSq alpha : ℝ} (hα : alpha ≠ 0) :
    Continuous (fun h : Set.Ici (0 : ℝ) ↦ sphTraceCov sigmaSq alpha h) := by
  rcases lt_or_gt_of_ne hα with hneg | hpos
  · have hzero : (fun h : Set.Ici (0 : ℝ) ↦ sphTraceCov sigmaSq alpha h) = fun _ ↦ 0 := by
      ext h
      exact sphTraceCov_of_gt (lt_of_lt_of_le hneg h.2)
    rw [hzero]
    exact continuous_const
  · exact continuousOn_iff_continuous_domRestrict.mp (sphTraceCov_continuousOn hpos)

/-- Continuity of the spherical trace-covariogram at the range threshold `h = alpha` when
`alpha ≠ 0`. -/
theorem sphTraceCov_continuousAt_range {sigmaSq alpha : ℝ} (hα : alpha ≠ 0) :
    ContinuousAt (sphTraceCov sigmaSq alpha) alpha := by
  rcases lt_or_gt_of_ne hα with hneg | hpos
  · refine (continuousAt_const (y := (0 : ℝ))).congr ?_
    filter_upwards [Iio_mem_nhds hneg] with h hh
    exact (sphTraceCov_of_lt hh).symm
  · exact (sphTraceCov_continuousOn hpos).continuousAt (Ici_mem_nhds hpos)

/-- Spherical trace-variogram $\gamma_{\mathrm{tr}}(h) = \sigma_{\mathrm{tr}}(0) -
\sigma_{\mathrm{tr}}(h)$. -/
noncomputable def sphTraceVariogram (sigmaSq alpha h : ℝ) : ℝ :=
  sigmaSq - sphTraceCov sigmaSq alpha h

lemma sphTraceVariogram_def (sigmaSq alpha h : ℝ) :
    sphTraceVariogram sigmaSq alpha h = sigmaSq - sphTraceCov sigmaSq alpha h := by rfl

@[grind =]
lemma sphTraceVariogram_apply (sigmaSq alpha h : ℝ) :
    sphTraceVariogram sigmaSq alpha h = sigmaSq - sphTraceCov sigmaSq alpha h := by rfl

/-- At lag zero, the spherical trace-variogram vanishes whenever `0 ≤ alpha`. -/
@[simp]
theorem sphTraceVariogram_zero {sigmaSq alpha : ℝ} (hα : 0 ≤ alpha) :
    sphTraceVariogram sigmaSq alpha 0 = 0 := by
  rw [sphTraceVariogram_apply, sphTraceCov_zero hα, sub_self]

/-- Relation $\gamma_{\mathrm{tr}}(h) = \sigma_{\mathrm{tr}}(0) - \sigma_{\mathrm{tr}}(h)$ for the
spherical model when `0 ≤ alpha`. -/
theorem sphTraceVariogram_eq_cov_zero_sub {sigmaSq alpha : ℝ} (hα : 0 ≤ alpha) (h : ℝ) :
    sphTraceVariogram sigmaSq alpha h =
      sphTraceCov sigmaSq alpha 0 - sphTraceCov sigmaSq alpha h := by
  rw [sphTraceVariogram_apply, sphTraceCov_zero hα]

/-- Factored algebraic form of the spherical trace-variogram on `0 ≤ h ≤ alpha`. -/
theorem sphTraceVariogram_eq_factor_of_le {sigmaSq alpha h : ℝ} (hh : 0 ≤ h) (hle : h ≤ alpha) :
    sphTraceVariogram sigmaSq alpha h =
      sigmaSq * ((1 / 2 : ℝ) * (h / alpha) * (3 - (h / alpha) ^ 2)) := by
  rw [sphTraceVariogram_apply, sphTraceCov_apply]
  split_ifs with hcond
  · rw [← mul_one_sub, one_sub_sphPoly_eq_factor]
  · exact absurd ⟨hh, hle⟩ hcond

/-- For negative arguments `h < 0`, the spherical trace-variogram equals the sill `sigmaSq`. -/
theorem sphTraceVariogram_of_lt {sigmaSq alpha h : ℝ} (hlt : h < 0) :
    sphTraceVariogram sigmaSq alpha h = sigmaSq := by
  rw [sphTraceVariogram_apply, sphTraceCov_of_lt hlt, sub_zero]

/-- Beyond the range `alpha`, the spherical trace-variogram equals the sill `sigmaSq`. -/
theorem sphTraceVariogram_of_gt {sigmaSq alpha h : ℝ} (hgt : alpha < h) :
    sphTraceVariogram sigmaSq alpha h = sigmaSq := by
  rw [sphTraceVariogram_apply, sphTraceCov_of_gt hgt, sub_zero]

/-- At the range threshold `h = alpha` (with `alpha ≠ 0`), the spherical trace-variogram equals
`sigmaSq`. -/
theorem sphTraceVariogram_self {sigmaSq alpha : ℝ} (hα : alpha ≠ 0) :
    sphTraceVariogram sigmaSq alpha alpha = sigmaSq := by
  rw [sphTraceVariogram_apply, sphTraceCov_self hα, sub_zero]

/-- Nonnegativity of the spherical trace-variogram on `[0, ∞)` when `0 ≤ sigmaSq` and
`0 < alpha`. -/
theorem sphTraceVariogram_nonneg {sigmaSq alpha h : ℝ} (hσ : 0 ≤ sigmaSq) (hα : 0 < alpha)
    (hh : 0 ≤ h) : 0 ≤ sphTraceVariogram sigmaSq alpha h :=
  sub_nonneg.mpr (sphTraceCov_le hσ hα hh)

/-- Upper bound `sphTraceVariogram sigmaSq alpha h ≤ sigmaSq` on `[0, ∞)` when `0 ≤ sigmaSq` and
`0 < alpha`. -/
theorem sphTraceVariogram_le {sigmaSq alpha h : ℝ} (hσ : 0 ≤ sigmaSq) (hα : 0 < alpha)
    (hh : 0 ≤ h) : sphTraceVariogram sigmaSq alpha h ≤ sigmaSq :=
  sub_le_self sigmaSq (sphTraceCov_nonneg hσ hα hh)

/-- The spherical trace-variogram is monotone on `[0, ∞)` when `0 ≤ sigmaSq` and
`0 < alpha`. -/
theorem sphTraceVariogram_monotoneOn {sigmaSq alpha : ℝ} (hσ : 0 ≤ sigmaSq) (hα : 0 < alpha) :
    MonotoneOn (sphTraceVariogram sigmaSq alpha) (Set.Ici 0) := by
  intro h₁ hh₁ h₂ hh₂ hle
  exact sub_le_sub_left ((sphTraceCov_antitoneOn hσ hα) hh₁ hh₂ hle) sigmaSq

/-- Continuity of the spherical trace-variogram on the lag-distance domain `[0, ∞)` whenever
`alpha ≠ 0`. -/
theorem sphTraceVariogram_continuous {sigmaSq alpha : ℝ} (hα : alpha ≠ 0) :
    Continuous (fun h : Set.Ici (0 : ℝ) ↦ sphTraceVariogram sigmaSq alpha h) :=
  continuous_const.sub (sphTraceCov_continuous hα)

/-- Continuity of the spherical trace-variogram at `h = alpha` when `alpha ≠ 0`. -/
theorem sphTraceVariogram_continuousAt_range {sigmaSq alpha : ℝ} (hα : alpha ≠ 0) :
    ContinuousAt (sphTraceVariogram sigmaSq alpha) alpha :=
  continuousAt_const.sub (sphTraceCov_continuousAt_range hα)

/-- Continuity of the spherical trace-variogram on `[0, ∞)` when `0 < alpha`. -/
theorem sphTraceVariogram_continuousOn {sigmaSq alpha : ℝ} (hα : 0 < alpha) :
    ContinuousOn (sphTraceVariogram sigmaSq alpha) (Set.Ici 0) :=
  continuousOn_const.sub (sphTraceCov_continuousOn hα)

/-- Gaussian trace-covariogram $\sigma_{\mathrm{tr}}(h) = \sigma^2 \exp(-h^2/\alpha^2)$ with sill
`sigmaSq`, range parameter `alpha`, and lag distance `h`. -/
noncomputable def gaussTraceCov (sigmaSq alpha h : ℝ) : ℝ :=
  sigmaSq * Real.exp (-(h ^ 2) / (alpha ^ 2))

lemma gaussTraceCov_def (sigmaSq alpha h : ℝ) :
    gaussTraceCov sigmaSq alpha h = sigmaSq * Real.exp (-(h ^ 2) / (alpha ^ 2)) := by rfl

@[grind =]
lemma gaussTraceCov_apply (sigmaSq alpha h : ℝ) :
    gaussTraceCov sigmaSq alpha h = sigmaSq * Real.exp (-(h ^ 2) / (alpha ^ 2)) := by rfl

/-- At lag zero, the Gaussian trace-covariogram equals the sill `sigmaSq`. -/
@[simp]
theorem gaussTraceCov_zero (sigmaSq alpha : ℝ) :
    gaussTraceCov sigmaSq alpha 0 = sigmaSq := by
  rw [gaussTraceCov_apply]
  simp

/-- Nonnegativity of the Gaussian trace-covariogram for `0 ≤ sigmaSq`. -/
theorem gaussTraceCov_nonneg {sigmaSq alpha : ℝ} (hσ : 0 ≤ sigmaSq) (h : ℝ) :
    0 ≤ gaussTraceCov sigmaSq alpha h :=
  mul_nonneg hσ (Real.exp_pos _).le

/-- Upper bound `gaussTraceCov sigmaSq alpha h ≤ sigmaSq` when `0 ≤ sigmaSq`. -/
theorem gaussTraceCov_le {sigmaSq alpha : ℝ} (hσ : 0 ≤ sigmaSq) (h : ℝ) :
    gaussTraceCov sigmaSq alpha h ≤ sigmaSq := by
  rw [gaussTraceCov_apply]
  have harg : -(h ^ 2) / (alpha ^ 2) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg h)) (sq_nonneg alpha)
  exact mul_le_of_le_one_right hσ (Real.exp_le_one_iff.mpr harg)

/-- The Gaussian trace-covariogram is antitone on `[0, ∞)` when `0 ≤ sigmaSq`. -/
theorem gaussTraceCov_antitoneOn {sigmaSq alpha : ℝ} (hσ : 0 ≤ sigmaSq) :
    AntitoneOn (gaussTraceCov sigmaSq alpha) (Set.Ici 0) := by
  intro h₁ hh₁ h₂ _ hle
  simp only [gaussTraceCov_apply]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hσ
  rw [neg_div, neg_div, neg_le_neg_iff]
  exact div_le_div_of_nonneg_right (pow_le_pow_left₀ hh₁ hle 2) (sq_nonneg alpha)

/-- Continuity of the Gaussian trace-covariogram in the lag distance `h`. -/
theorem gaussTraceCov_continuous (sigmaSq alpha : ℝ) :
    Continuous (gaussTraceCov sigmaSq alpha) := by
  change Continuous fun h : ℝ ↦ sigmaSq * Real.exp (-(h ^ 2) / (alpha ^ 2))
  fun_prop

/-- Continuity of the Gaussian trace-covariogram on `[0, ∞)`. -/
theorem gaussTraceCov_continuousOn (sigmaSq alpha : ℝ) :
    ContinuousOn (gaussTraceCov sigmaSq alpha) (Set.Ici 0) :=
  (gaussTraceCov_continuous sigmaSq alpha).continuousOn

/-- Gaussian trace-variogram $\gamma_{\mathrm{tr}}(h) = \sigma_{\mathrm{tr}}(0) -
\sigma_{\mathrm{tr}}(h) = \sigma^2 (1 - \exp(-h^2/\alpha^2))$. -/
noncomputable def gaussTraceVariogram (sigmaSq alpha h : ℝ) : ℝ :=
  sigmaSq - gaussTraceCov sigmaSq alpha h

lemma gaussTraceVariogram_def (sigmaSq alpha h : ℝ) :
    gaussTraceVariogram sigmaSq alpha h = sigmaSq - gaussTraceCov sigmaSq alpha h := by rfl

@[grind =]
lemma gaussTraceVariogram_apply (sigmaSq alpha h : ℝ) :
    gaussTraceVariogram sigmaSq alpha h = sigmaSq - gaussTraceCov sigmaSq alpha h := by rfl

/-- At lag zero, the Gaussian trace-variogram vanishes. -/
@[simp]
theorem gaussTraceVariogram_zero (sigmaSq alpha : ℝ) :
    gaussTraceVariogram sigmaSq alpha 0 = 0 := by
  rw [gaussTraceVariogram_apply, gaussTraceCov_zero, sub_self]

/-- Relation $\gamma_{\mathrm{tr}}(h) = \sigma_{\mathrm{tr}}(0) - \sigma_{\mathrm{tr}}(h)$ for the
Gaussian model. -/
theorem gaussTraceVariogram_eq_cov_zero_sub (sigmaSq alpha h : ℝ) :
    gaussTraceVariogram sigmaSq alpha h =
      gaussTraceCov sigmaSq alpha 0 - gaussTraceCov sigmaSq alpha h := by
  rw [gaussTraceVariogram_apply, gaussTraceCov_zero]

/-- Nonnegativity of the Gaussian trace-variogram when `0 ≤ sigmaSq`. -/
theorem gaussTraceVariogram_nonneg {sigmaSq alpha : ℝ} (hσ : 0 ≤ sigmaSq) (h : ℝ) :
    0 ≤ gaussTraceVariogram sigmaSq alpha h :=
  sub_nonneg.mpr (gaussTraceCov_le hσ h)

/-- Upper bound `gaussTraceVariogram sigmaSq alpha h ≤ sigmaSq` when `0 ≤ sigmaSq`. -/
theorem gaussTraceVariogram_le {sigmaSq alpha : ℝ} (hσ : 0 ≤ sigmaSq) (h : ℝ) :
    gaussTraceVariogram sigmaSq alpha h ≤ sigmaSq :=
  sub_le_self sigmaSq (gaussTraceCov_nonneg hσ h)

/-- The Gaussian trace-variogram is monotone on `[0, ∞)` when `0 ≤ sigmaSq`. -/
theorem gaussTraceVariogram_monotoneOn {sigmaSq alpha : ℝ} (hσ : 0 ≤ sigmaSq) :
    MonotoneOn (gaussTraceVariogram sigmaSq alpha) (Set.Ici 0) := by
  intro h₁ hh₁ h₂ hh₂ hle
  exact sub_le_sub_left ((gaussTraceCov_antitoneOn hσ) hh₁ hh₂ hle) sigmaSq

/-- Continuity of the Gaussian trace-variogram in the lag distance `h`. -/
theorem gaussTraceVariogram_continuous (sigmaSq alpha : ℝ) :
    Continuous (gaussTraceVariogram sigmaSq alpha) :=
  continuous_const.sub (gaussTraceCov_continuous sigmaSq alpha)

/-- Continuity of the Gaussian trace-variogram on `[0, ∞)`. -/
theorem gaussTraceVariogram_continuousOn (sigmaSq alpha : ℝ) :
    ContinuousOn (gaussTraceVariogram sigmaSq alpha) (Set.Ici 0) :=
  (gaussTraceVariogram_continuous sigmaSq alpha).continuousOn

end ParametricModels

/-! ### 2. Sinusoidal Planar Projection and Least-Squares Variogram Fitting -/

section SinusoidalAndLeastSquares

/-- Sinusoidal planar projection mapping geographical coordinates `(lat, lon)` (in radians) on a
sphere of radius `radius` to planar Euclidean coordinates
$(R \cdot \mathrm{lon} \cdot \cos(\mathrm{lat}), R \cdot \mathrm{lat}) \in \mathbb{R}^2$. -/
noncomputable def sinusoidalProjection (radius lat lon : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![radius * lon * Real.cos lat, radius * lat]

lemma sinusoidalProjection_def (radius lat lon : ℝ) :
    sinusoidalProjection radius lat lon =
      WithLp.toLp 2 ![radius * lon * Real.cos lat, radius * lat] := by rfl

@[grind =]
lemma sinusoidalProjection_apply_zero (radius lat lon : ℝ) :
    sinusoidalProjection radius lat lon 0 = radius * lon * Real.cos lat := by rfl

@[grind =]
lemma sinusoidalProjection_apply_one (radius lat lon : ℝ) :
    sinusoidalProjection radius lat lon 1 = radius * lat := by rfl

/-- Along the equator `lat = 0`, the sinusoidal projection maps `(0, lon)` to
`(radius * lon, 0)`. -/
@[simp]
theorem sinusoidalProjection_equator (radius lon : ℝ) :
    sinusoidalProjection radius 0 lon = WithLp.toLp 2 ![radius * lon, 0] := by
  simp [sinusoidalProjection_def]

/-- Squared planar Euclidean distance between two sinusoidal-projected geographical points. -/
theorem dist_sq_sinusoidalProjection (radius lat₁ lon₁ lat₂ lon₂ : ℝ) :
    dist (sinusoidalProjection radius lat₁ lon₁) (sinusoidalProjection radius lat₂ lon₂) ^ 2 =
      radius ^ 2 * ((lon₁ * Real.cos lat₁ - lon₂ * Real.cos lat₂) ^ 2 + (lat₁ - lat₂) ^ 2) := by
  rw [PiLp.dist_sq_eq_of_L2, Fin.sum_univ_two]
  simp only [sinusoidalProjection_apply_zero, sinusoidalProjection_apply_one, Real.dist_eq, sq_abs]
  ring

/-- Planar Euclidean distance between two sinusoidal-projected geographical points. -/
theorem dist_sinusoidalProjection (radius lat₁ lon₁ lat₂ lon₂ : ℝ) :
    dist (sinusoidalProjection radius lat₁ lon₁) (sinusoidalProjection radius lat₂ lon₂) =
      Real.sqrt
        ((radius * lon₁ * Real.cos lat₁ - radius * lon₂ * Real.cos lat₂) ^ 2 +
          (radius * lat₁ - radius * lat₂) ^ 2) := by
  rw [← Real.sqrt_sq dist_nonneg, dist_sq_sinusoidalProjection]
  congr 1
  ring

/-- Scaled planar Euclidean distance formula under `0 ≤ radius`. -/
theorem dist_sinusoidalProjection_of_nonneg {radius : ℝ} (hr : 0 ≤ radius)
    (lat₁ lon₁ lat₂ lon₂ : ℝ) :
    dist (sinusoidalProjection radius lat₁ lon₁) (sinusoidalProjection radius lat₂ lon₂) =
      radius *
        Real.sqrt ((lon₁ * Real.cos lat₁ - lon₂ * Real.cos lat₂) ^ 2 + (lat₁ - lat₂) ^ 2) := by
  rw [← Real.sqrt_sq dist_nonneg, dist_sq_sinusoidalProjection, Real.sqrt_mul (sq_nonneg _),
    Real.sqrt_sq hr]

/-- Along a parallel of constant latitude, planar distance reduces to
`|radius| * |Real.cos lat| * |lon₁ - lon₂|`. -/
theorem dist_sinusoidalProjection_same_lat (radius lat lon₁ lon₂ : ℝ) :
    dist (sinusoidalProjection radius lat lon₁) (sinusoidalProjection radius lat lon₂) =
      |radius| * |Real.cos lat| * |lon₁ - lon₂| := by
  rw [← Real.sqrt_sq dist_nonneg, dist_sq_sinusoidalProjection]
  have hsq :
      radius ^ 2 * ((lon₁ * Real.cos lat - lon₂ * Real.cos lat) ^ 2 + (lat - lat) ^ 2) =
        (|radius| * |Real.cos lat| * |lon₁ - lon₂|) ^ 2 := by
    rw [mul_pow, mul_pow, sq_abs, sq_abs, sq_abs]
    ring
  rw [hsq, Real.sqrt_sq (by positivity)]

/-- Least-squares objective $\sum_{k=0}^{q-1} (\widehat{\gamma}(h_k) - \gamma(h_k))^2$ for
fitting a theoretical trace-variogram `gammaModel` to empirical estimates `gammaHat` at lag
distances `lags`. -/
noncomputable def variogramLeastSquaresLoss {q : ℕ} (lags gammaHat : Fin q → ℝ)
    (gammaModel : ℝ → ℝ) : ℝ :=
  ∑ k : Fin q, (gammaHat k - gammaModel (lags k)) ^ 2

lemma variogramLeastSquaresLoss_def {q : ℕ} (lags gammaHat : Fin q → ℝ) (gammaModel : ℝ → ℝ) :
    variogramLeastSquaresLoss lags gammaHat gammaModel =
      ∑ k : Fin q, (gammaHat k - gammaModel (lags k)) ^ 2 := by rfl

@[grind =]
lemma variogramLeastSquaresLoss_apply {q : ℕ} (lags gammaHat : Fin q → ℝ) (gammaModel : ℝ → ℝ) :
    variogramLeastSquaresLoss lags gammaHat gammaModel =
      ∑ k : Fin q, (gammaHat k - gammaModel (lags k)) ^ 2 := by rfl

/-- Nonnegativity of the least-squares variogram fitting objective. -/
theorem variogramLeastSquaresLoss_nonneg {q : ℕ} (lags gammaHat : Fin q → ℝ)
    (gammaModel : ℝ → ℝ) : 0 ≤ variogramLeastSquaresLoss lags gammaHat gammaModel :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Exact interpolation yields zero least-squares variogram loss. -/
@[simp]
theorem variogramLeastSquaresLoss_self {q : ℕ} (lags : Fin q → ℝ) (gammaModel : ℝ → ℝ) :
    variogramLeastSquaresLoss lags (fun k ↦ gammaModel (lags k)) gammaModel = 0 := by
  rw [variogramLeastSquaresLoss_apply]
  simp

/-- The least-squares variogram fitting objective vanishes if and only if the theoretical
trace-variogram matches the empirical estimates at every lag. -/
theorem variogramLeastSquaresLoss_eq_zero_iff {q : ℕ} (lags gammaHat : Fin q → ℝ)
    (gammaModel : ℝ → ℝ) :
    variogramLeastSquaresLoss lags gammaHat gammaModel = 0 ↔
      ∀ k : Fin q, gammaHat k = gammaModel (lags k) := by
  rw [variogramLeastSquaresLoss_apply,
    Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _]
  simp [sub_eq_zero]

/-- Strict positivity of the least-squares objective whenever at least one lag exhibits a
nonzero residual. -/
theorem variogramLeastSquaresLoss_pos_of_ne {q : ℕ} {lags gammaHat : Fin q → ℝ}
    {gammaModel : ℝ → ℝ} (hne : ∃ k : Fin q, gammaHat k ≠ gammaModel (lags k)) :
    0 < variogramLeastSquaresLoss lags gammaHat gammaModel := by
  refine lt_of_le_of_ne (variogramLeastSquaresLoss_nonneg lags gammaHat gammaModel) ?_
  intro hzero
  obtain ⟨k, hk⟩ := hne
  exact hk ((variogramLeastSquaresLoss_eq_zero_iff lags gammaHat gammaModel).mp hzero.symm k)

end SinusoidalAndLeastSquares

end Papers.arxiv_2601_20812
