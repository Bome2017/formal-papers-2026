module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Waqas Khalid, Chiew Foong Kwong, David
   Chieng, Qianyu Liu, "Beam Squint and Aperture--Bandwidth Limitations in Wideband RIS-Assisted
   THz Links", arXiv:2609.14037 (v1), https://arxiv.org/abs/2609.14037v1. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.MeijerG.Basic
public import Mathlib.Probability.Distributions.Gamma
public import Papers.arxiv_2609_14037.ChannelPowerMoments
public import Papers.arxiv_2609_14037.SystemModel
public import TauCeti.Analysis.SpecialFunctions.IncompleteGamma.Basic

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import TauCeti.Probability.Distributions.Gamma.Basic
import TauCeti.Probability.Distributions.Gamma.PDF

/-!
# Gamma Approximation, Closed-Form Ergodic Rate, and Section IV Metrics (`arXiv:2609.14037`)

Gamma moment-matching approximation, closed-form Meijer-$G$ ergodic-rate analysis (Proposition 1),
and normalized CDF, Kolmogorov--Smirnov distance, and beam-squint rate-loss metrics for Waqas
Khalid, Chiew Foong Kwong, David Chieng, and Qianyu Liu, *Beam Squint and Aperture--Bandwidth
Limitations in Wideband RIS-Assisted THz Links* (`arXiv:2609.14037v1`), proved under standard Lean
axioms.

## Main declarations

- Gamma moment-matching parameters (`eq:gamma_parameters`):
  `Papers.arxiv_2609_14037.gammaShapeOfMoments`,
  `Papers.arxiv_2609_14037.gammaScaleOfMoments`,
  `Papers.arxiv_2609_14037.gammaShapeOfMoments_pos`,
  `Papers.arxiv_2609_14037.gammaScaleOfMoments_pos`,
  `Papers.arxiv_2609_14037.gammaShapeOfMoments_mul_gammaScaleOfMoments`,
  `Papers.arxiv_2609_14037.gammaShapeOfMoments_mul_gammaScaleOfMoments_sq`,
  `Papers.arxiv_2609_14037.integral_id_gammaMeasure_moments`,
  `Papers.arxiv_2609_14037.integral_sq_gammaMeasure_moments`.
- Gamma-approximated PDF and CDF (`eq:gamma_pdf`):
  `Papers.arxiv_2609_14037.gammaApproxPDF`,
  `Papers.arxiv_2609_14037.gammaApproxPDF_eq_of_nonneg`,
  `Papers.arxiv_2609_14037.gammaApproxCDF`,
  `Papers.arxiv_2609_14037.cdf_gammaMeasure_eq_gammaApproxCDF`.
- Closed-form per-subcarrier and wideband ergodic rate (`eq:closed_form_rate`, Proposition 1):
  `Papers.arxiv_2609_14037.approxSubcarrierRateIntegral`,
  `Papers.arxiv_2609_14037.approxSubcarrierRate`,
  `Papers.arxiv_2609_14037.integral_gammaMeasure_log2_one_add_mul`,
  `Papers.arxiv_2609_14037.approxSubcarrierRateIntegral_eq_approxSubcarrierRate`,
  `Papers.arxiv_2609_14037.integral_gammaMeasure_log2_eq_meijerG`,
  `Papers.arxiv_2609_14037.approxWidebandRate`,
  `Papers.arxiv_2609_14037.approxWidebandRate_eq_widebandErgodicRate_gamma`.
- Section IV distributional and rate-loss metrics:
  `Papers.arxiv_2609_14037.normalizedPowerGammaCDF`,
  `Papers.arxiv_2609_14037.normalizedPowerGammaCDF_center`,
  `Papers.arxiv_2609_14037.ksDistance`,
  `Papers.arxiv_2609_14037.ksDistance_nonneg`,
  `Papers.arxiv_2609_14037.ksDistance_self`,
  `Papers.arxiv_2609_14037.ksDistance_symm`,
  `Papers.arxiv_2609_14037.beamSquintRateLoss`,
  `Papers.arxiv_2609_14037.beamSquintRateLoss_eq_zero_of_eq`,
  `Papers.arxiv_2609_14037.beamSquintRateLoss_nonneg`,
  `Papers.arxiv_2609_14037.beamSquintRateLoss_le_hundred`.

## Source correspondence

* `conference_101719.tex` (`arXiv:2609.14037v1`):
  Section III-A Gamma moment matching (`\label{eq:gamma_parameters}`,
  lines 405–444), Section III-B Proposition 1 (`\label{eq:closed_form_rate}`, lines 446–495), and
  Section IV normalized CDF, Kolmogorov--Smirnov distance, and relative rate loss (lines 567–668).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_14037

open Complex Finset MeasureTheory ProbabilityTheory Real Set

/-! ### Gamma Moment-Matching Parameters (`eq:gamma_parameters`) -/

section GammaMoments

/-- Moment-matched Gamma shape parameter $\kappa_k = \frac{M_{1,k}^2}{M_{2,k} - M_{1,k}^2}$. -/
noncomputable def gammaShapeOfMoments (M1 M2 : ℝ) : ℝ :=
  M1 ^ 2 / (M2 - M1 ^ 2)

/-- Definitional formula for `gammaShapeOfMoments`. -/
theorem gammaShapeOfMoments_def (M1 M2 : ℝ) :
    gammaShapeOfMoments M1 M2 = M1 ^ 2 / (M2 - M1 ^ 2) := by
  unfold gammaShapeOfMoments
  rfl

/-- Moment-matched Gamma scale parameter $\theta_k = \frac{M_{2,k} - M_{1,k}^2}{M_{1,k}}$. -/
noncomputable def gammaScaleOfMoments (M1 M2 : ℝ) : ℝ :=
  (M2 - M1 ^ 2) / M1

/-- Definitional formula for `gammaScaleOfMoments`. -/
theorem gammaScaleOfMoments_def (M1 M2 : ℝ) :
    gammaScaleOfMoments M1 M2 = (M2 - M1 ^ 2) / M1 := by
  unfold gammaScaleOfMoments
  rfl

/-- Positivity of `gammaShapeOfMoments` when $M_1 > 0$ and $M_2 > M_1^2$. -/
theorem gammaShapeOfMoments_pos {M1 M2 : ℝ} (hM1 : 0 < M1) (hvar : M1 ^ 2 < M2) :
    0 < gammaShapeOfMoments M1 M2 := by
  rw [gammaShapeOfMoments_def]
  have hsub : 0 < M2 - M1 ^ 2 := sub_pos.mpr hvar
  positivity

/-- Positivity of `gammaScaleOfMoments` when $M_1 > 0$ and $M_2 > M_1^2$. -/
theorem gammaScaleOfMoments_pos {M1 M2 : ℝ} (hM1 : 0 < M1) (hvar : M1 ^ 2 < M2) :
    0 < gammaScaleOfMoments M1 M2 := by
  rw [gammaScaleOfMoments_def]
  have hsub : 0 < M2 - M1 ^ 2 := sub_pos.mpr hvar
  positivity

/-- Product $\kappa \theta = M_1$ of the moment-matched Gamma parameters. -/
theorem gammaShapeOfMoments_mul_gammaScaleOfMoments {M1 M2 : ℝ}
    (hM1 : M1 ≠ 0) (hvar : M2 - M1 ^ 2 ≠ 0) :
    gammaShapeOfMoments M1 M2 * gammaScaleOfMoments M1 M2 = M1 := by
  rw [gammaShapeOfMoments_def, gammaScaleOfMoments_def]
  field_simp [hM1, hvar]

/-- Variance relation $\kappa \theta^2 = M_2 - M_1^2$ of the moment-matched Gamma parameters. -/
theorem gammaShapeOfMoments_mul_gammaScaleOfMoments_sq {M1 M2 : ℝ}
    (hM1 : M1 ≠ 0) (hvar : M2 - M1 ^ 2 ≠ 0) :
    gammaShapeOfMoments M1 M2 * (gammaScaleOfMoments M1 M2) ^ 2 = M2 - M1 ^ 2 := by
  rw [gammaShapeOfMoments_def, gammaScaleOfMoments_def]
  field_simp [hM1, hvar]

/-- Exact first-moment matching: under `ProbabilityTheory.gammaMeasure` with shape
$\kappa = \mathrm{gammaShapeOfMoments}(M_1, M_2)$ and rate $\theta^{-1}$, the mean equals $M_1$. -/
theorem integral_id_gammaMeasure_moments {M1 M2 : ℝ} (hM1 : 0 < M1) (hvar : M1 ^ 2 < M2) :
    ∫ z, z ∂ProbabilityTheory.gammaMeasure
        (gammaShapeOfMoments M1 M2) (gammaScaleOfMoments M1 M2)⁻¹ = M1 := by
  have hκ : 0 < gammaShapeOfMoments M1 M2 := gammaShapeOfMoments_pos hM1 hvar
  have hθ : 0 < gammaScaleOfMoments M1 M2 := gammaScaleOfMoments_pos hM1 hvar
  rw [TauCeti.Probability.integral_id_gammaMeasure hκ (inv_pos.mpr hθ), div_inv_eq_mul]
  exact gammaShapeOfMoments_mul_gammaScaleOfMoments hM1.ne' (sub_pos.mpr hvar).ne'

/-- Exact second-moment matching: under `ProbabilityTheory.gammaMeasure` with shape
$\kappa = \mathrm{gammaShapeOfMoments}(M_1, M_2)$ and rate $\theta^{-1}$, the raw second moment
equals $M_2$. -/
theorem integral_sq_gammaMeasure_moments {M1 M2 : ℝ} (hM1 : 0 < M1) (hvar : M1 ^ 2 < M2) :
    ∫ z, z ^ 2 ∂ProbabilityTheory.gammaMeasure
        (gammaShapeOfMoments M1 M2) (gammaScaleOfMoments M1 M2)⁻¹ = M2 := by
  have hκ : 0 < gammaShapeOfMoments M1 M2 := gammaShapeOfMoments_pos hM1 hvar
  have hθ : 0 < gammaScaleOfMoments M1 M2 := gammaScaleOfMoments_pos hM1 hvar
  rw [TauCeti.Probability.integral_sq_gammaMeasure hκ (inv_pos.mpr hθ)]
  have h1 := gammaShapeOfMoments_mul_gammaScaleOfMoments hM1.ne' (sub_pos.mpr hvar).ne'
  have h2 := gammaShapeOfMoments_mul_gammaScaleOfMoments_sq hM1.ne' (sub_pos.mpr hvar).ne'
  have hθ_ne : (gammaScaleOfMoments M1 M2)⁻¹ ≠ 0 := inv_ne_zero hθ.ne'
  calc
    gammaShapeOfMoments M1 M2 * (gammaShapeOfMoments M1 M2 + 1) /
        ((gammaScaleOfMoments M1 M2)⁻¹) ^ 2
      = (gammaShapeOfMoments M1 M2 * gammaScaleOfMoments M1 M2) ^ 2 +
          gammaShapeOfMoments M1 M2 * (gammaScaleOfMoments M1 M2) ^ 2 := by
        field_simp [hθ.ne', hθ_ne]
    _ = M1 ^ 2 + (M2 - M1 ^ 2) := by rw [h1, h2]
    _ = M2 := by ring

end GammaMoments

/-! ### Gamma PDF and CDF (`eq:gamma_pdf`) -/

section GammaPDFAndCDF

/-- Gamma-approximated PDF $f_Z(z) = \mathrm{gammaPDFReal}(\kappa, \theta^{-1}, z)$ with shape
$\kappa$ and scale $\theta$. -/
noncomputable def gammaApproxPDF (kappa theta z : ℝ) : ℝ :=
  ProbabilityTheory.gammaPDFReal kappa theta⁻¹ z

/-- Definitional formula for `gammaApproxPDF`. -/
theorem gammaApproxPDF_def (kappa theta z : ℝ) :
    gammaApproxPDF kappa theta z = ProbabilityTheory.gammaPDFReal kappa theta⁻¹ z := by
  unfold gammaApproxPDF
  rfl

/-- Explicit Gamma PDF formula on $z \ge 0$ for positive scale $\theta > 0$:
$f_Z(z) = \frac{z^{\kappa - 1}}{\Gamma(\kappa)\theta^{\kappa}} \exp(-z / \theta)$. -/
theorem gammaApproxPDF_eq_of_nonneg (kappa : ℝ) {theta z : ℝ} (htheta : 0 < theta) (hz : 0 ≤ z) :
    gammaApproxPDF kappa theta z =
      z ^ (kappa - 1) / (Real.Gamma kappa * theta ^ kappa) * Real.exp (-z / theta) := by
  rw [gammaApproxPDF_def, TauCeti.Probability.gammaPDFReal_of_nonneg hz, Real.inv_rpow htheta.le]
  have harg : -(theta⁻¹ * z) = -z / theta := by ring
  rw [harg]
  ring

/-- Gamma-approximated CDF $F_Z(z) = P(\kappa, z / \theta)$ via the regularized lower incomplete
Gamma function. -/
noncomputable def gammaApproxCDF (kappa theta z : ℝ) : ℝ :=
  TauCeti.regularizedGamma kappa (z / theta)

/-- Definitional formula for `gammaApproxCDF`. -/
theorem gammaApproxCDF_def (kappa theta z : ℝ) :
    gammaApproxCDF kappa theta z = TauCeti.regularizedGamma kappa (z / theta) := by
  unfold gammaApproxCDF
  rfl

/-- Exact agreement between the cumulative distribution function of
`ProbabilityTheory.gammaMeasure kappa theta⁻¹` and `gammaApproxCDF kappa theta z` for
$\kappa > 0$, $\theta > 0$, and $z \ge 0$. -/
theorem cdf_gammaMeasure_eq_gammaApproxCDF {kappa theta z : ℝ}
    (hkappa : 0 < kappa) (htheta : 0 < theta) (hz : 0 ≤ z) :
    ProbabilityTheory.cdf (ProbabilityTheory.gammaMeasure kappa theta⁻¹) z =
      gammaApproxCDF kappa theta z := by
  have hr : 0 < theta⁻¹ := inv_pos.mpr htheta
  rw [ProbabilityTheory.cdf_gammaMeasure_eq_integral hkappa hr z, gammaApproxCDF_def,
    TauCeti.regularizedGamma_eq_div,
    TauCeti.lowerIncompleteGamma_eq_integral (div_nonneg hz htheta.le)]
  have hint_full : Integrable (ProbabilityTheory.gammaPDFReal kappa theta⁻¹) :=
    TauCeti.Probability.integrable_gammaPDFReal hkappa hr
  have hunion : Set.Iic z = Set.Iic (0 : ℝ) ∪ Set.Ioc (0 : ℝ) z :=
    (Iic_union_Ioc_eq_Iic hz).symm
  have hdisj : Disjoint (Set.Iic (0 : ℝ)) (Set.Ioc (0 : ℝ) z) := by
    rw [Set.disjoint_iff_forall_ne]
    intro a ha b hb hab
    subst hab
    exact lt_irrefl a (lt_of_le_of_lt ha hb.1)
  rw [hunion, MeasureTheory.setIntegral_union hdisj measurableSet_Ioc hint_full.integrableOn
    hint_full.integrableOn]
  have hneg_zero : ∫ x in Set.Iic (0 : ℝ), ProbabilityTheory.gammaPDFReal kappa theta⁻¹ x = 0 := by
    rw [integral_Iic_eq_integral_Iio]
    have hcongr :
        ∫ x in Set.Iio (0 : ℝ), ProbabilityTheory.gammaPDFReal kappa theta⁻¹ x =
          ∫ _x in Set.Iio (0 : ℝ), (0 : ℝ) := by
      refine setIntegral_congr_fun measurableSet_Iio fun x hx ↦ ?_
      simp [ProbabilityTheory.gammaPDFReal, not_le.mpr hx]
    rw [hcongr, MeasureTheory.integral_zero]
  rw [hneg_zero, zero_add]
  have hpos_eq :
      ∫ x in Set.Ioc (0 : ℝ) z, ProbabilityTheory.gammaPDFReal kappa theta⁻¹ x =
        ((Real.Gamma kappa)⁻¹ * theta⁻¹) *
          ∫ x in Set.Ioc (0 : ℝ) z,
            (x / theta) ^ (kappa - 1) * Real.exp (-(x / theta)) := by
    rw [← MeasureTheory.integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioc fun x hx ↦ ?_
    have hx_pos : 0 < x := hx.1
    rw [TauCeti.Probability.gammaPDFReal_of_nonneg hx_pos.le,
      Real.div_rpow hx_pos.le htheta.le, Real.inv_rpow htheta.le]
    have hexp : -(theta⁻¹ * x) = -(x / theta) := by ring
    rw [hexp]
    have hpow : theta ^ kappa = theta * theta ^ (kappa - 1) := by
      have h1 : kappa = 1 + (kappa - 1) := by ring
      conv_lhs => rw [h1, Real.rpow_add htheta, Real.rpow_one]
    have htheta_rpow_ne : theta ^ (kappa - 1) ≠ 0 := (Real.rpow_pos_of_pos htheta _).ne'
    have hG_ne : Real.Gamma kappa ≠ 0 := (Real.Gamma_pos_of_pos hkappa).ne'
    rw [hpow]
    field_simp [htheta.ne', htheta_rpow_ne, hG_ne]
  rw [hpos_eq, ← intervalIntegral.integral_of_le hz]
  have hchange :
      theta⁻¹ * ∫ x in (0 : ℝ)..z, (x / theta) ^ (kappa - 1) * Real.exp (-(x / theta)) =
        ∫ t in (0 : ℝ) / theta..z / theta, t ^ (kappa - 1) * Real.exp (-t) :=
    intervalIntegral.inv_mul_integral_comp_div
      (f := fun t : ℝ ↦ t ^ (kappa - 1) * Real.exp (-t)) (c := theta)
  rw [zero_div] at hchange
  calc
    (Real.Gamma kappa)⁻¹ * theta⁻¹ *
        ∫ x in (0 : ℝ)..z, (x / theta) ^ (kappa - 1) * Real.exp (-(x / theta))
      = (Real.Gamma kappa)⁻¹ *
          (theta⁻¹ * ∫ x in (0 : ℝ)..z, (x / theta) ^ (kappa - 1) * Real.exp (-(x / theta))) := by
        ring
    _ = (Real.Gamma kappa)⁻¹ *
          ∫ t in (0 : ℝ)..z / theta, t ^ (kappa - 1) * Real.exp (-t) := by rw [hchange]
    _ = (∫ t in (0 : ℝ)..z / theta, t ^ (kappa - 1) * Real.exp (-t)) / Real.Gamma kappa := by
        ring

end GammaPDFAndCDF

/-! ### Proposition 1: Closed-Form Ergodic-Rate Analysis (`eq:closed_form_rate`) -/

section ClosedFormErgodicRate

/-- Standardized Gamma-rate integral
$\frac{1}{\Gamma(\kappa)\ln 2} \int_0^\infty x^{\kappa - 1} e^{-x} \ln(1 + \rho \theta x)\,dx$. -/
noncomputable def approxSubcarrierRateIntegral (rho kappa theta : ℝ) : ℝ :=
  (Real.Gamma kappa * Real.log 2)⁻¹ *
    ∫ x in Set.Ioi (0 : ℝ), x ^ (kappa - 1) * Real.exp (-x) * Real.log (1 + rho * theta * x)

/-- Definitional formula for `approxSubcarrierRateIntegral`. -/
theorem approxSubcarrierRateIntegral_def (rho kappa theta : ℝ) :
    approxSubcarrierRateIntegral rho kappa theta =
      (Real.Gamma kappa * Real.log 2)⁻¹ *
        ∫ x in Set.Ioi (0 : ℝ),
          x ^ (kappa - 1) * Real.exp (-x) * Real.log (1 + rho * theta * x) := by
  unfold approxSubcarrierRateIntegral
  rfl

/-- Closed-form Meijer-$G$ per-subcarrier ergodic-rate approximation:
$\overline{R}_k \approx \frac{1}{\Gamma(\kappa_k)\ln 2}
\mathrm{Re}\,\mathrm{G}_{2,3}^{3,1}\!\left(\frac{1}{\rho_k \theta_k} \;\middle|\;
\begin{smallmatrix} 0, 1 \\ 0, 0, \kappa_k \end{smallmatrix}\right)$. -/
noncomputable def approxSubcarrierRate (rho kappa theta σ : ℝ) : ℝ :=
  (Real.Gamma kappa * Real.log 2)⁻¹ *
    (SpecialFunctions.meijerG 3 1 2 3 ![0, 1] ![0, 0, (kappa : ℂ)] σ
      (((rho * theta)⁻¹ : ℝ) : ℂ)).re

/-- Definitional formula for `approxSubcarrierRate`. -/
theorem approxSubcarrierRate_def (rho kappa theta σ : ℝ) :
    approxSubcarrierRate rho kappa theta σ =
      (Real.Gamma kappa * Real.log 2)⁻¹ *
        (SpecialFunctions.meijerG 3 1 2 3 ![0, 1] ![0, 0, (kappa : ℂ)] σ
          (((rho * theta)⁻¹ : ℝ) : ℂ)).re := by
  unfold approxSubcarrierRate
  rfl

/-- Substitution $x = z / \theta$ reducing the expectation of $\log_2(1 + \rho Z)$ under
`ProbabilityTheory.gammaMeasure kappa theta⁻¹` to `approxSubcarrierRateIntegral`. -/
theorem integral_gammaMeasure_log2_one_add_mul {rho kappa theta : ℝ}
    (hkappa : 0 < kappa) (htheta : 0 < theta) :
    ∫ z, Real.log (1 + rho * z) / Real.log 2 ∂ProbabilityTheory.gammaMeasure kappa theta⁻¹ =
      approxSubcarrierRateIntegral rho kappa theta := by
  have hr : 0 < theta⁻¹ := inv_pos.mpr htheta
  rw [TauCeti.Probability.integral_gammaMeasure_eq_integral_Ioi hkappa hr,
    approxSubcarrierRateIntegral_def]
  have hscale :=
    MeasureTheory.integral_comp_mul_left_Ioi
      (g := fun z : ℝ ↦
        (theta⁻¹ ^ kappa / Real.Gamma kappa * z ^ (kappa - 1) * Real.exp (-(theta⁻¹ * z))) *
          (Real.log (1 + rho * z) / Real.log 2))
      (0 : ℝ) htheta
  rw [mul_zero, smul_eq_mul] at hscale
  have hmul :
      theta * ∫ x in Set.Ioi (0 : ℝ),
        (theta⁻¹ ^ kappa / Real.Gamma kappa * (theta * x) ^ (kappa - 1) *
            Real.exp (-(theta⁻¹ * (theta * x)))) *
          (Real.log (1 + rho * (theta * x)) / Real.log 2) =
        ∫ z in Set.Ioi (0 : ℝ),
          (theta⁻¹ ^ kappa / Real.Gamma kappa * z ^ (kappa - 1) * Real.exp (-(theta⁻¹ * z))) *
            (Real.log (1 + rho * z) / Real.log 2) := by
    rw [hscale, mul_inv_cancel_left₀ htheta.ne']
  have hsmul :
      ∫ z in Set.Ioi (0 : ℝ),
        (theta⁻¹ ^ kappa / Real.Gamma kappa * z ^ (kappa - 1) * Real.exp (-(theta⁻¹ * z))) •
          (Real.log (1 + rho * z) / Real.log 2) =
        ∫ z in Set.Ioi (0 : ℝ),
          (theta⁻¹ ^ kappa / Real.Gamma kappa * z ^ (kappa - 1) * Real.exp (-(theta⁻¹ * z))) *
            (Real.log (1 + rho * z) / Real.log 2) := rfl
  rw [hsmul, ← hmul, ← MeasureTheory.integral_const_mul, ← MeasureTheory.integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
  have hx_pos : 0 < x := hx
  rw [Real.mul_rpow htheta.le hx_pos.le, Real.inv_rpow htheta.le]
  have hexp : -(theta⁻¹ * (theta * x)) = -x := by
    field_simp [htheta.ne']
  have hlog_arg : 1 + rho * (theta * x) = 1 + rho * theta * x := by ring
  have hpow : theta ^ kappa = theta * theta ^ (kappa - 1) := by
    have h1 : kappa = 1 + (kappa - 1) := by ring
    conv_lhs => rw [h1, Real.rpow_add htheta, Real.rpow_one]
  rw [hexp, hlog_arg, hpow]
  have htheta_rpow_ne : theta ^ (kappa - 1) ≠ 0 := (Real.rpow_pos_of_pos htheta _).ne'
  have hG_ne : Real.Gamma kappa ≠ 0 := (Real.Gamma_pos_of_pos hkappa).ne'
  have hlog2_ne : Real.log 2 ≠ 0 := Real.log_ne_zero_of_pos_of_ne_one zero_lt_two (by norm_num)
  field_simp [htheta.ne', htheta_rpow_ne, hG_ne, hlog2_ne]

/-- Mellin--Barnes identity equating `approxSubcarrierRateIntegral` to `approxSubcarrierRate` for
$\kappa > 0$, $\theta > 0$, $\rho > 0$, and contour $-1 < \sigma < 0$. -/
theorem approxSubcarrierRateIntegral_eq_approxSubcarrierRate {rho kappa theta σ : ℝ}
    (hkappa : 0 < kappa) (htheta : 0 < theta) (hrho : 0 < rho)
    (hσ_gt : -1 < σ) (hσ_lt : σ < 0) :
    approxSubcarrierRateIntegral rho kappa theta = approxSubcarrierRate rho kappa theta σ := by
  rw [approxSubcarrierRateIntegral_def, approxSubcarrierRate_def,
    SpecialFunctions.integral_rpow_mul_exp_neg_mul_log_one_add_eq_meijerG hkappa
      (mul_pos hrho htheta) hσ_gt hσ_lt]

/-- Closed-form per-subcarrier ergodic rate: under a Gamma($\kappa, \theta$) channel-power law
(`ProbabilityTheory.gammaMeasure kappa theta⁻¹`), the expected spectral efficiency
$\mathbb{E}[\log_2(1 + \rho Z)]$ equals the Meijer-$G$ expression
`approxSubcarrierRate rho kappa theta σ` for any $-1 < \sigma < 0$. -/
theorem integral_gammaMeasure_log2_eq_meijerG {rho kappa theta σ : ℝ}
    (hkappa : 0 < kappa) (htheta : 0 < theta) (hrho : 0 < rho)
    (hσ_gt : -1 < σ) (hσ_lt : σ < 0) :
    ∫ z, Real.log (1 + rho * z) / Real.log 2 ∂ProbabilityTheory.gammaMeasure kappa theta⁻¹ =
      approxSubcarrierRate rho kappa theta σ := by
  rw [integral_gammaMeasure_log2_one_add_mul hkappa htheta,
    approxSubcarrierRateIntegral_eq_approxSubcarrierRate hkappa htheta hrho hσ_gt hσ_lt]

/-- Wideband closed-form ergodic-rate approximation across $K$ subcarriers:
$\overline{R} \approx \frac{1}{K} \sum_{k=0}^{K-1} \overline{R}_k$. -/
noncomputable def approxWidebandRate (K : ℕ) (rho kappa theta : ℕ → ℝ) (σ : ℝ) : ℝ :=
  ((K : ℝ))⁻¹ * ∑ k ∈ Finset.range K, approxSubcarrierRate (rho k) (kappa k) (theta k) σ

/-- Definitional formula for `approxWidebandRate`. -/
theorem approxWidebandRate_def (K : ℕ) (rho kappa theta : ℕ → ℝ) (σ : ℝ) :
    approxWidebandRate K rho kappa theta σ =
      ((K : ℝ))⁻¹ * ∑ k ∈ Finset.range K, approxSubcarrierRate (rho k) (kappa k) (theta k) σ := by
  unfold approxWidebandRate
  rfl

/-- Wideband ergodic rate under Gamma-distributed subcarrier channel powers: when $\kappa_k > 0$,
$\theta_k > 0$, and $\rho_k > 0$ on every active subcarrier $k \in \{0, \dots, K - 1\}$,
`approxWidebandRate` equals the subcarrier average of the exact Gamma-law expectations. -/
theorem approxWidebandRate_eq_widebandErgodicRate_gamma (K : ℕ) (rho kappa theta : ℕ → ℝ) {σ : ℝ}
    (hkappa : ∀ k ∈ Finset.range K, 0 < kappa k)
    (htheta : ∀ k ∈ Finset.range K, 0 < theta k)
    (hrho : ∀ k ∈ Finset.range K, 0 < rho k)
    (hσ_gt : -1 < σ) (hσ_lt : σ < 0) :
    approxWidebandRate K rho kappa theta σ =
      ((K : ℝ))⁻¹ * ∑ k ∈ Finset.range K,
        ∫ z, Real.log (1 + rho k * z) / Real.log 2
          ∂ProbabilityTheory.gammaMeasure (kappa k) (theta k)⁻¹ := by
  rw [approxWidebandRate_def]
  congr 1
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  exact (integral_gammaMeasure_log2_eq_meijerG (hkappa k hk) (htheta k hk) (hrho k hk)
    hσ_gt hσ_lt).symm

/-- Connection to `SystemModel.widebandErgodicRate` on a probability space where each subcarrier
channel power $Z_k$ has marginal law `ProbabilityTheory.gammaMeasure (kappa k) (theta k)⁻¹`. -/
theorem widebandErgodicRate_eq_approxWidebandRate {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (K : ℕ) (rho kappa theta : ℕ → ℝ) (Z : ℕ → Ω → ℝ) {σ : ℝ}
    (hZ_meas : ∀ k ∈ Finset.range K, AEMeasurable (Z k) P)
    (hZ_law : ∀ k ∈ Finset.range K,
      Measure.map (Z k) P = ProbabilityTheory.gammaMeasure (kappa k) (theta k)⁻¹)
    (hkappa : ∀ k ∈ Finset.range K, 0 < kappa k)
    (htheta : ∀ k ∈ Finset.range K, 0 < theta k)
    (hrho : ∀ k ∈ Finset.range K, 0 < rho k)
    (hσ_gt : -1 < σ) (hσ_lt : σ < 0) :
    widebandErgodicRate P K rho Z = approxWidebandRate K rho kappa theta σ := by
  rw [widebandErgodicRate_def,
    approxWidebandRate_eq_widebandErgodicRate_gamma K rho kappa theta hkappa htheta hrho
      hσ_gt hσ_lt]
  congr 1
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hmeas_fn : AEStronglyMeasurable (fun z : ℝ ↦ Real.log (1 + rho k * z) / Real.log 2)
      (Measure.map (Z k) P) := by
    have hm : Measurable (fun z : ℝ ↦ Real.log (1 + rho k * z) / Real.log 2) := by fun_prop
    exact hm.aestronglyMeasurable
  rw [← hZ_law k hk, MeasureTheory.integral_map (hZ_meas k hk) hmeas_fn]

end ClosedFormErgodicRate

/-! ### Section IV Metrics: Normalized Power CDF, KS Distance, and Beam-Squint Rate Loss -/

section SectionIVMetrics

/-- Gamma-approximated CDF of the center-mean-normalized subcarrier power
$V_k = Z_k / M_{1,k_{\mathrm{c}}}$:
$F_{V_k}^{\Gamma}(v) = P(\kappa_k, v M_{1,k_{\mathrm{c}}} / \theta_k)$. -/
noncomputable def normalizedPowerGammaCDF (kappa theta M1c v : ℝ) : ℝ :=
  gammaApproxCDF kappa theta (v * M1c)

/-- Definitional formula for `normalizedPowerGammaCDF`. -/
theorem normalizedPowerGammaCDF_def (kappa theta M1c v : ℝ) :
    normalizedPowerGammaCDF kappa theta M1c v = gammaApproxCDF kappa theta (v * M1c) := by
  unfold normalizedPowerGammaCDF
  rfl

/-- At the center subcarrier where $M_{1,k_{\mathrm{c}}} = \kappa \theta$ ($\theta > 0$),
$F_{V_{k_{\mathrm{c}}}}^{\Gamma}(v) = P(\kappa, \kappa v)$. -/
theorem normalizedPowerGammaCDF_center (kappa : ℝ) {theta : ℝ} (htheta : 0 < theta) (v : ℝ) :
    normalizedPowerGammaCDF kappa theta (kappa * theta) v =
      TauCeti.regularizedGamma kappa (v * kappa) := by
  rw [normalizedPowerGammaCDF_def, gammaApproxCDF_def]
  have harg : v * (kappa * theta) / theta = v * kappa := by
    field_simp [htheta.ne']
  rw [harg]

/-- Kolmogorov--Smirnov distance on $[0, \infty)$:
$D_{\mathrm{KS}}(F_1, F_2) = \sup_{v \ge 0} |F_1(v) - F_2(v)|$. -/
noncomputable def ksDistance (F1 F2 : ℝ → ℝ) : ℝ :=
  sSup ((fun v : ℝ ↦ |F1 v - F2 v|) '' Set.Ici (0 : ℝ))

/-- Definitional formula for `ksDistance`. -/
theorem ksDistance_def (F1 F2 : ℝ → ℝ) :
    ksDistance F1 F2 = sSup ((fun v : ℝ ↦ |F1 v - F2 v|) '' Set.Ici (0 : ℝ)) := by
  unfold ksDistance
  rfl

/-- Nonnegativity of the Kolmogorov--Smirnov distance `ksDistance`. -/
theorem ksDistance_nonneg (F1 F2 : ℝ → ℝ) : 0 ≤ ksDistance F1 F2 := by
  rw [ksDistance_def]
  exact Real.sSup_nonneg fun y hy ↦ by
    rcases hy with ⟨v, _, rfl⟩
    exact abs_nonneg _

/-- Zero self-distance $D_{\mathrm{KS}}(F, F) = 0$. -/
@[simp] theorem ksDistance_self (F : ℝ → ℝ) : ksDistance F F = 0 := by
  rw [ksDistance_def]
  have himg : ((fun v : ℝ ↦ |F v - F v|) '' Set.Ici (0 : ℝ)) = {(0 : ℝ)} := by
    ext y
    simp only [Set.mem_image, Set.mem_Ici, sub_self, abs_zero, Set.mem_singleton_iff]
    constructor
    · rintro ⟨_, _, rfl⟩
      rfl
    · rintro rfl
      exact ⟨0, le_rfl, rfl⟩
  rw [himg, csSup_singleton]

/-- Symmetry $D_{\mathrm{KS}}(F_1, F_2) = D_{\mathrm{KS}}(F_2, F_1)$ of the Kolmogorov--Smirnov
distance. -/
theorem ksDistance_symm (F1 F2 : ℝ → ℝ) : ksDistance F1 F2 = ksDistance F2 F1 := by
  rw [ksDistance_def, ksDistance_def]
  have hfn : (fun v : ℝ ↦ |F1 v - F2 v|) = fun v : ℝ ↦ |F2 v - F1 v| := by
    ext v
    exact abs_sub_comm (F1 v) (F2 v)
  rw [hfn]

/-- Upper bound $D_{\mathrm{KS}}(F_1, F_2) \le 1$ when both functions take values in $[0, 1]$ on
$[0, \infty)$ (as holds for all empirical and Gamma CDFs). -/
theorem ksDistance_le_one {F1 F2 : ℝ → ℝ}
    (hF1_nn : ∀ v ≥ 0, 0 ≤ F1 v) (hF1_le : ∀ v ≥ 0, F1 v ≤ 1)
    (hF2_nn : ∀ v ≥ 0, 0 ≤ F2 v) (hF2_le : ∀ v ≥ 0, F2 v ≤ 1) :
    ksDistance F1 F2 ≤ 1 := by
  rw [ksDistance_def]
  refine csSup_le ⟨|F1 0 - F2 0|, 0, le_rfl, rfl⟩ ?_
  rintro y ⟨v, hv, rfl⟩
  rw [abs_le]
  constructor <;> linarith [hF1_nn v hv, hF1_le v hv, hF2_nn v hv, hF2_le v hv]

/-- Beam-squint-induced relative wideband rate loss (in percent):
$L_R = 100 \left(1 - \frac{\overline{R}_{\mathrm{flat}}}{\overline{R}_{\mathrm{ideal}}}\right)$. -/
noncomputable def beamSquintRateLoss (R_flat R_ideal : ℝ) : ℝ :=
  100 * (1 - R_flat / R_ideal)

/-- Definitional formula for `beamSquintRateLoss`. -/
theorem beamSquintRateLoss_def (R_flat R_ideal : ℝ) :
    beamSquintRateLoss R_flat R_ideal = 100 * (1 - R_flat / R_ideal) := by
  unfold beamSquintRateLoss
  rfl

/-- Zero beam-squint rate loss when $\overline{R}_{\mathrm{flat}} = \overline{R}_{\mathrm{ideal}}$
and $\overline{R}_{\mathrm{ideal}} \ne 0$. -/
theorem beamSquintRateLoss_eq_zero_of_eq {R_flat R_ideal : ℝ}
    (heq : R_flat = R_ideal) (hne : R_ideal ≠ 0) :
    beamSquintRateLoss R_flat R_ideal = 0 := by
  rw [beamSquintRateLoss_def, heq, div_self hne, sub_self, mul_zero]

/-- Nonnegativity of `beamSquintRateLoss` when
$\overline{R}_{\mathrm{flat}} \le \overline{R}_{\mathrm{ideal}}$ and
$\overline{R}_{\mathrm{ideal}} > 0$. -/
theorem beamSquintRateLoss_nonneg {R_flat R_ideal : ℝ}
    (hle : R_flat ≤ R_ideal) (hpos : 0 < R_ideal) :
    0 ≤ beamSquintRateLoss R_flat R_ideal := by
  rw [beamSquintRateLoss_def]
  have hdiv : R_flat / R_ideal ≤ 1 := (div_le_one hpos).mpr hle
  linarith

/-- Upper bound $L_R \le 100$ when $\overline{R}_{\mathrm{flat}} \ge 0$ and
$\overline{R}_{\mathrm{ideal}} > 0$. -/
theorem beamSquintRateLoss_le_hundred {R_flat R_ideal : ℝ}
    (hnn : 0 ≤ R_flat) (hpos : 0 < R_ideal) :
    beamSquintRateLoss R_flat R_ideal ≤ 100 := by
  rw [beamSquintRateLoss_def]
  have hdiv : 0 ≤ R_flat / R_ideal := div_nonneg hnn hpos.le
  linarith

end SectionIVMetrics

/-! ### Section 5: End-to-End Channel Gamma-Rate Assembly & Non-Vacuity Check -/

section EndToEndChannelAnalysis

/-- Moment-matched Gamma shape parameter $\kappa(N, B, \Omega_g, \Omega_h, \nu)$ formed directly
from Lemma 1's exact first and second channel-power moments `firstPowerMoment` and
`secondPowerMoment` (`eq:gamma_parameters`). -/
noncomputable def channelGammaShape (N B : ℕ) (Omega_g Omega_h nu : ℝ) : ℝ :=
  gammaShapeOfMoments
    (firstPowerMoment N B Omega_g Omega_h nu)
    (secondPowerMoment N B Omega_g Omega_h nu)

/-- Moment-matched Gamma scale parameter $\theta(N, B, \Omega_g, \Omega_h, \nu)$ formed directly
from Lemma 1's exact first and second channel-power moments `firstPowerMoment` and
`secondPowerMoment` (`eq:gamma_parameters`). -/
noncomputable def channelGammaScale (N B : ℕ) (Omega_g Omega_h nu : ℝ) : ℝ :=
  gammaScaleOfMoments
    (firstPowerMoment N B Omega_g Omega_h nu)
    (secondPowerMoment N B Omega_g Omega_h nu)

/-- Strict positivity of `channelGammaShape` for every nonempty RIS ($N \ge 1$) and positive
average hop powers $\Omega_g, \Omega_h > 0$. -/
theorem channelGammaShape_pos {N : ℕ} (hN : 1 ≤ N) (B : ℕ) {Omega_g Omega_h : ℝ}
    (hg : 0 < Omega_g) (hh : 0 < Omega_h) (nu : ℝ) :
    0 < channelGammaShape N B Omega_g Omega_h nu :=
  gammaShapeOfMoments_pos
    (firstPowerMoment_pos B hN hg hh nu)
    (firstPowerMoment_sq_lt_secondPowerMoment B hN hg hh nu)

/-- Strict positivity of `channelGammaScale` for every nonempty RIS ($N \ge 1$) and positive
average hop powers $\Omega_g, \Omega_h > 0$. -/
theorem channelGammaScale_pos {N : ℕ} (hN : 1 ≤ N) (B : ℕ) {Omega_g Omega_h : ℝ}
    (hg : 0 < Omega_g) (hh : 0 < Omega_h) (nu : ℝ) :
    0 < channelGammaScale N B Omega_g Omega_h nu :=
  gammaScaleOfMoments_pos
    (firstPowerMoment_pos B hN hg hh nu)
    (firstPowerMoment_sq_lt_secondPowerMoment B hN hg hh nu)

/-- Closed-form Meijer-$G$ Gamma-approximated ergodic rate on a subcarrier with pre-combining SNR
$\rho$ and beam-squint phase $\nu$, assembled directly from Lemma 1's moments and Proposition 1. -/
noncomputable def channelGammaSubcarrierRate (N B : ℕ) (Omega_g Omega_h nu rho σ : ℝ) : ℝ :=
  approxSubcarrierRate rho
    (channelGammaShape N B Omega_g Omega_h nu)
    (channelGammaScale N B Omega_g Omega_h nu)
    σ

/-- Closed-form Meijer-$G$ Gamma-approximated wideband ergodic rate across $K$ subcarriers with
beam-squint phases $\nu_k = \text{beamSquintPhase}(f_k, f_{\mathrm{c}}, d_{\mathrm{R}}, c,
\vartheta_1, \vartheta_2)$. -/
noncomputable def channelGammaWidebandRate (N B K : ℕ)
    (Omega_g Omega_h fc df dR c theta1 theta2 : ℝ) (rho : ℕ → ℝ) (σ : ℝ) : ℝ :=
  ((K : ℝ))⁻¹ * ∑ k ∈ Finset.range K,
    channelGammaSubcarrierRate N B Omega_g Omega_h
      (beamSquintPhase (subcarrierFreq fc df K k) fc dR c theta1 theta2)
      (rho k) σ

/-- Narrowband limit ($W = 0$, i.e., $\Delta f = 0$): frequency-flat RIS control achieves the
exact same Gamma-approximated wideband ergodic rate as ideal per-subcarrier phase alignment
($\nu_k = 0$), so the beam-squint-induced relative rate loss vanishes (`eq:first_null_bandwidth`,
Section IV-C). -/
theorem channelGammaWidebandRate_narrowband (N B K : ℕ)
    (Omega_g Omega_h fc dR c theta1 theta2 : ℝ) (rho : ℕ → ℝ) (σ : ℝ) :
    channelGammaWidebandRate N B K Omega_g Omega_h fc 0 dR c theta1 theta2 rho σ =
      ((K : ℝ))⁻¹ * ∑ k ∈ Finset.range K,
        channelGammaSubcarrierRate N B Omega_g Omega_h 0 (rho k) σ := by
  simp only [channelGammaWidebandRate, subcarrierFreq_def, mul_zero, add_zero,
    beamSquintPhase_center]

/-- Joint intended-domain non-vacuity verification on the Section IV numerical configuration
($N = 64$ RIS elements, $B = 2$-bit phase control, $K = 129$ subcarriers, unit hop powers
$\Omega_g = \Omega_h = 1$, contour abscissa $\sigma = -1/2$): every positivity and moment-order
hypothesis of Lemma 1, Gamma moment matching, and Proposition 1 holds simultaneously. -/
theorem sectionIV_benchmark_hypotheses_jointly_satisfied (nu : ℝ) :
    1 ≤ (64 : ℕ) ∧ Odd (129 : ℕ) ∧ (0 : ℝ) < 1 ∧ (-1 : ℝ) < -(1 / 2 : ℝ) ∧
      -(1 / 2 : ℝ) < 0 ∧
      0 < firstPowerMoment 64 2 1 1 nu ∧
      (firstPowerMoment 64 2 1 1 nu) ^ 2 < secondPowerMoment 64 2 1 1 nu ∧
      0 < channelGammaShape 64 2 1 1 nu ∧
      0 < channelGammaScale 64 2 1 1 nu := by
  refine ⟨by norm_num, ⟨64, by norm_num⟩, zero_lt_one, by norm_num, by norm_num, ?_, ?_, ?_, ?_⟩
  · exact firstPowerMoment_pos (N := 64) 2 (by norm_num) zero_lt_one zero_lt_one nu
  · exact firstPowerMoment_sq_lt_secondPowerMoment (N := 64) 2 (by norm_num)
      zero_lt_one zero_lt_one nu
  · exact channelGammaShape_pos (N := 64) (by norm_num) 2 zero_lt_one zero_lt_one nu
  · exact channelGammaScale_pos (N := 64) (by norm_num) 2 zero_lt_one zero_lt_one nu

end EndToEndChannelAnalysis

end Papers.arxiv_2609_14037
