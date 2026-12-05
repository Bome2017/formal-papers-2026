module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Rhitankar Bandyopadhyay and Malay Ghosh,
"Asymptotic Minimax Estimation under Global--Local Priors", arXiv:2607.29498 (v1),
https://arxiv.org/abs/2607.29498. Original paper copyright (c) 2026 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section
5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2607_29498.Model
public import TauCeti.Probability.Distributions.InverseGamma.Basic

import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Probability.Distributions.Gamma.Basic

/-!
# Inverse-Gamma Variance Marginalization and Posterior Shrinkage Lemmas

This module formalizes the exact marginalization over the inverse-gamma error-variance prior
$\sigma_i^2 \sim \mathrm{IG}(\alpha, \beta)$ and the three key posterior
shrinkage lemmas of Section 5 of
`arXiv:2607.29498v1` ("Asymptotic Minimax Estimation under Global--Local Priors" by Rhitankar
Bandyopadhyay and Malay Ghosh).

## Main declarations

- **Inverse-gamma marginalization**:
  `integral_gaussianPDFReal_inverseGammaMeasure`,
  `integral_inverseGammaPDFReal_mul_gaussianPDFReal`, `igLikelihoodFactor`,
  `globalLocalPartitionZ_inverseGamma_eq`, `integral_fst_globalLocalPosterior_inverseGamma`.
- **Lemma 4**:
  `lem_ig1`.
- **Lemma 5**:
  `lem_ig2`.
- **Lemma 6**:
  `lem_ig3`.

## Source correspondence

Read against `main.tex` (`arXiv:2607.29498v1`, Section 5):

- Eq.: `integral_gaussianPDFReal_inverseGammaMeasure`,
  `integral_inverseGammaPDFReal_mul_gaussianPDFReal`, `globalLocalPartitionZ_inverseGamma_eq`,
  `integral_fst_globalLocalPosterior_inverseGamma`.
- Lemma 4 (`\label{lem:ig1}`, lines 483–489): `lem_ig1`.
- Lemma 5 (`\label{lem:ig2}`, lines 541–546): `lem_ig2`.
- Lemma 6 (`\label{lem:ig3}`, lines 598–600): `lem_ig3`.
-/

public section

noncomputable section

open Asymptotics Filter MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2607_29498

/-! ### 1. Inverse-Gamma Error-Variance Marginalization -/

section InverseGammaMarginalization

/-- Exact marginal likelihood integral of `s ↦ gaussianPDFReal 0 (toNNReal (s * (1 + v * τ ^ 2))) x`
against `inverseGammaMeasure α β`. -/
theorem integral_gaussianPDFReal_inverseGammaMeasure {α β v τ : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hv : 0 < v) (hτ : 0 < τ) (x : ℝ) :
    ∫ s, gaussianPDFReal 0 (Real.toNNReal (s * (1 + v * τ ^ 2))) x
        ∂(inverseGammaMeasure α β) =
      β ^ α * Real.Gamma (α + 1 / 2) /
        (√(2 * Real.pi) * Real.Gamma α * √(1 + v * τ ^ 2)) *
        (x ^ 2 / (2 * (1 + v * τ ^ 2)) + β) ^ (-α - 1 / 2) := by
  let w : ℝ := 1 + v * τ ^ 2
  have hw : 0 < w := by dsimp only [w]; positivity
  let c : ℝ := x ^ 2 / (2 * w)
  have hc : 0 ≤ c := by dsimp only [c]; positivity
  have hβc : 0 < β + c := by linarith
  have hmeas_g : Measurable fun s : ℝ ↦ gaussianPDFReal 0 (Real.toNNReal (s * w)) x :=
    measurable_uncurry_gaussianPDFReal.comp
      (measurable_const.prodMk ((measurable_id.mul_const w).real_toNNReal.prodMk measurable_const))
  rw [inverseGammaMeasure_of_pos hα hβ,
    integral_map measurable_inv.aemeasurable hmeas_g.aestronglyMeasurable,
    integral_gammaMeasure_eq_integral_Ioi hα hβ]
  have h_integrand : ∀ z ∈ Ioi (0 : ℝ),
      (β ^ α / Real.Gamma α * z ^ (α - 1) * Real.exp (-(β * z))) •
        gaussianPDFReal 0 (Real.toNNReal (z⁻¹ * w)) x =
      ((β / (β + c)) ^ α * (√(2 * Real.pi) * √w)⁻¹) *
        (((β + c) ^ α / Real.Gamma α * z ^ (α - 1) * Real.exp (-((β + c) * z))) *
          z ^ (1 / 2 : ℝ)) := by
    intro z hz
    have hz_pos : 0 < z := hz
    have hzw_pos : 0 < z⁻¹ * w := mul_pos (inv_pos.mpr hz_pos) hw
    rw [smul_eq_mul, gaussianPDFReal_def, Real.coe_toNNReal _ hzw_pos.le]
    dsimp only []
    rw [sub_zero]
    have hsqrt : √(2 * Real.pi * (z⁻¹ * w)) =
        (√(2 * Real.pi) * √w) * (z ^ (1 / 2 : ℝ))⁻¹ := by
      rw [show 2 * Real.pi * (z⁻¹ * w) = (2 * Real.pi * w) * z⁻¹ by ring,
        Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
        Real.sqrt_inv, Real.sqrt_eq_rpow z]
    have hexp_arg : -(x ^ 2) / (2 * (z⁻¹ * w)) = -(c * z) := by
      dsimp only [c]
      field_simp [hz_pos.ne', hw.ne']
    have hexp_prod : Real.exp (-(β * z)) * Real.exp (-(c * z)) =
        Real.exp (-((β + c) * z)) := by
      rw [← Real.exp_add]
      congr 1
      ring
    have hβ_split : (β / (β + c)) ^ α * (β + c) ^ α = β ^ α := by
      rw [← Real.mul_rpow (div_nonneg hβ.le hβc.le) hβc.le, div_mul_cancel₀ _ hβc.ne']
    rw [hsqrt, hexp_arg, mul_inv, inv_inv]
    calc β ^ α / Real.Gamma α * z ^ (α - 1) * Real.exp (-(β * z)) *
          ((√(2 * Real.pi) * √w)⁻¹ * z ^ (1 / 2 : ℝ) * Real.exp (-(c * z)))
        = (β ^ α * (√(2 * Real.pi) * √w)⁻¹) *
            ((Real.Gamma α)⁻¹ * z ^ (α - 1) * (Real.exp (-(β * z)) * Real.exp (-(c * z))) *
              z ^ (1 / 2 : ℝ)) := by ring
      _ = ((β / (β + c)) ^ α * (√(2 * Real.pi) * √w)⁻¹) *
            (((β + c) ^ α / Real.Gamma α * z ^ (α - 1) * Real.exp (-((β + c) * z))) *
              z ^ (1 / 2 : ℝ)) := by
          rw [hexp_prod, ← hβ_split]
          ring
  rw [setIntegral_congr_fun measurableSet_Ioi h_integrand, integral_const_mul]
  have hsmul_int : ∫ z in Ioi (0 : ℝ),
      ((β + c) ^ α / Real.Gamma α * z ^ (α - 1) * Real.exp (-((β + c) * z))) * z ^ (1 / 2 : ℝ) =
      ∫ z in Ioi (0 : ℝ),
        ((β + c) ^ α / Real.Gamma α * z ^ (α - 1) * Real.exp (-((β + c) * z))) • z ^ (1 / 2 : ℝ) :=
    setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ (smul_eq_mul _ _).symm
  rw [hsmul_int, ← integral_gammaMeasure_eq_integral_Ioi hα hβc (fun z : ℝ ↦ z ^ (1 / 2 : ℝ)),
    integral_rpow_gammaMeasure hα hβc (by linarith : -α < (1 / 2 : ℝ))]
  have hpow_comb : (β / (β + c)) ^ α * (β + c) ^ (-(1 / 2 : ℝ)) =
      β ^ α * (c + β) ^ (-α - 1 / 2) := by
    rw [Real.div_rpow hβ.le hβc.le, div_eq_mul_inv, ← Real.rpow_neg hβc.le, mul_assoc,
      ← Real.rpow_add hβc, add_comm β c]
    congr 2
  calc ((β / (β + c)) ^ α * (√(2 * Real.pi) * √w)⁻¹) *
        ((β + c) ^ (-(1 / 2 : ℝ)) * Real.Gamma (α + 1 / 2) / Real.Gamma α)
      = ((β / (β + c)) ^ α * (β + c) ^ (-(1 / 2 : ℝ))) *
          (Real.Gamma (α + 1 / 2) / (√(2 * Real.pi) * Real.Gamma α * √w)) := by ring
    _ = β ^ α * Real.Gamma (α + 1 / 2) / (√(2 * Real.pi) * Real.Gamma α * √w) *
          (c + β) ^ (-α - 1 / 2) := by rw [hpow_comb]; ring

/-- Density-form marginalization of `inverseGammaPDFReal α β s` against the Gaussian likelihood
(`main.tex` lines 492–506). -/
theorem integral_inverseGammaPDFReal_mul_gaussianPDFReal {α β v τ : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hv : 0 < v) (hτ : 0 < τ) (x : ℝ) :
    ∫ s, inverseGammaPDFReal α β s *
        gaussianPDFReal 0 (Real.toNNReal (s * (1 + v * τ ^ 2))) x =
      β ^ α * Real.Gamma (α + 1 / 2) /
        (√(2 * Real.pi) * Real.Gamma α * √(1 + v * τ ^ 2)) *
        (x ^ 2 / (2 * (1 + v * τ ^ 2)) + β) ^ (-α - 1 / 2) := by
  let w : ℝ := 1 + v * τ ^ 2
  have h_eq : ∫ s, gaussianPDFReal 0 (Real.toNNReal (s * w)) x ∂(inverseGammaMeasure α β) =
      ∫ s, inverseGammaPDFReal α β s * gaussianPDFReal 0 (Real.toNNReal (s * w)) x := by
    rw [inverseGammaMeasure_eq_withDensity,
      integral_withDensity_eq_integral_toReal_smul (measurable_inverseGammaPDF α β)
        (ae_of_all _ fun s ↦ by rw [inverseGammaPDF_eq_ofReal]; exact ENNReal.ofReal_lt_top)]
    refine integral_congr_ae (ae_of_all _ fun s ↦ ?_)
    dsimp only []
    rw [toReal_inverseGammaPDF, smul_eq_mul]
  rw [← h_eq]
  exact integral_gaussianPDFReal_inverseGammaMeasure hα hβ hv hτ x

/-- Dimensionless marginalized likelihood factor
`v ↦ (1 + v * τ ^ 2) ^ (-1 / 2) * (1 + x ^ 2 / (2 * β * (1 + v * τ ^ 2))) ^ (-α - 1 / 2)`
arising in `\label{eq:l1-ig-1}`. -/
@[expose] def igLikelihoodFactor (α β τ x v : ℝ) : ℝ :=
  (1 + v * τ ^ 2) ^ (-(1 / 2 : ℝ)) *
    (1 + x ^ 2 / (2 * β * (1 + v * τ ^ 2))) ^ (-α - 1 / 2)

/-- Definitional unfolding of `igLikelihoodFactor`. -/
lemma igLikelihoodFactor_def (α β τ x v : ℝ) :
    igLikelihoodFactor α β τ x v =
      (1 + v * τ ^ 2) ^ (-(1 / 2 : ℝ)) *
        (1 + x ^ 2 / (2 * β * (1 + v * τ ^ 2))) ^ (-α - 1 / 2) := rfl

lemma igLikelihoodFactor_pos {α β τ x v : ℝ} (hβ : 0 < β) (hv : 0 < v) :
    0 < igLikelihoodFactor α β τ x v := by
  rw [igLikelihoodFactor_def]
  exact mul_pos (Real.rpow_pos_of_pos (by positivity) _) (Real.rpow_pos_of_pos (by positivity) _)

lemma igLikelihoodFactor_le_one {α β τ x v : ℝ} (hα : 0 < α) (hβ : 0 < β) (hv : 0 < v) :
    igLikelihoodFactor α β τ x v ≤ 1 := by
  rw [igLikelihoodFactor_def]
  have h1 : 1 ≤ 1 + v * τ ^ 2 := le_add_of_nonneg_right (mul_nonneg hv.le (sq_nonneg τ))
  have h2 : 1 ≤ 1 + x ^ 2 / (2 * β * (1 + v * τ ^ 2)) :=
    le_add_of_nonneg_right (by positivity)
  have hp1 : (1 + v * τ ^ 2) ^ (-(1 / 2 : ℝ)) ≤ 1 := by
    rw [Real.rpow_neg (zero_le_one.trans h1)]
    exact inv_le_one_of_one_le₀ (Real.one_le_rpow h1 (by norm_num))
  have hp2 : (1 + x ^ 2 / (2 * β * (1 + v * τ ^ 2))) ^ (-α - 1 / 2) ≤ 1 := by
    rw [show -α - 1 / 2 = -(α + 1 / 2) by ring, Real.rpow_neg (zero_le_one.trans h2)]
    exact inv_le_one_of_one_le₀ (Real.one_le_rpow h2 (by linarith))
  exact (mul_le_of_le_one_left (Real.rpow_nonneg (zero_le_one.trans h2) _) hp1).trans hp2

lemma measurable_igLikelihoodFactor (α β τ x : ℝ) :
    Measurable (igLikelihoodFactor α β τ x) := by
  have h1 : Measurable fun v : ℝ ↦ (1 + v * τ ^ 2) ^ (-(1 / 2 : ℝ)) :=
    (measurable_const.add (measurable_id.mul_const (τ ^ 2))).pow_const _
  have h2 : Measurable fun v : ℝ ↦
      (1 + x ^ 2 / (2 * β * (1 + v * τ ^ 2))) ^ (-α - 1 / 2) :=
    (measurable_const.add
      (measurable_const.div (measurable_const.mul
        (measurable_const.add (measurable_id.mul_const (τ ^ 2)))))).pow_const _
  exact h1.mul h2

/-- Rewriting `integral_gaussianPDFReal_inverseGammaMeasure` in terms of `igLikelihoodFactor`. -/
lemma integral_gaussianPDFReal_inverseGammaMeasure_eq_const_mul {α β v τ : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hv : 0 < v) (hτ : 0 < τ) (x : ℝ) :
    ∫ s, gaussianPDFReal 0 (Real.toNNReal (s * (1 + v * τ ^ 2))) x
        ∂(inverseGammaMeasure α β) =
      (β ^ (-(1 / 2 : ℝ)) * Real.Gamma (α + 1 / 2) / (√(2 * Real.pi) * Real.Gamma α)) *
        igLikelihoodFactor α β τ x v := by
  rw [integral_gaussianPDFReal_inverseGammaMeasure hα hβ hv hτ x, igLikelihoodFactor_def]
  have hw : 0 < 1 + v * τ ^ 2 := by positivity
  have harg : x ^ 2 / (2 * (1 + v * τ ^ 2)) + β =
      β * (1 + x ^ 2 / (2 * β * (1 + v * τ ^ 2))) := by
    field_simp [hβ.ne', hw.ne']; ring
  have hpos_fac : 0 < 1 + x ^ 2 / (2 * β * (1 + v * τ ^ 2)) := by positivity
  rw [harg, Real.mul_rpow hβ.le hpos_fac.le, Real.sqrt_eq_rpow (1 + v * τ ^ 2),
    div_mul_eq_div_div, div_eq_mul_inv (β ^ α * Real.Gamma (α + 1 / 2) / _), ← Real.rpow_neg hw.le]
  have hβ_pow : β ^ α * β ^ (-α - 1 / 2) = β ^ (-(1 / 2 : ℝ)) := by
    rw [← Real.rpow_add hβ]; congr 1; ring
  calc β ^ α * Real.Gamma (α + 1 / 2) /
        (√(2 * Real.pi) * Real.Gamma α) * (1 + v * τ ^ 2) ^ (-(1 / 2 : ℝ)) *
        (β ^ (-α - 1 / 2) * (1 + x ^ 2 / (2 * β * (1 + v * τ ^ 2))) ^ (-α - 1 / 2))
      = (β ^ α * β ^ (-α - 1 / 2)) * Real.Gamma (α + 1 / 2) / (√(2 * Real.pi) * Real.Gamma α) *
          ((1 + v * τ ^ 2) ^ (-(1 / 2 : ℝ)) *
            (1 + x ^ 2 / (2 * β * (1 + v * τ ^ 2))) ^ (-α - 1 / 2)) := by ring
    _ = (β ^ (-(1 / 2 : ℝ)) * Real.Gamma (α + 1 / 2) / (√(2 * Real.pi) * Real.Gamma α)) *
          ((1 + v * τ ^ 2) ^ (-(1 / 2 : ℝ)) *
            (1 + x ^ 2 / (2 * β * (1 + v * τ ^ 2))) ^ (-α - 1 / 2)) := by rw [hβ_pow]

/-- Integrability of `s ↦ gaussianPDFReal 0 (Real.toNNReal (s * (1 + v * τ ^ 2))) x` under
`inverseGammaMeasure α β` when `0 < α`, `0 < β`, `0 < v`, `0 < τ`. -/
lemma integrable_gaussianPDFReal_inverseGammaMeasure {α β v τ : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hv : 0 < v) (hτ : 0 < τ) (x : ℝ) :
    Integrable (fun s ↦ gaussianPDFReal 0 (Real.toNNReal (s * (1 + v * τ ^ 2))) x)
      (inverseGammaMeasure α β) := by
  let w : ℝ := 1 + v * τ ^ 2
  have hw : 0 < w := by dsimp only [w]; positivity
  have hmeas_g : Measurable fun s : ℝ ↦ gaussianPDFReal 0 (Real.toNNReal (s * w)) x :=
    measurable_uncurry_gaussianPDFReal.comp
      (measurable_const.prodMk ((measurable_id.mul_const w).real_toNNReal.prodMk measurable_const))
  rw [inverseGammaMeasure_of_pos hα hβ,
    integrable_map_measure hmeas_g.aestronglyMeasurable measurable_inv.aemeasurable]
  have hint_rpow : Integrable (fun z : ℝ ↦ (√(2 * Real.pi * w))⁻¹ * z ^ (1 / 2 : ℝ))
      (gammaMeasure α β) :=
    ((integrable_rpow_gammaMeasure_iff hα hβ (1 / 2 : ℝ)).mpr (by linarith)).const_mul _
  refine hint_rpow.mono' (hmeas_g.comp measurable_inv).aestronglyMeasurable ?_
  filter_upwards [ae_pos_gammaMeasure α β] with z hz
  have hz_pos : 0 < z := hz
  have hzw_pos : 0 < z⁻¹ * w := mul_pos (inv_pos.mpr hz_pos) hw
  dsimp only [Function.comp_apply]
  rw [Real.norm_of_nonneg (gaussianPDFReal_nonneg 0 (Real.toNNReal (z⁻¹ * w)) x),
    gaussianPDFReal_def, Real.coe_toNNReal _ hzw_pos.le]
  dsimp only []
  rw [sub_zero]
  have hsqrt : (√(2 * Real.pi * (z⁻¹ * w)))⁻¹ = (√(2 * Real.pi * w))⁻¹ * z ^ (1 / 2 : ℝ) := by
    rw [show 2 * Real.pi * (z⁻¹ * w) = (2 * Real.pi * w) * z⁻¹ by ring,
      Real.sqrt_mul (by positivity), Real.sqrt_inv, Real.sqrt_eq_rpow z, mul_inv, inv_inv]
  rw [hsqrt]
  exact mul_le_of_le_one_right (by positivity)
    (Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg x))
      (by positivity)))

/-- Integrability of `v ↦ igLikelihoodFactor α β τ x v * v ^ (-a - 1) * L v` on `Ioi 0`. -/
lemma integrableOn_igLikelihoodFactor_mul_prior {a K M : ℝ} {L : ℝ → ℝ}
    (hprior : IsGlobalLocalScalePrior a K M L) {α β : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (τ x : ℝ) :
    IntegrableOn (fun v : ℝ ↦ igLikelihoodFactor α β τ x v * v ^ (-a - 1) * L v) (Ioi 0) := by
  have hmeas : Measurable fun v : ℝ ↦
      igLikelihoodFactor α β τ x v * (K⁻¹ * localScalePDFReal a K L v) :=
    (measurable_igLikelihoodFactor α β τ x).mul
      (measurable_const.mul hprior.measurable_localScalePDFReal)
  refine hprior.integrableOn.mono' ?_ ?_
  · refine hmeas.aestronglyMeasurable.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
    rw [localScalePDFReal_of_pos a K L hv]
    have hK : K ≠ 0 := hprior.K_pos.ne'
    field_simp [hK]
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
    have hv_pos : 0 < v := hv
    have hL_pos : 0 < L v := (hprior.bounds v hv_pos).1
    have hfac_pos : 0 < igLikelihoodFactor α β τ x v := igLikelihoodFactor_pos hβ hv_pos
    have hfac_le : igLikelihoodFactor α β τ x v ≤ 1 := igLikelihoodFactor_le_one hα hβ hv_pos
    rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg hfac_pos.le
        (Real.rpow_nonneg hv_pos.le _)) hL_pos.le), mul_assoc]
    exact mul_le_of_le_one_left (mul_nonneg (Real.rpow_nonneg hv_pos.le _) hL_pos.le) hfac_le

/-- Helper: positivity of `∫ v in Ioi 0, g v` when `g` is integrable on `Ioi 0` and strictly
positive on `Ioi 0`. -/
private lemma setIntegral_Ioi_pos_of_pos {g : ℝ → ℝ} (hint : IntegrableOn g (Ioi 0))
    (hpos : ∀ v > 0, 0 < g v) : 0 < ∫ v in Ioi (0 : ℝ), g v := by
  rw [integral_pos_iff_support_of_nonneg_ae ?_ hint]
  · have hsup : Ioi (0 : ℝ) ⊆ Function.support g := fun v hv ↦ (hpos v hv).ne'
    have hvol : 0 < volume.restrict (Ioi (0 : ℝ)) (Ioi (0 : ℝ)) := by
      rw [Measure.restrict_apply measurableSet_Ioi, Set.inter_self, Real.volume_Ioi]
      exact pos_iff_ne_zero.mpr ENNReal.top_ne_zero
    exact hvol.trans_le (measure_mono hsup)
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
    exact (hpos v hv).le

/-- Positivity of `∫ v in Ioi 0, igLikelihoodFactor α β τ x v * v ^ (-a - 1) * L v`. -/
lemma setIntegral_igLikelihoodFactor_mul_prior_pos {a K M : ℝ} {L : ℝ → ℝ}
    (hprior : IsGlobalLocalScalePrior a K M L) {α β : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (τ x : ℝ) :
    0 < ∫ v in Ioi (0 : ℝ), igLikelihoodFactor α β τ x v * v ^ (-a - 1) * L v :=
  setIntegral_Ioi_pos_of_pos (integrableOn_igLikelihoodFactor_mul_prior hprior hα hβ τ x)
    fun v hv ↦ mul_pos (mul_pos (igLikelihoodFactor_pos hβ hv) (Real.rpow_pos_of_pos hv _))
      (hprior.bounds v hv).1

/-- Shared probability-measure and strict-positivity properties for
`(localScaleMeasure a K L)` and `(inverseGammaMeasure α β)`. -/
private lemma localScale_inverseGamma_measure_props {a K M : ℝ} {L : ℝ → ℝ}
    (hprior : IsGlobalLocalScalePrior a K M L) {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    IsProbabilityMeasure (localScaleMeasure a K L) ∧
      IsProbabilityMeasure (inverseGammaMeasure α β) ∧
      (∀ᵐ v ∂(localScaleMeasure a K L), 0 < v) ∧
      (∀ᵐ s ∂(inverseGammaMeasure α β), 0 < s) :=
  ⟨hprior.isProbabilityMeasure_localScaleMeasure,
    isProbabilityMeasure_inverseGammaMeasure hα hβ,
    IsGlobalLocalScalePrior.ae_pos_localScaleMeasure a K L,
    ae_pos_inverseGammaMeasure α β⟩

/-- Integrability of `p ↦ gaussianPDFReal 0 (Real.toNNReal (p.2 * (1 + p.1 * τ ^ 2))) x` under
`(localScaleMeasure a K L).prod (inverseGammaMeasure α β)` for ALL `x : ℝ`. -/
private lemma integrable_prod_gaussianPDFReal_inverseGamma {a K M : ℝ} {L : ℝ → ℝ}
    (hprior : IsGlobalLocalScalePrior a K M L) {α β τ : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hτ : 0 < τ) (x : ℝ) :
    Integrable (fun p : ℝ × ℝ ↦ gaussianPDFReal 0 (Real.toNNReal (p.2 * (1 + p.1 * τ ^ 2))) x)
      ((localScaleMeasure a K L).prod (inverseGammaMeasure α β)) := by
  obtain ⟨_, _, hLam, _⟩ := localScale_inverseGamma_measure_props hprior hα hβ
  have hm_prod : Measurable fun p : ℝ × ℝ ↦
      gaussianPDFReal 0 (Real.toNNReal (p.2 * (1 + p.1 * τ ^ 2))) x :=
    measurable_uncurry_gaussianPDFReal.comp
      (measurable_const.prodMk
        (((measurable_snd.mul (measurable_const.add
          (measurable_fst.mul_const (τ ^ 2)))).real_toNNReal).prodMk measurable_const))
  refine ⟨hm_prod.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_eNorm]
  have h1 : (∫⁻ p, ‖gaussianPDFReal 0 (Real.toNNReal (p.2 * (1 + p.1 * τ ^ 2))) x‖ₑ
      ∂((localScaleMeasure a K L).prod (inverseGammaMeasure α β))) =
      ∫⁻ p, ENNReal.ofReal (gaussianPDFReal 0 (Real.toNNReal (p.2 * (1 + p.1 * τ ^ 2))) x)
        ∂((localScaleMeasure a K L).prod (inverseGammaMeasure α β)) := by
    refine lintegral_congr fun p ↦ ?_
    rw [Real.eNorm_of_nonneg (gaussianPDFReal_nonneg _ _ _)]
  rw [h1, lintegral_prod _ hm_prod.ennreal_ofReal.aemeasurable]
  let c0 : ℝ := β ^ (-(1 / 2 : ℝ)) * Real.Gamma (α + 1 / 2) / (√(2 * Real.pi) * Real.Gamma α)
  have hc0_nn : 0 ≤ c0 := by
    dsimp only [c0]
    exact div_nonneg
      (mul_nonneg (Real.rpow_nonneg hβ.le _) (Real.Gamma_nonneg_of_nonneg (by linarith)))
      (mul_nonneg (Real.sqrt_nonneg _) (Real.Gamma_nonneg_of_nonneg hα.le))
  have h_inner : ∀ᵐ v ∂(localScaleMeasure a K L),
      (∫⁻ s, ENNReal.ofReal (gaussianPDFReal 0 (Real.toNNReal (s * (1 + v * τ ^ 2))) x)
        ∂(inverseGammaMeasure α β)) = ENNReal.ofReal (c0 * igLikelihoodFactor α β τ x v) := by
    filter_upwards [hLam] with v hv
    have hint_s := integrable_gaussianPDFReal_inverseGammaMeasure hα hβ hv hτ x
    rw [← ofReal_integral_eq_lintegral_ofReal hint_s
      (ae_of_all _ fun s ↦ gaussianPDFReal_nonneg _ _ _),
      integral_gaussianPDFReal_inverseGammaMeasure_eq_const_mul hα hβ hv hτ x]
  have h_outer_le : ∫⁻ v, ∫⁻ s, ENNReal.ofReal
      (gaussianPDFReal 0 (Real.toNNReal (s * (1 + v * τ ^ 2))) x)
      ∂(inverseGammaMeasure α β) ∂(localScaleMeasure a K L) ≤ ENNReal.ofReal c0 := by
    rw [lintegral_congr_ae h_inner]
    calc ∫⁻ v, ENNReal.ofReal (c0 * igLikelihoodFactor α β τ x v) ∂(localScaleMeasure a K L)
        ≤ ∫⁻ _, ENNReal.ofReal c0 ∂(localScaleMeasure a K L) := by
          refine lintegral_mono_ae ?_
          filter_upwards [hLam] with v hv
          exact ENNReal.ofReal_le_ofReal
            (mul_le_of_le_one_right hc0_nn (igLikelihoodFactor_le_one hα hβ hv))
      _ = ENNReal.ofReal c0 := by simp
  exact h_outer_le.trans_lt ENNReal.ofReal_lt_top

/-- Integrability of the Gaussian likelihood under
`globalLocalParamPrior (localScaleMeasure a K L) (inverseGammaMeasure α β) τ` for ALL `x : ℝ`
(including `x = 0`). -/
lemma integrable_gaussianPDFReal_globalLocalParamPrior_inverseGamma {a K M : ℝ} {L : ℝ → ℝ}
    (hprior : IsGlobalLocalScalePrior a K M L) {α β τ : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hτ : 0 < τ) (x : ℝ) :
    Integrable (fun q : (ℝ × ℝ) × ℝ ↦ gaussianPDFReal q.2 (Real.toNNReal q.1.2) x)
      (globalLocalParamPrior (localScaleMeasure a K L) (inverseGammaMeasure α β) τ) := by
  obtain ⟨_, _, hLam, hSig⟩ := localScale_inverseGamma_measure_props hprior hα hβ
  have hm : Measurable fun q : (ℝ × ℝ) × ℝ ↦ gaussianPDFReal q.2 (Real.toNNReal q.1.2) x :=
    measurable_uncurry_gaussianPDFReal.comp
      (measurable_snd.prodMk (measurable_fst.snd.real_toNNReal.prodMk measurable_const))
  refine ⟨hm.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_eNorm]
  have h1 : (∫⁻ q, ‖gaussianPDFReal q.2 (Real.toNNReal q.1.2) x‖ₑ
      ∂(globalLocalParamPrior (localScaleMeasure a K L) (inverseGammaMeasure α β) τ)) =
      ∫⁻ q, ENNReal.ofReal (gaussianPDFReal q.2 (Real.toNNReal q.1.2) x)
        ∂(globalLocalParamPrior (localScaleMeasure a K L) (inverseGammaMeasure α β) τ) := by
    refine lintegral_congr fun q ↦ ?_
    rw [Real.eNorm_of_nonneg (gaussianPDFReal_nonneg _ _ _)]
  have hcomp : ∫⁻ q, ENNReal.ofReal (gaussianPDFReal q.2 (Real.toNNReal q.1.2) x)
      ∂(globalLocalParamPrior (localScaleMeasure a K L) (inverseGammaMeasure α β) τ) =
      ∫⁻ p, ENNReal.ofReal (gaussianPDFReal 0 (Real.toNNReal (p.2 * (1 + p.1 * τ ^ 2))) x)
        ∂((localScaleMeasure a K L).prod (inverseGammaMeasure α β)) := by
    rw [globalLocalParamPrior_def, Measure.lintegral_compProd hm.ennreal_ofReal]
    refine lintegral_congr_ae ?_
    filter_upwards [ae_pos_prod hLam hSig] with p ⟨hp1, hp2⟩
    change ∫⁻ θ, ENNReal.ofReal (gaussianPDFReal θ (Real.toNNReal p.2) x)
        ∂(thetaPriorKernel τ p) = _
    rw [thetaPriorKernel_apply,
      ← ofReal_integral_eq_lintegral_ofReal
        (by simpa only [thetaPriorKernel_apply] using
          integrable_gaussianPDFReal_thetaPriorKernel hp2 p.1 τ x)
        (ae_of_all _ fun θ ↦ gaussianPDFReal_nonneg θ (Real.toNNReal p.2) x),
      integral_gaussianPDFReal_gaussianReal hp2 hp1 hτ x]
  rw [h1, hcomp]
  have hfin := (integrable_prod_gaussianPDFReal_inverseGamma hprior hα hβ hτ x).hasFiniteIntegral
  rw [hasFiniteIntegral_iff_eNorm] at hfin
  convert hfin using 2
  ext p
  rw [Real.eNorm_of_nonneg (gaussianPDFReal_nonneg _ _ _)]

/-- Integrability of `v ↦ h v * igLikelihoodFactor α β τ x v * v ^ (-a - 1) * L v` on `Ioi 0`
for measurable `h` bounded on `Ioi 0`. -/
private lemma integrableOn_mul_igLikelihoodFactor_mul_prior {a K M : ℝ} {L : ℝ → ℝ}
    (hprior : IsGlobalLocalScalePrior a K M L) {α β : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (τ x : ℝ)
    {h : ℝ → ℝ} (hh_meas : Measurable h) {B : ℝ} (hh_bd : ∀ v > 0, |h v| ≤ B) :
    IntegrableOn (fun v : ℝ ↦ h v * igLikelihoodFactor α β τ x v * v ^ (-a - 1) * L v)
      (Ioi 0) := by
  have hm : Measurable fun v : ℝ ↦
      h v * (igLikelihoodFactor α β τ x v * (K⁻¹ * localScalePDFReal a K L v)) :=
    hh_meas.mul ((measurable_igLikelihoodFactor α β τ x).mul
      (measurable_const.mul hprior.measurable_localScalePDFReal))
  refine ((integrableOn_igLikelihoodFactor_mul_prior hprior hα hβ τ x).const_mul
    (max B 0)).mono' ?_ ?_
  · refine hm.aestronglyMeasurable.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
    rw [localScalePDFReal_of_pos a K L hv]
    have hK : K ≠ 0 := hprior.K_pos.ne'
    field_simp [hK]
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
    have hv_pos : 0 < v := hv
    have hfac_nn : 0 ≤ igLikelihoodFactor α β τ x v * v ^ (-a - 1) * L v :=
      mul_nonneg (mul_nonneg (igLikelihoodFactor_pos hβ hv_pos).le
        (Real.rpow_nonneg hv_pos.le _)) (hprior.bounds v hv_pos).1.le
    rw [mul_assoc (h v) (igLikelihoodFactor α β τ x v),
      mul_assoc (h v) (igLikelihoodFactor α β τ x v * _),
      Real.norm_eq_abs, abs_mul, abs_of_nonneg hfac_nn]
    exact mul_le_mul_of_nonneg_right ((hh_bd v hv_pos).trans (le_max_left B 0)) hfac_nn

/-- Marginalization over `inverseGammaMeasure α β` for any measurable bounded `h : ℝ → ℝ`:
`∫ p, h p.1 * gaussianPDFReal 0 (toNNReal (p.2 * (1 + p.1 * τ ^ 2))) x ∂(πLam.prod πSig) =
  (c0 * K) * ∫ v in Ioi 0, h v * igLikelihoodFactor α β τ x v * v ^ (-a - 1) * L v`. -/
private lemma integral_prod_mul_gaussianPDFReal_inverseGamma {a K M : ℝ} {L : ℝ → ℝ}
    (hprior : IsGlobalLocalScalePrior a K M L) {α β τ : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hτ : 0 < τ) (x : ℝ)
    {h : ℝ → ℝ} (hh_meas : Measurable h) {B : ℝ} (hh_bd : ∀ v > 0, |h v| ≤ B) :
    ∫ p, h p.1 * gaussianPDFReal 0 (Real.toNNReal (p.2 * (1 + p.1 * τ ^ 2))) x
        ∂((localScaleMeasure a K L).prod (inverseGammaMeasure α β)) =
      (β ^ (-(1 / 2 : ℝ)) * Real.Gamma (α + 1 / 2) / (√(2 * Real.pi) * Real.Gamma α) * K) *
        ∫ v in Ioi (0 : ℝ), h v * igLikelihoodFactor α β τ x v * v ^ (-a - 1) * L v := by
  obtain ⟨_, _, hLam, hSig⟩ := localScale_inverseGamma_measure_props hprior hα hβ
  have hint_prod0 := integrable_prod_gaussianPDFReal_inverseGamma hprior hα hβ hτ x
  have hm_prod : Measurable fun p : ℝ × ℝ ↦
      h p.1 * gaussianPDFReal 0 (Real.toNNReal (p.2 * (1 + p.1 * τ ^ 2))) x :=
    (hh_meas.comp measurable_fst).mul
      (measurable_uncurry_gaussianPDFReal.comp
        (measurable_const.prodMk
          (((measurable_snd.mul (measurable_const.add
            (measurable_fst.mul_const (τ ^ 2)))).real_toNNReal).prodMk measurable_const)))
  have hint_prod : Integrable (fun p : ℝ × ℝ ↦
      h p.1 * gaussianPDFReal 0 (Real.toNNReal (p.2 * (1 + p.1 * τ ^ 2))) x)
      ((localScaleMeasure a K L).prod (inverseGammaMeasure α β)) := by
    refine (hint_prod0.const_mul (max B 0)).mono' hm_prod.aestronglyMeasurable ?_
    filter_upwards [ae_pos_prod hLam hSig] with p ⟨hp1, _⟩
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (gaussianPDFReal_nonneg _ _ _)]
    exact mul_le_mul_of_nonneg_right ((hh_bd p.1 hp1).trans (le_max_left B 0))
      (gaussianPDFReal_nonneg _ _ _)
  rw [MeasureTheory.integral_prod _ hint_prod]
  let c0 : ℝ := β ^ (-(1 / 2 : ℝ)) * Real.Gamma (α + 1 / 2) / (√(2 * Real.pi) * Real.Gamma α)
  have h_ae : ∀ᵐ v ∂(localScaleMeasure a K L),
      (∫ s, h v * gaussianPDFReal 0 (Real.toNNReal (s * (1 + v * τ ^ 2))) x
        ∂(inverseGammaMeasure α β)) = h v * (c0 * igLikelihoodFactor α β τ x v) := by
    filter_upwards [hLam] with v hv
    rw [integral_const_mul,
      integral_gaussianPDFReal_inverseGammaMeasure_eq_const_mul hα hβ hv hτ x]
  have hint_ig := integrableOn_mul_igLikelihoodFactor_mul_prior hprior hα hβ τ x hh_meas hh_bd
  rw [integral_congr_ae h_ae, localScaleMeasure_def,
    integral_withDensity_eq_integral_toReal_smul
      (hprior.measurable_localScalePDFReal.ennreal_ofReal)
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top),
    ← setIntegral_univ, ← Iic_union_Ioi (a := (0 : ℝ)),
    setIntegral_union (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi]
  · have hzero : ∫ v in Iic (0 : ℝ),
        (ENNReal.ofReal (localScalePDFReal a K L v)).toReal •
          (h v * (c0 * igLikelihoodFactor α β τ x v)) = 0 := by
      refine setIntegral_eq_zero_of_forall_eq_zero fun v hv ↦ ?_
      rw [localScalePDFReal_of_nonpos a K L hv, ENNReal.ofReal_zero, ENNReal.toReal_zero, zero_smul]
    have hpos : ∫ v in Ioi (0 : ℝ),
        (ENNReal.ofReal (localScalePDFReal a K L v)).toReal •
          (h v * (c0 * igLikelihoodFactor α β τ x v)) =
        (c0 * K) * ∫ v in Ioi (0 : ℝ),
          h v * igLikelihoodFactor α β τ x v * v ^ (-a - 1) * L v := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun v hv ↦ ?_
      rw [ENNReal.toReal_ofReal (hprior.localScalePDFReal_nonneg v),
        localScalePDFReal_of_pos a K L hv, smul_eq_mul]
      ring
    rw [hzero, zero_add, hpos]
  · refine IntegrableOn.congr_fun (integrableOn_zero (μ := volume) (s := Iic (0 : ℝ)))
      (fun v hv ↦ ?_) measurableSet_Iic
    rw [localScalePDFReal_of_nonpos a K L hv, ENNReal.ofReal_zero, ENNReal.toReal_zero, zero_smul]
  · refine IntegrableOn.congr_fun (hint_ig.const_mul (c0 * K)) (fun v hv ↦ ?_) measurableSet_Ioi
    rw [ENNReal.toReal_ofReal (hprior.localScalePDFReal_nonneg v),
      localScalePDFReal_of_pos a K L hv, smul_eq_mul]
    ring

/-- Exact formula for `globalLocalPartitionZ` under `localScaleMeasure a K L` and
`inverseGammaMeasure α β` for any `x : ℝ` (including `x = 0`). -/
theorem globalLocalPartitionZ_inverseGamma_eq {a K M : ℝ} {L : ℝ → ℝ}
    (hprior : IsGlobalLocalScalePrior a K M L) {α β τ : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hτ : 0 < τ) (x : ℝ) :
    globalLocalPartitionZ (localScaleMeasure a K L) (inverseGammaMeasure α β) τ x =
      (β ^ (-(1 / 2 : ℝ)) * Real.Gamma (α + 1 / 2) / (√(2 * Real.pi) * Real.Gamma α) * K) *
        ∫ v in Ioi (0 : ℝ), igLikelihoodFactor α β τ x v * v ^ (-a - 1) * L v := by
  obtain ⟨_, _, hLam, hSig⟩ := localScale_inverseGamma_measure_props hprior hα hβ
  have hint := integrable_gaussianPDFReal_globalLocalParamPrior_inverseGamma hprior hα hβ hτ x
  rw [globalLocalPartitionZ_eq_integral_prod hLam hSig hτ hint]
  have h1 := integral_prod_mul_gaussianPDFReal_inverseGamma hprior hα hβ hτ x
    (h := fun _ ↦ (1 : ℝ)) measurable_const (B := 1) (fun _ _ ↦ by norm_num)
  simpa only [one_mul] using h1

/-- Positivity of `globalLocalPartitionZ` under `localScaleMeasure a K L` and
`inverseGammaMeasure α β` for ALL `x : ℝ` (including `x = 0`). -/
lemma globalLocalPartitionZ_inverseGamma_pos {a K M : ℝ} {L : ℝ → ℝ}
    (hprior : IsGlobalLocalScalePrior a K M L) {α β τ : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hτ : 0 < τ) (x : ℝ) :
    0 < globalLocalPartitionZ (localScaleMeasure a K L) (inverseGammaMeasure α β) τ x := by
  rw [globalLocalPartitionZ_inverseGamma_eq hprior hα hβ hτ x]
  have hc0 : 0 < β ^ (-(1 / 2 : ℝ)) * Real.Gamma (α + 1 / 2) /
      (√(2 * Real.pi) * Real.Gamma α) * K :=
    mul_pos (div_pos (mul_pos (Real.rpow_pos_of_pos hβ _) (Real.Gamma_pos_of_pos (by linarith)))
      (mul_pos (Real.sqrt_pos.mpr (by positivity)) (Real.Gamma_pos_of_pos hα))) hprior.K_pos
  exact mul_pos hc0 (setIntegral_igLikelihoodFactor_mul_prior_pos hprior hα hβ τ x)

/-- Posterior expectation ratio formula for any measurable bounded function `h : ℝ → ℝ` of
`λ^2 = q.1.1` under `localScaleMeasure a K L` and `inverseGammaMeasure α β`. -/
theorem integral_fst_globalLocalPosterior_inverseGamma {a K M : ℝ} {L : ℝ → ℝ}
    (hprior : IsGlobalLocalScalePrior a K M L) {α β τ : ℝ}
    [IsProbabilityMeasure (localScaleMeasure a K L)]
    [IsProbabilityMeasure (inverseGammaMeasure α β)]
    (hα : 0 < α) (hβ : 0 < β) (hτ : 0 < τ) (x : ℝ)
    {h : ℝ → ℝ} (hh_meas : Measurable h) {B : ℝ} (hh_bd : ∀ v > 0, |h v| ≤ B) :
    ∫ q, h q.1.1
        ∂(globalLocalPosterior (localScaleMeasure a K L) (inverseGammaMeasure α β) τ x) =
      (∫ v in Ioi (0 : ℝ), h v * igLikelihoodFactor α β τ x v * v ^ (-a - 1) * L v) /
        (∫ v in Ioi (0 : ℝ), igLikelihoodFactor α β τ x v * v ^ (-a - 1) * L v) := by
  have hLam := IsGlobalLocalScalePrior.ae_pos_localScaleMeasure a K L
  have hSig := ae_pos_inverseGammaMeasure α β
  have hZ := globalLocalPartitionZ_inverseGamma_pos hprior hα hβ hτ x
  have hint := integrable_gaussianPDFReal_globalLocalParamPrior_inverseGamma hprior hα hβ hτ x
  let g : ℝ × ℝ → ℝ := fun p ↦ h p.1
  have hg_meas : Measurable g := hh_meas.comp measurable_fst
  have hg_bd : ∀ᵐ p ∂((localScaleMeasure a K L).prod (inverseGammaMeasure α β)), |g p| ≤ B := by
    filter_upwards [ae_pos_prod hLam hSig] with p ⟨hp1, _⟩
    exact hh_bd p.1 hp1
  have hg_int := integrable_fst_mul_gaussianPDFReal_of_ae_bounded hg_meas hg_bd hint
  rw [integral_fst_globalLocalPosterior hLam hSig hτ hZ hg_int,
    integral_prod_mul_gaussianPDFReal_inverseGamma hprior hα hβ hτ x hh_meas hh_bd,
    globalLocalPartitionZ_inverseGamma_eq hprior hα hβ hτ x]
  have hc0_ne : (β ^ (-(1 / 2 : ℝ)) * Real.Gamma (α + 1 / 2) /
      (√(2 * Real.pi) * Real.Gamma α) * K) ≠ 0 :=
    (mul_pos (div_pos (mul_pos (Real.rpow_pos_of_pos hβ _) (Real.Gamma_pos_of_pos (by linarith)))
      (mul_pos (Real.sqrt_pos.mpr (by positivity)) (Real.Gamma_pos_of_pos hα))) hprior.K_pos).ne'
  exact mul_div_mul_left _ _ hc0_ne

end InverseGammaMarginalization

/-! ### 2. Lemma 4 -/

section Lemma4

/-- Polynomial-vs-exponential bound `(1 + y) ^ (α + 1 / 2) ≤ ((α + 1 / 2) / α) ^ (α + 1 / 2) *
Real.exp (α * y)` for `0 < α` and `0 ≤ y`. -/
private lemma one_add_rpow_le_mul_exp {α y : ℝ} (hα : 0 < α) (hy : 0 ≤ y) :
    (1 + y) ^ (α + 1 / 2) ≤ ((α + 1 / 2) / α) ^ (α + 1 / 2) * Real.exp (α * y) := by
  let r : ℝ := α / (α + 1 / 2)
  have hr0 : 0 < r := by dsimp only [r]; positivity
  have hr1 : r ≤ 1 := by
    dsimp only [r]
    rw [div_le_one (by linarith)]
    linarith
  have h1 : 1 + y ≤ r⁻¹ * Real.exp (r * y) := by
    have hadd : 1 + r * y ≤ Real.exp (r * y) := by linarith [Real.add_one_le_exp (r * y)]
    have hlin : 1 + y ≤ r⁻¹ * (1 + r * y) := by
      rw [mul_add, mul_one, ← mul_assoc, inv_mul_cancel₀ hr0.ne', one_mul]
      linarith [(one_le_inv₀ hr0).mpr hr1]
    exact hlin.trans (mul_le_mul_of_nonneg_left hadd (inv_nonneg.mpr hr0.le))
  have hrpow := Real.rpow_le_rpow (by linarith) h1 (by linarith : 0 ≤ α + 1 / 2)
  rw [Real.mul_rpow (inv_nonneg.mpr hr0.le) (Real.exp_nonneg _), ← Real.exp_mul] at hrpow
  have hexp : r * y * (α + 1 / 2) = α * y := by
    dsimp only [r]
    field_simp [(by linarith : α + 1 / 2 ≠ 0)]
  rw [inv_div α (α + 1 / 2), hexp] at hrpow
  exact hrpow

/-- **Lemma 4 (`\label{lem:ig1}`, `main.tex` lines 483–489)**:
under `IsGlobalLocalScalePrior a K M L`, `0 < α`, `0 < β`, and `0 < η < min a (1 / 2)`, there
exists `C > 0` such that for all `τ ∈ Ioo 0 1` and `x : ℝ`,
`∫ q, (1 - shrinkageKappa τ q.1.1) ∂(globalLocalPosterior (localScaleMeasure a K L)
  (inverseGammaMeasure α β) τ x) ≤ C * τ ^ (2 * η) * Real.exp (α * x ^ 2 / (2 * β))`. -/
theorem lem_ig1 {a K M : ℝ} {L : ℝ → ℝ} (hprior : IsGlobalLocalScalePrior a K M L)
    {α β η : ℝ} [IsProbabilityMeasure (localScaleMeasure a K L)]
    [IsProbabilityMeasure (inverseGammaMeasure α β)]
    (hα : 0 < α) (hβ : 0 < β) (hη0 : 0 < η) (hη : η < min a (1 / 2)) :
    ∃ C > 0, ∀ τ ∈ Ioo (0 : ℝ) 1, ∀ x : ℝ,
      ∫ q, (1 - shrinkageKappa τ q.1.1)
          ∂(globalLocalPosterior (localScaleMeasure a K L) (inverseGammaMeasure α β) τ x) ≤
        C * τ ^ (2 * η) * Real.exp (α * x ^ 2 / (2 * β)) := by
  have hηa : η < a := hη.trans_le (min_le_left _ _)
  have hηhalf : η < 1 / 2 := hη.trans_le (min_le_right _ _)
  let D₀ : ℝ := ∫ v in Ioi (0 : ℝ), (1 + v) ^ (-(1 / 2 : ℝ)) * v ^ (-a - 1) * L v
  have hD₀_pos : 0 < D₀ := hprior.setIntegral_one_add_rpow_neg_half_pos
  let C_num : ℝ := K⁻¹ + M / (a - η)
  have hC_num_pos : 0 < C_num := add_pos (inv_pos.mpr hprior.K_pos)
    (div_pos hprior.M_pos (sub_pos.mpr hηa))
  let C_exp : ℝ := ((α + 1 / 2) / α) ^ (α + 1 / 2)
  have hC_exp_pos : 0 < C_exp := Real.rpow_pos_of_pos (by positivity) _
  refine ⟨C_num * C_exp / D₀, by positivity, fun τ ⟨hτ0, hτ1⟩ x ↦ ?_⟩
  have hh_meas : Measurable fun v : ℝ ↦ 1 - shrinkageKappa τ v :=
    measurable_const.sub ((measurable_const.add (measurable_id.mul_const (τ ^ 2))).inv)
  rw [integral_fst_globalLocalPosterior_inverseGamma hprior hα hβ hτ0 x hh_meas (B := 1)
    fun v hv ↦ by
      rw [abs_of_nonneg (one_sub_shrinkageKappa_nonneg τ hv.le)]
      exact one_sub_shrinkageKappa_le_one τ hv.le]
  let N : ℝ := ∫ v in Ioi (0 : ℝ),
    (1 - shrinkageKappa τ v) * igLikelihoodFactor α β τ x v * v ^ (-a - 1) * L v
  let D : ℝ := ∫ v in Ioi (0 : ℝ), igLikelihoodFactor α β τ x v * v ^ (-a - 1) * L v
  have hN_le : N ≤ C_num * τ ^ (2 * η) := by
    have hint_N := integrableOn_mul_igLikelihoodFactor_mul_prior hprior hα hβ τ x hh_meas (B := 1)
      fun v hv ↦ by
        rw [abs_of_nonneg (one_sub_shrinkageKappa_nonneg τ hv.le)]
        exact one_sub_shrinkageKappa_le_one τ hv.le
    have h_dom : N ≤ τ ^ 2 * ∫ v in Ioi (0 : ℝ),
        v * (1 + v * τ ^ 2) ^ (-(3 / 2 : ℝ)) * v ^ (-a - 1) * L v := by
      rw [← integral_const_mul]
      refine setIntegral_mono_on hint_N
        ((hprior.integrableOn_mul_one_add_mul_sq_rpow_neg_three_halves hτ0.ne').const_mul _)
        measurableSet_Ioi fun v hv ↦ ?_
      have hv_pos : 0 < v := hv
      have hw : 0 < 1 + v * τ ^ 2 := by positivity
      have h2 : 1 ≤ 1 + x ^ 2 / (2 * β * (1 + v * τ ^ 2)) :=
        le_add_of_nonneg_right (by positivity)
      have hp2 : (1 + x ^ 2 / (2 * β * (1 + v * τ ^ 2))) ^ (-α - 1 / 2) ≤ 1 := by
        rw [show -α - 1 / 2 = -(α + 1 / 2) by ring, Real.rpow_neg (zero_le_one.trans h2)]
        exact inv_le_one_of_one_le₀ (Real.one_le_rpow h2 (by linarith))
      have hpow_comb : (1 + v * τ ^ 2) ^ (-1 : ℝ) * (1 + v * τ ^ 2) ^ (-(1 / 2 : ℝ)) =
          (1 + v * τ ^ 2) ^ (-(3 / 2 : ℝ)) := by
        rw [← Real.rpow_add hw]; congr 1; norm_num
      have h_id : (1 - shrinkageKappa τ v) * (1 + v * τ ^ 2) ^ (-(1 / 2 : ℝ)) =
          τ ^ 2 * (v * (1 + v * τ ^ 2) ^ (-(3 / 2 : ℝ))) := by
        rw [one_sub_shrinkageKappa hw, div_eq_mul_inv, ← Real.rpow_neg_one, ← hpow_comb]; ring
      calc (1 - shrinkageKappa τ v) * igLikelihoodFactor α β τ x v * v ^ (-a - 1) * L v
          = ((1 - shrinkageKappa τ v) * (1 + v * τ ^ 2) ^ (-(1 / 2 : ℝ))) *
              (1 + x ^ 2 / (2 * β * (1 + v * τ ^ 2))) ^ (-α - 1 / 2) * v ^ (-a - 1) * L v := by
            rw [igLikelihoodFactor_def]; ring
        _ ≤ ((1 - shrinkageKappa τ v) * (1 + v * τ ^ 2) ^ (-(1 / 2 : ℝ))) *
              1 * v ^ (-a - 1) * L v := by
            refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hp2 (mul_nonneg
                (one_sub_shrinkageKappa_nonneg τ hv_pos.le) (Real.rpow_nonneg hw.le _)))
              (Real.rpow_nonneg hv_pos.le _)) (hprior.bounds v hv_pos).1.le
        _ = τ ^ 2 * (v * (1 + v * τ ^ 2) ^ (-(3 / 2 : ℝ)) * v ^ (-a - 1) * L v) := by
            rw [h_id]; ring
    have hτ2_le : τ ^ 2 ≤ τ ^ (2 * η) := by
      rw [← Real.rpow_natCast τ 2]
      exact Real.rpow_le_rpow_of_exponent_ge hτ0 hτ1.le (by norm_num; linarith)
    calc N ≤ τ ^ 2 * (K⁻¹ + M * τ ^ (-2 + 2 * η) / (a - η)) :=
          h_dom.trans (mul_le_mul_of_nonneg_left
            (hprior.setIntegral_mul_one_add_mul_sq_le hτ0 hη0 hη) (sq_nonneg τ))
      _ = K⁻¹ * τ ^ 2 + M * (τ ^ (↑(2 : ℕ) : ℝ) * τ ^ (-2 + 2 * η)) / (a - η) := by
          rw [Real.rpow_natCast]; ring
      _ = K⁻¹ * τ ^ 2 + M * τ ^ (2 * η) / (a - η) := by
          rw [← Real.rpow_add hτ0, show (↑(2 : ℕ) : ℝ) + (-2 + 2 * η) = 2 * η by norm_num]
      _ ≤ K⁻¹ * τ ^ (2 * η) + M * τ ^ (2 * η) / (a - η) :=
          add_le_add_left (mul_le_mul_of_nonneg_left hτ2_le (inv_nonneg.mpr hprior.K_pos.le)) _
      _ = C_num * τ ^ (2 * η) := by dsimp only [C_num]; ring
  let y : ℝ := x ^ 2 / (2 * β)
  have hy : 0 ≤ y := by dsimp only [y]; positivity
  have hD_ge : (1 + y) ^ (-α - 1 / 2) * D₀ ≤ D := by
    have h1_int : IntegrableOn (fun v : ℝ ↦ (1 + v) ^ (-(1 / 2 : ℝ)) * v ^ (-a - 1) * L v)
        (Ioi 0) := by
      simpa only [one_pow, mul_one] using hprior.integrableOn_one_add_mul_sq_rpow_neg_half 1
    rw [← integral_const_mul]
    refine setIntegral_mono_on (h1_int.const_mul _)
      (integrableOn_igLikelihoodFactor_mul_prior hprior hα hβ τ x)
      measurableSet_Ioi fun v hv ↦ ?_
    have hv_pos : 0 < v := hv
    have hw1 : 0 < 1 + v * τ ^ 2 := by positivity
    have hw1_ge : 1 ≤ 1 + v * τ ^ 2 := le_add_of_nonneg_right (mul_nonneg hv_pos.le (sq_nonneg τ))
    have hτ2_le1 : τ ^ 2 ≤ 1 := by nlinarith
    have hw_le : 1 + v * τ ^ 2 ≤ 1 + v := by nlinarith [hv_pos, hτ2_le1]
    have hp1 : (1 + v) ^ (-(1 / 2 : ℝ)) ≤ (1 + v * τ ^ 2) ^ (-(1 / 2 : ℝ)) := by
      rw [Real.rpow_neg (by linarith [hv_pos]), Real.rpow_neg hw1.le]
      exact inv_anti₀ (Real.rpow_pos_of_pos hw1 _) (Real.rpow_le_rpow hw1.le hw_le (by norm_num))
    have harg_le : 1 + x ^ 2 / (2 * β * (1 + v * τ ^ 2)) ≤ 1 + y := by
      dsimp only [y]
      have hdiv : x ^ 2 / (2 * β * (1 + v * τ ^ 2)) ≤ x ^ 2 / (2 * β) :=
        div_le_div_of_nonneg_left (sq_nonneg x) (by positivity)
          (le_mul_of_one_le_right (by positivity) hw1_ge)
      linarith
    have hp2 : (1 + y) ^ (-α - 1 / 2) ≤ (1 + x ^ 2 / (2 * β * (1 + v * τ ^ 2))) ^ (-α - 1 / 2) := by
      rw [show -α - 1 / 2 = -(α + 1 / 2) by ring, Real.rpow_neg (by linarith),
        Real.rpow_neg (by positivity)]
      exact inv_anti₀ (Real.rpow_pos_of_pos (by positivity) _)
        (Real.rpow_le_rpow (by positivity) harg_le (by linarith))
    rw [igLikelihoodFactor_def]
    calc (1 + y) ^ (-α - 1 / 2) * ((1 + v) ^ (-(1 / 2 : ℝ)) * v ^ (-a - 1) * L v)
        = ((1 + v) ^ (-(1 / 2 : ℝ)) * (1 + y) ^ (-α - 1 / 2)) * v ^ (-a - 1) * L v := by ring
      _ ≤ ((1 + v * τ ^ 2) ^ (-(1 / 2 : ℝ)) *
            (1 + x ^ 2 / (2 * β * (1 + v * τ ^ 2))) ^ (-α - 1 / 2)) * v ^ (-a - 1) * L v :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (mul_le_mul hp1 hp2 (Real.rpow_nonneg (by linarith) _) (Real.rpow_nonneg hw1.le _))
            (Real.rpow_nonneg hv_pos.le _)) (hprior.bounds v hv_pos).1.le
  have hD_low_pos : 0 < (1 + y) ^ (-α - 1 / 2) * D₀ :=
    mul_pos (Real.rpow_pos_of_pos (by linarith) _) hD₀_pos
  have hinv_pow : ((1 + y) ^ (-α - 1 / 2))⁻¹ = (1 + y) ^ (α + 1 / 2) := by
    rw [show -α - 1 / 2 = -(α + 1 / 2) by ring, Real.rpow_neg (by linarith), inv_inv]
  calc N / D ≤ (C_num * τ ^ (2 * η)) / ((1 + y) ^ (-α - 1 / 2) * D₀) :=
        div_le_div₀ (by positivity) hN_le hD_low_pos hD_ge
    _ = (C_num / D₀) * ((1 + y) ^ (-α - 1 / 2))⁻¹ * τ ^ (2 * η) := by ring
    _ = (C_num / D₀) * (1 + y) ^ (α + 1 / 2) * τ ^ (2 * η) := by rw [hinv_pow]
    _ ≤ (C_num / D₀) * (C_exp * Real.exp (α * y)) * τ ^ (2 * η) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (one_add_rpow_le_mul_exp hα hy) (by positivity))
          (Real.rpow_nonneg hτ0.le _)
    _ = (C_num * C_exp / D₀) * τ ^ (2 * η) * Real.exp (α * x ^ 2 / (2 * β)) := by
        dsimp only [y]; ring

end Lemma4

/-! ### 3. Lemma 5 -/

section Lemma5

/-- **Lemma 5 (`\label{lem:ig2}`, `main.tex` lines 541–546)**:
under `IsGlobalLocalScalePrior a K M L`, `a + 1 < α`, `0 < β`, and `0 < u < 1`,
there exists `C > 0` such that for all `τ ∈ Ioo 0 1` and all `x ≠ 0`,
`∫ q, (if u < shrinkageKappa τ q.1.1 then shrinkageKappa τ q.1.1 else 0)
  ∂(globalLocalPosterior (localScaleMeasure a K L) (inverseGammaMeasure α β) τ x) ≤
  C * τ ^ (-2 * a) * |x| ^ (2 * a - 2 * α - 1) * (1 + √2 * |x|)`. -/
theorem lem_ig2 {a K M : ℝ} {L : ℝ → ℝ} (hprior : IsGlobalLocalScalePrior a K M L)
    {α β u : ℝ} [IsProbabilityMeasure (localScaleMeasure a K L)]
    [IsProbabilityMeasure (inverseGammaMeasure α β)]
    (hα : a + 1 < α) (hβ : 0 < β)
    (hu0 : 0 < u) (hu1 : u < 1) :
    ∃ C > 0, ∀ τ ∈ Ioo (0 : ℝ) 1, ∀ x : ℝ, x ≠ 0 →
      ∫ q, (if u < shrinkageKappa τ q.1.1 then shrinkageKappa τ q.1.1 else 0)
          ∂(globalLocalPosterior (localScaleMeasure a K L) (inverseGammaMeasure α β) τ x) ≤
        C * τ ^ (-2 * a) * |x| ^ (2 * a - 2 * α - 1) * (1 + √2 * |x|) := by
  have ha0 : 0 < a := hprior.a_pos
  have hα0 : 0 < α := by linarith
  have hL1_pos : 0 < L 1 := (hprior.bounds 1 zero_lt_one).1
  have h2a_pos : 0 < 1 - (2 : ℝ) ^ (-a) := by
    have hlt : 1 < (2 : ℝ) ^ a := by
      simpa using Real.rpow_lt_rpow_of_exponent_lt one_lt_two ha0
    rw [Real.rpow_neg zero_le_two]
    linarith [inv_lt_one_of_one_lt₀ hlt]
  let C_num : ℝ := (u / (2 * β)) ^ (-α - 1 / 2) * K⁻¹
  let C_den : ℝ := L 1 * (1 + (2 * β)⁻¹) ^ (-α - 1 / 2) * (a⁻¹ * (1 - (2 : ℝ) ^ (-a)))
  have hC_num_pos : 0 < C_num :=
    mul_pos (Real.rpow_pos_of_pos (by positivity) _) (inv_pos.mpr hprior.K_pos)
  have hC_den_pos : 0 < C_den :=
    mul_pos (mul_pos hL1_pos (Real.rpow_pos_of_pos (by positivity) _))
      (mul_pos (inv_pos.mpr ha0) h2a_pos)
  refine ⟨max 1 (C_num / C_den), lt_of_lt_of_le zero_lt_one (le_max_left _ _),
    fun τ ⟨hτ0, hτ1⟩ x hx ↦ ?_⟩
  have hx_abs_pos : 0 < |x| := abs_pos.mpr hx
  have hLam := IsGlobalLocalScalePrior.ae_pos_localScaleMeasure a K L
  let h : ℝ → ℝ := fun v ↦ if u < shrinkageKappa τ v then shrinkageKappa τ v else 0
  have hh_meas : Measurable h := by
    have hk : Measurable fun v : ℝ ↦ shrinkageKappa τ v :=
      (measurable_const.add (measurable_id.mul_const (τ ^ 2))).inv
    exact Measurable.ite (measurableSet_lt measurable_const hk) hk measurable_const
  by_cases hx1 : |x| ≤ 1
  · have hlhs_le_one : ∫ q, h q.1.1
        ∂(globalLocalPosterior (localScaleMeasure a K L) (inverseGammaMeasure α β) τ x) ≤ 1 := by
      have hmem := ae_shrinkageKappa_mem_Icc_globalLocalPosterior
        (πSig := inverseGammaMeasure α β) hLam τ x
      have hint_h : Integrable (fun q : (ℝ × ℝ) × ℝ ↦ h q.1.1)
          (globalLocalPosterior (localScaleMeasure a K L) (inverseGammaMeasure α β) τ x) := by
        refine Integrable.of_mem_Icc 0 1 (hh_meas.comp measurable_fst.fst).aemeasurable ?_
        filter_upwards [hmem] with q ⟨hq0, hq1⟩
        dsimp only [h]; split_ifs <;> exact ⟨by linarith, by linarith⟩
      calc ∫ q, h q.1.1
            ∂(globalLocalPosterior (localScaleMeasure a K L) (inverseGammaMeasure α β) τ x)
          ≤ ∫ _, (1 : ℝ)
              ∂(globalLocalPosterior (localScaleMeasure a K L) (inverseGammaMeasure α β) τ x) := by
            refine integral_mono_ae hint_h (integrable_const 1) ?_
            filter_upwards [hmem] with q ⟨_, hq1⟩
            dsimp only [h]; split_ifs <;> linarith
        _ = 1 := by simp
    have hτ_ge : 1 ≤ τ ^ (-2 * a) := by
      rw [show -2 * a = -(2 * a) by ring, Real.rpow_neg hτ0.le]
      exact (one_le_inv₀ (Real.rpow_pos_of_pos hτ0 _)).mpr
        (Real.rpow_le_one hτ0.le hτ1.le (by linarith))
    have hx_ge : 1 ≤ |x| ^ (2 * a - 2 * α - 1) := by
      rw [show 2 * a - 2 * α - 1 = -(2 * α + 1 - 2 * a) by ring, Real.rpow_neg hx_abs_pos.le]
      exact (one_le_inv₀ (Real.rpow_pos_of_pos hx_abs_pos _)).mpr
        (Real.rpow_le_one hx_abs_pos.le hx1 (by linarith))
    refine hlhs_le_one.trans ?_
    calc (1 : ℝ) = 1 * 1 * 1 * 1 := by ring
      _ ≤ max 1 (C_num / C_den) * τ ^ (-2 * a) * |x| ^ (2 * a - 2 * α - 1) * (1 + √2 * |x|) :=
          mul_le_mul (mul_le_mul (mul_le_mul (le_max_left 1 _) hτ_ge zero_le_one
            (le_trans zero_le_one (le_max_left 1 _))) hx_ge zero_le_one (by positivity))
            (le_add_of_nonneg_right (by positivity)) zero_le_one (by positivity)
  · have hx_ge1 : 1 ≤ |x| := le_of_not_ge hx1
    have hx_sq_ge1 : 1 ≤ x ^ 2 := by rw [← sq_abs]; nlinarith
    have hh_bd : ∀ v > 0, |h v| ≤ 1 := fun v hv ↦ by
      dsimp only [h]; split_ifs
      · rw [abs_of_nonneg (shrinkageKappa_nonneg τ hv.le)]; exact shrinkageKappa_le_one τ hv.le
      · simp
    rw [integral_fst_globalLocalPosterior_inverseGamma hprior hα0 hβ hτ0 x hh_meas (B := 1) hh_bd]
    let N : ℝ := ∫ v in Ioi (0 : ℝ), h v * igLikelihoodFactor α β τ x v * v ^ (-a - 1) * L v
    let D : ℝ := ∫ v in Ioi (0 : ℝ), igLikelihoodFactor α β τ x v * v ^ (-a - 1) * L v
    have hint_N := integrableOn_mul_igLikelihoodFactor_mul_prior hprior hα0 hβ τ x hh_meas hh_bd
    have hN_le : N ≤ C_num * |x| ^ (-2 * α - 1) := by
      have h_pt : N ≤ ∫ v in Ioi (0 : ℝ),
          ((u / (2 * β)) ^ (-α - 1 / 2) * |x| ^ (-2 * α - 1)) * (v ^ (-a - 1) * L v) := by
        refine setIntegral_mono_on hint_N (hprior.integrableOn.const_mul _)
          measurableSet_Ioi fun v hv ↦ ?_
        have hv_pos : 0 < v := hv
        have hL_nn : 0 ≤ L v := (hprior.bounds v hv_pos).1.le
        dsimp only [h]
        by_cases hku : u < shrinkageKappa τ v
        · simp only [hku, ↓reduceIte]
          have hv_lt : v < (1 - u) / (u * τ ^ 2) :=
            (lt_shrinkageKappa_iff hu0 hτ0 hv_pos.le).mp hku
          have hτ2 : 0 < τ ^ 2 := sq_pos_of_pos hτ0
          have hvτ2 : v * τ ^ 2 < (1 - u) / u := by
            rw [lt_div_iff₀ hu0]; linarith [(lt_div_iff₀ (mul_pos hu0 hτ2)).mp hv_lt]
          have hw_lt : 1 + v * τ ^ 2 < u⁻¹ := by
            have h1 : (1 - u) / u = u⁻¹ - 1 := by field_simp [hu0.ne']
            linarith
          have hw_pos : 0 < 1 + v * τ ^ 2 := by positivity
          have hw_ge1 : 1 ≤ 1 + v * τ ^ 2 := le_add_of_nonneg_right (mul_nonneg hv_pos.le hτ2.le)
          have hk_fac : shrinkageKappa τ v * (1 + v * τ ^ 2) ^ (-(1 / 2 : ℝ)) ≤ 1 := by
            rw [shrinkageKappa_def, Real.rpow_neg hw_pos.le]
            exact (mul_le_of_le_one_left (inv_nonneg.mpr (Real.rpow_nonneg hw_pos.le _))
              (inv_le_one_of_one_le₀ hw_ge1)).trans
              (inv_le_one_of_one_le₀ (Real.one_le_rpow hw_ge1 (by norm_num)))
          have harg_gt : (u / (2 * β)) * x ^ 2 ≤ 1 + x ^ 2 / (2 * β * (1 + v * τ ^ 2)) := by
            have h1 : (u / (2 * β)) * x ^ 2 ≤ x ^ 2 / (2 * β * (1 + v * τ ^ 2)) := by
              rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
              have huw : u * (1 + v * τ ^ 2) ≤ 1 := by
                have := mul_le_mul_of_nonneg_left hw_lt.le hu0.le
                rwa [mul_inv_cancel₀ hu0.ne'] at this
              calc u * x ^ 2 * (2 * β * (1 + v * τ ^ 2))
                  = (x ^ 2 * (2 * β)) * (u * (1 + v * τ ^ 2)) := by ring
                _ ≤ (x ^ 2 * (2 * β)) * 1 := mul_le_mul_of_nonneg_left huw (by positivity)
                _ = x ^ 2 * (2 * β) := mul_one _
            linarith
          have hp_lik : (1 + x ^ 2 / (2 * β * (1 + v * τ ^ 2))) ^ (-α - 1 / 2) ≤
              (u / (2 * β)) ^ (-α - 1 / 2) * |x| ^ (-2 * α - 1) := by
            have hux_pos : 0 < (u / (2 * β)) * x ^ 2 := by positivity
            have h1 : (1 + x ^ 2 / (2 * β * (1 + v * τ ^ 2))) ^ (-α - 1 / 2) ≤
                ((u / (2 * β)) * x ^ 2) ^ (-α - 1 / 2) := by
              rw [show -α - 1 / 2 = -(α + 1 / 2) by ring, Real.rpow_neg (by positivity),
                Real.rpow_neg hux_pos.le]
              exact inv_anti₀ (Real.rpow_pos_of_pos hux_pos _)
                (Real.rpow_le_rpow hux_pos.le harg_gt (by linarith))
            have hx_pow : (x ^ 2) ^ (-α - 1 / 2) = |x| ^ (-2 * α - 1) := by
              rw [← sq_abs x, ← Real.rpow_natCast |x| 2, ← Real.rpow_mul hx_abs_pos.le]
              congr 1; ring
            rwa [Real.mul_rpow (by positivity) (sq_nonneg x), hx_pow] at h1
          rw [igLikelihoodFactor_def]
          calc shrinkageKappa τ v * ((1 + v * τ ^ 2) ^ (-(1 / 2 : ℝ)) *
                (1 + x ^ 2 / (2 * β * (1 + v * τ ^ 2))) ^ (-α - 1 / 2)) * v ^ (-a - 1) * L v
              = (shrinkageKappa τ v * (1 + v * τ ^ 2) ^ (-(1 / 2 : ℝ))) *
                  (1 + x ^ 2 / (2 * β * (1 + v * τ ^ 2))) ^ (-α - 1 / 2) *
                  (v ^ (-a - 1) * L v) := by ring
            _ ≤ 1 * ((u / (2 * β)) ^ (-α - 1 / 2) * |x| ^ (-2 * α - 1)) *
                  (v ^ (-a - 1) * L v) :=
                mul_le_mul_of_nonneg_right (mul_le_mul hk_fac hp_lik
                  (Real.rpow_nonneg (by positivity) _) zero_le_one)
                  (mul_nonneg (Real.rpow_nonneg hv_pos.le _) hL_nn)
            _ = ((u / (2 * β)) ^ (-α - 1 / 2) * |x| ^ (-2 * α - 1)) * (v ^ (-a - 1) * L v) := by
                ring
        · simp only [hku, ↓reduceIte, zero_mul]
          exact mul_nonneg (by positivity) (mul_nonneg (Real.rpow_nonneg hv_pos.le _) hL_nn)
      rw [integral_const_mul, hprior.integral_eq_inv] at h_pt
      calc N ≤ ((u / (2 * β)) ^ (-α - 1 / 2) * |x| ^ (-2 * α - 1)) * K⁻¹ := h_pt
        _ = C_num * |x| ^ (-2 * α - 1) := by dsimp only [C_num]; ring
    let A : ℝ := x ^ 2 / τ ^ 2
    let B_pt : ℝ := 2 * x ^ 2 / τ ^ 2
    have hA_ge1 : 1 ≤ A := by
      dsimp only [A]; rw [one_le_div (sq_pos_of_pos hτ0)]; nlinarith [sq_nonneg τ]
    have hA_pos : 0 < A := zero_lt_one.trans_le hA_ge1
    have hAB : A < B_pt := div_lt_div_of_pos_right (by linarith) (sq_pos_of_pos hτ0)
    have hD_ge : C_den * (1 + √2 * |x|)⁻¹ * τ ^ (2 * a) * |x| ^ (-2 * a) ≤ D := by
      have hsub_int : D ≥ ∫ v in Ioc A B_pt,
          igLikelihoodFactor α β τ x v * v ^ (-a - 1) * L v := by
        refine setIntegral_mono_set (integrableOn_igLikelihoodFactor_mul_prior hprior hα0 hβ τ x)
          ?_ (Eventually.of_forall fun v hv ↦ hA_pos.trans hv.1)
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
        have hv_pos : 0 < v := hv
        exact mul_nonneg (mul_nonneg (igLikelihoodFactor_pos hβ hv_pos).le
          (Real.rpow_nonneg hv_pos.le _)) (hprior.bounds v hv_pos).1.le
      have hrpow_eval : ∫ v in Ioc A B_pt, v ^ (-a - 1) =
          (a⁻¹ * (1 - (2 : ℝ) ^ (-a))) * τ ^ (2 * a) * |x| ^ (-2 * a) := by
        have hunion := setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
          ((integrableOn_Ioi_rpow_of_lt (by linarith : -a - 1 < -1) hA_pos).mono_set
            Ioc_subset_Ioi_self)
          (integrableOn_Ioi_rpow_of_lt (by linarith : -a - 1 < -1) (hA_pos.trans hAB))
        rw [Ioc_union_Ioi_eq_Ioi hAB.le,
          integral_Ioi_rpow_of_lt (by linarith : -a - 1 < -1) hA_pos,
          integral_Ioi_rpow_of_lt (by linarith : -a - 1 < -1) (hA_pos.trans hAB)] at hunion
        have hden : -a - 1 + 1 = -a := by ring
        rw [hden] at hunion
        have hB_pow : B_pt ^ (-a) = (2 : ℝ) ^ (-a) * A ^ (-a) := by
          have : B_pt = 2 * A := by dsimp only [A, B_pt]; ring
          rw [this, Real.mul_rpow zero_le_two hA_pos.le]
        have hA_pow : A ^ (-a) = τ ^ (2 * a) * |x| ^ (-2 * a) := by
          dsimp only [A]
          rw [Real.div_rpow (sq_nonneg x) (sq_nonneg τ), ← sq_abs x,
            ← Real.rpow_natCast |x| 2, ← Real.rpow_natCast τ 2,
            ← Real.rpow_mul hx_abs_pos.le, ← Real.rpow_mul hτ0.le,
            div_eq_mul_inv, ← Real.rpow_neg hτ0.le]
          ring_nf
        rw [hB_pow, hA_pow] at hunion
        have hdiff : ∫ v in Ioc A B_pt, v ^ (-a - 1) =
            -(τ ^ (2 * a) * |x| ^ (-2 * a)) / -a -
              -((2 : ℝ) ^ (-a) * (τ ^ (2 * a) * |x| ^ (-2 * a))) / -a := by linarith
        rw [hdiff]; field_simp [ha0.ne']
      have h_low_Ioc : ∫ v in Ioc A B_pt,
          (L 1 * (1 + (2 * β)⁻¹) ^ (-α - 1 / 2) * (1 + √2 * |x|)⁻¹) * v ^ (-a - 1) ≤
          ∫ v in Ioc A B_pt, igLikelihoodFactor α β τ x v * v ^ (-a - 1) * L v := by
        refine setIntegral_mono_on
          ((integrableOn_Ioi_rpow_of_lt (by linarith : -a - 1 < -1) hA_pos).mono_set
            Ioc_subset_Ioi_self |>.const_mul _)
          ((integrableOn_igLikelihoodFactor_mul_prior hprior hα0 hβ τ x).mono_set
            (fun v hv ↦ hA_pos.trans hv.1))
          measurableSet_Ioc fun v hv ↦ ?_
        have hv_pos : 0 < v := hA_pos.trans hv.1
        have hLv : L 1 ≤ L v := hprior.monotoneOn zero_lt_one hv_pos (hA_ge1.trans hv.1.le)
        have hvτ_ge : x ^ 2 ≤ v * τ ^ 2 := (div_le_iff₀ (sq_pos_of_pos hτ0)).mp hv.1.le
        have hvτ_le : v * τ ^ 2 ≤ 2 * x ^ 2 := (le_div_iff₀ (sq_pos_of_pos hτ0)).mp hv.2
        have hw_pos : 0 < 1 + v * τ ^ 2 := by positivity
        have hp1 : (1 + √2 * |x|)⁻¹ ≤ (1 + v * τ ^ 2) ^ (-(1 / 2 : ℝ)) := by
          have hsq_le : 1 + v * τ ^ 2 ≤ (1 + √2 * |x|) ^ 2 := by
            have : (√2 * |x|) ^ 2 = 2 * x ^ 2 := by rw [mul_pow, Real.sq_sqrt zero_le_two, sq_abs]
            nlinarith [Real.sqrt_nonneg 2, abs_nonneg x]
          rw [Real.rpow_neg hw_pos.le]
          refine inv_anti₀ (Real.rpow_pos_of_pos hw_pos _) ?_
          have h1 := Real.rpow_le_rpow hw_pos.le hsq_le (by norm_num : (0 : ℝ) ≤ 1 / 2)
          rw [← Real.rpow_natCast (1 + √2 * |x|) 2, ← Real.rpow_mul (by positivity)] at h1
          simpa using h1
        have harg_le : 1 + x ^ 2 / (2 * β * (1 + v * τ ^ 2)) ≤ 1 + (2 * β)⁻¹ := by
          have h1 : x ^ 2 / (2 * β * (1 + v * τ ^ 2)) ≤ (2 * β)⁻¹ := by
            rw [div_le_iff₀ (by positivity)]
            have : 1 ≤ (2 * β)⁻¹ * (2 * β) := by rw [inv_mul_cancel₀ (by positivity)]
            nlinarith [sq_nonneg x, hβ]
          linarith
        have hp2 : (1 + (2 * β)⁻¹) ^ (-α - 1 / 2) ≤
            (1 + x ^ 2 / (2 * β * (1 + v * τ ^ 2))) ^ (-α - 1 / 2) := by
          rw [show -α - 1 / 2 = -(α + 1 / 2) by ring, Real.rpow_neg (by positivity),
            Real.rpow_neg (by positivity)]
          exact inv_anti₀ (Real.rpow_pos_of_pos (by positivity) _)
            (Real.rpow_le_rpow (by positivity) harg_le (by linarith))
        rw [igLikelihoodFactor_def]
        calc (L 1 * (1 + (2 * β)⁻¹) ^ (-α - 1 / 2) * (1 + √2 * |x|)⁻¹) * v ^ (-a - 1)
            = ((1 + √2 * |x|)⁻¹ * (1 + (2 * β)⁻¹) ^ (-α - 1 / 2)) * v ^ (-a - 1) * L 1 := by ring
          _ ≤ ((1 + v * τ ^ 2) ^ (-(1 / 2 : ℝ)) *
                (1 + x ^ 2 / (2 * β * (1 + v * τ ^ 2))) ^ (-α - 1 / 2)) * v ^ (-a - 1) * L v :=
              mul_le_mul (mul_le_mul_of_nonneg_right
                (mul_le_mul hp1 hp2 (by positivity) (by positivity))
                (Real.rpow_nonneg hv_pos.le _)) hLv hL1_pos.le (by positivity)
      rw [integral_const_mul, hrpow_eval] at h_low_Ioc
      calc C_den * (1 + √2 * |x|)⁻¹ * τ ^ (2 * a) * |x| ^ (-2 * a)
          = (L 1 * (1 + (2 * β)⁻¹) ^ (-α - 1 / 2) * (1 + √2 * |x|)⁻¹) *
              ((a⁻¹ * (1 - (2 : ℝ) ^ (-a))) * τ ^ (2 * a) * |x| ^ (-2 * a)) := by
            dsimp only [C_den]; ring
        _ ≤ D := h_low_Ioc.trans hsub_int
    have hD_low_pos : 0 < C_den * (1 + √2 * |x|)⁻¹ * τ ^ (2 * a) * |x| ^ (-2 * a) :=
      mul_pos (mul_pos (mul_pos hC_den_pos (inv_pos.mpr (by positivity)))
        (Real.rpow_pos_of_pos hτ0 _)) (Real.rpow_pos_of_pos hx_abs_pos _)
    have hx_pow_comb : |x| ^ (-2 * α - 1) / |x| ^ (-2 * a) = |x| ^ (2 * a - 2 * α - 1) := by
      rw [div_eq_mul_inv, ← Real.rpow_neg hx_abs_pos.le, ← Real.rpow_add hx_abs_pos]; congr 1; ring
    have hτ_inv : (τ ^ (2 * a))⁻¹ = τ ^ (-2 * a) := by rw [← Real.rpow_neg hτ0.le]; ring_nf
    calc N / D ≤ (C_num * |x| ^ (-2 * α - 1)) /
          (C_den * (1 + √2 * |x|)⁻¹ * τ ^ (2 * a) * |x| ^ (-2 * a)) :=
          div_le_div₀ (by positivity) hN_le hD_low_pos hD_ge
      _ = (C_num / C_den) * (τ ^ (2 * a))⁻¹ * (|x| ^ (-2 * α - 1) / |x| ^ (-2 * a)) *
            (1 + √2 * |x|) := by
          field_simp [hC_den_pos.ne', (by positivity : 1 + √2 * |x| ≠ 0),
            (Real.rpow_pos_of_pos hτ0 _).ne', (Real.rpow_pos_of_pos hx_abs_pos _).ne']
      _ = (C_num / C_den) * τ ^ (-2 * a) * |x| ^ (2 * a - 2 * α - 1) * (1 + √2 * |x|) := by
          rw [hτ_inv, hx_pow_comb]
      _ ≤ max 1 (C_num / C_den) * τ ^ (-2 * a) * |x| ^ (2 * a - 2 * α - 1) * (1 + √2 * |x|) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (le_max_right _ _) (Real.rpow_nonneg hτ0.le _))
            (Real.rpow_nonneg hx_abs_pos.le _)) (by positivity)

end Lemma5

/-! ### 4. Lemma 6 -/

section Lemma6

/-- Change of variables `v = (1 - κ) / (κ * τ ^ 2)` on `Ioo 0 1` for integrals over `Ioi 0`. -/
private lemma setIntegral_Ioi_eq_setIntegral_Ioo_shrinkage {τ : ℝ} (hτ : 0 < τ) (g : ℝ → ℝ) :
    ∫ v in Ioi (0 : ℝ), g v =
      ∫ κ in Ioo (0 : ℝ) 1, (κ ^ 2 * τ ^ 2)⁻¹ * g ((1 - κ) / (κ * τ ^ 2)) := by
  let φ : ℝ → ℝ := fun κ ↦ (1 - κ) / (κ * τ ^ 2)
  let φ' : ℝ → ℝ := fun κ ↦ -(κ ^ 2 * τ ^ 2)⁻¹
  have hτ2 : 0 < τ ^ 2 := sq_pos_of_pos hτ
  have hderiv : ∀ κ ∈ Ioo (0 : ℝ) 1, HasDerivWithinAt φ (φ' κ) (Ioo 0 1) κ := by
    intro κ ⟨hκ0, _⟩
    have h1 : HasDerivAt (fun t : ℝ ↦ 1 - t) (-1) κ :=
      ((hasDerivAt_const κ (1 : ℝ)).sub (hasDerivAt_id κ)).congr_deriv (by ring)
    have h2 : HasDerivAt (fun t : ℝ ↦ t * τ ^ 2) (1 * τ ^ 2) κ :=
      (hasDerivAt_id κ).mul_const (τ ^ 2)
    have hq := (h1.div h2 (mul_pos hκ0 hτ2).ne').hasDerivWithinAt (s := Ioo 0 1)
    convert hq using 1
    dsimp only [φ']; field_simp [hκ0.ne', hτ2.ne']; ring
  have hinj : InjOn φ (Ioo 0 1) := by
    intro κ₁ ⟨hκ₁0, _⟩ κ₂ ⟨hκ₂0, _⟩ heq
    dsimp only [φ] at heq
    rw [div_eq_div_iff (mul_pos hκ₁0 hτ2).ne' (mul_pos hκ₂0 hτ2).ne'] at heq
    have h0 : (κ₂ - κ₁) * τ ^ 2 = 0 := by linarith
    have : κ₂ - κ₁ = 0 := (mul_eq_zero.mp h0).resolve_right hτ2.ne'
    linarith
  have himg : φ '' Ioo (0 : ℝ) 1 = Ioi 0 := by
    ext v
    simp only [mem_image, mem_Ioo, mem_Ioi, φ]
    constructor
    · rintro ⟨κ, ⟨hκ0, hκ1⟩, rfl⟩
      exact div_pos (sub_pos.mpr hκ1) (mul_pos hκ0 hτ2)
    · intro hv
      have hden : 0 < 1 + v * τ ^ 2 := by positivity
      refine ⟨(1 + v * τ ^ 2)⁻¹,
        ⟨inv_pos.mpr hden, inv_lt_one_of_one_lt₀ (by linarith [mul_pos hv hτ2])⟩, ?_⟩
      field_simp [hden.ne', hτ2.ne']; ring
  rw [← himg,
    MeasureTheory.integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hderiv hinj g]
  refine setIntegral_congr_fun measurableSet_Ioo fun κ ⟨hκ0, _⟩ ↦ ?_
  dsimp only [φ', φ]
  rw [abs_neg, abs_of_pos (inv_pos.mpr (mul_pos (sq_pos_of_pos hκ0) hτ2)), smul_eq_mul]

/-- Linear scaling change of variables `t = c * κ` (`c > 0`) on `Ioo 0 u`. -/
private lemma setIntegral_Ioo_mul_left {c u : ℝ} (hc : 0 < c) (_hu : 0 < u) (g : ℝ → ℝ) :
    ∫ κ in Ioo (0 : ℝ) u, g (c * κ) = c⁻¹ * ∫ t in Ioo (0 : ℝ) (c * u), g t := by
  have himg : (fun κ : ℝ ↦ c * κ) '' Ioo (0 : ℝ) u = Ioo 0 (c * u) := by
    ext t; simp only [mem_image, mem_Ioo]
    refine ⟨?_, fun ⟨ht0, htu⟩ ↦ ⟨c⁻¹ * t, ⟨mul_pos (inv_pos.mpr hc) ht0, ?_⟩,
      mul_inv_cancel_left₀ hc.ne' t⟩⟩
    · rintro ⟨κ, ⟨hκ0, hκu⟩, rfl⟩; exact ⟨mul_pos hc hκ0, mul_lt_mul_of_pos_left hκu hc⟩
    · rw [← mul_lt_mul_iff_right₀ hc, ← mul_assoc, mul_inv_cancel₀ hc.ne', one_mul]; exact htu
  have hderiv : ∀ κ ∈ Ioo (0 : ℝ) u, HasDerivWithinAt (fun x : ℝ ↦ c * x) c (Ioo 0 u) κ :=
    fun κ _ ↦ (((hasDerivAt_id κ).const_mul c).congr_deriv (mul_one c)).hasDerivWithinAt
  have hinj : InjOn (fun κ : ℝ ↦ c * κ) (Ioo 0 u) := fun _ _ _ _ h ↦ mul_left_cancel₀ hc.ne' h
  rw [← himg, MeasureTheory.integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo
    hderiv hinj g, abs_of_pos hc]
  simp only [smul_eq_mul]
  rw [integral_const_mul, ← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul]

/-- Integrability of `t ↦ t ^ (a - 1 / 2) * (1 + t) ^ (-α - 1 / 2)` and
`t ↦ t * (t ^ (a - 1 / 2) * (1 + t) ^ (-α - 1 / 2))` on `Ioi 0` when `0 < a` and `a + 1 < α`. -/
private lemma integrableOn_mlr_kernel {a α : ℝ} (ha : 0 < a) (hα : a + 1 < α) :
    let f : ℝ → ℝ := fun t ↦ t ^ (a - 1 / 2) * (1 + t) ^ (-α - 1 / 2)
    IntegrableOn f (Ioi 0) ∧ IntegrableOn (fun t : ℝ ↦ t * f t) (Ioi 0) := by
  intro f
  have hf_meas : Measurable f :=
    (measurable_id.pow_const _).mul ((measurable_const.add measurable_id).pow_const _)
  have hsplit : Ioc (0 : ℝ) 1 ∪ Ioi 1 = Ioi 0 := Ioc_union_Ioi_eq_Ioi zero_le_one
  have hp_le1 : ∀ t : ℝ, 0 ≤ t → (1 + t) ^ (-α - 1 / 2) ≤ 1 := fun t ht ↦ by
    rw [show -α - 1 / 2 = -(α + 1 / 2) by ring, Real.rpow_neg (by linarith)]
    exact inv_le_one_of_one_le₀ (Real.one_le_rpow (by linarith) (by linarith))
  have hp_let : ∀ t : ℝ, 0 < t → (1 + t) ^ (-α - 1 / 2) ≤ t ^ (-α - 1 / 2) := fun t ht ↦ by
    rw [show -α - 1 / 2 = -(α + 1 / 2) by ring, Real.rpow_neg (by linarith), Real.rpow_neg ht.le]
    exact inv_anti₀ (Real.rpow_pos_of_pos ht _)
      (Real.rpow_le_rpow ht.le (by linarith) (by linarith))
  refine ⟨?_, ?_⟩
  · rw [← hsplit, integrableOn_union]
    refine ⟨((intervalIntegral.intervalIntegrable_rpow'
        (by linarith : (-1 : ℝ) < a - 1 / 2)).1).mono' hf_meas.aestronglyMeasurable ?_,
      (integrableOn_Ioi_rpow_of_lt (by linarith : a - α - 1 < -1) zero_lt_one).mono'
        hf_meas.aestronglyMeasurable ?_⟩
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ⟨ht0, _⟩
      rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg ht0.le _)
        (Real.rpow_nonneg (by linarith) _))]
      exact mul_le_of_le_one_right (Real.rpow_nonneg ht0.le _) (hp_le1 t ht0.le)
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have ht0 : 0 < t := zero_lt_one.trans ht
      rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg ht0.le _)
        (Real.rpow_nonneg (by linarith) _))]
      calc t ^ (a - 1 / 2) * (1 + t) ^ (-α - 1 / 2)
          ≤ t ^ (a - 1 / 2) * t ^ (-α - 1 / 2) :=
            mul_le_mul_of_nonneg_left (hp_let t ht0) (Real.rpow_nonneg ht0.le _)
        _ = t ^ (a - α - 1) := by rw [← Real.rpow_add ht0]; congr 1; ring
  · rw [← hsplit, integrableOn_union]
    refine ⟨((intervalIntegral.intervalIntegrable_rpow'
        (by linarith : (-1 : ℝ) < a + 1 / 2)).1).mono'
        (measurable_id.mul hf_meas).aestronglyMeasurable ?_,
      (integrableOn_Ioi_rpow_of_lt (by linarith : a - α < -1) zero_lt_one).mono'
        (measurable_id.mul hf_meas).aestronglyMeasurable ?_⟩
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ⟨ht0, _⟩
      rw [Real.norm_of_nonneg (mul_nonneg ht0.le (mul_nonneg (Real.rpow_nonneg ht0.le _)
        (Real.rpow_nonneg (by linarith) _)))]
      calc t * (t ^ (a - 1 / 2) * (1 + t) ^ (-α - 1 / 2))
          ≤ t * (t ^ (a - 1 / 2) * 1) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hp_le1 t ht0.le)
              (Real.rpow_nonneg ht0.le _)) ht0.le
        _ = t ^ (a + 1 / 2) := by
            rw [mul_one, ← Real.rpow_one_add' ht0.le (by linarith : 1 + (a - 1 / 2) ≠ 0)]
            congr 1; ring
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have ht0 : 0 < t := zero_lt_one.trans ht
      rw [Real.norm_of_nonneg (mul_nonneg ht0.le (mul_nonneg (Real.rpow_nonneg ht0.le _)
        (Real.rpow_nonneg (by linarith) _)))]
      calc t * (t ^ (a - 1 / 2) * (1 + t) ^ (-α - 1 / 2))
          ≤ t * (t ^ (a - 1 / 2) * t ^ (-α - 1 / 2)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hp_let t ht0)
              (Real.rpow_nonneg ht0.le _)) ht0.le
        _ = t ^ (a - α) := by
            rw [← mul_assoc, ← Real.rpow_one_add' ht0.le (by linarith : 1 + (a - 1 / 2) ≠ 0),
              ← Real.rpow_add ht0]; congr 1; ring

/-- Monotone likelihood ratio bound: for `0 < a`, `a + 1 < α`, and `0 < d`,
`(∫ t in Ioo 0 d, t ^ (a + 1 / 2) * (1 + t) ^ (-α - 1 / 2)) /
  (∫ t in Ioo 0 d, t ^ (a - 1 / 2) * (1 + t) ^ (-α - 1 / 2)) ≤
  (∫ t in Ioi 0, t ^ (a + 1 / 2) * (1 + t) ^ (-α - 1 / 2)) /
  (∫ t in Ioi 0, t ^ (a - 1 / 2) * (1 + t) ^ (-α - 1 / 2))`. -/
private lemma mlr_ratio_le {a α d : ℝ} (ha : 0 < a) (hα : a + 1 < α) (hd : 0 < d) :
    (∫ t in Ioo (0 : ℝ) d, t ^ (a + 1 / 2) * (1 + t) ^ (-α - 1 / 2)) /
      (∫ t in Ioo (0 : ℝ) d, t ^ (a - 1 / 2) * (1 + t) ^ (-α - 1 / 2)) ≤
    (∫ t in Ioi (0 : ℝ), t ^ (a + 1 / 2) * (1 + t) ^ (-α - 1 / 2)) /
      (∫ t in Ioi (0 : ℝ), t ^ (a - 1 / 2) * (1 + t) ^ (-α - 1 / 2)) := by
  let f : ℝ → ℝ := fun t ↦ t ^ (a - 1 / 2) * (1 + t) ^ (-α - 1 / 2)
  obtain ⟨hf_int, htf_int⟩ := integrableOn_mlr_kernel ha hα
  have htf_eq : ∀ t > 0, t ^ (a + 1 / 2) * (1 + t) ^ (-α - 1 / 2) = t * f t := fun t ht ↦ by
    dsimp only [f]; rw [← mul_assoc, ← Real.rpow_one_add' ht.le (by linarith : 1 + (a - 1 / 2) ≠ 0)]
    congr 2; ring
  have hcongr_num : ∫ t in Ioo (0 : ℝ) d, t ^ (a + 1 / 2) * (1 + t) ^ (-α - 1 / 2) =
      ∫ t in Ioc (0 : ℝ) d, t * f t := by
    rw [integral_Ioc_eq_integral_Ioo]
    exact setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ htf_eq t ht.1
  rw [hcongr_num, setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ htf_eq t ht,
    ← integral_Ioc_eq_integral_Ioo]
  let A₀ : ℝ := ∫ t in Ioc (0 : ℝ) d, t * f t
  let A₁ : ℝ := ∫ t in Ioi d, t * f t
  let B₀ : ℝ := ∫ t in Ioc (0 : ℝ) d, f t
  let B₁ : ℝ := ∫ t in Ioi d, f t
  have hsplit_union : Ioc (0 : ℝ) d ∪ Ioi d = Ioi 0 := Ioc_union_Ioi_eq_Ioi hd.le
  rw [← hsplit_union,
    setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
      (hf_int.mono_set Ioc_subset_Ioi_self) (hf_int.mono_set (Ioi_subset_Ioi hd.le)),
    setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
      (htf_int.mono_set Ioc_subset_Ioi_self) (htf_int.mono_set (Ioi_subset_Ioi hd.le))]
  have hf_nn : ∀ t > 0, 0 ≤ f t := fun t ht ↦
    mul_nonneg (Real.rpow_nonneg ht.le _) (Real.rpow_nonneg (by linarith) _)
  have hB₀_pos : 0 < B₀ := by
    dsimp only [B₀]
    rw [integral_Ioc_eq_integral_Ioo,
      integral_pos_iff_support_of_nonneg_ae ?_ (hf_int.mono_set Ioo_subset_Ioi_self)]
    · have hvol : 0 < volume.restrict (Ioo (0 : ℝ) d) (Ioo (0 : ℝ) d) := by
        rw [Measure.restrict_apply measurableSet_Ioo, Set.inter_self, Real.volume_Ioo]
        exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hd)
      exact hvol.trans_le (measure_mono fun t ht ↦
        (mul_pos (Real.rpow_pos_of_pos ht.1 _) (Real.rpow_pos_of_pos (by linarith [ht.1]) _)).ne')
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht; exact hf_nn t ht.1
  have hB₁_nn : 0 ≤ B₁ := setIntegral_nonneg measurableSet_Ioi fun t ht ↦ hf_nn t (hd.trans ht)
  have hA₀_nn : 0 ≤ A₀ :=
    setIntegral_nonneg measurableSet_Ioc fun t ht ↦ mul_nonneg ht.1.le (hf_nn t ht.1)
  have hA₀_le : A₀ ≤ d * B₀ := by
    dsimp only [A₀, B₀]; rw [← integral_const_mul]
    exact setIntegral_mono_on (htf_int.mono_set Ioc_subset_Ioi_self)
      ((hf_int.mono_set Ioc_subset_Ioi_self).const_mul d) measurableSet_Ioc fun t ht ↦
      mul_le_mul_of_nonneg_right ht.2 (hf_nn t ht.1)
  have hdB₁_le : d * B₁ ≤ A₁ := by
    dsimp only [A₁, B₁]; rw [← integral_const_mul]
    exact setIntegral_mono_on ((hf_int.mono_set (Ioi_subset_Ioi hd.le)).const_mul d)
      (htf_int.mono_set (Ioi_subset_Ioi hd.le)) measurableSet_Ioi fun t ht ↦
      mul_le_mul_of_nonneg_right (le_of_lt ht) (hf_nn t (hd.trans ht))
  have hcross : A₀ * B₁ ≤ A₁ * B₀ :=
    (mul_le_mul_of_nonneg_right hA₀_le hB₁_nn).trans
      (by linarith [mul_le_mul_of_nonneg_left hdB₁_le hB₀_pos.le])
  rw [div_le_div_iff₀ hB₀_pos (by linarith)]
  nlinarith

/-- **Lemma 6 (`\label{lem:ig3}`, `main.tex` lines 598–600)**:
under `IsGlobalLocalScalePrior a K M L`, `a + 1 < α`, `0 < β`, and `0 < u < 1`,
there exists `C > 0` such that for all `τ ∈ Ioo 0 1` and all `x ≠ 0`,
`∫ q, (if shrinkageKappa τ q.1.1 ≤ u then shrinkageKappa τ q.1.1 else 0)
  ∂(globalLocalPosterior (localScaleMeasure a K L) (inverseGammaMeasure α β) τ x) ≤ C / x ^ 2`. -/
theorem lem_ig3 {a K M : ℝ} {L : ℝ → ℝ} (hprior : IsGlobalLocalScalePrior a K M L)
    {α β u : ℝ} [IsProbabilityMeasure (localScaleMeasure a K L)]
    [IsProbabilityMeasure (inverseGammaMeasure α β)]
    (hα1 : a + 1 < α) (hβ : 0 < β)
    (hu0 : 0 < u) (hu1 : u < 1) :
    ∃ C > 0, ∀ τ ∈ Ioo (0 : ℝ) 1, ∀ x : ℝ, x ≠ 0 →
      ∫ q, (if shrinkageKappa τ q.1.1 ≤ u then shrinkageKappa τ q.1.1 else 0)
          ∂(globalLocalPosterior (localScaleMeasure a K L) (inverseGammaMeasure α β) τ x) ≤
        C / x ^ 2 := by
  have ha0 : 0 < a := hprior.a_pos
  have hα0 : 0 < α := by linarith
  let f_mlr : ℝ → ℝ := fun t ↦ t ^ (a - 1 / 2) * (1 + t) ^ (-α - 1 / 2)
  obtain ⟨hf_int, htf_int⟩ := integrableOn_mlr_kernel ha0 hα1
  have hB_tot_pos : 0 < ∫ t in Ioi (0 : ℝ), f_mlr t :=
    setIntegral_Ioi_pos_of_pos hf_int fun t ht ↦
      mul_pos (Real.rpow_pos_of_pos ht _) (Real.rpow_pos_of_pos (by linarith) _)
  have hA_tot_pos : 0 < ∫ t in Ioi (0 : ℝ), t ^ (a + 1 / 2) * (1 + t) ^ (-α - 1 / 2) := by
    have hcongr : ∫ t in Ioi (0 : ℝ), t ^ (a + 1 / 2) * (1 + t) ^ (-α - 1 / 2) =
        ∫ t in Ioi (0 : ℝ), t * f_mlr t := by
      refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
      dsimp only [f_mlr]
      rw [← mul_assoc, ← Real.rpow_one_add' ht.le (by linarith : 1 + (a - 1 / 2) ≠ 0)]
      congr 2; ring
    rw [hcongr]
    exact setIntegral_Ioi_pos_of_pos htf_int fun t ht ↦
      mul_pos ht (mul_pos (Real.rpow_pos_of_pos ht _) (Real.rpow_pos_of_pos (by linarith) _))
  let C_mlr : ℝ := (∫ t in Ioi (0 : ℝ), t ^ (a + 1 / 2) * (1 + t) ^ (-α - 1 / 2)) /
    (∫ t in Ioi (0 : ℝ), f_mlr t)
  have hC_mlr_pos : 0 < C_mlr := div_pos hA_tot_pos hB_tot_pos
  have hLu_pos : 0 < L ((1 - u) / u) :=
    (hprior.bounds ((1 - u) / u) (div_pos (sub_pos.mpr hu1) hu0)).1
  let C_const : ℝ := (M * (1 - u) ^ (-a - 1) / L ((1 - u) / u)) * (2 * β) * C_mlr
  have hC_const_pos : 0 < C_const :=
    mul_pos (mul_pos (div_pos (mul_pos hprior.M_pos (Real.rpow_pos_of_pos (sub_pos.mpr hu1) _))
      hLu_pos) (by positivity)) hC_mlr_pos
  refine ⟨C_const, hC_const_pos, fun τ ⟨hτ0, hτ1⟩ x hx ↦ ?_⟩
  have hτ2 : 0 < τ ^ 2 := sq_pos_of_pos hτ0
  have hx2 : 0 < x ^ 2 := sq_pos_of_ne_zero hx
  let h : ℝ → ℝ := fun v ↦ if shrinkageKappa τ v ≤ u then shrinkageKappa τ v else 0
  have hh_meas : Measurable h := by
    have hk : Measurable fun v : ℝ ↦ shrinkageKappa τ v :=
      (measurable_const.add (measurable_id.mul_const (τ ^ 2))).inv
    exact Measurable.ite (measurableSet_le hk measurable_const) hk measurable_const
  rw [integral_fst_globalLocalPosterior_inverseGamma hprior hα0 hβ hτ0 x hh_meas (B := 1)
    fun v hv ↦ by
      dsimp only [h]
      split_ifs
      · rw [abs_of_nonneg (shrinkageKappa_nonneg τ hv.le)]; exact shrinkageKappa_le_one τ hv.le
      · simp]
  let φ : ℝ → ℝ := fun κ ↦ (1 - κ) / (κ * τ ^ 2)
  have h_sub_id : ∀ κ ∈ Ioo (0 : ℝ) 1,
      (κ ^ 2 * τ ^ 2)⁻¹ * (igLikelihoodFactor α β τ x (φ κ) * (φ κ) ^ (-a - 1) * L (φ κ)) =
      τ ^ (2 * a) * (κ ^ (a - 1 / 2) * (1 - κ) ^ (-a - 1) *
        (1 + κ * x ^ 2 / (2 * β)) ^ (-α - 1 / 2) * L (φ κ)) := by
    intro κ ⟨hκ0, hκ1⟩
    have h1κ : 0 < 1 - κ := sub_pos.mpr hκ1
    have h1φ : 1 + φ κ * τ ^ 2 = κ⁻¹ := by
      dsimp only [φ]; field_simp [hκ0.ne', hτ2.ne']; ring
    have hp1 : (1 + φ κ * τ ^ 2) ^ (-(1 / 2 : ℝ)) = κ ^ (1 / 2 : ℝ) := by
      rw [h1φ, Real.inv_rpow hκ0.le, ← Real.rpow_neg hκ0.le, neg_neg]
    have harg : 1 + x ^ 2 / (2 * β * (1 + φ κ * τ ^ 2)) = 1 + κ * x ^ 2 / (2 * β) := by
      rw [h1φ]; field_simp [hβ.ne', hκ0.ne']
    have hφ_pow : (φ κ) ^ (-a - 1) =
        (1 - κ) ^ (-a - 1) * κ ^ (a + 1) * τ ^ (2 * a + 2) := by
      dsimp only [φ]
      rw [Real.div_rpow h1κ.le (mul_pos hκ0 hτ2).le,
        Real.mul_rpow hκ0.le hτ2.le, div_eq_mul_inv, mul_inv,
        ← Real.rpow_neg hκ0.le, ← Real.rpow_neg hτ2.le,
        ← Real.rpow_natCast τ 2, ← Real.rpow_mul hτ0.le,
        show -(-a - 1) = a + 1 by ring,
        show (↑(2 : ℕ) : ℝ) * (a + 1) = 2 * a + 2 by norm_num; ring]
      ring
    have hκ_comb : (κ ^ 2)⁻¹ * κ ^ (1 / 2 : ℝ) * κ ^ (a + 1) = κ ^ (a - 1 / 2) := by
      rw [← Real.rpow_natCast κ 2, ← Real.rpow_neg hκ0.le,
        ← Real.rpow_add hκ0, ← Real.rpow_add hκ0]
      congr 1; ring
    have hτ_comb : (τ ^ 2)⁻¹ * τ ^ (2 * a + 2) = τ ^ (2 * a) := by
      rw [← Real.rpow_natCast τ 2, ← Real.rpow_neg hτ0.le, ← Real.rpow_add hτ0]
      congr 1; ring
    rw [igLikelihoodFactor_def, hp1, harg, hφ_pow, mul_inv]
    calc (κ ^ 2)⁻¹ * (τ ^ 2)⁻¹ *
          (κ ^ (1 / 2 : ℝ) * (1 + κ * x ^ 2 / (2 * β)) ^ (-α - 1 / 2) *
            ((1 - κ) ^ (-a - 1) * κ ^ (a + 1) * τ ^ (2 * a + 2)) * L (φ κ))
        = ((τ ^ 2)⁻¹ * τ ^ (2 * a + 2)) *
            (((κ ^ 2)⁻¹ * κ ^ (1 / 2 : ℝ) * κ ^ (a + 1)) * (1 - κ) ^ (-a - 1) *
              (1 + κ * x ^ 2 / (2 * β)) ^ (-α - 1 / 2) * L (φ κ)) := by ring
      _ = τ ^ (2 * a) * (κ ^ (a - 1 / 2) * (1 - κ) ^ (-a - 1) *
            (1 + κ * x ^ 2 / (2 * β)) ^ (-α - 1 / 2) * L (φ κ)) := by
          rw [hτ_comb, hκ_comb]
  have hκ_val : ∀ κ ∈ Ioo (0 : ℝ) 1, shrinkageKappa τ (φ κ) = κ := by
    intro κ ⟨hκ0, _⟩
    rw [shrinkageKappa_def]; dsimp only [φ]; field_simp [hκ0.ne', hτ2.ne']; ring
  let g_num : ℝ → ℝ := fun κ ↦ (if κ ≤ u then κ else 0) *
    (κ ^ (a - 1 / 2) * (1 - κ) ^ (-a - 1) * (1 + κ * x ^ 2 / (2 * β)) ^ (-α - 1 / 2) * L (φ κ))
  let g_den : ℝ → ℝ := fun κ ↦
    κ ^ (a - 1 / 2) * (1 - κ) ^ (-a - 1) * (1 + κ * x ^ 2 / (2 * β)) ^ (-α - 1 / 2) * L (φ κ)
  have hN_cov : (∫ v in Ioi (0 : ℝ), h v * igLikelihoodFactor α β τ x v * v ^ (-a - 1) * L v) =
      τ ^ (2 * a) * ∫ κ in Ioo (0 : ℝ) 1, g_num κ := by
    rw [setIntegral_Ioi_eq_setIntegral_Ioo_shrinkage hτ0, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioo fun κ hκ ↦ ?_
    have h2 : h (φ κ) = if κ ≤ u then κ else 0 := by dsimp only [h]; rw [hκ_val κ hκ]
    calc (κ ^ 2 * τ ^ 2)⁻¹ *
          (h (φ κ) * igLikelihoodFactor α β τ x (φ κ) * (φ κ) ^ (-a - 1) * L (φ κ))
        = h (φ κ) * ((κ ^ 2 * τ ^ 2)⁻¹ *
            (igLikelihoodFactor α β τ x (φ κ) * (φ κ) ^ (-a - 1) * L (φ κ))) := by ring
      _ = τ ^ (2 * a) * g_num κ := by rw [h_sub_id κ hκ, h2]; dsimp only [g_num]; ring
  have hD_cov : (∫ v in Ioi (0 : ℝ), igLikelihoodFactor α β τ x v * v ^ (-a - 1) * L v) =
      τ ^ (2 * a) * ∫ κ in Ioo (0 : ℝ) 1, g_den κ := by
    rw [setIntegral_Ioi_eq_setIntegral_Ioo_shrinkage hτ0, ← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioo fun κ hκ ↦ h_sub_id κ hκ
  rw [hN_cov, hD_cov, mul_div_mul_left _ _ (Real.rpow_pos_of_pos hτ0 _).ne']
  have hD_pos : 0 < ∫ v in Ioi (0 : ℝ), igLikelihoodFactor α β τ x v * v ^ (-a - 1) * L v :=
    setIntegral_igLikelihoodFactor_mul_prior_pos hprior hα0 hβ τ x
  have hg_den_int : IntegrableOn g_den (Ioo 0 1) := by
    refine Integrable.of_integral_ne_zero ?_
    have h1 : ∫ κ in Ioo (0 : ℝ) 1, g_den κ = (τ ^ (2 * a))⁻¹ *
        ∫ v in Ioi (0 : ℝ), igLikelihoodFactor α β τ x v * v ^ (-a - 1) * L v := by
      rw [hD_cov, ← mul_assoc, inv_mul_cancel₀ (Real.rpow_pos_of_pos hτ0 _).ne', one_mul]
    rw [h1]; exact (mul_pos (inv_pos.mpr (Real.rpow_pos_of_pos hτ0 _)) hD_pos).ne'
  have hg_num_int : IntegrableOn g_num (Ioo 0 1) := by
    have h_ind : EqOn g_num ((Ioc (0 : ℝ) u).indicator (fun κ ↦ κ * g_den κ)) (Ioo 0 1) := by
      intro κ hκ
      dsimp only [g_num, g_den, Set.indicator]
      by_cases hku : κ ≤ u
      · have hmem : κ ∈ Ioc (0 : ℝ) u := ⟨hκ.1, hku⟩
        simp only [hku, hmem, ↓reduceIte]
      · have hnot : κ ∉ Ioc (0 : ℝ) u := fun h ↦ hku h.2
        simp only [hku, hnot, ↓reduceIte, zero_mul]
    have hkg_int : IntegrableOn (fun κ ↦ κ * g_den κ) (Ioo 0 1) := by
      refine hg_den_int.mono'
        (measurable_id.aestronglyMeasurable.mul hg_den_int.aestronglyMeasurable) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with κ ⟨hκ0, hκ1⟩
      have hg_nn : 0 ≤ g_den κ :=
        mul_nonneg (mul_nonneg (mul_nonneg (Real.rpow_nonneg hκ0.le _)
          (Real.rpow_nonneg (sub_nonneg.mpr hκ1.le) _)) (Real.rpow_nonneg (by positivity) _))
          (hprior.bounds (φ κ) (div_pos (sub_pos.mpr hκ1) (mul_pos hκ0 hτ2))).1.le
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hκ0.le, abs_of_nonneg hg_nn]
      exact mul_le_of_le_one_left hg_nn hκ1.le
    exact (hkg_int.indicator measurableSet_Ioc).congr_fun h_ind.symm measurableSet_Ioo
  let c_x : ℝ := x ^ 2 / (2 * β)
  have hcx_pos : 0 < c_x := by dsimp only [c_x]; positivity
  let d : ℝ := c_x * u
  have hd_pos : 0 < d := mul_pos hcx_pos hu0
  have hIoo_sub : Ioo (0 : ℝ) u ⊆ Ioo 0 1 := Ioo_subset_Ioo_right hu1.le
  have hu1_pos : 0 < 1 - u := sub_pos.mpr hu1
  have hint_Ioo_pow : ∀ p : ℝ, -1 < p →
      IntegrableOn (fun κ : ℝ ↦ κ ^ p * (1 + c_x * κ) ^ (-α - 1 / 2)) (Ioo 0 u) := by
    intro p hp
    have hm : Measurable fun κ : ℝ ↦ κ ^ p * (1 + c_x * κ) ^ (-α - 1 / 2) :=
      (measurable_id.pow_const p).mul
        ((measurable_const.add (measurable_const.mul measurable_id)).pow_const _)
    refine ((intervalIntegral.intervalIntegrable_rpow' hp).1.mono_set Ioo_subset_Ioc_self).mono'
      hm.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with κ ⟨hκ0, _⟩
    have hp2 : (1 + c_x * κ) ^ (-α - 1 / 2) ≤ 1 := by
      rw [show -α - 1 / 2 = -(α + 1 / 2) by ring, Real.rpow_neg (by positivity)]
      exact inv_le_one_of_one_le₀ (Real.one_le_rpow (by linarith [mul_pos hcx_pos hκ0])
        (by linarith))
    rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg hκ0.le _)
      (Real.rpow_nonneg (by positivity) _))]
    exact mul_le_of_le_one_right (Real.rpow_nonneg hκ0.le _) hp2
  have hnum_upper : ∫ κ in Ioo (0 : ℝ) 1, g_num κ ≤
      (M * (1 - u) ^ (-a - 1)) *
        ∫ κ in Ioo (0 : ℝ) u, κ ^ (a + 1 / 2) * (1 + c_x * κ) ^ (-α - 1 / 2) := by
    have hdisj : Disjoint (Ioc (0 : ℝ) u) (Ioo u 1) :=
      disjoint_left.mpr fun _ hz1 hz2 ↦ not_lt_of_ge hz1.2 hz2.1
    have hsplit_u : ∫ κ in Ioo (0 : ℝ) 1, g_num κ =
        (∫ κ in Ioc (0 : ℝ) u, g_num κ) + ∫ κ in Ioo u 1, g_num κ := by
      rw [← Ioc_union_Ioo_eq_Ioo hu0.le hu1]
      exact setIntegral_union hdisj measurableSet_Ioo
        (hg_num_int.mono_set (Ioc_subset_Ioo_right hu1))
        (hg_num_int.mono_set (Ioo_subset_Ioo_left hu0.le))
    have htail_zero : ∫ κ in Ioo u 1, g_num κ = 0 :=
      setIntegral_eq_zero_of_forall_eq_zero fun κ hκ ↦ by simp [g_num, not_le.mpr hκ.1]
    rw [hsplit_u, htail_zero, add_zero, integral_Ioc_eq_integral_Ioo, ← integral_const_mul]
    refine setIntegral_mono_on (hg_num_int.mono_set hIoo_sub)
      ((hint_Ioo_pow (a + 1 / 2) (by linarith)).const_mul _) measurableSet_Ioo fun κ ⟨hκ0, hκu⟩ ↦ ?_
    have hκ1 : κ < 1 := hκu.trans hu1
    have h1κ : 0 < 1 - κ := sub_pos.mpr hκ1
    have hφ_pos : 0 < φ κ := div_pos h1κ (mul_pos hκ0 hτ2)
    have h1κ_pow : (1 - κ) ^ (-a - 1) ≤ (1 - u) ^ (-a - 1) := by
      rw [show -a - 1 = -(a + 1) by ring, Real.rpow_neg h1κ.le, Real.rpow_neg hu1_pos.le]
      exact inv_anti₀ (Real.rpow_pos_of_pos hu1_pos _)
        (Real.rpow_le_rpow hu1_pos.le (by linarith) (by linarith))
    have hκ_comb : κ * κ ^ (a - 1 / 2) = κ ^ (a + 1 / 2) := by
      rw [← Real.rpow_one_add' hκ0.le (by linarith : 1 + (a - 1 / 2) ≠ 0)]; congr 1; ring
    dsimp only [g_num]
    simp only [hκu.le, ↓reduceIte]
    calc κ * (κ ^ (a - 1 / 2) * (1 - κ) ^ (-a - 1) *
          (1 + κ * x ^ 2 / (2 * β)) ^ (-α - 1 / 2) * L (φ κ))
        = (κ * κ ^ (a - 1 / 2)) * (1 + c_x * κ) ^ (-α - 1 / 2) *
            ((1 - κ) ^ (-a - 1) * L (φ κ)) := by dsimp only [c_x]; ring
      _ ≤ κ ^ (a + 1 / 2) * (1 + c_x * κ) ^ (-α - 1 / 2) * ((1 - u) ^ (-a - 1) * M) := by
          rw [hκ_comb]
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul h1κ_pow (hprior.bounds (φ κ) hφ_pos).2
              (hprior.bounds (φ κ) hφ_pos).1.le (by positivity))
            (mul_nonneg (Real.rpow_nonneg hκ0.le _) (Real.rpow_nonneg (by positivity) _))
      _ = (M * (1 - u) ^ (-a - 1)) * (κ ^ (a + 1 / 2) * (1 + c_x * κ) ^ (-α - 1 / 2)) := by ring
  have hden_lower : L ((1 - u) / u) *
      ∫ κ in Ioo (0 : ℝ) u, κ ^ (a - 1 / 2) * (1 + c_x * κ) ^ (-α - 1 / 2) ≤
      ∫ κ in Ioo (0 : ℝ) 1, g_den κ := by
    have hsub_u : ∫ κ in Ioo (0 : ℝ) u, g_den κ ≤ ∫ κ in Ioo (0 : ℝ) 1, g_den κ := by
      refine setIntegral_mono_set hg_den_int ?_ (Eventually.of_forall fun _ h ↦ hIoo_sub h)
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with κ ⟨hκ0, hκ1⟩
      have hφ_pos : 0 < φ κ := div_pos (sub_pos.mpr hκ1) (mul_pos hκ0 hτ2)
      exact mul_nonneg (mul_nonneg (mul_nonneg (Real.rpow_nonneg hκ0.le _)
        (Real.rpow_nonneg (sub_nonneg.mpr hκ1.le) _)) (Real.rpow_nonneg (by positivity) _))
        (hprior.bounds (φ κ) hφ_pos).1.le
    rw [← integral_const_mul]
    refine (setIntegral_mono_on ((hint_Ioo_pow (a - 1 / 2) (by linarith)).const_mul _)
      (hg_den_int.mono_set hIoo_sub) measurableSet_Ioo fun κ ⟨hκ0, hκu⟩ ↦ ?_).trans hsub_u
    have hκ1 : κ < 1 := hκu.trans hu1
    have h1κ : 0 < 1 - κ := sub_pos.mpr hκ1
    have hφ_pos : 0 < φ κ := div_pos h1κ (mul_pos hκ0 hτ2)
    have h1κ_ge : 1 ≤ (1 - κ) ^ (-a - 1) := by
      rw [show -a - 1 = -(a + 1) by ring, Real.rpow_neg h1κ.le]
      exact (one_le_inv₀ (Real.rpow_pos_of_pos h1κ _)).mpr
        (Real.rpow_le_one h1κ.le (by linarith) (by linarith))
    have hφ_ge : (1 - u) / u ≤ φ κ := by
      dsimp only [φ]; rw [div_le_div_iff₀ hu0 (mul_pos hκ0 hτ2)]
      have h1 : κ * τ ^ 2 ≤ u := (mul_le_of_le_one_right hκ0.le (by nlinarith)).trans hκu.le
      nlinarith
    have hL_ge : L ((1 - u) / u) ≤ L (φ κ) :=
      hprior.monotoneOn (div_pos hu1_pos hu0) hφ_pos hφ_ge
    dsimp only [g_den]
    calc L ((1 - u) / u) * (κ ^ (a - 1 / 2) * (1 + c_x * κ) ^ (-α - 1 / 2))
        = (κ ^ (a - 1 / 2) * (1 + c_x * κ) ^ (-α - 1 / 2)) * (1 * L ((1 - u) / u)) := by ring
      _ ≤ (κ ^ (a - 1 / 2) * (1 + c_x * κ) ^ (-α - 1 / 2)) * ((1 - κ) ^ (-a - 1) * L (φ κ)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul h1κ_ge hL_ge hLu_pos.le (by positivity))
            (mul_nonneg (Real.rpow_nonneg hκ0.le _) (Real.rpow_nonneg (by positivity) _))
      _ = κ ^ (a - 1 / 2) * (1 - κ) ^ (-a - 1) *
            (1 + κ * x ^ 2 / (2 * β)) ^ (-α - 1 / 2) * L (φ κ) := by dsimp only [c_x]; ring
  have hscale_Ioo : ∀ p : ℝ,
      ∫ κ in Ioo (0 : ℝ) u, κ ^ p * (1 + c_x * κ) ^ (-α - 1 / 2) =
        c_x ^ (-(p + 1)) * ∫ t in Ioo (0 : ℝ) d, t ^ p * (1 + t) ^ (-α - 1 / 2) := fun p ↦ by
    have h_eq : EqOn (fun κ : ℝ ↦ κ ^ p * (1 + c_x * κ) ^ (-α - 1 / 2))
        (fun κ : ℝ ↦ c_x ^ (-p) * ((c_x * κ) ^ p * (1 + c_x * κ) ^ (-α - 1 / 2))) (Ioo 0 u) := by
      intro κ ⟨hκ0, _⟩
      dsimp only []
      rw [Real.mul_rpow hcx_pos.le hκ0.le, ← mul_assoc, ← mul_assoc, ← Real.rpow_add hcx_pos]
      simp
    rw [setIntegral_congr_fun measurableSet_Ioo h_eq, integral_const_mul,
      setIntegral_Ioo_mul_left hcx_pos hu0 (fun t : ℝ ↦ t ^ p * (1 + t) ^ (-α - 1 / 2)),
      ← mul_assoc, ← Real.rpow_neg_one, ← Real.rpow_add hcx_pos]
    congr 2; ring
  have hscale_num := hscale_Ioo (a + 1 / 2)
  have hscale_den := hscale_Ioo (a - 1 / 2)
  have hden_Ioo_pos : 0 < ∫ t in Ioo (0 : ℝ) d, t ^ (a - 1 / 2) * (1 + t) ^ (-α - 1 / 2) := by
    rw [integral_pos_iff_support_of_nonneg_ae ?_ (hf_int.mono_set Ioo_subset_Ioi_self)]
    · have hvol : 0 < volume.restrict (Ioo (0 : ℝ) d) (Ioo (0 : ℝ) d) := by
        rw [Measure.restrict_apply measurableSet_Ioo, Set.inter_self, Real.volume_Ioo]
        exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hd_pos)
      exact hvol.trans_le (measure_mono fun t ⟨ht0, _⟩ ↦
        (mul_pos (Real.rpow_pos_of_pos ht0 _) (Real.rpow_pos_of_pos (by linarith) _)).ne')
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ⟨ht0, _⟩
      exact mul_nonneg (Real.rpow_nonneg ht0.le _) (Real.rpow_nonneg (by linarith) _)
  have hden_low_pos : 0 < L ((1 - u) / u) *
      ∫ κ in Ioo (0 : ℝ) u, κ ^ (a - 1 / 2) * (1 + c_x * κ) ^ (-α - 1 / 2) := by
    rw [hscale_den]; exact mul_pos hLu_pos (mul_pos (Real.rpow_pos_of_pos hcx_pos _) hden_Ioo_pos)
  have hcx_pow_div : c_x ^ (-(a + 1 / 2 + 1)) / c_x ^ (-(a - 1 / 2 + 1)) = 2 * β / x ^ 2 := by
    rw [div_eq_mul_inv, ← Real.rpow_neg hcx_pos.le, ← Real.rpow_add hcx_pos,
      show -(a + 1 / 2 + 1) + -(-(a - 1 / 2 + 1)) = (-1 : ℝ) by ring, Real.rpow_neg_one]
    dsimp only [c_x]; field_simp [hβ.ne', hx2.ne']
  have hM_nn : 0 ≤ M * (1 - u) ^ (-a - 1) :=
    mul_nonneg hprior.M_pos.le (Real.rpow_nonneg hu1_pos.le _)
  calc (∫ κ in Ioo (0 : ℝ) 1, g_num κ) / (∫ κ in Ioo (0 : ℝ) 1, g_den κ)
      ≤ ((M * (1 - u) ^ (-a - 1)) *
          ∫ κ in Ioo (0 : ℝ) u, κ ^ (a + 1 / 2) * (1 + c_x * κ) ^ (-α - 1 / 2)) /
        (L ((1 - u) / u) *
          ∫ κ in Ioo (0 : ℝ) u, κ ^ (a - 1 / 2) * (1 + c_x * κ) ^ (-α - 1 / 2)) :=
        div_le_div₀ (mul_nonneg hM_nn (setIntegral_nonneg measurableSet_Ioo fun κ ⟨hκ0, _⟩ ↦
          mul_nonneg (Real.rpow_nonneg hκ0.le _) (Real.rpow_nonneg (by positivity) _)))
          hnum_upper hden_low_pos hden_lower
    _ = (M * (1 - u) ^ (-a - 1) / L ((1 - u) / u)) *
          (c_x ^ (-(a + 1 / 2 + 1)) / c_x ^ (-(a - 1 / 2 + 1))) *
          ((∫ t in Ioo (0 : ℝ) d, t ^ (a + 1 / 2) * (1 + t) ^ (-α - 1 / 2)) /
            (∫ t in Ioo (0 : ℝ) d, t ^ (a - 1 / 2) * (1 + t) ^ (-α - 1 / 2))) := by
        rw [hscale_num, hscale_den]; ring
    _ ≤ (M * (1 - u) ^ (-a - 1) / L ((1 - u) / u)) * (2 * β / x ^ 2) * C_mlr := by
        rw [hcx_pow_div]
        exact mul_le_mul_of_nonneg_left (mlr_ratio_le ha0 hα1 hd_pos)
          (mul_nonneg (div_nonneg hM_nn hLu_pos.le) (by positivity))
    _ = C_const / x ^ 2 := by dsimp only [C_const]; ring

end Lemma6

end Papers.arxiv_2607_29498
