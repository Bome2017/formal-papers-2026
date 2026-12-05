module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kaushlendra Pandey, Nithin V Sabu, Abhishek
   K. Gupta, "Modeling and Analysis of Sensing Assisted UAV Networks for Urban Vehicular
   Communications", arXiv:2606.28940 (v1), https://arxiv.org/abs/2606.28940. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2606_28940/README.md.
-/

public import Papers.arxiv_2606_28940.CommunicationAnalysis
public import Papers.arxiv_2606_28940.RateCoverageBounds

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Function.Floor

/-!
# Single-Load Inner-Radius Event Probability Bound

This module bounds the probability of the joint Cox-process event
$L(r_{\mathrm{s}}) = 1 \wedge R_1 \le 9 / 20$ at $r_{\mathrm{s}} = 3$ on the counterexample
parameters defined in `Papers/arxiv_2606_28940/RateCoverageBounds.lean` via a two-zone Laplace
functional perturbation.

## Main declarations

- `Papers.arxiv_2606_28940.cx_prob_L_eq_1_R1_le_r1`:
  $\mathbb{P}(L = 1 \wedge R_1 \le 9 / 20) \le (39 / 100) \, p_1(3)$.

## Source correspondence

- Supports `Papers/arxiv_2606_28940/RateCoverageCounterexample.lean` for the Theorem 6,
  Corollaries 6.1–6.2, and Appendix F counterexample in `arXiv:2606.28940v1`.
-/

public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2606_28940

private lemma coe_expNeg_ofReal' {x : ℝ} (hx : 0 ≤ x) :
    (ENNReal.expNeg (ENNReal.ofReal x) : ℝ≥0∞) = ENNReal.ofReal (Real.exp (-x)) := by
  have hcoe : ENNReal.ofReal x = ((Real.toNNReal x : ℝ≥0) : ℝ≥0∞) := rfl
  rw [hcoe, ENNReal.expNeg_coe]
  simp [ENNReal.ofReal, max_eq_left hx]

private def cxR1 : ℝ := 9 / 20
private def cxK : ℝ := 12
private def cxU : ℝ := 1 / 50
private def cxC : ℝ := 1 - Real.exp (-cxK)
private def cxEps : ℝ := Real.exp (-cxK) * (Real.exp cxU - 1)
private def cxS1 : Set (ℝ × ℝ) := cartesianSectorRegion cxR1 cxGamma
private def cxS3 : Set (ℝ × ℝ) := cartesianSectorRegion cxRs cxGamma

private lemma cx_ha0 : (0 : ℝ) ≤ cxA := by rw [cxA_def]; norm_num
private lemma cxR1_pos : (0 : ℝ) < cxR1 := by dsimp [cxR1]; norm_num
private lemma cxR1_le_rs : cxR1 ≤ cxRs := by rw [cxR1, cxRs_def]; norm_num
private lemma cxSin0 : 0 ≤ Real.sin (cxGamma / 2) :=
  cx_sin_gamma_div_two_bounds.1.trans' (by norm_num)
private lemma cxS1_meas : MeasurableSet cxS1 := measurableSet_cartesianSectorRegion cxR1 cxGamma
private lemma cxS3_meas : MeasurableSet cxS3 := measurableSet_cartesianSectorRegion cxRs cxGamma
private lemma cxS1_sub_S3 : cxS1 ⊆ cxS3 :=
  cartesianSectorRegion_mono cxR1_pos.le cxR1_le_rs cxGamma

private lemma cxEps_pos : 0 < cxEps := by
  dsimp [cxEps, cxU]
  exact mul_pos (Real.exp_pos _) (sub_pos.mpr (Real.one_lt_exp_iff.mpr (by norm_num)))

private lemma cxC_pos : 0 < cxC := by
  dsimp [cxC, cxK]
  exact sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num))

private lemma cxEps_lt_cxC : cxEps < cxC := by
  dsimp [cxC, cxEps, cxK, cxU]
  have hKu : Real.exp (-(12 - 1 / 50 : ℝ)) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  have heq : Real.exp (-(12 - 1 / 50 : ℝ)) =
      Real.exp (-12) + Real.exp (-12) * (Real.exp (1 / 50) - 1) := by
    rw [show -(12 - 1 / 50 : ℝ) = -12 + 1 / 50 by ring, Real.exp_add]; ring
  linarith

private lemma cxEps_le : cxEps ≤ 1 / 1000000 := by
  dsimp [cxEps, cxK, cxU]
  have h1 : Real.exp (-(12 : ℕ) : ℝ) ≤ (1000 / 2718 : ℝ) ^ 12 := cx_exp_neg_nat_le 12
  push_cast at h1
  have h2 : Real.exp (1 / 50 : ℝ) - 1 ≤ (1 / 50 : ℝ) * Real.exp (1 / 50 : ℝ) := by
    have h := Real.add_one_le_exp (-(1 / 50 : ℝ))
    rw [Real.exp_neg] at h
    have h' : (1 - 1 / 50 : ℝ) * Real.exp (1 / 50 : ℝ) ≤ 1 := by
      calc (1 - 1 / 50 : ℝ) * Real.exp (1 / 50 : ℝ)
          ≤ (Real.exp (1 / 50 : ℝ))⁻¹ * Real.exp (1 / 50 : ℝ) :=
            mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
        _ = 1 := inv_mul_cancel₀ (Real.exp_pos _).ne'
    linarith
  have h3 : Real.exp (1 / 50 : ℝ) ≤ 272 / 100 :=
    (Real.exp_le_exp.mpr (by norm_num : (1 / 50 : ℝ) ≤ 1)).trans
      (by linarith [Real.exp_one_lt_d9])
  have h4 : Real.exp (1 / 50 : ℝ) - 1 ≤ (1 / 50 : ℝ) * (272 / 100) := by linarith
  calc Real.exp (-12) * (Real.exp (1 / 50) - 1)
      ≤ (1000 / 2718 : ℝ) ^ 12 * ((1 / 50 : ℝ) * (272 / 100)) :=
        mul_le_mul h1 h4 (sub_nonneg.mpr (Real.one_le_exp (by norm_num))) (by positivity)
    _ ≤ 1 / 1000000 := by norm_num

private lemma cx_horizChord_r1_le_rs (ρ : ℝ) (hρ : |ρ| ≤ cxR1 * Real.sin (cxGamma / 2)) :
    horizChordIntensity cxA cxB cxH cxR1 cxGamma 1 ρ ≤
      horizChordIntensity cxA cxB cxH cxRs cxGamma 1 ρ := by
  have hlen1 : |ρ| * (Real.cos (cxGamma / 2) / Real.sin (cxGamma / 2)) ≤ √(cxR1 ^ 2 - ρ ^ 2) := by
    simpa [horizChordLength_def, sub_nonneg] using
      horizChordLength_nonneg cxR1_pos.le cxGamma_pos cxGamma_lt_pi hρ
  have hsqrt_le : √(cxR1 ^ 2 - ρ ^ 2) ≤ √(cxRs ^ 2 - ρ ^ 2) :=
    Real.sqrt_le_sqrt (by nlinarith [cxR1_pos, cxR1_le_rs])
  rw [horizChordIntensity_def, horizChordIntensity_def]
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_lamV_mul_losProb cx_ha0 cxB cxH 1 ρ
      (|ρ| * (Real.cos (cxGamma / 2) / Real.sin (cxGamma / 2))) (√(cxR1 ^ 2 - ρ ^ 2)))
    (intervalIntegrable_lamV_mul_losProb cx_ha0 cxB cxH 1 ρ
      (√(cxR1 ^ 2 - ρ ^ 2)) (√(cxRs ^ 2 - ρ ^ 2)))
  have htail : 0 ≤ ∫ x in √(cxR1 ^ 2 - ρ ^ 2)..√(cxRs ^ 2 - ρ ^ 2),
      1 * losProb cxA cxB (√(x ^ 2 + ρ ^ 2)) cxH :=
    intervalIntegral.integral_nonneg hsqrt_le fun _ _ ↦
      mul_nonneg zero_le_one (losProb_pos cx_ha0 cxB _ cxH).le
  rw [← hsplit]; exact le_add_of_nonneg_right htail

private lemma cx_vertChord_r1_le_rs (ρ : ℝ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ cxR1) :
    vertChordIntensity cxA cxB cxH cxR1 cxGamma 1 ρ ≤
      vertChordIntensity cxA cxB cxH cxRs cxGamma 1 ρ := by
  have htan : 0 < Real.tan (cxGamma / 2) := by rw [cx_tan_gamma_div_two]; norm_num
  have hv_nn : 0 ≤ vertChordHalfLength cxR1 cxGamma ρ := by
    rw [vertChordHalfLength_def]; exact le_min (Real.sqrt_nonneg _) (mul_nonneg hρ0 htan.le)
  have hv_le : vertChordHalfLength cxR1 cxGamma ρ ≤ vertChordHalfLength cxRs cxGamma ρ := by
    rw [vertChordHalfLength_def, vertChordHalfLength_def]
    exact min_le_min (Real.sqrt_le_sqrt (by nlinarith [cxR1_pos, cxR1_le_rs])) le_rfl
  let g : ℝ → ℝ := fun y ↦ 1 * losProb cxA cxB (√(ρ ^ 2 + y ^ 2)) cxH
  have hg_int : ∀ a' b', IntervalIntegrable g volume a' b' := fun a' b' ↦ by
    have hswap : g = fun y ↦ 1 * losProb cxA cxB (√(y ^ 2 + ρ ^ 2)) cxH := by
      ext y; dsimp [g]; rw [add_comm]
    rw [hswap]; exact intervalIntegrable_lamV_mul_losProb cx_ha0 cxB cxH 1 ρ a' b'
  have hsplit1 :
      (∫ y in (-vertChordHalfLength cxRs cxGamma ρ)..(-vertChordHalfLength cxR1 cxGamma ρ), g y) +
        ∫ y in (-vertChordHalfLength cxR1 cxGamma ρ)..(vertChordHalfLength cxRs cxGamma ρ),
          g y =
        ∫ y in (-vertChordHalfLength cxRs cxGamma ρ)..(vertChordHalfLength cxRs cxGamma ρ),
          g y :=
    intervalIntegral.integral_add_adjacent_intervals (hg_int _ _) (hg_int _ _)
  have hsplit2 :
      (∫ y in (-vertChordHalfLength cxR1 cxGamma ρ)..(vertChordHalfLength cxR1 cxGamma ρ), g y) +
        ∫ y in (vertChordHalfLength cxR1 cxGamma ρ)..(vertChordHalfLength cxRs cxGamma ρ),
          g y =
        ∫ y in (-vertChordHalfLength cxR1 cxGamma ρ)..(vertChordHalfLength cxRs cxGamma ρ),
          g y :=
    intervalIntegral.integral_add_adjacent_intervals (hg_int _ _) (hg_int _ _)
  have hl :
      0 ≤ ∫ y in (-vertChordHalfLength cxRs cxGamma ρ)..(-vertChordHalfLength cxR1 cxGamma ρ),
        g y :=
    intervalIntegral.integral_nonneg (by linarith) fun _ _ ↦
      mul_nonneg zero_le_one (losProb_pos cx_ha0 cxB _ cxH).le
  have hr :
      0 ≤ ∫ y in (vertChordHalfLength cxR1 cxGamma ρ)..(vertChordHalfLength cxRs cxGamma ρ),
        g y :=
    intervalIntegral.integral_nonneg hv_le fun _ _ ↦
      mul_nonneg zero_le_one (losProb_pos cx_ha0 cxB _ cxH).le
  rw [vertChordIntensity_def, vertChordIntensity_def]
  change ∫ y in (-vertChordHalfLength cxR1 cxGamma ρ)..(vertChordHalfLength cxR1 cxGamma ρ), g y ≤
    ∫ y in (-vertChordHalfLength cxRs cxGamma ρ)..(vertChordHalfLength cxRs cxGamma ρ), g y
  linarith

private def cxGh (ε' ρ : ℝ) : ℝ :=
  cxC * horizChordIntensity cxA cxB cxH cxRs cxGamma 1 ρ -
    ε' * (if |ρ| ≤ cxR1 * Real.sin (cxGamma / 2)
      then horizChordIntensity cxA cxB cxH cxR1 cxGamma 1 ρ else 0)

private def cxGv (ε' ρ : ℝ) : ℝ :=
  cxC * vertChordIntensity cxA cxB cxH cxRs cxGamma 1 ρ -
    ε' * (if ρ ≤ cxR1 then vertChordIntensity cxA cxB cxH cxR1 cxGamma 1 ρ else 0)

private lemma cxGh_nonneg {ε' : ℝ} (hεc : ε' ≤ cxC) (ρ : ℝ)
    (hρ : ρ ∈ Icc (-(cxRs * Real.sin (cxGamma / 2))) (cxRs * Real.sin (cxGamma / 2))) :
    0 ≤ cxGh ε' ρ := by
  dsimp [cxGh]
  have hH3_nn := horizChordIntensity_nonneg cx_ha0 cxB cxH cxRs_pos.le cxGamma_pos cxGamma_lt_pi
    (abs_le.mpr hρ) zero_le_one
  split_ifs with h1
  · have hle := cx_horizChord_r1_le_rs ρ h1
    have hH1_nn := horizChordIntensity_nonneg cx_ha0 cxB cxH cxR1_pos.le cxGamma_pos
      cxGamma_lt_pi h1 zero_le_one
    nlinarith [cxC_pos.le]
  · rw [mul_zero, sub_zero]
    exact mul_nonneg cxC_pos.le hH3_nn

private lemma cxGv_nonneg {ε' : ℝ} (hεc : ε' ≤ cxC) (ρ : ℝ) (hρ : ρ ∈ Icc 0 cxRs) :
    0 ≤ cxGv ε' ρ := by
  dsimp [cxGv]
  have hV3_nn := vertChordIntensity_nonneg cx_ha0 cxB cxH cxRs cxGamma_pos cxGamma_lt_pi
    hρ.1 zero_le_one
  split_ifs with h1
  · have hle := cx_vertChord_r1_le_rs ρ hρ.1 h1
    have hV1_nn := vertChordIntensity_nonneg cx_ha0 cxB cxH cxR1 cxGamma_pos cxGamma_lt_pi
      hρ.1 zero_le_one
    nlinarith [cxC_pos.le]
  · rw [mul_zero, sub_zero]
    exact mul_nonneg cxC_pos.le hV3_nn

private lemma cxGh_measurable (ε' : ℝ) : Measurable (cxGh ε') := by
  refine (measurable_const.mul (measurable_horizChordIntensity cxA cxB cxH cxRs cxGamma 1)).sub ?_
  refine measurable_const.mul (Measurable.ite ?_
    (measurable_horizChordIntensity cxA cxB cxH cxR1 cxGamma 1) measurable_const)
  exact measurableSet_le continuous_abs.measurable measurable_const

private lemma cxGv_measurable (ε' : ℝ) : Measurable (cxGv ε') := by
  refine (measurable_const.mul (measurable_vertChordIntensity cxA cxB cxH cxRs cxGamma 1)).sub ?_
  refine measurable_const.mul (Measurable.ite ?_
    (measurable_vertChordIntensity cxA cxB cxH cxR1 cxGamma 1) measurable_const)
  exact measurableSet_Iic

private lemma cx_cox_laplace_eval {Ωveh : Type*} [MeasurableSpace Ωveh] {Pveh : Measure Ωveh}
    {Φh Φv : Ωveh → Measure ℝ} {Ψth : Ωveh → Measure (ℝ × ℝ)}
    (hind : IndepFun Φh Φv Pveh)
    (hΦh : TauCeti.Probability.IsPoissonRandomMeasure Pveh Φh ((cxLamL : ℝ≥0∞) • volume))
    (hΦv : TauCeti.Probability.IsPoissonRandomMeasure Pveh Φv ((cxLamL : ℝ≥0∞) • volume))
    (hCox : IsCoxProcess Pveh Ψth fun ω ↦ mplpLosIntensity cxA cxB cxH cxLamV (Φh ω) (Φv ω))
    (ε' : ℝ) (hε0 : 0 ≤ ε') (hεc : ε' ≤ cxC) :
    let f : ℝ × ℝ → ℝ≥0∞ :=
      cxS1.indicator (fun _ ↦ ENNReal.ofReal (-(Real.log (1 - (cxC - ε'))))) +
        (cxS3 \ cxS1).indicator (fun _ ↦ ENNReal.ofReal cxK)
    (∀ z ∈ cxS1, 1 - (ENNReal.expNeg (f z) : ℝ≥0∞) = ENNReal.ofReal (cxC - ε')) →
    (∀ z ∈ cxS3 \ cxS1, 1 - (ENNReal.expNeg (f z) : ℝ≥0∞) = ENNReal.ofReal cxC) →
    (∀ z ∉ cxS3, 1 - (ENNReal.expNeg (f z) : ℝ≥0∞) = 0) →
    Measurable f →
    (∫⁻ ω, (ENNReal.expNeg (∫⁻ z, f z ∂Ψth ω) : ℝ≥0∞) ∂Pveh).toReal =
      Real.exp ((cxLamL : ℝ) *
        (2 * (∫ ρ in (0 : ℝ)..(cxRs * Real.sin (cxGamma / 2)), (Real.exp (-cxGh ε' ρ) - 1)) +
          ∫ ρ in (0 : ℝ)..cxRs, (Real.exp (-cxGv ε' ρ) - 1))) := by
  intro f hS1_v hS31_v hnotS3 hf_m
  have hcox_l := hCox.lintegral_mul_expNeg (h := fun _ ↦ (1 : ℝ≥0∞)) measurable_const hf_m
  simp only [one_mul] at hcox_l
  rw [hcox_l]
  let Λh : Measure ℝ → ℝ≥0∞ := fun ξ ↦
    ∫⁻ ρ in Icc (-(cxRs * Real.sin (cxGamma / 2))) (cxRs * Real.sin (cxGamma / 2)),
      ENNReal.ofReal (cxGh ε' ρ) ∂ξ
  let Λv : Measure ℝ → ℝ≥0∞ := fun ξ ↦ ∫⁻ ρ in Icc 0 cxRs, ENNReal.ofReal (cxGv ε' ρ) ∂ξ
  have hgh_nn := cxGh_nonneg hεc
  have hgv_nn := cxGv_nonneg hεc
  have hgh_bnd :
      ∀ ρ ∈ Icc (-(cxRs * Real.sin (cxGamma / 2))) (cxRs * Real.sin (cxGamma / 2)),
        cxGh ε' ρ ≤ cxRs := by
    intro ρ hρ
    have hH3_le := horizChordIntensity_le cx_ha0 cxB cxH cxRs_pos.le cxGamma_pos cxGamma_lt_pi
      (abs_le.mpr hρ) zero_le_one
    have hH3_nn := horizChordIntensity_nonneg cx_ha0 cxB cxH cxRs_pos.le cxGamma_pos cxGamma_lt_pi
      (abs_le.mpr hρ) zero_le_one
    have hc1 : cxC ≤ 1 := by dsimp [cxC]; linarith [Real.exp_pos (-cxK)]
    have htail0 : 0 ≤ ε' * (if |ρ| ≤ cxR1 * Real.sin (cxGamma / 2)
        then horizChordIntensity cxA cxB cxH cxR1 cxGamma 1 ρ else 0) := by
      refine mul_nonneg hε0 ?_
      split_ifs with h1
      · exact horizChordIntensity_nonneg cx_ha0 cxB cxH cxR1_pos.le cxGamma_pos cxGamma_lt_pi
          h1 zero_le_one
      · exact le_rfl
    dsimp [cxGh]
    exact (sub_le_self _ htail0).trans ((mul_le_of_le_one_left hH3_nn hc1).trans (by linarith))
  have hgv_bnd : ∀ ρ ∈ Icc 0 cxRs, cxGv ε' ρ ≤ 2 * cxRs := by
    intro ρ hρ
    have hV3_le := vertChordIntensity_le cx_ha0 cxB cxH cxRs_pos.le cxGamma_pos cxGamma_lt_pi
      hρ.1 zero_le_one
    have hV3_nn := vertChordIntensity_nonneg cx_ha0 cxB cxH cxRs cxGamma_pos cxGamma_lt_pi
      hρ.1 zero_le_one
    have hc1 : cxC ≤ 1 := by dsimp [cxC]; linarith [Real.exp_pos (-cxK)]
    have htail0 : 0 ≤ ε' * (if ρ ≤ cxR1
        then vertChordIntensity cxA cxB cxH cxR1 cxGamma 1 ρ else 0) := by
      refine mul_nonneg hε0 ?_
      split_ifs with h1
      · exact vertChordIntensity_nonneg cx_ha0 cxB cxH cxR1 cxGamma_pos cxGamma_lt_pi
          hρ.1 zero_le_one
      · exact le_rfl
    dsimp [cxGv]
    exact (sub_le_self _ htail0).trans ((mul_le_of_le_one_left hV3_nn hc1).trans (by linarith))
  have hgh_even : ∀ ρ, cxGh ε' (-ρ) = cxGh ε' ρ := fun ρ ↦ by
    simp [cxGh, horizChordIntensity_neg, abs_neg]
  have hgh_meas : Measurable (cxGh ε') := cxGh_measurable ε'
  have hgv_meas : Measurable (cxGv ε') := cxGv_measurable ε'
  have hae_fin_3 := ae_mplpLosIntensity_cartesianSectorRegion_lt_top (a := cxA) (b := cxB)
    (H := cxH) (lamV := cxLamV) cx_ha0 cxRs_pos.le cxGamma_pos cxGamma_lt_pi hΦh hΦv
  have hae_fin_1 := ae_mplpLosIntensity_cartesianSectorRegion_lt_top (a := cxA) (b := cxB)
    (H := cxH) (lamV := cxLamV) cx_ha0 cxR1_pos.le cxGamma_pos cxGamma_lt_pi hΦh hΦv
  have hae_fin_gh := ae_setLIntegral_ofReal_lt_top hΦh hgh_bnd
  have hae_fin_gv := ae_setLIntegral_ofReal_lt_top hΦv hgv_bnd
  have hae_split : (fun ω ↦ (ENNReal.expNeg
      (∫⁻ z, 1 - (ENNReal.expNeg (f z) : ℝ≥0∞)
        ∂mplpLosIntensity cxA cxB cxH cxLamV (Φh ω) (Φv ω)) : ℝ≥0∞)) =ᵐ[Pveh]
      fun ω ↦ ENNReal.ofReal
        (Real.exp (-(Λh (Φh ω)).toReal) * Real.exp (-(Λv (Φv ω)).toReal)) := by
    filter_upwards [hae_fin_3, hae_fin_1, hae_fin_gh, hae_fin_gv] with ω _ h1 hgh_fin hgv_fin
    have hint_eq : ∫⁻ z, 1 - (ENNReal.expNeg (f z) : ℝ≥0∞)
        ∂mplpLosIntensity cxA cxB cxH cxLamV (Φh ω) (Φv ω) =
        Λh (Φh ω) + Λv (Φv ω) := by
      let q : ℝ × ℝ → ℝ≥0∞ := fun z ↦ 1 - (ENNReal.expNeg (f z) : ℝ≥0∞)
      have hq_add : ∀ z, q z + cxS1.indicator (fun _ ↦ ENNReal.ofReal ε') z =
          cxS3.indicator (fun _ ↦ ENNReal.ofReal cxC) z := by
        intro z
        by_cases hz1 : z ∈ cxS1
        · have hz3 : z ∈ cxS3 := cxS1_sub_S3 hz1
          simp only [q, hS1_v z hz1, indicator_of_mem hz1, indicator_of_mem hz3,
            ← ENNReal.ofReal_add (by linarith : 0 ≤ cxC - ε') hε0]
          ring_nf
        · by_cases hz3 : z ∈ cxS3
          · simp only [q, hS31_v z ⟨hz3, hz1⟩, indicator_of_notMem hz1, indicator_of_mem hz3,
              add_zero]
          · simp only [q, hnotS3 z hz3, indicator_of_notMem hz1, indicator_of_notMem hz3,
              add_zero]
      have hq_meas : Measurable q :=
        measurable_const.sub
          (measurable_coe_nnreal_ennreal.comp (ENNReal.continuous_expNeg.measurable.comp hf_m))
      have hsum_lhs : (∫⁻ z, q z ∂mplpLosIntensity cxA cxB cxH cxLamV (Φh ω) (Φv ω)) +
          ENNReal.ofReal ε' * mplpLosIntensity cxA cxB cxH cxLamV (Φh ω) (Φv ω) cxS1 =
          ENNReal.ofReal cxC * mplpLosIntensity cxA cxB cxH cxLamV (Φh ω) (Φv ω) cxS3 := by
        have hs1 : ENNReal.ofReal ε' * mplpLosIntensity cxA cxB cxH cxLamV (Φh ω) (Φv ω) cxS1 =
            ∫⁻ z, cxS1.indicator (fun _ ↦ ENNReal.ofReal ε') z
              ∂mplpLosIntensity cxA cxB cxH cxLamV (Φh ω) (Φv ω) := by
          rw [lintegral_indicator cxS1_meas, lintegral_const, Measure.restrict_apply_univ]
        have hs3 : ENNReal.ofReal cxC * mplpLosIntensity cxA cxB cxH cxLamV (Φh ω) (Φv ω) cxS3 =
            ∫⁻ z, cxS3.indicator (fun _ ↦ ENNReal.ofReal cxC) z
              ∂mplpLosIntensity cxA cxB cxH cxLamV (Φh ω) (Φv ω) := by
          rw [lintegral_indicator cxS3_meas, lintegral_const, Measure.restrict_apply_univ]
        rw [hs1, hs3, ← lintegral_add_left hq_meas]
        exact lintegral_congr hq_add
      have hlamV_coe : (cxLamV : ℝ) = 1 := by rw [cxLamV_def]; norm_num
      have heval3 := mplpLosIntensity_cartesianSectorRegion cx_ha0 cxB cxH cxLamV cxRs_pos.le
        cxGamma_pos cxGamma_lt_pi (Φh ω) (Φv ω)
      have heval1 := mplpLosIntensity_cartesianSectorRegion cx_ha0 cxB cxH cxLamV cxR1_pos.le
        cxGamma_pos cxGamma_lt_pi (Φh ω) (Φv ω)
      rw [hlamV_coe] at heval3 heval1
      have hIcc_sub_h :
          Icc (-(cxR1 * Real.sin (cxGamma / 2))) (cxR1 * Real.sin (cxGamma / 2)) ⊆
            Icc (-(cxRs * Real.sin (cxGamma / 2))) (cxRs * Real.sin (cxGamma / 2)) := by
        intro ρ hρ
        have hmul := mul_le_mul_of_nonneg_right cxR1_le_rs cxSin0
        exact ⟨by linarith [hρ.1], by linarith [hρ.2]⟩
      have hIcc_sub_v : Icc (0 : ℝ) cxR1 ⊆ Icc 0 cxRs := Icc_subset_Icc_right cxR1_le_rs
      have hhoriz_sum :
          Λh (Φh ω) + ENNReal.ofReal ε' *
            (∫⁻ ρ in Icc (-(cxR1 * Real.sin (cxGamma / 2))) (cxR1 * Real.sin (cxGamma / 2)),
              ENNReal.ofReal (horizChordIntensity cxA cxB cxH cxR1 cxGamma 1 ρ) ∂Φh ω) =
          ENNReal.ofReal cxC *
            (∫⁻ ρ in Icc (-(cxRs * Real.sin (cxGamma / 2))) (cxRs * Real.sin (cxGamma / 2)),
              ENNReal.ofReal (horizChordIntensity cxA cxB cxH cxRs cxGamma 1 ρ) ∂Φh ω) := by
        dsimp only [Λh]
        rw [← lintegral_const_mul _
              (f := fun ρ ↦ ENNReal.ofReal (horizChordIntensity cxA cxB cxH cxR1 cxGamma 1 ρ))
              (ENNReal.measurable_ofReal.comp
                (measurable_horizChordIntensity cxA cxB cxH cxR1 cxGamma 1)),
            ← lintegral_const_mul _
              (f := fun ρ ↦ ENNReal.ofReal (horizChordIntensity cxA cxB cxH cxRs cxGamma 1 ρ))
              (ENNReal.measurable_ofReal.comp
                (measurable_horizChordIntensity cxA cxB cxH cxRs cxGamma 1)),
            ← lintegral_indicator measurableSet_Icc, ← lintegral_indicator measurableSet_Icc,
            ← lintegral_indicator measurableSet_Icc,
            ← lintegral_add_left
              (f := fun ρ ↦ (Icc (-(cxRs * Real.sin (cxGamma / 2)))
                (cxRs * Real.sin (cxGamma / 2))).indicator
                  (fun ρ ↦ ENNReal.ofReal (cxGh ε' ρ)) ρ)
              ((ENNReal.measurable_ofReal.comp hgh_meas).indicator measurableSet_Icc)]
        refine lintegral_congr fun ρ ↦ ?_
        by_cases hρ3 : |ρ| ≤ cxRs * Real.sin (cxGamma / 2)
        · have hρ3_mem :
              ρ ∈ Icc (-(cxRs * Real.sin (cxGamma / 2))) (cxRs * Real.sin (cxGamma / 2)) :=
            abs_le.mp hρ3
          by_cases hρ1 : |ρ| ≤ cxR1 * Real.sin (cxGamma / 2)
          · have hρ1_mem :
                ρ ∈ Icc (-(cxR1 * Real.sin (cxGamma / 2))) (cxR1 * Real.sin (cxGamma / 2)) :=
              abs_le.mp hρ1
            have hgh_ρ : 0 ≤ cxGh ε' ρ := hgh_nn ρ hρ3_mem
            simp only [indicator_of_mem hρ3_mem, indicator_of_mem hρ1_mem,
              ← ENNReal.ofReal_mul hε0, ← ENNReal.ofReal_mul cxC_pos.le,
              ← ENNReal.ofReal_add hgh_ρ (mul_nonneg hε0 (horizChordIntensity_nonneg cx_ha0 cxB cxH
                cxR1_pos.le cxGamma_pos cxGamma_lt_pi hρ1 zero_le_one))]
            congr 1; dsimp [cxGh]; simp only [hρ1, ↓reduceIte]; ring
          · have hρ1_not :
                ρ ∉ Icc (-(cxR1 * Real.sin (cxGamma / 2))) (cxR1 * Real.sin (cxGamma / 2)) := by
              simpa [mem_Icc, ← abs_le] using hρ1
            simp only [indicator_of_mem hρ3_mem, indicator_of_notMem hρ1_not, add_zero,
              ← ENNReal.ofReal_mul cxC_pos.le]
            congr 1; dsimp [cxGh]; simp only [hρ1, ↓reduceIte, mul_zero, sub_zero]
        · have hρ3_not :
              ρ ∉ Icc (-(cxRs * Real.sin (cxGamma / 2))) (cxRs * Real.sin (cxGamma / 2)) := by
            simpa [mem_Icc, ← abs_le] using hρ3
          have hρ1_not :
              ρ ∉ Icc (-(cxR1 * Real.sin (cxGamma / 2))) (cxR1 * Real.sin (cxGamma / 2)) :=
            fun h ↦ hρ3_not (hIcc_sub_h h)
          simp [hρ3_not, hρ1_not]
      have hvert_sum :
          Λv (Φv ω) + ENNReal.ofReal ε' *
            (∫⁻ ρ in Icc 0 cxR1,
              ENNReal.ofReal (vertChordIntensity cxA cxB cxH cxR1 cxGamma 1 ρ) ∂Φv ω) =
          ENNReal.ofReal cxC *
            (∫⁻ ρ in Icc 0 cxRs,
              ENNReal.ofReal (vertChordIntensity cxA cxB cxH cxRs cxGamma 1 ρ) ∂Φv ω) := by
        dsimp only [Λv]
        rw [← lintegral_const_mul _
              (f := fun ρ ↦ ENNReal.ofReal (vertChordIntensity cxA cxB cxH cxR1 cxGamma 1 ρ))
              (ENNReal.measurable_ofReal.comp
                (measurable_vertChordIntensity cxA cxB cxH cxR1 cxGamma 1)),
            ← lintegral_const_mul _
              (f := fun ρ ↦ ENNReal.ofReal (vertChordIntensity cxA cxB cxH cxRs cxGamma 1 ρ))
              (ENNReal.measurable_ofReal.comp
                (measurable_vertChordIntensity cxA cxB cxH cxRs cxGamma 1)),
            ← lintegral_indicator measurableSet_Icc, ← lintegral_indicator measurableSet_Icc,
            ← lintegral_indicator measurableSet_Icc,
            ← lintegral_add_left
              (f := fun ρ ↦ (Icc 0 cxRs).indicator (fun ρ ↦ ENNReal.ofReal (cxGv ε' ρ)) ρ)
              ((ENNReal.measurable_ofReal.comp hgv_meas).indicator measurableSet_Icc)]
        refine lintegral_congr fun ρ ↦ ?_
        by_cases hρ3 : ρ ∈ Icc 0 cxRs
        · by_cases hρ1 : ρ ∈ Icc 0 cxR1
          · have hρ1_le : ρ ≤ cxR1 := hρ1.2
            have hgv_ρ : 0 ≤ cxGv ε' ρ := hgv_nn ρ hρ3
            simp only [indicator_of_mem hρ3, indicator_of_mem hρ1,
              ← ENNReal.ofReal_mul hε0, ← ENNReal.ofReal_mul cxC_pos.le,
              ← ENNReal.ofReal_add hgv_ρ (mul_nonneg hε0 (vertChordIntensity_nonneg cx_ha0 cxB cxH
                cxR1 cxGamma_pos cxGamma_lt_pi hρ1.1 zero_le_one))]
            congr 1; dsimp [cxGv]; simp only [hρ1_le, ↓reduceIte]; ring
          · have hρ1_not : ¬ ρ ≤ cxR1 := fun h ↦ hρ1 ⟨hρ3.1, h⟩
            simp only [indicator_of_mem hρ3, indicator_of_notMem hρ1, add_zero,
              ← ENNReal.ofReal_mul cxC_pos.le]
            congr 1; dsimp [cxGv]; simp only [hρ1_not, ↓reduceIte, mul_zero, sub_zero]
        · have hρ1_not : ρ ∉ Icc 0 cxR1 := fun h ↦ hρ3 (hIcc_sub_v h)
          simp [hρ3, hρ1_not]
      have htotal : (Λh (Φh ω) + Λv (Φv ω)) +
          ENNReal.ofReal ε' * mplpLosIntensity cxA cxB cxH cxLamV (Φh ω) (Φv ω) cxS1 =
          ENNReal.ofReal cxC * mplpLosIntensity cxA cxB cxH cxLamV (Φh ω) (Φv ω) cxS3 := by
        dsimp only [cxS1, cxS3]
        rw [heval1, heval3, mul_add, mul_add, ← hhoriz_sum, ← hvert_sum]
        ring
      have hfin_term :
          ENNReal.ofReal ε' * mplpLosIntensity cxA cxB cxH cxLamV (Φh ω) (Φv ω) cxS1 ≠ ⊤ :=
        (ENNReal.mul_lt_top ENNReal.ofReal_lt_top h1).ne
      exact (ENNReal.add_left_inj hfin_term).mp (hsum_lhs.trans htotal.symm)
    rw [hint_eq, ← ENNReal.ofReal_toReal (ENNReal.add_lt_top.mpr ⟨hgh_fin, hgv_fin⟩).ne,
      coe_expNeg_ofReal' ENNReal.toReal_nonneg,
      ENNReal.toReal_add hgh_fin.ne hgv_fin.ne, neg_add, Real.exp_add]
  have hΛh_meas : Measurable fun ω ↦ Real.exp (-(Λh (Φh ω)).toReal) := by
    refine Real.continuous_exp.measurable.comp ((ENNReal.measurable_toReal.comp ?_).neg)
    have h_eq : Λh = fun ξ ↦ ∫⁻ ρ, (Icc (-(cxRs * Real.sin (cxGamma / 2)))
        (cxRs * Real.sin (cxGamma / 2))).indicator
          (fun r ↦ ENNReal.ofReal (cxGh ε' r)) ρ ∂ξ := by
      ext ξ; exact (lintegral_indicator measurableSet_Icc _).symm
    rw [h_eq]
    exact (Measure.measurable_lintegral
      ((ENNReal.measurable_ofReal.comp hgh_meas).indicator measurableSet_Icc)).comp
        hΦh.measurable
  have hΛv_meas : Measurable fun ω ↦ Real.exp (-(Λv (Φv ω)).toReal) := by
    refine Real.continuous_exp.measurable.comp ((ENNReal.measurable_toReal.comp ?_).neg)
    have h_eq : Λv = fun ξ ↦ ∫⁻ ρ, (Icc 0 cxRs).indicator
        (fun r ↦ ENNReal.ofReal (cxGv ε' r)) ρ ∂ξ := by
      ext ξ; exact (lintegral_indicator measurableSet_Icc _).symm
    rw [h_eq]
    exact (Measure.measurable_lintegral
      ((ENNReal.measurable_ofReal.comp hgv_meas).indicator measurableSet_Icc)).comp
        hΦv.measurable
  have hind_exp : IndepFun (fun ω ↦ Real.exp (-(Λh (Φh ω)).toReal))
      (fun ω ↦ Real.exp (-(Λv (Φv ω)).toReal)) Pveh := by
    change ((fun ξ ↦ Real.exp (-(Λh ξ).toReal)) ∘ Φh) ⟂ᵢ[Pveh]
      ((fun ξ ↦ Real.exp (-(Λv ξ).toReal)) ∘ Φv)
    refine hind.comp ?_ ?_
    · refine Real.continuous_exp.measurable.comp ((ENNReal.measurable_toReal.comp ?_).neg)
      have h_eq : Λh = fun ξ ↦ ∫⁻ ρ, (Icc (-(cxRs * Real.sin (cxGamma / 2)))
          (cxRs * Real.sin (cxGamma / 2))).indicator
          (fun r ↦ ENNReal.ofReal (cxGh ε' r)) ρ ∂ξ := by
        ext ξ; exact (lintegral_indicator measurableSet_Icc _).symm
      rw [h_eq]
      exact Measure.measurable_lintegral
        ((ENNReal.measurable_ofReal.comp hgh_meas).indicator measurableSet_Icc)
    · refine Real.continuous_exp.measurable.comp ((ENNReal.measurable_toReal.comp ?_).neg)
      have h_eq : Λv = fun ξ ↦ ∫⁻ ρ, (Icc 0 cxRs).indicator
          (fun r ↦ ENNReal.ofReal (cxGv ε' r)) ρ ∂ξ := by
        ext ξ; exact (lintegral_indicator measurableSet_Icc _).symm
      rw [h_eq]
      exact Measure.measurable_lintegral
        ((ENNReal.measurable_ofReal.comp hgv_meas).indicator measurableSet_Icc)
  have hL1 := integral_exp_setLIntegral_symm_mul_sub_one hΦh (mul_nonneg cxRs_pos.le cxSin0)
    hgh_meas hgh_even hgh_nn hgh_bnd (by norm_num : (0 : ℝ) ≤ 1)
  have hL2 := integral_exp_setLIntegral_mul_sub_one hΦv cxRs_pos.le hgv_meas hgv_nn hgv_bnd
    (by norm_num : (0 : ℝ) ≤ 1)
  simp only [zero_sub, mul_neg_one] at hL1 hL2
  have hl_toReal :
      (∫⁻ ω, (ENNReal.expNeg (∫⁻ z, 1 - (ENNReal.expNeg (f z) : ℝ≥0∞)
          ∂mplpLosIntensity cxA cxB cxH cxLamV (Φh ω) (Φv ω)) : ℝ≥0∞) ∂Pveh).toReal =
        ∫ ω, Real.exp (-(Λh (Φh ω)).toReal) * Real.exp (-(Λv (Φv ω)).toReal) ∂Pveh := by
    have hm_prod : Measurable fun ω ↦
        Real.exp (-(Λh (Φh ω)).toReal) * Real.exp (-(Λv (Φv ω)).toReal) :=
      hΛh_meas.mul hΛv_meas
    rw [lintegral_congr_ae hae_split,
      ← integral_eq_lintegral_of_nonneg_ae
        (ae_of_all _ fun ω ↦ mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
        hm_prod.aestronglyMeasurable]
  rw [hl_toReal]
  change ∫ ω, ((fun ω ↦ Real.exp (-(Λh (Φh ω)).toReal)) *
    (fun ω ↦ Real.exp (-(Λv (Φv ω)).toReal))) ω ∂Pveh = _
  rw [hind_exp.integral_mul_eq_mul_integral hΛh_meas.aestronglyMeasurable
    hΛv_meas.aestronglyMeasurable]
  have hL1' : ∫ ω, Real.exp (-(Λh (Φh ω)).toReal) ∂Pveh =
      Real.exp ((cxLamL : ℝ) * (2 * ∫ ρ in (0 : ℝ)..(cxRs * Real.sin (cxGamma / 2)),
        (Real.exp (-cxGh ε' ρ) - 1))) := by
    simpa only [Λh, mul_neg, mul_one] using hL1
  have hL2' : ∫ ω, Real.exp (-(Λv (Φv ω)).toReal) ∂Pveh =
      Real.exp ((cxLamL : ℝ) * ∫ ρ in (0 : ℝ)..cxRs, (Real.exp (-cxGv ε' ρ) - 1)) := by
    simpa only [Λv, mul_neg, mul_one] using hL2
  rw [hL1', hL2', ← Real.exp_add]
  congr 1; ring

private lemma cx_exp_diff_le {d : ℝ} (hd0 : 0 ≤ d) (hd1 : d ≤ 1 / 1000) :
    Real.exp d - 1 ≤ d * (1002 / 1000) := by
  have h1 : Real.exp d - 1 ≤ d * Real.exp d := by
    have h := Real.add_one_le_exp (-d)
    rw [Real.exp_neg] at h
    have h' : (1 - d) * Real.exp d ≤ 1 := by
      calc (1 - d) * Real.exp d ≤ (Real.exp d)⁻¹ * Real.exp d :=
            mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
        _ = 1 := inv_mul_cancel₀ (Real.exp_pos _).ne'
    linarith
  have h2 : Real.exp d ≤ 1002 / 1000 := by
    have hadd := Real.add_one_le_exp (-d)
    rw [Real.exp_neg] at hadd
    have hm : 1 - 1 / 1000 ≤ (Real.exp d)⁻¹ := by linarith
    have hm' := inv_anti₀ (by norm_num : (0 : ℝ) < 1 - 1 / 1000) hm
    rw [inv_inv] at hm'
    linarith
  exact h1.trans (mul_le_mul_of_nonneg_left h2 hd0)

private lemma cx_exp_lip (A B : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B) :
    |Real.exp (-A) - Real.exp (-B)| ≤ |A - B| := by
  have hsub_sym :
      ∀ X Y : ℝ, 0 ≤ X → 0 ≤ Y → X ≤ Y → Real.exp (-X) - Real.exp (-Y) ≤ Y - X := by
    intro X Y _ _ hXY
    have hdiff : Real.exp (-X) - Real.exp (-Y) =
        Real.exp (-X) * (1 - Real.exp (-(Y - X))) := by
      rw [show -(Y - X) = -Y + X by ring, Real.exp_add, mul_sub, mul_one,
        mul_left_comm, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
    have hadd := Real.add_one_le_exp (-(Y - X))
    have hexpX : Real.exp (-X) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    calc Real.exp (-X) - Real.exp (-Y) = Real.exp (-X) * (1 - Real.exp (-(Y - X))) := hdiff
      _ ≤ 1 * (Y - X) := mul_le_mul hexpX (by linarith)
          (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith))) zero_le_one
      _ = Y - X := one_mul _
  rcases le_total A B with hAB | hBA
  · have h1 : Real.exp (-B) ≤ Real.exp (-A) := Real.exp_le_exp.mpr (by linarith)
    rw [abs_of_nonneg (sub_nonneg.mpr h1), abs_of_nonpos (sub_nonpos.mpr hAB), neg_sub]
    exact hsub_sym A B hA hB hAB
  · have h1 : Real.exp (-A) ≤ Real.exp (-B) := Real.exp_le_exp.mpr (by linarith)
    rw [abs_of_nonpos (sub_nonpos.mpr h1), neg_sub, abs_of_nonneg (sub_nonneg.mpr hBA)]
    exact hsub_sym B A hB hA hBA

private lemma cx_c_mul_horiz_ge_two {ρ : ℝ} (hρ0 : 0 ≤ ρ)
    (hρ1 : ρ ≤ cxR1 * Real.sin (cxGamma / 2)) :
    (2 : ℝ) ≤ cxC * horizChordIntensity cxA cxB cxH cxRs cxGamma 1 ρ := by
  have hH3_raw : (25 : ℝ) / 10 ≤ horizChordIntensity cxA cxB cxH cxRs cxGamma 1 ρ := by
    rw [horizChordIntensity_def]
    have hlo : |ρ| * (Real.cos (cxGamma / 2) / Real.sin (cxGamma / 2)) = ρ := by
      rw [cx_cos_div_sin_gamma_div_two, mul_one, abs_of_nonneg hρ0]
    have hρ_hi : ρ ≤ 33 / 100 := by
      have := cx_sin_gamma_div_two_bounds.2; dsimp [cxR1] at hρ1; linarith
    have hhi : (298 / 100 : ℝ) ≤ √(cxRs ^ 2 - ρ ^ 2) := by
      rw [Real.le_sqrt (by norm_num) (by rw [cxRs_def]; nlinarith)]
      rw [cxRs_def]; nlinarith
    have hsub : ρ ≤ √(cxRs ^ 2 - ρ ^ 2) := by linarith
    have hconst : (√(cxRs ^ 2 - ρ ^ 2) - ρ) * ((1 : ℝ) * (99 / 100)) =
        ∫ _ in ρ..√(cxRs ^ 2 - ρ ^ 2), (1 : ℝ) * (99 / 100) := by
      rw [intervalIntegral.integral_const, smul_eq_mul]
    have hmono := intervalIntegral.integral_mono_on hsub
      (intervalIntegrable_const (c := (1 : ℝ) * (99 / 100)))
      (intervalIntegrable_lamV_mul_losProb cx_ha0 cxB cxH 1 ρ _ _)
      fun x _ ↦ mul_le_mul_of_nonneg_left (cx_losProb_ge _) zero_le_one
    rw [hlo]
    have h25 : (25 : ℝ) / 10 ≤ (√(cxRs ^ 2 - ρ ^ 2) - ρ) * ((1 : ℝ) * (99 / 100)) := by nlinarith
    linarith
  have hc_ge : (9999 / 10000 : ℝ) ≤ cxC := by
    dsimp [cxC, cxK]
    have h12 := cx_exp_neg_nat_le 12
    push_cast at h12
    have : (1000 / 2718 : ℝ) ^ 12 ≤ 1 / 10000 := by norm_num
    linarith
  nlinarith

private lemma cx_horiz_diff_le :
    (∫ ρ in (0 : ℝ)..(cxRs * Real.sin (cxGamma / 2)), (Real.exp (-cxGh cxEps ρ) - 1)) -
      (∫ ρ in (0 : ℝ)..(cxRs * Real.sin (cxGamma / 2)), (Real.exp (-cxGh 0 ρ) - 1)) ≤
      cxEps * ((1002 / 1000 : ℝ) * (cxR1 * (71 / 100 : ℝ)) * cxR1 * (1000 / 2718 : ℝ) ^ 2) := by
  have hlen : 0 ≤ cxRs * Real.sin (cxGamma / 2) := mul_nonneg cxRs_pos.le cxSin0
  have hLh1_le_Lh3 : cxR1 * Real.sin (cxGamma / 2) ≤ cxRs * Real.sin (cxGamma / 2) := by
    exact mul_le_mul_of_nonneg_right cxR1_le_rs cxSin0
  have hghu_nn : ∀ ρ ∈ Icc 0 (cxRs * Real.sin (cxGamma / 2)), 0 ≤ cxGh cxEps ρ := fun ρ hρ ↦
    cxGh_nonneg cxEps_lt_cxC.le ρ ⟨by linarith [hρ.1, hρ.2], hρ.2⟩
  have hgh0_nn : ∀ ρ ∈ Icc 0 (cxRs * Real.sin (cxGamma / 2)), 0 ≤ cxGh 0 ρ := fun ρ hρ ↦
    cxGh_nonneg cxC_pos.le ρ ⟨by linarith [hρ.1, hρ.2], hρ.2⟩
  have hiA : IntervalIntegrable (fun ρ ↦ Real.exp (-cxGh cxEps ρ) - 1) volume 0
      (cxRs * Real.sin (cxGamma / 2)) :=
    cx_intervalIntegrable_of_bounded (C := 2) hlen
      ((Real.continuous_exp.measurable.comp (cxGh_measurable cxEps).neg).sub measurable_const)
      fun ρ hρ ↦ by
        have h1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (hghu_nn ρ hρ))
        rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h1)]
        linarith [Real.exp_pos (-cxGh cxEps ρ)]
  have hiB : IntervalIntegrable (fun ρ ↦ Real.exp (-cxGh 0 ρ) - 1) volume 0
      (cxRs * Real.sin (cxGamma / 2)) :=
    cx_intervalIntegrable_of_bounded (C := 2) hlen
      ((Real.continuous_exp.measurable.comp (cxGh_measurable 0).neg).sub measurable_const)
      fun ρ hρ ↦ by
        have h1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (hgh0_nn ρ hρ))
        rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h1)]
        linarith [Real.exp_pos (-cxGh 0 ρ)]
  have hdiff_eq :
      (∫ ρ in (0 : ℝ)..(cxRs * Real.sin (cxGamma / 2)), (Real.exp (-cxGh cxEps ρ) - 1)) -
        (∫ ρ in (0 : ℝ)..(cxRs * Real.sin (cxGamma / 2)), (Real.exp (-cxGh 0 ρ) - 1)) =
        ∫ ρ in (0 : ℝ)..(cxRs * Real.sin (cxGamma / 2)),
          (Real.exp (-cxGh cxEps ρ) - Real.exp (-cxGh 0 ρ)) := by
    rw [← intervalIntegral.integral_sub hiA hiB]
    exact intervalIntegral.integral_congr fun ρ _ ↦ by ring
  have hh_int_diff : IntervalIntegrable (fun ρ ↦ Real.exp (-cxGh cxEps ρ) - Real.exp (-cxGh 0 ρ))
      volume 0 (cxRs * Real.sin (cxGamma / 2)) :=
    cx_intervalIntegrable_of_bounded (C := 2) hlen
      ((Real.continuous_exp.measurable.comp (cxGh_measurable cxEps).neg).sub
        (Real.continuous_exp.measurable.comp (cxGh_measurable 0).neg)) fun ρ hρ ↦ by
      have h1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (hghu_nn ρ hρ))
      have h2 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (hgh0_nn ρ hρ))
      have h3 := Real.exp_pos (-cxGh cxEps ρ)
      have h4 := Real.exp_pos (-cxGh 0 ρ)
      rw [abs_le]; constructor <;> linarith
  have hh_split :
      (∫ ρ in (0 : ℝ)..(cxR1 * Real.sin (cxGamma / 2)),
          (Real.exp (-cxGh cxEps ρ) - Real.exp (-cxGh 0 ρ))) +
        (∫ ρ in (cxR1 * Real.sin (cxGamma / 2))..(cxRs * Real.sin (cxGamma / 2)),
          (Real.exp (-cxGh cxEps ρ) - Real.exp (-cxGh 0 ρ))) =
        ∫ ρ in (0 : ℝ)..(cxRs * Real.sin (cxGamma / 2)),
          (Real.exp (-cxGh cxEps ρ) - Real.exp (-cxGh 0 ρ)) :=
    intervalIntegral.integral_add_adjacent_intervals
      (hh_int_diff.mono_set (by
        rw [uIcc_of_le hlen, uIcc_of_le (mul_nonneg cxR1_pos.le cxSin0)]
        exact Icc_subset_Icc_right hLh1_le_Lh3))
      (hh_int_diff.mono_set (by
        rw [uIcc_of_le hlen, uIcc_of_le hLh1_le_Lh3]
        exact Icc_subset_Icc_left (mul_nonneg cxR1_pos.le cxSin0)))
  have hh_tail_0 :
      ∫ ρ in (cxR1 * Real.sin (cxGamma / 2))..(cxRs * Real.sin (cxGamma / 2)),
        (Real.exp (-cxGh cxEps ρ) - Real.exp (-cxGh 0 ρ)) = 0 := by
    rw [intervalIntegral.integral_of_le hLh1_le_Lh3]
    refine setIntegral_eq_zero_of_forall_eq_zero fun ρ hρ ↦ ?_
    have hnot : ¬ |ρ| ≤ cxR1 * Real.sin (cxGamma / 2) := by
      rw [abs_of_nonneg (by linarith [hρ.1, mul_nonneg cxR1_pos.le cxSin0])]
      exact not_le.mpr hρ.1
    simp [cxGh, hnot]
  have hh_head_le : ∫ ρ in (0 : ℝ)..(cxR1 * Real.sin (cxGamma / 2)),
      (Real.exp (-cxGh cxEps ρ) - Real.exp (-cxGh 0 ρ)) ≤
      cxEps * ((1002 / 1000 : ℝ) * (cxR1 * (71 / 100 : ℝ)) * cxR1 * (1000 / 2718 : ℝ) ^ 2) := by
    have hconst_int : ∫ _ in (0 : ℝ)..(cxR1 * Real.sin (cxGamma / 2)),
        cxEps * ((1002 / 1000 : ℝ) * cxR1 * (1000 / 2718 : ℝ) ^ 2) =
        (cxR1 * Real.sin (cxGamma / 2)) *
          (cxEps * ((1002 / 1000 : ℝ) * cxR1 * (1000 / 2718 : ℝ) ^ 2)) := by
      rw [intervalIntegral.integral_const, smul_eq_mul]; ring
    have hmono := intervalIntegral.integral_mono_on (mul_nonneg cxR1_pos.le cxSin0)
      (hh_int_diff.mono_set (by
        rw [uIcc_of_le hlen, uIcc_of_le (mul_nonneg cxR1_pos.le cxSin0)]
        exact Icc_subset_Icc_right hLh1_le_Lh3))
      (intervalIntegrable_const
        (c := cxEps * ((1002 / 1000 : ℝ) * cxR1 * (1000 / 2718 : ℝ) ^ 2)))
      fun ρ hρ ↦ ?_
    · rw [hconst_int] at hmono
      have hsin_hi : Real.sin (cxGamma / 2) ≤ 71 / 100 := cx_sin_gamma_div_two_bounds.2
      have heq_rhs : (cxR1 * Real.sin (cxGamma / 2)) *
          (cxEps * ((1002 / 1000 : ℝ) * cxR1 * (1000 / 2718 : ℝ) ^ 2)) =
          cxEps * ((1002 / 1000 : ℝ) * (cxR1 * Real.sin (cxGamma / 2)) * cxR1 *
            (1000 / 2718 : ℝ) ^ 2) := by ring
      have hle_rhs : (cxR1 * Real.sin (cxGamma / 2)) *
          (cxEps * ((1002 / 1000 : ℝ) * cxR1 * (1000 / 2718 : ℝ) ^ 2)) ≤
          cxEps * ((1002 / 1000 : ℝ) * (cxR1 * (71 / 100 : ℝ)) * cxR1 *
            (1000 / 2718 : ℝ) ^ 2) := by
        rw [heq_rhs]
        have heps0 := cxEps_pos.le
        have hr10 := cxR1_pos.le
        gcongr
      exact hmono.trans hle_rhs
    · have hρ_abs : |ρ| ≤ cxR1 * Real.sin (cxGamma / 2) := by
        rw [abs_of_nonneg hρ.1]; exact hρ.2
      have hH1_le : horizChordIntensity cxA cxB cxH cxR1 cxGamma 1 ρ ≤ cxR1 := by
        simpa using horizChordIntensity_le cx_ha0 cxB cxH cxR1_pos.le cxGamma_pos cxGamma_lt_pi
          hρ_abs zero_le_one
      have hH1_nn := horizChordIntensity_nonneg cx_ha0 cxB cxH cxR1_pos.le cxGamma_pos
        cxGamma_lt_pi hρ_abs zero_le_one
      have hd_le : cxEps * horizChordIntensity cxA cxB cxH cxR1 cxGamma 1 ρ ≤ 1 / 1000 := by
        calc cxEps * horizChordIntensity cxA cxB cxH cxR1 cxGamma 1 ρ
            ≤ (1 / 1000000) * cxR1 := mul_le_mul cxEps_le hH1_le hH1_nn (by norm_num)
          _ ≤ 1 / 1000 := by dsimp [cxR1]; norm_num
      have hH3_ge : (2 : ℝ) ≤ cxC * horizChordIntensity cxA cxB cxH cxRs cxGamma 1 ρ :=
        cx_c_mul_horiz_ge_two hρ.1 hρ.2
      have hexp_2 : Real.exp (-(cxC * horizChordIntensity cxA cxB cxH cxRs cxGamma 1 ρ)) ≤
          (1000 / 2718 : ℝ) ^ 2 := by
        have h2 : Real.exp (-((2 : ℕ) : ℝ)) ≤ (1000 / 2718 : ℝ) ^ 2 := cx_exp_neg_nat_le 2
        rw [Nat.cast_ofNat] at h2
        exact (Real.exp_le_exp.mpr (by linarith)).trans h2
      have heq_fac : Real.exp (-cxGh cxEps ρ) - Real.exp (-cxGh 0 ρ) =
          Real.exp (-cxGh 0 ρ) *
            (Real.exp (cxEps * horizChordIntensity cxA cxB cxH cxR1 cxGamma 1 ρ) - 1) := by
        dsimp [cxGh]
        simp only [hρ_abs, ↓reduceIte, zero_mul, sub_zero]
        rw [show -(cxC * horizChordIntensity cxA cxB cxH cxRs cxGamma 1 ρ -
              cxEps * horizChordIntensity cxA cxB cxH cxR1 cxGamma 1 ρ) =
            -(cxC * horizChordIntensity cxA cxB cxH cxRs cxGamma 1 ρ) +
              cxEps * horizChordIntensity cxA cxB cxH cxR1 cxGamma 1 ρ by ring, Real.exp_add]
        ring
      have hhexp0 : Real.exp (-cxGh 0 ρ) ≤ (1000 / 2718 : ℝ) ^ 2 := by
        simpa [cxGh] using hexp_2
      rw [heq_fac]
      have hstep := cx_exp_diff_le (mul_nonneg cxEps_pos.le hH1_nn) hd_le
      calc Real.exp (-cxGh 0 ρ) *
            (Real.exp (cxEps * horizChordIntensity cxA cxB cxH cxR1 cxGamma 1 ρ) - 1)
          ≤ (1000 / 2718 : ℝ) ^ 2 * ((cxEps * cxR1) * (1002 / 1000 : ℝ)) := by
            refine mul_le_mul hhexp0 ?_
              (sub_nonneg.mpr (Real.one_le_exp (mul_nonneg cxEps_pos.le hH1_nn))) (by positivity)
            exact hstep.trans (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hH1_le cxEps_pos.le) (by norm_num))
        _ = cxEps * ((1002 / 1000 : ℝ) * cxR1 * (1000 / 2718 : ℝ) ^ 2) := by ring
  linarith

private lemma cx_vert_diff_le :
    (∫ ρ in (0 : ℝ)..cxRs, (Real.exp (-cxGv cxEps ρ) - 1)) -
      (∫ ρ in (0 : ℝ)..cxRs, (Real.exp (-cxGv 0 ρ) - 1)) ≤
      cxEps * ((1002 / 1000 : ℝ) * cxR1 ^ 2) := by
  have hgvu_nn : ∀ ρ ∈ Icc 0 cxRs, 0 ≤ cxGv cxEps ρ := fun ρ hρ ↦
    cxGv_nonneg cxEps_lt_cxC.le ρ hρ
  have hgv0_nn : ∀ ρ ∈ Icc 0 cxRs, 0 ≤ cxGv 0 ρ := fun ρ hρ ↦
    cxGv_nonneg cxC_pos.le ρ hρ
  have hiA : IntervalIntegrable (fun ρ ↦ Real.exp (-cxGv cxEps ρ) - 1) volume 0 cxRs :=
    cx_intervalIntegrable_of_bounded (C := 2) cxRs_pos.le
      ((Real.continuous_exp.measurable.comp (cxGv_measurable cxEps).neg).sub measurable_const)
      fun ρ hρ ↦ by
        have h1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (hgvu_nn ρ hρ))
        rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h1)]
        linarith [Real.exp_pos (-cxGv cxEps ρ)]
  have hiB : IntervalIntegrable (fun ρ ↦ Real.exp (-cxGv 0 ρ) - 1) volume 0 cxRs :=
    cx_intervalIntegrable_of_bounded (C := 2) cxRs_pos.le
      ((Real.continuous_exp.measurable.comp (cxGv_measurable 0).neg).sub measurable_const)
      fun ρ hρ ↦ by
        have h1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (hgv0_nn ρ hρ))
        rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h1)]
        linarith [Real.exp_pos (-cxGv 0 ρ)]
  have hdiff_eq :
      (∫ ρ in (0 : ℝ)..cxRs, (Real.exp (-cxGv cxEps ρ) - 1)) -
        (∫ ρ in (0 : ℝ)..cxRs, (Real.exp (-cxGv 0 ρ) - 1)) =
        ∫ ρ in (0 : ℝ)..cxRs, (Real.exp (-cxGv cxEps ρ) - Real.exp (-cxGv 0 ρ)) := by
    rw [← intervalIntegral.integral_sub hiA hiB]
    exact intervalIntegral.integral_congr fun ρ _ ↦ by ring
  have hv_int_diff : IntervalIntegrable (fun ρ ↦ Real.exp (-cxGv cxEps ρ) - Real.exp (-cxGv 0 ρ))
      volume 0 cxRs :=
    cx_intervalIntegrable_of_bounded (C := 2) cxRs_pos.le
      ((Real.continuous_exp.measurable.comp (cxGv_measurable cxEps).neg).sub
        (Real.continuous_exp.measurable.comp (cxGv_measurable 0).neg)) fun ρ hρ ↦ by
      have h1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (hgvu_nn ρ hρ))
      have h2 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (hgv0_nn ρ hρ))
      have h3 := Real.exp_pos (-cxGv cxEps ρ)
      have h4 := Real.exp_pos (-cxGv 0 ρ)
      rw [abs_le]; constructor <;> linarith
  have hv_split :
      (∫ ρ in (0 : ℝ)..cxR1, (Real.exp (-cxGv cxEps ρ) - Real.exp (-cxGv 0 ρ))) +
        (∫ ρ in cxR1..cxRs, (Real.exp (-cxGv cxEps ρ) - Real.exp (-cxGv 0 ρ))) =
        ∫ ρ in (0 : ℝ)..cxRs, (Real.exp (-cxGv cxEps ρ) - Real.exp (-cxGv 0 ρ)) :=
    intervalIntegral.integral_add_adjacent_intervals
      (hv_int_diff.mono_set (by
        rw [uIcc_of_le cxRs_pos.le, uIcc_of_le cxR1_pos.le]
        exact Icc_subset_Icc_right cxR1_le_rs))
      (hv_int_diff.mono_set (by
        rw [uIcc_of_le cxRs_pos.le, uIcc_of_le cxR1_le_rs]
        exact Icc_subset_Icc_left cxR1_pos.le))
  have hv_tail_0 : ∫ ρ in cxR1..cxRs, (Real.exp (-cxGv cxEps ρ) - Real.exp (-cxGv 0 ρ)) = 0 := by
    rw [intervalIntegral.integral_of_le cxR1_le_rs]
    refine setIntegral_eq_zero_of_forall_eq_zero fun ρ hρ ↦ ?_
    have hnot : ¬ ρ ≤ cxR1 := not_le.mpr hρ.1
    simp [cxGv, hnot]
  have hv_head_le : ∫ ρ in (0 : ℝ)..cxR1, (Real.exp (-cxGv cxEps ρ) - Real.exp (-cxGv 0 ρ)) ≤
      cxEps * ((1002 / 1000 : ℝ) * cxR1 ^ 2) := by
    have hlin_int : ∫ ρ in (0 : ℝ)..cxR1, cxEps * ((1002 / 1000 : ℝ) * (2 * ρ)) =
        cxEps * ((1002 / 1000 : ℝ) * cxR1 ^ 2) := by
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul, integral_id]
      ring
    have hlin_ii : IntervalIntegrable (fun ρ : ℝ ↦ cxEps * ((1002 / 1000 : ℝ) * (2 * ρ)))
        volume 0 cxR1 :=
      ((continuous_id.const_mul (2 : ℝ)).const_mul (1002 / 1000 : ℝ)).const_mul cxEps
        |>.intervalIntegrable 0 cxR1
    have hmono := intervalIntegral.integral_mono_on cxR1_pos.le
      (hv_int_diff.mono_set (by
        rw [uIcc_of_le cxRs_pos.le, uIcc_of_le cxR1_pos.le]
        exact Icc_subset_Icc_right cxR1_le_rs))
      hlin_ii fun ρ hρ ↦ ?_
    · exact hmono.trans_eq hlin_int
    · have hV1_le : vertChordIntensity cxA cxB cxH cxR1 cxGamma 1 ρ ≤ 2 * ρ := by
        rw [vertChordIntensity_def]
        have hv_le : vertChordHalfLength cxR1 cxGamma ρ ≤ ρ := by
          rw [vertChordHalfLength_def, cx_tan_gamma_div_two, mul_one]; exact min_le_right _ _
        have hv_nn : 0 ≤ vertChordHalfLength cxR1 cxGamma ρ := by
          rw [vertChordHalfLength_def, cx_tan_gamma_div_two, mul_one]
          exact le_min (Real.sqrt_nonneg _) hρ.1
        calc ∫ y in (-vertChordHalfLength cxR1 cxGamma ρ)..(vertChordHalfLength cxR1 cxGamma ρ),
              1 * losProb cxA cxB (√(ρ ^ 2 + y ^ 2)) cxH
            ≤ ∫ _ in (-vertChordHalfLength cxR1 cxGamma ρ)..(vertChordHalfLength cxR1 cxGamma ρ),
                (1 : ℝ) := by
              refine intervalIntegral.integral_mono_on (by linarith) ?_
                (intervalIntegrable_const (c := (1 : ℝ))) fun y _ ↦ ?_
              · have hswap : (fun y : ℝ ↦ 1 * losProb cxA cxB (√(ρ ^ 2 + y ^ 2)) cxH) =
                    fun y ↦ 1 * losProb cxA cxB (√(y ^ 2 + ρ ^ 2)) cxH := by
                  ext y; simp only [add_comm]
                rw [hswap]
                exact intervalIntegrable_lamV_mul_losProb cx_ha0 cxB cxH 1 ρ _ _
              · rw [one_mul]; exact losProb_le_one cx_ha0 cxB _ cxH
          _ = 2 * vertChordHalfLength cxR1 cxGamma ρ := by
              rw [intervalIntegral.integral_const, smul_eq_mul]; ring
          _ ≤ 2 * ρ := by linarith
      have hV1_nn := vertChordIntensity_nonneg cx_ha0 cxB cxH cxR1 cxGamma_pos cxGamma_lt_pi
        hρ.1 zero_le_one
      have hd_le : cxEps * vertChordIntensity cxA cxB cxH cxR1 cxGamma 1 ρ ≤ 1 / 1000 := by
        calc cxEps * vertChordIntensity cxA cxB cxH cxR1 cxGamma 1 ρ
            ≤ (1 / 1000000) * (2 * cxR1) :=
              mul_le_mul cxEps_le (hV1_le.trans (by linarith [hρ.2])) hV1_nn (by norm_num)
          _ ≤ 1 / 1000 := by dsimp [cxR1]; norm_num
      have hexp0_le : Real.exp (-cxGv 0 ρ) ≤ 1 := Real.exp_le_one_iff.mpr
        (neg_nonpos.mpr (hgv0_nn ρ ⟨hρ.1, hρ.2.trans cxR1_le_rs⟩))
      have heq_fac : Real.exp (-cxGv cxEps ρ) - Real.exp (-cxGv 0 ρ) =
          Real.exp (-cxGv 0 ρ) *
            (Real.exp (cxEps * vertChordIntensity cxA cxB cxH cxR1 cxGamma 1 ρ) - 1) := by
        dsimp [cxGv]
        simp only [hρ.2, ↓reduceIte, zero_mul, sub_zero]
        rw [show -(cxC * vertChordIntensity cxA cxB cxH cxRs cxGamma 1 ρ -
              cxEps * vertChordIntensity cxA cxB cxH cxR1 cxGamma 1 ρ) =
            -(cxC * vertChordIntensity cxA cxB cxH cxRs cxGamma 1 ρ) +
              cxEps * vertChordIntensity cxA cxB cxH cxR1 cxGamma 1 ρ by ring, Real.exp_add]
        ring
      rw [heq_fac]
      have hstep := cx_exp_diff_le (mul_nonneg cxEps_pos.le hV1_nn) hd_le
      calc Real.exp (-cxGv 0 ρ) *
            (Real.exp (cxEps * vertChordIntensity cxA cxB cxH cxR1 cxGamma 1 ρ) - 1)
          ≤ 1 * ((cxEps * (2 * ρ)) * (1002 / 1000 : ℝ)) := by
            refine mul_le_mul hexp0_le ?_
              (sub_nonneg.mpr (Real.one_le_exp (mul_nonneg cxEps_pos.le hV1_nn))) zero_le_one
            exact hstep.trans (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hV1_le cxEps_pos.le) (by norm_num))
        _ = cxEps * ((1002 / 1000 : ℝ) * (2 * ρ)) := by ring
  linarith

private lemma cx_gu_le_f0 :
    (cxLamL : ℝ) *
        (2 * (∫ ρ in (0 : ℝ)..(cxRs * Real.sin (cxGamma / 2)), (Real.exp (-cxGh cxEps ρ) - 1)) +
          ∫ ρ in (0 : ℝ)..cxRs, (Real.exp (-cxGv cxEps ρ) - 1)) ≤
      sectorZeroCumulant cxA cxB cxH cxGamma (cxLamL : ℝ) (cxLamV : ℝ) cxRs + 6 / 1000 := by
  rw [sectorZeroCumulant_eq_integral]
  have hlamL : (cxLamL : ℝ) = 24 := by rw [cxLamL_def]; norm_num
  have hlamV : (cxLamV : ℝ) = 1 := by rw [cxLamV_def]; norm_num
  rw [hlamL, hlamV]
  have hlen : 0 ≤ cxRs * Real.sin (cxGamma / 2) := mul_nonneg cxRs_pos.le cxSin0
  have hghu_nn : ∀ ρ ∈ Icc 0 (cxRs * Real.sin (cxGamma / 2)), 0 ≤ cxGh cxEps ρ := fun ρ hρ ↦
    cxGh_nonneg cxEps_lt_cxC.le ρ ⟨by linarith [hρ.1, hρ.2], hρ.2⟩
  have hgvu_nn : ∀ ρ ∈ Icc 0 cxRs, 0 ≤ cxGv cxEps ρ := fun ρ hρ ↦
    cxGv_nonneg cxEps_lt_cxC.le ρ hρ
  have h12_bnd : Real.exp (-cxK) ≤ 1 / 160000 := by
    dsimp [cxK]
    have h := cx_exp_neg_nat_le 12
    push_cast at h
    exact h.trans (by norm_num)
  let H3 : ℝ → ℝ := fun ρ ↦ horizChordIntensity cxA cxB cxH cxRs cxGamma 1 ρ
  let V3 : ℝ → ℝ := fun ρ ↦ vertChordIntensity cxA cxB cxH cxRs cxGamma 1 ρ
  have hH3_meas : Measurable H3 := measurable_horizChordIntensity cxA cxB cxH cxRs cxGamma 1
  have hV3_meas : Measurable V3 := measurable_vertChordIntensity cxA cxB cxH cxRs cxGamma 1
  have hH3_nn : ∀ ρ ∈ Icc 0 (cxRs * Real.sin (cxGamma / 2)), 0 ≤ H3 ρ := fun ρ hρ ↦
    horizChordIntensity_nonneg cx_ha0 cxB cxH cxRs_pos.le cxGamma_pos cxGamma_lt_pi
      (abs_le.mpr ⟨by linarith [hρ.1, hρ.2], hρ.2⟩) zero_le_one
  have hV3_nn : ∀ ρ ∈ Icc 0 cxRs, 0 ≤ V3 ρ := fun ρ hρ ↦
    vertChordIntensity_nonneg cx_ha0 cxB cxH cxRs cxGamma_pos cxGamma_lt_pi hρ.1 zero_le_one
  have hh_diff :
      (∫ ρ in (0 : ℝ)..(cxRs * Real.sin (cxGamma / 2)), (Real.exp (-cxGh cxEps ρ) - 1)) -
        (∫ ρ in (0 : ℝ)..(cxRs * Real.sin (cxGamma / 2)), (Real.exp (-H3 ρ) - 1)) ≤
        3 * (3 * (1 / 160000 : ℝ) + cxR1 * (1 / 1000000 : ℝ)) := by
    have hiA : IntervalIntegrable (fun ρ ↦ Real.exp (-cxGh cxEps ρ) - 1) volume 0
        (cxRs * Real.sin (cxGamma / 2)) :=
      cx_intervalIntegrable_of_bounded (C := 2) hlen
        ((Real.continuous_exp.measurable.comp (cxGh_measurable cxEps).neg).sub measurable_const)
        fun ρ hρ ↦ by
          have h1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (hghu_nn ρ hρ))
          rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h1)]
          linarith [Real.exp_pos (-cxGh cxEps ρ)]
    have hiB : IntervalIntegrable (fun ρ ↦ Real.exp (-H3 ρ) - 1) volume 0
        (cxRs * Real.sin (cxGamma / 2)) :=
      cx_intervalIntegrable_of_bounded (C := 2) hlen
        ((Real.continuous_exp.measurable.comp hH3_meas.neg).sub measurable_const)
        fun ρ hρ ↦ by
          have h1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (hH3_nn ρ hρ))
          rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h1)]
          linarith [Real.exp_pos (-H3 ρ)]
    rw [← intervalIntegral.integral_sub hiA hiB]
    have hmono := intervalIntegral.integral_mono_on hlen (hiA.sub hiB)
      (intervalIntegrable_const (c := 3 * (1 / 160000 : ℝ) + cxR1 * (1 / 1000000 : ℝ)))
      fun ρ hρ ↦ ?_
    · have hconst : ∫ _ in (0 : ℝ)..(cxRs * Real.sin (cxGamma / 2)),
          (3 * (1 / 160000 : ℝ) + cxR1 * (1 / 1000000 : ℝ)) =
          (cxRs * Real.sin (cxGamma / 2)) *
            (3 * (1 / 160000 : ℝ) + cxR1 * (1 / 1000000 : ℝ)) := by
        rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero]
      have hlen3 : cxRs * Real.sin (cxGamma / 2) ≤ 3 := by
        have := Real.sin_le_one (cxGamma / 2)
        rw [cxRs_def]; nlinarith
      have hmul : (cxRs * Real.sin (cxGamma / 2)) *
          (3 * (1 / 160000 : ℝ) + cxR1 * (1 / 1000000 : ℝ)) ≤
          3 * (3 * (1 / 160000 : ℝ) + cxR1 * (1 / 1000000 : ℝ)) :=
        mul_le_mul_of_nonneg_right hlen3 (by dsimp [cxR1]; norm_num)
      linarith
    · have hH3_le : H3 ρ ≤ 3 := by
        have := horizChordIntensity_le cx_ha0 cxB cxH cxRs_pos.le cxGamma_pos cxGamma_lt_pi
          (abs_le.mpr ⟨by linarith [hρ.1, hρ.2], hρ.2⟩) zero_le_one
        dsimp [H3]; rw [cxRs_def] at this ⊢; linarith
      have hdiff_le : |cxGh cxEps ρ - H3 ρ| ≤ 3 * (1 / 160000 : ℝ) + cxR1 * (1 / 1000000 : ℝ) := by
        have htail_nn : 0 ≤ cxEps * (if |ρ| ≤ cxR1 * Real.sin (cxGamma / 2)
            then horizChordIntensity cxA cxB cxH cxR1 cxGamma 1 ρ else 0) := by
          refine mul_nonneg cxEps_pos.le ?_
          split_ifs with h1
          · exact horizChordIntensity_nonneg cx_ha0 cxB cxH cxR1_pos.le cxGamma_pos cxGamma_lt_pi
              h1 zero_le_one
          · exact le_rfl
        have heq_d : H3 ρ - cxGh cxEps ρ = Real.exp (-cxK) * H3 ρ +
            cxEps * (if |ρ| ≤ cxR1 * Real.sin (cxGamma / 2)
              then horizChordIntensity cxA cxB cxH cxR1 cxGamma 1 ρ else 0) := by
          dsimp [cxGh, H3, cxC]; ring
        have hnonpos : cxGh cxEps ρ - H3 ρ ≤ 0 := by
          linarith [heq_d, mul_nonneg (Real.exp_pos (-cxK)).le (hH3_nn ρ hρ), htail_nn]
        rw [abs_of_nonpos hnonpos, neg_sub, heq_d]
        have h1 : Real.exp (-cxK) * H3 ρ ≤ (1 / 160000 : ℝ) * 3 :=
          mul_le_mul h12_bnd hH3_le (hH3_nn ρ hρ) (by norm_num)
        have h2 : cxEps * (if |ρ| ≤ cxR1 * Real.sin (cxGamma / 2)
            then horizChordIntensity cxA cxB cxH cxR1 cxGamma 1 ρ else 0) ≤
            cxR1 * (1 / 1000000 : ℝ) := by
          split_ifs with h1'
          · have hH1_le : horizChordIntensity cxA cxB cxH cxR1 cxGamma 1 ρ ≤ cxR1 := by
              simpa using horizChordIntensity_le cx_ha0 cxB cxH cxR1_pos.le cxGamma_pos
                cxGamma_lt_pi h1' zero_le_one
            have hH1_nn := horizChordIntensity_nonneg cx_ha0 cxB cxH cxR1_pos.le cxGamma_pos
              cxGamma_lt_pi h1' zero_le_one
            linarith [mul_le_mul cxEps_le hH1_le hH1_nn (by norm_num)]
          · rw [mul_zero]; exact mul_nonneg cxR1_pos.le (by norm_num)
        linarith
      have hlip := cx_exp_lip (cxGh cxEps ρ) (H3 ρ) (hghu_nn ρ hρ) (hH3_nn ρ hρ)
      have hsub : (Real.exp (-cxGh cxEps ρ) - 1) - (Real.exp (-H3 ρ) - 1) ≤
          |Real.exp (-cxGh cxEps ρ) - Real.exp (-H3 ρ)| := by
        linarith [le_abs_self (Real.exp (-cxGh cxEps ρ) - Real.exp (-H3 ρ))]
      exact hsub.trans (hlip.trans hdiff_le)
  have hv_diff :
      (∫ ρ in (0 : ℝ)..cxRs, (Real.exp (-cxGv cxEps ρ) - 1)) -
        (∫ ρ in (0 : ℝ)..cxRs, (Real.exp (-V3 ρ) - 1)) ≤
        3 * (6 * (1 / 160000 : ℝ) + (2 * cxR1) * (1 / 1000000 : ℝ)) := by
    have hiA : IntervalIntegrable (fun ρ ↦ Real.exp (-cxGv cxEps ρ) - 1) volume 0 cxRs :=
      cx_intervalIntegrable_of_bounded (C := 2) cxRs_pos.le
        ((Real.continuous_exp.measurable.comp (cxGv_measurable cxEps).neg).sub measurable_const)
        fun ρ hρ ↦ by
          have h1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (hgvu_nn ρ hρ))
          rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h1)]
          linarith [Real.exp_pos (-cxGv cxEps ρ)]
    have hiB : IntervalIntegrable (fun ρ ↦ Real.exp (-V3 ρ) - 1) volume 0 cxRs :=
      cx_intervalIntegrable_of_bounded (C := 2) cxRs_pos.le
        ((Real.continuous_exp.measurable.comp hV3_meas.neg).sub measurable_const)
        fun ρ hρ ↦ by
          have h1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (hV3_nn ρ hρ))
          rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h1)]
          linarith [Real.exp_pos (-V3 ρ)]
    rw [← intervalIntegral.integral_sub hiA hiB]
    have hmono := intervalIntegral.integral_mono_on cxRs_pos.le (hiA.sub hiB)
      (intervalIntegrable_const (c := 6 * (1 / 160000 : ℝ) + (2 * cxR1) * (1 / 1000000 : ℝ)))
      fun ρ hρ ↦ ?_
    · have hconst : ∫ _ in (0 : ℝ)..cxRs,
          (6 * (1 / 160000 : ℝ) + (2 * cxR1) * (1 / 1000000 : ℝ)) =
          3 * (6 * (1 / 160000 : ℝ) + (2 * cxR1) * (1 / 1000000 : ℝ)) := by
        rw [intervalIntegral.integral_const, smul_eq_mul, cxRs_def]; ring
      linarith
    · have hV3_le : V3 ρ ≤ 6 := by
        have := vertChordIntensity_le cx_ha0 cxB cxH cxRs_pos.le cxGamma_pos cxGamma_lt_pi
          hρ.1 zero_le_one
        dsimp [V3]; rw [cxRs_def] at this ⊢; linarith
      have hdiff_le : |cxGv cxEps ρ - V3 ρ| ≤
          6 * (1 / 160000 : ℝ) + (2 * cxR1) * (1 / 1000000 : ℝ) := by
        have heq_d : V3 ρ - cxGv cxEps ρ = Real.exp (-cxK) * V3 ρ +
            cxEps * (if ρ ≤ cxR1 then vertChordIntensity cxA cxB cxH cxR1 cxGamma 1 ρ else 0) := by
          dsimp [cxGv, V3, cxC]; ring
        have htail_nn : 0 ≤ cxEps * (if ρ ≤ cxR1
            then vertChordIntensity cxA cxB cxH cxR1 cxGamma 1 ρ else 0) := by
          refine mul_nonneg cxEps_pos.le ?_
          split_ifs with h1
          · exact vertChordIntensity_nonneg cx_ha0 cxB cxH cxR1 cxGamma_pos cxGamma_lt_pi
              hρ.1 zero_le_one
          · exact le_rfl
        have hnonpos : cxGv cxEps ρ - V3 ρ ≤ 0 := by
          linarith [heq_d, mul_nonneg (Real.exp_pos (-cxK)).le (hV3_nn ρ hρ), htail_nn]
        rw [abs_of_nonpos hnonpos, neg_sub, heq_d]
        have h1 : Real.exp (-cxK) * V3 ρ ≤ (1 / 160000 : ℝ) * 6 :=
          mul_le_mul h12_bnd hV3_le (hV3_nn ρ hρ) (by norm_num)
        have h2 : cxEps * (if ρ ≤ cxR1
            then vertChordIntensity cxA cxB cxH cxR1 cxGamma 1 ρ else 0) ≤
            (2 * cxR1) * (1 / 1000000 : ℝ) := by
          split_ifs with h1'
          · have hV1_le : vertChordIntensity cxA cxB cxH cxR1 cxGamma 1 ρ ≤ 2 * cxR1 := by
              simpa using vertChordIntensity_le cx_ha0 cxB cxH cxR1_pos.le cxGamma_pos
                cxGamma_lt_pi hρ.1 zero_le_one
            have hV1_nn := vertChordIntensity_nonneg cx_ha0 cxB cxH cxR1 cxGamma_pos cxGamma_lt_pi
              hρ.1 zero_le_one
            linarith [mul_le_mul cxEps_le hV1_le hV1_nn (by norm_num)]
          · rw [mul_zero]; exact mul_nonneg (by linarith [cxR1_pos]) (by norm_num)
        linarith
      have hlip := cx_exp_lip (cxGv cxEps ρ) (V3 ρ) (hgvu_nn ρ hρ) (hV3_nn ρ hρ)
      have hsub : (Real.exp (-cxGv cxEps ρ) - 1) - (Real.exp (-V3 ρ) - 1) ≤
          |Real.exp (-cxGv cxEps ρ) - Real.exp (-V3 ρ)| := by
        linarith [le_abs_self (Real.exp (-cxGv cxEps ρ) - Real.exp (-V3 ρ))]
      exact hsub.trans (hlip.trans hdiff_le)
  have hnum : 24 * (2 * (3 * (3 * (1 / 160000 : ℝ) + cxR1 * (1 / 1000000 : ℝ))) +
      3 * (6 * (1 / 160000 : ℝ) + (2 * cxR1) * (1 / 1000000 : ℝ))) ≤ 6 / 1000 := by
    dsimp [cxR1]; norm_num
  change _ ≤ 24 * (2 * (∫ ρ in (0 : ℝ)..(cxRs * Real.sin (cxGamma / 2)),
      (Real.exp (-H3 ρ) - 1)) + ∫ ρ in (0 : ℝ)..cxRs, (Real.exp (-V3 ρ) - 1)) + 6 / 1000
  dsimp [H3, V3]
  linarith

/-- Conditional probability upper bound for $L = 1 \wedge R_1 \le 9 / 20$ at
$r_{\mathrm{s}} = 3$ in terms of $p_1(3)$. -/
lemma cx_prob_L_eq_1_R1_le_r1 {Ωveh : Type*} [MeasurableSpace Ωveh] {Pveh : Measure Ωveh}
    [IsProbabilityMeasure Pveh] {Φh Φv : Ωveh → Measure ℝ} {Ψth : Ωveh → Measure (ℝ × ℝ)}
    (hind : IndepFun Φh Φv Pveh)
    (hΦh : TauCeti.Probability.IsPoissonRandomMeasure Pveh Φh ((cxLamL : ℝ≥0∞) • volume))
    (hΦv : TauCeti.Probability.IsPoissonRandomMeasure Pveh Φv ((cxLamL : ℝ≥0∞) • volume))
    (hCox : IsCoxProcess Pveh Ψth fun ω ↦ mplpLosIntensity cxA cxB cxH cxLamV (Φh ω) (Φv ω)) :
    Pveh.real {ω | ⌊(Ψth ω (cartesianSectorRegion cxRs cxGamma)).toNNReal⌋₊ = 1 ∧
        nthNearestDetectableDist (Ψth ω) cxGamma 1 ≤ ENNReal.ofReal (9 / 20)} ≤
      (39 / 100 : ℝ) * sectorLoadPMF cxA cxB cxH cxGamma (cxLamL : ℝ) (cxLamV : ℝ) 1 cxRs := by
  let f1 : ℝ × ℝ → ℝ≥0∞ :=
    cxS1.indicator (fun _ ↦ ENNReal.ofReal (cxK - cxU)) +
      (cxS3 \ cxS1).indicator (fun _ ↦ ENNReal.ofReal cxK)
  let f2 : ℝ × ℝ → ℝ≥0∞ := cxS3.indicator (fun _ ↦ ENNReal.ofReal cxK)
  have hf1_meas : Measurable f1 :=
    (measurable_const.indicator cxS1_meas).add
      (measurable_const.indicator (cxS3_meas.diff cxS1_meas))
  have hf2_meas : Measurable f2 := measurable_const.indicator cxS3_meas
  have hf1_le_f2 : ∀ z, f1 z ≤ f2 z := by
    intro z
    by_cases hz1 : z ∈ cxS1
    · have hz3 : z ∈ cxS3 := cxS1_sub_S3 hz1
      simp only [f1, f2, Pi.add_apply, indicator_of_mem hz1, indicator_of_mem hz3,
        show z ∉ cxS3 \ cxS1 from fun h ↦ h.2 hz1, indicator_of_notMem, not_false_eq_true,
        add_zero]
      exact ENNReal.ofReal_le_ofReal (by dsimp [cxK, cxU]; norm_num)
    · by_cases hz3 : z ∈ cxS3
      · have hz31 : z ∈ cxS3 \ cxS1 := ⟨hz3, hz1⟩
        simp only [f1, f2, Pi.add_apply, indicator_of_notMem hz1, zero_add,
          indicator_of_mem hz31, indicator_of_mem hz3, le_rfl]
      · simp [f1, f2, hz1, hz3]
  have hΨ_meas : Measurable Ψth := (isCoxProcess_iff.mp hCox).2.1
  have hf1_int_meas :
      Measurable fun ω ↦ (ENNReal.expNeg (∫⁻ z, f1 z ∂Ψth ω) : ℝ≥0∞).toReal :=
    ENNReal.measurable_toReal.comp
      ((Measure.measurable_expNeg_lintegral (N := Ψth) hΨ_meas hf1_meas))
  have hf2_int_meas :
      Measurable fun ω ↦ (ENNReal.expNeg (∫⁻ z, f2 z ∂Ψth ω) : ℝ≥0∞).toReal :=
    ENNReal.measurable_toReal.comp
      ((Measure.measurable_expNeg_lintegral (N := Ψth) hΨ_meas hf2_meas))
  have h_diff_nn : ∀ ω,
      0 ≤ (ENNReal.expNeg (∫⁻ z, f1 z ∂Ψth ω) : ℝ≥0∞).toReal -
        (ENNReal.expNeg (∫⁻ z, f2 z ∂Ψth ω) : ℝ≥0∞).toReal := by
    intro ω
    have hmono : ∫⁻ z, f1 z ∂Ψth ω ≤ ∫⁻ z, f2 z ∂Ψth ω := lintegral_mono hf1_le_f2
    have hle : (ENNReal.expNeg (∫⁻ z, f2 z ∂Ψth ω) : ℝ≥0∞) ≤
        ENNReal.expNeg (∫⁻ z, f1 z ∂Ψth ω) :=
      ENNReal.coe_le_coe.mpr (ENNReal.antitone_expNeg hmono)
    exact sub_nonneg.mpr (ENNReal.toReal_mono (by simp) hle)
  have hae_r1 := hCox.ae_exists_eq_natCast (measurableSet_cartesianSectorRegion (cxR1 + 1) cxGamma)
    (ae_mplpLosIntensity_cartesianSectorRegion_lt_top cx_ha0
      (by linarith [cxR1_pos] : 0 ≤ cxR1 + 1) cxGamma_pos cxGamma_lt_pi hΦh hΦv)
  have hae_S1 := hCox.ae_exists_eq_natCast cxS1_meas
    (ae_mplpLosIntensity_cartesianSectorRegion_lt_top cx_ha0 cxR1_pos.le cxGamma_pos cxGamma_lt_pi
      hΦh hΦv)
  have hae_S3 := hCox.ae_exists_eq_natCast cxS3_meas
    (ae_mplpLosIntensity_cartesianSectorRegion_lt_top cx_ha0 cxRs_pos.le cxGamma_pos cxGamma_lt_pi
      hΦh hΦv)
  let E : Set Ωveh := {ω | ⌊(Ψth ω cxS3).toNNReal⌋₊ = 1 ∧
      nthNearestDetectableDist (Ψth ω) cxGamma 1 ≤ ENNReal.ofReal cxR1}
  have hS3_m : MeasurableSet E := by
    have hm1 : Measurable fun ω ↦ ⌊(Ψth ω cxS3).toNNReal⌋₊ :=
      Nat.measurable_floor.comp
        (((Measure.measurable_coe cxS3_meas).comp hΨ_meas).ennreal_toNNReal)
    have hm2 : Measurable fun ω ↦ nthNearestDetectableDist (Ψth ω) cxGamma 1 :=
      (measurable_nthNearestDetectableDist cxGamma 1).comp hΨ_meas
    exact (hm1 (measurableSet_singleton 1)).inter (measurableSet_le hm2 measurable_const)
  have hae_lb : (E.indicator (fun _ ↦ cxEps) : Ωveh → ℝ) ≤ᵐ[Pveh]
      fun ω ↦ (ENNReal.expNeg (∫⁻ z, f1 z ∂Ψth ω) : ℝ≥0∞).toReal -
        (ENNReal.expNeg (∫⁻ z, f2 z ∂Ψth ω) : ℝ≥0∞).toReal := by
    filter_upwards [hae_r1, hae_S1, hae_S3] with ω ⟨m1, hm1⟩ ⟨n1, hn1⟩ ⟨n3, hn3⟩
    by_cases hω : ω ∈ E
    · rw [indicator_of_mem hω]
      have hS3_1 : Ψth ω cxS3 = 1 := by
        have hfl := hω.1; rw [hn3] at hfl
        have hn3_eq : n3 = 1 := by simpa using hfl
        rw [hn3, hn3_eq, Nat.cast_one]
      have hS1_ge1 : (1 : ℝ≥0∞) ≤ Ψth ω cxS1 := by
        have hlt_top : Ψth ω (cartesianSectorRegion (cxR1 + 1) cxGamma) < ∞ :=
          hm1 ▸ ENNReal.natCast_lt_top m1
        change (1 : ℝ≥0∞) ≤ Ψth ω (cartesianSectorRegion cxR1 cxGamma)
        simpa using (nthNearestDetectableDist_le_ofReal_iff cxR1_pos.le hlt_top).mp hω.2
      have hS1_le1 : Ψth ω cxS1 ≤ 1 := hS3_1 ▸ measure_mono cxS1_sub_S3
      have hS1_1 : Ψth ω cxS1 = 1 := le_antisymm hS1_le1 hS1_ge1
      have hdiff_0 : Ψth ω (cxS3 \ cxS1) = 0 := by
        rw [measure_sdiff cxS1_sub_S3 cxS1_meas.nullMeasurableSet
          (by rw [hS1_1]; exact ENNReal.one_ne_top), hS3_1, hS1_1, tsub_self]
      have hint_f1 : ∫⁻ z, f1 z ∂Ψth ω = ENNReal.ofReal (cxK - cxU) := by
        simp only [f1, Pi.add_apply]
        rw [lintegral_add_left (measurable_const.indicator cxS1_meas),
          lintegral_indicator cxS1_meas, lintegral_const,
          lintegral_indicator (cxS3_meas.diff cxS1_meas), lintegral_const,
          Measure.restrict_apply_univ, Measure.restrict_apply_univ,
          hS1_1, hdiff_0, mul_one, mul_zero, add_zero]
      have hint_f2 : ∫⁻ z, f2 z ∂Ψth ω = ENNReal.ofReal cxK := by
        simp only [f2]
        rw [lintegral_indicator cxS3_meas, lintegral_const, Measure.restrict_apply_univ,
          hS3_1, mul_one]
      rw [hint_f1, hint_f2, coe_expNeg_ofReal' (by dsimp [cxK, cxU]; norm_num),
        coe_expNeg_ofReal' (by dsimp [cxK]; norm_num),
        ENNReal.toReal_ofReal (Real.exp_pos _).le, ENNReal.toReal_ofReal (Real.exp_pos _).le]
      have heq : Real.exp (-(cxK - cxU)) - Real.exp (-cxK) = cxEps := by
        dsimp [cxEps]; rw [show -(cxK - cxU) = -cxK + cxU by ring, Real.exp_add]; ring
      exact le_of_eq heq.symm
    · rw [indicator_of_notMem hω]
      exact h_diff_nn ω
  have hf1_eq : f1 = cxS1.indicator (fun _ ↦ ENNReal.ofReal (-(Real.log (1 - (cxC - cxEps))))) +
      (cxS3 \ cxS1).indicator (fun _ ↦ ENNReal.ofReal cxK) := by
    have hlog : -(Real.log (1 - (cxC - cxEps))) = cxK - cxU := by
      have heq : 1 - (cxC - cxEps) = Real.exp (-(cxK - cxU)) := by
        dsimp [cxC, cxEps]; rw [show -(cxK - cxU) = -cxK + cxU by ring, Real.exp_add]; ring
      rw [heq, Real.log_exp, neg_neg]
    simp only [f1, hlog]
  have hf2_eq : f2 = cxS1.indicator (fun _ ↦ ENNReal.ofReal (-(Real.log (1 - (cxC - 0))))) +
      (cxS3 \ cxS1).indicator (fun _ ↦ ENNReal.ofReal cxK) := by
    have hlog : -(Real.log (1 - (cxC - 0))) = cxK := by
      dsimp [cxC]; ring_nf; rw [Real.log_exp, neg_neg]
    ext z
    simp only [Pi.add_apply, f2, hlog]
    by_cases hz1 : z ∈ cxS1
    · have hz3 : z ∈ cxS3 := cxS1_sub_S3 hz1
      simp [hz1, hz3]
    · by_cases hz3 : z ∈ cxS3 <;> simp [hz1, hz3]
  let Gu : ℝ := (cxLamL : ℝ) *
      (2 * (∫ ρ in (0 : ℝ)..(cxRs * Real.sin (cxGamma / 2)), (Real.exp (-cxGh cxEps ρ) - 1)) +
        ∫ ρ in (0 : ℝ)..cxRs, (Real.exp (-cxGv cxEps ρ) - 1))
  let G0 : ℝ := (cxLamL : ℝ) *
      (2 * (∫ ρ in (0 : ℝ)..(cxRs * Real.sin (cxGamma / 2)), (Real.exp (-cxGh 0 ρ) - 1)) +
        ∫ ρ in (0 : ℝ)..cxRs, (Real.exp (-cxGv 0 ρ) - 1))
  have hE1 : (∫⁻ ω, (ENNReal.expNeg (∫⁻ z, f1 z ∂Ψth ω) : ℝ≥0∞) ∂Pveh).toReal = Real.exp Gu := by
    rw [hf1_eq]
    refine cx_cox_laplace_eval hind hΦh hΦv hCox cxEps cxEps_pos.le cxEps_lt_cxC.le
      ?_ ?_ ?_ (hf1_eq ▸ hf1_meas)
    · intro z hz1
      have h1_val : (cxS1.indicator (fun _ ↦ ENNReal.ofReal (-(Real.log (1 - (cxC - cxEps))))) +
          (cxS3 \ cxS1).indicator (fun _ ↦ ENNReal.ofReal cxK)) z =
          ENNReal.ofReal (cxK - cxU) := by
        have : -(Real.log (1 - (cxC - cxEps))) = cxK - cxU := by
          have heq : 1 - (cxC - cxEps) = Real.exp (-(cxK - cxU)) := by
            dsimp [cxC, cxEps]; rw [show -(cxK - cxU) = -cxK + cxU by ring, Real.exp_add]; ring
          rw [heq, Real.log_exp, neg_neg]
        simp [hz1, show z ∉ cxS3 \ cxS1 from fun h ↦ h.2 hz1, this]
      rw [h1_val, coe_expNeg_ofReal' (by dsimp [cxK, cxU]; norm_num), ← ENNReal.ofReal_one,
        ← ENNReal.ofReal_sub _ (Real.exp_pos _).le]
      congr 1; dsimp [cxC, cxEps]; rw [show -(cxK - cxU) = -cxK + cxU by ring, Real.exp_add]; ring
    · intro z ⟨hz3, hz1⟩
      have h1_val : (cxS1.indicator (fun _ ↦ ENNReal.ofReal (-(Real.log (1 - (cxC - cxEps))))) +
          (cxS3 \ cxS1).indicator (fun _ ↦ ENNReal.ofReal cxK)) z = ENNReal.ofReal cxK := by
        simp [hz1, hz3]
      rw [h1_val, coe_expNeg_ofReal' (by dsimp [cxK]; norm_num), ← ENNReal.ofReal_one,
        ← ENNReal.ofReal_sub _ (Real.exp_pos _).le]
      dsimp [cxC]
    · intro z hz3
      have hz1 : z ∉ cxS1 := fun h ↦ hz3 (cxS1_sub_S3 h)
      simp [hz1, hz3, ENNReal.expNeg_zero]
  have hE2 : (∫⁻ ω, (ENNReal.expNeg (∫⁻ z, f2 z ∂Ψth ω) : ℝ≥0∞) ∂Pveh).toReal = Real.exp G0 := by
    rw [hf2_eq]
    refine cx_cox_laplace_eval hind hΦh hΦv hCox 0 le_rfl cxC_pos.le ?_ ?_ ?_ (hf2_eq ▸ hf2_meas)
    · intro z hz1
      have h1_val : (cxS1.indicator (fun _ ↦ ENNReal.ofReal (-(Real.log (1 - (cxC - 0))))) +
          (cxS3 \ cxS1).indicator (fun _ ↦ ENNReal.ofReal cxK)) z = ENNReal.ofReal cxK := by
        have hk : -(Real.log (1 - (cxC - 0))) = cxK := by
          dsimp [cxC]; ring_nf; rw [Real.log_exp, neg_neg]
        simp only [sub_zero, Pi.add_apply, indicator_of_mem hz1] at *
        have hnot : z ∉ cxS3 \ cxS1 := fun h ↦ h.2 hz1
        simp [hnot, hk]
      rw [h1_val, coe_expNeg_ofReal' (by dsimp [cxK]; norm_num), ← ENNReal.ofReal_one,
        ← ENNReal.ofReal_sub _ (Real.exp_pos _).le]
      congr 1; dsimp [cxC]; ring
    · intro z ⟨hz3, hz1⟩
      have h1_val : (cxS1.indicator (fun _ ↦ ENNReal.ofReal (-(Real.log (1 - (cxC - 0))))) +
          (cxS3 \ cxS1).indicator (fun _ ↦ ENNReal.ofReal cxK)) z = ENNReal.ofReal cxK := by
        simp [hz1, hz3]
      rw [h1_val, coe_expNeg_ofReal' (by dsimp [cxK]; norm_num), ← ENNReal.ofReal_one,
        ← ENNReal.ofReal_sub _ (Real.exp_pos _).le]
      dsimp [cxC]
    · intro z hz3
      have hz1 : z ∉ cxS1 := fun h ↦ hz3 (cxS1_sub_S3 h)
      simp [hz1, hz3, ENNReal.expNeg_zero]
  have hE1_real :
      ∫ ω, (ENNReal.expNeg (∫⁻ z, f1 z ∂Ψth ω) : ℝ≥0∞).toReal ∂Pveh = Real.exp Gu := by
    have hbnd1 : ∀ ω, 0 ≤ (ENNReal.expNeg (∫⁻ z, f1 z ∂Ψth ω) : ℝ≥0∞).toReal := fun ω ↦
      ENNReal.toReal_nonneg
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hbnd1) hf1_int_meas.aestronglyMeasurable,
      ← hE1]
    congr 1
    exact lintegral_congr fun ω ↦
      ENNReal.ofReal_toReal (by simp : (ENNReal.expNeg (∫⁻ z, f1 z ∂Ψth ω) : ℝ≥0∞) ≠ ⊤)
  have hE2_real :
      ∫ ω, (ENNReal.expNeg (∫⁻ z, f2 z ∂Ψth ω) : ℝ≥0∞).toReal ∂Pveh = Real.exp G0 := by
    have hbnd2 : ∀ ω, 0 ≤ (ENNReal.expNeg (∫⁻ z, f2 z ∂Ψth ω) : ℝ≥0∞).toReal := fun ω ↦
      ENNReal.toReal_nonneg
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hbnd2) hf2_int_meas.aestronglyMeasurable,
      ← hE2]
    congr 1
    exact lintegral_congr fun ω ↦
      ENNReal.ofReal_toReal (by simp : (ENNReal.expNeg (∫⁻ z, f2 z ∂Ψth ω) : ℝ≥0∞) ≠ ⊤)
  have hint1 : Integrable (fun ω ↦ (ENNReal.expNeg (∫⁻ z, f1 z ∂Ψth ω) : ℝ≥0∞).toReal) Pveh :=
    (integrable_const (1 : ℝ)).mono' hf1_int_meas.aestronglyMeasurable
      (ae_of_all _ fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
        exact (ENNReal.toReal_mono ENNReal.one_ne_top
          (ENNReal.coe_le_coe.mpr (ENNReal.expNeg_le_one _))).trans (by simp))
  have hint2 : Integrable (fun ω ↦ (ENNReal.expNeg (∫⁻ z, f2 z ∂Ψth ω) : ℝ≥0∞).toReal) Pveh :=
    (integrable_const (1 : ℝ)).mono' hf2_int_meas.aestronglyMeasurable
      (ae_of_all _ fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
        exact (ENNReal.toReal_mono ENNReal.one_ne_top
          (ENNReal.coe_le_coe.mpr (ENNReal.expNeg_le_one _))).trans (by simp))
  have hP_eps_le : cxEps * Pveh.real E ≤ Real.exp Gu - Real.exp G0 := by
    have hint_E : Integrable (E.indicator (fun _ ↦ cxEps)) Pveh :=
      (integrableOn_const (hs := measure_ne_top Pveh E)).integrable_indicator hS3_m
    have hmono := integral_mono_ae hint_E (hint1.sub hint2) hae_lb
    simp only [Pi.sub_apply] at hmono
    rw [integral_indicator hS3_m, setIntegral_const, smul_eq_mul, mul_comm,
      integral_sub hint1 hint2, hE1_real, hE2_real] at hmono
    exact hmono
  have hGu_sub_G0 : Gu - G0 ≤ cxEps * (581 / 100 : ℝ) := by
    have hlamL : (cxLamL : ℝ) = 24 := by rw [cxLamL_def]; norm_num
    have hh := cx_horiz_diff_le
    have hv := cx_vert_diff_le
    have hnum : 24 * (2 * ((1002 / 1000 : ℝ) * (cxR1 * (71 / 100 : ℝ)) * cxR1 *
        (1000 / 2718 : ℝ) ^ 2) + ((1002 / 1000 : ℝ) * cxR1 ^ 2)) ≤ 581 / 100 := by
      dsimp [cxR1]; norm_num
    dsimp [Gu, G0]
    rw [hlamL]
    nlinarith [cxEps_pos.le]
  have hG0_le_Gu : G0 ≤ Gu := by
    have hE_le : Real.exp G0 ≤ Real.exp Gu := by
      rw [← hE1_real, ← hE2_real]
      exact integral_mono hint2 hint1 fun ω ↦ by linarith [h_diff_nn ω]
    exact Real.exp_le_exp.mp hE_le
  have hGu_le_f0 :
      Gu ≤ sectorZeroCumulant cxA cxB cxH cxGamma (cxLamL : ℝ) (cxLamV : ℝ) cxRs + 6 / 1000 :=
    cx_gu_le_f0
  have hexp_mv : Real.exp Gu - Real.exp G0 ≤ Real.exp Gu * (Gu - G0) := by
    have h1 := Real.add_one_le_exp (-(Gu - G0))
    have heq : Real.exp G0 = Real.exp Gu * Real.exp (-(Gu - G0)) := by
      rw [← Real.exp_add]; congr 1; ring
    have hsub : Real.exp Gu - Real.exp G0 = Real.exp Gu * (1 - Real.exp (-(Gu - G0))) := by
      rw [heq]; ring
    rw [hsub]
    exact mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos _).le
  have hexp_Gu_le : Real.exp Gu ≤ Real.exp
      (sectorZeroCumulant cxA cxB cxH cxGamma (cxLamL : ℝ) (cxLamV : ℝ) cxRs) *
      (1007 / 1000) := by
    have h6 : Real.exp (6 / 1000 : ℝ) ≤ 1007 / 1000 := by
      have h := Real.add_one_le_exp (-(6 / 1000 : ℝ))
      rw [Real.exp_neg] at h
      have hmul : (994 / 1000 : ℝ) * Real.exp (6 / 1000 : ℝ) ≤ 1 := by
        calc (994 / 1000 : ℝ) * Real.exp (6 / 1000 : ℝ)
            ≤ (Real.exp (6 / 1000 : ℝ))⁻¹ * Real.exp (6 / 1000 : ℝ) :=
              mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
          _ = 1 := inv_mul_cancel₀ (Real.exp_pos _).ne'
      linarith
    calc Real.exp Gu ≤ Real.exp (sectorZeroCumulant cxA cxB cxH cxGamma (cxLamL : ℝ) (cxLamV : ℝ)
          cxRs + 6 / 1000) := Real.exp_le_exp.mpr hGu_le_f0
      _ = Real.exp (sectorZeroCumulant cxA cxB cxH cxGamma (cxLamL : ℝ) (cxLamV : ℝ) cxRs) *
            Real.exp (6 / 1000 : ℝ) := Real.exp_add _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left h6 (Real.exp_pos _).le
  have hexp_f0_eq :
      Real.exp (sectorZeroCumulant cxA cxB cxH cxGamma (cxLamL : ℝ) (cxLamV : ℝ) cxRs) *
        sectorDerivZero cxA cxB cxH cxGamma (cxLamL : ℝ) (cxLamV : ℝ) 1 cxRs =
      sectorLoadPMF cxA cxB cxH cxGamma (cxLamL : ℝ) (cxLamV : ℝ) 1 cxRs := by
    rw [sectorLoadPMF_one, sectorTaylorCoeff_def]
    simp only [one_ne_zero, ↓reduceIte, Nat.factorial_one, Nat.cast_one, div_one]
  have hP_eps_le2 : cxEps * Pveh.real E ≤
      cxEps * ((581 / 100 : ℝ) * (1007 / 1000 : ℝ) / (1505 / 100 : ℝ) *
        sectorLoadPMF cxA cxB cxH cxGamma (cxLamL : ℝ) (cxLamV : ℝ) 1 cxRs) := by
    have h1 : Real.exp Gu * (Gu - G0) ≤
        (Real.exp (sectorZeroCumulant cxA cxB cxH cxGamma (cxLamL : ℝ) (cxLamV : ℝ) cxRs) *
          (1007 / 1000 : ℝ)) * (cxEps * (581 / 100 : ℝ)) :=
      mul_le_mul hexp_Gu_le hGu_sub_G0 (by linarith [hG0_le_Gu]) (by positivity)
    have hgp := cx_gp0_rs_ge
    have hp1_pos := cx_p1_rs_pos_and_lb.1
    have hdiv_le :
        Real.exp (sectorZeroCumulant cxA cxB cxH cxGamma (cxLamL : ℝ) (cxLamV : ℝ) cxRs) ≤
          sectorLoadPMF cxA cxB cxH cxGamma (cxLamL : ℝ) (cxLamV : ℝ) 1 cxRs /
            (1505 / 100 : ℝ) := by
      rw [le_div_iff₀ (by norm_num), ← hexp_f0_eq]
      exact mul_le_mul_of_nonneg_left hgp (Real.exp_pos _).le
    calc cxEps * Pveh.real E ≤ Real.exp Gu - Real.exp G0 := hP_eps_le
      _ ≤ Real.exp Gu * (Gu - G0) := hexp_mv
      _ ≤ (Real.exp (sectorZeroCumulant cxA cxB cxH cxGamma (cxLamL : ℝ) (cxLamV : ℝ) cxRs) *
            (1007 / 1000 : ℝ)) * (cxEps * (581 / 100 : ℝ)) := h1
      _ ≤ ((sectorLoadPMF cxA cxB cxH cxGamma (cxLamL : ℝ) (cxLamV : ℝ) 1 cxRs /
            (1505 / 100 : ℝ)) * (1007 / 1000 : ℝ)) * (cxEps * (581 / 100 : ℝ)) := by
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hdiv_le (by norm_num)) ?_
          exact mul_nonneg cxEps_pos.le (by norm_num)
      _ = cxEps * ((581 / 100 : ℝ) * (1007 / 1000 : ℝ) / (1505 / 100 : ℝ) *
            sectorLoadPMF cxA cxB cxH cxGamma (cxLamL : ℝ) (cxLamV : ℝ) 1 cxRs) := by ring
  have hP_E_le : Pveh.real E ≤
      ((581 / 100 : ℝ) * (1007 / 1000 : ℝ) / (1505 / 100 : ℝ)) *
        sectorLoadPMF cxA cxB cxH cxGamma (cxLamL : ℝ) (cxLamV : ℝ) 1 cxRs :=
    le_of_mul_le_mul_left hP_eps_le2 cxEps_pos
  have hratio : (581 / 100 : ℝ) * (1007 / 1000 : ℝ) / (1505 / 100 : ℝ) ≤ 39 / 100 := by norm_num
  have hp1_nn := cx_p1_rs_pos_and_lb.1.le
  exact hP_E_le.trans (mul_le_mul_of_nonneg_right hratio hp1_nn)

end Papers.arxiv_2606_28940
