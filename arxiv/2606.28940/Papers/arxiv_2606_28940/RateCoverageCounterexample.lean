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

public import Papers.arxiv_2606_28940.RateCoverageEventBound
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Function.Floor

/-!
# Counterexample to Theorem 6, Corollaries 6.1–6.2, and Appendix F Conditional Independence

This module constructs an explicit finite-parameter counterexample on a canonical joint
LoS-thinned MPLP-PPP Cox + Rayleigh fading + marked UAV shot-noise probability space proving that
the literal displayed rate coverage formulas of Theorem 6, Corollary 6.1, Corollary 6.2, and
Appendix F in `arXiv:2606.28940v1` — substituting
$\mathrm{p}_{\mathrm{c}}^m(2^{\tau m / B} - 1)$ for
$\mathbb{P}(\mathrm{SINR}_k > 2^{\tau m / B} - 1 \mid L = m)$ — are strictly false under the
paper's standing hypotheses.

## Main declarations

- `Papers.arxiv_2606_28940.rateCoverage_display_counterexample_of_cox`:
  universal proof on any genuine LoS-thinned MPLP-PPP Cox + Rayleigh fading + active-thinned
  marked UAV PPP probability space at the counterexample parameters showing strict failure of
  Appendix F (`pcExact 1 t1 < kthVehicleCoverageProb`), Theorem 6
  (`nearestVehicleRateCoverage < nearestVehicleRateCoverageDisplay`), Corollary 6.1, and
  Corollary 6.2 (`typicalKthVehicleRateCoverage < typicalKthVehicleRateCoverageDisplay`).
- `Papers.arxiv_2606_28940.exists_rateCoverage_display_counterexample`:
  explicit canonical joint Cox + Rayleigh + shot-noise space witnessing all model predicates and
  all four strict inequalities above.

## Source correspondence

- `uav_isac_f.tex` (`arXiv:2606.28940v1`):
  Section IV (Theorem 6, Corollaries 6.1–6.2 `\label{eq:eff_rc_k}`, lines 1070–1106) and Appendix F
  (`\label{rcproof}`, lines 2000–2020).

## Formalization notes

See `Papers/arxiv_2606_28940/README.md#formalization-notes` (item 6).
-/

public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2606_28940

private lemma cx_tail_L1_r_ge {r : ℝ} (hr : (9 / 20 : ℝ) < r) (I : ℝ) (hI : 0 ≤ I) :
    (expMeasure 1).real {ho : ℝ |
        rateThresholdSINR cxBw cxTau 1 < downlinkSINR cxPt cxGc ho (slantDist r cxH) cxAlpha
          cxKappaF I cxN0} ≤ (1 / 1000 : ℝ) := by
  have hd_pos : 0 < slantDist r cxH := slantDist_pos_of_pos_right r (by rw [cxH_def]; norm_num)
  have hPt0 : (0 : ℝ) < cxPt := by rw [cxPt_def]; norm_num
  have hGc0 : (0 : ℝ) < cxGc := by rw [cxGc_def]; norm_num
  have hIN : 0 < I + cxN0 := add_pos_of_nonneg_of_pos hI cxN0_pos
  have ht1 : rateThresholdSINR cxBw cxTau 1 = (2 : ℝ) ^ 120 - 1 := cx_t1_eq
  rw [measureReal_sinr_gt_given_interference hPt0 hGc0 (by rw [cxH_def]; norm_num) hI cxN0_pos
    (by rw [ht1]; norm_num)]
  have hI_le1 : Real.exp (-(rateThresholdSINR cxBw cxTau 1 * slantDist r cxH ^ cxAlpha *
      Real.exp (cxKappaF * slantDist r cxH)) / (cxPt * cxGc) * I) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    have ht1_nn : 0 ≤ rateThresholdSINR cxBw cxTau 1 := by rw [ht1]; norm_num
    have hdα : 0 ≤ slantDist r cxH ^ cxAlpha := by positivity
    exact mul_nonpos_of_nonpos_of_nonneg
      (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (mul_pos hPt0 hGc0).le) hI
  have hd_ge : (672 / 1000 : ℝ) ≤ slantDist r cxH := by
    rw [slantDist_def, cxH_def, Real.le_sqrt (by norm_num) (by positivity)]
    nlinarith
  have hd2_ge : (181 / 400 : ℝ) ≤ slantDist r cxH ^ 2 := by
    rw [sq_slantDist, cxH_def]; nlinarith
  have hexp_d : (2718 / 1000 : ℝ) ^ 241 ≤ Real.exp (cxKappaF * slantDist r cxH) := by
    have h241 : ((241 : ℕ) : ℝ) ≤ cxKappaF * slantDist r cxH := by
      rw [cxKappaF_def]; push_cast; nlinarith
    have hpow : (2718 / 1000 : ℝ) ^ 241 ≤ Real.exp ((241 : ℕ) : ℝ) := by
      rw [← mul_one ((241 : ℕ) : ℝ), Real.exp_nat_mul]
      exact pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) 241
    exact hpow.trans (Real.exp_le_exp.mpr h241)
  have hdrpow : slantDist r cxH ^ cxAlpha = slantDist r cxH ^ 2 := by
    rw [cxAlpha_def, Real.rpow_two]
  have hnoise_arg : (7 : ℝ) ≤ (rateThresholdSINR cxBw cxTau 1 * cxN0 * slantDist r cxH ^ cxAlpha *
      Real.exp (cxKappaF * slantDist r cxH)) / (cxPt * cxGc) := by
    rw [ht1, hdrpow]
    have hden : cxPt * cxGc = 4 / 3 := by rw [cxPt_def, cxGc_def]; norm_num
    rw [hden]
    have ht1_ge : (2 : ℝ) ^ 119 ≤ (2 : ℝ) ^ 120 - 1 := by norm_num
    have hnum_ge : (2 : ℝ) ^ 119 * (1 / 10 : ℝ) ^ 136 * (181 / 400 : ℝ) *
        (2718 / 1000 : ℝ) ^ 241 ≤
        ((2 : ℝ) ^ 120 - 1) * cxN0 * slantDist r cxH ^ 2 *
          Real.exp (cxKappaF * slantDist r cxH) := by
      rw [cxN0_def]; gcongr
    calc (7 : ℝ) ≤ ((2 : ℝ) ^ 119 * (1 / 10 : ℝ) ^ 136 * (181 / 400 : ℝ) *
          (2718 / 1000 : ℝ) ^ 241) / (4 / 3) := by norm_num
      _ ≤ (((2 : ℝ) ^ 120 - 1) * cxN0 * slantDist r cxH ^ 2 *
          Real.exp (cxKappaF * slantDist r cxH)) / (4 / 3) :=
        div_le_div_of_nonneg_right hnum_ge (by norm_num)
  have hnoise_exp : Real.exp (-(rateThresholdSINR cxBw cxTau 1 * cxN0 * slantDist r cxH ^ cxAlpha *
      Real.exp (cxKappaF * slantDist r cxH)) / (cxPt * cxGc)) ≤ 1 / 1000 := by
    have h7 : Real.exp (-(7 : ℕ) : ℝ) ≤ (1000 / 2718 : ℝ) ^ 7 := cx_exp_neg_nat_le 7
    push_cast at h7
    have hneg : -(rateThresholdSINR cxBw cxTau 1 * cxN0 * slantDist r cxH ^ cxAlpha *
        Real.exp (cxKappaF * slantDist r cxH)) / (cxPt * cxGc) ≤ -7 := by
      rw [neg_div]; linarith
    exact (Real.exp_le_exp.mpr hneg).trans (h7.trans (by norm_num))
  calc Real.exp (-(rateThresholdSINR cxBw cxTau 1 * cxN0 * slantDist r cxH ^ cxAlpha *
          Real.exp (cxKappaF * slantDist r cxH)) / (cxPt * cxGc)) *
        Real.exp (-(rateThresholdSINR cxBw cxTau 1 * slantDist r cxH ^ cxAlpha *
          Real.exp (cxKappaF * slantDist r cxH)) / (cxPt * cxGc) * I)
      ≤ (1 / 1000 : ℝ) * 1 := mul_le_mul hnoise_exp hI_le1 (Real.exp_pos _).le (by norm_num)
    _ = 1 / 1000 := mul_one _

private lemma cx_tail_L_ge_2 {m : ℕ} (hm : 2 ≤ m) {r : ℝ} (I : ℝ) (hI : 0 ≤ I) :
    (expMeasure 1).real {ho : ℝ |
        rateThresholdSINR cxBw cxTau m < downlinkSINR cxPt cxGc ho (slantDist r cxH) cxAlpha
          cxKappaF I cxN0} ≤ (1000 / 2718 : ℝ) ^ 250 := by
  have hPt0 : (0 : ℝ) < cxPt := by rw [cxPt_def]; norm_num
  have hGc0 : (0 : ℝ) < cxGc := by rw [cxGc_def]; norm_num
  have ht_ge : (2 : ℝ) ^ 240 - 1 ≤ rateThresholdSINR cxBw cxTau m := by
    rw [rateThresholdSINR_def, cxBw_def, cxTau_def]
    have hm120 : (240 : ℝ) ≤ 120 * (m : ℝ) / 1 := by
      have : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      linarith
    have hpow : (2 : ℝ) ^ (240 : ℝ) ≤ (2 : ℝ) ^ (120 * (m : ℝ) / 1) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) hm120
    rw [show (240 : ℝ) = ((240 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at hpow
    linarith
  have htm_nn : 0 ≤ rateThresholdSINR cxBw cxTau m := by
    linarith [show (0 : ℝ) ≤ 2 ^ 240 - 1 by norm_num]
  rw [measureReal_sinr_gt_given_interference hPt0 hGc0 (by rw [cxH_def]; norm_num) hI cxN0_pos
    htm_nn]
  have hI_le1 : Real.exp (-(rateThresholdSINR cxBw cxTau m * slantDist r cxH ^ cxAlpha *
      Real.exp (cxKappaF * slantDist r cxH)) / (cxPt * cxGc) * I) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    have hdα : 0 ≤ slantDist r cxH ^ cxAlpha := Real.rpow_nonneg (slantDist_nonneg r cxH) _
    have hnum_nn : 0 ≤ rateThresholdSINR cxBw cxTau m * slantDist r cxH ^ cxAlpha *
        Real.exp (cxKappaF * slantDist r cxH) :=
      mul_nonneg (mul_nonneg htm_nn hdα) (Real.exp_pos _).le
    exact mul_nonpos_of_nonpos_of_nonneg
      (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hnum_nn) (mul_pos hPt0 hGc0).le) hI
  have hd_ge : (1 / 2 : ℝ) ≤ slantDist r cxH := by
    simpa [cxH_def] using le_slantDist_right r cxH
  have hd2_ge : (1 / 4 : ℝ) ≤ slantDist r cxH ^ 2 := by
    rw [sq_slantDist, cxH_def]; nlinarith [sq_nonneg r]
  have hdrpow : slantDist r cxH ^ cxAlpha = slantDist r cxH ^ 2 := by
    rw [cxAlpha_def, Real.rpow_two]
  have hexp_d : (2718 / 1000 : ℝ) ^ 180 ≤ Real.exp (cxKappaF * slantDist r cxH) := by
    have h180 : ((180 : ℕ) : ℝ) ≤ cxKappaF * slantDist r cxH := by
      rw [cxKappaF_def]; push_cast; linarith
    have hpow : (2718 / 1000 : ℝ) ^ 180 ≤ Real.exp ((180 : ℕ) : ℝ) := by
      rw [← mul_one ((180 : ℕ) : ℝ), Real.exp_nat_mul]
      exact pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) 180
    exact hpow.trans (Real.exp_le_exp.mpr h180)
  have hnoise_arg : (250 : ℝ) ≤
      (rateThresholdSINR cxBw cxTau m * cxN0 * slantDist r cxH ^ cxAlpha *
        Real.exp (cxKappaF * slantDist r cxH)) / (cxPt * cxGc) := by
    rw [hdrpow]
    have hden : cxPt * cxGc = 4 / 3 := by rw [cxPt_def, cxGc_def]; norm_num
    rw [hden]
    have ht_ge' : (2 : ℝ) ^ 239 ≤ rateThresholdSINR cxBw cxTau m := by
      linarith [show (2 : ℝ) ^ 239 ≤ (2 : ℝ) ^ 240 - 1 by norm_num]
    have hnum_ge : (2 : ℝ) ^ 239 * (1 / 10 : ℝ) ^ 136 * (1 / 4 : ℝ) * (2718 / 1000 : ℝ) ^ 180 ≤
        rateThresholdSINR cxBw cxTau m * cxN0 * slantDist r cxH ^ 2 *
          Real.exp (cxKappaF * slantDist r cxH) := by
      rw [cxN0_def]; gcongr
    calc (250 : ℝ) ≤ ((2 : ℝ) ^ 239 * (1 / 10 : ℝ) ^ 136 * (1 / 4 : ℝ) *
          (2718 / 1000 : ℝ) ^ 180) / (4 / 3) := by norm_num
      _ ≤ (rateThresholdSINR cxBw cxTau m * cxN0 * slantDist r cxH ^ 2 *
          Real.exp (cxKappaF * slantDist r cxH)) / (4 / 3) :=
        div_le_div_of_nonneg_right hnum_ge (by norm_num)
  have hnoise_exp : Real.exp (-(rateThresholdSINR cxBw cxTau m * cxN0 * slantDist r cxH ^ cxAlpha *
      Real.exp (cxKappaF * slantDist r cxH)) / (cxPt * cxGc)) ≤ (1000 / 2718 : ℝ) ^ 250 := by
    have h250 := cx_exp_neg_nat_le 250
    push_cast at h250
    have hneg : -(rateThresholdSINR cxBw cxTau m * cxN0 * slantDist r cxH ^ cxAlpha *
        Real.exp (cxKappaF * slantDist r cxH)) / (cxPt * cxGc) ≤ -250 := by
      rw [neg_div]; linarith
    exact (Real.exp_le_exp.mpr hneg).trans h250
  calc Real.exp (-(rateThresholdSINR cxBw cxTau m * cxN0 * slantDist r cxH ^ cxAlpha *
          Real.exp (cxKappaF * slantDist r cxH)) / (cxPt * cxGc)) *
        Real.exp (-(rateThresholdSINR cxBw cxTau m * slantDist r cxH ^ cxAlpha *
          Real.exp (cxKappaF * slantDist r cxH)) / (cxPt * cxGc) * I)
      ≤ (1000 / 2718 : ℝ) ^ 250 * 1 :=
        mul_le_mul hnoise_exp hI_le1 (Real.exp_pos _).le (by norm_num)
    _ = (1000 / 2718 : ℝ) ^ 250 := mul_one _

/-- **Universal genuine-carrier counterexample to unconditional rate-coverage substitutions:**
on **any** joint probability space `P = Pveh.prod ((expMeasure 1).prod Puav)` carrying independent
1D road PPPs `Φh, Φv`, a LoS-thinned MPLP-PPP vehicle Cox process `Ψth`, unit-mean Rayleigh
fading, and an active-thinned marked interfering UAV PPP `M` at parameters ($a = 1/200$,
$b = 1/10$, $H = 1/2$, $\gamma = \pi/2$, $r_{\mathrm{s}} = 3$, $\lambda_\ell = 24$, $\lambda = 1$,
$\lambda_u = 1/5$, $P_{\mathrm{t}} = 1$, $G_{\mathrm{c}} = 4/3$, $\alpha = 2$, $\kappa_f = 360$,
$N_0 = 10^{-136}$, $B = 1$, $\tau = 120$), substituting $\mathrm{p}_{\mathrm{c}}^m(2^{\tau m/B}-1)$
for $\mathbb{P}(\mathrm{SINR}_k > 2^{\tau m/B}-1 \mid L = m)$ fails strictly:
1. Exact-load conditional coverage at $m = 1$ is strictly smaller than `kthVehicleCoverageProb`,
2. Exact conditional nearest-vehicle rate coverage is strictly smaller than
   `nearestVehicleRateCoverageDisplay`,
3. Exact conditional $k = 1$ rate coverage is strictly smaller than
   `kthVehicleRateCoverageDisplay`, and
4. Exact typical $k = 1$ rate coverage is strictly smaller than
   `typicalKthVehicleRateCoverageDisplay`. -/
theorem rateCoverage_display_counterexample_of_cox
    {Ωveh Ωuav : Type*} [MeasurableSpace Ωveh] [MeasurableSpace Ωuav]
    {Pveh : Measure Ωveh} [IsProbabilityMeasure Pveh] {Puav : Measure Ωuav}
    {Φh Φv : Ωveh → Measure ℝ} {Ψth : Ωveh → Measure (ℝ × ℝ)}
    {M : Ωuav → Measure ((ℝ × ℝ) × InterfererMark)}
    (hind : IndepFun Φh Φv Pveh)
    (hΦh : TauCeti.Probability.IsPoissonRandomMeasure Pveh Φh ((cxLamL : ℝ≥0∞) • volume))
    (hΦv : TauCeti.Probability.IsPoissonRandomMeasure Pveh Φv ((cxLamL : ℝ≥0∞) • volume))
    (hCox : IsCoxProcess Pveh Ψth fun ω ↦ mplpLosIntensity cxA cxB cxH cxLamV (Φh ω) (Φv ω))
    (hM : TauCeti.Probability.IsPoissonRandomMeasure Puav M
      ((ENNReal.ofReal (effectiveInterfererDensity cxGamma cxLamU
          (uavActivationProb cxA cxB cxH (cxLamL : ℝ) (cxLamV : ℝ) cxRs)) •
        (volume : Measure (ℝ × ℝ))).prod interfererMarkLaw)) :
    let pa := uavActivationProb cxA cxB cxH (cxLamL : ℝ) (cxLamV : ℝ) cxRs
    let P : Measure (Ωveh × ℝ × Ωuav) := Pveh.prod ((expMeasure 1).prod Puav)
    let L : Ωveh × ℝ × Ωuav → ℕ :=
      fun ω ↦ ⌊(Ψth ω.1 (cartesianSectorRegion cxRs cxGamma)).toNNReal⌋₊
    let Svar : Ωveh × ℝ × Ωuav → ℝ :=
      actualVehicleSINR Ψth M cxA cxB cxH cxGamma cxPt cxGc cxAlpha cxKappaF cxN0 1
    let pcExact : ℕ → ℝ → ℝ := fun m t ↦ (P[| {ω | L ω = m}]).real {ω | t < Svar ω}
    let t1 := rateThresholdSINR cxBw cxTau 1
    pcExact 1 t1 < kthVehicleCoverageProb cxA cxB cxH cxGamma (cxLamL : ℝ) (cxLamV : ℝ) cxLamU
        pa cxPt cxGc cxAlpha cxKappaF cxN0 1 cxRs t1 ∧
      (P[| {ω | nthNearestDetectableDist (Ψth ω.1) cxGamma 1 ≤
          ENNReal.ofReal cxRs}]).real {ω | cxTau < downlinkRate cxBw (L ω) (Svar ω)} <
        nearestVehicleRateCoverageDisplay cxA cxB cxH cxGamma (cxLamL : ℝ) (cxLamV : ℝ)
          cxLamU pa cxPt cxGc cxAlpha cxKappaF cxN0 cxRs cxBw cxTau ∧
      (P[| {ω | nthNearestDetectableDist (Ψth ω.1) cxGamma 1 ≤
          ENNReal.ofReal cxRs}]).real {ω | cxTau < downlinkRate cxBw (L ω) (Svar ω)} <
        kthVehicleRateCoverageDisplay cxA cxB cxH cxGamma (cxLamL : ℝ) (cxLamV : ℝ) cxLamU pa
          cxPt cxGc cxAlpha cxKappaF cxN0 cxRs cxBw 1 cxTau ∧
      P.real {ω | 1 ≤ L ω ∧ cxTau < downlinkRate cxBw (L ω) (Svar ω)} <
        typicalKthVehicleRateCoverageDisplay cxA cxB cxH cxGamma (cxLamL : ℝ) (cxLamV : ℝ)
          cxLamU pa cxPt cxGc cxAlpha cxKappaF cxN0 cxRs cxBw 1 cxTau := by
  have ha0 : (0 : ℝ) ≤ cxA := by rw [cxA_def]; norm_num
  have hH0 : (0 : ℝ) < cxH := by rw [cxH_def]; norm_num
  have hPt0 : (0 : ℝ) < cxPt := by rw [cxPt_def]; norm_num
  have hGc0 : (0 : ℝ) < cxGc := by rw [cxGc_def]; norm_num
  have hlamU0 : (0 : ℝ) ≤ cxLamU := by rw [cxLamU_def]; norm_num
  have hB0 : (0 : ℝ) < cxBw := by rw [cxBw_def]; norm_num
  set pa := uavActivationProb cxA cxB cxH (cxLamL : ℝ) (cxLamV : ℝ) cxRs
  have hpa_mem := uavActivationProb_mem_Ico ha0 cxB cxH
    (NNReal.coe_nonneg cxLamL) (NNReal.coe_nonneg cxLamV) cxRs_pos.le
  have hpa0 : 0 ≤ pa := hpa_mem.1
  have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  have : IsProbabilityMeasure Puav := hM.isProbabilityMeasure
  let Pch : Measure (ℝ × Ωuav) := (expMeasure 1).prod Puav
  let P : Measure (Ωveh × ℝ × Ωuav) := Pveh.prod Pch
  have hfst : P.map Prod.fst = Pveh := Measure.fst_prod
  let L : Ωveh × ℝ × Ωuav → ℕ :=
    fun ω ↦ ⌊(Ψth ω.1 (cartesianSectorRegion cxRs cxGamma)).toNNReal⌋₊
  let Svar : Ωveh × ℝ × Ωuav → ℝ :=
    actualVehicleSINR Ψth M cxA cxB cxH cxGamma cxPt cxGc cxAlpha cxKappaF cxN0 1
  let pcExact : ℕ → ℝ → ℝ := fun m t ↦ (P[| {ω | L ω = m}]).real {ω | t < Svar ω}
  let pLoad : ℕ → ℝ := fun m ↦
    sectorLoadPMF cxA cxB cxH cxGamma (cxLamL : ℝ) (cxLamV : ℝ) m cxRs
  let t1 := rateThresholdSINR cxBw cxTau 1
  have hΨ_meas : Measurable Ψth := (isCoxProcess_iff.mp hCox).2.1
  have hR_meas : Measurable fun ω₁ : Ωveh ↦ nthNearestDetectableDist (Ψth ω₁) cxGamma 1 :=
    (measurable_nthNearestDetectableDist cxGamma 1).comp hΨ_meas
  have hN_meas :
      Measurable fun ω₁ : Ωveh ↦ ⌊(Ψth ω₁ (cartesianSectorRegion cxRs cxGamma)).toNNReal⌋₊ :=
    ((Measure.measurable_coe (measurableSet_cartesianSectorRegion cxRs cxGamma)).comp
      hΨ_meas).ennreal_toNNReal.nat_floor
  have hL_meas : Measurable L := hN_meas.comp measurable_fst
  have hpmf_all : ∀ m : ℕ, P.real {ω | L ω = m} = pLoad m := fun m ↦ by
    have hm : MeasurableSet {ω₁ : Ωveh |
        ⌊(Ψth ω₁ (cartesianSectorRegion cxRs cxGamma)).toNNReal⌋₊ = m} :=
      hN_meas (measurableSet_singleton m)
    rw [show {ω : Ωveh × ℝ × Ωuav | L ω = m} =
        Prod.fst ⁻¹' {ω₁ : Ωveh |
          ⌊(Ψth ω₁ (cartesianSectorRegion cxRs cxGamma)).toNNReal⌋₊ = m} from rfl,
      measureReal_def, ← Measure.map_apply measurable_fst hm, hfst, ← measureReal_def]
    exact measureReal_sectorVehicleCount_eq_sectorLoadPMF ha0 cxRs_pos.le cxGamma_pos
      cxGamma_lt_pi hind hΦh hΦv hCox m
  have hp1_pos : 0 < pLoad 1 := cx_p1_rs_pos_and_lb.1
  have hpmf_pos : ∀ m : ℕ, 0 < pLoad m := fun m ↦
    sectorLoadPMF_pos ha0 cxB cxH cxRs_pos cxGamma_pos cxGamma_lt_pi
      (NNReal.coe_pos.mpr cxLamL_pos) (NNReal.coe_pos.mpr cxLamV_pos) m
  have hrk_meas :
      Measurable fun ω₁ : Ωveh ↦ (nthNearestDetectableDist (Ψth ω₁) cxGamma 1).toReal :=
    ENNReal.measurable_toReal.comp hR_meas
  have hI_meas : Measurable fun ω : Ωveh × ℝ × Ωuav ↦
      (ennrealAggregateInterference M cxA cxB cxH cxPt cxGc cxAlpha cxKappaF (0, 0)
        (nthNearestDetectableDist (Ψth ω.1) cxGamma 1).toReal ω.2.2).toReal :=
    ENNReal.measurable_toReal.comp
      ((measurable_ennrealAggregateInterference_uncurry hM.measurable cxA cxB cxH cxPt cxGc
          cxAlpha cxKappaF (0, 0)).comp
        ((measurable_snd.comp measurable_snd).prodMk (hrk_meas.comp measurable_fst)))
  have hd_meas : Measurable fun ω : Ωveh × ℝ × Ωuav ↦
      slantDist (nthNearestDetectableDist (Ψth ω.1) cxGamma 1).toReal cxH :=
    (continuous_slantDist cxH).measurable.comp (hrk_meas.comp measurable_fst)
  have hS_meas : Measurable Svar := by
    have hS_eq : Svar = fun ω : Ωveh × ℝ × Ωuav ↦
        ((cxPt * cxGc * ω.2.1) *
          slantDist (nthNearestDetectableDist (Ψth ω.1) cxGamma 1).toReal cxH ^ (-cxAlpha) *
          Real.exp (-cxKappaF *
            slantDist (nthNearestDetectableDist (Ψth ω.1) cxGamma 1).toReal cxH)) /
          ((ennrealAggregateInterference M cxA cxB cxH cxPt cxGc cxAlpha cxKappaF (0, 0)
            (nthNearestDetectableDist (Ψth ω.1) cxGamma 1).toReal ω.2.2).toReal + cxN0) := by
      ext ω; simp [Svar, actualVehicleSINR_def, downlinkSINR_def]
    rw [hS_eq]
    exact ((((measurable_const.mul (measurable_fst.comp measurable_snd)).mul
      (hd_meas.pow_const (-cxAlpha))).mul
      (Real.continuous_exp.measurable.comp (measurable_const.mul hd_meas))).div
      (hI_meas.add measurable_const))
  have hslice_prob : ∀ (ω₁ : Ωveh) (t C : ℝ), 0 ≤ C →
      (∀ I : ℝ, 0 ≤ I →
        (expMeasure 1).real {ho : ℝ |
          t < downlinkSINR cxPt cxGc ho
            (slantDist (nthNearestDetectableDist (Ψth ω₁) cxGamma 1).toReal cxH)
            cxAlpha cxKappaF I cxN0} ≤ C) →
      Pch {p : ℝ × Ωuav |
        t < downlinkSINR cxPt cxGc p.1
          (slantDist (nthNearestDetectableDist (Ψth ω₁) cxGamma 1).toReal cxH)
          cxAlpha cxKappaF
          (ennrealAggregateInterference M cxA cxB cxH cxPt cxGc cxAlpha cxKappaF (0, 0)
            (nthNearestDetectableDist (Ψth ω₁) cxGamma 1).toReal p.2).toReal cxN0} ≤
        ENNReal.ofReal C := by
    intro ω₁ t C hC hpt
    let r := (nthNearestDetectableDist (Ψth ω₁) cxGamma 1).toReal
    let Sslice : Set (ℝ × Ωuav) := {p |
      t < downlinkSINR cxPt cxGc p.1 (slantDist r cxH) cxAlpha cxKappaF
        (ennrealAggregateInterference M cxA cxB cxH cxPt cxGc cxAlpha cxKappaF (0, 0) r
          p.2).toReal cxN0}
    have hI_m : Measurable fun ω₂ : Ωuav ↦
        (ennrealAggregateInterference M cxA cxB cxH cxPt cxGc cxAlpha cxKappaF (0, 0) r
          ω₂).toReal :=
      ENNReal.measurable_toReal.comp
        ((measurable_ennrealAggregateInterference_uncurry hM.measurable cxA cxB cxH cxPt cxGc
          cxAlpha cxKappaF (0, 0)).comp (measurable_id.prodMk measurable_const))
    have hSslice_m : MeasurableSet Sslice := by
      have hfm : Measurable fun p : ℝ × Ωuav ↦
          downlinkSINR cxPt cxGc p.1 (slantDist r cxH) cxAlpha cxKappaF
            (ennrealAggregateInterference M cxA cxB cxH cxPt cxGc cxAlpha cxKappaF (0, 0) r
              p.2).toReal cxN0 := by
        have heq : (fun p : ℝ × Ωuav ↦ downlinkSINR cxPt cxGc p.1 (slantDist r cxH) cxAlpha
            cxKappaF (ennrealAggregateInterference M cxA cxB cxH cxPt cxGc cxAlpha cxKappaF
              (0, 0) r p.2).toReal cxN0) =
            fun p ↦ ((cxPt * cxGc * p.1) * slantDist r cxH ^ (-cxAlpha) *
              Real.exp (-cxKappaF * slantDist r cxH)) /
              ((ennrealAggregateInterference M cxA cxB cxH cxPt cxGc cxAlpha cxKappaF (0, 0) r
                p.2).toReal + cxN0) := by
          ext p; simp [downlinkSINR_def]
        rw [heq]
        exact (((measurable_const.mul measurable_fst).mul measurable_const).mul
          measurable_const).div ((hI_m.comp measurable_snd).add measurable_const)
      exact hfm measurableSet_Ioi
    change Pch Sslice ≤ ENNReal.ofReal C
    rw [Measure.prod_apply_symm hSslice_m]
    calc ∫⁻ ω₂, (expMeasure 1) ((fun ho : ℝ ↦ (ho, ω₂)) ⁻¹' Sslice) ∂Puav
        ≤ ∫⁻ _ : Ωuav, ENNReal.ofReal C ∂Puav := by
          refine lintegral_mono fun ω₂ ↦ ?_
          have hI0 : 0 ≤
              (ennrealAggregateInterference M cxA cxB cxH cxPt cxGc cxAlpha cxKappaF (0, 0) r
                ω₂).toReal := ENNReal.toReal_nonneg
          have hreal := hpt _ hI0
          rw [measureReal_def] at hreal
          exact (ENNReal.ofReal_toReal (measure_ne_top (expMeasure 1) _)).symm.le.trans
            (ENNReal.ofReal_le_ofReal hreal)
      _ = ENNReal.ofReal C := by rw [lintegral_const, measure_univ, mul_one]
  have hpc_m_ub : ∀ m : ℕ, 2 ≤ m →
      pcExact m (rateThresholdSINR cxBw cxTau m) ≤ (1000 / 2718 : ℝ) ^ 250 := by
    intro m hm
    let E : Set (Ωveh × ℝ × Ωuav) := {ω | L ω = m}
    have hE_m : MeasurableSet E := hL_meas (measurableSet_singleton m)
    let tm := rateThresholdSINR cxBw cxTau m
    let B : Set (Ωveh × ℝ × Ωuav) := {ω | tm < Svar ω}
    have hB_m : MeasurableSet B := hS_meas measurableSet_Ioi
    change (P[B | E]).toReal ≤ (1000 / 2718 : ℝ) ^ 250
    rw [ProbabilityTheory.cond_apply hE_m P B, ENNReal.toReal_mul, ENNReal.toReal_inv,
      ← measureReal_def, ← measureReal_def]
    have hPE_pos : 0 < P.real E := by rw [hpmf_all m]; exact hpmf_pos m
    rw [inv_mul_le_iff₀ hPE_pos]
    let Em : Set Ωveh := {ω₁ | ⌊(Ψth ω₁ (cartesianSectorRegion cxRs cxGamma)).toNNReal⌋₊ = m}
    have hEm_m : MeasurableSet Em := hN_meas (measurableSet_singleton m)
    have h_eb_eq : P (E ∩ B) = ∫⁻ ω₁ in Em, (Pch {p : ℝ × Ωuav |
        tm < downlinkSINR cxPt cxGc p.1
          (slantDist (nthNearestDetectableDist (Ψth ω₁) cxGamma 1).toReal cxH) cxAlpha cxKappaF
          (ennrealAggregateInterference M cxA cxB cxH cxPt cxGc cxAlpha cxKappaF (0, 0)
            (nthNearestDetectableDist (Ψth ω₁) cxGamma 1).toReal p.2).toReal cxN0}) ∂Pveh := by
      have hEB_m : MeasurableSet (E ∩ B) := hE_m.inter hB_m
      rw [Measure.prod_apply hEB_m, ← lintegral_indicator hEm_m]
      refine lintegral_congr fun ω₁ ↦ ?_
      by_cases h1 : ω₁ ∈ Em
      · rw [indicator_of_mem h1]
        congr 1; ext p
        simp only [mem_preimage, mem_inter_iff, mem_ofPred_eq, E, B, L, Svar,
          actualVehicleSINR_def]
        exact ⟨fun ⟨_, hp⟩ ↦ hp, fun hp ↦ ⟨h1, hp⟩⟩
      · rw [indicator_of_notMem h1]
        have hpre : Prod.mk ω₁ ⁻¹' (E ∩ B) = ∅ := by
          ext p
          simp only [mem_preimage, mem_inter_iff, mem_ofPred_eq, mem_empty_iff_false, iff_false,
            not_and, E, L, Em] at h1 ⊢
          exact fun hL _ ↦ h1 hL
        rw [hpre, measure_empty]
    have h_eb_enn : P (E ∩ B) ≤ ENNReal.ofReal ((1000 / 2718 : ℝ) ^ 250) * Pveh Em := by
      rw [h_eb_eq]
      calc ∫⁻ ω₁ in Em, _ ∂Pveh
          ≤ ∫⁻ _ in Em, ENNReal.ofReal ((1000 / 2718 : ℝ) ^ 250) ∂Pveh :=
            setLIntegral_mono_ae aemeasurable_const
              (ae_of_all _ fun ω₁ _ ↦ hslice_prob ω₁ tm ((1000 / 2718 : ℝ) ^ 250) (by positivity)
                fun I hI ↦ cx_tail_L_ge_2 hm I hI)
        _ = ENNReal.ofReal ((1000 / 2718 : ℝ) ^ 250) * Pveh Em := by
            rw [setLIntegral_const]
    have hPEm_eq : P E = Pveh Em := by
      rw [show E = Prod.fst ⁻¹' Em from rfl, ← Measure.map_apply measurable_fst hEm_m, hfst]
    have hfin1 : P (E ∩ B) ≠ ⊤ := measure_ne_top P _
    have hfin2 : ENNReal.ofReal ((1000 / 2718 : ℝ) ^ 250) * Pveh Em ≠ ⊤ :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top Pveh _)
    have hto := ENNReal.toReal_mono hfin2 h_eb_enn
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), ← hPEm_eq] at hto
    simpa [measureReal_def, mul_comm] using hto
  have hpc1_ub : pcExact 1 t1 ≤ 391 / 1000 := by
    let E1 : Set (Ωveh × ℝ × Ωuav) := {ω | L ω = 1}
    have hE1_m : MeasurableSet E1 := hL_meas (measurableSet_singleton 1)
    let B1 : Set (Ωveh × ℝ × Ωuav) := {ω | t1 < Svar ω}
    have hB1_m : MeasurableSet B1 := hS_meas measurableSet_Ioi
    change (P[B1 | E1]).toReal ≤ 391 / 1000
    rw [ProbabilityTheory.cond_apply hE1_m P B1, ENNReal.toReal_mul, ENNReal.toReal_inv,
      ← measureReal_def, ← measureReal_def]
    have hPE1_pos : 0 < P.real E1 := by rw [hpmf_all 1]; exact hp1_pos
    rw [inv_mul_le_iff₀ hPE1_pos]
    let Em1 : Set Ωveh := {ω₁ | ⌊(Ψth ω₁ (cartesianSectorRegion cxRs cxGamma)).toNNReal⌋₊ = 1}
    let Em1_le : Set Ωveh := Em1 ∩ {ω₁ | nthNearestDetectableDist (Ψth ω₁) cxGamma 1 ≤
      ENNReal.ofReal (9 / 20)}
    let Em1_gt : Set Ωveh := Em1 ∩ {ω₁ | ENNReal.ofReal (9 / 20) <
      nthNearestDetectableDist (Ψth ω₁) cxGamma 1}
    have hEm1_m : MeasurableSet Em1 := hN_meas (measurableSet_singleton 1)
    have hEm1_le_m : MeasurableSet Em1_le :=
      hEm1_m.inter (measurableSet_le hR_meas measurable_const)
    have hEm1_gt_m : MeasurableSet Em1_gt :=
      hEm1_m.inter (measurableSet_lt measurable_const hR_meas)
    have h_part : Em1 = Em1_le ∪ Em1_gt := by
      ext ω₁; simp only [Em1_le, Em1_gt, mem_union, mem_inter_iff, mem_ofPred_eq]
      exact ⟨fun h ↦ (le_or_gt _ _).imp (fun hl ↦ ⟨h, hl⟩) (fun hg ↦ ⟨h, hg⟩),
        fun h ↦ h.elim And.left And.left⟩
    have h_disj : Disjoint Em1_le Em1_gt := by
      refine Set.disjoint_left.mpr fun ω₁ h1 h2 ↦ ?_
      simp only [Em1_le, Em1_gt, mem_inter_iff, mem_ofPred_eq] at h1 h2
      exact not_lt.mpr h1.2 h2.2
    have h_eb_split : P (E1 ∩ B1) =
        (∫⁻ ω₁ in Em1_le, (Pch {p : ℝ × Ωuav |
          t1 < downlinkSINR cxPt cxGc p.1
            (slantDist (nthNearestDetectableDist (Ψth ω₁) cxGamma 1).toReal cxH)
            cxAlpha cxKappaF
            (ennrealAggregateInterference M cxA cxB cxH cxPt cxGc cxAlpha cxKappaF (0, 0)
              (nthNearestDetectableDist (Ψth ω₁) cxGamma 1).toReal p.2).toReal cxN0}) ∂Pveh) +
        (∫⁻ ω₁ in Em1_gt, (Pch {p : ℝ × Ωuav |
          t1 < downlinkSINR cxPt cxGc p.1
            (slantDist (nthNearestDetectableDist (Ψth ω₁) cxGamma 1).toReal cxH)
            cxAlpha cxKappaF
            (ennrealAggregateInterference M cxA cxB cxH cxPt cxGc cxAlpha cxKappaF (0, 0)
              (nthNearestDetectableDist (Ψth ω₁) cxGamma 1).toReal p.2).toReal cxN0}) ∂Pveh) := by
      have hEB1_m : MeasurableSet (E1 ∩ B1) := hE1_m.inter hB1_m
      rw [Measure.prod_apply hEB1_m, ← lintegral_indicator hEm1_le_m,
        ← lintegral_indicator hEm1_gt_m]
      have h_eq : (fun ω₁ : Ωveh ↦ Pch (Prod.mk ω₁ ⁻¹' (E1 ∩ B1))) = fun ω₁ ↦
          Em1_le.indicator (fun ω₁' ↦ Pch {p : ℝ × Ωuav |
            t1 < downlinkSINR cxPt cxGc p.1
              (slantDist (nthNearestDetectableDist (Ψth ω₁') cxGamma 1).toReal cxH)
              cxAlpha cxKappaF
              (ennrealAggregateInterference M cxA cxB cxH cxPt cxGc cxAlpha cxKappaF (0, 0)
                (nthNearestDetectableDist (Ψth ω₁') cxGamma 1).toReal p.2).toReal cxN0}) ω₁ +
          Em1_gt.indicator (fun ω₁' ↦ Pch {p : ℝ × Ωuav |
            t1 < downlinkSINR cxPt cxGc p.1
              (slantDist (nthNearestDetectableDist (Ψth ω₁') cxGamma 1).toReal cxH)
              cxAlpha cxKappaF
              (ennrealAggregateInterference M cxA cxB cxH cxPt cxGc cxAlpha cxKappaF (0, 0)
                (nthNearestDetectableDist (Ψth ω₁') cxGamma 1).toReal p.2).toReal cxN0}) ω₁ := by
        ext ω₁
        by_cases h1 : ω₁ ∈ Em1
        · have hpre : Prod.mk ω₁ ⁻¹' (E1 ∩ B1) = {p : ℝ × Ωuav |
              t1 < downlinkSINR cxPt cxGc p.1
                (slantDist (nthNearestDetectableDist (Ψth ω₁) cxGamma 1).toReal cxH)
                cxAlpha cxKappaF
                (ennrealAggregateInterference M cxA cxB cxH cxPt cxGc cxAlpha cxKappaF (0, 0)
                  (nthNearestDetectableDist (Ψth ω₁) cxGamma 1).toReal p.2).toReal cxN0} := by
            ext p
            simp only [mem_preimage, mem_inter_iff, mem_ofPred_eq, E1, B1,
              L, Svar, actualVehicleSINR_def]
            exact ⟨fun ⟨_, hp⟩ ↦ hp, fun hp ↦ ⟨h1, hp⟩⟩
          rw [hpre]
          rcases le_or_gt (nthNearestDetectableDist (Ψth ω₁) cxGamma 1) (ENNReal.ofReal (9 / 20))
            with hle | hgt
          · have hmem_le : ω₁ ∈ Em1_le := ⟨h1, hle⟩
            have hnmem_gt : ω₁ ∉ Em1_gt := by rintro ⟨_, h⟩; exact not_lt.mpr hle h
            rw [indicator_of_mem hmem_le, indicator_of_notMem hnmem_gt, add_zero]
          · have hnmem_le : ω₁ ∉ Em1_le := by rintro ⟨_, h⟩; exact not_lt.mpr h hgt
            have hmem_gt : ω₁ ∈ Em1_gt := ⟨h1, hgt⟩
            rw [indicator_of_notMem hnmem_le, indicator_of_mem hmem_gt, zero_add]
        · have hpre : Prod.mk ω₁ ⁻¹' (E1 ∩ B1) = ∅ := by
            ext p
            simp only [mem_preimage, mem_inter_iff, mem_ofPred_eq, mem_empty_iff_false, iff_false,
              not_and, E1, L, Em1] at h1 ⊢
            exact fun hL _ ↦ h1 hL
          have hnmem_le : ω₁ ∉ Em1_le := by rintro ⟨h, _⟩; exact h1 h
          have hnmem_gt : ω₁ ∉ Em1_gt := by rintro ⟨h, _⟩; exact h1 h
          rw [hpre, measure_empty, indicator_of_notMem hnmem_le,
            indicator_of_notMem hnmem_gt, add_zero]
      have hfn_eq : (fun ω₁' : Ωveh ↦ Pch {p : ℝ × Ωuav |
          t1 < downlinkSINR cxPt cxGc p.1
            (slantDist (nthNearestDetectableDist (Ψth ω₁') cxGamma 1).toReal cxH)
            cxAlpha cxKappaF
            (ennrealAggregateInterference M cxA cxB cxH cxPt cxGc cxAlpha cxKappaF (0, 0)
              (nthNearestDetectableDist (Ψth ω₁') cxGamma 1).toReal p.2).toReal cxN0}) =
          fun ω₁' ↦ Pch (Prod.mk ω₁' ⁻¹' B1) := by
        ext ω₁'; congr 1; ext p; simp [B1, Svar, actualVehicleSINR_def]
      rw [h_eq, lintegral_add_left]
      exact Measurable.indicator (hfn_eq ▸ measurable_measure_prodMk_left hB1_m) hEm1_le_m
    have h_le_part : (∫⁻ ω₁ in Em1_le, (Pch {p : ℝ × Ωuav |
          t1 < downlinkSINR cxPt cxGc p.1
            (slantDist (nthNearestDetectableDist (Ψth ω₁) cxGamma 1).toReal cxH)
            cxAlpha cxKappaF
            (ennrealAggregateInterference M cxA cxB cxH cxPt cxGc cxAlpha cxKappaF (0, 0)
              (nthNearestDetectableDist (Ψth ω₁) cxGamma 1).toReal p.2).toReal cxN0}) ∂Pveh) ≤
        Pveh Em1_le := by
      calc ∫⁻ ω₁ in Em1_le, _ ∂Pveh
          ≤ ∫⁻ _ in Em1_le, (1 : ℝ≥0∞) ∂Pveh :=
            setLIntegral_mono_ae aemeasurable_const (ae_of_all _ fun _ _ ↦ prob_le_one)
        _ = Pveh Em1_le := by rw [setLIntegral_const, one_mul]
    have h_gt_part : (∫⁻ ω₁ in Em1_gt, (Pch {p : ℝ × Ωuav |
          t1 < downlinkSINR cxPt cxGc p.1
            (slantDist (nthNearestDetectableDist (Ψth ω₁) cxGamma 1).toReal cxH)
            cxAlpha cxKappaF
            (ennrealAggregateInterference M cxA cxB cxH cxPt cxGc cxAlpha cxKappaF (0, 0)
              (nthNearestDetectableDist (Ψth ω₁) cxGamma 1).toReal p.2).toReal cxN0}) ∂Pveh) ≤
        ENNReal.ofReal (1 / 1000 : ℝ) * Pveh Em1_gt := by
      have hae_fin : ∀ᵐ ω₁ ∂Pveh, ω₁ ∈ Em1_gt →
          (nthNearestDetectableDist (Ψth ω₁) cxGamma 1) ≠ ⊤ := by
        have hae_S3 := hCox.ae_exists_eq_natCast (measurableSet_cartesianSectorRegion cxRs cxGamma)
          (ae_mplpLosIntensity_cartesianSectorRegion_lt_top ha0 cxRs_pos.le cxGamma_pos
            cxGamma_lt_pi hΦh hΦv)
        have hae_r1 := hCox.ae_exists_eq_natCast (measurableSet_cartesianSectorRegion (cxRs + 1)
            cxGamma)
          (ae_mplpLosIntensity_cartesianSectorRegion_lt_top ha0 (by linarith [cxRs_pos])
            cxGamma_pos cxGamma_lt_pi hΦh hΦv)
        filter_upwards [hae_S3, hae_r1] with ω₁ ⟨n3, hn3⟩ ⟨m1, hm1⟩ hmem
        have hmem' : ω₁ ∈ Em1 ∧ ENNReal.ofReal (9 / 20) <
            nthNearestDetectableDist (Ψth ω₁) cxGamma 1 := hmem
        have hS3_1 : Ψth ω₁ (cartesianSectorRegion cxRs cxGamma) = 1 := by
          have hfl : ⌊(Ψth ω₁ (cartesianSectorRegion cxRs cxGamma)).toNNReal⌋₊ = 1 := hmem'.1
          rw [hn3] at hfl
          have : n3 = 1 := by simpa using hfl
          rw [hn3, this, Nat.cast_one]
        have hlt_top : Ψth ω₁ (cartesianSectorRegion (cxRs + 1) cxGamma) < ∞ :=
          hm1 ▸ ENNReal.natCast_lt_top m1
        have hle_rs : nthNearestDetectableDist (Ψth ω₁) cxGamma 1 ≤ ENNReal.ofReal cxRs :=
          (nthNearestDetectableDist_le_ofReal_iff cxRs_pos.le hlt_top).mpr
            (by rw [hS3_1]; norm_num)
        exact (hle_rs.trans_lt ENNReal.ofReal_lt_top).ne
      calc ∫⁻ ω₁ in Em1_gt, _ ∂Pveh
          ≤ ∫⁻ _ in Em1_gt, ENNReal.ofReal (1 / 1000 : ℝ) ∂Pveh := by
            refine setLIntegral_mono_ae aemeasurable_const ?_
            filter_upwards [hae_fin] with ω₁ hfin hmem
            have hmem' : ω₁ ∈ Em1 ∧ ENNReal.ofReal (9 / 20) <
                nthNearestDetectableDist (Ψth ω₁) cxGamma 1 := hmem
            have hr_gt : (9 / 20 : ℝ) < (nthNearestDetectableDist (Ψth ω₁) cxGamma 1).toReal :=
              (ENNReal.ofReal_lt_iff_lt_toReal (by norm_num) (hfin hmem)).mp hmem'.2
            exact hslice_prob ω₁ t1 (1 / 1000) (by norm_num) fun I hI ↦ cx_tail_L1_r_ge hr_gt I hI
        _ = ENNReal.ofReal (1 / 1000 : ℝ) * Pveh Em1_gt := by rw [setLIntegral_const]
    have hsum_enn : P (E1 ∩ B1) ≤ Pveh Em1_le + ENNReal.ofReal (1 / 1000 : ℝ) * Pveh Em1 := by
      have hsub : Pveh Em1_gt ≤ Pveh Em1 := measure_mono inter_subset_left
      calc P (E1 ∩ B1) ≤ Pveh Em1_le + ENNReal.ofReal (1 / 1000 : ℝ) * Pveh Em1_gt :=
            h_eb_split.le.trans (add_le_add h_le_part h_gt_part)
        _ ≤ Pveh Em1_le + ENNReal.ofReal (1 / 1000 : ℝ) * Pveh Em1 := by gcongr
    have hto := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _,
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)⟩) hsum_enn
    rw [ENNReal.toReal_add (measure_ne_top _ _) (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (measure_ne_top _ _)), ENNReal.toReal_mul, ENNReal.toReal_ofReal (by norm_num)] at hto
    have hEm1_le_bnd : Pveh.real Em1_le ≤ (39 / 100 : ℝ) * pLoad 1 :=
      cx_prob_L_eq_1_R1_le_r1 hind hΦh hΦv hCox
    have hPE1_eq : P.real E1 = Pveh.real Em1 := by
      rw [show E1 = Prod.fst ⁻¹' Em1 from rfl, measureReal_def,
        ← Measure.map_apply measurable_fst hEm1_m, hfst, ← measureReal_def]
    have hEm1_eq : Pveh.real Em1 = pLoad 1 := by rw [← hPE1_eq]; exact hpmf_all 1
    change P.real (E1 ∩ B1) ≤ P.real E1 * (391 / 1000 : ℝ)
    rw [measureReal_def]
    calc (P (E1 ∩ B1)).toReal
        ≤ Pveh.real Em1_le + (1 / 1000 : ℝ) * Pveh.real Em1 := by simpa [measureReal_def] using hto
      _ ≤ (39 / 100 : ℝ) * pLoad 1 + (1 / 1000 : ℝ) * pLoad 1 := by linarith
      _ = P.real E1 * (391 / 1000 : ℝ) := by rw [hpmf_all 1]; ring
  have h1 : pcExact 1 t1 < kthVehicleCoverageProb cxA cxB cxH cxGamma (cxLamL : ℝ) (cxLamV : ℝ)
      cxLamU pa cxPt cxGc cxAlpha cxKappaF cxN0 1 cxRs t1 := by
    have hcov := cx_kthCoverage_ge
    linarith
  have hc := cond_cox_downlinkRate_gt_eq (α := cxAlpha) (κf := cxKappaF) ha0 cxB (le_refl 1) hH0
    cxGamma_pos cxGamma_lt_pi cxRs_pos cxLamL_pos cxLamV_pos hlamU0 hpa0 hPt0 hGc0 cxN0_pos hB0
    (Or.inl (by rw [cxKappaF_def]; norm_num)) hind hΦh hΦv hCox hM cxTau
  have htyp_lt : P.real {ω | 1 ≤ L ω ∧ cxTau < downlinkRate cxBw (L ω) (Svar ω)} <
      typicalKthVehicleRateCoverageDisplay cxA cxB cxH cxGamma (cxLamL : ℝ) (cxLamV : ℝ)
        cxLamU pa cxPt cxGc cxAlpha cxKappaF cxN0 cxRs cxBw 1 cxTau := by
    rw [show P.real {ω | 1 ≤ L ω ∧ cxTau < downlinkRate cxBw (L ω) (Svar ω)} =
        typicalKthVehicleRateCoverage pLoad pcExact cxBw 1 cxTau from hc.2.2.2.1]
    rw [typicalKthVehicleRateCoverage_def, typicalKthVehicleRateCoverageDisplay_def]
    have hhas : HasSum pLoad 1 :=
      hasSum_sectorLoadPMF ha0 cxB cxH cxRs_pos.le cxGamma_pos cxGamma_lt_pi
        (NNReal.coe_nonneg cxLamL) (NNReal.coe_nonneg cxLamV)
    have hsumm_load : Summable (fun j : ℕ ↦ pLoad (j + 1)) :=
      ((hasSum_nat_add_iff' 1).mpr hhas).summable
    have hpc_bnd : ∀ m t, 0 ≤ pcExact m t ∧ pcExact m t ≤ 1 := fun m t ↦
      ⟨measureReal_nonneg, measureReal_le_one⟩
    have hsumm_exact : Summable fun j : ℕ ↦
        pLoad (j + 1) * pcExact (j + 1) (rateThresholdSINR cxBw cxTau (j + 1)) :=
      summable_pLoad_mul_pc (fun m ↦ (hpmf_pos m).le) hhas fun j ↦ by
        rw [abs_of_nonneg (hpc_bnd _ _).1]; exact (hpc_bnd _ _).2
    have hsumm_disp : Summable fun j : ℕ ↦
        pLoad (j + 1) * kthVehicleCoverageProb cxA cxB cxH cxGamma (cxLamL : ℝ) (cxLamV : ℝ)
          cxLamU pa cxPt cxGc cxAlpha cxKappaF cxN0 (j + 1) cxRs
          (rateThresholdSINR cxBw cxTau (j + 1)) :=
      summable_sectorLoadPMF_mul_kthVehicleCoverageProb ha0 cxB cxAlpha cxKappaF (le_refl 1) hH0
        cxGamma_pos cxGamma_lt_pi (NNReal.coe_nonneg _) (NNReal.coe_nonneg _) hlamU0 hpa0 hPt0 hGc0
        cxN0_pos.le cxRs_pos.le hB0 (by rw [cxTau_def]; norm_num)
    have hexact_split :
        (∑' j : ℕ, pLoad (j + 1) * pcExact (j + 1) (rateThresholdSINR cxBw cxTau (j + 1))) =
          pLoad 1 * pcExact 1 t1 +
            ∑' j : ℕ, pLoad (j + 2) * pcExact (j + 2) (rateThresholdSINR cxBw cxTau (j + 2)) :=
      hsumm_exact.tsum_eq_zero_add
    have hdisp_split :
        (∑' j : ℕ, pLoad (j + 1) *
            kthVehicleCoverageProb cxA cxB cxH cxGamma (cxLamL : ℝ) (cxLamV : ℝ)
              cxLamU pa cxPt cxGc cxAlpha cxKappaF cxN0 (j + 1) cxRs
              (rateThresholdSINR cxBw cxTau (j + 1))) =
          pLoad 1 * kthVehicleCoverageProb cxA cxB cxH cxGamma (cxLamL : ℝ) (cxLamV : ℝ)
              cxLamU pa cxPt cxGc cxAlpha cxKappaF cxN0 1 cxRs t1 +
            ∑' j : ℕ, pLoad (j + 2) *
              kthVehicleCoverageProb cxA cxB cxH cxGamma (cxLamL : ℝ) (cxLamV : ℝ)
                cxLamU pa cxPt cxGc cxAlpha cxKappaF cxN0 (j + 2) cxRs
                (rateThresholdSINR cxBw cxTau (j + 2)) :=
      hsumm_disp.tsum_eq_zero_add
    have hsumm_tail_exact : Summable fun j : ℕ ↦
        pLoad (j + 2) * pcExact (j + 2) (rateThresholdSINR cxBw cxTau (j + 2)) :=
      (summable_nat_add_iff 1).mpr hsumm_exact
    have hsumm_tail_bound : Summable fun j : ℕ ↦ pLoad (j + 2) * (1000 / 2718 : ℝ) ^ 250 :=
      ((summable_nat_add_iff 1).mpr hsumm_load).mul_right _
    have htail_exact_le :
        (∑' j : ℕ, pLoad (j + 2) * pcExact (j + 2) (rateThresholdSINR cxBw cxTau (j + 2))) ≤
          (1000 / 2718 : ℝ) ^ 250 := by
      have h1 :
          (∑' j : ℕ, pLoad (j + 2) * pcExact (j + 2) (rateThresholdSINR cxBw cxTau (j + 2))) ≤
          ∑' j : ℕ, pLoad (j + 2) * (1000 / 2718 : ℝ) ^ 250 :=
        hsumm_tail_exact.tsum_le_tsum
          (fun j ↦ mul_le_mul_of_nonneg_left (hpc_m_ub (j + 2) (by omega)) (hpmf_pos _).le)
          hsumm_tail_bound
      have hsum_le1 : ∑' j : ℕ, pLoad (j + 2) ≤ 1 := by
        have htail_sum : ∑' j : ℕ, pLoad (j + 2) = 1 - pLoad 0 - pLoad 1 := by
          have hs2 := ((hasSum_nat_add_iff' 2).mpr hhas).tsum_eq
          simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at hs2
          linarith
        linarith [(hpmf_pos 0).le, hp1_pos.le]
      rw [tsum_mul_right] at h1
      exact h1.trans (mul_le_of_le_one_left (by positivity) hsum_le1)
    have htail_disp_nn :
        0 ≤ ∑' j : ℕ, pLoad (j + 2) *
          kthVehicleCoverageProb cxA cxB cxH cxGamma (cxLamL : ℝ) (cxLamV : ℝ)
            cxLamU pa cxPt cxGc cxAlpha cxKappaF cxN0 (j + 2) cxRs
            (rateThresholdSINR cxBw cxTau (j + 2)) := by
      refine tsum_nonneg fun j ↦ mul_nonneg (hpmf_pos _).le ?_
      refine (kthVehicleCoverageProb_mem_Icc ha0 cxB cxAlpha cxKappaF (by omega) hH0 cxGamma_pos
        cxGamma_lt_pi (NNReal.coe_nonneg _) (NNReal.coe_nonneg _) hlamU0 hpa0 hPt0 hGc0 cxN0_pos.le
        cxRs_pos.le ?_).1
      rw [rateThresholdSINR_def, cxBw_def, cxTau_def, sub_nonneg]
      exact Real.one_le_rpow one_le_two (by positivity)
    have hp1_lb : (1505 / 100 : ℝ) * (10000 / 27183 : ℝ) ^ 216 ≤ pLoad 1 :=
      cx_p1_rs_pos_and_lb.2
    have hnum_gap : (1000 / 2718 : ℝ) ^ 250 <
        (72 / 100 - 391 / 1000 : ℝ) * ((1505 / 100 : ℝ) * (10000 / 27183 : ℝ) ^ 216) := by
      norm_num
    have hgap : pLoad 1 * (391 / 1000 : ℝ) + (1000 / 2718 : ℝ) ^ 250 <
        pLoad 1 * (72 / 100 : ℝ) := by
      nlinarith
    have hleft_le :
        (∑' j : ℕ, pLoad (j + 1) * pcExact (j + 1) (rateThresholdSINR cxBw cxTau (j + 1))) ≤
          pLoad 1 * (391 / 1000 : ℝ) + (1000 / 2718 : ℝ) ^ 250 := by
      rw [hexact_split]
      exact add_le_add (mul_le_mul_of_nonneg_left hpc1_ub hp1_pos.le) htail_exact_le
    have hright_ge : pLoad 1 * (72 / 100 : ℝ) ≤
        ∑' j : ℕ, pLoad (j + 1) *
          kthVehicleCoverageProb cxA cxB cxH cxGamma (cxLamL : ℝ) (cxLamV : ℝ)
            cxLamU pa cxPt cxGc cxAlpha cxKappaF cxN0 (j + 1) cxRs
            (rateThresholdSINR cxBw cxTau (j + 1)) := by
      rw [hdisp_split]
      have h1_ge : pLoad 1 * (72 / 100 : ℝ) ≤
          pLoad 1 * kthVehicleCoverageProb cxA cxB cxH cxGamma (cxLamL : ℝ) (cxLamV : ℝ)
            cxLamU pa cxPt cxGc cxAlpha cxKappaF cxN0 1 cxRs t1 :=
        mul_le_mul_of_nonneg_left cx_kthCoverage_ge hp1_pos.le
      linarith
    linarith
  have hhas : HasSum pLoad 1 :=
    hasSum_sectorLoadPMF ha0 cxB cxH cxRs_pos.le cxGamma_pos cxGamma_lt_pi
      (NNReal.coe_nonneg cxLamL) (NNReal.coe_nonneg cxLamV)
  have hshift : ∑' j : ℕ, pLoad (j + 1) = 1 - pLoad 0 := by
    simpa using ((hasSum_nat_add_iff' 1).mpr hhas).tsum_eq
  have htail_pos : 0 < 1 - pLoad 0 := by
    have hsumm : Summable (fun j : ℕ ↦ pLoad (j + 1)) :=
      ((hasSum_nat_add_iff' 1).mpr hhas).summable
    rw [← hshift]
    exact lt_of_lt_of_le hp1_pos (hsumm.le_tsum 0 fun j _ ↦ (hpmf_pos _).le)
  have hkth_lt :
      (P[| {ω | nthNearestDetectableDist (Ψth ω.1) cxGamma 1 ≤ ENNReal.ofReal cxRs}]).real
          {ω | cxTau < downlinkRate cxBw (L ω) (Svar ω)} <
        kthVehicleRateCoverageDisplay cxA cxB cxH cxGamma (cxLamL : ℝ) (cxLamV : ℝ) cxLamU pa
          cxPt cxGc cxAlpha cxKappaF cxN0 cxRs cxBw 1 cxTau := by
    have htyp_lt' := htyp_lt
    rw [hc.2.2.2.1, typicalKthVehicleRateCoverage_def] at htyp_lt'
    rw [typicalKthVehicleRateCoverageDisplay_def] at htyp_lt'
    rw [hc.2.1, kthVehicleRateCoverage_def, kthVehicleRateCoverageDisplay_def]
    have hshift' :
        (∑' j : ℕ, sectorLoadPMF cxA cxB cxH cxGamma (cxLamL : ℝ) (cxLamV : ℝ) (j + 1) cxRs) =
          1 - pLoad 0 := hshift
    rw [hshift']
    exact mul_lt_mul_of_pos_left htyp_lt' (one_div_pos.mpr htail_pos)
  have hnear_lt :
      (P[| {ω | nthNearestDetectableDist (Ψth ω.1) cxGamma 1 ≤ ENNReal.ofReal cxRs}]).real
          {ω | cxTau < downlinkRate cxBw (L ω) (Svar ω)} <
        nearestVehicleRateCoverageDisplay cxA cxB cxH cxGamma (cxLamL : ℝ) (cxLamV : ℝ) cxLamU pa
          cxPt cxGc cxAlpha cxKappaF cxN0 cxRs cxBw cxTau := by
    rw [hc.2.2.1 rfl, nearestVehicleRateCoverage_def, nearestVehicleRateCoverageDisplay_def]
    have h1 := hkth_lt
    have hshift' :
        (∑' j : ℕ, sectorLoadPMF cxA cxB cxH cxGamma (cxLamL : ℝ) (cxLamV : ℝ) (j + 1) cxRs) =
          1 - pLoad 0 := hshift
    rw [hc.2.1, kthVehicleRateCoverage_def, kthVehicleRateCoverageDisplay_def, hshift'] at h1
    exact h1
  exact ⟨h1, hnear_lt, hkth_lt, htyp_lt⟩

/-- **Canonical genuine-carrier existence witness for the rate-coverage counterexample:**
constructs a joint probability space `P = Pveh.prod ((expMeasure 1).prod Puav)` carrying
independent 1D road PPPs `Φh, Φv`, the MPLP-PPP vehicle Cox process `Ψ` and its LoS-thinned Cox
process `Ψth`, Rayleigh fading `expMeasure 1`, and active-thinned marked interfering UAV PPP `M`
simultaneously satisfying all stochastic-geometry model predicates and all four strict
counterexample inequalities of `rateCoverage_display_counterexample_of_cox`. -/
theorem exists_rateCoverage_display_counterexample :
    let pa := uavActivationProb cxA cxB cxH (cxLamL : ℝ) (cxLamV : ℝ) cxRs
    ∃ (Ωveh Ωuav : Type) (_ : MeasurableSpace Ωveh) (_ : MeasurableSpace Ωuav)
      (Pveh : Measure Ωveh) (Puav : Measure Ωuav)
      (Φh Φv : Ωveh → Measure ℝ) (Ψ Ψth : Ωveh → Measure (ℝ × ℝ))
      (M : Ωuav → Measure ((ℝ × ℝ) × InterfererMark))
      (P : Measure (Ωveh × ℝ × Ωuav)),
      IsProbabilityMeasure Pveh ∧ IsProbabilityMeasure Puav ∧ IsProbabilityMeasure P ∧
      IndepFun Φh Φv Pveh ∧
      TauCeti.Probability.IsPoissonRandomMeasure Pveh Φh ((cxLamL : ℝ≥0∞) • volume) ∧
      TauCeti.Probability.IsPoissonRandomMeasure Pveh Φv ((cxLamL : ℝ≥0∞) • volume) ∧
      IsCoxProcess Pveh Ψ (fun ω ↦ mplpVehicleIntensity cxLamV (Φh ω) (Φv ω)) ∧
      IsCoxProcess Pveh Ψth (fun ω ↦ mplpLosIntensity cxA cxB cxH cxLamV (Φh ω) (Φv ω)) ∧
      (∀ ω A, Ψth ω A ≤ Ψ ω A) ∧
      TauCeti.Probability.IsPoissonRandomMeasure Puav M
        ((ENNReal.ofReal (effectiveInterfererDensity cxGamma cxLamU pa) •
          (volume : Measure (ℝ × ℝ))).prod interfererMarkLaw) ∧
      P = Pveh.prod ((expMeasure 1).prod Puav) ∧
      let L : Ωveh × ℝ × Ωuav → ℕ :=
        fun ω ↦ ⌊(Ψth ω.1 (cartesianSectorRegion cxRs cxGamma)).toNNReal⌋₊
      let Svar : Ωveh × ℝ × Ωuav → ℝ :=
        actualVehicleSINR Ψth M cxA cxB cxH cxGamma cxPt cxGc cxAlpha cxKappaF cxN0 1
      let pcExact : ℕ → ℝ → ℝ := fun m t ↦ (P[| {ω | L ω = m}]).real {ω | t < Svar ω}
      let t1 := rateThresholdSINR cxBw cxTau 1
      pcExact 1 t1 < kthVehicleCoverageProb cxA cxB cxH cxGamma (cxLamL : ℝ) (cxLamV : ℝ) cxLamU
          pa cxPt cxGc cxAlpha cxKappaF cxN0 1 cxRs t1 ∧
        (P[| {ω | nthNearestDetectableDist (Ψth ω.1) cxGamma 1 ≤
            ENNReal.ofReal cxRs}]).real {ω | cxTau < downlinkRate cxBw (L ω) (Svar ω)} <
          nearestVehicleRateCoverageDisplay cxA cxB cxH cxGamma (cxLamL : ℝ) (cxLamV : ℝ)
            cxLamU pa cxPt cxGc cxAlpha cxKappaF cxN0 cxRs cxBw cxTau ∧
        (P[| {ω | nthNearestDetectableDist (Ψth ω.1) cxGamma 1 ≤
            ENNReal.ofReal cxRs}]).real {ω | cxTau < downlinkRate cxBw (L ω) (Svar ω)} <
          kthVehicleRateCoverageDisplay cxA cxB cxH cxGamma (cxLamL : ℝ) (cxLamV : ℝ) cxLamU pa
            cxPt cxGc cxAlpha cxKappaF cxN0 cxRs cxBw 1 cxTau ∧
        P.real {ω | 1 ≤ L ω ∧ cxTau < downlinkRate cxBw (L ω) (Svar ω)} <
          typicalKthVehicleRateCoverageDisplay cxA cxB cxH cxGamma (cxLamL : ℝ) (cxLamV : ℝ)
            cxLamU pa cxPt cxGc cxAlpha cxKappaF cxN0 cxRs cxBw 1 cxTau := by
  have ha0 : (0 : ℝ) ≤ cxA := by rw [cxA_def]; norm_num
  set pa := uavActivationProb cxA cxB cxH (cxLamL : ℝ) (cxLamV : ℝ) cxRs
  obtain ⟨Ωveh, _, Pveh, Φh, Φv, Ψ, Ψth, hPveh, hind, hΦh, hΦv, hCoxPsi, hCox, hsub, _⟩ :=
    exists_omniVehicleCount_realization cxLamL cxLamV ha0 cxB cxH cxRs_pos.le
  let Λs : Measure (ℝ × ℝ) :=
    ENNReal.ofReal (effectiveInterfererDensity cxGamma cxLamU pa) • (volume : Measure (ℝ × ℝ))
  have : SigmaFinite Λs :=
    ⟨⟨⟨spanningSets volume, fun _ ↦ trivial, fun n ↦ by
      rw [smul_apply, smul_eq_mul]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_spanningSets_lt_top volume n),
      iUnion_spanningSets volume⟩⟩⟩
  let Λm : Measure ((ℝ × ℝ) × InterfererMark) := Λs.prod interfererMarkLaw
  let Ωuav := Measure ((ℝ × ℝ) × InterfererMark)
  let Puav : Measure Ωuav := Λm.poissonLaw
  have hM : TauCeti.Probability.IsPoissonRandomMeasure Puav id Λm :=
    TauCeti.Probability.isPoissonRandomMeasure_poissonLaw Λm
  have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  have : IsProbabilityMeasure Puav := hM.isProbabilityMeasure
  let P : Measure (Ωveh × ℝ × Ωuav) := Pveh.prod ((expMeasure 1).prod Puav)
  obtain ⟨h1, hnear_lt, hkth_lt, htyp_lt⟩ :=
    rateCoverage_display_counterexample_of_cox hind hΦh hΦv hCox hM
  exact ⟨Ωveh, Ωuav, inferInstance, inferInstance, Pveh, Puav, Φh, Φv, Ψ, Ψth, id, P,
    hPveh, inferInstance, inferInstance, hind, hΦh, hΦv, hCoxPsi, hCox, hsub, hM, rfl,
    h1, hnear_lt, hkth_lt, htyp_lt⟩

end Papers.arxiv_2606_28940
