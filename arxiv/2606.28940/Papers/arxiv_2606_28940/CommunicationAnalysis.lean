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

public import Mathlib.Probability.ConditionalProbability
public import Papers.arxiv_2606_28940.DistanceDistribution
public import Papers.arxiv_2606_28940.InterferenceAnalysis

import Mathlib.MeasureTheory.Function.Floor

/-!
# Downlink SINR Coverage Probability and Multi-User Rate Coverage

This module formalizes Section IV (Theorems 5–6 and Corollaries 6.1–6.2) and Appendices E–F of
`arXiv:2606.28940v1` under standard Lean axioms (importing Theorem 4, Remark 5, and Appendix D
from `InterferenceAnalysis.lean`, and order-statistic distance laws from
`DistanceDistribution.lean`):

1. **Theorem 5 & Appendix E**: conditional downlink SINR coverage
   probability given serving distance $R_k = r$ under Rayleigh fading $h_{\mathrm{o}} \sim
   \mathrm{Exp}(1)$, interval integrability against $f_{R_k}$, and genuine conditional-probability
   derivation (`ProbabilityTheory.cond`) on the joint sensing-fading-interference product space.
2. **Theorem 6, Corollaries 6.1–6.2 & Appendix F**: summability guards for
   series over sector load, literal displayed rate coverage series
   `nearestVehicleRateCoverageDisplay`, `kthVehicleRateCoverageDisplay`,
   `typicalKthVehicleRateCoverageDisplay`, exact rate coverage `nearestVehicleRateCoverage`,
   `kthVehicleRateCoverage`, `typicalKthVehicleRateCoverage`, conditional-probability derivation
   over the disjoint sector-load partition evaluated on `actualVehicleSINR` on the LoS-thinned
   MPLP-PPP Cox process, and canonical joint inhabitation simultaneously realizing Theorems 3–6
   and Corollaries 3.1–3.6 and 6.1–6.2.

## Main declarations

- `Papers.arxiv_2606_28940.measureReal_sinr_gt_given_interference`,
  `Papers.arxiv_2606_28940.condCoverageProbGivenDist`,
  `Papers.arxiv_2606_28940.condCoverageProbGivenDistDisplay`,
  `Papers.arxiv_2606_28940.condCoverageProbGivenDist_mem_Ioc`,
  `Papers.arxiv_2606_28940.intervalIntegrable_condCoverageProb_mul_pdf`,
  `Papers.arxiv_2606_28940.kthVehicleCoverageProb`,
  `Papers.arxiv_2606_28940.kthVehicleCoverageProbDisplay`,
  `Papers.arxiv_2606_28940.kthVehicleCoverageProb_eq_display_of_mul_eq_one`,
  `Papers.arxiv_2606_28940.cond_downlinkSINR_gt_eq_kthVehicleCoverageProb`:
  Theorem 5 and Appendix E conditional-probability derivation.
- `Papers.arxiv_2606_28940.nearestVehicleRateCoverageDisplay`,
  `Papers.arxiv_2606_28940.kthVehicleRateCoverageDisplay`,
  `Papers.arxiv_2606_28940.typicalKthVehicleRateCoverageDisplay`,
  `Papers.arxiv_2606_28940.nearestVehicleRateCoverage`,
  `Papers.arxiv_2606_28940.kthVehicleRateCoverage`,
  `Papers.arxiv_2606_28940.typicalKthVehicleRateCoverage`,
  `Papers.arxiv_2606_28940.summable_pLoad_mul_pc`,
  `Papers.arxiv_2606_28940.summable_sectorLoadPMF_mul_kthVehicleCoverageProb`,
  `Papers.arxiv_2606_28940.kthVehicleRateCoverage_one_eq_nearestVehicleRateCoverage`,
  `Papers.arxiv_2606_28940.typicalKthVehicleRateCoverage_eq_mul`,
  `Papers.arxiv_2606_28940.typicalNearestVehicleRateCoverage_eq_mul`,
  `Papers.arxiv_2606_28940.actualVehicleSINR`,
  `Papers.arxiv_2606_28940.cond_cox_downlinkRate_gt_eq`,
  `Papers.arxiv_2606_28940.exists_joint_sensing_comm_realization`:
  Theorem 6, Corollaries 6.1–6.2, Appendix F, and joint stochastic inhabitation.

## Source correspondence

- `uav_isac_f.tex` (`arXiv:2606.28940v1`):
  Section IV, lines 1051–1108 (Theorem 5 `\label{CP}`, Theorem 6, Corollary 6.1, Corollary 6.2
  `\label{eq:eff_rc_k}`), Appendix E (`\label{proof}`, lines 1964–1999), and Appendix F
  (`\label{rcproof}`, lines 2000–2020).

## Formalization notes

See `Papers/arxiv_2606_28940/README.md#formalization-notes` (items 1, 3, and 6).
-/

public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2606_28940

/-! ### Downlink SINR coverage probability of the $k$th-nearest vehicle -/

/-- Conditioned on horizontal distance $r$ and aggregate interference $I \ge 0$ with positive
transmit power $P_{\mathrm{t}} > 0$, antenna gain $G_{\mathrm{c}} > 0$, altitude $H > 0$, and
thermal noise power $N_0 > 0$, under unit-mean exponential Rayleigh fading
$h_{\mathrm{o}} \sim \mathrm{Exp}(1)$ on the desired link, the downlink SINR exceedance
probability factorizes into thermal-noise and interference exponential factors. -/
theorem measureReal_sinr_gt_given_interference
    {Pt Gc H α κf I N0 τc r : ℝ}
    (hPt : 0 < Pt) (hGc : 0 < Gc) (hH : 0 < H)
    (hI : 0 ≤ I) (hN0 : 0 < N0) (hτc : 0 ≤ τc) :
    (expMeasure 1).real {ho : ℝ |
      τc < downlinkSINR Pt Gc ho (slantDist r H) α κf I N0} =
      Real.exp (-(τc * N0 * slantDist r H ^ α * Real.exp (κf * slantDist r H)) / (Pt * Gc)) *
        Real.exp (-(τc * slantDist r H ^ α * Real.exp (κf * slantDist r H)) / (Pt * Gc) * I) := by
  have hd : 0 < slantDist r H := slantDist_pos_of_pos_right r hH
  have hIN : 0 < I + N0 := by linarith
  have hset : {ho : ℝ | τc < downlinkSINR Pt Gc ho (slantDist r H) α κf I N0} =
      Ioi ((τc * (I + N0) * slantDist r H ^ α * Real.exp (κf * slantDist r H)) / (Pt * Gc)) := by
    ext ho; simp only [mem_ofPred_eq, mem_Ioi]; exact downlinkSINR_gt_iff hPt hGc hd hIN
  have hthresh_nonneg :
      0 ≤ (τc * (I + N0) * slantDist r H ^ α * Real.exp (κf * slantDist r H)) / (Pt * Gc) := by
    have hdα : 0 < slantDist r H ^ α := Real.rpow_pos_of_pos hd _
    positivity
  rw [hset, TauCeti.Probability.measureReal_Ioi_expMeasure one_pos,
    ite_eq_left_iff.mpr (fun h ↦ False.elim (h hthresh_nonneg)), ← Real.exp_add]
  congr 1; ring

/-- Conditional downlink SINR coverage probability $\mathbb{P}(\mathrm{SINR}_k > \tau_{\mathrm{c}}
\mid R_k = r)$ at horizontal distance $r$, evaluating `interferenceLaplaceTransform` at
$(\tau_{\mathrm{c}} d(r)^\alpha e^{\kappa_f d(r)}) / (P_{\mathrm{t}} G_{\mathrm{c}})$. -/
def condCoverageProbGivenDist (a b H γ lamU pa Pt Gc α κf N0 τc r : ℝ) : ℝ :=
  Real.exp (-(τc * N0 * slantDist r H ^ α * Real.exp (κf * slantDist r H)) / (Pt * Gc)) *
    interferenceLaplaceTransform a b H γ lamU pa Pt Gc α κf r
      ((τc * slantDist r H ^ α * Real.exp (κf * slantDist r H)) / (Pt * Gc))

/-- Defining equation for `condCoverageProbGivenDist`. -/
theorem condCoverageProbGivenDist_def (a b H γ lamU pa Pt Gc α κf N0 τc r : ℝ) :
    condCoverageProbGivenDist a b H γ lamU pa Pt Gc α κf N0 τc r =
      Real.exp (-(τc * N0 * slantDist r H ^ α * Real.exp (κf * slantDist r H)) / (Pt * Gc)) *
        interferenceLaplaceTransform a b H γ lamU pa Pt Gc α κf r
          ((τc * slantDist r H ^ α * Real.exp (κf * slantDist r H)) / (Pt * Gc)) := (rfl)

/-- Unscaled conditional coverage expression evaluating `interferenceLaplaceTransform` at
$\tau_{\mathrm{c}} d(r)^\alpha e^{\kappa_f d(r)}$ without dividing by
$P_{\mathrm{t}} G_{\mathrm{c}}$. -/
def condCoverageProbGivenDistDisplay (a b H γ lamU pa Pt Gc α κf N0 τc r : ℝ) : ℝ :=
  Real.exp (-(τc * N0 * slantDist r H ^ α * Real.exp (κf * slantDist r H)) / (Pt * Gc)) *
    interferenceLaplaceTransform a b H γ lamU pa Pt Gc α κf r
      (τc * slantDist r H ^ α * Real.exp (κf * slantDist r H))

/-- Defining equation for `condCoverageProbGivenDistDisplay`. -/
theorem condCoverageProbGivenDistDisplay_def (a b H γ lamU pa Pt Gc α κf N0 τc r : ℝ) :
    condCoverageProbGivenDistDisplay a b H γ lamU pa Pt Gc α κf N0 τc r =
      Real.exp (-(τc * N0 * slantDist r H ^ α * Real.exp (κf * slantDist r H)) / (Pt * Gc)) *
        interferenceLaplaceTransform a b H γ lamU pa Pt Gc α κf r
          (τc * slantDist r H ^ α * Real.exp (κf * slantDist r H)) := (rfl)

/-- For physical nonnegative parameters, `condCoverageProbGivenDist` lies in $(0, 1]$. -/
theorem condCoverageProbGivenDist_mem_Ioc
    {a : ℝ} (ha : 0 ≤ a) (b : ℝ) {H γ lamU pa Pt Gc : ℝ} (α κf : ℝ) {N0 τc r : ℝ}
    (hH : 0 < H) (hγ : 0 ≤ γ) (hlamU : 0 ≤ lamU) (hpa : 0 ≤ pa)
    (hPt : 0 < Pt) (hGc : 0 < Gc) (hN0 : 0 ≤ N0) (hτc : 0 ≤ τc) (hr : 0 ≤ r) :
    0 < condCoverageProbGivenDist a b H γ lamU pa Pt Gc α κf N0 τc r ∧
      condCoverageProbGivenDist a b H γ lamU pa Pt Gc α κf N0 τc r ≤ 1 := by
  have hd : 0 < slantDist r H := slantDist_pos_of_pos_right r hH
  have hdα : 0 < slantDist r H ^ α := Real.rpow_pos_of_pos hd _
  have hs : 0 ≤ (τc * slantDist r H ^ α * Real.exp (κf * slantDist r H)) / (Pt * Gc) := by
    positivity
  have hL := interferenceLaplaceTransform_mem_Ioc (b := b) (α := α) (κf := κf)
    ha hH hγ hlamU hpa hPt.le hGc.le hr hs
  have hnoise_le :
      Real.exp (-(τc * N0 * slantDist r H ^ α * Real.exp (κf * slantDist r H)) / (Pt * Gc)) ≤
        1 := by
    rw [Real.exp_le_one_iff]
    have hnum : 0 ≤ τc * N0 * slantDist r H ^ α * Real.exp (κf * slantDist r H) := by positivity
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hnum) (mul_pos hPt hGc).le
  rw [condCoverageProbGivenDist_def]
  exact ⟨mul_pos (Real.exp_pos _) hL.1,
    (mul_le_of_le_one_right (Real.exp_pos _).le hL.2).trans hnoise_le⟩

private lemma measurable_slant_factor (H α κf : ℝ) :
    Measurable fun r : ℝ ↦ slantDist r H ^ α * Real.exp (κf * slantDist r H) := by
  have hc := (continuous_slantDist H).measurable
  exact (hc.pow_const α).mul (Real.continuous_exp.measurable.comp (measurable_const.mul hc))

private lemma measurable_noise_factor (H Pt Gc α κf N0 τc : ℝ) :
    Measurable fun r : ℝ ↦
      Real.exp (-(τc * N0 * slantDist r H ^ α * Real.exp (κf * slantDist r H)) / (Pt * Gc)) := by
  have hsf := measurable_slant_factor H α κf
  have heq : (fun r : ℝ ↦
      Real.exp (-(τc * N0 * slantDist r H ^ α * Real.exp (κf * slantDist r H)) / (Pt * Gc))) =
      fun r ↦ Real.exp (-((τc * N0) * (slantDist r H ^ α * Real.exp (κf * slantDist r H))) /
        (Pt * Gc)) := funext fun r ↦ congrArg Real.exp (by ring)
  rw [heq]
  exact Real.continuous_exp.measurable.comp ((measurable_const.mul hsf).neg.div_const (Pt * Gc))

/-- Borel measurability of $r \mapsto \mathrm{condCoverageProbGivenDist}(r)$. -/
@[fun_prop]
theorem measurable_condCoverageProbGivenDist (a b H γ lamU pa Pt Gc α κf N0 τc : ℝ) :
    Measurable (condCoverageProbGivenDist a b H γ lamU pa Pt Gc α κf N0 τc) := by
  have hs : Measurable fun r : ℝ ↦
      (τc * slantDist r H ^ α * Real.exp (κf * slantDist r H)) / (Pt * Gc) := by
    have heq : (fun r : ℝ ↦
        (τc * slantDist r H ^ α * Real.exp (κf * slantDist r H)) / (Pt * Gc)) =
        fun r ↦ (τc * (slantDist r H ^ α * Real.exp (κf * slantDist r H))) / (Pt * Gc) :=
      funext fun _ ↦ by ring
    rw [heq]
    exact (measurable_const.mul (measurable_slant_factor H α κf)).div_const (Pt * Gc)
  exact (measurable_noise_factor H Pt Gc α κf N0 τc).mul
    (measurable_interferenceLaplaceTransform_comp a b H γ lamU pa Pt Gc α κf measurable_id hs)

/-- Borel measurability of $r \mapsto \mathrm{condCoverageProbGivenDistDisplay}(r)$. -/
@[fun_prop]
theorem measurable_condCoverageProbGivenDistDisplay
    (a b H γ lamU pa Pt Gc α κf N0 τc : ℝ) :
    Measurable (condCoverageProbGivenDistDisplay a b H γ lamU pa Pt Gc α κf N0 τc) := by
  have hs : Measurable fun r : ℝ ↦ τc * slantDist r H ^ α * Real.exp (κf * slantDist r H) := by
    have heq : (fun r : ℝ ↦ τc * slantDist r H ^ α * Real.exp (κf * slantDist r H)) =
        fun r ↦ τc * (slantDist r H ^ α * Real.exp (κf * slantDist r H)) := funext fun _ ↦ by ring
    rw [heq]
    exact measurable_const.mul (measurable_slant_factor H α κf)
  exact (measurable_noise_factor H Pt Gc α κf N0 τc).mul
    (measurable_interferenceLaplaceTransform_comp a b H γ lamU pa Pt Gc α κf measurable_id hs)

/-- Interval integrability of `condCoverageProbGivenDist * nthNearestVehiclePDF` on `0..rs`. -/
theorem intervalIntegrable_condCoverageProb_mul_pdf
    {a : ℝ} (ha : 0 ≤ a) (b : ℝ) {H γ lamL lamV lamU pa Pt Gc : ℝ} (α κf : ℝ) {N0 rs τc : ℝ}
    (hH : 0 < H) (hγ0 : 0 < γ) (hγπ : γ < Real.pi) (hlamL : 0 ≤ lamL) (hlamV : 0 ≤ lamV)
    (hlamU : 0 ≤ lamU) (hpa : 0 ≤ pa) (hPt : 0 < Pt) (hGc : 0 < Gc)
    (hN0 : 0 ≤ N0) (hτc : 0 ≤ τc) (k : ℕ) (hrs : 0 ≤ rs) :
    IntervalIntegrable
      (fun r ↦ condCoverageProbGivenDist a b H γ lamU pa Pt Gc α κf N0 τc r *
        nthNearestVehiclePDF a b H γ lamL lamV k r) volume 0 rs :=
  intervalIntegrable_mul_nthNearestVehiclePDF ha b hH hγ0 hγπ hlamL hlamV k hrs
    (measurable_condCoverageProbGivenDist a b H γ lamU pa Pt Gc α κf N0 τc)
    (C := 1) fun r hr ↦ by
      have hmem := condCoverageProbGivenDist_mem_Ioc ha b α κf hH hγ0.le hlamU hpa
        hPt hGc hN0 hτc hr.1
      rw [abs_of_pos hmem.1]; exact hmem.2

/-- Downlink SINR coverage probability $\mathrm{p}_{\mathrm{c}}^k(\tau_{\mathrm{c}})$ of the
$k$th-nearest vehicle conditioned on horizontal distance $R_k \le r_{\mathrm{s}}$. -/
def kthVehicleCoverageProb (a b H γ lamL lamV lamU pa Pt Gc α κf N0 : ℝ)
    (k : ℕ) (rs τc : ℝ) : ℝ :=
  (1 / nthNearestVehicleCDF a b H γ lamL lamV k rs) *
    ∫ r in (0 : ℝ)..rs,
      condCoverageProbGivenDist a b H γ lamU pa Pt Gc α κf N0 τc r *
        nthNearestVehiclePDF a b H γ lamL lamV k r

/-- Defining equation for `kthVehicleCoverageProb`. -/
theorem kthVehicleCoverageProb_def (a b H γ lamL lamV lamU pa Pt Gc α κf N0 : ℝ)
    (k : ℕ) (rs τc : ℝ) :
    kthVehicleCoverageProb a b H γ lamL lamV lamU pa Pt Gc α κf N0 k rs τc =
      (1 / nthNearestVehicleCDF a b H γ lamL lamV k rs) *
        ∫ r in (0 : ℝ)..rs,
          condCoverageProbGivenDist a b H γ lamU pa Pt Gc α κf N0 τc r *
            nthNearestVehiclePDF a b H γ lamL lamV k r := (rfl)

/-- Unscaled variant of `kthVehicleCoverageProb` integrating `condCoverageProbGivenDistDisplay`
against `nthNearestVehiclePDF`. -/
def kthVehicleCoverageProbDisplay (a b H γ lamL lamV lamU pa Pt Gc α κf N0 : ℝ)
    (k : ℕ) (rs τc : ℝ) : ℝ :=
  (1 / nthNearestVehicleCDF a b H γ lamL lamV k rs) *
    ∫ r in (0 : ℝ)..rs,
      condCoverageProbGivenDistDisplay a b H γ lamU pa Pt Gc α κf N0 τc r *
        nthNearestVehiclePDF a b H γ lamL lamV k r

/-- Defining equation for `kthVehicleCoverageProbDisplay`. -/
theorem kthVehicleCoverageProbDisplay_def (a b H γ lamL lamV lamU pa Pt Gc α κf N0 : ℝ)
    (k : ℕ) (rs τc : ℝ) :
    kthVehicleCoverageProbDisplay a b H γ lamL lamV lamU pa Pt Gc α κf N0 k rs τc =
      (1 / nthNearestVehicleCDF a b H γ lamL lamV k rs) *
        ∫ r in (0 : ℝ)..rs,
          condCoverageProbGivenDistDisplay a b H γ lamU pa Pt Gc α κf N0 τc r *
            nthNearestVehiclePDF a b H γ lamL lamV k r := (rfl)

/-- For $k \ge 1$ and physical nonnegative parameters, `kthVehicleCoverageProb` lies in
$[0, 1]$. -/
theorem kthVehicleCoverageProb_mem_Icc
    {a : ℝ} (ha : 0 ≤ a) (b : ℝ) {H γ lamL lamV lamU pa Pt Gc : ℝ} (α κf : ℝ) {N0 rs τc : ℝ}
    {k : ℕ} (hk : 1 ≤ k) (hH : 0 < H) (hγ0 : 0 < γ) (hγπ : γ < Real.pi)
    (hlamL : 0 ≤ lamL) (hlamV : 0 ≤ lamV) (hlamU : 0 ≤ lamU) (hpa : 0 ≤ pa)
    (hPt : 0 < Pt) (hGc : 0 < Gc) (hN0 : 0 ≤ N0) (hrs : 0 ≤ rs) (hτc : 0 ≤ τc) :
    0 ≤ kthVehicleCoverageProb a b H γ lamL lamV lamU pa Pt Gc α κf N0 k rs τc ∧
      kthVehicleCoverageProb a b H γ lamL lamV lamU pa Pt Gc α κf N0 k rs τc ≤ 1 := by
  let cdf := nthNearestVehicleCDF a b H γ lamL lamV k rs
  have hcdf_nn : 0 ≤ cdf := (nthNearestVehicleCDF_mem_Icc ha b H hrs hγ0 hγπ hlamL hlamV k).1
  rcases hcdf_nn.eq_or_lt with h0 | hcdf_pos
  · rw [kthVehicleCoverageProb_def]
    change 0 ≤ (1 / cdf) * _ ∧ (1 / cdf) * _ ≤ 1
    rw [← h0, div_zero, zero_mul]
    exact ⟨le_rfl, zero_le_one⟩
  · have hint := intervalIntegrable_condCoverageProb_mul_pdf ha b α κf hH hγ0 hγπ hlamL hlamV
      hlamU hpa hPt hGc hN0 hτc k hrs
    have hpdf_int : IntervalIntegrable (nthNearestVehiclePDF a b H γ lamL lamV k) volume 0 rs :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hrs).mpr
        (integrableOn_nthNearestVehiclePDF_Ioc ha b hH hγ0 hγπ hlamL hlamV k rs)
    have hint_nn : 0 ≤ ∫ r in (0 : ℝ)..rs,
        condCoverageProbGivenDist a b H γ lamU pa Pt Gc α κf N0 τc r *
          nthNearestVehiclePDF a b H γ lamL lamV k r := by
      rw [intervalIntegral.integral_of_le hrs]
      exact setIntegral_nonneg measurableSet_Ioc fun r hr ↦ mul_nonneg
        (condCoverageProbGivenDist_mem_Ioc ha b α κf hH hγ0.le hlamU hpa hPt hGc hN0 hτc
          hr.1.le).1.le
        (nthNearestVehiclePDF_nonneg ha b hH hγ0 hγπ hlamL hlamV k hr.1)
    have hint_le : (∫ r in (0 : ℝ)..rs,
        condCoverageProbGivenDist a b H γ lamU pa Pt Gc α κf N0 τc r *
          nthNearestVehiclePDF a b H γ lamL lamV k r) ≤ cdf := by
      dsimp only [cdf]
      rw [← integral_nthNearestVehiclePDF_eq_cdf ha b hk hH hγ0 hγπ hlamL hlamV hrs,
        intervalIntegral.integral_of_le hrs, intervalIntegral.integral_of_le hrs]
      refine setIntegral_mono_on ((intervalIntegrable_iff_integrableOn_Ioc_of_le hrs).mp hint)
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le hrs).mp hpdf_int)
        measurableSet_Ioc fun r hr ↦ ?_
      exact mul_le_of_le_one_left (nthNearestVehiclePDF_nonneg ha b hH hγ0 hγπ hlamL hlamV k hr.1)
        (condCoverageProbGivenDist_mem_Ioc ha b α κf hH hγ0.le hlamU hpa hPt hGc hN0 hτc
          hr.1.le).2
    rw [kthVehicleCoverageProb_def]
    refine ⟨mul_nonneg (one_div_nonneg.mpr hcdf_pos.le) hint_nn, ?_⟩
    calc (1 / cdf) * ∫ r in (0 : ℝ)..rs,
            condCoverageProbGivenDist a b H γ lamU pa Pt Gc α κf N0 τc r *
              nthNearestVehiclePDF a b H γ lamL lamV k r
        ≤ (1 / cdf) * cdf := mul_le_mul_of_nonneg_left hint_le (one_div_nonneg.mpr hcdf_pos.le)
      _ = 1 := one_div_mul_cancel hcdf_pos.ne'

/-- When $P_{\mathrm{t}} G_{\mathrm{c}} = 1$, `kthVehicleCoverageProb` and
`kthVehicleCoverageProbDisplay` coincide. -/
theorem kthVehicleCoverageProb_eq_display_of_mul_eq_one
    (a b H γ lamL lamV lamU pa Pt Gc α κf N0 : ℝ) (k : ℕ) (rs τc : ℝ)
    (hPtGc : Pt * Gc = 1) :
    kthVehicleCoverageProb a b H γ lamL lamV lamU pa Pt Gc α κf N0 k rs τc =
      kthVehicleCoverageProbDisplay a b H γ lamL lamV lamU pa Pt Gc α κf N0 k rs τc := by
  simp [kthVehicleCoverageProb_def, kthVehicleCoverageProbDisplay_def,
    condCoverageProbGivenDist_def, condCoverageProbGivenDistDisplay_def, hPtGc]

/-- On the joint product probability space `Pveh.prod ((expMeasure 1).prod Puav)` carrying the
LoS-thinned MPLP-PPP vehicle Cox process `Ψth`, desired-link Rayleigh fading `ho = ω.2.1` under
`expMeasure 1`, and marked interfering UAV Poisson random measure `M` on `(Ωuav, Puav)`, for
$k \ge 1$ and positive spatial/channel parameters, the conditioned measure given
$R_k \le r_{\mathrm{s}}$ is a genuine probability measure whose downlink SINR exceedance
probability equals `kthVehicleCoverageProb`. -/
theorem cond_downlinkSINR_gt_eq_kthVehicleCoverageProb
    {Ωveh Ωuav : Type*} [MeasurableSpace Ωveh] [MeasurableSpace Ωuav]
    {Pveh : Measure Ωveh} [IsProbabilityMeasure Pveh] {Puav : Measure Ωuav}
    {Φh Φv : Ωveh → Measure ℝ} {Ψth : Ωveh → Measure (ℝ × ℝ)}
    {M : Ωuav → Measure ((ℝ × ℝ) × InterfererMark)}
    {a : ℝ} (ha : 0 ≤ a) (b : ℝ) {H γ rs : ℝ} {lamL lamV : ℝ≥0}
    {lamU pa Pt Gc α κf N0 τc : ℝ} {k : ℕ}
    (hk : 1 ≤ k) (hH : 0 < H) (hγ0 : 0 < γ) (hγπ : γ < Real.pi) (hrs : 0 < rs)
    (hlamL : 0 < lamL) (hlamV : 0 < lamV) (hlamU : 0 ≤ lamU) (hpa : 0 ≤ pa)
    (hPt : 0 < Pt) (hGc : 0 < Gc) (hN0 : 0 < N0) (hτc : 0 ≤ τc)
    (hdecay : 0 < κf ∨ (0 ≤ κf ∧ 2 < α))
    (hind : IndepFun Φh Φv Pveh)
    (hΦh : TauCeti.Probability.IsPoissonRandomMeasure Pveh Φh ((lamL : ℝ≥0∞) • volume))
    (hΦv : TauCeti.Probability.IsPoissonRandomMeasure Pveh Φv ((lamL : ℝ≥0∞) • volume))
    (hCox : IsCoxProcess Pveh Ψth fun ω ↦ mplpLosIntensity a b H lamV (Φh ω) (Φv ω))
    (hM : TauCeti.Probability.IsPoissonRandomMeasure Puav M
      ((ENNReal.ofReal (effectiveInterfererDensity γ lamU pa) •
        (volume : Measure (ℝ × ℝ))).prod interfererMarkLaw)) :
    IsProbabilityMeasure
        ((Pveh.prod ((expMeasure 1).prod Puav))[|
          {ω | nthNearestDetectableDist (Ψth ω.1) γ k ≤ ENNReal.ofReal rs}]) ∧
      ((Pveh.prod ((expMeasure 1).prod Puav))[|
          {ω | nthNearestDetectableDist (Ψth ω.1) γ k ≤ ENNReal.ofReal rs}]).real
        {ω | τc < downlinkSINR Pt Gc ω.2.1
          (slantDist (nthNearestDetectableDist (Ψth ω.1) γ k).toReal H) α κf
          (ennrealAggregateInterference M a b H Pt Gc α κf (0, 0)
            (nthNearestDetectableDist (Ψth ω.1) γ k).toReal ω.2.2).toReal N0} =
        kthVehicleCoverageProb a b H γ (lamL : ℝ) (lamV : ℝ) lamU pa Pt Gc α κf N0 k rs τc := by
  have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  have : IsProbabilityMeasure Puav := hM.isProbabilityMeasure
  let Pch : Measure (ℝ × Ωuav) := (expMeasure 1).prod Puav
  let Pjoint : Measure (Ωveh × ℝ × Ωuav) := Pveh.prod Pch
  let R : Ωveh → ℝ≥0∞ := fun ω₁ ↦ nthNearestDetectableDist (Ψth ω₁) γ k
  let rk : Ωveh → ℝ := fun ω₁ ↦ (R ω₁).toReal
  have hR_meas : Measurable R :=
    (measurable_nthNearestDetectableDist γ k).comp (isCoxProcess_iff.mp hCox).2.1
  have hrk_meas : Measurable rk := ENNReal.measurable_toReal.comp hR_meas
  let S₀ : Set Ωveh := {ω₁ | R ω₁ ≤ ENNReal.ofReal rs}
  have hS₀_meas : MeasurableSet S₀ := measurableSet_le hR_meas measurable_const
  let S : Set (Ωveh × ℝ × Ωuav) := {ω | R ω.1 ≤ ENNReal.ofReal rs}
  have hS_eq_prod : S = S₀ ×ˢ univ := by ext ⟨ω₁, _⟩; simp [S, S₀]
  have hS_meas : MeasurableSet S := hS_eq_prod ▸ hS₀_meas.prod MeasurableSet.univ
  let Ifn : Ωveh → Ωuav → ℝ := fun ω₁ ω₃ ↦
    (ennrealAggregateInterference M a b H Pt Gc α κf (0, 0) (rk ω₁) ω₃).toReal
  have hI_joint_meas : Measurable fun ω : Ωveh × ℝ × Ωuav ↦ Ifn ω.1 ω.2.2 :=
    ENNReal.measurable_toReal.comp
      ((measurable_ennrealAggregateInterference_uncurry hM.measurable a b H Pt Gc α κf
          (0, 0)).comp
        ((measurable_snd.comp measurable_snd).prodMk (hrk_meas.comp measurable_fst)))
  let T : Set (Ωveh × ℝ × Ωuav) :=
    {ω | τc < downlinkSINR Pt Gc ω.2.1 (slantDist (rk ω.1) H) α κf (Ifn ω.1 ω.2.2) N0}
  have hT_meas : MeasurableSet T := by
    have hd_meas : Measurable fun ω : Ωveh × ℝ × Ωuav ↦ slantDist (rk ω.1) H :=
      (continuous_slantDist H).measurable.comp (hrk_meas.comp measurable_fst)
    have hsinr_meas : Measurable fun ω : Ωveh × ℝ × Ωuav ↦
        downlinkSINR Pt Gc ω.2.1 (slantDist (rk ω.1) H) α κf (Ifn ω.1 ω.2.2) N0 := by
      simp only [downlinkSINR_def]
      exact ((((measurable_const.mul (measurable_fst.comp measurable_snd)).mul
        (hd_meas.pow_const (-α))).mul
        (Real.continuous_exp.measurable.comp (measurable_const.mul hd_meas))).div
        (hI_joint_meas.add measurable_const))
    exact measurableSet_lt measurable_const hsinr_meas
  have hPS_real : Pjoint.real S = nthNearestVehicleCDF a b H γ (lamL : ℝ) (lamV : ℝ) k rs := by
    rw [hS_eq_prod, measureReal_def, Measure.prod_prod, measure_univ, mul_one, ← measureReal_def]
    exact measureReal_nthNearestDetectableDist_le ha hrs.le hγ0 hγπ hind hΦh hΦv hCox k
  have hPS_pos : 0 < Pjoint.real S := by
    rw [hPS_real]
    exact nthNearestVehicleCDF_pos ha b H hrs hγ0 hγπ
      (NNReal.coe_pos.mpr hlamL) (NNReal.coe_pos.mpr hlamV) k
  have hPS_ne : Pjoint S ≠ 0 := fun h0 ↦ hPS_pos.ne' (by simp [measureReal_def, h0])
  let K : Ωveh × ℝ × Ωuav → ℝ := (S ∩ T).indicator 1
  have hK_int : Integrable K Pjoint :=
    (integrable_const (1 : ℝ)).mono'
      (measurable_const.indicator (hS_meas.inter hT_meas)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω ↦ by by_cases hω : ω ∈ S ∩ T <;> simp [K, hω])
  have hinter_eq : Pjoint.real (S ∩ T) =
      ∫ r in (0 : ℝ)..rs,
        condCoverageProbGivenDist a b H γ lamU pa Pt Gc α κf N0 τc r *
          nthNearestVehiclePDF a b H γ (lamL : ℝ) (lamV : ℝ) k r := by
    rw [← integral_indicator_one (hS_meas.inter hT_meas)]
    change ∫ ω, K ω ∂(Pveh.prod Pch) = _
    rw [integral_prod K hK_int]
    have hinner (ω₁ : Ωveh) :
        (∫ p : ℝ × Ωuav, K (ω₁, p) ∂Pch) =
          S₀.indicator (fun ω₁' ↦
            condCoverageProbGivenDist a b H γ lamU pa Pt Gc α κf N0 τc (rk ω₁')) ω₁ := by
      by_cases hω₁ : ω₁ ∈ S₀
      · rw [indicator_of_mem hω₁]
        set r := rk ω₁
        have hr0 : 0 ≤ r := ENNReal.toReal_nonneg
        let U : Set (ℝ × Ωuav) :=
          {p | τc < downlinkSINR Pt Gc p.1 (slantDist r H) α κf (Ifn ω₁ p.2) N0}
        have hω₁' : R ω₁ ≤ ENNReal.ofReal rs := hω₁
        have hK_slice : (fun p : ℝ × Ωuav ↦ K (ω₁, p)) = U.indicator 1 := by
          ext ⟨ho, ω₃⟩; simp [K, S, T, U, r, indicator_apply, hω₁']
        have hU_meas : MeasurableSet U :=
          hT_meas.preimage (measurable_const.prodMk measurable_id)
        have hU_int : Integrable (U.indicator (1 : ℝ × Ωuav → ℝ)) Pch :=
          (integrable_const (1 : ℝ)).mono'
            (measurable_const.indicator hU_meas).aestronglyMeasurable
            (Filter.Eventually.of_forall fun p ↦ by by_cases hp : p ∈ U <;> simp [hp])
        rw [hK_slice, integral_prod_symm _ hU_int]
        have hfading (ω₃ : Ωuav) :
            (∫ ho : ℝ, U.indicator (1 : ℝ × Ωuav → ℝ) (ho, ω₃) ∂expMeasure 1) =
              Real.exp (-(τc * N0 * slantDist r H ^ α * Real.exp (κf * slantDist r H)) /
                  (Pt * Gc)) *
                Real.exp (-(τc * slantDist r H ^ α * Real.exp (κf * slantDist r H)) /
                  (Pt * Gc) * Ifn ω₁ ω₃) := by
          let V : Set ℝ := {ho | τc < downlinkSINR Pt Gc ho (slantDist r H) α κf (Ifn ω₁ ω₃) N0}
          have hV_meas : MeasurableSet V :=
            hU_meas.preimage (measurable_id.prodMk measurable_const)
          have hslice :
              (fun ho : ℝ ↦ U.indicator (1 : ℝ × Ωuav → ℝ) (ho, ω₃)) = V.indicator 1 := by
            ext ho; simp [U, V, indicator_apply]
          have hI0 : 0 ≤ Ifn ω₁ ω₃ := ENNReal.toReal_nonneg
          rw [hslice, integral_indicator_one hV_meas]
          exact measureReal_sinr_gt_given_interference hPt hGc hH hI0 hN0 hτc
        simp_rw [hfading]
        rw [integral_const_mul]
        obtain ⟨_, _, hae_toReal, hlap⟩ := laplace_aggregateInterference_eq ha b hH hγ0.le
          hlamU hpa hPt.le hGc.le (0, 0) hr0 hdecay hM
        let s : ℝ := (τc * slantDist r H ^ α * Real.exp (κf * slantDist r H)) / (Pt * Gc)
        have hs0 : 0 ≤ s := by
          have hd : 0 < slantDist r H := slantDist_pos_of_pos_right r hH
          have hdα : 0 < slantDist r H ^ α := Real.rpow_pos_of_pos hd _
          dsimp [s]; positivity
        have hae_exp :
            (fun ω₃ : Ωuav ↦ Real.exp
                (-(τc * slantDist r H ^ α * Real.exp (κf * slantDist r H)) / (Pt * Gc) *
                  Ifn ω₁ ω₃)) =ᵐ[Puav]
              fun ω₃ ↦ Real.exp (-s * aggregateInterference M a b H Pt Gc α κf (0, 0) r ω₃) := by
          filter_upwards [hae_toReal] with ω₃ hto
          dsimp [Ifn, r, s]; rw [← hto]; congr 1; ring
        rw [integral_congr_ae hae_exp, hlap hs0, condCoverageProbGivenDist_def]
      · rw [indicator_of_notMem hω₁]
        have hω₁' : ¬ R ω₁ ≤ ENNReal.ofReal rs := hω₁
        have h0 (p : ℝ × Ωuav) : K (ω₁, p) = 0 := by simp [K, S, hω₁']
        simp [h0]
    simp_rw [hinner]
    rw [integral_indicator hS₀_meas]
    exact setIntegral_nthNearestDetectableDist_le_eq hk ha hH hrs.le hγ0 hγπ hind hΦh hΦv hCox
      (measurable_condCoverageProbGivenDist a b H γ lamU pa Pt Gc α κf N0 τc)
  refine ⟨ProbabilityTheory.cond_isProbabilityMeasure hPS_ne, ?_⟩
  change (Pjoint[T | S]).toReal = _
  rw [ProbabilityTheory.cond_apply hS_meas Pjoint T, ENNReal.toReal_mul, ENNReal.toReal_inv,
    ← measureReal_def, ← measureReal_def, hPS_real, hinter_eq, ← one_div,
    kthVehicleCoverageProb_def]

/-! ### Multi-user rate coverage -/

/-- Literal displayed rate coverage series $r_{\mathrm{c}}^{\mathrm{disp}}(\tau)$ of the
nearest vehicle using `kthVehicleCoverageProb` ($\mathrm{p}_{\mathrm{c}}^k$). -/
def nearestVehicleRateCoverageDisplay
    (a b H γ lamL lamV lamU pa Pt Gc α κf N0 rs B τ : ℝ) : ℝ :=
  (1 / (1 - sectorLoadPMF a b H γ lamL lamV 0 rs)) *
    ∑' k : ℕ,
      sectorLoadPMF a b H γ lamL lamV (k + 1) rs *
        kthVehicleCoverageProb a b H γ lamL lamV lamU pa Pt Gc α κf N0 (k + 1) rs
          (rateThresholdSINR B τ (k + 1))

/-- Defining equation for `nearestVehicleRateCoverageDisplay`. -/
theorem nearestVehicleRateCoverageDisplay_def
    (a b H γ lamL lamV lamU pa Pt Gc α κf N0 rs B τ : ℝ) :
    nearestVehicleRateCoverageDisplay a b H γ lamL lamV lamU pa Pt Gc α κf N0 rs B τ =
      (1 / (1 - sectorLoadPMF a b H γ lamL lamV 0 rs)) *
        ∑' k : ℕ,
          sectorLoadPMF a b H γ lamL lamV (k + 1) rs *
            kthVehicleCoverageProb a b H γ lamL lamV lamU pa Pt Gc α κf N0 (k + 1) rs
              (rateThresholdSINR B τ (k + 1)) := (rfl)

/-- Literal displayed $k$th-nearest rate coverage series $r_{\mathrm{c}}^{k,\mathrm{disp}}(\tau)$
using `kthVehicleCoverageProb` ($\mathrm{p}_{\mathrm{c}}^j$). -/
def kthVehicleRateCoverageDisplay
    (a b H γ lamL lamV lamU pa Pt Gc α κf N0 rs B : ℝ) (k : ℕ) (τ : ℝ) : ℝ :=
  (1 / ∑' j : ℕ, sectorLoadPMF a b H γ lamL lamV (j + k) rs) *
    ∑' j : ℕ,
      sectorLoadPMF a b H γ lamL lamV (j + k) rs *
        kthVehicleCoverageProb a b H γ lamL lamV lamU pa Pt Gc α κf N0 (j + k) rs
          (rateThresholdSINR B τ (j + k))

/-- Defining equation for `kthVehicleRateCoverageDisplay`. -/
theorem kthVehicleRateCoverageDisplay_def
    (a b H γ lamL lamV lamU pa Pt Gc α κf N0 rs B : ℝ) (k : ℕ) (τ : ℝ) :
    kthVehicleRateCoverageDisplay a b H γ lamL lamV lamU pa Pt Gc α κf N0 rs B k τ =
      (1 / ∑' j : ℕ, sectorLoadPMF a b H γ lamL lamV (j + k) rs) *
        ∑' j : ℕ,
          sectorLoadPMF a b H γ lamL lamV (j + k) rs *
            kthVehicleCoverageProb a b H γ lamL lamV lamU pa Pt Gc α κf N0 (j + k) rs
              (rateThresholdSINR B τ (j + k)) := (rfl)

/-- Literal displayed typical rate coverage series
$\tilde{r}_{\mathrm{c}}^{k,\mathrm{disp}}(\tau)$ using `kthVehicleCoverageProb`. -/
def typicalKthVehicleRateCoverageDisplay
    (a b H γ lamL lamV lamU pa Pt Gc α κf N0 rs B : ℝ) (k : ℕ) (τ : ℝ) : ℝ :=
  ∑' j : ℕ,
    sectorLoadPMF a b H γ lamL lamV (j + k) rs *
      kthVehicleCoverageProb a b H γ lamL lamV lamU pa Pt Gc α κf N0 (j + k) rs
        (rateThresholdSINR B τ (j + k))

/-- Defining equation for `typicalKthVehicleRateCoverageDisplay`. -/
theorem typicalKthVehicleRateCoverageDisplay_def
    (a b H γ lamL lamV lamU pa Pt Gc α κf N0 rs B : ℝ) (k : ℕ) (τ : ℝ) :
    typicalKthVehicleRateCoverageDisplay a b H γ lamL lamV lamU pa Pt Gc α κf N0 rs B k τ =
      ∑' j : ℕ,
        sectorLoadPMF a b H γ lamL lamV (j + k) rs *
          kthVehicleCoverageProb a b H γ lamL lamV lamU pa Pt Gc α κf N0 (j + k) rs
            (rateThresholdSINR B τ (j + k)) := (rfl)

/-- Rate coverage series $r_{\mathrm{c}}(\tau)$ of the nearest vehicle given at least one detected
vehicle in the sector, expressed in terms of PMF weights `pLoad` and per-load conditional
coverage `pc`. -/
def nearestVehicleRateCoverage (pLoad : ℕ → ℝ) (pc : ℕ → ℝ → ℝ) (B τ : ℝ) : ℝ :=
  (1 / (1 - pLoad 0)) * ∑' k : ℕ, pLoad (k + 1) * pc (k + 1) (rateThresholdSINR B τ (k + 1))

/-- Defining equation for `nearestVehicleRateCoverage`. -/
theorem nearestVehicleRateCoverage_def (pLoad : ℕ → ℝ) (pc : ℕ → ℝ → ℝ) (B τ : ℝ) :
    nearestVehicleRateCoverage pLoad pc B τ =
      (1 / (1 - pLoad 0)) *
        ∑' k : ℕ, pLoad (k + 1) * pc (k + 1) (rateThresholdSINR B τ (k + 1)) := (rfl)

/-- Rate coverage series $r_{\mathrm{c}}^k(\tau)$ of the $k$th-nearest vehicle conditioned on at
least $k$ detected vehicles in the sector, expressed in terms of PMF weights `pLoad` and per-load
conditional coverage `pc`. -/
def kthVehicleRateCoverage (pLoad : ℕ → ℝ) (pc : ℕ → ℝ → ℝ) (B : ℝ) (k : ℕ) (τ : ℝ) : ℝ :=
  (1 / ∑' j : ℕ, pLoad (j + k)) *
    ∑' j : ℕ, pLoad (j + k) * pc (j + k) (rateThresholdSINR B τ (j + k))

/-- Defining equation for `kthVehicleRateCoverage`. -/
theorem kthVehicleRateCoverage_def (pLoad : ℕ → ℝ) (pc : ℕ → ℝ → ℝ) (B : ℝ) (k : ℕ) (τ : ℝ) :
    kthVehicleRateCoverage pLoad pc B k τ =
      (1 / ∑' j : ℕ, pLoad (j + k)) *
        ∑' j : ℕ, pLoad (j + k) * pc (j + k) (rateThresholdSINR B τ (j + k)) := (rfl)

/-- Unconditional (typical) joint probability $\tilde{r}_{\mathrm{c}}^k(\tau)$ that at least $k$
vehicles are detected in the sector and the $k$th-nearest vehicle's downlink rate exceeds
$\tau$. -/
def typicalKthVehicleRateCoverage
    (pLoad : ℕ → ℝ) (pc : ℕ → ℝ → ℝ) (B : ℝ) (k : ℕ) (τ : ℝ) : ℝ :=
  ∑' j : ℕ, pLoad (j + k) * pc (j + k) (rateThresholdSINR B τ (j + k))

/-- Defining equation for `typicalKthVehicleRateCoverage`. -/
theorem typicalKthVehicleRateCoverage_def
    (pLoad : ℕ → ℝ) (pc : ℕ → ℝ → ℝ) (B : ℝ) (k : ℕ) (τ : ℝ) :
    typicalKthVehicleRateCoverage pLoad pc B k τ =
      ∑' j : ℕ, pLoad (j + k) * pc (j + k) (rateThresholdSINR B τ (j + k)) := (rfl)

/-- Summability guard for the rate-coverage series whenever `pLoad` is a nonnegative normalized
PMF and `|pc (j + k) _| ≤ 1`. -/
theorem summable_pLoad_mul_pc
    {pLoad : ℕ → ℝ} {pc : ℕ → ℝ → ℝ} (hp_nn : ∀ j, 0 ≤ pLoad j) (hsum : HasSum pLoad 1)
    {B τ : ℝ} {k : ℕ} (hpc : ∀ j, |pc (j + k) (rateThresholdSINR B τ (j + k))| ≤ 1) :
    Summable fun j : ℕ ↦ pLoad (j + k) * pc (j + k) (rateThresholdSINR B τ (j + k)) := by
  refine Summable.of_norm_bounded ((summable_nat_add_iff k).mpr hsum.summable) fun j ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hp_nn (j + k))]
  exact mul_le_of_le_one_right (hp_nn (j + k)) (hpc j)

/-- Concrete summability of `kthVehicleRateCoverageDisplay` for `sectorLoadPMF` paired with
`kthVehicleCoverageProb` for any $k \ge 1$, $B > 0$, $\tau \ge 0$, and physical parameters. -/
theorem summable_sectorLoadPMF_mul_kthVehicleCoverageProb
    {a : ℝ} (ha : 0 ≤ a) (b : ℝ) {H γ lamL lamV lamU pa Pt Gc : ℝ} (α κf : ℝ)
    {N0 rs B τ : ℝ} {k : ℕ}
    (hk : 1 ≤ k) (hH : 0 < H) (hγ0 : 0 < γ) (hγπ : γ < Real.pi)
    (hlamL : 0 ≤ lamL) (hlamV : 0 ≤ lamV) (hlamU : 0 ≤ lamU) (hpa : 0 ≤ pa)
    (hPt : 0 < Pt) (hGc : 0 < Gc) (hN0 : 0 ≤ N0) (hrs : 0 ≤ rs)
    (hB : 0 < B) (hτ : 0 ≤ τ) :
    Summable fun j : ℕ ↦
      sectorLoadPMF a b H γ lamL lamV (j + k) rs *
        kthVehicleCoverageProb a b H γ lamL lamV lamU pa Pt Gc α κf N0 (j + k) rs
          (rateThresholdSINR B τ (j + k)) := by
  refine summable_pLoad_mul_pc (pLoad := fun m ↦ sectorLoadPMF a b H γ lamL lamV m rs)
    (pc := fun m t ↦ kthVehicleCoverageProb a b H γ lamL lamV lamU pa Pt Gc α κf N0 m rs t)
    (B := B) (τ := τ) (k := k)
    (fun m ↦ sectorLoadPMF_nonneg ha b H hrs hγ0 hγπ hlamL hlamV m)
    (hasSum_sectorLoadPMF ha b H hrs hγ0 hγπ hlamL hlamV) fun j ↦ ?_
  have hthresh_nn : 0 ≤ rateThresholdSINR B τ (j + k) := by
    rw [rateThresholdSINR_def, sub_nonneg]
    exact Real.one_le_rpow one_le_two (div_nonneg (mul_nonneg hτ (Nat.cast_nonneg _)) hB.le)
  have hmem := kthVehicleCoverageProb_mem_Icc ha b α κf (by omega : 1 ≤ j + k) hH hγ0 hγπ
    hlamL hlamV hlamU hpa hPt hGc hN0 hrs hthresh_nn
  rw [abs_of_nonneg hmem.1]; exact hmem.2

/-- For any normalized PMF `pLoad` (`HasSum pLoad 1`), `kthVehicleRateCoverage` at $k = 1$ reduces
to `nearestVehicleRateCoverage`. -/
theorem kthVehicleRateCoverage_one_eq_nearestVehicleRateCoverage
    {pLoad : ℕ → ℝ} (hsum : HasSum pLoad 1) (pc : ℕ → ℝ → ℝ) (B τ : ℝ) :
    kthVehicleRateCoverage pLoad pc B 1 τ = nearestVehicleRateCoverage pLoad pc B τ := by
  have hshift : ∑' j : ℕ, pLoad (j + 1) = 1 - pLoad 0 := by
    simpa using ((hasSum_nat_add_iff' 1).mpr hsum).tsum_eq
  rw [kthVehicleRateCoverage_def, nearestVehicleRateCoverage_def, hshift]

/-- Whenever the tail probability $\sum_{j=0}^\infty p_{j+k}$ is nonzero,
`typicalKthVehicleRateCoverage` factorizes as the product of the tail probability and
`kthVehicleRateCoverage`. -/
theorem typicalKthVehicleRateCoverage_eq_mul
    (pLoad : ℕ → ℝ) (pc : ℕ → ℝ → ℝ) (B : ℝ) (k : ℕ) (τ : ℝ)
    (htail : ∑' j : ℕ, pLoad (j + k) ≠ 0) :
    typicalKthVehicleRateCoverage pLoad pc B k τ =
      typicalRateCoverage (∑' j : ℕ, pLoad (j + k)) (kthVehicleRateCoverage pLoad pc B k τ) := by
  rw [typicalRateCoverage_def, kthVehicleRateCoverage_def, typicalKthVehicleRateCoverage_def,
    ← mul_assoc, mul_one_div_cancel htail, one_mul]

/-- At $k = 1$, whenever `1 - pLoad 0 ≠ 0`, `typicalKthVehicleRateCoverage` factorizes as
`(1 - pLoad 0) * nearestVehicleRateCoverage`. -/
theorem typicalNearestVehicleRateCoverage_eq_mul
    (pLoad : ℕ → ℝ) (pc : ℕ → ℝ → ℝ) (B τ : ℝ) (hp0 : 1 - pLoad 0 ≠ 0) :
    typicalKthVehicleRateCoverage pLoad pc B 1 τ =
      typicalRateCoverage (1 - pLoad 0) (nearestVehicleRateCoverage pLoad pc B τ) := by
  rw [typicalRateCoverage_def, nearestVehicleRateCoverage_def, typicalKthVehicleRateCoverage_def,
    ← mul_assoc, mul_one_div_cancel hp0, one_mul]

private lemma measureReal_iUnion_disjoint_nat {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsFiniteMeasure μ] {f : ℕ → Set Ω} (hd : Pairwise (Disjoint on f))
    (hm : ∀ n, MeasurableSet (f n)) :
    HasSum (fun n ↦ μ.real (f n)) (μ.real (⋃ n, f n)) := by
  have hsum_ne_top : (∑' n, μ (f n)) ≠ ∞ := by
    rw [← measure_iUnion hd hm]; exact measure_ne_top μ _
  rw [measureReal_def, measure_iUnion hd hm, ENNReal.tsum_toReal_eq (fun n ↦ measure_ne_top μ _)]
  exact ENNReal.hasSum_toReal hsum_ne_top

private lemma cond_downlinkRate_gt_of_fixedSINR
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {L : Ω → ℕ} (hL : Measurable L) {Svar : Ω → ℝ}
    (hS_meas : Measurable Svar) (hS_nn : ∀ᵐ ω ∂P, 0 ≤ Svar ω)
    {B : ℝ} (hB : 0 < B) {k : ℕ} (hk : 1 ≤ k) (hpos : 0 < P.real {ω | k ≤ L ω}) (τ : ℝ) :
    let pLoad : ℕ → ℝ := fun m ↦ P.real {ω | L ω = m}
    let pc : ℕ → ℝ → ℝ := fun m t ↦ (P[| {ω | L ω = m}]).real {ω | t < Svar ω}
    IsProbabilityMeasure (P[| {ω | k ≤ L ω}]) ∧
      (P[| {ω | k ≤ L ω}]).real {ω | τ < downlinkRate B (L ω) (Svar ω)} =
        kthVehicleRateCoverage pLoad pc B k τ ∧
      (k = 1 → (P[| {ω | 1 ≤ L ω}]).real {ω | τ < downlinkRate B (L ω) (Svar ω)} =
        nearestVehicleRateCoverage pLoad pc B τ) ∧
      P.real {ω | k ≤ L ω ∧ τ < downlinkRate B (L ω) (Svar ω)} =
        typicalKthVehicleRateCoverage pLoad pc B k τ := by
  dsimp only
  let E : ℕ → Set Ω := fun m ↦ {ω | L ω = m}
  have hE_meas (m : ℕ) : MeasurableSet (E m) := hL (measurableSet_singleton m)
  have hE_disj : Pairwise (Disjoint on E) := fun _ _ hne ↦
    Set.disjoint_left.mpr fun _ h1 h2 ↦ hne (h1.symm.trans h2)
  have hp_hasSum : HasSum (fun m ↦ P.real (E m)) 1 := by
    have h := measureReal_iUnion_disjoint_nat P hE_disj hE_meas
    rwa [show (⋃ m : ℕ, E m) = univ by ext ω; simp [E], probReal_univ] at h
  let Ak : Set Ω := {ω | k ≤ L ω}
  have hAk_eq : Ak = ⋃ j : ℕ, E (j + k) := by
    ext ω; simp only [mem_ofPred_eq, mem_iUnion, E, Ak]
    exact ⟨fun h ↦ ⟨L ω - k, by omega⟩, fun ⟨j, hj⟩ ↦ by omega⟩
  have hAk_meas : MeasurableSet Ak := hAk_eq ▸ MeasurableSet.iUnion fun j ↦ hE_meas (j + k)
  have hEk_disj : Pairwise (Disjoint on fun j : ℕ ↦ E (j + k)) := fun _ _ hne ↦
    hE_disj (by omega)
  have hAk_tsum : P.real Ak = ∑' j : ℕ, P.real (E (j + k)) := by
    rw [hAk_eq]
    exact (measureReal_iUnion_disjoint_nat P hEk_disj fun j ↦ hE_meas (j + k)).tsum_eq.symm
  have hPAk_ne : P Ak ≠ 0 := fun h0 ↦ hpos.ne' (by simp [measureReal_def, Ak, h0])
  have hprob : IsProbabilityMeasure (P[| Ak]) :=
    ProbabilityTheory.cond_isProbabilityMeasure hPAk_ne
  let Rev : Set Ω := {ω | τ < downlinkRate B (L ω) (Svar ω)}
  let F : ℕ → Set Ω := fun j ↦ E (j + k) ∩ {ω | rateThresholdSINR B τ (j + k) < Svar ω}
  have hF_meas (j : ℕ) : MeasurableSet (F j) :=
    (hE_meas (j + k)).inter (measurableSet_lt measurable_const hS_meas)
  have hF_disj : Pairwise (Disjoint on F) := fun i j hij ↦
    (hEk_disj hij).mono inter_subset_left inter_subset_left
  have hae_part : (Ak ∩ Rev : Set Ω) =ᵐ[P] ⋃ j : ℕ, F j := by
    filter_upwards [hS_nn] with ω hSω
    simp only [mem_inter_iff, mem_ofPred_eq, mem_iUnion, Ak, Rev, F, E]
    constructor
    · rintro ⟨hkL, hrate⟩
      refine ⟨L ω - k, by omega, ?_⟩
      have hjk : L ω = L ω - k + k := by omega
      rw [← hjk]
      exact (downlinkRate_gt_iff_sinr_gt hB (by omega) (by linarith)).mp hrate
    · rintro ⟨j, hLj, hsinr⟩
      refine ⟨by omega, ?_⟩
      rw [hLj]
      exact (downlinkRate_gt_iff_sinr_gt hB (by omega) (by linarith)).mpr hsinr
  have hF_term (j : ℕ) :
      P.real (F j) =
        P.real (E (j + k)) *
          (P[| E (j + k)]).real {ω | rateThresholdSINR B τ (j + k) < Svar ω} := by
    let G : Set Ω := {ω | rateThresholdSINR B τ (j + k) < Svar ω}
    change (P (E (j + k) ∩ G)).toReal = (P (E (j + k))).toReal * (P[G | E (j + k)]).toReal
    rw [← ProbabilityTheory.cond_mul_eq_inter (hE_meas (j + k)) G P, ENNReal.toReal_mul, mul_comm]
  have htyp : P.real {ω | k ≤ L ω ∧ τ < downlinkRate B (L ω) (Svar ω)} =
      typicalKthVehicleRateCoverage (fun m ↦ P.real (E m))
        (fun m t ↦ (P[| E m]).real {ω | t < Svar ω}) B k τ := by
    change P.real (Ak ∩ Rev) = _
    rw [measureReal_congr hae_part,
      (measureReal_iUnion_disjoint_nat P hF_disj hF_meas).tsum_eq.symm,
      typicalKthVehicleRateCoverage_def]
    exact tsum_congr hF_term
  have hcond_k : (P[| Ak]).real Rev =
      kthVehicleRateCoverage (fun m ↦ P.real (E m))
        (fun m t ↦ (P[| E m]).real {ω | t < Svar ω}) B k τ := by
    change (P[Rev | Ak]).toReal = _
    rw [ProbabilityTheory.cond_apply hAk_meas P Rev, ENNReal.toReal_mul, ENNReal.toReal_inv,
      ← measureReal_def, ← measureReal_def, hAk_tsum, ← one_div, kthVehicleRateCoverage_def]
    exact congrArg (_ * ·) htyp
  refine ⟨hprob, hcond_k, fun hk1 ↦ ?_, htyp⟩
  subst hk1
  rw [hcond_k, kthVehicleRateCoverage_one_eq_nearestVehicleRateCoverage hp_hasSum]

/-- Concrete downlink SINR random variable of the $k$th-nearest detectable vehicle on the joint
sensing-fading-interference product space `Ωveh × ℝ × Ωuav`. -/
def actualVehicleSINR
    {Ωveh Ωuav : Type*} (Ψth : Ωveh → Measure (ℝ × ℝ))
    (M : Ωuav → Measure ((ℝ × ℝ) × InterfererMark))
    (a b H γ Pt Gc α κf N0 : ℝ) (k : ℕ) (ω : Ωveh × ℝ × Ωuav) : ℝ :=
  let rk := (nthNearestDetectableDist (Ψth ω.1) γ k).toReal
  downlinkSINR Pt Gc ω.2.1 (slantDist rk H) α κf
    (ennrealAggregateInterference M a b H Pt Gc α κf (0, 0) rk ω.2.2).toReal N0

/-- Defining equation for `actualVehicleSINR`. -/
theorem actualVehicleSINR_def
    {Ωveh Ωuav : Type*} (Ψth : Ωveh → Measure (ℝ × ℝ))
    (M : Ωuav → Measure ((ℝ × ℝ) × InterfererMark))
    (a b H γ Pt Gc α κf N0 : ℝ) (k : ℕ) (ω : Ωveh × ℝ × Ωuav) :
    actualVehicleSINR Ψth M a b H γ Pt Gc α κf N0 k ω =
      downlinkSINR Pt Gc ω.2.1
        (slantDist (nthNearestDetectableDist (Ψth ω.1) γ k).toReal H) α κf
        (ennrealAggregateInterference M a b H Pt Gc α κf (0, 0)
          (nthNearestDetectableDist (Ψth ω.1) γ k).toReal ω.2.2).toReal N0 := (rfl)

/-- On the joint Cox + Rayleigh + marked shot-noise probability space
`Pveh.prod ((expMeasure 1).prod Puav)` with nonnegative interferer density and activation guards
$\lambda_u, \mathrm{p_a} \ge 0$ and shot-noise decay
($\kappa_f > 0$ or $\kappa_f \ge 0 \wedge \alpha > 2$), conditioning on $\{R_k \le r_{\mathrm{s}}\}$
coincides with conditioning on $\{L \ge k\}$, the exact conditional and typical downlink rate
coverages of the fixed $k$th-nearest detectable vehicle expand over `sectorLoadPMF` weighted by the
exact-load conditional SINR tail $\mathbb{P}(\mathrm{SINR}_k > 2^{\tau m / B} - 1 \mid L = m)$
evaluated on `actualVehicleSINR`, and `ennrealAggregateInterference` is almost surely finite. -/
theorem cond_cox_downlinkRate_gt_eq
    {Ωveh Ωuav : Type*} [MeasurableSpace Ωveh] [MeasurableSpace Ωuav]
    {Pveh : Measure Ωveh} [IsProbabilityMeasure Pveh] {Puav : Measure Ωuav}
    {Φh Φv : Ωveh → Measure ℝ} {Ψth : Ωveh → Measure (ℝ × ℝ)}
    {M : Ωuav → Measure ((ℝ × ℝ) × InterfererMark)}
    {a : ℝ} (ha : 0 ≤ a) (b : ℝ) {H γ rs : ℝ} {lamL lamV : ℝ≥0}
    {lamU pa Pt Gc α κf N0 B : ℝ} {k : ℕ}
    (hk : 1 ≤ k) (hH : 0 < H) (hγ0 : 0 < γ) (hγπ : γ < Real.pi) (hrs : 0 < rs)
    (hlamL : 0 < lamL) (hlamV : 0 < lamV) (hlamU : 0 ≤ lamU) (hpa : 0 ≤ pa)
    (hPt : 0 < Pt) (hGc : 0 < Gc) (hN0 : 0 < N0) (hB : 0 < B)
    (hdecay : 0 < κf ∨ (0 ≤ κf ∧ 2 < α))
    (hind : IndepFun Φh Φv Pveh)
    (hΦh : TauCeti.Probability.IsPoissonRandomMeasure Pveh Φh ((lamL : ℝ≥0∞) • volume))
    (hΦv : TauCeti.Probability.IsPoissonRandomMeasure Pveh Φv ((lamL : ℝ≥0∞) • volume))
    (hCox : IsCoxProcess Pveh Ψth fun ω ↦ mplpLosIntensity a b H lamV (Φh ω) (Φv ω))
    (hM : TauCeti.Probability.IsPoissonRandomMeasure Puav M
      ((ENNReal.ofReal (effectiveInterfererDensity γ lamU pa) •
        (volume : Measure (ℝ × ℝ))).prod interfererMarkLaw)) (τ : ℝ) :
    let P := Pveh.prod ((expMeasure 1).prod Puav)
    let L : Ωveh × ℝ × Ωuav → ℕ := fun ω ↦ ⌊(Ψth ω.1 (cartesianSectorRegion rs γ)).toNNReal⌋₊
    let Svar : Ωveh × ℝ × Ωuav → ℝ := actualVehicleSINR Ψth M a b H γ Pt Gc α κf N0 k
    let pcExact : ℕ → ℝ → ℝ := fun m t ↦ (P[| {ω | L ω = m}]).real {ω | t < Svar ω}
    let pLoad : ℕ → ℝ := fun m ↦ sectorLoadPMF a b H γ (lamL : ℝ) (lamV : ℝ) m rs
    P[| {ω | nthNearestDetectableDist (Ψth ω.1) γ k ≤ ENNReal.ofReal rs}] =
        P[| {ω | k ≤ L ω}] ∧
      (P[| {ω | nthNearestDetectableDist (Ψth ω.1) γ k ≤ ENNReal.ofReal rs}]).real
          {ω | τ < downlinkRate B (L ω) (Svar ω)} =
        kthVehicleRateCoverage pLoad pcExact B k τ ∧
      (k = 1 →
        (P[| {ω | nthNearestDetectableDist (Ψth ω.1) γ 1 ≤ ENNReal.ofReal rs}]).real
            {ω | τ < downlinkRate B (L ω) (Svar ω)} =
          nearestVehicleRateCoverage pLoad pcExact B τ) ∧
      P.real {ω | k ≤ L ω ∧ τ < downlinkRate B (L ω) (Svar ω)} =
        typicalKthVehicleRateCoverage pLoad pcExact B k τ ∧
      (∀ᵐ ω ∂P,
        ennrealAggregateInterference M a b H Pt Gc α κf (0, 0)
          (nthNearestDetectableDist (Ψth ω.1) γ k).toReal ω.2.2 < ∞) := by
  have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  have : IsProbabilityMeasure Puav := hM.isProbabilityMeasure
  let Pch : Measure (ℝ × Ωuav) := (expMeasure 1).prod Puav
  let P : Measure (Ωveh × ℝ × Ωuav) := Pveh.prod Pch
  let L : Ωveh × ℝ × Ωuav → ℕ := fun ω ↦ ⌊(Ψth ω.1 (cartesianSectorRegion rs γ)).toNNReal⌋₊
  let Svar : Ωveh × ℝ × Ωuav → ℝ := actualVehicleSINR Ψth M a b H γ Pt Gc α κf N0 k
  have hΨ_meas : Measurable Ψth := (isCoxProcess_iff.mp hCox).2.1
  have hL_meas : Measurable L := Nat.measurable_floor.comp (ENNReal.measurable_toNNReal.comp
    ((Measure.measurable_coe (measurableSet_cartesianSectorRegion rs γ)).comp
      (hΨ_meas.comp measurable_fst)))
  have hR_meas : Measurable fun ω₁ : Ωveh ↦ nthNearestDetectableDist (Ψth ω₁) γ k :=
    (measurable_nthNearestDetectableDist γ k).comp hΨ_meas
  have hrk_meas : Measurable fun ω₁ : Ωveh ↦ (nthNearestDetectableDist (Ψth ω₁) γ k).toReal :=
    ENNReal.measurable_toReal.comp hR_meas
  have hI_enn_meas : Measurable fun ω : Ωveh × ℝ × Ωuav ↦
      ennrealAggregateInterference M a b H Pt Gc α κf (0, 0)
        (nthNearestDetectableDist (Ψth ω.1) γ k).toReal ω.2.2 :=
    (measurable_ennrealAggregateInterference_uncurry hM.measurable a b H Pt Gc α κf (0, 0)).comp
      ((measurable_snd.comp measurable_snd).prodMk (hrk_meas.comp measurable_fst))
  have hI_meas : Measurable fun ω : Ωveh × ℝ × Ωuav ↦
      (ennrealAggregateInterference M a b H Pt Gc α κf (0, 0)
        (nthNearestDetectableDist (Ψth ω.1) γ k).toReal ω.2.2).toReal :=
    ENNReal.measurable_toReal.comp hI_enn_meas
  have hd_meas : Measurable fun ω : Ωveh × ℝ × Ωuav ↦
      slantDist (nthNearestDetectableDist (Ψth ω.1) γ k).toReal H :=
    (continuous_slantDist H).measurable.comp (hrk_meas.comp measurable_fst)
  have hS_meas : Measurable Svar := by
    have hS_eq : Svar = fun ω : Ωveh × ℝ × Ωuav ↦
        ((Pt * Gc * ω.2.1) * slantDist (nthNearestDetectableDist (Ψth ω.1) γ k).toReal H ^ (-α) *
          Real.exp (-κf * slantDist (nthNearestDetectableDist (Ψth ω.1) γ k).toReal H)) /
          ((ennrealAggregateInterference M a b H Pt Gc α κf (0, 0)
            (nthNearestDetectableDist (Ψth ω.1) γ k).toReal ω.2.2).toReal + N0) := by
      ext ω
      simp [Svar, actualVehicleSINR_def, downlinkSINR_def]
    rw [hS_eq]
    exact ((((measurable_const.mul (measurable_fst.comp measurable_snd)).mul
      (hd_meas.pow_const (-α))).mul
      (Real.continuous_exp.measurable.comp (measurable_const.mul hd_meas))).div
      (hI_meas.add measurable_const))
  have hae_ho : ∀ᵐ ω ∂P, 0 ≤ ω.2.1 := by
    have h1 : ∀ᵐ x ∂expMeasure 1, 0 ≤ x :=
      (TauCeti.Probability.ae_pos_expMeasure 1).mono fun _ h ↦ h.le
    have h2 : ∀ᵐ p : ℝ × Ωuav ∂Pch, 0 ≤ p.1 :=
      (Measure.ae_prod_iff_ae_ae (measurableSet_le measurable_const measurable_fst)).mpr
        (h1.mono fun _ hx ↦ ae_of_all _ fun _ ↦ hx)
    exact (Measure.ae_prod_iff_ae_ae
      (measurableSet_le measurable_const (measurable_fst.comp measurable_snd))).mpr
      (ae_of_all _ fun _ ↦ h2)
  have hS_nn : ∀ᵐ ω ∂P, 0 ≤ Svar ω := by
    filter_upwards [hae_ho] with ω hho
    dsimp only [Svar]
    rw [actualVehicleSINR_def, downlinkSINR_def]
    have hd : 0 < slantDist (nthNearestDetectableDist (Ψth ω.1) γ k).toReal H :=
      slantDist_pos_of_pos_right _ hH
    have hdα : 0 ≤ slantDist (nthNearestDetectableDist (Ψth ω.1) γ k).toReal H ^ (-α) :=
      (Real.rpow_pos_of_pos hd _).le
    have hden : 0 <
        (ennrealAggregateInterference M a b H Pt Gc α κf (0, 0)
          (nthNearestDetectableDist (Ψth ω.1) γ k).toReal ω.2.2).toReal + N0 := by
      linarith [ENNReal.toReal_nonneg (a := ennrealAggregateInterference M a b H Pt Gc α κf (0, 0)
        (nthNearestDetectableDist (Ψth ω.1) γ k).toReal ω.2.2)]
    positivity
  have hfst : P.map Prod.fst = Pveh := Measure.fst_prod
  have hae_r1 := hCox.ae_exists_eq_natCast (measurableSet_cartesianSectorRegion (rs + 1) γ)
    (ae_mplpLosIntensity_cartesianSectorRegion_lt_top ha (by linarith : 0 ≤ rs + 1) hγ0 hγπ
      hΦh hΦv)
  have hae_r := hCox.ae_exists_eq_natCast (measurableSet_cartesianSectorRegion rs γ)
    (ae_mplpLosIntensity_cartesianSectorRegion_lt_top ha hrs.le hγ0 hγπ hΦh hΦv)
  have hae_set₁ :
      ({ω₁ : Ωveh | nthNearestDetectableDist (Ψth ω₁) γ k ≤ ENNReal.ofReal rs} : Set Ωveh) =ᵐ[Pveh]
        {ω₁ | k ≤ ⌊(Ψth ω₁ (cartesianSectorRegion rs γ)).toNNReal⌋₊} := by
    filter_upwards [hae_r1, hae_r] with ω₁ ⟨m₁, hm₁⟩ ⟨m, hm⟩
    have hlt_top : Ψth ω₁ (cartesianSectorRegion (rs + 1) γ) < ∞ :=
      hm₁ ▸ ENNReal.natCast_lt_top m₁
    change (nthNearestDetectableDist (Ψth ω₁) γ k ≤ ENNReal.ofReal rs) ↔
      (k ≤ ⌊(Ψth ω₁ (cartesianSectorRegion rs γ)).toNNReal⌋₊)
    rw [nthNearestDetectableDist_le_ofReal_iff hrs.le hlt_top, hm]
    simp [Nat.cast_le]
  have hae_set :
      ({ω : Ωveh × ℝ × Ωuav |
        nthNearestDetectableDist (Ψth ω.1) γ k ≤ ENNReal.ofReal rs} : Set (Ωveh × ℝ × Ωuav)) =ᵐ[P]
        {ω | k ≤ L ω} := by
    have hm1 : MeasurableSet {ω₁ : Ωveh |
        nthNearestDetectableDist (Ψth ω₁) γ k ≤ ENNReal.ofReal rs} :=
      measurableSet_le hR_meas measurable_const
    have hm2 : MeasurableSet {ω₁ : Ωveh |
        k ≤ ⌊(Ψth ω₁ (cartesianSectorRegion rs γ)).toNNReal⌋₊} :=
      (Nat.measurable_floor.comp (ENNReal.measurable_toNNReal.comp
        ((Measure.measurable_coe (measurableSet_cartesianSectorRegion rs γ)).comp hΨ_meas)))
        measurableSet_Ici
    have hm_set : MeasurableSet {ω₁ : Ωveh |
        (nthNearestDetectableDist (Ψth ω₁) γ k ≤ ENNReal.ofReal rs) ↔
          (k ≤ ⌊(Ψth ω₁ (cartesianSectorRegion rs γ)).toNNReal⌋₊)} := by
      exact (hm1.inter hm2).union (hm1.compl.inter hm2.compl) |>.congr (by
        ext ω₁; simp only [mem_union, mem_inter_iff, mem_compl_iff, mem_ofPred_eq]; tauto)
    have hae_eq₁ : ∀ᵐ ω₁ : Ωveh ∂Pveh,
        (nthNearestDetectableDist (Ψth ω₁) γ k ≤ ENNReal.ofReal rs) ↔
          (k ≤ ⌊(Ψth ω₁ (cartesianSectorRegion rs γ)).toNNReal⌋₊) :=
      hae_set₁
    rw [ae_iff] at hae_eq₁
    have hae_fst : ∀ᵐ ω : Ωveh × ℝ × Ωuav ∂P,
        (nthNearestDetectableDist (Ψth ω.1) γ k ≤ ENNReal.ofReal rs) ↔
          (k ≤ ⌊(Ψth ω.1 (cartesianSectorRegion rs γ)).toNNReal⌋₊) := by
      rw [ae_iff]
      have hpre : {ω : Ωveh × ℝ × Ωuav |
          ¬((nthNearestDetectableDist (Ψth ω.1) γ k ≤ ENNReal.ofReal rs) ↔
            (k ≤ ⌊(Ψth ω.1 (cartesianSectorRegion rs γ)).toNNReal⌋₊))} =
          Prod.fst ⁻¹' ({ω₁ : Ωveh |
            (nthNearestDetectableDist (Ψth ω₁) γ k ≤ ENNReal.ofReal rs) ↔
              (k ≤ ⌊(Ψth ω₁ (cartesianSectorRegion rs γ)).toNNReal⌋₊)}ᶜ) := rfl
      rw [hpre, ← Measure.map_apply measurable_fst hm_set.compl, hfst]
      exact hae_eq₁
    exact hae_fst
  have hcond_eq :
      P[| {ω | nthNearestDetectableDist (Ψth ω.1) γ k ≤ ENNReal.ofReal rs}] =
        P[| {ω | k ≤ L ω}] := by
    rw [ProbabilityTheory.cond, ProbabilityTheory.cond, measure_congr hae_set,
      Measure.restrict_congr_set hae_set]
  have hcdf_eq :
      P.real {ω | nthNearestDetectableDist (Ψth ω.1) γ k ≤ ENNReal.ofReal rs} =
        nthNearestVehicleCDF a b H γ (lamL : ℝ) (lamV : ℝ) k rs := by
    have hm1 : MeasurableSet {ω₁ : Ωveh |
        nthNearestDetectableDist (Ψth ω₁) γ k ≤ ENNReal.ofReal rs} :=
      measurableSet_le hR_meas measurable_const
    rw [show {ω : Ωveh × ℝ × Ωuav |
        nthNearestDetectableDist (Ψth ω.1) γ k ≤ ENNReal.ofReal rs} =
        Prod.fst ⁻¹' {ω₁ : Ωveh |
          nthNearestDetectableDist (Ψth ω₁) γ k ≤ ENNReal.ofReal rs} from rfl,
      measureReal_def, ← Measure.map_apply measurable_fst hm1, hfst, ← measureReal_def]
    exact measureReal_nthNearestDetectableDist_le ha hrs.le hγ0 hγπ hind hΦh hΦv hCox k
  have hpos_L : 0 < P.real {ω | k ≤ L ω} := by
    rw [← measureReal_congr hae_set, hcdf_eq]
    exact nthNearestVehicleCDF_pos ha b H hrs hγ0 hγπ
      (NNReal.coe_pos.mpr hlamL) (NNReal.coe_pos.mpr hlamV) k
  have hpmf : (fun m : ℕ ↦ P.real {ω | L ω = m}) =
      fun m ↦ sectorLoadPMF a b H γ (lamL : ℝ) (lamV : ℝ) m rs := by
    ext m
    have hm_set : MeasurableSet
        {ω₁ : Ωveh | ⌊(Ψth ω₁ (cartesianSectorRegion rs γ)).toNNReal⌋₊ = m} :=
      (Nat.measurable_floor.comp (ENNReal.measurable_toNNReal.comp
        ((Measure.measurable_coe (measurableSet_cartesianSectorRegion rs γ)).comp hΨ_meas)))
        (measurableSet_singleton m)
    rw [show {ω : Ωveh × ℝ × Ωuav | L ω = m} =
        Prod.fst ⁻¹' {ω₁ : Ωveh | ⌊(Ψth ω₁ (cartesianSectorRegion rs γ)).toNNReal⌋₊ = m} from rfl,
      measureReal_def, ← Measure.map_apply measurable_fst hm_set, hfst, ← measureReal_def]
    exact measureReal_sectorVehicleCount_eq_sectorLoadPMF ha hrs.le hγ0 hγπ hind hΦh hΦv hCox m
  have hae_I_fin : ∀ᵐ ω ∂P,
      ennrealAggregateInterference M a b H Pt Gc α κf (0, 0)
        (nthNearestDetectableDist (Ψth ω.1) γ k).toReal ω.2.2 < ∞ := by
    refine (Measure.ae_prod_iff_ae_ae (measurableSet_lt hI_enn_meas measurable_const)).mpr
      (ae_of_all _ fun ω₁ ↦ ?_)
    have hfin_uav : ∀ᵐ ω₃ ∂Puav,
        ennrealAggregateInterference M a b H Pt Gc α κf (0, 0)
          (nthNearestDetectableDist (Ψth ω₁) γ k).toReal ω₃ < ∞ :=
      (laplace_aggregateInterference_eq ha b hH hγ0.le hlamU hpa hPt.le hGc.le (0, 0)
        ENNReal.toReal_nonneg hdecay hM).1
    have hslice_meas : MeasurableSet {p : ℝ × Ωuav |
        ennrealAggregateInterference M a b H Pt Gc α κf (0, 0)
          (nthNearestDetectableDist (Ψth ω₁) γ k).toReal p.2 < ∞} :=
      measurableSet_lt
        (((measurable_ennrealAggregateInterference_uncurry hM.measurable a b H Pt Gc α κf
          (0, 0)).comp (measurable_id.prodMk measurable_const)).comp measurable_snd)
        measurable_const
    exact (Measure.ae_prod_iff_ae_ae hslice_meas).mpr (ae_of_all _ fun _ ↦ hfin_uav)
  obtain ⟨_, hcond_k, hk1_fn, htyp⟩ :=
    cond_downlinkRate_gt_of_fixedSINR hL_meas hS_meas hS_nn hB hk hpos_L τ
  rw [hpmf] at hcond_k hk1_fn htyp
  refine ⟨hcond_eq, hcond_eq ▸ hcond_k, fun hk1 ↦ ?_, htyp, hae_I_fin⟩
  subst hk1
  have hce1 :
      P[| {ω | nthNearestDetectableDist (Ψth ω.1) γ 1 ≤ ENNReal.ofReal rs}] =
        P[| {ω | 1 ≤ L ω}] := hcond_eq
  rw [hce1]
  exact hk1_fn rfl

private lemma sigmaFinite_ofReal_smul_vol2D (c : ℝ) :
    SigmaFinite (ENNReal.ofReal c • (volume : Measure (ℝ × ℝ))) :=
  ⟨⟨⟨spanningSets volume, fun _ ↦ trivial, fun n ↦ by
      rw [smul_apply, smul_eq_mul]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_spanningSets_lt_top volume n),
    iUnion_spanningSets volume⟩⟩⟩

/-- Existence of a canonical joint product probability space `P = Pveh.prod ((expMeasure 1).prod
Puav)` carrying independent 1D road PPPs `Φh, Φv`, the MPLP-PPP vehicle Cox process `Ψ` and its
LoS-thinned Cox process `Ψth`, Rayleigh fading `expMeasure 1`, and active-thinned marked
interfering UAV PPP `M`, simultaneously realizing `sectorVehiclePGF`, `sectorLoadPMF`,
`nthNearestVehicleCDF`, `uavActivationProb`, `interferenceLaplaceTransform`,
`kthVehicleCoverageProb`, and the exact conditional and typical downlink rate coverages. -/
theorem exists_joint_sensing_comm_realization
    {a : ℝ} (ha : 0 ≤ a) (b : ℝ) {H γ rs : ℝ} (lamL lamV : ℝ≥0)
    (hlamL : 0 < lamL) (hlamV : 0 < lamV) {lamU Pt Gc α κf N0 : ℝ}
    (hH : 0 < H) (hγ0 : 0 < γ) (hγπ : γ < Real.pi) (hrs : 0 < rs)
    (hlamU : 0 ≤ lamU) (hPt : 0 < Pt) (hGc : 0 < Gc) (hN0 : 0 < N0)
    (hdecay : 0 < κf ∨ (0 ≤ κf ∧ 2 < α)) :
    let pa := uavActivationProb a b H (lamL : ℝ) (lamV : ℝ) rs
    ∃ (Ωveh Ωuav : Type) (_ : MeasurableSpace Ωveh) (_ : MeasurableSpace Ωuav)
      (Pveh : Measure Ωveh) (Puav : Measure Ωuav)
      (Φh Φv : Ωveh → Measure ℝ) (Ψ Ψth : Ωveh → Measure (ℝ × ℝ))
      (M : Ωuav → Measure ((ℝ × ℝ) × InterfererMark))
      (P : Measure (Ωveh × ℝ × Ωuav)),
      IsProbabilityMeasure Pveh ∧ IsProbabilityMeasure Puav ∧ IsProbabilityMeasure P ∧
      IndepFun Φh Φv Pveh ∧
      TauCeti.Probability.IsPoissonRandomMeasure Pveh Φh ((lamL : ℝ≥0∞) • volume) ∧
      TauCeti.Probability.IsPoissonRandomMeasure Pveh Φv ((lamL : ℝ≥0∞) • volume) ∧
      IsCoxProcess Pveh Ψ (fun ω ↦ mplpVehicleIntensity lamV (Φh ω) (Φv ω)) ∧
      IsCoxProcess Pveh Ψth (fun ω ↦ mplpLosIntensity a b H lamV (Φh ω) (Φv ω)) ∧
      (∀ ω A, Ψth ω A ≤ Ψ ω A) ∧
      TauCeti.Probability.IsPoissonRandomMeasure Puav M
        ((ENNReal.ofReal (effectiveInterfererDensity γ lamU pa) •
          (volume : Measure (ℝ × ℝ))).prod interfererMarkLaw) ∧
      P = Pveh.prod ((expMeasure 1).prod Puav) ∧
      (∀ s : ℝ, |s| ≤ 1 →
        TauCeti.Probability.pgf
          (fun ω ↦ ⌊(Ψth ω.1 (cartesianSectorRegion rs γ)).toNNReal⌋₊) P s =
          sectorVehiclePGF a b H rs γ (lamL : ℝ) (lamV : ℝ) s) ∧
      (∀ m : ℕ,
        P.real {ω | ⌊(Ψth ω.1 (cartesianSectorRegion rs γ)).toNNReal⌋₊ = m} =
          sectorLoadPMF a b H γ (lamL : ℝ) (lamV : ℝ) m rs) ∧
      (∀ n : ℕ, ∀ r : ℝ, 0 ≤ r →
        P.real {ω | nthNearestDetectableDist (Ψth ω.1) γ n ≤ ENNReal.ofReal r} =
          nthNearestVehicleCDF a b H γ (lamL : ℝ) (lamV : ℝ) n r) ∧
      (P.real {ω | 1 ≤ Ψth ω.1 (closedDisk2D (0, 0) rs)} = pa) ∧
      (∀ rk s : ℝ, 0 ≤ rk → 0 ≤ s →
        ∫ ω, Real.exp (-s * aggregateInterference M a b H Pt Gc α κf (0, 0) rk ω.2.2) ∂P =
          interferenceLaplaceTransform a b H γ lamU pa Pt Gc α κf rk s) ∧
      (∀ k : ℕ, 1 ≤ k → ∀ τc : ℝ, 0 ≤ τc →
        (P[| {ω | nthNearestDetectableDist (Ψth ω.1) γ k ≤ ENNReal.ofReal rs}]).real
          {ω | τc < downlinkSINR Pt Gc ω.2.1
            (slantDist (nthNearestDetectableDist (Ψth ω.1) γ k).toReal H) α κf
            (ennrealAggregateInterference M a b H Pt Gc α κf (0, 0)
              (nthNearestDetectableDist (Ψth ω.1) γ k).toReal ω.2.2).toReal N0} =
          kthVehicleCoverageProb a b H γ (lamL : ℝ) (lamV : ℝ) lamU pa Pt Gc α κf N0
            k rs τc) ∧
      (∀ (B : ℝ), 0 < B → ∀ (k : ℕ), 1 ≤ k → ∀ (τ : ℝ),
        let L : Ωveh × ℝ × Ωuav → ℕ :=
          fun ω ↦ ⌊(Ψth ω.1 (cartesianSectorRegion rs γ)).toNNReal⌋₊
        let Svar : Ωveh × ℝ × Ωuav → ℝ := actualVehicleSINR Ψth M a b H γ Pt Gc α κf N0 k
        let pcExact : ℕ → ℝ → ℝ := fun m t ↦ (P[| {ω | L ω = m}]).real {ω | t < Svar ω}
        let pLoad : ℕ → ℝ := fun m ↦ sectorLoadPMF a b H γ (lamL : ℝ) (lamV : ℝ) m rs
        (P[| {ω | nthNearestDetectableDist (Ψth ω.1) γ k ≤ ENNReal.ofReal rs}]).real
            {ω | τ < downlinkRate B (L ω) (Svar ω)} =
          kthVehicleRateCoverage pLoad pcExact B k τ ∧
        (k = 1 →
          (P[| {ω | nthNearestDetectableDist (Ψth ω.1) γ 1 ≤ ENNReal.ofReal rs}]).real
              {ω | τ < downlinkRate B (L ω) (Svar ω)} =
            nearestVehicleRateCoverage pLoad pcExact B τ) ∧
        P.real {ω | k ≤ L ω ∧ τ < downlinkRate B (L ω) (Svar ω)} =
          typicalKthVehicleRateCoverage pLoad pcExact B k τ) := by
  dsimp only
  let pa := uavActivationProb a b H (lamL : ℝ) (lamV : ℝ) rs
  have hpa : 0 ≤ pa :=
    (uavActivationProb_mem_Ico ha b H lamL.coe_nonneg lamV.coe_nonneg hrs.le).1
  obtain ⟨Ωveh, _, Pveh, Φh, Φv, Ψ, Ψth, hPveh, hind, hΦh, hΦv, hCoxPsi, hCox, hsub, _⟩ :=
    exists_omniVehicleCount_realization lamL lamV ha b H hrs.le
  let Λs : Measure (ℝ × ℝ) :=
    ENNReal.ofReal (effectiveInterfererDensity γ lamU pa) • (volume : Measure (ℝ × ℝ))
  have : SigmaFinite Λs := sigmaFinite_ofReal_smul_vol2D _
  let Λm : Measure ((ℝ × ℝ) × InterfererMark) := Λs.prod interfererMarkLaw
  let Ωuav := Measure ((ℝ × ℝ) × InterfererMark)
  let Puav : Measure Ωuav := Λm.poissonLaw
  have hM : TauCeti.Probability.IsPoissonRandomMeasure Puav id Λm :=
    TauCeti.Probability.isPoissonRandomMeasure_poissonLaw Λm
  have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  have : IsProbabilityMeasure Puav := hM.isProbabilityMeasure
  let P : Measure (Ωveh × ℝ × Ωuav) := Pveh.prod ((expMeasure 1).prod Puav)
  have hfst : P.map Prod.fst = Pveh := Measure.fst_prod
  have hsnd2 : P.map (Prod.snd ∘ Prod.snd) = Puav := by
    rw [← Measure.map_map measurable_snd measurable_snd]
    change (P.snd).snd = Puav; dsimp [P]; rw [Measure.snd_prod, Measure.snd_prod]
  have hΨ_meas : Measurable Ψth := (isCoxProcess_iff.mp hCox).2.1
  have hN_meas : Measurable fun ω₁ : Ωveh ↦ ⌊(Ψth ω₁ (cartesianSectorRegion rs γ)).toNNReal⌋₊ :=
    Nat.measurable_floor.comp (ENNReal.measurable_toNNReal.comp
      ((Measure.measurable_coe (measurableSet_cartesianSectorRegion rs γ)).comp hΨ_meas))
  have hproj1 {E : Set Ωveh} (hE : MeasurableSet E) :
      P.real (Prod.fst ⁻¹' E) = Pveh.real E := by
    rw [measureReal_def, ← Measure.map_apply measurable_fst hE, hfst, ← measureReal_def]
  refine ⟨Ωveh, Ωuav, inferInstance, inferInstance, Pveh, Puav, Φh, Φv, Ψ, Ψth, id, P,
    hPveh, inferInstance, inferInstance, hind, hΦh, hΦv, hCoxPsi, hCox, hsub, hM, rfl,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro s hs
    change TauCeti.Probability.pgf
      ((fun ω₁ : Ωveh ↦ ⌊(Ψth ω₁ (cartesianSectorRegion rs γ)).toNNReal⌋₊) ∘ Prod.fst) P s = _
    rw [← TauCeti.Probability.pgf_map (hN_meas.comp measurable_fst).aemeasurable s,
      ← Measure.map_map hN_meas measurable_fst, hfst,
      TauCeti.Probability.pgf_map hN_meas.aemeasurable s]
    exact pgf_sectorVehicleCount_eq ha hrs.le hγ0 hγπ hind hΦh hΦv hCox hs
  · intro m
    have hm_meas : MeasurableSet
        {ω₁ : Ωveh | ⌊(Ψth ω₁ (cartesianSectorRegion rs γ)).toNNReal⌋₊ = m} :=
      hN_meas (measurableSet_singleton m)
    rw [show {ω : Ωveh × ℝ × Ωuav | ⌊(Ψth ω.1 (cartesianSectorRegion rs γ)).toNNReal⌋₊ = m} =
        Prod.fst ⁻¹' {ω₁ | ⌊(Ψth ω₁ (cartesianSectorRegion rs γ)).toNNReal⌋₊ = m} from rfl,
      hproj1 hm_meas]
    exact measureReal_sectorVehicleCount_eq_sectorLoadPMF ha hrs.le hγ0 hγπ hind hΦh hΦv hCox m
  · intro n r hr
    have hRn_meas : MeasurableSet
        {ω₁ : Ωveh | nthNearestDetectableDist (Ψth ω₁) γ n ≤ ENNReal.ofReal r} :=
      measurableSet_le ((measurable_nthNearestDetectableDist γ n).comp hΨ_meas) measurable_const
    rw [show {ω : Ωveh × ℝ × Ωuav | nthNearestDetectableDist (Ψth ω.1) γ n ≤ ENNReal.ofReal r} =
        Prod.fst ⁻¹' {ω₁ | nthNearestDetectableDist (Ψth ω₁) γ n ≤ ENNReal.ofReal r} from rfl,
      hproj1 hRn_meas]
    exact measureReal_nthNearestDetectableDist_le ha hr hγ0 hγπ hind hΦh hΦv hCox n
  · have hD_meas : MeasurableSet {ω₁ : Ωveh | 1 ≤ Ψth ω₁ (closedDisk2D (0, 0) rs)} :=
      measurableSet_le measurable_const
        ((Measure.measurable_coe (measurableSet_closedDisk2D (0, 0) rs)).comp hΨ_meas)
    rw [show {ω : Ωveh × ℝ × Ωuav | 1 ≤ Ψth ω.1 (closedDisk2D (0, 0) rs)} =
        Prod.fst ⁻¹' {ω₁ | 1 ≤ Ψth ω₁ (closedDisk2D (0, 0) rs)} from rfl, hproj1 hD_meas]
    exact (voidProb_closedDisk2D_eq_uavIdleProb ha hrs.le hind hΦh hΦv hCox).2
  · intro rk s hrk hs
    obtain ⟨_, hint, _, hlap⟩ := laplace_aggregateInterference_eq ha b hH hγ0.le hlamU hpa
      hPt.le hGc.le (0, 0) hrk hdecay hM
    have hg_asm : AEStronglyMeasurable
        (fun ω₃ : Ωuav ↦ Real.exp (-s * aggregateInterference id a b H Pt Gc α κf (0, 0) rk ω₃))
        (P.map (Prod.snd ∘ Prod.snd)) := by
      rw [hsnd2]; exact Real.continuous_exp.comp_aestronglyMeasurable (hint.1.const_mul (-s))
    change ∫ ω, Real.exp (-s * aggregateInterference id a b H Pt Gc α κf (0, 0) rk
        ((Prod.snd ∘ Prod.snd) ω)) ∂P = _
    rw [← integral_map (measurable_snd.comp measurable_snd).aemeasurable hg_asm, hsnd2]
    exact hlap hs
  · intro k hk τc hτc
    exact (cond_downlinkSINR_gt_eq_kthVehicleCoverageProb ha b hk hH hγ0 hγπ hrs hlamL hlamV
      hlamU hpa hPt hGc hN0 hτc hdecay hind hΦh hΦv hCox hM).2
  · intro B hB k hk τ
    have hrc := cond_cox_downlinkRate_gt_eq ha b hk hH hγ0 hγπ hrs hlamL hlamV hlamU hpa
      hPt hGc hN0 hB hdecay hind hΦh hΦv hCox hM τ
    exact ⟨hrc.2.1, hrc.2.2.1, hrc.2.2.2.1⟩

end Papers.arxiv_2606_28940
