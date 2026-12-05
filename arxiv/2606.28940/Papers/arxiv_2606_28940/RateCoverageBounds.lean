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
public import Papers.arxiv_2606_28940.UrbanBenchmarks

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Analytical Bounds for the Rate Coverage Display Counterexample

This module establishes the concrete finite-parameter analytical lower bounds needed to separate
the exact conditional and typical rate coverages on the MPLP-PPP Cox + Rayleigh + marked shot-noise
model from the literal displayed formulas of Theorem 6, Corollary 6.1, Corollary 6.2, and
Appendix F in `arXiv:2606.28940v1`.

## Parameter regime

With $a = 1/200$, $b = 1/10$, $H = 1/2$, $\gamma = \pi/2$, $r_{\mathrm{s}} = 3$,
$\lambda_\ell = 24$, $\lambda = 1$, $\lambda_u = 1/5$, $P_{\mathrm{t}} = 1$, $G_{\mathrm{c}} =
4/3$, $\alpha = 2$, $\kappa_f = 360$, $N_0 = 10^{-136}$, $B = 1$, and $\tau = 120$ (so
$t_1 = 2^{120} - 1$ and $t_2 = 2^{240} - 1$), this module proves:
- `cx_kthCoverage_ge`: $\mathrm{p}_{\mathrm{c}}^1(t_1) \ge 72 / 100$ by bounding the desired-link
  thermal noise and interference Laplace transform on $[0, 0.35]$ and box-bounding the horizontal
  and vertical chord intensities to obtain $F_{R_1}(0.35) \ge 80 / 100$;
- `cx_gp0_rs_ge` and `cx_p1_rs_pos_and_lb`: $g'(0, 3) \ge 1505 / 100$ and a positive explicit lower
  bound on the sector load probability $p_1(3)$.

## Source correspondence

- `uav_isac_f.tex` (`arXiv:2606.28940v1`):
  Section IV (Theorem 6, Corollaries 6.1–6.2, lines 1070–1106) and Appendix F (`\label{rcproof}`,
  lines 2000–2020).
- Companion theorem proving the full stochastic separation:
  `Papers/arxiv_2606_28940/RateCoverageCounterexample.lean`.
-/

public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2606_28940

/-! ### Counterexample parameters and trigonometric / exponential bounds -/

/-- Counterexample urban LoS parameter $a = 1 / 200$. -/
def cxA : ℝ := 1 / 200

/-- Defining equation for `cxA`. -/
lemma cxA_def : cxA = 1 / 200 := (rfl)

/-- Counterexample urban LoS steepness parameter $b = 1 / 10$. -/
def cxB : ℝ := 1 / 10

/-- Defining equation for `cxB`. -/
lemma cxB_def : cxB = 1 / 10 := (rfl)

/-- Counterexample UAV altitude $H = 1 / 2$. -/
def cxH : ℝ := 1 / 2

/-- Defining equation for `cxH`. -/
lemma cxH_def : cxH = 1 / 2 := (rfl)

/-- Counterexample antenna beamwidth $\gamma = \pi / 2$. -/
def cxGamma : ℝ := Real.pi / 2

/-- Defining equation for `cxGamma`. -/
lemma cxGamma_def : cxGamma = Real.pi / 2 := (rfl)

/-- Counterexample maximum sensing radius $r_{\mathrm{s}} = 3$. -/
def cxRs : ℝ := 3

/-- Defining equation for `cxRs`. -/
lemma cxRs_def : cxRs = 3 := (rfl)

/-- Counterexample Manhattan road density $\lambda_\ell = 24$. -/
def cxLamL : ℝ≥0 := 24

/-- Defining equation for `cxLamL`. -/
lemma cxLamL_def : cxLamL = 24 := (rfl)

/-- Counterexample 1D vehicle density $\lambda = 1$. -/
def cxLamV : ℝ≥0 := 1

/-- Defining equation for `cxLamV`. -/
lemma cxLamV_def : cxLamV = 1 := (rfl)

/-- Counterexample interfering UAV density $\lambda_u = 1 / 5$. -/
def cxLamU : ℝ := 1 / 5

/-- Defining equation for `cxLamU`. -/
lemma cxLamU_def : cxLamU = 1 / 5 := (rfl)

/-- Counterexample transmit power $P_{\mathrm{t}} = 1$. -/
def cxPt : ℝ := 1

/-- Defining equation for `cxPt`. -/
lemma cxPt_def : cxPt = 1 := (rfl)

/-- Counterexample main-lobe communication gain $G_{\mathrm{c}} = 4 / 3$. -/
def cxGc : ℝ := 4 / 3

/-- Defining equation for `cxGc`. -/
lemma cxGc_def : cxGc = 4 / 3 := (rfl)

/-- Counterexample path-loss exponent $\alpha = 2$. -/
def cxAlpha : ℝ := 2

/-- Defining equation for `cxAlpha`. -/
lemma cxAlpha_def : cxAlpha = 2 := (rfl)

/-- Counterexample molecular absorption coefficient $\kappa_f = 360$. -/
def cxKappaF : ℝ := 360

/-- Defining equation for `cxKappaF`. -/
lemma cxKappaF_def : cxKappaF = 360 := (rfl)

/-- Counterexample thermal noise power $N_0 = 10^{-136}$. -/
def cxN0 : ℝ := ((1 / 10 : ℝ) ^ 17) ^ 8

/-- Defining equation for `cxN0`. -/
lemma cxN0_def : cxN0 = (1 / 10 : ℝ) ^ 136 := by
  dsimp [cxN0]
  rw [← pow_mul]

/-- Counterexample system bandwidth $B = 1$. -/
def cxBw : ℝ := 1

/-- Defining equation for `cxBw`. -/
lemma cxBw_def : cxBw = 1 := (rfl)

/-- Counterexample target rate threshold $\tau = 120$. -/
def cxTau : ℝ := 120

/-- Defining equation for `cxTau`. -/
lemma cxTau_def : cxTau = 120 := (rfl)

lemma cxGamma_pos : 0 < cxGamma := by dsimp [cxGamma]; positivity

lemma cxGamma_lt_pi : cxGamma < Real.pi := by dsimp [cxGamma]; linarith [Real.pi_pos]

lemma cxRs_pos : 0 < cxRs := by dsimp [cxRs]; norm_num

lemma cxLamL_pos : 0 < cxLamL := by dsimp [cxLamL]; norm_num

lemma cxLamV_pos : 0 < cxLamV := by dsimp [cxLamV]; norm_num

lemma cxN0_pos : 0 < cxN0 := by dsimp [cxN0]; positivity

lemma cx_sin_gamma_div_two : Real.sin (cxGamma / 2) = √2 / 2 := by
  dsimp [cxGamma]
  rw [show Real.pi / 2 / 2 = Real.pi / 4 by ring, Real.sin_pi_div_four]

lemma cx_tan_gamma_div_two : Real.tan (cxGamma / 2) = 1 := by
  dsimp [cxGamma]
  rw [show Real.pi / 2 / 2 = Real.pi / 4 by ring, Real.tan_pi_div_four]

lemma cx_cos_div_sin_gamma_div_two : Real.cos (cxGamma / 2) / Real.sin (cxGamma / 2) = 1 := by
  dsimp [cxGamma]
  rw [show Real.pi / 2 / 2 = Real.pi / 4 by ring, Real.cos_pi_div_four, Real.sin_pi_div_four,
    div_self (by positivity)]

lemma cx_sin_gamma_div_two_bounds : (7 / 10 : ℝ) ≤ Real.sin (cxGamma / 2) ∧
    Real.sin (cxGamma / 2) ≤ (71 / 100 : ℝ) := by
  rw [cx_sin_gamma_div_two]
  have h1 : (14 / 10 : ℝ) ≤ √2 := Real.le_sqrt_of_sq_le (by norm_num)
  have h2 : √2 ≤ (142 / 100 : ℝ) := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  exact ⟨by linarith, by linarith⟩

/-- Uniform LoS probability floor $99 / 100 \le p_{\mathsf{L}}(r, H)$ at the counterexample
parameters. -/
lemma cx_losProb_ge (r : ℝ) : (99 / 100 : ℝ) ≤ losProb cxA cxB r cxH := by
  have hr_ge : (0 : ℝ) ≤ elevationAngle r cxH := by
    rw [elevationAngle_def]
    split_ifs with h
    · have h1 : Real.arctan (r / cxH) < Real.pi / 2 := Real.arctan_lt_pi_div_two _
      linarith
    · exfalso; have hH_le : cxH ≤ 0 := not_lt.mp h; dsimp [cxH] at hH_le; linarith
  have hexp_arg :
      -cxB * ((180 / Real.pi) * elevationAngle r cxH - cxA) ≤ 1 / 2000 := by
    have hpi : 0 ≤ (180 / Real.pi) * elevationAngle r cxH :=
      mul_nonneg (div_nonneg (by norm_num) Real.pi_pos.le) hr_ge
    dsimp [cxA, cxB]; nlinarith
  have hexp_bound : Real.exp (1 / 2000 : ℝ) ≤ 2000 / 1999 := by
    have hadd := Real.add_one_le_exp (-(1 / 2000 : ℝ))
    rw [Real.exp_neg] at hadd
    have hmul : (1999 / 2000 : ℝ) ≤ (Real.exp (1 / 2000 : ℝ))⁻¹ := by linarith
    have hinv := inv_anti₀ (by norm_num : (0 : ℝ) < 1999 / 2000) hmul
    rw [inv_inv] at hinv
    linarith
  have hexp_le :
      Real.exp (-cxB * ((180 / Real.pi) * elevationAngle r cxH - cxA)) ≤ 2000 / 1999 :=
    (Real.exp_le_exp.mpr hexp_arg).trans hexp_bound
  have hden_le :
      1 + cxA * Real.exp (-cxB * ((180 / Real.pi) * elevationAngle r cxH - cxA)) ≤
        2009 / 1999 := by
    have hca : (cxA : ℝ) ≤ 1 / 200 := by dsimp [cxA]; norm_num
    have ha0 : 0 ≤ cxA := by dsimp [cxA]; norm_num
    calc 1 + cxA * Real.exp (-cxB * ((180 / Real.pi) * elevationAngle r cxH - cxA))
        ≤ 1 + (1 / 200 : ℝ) * (2000 / 1999) := by gcongr
      _ = 2009 / 1999 := by norm_num
  have hden_pos :
      0 < 1 + cxA * Real.exp (-cxB * ((180 / Real.pi) * elevationAngle r cxH - cxA)) := by
    have ha0 : 0 ≤ cxA := by dsimp [cxA]; norm_num
    have he := Real.exp_nonneg (-cxB * ((180 / Real.pi) * elevationAngle r cxH - cxA))
    linarith [mul_nonneg ha0 he]
  rw [losProb_def]
  calc (99 / 100 : ℝ) ≤ 1 / (2009 / 1999 : ℝ) := by norm_num
    _ ≤ 1 / (1 + cxA * Real.exp (-cxB * ((180 / Real.pi) * elevationAngle r cxH - cxA))) :=
      one_div_le_one_div_of_le hden_pos hden_le

private lemma cx_exp_one_lt_272 : Real.exp 1 ≤ (272 / 100 : ℝ) := by
  linarith [Real.exp_one_lt_d9]

private lemma cx_exp_one_gt_2718 : (2718 / 1000 : ℝ) ≤ Real.exp 1 := by
  linarith [Real.exp_one_gt_d9]

private lemma cx_exp_one_lt_27183 : Real.exp 1 ≤ (27183 / 10000 : ℝ) := by
  linarith [Real.exp_one_lt_d9]

lemma cx_exp_nat_mul_le (n : ℕ) : Real.exp (n : ℝ) ≤ (272 / 100 : ℝ) ^ n := by
  rw [show (n : ℝ) = (n : ℝ) * 1 by ring, Real.exp_nat_mul]
  exact pow_le_pow_left₀ (Real.exp_pos 1).le cx_exp_one_lt_272 n

lemma cx_exp_neg_nat_le (n : ℕ) : Real.exp (-(n : ℝ)) ≤ (1000 / 2718 : ℝ) ^ n := by
  rw [Real.exp_neg, show (n : ℝ) = (n : ℝ) * 1 by ring, Real.exp_nat_mul, ← inv_pow]
  refine pow_le_pow_left₀ (inv_nonneg.mpr (Real.exp_pos 1).le) ?_ n
  rw [inv_le_iff_one_le_mul₀ (Real.exp_pos 1)]
  linarith [cx_exp_one_gt_2718]

lemma cx_exp_neg_nat_ge (n : ℕ) : (10000 / 27183 : ℝ) ^ n ≤ Real.exp (-(n : ℝ)) := by
  rw [Real.exp_neg, show (n : ℝ) = (n : ℝ) * 1 by ring, Real.exp_nat_mul, ← inv_pow]
  refine pow_le_pow_left₀ (by norm_num) ?_ n
  rw [le_inv_comm₀ (by norm_num) (Real.exp_pos 1), inv_div]
  exact cx_exp_one_lt_27183

lemma cx_intervalIntegrable_of_bounded {f : ℝ → ℝ} {a b C : ℝ} (hab : a ≤ b)
    (hf : Measurable f) (hbnd : ∀ x ∈ Icc a b, |f x| ≤ C) :
    IntervalIntegrable f volume a b := by
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le hab]
  refine (integrableOn_const (C := C) (by simp)).mono' hf.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
  simpa [Real.norm_eq_abs] using hbnd x hx

private lemma one_sub_exp_neg_ge_quad {x : ℝ} (hx : 0 ≤ x) :
    (x + x ^ 2 / 2) / (1 + x + x ^ 2 / 2) ≤ 1 - Real.exp (-x) := by
  have hquad : 1 + x + x ^ 2 / 2 ≤ Real.exp x := by
    have hsum := Real.sum_le_exp_of_nonneg hx 3
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one,
      Nat.factorial_two, Nat.cast_ofNat] at hsum
    linarith
  have hexp : Real.exp (-x) ≤ 1 / (1 + x + x ^ 2 / 2) := by
    rw [Real.exp_neg, one_div]
    exact inv_anti₀ (by nlinarith) hquad
  have hden : (0 : ℝ) < 1 + x + x ^ 2 / 2 := by nlinarith
  have heq : (x + x ^ 2 / 2) / (1 + x + x ^ 2 / 2) = 1 - 1 / (1 + x + x ^ 2 / 2) := by
    field_simp [hden.ne']; ring
  linarith

/-! ### Conditional coverage probability lower bound on `[0, 0.35]` -/

lemma cx_t1_eq : rateThresholdSINR cxBw cxTau 1 = (2 : ℝ) ^ 120 - 1 := by
  rw [rateThresholdSINR_def, cxBw, cxTau]
  norm_num [Real.rpow_natCast]

lemma cx_t2_eq : rateThresholdSINR cxBw cxTau 2 = (2 : ℝ) ^ 240 - 1 := by
  rw [rateThresholdSINR_def, cxBw, cxTau]
  norm_num [Real.rpow_natCast]

private lemma cx_slant_r0_bounds {r : ℝ} (hr0 : 0 ≤ r) (hr : r ≤ 7 / 20) :
    slantDist r cxH ^ 2 ≤ 149 / 400 ∧ slantDist r cxH ≤ 611 / 1000 := by
  have hsq : slantDist r cxH ^ 2 = r ^ 2 + (1 / 2 : ℝ) ^ 2 := by rw [sq_slantDist, cxH]
  have hr2 : r ^ 2 ≤ (7 / 20 : ℝ) ^ 2 := pow_le_pow_left₀ hr0 hr 2
  have hsq_le : slantDist r cxH ^ 2 ≤ 149 / 400 := by linarith
  have hd_le : slantDist r cxH ≤ 611 / 1000 := by
    rw [slantDist_def, cxH, Real.sqrt_le_iff]
    exact ⟨by norm_num, by nlinarith⟩
  exact ⟨hsq_le, hd_le⟩

private lemma cx_condCoverage_ge_on_r0 {r : ℝ} (hr0 : 0 ≤ r) (hr : r ≤ 7 / 20) :
    (91 / 100 : ℝ) ≤
      condCoverageProbGivenDist cxA cxB cxH cxGamma cxLamU
        (uavActivationProb cxA cxB cxH (cxLamL : ℝ) (cxLamV : ℝ) cxRs)
        cxPt cxGc cxAlpha cxKappaF cxN0 (rateThresholdSINR cxBw cxTau 1) r := by
  let pa := uavActivationProb cxA cxB cxH (cxLamL : ℝ) (cxLamV : ℝ) cxRs
  let t1 := rateThresholdSINR cxBw cxTau 1
  have ht1_eq : t1 = (2 : ℝ) ^ 120 - 1 := cx_t1_eq
  have ht1_nn : 0 ≤ t1 := by change 0 ≤ rateThresholdSINR cxBw cxTau 1; rw [cx_t1_eq]; norm_num
  have ht1_le : t1 ≤ (2 : ℝ) ^ 120 := by
    change rateThresholdSINR cxBw cxTau 1 ≤ (2 : ℝ) ^ 120; rw [cx_t1_eq]; norm_num
  have ha0 : (0 : ℝ) ≤ cxA := by dsimp [cxA]; norm_num
  have hlamL0 : (0 : ℝ) ≤ (cxLamL : ℝ) := NNReal.coe_nonneg _
  have hlamV0 : (0 : ℝ) ≤ (cxLamV : ℝ) := NNReal.coe_nonneg _
  have hpa_mem : 0 ≤ pa ∧ pa < 1 :=
    uavActivationProb_mem_Ico ha0 cxB cxH hlamL0 hlamV0 cxRs_pos.le
  have hpa0 : 0 ≤ pa := hpa_mem.1
  have hpa1 : pa ≤ 1 := hpa_mem.2.le
  obtain ⟨hsq_le, hd_le⟩ := cx_slant_r0_bounds hr0 hr
  have hd_pos : 0 < slantDist r cxH := slantDist_pos_of_pos_right r (by dsimp [cxH]; norm_num)
  have hdrpow : slantDist r cxH ^ cxAlpha = slantDist r cxH ^ 2 := by
    rw [cxAlpha, Real.rpow_two]
  have hnoise_arg : (t1 * cxN0 * slantDist r cxH ^ cxAlpha *
      Real.exp (cxKappaF * slantDist r cxH)) / (cxPt * cxGc) ≤ 1 / 10000 := by
    rw [hdrpow]
    have hexp_d : Real.exp (cxKappaF * slantDist r cxH) ≤ (272 / 100 : ℝ) ^ 220 := by
      have harg : cxKappaF * slantDist r cxH ≤ (220 : ℕ) := by
        dsimp [cxKappaF]; linarith
      exact (Real.exp_le_exp.mpr harg).trans (cx_exp_nat_mul_le 220)
    have hnum_le : t1 * cxN0 * slantDist r cxH ^ 2 * Real.exp (cxKappaF * slantDist r cxH) ≤
        (2 : ℝ) ^ 120 * (1 / 10 : ℝ) ^ 136 * (149 / 400 : ℝ) * (272 / 100 : ℝ) ^ 220 := by
      rw [cxN0_def]; gcongr
    have hden_eq : cxPt * cxGc = 4 / 3 := by dsimp [cxPt, cxGc]; norm_num
    rw [hden_eq]
    calc (t1 * cxN0 * slantDist r cxH ^ 2 * Real.exp (cxKappaF * slantDist r cxH)) / (4 / 3)
        ≤ ((2 : ℝ) ^ 120 * (1 / 10 : ℝ) ^ 136 * (149 / 400 : ℝ) * (272 / 100 : ℝ) ^ 220) /
          (4 / 3) := div_le_div_of_nonneg_right hnum_le (by norm_num)
      _ ≤ 1 / 10000 := by norm_num
  have hnoise_ge : (9999 / 10000 : ℝ) ≤
      Real.exp (-(t1 * cxN0 * slantDist r cxH ^ cxAlpha *
        Real.exp (cxKappaF * slantDist r cxH)) / (cxPt * cxGc)) := by
    have h := Real.add_one_le_exp (-(t1 * cxN0 * slantDist r cxH ^ cxAlpha *
      Real.exp (cxKappaF * slantDist r cxH)) / (cxPt * cxGc))
    have hneg : -(1 / 10000 : ℝ) ≤ -(t1 * cxN0 * slantDist r cxH ^ cxAlpha *
        Real.exp (cxKappaF * slantDist r cxH)) / (cxPt * cxGc) := by
      rw [neg_div]; exact neg_le_neg hnoise_arg
    linarith
  set s := (t1 * slantDist r cxH ^ cxAlpha * Real.exp (cxKappaF * slantDist r cxH)) /
    (cxPt * cxGc)
  have hs0 : 0 ≤ s := by
    dsimp [s]
    have hd_rpow : 0 ≤ slantDist r cxH ^ cxAlpha := Real.rpow_nonneg hd_pos.le _
    have hPt0 : (0 : ℝ) < cxPt := by dsimp [cxPt]; norm_num
    have hGc0 : (0 : ℝ) < cxGc := by dsimp [cxGc]; norm_num
    positivity
  have hint_lap := integrableOn_interferenceLaplaceIntegrand (a := cxA)
    (by dsimp [cxA]; norm_num) cxB (H := cxH) (Pt := cxPt) (Gy := cxGc) (α := cxAlpha)
    (κf := cxKappaF) (rk := r) (s := s) (by dsimp [cxH]; norm_num) (by dsimp [cxPt]; norm_num)
    (by dsimp [cxGc]; norm_num) hr0 hs0 (Or.inl (by dsimp [cxKappaF]; norm_num))
  have hint_34 :
      IntegrableOn (interferenceLaplaceIntegrand cxA cxB cxH cxPt cxGc cxAlpha cxKappaF s)
        (Ioc r (3 / 4)) volume :=
    hint_lap.mono_set fun _ hx ↦ hx.1.le
  have hint_Ioi34 :
      IntegrableOn (interferenceLaplaceIntegrand cxA cxB cxH cxPt cxGc cxAlpha cxKappaF s)
        (Ioi (3 / 4 : ℝ)) volume :=
    hint_lap.mono_set fun _ hx ↦ hr.trans (by linarith [mem_Ioi.mp hx])
  have hsplit_int :
      ∫ x in Ici r,
          interferenceLaplaceIntegrand cxA cxB cxH cxPt cxGc cxAlpha cxKappaF s x =
        (∫ x in Ioc r (3 / 4),
            interferenceLaplaceIntegrand cxA cxB cxH cxPt cxGc cxAlpha cxKappaF s x) +
          ∫ x in Ioi (3 / 4 : ℝ),
            interferenceLaplaceIntegrand cxA cxB cxH cxPt cxGc cxAlpha cxKappaF s x := by
    have hunion : Ioc r (3 / 4 : ℝ) ∪ Ioi (3 / 4 : ℝ) = Ioi r := by
      ext x; simp only [mem_union, mem_Ioc, mem_Ioi]
      exact ⟨fun h ↦ h.elim And.left (lt_trans (by linarith)),
        fun h ↦ (le_or_gt x (3 / 4)).imp (fun hx ↦ ⟨h, hx⟩) id⟩
    rw [MeasureTheory.integral_Ici_eq_integral_Ioi, ← hunion]
    exact MeasureTheory.setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
      hint_34 hint_Ioi34
  have hhead_le :
      (∫ x in Ioc r (3 / 4),
          interferenceLaplaceIntegrand cxA cxB cxH cxPt cxGc cxAlpha cxKappaF s x) ≤ 9 / 32 := by
    have hsub_le :
        (∫ x in Ioc r (3 / 4),
            interferenceLaplaceIntegrand cxA cxB cxH cxPt cxGc cxAlpha cxKappaF s x) ≤
          ∫ x in Ioc r (3 / 4), x := by
      refine setIntegral_mono_on hint_34
        (continuousOn_id.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
        measurableSet_Ioc fun x hx ↦ ?_
      rw [interferenceLaplaceIntegrand_def]
      let sig := s * (cxPt * cxGc * slantDist x cxH ^ (-cxAlpha) *
        Real.exp (-cxKappaF * slantDist x cxH))
      have hx0 : 0 ≤ x := hr0.trans hx.1.le
      have hd_x_pos : 0 < slantDist x cxH :=
        slantDist_pos_of_pos_right x (by dsimp [cxH]; norm_num)
      have hsig_nn : 0 ≤ sig := by
        dsimp [sig]
        have : 0 ≤ slantDist x cxH ^ (-cxAlpha) := Real.rpow_nonneg hd_x_pos.le _
        have hPt0 : (0 : ℝ) < cxPt := by dsimp [cxPt]; norm_num
        have hGc0 : (0 : ℝ) < cxGc := by dsimp [cxGc]; norm_num
        positivity
      have hlos1 : losProb cxA cxB x cxH ≤ 1 := losProb_le_one ha0 cxB x cxH
      have hlos0 : 0 ≤ losProb cxA cxB x cxH := (losProb_pos ha0 cxB x cxH).le
      have hfrac : sig / (sig + 1) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
      calc s * cxPt * cxGc * slantDist x cxH ^ (-cxAlpha) *
              Real.exp (-cxKappaF * slantDist x cxH) * losProb cxA cxB x cxH * x /
            (1 + s * cxPt * cxGc * slantDist x cxH ^ (-cxAlpha) *
              Real.exp (-cxKappaF * slantDist x cxH))
          = (sig / (sig + 1)) * (losProb cxA cxB x cxH * x) := by
            dsimp [sig]; rw [add_comm 1]; ring
        _ ≤ 1 * (1 * x) := by gcongr
        _ = x := by ring
    have h0_34 : ∫ x in Ioc r (3 / 4), x ≤ ∫ x in Ioc (0 : ℝ) (3 / 4), x :=
      setIntegral_mono_set (continuousOn_id.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
        (ae_restrict_of_forall_mem measurableSet_Ioc fun x hx ↦ hx.1.le)
        (Filter.Eventually.of_forall (Ioc_subset_Ioc_left hr0))
    have heval : ∫ x in Ioc (0 : ℝ) (3 / 4), x = 9 / 32 := by
      rw [← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 3 / 4), integral_id]
      norm_num
    linarith
  have htail_le :
      (∫ x in Ioi (3 / 4 : ℝ),
          interferenceLaplaceIntegrand cxA cxB cxH cxPt cxGc cxAlpha cxKappaF s x) ≤
        1 / 1000 := by
    let C : ℝ :=
      4 * (2 : ℝ) ^ 120 * (272 / 100 : ℝ) ^ 33 * (1000 / 2718 : ℝ) ^ 135 * (7 / 4 : ℝ)
    have hC_lt : C / 179 ≤ 1 / 1000 := by dsimp [C]; norm_num
    have hdom_int :
        IntegrableOn (fun x : ℝ ↦ (C * Real.exp (179 * (3 / 4))) * Real.exp (-179 * x))
          (Ioi (3 / 4 : ℝ)) volume :=
      (integrableOn_exp_mul_Ioi (by norm_num : (-179 : ℝ) < 0) (3 / 4)).const_mul _
    have hmono :
        (∫ x in Ioi (3 / 4 : ℝ),
            interferenceLaplaceIntegrand cxA cxB cxH cxPt cxGc cxAlpha cxKappaF s x) ≤
          ∫ x in Ioi (3 / 4 : ℝ), (C * Real.exp (179 * (3 / 4))) * Real.exp (-179 * x) := by
      refine setIntegral_mono_on hint_Ioi34 hdom_int measurableSet_Ioi fun x hx ↦ ?_
      have hx34 : 3 / 4 < x := hx
      have hx0 : 0 ≤ x := by linarith
      have hd_x_pos : 0 < slantDist x cxH :=
        slantDist_pos_of_pos_right x (by dsimp [cxH]; norm_num)
      have hd_x_lb : (1 / 2 : ℝ) * x + 52 / 100 ≤ slantDist x cxH := by
        rw [slantDist_def, cxH, Real.le_sqrt (by linarith) (by positivity)]
        have hdiff : x ^ 2 + (1 / 2 : ℝ) ^ 2 - ((1 / 2 : ℝ) * x + 52 / 100) ^ 2 =
            (3 / 4 : ℝ) * (x - 3 / 4) ^ 2 + (121 / 200 : ℝ) * (x - 3 / 4) +
              11475 / 1000000 := by ring
        nlinarith [sq_nonneg (x - 3 / 4)]
      have hdr_inv : slantDist x cxH ^ (-cxAlpha) ≤ 4 := by
        rw [cxAlpha, Real.rpow_neg hd_x_pos.le, Real.rpow_two]
        have hH_le : (1 / 4 : ℝ) ≤ slantDist x cxH ^ 2 := by
          have := le_slantDist_right x cxH
          dsimp [cxH] at this; nlinarith
        rw [inv_eq_one_div, div_le_iff₀ (by positivity)]
        linarith
      have hsf_le : s * (cxPt * cxGc * slantDist x cxH ^ (-cxAlpha) *
          Real.exp (-cxKappaF * slantDist x cxH)) ≤
          4 * (2 : ℝ) ^ 120 * (272 / 100 : ℝ) ^ 33 * (1000 / 2718 : ℝ) ^ 135 *
            Real.exp (-180 * (x - 3 / 4)) := by
        have hPtGc : cxPt * cxGc = 4 / 3 := by dsimp [cxPt, cxGc]; norm_num
        have hs_eq : s =
            (t1 * slantDist r cxH ^ 2 * Real.exp (cxKappaF * slantDist r cxH)) / (4 / 3) := by
          dsimp [s]; rw [hdrpow, hPtGc]
        have hcancel : s * (cxPt * cxGc * slantDist x cxH ^ (-cxAlpha) *
            Real.exp (-cxKappaF * slantDist x cxH)) =
            t1 * (slantDist r cxH ^ 2 * slantDist x cxH ^ (-cxAlpha)) *
              Real.exp (cxKappaF * slantDist r cxH - cxKappaF * slantDist x cxH) := by
          rw [hs_eq, hPtGc]
          have hexp_mul : Real.exp (cxKappaF * slantDist r cxH) *
              Real.exp (-cxKappaF * slantDist x cxH) =
              Real.exp (cxKappaF * slantDist r cxH - cxKappaF * slantDist x cxH) := by
            rw [← Real.exp_add, sub_eq_add_neg, neg_mul]
          calc t1 * slantDist r cxH ^ 2 * Real.exp (cxKappaF * slantDist r cxH) / (4 / 3) *
                (4 / 3 * slantDist x cxH ^ (-cxAlpha) * Real.exp (-cxKappaF * slantDist x cxH))
              = t1 * (slantDist r cxH ^ 2 * slantDist x cxH ^ (-cxAlpha)) *
                  (Real.exp (cxKappaF * slantDist r cxH) *
                    Real.exp (-cxKappaF * slantDist x cxH)) := by ring
            _ = _ := by rw [hexp_mul]
        rw [hcancel]
        have hratio_le : slantDist r cxH ^ 2 * slantDist x cxH ^ (-cxAlpha) ≤ 4 := by
          have h1 : slantDist r cxH ^ 2 ≤ 1 := by linarith
          have h2 : 0 ≤ slantDist x cxH ^ (-cxAlpha) := Real.rpow_nonneg hd_x_pos.le _
          calc slantDist r cxH ^ 2 * slantDist x cxH ^ (-cxAlpha) ≤ 1 * 4 := by gcongr
            _ = 4 := one_mul 4
        have hexp_split : Real.exp (cxKappaF * slantDist r cxH - cxKappaF * slantDist x cxH) ≤
            (272 / 100 : ℝ) ^ 33 * (1000 / 2718 : ℝ) ^ 135 * Real.exp (-180 * (x - 3 / 4)) := by
          have harg_le : cxKappaF * slantDist r cxH - cxKappaF * slantDist x cxH ≤
              ((33 : ℕ) : ℝ) + (-((135 : ℕ) : ℝ)) + (-180 * (x - 3 / 4)) := by
            dsimp [cxKappaF]; linarith
          calc Real.exp (cxKappaF * slantDist r cxH - cxKappaF * slantDist x cxH)
              ≤ Real.exp (((33 : ℕ) : ℝ) + (-((135 : ℕ) : ℝ)) + (-180 * (x - 3 / 4))) :=
                Real.exp_le_exp.mpr harg_le
            _ = Real.exp ((33 : ℕ) : ℝ) * Real.exp (-((135 : ℕ) : ℝ)) *
                  Real.exp (-180 * (x - 3 / 4)) := by
                rw [Real.exp_add, Real.exp_add]
            _ ≤ (272 / 100 : ℝ) ^ 33 * (1000 / 2718 : ℝ) ^ 135 *
                  Real.exp (-180 * (x - 3 / 4)) := by
                gcongr
                · exact cx_exp_nat_mul_le 33
                · exact cx_exp_neg_nat_le 135
        calc t1 * (slantDist r cxH ^ 2 * slantDist x cxH ^ (-cxAlpha)) *
              Real.exp (cxKappaF * slantDist r cxH - cxKappaF * slantDist x cxH)
            ≤ (2 : ℝ) ^ 120 * 4 *
                ((272 / 100 : ℝ) ^ 33 * (1000 / 2718 : ℝ) ^ 135 *
                  Real.exp (-180 * (x - 3 / 4))) := by gcongr
          _ = 4 * (2 : ℝ) ^ 120 * (272 / 100 : ℝ) ^ 33 * (1000 / 2718 : ℝ) ^ 135 *
                Real.exp (-180 * (x - 3 / 4)) := by ring
      have hx_exp : x ≤ (7 / 4 : ℝ) * Real.exp (x - 3 / 4) := by
        have hadd := Real.add_one_le_exp (x - 3 / 4)
        have hexp1 : (1 : ℝ) ≤ Real.exp (x - 3 / 4) := Real.one_le_exp (by linarith)
        linarith
      rw [interferenceLaplaceIntegrand_def]
      let sig := s * (cxPt * cxGc * slantDist x cxH ^ (-cxAlpha) *
        Real.exp (-cxKappaF * slantDist x cxH))
      have hsig_nn : 0 ≤ sig := by
        dsimp [sig]
        have : 0 ≤ slantDist x cxH ^ (-cxAlpha) := Real.rpow_nonneg hd_x_pos.le _
        have hPt0 : (0 : ℝ) < cxPt := by dsimp [cxPt]; norm_num
        have hGc0 : (0 : ℝ) < cxGc := by dsimp [cxGc]; norm_num
        positivity
      have hlos1 : losProb cxA cxB x cxH ≤ 1 := losProb_le_one ha0 cxB x cxH
      have hlos0 : 0 ≤ losProb cxA cxB x cxH := (losProb_pos ha0 cxB x cxH).le
      have hden1 : 1 ≤ 1 + sig := by linarith
      calc s * cxPt * cxGc * slantDist x cxH ^ (-cxAlpha) *
              Real.exp (-cxKappaF * slantDist x cxH) * losProb cxA cxB x cxH * x /
            (1 + s * cxPt * cxGc * slantDist x cxH ^ (-cxAlpha) *
              Real.exp (-cxKappaF * slantDist x cxH))
          = sig * losProb cxA cxB x cxH * x / (1 + sig) := by dsimp [sig]; ring
        _ ≤ sig * 1 * x / 1 := by
            have hnum0 : 0 ≤ sig * losProb cxA cxB x cxH * x :=
              mul_nonneg (mul_nonneg hsig_nn hlos0) hx0
            calc sig * losProb cxA cxB x cxH * x / (1 + sig)
                ≤ sig * losProb cxA cxB x cxH * x / 1 :=
                  div_le_div_of_nonneg_left hnum0 zero_lt_one hden1
              _ ≤ sig * 1 * x / 1 := by gcongr
        _ = sig * x := by ring
        _ ≤ (4 * (2 : ℝ) ^ 120 * (272 / 100 : ℝ) ^ 33 * (1000 / 2718 : ℝ) ^ 135 *
              Real.exp (-180 * (x - 3 / 4))) * ((7 / 4 : ℝ) * Real.exp (x - 3 / 4)) :=
            mul_le_mul hsf_le hx_exp hx0 (by positivity)
        _ = C * (Real.exp (-180 * (x - 3 / 4)) * Real.exp (x - 3 / 4)) := by dsimp [C]; ring
        _ = (C * Real.exp (179 * (3 / 4))) * Real.exp (-179 * x) := by
            rw [← Real.exp_add, mul_assoc C, ← Real.exp_add]
            congr 1; congr 1; ring
    have hdom_eval :
        ∫ x in Ioi (3 / 4 : ℝ), (C * Real.exp (179 * (3 / 4))) * Real.exp (-179 * x) =
          C / 179 := by
      rw [integral_const_mul, integral_exp_mul_Ioi (by norm_num : (-179 : ℝ) < 0) (3 / 4)]
      have heq : Real.exp (179 * (3 / 4)) * (-Real.exp (-179 * (3 / 4)) / -179) = 1 / 179 := by
        have h1 : Real.exp (179 * (3 / 4)) * Real.exp (-179 * (3 / 4)) = 1 := by
          rw [← Real.exp_add, show 179 * (3 / 4 : ℝ) + -179 * (3 / 4) = 0 by ring, Real.exp_zero]
        calc Real.exp (179 * (3 / 4)) * (-Real.exp (-179 * (3 / 4)) / -179)
            = (Real.exp (179 * (3 / 4)) * Real.exp (-179 * (3 / 4))) / 179 := by ring
          _ = 1 / 179 := by rw [h1]
      rw [mul_assoc, heq]; ring
    linarith
  have hpi_le : Real.pi ≤ 3142 / 1000 := by linarith [Real.pi_lt_d4]
  have hexp_lap_ge : (911 / 1000 : ℝ) ≤ interferenceLaplaceTransform
      cxA cxB cxH cxGamma cxLamU pa cxPt cxGc cxAlpha cxKappaF r s := by
    rw [interferenceLaplaceTransform_def]
    have hgam_le : cxGamma ≤ (1571 / 1000 : ℝ) := by
      change Real.pi / 2 ≤ 1571 / 1000; linarith
    have hcoeff_le : cxGamma * cxLamU * pa ≤ (1571 / 1000 : ℝ) * (1 / 5) * 1 := by
      have hlu : cxLamU = 1 / 5 := rfl
      rw [hlu]
      exact mul_le_mul (mul_le_mul_of_nonneg_right hgam_le (by norm_num)) hpa1 hpa0 (by norm_num)
    have hint_nn : 0 ≤ ∫ x in Ici r,
        interferenceLaplaceIntegrand cxA cxB cxH cxPt cxGc cxAlpha cxKappaF s x := by
      refine setIntegral_nonneg measurableSet_Ici fun x hx ↦ ?_
      rw [interferenceLaplaceIntegrand_def]
      have hx0 : 0 ≤ x := hr0.trans hx
      have hd_x_pos : 0 < slantDist x cxH :=
        slantDist_pos_of_pos_right x (by dsimp [cxH]; norm_num)
      have hd_x_rpow : 0 ≤ slantDist x cxH ^ (-cxAlpha) := Real.rpow_nonneg hd_x_pos.le _
      have hlos := (losProb_pos ha0 cxB x cxH).le
      have hPt0 : (0 : ℝ) < cxPt := by dsimp [cxPt]; norm_num
      have hGc0 : (0 : ℝ) < cxGc := by dsimp [cxGc]; norm_num
      positivity
    have hprod_le : (cxGamma * cxLamU * pa) *
        (∫ x in Ici r,
          interferenceLaplaceIntegrand cxA cxB cxH cxPt cxGc cxAlpha cxKappaF s x) ≤
        ((1571 / 1000 : ℝ) * (1 / 5) * 1) * (9 / 32 + 1 / 1000) := by
      have hsum_le : ∫ x in Ici r,
          interferenceLaplaceIntegrand cxA cxB cxH cxPt cxGc cxAlpha cxKappaF s x ≤
          9 / 32 + 1 / 1000 := by
        rw [hsplit_int]; exact add_le_add hhead_le htail_le
      exact mul_le_mul hcoeff_le hsum_le hint_nn (by norm_num)
    have hneg_ge : -(89 / 1000 : ℝ) ≤ -(cxGamma * cxLamU * pa *
        ∫ x in Ici r,
          interferenceLaplaceIntegrand cxA cxB cxH cxPt cxGc cxAlpha cxKappaF s x) := by
      have hnum : ((1571 / 1000 : ℝ) * (1 / 5) * 1) * (9 / 32 + 1 / 1000) ≤ 89 / 1000 := by
        norm_num
      linarith
    have hadd := Real.add_one_le_exp (-(cxGamma * cxLamU * pa *
        ∫ x in Ici r,
          interferenceLaplaceIntegrand cxA cxB cxH cxPt cxGc cxAlpha cxKappaF s x))
    calc (911 / 1000 : ℝ) = -(89 / 1000 : ℝ) + 1 := by norm_num
      _ ≤ -(cxGamma * cxLamU * pa *
            ∫ x in Ici r,
              interferenceLaplaceIntegrand cxA cxB cxH cxPt cxGc cxAlpha cxKappaF s x) + 1 := by
          linarith
      _ ≤ Real.exp (-(cxGamma * cxLamU * pa *
            ∫ x in Ici r,
              interferenceLaplaceIntegrand cxA cxB cxH cxPt cxGc cxAlpha cxKappaF s x)) := hadd
      _ = Real.exp (-(cxGamma * cxLamU * pa) *
            ∫ x in Ici r,
              interferenceLaplaceIntegrand cxA cxB cxH cxPt cxGc cxAlpha cxKappaF s x) := by
          congr 1; ring
  rw [condCoverageProbGivenDist_def]
  calc (91 / 100 : ℝ) ≤ (9999 / 10000 : ℝ) * (911 / 1000 : ℝ) := by norm_num
    _ ≤ Real.exp (-(t1 * cxN0 * slantDist r cxH ^ cxAlpha *
          Real.exp (cxKappaF * slantDist r cxH)) / (cxPt * cxGc)) *
        interferenceLaplaceTransform cxA cxB cxH cxGamma cxLamU pa cxPt cxGc cxAlpha cxKappaF
          r s :=
      mul_le_mul hnoise_ge hexp_lap_ge (by norm_num) (Real.exp_pos _).le

private lemma cx_nearestCDF_r0_ge :
    (80 / 100 : ℝ) ≤
      nearestVehicleCDF cxA cxB cxH cxGamma (cxLamL : ℝ) (cxLamV : ℝ) (7 / 20) := by
  rw [nearestVehicleCDF_def]
  suffices hcum : sectorZeroCumulant cxA cxB cxH cxGamma (cxLamL : ℝ) (cxLamV : ℝ) (7 / 20) ≤
      -(164 / 100 : ℝ) by
    have hexp := Real.exp_le_exp.mpr hcum
    have htaylor : (1 : ℝ) + (164 / 100 : ℝ) + (164 / 100 : ℝ) ^ 2 / 2 +
        (164 / 100 : ℝ) ^ 3 / 6 + (164 / 100 : ℝ) ^ 4 / 24 + (164 / 100 : ℝ) ^ 5 / 120 ≤
        Real.exp (164 / 100 : ℝ) := by
      have hsum := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 164 / 100) 6
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
        pow_zero, Nat.cast_one, div_one, pow_one, Nat.factorial] at hsum
      norm_num at hsum
      linarith
    have hinv : Real.exp (-(164 / 100 : ℝ)) ≤ 1 / 5 := by
      rw [Real.exp_neg, one_div]
      exact (inv_anti₀ (by norm_num) htaylor).trans (by norm_num)
    linarith
  rw [sectorZeroCumulant_eq_integral]
  let r0 : ℝ := 7 / 20
  let Lh : ℝ := r0 * Real.sin (cxGamma / 2)
  have ha0 : (0 : ℝ) ≤ cxA := by dsimp [cxA]; norm_num
  have hr0_nn : 0 ≤ r0 := by norm_num
  have hLh_ge : (15 / 100 : ℝ) ≤ Lh := by
    have hsin := cx_sin_gamma_div_two_bounds.1
    dsimp [Lh, r0]; linarith
  have hLh_nn : 0 ≤ Lh := by linarith
  let Fh : ℝ → ℝ := fun ρ ↦ 1 - Real.exp (-horizChordIntensity cxA cxB cxH r0 cxGamma 1 ρ)
  let Fv : ℝ → ℝ := fun ρ ↦ 1 - Real.exp (-vertChordIntensity cxA cxB cxH r0 cxGamma 1 ρ)
  have hFh_int : IntervalIntegrable Fh volume 0 Lh := by
    refine cx_intervalIntegrable_of_bounded (C := 1) hLh_nn ?_ fun ρ hρ ↦ ?_
    · exact measurable_const.sub (Real.continuous_exp.measurable.comp
        (measurable_horizChordIntensity cxA cxB cxH r0 cxGamma 1).neg)
    · have hnn := horizChordIntensity_nonneg ha0 cxB cxH hr0_nn cxGamma_pos cxGamma_lt_pi
        (by rw [abs_of_nonneg hρ.1]; exact hρ.2) zero_le_one
      have hexp1 : Real.exp (-horizChordIntensity cxA cxB cxH r0 cxGamma 1 ρ) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by linarith)
      rw [abs_of_nonneg (sub_nonneg.mpr hexp1)]
      linarith [Real.exp_pos (-horizChordIntensity cxA cxB cxH r0 cxGamma 1 ρ)]
  have hFv_int : IntervalIntegrable Fv volume 0 r0 := by
    refine cx_intervalIntegrable_of_bounded (C := 1) hr0_nn ?_ fun ρ hρ ↦ ?_
    · exact measurable_const.sub (Real.continuous_exp.measurable.comp
        (measurable_vertChordIntensity cxA cxB cxH r0 cxGamma 1).neg)
    · have hnn := vertChordIntensity_nonneg ha0 cxB cxH r0 cxGamma_pos cxGamma_lt_pi
        hρ.1 zero_le_one
      have hexp1 : Real.exp (-vertChordIntensity cxA cxB cxH r0 cxGamma 1 ρ) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by linarith)
      rw [abs_of_nonneg (sub_nonneg.mpr hexp1)]
      linarith [Real.exp_pos (-vertChordIntensity cxA cxB cxH r0 cxGamma 1 ρ)]
  have hFh_neg :
      (∫ ρ in (0 : ℝ)..Lh, Real.exp (-horizChordIntensity cxA cxB cxH r0 cxGamma 1 ρ) - 1) =
        -(∫ ρ in (0 : ℝ)..Lh, Fh ρ) := by
    rw [← intervalIntegral.integral_neg]
    exact intervalIntegral.integral_congr fun ρ _ ↦ by dsimp [Fh]; ring
  have hFv_neg :
      (∫ ρ in (0 : ℝ)..r0, Real.exp (-vertChordIntensity cxA cxB cxH r0 cxGamma 1 ρ) - 1) =
        -(∫ ρ in (0 : ℝ)..r0, Fv ρ) := by
    rw [← intervalIntegral.integral_neg]
    exact intervalIntegral.integral_congr fun ρ _ ↦ by dsimp [Fv]; ring
  have h0_15_Lh : uIcc (0 : ℝ) (15 / 100) ⊆ uIcc 0 Lh := by
    rw [uIcc_of_le (by norm_num), uIcc_of_le hLh_nn]
    exact Icc_subset_Icc_right hLh_ge
  have h15_Lh : uIcc (15 / 100 : ℝ) Lh ⊆ uIcc 0 Lh := by
    rw [uIcc_of_le hLh_ge, uIcc_of_le hLh_nn]
    exact Icc_subset_Icc_left (by norm_num)
  have hFh_lb : (15 / 100 : ℝ) * ((1584 / 10000 + (1584 / 10000 : ℝ) ^ 2 / 2) /
      (1 + 1584 / 10000 + (1584 / 10000 : ℝ) ^ 2 / 2)) ≤ ∫ ρ in (0 : ℝ)..Lh, Fh ρ := by
    have hsplit : (∫ ρ in (0 : ℝ)..(15 / 100), Fh ρ) + ∫ ρ in (15 / 100 : ℝ)..Lh, Fh ρ =
        ∫ ρ in (0 : ℝ)..Lh, Fh ρ :=
      intervalIntegral.integral_add_adjacent_intervals
        (hFh_int.mono_set h0_15_Lh) (hFh_int.mono_set h15_Lh)
    have htail_nn : 0 ≤ ∫ ρ in (15 / 100 : ℝ)..Lh, Fh ρ :=
      intervalIntegral.integral_nonneg hLh_ge fun ρ hρ ↦ by
        have hnn : 0 ≤ horizChordIntensity cxA cxB cxH r0 cxGamma 1 ρ :=
          horizChordIntensity_nonneg ha0 cxB cxH hr0_nn cxGamma_pos cxGamma_lt_pi
            (by rw [abs_of_nonneg (by linarith [hρ.1])]; exact hρ.2) zero_le_one
        exact sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith))
    have hbox : (15 / 100 : ℝ) * ((1584 / 10000 + (1584 / 10000 : ℝ) ^ 2 / 2) /
        (1 + 1584 / 10000 + (1584 / 10000 : ℝ) ^ 2 / 2)) ≤
        ∫ ρ in (0 : ℝ)..(15 / 100), Fh ρ := by
      have hmono := intervalIntegral.integral_mono_on (by norm_num : (0 : ℝ) ≤ 15 / 100)
        (intervalIntegrable_const
          (c := (1584 / 10000 + (1584 / 10000 : ℝ) ^ 2 / 2) /
            (1 + 1584 / 10000 + (1584 / 10000 : ℝ) ^ 2 / 2)))
        (hFh_int.mono_set h0_15_Lh) fun ρ hρ ↦ ?_
      · rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hmono
        exact hmono
      · have hchord_ge : (1584 / 10000 : ℝ) ≤
            horizChordIntensity cxA cxB cxH r0 cxGamma 1 ρ := by
          rw [horizChordIntensity_def]
          have hlo : |ρ| * (Real.cos (cxGamma / 2) / Real.sin (cxGamma / 2)) = ρ := by
            rw [cx_cos_div_sin_gamma_div_two, mul_one, abs_of_nonneg hρ.1]
          have hhi : (31 / 100 : ℝ) ≤ √(r0 ^ 2 - ρ ^ 2) := by
            rw [Real.le_sqrt (by norm_num) (by dsimp [r0]; nlinarith [hρ.1, hρ.2])]
            dsimp [r0]; nlinarith [hρ.1, hρ.2]
          have hsub : ρ ≤ √(r0 ^ 2 - ρ ^ 2) := hρ.2.trans (by linarith)
          rw [hlo]
          calc (1584 / 10000 : ℝ) ≤ (√(r0 ^ 2 - ρ ^ 2) - ρ) * (99 / 100) := by nlinarith [hρ.2]
            _ = ∫ _ in ρ..√(r0 ^ 2 - ρ ^ 2), (1 : ℝ) * (99 / 100) := by
                rw [intervalIntegral.integral_const, smul_eq_mul]; ring
            _ ≤ ∫ x in ρ..√(r0 ^ 2 - ρ ^ 2), 1 * losProb cxA cxB (√(x ^ 2 + ρ ^ 2)) cxH :=
                intervalIntegral.integral_mono_on hsub intervalIntegrable_const
                  (intervalIntegrable_lamV_mul_losProb ha0 cxB cxH 1 ρ _ _)
                  fun x _ ↦ mul_le_mul_of_nonneg_left (cx_losProb_ge _) zero_le_one
        have hq := one_sub_exp_neg_ge_quad (by norm_num : (0 : ℝ) ≤ 1584 / 10000)
        have hexp_le : Real.exp (-horizChordIntensity cxA cxB cxH r0 cxGamma 1 ρ) ≤
            Real.exp (-(1584 / 10000 : ℝ)) :=
          Real.exp_le_exp.mpr (by linarith)
        dsimp [Fh]; linarith
    linarith
  have hFv_lb : (11 / 100 : ℝ) * ((2574 / 10000 + (2574 / 10000 : ℝ) ^ 2 / 2) /
      (1 + 2574 / 10000 + (2574 / 10000 : ℝ) ^ 2 / 2)) ≤ ∫ ρ in (0 : ℝ)..r0, Fv ρ := by
    have h13_24 : Icc (13 / 100 : ℝ) (24 / 100) ⊆ Icc 0 r0 :=
      Icc_subset_Icc (by norm_num) (by dsimp [r0]; norm_num)
    have h0_13 : Icc (0 : ℝ) (13 / 100) ⊆ Icc 0 r0 :=
      Icc_subset_Icc_right (by dsimp [r0]; norm_num)
    have hsplit1 : (∫ ρ in (0 : ℝ)..(13 / 100), Fv ρ) + ∫ ρ in (13 / 100 : ℝ)..r0, Fv ρ =
        ∫ ρ in (0 : ℝ)..r0, Fv ρ :=
      intervalIntegral.integral_add_adjacent_intervals
        (hFv_int.mono_set (by rw [uIcc_of_le hr0_nn, uIcc_of_le (by norm_num)]; exact h0_13))
        (hFv_int.mono_set (by
          rw [uIcc_of_le hr0_nn, uIcc_of_le (by norm_num : (13 / 100 : ℝ) ≤ r0)]
          exact Icc_subset_Icc_left (by norm_num)))
    have hsplit2 : (∫ ρ in (13 / 100 : ℝ)..(24 / 100), Fv ρ) +
        ∫ ρ in (24 / 100 : ℝ)..r0, Fv ρ = ∫ ρ in (13 / 100 : ℝ)..r0, Fv ρ :=
      intervalIntegral.integral_add_adjacent_intervals
        (hFv_int.mono_set (by
          rw [uIcc_of_le hr0_nn, uIcc_of_le (by norm_num : (13 / 100 : ℝ) ≤ 24 / 100)]
          exact h13_24))
        (hFv_int.mono_set (by
          rw [uIcc_of_le hr0_nn, uIcc_of_le (by norm_num : (24 / 100 : ℝ) ≤ r0)]
          exact Icc_subset_Icc_left (by norm_num)))
    have htail1 : 0 ≤ ∫ ρ in (0 : ℝ)..(13 / 100), Fv ρ :=
      intervalIntegral.integral_nonneg (by norm_num) fun ρ hρ ↦ by
        have hnn : 0 ≤ vertChordIntensity cxA cxB cxH r0 cxGamma 1 ρ :=
          vertChordIntensity_nonneg ha0 cxB cxH r0 cxGamma_pos cxGamma_lt_pi hρ.1 zero_le_one
        exact sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith))
    have htail2 : 0 ≤ ∫ ρ in (24 / 100 : ℝ)..r0, Fv ρ :=
      intervalIntegral.integral_nonneg (by dsimp [r0]; norm_num) fun ρ hρ ↦ by
        have hnn : 0 ≤ vertChordIntensity cxA cxB cxH r0 cxGamma 1 ρ :=
          vertChordIntensity_nonneg ha0 cxB cxH r0 cxGamma_pos cxGamma_lt_pi
            (by linarith [hρ.1]) zero_le_one
        exact sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith))
    have hbox : (11 / 100 : ℝ) * ((2574 / 10000 + (2574 / 10000 : ℝ) ^ 2 / 2) /
        (1 + 2574 / 10000 + (2574 / 10000 : ℝ) ^ 2 / 2)) ≤
        ∫ ρ in (13 / 100 : ℝ)..(24 / 100), Fv ρ := by
      have hmono := intervalIntegral.integral_mono_on (by norm_num : (13 / 100 : ℝ) ≤ 24 / 100)
        (intervalIntegrable_const
          (c := (2574 / 10000 + (2574 / 10000 : ℝ) ^ 2 / 2) /
            (1 + 2574 / 10000 + (2574 / 10000 : ℝ) ^ 2 / 2)))
        (hFv_int.mono_set (by
          rw [uIcc_of_le hr0_nn, uIcc_of_le (by norm_num : (13 / 100 : ℝ) ≤ 24 / 100)]
          exact h13_24))
        fun ρ hρ ↦ ?_
      · rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
        linarith [hmono]
      · have hchord_ge : (2574 / 10000 : ℝ) ≤ vertChordIntensity cxA cxB cxH r0 cxGamma 1 ρ := by
          rw [vertChordIntensity_def]
          have hv_eq : vertChordHalfLength r0 cxGamma ρ = ρ := by
            rw [vertChordHalfLength_def, cx_tan_gamma_div_two, mul_one, min_eq_right]
            rw [Real.le_sqrt (by linarith [hρ.1]) (by dsimp [r0]; nlinarith [hρ.1, hρ.2])]
            dsimp [r0]; nlinarith [hρ.1, hρ.2]
          rw [hv_eq]
          calc (2574 / 10000 : ℝ) ≤ (2 * ρ) * (99 / 100) := by nlinarith [hρ.1]
            _ = ∫ _ in (-ρ)..ρ, (1 : ℝ) * (99 / 100) := by
                rw [intervalIntegral.integral_const, smul_eq_mul]; ring
            _ ≤ ∫ y in (-ρ)..ρ, 1 * losProb cxA cxB (√(ρ ^ 2 + y ^ 2)) cxH := by
                refine intervalIntegral.integral_mono_on (by linarith [hρ.1])
                  intervalIntegrable_const ?_ fun y _ ↦
                  mul_le_mul_of_nonneg_left (cx_losProb_ge _) zero_le_one
                have hswap : (fun y : ℝ ↦ 1 * losProb cxA cxB (√(ρ ^ 2 + y ^ 2)) cxH) =
                    fun y ↦ 1 * losProb cxA cxB (√(y ^ 2 + ρ ^ 2)) cxH := by
                  ext y; simp only [add_comm]
                rw [hswap]
                exact intervalIntegrable_lamV_mul_losProb ha0 cxB cxH 1 ρ _ _
        have hq := one_sub_exp_neg_ge_quad (by norm_num : (0 : ℝ) ≤ 2574 / 10000)
        have hexp_le : Real.exp (-vertChordIntensity cxA cxB cxH r0 cxGamma 1 ρ) ≤
            Real.exp (-(2574 / 10000 : ℝ)) :=
          Real.exp_le_exp.mpr (by linarith)
        dsimp [Fv]; linarith
    linarith
  have hlamL : (cxLamL : ℝ) = 24 := rfl
  have hlamV : (cxLamV : ℝ) = 1 := rfl
  rw [hlamL, hlamV]
  change 24 * (2 * (∫ ρ in (0 : ℝ)..Lh,
      Real.exp (-horizChordIntensity cxA cxB cxH r0 cxGamma 1 ρ) - 1) +
    ∫ ρ in (0 : ℝ)..r0, Real.exp (-vertChordIntensity cxA cxB cxH r0 cxGamma 1 ρ) - 1) ≤
    -(164 / 100 : ℝ)
  rw [hFh_neg, hFv_neg]
  have hnum : (164 / 100 : ℝ) ≤
      24 * (2 * ((15 / 100 : ℝ) * ((1584 / 10000 + (1584 / 10000 : ℝ) ^ 2 / 2) /
        (1 + 1584 / 10000 + (1584 / 10000 : ℝ) ^ 2 / 2))) +
        (11 / 100 : ℝ) * ((2574 / 10000 + (2574 / 10000 : ℝ) ^ 2 / 2) /
        (1 + 2574 / 10000 + (2574 / 10000 : ℝ) ^ 2 / 2))) := by norm_num
  linarith

/-- Lower bound $\mathrm{p}_{\mathrm{c}}^1(2^{120} - 1) \ge 72 / 100$ on the counterexample
parameter tuple. -/
lemma cx_kthCoverage_ge :
    (72 / 100 : ℝ) ≤
      kthVehicleCoverageProb cxA cxB cxH cxGamma (cxLamL : ℝ) (cxLamV : ℝ) cxLamU
        (uavActivationProb cxA cxB cxH (cxLamL : ℝ) (cxLamV : ℝ) cxRs)
        cxPt cxGc cxAlpha cxKappaF cxN0 1 cxRs (rateThresholdSINR cxBw cxTau 1) := by
  let pa := uavActivationProb cxA cxB cxH (cxLamL : ℝ) (cxLamV : ℝ) cxRs
  let t1 := rateThresholdSINR cxBw cxTau 1
  have ht1_nn : 0 ≤ t1 := by dsimp [t1]; rw [cx_t1_eq]; norm_num
  have ha0 : (0 : ℝ) ≤ cxA := by dsimp [cxA]; norm_num
  have hH0 : (0 : ℝ) < cxH := by dsimp [cxH]; norm_num
  have hPt0 : (0 : ℝ) < cxPt := by dsimp [cxPt]; norm_num
  have hGc0 : (0 : ℝ) < cxGc := by dsimp [cxGc]; norm_num
  have hpa0 : 0 ≤ pa := (uavActivationProb_mem_Ico (a := cxA) ha0 cxB cxH
    (lamL := (cxLamL : ℝ)) (lamV := (cxLamV : ℝ)) (rs := cxRs)
    (NNReal.coe_nonneg _) (NNReal.coe_nonneg _) cxRs_pos.le).1
  have hcdf_pos : 0 <
      nthNearestVehicleCDF cxA cxB cxH cxGamma (cxLamL : ℝ) (cxLamV : ℝ) 1 cxRs :=
    nthNearestVehicleCDF_pos ha0 cxB cxH cxRs_pos cxGamma_pos cxGamma_lt_pi
      (NNReal.coe_pos.mpr cxLamL_pos) (NNReal.coe_pos.mpr cxLamV_pos) 1
  have hcdf_le1 :
      nthNearestVehicleCDF cxA cxB cxH cxGamma (cxLamL : ℝ) (cxLamV : ℝ) 1 cxRs ≤ 1 :=
    (nthNearestVehicleCDF_mem_Icc ha0 cxB cxH cxRs_pos.le cxGamma_pos cxGamma_lt_pi
      (by dsimp [cxLamL]; norm_num) (by dsimp [cxLamV]; norm_num) 1).2
  have hint := intervalIntegrable_condCoverageProb_mul_pdf (a := cxA) ha0 cxB cxAlpha cxKappaF
    (H := cxH) (γ := cxGamma) (lamL := (cxLamL : ℝ)) (lamV := (cxLamV : ℝ))
    (lamU := cxLamU) (pa := pa) (Pt := cxPt) (Gc := cxGc) (N0 := cxN0) (τc := t1)
    hH0 cxGamma_pos cxGamma_lt_pi (NNReal.coe_nonneg _) (NNReal.coe_nonneg _)
    (by dsimp [cxLamU]; norm_num) hpa0 hPt0 hGc0 cxN0_pos.le ht1_nn 1 cxRs_pos.le
  have hr0_le : (7 / 20 : ℝ) ≤ cxRs := by dsimp [cxRs]; norm_num
  have hint_0 : IntervalIntegrable
      (fun r ↦ condCoverageProbGivenDist cxA cxB cxH cxGamma cxLamU pa cxPt cxGc cxAlpha
        cxKappaF cxN0 t1 r *
        nthNearestVehiclePDF cxA cxB cxH cxGamma (cxLamL : ℝ) (cxLamV : ℝ) 1 r)
      volume 0 (7 / 20) :=
    hint.mono_set (by
      rw [uIcc_of_le cxRs_pos.le, uIcc_of_le (by norm_num)]
      exact Icc_subset_Icc_right hr0_le)
  have hint_tail : IntervalIntegrable
      (fun r ↦ condCoverageProbGivenDist cxA cxB cxH cxGamma cxLamU pa cxPt cxGc cxAlpha
        cxKappaF cxN0 t1 r *
        nthNearestVehiclePDF cxA cxB cxH cxGamma (cxLamL : ℝ) (cxLamV : ℝ) 1 r)
      volume (7 / 20) cxRs :=
    hint.mono_set (by
      rw [uIcc_of_le cxRs_pos.le, uIcc_of_le hr0_le]
      exact Icc_subset_Icc_left (by norm_num))
  have hsplit := intervalIntegral.integral_add_adjacent_intervals hint_0 hint_tail
  have htail_nn : 0 ≤ ∫ r in (7 / 20 : ℝ)..cxRs,
      condCoverageProbGivenDist cxA cxB cxH cxGamma cxLamU pa cxPt cxGc cxAlpha cxKappaF cxN0
        t1 r *
      nthNearestVehiclePDF cxA cxB cxH cxGamma (cxLamL : ℝ) (cxLamV : ℝ) 1 r := by
    rw [intervalIntegral.integral_of_le hr0_le]
    refine setIntegral_nonneg measurableSet_Ioc fun r hr ↦ mul_nonneg
      (condCoverageProbGivenDist_mem_Ioc ha0 cxB cxAlpha cxKappaF hH0 cxGamma_pos.le
        (by dsimp [cxLamU]; norm_num) hpa0 hPt0 hGc0 cxN0_pos.le ht1_nn
        (by linarith [hr.1])).1.le
      (nthNearestVehiclePDF_nonneg ha0 cxB hH0 cxGamma_pos cxGamma_lt_pi
        (by dsimp [cxLamL]; norm_num) (by dsimp [cxLamV]; norm_num) 1 (by linarith [hr.1]))
  have hpdf_0 : IntervalIntegrable
      (fun r ↦ (91 / 100 : ℝ) *
        nthNearestVehiclePDF cxA cxB cxH cxGamma (cxLamL : ℝ) (cxLamV : ℝ) 1 r)
      volume 0 (7 / 20) :=
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num : (0 : ℝ) ≤ 7 / 20)).mpr
      (integrableOn_nthNearestVehiclePDF_Ioc ha0 cxB hH0 cxGamma_pos cxGamma_lt_pi
        (by dsimp [cxLamL]; norm_num) (by dsimp [cxLamV]; norm_num) 1 (7 / 20))).const_mul _
  have hmono_0 : (∫ r in (0 : ℝ)..(7 / 20),
      (91 / 100 : ℝ) * nthNearestVehiclePDF cxA cxB cxH cxGamma (cxLamL : ℝ) (cxLamV : ℝ) 1 r) ≤
      ∫ r in (0 : ℝ)..(7 / 20),
        condCoverageProbGivenDist cxA cxB cxH cxGamma cxLamU pa cxPt cxGc cxAlpha cxKappaF cxN0
          t1 r *
        nthNearestVehiclePDF cxA cxB cxH cxGamma (cxLamL : ℝ) (cxLamV : ℝ) 1 r := by
    rw [intervalIntegral.integral_of_le (by norm_num),
      intervalIntegral.integral_of_le (by norm_num)]
    refine setIntegral_mono_on ((intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)).mp
      hpdf_0)
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)).mp hint_0)
      measurableSet_Ioc fun r hr ↦ ?_
    exact mul_le_mul_of_nonneg_right (cx_condCoverage_ge_on_r0 hr.1.le hr.2)
      (nthNearestVehiclePDF_nonneg ha0 cxB hH0 cxGamma_pos cxGamma_lt_pi
        (by dsimp [cxLamL]; norm_num) (by dsimp [cxLamV]; norm_num) 1 hr.1)
  have hftc : ∫ r in (0 : ℝ)..(7 / 20),
      (91 / 100 : ℝ) * nthNearestVehiclePDF cxA cxB cxH cxGamma (cxLamL : ℝ) (cxLamV : ℝ) 1 r =
      (91 / 100 : ℝ) *
        nearestVehicleCDF cxA cxB cxH cxGamma (cxLamL : ℝ) (cxLamV : ℝ) (7 / 20) := by
    rw [intervalIntegral.integral_const_mul,
      integral_nthNearestVehiclePDF_eq_cdf ha0 cxB (le_refl 1) hH0 cxGamma_pos cxGamma_lt_pi
        (by dsimp [cxLamL]; norm_num) (by dsimp [cxLamV]; norm_num) (by norm_num),
      nthNearestVehicleCDF_one]
  have hprod_lb : (72 / 100 : ℝ) ≤ (91 / 100 : ℝ) *
      nearestVehicleCDF cxA cxB cxH cxGamma (cxLamL : ℝ) (cxLamV : ℝ) (7 / 20) := by
    linarith [cx_nearestCDF_r0_ge]
  have hint_lb : (72 / 100 : ℝ) ≤ ∫ r in (0 : ℝ)..cxRs,
      condCoverageProbGivenDist cxA cxB cxH cxGamma cxLamU pa cxPt cxGc cxAlpha cxKappaF cxN0
        t1 r *
      nthNearestVehiclePDF cxA cxB cxH cxGamma (cxLamL : ℝ) (cxLamV : ℝ) 1 r := by
    linarith
  rw [kthVehicleCoverageProb_def]
  calc (72 / 100 : ℝ) ≤ (72 / 100 : ℝ) * 1 := by norm_num
    _ ≤ (∫ r in (0 : ℝ)..cxRs,
          condCoverageProbGivenDist cxA cxB cxH cxGamma cxLamU pa cxPt cxGc cxAlpha cxKappaF
            cxN0 t1 r *
          nthNearestVehiclePDF cxA cxB cxH cxGamma (cxLamL : ℝ) (cxLamV : ℝ) 1 r) *
        (1 / nthNearestVehicleCDF cxA cxB cxH cxGamma (cxLamL : ℝ) (cxLamV : ℝ) 1 cxRs) :=
      mul_le_mul hint_lb (one_le_one_div hcdf_pos hcdf_le1) zero_le_one (by linarith)
    _ = (1 / nthNearestVehicleCDF cxA cxB cxH cxGamma (cxLamL : ℝ) (cxLamV : ℝ) 1 cxRs) *
        ∫ r in (0 : ℝ)..cxRs,
          condCoverageProbGivenDist cxA cxB cxH cxGamma cxLamU pa cxPt cxGc cxAlpha cxKappaF
            cxN0 t1 r *
          nthNearestVehiclePDF cxA cxB cxH cxGamma (cxLamL : ℝ) (cxLamV : ℝ) 1 r := by ring

/-! ### Lower bounds on `sectorDerivZero` and `sectorLoadPMF` at `r_s = 3` -/

/-- Lower bound $g'(0, 3) \ge 1505 / 100$ on the first derivative of the sector PGF exponent at
$s = 0$. -/
lemma cx_gp0_rs_ge :
    (1505 / 100 : ℝ) ≤
      sectorDerivZero cxA cxB cxH cxGamma (cxLamL : ℝ) (cxLamV : ℝ) 1 cxRs := by
  have ha0 : (0 : ℝ) ≤ cxA := by dsimp [cxA]; norm_num
  rw [sectorDerivZero_def]
  have hlamL : (cxLamL : ℝ) = 24 := rfl
  have hlamV : (cxLamV : ℝ) = 1 := rfl
  rw [hlamL, hlamV]
  simp only [pow_one]
  let Lh : ℝ := cxRs * Real.sin (cxGamma / 2)
  have hLh_ge : (3 / 2 : ℝ) ≤ Lh := by
    have hsin := cx_sin_gamma_div_two_bounds.1
    dsimp [Lh, cxRs]; linarith
  have hLh_nn : 0 ≤ Lh := by linarith
  let Gh : ℝ → ℝ := fun ρ ↦
    horizChordIntensity cxA cxB cxH cxRs cxGamma 1 ρ *
      Real.exp (-horizChordIntensity cxA cxB cxH cxRs cxGamma 1 ρ)
  let Gv : ℝ → ℝ := fun ρ ↦
    vertChordIntensity cxA cxB cxH cxRs cxGamma 1 ρ *
      Real.exp (-vertChordIntensity cxA cxB cxH cxRs cxGamma 1 ρ)
  have hGh_int : IntervalIntegrable Gh volume 0 Lh := by
    simpa [Gh] using intervalIntegrable_pow_horizChordIntensity_mul_exp ha0 cxB cxH cxRs_pos.le
      cxGamma_pos cxGamma_lt_pi zero_le_one 1
  have hGv_int : IntervalIntegrable Gv volume 0 cxRs := by
    simpa [Gv] using intervalIntegrable_pow_vertChordIntensity_mul_exp ha0 cxB cxH cxRs_pos.le
      cxGamma_pos cxGamma_lt_pi zero_le_one 1
  have hkernel : ∀ x : ℝ, (59 / 100 : ℝ) ≤ x → x ≤ 3 →
      3 * (10000 / 27183 : ℝ) ^ 3 ≤ x * Real.exp (-x) := by
    intro x hx1 hx3
    rcases le_or_gt x 1 with hx_le1 | hx_gt1
    · have h1 : (59 / 100 : ℝ) * (10000 / 27183 : ℝ) ≤ x * Real.exp (-x) := by
        have hexp : (10000 / 27183 : ℝ) ^ 1 ≤ Real.exp (-x) :=
          (cx_exp_neg_nat_ge 1).trans (Real.exp_le_exp.mpr (by push_cast; linarith))
        rw [pow_one] at hexp
        exact mul_le_mul hx1 hexp (by norm_num) (by linarith)
      linarith [show (3 : ℝ) * (10000 / 27183 : ℝ) ^ 3 ≤
        (59 / 100 : ℝ) * (10000 / 27183 : ℝ) by norm_num]
    · have hderiv : ∀ t ∈ Icc (1 : ℝ) 3,
          HasDerivAt (fun z : ℝ ↦ z * Real.exp (-z)) ((1 - t) * Real.exp (-t)) t := by
        intro t _
        have hd1 : HasDerivAt (fun z : ℝ ↦ z) 1 t := hasDerivAt_id t
        have hd2 : HasDerivAt (fun z : ℝ ↦ Real.exp (-z)) (-Real.exp (-t)) t := by
          simpa using (hasDerivAt_id t).neg.exp
        convert hd1.mul hd2 using 1; ring
      have hanti : AntitoneOn (fun z : ℝ ↦ z * Real.exp (-z)) (Icc (1 : ℝ) 3) := by
        refine antitoneOn_of_deriv_nonpos (convex_Icc (1 : ℝ) 3) (by fun_prop)
          (fun t ht ↦ (hderiv t (interior_subset ht)).differentiableAt.differentiableWithinAt)
          fun t ht ↦ ?_
        have ht' := interior_subset ht
        rw [(hderiv t ht').deriv]
        exact mul_nonpos_of_nonpos_of_nonneg (by linarith [ht'.1]) (Real.exp_pos _).le
      have h3_ge : 3 * (10000 / 27183 : ℝ) ^ 3 ≤ 3 * Real.exp (-(3 : ℕ) : ℝ) := by
        gcongr; exact cx_exp_neg_nat_ge 3
      push_cast at h3_ge
      exact h3_ge.trans (hanti ⟨hx_gt1.le, hx3⟩ ⟨by norm_num, le_rfl⟩ hx3)
  have h0_32_Lh : uIcc (0 : ℝ) (3 / 2) ⊆ uIcc 0 Lh := by
    rw [uIcc_of_le (by norm_num), uIcc_of_le hLh_nn]
    exact Icc_subset_Icc_right hLh_ge
  have h32_Lh : uIcc (3 / 2 : ℝ) Lh ⊆ uIcc 0 Lh := by
    rw [uIcc_of_le hLh_ge, uIcc_of_le hLh_nn]
    exact Icc_subset_Icc_left (by norm_num)
  have hGh_lb : (3 / 2 : ℝ) * (3 * (10000 / 27183 : ℝ) ^ 3) ≤ ∫ ρ in (0 : ℝ)..Lh, Gh ρ := by
    have hsplit : (∫ ρ in (0 : ℝ)..(3 / 2), Gh ρ) + ∫ ρ in (3 / 2 : ℝ)..Lh, Gh ρ =
        ∫ ρ in (0 : ℝ)..Lh, Gh ρ :=
      intervalIntegral.integral_add_adjacent_intervals
        (hGh_int.mono_set h0_32_Lh) (hGh_int.mono_set h32_Lh)
    have htail : 0 ≤ ∫ ρ in (3 / 2 : ℝ)..Lh, Gh ρ :=
      intervalIntegral.integral_nonneg hLh_ge fun ρ hρ ↦ mul_nonneg
        (horizChordIntensity_nonneg ha0 cxB cxH cxRs_pos.le cxGamma_pos cxGamma_lt_pi
          (by rw [abs_of_nonneg (by linarith [hρ.1])]; exact hρ.2) zero_le_one)
        (Real.exp_nonneg _)
    have hbox : (3 / 2 : ℝ) * (3 * (10000 / 27183 : ℝ) ^ 3) ≤
        ∫ ρ in (0 : ℝ)..(3 / 2), Gh ρ := by
      have hmono := intervalIntegral.integral_mono_on (by norm_num : (0 : ℝ) ≤ 3 / 2)
        (intervalIntegrable_const (c := 3 * (10000 / 27183 : ℝ) ^ 3))
        (hGh_int.mono_set h0_32_Lh) fun ρ hρ ↦ ?_
      · rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hmono
        linarith
      · have hle : horizChordIntensity cxA cxB cxH cxRs cxGamma 1 ρ ≤ 3 := by
          calc horizChordIntensity cxA cxB cxH cxRs cxGamma 1 ρ
              ≤ 1 * cxRs := horizChordIntensity_le ha0 cxB cxH cxRs_pos.le cxGamma_pos
                  cxGamma_lt_pi (by rw [abs_of_nonneg hρ.1]; exact hρ.2.trans hLh_ge) zero_le_one
            _ = 3 := by dsimp [cxRs]; norm_num
        have hge : (59 / 100 : ℝ) ≤ horizChordIntensity cxA cxB cxH cxRs cxGamma 1 ρ := by
          rw [horizChordIntensity_def]
          have hlo : |ρ| * (Real.cos (cxGamma / 2) / Real.sin (cxGamma / 2)) = ρ := by
            rw [cx_cos_div_sin_gamma_div_two, mul_one, abs_of_nonneg hρ.1]
          have hhi : (5 / 2 : ℝ) ≤ √(cxRs ^ 2 - ρ ^ 2) := by
            rw [Real.le_sqrt (by norm_num) (by dsimp [cxRs]; nlinarith [hρ.1, hρ.2])]
            dsimp [cxRs]; nlinarith [hρ.1, hρ.2]
          have hsub : ρ ≤ √(cxRs ^ 2 - ρ ^ 2) := hρ.2.trans (by linarith)
          rw [hlo]
          calc (59 / 100 : ℝ) ≤ (√(cxRs ^ 2 - ρ ^ 2) - ρ) * (99 / 100) := by nlinarith [hρ.2]
            _ = ∫ _ in ρ..√(cxRs ^ 2 - ρ ^ 2), (1 : ℝ) * (99 / 100) := by
                rw [intervalIntegral.integral_const, smul_eq_mul]; ring
            _ ≤ ∫ x in ρ..√(cxRs ^ 2 - ρ ^ 2), 1 * losProb cxA cxB (√(x ^ 2 + ρ ^ 2)) cxH :=
                intervalIntegral.integral_mono_on hsub intervalIntegrable_const
                  (intervalIntegrable_lamV_mul_losProb ha0 cxB cxH 1 ρ _ _)
                  fun x _ ↦ mul_le_mul_of_nonneg_left (cx_losProb_ge _) zero_le_one
        exact hkernel _ hge hle
    change (3 / 2 : ℝ) * (3 * (10000 / 27183 : ℝ) ^ 3) ≤ ∫ ρ in (0 : ℝ)..Lh, Gh ρ
    linarith
  have hGv_lb : (12 / 10 : ℝ) * (3 * (10000 / 27183 : ℝ) ^ 3) ≤ ∫ ρ in (0 : ℝ)..cxRs, Gv ρ := by
    have hrs310 : (3 / 10 : ℝ) ≤ cxRs := by dsimp [cxRs]; norm_num
    have hrs32 : (3 / 2 : ℝ) ≤ cxRs := by dsimp [cxRs]; norm_num
    have h0_310 : Icc (0 : ℝ) (3 / 10) ⊆ Icc 0 cxRs :=
      Icc_subset_Icc_right hrs310
    have h310_32 : Icc (3 / 10 : ℝ) (3 / 2) ⊆ Icc 0 cxRs :=
      Icc_subset_Icc (by norm_num) hrs32
    have hsplit1 : (∫ ρ in (0 : ℝ)..(3 / 10), Gv ρ) + ∫ ρ in (3 / 10 : ℝ)..cxRs, Gv ρ =
        ∫ ρ in (0 : ℝ)..cxRs, Gv ρ :=
      intervalIntegral.integral_add_adjacent_intervals
        (hGv_int.mono_set (by rw [uIcc_of_le cxRs_pos.le, uIcc_of_le (by norm_num)]; exact h0_310))
        (hGv_int.mono_set (by
          rw [uIcc_of_le cxRs_pos.le, uIcc_of_le hrs310]
          exact Icc_subset_Icc_left (by norm_num)))
    have hsplit2 : (∫ ρ in (3 / 10 : ℝ)..(3 / 2), Gv ρ) +
        ∫ ρ in (3 / 2 : ℝ)..cxRs, Gv ρ = ∫ ρ in (3 / 10 : ℝ)..cxRs, Gv ρ :=
      intervalIntegral.integral_add_adjacent_intervals
        (hGv_int.mono_set (by
          rw [uIcc_of_le cxRs_pos.le, uIcc_of_le (by norm_num : (3 / 10 : ℝ) ≤ 3 / 2)]
          exact h310_32))
        (hGv_int.mono_set (by
          rw [uIcc_of_le cxRs_pos.le, uIcc_of_le hrs32]
          exact Icc_subset_Icc_left (by norm_num)))
    have htail1 : 0 ≤ ∫ ρ in (0 : ℝ)..(3 / 10), Gv ρ :=
      intervalIntegral.integral_nonneg (by norm_num) fun ρ hρ ↦ mul_nonneg
        (vertChordIntensity_nonneg ha0 cxB cxH cxRs cxGamma_pos cxGamma_lt_pi hρ.1 zero_le_one)
        (Real.exp_nonneg _)
    have htail2 : 0 ≤ ∫ ρ in (3 / 2 : ℝ)..cxRs, Gv ρ :=
      intervalIntegral.integral_nonneg hrs32 fun ρ hρ ↦ mul_nonneg
        (vertChordIntensity_nonneg ha0 cxB cxH cxRs cxGamma_pos cxGamma_lt_pi
          (by linarith [hρ.1]) zero_le_one)
        (Real.exp_nonneg _)
    have hbox : (12 / 10 : ℝ) * (3 * (10000 / 27183 : ℝ) ^ 3) ≤
        ∫ ρ in (3 / 10 : ℝ)..(3 / 2), Gv ρ := by
      have hmono := intervalIntegral.integral_mono_on (by norm_num : (3 / 10 : ℝ) ≤ 3 / 2)
        (intervalIntegrable_const (c := 3 * (10000 / 27183 : ℝ) ^ 3))
        (hGv_int.mono_set (by
          rw [uIcc_of_le cxRs_pos.le, uIcc_of_le (by norm_num : (3 / 10 : ℝ) ≤ 3 / 2)]
          exact h310_32))
        fun ρ hρ ↦ ?_
      · rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
        linarith [hmono]
      · have hv_eq : vertChordHalfLength cxRs cxGamma ρ = ρ := by
          rw [vertChordHalfLength_def, cx_tan_gamma_div_two, mul_one, min_eq_right]
          rw [Real.le_sqrt (by linarith [hρ.1]) (by dsimp [cxRs]; nlinarith [hρ.1, hρ.2])]
          dsimp [cxRs]; nlinarith [hρ.1, hρ.2]
        have hle : vertChordIntensity cxA cxB cxH cxRs cxGamma 1 ρ ≤ 3 := by
          rw [vertChordIntensity_def, hv_eq]
          calc ∫ y in (-ρ)..ρ, 1 * losProb cxA cxB (√(ρ ^ 2 + y ^ 2)) cxH
              ≤ ∫ _ in (-ρ)..ρ, (1 : ℝ) := by
                refine intervalIntegral.integral_mono_on (by linarith [hρ.1]) ?_
                  intervalIntegrable_const fun y _ ↦ ?_
                · have hswap : (fun y : ℝ ↦ 1 * losProb cxA cxB (√(ρ ^ 2 + y ^ 2)) cxH) =
                      fun y ↦ 1 * losProb cxA cxB (√(y ^ 2 + ρ ^ 2)) cxH := by
                    ext y; simp only [add_comm]
                  rw [hswap]
                  exact intervalIntegrable_lamV_mul_losProb ha0 cxB cxH 1 ρ _ _
                · rw [one_mul]; exact losProb_le_one ha0 cxB _ cxH
            _ = 2 * ρ := by rw [intervalIntegral.integral_const, smul_eq_mul]; ring
            _ ≤ 3 := by linarith [hρ.2]
        have hge : (59 / 100 : ℝ) ≤ vertChordIntensity cxA cxB cxH cxRs cxGamma 1 ρ := by
          rw [vertChordIntensity_def, hv_eq]
          calc (59 / 100 : ℝ) ≤ (2 * ρ) * (99 / 100) := by nlinarith [hρ.1]
            _ = ∫ _ in (-ρ)..ρ, (1 : ℝ) * (99 / 100) := by
                rw [intervalIntegral.integral_const, smul_eq_mul]; ring
            _ ≤ ∫ y in (-ρ)..ρ, 1 * losProb cxA cxB (√(ρ ^ 2 + y ^ 2)) cxH := by
                refine intervalIntegral.integral_mono_on (by linarith [hρ.1])
                  intervalIntegrable_const ?_ fun y _ ↦
                  mul_le_mul_of_nonneg_left (cx_losProb_ge _) zero_le_one
                have hswap : (fun y : ℝ ↦ 1 * losProb cxA cxB (√(ρ ^ 2 + y ^ 2)) cxH) =
                    fun y ↦ 1 * losProb cxA cxB (√(y ^ 2 + ρ ^ 2)) cxH := by
                  ext y; simp only [add_comm]
                rw [hswap]
                exact intervalIntegrable_lamV_mul_losProb ha0 cxB cxH 1 ρ _ _
        exact hkernel _ hge hle
    change (12 / 10 : ℝ) * (3 * (10000 / 27183 : ℝ) ^ 3) ≤ ∫ ρ in (0 : ℝ)..cxRs, Gv ρ
    linarith
  have hnum : (1505 / 100 : ℝ) ≤
      24 * (2 * ((3 / 2 : ℝ) * (3 * (10000 / 27183 : ℝ) ^ 3)) +
        (12 / 10 : ℝ) * (3 * (10000 / 27183 : ℝ) ^ 3)) := by norm_num
  change (1505 / 100 : ℝ) ≤ 24 * (2 * (∫ ρ in (0 : ℝ)..Lh, Gh ρ) + ∫ ρ in (0 : ℝ)..cxRs, Gv ρ)
  linarith

lemma cx_f0_rs_ge :
    -(216 : ℝ) ≤ sectorZeroCumulant cxA cxB cxH cxGamma (cxLamL : ℝ) (cxLamV : ℝ) cxRs := by
  have ha0 : (0 : ℝ) ≤ cxA := by dsimp [cxA]; norm_num
  rw [sectorZeroCumulant_eq_integral]
  have hlamL : (cxLamL : ℝ) = 24 := rfl
  have hlamV : (cxLamV : ℝ) = 1 := rfl
  rw [hlamL, hlamV]
  have hsin_le : Real.sin (cxGamma / 2) ≤ 1 := Real.sin_le_one _
  have hsin_nn : 0 ≤ Real.sin (cxGamma / 2) := cx_sin_gamma_div_two_bounds.1.trans' (by norm_num)
  have hh_int : IntervalIntegrable
      (fun ρ ↦ Real.exp (-horizChordIntensity cxA cxB cxH cxRs cxGamma 1 ρ) - 1)
      volume 0 (cxRs * Real.sin (cxGamma / 2)) := by
    refine cx_intervalIntegrable_of_bounded (C := 1) (mul_nonneg cxRs_pos.le hsin_nn) ?_
      fun ρ hρ ↦ ?_
    · exact (Real.continuous_exp.measurable.comp
        (measurable_horizChordIntensity cxA cxB cxH cxRs cxGamma 1).neg).sub measurable_const
    · have hnn : 0 ≤ horizChordIntensity cxA cxB cxH cxRs cxGamma 1 ρ :=
        horizChordIntensity_nonneg ha0 cxB cxH cxRs_pos.le cxGamma_pos cxGamma_lt_pi
          (by rw [abs_of_nonneg hρ.1]; exact hρ.2) zero_le_one
      have h1 : Real.exp (-horizChordIntensity cxA cxB cxH cxRs cxGamma 1 ρ) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by linarith)
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h1)]
      linarith [Real.exp_pos (-horizChordIntensity cxA cxB cxH cxRs cxGamma 1 ρ)]
  have hv_int : IntervalIntegrable
      (fun ρ ↦ Real.exp (-vertChordIntensity cxA cxB cxH cxRs cxGamma 1 ρ) - 1)
      volume 0 cxRs := by
    refine cx_intervalIntegrable_of_bounded (C := 1) cxRs_pos.le ?_ fun ρ hρ ↦ ?_
    · exact (Real.continuous_exp.measurable.comp
        (measurable_vertChordIntensity cxA cxB cxH cxRs cxGamma 1).neg).sub measurable_const
    · have hnn : 0 ≤ vertChordIntensity cxA cxB cxH cxRs cxGamma 1 ρ :=
        vertChordIntensity_nonneg ha0 cxB cxH cxRs cxGamma_pos cxGamma_lt_pi hρ.1 zero_le_one
      have h1 : Real.exp (-vertChordIntensity cxA cxB cxH cxRs cxGamma 1 ρ) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by linarith)
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h1)]
      linarith [Real.exp_pos (-vertChordIntensity cxA cxB cxH cxRs cxGamma 1 ρ)]
  have hh_ge : -(3 : ℝ) ≤ ∫ ρ in (0 : ℝ)..(cxRs * Real.sin (cxGamma / 2)),
      (Real.exp (-horizChordIntensity cxA cxB cxH cxRs cxGamma 1 ρ) - 1) := by
    have hconst : -(cxRs * Real.sin (cxGamma / 2)) =
        ∫ _ in (0 : ℝ)..(cxRs * Real.sin (cxGamma / 2)), (-1 : ℝ) := by
      rw [intervalIntegral.integral_const, smul_eq_mul]; ring
    have hmono := intervalIntegral.integral_mono_on (mul_nonneg cxRs_pos.le hsin_nn)
      intervalIntegrable_const hh_int
      fun ρ _ ↦ show (-1 : ℝ) ≤ Real.exp (-horizChordIntensity cxA cxB cxH cxRs cxGamma 1 ρ) - 1 by
        linarith [Real.exp_pos (-horizChordIntensity cxA cxB cxH cxRs cxGamma 1 ρ)]
    have h3 : -(3 : ℝ) ≤ -(cxRs * Real.sin (cxGamma / 2)) := by
      have hrs3 : cxRs ≤ 3 := by dsimp [cxRs]; norm_num
      have hmul : cxRs * Real.sin (cxGamma / 2) ≤ 3 * 1 :=
        mul_le_mul hrs3 hsin_le hsin_nn (by norm_num)
      linarith
    linarith
  have hv_ge : -(3 : ℝ) ≤ ∫ ρ in (0 : ℝ)..cxRs,
      (Real.exp (-vertChordIntensity cxA cxB cxH cxRs cxGamma 1 ρ) - 1) := by
    have hconst : -cxRs = ∫ _ in (0 : ℝ)..cxRs, (-1 : ℝ) := by
      rw [intervalIntegral.integral_const, smul_eq_mul]; ring
    have hmono := intervalIntegral.integral_mono_on cxRs_pos.le
      intervalIntegrable_const hv_int
      fun ρ _ ↦ show (-1 : ℝ) ≤ Real.exp (-vertChordIntensity cxA cxB cxH cxRs cxGamma 1 ρ) - 1 by
        linarith [Real.exp_pos (-vertChordIntensity cxA cxB cxH cxRs cxGamma 1 ρ)]
    have h3 : -(3 : ℝ) ≤ -cxRs := by dsimp [cxRs]; norm_num
    linarith
  linarith

/-- Positivity and explicit positive lower bound on $p_1(3)$ at the counterexample parameters. -/
lemma cx_p1_rs_pos_and_lb :
    (0 : ℝ) < sectorLoadPMF cxA cxB cxH cxGamma (cxLamL : ℝ) (cxLamV : ℝ) 1 cxRs ∧
      (1505 / 100 : ℝ) * (10000 / 27183 : ℝ) ^ 216 ≤
        sectorLoadPMF cxA cxB cxH cxGamma (cxLamL : ℝ) (cxLamV : ℝ) 1 cxRs := by
  have ha0 : (0 : ℝ) ≤ cxA := by dsimp [cxA]; norm_num
  have hpos := sectorLoadPMF_pos ha0 cxB cxH cxRs_pos cxGamma_pos cxGamma_lt_pi
    (NNReal.coe_pos.mpr cxLamL_pos) (NNReal.coe_pos.mpr cxLamV_pos) 1
  refine ⟨hpos, ?_⟩
  rw [sectorLoadPMF_one, sectorTaylorCoeff_def]
  simp only [one_ne_zero, ↓reduceIte, Nat.factorial_one, Nat.cast_one, div_one]
  have hexp_ge : (10000 / 27183 : ℝ) ^ 216 ≤
      Real.exp (sectorZeroCumulant cxA cxB cxH cxGamma (cxLamL : ℝ) (cxLamV : ℝ) cxRs) :=
    (cx_exp_neg_nat_ge 216).trans (Real.exp_le_exp.mpr (by push_cast; exact cx_f0_rs_ge))
  have hmul := mul_le_mul hexp_ge cx_gp0_rs_ge (by norm_num) (Real.exp_pos _).le
  linarith

end Papers.arxiv_2606_28940
