module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mingchen Xia, Kewei Zhang, "A
   counterexample to the bounded mass property", arXiv:2608.21053,
   https://arxiv.org/abs/2608.21053. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_21053.TransportMajorant

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Mass Decay Estimate `m_η = ∫ r_η → 0` for `arXiv:2608.21053`

Integration bounds on the four terms of `rRaw η` showing `mCorr η = ∫ rRaw η → 0` as `η → 0+`
for §4 (Step 3) of Mingchen Xia and Kewei Zhang, *"A counterexample to the bounded mass
property"* (`arXiv:2608.21053`).

## Main declarations

- `mCorr`, `mCorr_def`, `mCorr_nonneg`: total integral `m_η = ∫_{-2}^{x_η^*} r_η(s) ds`.
- `tendsto_mCorr_nhdsGT_zero`: proof that `Tendsto mCorr (𝓝[>] 0) (𝓝 0)`.

## Source correspondence & errata

- Compiled source `main.tex` §4, Step 3 (`\cref{prop:transport}`).
  Errata: None.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff Manifold Topology

namespace Papers.arxiv_2608_21053

/-- Total integral `m_η = ∫_{-2}^{x_η^*} r_η(s) ds = ∫_ℝ r_η(s) ds`. -/
def mCorr (η : ℝ) : ℝ := ∫ s in (-2 : ℝ)..(xStarParam η), rRaw η s

/-- Definitional formula for `mCorr`. -/
theorem mCorr_def (η : ℝ) : mCorr η = ∫ s in (-2 : ℝ)..(xStarParam η), rRaw η s := by
  rw [mCorr]

private lemma neg_two_lt_neg_quarter : (-2 : ℝ) < -1 / 4 := by norm_num

private lemma neg_quarter_lt_xStarParam {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1 / 10) :
    -1 / 4 < xStarParam η := by
  have ha := aParam_pos hη0
  have hx0 : 0 < xStarParam η := by
    rw [xStarParam_def]
    exact div_pos (by linarith [ten_lt_qZeroParam hη0 hη1]) ha
  linarith

/-- Ordering `-2 < xStarParam η` for `0 < η < 1/10`. -/
theorem neg_two_lt_xStarParam {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1 / 10) :
    -2 < xStarParam η :=
  neg_two_lt_neg_quarter.trans (neg_quarter_lt_xStarParam hη0 hη1)

/-- Nonnegativity of `mCorr η` for `0 < η < 1/10`. -/
theorem mCorr_nonneg {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1 / 10) : 0 ≤ mCorr η := by
  rw [mCorr_def]
  exact intervalIntegral.integral_nonneg (neg_two_lt_xStarParam hη0 hη1).le
    fun s _ ↦ rRaw_nonneg hη0 s

private lemma eta_mul_xStarParam_le {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1 / 10) :
    η * (xStarParam η + 2) ≤
      Real.sqrt (8 / kappaTransport * Real.sqrt η) +
        η * Real.sqrt (η / (2 * kappaTransport)) + 2 * η := by
  have ha := aParam_pos hη0
  have hκ := kappaTransport_pos
  have hlog_nn : 0 ≤ Real.log (1 / η) := by linarith [log_inv_gt_two hη0 hη1]
  have hinv_le : 1 ≤ (η ^ 2)⁻¹ := by
    rw [one_le_inv₀ (sq_pos_of_pos hη0)]; nlinarith
  have hsq_q : (η * (qZeroParam η / aParam η)) ^ 2 ≤ 8 / kappaTransport * Real.sqrt η := by
    have hlog_η : η * Real.log (1 / η) ≤ 2 * Real.sqrt η := by
      let s := Real.sqrt (1 / η)
      have hs_pos : 0 < s := Real.sqrt_pos.mpr (one_div_pos.mpr hη0)
      have hs_sq : s ^ 2 = 1 / η := Real.sq_sqrt (one_div_pos.mpr hη0).le
      have hlog : Real.log (1 / η) = 2 * Real.log s := by
        rw [← hs_sq, Real.log_pow]; norm_num
      have hlog_le : Real.log s ≤ s := (Real.log_le_sub_one_of_pos hs_pos).trans (by linarith)
      have hηs : η * s = Real.sqrt η := by
        refine (sq_eq_sq₀ (by positivity) (Real.sqrt_nonneg _)).mp ?_
        rw [mul_pow, hs_sq, Real.sq_sqrt hη0.le]; field_simp
      calc η * Real.log (1 / η) = 2 * (η * Real.log s) := by rw [hlog]; ring
        _ ≤ 2 * (η * s) := by gcongr
        _ = 2 * Real.sqrt η := by rw [hηs]
    calc (η * (qZeroParam η / aParam η)) ^ 2
        = η ^ 2 * qZeroParam η ^ 2 / aParam η ^ 2 := by ring
      _ = η ^ 2 * ((1 + (η ^ 2)⁻¹) * Real.log (1 / η)) / (kappaTransport / (2 * η)) := by
          rw [sq_qZeroParam hη0 hη1, log_inv_mul_epsParam_eq hη0, sq_aParam hη0]
      _ = (2 / kappaTransport) * (η ^ 2 + 1) * (η * Real.log (1 / η)) := by
          field_simp
      _ ≤ (2 / kappaTransport) * 2 * (2 * Real.sqrt η) := by
          have hη21 : η ^ 2 + 1 ≤ 2 := by nlinarith
          gcongr
      _ = 8 / kappaTransport * Real.sqrt η := by ring
  have h1 : η * (qZeroParam η / aParam η) ≤ Real.sqrt (8 / kappaTransport * Real.sqrt η) :=
    Real.le_sqrt_of_sq_le hsq_q
  have h2 : (aParam η)⁻¹ = Real.sqrt (2 * η / kappaTransport) := by
    rw [aParam_def, ← Real.sqrt_inv, inv_div]
  have h3 : η * ((1 / 2) / aParam η) = η * Real.sqrt (η / (2 * kappaTransport)) := by
    rw [div_eq_mul_inv, h2]
    have heq : (1 / 2 : ℝ) * Real.sqrt (2 * η / kappaTransport) =
        Real.sqrt (η / (2 * kappaTransport)) := by
      refine (sq_eq_sq₀ (by positivity) (Real.sqrt_nonneg _)).mp ?_
      rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
      ring
    rw [heq]
  calc η * (xStarParam η + 2)
      = η * (qZeroParam η / aParam η) + η * ((1 / 2) / aParam η) + 2 * η := by
          rw [xStarParam_def]; ring
    _ ≤ _ := by rw [h3]; linarith

private lemma integral_rTerm0_le {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1 / 10) :
    ∫ s in (-2 : ℝ)..(xStarParam η), rTerm0 η s ≤
      constMajCoeff * (Real.sqrt (8 / kappaTransport * Real.sqrt η) +
        η * Real.sqrt (η / (2 * kappaTransport)) + 2 * η) := by
  have hint1 : IntervalIntegrable (rTerm0 η) volume (-2) (xStarParam η) :=
    (contDiff_rTerm0 η).continuous.intervalIntegrable _ _
  have hint2 : IntervalIntegrable (fun _ : ℝ ↦ constMajCoeff * η) volume (-2) (xStarParam η) :=
    continuous_const.intervalIntegrable _ _
  have hle : ∫ s in (-2 : ℝ)..(xStarParam η), rTerm0 η s ≤
      ∫ s in (-2 : ℝ)..(xStarParam η), (constMajCoeff * η) := by
    refine intervalIntegral.integral_mono_on (neg_two_lt_xStarParam hη0 hη1).le hint1 hint2
      fun s _ ↦ ?_
    rw [rTerm0_def]
    exact mul_le_of_le_one_right (mul_nonneg constMajCoeff_pos.le hη0.le) (rBump_le_one η s)
  rw [intervalIntegral.integral_const, smul_eq_mul, sub_neg_eq_add] at hle
  calc _ ≤ (xStarParam η + 2) * (constMajCoeff * η) := hle
    _ = constMajCoeff * (η * (xStarParam η + 2)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (eta_mul_xStarParam_le hη0 hη1) constMajCoeff_pos.le

private lemma exp_neg256_bounds {η : ℝ} (hη0 : 0 < η) (hη_exp : η < Real.exp (-256)) :
    η < 1 / 100 ∧ 256 < Real.log (1 / η) ∧ 16 < rOneParam η := by
  have he1 : (5 / 2 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have h6 : (100 : ℝ) < Real.exp 6 := by
    have hpow : (5 / 2 : ℝ) ^ (6 : ℕ) < Real.exp 1 ^ (6 : ℕ) :=
      pow_lt_pow_left₀ he1 (by norm_num) (by norm_num)
    rw [← Real.exp_nat_mul, Nat.cast_ofNat, mul_one] at hpow
    have hnum : (100 : ℝ) < (5 / 2 : ℝ) ^ (6 : ℕ) := by norm_num
    linarith
  have hmul256 : Real.exp 256 * η < 1 := by
    have h := mul_lt_mul_of_pos_left hη_exp (Real.exp_pos 256)
    rwa [← Real.exp_add, show (256 : ℝ) + -256 = 0 by norm_num, Real.exp_zero] at h
  have h100_le : (100 : ℝ) < Real.exp 256 :=
    h6.trans_le (Real.exp_le_exp.mpr (by norm_num))
  have hη100 : η < 1 / 100 := by nlinarith
  have hlog256 : 256 < Real.log (1 / η) := by
    rw [Real.lt_log_iff_exp_lt (one_div_pos.mpr hη0), lt_div_iff₀ hη0]
    exact hmul256
  have hR16 : 16 < rOneParam η := by
    rw [rOneParam_def, Real.lt_sqrt (by norm_num)]; linarith
  exact ⟨hη100, hlog256, hR16⟩

private lemma integral_rTerm1_le {η : ℝ} (hη0 : 0 < η) (hη_exp : η < Real.exp (-256)) :
    ∫ s in (-2 : ℝ)..(xStarParam η), rTerm1 η s ≤
      Real.sqrt (8 * kappaTransport) * (8 / Real.log (1 / η)) := by
  obtain ⟨hη100, hlog256, hR16⟩ := exp_neg256_bounds hη0 hη_exp
  have hη1 : η < 1 / 10 := by linarith
  have hR8 : 8 < rOneParam η := by linarith
  let xR : ℝ := (qZeroParam η + 1 / 2 - (rOneParam η - 1)) / aParam η
  have ha := aParam_pos hη0
  have hq_xR : qLin η xR = rOneParam η - 1 := by
    rw [qLin_def]; dsimp only [xR]; field_simp; ring
  have hxR_lt : xR < xStarParam η := by
    rw [xStarParam_def]; dsimp only [xR]
    exact div_lt_div_of_pos_right (by linarith) ha
  have hxL_lt : -1 / 4 < xR := by
    have hq_neg : rOneParam η - 1 < qLin η (-1 / 4) := by
      rw [qLin_def]
      have := three_rOneParam_lt_qZeroParam hη0 hη100
      linarith
    have hq_diff : aParam η * (xR - (-1 / 4)) = qLin η (-1 / 4) - qLin η xR := by
      rw [qLin_def, qLin_def]; ring
    nlinarith
  have hi_cd := (contDiff_rTerm1 η).continuous
  have hi1 : IntervalIntegrable (rTerm1 η) volume (-2) (-1 / 4) := hi_cd.intervalIntegrable _ _
  have hi2 : IntervalIntegrable (rTerm1 η) volume (-1 / 4) xR := hi_cd.intervalIntegrable _ _
  have hi3 : IntervalIntegrable (rTerm1 η) volume xR (xStarParam η) :=
    hi_cd.intervalIntegrable _ _
  have hsplit : ∫ s in (-2 : ℝ)..(xStarParam η), rTerm1 η s =
      ∫ s in (-1 / 4 : ℝ)..xR, rTerm1 η s := by
    have h1 := intervalIntegral.integral_add_adjacent_intervals (hi1.trans hi2) hi3
    have h2 := intervalIntegral.integral_add_adjacent_intervals hi1 hi2
    have hz1 : ∫ s in (-2 : ℝ)..(-1 / 4), rTerm1 η s = 0 := by
      rw [intervalIntegral.integral_congr fun s hs ↦ ?_, intervalIntegral.integral_zero]
      have hs' := (Set.uIcc_of_le neg_two_lt_neg_quarter.le).subset hs
      rw [rTerm1_def, rBump_eq_zero_of_le hs'.2, zero_mul, zero_mul]
    have hz3 : ∫ s in xR..(xStarParam η), rTerm1 η s = 0 := by
      rw [intervalIntegral.integral_congr fun s hs ↦ ?_, intervalIntegral.integral_zero]
      have hs' := (Set.uIcc_of_le hxR_lt.le).subset hs
      have hqs : qLin η s ≤ rOneParam η - 1 := by
        rw [← hq_xR, qLin_def, qLin_def]; nlinarith [hs'.1]
      have hb : rBeta1 η s = 0 := by
        rw [rBeta1_def]; exact chiCutoff_eq_zero_of_nonpos (by linarith)
      rw [rTerm1_def, hb, mul_zero, zero_mul]
    linarith
  let F : ℝ → ℝ := fun s ↦ qLin η s * Real.exp (-(qLin η s) ^ 2)
  let F' : ℝ → ℝ := fun s ↦ aParam η * (2 * qLin η s ^ 2 - 1) * Real.exp (-(qLin η s) ^ 2)
  have hF_deriv (s : ℝ) : HasDerivAt F (F' s) s := by
    have hq := hasDerivAt_qLin η s
    have hexp := (hq.pow 2).neg.exp
    refine (hq.mul hexp).congr_deriv ?_
    dsimp only [F', Pi.neg_apply, Pi.pow_apply, Nat.cast_ofNat, Nat.reduceSub, pow_one]
    ring
  have hF'_cont : Continuous F' := by
    dsimp only [F']
    exact (continuous_const.mul ((continuous_const.mul
      ((contDiff_qLin η).continuous.pow 2)).sub continuous_const)).mul
      (Real.continuous_exp.comp ((contDiff_qLin η).continuous.pow 2).neg)
  have hcoef_eq : 2 * kappaTransport / (η * aParam η) =
      Real.sqrt (8 * kappaTransport) * Real.sqrt (1 / η) := by
    have hκ := kappaTransport_pos
    refine (sq_eq_sq₀ (by positivity) (by positivity)).mp ?_
    rw [div_pow, mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity),
      Real.sq_sqrt (by positivity), sq_aParam hη0]
    field_simp; ring
  have hmaj : ∫ s in (-1 / 4 : ℝ)..xR, rTerm1 η s ≤
      (2 * kappaTransport / (η * aParam η)) * (F xR - F (-1 / 4)) := by
    have hF'_int : IntervalIntegrable (fun s ↦ (2 * kappaTransport / (η * aParam η)) * F' s)
        volume (-1 / 4) xR := (continuous_const.mul hF'_cont).intervalIntegrable _ _
    have hle := intervalIntegral.integral_mono_on hxL_lt.le hi2 hF'_int fun s hs ↦ ?_
    · rw [intervalIntegral.integral_const_mul,
        intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hF_deriv s)
          (hF'_cont.intervalIntegrable _ _)] at hle
      exact hle
    · have hB1 : rBump η s ≤ 1 := rBump_le_one η s
      have hB0 : 0 ≤ rBump η s := rBump_nonneg η s
      have hb1 : rBeta1 η s ≤ 1 := rBeta1_le_one η s
      have hb0 : 0 ≤ rBeta1 η s := rBeta1_nonneg η s
      have hq_ge : 1 ≤ qLin η s := by
        have hq_xR_ge : qLin η xR ≤ qLin η s := by
          rw [qLin_def, qLin_def]; nlinarith [hs.2]
        linarith
      have hq_sq : qLin η s ^ 2 ≤ 2 * qLin η s ^ 2 - 1 := by nlinarith
      have hexp_nn : 0 ≤ Real.exp (-(qLin η s) ^ 2) := (Real.exp_pos _).le
      have h1 : rTerm1 η s ≤ 2 * kappaTransport * qLin η s ^ 2 * tLin η s := by
        rw [rTerm1_def]
        have hBb : rBump η s * rBeta1 η s ≤ 1 := by nlinarith
        have hκ := kappaTransport_pos
        have hpos : 0 ≤ 2 * kappaTransport * qLin η s ^ 2 * tLin η s := by
          have := (tLin_pos hη0 s).le; positivity
        exact mul_le_of_le_one_left hpos hBb
      have h2 : 2 * kappaTransport * qLin η s ^ 2 * tLin η s =
          (2 * kappaTransport / (η * aParam η)) *
            (aParam η * qLin η s ^ 2 * Real.exp (-(qLin η s) ^ 2)) := by
        rw [tLin_def]; field_simp
      have h3 : aParam η * qLin η s ^ 2 * Real.exp (-(qLin η s) ^ 2) ≤ F' s := by
        dsimp only [F']
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hq_sq ha.le) hexp_nn
      have hκ := kappaTransport_pos
      calc rTerm1 η s ≤ _ := h1
        _ = _ := h2
        _ ≤ _ := mul_le_mul_of_nonneg_left h3 (by positivity)
  have hF_neg : 0 ≤ F (-1 / 4) := by
    have hq_nn : 0 ≤ qLin η (-1 / 4) := by
      have : rOneParam η - 1 ≤ qLin η (-1 / 4) := by
        rw [← hq_xR, qLin_def, qLin_def]; nlinarith [hxL_lt]
      linarith
    exact mul_nonneg hq_nn (Real.exp_pos _).le
  have hF_sub : F xR - F (-1 / 4) ≤ (rOneParam η - 1) * Real.exp (-(rOneParam η - 1) ^ 2) := by
    dsimp only [F]; rw [hq_xR]; linarith
  have hsq_R : rOneParam η ^ 2 = Real.log (1 / η) := by
    rw [rOneParam_def]; exact Real.sq_sqrt (by linarith)
  have hsqrt_eq : Real.sqrt (1 / η) = Real.exp (rOneParam η ^ 2 / 2) := by
    rw [hsq_R]
    refine (sq_eq_sq₀ (Real.sqrt_nonneg _) (Real.exp_pos _).le).mp ?_
    rw [Real.sq_sqrt (one_div_pos.mpr hη0).le, ← Real.exp_nat_mul, Nat.cast_ofNat,
      show 2 * (Real.log (1 / η) / 2) = Real.log (1 / η) by ring,
      Real.exp_log (one_div_pos.mpr hη0)]
  have hexp_est : Real.sqrt (1 / η) * (rOneParam η - 1) * Real.exp (-(rOneParam η - 1) ^ 2) ≤
      8 / Real.log (1 / η) := by
    have hR1_exp : rOneParam η - 1 ≤ Real.exp (rOneParam η) := by
      linarith [Real.add_one_le_exp (rOneParam η)]
    have hexp_arg : rOneParam η ^ 2 / 2 + rOneParam η - (rOneParam η - 1) ^ 2 ≤
        -(rOneParam η ^ 2 / 8) := by
      have h3R : 3 * rOneParam η ≤ 3 / 8 * rOneParam η ^ 2 := by nlinarith
      linarith
    have hexp8 : Real.exp (-(rOneParam η ^ 2 / 8)) ≤ 8 / Real.log (1 / η) := by
      have hadd := Real.add_one_le_exp (rOneParam η ^ 2 / 8)
      have hpos : 0 < rOneParam η ^ 2 / 8 := by nlinarith
      rw [Real.exp_neg]
      calc (Real.exp (rOneParam η ^ 2 / 8))⁻¹
          ≤ (rOneParam η ^ 2 / 8)⁻¹ := inv_anti₀ hpos (by linarith)
        _ = 8 / Real.log (1 / η) := by rw [hsq_R]; ring
    have hexp_comb : Real.exp (rOneParam η ^ 2 / 2) * Real.exp (rOneParam η) *
        Real.exp (-(rOneParam η - 1) ^ 2) =
        Real.exp (rOneParam η ^ 2 / 2 + rOneParam η - (rOneParam η - 1) ^ 2) := by
      rw [← Real.exp_add, ← Real.exp_add, ← sub_eq_add_neg]
    calc Real.sqrt (1 / η) * (rOneParam η - 1) * Real.exp (-(rOneParam η - 1) ^ 2)
        ≤ Real.exp (rOneParam η ^ 2 / 2) * Real.exp (rOneParam η) *
            Real.exp (-(rOneParam η - 1) ^ 2) := by rw [hsqrt_eq]; gcongr
      _ = Real.exp (rOneParam η ^ 2 / 2 + rOneParam η - (rOneParam η - 1) ^ 2) := hexp_comb
      _ ≤ Real.exp (-(rOneParam η ^ 2 / 8)) := Real.exp_le_exp.mpr hexp_arg
      _ ≤ 8 / Real.log (1 / η) := hexp8
  rw [hsplit]
  have hκ := kappaTransport_pos
  calc ∫ s in (-1 / 4 : ℝ)..xR, rTerm1 η s
      ≤ (2 * kappaTransport / (η * aParam η)) * (F xR - F (-1 / 4)) := hmaj
    _ ≤ (Real.sqrt (8 * kappaTransport) * Real.sqrt (1 / η)) *
          ((rOneParam η - 1) * Real.exp (-(rOneParam η - 1) ^ 2)) := by
        rw [hcoef_eq]
        exact mul_le_mul_of_nonneg_left hF_sub (by positivity)
    _ = Real.sqrt (8 * kappaTransport) *
          (Real.sqrt (1 / η) * (rOneParam η - 1) * Real.exp (-(rOneParam η - 1) ^ 2)) := by ring
    _ ≤ Real.sqrt (8 * kappaTransport) * (8 / Real.log (1 / η)) :=
        mul_le_mul_of_nonneg_left hexp_est (Real.sqrt_nonneg _)

private lemma integral_rTerm2_le {η : ℝ} (hη0 : 0 < η) (hη_exp : η < Real.exp (-256))
    (hη_κ : η < kappaTransport / 8) :
    ∫ s in (-2 : ℝ)..(xStarParam η), rTerm2 η s ≤
      heatTransConstOut * kappaTransport * ((rOneParam η + 1) / aParam η) +
        (heatTransConstOut * kappaTransport) ^ 5 / 8 * η ^ 2 := by
  obtain ⟨hη100, hlog256, hR16⟩ := exp_neg256_bounds hη0 hη_exp
  have hη1 : η < 1 / 10 := by linarith
  have ha := aParam_pos hη0
  have ha2 : 2 < aParam η := two_lt_aParam hη0 hη_κ
  have hC := heatTransConstOut_pos
  have hκ := kappaTransport_pos
  let xM : ℝ := (qZeroParam η + 1 / 2 - 2 * rOneParam η) / aParam η
  let xR : ℝ := (qZeroParam η + 1 / 2 - (rOneParam η - 1)) / aParam η
  have hq_xM : qLin η xM = 2 * rOneParam η := by
    rw [qLin_def]; dsimp only [xM]; field_simp; ring
  have hq_xR : qLin η xR = rOneParam η - 1 := by
    rw [qLin_def]; dsimp only [xR]; field_simp; ring
  have hxR_lt : xR < xStarParam η := by
    rw [xStarParam_def]; dsimp only [xR]; exact div_lt_div_of_pos_right (by linarith) ha
  have hxM_lt_xR : xM < xR := div_lt_div_of_pos_right (by linarith) ha
  have hxL_lt_xM : -1 / 4 < xM := by
    have hq_neg : 2 * rOneParam η < qLin η (-1 / 4) := by
      rw [qLin_def]; linarith [three_rOneParam_lt_qZeroParam hη0 hη100]
    have hq_diff : aParam η * (xM - (-1 / 4)) = qLin η (-1 / 4) - qLin η xM := by
      rw [qLin_def, qLin_def]; ring
    nlinarith
  have hi_cd := (contDiff_rTerm2 hη0 hη100).continuous
  have hi1 : IntervalIntegrable (rTerm2 η) volume (-2) (-1 / 4) := hi_cd.intervalIntegrable _ _
  have hi2a : IntervalIntegrable (rTerm2 η) volume (-1 / 4) xM := hi_cd.intervalIntegrable _ _
  have hi2b : IntervalIntegrable (rTerm2 η) volume xM xR := hi_cd.intervalIntegrable _ _
  have hi3 : IntervalIntegrable (rTerm2 η) volume xR (xStarParam η) :=
    hi_cd.intervalIntegrable _ _
  have hsplit : ∫ s in (-2 : ℝ)..(xStarParam η), rTerm2 η s =
      (∫ s in (-1 / 4 : ℝ)..xM, rTerm2 η s) + ∫ s in xM..xR, rTerm2 η s := by
    have h1 := intervalIntegral.integral_add_adjacent_intervals (hi1.trans (hi2a.trans hi2b)) hi3
    have h2 := intervalIntegral.integral_add_adjacent_intervals hi1 (hi2a.trans hi2b)
    have h3 := intervalIntegral.integral_add_adjacent_intervals hi2a hi2b
    have hz1 : ∫ s in (-2 : ℝ)..(-1 / 4), rTerm2 η s = 0 := by
      rw [intervalIntegral.integral_congr fun s hs ↦ ?_, intervalIntegral.integral_zero]
      have hs' := (Set.uIcc_of_le neg_two_lt_neg_quarter.le).subset hs
      rw [rTerm2_def, rBump_eq_zero_of_le hs'.2, zero_mul, zero_mul]
    have hz3 : ∫ s in xR..(xStarParam η), rTerm2 η s = 0 := by
      rw [intervalIntegral.integral_congr fun s hs ↦ ?_, intervalIntegral.integral_zero]
      have hs' := (Set.uIcc_of_le hxR_lt.le).subset hs
      have hqs : qLin η s ≤ rOneParam η - 1 := by
        rw [← hq_xR, qLin_def, qLin_def]; nlinarith [hs'.1]
      have hb : rBeta1 η s = 0 := by
        rw [rBeta1_def]; exact chiCutoff_eq_zero_of_nonpos (by linarith)
      rw [rTerm2_def, hb, mul_zero, zero_mul]
    linarith only [h1, h2, h3, hz1, hz3]
  have hpart_b : ∫ s in xM..xR, rTerm2 η s ≤
      heatTransConstOut * kappaTransport * ((rOneParam η + 1) / aParam η) := by
    have hi_c : IntervalIntegrable (fun _ : ℝ ↦ heatTransConstOut * kappaTransport) volume xM xR :=
      continuous_const.intervalIntegrable xM xR
    have hle := intervalIntegral.integral_mono_on hxM_lt_xR.le hi2b hi_c fun s _ ↦ ?_
    · rw [intervalIntegral.integral_const, smul_eq_mul] at hle
      have hlen : xR - xM = (rOneParam η + 1) / aParam η := by
        dsimp only [xR, xM]; ring
      rwa [hlen, mul_comm] at hle
    · have hden := rBeta1_denom_pos hη0 hη100 s
      have hexp1 : Real.exp (-η / (2 * heatTransConstOut * kappaTransport *
          (qLin η s ^ 2 + (1 - rBeta1 η s)) * tLin η s)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hη0.le) hden.le)
      have hBb : rBump η s * rBeta1 η s ≤ 1 := by
        nlinarith [rBump_nonneg η s, rBump_le_one η s, rBeta1_nonneg η s, rBeta1_le_one η s]
      rw [rTerm2_def]
      calc rBump η s * rBeta1 η s * (heatTransConstOut * kappaTransport * Real.exp _)
          ≤ 1 * (heatTransConstOut * kappaTransport * 1) :=
            mul_le_mul hBb (mul_le_mul_of_nonneg_left hexp1 (by positivity))
              (by positivity) zero_le_one
        _ = heatTransConstOut * kappaTransport := by ring
  have hpart_a : ∫ s in (-1 / 4 : ℝ)..xM, rTerm2 η s ≤
      (heatTransConstOut * kappaTransport) ^ 5 / 8 * η ^ 2 := by
    let y₀ : ℝ := 8 / (heatTransConstOut * kappaTransport) * η⁻¹
    let B₀ : ℝ := heatTransConstOut * kappaTransport *
      ((heatTransConstOut * kappaTransport) ^ 4 / 16 * η ^ 4)
    have hpt (s : ℝ) (hs : s ∈ Set.Icc (-1 / 4 : ℝ) xM) : rTerm2 η s ≤ B₀ := by
      have hq_ge : 2 * rOneParam η ≤ qLin η s := by
        rw [← hq_xM, qLin_def, qLin_def]; nlinarith [hs.2]
      have hq32 : 32 ≤ qLin η s := by linarith
      have hq1024 : 1024 ≤ qLin η s ^ 2 := by nlinarith
      have hb1 : rBeta1 η s = 1 := by
        rw [rBeta1_def]; exact chiCutoff_eq_one_of_one_le (by linarith)
      have hq_pos : 0 < qLin η s := by linarith
      have hexp_q8 : qLin η s ^ 2 / 8 ≤ Real.exp (qLin η s ^ 2 / 8) := by
        linarith [Real.add_one_le_exp (qLin η s ^ 2 / 8)]
      have hexp_q4_poly : qLin η s ^ 4 / 64 ≤ Real.exp (qLin η s ^ 2 / 4) := by
        have h1 := pow_le_pow_left₀ (by positivity) hexp_q8 2
        rw [← Real.exp_nat_mul, Nat.cast_ofNat,
          show 2 * (qLin η s ^ 2 / 8) = qLin η s ^ 2 / 4 by ring, div_pow] at h1
        linarith [show (qLin η s ^ 2) ^ 2 / 8 ^ 2 = qLin η s ^ 4 / 64 by ring]
      have hR_sq : rOneParam η ^ 2 = Real.log (1 / η) := by
        rw [rOneParam_def]; exact Real.sq_sqrt (by linarith)
      have hlog_le_q4 : Real.log (1 / η) ≤ qLin η s ^ 2 / 4 := by
        have : (2 * rOneParam η) ^ 2 ≤ qLin η s ^ 2 := by nlinarith
        rw [mul_pow, hR_sq] at this
        linarith
      have hexp_q4_eta : η⁻¹ ≤ Real.exp (qLin η s ^ 2 / 4) := by
        have h1 : Real.exp (Real.log (1 / η)) = η⁻¹ := by
          rw [Real.exp_log (one_div_pos.mpr hη0), one_div]
        rw [← h1]
        exact Real.exp_le_exp.mpr hlog_le_q4
      have hexp_q2_eta2 : 1 ≤ η ^ 2 * Real.exp (qLin η s ^ 2 / 2) := by
        have h1 : Real.exp (2 * Real.log (1 / η)) = (η ^ 2)⁻¹ := by
          rw [show (2 : ℝ) * Real.log (1 / η) = (2 : ℕ) * Real.log (1 / η) by norm_num,
            Real.exp_nat_mul, Real.exp_log (one_div_pos.mpr hη0), one_div, inv_pow]
        have hle2 : (η ^ 2)⁻¹ ≤ Real.exp (qLin η s ^ 2 / 2) := by
          rw [← h1]; exact Real.exp_le_exp.mpr (by linarith)
        have hm := mul_le_mul_of_nonneg_left hle2 (sq_nonneg η)
        rwa [mul_inv_cancel₀ (sq_pos_of_pos hη0).ne'] at hm
      have hexp_arg_ge : y₀ ≤ η / (2 * heatTransConstOut * kappaTransport *
          (qLin η s ^ 2 + (1 - rBeta1 η s)) * tLin η s) := by
        have hexp_split : Real.exp (qLin η s ^ 2 / 2) * Real.exp (qLin η s ^ 2 / 4) *
            Real.exp (qLin η s ^ 2 / 4) = Real.exp (qLin η s ^ 2) := by
          rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
        have heq_arg : η / (2 * heatTransConstOut * kappaTransport *
            (qLin η s ^ 2 + (1 - rBeta1 η s)) * tLin η s) =
            (η ^ 2 * Real.exp (qLin η s ^ 2 / 2)) *
              (Real.exp (qLin η s ^ 2 / 4) /
                (2 * heatTransConstOut * kappaTransport * qLin η s ^ 2)) *
              Real.exp (qLin η s ^ 2 / 4) := by
          rw [hb1, sub_self, add_zero, tLin_def, Real.exp_neg, ← hexp_split]
          have hqne : qLin η s ^ 2 ≠ 0 := (sq_pos_of_pos hq_pos).ne'
          have he2 := (Real.exp_pos (qLin η s ^ 2 / 2)).ne'
          have he4 := (Real.exp_pos (qLin η s ^ 2 / 4)).ne'
          field_simp
        have hfac2 : 8 / (heatTransConstOut * kappaTransport) ≤
            Real.exp (qLin η s ^ 2 / 4) /
              (2 * heatTransConstOut * kappaTransport * qLin η s ^ 2) := by
          rw [le_div_iff₀ (by positivity)]
          calc 8 / (heatTransConstOut * kappaTransport) *
                (2 * heatTransConstOut * kappaTransport * qLin η s ^ 2)
              = 16 * qLin η s ^ 2 := by field_simp; ring
            _ ≤ qLin η s ^ 2 * qLin η s ^ 2 / 64 := by nlinarith only [hq1024]
            _ = qLin η s ^ 4 / 64 := by ring
            _ ≤ Real.exp (qLin η s ^ 2 / 4) := hexp_q4_poly
        rw [heq_arg]
        calc y₀ = 1 * (8 / (heatTransConstOut * kappaTransport)) * η⁻¹ := by
              dsimp only [y₀]; ring
          _ ≤ (η ^ 2 * Real.exp (qLin η s ^ 2 / 2)) *
                (Real.exp (qLin η s ^ 2 / 4) /
                  (2 * heatTransConstOut * kappaTransport * qLin η s ^ 2)) *
                Real.exp (qLin η s ^ 2 / 4) := by
              gcongr
      have hexp_y0 : Real.exp (-y₀) ≤ (heatTransConstOut * kappaTransport) ^ 4 / 16 * η ^ 4 := by
        have hy_pos : 0 < y₀ := by positivity
        have h1 : (y₀ / 4) ^ 4 ≤ Real.exp y₀ := by
          have hadd := Real.add_one_le_exp (y₀ / 4)
          have hpow := pow_le_pow_left₀ (by linarith only [hy_pos])
            (by linarith only [hadd] : y₀ / 4 ≤ Real.exp (y₀ / 4)) 4
          rwa [← Real.exp_nat_mul, Nat.cast_ofNat,
            show 4 * (y₀ / 4) = y₀ by ring] at hpow
        have hy_eq : y₀ / 4 = 2 / (heatTransConstOut * kappaTransport * η) := by
          dsimp only [y₀]; rw [div_eq_mul_inv, div_eq_mul_inv, mul_inv]; ring
        rw [Real.exp_neg]
        refine (inv_anti₀ (by positivity) h1).trans_eq ?_
        rw [hy_eq, div_pow, inv_div]
        ring
      have hBb : rBump η s * rBeta1 η s ≤ 1 := by
        rw [hb1, mul_one]; exact rBump_le_one η s
      have hneg_exp : -η / (2 * heatTransConstOut * kappaTransport *
          (qLin η s ^ 2 + (1 - rBeta1 η s)) * tLin η s) ≤ -y₀ := by
        rw [neg_div]; linarith only [hexp_arg_ge]
      rw [rTerm2_def]
      calc rBump η s * rBeta1 η s * (heatTransConstOut * kappaTransport * Real.exp _)
          ≤ 1 * (heatTransConstOut * kappaTransport * Real.exp (-y₀)) :=
            mul_le_mul hBb (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hneg_exp)
              (by positivity)) (by positivity) zero_le_one
        _ ≤ B₀ := by
            rw [one_mul]; dsimp only [B₀]
            exact mul_le_mul_of_nonneg_left hexp_y0 (by positivity)
    have hle := intervalIntegral.integral_mono_on hxL_lt_xM.le hi2a
      ((continuous_const (y := B₀)).intervalIntegrable (-1 / 4) xM) hpt
    rw [intervalIntegral.integral_const, smul_eq_mul] at hle
    have hlen : xM - (-1 / 4) ≤ 2 * (η ^ 2)⁻¹ := by
      have hxM_lt : xM < xStarParam η := hxM_lt_xR.trans hxR_lt
      have h1_inv : 1 ≤ (η ^ 2)⁻¹ := by
        rw [one_le_inv₀ (sq_pos_of_pos hη0)]; nlinarith only [hη0, hη1]
      have hq0_sq : qZeroParam η ^ 2 ≤ 2 * (η ^ 2)⁻¹ * Real.log (1 / η) := by
        rw [sq_qZeroParam hη0 hη1, log_inv_mul_epsParam_eq hη0]
        nlinarith only [h1_inv, log_inv_gt_two hη0 hη1]
      have hlog_bd : Real.log (1 / η) ≤ 1 / η := by
        linarith only [Real.log_le_sub_one_of_pos (one_div_pos.mpr hη0)]
      have hq0_lt : qZeroParam η ≤ (η ^ 2)⁻¹ := by
        have h2inv : 2 * (1 / η) ≤ (η ^ 2)⁻¹ := by
          rw [one_div, inv_eq_one_div, inv_eq_one_div, mul_one_div,
            div_le_div_iff₀ hη0 (sq_pos_of_pos hη0)]
          nlinarith only [hη0, hη100]
        have hsq : qZeroParam η ^ 2 ≤ ((η ^ 2)⁻¹) ^ 2 := by
          calc qZeroParam η ^ 2 ≤ 2 * (η ^ 2)⁻¹ * (1 / η) := by
                nlinarith only [hq0_sq, hlog_bd, h1_inv]
            _ = (η ^ 2)⁻¹ * (2 * (1 / η)) := by ring
            _ ≤ (η ^ 2)⁻¹ * (η ^ 2)⁻¹ := by gcongr
            _ = _ := (sq _).symm
        exact (Real.le_sqrt_of_sq_le hsq).trans_eq (Real.sqrt_sq (by positivity))
      have hxStar_le : xStarParam η ≤ (η ^ 2)⁻¹ := by
        rw [xStarParam_def, div_le_iff₀ ha]
        calc qZeroParam η + 1 / 2 ≤ (η ^ 2)⁻¹ + 1 / 2 := by linarith only [hq0_lt]
          _ ≤ (η ^ 2)⁻¹ * 2 := by linarith only [h1_inv]
          _ ≤ (η ^ 2)⁻¹ * aParam η := by gcongr
      linarith only [hxM_lt, hxStar_le, h1_inv]
    have hB₀_nn : 0 ≤ B₀ := by dsimp only [B₀]; positivity
    have hinv_eta : (η ^ 2)⁻¹ * η ^ 4 = η ^ 2 := by
      rw [show η ^ 4 = η ^ 2 * η ^ 2 by ring, ← mul_assoc,
        inv_mul_cancel₀ (sq_pos_of_pos hη0).ne', one_mul]
    calc ∫ s in (-1 / 4 : ℝ)..xM, rTerm2 η s ≤ (xM - (-1 / 4)) * B₀ := hle
      _ ≤ (2 * (η ^ 2)⁻¹) * B₀ := mul_le_mul_of_nonneg_right hlen hB₀_nn
      _ = (heatTransConstOut * kappaTransport) ^ 5 / 8 * ((η ^ 2)⁻¹ * η ^ 4) := by
          dsimp only [B₀]; ring
      _ = (heatTransConstOut * kappaTransport) ^ 5 / 8 * η ^ 2 := by rw [hinv_eta]
  linarith only [hsplit, hpart_a, hpart_b]

private lemma integral_rTerm3_le {η : ℝ} (hη0 : 0 < η) (hη_exp : η < Real.exp (-256)) :
    ∫ s in (-2 : ℝ)..(xStarParam η), rTerm3 η s ≤
      16 * negQExpConst * (rOneParam η + 1) ^ 2 / aParam η := by
  obtain ⟨hη100, hlog256, hR16⟩ := exp_neg256_bounds hη0 hη_exp
  have hR8 : 8 < rOneParam η := by linarith
  have ha := aParam_pos hη0
  let xL : ℝ := (qZeroParam η + 1 / 2 - (rOneParam η + 1)) / aParam η
  let xRight : ℝ := bParam η + (2 * aParam η)⁻¹
  have hq_xL : qLin η xL = rOneParam η + 1 := by
    rw [qLin_def]; dsimp only [xL]; field_simp; ring
  have hq_xRight : qLin η xRight = 1 / 2 := by
    rw [qLin_def]; dsimp only [xRight]; rw [bParam_def]; field_simp; ring
  have hxRight_lt : xRight < xStarParam η := bParam_add_half_inv_lt_xStarParam hη0
  have hxL_lt_xRight : xL < xRight := by
    have hdiff : aParam η * (xRight - xL) = qLin η xL - qLin η xRight := by
      rw [qLin_def, qLin_def]; ring
    nlinarith only [hq_xL, hq_xRight, hR8, ha, hdiff]
  have hneg2_lt_xL : -2 < xL := by
    have h3 : 3 * rOneParam η < qZeroParam η := three_rOneParam_lt_qZeroParam hη0 hη100
    have hxL_pos : 0 < xL := div_pos (by linarith only [h3, hR8]) ha
    linarith only [hxL_pos]
  have hi_cd := (contDiff_rTerm3 η).continuous
  have hi1 : IntervalIntegrable (rTerm3 η) volume (-2) xL := hi_cd.intervalIntegrable _ _
  have hi2 : IntervalIntegrable (rTerm3 η) volume xL xRight := hi_cd.intervalIntegrable _ _
  have hi3 : IntervalIntegrable (rTerm3 η) volume xRight (xStarParam η) :=
    hi_cd.intervalIntegrable _ _
  have hsplit : ∫ s in (-2 : ℝ)..(xStarParam η), rTerm3 η s =
      ∫ s in xL..xRight, rTerm3 η s := by
    have h1 := intervalIntegral.integral_add_adjacent_intervals (hi1.trans hi2) hi3
    have h2 := intervalIntegral.integral_add_adjacent_intervals hi1 hi2
    have hz1 : ∫ s in (-2 : ℝ)..xL, rTerm3 η s = 0 := by
      rw [intervalIntegral.integral_congr fun s hs ↦ ?_, intervalIntegral.integral_zero]
      have hs' := (Set.uIcc_of_le hneg2_lt_xL.le).subset hs
      have hqs : rOneParam η + 1 ≤ qLin η s := by
        rw [← hq_xL, qLin_def, qLin_def]; nlinarith [hs'.2]
      have hb : rBeta3 η s = 0 := by
        rw [rBeta3_def, chiCutoff_eq_one_of_one_le (by linarith), sub_self]
      rw [rTerm3_def, hb, mul_zero, zero_mul]
    have hz3 : ∫ s in xRight..(xStarParam η), rTerm3 η s = 0 := by
      rw [intervalIntegral.integral_congr fun s hs ↦ ?_, intervalIntegral.integral_zero]
      have hs' := (Set.uIcc_of_le hxRight_lt.le).subset hs
      rw [rTerm3_def, rBump_eq_zero_of_ge hη0 hs'.1, zero_mul, zero_mul]
    linarith only [h1, h2, hz1, hz3]
  let G : ℝ → ℝ := fun s ↦ -(4 * tLin η s + 16) * Real.exp (-(tLin η s) / 4)
  let G' : ℝ → ℝ := fun s ↦
    2 * aParam η * qLin η s * tLin η s ^ 2 * Real.exp (-(tLin η s) / 4)
  have hG_deriv (s : ℝ) : HasDerivAt G (G' s) s := by
    have ht := hasDerivAt_tLin η s
    have hlin : HasDerivAt (fun r ↦ -(4 * tLin η r + 16))
        (-4 * (2 * aParam η * qLin η s * tLin η s)) s :=
      ((ht.const_mul 4).add_const 16).neg.congr_deriv (by ring)
    have hexp : HasDerivAt (fun r ↦ Real.exp (-(tLin η r) / 4))
        ((-(2 * aParam η * qLin η s * tLin η s) / 4) * Real.exp (-(tLin η s) / 4)) s := by
      have hexp0 := (ht.neg.div_const 4).exp
      dsimp only [Pi.neg_apply, Pi.div_apply] at hexp0
      exact hexp0.congr_deriv (by ring)
    refine (hlin.mul hexp).congr_deriv ?_
    dsimp only [G']
    ring
  have hG'_cont : Continuous G' := by
    dsimp only [G']
    exact ((continuous_const.mul (contDiff_qLin η).continuous).mul
      ((contDiff_tLin η).continuous.pow 2)).mul
      (Real.continuous_exp.comp ((contDiff_tLin η).continuous.neg.div_const 4))
  let K3 : ℝ := negQExpConst * (rOneParam η + 1) ^ 2 / aParam η
  have hN := negQExpConst_pos
  have hK3_nn : 0 ≤ K3 := by dsimp only [K3]; positivity
  have hmaj : ∫ s in xL..xRight, rTerm3 η s ≤ K3 * (G xRight - G xL) := by
    have hKG_int : IntervalIntegrable (fun s ↦ K3 * G' s) volume xL xRight :=
      ((continuous_const (y := K3)).mul hG'_cont).intervalIntegrable xL xRight
    have hle := intervalIntegral.integral_mono_on hxL_lt_xRight.le hi2 hKG_int fun s hs ↦ ?_
    · rw [intervalIntegral.integral_const_mul,
        intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hG_deriv s)
          (hG'_cont.intervalIntegrable xL xRight)] at hle
      exact hle
    · have hq_lo : 1 / 2 ≤ qLin η s := by
        rw [← hq_xRight, qLin_def, qLin_def]; nlinarith [hs.2]
      have hq_hi : qLin η s ≤ rOneParam η + 1 := by
        rw [← hq_xL, qLin_def, qLin_def]; nlinarith [hs.1]
      have hq_sq : qLin η s ^ 2 ≤ (rOneParam η + 1) ^ 2 := by nlinarith
      have hBb : rBump η s * rBeta3 η s ≤ 1 := by
        nlinarith [rBump_nonneg η s, rBump_le_one η s, rBeta3_nonneg η s, rBeta3_le_one η s]
      have ht_nn : 0 ≤ tLin η s := (tLin_pos hη0 s).le
      have hexp_nn : 0 ≤ Real.exp (-(tLin η s) / 4) := (Real.exp_pos _).le
      rw [rTerm3_def]
      calc rBump η s * rBeta3 η s *
            (negQExpConst * qLin η s ^ 2 * tLin η s ^ 2 * Real.exp (-(tLin η s) / 4))
          ≤ 1 * (negQExpConst * (rOneParam η + 1) ^ 2 *
              tLin η s ^ 2 * Real.exp (-(tLin η s) / 4)) := by
            gcongr
        _ ≤ negQExpConst * (rOneParam η + 1) ^ 2 * (2 * qLin η s) *
              tLin η s ^ 2 * Real.exp (-(tLin η s) / 4) := by
            rw [one_mul]
            have h2q : 1 ≤ 2 * qLin η s := by linarith
            calc negQExpConst * (rOneParam η + 1) ^ 2 * tLin η s ^ 2 * Real.exp (-(tLin η s) / 4)
                = negQExpConst * (rOneParam η + 1) ^ 2 * 1 *
                    (tLin η s ^ 2 * Real.exp (-(tLin η s) / 4)) := by ring
              _ ≤ negQExpConst * (rOneParam η + 1) ^ 2 * (2 * qLin η s) *
                    (tLin η s ^ 2 * Real.exp (-(tLin η s) / 4)) := by gcongr
              _ = _ := by ring
        _ = K3 * G' s := by dsimp only [K3, G']; field_simp
  have hGR : G xRight ≤ 0 := by
    dsimp only [G]
    have ht := (tLin_pos hη0 xRight).le
    have hexp := (Real.exp_pos (-(tLin η xRight) / 4)).le
    nlinarith only [ht, hexp]
  have hGL : -G xL ≤ 16 := by
    dsimp only [G]
    have hadd := Real.add_one_le_exp (tLin η xL / 4)
    have hexp := Real.exp_pos (tLin η xL / 4)
    have hneg_mul : (4 * tLin η xL + 16) * Real.exp (-(tLin η xL) / 4) =
        16 * (tLin η xL / 4 + 1) * (Real.exp (tLin η xL / 4))⁻¹ := by
      rw [show -(tLin η xL) / 4 = -(tLin η xL / 4) by ring, Real.exp_neg]; ring
    rw [show -(-(4 * tLin η xL + 16) * Real.exp (-(tLin η xL) / 4)) =
        (4 * tLin η xL + 16) * Real.exp (-(tLin η xL) / 4) by ring, hneg_mul]
    calc 16 * (tLin η xL / 4 + 1) * (Real.exp (tLin η xL / 4))⁻¹
        ≤ 16 * Real.exp (tLin η xL / 4) * (Real.exp (tLin η xL / 4))⁻¹ := by gcongr
      _ = 16 := by field_simp
  rw [hsplit]
  calc ∫ s in xL..xRight, rTerm3 η s ≤ K3 * (G xRight - G xL) := hmaj
    _ ≤ K3 * 16 := mul_le_mul_of_nonneg_left (by linarith only [hGR, hGL]) hK3_nn
    _ = 16 * negQExpConst * (rOneParam η + 1) ^ 2 / aParam η := by dsimp only [K3]; ring

private lemma mCorr_le {η : ℝ} (hη0 : 0 < η) (hη_exp : η < Real.exp (-256))
    (hη_κ : η < kappaTransport / 8) :
    mCorr η ≤
      constMajCoeff * (Real.sqrt (8 / kappaTransport * Real.sqrt η) +
          η * Real.sqrt (η / (2 * kappaTransport)) + 2 * η) +
        Real.sqrt (8 * kappaTransport) * (8 / Real.log (1 / η)) +
        (heatTransConstOut * kappaTransport * ((rOneParam η + 1) / aParam η) +
          (heatTransConstOut * kappaTransport) ^ 5 / 8 * η ^ 2) +
        16 * negQExpConst * (rOneParam η + 1) ^ 2 / aParam η := by
  obtain ⟨hη100, _, _⟩ := exp_neg256_bounds hη0 hη_exp
  have hη1 : η < 1 / 10 := by linarith
  have hi0 : IntervalIntegrable (rTerm0 η) volume (-2) (xStarParam η) :=
    (contDiff_rTerm0 η).continuous.intervalIntegrable _ _
  have hi1 : IntervalIntegrable (rTerm1 η) volume (-2) (xStarParam η) :=
    (contDiff_rTerm1 η).continuous.intervalIntegrable _ _
  have hi2 : IntervalIntegrable (rTerm2 η) volume (-2) (xStarParam η) :=
    (contDiff_rTerm2 hη0 hη100).continuous.intervalIntegrable _ _
  have hi3 : IntervalIntegrable (rTerm3 η) volume (-2) (xStarParam η) :=
    (contDiff_rTerm3 η).continuous.intervalIntegrable _ _
  rw [mCorr_def,
    show rRaw η = fun s ↦ rTerm0 η s + rTerm1 η s + rTerm2 η s + rTerm3 η s from
      funext (rRaw_def η),
    intervalIntegral.integral_add ((hi0.add hi1).add hi2) hi3,
    intervalIntegral.integral_add (hi0.add hi1) hi2,
    intervalIntegral.integral_add hi0 hi1]
  linarith [integral_rTerm0_le hη0 hη1, integral_rTerm1_le hη0 hη_exp,
    integral_rTerm2_le hη0 hη_exp hη_κ, integral_rTerm3_le hη0 hη_exp]

private lemma tendsto_sq_rOneParam_add_one_div_aParam :
    Tendsto (fun η : ℝ ↦ (rOneParam η + 1) ^ 2 / aParam η) (𝓝[>] 0) (𝓝 0) := by
  let U : ℝ → ℝ := fun η ↦ Real.sqrt (8 / kappaTransport) *
    (4 * Real.sqrt (Real.sqrt η) + Real.sqrt η)
  have hU : Tendsto U (𝓝[>] 0) (𝓝 0) := by
    have hc : Continuous U := by
      dsimp only [U]
      exact continuous_const.mul
        ((continuous_const.mul (Real.continuous_sqrt.comp Real.continuous_sqrt)).add
          Real.continuous_sqrt)
    have h0 := (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi 0))
    have hU0 : U 0 = 0 := by simp [U]
    rwa [hU0] at h0
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hU ?_ ?_
  · filter_upwards [Ioo_mem_nhdsGT one_pos] with η hη
    exact div_nonneg (sq_nonneg _) (aParam_pos hη.1).le
  · filter_upwards [Ioo_mem_nhdsGT one_pos] with η ⟨hη0, hη1⟩
    have hκ := kappaTransport_pos
    have hR_nn : 0 ≤ rOneParam η := by rw [rOneParam_def]; exact Real.sqrt_nonneg _
    have hR_sq : rOneParam η ^ 2 = Real.log (1 / η) := by
      rw [rOneParam_def]; exact Real.sq_sqrt (Real.log_nonneg ((one_le_div hη0).mpr hη1.le))
    have hsq_le : (rOneParam η + 1) ^ 2 ≤ 2 * (Real.log (1 / η) + 1) := by
      nlinarith [sq_nonneg (rOneParam η - 1), hR_sq]
    have ha_inv : (aParam η)⁻¹ = Real.sqrt (2 / kappaTransport) * Real.sqrt η := by
      rw [aParam_def, ← Real.sqrt_inv, inv_div,
        show 2 * η / kappaTransport = (2 / kappaTransport) * η by ring,
        Real.sqrt_mul (by positivity)]
    have hlog_sqrt : Real.sqrt η * Real.log (1 / η) ≤ 4 * Real.sqrt (Real.sqrt η) := by
      let u := Real.sqrt (1 / Real.sqrt η)
      have hu_pos : 0 < u := Real.sqrt_pos.mpr (one_div_pos.mpr (Real.sqrt_pos.mpr hη0))
      have hu_sq : u ^ 2 = 1 / Real.sqrt η := Real.sq_sqrt (by positivity)
      have hlog_eq : Real.log (1 / η) = 4 * Real.log u := by
        have h1 : 1 / η = u ^ 4 := by
          rw [show u ^ 4 = (u ^ 2) ^ 2 by ring, hu_sq, div_pow, one_pow,
            Real.sq_sqrt hη0.le, one_div]
        rw [h1, Real.log_pow]; norm_num
      have hlog_le : Real.log u ≤ u := (Real.log_le_sub_one_of_pos hu_pos).trans (by linarith)
      have hsu : Real.sqrt η * u = Real.sqrt (Real.sqrt η) := by
        refine (sq_eq_sq₀ (by positivity) (Real.sqrt_nonneg _)).mp ?_
        rw [mul_pow, hu_sq, Real.sq_sqrt (Real.sqrt_nonneg _)]
        field_simp
      calc Real.sqrt η * Real.log (1 / η) = 4 * (Real.sqrt η * Real.log u) := by
            rw [hlog_eq]; ring
        _ ≤ 4 * (Real.sqrt η * u) := by
            exact mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hlog_le (Real.sqrt_nonneg _)) (by norm_num)
        _ = 4 * Real.sqrt (Real.sqrt η) := by rw [hsu]
    have h2eq : Real.sqrt (8 / kappaTransport) = 2 * Real.sqrt (2 / kappaTransport) := by
      refine (sq_eq_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp ?_
      rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
      ring
    calc (rOneParam η + 1) ^ 2 / aParam η
        ≤ 2 * (Real.log (1 / η) + 1) * (aParam η)⁻¹ := by
          rw [div_eq_mul_inv]
          exact mul_le_mul_of_nonneg_right hsq_le (inv_nonneg.mpr (aParam_pos hη0).le)
      _ = 2 * Real.sqrt (2 / kappaTransport) * (Real.sqrt η * Real.log (1 / η) + Real.sqrt η) := by
          rw [ha_inv]; ring
      _ ≤ 2 * Real.sqrt (2 / kappaTransport) * (4 * Real.sqrt (Real.sqrt η) + Real.sqrt η) :=
          mul_le_mul_of_nonneg_left (add_le_add hlog_sqrt le_rfl) (by positivity)
      _ = U η := by dsimp only [U]; rw [h2eq]

private lemma tendsto_rOneParam_add_one_div_aParam :
    Tendsto (fun η : ℝ ↦ (rOneParam η + 1) / aParam η) (𝓝[>] 0) (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    tendsto_sq_rOneParam_add_one_div_aParam ?_ ?_
  · filter_upwards [Ioo_mem_nhdsGT one_pos] with η hη
    have hR : 0 ≤ rOneParam η := by rw [rOneParam_def]; exact Real.sqrt_nonneg _
    exact div_nonneg (by linarith) (aParam_pos hη.1).le
  · filter_upwards [Ioo_mem_nhdsGT one_pos] with η hη
    have hR : 0 ≤ rOneParam η := by rw [rOneParam_def]; exact Real.sqrt_nonneg _
    have h1 : rOneParam η + 1 ≤ (rOneParam η + 1) ^ 2 := by nlinarith
    exact div_le_div_of_nonneg_right h1 (aParam_pos hη.1).le

/-- The correction mass `mCorr η` vanishes as `η → 0+`. -/
theorem tendsto_mCorr_nhdsGT_zero : Tendsto mCorr (𝓝[>] 0) (𝓝 0) := by
  have hκ := kappaTransport_pos
  let thr : ℝ := min (Real.exp (-256)) (min (1 / 100) (kappaTransport / 8))
  have hthr_pos : 0 < thr := by positivity
  let B : ℝ → ℝ := fun η ↦
    constMajCoeff * (Real.sqrt (8 / kappaTransport * Real.sqrt η) +
        η * Real.sqrt (η / (2 * kappaTransport)) + 2 * η) +
      Real.sqrt (8 * kappaTransport) * (8 / Real.log (1 / η)) +
      (heatTransConstOut * kappaTransport * ((rOneParam η + 1) / aParam η) +
        (heatTransConstOut * kappaTransport) ^ 5 / 8 * η ^ 2) +
      16 * negQExpConst * (rOneParam η + 1) ^ 2 / aParam η
  have hB0 : Tendsto (fun η : ℝ ↦ constMajCoeff * (Real.sqrt (8 / kappaTransport * Real.sqrt η) +
      η * Real.sqrt (η / (2 * kappaTransport)) + 2 * η)) (𝓝[>] 0) (𝓝 0) := by
    have hc : Continuous (fun η : ℝ ↦ constMajCoeff *
        (Real.sqrt (8 / kappaTransport * Real.sqrt η) +
          η * Real.sqrt (η / (2 * kappaTransport)) + 2 * η)) :=
      continuous_const.mul (((Real.continuous_sqrt.comp (continuous_const.mul
        Real.continuous_sqrt)).add (continuous_id.mul (Real.continuous_sqrt.comp
          (continuous_id.div_const _)))).add (continuous_const.mul continuous_id))
    have h0 := (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi 0))
    simpa only [Real.sqrt_zero, mul_zero, zero_div, add_zero] using h0
  have hB1 : Tendsto (fun η : ℝ ↦ Real.sqrt (8 * kappaTransport) * (8 / Real.log (1 / η)))
      (𝓝[>] 0) (𝓝 0) := by
    have hlog : Tendsto (fun η : ℝ ↦ Real.log (1 / η)) (𝓝[>] 0) atTop := by
      have h := Real.tendsto_log_atTop.comp tendsto_inv_nhdsGT_zero
      simpa only [Function.comp_def, ← one_div] using h
    have hdiv := (tendsto_const_nhds (x := (8 : ℝ))).div_atTop hlog
    simpa only [mul_zero] using hdiv.const_mul (Real.sqrt (8 * kappaTransport))
  have hB2 : Tendsto (fun η : ℝ ↦ heatTransConstOut * kappaTransport *
      ((rOneParam η + 1) / aParam η) + (heatTransConstOut * kappaTransport) ^ 5 / 8 * η ^ 2)
      (𝓝[>] 0) (𝓝 0) := by
    have h1 := tendsto_rOneParam_add_one_div_aParam.const_mul (heatTransConstOut * kappaTransport)
    have h2 : Tendsto (fun η : ℝ ↦ (heatTransConstOut * kappaTransport) ^ 5 / 8 * η ^ 2)
        (𝓝[>] 0) (𝓝 0) := by
      have hc : Continuous (fun η : ℝ ↦ (heatTransConstOut * kappaTransport) ^ 5 / 8 * η ^ 2) :=
        continuous_const.mul (continuous_pow 2)
      have h0 := (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left
        (nhdsWithin_le_nhds (s := Set.Ioi 0))
      simpa only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero] using h0
    simpa only [mul_zero, add_zero] using h1.add h2
  have hB3 : Tendsto (fun η : ℝ ↦ 16 * negQExpConst * (rOneParam η + 1) ^ 2 / aParam η)
      (𝓝[>] 0) (𝓝 0) := by
    have h := tendsto_sq_rOneParam_add_one_div_aParam.const_mul (16 * negQExpConst)
    simp only [mul_zero] at h
    simpa only [mul_div_assoc] using h
  have hB : Tendsto B (𝓝[>] 0) (𝓝 0) := by
    simpa only [B, add_zero] using ((hB0.add hB1).add hB2).add hB3
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hB ?_ ?_
  · filter_upwards [Ioo_mem_nhdsGT hthr_pos] with η hη
    have hη_100 : η < 1 / 100 :=
      lt_of_lt_of_le hη.2 (le_trans (min_le_right _ _) (min_le_left _ _))
    exact mCorr_nonneg hη.1 (by linarith)
  · filter_upwards [Ioo_mem_nhdsGT hthr_pos] with η hη
    have hη_exp : η < Real.exp (-256) := lt_of_lt_of_le hη.2 (min_le_left _ _)
    have hη_κ : η < kappaTransport / 8 :=
      lt_of_lt_of_le hη.2 (le_trans (min_le_right _ _) (min_le_right _ _))
    exact mCorr_le hη.1 hη_exp hη_κ

end Papers.arxiv_2608_21053

end
