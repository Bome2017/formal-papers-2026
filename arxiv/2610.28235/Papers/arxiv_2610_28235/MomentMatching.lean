module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hedvig Borgen Reiersrud, Clara Bertinelli
   Salucci, Riccardo De Bin, Alessandra Rosalba Brazzale, "Likelihood-Based Confidence Curves
   for Bounded Parameters", arXiv:2610.28235 (v1), https://arxiv.org/abs/2610.28235v1. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.GaussianTail.MillsRatio
public import Mathlib.Basic.Real.Basic
public import Mathlib.Probability.CDF
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Moments.Variance
public import Papers.arxiv_2610_28235.BivariateModel
public import Papers.arxiv_2610_28235.BivariateTwoBoundedBranches
public import Papers.arxiv_2610_28235.ScalarBounded
public import TauCeti.Probability.Distributions.ChiSquared.Basic
public import TauCeti.Probability.Distributions.TruncatedNormal.Basic

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.Analysis.Normed.Module.Normalize
import TauCeti.Analysis.Normed.Module.Normalize.Measurable
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Cdf
import TauCeti.Probability.Cdf
import TauCeti.Probability.Distributions.Chi.Basic
import TauCeti.Probability.Distributions.ChiSquared.Continuity
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Basic
import TauCeti.Probability.Distributions.Gaussian.Cdf
import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Probability.Distributions.Gaussian.PolynomialMemLp
import TauCeti.Probability.Distributions.TruncatedNormal.Moments
import TauCeti.Probability.Distributions.Uniform.Sphere.Basic

/-!
# Chi-Bar-Square Moment-Matching Approximations (Section 4)

Formalization of Section 4 (`Chi-bar-square approximation`, Sections
4.1–4.3, Table 2 `tab:branches-moments`, Eqs. `eq:chibar-approx`, `eq:blockA`, `eq:blockB`,
`eq:approx-twobounded`) of Reiersrud–Bertinelli Salucci–De Bin–Brazzale (*Likelihood-Based
Confidence Curves for Bounded Parameters*, `arXiv:2610.28235v1`), under standard Lean axioms.
-/

public section

noncomputable section

namespace Papers.arxiv_2610_28235

open MeasureTheory ProbabilityTheory TauCeti.Probability Set Filter
open scoped ENNReal NNReal Topology

/-! ### 1. General Shifted-and-Scaled Chi-Square Moment Matching (Section 4.1) -/

/-- Scale parameter `c = v / (2 * (m - s))` matching `s + c * Y` (`Y ~ χ²_ν`). -/
def mmScale (m v s : ℝ) : ℝ := v / (2 * (m - s))
theorem mmScale_def : mmScale = fun m v s : ℝ ↦ v / (2 * (m - s)) := by rfl
@[simp] theorem mmScale_apply (m v s : ℝ) : mmScale m v s = v / (2 * (m - s)) := by rfl

/-- Degrees-of-freedom parameter `ν = 2 * (m - s) ^ 2 / v` matching `s + c * Y` (`Y ~ χ²_ν`). -/
def mmDof (m v s : ℝ) : ℝ := 2 * (m - s) ^ 2 / v
theorem mmDof_def : mmDof = fun m v s : ℝ ↦ 2 * (m - s) ^ 2 / v := by rfl
@[simp] theorem mmDof_apply (m v s : ℝ) : mmDof m v s = 2 * (m - s) ^ 2 / v := by rfl

/-- Single-branch weighted shifted-and-scaled chi-square CDF contribution
`w * 1{t ≥ s} * F_{χ²_ν}((t - s) / c)`. -/
def mmShiftedChiSqCDF (w m v s t : ℝ) : ℝ :=
  w * if s ≤ t then cdf (chiSquaredMeasure (mmDof m v s)) ((t - s) / mmScale m v s) else 0
theorem mmShiftedChiSqCDF_def : mmShiftedChiSqCDF = fun w m v s t : ℝ ↦
    w * if s ≤ t then cdf (chiSquaredMeasure (mmDof m v s)) ((t - s) / mmScale m v s) else 0 := by
  rfl
@[simp] theorem mmShiftedChiSqCDF_apply (w m v s t : ℝ) : mmShiftedChiSqCDF w m v s t =
    w * if s ≤ t then cdf (chiSquaredMeasure (mmDof m v s)) ((t - s) / mmScale m v s) else 0 := by
  rfl

theorem mmShiftedChiSqCDF_of_le {w m v s t : ℝ} (hst : s ≤ t) :
    mmShiftedChiSqCDF w m v s t =
      w * cdf (chiSquaredMeasure (mmDof m v s)) ((t - s) / mmScale m v s) := by simp [hst]
theorem mmShiftedChiSqCDF_of_lt {w m v s t : ℝ} (hts : t < s) :
    mmShiftedChiSqCDF w m v s t = 0 := by simp [not_le.mpr hts]

theorem mmScale_pos {m v s : ℝ} (hsm : s < m) (hv : 0 < v) : 0 < mmScale m v s := by
  rw [mmScale_apply]; have : 0 < m - s := sub_pos.mpr hsm; positivity
theorem mmDof_pos {m v s : ℝ} (hsm : s < m) (hv : 0 < v) : 0 < mmDof m v s := by
  rw [mmDof_apply]; have : 0 < m - s := sub_pos.mpr hsm; positivity

theorem mmScale_mul_mmDof_add_shift {m v s : ℝ} (hsm : s < m) (hv : 0 < v) :
    s + mmScale m v s * mmDof m v s = m := by
  have hms : m - s ≠ 0 := (sub_pos.mpr hsm).ne'
  rw [mmScale_apply, mmDof_apply]; field_simp [hv.ne', hms]; ring

theorem mmScale_sq_mul_two_mmDof {m v s : ℝ} (hsm : s < m) (hv : 0 < v) :
    mmScale m v s ^ 2 * (2 * mmDof m v s) = v := by
  have hms : m - s ≠ 0 := (sub_pos.mpr hsm).ne'
  rw [mmScale_apply, mmDof_apply]; field_simp [hv.ne', hms]

theorem integral_mmShiftedChiSq {m v s : ℝ} (hsm : s < m) (hv : 0 < v) :
    ∫ x, (s + mmScale m v s * x) ∂chiSquaredMeasure (mmDof m v s) = m := by
  have hν_pos := mmDof_pos hsm hv
  have := isProbabilityMeasure_chiSquaredMeasure hν_pos.le
  have hint : Integrable (fun x : ℝ ↦ x) (chiSquaredMeasure (mmDof m v s)) := by
    rw [chiSquaredMeasure_eq_gammaMeasure hν_pos]
    simpa only [Real.rpow_one] using
      (integrable_rpow_gammaMeasure_iff (by positivity : 0 < mmDof m v s / 2)
        (by positivity : (0 : ℝ) < 1 / 2) 1).mpr (by linarith)
  rw [integral_add (integrable_const s) (hint.const_mul _), integral_const, integral_const_mul,
    integral_id_chiSquaredMeasure hν_pos.le, probReal_univ, smul_eq_mul, one_mul]
  exact mmScale_mul_mmDof_add_shift hsm hv

theorem variance_mmShiftedChiSq {m v s : ℝ} (hsm : s < m) (hv : 0 < v) :
    variance (fun x ↦ s + mmScale m v s * x) (chiSquaredMeasure (mmDof m v s)) = v := by
  have hν := (mmDof_pos hsm hv).le
  have := isProbabilityMeasure_chiSquaredMeasure hν
  rw [variance_const_add (by fun_prop) s, variance_const_mul]
  change mmScale m v s ^ 2 * variance id (chiSquaredMeasure (mmDof m v s)) = v
  rw [variance_id_chiSquaredMeasure hν]; linear_combination mmScale_sq_mul_two_mmDof hsm hv

theorem cdf_chiSquaredMeasure_two_of_nonpos {t : ℝ} (ht : t ≤ 0) :
    cdf (chiSquaredMeasure 2) t = 0 := by
  rw [TauCeti.Probability.cdf_chiSquaredMeasure_eq (by norm_num : (0 : ℝ) < 2),
    TauCeti.regularizedGamma_eq_zero_of_nonpos_right _ (by linarith)]

private lemma tendsto_cdf_chiSquaredMeasure_two {ν x : ℕ → ℝ} (hν_pos : ∀ n, 0 < ν n)
    (hν : Tendsto ν atTop (nhds 2)) {t : ℝ} (hx : Tendsto x atTop (nhds t)) :
    Tendsto (fun n ↦ cdf (chiSquaredMeasure (ν n)) (x n)) atTop
      (nhds (cdf (chiSquaredMeasure 2) t)) := by
  have := isProbabilityMeasure_chiSquaredMeasure (by norm_num : (0 : ℝ) ≤ 2)
  have := nullSingletonClass_chiSquaredMeasure zero_lt_two
  have hcont2 : Continuous (cdf (chiSquaredMeasure 2)) := Measure.continuous_cdf_of_noAtoms _
  let ν' : ℕ → ℝ≥0 := fun n ↦ ⟨ν n, (hν_pos n).le⟩
  have hweak := (TauCeti.Probability.continuous_chiSquaredMeasure.tendsto (2 : ℝ≥0)).comp
    (NNReal.tendsto_coe.mp hν : Tendsto ν' atTop (nhds 2))
  rw [Metric.tendsto_nhds]; intro ε hε
  obtain ⟨δ, hδpos, hδ⟩ := Metric.continuousAt_iff.mp (hcont2.continuousAt (x := t)) (ε / 2)
    (half_pos hε)
  have hlow := (ProbabilityMeasure.tendsto_cdf_of_tendsto_of_continuousAt hweak
    (hcont2.continuousAt (x := t - δ / 2))).eventually (Metric.ball_mem_nhds _ (half_pos hε))
  have hhigh := (ProbabilityMeasure.tendsto_cdf_of_tendsto_of_continuousAt hweak
    (hcont2.continuousAt (x := t + δ / 2))).eventually (Metric.ball_mem_nhds _ (half_pos hε))
  filter_upwards [hlow, hhigh, hx.eventually (Metric.ball_mem_nhds t (half_pos hδpos))] with
    n hln hhn hxn
  change dist (cdf (chiSquaredMeasure (ν n)) (t - δ / 2))
    (cdf (chiSquaredMeasure 2) (t - δ / 2)) < ε / 2 at hln
  change dist (cdf (chiSquaredMeasure (ν n)) (t + δ / 2))
    (cdf (chiSquaredMeasure 2) (t + δ / 2)) < ε / 2 at hhn
  have hd1 := hδ (x := t - δ / 2) (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [
    (abs_lt.mp (Real.dist_eq _ _ ▸ hxn)).1, (abs_lt.mp (Real.dist_eq _ _ ▸ hxn)).2])
  have hd2 := hδ (x := t + δ / 2) (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [
    (abs_lt.mp (Real.dist_eq _ _ ▸ hxn)).1, (abs_lt.mp (Real.dist_eq _ _ ▸ hxn)).2])
  rw [Real.dist_eq, abs_lt] at hln hhn hxn hd1 hd2
  have hle1 := monotone_cdf (chiSquaredMeasure (ν n)) (by linarith : t - δ / 2 ≤ x n)
  have hle2 := monotone_cdf (chiSquaredMeasure (ν n)) (by linarith : x n ≤ t + δ / 2)
  rw [Real.dist_eq, abs_lt]; exact ⟨by linarith, by linarith⟩

/-! ### 2. Inverse Mills Ratios and Truncated Normal Building Blocks `A(a)` and `B(δ)` -/

/-- Upper-tail inverse Mills ratio `λ_+(a) = φ(a) / Φ(a)`. -/
def lambdaPlus (a : ℝ) : ℝ := gaussianPDFReal 0 1 a / cdf (gaussianReal 0 1) a
theorem lambdaPlus_def :
    lambdaPlus = fun a : ℝ ↦ gaussianPDFReal 0 1 a / cdf (gaussianReal 0 1) a := by rfl
@[simp] theorem lambdaPlus_apply (a : ℝ) :
    lambdaPlus a = gaussianPDFReal 0 1 a / cdf (gaussianReal 0 1) a := by rfl

/-- Lower-tail inverse Mills ratio `λ_-(δ) = φ(δ) / Φ(-δ)`. -/
def lambdaMinus (δ : ℝ) : ℝ := gaussianPDFReal 0 1 δ / cdf (gaussianReal 0 1) (-δ)
theorem lambdaMinus_def :
    lambdaMinus = fun δ : ℝ ↦ gaussianPDFReal 0 1 δ / cdf (gaussianReal 0 1) (-δ) := by rfl
@[simp] theorem lambdaMinus_apply (δ : ℝ) :
    lambdaMinus δ = gaussianPDFReal 0 1 δ / cdf (gaussianReal 0 1) (-δ) := by rfl

theorem lambdaPlus_pos (a : ℝ) : 0 < lambdaPlus a :=
  div_pos (gaussianPDFReal_pos 0 1 a one_ne_zero) (cdf_gaussianReal_pos 0 one_ne_zero a)
theorem lambdaMinus_pos (δ : ℝ) : 0 < lambdaMinus δ :=
  div_pos (gaussianPDFReal_pos 0 1 δ one_ne_zero) (cdf_gaussianReal_pos 0 one_ne_zero (-δ))

/-- Bridge `λ_+(a) = (R(-a))⁻¹` to `ProbabilityTheory.millsRatio`. -/
theorem lambdaPlus_eq_inv_millsRatio (a : ℝ) : lambdaPlus a = (millsRatio (-a))⁻¹ := by
  rw [lambdaPlus_apply, millsRatio_def, inv_div, gaussianQ_eq_cdf_neg, neg_neg,
    gaussianPDFReal_zero_neg]

/-- Bridge `λ_-(δ) = (R(δ))⁻¹` to `ProbabilityTheory.millsRatio`. -/
theorem lambdaMinus_eq_inv_millsRatio (δ : ℝ) : lambdaMinus δ = (millsRatio δ)⁻¹ := by
  rw [lambdaMinus_apply, millsRatio_def, inv_div, gaussianQ_eq_cdf_neg]

theorem lambdaPlus_zero : lambdaPlus 0 = Real.sqrt (2 / Real.pi) := by
  rw [lambdaPlus_eq_inv_millsRatio, neg_zero, millsRatio_zero, ← Real.sqrt_inv, inv_div]
theorem lambdaMinus_zero : lambdaMinus 0 = Real.sqrt (2 / Real.pi) := by
  rw [lambdaMinus_eq_inv_millsRatio, millsRatio_zero, ← Real.sqrt_inv, inv_div]

/-- Mean `m_A(a) = 1 - a λ_+(a)` of `A(a) = Z^2 | Z > -a` (`eq:blockA`). -/
def meanBlockA (a : ℝ) : ℝ := 1 - a * lambdaPlus a
theorem meanBlockA_def : meanBlockA = fun a : ℝ ↦ 1 - a * lambdaPlus a := by rfl
@[simp] theorem meanBlockA_apply (a : ℝ) : meanBlockA a = 1 - a * lambdaPlus a := by rfl

/-- Variance `v_A(a) = 3 - (a^3 + 3 a) λ_+(a) - (1 - a λ_+(a))^2` of `A(a)` (`eq:blockA`). -/
def varBlockA (a : ℝ) : ℝ := 3 - (a ^ 3 + 3 * a) * lambdaPlus a - (1 - a * lambdaPlus a) ^ 2
theorem varBlockA_def : varBlockA = fun a : ℝ ↦
    3 - (a ^ 3 + 3 * a) * lambdaPlus a - (1 - a * lambdaPlus a) ^ 2 := by rfl
@[simp] theorem varBlockA_apply (a : ℝ) :
    varBlockA a = 3 - (a ^ 3 + 3 * a) * lambdaPlus a - (1 - a * lambdaPlus a) ^ 2 := by rfl

/-- Mean `m_B(δ) = -δ^2 + 2 δ λ_-(δ)` of `B(δ) = -δ^2 - 2 δ Z | Z ≤ -δ` (`eq:blockB`). -/
def meanBlockB (δ : ℝ) : ℝ := -δ ^ 2 + 2 * δ * lambdaMinus δ
theorem meanBlockB_def : meanBlockB = fun δ : ℝ ↦ -δ ^ 2 + 2 * δ * lambdaMinus δ := by rfl
@[simp] theorem meanBlockB_apply (δ : ℝ) :
    meanBlockB δ = -δ ^ 2 + 2 * δ * lambdaMinus δ := by rfl

/-- Variance `v_B(δ) = 4 δ^2 (1 + δ λ_-(δ) - λ_-(δ)^2)` of `B(δ)` (`eq:blockB`). -/
def varBlockB (δ : ℝ) : ℝ := 4 * δ ^ 2 * (1 + δ * lambdaMinus δ - lambdaMinus δ ^ 2)
theorem varBlockB_def : varBlockB = fun δ : ℝ ↦
    4 * δ ^ 2 * (1 + δ * lambdaMinus δ - lambdaMinus δ ^ 2) := by rfl
@[simp] theorem varBlockB_apply (δ : ℝ) :
    varBlockB δ = 4 * δ ^ 2 * (1 + δ * lambdaMinus δ - lambdaMinus δ ^ 2) := by rfl

theorem meanBlockA_zero : meanBlockA 0 = 1 := by simp
theorem varBlockA_zero : varBlockA 0 = 2 := by simp; norm_num
theorem meanBlockB_zero : meanBlockB 0 = 0 := by simp
theorem varBlockB_zero : varBlockB 0 = 0 := by simp

/-- Strict positivity `0 < meanBlockA a` for all `a ∈ ℝ`. -/
theorem meanBlockA_pos (a : ℝ) : 0 < meanBlockA a := by
  rw [meanBlockA_apply]
  rcases le_or_gt a 0 with ha | ha
  · linarith [mul_nonpos_of_nonpos_of_nonneg ha (lambdaPlus_pos a).le]
  · have hPhi : (1 / 2 : ℝ) < cdf (gaussianReal 0 1) a := by
      rw [← cdf_gaussianReal_self 0 one_ne_zero]; exact strictMono_cdf_gaussianReal 0 one_ne_zero ha
    have hinv_exp : a * Real.exp (-(a ^ 2 / 2)) < 1 := by
      have h1 := Real.add_one_le_exp (a ^ 2 / 2)
      rw [Real.exp_neg, ← div_eq_mul_inv, div_lt_one (Real.exp_pos _)]
      nlinarith [sq_nonneg (a - 1)]
    have hinv_sqrt : (Real.sqrt (2 * Real.pi))⁻¹ < 1 / 2 :=
      (inv_lt_comm₀ (Real.sqrt_pos.mpr (by positivity)) (by norm_num)).mpr
        (by rw [show ((1 / 2 : ℝ))⁻¹ = 2 by norm_num, Real.lt_sqrt zero_le_two]
            linarith [Real.pi_gt_three])
    have hprod : a * gaussianPDFReal 0 1 a < 1 / 2 := by
      rw [TauCeti.Probability.gaussianPDFReal_zero_one, ← mul_assoc, mul_comm a, mul_assoc]
      exact (mul_lt_mul' hinv_sqrt.le hinv_exp (by positivity) (by norm_num)).trans_eq (mul_one _)
    have hlt : a * lambdaPlus a < 1 := by
      rw [lambdaPlus_apply, ← mul_div_assoc, div_lt_iff₀ (cdf_gaussianReal_pos 0 one_ne_zero a)]
      linarith
    linarith

/-- Strict lower bound `δ^2 < meanBlockB δ` for `δ > 0`, deduced from Gordon's inequality. -/
theorem sq_lt_meanBlockB {δ : ℝ} (hδ : 0 < δ) : δ ^ 2 < meanBlockB δ := by
  rw [meanBlockB_apply, lambdaMinus_eq_inv_millsRatio]
  have hlt : δ < (millsRatio δ)⁻¹ := (lt_inv_comm₀ (millsRatio_pos δ) hδ).mp (millsRatio_lt_inv hδ)
  nlinarith

theorem meanBlockB_pos {δ : ℝ} (hδ : 0 < δ) : 0 < meanBlockB δ :=
  lt_trans (sq_pos_of_pos hδ) (sq_lt_meanBlockB hδ)

/-- Strict positivity `0 < varBlockB δ` for `δ ≠ 0`, deduced from Sampford's strict inequality. -/
theorem varBlockB_pos {δ : ℝ} (hδ : δ ≠ 0) : 0 < varBlockB δ := by
  rw [varBlockB_apply, lambdaMinus_apply, ← gaussianQ_eq_cdf_neg]
  have hQ := gaussianQ_pos δ
  have hid : 1 + δ * (gaussianPDFReal 0 1 δ / gaussianQ δ) -
      (gaussianPDFReal 0 1 δ / gaussianQ δ) ^ 2 =
      (gaussianQ δ ^ 2 + gaussianQ δ * gaussianPDFReal 0 1 δ * δ -
        gaussianPDFReal 0 1 δ ^ 2) / gaussianQ δ ^ 2 := by field_simp [hQ.ne']
  rw [hid]
  exact mul_pos (mul_pos (by norm_num) (sq_pos_of_ne_zero hδ))
    (div_pos (sampford_strict_inequality δ) (sq_pos_of_pos hQ))

theorem varBlockB_nonneg (δ : ℝ) : 0 ≤ varBlockB δ := by
  rcases eq_or_ne δ 0 with rfl | hne
  · simp
  · exact (varBlockB_pos hne).le

private lemma tendsto_pow_three_mul_gaussianPDFReal_atTop :
    Tendsto (fun a : ℝ ↦ a ^ 3 * gaussianPDFReal 0 1 a) atTop (nhds 0) := by
  refine squeeze_zero_norm' ?_
    (tendsto_const_nhds.div_atTop tendsto_id :
      Tendsto (fun a : ℝ ↦ (Real.sqrt (2 * Real.pi))⁻¹ * 8 / a) atTop (nhds 0))
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with a ha
  rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (gaussianPDFReal_nonneg 0 1 a)),
    TauCeti.Probability.gaussianPDFReal_zero_one, Real.exp_neg]
  have hexp : a ^ 4 / 8 ≤ Real.exp (a ^ 2 / 2) := by
    have hs := Real.sum_le_exp_of_nonneg (by positivity : 0 ≤ a ^ 2 / 2) 3
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at hs
    norm_num at hs; linarith [show (a ^ 2 / 2) ^ 2 / 2 = a ^ 4 / 8 by ring, sq_nonneg a]
  have h1 : a ^ 3 * (Real.exp (a ^ 2 / 2))⁻¹ ≤ 8 / a := by
    rw [← div_eq_mul_inv, div_le_div_iff₀ (Real.exp_pos _) ha]; nlinarith
  calc a ^ 3 * ((Real.sqrt (2 * Real.pi))⁻¹ * (Real.exp (a ^ 2 / 2))⁻¹)
    _ ≤ (Real.sqrt (2 * Real.pi))⁻¹ * (8 / a) := by
        rw [← mul_assoc, mul_comm (a ^ 3), mul_assoc]
        exact mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = (Real.sqrt (2 * Real.pi))⁻¹ * 8 / a := by ring

/-- Deep-interior limit `m_A(a) → 1` as `a → ∞`. -/
theorem tendsto_meanBlockA_atTop : Tendsto meanBlockA atTop (nhds 1) := by
  have hmul : Tendsto (fun a : ℝ ↦ a * gaussianPDFReal 0 1 a) atTop (nhds 0) :=
    TauCeti.Probability.tendsto_mul_gaussianPDFReal_zero_one_cocompact.comp atTop_le_cocompact
  have hquot : Tendsto (fun a : ℝ ↦ a * lambdaPlus a) atTop (nhds 0) := by
    have h := hmul.div (tendsto_cdf_atTop (gaussianReal 0 1)) one_ne_zero
    rw [zero_div] at h
    exact h.congr fun a ↦ by simp only [Pi.div_apply, lambdaPlus_apply, mul_div_assoc]
  have hlim := (tendsto_const_nhds (x := (1 : ℝ))).sub hquot
  rw [sub_zero] at hlim; exact hlim

/-- Deep-interior limit `v_A(a) → 2` as `a → ∞`. -/
theorem tendsto_varBlockA_atTop : Tendsto varBlockA atTop (nhds 2) := by
  have hmul1 : Tendsto (fun a : ℝ ↦ a * gaussianPDFReal 0 1 a) atTop (nhds 0) :=
    TauCeti.Probability.tendsto_mul_gaussianPDFReal_zero_one_cocompact.comp atTop_le_cocompact
  have hpoly : Tendsto (fun a : ℝ ↦ (a ^ 3 + 3 * a) * gaussianPDFReal 0 1 a) atTop (nhds 0) := by
    have hsum := tendsto_pow_three_mul_gaussianPDFReal_atTop.add (hmul1.const_mul 3)
    rw [mul_zero, add_zero] at hsum; exact hsum.congr fun a ↦ by ring
  have hquot : Tendsto (fun a : ℝ ↦ (a ^ 3 + 3 * a) * lambdaPlus a) atTop (nhds 0) := by
    have h := hpoly.div (tendsto_cdf_atTop (gaussianReal 0 1)) one_ne_zero
    rw [zero_div] at h
    exact h.congr fun a ↦ by simp only [Pi.div_apply, lambdaPlus_apply, mul_div_assoc]
  have hsq : Tendsto (fun a : ℝ ↦ (1 - a * lambdaPlus a) ^ 2) atTop (nhds 1) := by
    simpa [meanBlockA_apply] using tendsto_meanBlockA_atTop.pow 2
  have hlim := ((tendsto_const_nhds (x := (3 : ℝ))).sub hquot).sub hsq
  norm_num at hlim; exact hlim

private lemma integrableOn_pow_mul_gaussianPDFReal (n : ℕ) (s : Set ℝ) :
    IntegrableOn (fun z : ℝ ↦ z ^ n * gaussianPDFReal 0 1 z) s :=
  (((TauCeti.Probability.integrable_gaussianReal_iff_integrable_gaussianPDFReal_smul
    one_ne_zero).mp (TauCeti.integrable_pow_gaussianReal 0 1 n)).congr
    (Filter.Eventually.of_forall fun _ ↦ mul_comm _ _)).integrableOn

private lemma setIntegral_Ioi_gaussianPDFReal_ibp {P : ℝ → ℝ} {k : ℕ} {c : ℝ}
    (hderiv : ∀ z : ℝ, HasDerivAt (fun x : ℝ ↦ -P x * gaussianPDFReal 0 1 x)
      ((z ^ k - c) * gaussianPDFReal 0 1 z) z)
    (htend : Tendsto (fun x : ℝ ↦ -P x * gaussianPDFReal 0 1 x) atTop (nhds 0))
    (hodd : ∀ a : ℝ, P (-a) = -P a) (a : ℝ) :
    ∫ z in Set.Ioi (-a), z ^ k * gaussianPDFReal 0 1 z =
      c * cdf (gaussianReal 0 1) a - P a * gaussianPDFReal 0 1 a := by
  have hint_diff : IntegrableOn (fun z : ℝ ↦ (z ^ k - c) * gaussianPDFReal 0 1 z) (Set.Ioi (-a)) :=
    ((integrableOn_pow_mul_gaussianPDFReal k _).sub
      ((integrable_gaussianPDFReal 0 1).const_mul c).integrableOn).congr_fun
        (fun z _ ↦ by dsimp only [Pi.sub_apply]; ring) measurableSet_Ioi
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' (fun z _ ↦ hderiv z) hint_diff htend
  have h1 : ∫ z in Set.Ioi (-a), gaussianPDFReal 0 1 z = cdf (gaussianReal 0 1) a := by
    rw [TauCeti.Probability.integral_Ioi_gaussianPDFReal_eq_cdf 0 one_ne_zero (-a)]
    simp only [zero_sub, neg_neg, NNReal.coe_one, Real.sqrt_one, div_one]
  have hsplit : (∫ z in Set.Ioi (-a), (z ^ k - c) * gaussianPDFReal 0 1 z) =
      (∫ z in Set.Ioi (-a), z ^ k * gaussianPDFReal 0 1 z) -
        c * ∫ z in Set.Ioi (-a), gaussianPDFReal 0 1 z := by
    rw [← integral_const_mul, ← integral_sub (integrableOn_pow_mul_gaussianPDFReal k _)
      ((integrable_gaussianPDFReal 0 1).const_mul c).integrableOn]
    exact setIntegral_congr_fun measurableSet_Ioi fun z _ ↦ by ring
  rw [hsplit, h1, hodd, gaussianPDFReal_zero_neg] at hftc; linarith

private lemma setIntegral_sq_gaussianPDFReal_Ioi (a : ℝ) :
    ∫ z in Set.Ioi (-a), z ^ 2 * gaussianPDFReal 0 1 z =
      cdf (gaussianReal 0 1) a - a * gaussianPDFReal 0 1 a := by
  simpa using setIntegral_Ioi_gaussianPDFReal_ibp (P := fun x ↦ x) (k := 2) (c := 1)
    (fun z ↦ by
      have hφ := TauCeti.Probability.hasDerivAt_gaussianPDFReal 0 1 z
      simp only [sub_zero, NNReal.coe_one, div_one] at hφ
      exact ((hasDerivAt_neg z).fun_mul hφ).congr_deriv (by ring))
    (by
      have h0 := (TauCeti.Probability.tendsto_mul_gaussianPDFReal_zero_one_cocompact.comp
        atTop_le_cocompact).neg
      rw [neg_zero] at h0; exact h0.congr fun _ ↦ by dsimp only [Function.comp_apply]; ring)
    (fun _ ↦ rfl) a

private lemma setIntegral_pow_four_gaussianPDFReal_Ioi (a : ℝ) :
    ∫ z in Set.Ioi (-a), z ^ 4 * gaussianPDFReal 0 1 z =
      3 * cdf (gaussianReal 0 1) a - (a ^ 3 + 3 * a) * gaussianPDFReal 0 1 a :=
  setIntegral_Ioi_gaussianPDFReal_ibp (P := fun x ↦ x ^ 3 + 3 * x) (k := 4) (c := 3)
    (fun z ↦ by
      have hφ := TauCeti.Probability.hasDerivAt_gaussianPDFReal 0 1 z
      simp only [sub_zero, NNReal.coe_one, div_one] at hφ
      have hp : HasDerivAt (fun x : ℝ ↦ -(x ^ 3 + 3 * x)) (-(3 * z ^ 2 + 3)) z :=
        (((hasDerivAt_pow 3 z).add ((hasDerivAt_id' z).const_mul 3)).neg).congr_deriv (by ring)
      exact (hp.fun_mul hφ).congr_deriv (by ring))
    (by
      have h1 := TauCeti.Probability.tendsto_mul_gaussianPDFReal_zero_one_cocompact.comp
        atTop_le_cocompact
      have hsum := (tendsto_pow_three_mul_gaussianPDFReal_atTop.add (h1.const_mul 3)).neg
      rw [mul_zero, add_zero, neg_zero] at hsum
      exact hsum.congr fun _ ↦ by dsimp only [Function.comp_apply]; ring)
    (fun x ↦ by ring) a

private lemma integral_truncatedNormalMeasure_Ioi_eq (a : ℝ) (g : ℝ → ℝ) :
    ∫ z, g z ∂truncatedNormalMeasure 0 1 (Set.Ioi (-a)) =
      (cdf (gaussianReal 0 1) a)⁻¹ * ∫ z in Set.Ioi (-a), g z * gaussianPDFReal 0 1 z := by
  have hset : (∫ z in Set.Ioi (-a), g z ∂gaussianReal 0 1) =
      ∫ z, (Set.Ioi (-a)).indicator g z ∂gaussianReal 0 1 :=
    (integral_indicator measurableSet_Ioi).symm
  rw [truncatedNormalMeasure_def, ProbabilityTheory.cond, integral_smul_measure, ENNReal.toReal_inv,
    ← measureReal_def, TauCeti.Probability.measureReal_Ioi_gaussianReal_eq_cdf 0 one_ne_zero (-a),
    hset, integral_gaussianReal_eq_integral_smul one_ne_zero]
  simp only [zero_sub, neg_neg, NNReal.coe_one, Real.sqrt_one, div_one, smul_eq_mul]
  congr 1; rw [← integral_indicator measurableSet_Ioi]
  exact integral_congr_ae (Filter.Eventually.of_forall fun z ↦ by
    by_cases hz : z ∈ Set.Ioi (-a) <;> simp [hz, mul_comm])

/-- Exact conditional second moment `E[Z^2 | Z > -a] = 1 - a λ_+(a) = m_A(a)`. -/
theorem integral_sq_truncatedNormalMeasure_Ioi (a : ℝ) :
    ∫ z, z ^ 2 ∂truncatedNormalMeasure 0 1 (Set.Ioi (-a)) = meanBlockA a := by
  have hΦ : cdf (gaussianReal 0 1) a ≠ 0 := (cdf_gaussianReal_pos 0 one_ne_zero a).ne'
  rw [integral_truncatedNormalMeasure_Ioi_eq, setIntegral_sq_gaussianPDFReal_Ioi,
    meanBlockA_apply, lambdaPlus_apply]; field_simp [hΦ]

/-- Exact conditional fourth moment `E[Z^4 | Z > -a] = 3 - (a^3 + 3 a) λ_+(a)`. -/
theorem integral_pow_four_truncatedNormalMeasure_Ioi (a : ℝ) :
    ∫ z, z ^ 4 ∂truncatedNormalMeasure 0 1 (Set.Ioi (-a)) =
      3 - (a ^ 3 + 3 * a) * lambdaPlus a := by
  have hΦ : cdf (gaussianReal 0 1) a ≠ 0 := (cdf_gaussianReal_pos 0 one_ne_zero a).ne'
  rw [integral_truncatedNormalMeasure_Ioi_eq, setIntegral_pow_four_gaussianPDFReal_Ioi,
    lambdaPlus_apply]; field_simp [hΦ]

private lemma memLp_sq_truncatedNormalMeasure_Ioi (a : ℝ) :
    MemLp (fun z : ℝ ↦ z ^ 2) 2 (truncatedNormalMeasure 0 1 (Set.Ioi (-a))) := by
  have hne : gaussianReal 0 1 (Set.Ioi (-a)) ≠ 0 := by
    rw [← EReal.preimage_coe_Ioo_top]
    exact (gaussianReal_preimage_Ioo_pos 0 one_ne_zero (EReal.coe_lt_top (-a))).ne'
  have hint4 : Integrable (fun z : ℝ ↦ z ^ 4) (truncatedNormalMeasure 0 1 (Set.Ioi (-a))) := by
    rw [truncatedNormalMeasure_def, ProbabilityTheory.cond]
    exact (TauCeti.integrable_pow_gaussianReal 0 1 4).restrict.smul_measure
      (ENNReal.inv_ne_top.mpr hne)
  refine (memLp_two_iff_integrable_sq (by fun_prop)).mpr ?_
  simpa only [show (fun z : ℝ ↦ (z ^ 2) ^ 2) = fun z : ℝ ↦ z ^ 4 from funext fun z ↦ by ring]
    using hint4

/-- Exact conditional variance `Var(Z^2 | Z > -a) = v_A(a)` (`eq:blockA`). -/
theorem variance_sq_truncatedNormalMeasure_Ioi (a : ℝ) :
    variance (fun z : ℝ ↦ z ^ 2) (truncatedNormalMeasure 0 1 (Set.Ioi (-a))) = varBlockA a := by
  have hprob : IsProbabilityMeasure (truncatedNormalMeasure 0 1 (Set.Ioi (-a))) :=
    isProbabilityMeasure_truncatedNormalMeasure_of_lt (l := (-a : ℝ)) (r := ⊤) one_ne_zero
      (EReal.coe_lt_top _) (by rw [EReal.preimage_coe_Ioo_top])
  rw [variance_eq_sub (memLp_sq_truncatedNormalMeasure_Ioi a)]
  have hsq : ((fun z : ℝ ↦ z ^ 2) ^ 2 : ℝ → ℝ) = fun z : ℝ ↦ z ^ 4 := by ext z; simp; ring
  rw [hsq, integral_pow_four_truncatedNormalMeasure_Ioi, integral_sq_truncatedNormalMeasure_Ioi,
    meanBlockA_apply, varBlockA_apply]

/-- Strict positivity `0 < varBlockA a` for all `a ∈ ℝ`. -/
theorem varBlockA_pos (a : ℝ) : 0 < varBlockA a := by
  let μ := truncatedNormalMeasure 0 1 (Set.Ioi (-a))
  have hprob : IsProbabilityMeasure μ :=
    isProbabilityMeasure_truncatedNormalMeasure_of_lt (l := (-a : ℝ)) (r := ⊤) one_ne_zero
      (EReal.coe_lt_top _) (by rw [EReal.preimage_coe_Ioo_top])
  rw [← variance_sq_truncatedNormalMeasure_Ioi a]
  rcases eq_or_lt_of_le (variance_nonneg (fun z : ℝ ↦ z ^ 2) μ) with hzero | hpos
  · exfalso
    have hev : evariance (fun z : ℝ ↦ z ^ 2) μ = 0 :=
      ((ENNReal.toReal_eq_zero_iff (evariance (fun z : ℝ ↦ z ^ 2) μ)).mp hzero.symm).resolve_right
        (evariance_lt_top (memLp_sq_truncatedNormalMeasure_Ioi a)).ne
    have hμ_null : μ {z : ℝ | z ^ 2 ≠ μ[fun z : ℝ ↦ z ^ 2]} = 0 :=
      ae_iff.mp ((evariance_eq_zero_iff (by fun_prop)).mp hev)
    set c : ℝ := μ[fun z : ℝ ↦ z ^ 2]; set u : ℝ := max (-a) 0
    have hex : ∀ x y : ℝ, u ≤ x → x < y → ∃ z ∈ Set.Ioo x y, z ^ 2 = c := fun x y hux hxy ↦ by
      by_contra h; push Not at h
      have hinter : Set.Ioi (-a) ∩ Set.Ioo x y = Set.Ioo x y := Set.inter_eq_right.mpr
        fun z hz ↦ lt_of_le_of_lt ((le_max_left (-a) 0).trans hux) hz.1
      have hposI : 0 < μ (Set.Ioo x y) := by
        dsimp only [μ]
        rw [truncatedNormalMeasure_def, ProbabilityTheory.cond_apply measurableSet_Ioi, hinter,
          ← EReal.preimage_coe_Ioo x y]
        exact ENNReal.mul_pos (ENNReal.inv_ne_zero.mpr (measure_ne_top _ _))
          (gaussianReal_preimage_Ioo_pos 0 one_ne_zero (EReal.coe_lt_coe_iff.mpr hxy)).ne'
      exact hposI.ne' (MeasureTheory.measure_mono_null (fun z hz ↦ h z hz) hμ_null)
    obtain ⟨z₁, hz₁, hsq₁⟩ := hex u (u + 1) le_rfl (by linarith)
    obtain ⟨z₂, hz₂, hsq₂⟩ := hex (u + 1) (u + 2) (by linarith) (by linarith)
    have hu0 : 0 ≤ u := le_max_right (-a) 0
    nlinarith [hz₁.1, hz₁.2, hz₂.1, hz₂.2]
  · exact hpos

/-- Exact conditional mean `E[Z | Z ≤ -δ] = -λ_-(δ)`. -/
theorem integral_id_truncatedNormalMeasure_Iic (δ : ℝ) :
    ∫ z, z ∂truncatedNormalMeasure 0 1 (Set.Iic (-δ)) = -lambdaMinus δ := by
  have hΦ : cdf (gaussianReal 0 1) (-δ) ≠ 0 := (cdf_gaussianReal_pos 0 one_ne_zero (-δ)).ne'
  rw [TauCeti.Probability.integral_id_truncatedNormalMeasure (l := ⊥) (r := (-δ : ℝ))
      one_ne_zero (EReal.bot_lt_coe (-δ))
      (by rw [EReal.preimage_coe_Ioo_bot]; exact Set.Iio_subset_Iic_self)
      (fun _ hz ↦ ⟨bot_le, EReal.coe_le_coe_iff.mpr hz⟩),
    gaussianPDFRealEReal_bot, gaussianPDFRealEReal_coe, gaussianPDFReal_zero_neg, ← cdf_eq_real,
    lambdaMinus_apply]
  simp only [NNReal.coe_one, zero_add, zero_sub, one_mul]; field_simp [hΦ]

/-- Exact conditional variance `Var(Z | Z ≤ -δ) = 1 + δ λ_-(δ) - λ_-(δ)^2`. -/
theorem variance_id_truncatedNormalMeasure_Iic (δ : ℝ) :
    variance id (truncatedNormalMeasure 0 1 (Set.Iic (-δ))) =
      1 + δ * lambdaMinus δ - lambdaMinus δ ^ 2 := by
  have hΦ : cdf (gaussianReal 0 1) (-δ) ≠ 0 := (cdf_gaussianReal_pos 0 one_ne_zero (-δ)).ne'
  rw [TauCeti.Probability.variance_id_truncatedNormalMeasure (l := ⊥) (r := (-δ : ℝ))
      one_ne_zero (EReal.bot_lt_coe (-δ))
      (by rw [EReal.preimage_coe_Ioo_bot]; exact Set.Iio_subset_Iic_self)
      (fun _ hz ↦ ⟨bot_le, EReal.coe_le_coe_iff.mpr hz⟩),
    gaussianPDFRealEReal_bot, gaussianPDFRealEReal_coe, EReal.toReal_coe,
    gaussianPDFReal_zero_neg, ← cdf_eq_real, lambdaMinus_apply]
  simp only [NNReal.coe_one, mul_zero, zero_sub, one_mul]; field_simp [hΦ]; ring

private lemma isProbabilityMeasure_truncatedNormalMeasure_Iic (δ : ℝ) :
    IsProbabilityMeasure (truncatedNormalMeasure 0 1 (Set.Iic (-δ))) :=
  isProbabilityMeasure_truncatedNormalMeasure_of_lt (l := ⊥) (r := (-δ : ℝ)) one_ne_zero
    (EReal.bot_lt_coe (-δ)) (by rw [EReal.preimage_coe_Ioo_bot]; exact Set.Iio_subset_Iic_self)

/-- Exact conditional mean `E[-δ^2 - 2 δ Z | Z ≤ -δ] = m_B(δ)` (`eq:blockB`). -/
theorem integral_blockB_truncatedNormalMeasure_Iic (δ : ℝ) :
    ∫ z, (-δ ^ 2 - 2 * δ * z) ∂truncatedNormalMeasure 0 1 (Set.Iic (-δ)) = meanBlockB δ := by
  have := isProbabilityMeasure_truncatedNormalMeasure_Iic δ
  have hid : Integrable (fun z : ℝ ↦ z) (truncatedNormalMeasure 0 1 (Set.Iic (-δ))) :=
    (TauCeti.Probability.memLp_id_truncatedNormalMeasure 0 1 (Set.Iic (-δ)) 1).integrable le_rfl
  rw [integral_sub (integrable_const _) (hid.const_mul (2 * δ)), integral_const,
    integral_const_mul, integral_id_truncatedNormalMeasure_Iic, meanBlockB_apply, probReal_univ,
    smul_eq_mul, one_mul]; ring

/-- Exact conditional variance `Var(-δ^2 - 2 δ Z | Z ≤ -δ) = v_B(δ)` (`eq:blockB`). -/
theorem variance_blockB_truncatedNormalMeasure_Iic (δ : ℝ) :
    variance (fun z : ℝ ↦ -δ ^ 2 - 2 * δ * z) (truncatedNormalMeasure 0 1 (Set.Iic (-δ))) =
      varBlockB δ := by
  have := isProbabilityMeasure_truncatedNormalMeasure_Iic δ
  have hmeas : AEStronglyMeasurable (fun z : ℝ ↦ 2 * δ * z)
      (truncatedNormalMeasure 0 1 (Set.Iic (-δ))) :=
    (continuous_const.mul continuous_id).aestronglyMeasurable
  rw [variance_const_sub hmeas (-δ ^ 2),
    show (fun z : ℝ ↦ 2 * δ * z) = fun z ↦ (2 * δ) * id z from rfl,
    variance_const_mul (2 * δ) id, variance_id_truncatedNormalMeasure_Iic, varBlockB_apply]; ring

/-! ### 3. One-Bounded Moment-Matched Approximation (Section 4.2) -/

/-- Interior-branch matched mean `m_I = 2 - δ λ_+(δ)` for one bounded dimension. -/
def mmOneBoundedMeanI (δ : ℝ) : ℝ := 2 - δ * lambdaPlus δ
theorem mmOneBoundedMeanI_def : mmOneBoundedMeanI = fun δ : ℝ ↦ 2 - δ * lambdaPlus δ := by rfl
@[simp] theorem mmOneBoundedMeanI_apply (δ : ℝ) :
    mmOneBoundedMeanI δ = 2 - δ * lambdaPlus δ := by rfl

/-- Interior-branch matched variance `v_I = 5 - (δ^3 + 3 δ) λ_+(δ) - (1 - δ λ_+(δ))^2`. -/
def mmOneBoundedVarI (δ : ℝ) : ℝ :=
  5 - (δ ^ 3 + 3 * δ) * lambdaPlus δ - (1 - δ * lambdaPlus δ) ^ 2
theorem mmOneBoundedVarI_def : mmOneBoundedVarI = fun δ : ℝ ↦
    5 - (δ ^ 3 + 3 * δ) * lambdaPlus δ - (1 - δ * lambdaPlus δ) ^ 2 := by rfl
@[simp] theorem mmOneBoundedVarI_apply (δ : ℝ) :
    mmOneBoundedVarI δ = 5 - (δ ^ 3 + 3 * δ) * lambdaPlus δ - (1 - δ * lambdaPlus δ) ^ 2 := by rfl

/-- Edge-branch matched mean `m_E = 1 - δ^2 + 2 δ λ_-(δ)` for one bounded dimension. -/
def mmOneBoundedMeanE (δ : ℝ) : ℝ := 1 - δ ^ 2 + 2 * δ * lambdaMinus δ
theorem mmOneBoundedMeanE_def :
    mmOneBoundedMeanE = fun δ : ℝ ↦ 1 - δ ^ 2 + 2 * δ * lambdaMinus δ := by rfl
@[simp] theorem mmOneBoundedMeanE_apply (δ : ℝ) :
    mmOneBoundedMeanE δ = 1 - δ ^ 2 + 2 * δ * lambdaMinus δ := by rfl

/-- Edge-branch matched variance `v_E = 2 + 4 δ^2 (1 + δ λ_-(δ) - λ_-(δ)^2)`. -/
def mmOneBoundedVarE (δ : ℝ) : ℝ :=
  2 + 4 * δ ^ 2 * (1 + δ * lambdaMinus δ - lambdaMinus δ ^ 2)
theorem mmOneBoundedVarE_def : mmOneBoundedVarE = fun δ : ℝ ↦
    2 + 4 * δ ^ 2 * (1 + δ * lambdaMinus δ - lambdaMinus δ ^ 2) := by rfl
@[simp] theorem mmOneBoundedVarE_apply (δ : ℝ) :
    mmOneBoundedVarE δ = 2 + 4 * δ ^ 2 * (1 + δ * lambdaMinus δ - lambdaMinus δ ^ 2) := by rfl

/-- One-bounded moment-matched chi-bar-square CDF approximation at `δ = μ₀ / σ₁`. -/
def mmOneBoundedCDF (δ t : ℝ) : ℝ :=
  mmShiftedChiSqCDF (cdf (gaussianReal 0 1) δ) (mmOneBoundedMeanI δ) (mmOneBoundedVarI δ) 0 t +
    mmShiftedChiSqCDF (cdf (gaussianReal 0 1) (-δ))
      (mmOneBoundedMeanE δ) (mmOneBoundedVarE δ) (δ ^ 2) t
theorem mmOneBoundedCDF_def : mmOneBoundedCDF = fun δ t : ℝ ↦
    mmShiftedChiSqCDF (cdf (gaussianReal 0 1) δ) (mmOneBoundedMeanI δ) (mmOneBoundedVarI δ) 0 t +
      mmShiftedChiSqCDF (cdf (gaussianReal 0 1) (-δ))
        (mmOneBoundedMeanE δ) (mmOneBoundedVarE δ) (δ ^ 2) t := by rfl
@[simp] theorem mmOneBoundedCDF_apply (δ t : ℝ) : mmOneBoundedCDF δ t =
    mmShiftedChiSqCDF (cdf (gaussianReal 0 1) δ) (mmOneBoundedMeanI δ) (mmOneBoundedVarI δ) 0 t +
      mmShiftedChiSqCDF (cdf (gaussianReal 0 1) (-δ))
        (mmOneBoundedMeanE δ) (mmOneBoundedVarE δ) (δ ^ 2) t := by rfl

theorem mmOneBoundedMeanI_eq_one_add_meanBlockA (δ : ℝ) :
    mmOneBoundedMeanI δ = 1 + meanBlockA δ := by simp; ring
theorem mmOneBoundedVarI_eq_two_add_varBlockA (δ : ℝ) :
    mmOneBoundedVarI δ = 2 + varBlockA δ := by simp; ring
theorem mmOneBoundedMeanE_eq_one_add_meanBlockB (δ : ℝ) :
    mmOneBoundedMeanE δ = 1 + meanBlockB δ := by simp; ring
theorem mmOneBoundedVarE_eq_two_add_varBlockB (δ : ℝ) :
    mmOneBoundedVarE δ = 2 + varBlockB δ := by simp

theorem mmOneBoundedMeanI_pos (δ : ℝ) : 0 < mmOneBoundedMeanI δ := by
  rw [mmOneBoundedMeanI_eq_one_add_meanBlockA]; linarith [meanBlockA_pos δ]
theorem mmOneBoundedVarI_pos (δ : ℝ) : 0 < mmOneBoundedVarI δ := by
  rw [mmOneBoundedVarI_eq_two_add_varBlockA]; linarith [varBlockA_pos δ]
theorem sq_lt_mmOneBoundedMeanE {δ : ℝ} (hδ : 0 ≤ δ) : δ ^ 2 < mmOneBoundedMeanE δ := by
  rw [mmOneBoundedMeanE_eq_one_add_meanBlockB]
  rcases eq_or_lt_of_le hδ with rfl | hpos
  · simp
  · exact lt_add_of_pos_of_lt zero_lt_one (sq_lt_meanBlockB hpos)
theorem mmOneBoundedVarE_pos (δ : ℝ) : 0 < mmOneBoundedVarE δ := by
  rw [mmOneBoundedVarE_eq_two_add_varBlockB]; linarith [varBlockB_nonneg δ]

theorem mmOneBoundedMeanI_zero : mmOneBoundedMeanI 0 = 2 := by
  rw [mmOneBoundedMeanI_eq_one_add_meanBlockA, meanBlockA_zero]; norm_num
theorem mmOneBoundedVarI_zero : mmOneBoundedVarI 0 = 4 := by
  rw [mmOneBoundedVarI_eq_two_add_varBlockA, varBlockA_zero]; norm_num
theorem mmOneBoundedMeanE_zero : mmOneBoundedMeanE 0 = 1 := by
  rw [mmOneBoundedMeanE_eq_one_add_meanBlockB, meanBlockB_zero]; norm_num
theorem mmOneBoundedVarE_zero : mmOneBoundedVarE 0 = 2 := by
  rw [mmOneBoundedVarE_eq_two_add_varBlockB, varBlockB_zero]; norm_num

theorem mmScale_mmOneBoundedI_zero :
    mmScale (mmOneBoundedMeanI 0) (mmOneBoundedVarI 0) 0 = 1 := by
  rw [mmScale_apply, mmOneBoundedMeanI_zero, mmOneBoundedVarI_zero]; norm_num
theorem mmDof_mmOneBoundedI_zero :
    mmDof (mmOneBoundedMeanI 0) (mmOneBoundedVarI 0) 0 = 2 := by
  rw [mmDof_apply, mmOneBoundedMeanI_zero, mmOneBoundedVarI_zero]; norm_num
theorem mmScale_mmOneBoundedE_zero :
    mmScale (mmOneBoundedMeanE 0) (mmOneBoundedVarE 0) (0 ^ 2) = 1 := by
  rw [mmScale_apply, mmOneBoundedMeanE_zero, mmOneBoundedVarE_zero]; norm_num
theorem mmDof_mmOneBoundedE_zero :
    mmDof (mmOneBoundedMeanE 0) (mmOneBoundedVarE 0) (0 ^ 2) = 1 := by
  rw [mmDof_apply, mmOneBoundedMeanE_zero, mmOneBoundedVarE_zero]; norm_num

/-- Boundary exactness at `δ = 0` (Self–Liang Case 6) for `t ≥ 0`. -/
theorem mmOneBoundedCDF_zero {t : ℝ} (ht : 0 ≤ t) :
    mmOneBoundedCDF 0 t =
      (1 / 2 : ℝ) * cdf (chiSquaredMeasure 2) t + (1 / 2 : ℝ) * cdf (chiSquaredMeasure 1) t := by
  rw [mmOneBoundedCDF_apply, mmShiftedChiSqCDF_of_le ht,
    mmShiftedChiSqCDF_of_le (by simpa using ht), mmScale_mmOneBoundedI_zero,
    mmDof_mmOneBoundedI_zero, mmScale_mmOneBoundedE_zero, mmDof_mmOneBoundedE_zero]
  simp [cdf_gaussianReal_self 0 one_ne_zero]

private lemma tendsto_mmShiftedChiSqCDF_interior {ι : Type*} {l : Filter ι}
    [l.IsCountablyGenerated] {w m v : ι → ℝ} (hw : Tendsto w l (nhds 1))
    (hm : Tendsto m l (nhds 2)) (hv : Tendsto v l (nhds 4))
    (hm_pos : ∀ i, 0 < m i) (hv_pos : ∀ i, 0 < v i) (t : ℝ) :
    Tendsto (fun i ↦ mmShiftedChiSqCDF (w i) (m i) (v i) 0 t) l
      (nhds (cdf (chiSquaredMeasure 2) t)) := by
  by_cases ht : 0 ≤ t
  · have hc : Tendsto (fun i ↦ mmScale (m i) (v i) 0) l (nhds 1) := by
      have h := hv.div ((hm.sub (tendsto_const_nhds (x := (0 : ℝ)))).const_mul 2) (by norm_num)
      norm_num at h
      exact h.congr fun i ↦ by simp only [Pi.div_apply, sub_zero, mmScale_apply]
    have hν : Tendsto (fun i ↦ mmDof (m i) (v i) 0) l (nhds 2) := by
      have h := (((hm.sub (tendsto_const_nhds (x := (0 : ℝ)))).pow 2).const_mul 2).div hv
        (by norm_num)
      norm_num at h
      exact h.congr fun i ↦ by simp only [Pi.div_apply, sub_zero, mmDof_apply]
    have hcdf : Tendsto (fun i ↦ cdf (chiSquaredMeasure (mmDof (m i) (v i) 0))
        ((t - 0) / mmScale (m i) (v i) 0)) l (nhds (cdf (chiSquaredMeasure 2) t)) := by
      refine tendsto_of_seq_tendsto fun u hu ↦ ?_
      have hdiv : Tendsto (fun n ↦ (t - 0) / mmScale (m (u n)) (v (u n)) 0) atTop (nhds t) := by
        have hd := (tendsto_const_nhds (x := t - 0)).div (hc.comp hu) one_ne_zero
        rw [sub_zero, div_one] at hd
        exact hd.congr fun n ↦ by simp only [Pi.div_apply, Function.comp_apply, sub_zero]
      exact tendsto_cdf_chiSquaredMeasure_two (fun n ↦ mmDof_pos (hm_pos (u n)) (hv_pos (u n)))
        (hν.comp hu) hdiv
    have hprod := hw.mul hcdf
    rw [one_mul] at hprod; exact hprod.congr fun i ↦ (mmShiftedChiSqCDF_of_le ht).symm
  · have hlt := not_le.mp ht
    rw [cdf_chiSquaredMeasure_two_of_nonpos hlt.le]
    exact tendsto_const_nhds.congr fun i ↦ (mmShiftedChiSqCDF_of_lt hlt).symm

private lemma tendsto_mmShiftedChiSqCDF_edge_zero {ι : Type*} {l : Filter ι}
    {w₁ w₂ m v s : ι → ℝ} (hw₁ : Tendsto w₁ l (nhds 0))
    (hw₁_nonneg : ∀ i, 0 ≤ w₁ i) (hw₂_mem : ∀ i, 0 ≤ w₂ i ∧ w₂ i ≤ 1) (t : ℝ) :
    Tendsto (fun i ↦ mmShiftedChiSqCDF (w₁ i * w₂ i) (m i) (v i) (s i) t) l (nhds 0) := by
  refine squeeze_zero (fun i ↦ ?_) (fun i ↦ ?_) hw₁
  · rw [mmShiftedChiSqCDF_apply]
    refine mul_nonneg (mul_nonneg (hw₁_nonneg i) (hw₂_mem i).1) ?_
    split_ifs <;> [exact cdf_nonneg _ _; exact le_rfl]
  · rw [mmShiftedChiSqCDF_apply]
    have hite : (if s i ≤ t then cdf (chiSquaredMeasure (mmDof (m i) (v i) (s i)))
        ((t - s i) / mmScale (m i) (v i) (s i)) else 0) ≤ 1 := by
      split_ifs <;> [exact cdf_le_one _ _; exact zero_le_one]
    exact (mul_le_of_le_one_right (mul_nonneg (hw₁_nonneg i) (hw₂_mem i).1) hite).trans
      (mul_le_of_le_one_right (hw₁_nonneg i) (hw₂_mem i).2)

/-- Deep-interior convergence (`δ → ∞`): `mmOneBoundedCDF δ t → cdf (chiSquaredMeasure 2) t`. -/
theorem tendsto_mmOneBoundedCDF_atTop (t : ℝ) :
    Tendsto (fun δ ↦ mmOneBoundedCDF δ t) atTop (nhds (cdf (chiSquaredMeasure 2) t)) := by
  have hmI : Tendsto mmOneBoundedMeanI atTop (nhds 2) := by
    have h := (tendsto_const_nhds (x := (1 : ℝ))).add tendsto_meanBlockA_atTop
    norm_num at h; exact h.congr fun δ ↦ (mmOneBoundedMeanI_eq_one_add_meanBlockA δ).symm
  have hvI : Tendsto mmOneBoundedVarI atTop (nhds 4) := by
    have h := (tendsto_const_nhds (x := (2 : ℝ))).add tendsto_varBlockA_atTop
    norm_num at h; exact h.congr fun δ ↦ (mmOneBoundedVarI_eq_two_add_varBlockA δ).symm
  have hI := tendsto_mmShiftedChiSqCDF_interior (tendsto_cdf_atTop (gaussianReal 0 1)) hmI hvI
    mmOneBoundedMeanI_pos mmOneBoundedVarI_pos t
  have hE : Tendsto (fun δ ↦ mmShiftedChiSqCDF (cdf (gaussianReal 0 1) (-δ))
      (mmOneBoundedMeanE δ) (mmOneBoundedVarE δ) (δ ^ 2) t) atTop (nhds 0) := by
    have h := tendsto_mmShiftedChiSqCDF_edge_zero (w₁ := fun δ : ℝ ↦ cdf (gaussianReal 0 1) (-δ))
      ((tendsto_cdf_atBot (gaussianReal 0 1)).comp tendsto_neg_atTop_atBot)
      (fun δ ↦ cdf_nonneg _ _) (fun _ ↦ ⟨zero_le_one, le_rfl⟩)
      (m := mmOneBoundedMeanE) (v := mmOneBoundedVarE) (s := fun δ ↦ δ ^ 2) t
    exact h.congr fun δ ↦ by simp only [mul_one]
  simpa using hI.add hE

/-! ### 4. Two-Bounded Moment-Matched Approximation (Section 4.3, Table 2) -/

/-- First standardized coordinate boundary distance `δ = μ₀ / σ₁`. -/
def mmDelta1 (σ₁ : ℝ) (μ : EuclideanSpace ℝ (Fin 2)) : ℝ := μ 0 / σ₁
theorem mmDelta1_def :
    mmDelta1 = fun (σ₁ : ℝ) (μ : EuclideanSpace ℝ (Fin 2)) ↦ μ 0 / σ₁ := by rfl
@[simp] theorem mmDelta1_apply (σ₁ : ℝ) (μ : EuclideanSpace ℝ (Fin 2)) :
    mmDelta1 σ₁ μ = μ 0 / σ₁ := by rfl

/-- Second standardized coordinate boundary distance `δ' = μ₁ / σ₂`. -/
def mmDelta2 (σ₂ : ℝ) (μ : EuclideanSpace ℝ (Fin 2)) : ℝ := μ 1 / σ₂
theorem mmDelta2_def :
    mmDelta2 = fun (σ₂ : ℝ) (μ : EuclideanSpace ℝ (Fin 2)) ↦ μ 1 / σ₂ := by rfl
@[simp] theorem mmDelta2_apply (σ₂ : ℝ) (μ : EuclideanSpace ℝ (Fin 2)) :
    mmDelta2 σ₂ μ = μ 1 / σ₂ := by rfl

/-- First conditional boundary threshold `γ = (b μ₀ + c μ₁) / √c` on `C_{E_1}`. -/
def mmGamma1 (σ₁ σ₂ ρ : ℝ) (μ : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (precB σ₁ σ₂ ρ * μ 0 + precC σ₁ σ₂ ρ * μ 1) / √(precC σ₁ σ₂ ρ)
theorem mmGamma1_def : mmGamma1 = fun (σ₁ σ₂ ρ : ℝ) (μ : EuclideanSpace ℝ (Fin 2)) ↦
    (precB σ₁ σ₂ ρ * μ 0 + precC σ₁ σ₂ ρ * μ 1) / √(precC σ₁ σ₂ ρ) := by rfl
@[simp] theorem mmGamma1_apply (σ₁ σ₂ ρ : ℝ) (μ : EuclideanSpace ℝ (Fin 2)) :
    mmGamma1 σ₁ σ₂ ρ μ = (precB σ₁ σ₂ ρ * μ 0 + precC σ₁ σ₂ ρ * μ 1) / √(precC σ₁ σ₂ ρ) := by rfl

/-- Second conditional boundary threshold `γ' = (a μ₀ + b μ₁) / √a` on `C_{E_2}`. -/
def mmGamma2 (σ₁ σ₂ ρ : ℝ) (μ : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (precA σ₁ σ₂ ρ * μ 0 + precB σ₁ σ₂ ρ * μ 1) / √(precA σ₁ σ₂ ρ)
theorem mmGamma2_def : mmGamma2 = fun (σ₁ σ₂ ρ : ℝ) (μ : EuclideanSpace ℝ (Fin 2)) ↦
    (precA σ₁ σ₂ ρ * μ 0 + precB σ₁ σ₂ ρ * μ 1) / √(precA σ₁ σ₂ ρ) := by rfl
@[simp] theorem mmGamma2_apply (σ₁ σ₂ ρ : ℝ) (μ : EuclideanSpace ℝ (Fin 2)) :
    mmGamma2 σ₁ σ₂ ρ μ = (precA σ₁ σ₂ ρ * μ 0 + precB σ₁ σ₂ ρ * μ 1) / √(precA σ₁ σ₂ ρ) := by rfl

/-- Table 2 interior-branch matched mean `m_I = m_A(δ) + m_A(δ')`. -/
def mmTwoBoundedMeanI (σ₁ σ₂ : ℝ) (μ : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  meanBlockA (mmDelta1 σ₁ μ) + meanBlockA (mmDelta2 σ₂ μ)
theorem mmTwoBoundedMeanI_def : mmTwoBoundedMeanI = fun (σ₁ σ₂ : ℝ)
    (μ : EuclideanSpace ℝ (Fin 2)) ↦ meanBlockA (mmDelta1 σ₁ μ) + meanBlockA (mmDelta2 σ₂ μ) := by
  rfl
@[simp] theorem mmTwoBoundedMeanI_apply (σ₁ σ₂ : ℝ) (μ : EuclideanSpace ℝ (Fin 2)) :
    mmTwoBoundedMeanI σ₁ σ₂ μ = meanBlockA (mmDelta1 σ₁ μ) + meanBlockA (mmDelta2 σ₂ μ) := by rfl

/-- Table 2 interior-branch matched variance `v_I = v_A(δ) + v_A(δ')`. -/
def mmTwoBoundedVarI (σ₁ σ₂ : ℝ) (μ : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  varBlockA (mmDelta1 σ₁ μ) + varBlockA (mmDelta2 σ₂ μ)
theorem mmTwoBoundedVarI_def : mmTwoBoundedVarI = fun (σ₁ σ₂ : ℝ)
    (μ : EuclideanSpace ℝ (Fin 2)) ↦ varBlockA (mmDelta1 σ₁ μ) + varBlockA (mmDelta2 σ₂ μ) := by
  rfl
@[simp] theorem mmTwoBoundedVarI_apply (σ₁ σ₂ : ℝ) (μ : EuclideanSpace ℝ (Fin 2)) :
    mmTwoBoundedVarI σ₁ σ₂ μ = varBlockA (mmDelta1 σ₁ μ) + varBlockA (mmDelta2 σ₂ μ) := by rfl

/-- Table 2 first-edge matched mean `m_{E_1} = m_A(γ) + m_B(δ)`. -/
def mmTwoBoundedMeanE1 (σ₁ σ₂ ρ : ℝ) (μ : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  meanBlockA (mmGamma1 σ₁ σ₂ ρ μ) + meanBlockB (mmDelta1 σ₁ μ)
theorem mmTwoBoundedMeanE1_def : mmTwoBoundedMeanE1 = fun (σ₁ σ₂ ρ : ℝ)
    (μ : EuclideanSpace ℝ (Fin 2)) ↦
    meanBlockA (mmGamma1 σ₁ σ₂ ρ μ) + meanBlockB (mmDelta1 σ₁ μ) := by rfl
@[simp] theorem mmTwoBoundedMeanE1_apply (σ₁ σ₂ ρ : ℝ) (μ : EuclideanSpace ℝ (Fin 2)) :
    mmTwoBoundedMeanE1 σ₁ σ₂ ρ μ =
      meanBlockA (mmGamma1 σ₁ σ₂ ρ μ) + meanBlockB (mmDelta1 σ₁ μ) := by rfl

/-- Table 2 first-edge matched variance `v_{E_1} = v_A(γ) + v_B(δ)`. -/
def mmTwoBoundedVarE1 (σ₁ σ₂ ρ : ℝ) (μ : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  varBlockA (mmGamma1 σ₁ σ₂ ρ μ) + varBlockB (mmDelta1 σ₁ μ)
theorem mmTwoBoundedVarE1_def : mmTwoBoundedVarE1 = fun (σ₁ σ₂ ρ : ℝ)
    (μ : EuclideanSpace ℝ (Fin 2)) ↦
    varBlockA (mmGamma1 σ₁ σ₂ ρ μ) + varBlockB (mmDelta1 σ₁ μ) := by rfl
@[simp] theorem mmTwoBoundedVarE1_apply (σ₁ σ₂ ρ : ℝ) (μ : EuclideanSpace ℝ (Fin 2)) :
    mmTwoBoundedVarE1 σ₁ σ₂ ρ μ =
      varBlockA (mmGamma1 σ₁ σ₂ ρ μ) + varBlockB (mmDelta1 σ₁ μ) := by rfl

/-- Table 2 second-edge matched mean `m_{E_2} = m_A(γ') + m_B(δ')`. -/
def mmTwoBoundedMeanE2 (σ₁ σ₂ ρ : ℝ) (μ : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  meanBlockA (mmGamma2 σ₁ σ₂ ρ μ) + meanBlockB (mmDelta2 σ₂ μ)
theorem mmTwoBoundedMeanE2_def : mmTwoBoundedMeanE2 = fun (σ₁ σ₂ ρ : ℝ)
    (μ : EuclideanSpace ℝ (Fin 2)) ↦
    meanBlockA (mmGamma2 σ₁ σ₂ ρ μ) + meanBlockB (mmDelta2 σ₂ μ) := by rfl
@[simp] theorem mmTwoBoundedMeanE2_apply (σ₁ σ₂ ρ : ℝ) (μ : EuclideanSpace ℝ (Fin 2)) :
    mmTwoBoundedMeanE2 σ₁ σ₂ ρ μ =
      meanBlockA (mmGamma2 σ₁ σ₂ ρ μ) + meanBlockB (mmDelta2 σ₂ μ) := by rfl

/-- Table 2 second-edge matched variance `v_{E_2} = v_A(γ') + v_B(δ')`. -/
def mmTwoBoundedVarE2 (σ₁ σ₂ ρ : ℝ) (μ : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  varBlockA (mmGamma2 σ₁ σ₂ ρ μ) + varBlockB (mmDelta2 σ₂ μ)
theorem mmTwoBoundedVarE2_def : mmTwoBoundedVarE2 = fun (σ₁ σ₂ ρ : ℝ)
    (μ : EuclideanSpace ℝ (Fin 2)) ↦
    varBlockA (mmGamma2 σ₁ σ₂ ρ μ) + varBlockB (mmDelta2 σ₂ μ) := by rfl
@[simp] theorem mmTwoBoundedVarE2_apply (σ₁ σ₂ ρ : ℝ) (μ : EuclideanSpace ℝ (Fin 2)) :
    mmTwoBoundedVarE2 σ₁ σ₂ ρ μ =
      varBlockA (mmGamma2 σ₁ σ₂ ρ μ) + varBlockB (mmDelta2 σ₂ μ) := by rfl

/-- Two-bounded moment-matched chi-bar-square CDF approximation (`eq:approx-twobounded`). -/
def mmTwoBoundedCDF (σ₁ σ₂ ρ : ℝ) (μ : EuclideanSpace ℝ (Fin 2)) (t : ℝ) : ℝ :=
  mmShiftedChiSqCDF ((multivariateGaussian μ (bivarCov σ₁ σ₂ ρ)).real branchInterior)
      (mmTwoBoundedMeanI σ₁ σ₂ μ) (mmTwoBoundedVarI σ₁ σ₂ μ) 0 t +
    mmShiftedChiSqCDF
      (cdf (gaussianReal 0 1) (-mmDelta1 σ₁ μ) * cdf (gaussianReal 0 1) (mmGamma1 σ₁ σ₂ ρ μ))
      (mmTwoBoundedMeanE1 σ₁ σ₂ ρ μ) (mmTwoBoundedVarE1 σ₁ σ₂ ρ μ) ((mmDelta1 σ₁ μ) ^ 2) t +
    mmShiftedChiSqCDF
      (cdf (gaussianReal 0 1) (-mmDelta2 σ₂ μ) * cdf (gaussianReal 0 1) (mmGamma2 σ₁ σ₂ ρ μ))
      (mmTwoBoundedMeanE2 σ₁ σ₂ ρ μ) (mmTwoBoundedVarE2 σ₁ σ₂ ρ μ) ((mmDelta2 σ₂ μ) ^ 2) t +
    branchProb0 σ₁ σ₂ ρ μ t
theorem mmTwoBoundedCDF_def : mmTwoBoundedCDF = fun (σ₁ σ₂ ρ : ℝ)
    (μ : EuclideanSpace ℝ (Fin 2)) (t : ℝ) ↦
    mmShiftedChiSqCDF ((multivariateGaussian μ (bivarCov σ₁ σ₂ ρ)).real branchInterior)
        (mmTwoBoundedMeanI σ₁ σ₂ μ) (mmTwoBoundedVarI σ₁ σ₂ μ) 0 t +
      mmShiftedChiSqCDF
        (cdf (gaussianReal 0 1) (-mmDelta1 σ₁ μ) * cdf (gaussianReal 0 1) (mmGamma1 σ₁ σ₂ ρ μ))
        (mmTwoBoundedMeanE1 σ₁ σ₂ ρ μ) (mmTwoBoundedVarE1 σ₁ σ₂ ρ μ) ((mmDelta1 σ₁ μ) ^ 2) t +
      mmShiftedChiSqCDF
        (cdf (gaussianReal 0 1) (-mmDelta2 σ₂ μ) * cdf (gaussianReal 0 1) (mmGamma2 σ₁ σ₂ ρ μ))
        (mmTwoBoundedMeanE2 σ₁ σ₂ ρ μ) (mmTwoBoundedVarE2 σ₁ σ₂ ρ μ) ((mmDelta2 σ₂ μ) ^ 2) t +
      branchProb0 σ₁ σ₂ ρ μ t := by rfl
@[simp] theorem mmTwoBoundedCDF_apply (σ₁ σ₂ ρ : ℝ) (μ : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    mmTwoBoundedCDF σ₁ σ₂ ρ μ t =
      mmShiftedChiSqCDF ((multivariateGaussian μ (bivarCov σ₁ σ₂ ρ)).real branchInterior)
          (mmTwoBoundedMeanI σ₁ σ₂ μ) (mmTwoBoundedVarI σ₁ σ₂ μ) 0 t +
        mmShiftedChiSqCDF
          (cdf (gaussianReal 0 1) (-mmDelta1 σ₁ μ) * cdf (gaussianReal 0 1) (mmGamma1 σ₁ σ₂ ρ μ))
          (mmTwoBoundedMeanE1 σ₁ σ₂ ρ μ) (mmTwoBoundedVarE1 σ₁ σ₂ ρ μ) ((mmDelta1 σ₁ μ) ^ 2) t +
        mmShiftedChiSqCDF
          (cdf (gaussianReal 0 1) (-mmDelta2 σ₂ μ) * cdf (gaussianReal 0 1) (mmGamma2 σ₁ σ₂ ρ μ))
          (mmTwoBoundedMeanE2 σ₁ σ₂ ρ μ) (mmTwoBoundedVarE2 σ₁ σ₂ ρ μ) ((mmDelta2 σ₂ μ) ^ 2) t +
        branchProb0 σ₁ σ₂ ρ μ t := by rfl

theorem mmTwoBoundedMeanI_pos (σ₁ σ₂ : ℝ) (μ : EuclideanSpace ℝ (Fin 2)) :
    0 < mmTwoBoundedMeanI σ₁ σ₂ μ := add_pos (meanBlockA_pos _) (meanBlockA_pos _)
theorem mmTwoBoundedVarI_pos (σ₁ σ₂ : ℝ) (μ : EuclideanSpace ℝ (Fin 2)) :
    0 < mmTwoBoundedVarI σ₁ σ₂ μ := add_pos (varBlockA_pos _) (varBlockA_pos _)

theorem sq_lt_mmTwoBoundedMeanE1 {σ₁ : ℝ} (hσ₁ : 0 < σ₁) (σ₂ ρ : ℝ)
    {μ : EuclideanSpace ℝ (Fin 2)} (hμ₀ : 0 ≤ μ 0) :
    (mmDelta1 σ₁ μ) ^ 2 < mmTwoBoundedMeanE1 σ₁ σ₂ ρ μ := by
  rw [mmTwoBoundedMeanE1_apply]
  rcases eq_or_lt_of_le hμ₀ with h0 | hpos
  · have hd : mmDelta1 σ₁ μ = 0 := by simp [mmDelta1_apply, ← h0]
    rw [hd, zero_pow two_ne_zero, meanBlockB_zero, add_zero]; exact meanBlockA_pos _
  · exact lt_add_of_pos_of_lt (meanBlockA_pos _) (sq_lt_meanBlockB (div_pos hpos hσ₁))

theorem mmTwoBoundedVarE1_pos (σ₁ σ₂ ρ : ℝ) (μ : EuclideanSpace ℝ (Fin 2)) :
    0 < mmTwoBoundedVarE1 σ₁ σ₂ ρ μ := by
  rw [mmTwoBoundedVarE1_apply]
  linarith [varBlockA_pos (mmGamma1 σ₁ σ₂ ρ μ), varBlockB_nonneg (mmDelta1 σ₁ μ)]

theorem sq_lt_mmTwoBoundedMeanE2 (σ₁ : ℝ) {σ₂ : ℝ} (hσ₂ : 0 < σ₂) (ρ : ℝ)
    {μ : EuclideanSpace ℝ (Fin 2)} (hμ₁ : 0 ≤ μ 1) :
    (mmDelta2 σ₂ μ) ^ 2 < mmTwoBoundedMeanE2 σ₁ σ₂ ρ μ := by
  rw [mmTwoBoundedMeanE2_apply]
  rcases eq_or_lt_of_le hμ₁ with h0 | hpos
  · have hd : mmDelta2 σ₂ μ = 0 := by simp [mmDelta2_apply, ← h0]
    rw [hd, zero_pow two_ne_zero, meanBlockB_zero, add_zero]; exact meanBlockA_pos _
  · exact lt_add_of_pos_of_lt (meanBlockA_pos _) (sq_lt_meanBlockB (div_pos hpos hσ₂))

theorem mmTwoBoundedVarE2_pos (σ₁ σ₂ ρ : ℝ) (μ : EuclideanSpace ℝ (Fin 2)) :
    0 < mmTwoBoundedVarE2 σ₁ σ₂ ρ μ := by
  rw [mmTwoBoundedVarE2_apply]
  linarith [varBlockA_pos (mmGamma2 σ₁ σ₂ ρ μ), varBlockB_nonneg (mmDelta2 σ₂ μ)]

private lemma branchProbI_zero_eq {σ₁ σ₂ ρ : ℝ} (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂) (hρ : |ρ| < 1)
    (t : ℝ) :
    branchProbI σ₁ σ₂ ρ 0 t =
      (multivariateGaussian 0 (bivarCov σ₁ σ₂ ρ)).real branchInterior *
        cdf (chiSquaredMeasure 2) t := by
  let L := bivarCholesky σ₁ σ₂ ρ
  let e : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
    ⟨WithLp.toLp 2 ![1, 0], by simp [EuclideanSpace.norm_eq, Fin.sum_univ_two]⟩
  let f : EuclideanSpace ℝ (Fin 2) → Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 × ℝ :=
    fun y ↦ (TauCeti.sphereDirection e y, ‖y‖)
  have hmL : Measurable L.toEuclideanLin :=
    L.toEuclideanLin.toContinuousLinearMap.continuous.measurable
  have hmf : Measurable f :=
    (TauCeti.measurable_sphereDirection e).prodMk continuous_norm.measurable
  have hP0 : (stdGaussian (EuclideanSpace ℝ (Fin 2))).map L.toEuclideanLin =
      multivariateGaussian 0 (bivarCov σ₁ σ₂ ρ) := by
    rw [← multivariateGaussian_zero_one]
    simpa using map_bivarCholesky_multivariateGaussian σ₁ σ₂ hρ.le 0
  have hq_pull : ∀ y : EuclideanSpace ℝ (Fin 2),
      mahalanobisForm (bivarCov σ₁ σ₂ ρ) (L.toEuclideanLin y) = ‖y‖ ^ 2 := fun y ↦ by
    have hsq : √(1 - ρ ^ 2) ^ 2 = 1 - ρ ^ 2 :=
      Real.sq_sqrt (one_sub_sq_pos_of_abs_lt_one hρ).le
    rw [mahalanobisForm_bivarCov_complete_sq hσ₁ hσ₂ hρ, precB_div_precC hσ₁ hσ₂ hρ, precC_apply,
      show (L.toEuclideanLin y) 0 = σ₁ * y 0 by simp [L, Matrix.toLpLin_apply, Matrix.mulVec],
      show (L.toEuclideanLin y) 1 = ρ * σ₂ * y 0 + σ₂ * √(1 - ρ ^ 2) * y 1 by
        simp [L, Matrix.toLpLin_apply, Matrix.mulVec],
      EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    field_simp [hσ₁.ne', hσ₂.ne', (one_sub_sq_pos_of_abs_lt_one hρ).ne']
    linear_combination (y 1) ^ 2 * hsq
  let A : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
    {u | L.toEuclideanLin (u : EuclideanSpace ℝ (Fin 2)) ∈ branchInterior}
  have hA_meas : MeasurableSet A :=
    measurableSet_branchInterior.preimage (hmL.comp measurable_subtype_coe)
  have hI_iff : ∀ y : EuclideanSpace ℝ (Fin 2),
      L.toEuclideanLin y ∈ branchInterior ↔ TauCeti.sphereDirection e y ∈ A ∧ 0 < ‖y‖ := by
    intro y
    have hsm : L.toEuclideanLin y =
        ‖y‖ • L.toEuclideanLin (TauCeti.sphereDirection e y : EuclideanSpace ℝ (Fin 2)) := by
      rw [← map_smul, TauCeti.norm_smul_sphereDirection e y]
    refine ⟨fun hy ↦ ?_, fun ⟨hu, hr⟩ ↦ ?_⟩
    · have hr : 0 < ‖y‖ := norm_pos_iff.mpr fun h0 ↦ by
        simp only [h0, map_zero, mem_branchInterior_iff, PiLp.zero_apply, lt_self_iff_false,
          and_self] at hy
      rw [hsm, mem_branchInterior_iff, PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul]
        at hy
      refine ⟨?_, hr⟩
      change L.toEuclideanLin ↑(TauCeti.sphereDirection e y) ∈ branchInterior
      rw [mem_branchInterior_iff]
      exact ⟨pos_of_mul_pos_right hy.1 hr.le, pos_of_mul_pos_right hy.2 hr.le⟩
    · change L.toEuclideanLin ↑(TauCeti.sphereDirection e y) ∈ branchInterior at hu
      rw [mem_branchInterior_iff] at hu
      rw [hsm, mem_branchInterior_iff, PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul]
      exact ⟨mul_pos hr hu.1, mul_pos hr hu.2⟩
  let B : Set ℝ := {r : ℝ | r ^ 2 ≤ t}
  have hpre1 : L.toEuclideanLin ⁻¹' {x | qTwoBounded σ₁ σ₂ ρ 0 x ≤ t ∧ x ∈ branchInterior} =
      f ⁻¹' (A ×ˢ (Set.Ioi 0 ∩ B)) := by
    ext y; simp only [mem_preimage, mem_ofPred_eq, mem_prod, mem_inter_iff, mem_Ioi, f, B]
    refine ⟨fun ⟨hq, hyI⟩ ↦ ?_, fun ⟨hu, hr, hsq⟩ ↦ ?_⟩
    · rw [qTwoBounded_eq_of_mem_branchInterior _ _ _ 0 hyI, sub_zero, hq_pull] at hq
      obtain ⟨hu, hr⟩ := (hI_iff y).mp hyI; exact ⟨hu, hr, hq⟩
    · have hyI := (hI_iff y).mpr ⟨hu, hr⟩
      rw [qTwoBounded_eq_of_mem_branchInterior _ _ _ 0 hyI, sub_zero, hq_pull]
      exact ⟨hsq, hyI⟩
  have hmap_f : (stdGaussian (EuclideanSpace ℝ (Fin 2))).map f =
      (uniformSphereMeasure (EuclideanSpace ℝ (Fin 2))).prod (chiMeasure 2 1) := by
    simpa [finrank_euclideanSpace_fin] using
      TauCeti.Probability.stdGaussian_map_sphereDirection_prod_norm
        (E := EuclideanSpace ℝ (Fin 2)) e
  have : IsProbabilityMeasure (chiMeasure 2 1) :=
    isProbabilityMeasure_chiMeasure (by norm_num) one_pos
  have : IsProbabilityMeasure (chiSquaredMeasure 2) :=
    isProbabilityMeasure_chiSquaredMeasure (by norm_num)
  have hm_top : MeasurableSet {x | qTwoBounded σ₁ σ₂ ρ 0 x ≤ t ∧ x ∈ branchInterior} :=
    (measurableSet_le (measurable_qTwoBounded hσ₁ hσ₂ hρ 0) measurable_const).inter
      measurableSet_branchInterior
  have hpre2 : L.toEuclideanLin ⁻¹' branchInterior = f ⁻¹' (A ×ˢ Set.Ioi 0) := by
    ext y; simp only [mem_preimage, mem_prod, mem_Ioi, f, hI_iff]
  have h1 : branchProbI σ₁ σ₂ ρ 0 t =
      (uniformSphereMeasure (EuclideanSpace ℝ (Fin 2))).real A *
        (chiMeasure 2 1).real (Set.Ioi 0 ∩ B) := by
    rw [branchProbI_apply, ← hP0, map_measureReal_apply hmL hm_top, hpre1,
      ← map_measureReal_apply hmf (hA_meas.prod (measurableSet_Ioi.inter
        (measurableSet_le (continuous_pow 2).measurable measurable_const))),
      hmap_f, measureReal_prod_prod]
  have h2 : (multivariateGaussian 0 (bivarCov σ₁ σ₂ ρ)).real branchInterior =
      (uniformSphereMeasure (EuclideanSpace ℝ (Fin 2))).real A *
        (chiMeasure 2 1).real (Set.Ioi 0) := by
    rw [← hP0, map_measureReal_apply hmL measurableSet_branchInterior, hpre2,
      ← map_measureReal_apply hmf (hA_meas.prod measurableSet_Ioi), hmap_f, measureReal_prod_prod]
  have hae_pos : ∀ᵐ r ∂chiMeasure 2 1, 0 < r := ae_pos_chiMeasure (by norm_num)
  have hIoi_ae : (Set.Ioi (0 : ℝ)) =ᵐ[chiMeasure 2 1] Set.univ := by
    filter_upwards [hae_pos] with r hr; simp [hr]
  have hIoi_B_eq : (chiMeasure 2 1).real (Set.Ioi 0 ∩ B) = cdf (chiSquaredMeasure 2) t := by
    have hae : (Set.Ioi (0 : ℝ) ∩ B : Set ℝ) =ᵐ[chiMeasure 2 1] B := by
      filter_upwards [hae_pos] with r hr; simp [mem_inter_iff, mem_Ioi, hr]
    rw [measureReal_congr hae,
      show B = (fun r : ℝ ↦ r ^ 2) ⁻¹' Set.Iic t from rfl,
      ← map_measureReal_apply (continuous_pow 2).measurable measurableSet_Iic,
      chiMeasure_map_sq one_pos, one_pow, show (fun x : ℝ ↦ 1 * x) = id from funext one_mul,
      Measure.map_id, cdf_eq_real]
  rw [h1, h2, measureReal_congr hIoi_ae, probReal_univ, mul_one, hIoi_B_eq]

private lemma branchProbE1_zero_eq {σ₁ σ₂ ρ : ℝ} (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂) (hρ : |ρ| < 1)
    {t : ℝ} (ht : 0 ≤ t) :
    branchProbE1 σ₁ σ₂ ρ 0 t = (1 / 4 : ℝ) * cdf (chiSquaredMeasure 1) t := by
  have hm_pair : Measurable (fun x : EuclideanSpace ℝ (Fin 2) ↦
      (coordV σ₁ 0 x, coordU σ₁ σ₂ ρ 0 x)) :=
    (measurable_coordV σ₁ 0).prodMk (measurable_coordU σ₁ σ₂ ρ 0)
  have hset : {x | qTwoBounded σ₁ σ₂ ρ 0 x ≤ t ∧ x ∈ branchEdge1 σ₁ σ₂ ρ} =
      (fun x ↦ (coordV σ₁ 0 x, coordU σ₁ σ₂ ρ 0 x)) ⁻¹'
        {p : ℝ × ℝ | p.2 ^ 2 ≤ t ∧ p.1 ≤ 0 ∧ 0 < p.2} := by
    ext x; simp only [mem_ofPred_eq, mem_preimage]
    have h0 : (0 : EuclideanSpace ℝ (Fin 2)) 0 = 0 := rfl
    have h1 : (0 : EuclideanSpace ℝ (Fin 2)) 1 = 0 := rfl
    refine ⟨fun ⟨hq, hxE⟩ ↦ ?_, fun ⟨hu2, hv, hu⟩ ↦ ?_⟩
    · rw [qTwoBounded_eq_coordUV_of_mem_branchEdge1 hσ₁ hσ₂ hρ 0 hxE] at hq
      have hcoord := (mem_branchEdge1_iff_coordUV hσ₁ hσ₂ hρ 0 x).mp hxE
      simp only [h0, h1, zero_div, neg_zero, mul_zero, zero_mul, add_zero, sub_zero,
        zero_pow two_ne_zero] at hq hcoord
      exact ⟨hq, hcoord.1, hcoord.2⟩
    · have hxE : x ∈ branchEdge1 σ₁ σ₂ ρ := (mem_branchEdge1_iff_coordUV hσ₁ hσ₂ hρ 0 x).mpr (by
        simp only [h0, h1, zero_div, neg_zero, mul_zero, add_zero]; exact ⟨hv, hu⟩)
      rw [qTwoBounded_eq_coordUV_of_mem_branchEdge1 hσ₁ hσ₂ hρ 0 hxE]
      simp only [h0, zero_div, zero_pow two_ne_zero, sub_zero, mul_zero, zero_mul]
      exact ⟨hu2, hxE⟩
  have hmeas_S : MeasurableSet {p : ℝ × ℝ | p.2 ^ 2 ≤ t ∧ p.1 ≤ 0 ∧ 0 < p.2} :=
    (measurableSet_le (measurable_snd.pow_const 2) measurable_const).inter
      ((measurableSet_le measurable_fst measurable_const).inter
        (measurableSet_lt measurable_const measurable_snd))
  have hprod_eq : {p : ℝ × ℝ | p.2 ^ 2 ≤ t ∧ p.1 ≤ 0 ∧ 0 < p.2} =
      Set.Iic (0 : ℝ) ×ˢ Set.Ioc (0 : ℝ) √t := by
    ext p; simp only [mem_ofPred_eq, mem_prod, mem_Iic, mem_Ioc]
    exact ⟨fun ⟨hu2, hv, hu⟩ ↦ ⟨hv, hu, by rw [← Real.sqrt_sq hu.le]; exact Real.sqrt_le_sqrt hu2⟩,
      fun ⟨hv, hu0, hus⟩ ↦ ⟨by rw [← Real.sq_sqrt ht]; exact sq_le_sq' (by linarith) hus, hv, hu0⟩⟩
  rw [branchProbE1_apply, hset, ← map_measureReal_apply hm_pair hmeas_S,
    map_coordVU hσ₁ hσ₂ hρ 0, hprod_eq, measureReal_prod_prod, ← cdf_eq_real,
    cdf_gaussianReal_self 0 one_ne_zero,
    Measure.measureReal_Ioc_eq_cdf_sub _ (Real.sqrt_nonneg t),
    cdf_gaussianReal_self 0 one_ne_zero, cdf_chiSquaredMeasure_one_of_nonneg ht]; ring

private lemma branchProbE2_zero_eq {σ₁ σ₂ ρ : ℝ} (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂) (hρ : |ρ| < 1)
    {t : ℝ} (ht : 0 ≤ t) :
    branchProbE2 σ₁ σ₂ ρ 0 t = (1 / 4 : ℝ) * cdf (chiSquaredMeasure 1) t := by
  have hswap0 : swapCoord2 (0 : EuclideanSpace ℝ (Fin 2)) = 0 := by ext i; fin_cases i <;> simp
  rw [← branchProbE1_swap hσ₁ hσ₂ hρ 0 t, hswap0, branchProbE1_zero_eq hσ₂ hσ₁ hρ ht]

/-- Boundary exactness at `μ = 0` (Self–Liang Case 7) for all `t ≥ 0`. -/
theorem mmTwoBoundedCDF_zero {σ₁ σ₂ ρ : ℝ} (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂) (hρ : |ρ| < 1)
    {t : ℝ} (ht : 0 ≤ t) :
    mmTwoBoundedCDF σ₁ σ₂ ρ 0 t =
      cdf ((multivariateGaussian 0 (bivarCov σ₁ σ₂ ρ)).map (qTwoBounded σ₁ σ₂ ρ 0)) t := by
  have hmI : mmTwoBoundedMeanI σ₁ σ₂ 0 = 2 := by simp; norm_num
  have hvI : mmTwoBoundedVarI σ₁ σ₂ 0 = 4 := by simp; norm_num
  have hmE1 : mmTwoBoundedMeanE1 σ₁ σ₂ ρ 0 = 1 := by simp
  have hvE1 : mmTwoBoundedVarE1 σ₁ σ₂ ρ 0 = 2 := by simp; norm_num
  have hmE2 : mmTwoBoundedMeanE2 σ₁ σ₂ ρ 0 = 1 := by simp
  have hvE2 : mmTwoBoundedVarE2 σ₁ σ₂ ρ 0 = 2 := by simp; norm_num
  rw [mmTwoBoundedCDF_apply, mmShiftedChiSqCDF_of_le ht,
    mmShiftedChiSqCDF_of_le (by simpa using ht), mmShiftedChiSqCDF_of_le (by simpa using ht),
    hmI, hvI, hmE1, hvE1, hmE2, hvE2,
    cdf_qTwoBounded_eq_branch_sum hσ₁ hσ₂ hρ 0 t, branchProbI_zero_eq hσ₁ hσ₂ hρ t,
    branchProbE1_zero_eq hσ₁ hσ₂ hρ ht, branchProbE2_zero_eq hσ₁ hσ₂ hρ ht]
  simp only [mmDelta1_apply, mmDelta2_apply, mmGamma1_apply, mmGamma2_apply, mmScale_apply,
    mmDof_apply, PiLp.zero_apply, zero_div, neg_zero, mul_zero, add_zero,
    zero_pow two_ne_zero, sub_zero, cdf_gaussianReal_self 0 one_ne_zero]
  norm_num

private lemma measureReal_coord_zero_le_eq {σ₁ σ₂ ρ : ℝ} (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂)
    (hρ : |ρ| < 1) (μ : EuclideanSpace ℝ (Fin 2)) :
    (multivariateGaussian μ (bivarCov σ₁ σ₂ ρ)).real {x | x 0 ≤ 0} =
      cdf (gaussianReal 0 1) (-μ 0 / σ₁) := by
  have hset : {x : EuclideanSpace ℝ (Fin 2) | x 0 ≤ 0} =
      coordV σ₁ μ ⁻¹' Set.Iic (-μ 0 / σ₁) := by
    ext x; simp only [mem_ofPred_eq, mem_preimage, mem_Iic, coordV_apply]
    rw [div_le_div_iff_of_pos_right hσ₁]; exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  have hmarg : (multivariateGaussian μ (bivarCov σ₁ σ₂ ρ)).map (coordV σ₁ μ) =
      gaussianReal 0 1 := by
    have hcomp : coordV σ₁ μ = Prod.fst ∘ fun x ↦ (coordV σ₁ μ x, coordU σ₁ σ₂ ρ μ x) := rfl
    rw [hcomp, ← Measure.map_map measurable_fst
      ((measurable_coordV σ₁ μ).prodMk (measurable_coordU σ₁ σ₂ ρ μ)),
      map_coordVU hσ₁ hσ₂ hρ μ, Measure.map_fst_prod, measure_univ, one_smul]
  rw [hset, ← map_measureReal_apply (measurable_coordV σ₁ μ) measurableSet_Iic, hmarg, cdf_eq_real]

private lemma tendsto_measureReal_branchInterior_atTop {σ₁ σ₂ ρ : ℝ} (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂)
    (hρ : |ρ| < 1) {μ : ℕ → EuclideanSpace ℝ (Fin 2)}
    (hμ₀ : Tendsto (fun n ↦ μ n 0) atTop atTop)
    (hμ₁ : Tendsto (fun n ↦ μ n 1) atTop atTop) :
    Tendsto (fun n ↦ (multivariateGaussian (μ n) (bivarCov σ₁ σ₂ ρ)).real branchInterior)
      atTop (nhds 1) := by
  have hc0 : Tendsto (fun n ↦ cdf (gaussianReal 0 1) (-μ n 0 / σ₁)) atTop (nhds 0) :=
    (tendsto_cdf_atBot (gaussianReal 0 1)).comp
      ((tendsto_neg_atTop_atBot.comp hμ₀).atBot_div_const hσ₁)
  have hc1 : Tendsto (fun n ↦ cdf (gaussianReal 0 1) (-μ n 1 / σ₂)) atTop (nhds 0) :=
    (tendsto_cdf_atBot (gaussianReal 0 1)).comp
      ((tendsto_neg_atTop_atBot.comp hμ₁).atBot_div_const hσ₂)
  have hcompl_le : ∀ n,
      (multivariateGaussian (μ n) (bivarCov σ₁ σ₂ ρ)).real branchInteriorᶜ ≤
        cdf (gaussianReal 0 1) (-μ n 0 / σ₁) + cdf (gaussianReal 0 1) (-μ n 1 / σ₂) := fun n ↦ by
    have hm1 : MeasurableSet {x : EuclideanSpace ℝ (Fin 2) | x 0 ≤ 0} :=
      measurableSet_le (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).measurable measurable_const
    have h1 : (multivariateGaussian (μ n) (bivarCov σ₁ σ₂ ρ)).real {x | x 1 ≤ 0} =
        cdf (gaussianReal 0 1) (-μ n 1 / σ₂) := by
      have hpre : {x : EuclideanSpace ℝ (Fin 2) | x 1 ≤ 0} =
          swapCoord2 ⁻¹' {x : EuclideanSpace ℝ (Fin 2) | x 0 ≤ 0} := by ext x; simp
      rw [hpre, ← map_measureReal_apply measurable_swapCoord2 hm1,
        map_swapCoord2_multivariateGaussian hσ₁ hσ₂ hρ (μ n),
        measureReal_coord_zero_le_eq hσ₂ hσ₁ hρ]; simp
    calc (multivariateGaussian (μ n) (bivarCov σ₁ σ₂ ρ)).real branchInteriorᶜ
      _ ≤ (multivariateGaussian (μ n) (bivarCov σ₁ σ₂ ρ)).real
            ({x | x 0 ≤ 0} ∪ {x | x 1 ≤ 0}) := measureReal_mono fun x hx ↦ by
              simp only [mem_compl_iff, mem_branchInterior_iff, not_and_or, not_lt] at hx; exact hx
      _ ≤ (multivariateGaussian (μ n) (bivarCov σ₁ σ₂ ρ)).real {x | x 0 ≤ 0} +
            (multivariateGaussian (μ n) (bivarCov σ₁ σ₂ ρ)).real {x | x 1 ≤ 0} :=
          measureReal_union_le _ _
      _ = cdf (gaussianReal 0 1) (-μ n 0 / σ₁) + cdf (gaussianReal 0 1) (-μ n 1 / σ₂) := by
          rw [measureReal_coord_zero_le_eq hσ₁ hσ₂ hρ, h1]
  have hcompl_tendsto : Tendsto
      (fun n ↦ (multivariateGaussian (μ n) (bivarCov σ₁ σ₂ ρ)).real branchInteriorᶜ)
      atTop (nhds 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (by simpa using hc0.add hc1)
      (fun _ ↦ measureReal_nonneg) hcompl_le
  have h1 := (tendsto_const_nhds (x := (1 : ℝ))).sub hcompl_tendsto
  rw [sub_zero] at h1
  exact h1.congr fun n ↦ by rw [probReal_compl_eq_one_sub measurableSet_branchInterior]; ring

/-- Deep-interior convergence (`μ n 0 → ∞` and `μ n 1 → ∞`): `mmTwoBoundedCDF σ₁ σ₂ ρ (μ n) t`
converges to `cdf (chiSquaredMeasure 2) t` (Wilks' theorem). -/
theorem tendsto_mmTwoBoundedCDF_atTop {σ₁ σ₂ ρ : ℝ} (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂)
    (hρ : |ρ| < 1) {μ : ℕ → EuclideanSpace ℝ (Fin 2)}
    (hμ₀ : Tendsto (fun n ↦ μ n 0) atTop atTop)
    (hμ₁ : Tendsto (fun n ↦ μ n 1) atTop atTop) (t : ℝ) :
    Tendsto (fun n ↦ mmTwoBoundedCDF σ₁ σ₂ ρ (μ n) t) atTop
      (nhds (cdf (chiSquaredMeasure 2) t)) := by
  have hd1 : Tendsto (fun n ↦ mmDelta1 σ₁ (μ n)) atTop atTop := hμ₀.atTop_div_const hσ₁
  have hd2 : Tendsto (fun n ↦ mmDelta2 σ₂ (μ n)) atTop atTop := hμ₁.atTop_div_const hσ₂
  have hmI : Tendsto (fun n ↦ mmTwoBoundedMeanI σ₁ σ₂ (μ n)) atTop (nhds 2) := by
    have h := (tendsto_meanBlockA_atTop.comp hd1).add (tendsto_meanBlockA_atTop.comp hd2)
    norm_num at h; exact h.congr fun n ↦ (mmTwoBoundedMeanI_apply σ₁ σ₂ (μ n)).symm
  have hvI : Tendsto (fun n ↦ mmTwoBoundedVarI σ₁ σ₂ (μ n)) atTop (nhds 4) := by
    have h := (tendsto_varBlockA_atTop.comp hd1).add (tendsto_varBlockA_atTop.comp hd2)
    norm_num at h; exact h.congr fun n ↦ (mmTwoBoundedVarI_apply σ₁ σ₂ (μ n)).symm
  have hwI := tendsto_measureReal_branchInterior_atTop hσ₁ hσ₂ hρ hμ₀ hμ₁
  have hI_term := tendsto_mmShiftedChiSqCDF_interior hwI hmI hvI
    (fun n ↦ mmTwoBoundedMeanI_pos σ₁ σ₂ (μ n)) (fun n ↦ mmTwoBoundedVarI_pos σ₁ σ₂ (μ n)) t
  have hE1_term := tendsto_mmShiftedChiSqCDF_edge_zero
    ((tendsto_cdf_atBot (gaussianReal 0 1)).comp (tendsto_neg_atTop_atBot.comp hd1))
    (fun _ ↦ cdf_nonneg _ _) (fun _ ↦ ⟨cdf_nonneg _ _, cdf_le_one _ _⟩)
    (w₂ := fun n ↦ cdf (gaussianReal 0 1) (mmGamma1 σ₁ σ₂ ρ (μ n)))
    (m := fun n ↦ mmTwoBoundedMeanE1 σ₁ σ₂ ρ (μ n))
    (v := fun n ↦ mmTwoBoundedVarE1 σ₁ σ₂ ρ (μ n)) (s := fun n ↦ (mmDelta1 σ₁ (μ n)) ^ 2) t
  have hE2_term := tendsto_mmShiftedChiSqCDF_edge_zero
    ((tendsto_cdf_atBot (gaussianReal 0 1)).comp (tendsto_neg_atTop_atBot.comp hd2))
    (fun _ ↦ cdf_nonneg _ _) (fun _ ↦ ⟨cdf_nonneg _ _, cdf_le_one _ _⟩)
    (w₂ := fun n ↦ cdf (gaussianReal 0 1) (mmGamma2 σ₁ σ₂ ρ (μ n)))
    (m := fun n ↦ mmTwoBoundedMeanE2 σ₁ σ₂ ρ (μ n))
    (v := fun n ↦ mmTwoBoundedVarE2 σ₁ σ₂ ρ (μ n)) (s := fun n ↦ (mmDelta2 σ₂ (μ n)) ^ 2) t
  have h0_term : Tendsto (fun n ↦ branchProb0 σ₁ σ₂ ρ (μ n) t) atTop (nhds 0) := by
    have hcompl : Tendsto
        (fun n ↦ (multivariateGaussian (μ n) (bivarCov σ₁ σ₂ ρ)).real branchInteriorᶜ)
        atTop (nhds 0) := by
      have hsub := (tendsto_const_nhds (x := (1 : ℝ))).sub hwI
      rw [sub_self] at hsub
      exact hsub.congr fun n ↦ (probReal_compl_eq_one_sub measurableSet_branchInterior).symm
    refine squeeze_zero (fun _ ↦ by rw [branchProb0_apply]; exact measureReal_nonneg)
      (fun n ↦ by
        rw [branchProb0_apply]
        exact measureReal_mono fun x hx ↦
          Set.disjoint_right.mp (disjoint_branchInterior_branchCorner hσ₁ hσ₂ hρ) hx.2)
      hcompl
  simpa using ((hI_term.add hE1_term).add hE2_term).add h0_term

end Papers.arxiv_2610_28235
