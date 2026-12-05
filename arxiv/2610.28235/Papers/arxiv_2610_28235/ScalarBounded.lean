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

public import PaperLib.Probability.Distributions.UniformSphere
public import Mathlib.Basic.Real.Basic
public import Mathlib.Probability.CDF
public import Mathlib.Probability.Distributions.Gaussian.Real
public import TauCeti.Probability.Distributions.ChiSquared.Basic
public import TauCeti.Probability.Distributions.Uniform.Basic

import Mathlib.Analysis.Real.Pi.Bounds
import TauCeti.Probability.Cdf
import TauCeti.Probability.Distributions.Gaussian.Basic
import TauCeti.Probability.Distributions.Gaussian.Cdf
import TauCeti.Probability.Distributions.Gaussian.ChiSquared

/-!
# Bounded Scalar Normal Mean: MLE, Exact Wu–Neale Distribution, and Calibration

This module formalizes the bounded scalar normal model and the standardized branch function `B_δ`
from Reiersrud–Bertinelli Salucci–De Bin–Brazzale (*Likelihood-Based Confidence Curves for Bounded
Parameters*, `arXiv:2610.28235v1`), working under standard Lean axioms on canonical `Mathlib`,
`TauCeti`, and `PaperLib` carriers.

## Main declarations

* `mleOneDim`, `isMinOn_mleOneDim`, `isMinOn_mleOneDim_iff`: constrained MLE `max 0 x` on `[0, ∞)`
  and its unique optimality.
* `branchB`, `branchB_nonneg`, `branchB_eq_zero_iff`, `continuous_branchB`: standardized bounded
  branch contribution `B_δ(v)`.
* `qOneDim`, `qOneDim_eq_branchB`, `map_qOneDim_eq_map_branchB`: bounded likelihood ratio
  statistic and its standardization to `gaussianReal 0 1`.
* `map_qOneDim_boundary`, `cdf_map_qOneDim_boundary`: Chernoff's 1954 boundary law
  `(1 / 2) • χ²_0 + (1 / 2) • χ²_1` at `μ = 0`.
* `wuNealeCDF`, `cdf_map_qOneDim`, `continuous_wuNealeCDF`, `hasLaw_wuNealeCDF_comp`,
  `measureReal_wuNealeCDF_comp_le`: Wu–Neale (2012) / Cowan (2011) exact piecewise CDF, continuity
  for `δ > 0`, and exact `U(0, 1)` calibration.
* `tendsto_wuNealeCDF_atTop`: deep-interior convergence to `χ²_1` as `δ → ∞`.
* `naive68CI_neg_one_empty`, `zero_mem_wuNeale68CI_neg_one`: Mandelkern's empty-interval contrast
  at `x = -1, σ = 1` using a proved polynomial lower bound `(0.84 : ℝ) < Φ(1)`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory TauCeti.Probability Set Filter
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2610_28235

/-! ### 1. Constrained Scalar Maximum Likelihood Estimator -/

/-- Constrained MLE `max 0 x` for a normal mean restricted to `[0, ∞)`. -/
def mleOneDim (x : ℝ) : ℝ := max 0 x

/-- Unapplied definitional equality for `mleOneDim`. -/
theorem mleOneDim_def : mleOneDim = fun x : ℝ ↦ max 0 x := (rfl)

/-- Pointwise evaluation lemma for `mleOneDim`. -/
@[simp] theorem mleOneDim_apply (x : ℝ) : mleOneDim x = max 0 x := (rfl)

/-- The constrained scalar MLE is always nonnegative. -/
theorem mleOneDim_nonneg (x : ℝ) : 0 ≤ mleOneDim x := le_max_left 0 x

/-- The constrained scalar MLE takes values in `[0, ∞)`. -/
theorem mleOneDim_mem_Ici (x : ℝ) : mleOneDim x ∈ Set.Ici (0 : ℝ) := mleOneDim_nonneg x

/-- For `x ≥ 0`, the constrained scalar MLE coincides with `x`. -/
theorem mleOneDim_of_nonneg {x : ℝ} (hx : 0 ≤ x) : mleOneDim x = x := max_eq_right hx

/-- For `x ≤ 0`, the constrained scalar MLE projects onto the boundary `0`. -/
theorem mleOneDim_of_nonpos {x : ℝ} (hx : x ≤ 0) : mleOneDim x = 0 := max_eq_left hx

/-- Continuity of `mleOneDim`. -/
@[continuity, fun_prop]
theorem continuous_mleOneDim : Continuous mleOneDim := continuous_const.max continuous_id

/-- Measurability of `mleOneDim`. -/
@[fun_prop]
theorem measurable_mleOneDim : Measurable mleOneDim := continuous_mleOneDim.measurable

/-- Optimality of `mleOneDim x`: for every `m ≥ 0`, `(x - mleOneDim x) ^ 2 ≤ (x - m) ^ 2`. -/
theorem sq_sub_mleOneDim_le (x : ℝ) {m : ℝ} (hm : 0 ≤ m) :
    (x - mleOneDim x) ^ 2 ≤ (x - m) ^ 2 := by
  rcases le_total 0 x with hx | hx
  · rw [mleOneDim_of_nonneg hx, sub_self, zero_pow two_ne_zero]; exact sq_nonneg _
  · rw [mleOneDim_of_nonpos hx, sub_zero]; nlinarith [sq_nonneg m]

/-- Uniqueness of the constrained quadratic minimizer on `[0, ∞)`. -/
theorem sq_sub_mleOneDim_eq_iff (x : ℝ) {m : ℝ} (hm : 0 ≤ m) :
    (x - m) ^ 2 = (x - mleOneDim x) ^ 2 ↔ m = mleOneDim x := by
  refine ⟨fun heq ↦ ?_, fun h ↦ by rw [h]⟩
  rcases le_or_gt 0 x with hx | hx
  · rw [mleOneDim_of_nonneg hx, sub_self, zero_pow two_ne_zero] at heq
    rw [mleOneDim_of_nonneg hx]; linarith [sq_eq_zero_iff.mp heq]
  · rw [mleOneDim_of_nonpos hx.le] at heq ⊢; rw [sub_zero] at heq
    have hfac : m * (m - 2 * x) = 0 := by linarith
    rcases mul_eq_zero.mp hfac with hm0 | _
    · exact hm0
    · exfalso; linarith

/-- `mleOneDim x` minimizes `m ↦ (x - m) ^ 2` over `Set.Ici 0`. -/
theorem isMinOn_mleOneDim (x : ℝ) :
    IsMinOn (fun m : ℝ ↦ (x - m) ^ 2) (Set.Ici 0) (mleOneDim x) :=
  fun _ hm ↦ sq_sub_mleOneDim_le x hm

/-- `mleOneDim x` is the unique minimizer of `m ↦ (x - m) ^ 2` on `Set.Ici 0`. -/
theorem isMinOn_mleOneDim_iff (x : ℝ) {m : ℝ} (hm : 0 ≤ m) :
    IsMinOn (fun t : ℝ ↦ (x - t) ^ 2) (Set.Ici 0) m ↔ m = mleOneDim x :=
  ⟨fun hmin ↦ (sq_sub_mleOneDim_eq_iff x hm).mp
    (le_antisymm (hmin (mleOneDim_mem_Ici x)) (sq_sub_mleOneDim_le x hm)),
    fun h ↦ h ▸ isMinOn_mleOneDim x⟩

/-! ### 2. Standardized Bounded Branch Function `B_δ` -/

/-- The standardized bounded likelihood-ratio contribution `B_δ(v)` equal to `v ^ 2` when
`v > -δ` and `-δ ^ 2 - 2 * δ * v` when `v ≤ -δ`. -/
def branchB (δ v : ℝ) : ℝ := if -δ < v then v ^ 2 else -δ ^ 2 - 2 * δ * v

/-- Unapplied definitional equality for `branchB`. -/
theorem branchB_def :
    branchB = fun δ v : ℝ ↦ if -δ < v then v ^ 2 else -δ ^ 2 - 2 * δ * v := (rfl)

/-- Pointwise evaluation lemma for `branchB`. -/
@[simp] theorem branchB_apply (δ v : ℝ) :
    branchB δ v = if -δ < v then v ^ 2 else -δ ^ 2 - 2 * δ * v := (rfl)

/-- On the interior branch `v > -δ`, `branchB δ v = v ^ 2`. -/
theorem branchB_of_gt {δ v : ℝ} (hv : -δ < v) : branchB δ v = v ^ 2 := by simp [hv]

/-- On the boundary branch `v ≤ -δ`, `branchB δ v = -δ ^ 2 - 2 * δ * v`. -/
theorem branchB_of_le {δ v : ℝ} (hv : v ≤ -δ) : branchB δ v = -δ ^ 2 - 2 * δ * v := by
  simp [not_lt.mpr hv]

/-- At the threshold `v = -δ`, both pieces of `branchB δ` equal `δ ^ 2`. -/
theorem branchB_neg_self (δ : ℝ) : branchB δ (-δ) = δ ^ 2 := by
  rw [branchB_of_le le_rfl]; ring

/-- On the boundary `δ = 0`, `branchB 0 v` vanishes for `v ≤ 0` and equals `v ^ 2` for `v > 0`. -/
theorem branchB_zero_left (v : ℝ) : branchB 0 v = if 0 < v then v ^ 2 else 0 := by
  simp [branchB_apply]

/-- For `δ ≥ 0`, `branchB δ v` is always nonnegative. -/
theorem branchB_nonneg {δ : ℝ} (hδ : 0 ≤ δ) (v : ℝ) : 0 ≤ branchB δ v := by
  by_cases hv : -δ < v
  · rw [branchB_of_gt hv]; exact sq_nonneg v
  · have := not_lt.mp hv; rw [branchB_of_le this]; nlinarith

/-- On the boundary branch `v ≤ -δ` with `δ ≥ 0`, `branchB δ v` is at least `δ ^ 2`. -/
theorem branchB_ge_sq_of_le {δ v : ℝ} (hδ : 0 ≤ δ) (hv : v ≤ -δ) : δ ^ 2 ≤ branchB δ v := by
  rw [branchB_of_le hv]; nlinarith

/-- For strictly positive `δ > 0`, `branchB δ v = 0` if and only if `v = 0`. -/
theorem branchB_eq_zero_iff {δ : ℝ} (hδ : 0 < δ) (v : ℝ) : branchB δ v = 0 ↔ v = 0 := by
  by_cases hv : -δ < v
  · rw [branchB_of_gt hv, sq_eq_zero_iff]
  · have hpos : 0 < branchB δ v :=
      lt_of_lt_of_le (sq_pos_of_pos hδ) (branchB_ge_sq_of_le hδ.le (not_lt.mp hv))
    exact iff_of_false hpos.ne' (by linarith)

/-- Continuity of `branchB δ` everywhere on `ℝ` (including the gluing point `v = -δ`). -/
@[continuity, fun_prop]
theorem continuous_branchB (δ : ℝ) : Continuous (branchB δ) := by
  have heq : branchB δ = fun v ↦ if -δ ≤ v then v ^ 2 else -δ ^ 2 - 2 * δ * v := by
    ext v; by_cases hv : -δ < v
    · rw [branchB_of_gt hv, ite_eq_left hv.le]
    · rcases eq_or_lt_of_le (not_lt.mp hv) with rfl | hlt
      · rw [branchB_neg_self, ite_eq_left le_rfl]; ring
      · rw [branchB_of_le hlt.le, ite_eq_right (not_le.mpr hlt)]
  rw [heq]
  exact Continuous.if_le (by fun_prop) (by fun_prop) continuous_const continuous_id
    fun v hv ↦ by rw [← hv]; ring

/-- Continuity of `branchB δ` at the branch threshold `-δ`. -/
theorem continuousAt_branchB_neg_self (δ : ℝ) : ContinuousAt (branchB δ) (-δ) :=
  (continuous_branchB δ).continuousAt

/-- Measurability of `branchB δ`. -/
@[fun_prop]
theorem measurable_branchB (δ : ℝ) : Measurable (branchB δ) := (continuous_branchB δ).measurable

private theorem preimage_branchB_zero_Iic {t : ℝ} (ht : 0 ≤ t) :
    branchB 0 ⁻¹' Set.Iic t = Set.Iic √t := by
  ext v; simp only [mem_preimage, mem_Iic, branchB_zero_left]
  by_cases hv : 0 < v
  · rw [ite_eq_left hv]
    exact ⟨fun h ↦ by rw [← Real.sqrt_sq hv.le]; exact Real.sqrt_le_sqrt h,
      fun h ↦ (sq_le_sq' (by linarith) h).trans (Real.sq_sqrt ht).le⟩
  · rw [ite_eq_right hv]; simp [ht, (not_lt.mp hv).trans (Real.sqrt_nonneg t)]

private theorem preimage_branchB_Iic_of_lt_sq {δ t : ℝ} (hδ : 0 < δ) (ht0 : 0 ≤ t)
    (htd : t < δ ^ 2) : branchB δ ⁻¹' Set.Iic t = Set.Icc (-√t) √t := by
  have hsqrt_lt : √t < δ := by rw [← Real.sqrt_sq hδ.le]; exact Real.sqrt_lt_sqrt ht0 htd
  ext v; simp only [mem_preimage, mem_Iic, mem_Icc]
  refine ⟨fun hb ↦ ?_, fun hv ↦ ?_⟩
  · by_cases hv : -δ < v
    · rw [branchB_of_gt hv] at hb; exact abs_le.mp (Real.abs_le_sqrt hb)
    · exfalso; linarith [branchB_ge_sq_of_le hδ.le (not_lt.mp hv)]
  · rw [branchB_of_gt (by linarith [hv.1]), ← Real.sq_sqrt ht0]; exact sq_le_sq' hv.1 hv.2

private theorem preimage_branchB_Iic_of_sq_le {δ t : ℝ} (hδ : 0 < δ) (htd : δ ^ 2 ≤ t) :
    branchB δ ⁻¹' Set.Iic t = Set.Icc (-(t + δ ^ 2) / (2 * δ)) √t := by
  have ht0 : 0 ≤ t := (sq_nonneg δ).trans htd
  have hδ_le : δ ≤ √t := by rw [← Real.sqrt_sq hδ.le]; exact Real.sqrt_le_sqrt htd
  have hleft : -(t + δ ^ 2) / (2 * δ) ≤ -δ := by rw [div_le_iff₀ (by positivity)]; nlinarith
  ext v; simp only [mem_preimage, mem_Iic, mem_Icc]
  refine ⟨fun hb ↦ ?_, fun hv ↦ ?_⟩
  · by_cases hv : -δ < v
    · rw [branchB_of_gt hv] at hb
      exact ⟨hleft.trans hv.le, (abs_le.mp (Real.abs_le_sqrt hb)).2⟩
    · have hvle := not_lt.mp hv; rw [branchB_of_le hvle] at hb
      exact ⟨(div_le_iff₀ (by positivity)).mpr (by linarith),
        hvle.trans (by linarith [Real.sqrt_nonneg t])⟩
  · by_cases hv_gt : -δ < v
    · rw [branchB_of_gt hv_gt, ← Real.sq_sqrt ht0]; exact sq_le_sq' (by linarith) hv.2
    · rw [branchB_of_le (not_lt.mp hv_gt)]
      have hmul := (div_le_iff₀ (by positivity)).mp hv.1; linarith

/-! ### 3. Bounded Scalar Likelihood Ratio Statistic `qOneDim` -/

/-- The bounded likelihood ratio statistic for `X ~ N(μ, σ ^ 2)` with `μ ∈ [0, ∞)`. -/
def qOneDim (μ σ x : ℝ) : ℝ := ((x - μ) ^ 2 - (x - mleOneDim x) ^ 2) / σ ^ 2

/-- Unapplied definitional equality for `qOneDim`. -/
theorem qOneDim_def :
    qOneDim = fun μ σ x : ℝ ↦ ((x - μ) ^ 2 - (x - mleOneDim x) ^ 2) / σ ^ 2 := (rfl)

/-- Pointwise evaluation lemma for `qOneDim`. -/
@[simp] theorem qOneDim_apply (μ σ x : ℝ) :
    qOneDim μ σ x = ((x - μ) ^ 2 - (x - mleOneDim x) ^ 2) / σ ^ 2 := (rfl)

/-- Nonnegativity of `qOneDim` for `μ ≥ 0`. -/
theorem qOneDim_nonneg {μ : ℝ} (hμ : 0 ≤ μ) (σ x : ℝ) : 0 ≤ qOneDim μ σ x := by
  rw [qOneDim_apply]; exact div_nonneg (sub_nonneg.mpr (sq_sub_mleOneDim_le x hμ)) (sq_nonneg σ)

/-- Continuity of `qOneDim μ σ`. -/
@[continuity, fun_prop]
theorem continuous_qOneDim (μ σ : ℝ) : Continuous (qOneDim μ σ) := by
  rw [show qOneDim μ σ = fun x ↦ ((x - μ) ^ 2 - (x - mleOneDim x) ^ 2) / σ ^ 2 from
    funext (qOneDim_apply μ σ)]; fun_prop

/-- Measurability of `qOneDim μ σ`. -/
@[fun_prop]
theorem measurable_qOneDim (μ σ : ℝ) : Measurable (qOneDim μ σ) :=
  (continuous_qOneDim μ σ).measurable

/-- Exact reduction of `qOneDim` to `branchB` in standardized coordinates `(x - μ) / σ`. -/
theorem qOneDim_eq_branchB {σ : ℝ} (hσ : 0 < σ) (μ x : ℝ) :
    qOneDim μ σ x = branchB (μ / σ) ((x - μ) / σ) := by
  have hcond : -(μ / σ) < (x - μ) / σ ↔ 0 < x := by
    rw [← neg_div, div_lt_div_iff_of_pos_right hσ]
    exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  by_cases hx : 0 < x
  · rw [qOneDim_apply, mleOneDim_of_nonneg hx.le, sub_self, zero_pow two_ne_zero, sub_zero,
      branchB_of_gt (hcond.mpr hx), div_pow]
  · rw [qOneDim_apply, mleOneDim_of_nonpos (not_lt.mp hx), sub_zero,
      branchB_of_le (not_lt.mp (mt hcond.mp hx))]; field_simp [hσ.ne']; ring

/-- Pushforward of `N(μ, σ ^ 2)` by `qOneDim μ σ` equals pushforward of `N(0, 1)` by
`branchB (μ / σ)`. -/
theorem map_qOneDim_eq_map_branchB (μ : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    (gaussianReal μ (NNReal.mk (σ ^ 2) (sq_nonneg σ))).map (qOneDim μ σ) =
      (gaussianReal 0 1).map (branchB (μ / σ)) := by
  have hcomp : qOneDim μ σ = branchB (μ / σ) ∘ fun x : ℝ ↦ (x - μ) / σ :=
    funext (qOneDim_eq_branchB hσ μ)
  have hstd : (gaussianReal μ (NNReal.mk (σ ^ 2) (sq_nonneg σ))).map (fun x : ℝ ↦ (x - μ) / σ) =
      gaussianReal 0 1 := by
    rw [show (fun x : ℝ ↦ (x - μ) / σ) = (· / σ) ∘ (· - μ) from rfl,
      ← Measure.map_map (by fun_prop) (by fun_prop), gaussianReal_map_sub_const, sub_self,
      gaussianReal_map_div_const, zero_div]
    congr 1; ext; simp [hσ.ne']
  rw [hcomp, ← Measure.map_map (measurable_branchB (μ / σ)) (by fun_prop), hstd]

/-! ### 4. Boundary Distribution (`μ = 0`, Chernoff 1954) -/

/-- Explicit formula for the CDF of `χ²_1` in terms of the standard normal CDF `Φ`. -/
theorem cdf_chiSquaredMeasure_one (t : ℝ) :
    cdf (chiSquaredMeasure 1) t = if t ≤ 0 then 0 else 2 * cdf (gaussianReal 0 1) √t - 1 := by
  have := isProbabilityMeasure_chiSquaredMeasure zero_le_one
  have : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
  rw [← gaussianReal_map_sq, Measure.cdf_map _ _ (by fun_prop)]
  by_cases ht : t ≤ 0
  · rw [ite_eq_left ht]
    rcases lt_or_eq_of_le ht with hlt | rfl
    · have hpre : (fun x : ℝ ↦ x ^ 2) ⁻¹' Set.Iic t = ∅ := Set.eq_empty_of_forall_notMem
        fun x hx ↦ not_le_of_gt hlt ((sq_nonneg x).trans hx)
      rw [hpre, measureReal_empty]
    · have hpre : (fun x : ℝ ↦ x ^ 2) ⁻¹' Set.Iic (0 : ℝ) = {0} := by ext x; simp
      rw [hpre, measureReal_def, measure_singleton, ENNReal.toReal_zero]
  · rw [ite_eq_right ht]
    have ht0 : 0 ≤ t := (not_le.mp ht).le
    have hpre : (fun x : ℝ ↦ x ^ 2) ⁻¹' Set.Iic t = Set.Icc (-√t) √t := by
      ext x; simp only [mem_preimage, mem_Iic, mem_Icc]
      exact ⟨fun hx ↦ abs_le.mp (Real.abs_le_sqrt hx), fun hx ↦ by
        rw [← Real.sq_sqrt ht0]; exact sq_le_sq' hx.1 hx.2⟩
    rw [hpre, ← measureReal_congr (Ioc_ae_eq_Icc (a := -√t) (b := √t)),
      Measure.measureReal_Ioc_eq_cdf_sub _ (by linarith [Real.sqrt_nonneg t]),
      cdf_gaussianReal_zero_one_neg]; ring

/-- On `[0, ∞)`, `cdf (chiSquaredMeasure 1) t = 2 * Φ(√t) - 1`. -/
theorem cdf_chiSquaredMeasure_one_of_nonneg {t : ℝ} (ht : 0 ≤ t) :
    cdf (chiSquaredMeasure 1) t = 2 * cdf (gaussianReal 0 1) √t - 1 := by
  rw [cdf_chiSquaredMeasure_one]; by_cases ht0 : t ≤ 0
  · obtain rfl : t = 0 := le_antisymm ht0 ht; simp [cdf_gaussianReal_self]
  · rw [ite_eq_right ht0]

/-- On `(-∞, 0]`, `cdf (chiSquaredMeasure 1) t = 0`. -/
theorem cdf_chiSquaredMeasure_one_of_nonpos {t : ℝ} (ht : t ≤ 0) :
    cdf (chiSquaredMeasure 1) t = 0 := by rw [cdf_chiSquaredMeasure_one, ite_eq_left ht]

private lemma isProbabilityMeasure_half_chiBar :
    IsProbabilityMeasure
      ((1 / 2 : ℝ≥0) • chiSquaredMeasure 0 + (1 / 2 : ℝ≥0) • chiSquaredMeasure 1) := by
  have := isProbabilityMeasure_chiSquaredMeasure le_rfl
  have := isProbabilityMeasure_chiSquaredMeasure zero_le_one
  refine ⟨?_⟩
  simp only [add_apply, FunLike.coe_smul, Pi.smul_apply, measure_univ]
  rw [ENNReal.smul_def, smul_eq_mul, mul_one, ← ENNReal.coe_add]; norm_num

/-- Explicit CDF of the 50-50 chi-bar-square mixture `(1 / 2) • χ²_0 + (1 / 2) • χ²_1`. -/
theorem cdf_half_chiSquared_zero_add_one (t : ℝ) :
    cdf ((1 / 2 : ℝ≥0) • chiSquaredMeasure 0 + (1 / 2 : ℝ≥0) • chiSquaredMeasure 1) t =
      (1 / 2 : ℝ) * (if 0 ≤ t then 1 else 0) + (1 / 2 : ℝ) * cdf (chiSquaredMeasure 1) t := by
  have := isProbabilityMeasure_half_chiBar
  have := isProbabilityMeasure_chiSquaredMeasure le_rfl
  have := isProbabilityMeasure_chiSquaredMeasure zero_le_one
  rw [cdf_eq_real, measureReal_def, add_apply, smul_apply, smul_apply, ENNReal.smul_def,
    ENNReal.smul_def, smul_eq_mul, smul_eq_mul,
    ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.coe_ne_top (measure_ne_top _ _))
      (ENNReal.mul_ne_top ENNReal.coe_ne_top (measure_ne_top _ _)),
    ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.coe_toReal, ← measureReal_def,
    ← measureReal_def, ← cdf_eq_real, ← cdf_eq_real, cdf_chiSquaredMeasure_zero]
  push_cast; ring

/-- Chernoff (1954) boundary distribution: at `μ = 0`, `qOneDim 0 σ` has law
`(1 / 2) • χ²_0 + (1 / 2) • χ²_1`. -/
theorem map_qOneDim_boundary {σ : ℝ} (hσ : 0 < σ) :
    (gaussianReal 0 (NNReal.mk (σ ^ 2) (sq_nonneg σ))).map (qOneDim 0 σ) =
      (1 / 2 : ℝ≥0) • chiSquaredMeasure 0 + (1 / 2 : ℝ≥0) • chiSquaredMeasure 1 := by
  rw [map_qOneDim_eq_map_branchB 0 hσ, zero_div]
  have : IsProbabilityMeasure ((gaussianReal 0 1).map (branchB 0)) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_branchB 0).aemeasurable).mpr inferInstance
  have := isProbabilityMeasure_half_chiBar
  apply Measure.eq_of_cdf; ext t
  rw [Measure.cdf_map _ _ (measurable_branchB 0).aemeasurable, cdf_half_chiSquared_zero_add_one]
  by_cases ht : 0 ≤ t
  · rw [preimage_branchB_zero_Iic ht, ← cdf_eq_real, ite_eq_left ht,
      cdf_chiSquaredMeasure_one_of_nonneg ht]; ring
  · have hpre : branchB 0 ⁻¹' Set.Iic t = ∅ := Set.eq_empty_of_forall_notMem
      fun v hv ↦ ht ((branchB_nonneg le_rfl v).trans hv)
    rw [hpre, measureReal_empty, ite_eq_right ht,
      cdf_chiSquaredMeasure_one_of_nonpos (not_le.mp ht).le]; ring

/-- Explicit boundary CDF at `μ = 0`. -/
theorem cdf_map_qOneDim_boundary {σ : ℝ} (hσ : 0 < σ) (t : ℝ) :
    cdf ((gaussianReal 0 (NNReal.mk (σ ^ 2) (sq_nonneg σ))).map (qOneDim 0 σ)) t =
      (1 / 2 : ℝ) * (if 0 ≤ t then 1 else 0) + (1 / 2 : ℝ) * cdf (chiSquaredMeasure 1) t := by
  rw [map_qOneDim_boundary hσ, cdf_half_chiSquared_zero_add_one]

/-! ### 5. Wu–Neale (2012) / Cowan (2011) Exact CDF and Uniform Calibration -/

/-- The exact Wu–Neale (2012) / Cowan (2011) CDF of `qOneDim μ σ` at standardized boundary
distance `δ = μ / σ` (extended to the Chernoff mixture at `δ = 0`). -/
def wuNealeCDF (δ t : ℝ) : ℝ :=
  if δ ≤ 0 then
    (1 / 2 : ℝ) * (if 0 ≤ t then 1 else 0) + (1 / 2 : ℝ) * cdf (chiSquaredMeasure 1) t
  else if t ≤ 0 then 0
  else if t < δ ^ 2 then cdf (chiSquaredMeasure 1) t
  else cdf (gaussianReal 0 1) √t - cdf (gaussianReal 0 1) (-(t + δ ^ 2) / (2 * δ))

/-- Unapplied definitional equality for `wuNealeCDF`. -/
theorem wuNealeCDF_def :
    wuNealeCDF = fun δ t : ℝ ↦
      if δ ≤ 0 then
        (1 / 2 : ℝ) * (if 0 ≤ t then 1 else 0) + (1 / 2 : ℝ) * cdf (chiSquaredMeasure 1) t
      else if t ≤ 0 then 0
      else if t < δ ^ 2 then cdf (chiSquaredMeasure 1) t
      else cdf (gaussianReal 0 1) √t - cdf (gaussianReal 0 1) (-(t + δ ^ 2) / (2 * δ)) := (rfl)

/-- Pointwise evaluation lemma for `wuNealeCDF`. -/
@[simp] theorem wuNealeCDF_apply (δ t : ℝ) :
    wuNealeCDF δ t =
      if δ ≤ 0 then
        (1 / 2 : ℝ) * (if 0 ≤ t then 1 else 0) + (1 / 2 : ℝ) * cdf (chiSquaredMeasure 1) t
      else if t ≤ 0 then 0
      else if t < δ ^ 2 then cdf (chiSquaredMeasure 1) t
      else cdf (gaussianReal 0 1) √t - cdf (gaussianReal 0 1) (-(t + δ ^ 2) / (2 * δ)) := (rfl)

/-- Boundary evaluation of `wuNealeCDF` at `δ = 0`. -/
theorem wuNealeCDF_zero_left (t : ℝ) :
    wuNealeCDF 0 t =
      (1 / 2 : ℝ) * (if 0 ≤ t then 1 else 0) + (1 / 2 : ℝ) * cdf (chiSquaredMeasure 1) t := by
  simp

/-- For `δ > 0` and `t ≤ 0`, `wuNealeCDF δ t = 0`. -/
theorem wuNealeCDF_of_nonpos {δ : ℝ} (hδ : 0 < δ) {t : ℝ} (ht : t ≤ 0) :
    wuNealeCDF δ t = 0 := by simp [not_le.mpr hδ, ht]

/-- For `δ > 0` and `0 < t < δ ^ 2`, `wuNealeCDF δ t = cdf (chiSquaredMeasure 1) t`. -/
theorem wuNealeCDF_of_pos_of_lt_sq {δ : ℝ} (hδ : 0 < δ) {t : ℝ} (ht0 : 0 < t)
    (htd : t < δ ^ 2) : wuNealeCDF δ t = cdf (chiSquaredMeasure 1) t := by
  simp [not_le.mpr hδ, not_le.mpr ht0, htd]

/-- For `δ > 0` and `t ≥ δ ^ 2`, `wuNealeCDF δ t = Φ(√t) - Φ(-(t + δ ^ 2) / (2 * δ))`. -/
theorem wuNealeCDF_of_sq_le {δ : ℝ} (hδ : 0 < δ) {t : ℝ} (htd : δ ^ 2 ≤ t) :
    wuNealeCDF δ t =
      cdf (gaussianReal 0 1) √t - cdf (gaussianReal 0 1) (-(t + δ ^ 2) / (2 * δ)) := by
  have ht0 : 0 < t := lt_of_lt_of_le (sq_pos_of_pos hδ) htd
  simp [not_le.mpr hδ, not_le.mpr ht0, not_lt.mpr htd]

/-- Continuity matching at the knot `t = δ ^ 2` for `δ > 0`. -/
theorem wuNealeCDF_eq_chiSquared_at_sq {δ : ℝ} (hδ : 0 < δ) :
    wuNealeCDF δ (δ ^ 2) = cdf (chiSquaredMeasure 1) (δ ^ 2) := by
  rw [wuNealeCDF_of_sq_le hδ le_rfl, Real.sqrt_sq hδ.le,
    show -(δ ^ 2 + δ ^ 2) / (2 * δ) = -δ by field_simp [hδ.ne']; ring,
    cdf_gaussianReal_zero_one_neg, cdf_chiSquaredMeasure_one_of_nonneg (sq_nonneg δ),
    Real.sqrt_sq hδ.le]; ring

/-- For `δ > 0` and any `t < δ ^ 2`, `wuNealeCDF δ t = cdf (chiSquaredMeasure 1) t`. -/
theorem wuNealeCDF_eq_chiSquared_of_sq_lt {δ t : ℝ} (hδ : 0 < δ) (htd : t < δ ^ 2) :
    wuNealeCDF δ t = cdf (chiSquaredMeasure 1) t := by
  by_cases ht0 : t ≤ 0
  · rw [wuNealeCDF_of_nonpos hδ ht0, cdf_chiSquaredMeasure_one_of_nonpos ht0]
  · exact wuNealeCDF_of_pos_of_lt_sq hδ (not_le.mp ht0) htd

/-- Exact CDF of `qOneDim μ σ` under `X ~ N(μ, σ ^ 2)` for all `μ ≥ 0` and `σ > 0`. -/
theorem cdf_map_qOneDim {μ σ : ℝ} (hμ : 0 ≤ μ) (hσ : 0 < σ) (t : ℝ) :
    cdf ((gaussianReal μ (NNReal.mk (σ ^ 2) (sq_nonneg σ))).map (qOneDim μ σ)) t =
      wuNealeCDF (μ / σ) t := by
  rcases eq_or_lt_of_le hμ with rfl | hμpos
  · rw [cdf_map_qOneDim_boundary hσ, zero_div, wuNealeCDF_zero_left]
  · set δ := μ / σ; have hδ : 0 < δ := div_pos hμpos hσ
    have : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
    rw [map_qOneDim_eq_map_branchB μ hσ, Measure.cdf_map _ _ (measurable_branchB δ).aemeasurable]
    by_cases ht0 : t ≤ 0
    · rw [wuNealeCDF_of_nonpos hδ ht0]
      rcases lt_or_eq_of_le ht0 with htneg | rfl
      · have hpre : branchB δ ⁻¹' Set.Iic t = ∅ := Set.eq_empty_of_forall_notMem
          fun v hv ↦ not_le_of_gt htneg ((branchB_nonneg hδ.le v).trans hv)
        rw [hpre, measureReal_empty]
      · have hpre : branchB δ ⁻¹' Set.Iic (0 : ℝ) = {0} := by
          ext v; simp only [mem_preimage, mem_Iic, mem_singleton_iff]
          exact ⟨fun hv ↦ (branchB_eq_zero_iff hδ v).mp
              (le_antisymm hv (branchB_nonneg hδ.le v)),
            fun hv ↦ by simp only [hv]; exact ((branchB_eq_zero_iff hδ 0).mpr rfl).le⟩
        rw [hpre, measureReal_def, measure_singleton, ENNReal.toReal_zero]
    · have htpos : 0 < t := not_le.mp ht0
      by_cases htd : t < δ ^ 2
      · rw [wuNealeCDF_of_pos_of_lt_sq hδ htpos htd,
          preimage_branchB_Iic_of_lt_sq hδ htpos.le htd,
          ← measureReal_congr (Ioc_ae_eq_Icc (a := -√t) (b := √t)),
          Measure.measureReal_Ioc_eq_cdf_sub _ (by linarith [Real.sqrt_nonneg t]),
          cdf_gaussianReal_zero_one_neg, cdf_chiSquaredMeasure_one_of_nonneg htpos.le]; ring
      · have hsq : δ ^ 2 ≤ t := not_lt.mp htd
        have hle : -(t + δ ^ 2) / (2 * δ) ≤ √t :=
          (div_nonpos_of_nonpos_of_nonneg (by nlinarith) (by positivity)).trans
            (Real.sqrt_nonneg t)
        rw [wuNealeCDF_of_sq_le hδ hsq, preimage_branchB_Iic_of_sq_le hδ hsq,
          ← measureReal_congr (Ioc_ae_eq_Icc (a := -(t + δ ^ 2) / (2 * δ)) (b := √t)),
          Measure.measureReal_Ioc_eq_cdf_sub _ hle]

/-- For `δ > 0`, the law of `branchB δ` under `N(0, 1)` has no atoms. -/
theorem nullSingletonClass_map_branchB {δ : ℝ} (hδ : 0 < δ) :
    NullSingletonClass ((gaussianReal 0 1).map (branchB δ)) := by
  have : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
  refine ⟨fun y ↦ ?_⟩
  rw [Measure.map_apply (measurable_branchB δ) (measurableSet_singleton y)]
  have hsub : branchB δ ⁻¹' {y} ⊆ ({√y, -√y, -(y + δ ^ 2) / (2 * δ)} : Set ℝ) := by
    intro v hv; simp only [mem_preimage, mem_singleton_iff, mem_insert_iff] at hv ⊢
    by_cases hgt : -δ < v
    · rw [branchB_of_gt hgt] at hv
      have hsqrt : √(v ^ 2) = √y := congrArg Real.sqrt hv
      rw [Real.sqrt_sq_eq_abs] at hsqrt
      rcases le_or_gt 0 v with hv0 | hv0
      · left; simpa [abs_of_nonneg hv0] using hsqrt
      · right; left; rw [abs_of_neg hv0] at hsqrt; linarith
    · rw [branchB_of_le (not_lt.mp hgt)] at hv
      right; right; field_simp [hδ.ne']; linarith
  exact measure_mono_null hsub ((by simp : ({√y, -√y, -(y + δ ^ 2) / (2 * δ)} :
    Set ℝ).Finite).measure_zero _)

/-- Continuity of `wuNealeCDF δ` on `ℝ` for every `δ > 0`. -/
@[continuity]
theorem continuous_wuNealeCDF {δ : ℝ} (hδ : 0 < δ) : Continuous (wuNealeCDF δ) := by
  have heq : wuNealeCDF δ =
      cdf ((gaussianReal δ (NNReal.mk ((1 : ℝ) ^ 2) (sq_nonneg 1))).map (qOneDim δ 1)) := by
    ext t; simpa only [div_one] using (cdf_map_qOneDim hδ.le zero_lt_one t).symm
  rw [heq, map_qOneDim_eq_map_branchB δ zero_lt_one, div_one]
  have : IsProbabilityMeasure ((gaussianReal 0 1).map (branchB δ)) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_branchB δ).aemeasurable).mpr inferInstance
  have := nullSingletonClass_map_branchB hδ
  exact Measure.continuous_cdf_of_noAtoms _

/-- Under `X ~ N(μ, σ ^ 2)` with `μ > 0, σ > 0`, `qOneDim μ σ` has a continuous CDF. -/
theorem hasContinuousCDF_qOneDim {μ σ : ℝ} (hμ : 0 < μ) (hσ : 0 < σ) :
    HasContinuousCDF (qOneDim μ σ) (gaussianReal μ (NNReal.mk (σ ^ 2) (sq_nonneg σ))) := by
  refine ⟨(measurable_qOneDim μ σ).aemeasurable, ?_⟩
  rw [funext (cdf_map_qOneDim hμ.le hσ)]
  exact continuous_wuNealeCDF (div_pos hμ hσ)

/-- Exact uniformity of the boundary-aware confidence curve pivot
`wuNealeCDF (μ / σ) ∘ qOneDim μ σ` for `μ > 0, σ > 0`. -/
theorem hasLaw_wuNealeCDF_comp {μ σ : ℝ} (hμ : 0 < μ) (hσ : 0 < σ) :
    HasLaw (fun x ↦ wuNealeCDF (μ / σ) (qOneDim μ σ x)) (uniformMeasure 0 1)
      (gaussianReal μ (NNReal.mk (σ ^ 2) (sq_nonneg σ))) := by
  have hunif := (hasContinuousCDF_qOneDim hμ hσ).isUniform_cdf_comp
  have heq :
      (fun x ↦ cdf ((gaussianReal μ (NNReal.mk (σ ^ 2) (sq_nonneg σ))).map (qOneDim μ σ))
        (qOneDim μ σ x)) = fun x ↦ wuNealeCDF (μ / σ) (qOneDim μ σ x) :=
    funext fun x ↦ cdf_map_qOneDim hμ.le hσ (qOneDim μ σ x)
  rw [heq] at hunif
  exact (isUniform_Icc_iff_hasLaw_uniformMeasure 0 1).mp hunif

/-- Exact coverage `1 - α` of the boundary-aware scalar confidence curve for all `μ > 0, σ > 0`
and `α ∈ [0, 1]`. -/
theorem measureReal_wuNealeCDF_comp_le {μ σ : ℝ} (hμ : 0 < μ) (hσ : 0 < σ) {α : ℝ}
    (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) :
    (gaussianReal μ (NNReal.mk (σ ^ 2) (sq_nonneg σ))).real
      {x | wuNealeCDF (μ / σ) (qOneDim μ σ x) ≤ 1 - α} = 1 - α := by
  have hlaw := hasLaw_wuNealeCDF_comp hμ hσ
  have hmap :
      (gaussianReal μ (NNReal.mk (σ ^ 2) (sq_nonneg σ))).real
        ((fun x ↦ wuNealeCDF (μ / σ) (qOneDim μ σ x)) ⁻¹' Set.Iic (1 - α)) =
        ((gaussianReal μ (NNReal.mk (σ ^ 2) (sq_nonneg σ))).map
          (fun x ↦ wuNealeCDF (μ / σ) (qOneDim μ σ x))).real (Set.Iic (1 - α)) :=
    (map_measureReal_apply_of_aemeasurable hlaw.aemeasurable measurableSet_Iic).symm
  change (gaussianReal μ (NNReal.mk (σ ^ 2) (sq_nonneg σ))).real
    ((fun x ↦ wuNealeCDF (μ / σ) (qOneDim μ σ x)) ⁻¹' Set.Iic (1 - α)) = 1 - α
  rw [hmap, hlaw.map_eq, ← cdf_eq_real, cdf_uniformMeasure zero_lt_one]
  split_ifs <;> linarith

/-! ### 6. Deep Interior Chi-Squared Limit (`δ → ∞`) -/

/-- For fixed `t`, `wuNealeCDF δ t` equals `cdf (chiSquaredMeasure 1) t` eventually as `δ → ∞`
(in fact for all `δ > √(max t 0)`). -/
theorem wuNealeCDF_eventually_eq_chiSquared (t : ℝ) :
    ∀ᶠ δ in Filter.atTop, wuNealeCDF δ t = cdf (chiSquaredMeasure 1) t := by
  refine Filter.eventually_atTop.mpr ⟨√(max t 0) + 1, fun δ hδ ↦ ?_⟩
  have hδpos : 0 < δ := by linarith [Real.sqrt_nonneg (max t 0)]
  have h1 : √(max t 0) < δ := by linarith
  rw [← Real.sqrt_sq hδpos.le, Real.sqrt_lt_sqrt_iff (le_max_right t 0)] at h1
  exact wuNealeCDF_eq_chiSquared_of_sq_lt hδpos (lt_of_le_of_lt (le_max_left t 0) h1)

/-- Deep interior limit (`δ → ∞`): `wuNealeCDF δ t` converges to `cdf (chiSquaredMeasure 1) t`. -/
theorem tendsto_wuNealeCDF_atTop (t : ℝ) :
    Filter.Tendsto (fun δ ↦ wuNealeCDF δ t) Filter.atTop (nhds (cdf (chiSquaredMeasure 1) t)) :=
  tendsto_const_nhds.congr' ((wuNealeCDF_eventually_eq_chiSquared t).mono fun _ h ↦ h.symm)

/-- For fixed `σ > 0`, as `μ → ∞` the exact CDF of `qOneDim μ σ` converges to
`cdf (chiSquaredMeasure 1) t`. -/
theorem tendsto_cdf_map_qOneDim_atTop {σ : ℝ} (hσ : 0 < σ) (t : ℝ) :
    Filter.Tendsto
      (fun μ ↦ cdf ((gaussianReal μ (NNReal.mk (σ ^ 2) (sq_nonneg σ))).map (qOneDim μ σ)) t)
      Filter.atTop (nhds (cdf (chiSquaredMeasure 1) t)) :=
  ((tendsto_wuNealeCDF_atTop t).comp (Filter.Tendsto.atTop_div_const hσ tendsto_id)).congr'
    (Filter.eventually_atTop.mpr ⟨0, fun _ hμ ↦ (cdf_map_qOneDim hμ hσ t).symm⟩)

/-! ### 7. Mandelkern Empty-Interval Contrast at `x = -1, σ = 1` -/

/-- At observation `x = -1` and unit variance `σ = 1`, `qOneDim μ 1 (-1) = μ ^ 2 + 2 * μ`. -/
theorem qOneDim_neg_one_unit (μ : ℝ) : qOneDim μ 1 (-1) = μ ^ 2 + 2 * μ := by
  rw [qOneDim_apply, mleOneDim_of_nonpos (by norm_num : (-1 : ℝ) ≤ 0)]; ring

/-- At `μ = 0, x = -1, σ = 1`, the constrained statistic vanishes: `qOneDim 0 1 (-1) = 0`. -/
theorem qOneDim_zero_unit_neg_one : qOneDim 0 1 (-1) = 0 := by
  rw [qOneDim_neg_one_unit]; norm_num

private lemma poly_le_exp_neg {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    1 - u + u ^ 2 / 2 - u ^ 3 / 6 - u ^ 4 / 12 ≤ Real.exp (-u) := by
  have hb := Complex.exp_bound' (x := ((-u : ℝ) : ℂ)) (n := 4)
    (by simp [abs_of_nonneg hu0]; linarith)
  have hsum :
      (∑ m ∈ Finset.range 4, (((-u : ℝ) : ℂ)) ^ m / m.factorial) =
        (((1 - u + u ^ 2 / 2 - u ^ 3 / 6 : ℝ)) : ℂ) := by
    simp [Finset.sum_range_succ, Nat.factorial]; ring
  rw [hsum, ← Complex.ofReal_exp, ← Complex.ofReal_sub, Complex.norm_real,
    Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_neg, abs_of_nonneg hu0,
    abs_le] at hb
  simp only [Nat.factorial] at hb
  norm_num at hb
  linarith

/-- Sharp numeric lower bound `Φ(1) > 0.84` proved from the alternating Maclaurin lower bound
on `exp (-t ^ 2 / 2)`. -/
theorem gt_cdf_gaussianReal_zero_one_one : (0.84 : ℝ) < cdf (gaussianReal 0 1) 1 := by
  let p : ℝ → ℝ := fun t ↦ 1 - t ^ 2 / 2 + t ^ 4 / 8 - t ^ 6 / 48 - t ^ 8 / 192
  have hmono : ∫ t in (0 : ℝ)..1, p t ≤ ∫ t in (0 : ℝ)..1, Real.exp (-(t ^ 2 / 2)) :=
    intervalIntegral.integral_mono_on zero_le_one ((by fun_prop : Continuous p).intervalIntegrable
      0 1) ((by fun_prop : Continuous fun t : ℝ ↦ Real.exp (-(t ^ 2 / 2))).intervalIntegrable
      0 1) fun t ht ↦ by
      have hu1 : t ^ 2 / 2 ≤ 1 := by nlinarith [ht.1, ht.2]
      have hpoly := poly_le_exp_neg (by positivity) hu1
      have heq : p t = 1 - t ^ 2 / 2 + (t ^ 2 / 2) ^ 2 / 2 - (t ^ 2 / 2) ^ 3 / 6 -
          (t ^ 2 / 2) ^ 4 / 12 := by dsimp only [p]; ring
      linarith
  have hval : ∫ t in (0 : ℝ)..1, p t = 51697 / 60480 := by
    have hp : ∀ t : ℝ, HasDerivAt
        (fun s : ℝ ↦ s - s ^ 3 / 6 + s ^ 5 / 40 - s ^ 7 / 336 - s ^ 9 / 1728) (p t) t :=
      fun t ↦ by
        have hd := ((((hasDerivAt_id t).sub ((hasDerivAt_pow 3 t).div_const 6)).add
          ((hasDerivAt_pow 5 t).div_const 40)).sub ((hasDerivAt_pow 7 t).div_const 336)).sub
          ((hasDerivAt_pow 9 t).div_const 1728)
        convert hd using 1
        · ext s; simp only [Pi.add_apply, Pi.sub_apply, id_eq]
        · dsimp only [p]; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hp t)
      ((by fun_prop : Continuous p).intervalIntegrable 0 1)]
    norm_num
  have hint : (51697 : ℝ) / 60480 ≤ ∫ t in (0 : ℝ)..1, Real.exp (-(t ^ 2 / 2)) := by linarith
  have hI := intervalIntegral_gaussianPDFReal 0 (v := 1) 0 1
  simp_rw [gaussianPDFReal_zero_one, intervalIntegral.integral_const_mul] at hI
  have hcdf_eq : cdf (gaussianReal 0 1) 1 =
      1 / 2 + (Real.sqrt (2 * Real.pi))⁻¹ * ∫ t in (0 : ℝ)..1, Real.exp (-(t ^ 2 / 2)) := by
    rw [cdf_gaussianReal_zero_one]
    simp only [NNReal.coe_one, mul_one, sub_zero, zero_div, TauCeti.Real.erf_zero, one_div]
      at hI ⊢; linarith
  have hsqrt_lt : Real.sqrt (2 * Real.pi) < 51697 / 20564 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 51697 / 20564)]
    exact Real.sqrt_lt_sqrt (by positivity) (by linarith [Real.pi_lt_d2])
  have hinv_gt : (20564 : ℝ) / 51697 < (Real.sqrt (2 * Real.pi))⁻¹ := by
    have hinv_eq : ((20564 : ℝ) / 51697)⁻¹ = 51697 / 20564 := by norm_num
    exact (lt_inv_comm₀ (by positivity) (Real.sqrt_pos.mpr (by positivity))).mpr
      (by rw [hinv_eq]; exact hsqrt_lt)
  have hprod : (0.34 : ℝ) <
      (Real.sqrt (2 * Real.pi))⁻¹ * ∫ t in (0 : ℝ)..1, Real.exp (-(t ^ 2 / 2)) := by
    have h1 : (0.34 : ℝ) < (20564 : ℝ) / 51697 * (51697 / 60480) := by norm_num
    have h2 : (20564 : ℝ) / 51697 * (51697 / 60480) <
        (Real.sqrt (2 * Real.pi))⁻¹ * (51697 / 60480) :=
      mul_lt_mul_of_pos_right hinv_gt (by norm_num)
    have h3 : (Real.sqrt (2 * Real.pi))⁻¹ * (51697 / 60480) ≤
        (Real.sqrt (2 * Real.pi))⁻¹ * ∫ t in (0 : ℝ)..1, Real.exp (-(t ^ 2 / 2)) :=
      mul_le_mul_of_nonneg_left hint (by positivity)
    linarith
  linarith

/-- Consequent lower bound `F_{χ²_1}(1) > 0.68` explaining why the naive 68% CI at `x = -1` is
empty. -/
theorem gt_cdf_chiSquaredMeasure_one_one : (0.68 : ℝ) < cdf (chiSquaredMeasure 1) 1 := by
  rw [cdf_chiSquaredMeasure_one_of_nonneg zero_le_one, Real.sqrt_one]
  linarith [gt_cdf_gaussianReal_zero_one_one]

/-- For any critical value `0 ≤ z < 1`, the naive confidence interval at `x = -1, σ = 1`
is empty. -/
theorem naiveCI_neg_one_empty_of_lt_one {z : ℝ} (hz₀ : 0 ≤ z) (hz₁ : z < 1) :
    {μ : ℝ | 0 ≤ μ ∧ (-1 - μ) ^ 2 ≤ z ^ 2} = ∅ := by
  ext μ; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and, not_le]
  intro hμ; have : z ^ 2 < 1 := by nlinarith
  nlinarith

/-- The naive 68% confidence interval at `x = -1, σ = 1` is empty:
`{μ ≥ 0 | F_{χ²_1}((-1 - μ) ^ 2) ≤ 0.68} = ∅`. -/
theorem naive68CI_neg_one_empty :
    {μ : ℝ | 0 ≤ μ ∧ cdf (chiSquaredMeasure 1) ((-1 - μ) ^ 2) ≤ (0.68 : ℝ)} = ∅ := by
  ext μ; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and, not_le]
  intro hμ
  exact lt_of_lt_of_le gt_cdf_chiSquaredMeasure_one_one
    (monotone_cdf (chiSquaredMeasure 1) (by nlinarith : (1 : ℝ) ≤ (-1 - μ) ^ 2))

/-- `μ = 0` belongs to the Wu–Neale boundary-aware 68% confidence interval at `x = -1, σ = 1`
since `wuNealeCDF 0 0 = 1 / 2 ≤ 0.68`. -/
theorem zero_mem_wuNeale68CI_neg_one :
    (0 : ℝ) ∈ {μ : ℝ | 0 ≤ μ ∧ wuNealeCDF (μ / 1) (qOneDim μ 1 (-1)) ≤ (0.68 : ℝ)} := by
  simp only [mem_ofPred_eq, le_refl, zero_div, qOneDim_zero_unit_neg_one, true_and]
  rw [wuNealeCDF_zero_left, ite_eq_left le_rfl, cdf_chiSquaredMeasure_one_of_nonpos le_rfl]
  norm_num

/-- The boundary-aware 68% confidence interval at `x = -1, σ = 1` is nonempty. -/
theorem wuNeale68CI_neg_one_nonempty :
    {μ : ℝ | 0 ≤ μ ∧ wuNealeCDF (μ / 1) (qOneDim μ 1 (-1)) ≤ (0.68 : ℝ)}.Nonempty :=
  ⟨0, zero_mem_wuNeale68CI_neg_one⟩

/-- Exact formula for the boundary-aware confidence curve at `x = -1, σ = 1` for `μ > 0`. -/
theorem wuNealeCDF_qOneDim_neg_one_of_pos {μ : ℝ} (hμ : 0 < μ) :
    wuNealeCDF (μ / 1) (qOneDim μ 1 (-1)) =
      cdf (gaussianReal 0 1) √(μ ^ 2 + 2 * μ) - cdf (gaussianReal 0 1) (-(μ + 1)) := by
  rw [div_one, qOneDim_neg_one_unit, wuNealeCDF_of_sq_le hμ (by nlinarith)]
  congr 2; field_simp [hμ.ne']; ring

end Papers.arxiv_2610_28235
