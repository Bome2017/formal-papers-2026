module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kazuki Okamura, "A remark on the comparison
   of the sum and the maximum of positive random variables", arXiv:2604.10395,
   https://arxiv.org/abs/2604.10395. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.Probability.CDF
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.Basic
public import Mathlib.RingTheory.Algebraic.Defs
public import Papers.arxiv_2604_10395.ZeroAsymptotic
public import TauCeti.Probability.Distributions.Chi.Basic
public import TauCeti.Probability.Distributions.FoldedNormal.Basic

import PaperLib.NumberTheory.SiegelShidlovsky.Defs
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Independence.Integration
import Papers.arxiv_2604_10395.GammaSlope
import TauCeti.Probability.Cdf
import TauCeti.Probability.Cdf.Density
import TauCeti.Probability.Density
import TauCeti.Probability.Distributions.Chi.Gaussian
import TauCeti.Probability.Distributions.Chi.Moments
import TauCeti.Probability.Distributions.Relations

/-!
# Half-Normal `n = 3` Remark via Second Moments and Transcendence of `π`, and `n = 2` Identity

This module formalizes the alternative proof Remark for $n = 3$ and the standard half-normal
distribution in Kazuki Okamura, *A remark on the comparison of the sum and the maximum of positive
random variables* (`arXiv:2604.10395v3`, Remark in Section 2, lines 324–354), together with the
positive $n = 2$ Arnold–Villaseñor identity `\eqref{eq:AV}` (Section 1, lines 69–72) as sharpness
context.

## Main results

* `Papers.arxiv_2604_10395.halfNormalPDF_eq_of_pos`,
  `Papers.arxiv_2604_10395.halfNormalMeasure_eq_foldedNormalMeasure`,
  `Papers.arxiv_2604_10395.halfNormalMeasure_eq_gaussianReal_map_abs`: canonical identifications
  of the standard half-normal law `TauCeti.Probability.chiMeasure 1 1` with
  `foldedNormalMeasure 0 1`, `(gaussianReal 0 1).map (|·|)`, and its explicit Lebesgue density
  `chiPDFReal 1 1`.
* `Papers.arxiv_2604_10395.const_eq_six_rpow_one_third_of_identDistrib_halfNormal`: uniqueness of
  the scaling constant $C = 6^{1/3}$ when $S_3 \stackrel{d}{=} C M_3$.
* `Papers.arxiv_2604_10395.integral_partialSum_three_sq_halfNormal`:
  $\mathbb{E}[S_3^2] = 3 + 12 / \pi$.
* `Papers.arxiv_2604_10395.hasLaw_partialMax_three_halfNormal` and
  `Papers.arxiv_2604_10395.integral_partialMax_three_sq_halfNormal`: density
  $g(x) = 3 f(x) F(x)^2$ of $M_3$ and the second-moment lemma
  $\mathbb{E}[M_3^2] = 1 + 2\sqrt{3} / \pi$ proved by two integrations by parts.
* `Papers.arxiv_2604_10395.pi_mem_adjoin_sqrt_three_cbrt_six` and
  `Papers.arxiv_2604_10395.no_identDistrib_partialSum_mul_partialMax_three_halfNormal`:
  contradiction from $3 + 12 / \pi = 6^{2/3} (1 + 2\sqrt{3} / \pi)$ via
  $\pi \in \mathbb{Q}(\sqrt{3}, 6^{1/3})$ and `Real.transcendental_rat_pi`.
* `Papers.arxiv_2604_10395.halfNormal_three_moment_ratio_bounds` and
  `Papers.arxiv_2604_10395.six_rpow_two_thirds_bounds`: numerical proximity estimates around
  $3.24$ and $3.30$.
* `Papers.arxiv_2604_10395.identDistrib_partialSum_two_sqrt_two_mul_partialMax_halfNormal`:
  positive $n = 2$ half-normal identity $X_1 + X_2 \stackrel{d}{=} \sqrt{2}\max\{X_1, X_2\}$.

## Source correspondence

* `disprove-AV-arXiv-v3.tex`:
  * Section 1 (`\eqref{eq:AV}`, lines 69–72):
    `identDistrib_partialSum_two_sqrt_two_mul_partialMax_halfNormal`.
  * Section 2 Remark (`n = 3`, lines 324–354):
    `integral_partialSum_three_sq_halfNormal`, `integral_partialMax_three_sq_halfNormal`,
    `no_identDistrib_partialSum_mul_partialMax_three_halfNormal`,
    `halfNormal_three_moment_ratio_bounds`, `six_rpow_two_thirds_bounds`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2604_10395

/-! ### 1. Standard half-normal canonical setup -/

section CanonicalSetup

/-- Smooth Gaussian-half-normal kernel `φ(x) = √(2 / π) * exp (-x ^ 2 / 2)` on `ℝ`, agreeing
with `chiPDFReal 1 1` on `(0, ∞)`. -/
private def halfNormalKernel (x : ℝ) : ℝ :=
  √(2 / Real.pi) * Real.exp (-x ^ 2 / 2)

private lemma halfNormalKernel_pos (x : ℝ) : 0 < halfNormalKernel x := by
  unfold halfNormalKernel
  positivity

private lemma continuous_halfNormalKernel : Continuous halfNormalKernel := by
  unfold halfNormalKernel
  fun_prop

private lemma hasDerivAt_halfNormalKernel (x : ℝ) :
    HasDerivAt halfNormalKernel (-x * halfNormalKernel x) x := by
  have hq : HasDerivAt (fun t : ℝ ↦ -t ^ 2 / 2) (-x) x := by
    convert ((hasDerivAt_pow 2 x).neg.div_const 2) using 1
    ring
  have hexp := hq.exp.const_mul √(2 / Real.pi)
  have hderiv : √(2 / Real.pi) * (Real.exp (-x ^ 2 / 2) * -x) = -x * halfNormalKernel x := by
    unfold halfNormalKernel
    ring
  rw [hderiv] at hexp
  exact hexp

private lemma hasDerivAt_halfNormalKernel_sq (x : ℝ) :
    HasDerivAt (fun t ↦ halfNormalKernel t ^ 2) (-2 * x * halfNormalKernel x ^ 2) x := by
  convert (hasDerivAt_halfNormalKernel x).pow 2 using 1
  ring

/-- Explicit formula for the standard half-normal density `chiPDFReal 1 1` on `(0, ∞)`. -/
theorem halfNormalPDF_eq_of_pos {x : ℝ} (hx : 0 < x) :
    TauCeti.Probability.chiPDFReal 1 1 x = √(2 / Real.pi) * Real.exp (-x ^ 2 / 2) := by
  rw [TauCeti.Probability.chiPDFReal_of_pos one_pos one_pos hx]
  have hrpow : (2 : ℝ) ^ (1 - (1 : ℝ) / 2) = √2 := by
    rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by ring, Real.sqrt_eq_rpow]
  rw [hrpow, Real.Gamma_one_half_eq, div_one, sub_self, Real.rpow_zero, mul_one, div_one,
    Real.sqrt_div zero_le_two]

private lemma chiPDFReal_one_one_eq_kernel {x : ℝ} (hx : 0 < x) :
    TauCeti.Probability.chiPDFReal 1 1 x = halfNormalKernel x :=
  halfNormalPDF_eq_of_pos hx

private lemma chiMeasure_one_one_eq_withDensity :
    TauCeti.Probability.chiMeasure 1 1 =
      volume.withDensity fun t ↦ ENNReal.ofReal (TauCeti.Probability.chiPDFReal 1 1 t) := by
  rw [TauCeti.Probability.chiMeasure_eq_withDensity one_pos]
  congr 1
  ext t
  exact TauCeti.Probability.chiPDF_eq_ofReal 1 1 t

/-- `chiPDFReal 1 1` coincides pointwise with `foldedNormalPDFReal 0 1`. -/
theorem halfNormalPDF_eq_foldedNormalPDF (x : ℝ) :
    TauCeti.Probability.chiPDFReal 1 1 x = TauCeti.Probability.foldedNormalPDFReal 0 1 x :=
  (TauCeti.Probability.foldedNormalPDFReal_zero_loc 1 x).symm

/-- The canonical half-normal law `chiMeasure 1 1` equals `foldedNormalMeasure 0 1`. -/
theorem halfNormalMeasure_eq_foldedNormalMeasure :
    TauCeti.Probability.chiMeasure 1 1 = TauCeti.Probability.foldedNormalMeasure 0 1 :=
  (TauCeti.Probability.foldedNormalMeasure_zero_loc 1).symm

/-- Pushing forward a standard Gaussian `N(0, 1)` by `|·|` gives `chiMeasure 1 1`. -/
theorem halfNormalMeasure_eq_gaussianReal_map_abs :
    (gaussianReal 0 1).map (|·|) = TauCeti.Probability.chiMeasure 1 1 := by
  simp

/-- The small-argument density limit `f(x) / x^(1 - 1) → √(2 / π)` as `x → 0⁺` for the standard
half-normal density `f = chiPDFReal 1 1`. -/
theorem tendsto_chiPDFReal_one_one_div_nhdsGT_zero :
    Tendsto (fun x : ℝ ↦ TauCeti.Probability.chiPDFReal 1 1 x / x ^ ((1 : ℝ) - 1))
      (𝓝[>] 0) (𝓝 (√(2 / Real.pi))) := by
  have hlim : Tendsto halfNormalKernel (𝓝[>] 0) (𝓝 (√(2 / Real.pi))) := by
    have h0 : halfNormalKernel 0 = √(2 / Real.pi) := by
      simp [halfNormalKernel]
    simpa only [h0] using (continuous_halfNormalKernel.tendsto 0).mono_left nhdsWithin_le_nhds
  refine hlim.congr' (eventually_nhdsWithin_of_forall fun x (hx : 0 < x) ↦ ?_)
  dsimp only
  rw [chiPDFReal_one_one_eq_kernel hx, sub_self, Real.rpow_zero, div_one]

/-- Small-argument uniqueness of the scaling constant for three i.i.d. standard half-normal
variables: `S_3 ≃ C * M_3` forces `C = 6^(1/3)`. -/
theorem const_eq_six_rpow_one_third_of_identDistrib_halfNormal {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : ℕ → Ω → ℝ} (hindep : iIndepFun X P)
    (hlaw : ∀ i, HasLaw (X i) (TauCeti.Probability.chiMeasure 1 1) P) {C : ℝ}
    (hident : IdentDistrib (partialSum X 3) (fun ω ↦ C * partialMax X 3 ω) P P) :
    C = (6 : ℝ) ^ (1 / 3 : ℝ) := by
  have hlaw' : ∀ i, HasLaw (X i)
      (volume.withDensity fun x ↦ ENNReal.ofReal (TauCeti.Probability.chiPDFReal 1 1 x)) P := by
    intro i
    have h := hlaw i
    rwa [chiMeasure_one_one_eq_withDensity] at h
  have hc := const_eq_of_identDistrib_partialSum_mul_partialMax hindep hlaw'
    (TauCeti.Probability.measurable_chiPDFReal 1 1)
    (fun x hx ↦ (TauCeti.Probability.chiPDFReal_pos_iff one_pos one_pos).mpr hx)
    (fun x hx ↦ TauCeti.Probability.chiPDFReal_of_nonpos hx)
    (by positivity : 0 < √(2 / Real.pi)) one_pos tendsto_chiPDFReal_one_one_div_nhdsGT_zero hident
  have hc' : C = constScale 1 3 := by
    simpa [constScale_def] using hc
  exact hc'.trans constScale_one_three

/-- The standard half-normal cdf vanishes on `(-∞, 0]`. -/
theorem cdf_chiMeasure_one_one_of_nonpos {x : ℝ} (hx : x ≤ 0) :
    cdf (TauCeti.Probability.chiMeasure 1 1) x = 0 := by
  have : IsProbabilityMeasure (TauCeti.Probability.chiMeasure 1 1) :=
    TauCeti.Probability.isProbabilityMeasure_chiMeasure zero_le_one one_pos
  have hnull : TauCeti.Probability.chiMeasure 1 1 (Iio 0) = 0 :=
    measure_eq_zero_iff_ae_notMem.mpr
      ((TauCeti.Probability.ae_pos_chiMeasure one_pos).mono fun _ hy ↦ not_lt.mpr hy.le)
  rcases hx.lt_or_eq with hlt | rfl
  · exact Measure.cdf_eq_zero_of_lt_of_measure_Iio_eq_zero _ hnull hlt
  · have : NullSingletonClass (TauCeti.Probability.chiMeasure 1 1) := by
      rw [halfNormalMeasure_eq_foldedNormalMeasure]
      infer_instance
    exact Measure.cdf_eq_zero_of_measure_Iio_eq_zero _ hnull

/-- The standard half-normal cdf is continuous everywhere on `ℝ`. -/
theorem continuous_cdf_chiMeasure_one_one :
    Continuous (cdf (TauCeti.Probability.chiMeasure 1 1)) := by
  have : IsProbabilityMeasure (TauCeti.Probability.chiMeasure 1 1) :=
    TauCeti.Probability.isProbabilityMeasure_chiMeasure zero_le_one one_pos
  have : NullSingletonClass (TauCeti.Probability.chiMeasure 1 1) := by
    rw [halfNormalMeasure_eq_foldedNormalMeasure]
    infer_instance
  exact Measure.continuous_cdf_of_noAtoms _

/-- On `(0, ∞)`, the derivative of the standard half-normal cdf is `chiPDFReal 1 1`. -/
theorem hasDerivAt_cdf_chiMeasure_one_one {x : ℝ} (hx : 0 < x) :
    HasDerivAt (cdf (TauCeti.Probability.chiMeasure 1 1))
      (TauCeti.Probability.chiPDFReal 1 1 x) x := by
  have : IsProbabilityMeasure (TauCeti.Probability.chiMeasure 1 1) :=
    TauCeti.Probability.isProbabilityMeasure_chiMeasure zero_le_one one_pos
  have hcont : ContinuousAt (TauCeti.Probability.chiPDFReal 1 1) x := by
    refine continuous_halfNormalKernel.continuousAt.congr ?_
    filter_upwards [Ioi_mem_nhds hx] with y hy
    exact (chiPDFReal_one_one_eq_kernel hy).symm
  exact TauCeti.Probability.hasDerivAt_cdf_of_eq_withDensity chiMeasure_one_one_eq_withDensity
    (TauCeti.Probability.measurable_chiPDFReal 1 1).aemeasurable
    (ae_of_all _ (TauCeti.Probability.chiPDFReal_nonneg 1 1)) hcont

end CanonicalSetup

/-! ### 2. Second moment of `S_3` -/

section PartialSumMoment

/-- The mean of the standard half-normal distribution is `√(2 / π)`. -/
theorem integral_id_chiMeasure_one_one :
    ∫ x : ℝ, x ∂TauCeti.Probability.chiMeasure 1 1 = √(2 / Real.pi) := by
  rw [TauCeti.Probability.integral_id_chiMeasure zero_le_one one_pos]
  norm_num [Real.Gamma_one_half_eq, Real.sqrt_div zero_le_two]

/-- The second moment of the standard half-normal distribution is `1`. -/
theorem integral_sq_chiMeasure_one_one :
    ∫ x : ℝ, x ^ 2 ∂TauCeti.Probability.chiMeasure 1 1 = 1 := by
  rw [TauCeti.Probability.integral_sq_chiMeasure zero_le_one one_pos]
  norm_num

/-- `partialSum X 3 ^ 2` is integrable for i.i.d. standard half-normal random variables. -/
theorem integrable_partialSum_three_sq_halfNormal {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℕ → Ω → ℝ} (hindep : iIndepFun X P)
    (hlaw : ∀ i, HasLaw (X i) (TauCeti.Probability.chiMeasure 1 1) P) :
    Integrable (fun ω ↦ partialSum X 3 ω ^ 2) P := by
  have hint1 : ∀ i, Integrable (X i) P := fun i ↦ by
    simpa using (hlaw i).integrable_fun_comp (TauCeti.Probability.integrable_pow_chiMeasure 1 1 1)
  have hint2 : ∀ i, Integrable (fun ω ↦ X i ω ^ 2) P := fun i ↦
    (hlaw i).integrable_fun_comp (TauCeti.Probability.integrable_pow_chiMeasure 1 1 2)
  have hint_mul : ∀ {i j : ℕ}, i ≠ j → Integrable (fun ω ↦ X i ω * X j ω) P := fun hij ↦
    (hindep.indepFun hij).integrable_mul (hint1 _) (hint1 _)
  have hsum : (fun ω ↦ partialSum X 3 ω ^ 2) = fun ω ↦
      ((X 0 ω ^ 2 + X 1 ω ^ 2 + X 2 ω ^ 2) +
        (2 * (X 0 ω * X 1 ω) + 2 * (X 0 ω * X 2 ω))) + 2 * (X 1 ω * X 2 ω) := by
    ext ω
    simp [partialSum_def, Fin.sum_univ_three]
    ring
  rw [hsum]
  exact (((hint2 0).add (hint2 1)).add (hint2 2)).add
    (((hint_mul (by decide : (0 : ℕ) ≠ 1)).const_mul 2).add
      ((hint_mul (by decide : (0 : ℕ) ≠ 2)).const_mul 2)) |>.add
    ((hint_mul (by decide : (1 : ℕ) ≠ 2)).const_mul 2)

/-- For i.i.d. standard half-normal random variables, `E[S_3^2] = 3 + 12 / π`. -/
theorem integral_partialSum_three_sq_halfNormal {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℕ → Ω → ℝ} (hindep : iIndepFun X P)
    (hlaw : ∀ i, HasLaw (X i) (TauCeti.Probability.chiMeasure 1 1) P) :
    ∫ ω, partialSum X 3 ω ^ 2 ∂P = 3 + 12 / Real.pi := by
  have hint1 : ∀ i, Integrable (X i) P := fun i ↦ by
    simpa using (hlaw i).integrable_fun_comp (TauCeti.Probability.integrable_pow_chiMeasure 1 1 1)
  have hint2 : ∀ i, Integrable (fun ω ↦ X i ω ^ 2) P := fun i ↦
    (hlaw i).integrable_fun_comp (TauCeti.Probability.integrable_pow_chiMeasure 1 1 2)
  have hint_mul : ∀ {i j : ℕ}, i ≠ j → Integrable (fun ω ↦ X i ω * X j ω) P := fun hij ↦
    (hindep.indepFun hij).integrable_mul (hint1 _) (hint1 _)
  have hE1 : ∀ i, ∫ ω, X i ω ∂P = √(2 / Real.pi) := fun i ↦ by
    rw [(hlaw i).integral_eq, integral_id_chiMeasure_one_one]
  have hE2 : ∀ i, ∫ ω, X i ω ^ 2 ∂P = 1 := fun i ↦ by
    rw [← Function.comp_def (fun x : ℝ ↦ x ^ 2) (X i),
      (hlaw i).integral_comp (by fun_prop : Measurable (fun x : ℝ ↦ x ^ 2)).aestronglyMeasurable]
    exact integral_sq_chiMeasure_one_one
  have hEmul : ∀ {i j : ℕ}, i ≠ j → ∫ ω, X i ω * X j ω ∂P = 2 / Real.pi := fun hij ↦ by
    rw [(hindep.indepFun hij).integral_fun_mul_eq_mul_integral
      (hlaw _).aemeasurable.aestronglyMeasurable (hlaw _).aemeasurable.aestronglyMeasurable]
    change (∫ ω, X _ ω ∂P) * (∫ ω, X _ ω ∂P) = 2 / Real.pi
    rw [hE1, hE1, Real.mul_self_sqrt (by positivity)]
  have hsum : (fun ω ↦ partialSum X 3 ω ^ 2) = fun ω ↦
      ((X 0 ω ^ 2 + X 1 ω ^ 2 + X 2 ω ^ 2) +
        (2 * (X 0 ω * X 1 ω) + 2 * (X 0 ω * X 2 ω))) + 2 * (X 1 ω * X 2 ω) := by
    ext ω
    simp [partialSum_def, Fin.sum_univ_three]
    ring
  rw [hsum]
  have h01 := hint_mul (by decide : (0 : ℕ) ≠ 1)
  have h02 := hint_mul (by decide : (0 : ℕ) ≠ 2)
  have h12 := hint_mul (by decide : (1 : ℕ) ≠ 2)
  have hi_01 : Integrable (fun ω ↦ X 0 ω ^ 2 + X 1 ω ^ 2) P := (hint2 0).add (hint2 1)
  have hi_s : Integrable (fun ω ↦ X 0 ω ^ 2 + X 1 ω ^ 2 + X 2 ω ^ 2) P := hi_01.add (hint2 2)
  have hi_c01 : Integrable (fun ω ↦ 2 * (X 0 ω * X 1 ω)) P := h01.const_mul 2
  have hi_c02 : Integrable (fun ω ↦ 2 * (X 0 ω * X 2 ω)) P := h02.const_mul 2
  have hi_c12 : Integrable (fun ω ↦ 2 * (X 1 ω * X 2 ω)) P := h12.const_mul 2
  have hi_c : Integrable (fun ω ↦ 2 * (X 0 ω * X 1 ω) + 2 * (X 0 ω * X 2 ω)) P :=
    hi_c01.add hi_c02
  have hi_sc : Integrable (fun ω ↦ (X 0 ω ^ 2 + X 1 ω ^ 2 + X 2 ω ^ 2) +
      (2 * (X 0 ω * X 1 ω) + 2 * (X 0 ω * X 2 ω))) P := hi_s.add hi_c
  rw [integral_add hi_sc hi_c12, integral_add hi_s hi_c, integral_add hi_01 (hint2 2),
    integral_add (hint2 0) (hint2 1), integral_add hi_c01 hi_c02,
    integral_const_mul, integral_const_mul, integral_const_mul,
    hE2 0, hE2 1, hE2 2, hEmul (by decide : (0 : ℕ) ≠ 1), hEmul (by decide : (0 : ℕ) ≠ 2),
    hEmul (by decide : (1 : ℕ) ≠ 2)]
  ring

end PartialSumMoment

/-! ### 3. Density and second moment of `M_3` -/

section PartialMaxMoment

private def maxThreeDensity (x : ℝ) : ℝ :=
  3 * TauCeti.Probability.chiPDFReal 1 1 x * cdf (TauCeti.Probability.chiMeasure 1 1) x ^ 2

private lemma maxThreeDensity_nonneg (x : ℝ) : 0 ≤ maxThreeDensity x := by
  unfold maxThreeDensity
  have hf := TauCeti.Probability.chiPDFReal_nonneg 1 1 x
  positivity

private lemma measurable_maxThreeDensity : Measurable maxThreeDensity := by
  unfold maxThreeDensity
  have hcdf : Measurable (cdf (TauCeti.Probability.chiMeasure 1 1)) :=
    (monotone_cdf _).measurable
  exact ((TauCeti.Probability.measurable_chiPDFReal 1 1).const_mul 3).mul (hcdf.pow_const 2)

private lemma integrable_maxThreeDensity : Integrable maxThreeDensity volume := by
  have hf_int : Integrable (TauCeti.Probability.chiPDFReal 1 1) volume := by
    have : IsProbabilityMeasure (TauCeti.Probability.chiMeasure 1 1) :=
      TauCeti.Probability.isProbabilityMeasure_chiMeasure zero_le_one one_pos
    exact TauCeti.Probability.integrable_of_eq_withDensity chiMeasure_one_one_eq_withDensity
      (TauCeti.Probability.measurable_chiPDFReal 1 1).aemeasurable
      (ae_of_all _ (TauCeti.Probability.chiPDFReal_nonneg 1 1))
  refine (hf_int.const_mul 3).mono' measurable_maxThreeDensity.aestronglyMeasurable
    (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_of_nonneg (maxThreeDensity_nonneg x)]
  have hF0 : 0 ≤ cdf (TauCeti.Probability.chiMeasure 1 1) x := cdf_nonneg _ x
  have hF1 : cdf (TauCeti.Probability.chiMeasure 1 1) x ≤ 1 := cdf_le_one _ x
  have hsq : cdf (TauCeti.Probability.chiMeasure 1 1) x ^ 2 ≤ 1 := pow_le_one₀ hF0 hF1
  exact mul_le_of_le_one_right
    (mul_nonneg zero_le_three (TauCeti.Probability.chiPDFReal_nonneg 1 1 x)) hsq

private lemma intervalIntegral_maxThreeDensity_zero {x : ℝ} (hx : 0 ≤ x) :
    ∫ t in (0 : ℝ)..x, maxThreeDensity t = cdf (TauCeti.Probability.chiMeasure 1 1) x ^ 3 := by
  let F : ℝ → ℝ := cdf (TauCeti.Probability.chiMeasure 1 1)
  have hcont : ContinuousOn (fun t ↦ F t ^ 3) (Icc 0 x) :=
    (continuous_cdf_chiMeasure_one_one.pow 3).continuousOn
  have hderiv : ∀ t ∈ Ioo 0 x, HasDerivAt (fun s ↦ F s ^ 3) (maxThreeDensity t) t := by
    intro t ht
    convert (hasDerivAt_cdf_chiMeasure_one_one ht.1).pow 3 using 1
    simp only [maxThreeDensity]
    ring
  have hint : IntervalIntegrable maxThreeDensity volume 0 x :=
    integrable_maxThreeDensity.intervalIntegrable
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hx hcont hderiv hint
  have hF0 : F 0 = 0 := cdf_chiMeasure_one_one_of_nonpos le_rfl
  simpa [F, hF0] using hftc

private lemma setIntegral_Iic_maxThreeDensity (x : ℝ) :
    ∫ t in Iic x, maxThreeDensity t = cdf (TauCeti.Probability.chiMeasure 1 1) x ^ 3 := by
  rcases le_or_gt x 0 with hx | hx
  · rw [cdf_chiMeasure_one_one_of_nonpos hx]
    norm_num
    refine setIntegral_eq_zero_of_forall_eq_zero fun t ht ↦ ?_
    simp [maxThreeDensity, TauCeti.Probability.chiPDFReal_of_nonpos (ht.trans hx)]
  · have hsplit : ∫ t in Iic x, maxThreeDensity t =
        (∫ t in Iic (0 : ℝ), maxThreeDensity t) + ∫ t in Ioc 0 x, maxThreeDensity t := by
      rw [← Iic_union_Ioc_eq_Iic hx.le]
      exact setIntegral_union (Iic_disjoint_Ioc le_rfl) measurableSet_Ioc
        integrable_maxThreeDensity.integrableOn integrable_maxThreeDensity.integrableOn
    have hzero : ∫ t in Iic (0 : ℝ), maxThreeDensity t = 0 := by
      refine setIntegral_eq_zero_of_forall_eq_zero fun t ht ↦ ?_
      simp [maxThreeDensity, TauCeti.Probability.chiPDFReal_of_nonpos ht]
    rw [hsplit, hzero, zero_add, ← intervalIntegral.integral_of_le hx.le,
      intervalIntegral_maxThreeDensity_zero hx.le]

private lemma integral_maxThreeDensity_eq_one : ∫ t, maxThreeDensity t = 1 := by
  have hlim1 : Tendsto (fun x : ℝ ↦ ∫ t in Iic x, maxThreeDensity t) atTop
      (𝓝 (∫ t, maxThreeDensity t)) := by
    have h0 : ∫ t in Iic (0 : ℝ), maxThreeDensity t = 0 :=
      setIntegral_eq_zero_of_forall_eq_zero fun t ht ↦ by
        simp [maxThreeDensity, TauCeti.Probability.chiPDFReal_of_nonpos ht]
    have hfull : ∫ t, maxThreeDensity t = ∫ t in Ioi (0 : ℝ), maxThreeDensity t := by
      rw [← integral_add_compl measurableSet_Iic integrable_maxThreeDensity, h0, zero_add,
        compl_Iic]
    have hIoi := intervalIntegral_tendsto_integral_Ioi (0 : ℝ)
      integrable_maxThreeDensity.integrableOn tendsto_id
    rw [← hfull] at hIoi
    refine hIoi.congr' (eventually_ge_atTop (0 : ℝ) |>.mono fun x hx ↦ ?_)
    calc
      ∫ t in (0 : ℝ)..id x, maxThreeDensity t
        = ∫ t in Ioc 0 x, maxThreeDensity t := by
          rw [id_eq, intervalIntegral.integral_of_le hx]
      _ = (∫ t in Iic (0 : ℝ), maxThreeDensity t) + ∫ t in Ioc 0 x, maxThreeDensity t := by
          rw [h0, zero_add]
      _ = ∫ t in Iic x, maxThreeDensity t := by
          rw [← setIntegral_union (Iic_disjoint_Ioc le_rfl) measurableSet_Ioc
            integrable_maxThreeDensity.integrableOn integrable_maxThreeDensity.integrableOn,
            Iic_union_Ioc_eq_Iic hx]
  have hlim2 : Tendsto (fun x : ℝ ↦ cdf (TauCeti.Probability.chiMeasure 1 1) x ^ 3) atTop
      (𝓝 ((1 : ℝ) ^ 3)) :=
    (tendsto_cdf_atTop (TauCeti.Probability.chiMeasure 1 1)).pow 3
  have hlim2' : Tendsto (fun x : ℝ ↦ ∫ t in Iic x, maxThreeDensity t) atTop (𝓝 1) := by
    simpa [one_pow] using hlim2.congr fun x ↦ (setIntegral_Iic_maxThreeDensity x).symm
  exact tendsto_nhds_unique hlim1 hlim2'

/-- Law and Lebesgue density of `M_3 = partialMax X 3` for three i.i.d. standard half-normal
variables: `g(x) = 3 * f(x) * F(x)^2`. -/
theorem hasLaw_partialMax_three_halfNormal {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℕ → Ω → ℝ} (hindep : iIndepFun X P)
    (hlaw : ∀ i, HasLaw (X i) (TauCeti.Probability.chiMeasure 1 1) P) :
    HasLaw (partialMax X 3)
      (volume.withDensity fun x ↦
        ENNReal.ofReal (3 * TauCeti.Probability.chiPDFReal 1 1 x *
          cdf (TauCeti.Probability.chiMeasure 1 1) x ^ 2)) P := by
  have hP : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  have hchi : IsProbabilityMeasure (TauCeti.Probability.chiMeasure 1 1) :=
    TauCeti.Probability.isProbabilityMeasure_chiMeasure zero_le_one one_pos
  have hM_meas : AEMeasurable (partialMax X 3) P :=
    aemeasurable_partialMax (fun i ↦ (hlaw i).aemeasurable) 3
  let ν : Measure ℝ := volume.withDensity fun x ↦ ENNReal.ofReal (maxThreeDensity x)
  have hν_univ : ν univ = 1 := by
    rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
      ← ofReal_integral_eq_lintegral_ofReal integrable_maxThreeDensity
        (ae_of_all _ maxThreeDensity_nonneg),
      integral_maxThreeDensity_eq_one, ENNReal.ofReal_one]
  have hν_prob : IsProbabilityMeasure ν := ⟨hν_univ⟩
  have hindep_fin : iIndepFun (fun i : Fin 3 ↦ X i) P := hindep.precomp Fin.val_injective
  have hM_fun : partialMax X 3 =
      fun ω ↦ Finset.univ.sup' Finset.univ_nonempty fun i : Fin 3 ↦ X i ω :=
    funext fun ω ↦ partialMax_def X 3 ω
  have hcdf_eq : cdf (P.map (partialMax X 3)) = cdf ν := by
    ext x
    have hM_cdf : cdf (P.map (partialMax X 3)) x =
        cdf (TauCeti.Probability.chiMeasure 1 1) x ^ 3 := by
      rw [hM_fun]
      simpa only [Fintype.card_fin] using
        TauCeti.Probability.cdf_max_iid hindep_fin (fun i : Fin 3 ↦ hlaw i) x
    have hν_cdf : cdf ν x = cdf (TauCeti.Probability.chiMeasure 1 1) x ^ 3 := by
      rw [cdf_eq_real]
      exact (TauCeti.Probability.measureReal_withDensity_ofReal
        (ae_of_all _ maxThreeDensity_nonneg) measurableSet_Iic
        measurable_maxThreeDensity.aemeasurable).trans (setIntegral_Iic_maxThreeDensity x)
    exact hM_cdf.trans hν_cdf.symm
  exact ⟨hM_meas, Measure.eq_of_cdf (P.map (partialMax X 3)) ν hcdf_eq⟩

private lemma integrableOn_halfNormalKernel_Ioi :
    IntegrableOn halfNormalKernel (Ioi 0) volume := by
  have h := (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)).const_mul √(2 / Real.pi)
  refine h.integrableOn.congr_fun (fun x _ ↦ ?_) measurableSet_Ioi
  dsimp only
  unfold halfNormalKernel
  rw [show -(1 / 2 : ℝ) * x ^ 2 = -x ^ 2 / 2 by ring]

private lemma integrableOn_mul_halfNormalKernel_Ioi :
    IntegrableOn (fun x ↦ x * halfNormalKernel x) (Ioi 0) volume := by
  have h := (integrable_mul_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)).const_mul
    √(2 / Real.pi)
  refine h.integrableOn.congr_fun (fun x _ ↦ ?_) measurableSet_Ioi
  dsimp only
  unfold halfNormalKernel
  rw [show -(1 / 2 : ℝ) * x ^ 2 = -x ^ 2 / 2 by ring]
  ring

private lemma integrableOn_sq_mul_halfNormalKernel_Ioi :
    IntegrableOn (fun x ↦ x ^ 2 * halfNormalKernel x) (Ioi 0) volume := by
  have h : IntegrableOn (fun x ↦ √(2 / Real.pi) * (x ^ (2 : ℝ) * Real.exp (-(1 / 2) * x ^ 2)))
      (Ioi 0) volume :=
    (integrableOn_rpow_mul_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)
      (by norm_num : (-1 : ℝ) < 2)).const_mul √(2 / Real.pi)
  refine IntegrableOn.congr_fun h (fun x _ ↦ ?_) measurableSet_Ioi
  unfold halfNormalKernel
  rw [Real.rpow_two, show -(1 / 2 : ℝ) * x ^ 2 = -x ^ 2 / 2 by ring]
  ring

private lemma tendsto_mul_halfNormalKernel_atTop :
    Tendsto (fun x : ℝ ↦ x * halfNormalKernel x) atTop (𝓝 0) := by
  have h0 : Tendsto (fun x : ℝ ↦ x ^ (1 : ℝ) * Real.exp (-(1 / 2 : ℝ) * x ^ 2)) atTop (𝓝 0) := by
    have hlo := rpow_mul_exp_neg_mul_sq_isLittleO_exp_neg (by norm_num : (0 : ℝ) < 1 / 2) 1
    have hexp : Tendsto (fun x : ℝ ↦ Real.exp (-(1 / 2 : ℝ) * x)) atTop (𝓝 0) :=
      tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by norm_num))
    exact hlo.tendsto_zero_of_tendsto hexp
  have h1 := h0.const_mul √(2 / Real.pi)
  rw [mul_zero] at h1
  refine h1.congr fun x ↦ ?_
  unfold halfNormalKernel
  rw [Real.rpow_one, show -(1 / 2 : ℝ) * x ^ 2 = -x ^ 2 / 2 by ring]
  ring

private lemma tendsto_halfNormalKernel_sq_atTop :
    Tendsto (fun x : ℝ ↦ halfNormalKernel x ^ 2) atTop (𝓝 0) := by
  have h0 : Tendsto (fun x : ℝ ↦ Real.exp (-x ^ 2)) atTop (𝓝 0) :=
    tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp (tendsto_pow_atTop two_ne_zero))
  have h1 := h0.const_mul (2 / Real.pi)
  rw [mul_zero] at h1
  refine h1.congr fun x ↦ ?_
  unfold halfNormalKernel
  rw [mul_pow, Real.sq_sqrt (by positivity), ← Real.exp_nat_mul]
  congr 2
  ring

/-- Evaluation of the cubic half-normal integral:
`∫ x in Ioi 0, chiPDFReal 1 1 x ^ 3 = 2 * √3 / (3 * π)`. -/
theorem integral_Ioi_chiPDFReal_cube :
    ∫ x in Ioi (0 : ℝ), TauCeti.Probability.chiPDFReal 1 1 x ^ 3 = 2 * √3 / (3 * Real.pi) := by
  have hcongr : ∫ x in Ioi (0 : ℝ), TauCeti.Probability.chiPDFReal 1 1 x ^ 3 =
      ∫ x in Ioi (0 : ℝ), (2 / Real.pi * √(2 / Real.pi)) * Real.exp (-(3 / 2 : ℝ) * x ^ 2) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
    rw [halfNormalPDF_eq_of_pos hx, mul_pow, pow_succ _ 2,
      Real.sq_sqrt (by positivity : 0 ≤ 2 / Real.pi), ← Real.exp_nat_mul]
    congr 2
    ring
  rw [hcongr, integral_const_mul, integral_gaussian_Ioi (3 / 2 : ℝ)]
  have hpi : 0 < Real.pi := Real.pi_pos
  have h3 : 0 < √3 := Real.sqrt_pos.mpr (by norm_num)
  have hprod : √(2 / Real.pi) * √(Real.pi / (3 / 2)) = 2 / √3 := by
    rw [← Real.sqrt_mul (by positivity)]
    have heq : (2 / Real.pi) * (Real.pi / (3 / 2)) = 4 / 3 := by
      field_simp [hpi.ne']
      norm_num
    rw [heq, Real.sqrt_div (by norm_num),
      show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
  calc
    2 / Real.pi * √(2 / Real.pi) * (√(Real.pi / (3 / 2)) / 2)
      = (1 / Real.pi) * (√(2 / Real.pi) * √(Real.pi / (3 / 2))) := by ring
    _ = (1 / Real.pi) * (2 / √3) := by rw [hprod]
    _ = 2 * √3 / (3 * Real.pi) := by
      have hsq : √3 * √3 = 3 := Real.mul_self_sqrt (by norm_num)
      field_simp [hpi.ne', h3.ne']
      linarith [hsq]

/-- The paper's two-step integration by parts identity for the second moment of `M_3`:
`3 * ∫ x in Ioi 0, x ^ 2 * f(x) * F(x)^2 = 1 + 3 * ∫ x in Ioi 0, f(x)^3`. -/
theorem integral_Ioi_partialMax_three_density_sq_eq :
    3 * ∫ x in Ioi (0 : ℝ), x ^ 2 * TauCeti.Probability.chiPDFReal 1 1 x *
        cdf (TauCeti.Probability.chiMeasure 1 1) x ^ 2 =
      1 + 3 * ∫ x in Ioi (0 : ℝ), TauCeti.Probability.chiPDFReal 1 1 x ^ 3 := by
  let F : ℝ → ℝ := cdf (TauCeti.Probability.chiMeasure 1 1)
  let φ : ℝ → ℝ := halfNormalKernel
  have hF_deriv : ∀ x ∈ Ioi (0 : ℝ), HasDerivAt F (φ x) x := fun x hx ↦ by
    simpa [F, φ, chiPDFReal_one_one_eq_kernel hx] using hasDerivAt_cdf_chiMeasure_one_one hx
  have hF_bd : ∀ x : ℝ, ‖F x‖ ≤ 1 := fun x ↦ by
    rw [Real.norm_of_nonneg (cdf_nonneg _ x)]
    exact cdf_le_one _ x
  have hF_nonneg : ∀ x : ℝ, 0 ≤ F x := fun x ↦ cdf_nonneg _ x
  have hF_le_one : ∀ x : ℝ, F x ≤ 1 := fun x ↦ cdf_le_one _ x
  have hφ_bd : ∀ x : ℝ, φ x ≤ √(2 / Real.pi) := fun x ↦ by
    dsimp [φ, halfNormalKernel]
    exact mul_le_of_le_one_right (Real.sqrt_nonneg _)
      (Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg x]))
  -- Step 1: IBP on `u(x) = x * F(x)^2`, `v(x) = φ(x)`
  let u₁ : ℝ → ℝ := fun x ↦ x * F x ^ 2
  let u₁' : ℝ → ℝ := fun x ↦ F x ^ 2 + 2 * x * φ x * F x
  let v₁' : ℝ → ℝ := fun x ↦ -x * φ x
  have hu₁ : ∀ x ∈ Ioi (0 : ℝ), HasDerivAt u₁ (u₁' x) x := fun x hx ↦ by
    convert (hasDerivAt_id' x).mul ((hF_deriv x hx).pow 2) using 1
    dsimp [u₁']
    ring
  have hv₁ : ∀ x ∈ Ioi (0 : ℝ), HasDerivAt φ (v₁' x) x := fun x _ ↦
    hasDerivAt_halfNormalKernel x
  have hu₁v₁'_int : IntegrableOn (u₁ * v₁') (Ioi (0 : ℝ)) volume := by
    refine integrableOn_sq_mul_halfNormalKernel_Ioi.mono' ?_ ?_
    · exact (((continuous_id.mul (continuous_cdf_chiMeasure_one_one.pow 2)).mul
        (continuous_id.neg.mul continuous_halfNormalKernel)).aestronglyMeasurable).restrict
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      have hsq : F x ^ 2 ≤ 1 := by nlinarith [hF_nonneg x, hF_le_one x]
      rw [Pi.mul_apply, Real.norm_eq_abs]
      calc
        |x * F x ^ 2 * (-x * φ x)| = x ^ 2 * φ x * F x ^ 2 := by
          rw [show x * F x ^ 2 * (-x * φ x) = -(x ^ 2 * φ x * F x ^ 2) by ring, abs_neg,
            abs_of_nonneg (mul_nonneg (mul_nonneg (sq_nonneg x) (halfNormalKernel_pos x).le)
              (sq_nonneg _))]
        _ ≤ x ^ 2 * φ x * 1 :=
          mul_le_mul_of_nonneg_left hsq (mul_nonneg (sq_nonneg x) (halfNormalKernel_pos x).le)
        _ = x ^ 2 * φ x := mul_one _
  have hu₁'v₁_int : IntegrableOn (u₁' * φ) (Ioi (0 : ℝ)) volume := by
    have hsum_int : IntegrableOn (fun x ↦ φ x + (2 * √(2 / Real.pi)) * (x * φ x))
        (Ioi (0 : ℝ)) volume :=
      integrableOn_halfNormalKernel_Ioi.add
        (integrableOn_mul_halfNormalKernel_Ioi.const_mul _)
    refine hsum_int.mono' ?_ ?_
    · exact (((continuous_cdf_chiMeasure_one_one.pow 2).add
        (((continuous_const.mul continuous_id).mul continuous_halfNormalKernel).mul
          continuous_cdf_chiMeasure_one_one)).mul
        continuous_halfNormalKernel).aestronglyMeasurable.restrict
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      have hsq : F x ^ 2 ≤ 1 := by nlinarith [hF_nonneg x, hF_le_one x]
      have hnn1 : 0 ≤ F x ^ 2 * φ x := mul_nonneg (sq_nonneg _) (halfNormalKernel_pos x).le
      have hnn2 : 0 ≤ 2 * (x * φ x) * φ x * F x := by
        have hx0 : 0 ≤ x := hx.le
        have hφ0 : 0 ≤ φ x := (halfNormalKernel_pos x).le
        have hF0 : 0 ≤ F x := hF_nonneg x
        positivity
      rw [Pi.mul_apply, Real.norm_of_nonneg (by dsimp [u₁']; nlinarith)]
      have hterm1 : F x ^ 2 * φ x ≤ φ x := by nlinarith [(halfNormalKernel_pos x).le]
      have hterm2 : 2 * x * φ x * F x * φ x ≤ (2 * √(2 / Real.pi)) * (x * φ x) := by
        have hxφ : 0 ≤ x * φ x := mul_nonneg hx.le (halfNormalKernel_pos x).le
        have hφF : φ x * F x ≤ √(2 / Real.pi) := by
          calc
            φ x * F x ≤ φ x * 1 :=
              mul_le_mul_of_nonneg_left (hF_le_one x) (halfNormalKernel_pos x).le
            _ = φ x := mul_one _
            _ ≤ √(2 / Real.pi) := hφ_bd x
        calc
          2 * x * φ x * F x * φ x = 2 * (φ x * F x) * (x * φ x) := by ring
          _ ≤ 2 * √(2 / Real.pi) * (x * φ x) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hφF zero_le_two) hxφ
      dsimp [u₁']
      linarith
  have h1_zero : Tendsto (u₁ * φ) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hc : Continuous (u₁ * φ) :=
      (continuous_id.mul (continuous_cdf_chiMeasure_one_one.pow 2)).mul
        continuous_halfNormalKernel
    have h0 : (u₁ * φ) 0 = 0 := by simp [u₁]
    simpa [h0] using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  have h1_infty : Tendsto (u₁ * φ) atTop (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr (tendsto_of_tendsto_of_tendsto_of_le_of_le'
      tendsto_const_nhds tendsto_mul_halfNormalKernel_atTop
      (eventually_ge_atTop (0 : ℝ) |>.mono fun x _ ↦ norm_nonneg _) ?_)
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
    have hsq : F x ^ 2 ≤ 1 := by nlinarith [hF_nonneg x, hF_le_one x]
    rw [Pi.mul_apply, Real.norm_of_nonneg (mul_nonneg (mul_nonneg hx (sq_nonneg _))
      (halfNormalKernel_pos x).le)]
    calc
      x * F x ^ 2 * φ x = F x ^ 2 * (x * φ x) := by ring
      _ ≤ 1 * (x * φ x) := mul_le_mul_of_nonneg_right hsq
        (mul_nonneg hx (halfNormalKernel_pos x).le)
      _ = x * φ x := one_mul _
  have hibp1 := integral_Ioi_mul_deriv_eq_deriv_mul hu₁ hv₁ hu₁v₁'_int hu₁'v₁_int h1_zero h1_infty
  rw [sub_zero, zero_sub] at hibp1
  -- Step 2: IBP on `u₂(x) = F(x)`, `v₂(x) = φ(x)^2`
  let v₂ : ℝ → ℝ := fun x ↦ φ x ^ 2
  let v₂' : ℝ → ℝ := fun x ↦ -2 * x * φ x ^ 2
  have hv₂ : ∀ x ∈ Ioi (0 : ℝ), HasDerivAt v₂ (v₂' x) x := fun x _ ↦
    hasDerivAt_halfNormalKernel_sq x
  have hu₂v₂'_int : IntegrableOn (F * v₂') (Ioi (0 : ℝ)) volume := by
    refine (integrableOn_mul_halfNormalKernel_Ioi.const_mul (2 * √(2 / Real.pi))).mono' ?_ ?_
    · exact (continuous_cdf_chiMeasure_one_one.mul
        ((continuous_const.mul continuous_id).mul (continuous_halfNormalKernel.pow 2)))
        |>.aestronglyMeasurable.restrict
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      rw [Pi.mul_apply, Real.norm_eq_abs]
      have h1 : |F x * (-2 * x * φ x ^ 2)| = 2 * (F x * φ x) * (x * φ x) := by
        rw [show F x * (-2 * x * φ x ^ 2) = -(2 * (F x * φ x) * (x * φ x)) by ring, abs_neg,
          abs_of_nonneg (by
            have : 0 ≤ F x := hF_nonneg x
            have : 0 ≤ φ x := (halfNormalKernel_pos x).le
            have : 0 ≤ x := hx.le
            positivity)]
      rw [h1]
      have hFφ : F x * φ x ≤ √(2 / Real.pi) :=
        (mul_le_of_le_one_left (halfNormalKernel_pos x).le (hF_le_one x)).trans (hφ_bd x)
      nlinarith [mul_nonneg hx.le (halfNormalKernel_pos x).le]
  have hu₂'v₂_int : IntegrableOn (φ * v₂) (Ioi (0 : ℝ)) volume := by
    refine (integrableOn_halfNormalKernel_Ioi.const_mul (2 / Real.pi)).mono' ?_ ?_
    · exact (continuous_halfNormalKernel.mul (continuous_halfNormalKernel.pow 2))
        |>.aestronglyMeasurable.restrict
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x _
      rw [Pi.mul_apply, Real.norm_of_nonneg (by
        have := (halfNormalKernel_pos x).le; positivity)]
      have hφ2 : v₂ x ≤ 2 / Real.pi := by
        dsimp [v₂, φ, halfNormalKernel]
        rw [mul_pow, Real.sq_sqrt (by positivity)]
        exact mul_le_of_le_one_right (by positivity)
          (pow_le_one₀ (Real.exp_pos _).le
            (Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg x])))
      have hle := mul_le_mul_of_nonneg_left hφ2 (halfNormalKernel_pos x).le
      linarith
  have h2_zero : Tendsto (F * v₂) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hc : Continuous (F * v₂) :=
      continuous_cdf_chiMeasure_one_one.mul (continuous_halfNormalKernel.pow 2)
    have h0 : (F * v₂) 0 = 0 := by
      simp [F, cdf_chiMeasure_one_one_of_nonpos le_rfl]
    simpa [h0] using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  have h2_infty : Tendsto (F * v₂) atTop (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr (tendsto_of_tendsto_of_tendsto_of_le_of_le'
      tendsto_const_nhds tendsto_halfNormalKernel_sq_atTop
      (eventually_ge_atTop (0 : ℝ) |>.mono fun x _ ↦ norm_nonneg _) ?_)
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with x _
    rw [Pi.mul_apply, Real.norm_of_nonneg (mul_nonneg (hF_nonneg x) (sq_nonneg _))]
    exact mul_le_of_le_one_left (sq_nonneg _) (hF_le_one x)
  have hibp2 :=
    integral_Ioi_mul_deriv_eq_deriv_mul hF_deriv hv₂ hu₂v₂'_int hu₂'v₂_int h2_zero h2_infty
  rw [sub_zero, zero_sub] at hibp2
  -- Combine the pieces on `Ioi 0`
  have hF2φ_int : IntegrableOn (fun x ↦ F x ^ 2 * φ x) (Ioi (0 : ℝ)) volume := by
    refine integrableOn_halfNormalKernel_Ioi.mono'
      (((continuous_cdf_chiMeasure_one_one.pow 2).mul continuous_halfNormalKernel)
        |>.aestronglyMeasurable.restrict) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x _
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (halfNormalKernel_pos x).le)]
    exact mul_le_of_le_one_left (halfNormalKernel_pos x).le
      (by nlinarith [hF_nonneg x, hF_le_one x])
  have h2xφ2F_int : IntegrableOn (fun x ↦ 2 * x * φ x ^ 2 * F x) (Ioi (0 : ℝ)) volume := by
    refine hu₂v₂'_int.neg.congr_fun (fun x _ ↦ ?_) measurableSet_Ioi
    dsimp [v₂']
    ring
  have hF2φ_val : ∫ x in Ioi (0 : ℝ), F x ^ 2 * φ x = 1 / 3 := by
    have h0 : ∫ t in Iic (0 : ℝ), maxThreeDensity t = 0 :=
      setIntegral_eq_zero_of_forall_eq_zero fun t ht ↦ by
        simp [maxThreeDensity, TauCeti.Probability.chiPDFReal_of_nonpos ht]
    have htot := integral_maxThreeDensity_eq_one
    rw [← integral_add_compl measurableSet_Iic integrable_maxThreeDensity, h0, zero_add, compl_Iic]
      at htot
    have hcongr : ∫ x in Ioi (0 : ℝ), maxThreeDensity x =
        3 * ∫ x in Ioi (0 : ℝ), F x ^ 2 * φ x := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
      dsimp only [maxThreeDensity, F, φ]
      rw [chiPDFReal_one_one_eq_kernel hx]
      ring
    linarith
  have h2_eq : ∫ x in Ioi (0 : ℝ), 2 * x * φ x ^ 2 * F x = ∫ x in Ioi (0 : ℝ), φ x ^ 3 := by
    have hneg : ∫ x in Ioi (0 : ℝ), 2 * x * φ x ^ 2 * F x =
        - ∫ x in Ioi (0 : ℝ), F x * v₂' x := by
      rw [← integral_neg]
      refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
      simp [v₂']
      ring
    rw [hneg, hibp2, neg_neg]
    refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
    simp [v₂]
    ring
  have h1_split : ∫ x in Ioi (0 : ℝ), u₁' x * φ x =
      (∫ x in Ioi (0 : ℝ), F x ^ 2 * φ x) + ∫ x in Ioi (0 : ℝ), 2 * x * φ x ^ 2 * F x := by
    rw [← integral_add hF2φ_int h2xφ2F_int]
    refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
    simp [u₁']
    ring
  have hL : ∫ x in Ioi (0 : ℝ), x ^ 2 * TauCeti.Probability.chiPDFReal 1 1 x * F x ^ 2 =
      - ∫ x in Ioi (0 : ℝ), u₁ x * v₁' x := by
    rw [← integral_neg]
    refine setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
    rw [chiPDFReal_one_one_eq_kernel hx]
    simp [u₁, v₁', φ]
    ring
  have hR : ∫ x in Ioi (0 : ℝ), TauCeti.Probability.chiPDFReal 1 1 x ^ 3 =
      ∫ x in Ioi (0 : ℝ), φ x ^ 3 := by
    refine setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
    rw [chiPDFReal_one_one_eq_kernel hx]
  rw [hL, hibp1, neg_neg, h1_split, hF2φ_val, h2_eq, hR]
  ring

/-- `partialMax X 3 ^ 2` is integrable for identically distributed standard half-normal random
variables. -/
theorem integrable_partialMax_three_sq_halfNormal {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℕ → Ω → ℝ}
    (hlaw : ∀ i, HasLaw (X i) (TauCeti.Probability.chiMeasure 1 1) P) :
    Integrable (fun ω ↦ partialMax X 3 ω ^ 2) P := by
  have hM_meas : AEMeasurable (partialMax X 3) P :=
    aemeasurable_partialMax (fun i ↦ (hlaw i).aemeasurable) 3
  have hint2 : ∀ i : Fin 3, Integrable (fun ω ↦ X i ω ^ 2) P := fun i ↦
    (hlaw i).integrable_fun_comp (TauCeti.Probability.integrable_pow_chiMeasure 1 1 2)
  have hsum_int : Integrable (fun ω ↦ X 0 ω ^ 2 + X 1 ω ^ 2 + X 2 ω ^ 2) P :=
    ((hint2 0).add (hint2 1)).add (hint2 2)
  refine hsum_int.mono' (hM_meas.pow_const 2).aestronglyMeasurable (ae_of_all _ fun ω ↦ ?_)
  have hmax_le : partialMax X 3 ω ^ 2 ≤ X 0 ω ^ 2 + X 1 ω ^ 2 + X 2 ω ^ 2 := by
    have hsup : partialMax X 3 ω = max (X 0 ω) (max (X 1 ω) (X 2 ω)) := by
      simp [partialMax_def, Fin.univ_succ]
    rw [hsup]
    rcases max_choice (X 0 ω) (max (X 1 ω) (X 2 ω)) with h | h
    · rw [h]; linarith [sq_nonneg (X 1 ω), sq_nonneg (X 2 ω)]
    · rw [h]
      rcases max_choice (X 1 ω) (X 2 ω) with h' | h'
      · rw [h']; linarith [sq_nonneg (X 0 ω), sq_nonneg (X 2 ω)]
      · rw [h']; linarith [sq_nonneg (X 0 ω), sq_nonneg (X 1 ω)]
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact hmax_le

/-- Lemma in the `n = 3` Remark (lines 331–346): for i.i.d. standard half-normal random variables,
`E[M_3^2] = 1 + 2 * √3 / π`. -/
theorem integral_partialMax_three_sq_halfNormal {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℕ → Ω → ℝ} (hindep : iIndepFun X P)
    (hlaw : ∀ i, HasLaw (X i) (TauCeti.Probability.chiMeasure 1 1) P) :
    ∫ ω, partialMax X 3 ω ^ 2 ∂P = 1 + 2 * √3 / Real.pi := by
  have hlaw_M := hasLaw_partialMax_three_halfNormal hindep hlaw
  rw [← Function.comp_def (fun x : ℝ ↦ x ^ 2) (partialMax X 3),
    hlaw_M.integral_comp (by fun_prop : Measurable (fun x : ℝ ↦ x ^ 2)).aestronglyMeasurable]
  change (∫ x : ℝ, x ^ 2 ∂volume.withDensity fun x ↦ ENNReal.ofReal (maxThreeDensity x)) = _
  rw [TauCeti.Probability.integral_withDensity_ofReal measurable_maxThreeDensity.aemeasurable
      (ae_of_all _ maxThreeDensity_nonneg)]
  have hint_full : Integrable (fun x : ℝ ↦ maxThreeDensity x * x ^ 2) volume := by
    have hM2 := integrable_partialMax_three_sq_halfNormal hlaw
    have hcomp : Integrable (fun x : ℝ ↦ x ^ 2)
        (volume.withDensity fun x ↦ ENNReal.ofReal (maxThreeDensity x)) := by
      have hmap : volume.withDensity (fun x ↦ ENNReal.ofReal (maxThreeDensity x)) =
          P.map (partialMax X 3) := hlaw_M.map_eq.symm
      rw [hmap, integrable_map_measure
        (by fun_prop : Measurable (fun x : ℝ ↦ x ^ 2)).aestronglyMeasurable
        (aemeasurable_partialMax (fun i ↦ (hlaw i).aemeasurable) 3)]
      exact hM2
    exact (TauCeti.Probability.integrable_withDensity_ofReal_iff
      measurable_maxThreeDensity.aemeasurable
      (ae_of_all _ maxThreeDensity_nonneg)).mp hcomp
  have hzero : ∫ x in Iic (0 : ℝ), maxThreeDensity x * x ^ 2 = 0 :=
    setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ by
      simp [maxThreeDensity, TauCeti.Probability.chiPDFReal_of_nonpos hx]
  have hsplit : ∫ x : ℝ, maxThreeDensity x • x ^ 2 =
      3 * ∫ x in Ioi (0 : ℝ), x ^ 2 * TauCeti.Probability.chiPDFReal 1 1 x *
        cdf (TauCeti.Probability.chiMeasure 1 1) x ^ 2 := by
    simp_rw [smul_eq_mul]
    rw [← integral_add_compl measurableSet_Iic hint_full, hzero, zero_add, compl_Iic,
      ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
    dsimp only [maxThreeDensity]
    ring
  rw [hsplit, integral_Ioi_partialMax_three_density_sq_eq, integral_Ioi_chiPDFReal_cube]
  ring

end PartialMaxMoment

/-! ### 4. Alternative `n = 3` disproof via transcendence of `π` and numerical bounds -/

section DisproofAndBounds

private lemma cbrt_six_pow_three : ((6 : ℝ) ^ (1 / 3 : ℝ)) ^ 3 = 6 := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
  norm_num

private lemma cbrt_six_sq : ((6 : ℝ) ^ (1 / 3 : ℝ)) ^ 2 = (6 : ℝ) ^ (2 / 3 : ℝ) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
  norm_num

private lemma three_lt_six_rpow_two_thirds : (3 : ℝ) < (6 : ℝ) ^ (2 / 3 : ℝ) := by
  have hpos : (0 : ℝ) ≤ (6 : ℝ) ^ (2 / 3 : ℝ) := Real.rpow_nonneg (by norm_num) _
  by_contra hle
  push Not at hle
  have hpow : ((6 : ℝ) ^ (2 / 3 : ℝ)) ^ 3 ≤ (3 : ℝ) ^ 3 := pow_le_pow_left₀ hpos hle 3
  have hpow6 : ((6 : ℝ) ^ (2 / 3 : ℝ)) ^ 3 = 36 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    norm_num
  linarith [show (3 : ℝ) ^ 3 = 27 by norm_num]

/-- From the second-moment equality `3 + 12 / π = 6^(2/3) * (1 + 2√3 / π)`, it follows that
`π ∈ ℚ(√3, 6^(1/3))`. -/
theorem pi_mem_adjoin_sqrt_three_cbrt_six
    (heq : 3 + 12 / Real.pi = (6 : ℝ) ^ (2 / 3 : ℝ) * (1 + 2 * √3 / Real.pi)) :
    Real.pi ∈ IntermediateField.adjoin ℚ ({Real.sqrt 3, (6 : ℝ) ^ (1 / 3 : ℝ)} : Set ℝ) := by
  let α : ℝ := Real.sqrt 3
  let β : ℝ := (6 : ℝ) ^ (1 / 3 : ℝ)
  let K : IntermediateField ℚ ℝ := IntermediateField.adjoin ℚ ({α, β} : Set ℝ)
  have hα : α ∈ K := IntermediateField.subset_adjoin ℚ _ (by simp)
  have hβ : β ∈ K := IntermediateField.subset_adjoin ℚ _ (by simp)
  have hden : (3 : ℝ) - β ^ 2 ≠ 0 := by
    rw [cbrt_six_sq]
    linarith [three_lt_six_rpow_two_thirds]
  have hpi_eq : Real.pi = (2 * α * β ^ 2 - 12) / (3 - β ^ 2) := by
    have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
    have hβ2 : β ^ 2 = (6 : ℝ) ^ (2 / 3 : ℝ) := cbrt_six_sq
    have heq' : 3 + 12 / Real.pi = β ^ 2 * (1 + 2 * α / Real.pi) := by
      rw [hβ2]
      exact heq
    have hmul : (3 - β ^ 2) * Real.pi = 2 * α * β ^ 2 - 12 := by
      field_simp [hpi_ne] at heq'
      linarith
    exact eq_div_of_mul_eq hden (by linarith)
  rw [hpi_eq]
  have h2 : (2 : ℝ) ∈ K := by simp
  have h12 : (12 : ℝ) ∈ K := by simp
  have h3 : (3 : ℝ) ∈ K := by simp
  exact K.div_mem (K.sub_mem (K.mul_mem (K.mul_mem h2 hα) (K.pow_mem hβ 2)) h12)
    (K.sub_mem h3 (K.pow_mem hβ 2))

/-- The moment identity `3 + 12 / π = 6^(2/3) * (1 + 2√3 / π)` implies `IsAlgebraic ℚ π`. -/
theorem isAlgebraic_pi_of_moment_eq
    (heq : 3 + 12 / Real.pi = (6 : ℝ) ^ (2 / 3 : ℝ) * (1 + 2 * √3 / Real.pi)) :
    IsAlgebraic ℚ Real.pi := by
  let α : ℝ := Real.sqrt 3
  let β : ℝ := (6 : ℝ) ^ (1 / 3 : ℝ)
  let K : IntermediateField ℚ ℝ := IntermediateField.adjoin ℚ ({α, β} : Set ℝ)
  have hα_int : IsIntegral ℚ α := by
    refine ⟨Polynomial.X ^ 2 - Polynomial.C 3, Polynomial.monic_X_pow_sub_C 3 (by decide), ?_⟩
    simp [α, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  have hβ_int : IsIntegral ℚ β := by
    refine ⟨Polynomial.X ^ 3 - Polynomial.C 6, Polynomial.monic_X_pow_sub_C 6 (by decide), ?_⟩
    simp only [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C, eq_ratCast,
      Rat.cast_ofNat]
    rw [show β ^ 3 = 6 from cbrt_six_pow_three, sub_self]
  have hK_alg : Algebra.IsAlgebraic ℚ K := by
    refine IntermediateField.isAlgebraic_adjoin fun x hx ↦ ?_
    rcases hx with rfl | rfl
    · exact hα_int
    · exact hβ_int
  have hpi_mem : Real.pi ∈ K := pi_mem_adjoin_sqrt_three_cbrt_six heq
  rw [← IntermediateField.isAlgebraic_iff (x := (⟨Real.pi, hpi_mem⟩ : K))]
  exact Algebra.IsAlgebraic.isAlgebraic (⟨Real.pi, hpi_mem⟩ : K)

/-- **Alternative disproof for `n = 3` and the standard half-normal distribution** (Remark, lines
324–353): for three i.i.d. standard half-normal random variables, there is no constant `C` such
that `S_3 = C M_3` in distribution. -/
theorem no_identDistrib_partialSum_mul_partialMax_three_halfNormal {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : ℕ → Ω → ℝ} (hindep : iIndepFun X P)
    (hlaw : ∀ i, HasLaw (X i) (TauCeti.Probability.chiMeasure 1 1) P) (C : ℝ) :
    ¬ IdentDistrib (partialSum X 3) (fun ω ↦ C * partialMax X 3 ω) P P := by
  intro hident
  have hC : C = (6 : ℝ) ^ (1 / 3 : ℝ) :=
    const_eq_six_rpow_one_third_of_identDistrib_halfNormal hindep hlaw hident
  have hsq_ident : IdentDistrib (fun ω ↦ partialSum X 3 ω ^ 2)
      (fun ω ↦ (C * partialMax X 3 ω) ^ 2) P P :=
    hident.comp (by fun_prop : Measurable (fun x : ℝ ↦ x ^ 2))
  have hmom_eq : ∫ ω, partialSum X 3 ω ^ 2 ∂P = ∫ ω, (C * partialMax X 3 ω) ^ 2 ∂P :=
    hsq_ident.integral_eq
  have hS_mom := integral_partialSum_three_sq_halfNormal hindep hlaw
  have hM_mom := integral_partialMax_three_sq_halfNormal hindep hlaw
  have hCM_mom : ∫ ω, (C * partialMax X 3 ω) ^ 2 ∂P = C ^ 2 * (1 + 2 * √3 / Real.pi) := by
    have hfun : (fun ω ↦ (C * partialMax X 3 ω) ^ 2) = fun ω ↦ C ^ 2 * partialMax X 3 ω ^ 2 := by
      ext ω
      ring
    rw [hfun, integral_const_mul, hM_mom]
  have heq : 3 + 12 / Real.pi = (6 : ℝ) ^ (2 / 3 : ℝ) * (1 + 2 * √3 / Real.pi) := by
    rw [← hS_mom, hmom_eq, hCM_mom, hC, cbrt_six_sq]
  exact Real.transcendental_rat_pi (isAlgebraic_pi_of_moment_eq heq)

/-- Numerical proximity bounds (Remark, line 353):
`3.24 < (3 + 12 / π) / (1 + 2√3 / π) < 3.25` and deviation `< 0.005` from `3.24`. -/
theorem halfNormal_three_moment_ratio_bounds :
    3.24 < (3 + 12 / Real.pi) / (1 + 2 * √3 / Real.pi) ∧
      (3 + 12 / Real.pi) / (1 + 2 * √3 / Real.pi) < 3.25 ∧
      |(3 + 12 / Real.pi) / (1 + 2 * √3 / Real.pi) - 3.24| < 0.005 := by
  have hpi_lo : (3.141592 : ℝ) < Real.pi := Real.pi_gt_d6
  have hpi_hi : Real.pi < 3.141593 := Real.pi_lt_d6
  have hs3_lo : (1.73205 : ℝ) < √3 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have hs3_hi : √3 < 1.73206 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have hnum_lo : 3 + 12 / (3.141593 : ℝ) < 3 + 12 / Real.pi := by gcongr
  have hnum_hi : 3 + 12 / Real.pi < 3 + 12 / (3.141592 : ℝ) := by gcongr
  have hden_lo : 1 + 2 * (1.73205 : ℝ) / 3.141593 < 1 + 2 * √3 / Real.pi := by gcongr
  have hden_hi : 1 + 2 * √3 / Real.pi < 1 + 2 * (1.73206 : ℝ) / 3.141592 := by gcongr
  have hden_pos : 0 < 1 + 2 * √3 / Real.pi := by positivity
  have hrat_lo : 3.24 < (3 + 12 / Real.pi) / (1 + 2 * √3 / Real.pi) := by
    rw [lt_div_iff₀ hden_pos]
    nlinarith
  have hrat_hi : (3 + 12 / Real.pi) / (1 + 2 * √3 / Real.pi) < 3.245 := by
    rw [div_lt_iff₀ hden_pos]
    nlinarith
  refine ⟨hrat_lo, by linarith, abs_lt.mpr ⟨by linarith, by linarith⟩⟩

/-- Numerical proximity bounds (Remark, line 353):
`3.30 < 6^(2/3) < 3.31` and deviation `< 0.005` from `3.30`. -/
theorem six_rpow_two_thirds_bounds :
    3.30 < (6 : ℝ) ^ (2 / 3 : ℝ) ∧ (6 : ℝ) ^ (2 / 3 : ℝ) < 3.31 ∧
      |(6 : ℝ) ^ (2 / 3 : ℝ) - 3.30| < 0.005 := by
  have hpos : (0 : ℝ) ≤ (6 : ℝ) ^ (2 / 3 : ℝ) := Real.rpow_nonneg (by norm_num) _
  have hcube : ((6 : ℝ) ^ (2 / 3 : ℝ)) ^ 3 = 36 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    norm_num
  have hlo : (3.30 : ℝ) < (6 : ℝ) ^ (2 / 3 : ℝ) := by
    by_contra hle
    push Not at hle
    have hpow := pow_le_pow_left₀ hpos hle 3
    rw [hcube] at hpow
    norm_num at hpow
  have hhi : (6 : ℝ) ^ (2 / 3 : ℝ) < 3.305 := by
    by_contra hle
    push Not at hle
    have hpow := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 3.305) hle 3
    rw [hcube] at hpow
    norm_num at hpow
  refine ⟨hlo, by linarith, abs_lt.mpr ⟨by linarith, by linarith⟩⟩

end DisproofAndBounds

/-! ### 5. Positive `n = 2` half-normal identity `\eqref{eq:AV}` -/

section PositiveCaseTwo

/-- Deterministic identity `|x| + |y| = max |x + y| |x - y|` underlying `\eqref{eq:AV}`. -/
theorem abs_add_abs_eq_max_abs_add_sub (x y : ℝ) :
    |x| + |y| = max |x + y| |x - y| := by
  rcases le_total 0 x with hx | hx <;> rcases le_total 0 y with hy | hy
  · rw [abs_of_nonneg hx, abs_of_nonneg hy, max_eq_left]
    · rw [abs_of_nonneg (add_nonneg hx hy)]
    · rw [abs_of_nonneg (add_nonneg hx hy), abs_le]
      constructor <;> linarith
  · rw [abs_of_nonneg hx, abs_of_nonpos hy, max_eq_right]
    · rw [abs_of_nonneg (by linarith)]
      ring
    · rw [abs_of_nonneg (by linarith : 0 ≤ x - y), abs_le]
      constructor <;> linarith
  · rw [abs_of_nonpos hx, abs_of_nonneg hy, max_eq_right]
    · rw [abs_of_nonpos (by linarith)]
      ring
    · rw [abs_of_nonpos (by linarith : x - y ≤ 0), abs_le]
      constructor <;> linarith
  · rw [abs_of_nonpos hx, abs_of_nonpos hy, max_eq_left]
    · rw [abs_of_nonpos (add_nonpos hx hy)]
      ring
    · rw [abs_of_nonpos (add_nonpos hx hy), abs_le]
      constructor <;> linarith

private lemma gaussian_prod_abs_add_identDistrib {s : ℝ} (hs : 0 ≤ s) :
    IdentDistrib
      (fun p : ℝ × ℝ ↦ s * |p.1| + s * |p.2|)
      (fun p : ℝ × ℝ ↦ √2 * max (s * |p.1|) (s * |p.2|))
      ((gaussianReal 0 1).prod (gaussianReal 0 1))
      ((gaussianReal 0 1).prod (gaussianReal 0 1)) := by
  let μ₂ : Measure (ℝ × ℝ) := (gaussianReal 0 1).prod (gaussianReal 0 1)
  have hrot : μ₂.map (ContinuousLinearMap.rotation (Real.pi / 4)) = μ₂ :=
    IsGaussian.map_rotation_eq_self (integral_id_gaussianReal (μ := 0) (v := 1)) (Real.pi / 4)
  let g : ℝ × ℝ → ℝ := fun p ↦ s * |p.1| + s * |p.2|
  let h : ℝ × ℝ → ℝ := fun p ↦ √2 * max (s * |p.1|) (s * |p.2|)
  have hcomp : h ∘ ContinuousLinearMap.rotation (Real.pi / 4) = g := by
    ext p
    simp only [Function.comp_apply, g, h, ContinuousLinearMap.rotation_apply, smul_eq_mul,
      Real.cos_pi_div_four, Real.sin_pi_div_four]
    have hsqrt2 : (√2 : ℝ) ≠ 0 := (Real.sqrt_pos.mpr two_pos).ne'
    have hsq2 : √2 * √2 = 2 := Real.mul_self_sqrt zero_le_two
    have hp1 : √2 / 2 * p.1 + √2 / 2 * p.2 = (p.1 + p.2) / √2 := by
      calc
        √2 / 2 * p.1 + √2 / 2 * p.2 = (√2 * √2 / 2) * ((p.1 + p.2) / √2) := by
          field_simp [hsqrt2]
        _ = (p.1 + p.2) / √2 := by rw [hsq2]; ring
    have hp2 : -(√2 / 2) * p.1 + √2 / 2 * p.2 = -(p.1 - p.2) / √2 := by
      calc
        -(√2 / 2) * p.1 + √2 / 2 * p.2 = (√2 * √2 / 2) * (-(p.1 - p.2) / √2) := by
          field_simp [hsqrt2]
          ring
        _ = -(p.1 - p.2) / √2 := by rw [hsq2]; ring
    have hmono : Monotone (fun t : ℝ ↦ s * t / √2) := fun a b hab ↦
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hab hs) (Real.sqrt_nonneg 2)
    rw [hp1, hp2, abs_div, abs_div, abs_neg, abs_of_pos (Real.sqrt_pos.mpr two_pos),
      ← mul_div_assoc, ← mul_div_assoc, ← hmono.map_max, mul_div_cancel₀ _ hsqrt2,
      ← abs_add_abs_eq_max_abs_add_sub, mul_add]
  have hmap : μ₂.map g = μ₂.map h := by
    rw [← hcomp, ← Measure.map_map (by fun_prop) (by fun_prop), hrot]
  exact ⟨(by fun_prop : Measurable g).aemeasurable, (by fun_prop : Measurable h).aemeasurable, hmap⟩

/-- Positive `n = 2` identity `\eqref{eq:AV}` (lines 69–72) for two independent half-normal
variables `X₀, X₁ ∼ chiMeasure 1 s` (`0 < s`): `X₀ + X₁` and `√2 * max X₀ X₁` are identically
distributed. -/
theorem identDistrib_add_sqrt_two_mul_max_halfNormal {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X₀ X₁ : Ω → ℝ} {s : ℝ} (hs : 0 < s)
    (hindep : IndepFun X₀ X₁ P)
    (hX₀ : HasLaw X₀ (TauCeti.Probability.chiMeasure 1 s) P)
    (hX₁ : HasLaw X₁ (TauCeti.Probability.chiMeasure 1 s) P) :
    IdentDistrib (fun ω ↦ X₀ ω + X₁ ω) (fun ω ↦ √2 * max (X₀ ω) (X₁ ω)) P P := by
  have : IsProbabilityMeasure (TauCeti.Probability.chiMeasure 1 s) :=
    TauCeti.Probability.isProbabilityMeasure_chiMeasure zero_le_one hs
  have : IsProbabilityMeasure P := hX₀.isProbabilityMeasure
  have hpair : HasLaw (fun ω ↦ (X₀ ω, X₁ ω))
      ((TauCeti.Probability.chiMeasure 1 s).prod (TauCeti.Probability.chiMeasure 1 s)) P :=
    hindep.hasLaw_prod hX₀ hX₁
  have hchi_s : (gaussianReal 0 1).map (fun x ↦ s * |x|) = TauCeti.Probability.chiMeasure 1 s := by
    rw [show (fun x : ℝ ↦ s * |x|) = (fun y : ℝ ↦ s * y) ∘ (|·|) from rfl,
      ← Measure.map_map (by fun_prop) (by fun_prop), halfNormalMeasure_eq_gaussianReal_map_abs,
      TauCeti.Probability.chiMeasure_map_const_mul hs, mul_one]
  have hprod_eq : ((gaussianReal 0 1).prod (gaussianReal 0 1)).map
      (fun p : ℝ × ℝ ↦ (s * |p.1|, s * |p.2|)) =
      (TauCeti.Probability.chiMeasure 1 s).prod (TauCeti.Probability.chiMeasure 1 s) := by
    rw [show (fun p : ℝ × ℝ ↦ (s * |p.1|, s * |p.2|)) =
        Prod.map (fun x : ℝ ↦ s * |x|) (fun y : ℝ ↦ s * |y|) from rfl,
      ← Measure.map_prod_map (gaussianReal 0 1) (gaussianReal 0 1) (by fun_prop) (by fun_prop),
      hchi_s]
  have hident_base := gaussian_prod_abs_add_identDistrib hs.le
  have hS_meas : AEMeasurable (fun ω ↦ X₀ ω + X₁ ω) P := hX₀.aemeasurable.add hX₁.aemeasurable
  have hM_meas : AEMeasurable (fun ω ↦ √2 * max (X₀ ω) (X₁ ω)) P :=
    (hX₀.aemeasurable.sup hX₁.aemeasurable).const_mul √2
  refine ⟨hS_meas, hM_meas, ?_⟩
  have hmap1 : P.map (fun ω ↦ X₀ ω + X₁ ω) =
      ((gaussianReal 0 1).prod (gaussianReal 0 1)).map (fun p : ℝ × ℝ ↦ s * |p.1| + s * |p.2|) := by
    rw [show (fun ω ↦ X₀ ω + X₁ ω) = (fun q : ℝ × ℝ ↦ q.1 + q.2) ∘ (fun ω ↦ (X₀ ω, X₁ ω)) from rfl,
      ← AEMeasurable.map_map_of_aemeasurable (by fun_prop) hpair.aemeasurable,
      hpair.map_eq, ← hprod_eq, Measure.map_map (by fun_prop) (by fun_prop)]
    rfl
  have hmap2 : P.map (fun ω ↦ √2 * max (X₀ ω) (X₁ ω)) =
      ((gaussianReal 0 1).prod (gaussianReal 0 1)).map
        (fun p : ℝ × ℝ ↦ √2 * max (s * |p.1|) (s * |p.2|)) := by
    rw [show (fun ω ↦ √2 * max (X₀ ω) (X₁ ω)) =
        (fun q : ℝ × ℝ ↦ √2 * max q.1 q.2) ∘ (fun ω ↦ (X₀ ω, X₁ ω)) from rfl,
      ← AEMeasurable.map_map_of_aemeasurable (by fun_prop) hpair.aemeasurable,
      hpair.map_eq, ← hprod_eq, Measure.map_map (by fun_prop) (by fun_prop)]
    rfl
  rw [hmap1, hmap2, hident_base.map_eq]

/-- Positive `n = 2` identity `\eqref{eq:AV}` (lines 69–72) in `partialSum` / `partialMax` form:
for i.i.d. half-normal variables `X` with law `chiMeasure 1 s` (`0 < s`),
`partialSum X 2 ≃ √2 * partialMax X 2`. -/
theorem identDistrib_partialSum_two_sqrt_two_mul_partialMax_halfNormal {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {X : ℕ → Ω → ℝ} {s : ℝ} (hs : 0 < s)
    (hindep : iIndepFun X P)
    (hlaw : ∀ i, HasLaw (X i) (TauCeti.Probability.chiMeasure 1 s) P) :
    IdentDistrib (partialSum X 2) (fun ω ↦ √2 * partialMax X 2 ω) P P := by
  have h01 : IndepFun (X 0) (X 1) P := hindep.indepFun (by decide : (0 : ℕ) ≠ 1)
  have hident := identDistrib_add_sqrt_two_mul_max_halfNormal hs h01 (hlaw 0) (hlaw 1)
  have hS : partialSum X 2 = fun ω ↦ X 0 ω + X 1 ω := by
    ext ω
    simp [partialSum_def, Fin.sum_univ_two]
  have hM : (fun ω ↦ √2 * partialMax X 2 ω) = fun ω ↦ √2 * max (X 0 ω) (X 1 ω) := by
    ext ω
    simp [partialMax_def, Fin.univ_succ]
  rw [hS, hM]
  exact hident

end PositiveCaseTwo

end Papers.arxiv_2604_10395
