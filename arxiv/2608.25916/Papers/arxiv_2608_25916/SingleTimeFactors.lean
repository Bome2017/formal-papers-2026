module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sandeep Jangid, Aman Kumbhakar, Juliane U.
   Klamser, Tridib Sadhu, "Current fluctuations in a gas of active Ornstein-Uhlenbeck
   particles", arXiv:2608.25916 (v1), https://arxiv.org/abs/2608.25916. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_25916.Defs

import PaperLib.Probability.GaussianTail.MillsRatio
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Group.Convolution
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Probability.Distributions.Gaussian.Cdf

/-!
# Active Ornstein–Uhlenbeck Gas: Single-Time Tail Integrals and Annealed CGFs

This module establishes the complementary error function tail integrals for the single-particle
AOUP propagators, explicit formulas and positivity of the single-particle generating factors, and
the exact annealed-position single-time cumulant generating functions (CGFs) together with the
Gallavotti–Cohen fluctuation symmetry.

## Main declarations

* `integral_Ioi_quenchedPropagator`, `integral_Iic_quenchedPropagator`,
  `integral_Ioi_annealedPropagator`, `integral_Iic_annealedPropagator` — half-line tail integrals
  of `quenchedPropagator` and `annealedPropagator` in terms of `TauCeti.Real.erfc`.
* `singleParticleFactor_eq_of_nonpos`, `singleParticleFactor_eq_of_pos`,
  `singleParticleFactor_pos`, `annealedParticleFactor_eq_of_nonpos`,
  `annealedParticleFactor_eq_of_pos`, `annealedParticleFactor_pos` — explicit `erfc` expressions
  and strict positivity of the single-particle current generating factors.
* `cgfAnAn_eq`, `cgfAnQu_eq_cgfAnAn`, `cgfAnAn_gallavottiCohen`, `cgfAnQu_gallavottiCohen` —
  exact annealed-position single-time CGFs and Gallavotti–Cohen symmetry.

## Source correspondence

* `Main.tex` (`arXiv:2608.25916v1`), Section "Main results" (`eq: result aa`, lines 163–167)
  and Section "Derivation" (`eq: evolution average`–`eq: A Q average`,
  `eq: Single Particle Propagator`, `eq: tilde propagator`).
-/

public section

noncomputable section

open MeasureTheory Set Real ProbabilityTheory Filter
open scoped NNReal Topology ENNReal

namespace Papers.arxiv_2608_25916

/-! ### Complementary error function tail bounds and half-line integrals -/

/-- Upper Gaussian tail bound `\mathrm{erfc}(z) \le e^{-z^2}` for `z \ge 0`. -/
lemma erfc_le_exp_neg_sq {z : ℝ} (hz : 0 ≤ z) :
    TauCeti.Real.erfc z ≤ Real.exp (-z ^ 2) := by
  have hq := gaussianQ_le_half_mul_exp_neg_sq_div_two (x := √2 * z) (by positivity)
  rw [gaussianQ_eq_erfc_div_two] at hq
  have harg : √2 * z / √2 = z := by field_simp
  have hexp : -(√2 * z) ^ 2 / 2 = -z ^ 2 := by rw [mul_pow, Real.sq_sqrt zero_le_two]; ring
  rw [harg, hexp] at hq
  linarith

/-- Integrability of `TauCeti.Real.erfc` on `(0, \infty)`. -/
lemma integrableOn_erfc_Ioi : IntegrableOn TauCeti.Real.erfc (Ioi (0 : ℝ)) := by
  refine (integrable_exp_neg_mul_sq one_pos).integrableOn.mono'
    TauCeti.Real.continuous_erfc.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with z hz
  rw [Real.norm_of_nonneg (TauCeti.Real.erfc_pos z).le]
  simpa using erfc_le_exp_neg_sq (le_of_lt hz)

/-- Exact half-line integral `\int_0^\infty \mathrm{erfc}(z)\,dz = 1/\sqrt{\pi}`. -/
lemma integral_Ioi_erfc : ∫ z in Ioi (0 : ℝ), TauCeti.Real.erfc z = 1 / √π := by
  let F : ℝ → ℝ := fun z => z * TauCeti.Real.erfc z - (1 / √π) * Real.exp (-z ^ 2)
  have hderiv : ∀ z : ℝ, HasDerivAt F (TauCeti.Real.erfc z) z := fun z => by
    have h1 := (hasDerivAt_id' z).mul (TauCeti.Real.hasDerivAt_erfc z)
    have h2 := ((Real.hasDerivAt_exp (-z ^ 2)).comp z
      ((hasDerivAt_pow 2 z).neg)).const_mul (1 / √π)
    exact ((h1.sub h2).congr_of_eventuallyEq (Eventually.of_forall fun x => by
      dsimp [F])).congr_deriv (by ring)
  have hint : ∀ R : ℝ, ∫ z in (0 : ℝ)..R, TauCeti.Real.erfc z = F R - F 0 := fun R =>
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun z _ => hderiv z)
      (TauCeti.Real.continuous_erfc.intervalIntegrable 0 R)
  have htend1 : Tendsto (fun R : ℝ => R * TauCeti.Real.erfc R) atTop (𝓝 0) := by
    have ht : Tendsto (fun R : ℝ => R * Real.exp (-R ^ 2)) atTop (𝓝 0) := by
      have hsub : ∀ᶠ R : ℝ in atTop, R * Real.exp (-R ^ 2) ≤ R * Real.exp (-R) := by
        filter_upwards [eventually_ge_atTop (1 : ℝ)] with R hR
        exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) (by linarith)
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
        (by simpa using Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1) ?_ hsub
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with R hR; positivity
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht ?_ ?_
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with R hR
      exact mul_nonneg hR (TauCeti.Real.erfc_pos R).le
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with R hR
      exact mul_le_mul_of_nonneg_left (erfc_le_exp_neg_sq hR) hR
  have htend2 : Tendsto (fun R : ℝ => (1 / √π) * Real.exp (-R ^ 2)) atTop (𝓝 0) := by
    have hsq : Tendsto (fun R : ℝ => -R ^ 2) atTop atBot :=
      tendsto_neg_atBot_iff.mpr (tendsto_pow_atTop (by norm_num))
    simpa using (Real.tendsto_exp_atBot.comp hsq).const_mul (1 / √π)
  have htendF : Tendsto (fun R : ℝ => F R - F 0) atTop (𝓝 (1 / √π)) := by
    have hF0 : F 0 = -(1 / √π) := by simp [F]
    have hFlim : Tendsto F atTop (𝓝 0) := by simpa [F] using htend1.sub htend2
    simpa [hF0] using hFlim.sub_const (F 0)
  have hlim := MeasureTheory.intervalIntegral_tendsto_integral_Ioi (μ := volume)
    (f := TauCeti.Real.erfc) 0 integrableOn_erfc_Ioi tendsto_id
  exact tendsto_nhds_unique hlim (htendF.congr fun R => (hint R).symm)

private lemma singleTime_integral_Ioi_comp_div_pos {f : ℝ → ℝ} {c : ℝ} (hc : 0 < c) :
    ∫ y in Ioi (0 : ℝ), f (y / c) = c * ∫ z in Ioi (0 : ℝ), f z := by
  have h1 : (fun y : ℝ => f (y / c)) = fun y : ℝ => f (c⁻¹ * y) := by ext y; rw [div_eq_inv_mul]
  rw [h1, MeasureTheory.integral_comp_mul_left_Ioi f 0 (inv_pos.mpr hc)]
  simp [smul_eq_mul]

private lemma singleTime_integral_Iic_neg_zero (f : ℝ → ℝ) :
    ∫ y in Iic (0 : ℝ), f (-y) = ∫ y in Ioi (0 : ℝ), f y := by
  simpa only [neg_zero] using integral_comp_neg_Iic (0 : ℝ) f

/-- Integrability of `y ↦ \mathrm{erfc}(y / c)` on `(0, \infty)` for `c > 0`. -/
lemma integrableOn_erfc_div_Ioi {c : ℝ} (hc : 0 < c) :
    IntegrableOn (fun y : ℝ => TauCeti.Real.erfc (y / c)) (Ioi (0 : ℝ)) := by
  refine (integrable_exp_neg_mul_sq (b := c⁻¹ ^ 2) (by positivity)).integrableOn.mono'
    (TauCeti.Real.continuous_erfc.comp (continuous_id.div_const c)).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
  rw [Real.norm_of_nonneg (TauCeti.Real.erfc_pos _).le]
  calc TauCeti.Real.erfc (y / c) ≤ Real.exp (-(y / c) ^ 2) :=
        erfc_le_exp_neg_sq (div_nonneg (le_of_lt hy) hc.le)
    _ = Real.exp (-(c⁻¹ ^ 2) * y ^ 2) := by congr 1; ring

/-- Integrability of `y ↦ \mathrm{erfc}(-y / c)` on `(-\infty, 0]` for `c > 0`. -/
lemma integrableOn_erfc_neg_div_Iic {c : ℝ} (hc : 0 < c) :
    IntegrableOn (fun y : ℝ => TauCeti.Real.erfc (-y / c)) (Iic (0 : ℝ)) := by
  refine (integrable_exp_neg_mul_sq (b := c⁻¹ ^ 2) (by positivity)).integrableOn.mono'
    (TauCeti.Real.continuous_erfc.comp (continuous_neg.div_const c)).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Iic] with y hy
  rw [Real.norm_of_nonneg (TauCeti.Real.erfc_pos _).le]
  calc TauCeti.Real.erfc (-y / c) ≤ Real.exp (-(-y / c) ^ 2) :=
        erfc_le_exp_neg_sq (div_nonneg (neg_nonneg.mpr hy) hc.le)
    _ = Real.exp (-(c⁻¹ ^ 2) * y ^ 2) := by congr 1; ring

/-- Strict positivity of `1 + \frac{e^a - 1}{2}\mathrm{erfc}(z)` for all `a, z ∈ ℝ`. -/
lemma one_add_half_erfc_pos (a z : ℝ) :
    0 < 1 + (Real.exp a - 1) / 2 * TauCeti.Real.erfc z := by
  have hp0 : 0 < TauCeti.Real.erfc z / 2 := by linarith [TauCeti.Real.erfc_pos z]
  have hp1 : TauCeti.Real.erfc z / 2 < 1 := by linarith [TauCeti.Real.erfc_lt_two z]
  have hexp : 0 < Real.exp a := Real.exp_pos a
  have hconv : 1 + (Real.exp a - 1) / 2 * TauCeti.Real.erfc z =
      (1 - TauCeti.Real.erfc z / 2) * 1 + (TauCeti.Real.erfc z / 2) * Real.exp a := by ring
  rw [hconv]; nlinarith

/-- Uniform logarithmic bound `|\ln(1 + \frac{e^a - 1}{2}\mathrm{erfc}(z))| \le |a|`. -/
lemma abs_log_one_add_half_erfc_le (a z : ℝ) :
    |Real.log (1 + (Real.exp a - 1) / 2 * TauCeti.Real.erfc z)| ≤ |a| := by
  have hp0 : 0 < TauCeti.Real.erfc z / 2 := by linarith [TauCeti.Real.erfc_pos z]
  have hp1 : TauCeti.Real.erfc z / 2 < 1 := by linarith [TauCeti.Real.erfc_lt_two z]
  set q := 1 + (Real.exp a - 1) / 2 * TauCeti.Real.erfc z
  have hqpos : 0 < q := one_add_half_erfc_pos a z
  have hqeq : q = (1 - TauCeti.Real.erfc z / 2) + (TauCeti.Real.erfc z / 2) * Real.exp a := by
    dsimp [q]; ring
  rcases le_total 0 a with ha | ha
  · have he : 1 ≤ Real.exp a := Real.one_le_exp ha
    have h1 : 1 ≤ q := by rw [hqeq]; nlinarith
    have h2 : q ≤ Real.exp a := by rw [hqeq]; nlinarith
    rw [abs_of_nonneg (Real.log_nonneg h1), abs_of_nonneg ha]
    exact (Real.log_le_log hqpos h2).trans_eq (Real.log_exp a)
  · have he : Real.exp a ≤ 1 := Real.exp_le_one_iff.mpr ha
    have h1 : Real.exp a ≤ q := by rw [hqeq]; nlinarith
    have h2 : q ≤ 1 := by rw [hqeq]; nlinarith
    rw [abs_of_nonpos (Real.log_nonpos hqpos.le h2), abs_of_nonpos ha]
    have hlog := (Real.log_exp a).symm.trans_le (Real.log_le_log (Real.exp_pos a) h1)
    linarith

/-- Tail logarithmic bound `|\ln(1 + \frac{e^a - 1}{2}\mathrm{erfc}(z))| \le |e^a - 1|
\mathrm{erfc}(z)` for `z \ge 0`. -/
lemma abs_log_one_add_half_erfc_le_erfc (a : ℝ) {z : ℝ} (hz : 0 ≤ z) :
    |Real.log (1 + (Real.exp a - 1) / 2 * TauCeti.Real.erfc z)| ≤
      |Real.exp a - 1| * TauCeti.Real.erfc z := by
  set q := 1 + (Real.exp a - 1) / 2 * TauCeti.Real.erfc z
  have hqpos : 0 < q := one_add_half_erfc_pos a z
  have he0 : 0 < TauCeti.Real.erfc z := TauCeti.Real.erfc_pos z
  have he1 : TauCeti.Real.erfc z ≤ 1 := by
    simpa using TauCeti.Real.strictAnti_erfc.antitone hz
  rcases le_total 0 a with ha | ha
  · have he : 1 ≤ Real.exp a := Real.one_le_exp ha
    rw [abs_of_nonneg (Real.log_nonneg (by dsimp [q]; nlinarith)),
      abs_of_nonneg (sub_nonneg.mpr he)]
    have hlog := Real.log_le_sub_one_of_pos hqpos
    dsimp [q] at hlog ⊢; nlinarith
  · have he : Real.exp a ≤ 1 := Real.exp_le_one_iff.mpr ha
    have hexp_pos : 0 < Real.exp a := Real.exp_pos a
    have hq1 : q ≤ 1 := by dsimp [q]; nlinarith
    have hqhalf : (1 / 2 : ℝ) ≤ q := by dsimp [q]; nlinarith
    rw [abs_of_nonpos (Real.log_nonpos hqpos.le hq1), abs_of_nonpos (sub_nonpos.mpr he)]
    have hinv : Real.log q⁻¹ ≤ q⁻¹ - 1 := Real.log_le_sub_one_of_pos (inv_pos.mpr hqpos)
    rw [Real.log_inv] at hinv
    have hbound : q⁻¹ - 1 ≤ 2 * (1 - q) := by
      rw [show q⁻¹ - 1 = (1 - q) / q from by field_simp, div_le_iff₀ hqpos]; nlinarith
    have h1q : 1 - q = (1 - Real.exp a) / 2 * TauCeti.Real.erfc z := by dsimp [q]; ring
    linarith

/-! ### Exact tail integrals of propagators and particle factors -/

private lemma integral_Ioi_gaussianPDFReal_zero {m v : ℝ} (hv_pos : 0 < v) :
    ∫ x in Ioi (0 : ℝ), gaussianPDFReal m (Real.toNNReal v) x =
      TauCeti.Real.erfc (-m / (√2 * √v)) / 2 := by
  have hv : Real.toNNReal v ≠ 0 := by rw [ne_eq, Real.toNNReal_eq_zero, not_le]; exact hv_pos
  have hmeas : (gaussianReal m (Real.toNNReal v)).real (Ioi (0 : ℝ)) =
      ∫ x in Ioi (0 : ℝ), gaussianPDFReal m (Real.toNNReal v) x := by
    rw [measureReal_def, gaussianReal_apply_eq_integral _ hv,
      ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Ioi fun x _ =>
        gaussianPDFReal_nonneg _ _ x)]
  rw [← hmeas, TauCeti.Probability.measureReal_Ioi_gaussianReal _ hv 0]
  have hsqrt : √(2 * (Real.toNNReal v : ℝ)) = √2 * √v := by
    rw [Real.coe_toNNReal _ hv_pos.le, Real.sqrt_mul zero_le_two]
  rw [zero_sub, hsqrt]

private lemma integral_Iic_gaussianPDFReal_zero {m v : ℝ} (hv_pos : 0 < v) :
    ∫ x in Iic (0 : ℝ), gaussianPDFReal m (Real.toNNReal v) x =
      TauCeti.Real.erfc (m / (√2 * √v)) / 2 := by
  have hv : Real.toNNReal v ≠ 0 := by rw [ne_eq, Real.toNNReal_eq_zero, not_le]; exact hv_pos
  rw [TauCeti.Probability.integral_Iic_gaussianPDFReal _ hv 0]
  have hsqrt : √(2 * (Real.toNNReal v : ℝ)) = √2 * √v := by
    rw [Real.coe_toNNReal _ hv_pos.le, Real.sqrt_mul zero_le_two]
  rw [zero_sub, hsqrt, neg_div, TauCeti.Real.erf_neg, TauCeti.Real.erfc_def]; ring

/-- Exact upper-half-line tail integral of the quenched propagator `g_t(x \mid y, u)`. -/
theorem integral_Ioi_quenchedPropagator {D τ t : ℝ} (hD : 0 < D) (hτ : 0 < τ)
    (pe y u : ℝ) (ht : 0 < t) :
    ∫ x in Ioi (0 : ℝ), quenchedPropagator D τ pe t y u x =
      TauCeti.Real.erfc (-meanPos τ y u t / (√2 * quenchedStd D τ pe t)) / 2 := by
  simp only [quenchedPropagator_apply, quenchedStd_apply]
  exact integral_Ioi_gaussianPDFReal_zero (quenchedVar_pos hD hτ pe ht)

/-- Exact lower-half-line tail integral of the quenched propagator `g_t(x \mid y, u)`. -/
theorem integral_Iic_quenchedPropagator {D τ t : ℝ} (hD : 0 < D) (hτ : 0 < τ)
    (pe y u : ℝ) (ht : 0 < t) :
    ∫ x in Iic (0 : ℝ), quenchedPropagator D τ pe t y u x =
      TauCeti.Real.erfc (meanPos τ y u t / (√2 * quenchedStd D τ pe t)) / 2 := by
  simp only [quenchedPropagator_apply, quenchedStd_apply]
  exact integral_Iic_gaussianPDFReal_zero (quenchedVar_pos hD hτ pe ht)

/-- Exact upper-half-line tail integral of the velocity-averaged propagator
`\tilde{g}_t(x \mid y)`. -/
theorem integral_Ioi_annealedPropagator {D τ t : ℝ} (hD : 0 < D) (hτ : 0 < τ)
    (pe y : ℝ) (ht : 0 < t) :
    ∫ x in Ioi (0 : ℝ), annealedPropagator D τ pe t y x =
      TauCeti.Real.erfc (-y / (√2 * annealedStd D τ pe t)) / 2 := by
  simp only [annealedPropagator_apply, annealedStd_apply]
  exact integral_Ioi_gaussianPDFReal_zero (annealedVar_pos hD hτ pe ht)

/-- Exact lower-half-line tail integral of the velocity-averaged propagator
`\tilde{g}_t(x \mid y)`. -/
theorem integral_Iic_annealedPropagator {D τ t : ℝ} (hD : 0 < D) (hτ : 0 < τ)
    (pe y : ℝ) (ht : 0 < t) :
    ∫ x in Iic (0 : ℝ), annealedPropagator D τ pe t y x =
      TauCeti.Real.erfc (y / (√2 * annealedStd D τ pe t)) / 2 := by
  simp only [annealedPropagator_apply, annealedStd_apply]
  exact integral_Iic_gaussianPDFReal_zero (annealedVar_pos hD hτ pe ht)

/-- Explicit `erfc` formula for `singleParticleFactor` when `y \le 0`. -/
theorem singleParticleFactor_eq_of_nonpos {D τ t : ℝ} (hD : 0 < D) (hτ : 0 < τ)
    (pe lam y u : ℝ) (ht : 0 < t) (hy : y ≤ 0) :
    singleParticleFactor D τ pe t lam y u =
      1 + (Real.exp lam - 1) / 2 *
        TauCeti.Real.erfc (-meanPos τ y u t / (√2 * quenchedStd D τ pe t)) := by
  rw [singleParticleFactor_of_nonpos hy, integral_Ioi_quenchedPropagator hD hτ pe y u ht]; ring

/-- Explicit `erfc` formula for `singleParticleFactor` when `0 < y`. -/
theorem singleParticleFactor_eq_of_pos {D τ t : ℝ} (hD : 0 < D) (hτ : 0 < τ)
    (pe lam y u : ℝ) (ht : 0 < t) (hy : 0 < y) :
    singleParticleFactor D τ pe t lam y u =
      1 + (Real.exp (-lam) - 1) / 2 *
        TauCeti.Real.erfc (meanPos τ y u t / (√2 * quenchedStd D τ pe t)) := by
  rw [singleParticleFactor_of_pos hy, integral_Iic_quenchedPropagator hD hτ pe y u ht]; ring

/-- Strict positivity of `singleParticleFactor` for all `y, u, \lambda`. -/
theorem singleParticleFactor_pos {D τ t : ℝ} (hD : 0 < D) (hτ : 0 < τ)
    (pe lam y u : ℝ) (ht : 0 < t) :
    0 < singleParticleFactor D τ pe t lam y u := by
  rcases le_or_gt y 0 with hy | hy
  · rw [singleParticleFactor_eq_of_nonpos hD hτ pe lam y u ht hy]; exact one_add_half_erfc_pos _ _
  · rw [singleParticleFactor_eq_of_pos hD hτ pe lam y u ht hy]; exact one_add_half_erfc_pos _ _

/-- Explicit `erfc` formula for `annealedParticleFactor` when `y \le 0`. -/
theorem annealedParticleFactor_eq_of_nonpos {D τ t : ℝ} (hD : 0 < D) (hτ : 0 < τ)
    (pe lam y : ℝ) (ht : 0 < t) (hy : y ≤ 0) :
    annealedParticleFactor D τ pe t lam y =
      1 + (Real.exp lam - 1) / 2 * TauCeti.Real.erfc (-y / (√2 * annealedStd D τ pe t)) := by
  rw [annealedParticleFactor_of_nonpos hy, integral_Ioi_annealedPropagator hD hτ pe y ht]; ring

/-- Explicit `erfc` formula for `annealedParticleFactor` when `0 < y`. -/
theorem annealedParticleFactor_eq_of_pos {D τ t : ℝ} (hD : 0 < D) (hτ : 0 < τ)
    (pe lam y : ℝ) (ht : 0 < t) (hy : 0 < y) :
    annealedParticleFactor D τ pe t lam y =
      1 + (Real.exp (-lam) - 1) / 2 * TauCeti.Real.erfc (y / (√2 * annealedStd D τ pe t)) := by
  rw [annealedParticleFactor_of_pos hy, integral_Iic_annealedPropagator hD hτ pe y ht]; ring

/-- Strict positivity of `annealedParticleFactor` for all `y, \lambda`. -/
theorem annealedParticleFactor_pos {D τ t : ℝ} (hD : 0 < D) (hτ : 0 < τ)
    (pe lam y : ℝ) (ht : 0 < t) :
    0 < annealedParticleFactor D τ pe t lam y := by
  rcases le_or_gt y 0 with hy | hy
  · rw [annealedParticleFactor_eq_of_nonpos hD hτ pe lam y ht hy]; exact one_add_half_erfc_pos _ _
  · rw [annealedParticleFactor_eq_of_pos hD hτ pe lam y ht hy]; exact one_add_half_erfc_pos _ _

/-! ### Annealed-position single-time CGFs and Gallavotti–Cohen symmetry -/

/-- Exact closed-form single-time CGF `\mu_{\mathrm{an},\mathrm{an}}(\lambda)`
(Eq. (4) of the paper). -/
theorem cgfAnAn_eq {D τ t : ℝ} (hD : 0 < D) (hτ : 0 < τ) (pe ρa ρb : ℝ) (ht : 0 < t)
    (lam : ℝ) :
    cgfAnAn D τ pe ρa ρb t lam =
      (annealedStd D τ pe t / √(2 * π)) *
        (ρa * (Real.exp lam - 1) + ρb * (Real.exp (-lam) - 1)) := by
  rw [cgfAnAn_apply]
  have hσpos : 0 < annealedStd D τ pe t := annealedStd_pos hD hτ pe ht
  have hcpos : 0 < √2 * annealedStd D τ pe t := by positivity
  let f : ℝ → ℝ := fun y =>
    domainWallDensity ρa ρb y * (annealedParticleFactor D τ pe t lam y - 1)
  have hf_left : IntegrableOn f (Iic (0 : ℝ)) := by
    refine Integrable.congr
      ((integrableOn_erfc_neg_div_Iic hcpos).const_mul (ρa * ((Real.exp lam - 1) / 2))) ?_
    filter_upwards [ae_restrict_mem measurableSet_Iic] with y hy
    change y ≤ 0 at hy
    simp only [f, domainWallDensity_of_nonpos hy,
      annealedParticleFactor_eq_of_nonpos hD hτ pe lam y ht hy]; ring
  have hf_right : IntegrableOn f (Ioi (0 : ℝ)) := by
    refine Integrable.congr
      ((integrableOn_erfc_div_Ioi hcpos).const_mul (ρb * ((Real.exp (-lam) - 1) / 2))) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    change 0 < y at hy
    simp only [f, domainWallDensity_of_pos hy,
      annealedParticleFactor_eq_of_pos hD hτ pe lam y ht hy]; ring
  rw [← intervalIntegral.integral_Iic_add_Ioi hf_left hf_right]
  have hsqrt : √(2 * π) = √2 * √π := Real.sqrt_mul zero_le_two π
  have hI_left : ∫ y in Iic (0 : ℝ), f y =
      (annealedStd D τ pe t / √(2 * π)) * (ρa * (Real.exp lam - 1)) := by
    have hcongr : ∫ y in Iic (0 : ℝ), f y = ∫ y in Iic (0 : ℝ), ρa * ((Real.exp lam - 1) / 2) *
        TauCeti.Real.erfc (-y / (√2 * annealedStd D τ pe t)) := by
      refine setIntegral_congr_fun measurableSet_Iic fun y hy => ?_
      change y ≤ 0 at hy
      simp only [f, domainWallDensity_of_nonpos hy,
        annealedParticleFactor_eq_of_nonpos hD hτ pe lam y ht hy]; ring
    rw [hcongr, integral_const_mul, singleTime_integral_Iic_neg_zero
      (fun z : ℝ => TauCeti.Real.erfc (z / (√2 * annealedStd D τ pe t))),
      singleTime_integral_Ioi_comp_div_pos hcpos, integral_Ioi_erfc, hsqrt]
    field_simp
    rw [Real.sq_sqrt zero_le_two]
  have hI_right : ∫ y in Ioi (0 : ℝ), f y =
      (annealedStd D τ pe t / √(2 * π)) * (ρb * (Real.exp (-lam) - 1)) := by
    have hcongr : ∫ y in Ioi (0 : ℝ), f y = ∫ y in Ioi (0 : ℝ), ρb * ((Real.exp (-lam) - 1) / 2) *
        TauCeti.Real.erfc (y / (√2 * annealedStd D τ pe t)) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun y hy => ?_
      change 0 < y at hy
      simp only [f, domainWallDensity_of_pos hy,
        annealedParticleFactor_eq_of_pos hD hτ pe lam y ht hy]; ring
    rw [hcongr, integral_const_mul, singleTime_integral_Ioi_comp_div_pos hcpos,
      integral_Ioi_erfc, hsqrt]
    field_simp
    rw [Real.sq_sqrt zero_le_two]
  rw [hI_left, hI_right]; ring

private lemma integral_maxwellBoltzmannPDF_mul_setIntegral_quenchedPropagator
    {D τ pe t : ℝ} (hD : 0 < D) (hτ : 0 < τ) (hpe : 0 < pe) (ht : 0 < t)
    (y : ℝ) {s : Set ℝ} (hs : MeasurableSet s) :
    ∫ u : ℝ, maxwellBoltzmannPDF D τ pe u *
        ∫ x in s, quenchedPropagator D τ pe t y u x =
      ∫ x in s, annealedPropagator D τ pe t y x := by
  let vu : ℝ≥0 := Real.toNNReal (D * pe ^ 2 / τ)
  let vq : ℝ≥0 := Real.toNNReal (quenchedVar D τ pe t)
  let va : ℝ≥0 := Real.toNNReal (annealedVar D τ pe t)
  let cd : ℝ := τ * (1 - Real.exp (-t / τ))
  have hvu_pos : 0 < D * pe ^ 2 / τ := by positivity
  have hvu_ne : vu ≠ 0 := by rw [ne_eq, Real.toNNReal_eq_zero, not_le]; exact hvu_pos
  have hvq_pos : 0 < quenchedVar D τ pe t := quenchedVar_pos hD hτ pe ht
  have hvq_ne : vq ≠ 0 := by rw [ne_eq, Real.toNNReal_eq_zero, not_le]; exact hvq_pos
  have hva_pos : 0 < annealedVar D τ pe t := annealedVar_pos hD hτ pe ht
  have hva_ne : va ≠ 0 := by rw [ne_eq, Real.toNNReal_eq_zero, not_le]; exact hva_pos
  have hvar_sum : NNReal.mk (cd ^ 2) (sq_nonneg cd) * vu + vq = va := by
    apply NNReal.coe_injective
    simp only [NNReal.coe_add, NNReal.coe_mul, NNReal.coe_mk]
    rw [Real.coe_toNNReal _ hvu_pos.le, Real.coe_toNNReal _ hvq_pos.le,
      Real.coe_toNNReal _ hva_pos.le, quenchedVar_apply, driftCoeff_apply]
    have h1 : cd ^ 2 * (D * pe ^ 2 / τ) =
        (pe * √(D * τ) * (1 - Real.exp (-t / τ))) ^ 2 := by
      dsimp [cd]
      calc (τ * (1 - Real.exp (-t / τ))) ^ 2 * (D * pe ^ 2 / τ)
          = pe ^ 2 * (D * τ) * (1 - Real.exp (-t / τ)) ^ 2 := by field_simp
        _ = pe ^ 2 * (√(D * τ)) ^ 2 * (1 - Real.exp (-t / τ)) ^ 2 := by
            rw [Real.sq_sqrt (by positivity)]
        _ = (pe * √(D * τ) * (1 - Real.exp (-t / τ))) ^ 2 := by ring
    linarith
  have hconv : ((gaussianReal 0 vu).map (· * cd)) ∗ (gaussianReal y vq) = gaussianReal y va := by
    rw [gaussianReal_map_mul_const, gaussianReal_conv_gaussianReal, mul_zero, zero_add, hvar_sum]
  have hlint := Measure.lintegral_conv (μ := (gaussianReal 0 vu).map (· * cd))
    (ν := gaussianReal y vq) (f := s.indicator (1 : ℝ → ℝ≥0∞)) (measurable_const.indicator hs)
  rw [hconv, lintegral_indicator_one hs] at hlint
  have hrhs_inner : ∀ w : ℝ, ∫⁻ z, s.indicator (1 : ℝ → ℝ≥0∞) (w + z) ∂(gaussianReal y vq) =
      gaussianReal (y + w) vq s := fun w => by
    have hl1 : ∫⁻ z, s.indicator (1 : ℝ → ℝ≥0∞) (w + z) ∂(gaussianReal y vq) =
        ∫⁻ x, s.indicator (1 : ℝ → ℝ≥0∞) x ∂((gaussianReal y vq).map (w + ·)) :=
      (lintegral_map (f := s.indicator (1 : ℝ → ℝ≥0∞))
        (measurable_const.indicator hs) (measurable_const_add w)).symm
    rw [hl1, gaussianReal_map_const_add w, lintegral_indicator_one hs]
  have hmeas_w : Measurable fun w : ℝ => gaussianReal (y + w) vq s :=
    (Measure.measurable_coe hs).comp
      (measurable_gaussianReal.comp ((measurable_const_add y).prodMk measurable_const))
  have hrhs_map : ∫⁻ w, (∫⁻ z, s.indicator (1 : ℝ → ℝ≥0∞) (w + z) ∂(gaussianReal y vq))
      ∂((gaussianReal 0 vu).map (· * cd)) =
      ∫⁻ u, gaussianReal (y + u * cd) vq s ∂(gaussianReal 0 vu) := by
    have hcongr : (fun w : ℝ => ∫⁻ z, s.indicator (1 : ℝ → ℝ≥0∞) (w + z) ∂(gaussianReal y vq)) =
        fun w : ℝ => gaussianReal (y + w) vq s := funext hrhs_inner
    rw [hcongr]
    exact lintegral_map hmeas_w (by fun_prop : Measurable fun x : ℝ => x * cd)
  rw [hrhs_map] at hlint
  have hmeas_u : Measurable fun u : ℝ => (gaussianReal (y + u * cd) vq).real s :=
    (hmeas_w.comp (by fun_prop : Measurable fun x : ℝ => x * cd)).ennreal_toReal
  have hint_u : Integrable (fun u : ℝ => (gaussianReal (y + u * cd) vq).real s)
      (gaussianReal 0 vu) := by
    refine Integrable.of_bound hmeas_u.aestronglyMeasurable 1 (Eventually.of_forall fun u => ?_)
    rw [Real.norm_of_nonneg measureReal_nonneg]; exact measureReal_le_one
  have hofReal_eq : ∫⁻ u, gaussianReal (y + u * cd) vq s ∂(gaussianReal 0 vu) =
      ENNReal.ofReal (∫ u, (gaussianReal (y + u * cd) vq).real s ∂(gaussianReal 0 vu)) := by
    rw [ofReal_integral_eq_lintegral_ofReal hint_u
      (Eventually.of_forall fun _ => measureReal_nonneg)]
    exact lintegral_congr fun u => (ENNReal.ofReal_toReal (measure_ne_top _ s)).symm
  rw [hofReal_eq] at hlint
  have heq_real : (gaussianReal y va).real s =
      ∫ u, (gaussianReal (y + u * cd) vq).real s ∂(gaussianReal 0 vu) := by
    have := congrArg ENNReal.toReal hlint
    rw [ENNReal.toReal_ofReal (integral_nonneg fun _ => measureReal_nonneg)] at this
    exact this
  rw [integral_gaussianReal_eq_integral_smul hvu_ne] at heq_real
  have hleft_eq : (gaussianReal y va).real s = ∫ x in s, annealedPropagator D τ pe t y x := by
    rw [measureReal_def, gaussianReal_apply_eq_integral y hva_ne,
      ENNReal.toReal_ofReal (setIntegral_nonneg hs fun x _ => gaussianPDFReal_nonneg _ _ x)]
    simp only [annealedPropagator_apply, va]
  rw [hleft_eq] at heq_real
  rw [heq_real]
  refine integral_congr_ae (Eventually.of_forall fun u => ?_)
  dsimp only
  rw [smul_eq_mul, measureReal_def, gaussianReal_apply_eq_integral _ hvq_ne,
    ENNReal.toReal_ofReal (setIntegral_nonneg hs fun x _ => gaussianPDFReal_nonneg _ _ x)]
  simp only [maxwellBoltzmannPDF_apply, quenchedPropagator_apply, meanPos_apply, vu, vq, cd,
    mul_assoc]

private lemma exp_neg_sq_mul_erfc_tail {amp M cv σ cd c1 c2 u y ay v : ℝ}
    (hamp : 0 ≤ amp) (hM : 0 ≤ M) (hcv : 0 < cv) (hσ : 0 < σ) (hcd : 0 < cd)
    (hc1 : c1 = 1 / (8 * σ ^ 2)) (hc2 : c2 = cv / (8 * cd ^ 2))
    (hay : 0 ≤ ay) (haysq : ay ^ 2 = y ^ 2) (hvsq : v ^ 2 = (cd * u) ^ 2) :
    amp * Real.exp (-cv * u ^ 2) * (M * (1 / 2 * TauCeti.Real.erfc ((ay + v) / (√2 * σ)))) ≤
      M * amp * (Real.exp (-cv * u ^ 2) * Real.exp (-c1 * y ^ 2) +
        Real.exp (-(cv / 2) * u ^ 2) * Real.exp (-c2 * y ^ 2)) := by
  by_cases hsplit : -ay / 2 ≤ v
  · have harg : 0 ≤ (ay + v) / (√2 * σ) := div_nonneg (by linarith) (by positivity)
    have harg_sq : c1 * y ^ 2 ≤ ((ay + v) / (√2 * σ)) ^ 2 := by
      have h2 : (ay / 2) ^ 2 ≤ (ay + v) ^ 2 := by nlinarith
      have h3 : ((ay + v) / (√2 * σ)) ^ 2 = (ay + v) ^ 2 / (2 * σ ^ 2) := by
        rw [div_pow, mul_pow, Real.sq_sqrt zero_le_two]
      rw [h3, hc1, ← haysq]
      calc (1 / (8 * σ ^ 2)) * ay ^ 2 = (ay / 2) ^ 2 / (2 * σ ^ 2) := by ring
        _ ≤ (ay + v) ^ 2 / (2 * σ ^ 2) := div_le_div_of_nonneg_right h2 (by positivity)
    have herfc_b : 1 / 2 * TauCeti.Real.erfc ((ay + v) / (√2 * σ)) ≤ Real.exp (-c1 * y ^ 2) := by
      calc 1 / 2 * TauCeti.Real.erfc ((ay + v) / (√2 * σ))
          ≤ TauCeti.Real.erfc ((ay + v) / (√2 * σ)) := by
            linarith [TauCeti.Real.erfc_pos ((ay + v) / (√2 * σ))]
        _ ≤ Real.exp (-((ay + v) / (√2 * σ)) ^ 2) := erfc_le_exp_neg_sq harg
        _ ≤ Real.exp (-c1 * y ^ 2) := Real.exp_le_exp.mpr (by linarith)
    have hterm2 : 0 ≤ Real.exp (-(cv / 2) * u ^ 2) * Real.exp (-c2 * y ^ 2) := by positivity
    calc amp * Real.exp (-cv * u ^ 2) *
          (M * (1 / 2 * TauCeti.Real.erfc ((ay + v) / (√2 * σ))))
        ≤ amp * Real.exp (-cv * u ^ 2) * (M * Real.exp (-c1 * y ^ 2)) := by gcongr
      _ = M * amp * (Real.exp (-cv * u ^ 2) * Real.exp (-c1 * y ^ 2)) := by ring
      _ ≤ _ := by gcongr; linarith
  · push Not at hsplit
    have hy_bound : y ^ 2 ≤ 4 * cd ^ 2 * u ^ 2 := by
      have h1 : (ay / 2) ^ 2 ≤ v ^ 2 := by nlinarith
      nlinarith
    have htail_u : Real.exp (-cv * u ^ 2) ≤
        Real.exp (-(cv / 2) * u ^ 2) * Real.exp (-c2 * y ^ 2) := by
      rw [← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
      have hquad : c2 * y ^ 2 ≤ (cv / 2) * u ^ 2 := by
        rw [hc2, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; nlinarith
      linarith
    have hterm1 : 0 ≤ Real.exp (-cv * u ^ 2) * Real.exp (-c1 * y ^ 2) := by positivity
    calc amp * Real.exp (-cv * u ^ 2) *
          (M * (1 / 2 * TauCeti.Real.erfc ((ay + v) / (√2 * σ))))
        ≤ amp * Real.exp (-cv * u ^ 2) * (M * 1) := by
          gcongr; linarith [TauCeti.Real.erfc_lt_two ((ay + v) / (√2 * σ))]
      _ = M * amp * Real.exp (-cv * u ^ 2) := by ring
      _ ≤ M * amp * (Real.exp (-(cv / 2) * u ^ 2) * Real.exp (-c2 * y ^ 2)) :=
          mul_le_mul_of_nonneg_left htail_u (mul_nonneg hM hamp)
      _ ≤ _ := by gcongr; linarith

private lemma integrable_maxwell_domainWall_factor
    {D τ pe t : ℝ} (hD : 0 < D) (hτ : 0 < τ) (hpe : 0 < pe) (ρa ρb : ℝ) (ht : 0 < t)
    (lam : ℝ) :
    Integrable (Function.uncurry fun u y : ℝ =>
      maxwellBoltzmannPDF D τ pe u *
        (domainWallDensity ρa ρb y * (singleParticleFactor D τ pe t lam y u - 1)))
      (volume.prod volume) := by
  let cd : ℝ := τ * (1 - Real.exp (-t / τ))
  have hcd : 0 < cd := mul_pos hτ (sub_pos.mpr (Real.exp_lt_one_iff.mpr
    (div_neg_of_neg_of_pos (neg_lt_zero.mpr ht) hτ)))
  let σ : ℝ := quenchedStd D τ pe t
  have hσ : 0 < σ := quenchedStd_pos hD hτ pe ht
  let cv : ℝ := τ / (2 * pe ^ 2 * D)
  have hcv : 0 < cv := by positivity
  let amp : ℝ := √(τ / (2 * π * pe ^ 2 * D))
  let M : ℝ := max |ρa| |ρb| * max |Real.exp lam - 1| |Real.exp (-lam) - 1|
  have hM : 0 ≤ M := mul_nonneg (le_trans (abs_nonneg ρa) (le_max_left _ _))
    (le_trans (abs_nonneg _) (le_max_left _ _))
  have hpdf : ∀ u : ℝ, maxwellBoltzmannPDF D τ pe u = amp * Real.exp (-cv * u ^ 2) := fun u => by
    rw [maxwellBoltzmannPDF_eq hD hτ hpe u]; congr 2; ring
  have haes : AEStronglyMeasurable
      (Function.uncurry fun u y : ℝ =>
        maxwellBoltzmannPDF D τ pe u *
          (domainWallDensity ρa ρb y * (singleParticleFactor D τ pe t lam y u - 1)))
      (volume.prod volume) := by
    have hm1 : Measurable fun p : ℝ × ℝ => maxwellBoltzmannPDF D τ pe p.1 := by
      simp only [maxwellBoltzmannPDF_apply]
      exact (measurable_gaussianPDFReal 0 _).comp measurable_fst
    have hm2 : Measurable fun p : ℝ × ℝ => domainWallDensity ρa ρb p.2 := by
      have hdw : (fun p : ℝ × ℝ => domainWallDensity ρa ρb p.2) =
          fun p : ℝ × ℝ => if p.2 ≤ 0 then ρa else ρb := by
        ext p; by_cases hp : p.2 ≤ 0
        · rw [ite_eq_left hp, domainWallDensity_of_nonpos hp]
        · rw [ite_eq_right hp, domainWallDensity_of_pos (lt_of_not_ge hp)]
      rw [hdw]
      exact Measurable.ite (measurableSet_Iic.preimage measurable_snd) measurable_const
        measurable_const
    have hm3 : Measurable fun p : ℝ × ℝ => singleParticleFactor D τ pe t lam p.2 p.1 - 1 := by
      have hmPos : Measurable fun p : ℝ × ℝ => meanPos τ p.2 p.1 t := by
        have hmp : (fun p : ℝ × ℝ => meanPos τ p.2 p.1 t) =
            fun p : ℝ × ℝ => p.2 + p.1 * τ * (1 - Real.exp (-t / τ)) :=
          funext fun p => meanPos_apply τ p.2 p.1 t
        rw [hmp]
        exact measurable_snd.add ((measurable_fst.mul_const τ).mul_const (1 - Real.exp (-t / τ)))
      have hsub1 : Measurable fun p : ℝ × ℝ => 1 + (Real.exp lam - 1) / 2 *
          TauCeti.Real.erfc (-meanPos τ p.2 p.1 t / (√2 * σ)) :=
        measurable_const.add (measurable_const.mul (TauCeti.Real.continuous_erfc.measurable.comp
          (hmPos.neg.div_const _)))
      have hsub2 : Measurable fun p : ℝ × ℝ => 1 + (Real.exp (-lam) - 1) / 2 *
          TauCeti.Real.erfc (meanPos τ p.2 p.1 t / (√2 * σ)) :=
        measurable_const.add (measurable_const.mul (TauCeti.Real.continuous_erfc.measurable.comp
          (hmPos.div_const _)))
      have heq : (fun p : ℝ × ℝ => singleParticleFactor D τ pe t lam p.2 p.1 - 1) =
          fun p : ℝ × ℝ => (if p.2 ≤ 0 then
            1 + (Real.exp lam - 1) / 2 * TauCeti.Real.erfc (-meanPos τ p.2 p.1 t / (√2 * σ))
          else
            1 + (Real.exp (-lam) - 1) / 2 *
              TauCeti.Real.erfc (meanPos τ p.2 p.1 t / (√2 * σ))) - 1 := by
        ext p; by_cases hp : p.2 ≤ 0
        · rw [ite_eq_left hp, singleParticleFactor_eq_of_nonpos hD hτ pe lam p.2 p.1 ht hp]
        · rw [ite_eq_right hp,
            singleParticleFactor_eq_of_pos hD hτ pe lam p.2 p.1 ht (lt_of_not_ge hp)]
      rw [heq]
      exact (Measurable.ite (measurableSet_Iic.preimage measurable_snd) hsub1 hsub2).sub_const 1
    exact (hm1.mul (hm2.mul hm3)).aestronglyMeasurable
  let c1 : ℝ := 1 / (8 * σ ^ 2)
  let c2 : ℝ := cv / (8 * cd ^ 2)
  have hc1 : 0 < c1 := by positivity
  have hc2 : 0 < c2 := by positivity
  let G : ℝ × ℝ → ℝ := fun p =>
    M * amp * (Real.exp (-cv * p.1 ^ 2) * Real.exp (-c1 * p.2 ^ 2) +
      Real.exp (-(cv / 2) * p.1 ^ 2) * Real.exp (-c2 * p.2 ^ 2))
  have hG : Integrable G (volume.prod volume) := by
    have h1 := (integrable_exp_neg_mul_sq hcv).mul_prod (integrable_exp_neg_mul_sq hc1)
    have h2 := (integrable_exp_neg_mul_sq (half_pos hcv)).mul_prod (integrable_exp_neg_mul_sq hc2)
    exact (h1.add h2).const_mul (M * amp)
  refine hG.mono' haes (Eventually.of_forall fun p => ?_)
  rcases p with ⟨u, y⟩
  change ‖maxwellBoltzmannPDF D τ pe u *
      (domainWallDensity ρa ρb y * (singleParticleFactor D τ pe t lam y u - 1))‖ ≤ G (u, y)
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (maxwellBoltzmannPDF_nonneg D τ pe u),
    hpdf u]
  by_cases hy : y ≤ 0
  · have herr : |singleParticleFactor D τ pe t lam y u - 1| ≤
        max |Real.exp lam - 1| |Real.exp (-lam) - 1| *
          (1 / 2 * TauCeti.Real.erfc ((-y + -(cd * u)) / (√2 * σ))) := by
      rw [singleParticleFactor_eq_of_nonpos hD hτ pe lam y u ht hy]
      have harg : -meanPos τ y u t = -y + -(cd * u) := by simp only [meanPos_apply, cd]; ring
      have h1 : 1 + (Real.exp lam - 1) / 2 *
          TauCeti.Real.erfc (-meanPos τ y u t / (√2 * σ)) - 1 =
          (Real.exp lam - 1) * (1 / 2 * TauCeti.Real.erfc ((-y + -(cd * u)) / (√2 * σ))) := by
        rw [harg]; ring
      rw [h1, abs_mul, abs_of_nonneg (mul_nonneg (by norm_num) (TauCeti.Real.erfc_pos _).le)]
      exact mul_le_mul_of_nonneg_right (le_max_left _ _)
        (mul_nonneg (by norm_num) (TauCeti.Real.erfc_pos _).le)
    have hprod : |domainWallDensity ρa ρb y| * |singleParticleFactor D τ pe t lam y u - 1| ≤
        M * (1 / 2 * TauCeti.Real.erfc ((-y + -(cd * u)) / (√2 * σ))) := by
      rw [domainWallDensity_of_nonpos hy]
      calc |ρa| * |singleParticleFactor D τ pe t lam y u - 1|
          ≤ max |ρa| |ρb| * (max |Real.exp lam - 1| |Real.exp (-lam) - 1| *
              (1 / 2 * TauCeti.Real.erfc _)) :=
            mul_le_mul (le_max_left _ _) herr (abs_nonneg _)
              (le_trans (abs_nonneg _) (le_max_left _ _))
        _ = M * (1 / 2 * TauCeti.Real.erfc _) := by dsimp [M]; ring
    calc amp * Real.exp (-cv * u ^ 2) *
          (|domainWallDensity ρa ρb y| * |singleParticleFactor D τ pe t lam y u - 1|)
        ≤ amp * Real.exp (-cv * u ^ 2) *
            (M * (1 / 2 * TauCeti.Real.erfc ((-y + -(cd * u)) / (√2 * σ)))) := by gcongr
      _ ≤ G (u, y) := exp_neg_sq_mul_erfc_tail (Real.sqrt_nonneg _) hM hcv hσ hcd rfl rfl
          (neg_nonneg.mpr hy) (by ring) (by ring)
  · have hy' : 0 < y := lt_of_not_ge hy
    have herr : |singleParticleFactor D τ pe t lam y u - 1| ≤
        max |Real.exp lam - 1| |Real.exp (-lam) - 1| *
          (1 / 2 * TauCeti.Real.erfc ((y + cd * u) / (√2 * σ))) := by
      rw [singleParticleFactor_eq_of_pos hD hτ pe lam y u ht hy']
      have harg : meanPos τ y u t = y + cd * u := by simp only [meanPos_apply, cd]; ring
      have h1 : 1 + (Real.exp (-lam) - 1) / 2 *
          TauCeti.Real.erfc (meanPos τ y u t / (√2 * σ)) - 1 =
          (Real.exp (-lam) - 1) * (1 / 2 * TauCeti.Real.erfc ((y + cd * u) / (√2 * σ))) := by
        rw [harg]; ring
      rw [h1, abs_mul, abs_of_nonneg (mul_nonneg (by norm_num) (TauCeti.Real.erfc_pos _).le)]
      exact mul_le_mul_of_nonneg_right (le_max_right _ _)
        (mul_nonneg (by norm_num) (TauCeti.Real.erfc_pos _).le)
    have hprod : |domainWallDensity ρa ρb y| * |singleParticleFactor D τ pe t lam y u - 1| ≤
        M * (1 / 2 * TauCeti.Real.erfc ((y + cd * u) / (√2 * σ))) := by
      rw [domainWallDensity_of_pos hy']
      calc |ρb| * |singleParticleFactor D τ pe t lam y u - 1|
          ≤ max |ρa| |ρb| * (max |Real.exp lam - 1| |Real.exp (-lam) - 1| *
              (1 / 2 * TauCeti.Real.erfc _)) :=
            mul_le_mul (le_max_right _ _) herr (abs_nonneg _)
              (le_trans (abs_nonneg _) (le_max_left _ _))
        _ = M * (1 / 2 * TauCeti.Real.erfc _) := by dsimp [M]; ring
    calc amp * Real.exp (-cv * u ^ 2) *
          (|domainWallDensity ρa ρb y| * |singleParticleFactor D τ pe t lam y u - 1|)
        ≤ amp * Real.exp (-cv * u ^ 2) *
            (M * (1 / 2 * TauCeti.Real.erfc ((y + cd * u) / (√2 * σ)))) := by gcongr
      _ ≤ G (u, y) := exp_neg_sq_mul_erfc_tail (Real.sqrt_nonneg _) hM hcv hσ hcd rfl rfl
          hy'.le rfl rfl

/-- Equality of annealed-position CGFs `\mu_{\mathrm{an},\mathrm{qu}}(\lambda) =
\mu_{\mathrm{an},\mathrm{an}}(\lambda)` (Eqs. (4) and (21)–(22) of the paper). -/
theorem cgfAnQu_eq_cgfAnAn {D τ pe t : ℝ} (hD : 0 < D) (hτ : 0 < τ) (hpe : 0 < pe)
    (ρa ρb : ℝ) (ht : 0 < t) (lam : ℝ) :
    cgfAnQu D τ pe ρa ρb t lam = cgfAnAn D τ pe ρa ρb t lam := by
  rw [cgfAnQu_apply, cgfAnAn_apply]
  have hint := integrable_maxwell_domainWall_factor hD hτ hpe ρa ρb ht lam
  have hmul : ∫ u : ℝ, maxwellBoltzmannPDF D τ pe u *
        ∫ y : ℝ, domainWallDensity ρa ρb y * (singleParticleFactor D τ pe t lam y u - 1) =
      ∫ u : ℝ, ∫ y : ℝ, maxwellBoltzmannPDF D τ pe u *
        (domainWallDensity ρa ρb y * (singleParticleFactor D τ pe t lam y u - 1)) :=
    integral_congr_ae (Eventually.of_forall fun u => (integral_const_mul _ _).symm)
  rw [hmul, integral_integral_swap hint]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  dsimp only
  have hswap : ∫ u : ℝ, maxwellBoltzmannPDF D τ pe u *
        (domainWallDensity ρa ρb y * (singleParticleFactor D τ pe t lam y u - 1)) =
      domainWallDensity ρa ρb y *
        ∫ u : ℝ, maxwellBoltzmannPDF D τ pe u * (singleParticleFactor D τ pe t lam y u - 1) := by
    have heq : (fun u : ℝ => maxwellBoltzmannPDF D τ pe u *
          (domainWallDensity ρa ρb y * (singleParticleFactor D τ pe t lam y u - 1))) =
        fun u : ℝ => domainWallDensity ρa ρb y *
          (maxwellBoltzmannPDF D τ pe u * (singleParticleFactor D τ pe t lam y u - 1)) := by
      ext u; ring
    rw [heq, integral_const_mul]
  rw [hswap]
  congr 1
  by_cases hy : y ≤ 0
  · simp only [singleParticleFactor_of_nonpos hy, annealedParticleFactor_of_nonpos hy,
      add_sub_cancel_left]
    have hconv := integral_maxwellBoltzmannPDF_mul_setIntegral_quenchedPropagator
      hD hτ hpe ht y (s := Ioi (0 : ℝ)) measurableSet_Ioi
    have heq : (fun u : ℝ => maxwellBoltzmannPDF D τ pe u *
          ((Real.exp lam - 1) * ∫ x in Ioi (0 : ℝ), quenchedPropagator D τ pe t y u x)) =
        fun u : ℝ => (Real.exp lam - 1) * (maxwellBoltzmannPDF D τ pe u *
          ∫ x in Ioi (0 : ℝ), quenchedPropagator D τ pe t y u x) := by ext u; ring
    rw [heq, integral_const_mul, hconv]
  · have hy' : 0 < y := lt_of_not_ge hy
    simp only [singleParticleFactor_of_pos hy', annealedParticleFactor_of_pos hy',
      add_sub_cancel_left]
    have hconv := integral_maxwellBoltzmannPDF_mul_setIntegral_quenchedPropagator
      hD hτ hpe ht y (s := Iic (0 : ℝ)) measurableSet_Iic
    have heq : (fun u : ℝ => maxwellBoltzmannPDF D τ pe u *
          ((Real.exp (-lam) - 1) * ∫ x in Iic (0 : ℝ), quenchedPropagator D τ pe t y u x)) =
        fun u : ℝ => (Real.exp (-lam) - 1) * (maxwellBoltzmannPDF D τ pe u *
          ∫ x in Iic (0 : ℝ), quenchedPropagator D τ pe t y u x) := by ext u; ring
    rw [heq, integral_const_mul, hconv]

/-- Gallavotti–Cohen fluctuation symmetry `\mu_{\mathrm{an},\mathrm{an}}(\lambda) =
\mu_{\mathrm{an},\mathrm{an}}(-\lambda - \ln(\rho_a / \rho_b))` (Eq. (10) of the paper). -/
theorem cgfAnAn_gallavottiCohen {D τ t ρa ρb : ℝ} (hD : 0 < D) (hτ : 0 < τ)
    (hρa : 0 < ρa) (hρb : 0 < ρb) (pe : ℝ) (ht : 0 < t) (lam : ℝ) :
    cgfAnAn D τ pe ρa ρb t lam =
      cgfAnAn D τ pe ρa ρb t (-lam - Real.log (ρa / ρb)) := by
  rw [cgfAnAn_eq hD hτ pe ρa ρb ht lam, cgfAnAn_eq hD hτ pe ρa ρb ht (-lam - Real.log (ρa / ρb))]
  have h1 : Real.exp (-lam - Real.log (ρa / ρb)) = Real.exp (-lam) * (ρb / ρa) := by
    rw [Real.exp_sub, Real.exp_log (div_pos hρa hρb), div_eq_mul_inv, inv_div]
  have h2 : Real.exp (-(-lam - Real.log (ρa / ρb))) = Real.exp lam * (ρa / ρb) := by
    rw [show -(-lam - Real.log (ρa / ρb)) = lam + Real.log (ρa / ρb) from by ring,
      Real.exp_add, Real.exp_log (div_pos hρa hρb)]
  rw [h1, h2]; congr 1; field_simp; ring

/-- Gallavotti–Cohen fluctuation symmetry for `\mu_{\mathrm{an},\mathrm{qu}}`. -/
theorem cgfAnQu_gallavottiCohen {D τ pe t ρa ρb : ℝ} (hD : 0 < D) (hτ : 0 < τ)
    (hpe : 0 < pe) (hρa : 0 < ρa) (hρb : 0 < ρb) (ht : 0 < t) (lam : ℝ) :
    cgfAnQu D τ pe ρa ρb t lam =
      cgfAnQu D τ pe ρa ρb t (-lam - Real.log (ρa / ρb)) := by
  rw [cgfAnQu_eq_cgfAnAn hD hτ hpe ρa ρb ht, cgfAnQu_eq_cgfAnAn hD hτ hpe ρa ρb ht]
  exact cgfAnAn_gallavottiCohen hD hτ hρa hρb pe ht lam

end Papers.arxiv_2608_25916
