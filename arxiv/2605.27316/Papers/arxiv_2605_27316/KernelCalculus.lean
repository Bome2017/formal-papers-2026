module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kukyoung Jang, Taehyun Cho, Junrui Zhang,
   Ping Xu, Kyungjae Lee, "Probabilistic Smoothing with Ratio-Monotone Transforms for Global
   Optimization", arXiv:2605.27316 (v1), https://arxiv.org/abs/2605.27316. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_27316.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Probability.Density

/-!
# Kernel Calculus, Fisher Information Bridge, and Score Moments

This module develops the one-dimensional and product smoothing-kernel calculus for
`arXiv:2605.27316v1`, establishing CDF/PDF uniform non-degeneracy on compact windows, the score
calculus bridge to `PaperLib.InformationTheory.FisherInformation.Location`, and exact moments of
the product-kernel score vector under `prodKernelMeasure`.

## Main declarations

- `Papers.«arxiv-2605.27316».kernelCDF_gap_on_window`: CDF gap lower bound on a compact interval.
- `Papers.«arxiv-2605.27316».kernelPDF_gap_away_from_mode`: PDF difference lower bound away from
  the mode.
- `Papers.«arxiv-2605.27316».uniform_nondeg_on_compact_window`: uniform CDF and PDF non-degeneracy
  on a compact window away from zero.
- `Papers.«arxiv-2605.27316».hasLocationScore_withDensity_kernel`,
  `Papers.«arxiv-2605.27316».toReal_locationFisherInfo_withDensity_kernel`,
  `Papers.«arxiv-2605.27316».fisherInfo_pos_of_fisherRegular`: bridge between
  `IsFisherRegularKernel` and `InformationTheory.HasLocationScore` / `locationFisherInfo`.
- `Papers.«arxiv-2605.27316».integrable_affine_scale`,
  `Papers.«arxiv-2605.27316».integral_affine_scale`,
  `Papers.«arxiv-2605.27316».integrable_prod_euclideanSpace`,
  `Papers.«arxiv-2605.27316».integral_prod_euclideanSpace`,
  `Papers.«arxiv-2605.27316».prod_replace_one`,
  `Papers.«arxiv-2605.27316».prod_replace_two`: affine rescaling and product-kernel Fubini
  factorization lemmas on `EuclideanSpace ℝ (Fin d)`.
- `Papers.«arxiv-2605.27316».integral_scoreVec_eq_zero`,
  `Papers.«arxiv-2605.27316».integral_norm_sq_scoreVec_eq`: exact first and second moments of
  `scoreVec` under `prodKernelMeasure`.

## Source correspondence

- `arXiv:2605.27316v1`, Section 4 (`\label{asm:p-non-deg}`), Appendix B.1 (`\label{app:p-non-deg}`,
  `\label{lem:cdf-gap}`, `\label{lem:pdf-gap}`), and Appendix B.3 (`\label{app:mc_second_moment}`).
-/

public section

namespace Papers.arxiv_2605_27316

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators RealInnerProductSpace Topology

/-! ### Section 1: 1D CDF & PDF Gap Lemmas and Uniform Non-Degeneracy -/

section OneDimGaps

/-- Increment of `kernelCDF` equals the interval integral of the density. -/
theorem kernelCDF_sub_kernelCDF {p : ℝ → ℝ} (hp : Integrable p volume) {a b : ℝ} (hab : a ≤ b) :
    kernelCDF p b - kernelCDF p a = ∫ t in a..b, p t := by
  rw [kernelCDF_def, kernelCDF_def, intervalIntegral.integral_of_le hab]
  have hunion : Iic b = Iic a ∪ Ioc a b := (Iic_union_Ioc_eq_Iic hab).symm
  have hdisj : Disjoint (Iic a) (Ioc a b) :=
    Set.disjoint_left.mpr fun _ ht1 ht2 ↦ not_lt_of_ge ht1 ht2.1
  rw [hunion, setIntegral_union hdisj measurableSet_Ioc hp.integrableOn hp.integrableOn]
  ring

/-- CDF gap on a compact window (`\label{lem:cdf-gap}`): if `p` is continuous and strictly positive
on `[a, b]` and `[x - δ, x + δ] ⊆ [a, b]`, then `sInf (p '' [a, b]) > 0` and
`2 * δ * sInf (p '' [a, b]) ≤ F(x + δ) - F(x - δ)`. -/
theorem kernelCDF_gap_on_window {p : ℝ → ℝ} {a b x δ : ℝ} (hδ : 0 < δ)
    (hcont : ContinuousOn p (Icc a b)) (hpos : ∀ t ∈ Icc a b, 0 < p t)
    (hint : Integrable p volume) (hsub : Icc (x - δ) (x + δ) ⊆ Icc a b) :
    0 < sInf (p '' Icc a b) ∧
      2 * δ * sInf (p '' Icc a b) ≤ kernelCDF p (x + δ) - kernelCDF p (x - δ) := by
  have hne : (Icc a b).Nonempty := ⟨x - δ, hsub ⟨le_rfl, by linarith⟩⟩
  obtain ⟨t₀, ht₀_mem, ht₀_min⟩ := isCompact_Icc.exists_isMinOn hne hcont
  have hleast : IsLeast (p '' Icc a b) (p t₀) :=
    ⟨⟨t₀, ht₀_mem, rfl⟩, by rintro _ ⟨t, ht, rfl⟩; exact ht₀_min ht⟩
  have hinf_eq : sInf (p '' Icc a b) = p t₀ := hleast.csInf_eq
  refine ⟨by rw [hinf_eq]; exact hpos t₀ ht₀_mem, ?_⟩
  have hle : x - δ ≤ x + δ := by linarith
  rw [kernelCDF_sub_kernelCDF hint hle]
  have hmono : ∫ _t in (x - δ)..(x + δ), sInf (p '' Icc a b) ≤
      ∫ t in (x - δ)..(x + δ), p t := by
    refine intervalIntegral.integral_mono_on hle intervalIntegrable_const
      hint.intervalIntegrable fun t ht ↦ ?_
    rw [hinf_eq]
    exact ht₀_min (hsub ht)
  have hconst : ∫ _t in (x - δ)..(x + δ), sInf (p '' Icc a b) =
      2 * δ * sInf (p '' Icc a b) := by
    rw [intervalIntegral.integral_const, smul_eq_mul]; ring
  linarith

/-- PDF difference gap away from the mode (`\label{lem:pdf-gap}`): if `p` is continuous, symmetric,
and strictly decreasing on `[0, ∞)`, and `r + δ < |c|`, then `|p(x + δ) - p(x - δ)|` has a
strictly positive uniform lower bound on `|x - c| ≤ r`. -/
theorem kernelPDF_gap_away_from_mode {p : ℝ → ℝ} (hcont : Continuous p)
    (hsymm : ∀ z : ℝ, p (-z) = p z) (hanti : StrictAntiOn p (Ici 0))
    {c r δ : ℝ} (hδ : 0 < δ) (hr : 0 ≤ r) (hc : r + δ < |c|) :
    ∃ c_gap > 0, ∀ x : ℝ, |x - c| ≤ r → c_gap ≤ |p (x + δ) - p (x - δ)| := by
  let φ : ℝ → ℝ := fun x ↦ |p (x + δ) - p (x - δ)|
  have hφ_cont : Continuous φ :=
    ((hcont.comp (continuous_id.add continuous_const)).sub
      (hcont.comp (continuous_id.sub continuous_const))).abs
  have hne : (Icc (c - r) (c + r)).Nonempty := ⟨c, by linarith, by linarith⟩
  obtain ⟨x₀, hx₀_mem, hx₀_min⟩ := isCompact_Icc.exists_isMinOn hne hφ_cont.continuousOn
  have hφ_pos : 0 < φ x₀ := by
    change 0 < |p (x₀ + δ) - p (x₀ - δ)|
    rw [abs_pos, sub_ne_zero]
    rcases le_or_gt 0 c with hc0 | hc0
    · rw [abs_of_nonneg hc0] at hc
      have h1 : x₀ - δ ∈ Ici (0 : ℝ) := by dsimp [Ici]; linarith [hx₀_mem.1]
      have h2 : x₀ + δ ∈ Ici (0 : ℝ) := by dsimp [Ici]; linarith [hx₀_mem.1]
      exact ne_of_lt (hanti h1 h2 (by linarith))
    · rw [abs_of_neg hc0] at hc
      have h1 : -(x₀ + δ) ∈ Ici (0 : ℝ) := by dsimp [Ici]; linarith [hx₀_mem.2]
      have h2 : -(x₀ - δ) ∈ Ici (0 : ℝ) := by dsimp [Ici]; linarith [hx₀_mem.2]
      have hgt : p (-(x₀ - δ)) < p (-(x₀ + δ)) := hanti h1 h2 (by linarith)
      rw [hsymm, hsymm] at hgt
      exact ne_of_gt hgt
  refine ⟨φ x₀, hφ_pos, fun x hx ↦ hx₀_min ?_⟩
  rw [abs_sub_le_iff] at hx
  exact ⟨by linarith [hx.2], by linarith [hx.1]⟩

/-- Uniform non-degeneracy on a compact window away from zero (`\label{asm:p-non-deg}`, repaired
with explicit strict positivity and strict unimodality `IsStrictPosDecreasingKernel`). -/
theorem uniform_nondeg_on_compact_window {p : ℝ → ℝ} {I K c r δ : ℝ}
    (hreg : IsFisherRegularKernel p I K) (hsym : IsSymmUnimodalKernel p)
    (hstr : IsStrictPosDecreasingKernel p) (hδ : 0 < δ) (hr : 0 ≤ r) (hc : r + δ < |c|) :
    ∃ C_gap > 0, ∃ c_gap > 0,
      (∀ x : ℝ, |x - c| ≤ r → C_gap ≤ kernelCDF p (x + δ) - kernelCDF p (x - δ)) ∧
      (∀ x : ℝ, |x - c| ≤ r → c_gap ≤ |p (x + δ) - p (x - δ)|) := by
  rw [isFisherRegularKernel_iff] at hreg
  rw [isSymmUnimodalKernel_iff] at hsym
  rw [isStrictPosDecreasingKernel_iff] at hstr
  let a : ℝ := c - r - δ
  let b : ℝ := c + r + δ
  have hcdf_c := kernelCDF_gap_on_window (a := a) (b := b) (x := c) hδ
    hreg.1.continuous.continuousOn (fun t _ ↦ hstr.1 t) hreg.2.2.1
    (fun t ht ↦ ⟨by linarith [ht.1], by linarith [ht.2]⟩)
  obtain ⟨c_gap, hc_pos, hpdf⟩ :=
    kernelPDF_gap_away_from_mode hreg.1.continuous hsym.1 hstr.2 hδ hr hc
  refine ⟨2 * δ * sInf (p '' Icc a b), mul_pos (by linarith) hcdf_c.1, c_gap, hc_pos, ?_, hpdf⟩
  intro x hx
  rw [abs_sub_le_iff] at hx
  exact (kernelCDF_gap_on_window (a := a) (b := b) (x := x) hδ hreg.1.continuous.continuousOn
    (fun t _ ↦ hstr.1 t) hreg.2.2.1
    (fun t ht ↦ ⟨by linarith [ht.1, hx.2], by linarith [ht.2, hx.1]⟩)).2

/-- The CDF `kernelCDF p x` converges to `∫ t, p t` as `x → +∞`. -/
theorem kernelCDF_tendsto_atTop {p : ℝ → ℝ} (hp : Integrable p volume) :
    Tendsto (kernelCDF p) atTop (𝓝 (∫ t : ℝ, p t)) := by
  have hrew : kernelCDF p = fun x ↦ ∫ t : ℝ, (Iic x).indicator p t := by
    ext x; rw [kernelCDF_def, integral_indicator measurableSet_Iic]
  rw [hrew]
  refine tendsto_integral_filter_of_dominated_convergence (fun t ↦ ‖p t‖)
    (Eventually.of_forall fun _ ↦ hp.aestronglyMeasurable.indicator measurableSet_Iic)
    (Eventually.of_forall fun x ↦ ae_of_all _ fun t ↦ ?_)
    hp.norm (ae_of_all _ fun t ↦ ?_)
  · by_cases ht : t ∈ Iic x
    · simp [Set.indicator_of_mem ht]
    · simp [Set.indicator_of_notMem ht]
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop t] with x hx
    exact (Set.indicator_of_mem hx p).symm

/-- The CDF `kernelCDF p x` converges to `0` as `x → -∞`. -/
theorem kernelCDF_tendsto_atBot {p : ℝ → ℝ} (hp : Integrable p volume) :
    Tendsto (kernelCDF p) atBot (𝓝 0) := by
  have hrew : kernelCDF p = fun x ↦ ∫ t : ℝ, (Iic x).indicator p t := by
    ext x; rw [kernelCDF_def, integral_indicator measurableSet_Iic]
  rw [hrew, show (0 : ℝ) = ∫ _t : ℝ, (0 : ℝ) by simp]
  refine tendsto_integral_filter_of_dominated_convergence (fun t ↦ ‖p t‖)
    (Eventually.of_forall fun _ ↦ hp.aestronglyMeasurable.indicator measurableSet_Iic)
    (Eventually.of_forall fun x ↦ ae_of_all _ fun t ↦ ?_)
    hp.norm (ae_of_all _ fun t ↦ ?_)
  · by_cases ht : t ∈ Iic x
    · simp [Set.indicator_of_mem ht]
    · simp [Set.indicator_of_notMem ht]
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_lt_atBot t] with x hx
    exact (Set.indicator_of_notMem (not_le.mpr hx) p).symm

/-- Fixed-width CDF increments vanish at `+∞` and `-∞`. -/
theorem kernelCDF_sub_tendsto_zero {p : ℝ → ℝ} (hp : Integrable p volume) (M : ℝ) :
    Tendsto (fun y : ℝ ↦ kernelCDF p (y + M) - kernelCDF p (y - M)) atTop (𝓝 0) ∧
      Tendsto (fun y : ℝ ↦ kernelCDF p (y + M) - kernelCDF p (y - M)) atBot (𝓝 0) := by
  constructor
  · have h1 := (kernelCDF_tendsto_atTop hp).comp
      (tendsto_id.atTop_add (tendsto_const_nhds (x := M)))
    have h2 := (kernelCDF_tendsto_atTop hp).comp
      (by simpa [sub_eq_add_neg] using tendsto_id.atTop_add (tendsto_const_nhds (x := -M)))
    simpa [sub_eq_add_neg] using h1.sub h2
  · have h1 := (kernelCDF_tendsto_atBot hp).comp
      (tendsto_id.atBot_add (tendsto_const_nhds (x := M)))
    have h2 := (kernelCDF_tendsto_atBot hp).comp
      (by simpa [sub_eq_add_neg] using tendsto_id.atBot_add (tendsto_const_nhds (x := -M)))
    simpa [sub_eq_add_neg] using h1.sub h2

end OneDimGaps

/-! ### Section 2: 1D Score Calculus & Fisher Information Bridge -/

section OneDimScoreCalculus

/-- A nonnegative differentiable function on `ℝ` has zero derivative wherever it vanishes. -/
theorem deriv_eq_zero_of_nonneg_eq_zero {p : ℝ → ℝ} (hp : Differentiable ℝ p)
    (hnn : ∀ z : ℝ, 0 ≤ p z) {z : ℝ} (hz : p z = 0) : deriv p z = 0 := by
  have hmin : IsLocalMin p z :=
    Filter.Eventually.of_forall fun t ↦ by rw [hz]; exact hnn t
  exact hmin.hasDerivAt_eq_zero (hp z).hasDerivAt

/-- Pointwise identity `p(z) * s(z) = p'(z)`, valid everywhere including zeros of `p`. -/
theorem mul_kernelScore_eq_deriv {p : ℝ → ℝ} (hp : Differentiable ℝ p)
    (hnn : ∀ z : ℝ, 0 ≤ p z) (z : ℝ) : p z * kernelScore p z = deriv p z := by
  rw [kernelScore_def]
  by_cases hz : p z = 0
  · rw [hz, zero_mul, deriv_eq_zero_of_nonneg_eq_zero hp hnn hz]
  · exact mul_div_cancel₀ _ hz

private lemma mul_kernelScore_sq_eq {p : ℝ → ℝ} (z : ℝ) :
    p z * (kernelScore p z) ^ 2 = (deriv p z) ^ 2 / p z := by
  rw [kernelScore_def]
  by_cases hz : p z = 0
  · simp [hz]
  · field_simp [hz]

private lemma two_mul_abs_deriv_le {p : ℝ → ℝ} (hp : Differentiable ℝ p)
    (hnn : ∀ z : ℝ, 0 ≤ p z) (t z : ℝ) :
    2 * t * |deriv p z| ≤ t ^ 2 * p z + (deriv p z) ^ 2 / p z := by
  by_cases hz : p z = 0
  · rw [deriv_eq_zero_of_nonneg_eq_zero hp hnn hz, hz]; simp
  · have hpos : 0 < p z := lt_of_le_of_ne (hnn z) (Ne.symm hz)
    have hsq : 0 ≤ (t * p z - |deriv p z|) ^ 2 / p z := div_nonneg (sq_nonneg _) hpos.le
    have hid : (t * p z - |deriv p z|) ^ 2 / p z =
        t ^ 2 * p z + (deriv p z) ^ 2 / p z - 2 * t * |deriv p z| := by
      rw [sub_sq, sq_abs]
      field_simp [hpos.ne']
      ring
    linarith

/-- Any Fisher-regular kernel has Lebesgue-integrable first derivative `p'`. -/
theorem integrable_deriv_of_fisherRegular {p : ℝ → ℝ} {I K : ℝ}
    (hreg : IsFisherRegularKernel p I K) : Integrable (deriv p) volume := by
  rw [isFisherRegularKernel_iff] at hreg
  have hdiff : Differentiable ℝ p := hreg.1.differentiable (by decide)
  have hdom : Integrable (fun z : ℝ ↦ (p z + (deriv p z) ^ 2 / p z) / 2) volume :=
    (hreg.2.2.1.add hreg.2.2.2.2.2.1).div_const 2
  refine hdom.mono' (hreg.1.continuous_deriv (by decide)).aestronglyMeasurable
    (ae_of_all _ fun z ↦ ?_)
  rw [Real.norm_eq_abs]
  linarith [two_mul_abs_deriv_le hdiff hreg.2.1 1 z]

/-- Cauchy-Schwarz total variation bound `(∫ |p'(z)| dz)^2 ≤ I` for a Fisher-regular kernel. -/
theorem integral_abs_deriv_sq_le_fisher {p : ℝ → ℝ} {I K : ℝ}
    (hreg : IsFisherRegularKernel p I K) : (∫ z : ℝ, |deriv p z|) ^ 2 ≤ I := by
  have hint_d := integrable_deriv_of_fisherRegular hreg
  rw [isFisherRegularKernel_iff] at hreg
  have hdiff : Differentiable ℝ p := hreg.1.differentiable (by decide)
  set t : ℝ := ∫ z : ℝ, |deriv p z|
  have hle : ∫ z : ℝ, 2 * t * |deriv p z| ≤
      ∫ z : ℝ, (t ^ 2 * p z + (deriv p z) ^ 2 / p z) :=
    integral_mono (hint_d.abs.const_mul (2 * t))
      ((hreg.2.2.1.const_mul (t ^ 2)).add hreg.2.2.2.2.2.1)
      (two_mul_abs_deriv_le hdiff hreg.2.1 t)
  rw [integral_const_mul, integral_add (hreg.2.2.1.const_mul (t ^ 2)) hreg.2.2.2.2.2.1,
    integral_const_mul, hreg.2.2.2.1, hreg.2.2.2.2.2.2.1] at hle
  nlinarith

/-- Bridge to `InformationTheory.HasLocationScore`: a Fisher-regular kernel induces a probability
measure with `L^2` location score `densityLocationScore`. -/
theorem hasLocationScore_withDensity_kernel {p : ℝ → ℝ} {I K : ℝ}
    (hreg : IsFisherRegularKernel p I K) :
    InformationTheory.HasLocationScore (volume.withDensity fun z ↦ ENNReal.ofReal (p z))
      (InformationTheory.densityLocationScore p
        ((isFisherRegularKernel_iff.mp hreg).1.differentiable (by decide))
        (isFisherRegularKernel_iff.mp hreg).2.1
        (isFisherRegularKernel_iff.mp hreg).2.2.2.2.2.1) := by
  have hint_d := integrable_deriv_of_fisherRegular hreg
  rw [isFisherRegularKernel_iff] at hreg
  exact InformationTheory.hasLocationScore_withDensity_of_differentiable
    (hreg.1.differentiable (by decide)) hreg.2.1 hreg.2.2.2.1 hint_d hreg.2.2.2.2.2.1

/-- Bridge to `InformationTheory.locationFisherInfo`: the finite Fisher information of a
Fisher-regular kernel agrees with `I`. -/
theorem toReal_locationFisherInfo_withDensity_kernel {p : ℝ → ℝ} {I K : ℝ}
    (hreg : IsFisherRegularKernel p I K) :
    (InformationTheory.locationFisherInfo
      (volume.withDensity fun z ↦ ENNReal.ofReal (p z))).toReal = I := by
  have hint_d := integrable_deriv_of_fisherRegular hreg
  rw [isFisherRegularKernel_iff] at hreg
  rw [InformationTheory.locationFisherInfo_withDensity_of_differentiable
    (hreg.1.differentiable (by decide)) hreg.2.1 hreg.2.2.2.1 hint_d hreg.2.2.2.2.2.1,
    hreg.2.2.2.2.2.2.1, ENNReal.toReal_ofReal hreg.2.2.2.2.1]

/-- Every Fisher-regular kernel has strictly positive Fisher information `0 < I`. -/
theorem fisherInfo_pos_of_fisherRegular {p : ℝ → ℝ} {I K : ℝ}
    (hreg : IsFisherRegularKernel p I K) : 0 < I := by
  rw [← toReal_locationFisherInfo_withDensity_kernel hreg]
  exact (hasLocationScore_withDensity_kernel hreg).toReal_locationFisherInfo_pos

/-- For a Fisher-regular kernel, `∫ p'(z) dz = 0`. -/
theorem integral_deriv_eq_zero {p : ℝ → ℝ} {I K : ℝ}
    (hreg : IsFisherRegularKernel p I K) : ∫ z : ℝ, deriv p z = 0 := by
  have hzero := (hasLocationScore_withDensity_kernel hreg).integral_eq_zero
  have hr := isFisherRegularKernel_iff.mp hreg
  have hdiff : Differentiable ℝ p := hr.1.differentiable (by decide)
  rw [integral_congr_ae (InformationTheory.densityLocationScore_ae_eq hdiff hr.2.1 hr.2.2.2.2.2.1),
    TauCeti.Probability.integral_withDensity_ofReal hr.1.continuous.measurable.aemeasurable
      (ae_of_all _ hr.2.1)] at hzero
  have heq : (∫ z : ℝ, p z • (-deriv p z / p z)) = -(∫ z : ℝ, deriv p z) := by
    rw [← integral_neg]
    refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
    dsimp only
    have hmul := mul_kernelScore_eq_deriv hdiff hr.2.1 z
    rw [kernelScore_def] at hmul
    rw [smul_eq_mul, neg_div, mul_neg, hmul]
  linarith

/-- For a Fisher-regular kernel, the expected score vanishes: `∫ p(z) s(z) dz = 0`. -/
theorem integral_mul_kernelScore_eq_zero {p : ℝ → ℝ} {I K : ℝ}
    (hreg : IsFisherRegularKernel p I K) : ∫ z : ℝ, p z * kernelScore p z = 0 := by
  have hr := isFisherRegularKernel_iff.mp hreg
  rw [integral_congr_ae (ae_of_all _ fun z ↦
    mul_kernelScore_eq_deriv (hr.1.differentiable (by decide)) hr.2.1 z)]
  exact integral_deriv_eq_zero hreg

/-- For a Fisher-regular kernel, `∫ p(z) s(z)^2 dz = I`. -/
theorem integral_mul_kernelScore_sq_eq {p : ℝ → ℝ} {I K : ℝ}
    (hreg : IsFisherRegularKernel p I K) : ∫ z : ℝ, p z * (kernelScore p z) ^ 2 = I := by
  rw [integral_congr_ae (ae_of_all _ fun z ↦ mul_kernelScore_sq_eq z)]
  exact (isFisherRegularKernel_iff.mp hreg).2.2.2.2.2.2.1

/-- For a symmetric unimodal Fisher-regular kernel, `∫ |p'(z)| dz = 2 * p(0)`. -/
theorem integral_abs_deriv_eq_two_mul_zero {p : ℝ → ℝ} {I K : ℝ}
    (hreg : IsFisherRegularKernel p I K) (hsym : IsSymmUnimodalKernel p) :
    ∫ z : ℝ, |deriv p z| = 2 * p 0 := by
  have hint_d := integrable_deriv_of_fisherRegular hreg
  rw [isFisherRegularKernel_iff] at hreg
  rw [isSymmUnimodalKernel_iff] at hsym
  have hdiff : Differentiable ℝ p := hreg.1.differentiable (by decide)
  have hderiv_neg : ∀ z : ℝ, deriv p (-z) = -deriv p z := fun z ↦ by
    have h1 := (hdiff (-z)).hasDerivAt.comp z (hasDerivAt_neg z)
    have h2 : HasDerivAt (fun t ↦ p (-t)) (deriv p z) z := by
      have heq : (fun t ↦ p (-t)) = p := funext hsym.1
      rw [heq]; exact (hdiff z).hasDerivAt
    linarith [h1.unique h2]
  have hpos_int : ∫ z in Ioi (0 : ℝ), |deriv p z| = p 0 := by
    rw [setIntegral_congr_fun measurableSet_Ioi fun z hz ↦ abs_of_nonpos (hsym.2.1 z hz),
      integral_neg]
    linarith [integral_Ioi_of_hasDerivAt_of_tendsto' (a := (0 : ℝ))
      (fun z _ ↦ (hdiff z).hasDerivAt) hint_d.integrableOn hsym.2.2]
  have hneg_int : ∫ z in Iic (0 : ℝ), |deriv p z| = p 0 := by
    have heq : EqOn (fun z : ℝ ↦ |deriv p z|) (fun z ↦ |deriv p (-z)|) (Iic 0) :=
      fun z _ ↦ by dsimp only; rw [hderiv_neg, abs_neg]
    rw [setIntegral_congr_fun measurableSet_Iic heq,
      integral_comp_neg_Iic (f := fun t ↦ |deriv p t|), neg_zero, hpos_int]
  have hdisj : Disjoint (Iic (0 : ℝ)) (Ioi 0) :=
    Set.disjoint_left.mpr fun _ hz1 hz2 ↦ not_lt_of_ge hz1 hz2
  calc ∫ z : ℝ, |deriv p z|
      = ∫ z in univ, |deriv p z| := setIntegral_univ.symm
    _ = (∫ z in Iic (0 : ℝ), |deriv p z|) + ∫ z in Ioi (0 : ℝ), |deriv p z| := by
        rw [(Iic_union_Ioi).symm, setIntegral_union hdisj measurableSet_Ioi
          hint_d.abs.integrableOn hint_d.abs.integrableOn]
    _ = 2 * p 0 := by rw [hneg_int, hpos_int]; ring

/-- Total variation upper bound `∫ |p'(z)| dz ≤ 2 * p(0)` for a symmetric unimodal kernel. -/
theorem integral_abs_deriv_le_two_mul_zero {p : ℝ → ℝ} {I K : ℝ}
    (hreg : IsFisherRegularKernel p I K) (hsym : IsSymmUnimodalKernel p) :
    ∫ z : ℝ, |deriv p z| ≤ 2 * p 0 :=
  (integral_abs_deriv_eq_two_mul_zero hreg hsym).le

end OneDimScoreCalculus

/-! ### Section 3: Product Kernel Measure & Score Moments -/

section ProductKernelMoments

/-- Integrability under affine coordinate rescaling. -/
lemma integrable_affine_scale {φ : ℝ → ℝ} (hφ : Integrable φ volume) (μ σ : ℝ)
    (hσ : 0 < σ) : Integrable (fun t : ℝ ↦ φ ((t - μ) / σ)) volume := by
  simpa [sub_eq_add_neg] using (hφ.comp_div hσ.ne').comp_sub_right μ

/-- Change-of-variables for affine coordinate rescaling. -/
lemma integral_affine_scale {φ : ℝ → ℝ} (μ σ : ℝ) (hσ : 0 < σ) :
    ∫ t : ℝ, σ⁻¹ * φ ((t - μ) / σ) = ∫ z : ℝ, φ z := by
  rw [integral_const_mul]
  have hshift : ∫ t : ℝ, φ ((t - μ) / σ) = ∫ t : ℝ, φ (t / σ) := by
    simpa using integral_sub_right_eq_self (fun t : ℝ ↦ φ (t / σ)) μ
  rw [hshift, Measure.integral_comp_div φ σ, abs_of_pos hσ, smul_eq_mul,
    ← mul_assoc, inv_mul_cancel₀ hσ.ne', one_mul]

/-- Lebesgue integrability of a product of coordinate functions on `EuclideanSpace ℝ (Fin d)`. -/
lemma integrable_prod_euclideanSpace {d : ℕ} {φ : Fin d → ℝ → ℝ}
    (hφ : ∀ i : Fin d, Integrable (φ i) volume) :
    Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ ∏ i : Fin d, φ i (x i)) volume :=
  ((PiLp.volume_preserving_toLp (Fin d)).integrable_comp_emb
    (MeasurableEquiv.toLp 2 (Fin d → ℝ)).measurableEmbedding).mp (Integrable.fintype_prod hφ)

/-- Fubini factorization of a product of coordinate functions on `EuclideanSpace ℝ (Fin d)`. -/
lemma integral_prod_euclideanSpace {d : ℕ} (φ : Fin d → ℝ → ℝ) :
    ∫ x : EuclideanSpace ℝ (Fin d), ∏ i : Fin d, φ i (x i) = ∏ i : Fin d, ∫ t : ℝ, φ i t := by
  have h1 := (PiLp.volume_preserving_toLp (Fin d)).integral_comp
    (MeasurableEquiv.toLp 2 (Fin d → ℝ)).measurableEmbedding
    (fun x : EuclideanSpace ℝ (Fin d) ↦ ∏ i : Fin d, φ i (x i))
  rw [← h1, integral_fintype_prod_volume_eq_prod]

/-- Integrability and Fubini factorization when one coordinate factor of `prodKernel` is replaced
by an integrable 1D function `ψ`. -/
lemma prod_replace_one {d : ℕ} {p ψ : ℝ → ℝ} (hp : Integrable p volume)
    (hmass : ∫ z : ℝ, p z = 1) (hψ : Integrable ψ volume)
    (μ : EuclideanSpace ℝ (Fin d)) {σ : Fin d → ℝ} (hσ : ∀ k : Fin d, 0 < σ k) (i : Fin d) :
    Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦
        ψ (x i) * ∏ k ∈ Finset.univ.erase i, (σ k)⁻¹ * p ((x k - μ k) / σ k)) volume ∧
      ∫ x : EuclideanSpace ℝ (Fin d),
        ψ (x i) * ∏ k ∈ Finset.univ.erase i, (σ k)⁻¹ * p ((x k - μ k) / σ k) = ∫ t : ℝ, ψ t := by
  let φ : Fin d → ℝ → ℝ :=
    Function.update (fun k t ↦ (σ k)⁻¹ * p ((t - μ k) / σ k)) i ψ
  have heq : (fun x : EuclideanSpace ℝ (Fin d) ↦
      ψ (x i) * ∏ k ∈ Finset.univ.erase i, (σ k)⁻¹ * p ((x k - μ k) / σ k)) =
      fun x ↦ ∏ k : Fin d, φ k (x k) := by
    ext x
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
    simp only [φ, Function.update_self]
    congr 1
    exact Finset.prod_congr rfl fun k hk ↦ by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]
  rw [heq]
  constructor
  · refine integrable_prod_euclideanSpace fun k ↦ ?_
    by_cases hki : k = i
    · subst hki; simpa [φ] using hψ
    · simp only [φ, Function.update_of_ne hki]
      exact (integrable_affine_scale hp (μ k) (σ k) (hσ k)).const_mul (σ k)⁻¹
  · rw [integral_prod_euclideanSpace, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
    simp only [φ, Function.update_self]
    have hrest : ∏ k ∈ Finset.univ.erase i, ∫ t : ℝ, φ k t = 1 :=
      Finset.prod_eq_one fun k hk ↦ by
        simp only [φ, Function.update_of_ne (Finset.ne_of_mem_erase hk)]
        rw [integral_affine_scale (μ k) (σ k) (hσ k), hmass]
    rw [hrest, mul_one]

/-- Integrability and Fubini factorization when two distinct coordinate factors `i ≠ j` of
`prodKernel` are replaced by integrable 1D functions `ψ₁, ψ₂`. -/
lemma prod_replace_two {d : ℕ} {p ψ₁ ψ₂ : ℝ → ℝ} (hp : Integrable p volume)
    (hmass : ∫ z : ℝ, p z = 1) (hψ₁ : Integrable ψ₁ volume) (hψ₂ : Integrable ψ₂ volume)
    (μ : EuclideanSpace ℝ (Fin d)) {σ : Fin d → ℝ} (hσ : ∀ k : Fin d, 0 < σ k)
    {i j : Fin d} (hij : j ≠ i) :
    Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦
        ψ₁ (x i) * ψ₂ (x j) *
          ∏ k ∈ (Finset.univ.erase i).erase j, (σ k)⁻¹ * p ((x k - μ k) / σ k)) volume ∧
      ∫ x : EuclideanSpace ℝ (Fin d),
        ψ₁ (x i) * ψ₂ (x j) *
          ∏ k ∈ (Finset.univ.erase i).erase j, (σ k)⁻¹ * p ((x k - μ k) / σ k) =
        (∫ t : ℝ, ψ₁ t) * (∫ t : ℝ, ψ₂ t) := by
  let φ : Fin d → ℝ → ℝ :=
    Function.update (Function.update (fun k t ↦ (σ k)⁻¹ * p ((t - μ k) / σ k)) i ψ₁) j ψ₂
  have hφ_j : φ j = ψ₂ := by simp only [φ, Function.update_self]
  have hφ_i : φ i = ψ₁ := by simp only [φ, Function.update_of_ne hij.symm, Function.update_self]
  have hφ_other : ∀ k, k ≠ i → k ≠ j → φ k = fun t ↦ (σ k)⁻¹ * p ((t - μ k) / σ k) :=
    fun k hki hkj ↦ by simp only [φ, Function.update_of_ne hkj, Function.update_of_ne hki]
  have heq : (fun x : EuclideanSpace ℝ (Fin d) ↦
      ψ₁ (x i) * ψ₂ (x j) *
        ∏ k ∈ (Finset.univ.erase i).erase j, (σ k)⁻¹ * p ((x k - μ k) / σ k)) =
      fun x ↦ ∏ k : Fin d, φ k (x k) := by
    ext x
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
      ← Finset.mul_prod_erase (Finset.univ.erase i) _
        (Finset.mem_erase.mpr ⟨hij, Finset.mem_univ j⟩), hφ_i, hφ_j, ← mul_assoc]
    congr 1
    exact Finset.prod_congr rfl fun k hk ↦ by
      rw [hφ_other k (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hk))
        (Finset.ne_of_mem_erase hk)]
  rw [heq]
  constructor
  · refine integrable_prod_euclideanSpace fun k ↦ ?_
    by_cases hkj : k = j
    · subst hkj; rw [hφ_j]; exact hψ₂
    · by_cases hki : k = i
      · subst hki; rw [hφ_i]; exact hψ₁
      · rw [hφ_other k hki hkj]
        exact (integrable_affine_scale hp (μ k) (σ k) (hσ k)).const_mul (σ k)⁻¹
  · rw [integral_prod_euclideanSpace, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
      ← Finset.mul_prod_erase (Finset.univ.erase i) _
        (Finset.mem_erase.mpr ⟨hij, Finset.mem_univ j⟩), hφ_i, hφ_j]
    have hrest : ∏ k ∈ (Finset.univ.erase i).erase j, ∫ t : ℝ, φ k t = 1 :=
      Finset.prod_eq_one fun k hk ↦ by
        rw [hφ_other k (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hk))
          (Finset.ne_of_mem_erase hk), integral_affine_scale (μ k) (σ k) (hσ k), hmass]
    rw [hrest, mul_one]

/-- Nonnegativity of the product smoothing kernel `prodKernel`. -/
theorem prodKernel_nonneg {d : ℕ} {p : ℝ → ℝ} (hnn : ∀ z : ℝ, 0 ≤ p z)
    (μ : EuclideanSpace ℝ (Fin d)) {σ : Fin d → ℝ} (hσ : ∀ i : Fin d, 0 < σ i)
    (x : EuclideanSpace ℝ (Fin d)) : 0 ≤ prodKernel d p μ σ x := by
  rw [prodKernel_def]
  exact Finset.prod_nonneg fun i _ ↦ mul_nonneg (inv_nonneg.mpr (hσ i).le) (hnn _)

/-- Continuity of `prodKernel d p μ σ` as a function of `x`. -/
theorem continuous_prodKernel {d : ℕ} {p : ℝ → ℝ} (hp : Continuous p)
    (μ : EuclideanSpace ℝ (Fin d)) (σ : Fin d → ℝ) :
    Continuous (prodKernel d p μ σ) := by
  have hfun : prodKernel d p μ σ =
      fun x ↦ ∏ i : Fin d, (σ i)⁻¹ * p ((x i - μ i) / σ i) :=
    funext fun x ↦ prodKernel_def d p μ σ x
  rw [hfun]
  refine continuous_finsetProd _ fun i _ ↦ continuous_const.mul ?_
  exact hp.comp (((PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i).sub continuous_const).div_const _)

/-- Lebesgue integrability of `prodKernel d p μ σ`. -/
theorem integrable_prodKernel {d : ℕ} {p : ℝ → ℝ} (hp : Integrable p volume)
    (μ : EuclideanSpace ℝ (Fin d)) {σ : Fin d → ℝ} (hσ : ∀ i : Fin d, 0 < σ i) :
    Integrable (prodKernel d p μ σ) volume := by
  have hfun : prodKernel d p μ σ =
      fun x ↦ ∏ i : Fin d, (σ i)⁻¹ * p ((x i - μ i) / σ i) :=
    funext fun x ↦ prodKernel_def d p μ σ x
  rw [hfun]
  exact integrable_prod_euclideanSpace fun i ↦
    (integrable_affine_scale hp (μ i) (σ i) (hσ i)).const_mul (σ i)⁻¹

/-- Unit mass of `prodKernel d p μ σ`. -/
theorem integral_prodKernel_eq_one {d : ℕ} {p : ℝ → ℝ} (hmass : ∫ z : ℝ, p z = 1)
    (μ : EuclideanSpace ℝ (Fin d)) {σ : Fin d → ℝ} (hσ : ∀ i : Fin d, 0 < σ i) :
    ∫ x : EuclideanSpace ℝ (Fin d), prodKernel d p μ σ x = 1 := by
  have hfun : prodKernel d p μ σ =
      fun x ↦ ∏ i : Fin d, (σ i)⁻¹ * p ((x i - μ i) / σ i) :=
    funext fun x ↦ prodKernel_def d p μ σ x
  rw [hfun]
  dsimp only
  rw [integral_prod_euclideanSpace (fun i t ↦ (σ i)⁻¹ * p ((t - μ i) / σ i))]
  exact Finset.prod_eq_one fun i _ ↦ by rw [integral_affine_scale (μ i) (σ i) (hσ i), hmass]

/-- `prodKernelMeasure d p μ σ` is a probability measure for a Fisher-regular kernel. -/
theorem isProbabilityMeasure_prodKernelMeasure {d : ℕ} {p : ℝ → ℝ} {I K : ℝ}
    (hreg : IsFisherRegularKernel p I K) (μ : EuclideanSpace ℝ (Fin d))
    {σ : Fin d → ℝ} (hσ : ∀ i : Fin d, 0 < σ i) :
    IsProbabilityMeasure (prodKernelMeasure d p μ σ) := by
  have hr := isFisherRegularKernel_iff.mp hreg
  refine ⟨?_⟩
  rw [prodKernelMeasure_def, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
    ← ofReal_integral_eq_lintegral_ofReal (integrable_prodKernel hr.2.2.1 μ hσ)
      (ae_of_all _ fun x ↦ prodKernel_nonneg hr.2.1 μ hσ x),
    integral_prodKernel_eq_one hr.2.2.2.1 μ hσ, ENNReal.ofReal_one]

/-- Integration against `prodKernelMeasure` equals weighted Lebesgue integration by `prodKernel`. -/
theorem integral_prodKernelMeasure_eq {d : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {p : ℝ → ℝ} (hcont : Continuous p) (hnn : ∀ z : ℝ, 0 ≤ p z)
    (μ : EuclideanSpace ℝ (Fin d)) {σ : Fin d → ℝ} (hσ : ∀ i : Fin d, 0 < σ i)
    (h : EuclideanSpace ℝ (Fin d) → E) :
    ∫ x, h x ∂(prodKernelMeasure d p μ σ) = ∫ x, prodKernel d p μ σ x • h x := by
  rw [prodKernelMeasure_def]
  exact TauCeti.Probability.integral_withDensity_ofReal
    (continuous_prodKernel hcont μ σ).measurable.aemeasurable
    (ae_of_all _ fun x ↦ prodKernel_nonneg hnn μ hσ x) h

/-- Coordinate identity for `prodKernel d p μ σ x * scoreVec d p μ σ x i`. -/
lemma prodKernel_mul_scoreVec_coord {d : ℕ} {p : ℝ → ℝ} (hdiff : Differentiable ℝ p)
    (hnn : ∀ z : ℝ, 0 ≤ p z) (μ : EuclideanSpace ℝ (Fin d)) (σ : Fin d → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    prodKernel d p μ σ x * scoreVec d p μ σ x i =
      -((σ i)⁻¹ ^ 2 * deriv p ((x i - μ i) / σ i)) *
        ∏ k ∈ Finset.univ.erase i, (σ k)⁻¹ * p ((x k - μ k) / σ k) := by
  rw [prodKernel_def, scoreVec_apply, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
  have hmul := mul_kernelScore_eq_deriv hdiff hnn ((x i - μ i) / σ i)
  calc ((σ i)⁻¹ * p ((x i - μ i) / σ i) *
          ∏ k ∈ Finset.univ.erase i, (σ k)⁻¹ * p ((x k - μ k) / σ k)) *
        -((σ i)⁻¹ * kernelScore p ((x i - μ i) / σ i))
      = -((σ i)⁻¹ ^ 2 * (p ((x i - μ i) / σ i) * kernelScore p ((x i - μ i) / σ i))) *
        ∏ k ∈ Finset.univ.erase i, (σ k)⁻¹ * p ((x k - μ k) / σ k) := by ring
    _ = -((σ i)⁻¹ ^ 2 * deriv p ((x i - μ i) / σ i)) *
        ∏ k ∈ Finset.univ.erase i, (σ k)⁻¹ * p ((x k - μ k) / σ k) := by rw [hmul]

/-- Weighted Lebesgue integral of `prodKernel • scoreVec` vanishes. -/
theorem integral_prodKernel_mul_scoreVec_eq_zero {d : ℕ} {p : ℝ → ℝ} {I K : ℝ}
    (hreg : IsFisherRegularKernel p I K) (μ : EuclideanSpace ℝ (Fin d))
    {σ : Fin d → ℝ} (hσ : ∀ i : Fin d, 0 < σ i) :
    ∫ x : EuclideanSpace ℝ (Fin d), prodKernel d p μ σ x • scoreVec d p μ σ x = 0 := by
  have hint_d := integrable_deriv_of_fisherRegular hreg
  have hr := isFisherRegularKernel_iff.mp hreg
  have hdiff : Differentiable ℝ p := hr.1.differentiable (by decide)
  have hcoord : ∀ i : Fin d,
      Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦
        prodKernel d p μ σ x * scoreVec d p μ σ x i) volume ∧
      ∫ x : EuclideanSpace ℝ (Fin d),
        prodKernel d p μ σ x * scoreVec d p μ σ x i = 0 := fun i ↦ by
    have hfun : (fun x ↦ prodKernel d p μ σ x * scoreVec d p μ σ x i) =
        fun x ↦ -((σ i)⁻¹ ^ 2 * deriv p ((x i - μ i) / σ i)) *
          ∏ k ∈ Finset.univ.erase i, (σ k)⁻¹ * p ((x k - μ k) / σ k) :=
      funext fun x ↦ prodKernel_mul_scoreVec_coord hdiff hr.2.1 μ σ x i
    have hψ : Integrable (fun t : ℝ ↦ -((σ i)⁻¹ ^ 2 * deriv p ((t - μ i) / σ i))) volume :=
      ((integrable_affine_scale hint_d (μ i) (σ i) (hσ i)).const_mul ((σ i)⁻¹ ^ 2)).neg
    have hrep := prod_replace_one hr.2.2.1 hr.2.2.2.1 hψ μ hσ i
    rw [hfun]
    refine ⟨hrep.1, ?_⟩
    rw [hrep.2]
    have hpull : (fun t : ℝ ↦ -((σ i)⁻¹ ^ 2 * deriv p ((t - μ i) / σ i))) =
        fun t : ℝ ↦ -((σ i)⁻¹) * ((σ i)⁻¹ * deriv p ((t - μ i) / σ i)) := by ext t; ring
    rw [hpull, integral_const_mul, integral_affine_scale (μ i) (σ i) (hσ i),
      integral_deriv_eq_zero hreg, mul_zero]
  have hdecomp : (fun x : EuclideanSpace ℝ (Fin d) ↦
      prodKernel d p μ σ x • scoreVec d p μ σ x) =
      fun x ↦ ∑ i : Fin d,
        (prodKernel d p μ σ x * scoreVec d p μ σ x i) • EuclideanSpace.single i (1 : ℝ) := by
    funext x
    ext i
    simp [WithLp.ofLp_sum, Pi.single_apply]
  rw [hdecomp, integral_finsetSum Finset.univ fun i _ ↦ (hcoord i).1.smul_const _]
  exact Finset.sum_eq_zero fun i _ ↦ by
    rw [integral_smul_const, (hcoord i).2, zero_smul]

/-- The expected score vector under `prodKernelMeasure` vanishes. -/
theorem integral_scoreVec_eq_zero {d : ℕ} {p : ℝ → ℝ} {I K : ℝ}
    (hreg : IsFisherRegularKernel p I K) (μ : EuclideanSpace ℝ (Fin d))
    {σ : Fin d → ℝ} (hσ : ∀ i : Fin d, 0 < σ i) :
    ∫ x, scoreVec d p μ σ x ∂(prodKernelMeasure d p μ σ) = 0 := by
  have hr := isFisherRegularKernel_iff.mp hreg
  rw [integral_prodKernelMeasure_eq hr.1.continuous hr.2.1 μ hσ]
  exact integral_prodKernel_mul_scoreVec_eq_zero hreg μ hσ

/-- Exact second moment of the score norm under `prodKernelMeasure`:
`E[‖S_{μ,Σ}(X)‖²] = I * ∑_i σ_i⁻²`. -/
theorem integral_norm_sq_scoreVec_eq {d : ℕ} {p : ℝ → ℝ} {I K : ℝ}
    (hreg : IsFisherRegularKernel p I K) (μ : EuclideanSpace ℝ (Fin d))
    {σ : Fin d → ℝ} (hσ : ∀ i : Fin d, 0 < σ i) :
    ∫ x, ‖scoreVec d p μ σ x‖ ^ 2 ∂(prodKernelMeasure d p μ σ) =
      I * ∑ i : Fin d, (σ i)⁻¹ ^ 2 := by
  have hr := isFisherRegularKernel_iff.mp hreg
  rw [integral_prodKernelMeasure_eq hr.1.continuous hr.2.1 μ hσ]
  have hrew : (fun x : EuclideanSpace ℝ (Fin d) ↦
      prodKernel d p μ σ x • ‖scoreVec d p μ σ x‖ ^ 2) =
      fun x ↦ ∑ i : Fin d, prodKernel d p μ σ x *
        ((σ i)⁻¹ ^ 2 * (kernelScore p ((x i - μ i) / σ i)) ^ 2) := by
    funext x; rw [smul_eq_mul, norm_sq_scoreVec, Finset.mul_sum]
  have hterm : ∀ i : Fin d,
      Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦
        prodKernel d p μ σ x * ((σ i)⁻¹ ^ 2 * (kernelScore p ((x i - μ i) / σ i)) ^ 2)) volume ∧
      ∫ x : EuclideanSpace ℝ (Fin d),
        prodKernel d p μ σ x * ((σ i)⁻¹ ^ 2 * (kernelScore p ((x i - μ i) / σ i)) ^ 2) =
        I * (σ i)⁻¹ ^ 2 := fun i ↦ by
    have hfun : (fun x : EuclideanSpace ℝ (Fin d) ↦
        prodKernel d p μ σ x * ((σ i)⁻¹ ^ 2 * (kernelScore p ((x i - μ i) / σ i)) ^ 2)) =
        fun x ↦ ((σ i)⁻¹ ^ 2 * ((σ i)⁻¹ *
          ((deriv p ((x i - μ i) / σ i)) ^ 2 / p ((x i - μ i) / σ i)))) *
          ∏ k ∈ Finset.univ.erase i, (σ k)⁻¹ * p ((x k - μ k) / σ k) := by
      funext x
      rw [prodKernel_def, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
      have hsq := mul_kernelScore_sq_eq (p := p) ((x i - μ i) / σ i)
      calc ((σ i)⁻¹ * p ((x i - μ i) / σ i) *
              ∏ k ∈ Finset.univ.erase i, (σ k)⁻¹ * p ((x k - μ k) / σ k)) *
            ((σ i)⁻¹ ^ 2 * (kernelScore p ((x i - μ i) / σ i)) ^ 2)
          = ((σ i)⁻¹ ^ 2 * ((σ i)⁻¹ * (p ((x i - μ i) / σ i) *
              (kernelScore p ((x i - μ i) / σ i)) ^ 2))) *
            ∏ k ∈ Finset.univ.erase i, (σ k)⁻¹ * p ((x k - μ k) / σ k) := by ring
        _ = _ := by rw [hsq]
    have hψ : Integrable (fun t : ℝ ↦ (σ i)⁻¹ ^ 2 * ((σ i)⁻¹ *
        ((deriv p ((t - μ i) / σ i)) ^ 2 / p ((t - μ i) / σ i)))) volume :=
      ((integrable_affine_scale hr.2.2.2.2.2.1 (μ i) (σ i) (hσ i)).const_mul (σ i)⁻¹).const_mul _
    have hrep := prod_replace_one hr.2.2.1 hr.2.2.2.1 hψ μ hσ i
    rw [hfun]
    refine ⟨hrep.1, ?_⟩
    rw [hrep.2, integral_const_mul,
      integral_affine_scale (φ := fun z ↦ (deriv p z) ^ 2 / p z) (μ i) (σ i) (hσ i),
      hr.2.2.2.2.2.2.1, mul_comm]
  rw [hrew, integral_finsetSum Finset.univ fun i _ ↦ (hterm i).1, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ (hterm i).2

/-- Upper bound `E[‖S_{μ,Σ}(X)‖²] ≤ I * scaleSumSq d σ`. -/
theorem integral_norm_sq_scoreVec_le {d : ℕ} {p : ℝ → ℝ} {I K : ℝ}
    (hreg : IsFisherRegularKernel p I K) (μ : EuclideanSpace ℝ (Fin d))
    {σ : Fin d → ℝ} (hσ : ∀ i : Fin d, 0 < σ i) :
    ∫ x, ‖scoreVec d p μ σ x‖ ^ 2 ∂(prodKernelMeasure d p μ σ) ≤ I * scaleSumSq d σ := by
  rw [integral_norm_sq_scoreVec_eq hreg μ hσ]
  exact mul_le_mul_of_nonneg_left (sum_inv_sq_le_scaleSumSq σ)
    (isFisherRegularKernel_iff.mp hreg).2.2.2.2.1

end ProductKernelMoments

end Papers.arxiv_2605_27316
