module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gergely Flamich, Öykü Sıla Güner, Yanxiao
   Liu, Deniz Gündüz, "Scalable Differentially Private Data Compression via Diffusion and
   Stochastic Codes", arXiv:2607.03392, https://arxiv.org/abs/2607.03392. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Papers.arxiv_2607_03392.Defs
public import TauCeti.Probability.Distributions.Laplace.Basic

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Papers.arxiv_2607_03392.DiffusionPrivacy
import TauCeti.InformationTheory.KullbackLeibler.ChainRule
import TauCeti.MeasureTheory.Integral.Bochner.Basic

/-!
# Moment-Matching Relative Entropy Comparison (`arXiv:2607.03392`, Appendix C)

Formalizes Appendix C (`sec:factor_two_increase_explanation`, `main.tex:1398-1417`) of
*Scalable Differentially Private Data Compression via Diffusion and Stochastic Codes*
(`arXiv:2607.03392`), explaining the factor-of-two bitrate increase when replacing equal-variance
Gaussians with moment-matched Laplace distributions.

## Main results

- `klDiv_gaussianReal_eq`: exact KL divergence of two equal-variance 1D Gaussians
  `D_KL[N(μ_q, σ²) ‖ N(μ_p, σ²)] = (μ_p - μ_q)² / (2 σ²) = δ² / 2` (`eq:gauss_kl`,
  `main.tex:1412`).
- `klDiv_laplaceMeasure_eq`, `klDiv_momentMatchedLaplace_eq`: exact KL divergence of two
  same-scale 1D Laplace distributions `|μ_p - μ_q| / b - 1 + exp(-|μ_p - μ_q| / b)`, specializing
  to `√2 δ - 1 + exp(-√2 δ)` for `b = σ / √2` (`main.tex:1413`).
- `laplace_kl_taylor_bounds`, `laplace_kl_isBigO_cube`,
  `tendsto_momentMatchedLaplace_div_gaussian_kl`:
  global bounds `δ² - (√2 / 3) δ³ ≤ √2 δ - 1 + exp(-√2 δ) ≤ δ²`, Taylor expansion
  `δ² + O(δ³)` (`eq:taylor_simple_lap_kl`, `main.tex:1414-1416`), and exact ratio limit `→ 2`
  as `δ → 0⁺` (`main.tex:1417`).
- `klDiv_pi_eq_sum`: dimensionwise chain rule for factorized `Fin d` product distributions
  (`main.tex:1401`).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Asymptotics
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2607_03392

/-! ### Helper: Radon–Nikodym Ratio of Two Positive Densities Against Lebesgue Measure -/

private lemma ae_rnDeriv_withDensity_div {f g : ℝ → ℝ}
    (hf_meas : Measurable f) (hg_meas : Measurable g)
    (hf_pos : ∀ y, 0 < f y) (hg_pos : ∀ y, 0 < g y)
    (hf_int : Integrable f volume) (hg_int : Integrable g volume) :
    let μ := volume.withDensity (fun y ↦ ENNReal.ofReal (f y))
    let ν := volume.withDensity (fun y ↦ ENNReal.ofReal (g y))
    μ ≪ ν ∧
      (∀ᵐ y ∂μ, μ.rnDeriv ν y = ENNReal.ofReal (f y / g y)) := by
  intro μ ν
  have hμ_fin : IsFiniteMeasure μ := by
    refine ⟨?_⟩
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hf_int (ae_of_all _ fun y ↦ (hf_pos y).le)]
    exact ENNReal.ofReal_lt_top
  have hν_fin : IsFiniteMeasure ν := by
    refine ⟨?_⟩
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hg_int (ae_of_all _ fun y ↦ (hg_pos y).le)]
    exact ENNReal.ofReal_lt_top
  have hν_eq : μ = ν.withDensity (fun y ↦ ENNReal.ofReal (f y / g y)) := by
    dsimp only [μ, ν]
    refine Measure.ext fun S hS ↦ ?_
    have hmg : Measurable (fun y ↦ ENNReal.ofReal (g y)) := hg_meas.ennreal_ofReal
    have hmfg : Measurable (fun y ↦ ENNReal.ofReal (f y / g y)) :=
      (hf_meas.div hg_meas).ennreal_ofReal
    rw [withDensity_apply _ hS, withDensity_apply _ hS,
      setLIntegral_withDensity_eq_setLIntegral_mul volume hmg hmfg hS]
    refine setLIntegral_congr_fun hS fun y _ ↦ ?_
    rw [Pi.mul_apply, ← ENNReal.ofReal_mul (hg_pos y).le, mul_div_cancel₀ _ (hg_pos y).ne']
  have hac : μ ≪ ν := by
    rw [hν_eq]
    exact withDensity_absolutelyContinuous _ _
  refine ⟨hac, ?_⟩
  have hrn_ν : μ.rnDeriv ν =ᵐ[ν] fun y ↦ ENNReal.ofReal (f y / g y) := by
    rw [hν_eq]
    exact Measure.rnDeriv_withDensity ν ((hf_meas.div hg_meas).ennreal_ofReal)
  exact hac.ae_eq hrn_ν

/-! ### Exact 1D Gaussian Relative Entropy (`eq:gauss_kl`, `main.tex:1412`) -/

/-- **Exact KL divergence between two equal-variance 1D Gaussians** (`eq:gauss_kl`,
`main.tex:1412`): for `σ > 0` and `v = σ²`,
`(klDiv (gaussianReal μ_q v) (gaussianReal μ_p v)).toReal = (μ_p - μ_q)² / (2 σ²)`. -/
theorem klDiv_gaussianReal_eq (μ_q μ_p : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    let v : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩
    (InformationTheory.klDiv (gaussianReal μ_q v) (gaussianReal μ_p v)).toReal =
      (μ_p - μ_q) ^ 2 / (2 * σ ^ 2) := by
  intro v
  have hv : v ≠ 0 := by
    intro h
    have : σ ^ 2 = 0 := congrArg NNReal.toReal h
    exact hσ.ne' (sq_eq_zero_iff.mp this)
  have hμ_eq : gaussianReal μ_q v =
      volume.withDensity (fun y ↦ ENNReal.ofReal (gaussianPDFReal μ_q v y)) := by
    rw [gaussianReal_of_var_ne_zero _ hv]
    rfl
  have hν_eq : gaussianReal μ_p v =
      volume.withDensity (fun y ↦ ENNReal.ofReal (gaussianPDFReal μ_p v y)) := by
    rw [gaussianReal_of_var_ne_zero _ hv]
    rfl
  have hpair := ae_rnDeriv_withDensity_div
    (measurable_gaussianPDFReal μ_q v) (measurable_gaussianPDFReal μ_p v)
    (fun y ↦ gaussianPDFReal_pos μ_q v y hv) (fun y ↦ gaussianPDFReal_pos μ_p v y hv)
    (integrable_gaussianPDFReal μ_q v) (integrable_gaussianPDFReal μ_p v)
  rw [← hμ_eq, ← hν_eq] at hpair
  obtain ⟨hac, hrn⟩ := hpair
  rw [InformationTheory.toReal_klDiv_of_measure_eq hac (by simp)]
  have hllr : llr (gaussianReal μ_q v) (gaussianReal μ_p v) =ᵐ[gaussianReal μ_q v]
      fun y ↦ ((μ_q - μ_p) * y - (μ_q ^ 2 - μ_p ^ 2) / 2) / σ ^ 2 := by
    filter_upwards [hrn] with y hy
    rw [llr, hy, gaussianPDFReal_ratio_eq μ_q μ_p hv y,
      ENNReal.toReal_ofReal (Real.exp_pos _).le, Real.log_exp]
    rfl
  rw [integral_congr_ae hllr]
  have hid : Integrable (fun y : ℝ ↦ y) (gaussianReal μ_q v) :=
    (memLp_id_gaussianReal 1 (μ := μ_q) (v := v)).integrable le_rfl
  have hint_sub : Integrable (fun y : ℝ ↦ (μ_q - μ_p) * y - (μ_q ^ 2 - μ_p ^ 2) / 2)
      (gaussianReal μ_q v) := (hid.const_mul _).sub (integrable_const _)
  rw [integral_div, integral_sub (hid.const_mul _) (integrable_const _), integral_const_mul,
    integral_const, probReal_univ, one_smul]
  have hmean : ∫ y : ℝ, y ∂gaussianReal μ_q v = μ_q := integral_id_gaussianReal
  rw [hmean]
  field_simp [hσ.ne']
  ring

/-- Bits-form Gaussian KL identity (`eq:gauss_kl`, `main.tex:1412`):
`klDivBits (N(μ_q, σ²)) (N(μ_p, σ²)) * ln 2 = δ² / 2` where `δ = |μ_p - μ_q| / σ`. -/
theorem klDivBits_gaussianReal_mul_log_two (μ_q μ_p : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    let v : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩
    let δ : ℝ := |μ_p - μ_q| / σ
    klDivBits (gaussianReal μ_q v) (gaussianReal μ_p v) * Real.log 2 = δ ^ 2 / 2 := by
  intro v δ
  rw [klDivBits_mul_log_two, klDiv_gaussianReal_eq μ_q μ_p hσ]
  simp only [δ, div_pow, sq_abs]
  ring

/-! ### Exact 1D Laplace Relative Entropy (`main.tex:1413`) -/

private lemma integral_abs_sub_laplaceMeasure_zero {b a : ℝ} (hb : 0 < b) (ha : 0 ≤ a) :
    ∫ z : ℝ, |z - a| ∂TauCeti.Probability.laplaceMeasure 0 b =
      a + b * Real.exp (-a / b) := by
  have : IsProbabilityMeasure (TauCeti.Probability.laplaceMeasure 0 b) :=
    TauCeti.Probability.isProbabilityMeasure_laplaceMeasure hb 0
  have hint_z : Integrable (fun z : ℝ ↦ z) (TauCeti.Probability.laplaceMeasure 0 b) :=
    TauCeti.Probability.integrable_id_laplaceMeasure 0
  have hint_az : Integrable (fun z : ℝ ↦ a - z) (TauCeti.Probability.laplaceMeasure 0 b) :=
    (integrable_const a).sub hint_z
  have hint_abs : Integrable (fun z : ℝ ↦ |z - a|) (TauCeti.Probability.laplaceMeasure 0 b) := by
    have hz : Integrable (fun z : ℝ ↦ |z|) (TauCeti.Probability.laplaceMeasure 0 b) := by
      simpa only [sub_zero, pow_one] using
        TauCeti.Probability.integrable_pow_abs_sub_laplaceMeasure (b := b) 0 1
    have h1 : Integrable (fun z : ℝ ↦ |z| + |a|) (TauCeti.Probability.laplaceMeasure 0 b) :=
      hz.add (integrable_const |a|)
    refine Integrable.mono' h1 (by fun_prop) (ae_of_all _ fun z ↦ ?_)
    rw [Real.norm_eq_abs, abs_abs]
    exact abs_sub z a
  -- Key identity: `|z - a| = (a - z) + 2 * 1_{Ioi a}(z) * (z - a)`.
  have hdecomp (z : ℝ) :
      |z - a| = (a - z) + (Ioi a).indicator (fun z ↦ 2 * (z - a)) z := by
    by_cases hz : a < z
    · rw [Set.indicator_of_mem (Set.mem_Ioi.mpr hz), abs_of_pos (sub_pos.mpr hz)]
      ring
    · rw [Set.indicator_of_notMem (show z ∉ Ioi a from hz),
        abs_of_nonpos (sub_nonpos.mpr (not_lt.mp hz))]
      ring
  have hint_tail : Integrable ((Ioi a).indicator (fun z ↦ 2 * (z - a)))
      (TauCeti.Probability.laplaceMeasure 0 b) := by
    have heq : (Ioi a).indicator (fun z ↦ 2 * (z - a)) = fun z ↦ |z - a| - (a - z) := by
      funext z; linarith [hdecomp z]
    rw [heq]
    exact hint_abs.sub hint_az
  have hpart1 : ∫ z : ℝ, (a - z) ∂TauCeti.Probability.laplaceMeasure 0 b = a := by
    rw [integral_sub (integrable_const a) hint_z, integral_const, probReal_univ, one_smul,
      TauCeti.Probability.integral_id_laplaceMeasure hb 0, sub_zero]
  have hpart2 : ∫ z : ℝ, (Ioi a).indicator (fun z ↦ 2 * (z - a)) z
      ∂TauCeti.Probability.laplaceMeasure 0 b = b * Real.exp (-a / b) := by
    rw [integral_indicator measurableSet_Ioi, TauCeti.Probability.laplaceMeasure_eq_withDensity]
    have hset : ∫ z in Ioi a, 2 * (z - a) ∂volume.withDensity (TauCeti.Probability.laplacePDF 0 b) =
        ∫ z in Ioi a, TauCeti.Probability.laplacePDFReal 0 b z * (2 * (z - a)) := by
      rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi,
        ← TauCeti.Probability.laplaceMeasure_eq_withDensity,
        TauCeti.Probability.integral_laplaceMeasure_eq]
      refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
      by_cases hz : a < z
      · simp [Set.indicator_of_mem (Set.mem_Ioi.mpr hz), smul_eq_mul]
      · simp [Set.indicator_of_notMem (show z ∉ Ioi a from hz)]
    rw [hset]
    have hcongr : ∫ z in Ioi a, TauCeti.Probability.laplacePDFReal 0 b z * (2 * (z - a)) =
        ∫ z in Ioi a, (b⁻¹ * Real.exp (-a / b)) * ((z - a) * Real.exp (-(b⁻¹ * (z - a)))) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun z hz ↦ ?_
      have hz0 : 0 ≤ z := le_trans ha (Set.mem_Ioi.mp hz).le
      rw [TauCeti.Probability.laplacePDFReal_of_pos hb, sub_zero, abs_of_nonneg hz0]
      have hexp : Real.exp (-z / b) = Real.exp (-a / b) * Real.exp (-(b⁻¹ * (z - a))) := by
        rw [← Real.exp_add]
        congr 1
        field_simp [hb.ne']
        ring
      rw [hexp]
      field_simp [hb.ne']
    rw [hcongr, integral_const_mul]
    have hshift : ∫ z in Ioi a, (z - a) * Real.exp (-(b⁻¹ * (z - a))) =
        ∫ u in Ioi (0 : ℝ), u * Real.exp (-(b⁻¹ * u)) := by
      rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi,
        ← integral_add_right_eq_self _ a]
      refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
      dsimp only
      by_cases hu : 0 < u
      · rw [Set.indicator_of_mem (Set.mem_Ioi.mpr (by linarith : a < u + a)),
          Set.indicator_of_mem (Set.mem_Ioi.mpr hu), add_sub_cancel_right]
      · rw [Set.indicator_of_notMem (show u + a ∉ Ioi a by simp; linarith),
          Set.indicator_of_notMem (show u ∉ Ioi 0 from hu)]
    rw [hshift]
    have hgamma : ∫ u in Ioi (0 : ℝ), u * Real.exp (-(b⁻¹ * u)) = b ^ 2 := by
      let F : ℝ → ℝ := fun u ↦ -b * (u + b) * Real.exp (-(b⁻¹ * u))
      have hderiv (u : ℝ) : HasDerivAt F (u * Real.exp (-(b⁻¹ * u))) u := by
        have h1 : HasDerivAt (fun x : ℝ ↦ -b * (x + b)) (-b) u := by
          simpa using ((hasDerivAt_id u).add_const b).const_mul (-b)
        have h2 : HasDerivAt (fun x : ℝ ↦ Real.exp (-(b⁻¹ * x)))
            ((-b⁻¹) * Real.exp (-(b⁻¹ * u))) u := by
          have hl : HasDerivAt (fun x : ℝ ↦ -(b⁻¹ * x)) (-b⁻¹) u := by
            have h : HasDerivAt (fun x : ℝ ↦ -(b⁻¹ * x)) (-(b⁻¹ * 1)) u :=
              ((hasDerivAt_id' u).const_mul b⁻¹).neg
            rwa [mul_one] at h
          have he := (Real.hasDerivAt_exp (-(b⁻¹ * u))).comp u hl
          simpa only [Function.comp_def, mul_comm] using he
        convert h1.mul h2 using 1
        field_simp [hb.ne']
        ring
      have hlim : Tendsto F atTop (𝓝 0) := by
        have hrew : F = fun u ↦
            (-b) * ((b * (b⁻¹ * u) * Real.exp (-(b⁻¹ * u))) + b * Real.exp (-(b⁻¹ * u))) := by
          funext u
          simp only [F]
          field_simp [hb.ne']
        rw [hrew]
        have hscale : Tendsto (fun u : ℝ ↦ b⁻¹ * u) atTop atTop :=
          Tendsto.const_mul_atTop (inv_pos.mpr hb) tendsto_id
        have ht1 : Tendsto (fun u : ℝ ↦ (b⁻¹ * u) * Real.exp (-(b⁻¹ * u))) atTop (𝓝 0) := by
          have h := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp hscale
          simpa only [Function.comp_def, pow_one] using h
        have ht2 : Tendsto (fun u : ℝ ↦ Real.exp (-(b⁻¹ * u))) atTop (𝓝 0) :=
          Real.tendsto_exp_neg_atTop_nhds_zero.comp hscale
        have ht3 := ((ht1.const_mul b).add (ht2.const_mul b)).const_mul (-b)
        simpa [mul_assoc] using ht3
      have hF_cont : Continuous F := by unfold F; fun_prop
      have hint_u : IntegrableOn (fun u : ℝ ↦ u * Real.exp (-(b⁻¹ * u))) (Ioi 0) volume :=
        integrableOn_Ioi_deriv_of_nonneg hF_cont.continuousWithinAt
          (fun u _ ↦ hderiv u)
          (fun u hu ↦ mul_nonneg (le_of_lt hu) (Real.exp_pos _).le) hlim
      have hval := integral_Ioi_of_hasDerivAt_of_tendsto hF_cont.continuousWithinAt
        (fun u _ ↦ hderiv u) hint_u hlim
      rw [hval]
      simp [F, sq]
    rw [hgamma]
    field_simp [hb.ne']
  rw [integral_congr_ae (ae_of_all _ hdecomp), integral_add hint_az hint_tail, hpart1, hpart2]

/-- **Exact KL divergence between two same-scale 1D Laplace distributions** (`main.tex:1413`):
for `b > 0`, `(klDiv (laplaceMeasure μ_q b) (laplaceMeasure μ_p b)).toReal` equals
`|μ_p - μ_q| / b - 1 + exp(-|μ_p - μ_q| / b)`. -/
theorem klDiv_laplaceMeasure_eq (μ_q μ_p : ℝ) {b : ℝ} (hb : 0 < b) :
    (InformationTheory.klDiv (TauCeti.Probability.laplaceMeasure μ_q b)
        (TauCeti.Probability.laplaceMeasure μ_p b)).toReal =
      |μ_p - μ_q| / b - 1 + Real.exp (-|μ_p - μ_q| / b) := by
  have : IsProbabilityMeasure (TauCeti.Probability.laplaceMeasure μ_q b) :=
    TauCeti.Probability.isProbabilityMeasure_laplaceMeasure hb μ_q
  have : IsProbabilityMeasure (TauCeti.Probability.laplaceMeasure μ_p b) :=
    TauCeti.Probability.isProbabilityMeasure_laplaceMeasure hb μ_p
  have hpair := ae_rnDeriv_withDensity_div
    (TauCeti.Probability.measurable_laplacePDFReal μ_q b)
    (TauCeti.Probability.measurable_laplacePDFReal μ_p b)
    (TauCeti.Probability.laplacePDFReal_pos hb μ_q)
    (TauCeti.Probability.laplacePDFReal_pos hb μ_p)
    (TauCeti.Probability.integrable_laplacePDFReal μ_q)
    (TauCeti.Probability.integrable_laplacePDFReal μ_p)
  have hμ_eq : TauCeti.Probability.laplaceMeasure μ_q b =
      volume.withDensity (fun y ↦ ENNReal.ofReal (TauCeti.Probability.laplacePDFReal μ_q b y)) := by
    rw [TauCeti.Probability.laplaceMeasure_eq_withDensity]
    congr 1; funext y
    exact TauCeti.Probability.laplacePDF_eq_ofReal μ_q b y
  have hν_eq : TauCeti.Probability.laplaceMeasure μ_p b =
      volume.withDensity (fun y ↦ ENNReal.ofReal (TauCeti.Probability.laplacePDFReal μ_p b y)) := by
    rw [TauCeti.Probability.laplaceMeasure_eq_withDensity]
    congr 1; funext y
    exact TauCeti.Probability.laplacePDF_eq_ofReal μ_p b y
  rw [← hμ_eq, ← hν_eq] at hpair
  obtain ⟨hac, hrn⟩ := hpair
  rw [InformationTheory.toReal_klDiv_of_measure_eq hac (by simp)]
  have hllr : llr (TauCeti.Probability.laplaceMeasure μ_q b)
      (TauCeti.Probability.laplaceMeasure μ_p b) =ᵐ[TauCeti.Probability.laplaceMeasure μ_q b]
      fun y ↦ (|y - μ_p| - |y - μ_q|) / b := by
    filter_upwards [hrn] with y hy
    rw [llr, hy, laplacePDFReal_ratio_eq hb μ_q μ_p y,
      ENNReal.toReal_ofReal (Real.exp_pos _).le, Real.log_exp]
  rw [integral_congr_ae hllr, integral_div]
  have hint_q : Integrable (fun y : ℝ ↦ |y - μ_q|) (TauCeti.Probability.laplaceMeasure μ_q b) := by
    simpa only [pow_one] using
      TauCeti.Probability.integrable_pow_abs_sub_laplaceMeasure (b := b) μ_q 1
  have hint_p : Integrable (fun y : ℝ ↦ |y - μ_p|) (TauCeti.Probability.laplaceMeasure μ_q b) := by
    have hdom : Integrable (fun y : ℝ ↦ |y - μ_q| + |μ_q - μ_p|)
        (TauCeti.Probability.laplaceMeasure μ_q b) := hint_q.add (integrable_const _)
    refine Integrable.mono' hdom (by fun_prop) (ae_of_all _ fun y ↦ ?_)
    rw [Real.norm_eq_abs, abs_abs]
    have : y - μ_p = (y - μ_q) + (μ_q - μ_p) := by ring
    rw [this]
    exact abs_add_le _ _
  rw [integral_sub hint_p hint_q]
  have hq_val : ∫ y : ℝ, |y - μ_q| ∂TauCeti.Probability.laplaceMeasure μ_q b = b := by
    have h := TauCeti.Probability.integral_pow_abs_sub_laplaceMeasure hb μ_q 1
    simpa only [pow_one, Nat.factorial_one, Nat.cast_one, one_mul] using h
  have hp_val : ∫ y : ℝ, |y - μ_p| ∂TauCeti.Probability.laplaceMeasure μ_q b =
      |μ_p - μ_q| + b * Real.exp (-|μ_p - μ_q| / b) := by
    have hmap : (TauCeti.Probability.laplaceMeasure 0 b).map (fun x : ℝ ↦ x + μ_q) =
        TauCeti.Probability.laplaceMeasure μ_q b := by
      have h := TauCeti.Probability.laplaceMeasure_map_add_const 0 μ_q b
      simpa only [zero_add] using h
    rw [← hmap, integral_map (measurable_add_const μ_q).aemeasurable (by fun_prop)]
    have hrew : (fun z : ℝ ↦ |z + μ_q - μ_p|) = fun z ↦ |z - (μ_p - μ_q)| := by
      funext z; congr 1; ring
    rw [hrew]
    by_cases hsign : 0 ≤ μ_p - μ_q
    · rw [abs_of_nonneg hsign]
      exact integral_abs_sub_laplaceMeasure_zero hb hsign
    · push Not at hsign
      have hneg : 0 ≤ -(μ_p - μ_q) := by linarith
      rw [abs_of_neg hsign]
      -- Symmetry of `laplaceMeasure 0 b` under `z ↦ -z`.
      have hsymm : ∫ z : ℝ, |z - (μ_p - μ_q)| ∂TauCeti.Probability.laplaceMeasure 0 b =
          ∫ z : ℝ, |z - (-(μ_p - μ_q))| ∂TauCeti.Probability.laplaceMeasure 0 b := by
        rw [TauCeti.Probability.integral_laplaceMeasure_eq,
          TauCeti.Probability.integral_laplaceMeasure_eq]
        simp_rw [smul_eq_mul]
        have hrefl := integral_neg_eq_self
          (fun z : ℝ ↦ TauCeti.Probability.laplacePDFReal 0 b z * |z - (μ_p - μ_q)|) volume
        rw [← hrefl]
        refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
        dsimp only
        rw [TauCeti.Probability.laplacePDFReal_of_pos hb,
          TauCeti.Probability.laplacePDFReal_of_pos hb]
        simp only [sub_zero, abs_neg]
        congr 1
        rw [show -z - (μ_p - μ_q) = -(z - -(μ_p - μ_q)) by ring, abs_neg]
      rw [hsymm]
      exact integral_abs_sub_laplaceMeasure_zero hb hneg
  rw [hp_val, hq_val]
  field_simp [hb.ne']
  ring

/-- **Moment-matched Laplace KL identity** (`main.tex:1413`): for `σ > 0`, `b = σ / √2`, and
`δ = |μ_p - μ_q| / σ`,
`klDivBits (L(μ_q, σ / √2)) (L(μ_p, σ / √2)) * ln 2 = √2 δ - 1 + exp(-√2 δ)`. -/
theorem klDivBits_momentMatchedLaplace_mul_log_two (μ_q μ_p : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    let b : ℝ := momentMatchedLaplaceScale σ
    let δ : ℝ := |μ_p - μ_q| / σ
    klDivBits (TauCeti.Probability.laplaceMeasure μ_q b)
        (TauCeti.Probability.laplaceMeasure μ_p b) * Real.log 2 =
      Real.sqrt 2 * δ - 1 + Real.exp (-(Real.sqrt 2 * δ)) := by
  intro b δ
  have hb : 0 < b := momentMatchedLaplaceScale_pos hσ
  rw [klDivBits_mul_log_two, klDiv_laplaceMeasure_eq μ_q μ_p hb]
  have hrat : |μ_p - μ_q| / b = Real.sqrt 2 * δ := div_momentMatchedLaplaceScale |μ_p - μ_q| σ
  rw [hrat, show -|μ_p - μ_q| / b = -(|μ_p - μ_q| / b) by ring, hrat]

/-! ### Taylor Expansion and Factor-of-Two Bitrate Ratio (`eq:taylor_simple_lap_kl`) -/

private lemma exp_neg_taylor_bounds {u : ℝ} (hu : 0 ≤ u) :
    u ^ 2 / 2 - u ^ 3 / 6 ≤ u - 1 + Real.exp (-u) ∧
      u - 1 + Real.exp (-u) ≤ u ^ 2 / 2 := by
  -- Both inequalities follow from monotonicity of derivatives on `[0, ∞)`.
  have h1 (t : ℝ) (ht : 0 ≤ t) : 1 - t ≤ Real.exp (-t) := by
    linarith [Real.add_one_le_exp (-t)]
  have h2 : ∀ t ∈ Set.Ici (0 : ℝ), 0 ≤ t ^ 2 / 2 - (t - 1 + Real.exp (-t)) := by
    let g₁ : ℝ → ℝ := fun t ↦ t ^ 2 / 2 - (t - 1 + Real.exp (-t))
    have hmono : MonotoneOn g₁ (Set.Ici 0) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici 0) ?_ ?_ ?_
      · exact Continuous.continuousOn (by fun_prop)
      · exact Differentiable.differentiableOn (by fun_prop)
      · intro t ht
        have hd : HasDerivAt g₁ (t - 1 + Real.exp (-t)) t := by
          have h1d : HasDerivAt (fun x : ℝ ↦ x ^ 2 / 2) t t := by
            simpa using ((hasDerivAt_pow 2 t).div_const 2)
          have he : HasDerivAt (fun x : ℝ ↦ Real.exp (-x)) (-Real.exp (-t)) t := by
            have h := (Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_neg t)
            simpa only [Function.comp_def, mul_neg_one] using h
          have h2d : HasDerivAt (fun x : ℝ ↦ x - 1 + Real.exp (-x)) (1 - Real.exp (-t)) t := by
            have h : HasDerivAt (fun x : ℝ ↦ x - 1 + Real.exp (-x)) (1 + -Real.exp (-t)) t :=
              ((hasDerivAt_id' t).sub_const 1).add he
            rwa [← sub_eq_add_neg] at h
          convert h1d.sub h2d using 1
          ring
        rw [hd.deriv]
        have hpos : 0 ≤ t := (interior_subset ht)
        linarith [h1 t hpos]
    intro t ht
    have := hmono Set.self_mem_Ici ht ht
    simpa [g₁] using this
  have h3 : ∀ t ∈ Set.Ici (0 : ℝ),
      0 ≤ (t - 1 + Real.exp (-t)) - (t ^ 2 / 2 - t ^ 3 / 6) := by
    let g₂ : ℝ → ℝ := fun t ↦ (t - 1 + Real.exp (-t)) - (t ^ 2 / 2 - t ^ 3 / 6)
    have hmono : MonotoneOn g₂ (Set.Ici 0) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici 0) ?_ ?_ ?_
      · exact Continuous.continuousOn (by fun_prop)
      · exact Differentiable.differentiableOn (by fun_prop)
      · intro t ht
        have hd : HasDerivAt g₂ (t ^ 2 / 2 - (t - 1 + Real.exp (-t))) t := by
          have he : HasDerivAt (fun x : ℝ ↦ Real.exp (-x)) (-Real.exp (-t)) t := by
            have h := (Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_neg t)
            simpa only [Function.comp_def, mul_neg_one] using h
          have h1d : HasDerivAt (fun x : ℝ ↦ x - 1 + Real.exp (-x)) (1 - Real.exp (-t)) t := by
            have h : HasDerivAt (fun x : ℝ ↦ x - 1 + Real.exp (-x)) (1 + -Real.exp (-t)) t :=
              ((hasDerivAt_id' t).sub_const 1).add he
            rwa [← sub_eq_add_neg] at h
          have h2d : HasDerivAt (fun x : ℝ ↦ x ^ 2 / 2 - x ^ 3 / 6) (t - t ^ 2 / 2) t := by
            have ha : HasDerivAt (fun x : ℝ ↦ x ^ 2 / 2) t t := by
              simpa using ((hasDerivAt_pow 2 t).div_const 2)
            have hb : HasDerivAt (fun x : ℝ ↦ x ^ 3 / 6) (t ^ 2 / 2) t := by
              have := (hasDerivAt_pow 3 t).div_const 6
              convert this using 1; ring
            exact ha.sub hb
          convert h1d.sub h2d using 1
          ring
        rw [hd.deriv]
        exact h2 t (interior_subset ht)
    intro t ht
    have := hmono Set.self_mem_Ici ht ht
    simpa [g₂] using this
  exact ⟨by linarith [h3 u hu], by linarith [h2 u hu]⟩

/-- **Sharp Taylor bounds on the moment-matched Laplace KL** (`eq:taylor_simple_lap_kl`,
`main.tex:1414-1416`): for all `δ ≥ 0`,
`δ² - (√2 / 3) δ³ ≤ √2 δ - 1 + exp(-√2 δ) ≤ δ²`. -/
theorem laplace_kl_taylor_bounds {δ : ℝ} (hδ : 0 ≤ δ) :
    δ ^ 2 - (Real.sqrt 2 / 3) * δ ^ 3 ≤
        Real.sqrt 2 * δ - 1 + Real.exp (-(Real.sqrt 2 * δ)) ∧
      Real.sqrt 2 * δ - 1 + Real.exp (-(Real.sqrt 2 * δ)) ≤ δ ^ 2 := by
  have hu : 0 ≤ Real.sqrt 2 * δ := by positivity
  have ⟨hl, hr⟩ := exp_neg_taylor_bounds hu
  have hsq : (Real.sqrt 2 * δ) ^ 2 / 2 = δ ^ 2 := by
    rw [mul_pow, Real.sq_sqrt zero_le_two]; ring
  have hcube : (Real.sqrt 2 * δ) ^ 3 / 6 = (Real.sqrt 2 / 3) * δ ^ 3 := by
    have : Real.sqrt 2 ^ 3 = 2 * Real.sqrt 2 := by
      rw [pow_succ, Real.sq_sqrt zero_le_two]
    rw [mul_pow, this]; ring
  rw [hsq, hcube] at hl
  rw [hsq] at hr
  exact ⟨hl, hr⟩

/-- **Global factor-of-2 upper bound**: for any means `μ_q, μ_p` and `σ > 0`, the moment-matched
Laplace KL is always at most twice the Gaussian KL (`main.tex:1412-1417`). -/
theorem klDivBits_momentMatchedLaplace_le_two_mul_gaussian (μ_q μ_p : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    let v : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩
    let b : ℝ := momentMatchedLaplaceScale σ
    klDivBits (TauCeti.Probability.laplaceMeasure μ_q b)
        (TauCeti.Probability.laplaceMeasure μ_p b) ≤
      2 * klDivBits (gaussianReal μ_q v) (gaussianReal μ_p v) := by
  intro v b
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  rw [← mul_le_mul_iff_left₀ hlog2, mul_assoc,
    klDivBits_momentMatchedLaplace_mul_log_two μ_q μ_p hσ,
    klDivBits_gaussianReal_mul_log_two μ_q μ_p hσ]
  have hδ : 0 ≤ |μ_p - μ_q| / σ := div_nonneg (abs_nonneg _) hσ.le
  have hup := (laplace_kl_taylor_bounds hδ).2
  linarith

/-- **Big-O Taylor expansion around `δ = 0⁺`** (`eq:taylor_simple_lap_kl`, `main.tex:1414-1416`):
`(√2 δ - 1 + exp(-√2 δ)) - δ² = O(δ³)` as `δ → 0⁺`. -/
theorem laplace_kl_isBigO_cube :
    (fun δ : ℝ ↦ (Real.sqrt 2 * δ - 1 + Real.exp (-(Real.sqrt 2 * δ))) - δ ^ 2)
      =O[𝓝[≥] 0] (fun δ : ℝ ↦ δ ^ 3) := by
  refine IsBigO.of_bound (Real.sqrt 2 / 3) ?_
  filter_upwards [self_mem_nhdsWithin] with δ hδ
  have hδ0 : 0 ≤ δ := hδ
  have ⟨hl, hr⟩ := laplace_kl_taylor_bounds hδ0
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hδ0 3),
    abs_of_nonpos (by linarith)]
  linarith

/-- **Exact factor-of-two asymptotic bitrate ratio** (`main.tex:1417`): as the standardized mean
deviation `δ → 0⁺`, the ratio of moment-matched Laplace KL to Gaussian KL converges to `2`. -/
theorem tendsto_momentMatchedLaplace_div_gaussian_kl :
    Tendsto
      (fun δ : ℝ ↦ (Real.sqrt 2 * δ - 1 + Real.exp (-(Real.sqrt 2 * δ))) / (δ ^ 2 / 2))
      (𝓝[>] 0) (𝓝 2) := by
  have hlow : ∀ᶠ δ : ℝ in 𝓝[>] 0,
      2 - (2 * Real.sqrt 2 / 3) * δ ≤
        (Real.sqrt 2 * δ - 1 + Real.exp (-(Real.sqrt 2 * δ))) / (δ ^ 2 / 2) := by
    filter_upwards [self_mem_nhdsWithin] with δ hδ
    have hδ0 : 0 < δ := hδ
    have ⟨hl, _⟩ := laplace_kl_taylor_bounds hδ0.le
    rw [le_div_iff₀ (by positivity)]
    nlinarith [sq_pos_of_pos hδ0]
  have hhigh : ∀ᶠ δ : ℝ in 𝓝[>] 0,
      (Real.sqrt 2 * δ - 1 + Real.exp (-(Real.sqrt 2 * δ))) / (δ ^ 2 / 2) ≤ 2 := by
    filter_upwards [self_mem_nhdsWithin] with δ hδ
    have hδ0 : 0 < δ := hδ
    have ⟨_, hr⟩ := laplace_kl_taylor_bounds hδ0.le
    rw [div_le_iff₀ (by positivity)]
    linarith
  have htend_low : Tendsto (fun δ : ℝ ↦ 2 - (2 * Real.sqrt 2 / 3) * δ) (𝓝[>] 0) (𝓝 2) := by
    have h0 : Tendsto (fun δ : ℝ ↦ δ) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    have h := (tendsto_const_nhds (f := 𝓝[>] (0 : ℝ)) (x := (2 : ℝ))).sub
      ((tendsto_const_nhds (f := 𝓝[>] (0 : ℝ)) (x := 2 * Real.sqrt 2 / 3)).mul h0)
    simpa using h
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' htend_low tendsto_const_nhds hlow hhigh

/-! ### Dimensionwise Factorized Chain Rule (`main.tex:1401`) -/

/-- **Chain rule for factorized `d`-dimensional product measures** (`main.tex:1401`):
`klDiv (⨂ i, q i) (⨂ i, p i) = ∑ i, klDiv (q i) (p i)`. -/
theorem klDiv_pi_eq_sum {d : ℕ} {𝓜 : Fin d → Type*} [∀ i, MeasurableSpace (𝓜 i)]
    (q p : ∀ i : Fin d, Measure (𝓜 i))
    [∀ i, IsProbabilityMeasure (q i)] [∀ i, IsProbabilityMeasure (p i)] :
    InformationTheory.klDiv (Measure.pi q) (Measure.pi p) =
      ∑ i : Fin d, InformationTheory.klDiv (q i) (p i) := by
  induction d with
  | zero =>
    have heq : Measure.pi q = Measure.pi p := Measure.pi_eq fun s _ ↦ by simp
    simp [heq]
  | succ k ih =>
    let e := MeasurableEquiv.piFinSuccAbove 𝓜 0
    have hq_map : ((q 0).prod (Measure.pi fun i : Fin k ↦ q (Fin.succAbove 0 i))).map e.symm =
        Measure.pi q :=
      (MeasureTheory.measurePreserving_piFinSuccAbove q 0).symm.map_eq
    have hp_map : ((p 0).prod (Measure.pi fun i : Fin k ↦ p (Fin.succAbove 0 i))).map e.symm =
        Measure.pi p :=
      (MeasureTheory.measurePreserving_piFinSuccAbove p 0).symm.map_eq
    rw [← hq_map, ← hp_map]
    have hkl_equiv :
        InformationTheory.klDiv
            (((q 0).prod (Measure.pi fun i : Fin k ↦ q (Fin.succAbove 0 i))).map e.symm)
            (((p 0).prod (Measure.pi fun i : Fin k ↦ p (Fin.succAbove 0 i))).map e.symm) =
          InformationTheory.klDiv
            ((q 0).prod (Measure.pi fun i : Fin k ↦ q (Fin.succAbove 0 i)))
            ((p 0).prod (Measure.pi fun i : Fin k ↦ p (Fin.succAbove 0 i))) := by
      refine le_antisymm (InformationTheory.klDiv_map_le _ _ e.symm.measurable) ?_
      have hback := InformationTheory.klDiv_map_le
        (((q 0).prod (Measure.pi fun i : Fin k ↦ q (Fin.succAbove 0 i))).map e.symm)
        (((p 0).prod (Measure.pi fun i : Fin k ↦ p (Fin.succAbove 0 i))).map e.symm)
        e.measurable
      rw [Measure.map_map e.measurable e.symm.measurable,
        Measure.map_map e.measurable e.symm.measurable,
        e.self_comp_symm, Measure.map_id, Measure.map_id] at hback
      exact hback
    rw [hkl_equiv, TauCeti.klDiv_prod_prod,
      ih (fun i ↦ q (Fin.succAbove 0 i)) (fun i ↦ p (Fin.succAbove 0 i)),
      Fin.sum_univ_succAbove _ 0]

end Papers.arxiv_2607_03392
