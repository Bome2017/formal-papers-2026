module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhexiao Lin, Peter J. Bickel, Peng Ding,
   "Introducing the b-value: combining unbiased and biased estimators from a sensitivity
   analysis perspective", arXiv:2602.16310 (v1), https://arxiv.org/abs/2602.16310v1. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_16310.UnivariateCI
public import Mathlib.Analysis.Calculus.Deriv.Basic
import all Papers.arxiv_2602_16310.Defs
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Order.IntermediateValue

/-!
# One-Sided Confidence Bounds for Precision-Weighted, Pretest, and Soft-Thresholding Estimators

Exact finite-sample one-sided coverage probabilities, critical-value characterizations,
monotonicity, and shortest-length lower confidence bounds $[\hat\tau - c, \infty)$ (equivalently
$\hat\tau - \tau \in (-\infty, c]$).

## Main declarations

- `oneSidePWHalfLength`, `oneSidePWCI`, `measureReal_pwEstimator_le`, `thm_oneside_PW`:
  precision-weighted one-sided critical value and shortest lower confidence bound.
- `oneSidePTCoverageProb`, `measureReal_ptEstimator_le`, `oneSidePTHalfLength`, `oneSidePTCI`,
  `thm_oneside_PT`: repaired one-sided pretest coverage and $[-b, b]$-minimization characterization.
- `hasDerivAt_oneSidePTCoverageProb_t_zero`, `exists_deriv_oneSidePTCoverageProb_zero_pos`,
  `oneSidePT_nonneg_min_counterexample`, `oneSidePT_nonneg_min_counterexample_concrete`:
  counterexamples showing $[0, b]$ minimization violates validity at negative $\Delta$.
- `oneSideSTCoverageProb`, `measureReal_stEstimator_le`, `strictAnti_oneSideSTCoverageProb_right`,
  `oneSideSTHalfLength`, `oneSideSTCI`, `thm_oneside_ST`: one-sided soft-thresholding monotonicity
  and shortest lower confidence bound.

## Source correspondence

Corresponds to Appendix `sec:one_sided` (`thm:oneside_PW`, `thm:oneside_PT`, `thm:oneside_ST`,
`Combine.tex:1198-1238`) and proofs (`Combine.tex:2471-2588`) of `arXiv:2602.16310v1`.

## Formalization Notes

In `arXiv:2602.16310v1`, Theorem `thm:oneside_PT` minimizes over `0 ≤ t ≤ b` rather than over
`-b ≤ t ≤ b`. Because `t ↦ oneSidePTCoverageProb γ α L t` is not even in `t` and has strictly
positive derivative at `t = 0` for large `L`, its minimum over `[-b, b]` can lie at negative `t`
strictly below its minimum over `[0, b]`. This module formalizes both the repaired theorem over
`[-b, b]` (`thm_oneside_PT`) and the counterexample (`hasDerivAt_oneSidePTCoverageProb_t_zero`,
`exists_deriv_oneSidePTCoverageProb_zero_pos`, `oneSidePT_nonneg_min_counterexample`,
`oneSidePT_nonneg_min_counterexample_concrete`).
-/

public section

namespace Papers.arxiv_2602_16310

open MeasureTheory ProbabilityTheory Real Set Filter Topology
open scoped ENNReal NNReal

/-! ### Auxiliary Gaussian, Calculus, and One-Sided Three-Term Coverage Lemmas -/

private lemma rpow_neg_half_eq_inv_sqrt {x : ℝ} (hx : 0 ≤ x) : x ^ (-(1 : ℝ) / 2) = (√x)⁻¹ := by
  rw [neg_div, Real.rpow_neg hx, Real.sqrt_eq_rpow]

private lemma mul_rpow_neg_half_le {σ₀ σ₁ x y : ℝ} (h₀ : 0 < σ₀) (h₁ : 0 < σ₁) (hxy : x ≤ y) :
    x * (1 + varianceRatio σ₀ σ₁) ^ (-(1 : ℝ) / 2) * σ₀ ≤
      y * (1 + varianceRatio σ₀ σ₁) ^ (-(1 : ℝ) / 2) * σ₀ := by
  have hγ := varianceRatio_pos h₀ h₁
  simpa [mul_assoc] using mul_le_mul_of_nonneg_right hxy
    (show 0 ≤ (1 + varianceRatio σ₀ σ₁) ^ (-(1 : ℝ) / 2) * σ₀ by positivity)

private lemma le_mul_rpow_iff {σ₀ σ₁ x L : ℝ} (h₀ : 0 < σ₀) (h₁ : 0 < σ₁) :
    x ≤ L * (1 + varianceRatio σ₀ σ₁) ^ (-(1 : ℝ) / 2) * σ₀ ↔
      √(1 + varianceRatio σ₀ σ₁) / σ₀ * x ≤ L := by
  set γ := varianceRatio σ₀ σ₁; have hγ := varianceRatio_pos h₀ h₁
  have h1γ : 0 < √(1 + γ) := Real.sqrt_pos.mpr (by linarith)
  rw [rpow_neg_half_eq_inv_sqrt (by linarith), ← div_eq_mul_inv]
  exact ⟨fun hx ↦ (mul_le_mul_of_nonneg_left hx (by positivity)).trans_eq (by field_simp),
    fun hx ↦ (mul_le_mul_of_nonneg_left hx (show 0 ≤ σ₀ / √(1 + γ) by positivity)).trans_eq
      (by ring) |>.trans_eq' (by field_simp)⟩

private lemma measureReal_Iic_gaussianReal_one (μ L : ℝ) :
    (gaussianReal μ 1).real (Iic L) = stdNormalCdf (L - μ) := by
  rw [← cdf_eq_real, TauCeti.Probability.cdf_gaussianReal_eq_cdf_zero_one μ one_ne_zero L,
    stdNormalCdf_def]; simp

private lemma abs_stdNormalCdf_le_one (x : ℝ) : |stdNormalCdf x| ≤ 1 :=
  abs_le.mpr ⟨by linarith [stdNormalCdf_pos x], (stdNormalCdf_lt_one x).le⟩

private lemma integrable_stdNormalCdf_mul_pdf {h : ℝ → ℝ} (hh : Measurable h) (L : ℝ) :
    Integrable (fun u ↦ stdNormalCdf (L - h u) * stdNormalPdf u) :=
  integrable_stdNormalPdf.mono' (((continuous_stdNormalCdf.measurable.comp
      (measurable_const.sub hh)).mul continuous_stdNormalPdf.measurable).aestronglyMeasurable)
    (ae_of_all _ fun u ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (stdNormalPdf_pos u)]
      simpa using mul_le_mul_of_nonneg_right (abs_stdNormalCdf_le_one _) (stdNormalPdf_pos u).le)

private lemma integral_split_three_oneSide {g : ℝ → ℝ} (hg : Integrable g) {a b : ℝ}
    (hab : a ≤ b) :
    ∫ u, g u = (∫ u in Icc a b, g u) + (∫ u in Iic a, g u) + (∫ u in Ici b, g u) := by
  have hun : (Icc a b ∪ Iio a) ∪ Ioi b = univ := by
    ext u; simp only [mem_union, mem_Icc, mem_Iio, mem_Ioi, mem_univ, iff_true]
    by_cases h1 : u < a <;> by_cases h2 : b < u <;> simp_all
  have hd1 : Disjoint (Icc a b) (Iio a) :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ by linarith [h1.1, mem_Iio.mp h2]
  have hd2 : Disjoint (Icc a b ∪ Iio a) (Ioi b) := Set.disjoint_left.mpr fun _ h1 h2 ↦ by
    rcases h1 with h1 | h1
    · linarith [h1.2, mem_Ioi.mp h2]
    · linarith [mem_Iio.mp h1, mem_Ioi.mp h2]
  rw [integral_Iic_eq_integral_Iio, integral_Ici_eq_integral_Ioi, ← setIntegral_univ, ← hun,
    setIntegral_union hd2 measurableSet_Ioi hg.integrableOn hg.integrableOn,
    setIntegral_union hd1 measurableSet_Iio hg.integrableOn hg.integrableOn]

private lemma setIntegral_tails_le_integral {g : ℝ → ℝ} (hg : Integrable g)
    (hgn : ∀ u, 0 ≤ g u) {a b : ℝ} (hab : a ≤ b) :
    (∫ u in Iic a, g u) + (∫ u in Ici b, g u) ≤ ∫ u, g u := by
  rw [integral_Iic_eq_integral_Iio, integral_Ici_eq_integral_Ioi, ← setIntegral_union
    (Set.disjoint_left.mpr fun _ h1 h2 ↦ by linarith [mem_Iio.mp h1, mem_Ioi.mp h2])
    measurableSet_Ioi hg.integrableOn hg.integrableOn]
  exact setIntegral_le_integral hg (ae_of_all _ hgn)

private lemma foldedNormalProb_add_tails_closed_eq_one {c : ℝ} (hc : 0 ≤ c) (m : ℝ) :
    foldedNormalProb c m + (∫ u in Iic (-c - m), stdNormalPdf u) +
      (∫ u in Ici (c - m), stdNormalPdf u) = 1 := by
  rw [show foldedNormalProb c m = ∫ u in Icc (-c - m) (c - m), stdNormalPdf u by
      rw [integral_Icc_stdNormalPdf (by linarith), foldedNormalProb_def],
    ← integral_split_three_oneSide integrable_stdNormalPdf (by linarith), integral_stdNormalPdf]

private lemma measureReal_add_le_prod_gaussian {f : ℝ → ℝ} (hf : Measurable f) (L : ℝ) :
    ((gaussianReal 0 1).prod (gaussianReal 0 1)).real {z : ℝ × ℝ | z.1 + f z.2 ≤ L} =
      ∫ u, stdNormalCdf (L - f u) * stdNormalPdf u := by
  set ν : Measure ℝ := gaussianReal 0 1; set S : Set (ℝ × ℝ) := {z : ℝ × ℝ | z.1 + f z.2 ≤ L}
  have hS : MeasurableSet S :=
    measurableSet_le (measurable_fst.add (hf.comp measurable_snd)) measurable_const
  have hsec : ∀ u : ℝ, ν ((fun x ↦ (x, u)) ⁻¹' S) = ENNReal.ofReal (stdNormalCdf (L - f u)) := by
    intro u
    have hreal : ν.real ((fun x ↦ (x, u)) ⁻¹' S) = stdNormalCdf (L - f u) := by
      rw [show (fun x ↦ (x, u)) ⁻¹' S = (fun x ↦ x + f u) ⁻¹' Iic L from rfl,
        ← map_measureReal_apply (by fun_prop) measurableSet_Iic,
        show ν.map (fun x ↦ x + f u) = gaussianReal (f u) 1 by
          simpa [ν] using gaussianReal_map_add_const (μ := 0) (v := 1) (f u),
        measureReal_Iic_gaussianReal_one (f u) L]
    rw [← hreal, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top ν _)]
  have hint : Integrable (fun u ↦ stdNormalCdf (L - f u)) ν := Integrable.of_bound
    (continuous_stdNormalCdf.measurable.comp (measurable_const.sub hf)).aestronglyMeasurable 1
    (ae_of_all _ fun u ↦ by simpa [Real.norm_eq_abs] using abs_stdNormalCdf_le_one (L - f u))
  rw [measureReal_def, Measure.prod_apply_symm hS, lintegral_congr hsec,
    ← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun u ↦ (stdNormalCdf_pos _).le),
    ENNReal.toReal_ofReal (integral_nonneg fun u ↦ (stdNormalCdf_pos _).le),
    integral_gaussianReal_eq_integral_smul one_ne_zero]
  exact integral_congr_ae (ae_of_all _ fun u ↦ by simp [smul_eq_mul, mul_comm, stdNormalPdf_def])

private lemma continuous_setIntegral_Iio_stdNormalCdf {h b : ℝ → ℝ}
    (hh : Continuous h) (hb : Continuous b) :
    Continuous (fun p : ℝ × ℝ ↦ ∫ u in Iio (b p.2), stdNormalCdf (p.1 - h u) * stdNormalPdf u) := by
  rw [show (fun p : ℝ × ℝ ↦ ∫ u in Iio (b p.2), stdNormalCdf (p.1 - h u) * stdNormalPdf u) =
      fun p ↦ ∫ u, (Iio (b p.2)).indicator (fun u ↦ stdNormalCdf (p.1 - h u) * stdNormalPdf u) u
      from funext fun p ↦ (integral_indicator measurableSet_Iio).symm, continuous_iff_continuousAt]
  intro p₀
  refine continuousAt_of_dominated (bound := stdNormalPdf)
    (Eventually.of_forall fun p ↦ (((continuous_stdNormalCdf.comp
      (continuous_const.sub hh)).mul continuous_stdNormalPdf).measurable.indicator
      measurableSet_Iio).aestronglyMeasurable)
    (Eventually.of_forall fun p ↦ ae_of_all _ fun u ↦ by
      by_cases hu : u ∈ Iio (b p.2)
      · rw [indicator_of_mem hu, Real.norm_eq_abs, abs_mul, abs_of_pos (stdNormalPdf_pos u)]
        simpa using mul_le_mul_of_nonneg_right (abs_stdNormalCdf_le_one _) (stdNormalPdf_pos u).le
      · rw [indicator_of_notMem hu, norm_zero]; exact (stdNormalPdf_pos u).le)
    integrable_stdNormalPdf ?_
  have hne : ∀ᵐ u : ℝ ∂volume, u ≠ b p₀.2 := by
    rw [ae_iff, show {u : ℝ | ¬ u ≠ b p₀.2} = {b p₀.2} by ext u; simp, Real.volume_singleton]
  filter_upwards [hne] with u hu
  rcases lt_or_gt_of_ne hu with hlt | hgt
  · refine (Continuous.continuousAt (f := fun p : ℝ × ℝ ↦ stdNormalCdf (p.1 - h u) * stdNormalPdf u)
        ((continuous_stdNormalCdf.comp (continuous_fst.sub continuous_const)).mul
          continuous_const)).congr ?_
    filter_upwards [(isOpen_lt continuous_const (hb.comp continuous_snd)).mem_nhds hlt] with p hp
    exact (indicator_of_mem (show u ∈ Iio (b p.2) from hp)
      (fun u ↦ stdNormalCdf (p.1 - h u) * stdNormalPdf u)).symm
  · refine (continuousAt_const : ContinuousAt (fun _ : ℝ × ℝ ↦ (0 : ℝ)) p₀).congr ?_
    filter_upwards [(isOpen_lt (hb.comp continuous_snd) continuous_const).mem_nhds hgt] with p hp
    exact (indicator_of_notMem (not_lt.mpr (show b p.2 < u from hp).le)
      (fun u ↦ stdNormalCdf (p.1 - h u) * stdNormalPdf u)).symm

private lemma continuous_setIntegral_Ioi_stdNormalCdf {h b : ℝ → ℝ}
    (hh : Continuous h) (hb : Continuous b) :
    Continuous (fun p : ℝ × ℝ ↦ ∫ u in Ioi (b p.2), stdNormalCdf (p.1 - h u) * stdNormalPdf u) := by
  rw [show (fun p : ℝ × ℝ ↦ ∫ u in Ioi (b p.2), stdNormalCdf (p.1 - h u) * stdNormalPdf u) =
      fun p ↦ ∫ u in Iio (-b p.2), stdNormalCdf (p.1 - h (-u)) * stdNormalPdf u from
    funext fun p ↦ by
      rw [show ∫ u in Ioi (b p.2), stdNormalCdf (p.1 - h u) * stdNormalPdf u =
        ∫ u in Iio (-b p.2), stdNormalCdf (p.1 - h (-u)) * stdNormalPdf (-u) by
          simpa [integral_Iic_eq_integral_Iio] using integral_comp_neg_Ioi
            (f := fun u ↦ stdNormalCdf (p.1 - h (-u)) * stdNormalPdf (-u)) (b p.2)]
      exact setIntegral_congr_fun measurableSet_Iio fun u _ ↦ by rw [stdNormalPdf_neg]]
  exact continuous_setIntegral_Iio_stdNormalCdf (hh.comp continuous_neg) hb.neg

private lemma tendsto_setIntegral_stdNormalCdf_mul_pdf {l : Filter ℝ} [l.IsCountablyGenerated]
    {k : ℝ} (hl : Tendsto stdNormalCdf l (𝓝 k))
    (hshift : ∀ d : ℝ, Tendsto (fun L : ℝ ↦ L - d) l l)
    (s : Set ℝ) {h : ℝ → ℝ} (hh : Continuous h) :
    Tendsto (fun L ↦ ∫ u in s, stdNormalCdf (L - h u) * stdNormalPdf u)
      l (𝓝 (∫ u in s, k * stdNormalPdf u)) :=
  tendsto_integral_filter_of_dominated_convergence stdNormalPdf
    (Eventually.of_forall fun L ↦
      (integrable_stdNormalCdf_mul_pdf hh.measurable L).aestronglyMeasurable.restrict)
    (Eventually.of_forall fun L ↦ ae_of_all _ fun u ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (stdNormalPdf_pos u)]
      simpa using mul_le_mul_of_nonneg_right (abs_stdNormalCdf_le_one _) (stdNormalPdf_pos u).le)
    integrable_stdNormalPdf.integrableOn
    (ae_of_all _ fun u ↦ (hl.comp (hshift (h u))).mul_const (stdNormalPdf u))

private noncomputable def oneSideThreeTermCov (c a b : ℝ) (h₁ h₂ : ℝ → ℝ) (L t : ℝ) : ℝ :=
  foldedNormalProb c (a * t) * stdNormalCdf (L - b * t) +
    (∫ u in Iic (-c - a * t), stdNormalCdf (L - h₁ u) * stdNormalPdf u) +
    (∫ u in Ici (c - a * t), stdNormalCdf (L - h₂ u) * stdNormalPdf u)

private lemma oneSideThreeTermCov_pos {c a b : ℝ} {h₁ h₂ : ℝ → ℝ}
    (hc : 0 < c) (L t : ℝ) : 0 < oneSideThreeTermCov c a b h₁ h₂ L t := by
  unfold oneSideThreeTermCov
  have h1 := mul_pos (by simpa using strictMono_foldedNormalProb_left (a * t) hc)
    (stdNormalCdf_pos (L - b * t))
  have hnn : ∀ (s : Set ℝ) (h : ℝ → ℝ), MeasurableSet s →
      0 ≤ ∫ u in s, stdNormalCdf (L - h u) * stdNormalPdf u := fun s h hs ↦
    setIntegral_nonneg hs fun u _ ↦ mul_nonneg (stdNormalCdf_pos _).le (stdNormalPdf_pos u).le
  linarith [hnn (Iic (-c - a * t)) h₁ measurableSet_Iic,
    hnn (Ici (c - a * t)) h₂ measurableSet_Ici]

private lemma oneSideThreeTermCov_lt_one {c a b : ℝ} {h₁ h₂ : ℝ → ℝ}
    (hc : 0 < c) (hh₁ : Continuous h₁) (hh₂ : Continuous h₂) (L t : ℝ) :
    oneSideThreeTermCov c a b h₁ h₂ L t < 1 := by
  unfold oneSideThreeTermCov
  have h1 : foldedNormalProb c (a * t) * stdNormalCdf (L - b * t) <
      foldedNormalProb c (a * t) := by
    simpa using mul_lt_mul_of_pos_left (stdNormalCdf_lt_one (L - b * t))
      (by simpa using strictMono_foldedNormalProb_left (a * t) hc)
  have hbd : ∀ (s : Set ℝ) (h : ℝ → ℝ), MeasurableSet s → Continuous h →
      ∫ u in s, stdNormalCdf (L - h u) * stdNormalPdf u ≤ ∫ u in s, stdNormalPdf u :=
    fun s h hs hh ↦ setIntegral_mono_on
      (integrable_stdNormalCdf_mul_pdf hh.measurable L).integrableOn
      integrable_stdNormalPdf.integrableOn hs fun u _ ↦ by
        simpa using mul_le_mul_of_nonneg_right (stdNormalCdf_lt_one _).le (stdNormalPdf_pos u).le
  linarith [foldedNormalProb_add_tails_closed_eq_one hc.le (a * t),
    hbd (Iic (-c - a * t)) h₁ measurableSet_Iic hh₁,
    hbd (Ici (c - a * t)) h₂ measurableSet_Ici hh₂]

private lemma continuous_oneSideThreeTermCov (c a b : ℝ) {h₁ h₂ : ℝ → ℝ}
    (hh₁ : Continuous h₁) (hh₂ : Continuous h₂) :
    Continuous (fun p : ℝ × ℝ ↦ oneSideThreeTermCov c a b h₁ h₂ p.1 p.2) := by
  rw [show (fun p : ℝ × ℝ ↦ oneSideThreeTermCov c a b h₁ h₂ p.1 p.2) = fun p ↦
      foldedNormalProb c (a * p.2) * stdNormalCdf (p.1 - b * p.2) +
        (∫ u in Iio (-c - a * p.2), stdNormalCdf (p.1 - h₁ u) * stdNormalPdf u) +
        (∫ u in Ioi (c - a * p.2), stdNormalCdf (p.1 - h₂ u) * stdNormalPdf u) from
    funext fun p ↦ by
      simp only [oneSideThreeTermCov, integral_Iic_eq_integral_Iio, integral_Ici_eq_integral_Ioi]]
  exact (((continuous_foldedNormalProb.comp
      (continuous_const.prodMk (continuous_const.mul continuous_snd))).mul
    (continuous_stdNormalCdf.comp (continuous_fst.sub (continuous_const.mul continuous_snd)))).add
    (continuous_setIntegral_Iio_stdNormalCdf hh₁ (b := fun r ↦ -c - a * r) (by fun_prop))).add
    (continuous_setIntegral_Ioi_stdNormalCdf hh₂ (b := fun r ↦ c - a * r) (by fun_prop))

private lemma strictMono_oneSideThreeTermCov_left {c a b : ℝ} {h₁ h₂ : ℝ → ℝ}
    (hc : 0 < c) (hh₁ : Continuous h₁) (hh₂ : Continuous h₂) (t : ℝ) :
    StrictMono (fun L ↦ oneSideThreeTermCov c a b h₁ h₂ L t) := by
  intro L₁ L₂ hlt; unfold oneSideThreeTermCov
  have h1 := mul_lt_mul_of_pos_left
    (strictMono_stdNormalCdf (by linarith : L₁ - b * t < L₂ - b * t))
    (by simpa using strictMono_foldedNormalProb_left (a * t) hc)
  have hmono : ∀ (s : Set ℝ) (h : ℝ → ℝ), MeasurableSet s → Continuous h →
      ∫ u in s, stdNormalCdf (L₁ - h u) * stdNormalPdf u ≤
        ∫ u in s, stdNormalCdf (L₂ - h u) * stdNormalPdf u := fun s h hs hh ↦
    setIntegral_mono_on (integrable_stdNormalCdf_mul_pdf hh.measurable L₁).integrableOn
      (integrable_stdNormalCdf_mul_pdf hh.measurable L₂).integrableOn hs fun u _ ↦
        mul_le_mul_of_nonneg_right
          (strictMono_stdNormalCdf.monotone (by linarith)) (stdNormalPdf_pos u).le
  linarith [hmono (Iic (-c - a * t)) h₁ measurableSet_Iic hh₁,
    hmono (Ici (c - a * t)) h₂ measurableSet_Ici hh₂]

private lemma tendsto_oneSideThreeTermCov_left_atBot {c a b : ℝ} {h₁ h₂ : ℝ → ℝ}
    (hh₁ : Continuous h₁) (hh₂ : Continuous h₂) (t : ℝ) :
    Tendsto (fun L ↦ oneSideThreeTermCov c a b h₁ h₂ L t) atBot (𝓝 0) := by
  unfold oneSideThreeTermCov
  have hs : ∀ d : ℝ, Tendsto (fun L : ℝ ↦ L - d) atBot atBot := fun d ↦ by
    simpa [sub_eq_add_neg] using tendsto_atBot_add_const_right (α := ℝ) atBot (-d) tendsto_id
  simpa using ((show Tendsto (fun L ↦ foldedNormalProb c (a * t) * stdNormalCdf (L - b * t))
      atBot (𝓝 0) by
      simpa using tendsto_const_nhds.mul (tendsto_stdNormalCdf_atBot.comp (hs (b * t)))).add
    (tendsto_setIntegral_stdNormalCdf_mul_pdf tendsto_stdNormalCdf_atBot hs _ hh₁)).add
    (tendsto_setIntegral_stdNormalCdf_mul_pdf tendsto_stdNormalCdf_atBot hs _ hh₂)

private lemma tendsto_oneSideThreeTermCov_left_atTop {c a b : ℝ} {h₁ h₂ : ℝ → ℝ}
    (hc : 0 < c) (hh₁ : Continuous h₁) (hh₂ : Continuous h₂) (t : ℝ) :
    Tendsto (fun L ↦ oneSideThreeTermCov c a b h₁ h₂ L t) atTop (𝓝 1) := by
  unfold oneSideThreeTermCov
  have hs : ∀ d : ℝ, Tendsto (fun L : ℝ ↦ L - d) atTop atTop := fun d ↦ by
    simpa [sub_eq_add_neg] using tendsto_atTop_add_const_right (α := ℝ) atTop (-d) tendsto_id
  have h1 : Tendsto (fun L ↦ foldedNormalProb c (a * t) * stdNormalCdf (L - b * t))
      atTop (𝓝 (foldedNormalProb c (a * t))) := by
    simpa using tendsto_const_nhds.mul (tendsto_stdNormalCdf_atTop.comp (hs (b * t)))
  have h2 := tendsto_setIntegral_stdNormalCdf_mul_pdf tendsto_stdNormalCdf_atTop hs
    (Iic (-c - a * t)) hh₁
  have h3 := tendsto_setIntegral_stdNormalCdf_mul_pdf tendsto_stdNormalCdf_atTop hs
    (Ici (c - a * t)) hh₂
  simp only [one_mul] at h2 h3
  rw [← foldedNormalProb_add_tails_closed_eq_one hc.le (a * t)]; exact (h1.add h2).add h3

private lemma hasDerivAt_oneSideThreeTermCov_t (c a b : ℝ) {h₁ h₂ : ℝ → ℝ}
    (hh₁ : Continuous h₁) (hh₂ : Continuous h₂) (L t : ℝ) :
    HasDerivAt (fun s ↦ oneSideThreeTermCov c a b h₁ h₂ L s)
      ((stdNormalPdf (c + a * t) - stdNormalPdf (c - a * t)) * a * stdNormalCdf (L - b * t) +
        foldedNormalProb c (a * t) * (stdNormalPdf (L - b * t) * (-b)) +
        stdNormalCdf (L - h₁ (-c - a * t)) * stdNormalPdf (-c - a * t) * (-a) +
        (-(stdNormalCdf (L - h₂ (c - a * t)) * stdNormalPdf (c - a * t))) * (-a)) t := by
  have hd_at : HasDerivAt (fun s ↦ a * s) a t := by simpa using (hasDerivAt_id t).const_mul a
  have hd_bt : HasDerivAt (fun s ↦ b * s) b t := by simpa using (hasDerivAt_id t).const_mul b
  let g₁ : ℝ → ℝ := fun u ↦ stdNormalCdf (L - h₁ u) * stdNormalPdf u
  let g₂ : ℝ → ℝ := fun u ↦ stdNormalCdf (L - h₂ u) * stdNormalPdf u
  have hd_T2 : HasDerivAt (fun s ↦ ∫ u in Iio (-c - a * s), g₁ u) (g₁ (-c - a * t) * (-a)) t := by
    simpa [Function.comp_def] using (hasDerivAt_setIntegral_Iio
      ((continuous_stdNormalCdf.comp (continuous_const.sub hh₁)).mul continuous_stdNormalPdf)
      (integrable_stdNormalCdf_mul_pdf hh₁.measurable L) (-c - a * t)).comp t
      (by simpa using hd_at.const_sub (-c) : HasDerivAt (fun s ↦ -c - a * s) (-a) t)
  have hd_T3 : HasDerivAt (fun s ↦ ∫ u in Ioi (c - a * s), g₂ u) ((-g₂ (c - a * t)) * (-a)) t := by
    simpa [Function.comp_def] using (hasDerivAt_setIntegral_Ioi
      ((continuous_stdNormalCdf.comp (continuous_const.sub hh₂)).mul continuous_stdNormalPdf)
      (integrable_stdNormalCdf_mul_pdf hh₂.measurable L) (c - a * t)).comp t
      (by simpa using hd_at.const_sub c : HasDerivAt (fun s ↦ c - a * s) (-a) t)
  rw [show (fun s ↦ oneSideThreeTermCov c a b h₁ h₂ L s) =
      (((fun s ↦ foldedNormalProb c (a * s)) * fun s ↦ stdNormalCdf (L - b * s)) +
        fun s ↦ ∫ u in Iio (-c - a * s), g₁ u) + fun s ↦ ∫ u in Ioi (c - a * s), g₂ u from
    funext fun s ↦ by simp only [oneSideThreeTermCov, Pi.add_apply, Pi.mul_apply,
      integral_Iic_eq_integral_Iio, integral_Ici_eq_integral_Ioi, g₁, g₂]]
  exact ((((hasDerivAt_foldedNormalProb_right c (a * t)).comp t hd_at).mul
    ((hasDerivAt_stdNormalCdf (L - b * t)).comp t (by simpa using hd_bt.const_sub L))).add
    hd_T2).add hd_T3

private lemma measureReal_oneSideThreeTerm_of_hasLaw {τ Δ σ₀ σ₁ c : ℝ} {est : ℝ × ℝ → ℝ}
    {rep : ℝ × ℝ → ℝ} {f h₁ h₂ : ℝ → ℝ} (h₀ : 0 < σ₀) (h₁pos : 0 < σ₁) (hc : 0 < c) (L : ℝ)
    (hrep_meas : Measurable rep) (hf_meas : Measurable f)
    (hlaw : HasLaw est (((gaussianReal 0 1).prod (gaussianReal 0 1)).map rep)
      (bivariateLaw τ Δ σ₀ σ₁))
    (hscale_eq : ∀ z : ℝ × ℝ, √(1 + varianceRatio σ₀ σ₁) / σ₀ * rep z = z.1 + f z.2)
    (hmid : ∀ u ∈ Icc (-c - √(varianceRatio σ₀ σ₁ / (1 + varianceRatio σ₀ σ₁)) * (Δ / σ₀))
        (c - √(varianceRatio σ₀ σ₁ / (1 + varianceRatio σ₀ σ₁)) * (Δ / σ₀)),
      f u = varianceRatio σ₀ σ₁ / √(1 + varianceRatio σ₀ σ₁) * (Δ / σ₀))
    (hlo : ∀ u ∈ Iio (-c - √(varianceRatio σ₀ σ₁ / (1 + varianceRatio σ₀ σ₁)) * (Δ / σ₀)),
      f u = h₁ u)
    (hhi : ∀ u ∈ Ioi (c - √(varianceRatio σ₀ σ₁ / (1 + varianceRatio σ₀ σ₁)) * (Δ / σ₀)),
      f u = h₂ u) :
    (bivariateLaw τ Δ σ₀ σ₁).real
      {p : ℝ × ℝ | est p ≤ L * (1 + varianceRatio σ₀ σ₁) ^ (-(1 : ℝ) / 2) * σ₀} =
      oneSideThreeTermCov c (√(varianceRatio σ₀ σ₁ / (1 + varianceRatio σ₀ σ₁)))
        (varianceRatio σ₀ σ₁ / √(1 + varianceRatio σ₀ σ₁)) h₁ h₂ L (Δ / σ₀) := by
  set γ := varianceRatio σ₀ σ₁; set t := Δ / σ₀; set a := √(γ / (1 + γ))
  rw [hlaw.measureReal_eq (p := fun y ↦ y ≤ L * (1 + γ) ^ (-(1 : ℝ) / 2) * σ₀) measurableSet_Iic,
    show {x : ℝ | x ≤ L * (1 + γ) ^ (-(1 : ℝ) / 2) * σ₀} =
      Iic (L * (1 + γ) ^ (-(1 : ℝ) / 2) * σ₀) from rfl,
    map_measureReal_apply hrep_meas measurableSet_Iic,
    show rep ⁻¹' Iic (L * (1 + γ) ^ (-(1 : ℝ) / 2) * σ₀) = {z : ℝ × ℝ | z.1 + f z.2 ≤ L} by
      ext z; change rep z ≤ _ ↔ z.1 + f z.2 ≤ L; rw [le_mul_rpow_iff h₀ h₁pos, hscale_eq z],
    measureReal_add_le_prod_gaussian hf_meas L]
  rw [integral_split_three_oneSide (integrable_stdNormalCdf_mul_pdf hf_meas L)
      (by linarith : -c - a * t ≤ c - a * t),
    show ∫ u in Icc (-c - a * t) (c - a * t), stdNormalCdf (L - f u) * stdNormalPdf u =
      foldedNormalProb c (a * t) * stdNormalCdf (L - γ / √(1 + γ) * t) by
      rw [setIntegral_congr_fun measurableSet_Icc fun u hu ↦ by rw [hmid u hu],
        integral_const_mul, integral_Icc_stdNormalPdf (by linarith), mul_comm,
        foldedNormalProb_def],
    integral_Iic_eq_integral_Iio, setIntegral_congr_fun measurableSet_Iio fun u hu ↦ by
      rw [hlo u hu], ← integral_Iic_eq_integral_Iio,
    integral_Ici_eq_integral_Ioi, setIntegral_congr_fun measurableSet_Ioi fun u hu ↦ by
      rw [hhi u hu], ← integral_Ici_eq_integral_Ioi]; rfl

private lemma measurable_ptRepMap' (Δ σ₀ σ₁ α : ℝ) : Measurable (ptRepMap Δ σ₀ σ₁ α) := by
  rw [show ptRepMap Δ σ₀ σ₁ α = _ from funext (ptRepMap_def Δ σ₀ σ₁ α)]
  exact (measurable_const.mul measurable_fst).add (Measurable.ite (measurableSet_le
    (continuous_abs.measurable.comp (measurable_snd.add measurable_const)) measurable_const)
    measurable_const (by fun_prop))

private lemma measurable_sign_real' : Measurable (fun x : ℝ ↦ (SignType.sign x : ℝ)) := by
  rw [show (fun x : ℝ ↦ (SignType.sign x : ℝ)) =
      fun x ↦ if 0 < x then (1 : ℝ) else if x < 0 then (-1 : ℝ) else 0 by
    funext x; rcases lt_trichotomy x 0 with hx | rfl | hx
    · rw [sign_neg hx]; simp [hx, not_lt.mpr hx.le]
    · simp
    · rw [sign_pos hx]; simp [hx]]
  exact Measurable.ite measurableSet_Ioi measurable_const
    (Measurable.ite measurableSet_Iio measurable_const measurable_const)

private lemma measurable_stRepMap' (Δ σ₀ σ₁ α : ℝ) : Measurable (stRepMap Δ σ₀ σ₁ α) := by
  rw [show stRepMap Δ σ₀ σ₁ α = _ from funext (stRepMap_def Δ σ₀ σ₁ α)]
  exact (measurable_const.mul measurable_fst).add (Measurable.ite (measurableSet_le
    (continuous_abs.measurable.comp (measurable_snd.add measurable_const)) measurable_const)
    measurable_const (measurable_const.mul (measurable_snd.sub (measurable_const.mul
      (measurable_sign_real'.comp (measurable_snd.add measurable_const))))).neg)

private lemma isValidCI_Iic_iff {τ σ₀ σ₁ b ζ : ℝ} {r : ℝ → ℝ → ℝ} {est : ℝ → ℝ → ℝ} :
    IsValidCI τ σ₀ σ₁ b ζ est (fun b ζ _ _ ↦ Iic (r b ζ)) ↔
      1 - ζ ≤ sInf {p : ℝ | ∃ Δ : ℝ, |Δ / σ₀| ≤ b ∧
        p = (bivariateLaw τ Δ σ₀ σ₁).real {x : ℝ × ℝ | est x.1 x.2 - τ ≤ r b ζ}} := by
  rw [IsValidCI_def]; rfl

private lemma sInf_oneSide_eq_at_b {τ σ₀ σ₁ b L : ℝ} {est : ℝ → ℝ → ℝ} {P : ℝ → ℝ}
    (h₀ : 0 < σ₀) (hb : 0 ≤ b)
    (heq : ∀ Δ : ℝ, (bivariateLaw τ Δ σ₀ σ₁).real
      {x : ℝ × ℝ | est x.1 x.2 - τ ≤
        L * (1 + varianceRatio σ₀ σ₁) ^ (-(1 : ℝ) / 2) * σ₀} = P (Δ / σ₀))
    (hanti : ∀ t : ℝ, t ≤ b → P b ≤ P t) :
    sInf {p : ℝ | ∃ Δ : ℝ, |Δ / σ₀| ≤ b ∧
      p = (bivariateLaw τ Δ σ₀ σ₁).real
        {x : ℝ × ℝ | est x.1 x.2 - τ ≤
          L * (1 + varianceRatio σ₀ σ₁) ^ (-(1 : ℝ) / 2) * σ₀}} = P b := by
  have hmem : P b ∈ {p : ℝ | ∃ Δ : ℝ, |Δ / σ₀| ≤ b ∧ p = (bivariateLaw τ Δ σ₀ σ₁).real
      {x : ℝ × ℝ | est x.1 x.2 - τ ≤ L * (1 + varianceRatio σ₀ σ₁) ^ (-(1 : ℝ) / 2) * σ₀}} :=
    ⟨b * σ₀, by rw [mul_div_cancel_right₀ b h₀.ne', abs_of_nonneg hb],
      by rw [heq, mul_div_cancel_right₀ b h₀.ne']⟩
  have hlb : ∀ p ∈ {p : ℝ | ∃ Δ : ℝ, |Δ / σ₀| ≤ b ∧ p = (bivariateLaw τ Δ σ₀ σ₁).real
      {x : ℝ × ℝ | est x.1 x.2 - τ ≤ L * (1 + varianceRatio σ₀ σ₁) ^ (-(1 : ℝ) / 2) * σ₀}},
      P b ≤ p := by
    rintro p ⟨Δ, hΔ, rfl⟩; rw [heq]; exact hanti (Δ / σ₀) (abs_le.mp hΔ).2
  exact le_antisymm (csInf_le ⟨_, hlb⟩ hmem) (le_csInf ⟨_, hmem⟩ hlb)

private lemma shortest_oneSide_of_strictMono {τ σ₀ σ₁ b ζ c L₀ : ℝ}
    {est : ℝ → ℝ → ℝ} {g : ℝ → ℝ} (h₀ : 0 < σ₀) (h₁ : 0 < σ₁)
    (hvalid : IsValidCI τ σ₀ σ₁ b ζ est (fun _ _ _ _ ↦ Iic c))
    (hcov : ∀ L : ℝ, sInf {p : ℝ | ∃ Δ : ℝ, |Δ / σ₀| ≤ b ∧
      p = (bivariateLaw τ Δ σ₀ σ₁).real
        {x : ℝ × ℝ | est x.1 x.2 - τ ≤
          L * (1 + varianceRatio σ₀ σ₁) ^ (-(1 : ℝ) / 2) * σ₀}} = g L)
    (hL₀ : g L₀ = 1 - ζ) (hmono : StrictMono g) :
    L₀ * (1 + varianceRatio σ₀ σ₁) ^ (-(1 : ℝ) / 2) * σ₀ ≤ c := by
  set γ := varianceRatio σ₀ σ₁; have hγ := varianceRatio_pos h₀ h₁
  have h1γ : 0 < √(1 + γ) := Real.sqrt_pos.mpr (by linarith)
  set L := c * √(1 + γ) / σ₀
  have hc_eq : c = L * (1 + γ) ^ (-(1 : ℝ) / 2) * σ₀ := by
    rw [rpow_neg_half_eq_inv_sqrt (by linarith)]; dsimp only [L]; field_simp
  rw [isValidCI_Iic_iff (r := fun _ _ ↦ c), hc_eq, hcov L, ← hL₀] at hvalid
  rw [hc_eq]; exact mul_rpow_neg_half_le h₀ h₁ (hmono.le_iff_le.mp hvalid)

private lemma sInf_eq_root_of_ivt_real {g : ℝ → ℝ} {ζ : ℝ}
    (hζ0 : 0 < ζ) (hζ1 : ζ < 1) (hcont : Continuous g) (hmono : StrictMono g)
    (hbot : Tendsto g atBot (𝓝 0)) (htop : Tendsto g atTop (𝓝 1)) :
    g (sInf {L : ℝ | 1 - ζ ≤ g L}) = 1 - ζ := by
  obtain ⟨M₁, hM₁⟩ :=
    eventually_atBot.mp (hbot.eventually (Iio_mem_nhds (by linarith : (0 : ℝ) < 1 - ζ)))
  obtain ⟨M₂, hM₂⟩ :=
    eventually_atTop.mp (htop.eventually (Ioi_mem_nhds (by linarith : 1 - ζ < 1)))
  obtain ⟨Lstar, _, hLstar⟩ := intermediate_value_Icc ((min_le_left M₁ M₂).trans (le_max_left _ _))
    hcont.continuousOn ⟨(hM₁ _ (min_le_left _ _)).le, (hM₂ _ (le_max_right _ _)).le⟩
  rw [show {L : ℝ | 1 - ζ ≤ g L} = Ici Lstar by
    ext L; simp only [mem_ofPred_eq, mem_Ici]
    exact ⟨fun hge ↦ hmono.le_iff_le.mp (hLstar.trans_le hge),
      fun hle ↦ hLstar.symm.trans_le (hmono.monotone hle)⟩,
    csInf_Ici]; exact hLstar

private lemma bddBelow_and_nonempty_superlevel {g : ℝ → ℝ} {ζ : ℝ}
    (hζ0 : 0 < ζ) (hζ1 : ζ < 1) (hbot : Tendsto g atBot (𝓝 0)) (htop : Tendsto g atTop (𝓝 1)) :
    BddBelow {L : ℝ | 1 - ζ ≤ g L} ∧ {L : ℝ | 1 - ζ ≤ g L}.Nonempty := by
  obtain ⟨M₁, hM₁⟩ :=
    eventually_atBot.mp (hbot.eventually (Iio_mem_nhds (by linarith : (0 : ℝ) < 1 - ζ)))
  obtain ⟨M₂, hM₂⟩ :=
    eventually_atTop.mp (htop.eventually (Ioi_mem_nhds (by linarith : 1 - ζ < 1)))
  refine ⟨⟨M₁, fun L hL ↦ ?_⟩, ⟨M₂, (hM₂ M₂ le_rfl).le⟩⟩
  dsimp only [mem_ofPred_eq] at hL; by_contra hlt; push Not at hlt; linarith [hM₁ L hlt.le]

private lemma sInf_superlevel_le {g₁ g₂ : ℝ → ℝ} {ζ : ℝ}
    (hpos₁ : ∀ L, 0 < g₁ L) (hlt₁ : ∀ L, g₁ L < 1)
    (hpos₂ : ∀ L, 0 < g₂ L) (hlt₂ : ∀ L, g₂ L < 1)
    (hbot₁ : Tendsto g₁ atBot (𝓝 0)) (htop₁ : Tendsto g₁ atTop (𝓝 1))
    (hbot₂ : Tendsto g₂ atBot (𝓝 0)) (htop₂ : Tendsto g₂ atTop (𝓝 1))
    (hle : ∀ L, g₂ L ≤ g₁ L) :
    sInf {L : ℝ | 1 - ζ ≤ g₁ L} ≤ sInf {L : ℝ | 1 - ζ ≤ g₂ L} := by
  by_cases hζ0 : ζ ≤ 0
  · have he : ∀ g : ℝ → ℝ, (∀ L, g L < 1) → {L : ℝ | 1 - ζ ≤ g L} = ∅ := fun g hg ↦ by
      ext L; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_le]; linarith [hg L]
    rw [he g₁ hlt₁, he g₂ hlt₂]
  · by_cases hζ1 : 1 ≤ ζ
    · have hu : ∀ g : ℝ → ℝ, (∀ L, 0 < g L) → {L : ℝ | 1 - ζ ≤ g L} = univ := fun g hg ↦ by
        ext L; simp only [mem_ofPred_eq, mem_univ, iff_true]; linarith [hg L]
      rw [hu g₁ hpos₁, hu g₂ hpos₂]
    · exact csInf_le_csInf
        (bddBelow_and_nonempty_superlevel (not_le.mp hζ0) (not_le.mp hζ1) hbot₁ htop₁).1
        (bddBelow_and_nonempty_superlevel (not_le.mp hζ0) (not_le.mp hζ1) hbot₂ htop₂).2
        fun L hL ↦ by dsimp only [mem_ofPred_eq] at hL ⊢; exact hL.trans (hle L)

private lemma sInf_superlevel_le_of_le_zeta {g : ℝ → ℝ} {ζ ζ' : ℝ}
    (hζ'0 : 0 < ζ') (hζ'ζ : ζ' ≤ ζ) (hζ1 : ζ < 1)
    (hbot : Tendsto g atBot (𝓝 0)) (htop : Tendsto g atTop (𝓝 1)) :
    sInf {L : ℝ | 1 - ζ ≤ g L} ≤ sInf {L : ℝ | 1 - ζ' ≤ g L} :=
  csInf_le_csInf (bddBelow_and_nonempty_superlevel (hζ'0.trans_le hζ'ζ) hζ1 hbot htop).1
    (bddBelow_and_nonempty_superlevel hζ'0 (hζ'ζ.trans_lt hζ1) hbot htop).2
    fun L hL ↦ by dsimp only [mem_ofPred_eq] at hL ⊢; linarith

/-! ### Theorem `thm:oneside_PW`: Precision-Weighted Lower Confidence Bound -/

/-- One-sided precision-weighted critical value $\hat{L}_{\rm PW}'(b, \zeta, \gamma)$
(Theorem `thm:oneside_PW`). -/
noncomputable def oneSidePWHalfLength (b ζ γ : ℝ) : ℝ :=
  stdNormalUpperQuantile ζ + γ / √(1 + γ) * b

theorem oneSidePWHalfLength_def (b ζ γ : ℝ) :
    oneSidePWHalfLength b ζ γ = stdNormalUpperQuantile ζ + γ / √(1 + γ) * b := by rfl

/-- One-sided precision-weighted lower confidence bound family
$\mathcal{I}'_{\rm PW}(b, \zeta) = (-\infty, \hat{L}_{\rm PW}' (1+\gamma)^{-1/2} \sigma_0]$
(Theorem `thm:oneside_PW`). -/
noncomputable def oneSidePWCI (σ₀ σ₁ : ℝ) : ℝ → ℝ → ℝ → ℝ → Set ℝ :=
  fun b ζ _ _ ↦
    Iic (oneSidePWHalfLength b ζ (varianceRatio σ₀ σ₁) *
      (1 + varianceRatio σ₀ σ₁) ^ (-(1 : ℝ) / 2) * σ₀)

theorem oneSidePWCI_def (σ₀ σ₁ b ζ t₀ t₁ : ℝ) :
    oneSidePWCI σ₀ σ₁ b ζ t₀ t₁ =
      Iic (oneSidePWHalfLength b ζ (varianceRatio σ₀ σ₁) *
        (1 + varianceRatio σ₀ σ₁) ^ (-(1 : ℝ) / 2) * σ₀) := by rfl

/-- Exact finite-sample one-sided precision-weighted coverage probability for any $L \in \mathbb{R}$
(Theorem `thm:oneside_PW`). -/
theorem measureReal_pwEstimator_le {τ Δ σ₀ σ₁ : ℝ} (h₀ : 0 < σ₀) (h₁ : 0 < σ₁) (L : ℝ) :
    (bivariateLaw τ Δ σ₀ σ₁).real
      {x : ℝ × ℝ | pwEstimator x.1 x.2 σ₀ σ₁ - τ ≤
        L * (1 + varianceRatio σ₀ σ₁) ^ (-(1 : ℝ) / 2) * σ₀} =
      stdNormalCdf (L - varianceRatio σ₀ σ₁ / √(1 + varianceRatio σ₀ σ₁) * (Δ / σ₀)) := by
  set γ := varianceRatio σ₀ σ₁
  rw [show {x : ℝ × ℝ | pwEstimator x.1 x.2 σ₀ σ₁ - τ ≤ L * (1 + γ) ^ (-(1 : ℝ) / 2) * σ₀} =
      {x : ℝ × ℝ | √(1 + γ) / σ₀ * (pwEstimator x.1 x.2 σ₀ σ₁ - τ) ≤ L} by
        ext x; exact le_mul_rpow_iff h₀ h₁]
  have hfst : HasLaw (fun x : ℝ × ℝ ↦ √(1 + γ) / σ₀ * (pwEstimator x.1 x.2 σ₀ σ₁ - τ))
      (gaussianReal (γ / √(1 + γ) * (Δ / σ₀)) 1) (bivariateLaw τ Δ σ₀ σ₁) := by
    have hcomp := (hasLaw_map measurable_fst.aemeasurable).comp
      (hasLaw_stdPW_diff_pair (τ := τ) (Δ := Δ) h₀ h₁)
    rwa [Measure.map_fst_prod, measure_univ, one_smul] at hcomp
  rw [hfst.measureReal_eq (p := fun y : ℝ ↦ y ≤ L) measurableSet_Iic,
    show {x : ℝ | x ≤ L} = Iic L from rfl, measureReal_Iic_gaussianReal_one]

/-- Worst-case one-sided precision-weighted coverage over $|\Delta / \sigma_0| \le b$
(Theorem `thm:oneside_PW`). -/
theorem sInf_oneSidePWCoverageProb_eq {τ σ₀ σ₁ b : ℝ} (h₀ : 0 < σ₀) (h₁ : 0 < σ₁)
    (hb : 0 ≤ b) (L : ℝ) :
    sInf {p : ℝ | ∃ Δ : ℝ, |Δ / σ₀| ≤ b ∧
      p = (bivariateLaw τ Δ σ₀ σ₁).real
        {x : ℝ × ℝ | pwEstimator x.1 x.2 σ₀ σ₁ - τ ≤
          L * (1 + varianceRatio σ₀ σ₁) ^ (-(1 : ℝ) / 2) * σ₀}} =
      stdNormalCdf (L - varianceRatio σ₀ σ₁ / √(1 + varianceRatio σ₀ σ₁) * b) := by
  have hγ := varianceRatio_pos h₀ h₁
  have hc : 0 < varianceRatio σ₀ σ₁ / √(1 + varianceRatio σ₀ σ₁) := by positivity
  exact sInf_oneSide_eq_at_b (est := fun t₀ t₁ ↦ pwEstimator t₀ t₁ σ₀ σ₁)
    (P := fun t ↦ stdNormalCdf (L - varianceRatio σ₀ σ₁ / √(1 + varianceRatio σ₀ σ₁) * t))
    h₀ hb (fun _ ↦ measureReal_pwEstimator_le h₀ h₁ L)
    fun _ ht ↦ strictMono_stdNormalCdf.monotone (by nlinarith)

/-- Theorem `thm:oneside_PW`: exact worst-case coverage, validity, monotonicity, and
shortest-length optimality of the precision-weighted lower confidence bound. -/
theorem thm_oneside_PW {τ σ₀ σ₁ b ζ : ℝ} (h₀ : 0 < σ₀) (h₁ : 0 < σ₁)
    (hb : 0 ≤ b) (hζ0 : 0 < ζ) (hζ1 : ζ < 1) :
    sInf {p : ℝ | ∃ Δ : ℝ, |Δ / σ₀| ≤ b ∧
      p = (bivariateLaw τ Δ σ₀ σ₁).real
        {x : ℝ × ℝ | pwEstimator x.1 x.2 σ₀ σ₁ - τ ∈ oneSidePWCI σ₀ σ₁ b ζ x.1 x.2}} =
      1 - ζ ∧
    IsValidCI τ σ₀ σ₁ b ζ (fun t₀ t₁ ↦ pwEstimator t₀ t₁ σ₀ σ₁) (oneSidePWCI σ₀ σ₁) ∧
    IsMonotoneCI (oneSidePWCI σ₀ σ₁) ∧
    (∀ c : ℝ,
      IsValidCI τ σ₀ σ₁ b ζ (fun t₀ t₁ ↦ pwEstimator t₀ t₁ σ₀ σ₁) (fun _ _ _ _ ↦ Iic c) →
      oneSidePWHalfLength b ζ (varianceRatio σ₀ σ₁) *
        (1 + varianceRatio σ₀ σ₁) ^ (-(1 : ℝ) / 2) * σ₀ ≤ c) := by
  have hγ := varianceRatio_pos h₀ h₁
  have hcov : sInf {p : ℝ | ∃ Δ : ℝ, |Δ / σ₀| ≤ b ∧
      p = (bivariateLaw τ Δ σ₀ σ₁).real
        {x : ℝ × ℝ | pwEstimator x.1 x.2 σ₀ σ₁ - τ ∈ oneSidePWCI σ₀ σ₁ b ζ x.1 x.2}} =
      1 - ζ := by
    simp only [oneSidePWCI_def, mem_Iic]
    rw [sInf_oneSidePWCoverageProb_eq h₀ h₁ hb, oneSidePWHalfLength_def, add_sub_cancel_right,
      stdNormalCdf_upperQuantile hζ0 hζ1]
  refine ⟨hcov, by rw [IsValidCI_def, hcov], ⟨?_, ?_⟩, fun c hvalid ↦
    shortest_oneSide_of_strictMono h₀ h₁ hvalid (fun L ↦ sInf_oneSidePWCoverageProb_eq h₀ h₁ hb L)
      (by rw [oneSidePWHalfLength_def, add_sub_cancel_right, stdNormalCdf_upperQuantile hζ0 hζ1])
      (fun _ _ hlt ↦ strictMono_stdNormalCdf (by linarith))⟩
  · intro _ _ _ b₁ b₂ _ hbb'
    rw [oneSidePWCI_def, oneSidePWCI_def]; refine Iic_subset_Iic.mpr (mul_rpow_neg_half_le h₀ h₁ ?_)
    rw [oneSidePWHalfLength_def, oneSidePWHalfLength_def]
    linarith [mul_le_mul_of_nonneg_left hbb'
      (show 0 ≤ varianceRatio σ₀ σ₁ / √(1 + varianceRatio σ₀ σ₁) by positivity)]
  · intro _ _ _ ζ₁ ζ₂ hζ₂0 hζ₂₁ hζ₁1
    rw [oneSidePWCI_def, oneSidePWCI_def]; refine Iic_subset_Iic.mpr (mul_rpow_neg_half_le h₀ h₁ ?_)
    rw [oneSidePWHalfLength_def, oneSidePWHalfLength_def]
    have hq : stdNormalUpperQuantile ζ₁ ≤ stdNormalUpperQuantile ζ₂ :=
      strictMono_stdNormalCdf.le_iff_le.mp <| by
        rw [stdNormalCdf_upperQuantile (hζ₂0.trans_le hζ₂₁) hζ₁1,
          stdNormalCdf_upperQuantile hζ₂0 (hζ₂₁.trans_lt hζ₁1)]; linarith
    linarith

/-! ### Repaired Theorem `thm:oneside_PT`: Pretest Lower Confidence Bound -/

/-- Explicit one-sided pretest coverage probability formula (Theorem `thm:oneside_PT`). -/
noncomputable def oneSidePTCoverageProb (γ α L t : ℝ) : ℝ :=
  let c := stdNormalUpperQuantile (α / 2)
  let a := √(γ / (1 + γ))
  (stdNormalCdf (c - a * t) - stdNormalCdf (-c - a * t)) *
      stdNormalCdf (L - γ / √(1 + γ) * t) +
    (∫ u in Iic (-c - a * t), stdNormalCdf (L + √γ * u) * stdNormalPdf u) +
    (∫ u in Ici (c - a * t), stdNormalCdf (L + √γ * u) * stdNormalPdf u)

theorem oneSidePTCoverageProb_def (γ α L t : ℝ) :
    oneSidePTCoverageProb γ α L t =
      (stdNormalCdf (stdNormalUpperQuantile (α / 2) - √(γ / (1 + γ)) * t) -
        stdNormalCdf (-stdNormalUpperQuantile (α / 2) - √(γ / (1 + γ)) * t)) *
        stdNormalCdf (L - γ / √(1 + γ) * t) +
      (∫ u in Iic (-stdNormalUpperQuantile (α / 2) - √(γ / (1 + γ)) * t),
        stdNormalCdf (L + √γ * u) * stdNormalPdf u) +
      (∫ u in Ici (stdNormalUpperQuantile (α / 2) - √(γ / (1 + γ)) * t),
        stdNormalCdf (L + √γ * u) * stdNormalPdf u) := by rfl

private lemma oneSidePTCoverageProb_eq_threeTerm (γ α L t : ℝ) :
    oneSidePTCoverageProb γ α L t =
      oneSideThreeTermCov (stdNormalUpperQuantile (α / 2)) (√(γ / (1 + γ)))
        (γ / √(1 + γ)) (fun u ↦ -(√γ * u)) (fun u ↦ -(√γ * u)) L t := by
  simp only [oneSidePTCoverageProb, oneSideThreeTermCov, foldedNormalProb_def, sub_neg_eq_add]

/-- Exact finite-sample one-sided pretest coverage probability equals
`oneSidePTCoverageProb γ α L (Δ / σ₀)` for every $L \in \mathbb{R}$ (Theorem `thm:oneside_PT`). -/
theorem measureReal_ptEstimator_le {τ Δ σ₀ σ₁ α : ℝ} (h₀ : 0 < σ₀) (h₁ : 0 < σ₁)
    (hα0 : 0 < α) (hα1 : α < 1) (L : ℝ) :
    (bivariateLaw τ Δ σ₀ σ₁).real
      {x : ℝ × ℝ | ptEstimator x.1 x.2 σ₀ σ₁ α - τ ≤
        L * (1 + varianceRatio σ₀ σ₁) ^ (-(1 : ℝ) / 2) * σ₀} =
      oneSidePTCoverageProb (varianceRatio σ₀ σ₁) α L (Δ / σ₀) := by
  set γ := varianceRatio σ₀ σ₁; set t := Δ / σ₀
  set c := stdNormalUpperQuantile (α / 2); set a := √(γ / (1 + γ))
  have hγ := varianceRatio_pos h₀ h₁; have hc := stdNormalUpperQuantile_half_pos hα0 hα1
  have h1γ : 0 < √(1 + γ) := Real.sqrt_pos.mpr (by linarith)
  let f : ℝ → ℝ := fun u ↦ if |u + a * t| ≤ c then γ / √(1 + γ) * t else -(√γ * u)
  rw [oneSidePTCoverageProb_eq_threeTerm]
  refine measureReal_oneSideThreeTerm_of_hasLaw (f := f) h₀ h₁ hc L
    (measurable_ptRepMap' Δ σ₀ σ₁ α)
    (Measurable.ite (measurableSet_le (continuous_abs.measurable.comp
      (measurable_id.add measurable_const)) measurable_const) measurable_const
      (measurable_const.mul measurable_id).neg)
    (hasLaw_ptEstimator_sub h₀ h₁) (fun z ↦ ?_)
    (fun u hu ↦ by
      have habs : |u + a * t| ≤ c := abs_le.mpr ⟨by linarith [hu.1], by linarith [hu.2]⟩
      simp only [f, habs, ↓reduceIte]; rfl)
    (fun u hu ↦ by
      have hn : ¬ |u + a * t| ≤ c := by rw [abs_le]; push Not; intro _; linarith [mem_Iio.mp hu]
      simp only [f, hn, ↓reduceIte])
    (fun u hu ↦ by
      have hn : ¬ |u + a * t| ≤ c := by rw [abs_le]; push Not; intro _; linarith [mem_Ioi.mp hu]
      simp only [f, hn, ↓reduceIte])
  rw [ptRepMap_def]; dsimp only [f]; split_ifs
  · dsimp only [t, γ]; field_simp; ring_nf; rw [Real.sq_sqrt (by linarith)]; ring
  · have hprod : √(1 + γ) * a = √γ := by
      dsimp only [a]; rw [Real.sqrt_div hγ.le, mul_div_cancel₀ _ h1γ.ne']
    calc √(1 + γ) / σ₀ * (σ₀ / √(1 + γ) * z.1 + -(a * σ₀ * z.2))
        = z.1 - (√(1 + γ) * a) * z.2 := by field_simp; ring
      _ = z.1 + -(√γ * z.2) := by rw [hprod]; ring

/-- `oneSidePTCoverageProb` lies in $(0, 1)$ for $\alpha \in (0, 1)$. -/
theorem oneSidePTCoverageProb_pos {γ α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (L t : ℝ) :
    0 < oneSidePTCoverageProb γ α L t :=
  oneSidePTCoverageProb_eq_threeTerm γ α L t ▸
    oneSideThreeTermCov_pos (stdNormalUpperQuantile_half_pos hα0 hα1) L t

/-- `oneSidePTCoverageProb` is strictly less than $1$ for $\alpha \in (0, 1)$. -/
theorem oneSidePTCoverageProb_lt_one {γ α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (L t : ℝ) :
    oneSidePTCoverageProb γ α L t < 1 :=
  oneSidePTCoverageProb_eq_threeTerm γ α L t ▸ oneSideThreeTermCov_lt_one
    (stdNormalUpperQuantile_half_pos hα0 hα1) (by fun_prop) (by fun_prop) L t

/-- Joint continuity of `oneSidePTCoverageProb γ α` in $(L, t)$. -/
theorem continuous_oneSidePTCoverageProb (γ α : ℝ) :
    Continuous (fun p : ℝ × ℝ ↦ oneSidePTCoverageProb γ α p.1 p.2) :=
  (funext fun p : ℝ × ℝ ↦ (oneSidePTCoverageProb_eq_threeTerm γ α p.1 p.2).symm) ▸
    continuous_oneSideThreeTermCov _ _ _ (by fun_prop) (by fun_prop)

/-- `L ↦ oneSidePTCoverageProb γ α L t` is strictly increasing on $\mathbb{R}$. -/
theorem strictMono_oneSidePTCoverageProb_left {γ α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (t : ℝ) :
    StrictMono (fun L ↦ oneSidePTCoverageProb γ α L t) :=
  (funext fun L ↦ (oneSidePTCoverageProb_eq_threeTerm γ α L t).symm) ▸
    strictMono_oneSideThreeTermCov_left (stdNormalUpperQuantile_half_pos hα0 hα1)
      (by fun_prop) (by fun_prop) t

/-- `oneSidePTCoverageProb γ α L t → 0` as $L \to -\infty$. -/
theorem tendsto_oneSidePTCoverageProb_left_atBot (γ α t : ℝ) :
    Tendsto (fun L ↦ oneSidePTCoverageProb γ α L t) atBot (𝓝 0) :=
  (funext fun L ↦ (oneSidePTCoverageProb_eq_threeTerm γ α L t).symm) ▸
    tendsto_oneSideThreeTermCov_left_atBot (by fun_prop) (by fun_prop) t

/-- `oneSidePTCoverageProb γ α L t → 1` as $L \to +\infty$. -/
theorem tendsto_oneSidePTCoverageProb_left_atTop {γ α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (t : ℝ) :
    Tendsto (fun L ↦ oneSidePTCoverageProb γ α L t) atTop (𝓝 1) :=
  (funext fun L ↦ (oneSidePTCoverageProb_eq_threeTerm γ α L t).symm) ▸
    tendsto_oneSideThreeTermCov_left_atTop (stdNormalUpperQuantile_half_pos hα0 hα1)
      (by fun_prop) (by fun_prop) t

/-- Uniform lower bound on `oneSidePTCoverageProb` over $t \in [-b, b]$. -/
theorem oneSidePTCoverageProb_ge_uniform {γ α b : ℝ} (hγ : 0 ≤ γ) (hα0 : 0 < α) (hα1 : α < 1)
    (L : ℝ) {t : ℝ} (ht : t ∈ Icc (-b) b) :
    stdNormalCdf (L - γ / √(1 + γ) * b) -
        (∫ u, (1 - stdNormalCdf (L + √γ * u)) * stdNormalPdf u) ≤
      oneSidePTCoverageProb γ α L t := by
  set c := stdNormalUpperQuantile (α / 2); set a := √(γ / (1 + γ))
  have hc := stdNormalUpperQuantile_half_pos hα0 hα1
  have hpt : Integrable (fun u ↦ stdNormalCdf (L + √γ * u) * stdNormalPdf u) :=
    (integrable_stdNormalCdf_mul_pdf (h := fun u ↦ -(√γ * u)) (by fun_prop) L).congr
      (ae_of_all _ fun u ↦ by simp [sub_neg_eq_add])
  let g : ℝ → ℝ := fun u ↦ (1 - stdNormalCdf (L + √γ * u)) * stdNormalPdf u
  have hg : Integrable g := (integrable_stdNormalPdf.sub hpt).congr
    (ae_of_all _ fun u ↦ by dsimp only [g, Pi.sub_apply]; ring)
  have hsub : ∀ s : Set ℝ,
      (∫ u in s, stdNormalPdf u) - (∫ u in s, stdNormalCdf (L + √γ * u) * stdNormalPdf u) =
        ∫ u in s, g u := fun s ↦ by
    rw [← integral_sub integrable_stdNormalPdf.integrableOn hpt.integrableOn]
    exact integral_congr_ae (ae_of_all _ fun u ↦ by dsimp only [g]; ring)
  have htails := setIntegral_tails_le_integral hg
    (fun u ↦ mul_nonneg (by linarith [stdNormalCdf_lt_one (L + √γ * u)]) (stdNormalPdf_pos u).le)
    (by linarith : -c - a * t ≤ c - a * t)
  have hcoeff : 0 ≤ γ / √(1 + γ) := by positivity
  have hcdf : stdNormalCdf (L - γ / √(1 + γ) * b) ≤ stdNormalCdf (L - γ / √(1 + γ) * t) :=
    strictMono_stdNormalCdf.monotone (by nlinarith [ht.2])
  have hmid := mul_le_mul_of_nonneg_right (foldedNormalProb_lt_one c (a * t)).le
    (show 0 ≤ 1 - stdNormalCdf (L - γ / √(1 + γ) * t) by
      linarith [stdNormalCdf_lt_one (L - γ / √(1 + γ) * t)])
  have hdiff : 1 - oneSidePTCoverageProb γ α L t =
      foldedNormalProb c (a * t) * (1 - stdNormalCdf (L - γ / √(1 + γ) * t)) +
        (∫ u in Iic (-c - a * t), g u) + (∫ u in Ici (c - a * t), g u) := by
    rw [← hsub, ← hsub, oneSidePTCoverageProb_def, ← foldedNormalProb_def]
    linarith [foldedNormalProb_add_tails_closed_eq_one hc.le (a * t)]
  linarith

/-- Uniform upper bound on `oneSidePTCoverageProb` over $t \in [-b, b]$. -/
theorem oneSidePTCoverageProb_le_uniform {γ α b : ℝ} (hγ : 0 ≤ γ) (hα0 : 0 < α) (hα1 : α < 1)
    (L : ℝ) {t : ℝ} (ht : t ∈ Icc (-b) b) :
    oneSidePTCoverageProb γ α L t ≤
      stdNormalCdf (L + γ / √(1 + γ) * b) +
        (∫ u, stdNormalCdf (L + √γ * u) * stdNormalPdf u) := by
  set c := stdNormalUpperQuantile (α / 2); set a := √(γ / (1 + γ))
  have hc := stdNormalUpperQuantile_half_pos hα0 hα1
  have hpt : Integrable (fun u ↦ stdNormalCdf (L + √γ * u) * stdNormalPdf u) :=
    (integrable_stdNormalCdf_mul_pdf (h := fun u ↦ -(√γ * u)) (by fun_prop) L).congr
      (ae_of_all _ fun u ↦ by simp [sub_neg_eq_add])
  have htails := setIntegral_tails_le_integral hpt
    (fun u ↦ mul_nonneg (stdNormalCdf_pos _).le (stdNormalPdf_pos u).le)
    (by linarith : -c - a * t ≤ c - a * t)
  have hcoeff : 0 ≤ γ / √(1 + γ) := by positivity
  have hcdf : stdNormalCdf (L - γ / √(1 + γ) * t) ≤ stdNormalCdf (L + γ / √(1 + γ) * b) :=
    strictMono_stdNormalCdf.monotone (by nlinarith [ht.1])
  have hmid := mul_le_mul_of_nonneg_right (foldedNormalProb_lt_one c (a * t)).le
    (stdNormalCdf_pos (L - γ / √(1 + γ) * t)).le
  rw [oneSidePTCoverageProb_def, ← foldedNormalProb_def]; linarith

private lemma exists_min_oneSidePTCoverageProb {b γ α : ℝ} (hb : 0 ≤ b) (L : ℝ) :
    ∃ t₀ ∈ Icc (-b) b,
      oneSidePTCoverageProb γ α L t₀ = sInf ((oneSidePTCoverageProb γ α L) '' Icc (-b) b) ∧
      ∀ t ∈ Icc (-b) b, oneSidePTCoverageProb γ α L t₀ ≤ oneSidePTCoverageProb γ α L t := by
  obtain ⟨t₀, ht₀, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr (by linarith : -b ≤ b))
    ((continuous_oneSidePTCoverageProb γ α).comp
      (continuous_const.prodMk continuous_id)).continuousOn
  have hmin' : ∀ t ∈ Icc (-b) b,
      oneSidePTCoverageProb γ α L t₀ ≤ oneSidePTCoverageProb γ α L t := fun t ht ↦ hmin ht
  have hbdd : BddBelow ((oneSidePTCoverageProb γ α L) '' Icc (-b) b) :=
    ⟨oneSidePTCoverageProb γ α L t₀, fun _ ⟨t, ht, h⟩ ↦ h ▸ hmin' t ht⟩
  exact ⟨t₀, ht₀, le_antisymm (le_csInf ⟨_, ⟨t₀, ht₀, rfl⟩⟩ fun _ ⟨t, ht, h⟩ ↦ h ▸ hmin' t ht)
    (csInf_le hbdd ⟨t₀, ht₀, rfl⟩), hmin'⟩

private lemma strictMono_sInf_oneSidePTCoverageProb {b γ α : ℝ} (hb : 0 ≤ b)
    (hα0 : 0 < α) (hα1 : α < 1) :
    StrictMono (fun L ↦ sInf ((oneSidePTCoverageProb γ α L) '' Icc (-b) b)) := by
  intro L₁ L₂ hlt
  obtain ⟨t₂, ht₂, hmin₂, _⟩ := exists_min_oneSidePTCoverageProb (γ := γ) (α := α) hb L₂
  obtain ⟨t₁, _, _, hle₁⟩ := exists_min_oneSidePTCoverageProb (γ := γ) (α := α) hb L₁
  have hbdd₁ : BddBelow ((oneSidePTCoverageProb γ α L₁) '' Icc (-b) b) :=
    ⟨oneSidePTCoverageProb γ α L₁ t₁, fun _ ⟨t, ht, h⟩ ↦ h ▸ hle₁ t ht⟩
  exact (csInf_le hbdd₁ ⟨t₂, ht₂, rfl⟩).trans_lt
    ((strictMono_oneSidePTCoverageProb_left hα0 hα1 t₂ hlt).trans_eq hmin₂)

private lemma continuous_sInf_oneSidePTCoverageProb {b γ α : ℝ} (hb : 0 ≤ b) :
    Continuous (fun L ↦ sInf ((oneSidePTCoverageProb γ α L) '' Icc (-b) b)) := by
  rw [Metric.continuous_iff]; intro L₀ ε hε
  obtain ⟨δ, hδpos, hδ⟩ := (Metric.uniformContinuousOn_iff.mp
    ((isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous
      (continuous_oneSidePTCoverageProb γ α).continuousOn)) (ε / 2) (by positivity)
  refine ⟨min δ 1, lt_min hδpos one_pos, fun L hL ↦ ?_⟩
  have hL_mem : L ∈ Icc (L₀ - 1) (L₀ + 1) := by
    rw [Real.dist_eq, abs_lt] at hL; have := min_le_right δ 1; exact ⟨by linarith, by linarith⟩
  have hclose : ∀ t ∈ Icc (-b) b,
      |oneSidePTCoverageProb γ α L t - oneSidePTCoverageProb γ α L₀ t| < ε / 2 := fun t ht ↦ by
    simpa [Real.dist_eq] using hδ (L, t) ⟨hL_mem, ht⟩ (L₀, t) ⟨⟨by linarith, by linarith⟩, ht⟩
      (by
        rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]
        exact hL.trans_le (min_le_left δ 1))
  obtain ⟨t₁, ht₁, hmin₁, hle₁⟩ := exists_min_oneSidePTCoverageProb (γ := γ) (α := α) hb L
  obtain ⟨t₀, ht₀, hmin₀, hle₀⟩ := exists_min_oneSidePTCoverageProb (γ := γ) (α := α) hb L₀
  rw [Real.dist_eq, ← hmin₁, ← hmin₀, abs_lt]
  exact ⟨by linarith [hle₀ t₁ ht₁, (abs_lt.mp (hclose t₁ ht₁)).1],
    by linarith [hle₁ t₀ ht₀, (abs_lt.mp (hclose t₀ ht₀)).2]⟩

private lemma tendsto_sInf_oneSidePTCoverageProb_atBot {b γ α : ℝ} (hb : 0 ≤ b)
    (hα0 : 0 < α) (hα1 : α < 1) :
    Tendsto (fun L ↦ sInf ((oneSidePTCoverageProb γ α L) '' Icc (-b) b)) atBot (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (tendsto_oneSidePTCoverageProb_left_atBot γ α 0)
    (fun L ↦ by
      obtain ⟨t₀, _, hmin, _⟩ := exists_min_oneSidePTCoverageProb (γ := γ) (α := α) hb L
      rw [← hmin]; exact (oneSidePTCoverageProb_pos hα0 hα1 L t₀).le)
    (fun L ↦ by
      obtain ⟨_, _, _, hle⟩ := exists_min_oneSidePTCoverageProb (γ := γ) (α := α) hb L
      have hbdd : BddBelow ((oneSidePTCoverageProb γ α L) '' Icc (-b) b) :=
        ⟨_, fun _ ⟨t, ht, h⟩ ↦ h ▸ hle t ht⟩
      exact csInf_le hbdd ⟨0, ⟨by linarith, hb⟩, rfl⟩)

private lemma tendsto_sInf_oneSidePTCoverageProb_atTop {b γ α : ℝ} (hb : 0 ≤ b) (hγ : 0 ≤ γ)
    (hα0 : 0 < α) (hα1 : α < 1) :
    Tendsto (fun L ↦ sInf ((oneSidePTCoverageProb γ α L) '' Icc (-b) b)) atTop (𝓝 1) := by
  have hs : ∀ d : ℝ, Tendsto (fun L : ℝ ↦ L - d) atTop atTop := fun d ↦ by
    simpa [sub_eq_add_neg] using tendsto_atTop_add_const_right (α := ℝ) atTop (-d) tendsto_id
  have hint_tend : Tendsto (fun L ↦ ∫ u, (1 - stdNormalCdf (L + √γ * u)) * stdNormalPdf u)
      atTop (𝓝 0) := by
    rw [show (fun L ↦ ∫ u, (1 - stdNormalCdf (L + √γ * u)) * stdNormalPdf u) =
        fun L ↦ 1 - ∫ u in univ, stdNormalCdf (L - (-(√γ * u))) * stdNormalPdf u by
      funext L
      have hint := integrable_stdNormalCdf_mul_pdf (h := fun u ↦ -(√γ * u)) (by fun_prop) L
      have hsub : 1 - ∫ u in univ, stdNormalCdf (L - (-(√γ * u))) * stdNormalPdf u =
          ∫ u, stdNormalPdf u - stdNormalCdf (L - (-(√γ * u))) * stdNormalPdf u := by
        rw [setIntegral_univ, ← integral_stdNormalPdf, ← integral_sub integrable_stdNormalPdf hint]
      rw [hsub]
      exact integral_congr_ae (ae_of_all _ fun u ↦ by simp only [sub_neg_eq_add]; ring)]
    simpa [setIntegral_univ, integral_stdNormalPdf] using (tendsto_const_nhds (x := (1 : ℝ))).sub
      (tendsto_setIntegral_stdNormalCdf_mul_pdf tendsto_stdNormalCdf_atTop hs univ
        (h := fun u ↦ -(√γ * u)) (by fun_prop))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le
    (by simpa using (tendsto_stdNormalCdf_atTop.comp (hs (γ / √(1 + γ) * b))).sub hint_tend)
    (tendsto_const_nhds (x := (1 : ℝ)))
    (fun L ↦ le_csInf ⟨_, ⟨0, ⟨by linarith, hb⟩, rfl⟩⟩ fun _ ⟨_, ht, h⟩ ↦
      h ▸ oneSidePTCoverageProb_ge_uniform hγ hα0 hα1 L ht)
    (fun L ↦ by
      obtain ⟨_, _, _, hle⟩ := exists_min_oneSidePTCoverageProb (γ := γ) (α := α) hb L
      have hbdd : BddBelow ((oneSidePTCoverageProb γ α L) '' Icc (-b) b) :=
        ⟨_, fun _ ⟨t, ht, h⟩ ↦ h ▸ hle t ht⟩
      exact (csInf_le hbdd ⟨0, ⟨by linarith, hb⟩, rfl⟩).trans
        (oneSidePTCoverageProb_lt_one hα0 hα1 L 0).le)

/-- Repaired one-sided pretest critical value $\hat{L}'_{\rm PT}(b, \zeta, \gamma, \alpha)$,
minimizing over $[-b, b]$ (Theorem `thm:oneside_PT`). -/
noncomputable def oneSidePTHalfLength (b ζ γ α : ℝ) : ℝ :=
  sInf {L : ℝ | 1 - ζ ≤ sInf ((oneSidePTCoverageProb γ α L) '' Icc (-b) b)}

theorem oneSidePTHalfLength_def (b ζ γ α : ℝ) :
    oneSidePTHalfLength b ζ γ α =
      sInf {L : ℝ | 1 - ζ ≤ sInf ((oneSidePTCoverageProb γ α L) '' Icc (-b) b)} := by rfl

/-- Repaired one-sided pretest lower confidence bound family
$\mathcal{I}'_{\rm PT}(b, \zeta) = (-\infty, \hat{L}'_{\rm PT} (1+\gamma)^{-1/2} \sigma_0]$
(Theorem `thm:oneside_PT`). -/
noncomputable def oneSidePTCI (σ₀ σ₁ α : ℝ) : ℝ → ℝ → ℝ → ℝ → Set ℝ :=
  fun b ζ _ _ ↦
    Iic (oneSidePTHalfLength b ζ (varianceRatio σ₀ σ₁) α *
      (1 + varianceRatio σ₀ σ₁) ^ (-(1 : ℝ) / 2) * σ₀)

theorem oneSidePTCI_def (σ₀ σ₁ α b ζ t₀ t₁ : ℝ) :
    oneSidePTCI σ₀ σ₁ α b ζ t₀ t₁ =
      Iic (oneSidePTHalfLength b ζ (varianceRatio σ₀ σ₁) α *
        (1 + varianceRatio σ₀ σ₁) ^ (-(1 : ℝ) / 2) * σ₀) := by rfl

/-- `oneSidePTHalfLength` solves $\min_{-b \le t \le b} P'_{\rm PT}(L, t) = 1 - \zeta$
(repaired Theorem `thm:oneside_PT`). -/
theorem sInf_oneSidePTCoverageProb_oneSidePTHalfLength {b ζ γ α : ℝ} (hb : 0 ≤ b)
    (hζ0 : 0 < ζ) (hζ1 : ζ < 1) (hγ : 0 ≤ γ) (hα0 : 0 < α) (hα1 : α < 1) :
    sInf ((oneSidePTCoverageProb γ α (oneSidePTHalfLength b ζ γ α)) '' Icc (-b) b) = 1 - ζ :=
  sInf_eq_root_of_ivt_real hζ0 hζ1 (continuous_sInf_oneSidePTCoverageProb hb)
    (strictMono_sInf_oneSidePTCoverageProb hb hα0 hα1)
    (tendsto_sInf_oneSidePTCoverageProb_atBot hb hα0 hα1)
    (tendsto_sInf_oneSidePTCoverageProb_atTop hb hγ hα0 hα1)

/-- Worst-case one-sided pretest coverage over $|\Delta / \sigma_0| \le b$ equals the minimum over
$t \in [-b, b]$ (repaired Theorem `thm:oneside_PT`). -/
theorem sInf_oneSidePTCoverageProb_eq {τ σ₀ σ₁ α b : ℝ} (h₀ : 0 < σ₀) (h₁ : 0 < σ₁)
    (hα0 : 0 < α) (hα1 : α < 1) (L : ℝ) :
    sInf {p : ℝ | ∃ Δ : ℝ, |Δ / σ₀| ≤ b ∧
      p = (bivariateLaw τ Δ σ₀ σ₁).real
        {x : ℝ × ℝ | ptEstimator x.1 x.2 σ₀ σ₁ α - τ ≤
          L * (1 + varianceRatio σ₀ σ₁) ^ (-(1 : ℝ) / 2) * σ₀}} =
      sInf ((oneSidePTCoverageProb (varianceRatio σ₀ σ₁) α L) '' Icc (-b) b) := by
  congr 1; ext p; simp only [mem_ofPred_eq, mem_image, mem_Icc]
  exact ⟨fun ⟨Δ, hΔ, h⟩ ↦ ⟨Δ / σ₀, abs_le.mp hΔ,
      h ▸ (measureReal_ptEstimator_le h₀ h₁ hα0 hα1 L).symm⟩,
    fun ⟨t, ht, h⟩ ↦ ⟨t * σ₀, by rw [mul_div_cancel_right₀ t h₀.ne']; exact abs_le.mpr ht,
      by rw [measureReal_ptEstimator_le h₀ h₁ hα0 hα1 L, mul_div_cancel_right₀ t h₀.ne', h]⟩⟩

/-- Repaired Theorem `thm:oneside_PT`: exact worst-case coverage over $t \in [-b, b]$ (attained on
$[-b, b]$), uniqueness of $\hat{L}'_{\rm PT}$, validity, monotonicity, and shortest-length
optimality of the pretest lower confidence bound. -/
theorem thm_oneside_PT {τ σ₀ σ₁ α b ζ : ℝ} (h₀ : 0 < σ₀) (h₁ : 0 < σ₁)
    (hα0 : 0 < α) (hα1 : α < 1) (hb : 0 ≤ b) (hζ0 : 0 < ζ) (hζ1 : ζ < 1) :
    (sInf {p : ℝ | ∃ Δ : ℝ, |Δ / σ₀| ≤ b ∧
        p = (bivariateLaw τ Δ σ₀ σ₁).real
          {x : ℝ × ℝ | ptEstimator x.1 x.2 σ₀ σ₁ α - τ ∈ oneSidePTCI σ₀ σ₁ α b ζ x.1 x.2}} =
        sInf ((oneSidePTCoverageProb (varianceRatio σ₀ σ₁) α
          (oneSidePTHalfLength b ζ (varianceRatio σ₀ σ₁) α)) '' Icc (-b) b) ∧
      sInf ((oneSidePTCoverageProb (varianceRatio σ₀ σ₁) α
          (oneSidePTHalfLength b ζ (varianceRatio σ₀ σ₁) α)) '' Icc (-b) b) = 1 - ζ ∧
      ∃ t₀ ∈ Icc (-b) b,
        oneSidePTCoverageProb (varianceRatio σ₀ σ₁) α
          (oneSidePTHalfLength b ζ (varianceRatio σ₀ σ₁) α) t₀ = 1 - ζ) ∧
    (∀ L : ℝ, sInf ((oneSidePTCoverageProb (varianceRatio σ₀ σ₁) α L) '' Icc (-b) b) = 1 - ζ →
      L = oneSidePTHalfLength b ζ (varianceRatio σ₀ σ₁) α) ∧
    IsValidCI τ σ₀ σ₁ b ζ (fun t₀ t₁ ↦ ptEstimator t₀ t₁ σ₀ σ₁ α) (oneSidePTCI σ₀ σ₁ α) ∧
    IsMonotoneCI (oneSidePTCI σ₀ σ₁ α) ∧
    (∀ c : ℝ,
      IsValidCI τ σ₀ σ₁ b ζ (fun t₀ t₁ ↦ ptEstimator t₀ t₁ σ₀ σ₁ α) (fun _ _ _ _ ↦ Iic c) →
      oneSidePTHalfLength b ζ (varianceRatio σ₀ σ₁) α *
        (1 + varianceRatio σ₀ σ₁) ^ (-(1 : ℝ) / 2) * σ₀ ≤ c) := by
  set γ := varianceRatio σ₀ σ₁; have hγ := varianceRatio_pos h₀ h₁
  have hroot := sInf_oneSidePTCoverageProb_oneSidePTHalfLength hb hζ0 hζ1 hγ.le hα0 hα1
  have hcov : sInf {p : ℝ | ∃ Δ : ℝ, |Δ / σ₀| ≤ b ∧
      p = (bivariateLaw τ Δ σ₀ σ₁).real
        {x : ℝ × ℝ | ptEstimator x.1 x.2 σ₀ σ₁ α - τ ∈ oneSidePTCI σ₀ σ₁ α b ζ x.1 x.2}} =
      sInf ((oneSidePTCoverageProb γ α (oneSidePTHalfLength b ζ γ α)) '' Icc (-b) b) := by
    simp only [oneSidePTCI_def, mem_Iic]; exact sInf_oneSidePTCoverageProb_eq h₀ h₁ hα0 hα1 _
  obtain ⟨tstar, htstar, hminstar, _⟩ :=
    exists_min_oneSidePTCoverageProb (γ := γ) (α := α) hb (oneSidePTHalfLength b ζ γ α)
  have hbd : ∀ {r : ℝ}, 0 ≤ r → ∀ L,
      0 < sInf ((oneSidePTCoverageProb γ α L) '' Icc (-r) r) ∧
        sInf ((oneSidePTCoverageProb γ α L) '' Icc (-r) r) < 1 := fun hr L ↦ by
    obtain ⟨t₀, _, hmin, _⟩ := exists_min_oneSidePTCoverageProb (γ := γ) (α := α) hr L
    rw [← hmin]
    exact ⟨oneSidePTCoverageProb_pos hα0 hα1 L t₀, oneSidePTCoverageProb_lt_one hα0 hα1 L t₀⟩
  refine ⟨⟨hcov, hroot, tstar, htstar, hminstar.trans hroot⟩,
    fun L hL ↦ (strictMono_sInf_oneSidePTCoverageProb hb hα0 hα1).injective (hL.trans hroot.symm),
    by rw [IsValidCI_def, hcov, hroot], ⟨?_, ?_⟩,
    fun c hvalid ↦ shortest_oneSide_of_strictMono h₀ h₁ hvalid
      (fun L ↦ sInf_oneSidePTCoverageProb_eq h₀ h₁ hα0 hα1 L) hroot
      (strictMono_sInf_oneSidePTCoverageProb hb hα0 hα1)⟩
  · intro _ _ _ b₁ b₂ hb₁ hbb'
    rw [oneSidePTCI_def, oneSidePTCI_def]; refine Iic_subset_Iic.mpr (mul_rpow_neg_half_le h₀ h₁ ?_)
    rw [oneSidePTHalfLength_def, oneSidePTHalfLength_def]
    refine sInf_superlevel_le (fun L ↦ (hbd hb₁ L).1) (fun L ↦ (hbd hb₁ L).2)
      (fun L ↦ (hbd (hb₁.trans hbb') L).1) (fun L ↦ (hbd (hb₁.trans hbb') L).2)
      (tendsto_sInf_oneSidePTCoverageProb_atBot hb₁ hα0 hα1)
      (tendsto_sInf_oneSidePTCoverageProb_atTop hb₁ hγ.le hα0 hα1)
      (tendsto_sInf_oneSidePTCoverageProb_atBot (hb₁.trans hbb') hα0 hα1)
      (tendsto_sInf_oneSidePTCoverageProb_atTop (hb₁.trans hbb') hγ.le hα0 hα1) fun L ↦ ?_
    obtain ⟨_, _, hmin, hle⟩ :=
      exists_min_oneSidePTCoverageProb (γ := γ) (α := α) (hb₁.trans hbb') L
    exact le_csInf ⟨_, ⟨0, ⟨by linarith, hb₁⟩, rfl⟩⟩
      fun _ ⟨t, ht, h⟩ ↦ h ▸ hmin ▸ hle t ⟨by linarith [ht.1], ht.2.trans hbb'⟩
  · intro _ _ b₀ ζ₁ ζ₂ hζ₂0 hζ₂₁ hζ₁1
    rw [oneSidePTCI_def, oneSidePTCI_def]; refine Iic_subset_Iic.mpr (mul_rpow_neg_half_le h₀ h₁ ?_)
    rw [oneSidePTHalfLength_def, oneSidePTHalfLength_def]
    by_cases hb₀ : 0 ≤ b₀
    · exact sInf_superlevel_le_of_le_zeta hζ₂0 hζ₂₁ hζ₁1
        (tendsto_sInf_oneSidePTCoverageProb_atBot hb₀ hα0 hα1)
        (tendsto_sInf_oneSidePTCoverageProb_atTop hb₀ hγ.le hα0 hα1)
    · have he : ∀ z, z < 1 →
          {L : ℝ | 1 - z ≤ sInf ((oneSidePTCoverageProb γ α L) '' Icc (-b₀) b₀)} = ∅ :=
        fun z hz ↦ by
        ext L; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_le]
        rw [Icc_eq_empty (by linarith), image_empty, Real.sInf_empty]; linarith
      rw [he ζ₁ hζ₁1, he ζ₂ (hζ₂₁.trans_lt hζ₁1)]

/-! ### Counterexample to the Nonnegative-`t` Restriction in `thm:oneside_PT` -/

/-- Exact derivative of `t ↦ oneSidePTCoverageProb γ α L t` at `t = 0`. -/
theorem hasDerivAt_oneSidePTCoverageProb_t_zero (γ α L : ℝ) :
    HasDerivAt (oneSidePTCoverageProb γ α L)
      (√(γ / (1 + γ)) * stdNormalPdf (stdNormalUpperQuantile (α / 2)) *
          (stdNormalCdf (L + √γ * stdNormalUpperQuantile (α / 2)) -
            stdNormalCdf (L - √γ * stdNormalUpperQuantile (α / 2))) -
        γ / √(1 + γ) *
          (stdNormalCdf (stdNormalUpperQuantile (α / 2)) -
            stdNormalCdf (-stdNormalUpperQuantile (α / 2))) *
          stdNormalPdf L) 0 := by
  set c := stdNormalUpperQuantile (α / 2); set a := √(γ / (1 + γ)); set b := γ / √(1 + γ)
  have hd := hasDerivAt_oneSideThreeTermCov_t c a b
    (h₁ := fun u ↦ -(√γ * u)) (h₂ := fun u ↦ -(√γ * u)) (by fun_prop) (by fun_prop) L 0
  rw [show (fun s ↦ oneSideThreeTermCov c a b (fun u ↦ -(√γ * u)) (fun u ↦ -(√γ * u)) L s) =
      oneSidePTCoverageProb γ α L from
    funext fun s ↦ (oneSidePTCoverageProb_eq_threeTerm γ α L s).symm] at hd
  refine hd.congr_deriv ?_
  rw [foldedNormalProb_def]
  simp only [mul_zero, add_zero, sub_zero, stdNormalPdf_neg, mul_neg, sub_neg_eq_add]
  rw [show L + -(√γ * c) = L - √γ * c by ring]; ring

/-- For every $\gamma > 0$ and $\alpha \in (0, 1)$, there exists $L \in \mathbb{R}$ where the
derivative of `oneSidePTCoverageProb γ α L` at $t = 0$ is strictly positive. -/
theorem exists_deriv_oneSidePTCoverageProb_zero_pos {γ α : ℝ} (hγ : 0 < γ)
    (hα0 : 0 < α) (hα1 : α < 1) :
    ∃ L : ℝ,
      0 < √(γ / (1 + γ)) * stdNormalPdf (stdNormalUpperQuantile (α / 2)) *
          (stdNormalCdf (L + √γ * stdNormalUpperQuantile (α / 2)) -
            stdNormalCdf (L - √γ * stdNormalUpperQuantile (α / 2))) -
        γ / √(1 + γ) *
          (stdNormalCdf (stdNormalUpperQuantile (α / 2)) -
            stdNormalCdf (-stdNormalUpperQuantile (α / 2))) *
          stdNormalPdf L := by
  set c := stdNormalUpperQuantile (α / 2); set a := √(γ / (1 + γ))
  set b := γ / √(1 + γ); set δ := √γ * c
  have hc := stdNormalUpperQuantile_half_pos hα0 hα1
  have ha : 0 < a := Real.sqrt_pos.mpr (by positivity)
  have hδ : 0 < δ := mul_pos (Real.sqrt_pos.mpr hγ) hc
  have hφc := stdNormalPdf_pos c
  set K := b * (stdNormalCdf c - stdNormalCdf (-c)) / (a * stdNormalPdf c * (δ / 2))
  set L := max δ ((2 / δ) * (K + δ ^ 2 / 8))
  refine ⟨L, ?_⟩
  have hL_ge : δ ≤ L := le_max_left _ _
  have hL_exp : K ≤ δ / 2 * L - δ ^ 2 / 8 := by
    have h3 := mul_le_mul_of_nonneg_left (le_max_right δ ((2 / δ) * (K + δ ^ 2 / 8)))
      (show 0 ≤ δ / 2 by positivity)
    rw [show δ / 2 * ((2 / δ) * (K + δ ^ 2 / 8)) = K + δ ^ 2 / 8 by field_simp] at h3; linarith
  obtain ⟨ξ, hξ, hξ_eq⟩ := exists_hasDerivAt_eq_slope stdNormalCdf stdNormalPdf
    (by linarith : L - δ < L - δ / 2) continuous_stdNormalCdf.continuousOn
    (fun x _ ↦ hasDerivAt_stdNormalCdf x)
  have hξ_pdf : stdNormalPdf (L - δ / 2) < stdNormalPdf ξ := stdNormalPdf_lt_of_abs_lt <| by
    rw [abs_of_pos (by linarith [hξ.1]), abs_of_pos (by linarith)]; exact hξ.2
  have hcdf_lb : δ / 2 * stdNormalPdf (L - δ / 2) <
      stdNormalCdf (L + δ) - stdNormalCdf (L - δ) := by
    have hslope : δ / 2 * stdNormalPdf ξ = stdNormalCdf (L - δ / 2) - stdNormalCdf (L - δ) := by
      rw [hξ_eq, show L - δ / 2 - (L - δ) = δ / 2 by ring]; field_simp
    linarith [mul_lt_mul_of_pos_left hξ_pdf (show 0 < δ / 2 by positivity),
      strictMono_stdNormalCdf (show L - δ / 2 < L + δ by linarith)]
  have hpdf_ratio : stdNormalPdf (L - δ / 2) = stdNormalPdf L * Real.exp (δ / 2 * L - δ ^ 2 / 8) :=
    by simp only [stdNormalPdf_def, gaussianPDFReal, sub_zero, NNReal.coe_one, mul_one]
       rw [mul_assoc, ← Real.exp_add]; congr 2; ring
  have hdenom : 0 < a * stdNormalPdf c * (δ / 2) := by positivity
  have h1 : b * (stdNormalCdf c - stdNormalCdf (-c)) * stdNormalPdf L <
      a * stdNormalPdf c * (δ / 2 * stdNormalPdf (L - δ / 2)) := by
    rw [hpdf_ratio, show b * (stdNormalCdf c - stdNormalCdf (-c)) =
      K * (a * stdNormalPdf c * (δ / 2)) by dsimp only [K]; field_simp]
    linarith [mul_lt_mul_of_pos_right (show K < Real.exp (δ / 2 * L - δ ^ 2 / 8) by
      linarith [Real.add_one_le_exp (δ / 2 * L - δ ^ 2 / 8)]) (mul_pos hdenom (stdNormalPdf_pos L))]
  linarith [mul_lt_mul_of_pos_left hcdf_lb (mul_pos ha hφc)]

/-- Counterexample to the `[0, b]` minimization in Theorem `thm:oneside_PT` (`arXiv:2602.16310v1`):
for any $\sigma_0, \sigma_1 > 0$, $\alpha \in (0, 1)$, and $\tau \in \mathbb{R}$, there exist
$b > 0$, $\zeta \in (0, 1)$, and $L_{\rm pos} \in \mathbb{R}$ solving the `[0, b]` equation whose
coverage at $t = -b$ falls strictly below $1 - \zeta$, violating `IsValidCI` and strictly
underestimating `oneSidePTHalfLength`. -/
theorem oneSidePT_nonneg_min_counterexample {τ σ₀ σ₁ α : ℝ} (h₀ : 0 < σ₀) (h₁ : 0 < σ₁)
    (hα0 : 0 < α) (hα1 : α < 1) :
    ∃ b ζ L_pos : ℝ,
      0 < b ∧ 0 < ζ ∧ ζ < 1 ∧
      sInf ((oneSidePTCoverageProb (varianceRatio σ₀ σ₁) α L_pos) '' Icc 0 b) = 1 - ζ ∧
      oneSidePTCoverageProb (varianceRatio σ₀ σ₁) α L_pos (-b) < 1 - ζ ∧
      ¬ IsValidCI τ σ₀ σ₁ b ζ (fun a d ↦ ptEstimator a d σ₀ σ₁ α)
          (fun _ _ _ _ ↦ Iic (L_pos * (1 + varianceRatio σ₀ σ₁) ^ (-(1 : ℝ) / 2) * σ₀)) ∧
      L_pos < oneSidePTHalfLength b ζ (varianceRatio σ₀ σ₁) α := by
  set γ := varianceRatio σ₀ σ₁; have hγ := varianceRatio_pos h₀ h₁
  obtain ⟨L_pos, hd_pos⟩ := exists_deriv_oneSidePTCoverageProb_zero_pos hγ hα0 hα1
  set f : ℝ → ℝ := oneSidePTCoverageProb γ α L_pos
  have hev : ∀ᶠ t : ℝ in 𝓝[≠] 0, 0 < t⁻¹ * (f t - f 0) := by
    filter_upwards [(hasDerivAt_iff_tendsto_slope_zero.mp
      (hasDerivAt_oneSidePTCoverageProb_t_zero γ α L_pos)).eventually (Ioi_mem_nhds hd_pos)]
      with t ht; simpa [smul_eq_mul, zero_add] using ht
  obtain ⟨δ, hδpos, hδ⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp hev)
  set b := δ / 2 with hb_def; have hb_pos : 0 < b := by positivity
  set ζ := 1 - f 0
  have hζ0 : 0 < ζ := by linarith [oneSidePTCoverageProb_lt_one (γ := γ) hα0 hα1 L_pos 0]
  have hζ1 : ζ < 1 := by linarith [oneSidePTCoverageProb_pos (γ := γ) hα0 hα1 L_pos 0]
  have hge0 : ∀ t ∈ Icc 0 b, f 0 ≤ f t := fun t ht ↦ by
    rcases ht.1.eq_or_lt with rfl | htpos
    · exact le_rfl
    · have := hδ (by rw [Real.dist_eq, sub_zero, abs_of_pos htpos]; linarith [ht.2, hb_def])
        htpos.ne'
      by_contra hlt; push Not at hlt
      linarith [mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr ht.1) (by linarith : f t - f 0 ≤ 0)]
  have hsInf_pos : sInf (f '' Icc 0 b) = 1 - ζ := by
    rw [show 1 - ζ = f 0 by linarith]
    exact le_antisymm
      (csInf_le ⟨f 0, fun _ ⟨t, ht, h⟩ ↦ h ▸ hge0 t ht⟩ ⟨0, ⟨le_rfl, hb_pos.le⟩, rfl⟩)
      (le_csInf ⟨f 0, ⟨0, ⟨le_rfl, hb_pos.le⟩, rfl⟩⟩ fun _ ⟨t, ht, h⟩ ↦ h ▸ hge0 t ht)
  have hneg_lt : f (-b) < 1 - ζ := by
    rw [show 1 - ζ = f 0 by linarith]
    have := hδ (by rw [Real.dist_eq, sub_zero, abs_neg, abs_of_pos hb_pos]; linarith [hb_def])
      (neg_ne_zero.mpr hb_pos.ne')
    by_contra hge; push Not at hge
    linarith [mul_nonpos_of_nonpos_of_nonneg (inv_lt_zero.mpr (by linarith : -b < 0)).le
      (by linarith : 0 ≤ f (-b) - f 0)]
  obtain ⟨t₀, _, _, hle⟩ := exists_min_oneSidePTCoverageProb (γ := γ) (α := α) hb_pos.le L_pos
  have hle_neg : sInf (f '' Icc (-b) b) ≤ f (-b) :=
    csInf_le ⟨f t₀, fun _ ⟨t, ht, h⟩ ↦ h ▸ hle t ht⟩ ⟨-b, ⟨le_rfl, by linarith⟩, rfl⟩
  refine ⟨b, ζ, L_pos, hb_pos, hζ0, hζ1, hsInf_pos, hneg_lt, fun hvalid ↦ ?_, ?_⟩
  · rw [isValidCI_Iic_iff (r := fun _ _ ↦ L_pos * (1 + γ) ^ (-(1 : ℝ) / 2) * σ₀),
      sInf_oneSidePTCoverageProb_eq h₀ h₁ hα0 hα1 L_pos] at hvalid; linarith
  · refine (strictMono_sInf_oneSidePTCoverageProb (γ := γ) hb_pos.le hα0 hα1).lt_iff_lt.mp ?_
    rw [sInf_oneSidePTCoverageProb_oneSidePTHalfLength hb_pos.le hζ0 hζ1 hγ.le hα0 hα1]; linarith

/-- Concrete instance of `oneSidePT_nonneg_min_counterexample` at
$\tau = 0, \sigma_0 = 1, \sigma_1 = 1, \alpha = 1/2$. -/
theorem oneSidePT_nonneg_min_counterexample_concrete :
    ∃ b ζ L_pos : ℝ,
      0 < b ∧ 0 < ζ ∧ ζ < 1 ∧
      sInf ((oneSidePTCoverageProb (varianceRatio 1 1) (1 / 2) L_pos) '' Icc 0 b) = 1 - ζ ∧
      oneSidePTCoverageProb (varianceRatio 1 1) (1 / 2) L_pos (-b) < 1 - ζ ∧
      ¬ IsValidCI 0 1 1 b ζ (fun a d ↦ ptEstimator a d 1 1 (1 / 2))
          (fun _ _ _ _ ↦ Iic (L_pos * (1 + varianceRatio 1 1) ^ (-(1 : ℝ) / 2) * 1)) ∧
      L_pos < oneSidePTHalfLength b ζ (varianceRatio 1 1) (1 / 2) :=
  oneSidePT_nonneg_min_counterexample one_pos one_pos (by norm_num) (by norm_num)

/-! ### Theorem `thm:oneside_ST`: Soft-Thresholding Lower Confidence Bound -/

/-- Explicit one-sided soft-thresholding coverage probability formula (Theorem `thm:oneside_ST`). -/
noncomputable def oneSideSTCoverageProb (γ α L t : ℝ) : ℝ :=
  let c := stdNormalUpperQuantile (α / 2)
  let a := √(γ / (1 + γ))
  (stdNormalCdf (c - a * t) - stdNormalCdf (-c - a * t)) *
      stdNormalCdf (L - γ / √(1 + γ) * t) +
    (∫ u in Iic (-c - a * t), stdNormalCdf (L + √γ * (u + c)) * stdNormalPdf u) +
    (∫ u in Ici (c - a * t), stdNormalCdf (L + √γ * (u - c)) * stdNormalPdf u)

theorem oneSideSTCoverageProb_def (γ α L t : ℝ) :
    oneSideSTCoverageProb γ α L t =
      (stdNormalCdf (stdNormalUpperQuantile (α / 2) - √(γ / (1 + γ)) * t) -
        stdNormalCdf (-stdNormalUpperQuantile (α / 2) - √(γ / (1 + γ)) * t)) *
        stdNormalCdf (L - γ / √(1 + γ) * t) +
      (∫ u in Iic (-stdNormalUpperQuantile (α / 2) - √(γ / (1 + γ)) * t),
        stdNormalCdf (L + √γ * (u + stdNormalUpperQuantile (α / 2))) * stdNormalPdf u) +
      (∫ u in Ici (stdNormalUpperQuantile (α / 2) - √(γ / (1 + γ)) * t),
        stdNormalCdf (L + √γ * (u - stdNormalUpperQuantile (α / 2))) * stdNormalPdf u) := by rfl

private lemma oneSideSTCoverageProb_eq_threeTerm (γ α L t : ℝ) :
    oneSideSTCoverageProb γ α L t =
      oneSideThreeTermCov (stdNormalUpperQuantile (α / 2)) (√(γ / (1 + γ))) (γ / √(1 + γ))
        (fun u ↦ -(√γ * (u + stdNormalUpperQuantile (α / 2))))
        (fun u ↦ -(√γ * (u - stdNormalUpperQuantile (α / 2)))) L t := by
  simp only [oneSideSTCoverageProb, oneSideThreeTermCov, foldedNormalProb_def, sub_neg_eq_add]

/-- Exact finite-sample one-sided soft-thresholding coverage probability equals
`oneSideSTCoverageProb γ α L (Δ / σ₀)` for every $L \in \mathbb{R}$ (Theorem `thm:oneside_ST`). -/
theorem measureReal_stEstimator_le {τ Δ σ₀ σ₁ α : ℝ} (h₀ : 0 < σ₀) (h₁ : 0 < σ₁)
    (hα0 : 0 < α) (hα1 : α < 1) (L : ℝ) :
    (bivariateLaw τ Δ σ₀ σ₁).real
      {x : ℝ × ℝ | stEstimator x.1 x.2 σ₀ σ₁ α - τ ≤
        L * (1 + varianceRatio σ₀ σ₁) ^ (-(1 : ℝ) / 2) * σ₀} =
      oneSideSTCoverageProb (varianceRatio σ₀ σ₁) α L (Δ / σ₀) := by
  set γ := varianceRatio σ₀ σ₁; set t := Δ / σ₀
  set c := stdNormalUpperQuantile (α / 2); set a := √(γ / (1 + γ))
  have hγ := varianceRatio_pos h₀ h₁; have hc := stdNormalUpperQuantile_half_pos hα0 hα1
  have h1γ : 0 < √(1 + γ) := Real.sqrt_pos.mpr (by linarith)
  let f : ℝ → ℝ := fun u ↦
    if |u + a * t| ≤ c then γ / √(1 + γ) * t else -(√γ * (u - c * SignType.sign (u + a * t)))
  rw [oneSideSTCoverageProb_eq_threeTerm]
  refine measureReal_oneSideThreeTerm_of_hasLaw (f := f) h₀ h₁ hc L
    (measurable_stRepMap' Δ σ₀ σ₁ α)
    (Measurable.ite (measurableSet_le (continuous_abs.measurable.comp
      (measurable_id.add measurable_const)) measurable_const) measurable_const
      (measurable_const.mul (measurable_id.sub (measurable_const.mul
        (measurable_sign_real'.comp (measurable_id.add measurable_const))))).neg)
    (hasLaw_stEstimator_sub h₀ h₁) (fun z ↦ ?_)
    (fun u hu ↦ by
      have habs : |u + a * t| ≤ c := abs_le.mpr ⟨by linarith [hu.1], by linarith [hu.2]⟩
      simp only [f, habs, ↓reduceIte]; rfl)
    (fun u hu ↦ by
      have hn : ¬ |u + a * t| ≤ c := by rw [abs_le]; push Not; intro _; linarith [mem_Iio.mp hu]
      have hs : (SignType.sign (u + a * t) : ℝ) = -1 := by
        rw [sign_neg (by linarith [mem_Iio.mp hu, hc])]; norm_num
      simp only [f, hn, ↓reduceIte, hs]; ring)
    (fun u hu ↦ by
      have hn : ¬ |u + a * t| ≤ c := by rw [abs_le]; push Not; intro _; linarith [mem_Ioi.mp hu]
      have hs : (SignType.sign (u + a * t) : ℝ) = 1 := by
        rw [sign_pos (by linarith [mem_Ioi.mp hu, hc])]; norm_num
      simp only [f, hn, ↓reduceIte, hs]; ring)
  rw [stRepMap_def]; dsimp only [f]; split_ifs
  · dsimp only [t, γ]; field_simp; ring_nf; rw [Real.sq_sqrt (by linarith)]; ring
  · have hprod : √(1 + γ) * a = √γ := by
      dsimp only [a]; rw [Real.sqrt_div hγ.le, mul_div_cancel₀ _ h1γ.ne']
    set d := z.2 - c * SignType.sign (z.2 + a * t)
    calc √(1 + γ) / σ₀ * (σ₀ / √(1 + γ) * z.1 + -(a * σ₀ * d))
        = z.1 - (√(1 + γ) * a) * d := by field_simp; ring
      _ = z.1 + -(√γ * d) := by rw [hprod]; ring

/-- Exact derivative of $t \mapsto \text{oneSideSTCoverageProb}\,\gamma\,\alpha\,L\,t$: all four
boundary terms cancel identically (Theorem `thm:oneside_ST`). -/
theorem hasDerivAt_oneSideSTCoverageProb_t {γ : ℝ} (hγ : 0 < γ) (α L t : ℝ) :
    HasDerivAt (fun s ↦ oneSideSTCoverageProb γ α L s)
      (-(γ / √(1 + γ)) *
        (stdNormalCdf (stdNormalUpperQuantile (α / 2) - √(γ / (1 + γ)) * t) -
          stdNormalCdf (-stdNormalUpperQuantile (α / 2) - √(γ / (1 + γ)) * t)) *
        stdNormalPdf (L - γ / √(1 + γ) * t)) t := by
  set c := stdNormalUpperQuantile (α / 2); set a := √(γ / (1 + γ)); set b := γ / √(1 + γ)
  have hsa : √γ * a = b := by
    dsimp only [a, b]; rw [Real.sqrt_div hγ.le, ← mul_div_assoc, Real.mul_self_sqrt hγ.le]
  have hd := hasDerivAt_oneSideThreeTermCov_t c a b
    (h₁ := fun u ↦ -(√γ * (u + c))) (h₂ := fun u ↦ -(√γ * (u - c)))
    (by fun_prop) (by fun_prop) L t
  rw [show (fun s ↦ oneSideThreeTermCov c a b
      (fun u ↦ -(√γ * (u + c))) (fun u ↦ -(√γ * (u - c))) L s) =
      fun s ↦ oneSideSTCoverageProb γ α L s from
    funext fun s ↦ (oneSideSTCoverageProb_eq_threeTerm γ α L s).symm] at hd
  refine hd.congr_deriv ?_
  rw [show L - -(√γ * (-c - a * t + c)) = L - b * t by rw [← hsa]; ring,
    show L - -(√γ * (c - a * t - c)) = L - b * t by rw [← hsa]; ring,
    show stdNormalPdf (-c - a * t) = stdNormalPdf (c + a * t) by
      rw [← stdNormalPdf_neg]; congr 1; ring,
    foldedNormalProb_def]; ring

/-- $t \mapsto \text{oneSideSTCoverageProb}\,\gamma\,\alpha\,L\,t$ is strictly decreasing on all of
$\mathbb{R}$ for every $L \in \mathbb{R}$, $\gamma > 0$, $\alpha \in (0, 1)$
(Theorem `thm:oneside_ST`). -/
theorem strictAnti_oneSideSTCoverageProb_right {γ α : ℝ} (hγ : 0 < γ)
    (hα0 : 0 < α) (hα1 : α < 1) (L : ℝ) :
    StrictAnti (oneSideSTCoverageProb γ α L) := by
  have hc := stdNormalUpperQuantile_half_pos hα0 hα1
  refine strictAnti_of_deriv_neg fun t ↦ ?_
  rw [(hasDerivAt_oneSideSTCoverageProb_t hγ α L t).deriv]
  have hb : 0 < γ / √(1 + γ) := by positivity
  have hcdf : 0 < stdNormalCdf (stdNormalUpperQuantile (α / 2) - √(γ / (1 + γ)) * t) -
      stdNormalCdf (-stdNormalUpperQuantile (α / 2) - √(γ / (1 + γ)) * t) := by
    linarith [strictMono_stdNormalCdf (by linarith :
      -stdNormalUpperQuantile (α / 2) - √(γ / (1 + γ)) * t <
        stdNormalUpperQuantile (α / 2) - √(γ / (1 + γ)) * t)]
  nlinarith [mul_pos hb hcdf, stdNormalPdf_pos (L - γ / √(1 + γ) * t)]

/-- `oneSideSTCoverageProb` is strictly positive for $\alpha \in (0, 1)$. -/
theorem oneSideSTCoverageProb_pos {γ α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (L t : ℝ) :
    0 < oneSideSTCoverageProb γ α L t :=
  oneSideSTCoverageProb_eq_threeTerm γ α L t ▸
    oneSideThreeTermCov_pos (stdNormalUpperQuantile_half_pos hα0 hα1) L t

/-- `oneSideSTCoverageProb` is strictly less than $1$ for $\alpha \in (0, 1)$. -/
theorem oneSideSTCoverageProb_lt_one {γ α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (L t : ℝ) :
    oneSideSTCoverageProb γ α L t < 1 :=
  oneSideSTCoverageProb_eq_threeTerm γ α L t ▸ oneSideThreeTermCov_lt_one
    (stdNormalUpperQuantile_half_pos hα0 hα1) (by fun_prop) (by fun_prop) L t

/-- Joint continuity of `oneSideSTCoverageProb γ α` in $(L, t)$. -/
theorem continuous_oneSideSTCoverageProb (γ α : ℝ) :
    Continuous (fun p : ℝ × ℝ ↦ oneSideSTCoverageProb γ α p.1 p.2) :=
  (funext fun p : ℝ × ℝ ↦ (oneSideSTCoverageProb_eq_threeTerm γ α p.1 p.2).symm) ▸
    continuous_oneSideThreeTermCov _ _ _ (by fun_prop) (by fun_prop)

/-- `L ↦ oneSideSTCoverageProb γ α L t` is strictly increasing on $\mathbb{R}$. -/
theorem strictMono_oneSideSTCoverageProb_left {γ α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (t : ℝ) :
    StrictMono (fun L ↦ oneSideSTCoverageProb γ α L t) :=
  (funext fun L ↦ (oneSideSTCoverageProb_eq_threeTerm γ α L t).symm) ▸
    strictMono_oneSideThreeTermCov_left (stdNormalUpperQuantile_half_pos hα0 hα1)
      (by fun_prop) (by fun_prop) t

/-- `oneSideSTCoverageProb γ α L t → 0` as $L \to -\infty$. -/
theorem tendsto_oneSideSTCoverageProb_left_atBot (γ α t : ℝ) :
    Tendsto (fun L ↦ oneSideSTCoverageProb γ α L t) atBot (𝓝 0) :=
  (funext fun L ↦ (oneSideSTCoverageProb_eq_threeTerm γ α L t).symm) ▸
    tendsto_oneSideThreeTermCov_left_atBot (by fun_prop) (by fun_prop) t

/-- `oneSideSTCoverageProb γ α L t → 1` as $L \to +\infty$. -/
theorem tendsto_oneSideSTCoverageProb_left_atTop {γ α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (t : ℝ) :
    Tendsto (fun L ↦ oneSideSTCoverageProb γ α L t) atTop (𝓝 1) :=
  (funext fun L ↦ (oneSideSTCoverageProb_eq_threeTerm γ α L t).symm) ▸
    tendsto_oneSideThreeTermCov_left_atTop (stdNormalUpperQuantile_half_pos hα0 hα1)
      (by fun_prop) (by fun_prop) t

/-- One-sided soft-thresholding critical value $\hat{L}'_{\rm ST}(b, \zeta, \gamma, \alpha)$
(Theorem `thm:oneside_ST`). -/
noncomputable def oneSideSTHalfLength (b ζ γ α : ℝ) : ℝ :=
  sInf {L : ℝ | 1 - ζ ≤ oneSideSTCoverageProb γ α L b}

theorem oneSideSTHalfLength_def (b ζ γ α : ℝ) :
    oneSideSTHalfLength b ζ γ α =
      sInf {L : ℝ | 1 - ζ ≤ oneSideSTCoverageProb γ α L b} := by rfl

/-- One-sided soft-thresholding lower confidence bound family
$\mathcal{I}'_{\rm ST}(b, \zeta) = (-\infty, \hat{L}'_{\rm ST} (1+\gamma)^{-1/2} \sigma_0]$
(Theorem `thm:oneside_ST`). -/
noncomputable def oneSideSTCI (σ₀ σ₁ α : ℝ) : ℝ → ℝ → ℝ → ℝ → Set ℝ :=
  fun b ζ _ _ ↦
    Iic (oneSideSTHalfLength b ζ (varianceRatio σ₀ σ₁) α *
      (1 + varianceRatio σ₀ σ₁) ^ (-(1 : ℝ) / 2) * σ₀)

theorem oneSideSTCI_def (σ₀ σ₁ α b ζ t₀ t₁ : ℝ) :
    oneSideSTCI σ₀ σ₁ α b ζ t₀ t₁ =
      Iic (oneSideSTHalfLength b ζ (varianceRatio σ₀ σ₁) α *
        (1 + varianceRatio σ₀ σ₁) ^ (-(1 : ℝ) / 2) * σ₀) := by rfl

/-- `oneSideSTHalfLength` solves `oneSideSTCoverageProb γ α L b = 1 - ζ`
(Theorem `thm:oneside_ST`). -/
theorem oneSideSTCoverageProb_oneSideSTHalfLength {b ζ γ α : ℝ}
    (hζ0 : 0 < ζ) (hζ1 : ζ < 1) (hα0 : 0 < α) (hα1 : α < 1) :
    oneSideSTCoverageProb γ α (oneSideSTHalfLength b ζ γ α) b = 1 - ζ :=
  sInf_eq_root_of_ivt_real hζ0 hζ1
    ((continuous_oneSideSTCoverageProb γ α).comp (continuous_id.prodMk continuous_const))
    (strictMono_oneSideSTCoverageProb_left hα0 hα1 b)
    (tendsto_oneSideSTCoverageProb_left_atBot γ α b)
    (tendsto_oneSideSTCoverageProb_left_atTop hα0 hα1 b)

/-- Worst-case one-sided soft-thresholding coverage over $|\Delta / \sigma_0| \le b$ is attained
at $\Delta / \sigma_0 = b$ (Theorem `thm:oneside_ST`). -/
theorem sInf_oneSideSTCoverageProb_eq {τ σ₀ σ₁ α b : ℝ} (h₀ : 0 < σ₀) (h₁ : 0 < σ₁)
    (hα0 : 0 < α) (hα1 : α < 1) (hb : 0 ≤ b) (L : ℝ) :
    sInf {p : ℝ | ∃ Δ : ℝ, |Δ / σ₀| ≤ b ∧
      p = (bivariateLaw τ Δ σ₀ σ₁).real
        {x : ℝ × ℝ | stEstimator x.1 x.2 σ₀ σ₁ α - τ ≤
          L * (1 + varianceRatio σ₀ σ₁) ^ (-(1 : ℝ) / 2) * σ₀}} =
      oneSideSTCoverageProb (varianceRatio σ₀ σ₁) α L b :=
  sInf_oneSide_eq_at_b (est := fun t₀ t₁ ↦ stEstimator t₀ t₁ σ₀ σ₁ α)
    (P := oneSideSTCoverageProb (varianceRatio σ₀ σ₁) α L) h₀ hb
    (fun _ ↦ measureReal_stEstimator_le h₀ h₁ hα0 hα1 L)
    fun _ ht ↦ (strictAnti_oneSideSTCoverageProb_right (varianceRatio_pos h₀ h₁)
      hα0 hα1 L).antitone ht

/-- Theorem `thm:oneside_ST`: strict antitone monotonicity of one-sided soft-thresholding coverage
in $\Delta$, exact worst-case coverage at $\Delta / \sigma_0 = b$, uniqueness of
$\hat{L}'_{\rm ST}$, validity, monotonicity, and shortest-length optimality. -/
theorem thm_oneside_ST {τ σ₀ σ₁ α b ζ : ℝ} (h₀ : 0 < σ₀) (h₁ : 0 < σ₁)
    (hα0 : 0 < α) (hα1 : α < 1) (hb : 0 ≤ b) (hζ0 : 0 < ζ) (hζ1 : ζ < 1) :
    (∀ L : ℝ, StrictAnti (fun Δ : ℝ ↦ (bivariateLaw τ Δ σ₀ σ₁).real
      {x : ℝ × ℝ | stEstimator x.1 x.2 σ₀ σ₁ α - τ ≤
        L * (1 + varianceRatio σ₀ σ₁) ^ (-(1 : ℝ) / 2) * σ₀})) ∧
    (sInf {p : ℝ | ∃ Δ : ℝ, |Δ / σ₀| ≤ b ∧
        p = (bivariateLaw τ Δ σ₀ σ₁).real
          {x : ℝ × ℝ | stEstimator x.1 x.2 σ₀ σ₁ α - τ ∈ oneSideSTCI σ₀ σ₁ α b ζ x.1 x.2}} =
        oneSideSTCoverageProb (varianceRatio σ₀ σ₁) α
          (oneSideSTHalfLength b ζ (varianceRatio σ₀ σ₁) α) b ∧
      oneSideSTCoverageProb (varianceRatio σ₀ σ₁) α
        (oneSideSTHalfLength b ζ (varianceRatio σ₀ σ₁) α) b = 1 - ζ) ∧
    (∀ L : ℝ, oneSideSTCoverageProb (varianceRatio σ₀ σ₁) α L b = 1 - ζ →
      L = oneSideSTHalfLength b ζ (varianceRatio σ₀ σ₁) α) ∧
    IsValidCI τ σ₀ σ₁ b ζ (fun t₀ t₁ ↦ stEstimator t₀ t₁ σ₀ σ₁ α) (oneSideSTCI σ₀ σ₁ α) ∧
    IsMonotoneCI (oneSideSTCI σ₀ σ₁ α) ∧
    (∀ c : ℝ,
      IsValidCI τ σ₀ σ₁ b ζ (fun t₀ t₁ ↦ stEstimator t₀ t₁ σ₀ σ₁ α) (fun _ _ _ _ ↦ Iic c) →
      oneSideSTHalfLength b ζ (varianceRatio σ₀ σ₁) α *
        (1 + varianceRatio σ₀ σ₁) ^ (-(1 : ℝ) / 2) * σ₀ ≤ c) := by
  set γ := varianceRatio σ₀ σ₁; have hγ := varianceRatio_pos h₀ h₁
  have hroot := oneSideSTCoverageProb_oneSideSTHalfLength (b := b) (γ := γ) hζ0 hζ1 hα0 hα1
  have hcov : sInf {p : ℝ | ∃ Δ : ℝ, |Δ / σ₀| ≤ b ∧
      p = (bivariateLaw τ Δ σ₀ σ₁).real
        {x : ℝ × ℝ | stEstimator x.1 x.2 σ₀ σ₁ α - τ ∈ oneSideSTCI σ₀ σ₁ α b ζ x.1 x.2}} =
      oneSideSTCoverageProb γ α (oneSideSTHalfLength b ζ γ α) b := by
    simp only [oneSideSTCI_def, mem_Iic]; exact sInf_oneSideSTCoverageProb_eq h₀ h₁ hα0 hα1 hb _
  refine ⟨fun L Δ₁ Δ₂ hlt ↦ ?_, ⟨hcov, hroot⟩,
    fun L hL ↦ (strictMono_oneSideSTCoverageProb_left hα0 hα1 b).injective (hL.trans hroot.symm),
    by rw [IsValidCI_def, hcov, hroot], ⟨?_, ?_⟩,
    fun c hvalid ↦ shortest_oneSide_of_strictMono h₀ h₁ hvalid
      (fun L ↦ sInf_oneSideSTCoverageProb_eq h₀ h₁ hα0 hα1 hb L) hroot
      (strictMono_oneSideSTCoverageProb_left hα0 hα1 b)⟩
  · dsimp only
    rw [measureReal_stEstimator_le h₀ h₁ hα0 hα1 L, measureReal_stEstimator_le h₀ h₁ hα0 hα1 L]
    exact strictAnti_oneSideSTCoverageProb_right hγ hα0 hα1 L (div_lt_div_of_pos_right hlt h₀)
  · intro _ _ _ b₁ b₂ _ hbb'
    rw [oneSideSTCI_def, oneSideSTCI_def]; refine Iic_subset_Iic.mpr (mul_rpow_neg_half_le h₀ h₁ ?_)
    rw [oneSideSTHalfLength_def, oneSideSTHalfLength_def]
    exact sInf_superlevel_le
      (fun L ↦ oneSideSTCoverageProb_pos hα0 hα1 L b₁)
      (fun L ↦ oneSideSTCoverageProb_lt_one hα0 hα1 L b₁)
      (fun L ↦ oneSideSTCoverageProb_pos hα0 hα1 L b₂)
      (fun L ↦ oneSideSTCoverageProb_lt_one hα0 hα1 L b₂)
      (tendsto_oneSideSTCoverageProb_left_atBot γ α b₁)
      (tendsto_oneSideSTCoverageProb_left_atTop hα0 hα1 b₁)
      (tendsto_oneSideSTCoverageProb_left_atBot γ α b₂)
      (tendsto_oneSideSTCoverageProb_left_atTop hα0 hα1 b₂)
      fun L ↦ (strictAnti_oneSideSTCoverageProb_right hγ hα0 hα1 L).antitone hbb'
  · intro _ _ b₀ ζ₁ ζ₂ hζ₂0 hζ₂₁ hζ₁1
    rw [oneSideSTCI_def, oneSideSTCI_def]; refine Iic_subset_Iic.mpr (mul_rpow_neg_half_le h₀ h₁ ?_)
    rw [oneSideSTHalfLength_def, oneSideSTHalfLength_def]
    exact sInf_superlevel_le_of_le_zeta hζ₂0 hζ₂₁ hζ₁1
      (tendsto_oneSideSTCoverageProb_left_atBot γ α b₀)
      (tendsto_oneSideSTCoverageProb_left_atTop hα0 hα1 b₀)

end Papers.arxiv_2602_16310
