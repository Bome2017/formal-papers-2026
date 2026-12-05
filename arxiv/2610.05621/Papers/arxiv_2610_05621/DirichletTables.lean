module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roberto Vila, Felipe Quintino, "Exact
   finite-sample bias, variance, and MSE of normalized scale-invariant inequality indices under
   Gamma mixture models", arXiv:2610.05621, https://arxiv.org/abs/2610.05621. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Euclidean.BallIntersection
public import Papers.arxiv_2610_05621.PopulationAndBias
public import Papers.arxiv_2610_05621.TableIndices
public import TauCeti.Analysis.SpecialFunctions.Gamma.Real
public import TauCeti.Analysis.SpecialFunctions.IncompleteBeta.Basic
public import TauCeti.Probability.Distributions.Dirichlet.Density

import Mathlib.Analysis.Calculus.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import TauCeti.Probability.Density
import TauCeti.Probability.Distributions.Beta.Basic
import TauCeti.Probability.Distributions.Beta.Reflection
import TauCeti.Probability.Distributions.Dirichlet.Marginal
import TauCeti.Probability.Distributions.Gamma.Basic
import TauCeti.Probability.Distributions.Gamma.Beta

/-!
# Dirichlet Expectation Formulas (Table 2) and Intended-Domain Witnesses

Closed-form and simplex-chart Dirichlet expectations $\mathbb{E}_{\mathrm{Dir}(a)}[g(V)]$
for all 11 NSII generators in Table 2 of Vila and Quintino
(`arXiv:2610.05621`), together with explicit non-vacuous Gamma mixture witnesses and a witness
pair demonstrating bias sign indeterminacy (`NPRI_paper.tex:1425`).

## Main declarations

- `dirichletExpectation_giniKernel` through `dirichletExpectation_minKernel`: all 11 rows of
  Table 2, using `Real.incompleteBeta` from
  `PaperLib.Geometry.Euclidean.BallIntersection`.
- `exists_gammaMixture_gini_witness`: non-degenerate 2-component Gamma mixture witness
  ($\ell = 2$, $m = 2$, $n = 3$) simultaneously satisfying the hypotheses of `thm:Expectation`,
  `cor:Bias`, and the bias covariance--Jensen decomposition with $I(g) > 0$,
  $\mathrm{Bias}(\widehat{I(g)}, I(g)) > 0$, strict Jensen gap, and negative covariance.
- `exists_gammaMixture_bias_pos_and_neg_witness`: two 2-component Gamma mixtures ($\ell = 2$,
  $m = 2$, $n = 3$, SCV kernel) with strictly positive and strictly negative finite-sample bias.

## Source correspondence

Source: `NPRI_paper.tex` (`arXiv:2610.05621`).

- Table `\label{tab:dirichlet_expectations}` (lines 1141--1331): `Real.incompleteBeta` and
  `dirichletExpectation_*Kernel` for all 11 generators.
- Section 2.3 Remark on bias sign indeterminacy (lines 1425--1426):
  `exists_gammaMixture_gini_witness`, `exists_gammaMixture_bias_pos_and_neg_witness`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2610_05621

open Convexity MeasureTheory ProbabilityTheory Set TauCeti TauCeti.Probability
open scoped ENNReal NNReal

/-! ### 1. Private Chart, Beta, and Digamma Helpers -/

private lemma dirichletExpectation_eq_chart_integral {m : ℕ} (i₀ : Fin m) {a : Fin m → ℝ}
    (ha : ∀ i, 0 < a i) {f : (Fin m → ℝ) → ℝ}
    (hf : Integrable (fun v : EuclideanSpace ℝ (Fin m) ↦ f v.ofLp) (dirichletMeasure a)) :
    dirichletExpectation a f =
      (Real.Gamma (∑ i : Fin m, a i) / ∏ i : Fin m, Real.Gamma (a i)) *
        ∫ x in dirichletChartRegion i₀,
          f (dirichletChart i₀ x).ofLp *
            ∏ i : Fin m, (dirichletChart i₀ x).ofLp i ^ (a i - 1) := by
  rw [dirichletExpectation_def, dirichletMeasure_eq_map_withDensity_dirichletChartPDF ha i₀]
  have hf_aesm : AEStronglyMeasurable (fun v : EuclideanSpace ℝ (Fin m) ↦ f v.ofLp)
      (((volume : Measure ({i // i ≠ i₀} → ℝ)).withDensity
        (dirichletChartPDF a i₀)).map (dirichletChart i₀)) := by
    rw [← dirichletMeasure_eq_map_withDensity_dirichletChartPDF ha i₀]
    exact hf.aestronglyMeasurable
  rw [integral_map measurable_dirichletChart.aemeasurable hf_aesm]
  rw [show dirichletChartPDF a i₀ = fun x ↦ ENNReal.ofReal (dirichletChartPDFReal a i₀ x) from
    funext (dirichletChartPDF_eq_ofReal a i₀)]
  rw [TauCeti.Probability.integral_withDensity_ofReal
    (measurable_dirichletChartPDFReal a i₀).aemeasurable
    (Filter.Eventually.of_forall (dirichletChartPDFReal_nonneg ha i₀))]
  simp_rw [smul_eq_mul]
  have hzero : ∫ x : {i // i ≠ i₀} → ℝ,
      dirichletChartPDFReal a i₀ x * f (dirichletChart i₀ x).ofLp =
      ∫ x in dirichletChartRegion i₀,
        dirichletChartPDFReal a i₀ x * f (dirichletChart i₀ x).ofLp := by
    symm
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ ?_
    simp only [dirichletChartPDFReal_of_notMem a hx, zero_mul]
  rw [hzero, ← integral_const_mul]
  refine setIntegral_congr_fun (measurableSet_dirichletChartRegion i₀) fun x hx ↦ ?_
  rw [dirichletChartPDFReal_of_mem a hx]
  have hprod : (∏ j : {i : Fin m // i ≠ i₀}, x j ^ (a j - 1)) *
      (1 - ∑ j : {i : Fin m // i ≠ i₀}, x j) ^ (a i₀ - 1) =
      ∏ i : Fin m, (dirichletChart i₀ x).ofLp i ^ (a i - 1) := by
    have h1 : ∏ j : {i : Fin m // i ≠ i₀}, x j ^ (a j - 1) =
        ∏ j : {i : Fin m // i ≠ i₀}, (dirichletChart i₀ x).ofLp j ^ (a j - 1) :=
      Finset.prod_congr rfl fun j _ ↦ by
        rw [dirichletChart_apply_coe]
    have h2 : (1 - ∑ j : {i : Fin m // i ≠ i₀}, x j) ^ (a i₀ - 1) =
        (dirichletChart i₀ x).ofLp i₀ ^ (a i₀ - 1) := by
      rw [dirichletChart_apply_self]
    rw [h1, h2, mul_comm, ← Fintype.prod_eq_mul_prod_subtype_ne
      (fun i ↦ (dirichletChart i₀ x).ofLp i ^ (a i - 1)) i₀]
  change ((Real.Gamma (∑ i, a i) / ∏ i, Real.Gamma (a i)) *
      (∏ j, x j ^ (a j - 1)) * (1 - ∑ j, x j) ^ (a i₀ - 1)) * f (dirichletChart i₀ x).ofLp =
    (Real.Gamma (∑ i, a i) / ∏ i, Real.Gamma (a i)) *
      (f (dirichletChart i₀ x).ofLp * ∏ i, (dirichletChart i₀ x).ofLp i ^ (a i - 1))
  rw [mul_assoc _ (∏ j, x j ^ (a j - 1)), hprod]
  ring

private lemma dirichletExpectation_fin2_eq_integral_betaMeasure {a : Fin 2 → ℝ}
    (ha : ∀ i, 0 < a i) {g : (Fin 2 → ℝ) → ℝ} {φ : ℝ → ℝ} (hφ : Measurable φ)
    (h_ae : ∀ v : EuclideanSpace ℝ (Fin 2),
      (∀ i, 0 < v i) → ∑ i : Fin 2, v i = 1 → g v.ofLp = φ (v 0)) :
    dirichletExpectation a g = ∫ t : ℝ, φ t ∂betaMeasure (a 0) (a 1) := by
  have hmeas0 : Measurable (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) :=
    ((continuous_apply 0).comp (EuclideanSpace.equiv (Fin 2) ℝ).continuous).measurable
  have hcongr : (fun v : EuclideanSpace ℝ (Fin 2) ↦ g v.ofLp) =ᵐ[dirichletMeasure a]
      fun v ↦ φ (v 0) := by
    filter_upwards [ae_pos_dirichletMeasure (a := a),
      ae_sum_eq_one_dirichletMeasure (a := a)] with v hv hsum
    exact h_ae v hv hsum
  rw [dirichletExpectation_def, integral_congr_ae hcongr,
    ← TauCeti.Probability.map_eval_zero_dirichletMeasure_fin_two ha,
    integral_map hmeas0.aemeasurable hφ.aestronglyMeasurable]

private lemma beta_integrand_Ioo_split {a b : ℝ} (φ : ℝ → ℝ)
    (hI : IntervalIntegrable
      (fun t : ℝ ↦ t ^ (a - 1) * (1 - t) ^ (b - 1) * φ t) volume 0 1) :
    ∫ t in Ioo (0 : ℝ) 1, (t ^ (a - 1) * (1 - t) ^ (b - 1)) * φ t =
      (∫ t in (0 : ℝ)..(1 / 2), t ^ (a - 1) * (1 - t) ^ (b - 1) * φ t) +
        (∫ t in (1 / 2 : ℝ)..1, t ^ (a - 1) * (1 - t) ^ (b - 1) * φ t) := by
  have h1 : IntervalIntegrable
      (fun t : ℝ ↦ t ^ (a - 1) * (1 - t) ^ (b - 1) * φ t) volume 0 (1 / 2) :=
    hI.mono_set (by
      rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2), uIcc_of_le zero_le_one]
      exact Icc_subset_Icc_right (by norm_num))
  have h2 : IntervalIntegrable
      (fun t : ℝ ↦ t ^ (a - 1) * (1 - t) ^ (b - 1) * φ t) volume (1 / 2) 1 :=
    hI.mono_set (by
      rw [uIcc_of_le (by norm_num : (1 / 2 : ℝ) ≤ 1), uIcc_of_le zero_le_one]
      exact Icc_subset_Icc_left (by norm_num))
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]
  exact (intervalIntegral.integral_add_adjacent_intervals h1 h2).symm

private lemma beta_mul_left_half {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∫ t in (0 : ℝ)..(1 / 2), t ^ (a - 1) * (1 - t) ^ (b - 1) * t =
      Real.incompleteBeta (a + 1) b (1 / 2) := by
  rw [Real.incompleteBeta_eq_intervalIntegral (by linarith) hb ⟨by norm_num, by norm_num⟩,
    intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2),
    intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  refine setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
  have ht0 : t ≠ 0 := ht.1.ne'
  rw [show a + 1 - 1 = (a - 1) + 1 by ring, Real.rpow_add_one ht0 (a - 1)]
  ring

private lemma beta_mul_right_half {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∫ t in (0 : ℝ)..(1 / 2), t ^ (a - 1) * (1 - t) ^ (b - 1) * (1 - t) =
      Real.incompleteBeta a (b + 1) (1 / 2) := by
  rw [Real.incompleteBeta_eq_intervalIntegral ha (by linarith) ⟨by norm_num, by norm_num⟩,
    intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2),
    intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  refine setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
  have h1t : 1 - t ≠ 0 := sub_ne_zero.mpr (by linarith [ht.2] : 1 ≠ t)
  rw [show b + 1 - 1 = (b - 1) + 1 by ring, Real.rpow_add_one h1t (b - 1)]
  ring

private lemma beta_mul_left_upper {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∫ t in (1 / 2 : ℝ)..1, t ^ (a - 1) * (1 - t) ^ (b - 1) * t =
      beta (a + 1) b - Real.incompleteBeta (a + 1) b (1 / 2) := by
  have hcomp :
      ∫ t in (1 / 2 : ℝ)..1, t ^ (a - 1) * (1 - t) ^ (b - 1) * t =
        ∫ u in (0 : ℝ)..(1 / 2), u ^ (b - 1) * (1 - u) ^ (a - 1) * (1 - u) := by
    have h := intervalIntegral.integral_comp_sub_left
      (fun u : ℝ ↦ u ^ (b - 1) * (1 - u) ^ (a - 1) * (1 - u)) (1 : ℝ) (a := 1 / 2) (b := 1)
    norm_num at h
    simpa [mul_comm, mul_assoc] using h
  rw [hcomp, beta_mul_right_half hb ha, Real.incompleteBeta_symm hb (by linarith) (1 / 2),
    beta_comm b (a + 1)]
  norm_num

private lemma beta_mul_right_upper {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∫ t in (1 / 2 : ℝ)..1, t ^ (a - 1) * (1 - t) ^ (b - 1) * (1 - t) =
      beta a (b + 1) - Real.incompleteBeta a (b + 1) (1 / 2) := by
  have hcomp :
      ∫ t in (1 / 2 : ℝ)..1, t ^ (a - 1) * (1 - t) ^ (b - 1) * (1 - t) =
        ∫ u in (0 : ℝ)..(1 / 2), u ^ (b - 1) * (1 - u) ^ (a - 1) * u := by
    have h := intervalIntegral.integral_comp_sub_left
      (fun u : ℝ ↦ u ^ (b - 1) * (1 - u) ^ (a - 1) * u) (1 : ℝ) (a := 1 / 2) (b := 1)
    norm_num at h
    simpa [mul_comm, mul_assoc] using h
  rw [hcomp, beta_mul_left_half hb ha, Real.incompleteBeta_symm (by linarith) ha (1 / 2),
    beta_comm (b + 1) a]
  norm_num

private lemma integral_beta_min_or_max {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (f : ℝ → ℝ)
    (hf_bd : ∀ t ∈ Ioo (0 : ℝ) 1, ‖f t‖ ≤ 1) (hf_meas : Measurable f) :
    IntervalIntegrable (fun t : ℝ ↦ t ^ (a - 1) * (1 - t) ^ (b - 1) * f t) volume 0 1 := by
  have h01 := integrableOn_rpow_mul_one_sub_rpow_iff.mpr ⟨ha, hb⟩
  refine (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mpr ?_
  refine h01.mono' (((measurable_id.pow_const _).mul
    ((measurable_const.sub measurable_id).pow_const _)).mul hf_meas).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  have hpos : 0 ≤ t ^ (a - 1) * (1 - t) ^ (b - 1) :=
    mul_nonneg (Real.rpow_nonneg ht.1.le _) (Real.rpow_nonneg (sub_pos.mpr ht.2).le _)
  rw [norm_mul, Real.norm_of_nonneg hpos]
  exact mul_le_of_le_one_right hpos (hf_bd t ht)

private lemma integrable_mul_log_betaMeasure (p q : ℝ) (hp : 0 < p) (hq : 0 < q) :
    Integrable (fun t : ℝ ↦ t * Real.log t) (betaMeasure p q) := by
  have _ : IsProbabilityMeasure (betaMeasure p q) := isProbabilityMeasureBeta hp hq
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (Real.continuous_mul_log.continuousOn (s := Icc (0 : ℝ) 1))
  refine (integrable_const C).mono'
    (Real.continuous_mul_log.measurable.aestronglyMeasurable) ?_
  filter_upwards [ae_mem_Icc_betaMeasure p q] with t ht
  exact hC t ht

private lemma integrable_mul_log_gammaMeasure (c : ℝ) (hc : 0 < c) :
    Integrable (fun s : ℝ ↦ s * Real.log s) (gammaMeasure c 1) := by
  have _ : IsProbabilityMeasure (gammaMeasure c 1) := isProbabilityMeasure_gammaMeasure hc one_pos
  have hdom : Integrable (fun s : ℝ ↦ (1 : ℝ) + s ^ 2) (gammaMeasure c 1) :=
    (integrable_const 1).add (TauCeti.Probability.integrable_pow_gammaMeasure hc one_pos 2)
  refine hdom.mono' Real.continuous_mul_log.measurable.aestronglyMeasurable ?_
  filter_upwards [ae_pos_gammaMeasure c 1] with s hs
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos hs]
  rcases le_total s 1 with hs1 | hs1
  · have hlog : |Real.log s| = Real.log s⁻¹ := by
      rw [abs_of_nonpos (Real.log_nonpos hs.le hs1), ← Real.log_inv]
    have hlog_le : Real.log s⁻¹ ≤ s⁻¹ :=
      (Real.log_le_sub_one_of_pos (inv_pos.mpr hs)).trans (by linarith)
    have hm : s * |Real.log s| ≤ 1 := by
      rw [hlog]
      calc s * Real.log s⁻¹ ≤ s * s⁻¹ := mul_le_mul_of_nonneg_left hlog_le hs.le
        _ = 1 := mul_inv_cancel₀ hs.ne'
    linarith [sq_nonneg s]
  · have hlog : |Real.log s| = Real.log s := abs_of_nonneg (Real.log_nonneg hs1)
    have hlog_le : Real.log s ≤ s := (Real.log_le_sub_one_of_pos hs).trans (by linarith)
    have hm : s * |Real.log s| ≤ s ^ 2 := by
      rw [hlog, sq]
      exact mul_le_mul_of_nonneg_left hlog_le hs.le
    linarith

private lemma integral_gammaMeasure_mul_log {c : ℝ} (hc : 0 < c) :
    ∫ s : ℝ, s * Real.log s ∂gammaMeasure c 1 = c * Real.digamma (c + 1) := by
  rw [TauCeti.Probability.integral_gammaMeasure_eq_integral_Ioi hc one_pos]
  have hderiv := Real.hasDerivAt_Gamma_of_pos (by linarith : 0 < c + 1)
  have hderiv_eq : ∫ t in Ioi (0 : ℝ), t ^ (c + 1 - 1) * (Real.log t * Real.exp (-t)) =
      deriv Real.Gamma (c + 1) := hderiv.deriv.symm
  have hGamma_c1 : Real.Gamma (c + 1) = c * Real.Gamma c := Real.Gamma_add_one hc.ne'
  have hGamma_ne : Real.Gamma (c + 1) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hGamma_c_ne : Real.Gamma c ≠ 0 := (Real.Gamma_pos_of_pos hc).ne'
  have hdig : Real.digamma (c + 1) = deriv Real.Gamma (c + 1) / Real.Gamma (c + 1) := by
    rw [Real.digamma_def, logDeriv_apply]
  have hcongr :
      (fun x : ℝ ↦ (1 ^ c / Real.Gamma c * x ^ (c - 1) * Real.exp (-(1 * x))) •
        (x * Real.log x)) =ᵐ[volume.restrict (Ioi 0)]
      fun x : ℝ ↦ (Real.Gamma c)⁻¹ * (x ^ (c + 1 - 1) * (Real.log x * Real.exp (-x))) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hx0 : x ≠ 0 := hx.ne'
    simp only [smul_eq_mul, Real.one_rpow, one_div, one_mul]
    rw [show c + 1 - 1 = (c - 1) + 1 by ring, Real.rpow_add_one hx0 (c - 1)]
    ring
  rw [integral_congr_ae hcongr, integral_const_mul, hderiv_eq]
  have hd : deriv Real.Gamma (c + 1) = c * Real.Gamma c * Real.digamma (c + 1) := by
    rw [hdig, ← hGamma_c1, mul_div_cancel₀ _ hGamma_ne]
  rw [hd]
  field_simp [hGamma_c_ne]

private lemma integral_mul_log_betaMeasure {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    ∫ t : ℝ, t * Real.log t ∂betaMeasure p q =
      (p / (p + q)) * (Real.digamma (p + 1) - Real.digamma (p + q + 1)) := by
  have hpq : 0 < p + q := add_pos hp hq
  let μ : Measure (ℝ × ℝ) := (gammaMeasure p 1).prod (gammaMeasure q 1)
  let ν : Measure (ℝ × ℝ) := (betaMeasure p q).prod (gammaMeasure (p + q) 1)
  let Φ : ℝ × ℝ → ℝ × ℝ := fun z ↦ (z.1 / (z.1 + z.2), z.1 + z.2)
  have _ : IsProbabilityMeasure (gammaMeasure p 1) := isProbabilityMeasure_gammaMeasure hp one_pos
  have _ : IsProbabilityMeasure (gammaMeasure q 1) := isProbabilityMeasure_gammaMeasure hq one_pos
  have _ : IsProbabilityMeasure (betaMeasure p q) := isProbabilityMeasureBeta hp hq
  have _ : IsProbabilityMeasure (gammaMeasure (p + q) 1) :=
    isProbabilityMeasure_gammaMeasure hpq one_pos
  have hΦ_meas : Measurable Φ :=
    (measurable_fst.div (measurable_fst.add measurable_snd)).prodMk
      (measurable_fst.add measurable_snd)
  have hmap : μ.map Φ = ν := TauCeti.Probability.map_div_add_prod_gammaMeasure hp hq one_pos
  have hLHS : ∫ z : ℝ × ℝ, z.1 * Real.log z.1 ∂μ =
      ∫ x : ℝ, x * Real.log x ∂gammaMeasure p 1 := by
    change ∫ z : ℝ × ℝ, (fun x ↦ x * Real.log x) (Prod.fst z) ∂μ = _
    rw [← integral_map measurable_fst.aemeasurable
      Real.continuous_mul_log.measurable.aestronglyMeasurable, Measure.map_fst_prod,
      measure_univ, one_smul]
  have hint_id_beta : Integrable id (betaMeasure p q) :=
    (TauCeti.Probability.integrable_pow_betaMeasure hp hq 1).congr
      (Filter.Eventually.of_forall fun t ↦ pow_one t)
  have hint_id_gamma : Integrable id (gammaMeasure (p + q) 1) :=
    (TauCeti.Probability.integrable_pow_gammaMeasure hpq one_pos 1).congr
      (Filter.Eventually.of_forall fun s ↦ pow_one s)
  have hint1 : Integrable (fun w : ℝ × ℝ ↦ w.1 * (w.2 * Real.log w.2)) ν :=
    hint_id_beta.mul_prod (integrable_mul_log_gammaMeasure (p + q) hpq)
  have hint2 : Integrable (fun w : ℝ × ℝ ↦ (w.1 * Real.log w.1) * w.2) ν :=
    (integrable_mul_log_betaMeasure p q hp hq).mul_prod hint_id_gamma
  have hcongr : (fun z : ℝ × ℝ ↦ z.1 * Real.log z.1) =ᵐ[μ]
      fun z : ℝ × ℝ ↦ (Φ z).2 * Real.log (Φ z).2 * (Φ z).1 +
        (Φ z).2 * ((Φ z).1 * Real.log (Φ z).1) := by
    filter_upwards [TauCeti.Probability.ae_mem_prod_Ioi_gammaMeasure (a := p) (r := 1)
      (b := q) (s := 1)] with z hz
    have hz1 : 0 < z.1 := hz.1
    have hz2 : 0 < z.2 := hz.2
    have hs : 0 < z.1 + z.2 := add_pos hz1 hz2
    simp only [Φ]
    rw [Real.log_div hz1.ne' hs.ne']
    field_simp [hs.ne']
    ring
  have h_eq : ∫ x : ℝ, x * Real.log x ∂gammaMeasure p 1 =
      (∫ t : ℝ, t ∂betaMeasure p q) * (∫ s : ℝ, s * Real.log s ∂gammaMeasure (p + q) 1) +
        (∫ t : ℝ, t * Real.log t ∂betaMeasure p q) * (∫ s : ℝ, s ∂gammaMeasure (p + q) 1) := by
    let ψ : ℝ × ℝ → ℝ := fun w ↦ w.2 * Real.log w.2 * w.1 + w.2 * (w.1 * Real.log w.1)
    have hψ_int : Integrable ψ ν :=
      (hint1.add hint2).congr (Filter.Eventually.of_forall fun w ↦ by dsimp [ψ]; ring)
    have hsplit : ψ = fun w ↦ w.1 * (w.2 * Real.log w.2) + (w.1 * Real.log w.1) * w.2 := by
      ext w; dsimp [ψ]; ring
    rw [← hLHS, integral_congr_ae hcongr]
    change ∫ z : ℝ × ℝ, ψ (Φ z) ∂μ = _
    rw [← integral_map hΦ_meas.aemeasurable (hmap ▸ hψ_int.aestronglyMeasurable), hmap,
      hsplit, integral_add hint1 hint2,
      integral_prod_mul (fun t : ℝ ↦ t) (fun s : ℝ ↦ s * Real.log s),
      integral_prod_mul (fun t : ℝ ↦ t * Real.log t) (fun s : ℝ ↦ s)]
  rw [integral_gammaMeasure_mul_log hp, integral_gammaMeasure_mul_log hpq,
    TauCeti.Probability.integral_id_betaMeasure hp hq,
    TauCeti.Probability.integral_id_gammaMeasure hpq one_pos, div_one] at h_eq
  have hcancel : (p / (p + q)) * ((p + q) * Real.digamma (p + q + 1)) =
      p * Real.digamma (p + q + 1) := by field_simp [hpq.ne']
  rw [hcancel] at h_eq
  have hmul : (∫ t : ℝ, t * Real.log t ∂betaMeasure p q) * (p + q) =
      p * (Real.digamma (p + 1) - Real.digamma (p + q + 1)) := by linarith
  calc ∫ t : ℝ, t * Real.log t ∂betaMeasure p q
      = ((∫ t : ℝ, t * Real.log t ∂betaMeasure p q) * (p + q)) / (p + q) :=
          (mul_div_cancel_right₀ _ hpq.ne').symm
    _ = (p * (Real.digamma (p + 1) - Real.digamma (p + q + 1))) / (p + q) := by rw [hmul]
    _ = (p / (p + q)) * (Real.digamma (p + 1) - Real.digamma (p + q + 1)) := by ring

/-! ### 2. Table 2 Dirichlet Expectation Formulas (`tab:dirichlet_expectations`) -/

/-- **Table 2, Row 1 (Gini coefficient)**:
$\mathbb{E}_{\mathrm{Dir}(a)}[|V_1 - V_2|] =
1 - \frac{2\{B_{1/2}(a_1+1, a_2) + B_{1/2}(a_2+1, a_1)\}}{B(a_1, a_2)}$. -/
theorem dirichletExpectation_giniKernel {a : Fin 2 → ℝ} (ha : ∀ i, 0 < a i) :
    dirichletExpectation a giniKernel =
      1 - 2 * (Real.incompleteBeta (a 0 + 1) (a 1) (1 / 2) +
        Real.incompleteBeta (a 1 + 1) (a 0) (1 / 2)) / beta (a 0) (a 1) := by
  have hfin2 := dirichletExpectation_fin2_eq_integral_betaMeasure ha (g := giniKernel)
    (φ := fun t : ℝ ↦ 1 - 2 * min t (1 - t)) (by fun_prop) fun v _ hsum ↦ by
      have hv : v 0 + v 1 = 1 := by simpa [Fin.sum_univ_two] using hsum
      have hv1 : v 1 = 1 - v 0 := by linarith
      rw [giniKernel_apply, hv1]
      rcases le_total (v 0) (1 - v 0) with h | h
      · rw [abs_of_nonpos (sub_nonpos.mpr h), min_eq_left h]; ring
      · rw [abs_of_nonneg (sub_nonneg.mpr h), min_eq_right h]; ring
  have _ : IsProbabilityMeasure (betaMeasure (a 0) (a 1)) :=
    isProbabilityMeasureBeta (ha 0) (ha 1)
  have hint_min : Integrable (fun t : ℝ ↦ min t (1 - t)) (betaMeasure (a 0) (a 1)) := by
    refine (integrable_const (1 : ℝ)).mono'
      (by fun_prop : Measurable fun t : ℝ ↦ min t (1 - t)).aestronglyMeasurable ?_
    filter_upwards [ae_mem_Ioo_betaMeasure (a 0) (a 1)] with t ht
    rw [Real.norm_of_nonneg (le_min ht.1.le (sub_pos.mpr ht.2).le)]
    exact min_le_of_left_le ht.2.le
  rw [hfin2, integral_sub (integrable_const 1) (hint_min.const_mul 2), integral_const,
    probReal_univ, one_smul, integral_const_mul,
    TauCeti.Probability.integral_betaMeasure_eq_one_div_beta_smul (ha 0) (ha 1)]
  simp only [smul_eq_mul]
  have hmin_Ioo :
      ∫ t in Ioo (0 : ℝ) 1, (t ^ (a 0 - 1) * (1 - t) ^ (a 1 - 1)) * min t (1 - t) =
        Real.incompleteBeta (a 0 + 1) (a 1) (1 / 2) +
          Real.incompleteBeta (a 1 + 1) (a 0) (1 / 2) := by
    have hI := integral_beta_min_or_max (ha 0) (ha 1) (fun t ↦ min t (1 - t)) (fun t ht ↦ by
      rw [Real.norm_of_nonneg (le_min ht.1.le (sub_pos.mpr ht.2).le)]
      exact min_le_of_left_le ht.2.le) (by fun_prop)
    rw [beta_integrand_Ioo_split _ hI]
    have hL : ∫ t in (0 : ℝ)..(1 / 2), t ^ (a 0 - 1) * (1 - t) ^ (a 1 - 1) * min t (1 - t) =
        Real.incompleteBeta (a 0 + 1) (a 1) (1 / 2) := by
      rw [← beta_mul_left_half (ha 0) (ha 1),
        intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2),
        intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      refine setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
      rw [min_eq_left (by linarith [ht.2] : t ≤ 1 - t)]
    have hR : ∫ t in (1 / 2 : ℝ)..1, t ^ (a 0 - 1) * (1 - t) ^ (a 1 - 1) * min t (1 - t) =
        Real.incompleteBeta (a 1 + 1) (a 0) (1 / 2) := by
      have h1 : ∫ t in (1 / 2 : ℝ)..1, t ^ (a 0 - 1) * (1 - t) ^ (a 1 - 1) * min t (1 - t) =
          ∫ t in (1 / 2 : ℝ)..1, t ^ (a 0 - 1) * (1 - t) ^ (a 1 - 1) * (1 - t) := by
        rw [intervalIntegral.integral_of_le (by norm_num : (1 / 2 : ℝ) ≤ 1),
          intervalIntegral.integral_of_le (by norm_num : (1 / 2 : ℝ) ≤ 1)]
        refine setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
        rw [min_eq_right (by linarith [ht.1] : 1 - t ≤ t)]
      rw [h1, beta_mul_right_upper (ha 0) (ha 1),
        Real.incompleteBeta_symm (ha 0) (by linarith [ha 1]) (1 / 2),
        show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, sub_sub_cancel]
    rw [hL, hR]
  rw [hmin_Ioo]
  ring

/-- **Table 2, Row 2 ($m$th Gini index)**: simplex-chart integral formula for
$\mathbb{E}_{\mathrm{Dir}(a)}[V_{m:m} - V_{1:m}]$ ($m \ge 2$). -/
theorem dirichletExpectation_mthGiniKernel {m : ℕ} (hm : 2 ≤ m) {a : Fin m → ℝ}
    (ha : ∀ i, 0 < a i) :
    dirichletExpectation a (mthGiniKernel hm) =
      (Real.Gamma (∑ i : Fin m, a i) / ∏ i : Fin m, Real.Gamma (a i)) *
        ∫ x in dirichletChartRegion (⟨m - 1, by omega⟩ : Fin m),
          (orderStatistic ⟨m - 1, by omega⟩ (dirichletChart (⟨m - 1, by omega⟩ : Fin m) x).ofLp -
            orderStatistic ⟨0, by omega⟩ (dirichletChart (⟨m - 1, by omega⟩ : Fin m) x).ofLp) *
            ∏ i : Fin m, (dirichletChart (⟨m - 1, by omega⟩ : Fin m) x).ofLp i ^ (a i - 1) := by
  have hint := (isNSIIGenerator_mthGiniKernel hm).integrable_dirichletMeasure ha
  simpa only [mthGiniKernel_apply] using
    dirichletExpectation_eq_chart_integral (⟨m - 1, by omega⟩ : Fin m) ha hint

/-- **Table 2, Row 3 (Extended $m$th Gini index)**: simplex-chart integral formula for
$\mathbb{E}_{\mathrm{Dir}(a)}[V_{k:m} - V_{j:m}]$ ($1 \le j < k \le m$). -/
theorem dirichletExpectation_extMthGiniKernel {m j k : ℕ} (hj : 1 ≤ j) (hjk : j < k)
    (hkm : k ≤ m) {a : Fin m → ℝ} (ha : ∀ i, 0 < a i) :
    dirichletExpectation a (extMthGiniKernel hj hjk hkm) =
      (Real.Gamma (∑ i : Fin m, a i) / ∏ i : Fin m, Real.Gamma (a i)) *
        ∫ x in dirichletChartRegion (⟨m - 1, by omega⟩ : Fin m),
          (orderStatistic ⟨k - 1, by omega⟩ (dirichletChart (⟨m - 1, by omega⟩ : Fin m) x).ofLp -
            orderStatistic ⟨j - 1, by omega⟩
              (dirichletChart (⟨m - 1, by omega⟩ : Fin m) x).ofLp) *
            ∏ i : Fin m, (dirichletChart (⟨m - 1, by omega⟩ : Fin m) x).ofLp i ^ (a i - 1) := by
  have hint := (isNSIIGenerator_extMthGiniKernel hj hjk hkm).integrable_dirichletMeasure ha
  simpa only [extMthGiniKernel_apply] using
    dirichletExpectation_eq_chart_integral (⟨m - 1, by omega⟩ : Fin m) ha hint

/-- **Table 2, Row 4 (Linear order-statistic inequality index)**: simplex-chart integral formula
for $\mathbb{E}_{\mathrm{Dir}(a)}[\sum_{k=1}^m b_k V_{k:m}]$ ($m \ge 2$). -/
theorem dirichletExpectation_linearOSKernel {m : ℕ} (hm : 2 ≤ m) {a b : Fin m → ℝ}
    (ha : ∀ i, 0 < a i) :
    dirichletExpectation a (linearOSKernel b) =
      (Real.Gamma (∑ i : Fin m, a i) / ∏ i : Fin m, Real.Gamma (a i)) *
        ∫ x in dirichletChartRegion (⟨m - 1, by omega⟩ : Fin m),
          (∑ k : Fin m, b k *
            orderStatistic k (dirichletChart (⟨m - 1, by omega⟩ : Fin m) x).ofLp) *
            ∏ i : Fin m, (dirichletChart (⟨m - 1, by omega⟩ : Fin m) x).ofLp i ^ (a i - 1) := by
  have _ : Nonempty (Fin m) := ⟨⟨0, by omega⟩⟩
  have _ : IsProbabilityMeasure (dirichletMeasure a) := isProbabilityMeasure_dirichletMeasure ha
  have hmeas : Measurable (fun v : EuclideanSpace ℝ (Fin m) ↦ linearOSKernel b v.ofLp) := by
    simp_rw [linearOSKernel_apply]
    exact Finset.measurable_sum Finset.univ fun k _ ↦
      ((measurable_orderStatistic k).comp
        (EuclideanSpace.equiv (Fin m) ℝ).continuous.measurable).const_mul (b k)
  have hint : Integrable (fun v : EuclideanSpace ℝ (Fin m) ↦ linearOSKernel b v.ofLp)
      (dirichletMeasure a) := by
    refine (integrable_const (∑ k : Fin m, |b k|)).mono' hmeas.aestronglyMeasurable ?_
    filter_upwards [ae_posOrthant_dirichletMeasure a,
      ae_sum_eq_one_dirichletMeasure (a := a)] with v hv hsum
    have hv_pos := mem_posOrthant_iff.mp hv
    rw [linearOSKernel_apply, Real.norm_eq_abs]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
    rw [abs_mul]
    refine mul_le_of_le_one_right (abs_nonneg _) ?_
    rw [orderStatistic_def, abs_of_pos (hv_pos _)]
    calc v.ofLp (Tuple.sort v.ofLp k)
        ≤ ∑ i : Fin m, v.ofLp i :=
            Finset.single_le_sum (fun i _ ↦ (hv_pos i).le) (Finset.mem_univ _)
      _ = 1 := hsum
  simpa only [linearOSKernel_apply] using
    dirichletExpectation_eq_chart_integral (⟨m - 1, by omega⟩ : Fin m) ha hint

/-- **Table 2, Row 5 (Smoothed CV index)**:
$\mathbb{E}_{\mathrm{Dir}(a)}[(V_1 - V_2)^2 / (V_1 + V_2)] =
\frac{(a_1 - a_2)^2 + a_1 + a_2}{(a_1 + a_2)(a_1 + a_2 + 1)}$. -/
theorem dirichletExpectation_scvKernel {a : Fin 2 → ℝ} (ha : ∀ i, 0 < a i) :
    dirichletExpectation a scvKernel =
      ((a 0 - a 1) ^ 2 + a 0 + a 1) / ((a 0 + a 1) * (a 0 + a 1 + 1)) := by
  have hfin2 := dirichletExpectation_fin2_eq_integral_betaMeasure ha (g := scvKernel)
    (φ := fun t : ℝ ↦ 4 * t ^ 2 - 4 * t + 1) (by fun_prop) fun v _ hsum ↦ by
      have hv : v 0 + v 1 = 1 := by simpa [Fin.sum_univ_two] using hsum
      have hv1 : v 1 = 1 - v 0 := by linarith
      rw [scvKernel_apply, hv, div_one, hv1]; ring
  have _ : IsProbabilityMeasure (betaMeasure (a 0) (a 1)) :=
    isProbabilityMeasureBeta (ha 0) (ha 1)
  have hint2 : Integrable (fun t : ℝ ↦ 4 * t ^ 2) (betaMeasure (a 0) (a 1)) :=
    (TauCeti.Probability.integrable_pow_betaMeasure (ha 0) (ha 1) 2).const_mul 4
  have hint1 : Integrable (fun t : ℝ ↦ 4 * t) (betaMeasure (a 0) (a 1)) :=
    (TauCeti.Probability.integrable_pow_betaMeasure (ha 0) (ha 1) 1 |>.congr
      (by filter_upwards with t; simp)).const_mul 4
  have hint21 : Integrable (fun t : ℝ ↦ 4 * t ^ 2 - 4 * t) (betaMeasure (a 0) (a 1)) :=
    hint2.sub hint1
  rw [hfin2, integral_add hint21 (integrable_const 1),
    integral_sub hint2 hint1, integral_const_mul, integral_const_mul, integral_const,
    probReal_univ, one_smul,
    TauCeti.Probability.integral_pow_betaMeasure_eq_prod (ha 0) (ha 1) 2,
    TauCeti.Probability.integral_id_betaMeasure (ha 0) (ha 1)]
  simp only [Finset.prod_range_succ, Finset.range_one, Finset.prod_singleton, Nat.cast_zero,
    add_zero, Nat.cast_one]
  have hs0 : a 0 + a 1 ≠ 0 := (add_pos (ha 0) (ha 1)).ne'
  have hs1 : a 0 + a 1 + 1 ≠ 0 := (by linarith [ha 0, ha 1] : a 0 + a 1 + 1 ≠ 0)
  field_simp [hs0, hs1]; ring

/-- **Table 2, Row 6 (Power index)**:
$\mathbb{E}_{\mathrm{Dir}(a)}[V_1^p (V_1+V_2)^{1-p} + V_2^p (V_1+V_2)^{1-p}] =
\frac{B(a_1 + p, a_2) + B(a_1, a_2 + p)}{B(a_1, a_2)}$ for $p > 0$. -/
theorem dirichletExpectation_powerKernel {p : ℝ} (hp : 0 < p) {a : Fin 2 → ℝ}
    (ha : ∀ i, 0 < a i) :
    dirichletExpectation a (powerKernel p) =
      (beta (a 0 + p) (a 1) + beta (a 0) (a 1 + p)) / beta (a 0) (a 1) := by
  have hfin2 := dirichletExpectation_fin2_eq_integral_betaMeasure ha (g := powerKernel p)
    (φ := fun t : ℝ ↦ t ^ p * (1 - t) ^ (0 : ℝ) + t ^ (0 : ℝ) * (1 - t) ^ p) (by fun_prop)
    fun v _ hsum ↦ by
      have hv : v 0 + v 1 = 1 := by simpa [Fin.sum_univ_two] using hsum
      have hv1 : v 1 = 1 - v 0 := by linarith
      rw [powerKernel_apply, hv, Real.one_rpow, mul_one, hv1]
      simp only [Real.rpow_zero, mul_one, one_mul]
  have hint1 : Integrable (fun t : ℝ ↦ t ^ p * (1 - t) ^ (0 : ℝ)) (betaMeasure (a 0) (a 1)) :=
    (TauCeti.Probability.integrable_rpow_mul_one_sub_rpow_betaMeasure_iff (ha 0) (ha 1)).mpr
      ⟨by linarith [ha 0], by linarith [ha 1]⟩
  have hint2 : Integrable (fun t : ℝ ↦ t ^ (0 : ℝ) * (1 - t) ^ p) (betaMeasure (a 0) (a 1)) :=
    (TauCeti.Probability.integrable_rpow_mul_one_sub_rpow_betaMeasure_iff (ha 0) (ha 1)).mpr
      ⟨by linarith [ha 0], by linarith [ha 1]⟩
  rw [hfin2, integral_add hint1 hint2,
    TauCeti.Probability.integral_rpow_mul_one_sub_rpow_betaMeasure (ha 0) (ha 1)
      (by linarith [ha 0]) (by linarith [ha 1]),
    TauCeti.Probability.integral_rpow_mul_one_sub_rpow_betaMeasure (ha 0) (ha 1)
      (by linarith [ha 0]) (by linarith [ha 1]),
    add_zero, add_zero, add_div]

/-- **Table 2, Row 7 (Shannon entropy index)**:
$\mathbb{E}_{\mathrm{Dir}(a)}[-V_1\log\frac{V_1}{V_1+V_2} - V_2\log\frac{V_2}{V_1+V_2}] =
\frac{a_1\{\psi(a_1+a_2+1)-\psi(a_1+1)\} + a_2\{\psi(a_1+a_2+1)-\psi(a_2+1)\}}{a_1+a_2}$. -/
theorem dirichletExpectation_shannonKernel {a : Fin 2 → ℝ} (ha : ∀ i, 0 < a i) :
    dirichletExpectation a shannonKernel =
      (a 0 * (Real.digamma (a 0 + a 1 + 1) - Real.digamma (a 0 + 1)) +
        a 1 * (Real.digamma (a 0 + a 1 + 1) - Real.digamma (a 1 + 1))) / (a 0 + a 1) := by
  have hfin2 := dirichletExpectation_fin2_eq_integral_betaMeasure ha (g := shannonKernel)
    (φ := fun t : ℝ ↦ -(t * Real.log t) - (1 - t) * Real.log (1 - t)) (by fun_prop)
    fun v _ hsum ↦ by
      have hv : v 0 + v 1 = 1 := by simpa [Fin.sum_univ_two] using hsum
      have hv1 : v 1 = 1 - v 0 := by linarith
      rw [shannonKernel_apply, hv, div_one, div_one, hv1]
  have hint1 : Integrable (fun t : ℝ ↦ -(t * Real.log t)) (betaMeasure (a 0) (a 1)) :=
    (integrable_mul_log_betaMeasure (a 0) (a 1) (ha 0) (ha 1)).neg
  have hmap_sub : (betaMeasure (a 0) (a 1)).map (fun t : ℝ ↦ 1 - t) =
      betaMeasure (a 1) (a 0) := TauCeti.Probability.betaMeasure_map_one_sub (a 0) (a 1)
  have hsub_meas : Measurable (fun t : ℝ ↦ 1 - t) := by fun_prop
  have hint2 : Integrable (fun t : ℝ ↦ (1 - t) * Real.log (1 - t)) (betaMeasure (a 0) (a 1)) :=
    (integrable_map_measure Real.continuous_mul_log.measurable.aestronglyMeasurable
      hsub_meas.aemeasurable).mp
      (hmap_sub ▸ integrable_mul_log_betaMeasure (a 1) (a 0) (ha 1) (ha 0))
  have hI2 : ∫ t : ℝ, (1 - t) * Real.log (1 - t) ∂betaMeasure (a 0) (a 1) =
      ∫ u : ℝ, u * Real.log u ∂betaMeasure (a 1) (a 0) := by
    rw [← hmap_sub, integral_map hsub_meas.aemeasurable
      Real.continuous_mul_log.measurable.aestronglyMeasurable]
  rw [hfin2, integral_sub hint1 hint2, integral_neg, hI2,
    integral_mul_log_betaMeasure (ha 0) (ha 1), integral_mul_log_betaMeasure (ha 1) (ha 0),
    add_comm (a 1) (a 0)]
  have hs0 : a 0 + a 1 ≠ 0 := (add_pos (ha 0) (ha 1)).ne'
  field_simp [hs0]; ring

/-- **Table 2, Row 8 (Product index)**:
$\mathbb{E}_{\mathrm{Dir}(a)}[V_1 V_2 / (V_1 + V_2)] =
\frac{a_1 a_2}{(a_1 + a_2)(a_1 + a_2 + 1)}$. -/
theorem dirichletExpectation_productKernel {a : Fin 2 → ℝ} (ha : ∀ i, 0 < a i) :
    dirichletExpectation a productKernel = a 0 * a 1 / ((a 0 + a 1) * (a 0 + a 1 + 1)) := by
  have hfin2 := dirichletExpectation_fin2_eq_integral_betaMeasure ha (g := productKernel)
    (φ := fun t : ℝ ↦ t - t ^ 2) (by fun_prop) fun v _ hsum ↦ by
      have hv : v 0 + v 1 = 1 := by simpa [Fin.sum_univ_two] using hsum
      have hv1 : v 1 = 1 - v 0 := by linarith
      rw [productKernel_apply, hv, div_one, hv1]; ring
  have hint1 : Integrable (fun t : ℝ ↦ t) (betaMeasure (a 0) (a 1)) :=
    TauCeti.Probability.integrable_pow_betaMeasure (ha 0) (ha 1) 1 |>.congr
      (by filter_upwards with t; simp)
  have hint2 : Integrable (fun t : ℝ ↦ t ^ 2) (betaMeasure (a 0) (a 1)) :=
    TauCeti.Probability.integrable_pow_betaMeasure (ha 0) (ha 1) 2
  rw [hfin2, integral_sub hint1 hint2, TauCeti.Probability.integral_id_betaMeasure (ha 0) (ha 1),
    TauCeti.Probability.integral_pow_betaMeasure_eq_prod (ha 0) (ha 1) 2]
  simp only [Finset.prod_range_succ, Finset.range_one, Finset.prod_singleton, Nat.cast_zero,
    add_zero, Nat.cast_one]
  have hs0 : a 0 + a 1 ≠ 0 := (add_pos (ha 0) (ha 1)).ne'
  have hs1 : a 0 + a 1 + 1 ≠ 0 := (by linarith [ha 0, ha 1] : a 0 + a 1 + 1 ≠ 0)
  field_simp [hs0, hs1]; ring

/-- **Table 2, Row 9 (Symmetric subcase index)**:
$\mathbb{E}_{\mathrm{Dir}(a)}[V_1^\theta V_2^\beta / (V_1+V_2)^{\theta+\beta-1}] =
\frac{B(a_1 + \theta, a_2 + \beta)}{B(a_1, a_2)}$ for all $\theta, \beta > 0$. -/
theorem dirichletExpectation_symmSubcaseKernel {θ β : ℝ} (hθ : 0 < θ) (hβ : 0 < β)
    {a : Fin 2 → ℝ} (ha : ∀ i, 0 < a i) :
    dirichletExpectation a (symmSubcaseKernel θ β) =
      beta (a 0 + θ) (a 1 + β) / beta (a 0) (a 1) := by
  have hfin2 := dirichletExpectation_fin2_eq_integral_betaMeasure ha (g := symmSubcaseKernel θ β)
    (φ := fun t : ℝ ↦ t ^ θ * (1 - t) ^ β) (by fun_prop) fun v _ hsum ↦ by
      have hv : v 0 + v 1 = 1 := by simpa [Fin.sum_univ_two] using hsum
      have hv1 : v 1 = 1 - v 0 := by linarith
      rw [symmSubcaseKernel_apply, hv, Real.one_rpow, div_one, hv1]
  rw [hfin2, TauCeti.Probability.integral_rpow_mul_one_sub_rpow_betaMeasure (ha 0) (ha 1)
    (by linarith [ha 0]) (by linarith [ha 1])]

/-- **Table 2, Row 10 (Maximum index)**:
$\mathbb{E}_{\mathrm{Dir}(a)}[\max\{V_1, V_2\}] =
\frac{B(a_1+1, a_2) - B_{1/2}(a_1+1, a_2) + B_{1/2}(a_1, a_2+1)}{B(a_1, a_2)}$. -/
theorem dirichletExpectation_maxKernel {a : Fin 2 → ℝ} (ha : ∀ i, 0 < a i) :
    dirichletExpectation a maxKernel =
      (beta (a 0 + 1) (a 1) - Real.incompleteBeta (a 0 + 1) (a 1) (1 / 2) +
        Real.incompleteBeta (a 0) (a 1 + 1) (1 / 2)) / beta (a 0) (a 1) := by
  have hfin2 := dirichletExpectation_fin2_eq_integral_betaMeasure ha (g := maxKernel)
    (φ := fun t : ℝ ↦ max t (1 - t)) (by fun_prop) fun v _ hsum ↦ by
      have hv : v 0 + v 1 = 1 := by simpa [Fin.sum_univ_two] using hsum
      have hv1 : v 1 = 1 - v 0 := by linarith
      rw [maxKernel_apply, hv1]
  rw [hfin2, TauCeti.Probability.integral_betaMeasure_eq_one_div_beta_smul (ha 0) (ha 1)]
  simp only [smul_eq_mul]
  have hI := integral_beta_min_or_max (ha 0) (ha 1) (fun t ↦ max t (1 - t)) (fun t ht ↦ by
    rw [Real.norm_of_nonneg (le_max_of_le_left ht.1.le)]
    exact max_le ht.2.le (by linarith [ht.1])) (by fun_prop)
  rw [beta_integrand_Ioo_split _ hI]
  have hL : ∫ t in (0 : ℝ)..(1 / 2), t ^ (a 0 - 1) * (1 - t) ^ (a 1 - 1) * max t (1 - t) =
      Real.incompleteBeta (a 0) (a 1 + 1) (1 / 2) := by
    rw [← beta_mul_right_half (ha 0) (ha 1),
      intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2),
      intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    refine setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
    rw [max_eq_right (by linarith [ht.2] : t ≤ 1 - t)]
  have hR : ∫ t in (1 / 2 : ℝ)..1, t ^ (a 0 - 1) * (1 - t) ^ (a 1 - 1) * max t (1 - t) =
      beta (a 0 + 1) (a 1) - Real.incompleteBeta (a 0 + 1) (a 1) (1 / 2) := by
    rw [← beta_mul_left_upper (ha 0) (ha 1),
      intervalIntegral.integral_of_le (by norm_num : (1 / 2 : ℝ) ≤ 1),
      intervalIntegral.integral_of_le (by norm_num : (1 / 2 : ℝ) ≤ 1)]
    refine setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
    rw [max_eq_left (by linarith [ht.1] : 1 - t ≤ t)]
  rw [hL, hR]; ring

/-- **Table 2, Row 11 (Minimum index)**:
$\mathbb{E}_{\mathrm{Dir}(a)}[\min\{V_1, V_2\}] =
\frac{B_{1/2}(a_1+1, a_2) + B(a_1, a_2+1) - B_{1/2}(a_1, a_2+1)}{B(a_1, a_2)}$. -/
theorem dirichletExpectation_minKernel {a : Fin 2 → ℝ} (ha : ∀ i, 0 < a i) :
    dirichletExpectation a minKernel =
      (Real.incompleteBeta (a 0 + 1) (a 1) (1 / 2) + beta (a 0) (a 1 + 1) -
        Real.incompleteBeta (a 0) (a 1 + 1) (1 / 2)) / beta (a 0) (a 1) := by
  have hfin2 := dirichletExpectation_fin2_eq_integral_betaMeasure ha (g := minKernel)
    (φ := fun t : ℝ ↦ min t (1 - t)) (by fun_prop) fun v _ hsum ↦ by
      have hv : v 0 + v 1 = 1 := by simpa [Fin.sum_univ_two] using hsum
      have hv1 : v 1 = 1 - v 0 := by linarith
      rw [minKernel_apply, hv1]
  rw [hfin2, TauCeti.Probability.integral_betaMeasure_eq_one_div_beta_smul (ha 0) (ha 1)]
  simp only [smul_eq_mul]
  have hI := integral_beta_min_or_max (ha 0) (ha 1) (fun t ↦ min t (1 - t)) (fun t ht ↦ by
    rw [Real.norm_of_nonneg (le_min ht.1.le (sub_pos.mpr ht.2).le)]
    exact min_le_of_left_le ht.2.le) (by fun_prop)
  rw [beta_integrand_Ioo_split _ hI]
  have hL : ∫ t in (0 : ℝ)..(1 / 2), t ^ (a 0 - 1) * (1 - t) ^ (a 1 - 1) * min t (1 - t) =
      Real.incompleteBeta (a 0 + 1) (a 1) (1 / 2) := by
    rw [← beta_mul_left_half (ha 0) (ha 1),
      intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2),
      intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    refine setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
    rw [min_eq_left (by linarith [ht.2] : t ≤ 1 - t)]
  have hR : ∫ t in (1 / 2 : ℝ)..1, t ^ (a 0 - 1) * (1 - t) ^ (a 1 - 1) * min t (1 - t) =
      beta (a 0) (a 1 + 1) - Real.incompleteBeta (a 0) (a 1 + 1) (1 / 2) := by
    rw [← beta_mul_right_upper (ha 0) (ha 1),
      intervalIntegral.integral_of_le (by norm_num : (1 / 2 : ℝ) ≤ 1),
      intervalIntegral.integral_of_le (by norm_num : (1 / 2 : ℝ) ≤ 1)]
    refine setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
    rw [min_eq_right (by linarith [ht.1] : 1 - t ≤ t)]
  rw [hL, hR]; ring

/-! ### 3. Intended-Domain Non-Vacuity and Bias Sign-Indeterminacy Witnesses -/

private noncomputable def twoSimplex (p : ℝ≥0) (hp : p ≤ 1) : StdSimplex ℝ≥0 (Fin 2) where
  weights := Finsupp.equivFunOnFinite.symm ![p, 1 - p]
  nonneg _ := zero_le
  total := by
    rw [Finsupp.sum_fintype _ _ (by simp)]
    simp [Fin.sum_univ_two, add_tsub_cancel_of_le hp]

private lemma twoSimplex_weights_zero (p : ℝ≥0) (hp : p ≤ 1) :
    (twoSimplex p hp).weights 0 = p := rfl

private lemma twoSimplex_weights_one (p : ℝ≥0) (hp : p ≤ 1) :
    (twoSimplex p hp).weights 1 = 1 - p := rfl

private lemma twoSimplex_weights_one_real (p : ℝ≥0) (hp : p ≤ 1) :
    ((twoSimplex p hp).weights 1 : ℝ) = 1 - p := by
  change ((1 - p : ℝ≥0) : ℝ) = 1 - p
  rw [NNReal.coe_sub hp, NNReal.coe_one]

private lemma sum_pi_fin_one {M : Type*} [AddCommMonoid M]
    (f : (Fin (3 - 2) → Fin 2) → M) :
    ∑ j : Fin (3 - 2) → Fin 2, f j = f (fun _ ↦ 0) + f (fun _ ↦ 1) := by
  let e : (Fin (3 - 2) → Fin 2) ≃ Fin 2 :=
    { toFun := fun j ↦ j 0, invFun := fun r _ ↦ r
      left_inv := fun j ↦ by ext i; fin_cases i; rfl, right_inv := fun _ ↦ rfl }
  rw [Fintype.sum_equiv e f (fun r ↦ f fun _ ↦ r) fun j ↦
    congrArg f (by ext i; fin_cases i; rfl)]
  exact Fin.sum_univ_two _

private lemma sum_fin_three_sub_two (f : Fin (3 - 2) → ℝ) : ∑ i : Fin (3 - 2), f i = f 0 :=
  Fin.sum_univ_one f

private lemma prod_fin_three_sub_two (f : Fin (3 - 2) → ℝ) : ∏ i : Fin (3 - 2), f i = f 0 :=
  Fin.prod_univ_one f

private lemma sum_pi_fin2 {M : Type*} [AddCommMonoid M] (f : (Fin 2 → Fin 2) → M) :
    ∑ j : Fin 2 → Fin 2, f j = f ![0, 0] + f ![0, 1] + f ![1, 0] + f ![1, 1] := by
  let e : (Fin 2 → Fin 2) ≃ Fin 2 × Fin 2 :=
    { toFun := fun j ↦ (j 0, j 1), invFun := fun p ↦ ![p.1, p.2]
      left_inv := fun j ↦ by ext i; fin_cases i <;> rfl
      right_inv := fun p ↦ by rcases p with ⟨a, b⟩; rfl }
  rw [Fintype.sum_equiv e f (fun p ↦ f ![p.1, p.2]) fun j ↦
    congrArg f (by ext i; fin_cases i <;> rfl)]
  simp only [Fintype.sum_prod_type, Fin.sum_univ_two, add_assoc]

private lemma sum_pi_fin3 {M : Type*} [AddCommMonoid M] (f : (Fin 3 → Fin 2) → M) :
    ∑ j : Fin 3 → Fin 2, f j =
      f ![0, 0, 0] + f ![0, 0, 1] + f ![0, 1, 0] + f ![0, 1, 1] +
        (f ![1, 0, 0] + f ![1, 0, 1] + f ![1, 1, 0] + f ![1, 1, 1]) := by
  let e : (Fin 3 → Fin 2) ≃ Fin 2 × Fin 2 × Fin 2 :=
    { toFun := fun j ↦ (j 0, j 1, j 2), invFun := fun p ↦ ![p.1, p.2.1, p.2.2]
      left_inv := fun j ↦ by ext i; fin_cases i <;> rfl
      right_inv := fun p ↦ by rcases p with ⟨a, b, c⟩; rfl }
  rw [Fintype.sum_equiv e f (fun p ↦ f ![p.1, p.2.1, p.2.2]) fun j ↦
    congrArg f (by ext i; fin_cases i <;> rfl)]
  simp only [Fintype.sum_prod_type, Fin.sum_univ_two, add_assoc]

private lemma beta_one_three : beta (1 : ℝ) 3 = 1 / 3 := by
  rw [ProbabilityTheory.beta_one_left (by norm_num)]

private lemma beta_two_three : beta (2 : ℝ) 3 = 1 / 12 := by
  rw [show (2 : ℝ) = 1 + 1 by norm_num,
    ProbabilityTheory.beta_add_one_left (by norm_num) (by norm_num)]
  norm_num [beta_one_three]

private lemma beta_three_three : beta (3 : ℝ) 3 = 1 / 30 := by
  rw [show (3 : ℝ) = 2 + 1 by norm_num,
    ProbabilityTheory.beta_add_one_left (by norm_num) (by norm_num)]
  norm_num [beta_two_three]

private lemma beta_four_three : beta (4 : ℝ) 3 = 1 / 60 := by
  rw [show (4 : ℝ) = 3 + 1 by norm_num,
    ProbabilityTheory.beta_add_one_left (by norm_num) (by norm_num)]
  norm_num [beta_three_three]

private lemma incompleteBeta_two_three : Real.incompleteBeta 2 3 (1 / 2) = 11 / 192 := by
  rw [Real.incompleteBeta_def, show (2 : ℝ) = 1 + 1 by norm_num,
    TauCeti.regularizedIncompleteBeta_add_one_left (by norm_num) (by norm_num) (by norm_num)
      (by norm_num),
    TauCeti.regularizedIncompleteBeta_one_left (by norm_num) (by norm_num) (by norm_num),
    show (1 + 1 : ℝ) = 2 by norm_num, beta_one_three, beta_two_three]
  norm_num

private lemma incompleteBeta_four_one : Real.incompleteBeta 4 1 (1 / 2) = 1 / 64 := by
  rw [Real.incompleteBeta_def,
    TauCeti.regularizedIncompleteBeta_one_right (by norm_num) (by norm_num) (by norm_num),
    ProbabilityTheory.beta_one_right (by norm_num)]
  norm_num

private lemma dirichletExpectation_gini_1_1 :
    dirichletExpectation ![1, 1] giniKernel = 1 / 2 := by
  rw [dirichletExpectation_giniKernel (fun i ↦ by fin_cases i <;> norm_num)]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, one_add_one_eq_two]
  rw [Real.incompleteBeta_def,
    TauCeti.regularizedIncompleteBeta_one_right (by norm_num) (by norm_num) (by norm_num),
    ProbabilityTheory.beta_one_right (by norm_num), ProbabilityTheory.beta_one_left (by norm_num)]
  norm_num

private lemma dirichletExpectation_gini_1_3 :
    dirichletExpectation ![1, 3] giniKernel = 9 / 16 := by
  rw [dirichletExpectation_giniKernel (fun i ↦ by fin_cases i <;> norm_num)]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, show (1 : ℝ) + 1 = 2 by norm_num,
    show (3 : ℝ) + 1 = 4 by norm_num]
  rw [incompleteBeta_two_three, incompleteBeta_four_one, beta_one_three]; norm_num

private lemma dirichletExpectation_gini_3_1 :
    dirichletExpectation ![3, 1] giniKernel = 9 / 16 := by
  rw [dirichletExpectation_giniKernel (fun i ↦ by fin_cases i <;> norm_num)]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, show (1 : ℝ) + 1 = 2 by norm_num,
    show (3 : ℝ) + 1 = 4 by norm_num]
  rw [incompleteBeta_four_one, incompleteBeta_two_three, ProbabilityTheory.beta_comm 3 1,
    beta_one_three]
  norm_num

private lemma dirichletExpectation_gini_3_3 :
    dirichletExpectation ![3, 3] giniKernel = 5 / 16 := by
  rw [dirichletExpectation_giniKernel (fun i ↦ by fin_cases i <;> norm_num)]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, show (3 : ℝ) + 1 = 4 by norm_num]
  have h33 : regularizedIncompleteBeta 3 3 (1 / 2) = 1 / 2 := by
    have h := Real.incompleteBeta_half_self (by norm_num : (0 : ℝ) < 3)
    rw [Real.incompleteBeta_def, beta_three_three] at h
    linarith
  have h43 : regularizedIncompleteBeta 4 3 (1 / 2) = 11 / 32 := by
    have h := TauCeti.regularizedIncompleteBeta_add_one_left (a := 3) (b := 3) (x := 1 / 2)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    norm_num [h33, beta_three_three] at h; exact h
  rw [Real.incompleteBeta_def, h43, beta_four_three, beta_three_three]
  norm_num

/-- **Non-degenerate intended-domain witness** ($\ell = 2$, $m = 2$, $n = 3$, `giniKernel`):
exhibits an explicit 2-component Gamma mixture $(\pi, \alpha, \lambda)$ with canonical latent
sample $(Y, X)$ simultaneously satisfying `IsGammaMixtureParams`, `IsLatentGammaMixtureSample`,
strictly positive population index $I(g) > 0$, strictly positive finite-sample bias
$\mathrm{Bias}(\widehat{I(g)}, I(g)) > 0$, strict Jensen gap, and strictly negative covariance
$\mathrm{Cov}(A_Y, B_Y) < 0$ (illustrating Remark `NPRI_paper.tex:1425`). -/
theorem exists_gammaMixture_gini_witness :
    ∃ (π : StdSimplex ℝ≥0 (Fin 2)) (α : Fin 2 → ℝ) (lam : ℝ),
      IsGammaMixtureParams π α lam ∧
      IsLatentGammaMixtureSample (canonicalLatentSampleMeasure 3 π α lam) π α lam
        (fun i ω ↦ (ω i).1) (fun i ω ↦ (ω i).2) ∧
      0 < nsii giniKernel (gammaMixtureMeasure π α lam) ∧
      0 < nsiiEstimatorBias (canonicalLatentSampleMeasure 3 π α lam) giniKernel
        (gammaMixtureMeasure π α lam) (fun i ω ↦ (ω i).2) ∧
      (0 : ℝ) < (3 : ℝ) * ∫ ω, (∑ i : Fin 3, α (ω i).1)⁻¹
        ∂canonicalLatentSampleMeasure 3 π α lam -
        (∑ r : Fin 2, (π.weights r : ℝ) * α r)⁻¹ ∧
      cov[fun ω ↦ (∑ i : Fin 2, α (ω (Fin.castLE (by omega) i)).1) *
          dirichletExpectation (fun i : Fin 2 ↦ α (ω (Fin.castLE (by omega) i)).1) giniKernel,
        fun ω ↦ (∑ i : Fin 3, α (ω i).1)⁻¹;
        canonicalLatentSampleMeasure 3 π α lam] < 0 := by
  let π := twoSimplex (1 / 2) (by exact_mod_cast (by norm_num : (1 / 2 : ℝ) ≤ 1))
  let α : Fin 2 → ℝ := ![1, 3]
  have hθ : IsGammaMixtureParams π α 2 :=
    ⟨fun r ↦ by
        fin_cases r <;>
          exact_mod_cast (by norm_num [π, twoSimplex_weights_zero, twoSimplex_weights_one]),
      fun r ↦ by fin_cases r <;> norm_num [α], by norm_num⟩
  let P := canonicalLatentSampleMeasure 3 π α 2
  have _ : IsProbabilityMeasure P := isProbabilityMeasure_canonicalLatentSampleMeasure 3 hθ
  have hYX := isLatentGammaMixtureSample_canonical 3 hθ
  have hdir_val : ∀ j : Fin 2 → Fin 2,
      dirichletExpectation (α ∘ j) giniKernel =
        if j 0 = 0 then (if j 1 = 0 then 1 / 2 else 9 / 16)
        else (if j 1 = 0 then 9 / 16 else 5 / 16) := by
    intro j
    match h0 : j 0, h1 : j 1 with
    | 0, 0 =>
      rw [show α ∘ j = ![1, 1] by ext i; fin_cases i <;> simp [α, h0, h1],
        dirichletExpectation_gini_1_1]; simp
    | 0, 1 =>
      rw [show α ∘ j = ![1, 3] by ext i; fin_cases i <;> simp [α, h0, h1],
        dirichletExpectation_gini_1_3]; simp
    | 1, 0 =>
      rw [show α ∘ j = ![3, 1] by ext i; fin_cases i <;> simp [α, h0, h1],
        dirichletExpectation_gini_3_1]; simp
    | 1, 1 =>
      rw [show α ∘ j = ![3, 3] by ext i; fin_cases i <;> simp [α, h0, h1],
        dirichletExpectation_gini_3_3]; simp
  have hbias_val : nsiiEstimatorBias P giniKernel (gammaMixtureMeasure π α 2)
      (fun i ω ↦ (ω i).2) = 79 / 4480 := by
    rw [nsiiEstimatorBias_eq (by omega) isNSIIGenerator_giniKernel hθ hYX.isGammaMixtureSample,
      nsiiConst_giniKernel]
    simp_rw [hdir_val, sum_pi_fin_one, sum_fin_three_sub_two, prod_fin_three_sub_two]
    rw [sum_pi_fin2]
    simp [Fin.sum_univ_two, Fin.prod_univ_two, π, α, twoSimplex_weights_zero,
      twoSimplex_weights_one_real]
    norm_num
  refine ⟨π, α, 2, hθ, hYX, ?_, ?_, ?_, ?_⟩
  · rw [nsii_eq_dirichlet_mixture isNSIIGenerator_giniKernel hθ, nsiiConst_giniKernel]
    simp_rw [hdir_val]
    rw [Fin.sum_univ_two, sum_pi_fin2]
    simp [Fin.sum_univ_two, Fin.prod_univ_two, π, α, twoSimplex_weights_zero,
      twoSimplex_weights_one_real]
    norm_num
  · rw [hbias_val]; norm_num
  · rw [integral_iid_categorical hYX.measurable_Y hYX.indep_Y (fun i ↦ hYX.hasLaw_Y hθ i)
      (fun j ↦ (∑ i : Fin 3, α (j i))⁻¹), Fin.sum_univ_two, sum_pi_fin3]
    simp [Fin.sum_univ_three, Fin.prod_univ_three, π, α, twoSimplex_weights_zero,
      twoSimplex_weights_one_real]
    norm_num
  · have hcov := nsiiEstimatorBias_cov_decomposition (by omega : 2 ≤ 3)
      isNSIIGenerator_giniKernel hθ hYX
    have hbias := hcov.1
    have hB : ∫ ω, (∑ i : Fin 3, α (ω i).1)⁻¹ ∂P = 58 / 315 := by
      rw [integral_iid_categorical hYX.measurable_Y hYX.indep_Y (fun i ↦ hYX.hasLaw_Y hθ i)
        (fun j ↦ (∑ i : Fin 3, α (j i))⁻¹), sum_pi_fin3]
      simp [Fin.sum_univ_three, Fin.prod_univ_three, π, α, twoSimplex_weights_zero,
        twoSimplex_weights_one_real]
      norm_num
    have hA : ∫ ω, (∑ i : Fin 2, α (ω (Fin.castLE (by omega) i)).1) *
        dirichletExpectation (fun i : Fin 2 ↦ α (ω (Fin.castLE (by omega) i)).1)
          giniKernel ∂P = 59 / 32 := by
      rw [integral_iid_categorical hYX.measurable_Y hYX.indep_Y (fun i ↦ hYX.hasLaw_Y hθ i)
        (fun j ↦ (∑ i : Fin 2, α (j (Fin.castLE (by omega) i))) *
          dirichletExpectation (fun i : Fin 2 ↦ α (j (Fin.castLE (by omega) i))) giniKernel)]
      have hsub : ∀ j : Fin 3 → Fin 2,
          (fun i : Fin 2 ↦ α (j (Fin.castLE (by omega) i))) = α ∘ ![j 0, j 1] := fun j ↦ by
        ext i; fin_cases i <;> rfl
      simp_rw [hsub, hdir_val]
      rw [sum_pi_fin3]
      simp [Fin.sum_univ_two, Fin.prod_univ_three, π, α, twoSimplex_weights_zero,
        twoSimplex_weights_one_real]
      norm_num
    rw [hbias_val, nsiiConst_giniKernel, hA, hB] at hbias
    have hS : ∑ r : Fin 2, (π.weights r : ℝ) * α r = 2 := by
      rw [Fin.sum_univ_two]
      norm_num [π, α, twoSimplex_weights_zero, twoSimplex_weights_one_real]
    rw [hS] at hbias; linarith

/-- **Bias sign indeterminacy witness (`NPRI_paper.tex:1425`)**: exhibits two 2-component Gamma
mixtures ($\ell = 2$, $m = 2$, $n = 3$) for the SCV generator `scvKernel`, one with strictly
positive finite-sample bias and one with strictly negative finite-sample bias. -/
theorem exists_gammaMixture_bias_pos_and_neg_witness :
    ∃ (π₁ π₂ : StdSimplex ℝ≥0 (Fin 2)) (α : Fin 2 → ℝ) (lam : ℝ),
      IsGammaMixtureParams π₁ α lam ∧ IsGammaMixtureParams π₂ α lam ∧
      0 < nsiiEstimatorBias (canonicalLatentSampleMeasure 3 π₁ α lam) scvKernel
        (gammaMixtureMeasure π₁ α lam) (fun i ω ↦ (ω i).2) ∧
      nsiiEstimatorBias (canonicalLatentSampleMeasure 3 π₂ α lam) scvKernel
        (gammaMixtureMeasure π₂ α lam) (fun i ω ↦ (ω i).2) < 0 := by
  let π₁ := twoSimplex (1 / 10) (by exact_mod_cast (by norm_num : (1 / 10 : ℝ) ≤ 1))
  let π₂ := twoSimplex (9 / 10) (by exact_mod_cast (by norm_num : (9 / 10 : ℝ) ≤ 1))
  let α : Fin 2 → ℝ := ![1, 10]
  have hθ₁ : IsGammaMixtureParams π₁ α 1 :=
    ⟨fun r ↦ by
        fin_cases r <;>
          exact_mod_cast (by norm_num [π₁, twoSimplex_weights_zero, twoSimplex_weights_one]),
      fun r ↦ by fin_cases r <;> norm_num [α], one_pos⟩
  have hθ₂ : IsGammaMixtureParams π₂ α 1 :=
    ⟨fun r ↦ by
        fin_cases r <;>
          exact_mod_cast (by norm_num [π₂, twoSimplex_weights_zero, twoSimplex_weights_one]),
      fun r ↦ by fin_cases r <;> norm_num [α], one_pos⟩
  have hscv : ∀ j : Fin 2 → Fin 2,
      dirichletExpectation (α ∘ j) scvKernel =
        ((α (j 0) - α (j 1)) ^ 2 + α (j 0) + α (j 1)) /
          ((α (j 0) + α (j 1)) * (α (j 0) + α (j 1) + 1)) := fun j ↦
    dirichletExpectation_scvKernel fun i ↦ hθ₁.alpha_pos (j i)
  refine ⟨π₁, π₂, α, 1, hθ₁, hθ₂, ?_, ?_⟩
  · have _ : IsProbabilityMeasure (canonicalLatentSampleMeasure 3 π₁ α 1) :=
      isProbabilityMeasure_canonicalLatentSampleMeasure 3 hθ₁
    have hYX₁ := isLatentGammaMixtureSample_canonical 3 hθ₁
    rw [nsiiEstimatorBias_eq (by omega) isNSIIGenerator_scvKernel hθ₁ hYX₁.isGammaMixtureSample,
      nsiiConst_scvKernel]
    simp_rw [hscv, sum_pi_fin_one, sum_fin_three_sub_two, prod_fin_three_sub_two]
    rw [sum_pi_fin2]
    simp [Fin.sum_univ_two, Fin.prod_univ_two, π₁, α, twoSimplex_weights_zero,
      twoSimplex_weights_one_real]
    norm_num
  · have _ : IsProbabilityMeasure (canonicalLatentSampleMeasure 3 π₂ α 1) :=
      isProbabilityMeasure_canonicalLatentSampleMeasure 3 hθ₂
    have hYX₂ := isLatentGammaMixtureSample_canonical 3 hθ₂
    rw [nsiiEstimatorBias_eq (by omega) isNSIIGenerator_scvKernel hθ₂ hYX₂.isGammaMixtureSample,
      nsiiConst_scvKernel]
    simp_rw [hscv, sum_pi_fin_one, sum_fin_three_sub_two, prod_fin_three_sub_two]
    rw [sum_pi_fin2]
    simp [Fin.sum_univ_two, Fin.prod_univ_two, π₂, α, twoSimplex_weights_zero,
      twoSimplex_weights_one_real]
    norm_num

end Papers.arxiv_2610_05621
